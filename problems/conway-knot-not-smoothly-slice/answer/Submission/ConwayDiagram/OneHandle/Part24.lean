import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part22
import Submission.ConwayDiagram.OneHandle.Part23

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem sgrs_transverse_segment_shadow_parity_eq (τ : ℝ) (K_sig : List AnnTri3) (y₀ : ℝ) (q_c : ℝ × ℝ) (δ : ℝ)
    (q_A q_B : ℝ × ℝ)
    (hReady : sgrs_ReadySurfData τ K_sig)
    (hδ_pos : 0 < δ)
    (hNoSheet : ∀ t ∈ K_sig, ∀ q ∈ sgrs_openSq2 q_c δ,
      q ∈ triHull2D (sgrs_projTri τ t) → sgrs_triHeight τ t q ≠ y₀)
    (hqA_sq : q_A ∈ sgrs_openSq2 q_c δ)
    (hqB_sq : q_B ∈ sgrs_openSq2 q_c δ)
    (hqA_out : q_A ∉ sgrs_projEdgeShadow τ K_sig)
    (hqB_out : q_B ∉ sgrs_projEdgeShadow τ K_sig)
    (hne : q_A ≠ q_B)
    (hMissBad : ∀ p ∈ sgrs_badPts2D τ K_sig, det2D (q_A - q_B) (p - q_B) ≠ 0) :
    sgrs_shadowParityZ2 τ K_sig y₀ q_A = sgrs_shadowParityZ2 τ K_sig y₀ q_B :=
by
  classical
  have _ := hδ_pos
  have _ := hne

  have hTriHit_pos : ∀ (t : AnnTri3) (q : ℝ × ℝ),
      q ∈ triInt2D (sgrs_projTri τ t) ∧ y₀ < sgrs_triHeight τ t q →
      sgrs_triHit2D τ t y₀ q = 1 := by
    intro t q h
    unfold sgrs_triHit2D
    have hd : @decide (q ∈ triInt2D (sgrs_projTri τ t) ∧ y₀ < sgrs_triHeight τ t q)
        (Classical.propDecidable _) = true :=
      (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h
    rw [hd]; rfl

  have hTriHit_neg : ∀ (t : AnnTri3) (q : ℝ × ℝ),
      ¬ (q ∈ triInt2D (sgrs_projTri τ t) ∧ y₀ < sgrs_triHeight τ t q) →
      sgrs_triHit2D τ t y₀ q = 0 := by
    intro t q hn
    unfold sgrs_triHit2D
    have hd : @decide (q ∈ triInt2D (sgrs_projTri τ t) ∧ y₀ < sgrs_triHeight τ t q)
        (Classical.propDecidable _) = false :=
      (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hn
    rw [hd]; rfl

  have hShadowSum_eq : ∀ (q : ℝ × ℝ),
      sgrs_shadowParityZ2 τ K_sig y₀ q =
        (K_sig.toFinset).sum (fun t => sgrs_triHit2D τ t y₀ q) := by
    intro q
    unfold sgrs_shadowParityZ2
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp [List.mem_toFinset]

  have hBaryUniq : ∀ (a b c q : ℝ × ℝ) (α₀ α₁ α₂ : ℝ),
      det2D (b - a) (c - a) ≠ 0 →
      α₀ + α₁ + α₂ = 1 →
      q = α₀ • a + α₁ • b + α₂ • c →
      sgrs_bary2D (a, b, c) q = (α₀, α₁, α₂) := by
    intro a b c q α₀ α₁ α₂ hΔ hsum hq
    have hq1 : q.1 = (1 - α₁ - α₂) * a.1 + α₁ * b.1 + α₂ * c.1 := by
      have h1 : q.1 = (α₀ • a + α₁ • b + α₂ • c).1 := congrArg Prod.fst hq
      have hα₀ : α₀ = 1 - α₁ - α₂ := by linarith
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
      rw [hα₀] at h1
      exact h1
    have hq2 : q.2 = (1 - α₁ - α₂) * a.2 + α₁ * b.2 + α₂ * c.2 := by
      have h2 : q.2 = (α₀ • a + α₁ • b + α₂ • c).2 := congrArg Prod.snd hq
      have hα₀ : α₀ = 1 - α₁ - α₂ := by linarith
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
      rw [hα₀] at h2
      exact h2
    have hnum1 : det2D (q - a) (c - a) = α₁ * det2D (b - a) (c - a) := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      rw [hq1, hq2]; ring
    have hnum2 : det2D (b - a) (q - a) = α₂ * det2D (b - a) (c - a) := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      rw [hq1, hq2]; ring
    have hl1 : det2D (q - a) (c - a) / det2D (b - a) (c - a) = α₁ := by
      rw [hnum1, mul_div_cancel_right₀ α₁ hΔ]
    have hl2 : det2D (b - a) (q - a) / det2D (b - a) (c - a) = α₂ := by
      rw [hnum2, mul_div_cancel_right₀ α₂ hΔ]
    dsimp only [sgrs_bary2D]
    rw [hl1, hl2]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    linarith

  have hBaryRecon : ∀ (a b c q : ℝ × ℝ),
      det2D (b - a) (c - a) ≠ 0 →
      let w := sgrs_bary2D (a, b, c) q
      w.1 + w.2.1 + w.2.2 = 1 ∧ w.1 • a + w.2.1 • b + w.2.2 • c = q := by
    intro a b c q hΔ
    dsimp only
    set Δ := det2D (b - a) (c - a)
    set n₁ := det2D (q - a) (c - a)
    set n₂ := det2D (b - a) (q - a)
    refine ⟨by dsimp [sgrs_bary2D]; ring, ?_⟩
    have hcramer1 : n₁ * (b.1 - a.1) + n₂ * (c.1 - a.1) = (q.1 - a.1) * Δ := by
      dsimp [n₁, n₂, Δ, det2D]; ring
    have hcramer2 : n₁ * (b.2 - a.2) + n₂ * (c.2 - a.2) = (q.2 - a.2) * Δ := by
      dsimp [n₁, n₂, Δ, det2D]; ring
    have hdiv1 : (n₁ / Δ) * (b.1 - a.1) + (n₂ / Δ) * (c.1 - a.1) = q.1 - a.1 := by
      refine mul_right_cancel₀ hΔ ?_
      calc ((n₁ / Δ) * (b.1 - a.1) + (n₂ / Δ) * (c.1 - a.1)) * Δ
          = ((n₁ / Δ) * Δ) * (b.1 - a.1) + ((n₂ / Δ) * Δ) * (c.1 - a.1) := by ring
        _ = n₁ * (b.1 - a.1) + n₂ * (c.1 - a.1) := by
            rw [div_mul_cancel₀ n₁ hΔ, div_mul_cancel₀ n₂ hΔ]
        _ = (q.1 - a.1) * Δ := hcramer1
    have hdiv2 : (n₁ / Δ) * (b.2 - a.2) + (n₂ / Δ) * (c.2 - a.2) = q.2 - a.2 := by
      refine mul_right_cancel₀ hΔ ?_
      calc ((n₁ / Δ) * (b.2 - a.2) + (n₂ / Δ) * (c.2 - a.2)) * Δ
          = ((n₁ / Δ) * Δ) * (b.2 - a.2) + ((n₂ / Δ) * Δ) * (c.2 - a.2) := by ring
        _ = n₁ * (b.2 - a.2) + n₂ * (c.2 - a.2) := by
            rw [div_mul_cancel₀ n₁ hΔ, div_mul_cancel₀ n₂ hΔ]
        _ = (q.2 - a.2) * Δ := hcramer2
    refine Prod.ext ?_ ?_
    · change (1 - n₁ / Δ - n₂ / Δ) * a.1 + (n₁ / Δ) * b.1 + (n₂ / Δ) * c.1 = q.1
      linarith [show (1 - n₁ / Δ - n₂ / Δ) * a.1 + (n₁ / Δ) * b.1 + (n₂ / Δ) * c.1 =
        a.1 + ((n₁ / Δ) * (b.1 - a.1) + (n₂ / Δ) * (c.1 - a.1)) by ring]
    · change (1 - n₁ / Δ - n₂ / Δ) * a.2 + (n₁ / Δ) * b.2 + (n₂ / Δ) * c.2 = q.2
      linarith [show (1 - n₁ / Δ - n₂ / Δ) * a.2 + (n₁ / Δ) * b.2 + (n₂ / Δ) * c.2 =
        a.2 + ((n₁ / Δ) * (b.2 - a.2) + (n₂ / Δ) * (c.2 - a.2)) by ring]

  have hHullChar : ∀ (a b c q : ℝ × ℝ),
      det2D (b - a) (c - a) ≠ 0 →
      (q ∈ triHull2D (a, b, c) ↔
        0 ≤ (sgrs_bary2D (a, b, c) q).1 ∧
        0 ≤ (sgrs_bary2D (a, b, c) q).2.1 ∧
        0 ≤ (sgrs_bary2D (a, b, c) q).2.2) := by
    intro a b c q hΔ
    let S : Set (ℝ × ℝ) := {p |
      0 ≤ (sgrs_bary2D (a, b, c) p).1 ∧
      0 ≤ (sgrs_bary2D (a, b, c) p).2.1 ∧
      0 ≤ (sgrs_bary2D (a, b, c) p).2.2}
    constructor
    · intro hq
      have hSub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ S := by
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with hpa | hpb | hpc
        · have hb_a : sgrs_bary2D (a, b, c) a = (1, 0, 0) :=
            hBaryUniq a b c a 1 0 0 hΔ (by norm_num) (by simp)
          rw [hpa]
          change 0 ≤ (sgrs_bary2D (a, b, c) a).1 ∧
            0 ≤ (sgrs_bary2D (a, b, c) a).2.1 ∧
            0 ≤ (sgrs_bary2D (a, b, c) a).2.2
          rw [hb_a]; norm_num
        · have hb_b : sgrs_bary2D (a, b, c) b = (0, 1, 0) :=
            hBaryUniq a b c b 0 1 0 hΔ (by norm_num) (by simp)
          rw [hpb]
          change 0 ≤ (sgrs_bary2D (a, b, c) b).1 ∧
            0 ≤ (sgrs_bary2D (a, b, c) b).2.1 ∧
            0 ≤ (sgrs_bary2D (a, b, c) b).2.2
          rw [hb_b]; norm_num
        · have hb_c : sgrs_bary2D (a, b, c) c = (0, 0, 1) :=
            hBaryUniq a b c c 0 0 1 hΔ (by norm_num) (by simp)
          rw [hpc]
          change 0 ≤ (sgrs_bary2D (a, b, c) c).1 ∧
            0 ≤ (sgrs_bary2D (a, b, c) c).2.1 ∧
            0 ≤ (sgrs_bary2D (a, b, c) c).2.2
          rw [hb_c]; norm_num
      have hConvS : Convex ℝ S := by
        intro x hx y hy α β hα hβ hαβ
        obtain ⟨hsum_x, hrec_x⟩ := hBaryRecon a b c x hΔ
        obtain ⟨hsum_y, hrec_y⟩ := hBaryRecon a b c y hΔ
        set wx := sgrs_bary2D (a, b, c) x
        set wy := sgrs_bary2D (a, b, c) y
        have hcomb_eq : α • x + β • y =
            (α * wx.1 + β * wy.1) • a + (α * wx.2.1 + β * wy.2.1) • b +
            (α * wx.2.2 + β * wy.2.2) • c := by
          nth_rw 1 [← hrec_x, ← hrec_y]
          ext <;> simp <;> ring
        have hcomb_sum : (α * wx.1 + β * wy.1) + (α * wx.2.1 + β * wy.2.1) +
            (α * wx.2.2 + β * wy.2.2) = 1 := by
          calc (α * wx.1 + β * wy.1) + (α * wx.2.1 + β * wy.2.1) + (α * wx.2.2 + β * wy.2.2)
              = α * (wx.1 + wx.2.1 + wx.2.2) + β * (wy.1 + wy.2.1 + wy.2.2) := by ring
            _ = α * 1 + β * 1 := by rw [hsum_x, hsum_y]
            _ = 1 := by linarith
        have hb_xy := hBaryUniq a b c (α • x + β • y)
          (α * wx.1 + β * wy.1) (α * wx.2.1 + β * wy.2.1) (α * wx.2.2 + β * wy.2.2)
          hΔ hcomb_sum hcomb_eq
        change 0 ≤ (sgrs_bary2D (a, b, c) (α • x + β • y)).1 ∧
          0 ≤ (sgrs_bary2D (a, b, c) (α • x + β • y)).2.1 ∧
          0 ≤ (sgrs_bary2D (a, b, c) (α • x + β • y)).2.2
        rw [hb_xy]
        exact ⟨add_nonneg (mul_nonneg hα hx.1) (mul_nonneg hβ hy.1),
          add_nonneg (mul_nonneg hα hx.2.1) (mul_nonneg hβ hy.2.1),
          add_nonneg (mul_nonneg hα hx.2.2) (mul_nonneg hβ hy.2.2)⟩
      exact convexHull_min hSub hConvS hq
    · rintro ⟨hw0, hw1, hw2⟩
      obtain ⟨hsum, hrec⟩ := hBaryRecon a b c q hΔ
      set w := sgrs_bary2D (a, b, c) q
      have haC : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hbC : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hcC : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hConvC : Convex ℝ (triHull2D (a, b, c)) := convex_convexHull ℝ _
      by_cases hs0 : w.2.1 + w.2.2 = 0
      · have hw1_z : w.2.1 = 0 := by linarith
        have hw2_z : w.2.2 = 0 := by linarith
        have hw0_o : w.1 = 1 := by linarith
        have hq_a : q = a := by
          rw [← hrec, hw0_o, hw1_z, hw2_z]; simp
        rwa [hq_a]
      · have hs_pos : 0 < w.2.1 + w.2.2 :=
          lt_of_le_of_ne (add_nonneg hw1 hw2) (Ne.symm hs0)
        set s := w.2.1 + w.2.2
        let m : ℝ × ℝ := (w.2.1 / s) • b + (w.2.2 / s) • c
        have hmC : m ∈ triHull2D (a, b, c) := by
          refine hConvC hbC hcC (div_nonneg hw1 (le_of_lt hs_pos))
            (div_nonneg hw2 (le_of_lt hs_pos)) ?_
          rw [← add_div, div_self hs0]
        have hq_m : q = w.1 • a + s • m := by
          rw [← hrec]
          dsimp only [m]
          have hs1 : s * (w.2.1 / s) = w.2.1 := mul_div_cancel₀ w.2.1 hs0
          have hs2 : s * (w.2.2 / s) = w.2.2 := mul_div_cancel₀ w.2.2 hs0
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            linear_combination -b.1 * hs1 - c.1 * hs2
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            linear_combination -b.2 * hs1 - c.2 * hs2
        rw [hq_m]
        exact hConvC haC hmC hw0 (le_of_lt hs_pos) (by dsimp [s]; linarith)

  have hIntChar : ∀ (a b c q : ℝ × ℝ),
      det2D (b - a) (c - a) ≠ 0 →
      (q ∈ triInt2D (a, b, c) ↔
        0 < (sgrs_bary2D (a, b, c) q).1 ∧
        0 < (sgrs_bary2D (a, b, c) q).2.1 ∧
        0 ≤ (sgrs_bary2D (a, b, c) q).2.2 ∧
        0 < (sgrs_bary2D (a, b, c) q).2.2) := by
    intro a b c q hΔ
    obtain ⟨hsum, hrec⟩ := hBaryRecon a b c q hΔ
    set w := sgrs_bary2D (a, b, c) q
    constructor
    · rintro ⟨hq_hull, hq_not_edges⟩
      obtain ⟨hw0, hw1, hw2⟩ := (hHullChar a b c q hΔ).mp hq_hull
      refine ⟨?_, ?_, hw2, ?_⟩
      · rcases eq_or_lt_of_le hw0 with hw0_z | hw0_pos
        · exfalso; apply hq_not_edges; left; right
          rw [segment_eq_image]
          refine ⟨w.2.2, ⟨hw2, by linarith⟩, ?_⟩
          rw [← hrec, ← hw0_z]
          have h1 : 1 - w.2.2 = w.2.1 := by linarith
          ext <;> simp [h1]
        · exact hw0_pos
      · rcases eq_or_lt_of_le hw1 with hw1_z | hw1_pos
        · exfalso; apply hq_not_edges; right
          rw [segment_eq_image]
          refine ⟨w.1, ⟨hw0, by linarith⟩, ?_⟩
          rw [← hrec, ← hw1_z]
          have h1 : 1 - w.1 = w.2.2 := by linarith
          ext <;> simp [h1] <;> ring
        · exact hw1_pos
      · rcases eq_or_lt_of_le hw2 with hw2_z | hw2_pos
        · exfalso; apply hq_not_edges; left; left
          rw [segment_eq_image]
          refine ⟨w.2.1, ⟨hw1, by linarith⟩, ?_⟩
          rw [← hrec, ← hw2_z]
          have h1 : 1 - w.2.1 = w.1 := by linarith
          ext <;> simp [h1]
        · exact hw2_pos
    · rintro ⟨hw0, hw1, _, hw2⟩
      refine ⟨(hHullChar a b c q hΔ).mpr ⟨le_of_lt hw0, le_of_lt hw1, le_of_lt hw2⟩, ?_⟩
      rintro ((hseg_ab | hseg_bc) | hseg_ca)
      · rw [segment_eq_image] at hseg_ab
        rcases hseg_ab with ⟨θ, _, hθ_eq⟩
        have hb := hBaryUniq a b c q (1 - θ) θ 0 hΔ (by ring)
          (by rw [← hθ_eq]; ext <;> simp)
        have : w.2.2 = 0 := congrArg (fun p => p.2.2) hb
        linarith
      · rw [segment_eq_image] at hseg_bc
        rcases hseg_bc with ⟨θ, _, hθ_eq⟩
        have hb := hBaryUniq a b c q 0 (1 - θ) θ hΔ (by ring)
          (by rw [← hθ_eq]; ext <;> simp)
        have : w.1 = 0 := congrArg Prod.fst hb
        linarith
      · rw [segment_eq_image] at hseg_ca
        rcases hseg_ca with ⟨θ, _, hθ_eq⟩
        have hb := hBaryUniq a b c q θ 0 (1 - θ) hΔ (by ring)
          (by rw [← hθ_eq]; ext <;> simp <;> ring)
        have : w.2.1 = 0 := congrArg (fun p => p.2.1) hb
        linarith

  let γ : ℝ → ℝ × ℝ := fun s => (1 - s) • q_A + s • q_B

  have hFirstEdgeFlip : ∀ (a b c : ℝ × ℝ) (s₀ : ℝ),
      det2D (b - a) (c - a) ≠ 0 →
      γ s₀ ∈ openSegment ℝ a b →
      det2D (b - a) (q_B - q_A) ≠ 0 →
      ∃ (ε : ℝ) (bf : Bool),
        0 < ε ∧
        (∀ s : ℝ, s₀ - ε < s → s < s₀ → ((γ s ∈ triInt2D (a, b, c)) ↔ bf = false)) ∧
        (∀ s : ℝ, s₀ < s → s < s₀ + ε → ((γ s ∈ triInt2D (a, b, c)) ↔ bf = true)) := by
    intro a b c s₀ hΔ hCross hTrans
    rw [openSegment_eq_image] at hCross
    rcases hCross with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
    set w_dir := sgrs_bary2D (a, b, c) (a + (q_B - q_A))
    obtain ⟨hsum_dir, hrec_dir⟩ := hBaryRecon a b c (a + (q_B - q_A)) hΔ
    set μ := w_dir.2.2
    have hμ_eq : μ = det2D (b - a) (q_B - q_A) / det2D (b - a) (c - a) := by
      change det2D (b - a) ((a + (q_B - q_A)) - a) / det2D (b - a) (c - a) = _
      rw [add_sub_cancel_left]
    have hμ_ne : μ ≠ 0 := by
      rw [hμ_eq]
      exact div_ne_zero hTrans hΔ
    have hBary_γ : ∀ s : ℝ,
        sgrs_bary2D (a, b, c) (γ s) =
          ((1 - θ) + (s - s₀) * (w_dir.1 - 1),
           θ + (s - s₀) * w_dir.2.1,
           (s - s₀) * μ) := by
      intro s
      refine hBaryUniq a b c (γ s)
        ((1 - θ) + (s - s₀) * (w_dir.1 - 1))
        (θ + (s - s₀) * w_dir.2.1)
        ((s - s₀) * μ) hΔ ?_ ?_
      · change ((1 - θ) + (s - s₀) * (w_dir.1 - 1)) +
          (θ + (s - s₀) * w_dir.2.1) + (s - s₀) * w_dir.2.2 = 1
        linear_combination (s - s₀) * hsum_dir
      · have hγ_shift : γ s = γ s₀ + (s - s₀) • (q_B - q_A) := by
          dsimp only [γ]; ext <;> simp <;> ring
        have hqBA : q_B - q_A = (w_dir.1 - 1) • a + w_dir.2.1 • b + μ • c := by
          have h1 := congrArg (fun p => p - a) hrec_dir.symm
          rw [add_sub_cancel_left] at h1
          rw [h1]; dsimp only [μ]; ext <;> simp <;> ring
        rw [hγ_shift, ← hθ_eq, hqBA]
        ext <;> simp <;> ring
    let M_sl : ℝ := |w_dir.1 - 1| + |w_dir.2.1| + 1
    have hM_pos : 0 < M_sl := by
      dsimp only [M_sl]
      linarith [abs_nonneg (w_dir.1 - 1), abs_nonneg w_dir.2.1]
    let ε : ℝ := min (1 - θ) θ / M_sl
    have hε_pos : 0 < ε := div_pos (lt_min (by linarith) hθ0) hM_pos
    have hInt_near : ∀ s : ℝ, |s - s₀| < ε →
        (γ s ∈ triInt2D (a, b, c) ↔ 0 < (s - s₀) * μ) := by
      intro s hs
      rw [hIntChar a b c (γ s) hΔ, hBary_γ s]
      dsimp only
      have hprod_lt : |s - s₀| * M_sl < min (1 - θ) θ := (lt_div_iff₀ hM_pos).mp hs
      have hlt_1θ : |s - s₀| * M_sl < 1 - θ := lt_of_lt_of_le hprod_lt (min_le_left _ _)
      have hlt_θ : |s - s₀| * M_sl < θ := lt_of_lt_of_le hprod_lt (min_le_right _ _)
      have habs_s : 0 ≤ |s - s₀| := abs_nonneg _
      have hb0_abs : |(s - s₀) * (w_dir.1 - 1)| < 1 - θ := by
        rw [abs_mul]
        have hle : |s - s₀| * |w_dir.1 - 1| ≤ |s - s₀| * M_sl := by
          apply mul_le_mul_of_nonneg_left _ habs_s
          dsimp only [M_sl]
          linarith [abs_nonneg w_dir.2.1]
        linarith
      have hb1_abs : |(s - s₀) * w_dir.2.1| < θ := by
        rw [abs_mul]
        have hle : |s - s₀| * |w_dir.2.1| ≤ |s - s₀| * M_sl := by
          apply mul_le_mul_of_nonneg_left _ habs_s
          dsimp only [M_sl]
          linarith [abs_nonneg (w_dir.1 - 1)]
        linarith
      have hb0_pos : 0 < (1 - θ) + (s - s₀) * (w_dir.1 - 1) := by
        linarith [(abs_lt.mp hb0_abs).1]
      have hb1_pos : 0 < θ + (s - s₀) * w_dir.2.1 := by
        linarith [(abs_lt.mp hb1_abs).1]
      exact ⟨fun h => h.2.2.2, fun h => ⟨hb0_pos, hb1_pos, le_of_lt h, h⟩⟩
    refine ⟨ε, decide (0 < μ), hε_pos, ?_, ?_⟩
    · intro s hs_lo hs_hi
      have habs : |s - s₀| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [hInt_near s habs]
      rcases lt_or_gt_of_ne hμ_ne with hμ_neg | hμ_pos
      · have hd : decide (0 < μ) = false := decide_eq_false (not_lt.mpr (le_of_lt hμ_neg))
        rw [hd]
        exact ⟨fun _ => rfl, fun _ => mul_pos_of_neg_of_neg (by linarith) hμ_neg⟩
      · have hd : decide (0 < μ) = true := decide_eq_true hμ_pos
        rw [hd]
        have hneg : (s - s₀) * μ < 0 := mul_neg_of_neg_of_pos (by linarith) hμ_pos
        exact ⟨fun h => absurd h (not_lt.mpr (le_of_lt hneg)), fun h => Bool.noConfusion h⟩
    · intro s hs_lo hs_hi
      have habs : |s - s₀| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [hInt_near s habs]
      rcases lt_or_gt_of_ne hμ_ne with hμ_neg | hμ_pos
      · have hd : decide (0 < μ) = false := decide_eq_false (not_lt.mpr (le_of_lt hμ_neg))
        rw [hd]
        have hneg : (s - s₀) * μ < 0 := mul_neg_of_pos_of_neg (by linarith) hμ_neg
        exact ⟨fun h => absurd h (not_lt.mpr (le_of_lt hneg)), fun h => Bool.noConfusion h⟩
      · have hd : decide (0 < μ) = true := decide_eq_true hμ_pos
        rw [hd]
        exact ⟨fun _ => rfl, fun _ => mul_pos (by linarith) hμ_pos⟩

  have hRotDet : ∀ (a b c : ℝ × ℝ), det2D (c - b) (a - b) = det2D (b - a) (c - a) := by
    intro a b c; dsimp [det2D]; ring

  have hRotInt : ∀ (a b c : ℝ × ℝ), triInt2D (b, c, a) = triInt2D (a, b, c) := by
    intro a b c
    have hSet : ({b, c, a} : Set (ℝ × ℝ)) = {a, b, c} := by
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hEdges : triEdges2D (b, c, a) = triEdges2D (a, b, c) := by
      ext p; simp only [triEdges2D, Set.mem_union]; tauto
    dsimp only [triInt2D, triHull2D]
    rw [hSet, hEdges]

  have hTriEdgeFlip : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (s₀ : ℝ) (e : (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      (e = (T.1, T.2.1) ∨ e = (T.2.1, T.2.2) ∨ e = (T.2.2, T.1)) →
      γ s₀ ∈ openSegment ℝ e.1 e.2 →
      det2D (e.2 - e.1) (q_B - q_A) ≠ 0 →
      ∃ (ε : ℝ) (bf : Bool),
        0 < ε ∧
        (∀ s : ℝ, s₀ - ε < s → s < s₀ → ((γ s ∈ triInt2D T) ↔ bf = false)) ∧
        (∀ s : ℝ, s₀ < s → s < s₀ + ε → ((γ s ∈ triInt2D T) ↔ bf = true)) := by
    rintro ⟨a, b, c⟩ s₀ e hΔ hEdge hCross hTrans
    rcases hEdge with heq | heq | heq
    · rw [heq] at hCross hTrans
      exact hFirstEdgeFlip a b c s₀ hΔ hCross hTrans
    · rw [heq] at hCross hTrans
      have hΔ' : det2D (c - b) (a - b) ≠ 0 := by rwa [hRotDet]
      obtain ⟨ε, bf, hε, hL, hR⟩ := hFirstEdgeFlip b c a s₀ hΔ' hCross hTrans
      simp only [hRotInt a b c] at hL hR
      exact ⟨ε, bf, hε, hL, hR⟩
    · rw [heq] at hCross hTrans
      have hΔ' : det2D (a - c) (b - c) ≠ 0 := by rwa [hRotDet b c a, hRotDet a b c]
      obtain ⟨ε, bf, hε, hL, hR⟩ := hFirstEdgeFlip c a b s₀ hΔ' hCross hTrans
      simp only [hRotInt b c a, hRotInt a b c] at hL hR
      exact ⟨ε, bf, hε, hL, hR⟩

  let B : Set ℝ := {s : ℝ | γ s ∈ sgrs_projEdgeShadow τ K_sig}

  have hDetγZero : ∀ s : ℝ, det2D (q_A - q_B) (γ s - q_B) = 0 := by
    intro s; dsimp [γ, det2D]; ring

  have hNotBad : ∀ s : ℝ, γ s ∉ sgrs_badPts2D τ K_sig := by
    intro s hb
    exact hMissBad (γ s) hb (hDetγZero s)

  have hEdgeEndBad : ∀ e ∈ annDirEdges K_sig,
      sgrs_proj τ e.1 ∈ sgrs_badPts2D τ K_sig ∧
      sgrs_proj τ e.2 ∈ sgrs_badPts2D τ K_sig := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, he_mem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
    have hv : e.1 ∈ sgrs_allVerts K_sig ∧ e.2 ∈ sgrs_allVerts K_sig := by
      rcases he_mem with heq | heq | heq
      · rw [heq]; exact ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩⟩
      · rw [heq]; exact ⟨⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
      · rw [heq]; exact ⟨⟨t, ht, Or.inr (Or.inr rfl)⟩, ⟨t, ht, Or.inl rfl⟩⟩
    exact ⟨Or.inl (Set.mem_image_of_mem _ hv.1), Or.inl (Set.mem_image_of_mem _ hv.2)⟩

  have hTransEdge : ∀ e ∈ annDirEdges K_sig, ∀ s : ℝ,
      γ s ∈ segment ℝ (sgrs_proj τ e.1) (sgrs_proj τ e.2) →
      det2D (sgrs_proj τ e.2 - sgrs_proj τ e.1) (q_B - q_A) ≠ 0 := by
    intro e he s hs hZero
    have hpu_bad : sgrs_proj τ e.1 ∈ sgrs_badPts2D τ K_sig := (hEdgeEndBad e he).1
    have hMissU : det2D (q_A - q_B) (sgrs_proj τ e.1 - q_B) ≠ 0 := hMissBad _ hpu_bad
    rw [segment_eq_image] at hs
    rcases hs with ⟨β, _, hβ_eq⟩
    dsimp only at hβ_eq
    set pu := sgrs_proj τ e.1
    set pv := sgrs_proj τ e.2
    have hid : det2D (q_A - q_B) (pu - q_B) + β * det2D (pv - pu) (q_B - q_A) =
        det2D (q_A - q_B) (((1 - β) • pu + β • pv) - q_B) := by
      dsimp [det2D]; ring
    rw [hβ_eq, hDetγZero s, hZero, mul_zero, add_zero] at hid
    exact hMissU hid

  have hB_fin : B.Finite := by
    let E_set : Set (R3 × R3) := {e | e ∈ annDirEdges K_sig}
    have hFinE : E_set.Finite := List.finite_toSet (annDirEdges K_sig)
    let S_edge : (R3 × R3) → Set ℝ := fun e =>
      {s : ℝ | γ s ∈ segment ℝ (sgrs_proj τ e.1) (sgrs_proj τ e.2)}
    have hSub_edge : ∀ e ∈ E_set, (S_edge e).Subsingleton := by
      intro e he s₁ hs₁ s₂ hs₂
      have hTr : det2D (sgrs_proj τ e.2 - sgrs_proj τ e.1) (q_B - q_A) ≠ 0 :=
        hTransEdge e he s₁ hs₁
      set pu := sgrs_proj τ e.1
      set pv := sgrs_proj τ e.2
      change γ s₁ ∈ segment ℝ pu pv at hs₁
      change γ s₂ ∈ segment ℝ pu pv at hs₂
      rw [segment_eq_image] at hs₁ hs₂
      rcases hs₁ with ⟨β₁, _, hβ₁⟩
      rcases hs₂ with ⟨β₂, _, hβ₂⟩
      dsimp only at hβ₁ hβ₂
      have hid1 : (s₁ - s₂) * det2D (pv - pu) (q_B - q_A) =
          det2D (pv - pu) (γ s₁ - γ s₂) := by
        dsimp [γ, det2D]; ring
      have hid2 : det2D (pv - pu) (((1 - β₁) • pu + β₁ • pv) - ((1 - β₂) • pu + β₂ • pv)) = 0 := by
        dsimp [det2D]; ring
      rw [← hβ₁, ← hβ₂, hid2] at hid1
      rcases mul_eq_zero.mp hid1 with hsub | hdet
      · linarith
      · exact absurd hdet hTr
    have hB_sub : B ⊆ ⋃ e ∈ E_set, S_edge e := by
      rintro s ⟨e, he, hs⟩
      exact Set.mem_biUnion he hs
    exact (hFinE.biUnion fun e he => (hSub_edge e he).finite).subset hB_sub

  have hProjLin : ∀ (x y : R3) (α β : ℝ),
      sgrs_proj τ (α • x + β • y) = α • sgrs_proj τ x + β • sgrs_proj τ y := by
    intro x y α β
    ext <;> simp [sgrs_proj] <;> ring

  have hLiftSegEdge : ∀ (q₀ : ℝ × ℝ),
      q₀ ∉ sgrs_badPts2D τ K_sig →
      ∀ t ∈ K_sig, ∀ e ∈ sgrs_triDirEdges t,
      q₀ ∈ segment ℝ (sgrs_proj τ e.1) (sgrs_proj τ e.2) →
      ∃ w : R3,
        sgrs_proj τ w = q₀ ∧
        w ∈ annTriSet t ∧
        w ∈ surfTriEdges t ∧
        w ∈ sgrs_edgeLine3D e := by
    intro q₀ hq_not_bad t ht e he hq_seg
    have he_dir : e ∈ annDirEdges K_sig := List.mem_flatMap.mpr ⟨t, ht, he⟩
    obtain ⟨he1_bad, he2_bad⟩ := hEdgeEndBad e he_dir
    rw [segment_eq_image] at hq_seg
    rcases hq_seg with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
    dsimp only at hθ_eq
    let w : R3 := (1 - θ) • e.1 + θ • e.2
    have hw_proj : sgrs_proj τ w = q₀ := by
      dsimp only [w]
      rw [hProjLin, hθ_eq]
    have hw_seg : w ∈ segment ℝ e.1 e.2 := by
      rw [segment_eq_image]
      exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have he_mem : e = (t.1, t.2.1) ∨ e = (t.2.1, t.2.2) ∨ e = (t.2.2, t.1) := by
      simpa [sgrs_triDirEdges] using he
    have hw_tri_and_edges : w ∈ annTriSet t ∧ w ∈ surfTriEdges t := by
      have ht1 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have ht2 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have ht3 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have hConvT : Convex ℝ (annTriSet t) := convex_convexHull ℝ _
      rcases he_mem with heq | heq | heq
      · rw [heq] at hw_seg
        exact ⟨hConvT.segment_subset ht1 ht2 hw_seg, Or.inl (Or.inl hw_seg)⟩
      · rw [heq] at hw_seg
        exact ⟨hConvT.segment_subset ht2 ht3 hw_seg, Or.inl (Or.inr hw_seg)⟩
      · rw [heq] at hw_seg
        exact ⟨hConvT.segment_subset ht3 ht1 hw_seg, Or.inr hw_seg⟩
    have hw_line : w ∈ sgrs_edgeLine3D e := by
      refine ⟨θ, ?_⟩
      dsimp only [w]
      rw [sub_smul, one_smul, smul_sub]
      abel
    exact ⟨w, hw_proj, hw_tri_and_edges.1, hw_tri_and_edges.2, hw_line⟩

  have hCleanShadowIso : ∀ (q₀ : ℝ × ℝ),
      q₀ ∈ sgrs_projEdgeShadow τ K_sig →
      q₀ ∉ sgrs_badPts2D τ K_sig →
      ∃ (t₁ t₂ : AnnTri3) (e₁ e₂ : R3 × R3),
        t₁ ∈ K_sig ∧ t₂ ∈ K_sig ∧ t₁ ≠ t₂ ∧
        e₁ ∈ sgrs_triDirEdges t₁ ∧ e₂ ∈ sgrs_triDirEdges t₂ ∧
        q₀ ∈ openSegment ℝ (sgrs_proj τ e₁.1) (sgrs_proj τ e₁.2) ∧
        q₀ ∈ openSegment ℝ (sgrs_proj τ e₂.1) (sgrs_proj τ e₂.2) ∧
        q₀ ∈ triHull2D (sgrs_projTri τ t₁) ∧
        sgrs_triHeight τ t₁ q₀ = sgrs_triHeight τ t₂ q₀ ∧
        (∀ t ∈ K_sig, t ≠ t₁ → t ≠ t₂ → q₀ ∉ triEdges2D (sgrs_projTri τ t)) := by
    intro q₀ hq_in hq_not_bad
    rcases hq_in with ⟨e₀, he₀_dir, hq_seg₀⟩
    rcases List.mem_flatMap.mp he₀_dir with ⟨t₀, ht₀, he₀_tri⟩
    have he₀_edges : e₀ ∈ sgrs_triDirEdges t₀ := he₀_tri
    obtain ⟨z_star, hz_proj, hz_tri₀, hz_edges₀, _⟩ :=
      hLiftSegEdge q₀ hq_not_bad t₀ ht₀ e₀ he₀_edges hq_seg₀
    have hz_not_vert : z_star ∉ sgrs_allVerts K_sig := by
      intro hzv
      exact hq_not_bad (Or.inl ⟨z_star, hzv, hz_proj⟩)
    obtain ⟨t₁, t₂, e₁, e₂, _κ, ht₁, ht₂, ht12, he₁, he₂, _, hOnly12, hz_open₁, hz_open₂, _⟩ :=
      hReady.2.2.2.2 z_star ⟨⟨t₀, ht₀, hz_tri₀⟩, hz_not_vert⟩ ⟨t₀, ht₀, hz_edges₀⟩
    rw [openSegment_eq_image] at hz_open₁ hz_open₂
    rcases hz_open₁ with ⟨θ₁, hθ₁, hz_eq₁⟩
    rcases hz_open₂ with ⟨θ₂, hθ₂, hz_eq₂⟩
    dsimp only at hz_eq₁ hz_eq₂
    have hq_open₁ : q₀ ∈ openSegment ℝ (sgrs_proj τ e₁.1) (sgrs_proj τ e₁.2) := by
      rw [openSegment_eq_image]
      refine ⟨θ₁, hθ₁, ?_⟩
      dsimp only
      rw [← hProjLin, hz_eq₁, hz_proj]
    have hq_open₂ : q₀ ∈ openSegment ℝ (sgrs_proj τ e₂.1) (sgrs_proj τ e₂.2) := by
      rw [openSegment_eq_image]
      refine ⟨θ₂, hθ₂, ?_⟩
      dsimp only
      rw [← hProjLin, hz_eq₂, hz_proj]
    have hz_line₁ : z_star ∈ sgrs_edgeLine3D e₁ := by
      refine ⟨θ₁, ?_⟩
      rw [← hz_eq₁, sub_smul, one_smul, smul_sub]
      abel
    have hz_in_t₁ : z_star ∈ annTriSet t₁ := (hOnly12 t₁ ht₁).mpr (Or.inl rfl)
    have hz_in_t₂ : z_star ∈ annTriSet t₂ := (hOnly12 t₂ ht₂).mpr (Or.inr rfl)
    have hOnTri₁ := (hReady.2.1 t₁ ht₁).2.2.2.2.2.2.2.2 z_star hz_in_t₁
    have hOnTri₂ := (hReady.2.1 t₂ ht₂).2.2.2.2.2.2.2.2 z_star hz_in_t₂
    have hq_hull₁ : q₀ ∈ triHull2D (sgrs_projTri τ t₁) := by
      simpa only [hz_proj] using hOnTri₁.2.2.1
    have hht_eq : sgrs_triHeight τ t₁ q₀ = sgrs_triHeight τ t₂ q₀ := by
      have hh1 : sgrs_triHeight τ t₁ q₀ = z_star 0 := by
        simpa only [hz_proj] using hOnTri₁.2.1
      have hh2 : sgrs_triHeight τ t₂ q₀ = z_star 0 := by
        simpa only [hz_proj] using hOnTri₂.2.1
      exact hh1.trans hh2.symm
    refine ⟨t₁, t₂, e₁, e₂, ht₁, ht₂, ht12, he₁, he₂, hq_open₁, hq_open₂, hq_hull₁, hht_eq, ?_⟩
    intro t ht hne1 hne2 hq_edges_t
    have hex_e : ∃ e ∈ sgrs_triDirEdges t, q₀ ∈ segment ℝ (sgrs_proj τ e.1) (sgrs_proj τ e.2) := by
      rcases hq_edges_t with (hs12 | hs23) | hs31
      · exact ⟨(t.1, t.2.1), by simp [sgrs_triDirEdges], hs12⟩
      · exact ⟨(t.2.1, t.2.2), by simp [sgrs_triDirEdges], hs23⟩
      · exact ⟨(t.2.2, t.1), by simp [sgrs_triDirEdges], hs31⟩
    rcases hex_e with ⟨e, he_t, hq_seg_e⟩
    obtain ⟨w_star, hw_proj, hw_tri, _, hw_line⟩ :=
      hLiftSegEdge q₀ hq_not_bad t ht e he_t hq_seg_e
    have he₁_dir : e₁ ∈ annDirEdges K_sig := List.mem_flatMap.mpr ⟨t₁, ht₁, he₁⟩
    have he_dir : e ∈ annDirEdges K_sig := List.mem_flatMap.mpr ⟨t, ht, he_t⟩
    by_cases hsame : sgrs_sameLine3D e₁ e
    · have hLineEq : sgrs_edgeLine3D e₁ = sgrs_edgeLine3D e :=
        (hReady.2.2.2.1 e₁ he₁_dir e he_dir).1 hsame
      have hw_line₁ : w_star ∈ sgrs_edgeLine3D e₁ := hLineEq.symm ▸ hw_line
      have hInj : Set.InjOn (sgrs_proj τ) (sgrs_edgeLine3D e₁) :=
        (hReady.2.2.1 e₁ he₁_dir).2.2
      have hwz : w_star = z_star := hInj hw_line₁ hz_line₁ (hw_proj.trans hz_proj.symm)
      rcases (hOnly12 t ht).mp (hwz ▸ hw_tri) with rfl | rfl
      · exact hne1 rfl
      · exact hne2 rfl
    · have hq_shadow : q₀ ∈ sgrs_projEdgeShadow τ K_sig := ⟨e₀, he₀_dir, hq_seg₀⟩
      have hbad : q₀ ∈ sgrs_badPts2D τ K_sig :=
        Or.inr ⟨hq_shadow, e₁, he₁_dir, e, he_dir, hsame,
          ⟨z_star, hz_line₁, hz_proj⟩, ⟨w_star, hw_line, hw_proj⟩⟩
      exact hq_not_bad hbad

  have hCont_γ : Continuous γ := by
    dsimp only [γ]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)

  have hγ0 : γ 0 = q_A := by dsimp [γ]; simp
  have hγ1 : γ 1 = q_B := by dsimp [γ]; simp

  have h0_out_B : (0 : ℝ) ∉ B := by
    change γ 0 ∉ sgrs_projEdgeShadow τ K_sig
    rwa [hγ0]
  have h1_out_B : (1 : ℝ) ∉ B := by
    change γ 1 ∉ sgrs_projEdgeShadow τ K_sig
    rwa [hγ1]

  have hSqEqBall : sgrs_openSq2 q_c δ = Metric.ball q_c δ := by
    ext q
    simp [sgrs_openSq2, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff]

  have hγ_in_sq : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, γ s₀ ∈ sgrs_openSq2 q_c δ := by
    intro s₀ hs₀
    have hmem_seg : γ s₀ ∈ segment ℝ q_A q_B := by
      rw [segment_eq_image]
      exact ⟨s₀, hs₀, rfl⟩
    rw [hSqEqBall] at hqA_sq hqB_sq ⊢
    exact (convex_ball q_c δ).segment_subset hqA_sq hqB_sq hmem_seg

  have hNonEdgeOpen : ∀ (s₀ : ℝ), s₀ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ t ∈ K_sig, γ s₀ ∉ triEdges2D (sgrs_projTri τ t) →
      ∃ U : Set ℝ, IsOpen U ∧ s₀ ∈ U ∧
        ∀ s ∈ U, sgrs_triHit2D τ t y₀ (γ s) = sgrs_triHit2D τ t y₀ (γ s₀) := by
    intro s₀ hs₀ t ht hNotEdges
    obtain ⟨_, hOpenInt, hClosedHull, _, hContHt, _⟩ := hReady.2.1 t ht
    have hContHtγ : Continuous (fun s => sgrs_triHeight τ t (γ s)) := hContHt.comp hCont_γ
    by_cases hHull : γ s₀ ∈ triHull2D (sgrs_projTri τ t)
    · have hInt₀ : γ s₀ ∈ triInt2D (sgrs_projTri τ t) := ⟨hHull, hNotEdges⟩
      have hHtNe : sgrs_triHeight τ t (γ s₀) ≠ y₀ :=
        hNoSheet t ht (γ s₀) (hγ_in_sq s₀ hs₀) hHull
      rcases lt_or_gt_of_ne hHtNe with hlt | hgt
      · let U : Set ℝ := {s : ℝ | sgrs_triHeight τ t (γ s) < y₀}
        refine ⟨U, isOpen_lt hContHtγ continuous_const, hlt, ?_⟩
        intro s hsU
        have hs_lt : sgrs_triHeight τ t (γ s) < y₀ := hsU
        rw [hTriHit_neg t (γ s) (fun h => by linarith [h.2]),
            hTriHit_neg t (γ s₀) (fun h => by linarith [h.2])]
      · let U : Set ℝ := γ ⁻¹' triInt2D (sgrs_projTri τ t) ∩
          {s : ℝ | y₀ < sgrs_triHeight τ t (γ s)}
        refine ⟨U, (hOpenInt.preimage hCont_γ).inter (isOpen_lt continuous_const hContHtγ),
          ⟨hInt₀, hgt⟩, ?_⟩
        intro s hsU
        rw [hTriHit_pos t (γ s) ⟨hsU.1, hsU.2⟩, hTriHit_pos t (γ s₀) ⟨hInt₀, hgt⟩]
    · let U : Set ℝ := γ ⁻¹' (triHull2D (sgrs_projTri τ t))ᶜ
      refine ⟨U, (isOpen_compl_iff.mpr hClosedHull).preimage hCont_γ, hHull, ?_⟩
      intro s hsU
      have hs_not_hull : γ s ∉ triHull2D (sgrs_projTri τ t) := hsU
      rw [hTriHit_neg t (γ s) (fun h => hs_not_hull h.1.1),
          hTriHit_neg t (γ s₀) (fun h => hHull h.1.1)]

  let g : ℝ → ZMod 2 := fun s => sgrs_shadowParityZ2 τ K_sig y₀ (γ s)

  have hLocConst : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1,
      ∃ (ε : ℝ) (c : ZMod 2), 0 < ε ∧ ∀ s : ℝ, |s - s₀| < ε → s ∉ B → g s = c := by
    intro s₀ hs₀
    by_cases hs₀_B : s₀ ∈ B
    · obtain ⟨t₁, t₂, e₁, e₂, ht₁, ht₂, ht12, he₁, he₂, hq_open₁, hq_open₂,
          hq_hull₁, hht_eq, hOtherNoEdge⟩ :=
        hCleanShadowIso (γ s₀) hs₀_B (hNotBad s₀)
      have he₁_dir : e₁ ∈ annDirEdges K_sig := List.mem_flatMap.mpr ⟨t₁, ht₁, he₁⟩
      have he₂_dir : e₂ ∈ annDirEdges K_sig := List.mem_flatMap.mpr ⟨t₂, ht₂, he₂⟩
      have hTrans₁ : det2D (sgrs_proj τ e₁.2 - sgrs_proj τ e₁.1) (q_B - q_A) ≠ 0 :=
        hTransEdge e₁ he₁_dir s₀ (openSegment_subset_segment ℝ _ _ hq_open₁)
      have hTrans₂ : det2D (sgrs_proj τ e₂.2 - sgrs_proj τ e₂.1) (q_B - q_A) ≠ 0 :=
        hTransEdge e₂ he₂_dir s₀ (openSegment_subset_segment ℝ _ _ hq_open₂)
      have hProjEdgeMem : ∀ (t : AnnTri3) (e : R3 × R3), e ∈ sgrs_triDirEdges t →
          let T := sgrs_projTri τ t
          (sgrs_proj τ e.1, sgrs_proj τ e.2) = (T.1, T.2.1) ∨
          (sgrs_proj τ e.1, sgrs_proj τ e.2) = (T.2.1, T.2.2) ∨
          (sgrs_proj τ e.1, sgrs_proj τ e.2) = (T.2.2, T.1) := by
        intro t e he
        simp only [sgrs_triDirEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with heq | heq | heq <;> rw [heq] <;> simp [sgrs_projTri]
      obtain ⟨ε₁, b₁, hε₁_pos, hFlipL₁, hFlipR₁⟩ :=
        hTriEdgeFlip (sgrs_projTri τ t₁) s₀ (sgrs_proj τ e₁.1, sgrs_proj τ e₁.2)
          (hReady.2.1 t₁ ht₁).1 (hProjEdgeMem t₁ e₁ he₁) hq_open₁ hTrans₁
      obtain ⟨ε₂, b₂, hε₂_pos, hFlipL₂, hFlipR₂⟩ :=
        hTriEdgeFlip (sgrs_projTri τ t₂) s₀ (sgrs_proj τ e₂.1, sgrs_proj τ e₂.2)
          (hReady.2.1 t₂ ht₂).1 (hProjEdgeMem t₂ e₂ he₂) hq_open₂ hTrans₂
      let S_rest : Finset AnnTri3 := (K_sig.toFinset.erase t₁).erase t₂
      have hRestOpen : ∀ t : AnnTri3,
          ∃ U : Set ℝ, IsOpen U ∧ s₀ ∈ U ∧
            (t ∈ S_rest → ∀ s ∈ U, sgrs_triHit2D τ t y₀ (γ s) = sgrs_triHit2D τ t y₀ (γ s₀)) := by
        intro t
        by_cases ht_er : t ∈ S_rest
        · rcases Finset.mem_erase.mp ht_er with ⟨hne2, ht_er1⟩
          rcases Finset.mem_erase.mp ht_er1 with ⟨hne1, ht_fin⟩
          obtain ⟨U, hUo, hsU, hEq⟩ := hNonEdgeOpen s₀ hs₀ t (List.mem_toFinset.mp ht_fin)
            (hOtherNoEdge t (List.mem_toFinset.mp ht_fin) hne1 hne2)
          exact ⟨U, hUo, hsU, fun _ => hEq⟩
        · exact ⟨Set.univ, isOpen_univ, Set.mem_univ s₀, fun h => absurd h ht_er⟩
      choose U_of hU_open hs₀_U hU_eq using hRestOpen
      let U_rest : Set ℝ := ⋂ t ∈ S_rest, U_of t
      have hOpen_Urest : IsOpen U_rest :=
        isOpen_biInter_finset fun t _ => hU_open t
      have hs₀_Urest : s₀ ∈ U_rest :=
        Set.mem_biInter fun t _ => hs₀_U t
      set h_star := sgrs_triHeight τ t₁ (γ s₀)
      have hh_ne : h_star ≠ y₀ := hNoSheet t₁ ht₁ (γ s₀) (hγ_in_sq s₀ hs₀) hq_hull₁
      have hContHt₁ : Continuous (fun s => sgrs_triHeight τ t₁ (γ s)) :=
        (hReady.2.1 t₁ ht₁).2.2.2.2.1.comp hCont_γ
      have hContHt₂ : Continuous (fun s => sgrs_triHeight τ t₂ (γ s)) :=
        (hReady.2.1 t₂ ht₂).2.2.2.2.1.comp hCont_γ
      have hHtOpen : ∃ U_ht : Set ℝ, IsOpen U_ht ∧ s₀ ∈ U_ht ∧
          ∀ s ∈ U_ht,
            ((y₀ < sgrs_triHeight τ t₁ (γ s)) ↔ y₀ < h_star) ∧
            ((y₀ < sgrs_triHeight τ t₂ (γ s)) ↔ y₀ < h_star) := by
        rcases lt_or_gt_of_ne hh_ne with hlt | hgt
        · let U_ht : Set ℝ :=
            {s | sgrs_triHeight τ t₁ (γ s) < y₀} ∩ {s | sgrs_triHeight τ t₂ (γ s) < y₀}
          have hs₀_ht : s₀ ∈ U_ht :=
            ⟨hlt, show sgrs_triHeight τ t₂ (γ s₀) < y₀ by rw [← hht_eq]; exact hlt⟩
          refine ⟨U_ht, (isOpen_lt hContHt₁ continuous_const).inter
            (isOpen_lt hContHt₂ continuous_const), hs₀_ht, ?_⟩
          intro s hs_ht
          have h1 : sgrs_triHeight τ t₁ (γ s) < y₀ := hs_ht.1
          have h2 : sgrs_triHeight τ t₂ (γ s) < y₀ := hs_ht.2
          exact ⟨⟨fun h => absurd h (not_lt.mpr (le_of_lt h1)),
                   fun h => absurd h (not_lt.mpr (le_of_lt hlt))⟩,
                 ⟨fun h => absurd h (not_lt.mpr (le_of_lt h2)),
                   fun h => absurd h (not_lt.mpr (le_of_lt hlt))⟩⟩
        · let U_ht : Set ℝ :=
            {s | y₀ < sgrs_triHeight τ t₁ (γ s)} ∩ {s | y₀ < sgrs_triHeight τ t₂ (γ s)}
          have hs₀_ht : s₀ ∈ U_ht :=
            ⟨hgt, show y₀ < sgrs_triHeight τ t₂ (γ s₀) by rw [← hht_eq]; exact hgt⟩
          refine ⟨U_ht, (isOpen_lt continuous_const hContHt₁).inter
            (isOpen_lt continuous_const hContHt₂), hs₀_ht, ?_⟩
          intro s hs_ht
          exact ⟨⟨fun _ => hgt, fun _ => hs_ht.1⟩, ⟨fun _ => hgt, fun _ => hs_ht.2⟩⟩
      obtain ⟨U_ht, hOpen_Uht, hs₀_Uht, hUht_iff⟩ := hHtOpen
      obtain ⟨ε_bg, hε_bg_pos, hBall_bg⟩ :=
        Metric.isOpen_iff.mp (hOpen_Urest.inter hOpen_Uht) s₀ ⟨hs₀_Urest, hs₀_Uht⟩
      let ε : ℝ := min ε₁ (min ε₂ ε_bg)
      have hε_pos : 0 < ε := lt_min hε₁_pos (lt_min hε₂_pos hε_bg_pos)
      let zOfBool : Bool → ZMod 2 := fun b => if b then 1 else 0
      have hZBoolFlip : ∀ x y : Bool, zOfBool (!x) + zOfBool (!y) = zOfBool x + zOfBool y := by
        intro x y; cases x <;> cases y <;> decide
      let c_pair : ZMod 2 := if y₀ < h_star then zOfBool b₁ + zOfBool b₂ else 0
      let c_out : ZMod 2 := c_pair + ∑ t ∈ S_rest, sgrs_triHit2D τ t y₀ (γ s₀)
      refine ⟨ε, c_out, hε_pos, ?_⟩
      intro s hs_abs hs_not_B
      have hs_ne : s ≠ s₀ := fun heq => hs_not_B (heq ▸ hs₀_B)
      have hs_lt_ε₁ : |s - s₀| < ε₁ := lt_of_lt_of_le hs_abs (min_le_left _ _)
      have hs_lt_ε₂ : |s - s₀| < ε₂ :=
        lt_of_lt_of_le hs_abs (le_trans (min_le_right _ _) (min_le_left _ _))
      have hs_lt_bg : |s - s₀| < ε_bg :=
        lt_of_lt_of_le hs_abs (le_trans (min_le_right _ _) (min_le_right _ _))
      have hs_ball : s ∈ Metric.ball s₀ ε_bg := by
        rwa [Metric.mem_ball, Real.dist_eq]
      obtain ⟨hs_Urest, hs_Uht⟩ := hBall_bg hs_ball
      have hRestSum : ∑ t ∈ S_rest, sgrs_triHit2D τ t y₀ (γ s) =
          ∑ t ∈ S_rest, sgrs_triHit2D τ t y₀ (γ s₀) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        exact hU_eq t ht s (Set.mem_iInter.mp (Set.mem_iInter.mp hs_Urest t) ht)
      have ht₁_fin : t₁ ∈ K_sig.toFinset := List.mem_toFinset.mpr ht₁
      have ht₂_er : t₂ ∈ K_sig.toFinset.erase t₁ :=
        Finset.mem_erase.mpr ⟨ht12.symm, List.mem_toFinset.mpr ht₂⟩
      have hSplitSum : g s =
          (sgrs_triHit2D τ t₁ y₀ (γ s) + sgrs_triHit2D τ t₂ y₀ (γ s)) +
          ∑ t ∈ S_rest, sgrs_triHit2D τ t y₀ (γ s₀) := by
        dsimp only [g]
        rw [hShadowSum_eq, ← Finset.add_sum_erase K_sig.toFinset _ ht₁_fin,
            ← Finset.add_sum_erase (K_sig.toFinset.erase t₁) _ ht₂_er,
            hRestSum, ← add_assoc]
      rw [hSplitSum]
      dsimp only [c_out]
      congr 1
      obtain ⟨hHt_iff₁, hHt_iff₂⟩ := hUht_iff s hs_Uht
      by_cases hy_lt : y₀ < h_star
      · have hy₁ : y₀ < sgrs_triHeight τ t₁ (γ s) := hHt_iff₁.mpr hy_lt
        have hy₂ : y₀ < sgrs_triHeight τ t₂ (γ s) := hHt_iff₂.mpr hy_lt
        have hc_eq : c_pair = zOfBool b₁ + zOfBool b₂ := if_pos hy_lt
        rw [hc_eq]
        have hHitBool : ∀ (t : AnnTri3) (b_t : Bool),
            y₀ < sgrs_triHeight τ t (γ s) →
            ((γ s ∈ triInt2D (sgrs_projTri τ t)) ↔ b_t = true) →
            sgrs_triHit2D τ t y₀ (γ s) = zOfBool b_t := by
          intro t b_t hy_t hiff_b
          cases b_t
          · dsimp [zOfBool]
            exact hTriHit_neg t (γ s) (fun h => Bool.noConfusion (hiff_b.mp h.1))
          · dsimp [zOfBool]
            exact hTriHit_pos t (γ s) ⟨hiff_b.mpr rfl, hy_t⟩
        rcases lt_or_gt_of_ne hs_ne with hs_lt | hs_gt
        · rcases abs_lt.mp hs_lt_ε₁ with ⟨h1_lo, _⟩
          rcases abs_lt.mp hs_lt_ε₂ with ⟨h2_lo, _⟩
          have hiff₁ : (γ s ∈ triInt2D (sgrs_projTri τ t₁)) ↔ (!b₁) = true := by
            rw [hFlipL₁ s (by linarith) hs_lt]; cases b₁ <;> simp
          have hiff₂ : (γ s ∈ triInt2D (sgrs_projTri τ t₂)) ↔ (!b₂) = true := by
            rw [hFlipL₂ s (by linarith) hs_lt]; cases b₂ <;> simp
          rw [hHitBool t₁ (!b₁) hy₁ hiff₁, hHitBool t₂ (!b₂) hy₂ hiff₂]
          exact hZBoolFlip b₁ b₂
        · rcases abs_lt.mp hs_lt_ε₁ with ⟨_, h1_hi⟩
          rcases abs_lt.mp hs_lt_ε₂ with ⟨_, h2_hi⟩
          have hiff₁ : (γ s ∈ triInt2D (sgrs_projTri τ t₁)) ↔ b₁ = true :=
            hFlipR₁ s hs_gt (by linarith)
          have hiff₂ : (γ s ∈ triInt2D (sgrs_projTri τ t₂)) ↔ b₂ = true :=
            hFlipR₂ s hs_gt (by linarith)
          rw [hHitBool t₁ b₁ hy₁ hiff₁, hHitBool t₂ b₂ hy₂ hiff₂]
      · have hny₁ : ¬ (y₀ < sgrs_triHeight τ t₁ (γ s)) := fun h => hy_lt (hHt_iff₁.mp h)
        have hny₂ : ¬ (y₀ < sgrs_triHeight τ t₂ (γ s)) := fun h => hy_lt (hHt_iff₂.mp h)
        have hc_eq : c_pair = 0 := if_neg hy_lt
        rw [hc_eq,
            hTriHit_neg t₁ (γ s) (fun h => hny₁ h.2),
            hTriHit_neg t₂ (γ s) (fun h => hny₂ h.2),
            add_zero]
    · have hAllOpen : ∀ t : AnnTri3,
          ∃ U : Set ℝ, IsOpen U ∧ s₀ ∈ U ∧
            (t ∈ K_sig.toFinset →
              ∀ s ∈ U, sgrs_triHit2D τ t y₀ (γ s) = sgrs_triHit2D τ t y₀ (γ s₀)) := by
        intro t
        by_cases ht_fin : t ∈ K_sig.toFinset
        · have ht : t ∈ K_sig := List.mem_toFinset.mp ht_fin
          have hNotE : γ s₀ ∉ triEdges2D (sgrs_projTri τ t) := by
            intro hEdges
            apply hs₀_B
            rcases hEdges with (hs12 | hs23) | hs31
            · exact ⟨(t.1, t.2.1), List.mem_flatMap.mpr ⟨t, ht, by simp⟩, hs12⟩
            · exact ⟨(t.2.1, t.2.2), List.mem_flatMap.mpr ⟨t, ht, by simp⟩, hs23⟩
            · exact ⟨(t.2.2, t.1), List.mem_flatMap.mpr ⟨t, ht, by simp⟩, hs31⟩
          obtain ⟨U, hUo, hsU, hEq⟩ := hNonEdgeOpen s₀ hs₀ t ht hNotE
          exact ⟨U, hUo, hsU, fun _ => hEq⟩
        · exact ⟨Set.univ, isOpen_univ, Set.mem_univ s₀, fun h => absurd h ht_fin⟩
      choose U_of hU_open hs₀_U hU_eq using hAllOpen
      let U_all : Set ℝ := ⋂ t ∈ K_sig.toFinset, U_of t
      have hOpen_Uall : IsOpen U_all :=
        isOpen_biInter_finset fun t _ => hU_open t
      have hs₀_Uall : s₀ ∈ U_all :=
        Set.mem_biInter fun t _ => hs₀_U t
      obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen_Uall s₀ hs₀_Uall
      refine ⟨ε, g s₀, hε_pos, ?_⟩
      intro s hs_abs _
      have hs_ball : s ∈ Metric.ball s₀ ε := by
        rwa [Metric.mem_ball, Real.dist_eq]
      have hs_Uall : s ∈ U_all := hBall hs_ball
      dsimp only [g]
      rw [hShadowSum_eq, hShadowSum_eq]
      refine Finset.sum_congr rfl fun t ht => ?_
      exact hU_eq t ht s (Set.mem_iInter.mp (Set.mem_iInter.mp hs_Uall t) ht)

  let W : ZMod 2 → Set ℝ := fun c =>
    {s₀ : ℝ | ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, |s - s₀| < ε → s ∉ B → g s = c}

  have hOpenW : ∀ c : ZMod 2, IsOpen (W c) := by
    intro c
    rw [Metric.isOpen_iff]
    rintro s₀ ⟨ε, hε_pos, hε⟩
    refine ⟨ε / 2, by linarith, ?_⟩
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    refine ⟨ε / 2, by linarith, ?_⟩
    intro s hs hs_not_B
    have htri : |s - s₀| < ε := by
      have h1 : s - s₀ = (s - t) + (t - s₀) := by ring
      have h2 : |(s - t) + (t - s₀)| ≤ |s - t| + |t - s₀| := abs_add_le _ _
      rw [h1]; linarith
    exact hε s htri hs_not_B

  have hZMod2_ne : ∀ x : ZMod 2, x ≠ x + 1 := by decide
  have hZMod2_dich : ∀ x y : ZMod 2, x = y ∨ x = y + 1 := by decide

  have hDisjW : Disjoint (W (g 0)) (W (g 0 + 1)) := by
    rw [Set.disjoint_left]
    rintro s₀ ⟨ε₁, hε₁_pos, hε₁⟩ ⟨ε₂, hε₂_pos, hε₂⟩
    let r : ℝ := min ε₁ ε₂
    have hr_pos : 0 < r := lt_min hε₁_pos hε₂_pos
    have hNonempty : (Set.Ioo (s₀ - r) (s₀ + r) \ B).Nonempty :=
      ((Set.Ioo_infinite (by linarith)).sdiff hB_fin).nonempty
    rcases hNonempty with ⟨s', ⟨hs'_lo, hs'_hi⟩, hs'_not_B⟩
    have habs_r : |s' - s₀| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hc1 : g s' = g 0 := hε₁ s' (lt_of_lt_of_le habs_r (min_le_left _ _)) hs'_not_B
    have hc2 : g s' = g 0 + 1 := hε₂ s' (lt_of_lt_of_le habs_r (min_le_right _ _)) hs'_not_B
    exact hZMod2_ne (g 0) (hc1.symm.trans hc2)

  have hIcc_union : Set.Icc (0 : ℝ) 1 ⊆ W (g 0) ∪ W (g 0 + 1) := by
    intro s₀ hs₀
    obtain ⟨ε, c, hε_pos, hε⟩ := hLocConst s₀ hs₀
    rcases hZMod2_dich c (g 0) with rfl | rfl
    · exact Or.inl ⟨ε, hε_pos, hε⟩
    · exact Or.inr ⟨ε, hε_pos, hε⟩

  have h0_in_W : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ W (g 0) := by
    have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨ε, c, hε_pos, hε⟩ := hLocConst 0 h0_icc
    have hc_eq : g 0 = c := hε 0 (by simp [hε_pos]) h0_out_B
    exact ⟨h0_icc, ε, hε_pos, fun s hs hsB => (hε s hs hsB).trans hc_eq.symm⟩

  have hSub_W0 : Set.Icc (0 : ℝ) 1 ⊆ W (g 0) :=
    isPreconnected_Icc.subset_left_of_subset_union
      (hOpenW (g 0)) (hOpenW (g 0 + 1)) hDisjW hIcc_union ⟨0, h0_in_W⟩

  have h1_in_W : (1 : ℝ) ∈ W (g 0) := hSub_W0 ⟨zero_le_one, le_rfl⟩
  rcases h1_in_W with ⟨ε₁, hε₁_pos, hε₁⟩
  have hg1_eq : g 1 = g 0 := hε₁ 1 (by simp [hε₁_pos]) h1_out_B
  dsimp only [g] at hg1_eq
  rw [hγ0, hγ1] at hg1_eq
  exact hg1_eq.symm


theorem seam_glued_surf_mod2_ray_separation (K₁ K₂ : List AnnTri3)
    (hConf₁ : caps_IsConfSurf2 K₁)
    (hConf₂ : caps_IsConfSurf2 K₂)
    (hInter : annSurfCarrier K₁ ∩ annSurfCarrier K₂ = annBdryCarrier K₁)
    (hBdry_eq : annBdryCarrier K₂ = annBdryCarrier K₁) :
    ∃ ω₂ : R3 → Bool,
      IsOpen {y : R3 | y ∉ annSurfCarrier (K₁ ++ K₂) ∧ ω₂ y = false} ∧
      IsOpen {y : R3 | y ∉ annSurfCarrier (K₁ ++ K₂) ∧ ω₂ y = true} ∧
      (∀ t ∈ K₁ ++ K₂, ∀ z ∈ surfTriOpen t, ∀ ε : ℝ, 0 < ε →
        (∃ q₀ ∈ Metric.ball z ε, q₀ ∉ annSurfCarrier (K₁ ++ K₂) ∧ ω₂ q₀ = false) ∧
        (∃ q₁ ∈ Metric.ball z ε, q₁ ∉ annSurfCarrier (K₁ ++ K₂) ∧ ω₂ q₁ = true)) :=
by
  classical
  set K_sig : List AnnTri3 := K₁ ++ K₂
  set S_sig : Set R3 := annSurfCarrier K_sig

  have hNonCol : ∀ t ∈ K_sig, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro t ht
    rcases List.mem_append.mp ht with ht1 | ht2
    · exact hConf₁.2.2.1 t ht1
    · exact hConf₂.2.2.1 t ht2

  obtain ⟨τ, _hGen, hTriGeom, hEdgeGeom, hPairLine⟩ :=
    sgrs_generic_tau_exists_and_proj_tri_geom K_sig hNonCol
  obtain ⟨hNodup_sig, hOpenDisj, hIncidence⟩ :=
    sgrs_seam_glued_open_tri_and_edge_incidence K₁ K₂ hConf₁ hConf₂ hInter hBdry_eq
  have hReady : sgrs_ReadySurfData τ K_sig :=
    ⟨hNodup_sig, hTriGeom, hEdgeGeom, hPairLine, hIncidence⟩

  let ω₂ : R3 → Bool := sgrs_omega2 τ K_sig

  have hTriHit_pos : ∀ (t : AnnTri3) (y₀ : ℝ) (q : ℝ × ℝ),
      q ∈ triInt2D (sgrs_projTri τ t) ∧ y₀ < sgrs_triHeight τ t q →
      sgrs_triHit2D τ t y₀ q = 1 := by
    intro t y₀ q h
    unfold sgrs_triHit2D
    have hd : @decide (q ∈ triInt2D (sgrs_projTri τ t) ∧ y₀ < sgrs_triHeight τ t q)
        (Classical.propDecidable _) = true :=
      (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h
    rw [hd]; rfl

  have hTriHit_neg : ∀ (t : AnnTri3) (y₀ : ℝ) (q : ℝ × ℝ),
      ¬ (q ∈ triInt2D (sgrs_projTri τ t) ∧ y₀ < sgrs_triHeight τ t q) →
      sgrs_triHit2D τ t y₀ q = 0 := by
    intro t y₀ q hn
    unfold sgrs_triHit2D
    have hd : @decide (q ∈ triInt2D (sgrs_projTri τ t) ∧ y₀ < sgrs_triHeight τ t q)
        (Classical.propDecidable _) = false :=
      (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hn
    rw [hd]; rfl

  have hTriHit_congr : ∀ (t : AnnTri3) (y₁ y₂ : ℝ) (q₁ q₂ : ℝ × ℝ),
      ((q₁ ∈ triInt2D (sgrs_projTri τ t) ∧ y₁ < sgrs_triHeight τ t q₁) ↔
       (q₂ ∈ triInt2D (sgrs_projTri τ t) ∧ y₂ < sgrs_triHeight τ t q₂)) →
      sgrs_triHit2D τ t y₁ q₁ = sgrs_triHit2D τ t y₂ q₂ := by
    intro t y₁ y₂ q₁ q₂ hiff
    by_cases h1 : q₁ ∈ triInt2D (sgrs_projTri τ t) ∧ y₁ < sgrs_triHeight τ t q₁
    · rw [hTriHit_pos t y₁ q₁ h1, hTriHit_pos t y₂ q₂ (hiff.mp h1)]
    · rw [hTriHit_neg t y₁ q₁ h1, hTriHit_neg t y₂ q₂ (fun h2 => h1 (hiff.mpr h2))]

  have hShadowSum_eq : ∀ (y₀ : ℝ) (q : ℝ × ℝ),
      sgrs_shadowParityZ2 τ K_sig y₀ q =
        (K_sig.toFinset).sum (fun t => sgrs_triHit2D τ t y₀ q) := by
    intro y₀ q
    unfold sgrs_shadowParityZ2
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp [List.mem_toFinset]

  have hOmega2_true : ∀ y : R3, ω₂ y = true ↔
      (∃ r : ℝ, 0 < r ∧ Disjoint (Metric.ball y r) S_sig ∧
        ∀ y' ∈ Metric.ball y r, sgrs_proj τ y' ∉ sgrs_projEdgeShadow τ K_sig →
          sgrs_rawParityZ2 τ K_sig y' = 1) :=
    fun y => @decide_eq_true_iff _ (Classical.propDecidable _)

  have hOmega2_false : ∀ y : R3, ω₂ y = false ↔
      ¬ (∃ r : ℝ, 0 < r ∧ Disjoint (Metric.ball y r) S_sig ∧
        ∀ y' ∈ Metric.ball y r, sgrs_proj τ y' ∉ sgrs_projEdgeShadow τ K_sig →
          sgrs_rawParityZ2 τ K_sig y' = 1) :=
    fun y => @decide_eq_false_iff_not _ (Classical.propDecidable _)

  have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i

  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i
      have hi := hle i
      have h0 : 0 ≤ |u i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  have hSqEqBall : ∀ (p : ℝ × ℝ) (ρ : ℝ), sgrs_openSq2 p ρ = Metric.ball p ρ := by
    intro p ρ
    ext q
    simp only [sgrs_openSq2, Set.mem_ofPred_eq, Metric.mem_ball, Prod.dist_eq, Real.dist_eq,
      max_lt_iff]

  have hProj_mkRayPt : ∀ (c₀ : ℝ) (q : ℝ × ℝ), sgrs_proj τ (sgrs_mkRayPt τ c₀ q) = q := by
    intro c₀ q
    ext <;> dsimp [sgrs_proj, sgrs_mkRayPt, BraidClosure.mkR3] <;> ring

  have hMkRayPt_self : ∀ y : R3, sgrs_mkRayPt τ (y 0) (sgrs_proj τ y) = y := by
    intro y
    ext i
    fin_cases i <;> dsimp [sgrs_mkRayPt, sgrs_proj, BraidClosure.mkR3] <;> ring

  have hTriLift_eq_mkRayPt : ∀ t ∈ K_sig, ∀ q : ℝ × ℝ,
      sgrs_triLift τ t q = sgrs_mkRayPt τ (sgrs_triHeight τ t q) q := by
    intro t ht q
    have hproj : sgrs_proj τ (sgrs_triLift τ t q) = q := (hTriGeom t ht).2.2.2.2.2.1 q
    calc sgrs_triLift τ t q
        = sgrs_mkRayPt τ ((sgrs_triLift τ t q) 0) (sgrs_proj τ (sgrs_triLift τ t q)) :=
          (hMkRayPt_self _).symm
      _ = sgrs_mkRayPt τ (sgrs_triHeight τ t q) q := by
          rw [hproj]; rfl

  have hClosedTri : ∀ t : AnnTri3, IsClosed (annTriSet t) := by
    intro t
    have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
      ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
    exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed

  have hClosedSurf : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
      have hEq : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
      rw [hEq]; exact isClosed_empty
    | cons t ts ih =>
      have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y; simp [annSurfCarrier, or_and_right, exists_or]
      rw [hEq]; exact (hClosedTri t).union ih

  let segs2D : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (annDirEdges K_sig).map (fun e => (sgrs_proj τ e.1, sgrs_proj τ e.2))
  have hShadowEqSegs :
      {q : ℝ × ℝ | ∃ s ∈ segs2D, q ∈ segment ℝ s.1 s.2} = sgrs_projEdgeShadow τ K_sig := by
    ext q
    constructor
    · rintro ⟨s, hs, hq⟩
      rcases List.mem_map.mp hs with ⟨e, he, rfl⟩
      exact ⟨e, he, hq⟩
    · rintro ⟨e, he, hq⟩
      exact ⟨(sgrs_proj τ e.1, sgrs_proj τ e.2), List.mem_map.mpr ⟨e, he, rfl⟩, hq⟩

  have hClosed_shadow : IsClosed (sgrs_projEdgeShadow τ K_sig) := by
    rw [← hShadowEqSegs]
    exact (sgrs_planar_shadow_avoidance_and_detour.1 segs2D (0, 0) 1 zero_lt_one).1

  have hAvoid_shadow : ∀ (q₀ : ℝ × ℝ) (ρ : ℝ), 0 < ρ →
      ∃ q' ∈ sgrs_openSq2 q₀ ρ, q' ∉ sgrs_projEdgeShadow τ K_sig := by
    intro q₀ ρ hρ
    obtain ⟨_, q', hq'_sq, hq'_avoid⟩ := sgrs_planar_shadow_avoidance_and_detour.1 segs2D q₀ ρ hρ
    refine ⟨q', hq'_sq, ?_⟩
    rw [← hShadowEqSegs]
    rintro ⟨s, hs, hmem⟩
    exact hq'_avoid s hs hmem

  have hBad_sub_shadow : sgrs_badPts2D τ K_sig ⊆ sgrs_projEdgeShadow τ K_sig := by
    rintro q (hq_vert | hq_cross)
    · rcases hq_vert with ⟨v, ⟨t, ht, hv⟩, rfl⟩
      rcases hv with rfl | rfl | rfl
      · exact ⟨(t.1, t.2.1), List.mem_flatMap.mpr ⟨t, ht, by simp⟩,
          left_mem_segment ℝ (sgrs_proj τ t.1) (sgrs_proj τ t.2.1)⟩
      · exact ⟨(t.2.1, t.2.2), List.mem_flatMap.mpr ⟨t, ht, by simp⟩,
          left_mem_segment ℝ (sgrs_proj τ t.2.1) (sgrs_proj τ t.2.2)⟩
      · exact ⟨(t.2.2, t.1), List.mem_flatMap.mpr ⟨t, ht, by simp⟩,
          left_mem_segment ℝ (sgrs_proj τ t.2.2) (sgrs_proj τ t.1)⟩
    · exact hq_cross.1

  have hBad_finite : (sgrs_badPts2D τ K_sig).Finite := by
    refine Set.Finite.union ?_ ?_
    · have hVertsSub : sgrs_allVerts K_sig ⊆
          {v : R3 | v ∈ K_sig.flatMap (fun t => [t.1, t.2.1, t.2.2])} := by
        rintro v ⟨t, ht, hv⟩
        simp only [Set.mem_ofPred_eq, List.mem_flatMap]
        refine ⟨t, ht, ?_⟩
        rcases hv with rfl | rfl | rfl <;> simp
      exact ((List.finite_toSet _).subset hVertsSub).image (sgrs_proj τ)
    · let E_set : Set (R3 × R3) := {e | e ∈ annDirEdges K_sig}
      have hFinE : E_set.Finite := List.finite_toSet (annDirEdges K_sig)
      let pairInter : (R3 × R3) → (R3 × R3) → Set (ℝ × ℝ) := fun e₁ e₂ =>
        if sgrs_sameLine3D e₁ e₂ then ∅
        else sgrs_proj τ '' sgrs_edgeLine3D e₁ ∩ sgrs_proj τ '' sgrs_edgeLine3D e₂
      have hFinUnion : (⋃ e₁ ∈ E_set, ⋃ e₂ ∈ E_set, pairInter e₁ e₂).Finite := by
        refine hFinE.biUnion fun e₁ he₁ => hFinE.biUnion fun e₂ he₂ => ?_
        dsimp only [pairInter]
        split_ifs with hsame
        · exact Set.finite_empty
        · exact ((hPairLine e₁ he₁ e₂ he₂).2 hsame).finite
      refine hFinUnion.subset ?_
      rintro q ⟨_, e₁, he₁, e₂, he₂, hnot, hq1, hq2⟩
      simp only [Set.mem_iUnion]
      refine ⟨e₁, he₁, e₂, he₂, ?_⟩
      dsimp only [pairInter]
      split_ifs
      exact ⟨hq1, hq2⟩

  have hPureShadowDist : ∀ (z : R3) (q' : ℝ × ℝ) (ρ : ℝ),
      0 ≤ ρ → q' ∈ sgrs_openSq2 (sgrs_proj τ z) ρ →
      ‖sgrs_mkRayPt τ (z 0) q' - z‖ ≤ 2 * ρ := by
    intro z q' ρ hρ hq'
    refine hNorm_le_two_sup _ ρ hρ fun i => ?_
    fin_cases i
    · change |z 0 - z 0| ≤ ρ
      rw [sub_self, abs_zero]; exact hρ
    · change |(q'.1 + τ * z 0) - z 1| ≤ ρ
      have h1 : (q'.1 + τ * z 0) - z 1 = q'.1 - (sgrs_proj τ z).1 := by
        dsimp [sgrs_proj]; ring
      rw [h1]; exact le_of_lt hq'.1
    · change |(q'.2 + τ ^ 2 * z 0) - z 2| ≤ ρ
      have h2 : (q'.2 + τ ^ 2 * z 0) - z 2 = q'.2 - (sgrs_proj τ z).2 := by
        dsimp [sgrs_proj]; ring
      rw [h2]; exact le_of_lt hq'.2

  let M_τ : ℝ := 3 + |τ| + τ ^ 2
  have hMτ_ge3 : 3 ≤ M_τ := by
    dsimp [M_τ]; nlinarith [abs_nonneg τ, sq_nonneg τ]
  have hMτ_pos : 0 < M_τ := by linarith

  have hLocalConst : ∀ y : R3, y ∉ S_sig →
      ∃ (r_h : ℝ) (b_y : Bool),
        0 < r_h ∧
        Disjoint (Metric.ball y r_h) S_sig ∧
        (∀ z ∈ Metric.ball y r_h, ω₂ z = b_y) ∧
        (sgrs_proj τ y ∉ sgrs_projEdgeShadow τ K_sig →
          b_y = decide (sgrs_rawParityZ2 τ K_sig y = 1)) := by
    intro y hy_not
    have hOpenCompl : IsOpen (S_sigᶜ) := isOpen_compl_iff.mpr (hClosedSurf K_sig)
    obtain ⟨r₀, hr₀_pos, hBall_r₀⟩ := Metric.isOpen_iff.mp hOpenCompl y hy_not
    have hDisj_r₀ : Disjoint (Metric.ball y r₀) S_sig :=
      Set.disjoint_left.mpr fun x hx hS => hBall_r₀ hx hS

    let δ : ℝ := r₀ / (4 * M_τ)
    have hδ_pos : 0 < δ := div_pos hr₀_pos (by linarith)

    have hBox_in_r₀ : ∀ (c₀ : ℝ) (q : ℝ × ℝ),
        |c₀ - y 0| ≤ δ → q ∈ sgrs_openSq2 (sgrs_proj τ y) δ →
        sgrs_mkRayPt τ c₀ q ∈ Metric.ball y r₀ := by
      intro c₀ q hc₀ hq
      rw [Metric.mem_ball, dist_eq_norm]
      have hle : ‖sgrs_mkRayPt τ c₀ q - y‖ ≤ 2 * (M_τ * δ) := by
        refine hNorm_le_two_sup _ (M_τ * δ) (mul_nonneg (le_of_lt hMτ_pos) (le_of_lt hδ_pos))
          fun i => ?_
        fin_cases i
        · change |c₀ - y 0| ≤ M_τ * δ
          nlinarith [abs_nonneg (c₀ - y 0)]
        · change |(q.1 + τ * c₀) - y 1| ≤ M_τ * δ
          have h1 : (q.1 + τ * c₀) - y 1 = (q.1 - (sgrs_proj τ y).1) + τ * (c₀ - y 0) := by
            dsimp [sgrs_proj]; ring
          rw [h1]
          have htri : |(q.1 - (sgrs_proj τ y).1) + τ * (c₀ - y 0)| ≤
              |q.1 - (sgrs_proj τ y).1| + |τ| * |c₀ - y 0| := by
            simpa only [abs_mul] using abs_add_le (q.1 - (sgrs_proj τ y).1) (τ * (c₀ - y 0))
          have hq1 := hq.1
          dsimp only [M_τ]
          nlinarith [abs_nonneg τ, sq_nonneg τ]
        · change |(q.2 + τ ^ 2 * c₀) - y 2| ≤ M_τ * δ
          have h2 : (q.2 + τ ^ 2 * c₀) - y 2 =
              (q.2 - (sgrs_proj τ y).2) + τ ^ 2 * (c₀ - y 0) := by
            dsimp [sgrs_proj]; ring
          rw [h2]
          have htri : |(q.2 - (sgrs_proj τ y).2) + τ ^ 2 * (c₀ - y 0)| ≤
              |q.2 - (sgrs_proj τ y).2| + τ ^ 2 * |c₀ - y 0| := by
            have hnn : 0 ≤ τ ^ 2 := sq_nonneg τ
            calc |(q.2 - (sgrs_proj τ y).2) + τ ^ 2 * (c₀ - y 0)|
                ≤ |q.2 - (sgrs_proj τ y).2| + |τ ^ 2 * (c₀ - y 0)| := abs_add_le _ _
              _ = |q.2 - (sgrs_proj τ y).2| + τ ^ 2 * |c₀ - y 0| := by
                  rw [abs_mul, abs_of_nonneg hnn]
          have hq2 := hq.2
          dsimp only [M_τ]
          nlinarith [abs_nonneg τ, sq_nonneg τ]
      have hMδ : 2 * (M_τ * δ) = r₀ / 2 := by
        dsimp [δ]; field_simp [ne_of_gt hMτ_pos]; ring
      linarith

    have hSheetGap : ∀ t ∈ K_sig, ∀ q ∈ sgrs_openSq2 (sgrs_proj τ y) δ,
        q ∈ triHull2D (sgrs_projTri τ t) → δ < |sgrs_triHeight τ t q - y 0| := by
      intro t ht q hq_sq hq_hull
      by_contra hnot
      have hle : |sgrs_triHeight τ t q - y 0| ≤ δ := not_lt.mp hnot
      have hw_ball : sgrs_mkRayPt τ (sgrs_triHeight τ t q) q ∈ Metric.ball y r₀ :=
        hBox_in_r₀ (sgrs_triHeight τ t q) q hle hq_sq
      rw [← hTriLift_eq_mkRayPt t ht q] at hw_ball
      have hw_S : sgrs_triLift τ t q ∈ S_sig :=
        ⟨t, ht, (hTriGeom t ht).2.2.2.2.2.2.1 q hq_hull⟩
      exact Set.disjoint_left.mp hDisj_r₀ hw_ball hw_S

    have hNoSheet : ∀ t ∈ K_sig, ∀ q ∈ sgrs_openSq2 (sgrs_proj τ y) δ,
        q ∈ triHull2D (sgrs_projTri τ t) → sgrs_triHeight τ t q ≠ y 0 := by
      intro t ht q hq_sq hq_hull hEq
      have hgap := hSheetGap t ht q hq_sq hq_hull
      rw [hEq, sub_self, abs_zero] at hgap
      linarith

    have hHeightIndep : ∀ (c₀ : ℝ) (q : ℝ × ℝ),
        |c₀ - y 0| < δ → q ∈ sgrs_openSq2 (sgrs_proj τ y) δ →
        sgrs_shadowParityZ2 τ K_sig c₀ q = sgrs_shadowParityZ2 τ K_sig (y 0) q := by
      intro c₀ q hc₀ hq_sq
      rw [hShadowSum_eq, hShadowSum_eq]
      refine Finset.sum_congr rfl fun t ht_fin => ?_
      have ht : t ∈ K_sig := List.mem_toFinset.mp ht_fin
      refine hTriHit_congr t c₀ (y 0) q q ?_
      by_cases hq_int : q ∈ triInt2D (sgrs_projTri τ t)
      · have hgap : δ < |sgrs_triHeight τ t q - y 0| :=
          hSheetGap t ht q hq_sq hq_int.1
        rcases abs_lt.mp hc₀ with ⟨hc_lo, hc_hi⟩
        have hiff : (c₀ < sgrs_triHeight τ t q) ↔ (y 0 < sgrs_triHeight τ t q) := by
          rcases lt_or_ge (y 0) (sgrs_triHeight τ t q) with hlt | hge
          · have habs : |sgrs_triHeight τ t q - y 0| = sgrs_triHeight τ t q - y 0 :=
              abs_of_pos (by linarith)
            exact ⟨fun _ => hlt, fun _ => by linarith⟩
          · have habs : |sgrs_triHeight τ t q - y 0| = y 0 - sgrs_triHeight τ t q := by
              rw [← abs_neg, show -(sgrs_triHeight τ t q - y 0) = y 0 - sgrs_triHeight τ t q by ring]
              exact abs_of_nonneg (by linarith)
            exact ⟨fun h => by linarith, fun h => absurd h (not_lt.mpr hge)⟩
        exact and_congr_right fun _ => hiff
      · exact ⟨fun h => absurd h.1 hq_int, fun h => absurd h.1 hq_int⟩

    have hShadowConst : ∀ q₁ q₂ : ℝ × ℝ,
        q₁ ∈ sgrs_openSq2 (sgrs_proj τ y) δ →
        q₂ ∈ sgrs_openSq2 (sgrs_proj τ y) δ →
        q₁ ∉ sgrs_projEdgeShadow τ K_sig →
        q₂ ∉ sgrs_projEdgeShadow τ K_sig →
        sgrs_shadowParityZ2 τ K_sig (y 0) q₁ = sgrs_shadowParityZ2 τ K_sig (y 0) q₂ := by
      intro q₁ q₂ hq₁_sq hq₂_sq hq₁_out hq₂_out
      by_cases hq12 : q₁ = q₂
      · rw [hq12]
      · have hOpenGood : IsOpen (sgrs_openSq2 (sgrs_proj τ y) δ \ sgrs_projEdgeShadow τ K_sig) := by
          rw [hSqEqBall]
          exact Metric.isOpen_ball.sdiff hClosed_shadow
        obtain ⟨ρ, hρ_pos, hBall_ρ⟩ :=
          Metric.isOpen_iff.mp hOpenGood q₁ ⟨hq₁_sq, hq₁_out⟩
        rw [← hSqEqBall q₁ ρ] at hBall_ρ
        have hq₂_not_bad : q₂ ∉ sgrs_badPts2D τ K_sig :=
          fun hb => hq₂_out (hBad_sub_shadow hb)
        obtain ⟨w, hw_ρ, hw_ne_q₂, hw_miss⟩ :=
          sgrs_planar_shadow_avoidance_and_detour.2 q₁ q₂ ρ (sgrs_badPts2D τ K_sig)
            hq12 hρ_pos hBad_finite hq₂_not_bad
        have hw_good : w ∈ sgrs_openSq2 (sgrs_proj τ y) δ \ sgrs_projEdgeShadow τ K_sig :=
          hBall_ρ hw_ρ
        have hq₁_ρ : q₁ ∈ sgrs_openSq2 q₁ ρ := by
          rw [hSqEqBall]; exact Metric.mem_ball_self hρ_pos
        have hConv_ρ : Convex ℝ (sgrs_openSq2 q₁ ρ) := by
          rw [hSqEqBall]; exact convex_ball q₁ ρ
        have hSeg_sub_ρ : segment ℝ q₁ w ⊆ sgrs_openSq2 q₁ ρ :=
          hConv_ρ.segment_subset hq₁_ρ hw_ρ
        have hSeg_good : segment ℝ q₁ w ⊆
            sgrs_openSq2 (sgrs_proj τ y) δ \ sgrs_projEdgeShadow τ K_sig :=
          Set.Subset.trans hSeg_sub_ρ hBall_ρ
        have hPre_seg : IsPreconnected (segment ℝ q₁ w) :=
          (convex_segment q₁ w).isPreconnected

        have hEq_q1_w :
            sgrs_shadowParityZ2 τ K_sig (y 0) q₁ = sgrs_shadowParityZ2 τ K_sig (y 0) w := by
          rw [hShadowSum_eq, hShadowSum_eq]
          refine Finset.sum_congr rfl fun t ht_fin => ?_
          have ht : t ∈ K_sig := List.mem_toFinset.mp ht_fin
          obtain ⟨_, hOpenInt, hClosedHull, _, hContHt, _⟩ := hTriGeom t ht
          have hOpenOut : IsOpen ((triHull2D (sgrs_projTri τ t))ᶜ) :=
            isOpen_compl_iff.mpr hClosedHull
          have hDisjIntOut : Disjoint (triInt2D (sgrs_projTri τ t))
              ((triHull2D (sgrs_projTri τ t))ᶜ) :=
            Set.disjoint_left.mpr fun q hq hc => hc hq.1
          have hSeg_union : segment ℝ q₁ w ⊆
              triInt2D (sgrs_projTri τ t) ∪ (triHull2D (sgrs_projTri τ t))ᶜ := by
            intro q hq_seg
            by_cases hq_hull : q ∈ triHull2D (sgrs_projTri τ t)
            · left
              refine ⟨hq_hull, fun hq_edges => (hSeg_good hq_seg).2 ?_⟩
              rcases hq_edges with (hseg12 | hseg23) | hseg31
              · exact ⟨(t.1, t.2.1), List.mem_flatMap.mpr ⟨t, ht, by simp⟩, hseg12⟩
              · exact ⟨(t.2.1, t.2.2), List.mem_flatMap.mpr ⟨t, ht, by simp⟩, hseg23⟩
              · exact ⟨(t.2.2, t.1), List.mem_flatMap.mpr ⟨t, ht, by simp⟩, hseg31⟩
            · exact Or.inr hq_hull
          have hInt_iff : q₁ ∈ triInt2D (sgrs_projTri τ t) ↔
              w ∈ triInt2D (sgrs_projTri τ t) := by
            constructor
            · intro hq1_in
              have hSub := hPre_seg.subset_left_of_subset_union hOpenInt hOpenOut hDisjIntOut
                hSeg_union ⟨q₁, left_mem_segment ℝ q₁ w, hq1_in⟩
              exact hSub (right_mem_segment ℝ q₁ w)
            · intro hw_in
              have hSub := hPre_seg.subset_left_of_subset_union hOpenInt hOpenOut hDisjIntOut
                hSeg_union ⟨w, right_mem_segment ℝ q₁ w, hw_in⟩
              exact hSub (left_mem_segment ℝ q₁ w)
          refine hTriHit_congr t (y 0) (y 0) q₁ w ?_
          by_cases hq1_in : q₁ ∈ triInt2D (sgrs_projTri τ t)
          · have hw_in : w ∈ triInt2D (sgrs_projTri τ t) := hInt_iff.mp hq1_in
            have hSeg_in_int : segment ℝ q₁ w ⊆ triInt2D (sgrs_projTri τ t) :=
              hPre_seg.subset_left_of_subset_union hOpenInt hOpenOut hDisjIntOut
                hSeg_union ⟨q₁, left_mem_segment ℝ q₁ w, hq1_in⟩
            let U_gt : Set (ℝ × ℝ) := {q | y 0 < sgrs_triHeight τ t q}
            let U_lt : Set (ℝ × ℝ) := {q | sgrs_triHeight τ t q < y 0}
            have hOpen_gt : IsOpen U_gt := isOpen_lt continuous_const hContHt
            have hOpen_lt : IsOpen U_lt := isOpen_lt hContHt continuous_const
            have hDisj_gt_lt : Disjoint U_gt U_lt :=
              Set.disjoint_left.mpr fun q (h1 : y 0 < _) (h2 : _ < y 0) => by linarith
            have hSeg_gt_lt : segment ℝ q₁ w ⊆ U_gt ∪ U_lt := by
              intro q hq_seg
              have hne_ht := hNoSheet t ht q (hSeg_good hq_seg).1 (hSeg_in_int hq_seg).1
              rcases lt_trichotomy (y 0) (sgrs_triHeight τ t q) with hlt | heq | hgt
              · exact Or.inl hlt
              · exact absurd heq.symm hne_ht
              · exact Or.inr hgt
            have hHt_iff : (y 0 < sgrs_triHeight τ t q₁) ↔ (y 0 < sgrs_triHeight τ t w) := by
              constructor
              · intro h1
                exact hPre_seg.subset_left_of_subset_union hOpen_gt hOpen_lt hDisj_gt_lt
                  hSeg_gt_lt ⟨q₁, left_mem_segment ℝ q₁ w, h1⟩ (right_mem_segment ℝ q₁ w)
              · intro h2
                exact hPre_seg.subset_left_of_subset_union hOpen_gt hOpen_lt hDisj_gt_lt
                  hSeg_gt_lt ⟨w, right_mem_segment ℝ q₁ w, h2⟩ (left_mem_segment ℝ q₁ w)
            exact ⟨fun ⟨_, h⟩ => ⟨hw_in, hHt_iff.mp h⟩,
              fun ⟨_, h⟩ => ⟨hq1_in, hHt_iff.mpr h⟩⟩
          · have hw_nin : w ∉ triInt2D (sgrs_projTri τ t) :=
              fun hw_in => hq1_in (hInt_iff.mpr hw_in)
            exact ⟨fun h => absurd h.1 hq1_in, fun h => absurd h.1 hw_nin⟩

        have hEq_w_q2 :
            sgrs_shadowParityZ2 τ K_sig (y 0) w = sgrs_shadowParityZ2 τ K_sig (y 0) q₂ :=
          sgrs_transverse_segment_shadow_parity_eq τ K_sig (y 0) (sgrs_proj τ y) δ w q₂
            hReady hδ_pos hNoSheet hw_good.1 hq₂_sq hw_good.2 hq₂_out hw_ne_q₂ hw_miss
        exact hEq_q1_w.trans hEq_w_q2

    let r_y : ℝ := min (r₀ / 2) (δ / M_τ)
    have hr_y_pos : 0 < r_y := lt_min (by linarith) (div_pos hδ_pos hMτ_pos)
    have hr_y_le_r0 : r_y ≤ r₀ := le_trans (min_le_left _ _) (by linarith)
    have hr_y_le_δM : r_y ≤ δ / M_τ := min_le_right _ _
    have hDisj_ry : Disjoint (Metric.ball y r_y) S_sig :=
      hDisj_r₀.mono_left (Metric.ball_subset_ball hr_y_le_r0)

    have hBall_ry_in_box : ∀ y' ∈ Metric.ball y r_y,
        |y' 0 - y 0| < δ ∧ sgrs_proj τ y' ∈ sgrs_openSq2 (sgrs_proj τ y) δ := by
      intro y' hy'
      rw [Metric.mem_ball, dist_eq_norm] at hy'
      have hc0 : |y' 0 - y 0| < r_y := lt_of_le_of_lt (hCoord_le_norm (y' - y) 0) hy'
      have hc1 : |y' 1 - y 1| < r_y := lt_of_le_of_lt (hCoord_le_norm (y' - y) 1) hy'
      have hc2 : |y' 2 - y 2| < r_y := lt_of_le_of_lt (hCoord_le_norm (y' - y) 2) hy'
      have hry_M : r_y * M_τ ≤ δ := (le_div_iff₀ hMτ_pos).mp hr_y_le_δM
      have hry_lt_δ : r_y < δ := by nlinarith
      refine ⟨lt_trans hc0 hry_lt_δ, ?_, ?_⟩
      · change |(y' 1 - τ * y' 0) - (y 1 - τ * y 0)| < δ
        have heq1 : (y' 1 - τ * y' 0) - (y 1 - τ * y 0) =
            (y' 1 - y 1) + (-τ) * (y' 0 - y 0) := by ring
        rw [heq1]
        have htri : |(y' 1 - y 1) + (-τ) * (y' 0 - y 0)| ≤
            |y' 1 - y 1| + |τ| * |y' 0 - y 0| := by
          simpa only [abs_mul, abs_neg] using abs_add_le (y' 1 - y 1) ((-τ) * (y' 0 - y 0))
        dsimp only [M_τ] at hry_M
        nlinarith [abs_nonneg τ, sq_nonneg τ]
      · change |(y' 2 - τ ^ 2 * y' 0) - (y 2 - τ ^ 2 * y 0)| < δ
        have heq2 : (y' 2 - τ ^ 2 * y' 0) - (y 2 - τ ^ 2 * y 0) =
            (y' 2 - y 2) + (-(τ ^ 2)) * (y' 0 - y 0) := by ring
        rw [heq2]
        have htri : |(y' 2 - y 2) + (-(τ ^ 2)) * (y' 0 - y 0)| ≤
            |y' 2 - y 2| + τ ^ 2 * |y' 0 - y 0| := by
          calc |(y' 2 - y 2) + (-(τ ^ 2)) * (y' 0 - y 0)|
              ≤ |y' 2 - y 2| + |(-(τ ^ 2)) * (y' 0 - y 0)| := abs_add_le _ _
            _ = |y' 2 - y 2| + τ ^ 2 * |y' 0 - y 0| := by
                rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg τ)]
        dsimp only [M_τ] at hry_M
        nlinarith [abs_nonneg τ, sq_nonneg τ]

    obtain ⟨q_ref, hq_ref_sq, hq_ref_out⟩ := hAvoid_shadow (sgrs_proj τ y) δ hδ_pos
    let c_y : ZMod 2 := sgrs_shadowParityZ2 τ K_sig (y 0) q_ref
    let b_y : Bool := decide (c_y = 1)

    have hRaw_on_ry : ∀ y' ∈ Metric.ball y r_y,
        sgrs_proj τ y' ∉ sgrs_projEdgeShadow τ K_sig →
        sgrs_rawParityZ2 τ K_sig y' = c_y := by
      intro y' hy' hy'_out
      obtain ⟨hy'0, hy'_sq⟩ := hBall_ry_in_box y' hy'
      dsimp only [sgrs_rawParityZ2, c_y]
      rw [hHeightIndep (y' 0) (sgrs_proj τ y') hy'0 hy'_sq]
      exact hShadowConst (sgrs_proj τ y') q_ref hy'_sq hq_ref_sq hy'_out hq_ref_out

    refine ⟨r_y / 2, b_y, by linarith,
      hDisj_ry.mono_left (Metric.ball_subset_ball (by linarith)), ?_, ?_⟩
    · intro z hz
      have hSub_z : Metric.ball z (r_y / 2) ⊆ Metric.ball y r_y := by
        intro w hw
        rw [Metric.mem_ball] at hz hw ⊢
        linarith [dist_triangle w z y]
      by_cases hcy : c_y = 1
      · have hby : b_y = true := decide_eq_true hcy
        rw [hby, hOmega2_true]
        refine ⟨r_y / 2, by linarith, hDisj_ry.mono_left hSub_z, ?_⟩
        intro y' hy' hy'_out
        rw [hRaw_on_ry y' (hSub_z hy') hy'_out, hcy]
      · have hby : b_y = false := decide_eq_false hcy
        rw [hby, hOmega2_false]
        rintro ⟨r, hr_pos, _, hAll1⟩
        let ρ' : ℝ := min r (r_y / 2) / 4
        have hρ'_pos : 0 < ρ' := div_pos (lt_min hr_pos (by linarith)) (by norm_num)
        obtain ⟨q', hq'_sq, hq'_out⟩ := hAvoid_shadow (sgrs_proj τ z) ρ' hρ'_pos
        let z' : R3 := sgrs_mkRayPt τ (z 0) q'
        have hz'_norm : ‖z' - z‖ ≤ 2 * ρ' :=
          hPureShadowDist z q' ρ' (le_of_lt hρ'_pos) hq'_sq
        have h2ρ'_lt_r : 2 * ρ' < r := by
          have : min r (r_y / 2) ≤ r := min_le_left _ _
          dsimp [ρ']; linarith
        have h2ρ'_lt_ry2 : 2 * ρ' < r_y / 2 := by
          have : min r (r_y / 2) ≤ r_y / 2 := min_le_right _ _
          dsimp [ρ']; linarith
        have hz'_in_r : z' ∈ Metric.ball z r := by
          rw [Metric.mem_ball, dist_eq_norm]; linarith
        have hz'_in_ry2 : z' ∈ Metric.ball z (r_y / 2) := by
          rw [Metric.mem_ball, dist_eq_norm]; linarith
        have hz'_proj : sgrs_proj τ z' ∉ sgrs_projEdgeShadow τ K_sig := by
          rwa [hProj_mkRayPt (z 0) q']
        have h1 : sgrs_rawParityZ2 τ K_sig z' = 1 := hAll1 z' hz'_in_r hz'_proj
        have h2 : sgrs_rawParityZ2 τ K_sig z' = c_y :=
          hRaw_on_ry z' (hSub_z hz'_in_ry2) hz'_proj
        exact hcy (h2.symm.trans h1)
    · intro hy_out
      have hy_mem : y ∈ Metric.ball y r_y := Metric.mem_ball_self hr_y_pos
      have hEq_raw : sgrs_rawParityZ2 τ K_sig y = c_y := hRaw_on_ry y hy_mem hy_out
      dsimp only [b_y]
      rw [hEq_raw]

  refine ⟨ω₂, ?_, ?_, ?_⟩
  · rw [Metric.isOpen_iff]
    rintro y ⟨hy_not, hy_false⟩
    obtain ⟨r_h, b_y, hr_h_pos, hDisj_rh, hConst_rh, _⟩ := hLocalConst y hy_not
    have hby : b_y = false := by
      have := hConst_rh y (Metric.mem_ball_self hr_h_pos)
      rwa [← this]
    refine ⟨r_h, hr_h_pos, fun z hz => ?_⟩
    exact ⟨fun hz_S => Set.disjoint_left.mp hDisj_rh hz hz_S, (hConst_rh z hz).trans hby⟩
  · rw [Metric.isOpen_iff]
    rintro y ⟨hy_not, hy_true⟩
    obtain ⟨r_h, b_y, hr_h_pos, hDisj_rh, hConst_rh, _⟩ := hLocalConst y hy_not
    have hby : b_y = true := by
      have := hConst_rh y (Metric.mem_ball_self hr_h_pos)
      rwa [← this]
    refine ⟨r_h, hr_h_pos, fun z hz => ?_⟩
    exact ⟨fun hz_S => Set.disjoint_left.mp hDisj_rh hz hz_S, (hConst_rh z hz).trans hby⟩
  · intro t₀ ht₀ z hz_open ε hε_pos
    let S_other : Set R3 := annSurfCarrier (K_sig.filter fun t => decide (t ≠ t₀))
    have hClosed_other : IsClosed S_other := hClosedSurf _
    have hz_not_other : z ∉ S_other := by
      rintro ⟨t, ht_filt, hz_t⟩
      rcases List.mem_filter.mp ht_filt with ⟨ht_sig, ht_ne_dec⟩
      have ht_ne : t ≠ t₀ := of_decide_eq_true ht_ne_dec
      exact Set.disjoint_left.mp (hOpenDisj t₀ ht₀ t ht_sig ht_ne) hz_open hz_t

    obtain ⟨r_iso, hr_iso_pos, hBall_iso⟩ :=
      Metric.isOpen_iff.mp (isOpen_compl_iff.mpr hClosed_other) z hz_not_other

    let ε₁ : ℝ := min (ε / 4) (r_iso / 4)
    have hε₁_pos : 0 < ε₁ := lt_min (by linarith) (by linarith)
    have h2ε₁_lt_ε : 2 * ε₁ < ε := by
      have : ε₁ ≤ ε / 4 := min_le_left _ _; linarith
    have h2ε₁_lt_iso : 2 * ε₁ < r_iso := by
      have : ε₁ ≤ r_iso / 4 := min_le_right _ _; linarith

    obtain ⟨_, hOpenInt₀, _, hContLift₀, _, hProjLift₀, _, hLiftOpen₀, hOnTri₀⟩ :=
      hTriGeom t₀ ht₀
    have hz_tri₀ : z ∈ annTriSet t₀ := hz_open.1
    obtain ⟨hz_lift_eq, _, _, _, hz_open_iff⟩ := hOnTri₀ z hz_tri₀
    have hqz_int : sgrs_proj τ z ∈ triInt2D (sgrs_projTri τ t₀) := hz_open_iff.mp hz_open

    let U_lift : Set (ℝ × ℝ) :=
      (sgrs_triLift τ t₀) ⁻¹' (Metric.ball z ε₁) ∩ triInt2D (sgrs_projTri τ t₀)
    have hOpen_Ulift : IsOpen U_lift :=
      (Metric.isOpen_ball.preimage hContLift₀).inter hOpenInt₀
    have hqz_Ulift : sgrs_proj τ z ∈ U_lift := by
      refine ⟨?_, hqz_int⟩
      rw [Set.mem_preimage, hz_lift_eq]
      exact Metric.mem_ball_self hε₁_pos

    obtain ⟨ρ₀, hρ₀_pos, hBall_ρ₀⟩ := Metric.isOpen_iff.mp hOpen_Ulift (sgrs_proj τ z) hqz_Ulift
    rw [← hSqEqBall (sgrs_proj τ z) ρ₀] at hBall_ρ₀
    obtain ⟨q', hq'_ρ₀, hq'_out⟩ := hAvoid_shadow (sgrs_proj τ z) ρ₀ hρ₀_pos
    obtain ⟨hz'_ball, hq'_int₀⟩ := hBall_ρ₀ hq'_ρ₀

    let z' : R3 := sgrs_triLift τ t₀ q'
    have hz'_open₀ : z' ∈ surfTriOpen t₀ := hLiftOpen₀ q' hq'_int₀
    have hz'_proj : sgrs_proj τ z' = q' := hProjLift₀ q'
    have hz'_ht₀ : sgrs_triHeight τ t₀ q' = z' 0 := rfl

    have hOtherHtNe : ∀ t ∈ K_sig, t ≠ t₀ → q' ∈ triInt2D (sgrs_projTri τ t) →
        0 < |sgrs_triHeight τ t q' - z' 0| := by
      intro t ht hne hq'_int_t
      rw [abs_pos, sub_ne_zero]
      intro hEq_ht
      have hLiftEq : sgrs_triLift τ t q' = z' := by
        calc sgrs_triLift τ t q'
            = sgrs_mkRayPt τ (sgrs_triHeight τ t q') q' := hTriLift_eq_mkRayPt t ht q'
          _ = sgrs_mkRayPt τ (sgrs_triHeight τ t₀ q') q' := by rw [hEq_ht, hz'_ht₀]
          _ = z' := (hTriLift_eq_mkRayPt t₀ ht₀ q').symm
      have hz'_in_t : z' ∈ annTriSet t :=
        hLiftEq ▸ (hTriGeom t ht).2.2.2.2.2.2.1 q' hq'_int_t.1
      exact Set.disjoint_left.mp (hOpenDisj t₀ ht₀ t ht hne) hz'_open₀ hz'_in_t

    let v₀ : R3 := sgrs_rayVec τ
    let s_init : ℝ := ε₁ / (‖v₀‖ + 1)
    have hs_init_pos : 0 < s_init := div_pos hε₁_pos (by linarith [norm_nonneg v₀])
    let gaps : List ℝ := K_sig.filterMap fun t =>
      if t ≠ t₀ ∧ q' ∈ triInt2D (sgrs_projTri τ t) then
        some |sgrs_triHeight τ t q' - z' 0|
      else none

    have hFoldMin : ∀ (L : List ℝ) (acc : ℝ),
        0 < acc → (∀ g ∈ L, 0 < g) →
        0 < L.foldr min acc ∧ L.foldr min acc ≤ acc ∧ ∀ g ∈ L, L.foldr min acc ≤ g := by
      intro L acc hacc hL
      induction L with
      | nil => exact ⟨hacc, le_rfl, by simp⟩
      | cons a as ih =>
        have ha_pos : 0 < a := hL a List.mem_cons_self
        obtain ⟨hpos_as, hle_acc, hle_as⟩ :=
          ih (fun g hg => hL g (List.mem_cons_of_mem a hg))
        refine ⟨lt_min ha_pos hpos_as, le_trans (min_le_right _ _) hle_acc, ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (hle_as g hmem)

    have hGaps_pos : ∀ g ∈ gaps, 0 < g := by
      intro g hg
      rcases List.mem_filterMap.mp hg with ⟨t, ht, hopt⟩
      split_ifs at hopt with hcond
      injection hopt with hEq_g
      rw [← hEq_g]
      exact hOtherHtNe t ht hcond.1 hcond.2

    obtain ⟨hs₀_pos, _, hs₀_le_gaps⟩ := hFoldMin gaps s_init hs_init_pos hGaps_pos
    let s : ℝ := gaps.foldr min s_init / 2
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hs_lt_init : s < s_init := by
      have : gaps.foldr min s_init ≤ s_init := (hFoldMin gaps s_init hs_init_pos hGaps_pos).2.1
      dsimp [s]; linarith
    have hs_norm_lt : s * ‖v₀‖ < ε₁ := by
      have h1 : s * (‖v₀‖ + 1) < ε₁ :=
        (lt_div_iff₀ (by linarith [norm_nonneg v₀])).mp hs_lt_init
      nlinarith [norm_nonneg v₀]

    let z_m : R3 := z' - s • v₀
    let z_p : R3 := z' + s • v₀

    have hRayShiftProps : ∀ (σ : ℝ), (σ = -1 ∨ σ = 1) →
        let w := z' + (σ * s) • v₀
        w ∈ Metric.ball z ε ∧
        w ∉ S_sig ∧
        sgrs_proj τ w = q' ∧
        w 0 = z' 0 + σ * s := by
      intro σ hσ w
      have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      have hw_dist_z' : dist w z' < ε₁ := by
        rw [dist_eq_norm]
        have hsub : w - z' = (σ * s) • v₀ := by dsimp [w]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_of_pos hs_pos]
        exact hs_norm_lt
      have hw_dist_z : dist w z < 2 * ε₁ := by
        have hz'_dist : dist z' z < ε₁ := hz'_ball
        linarith [dist_triangle w z' z]
      have hw_ball_ε : w ∈ Metric.ball z ε := by
        rw [Metric.mem_ball]; linarith
      have hw_ball_iso : w ∈ Metric.ball z r_iso := by
        rw [Metric.mem_ball]; linarith
      have hw0 : w 0 = z' 0 + σ * s := by
        change z' 0 + (σ * s) * 1 = z' 0 + σ * s; ring
      have hw_proj : sgrs_proj τ w = q' := by
        have hproj_eq : sgrs_proj τ w = sgrs_proj τ z' := by
          ext
          · change (z' 1 + (σ * s) * τ) - τ * (z' 0 + (σ * s) * 1) = z' 1 - τ * z' 0; ring
          · change (z' 2 + (σ * s) * τ ^ 2) - τ ^ 2 * (z' 0 + (σ * s) * 1) =
              z' 2 - τ ^ 2 * z' 0; ring
        exact hproj_eq.trans hz'_proj
      have hw_not_S : w ∉ S_sig := by
        rintro ⟨t, ht, hw_t⟩
        by_cases hne : t = t₀
        · subst hne
          have hw_ht := (hOnTri₀ w hw_t).2.1
          rw [hw_proj, hz'_ht₀, hw0] at hw_ht
          rcases hσ with rfl | rfl <;> linarith
        · have hw_other : w ∈ S_other :=
            ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hne⟩, hw_t⟩
          exact hBall_iso hw_ball_iso hw_other
      exact ⟨hw_ball_ε, hw_not_S, hw_proj, hw0⟩

    have hzm_eq : z_m = z' + ((-1 : ℝ) * s) • v₀ := by
      dsimp [z_m]; rw [neg_one_mul, neg_smul, sub_eq_add_neg]
    have hzp_eq : z_p = z' + ((1 : ℝ) * s) • v₀ := by
      dsimp [z_p]; rw [one_mul]

    obtain ⟨hzm_ball, hzm_not_S, hzm_proj, hzm0⟩ :=
      hRayShiftProps (-1) (Or.inl rfl)
    rw [← hzm_eq] at hzm_ball hzm_not_S hzm_proj hzm0
    obtain ⟨hzp_ball, hzp_not_S, hzp_proj, hzp0⟩ :=
      hRayShiftProps 1 (Or.inr rfl)
    rw [← hzp_eq] at hzp_ball hzp_not_S hzp_proj hzp0

    have hω_zm : ω₂ z_m = decide (sgrs_rawParityZ2 τ K_sig z_m = 1) := by
      obtain ⟨r_h, b_m, hr_h_pos, _, hConst, hEqDec⟩ := hLocalConst z_m hzm_not_S
      exact (hConst z_m (Metric.mem_ball_self hr_h_pos)).trans
        (hEqDec (hzm_proj.symm ▸ hq'_out))

    have hω_zp : ω₂ z_p = decide (sgrs_rawParityZ2 τ K_sig z_p = 1) := by
      obtain ⟨r_h, b_p, hr_h_pos, _, hConst, hEqDec⟩ := hLocalConst z_p hzp_not_S
      exact (hConst z_p (Metric.mem_ball_self hr_h_pos)).trans
        (hEqDec (hzp_proj.symm ▸ hq'_out))

    have ht₀_fin : t₀ ∈ K_sig.toFinset := List.mem_toFinset.mpr ht₀
    have hEraseEq : ∑ t ∈ K_sig.toFinset.erase t₀, sgrs_triHit2D τ t (z_m 0) q' =
        ∑ t ∈ K_sig.toFinset.erase t₀, sgrs_triHit2D τ t (z_p 0) q' := by
      refine Finset.sum_congr rfl fun t ht_er => ?_
      rcases Finset.mem_erase.mp ht_er with ⟨hne, ht_mem_fin⟩
      have ht_sig : t ∈ K_sig := List.mem_toFinset.mp ht_mem_fin
      refine hTriHit_congr t (z_m 0) (z_p 0) q' q' ?_
      by_cases hq_int : q' ∈ triInt2D (sgrs_projTri τ t)
      · have hg_mem : |sgrs_triHeight τ t q' - z' 0| ∈ gaps := by
          refine List.mem_filterMap.mpr ⟨t, ht_sig, ?_⟩
          split_ifs with hc
          · rfl
          · exact absurd ⟨hne, hq_int⟩ hc
        have hs_lt_gap : s < |sgrs_triHeight τ t q' - z' 0| := by
          have := hs₀_le_gaps _ hg_mem
          dsimp [s]; linarith
        have hiff : (z_m 0 < sgrs_triHeight τ t q') ↔ (z_p 0 < sgrs_triHeight τ t q') := by
          rw [hzm0, hzp0]
          rcases lt_or_ge (z' 0) (sgrs_triHeight τ t q') with hlt | hge
          · have habs : |sgrs_triHeight τ t q' - z' 0| = sgrs_triHeight τ t q' - z' 0 :=
              abs_of_pos (by linarith)
            exact ⟨fun _ => by linarith, fun _ => by linarith⟩
          · have habs : |sgrs_triHeight τ t q' - z' 0| = z' 0 - sgrs_triHeight τ t q' := by
              rw [← abs_neg,
                  show -(sgrs_triHeight τ t q' - z' 0) = z' 0 - sgrs_triHeight τ t q' by ring]
              exact abs_of_nonneg (by linarith)
            exact ⟨fun h => by linarith, fun h => by linarith⟩
        exact and_congr_right fun _ => hiff
      · exact ⟨fun h => absurd h.1 hq_int, fun h => absurd h.1 hq_int⟩

    have hHit_t₀_m : sgrs_triHit2D τ t₀ (z_m 0) q' = 1 :=
      hTriHit_pos t₀ (z_m 0) q' ⟨hq'_int₀, by rw [hzm0, hz'_ht₀]; linarith⟩

    have hHit_t₀_p : sgrs_triHit2D τ t₀ (z_p 0) q' = 0 :=
      hTriHit_neg t₀ (z_p 0) q' fun h => by linarith [h.2, hzp0, hz'_ht₀]

    have hRawDiff : sgrs_rawParityZ2 τ K_sig z_m = 1 + sgrs_rawParityZ2 τ K_sig z_p := by
      dsimp only [sgrs_rawParityZ2]
      rw [hzm_proj, hzp_proj, hShadowSum_eq, hShadowSum_eq,
          ← Finset.add_sum_erase K_sig.toFinset _ ht₀_fin,
          ← Finset.add_sum_erase K_sig.toFinset _ ht₀_fin,
          hHit_t₀_m, hHit_t₀_p, zero_add, hEraseEq]

    have hZMod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hZMod2_cases (sgrs_rawParityZ2 τ K_sig z_p) with hp0 | hp1
    · have hm1 : sgrs_rawParityZ2 τ K_sig z_m = 1 := by
        rw [hRawDiff, hp0]; decide
      have hωp : ω₂ z_p = false := by
        rw [hω_zp, hp0]; decide
      have hωm : ω₂ z_m = true := by
        rw [hω_zm, hm1]; decide
      exact ⟨⟨z_p, hzp_ball, hzp_not_S, hωp⟩, ⟨z_m, hzm_ball, hzm_not_S, hωm⟩⟩
    · have hm0 : sgrs_rawParityZ2 τ K_sig z_m = 0 := by
        rw [hRawDiff, hp1]; decide
      have hωm : ω₂ z_m = false := by
        rw [hω_zm, hm0]; decide
      have hωp : ω₂ z_p = true := by
        rw [hω_zp, hp1]; decide
      exact ⟨⟨z_m, hzm_ball, hzm_not_S, hωm⟩, ⟨z_p, hzp_ball, hzp_not_S, hωp⟩⟩


theorem mod2_separated_cube_polycell_partition (_hTK : PAOrientedToolkitProp)
    (K_sig : List AnnTri3)
    (R_box : ℝ)
    (ω₂ : R3 → Bool)
    (b_side : Bool)
    (hR_pos : 0 < R_box)
    (hNonCol : ∀ t ∈ K_sig, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3))
    (hInCube : annSurfCarrier K_sig ⊆ openCube3 R_box)
    (hOpen_f : IsOpen {y : R3 | y ∉ annSurfCarrier K_sig ∧ ω₂ y = false})
    (hOpen_t : IsOpen {y : R3 | y ∉ annSurfCarrier K_sig ∧ ω₂ y = true})
    (hJump : ∀ t ∈ K_sig, ∀ z ∈ surfTriOpen t, ∀ ε : ℝ, 0 < ε →
      (∃ q₀ ∈ Metric.ball z ε, q₀ ∉ annSurfCarrier K_sig ∧ ω₂ q₀ = false) ∧
      (∃ q₁ ∈ Metric.ball z ε, q₁ ∉ annSurfCarrier K_sig ∧ ω₂ q₁ = true)) :
    let S_sig := annSurfCarrier K_sig
    let U_b := {y : R3 | y ∉ S_sig ∧ ω₂ y = b_side}
    let M_b := (S_sig ∪ U_b) ∩ closedCube3 R_box
    IsCompact M_b ∧
    interior M_b = U_b ∩ openCube3 R_box ∧
    (∀ y ∈ openCube3 R_box, y ∈ M_b \ interior M_b ↔ y ∈ S_sig) ∧
    (∃ cells_b : List PolyCell3, IsPolyCellPartition M_b cells_b) :=
by
  dsimp only
  let S_sig : Set R3 := annSurfCarrier K_sig
  let U_b : Set R3 := {y : R3 | y ∉ S_sig ∧ ω₂ y = b_side}
  let U_not : Set R3 := {y : R3 | y ∉ S_sig ∧ ω₂ y = !b_side}
  let M_b : Set R3 := (S_sig ∪ U_b) ∩ closedCube3 R_box

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hOpenCube : IsOpen (openCube3 R_box) := by
    have hEq : openCube3 R_box = ⋂ i : Fin 3, {x : R3 | |x i| < R_box} := by
      ext x
      simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const

  have hClosedCube : IsClosed (closedCube3 R_box) := by
    have hEq : closedCube3 R_box = ⋂ i : Fin 3, {x : R3 | |x i| ≤ R_box} := by
      ext x
      simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB0 hu
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i
      have hi : |u i| ≤ B := hu i
      have h0 : 0 ≤ |u i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nn : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  have hCompactCube : IsCompact (closedCube3 R_box) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * R_box)) hClosedCube ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x R_box (le_of_lt hR_pos) hx

  have hIntCube : interior (closedCube3 R_box) = openCube3 R_box := by
    apply Set.Subset.antisymm
    · intro x hx i
      obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then ε / 4 else 0)
      have hv_coord : ∀ j : Fin 3, |v j| ≤ ε / 4 := by
        intro j
        change |if j = i then ε / 4 else 0| ≤ ε / 4
        split_ifs
        · rw [abs_of_pos (by linarith)]
        · rw [abs_zero]; linarith
      have hv_norm : ‖v‖ ≤ ε / 2 := by
        have h := hNorm_le_two_sup v (ε / 4) (by linarith) hv_coord
        linarith
      have hxp_mem : x + v ∈ closedCube3 R_box := by
        apply interior_subset
        apply hBall
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        linarith
      have hxm_mem : x - v ∈ closedCube3 R_box := by
        apply interior_subset
        apply hBall
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        linarith
      have hxp_i : |x i + ε / 4| ≤ R_box := by
        have h := hxp_mem i
        change |x i + (if i = i then ε / 4 else 0)| ≤ R_box at h
        simpa using h
      have hxm_i : |x i - ε / 4| ≤ R_box := by
        have h := hxm_mem i
        change |x i - (if i = i then ε / 4 else 0)| ≤ R_box at h
        simpa using h
      exact abs_lt.mpr ⟨by linarith [(abs_le.mp hxm_i).1], by linarith [(abs_le.mp hxp_i).2]⟩
    · exact interior_maximal (fun _ hx i => le_of_lt (hx i)) hOpenCube

  have hOpen_Ub : IsOpen U_b := by
    cases b_side
    · exact hOpen_f
    · exact hOpen_t

  have hOpen_Unot : IsOpen U_not := by
    cases b_side
    · simpa [U_not, S_sig] using hOpen_t
    · simpa [U_not, S_sig] using hOpen_f

  have hDisj_U : Disjoint U_b U_not := by
    rw [Set.disjoint_left]
    rintro y ⟨_, hb⟩ ⟨_, hnb⟩
    rw [hb] at hnb
    cases b_side <;> simp at hnb

  have hCompl : S_sig ∪ U_b = U_notᶜ := by
    ext y
    constructor
    · rintro (hyS | hyU) hyNot
      · exact hyNot.1 hyS
      · exact Set.disjoint_left.mp hDisj_U hyU hyNot
    · intro hyNot
      by_cases hyS : y ∈ S_sig
      · exact Or.inl hyS
      · right
        refine ⟨hyS, ?_⟩
        have hne : ω₂ y ≠ !b_side := fun h => hyNot ⟨hyS, h⟩
        cases b_side <;> cases hω : ω₂ y <;> simp_all

  have hClosed_Mb : IsClosed M_b := by
    change IsClosed ((S_sig ∪ U_b) ∩ closedCube3 R_box)
    rw [hCompl]
    exact (isClosed_compl_iff.mpr hOpen_Unot).inter hClosedCube

  have hCompact_Mb : IsCompact M_b :=
    IsCompact.of_isClosed_subset hCompactCube hClosed_Mb Set.inter_subset_right

  have hCrossPos : ∀ u v w : R3, ¬ Collinear ℝ ({u, v, w} : Set R3) →
      0 < ‖crossR3 (v - u) (w - u)‖ ^ 2 := by
    intro u v w hnc
    by_contra hle
    have hnorm0 : ‖crossR3 (v - u) (w - u)‖ = 0 := by
      nlinarith [le_of_not_gt hle, norm_nonneg (crossR3 (v - u) (w - u))]
    have hc0 : crossR3 (v - u) (w - u) = 0 := norm_eq_zero.mp hnorm0
    have hc0_0 : (v 1 - u 1) * (w 2 - u 2) - (v 2 - u 2) * (w 1 - u 1) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 0) hc0
    have hc0_1 : (v 2 - u 2) * (w 0 - u 0) - (v 0 - u 0) * (w 2 - u 2) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 1) hc0
    have hc0_2 : (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 2) hc0
    apply hnc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hvu : v = u
    · refine ⟨u, w - u, fun q hq => ?_⟩
      rcases hq with hq | hq | hq <;> rw [hq]
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hvu]⟩
      · exact ⟨1, by simp⟩
    · refine ⟨u, v - u, ?_⟩
      have hex_i : ∃ i : Fin 3, v i - u i ≠ 0 := by
        by_contra hall
        apply hvu
        ext i
        linarith [show v i - u i = 0 from not_not.mp (not_exists.mp hall i)]
      rcases hex_i with ⟨i₀, hi₀⟩
      let lam : ℝ := (w i₀ - u i₀) / (v i₀ - u i₀)
      have hw_eq : w = lam • (v - u) + u := by
        ext j
        change w j = lam * (v j - u j) + u j
        have hmul : (v i₀ - u i₀) * ((w j - u j) - lam * (v j - u j)) = 0 := by
          dsimp [lam]
          have hdiv : (v i₀ - u i₀) * ((w i₀ - u i₀) / (v i₀ - u i₀) * (v j - u j)) =
              (w i₀ - u i₀) * (v j - u j) := by field_simp [hi₀]
          rw [mul_sub, hdiv]
          fin_cases i₀ <;> fin_cases j <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
        rcases mul_eq_zero.mp hmul with h0 | h0
        · exact absurd h0 hi₀
        · linarith
      intro q hq
      rcases hq with hq | hq | hq <;> rw [hq]
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨lam, hw_eq⟩

  have hTriOnPlane : ∀ t : AnnTri3, ∀ z ∈ annTriSet t,
      let n := crossR3 (t.2.1 - t.1) (t.2.2 - t.1)
      inner ℝ n z = inner ℝ n t.1 := by
    rintro ⟨a, b, c⟩ z hz
    dsimp only
    set d₁ : R3 := b - a
    set d₂ : R3 := c - a
    set n : R3 := crossR3 d₁ d₂
    have hn_d1 : inner ℝ n d₁ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change d₁ 0 * (d₁ 1 * d₂ 2 - d₁ 2 * d₂ 1) +
        d₁ 1 * (d₁ 2 * d₂ 0 - d₁ 0 * d₂ 2) +
        d₁ 2 * (d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0) = 0
      ring
    have hn_d2 : inner ℝ n d₂ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change d₂ 0 * (d₁ 1 * d₂ 2 - d₁ 2 * d₂ 1) +
        d₂ 1 * (d₁ 2 * d₂ 0 - d₁ 0 * d₂ 2) +
        d₂ 2 * (d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0) = 0
      ring
    have hConvPlane : Convex ℝ {x : R3 | inner ℝ n x = inner ℝ n a} := by
      intro x₁ hx₁ x₂ hx₂ α β _ _ hαβ
      change inner ℝ n (α • x₁ + β • x₂) = inner ℝ n a
      rw [inner_add_right, inner_smul_right, inner_smul_right, hx₁, hx₂]
      calc α * inner ℝ n a + β * inner ℝ n a
          = (α + β) * inner ℝ n a := by ring
        _ = inner ℝ n a := by rw [hαβ, one_mul]
    refine convexHull_min ?_ hConvPlane hz
    intro q hq
    rcases hq with hq | hq | hq <;> rw [hq]
    · rfl
    · change inner ℝ n b = inner ℝ n a
      have hsub : inner ℝ n (b - a) = 0 := hn_d1
      rw [inner_sub_right] at hsub
      linarith
    · change inner ℝ n c = inner ℝ n a
      have hsub : inner ℝ n (c - a) = 0 := hn_d2
      rw [inner_sub_right] at hsub
      linarith

  have hPerturbOpen : ∀ (t : AnnTri3), ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      ∀ y₀ ∈ annTriSet t, ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
        (1 - θ) • y₀ + θ • triCentroid t ∈ surfTriOpen t := by
    intro ⟨a, b, c⟩ hNC y₀ hy₀ θ hθ0 hθ1
    have hNotSeg : ∀ a' b' c' : R3, ¬ Collinear ℝ ({a', b', c'} : Set R3) →
        ∀ q₀ ∈ convexHull ℝ ({a', b', c'} : Set R3),
          (1 - θ) • q₀ + θ • ((1 / 3 : ℝ) • (a' + b' + c')) ∉ segment ℝ a' b' := by
      intro a' b' c' hnc q₀ hq₀ hseg
      set d₁ : R3 := b' - a'
      set d₂ : R3 := c' - a'
      set n : R3 := crossR3 d₁ d₂
      set w : R3 := crossR3 n d₁
      have hn_pos : 0 < ‖n‖ ^ 2 := hCrossPos a' b' c' hnc
      have hn_sq : ‖n‖ ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
      have hInner_b : inner ℝ w d₁ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change d₁ 0 * (n 1 * d₁ 2 - n 2 * d₁ 1) + d₁ 1 * (n 2 * d₁ 0 - n 0 * d₁ 2) +
          d₁ 2 * (n 0 * d₁ 1 - n 1 * d₁ 0) = 0
        ring
      have hInner_c : inner ℝ w d₂ = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        have hn0 : n 0 = d₁ 1 * d₂ 2 - d₁ 2 * d₂ 1 := rfl
        have hn1 : n 1 = d₁ 2 * d₂ 0 - d₁ 0 * d₂ 2 := rfl
        have hn2 : n 2 = d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0 := rfl
        change d₂ 0 * (n 1 * d₁ 2 - n 2 * d₁ 1) + d₂ 1 * (n 2 * d₁ 0 - n 0 * d₁ 2) +
          d₂ 2 * (n 0 * d₁ 1 - n 1 * d₁ 0) = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2
        rw [hn0, hn1, hn2]; ring
      have hConvHalf : Convex ℝ {x : R3 | 0 ≤ inner ℝ w (x - a')} := by
        intro x₁ hx₁ x₂ hx₂ α β hα hβ hαβ
        change 0 ≤ inner ℝ w ((α • x₁ + β • x₂) - a')
        have hsub : (α • x₁ + β • x₂) - a' = α • (x₁ - a') + β • (x₂ - a') := by
          ext i
          change (α * x₁ i + β * x₂ i) - a' i = α * (x₁ i - a' i) + β * (x₂ i - a' i)
          calc (α * x₁ i + β * x₂ i) - a' i
              = (α * x₁ i + β * x₂ i) - (α + β) * a' i := by rw [hαβ, one_mul]
            _ = α * (x₁ i - a' i) + β * (x₂ i - a' i) := by ring
        rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
        exact add_nonneg (mul_nonneg hα hx₁) (mul_nonneg hβ hx₂)
      have hq₀_ge : 0 ≤ inner ℝ w (q₀ - a') := by
        refine convexHull_min ?_ hConvHalf hq₀
        intro q hq
        rcases hq with hq | hq | hq <;> rw [hq]
        · change 0 ≤ inner ℝ w (a' - a'); simp
        · change 0 ≤ inner ℝ w d₁; rw [hInner_b]
        · change 0 ≤ inner ℝ w d₂; linarith [hn_pos, hn_sq, hInner_c]
      let z := (1 - θ) • q₀ + θ • ((1 / 3 : ℝ) • (a' + b' + c'))
      have hz_pos : 0 < inner ℝ w (z - a') := by
        have hcent_sub : (1 / 3 : ℝ) • (a' + b' + c') - a' =
            (1 / 3 : ℝ) • d₁ + (1 / 3 : ℝ) • d₂ := by
          ext i
          change (1 / 3 : ℝ) * (a' i + b' i + c' i) - a' i =
            (1 / 3 : ℝ) * (b' i - a' i) + (1 / 3 : ℝ) * (c' i - a' i)
          ring
        have hz_sub : z - a' = (1 - θ) • (q₀ - a') + θ • ((1 / 3 : ℝ) • (a' + b' + c') - a') := by
          dsimp [z]; ext i; simp; ring
        rw [hz_sub, hcent_sub, inner_add_right, inner_smul_right, inner_smul_right,
            inner_add_right, inner_smul_right, inner_smul_right, hInner_b, hInner_c]
        have h1θ : 0 ≤ 1 - θ := by linarith
        nlinarith [hn_pos, hn_sq]
      rw [segment_eq_image] at hseg
      rcases hseg with ⟨s, _, hs_eq⟩
      have hs_zero : inner ℝ w (((1 - s) • a' + s • b') - a') = 0 := by
        have hsub : ((1 - s) • a' + s • b') - a' = s • d₁ := by
          ext i; change ((1 - s) * a' i + s * b' i) - a' i = s * (b' i - a' i); ring
        rw [hsub, inner_smul_right, hInner_b, mul_zero]
      change (1 - s) • a' + s • b' = z at hs_eq
      rw [← hs_eq] at hz_pos
      linarith
    have hcent_mem : triCentroid (a, b, c) ∈ convexHull ℝ ({a, b, c} : Set R3) := by
      have h1 : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ convexHull ℝ ({a, b, c} : Set R3) :=
        convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
      have h2 : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) + (1 / 3 : ℝ) • c ∈
          convexHull ℝ ({a, b, c} : Set R3) :=
        convex_convexHull ℝ _ h1 (subset_convexHull ℝ _ (by simp))
          (by norm_num) (by norm_num) (by norm_num)
      convert h2 using 1
      unfold triCentroid; ext i; simp; ring
    refine ⟨convex_convexHull ℝ _ hy₀ hcent_mem (by linarith) (le_of_lt hθ0) (by ring), ?_⟩
    rintro ((hab | hbc) | hca)
    · exact hNotSeg a b c hNC y₀ hy₀ hab
    · have hNC_bca : ¬ Collinear ℝ ({b, c, a} : Set R3) := by
        have hEq : ({b, c, a} : Set R3) = {a, b, c} := by ext q; simp; tauto
        rwa [hEq]
      have hy_bca : y₀ ∈ convexHull ℝ ({b, c, a} : Set R3) := by
        have hEq : ({b, c, a} : Set R3) = {a, b, c} := by ext q; simp; tauto
        rwa [hEq]
      have hcent_bca : triCentroid (a, b, c) = (1 / 3 : ℝ) • (b + c + a) := by
        unfold triCentroid; ext i; simp; ring
      rw [hcent_bca] at hbc
      exact hNotSeg b c a hNC_bca y₀ hy_bca hbc
    · have hNC_cab : ¬ Collinear ℝ ({c, a, b} : Set R3) := by
        have hEq : ({c, a, b} : Set R3) = {a, b, c} := by ext q; simp; tauto
        rwa [hEq]
      have hy_cab : y₀ ∈ convexHull ℝ ({c, a, b} : Set R3) := by
        have hEq : ({c, a, b} : Set R3) = {a, b, c} := by ext q; simp; tauto
        rwa [hEq]
      have hcent_cab : triCentroid (a, b, c) = (1 / 3 : ℝ) • (c + a + b) := by
        unfold triCentroid; ext i; simp; ring
      rw [hcent_cab] at hca
      exact hNotSeg c a b hNC_cab y₀ hy_cab hca

  have hInt_Mb : interior M_b = U_b ∩ openCube3 R_box := by
    apply Set.Subset.antisymm
    · intro y hy
      have hy_open : y ∈ openCube3 R_box := by
        rw [← hIntCube]
        exact interior_mono Set.inter_subset_right hy
      refine ⟨?_, hy_open⟩
      have hy_Mb : y ∈ M_b := interior_subset hy
      by_contra hy_notUb
      have hy_S : y ∈ S_sig := by
        rcases hy_Mb.1 with hyS | hyU
        · exact hyS
        · exact False.elim (hy_notUb hyU)
      rcases hy_S with ⟨t₀, ht₀, hy_t₀⟩
      obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      let denom : ℝ := 4 * (‖triCentroid t₀ - y‖ + 1)
      have hdenom_pos : 0 < denom := by
        dsimp [denom]
        linarith [norm_nonneg (triCentroid t₀ - y)]
      let θ : ℝ := min (1 / 2) (ε / denom)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε_pos hdenom_pos)
      have hθ_le1 : θ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      let z : R3 := (1 - θ) • y + θ • triCentroid t₀
      have hz_open : z ∈ surfTriOpen t₀ :=
        hPerturbOpen t₀ (hNonCol t₀ ht₀) y hy_t₀ θ hθ_pos hθ_le1
      have hdist_zy : dist z y < ε / 2 := by
        rw [dist_eq_norm]
        have hsub : z - y = θ • (triCentroid t₀ - y) := by
          dsimp [z]; ext i; simp; ring
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
        have hθ_le : θ ≤ ε / denom := min_le_right _ _
        have hmul_le : θ * ‖triCentroid t₀ - y‖ ≤ (ε / denom) * ‖triCentroid t₀ - y‖ :=
          mul_le_mul_of_nonneg_right hθ_le (norm_nonneg _)
        have hlt : (ε / denom) * ‖triCentroid t₀ - y‖ < ε / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ hdenom_pos (by norm_num : (0 : ℝ) < 2)]
          dsimp [denom]
          nlinarith [norm_nonneg (triCentroid t₀ - y)]
        linarith
      obtain ⟨hq0_ex, hq1_ex⟩ := hJump t₀ ht₀ z hz_open (ε / 2) (by linarith)
      have ⟨q, hq_ball, hq_Unot⟩ : ∃ q ∈ Metric.ball z (ε / 2), q ∈ U_not := by
        cases b_side
        · obtain ⟨q₁, hq₁_b, hq₁_not, hq₁_t⟩ := hq1_ex
          exact ⟨q₁, hq₁_b, hq₁_not, hq₁_t⟩
        · obtain ⟨q₀, hq₀_b, hq₀_not, hq₀_f⟩ := hq0_ex
          exact ⟨q₀, hq₀_b, hq₀_not, hq₀_f⟩
      have hq_Mb : q ∈ M_b := by
        apply interior_subset
        apply hBall
        rw [Metric.mem_ball] at hq_ball ⊢
        calc dist q y ≤ dist q z + dist z y := dist_triangle q z y
          _ < ε / 2 + ε / 2 := add_lt_add hq_ball hdist_zy
          _ = ε := by ring
      have hq_compl : q ∈ U_notᶜ := by
        rw [← hCompl]
        exact hq_Mb.1
      exact hq_compl hq_Unot
    · refine interior_maximal ?_ (hOpen_Ub.inter hOpenCube)
      rintro y ⟨hyU, hyC⟩
      exact ⟨Or.inr hyU, fun i => le_of_lt (hyC i)⟩

  have hBdry_Mb : ∀ y ∈ openCube3 R_box, y ∈ M_b \ interior M_b ↔ y ∈ S_sig := by
    intro y hy_open
    have hy_closed : y ∈ closedCube3 R_box := fun i => le_of_lt (hy_open i)
    rw [hInt_Mb]
    constructor
    · rintro ⟨⟨hySU, _⟩, hyNotInt⟩
      rcases hySU with hyS | hyU
      · exact hyS
      · exact False.elim (hyNotInt ⟨hyU, hy_open⟩)
    · intro hyS
      refine ⟨⟨Or.inl hyS, hy_closed⟩, ?_⟩
      rintro ⟨⟨hyNotS, _⟩, _⟩
      exact hyNotS hyS

  have hRegClosed : closure (interior M_b) = M_b := by
    apply Set.Subset.antisymm
    · exact closure_minimal interior_subset hClosed_Mb
    · intro y hy_Mb
      rw [Metric.mem_closure_iff]
      intro ε hε_pos
      rcases hy_Mb.1 with hyS | hyU
      · have hy_open : y ∈ openCube3 R_box := hInCube hyS
        obtain ⟨δ_c, hδ_c_pos, hBall_c⟩ := Metric.isOpen_iff.mp hOpenCube y hy_open
        let r : ℝ := min ε δ_c
        have hr_pos : 0 < r := lt_min hε_pos hδ_c_pos
        rcases hyS with ⟨t₀, ht₀, hy_t₀⟩
        let denom : ℝ := 4 * (‖triCentroid t₀ - y‖ + 1)
        have hdenom_pos : 0 < denom := by
          dsimp [denom]
          linarith [norm_nonneg (triCentroid t₀ - y)]
        let θ : ℝ := min (1 / 2) (r / denom)
        have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hr_pos hdenom_pos)
        have hθ_le1 : θ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
        let z : R3 := (1 - θ) • y + θ • triCentroid t₀
        have hz_open : z ∈ surfTriOpen t₀ :=
          hPerturbOpen t₀ (hNonCol t₀ ht₀) y hy_t₀ θ hθ_pos hθ_le1
        have hdist_zy : dist z y < r / 2 := by
          rw [dist_eq_norm]
          have hsub : z - y = θ • (triCentroid t₀ - y) := by
            dsimp [z]; ext i; simp; ring
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
          have hθ_le : θ ≤ r / denom := min_le_right _ _
          have hmul_le : θ * ‖triCentroid t₀ - y‖ ≤ (r / denom) * ‖triCentroid t₀ - y‖ :=
            mul_le_mul_of_nonneg_right hθ_le (norm_nonneg _)
          have hlt : (r / denom) * ‖triCentroid t₀ - y‖ < r / 2 := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ hdenom_pos (by norm_num : (0 : ℝ) < 2)]
            dsimp [denom]
            nlinarith [norm_nonneg (triCentroid t₀ - y)]
          linarith
        obtain ⟨hq0_ex, hq1_ex⟩ := hJump t₀ ht₀ z hz_open (r / 2) (by linarith)
        have ⟨w, hw_ball, hw_Ub⟩ : ∃ w ∈ Metric.ball z (r / 2), w ∈ U_b := by
          cases b_side
          · obtain ⟨q₀, hq₀_b, hq₀_not, hq₀_f⟩ := hq0_ex
            exact ⟨q₀, hq₀_b, hq₀_not, hq₀_f⟩
          · obtain ⟨q₁, hq₁_b, hq₁_not, hq₁_t⟩ := hq1_ex
            exact ⟨q₁, hq₁_b, hq₁_not, hq₁_t⟩
        have hdist_wy : dist w y < r := by
          rw [Metric.mem_ball] at hw_ball
          calc dist w y ≤ dist w z + dist z y := dist_triangle w z y
            _ < r / 2 + r / 2 := add_lt_add hw_ball hdist_zy
            _ = r := by ring
        have hw_open : w ∈ openCube3 R_box := by
          apply hBall_c
          rw [Metric.mem_ball]
          exact lt_of_lt_of_le hdist_wy (min_le_right ε δ_c)
        refine ⟨w, ?_, ?_⟩
        · rw [hInt_Mb]; exact ⟨hw_Ub, hw_open⟩
        · rw [dist_comm]; exact lt_of_lt_of_le hdist_wy (min_le_left ε δ_c)
      · obtain ⟨δ, hδ_pos, hBall_u⟩ := Metric.isOpen_iff.mp hOpen_Ub y hyU
        let r : ℝ := min ε δ
        have hr_pos : 0 < r := lt_min hε_pos hδ_pos
        let denom : ℝ := 2 * (‖y‖ + 1)
        have hdenom_pos : 0 < denom := by
          dsimp [denom]
          linarith [norm_nonneg y]
        let θ : ℝ := min (1 / 2) (r / denom)
        have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hr_pos hdenom_pos)
        have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
        let w : R3 := (1 - θ) • y
        have hdist_yw : dist y w < r := by
          rw [dist_eq_norm]
          have hsub : y - w = θ • y := by
            dsimp [w]; ext i; simp; ring
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
          have hθ_le : θ ≤ r / denom := min_le_right _ _
          have hmul_le : θ * ‖y‖ ≤ (r / denom) * ‖y‖ :=
            mul_le_mul_of_nonneg_right hθ_le (norm_nonneg y)
          have hlt : (r / denom) * ‖y‖ < r := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom_pos]
            dsimp [denom]
            nlinarith [norm_nonneg y]
          linarith
        have hw_Ub : w ∈ U_b := by
          apply hBall_u
          rw [Metric.mem_ball, dist_comm]
          exact lt_of_lt_of_le hdist_yw (min_le_right ε δ)
        have hw_open : w ∈ openCube3 R_box := by
          intro i
          change |(1 - θ) * y i| < R_box
          have h1θ_pos : 0 < 1 - θ := by linarith
          rw [abs_mul, abs_of_pos h1θ_pos]
          have hy_le : |y i| ≤ R_box := hy_Mb.2 i
          have hmul : (1 - θ) * |y i| ≤ (1 - θ) * R_box :=
            mul_le_mul_of_nonneg_left hy_le (le_of_lt h1θ_pos)
          have hθR_pos : 0 < θ * R_box := mul_pos hθ_pos hR_pos
          linarith
        refine ⟨w, ?_, lt_of_lt_of_le hdist_yw (min_le_left ε δ)⟩
        rw [hInt_Mb]
        exact ⟨hw_Ub, hw_open⟩

  have hPartition : ∃ cells_b : List PolyCell3, IsPolyCellPartition M_b cells_b := by
    let seedCells : List PolyCell3 :=
      K_sig.map (fun t =>
        let n := crossR3 (t.2.1 - t.1) (t.2.2 - t.1)
        [(n, inner ℝ n t.1)])
    refine _hTK.2.2.2.2 M_b R_box seedCells hR_pos hClosed_Mb Set.inter_subset_right hRegClosed ?_
    intro Q _hQ_ne hQ_cube hQ_sign hQ_hit
    have hConv_Q : Convex ℝ (polyCellSet Q) := by
      intro x hx y hy α β hα hβ hαβ p hp
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc α * inner ℝ p.1 x + β * inner ℝ p.1 y
          ≤ α * p.2 + β * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx p hp) hα)
              (mul_le_mul_of_nonneg_left (hy p hp) hβ)
        _ = (α + β) * p.2 := by ring
        _ = p.2 := by rw [hαβ, one_mul]
    have hPre_intQ : IsPreconnected (interior (polyCellSet Q)) :=
      hConv_Q.interior.isPreconnected
    have hIntQ_cube : interior (polyCellSet Q) ⊆ openCube3 R_box := by
      rw [← hIntCube]
      exact interior_mono hQ_cube
    have hIntQ_avoid_S : ∀ z ∈ interior (polyCellSet Q), z ∉ S_sig := by
      rintro z hz_intQ ⟨t, ht, hz_t⟩
      let n : R3 := crossR3 (t.2.1 - t.1) (t.2.2 - t.1)
      let b₀ : ℝ := inner ℝ n t.1
      have hn_sq_pos : 0 < ‖n‖ ^ 2 := hCrossPos t.1 t.2.1 t.2.2 (hNonCol t ht)
      have hn_pos : 0 < ‖n‖ := by
        by_contra hle
        have h0 : ‖n‖ = 0 := le_antisymm (le_of_not_gt hle) (norm_nonneg n)
        rw [h0] at hn_sq_pos
        norm_num at hn_sq_pos
      have hn_ne : n ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hn_pos)
      have hz_plane : inner ℝ n z = b₀ := hTriOnPlane t z hz_t
      have hH_mem : [(n, b₀)] ∈ seedCells := List.mem_map_of_mem ht
      have hSign := hQ_sign [(n, b₀)] hH_mem (n, b₀) (List.mem_singleton.mpr rfl) hn_ne
      obtain ⟨ε, hε_pos, hBall_Q⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_intQ
      let r : ℝ := ε / (2 * ‖n‖)
      have hr_pos : 0 < r := div_pos hε_pos (by linarith)
      have hrn_norm : ‖r • n‖ = ε / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
        dsimp [r]
        field_simp [ne_of_gt hn_pos]
      have hxp_Q : z + r • n ∈ polyCellSet Q := by
        apply interior_subset
        apply hBall_Q
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hrn_norm]
        linarith
      have hxm_Q : z - r • n ∈ polyCellSet Q := by
        apply interior_subset
        apply hBall_Q
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hrn_norm]
        linarith
      have hr_nsq_pos : 0 < r * ‖n‖ ^ 2 := mul_pos hr_pos hn_sq_pos
      rcases hSign with hLe | hGe
      · have h1 : inner ℝ n (z + r • n) ≤ b₀ := hLe (z + r • n) hxp_Q
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hz_plane] at h1
        linarith
      · have h2 : b₀ ≤ inner ℝ n (z - r • n) := hGe (z - r • n) hxm_Q
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hz_plane] at h2
        linarith
    let V_out : Set R3 := U_not ∩ openCube3 R_box
    have hOpen_Vout : IsOpen V_out := hOpen_Unot.inter hOpenCube
    have hDisj_V : Disjoint (interior M_b) V_out := by
      rw [hInt_Mb, Set.disjoint_left]
      rintro y ⟨hyUb, _⟩ ⟨hyUnot, _⟩
      exact Set.disjoint_left.mp hDisj_U hyUb hyUnot
    have hSub_union : interior (polyCellSet Q) ⊆ interior M_b ∪ V_out := by
      intro z hz_intQ
      have hz_cube : z ∈ openCube3 R_box := hIntQ_cube hz_intQ
      have hz_notS : z ∉ S_sig := hIntQ_avoid_S z hz_intQ
      rw [hInt_Mb]
      by_cases hω : ω₂ z = b_side
      · exact Or.inl ⟨⟨hz_notS, hω⟩, hz_cube⟩
      · right
        refine ⟨⟨hz_notS, ?_⟩, hz_cube⟩
        cases b_side <;> cases hω' : ω₂ z <;> simp_all
    exact hPre_intQ.subset_left_of_subset_union
      isOpen_interior hOpen_Vout hDisj_V hSub_union hQ_hit

  exact ⟨hCompact_Mb, hInt_Mb, hBdry_Mb, hPartition⟩


theorem capped_annulus_two_sided_poly_separation (_hTK : PAOrientedToolkitProp)
    (hWind : WindingEngineSpec)
    (hMeisters : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q ε tris ∧
        (ε = 1 →
          ∃ (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
            ParabolaHomeoData Q tris uTris Φ))
    (η : ℝ) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h_tilde h_tilde_inv : R3 → R3)
    (c_in c_mid c_out : ℝ) (p : ℝ × ℝ) (r₀ : ℝ)
    (K domTris : List AnnTri3) (f_A : R3 → R3)
    (hCont_ht : Continuous h_tilde)
    (hOpen_ht : IsOpen (h_tilde '' Set.univ))
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hPA_ht : ∀ N : ℕ, 1 ≤ N →
      IsPiecewiseAffineMapOn
        {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N : ℝ) ∧ |x 2| ≤ (N : ℝ)} h_tilde)
    (hCutoffs :
      let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
      1 - η < c_in ∧ c_in < c_mid ∧ c_mid < c₁ ∧ c₁ < c_out ∧ c_out < 1 - (1 / 2 : ℝ) * η)
    (hr₀_pos : 0 < r₀)
    (hK_ne : K ≠ [])
    (hOri_K : IsOrientedTriSurf2 K)
    (hPA_f : IsPAOnTriSurf domTris (sqTubeDom (1 - (3 / 4 : ℝ) * η) p r₀) f_A)
    (hInj_f : Set.InjOn f_A (sqTubeDom (1 - (3 / 4 : ℝ) * η) p r₀))
    (hImg_f : f_A '' sqTubeDom (1 - (3 / 4 : ℝ) * η) p r₀ = annSurfCarrier K)
    (hCol_f : ∀ x ∈ sqTubeDom (1 - (3 / 4 : ℝ) * η) p r₀, c_in ≤ |x 0| → f_A x = h_tilde x)
    (hMid_f : ∀ x ∈ sqTubeDom (1 - (3 / 4 : ℝ) * η) p r₀,
      |x 0| < c_mid → f_A x ∈ h_tilde '' {u : R3 | |u 0| < c_mid}) :
    let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
    let c_a : ℝ := c_in + (1 / 4 : ℝ) * (c_mid - c_in)
    ∃ (M_pos M_neg : Set R3) (cells_pos cells_neg : List PolyCell3) (R_box ε₀ : ℝ),
      0 < R_box ∧
      ε₀ ∈ Set.Ioo (0 : ℝ) (min (r₀ / 4) (1 / 8)) ∧
      annBdryCarrier K =
        h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} ∧
      IsCompact M_pos ∧ IsPolyCellPartition M_pos cells_pos ∧
      IsCompact M_neg ∧ IsPolyCellPartition M_neg cells_neg ∧
      annSurfCarrier K ⊆ openCube3 R_box ∧
      h_tilde '' (sqTubeShellDom c_out p (r₀ - ε₀) (r₀ + ε₀)) ⊆ openCube3 R_box ∧
      (∀ x ∈ sqTubeDom c_out p r₀,
        let y := if |x 0| ≤ c₁ then f_A x else h_tilde x
        y ∈ (M_pos \ interior M_pos) ∩ (M_neg \ interior M_neg)) ∧
      (∀ y ∈ openCube3 R_box ∩ h_tilde '' {u : R3 | |u 0| < c_mid},
        (y ∈ M_pos ∩ M_neg ↔ y ∈ annSurfCarrier K) ∧
        (y ∈ M_pos \ interior M_pos ↔ y ∈ annSurfCarrier K) ∧
        (y ∈ M_neg \ interior M_neg ↔ y ∈ annSurfCarrier K)) ∧
      (∀ x ∈ sqTubeShellDom c_out p (r₀ - ε₀) (r₀ + ε₀), c_a ≤ |x 0| →
        (r₀ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) →
          h_tilde x ∈ M_pos ∧
            (h_tilde x ∈ M_pos \ interior M_pos ↔ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀)) ∧
        (max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ →
          h_tilde x ∈ M_neg ∧
            (h_tilde x ∈ M_neg \ interior M_neg ↔ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀))) :=
by
  classical
  have _ := hMeisters
  have hη_pos : 0 < η := hη.1
  have hη_lt : η < 1 / 2 := hη.2
  let c₁ : ℝ := 1 - (3 / 4 : ℝ) * η
  have hc₁_def : c₁ = 1 - (3 / 4 : ℝ) * η := rfl
  let c_a : ℝ := c_in + (1 / 4 : ℝ) * (c_mid - c_in)
  have ⟨hCut_in, hCut_mid, hCut_c1_raw, hCut_out_raw, hCut_hi⟩ :
      1 - η < c_in ∧ c_in < c_mid ∧ c_mid < c₁ ∧ c₁ < c_out ∧
        c_out < 1 - (1 / 2 : ℝ) * η := hCutoffs
  have hCut_c1 : c_mid < c₁ := hCut_c1_raw
  have hCut_out : c₁ < c_out := hCut_out_raw
  let c_cap : ℝ := (c_out + (1 - (1 / 2 : ℝ) * η)) / 2
  have hc₁_pos : 0 < c₁ := by linarith
  have hcin_ca : c_in < c_a := by dsimp [c_a]; linarith
  have hca_mid : c_a < c_mid := by dsimp [c_a]; linarith
  have hca_pos : 0 < c_a := by linarith
  have hcout_cap : c_out < c_cap := by dsimp [c_cap]; linarith
  have hcap_hi : c_cap < 1 - (1 / 2 : ℝ) * η := by dsimp [c_cap]; linarith
  have hc₁_cap : c₁ < c_cap := by linarith
  have hcap_pos : 0 < c_cap := by linarith
  have hcap_lt1 : c_cap < 1 := by linarith

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_rp : Continuous (fun x : R3 => max (|x 1 - p.1|) (|x 2 - p.2|)) :=
    (((hCont_coord 1).sub continuous_const).abs).max
      (((hCont_coord 2).sub continuous_const).abs)

  have hInj_ht : Function.Injective h_tilde :=
    Function.LeftInverse.injective hLeft_ht
  have hRight_ht : ∀ y ∈ h_tilde '' Set.univ, h_tilde (h_tilde_inv y) = y := by
    rintro y ⟨x, _, rfl⟩
    rw [hLeft_ht]
  have hOpenMap_ht : ∀ U : Set R3, IsOpen U → IsOpen (h_tilde '' U) := by
    intro U hU
    have hEq : h_tilde '' U = (h_tilde '' Set.univ) ∩ h_tilde_inv ⁻¹' U := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, Set.mem_univ x, rfl⟩, by rw [Set.mem_preimage, hLeft_ht]; exact hx⟩
      · rintro ⟨hy_univ, hy_pre⟩
        exact ⟨h_tilde_inv y, hy_pre, hRight_ht y hy_univ⟩
    rw [hEq]
    exact hCont_inv.isOpen_inter_preimage hOpen_ht hU

  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    have hnorm_sq : ‖u‖ ^ 2 = ∑ j : Fin 3, ‖u.ofLp j‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    rw [h0', h1', h2'] at hnorm_sq
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    have h012 : |u 0| ≤ ‖u‖ ∧ |u 1| ≤ ‖u‖ ∧ |u 2| ≤ ‖u‖ :=
      ⟨by nlinarith [abs_nonneg (u 0), sq_nonneg |u 1|, sq_nonneg |u 2|],
       by nlinarith [abs_nonneg (u 1), sq_nonneg |u 0|, sq_nonneg |u 2|],
       by nlinarith [abs_nonneg (u 2), sq_nonneg |u 0|, sq_nonneg |u 1|]⟩
    fin_cases i
    · exact h012.1
    · exact h012.2.1
    · exact h012.2.2

  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    have hClosedCube : IsClosed (closedCube3 B) := by
      have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) hClosedCube ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x M (le_max_right B 0) (fun i => le_trans (hx i) (le_max_left B 0))

  
  have hConf_K : caps_IsConfSurf2 K := by
    refine ⟨hOri_K.1, hOri_K.2.1, hOri_K.2.2.1, ?_, hOri_K.2.2.2.1⟩
    have hDisjEdges : ∀ (L : List AnnTri3), L.Nodup → (annDirEdges L).Nodup →
        ∀ t₁ ∈ L, ∀ t₂ ∈ L, t₁ ≠ t₂ →
          ∀ e ∈ [(t₁.1, t₁.2.1), (t₁.2.1, t₁.2.2), (t₁.2.2, t₁.1)],
            e ∉ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] := by
      intro L hNdL hNdE
      induction L with
      | nil => simp
      | cons u us ih =>
        rcases List.nodup_cons.mp hNdL with ⟨_, hus_nd⟩
        change ([(u.1, u.2.1), (u.2.1, u.2.2), (u.2.2, u.1)] ++ annDirEdges us).Nodup at hNdE
        rcases List.nodup_append.mp hNdE with ⟨_, hus_ndE, hdisj⟩
        intro t₁ ht₁ t₂ ht₂ hne e he₁ he₂
        rcases List.mem_cons.mp ht₁ with rfl | ht₁'
        · rcases List.mem_cons.mp ht₂ with rfl | ht₂'
          · exact hne rfl
          · exact hdisj e he₁ e (List.mem_flatMap.mpr ⟨t₂, ht₂', he₂⟩) rfl
        · rcases List.mem_cons.mp ht₂ with rfl | ht₂'
          · exact hdisj e he₂ e (List.mem_flatMap.mpr ⟨t₁, ht₁', he₁⟩) rfl
          · exact ih hus_nd hus_ndE t₁ ht₁' t₂ ht₂' hne e he₁ he₂
    have hDistinctVerts : ∀ t : AnnTri3, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
      rintro ⟨p₀, p₁, p₂⟩ hNC
      dsimp only at hNC ⊢
      refine ⟨?_, ?_, ?_⟩
      · intro h01; rw [h01] at hNC
        exact hNC (by
          have hEq : ({p₁, p₁, p₂} : Set R3) = {p₁, p₂} := by ext z; simp
          rw [hEq]; exact collinear_pair ℝ p₁ p₂)
      · intro h12; rw [h12] at hNC
        exact hNC (by
          have hEq : ({p₀, p₂, p₂} : Set R3) = {p₀, p₂} := by ext z; simp
          rw [hEq]; exact collinear_pair ℝ p₀ p₂)
      · intro h20; rw [h20] at hNC
        exact hNC (by
          have hEq : ({p₀, p₁, p₀} : Set R3) = {p₀, p₁} := by ext z; simp; tauto
          rw [hEq]; exact collinear_pair ℝ p₀ p₁)
    have hNoOppFan : ∀ (v b c : R3) (arrows : List (R3 × R3)),
        IsValidVertexFan arrows v → (b, c) ∈ arrows → (c, b) ∈ arrows → False := by
      rintro v b c arrows ⟨us, hus_nd, _, hFan⟩ hbc hcb
      rcases hFan with ⟨h3, hPerm⟩ | ⟨h2, hPerm⟩
      · rcases List.mem_map.mp (hPerm.subset hbc) with ⟨i, _, hi⟩
        rcases List.mem_map.mp (hPerm.subset hcb) with ⟨j, _, hj⟩
        rcases Prod.mk.inj hi with ⟨hib, hic⟩
        rcases Prod.mk.inj hj with ⟨hjc, hjb⟩
        have hji : j.val = (i.val + 1) % us.length :=
          (hus_nd.getElem_inj_iff).mp (hjc.trans hic.symm)
        have hij : (j.val + 1) % us.length = i.val :=
          (hus_nd.getElem_inj_iff).mp (hjb.trans hib.symm)
        have hi_lt : i.val < us.length := i.isLt
        have hj_lt : j.val < us.length := j.isLt
        by_cases hi1 : i.val + 1 < us.length <;> by_cases hj1 : j.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hi1] at hji; rw [Nat.mod_eq_of_lt hj1] at hij; omega
        · rw [Nat.mod_eq_of_lt hi1] at hji
          have hj_eq : j.val + 1 = us.length := by omega
          rw [hj_eq, Nat.mod_self] at hij; omega
        · have hi_eq : i.val + 1 = us.length := by omega
          rw [hi_eq, Nat.mod_self] at hji; rw [Nat.mod_eq_of_lt hj1] at hij; omega
        · have hi_eq : i.val + 1 = us.length := by omega
          rw [hi_eq, Nat.mod_self] at hji; omega
      · rcases List.mem_map.mp (hPerm.subset hbc) with ⟨i, _, hi⟩
        rcases List.mem_map.mp (hPerm.subset hcb) with ⟨j, _, hj⟩
        rcases Prod.mk.inj hi with ⟨hib, hic⟩
        rcases Prod.mk.inj hj with ⟨hjc, hjb⟩
        have hji : j.val = i.val + 1 := (hus_nd.getElem_inj_iff).mp (hjc.trans hic.symm)
        have hij : j.val + 1 = i.val := (hus_nd.getElem_inj_iff).mp (hjb.trans hib.symm)
        omega
    rintro ⟨a, b, c⟩ ht₁ ⟨x, y, z⟩ ht₂ hne hSetEq
    obtain ⟨hab, _, hca⟩ := hDistinctVerts (a, b, c) (hOri_K.2.2.1 _ ht₁)
    obtain ⟨hxy, hyz, hzx⟩ := hDistinctVerts (x, y, z) (hOri_K.2.2.1 _ ht₂)
    dsimp only at hSetEq
    have hx_mem : x = a ∨ x = b ∨ x = c := by
      have : x ∈ ({a, b, c} : Set R3) := hSetEq ▸ (by simp)
      simpa using this
    have hy_mem : y = a ∨ y = b ∨ y = c := by
      have : y ∈ ({a, b, c} : Set R3) := hSetEq ▸ (by simp)
      simpa using this
    have hz_mem : z = a ∨ z = b ∨ z = c := by
      have : z ∈ ({a, b, c} : Set R3) := hSetEq ▸ (by simp)
      simpa using this
    have ha_verts : a ∈ annSurfVerts K := by
      let _ : DecidableEq R3 := Classical.decEq R3
      exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨(a, b, c), ht₁, by simp⟩)
    have hFan_a := hOri_K.2.2.2.2 a ha_verts
    have hbc_arr : (b, c) ∈ annLinkArrows K a := by
      unfold annLinkArrows
      exact List.mem_filterMap.mpr ⟨(a, b, c), ht₁, by simp⟩
    have ha_ne_b : a ≠ b := hab
    have ha_ne_c : a ≠ c := hca.symm
    rcases hx_mem with hx | hx | hx <;>
      rcases hy_mem with hy | hy | hy <;>
      rcases hz_mem with hz | hz | hz
    all_goals rw [hx, hy, hz] at ht₂ hne hxy hyz hzx
    all_goals try exact absurd rfl hxy
    all_goals try exact absurd rfl hyz
    all_goals try exact absurd rfl hzx
    · exact hne rfl
    · refine hNoOppFan a b c (annLinkArrows K a) hFan_a hbc_arr ?_
      unfold annLinkArrows
      exact List.mem_filterMap.mpr ⟨(a, c, b), ht₂, by simp⟩
    · refine hNoOppFan a b c (annLinkArrows K a) hFan_a hbc_arr ?_
      unfold annLinkArrows
      exact List.mem_filterMap.mpr ⟨(b, a, c), ht₂, by simp [hab]⟩
    · exact hDisjEdges K hOri_K.1 hOri_K.2.1 (a, b, c) ht₁ (b, c, a) ht₂ hne
        (a, b) (by simp) (by simp)
    · exact hDisjEdges K hOri_K.1 hOri_K.2.1 (a, b, c) ht₁ (c, a, b) ht₂ hne
        (a, b) (by simp) (by simp)
    · refine hNoOppFan a b c (annLinkArrows K a) hFan_a hbc_arr ?_
      unfold annLinkArrows
      exact List.mem_filterMap.mpr ⟨(c, b, a), ht₂, by simp [ha_ne_c, ha_ne_b]⟩

  have hBdry_K : annBdryCarrier K =
      h_tilde '' {x : R3 | |x 0| = c₁ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀} :=
    collar_aligned_annulus_bdry_invariance _hTK hWind η hη h_tilde h_tilde_inv c_in p r₀
      K domTris f_A hCont_ht hLeft_ht hPA_ht hCut_in (by linarith)
      hr₀_pos hK_ne hOri_K hPA_f hInj_f hImg_f hCol_f

  let N_col : ℕ := Nat.ceil (|p.1| + |p.2| + r₀ + 2) + 1
  have hN_col_ge1 : 1 ≤ N_col := by dsimp [N_col]; omega
  let B_col : Set R3 :=
    {x : R3 | 1 - η ≤ |x 0| ∧ |x 0| ≤ 1 ∧ |x 1| ≤ (N_col : ℝ) ∧ |x 2| ≤ (N_col : ℝ)}
  have hSub_tail : caps_tailDomSet c₁ c_cap p r₀ ⊆ B_col := by
    have hN_bound : |p.1| + |p.2| + r₀ + 2 ≤ (N_col : ℝ) := by
      have hceil : |p.1| + |p.2| + r₀ + 2 ≤ (Nat.ceil (|p.1| + |p.2| + r₀ + 2) : ℝ) :=
        Nat.le_ceil _
      have hcast : (N_col : ℝ) = (Nat.ceil (|p.1| + |p.2| + r₀ + 2) : ℝ) + 1 := by
        dsimp [N_col]; push_cast; ring
      linarith
    intro u hu
    have hu_bds : c₁ ≤ |u 0| ∧ |u 0| ≤ c_cap ∧ max (|u 1 - p.1|) (|u 2 - p.2|) ≤ r₀ := by
      rcases hu with ⟨h0a, h0b, hr⟩ | ⟨h0eq, hr⟩
      · exact ⟨h0a, h0b, le_of_eq hr⟩
      · exact ⟨by linarith, le_of_eq h0eq, hr⟩
    rcases hu_bds with ⟨hu0a, hu0b, hur⟩
    have hu1 : |u 1 - p.1| ≤ r₀ := le_trans (le_max_left _ _) hur
    have hu2 : |u 2 - p.2| ≤ r₀ := le_trans (le_max_right _ _) hur
    have htri1 : |u 1| ≤ |u 1 - p.1| + |p.1| := by
      calc |u 1| = |(u 1 - p.1) + p.1| := by ring_nf
        _ ≤ |u 1 - p.1| + |p.1| := abs_add_le _ _
    have htri2 : |u 2| ≤ |u 2 - p.2| + |p.2| := by
      calc |u 2| = |(u 2 - p.2) + p.2| := by ring_nf
        _ ≤ |u 2 - p.2| + |p.2| := abs_add_le _ _
    exact ⟨by dsimp [c₁] at hu0a; linarith, by linarith,
      by linarith [abs_nonneg p.2], by linarith [abs_nonneg p.1]⟩

  obtain ⟨K_tail, _, hConf_Ktail, hImg_Ktail, hBdry_Ktail_raw⟩ :=
    tail_cup_plane_cut_and_pa_pushforward c₁ c_cap p r₀ B_col h_tilde hc₁_pos hc₁_cap hr₀_pos
      hSub_tail (hPA_ht N_col hN_col_ge1) hInj_ht
  have hBdry_eq : annBdryCarrier K_tail = annBdryCarrier K :=
    hBdry_Ktail_raw.trans hBdry_K.symm

  have hBdrySubSurf : ∀ S : List AnnTri3, annBdryCarrier S ⊆ annSurfCarrier S := by
    rintro S y ⟨e, he_bdry, hy_seg⟩
    have he_dir : e ∈ annDirEdges S := (List.mem_filter.mp he_bdry).1
    rcases List.mem_flatMap.mp he_dir with ⟨t, ht_S, he_t⟩
    refine ⟨t, ht_S, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
    rcases he_t with rfl | rfl | rfl
    · exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hy_seg
    · exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hy_seg
    · exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hy_seg

  have hInter_KKtail : annSurfCarrier K ∩ annSurfCarrier K_tail = annBdryCarrier K := by
    apply Set.Subset.antisymm
    · rintro y ⟨hy_K, hy_tail⟩
      rw [← hImg_f] at hy_K
      rw [hImg_Ktail] at hy_tail
      rcases hy_K with ⟨x, hx_D1, hfx⟩
      rcases hy_tail with ⟨w, hw_tail, hhw⟩
      have hw_c1 : c₁ ≤ |w 0| := by
        rcases hw_tail with ⟨h0a, _, _⟩ | ⟨h0eq, _⟩
        · exact h0a
        · linarith
      by_cases hx_lt : |x 0| < c_mid
      · obtain ⟨u, hu_lt, hhu⟩ := hMid_f x hx_D1 hx_lt
        change |u 0| < c_mid at hu_lt
        have huw : u = w := hInj_ht (hhu.trans (hfx.trans hhw.symm))
        rw [huw] at hu_lt
        linarith
      · have hx_ge : c_mid ≤ |x 0| := le_of_not_gt hx_lt
        have hfx_ht : f_A x = h_tilde x := hCol_f x hx_D1 (by linarith)
        have hxw : x = w := hInj_ht ((hfx_ht.symm.trans hfx).trans hhw.symm)
        have hx0_eq : |x 0| = c₁ := le_antisymm hx_D1.1 (hxw ▸ hw_c1)
        rw [hBdry_K]
        exact ⟨x, ⟨hx0_eq, hx_D1.2⟩, hfx_ht.symm.trans hfx⟩
    · intro y hy
      exact ⟨hBdrySubSurf K hy, hBdrySubSurf K_tail (hBdry_eq.symm ▸ hy)⟩

  obtain ⟨ω₂, hOpen_f, hOpen_t, hJump⟩ :=
    seam_glued_surf_mod2_ray_separation K K_tail hConf_K hConf_Ktail hInter_KKtail hBdry_eq
  let K_sig : List AnnTri3 := K ++ K_tail
  let S_sig : Set R3 := annSurfCarrier K_sig
  have hSsig_union : S_sig = annSurfCarrier K ∪ annSurfCarrier K_tail := by
    ext y; simp [S_sig, K_sig, annSurfCarrier, or_and_right, exists_or]
  have hNonCol_sig : ∀ t ∈ K_sig, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro t ht
    rcases List.mem_append.mp ht with htK | htT
    · exact hConf_K.2.2.1 t htK
    · exact hConf_Ktail.2.2.1 t htT

  
  have hCompSurf : ∀ S : List AnnTri3, IsCompact (annSurfCarrier S) := by
    intro S
    induction S with
    | nil =>
      have hEq : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
      rw [hEq]; exact isCompact_empty
    | cons t ts ih =>
      have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y; simp [annSurfCarrier, or_and_right, exists_or]
      rw [hEq]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
        ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
      exact (Set.Finite.isCompact_convexHull ℝ hFin).union ih

  have hComp_Ssig : IsCompact S_sig := hCompSurf K_sig
  have hNe_Ssig : S_sig.Nonempty := by
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil K hK_ne
    exact ⟨t₀.1, t₀, List.mem_append_left K_tail ht₀, subset_convexHull ℝ _ (by simp)⟩

  let X_big : Set R3 := sqTubeShellDom c_cap p (r₀ / 2) (r₀ + 1)
  have hClosed_Xbig : IsClosed X_big := by
    have hEq : X_big = {x : R3 | |x 0| ≤ c_cap} ∩
        ({x : R3 | r₀ / 2 ≤ max (|x 1 - p.1|) (|x 2 - p.2|)} ∩
         {x : R3 | max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + 1}) := by
      ext x; rfl
    rw [hEq]
    exact (isClosed_le (hCont_coord 0).abs continuous_const).inter
      ((isClosed_le continuous_const hCont_rp).inter (isClosed_le hCont_rp continuous_const))
  have hComp_Xbig : IsCompact X_big := by
    let B_big : ℝ := c_cap + |p.1| + |p.2| + r₀ + 2
    refine IsCompact.of_isClosed_subset (hCompactCube B_big) hClosed_Xbig ?_
    rintro x ⟨hx0, _, hxr_hi⟩ i
    have h1 : |x 1 - p.1| ≤ r₀ + 1 := le_trans (le_max_left _ _) hxr_hi
    have h2 : |x 2 - p.2| ≤ r₀ + 1 := le_trans (le_max_right _ _) hxr_hi
    have htri1 : |x 1| ≤ |x 1 - p.1| + |p.1| := by
      calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
        _ ≤ |x 1 - p.1| + |p.1| := abs_add_le _ _
    have htri2 : |x 2| ≤ |x 2 - p.2| + |p.2| := by
      calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
        _ ≤ |x 2 - p.2| + |p.2| := abs_add_le _ _
    have hb0 : |x 0| ≤ B_big := by dsimp [B_big]; linarith [abs_nonneg p.1, abs_nonneg p.2]
    have hb1 : |x 1| ≤ B_big := by dsimp [B_big]; linarith [abs_nonneg p.2]
    have hb2 : |x 2| ≤ B_big := by dsimp [B_big]; linarith [abs_nonneg p.1]
    fin_cases i
    · exact hb0
    · exact hb1
    · exact hb2

  let K_all : Set R3 := S_sig ∪ h_tilde '' X_big
  have hComp_Kall : IsCompact K_all :=
    hComp_Ssig.union (hComp_Xbig.image hCont_ht)
  have hNe_Kall : K_all.Nonempty := hNe_Ssig.mono Set.subset_union_left
  obtain ⟨y_max, _, hy_max⟩ :=
    hComp_Kall.exists_isMaxOn hNe_Kall continuous_norm.continuousOn
  let R_box : ℝ := ‖y_max‖ + 1
  have hR_box_pos : 0 < R_box := by dsimp [R_box]; linarith [norm_nonneg y_max]
  have hKall_in_cube : K_all ⊆ openCube3 R_box := by
    intro y hy i
    have hle : ‖y‖ ≤ ‖y_max‖ := hy_max hy
    have hcoord : |y i| ≤ ‖y‖ := hCoord_le_norm y i
    change |y i| < R_box
    dsimp [R_box]
    linarith
  have hSsig_in_cube : S_sig ⊆ openCube3 R_box :=
    Set.Subset.trans Set.subset_union_left hKall_in_cube
  have hK_in_cube : annSurfCarrier K ⊆ openCube3 R_box := by
    refine Set.Subset.trans ?_ hSsig_in_cube
    rw [hSsig_union]; exact Set.subset_union_left
  have hXbig_in_cube : h_tilde '' X_big ⊆ openCube3 R_box :=
    Set.Subset.trans Set.subset_union_right hKall_in_cube

  have hSsig_pre_u0 : ∀ u : R3, h_tilde u ∈ S_sig → |u 0| ≤ c_cap := by
    intro u hu
    rw [hSsig_union] at hu
    rcases hu with huK | huT
    · rw [← hImg_f] at huK
      rcases huK with ⟨x, hx_D1, hfx⟩
      by_cases hx_lt : |x 0| < c_mid
      · obtain ⟨w, hw_lt, hhw⟩ := hMid_f x hx_D1 hx_lt
        change |w 0| < c_mid at hw_lt
        have hwu : w = u := hInj_ht (hhw.trans hfx)
        rw [← hwu]; linarith
      · have hfx_ht : f_A x = h_tilde x := hCol_f x hx_D1 (by linarith)
        have hxu : x = u := hInj_ht (hfx_ht.symm.trans hfx)
        rw [← hxu]; linarith [hx_D1.1]
    · rw [hImg_Ktail] at huT
      rcases huT with ⟨w, hw_tail, hhw⟩
      have hwu : w = u := hInj_ht hhw
      rw [← hwu]
      rcases hw_tail with ⟨_, h0b, _⟩ | ⟨h0eq, _⟩
      · exact h0b
      · exact le_of_eq h0eq

  have hSsig_sub_univ : S_sig ⊆ h_tilde '' Set.univ := by
    intro y hy
    rw [hSsig_union] at hy
    rcases hy with hyK | hyT
    · rw [← hImg_f] at hyK
      rcases hyK with ⟨x, hx_D1, rfl⟩
      by_cases hx_lt : |x 0| < c_mid
      · rcases hMid_f x hx_D1 hx_lt with ⟨w, _, hhw⟩
        exact ⟨w, Set.mem_univ w, hhw⟩
      · exact ⟨x, Set.mem_univ x, (hCol_f x hx_D1 (by linarith)).symm⟩
    · rw [hImg_Ktail] at hyT
      rcases hyT with ⟨w, _, rfl⟩
      exact ⟨w, Set.mem_univ w, rfl⟩

  let g_rp : R3 → ℝ := fun y => max (|(h_tilde_inv y) 1 - p.1|) (|(h_tilde_inv y) 2 - p.2|)
  have hCont_grp : ContinuousOn g_rp S_sig :=
    hCont_rp.comp_continuousOn (hCont_inv.mono hSsig_sub_univ)
  obtain ⟨y_rmax, _, hy_rmax⟩ := hComp_Ssig.exists_isMaxOn hNe_Ssig hCont_grp
  let R_max : ℝ := max (r₀ + 1) (g_rp y_rmax)
  have hSsig_pre_rp : ∀ u : R3, h_tilde u ∈ S_sig → max (|u 1 - p.1|) (|u 2 - p.2|) ≤ R_max := by
    intro u hu
    have hle : g_rp (h_tilde u) ≤ g_rp y_rmax := hy_rmax hu
    have hleft : g_rp (h_tilde u) = max (|u 1 - p.1|) (|u 2 - p.2|) := by
      dsimp [g_rp]; rw [hLeft_ht u]
    rw [← hleft]
    exact le_trans hle (le_max_right _ _)

  let ε_init : ℝ := (1 / 2 : ℝ) * min (r₀ / 4) (1 / 8)
  have hmin_pos : 0 < min (r₀ / 4) (1 / 8) := lt_min (by linarith) (by norm_num)
  have hε_init_pos : 0 < ε_init := by dsimp [ε_init]; linarith
  have hε_init_lt : ε_init < min (r₀ / 4) (1 / 8) := by dsimp [ε_init]; linarith
  have hε_init_r : ε_init ≤ r₀ / 8 := by
    have : min (r₀ / 4) (1 / 8) ≤ r₀ / 4 := min_le_left _ _
    dsimp [ε_init]; linarith
  have hε_init_num : ε_init ≤ 1 / 16 := by
    have : min (r₀ / 4) (1 / 8) ≤ 1 / 8 := min_le_right _ _
    dsimp [ε_init]; linarith

  let D_cin : Set R3 := {u : R3 | u ∈ sqTubeDom c₁ p r₀ ∧ |u 0| ≤ c_in}
  have hComp_Dcin : IsCompact D_cin := by
    have hClosed : IsClosed D_cin :=
      ((isClosed_le (hCont_coord 0).abs continuous_const).inter
        (isClosed_eq hCont_rp continuous_const)).inter
        (isClosed_le (hCont_coord 0).abs continuous_const)
    refine IsCompact.of_isClosed_subset hComp_Xbig hClosed ?_
    rintro u ⟨⟨hu0, hur⟩, _⟩
    exact ⟨by linarith, by rw [hur]; linarith, by rw [hur]; linarith⟩
  let F_cin : Set R3 := f_A '' D_cin
  have hClosed_Fcin : IsClosed F_cin :=
    (hComp_Dcin.image_of_continuousOn (hPA_f.2.2.1.mono (fun _ hu => hu.1))).isClosed

  let Shell_init : Set R3 :=
    {x : R3 | x ∈ sqTubeShellDom c_cap p (r₀ - ε_init) (r₀ + ε_init) ∧ c_a ≤ |x 0|}
  let K_coll : Set R3 := Shell_init ∩ (h_tilde ⁻¹' F_cin)
  have hComp_Kcoll : IsCompact K_coll := by
    have hClosed_Shell : IsClosed Shell_init :=
      ((isClosed_le (hCont_coord 0).abs continuous_const).inter
        ((isClosed_le continuous_const hCont_rp).inter
          (isClosed_le hCont_rp continuous_const))).inter
        (isClosed_le continuous_const (hCont_coord 0).abs)
    refine IsCompact.of_isClosed_subset hComp_Xbig
      (hClosed_Shell.inter (hClosed_Fcin.preimage hCont_ht)) ?_
    rintro x ⟨⟨⟨hx0, hlo, hhi⟩, _⟩, _⟩
    exact ⟨hx0, by linarith, by linarith⟩

  have hKcoll_ne_r0 : ∀ x ∈ K_coll, 0 < |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| := by
    rintro x ⟨⟨⟨hx0_hi, _, _⟩, hx0_lo⟩, ⟨u, ⟨hu_D1, hu0_cin⟩, hfu_eq⟩⟩
    by_contra hnot
    have habs0 : |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| = 0 :=
      le_antisymm (le_of_not_gt hnot) (abs_nonneg _)
    have hxr0 : max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ := sub_eq_zero.mp (abs_eq_zero.mp habs0)
    by_cases hx_c1 : |x 0| ≤ c₁
    · have hx_D1 : x ∈ sqTubeDom c₁ p r₀ := ⟨hx_c1, hxr0⟩
      have hfx_ht : f_A x = h_tilde x := hCol_f x hx_D1 (by linarith)
      have hux : u = x := hInj_f hu_D1 hx_D1 (hfu_eq.trans hfx_ht.symm)
      rw [hux] at hu0_cin
      linarith
    · obtain ⟨w, hw_lt, hhw⟩ := hMid_f u hu_D1 (by linarith)
      change |w 0| < c_mid at hw_lt
      have hwx : w = x := hInj_ht (hhw.trans hfu_eq)
      rw [hwx] at hw_lt
      linarith

  obtain ⟨ε₀, hε₀_pos, hε₀_le_init, hε₀_avoid⟩ :
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε_init ∧
        ∀ x ∈ K_coll, ε₀ < |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| := by
    by_cases hNe_coll : K_coll.Nonempty
    · have hCont_dist : ContinuousOn (fun x : R3 => |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀|) K_coll :=
        ((hCont_rp.sub continuous_const).abs).continuousOn
      obtain ⟨x_min, hx_min_mem, hx_min⟩ := hComp_Kcoll.exists_isMinOn hNe_coll hCont_dist
      let d_min : ℝ := |max (|x_min 1 - p.1|) (|x_min 2 - p.2|) - r₀|
      have hd_pos : 0 < d_min := hKcoll_ne_r0 x_min hx_min_mem
      refine ⟨min ε_init (d_min / 2), lt_min hε_init_pos (by linarith), min_le_left _ _, ?_⟩
      intro x hx
      have hd_le : d_min ≤ |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| := hx_min hx
      have hmin_le : min ε_init (d_min / 2) ≤ d_min / 2 := min_le_right _ _
      linarith
    · exact ⟨ε_init, hε_init_pos, le_rfl, fun x hx => False.elim (hNe_coll ⟨x, hx⟩)⟩

  have hε₀_Ioo : ε₀ ∈ Set.Ioo (0 : ℝ) (min (r₀ / 4) (1 / 8)) :=
    ⟨hε₀_pos, lt_of_le_of_lt hε₀_le_init hε_init_lt⟩
  have hShell_in_cube : h_tilde '' (sqTubeShellDom c_out p (r₀ - ε₀) (r₀ + ε₀)) ⊆ openCube3 R_box := by
    refine Set.Subset.trans (Set.image_mono ?_) hXbig_in_cube
    rintro x ⟨hx0, hlo, hhi⟩
    exact ⟨by linarith, by linarith, by linarith⟩

  have hCollar_Ssig_imp : ∀ x : R3,
      c_a ≤ |x 0| → |x 0| ≤ c_cap →
      r₀ - ε₀ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) →
      max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + ε₀ →
      h_tilde x ∈ S_sig →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ ∨
        (|x 0| = c_cap ∧ max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀) := by
    intro x hx_lo hx_hi hr_lo hr_hi hmem
    have hnot_Fcin : h_tilde x ∉ F_cin := by
      intro hF
      have hx_coll : x ∈ K_coll :=
        ⟨⟨⟨hx_hi, by linarith, by linarith⟩, hx_lo⟩, hF⟩
      have hlt := hε₀_avoid x hx_coll
      have hle : |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ ε₀ :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    rw [hSsig_union] at hmem
    rcases hmem with hmemK | hmemT
    · rw [← hImg_f] at hmemK
      rcases hmemK with ⟨u, hu_D1, hfu⟩
      have hu_gt : c_in < |u 0| := by
        by_contra hle
        exact hnot_Fcin ⟨u, ⟨hu_D1, le_of_not_gt hle⟩, hfu⟩
      have hfu_ht : f_A u = h_tilde u := hCol_f u hu_D1 (le_of_lt hu_gt)
      have hux : u = x := hInj_ht (hfu_ht.symm.trans hfu)
      exact Or.inl (hux ▸ hu_D1.2)
    · rw [hImg_Ktail] at hmemT
      rcases hmemT with ⟨w, hw_tail, hhw⟩
      have hwx : w = x := hInj_ht hhw
      rw [hwx] at hw_tail
      rcases hw_tail with ⟨_, _, hr⟩ | hcap
      · exact Or.inl hr
      · exact Or.inr hcap

  have hCollar_Ssig_iff : ∀ x : R3,
      c_a ≤ |x 0| → |x 0| ≤ c_out →
      r₀ - ε₀ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) →
      max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + ε₀ →
      (h_tilde x ∈ S_sig ↔ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀) := by
    intro x hx_lo hx_hi hr_lo hr_hi
    constructor
    · intro hmem
      rcases hCollar_Ssig_imp x hx_lo (by linarith) hr_lo hr_hi hmem with hr | ⟨hcap, _⟩
      · exact hr
      · linarith
    · intro hr
      rw [hSsig_union]
      by_cases hx_c1 : |x 0| ≤ c₁
      · left
        rw [← hImg_f]
        exact ⟨x, ⟨hx_c1, hr⟩, hCol_f x ⟨hx_c1, hr⟩ (by linarith)⟩
      · right
        rw [hImg_Ktail]
        exact ⟨x, Or.inl ⟨by linarith, by linarith, hr⟩, rfl⟩

  have hCollar_outer_avoid : ∀ x : R3,
      c_a ≤ |x 0| → |x 0| ≤ c_cap →
      r₀ < max (|x 1 - p.1|) (|x 2 - p.2|) →
      max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + ε₀ →
      h_tilde x ∉ S_sig := by
    intro x hx_lo hx_hi hr_gt hr_hi hmem
    rcases hCollar_Ssig_imp x hx_lo hx_hi (by linarith) hr_hi hmem with hr | ⟨_, hr_le⟩
    · linarith
    · linarith

  
  let x_ref : R3 := BraidClosure.mkR3 (c_cap + 1) p.1 p.2
  have hx_ref_not_Ssig : h_tilde x_ref ∉ S_sig := by
    intro hmem
    have hle := hSsig_pre_u0 x_ref hmem
    have hx0 : x_ref 0 = c_cap + 1 := rfl
    rw [hx0, abs_of_pos (by linarith)] at hle
    linarith
  let ω_out : Bool := ω₂ (h_tilde x_ref)
  let U₀ : Set R3 := {y : R3 | y ∉ S_sig ∧ ω₂ y = ω_out}
  let U₁ : Set R3 := {y : R3 | y ∉ S_sig ∧ ω₂ y = !ω_out}
  have hOpen_U0 : IsOpen U₀ := by
    rcases Bool.eq_false_or_eq_true ω_out with hω | hω
    · simpa [U₀, S_sig, K_sig, hω] using hOpen_t
    · simpa [U₀, S_sig, K_sig, hω] using hOpen_f
  have hOpen_U1 : IsOpen U₁ := by
    rcases Bool.eq_false_or_eq_true ω_out with hω | hω
    · simpa [U₁, S_sig, K_sig, hω] using hOpen_f
    · simpa [U₁, S_sig, K_sig, hω] using hOpen_t
  have hDisj_U01 : Disjoint U₀ U₁ := by
    rw [Set.disjoint_left]
    rintro y ⟨_, h0⟩ ⟨_, h1⟩
    rw [h0] at h1
    cases ω_out <;> simp at h1
  have hCompl_sub_U01 : ∀ y : R3, y ∉ S_sig → y ∈ U₀ ∪ U₁ := by
    intro y hy
    rcases Bool.eq_false_or_eq_true (ω₂ y) with h | h <;>
      cases hω : ω_out <;> simp [U₀, U₁, hy, h, hω]

  let A_top : Set R3 := {u : R3 | c_cap < u 0}
  let A_bot : Set R3 := {u : R3 | u 0 < -c_cap}
  let A_bridge : Set R3 := {u : R3 | u 1 = p.1 + R_max + 1 ∧ u 2 = p.2}
  have hPre_top : IsPreconnected A_top := by
    refine Convex.isPreconnected (fun x hx y hy α β hα hβ hαβ => ?_)
    change c_cap < α * x 0 + β * y 0
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      rw [hβ1]; change c_cap < y 0 at hy; linarith
    · change c_cap < x 0 at hx; change c_cap < y 0 at hy
      calc c_cap = (α + β) * c_cap := by rw [hαβ, one_mul]
        _ = α * c_cap + β * c_cap := by ring
        _ < α * x 0 + β * y 0 := add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left hx hα_pos) (mul_le_mul_of_nonneg_left (le_of_lt hy) hβ)
  have hPre_bot : IsPreconnected A_bot := by
    refine Convex.isPreconnected (fun x hx y hy α β hα hβ hαβ => ?_)
    change α * x 0 + β * y 0 < -c_cap
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      rw [hβ1]; change y 0 < -c_cap at hy; linarith
    · change x 0 < -c_cap at hx; change y 0 < -c_cap at hy
      calc α * x 0 + β * y 0 < α * (-c_cap) + β * (-c_cap) := add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left hx hα_pos) (mul_le_mul_of_nonneg_left (le_of_lt hy) hβ)
        _ = (α + β) * (-c_cap) := by ring
        _ = -c_cap := by rw [hαβ, one_mul]
  have hPre_bridge : IsPreconnected A_bridge := by
    refine Convex.isPreconnected (fun x hx y hy α β _ _ hαβ => ?_)
    rcases hx with ⟨hx1, hx2⟩
    rcases hy with ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · change α * x 1 + β * y 1 = p.1 + R_max + 1
      rw [hx1, hy1]
      calc α * (p.1 + R_max + 1) + β * (p.1 + R_max + 1)
          = (α + β) * (p.1 + R_max + 1) := by ring
        _ = p.1 + R_max + 1 := by rw [hαβ, one_mul]
    · change α * x 2 + β * y 2 = p.2
      rw [hx2, hy2]
      calc α * p.2 + β * p.2 = (α + β) * p.2 := by ring
        _ = p.2 := by rw [hαβ, one_mul]

  let W_far : Set R3 := (A_top ∪ A_bridge) ∪ A_bot
  have hPre_Wfar : IsPreconnected W_far := by
    have hTB : IsPreconnected (A_top ∪ A_bridge) :=
      IsPreconnected.union (BraidClosure.mkR3 (c_cap + 1) (p.1 + R_max + 1) p.2)
        (by change c_cap < c_cap + 1; linarith) ⟨rfl, rfl⟩ hPre_top hPre_bridge
    exact IsPreconnected.union (BraidClosure.mkR3 (-(c_cap + 1)) (p.1 + R_max + 1) p.2)
      (Or.inr ⟨rfl, rfl⟩) (by change -(c_cap + 1) < -c_cap; linarith) hTB hPre_bot

  have hWfar_in_U0 : h_tilde '' W_far ⊆ U₀ := by
    refine (hPre_Wfar.image h_tilde hCont_ht.continuousOn).subset_left_of_subset_union
      hOpen_U0 hOpen_U1 hDisj_U01 ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      refine hCompl_sub_U01 (h_tilde u) (fun hmem => ?_)
      rcases hu with (hu_top | ⟨hu1, _⟩) | hu_bot
      · have hle := hSsig_pre_u0 u hmem
        change c_cap < u 0 at hu_top
        linarith [le_abs_self (u 0)]
      · have hle := hSsig_pre_rp u hmem
        have hRmax_pos : 0 < R_max := lt_of_lt_of_le (by linarith) (le_max_left (r₀ + 1) _)
        have h1 : R_max + 1 ≤ |u 1 - p.1| := by
          rw [hu1]
          have hsub : p.1 + R_max + 1 - p.1 = R_max + 1 := by ring
          rw [hsub, abs_of_pos (by linarith)]
        have h2 : |u 1 - p.1| ≤ R_max := le_trans (le_max_left _ _) hle
        linarith
      · have hle := hSsig_pre_u0 u hmem
        change u 0 < -c_cap at hu_bot
        linarith [neg_le_abs (u 0)]
    · refine ⟨h_tilde x_ref, ⟨x_ref, Or.inl (Or.inl ?_), rfl⟩, ⟨hx_ref_not_Ssig, rfl⟩⟩
      change c_cap < c_cap + 1; linarith

  have hOuter_in_U0 : ∀ x : R3,
      c_a ≤ |x 0| → |x 0| ≤ c_out →
      r₀ < max (|x 1 - p.1|) (|x 2 - p.2|) →
      max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + ε₀ →
      h_tilde x ∈ U₀ := by
    intro x hx_lo hx_hi hr_gt hr_hi
    let σ_x : ℝ := if 0 ≤ x 0 then 1 else -1
    let v_dir : R3 := BraidClosure.mkR3 σ_x 0 0
    let γ : ℝ → R3 := fun s => x + s • v_dir
    have hCont_γ : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hγ_coord0 : ∀ s : ℝ, (γ s) 0 = x 0 + s * σ_x := fun _ => rfl
    have hγ_coord1 : ∀ s : ℝ, (γ s) 1 = x 1 := by intro s; change x 1 + s * 0 = x 1; ring
    have hγ_coord2 : ∀ s : ℝ, (γ s) 2 = x 2 := by intro s; change x 2 + s * 0 = x 2; ring
    have hγ_abs0 : ∀ s : ℝ, 0 ≤ s → |(γ s) 0| = |x 0| + s := by
      intro s hs
      rw [hγ_coord0 s]
      by_cases hx0_nn : 0 ≤ x 0
      · have hσ : σ_x = 1 := if_pos hx0_nn
        rw [hσ, mul_one, abs_of_nonneg (by linarith), abs_of_nonneg hx0_nn]
      · have hx0_neg : x 0 < 0 := lt_of_not_ge hx0_nn
        have hσ : σ_x = -1 := if_neg hx0_nn
        rw [hσ, abs_of_neg (by linarith), abs_of_neg hx0_neg]
        ring
    have hSeg_in_U0 : (h_tilde ∘ γ) '' Set.Icc (0 : ℝ) 2 ⊆ U₀ := by
      refine (isPreconnected_Icc.image (h_tilde ∘ γ)
        (hCont_ht.comp hCont_γ).continuousOn).subset_left_of_subset_union
        hOpen_U0 hOpen_U1 hDisj_U01 ?_ ?_
      · rintro _ ⟨s, ⟨hs0, _⟩, rfl⟩
        refine hCompl_sub_U01 (h_tilde (γ s)) (fun hmem => ?_)
        have habs_s : |(γ s) 0| = |x 0| + s := hγ_abs0 s hs0
        have hrp_s : max (|(γ s) 1 - p.1|) (|(γ s) 2 - p.2|) =
            max (|x 1 - p.1|) (|x 2 - p.2|) := by
          rw [hγ_coord1 s, hγ_coord2 s]
        by_cases hs_cap : |(γ s) 0| ≤ c_cap
        · exact hCollar_outer_avoid (γ s) (by linarith) hs_cap
            (by rw [hrp_s]; exact hr_gt) (by rw [hrp_s]; exact hr_hi) hmem
        · have hle := hSsig_pre_u0 (γ s) hmem
          linarith
      · refine ⟨h_tilde (γ 2), ⟨2, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
        apply hWfar_in_U0
        refine ⟨γ 2, ?_, rfl⟩
        by_cases hx0_nn : 0 ≤ x 0
        · left; left
          have hσ : σ_x = 1 := if_pos hx0_nn
          change c_cap < x 0 + 2 * σ_x
          rw [hσ]; linarith
        · right
          have hσ : σ_x = -1 := if_neg hx0_nn
          change x 0 + 2 * σ_x < -c_cap
          rw [hσ]; linarith
    have hγ0 : γ 0 = x := by ext i; simp [γ]
    have hmem0 : (h_tilde ∘ γ) 0 ∈ (h_tilde ∘ γ) '' Set.Icc (0 : ℝ) 2 :=
      ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
    simpa [Function.comp, hγ0] using hSeg_in_U0 hmem0

  
  have hPerturbOpen : ∀ (t : AnnTri3), ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      ∀ y₀ ∈ annTriSet t, ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
        (1 - θ) • y₀ + θ • triCentroid t ∈ surfTriOpen t := by
    have hCrossNe : ∀ u v w : R3, ¬ Collinear ℝ ({u, v, w} : Set R3) →
        0 < ‖crossR3 (v - u) (w - u)‖ ^ 2 := by
      intro u v w hnc
      by_contra hle
      have hnorm0 : ‖crossR3 (v - u) (w - u)‖ = 0 :=
        by nlinarith [le_of_not_gt hle, norm_nonneg (crossR3 (v - u) (w - u))]
      have hc0 : crossR3 (v - u) (w - u) = 0 := norm_eq_zero.mp hnorm0
      have hc0_0 : (v 1 - u 1) * (w 2 - u 2) - (v 2 - u 2) * (w 1 - u 1) = 0 := by
        simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 0) hc0
      have hc0_1 : (v 2 - u 2) * (w 0 - u 0) - (v 0 - u 0) * (w 2 - u 2) = 0 := by
        simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 1) hc0
      have hc0_2 : (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0) = 0 := by
        simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 2) hc0
      apply hnc
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      by_cases hvu : v = u
      · refine ⟨u, w - u, fun q hq => ?_⟩
        rcases hq with hq | hq | hq <;> rw [hq]
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp [hvu]⟩
        · exact ⟨1, by simp⟩
      · refine ⟨u, v - u, ?_⟩
        have hex_i : ∃ i : Fin 3, v i - u i ≠ 0 := by
          by_contra hall
          apply hvu; ext i; linarith [show v i - u i = 0 from not_not.mp (not_exists.mp hall i)]
        rcases hex_i with ⟨i₀, hi₀⟩
        let lam : ℝ := (w i₀ - u i₀) / (v i₀ - u i₀)
        have hw_eq : w = lam • (v - u) + u := by
          ext j
          change w j = lam * (v j - u j) + u j
          have hmul : (v i₀ - u i₀) * ((w j - u j) - lam * (v j - u j)) = 0 := by
            dsimp [lam]
            have hdiv : (v i₀ - u i₀) * ((w i₀ - u i₀) / (v i₀ - u i₀) * (v j - u j)) =
                (w i₀ - u i₀) * (v j - u j) := by field_simp [hi₀]
            rw [mul_sub, hdiv]
            fin_cases i₀ <;> fin_cases j <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
          rcases mul_eq_zero.mp hmul with h0 | h0
          · exact absurd h0 hi₀
          · linarith
        intro q hq
        rcases hq with hq | hq | hq <;> rw [hq]
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨lam, hw_eq⟩
    intro ⟨a, b, c⟩ hNC y₀ hy₀ θ hθ0 hθ1
    have hNotSeg : ∀ a' b' c' : R3, ¬ Collinear ℝ ({a', b', c'} : Set R3) →
        ∀ q₀ ∈ convexHull ℝ ({a', b', c'} : Set R3),
          (1 - θ) • q₀ + θ • ((1 / 3 : ℝ) • (a' + b' + c')) ∉ segment ℝ a' b' := by
      intro a' b' c' hnc q₀ hq₀ hseg
      set d₁ : R3 := b' - a'
      set d₂ : R3 := c' - a'
      set n : R3 := crossR3 d₁ d₂
      set w : R3 := crossR3 n d₁
      have hn_pos : 0 < ‖n‖ ^ 2 := hCrossNe a' b' c' hnc
      have hn_sq : ‖n‖ ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
      have hInner_b : inner ℝ w d₁ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        change d₁ 0 * (n 1 * d₁ 2 - n 2 * d₁ 1) + d₁ 1 * (n 2 * d₁ 0 - n 0 * d₁ 2) +
          d₁ 2 * (n 0 * d₁ 1 - n 1 * d₁ 0) = 0
        ring
      have hInner_c : inner ℝ w d₂ = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        have hn0 : n 0 = d₁ 1 * d₂ 2 - d₁ 2 * d₂ 1 := rfl
        have hn1 : n 1 = d₁ 2 * d₂ 0 - d₁ 0 * d₂ 2 := rfl
        have hn2 : n 2 = d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0 := rfl
        change d₂ 0 * (n 1 * d₁ 2 - n 2 * d₁ 1) + d₂ 1 * (n 2 * d₁ 0 - n 0 * d₁ 2) +
          d₂ 2 * (n 0 * d₁ 1 - n 1 * d₁ 0) = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2
        rw [hn0, hn1, hn2]; ring
      have hConvHalf : Convex ℝ {x : R3 | 0 ≤ inner ℝ w (x - a')} := by
        intro x₁ hx₁ x₂ hx₂ α β hα hβ hαβ
        change 0 ≤ inner ℝ w ((α • x₁ + β • x₂) - a')
        have hsub : (α • x₁ + β • x₂) - a' = α • (x₁ - a') + β • (x₂ - a') := by
          ext i
          change (α * x₁ i + β * x₂ i) - a' i = α * (x₁ i - a' i) + β * (x₂ i - a' i)
          calc (α * x₁ i + β * x₂ i) - a' i
              = (α * x₁ i + β * x₂ i) - (α + β) * a' i := by rw [hαβ, one_mul]
            _ = α * (x₁ i - a' i) + β * (x₂ i - a' i) := by ring
        rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
        exact add_nonneg (mul_nonneg hα hx₁) (mul_nonneg hβ hx₂)
      have hq₀_ge : 0 ≤ inner ℝ w (q₀ - a') := by
        refine convexHull_min ?_ hConvHalf hq₀
        intro q hq
        rcases hq with hq | hq | hq <;> rw [hq]
        · change 0 ≤ inner ℝ w (a' - a'); simp
        · change 0 ≤ inner ℝ w d₁; rw [hInner_b]
        · change 0 ≤ inner ℝ w d₂; linarith [hn_pos, hn_sq, hInner_c]
      let z := (1 - θ) • q₀ + θ • ((1 / 3 : ℝ) • (a' + b' + c'))
      have hz_pos : 0 < inner ℝ w (z - a') := by
        have hcent_sub : (1 / 3 : ℝ) • (a' + b' + c') - a' =
            (1 / 3 : ℝ) • d₁ + (1 / 3 : ℝ) • d₂ := by
          ext i; change (1 / 3 : ℝ) * (a' i + b' i + c' i) - a' i =
            (1 / 3 : ℝ) * (b' i - a' i) + (1 / 3 : ℝ) * (c' i - a' i); ring
        have hz_sub : z - a' = (1 - θ) • (q₀ - a') + θ • ((1 / 3 : ℝ) • (a' + b' + c') - a') := by
          dsimp [z]; ext i; simp; ring
        rw [hz_sub, hcent_sub, inner_add_right, inner_smul_right, inner_smul_right,
            inner_add_right, inner_smul_right, inner_smul_right, hInner_b, hInner_c]
        have h1θ : 0 ≤ 1 - θ := by linarith
        nlinarith [hn_pos, hn_sq]
      rw [segment_eq_image] at hseg
      rcases hseg with ⟨s, _, hs_eq⟩
      have hs_zero : inner ℝ w (((1 - s) • a' + s • b') - a') = 0 := by
        have hsub : ((1 - s) • a' + s • b') - a' = s • d₁ := by
          ext i; change ((1 - s) * a' i + s * b' i) - a' i = s * (b' i - a' i); ring
        rw [hsub, inner_smul_right, hInner_b, mul_zero]
      change (1 - s) • a' + s • b' = z at hs_eq
      rw [← hs_eq] at hz_pos
      linarith
    have hcent_mem : triCentroid (a, b, c) ∈ convexHull ℝ ({a, b, c} : Set R3) := by
      have h1 : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ convexHull ℝ ({a, b, c} : Set R3) :=
        convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
      have h2 : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) + (1 / 3 : ℝ) • c ∈
          convexHull ℝ ({a, b, c} : Set R3) :=
        convex_convexHull ℝ _ h1 (subset_convexHull ℝ _ (by simp))
          (by norm_num) (by norm_num) (by norm_num)
      convert h2 using 1
      unfold triCentroid; ext i; simp; ring
    refine ⟨convex_convexHull ℝ _ hy₀ hcent_mem (by linarith) (le_of_lt hθ0) (by ring), ?_⟩
    rintro ((hab | hbc) | hca)
    · exact hNotSeg a b c hNC y₀ hy₀ hab
    · have hNC_bca : ¬ Collinear ℝ ({b, c, a} : Set R3) := by
        have hEq : ({b, c, a} : Set R3) = {a, b, c} := by ext q; simp; tauto
        rwa [hEq]
      have hy_bca : y₀ ∈ convexHull ℝ ({b, c, a} : Set R3) := by
        have hEq : ({b, c, a} : Set R3) = {a, b, c} := by ext q; simp; tauto
        rwa [hEq]
      have hcent_bca : triCentroid (a, b, c) = (1 / 3 : ℝ) • (b + c + a) := by
        unfold triCentroid; ext i; simp; ring
      rw [hcent_bca] at hbc
      exact hNotSeg b c a hNC_bca y₀ hy_bca hbc
    · have hNC_cab : ¬ Collinear ℝ ({c, a, b} : Set R3) := by
        have hEq : ({c, a, b} : Set R3) = {a, b, c} := by ext q; simp; tauto
        rwa [hEq]
      have hy_cab : y₀ ∈ convexHull ℝ ({c, a, b} : Set R3) := by
        have hEq : ({c, a, b} : Set R3) = {a, b, c} := by ext q; simp; tauto
        rwa [hEq]
      have hcent_cab : triCentroid (a, b, c) = (1 / 3 : ℝ) • (c + a + b) := by
        unfold triCentroid; ext i; simp; ring
      rw [hcent_cab] at hca
      exact hNotSeg c a b hNC_cab y₀ hy_cab hca

  
  have hInnerBand_in_U1 : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      h_tilde '' {x : R3 | c_a ≤ σ * x 0 ∧ σ * x 0 ≤ c_out ∧
        r₀ - ε₀ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) < r₀} ⊆ U₁ := by
    intro σ hσ
    let E_in : Set R3 := {x : R3 | c_a ≤ σ * x 0 ∧ σ * x 0 ≤ c_out ∧
      r₀ - ε₀ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
      max (|x 1 - p.1|) (|x 2 - p.2|) < r₀}
    have hr₁_pos : 0 < r₀ - ε₀ := by linarith [hε₀_le_init, hε_init_r]
    have hr₁₂ : r₀ - ε₀ < r₀ := by linarith
    have hPre_Ein : IsPreconnected E_in := by
      let B_E : Set R3 := {x | c_a ≤ σ * x 0 ∧ σ * x 0 ≤ c_out ∧
        p.1 + (r₀ - ε₀) ≤ x 1 ∧ x 1 < p.1 + r₀ ∧ p.2 - r₀ < x 2 ∧ x 2 < p.2 + r₀}
      let B_N : Set R3 := {x | c_a ≤ σ * x 0 ∧ σ * x 0 ≤ c_out ∧
        p.1 - r₀ < x 1 ∧ x 1 < p.1 + r₀ ∧ p.2 + (r₀ - ε₀) ≤ x 2 ∧ x 2 < p.2 + r₀}
      let B_W : Set R3 := {x | c_a ≤ σ * x 0 ∧ σ * x 0 ≤ c_out ∧
        p.1 - r₀ < x 1 ∧ x 1 ≤ p.1 - (r₀ - ε₀) ∧ p.2 - r₀ < x 2 ∧ x 2 < p.2 + r₀}
      let B_S : Set R3 := {x | c_a ≤ σ * x 0 ∧ σ * x 0 ≤ c_out ∧
        p.1 - r₀ < x 1 ∧ x 1 < p.1 + r₀ ∧ p.2 - r₀ < x 2 ∧ x 2 ≤ p.2 - (r₀ - ε₀)}
      have hConvLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a ≤ c → a ≤ d →
          a ≤ α * c + β * d := by
        intro α β a c d hα hβ hαβ hc hd
        calc a = (α + β) * a := by rw [hαβ, one_mul]
          _ = α * a + β * a := by ring
          _ ≤ α * c + β * d := add_le_add (mul_le_mul_of_nonneg_left hc hα)
              (mul_le_mul_of_nonneg_left hd hβ)
      have hConvHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c ≤ b → d ≤ b →
          α * c + β * d ≤ b := by
        intro α β b c d hα hβ hαβ hc hd
        calc α * c + β * d ≤ α * b + β * b :=
              add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
          _ = (α + β) * b := by ring
          _ = b := by rw [hαβ, one_mul]
      have hConvLtLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a < c → a < d →
          a < α * c + β * d := by
        intro α β a c d hα hβ hαβ hc hd
        rcases eq_or_lt_of_le hα with rfl | hα_pos
        · have hβ1 : β = 1 := by linarith
          rw [hβ1]; linarith
        · calc a = (α + β) * a := by rw [hαβ, one_mul]
            _ = α * a + β * a := by ring
            _ < α * c + β * d := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hc hα_pos)
                (mul_le_mul_of_nonneg_left (le_of_lt hd) hβ)
      have hConvLtHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c < b → d < b →
          α * c + β * d < b := by
        intro α β b c d hα hβ hαβ hc hd
        rcases eq_or_lt_of_le hα with rfl | hα_pos
        · have hβ1 : β = 1 := by linarith
          rw [hβ1]; linarith
        · calc α * c + β * d < α * b + β * b := add_lt_add_of_lt_of_le
                (mul_lt_mul_of_pos_left hc hα_pos) (mul_le_mul_of_nonneg_left (le_of_lt hd) hβ)
            _ = (α + β) * b := by ring
            _ = b := by rw [hαβ, one_mul]
      have hPE : IsPreconnected B_E := by
        refine Convex.isPreconnected (fun x hx y hy α β hα hβ hαβ => ?_)
        rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
        rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
        have h0 : σ * (α • x + β • y) 0 = α * (σ * x 0) + β * (σ * y 0) := by
          change σ * (α * x 0 + β * y 0) = _; ring
        exact ⟨by rw [h0]; exact hConvLo hα hβ hαβ hx0a hy0a,
          by rw [h0]; exact hConvHi hα hβ hαβ hx0b hy0b,
          hConvLo hα hβ hαβ hx1a hy1a, hConvLtHi hα hβ hαβ hx1b hy1b,
          hConvLtLo hα hβ hαβ hx2a hy2a, hConvLtHi hα hβ hαβ hx2b hy2b⟩
      have hPN : IsPreconnected B_N := by
        refine Convex.isPreconnected (fun x hx y hy α β hα hβ hαβ => ?_)
        rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
        rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
        have h0 : σ * (α • x + β • y) 0 = α * (σ * x 0) + β * (σ * y 0) := by
          change σ * (α * x 0 + β * y 0) = _; ring
        exact ⟨by rw [h0]; exact hConvLo hα hβ hαβ hx0a hy0a,
          by rw [h0]; exact hConvHi hα hβ hαβ hx0b hy0b,
          hConvLtLo hα hβ hαβ hx1a hy1a, hConvLtHi hα hβ hαβ hx1b hy1b,
          hConvLo hα hβ hαβ hx2a hy2a, hConvLtHi hα hβ hαβ hx2b hy2b⟩
      have hPW : IsPreconnected B_W := by
        refine Convex.isPreconnected (fun x hx y hy α β hα hβ hαβ => ?_)
        rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
        rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
        have h0 : σ * (α • x + β • y) 0 = α * (σ * x 0) + β * (σ * y 0) := by
          change σ * (α * x 0 + β * y 0) = _; ring
        exact ⟨by rw [h0]; exact hConvLo hα hβ hαβ hx0a hy0a,
          by rw [h0]; exact hConvHi hα hβ hαβ hx0b hy0b,
          hConvLtLo hα hβ hαβ hx1a hy1a, hConvHi hα hβ hαβ hx1b hy1b,
          hConvLtLo hα hβ hαβ hx2a hy2a, hConvLtHi hα hβ hαβ hx2b hy2b⟩
      have hPS : IsPreconnected B_S := by
        refine Convex.isPreconnected (fun x hx y hy α β hα hβ hαβ => ?_)
        rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
        rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
        have h0 : σ * (α • x + β • y) 0 = α * (σ * x 0) + β * (σ * y 0) := by
          change σ * (α * x 0 + β * y 0) = _; ring
        exact ⟨by rw [h0]; exact hConvLo hα hβ hαβ hx0a hy0a,
          by rw [h0]; exact hConvHi hα hβ hαβ hx0b hy0b,
          hConvLtLo hα hβ hαβ hx1a hy1a, hConvLtHi hα hβ hαβ hx1b hy1b,
          hConvLtLo hα hβ hαβ hx2a hy2a, hConvHi hα hβ hαβ hx2b hy2b⟩
      have hσ2 : σ * (σ * c_a) = c_a := by rcases hσ with rfl | rfl <;> ring
      let mr : ℝ := r₀ - ε₀ / 2
      have hca_out : c_a ≤ c_out := by linarith
      have hEN : IsPreconnected (B_E ∪ B_N) := by
        refine hPE.union (BraidClosure.mkR3 (σ * c_a) (p.1 + mr) (p.2 + mr)) ?_ ?_ hPN
        · dsimp [B_E, BraidClosure.mkR3, mr]; rw [hσ2]
          exact ⟨le_rfl, hca_out, by linarith, by linarith, by linarith, by linarith⟩
        · dsimp [B_N, BraidClosure.mkR3, mr]; rw [hσ2]
          exact ⟨le_rfl, hca_out, by linarith, by linarith, by linarith, by linarith⟩
      have hENW : IsPreconnected ((B_E ∪ B_N) ∪ B_W) := by
        refine hEN.union (BraidClosure.mkR3 (σ * c_a) (p.1 - mr) (p.2 + mr)) ?_ ?_ hPW
        · right; dsimp [B_N, BraidClosure.mkR3, mr]; rw [hσ2]
          exact ⟨le_rfl, hca_out, by linarith, by linarith, by linarith, by linarith⟩
        · dsimp [B_W, BraidClosure.mkR3, mr]; rw [hσ2]
          exact ⟨le_rfl, hca_out, by linarith, by linarith, by linarith, by linarith⟩
      have hENWS : IsPreconnected (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
        refine hENW.union (BraidClosure.mkR3 (σ * c_a) (p.1 - mr) (p.2 - mr)) ?_ ?_ hPS
        · right; dsimp [B_W, BraidClosure.mkR3, mr]; rw [hσ2]
          exact ⟨le_rfl, hca_out, by linarith, by linarith, by linarith, by linarith⟩
        · dsimp [B_S, BraidClosure.mkR3, mr]; rw [hσ2]
          exact ⟨le_rfl, hca_out, by linarith, by linarith, by linarith, by linarith⟩
      have hEq : E_in = (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
        ext x
        simp only [E_in, B_E, B_N, B_W, B_S, Set.mem_setOf_eq, Set.mem_union]
        constructor
        · rintro ⟨h0a, h0b, hlo, hhi⟩
          have h1lt : |x 1 - p.1| < r₀ := lt_of_le_of_lt (le_max_left _ _) hhi
          have h2lt : |x 2 - p.2| < r₀ := lt_of_le_of_lt (le_max_right _ _) hhi
          rcases abs_lt.mp h1lt with ⟨hx1a, hx1b⟩
          rcases abs_lt.mp h2lt with ⟨hx2a, hx2b⟩
          rcases le_max_iff.mp hlo with h1ge | h2ge
          · rcases le_abs.mp h1ge with h1p | h1n
            · left; left; left; exact ⟨h0a, h0b, by linarith, by linarith, by linarith, by linarith⟩
            · left; right; exact ⟨h0a, h0b, by linarith, by linarith, by linarith, by linarith⟩
          · rcases le_abs.mp h2ge with h2p | h2n
            · left; left; right; exact ⟨h0a, h0b, by linarith, by linarith, by linarith, by linarith⟩
            · right; exact ⟨h0a, h0b, by linarith, by linarith, by linarith, by linarith⟩
        · rintro (((hE | hN) | hW) | hS)
          · rcases hE with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨h0a, h0b, le_trans (by linarith [le_abs_self (x 1 - p.1)]) (le_max_left _ _),
              max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
          · rcases hN with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨h0a, h0b, le_trans (by linarith [le_abs_self (x 2 - p.2)]) (le_max_right _ _),
              max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
          · rcases hW with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨h0a, h0b, le_trans (by linarith [neg_le_abs (x 1 - p.1)]) (le_max_left _ _),
              max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
          · rcases hS with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨h0a, h0b, le_trans (by linarith [neg_le_abs (x 2 - p.2)]) (le_max_right _ _),
              max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
      rw [hEq]; exact hENWS

    have hAbs_σ : ∀ a : ℝ, |σ * a| = |a| := by
      intro a; rcases hσ with rfl | rfl <;> simp

    refine (hPre_Ein.image h_tilde hCont_ht.continuousOn).subset_left_of_subset_union
      hOpen_U1 hOpen_U0 hDisj_U01.symm ?_ ?_
    · rintro _ ⟨x, ⟨hx0a, hx0b, hr_lo, hr_lt⟩, rfl⟩
      have hx_abs : |x 0| = σ * x 0 := by
        have hnn : 0 ≤ σ * x 0 := by linarith
        calc |x 0| = |σ * (σ * x 0)| := by rcases hσ with rfl | rfl <;> simp
          _ = |σ * x 0| := hAbs_σ (σ * x 0)
          _ = σ * x 0 := abs_of_nonneg hnn
      have hnot_Ssig : h_tilde x ∉ S_sig := by
        intro hmem
        have heq := (hCollar_Ssig_iff x (by linarith) (by linarith) hr_lo (by linarith)).mp hmem
        linarith
      rcases hCompl_sub_U01 (h_tilde x) hnot_Ssig with h0 | h1
      · exact Or.inr h0
      · exact Or.inl h1
    · let c_m : ℝ := (c₁ + c_out) / 2
      let u_star : R3 := BraidClosure.mkR3 (σ * c_m) (p.1 + r₀) p.2
      let δ_star : ℝ := min ((c_out - c₁) / 4) (min (ε₀ / 2) (r₀ / 2))
      have hδ_pos : 0 < δ_star :=
        lt_min (by linarith) (lt_min (by linarith) (by linarith))
      let O_star : Set R3 := {u : R3 | ∀ i : Fin 3, |u i - u_star i| < δ_star}
      have hOpen_Ostar : IsOpen O_star := by
        have hEq : O_star = ⋂ i : Fin 3, {u : R3 | |u i - u_star i| < δ_star} := by
          ext u; simp [O_star]
        rw [hEq]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt ((hCont_coord i).sub continuous_const).abs continuous_const
      have hOpen_Vstar : IsOpen (h_tilde '' O_star) := hOpenMap_ht O_star hOpen_Ostar
      have hu_star_O : u_star ∈ O_star := fun i => by simp [hδ_pos]
      have hu_star_tail : u_star ∈ caps_tailDomSet c₁ c_cap p r₀ := by
        left
        have h0 : |u_star 0| = c_m := by
          change |σ * c_m| = c_m
          rw [hAbs_σ, abs_of_pos (by dsimp [c_m]; linarith)]
        have h1 : |u_star 1 - p.1| = r₀ := by
          change |p.1 + r₀ - p.1| = r₀
          have : p.1 + r₀ - p.1 = r₀ := by ring
          rw [this, abs_of_pos hr₀_pos]
        have h2 : |u_star 2 - p.2| = 0 := by change |p.2 - p.2| = 0; simp
        refine ⟨by rw [h0]; dsimp [c_m]; linarith, by rw [h0]; dsimp [c_m]; linarith, ?_⟩
        rw [h1, h2, max_eq_left (le_of_lt hr₀_pos)]
      have hy0_tail : h_tilde u_star ∈ annSurfCarrier K_tail := by
        rw [hImg_Ktail]; exact ⟨u_star, hu_star_tail, rfl⟩
      rcases hy0_tail with ⟨t_star, ht_star_tail, hy0_tri⟩
      let y₀ : R3 := h_tilde u_star
      obtain ⟨r_v, hr_v_pos, hBall_y0⟩ :=
        Metric.isOpen_iff.mp hOpen_Vstar y₀ ⟨u_star, hu_star_O, rfl⟩
      let θ : ℝ := min (1 / 2) (r_v / (2 * (‖triCentroid t_star - y₀‖ + 1)))
      have hdenom_pos : 0 < 2 * (‖triCentroid t_star - y₀‖ + 1) := by
        linarith [norm_nonneg (triCentroid t_star - y₀)]
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hr_v_pos hdenom_pos)
      have hθ_le1 : θ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      let y_θ : R3 := (1 - θ) • y₀ + θ • triCentroid t_star
      have hy_θ_open : y_θ ∈ surfTriOpen t_star :=
        hPerturbOpen t_star (hConf_Ktail.2.2.1 t_star ht_star_tail) y₀ hy0_tri θ hθ_pos hθ_le1
      have hy_θ_Vstar : y_θ ∈ h_tilde '' O_star := by
        apply hBall_y0
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y_θ - y₀ = θ • (triCentroid t_star - y₀) := by
          dsimp [y_θ]; ext i; simp; ring
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
        have hθ_le_div : θ ≤ r_v / (2 * (‖triCentroid t_star - y₀‖ + 1)) := min_le_right _ _
        have hmul_le : θ * ‖triCentroid t_star - y₀‖ ≤
            (r_v / (2 * (‖triCentroid t_star - y₀‖ + 1))) * ‖triCentroid t_star - y₀‖ :=
          mul_le_mul_of_nonneg_right hθ_le_div (norm_nonneg _)
        have hlt_rv : (r_v / (2 * (‖triCentroid t_star - y₀‖ + 1))) *
            ‖triCentroid t_star - y₀‖ < r_v := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom_pos]
          nlinarith [norm_nonneg (triCentroid t_star - y₀)]
        linarith
      obtain ⟨r_b, hr_b_pos, hBall_yθ⟩ := Metric.isOpen_iff.mp hOpen_Vstar y_θ hy_θ_Vstar
      have ht_star_sig : t_star ∈ K ++ K_tail := List.mem_append_right K ht_star_tail
      obtain ⟨hq0_ex, hq1_ex⟩ := hJump t_star ht_star_sig y_θ hy_θ_open r_b hr_b_pos
      have ⟨q₁, hq₁_ball, hq₁_U1⟩ : ∃ q₁ ∈ Metric.ball y_θ r_b, q₁ ∈ U₁ := by
        cases hω : (!ω_out)
        · obtain ⟨q₀, hq₀_b, hq₀_not, hq₀_f⟩ := hq0_ex
          exact ⟨q₀, hq₀_b, hq₀_not, by simpa [hω] using hq₀_f⟩
        · obtain ⟨q₁, hq₁_b, hq₁_not, hq₁_t⟩ := hq1_ex
          exact ⟨q₁, hq₁_b, hq₁_not, by simpa [hω] using hq₁_t⟩
      rcases hBall_yθ hq₁_ball with ⟨u₁, hu₁_O, hhu₁⟩
      have hδ1 : δ_star ≤ (c_out - c₁) / 4 := min_le_left _ _
      have hδ2 : δ_star ≤ ε₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ3 : δ_star ≤ r₀ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hu₁_0_diff : |σ * u₁ 0 - c_m| < δ_star := by
        have h0 := hu₁_O 0
        change |u₁ 0 - σ * c_m| < δ_star at h0
        have heq : |σ * u₁ 0 - c_m| = |u₁ 0 - σ * c_m| := by
          rcases hσ with rfl | rfl
          · simp
          · calc |-1 * u₁ 0 - c_m| = |-(u₁ 0 - (-1) * c_m)| := by ring_nf
              _ = |u₁ 0 - (-1) * c_m| := abs_neg _
        rwa [heq]
      rcases abs_lt.mp hu₁_0_diff with ⟨hu₁_0a, hu₁_0b⟩
      have hσu₁_lo : c_a ≤ σ * u₁ 0 := by dsimp [c_m] at hu₁_0a; linarith
      have hσu₁_hi : σ * u₁ 0 ≤ c_out := by dsimp [c_m] at hu₁_0b; linarith
      have hu₁_abs0 : |u₁ 0| = σ * u₁ 0 := by
        calc |u₁ 0| = |σ * (σ * u₁ 0)| := by rcases hσ with rfl | rfl <;> simp
          _ = |σ * u₁ 0| := hAbs_σ _
          _ = σ * u₁ 0 := abs_of_nonneg (by linarith)
      have hu₁_1 : |u₁ 1 - (p.1 + r₀)| < δ_star := hu₁_O 1
      have hu₁_2 : |u₁ 2 - p.2| < δ_star := hu₁_O 2
      rcases abs_lt.mp hu₁_1 with ⟨hu₁_1a, hu₁_1b⟩
      have hu₁_1_pos : r₀ / 2 < u₁ 1 - p.1 := by linarith
      have hu₁_rp : max (|u₁ 1 - p.1|) (|u₁ 2 - p.2|) = u₁ 1 - p.1 := by
        have h1_abs : |u₁ 1 - p.1| = u₁ 1 - p.1 := abs_of_pos (by linarith)
        rw [h1_abs]
        exact max_eq_left (by linarith)
      have hrp_lo : r₀ - ε₀ ≤ max (|u₁ 1 - p.1|) (|u₁ 2 - p.2|) := by
        rw [hu₁_rp]; linarith
      have hrp_hi : max (|u₁ 1 - p.1|) (|u₁ 2 - p.2|) ≤ r₀ + ε₀ := by
        rw [hu₁_rp]; linarith
      have hrp_lt : max (|u₁ 1 - p.1|) (|u₁ 2 - p.2|) < r₀ := by
        rcases lt_trichotomy (max (|u₁ 1 - p.1|) (|u₁ 2 - p.2|)) r₀ with hlt | heq | hgt
        · exact hlt
        · exfalso
          have hmem : h_tilde u₁ ∈ S_sig :=
            (hCollar_Ssig_iff u₁ (by linarith) (by linarith) hrp_lo hrp_hi).mpr heq
          rw [hhu₁] at hmem
          exact hq₁_U1.1 hmem
        · exfalso
          have hU0 : h_tilde u₁ ∈ U₀ :=
            hOuter_in_U0 u₁ (by linarith) (by linarith) hgt hrp_hi
          rw [hhu₁] at hU0
          exact Set.disjoint_left.mp hDisj_U01 hU0 hq₁_U1
      exact ⟨q₁, ⟨u₁, ⟨hσu₁_lo, hσu₁_hi, hrp_lo, hrp_lt⟩, hhu₁⟩, hq₁_U1⟩

  have hInner_in_U1 : ∀ x : R3,
      c_a ≤ |x 0| → |x 0| ≤ c_out →
      r₀ - ε₀ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) →
      max (|x 1 - p.1|) (|x 2 - p.2|) < r₀ →
      h_tilde x ∈ U₁ := by
    intro x hx_lo hx_hi hr_lo hr_lt
    by_cases hx0_nn : 0 ≤ x 0
    · have habs : |x 0| = 1 * x 0 := by rw [one_mul, abs_of_nonneg hx0_nn]
      exact hInnerBand_in_U1 1 (Or.inl rfl)
        ⟨x, ⟨by linarith, by linarith, hr_lo, hr_lt⟩, rfl⟩
    · have habs : |x 0| = (-1) * x 0 := by
        rw [abs_of_neg (lt_of_not_ge hx0_nn)]; ring
      exact hInnerBand_in_U1 (-1) (Or.inr rfl)
        ⟨x, ⟨by linarith, by linarith, hr_lo, hr_lt⟩, rfl⟩

  
  obtain ⟨hComp_pos, hInt_pos, hBdry_pos, cells_pos, hPart_pos⟩ :=
    mod2_separated_cube_polycell_partition _hTK K_sig R_box ω₂ ω_out
      hR_box_pos hNonCol_sig hSsig_in_cube hOpen_f hOpen_t hJump
  obtain ⟨hComp_neg, hInt_neg, hBdry_neg, cells_neg, hPart_neg⟩ :=
    mod2_separated_cube_polycell_partition _hTK K_sig R_box ω₂ (!ω_out)
      hR_box_pos hNonCol_sig hSsig_in_cube hOpen_f hOpen_t hJump
  let M_pos : Set R3 := (S_sig ∪ U₀) ∩ closedCube3 R_box
  let M_neg : Set R3 := (S_sig ∪ U₁) ∩ closedCube3 R_box

  refine ⟨M_pos, M_neg, cells_pos, cells_neg, R_box, ε₀,
    hR_box_pos, hε₀_Ioo, hBdry_K, hComp_pos, hPart_pos, hComp_neg, hPart_neg,
    hK_in_cube, hShell_in_cube, ?_, ?_, ?_⟩
  · 
    intro x hx
    dsimp only
    let y : R3 := if |x 0| ≤ c₁ then f_A x else h_tilde x
    have hy_Ssig : y ∈ S_sig := by
      dsimp [y]
      split_ifs with hx_c1
      · rw [hSsig_union]; left; rw [← hImg_f]
        exact ⟨x, ⟨hx_c1, hx.2⟩, rfl⟩
      · rw [hSsig_union]; right; rw [hImg_Ktail]
        exact ⟨x, Or.inl ⟨by linarith, by linarith [hx.1], hx.2⟩, rfl⟩
    have hy_cube : y ∈ openCube3 R_box := hSsig_in_cube hy_Ssig
    exact ⟨(hBdry_pos y hy_cube).mpr hy_Ssig, (hBdry_neg y hy_cube).mpr hy_Ssig⟩
  · 
    rintro y ⟨hy_cube, ⟨u, hu_mid, rfl⟩⟩
    have hSsig_iff_K : h_tilde u ∈ S_sig ↔ h_tilde u ∈ annSurfCarrier K := by
      rw [hSsig_union]
      constructor
      · rintro (hK | hT)
        · exact hK
        · exfalso
          rw [hImg_Ktail] at hT
          rcases hT with ⟨w, hw_tail, hhw⟩
          have hwu : w = u := hInj_ht hhw
          rw [hwu] at hw_tail
          change |u 0| < c_mid at hu_mid
          rcases hw_tail with ⟨h0a, _, _⟩ | ⟨h0eq, _⟩ <;> linarith
      · exact Or.inl
    have hClosed_cube : h_tilde u ∈ closedCube3 R_box := fun i => le_of_lt (hy_cube i)
    refine ⟨?_, (hBdry_pos (h_tilde u) hy_cube).trans hSsig_iff_K,
      (hBdry_neg (h_tilde u) hy_cube).trans hSsig_iff_K⟩
    rw [← hSsig_iff_K]
    constructor
    · rintro ⟨⟨hS0 | hU0, _⟩, ⟨hS1 | hU1, _⟩⟩
      · exact hS0
      · exact hS0
      · exact hS1
      · exact False.elim (Set.disjoint_left.mp hDisj_U01 hU0 hU1)
    · intro hS
      exact ⟨⟨Or.inl hS, hClosed_cube⟩, ⟨Or.inl hS, hClosed_cube⟩⟩
  · 
    intro x hx hx_ca
    have hx_cube : h_tilde x ∈ openCube3 R_box := hShell_in_cube ⟨x, hx, rfl⟩
    have hx_closed : h_tilde x ∈ closedCube3 R_box := fun i => le_of_lt (hx_cube i)
    have hiff_r0 : h_tilde x ∈ S_sig ↔ max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ :=
      hCollar_Ssig_iff x hx_ca hx.1 hx.2.1 hx.2.2
    refine ⟨?_, ?_⟩
    · intro hr_ge
      refine ⟨?_, (hBdry_pos (h_tilde x) hx_cube).trans hiff_r0⟩
      rcases eq_or_lt_of_le hr_ge with heq | hgt
      · exact ⟨Or.inl (hiff_r0.mpr heq.symm), hx_closed⟩
      · exact ⟨Or.inr (hOuter_in_U0 x hx_ca hx.1 hgt hx.2.2), hx_closed⟩
    · intro hr_le
      refine ⟨?_, (hBdry_neg (h_tilde x) hx_cube).trans hiff_r0⟩
      rcases lt_or_eq_of_le hr_le with hlt | heq
      · exact ⟨Or.inr (hInner_in_U1 x hx_ca hx.1 hx.2.1 hlt), hx_closed⟩
      · exact ⟨Or.inl (hiff_r0.mpr heq), hx_closed⟩

