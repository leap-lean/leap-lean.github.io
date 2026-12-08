import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part10
import Submission.RasmussenObstruction.Part11

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem crossing_two_chords_peel_2d : ∀ (a b c : ℝ × ℝ) (e₁ e₂ : (ℝ × ℝ) × (ℝ × ℝ)),
      let T2D := triHull2D (a, b, c)
      let E₁ := segment ℝ e₁.1 e₁.2
      let E₂ := segment ℝ e₂.1 e₂.2
      det2D (b - a) (c - a) ≠ 0 →
      e₁.1 ∉ T2D → e₁.2 ∉ T2D →
      e₂.1 ∉ T2D → e₂.2 ∉ T2D →
      a ∉ E₁ → b ∉ E₁ → c ∉ E₁ →
      a ∉ E₂ → b ∉ E₂ → c ∉ E₂ →
      (∀ p q : ℝ × ℝ, (p, q) ∈ ([(a, c), (a, b), (b, c)] : List ((ℝ × ℝ) × (ℝ × ℝ))) →
        ((segment ℝ p q ∩ E₁).Nonempty → det2D (q - p) (e₁.2 - e₁.1) ≠ 0) ∧
        ((segment ℝ p q ∩ E₂).Nonempty → det2D (q - p) (e₂.2 - e₂.1) ≠ 0)) →
      det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 →
      (∃ x₁₂ ∈ triInt2D (a, b, c), x₁₂ ∈ E₁ ∧ x₁₂ ∈ E₂) →
      Valid2DSubTriStep a b c e₁ e₂ [a, c] [a, b, c] ∨
      ∃ pStar ∈ triInt2D (a, b, c),
        det2D (pStar - a) (c - a) ≠ 0 ∧
        pStar ∉ E₁ ∧ pStar ∉ E₂ ∧
        (∀ p q : ℝ × ℝ, (p, q) ∈ ([(a, pStar), (pStar, c)] : List ((ℝ × ℝ) × (ℝ × ℝ))) →
          ((segment ℝ p q ∩ E₁).Nonempty → det2D (q - p) (e₁.2 - e₁.1) ≠ 0) ∧
          ((segment ℝ p q ∩ E₂).Nonempty → det2D (q - p) (e₂.2 - e₂.1) ≠ 0)) ∧
        Disjoint (E₁ ∩ triHull2D (a, pStar, c)) (E₂ ∩ triHull2D (a, pStar, c)) ∧
        Valid2DSubTriStep a b c e₁ e₂ [a, pStar, c] [a, pStar, b, c] ∧
        Valid2DSubTriStep a b c e₁ e₂ [a, b, c] [a, pStar, b, c] :=
by
  
  
  
  have mem_segment_iff_icc : ∀ (u v p : ℝ × ℝ),
      p ∈ segment ℝ u v ↔ ∃ α ∈ Set.Icc (0 : ℝ) 1, (1 - α) • u + α • v = p := by
    intro u v p
    rw [segment_eq_image]
    simp only [Set.mem_image]

  have mem_openSegment_iff_ioo : ∀ (u v p : ℝ × ℝ),
      p ∈ openSegment ℝ u v ↔ ∃ α ∈ Set.Ioo (0 : ℝ) 1, (1 - α) • u + α • v = p := by
    intro u v p
    rw [openSegment_eq_image]
    simp only [Set.mem_image]

  have bary_sum : ∀ (p0 p1 p2 q : ℝ × ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      bary2DA p0 p1 p2 q + bary2DB p0 p1 p2 q + bary2DC p0 p1 p2 q = 1 := by
    intro p0 p1 p2 q hD'
    unfold bary2DA bary2DB bary2DC
    rw [← add_div, ← add_div, div_eq_one_iff_eq hD']
    unfold det2D
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring

  have bary_recon : ∀ (p0 p1 p2 q : ℝ × ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      bary2DA p0 p1 p2 q • p0 + bary2DB p0 p1 p2 q • p1 + bary2DC p0 p1 p2 q • p2 = q := by
    intro p0 p1 p2 q hD'
    unfold bary2DA bary2DB bary2DC
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
          ← add_div, ← add_div, div_eq_iff hD']
      unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
          ← add_div, ← add_div, div_eq_iff hD']
      unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring

  have bary_unique : ∀ (p0 p1 p2 : ℝ × ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      ∀ (α β γ : ℝ), α + β + γ = 1 →
      bary2DA p0 p1 p2 (α • p0 + β • p1 + γ • p2) = α ∧
      bary2DB p0 p1 p2 (α • p0 + β • p1 + γ • p2) = β ∧
      bary2DC p0 p1 p2 (α • p0 + β • p1 + γ • p2) = γ := by
    intro p0 p1 p2 hD' α β γ hsum
    have hα : α = 1 - β - γ := by linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold bary2DA
      rw [div_eq_iff hD', hα]
      unfold det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      ring
    · unfold bary2DB
      rw [div_eq_iff hD', hα]
      unfold det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      ring
    · unfold bary2DC
      rw [div_eq_iff hD', hα]
      unfold det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      ring

  have bary_affine : ∀ (p0 p1 p2 x y : ℝ × ℝ) (t : ℝ),
      bary2DA p0 p1 p2 ((1 - t) • x + t • y) =
        (1 - t) * bary2DA p0 p1 p2 x + t * bary2DA p0 p1 p2 y ∧
      bary2DB p0 p1 p2 ((1 - t) • x + t • y) =
        (1 - t) * bary2DB p0 p1 p2 x + t * bary2DB p0 p1 p2 y ∧
      bary2DC p0 p1 p2 ((1 - t) • x + t • y) =
        (1 - t) * bary2DC p0 p1 p2 x + t * bary2DC p0 p1 p2 y := by
    intro p0 p1 p2 x y t
    refine ⟨?_, ?_, ?_⟩
    · unfold bary2DA det2D
      simp only [div_eq_mul_inv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
      ring
    · unfold bary2DB det2D
      simp only [div_eq_mul_inv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
      ring
    · unfold bary2DC det2D
      simp only [div_eq_mul_inv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
      ring

  have mem_triHull2D_iff : ∀ (p0 p1 p2 q : ℝ × ℝ),
      q ∈ triHull2D (p0, p1, p2) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          α • p0 + β • p1 + γ • p2 = q := by
    intro p0 p1 p2 q
    unfold triHull2D
    dsimp only
    constructor
    · intro hq
      let S : Set (ℝ × ℝ) := {z | ∃ α β γ : ℝ,
        0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ α • p0 + β • p1 + γ • p2 = z}
      have hsub : ({p0, p1, p2} : Set (ℝ × ℝ)) ⊆ S := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hconv : Convex ℝ S := by
        intro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, hx⟩
              y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, hy⟩
              u v hu hv huv
        refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        rw [← hx, ← hy]
        ext <;> simp <;> ring
      exact convexHull_min hsub hconv hq
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hp0 : p0 ∈ convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hp1 : p1 ∈ convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hp2 : p2 ∈ convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hc := convex_convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ))
      by_cases hbc : β + γ = 0
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        subst hβ0; subst hγ0; subst hα1
        simpa using hp0
      · have hbc_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
        have hq_bc : (β / (β + γ)) • p1 + (γ / (β + γ)) • p2 ∈
            convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) :=
          hc hp1 hp2 (div_nonneg hβ hbc_pos.le) (div_nonneg hγ hbc_pos.le)
            (by field_simp [hbc])
        have h_all : α • p0 + (β + γ) • ((β / (β + γ)) • p1 + (γ / (β + γ)) • p2) ∈
            convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) :=
          hc hp0 hq_bc hα hbc_pos.le (by linarith)
        have heq_vec : α • p0 + (β + γ) • ((β / (β + γ)) • p1 + (γ / (β + γ)) • p2) =
            α • p0 + β • p1 + γ • p2 := by
          ext <;> simp <;> field_simp [hbc] <;> ring
        rwa [heq_vec] at h_all

  have mem_triHull2D_bary : ∀ (p0 p1 p2 q : ℝ × ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      (q ∈ triHull2D (p0, p1, p2) ↔
        0 ≤ bary2DA p0 p1 p2 q ∧ 0 ≤ bary2DB p0 p1 p2 q ∧ 0 ≤ bary2DC p0 p1 p2 q) := by
    intro p0 p1 p2 q hD'
    rw [mem_triHull2D_iff]
    constructor
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      obtain ⟨hA, hB, hC⟩ := bary_unique p0 p1 p2 hD' α β γ hsum
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hA, hB, hC⟩
      exact ⟨bary2DA p0 p1 p2 q, bary2DB p0 p1 p2 q, bary2DC p0 p1 p2 q,
        hA, hB, hC, bary_sum p0 p1 p2 q hD', bary_recon p0 p1 p2 q hD'⟩

  have mem_triInt2D_bary : ∀ (p0 p1 p2 q : ℝ × ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      (q ∈ triInt2D (p0, p1, p2) ↔
        0 < bary2DA p0 p1 p2 q ∧ 0 < bary2DB p0 p1 p2 q ∧ 0 < bary2DC p0 p1 p2 q) := by
    intro p0 p1 p2 q hD'
    unfold triInt2D triEdges2D
    dsimp only
    rw [Set.mem_sdiff, mem_triHull2D_bary p0 p1 p2 q hD']
    have hsum := bary_sum p0 p1 p2 q hD'
    have hrec := bary_recon p0 p1 p2 q hD'
    constructor
    · rintro ⟨⟨hA, hB, hC⟩, hnot⟩
      refine ⟨?_, ?_, ?_⟩
      · by_contra hle
        have hA0 : bary2DA p0 p1 p2 q = 0 := by linarith
        apply hnot; left; right
        rw [mem_segment_iff_icc]
        refine ⟨bary2DC p0 p1 p2 q, ⟨hC, by linarith⟩, ?_⟩
        have hB1 : bary2DB p0 p1 p2 q = 1 - bary2DC p0 p1 p2 q := by linarith
        conv_rhs => rw [← hrec]
        rw [hA0, hB1]
        ext <;> simp
      · by_contra hle
        have hB0 : bary2DB p0 p1 p2 q = 0 := by linarith
        apply hnot; right
        rw [mem_segment_iff_icc]
        refine ⟨bary2DA p0 p1 p2 q, ⟨hA, by linarith⟩, ?_⟩
        have hC1 : bary2DC p0 p1 p2 q = 1 - bary2DA p0 p1 p2 q := by linarith
        conv_rhs => rw [← hrec]
        rw [hB0, hC1]
        ext <;> simp <;> ring
      · by_contra hle
        have hC0 : bary2DC p0 p1 p2 q = 0 := by linarith
        apply hnot; left; left
        rw [mem_segment_iff_icc]
        refine ⟨bary2DB p0 p1 p2 q, ⟨hB, by linarith⟩, ?_⟩
        have hA1 : bary2DA p0 p1 p2 q = 1 - bary2DB p0 p1 p2 q := by linarith
        conv_rhs => rw [← hrec]
        rw [hC0, hA1]
        ext <;> simp
    · rintro ⟨hA, hB, hC⟩
      refine ⟨⟨hA.le, hB.le, hC.le⟩, ?_⟩
      rintro ((hab | hbc) | hca)
      · rw [mem_segment_iff_icc] at hab
        rcases hab with ⟨t, _, heq⟩
        have hc0 := (bary_unique p0 p1 p2 hD' (1 - t) t 0 (by ring)).2.2
        simp only [zero_smul, add_zero] at hc0
        rw [heq] at hc0; linarith
      · rw [mem_segment_iff_icc] at hbc
        rcases hbc with ⟨t, _, heq⟩
        have ha0 := (bary_unique p0 p1 p2 hD' 0 (1 - t) t (by ring)).1
        simp only [zero_smul, zero_add] at ha0
        rw [heq] at ha0; linarith
      · rw [mem_segment_iff_icc] at hca
        rcases hca with ⟨t, _, heq⟩
        have hb0 := (bary_unique p0 p1 p2 hD' t 0 (1 - t) (by ring)).2.1
        have heq' : t • p0 + (0 : ℝ) • p1 + (1 - t) • p2 = (1 - t) • p2 + t • p0 := by
          ext <;> simp <;> ring
        rw [heq', heq] at hb0; linarith

  have mem_openSegment_ab_bary : ∀ (p0 p1 p2 q : ℝ × ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      (q ∈ openSegment ℝ p0 p1 ↔
        0 < bary2DA p0 p1 p2 q ∧ 0 < bary2DB p0 p1 p2 q ∧ bary2DC p0 p1 p2 q = 0) := by
    intro p0 p1 p2 q hD'
    rw [mem_openSegment_iff_ioo]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h := bary_unique p0 p1 p2 hD' (1 - t) t 0 (by ring)
      simp only [zero_smul, add_zero] at h
      exact ⟨by linarith [h.1], by linarith [h.2.1], h.2.2⟩
    · rintro ⟨hA, hB, hC⟩
      have hsum := bary_sum p0 p1 p2 q hD'
      have hrec := bary_recon p0 p1 p2 q hD'
      refine ⟨bary2DB p0 p1 p2 q, ⟨hB, by linarith⟩, ?_⟩
      have hA1 : bary2DA p0 p1 p2 q = 1 - bary2DB p0 p1 p2 q := by linarith
      conv_rhs => rw [← hrec]
      rw [hA1, hC]
      ext <;> simp

  have mem_openSegment_bc_bary : ∀ (p0 p1 p2 q : ℝ × ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      (q ∈ openSegment ℝ p1 p2 ↔
        bary2DA p0 p1 p2 q = 0 ∧ 0 < bary2DB p0 p1 p2 q ∧ 0 < bary2DC p0 p1 p2 q) := by
    intro p0 p1 p2 q hD'
    rw [mem_openSegment_iff_ioo]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h := bary_unique p0 p1 p2 hD' 0 (1 - t) t (by ring)
      simp only [zero_smul, zero_add] at h
      exact ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
    · rintro ⟨hA, hB, hC⟩
      have hsum := bary_sum p0 p1 p2 q hD'
      have hrec := bary_recon p0 p1 p2 q hD'
      refine ⟨bary2DC p0 p1 p2 q, ⟨hC, by linarith⟩, ?_⟩
      have hB1 : bary2DB p0 p1 p2 q = 1 - bary2DC p0 p1 p2 q := by linarith
      conv_rhs => rw [← hrec]
      rw [hA, hB1]
      ext <;> simp

  have mem_openSegment_ac_bary : ∀ (p0 p1 p2 q : ℝ × ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      (q ∈ openSegment ℝ p0 p2 ↔
        0 < bary2DA p0 p1 p2 q ∧ bary2DB p0 p1 p2 q = 0 ∧ 0 < bary2DC p0 p1 p2 q) := by
    intro p0 p1 p2 q hD'
    rw [mem_openSegment_iff_ioo]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h := bary_unique p0 p1 p2 hD' (1 - t) 0 t (by ring)
      have heq : (1 - t) • p0 + (0 : ℝ) • p1 + t • p2 = (1 - t) • p0 + t • p2 := by
        ext <;> simp
      rw [heq] at h
      exact ⟨by linarith [h.1], h.2.1, by linarith [h.2.2]⟩
    · rintro ⟨hA, hB, hC⟩
      have hsum := bary_sum p0 p1 p2 q hD'
      have hrec := bary_recon p0 p1 p2 q hD'
      refine ⟨bary2DC p0 p1 p2 q, ⟨hC, by linarith⟩, ?_⟩
      have hA1 : bary2DA p0 p1 p2 q = 1 - bary2DC p0 p1 p2 q := by linarith
      conv_rhs => rw [← hrec]
      rw [hA1, hB]
      ext <;> simp

  
  
  
  intro a b c e₁ e₂ T2D E₁ E₂ hD he₁_1 he₁_2 he₂_1 he₂_2
    ha_e₁ hb_e₁ hc_e₁ ha_e₂ hb_e₂ hc_e₂ _hBdryTrans hDetChords ⟨x₁₂, hx₁₂_int, hx₁₂_e₁, hx₁₂_e₂⟩

  have ha_T : a ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
  have hb_T : b ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
  have hc_T : c ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
  have hconv_T : Convex ℝ T2D := convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
  have hx₁₂_T : x₁₂ ∈ T2D := hx₁₂_int.1
  obtain ⟨hla_x_pos, hlb_x_pos, hlc_x_pos⟩ := (mem_triInt2D_bary a b c x₁₂ hD).mp hx₁₂_int

  have hbary_a := bary_unique a b c hD 1 0 0 (by norm_num)
  simp only [one_smul, zero_smul, add_zero] at hbary_a
  have hbary_b := bary_unique a b c hD 0 1 0 (by norm_num)
  simp only [one_smul, zero_smul, zero_add, add_zero] at hbary_b
  have hbary_c := bary_unique a b c hD 0 0 1 (by norm_num)
  simp only [one_smul, zero_smul, zero_add] at hbary_c

  
  
  
  have chord_exit_and_side_bounds : ∀ (p₀ p₁ : ℝ × ℝ),
      let E := segment ℝ p₀ p₁
      p₀ ∉ T2D → p₁ ∉ T2D →
      a ∉ E → b ∉ E → c ∉ E →
      (E ∩ T2D).Nonempty →
      (¬ (E ∩ openSegment ℝ a c).Nonempty →
        ∃ t_u ∈ Set.Ioo (0 : ℝ) 1, ∃ t_w ∈ Set.Ioo (0 : ℝ) 1,
          let u := (1 - t_u) • a + t_u • b
          let w := (1 - t_w) • b + t_w • c
          u ∈ E ∧ u ∈ openSegment ℝ a b ∧
          w ∈ E ∧ w ∈ openSegment ℝ b c ∧
          E ∩ T2D = segment ℝ u w) ∧
      (∃ m_c : ℝ, 0 < m_c ∧
        (¬ (E ∩ openSegment ℝ a b).Nonempty →
          ∀ z ∈ E ∩ T2D, m_c ≤ bary2DC a b c z)) := by
    intro p₀ p₁ E hp₀ hp₁ ha_E hb_E hc_E ⟨pt₀, hpt₀_E, hpt₀_T⟩
    let E_pt : ℝ → ℝ × ℝ := fun t => (1 - t) • p₀ + t • p₁
    rw [mem_segment_iff_icc] at hpt₀_E
    rcases hpt₀_E with ⟨t₀, ⟨ht₀_0, ht₀_1⟩, hpt₀_eq⟩
    let αA := bary2DA a b c p₀
    let βA := bary2DA a b c p₁ - αA
    let αB := bary2DB a b c p₀
    let βB := bary2DB a b c p₁ - αB
    let αC := bary2DC a b c p₀
    let βC := bary2DC a b c p₁ - αC
    have hbary_E : ∀ t : ℝ,
        bary2DA a b c (E_pt t) = αA + βA * t ∧
        bary2DB a b c (E_pt t) = αB + βB * t ∧
        bary2DC a b c (E_pt t) = αC + βC * t := by
      intro t
      obtain ⟨hA, hB, hC⟩ := bary_affine a b c p₀ p₁ t
      exact ⟨by dsimp [E_pt, αA, βA] at hA ⊢; linarith,
             by dsimp [E_pt, αB, βB] at hB ⊢; linarith,
             by dsimp [E_pt, αC, βC] at hC ⊢; linarith⟩
    have ht₀_bary : 0 ≤ αA + βA * t₀ ∧ 0 ≤ αB + βB * t₀ ∧ 0 ≤ αC + βC * t₀ := by
      have h := (mem_triHull2D_bary a b c pt₀ hD).mp hpt₀_T
      rw [← hpt₀_eq] at h
      obtain ⟨eA, eB, eC⟩ := hbary_E t₀
      exact ⟨eA ▸ h.1, eB ▸ h.2.1, eC ▸ h.2.2⟩
    have hex_lohi : ∃ (loFn hiFn : ℝ → ℝ → ℝ), ∀ (α β : ℝ), 0 ≤ α + β * t₀ →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ α + β * t ↔ loFn α β ≤ t ∧ t ≤ hiFn α β) ∧
        (α < 0 → 0 < loFn α β) ∧
        (0 < loFn α β → 0 < β ∧ α + β * loFn α β = 0) ∧
        (α + β < 0 → hiFn α β < 1) ∧
        (hiFn α β < 1 → β < 0 ∧ α + β * hiFn α β = 0) := by
      refine ⟨fun α β => if 0 < β then (-α) / β else 0,
              fun α β => if β < 0 then α / (-β) else 1, ?_⟩
      intro α β h0
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t ⟨ht0, ht1⟩
        by_cases hpos : 0 < β
        · have hnotneg : ¬ (β < 0) := by linarith
          simp only [hpos, hnotneg, ↓reduceIte]
          rw [div_le_iff₀ hpos]
          exact ⟨fun h => ⟨by linarith, ht1⟩, fun ⟨h, _⟩ => by linarith⟩
        · by_cases hneg : β < 0
          · simp only [hpos, hneg, ↓reduceIte]
            rw [le_div_iff₀ (show 0 < -β by linarith)]
            exact ⟨fun h => ⟨ht0, by linarith⟩, fun ⟨_, h⟩ => by linarith⟩
          · have hβ0 : β = 0 := by linarith
            subst hβ0
            simp only [lt_irrefl, ↓reduceIte]
            exact ⟨fun _ => ⟨ht0, ht1⟩, fun _ => by linarith⟩
      · intro hα
        have hβ : 0 < β := by
          by_contra hle
          have : β * t₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) ht₀_0
          linarith only [h0, hα, this]
        simp only [hβ, ↓reduceIte]
        exact div_pos (by linarith only [hα]) hβ
      · intro hlo
        dsimp only at hlo ⊢
        split_ifs at hlo ⊢ with hβ
        · refine ⟨hβ, ?_⟩
          have hβ_ne : β ≠ 0 := ne_of_gt hβ
          field_simp [hβ_ne]; ring
        · linarith only [hlo]
      · intro hαβ
        have hβ : β < 0 := by
          by_contra hge
          have : 0 ≤ β * (1 - t₀) := mul_nonneg (by linarith only [hge]) (by linarith only [ht₀_1])
          linarith only [h0, hαβ, this]
        simp only [hβ, ↓reduceIte]
        exact (div_lt_one (show 0 < -β by linarith only [hβ])).mpr (by linarith only [hαβ])
      · intro hhi
        dsimp only at hhi ⊢
        split_ifs at hhi ⊢ with hβ
        · refine ⟨hβ, ?_⟩
          have hβ_ne : β ≠ 0 := ne_of_lt hβ
          field_simp [hβ_ne]; ring
        · linarith only [hhi]
    rcases hex_lohi with ⟨loFn, hiFn, h_aff_1d⟩
    have h1A := h_aff_1d αA βA ht₀_bary.1
    have h1B := h_aff_1d αB βB ht₀_bary.2.1
    have h1C := h_aff_1d αC βC ht₀_bary.2.2
    obtain ⟨t_min, ht_min_def⟩ :
        ∃ t_min : ℝ, t_min = max (loFn αA βA) (max (loFn αB βB) (loFn αC βC)) := ⟨_, rfl⟩
    obtain ⟨t_max, ht_max_def⟩ :
        ∃ t_max : ℝ, t_max = min (hiFn αA βA) (min (hiFn αB βB) (hiFn αC βC)) := ⟨_, rfl⟩
    have h_Ept_T_iff : ∀ t ∈ Set.Icc (0 : ℝ) 1, E_pt t ∈ T2D ↔ t_min ≤ t ∧ t ≤ t_max := by
      intro t ht
      rw [mem_triHull2D_bary a b c (E_pt t) hD]
      obtain ⟨eA, eB, eC⟩ := hbary_E t
      rw [eA, eB, eC, h1A.1 t ht, h1B.1 t ht, h1C.1 t ht, ht_min_def, ht_max_def]
      simp only [max_le_iff, le_min_iff]
      constructor
      · rintro ⟨⟨hlA, hhA⟩, ⟨hlB, hhB⟩, ⟨hlC, hhC⟩⟩
        exact ⟨⟨hlA, hlB, hlC⟩, ⟨hhA, hhB, hhC⟩⟩
      · rintro ⟨⟨hlA, hlB, hlC⟩, ⟨hhA, hhB, hhC⟩⟩
        exact ⟨⟨hlA, hhA⟩, ⟨hlB, hhB⟩, ⟨hlC, hhC⟩⟩
    have ht₀_bounds : t_min ≤ t₀ ∧ t₀ ≤ t_max := by
      have hmem : E_pt t₀ ∈ T2D := by dsimp [E_pt]; rwa [hpt₀_eq]
      exact (h_Ept_T_iff t₀ ⟨ht₀_0, ht₀_1⟩).mp hmem
    have ht_min_pos : 0 < t_min := by
      have hp₀_not := mt (mem_triHull2D_bary a b c p₀ hD).mpr hp₀
      rw [ht_min_def]
      by_cases hA0 : αA < 0
      · exact lt_of_lt_of_le (h1A.2.1 hA0) (le_max_left _ _)
      · by_cases hB0 : αB < 0
        · exact lt_of_lt_of_le (h1B.2.1 hB0) (le_trans (le_max_left _ _) (le_max_right _ _))
        · have hC0 : αC < 0 := by
            by_contra hC_ge
            exact hp₀_not ⟨by linarith only [hA0], by linarith only [hB0], by linarith only [hC_ge]⟩
          exact lt_of_lt_of_le (h1C.2.1 hC0) (le_trans (le_max_right _ _) (le_max_right _ _))
    have ht_max_lt1 : t_max < 1 := by
      have hp₁_not := mt (mem_triHull2D_bary a b c p₁ hD).mpr hp₁
      rw [ht_max_def]
      by_cases hA1 : αA + βA < 0
      · exact lt_of_le_of_lt (min_le_left _ _) (h1A.2.2.2.1 hA1)
      · by_cases hB1 : αB + βB < 0
        · exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (h1B.2.2.2.1 hB1)
        · have hC1 : αC + βC < 0 := by
            by_contra hC_ge
            exact hp₁_not ⟨by dsimp [αA, βA] at hA1; linarith only [hA1],
              by dsimp [αB, βB] at hB1; linarith only [hB1],
              by dsimp [αC, βC] at hC_ge; linarith only [hC_ge]⟩
          exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (h1C.2.2.2.1 hC1)
    have ht_min_icc : t_min ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_min_pos.le, by linarith [ht₀_bounds.1, ht₀_bounds.2]⟩
    have ht_max_icc : t_max ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₀_bounds.1, ht₀_bounds.2], ht_max_lt1.le⟩
    obtain ⟨q_min, hq_min_def⟩ : ∃ q_min : ℝ × ℝ, q_min = E_pt t_min := ⟨_, rfl⟩
    obtain ⟨q_max, hq_max_def⟩ : ∃ q_max : ℝ × ℝ, q_max = E_pt t_max := ⟨_, rfl⟩
    have hq_min_E : q_min ∈ E := by rw [hq_min_def, mem_segment_iff_icc]; exact ⟨t_min, ht_min_icc, rfl⟩
    have hq_max_E : q_max ∈ E := by rw [hq_max_def, mem_segment_iff_icc]; exact ⟨t_max, ht_max_icc, rfl⟩
    have hq_min_T : q_min ∈ T2D := by
      rw [hq_min_def]
      exact (h_Ept_T_iff t_min ht_min_icc).mpr ⟨le_rfl, le_trans ht₀_bounds.1 ht₀_bounds.2⟩
    have hq_max_T : q_max ∈ T2D := by
      rw [hq_max_def]
      exact (h_Ept_T_iff t_max ht_max_icc).mpr ⟨le_trans ht₀_bounds.1 ht₀_bounds.2, le_rfl⟩
    have h_side_zero : ∀ z : ℝ × ℝ, z ∈ E → z ∈ T2D →
        (bary2DA a b c z = 0 → z ∈ openSegment ℝ b c) ∧
        (bary2DB a b c z = 0 → z ∈ openSegment ℝ a c) ∧
        (bary2DC a b c z = 0 → z ∈ openSegment ℝ a b) := by
      intro z hz_E hz_T
      obtain ⟨hA, hB, hC⟩ := (mem_triHull2D_bary a b c z hD).mp hz_T
      have hsum := bary_sum a b c z hD
      have hrec := bary_recon a b c z hD
      refine ⟨?_, ?_, ?_⟩
      · intro hA0
        rw [mem_openSegment_bc_bary a b c z hD]
        refine ⟨hA0, ?_, ?_⟩
        · by_contra hle
          have hB0 : bary2DB a b c z = 0 := by linarith
          have hC1 : bary2DC a b c z = 1 := by linarith
          have hz_eq : z = c := by rw [← hrec, hA0, hB0, hC1]; simp
          exact hc_E (hz_eq ▸ hz_E)
        · by_contra hle
          have hC0 : bary2DC a b c z = 0 := by linarith
          have hB1 : bary2DB a b c z = 1 := by linarith
          have hz_eq : z = b := by rw [← hrec, hA0, hB1, hC0]; simp
          exact hb_E (hz_eq ▸ hz_E)
      · intro hB0
        rw [mem_openSegment_ac_bary a b c z hD]
        refine ⟨?_, hB0, ?_⟩
        · by_contra hle
          have hA0 : bary2DA a b c z = 0 := by linarith
          have hC1 : bary2DC a b c z = 1 := by linarith
          have hz_eq : z = c := by rw [← hrec, hA0, hB0, hC1]; simp
          exact hc_E (hz_eq ▸ hz_E)
        · by_contra hle
          have hC0 : bary2DC a b c z = 0 := by linarith
          have hA1 : bary2DA a b c z = 1 := by linarith
          have hz_eq : z = a := by rw [← hrec, hA1, hB0, hC0]; simp
          exact ha_E (hz_eq ▸ hz_E)
      · intro hC0
        rw [mem_openSegment_ab_bary a b c z hD]
        refine ⟨?_, ?_, hC0⟩
        · by_contra hle
          have hA0 : bary2DA a b c z = 0 := by linarith
          have hB1 : bary2DB a b c z = 1 := by linarith
          have hz_eq : z = b := by rw [← hrec, hA0, hB1, hC0]; simp
          exact hb_E (hz_eq ▸ hz_E)
        · by_contra hle
          have hB0 : bary2DB a b c z = 0 := by linarith
          have hA1 : bary2DA a b c z = 1 := by linarith
          have hz_eq : z = a := by rw [← hrec, hA1, hB0, hC0]; simp
          exact ha_E (hz_eq ▸ hz_E)
    have h_in_cases :
        (0 < βA ∧ q_min ∈ openSegment ℝ b c) ∨
        (0 < βB ∧ q_min ∈ openSegment ℝ a c) ∨
        (0 < βC ∧ q_min ∈ openSegment ℝ a b) := by
      rcases max_choice (loFn αA βA) (max (loFn αB βB) (loFn αC βC)) with hA | hBC
      · have hlo : 0 < loFn αA βA := by linarith [ht_min_pos, ht_min_def, hA]
        obtain ⟨hβ, hz⟩ := h1A.2.2.1 hlo
        have hq0 : bary2DA a b c q_min = 0 := by
          rw [hq_min_def, (hbary_E t_min).1, ht_min_def, hA]; exact hz
        exact Or.inl ⟨hβ, (h_side_zero q_min hq_min_E hq_min_T).1 hq0⟩
      · rcases max_choice (loFn αB βB) (loFn αC βC) with hB | hC
        · have hlo : 0 < loFn αB βB := by linarith [ht_min_pos, ht_min_def, hBC, hB]
          obtain ⟨hβ, hz⟩ := h1B.2.2.1 hlo
          have hq0 : bary2DB a b c q_min = 0 := by
            rw [hq_min_def, (hbary_E t_min).2.1, ht_min_def, hBC, hB]; exact hz
          exact Or.inr (Or.inl ⟨hβ, (h_side_zero q_min hq_min_E hq_min_T).2.1 hq0⟩)
        · have hlo : 0 < loFn αC βC := by linarith [ht_min_pos, ht_min_def, hBC, hC]
          obtain ⟨hβ, hz⟩ := h1C.2.2.1 hlo
          have hq0 : bary2DC a b c q_min = 0 := by
            rw [hq_min_def, (hbary_E t_min).2.2, ht_min_def, hBC, hC]; exact hz
          exact Or.inr (Or.inr ⟨hβ, (h_side_zero q_min hq_min_E hq_min_T).2.2 hq0⟩)
    have h_out_cases :
        (βA < 0 ∧ q_max ∈ openSegment ℝ b c) ∨
        (βB < 0 ∧ q_max ∈ openSegment ℝ a c) ∨
        (βC < 0 ∧ q_max ∈ openSegment ℝ a b) := by
      rcases min_choice (hiFn αA βA) (min (hiFn αB βB) (hiFn αC βC)) with hA | hBC
      · have hhi : hiFn αA βA < 1 := by linarith [ht_max_lt1, ht_max_def, hA]
        obtain ⟨hβ, hz⟩ := h1A.2.2.2.2 hhi
        have hq0 : bary2DA a b c q_max = 0 := by
          rw [hq_max_def, (hbary_E t_max).1, ht_max_def, hA]; exact hz
        exact Or.inl ⟨hβ, (h_side_zero q_max hq_max_E hq_max_T).1 hq0⟩
      · rcases min_choice (hiFn αB βB) (hiFn αC βC) with hB | hC
        · have hhi : hiFn αB βB < 1 := by linarith [ht_max_lt1, ht_max_def, hBC, hB]
          obtain ⟨hβ, hz⟩ := h1B.2.2.2.2 hhi
          have hq0 : bary2DB a b c q_max = 0 := by
            rw [hq_max_def, (hbary_E t_max).2.1, ht_max_def, hBC, hB]; exact hz
          exact Or.inr (Or.inl ⟨hβ, (h_side_zero q_max hq_max_E hq_max_T).2.1 hq0⟩)
        · have hhi : hiFn αC βC < 1 := by linarith [ht_max_lt1, ht_max_def, hBC, hC]
          obtain ⟨hβ, hz⟩ := h1C.2.2.2.2 hhi
          have hq0 : bary2DC a b c q_max = 0 := by
            rw [hq_max_def, (hbary_E t_max).2.2, ht_max_def, hBC, hC]; exact hz
          exact Or.inr (Or.inr ⟨hβ, (h_side_zero q_max hq_max_E hq_max_T).2.2 hq0⟩)
    have ht_lt : t_min < t_max := by
      apply lt_of_le_of_ne (le_trans ht₀_bounds.1 ht₀_bounds.2)
      intro heq
      have hq_eq : q_min = q_max := by rw [hq_min_def, hq_max_def, heq]
      rcases h_in_cases with ⟨hβ1, hs1⟩ | ⟨hβ1, hs1⟩ | ⟨hβ1, hs1⟩ <;>
        rcases h_out_cases with ⟨hβ2, hs2⟩ | ⟨hβ2, hs2⟩ | ⟨hβ2, hs2⟩
      · linarith
      · have h1 := ((mem_openSegment_bc_bary a b c q_min hD).mp hs1).1
        have h2 := ((mem_openSegment_ac_bary a b c q_max hD).mp hs2).1
        rw [hq_eq] at h1; linarith
      · have h1 := ((mem_openSegment_bc_bary a b c q_min hD).mp hs1).1
        have h2 := ((mem_openSegment_ab_bary a b c q_max hD).mp hs2).1
        rw [hq_eq] at h1; linarith
      · have h1 := ((mem_openSegment_ac_bary a b c q_min hD).mp hs1).2.1
        have h2 := ((mem_openSegment_bc_bary a b c q_max hD).mp hs2).2.1
        rw [hq_eq] at h1; linarith
      · linarith
      · have h1 := ((mem_openSegment_ac_bary a b c q_min hD).mp hs1).2.1
        have h2 := ((mem_openSegment_ab_bary a b c q_max hD).mp hs2).2.1
        rw [hq_eq] at h1; linarith
      · have h1 := ((mem_openSegment_ab_bary a b c q_min hD).mp hs1).2.2
        have h2 := ((mem_openSegment_bc_bary a b c q_max hD).mp hs2).2.2
        rw [hq_eq] at h1; linarith
      · have h1 := ((mem_openSegment_ab_bary a b c q_min hD).mp hs1).2.2
        have h2 := ((mem_openSegment_ac_bary a b c q_max hD).mp hs2).2.2
        rw [hq_eq] at h1; linarith
      · linarith
    have hET_eq : E ∩ T2D = segment ℝ q_min q_max := by
      apply Set.Subset.antisymm
      · rintro z ⟨hz_E, hz_T⟩
        dsimp [E] at hz_E
        rw [mem_segment_iff_icc] at hz_E ⊢
        rcases hz_E with ⟨t, ht_icc, rfl⟩
        obtain ⟨ht_lo, ht_hi⟩ := (h_Ept_T_iff t ht_icc).mp hz_T
        let s := (t - t_min) / (t_max - t_min)
        have hden : 0 < t_max - t_min := by linarith
        have hs0 : 0 ≤ s := div_nonneg (by linarith) hden.le
        have hs1 : s ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
        refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
        have hts : (1 - s) * t_min + s * t_max = t := by
          dsimp [s]; field_simp [ne_of_gt hden]; ring
        rw [hq_min_def, hq_max_def]
        dsimp [E_pt]
        rw [← hts]
        ext <;> simp <;> ring
      · exact (convex_segment p₀ p₁).inter hconv_T |>.segment_subset
          ⟨hq_min_E, hq_min_T⟩ ⟨hq_max_E, hq_max_T⟩
    refine ⟨?_, ?_⟩
    · intro h_miss_ac
      have h_pair :
          (q_min ∈ openSegment ℝ a b ∧ q_max ∈ openSegment ℝ b c) ∨
          (q_max ∈ openSegment ℝ a b ∧ q_min ∈ openSegment ℝ b c) := by
        rcases h_in_cases with ⟨hβ1, hs1⟩ | ⟨_, hs1⟩ | ⟨hβ1, hs1⟩
        · rcases h_out_cases with ⟨hβ2, _⟩ | ⟨_, hs2⟩ | ⟨_, hs2⟩
          · linarith
          · exact False.elim (h_miss_ac ⟨q_max, hq_max_E, hs2⟩)
          · exact Or.inr ⟨hs2, hs1⟩
        · exact False.elim (h_miss_ac ⟨q_min, hq_min_E, hs1⟩)
        · rcases h_out_cases with ⟨_, hs2⟩ | ⟨_, hs2⟩ | ⟨hβ2, _⟩
          · exact Or.inl ⟨hs1, hs2⟩
          · exact False.elim (h_miss_ac ⟨q_max, hq_max_E, hs2⟩)
          · linarith
      rcases h_pair with ⟨hu_ab, hw_bc⟩ | ⟨hu_ab, hw_bc⟩
      · obtain ⟨t_u, htu, hu_eq⟩ := (mem_openSegment_iff_ioo a b q_min).mp hu_ab
        obtain ⟨t_w, htw, hw_eq⟩ := (mem_openSegment_iff_ioo b c q_max).mp hw_bc
        refine ⟨t_u, htu, t_w, htw, ?_⟩
        dsimp only
        rw [hu_eq, hw_eq]
        exact ⟨hq_min_E, hu_ab, hq_max_E, hw_bc, hET_eq⟩
      · obtain ⟨t_u, htu, hu_eq⟩ := (mem_openSegment_iff_ioo a b q_max).mp hu_ab
        obtain ⟨t_w, htw, hw_eq⟩ := (mem_openSegment_iff_ioo b c q_min).mp hw_bc
        refine ⟨t_u, htu, t_w, htw, ?_⟩
        dsimp only
        rw [hu_eq, hw_eq, segment_symm ℝ q_max q_min]
        exact ⟨hq_max_E, hu_ab, hq_min_E, hw_bc, hET_eq⟩
    · by_cases hab : (E ∩ openSegment ℝ a b).Nonempty
      · exact ⟨1, by norm_num, fun hnot => False.elim (hnot hab)⟩
      · have hc_min : 0 < bary2DC a b c q_min := by
          rcases h_in_cases with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩
          · exact ((mem_openSegment_bc_bary a b c q_min hD).mp hs).2.2
          · exact ((mem_openSegment_ac_bary a b c q_min hD).mp hs).2.2
          · exact False.elim (hab ⟨q_min, hq_min_E, hs⟩)
        have hc_max : 0 < bary2DC a b c q_max := by
          rcases h_out_cases with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩
          · exact ((mem_openSegment_bc_bary a b c q_max hD).mp hs).2.2
          · exact ((mem_openSegment_ac_bary a b c q_max hD).mp hs).2.2
          · exact False.elim (hab ⟨q_max, hq_max_E, hs⟩)
        let m_c := min (bary2DC a b c q_min) (bary2DC a b c q_max)
        refine ⟨m_c, lt_min hc_min hc_max, ?_⟩
        intro _ z hz
        rw [hET_eq, mem_segment_iff_icc] at hz
        rcases hz with ⟨s, ⟨hs0, hs1⟩, rfl⟩
        rw [(bary_affine a b c q_min q_max s).2.2]
        have hm1 : m_c ≤ bary2DC a b c q_min := min_le_left _ _
        have hm2 : m_c ≤ bary2DC a b c q_max := min_le_right _ _
        have hs1_m := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ 1 - s by linarith only [hs1])
        have hs2_m := mul_le_mul_of_nonneg_left hm2 hs0
        linarith only [hs1_m, hs2_m]

  
  
  
  have cramer_unique : ∀ {f₁ f₂ : (ℝ × ℝ) × (ℝ × ℝ)} {z : ℝ × ℝ},
      det2D (f₁.2 - f₁.1) (f₂.2 - f₂.1) ≠ 0 →
      x₁₂ ∈ segment ℝ f₁.1 f₁.2 → x₁₂ ∈ segment ℝ f₂.1 f₂.2 →
      z ∈ segment ℝ f₁.1 f₁.2 → z ∈ segment ℝ f₂.1 f₂.2 →
      z = x₁₂ := by
    intro f₁ f₂ z hDet hx1 hx2 hz1 hz2
    rw [mem_segment_iff_icc] at hx1 hx2 hz1 hz2
    rcases hx1 with ⟨α₁, _, hx1_eq⟩
    rcases hz1 with ⟨β₁, _, hz1_eq⟩
    rcases hx2 with ⟨α₂, _, hx2_eq⟩
    rcases hz2 with ⟨β₂, _, hz2_eq⟩
    have hd1 : z - x₁₂ = (β₁ - α₁) • (f₁.2 - f₁.1) := by
      rw [← hz1_eq, ← hx1_eq]; ext <;> simp <;> ring
    have hd2 : z - x₁₂ = (β₂ - α₂) • (f₂.2 - f₂.1) := by
      rw [← hz2_eq, ← hx2_eq]; ext <;> simp <;> ring
    have heq_vec : (β₁ - α₁) • (f₁.2 - f₁.1) = (β₂ - α₂) • (f₂.2 - f₂.1) :=
      hd1.symm.trans hd2
    have hdet_eq := congrArg (fun u => det2D u (f₂.2 - f₂.1)) heq_vec
    have hlhs : det2D ((β₁ - α₁) • (f₁.2 - f₁.1)) (f₂.2 - f₂.1) =
        (β₁ - α₁) * det2D (f₁.2 - f₁.1) (f₂.2 - f₂.1) := by
      unfold det2D; simp; ring
    have hrhs : det2D ((β₂ - α₂) • (f₂.2 - f₂.1)) (f₂.2 - f₂.1) = 0 := by
      unfold det2D; simp; ring
    rw [hlhs, hrhs] at hdet_eq
    have hβα : β₁ = α₁ := by
      have h0 := (mul_eq_zero.mp hdet_eq).resolve_right hDet
      linarith
    rw [← hz1_eq, ← hx1_eq, hβα]

  have chord_transverse_of_left_avoid : ∀ {p₀ p₁ v w : ℝ × ℝ},
      p₀ ∉ T2D → p₁ ∉ T2D →
      v ∈ T2D → w ∈ T2D → v ∉ segment ℝ p₀ p₁ →
      (segment ℝ v w ∩ segment ℝ p₀ p₁).Nonempty →
      det2D (w - v) (p₁ - p₀) ≠ 0 := by
    intro p₀ p₁ v w hp₀ hp₁ hv_T hw_T hv_not ⟨pt, hpt_vw, hpt_E⟩ hdet0
    have hpt_T : pt ∈ T2D := hconv_T.segment_subset hv_T hw_T hpt_vw
    rw [mem_segment_iff_icc] at hpt_vw hpt_E
    rcases hpt_vw with ⟨s, _, hpt_vw_eq⟩
    rcases hpt_E with ⟨t₀, ⟨ht₀_0, ht₀_1⟩, hpt_E_eq⟩
    have ht₀_ne0 : t₀ ≠ 0 := by
      rintro rfl; simp at hpt_E_eq; subst hpt_E_eq; exact hp₀ hpt_T
    have ht₀_ne1 : t₀ ≠ 1 := by
      rintro rfl; simp at hpt_E_eq; subst hpt_E_eq; exact hp₁ hpt_T
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_0 (Ne.symm ht₀_ne0)
    have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_1 ht₀_ne1
    let d := p₁ - p₀
    have hd_ne : d ≠ (0, 0) := by
      intro hd0
      have hp10 : p₁ = p₀ := by
        ext
        · have := congrArg Prod.fst hd0; simp [d] at this; linarith
        · have := congrArg Prod.snd hd0; simp [d] at this; linarith
      rw [hp10] at hpt_E_eq
      have hpt_p0 : pt = p₀ := by rw [← hpt_E_eq]; ext <;> simp <;> ring
      rw [hpt_p0] at hpt_T
      exact hp₀ hpt_T
    have hv_sub : v - pt = (-s) • (w - v) := by
      rw [← hpt_vw_eq]; ext <;> simp <;> ring
    have hdet_v : det2D (v - pt) d = 0 := by
      rw [hv_sub]
      change det2D ((-s) • (w - v)) (p₁ - p₀) = 0
      unfold det2D at hdet0 ⊢
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination (-s) * hdet0
    have hex_lam : ∃ lam : ℝ, v = pt + lam • d := by
      by_cases hd1 : d.1 ≠ 0
      · refine ⟨(v.1 - pt.1) / d.1, ?_⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp [hd1]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          unfold det2D at hdet_v
          simp only [Prod.fst_sub, Prod.snd_sub] at hdet_v
          field_simp [hd1]
          linarith
      · have hd10 : d.1 = 0 := not_not.mp hd1
        have hd2 : d.2 ≠ 0 := fun hd2 => hd_ne (Prod.ext hd10 hd2)
        refine ⟨(v.2 - pt.2) / d.2, ?_⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hd10, mul_zero, add_zero]
          unfold det2D at hdet_v
          simp only [Prod.fst_sub, Prod.snd_sub, hd10, mul_zero, sub_zero] at hdet_v
          have hv1 : v.1 - pt.1 = 0 := (mul_eq_zero.mp hdet_v).resolve_right hd2
          linarith only [hv1]
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          field_simp [hd2]; ring
    rcases hex_lam with ⟨lam, hv_lam⟩
    let t := t₀ + lam
    have hv_aff : (1 - t) • p₀ + t • p₁ = v := by
      rw [hv_lam, ← hpt_E_eq]
      dsimp [t, d]
      ext <;> simp <;> ring
    by_cases ht_neg : t < 0
    · have hden : 0 < t₀ - t := by linarith
      let θ := (-t) / (t₀ - t)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
      have h1θ0 : 0 ≤ 1 - θ := by
        have : 1 - θ = t₀ / (t₀ - t) := by dsimp [θ]; field_simp [ne_of_gt hden]; ring
        rw [this]; exact div_nonneg ht₀_pos.le hden.le
      have hp₀_T : (1 - θ) • v + θ • pt ∈ T2D := hconv_T hv_T hpt_T h1θ0 hθ0 (by ring)
      have heq_p₀ : (1 - θ) • v + θ • pt = p₀ := by
        rw [← hv_aff, ← hpt_E_eq]
        dsimp [θ]
        ext <;> simp <;> field_simp [ne_of_gt hden] <;> ring
      rw [heq_p₀] at hp₀_T
      exact hp₀ hp₀_T
    · by_cases ht_gt1 : 1 < t
      · have hden : 0 < t - t₀ := by linarith
        let θ := (t - 1) / (t - t₀)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
        have h1θ0 : 0 ≤ 1 - θ := by
          have : 1 - θ = (1 - t₀) / (t - t₀) := by dsimp [θ]; field_simp [ne_of_gt hden]; ring
          rw [this]; exact div_nonneg (by linarith) hden.le
        have hp₁_T : (1 - θ) • v + θ • pt ∈ T2D := hconv_T hv_T hpt_T h1θ0 hθ0 (by ring)
        have heq_p₁ : (1 - θ) • v + θ • pt = p₁ := by
          rw [← hv_aff, ← hpt_E_eq]
          dsimp [θ]
          ext <;> simp <;> field_simp [ne_of_gt hden] <;> ring
        rw [heq_p₁] at hp₁_T
        exact hp₁ hp₁_T
      · apply hv_not
        rw [mem_segment_iff_icc]
        exact ⟨t, ⟨by linarith, by linarith⟩, hv_aff⟩

  have adj_seg_inter : ∀ (p q r : ℝ × ℝ), det2D (q - p) (r - p) ≠ 0 →
      p ≠ q ∧ q ≠ r ∧ segment ℝ p q ∩ segment ℝ q r = {q} := by
    intro p q r hD_pqr
    have hpq : p ≠ q := by
      rintro rfl; unfold det2D at hD_pqr; simp at hD_pqr
    have hqr : q ≠ r := by
      rintro rfl; apply hD_pqr; unfold det2D; ring
    refine ⟨hpq, hqr, Set.Subset.antisymm ?_ ?_⟩
    · rintro z ⟨hz1, hz2⟩
      rw [mem_segment_iff_icc] at hz1 hz2
      rcases hz1 with ⟨t₁, _, hz1_eq⟩
      rcases hz2 with ⟨t₂, _, hz2_eq⟩
      have hc1 := (bary_unique p q r hD_pqr (1 - t₁) t₁ 0 (by ring)).2.2
      have hc2 := (bary_unique p q r hD_pqr 0 (1 - t₂) t₂ (by ring)).2.2
      simp only [zero_smul, add_zero, zero_add] at hc1 hc2
      rw [hz1_eq] at hc1
      rw [hz2_eq] at hc2
      have ht₂0 : t₂ = 0 := hc2.symm.trans hc1
      rw [← hz2_eq, ht₂0]
      simp
    · rintro z rfl
      exact ⟨right_mem_segment ℝ p z, left_mem_segment ℝ z r⟩

  have simple_chain2 : ∀ (p r : ℝ × ℝ), p ≠ r → SegmentSimpleChain2D [p, r] := by
    intro p r hne
    refine ⟨by simp, ?_, ?_⟩
    · intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simpa using hne
    · intro k j hk hj
      simp at hk hj
      exact ⟨fun h => by omega, fun h => by omega⟩

  have simple_chain3 : ∀ (p q r : ℝ × ℝ), det2D (q - p) (r - p) ≠ 0 →
      SegmentSimpleChain2D [p, q, r] := by
    intro p q r hD_pqr
    obtain ⟨hpq, hqr, hinter⟩ := adj_seg_inter p q r hD_pqr
    refine ⟨by simp, ?_, ?_⟩
    · intro k hk
      have hk_cases : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases hk_cases with rfl | rfl
      · simpa using hpq
      · simpa using hqr
    · intro k j hk hj
      have hk2 : k < 2 := by simp at hk; omega
      have hj2 : j < 2 := by simp at hj; omega
      refine ⟨?_, fun h => by omega⟩
      intro hkj
      have hk0 : k = 0 := by omega
      have hj1 : j = 1 := by omega
      subst hk0; subst hj1
      simpa using hinter

  
  have hx₁₂_not_ab : x₁₂ ∉ segment ℝ a b := fun h => hx₁₂_int.2 (Or.inl (Or.inl h))
  have hx₁₂_not_bc : x₁₂ ∉ segment ℝ b c := fun h => hx₁₂_int.2 (Or.inl (Or.inr h))
  have hx₁₂_not_ac : x₁₂ ∉ segment ℝ a c := by
    rw [segment_symm ℝ a c]
    exact fun h => hx₁₂_int.2 (Or.inr h)

  
  
  
  by_cases hBothAC : (segment ℝ e₁.1 e₁.2 ∩ openSegment ℝ a c).Nonempty ∧
      (segment ℝ e₂.1 e₂.2 ∩ openSegment ℝ a c).Nonempty
  · left
    rcases hBothAC with ⟨hac₁, hac₂⟩
    have hac_ne : a ≠ c := by
      rintro rfl; unfold det2D at hD; simp at hD
    have hVal_ac : Valid2DChain a b c e₁ e₂ [a, c] := by
      refine ⟨simple_chain2 a c hac_ne, ⟨[], rfl, by simp⟩, ?_⟩
      intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      refine ⟨Set.disjoint_left.mpr fun z hz ⟨hz1, hz2⟩ =>
        hx₁₂_not_ac (cramer_unique hDetChords hx₁₂_e₁ hx₁₂_e₂ hz1 hz2 ▸ hz),
        chord_transverse_of_left_avoid he₁_1 he₁_2 ha_T hc_T ha_e₁,
        chord_transverse_of_left_avoid he₂_1 he₂_2 ha_T hc_T ha_e₂⟩
    have hVal_abc : Valid2DChain a b c e₁ e₂ [a, b, c] := by
      refine ⟨simple_chain3 a b c hD, ⟨[b], rfl, ?_⟩, ?_⟩
      · intro v hv
        simp only [List.mem_singleton] at hv
        subst hv
        exact ⟨Or.inl rfl, hb_e₁, hb_e₂⟩
      · intro k hk
        have hk_cases : k = 0 ∨ k = 1 := by simp at hk; omega
        rcases hk_cases with rfl | rfl
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact ⟨Set.disjoint_left.mpr fun z hz ⟨hz1, hz2⟩ =>
            hx₁₂_not_ab (cramer_unique hDetChords hx₁₂_e₁ hx₁₂_e₂ hz1 hz2 ▸ hz),
            chord_transverse_of_left_avoid he₁_1 he₁_2 ha_T hb_T ha_e₁,
            chord_transverse_of_left_avoid he₂_1 he₂_2 ha_T hb_T ha_e₂⟩
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          exact ⟨Set.disjoint_left.mpr fun z hz ⟨hz1, hz2⟩ =>
            hx₁₂_not_bc (cramer_unique hDetChords hx₁₂_e₁ hx₁₂_e₂ hz1 hz2 ▸ hz),
            chord_transverse_of_left_avoid he₁_1 he₁_2 hb_T hc_T hb_e₁,
            chord_transverse_of_left_avoid he₂_1 he₂_2 hb_T hc_T hb_e₂⟩
    refine ⟨hVal_ac, hVal_abc, [], [], a, b, c, rfl, rfl, hD, ?_,
      Or.inr (Or.inr ⟨⟨x₁₂, hx₁₂_int, hx₁₂_e₁, hx₁₂_e₂⟩, hac₁, hac₂⟩)⟩
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp only [List.length_nil]
    exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩

  
  
  
  right
  have peel_ordered : ∀ (f₁ f₂ : (ℝ × ℝ) × (ℝ × ℝ)),
      let F₁ := segment ℝ f₁.1 f₁.2
      let F₂ := segment ℝ f₂.1 f₂.2
      f₁.1 ∉ T2D → f₁.2 ∉ T2D → f₂.1 ∉ T2D → f₂.2 ∉ T2D →
      a ∉ F₁ → b ∉ F₁ → c ∉ F₁ →
      a ∉ F₂ → b ∉ F₂ → c ∉ F₂ →
      det2D (f₁.2 - f₁.1) (f₂.2 - f₂.1) ≠ 0 →
      x₁₂ ∈ F₁ → x₁₂ ∈ F₂ →
      ∀ (t_u1 t_w1 : ℝ),
        t_u1 ∈ Set.Ioo (0 : ℝ) 1 →
        t_w1 ∈ Set.Ioo (0 : ℝ) 1 →
        let u₁ := (1 - t_u1) • a + t_u1 • b
        let w₁ := (1 - t_w1) • b + t_w1 • c
        u₁ ∈ F₁ → w₁ ∈ F₁ → F₁ ∩ T2D = segment ℝ u₁ w₁ →
        ∀ (v₂ : ℝ × ℝ),
          v₂ ∈ F₂ → v₂ ∈ T2D →
          0 < bary2DA a b c v₂ →
          0 < t_u1 * bary2DA a b c v₂ - (1 - t_u1) * bary2DB a b c v₂ →
          ∃ pStar ∈ triInt2D (a, b, c),
            det2D (pStar - a) (c - a) ≠ 0 ∧
            pStar ∉ F₁ ∧ pStar ∉ F₂ ∧
            (∀ p q : ℝ × ℝ, (p, q) ∈ ([(a, pStar), (pStar, c)] : List ((ℝ × ℝ) × (ℝ × ℝ))) →
              ((segment ℝ p q ∩ F₁).Nonempty → det2D (q - p) (f₁.2 - f₁.1) ≠ 0) ∧
              ((segment ℝ p q ∩ F₂).Nonempty → det2D (q - p) (f₂.2 - f₂.1) ≠ 0)) ∧
            Disjoint (F₁ ∩ triHull2D (a, pStar, c)) (F₂ ∩ triHull2D (a, pStar, c)) ∧
            Valid2DSubTriStep a b c f₁ f₂ [a, pStar, c] [a, pStar, b, c] ∧
            Valid2DSubTriStep a b c f₁ f₂ [a, b, c] [a, pStar, b, c] := by
    intro f₁ f₂ F₁ F₂ hf₁_1 hf₁_2 hf₂_1 hf₂_2 ha_f₁ hb_f₁ hc_f₁ ha_f₂ hb_f₂ hc_f₂
      hDetF hx_F₁ hx_F₂ t_u1 t_w1 ⟨htu1_0, htu1_1⟩ ⟨htw1_0, htw1_1⟩
      u₁ w₁ hu₁_F₁ hw₁_F₁ hF₁_seg v₂ hv₂_F₂ hv₂_T hv₂_la hv₂_L

    
    obtain ⟨_, m_c1, hm_c1_pos, hm_c1⟩ :=
      chord_exit_and_side_bounds f₁.1 f₁.2 hf₁_1 hf₁_2 ha_f₁ hb_f₁ hc_f₁ ⟨x₁₂, hx_F₁, hx₁₂_T⟩
    obtain ⟨_, m_c2, hm_c2_pos, hm_c2⟩ :=
      chord_exit_and_side_bounds f₂.1 f₂.2 hf₂_1 hf₂_2 ha_f₂ hb_f₂ hc_f₂ ⟨x₁₂, hx_F₂, hx₁₂_T⟩
    let m_ab := min m_c1 m_c2
    have hm_ab_pos : 0 < m_ab := lt_min hm_c1_pos hm_c2_pos

    
    have hx_uw : x₁₂ ∈ segment ℝ u₁ w₁ := by
      rw [← hF₁_seg]; exact ⟨hx_F₁, hx₁₂_T⟩
    rw [mem_segment_iff_icc] at hx_uw
    rcases hx_uw with ⟨s₁, ⟨hs₁_0, hs₁_1⟩, hx_s1_eq⟩
    have hbary_u1 : bary2DA a b c u₁ = 1 - t_u1 ∧ bary2DB a b c u₁ = t_u1 ∧ bary2DC a b c u₁ = 0 := by
      have h := bary_unique a b c hD (1 - t_u1) t_u1 0 (by ring)
      simpa [u₁] using h
    have hbary_w1 : bary2DA a b c w₁ = 0 ∧ bary2DB a b c w₁ = 1 - t_w1 ∧ bary2DC a b c w₁ = t_w1 := by
      have h := bary_unique a b c hD 0 (1 - t_w1) t_w1 (by ring)
      simpa [w₁] using h
    have hbary_x :
        bary2DA a b c x₁₂ = (1 - s₁) * (1 - t_u1) ∧
        bary2DB a b c x₁₂ = (1 - s₁) * t_u1 + s₁ * (1 - t_w1) ∧
        bary2DC a b c x₁₂ = s₁ * t_w1 := by
      rw [← hx_s1_eq]
      obtain ⟨hA, hB, hC⟩ := bary_affine a b c u₁ w₁ s₁
      rw [hbary_u1.1, hbary_w1.1] at hA
      rw [hbary_u1.2.1, hbary_w1.2.1] at hB
      rw [hbary_u1.2.2, hbary_w1.2.2] at hC
      exact ⟨by linarith only [hA], by linarith only [hB], by linarith only [hC]⟩
    have hs₁_pos : 0 < s₁ := by
      by_contra hle
      have hs0 : s₁ = 0 := by linarith only [hs₁_0, hle]
      have hc0 : bary2DC a b c x₁₂ = 0 := by rw [hbary_x.2.2, hs0]; ring
      linarith only [hlc_x_pos, hc0]
    have hs₁_lt1 : s₁ < 1 := by
      by_contra hge
      have hs1 : s₁ = 1 := by linarith only [hs₁_1, hge]
      have ha0 : bary2DA a b c x₁₂ = 0 := by rw [hbary_x.1, hs1]; ring
      linarith only [hla_x_pos, ha0]

    
    let L_x12 := t_u1 * bary2DA a b c x₁₂ - (1 - t_u1) * bary2DB a b c x₁₂
    have hL_x12_eq : L_x12 = -(s₁ * (1 - t_u1) * (1 - t_w1)) := by
      dsimp [L_x12]; rw [hbary_x.1, hbary_x.2.1]; ring
    have hneg_Lx_pos : 0 < -L_x12 := by
      rw [hL_x12_eq, neg_neg]
      exact mul_pos (mul_pos hs₁_pos (by linarith only [htu1_1])) (by linarith only [htw1_1])
    let L_v2 := t_u1 * bary2DA a b c v₂ - (1 - t_u1) * bary2DB a b c v₂
    let c_pos := L_v2 * bary2DC a b c x₁₂
    have hc_pos : 0 < c_pos := mul_pos hv₂_L hlc_x_pos
    let δ := t_w1 / 8
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith only [htw1_0]
    have hδ_lt : δ < 1 / 8 := by dsimp [δ]; linarith only [htw1_1]
    have hex_ε : ∃ ε : ℝ,
        0 < ε ∧
        ε < (1 - t_u1) / 2 ∧
        ε < (-L_x12) / 2 ∧
        ε < bary2DC a b c x₁₂ / 2 ∧
        ε < c_pos / 2 ∧
        ε < m_ab := by
      let ε_max := min ((1 - t_u1) / 2)
        (min ((-L_x12) / 2) (min (bary2DC a b c x₁₂ / 2) (min (c_pos / 2) m_ab)))
      have hε_max_pos : 0 < ε_max :=
        lt_min (by linarith only [htu1_1]) (lt_min (by linarith only [hneg_Lx_pos])
          (lt_min (by linarith only [hlc_x_pos]) (lt_min (by linarith only [hc_pos]) hm_ab_pos)))
      have hhalf : ε_max / 2 < ε_max := by linarith only [hε_max_pos]
      refine ⟨ε_max / 2, by linarith only [hε_max_pos], ?_, ?_, ?_, ?_, ?_⟩
      · exact lt_of_lt_of_le hhalf (min_le_left _ _)
      · exact lt_of_lt_of_le hhalf (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact lt_of_lt_of_le hhalf
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      · exact lt_of_lt_of_le hhalf (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
      · exact lt_of_lt_of_le hhalf (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    rcases hex_ε with ⟨ε, hε_pos, hε_tu, hε_Lx, hε_lcx, hε_cpos, hε_mab⟩

    obtain ⟨pStar, hpStar_def⟩ :
        ∃ pStar : ℝ × ℝ, pStar = (1 - t_u1 - ε) • a + (t_u1 + (1 - δ) * ε) • b + (δ * ε) • c :=
      ⟨_, rfl⟩
    obtain ⟨hla_p_eq, hlb_p_eq, hlc_p_eq⟩ :=
      bary_unique a b c hD (1 - t_u1 - ε) (t_u1 + (1 - δ) * ε) (δ * ε) (by ring)
    rw [← hpStar_def] at hla_p_eq hlb_p_eq hlc_p_eq
    have hla_p_gt : (1 - t_u1) / 2 < bary2DA a b c pStar := by linarith only [hla_p_eq, hε_tu]
    have hla_p_pos : 0 < bary2DA a b c pStar := by linarith only [hla_p_gt, htu1_1]
    have hlb_p_pos : 0 < bary2DB a b c pStar := by
      have : 0 < (1 - δ) * ε := mul_pos (by linarith only [hδ_lt]) hε_pos
      linarith only [hlb_p_eq, htu1_0, this]
    have hlc_p_pos : 0 < bary2DC a b c pStar := by rw [hlc_p_eq]; exact mul_pos hδ_pos hε_pos
    have hlc_p_lt_ε : bary2DC a b c pStar < ε := by
      rw [hlc_p_eq]
      have : δ * ε < 1 * ε := mul_lt_mul_of_pos_right (by linarith only [hδ_lt]) hε_pos
      linarith only [this]
    have hlc_p_lt_mab : bary2DC a b c pStar < m_ab := lt_trans hlc_p_lt_ε hε_mab
    have hpStar_int : pStar ∈ triInt2D (a, b, c) :=
      (mem_triInt2D_bary a b c pStar hD).mpr ⟨hla_p_pos, hlb_p_pos, hlc_p_pos⟩
    have hpStar_T : pStar ∈ T2D := hpStar_int.1

    
    have hD_apc : det2D (pStar - a) (c - a) ≠ 0 := by
      intro h0
      have : bary2DB a b c pStar = 0 := by simp [bary2DB, h0]
      linarith only [hlb_p_pos, this]
    have hD_pbc : det2D (b - pStar) (c - pStar) ≠ 0 := by
      intro h0
      have : bary2DA a b c pStar = 0 := by simp [bary2DA, h0]
      linarith only [hla_p_pos, this]
    have hD_apb : det2D (pStar - a) (b - a) ≠ 0 := by
      intro h0
      have h0' : det2D (b - a) (pStar - a) = 0 := by unfold det2D at h0 ⊢; linarith only [h0]
      have : bary2DC a b c pStar = 0 := by simp [bary2DC, h0']
      linarith only [hlc_p_pos, this]

    
    obtain ⟨L_tilde, hL_tilde_def⟩ :
        ∃ L_tilde : ℝ × ℝ → ℝ, ∀ z : ℝ × ℝ,
          L_tilde z = bary2DB a b c pStar * bary2DA a b c z - bary2DA a b c pStar * bary2DB a b c z :=
      ⟨_, fun _ => rfl⟩
    have hL_tilde_aff : ∀ (x y : ℝ × ℝ) (t : ℝ),
        L_tilde ((1 - t) • x + t • y) = (1 - t) * L_tilde x + t * L_tilde y := by
      intro x y t
      obtain ⟨hA, hB, _⟩ := bary_affine a b c x y t
      rw [hL_tilde_def, hL_tilde_def, hL_tilde_def, hA, hB]; ring
    have hL_tilde_p : L_tilde pStar = 0 := by rw [hL_tilde_def]; ring
    have hL_tilde_x_neg : L_tilde x₁₂ < 0 := by
      have hid : L_tilde x₁₂ = L_x12 + ε * ((1 - δ) * bary2DA a b c x₁₂ + bary2DB a b c x₁₂) := by
        rw [hL_tilde_def]; dsimp [L_x12]; rw [hla_p_eq, hlb_p_eq]; ring
      have hsum_x := bary_sum a b c x₁₂ hD
      have h1 : (1 - δ) * bary2DA a b c x₁₂ ≤ 1 * bary2DA a b c x₁₂ :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) hla_x_pos.le
      have hcoef_lt1 : (1 - δ) * bary2DA a b c x₁₂ + bary2DB a b c x₁₂ < 1 := by
        linarith only [h1, hsum_x, hlc_x_pos]
      have h2 : ε * ((1 - δ) * bary2DA a b c x₁₂ + bary2DB a b c x₁₂) < ε * 1 :=
        mul_lt_mul_of_pos_left hcoef_lt1 hε_pos
      linarith only [hid, h2, hε_Lx, hneg_Lx_pos]

    
    have hx₁₂_pbc : x₁₂ ∈ triInt2D (pStar, b, c) := by
      let μ_p := bary2DA a b c x₁₂ / bary2DA a b c pStar
      let μ_b := (-L_tilde x₁₂) / bary2DA a b c pStar
      let μ_c := bary2DC a b c x₁₂ - μ_p * bary2DC a b c pStar
      have hμ_p_pos : 0 < μ_p := div_pos hla_x_pos hla_p_pos
      have hμ_p_lt2 : μ_p < 2 := by
        have hla_x_lt : bary2DA a b c x₁₂ < 1 - t_u1 := by
          rw [hbary_x.1]
          have : (1 - s₁) * (1 - t_u1) < 1 * (1 - t_u1) :=
            mul_lt_mul_of_pos_right (by linarith only [hs₁_pos]) (by linarith only [htu1_1])
          linarith only [this]
        exact (div_lt_iff₀ hla_p_pos).mpr (by linarith only [hla_x_lt, hla_p_gt])
      have hμ_b_pos : 0 < μ_b := div_pos (by linarith only [hL_tilde_x_neg]) hla_p_pos
      have hμ_c_pos : 0 < μ_c := by
        dsimp [μ_c]; rw [hlc_p_eq]
        have h1 : μ_p * (δ * ε) < 2 * (δ * ε) :=
          mul_lt_mul_of_pos_right hμ_p_lt2 (mul_pos hδ_pos hε_pos)
        have h2 : δ * ε < (1 / 8 : ℝ) * ε := mul_lt_mul_of_pos_right hδ_lt hε_pos
        linarith only [h1, h2, hε_lcx, hlc_x_pos]
      have hla_p_ne : bary2DA a b c pStar ≠ 0 := ne_of_gt hla_p_pos
      have hμ_sum : μ_p + μ_b + μ_c = 1 := by
        have hsp := bary_sum a b c pStar hD
        have hsx := bary_sum a b c x₁₂ hD
        have hlin : (μ_p + μ_b + μ_c) * bary2DA a b c pStar = 1 * bary2DA a b c pStar := by
          dsimp [μ_p, μ_b, μ_c]
          rw [hL_tilde_def]
          calc (bary2DA a b c x₁₂ / bary2DA a b c pStar +
                -(bary2DB a b c pStar * bary2DA a b c x₁₂ - bary2DA a b c pStar * bary2DB a b c x₁₂) /
                  bary2DA a b c pStar +
                (bary2DC a b c x₁₂ - bary2DA a b c x₁₂ / bary2DA a b c pStar * bary2DC a b c pStar)) *
                bary2DA a b c pStar
              = bary2DA a b c x₁₂ / bary2DA a b c pStar * bary2DA a b c pStar -
                (bary2DB a b c pStar * bary2DA a b c x₁₂ - bary2DA a b c pStar * bary2DB a b c x₁₂) /
                  bary2DA a b c pStar * bary2DA a b c pStar +
                bary2DC a b c x₁₂ * bary2DA a b c pStar -
                (bary2DA a b c x₁₂ / bary2DA a b c pStar * bary2DA a b c pStar) *
                  bary2DC a b c pStar := by ring
            _ = bary2DA a b c x₁₂ -
                (bary2DB a b c pStar * bary2DA a b c x₁₂ - bary2DA a b c pStar * bary2DB a b c x₁₂) +
                bary2DC a b c x₁₂ * bary2DA a b c pStar -
                bary2DA a b c x₁₂ * bary2DC a b c pStar := by
                rw [div_mul_cancel₀ _ hla_p_ne, div_mul_cancel₀ _ hla_p_ne]
            _ = 1 * bary2DA a b c pStar := by
                linear_combination -bary2DA a b c x₁₂ * hsp + bary2DA a b c pStar * hsx
        exact mul_right_cancel₀ hla_p_ne hlin
      have hμ_vec : μ_p • pStar + μ_b • b + μ_c • c = x₁₂ := by
        conv_lhs => rw [← bary_recon a b c pStar hD]
        conv_rhs => rw [← bary_recon a b c x₁₂ hD]
        dsimp [μ_p, μ_b, μ_c]; rw [hL_tilde_def]
        ext <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          field_simp [hla_p_ne] <;>
          ring
      obtain ⟨hb0, hb1, hb2⟩ := bary_unique pStar b c hD_pbc μ_p μ_b μ_c hμ_sum
      rw [hμ_vec] at hb0 hb1 hb2
      exact (mem_triInt2D_bary pStar b c x₁₂ hD_pbc).mpr
        ⟨by linarith only [hb0, hμ_p_pos], by linarith only [hb1, hμ_b_pos], by linarith only [hb2, hμ_c_pos]⟩

    
    have hx₁₂_not_apc : x₁₂ ∉ triHull2D (a, pStar, c) := by
      intro hmem
      rw [mem_triHull2D_iff] at hmem
      rcases hmem with ⟨α, β, γ, hα, _, _, hsum, heq⟩
      have hsp := bary_sum a b c pStar hD
      have hvec : α • a + β • pStar + γ • c =
          (α + β * bary2DA a b c pStar) • a +
          (β * bary2DB a b c pStar) • b +
          (β * bary2DC a b c pStar + γ) • c := by
        conv_lhs => rw [← bary_recon a b c pStar hD]
        ext <;> simp <;> ring
      obtain ⟨hA, hB, _⟩ := bary_unique a b c hD
        (α + β * bary2DA a b c pStar) (β * bary2DB a b c pStar) (β * bary2DC a b c pStar + γ)
        (by linear_combination hsum + β * hsp)
      rw [← hvec, heq] at hA hB
      have hL_nonneg : 0 ≤ L_tilde x₁₂ := by
        rw [hL_tilde_def, hA, hB]
        have hid : bary2DB a b c pStar * (α + β * bary2DA a b c pStar) -
            bary2DA a b c pStar * (β * bary2DB a b c pStar) = α * bary2DB a b c pStar := by ring
        rw [hid]
        exact mul_nonneg hα hlb_p_pos.le
      linarith only [hL_nonneg, hL_tilde_x_neg]

    have hbaryC_apb_le : ∀ z ∈ triHull2D (a, pStar, b),
        z ∈ T2D ∧ bary2DC a b c z ≤ bary2DC a b c pStar := by
      intro z hz
      have hz_T : z ∈ T2D := by
        unfold triHull2D at hz
        refine convexHull_min ?_ hconv_T hz
        intro w hw; rcases hw with rfl | rfl | rfl
        · exact ha_T
        · exact hpStar_T
        · exact hb_T
      rw [mem_triHull2D_iff] at hz
      rcases hz with ⟨α, β, γ, hα, _, hγ, hsum, rfl⟩
      have hsp := bary_sum a b c pStar hD
      have hvec : α • a + β • pStar + γ • b =
          (α + β * bary2DA a b c pStar) • a +
          (β * bary2DB a b c pStar + γ) • b +
          (β * bary2DC a b c pStar) • c := by
        conv_lhs => rw [← bary_recon a b c pStar hD]
        ext <;> simp <;> ring
      have hC := (bary_unique a b c hD
        (α + β * bary2DA a b c pStar) (β * bary2DB a b c pStar + γ) (β * bary2DC a b c pStar)
        (by linear_combination hsum + β * hsp)).2.2
      rw [← hvec] at hC
      have hβ1 : β ≤ 1 := by linarith only [hα, hγ, hsum]
      have hmul := mul_le_mul_of_nonneg_right hβ1 hlc_p_pos.le
      exact ⟨hz_T, by linarith only [hC, hmul]⟩

    have hx₁₂_not_apb : x₁₂ ∉ triHull2D (a, pStar, b) := by
      intro hmem
      have hle := (hbaryC_apb_le x₁₂ hmem).2
      linarith only [hle, hlc_p_lt_ε, hε_lcx, hlc_x_pos]

    
    have mem_openSeg_pc : ∀ {q : ℝ × ℝ},
        L_tilde q = 0 → 0 < bary2DA a b c q → bary2DC a b c pStar < bary2DC a b c q →
        q ∈ openSegment ℝ pStar c := by
      intro q hLq hla_q hlc_lt
      let k := bary2DA a b c q / bary2DA a b c pStar
      have hk_pos : 0 < k := div_pos hla_q hla_p_pos
      have hla_p_ne : bary2DA a b c pStar ≠ 0 := ne_of_gt hla_p_pos
      have hk_la : k * bary2DA a b c pStar = bary2DA a b c q := div_mul_cancel₀ _ hla_p_ne
      have hk_lb : k * bary2DB a b c pStar = bary2DB a b c q := by
        rw [hL_tilde_def] at hLq
        have : bary2DA a b c pStar * (k * bary2DB a b c pStar - bary2DB a b c q) = 0 := by
          linear_combination bary2DB a b c pStar * hk_la + hLq
        have h0 := (mul_eq_zero.mp this).resolve_left hla_p_ne
        linarith only [h0]
      have hsp := bary_sum a b c pStar hD
      have hsq := bary_sum a b c q hD
      have hk_1c : k * (1 - bary2DC a b c pStar) = 1 - bary2DC a b c q := by
        linear_combination -k * hsp + hsq + hk_la + hk_lb
      have h1_lcp : 0 < 1 - bary2DC a b c pStar := by linarith only [hsp, hla_p_pos, hlb_p_pos]
      have hk_lt1 : k < 1 := by
        by_contra hge
        have hle := mul_le_mul_of_nonneg_right (show 1 ≤ k by linarith only [hge]) h1_lcp.le
        linarith only [hle, hk_1c, hlc_lt]
      rw [mem_openSegment_iff_ioo]
      refine ⟨1 - k, ⟨by linarith only [hk_lt1], by linarith only [hk_pos]⟩, ?_⟩
      conv_lhs => rw [← bary_recon a b c pStar hD]
      conv_rhs => rw [← bary_recon a b c q hD]
      have hkc : (1 - (1 - k)) * bary2DC a b c pStar + (1 - k) = bary2DC a b c q := by
        linear_combination -hk_1c
      have hka : (1 - (1 - k)) * bary2DA a b c pStar = bary2DA a b c q := by
        linear_combination hk_la
      have hkb : (1 - (1 - k)) * bary2DB a b c pStar = bary2DB a b c q := by
        linear_combination hk_lb
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        calc (1 - (1 - k)) * (bary2DA a b c pStar * a.1 + bary2DB a b c pStar * b.1 +
              bary2DC a b c pStar * c.1) + (1 - k) * c.1
            = ((1 - (1 - k)) * bary2DA a b c pStar) * a.1 +
              ((1 - (1 - k)) * bary2DB a b c pStar) * b.1 +
              ((1 - (1 - k)) * bary2DC a b c pStar + (1 - k)) * c.1 := by ring
          _ = bary2DA a b c q * a.1 + bary2DB a b c q * b.1 + bary2DC a b c q * c.1 := by
              rw [hka, hkb, hkc]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc (1 - (1 - k)) * (bary2DA a b c pStar * a.2 + bary2DB a b c pStar * b.2 +
              bary2DC a b c pStar * c.2) + (1 - k) * c.2
            = ((1 - (1 - k)) * bary2DA a b c pStar) * a.2 +
              ((1 - (1 - k)) * bary2DB a b c pStar) * b.2 +
              ((1 - (1 - k)) * bary2DC a b c pStar + (1 - k)) * c.2 := by ring
          _ = bary2DA a b c q * a.2 + bary2DB a b c q * b.2 + bary2DC a b c q * c.2 := by
              rw [hka, hkb, hkc]

    have pStar_not_mem_of_root : ∀ {p₀ p₁ z_pos z_neg q : ℝ × ℝ},
        z_pos ∈ segment ℝ p₀ p₁ → z_neg ∈ segment ℝ p₀ p₁ → q ∈ segment ℝ p₀ p₁ →
        0 < L_tilde z_pos → L_tilde z_neg < 0 →
        L_tilde q = 0 → bary2DC a b c pStar < bary2DC a b c q →
        pStar ∉ segment ℝ p₀ p₁ := by
      intro p₀ p₁ z_pos z_neg q hpos hneg hq hL_pos hL_neg hL_q hlc_lt hp_mem
      rw [mem_segment_iff_icc] at hpos hneg hq hp_mem
      rcases hpos with ⟨t_pos, _, rfl⟩
      rcases hneg with ⟨t_neg, _, rfl⟩
      rcases hq with ⟨t_q, _, hq_eq⟩
      rcases hp_mem with ⟨t_p, _, hp_eq⟩
      have e_pos := hL_tilde_aff p₀ p₁ t_pos
      have e_neg := hL_tilde_aff p₀ p₁ t_neg
      have e_q := hL_tilde_aff p₀ p₁ t_q
      have e_p := hL_tilde_aff p₀ p₁ t_p
      rw [hq_eq, hL_q] at e_q
      rw [hp_eq, hL_tilde_p] at e_p
      have hslope_ne : L_tilde p₁ - L_tilde p₀ ≠ 0 := by
        intro h0
        have heq1 : L_tilde p₁ = L_tilde p₀ := by linarith only [h0]
        rw [heq1] at e_pos e_neg
        have ep1 : L_tilde ((1 - t_pos) • p₀ + t_pos • p₁) = L_tilde p₀ := by linear_combination e_pos
        have en1 : L_tilde ((1 - t_neg) • p₀ + t_neg • p₁) = L_tilde p₀ := by linear_combination e_neg
        linarith only [ep1, en1, hL_pos, hL_neg]
      have hdiff0 : (t_q - t_p) * (L_tilde p₁ - L_tilde p₀) = 0 := by
        linear_combination -e_q + e_p
      have ht_eq : t_q = t_p := by
        have h0 := (mul_eq_zero.mp hdiff0).resolve_right hslope_ne
        linarith only [h0]
      have hqp : q = pStar := by rw [← hq_eq, ← hp_eq, ht_eq]
      rw [hqp] at hlc_lt
      exact lt_irrefl _ hlc_lt

    
    have hF₁_cross_and_avoid : (F₁ ∩ openSegment ℝ pStar c).Nonempty ∧ pStar ∉ F₁ := by
      have hL_u1_eq : L_tilde u₁ = ε * (1 - δ * (1 - t_u1)) := by
        rw [hL_tilde_def, hbary_u1.1, hbary_u1.2.1, hla_p_eq, hlb_p_eq]; ring
      have hL_u1_gt : (7 / 8 : ℝ) * ε < L_tilde u₁ := by
        rw [hL_u1_eq]
        have h1 : δ * (1 - t_u1) < δ * 1 := mul_lt_mul_of_pos_left (by linarith only [htu1_0]) hδ_pos
        have h2 : (7 / 8 : ℝ) < 1 - δ * (1 - t_u1) := by linarith only [h1, hδ_lt]
        have h3 := mul_lt_mul_of_pos_left h2 hε_pos
        linarith only [h3]
      have hL_u1_pos : 0 < L_tilde u₁ := by linarith only [hL_u1_gt, hε_pos]
      have hL_w1_neg : L_tilde w₁ < 0 := by
        have heq : L_tilde w₁ = -(bary2DA a b c pStar * (1 - t_w1)) := by
          rw [hL_tilde_def, hbary_w1.1, hbary_w1.2.1]; ring
        rw [heq]
        have := mul_pos hla_p_pos (show 0 < 1 - t_w1 by linarith only [htw1_1])
        linarith only [this]
      have hL_uw_pos : 0 < L_tilde u₁ - L_tilde w₁ := by linarith only [hL_u1_pos, hL_w1_neg]
      have hL_uw_lt1 : L_tilde u₁ - L_tilde w₁ < 1 := by
        have hsp := bary_sum a b c pStar hD
        have hexp : L_tilde u₁ - L_tilde w₁ =
            bary2DB a b c pStar * (1 - t_u1) - bary2DA a b c pStar * t_u1 +
              bary2DA a b c pStar * (1 - t_w1) := by
          rw [hL_tilde_def, hL_tilde_def, hbary_u1.1, hbary_u1.2.1, hbary_w1.1, hbary_w1.2.1]; ring
        have h1 : bary2DB a b c pStar * (1 - t_u1) < bary2DB a b c pStar * 1 :=
          mul_lt_mul_of_pos_left (by linarith only [htu1_0]) hlb_p_pos
        have h2 : 0 < bary2DA a b c pStar * t_u1 := mul_pos hla_p_pos htu1_0
        have h3 : bary2DA a b c pStar * (1 - t_w1) < bary2DA a b c pStar * 1 :=
          mul_lt_mul_of_pos_left (by linarith only [htw1_0]) hla_p_pos
        rw [hexp]; linarith only [hsp, hlc_p_pos, h1, h2, h3]
      let r₁ := L_tilde u₁ / (L_tilde u₁ - L_tilde w₁)
      have hr₁_pos : 0 < r₁ := div_pos hL_u1_pos hL_uw_pos
      have hr₁_lt1 : r₁ < 1 := (div_lt_one hL_uw_pos).mpr (by linarith only [hL_w1_neg])
      have hr₁_gt : (7 / 8 : ℝ) * ε < r₁ := by
        refine (lt_div_iff₀ hL_uw_pos).mpr ?_
        have := mul_lt_mul_of_pos_left hL_uw_lt1 (show 0 < (7 / 8 : ℝ) * ε by linarith only [hε_pos])
        linarith only [this, hL_u1_gt]
      let q₁ := (1 - r₁) • u₁ + r₁ • w₁
      have hq₁_F₁ : q₁ ∈ F₁ :=
        (convex_segment f₁.1 f₁.2) hu₁_F₁ hw₁_F₁ (by linarith only [hr₁_lt1]) hr₁_pos.le (by ring)
      have hL_q₁ : L_tilde q₁ = 0 := by
        dsimp [q₁]; rw [hL_tilde_aff]; dsimp [r₁]; field_simp [ne_of_gt hL_uw_pos]; ring
      have hla_q₁ : 0 < bary2DA a b c q₁ := by
        dsimp [q₁]; rw [(bary_affine a b c u₁ w₁ r₁).1, hbary_u1.1, hbary_w1.1, mul_zero, add_zero]
        exact mul_pos (by linarith only [hr₁_lt1]) (by linarith only [htu1_1])
      have hlc_q₁_gt : bary2DC a b c pStar < bary2DC a b c q₁ := by
        have hc1 : bary2DC a b c q₁ = r₁ * t_w1 := by
          dsimp [q₁]; rw [(bary_affine a b c u₁ w₁ r₁).2.2, hbary_u1.2.2, hbary_w1.2.2]; ring
        rw [hc1, hlc_p_eq]
        have htw_δ : t_w1 = 8 * δ := by dsimp [δ]; ring
        rw [htw_δ]
        have hmul := mul_lt_mul_of_pos_right hr₁_gt (show 0 < 8 * δ by linarith only [hδ_pos])
        have hid : (7 / 8 : ℝ) * ε * (8 * δ) = 7 * (δ * ε) := by ring
        have hpos_δε : 0 < δ * ε := mul_pos hδ_pos hε_pos
        linarith only [hmul, hid, hpos_δε]
      exact ⟨⟨q₁, hq₁_F₁, mem_openSeg_pc hL_q₁ hla_q₁ hlc_q₁_gt⟩,
        pStar_not_mem_of_root hu₁_F₁ hw₁_F₁ hq₁_F₁ hL_u1_pos hL_w1_neg hL_q₁ hlc_q₁_gt⟩
    obtain ⟨hF₁_pc, hpStar_not_F₁⟩ := hF₁_cross_and_avoid

    
    have hF₂_cross_and_avoid : (F₂ ∩ openSegment ℝ pStar c).Nonempty ∧ pStar ∉ F₂ := by
      obtain ⟨hla_v2_nn, hlb_v2_nn, hlc_v2_nn⟩ := (mem_triHull2D_bary a b c v₂ hD).mp hv₂_T
      have hsv2 := bary_sum a b c v₂ hD
      have hsx := bary_sum a b c x₁₂ hD
      have hsp := bary_sum a b c pStar hD
      have hL_v2_ge : L_v2 ≤ L_tilde v₂ := by
        have hid : L_tilde v₂ = L_v2 + ε * ((1 - δ) * bary2DA a b c v₂ + bary2DB a b c v₂) := by
          rw [hL_tilde_def]; dsimp [L_v2]; rw [hla_p_eq, hlb_p_eq]; ring
        have hnn : 0 ≤ ε * ((1 - δ) * bary2DA a b c v₂ + bary2DB a b c v₂) :=
          mul_nonneg hε_pos.le (add_nonneg (mul_nonneg (by linarith only [hδ_lt]) hla_v2_nn) hlb_v2_nn)
        linarith only [hid, hnn]
      have hL_v2_pos : 0 < L_tilde v₂ := lt_of_lt_of_le hv₂_L hL_v2_ge
      have hL_vx_pos : 0 < L_tilde v₂ - L_tilde x₁₂ := by linarith only [hL_v2_pos, hL_tilde_x_neg]
      have hL_vx_lt1 : L_tilde v₂ - L_tilde x₁₂ < 1 := by
        have hexp : L_tilde v₂ - L_tilde x₁₂ =
            bary2DB a b c pStar * (bary2DA a b c v₂ - bary2DA a b c x₁₂) +
            bary2DA a b c pStar * (bary2DB a b c x₁₂ - bary2DB a b c v₂) := by
          rw [hL_tilde_def, hL_tilde_def]; ring
        have h1 : bary2DA a b c v₂ - bary2DA a b c x₁₂ < 1 := by
          linarith only [hsv2, hlb_v2_nn, hlc_v2_nn, hla_x_pos]
        have h2 : bary2DB a b c x₁₂ - bary2DB a b c v₂ < 1 := by
          linarith only [hsx, hla_x_pos, hlc_x_pos, hlb_v2_nn]
        have h3 := mul_lt_mul_of_pos_left h1 hlb_p_pos
        have h4 := mul_lt_mul_of_pos_left h2 hla_p_pos
        rw [hexp]; linarith only [hsp, hlc_p_pos, h3, h4]
      let r₂ := L_tilde v₂ / (L_tilde v₂ - L_tilde x₁₂)
      have hr₂_pos : 0 < r₂ := div_pos hL_v2_pos hL_vx_pos
      have hr₂_lt1 : r₂ < 1 := (div_lt_one hL_vx_pos).mpr (by linarith only [hL_tilde_x_neg])
      have hr₂_gt : L_v2 < r₂ := by
        refine (lt_div_iff₀ hL_vx_pos).mpr ?_
        have := mul_lt_mul_of_pos_left hL_vx_lt1 hv₂_L
        linarith only [this, hL_v2_ge]
      let q₂ := (1 - r₂) • v₂ + r₂ • x₁₂
      have hq₂_F₂ : q₂ ∈ F₂ :=
        (convex_segment f₂.1 f₂.2) hv₂_F₂ hx_F₂ (by linarith only [hr₂_lt1]) hr₂_pos.le (by ring)
      have hL_q₂ : L_tilde q₂ = 0 := by
        dsimp [q₂]; rw [hL_tilde_aff]; dsimp [r₂]; field_simp [ne_of_gt hL_vx_pos]; ring
      have hla_q₂ : 0 < bary2DA a b c q₂ := by
        dsimp [q₂]; rw [(bary_affine a b c v₂ x₁₂ r₂).1]
        exact add_pos (mul_pos (by linarith only [hr₂_lt1]) hv₂_la) (mul_pos hr₂_pos hla_x_pos)
      have hlc_q₂_gt : bary2DC a b c pStar < bary2DC a b c q₂ := by
        dsimp [q₂]; rw [(bary_affine a b c v₂ x₁₂ r₂).2.2]
        have h1 : 0 ≤ (1 - r₂) * bary2DC a b c v₂ :=
          mul_nonneg (by linarith only [hr₂_lt1]) hlc_v2_nn
        have h2 : c_pos < r₂ * bary2DC a b c x₁₂ :=
          mul_lt_mul_of_pos_right hr₂_gt hlc_x_pos
        linarith only [h1, h2, hε_cpos, hlc_p_lt_ε, hε_pos]
      exact ⟨⟨q₂, hq₂_F₂, mem_openSeg_pc hL_q₂ hla_q₂ hlc_q₂_gt⟩,
        pStar_not_mem_of_root hv₂_F₂ hx_F₂ hq₂_F₂ hL_v2_pos hL_tilde_x_neg hL_q₂ hlc_q₂_gt⟩
    obtain ⟨hF₂_pc, hpStar_not_F₂⟩ := hF₂_cross_and_avoid

    
    have hx₁₂_not_ap : x₁₂ ∉ segment ℝ a pStar := fun h =>
      hx₁₂_not_apc ((convex_convexHull ℝ ({a, pStar, c} : Set (ℝ × ℝ))).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) h)
    have hx₁₂_not_pc : x₁₂ ∉ segment ℝ pStar c := fun h =>
      hx₁₂_not_apc ((convex_convexHull ℝ ({a, pStar, c} : Set (ℝ × ℝ))).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) h)
    have hx₁₂_not_pb : x₁₂ ∉ segment ℝ pStar b := fun h =>
      hx₁₂_not_apb ((convex_convexHull ℝ ({a, pStar, b} : Set (ℝ × ℝ))).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) h)

    have hSimp_apbc : SegmentSimpleChain2D [a, pStar, b, c] := by
      obtain ⟨hap, hpb, hinter_apb⟩ := adj_seg_inter a pStar b hD_apb
      obtain ⟨_, hbc, hinter_pbc⟩ := adj_seg_inter pStar b c hD_pbc
      refine ⟨by simp, ?_, ?_⟩
      · intro k hk
        have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
        rcases hk_cases with rfl | rfl | rfl
        · simpa using hap
        · simpa using hpb
        · simpa using hbc
      · intro k j hk hj
        have hk3 : k < 3 := by simp at hk; omega
        have hj3 : j < 3 := by simp at hj; omega
        refine ⟨?_, ?_⟩
        · intro hkj
          have hcases : (k = 0 ∧ j = 1) ∨ (k = 1 ∧ j = 2) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa using hinter_apb
          · simpa using hinter_pbc
        · intro hkj
          have hk0 : k = 0 := by omega
          have hj2 : j = 2 := by omega
          subst hk0; subst hj2
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          refine Set.disjoint_left.mpr fun z hz1 hz2 => ?_
          rw [mem_segment_iff_icc] at hz1 hz2
          rcases hz1 with ⟨t₁, ⟨ht₁_0, ht₁_1⟩, rfl⟩
          rcases hz2 with ⟨t₂, _, heq2⟩
          have ha1 := (bary_affine a b c a pStar t₁).1
          rw [hbary_a.1] at ha1
          have ha2 := (bary_affine a b c b c t₂).1
          rw [hbary_b.1, hbary_c.1, heq2] at ha2
          by_cases ht10 : t₁ = 0
          · subst ht10; linarith only [ha1, ha2]
          · have ht1_pos : 0 < t₁ := lt_of_le_of_ne ht₁_0 (Ne.symm ht10)
            have hmul := mul_pos ht1_pos hla_p_pos
            have h1t : 0 ≤ (1 - t₁) * 1 := by linarith only [ht₁_1]
            linarith only [ha1, ha2, hmul, h1t]

    have edge_valid_F : ∀ {p q : ℝ × ℝ},
        p ∈ T2D → q ∈ T2D → p ∉ F₁ → p ∉ F₂ → x₁₂ ∉ segment ℝ p q →
        Disjoint (segment ℝ p q) (F₁ ∩ F₂) ∧
        ((segment ℝ p q ∩ F₁).Nonempty → det2D (q - p) (f₁.2 - f₁.1) ≠ 0) ∧
        ((segment ℝ p q ∩ F₂).Nonempty → det2D (q - p) (f₂.2 - f₂.1) ≠ 0) := by
      intro p q hp_T hq_T hp_f1 hp_f2 hx_not
      exact ⟨Set.disjoint_left.mpr fun z hz ⟨hz1, hz2⟩ =>
        hx_not (cramer_unique hDetF hx_F₁ hx_F₂ hz1 hz2 ▸ hz),
        chord_transverse_of_left_avoid hf₁_1 hf₁_2 hp_T hq_T hp_f1,
        chord_transverse_of_left_avoid hf₂_1 hf₂_2 hp_T hq_T hp_f2⟩

    have hVal_abc_F : Valid2DChain a b c f₁ f₂ [a, b, c] := by
      refine ⟨simple_chain3 a b c hD, ⟨[b], rfl, ?_⟩, ?_⟩
      · intro v hv; simp only [List.mem_singleton] at hv; subst hv
        exact ⟨Or.inl rfl, hb_f₁, hb_f₂⟩
      · intro k hk
        have hk_cases : k = 0 ∨ k = 1 := by simp at hk; omega
        rcases hk_cases with rfl | rfl
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact edge_valid_F ha_T hb_T ha_f₁ ha_f₂ hx₁₂_not_ab
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          exact edge_valid_F hb_T hc_T hb_f₁ hb_f₂ hx₁₂_not_bc

    have hVal_apc_F : Valid2DChain a b c f₁ f₂ [a, pStar, c] := by
      refine ⟨simple_chain3 a pStar c hD_apc, ⟨[pStar], rfl, ?_⟩, ?_⟩
      · intro v hv; simp only [List.mem_singleton] at hv; subst hv
        exact ⟨Or.inr hpStar_int, hpStar_not_F₁, hpStar_not_F₂⟩
      · intro k hk
        have hk_cases : k = 0 ∨ k = 1 := by simp at hk; omega
        rcases hk_cases with rfl | rfl
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact edge_valid_F ha_T hpStar_T ha_f₁ ha_f₂ hx₁₂_not_ap
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          exact edge_valid_F hpStar_T hc_T hpStar_not_F₁ hpStar_not_F₂ hx₁₂_not_pc

    have hVal_apbc_F : Valid2DChain a b c f₁ f₂ [a, pStar, b, c] := by
      refine ⟨hSimp_apbc, ⟨[pStar, b], rfl, ?_⟩, ?_⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨Or.inr hpStar_int, hpStar_not_F₁, hpStar_not_F₂⟩
        · exact ⟨Or.inl rfl, hb_f₁, hb_f₂⟩
      · intro k hk
        have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
        rcases hk_cases with rfl | rfl | rfl
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact edge_valid_F ha_T hpStar_T ha_f₁ ha_f₂ hx₁₂_not_ap
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          exact edge_valid_F hpStar_T hb_T hpStar_not_F₁ hpStar_not_F₂ hx₁₂_not_pb
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          exact edge_valid_F hb_T hc_T hb_f₁ hb_f₂ hx₁₂_not_bc

    
    have hStep_pbc : Valid2DSubTriStep a b c f₁ f₂ [a, pStar, c] [a, pStar, b, c] := by
      refine ⟨hVal_apc_F, hVal_apbc_F, [a], [], pStar, b, c, rfl, rfl, hD_pbc, ?_,
        Or.inr (Or.inr ⟨⟨x₁₂, hx₁₂_pbc, hx_F₁, hx_F₂⟩, hF₁_pc, hF₂_pc⟩)⟩
      intro k hk
      simp only [List.length_singleton]
      have hk_cases : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases hk_cases with rfl | rfl
      · refine ⟨fun _ => ?_, fun h => by omega, fun h => by omega, fun h => by omega⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        apply Set.Subset.antisymm
        · rintro z ⟨hz_seg, hz_tri⟩
          rw [mem_segment_iff_icc] at hz_seg
          rcases hz_seg with ⟨t, ⟨ht0, ht1⟩, hz_t_eq⟩
          rw [mem_triHull2D_iff] at hz_tri
          rcases hz_tri with ⟨u, v, w, hu, hv, hw, huvw, hz_uvw_eq⟩
          have ha_t : bary2DA a b c z = (1 - t) + t * bary2DA a b c pStar := by
            rw [← hz_t_eq, (bary_affine a b c a pStar t).1, hbary_a.1]; ring
          have hsp := bary_sum a b c pStar hD
          have hvec : u • pStar + v • b + w • c =
              (u * bary2DA a b c pStar) • a +
              (u * bary2DB a b c pStar + v) • b +
              (u * bary2DC a b c pStar + w) • c := by
            conv_lhs => rw [← bary_recon a b c pStar hD]
            ext <;> simp <;> ring
          have ha_u : bary2DA a b c z = u * bary2DA a b c pStar := by
            have hA := (bary_unique a b c hD
              (u * bary2DA a b c pStar) (u * bary2DB a b c pStar + v) (u * bary2DC a b c pStar + w)
              (by linear_combination huvw + u * hsp)).1
            rw [← hvec, hz_uvw_eq] at hA
            exact hA
          have ht_eq1 : t = 1 := by
            by_contra ht_ne
            have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_ne
            have hu1 : u ≤ 1 := by linarith only [hv, hw, huvw]
            have hulap := mul_le_mul_of_nonneg_right hu1 hla_p_pos.le
            have hlap1 : bary2DA a b c pStar < 1 := by linarith only [hsp, hlb_p_pos, hlc_p_pos]
            have hlt_t := mul_lt_mul_of_pos_left hlap1 (show 0 < 1 - t by linarith only [ht_lt1])
            linarith only [ha_t, ha_u, hulap, hlt_t]
          rw [Set.mem_singleton_iff, ← hz_t_eq, ht_eq1]
          simp
        · rintro z rfl
          exact ⟨right_mem_segment ℝ a z, subset_convexHull ℝ _ (by simp)⟩
      · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩

    
    have hStep_abp : Valid2DSubTriStep a b c f₁ f₂ [a, b, c] [a, pStar, b, c] := by
      have hF₁_ab : (F₁ ∩ triHull2D (a, pStar, b)).Nonempty →
          (F₁ ∩ openSegment ℝ a b).Nonempty := by
        rintro ⟨z, hz_F₁, hz_apb⟩
        obtain ⟨hz_T, hzc_le⟩ := hbaryC_apb_le z hz_apb
        by_contra hnot
        have hge := hm_c1 hnot z ⟨hz_F₁, hz_T⟩
        have : m_ab ≤ m_c1 := min_le_left _ _
        linarith
      have hF₂_ab : (F₂ ∩ triHull2D (a, pStar, b)).Nonempty →
          (F₂ ∩ openSegment ℝ a b).Nonempty := by
        rintro ⟨z, hz_F₂, hz_apb⟩
        obtain ⟨hz_T, hzc_le⟩ := hbaryC_apb_le z hz_apb
        by_contra hnot
        have hge := hm_c2 hnot z ⟨hz_F₂, hz_T⟩
        have : m_ab ≤ m_c2 := min_le_right _ _
        linarith
      have hDisj_apb : Disjoint (F₁ ∩ triHull2D (a, pStar, b)) (F₂ ∩ triHull2D (a, pStar, b)) :=
        Set.disjoint_left.mpr fun z ⟨hz1, hzt⟩ ⟨hz2, _⟩ =>
          hx₁₂_not_apb (cramer_unique hDetF hx_F₁ hx_F₂ hz1 hz2 ▸ hzt)
      refine ⟨hVal_abc_F, hVal_apbc_F, [], [c], a, pStar, b, rfl, rfl, hD_apb, ?_,
        Or.inr (Or.inl ⟨hF₁_ab, hF₂_ab, hDisj_apb⟩)⟩
      intro k hk
      simp only [List.length_nil, zero_add]
      have hk_cases : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases hk_cases with rfl | rfl
      · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
      · refine ⟨fun h => by omega, fun _ => ?_, fun h => by omega, fun h => by omega⟩
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        apply Set.Subset.antisymm
        · rintro z ⟨hz_seg, hz_tri⟩
          rw [mem_segment_iff_icc] at hz_seg
          rcases hz_seg with ⟨t, _, hz_t_eq⟩
          rw [mem_triHull2D_iff] at hz_tri
          rcases hz_tri with ⟨u, v, w, hu, hv, hw, huvw, hz_uvw_eq⟩
          have ha0 : bary2DA a b c z = 0 := by
            rw [← hz_t_eq, (bary_affine a b c b c t).1, hbary_b.1, hbary_c.1]; ring
          have hsp := bary_sum a b c pStar hD
          have hvec : u • a + v • pStar + w • b =
              (u + v * bary2DA a b c pStar) • a +
              (v * bary2DB a b c pStar + w) • b +
              (v * bary2DC a b c pStar) • c := by
            conv_lhs => rw [← bary_recon a b c pStar hD]
            ext <;> simp <;> ring
          have ha_uv : bary2DA a b c z = u + v * bary2DA a b c pStar := by
            have hA := (bary_unique a b c hD
              (u + v * bary2DA a b c pStar) (v * bary2DB a b c pStar + w) (v * bary2DC a b c pStar)
              (by linear_combination huvw + v * hsp)).1
            rw [← hvec, hz_uvw_eq] at hA
            exact hA
          have hvla_nn : 0 ≤ v * bary2DA a b c pStar := mul_nonneg hv hla_p_pos.le
          have hu0 : u = 0 := by linarith only [ha0, ha_uv, hu, hvla_nn]
          have hvla0 : v * bary2DA a b c pStar = 0 := by linarith only [ha0, ha_uv, hu0]
          have hv0 : v = 0 := (mul_eq_zero.mp hvla0).resolve_right (ne_of_gt hla_p_pos)
          have hw1 : w = 1 := by linarith only [huvw, hu0, hv0]
          rw [Set.mem_singleton_iff, ← hz_uvw_eq, hu0, hv0, hw1]
          simp
        · rintro z rfl
          exact ⟨left_mem_segment ℝ z c, subset_convexHull ℝ _ (by simp)⟩

    
    refine ⟨pStar, hpStar_int, hD_apc, hpStar_not_F₁, hpStar_not_F₂, ?_,
      Set.disjoint_left.mpr (fun z ⟨hz1, hzt⟩ ⟨hz2, _⟩ =>
        hx₁₂_not_apc (cramer_unique hDetF hx_F₁ hx_F₂ hz1 hz2 ▸ hzt)),
      hStep_pbc, hStep_abp⟩
    intro p q hpq
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨chord_transverse_of_left_avoid hf₁_1 hf₁_2 ha_T hpStar_T ha_f₁,
             chord_transverse_of_left_avoid hf₂_1 hf₂_2 ha_T hpStar_T ha_f₂⟩
    · exact ⟨chord_transverse_of_left_avoid hf₁_1 hf₁_2 hpStar_T hc_T hpStar_not_F₁,
             chord_transverse_of_left_avoid hf₂_1 hf₂_2 hpStar_T hc_T hpStar_not_F₂⟩

  
  
  
  have swap_chain : ∀ {ch : List (ℝ × ℝ)},
      Valid2DChain a b c e₂ e₁ ch → Valid2DChain a b c e₁ e₂ ch := by
    intro ch ⟨hSimp, ⟨mid, hch, hmid⟩, hEdges⟩
    refine ⟨hSimp, ⟨mid, hch, fun v hv => ?_⟩, fun k hk => ?_⟩
    · obtain ⟨hvb, hv2, hv1⟩ := hmid v hv
      exact ⟨hvb, hv1, hv2⟩
    · obtain ⟨hDisj, ht2, ht1⟩ := hEdges k hk
      rw [Set.inter_comm] at hDisj
      exact ⟨hDisj, ht1, ht2⟩

  have swap_step : ∀ {ch₁ ch₂ : List (ℝ × ℝ)},
      Valid2DSubTriStep a b c e₂ e₁ ch₁ ch₂ → Valid2DSubTriStep a b c e₁ e₂ ch₁ ch₂ := by
    intro ch₁ ch₂ ⟨hC1, hC2, pre, suf, pA, pB, pC, h1, h2, hDp, hBdry, hDisj3⟩
    refine ⟨swap_chain hC1, swap_chain hC2, pre, suf, pA, pB, pC, h1, h2, hDp, hBdry, ?_⟩
    rcases hDisj3 with hd1 | ⟨he2, he1, hdisj⟩ | ⟨⟨x', hx'_int, hx'_2, hx'_1⟩, hac2, hac1⟩
    · exact Or.inl (fun hne1 hne2 => hd1 hne2 hne1)
    · exact Or.inr (Or.inl ⟨he1, he2, hdisj.symm⟩)
    · exact Or.inr (Or.inr ⟨⟨x', hx'_int, hx'_1, hx'_2⟩, hac1, hac2⟩)

  have swap_peel :
      (∃ pStar ∈ triInt2D (a, b, c),
        det2D (pStar - a) (c - a) ≠ 0 ∧
        pStar ∉ segment ℝ e₂.1 e₂.2 ∧ pStar ∉ segment ℝ e₁.1 e₁.2 ∧
        (∀ p q : ℝ × ℝ, (p, q) ∈ ([(a, pStar), (pStar, c)] : List ((ℝ × ℝ) × (ℝ × ℝ))) →
          ((segment ℝ p q ∩ segment ℝ e₂.1 e₂.2).Nonempty → det2D (q - p) (e₂.2 - e₂.1) ≠ 0) ∧
          ((segment ℝ p q ∩ segment ℝ e₁.1 e₁.2).Nonempty → det2D (q - p) (e₁.2 - e₁.1) ≠ 0)) ∧
        Disjoint (segment ℝ e₂.1 e₂.2 ∩ triHull2D (a, pStar, c))
          (segment ℝ e₁.1 e₁.2 ∩ triHull2D (a, pStar, c)) ∧
        Valid2DSubTriStep a b c e₂ e₁ [a, pStar, c] [a, pStar, b, c] ∧
        Valid2DSubTriStep a b c e₂ e₁ [a, b, c] [a, pStar, b, c]) →
      ∃ pStar ∈ triInt2D (a, b, c),
        det2D (pStar - a) (c - a) ≠ 0 ∧
        pStar ∉ segment ℝ e₁.1 e₁.2 ∧ pStar ∉ segment ℝ e₂.1 e₂.2 ∧
        (∀ p q : ℝ × ℝ, (p, q) ∈ ([(a, pStar), (pStar, c)] : List ((ℝ × ℝ) × (ℝ × ℝ))) →
          ((segment ℝ p q ∩ segment ℝ e₁.1 e₁.2).Nonempty → det2D (q - p) (e₁.2 - e₁.1) ≠ 0) ∧
          ((segment ℝ p q ∩ segment ℝ e₂.1 e₂.2).Nonempty → det2D (q - p) (e₂.2 - e₂.1) ≠ 0)) ∧
        Disjoint (segment ℝ e₁.1 e₁.2 ∩ triHull2D (a, pStar, c))
          (segment ℝ e₂.1 e₂.2 ∩ triHull2D (a, pStar, c)) ∧
        Valid2DSubTriStep a b c e₁ e₂ [a, pStar, c] [a, pStar, b, c] ∧
        Valid2DSubTriStep a b c e₁ e₂ [a, b, c] [a, pStar, b, c] := by
    rintro ⟨pStar, hpInt, hDp, hp2, hp1, hTr, hDisj, hS1, hS2⟩
    exact ⟨pStar, hpInt, hDp, hp1, hp2, fun p q hpq => (hTr p q hpq).symm,
      hDisj.symm, swap_step hS1, swap_step hS2⟩

  have hDetChords_symm : det2D (e₂.2 - e₂.1) (e₁.2 - e₁.1) ≠ 0 := by
    intro h0; apply hDetChords; unfold det2D at h0 ⊢; linarith

  obtain ⟨hmiss1, _⟩ :=
    chord_exit_and_side_bounds e₁.1 e₁.2 he₁_1 he₁_2 ha_e₁ hb_e₁ hc_e₁ ⟨x₁₂, hx₁₂_e₁, hx₁₂_T⟩
  obtain ⟨hmiss2, _⟩ :=
    chord_exit_and_side_bounds e₂.1 e₂.2 he₂_1 he₂_2 ha_e₂ hb_e₂ hc_e₂ ⟨x₁₂, hx₁₂_e₂, hx₁₂_T⟩

  by_cases hac1 : (segment ℝ e₁.1 e₁.2 ∩ openSegment ℝ a c).Nonempty
  · 
    have hac2_not : ¬ (segment ℝ e₂.1 e₂.2 ∩ openSegment ℝ a c).Nonempty :=
      fun hac2 => hBothAC ⟨hac1, hac2⟩
    rcases hac1 with ⟨v₁, hv₁_e₁, hv₁_ac⟩
    obtain ⟨t_u2, htu2, t_w2, htw2, hu₂_e₂, _, hw₂_e₂, _, hE₂_seg⟩ := hmiss2 hac2_not
    have hv₁_T : v₁ ∈ T2D :=
      hconv_T.segment_subset ha_T hc_T (openSegment_subset_segment ℝ a c hv₁_ac)
    obtain ⟨hla_v1, hlb_v1, _⟩ := (mem_openSegment_ac_bary a b c v₁ hD).mp hv₁_ac
    have hL_v1 : 0 < t_u2 * bary2DA a b c v₁ - (1 - t_u2) * bary2DB a b c v₁ := by
      rw [hlb_v1, mul_zero, sub_zero]
      exact mul_pos htu2.1 hla_v1
    exact swap_peel (peel_ordered e₂ e₁ he₂_1 he₂_2 he₁_1 he₁_2
      ha_e₂ hb_e₂ hc_e₂ ha_e₁ hb_e₁ hc_e₁ hDetChords_symm hx₁₂_e₂ hx₁₂_e₁
      t_u2 t_w2 htu2 htw2 hu₂_e₂ hw₂_e₂ hE₂_seg v₁ hv₁_e₁ hv₁_T hla_v1 hL_v1)
  · by_cases hac2 : (segment ℝ e₂.1 e₂.2 ∩ openSegment ℝ a c).Nonempty
    · 
      rcases hac2 with ⟨v₂, hv₂_e₂, hv₂_ac⟩
      obtain ⟨t_u1, htu1, t_w1, htw1, hu₁_e₁, _, hw₁_e₁, _, hE₁_seg⟩ := hmiss1 hac1
      have hv₂_T : v₂ ∈ T2D :=
        hconv_T.segment_subset ha_T hc_T (openSegment_subset_segment ℝ a c hv₂_ac)
      obtain ⟨hla_v2, hlb_v2, _⟩ := (mem_openSegment_ac_bary a b c v₂ hD).mp hv₂_ac
      have hL_v2 : 0 < t_u1 * bary2DA a b c v₂ - (1 - t_u1) * bary2DB a b c v₂ := by
        rw [hlb_v2, mul_zero, sub_zero]
        exact mul_pos htu1.1 hla_v2
      exact peel_ordered e₁ e₂ he₁_1 he₁_2 he₂_1 he₂_2
        ha_e₁ hb_e₁ hc_e₁ ha_e₂ hb_e₂ hc_e₂ hDetChords hx₁₂_e₁ hx₁₂_e₂
        t_u1 t_w1 htu1 htw1 hu₁_e₁ hw₁_e₁ hE₁_seg v₂ hv₂_e₂ hv₂_T hla_v2 hL_v2
    · 
      obtain ⟨t_u1, htu1, t_w1, htw1, hu₁_e₁, hu₁_ab, hw₁_e₁, _, hE₁_seg⟩ := hmiss1 hac1
      obtain ⟨t_u2, htu2, t_w2, htw2, hu₂_e₂, hu₂_ab, hw₂_e₂, _, hE₂_seg⟩ := hmiss2 hac2
      let u₁ := (1 - t_u1) • a + t_u1 • b
      let u₂ := (1 - t_u2) • a + t_u2 • b
      have htu_ne : t_u1 ≠ t_u2 := by
        intro heq
        have hu_eq : u₁ = u₂ := by dsimp [u₁, u₂]; rw [heq]
        have hu₁_e₂ : u₁ ∈ segment ℝ e₂.1 e₂.2 := hu_eq ▸ hu₂_e₂
        have hu_x : u₁ = x₁₂ := cramer_unique hDetChords hx₁₂_e₁ hx₁₂_e₂ hu₁_e₁ hu₁_e₂
        have hc0 := ((mem_openSegment_ab_bary a b c u₁ hD).mp hu₁_ab).2.2
        rw [hu_x] at hc0
        linarith
      rcases lt_or_gt_of_ne htu_ne with hlt | hgt
      · 
        have hu₁_T : u₁ ∈ T2D :=
          hconv_T.segment_subset ha_T hb_T (openSegment_subset_segment ℝ a b hu₁_ab)
        obtain ⟨hla_u1, hlb_u1, _⟩ := bary_unique a b c hD (1 - t_u1) t_u1 0 (by ring)
        simp only [zero_smul, add_zero] at hla_u1 hlb_u1
        change bary2DA a b c u₁ = 1 - t_u1 at hla_u1
        change bary2DB a b c u₁ = t_u1 at hlb_u1
        have hL_u1 : 0 < t_u2 * bary2DA a b c u₁ - (1 - t_u2) * bary2DB a b c u₁ := by
          rw [hla_u1, hlb_u1]; linarith
        exact swap_peel (peel_ordered e₂ e₁ he₂_1 he₂_2 he₁_1 he₁_2
          ha_e₂ hb_e₂ hc_e₂ ha_e₁ hb_e₁ hc_e₁ hDetChords_symm hx₁₂_e₂ hx₁₂_e₁
          t_u2 t_w2 htu2 htw2 hu₂_e₂ hw₂_e₂ hE₂_seg u₁ hu₁_e₁ hu₁_T
          (by rw [hla_u1]; linarith [htu1.2]) hL_u1)
      · 
        have hu₂_T : u₂ ∈ T2D :=
          hconv_T.segment_subset ha_T hb_T (openSegment_subset_segment ℝ a b hu₂_ab)
        obtain ⟨hla_u2, hlb_u2, _⟩ := bary_unique a b c hD (1 - t_u2) t_u2 0 (by ring)
        simp only [zero_smul, add_zero] at hla_u2 hlb_u2
        change bary2DA a b c u₂ = 1 - t_u2 at hla_u2
        change bary2DB a b c u₂ = t_u2 at hlb_u2
        have hL_u2 : 0 < t_u1 * bary2DA a b c u₂ - (1 - t_u1) * bary2DB a b c u₂ := by
          rw [hla_u2, hlb_u2]; linarith
        exact peel_ordered e₁ e₂ he₁_1 he₁_2 he₂_1 he₂_2
          ha_e₁ hb_e₁ hc_e₁ ha_e₂ hb_e₂ hc_e₂ hDetChords hx₁₂_e₁ hx₁₂_e₂
          t_u1 t_w1 htu1 htw1 hu₁_e₁ hw₁_e₁ hE₁_seg u₂ hu₂_e₂ hu₂_T
          (by rw [hla_u2]; linarith [htu2.2]) hL_u2


theorem local_subtriangle_to_atomic_steps : ∀ (polys₁ polys₂ : List (List R3)),
      LocalSubTriExpand polys₁ polys₂ →
      Relation.ReflTransGen SymAtomicRegularStep polys₁ polys₂ :=
by
  have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
      L.getD c [] = L[c]'hc := by
    intro L c hc
    simp [List.getD, List.getElem?_eq_getElem hc]

  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have projXY_lin : ∀ (α β : ℝ) (u v : R3),
      projXY (α • u + β • v) = α • projXY u + β • projXY v := by
    intro α β u v
    ext <;> simp [projXY]

  have plCurve_Ico_eq : ∀ (V : List R3) (h : V.length ≠ 0) (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
      plCurve V t =
        (1 - (t - ((Int.floor t).toNat : ℝ))) •
          V.getD ((Int.floor t).toNat % V.length) 0 +
        (t - ((Int.floor t).toNat : ℝ)) •
          V.getD (((Int.floor t).toNat + 1) % V.length) 0 := by
    intro V h t ht
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hfl : Int.floor (t / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht.1 hn_pos.le, (div_lt_one hn_pos).mpr ht.2⟩
    unfold plCurve
    rw [dif_neg h]
    dsimp only
    have hs : t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) = t := by
      rw [hfl]
      simp
    simp only [hs, getElem_eq_getD_zero]

  have plCurve_edge_projXY : ∀ (V : List R3) (k : ℕ) (hk : k < V.length) {α : ℝ},
      α ∈ Set.Ioo (0 : ℝ) 1 →
      (k : ℝ) + α ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) ∧
      (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      projXY (plCurve V ((k : ℝ) + α)) =
        (1 - α) • projXY (V.getD k 0) + α • projXY (V.getD ((k + 1) % V.length) 0) := by
    intro V k hk α hα
    have hV_ne : V.length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hk)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (k : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast hk
    have hs_ioo : (k : ℝ) + α ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) :=
      ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hs_ico : (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
      ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hfl : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith [hα.1], by push_cast; linarith [hα.2]⟩
    have hnat : (Int.floor ((k : ℝ) + α)).toNat = k := by
      rw [hfl]
      exact Int.toNat_natCast k
    have hk_mod : k % V.length = k := Nat.mod_eq_of_lt hk
    have hsub : (k : ℝ) + α - (((Int.floor ((k : ℝ) + α)).toNat : ℕ) : ℝ) = α := by
      rw [hnat]
      ring
    refine ⟨hs_ioo, hs_ico, ?_⟩
    rw [plCurve_Ico_eq V hV_ne ((k : ℝ) + α) hs_ico, hsub, hnat, hk_mod, projXY_lin]

  have nat_add_ioo_ne_nat : ∀ (k m : ℕ) {α : ℝ},
      α ∈ Set.Ioo (0 : ℝ) 1 → (k : ℝ) + α ≠ (m : ℝ) := by
    intro k m α ⟨h0, h1⟩ heq
    by_cases hkm : k ≤ m
    · have hkm1 : k + 1 ≤ m := by
        by_contra hlt
        have heqk : k = m := by omega
        subst heqk
        linarith
      have hr : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm1
      linarith
    · have hmk1 : m + 1 ≤ k := by omega
      have hr : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk1
      linarith

  have nat_add_ioo_inj : ∀ (k₁ k₂ : ℕ) {α₁ α₂ : ℝ},
      α₁ ∈ Set.Ioo (0 : ℝ) 1 → α₂ ∈ Set.Ioo (0 : ℝ) 1 →
      (k₁ : ℝ) + α₁ = (k₂ : ℝ) + α₂ → k₁ = k₂ ∧ α₁ = α₂ := by
    intro k₁ k₂ α₁ α₂ ⟨h10, h11⟩ ⟨h20, h21⟩ heq
    have hk : k₁ = k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hr : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        linarith
      · have hr : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        linarith
    subst hk
    exact ⟨rfl, by linarith⟩

  have mem_segment_iff_icc : ∀ (u v p : ℝ × ℝ),
      p ∈ segment ℝ u v ↔ ∃ α ∈ Set.Icc (0 : ℝ) 1, (1 - α) • u + α • v = p := by
    intro u v p
    rw [segment_eq_image]
    simp only [Set.mem_image]

  have mem_triHull2D_iff : ∀ (p0 p1 p2 q : ℝ × ℝ),
      q ∈ triHull2D (p0, p1, p2) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          α • p0 + β • p1 + γ • p2 = q := by
    intro p0 p1 p2 q
    unfold triHull2D
    dsimp only
    constructor
    · intro hq
      let S : Set (ℝ × ℝ) := {z | ∃ α β γ : ℝ,
        0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ α • p0 + β • p1 + γ • p2 = z}
      have hsub : ({p0, p1, p2} : Set (ℝ × ℝ)) ⊆ S := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hconv : Convex ℝ S := by
        intro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, hx⟩
              y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, hy⟩
              u v hu hv huv
        refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        rw [← hx, ← hy]
        ext <;> simp <;> ring
      exact convexHull_min hsub hconv hq
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hp0 : p0 ∈ convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hp1 : p1 ∈ convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hp2 : p2 ∈ convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hc := convex_convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ))
      by_cases hbc : β + γ = 0
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        subst hβ0; subst hγ0; subst hα1
        simpa using hp0
      · have hbc_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
        have hq_bc : (β / (β + γ)) • p1 + (γ / (β + γ)) • p2 ∈
            convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) :=
          hc hp1 hp2 (div_nonneg hβ hbc_pos.le) (div_nonneg hγ hbc_pos.le)
            (by field_simp [hbc])
        have h_all : α • p0 + (β + γ) • ((β / (β + γ)) • p1 + (γ / (β + γ)) • p2) ∈
            convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) :=
          hc hp0 hq_bc hα hbc_pos.le (by linarith)
        have heq_vec : α • p0 + (β + γ) • ((β / (β + γ)) • p1 + (γ / (β + γ)) • p2) =
            α • p0 + β • p1 + γ • p2 := by
          ext <;> simp <;> field_simp [hbc] <;> ring
        rwa [heq_vec] at h_all

  have bary_unique : ∀ (p0 p1 p2 : ℝ × ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      ∀ (α β γ : ℝ), α + β + γ = 1 →
      bary2DA p0 p1 p2 (α • p0 + β • p1 + γ • p2) = α ∧
      bary2DB p0 p1 p2 (α • p0 + β • p1 + γ • p2) = β ∧
      bary2DC p0 p1 p2 (α • p0 + β • p1 + γ • p2) = γ := by
    intro p0 p1 p2 hD α β γ hsum
    have hα : α = 1 - β - γ := by linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold bary2DA
      rw [div_eq_iff hD, hα]
      unfold det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      ring
    · unfold bary2DB
      rw [div_eq_iff hD, hα]
      unfold det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      ring
    · unfold bary2DC
      rw [div_eq_iff hD, hα]
      unfold det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      ring

  have mem_triInt2D_iff : ∀ (p0 p1 p2 q : ℝ × ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      (q ∈ triInt2D (p0, p1, p2) ↔
        ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
          α • p0 + β • p1 + γ • p2 = q) := by
    intro p0 p1 p2 q hD
    unfold triInt2D triEdges2D
    dsimp only
    rw [Set.mem_sdiff, mem_triHull2D_iff]
    constructor
    · rintro ⟨⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩, hnot⟩
      refine ⟨α, β, γ, ?_, ?_, ?_, hsum, rfl⟩
      · refine lt_of_le_of_ne hα (fun h0 => hnot (Or.inl (Or.inr ?_)))
        subst h0
        rw [mem_segment_iff_icc]
        refine ⟨γ, ⟨hγ, by linarith⟩, ?_⟩
        have hβ1 : β = 1 - γ := by linarith
        subst hβ1; ext <;> simp <;> ring
      · refine lt_of_le_of_ne hβ (fun h0 => hnot (Or.inr ?_))
        subst h0
        rw [mem_segment_iff_icc]
        refine ⟨α, ⟨hα, by linarith⟩, ?_⟩
        have hγ1 : γ = 1 - α := by linarith
        subst hγ1; ext <;> simp <;> ring
      · refine lt_of_le_of_ne hγ (fun h0 => hnot (Or.inl (Or.inl ?_)))
        subst h0
        rw [mem_segment_iff_icc]
        refine ⟨β, ⟨hβ, by linarith⟩, ?_⟩
        have hα1 : α = 1 - β := by linarith
        subst hα1; ext <;> simp <;> ring
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      obtain ⟨hbA, hbB, hbC⟩ := bary_unique p0 p1 p2 hD α β γ hsum
      refine ⟨⟨α, β, γ, hα.le, hβ.le, hγ.le, hsum, rfl⟩, ?_⟩
      rintro ((hab | hbc) | hca)
      · rw [mem_segment_iff_icc] at hab
        rcases hab with ⟨t, _, heq⟩
        have hc0 := (bary_unique p0 p1 p2 hD (1 - t) t 0 (by ring)).2.2
        simp only [zero_smul, add_zero] at hc0
        rw [heq] at hc0
        linarith
      · rw [mem_segment_iff_icc] at hbc
        rcases hbc with ⟨t, _, heq⟩
        have ha0 := (bary_unique p0 p1 p2 hD 0 (1 - t) t (by ring)).1
        simp only [zero_smul, zero_add] at ha0
        rw [heq] at ha0
        linarith
      · rw [mem_segment_iff_icc] at hca
        rcases hca with ⟨t, _, heq⟩
        have hb0 := (bary_unique p0 p1 p2 hD t 0 (1 - t) (by ring)).2.1
        have heq' : t • p0 + (0 : ℝ) • p1 + (1 - t) • p2 = (1 - t) • p2 + t • p0 := by
          ext <;> simp <;> ring
        rw [heq', heq] at hb0
        linarith

  have triInt2D_sub_of_mem : ∀ (p0 p1 p2 pStar : ℝ × ℝ),
      det2D (p1 - p0) (p2 - p0) ≠ 0 →
      det2D (pStar - p0) (p2 - p0) ≠ 0 →
      pStar ∈ triInt2D (p0, p1, p2) →
      triInt2D (p0, pStar, p2) ⊆ triInt2D (p0, p1, p2) := by
    intro p0 p1 p2 pStar hD hDp hp v hv
    rw [mem_triInt2D_iff p0 p1 p2 pStar hD] at hp
    rw [mem_triInt2D_iff p0 pStar p2 v hDp] at hv
    rw [mem_triInt2D_iff p0 p1 p2 v hD]
    rcases hp with ⟨α₀, β₀, γ₀, hα₀, hβ₀, hγ₀, hsum₀, rfl⟩
    rcases hv with ⟨wa, wp, wc, hwa, hwp, hwc, hsumw, rfl⟩
    refine ⟨wa + wp * α₀, wp * β₀, wc + wp * γ₀, by nlinarith, by nlinarith, by nlinarith,
      by nlinarith, ?_⟩
    ext <;> simp <;> ring

  intro polys₁ polys₂ hExp
  rcases hExp with ⟨i, L₁, A, B, C, L₂, hCom, hPrev, hNext, hBranch⟩
  set a := projXY A
  set b := projXY B
  set c := projXY C
  set T2D := triHull2D (a, b, c)

  rcases hBranch with hCorner | ⟨hNoVert, c₁, k₁, c₂, k₂, hCover, hTwo⟩
  · have hDir : DirectSubTriStep polys₁ polys₂ :=
      ⟨i, L₁, A, B, C, L₂, hCom, hPrev, hNext, Or.inl hCorner⟩
    exact Relation.ReflTransGen.single (Or.inl (direct_subtriangle_to_atomic_step polys₁ polys₂ hDir))

  by_cases hTwoAct :
      IsNonIncBgEdgeIdx polys₁ i L₁.length c₁ k₁ ∧
      (polyEdgeSeg2D polys₁ c₁ k₁ ∩ T2D).Nonempty ∧
      IsNonIncBgEdgeIdx polys₁ i L₁.length c₂ k₂ ∧
      (polyEdgeSeg2D polys₁ c₂ k₂ ∩ T2D).Nonempty ∧
      (c₁, k₁) ≠ (c₂, k₂)
  · rcases hTwoAct with ⟨hBg₁, hNe₁, hBg₂, hNe₂, hNePair⟩
    have hCom_copy := hCom
    rcases hCom_copy with ⟨hReg₁, hReg₂, hL₁_len, hDetABC, ⟨hlen, hOther, hP₁_eq, hP₂_eq⟩,
      _, _, _⟩
    have hD : det2D (b - a) (c - a) ≠ 0 := hDetABC
    set m := L₁.length
    have hm1 : 1 ≤ m := hL₁_len
    have ha_mem : a ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
    have hb_mem : b ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
    have hc_mem : c ∈ T2D := subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)

    have bg_endpts_not_mem : ∀ {c₀ k₀ : ℕ},
        IsNonIncBgEdgeIdx polys₁ i m c₀ k₀ →
        let P₀ := polys₁.getD c₀ []
        projXY (P₀.getD k₀ 0) ∉ T2D ∧
        projXY (P₀.getD ((k₀ + 1) % P₀.length) 0) ∉ T2D := by
      intro c₀ k₀ ⟨hc₀, hk₀, hne_m1, hne_m, hne_m1p⟩
      dsimp only
      have hleft : projXY ((polys₁.getD c₀ []).getD k₀ 0) ∉ T2D :=
        hNoVert c₀ hc₀ k₀ hk₀ hne_m hne_m1p
      have hP₀_eq : polys₁.getD c₀ [] = polys₁[c₀]'hc₀ := getD_nil_eq polys₁ c₀ hc₀
      have hP₀_len3 : 3 ≤ (polys₁.getD c₀ []).length := by
        rw [hP₀_eq]
        exact (hReg₁.1.2.1 (polys₁[c₀]'hc₀) (List.getElem_mem _)).1
      have hmod_lt : (k₀ + 1) % (polys₁.getD c₀ []).length < (polys₁.getD c₀ []).length :=
        Nat.mod_lt _ (by omega)
      have hne_nxt_m : (c₀, (k₀ + 1) % (polys₁.getD c₀ []).length) ≠ (i.val, m) := by
        intro heq
        have hc_eq : c₀ = i.val := (Prod.mk.inj heq).1
        have hm_eq : (k₀ + 1) % (polys₁.getD c₀ []).length = m := (Prod.mk.inj heq).2
        by_cases hlt : k₀ + 1 < (polys₁.getD c₀ []).length
        · rw [Nat.mod_eq_of_lt hlt] at hm_eq
          exact hne_m1 (Prod.ext hc_eq (by omega))
        · have heq_len : k₀ + 1 = (polys₁.getD c₀ []).length := by omega
          rw [heq_len, Nat.mod_self] at hm_eq
          omega
      have hne_nxt_m1 : (c₀, (k₀ + 1) % (polys₁.getD c₀ []).length) ≠ (i.val, m + 1) := by
        intro heq
        have hc_eq : c₀ = i.val := (Prod.mk.inj heq).1
        have hm_eq : (k₀ + 1) % (polys₁.getD c₀ []).length = m + 1 := (Prod.mk.inj heq).2
        by_cases hlt : k₀ + 1 < (polys₁.getD c₀ []).length
        · rw [Nat.mod_eq_of_lt hlt] at hm_eq
          exact hne_m (Prod.ext hc_eq (by omega))
        · have heq_len : k₀ + 1 = (polys₁.getD c₀ []).length := by omega
          rw [heq_len, Nat.mod_self] at hm_eq
          omega
      exact ⟨hleft, hNoVert c₀ hc₀ _ hmod_lt hne_nxt_m hne_nxt_m1⟩

    have exists_polys₂_edge_of_bg : ∀ {c₀ k₀ : ℕ},
        IsNonIncBgEdgeIdx polys₁ i m c₀ k₀ →
        ∃ (c₂' : Fin polys₂.length) (k₂' : Fin (polys₂[c₂'.val]'c₂'.isLt).length),
          c₂'.val = c₀ ∧
          (c₂'.val, k₂'.val) ≠ (i.val, m) ∧
          (c₂'.val, k₂'.val) ≠ (i.val, m + 1) ∧
          (polys₂[c₂'.val]'c₂'.isLt).getD k₂'.val 0 = (polys₁.getD c₀ []).getD k₀ 0 ∧
          (polys₂[c₂'.val]'c₂'.isLt).getD
              ((k₂'.val + 1) % (polys₂[c₂'.val]'c₂'.isLt).length) 0 =
            (polys₁.getD c₀ []).getD ((k₀ + 1) % (polys₁.getD c₀ []).length) 0 := by
      intro c₀ k₀ ⟨hc₀, hk₀, hne_m1, hne_m, hne_m1p⟩
      let c₂' : Fin polys₂.length := ⟨c₀, hlen ▸ hc₀⟩
      rw [getD_nil_eq polys₁ c₀ hc₀] at hk₀ ⊢
      by_cases hci : c₀ = i.val
      · subst hci
        have hPi₁ : polys₁[i.val]'hc₀ = L₁ ++ [A, C] ++ L₂ := hP₁_eq
        have hPi₂ : polys₂[c₂'.val]'c₂'.isLt = L₁ ++ [A, B, C] ++ L₂ := hP₂_eq
        have hlen₁ : (polys₁[i.val]'hc₀).length = m + 2 + L₂.length := by
          simp [hPi₁, m]; omega
        have hlen₂ : (polys₂[c₂'.val]'c₂'.isLt).length = m + 3 + L₂.length := by
          simp [hPi₂, m]; omega
        have hk₀_split : k₀ < m - 1 ∨ m + 1 < k₀ := by
          by_cases h1 : k₀ < m - 1
          · exact Or.inl h1
          · by_cases h2 : m + 1 < k₀
            · exact Or.inr h2
            · have hcases : k₀ = m - 1 ∨ k₀ = m ∨ k₀ = m + 1 := by omega
              rcases hcases with hc1 | hc2 | hc3
              · exact False.elim (hne_m1 (Prod.ext rfl hc1))
              · exact False.elim (hne_m (Prod.ext rfl hc2))
              · exact False.elim (hne_m1p (Prod.ext rfl hc3))
        rcases hk₀_split with hlt_m1 | hgt_m1
        · have hk₂_lt : k₀ < (polys₂[c₂'.val]'c₂'.isLt).length := by omega
          refine ⟨c₂', ⟨k₀, hk₂_lt⟩, rfl, ?_, ?_, ?_, ?_⟩
          · intro heq; have hv := (Prod.mk.inj heq).2; dsimp only at hv; omega
          · intro heq; have hv := (Prod.mk.inj heq).2; dsimp only at hv; omega
          · dsimp only
            rw [← getElem_eq_getD_zero _ _ hk₂_lt, ← getElem_eq_getD_zero _ _ hk₀]
            have hk_L₁ : k₀ < L₁.length := by omega
            simp only [hPi₂, hPi₁, List.append_assoc, List.getElem_append_left hk_L₁]
          · dsimp only
            have hmod₂ : (k₀ + 1) % (polys₂[c₂'.val]'c₂'.isLt).length = k₀ + 1 :=
              Nat.mod_eq_of_lt (by omega)
            have hmod₁ : (k₀ + 1) % (polys₁[i.val]'hc₀).length = k₀ + 1 :=
              Nat.mod_eq_of_lt (by omega)
            rw [hmod₂, hmod₁,
                ← getElem_eq_getD_zero _ (k₀ + 1) (by omega),
                ← getElem_eq_getD_zero _ (k₀ + 1) (by omega)]
            have hk1_L₁ : k₀ + 1 < L₁.length := by omega
            simp only [hPi₂, hPi₁, List.append_assoc, List.getElem_append_left hk1_L₁]
        · have hk₂_lt : k₀ + 1 < (polys₂[c₂'.val]'c₂'.isLt).length := by omega
          refine ⟨c₂', ⟨k₀ + 1, hk₂_lt⟩, rfl, ?_, ?_, ?_, ?_⟩
          · intro heq; have hv := (Prod.mk.inj heq).2; dsimp only at hv; omega
          · intro heq; have hv := (Prod.mk.inj heq).2; dsimp only at hv; omega
          · dsimp only
            rw [← getElem_eq_getD_zero _ (k₀ + 1) hk₂_lt, ← getElem_eq_getD_zero _ k₀ hk₀]
            have hge₂ : (L₁ ++ [A, B, C]).length ≤ k₀ + 1 := by simp; omega
            have hge₁ : (L₁ ++ [A, C]).length ≤ k₀ := by simp; omega
            simp only [hPi₂, hPi₁]
            rw [List.getElem_append_right hge₂, List.getElem_append_right hge₁]
            congr 1
            simp
          · dsimp only
            by_cases hk1_lt : k₀ + 1 < (polys₁[i.val]'hc₀).length
            · have hmod₂ : (k₀ + 1 + 1) % (polys₂[c₂'.val]'c₂'.isLt).length = k₀ + 2 :=
                Nat.mod_eq_of_lt (by omega)
              have hmod₁ : (k₀ + 1) % (polys₁[i.val]'hc₀).length = k₀ + 1 :=
                Nat.mod_eq_of_lt hk1_lt
              rw [hmod₂, hmod₁,
                  ← getElem_eq_getD_zero _ (k₀ + 2) (by omega),
                  ← getElem_eq_getD_zero _ (k₀ + 1) hk1_lt]
              have hge₂ : (L₁ ++ [A, B, C]).length ≤ k₀ + 2 := by simp; omega
              have hge₁ : (L₁ ++ [A, C]).length ≤ k₀ + 1 := by simp; omega
              simp only [hPi₂, hPi₁]
              rw [List.getElem_append_right hge₂, List.getElem_append_right hge₁]
              congr 1
              simp
            · have heq₁ : k₀ + 1 = (polys₁[i.val]'hc₀).length := by omega
              have heq₂ : k₀ + 1 + 1 = (polys₂[c₂'.val]'c₂'.isLt).length := by omega
              rw [heq₂, heq₁, Nat.mod_self, Nat.mod_self,
                  ← getElem_eq_getD_zero _ 0 (by omega),
                  ← getElem_eq_getD_zero _ 0 (by omega)]
              have h0_L₁ : 0 < L₁.length := by omega
              simp only [hPi₂, hPi₁, List.append_assoc, List.getElem_append_left h0_L₁]
      · have hj_ne : (⟨c₀, hc₀⟩ : Fin polys₁.length) ≠ i := fun heq => hci (congrArg Fin.val heq)
        have hEqComp : polys₁[c₀]'hc₀ = polys₂[c₂'.val]'c₂'.isLt := hOther ⟨c₀, hc₀⟩ hj_ne
        have hk₂_lt : k₀ < (polys₂[c₂'.val]'c₂'.isLt).length := hEqComp ▸ hk₀
        refine ⟨c₂', ⟨k₀, hk₂_lt⟩, rfl,
          fun heq => hci (Prod.mk.inj heq).1,
          fun heq => hci (Prod.mk.inj heq).1, ?_, ?_⟩
        · dsimp only [c₂']
          rw [← hEqComp]
        · dsimp only [c₂']
          rw [← hEqComp]

    let i₂ : Fin polys₂.length := ⟨i.val, hlen ▸ i.isLt⟩
    have hm_lt_P₁ : m < (polys₁[i.val]'i.isLt).length := by simp [hP₁_eq, m]
    have hm1_lt_P₁ : m + 1 < (polys₁[i.val]'i.isLt).length := by simp [hP₁_eq, m]
    have hm_lt_P₂ : m < (polys₂[i₂.val]'i₂.isLt).length := by simp [i₂, hP₂_eq, m]
    have hm1_lt_P₂ : m + 1 < (polys₂[i₂.val]'i₂.isLt).length := by simp [i₂, hP₂_eq, m]
    have hm2_lt_P₂ : m + 2 < (polys₂[i₂.val]'i₂.isLt).length := by simp [i₂, hP₂_eq, m]

    have hP₁_at_m : (polys₁[i.val]'i.isLt)[m]'hm_lt_P₁ = A := by
      have hge : L₁.length ≤ m := le_refl _
      simp only [hP₁_eq, List.append_assoc, List.cons_append, List.nil_append,
        List.getElem_append_right hge, show m - L₁.length = 0 from Nat.sub_self _,
        List.getElem_cons_zero]
    have hP₁_at_m1 : (polys₁[i.val]'i.isLt)[m + 1]'hm1_lt_P₁ = C := by
      have hge : L₁.length ≤ m + 1 := Nat.le_succ _
      simp only [hP₁_eq, List.append_assoc, List.cons_append, List.nil_append,
        List.getElem_append_right hge, show m + 1 - L₁.length = 1 by omega,
        List.getElem_cons_succ, List.getElem_cons_zero]
    have hP₂_at_m : (polys₂[i₂.val]'i₂.isLt)[m]'hm_lt_P₂ = A := by
      have hge : L₁.length ≤ m := le_refl _
      simp only [i₂, hP₂_eq, List.append_assoc, List.cons_append, List.nil_append,
        List.getElem_append_right hge, show m - L₁.length = 0 from Nat.sub_self _,
        List.getElem_cons_zero]
    have hP₂_at_m1 : (polys₂[i₂.val]'i₂.isLt)[m + 1]'hm1_lt_P₂ = B := by
      have hge : L₁.length ≤ m + 1 := Nat.le_succ _
      simp only [i₂, hP₂_eq, List.append_assoc, List.cons_append, List.nil_append,
        List.getElem_append_right hge, show m + 1 - L₁.length = 1 by omega,
        List.getElem_cons_succ, List.getElem_cons_zero]
    have hP₂_at_m2 : (polys₂[i₂.val]'i₂.isLt)[m + 2]'hm2_lt_P₂ = C := by
      have hge : L₁.length ≤ m + 2 := by omega
      simp only [i₂, hP₂_eq, List.append_assoc, List.cons_append, List.nil_append,
        List.getElem_append_right hge, show m + 2 - L₁.length = 2 by omega,
        List.getElem_cons_succ, List.getElem_cons_zero]

    have abc_not_mem_bg : ∀ {c₀ k₀ : ℕ},
        IsNonIncBgEdgeIdx polys₁ i m c₀ k₀ →
        a ∉ polyEdgeSeg2D polys₁ c₀ k₀ ∧
        b ∉ polyEdgeSeg2D polys₁ c₀ k₀ ∧
        c ∉ polyEdgeSeg2D polys₁ c₀ k₀ := by
      intro c₀ k₀ hBg₀
      obtain ⟨hu_out, hw_out⟩ := bg_endpts_not_mem hBg₀
      have hc₀ : c₀ < polys₁.length := hBg₀.1
      have hk₀ : k₀ < (polys₁[c₀]'hc₀).length := by
        have h := hBg₀.2.1
        rwa [getD_nil_eq polys₁ c₀ hc₀] at h
      have hioo_of_mem : ∀ {q : ℝ × ℝ}, q ∈ T2D → q ∈ polyEdgeSeg2D polys₁ c₀ k₀ →
          ∃ α ∈ Set.Ioo (0 : ℝ) 1,
            (1 - α) • projXY ((polys₁.getD c₀ []).getD k₀ 0) +
              α • projXY ((polys₁.getD c₀ []).getD ((k₀ + 1) % (polys₁.getD c₀ []).length) 0) = q := by
        intro q hq_T hq_seg
        unfold polyEdgeSeg2D at hq_seg
        rw [mem_segment_iff_icc] at hq_seg
        rcases hq_seg with ⟨α, ⟨hα0, hα1⟩, heq⟩
        have hne0 : α ≠ 0 := by
          rintro rfl; simp at heq; subst heq; exact hu_out hq_T
        have hne1 : α ≠ 1 := by
          rintro rfl; simp at heq; subst heq; exact hw_out hq_T
        exact ⟨α, ⟨lt_of_le_of_ne hα0 (Ne.symm hne0), lt_of_le_of_ne hα1 hne1⟩, heq⟩
      refine ⟨?_, ?_, ?_⟩
      · intro ha_seg
        obtain ⟨α, hα, heq⟩ := hioo_of_mem ha_mem ha_seg
        rw [getD_nil_eq polys₁ c₀ hc₀] at heq
        obtain ⟨_, hs_ico, hpl⟩ := plCurve_edge_projXY (polys₁[c₀]'hc₀) k₀ hk₀ hα
        have hxy : projXY ((polys₁[i.val]'i.isLt)[m]'hm_lt_P₁) =
            projXY (plCurve (polys₁[c₀]'hc₀) ((k₀ : ℝ) + α)) := by
          rw [hP₁_at_m, hpl, heq]
        obtain ⟨_, hs_eq⟩ := hReg₁.2.2.1 i ⟨m, hm_lt_P₁⟩ ⟨c₀, hc₀⟩ ((k₀ : ℝ) + α) hs_ico hxy
        exact nat_add_ioo_ne_nat k₀ m hα hs_eq
      · intro hb_seg
        obtain ⟨α, hα, heq⟩ := hioo_of_mem hb_mem hb_seg
        obtain ⟨c₂', k₂', _, _, _, hv0, hv1⟩ := exists_polys₂_edge_of_bg hBg₀
        obtain ⟨_, hs_ico, hpl⟩ := plCurve_edge_projXY (polys₂[c₂'.val]'c₂'.isLt) k₂'.val k₂'.isLt hα
        have hxy : projXY ((polys₂[i₂.val]'i₂.isLt)[m + 1]'hm1_lt_P₂) =
            projXY (plCurve (polys₂[c₂'.val]'c₂'.isLt) ((k₂'.val : ℝ) + α)) := by
          rw [hP₂_at_m1, hpl, hv0, hv1, heq]
        obtain ⟨_, hs_eq⟩ := hReg₂.2.2.1 i₂ ⟨m + 1, hm1_lt_P₂⟩ c₂' ((k₂'.val : ℝ) + α) hs_ico hxy
        exact nat_add_ioo_ne_nat k₂'.val (m + 1) hα hs_eq
      · intro hc_seg
        obtain ⟨α, hα, heq⟩ := hioo_of_mem hc_mem hc_seg
        rw [getD_nil_eq polys₁ c₀ hc₀] at heq
        obtain ⟨_, hs_ico, hpl⟩ := plCurve_edge_projXY (polys₁[c₀]'hc₀) k₀ hk₀ hα
        have hxy : projXY ((polys₁[i.val]'i.isLt)[m + 1]'hm1_lt_P₁) =
            projXY (plCurve (polys₁[c₀]'hc₀) ((k₀ : ℝ) + α)) := by
          rw [hP₁_at_m1, hpl, heq]
        obtain ⟨_, hs_eq⟩ := hReg₁.2.2.1 i ⟨m + 1, hm1_lt_P₁⟩ ⟨c₀, hc₀⟩ ((k₀ : ℝ) + α) hs_ico hxy
        exact nat_add_ioo_ne_nat k₀ (m + 1) hα hs_eq

    have bdry_trans_bg : ∀ {c₀ k₀ : ℕ},
        IsNonIncBgEdgeIdx polys₁ i m c₀ k₀ →
        let P₀ := polys₁.getD c₀ []
        let u₀ := projXY (P₀.getD k₀ 0)
        let w₀ := projXY (P₀.getD ((k₀ + 1) % P₀.length) 0)
        ∀ p q : ℝ × ℝ, (p, q) ∈ ([(a, c), (a, b), (b, c)] : List ((ℝ × ℝ) × (ℝ × ℝ))) →
          (segment ℝ p q ∩ segment ℝ u₀ w₀).Nonempty →
          det2D (q - p) (w₀ - u₀) ≠ 0 := by
      intro c₀ k₀ hBg₀
      dsimp only
      obtain ⟨hu_out, hw_out⟩ := bg_endpts_not_mem hBg₀
      obtain ⟨ha_not, hb_not, hc_not⟩ := abc_not_mem_bg hBg₀
      have hc₀ : c₀ < polys₁.length := hBg₀.1
      have hk₀ : k₀ < (polys₁[c₀]'hc₀).length := by
        have h := hBg₀.2.1
        rwa [getD_nil_eq polys₁ c₀ hc₀] at h
      intro p q hpq ⟨pt, hpt_pq, hpt_uw⟩
      have hpq_cases : (p = a ∧ q = c) ∨ (p = a ∧ q = b) ∨ (p = b ∧ q = c) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq
        exact hpq
      have hp_T : p ∈ T2D ∧ p ∉ polyEdgeSeg2D polys₁ c₀ k₀ := by
        rcases hpq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ha_mem, ha_not⟩
        · exact ⟨ha_mem, ha_not⟩
        · exact ⟨hb_mem, hb_not⟩
      have hq_T : q ∈ T2D ∧ q ∉ polyEdgeSeg2D polys₁ c₀ k₀ := by
        rcases hpq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hc_mem, hc_not⟩
        · exact ⟨hb_mem, hb_not⟩
        · exact ⟨hc_mem, hc_not⟩
      rw [mem_segment_iff_icc] at hpt_pq hpt_uw
      rcases hpt_pq with ⟨β, ⟨hβ0, hβ1⟩, heq_pq⟩
      rcases hpt_uw with ⟨α, ⟨hα0, hα1⟩, heq_uw⟩
      have hpt_T : pt ∈ T2D := by
        rw [← heq_pq]
        exact (convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)))
          hp_T.1 hq_T.1 (by linarith) hβ0 (by ring)
      have hpt_seg : pt ∈ polyEdgeSeg2D polys₁ c₀ k₀ := by
        unfold polyEdgeSeg2D
        rw [mem_segment_iff_icc]
        exact ⟨α, ⟨hα0, hα1⟩, heq_uw⟩
      have hβ_ne0 : β ≠ 0 := by
        rintro rfl; simp at heq_pq; subst heq_pq; exact hp_T.2 hpt_seg
      have hβ_ne1 : β ≠ 1 := by
        rintro rfl; simp at heq_pq; subst heq_pq; exact hq_T.2 hpt_seg
      have hα_ne0 : α ≠ 0 := by
        rintro rfl; simp at heq_uw; subst heq_uw; exact hu_out hpt_T
      have hα_ne1 : α ≠ 1 := by
        rintro rfl; simp at heq_uw; subst heq_uw; exact hw_out hpt_T
      have hβ_ioo : β ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hβ0 (Ne.symm hβ_ne0), lt_of_le_of_ne hβ1 hβ_ne1⟩
      have hα_ioo : α ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hα0 (Ne.symm hα_ne0), lt_of_le_of_ne hα1 hα_ne1⟩
      rcases hpq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨hs₁_ioo, _, hpl₁⟩ := plCurve_edge_projXY (polys₁[i.val]'i.isLt) m hm_lt_P₁ hβ_ioo
        obtain ⟨hs₂_ioo, _, hpl₂⟩ := plCurve_edge_projXY (polys₁[c₀]'hc₀) k₀ hk₀ hα_ioo
        have hmod_m1 : (m + 1) % (polys₁[i.val]'i.isLt).length = m + 1 :=
          Nat.mod_eq_of_lt hm1_lt_P₁
        have h_s_ne : (i.val, (m : ℝ) + β) ≠ (c₀, (k₀ : ℝ) + α) := by
          intro heq_s
          have hc_eq : i.val = c₀ := (Prod.mk.inj heq_s).1
          have hk_eq : m = k₀ := (nat_add_ioo_inj m k₀ hβ_ioo hα_ioo (Prod.mk.inj heq_s).2).1
          exact hBg₀.2.2.2.1 (Prod.ext hc_eq.symm hk_eq.symm)
        have hxy_eq : projXY (plCurve (polys₁[i.val]'i.isLt) ((m : ℝ) + β)) =
            projXY (plCurve (polys₁[c₀]'hc₀) ((k₀ : ℝ) + α)) := by
          rw [hpl₁, hmod_m1, ← getElem_eq_getD_zero _ m hm_lt_P₁,
              ← getElem_eq_getD_zero _ (m + 1) hm1_lt_P₁, hP₁_at_m, hP₁_at_m1,
              heq_pq, hpl₂, ← getD_nil_eq polys₁ c₀ hc₀, heq_uw]
        have hdet := (hReg₁.2.2.2 i ⟨c₀, hc₀⟩ ⟨m, hm_lt_P₁⟩ ⟨k₀, hk₀⟩
          ((m : ℝ) + β) hs₁_ioo ((k₀ : ℝ) + α) hs₂_ioo h_s_ne hxy_eq).1
        dsimp only at hdet
        rw [getElem_eq_getD_zero (polys₁[i.val]'i.isLt) ((m + 1) % _) _,
            getElem_eq_getD_zero (polys₁[i.val]'i.isLt) m hm_lt_P₁,
            getElem_eq_getD_zero (polys₁[c₀]'hc₀) k₀ hk₀,
            getElem_eq_getD_zero (polys₁[c₀]'hc₀) ((k₀ + 1) % _) _,
            hmod_m1,
            ← getElem_eq_getD_zero (polys₁[i.val]'i.isLt) m hm_lt_P₁,
            ← getElem_eq_getD_zero (polys₁[i.val]'i.isLt) (m + 1) hm1_lt_P₁,
            hP₁_at_m, hP₁_at_m1, ← getD_nil_eq polys₁ c₀ hc₀] at hdet
        exact hdet
      · obtain ⟨c₂', k₂', _, hne_k2_m, _, hv0, hv1⟩ := exists_polys₂_edge_of_bg hBg₀
        obtain ⟨hs₁_ioo, _, hpl₁⟩ := plCurve_edge_projXY (polys₂[i₂.val]'i₂.isLt) m hm_lt_P₂ hβ_ioo
        obtain ⟨hs₂_ioo, _, hpl₂⟩ := plCurve_edge_projXY (polys₂[c₂'.val]'c₂'.isLt) k₂'.val k₂'.isLt hα_ioo
        have hmod_m1 : (m + 1) % (polys₂[i₂.val]'i₂.isLt).length = m + 1 :=
          Nat.mod_eq_of_lt hm1_lt_P₂
        have h_s_ne : (i₂.val, (m : ℝ) + β) ≠ (c₂'.val, (k₂'.val : ℝ) + α) := by
          intro heq_s
          have hc_eq : i.val = c₂'.val := (Prod.mk.inj heq_s).1
          have hk_eq : m = k₂'.val := (nat_add_ioo_inj m k₂'.val hβ_ioo hα_ioo (Prod.mk.inj heq_s).2).1
          exact hne_k2_m (Prod.ext hc_eq.symm hk_eq.symm)
        have hxy_eq : projXY (plCurve (polys₂[i₂.val]'i₂.isLt) ((m : ℝ) + β)) =
            projXY (plCurve (polys₂[c₂'.val]'c₂'.isLt) ((k₂'.val : ℝ) + α)) := by
          rw [hpl₁, hmod_m1, ← getElem_eq_getD_zero _ m hm_lt_P₂,
              ← getElem_eq_getD_zero _ (m + 1) hm1_lt_P₂, hP₂_at_m, hP₂_at_m1,
              heq_pq, hpl₂, hv0, hv1, heq_uw]
        have hdet := (hReg₂.2.2.2 i₂ c₂' ⟨m, hm_lt_P₂⟩ k₂'
          ((m : ℝ) + β) hs₁_ioo ((k₂'.val : ℝ) + α) hs₂_ioo h_s_ne hxy_eq).1
        dsimp only at hdet
        rw [getElem_eq_getD_zero (polys₂[i₂.val]'i₂.isLt) ((m + 1) % _) _,
            getElem_eq_getD_zero (polys₂[i₂.val]'i₂.isLt) m hm_lt_P₂,
            getElem_eq_getD_zero (polys₂[c₂'.val]'c₂'.isLt) k₂'.val k₂'.isLt,
            getElem_eq_getD_zero (polys₂[c₂'.val]'c₂'.isLt) ((k₂'.val + 1) % _) _,
            hmod_m1,
            ← getElem_eq_getD_zero (polys₂[i₂.val]'i₂.isLt) m hm_lt_P₂,
            ← getElem_eq_getD_zero (polys₂[i₂.val]'i₂.isLt) (m + 1) hm1_lt_P₂,
            hP₂_at_m, hP₂_at_m1, hv0, hv1] at hdet
        exact hdet
      · obtain ⟨c₂', k₂', _, _, hne_k2_m1, hv0, hv1⟩ := exists_polys₂_edge_of_bg hBg₀
        obtain ⟨hs₁_ioo, _, hpl₁⟩ :=
          plCurve_edge_projXY (polys₂[i₂.val]'i₂.isLt) (m + 1) hm1_lt_P₂ hβ_ioo
        obtain ⟨hs₂_ioo, _, hpl₂⟩ :=
          plCurve_edge_projXY (polys₂[c₂'.val]'c₂'.isLt) k₂'.val k₂'.isLt hα_ioo
        have hmod_m2 : (m + 1 + 1) % (polys₂[i₂.val]'i₂.isLt).length = m + 2 :=
          Nat.mod_eq_of_lt hm2_lt_P₂
        have h_s_ne : (i₂.val, ((m + 1 : ℕ) : ℝ) + β) ≠ (c₂'.val, (k₂'.val : ℝ) + α) := by
          intro heq_s
          have hc_eq : i.val = c₂'.val := (Prod.mk.inj heq_s).1
          have hk_eq : m + 1 = k₂'.val :=
            (nat_add_ioo_inj (m + 1) k₂'.val hβ_ioo hα_ioo (Prod.mk.inj heq_s).2).1
          exact hne_k2_m1 (Prod.ext hc_eq.symm hk_eq.symm)
        have hxy_eq : projXY (plCurve (polys₂[i₂.val]'i₂.isLt) (((m + 1 : ℕ) : ℝ) + β)) =
            projXY (plCurve (polys₂[c₂'.val]'c₂'.isLt) ((k₂'.val : ℝ) + α)) := by
          rw [hpl₁, hmod_m2, ← getElem_eq_getD_zero _ (m + 1) hm1_lt_P₂,
              ← getElem_eq_getD_zero _ (m + 2) hm2_lt_P₂, hP₂_at_m1, hP₂_at_m2,
              heq_pq, hpl₂, hv0, hv1, heq_uw]
        have hdet := (hReg₂.2.2.2 i₂ c₂' ⟨m + 1, hm1_lt_P₂⟩ k₂'
          (((m + 1 : ℕ) : ℝ) + β) hs₁_ioo ((k₂'.val : ℝ) + α) hs₂_ioo h_s_ne hxy_eq).1
        dsimp only at hdet
        rw [getElem_eq_getD_zero (polys₂[i₂.val]'i₂.isLt) ((m + 1 + 1) % _) _,
            getElem_eq_getD_zero (polys₂[i₂.val]'i₂.isLt) (m + 1) hm1_lt_P₂,
            getElem_eq_getD_zero (polys₂[c₂'.val]'c₂'.isLt) k₂'.val k₂'.isLt,
            getElem_eq_getD_zero (polys₂[c₂'.val]'c₂'.isLt) ((k₂'.val + 1) % _) _,
            hmod_m2,
            ← getElem_eq_getD_zero (polys₂[i₂.val]'i₂.isLt) (m + 1) hm1_lt_P₂,
            ← getElem_eq_getD_zero (polys₂[i₂.val]'i₂.isLt) (m + 2) hm2_lt_P₂,
            hP₂_at_m1, hP₂_at_m2, hv0, hv1] at hdet
        exact hdet

    let P_c1 := polys₁.getD c₁ []
    let P_c2 := polys₁.getD c₂ []
    let e₁ : (ℝ × ℝ) × (ℝ × ℝ) :=
      (projXY (P_c1.getD k₁ 0), projXY (P_c1.getD ((k₁ + 1) % P_c1.length) 0))
    let e₂ : (ℝ × ℝ) × (ℝ × ℝ) :=
      (projXY (P_c2.getD k₂ 0), projXY (P_c2.getD ((k₂ + 1) % P_c2.length) 0))

    obtain ⟨he₁_1, he₁_2⟩ := bg_endpts_not_mem hBg₁
    obtain ⟨he₂_1, he₂_2⟩ := bg_endpts_not_mem hBg₂
    obtain ⟨ha_e₁, hb_e₁, hc_e₁⟩ := abc_not_mem_bg hBg₁
    obtain ⟨ha_e₂, hb_e₂, hc_e₂⟩ := abc_not_mem_bg hBg₂

    have hBdryTrans : ∀ p q : ℝ × ℝ,
        (p, q) ∈ ([(a, c), (a, b), (b, c)] : List ((ℝ × ℝ) × (ℝ × ℝ))) →
        ((segment ℝ p q ∩ segment ℝ e₁.1 e₁.2).Nonempty → det2D (q - p) (e₁.2 - e₁.1) ≠ 0) ∧
        ((segment ℝ p q ∩ segment ℝ e₂.1 e₂.2).Nonempty → det2D (q - p) (e₂.2 - e₂.1) ≠ 0) :=
      fun p q hpq => ⟨bdry_trans_bg hBg₁ p q hpq, bdry_trans_bg hBg₂ p q hpq⟩

    obtain ⟨hLift_ac, hLift_abc, hLift_step⟩ :=
      coplanar_chain_step_to_direct_subtri polys₁ polys₂ i L₁ A B C L₂ c₁ k₁ c₂ k₂
        hCom hPrev hNext hNoVert hBg₁ hBg₂ hNePair hCover

    have lift_2d_chain :
        Relation.ReflTransGen (SymValid2DSubTriStep a b c e₁ e₂) [a, c] [a, b, c] →
        Relation.ReflTransGen SymAtomicRegularStep polys₁ polys₂ := by
      intro hCh
      rw [← hLift_ac, ← hLift_abc]
      have hGen : ∀ {chA chB : List (ℝ × ℝ)},
          Relation.ReflTransGen (SymValid2DSubTriStep a b c e₁ e₂) chA chB →
          Relation.ReflTransGen SymAtomicRegularStep
            (liftChainLink polys₁ i L₁ A B C L₂ chA)
            (liftChainLink polys₁ i L₁ A B C L₂ chB) := by
        intro chA chB h
        induction h using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | head hStep _ ih =>
            rcases hStep with hFwd | hBwd
            · have hAt := direct_subtriangle_to_atomic_step _ _ (hLift_step _ _ hFwd)
              exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (Or.inl hAt)) ih
            · have hAt := direct_subtriangle_to_atomic_step _ _ (hLift_step _ _ hBwd)
              exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (Or.inr hAt)) ih
      exact hGen hCh

    rcases hTwo hBg₁ hBg₂ hNePair hNe₁ hNe₂ with hDisj | hCross
    · exact lift_2d_chain
        (disjoint_two_chords_chain_2d a b c e₁ e₂ hD
          he₁_1 he₁_2 he₂_1 he₂_2 ha_e₁ hb_e₁ hc_e₁ ha_e₂ hb_e₂ hc_e₂
          hBdryTrans hDisj)
    · have hDetChords : det2D (e₁.2 - e₁.1) (e₂.2 - e₂.1) ≠ 0 := by
        rcases hCross with ⟨x₁₂, hx_int, hx_e₁, hx_e₂⟩
        have hx_T : x₁₂ ∈ T2D := hx_int.1
        unfold polyEdgeSeg2D at hx_e₁ hx_e₂
        rw [mem_segment_iff_icc] at hx_e₁ hx_e₂
        rcases hx_e₁ with ⟨α₁, ⟨hα₁0, hα₁1⟩, heq₁⟩
        rcases hx_e₂ with ⟨α₂, ⟨hα₂0, hα₂1⟩, heq₂⟩
        have h10 : α₁ ≠ 0 := by rintro rfl; simp at heq₁; subst heq₁; exact he₁_1 hx_T
        have h11 : α₁ ≠ 1 := by rintro rfl; simp at heq₁; subst heq₁; exact he₁_2 hx_T
        have h20 : α₂ ≠ 0 := by rintro rfl; simp at heq₂; subst heq₂; exact he₂_1 hx_T
        have h21 : α₂ ≠ 1 := by rintro rfl; simp at heq₂; subst heq₂; exact he₂_2 hx_T
        have hα₁_ioo : α₁ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hα₁0 (Ne.symm h10), lt_of_le_of_ne hα₁1 h11⟩
        have hα₂_ioo : α₂ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hα₂0 (Ne.symm h20), lt_of_le_of_ne hα₂1 h21⟩
        have hc₁ : c₁ < polys₁.length := hBg₁.1
        have hk₁ : k₁ < (polys₁[c₁]'hc₁).length := by
          have h := hBg₁.2.1
          rwa [getD_nil_eq polys₁ c₁ hc₁] at h
        have hc₂ : c₂ < polys₁.length := hBg₂.1
        have hk₂ : k₂ < (polys₁[c₂]'hc₂).length := by
          have h := hBg₂.2.1
          rwa [getD_nil_eq polys₁ c₂ hc₂] at h
        obtain ⟨hs₁_ioo, _, hpl₁⟩ := plCurve_edge_projXY (polys₁[c₁]'hc₁) k₁ hk₁ hα₁_ioo
        obtain ⟨hs₂_ioo, _, hpl₂⟩ := plCurve_edge_projXY (polys₁[c₂]'hc₂) k₂ hk₂ hα₂_ioo
        have hs_ne : (c₁, (k₁ : ℝ) + α₁) ≠ (c₂, (k₂ : ℝ) + α₂) := by
          intro heq_s
          have hc_eq : c₁ = c₂ := (Prod.mk.inj heq_s).1
          have hk_eq : k₁ = k₂ :=
            (nat_add_ioo_inj k₁ k₂ hα₁_ioo hα₂_ioo (Prod.mk.inj heq_s).2).1
          exact hNePair (Prod.ext hc_eq hk_eq)
        have hxy_eq : projXY (plCurve (polys₁[c₁]'hc₁) ((k₁ : ℝ) + α₁)) =
            projXY (plCurve (polys₁[c₂]'hc₂) ((k₂ : ℝ) + α₂)) := by
          rw [hpl₁, ← getD_nil_eq polys₁ c₁ hc₁, heq₁,
              hpl₂, ← getD_nil_eq polys₁ c₂ hc₂, heq₂]
        have hdet := (hReg₁.2.2.2 ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
          ((k₁ : ℝ) + α₁) hs₁_ioo ((k₂ : ℝ) + α₂) hs₂_ioo hs_ne hxy_eq).1
        dsimp only at hdet
        rw [getElem_eq_getD_zero (polys₁[c₁]'hc₁) k₁ hk₁,
            getElem_eq_getD_zero (polys₁[c₁]'hc₁) ((k₁ + 1) % _) _,
            ← getD_nil_eq polys₁ c₁ hc₁,
            getElem_eq_getD_zero (polys₁[c₂]'hc₂) k₂ hk₂,
            getElem_eq_getD_zero (polys₁[c₂]'hc₂) ((k₂ + 1) % _) _,
            ← getD_nil_eq polys₁ c₂ hc₂] at hdet
        exact hdet

      have hPeel := crossing_two_chords_peel_2d a b c e₁ e₂ hD
        he₁_1 he₁_2 he₂_1 he₂_2 ha_e₁ hb_e₁ hc_e₁ ha_e₂ hb_e₂ hc_e₂
        hBdryTrans hDetChords hCross
      rcases hPeel with h1Step | ⟨pStar, hpStar_int, hDpStar, hpStar_e₁, hpStar_e₂,
        hStarTrans, hDisjStar, hStep_pbc, hStep_abp⟩
      · exact lift_2d_chain (Relation.ReflTransGen.single (Or.inl h1Step))
      · have hpStar_T : pStar ∈ T2D := hpStar_int.1
        have hSubHull : triHull2D (a, pStar, c) ⊆ T2D := by
          unfold triHull2D
          dsimp only
          apply convexHull_min _ (convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)))
          intro z hz
          rcases hz with rfl | rfl | rfl
          · exact ha_mem
          · exact hpStar_T
          · exact hc_mem
        have hSubInt : triInt2D (a, pStar, c) ⊆ triInt2D (a, b, c) :=
          triInt2D_sub_of_mem a b c pStar hD hDpStar hpStar_int
        have hBdryStarAll : ∀ p q : ℝ × ℝ,
            (p, q) ∈ ([(a, c), (a, pStar), (pStar, c)] : List ((ℝ × ℝ) × (ℝ × ℝ))) →
            ((segment ℝ p q ∩ segment ℝ e₁.1 e₁.2).Nonempty → det2D (q - p) (e₁.2 - e₁.1) ≠ 0) ∧
            ((segment ℝ p q ∩ segment ℝ e₂.1 e₂.2).Nonempty → det2D (q - p) (e₂.2 - e₂.1) ≠ 0) := by
          intro p q hpq
          rcases List.mem_cons.mp hpq with h_ac | h_rest
          · rcases Prod.mk.inj h_ac with ⟨rfl, rfl⟩
            exact hBdryTrans a c (by simp)
          · exact hStarTrans p q h_rest
        have hSubChain : Relation.ReflTransGen (SymValid2DSubTriStep a pStar c e₁ e₂)
            [a, c] [a, pStar, c] :=
          disjoint_two_chords_chain_2d a pStar c e₁ e₂ hDpStar
            (fun h => he₁_1 (hSubHull h)) (fun h => he₁_2 (hSubHull h))
            (fun h => he₂_1 (hSubHull h)) (fun h => he₂_2 (hSubHull h))
            ha_e₁ hpStar_e₁ hc_e₁ ha_e₂ hpStar_e₂ hc_e₂
            hBdryStarAll hDisjStar
        have upgrade_chain : ∀ {ch : List (ℝ × ℝ)},
            Valid2DChain a pStar c e₁ e₂ ch → Valid2DChain a b c e₁ e₂ ch := by
          intro ch ⟨hSimp, ⟨mid, hch, hmid⟩, hSegs⟩
          refine ⟨hSimp, ⟨mid, hch, ?_⟩, hSegs⟩
          intro v hv
          obtain ⟨hv_loc, hv_e₁, hv_e₂⟩ := hmid v hv
          refine ⟨?_, hv_e₁, hv_e₂⟩
          rcases hv_loc with rfl | hv_int
          · exact Or.inr hpStar_int
          · exact Or.inr (hSubInt hv_int)
        have upgrade_step : ∀ {ch₁ ch₂ : List (ℝ × ℝ)},
            Valid2DSubTriStep a pStar c e₁ e₂ ch₁ ch₂ →
            Valid2DSubTriStep a b c e₁ e₂ ch₁ ch₂ := by
          intro ch₁ ch₂ ⟨hC₁, hC₂, hRest⟩
          exact ⟨upgrade_chain hC₁, upgrade_chain hC₂, hRest⟩
        have upgrade_sym_chain : ∀ {ch₁ ch₂ : List (ℝ × ℝ)},
            Relation.ReflTransGen (SymValid2DSubTriStep a pStar c e₁ e₂) ch₁ ch₂ →
            Relation.ReflTransGen (SymValid2DSubTriStep a b c e₁ e₂) ch₁ ch₂ := by
          intro ch₁ ch₂ h
          induction h using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | head hSt _ ih =>
              rcases hSt with hF | hB
              · exact Relation.ReflTransGen.trans
                  (Relation.ReflTransGen.single (Or.inl (upgrade_step hF))) ih
              · exact Relation.ReflTransGen.trans
                  (Relation.ReflTransGen.single (Or.inr (upgrade_step hB))) ih
        have hCh1 : Relation.ReflTransGen (SymValid2DSubTriStep a b c e₁ e₂)
            [a, c] [a, pStar, c] := upgrade_sym_chain hSubChain
        have hCh2 : Relation.ReflTransGen (SymValid2DSubTriStep a b c e₁ e₂)
            [a, pStar, c] [a, pStar, b, c] :=
          Relation.ReflTransGen.single (Or.inl hStep_pbc)
        have hCh3 : Relation.ReflTransGen (SymValid2DSubTriStep a b c e₁ e₂)
            [a, pStar, b, c] [a, b, c] :=
          Relation.ReflTransGen.single (Or.inr hStep_abp)
        exact lift_2d_chain
          (Relation.ReflTransGen.trans hCh1 (Relation.ReflTransGen.trans hCh2 hCh3))

  · have hAtMostOne : ∀ c_a k_a c_b k_b : ℕ,
        IsNonIncBgEdgeIdx polys₁ i L₁.length c_a k_a →
        IsNonIncBgEdgeIdx polys₁ i L₁.length c_b k_b →
        (polyEdgeSeg2D polys₁ c_a k_a ∩ T2D).Nonempty →
        (polyEdgeSeg2D polys₁ c_b k_b ∩ T2D).Nonempty →
        (c_a, k_a) = (c_b, k_b) := by
      intro c_a k_a c_b k_b hBg_a hBg_b hNe_a hNe_b
      by_contra hne_ab
      rcases hCover c_a k_a hBg_a hNe_a with ha1 | ha2 <;>
        rcases hCover c_b k_b hBg_b hNe_b with hb1 | hb2
      · exact hne_ab (ha1.trans hb1.symm)
      · have hca : c_a = c₁ := (Prod.mk.inj ha1).1
        have hka : k_a = k₁ := (Prod.mk.inj ha1).2
        have hcb : c_b = c₂ := (Prod.mk.inj hb2).1
        have hkb : k_b = k₂ := (Prod.mk.inj hb2).2
        subst hca; subst hka; subst hcb; subst hkb
        exact hTwoAct ⟨hBg_a, hNe_a, hBg_b, hNe_b, hne_ab⟩
      · have hca : c_a = c₂ := (Prod.mk.inj ha2).1
        have hka : k_a = k₂ := (Prod.mk.inj ha2).2
        have hcb : c_b = c₁ := (Prod.mk.inj hb1).1
        have hkb : k_b = k₁ := (Prod.mk.inj hb1).2
        subst hca; subst hka; subst hcb; subst hkb
        exact hTwoAct ⟨hBg_b, hNe_b, hBg_a, hNe_a, Ne.symm hne_ab⟩
      · exact hne_ab (ha2.trans hb2.symm)
    have hDir : DirectSubTriStep polys₁ polys₂ :=
      ⟨i, L₁, A, B, C, L₂, hCom, hPrev, hNext, Or.inr ⟨hNoVert, Or.inl hAtMostOne⟩⟩
    exact Relation.ReflTransGen.single (Or.inl (direct_subtriangle_to_atomic_step polys₁ polys₂ hDir))


theorem pl_isotopy_to_atomic_regular_steps (polys₁ polys₂ : List (List R3))
    (hReg₁ : IsRegularPolygonalLink polys₁)
    (hReg₂ : IsRegularPolygonalLink polys₂)
    (hIso : PLLinkIsotopic polys₁ polys₂) :
    Relation.ReflTransGen SymAtomicRegularStep polys₁ polys₂ :=
by
  have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
      L.getD c [] = L[c]'hc := by
    intro L c hc
    simp [List.getD, List.getElem?_eq_getElem hc]

  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have inLinkBall_refl : ∀ (F : List (List R3)) {r : ℝ}, 0 < r → InLinkBall F r F := by
    intro F r hr
    refine ⟨⟨rfl, fun _ => rfl⟩, ?_⟩
    intro c _ k _
    simpa [sub_self] using hr

  have inLinkBall_mono : ∀ {F G : List (List R3)} {r₁ r₂ : ℝ},
      r₁ ≤ r₂ → InLinkBall F r₁ G → InLinkBall F r₂ G := by
    intro F G r₁ r₂ hle ⟨hShape, hDist⟩
    exact ⟨hShape, fun c hc k hk => lt_of_lt_of_le (hDist c hc k hk) hle⟩

  have getD_cyclicShift_mod : ∀ (v : R3) (vs : List R3) (m : ℕ),
      (vs ++ [v]).getD (m % (vs.length + 1)) 0 =
        (v :: vs).getD ((m + 1) % (vs.length + 1)) 0 := by
    intro v vs m
    set n := vs.length + 1
    have h1 : m % n < (vs ++ [v]).length := by
      simp only [List.length_append, List.length_singleton]
      exact Nat.mod_lt m (Nat.succ_pos vs.length)
    have h2 : (m + 1) % n < (v :: vs).length :=
      Nat.mod_lt (m + 1) (Nat.succ_pos vs.length)
    rw [← getElem_eq_getD_zero _ _ h1, ← getElem_eq_getD_zero _ _ h2]
    by_cases hr : m % n < vs.length
    · have hmod1 : (m + 1) % n = m % n + 1 := by
        rw [← Nat.mod_add_mod m n 1, Nat.mod_eq_of_lt (by omega : m % n + 1 < n)]
      simp only [List.getElem_append_left hr, hmod1, List.getElem_cons_succ]
    · have hr_eq : m % n = vs.length := by
        have := Nat.mod_lt m (show 0 < n by omega)
        omega
      have hmod1 : (m + 1) % n = 0 := by
        rw [← Nat.mod_add_mod m n 1, hr_eq]
        exact Nat.mod_self n
      simp only [hr_eq, List.getElem_append_right (le_refl vs.length), Nat.sub_self,
        List.getElem_cons_zero, hmod1]

  have plCurve_Ico_eq : ∀ (V : List R3) (h : V.length ≠ 0) (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
      plCurve V t =
        (1 - (t - ((Int.floor t).toNat : ℝ))) •
          V.getD ((Int.floor t).toNat % V.length) 0 +
        (t - ((Int.floor t).toNat : ℝ)) •
          V.getD (((Int.floor t).toNat + 1) % V.length) 0 := by
    intro V h t ht
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hfl : Int.floor (t / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht.1 hn_pos.le, (div_lt_one hn_pos).mpr ht.2⟩
    unfold plCurve
    rw [dif_neg h]
    dsimp only
    have hs : t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) = t := by
      rw [hfl]
      simp
    simp only [hs, getElem_eq_getD_zero]

  let shiftParam : ℕ → ℝ → ℝ := fun n s =>
    if s + 1 < (n : ℝ) then s + 1 else s + 1 - (n : ℝ)
  let unshiftParam : ℕ → ℝ → ℝ := fun n t =>
    if 1 ≤ t then t - 1 else t - 1 + (n : ℝ)

  have shiftParam_mem : ∀ {n : ℕ}, 1 ≤ n → ∀ {s : ℝ},
      s ∈ Set.Ico (0 : ℝ) (n : ℝ) → shiftParam n s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
    intro n hn s ⟨hs0, hsn⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [shiftParam]
    split_ifs with hlt <;> exact ⟨by linarith, by linarith⟩

  have unshiftParam_mem : ∀ {n : ℕ}, 1 ≤ n → ∀ {t : ℝ},
      t ∈ Set.Ico (0 : ℝ) (n : ℝ) → unshiftParam n t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
    intro n hn t ⟨ht0, htn⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [unshiftParam]
    split_ifs with hle <;> exact ⟨by linarith, by linarith⟩

  have unshift_shift : ∀ {n : ℕ}, 1 ≤ n → ∀ {s : ℝ},
      s ∈ Set.Ico (0 : ℝ) (n : ℝ) → unshiftParam n (shiftParam n s) = s := by
    intro n hn s ⟨hs0, hsn⟩
    dsimp only [shiftParam, unshiftParam]
    split_ifs <;> linarith

  have shift_unshift : ∀ {n : ℕ}, 1 ≤ n → ∀ {t : ℝ},
      t ∈ Set.Ico (0 : ℝ) (n : ℝ) → shiftParam n (unshiftParam n t) = t := by
    intro n hn t ⟨ht0, htn⟩
    dsimp only [shiftParam, unshiftParam]
    split_ifs <;> linarith

  have shiftParam_nat : ∀ {n : ℕ} (k : ℕ), k < n →
      shiftParam n (k : ℝ) = (((k + 1) % n : ℕ) : ℝ) := by
    intro n k hk
    dsimp only [shiftParam]
    by_cases hk1 : k + 1 < n
    · have hk1_r : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hk1
      rw [if_pos hk1_r, Nat.mod_eq_of_lt hk1]
      push_cast
      ring
    · have hkeq : k + 1 = n := by omega
      have hnot : ¬ ((k : ℝ) + 1 < (n : ℝ)) := by
        have : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
        linarith
      rw [if_neg hnot, hkeq, Nat.mod_self]
      have : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
      simp [this]

  have shiftParam_Ioo : ∀ {n : ℕ} (k : ℕ), k < n → ∀ {s : ℝ},
      s ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) →
      shiftParam n s ∈
        Set.Ioo (((k + 1) % n : ℕ) : ℝ) ((((k + 1) % n : ℕ) : ℝ) + 1) := by
    intro n k hk s ⟨hlo, hhi⟩
    dsimp only [shiftParam]
    by_cases hk1 : k + 1 < n
    · have hk2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
      rw [if_pos (by linarith), Nat.mod_eq_of_lt hk1]
      push_cast
      exact ⟨by linarith, by linarith⟩
    · have hkeq : k + 1 = n := by omega
      have hkeq_r : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
      rw [if_neg (by linarith), hkeq, Nat.mod_self]
      push_cast
      exact ⟨by linarith, by linarith⟩

  have plCurve_cyclicShift_Ico : ∀ (v : R3) (vs : List R3) (s : ℝ),
      s ∈ Set.Ico (0 : ℝ) ((vs.length + 1 : ℕ) : ℝ) →
      plCurve (vs ++ [v]) s = plCurve (v :: vs) (shiftParam (vs.length + 1) s) := by
    intro v vs s hs
    set n := vs.length + 1
    have hlen₂ : (vs ++ [v]).length = n := by simp [n]
    have hlen₁ : (v :: vs).length = n := by simp [n]
    have hn_ne₂ : (vs ++ [v]).length ≠ 0 := by omega
    have hn_ne₁ : (v :: vs).length ≠ 0 := by omega
    have hs_mem₂ : s ∈ Set.Ico (0 : ℝ) ((vs ++ [v]).length : ℝ) := by simpa [hlen₂] using hs
    have hsh_mem : shiftParam n s ∈ Set.Ico (0 : ℝ) (n : ℝ) := shiftParam_mem (by omega) hs
    have hsh_mem₁ : shiftParam n s ∈ Set.Ico (0 : ℝ) ((v :: vs).length : ℝ) := by
      simpa [hlen₁] using hsh_mem
    rw [plCurve_Ico_eq (vs ++ [v]) hn_ne₂ s hs_mem₂,
        plCurve_Ico_eq (v :: vs) hn_ne₁ (shiftParam n s) hsh_mem₁]
    have hz_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
    have hz_lt : Int.floor s < (n : ℤ) := by
      rw [Int.floor_lt]
      simpa using hs.2
    set k : ℕ := (Int.floor s).toNat
    have hk_cast_z : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hz_nonneg
    have hk_lt : k < n := by omega
    have hk_le_s : (k : ℝ) ≤ s := by
      have := Int.floor_le s
      exact_mod_cast (hk_cast_z.symm ▸ this)
    have hs_lt_k1 : s < (k : ℝ) + 1 := by
      have := Int.lt_floor_add_one s
      exact_mod_cast (hk_cast_z.symm ▸ this)
    dsimp only [shiftParam]
    by_cases hlt : s + 1 < (n : ℝ)
    · rw [if_pos hlt]
      have hfl1 : (Int.floor (s + 1)).toNat = k + 1 := by
        rw [Int.floor_add_one, ← hk_cast_z]
        omega
      have hα : s + 1 - (((Int.floor (s + 1)).toNat : ℕ) : ℝ) = s - (k : ℝ) := by
        rw [hfl1]
        push_cast
        ring
      have hv0 : (vs ++ [v]).getD (k % (vs ++ [v]).length) 0 =
          (v :: vs).getD ((Int.floor (s + 1)).toNat % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hfl1]
        exact getD_cyclicShift_mod v vs k
      have hv1 : (vs ++ [v]).getD ((k + 1) % (vs ++ [v]).length) 0 =
          (v :: vs).getD (((Int.floor (s + 1)).toNat + 1) % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hfl1]
        exact getD_cyclicShift_mod v vs (k + 1)
      rw [hα, hv0, hv1]
    · rw [if_neg hlt]
      have hkeq : k + 1 = n := by
        by_contra hne
        have hk2 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
        linarith
      have hkeq_r : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkeq
      have hfl0 : Int.floor (s + 1 - (n : ℝ)) = 0 := by
        rw [Int.floor_eq_zero_iff]
        exact ⟨by linarith, by linarith⟩
      have hnat0 : (Int.floor (s + 1 - (n : ℝ))).toNat = 0 := by simp [hfl0]
      have hα : s + 1 - (n : ℝ) - (((Int.floor (s + 1 - (n : ℝ))).toNat : ℕ) : ℝ) = s - (k : ℝ) := by
        rw [hnat0]
        simp only [Nat.cast_zero, sub_zero]
        linarith
      have hv0 : (vs ++ [v]).getD (k % (vs ++ [v]).length) 0 =
          (v :: vs).getD ((Int.floor (s + 1 - (n : ℝ))).toNat % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hnat0, ← hkeq]
        have h := getD_cyclicShift_mod v vs k
        simpa only [n, hkeq, Nat.mod_self, Nat.zero_mod] using h
      have hv1 : (vs ++ [v]).getD ((k + 1) % (vs ++ [v]).length) 0 =
          (v :: vs).getD (((Int.floor (s + 1 - (n : ℝ))).toNat + 1) % (v :: vs).length) 0 := by
        rw [hlen₂, hlen₁, hnat0, hkeq, Nat.mod_self]
        simpa only [n, Nat.zero_mod, Nat.zero_add] using getD_cyclicShift_mod v vs 0
      rw [hα, hv0, hv1]

  have isRegularPolygonalLink_of_cyclicShift : ∀ {A B : List (List R3)}
      (hRegA : IsRegularPolygonalLink A)
      (hlen : A.length = B.length)
      (i : Fin A.length)
      (hOther : ∀ j : Fin A.length, j ≠ i → A[j.val]'j.isLt = B[j.val]'(hlen ▸ j.isLt))
      (hShift : CyclicShiftStep (A[i.val]'i.isLt) (B[i.val]'(hlen ▸ i.isLt))),
      IsRegularPolygonalLink B := by
    intro A B hRegA hlen i hOther ⟨v, vs, hAi, hBi⟩
    set n := vs.length + 1
    have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
    have hlen_comp : ∀ j : Fin B.length,
        (B[j.val]'j.isLt).length = (A[j.val]'(hlen.symm ▸ j.isLt)).length := by
      intro j
      by_cases hj : j.val = i.val
      · have hjA : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) = i := Fin.ext hj
        have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        simp [hA_eq, hB_eq]
      · have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hlen_n_A : (A[i.val]'i.isLt).length = n := by simp [hAi, n]
    have hlen_n_B : (B[i.val]'(hlen ▸ i.isLt)).length = n := by simp [hBi, n]
    let Φ : Fin B.length → ℝ → ℝ := fun j s =>
      if j.val = i.val then shiftParam n s else s
    let Φ_inv : Fin A.length → ℝ → ℝ := fun j t =>
      if j.val = i.val then unshiftParam n t else t
    have hΦ_mem : ∀ (j : Fin B.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
        Φ j s ∈ Set.Ico (0 : ℝ) ((A[j.val]'(hlen.symm ▸ j.isLt)).length : ℝ) := by
      intro j s hs
      dsimp only [Φ]
      split_ifs with hj
      · have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
          have hB_eq : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
          simpa [hB_eq] using hs
        have hA_eq : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
        simpa [hA_eq] using shiftParam_mem hn1 hs'
      · simpa [hlen_comp j] using hs
    have hΦ_inv_mem : ∀ (j : Fin A.length) {t : ℝ},
        t ∈ Set.Ico (0 : ℝ) ((A[j.val]'j.isLt).length : ℝ) →
        Φ_inv j t ∈ Set.Ico (0 : ℝ) ((B[j.val]'(hlen ▸ j.isLt)).length : ℝ) := by
      intro j t ht
      dsimp only [Φ_inv]
      split_ifs with hj
      · have ht' : t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
          have hA_eq : (A[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_A
          simpa [hA_eq] using ht
        have hB_eq : (B[j.val]'(hlen ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_B
        simpa [hB_eq] using unshiftParam_mem hn1 ht'
      · have hne : j ≠ i := fun heq => hj (congrArg Fin.val heq)
        simpa [← hOther j hne] using ht
    have hΦ_left : ∀ (j : Fin B.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
        Φ_inv ⟨j.val, hlen.symm ▸ j.isLt⟩ (Φ j s) = s := by
      intro j s hs
      dsimp only [Φ, Φ_inv]
      split_ifs with hj
      · have hs' : s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
          have hB_eq : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
          simpa [hB_eq] using hs
        exact unshift_shift hn1 hs'
      · rfl
    have hΦ_curve : ∀ (j : Fin B.length) {s : ℝ},
        s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) →
        plCurve (B[j.val]'j.isLt) s =
          plCurve (A[j.val]'(hlen.symm ▸ j.isLt)) (Φ j s) := by
      intro j s hs
      dsimp only [Φ]
      split_ifs with hj
      · have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        have hs' : s ∈ Set.Ico (0 : ℝ) ((vs.length + 1 : ℕ) : ℝ) := by simpa [hB_eq, n] using hs
        rw [hB_eq, hA_eq]
        exact plCurve_cyclicShift_Ico v vs s hs'
      · have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hΦ_img : ∀ (j : Fin B.length),
        plPolyImage (B[j.val]'j.isLt) = plPolyImage (A[j.val]'(hlen.symm ▸ j.isLt)) := by
      intro j
      ext x
      simp only [plPolyImage, Set.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨Φ j s, hΦ_mem j hs, (hΦ_curve j hs).symm⟩
      · rintro ⟨t, ht, rfl⟩
        let jA : Fin A.length := ⟨j.val, hlen.symm ▸ j.isLt⟩
        let s := Φ_inv jA t
        have hs : s ∈ Set.Ico (0 : ℝ) ((B[j.val]'j.isLt).length : ℝ) := hΦ_inv_mem jA ht
        refine ⟨s, hs, ?_⟩
        rw [hΦ_curve j hs]
        have h_inv_r : Φ j s = t := by
          dsimp only [Φ, s, Φ_inv, jA]
          split_ifs with hj
          · have ht' : t ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
              have hA_eq : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
              simpa [hA_eq] using ht
            exact shift_unshift hn1 ht'
          · rfl
        rw [h_inv_r]
    let κ : ∀ (j : Fin B.length), Fin (B[j.val]'j.isLt).length →
        Fin (A[j.val]'(hlen.symm ▸ j.isLt)).length := fun j k =>
      if hj : j.val = i.val then
        ⟨(k.val + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length,
          Nat.mod_lt _ (by rw [← hlen_comp j]; exact Nat.zero_lt_of_lt k.isLt)⟩
      else
        ⟨k.val, hlen_comp j ▸ k.isLt⟩
    have hκ_vert : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length),
        (B[j.val]'j.isLt)[k.val]'k.isLt =
          (A[j.val]'(hlen.symm ▸ j.isLt))[(κ j k).val]'(κ j k).isLt := by
      intro j k
      rw [getElem_eq_getD_zero, getElem_eq_getD_zero]
      let kv : ℕ := k.val
      dsimp only [κ]
      split_ifs with hj
      · change (B[j.val]'j.isLt).getD kv 0 =
          (A[j.val]'(hlen.symm ▸ j.isLt)).getD ((kv + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length) 0
        have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        have hk_lt_n : kv < n := by simpa [kv, hB_eq, n] using k.isLt
        have hmod : kv % n = kv := Nat.mod_eq_of_lt hk_lt_n
        rw [hB_eq, hA_eq]
        simpa only [List.length_cons, n, hmod] using getD_cyclicShift_mod v vs kv
      · change (B[j.val]'j.isLt).getD kv 0 = (A[j.val]'(hlen.symm ▸ j.isLt)).getD kv 0
        have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hκ_next : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length),
        (B[j.val]'j.isLt)[(k.val + 1) % (B[j.val]'j.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          (A[j.val]'(hlen.symm ▸ j.isLt))[((κ j k).val + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (κ j k).isLt)) := by
      intro j k
      rw [getElem_eq_getD_zero, getElem_eq_getD_zero]
      let kv : ℕ := k.val
      dsimp only [κ]
      split_ifs with hj
      · change (B[j.val]'j.isLt).getD ((kv + 1) % (B[j.val]'j.isLt).length) 0 =
          (A[j.val]'(hlen.symm ▸ j.isLt)).getD
            (((kv + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length + 1) %
              (A[j.val]'(hlen.symm ▸ j.isLt)).length) 0
        have hA_eq : A[j.val]'(hlen.symm ▸ j.isLt) = v :: vs := by simpa [hj] using hAi
        have hB_eq : B[j.val]'j.isLt = vs ++ [v] := by simpa [hj] using hBi
        have hmod2 : ((kv + 1) % n + 1) % n = (kv + 1 + 1) % n := Nat.mod_add_mod (kv + 1) n 1
        rw [hB_eq, hA_eq]
        have hlen_app : (vs ++ [v]).length = n := by simp [n]
        have hlen_cons : (v :: vs).length = n := by simp [n]
        rw [hlen_app, hlen_cons, hmod2]
        exact getD_cyclicShift_mod v vs (kv + 1)
      · change (B[j.val]'j.isLt).getD ((kv + 1) % (B[j.val]'j.isLt).length) 0 =
          (A[j.val]'(hlen.symm ▸ j.isLt)).getD ((kv + 1) % (A[j.val]'(hlen.symm ▸ j.isLt)).length) 0
        have hne : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := fun heq => hj (congrArg Fin.val heq)
        rw [hOther _ hne]
    have hκ_param : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length),
        ((κ j k).val : ℝ) = Φ j (k.val : ℝ) := by
      intro j k
      dsimp only [κ, Φ]
      split_ifs with hj
      · have hA_len : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
        have hB_len : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
        have hk_n : k.val < n := hB_len ▸ k.isLt
        simpa [hA_len] using (shiftParam_nat k.val hk_n).symm
      · rfl
    have hκ_Ioo : ∀ (j : Fin B.length) (k : Fin (B[j.val]'j.isLt).length) {s : ℝ},
        s ∈ Set.Ioo (k.val : ℝ) ((k.val : ℝ) + 1) →
        Φ j s ∈ Set.Ioo (((κ j k).val : ℝ)) (((κ j k).val : ℝ) + 1) := by
      intro j k s hs
      dsimp only [κ, Φ]
      split_ifs with hj
      · have hA_len : (A[j.val]'(hlen.symm ▸ j.isLt)).length = n := by simpa [hj] using hlen_n_A
        have hB_len : (B[j.val]'j.isLt).length = n := by simpa [hj] using hlen_n_B
        have hk_n : k.val < n := hB_len ▸ k.isLt
        simpa [hA_len] using shiftParam_Ioo k.val hk_n hs
      · exact hs
    rcases hRegA with ⟨⟨hLen1, hSimpleA, hDisjA⟩, hNonVertA, hVertAvoidA, hTransA⟩
    refine ⟨⟨hlen ▸ hLen1, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro P hP
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hP
      let j : Fin B.length := ⟨m, hm⟩
      have hSA := hSimpleA (A[m]'(hlen.symm ▸ hm)) (List.getElem_mem _)
      refine ⟨(hlen_comp j).symm ▸ hSA.1, ?_⟩
      intro s hs t ht heq
      rw [hΦ_curve j hs, hΦ_curve j ht] at heq
      have hΦ_eq := hSA.2 (Φ j s) (hΦ_mem j hs) (Φ j t) (hΦ_mem j ht) heq
      have hinv := congrArg (Φ_inv ⟨j.val, hlen.symm ▸ j.isLt⟩) hΦ_eq
      rwa [hΦ_left j hs, hΦ_left j ht] at hinv
    · intro j₁ j₂ hjne
      rw [hΦ_img j₁, hΦ_img j₂]
      exact hDisjA ⟨j₁.val, hlen.symm ▸ j₁.isLt⟩ ⟨j₂.val, hlen.symm ▸ j₂.isLt⟩
        (fun heq => by
          have hv := congrArg Fin.val heq
          exact hjne (Fin.ext hv))
    · intro P hP k
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hP
      let j : Fin B.length := ⟨m, hm⟩
      rw [hκ_vert j k, hκ_next j k]
      exact hNonVertA (A[m]'(hlen.symm ▸ hm)) (List.getElem_mem _) (κ j k)
    · intro a k b s hs hxy
      rw [hκ_vert a k, hΦ_curve b hs] at hxy
      obtain ⟨habA, hs_eq⟩ := hVertAvoidA
        ⟨a.val, hlen.symm ▸ a.isLt⟩ (κ a k)
        ⟨b.val, hlen.symm ▸ b.isLt⟩ (Φ b s) (hΦ_mem b hs) hxy
      have hab : a = b := by
        have hv := congrArg Fin.val habA
        exact Fin.ext hv
      subst hab
      rw [hκ_param a k] at hs_eq
      have hk_mem : (k.val : ℝ) ∈ Set.Ico (0 : ℝ) ((B[a.val]'a.isLt).length : ℝ) :=
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr k.isLt⟩
      have hinv := congrArg (Φ_inv ⟨a.val, hlen.symm ▸ a.isLt⟩) hs_eq.symm
      rw [hΦ_left a hs, hΦ_left a hk_mem] at hinv
      exact ⟨rfl, hinv.symm⟩
    · intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hxy
      have hs₁_Ico : s₁ ∈ Set.Ico (0 : ℝ) ((B[i₁.val]'i₁.isLt).length : ℝ) := by
        have hk₁_r : (k₁.val : ℝ) + 1 ≤ ((B[i₁.val]'i₁.isLt).length : ℝ) := by
          exact_mod_cast k₁.isLt
        exact ⟨le_trans (Nat.cast_nonneg _) hs₁.1.le, lt_of_lt_of_le hs₁.2 hk₁_r⟩
      have hs₂_Ico : s₂ ∈ Set.Ico (0 : ℝ) ((B[i₂.val]'i₂.isLt).length : ℝ) := by
        have hk₂_r : (k₂.val : ℝ) + 1 ≤ ((B[i₂.val]'i₂.isLt).length : ℝ) := by
          exact_mod_cast k₂.isLt
        exact ⟨le_trans (Nat.cast_nonneg _) hs₂.1.le, lt_of_lt_of_le hs₂.2 hk₂_r⟩
      have hne' : (i₁.val, Φ i₁ s₁) ≠ (i₂.val, Φ i₂ s₂) := by
        intro heq
        apply hne
        have hi_eq : i₁ = i₂ := Fin.ext (Prod.mk.inj heq).1
        subst hi_eq
        have hinv := congrArg (Φ_inv ⟨i₁.val, hlen.symm ▸ i₁.isLt⟩) (Prod.mk.inj heq).2
        rw [hΦ_left i₁ hs₁_Ico, hΦ_left i₁ hs₂_Ico] at hinv
        exact Prod.ext rfl hinv
      rw [hΦ_curve i₁ hs₁_Ico, hΦ_curve i₂ hs₂_Ico] at hxy
      obtain ⟨hdet, h3⟩ := hTransA
        ⟨i₁.val, hlen.symm ▸ i₁.isLt⟩ ⟨i₂.val, hlen.symm ▸ i₂.isLt⟩
        (κ i₁ k₁) (κ i₂ k₂)
        (Φ i₁ s₁) (hκ_Ioo i₁ k₁ hs₁)
        (Φ i₂ s₂) (hκ_Ioo i₂ k₂ hs₂)
        hne' hxy
      refine ⟨?_, ?_⟩
      · simpa only [hκ_vert i₁ k₁, hκ_next i₁ k₁, hκ_vert i₂ k₂, hκ_next i₂ k₂] using hdet
      · intro i₃ s₃ hs₃ hxy₃
        rw [hΦ_curve i₃ hs₃, hΦ_curve i₁ hs₁_Ico] at hxy₃
        rcases h3 ⟨i₃.val, hlen.symm ▸ i₃.isLt⟩ (Φ i₃ s₃) (hΦ_mem i₃ hs₃) hxy₃ with
          ⟨hi_eq, hs_eq⟩ | ⟨hi_eq, hs_eq⟩
        · left
          have hi₃₁ : i₃ = i₁ := by
            have hv := congrArg Fin.val hi_eq
            exact Fin.ext hv
          subst hi₃₁
          have hinv := congrArg (Φ_inv ⟨i₃.val, hlen.symm ▸ i₃.isLt⟩) hs_eq
          rw [hΦ_left i₃ hs₃, hΦ_left i₃ hs₁_Ico] at hinv
          exact ⟨rfl, hinv⟩
        · right
          have hi₃₂ : i₃ = i₂ := by
            have hv := congrArg Fin.val hi_eq
            exact Fin.ext hv
          subst hi₃₂
          have hinv := congrArg (Φ_inv ⟨i₃.val, hlen.symm ▸ i₃.isLt⟩) hs_eq
          rw [hΦ_left i₃ hs₃, hΦ_left i₃ hs₂_Ico] at hinv
          exact ⟨rfl, hinv⟩

  have exists_shifted_inLinkBall : ∀ {A C : List (List R3)}
      (hlen : A.length = C.length) (i : Fin A.length)
      (hOther : ∀ j : Fin A.length, j ≠ i → A[j.val]'j.isLt = C[j.val]'(hlen ▸ j.isLt))
      (hShift : CyclicShiftStep (A[i.val]'i.isLt) (C[i.val]'(hlen ▸ i.isLt)))
      {r : ℝ} {A_tmp : List (List R3)},
      InLinkBall A r A_tmp →
      IsRegularPolygonalLink A_tmp →
      ∃ C_tmp : List (List R3),
        InLinkBall C r C_tmp ∧
        IsRegularPolygonalLink C_tmp ∧
        AtomicRegularStep A_tmp C_tmp := by
    intro A C hlen i hOther ⟨v, vs, hAi, hCi⟩ r A_tmp ⟨⟨hAtmp_len, hAtmp_clen⟩, hAtmp_dist⟩ hRegAtmp
    have hi_tmp : i.val < A_tmp.length := by omega
    have hPtmp_len : (A_tmp[i.val]'hi_tmp).length = vs.length + 1 := by
      have h1 := hAtmp_clen i.val
      rw [getD_nil_eq A_tmp i.val hi_tmp, getD_nil_eq A i.val i.isLt, hAi] at h1
      simpa using h1
    cases hPtmp : A_tmp[i.val]'hi_tmp with
    | nil =>
        rw [hPtmp] at hPtmp_len
        simp at hPtmp_len
    | cons v' vs' =>
        have hvs'_len : vs'.length = vs.length := by
          rw [hPtmp] at hPtmp_len
          simpa using hPtmp_len
        let C_tmp : List (List R3) := A_tmp.set i.val (vs' ++ [v'])
        have hCtmp_len_A : C_tmp.length = A_tmp.length := List.length_set
        have hlen_tmp : A_tmp.length = C_tmp.length := hCtmp_len_A.symm
        let i_tmp : Fin A_tmp.length := ⟨i.val, hi_tmp⟩
        have hOther_tmp : ∀ j : Fin A_tmp.length, j ≠ i_tmp →
            A_tmp[j.val]'j.isLt = C_tmp[j.val]'(hlen_tmp ▸ j.isLt) := by
          intro j hj
          have hne : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
          simp [C_tmp, hne]
        have hShift_tmp : CyclicShiftStep
            (A_tmp[i_tmp.val]'i_tmp.isLt) (C_tmp[i_tmp.val]'(hlen_tmp ▸ i_tmp.isLt)) :=
          ⟨v', vs', hPtmp, by simp [C_tmp, i_tmp]⟩
        have hRegCtmp : IsRegularPolygonalLink C_tmp :=
          isRegularPolygonalLink_of_cyclicShift hRegAtmp hlen_tmp i_tmp hOther_tmp hShift_tmp
        have hStep : AtomicRegularStep A_tmp C_tmp :=
          AtomicRegularStep.cyclicShift hRegAtmp hRegCtmp hlen_tmp i_tmp hOther_tmp hShift_tmp
        refine ⟨C_tmp, ⟨⟨by rw [hCtmp_len_A, hAtmp_len, hlen], ?_⟩, ?_⟩, hRegCtmp, hStep⟩
        · intro c
          by_cases hc : c < C.length
          · have hcA : c < A.length := by omega
            have hcAtmp : c < A_tmp.length := by omega
            have hcCtmp : c < C_tmp.length := by omega
            rw [getD_nil_eq C_tmp c hcCtmp, getD_nil_eq C c hc]
            by_cases hci : c = i.val
            · have hCt : C_tmp[c]'hcCtmp = vs' ++ [v'] := by simp [C_tmp, hci]
              have hCi' : C[c]'hc = vs ++ [v] := by simpa [hci] using hCi
              rw [hCt, hCi']
              simp [hvs'_len]
            · have hne : i.val ≠ c := Ne.symm hci
              have hCt : C_tmp[c]'hcCtmp = A_tmp[c]'hcAtmp := by simp [C_tmp, hne]
              have hjA : (⟨c, hcA⟩ : Fin A.length) ≠ i := fun heq => hci (congrArg Fin.val heq)
              rw [hCt, ← hOther ⟨c, hcA⟩ hjA, ← getD_nil_eq A_tmp c hcAtmp, ← getD_nil_eq A c hcA]
              exact hAtmp_clen c
          · have hcCtmp : C_tmp.length ≤ c := by omega
            have hcC : C.length ≤ c := by omega
            have h1 : C_tmp.getD c [] = [] := by
              unfold List.getD
              rw [List.getElem?_eq_none hcCtmp]
              rfl
            have h2 : C.getD c [] = [] := by
              unfold List.getD
              rw [List.getElem?_eq_none hcC]
              rfl
            rw [h1, h2]
        · intro c hc k hk
          have hcA : c < A.length := by omega
          have hcAtmp : c < A_tmp.length := by omega
          have hcCtmp : c < C_tmp.length := by omega
          rw [getD_nil_eq C_tmp c hcCtmp, getD_nil_eq C c hc]
          rw [getD_nil_eq C c hc] at hk
          by_cases hci : c = i.val
          · have hCt : C_tmp[c]'hcCtmp = vs' ++ [v'] := by simp [C_tmp, hci]
            have hCi' : C[c]'hc = vs ++ [v] := by simpa [hci] using hCi
            rw [hCt, hCi']
            rw [hCi'] at hk
            have hk_n : k < vs.length + 1 := by simpa using hk
            have hk_mod' : k % (vs'.length + 1) = k := Nat.mod_eq_of_lt (by omega)
            have hk_mod : k % (vs.length + 1) = k := Nat.mod_eq_of_lt hk_n
            have h1 : (vs' ++ [v']).getD k 0 = (v' :: vs').getD ((k + 1) % (vs.length + 1)) 0 := by
              conv_lhs => rw [← hk_mod']
              simpa only [hvs'_len] using getD_cyclicShift_mod v' vs' k
            have h2 : (vs ++ [v]).getD k 0 = (v :: vs).getD ((k + 1) % (vs.length + 1)) 0 := by
              conv_lhs => rw [← hk_mod]
              exact getD_cyclicShift_mod v vs k
            have hm1_lt : (k + 1) % (vs.length + 1) < (A.getD c []).length := by
              rw [getD_nil_eq A c hcA]
              have hAi' : A[c]'hcA = v :: vs := by simpa [hci] using hAi
              rw [hAi']
              simpa using Nat.mod_lt (k + 1) (Nat.succ_pos vs.length)
            have h_dist := hAtmp_dist c hcA ((k + 1) % (vs.length + 1)) hm1_lt
            have hPtmp' : A_tmp[c]'hcAtmp = v' :: vs' := by simpa [hci] using hPtmp
            have hAi' : A[c]'hcA = v :: vs := by simpa [hci] using hAi
            rw [getD_nil_eq A_tmp c hcAtmp, getD_nil_eq A c hcA, hPtmp', hAi'] at h_dist
            rw [h1, h2]
            exact h_dist
          · have hne : i.val ≠ c := Ne.symm hci
            have hCt : C_tmp[c]'hcCtmp = A_tmp[c]'hcAtmp := by simp [C_tmp, hne]
            have hjA : (⟨c, hcA⟩ : Fin A.length) ≠ i := fun heq => hci (congrArg Fin.val heq)
            have hCA : C[c]'hc = A[c]'hcA := (hOther ⟨c, hcA⟩ hjA).symm
            rw [hCt, hCA, ← getD_nil_eq A_tmp c hcAtmp, ← getD_nil_eq A c hcA]
            have hkA : k < (A.getD c []).length := by
              rw [getD_nil_eq A c hcA, ← hCA]
              exact hk
            exact hAtmp_dist c hcA k hkA

  have sym_chain_symm : ∀ {X Y : List (List R3)},
      Relation.ReflTransGen SymAtomicRegularStep X Y →
      Relation.ReflTransGen SymAtomicRegularStep Y X := by
    intro X Y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hbc.symm) ih

  have reg_step_symm : ∀ {X Y : List (List R3)},
      RegularLinkStep X Y → RegularLinkStep Y X := by
    intro X Y h
    rcases h with hSym | hFwd | hBwd
    · exact Or.inl hSym.symm
    · exact Or.inr (Or.inr hFwd)
    · exact Or.inr (Or.inl hBwd)

  have reg_chain_symm : ∀ {X Y : List (List R3)},
      Relation.ReflTransGen RegularLinkStep X Y →
      Relation.ReflTransGen RegularLinkStep Y X := by
    intro X Y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (reg_step_symm hbc)) ih

  have sub_chain_to_sym : ∀ {X Y : List (List R3)},
      Relation.ReflTransGen
        (fun U V => SymAtomicRegularStep U V ∨ LocalSubTriExpand U V ∨ LocalSubTriExpand V U) X Y →
      Relation.ReflTransGen SymAtomicRegularStep X Y := by
    intro X Y h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hUV _ ih =>
        rcases hUV with hSym | hLocFwd | hLocBwd
        · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hSym) ih
        · exact Relation.ReflTransGen.trans
            (local_subtriangle_to_atomic_steps _ _ hLocFwd) ih
        · exact Relation.ReflTransGen.trans
            (sym_chain_symm (local_subtriangle_to_atomic_steps _ _ hLocBwd)) ih

  have reg_chain_to_sym_chain : ∀ {X Y : List (List R3)},
      Relation.ReflTransGen RegularLinkStep X Y →
      Relation.ReflTransGen SymAtomicRegularStep X Y := by
    intro X Y h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hUV _ ih =>
        rcases hUV with hSym | hTriFwd | hTriBwd
        · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hSym) ih
        · exact Relation.ReflTransGen.trans
            (sub_chain_to_sym (regular_tri_to_local_subtriangles _ _ hTriFwd)) ih
        · exact Relation.ReflTransGen.trans
            (sym_chain_symm (sub_chain_to_sym (regular_tri_to_local_subtriangles _ _ hTriBwd))) ih

  have bridge_cyclic_fwd : ∀ {A C : List (List R3)}
      (hlen : A.length = C.length) (i : Fin A.length)
      (hOther : ∀ j : Fin A.length, j ≠ i → A[j.val]'j.isLt = C[j.val]'(hlen ▸ j.isLt))
      (hShift : CyclicShiftStep (A[i.val]'i.isLt) (C[i.val]'(hlen ▸ i.isLt)))
      {ρ_A ρ_C : ℝ} (hρA : 0 < ρ_A) (hρC : 0 < ρ_C)
      (hBallA : ∀ L, InLinkBall A ρ_A L → IsEmbeddedPolygonalLink L)
      (hBallC : ∀ L, InLinkBall C ρ_C L → IsEmbeddedPolygonalLink L)
      (hExA : ∀ δ, 0 < δ → ∃ A_tmp, InLinkBall A δ A_tmp ∧ IsRegularPolygonalLink A_tmp)
      {A' C' : List (List R3)}
      (hA' : InLinkBall A ρ_A A') (hC' : InLinkBall C ρ_C C')
      (hRegA' : IsRegularPolygonalLink A') (hRegC' : IsRegularPolygonalLink C'),
      Relation.ReflTransGen RegularLinkStep A' C' := by
    intro A C hlen i hOther hShift ρ_A ρ_C hρA hρC hBallA hBallC hExA A' C' hA' hC' hRegA' hRegC'
    obtain ⟨A_tmp, hAtmp_min, hRegAtmp⟩ := hExA (min ρ_A ρ_C) (lt_min hρA hρC)
    obtain ⟨C_tmp, hCtmp_min, hRegCtmp, hStepAC⟩ :=
      exists_shifted_inLinkBall hlen i hOther hShift hAtmp_min hRegAtmp
    have h1 := ball_regular_links_isotopic_by_hops A ρ_A hρA hBallA A' A_tmp
      hA' (inLinkBall_mono (min_le_left _ _) hAtmp_min) hRegA' hRegAtmp
    have h2 : Relation.ReflTransGen RegularLinkStep A_tmp C_tmp :=
      Relation.ReflTransGen.single (Or.inl (Or.inl hStepAC))
    have h3 := ball_regular_links_isotopic_by_hops C ρ_C hρC hBallC C_tmp C'
      (inLinkBall_mono (min_le_right _ _) hCtmp_min) hC' hRegCtmp hRegC'
    exact Relation.ReflTransGen.trans h1 (Relation.ReflTransGen.trans h2 h3)

  have bridge_tri_fwd : ∀ {A C : List (List R3)}
      (hEmbA : IsEmbeddedPolygonalLink A) (hEmbC : IsEmbeddedPolygonalLink C)
      (hlen : A.length = C.length) (i : Fin A.length)
      (hOther : ∀ j : Fin A.length, j ≠ i → A[j.val]'j.isLt = C[j.val]'(hlen ▸ j.isLt))
      (hTri : LinkCompTriangleExpand A i (A[i.val]'i.isLt) (C[i.val]'(hlen ▸ i.isLt)))
      {ρ_A ρ_C : ℝ} (hρA : 0 < ρ_A) (hρC : 0 < ρ_C)
      (hBallA : ∀ L, InLinkBall A ρ_A L → IsEmbeddedPolygonalLink L)
      (hBallC : ∀ L, InLinkBall C ρ_C L → IsEmbeddedPolygonalLink L)
      (hExA : ∀ δ, 0 < δ → ∃ A_tmp, InLinkBall A δ A_tmp ∧ IsRegularPolygonalLink A_tmp)
      {A' C' : List (List R3)}
      (hA' : InLinkBall A ρ_A A') (hC' : InLinkBall C ρ_C C')
      (hRegA' : IsRegularPolygonalLink A') (hRegC' : IsRegularPolygonalLink C'),
      Relation.ReflTransGen RegularLinkStep A' C' := by
    intro A C hEmbA hEmbC hlen i hOther hTri ρ_A ρ_C hρA hρC hBallA hBallC hExA A' C' hA' hC' hRegA' hRegC'
    obtain ⟨δ, hδ_pos, hδ_le, hLift⟩ :=
      embedded_clearance_and_regular_perturbation.2 A C hlen i (min ρ_A ρ_C)
        (lt_min hρA hρC) hEmbA hEmbC hOther hTri
    obtain ⟨A_tmp, hAtmp_δ, hRegAtmp⟩ := hExA δ hδ_pos
    obtain ⟨C_tmp, hCtmp_δ, hRegTri⟩ := hLift A_tmp hAtmp_δ hRegAtmp
    have hRegCtmp : IsRegularPolygonalLink C_tmp := hRegTri.2.1
    have h1 := ball_regular_links_isotopic_by_hops A ρ_A hρA hBallA A' A_tmp
      hA' (inLinkBall_mono (le_trans hδ_le (min_le_left _ _)) hAtmp_δ) hRegA' hRegAtmp
    have h2 : Relation.ReflTransGen RegularLinkStep A_tmp C_tmp :=
      Relation.ReflTransGen.single (Or.inr (Or.inl hRegTri))
    have h3 := ball_regular_links_isotopic_by_hops C ρ_C hρC hBallC C_tmp C'
      (inLinkBall_mono (le_trans hδ_le (min_le_right _ _)) hCtmp_δ) hC' hRegCtmp hRegC'
    exact Relation.ReflTransGen.trans h1 (Relation.ReflTransGen.trans h2 h3)

  have elem_step_bridge : ∀ {A C : List (List R3)},
      ElementaryLinkStep A C →
      ∀ {ρ_A ρ_C : ℝ} (hρA : 0 < ρ_A) (hρC : 0 < ρ_C)
        (hBallA : ∀ L, InLinkBall A ρ_A L → IsEmbeddedPolygonalLink L)
        (hBallC : ∀ L, InLinkBall C ρ_C L → IsEmbeddedPolygonalLink L)
        (hExA : ∀ δ, 0 < δ → ∃ A_tmp, InLinkBall A δ A_tmp ∧ IsRegularPolygonalLink A_tmp)
        (hExC : ∀ δ, 0 < δ → ∃ C_tmp, InLinkBall C δ C_tmp ∧ IsRegularPolygonalLink C_tmp)
        {A' C' : List (List R3)}
        (hA' : InLinkBall A ρ_A A') (hC' : InLinkBall C ρ_C C')
        (hRegA' : IsRegularPolygonalLink A') (hRegC' : IsRegularPolygonalLink C'),
        Relation.ReflTransGen RegularLinkStep A' C' := by
    intro A C ⟨hEmbA, hEmbC, hlen, i, hOther, hAct⟩ ρ_A ρ_C hρA hρC hBallA hBallC hExA hExC A' C' hA' hC' hRegA' hRegC'
    let iC : Fin C.length := ⟨i.val, hlen ▸ i.isLt⟩
    have hOther_symm : ∀ j : Fin C.length, j ≠ iC →
        C[j.val]'j.isLt = A[j.val]'(hlen.symm ▸ j.isLt) := by
      intro j hj
      have hjA : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := fun heq => by
        have hv := congrArg Fin.val heq
        exact hj (Fin.ext hv)
      exact (hOther ⟨j.val, hlen.symm ▸ j.isLt⟩ hjA).symm
    rcases hAct with hShiftFwd | hShiftBwd | hTriFwd | hTriBwd
    · exact bridge_cyclic_fwd hlen i hOther hShiftFwd
        hρA hρC hBallA hBallC hExA hA' hC' hRegA' hRegC'
    · exact reg_chain_symm (bridge_cyclic_fwd hlen.symm iC hOther_symm hShiftBwd
        hρC hρA hBallC hBallA hExC hC' hA' hRegC' hRegA')
    · exact bridge_tri_fwd hEmbA hEmbC hlen i hOther hTriFwd
        hρA hρC hBallA hBallC hExA hA' hC' hRegA' hRegC'
    · exact reg_chain_symm (bridge_tri_fwd hEmbC hEmbA hlen.symm iC hOther_symm hTriBwd
        hρC hρA hBallC hBallA hExC hC' hA' hRegC' hRegA')

  have chain_bridge : ∀ {A B : List (List R3)},
      PLLinkIsotopic A B →
      IsEmbeddedPolygonalLink A →
      IsEmbeddedPolygonalLink B →
      ∀ {ρ_A ρ_B : ℝ} (hρA : 0 < ρ_A) (hρB : 0 < ρ_B)
        (hBallA : ∀ L, InLinkBall A ρ_A L → IsEmbeddedPolygonalLink L)
        (hBallB : ∀ L, InLinkBall B ρ_B L → IsEmbeddedPolygonalLink L)
        (hExA : ∀ δ, 0 < δ → ∃ A_tmp, InLinkBall A δ A_tmp ∧ IsRegularPolygonalLink A_tmp)
        (hExB : ∀ δ, 0 < δ → ∃ B_tmp, InLinkBall B δ B_tmp ∧ IsRegularPolygonalLink B_tmp)
        {A' B' : List (List R3)}
        (hA' : InLinkBall A ρ_A A') (hB' : InLinkBall B ρ_B B')
        (hRegA' : IsRegularPolygonalLink A') (hRegB' : IsRegularPolygonalLink B'),
        Relation.ReflTransGen RegularLinkStep A' B' := by
    intro A B hCh
    induction hCh using Relation.ReflTransGen.head_induction_on with
    | refl =>
        intro _ _ ρ_A ρ_B hρA hρB hBallA hBallB hExA _ A' B' hA' hB' hRegA' hRegB'
        obtain ⟨M_tmp, hM_min, hRegM⟩ := hExA (min ρ_A ρ_B) (lt_min hρA hρB)
        have h1 := ball_regular_links_isotopic_by_hops _ ρ_A hρA hBallA A' M_tmp
          hA' (inLinkBall_mono (min_le_left _ _) hM_min) hRegA' hRegM
        have h2 := ball_regular_links_isotopic_by_hops _ ρ_B hρB hBallB M_tmp B'
          (inLinkBall_mono (min_le_right _ _) hM_min) hB' hRegM hRegB'
        exact Relation.ReflTransGen.trans h1 h2
    | head hAC _ ih =>
        intro hEmbA hEmbB ρ_A ρ_B hρA hρB hBallA hBallB hExA hExB A' B' hA' hB' hRegA' hRegB'
        have hEmbC : IsEmbeddedPolygonalLink _ := hAC.2.1
        obtain ⟨ρ_C, hρC, hBallC, hExC⟩ :=
          embedded_clearance_and_regular_perturbation.1 _ hEmbC
        obtain ⟨C', hC', hRegC'⟩ := hExC ρ_C hρC
        have hStepAC := elem_step_bridge hAC hρA hρC hBallA hBallC hExA hExC
          hA' hC' hRegA' hRegC'
        have hRestCB := ih hEmbC hEmbB hρC hρB hBallC hBallB hExC hExB
          hC' hB' hRegC' hRegB'
        exact Relation.ReflTransGen.trans hStepAC hRestCB

  obtain ⟨ρ₁, hρ₁, hBall₁, hEx₁⟩ :=
    embedded_clearance_and_regular_perturbation.1 polys₁ hReg₁.1
  obtain ⟨ρ₂, hρ₂, hBall₂, hEx₂⟩ :=
    embedded_clearance_and_regular_perturbation.1 polys₂ hReg₂.1
  exact reg_chain_to_sym_chain
    (chain_bridge hIso hReg₁.1 hReg₂.1 hρ₁ hρ₂ hBall₁ hBall₂ hEx₁ hEx₂
      (inLinkBall_refl polys₁ hρ₁) (inLinkBall_refl polys₂ hρ₂) hReg₁ hReg₂)


theorem tri_ray_parity_and_external_sync (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSurf : IsValidSurfLabeling polys₁ scs q) :
    TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂ :=
by
  have plCurve_edge_eval0 : ∀ (P : List R3) (k : ℕ) (hk : k < P.length) (s : ℝ),
      0 ≤ s → s < 1 →
      ((k : ℝ) + s) ∈ Set.Ico (0 : ℝ) (P.length : ℝ) ∧
      plCurve P ((k : ℝ) + s) =
        (1 - s) • (P[k]'hk) +
        s • (P[(k + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))) := by
    intro P k hk s hs0 hs1
    have hn_pos : 0 < P.length := Nat.zero_lt_of_lt hk
    have hn_ne : P.length ≠ 0 := Nat.ne_of_gt hn_pos
    have hn_r : (0 : ℝ) < (P.length : ℝ) := Nat.cast_pos.mpr hn_pos
    have hk_le : (k : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast hk
    have ht_nonneg : (0 : ℝ) ≤ (k : ℝ) + s := by positivity
    have ht_lt : (k : ℝ) + s < (P.length : ℝ) := by linarith
    refine ⟨⟨ht_nonneg, ht_lt⟩, ?_⟩
    unfold plCurve
    simp only [hn_ne, ↓reduceDIte]
    have hfl_div : Int.floor (((k : ℝ) + s) / (P.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simpa using div_nonneg ht_nonneg (le_of_lt hn_r),
             by simpa using (div_lt_one hn_r).mpr ht_lt⟩
    have hs_eq : ((k : ℝ) + s) - (P.length : ℝ) *
        (Int.floor (((k : ℝ) + s) / (P.length : ℝ)) : ℝ) = (k : ℝ) + s := by
      rw [hfl_div]; simp
    have hfl_s : Int.floor ((k : ℝ) + s) = (k : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    simp only [hs_eq, hfl_s, Int.toNat_natCast, Nat.mod_eq_of_lt hk, add_sub_cancel_left]

  have regular_crossing_catalog_of_regular : ∀ (polys : List (List R3)),
      IsRegularPolygonalLink polys → RegularCrossingCatalog polys := by
    intro polys hReg
    let crKey : RawPolyCrossing → ℕ × ℕ × ℕ × ℕ := fun cr => (cr.cU, cr.kU, cr.cO, cr.kO)

    have cramer_pt : ∀ (a1 a2 b1 b2 : ℝ × ℝ),
        let dx1 := a2.1 - a1.1
        let dy1 := a2.2 - a1.2
        let dx2 := b2.1 - b1.1
        let dy2 := b2.2 - b1.2
        let det := dx1 * dy2 - dy1 * dx2
        det ≠ 0 →
        let rx := b1.1 - a1.1
        let ry := b1.2 - a1.2
        let s := (rx * dy2 - ry * dx2) / det
        let t := (rx * dy1 - ry * dx1) / det
        (a1.1 + s * dx1, a1.2 + s * dy1) = (1 - s) • a1 + s • a2 ∧
        (a1.1 + s * dx1, a1.2 + s * dy1) = (1 - t) • b1 + t • b2 := by
      intro a1 a2 b1 b2
      dsimp only
      let dx1 := a2.1 - a1.1
      let dy1 := a2.2 - a1.2
      let dx2 := b2.1 - b1.1
      let dy2 := b2.2 - b1.2
      let det := dx1 * dy2 - dy1 * dx2
      let rx := b1.1 - a1.1
      let ry := b1.2 - a1.2
      intro hdet_c
      let s := (rx * dy2 - ry * dx2) / det
      let t := (rx * dy1 - ry * dx1) / det
      have hsD : s * det = rx * dy2 - ry * dx2 := div_mul_cancel₀ _ hdet_c
      have htD : t * det = rx * dy1 - ry * dx1 := div_mul_cancel₀ _ hdet_c
      change ((a1.1 + s * dx1, a1.2 + s * dy1) = (1 - s) • a1 + s • a2) ∧
             ((a1.1 + s * dx1, a1.2 + s * dy1) = (1 - t) • b1 + t • b2)
      refine ⟨?_, ?_⟩
      · apply Prod.ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; dsimp [dx1]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; dsimp [dy1]; ring
      · apply Prod.ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          apply mul_right_cancel₀ hdet_c
          calc (a1.1 + s * dx1) * det = a1.1 * det + (s * det) * dx1 := by ring
            _ = a1.1 * det + (rx * dy2 - ry * dx2) * dx1 := by rw [hsD]
            _ = b1.1 * det + (rx * dy1 - ry * dx1) * dx2 := by
                dsimp [det, rx, ry, dx1, dy1, dx2, dy2]; ring
            _ = b1.1 * det + (t * det) * (b2.1 - b1.1) := by rw [htD]
            _ = ((1 - t) * b1.1 + t * b2.1) * det := by ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          apply mul_right_cancel₀ hdet_c
          calc (a1.2 + s * dy1) * det = a1.2 * det + (s * det) * dy1 := by ring
            _ = a1.2 * det + (rx * dy2 - ry * dx2) * dy1 := by rw [hsD]
            _ = b1.2 * det + (rx * dy1 - ry * dx1) * dy2 := by
                dsimp [det, rx, ry, dx1, dy1, dx2, dy2]; ring
            _ = b1.2 * det + (t * det) * (b2.2 - b1.2) := by rw [htD]
            _ = ((1 - t) * b1.2 + t * b2.2) * det := by ring

    have opt_spec : ∀ cU kU cO kO (cr : RawPolyCrossing),
        edgePairCrossingOpt polys cU kU cO kO = some cr →
        crKey cr = (cU, kU, cO, kO) ∧
        0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
        cr.du.1 * cr.doVec.2 - cr.du.2 * cr.doVec.1 ≠ 0 ∧
        let PU := polys.getD cU []
        let PO := polys.getD cO []
        cr.pt = (1 - cr.sU) • projXY (PU.getD kU 0) +
                cr.sU • projXY (PU.getD ((kU + 1) % PU.length) 0) ∧
        cr.pt = (1 - cr.sO) • projXY (PO.getD kO 0) +
                cr.sO • projXY (PO.getD ((kO + 1) % PO.length) 0) ∧
        projZ (PU.getD kU 0) + cr.sU * (projZ (PU.getD ((kU + 1) % PU.length) 0) - projZ (PU.getD kU 0)) <
          projZ (PO.getD kO 0) + cr.sO * (projZ (PO.getD ((kO + 1) % PO.length) 0) - projZ (PO.getD kO 0)) := by
      intro cU kU cO kO cr hopt
      unfold edgePairCrossingOpt at hopt
      dsimp only at hopt
      split_ifs at hopt with hdet0 hcond
      have hdet_ne : ¬ ((projXY ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0)).1 -
          (projXY ((polys.getD cU []).getD kU 0)).1) *
        ((projXY ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0)).2 -
          (projXY ((polys.getD cO []).getD kO 0)).2) -
        ((projXY ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0)).2 -
          (projXY ((polys.getD cU []).getD kU 0)).2) *
        ((projXY ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0)).1 -
          (projXY ((polys.getD cO []).getD kO 0)).1) = 0 :=
        fun heq => hdet0 ((@decide_eq_true_eq _ (Classical.propDecidable _)).mpr heq)
      obtain ⟨hs0, hs1, ht0, ht1, hz⟩ :=
        (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hcond
      injection hopt with hcr
      subst hcr
      obtain ⟨hpt1, hpt2⟩ := cramer_pt
        (projXY ((polys.getD cU []).getD kU 0))
        (projXY ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0))
        (projXY ((polys.getD cO []).getD kO 0))
        (projXY ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0))
        hdet_ne
      exact ⟨rfl, hs0, hs1, ht0, ht1, hdet_ne, hpt1, hpt2, hz⟩

    have nodup_map_flatMap : ∀ {α β : Type} (l : List ℕ) (f : ℕ → List α)
        (g : α → β) (pr : β → ℕ),
        l.Nodup →
        (∀ i ∈ l, ∀ x ∈ f i, pr (g x) = i) →
        (∀ i ∈ l, ((f i).map g).Nodup) →
        ((l.flatMap f).map g).Nodup := by
      intro α β l f g pr hl hpr hnd
      induction l with
      | nil => simp
      | cons a as ih =>
          rw [List.nodup_cons] at hl
          rw [List.flatMap_cons, List.map_append, List.nodup_append]
          refine ⟨hnd a List.mem_cons_self,
            ih hl.2 (fun i hi => hpr i (List.mem_cons_of_mem _ hi))
              (fun i hi => hnd i (List.mem_cons_of_mem _ hi)), ?_⟩
          intro y1 hy1 y2 hy2 hyeq
          subst hyeq
          rw [List.mem_map] at hy1 hy2
          rcases hy1 with ⟨x1, hx1, rfl⟩
          rcases hy2 with ⟨x2, hx2, heq⟩
          rw [List.mem_flatMap] at hx2
          rcases hx2 with ⟨b, hb, hx2b⟩
          have ha : pr (g x1) = a := hpr a List.mem_cons_self x1 hx1
          have hb' : pr (g x2) = b := hpr b (List.mem_cons_of_mem _ hb) x2 hx2b
          rw [heq] at hb'
          have hab : a = b := ha.symm.trans hb'
          subst hab
          exact hl.1 hb

    have nodup_map_filterMap : ∀ {α β : Type} (l : List ℕ) (h : ℕ → Option α)
        (g : α → β) (pr : β → ℕ),
        l.Nodup →
        (∀ i ∈ l, ∀ x, h i = some x → pr (g x) = i) →
        ((l.filterMap h).map g).Nodup := by
      intro α β l h g pr hl hpr
      induction l with
      | nil => simp
      | cons a as ih =>
          rw [List.nodup_cons] at hl
          rw [List.filterMap_cons]
          cases hha : h a with
          | none =>
              exact ih hl.2 (fun i hi => hpr i (List.mem_cons_of_mem _ hi))
          | some x =>
              rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, ih hl.2 (fun i hi => hpr i (List.mem_cons_of_mem _ hi))⟩
              intro hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨x2, hx2, heq⟩
              rw [List.mem_filterMap] at hx2
              rcases hx2 with ⟨b, hb, hhb⟩
              have ha : pr (g x) = a := hpr a List.mem_cons_self x hha
              have hb' : pr (g x2) = b := hpr b (List.mem_cons_of_mem _ hb) x2 hhb
              rw [heq] at hb'
              have hab : a = b := ha.symm.trans hb'
              subst hab
              exact hl.1 hb

    let unsorted := (List.range polys.length).flatMap (fun cU =>
      (List.range (polys.getD cU []).length).flatMap (fun kU =>
        (List.range polys.length).flatMap (fun cO =>
          (List.range (polys.getD cO []).length).filterMap (fun kO =>
            edgePairCrossingOpt polys cU kU cO kO))))
    let crs := rawPolyCrossings polys
    have hcrs_perm : crs.Perm unsorted := List.mergeSort_perm unsorted rawCrossingLe

    have hmem_unsorted : ∀ cr : RawPolyCrossing, cr ∈ unsorted ↔
        ∃ cU < polys.length, ∃ kU < (polys.getD cU []).length,
        ∃ cO < polys.length, ∃ kO < (polys.getD cO []).length,
          edgePairCrossingOpt polys cU kU cO kO = some cr := by
      intro cr
      simp only [unsorted, List.mem_flatMap, List.mem_filterMap, List.mem_range]

    have hnd_unsorted_key : (unsorted.map crKey).Nodup := by
      apply nodup_map_flatMap _ _ crKey (fun t => t.1) List.nodup_range
      · intro cU _ cr hcr
        simp only [List.mem_flatMap, List.mem_filterMap] at hcr
        rcases hcr with ⟨kU, _, cO, _, kO, _, hopt⟩
        exact congrArg Prod.fst (opt_spec cU kU cO kO cr hopt).1
      · intro cU _
        apply nodup_map_flatMap _ _ crKey (fun t => t.2.1) List.nodup_range
        · intro kU _ cr hcr
          simp only [List.mem_flatMap, List.mem_filterMap] at hcr
          rcases hcr with ⟨cO, _, kO, _, hopt⟩
          exact congrArg (fun t => t.2.1) (opt_spec cU kU cO kO cr hopt).1
        · intro kU _
          apply nodup_map_flatMap _ _ crKey (fun t => t.2.2.1) List.nodup_range
          · intro cO _ cr hcr
            rw [List.mem_filterMap] at hcr
            rcases hcr with ⟨kO, _, hopt⟩
            exact congrArg (fun t => t.2.2.1) (opt_spec cU kU cO kO cr hopt).1
          · intro cO _
            apply nodup_map_filterMap _ _ crKey (fun t => t.2.2.2) List.nodup_range
            intro kO _ cr hopt
            exact congrArg (fun t => t.2.2.2) (opt_spec cU kU cO kO cr hopt).1

    have hnd_crs_key : (crs.map crKey).Nodup :=
      (hcrs_perm.map crKey).nodup_iff.mpr hnd_unsorted_key
    have hnd_crs : crs.Nodup := List.Nodup.of_map crKey hnd_crs_key

    have hsound : ∀ cr ∈ crs,
        cr.cU < polys.length ∧ cr.kU < (polys.getD cr.cU []).length ∧
        cr.cO < polys.length ∧ cr.kO < (polys.getD cr.cO []).length ∧
        0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
        cr.du.1 * cr.doVec.2 - cr.du.2 * cr.doVec.1 ≠ 0 ∧
        edgePairCrossingOpt polys cr.cU cr.kU cr.cO cr.kO = some cr := by
      intro cr hcr
      have hcr_u : cr ∈ unsorted := hcrs_perm.mem_iff.mp hcr
      obtain ⟨cU, hcU, kU, hkU, cO, hcO, kO, hkO, hopt⟩ := (hmem_unsorted cr).mp hcr_u
      obtain ⟨hkey, hs0, hs1, ht0, ht1, hdet, _⟩ := opt_spec cU kU cO kO cr hopt
      have hcU_eq : cr.cU = cU := congrArg Prod.fst hkey
      have hkU_eq : cr.kU = kU := congrArg (fun t => t.2.1) hkey
      have hcO_eq : cr.cO = cO := congrArg (fun t => t.2.2.1) hkey
      have hkO_eq : cr.kO = kO := congrArg (fun t => t.2.2.2) hkey
      rw [hcU_eq, hkU_eq, hcO_eq, hkO_eq]
      exact ⟨hcU, hkU, hcO, hkO, hs0, hs1, ht0, ht1, hdet, hopt⟩

    have hcomp : ∀ cU < polys.length, ∀ kU < (polys.getD cU []).length,
        ∀ cO < polys.length, ∀ kO < (polys.getD cO []).length,
        ∀ cr : RawPolyCrossing,
          edgePairCrossingOpt polys cU kU cO kO = some cr → cr ∈ crs := by
      intro cU hcU kU hkU cO hcO kO hkO cr hopt
      exact hcrs_perm.mem_iff.mpr ((hmem_unsorted cr).mpr ⟨cU, hcU, kU, hkU, cO, hcO, kO, hkO, hopt⟩)

    have projXY_aff : ∀ (p q : R3) (s : ℝ),
        projXY ((1 - s) • p + s • q) = (1 - s) • projXY p + s • projXY q := by
      intro p q s
      unfold projXY
      ext <;> simp [PiLp.add_apply, PiLp.smul_apply]

    have projZ_aff : ∀ (p q : R3) (s : ℝ),
        projZ ((1 - s) • p + s • q) = projZ p + s * (projZ q - projZ p) := by
      intro p q s
      unfold projZ
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

    have cr_geom : ∀ (cr : RawPolyCrossing), cr ∈ crs →
        ∃ (hcU : cr.cU < polys.length) (hcO : cr.cO < polys.length),
          let PU := polys[cr.cU]'hcU
          let PO := polys[cr.cO]'hcO
          let tU : ℝ := (cr.kU : ℝ) + cr.sU
          let tO : ℝ := (cr.kO : ℝ) + cr.sO
          0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
          tU ∈ Set.Ico (0 : ℝ) (PU.length : ℝ) ∧
          tO ∈ Set.Ico (0 : ℝ) (PO.length : ℝ) ∧
          projXY (plCurve PU tU) = cr.pt ∧
          projXY (plCurve PO tO) = cr.pt ∧
          projZ (plCurve PU tU) < projZ (plCurve PO tO) ∧
          (cr.cU, tU) ≠ (cr.cO, tO) ∧
          (∀ (j : Fin polys.length),
            ∀ s ∈ Set.Ico (0 : ℝ) ((polys[j.val]'j.isLt).length : ℝ),
              projXY (plCurve (polys[j.val]'j.isLt) s) = cr.pt →
              (j.val = cr.cU ∧ s = tU) ∨ (j.val = cr.cO ∧ s = tO)) := by
      intro cr hcr
      obtain ⟨hcU, hkU_raw, hcO, hkO_raw, hs0, hs1, ht0, ht1, _, hopt⟩ := hsound cr hcr
      obtain ⟨_, _, _, _, _, _, hptU, hptO, hz_raw⟩ := opt_spec cr.cU cr.kU cr.cO cr.kO cr hopt
      have hPU_eq : polys.getD cr.cU [] = polys[cr.cU]'hcU := List.getD_eq_getElem _ _ hcU
      have hPO_eq : polys.getD cr.cO [] = polys[cr.cO]'hcO := List.getD_eq_getElem _ _ hcO
      have hkU : cr.kU < (polys[cr.cU]'hcU).length := by rwa [← hPU_eq]
      have hkO : cr.kO < (polys[cr.cO]'hcO).length := by rwa [← hPO_eq]
      obtain ⟨hmU, hevU⟩ := plCurve_edge_eval0 (polys[cr.cU]'hcU) cr.kU hkU cr.sU (le_of_lt hs0) hs1
      obtain ⟨hmO, hevO⟩ := plCurve_edge_eval0 (polys[cr.cO]'hcO) cr.kO hkO cr.sO (le_of_lt ht0) ht1
      have hxyU : projXY (plCurve (polys[cr.cU]'hcU) ((cr.kU : ℝ) + cr.sU)) = cr.pt := by
        rw [hevU, projXY_aff, hptU]
        simp only [hPU_eq, List.getD_eq_getElem _ _ hkU,
          List.getD_eq_getElem _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hkU))]
      have hxyO : projXY (plCurve (polys[cr.cO]'hcO) ((cr.kO : ℝ) + cr.sO)) = cr.pt := by
        rw [hevO, projXY_aff, hptO]
        simp only [hPO_eq, List.getD_eq_getElem _ _ hkO,
          List.getD_eq_getElem _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hkO))]
      have hz : projZ (plCurve (polys[cr.cU]'hcU) ((cr.kU : ℝ) + cr.sU)) <
          projZ (plCurve (polys[cr.cO]'hcO) ((cr.kO : ℝ) + cr.sO)) := by
        rw [hevU, hevO, projZ_aff, projZ_aff]
        simpa only [hPU_eq, hPO_eq, List.getD_eq_getElem _ _ hkU,
          List.getD_eq_getElem _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hkU)),
          List.getD_eq_getElem _ _ hkO,
          List.getD_eq_getElem _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hkO))] using hz_raw
      have hne_pair : (cr.cU, (cr.kU : ℝ) + cr.sU) ≠ (cr.cO, (cr.kO : ℝ) + cr.sO) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨hc_eq, ht_eq⟩
        have hfin : (⟨cr.cU, hcU⟩ : Fin polys.length) = ⟨cr.cO, hcO⟩ := Fin.ext hc_eq
        have hP_same : polys[cr.cU]'hcU = polys[cr.cO]'hcO := by
          simpa using congrArg (fun idx : Fin polys.length => polys[idx.val]'idx.isLt) hfin
        have hz_eq : projZ (plCurve (polys[cr.cU]'hcU) ((cr.kU : ℝ) + cr.sU)) =
            projZ (plCurve (polys[cr.cO]'hcO) ((cr.kO : ℝ) + cr.sO)) := by
          rw [hP_same, ht_eq]
        exact ne_of_lt hz hz_eq
      have htrans := (hReg.2.2.2 ⟨cr.cU, hcU⟩ ⟨cr.cO, hcO⟩ ⟨cr.kU, hkU⟩ ⟨cr.kO, hkO⟩
        ((cr.kU : ℝ) + cr.sU) ⟨by dsimp; linarith, by dsimp; linarith⟩
        ((cr.kO : ℝ) + cr.sO) ⟨by dsimp; linarith, by dsimp; linarith⟩
        hne_pair (hxyU.trans hxyO.symm)).2
      refine ⟨hcU, hcO, hs0, hs1, ht0, ht1, hmU, hmO, hxyU, hxyO, hz, hne_pair, ?_⟩
      intro j s hs hxy_j
      rcases htrans j s hs (hxy_j.trans hxyU.symm) with ⟨hj, hs_eq⟩ | ⟨hj, hs_eq⟩
      · exact Or.inl ⟨congrArg Fin.val hj, hs_eq⟩
      · exact Or.inr ⟨congrArg Fin.val hj, hs_eq⟩

    have hpt_inj : ∀ (r₁ r₂ : Fin crs.length),
        (crs[r₁.val]'r₁.isLt).pt = (crs[r₂.val]'r₂.isLt).pt → r₁ = r₂ := by
      intro r₁ r₂ hpt
      let cr₁ := crs[r₁.val]'r₁.isLt
      let cr₂ := crs[r₂.val]'r₂.isLt
      obtain ⟨hcU₁, hcO₁, hsU₁_0, hsU₁_1, hsO₁_0, hsO₁_1, _, _, _, _, hz₁, _, huniq₁⟩ :=
        cr_geom cr₁ (List.getElem_mem r₁.isLt)
      obtain ⟨hcU₂, hcO₂, hsU₂_0, hsU₂_1, hsO₂_0, hsO₂_1, hmU₂, hmO₂, hxyU₂, hxyO₂, hz₂, _, _⟩ :=
        cr_geom cr₂ (List.getElem_mem r₂.isLt)
      have hxyU₂' : projXY (plCurve (polys[cr₂.cU]'hcU₂) ((cr₂.kU : ℝ) + cr₂.sU)) = cr₁.pt :=
        hxyU₂.trans hpt.symm
      have hxyO₂' : projXY (plCurve (polys[cr₂.cO]'hcO₂) ((cr₂.kO : ℝ) + cr₂.sO)) = cr₁.pt :=
        hxyO₂.trans hpt.symm
      rcases huniq₁ ⟨cr₂.cU, hcU₂⟩ ((cr₂.kU : ℝ) + cr₂.sU) hmU₂ hxyU₂' with ⟨hU_c, hU_s⟩ | ⟨hU_c, hU_s⟩ <;>
        rcases huniq₁ ⟨cr₂.cO, hcO₂⟩ ((cr₂.kO : ℝ) + cr₂.sO) hmO₂ hxyO₂' with ⟨hO_c, hO_s⟩ | ⟨hO_c, hO_s⟩
      · exfalso
        dsimp only at hU_c hO_c
        have hc_eq : cr₂.cU = cr₂.cO := hU_c.trans hO_c.symm
        have ht_eq : (cr₂.kU : ℝ) + cr₂.sU = (cr₂.kO : ℝ) + cr₂.sO := hU_s.trans hO_s.symm
        have hfin : (⟨cr₂.cU, hcU₂⟩ : Fin polys.length) = ⟨cr₂.cO, hcO₂⟩ := Fin.ext hc_eq
        have hP_same : polys[cr₂.cU]'hcU₂ = polys[cr₂.cO]'hcO₂ := by
          simpa using congrArg (fun idx : Fin polys.length => polys[idx.val]'idx.isLt) hfin
        rw [hP_same, ht_eq] at hz₂
        exact lt_irrefl _ hz₂
      · dsimp only at hU_c hO_c
        have hkU_eq : cr₁.kU = cr₂.kU := by
          have hf := congrArg Int.floor hU_s
          have hf2 : Int.floor ((cr₂.kU : ℝ) + cr₂.sU) = (cr₂.kU : ℤ) :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          have hf1 : Int.floor ((cr₁.kU : ℝ) + cr₁.sU) = (cr₁.kU : ℤ) :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          rw [hf2, hf1] at hf
          exact (Int.ofNat.inj hf).symm
        have hkO_eq : cr₁.kO = cr₂.kO := by
          have hf := congrArg Int.floor hO_s
          have hf2 : Int.floor ((cr₂.kO : ℝ) + cr₂.sO) = (cr₂.kO : ℤ) :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          have hf1 : Int.floor ((cr₁.kO : ℝ) + cr₁.sO) = (cr₁.kO : ℤ) :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          rw [hf2, hf1] at hf
          exact (Int.ofNat.inj hf).symm
        let idx₁ : Fin (crs.map crKey).length := ⟨r₁.val, by simp [r₁.isLt]⟩
        let idx₂ : Fin (crs.map crKey).length := ⟨r₂.val, by simp [r₂.isLt]⟩
        have hkey_eq : (crs.map crKey)[idx₁.val]'idx₁.isLt =
            (crs.map crKey)[idx₂.val]'idx₂.isLt := by
          simp only [List.getElem_map, idx₁, idx₂]
          dsimp only [crKey, cr₁, cr₂] at hU_c hO_c hkU_eq hkO_eq ⊢
          rw [hU_c.symm, hkU_eq, hO_c.symm, hkO_eq]
        have hinj : idx₁ = idx₂ :=
          (List.nodup_iff_injective_getElem.mp hnd_crs_key) hkey_eq
        have hv : r₁.val = r₂.val := congrArg (fun x : Fin (crs.map crKey).length => x.val) hinj
        exact Fin.ext hv
      · exfalso
        dsimp only at hU_c hO_c
        have hfin1 : (⟨cr₂.cU, hcU₂⟩ : Fin polys.length) = ⟨cr₁.cO, hcO₁⟩ := Fin.ext hU_c
        have hP1 : polys[cr₂.cU]'hcU₂ = polys[cr₁.cO]'hcO₁ := by
          simpa using congrArg (fun idx : Fin polys.length => polys[idx.val]'idx.isLt) hfin1
        have hfin2 : (⟨cr₂.cO, hcO₂⟩ : Fin polys.length) = ⟨cr₁.cU, hcU₁⟩ := Fin.ext hO_c
        have hP2 : polys[cr₂.cO]'hcO₂ = polys[cr₁.cU]'hcU₁ := by
          simpa using congrArg (fun idx : Fin polys.length => polys[idx.val]'idx.isLt) hfin2
        rw [hP1, hU_s, hP2, hO_s] at hz₂
        exact lt_asymm hz₁ hz₂
      · exfalso
        dsimp only at hU_c hO_c
        have hc_eq : cr₂.cU = cr₂.cO := hU_c.trans hO_c.symm
        have ht_eq : (cr₂.kU : ℝ) + cr₂.sU = (cr₂.kO : ℝ) + cr₂.sO := hU_s.trans hO_s.symm
        have hfin : (⟨cr₂.cU, hcU₂⟩ : Fin polys.length) = ⟨cr₂.cO, hcO₂⟩ := Fin.ext hc_eq
        have hP_same : polys[cr₂.cU]'hcU₂ = polys[cr₂.cO]'hcO₂ := by
          simpa using congrArg (fun idx : Fin polys.length => polys[idx.val]'idx.isLt) hfin
        rw [hP_same, ht_eq] at hz₂
        exact lt_irrefl _ hz₂

    let evLeProp : (ℝ × ℕ × ℕ × ℕ) → (ℝ × ℕ × ℕ × ℕ) → Prop := fun a b =>
      a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2.1 ≤ b.2.2.1)))

    have polyEventLe_iff : ∀ a b : ℝ × ℕ × ℕ × ℕ,
        polyEventLe a b = true ↔ evLeProp a b := by
      intro a b
      unfold polyEventLe
      by_cases h1 : a.1 = b.1
      · have hd1 : @decide (a.1 ≠ b.1) (Classical.propDecidable _) = false :=
          Bool.eq_false_iff.mpr fun ht =>
            ((@decide_eq_true_eq _ (Classical.propDecidable _)).mp ht) h1
        rw [hd1]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : a.2.1 = b.2.1
        · simp [evLeProp, h1, h2]
        · have hb2 : (a.2.1 != b.2.1) = true := bne_iff_ne.mpr h2
          rw [hb2]; simp only [↓reduceIte, decide_eq_true_eq]
          dsimp only [evLeProp]
          constructor
          · intro hle; exact Or.inr ⟨h1, Or.inl (lt_of_le_of_ne hle h2)⟩
          · rintro (hlt | ⟨_, hlt2 | ⟨heq2, _⟩⟩)
            · linarith
            · exact le_of_lt hlt2
            · exact False.elim (h2 heq2)
      · have hd1 : @decide (a.1 ≠ b.1) (Classical.propDecidable _) = true :=
          (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr h1
        rw [hd1]; simp only [↓reduceIte, @decide_eq_true_eq _ (Classical.propDecidable _)]
        dsimp only [evLeProp]
        constructor
        · intro hle; exact Or.inl (lt_of_le_of_ne hle h1)
        · rintro (hlt | ⟨heq, _⟩)
          · exact le_of_lt hlt
          · exact False.elim (h1 heq)

    have polyEventLe_trans : ∀ a b d : ℝ × ℕ × ℕ × ℕ,
        polyEventLe a b = true → polyEventLe b d = true → polyEventLe a d = true := by
      intro a b d hab hbd
      rw [polyEventLe_iff] at hab hbd ⊢
      rcases hab with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;>
        rcases hbd with g1 | ⟨g1, g2 | ⟨g2, g3⟩⟩
      · exact Or.inl (lt_trans h1 g1)
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨h1.trans g1, Or.inl (lt_trans h2 g2)⟩
      · exact Or.inr ⟨h1.trans g1, Or.inl (by omega)⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨h1.trans g1, Or.inl (by omega)⟩
      · exact Or.inr ⟨h1.trans g1, Or.inr ⟨h2.trans g2, le_trans h3 g3⟩⟩

    have polyEventLe_tot : ∀ a b : ℝ × ℕ × ℕ × ℕ,
        (polyEventLe a b || polyEventLe b a) = true := by
      intro a b
      rw [Bool.or_eq_true, polyEventLe_iff, polyEventLe_iff]
      dsimp only [evLeProp]
      rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases lt_trichotomy a.2.1 b.2.1 with h2 | h2 | h2
        · exact Or.inl (Or.inr ⟨h1, Or.inl h2⟩)
        · rcases le_total a.2.2.1 b.2.2.1 with h3 | h3
          · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩)
          · exact Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, h3⟩⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, Or.inl h2⟩)
      · exact Or.inr (Or.inl h1)

    have nodup_flatMap_disj : ∀ (l : List ℕ) (g : ℕ → List ℝ),
        l.Nodup →
        (∀ r ∈ l, (g r).Nodup) →
        (∀ r₁ ∈ l, ∀ r₂ ∈ l, r₁ ≠ r₂ → ∀ x ∈ g r₁, ∀ y ∈ g r₂, x ≠ y) →
        (l.flatMap g).Nodup := by
      intro l g hl hg hdisj
      induction l with
      | nil => simp
      | cons a as ih =>
          rw [List.nodup_cons] at hl
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨hg a List.mem_cons_self,
            ih hl.2 (fun r hr => hg r (List.mem_cons_of_mem _ hr))
              (fun r₁ hr₁ r₂ hr₂ => hdisj r₁ (List.mem_cons_of_mem _ hr₁) r₂ (List.mem_cons_of_mem _ hr₂)),
            ?_⟩
          intro x hx y hy hxy
          rw [List.mem_flatMap] at hy
          rcases hy with ⟨b, hb, hyb⟩
          have hab : a ≠ b := fun h => hl.1 (h ▸ hb)
          exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hab x hx y hyb hxy

    have hevs_pw : ∀ c < polys.length,
        List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (compCrossingEvents crs c) := by
      intro c hc
      let evFn : ℕ → List (ℝ × ℕ × ℕ × ℕ) := fun r =>
        match crs[r]? with
        | none => []
        | some cr =>
            (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
            (if cr.cO == c then
              [((cr.kO : ℝ) + cr.sO, r,
                if cr.isPos then 3 else 1,
                if cr.isPos then 1 else 3)]
             else [])
      let rawEvs := (List.range crs.length).flatMap evFn
      let evs := compCrossingEvents crs c
      have hevs_eq : evs = rawEvs.mergeSort polyEventLe := rfl

      have hevFn_spec : ∀ r (hr : r < crs.length),
          (((evFn r).map Prod.fst).Nodup) ∧
          (∀ x ∈ (evFn r).map Prod.fst,
            projXY (plCurve (polys[c]'hc) x) = (crs[r]'hr).pt) := by
        intro r hr
        let cr := crs[r]'hr
        obtain ⟨hcU, hcO, _, _, _, _, _, _, hxyU, hxyO, _, hne_pair, _⟩ :=
          cr_geom cr (List.getElem_mem hr)
        have hget : crs[r]? = some cr := List.getElem?_eq_getElem hr
        have hd_ev : evFn r =
            (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
            (if cr.cO == c then
              [((cr.kO : ℝ) + cr.sO, r,
                if cr.isPos then 3 else 1,
                if cr.isPos then 1 else 3)]
             else []) := by
          dsimp only [evFn]; rw [hget]
        rw [hd_ev]
        have h_u_xy : cr.cU = c →
            projXY (plCurve (polys[c]'hc) ((cr.kU : ℝ) + cr.sU)) = cr.pt := by
          intro heq
          have hfin : (⟨cr.cU, hcU⟩ : Fin polys.length) = ⟨c, hc⟩ := Fin.ext heq
          have hP : polys[cr.cU]'hcU = polys[c]'hc := by
            simpa using congrArg (fun idx : Fin polys.length => polys[idx.val]'idx.isLt) hfin
          rwa [← hP]
        have h_o_xy : cr.cO = c →
            projXY (plCurve (polys[c]'hc) ((cr.kO : ℝ) + cr.sO)) = cr.pt := by
          intro heq
          have hfin : (⟨cr.cO, hcO⟩ : Fin polys.length) = ⟨c, hc⟩ := Fin.ext heq
          have hP : polys[cr.cO]'hcO = polys[c]'hc := by
            simpa using congrArg (fun idx : Fin polys.length => polys[idx.val]'idx.isLt) hfin
          rwa [← hP]
        cases hbU : (cr.cU == c) <;> cases hbO : (cr.cO == c)
        · simp
        · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.map_cons, List.map_nil]
          refine ⟨List.nodup_singleton _, ?_⟩
          intro x hx; simp at hx; subst hx; exact h_o_xy (beq_iff_eq.mp hbO)
        · simp only [↓reduceIte, Bool.false_eq_true, List.append_nil, List.map_cons, List.map_nil]
          refine ⟨List.nodup_singleton _, ?_⟩
          intro x hx; simp at hx; subst hx; exact h_u_xy (beq_iff_eq.mp hbU)
        · simp only [↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
          have hcU_eq : cr.cU = c := beq_iff_eq.mp hbU
          have hcO_eq : cr.cO = c := beq_iff_eq.mp hbO
          refine ⟨?_, ?_⟩
          · rw [List.nodup_cons]
            refine ⟨?_, List.nodup_singleton _⟩
            simp only [List.mem_singleton]
            intro ht_eq
            exact hne_pair (Prod.ext (hcU_eq.trans hcO_eq.symm) ht_eq)
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact h_u_xy hcU_eq
            · exact h_o_xy hcO_eq

      have hnd_raw_fst : (rawEvs.map Prod.fst).Nodup := by
        dsimp only [rawEvs]
        rw [List.map_flatMap]
        apply nodup_flatMap_disj (List.range crs.length) (fun r => (evFn r).map Prod.fst) List.nodup_range
        · intro r hr
          rw [List.mem_range] at hr
          exact (hevFn_spec r hr).1
        · intro r₁ hr₁ r₂ hr₂ hne x hx y hy hxy
          rw [List.mem_range] at hr₁ hr₂
          have h1 := (hevFn_spec r₁ hr₁).2 x hx
          have h2 := (hevFn_spec r₂ hr₂).2 y hy
          rw [hxy] at h1
          have hfin := hpt_inj ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ (h1.symm.trans h2)
          exact hne (congrArg Fin.val hfin)

      have hnd_evs_fst : (evs.map Prod.fst).Nodup := by
        rw [hevs_eq]
        exact ((List.mergeSort_perm rawEvs polyEventLe).map Prod.fst).nodup_iff.mpr hnd_raw_fst

      have hpw_le : List.Pairwise (fun a b => polyEventLe a b = true) evs := by
        rw [hevs_eq]
        exact List.pairwise_mergeSort polyEventLe_trans polyEventLe_tot rawEvs

      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      dsimp only [evs] at hpw_le hnd_evs_fst
      have hle_ij : evLeProp ((compCrossingEvents crs c)[i]'hi) ((compCrossingEvents crs c)[j]'hj) :=
        (polyEventLe_iff _ _).mp (List.pairwise_iff_getElem.mp hpw_le i j hi hj hij)
      have h1_le : ((compCrossingEvents crs c)[i]'hi).1 ≤ ((compCrossingEvents crs c)[j]'hj).1 := by
        rcases hle_ij with hlt | ⟨heq, _⟩ <;> linarith
      have h1_ne : ((compCrossingEvents crs c)[i]'hi).1 ≠ ((compCrossingEvents crs c)[j]'hj).1 := by
        intro heq
        let idx₁ : Fin ((compCrossingEvents crs c).map Prod.fst).length := ⟨i, by simp [hi]⟩
        let idx₂ : Fin ((compCrossingEvents crs c).map Prod.fst).length := ⟨j, by simp [hj]⟩
        have hget_eq : ((compCrossingEvents crs c).map Prod.fst)[idx₁.val]'idx₁.isLt =
            ((compCrossingEvents crs c).map Prod.fst)[idx₂.val]'idx₂.isLt := by
          simpa [idx₁, idx₂] using heq
        have hinj : idx₁ = idx₂ :=
          (List.nodup_iff_injective_getElem.mp hnd_evs_fst) hget_eq
        have hv : i = j :=
          congrArg (fun x : Fin ((compCrossingEvents crs c).map Prod.fst).length => x.val) hinj
        omega
      exact lt_of_le_of_ne h1_le h1_ne

    exact ⟨hnd_crs, hsound, hcomp, hpt_inj, hevs_pw⟩

  have tri_ray_edge_cross_parity : ∀ (a b c pt : ℝ × ℝ), det2D (b - a) (c - a) ≠ 0 →
      (pt ∉ triHull2D (a, b, c) →
        bne (rayEdgeCross a b pt) (rayEdgeCross b c pt) = rayEdgeCross a c pt) ∧
      (pt ∈ triInt2D (a, b, c) →
        bne (rayEdgeCross a b pt) (rayEdgeCross b c pt) = !rayEdgeCross a c pt) := by
    intro a b c pt hdet_tri
    have rayEdgeCross_symm : ∀ qa qb : ℝ × ℝ, rayEdgeCross qa qb pt = rayEdgeCross qb qa pt := by
      intro qa qb
      unfold rayEdgeCross
      apply Bool.eq_iff_iff.mpr
      rw [@decide_eq_true_eq _ (Classical.propDecidable _),
          @decide_eq_true_eq _ (Classical.propDecidable _)]
      have h_iff : ∀ p q : ℝ × ℝ,
          ((p.2 ≤ pt.2 ∧ pt.2 < q.2) ∨ (q.2 ≤ pt.2 ∧ pt.2 < p.2)) →
          pt.1 < p.1 + (pt.2 - p.2) * (q.1 - p.1) / (q.2 - p.2) →
          ((q.2 ≤ pt.2 ∧ pt.2 < p.2) ∨ (p.2 ≤ pt.2 ∧ pt.2 < q.2)) ∧
            pt.1 < q.1 + (pt.2 - q.2) * (p.1 - q.1) / (p.2 - q.2) := by
        intro p q hy hx
        have hne1 : q.2 - p.2 ≠ 0 := by
          rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;> intro h <;> linarith
        have hne2 : p.2 - q.2 ≠ 0 := fun h => hne1 (by linarith)
        refine ⟨hy.symm, ?_⟩
        have heq : p.1 + (pt.2 - p.2) * (q.1 - p.1) / (q.2 - p.2) =
            q.1 + (pt.2 - q.2) * (p.1 - q.1) / (p.2 - q.2) := by
          field_simp
          ring
        rwa [← heq]
      exact ⟨fun ⟨hy, hx⟩ => h_iff qa qb hy hx, fun ⟨hy, hx⟩ => h_iff qb qa hy hx⟩

    let triCrossParity : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → Bool := fun p q r =>
      bne (bne (rayEdgeCross p q pt) (rayEdgeCross q r pt)) (rayEdgeCross r p pt)

    have hull_bary : ∀ (p q r x : ℝ × ℝ), x ∈ triHull2D (p, q, r) →
        ∃ α ≥ (0 : ℝ), ∃ β ≥ (0 : ℝ), ∃ γ ≥ (0 : ℝ),
          α + β + γ = 1 ∧ x = α • p + β • q + γ • r := by
      intro p q r
      let S : Set (ℝ × ℝ) := {x | ∃ α ≥ (0 : ℝ), ∃ β ≥ (0 : ℝ), ∃ γ ≥ (0 : ℝ),
        α + β + γ = 1 ∧ x = α • p + β • q + γ • r}
      have hsub : ({p, q, r} : Set (ℝ × ℝ)) ⊆ S := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨1, zero_le_one, 0, le_rfl, 0, le_rfl, by ring, by ext <;> simp⟩
        · exact ⟨0, le_rfl, 1, zero_le_one, 0, le_rfl, by ring, by ext <;> simp⟩
        · exact ⟨0, le_rfl, 0, le_rfl, 1, zero_le_one, by ring, by ext <;> simp⟩
      have hconv : Convex ℝ S := by
        rintro x₁ ⟨α₁, hα₁, β₁, hβ₁, γ₁, hγ₁, hs₁, rfl⟩
               x₂ ⟨α₂, hα₂, β₂, hβ₂, γ₂, hγ₂, hs₂, rfl⟩ u v hu hv huv
        refine ⟨u * α₁ + v * α₂, by nlinarith, u * β₁ + v * β₂, by nlinarith,
                u * γ₁ + v * γ₂, by nlinarith, by nlinarith, ?_⟩
        ext <;> simp <;> ring
      exact convexHull_min hsub hconv

    have int_bary : ∀ (p q r x : ℝ × ℝ), x ∈ triInt2D (p, q, r) →
        ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ γ > (0 : ℝ),
          α + β + γ = 1 ∧ x = α • p + β • q + γ • r := by
      intro p q r x ⟨hx_hull, hx_not_ed⟩
      obtain ⟨α, hα, β, hβ, γ, hγ, hsum, hx_eq⟩ := hull_bary p q r x hx_hull
      have hα_pos : 0 < α := by
        rcases eq_or_lt_of_le hα with rfl | hpos
        · exfalso; apply hx_not_ed
          unfold triEdges2D
          left; right
          rw [segment_eq_image]
          refine ⟨γ, ⟨hγ, by linarith⟩, ?_⟩
          have hβ_eq : β = 1 - γ := by linarith
          rw [hx_eq, hβ_eq]
          ext <;> simp
        · exact hpos
      have hβ_pos : 0 < β := by
        rcases eq_or_lt_of_le hβ with rfl | hpos
        · exfalso; apply hx_not_ed
          unfold triEdges2D
          right
          rw [segment_eq_image]
          refine ⟨α, ⟨hα, by linarith⟩, ?_⟩
          have hγ_eq : γ = 1 - α := by linarith
          rw [hx_eq, hγ_eq]
          ext <;> simp <;> ring
        · exact hpos
      have hγ_pos : 0 < γ := by
        rcases eq_or_lt_of_le hγ with rfl | hpos
        · exfalso; apply hx_not_ed
          unfold triEdges2D
          left; left
          rw [segment_eq_image]
          refine ⟨β, ⟨hβ, by linarith⟩, ?_⟩
          have hα_eq : α = 1 - β := by linarith
          rw [hx_eq, hα_eq]
          ext <;> simp
        · exact hpos
      exact ⟨α, hα_pos, β, hβ_pos, γ, hγ_pos, hsum, hx_eq⟩

    have cramer_bary : ∀ (p q r : ℝ × ℝ) (hd : det2D (q - p) (r - p) ≠ 0)
        (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ),
        α₁ + β₁ + γ₁ = 1 → α₂ + β₂ + γ₂ = 1 →
        α₁ • p + β₁ • q + γ₁ • r = α₂ • p + β₂ • q + γ₂ • r →
        α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ := by
      intro p q r hd α₁ β₁ γ₁ α₂ β₂ γ₂ hs₁ hs₂ heq
      have hx : α₁ * p.1 + β₁ * q.1 + γ₁ * r.1 = α₂ * p.1 + β₂ * q.1 + γ₂ * r.1 := by
        simpa using congrArg Prod.fst heq
      have hy : α₁ * p.2 + β₁ * q.2 + γ₁ * r.2 = α₂ * p.2 + β₂ * q.2 + γ₂ * r.2 := by
        simpa using congrArg Prod.snd heq
      have hα₁ : α₁ = 1 - β₁ - γ₁ := by linarith
      have hα₂ : α₂ = 1 - β₂ - γ₂ := by linarith
      rw [hα₁, hα₂] at hx hy
      have hβ_mul : (β₁ - β₂) * det2D (q - p) (r - p) = 0 := by
        calc (β₁ - β₂) * det2D (q - p) (r - p)
            = (((1 - β₁ - γ₁) * p.1 + β₁ * q.1 + γ₁ * r.1) -
               ((1 - β₂ - γ₂) * p.1 + β₂ * q.1 + γ₂ * r.1)) * (r.2 - p.2) -
              (((1 - β₁ - γ₁) * p.2 + β₁ * q.2 + γ₁ * r.2) -
               ((1 - β₂ - γ₂) * p.2 + β₂ * q.2 + γ₂ * r.2)) * (r.1 - p.1) := by
                unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
          _ = 0 := by rw [hx, hy]; ring
      have hγ_mul : (γ₁ - γ₂) * det2D (q - p) (r - p) = 0 := by
        calc (γ₁ - γ₂) * det2D (q - p) (r - p)
            = (q.1 - p.1) * (((1 - β₁ - γ₁) * p.2 + β₁ * q.2 + γ₁ * r.2) -
                             ((1 - β₂ - γ₂) * p.2 + β₂ * q.2 + γ₂ * r.2)) -
              (q.2 - p.2) * (((1 - β₁ - γ₁) * p.1 + β₁ * q.1 + γ₁ * r.1) -
                             ((1 - β₂ - γ₂) * p.1 + β₂ * q.1 + γ₂ * r.1)) := by
                unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
          _ = 0 := by rw [hx, hy]; ring
      have hβ : β₁ = β₂ := sub_eq_zero.mp ((mul_eq_zero.mp hβ_mul).resolve_right hd)
      have hγ : γ₁ = γ₂ := sub_eq_zero.mp ((mul_eq_zero.mp hγ_mul).resolve_right hd)
      exact ⟨by linarith, hβ, hγ⟩

    let u : ℝ × ℝ → Bool := fun v => @decide (pt.2 < v.2) (Classical.propDecidable _)
    have straddle_iff_u : ∀ qa qb : ℝ × ℝ,
        (((qa.2 ≤ pt.2 ∧ pt.2 < qb.2) ∨ (qb.2 ≤ pt.2 ∧ pt.2 < qa.2)) ↔ u qa ≠ u qb) := by
      intro qa qb
      dsimp only [u]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) heq
        · have hqb : @decide (pt.2 < qb.2) (Classical.propDecidable _) = true :=
            (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr h2
          rw [← heq] at hqb
          have hqa := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hqb
          linarith
        · have hqa : @decide (pt.2 < qa.2) (Classical.propDecidable _) = true :=
            (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr h2
          rw [heq] at hqa
          have hqb := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hqa
          linarith
      · intro hne
        by_cases h1 : pt.2 < qa.2 <;> by_cases h2 : pt.2 < qb.2
        · exfalso; apply hne
          rw [(@decide_eq_true_eq _ (Classical.propDecidable _)).mpr h1,
              (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr h2]
        · exact Or.inr ⟨not_lt.mp h2, h1⟩
        · exact Or.inl ⟨not_lt.mp h1, h2⟩
        · exfalso; apply hne
          have hf1 : @decide (pt.2 < qa.2) (Classical.propDecidable _) = false :=
            Bool.eq_false_iff.mpr fun ht => h1 ((@decide_eq_true_eq _ (Classical.propDecidable _)).mp ht)
          have hf2 : @decide (pt.2 < qb.2) (Classical.propDecidable _) = false :=
            Bool.eq_false_iff.mpr fun ht => h2 ((@decide_eq_true_eq _ (Classical.propDecidable _)).mp ht)
          rw [hf1, hf2]

    have core_ab : ∀ (p q r : ℝ × ℝ), det2D (q - p) (r - p) ≠ 0 → u p = u q →
        (pt ∉ triHull2D (p, q, r) → triCrossParity p q r = false) ∧
        (pt ∈ triInt2D (p, q, r) → triCrossParity p q r = true) := by
      intro p q r hd hpq
      have hcross_pq : rayEdgeCross p q pt = false := by
        unfold rayEdgeCross
        apply Bool.eq_false_iff.mpr
        intro ht
        obtain ⟨hstr, _⟩ := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp ht
        exact (straddle_iff_u p q).mp hstr hpq
      by_cases hqr : u q = u r
      · have hcross_qr : rayEdgeCross q r pt = false := by
          unfold rayEdgeCross
          apply Bool.eq_false_iff.mpr
          intro ht
          obtain ⟨hstr, _⟩ := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp ht
          exact (straddle_iff_u q r).mp hstr hqr
        have hcross_rp : rayEdgeCross r p pt = false := by
          unfold rayEdgeCross
          apply Bool.eq_false_iff.mpr
          intro ht
          obtain ⟨hstr, _⟩ := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp ht
          exact (straddle_iff_u r p).mp hstr (hqr.symm.trans hpq.symm)
        refine ⟨fun _ => by simp [triCrossParity, hcross_pq, hcross_qr, hcross_rp], ?_⟩
        intro hint
        exfalso
        obtain ⟨α, hα, β, hβ, γ, hγ, hsum, hpt_eq⟩ := int_bary p q r pt hint
        have hpt_y : pt.2 = α * p.2 + β * q.2 + γ * r.2 := by
          simpa using congrArg Prod.snd hpt_eq
        by_cases hup : pt.2 < p.2
        · have hu_true : u p = true := (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr hup
          have huq : pt.2 < q.2 :=
            (@decide_eq_true_eq _ (Classical.propDecidable _)).mp (hpq.symm.trans hu_true)
          have hur : pt.2 < r.2 :=
            (@decide_eq_true_eq _ (Classical.propDecidable _)).mp (hqr.symm.trans (hpq.symm.trans hu_true))
          have h1 := mul_lt_mul_of_pos_left hup hα
          have h2 := mul_lt_mul_of_pos_left huq hβ
          have h3 := mul_lt_mul_of_pos_left hur hγ
          have hsum_pt : α * pt.2 + β * pt.2 + γ * pt.2 = pt.2 := by
            calc α * pt.2 + β * pt.2 + γ * pt.2 = (α + β + γ) * pt.2 := by ring
              _ = pt.2 := by rw [hsum, one_mul]
          linarith
        · have hup_le : p.2 ≤ pt.2 := not_lt.mp hup
          have hu_false : u p = false :=
            Bool.eq_false_iff.mpr fun ht => hup ((@decide_eq_true_eq _ (Classical.propDecidable _)).mp ht)
          have huq_le : q.2 ≤ pt.2 := by
            by_contra hlt
            have htr : u q = true := (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr (not_le.mp hlt)
            rw [← hpq, hu_false] at htr; cases htr
          have hur_le : r.2 ≤ pt.2 := by
            by_contra hlt
            have htr : u r = true := (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr (not_le.mp hlt)
            rw [← hqr, ← hpq, hu_false] at htr; cases htr
          have ha0 : 0 ≤ α * (pt.2 - p.2) := mul_nonneg (le_of_lt hα) (by linarith)
          have hb0 : 0 ≤ β * (pt.2 - q.2) := mul_nonneg (le_of_lt hβ) (by linarith)
          have hc0 : 0 ≤ γ * (pt.2 - r.2) := mul_nonneg (le_of_lt hγ) (by linarith)
          have hsum0 : α * (pt.2 - p.2) + β * (pt.2 - q.2) + γ * (pt.2 - r.2) = 0 := by
            calc α * (pt.2 - p.2) + β * (pt.2 - q.2) + γ * (pt.2 - r.2)
                = (α + β + γ) * pt.2 - (α * p.2 + β * q.2 + γ * r.2) := by ring
              _ = 0 := by rw [hsum, one_mul, ← hpt_y]; ring
          have hp2 : p.2 = pt.2 := by
            by_contra hne
            have hpos : 0 < α * (pt.2 - p.2) := mul_pos hα (by linarith [lt_of_le_of_ne hup_le hne])
            linarith
          have hq2 : q.2 = pt.2 := by
            by_contra hne
            have hpos : 0 < β * (pt.2 - q.2) := mul_pos hβ (by linarith [lt_of_le_of_ne huq_le hne])
            linarith
          have hr2 : r.2 = pt.2 := by
            by_contra hne
            have hpos : 0 < γ * (pt.2 - r.2) := mul_pos hγ (by linarith [lt_of_le_of_ne hur_le hne])
            linarith
          apply hd
          unfold det2D
          simp only [Prod.fst_sub, Prod.snd_sub, hp2, hq2, hr2]
          ring
      · have hpr : u p ≠ u r := fun h => hqr (hpq.symm.trans h)
        have hstr_qr : (q.2 ≤ pt.2 ∧ pt.2 < r.2) ∨ (r.2 ≤ pt.2 ∧ pt.2 < q.2) :=
          (straddle_iff_u q r).mpr hqr
        have hstr_pr : (p.2 ≤ pt.2 ∧ pt.2 < r.2) ∨ (r.2 ≤ pt.2 ∧ pt.2 < p.2) :=
          (straddle_iff_u p r).mpr hpr
        have hne_qr : r.2 - q.2 ≠ 0 := by rcases hstr_qr with ⟨_, _⟩ | ⟨_, _⟩ <;> intro h <;> linarith
        have hne_pr : r.2 - p.2 ≠ 0 := by rcases hstr_pr with ⟨_, _⟩ | ⟨_, _⟩ <;> intro h <;> linarith
        let t₁ : ℝ := (pt.2 - q.2) / (r.2 - q.2)
        let q₁ : ℝ × ℝ := (1 - t₁) • q + t₁ • r
        let t₂ : ℝ := (pt.2 - p.2) / (r.2 - p.2)
        let q₂ : ℝ × ℝ := (1 - t₂) • p + t₂ • r
        have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := by
          dsimp only [t₁]
          rcases hstr_qr with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
          · have hneg : r.2 - q.2 < 0 := by linarith
            refine ⟨div_nonneg_of_nonpos (by linarith) (by linarith), ?_⟩
            rw [div_le_iff_of_neg hneg]; linarith
        have ht₂_mem : t₂ ∈ Set.Icc (0 : ℝ) 1 := by
          dsimp only [t₂]
          rcases hstr_pr with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
          · have hneg : r.2 - p.2 < 0 := by linarith
            refine ⟨div_nonneg_of_nonpos (by linarith) (by linarith), ?_⟩
            rw [div_le_iff_of_neg hneg]; linarith
        have hq₁_fst : q₁.1 = q.1 + (pt.2 - q.2) * (r.1 - q.1) / (r.2 - q.2) := by
          dsimp only [q₁, t₁]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp; ring
        have hq₁_snd : q₁.2 = pt.2 := by
          dsimp only [q₁, t₁]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp; ring
        have hq₂_fst : q₂.1 = p.1 + (pt.2 - p.2) * (r.1 - p.1) / (r.2 - p.2) := by
          dsimp only [q₂, t₂]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp; ring
        have hq₂_snd : q₂.2 = pt.2 := by
          dsimp only [q₂, t₂]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp; ring
        have hcross_qr : rayEdgeCross q r pt = @decide (pt.1 < q₁.1) (Classical.propDecidable _) := by
          unfold rayEdgeCross
          apply Bool.eq_iff_iff.mpr
          rw [@decide_eq_true_eq _ (Classical.propDecidable _),
              @decide_eq_true_eq _ (Classical.propDecidable _), hq₁_fst]
          exact ⟨fun h => h.2, fun h => ⟨hstr_qr, h⟩⟩
        have hcross_pr : rayEdgeCross p r pt = @decide (pt.1 < q₂.1) (Classical.propDecidable _) := by
          unfold rayEdgeCross
          apply Bool.eq_iff_iff.mpr
          rw [@decide_eq_true_eq _ (Classical.propDecidable _),
              @decide_eq_true_eq _ (Classical.propDecidable _), hq₂_fst]
          exact ⟨fun h => h.2, fun h => ⟨hstr_pr, h⟩⟩
        have hpar_eq : triCrossParity p q r =
            bne (@decide (pt.1 < q₁.1) (Classical.propDecidable _))
                (@decide (pt.1 < q₂.1) (Classical.propDecidable _)) := by
          dsimp only [triCrossParity]
          rw [rayEdgeCross_symm r p, hcross_pq, hcross_qr, hcross_pr]
          simp
        refine ⟨?_, ?_⟩
        · intro hnot_hull
          rw [hpar_eq]
          apply Bool.eq_false_iff.mpr
          intro hbne
          apply hnot_hull
          have hq₁_hull : q₁ ∈ triHull2D (p, q, r) :=
            segment_subset_convexHull (x := q) (y := r) (by simp) (by simp)
              (by rw [segment_eq_image]; exact ⟨t₁, ht₁_mem, rfl⟩)
          have hq₂_hull : q₂ ∈ triHull2D (p, q, r) :=
            segment_subset_convexHull (x := p) (y := r) (by simp) (by simp)
              (by rw [segment_eq_image]; exact ⟨t₂, ht₂_mem, rfl⟩)
          by_cases h1 : pt.1 < q₁.1 <;> by_cases h2 : pt.1 < q₂.1
          · rw [(@decide_eq_true_eq _ (Classical.propDecidable _)).mpr h1,
                (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr h2] at hbne
            cases hbne
          · have hge2 : q₂.1 ≤ pt.1 := not_lt.mp h2
            have hne_q : q₁.1 - q₂.1 ≠ 0 := fun h => by linarith
            let s : ℝ := (pt.1 - q₂.1) / (q₁.1 - q₂.1)
            have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
            have hs1 : 0 ≤ 1 - s := by dsimp [s]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
            have hpt_comb : (1 - s) • q₂ + s • q₁ = pt := by
              ext
              · change (1 - s) * q₂.1 + s * q₁.1 = pt.1; dsimp [s]; field_simp; ring
              · change (1 - s) * q₂.2 + s * q₁.2 = pt.2; rw [hq₁_snd, hq₂_snd]; ring
            rw [← hpt_comb]
            exact (convex_convexHull ℝ _) hq₂_hull hq₁_hull hs1 hs0 (by ring)
          · have hge1 : q₁.1 ≤ pt.1 := not_lt.mp h1
            have hne_q : q₂.1 - q₁.1 ≠ 0 := fun h => by linarith
            let s : ℝ := (pt.1 - q₁.1) / (q₂.1 - q₁.1)
            have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
            have hs1 : 0 ≤ 1 - s := by dsimp [s]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
            have hpt_comb : (1 - s) • q₁ + s • q₂ = pt := by
              ext
              · change (1 - s) * q₁.1 + s * q₂.1 = pt.1; dsimp [s]; field_simp; ring
              · change (1 - s) * q₁.2 + s * q₂.2 = pt.2; rw [hq₁_snd, hq₂_snd]; ring
            rw [← hpt_comb]
            exact (convex_convexHull ℝ _) hq₁_hull hq₂_hull hs1 hs0 (by ring)
          · have hf1 : @decide (pt.1 < q₁.1) (Classical.propDecidable _) = false :=
              Bool.eq_false_iff.mpr fun ht => h1 ((@decide_eq_true_eq _ (Classical.propDecidable _)).mp ht)
            have hf2 : @decide (pt.1 < q₂.1) (Classical.propDecidable _) = false :=
              Bool.eq_false_iff.mpr fun ht => h2 ((@decide_eq_true_eq _ (Classical.propDecidable _)).mp ht)
            rw [hf1, hf2] at hbne
            cases hbne
        · intro hint
          rw [hpar_eq]
          obtain ⟨α, hα, β, hβ, γ, hγ, hsum, hpt_eq⟩ := int_bary p q r pt hint
          have hpt_y : pt.2 = α * p.2 + β * q.2 + γ * r.2 := by
            simpa using congrArg Prod.snd hpt_eq
          have hpt_ne_r2 : pt.2 ≠ r.2 := by
            rcases hstr_qr with ⟨_, hlt⟩ | ⟨_, hlt⟩
            · intro h; linarith
            · have huq_tr : u q = true := (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr hlt
              have hup_lt : pt.2 < p.2 :=
                (@decide_eq_true_eq _ (Classical.propDecidable _)).mp (hpq.trans huq_tr)
              intro heq_r
              have h1 := mul_lt_mul_of_pos_left hup_lt hα
              have h2 := mul_lt_mul_of_pos_left hlt hβ
              have hsum_pt : α * pt.2 + β * pt.2 + γ * pt.2 = pt.2 := by
                calc α * pt.2 + β * pt.2 + γ * pt.2 = (α + β + γ) * pt.2 := by ring
                  _ = pt.2 := by rw [hsum, one_mul]
              rw [← heq_r] at hpt_y
              linarith
          have ht₁_ne1 : t₁ ≠ 1 := by
            intro h1
            apply hpt_ne_r2
            have : pt.2 - q.2 = r.2 - q.2 := (div_eq_one_iff_eq hne_qr).mp h1
            linarith
          have ht₂_ne1 : t₂ ≠ 1 := by
            intro h1
            apply hpt_ne_r2
            have : pt.2 - p.2 = r.2 - p.2 := (div_eq_one_iff_eq hne_pr).mp h1
            linarith
          have h1_sub_t₁ : 0 < 1 - t₁ :=
            lt_of_le_of_ne (by linarith [ht₁_mem.2]) (sub_ne_zero.mpr ht₁_ne1.symm).symm
          have h1_sub_t₂ : 0 < 1 - t₂ :=
            lt_of_le_of_ne (by linarith [ht₂_mem.2]) (sub_ne_zero.mpr ht₂_ne1.symm).symm
          have hq_ne : q₁.1 ≠ q₂.1 := by
            intro hfst_eq
            have hq_eq : q₁ = q₂ := Prod.ext hfst_eq (hq₁_snd.trans hq₂_snd.symm)
            have hbary_eq : (0 : ℝ) • p + (1 - t₁) • q + t₁ • r =
                (1 - t₂) • p + (0 : ℝ) • q + t₂ • r := by
              simpa [q₁, q₂] using hq_eq
            have ⟨_, hβ0, _⟩ := cramer_bary p q r hd 0 (1 - t₁) t₁ (1 - t₂) 0 t₂
              (by ring) (by ring) hbary_eq
            linarith
          have hq_sub_ne : q₁.1 - q₂.1 ≠ 0 := sub_ne_zero.mpr hq_ne
          let θ : ℝ := (pt.1 - q₂.1) / (q₁.1 - q₂.1)
          have hθ_comb : θ • q₁ + (1 - θ) • q₂ = pt := by
            ext
            · change θ * q₁.1 + (1 - θ) * q₂.1 = pt.1; dsimp [θ]; field_simp; ring
            · change θ * q₁.2 + (1 - θ) * q₂.2 = pt.2; rw [hq₁_snd, hq₂_snd]; ring
          have hbary_θ : ((1 - θ) * (1 - t₂)) • p + (θ * (1 - t₁)) • q +
              (θ * t₁ + (1 - θ) * t₂) • r = α • p + β • q + γ • r := by
            calc ((1 - θ) * (1 - t₂)) • p + (θ * (1 - t₁)) • q + (θ * t₁ + (1 - θ) * t₂) • r
                = θ • q₁ + (1 - θ) • q₂ := by dsimp [q₁, q₂]; ext <;> simp <;> ring
              _ = pt := hθ_comb
              _ = α • p + β • q + γ • r := hpt_eq
          obtain ⟨hα_θ, hβ_θ, _⟩ := cramer_bary p q r hd
            ((1 - θ) * (1 - t₂)) (θ * (1 - t₁)) (θ * t₁ + (1 - θ) * t₂)
            α β γ (by ring) hsum hbary_θ
          have hθ_pos : 0 < θ := by nlinarith
          have hθ_lt1 : θ < 1 := by nlinarith
          have hdiff2 : pt.1 - q₂.1 = θ * (q₁.1 - q₂.1) := by dsimp [θ]; field_simp
          have hdiff1 : q₁.1 - pt.1 = (1 - θ) * (q₁.1 - q₂.1) := by linarith
          rcases lt_or_gt_of_ne hq_ne with hlt_q | hgt_q
          · have hpt_gt1 : q₁.1 < pt.1 := by nlinarith
            have hpt_lt2 : pt.1 < q₂.1 := by nlinarith
            have hf1 : @decide (pt.1 < q₁.1) (Classical.propDecidable _) = false :=
              Bool.eq_false_iff.mpr fun ht =>
                (not_lt_of_gt hpt_gt1) ((@decide_eq_true_eq _ (Classical.propDecidable _)).mp ht)
            rw [hf1, (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr hpt_lt2]
            rfl
          · have hpt_lt1 : pt.1 < q₁.1 := by nlinarith
            have hpt_gt2 : q₂.1 < pt.1 := by nlinarith
            have hf2 : @decide (pt.1 < q₂.1) (Classical.propDecidable _) = false :=
              Bool.eq_false_iff.mpr fun ht =>
                (not_lt_of_gt hpt_gt2) ((@decide_eq_true_eq _ (Classical.propDecidable _)).mp ht)
            rw [(@decide_eq_true_eq _ (Classical.propDecidable _)).mpr hpt_lt1, hf2]
            rfl

    have cyc_det : ∀ p q r : ℝ × ℝ, det2D (q - p) (r - p) ≠ 0 → det2D (r - q) (p - q) ≠ 0 := by
      intro p q r hd h0
      apply hd
      have : det2D (q - p) (r - p) = det2D (r - q) (p - q) := by
        unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [this, h0]

    have cyc_hull : ∀ p q r : ℝ × ℝ, triHull2D (q, r, p) = triHull2D (p, q, r) := by
      intro p q r
      unfold triHull2D
      congr 1
      ext x; simp; tauto

    have cyc_int : ∀ p q r : ℝ × ℝ, triInt2D (q, r, p) = triInt2D (p, q, r) := by
      intro p q r
      unfold triInt2D
      rw [cyc_hull]
      congr 1
      unfold triEdges2D
      ext x; simp; tauto

    have cyc_par : ∀ p q r : ℝ × ℝ, triCrossParity q r p = triCrossParity p q r := by
      intro p q r
      dsimp only [triCrossParity]
      cases rayEdgeCross p q pt <;> cases rayEdgeCross q r pt <;> cases rayEdgeCross r p pt <;> rfl

    have h_all : (pt ∉ triHull2D (a, b, c) → triCrossParity a b c = false) ∧
        (pt ∈ triInt2D (a, b, c) → triCrossParity a b c = true) := by
      cases hua : u a <;> cases hub : u b <;> cases huc : u c
      · exact core_ab a b c hdet_tri (hua.trans hub.symm)
      · exact core_ab a b c hdet_tri (hua.trans hub.symm)
      · have h := core_ab c a b (cyc_det b c a (cyc_det a b c hdet_tri)) (huc.trans hua.symm)
        rwa [cyc_hull b c a, cyc_hull a b c, cyc_int b c a, cyc_int a b c,
             cyc_par b c a, cyc_par a b c] at h
      · have h := core_ab b c a (cyc_det a b c hdet_tri) (hub.trans huc.symm)
        rwa [cyc_hull a b c, cyc_int a b c, cyc_par a b c] at h
      · have h := core_ab b c a (cyc_det a b c hdet_tri) (hub.trans huc.symm)
        rwa [cyc_hull a b c, cyc_int a b c, cyc_par a b c] at h
      · have h := core_ab c a b (cyc_det b c a (cyc_det a b c hdet_tri)) (huc.trans hua.symm)
        rwa [cyc_hull b c a, cyc_hull a b c, cyc_int b c a, cyc_int a b c,
             cyc_par b c a, cyc_par a b c] at h
      · exact core_ab a b c hdet_tri (hua.trans hub.symm)
      · exact core_ab a b c hdet_tri (hua.trans hub.symm)

    refine ⟨?_, ?_⟩
    · intro hnot
      have hf := h_all.1 hnot
      dsimp only [triCrossParity] at hf
      rw [rayEdgeCross_symm c a] at hf
      revert hf
      cases bne (rayEdgeCross a b pt) (rayEdgeCross b c pt) <;> cases rayEdgeCross a c pt <;> decide
    · intro hint
      have ht := h_all.2 hint
      dsimp only [triCrossParity] at ht
      rw [rayEdgeCross_symm c a] at ht
      revert ht
      cases bne (rayEdgeCross a b pt) (rayEdgeCross b c pt) <;> cases rayEdgeCross a c pt <;> decide

  rcases hCom with ⟨hReg₁, hReg₂, hm, hdet, ⟨hlen, hOther, hP₁, hP₂⟩,
    hTriInt₁, hTriDisjOther, hMidAvoid⟩
  let m := L₁.length
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  let TInt := triInt2D (projXY A, projXY B, projXY C)

  have hCat₁ : RegularCrossingCatalog polys₁ := regular_crossing_catalog_of_regular polys₁ hReg₁
  have hCat₂ : RegularCrossingCatalog polys₂ := regular_crossing_catalog_of_regular polys₂ hReg₂
  have hdet2D : det2D (projXY B - projXY A) (projXY C - projXY A) ≠ 0 := by
    simpa [det2D, det2XY] using hdet
  have hParity : ∀ pt : ℝ × ℝ,
      (pt ∉ triHull2D (projXY A, projXY B, projXY C) →
        bne (rayEdgeCross (projXY A) (projXY B) pt) (rayEdgeCross (projXY B) (projXY C) pt) =
          rayEdgeCross (projXY A) (projXY C) pt) ∧
      (pt ∈ triInt2D (projXY A, projXY B, projXY C) →
        bne (rayEdgeCross (projXY A) (projXY B) pt) (rayEdgeCross (projXY B) (projXY C) pt) =
          !rayEdgeCross (projXY A) (projXY C) pt) :=
    fun pt => tri_ray_edge_cross_parity (projXY A) (projXY B) (projXY C) pt hdet2D

  have hSurf₂ : IsValidSurfLabeling polys₂ scs q := ⟨hSurf.1.trans hlen, hSurf.2⟩

  have getD_app_left : ∀ (u v : List R3) (k : ℕ), k < u.length →
      (u ++ v).getD k 0 = u.getD k 0 := by
    intro u v k hk
    have hk' : k < (u ++ v).length := by simp; omega
    rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hk, List.getElem_append_left hk]

  have getD_app_right : ∀ (u v : List R3) (k : ℕ), u.length ≤ k → k < u.length + v.length →
      (u ++ v).getD k 0 = v.getD (k - u.length) 0 := by
    intro u v k hle hlt
    have hk' : k < (u ++ v).length := by simp [hlt]
    have hk'' : k - u.length < v.length := by omega
    rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hk'', List.getElem_append_right hle]

  let P₁ := L₁ ++ [A, C] ++ L₂
  let P₂ := L₁ ++ [A, B, C] ++ L₂
  have hP₁_getD : polys₁.getD i.val [] = P₁ := by
    rw [List.getD_eq_getElem _ _ i.isLt, hP₁]
  have hi₂ : i.val < polys₂.length := hlen ▸ i.isLt
  have hP₂_getD : polys₂.getD i.val [] = P₂ := by
    rw [List.getD_eq_getElem _ _ hi₂, hP₂]
  have hP₁_assoc : P₁ = L₁ ++ (A :: C :: L₂) := by simp [P₁]
  have hP₂_assoc : P₂ = L₁ ++ (A :: B :: C :: L₂) := by simp [P₂]
  have hn₁ : P₁.length = m + 2 + L₂.length := by simp [P₁, m]; omega
  have hn₂ : P₂.length = m + 3 + L₂.length := by simp [P₂, m]; omega

  have hP₁_m : P₁.getD m 0 = A := by
    rw [hP₁_assoc, getD_app_right L₁ (A :: C :: L₂) m le_rfl (by simp [m])]
    simp [m]
  have hP₁_m1 : P₁.getD (m + 1) 0 = C := by
    rw [hP₁_assoc, getD_app_right L₁ (A :: C :: L₂) (m + 1) (by omega) (by simp [m])]
    have : m + 1 - L₁.length = 1 := by omega
    rw [this]; rfl
  have hP₂_m : P₂.getD m 0 = A := by
    rw [hP₂_assoc, getD_app_right L₁ (A :: B :: C :: L₂) m le_rfl (by simp [m])]
    simp [m]
  have hP₂_m1 : P₂.getD (m + 1) 0 = B := by
    rw [hP₂_assoc, getD_app_right L₁ (A :: B :: C :: L₂) (m + 1) (by omega) (by simp [m])]
    have : m + 1 - L₁.length = 1 := by omega
    rw [this]; rfl
  have hP₂_m2 : P₂.getD (m + 2) 0 = C := by
    rw [hP₂_assoc, getD_app_right L₁ (A :: B :: C :: L₂) (m + 2) (by omega) (by simp [m])]
    have : m + 2 - L₁.length = 2 := by omega
    rw [this]; rfl

  have hP_after_m : ∀ k, m < k → k < P₁.length → P₂.getD (k + 1) 0 = P₁.getD k 0 := by
    intro k hmk hk
    rw [hP₁_assoc, hP₂_assoc,
        getD_app_right L₁ (A :: C :: L₂) k (by omega) (by simp [m] at hn₁ ⊢; omega),
        getD_app_right L₁ (A :: B :: C :: L₂) (k + 1) (by omega) (by simp [m] at hn₁ ⊢; omega)]
    let d := k - m - 1
    have hd1 : k - L₁.length = d + 1 := by omega
    have hd2 : k + 1 - L₁.length = d + 2 := by omega
    rw [hd1, hd2]
    rfl

  have hActSeg₁ : polyEdgeSeg2D polys₁ i.val m = segment ℝ (projXY A) (projXY C) := by
    unfold polyEdgeSeg2D; dsimp only
    rw [hP₁_getD, Nat.mod_eq_of_lt (by omega : m + 1 < P₁.length), hP₁_m, hP₁_m1]
  have hActSeg₂_a : polyEdgeSeg2D polys₂ i.val m = segment ℝ (projXY A) (projXY B) := by
    unfold polyEdgeSeg2D; dsimp only
    rw [hP₂_getD, Nat.mod_eq_of_lt (by omega : m + 1 < P₂.length), hP₂_m, hP₂_m1]
  have hActSeg₂_b : polyEdgeSeg2D polys₂ i.val (m + 1) = segment ℝ (projXY B) (projXY C) := by
    unfold polyEdgeSeg2D; dsimp only
    rw [hP₂_getD, Nat.mod_eq_of_lt (by omega : m + 1 + 1 < P₂.length), hP₂_m1, hP₂_m2]

  have hShiftSync : ∀ c < polys₁.length, ∀ k < (polys₁.getD c []).length, (c, k) ≠ (i.val, m) →
      let k' := shiftTriEdge i.val m c k
      k' < (polys₂.getD c []).length ∧
      (polys₂.getD c []).getD k' 0 = (polys₁.getD c []).getD k 0 ∧
      (polys₂.getD c []).getD ((k' + 1) % (polys₂.getD c []).length) 0 =
        (polys₁.getD c []).getD ((k + 1) % (polys₁.getD c []).length) 0 ∧
      polyEdgeSeg2D polys₂ c k' = polyEdgeSeg2D polys₁ c k := by
    intro c hc k hk hne
    by_cases hci : c = i.val
    · subst hci
      have hkm : k ≠ m := fun h => hne (by rw [h])
      rw [hP₁_getD] at hk
      have h_verts :
          let k' := shiftTriEdge i.val m i.val k
          k' < P₂.length ∧
          P₂.getD k' 0 = P₁.getD k 0 ∧
          P₂.getD ((k' + 1) % P₂.length) 0 = P₁.getD ((k + 1) % P₁.length) 0 := by
        rcases lt_or_gt_of_ne hkm with hlt | hgt
        · have hsh : shiftTriEdge i.val m i.val k = k := by
            unfold shiftTriEdge; simp [not_lt.mpr (le_of_lt hlt)]
          dsimp only; rw [hsh]
          refine ⟨by omega, ?_, ?_⟩
          · rw [hP₁_assoc, hP₂_assoc, getD_app_left L₁ _ k hlt, getD_app_left L₁ _ k hlt]
          · rw [Nat.mod_eq_of_lt (by omega : k + 1 < P₂.length),
                Nat.mod_eq_of_lt (by omega : k + 1 < P₁.length)]
            rcases eq_or_lt_of_le (show k + 1 ≤ m by omega) with heq | hlt1
            · rw [heq, hP₂_m, hP₁_m]
            · rw [hP₁_assoc, hP₂_assoc, getD_app_left L₁ _ (k + 1) hlt1,
                  getD_app_left L₁ _ (k + 1) hlt1]
        · have hsh : shiftTriEdge i.val m i.val k = k + 1 := by
            unfold shiftTriEdge; simp [hgt]
          dsimp only; rw [hsh]
          refine ⟨by omega, hP_after_m k hgt hk, ?_⟩
          rcases eq_or_lt_of_le (show k + 1 ≤ P₁.length by omega) with heq | hlt1
          · have heq2 : P₁.length + 1 = P₂.length := by omega
            rw [heq, heq2, Nat.mod_self, Nat.mod_self, hP₁_assoc, hP₂_assoc,
                getD_app_left L₁ _ 0 (by omega), getD_app_left L₁ _ 0 (by omega)]
          · rw [Nat.mod_eq_of_lt (by omega : k + 1 + 1 < P₂.length),
                Nat.mod_eq_of_lt hlt1]
            exact hP_after_m (k + 1) (by omega) hlt1
      obtain ⟨hk', hv1, hv2⟩ := h_verts
      dsimp only
      rw [hP₁_getD, hP₂_getD]
      refine ⟨hk', hv1, hv2, ?_⟩
      unfold polyEdgeSeg2D; dsimp only
      rw [hP₁_getD, hP₂_getD, hv1, hv2]
    · have hsh : shiftTriEdge i.val m c k = k := by
        unfold shiftTriEdge; simp [hci]
      have hP_eq : polys₂.getD c [] = polys₁.getD c [] := by
        have hc2 : c < polys₂.length := hlen ▸ hc
        rw [List.getD_eq_getElem _ _ hc2, List.getD_eq_getElem _ _ hc]
        exact (hOther ⟨c, hc⟩ (fun h => hci (congrArg Fin.val h))).symm
      dsimp only
      rw [hsh, hP_eq]
      refine ⟨hk, rfl, rfl, ?_⟩
      unfold polyEdgeSeg2D
      rw [hP_eq]

  have hShiftSurj : ∀ c < polys₂.length, ∀ k₂ < (polys₂.getD c []).length,
      (c = i.val ∧ k₂ = m) ∨ (c = i.val ∧ k₂ = m + 1) ∨
      (∃ k < (polys₁.getD c []).length, (c, k) ≠ (i.val, m) ∧ k₂ = shiftTriEdge i.val m c k) := by
    intro c hc₂ k₂ hk₂
    have hc₁ : c < polys₁.length := hlen.symm ▸ hc₂
    by_cases hci : c = i.val
    · subst hci
      rw [hP₂_getD] at hk₂
      by_cases hlt : k₂ < m
      · right; right
        refine ⟨k₂, by rw [hP₁_getD]; omega, fun h => by have := Prod.mk.inj h; omega, ?_⟩
        unfold shiftTriEdge; simp [not_lt.mpr (le_of_lt hlt)]
      · by_cases heq0 : k₂ = m
        · exact Or.inl ⟨rfl, heq0⟩
        · by_cases heq1 : k₂ = m + 1
          · exact Or.inr (Or.inl ⟨rfl, heq1⟩)
          · right; right
            refine ⟨k₂ - 1, by rw [hP₁_getD]; omega, fun h => by have := Prod.mk.inj h; omega, ?_⟩
            unfold shiftTriEdge
            have hgt : m < k₂ - 1 := by omega
            simp only [true_and, hgt, ↓reduceIte]
            omega
    · right; right
      have hP_eq : polys₂.getD c [] = polys₁.getD c [] := by
        rw [List.getD_eq_getElem _ _ hc₂, List.getD_eq_getElem _ _ hc₁]
        exact (hOther ⟨c, hc₁⟩ (fun h => hci (congrArg Fin.val h))).symm
      refine ⟨k₂, by rwa [← hP_eq], fun h => hci (Prod.mk.inj h).1, ?_⟩
      unfold shiftTriEdge; simp [hci]

  have seg_edge_param : ∀ (P : List R3) (k : ℕ) (hk : k < P.length) (x : R3),
      x ∈ segment ℝ (P.getD k 0) (P.getD ((k + 1) % P.length) 0) →
      ∃ s ∈ Set.Ico (0 : ℝ) (P.length : ℝ),
        plCurve P s = x ∧
        (Int.floor s = (k : ℤ) ∨ Int.floor s = (((k + 1) % P.length : ℕ) : ℤ)) := by
    intro P k hk x hx
    have hk_mod : (k + 1) % P.length < P.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk)
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk_mod, segment_eq_image] at hx
    rcases hx with ⟨α, ⟨hα0, hα1⟩, rfl⟩
    rcases eq_or_lt_of_le hα1 with rfl | hα_lt
    · obtain ⟨hmem, hev⟩ := plCurve_edge_eval0 P ((k + 1) % P.length) hk_mod 0 le_rfl zero_lt_one
      refine ⟨(((k + 1) % P.length : ℕ) : ℝ), ?_, ?_, Or.inr (Int.floor_natCast _)⟩
      · simpa using hmem
      · simpa using hev
    · obtain ⟨hmem, hev⟩ := plCurve_edge_eval0 P k hk α hα0 hα_lt
      refine ⟨(k : ℝ) + α, hmem, hev, Or.inl ?_⟩
      exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

  have hNonIncDisj : ∀ c k, IsNonIncBgEdgeIdx polys₁ i m c k →
      let P := polys₁.getD c []
      Disjoint (segment ℝ (P.getD k 0) (P.getD ((k + 1) % P.length) 0))
        (convexHull ℝ ({A, B, C} : Set R3)) := by
    intro c k ⟨hc, hk, hne_m1, hne_m, hne_p1⟩
    rw [Set.disjoint_left]
    intro x hx_seg hx_tri
    obtain ⟨s₁, hs₁_mem, hs₁_eq, hs₁_fl⟩ := seg_edge_param (polys₁.getD c []) k hk x hx_seg
    have hPc_eq : polys₁.getD c [] = polys₁[c]'hc := List.getD_eq_getElem _ _ hc
    have hx_img : x ∈ plPolyImage (polys₁[c]'hc) := by
      rw [← hPc_eq] at *
      exact ⟨s₁, hs₁_mem, hs₁_eq⟩
    by_cases hci : c = i.val
    · subst hci
      have hx_inter : x ∈ plPolyImage (polys₁[i.val]'i.isLt) ∩ convexHull ℝ ({A, B, C} : Set R3) :=
        ⟨hx_img, hx_tri⟩
      rw [hTriInt₁] at hx_inter
      have hAC_seg : segment ℝ A C =
          segment ℝ (P₁.getD m 0) (P₁.getD ((m + 1) % P₁.length) 0) := by
        rw [Nat.mod_eq_of_lt (by omega : m + 1 < P₁.length), hP₁_m, hP₁_m1]
      rw [hAC_seg] at hx_inter
      obtain ⟨s₂, hs₂_mem, hs₂_eq, hs₂_fl⟩ :=
        seg_edge_param P₁ m (by omega) x hx_inter
      have hSimple : IsSimplePoly (polys₁[i.val]'i.isLt) :=
        hReg₁.1.2.1 _ (List.getElem_mem i.isLt)
      rw [hP₁_getD] at hs₁_mem hs₁_eq hs₁_fl hk
      rw [hP₁] at hSimple
      have hs_eq : s₁ = s₂ := hSimple.2 s₁ hs₁_mem s₂ hs₂_mem (hs₁_eq.trans hs₂_eq.symm)
      have hfl_eq : Int.floor s₁ = Int.floor s₂ := congrArg Int.floor hs_eq
      have hm_mod : (m + 1) % P₁.length = m + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm_mod] at hs₂_fl
      rcases hs₁_fl with h1 | h1 <;> rcases hs₂_fl with h2 | h2
      · have hk_eq : k = m := Int.ofNat.inj (h1.symm.trans (hfl_eq.trans h2))
        exact hne_m (Prod.ext rfl hk_eq)
      · have hk_eq : k = m + 1 := Int.ofNat.inj (h1.symm.trans (hfl_eq.trans h2))
        exact hne_p1 (Prod.ext rfl hk_eq)
      · have hmod_eq : (k + 1) % P₁.length = m :=
          Int.ofNat.inj (h1.symm.trans (hfl_eq.trans h2))
        rcases eq_or_lt_of_le (show k + 1 ≤ P₁.length by omega) with hk_end | hk_lt
        · rw [hk_end, Nat.mod_self] at hmod_eq
          omega
        · rw [Nat.mod_eq_of_lt hk_lt] at hmod_eq
          have hk_eq : k = m - 1 := by omega
          exact hne_m1 (Prod.ext rfl hk_eq)
      · have hmod_eq : (k + 1) % P₁.length = m + 1 :=
          Int.ofNat.inj (h1.symm.trans (hfl_eq.trans h2))
        rcases eq_or_lt_of_le (show k + 1 ≤ P₁.length by omega) with hk_end | hk_lt
        · rw [hk_end, Nat.mod_self] at hmod_eq
          omega
        · rw [Nat.mod_eq_of_lt hk_lt] at hmod_eq
          have hk_eq : k = m := by omega
          exact hne_m (Prod.ext rfl hk_eq)
    · exact Set.disjoint_left.mp
        (hTriDisjOther ⟨c, hc⟩ (fun h => hci (congrArg Fin.val h))) hx_img hx_tri

  have filter_mod2_eq_foldr : ∀ {α : Type} (p : α → Bool) (l : List α),
      ((l.filter p).length % 2 == 1) = l.foldr (fun x acc => bne (p x) acc) false := by
    intro α p l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        rw [List.filter_cons, List.foldr_cons, ← ih]
        cases hpx : p x
        · simp
        · simp only [↓reduceIte, List.length_cons, Bool.true_bne]
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
          omega

  have foldr_bne_append : ∀ {α : Type} (p : α → Bool) (l₁ l₂ : List α),
      (l₁ ++ l₂).foldr (fun x acc => bne (p x) acc) false =
        bne (l₁.foldr (fun x acc => bne (p x) acc) false)
            (l₂.foldr (fun x acc => bne (p x) acc) false) := by
    intro α p l₁ l₂
    induction l₁ with
    | nil => simp
    | cons x xs ih =>
        simp only [List.cons_append, List.foldr_cons, ih]
        cases p x <;> cases xs.foldr (fun x acc => bne (p x) acc) false <;>
          cases l₂.foldr (fun x acc => bne (p x) acc) false <;> rfl

  have hRayXor : ∀ pt : ℝ × ℝ,
      bne (rayColor polys₂ pt) (rayColor polys₁ pt) =
        bne (bne (rayEdgeCross (projXY A) (projXY B) pt) (rayEdgeCross (projXY B) (projXY C) pt))
            (rayEdgeCross (projXY A) (projXY C) pt) := by
    intro pt
    let pred : (ℝ × ℝ) × (ℝ × ℝ) → Bool := fun e => rayEdgeCross e.1 e.2 pt
    let xorL : List ((ℝ × ℝ) × (ℝ × ℝ)) → Bool := fun l =>
      l.foldr (fun x acc => bne (pred x) acc) false
    have hrc₁ : rayColor polys₁ pt = xorL (linkEdges2D polys₁) := filter_mod2_eq_foldr pred _
    have hrc₂ : rayColor polys₂ pt = xorL (linkEdges2D polys₂) := filter_mod2_eq_foldr pred _
    rw [hrc₁, hrc₂]
    have htake_eq : polys₁.take i.val = polys₂.take i.val := by
      apply List.ext_getElem (by simp [hlen])
      intro j hj1 hj2
      simp only [List.getElem_take]
      have hj_lt : j < polys₁.length := by simp at hj1; omega
      exact hOther ⟨j, hj_lt⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; simp at hj1; omega)
    have hdrop_eq : polys₁.drop (i.val + 1) = polys₂.drop (i.val + 1) := by
      apply List.ext_getElem (by simp [hlen])
      intro j hj1 hj2
      simp only [List.getElem_drop]
      have hj_lt : i.val + 1 + j < polys₁.length := by simp at hj1; omega
      exact hOther ⟨i.val + 1 + j, hj_lt⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    have hsplit₁ : polys₁ = polys₁.take i.val ++ [P₁] ++ polys₁.drop (i.val + 1) := by
      conv_lhs => rw [← List.take_append_drop i.val polys₁, List.drop_eq_getElem_cons i.isLt, hP₁]
      simp [P₁]
    have hsplit₂ : polys₂ = polys₁.take i.val ++ [P₂] ++ polys₁.drop (i.val + 1) := by
      conv_lhs => rw [← List.take_append_drop i.val polys₂, List.drop_eq_getElem_cons hi₂, hP₂]
      rw [← htake_eq, ← hdrop_eq]
      simp [P₂]
    have hle₁ : linkEdges2D polys₁ =
        linkEdges2D (polys₁.take i.val) ++ polyEdges2D P₁ ++ linkEdges2D (polys₁.drop (i.val + 1)) := by
      conv_lhs => rw [hsplit₁]
      simp [linkEdges2D, List.flatMap_append]
    have hle₂ : linkEdges2D polys₂ =
        linkEdges2D (polys₁.take i.val) ++ polyEdges2D P₂ ++ linkEdges2D (polys₁.drop (i.val + 1)) := by
      conv_lhs => rw [hsplit₂]
      simp [linkEdges2D, List.flatMap_append]
    let f₁ : ℕ → (ℝ × ℝ) × (ℝ × ℝ) := fun k =>
      (projXY (P₁.getD k 0), projXY (P₁.getD ((k + 1) % P₁.length) 0))
    let f₂ : ℕ → (ℝ × ℝ) × (ℝ × ℝ) := fun k =>
      (projXY (P₂.getD k 0), projXY (P₂.getD ((k + 1) % P₂.length) 0))
    have h_range₁ : List.range P₁.length =
        List.range m ++ [m] ++ (List.range (L₂.length + 1)).map (fun d => m + 1 + d) := by
      have hlen_eq : P₁.length = (m + 1) + (L₂.length + 1) := by omega
      rw [hlen_eq, List.range_add, List.range_succ]
    have h_range₂ : List.range P₂.length =
        List.range m ++ [m, m + 1] ++ (List.range (L₂.length + 1)).map (fun d => m + 2 + d) := by
      have hlen_eq : P₂.length = (m + 2) + (L₂.length + 1) := by omega
      rw [hlen_eq, List.range_add, show m + 2 = (m + 1) + 1 by omega, List.range_succ, List.range_succ]
      simp [List.append_assoc]
    have hpre_eq : (List.range m).map f₂ = (List.range m).map f₁ := by
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      have hs := hShiftSync i.val i.isLt k (by rw [hP₁_getD]; omega)
        (fun h => by have := Prod.mk.inj h; omega)
      have hsh : shiftTriEdge i.val m i.val k = k := by
        unfold shiftTriEdge; simp [not_lt.mpr (le_of_lt hk)]
      dsimp only at hs
      rw [hsh, hP₁_getD, hP₂_getD] at hs
      dsimp only [f₁, f₂]
      rw [hs.2.1, hs.2.2.1]
    have hsuf_eq : ((List.range (L₂.length + 1)).map (fun d => m + 2 + d)).map f₂ =
        ((List.range (L₂.length + 1)).map (fun d => m + 1 + d)).map f₁ := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro d hd
      rw [List.mem_range] at hd
      have hs := hShiftSync i.val i.isLt (m + 1 + d) (by rw [hP₁_getD]; omega)
        (fun h => by have := Prod.mk.inj h; omega)
      have hsh : shiftTriEdge i.val m i.val (m + 1 + d) = m + 2 + d := by
        unfold shiftTriEdge
        have hgt : m < m + 1 + d := by omega
        simp only [true_and, hgt, ↓reduceIte]; omega
      dsimp only at hs
      rw [hsh, hP₁_getD, hP₂_getD] at hs
      dsimp only [Function.comp, f₁, f₂]
      rw [hs.2.1, hs.2.2.1]
    have hf₁_m : f₁ m = (projXY A, projXY C) := by
      dsimp only [f₁]
      rw [Nat.mod_eq_of_lt (by omega : m + 1 < P₁.length), hP₁_m, hP₁_m1]
    have hf₂_m : f₂ m = (projXY A, projXY B) := by
      dsimp only [f₂]
      rw [Nat.mod_eq_of_lt (by omega : m + 1 < P₂.length), hP₂_m, hP₂_m1]
    have hf₂_m1 : f₂ (m + 1) = (projXY B, projXY C) := by
      dsimp only [f₂]
      rw [Nat.mod_eq_of_lt (by omega : m + 1 + 1 < P₂.length), hP₂_m1, hP₂_m2]
    have hpe₁ : polyEdges2D P₁ =
        (List.range m).map f₁ ++ [(projXY A, projXY C)] ++
          ((List.range (L₂.length + 1)).map (fun d => m + 1 + d)).map f₁ := by
      unfold polyEdges2D
      change (List.range P₁.length).map f₁ = _
      rw [h_range₁, List.map_append, List.map_append, List.map_singleton, hf₁_m]
    have hpe₂ : polyEdges2D P₂ =
        (List.range m).map f₁ ++ [(projXY A, projXY B), (projXY B, projXY C)] ++
          ((List.range (L₂.length + 1)).map (fun d => m + 1 + d)).map f₁ := by
      unfold polyEdges2D
      change (List.range P₂.length).map f₂ = _
      rw [h_range₂, List.map_append, List.map_append, hpre_eq, hsuf_eq]
      simp [hf₂_m, hf₂_m1]
    rw [hle₁, hle₂, hpe₁, hpe₂]
    dsimp only [xorL]
    simp only [foldr_bne_append, List.foldr_cons, List.foldr_nil]
    dsimp only [pred]
    cases (linkEdges2D (polys₁.take i.val)).foldr (fun x acc => bne (pred x) acc) false <;>
      cases ((List.range m).map f₁).foldr (fun x acc => bne (pred x) acc) false <;>
      cases (((List.range (L₂.length + 1)).map (fun d => m + 1 + d)).map f₁).foldr
        (fun x acc => bne (pred x) acc) false <;>
      cases (linkEdges2D (polys₁.drop (i.val + 1))).foldr (fun x acc => bne (pred x) acc) false <;>
      cases rayEdgeCross (projXY A) (projXY B) pt <;>
      cases rayEdgeCross (projXY B) (projXY C) pt <;>
      cases rayEdgeCross (projXY A) (projXY C) pt <;> rfl

  have hRayOut : ∀ pt : ℝ × ℝ, pt ∉ T2D → rayColor polys₂ pt = rayColor polys₁ pt := by
    intro pt hnot
    have hx := hRayXor pt
    rw [(hParity pt).1 hnot, bne_self_eq_false] at hx
    revert hx
    cases rayColor polys₂ pt <;> cases rayColor polys₁ pt <;> decide

  have hRayIn : ∀ pt : ℝ × ℝ, pt ∈ TInt → rayColor polys₂ pt = !rayColor polys₁ pt := by
    intro pt hint
    have hx := hRayXor pt
    have hpar := (hParity pt).2 hint
    rw [hpar] at hx
    revert hx
    cases rayColor polys₂ pt <;> cases rayColor polys₁ pt <;>
      cases rayEdgeCross (projXY A) (projXY C) pt <;> decide

  have hOpenOut : IsOpen T2Dᶜ := by
    have hfin : ({projXY A, projXY B, projXY C} : Set (ℝ × ℝ)).Finite :=
      ((Set.finite_singleton _).insert _).insert _
    exact (hfin.isCompact_convexHull ℝ).isClosed.isOpen_compl

  have hGermOut : ∀ x₀ : ℝ × ℝ, x₀ ∉ T2D → ∀ v : ℝ × ℝ,
      rayGermColor polys₂ x₀ v = rayGermColor polys₁ x₀ v := by
    intro x₀ hx₀ v
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hOpenOut x₀ hx₀
    let M : ℝ := max |v.1| |v.2| + 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    let δ₀ : ℝ := r / M
    have hδ₀_pos : 0 < δ₀ := div_pos hr_pos hM_pos
    have hray_eq : ∀ ε ∈ Set.Ioo (0 : ℝ) δ₀,
        rayColor polys₂ (x₀.1 + ε * v.1, x₀.2 + ε * v.2) =
          rayColor polys₁ (x₀.1 + ε * v.1, x₀.2 + ε * v.2) := by
      intro ε ⟨hε0, hε_lt⟩
      apply hRayOut
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq]
      have hεM : ε * M < r := (lt_div_iff₀ hM_pos).mp hε_lt
      have hv1 : |v.1| < M := by dsimp [M]; linarith [le_max_left |v.1| |v.2|]
      have hv2 : |v.2| < M := by dsimp [M]; linarith [le_max_right |v.1| |v.2|]
      apply max_lt
      · rw [Real.dist_eq]
        calc |x₀.1 + ε * v.1 - x₀.1| = |ε * v.1| := by ring_nf
          _ = ε * |v.1| := by rw [abs_mul, abs_of_pos hε0]
          _ < ε * M := mul_lt_mul_of_pos_left hv1 hε0
          _ < r := hεM
      · rw [Real.dist_eq]
        calc |x₀.2 + ε * v.2 - x₀.2| = |ε * v.2| := by ring_nf
          _ = ε * |v.2| := by rw [abs_mul, abs_of_pos hε0]
          _ < ε * M := mul_lt_mul_of_pos_left hv2 hε0
          _ < r := hεM
    unfold rayGermColor
    apply Bool.eq_iff_iff.mpr
    rw [@decide_eq_true_eq _ (Classical.propDecidable _),
        @decide_eq_true_eq _ (Classical.propDecidable _)]
    constructor
    · rintro ⟨δ, hδ_pos, hδ⟩
      refine ⟨min δ δ₀, lt_min hδ_pos hδ₀_pos, fun ε hε => ?_⟩
      rw [← hray_eq ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩]
      exact hδ ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    · rintro ⟨δ, hδ_pos, hδ⟩
      refine ⟨min δ δ₀, lt_min hδ_pos hδ₀_pos, fun ε hε => ?_⟩
      rw [hray_eq ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩]
      exact hδ ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩

  have hFree0 : ∀ c < polys₁.length,
      FreeEdge0RightGerm polys₂ c = FreeEdge0RightGerm polys₁ c := by
    intro c hc
    have hc₂ : c < polys₂.length := hlen ▸ hc
    have hlen_c1 : 3 ≤ (polys₁.getD c []).length := by
      rw [List.getD_eq_getElem _ _ hc]
      exact (hReg₁.1.2.1 _ (List.getElem_mem hc)).1
    have hlen_c2 : 3 ≤ (polys₂.getD c []).length := by
      rw [List.getD_eq_getElem _ _ hc₂]
      exact (hReg₂.1.2.1 _ (List.getElem_mem hc₂)).1
    have hs0 := hShiftSync c hc 0 (by omega) (fun h => by have := Prod.mk.inj h; omega)
    have hsh0 : shiftTriEdge i.val m c 0 = 0 := by unfold shiftTriEdge; simp
    dsimp only at hs0
    rw [hsh0, Nat.mod_eq_of_lt (by omega : 1 < (polys₂.getD c []).length),
        Nat.mod_eq_of_lt (by omega : 1 < (polys₁.getD c []).length)] at hs0
    unfold FreeEdge0RightGerm
    dsimp only
    rw [hs0.2.1, hs0.2.2.1]
    apply hGermOut
    have hmid := hMidAvoid ⟨c, hc⟩
    simpa only [List.getD_eq_getElem _ _ hc] using hmid

  have opt_pt_in_segs : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
      edgePairCrossingOpt polys cU kU cO kO = some cr →
      cr.pt ∈ polyEdgeSeg2D polys cU kU ∧ cr.pt ∈ polyEdgeSeg2D polys cO kO := by
    intro polys cU kU cO kO cr hopt
    unfold edgePairCrossingOpt at hopt
    dsimp only at hopt
    split_ifs at hopt with hdet0 hcond
    have hdet_ne : ¬ ((projXY ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0)).1 -
        (projXY ((polys.getD cU []).getD kU 0)).1) *
      ((projXY ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0)).2 -
        (projXY ((polys.getD cO []).getD kO 0)).2) -
      ((projXY ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0)).2 -
        (projXY ((polys.getD cU []).getD kU 0)).2) *
      ((projXY ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0)).1 -
        (projXY ((polys.getD cO []).getD kO 0)).1) = 0 :=
      fun heq => hdet0 ((@decide_eq_true_eq _ (Classical.propDecidable _)).mpr heq)
    obtain ⟨hs0, hs1, ht0, ht1, _⟩ :=
      (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hcond
    injection hopt with hcr
    subst hcr
    let a1 := projXY ((polys.getD cU []).getD kU 0)
    let a2 := projXY ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0)
    let b1 := projXY ((polys.getD cO []).getD kO 0)
    let b2 := projXY ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0)
    let dx1 := a2.1 - a1.1
    let dy1 := a2.2 - a1.2
    let dx2 := b2.1 - b1.1
    let dy2 := b2.2 - b1.2
    let det := dx1 * dy2 - dy1 * dx2
    let rx := b1.1 - a1.1
    let ry := b1.2 - a1.2
    let s := (rx * dy2 - ry * dx2) / det
    let t := (rx * dy1 - ry * dx1) / det
    change (a1.1 + s * dx1, a1.2 + s * dy1) ∈ polyEdgeSeg2D polys cU kU ∧
           (a1.1 + s * dx1, a1.2 + s * dy1) ∈ polyEdgeSeg2D polys cO kO
    have hdet_ne' : det ≠ 0 := hdet_ne
    refine ⟨?_, ?_⟩
    · unfold polyEdgeSeg2D
      rw [segment_eq_image]
      refine ⟨s, ⟨le_of_lt hs0, le_of_lt hs1⟩, ?_⟩
      ext <;> dsimp [a1, a2, dx1, dy1] <;> ring
    · unfold polyEdgeSeg2D
      rw [segment_eq_image]
      refine ⟨t, ⟨le_of_lt ht0, le_of_lt ht1⟩, ?_⟩
      ext <;> dsimp [a1, a2, b1, b2, dx1, dy1, dx2, dy2, det, rx, ry, s, t] <;> field_simp <;> ring

  have opt_congr : ∀ (M M' : List (List R3)) (cU kU kU' cO kO kO' : ℕ) (cr : RawPolyCrossing),
      (M'.getD cU []).getD kU' 0 = (M.getD cU []).getD kU 0 →
      (M'.getD cU []).getD ((kU' + 1) % (M'.getD cU []).length) 0 =
        (M.getD cU []).getD ((kU + 1) % (M.getD cU []).length) 0 →
      (M'.getD cO []).getD kO' 0 = (M.getD cO []).getD kO 0 →
      (M'.getD cO []).getD ((kO' + 1) % (M'.getD cO []).length) 0 =
        (M.getD cO []).getD ((kO + 1) % (M.getD cO []).length) 0 →
      edgePairCrossingOpt M cU kU cO kO = some cr →
      edgePairCrossingOpt M' cU kU' cO kO' = some { cr with kU := kU', kO := kO' } := by
    intro M M' cU kU kU' cO kO kO' cr hp1 hp2 hq1 hq2 hopt
    unfold edgePairCrossingOpt at hopt ⊢
    dsimp only at hopt ⊢
    rw [hp1, hp2, hq1, hq2]
    split_ifs at hopt ⊢ with hdet0 hcond
    injection hopt with hcr
    subst hcr
    rfl

  have hAC_sub : segment ℝ (projXY A) (projXY C) ⊆ T2D :=
    segment_subset_convexHull (x := projXY A) (y := projXY C) (by simp) (by simp)
  have hAB_sub : segment ℝ (projXY A) (projXY B) ⊆ T2D :=
    segment_subset_convexHull (x := projXY A) (y := projXY B) (by simp) (by simp)
  have hBC_sub : segment ℝ (projXY B) (projXY C) ⊆ T2D :=
    segment_subset_convexHull (x := projXY B) (y := projXY C) (by simp) (by simp)

  have hExt₁ : ∀ cr₁ ∈ rawPolyCrossings polys₁, cr₁.pt ∉ T2D →
      (cr₁.cU, cr₁.kU) ≠ (i.val, m) ∧ (cr₁.cO, cr₁.kO) ≠ (i.val, m) ∧
      let cr₂ : RawPolyCrossing :=
        { cr₁ with kU := shiftTriEdge i.val m cr₁.cU cr₁.kU,
                   kO := shiftTriEdge i.val m cr₁.cO cr₁.kO }
      cr₂ ∈ rawPolyCrossings polys₂ ∧
      CrossingCornerBlock polys₂ cr₂ = CrossingCornerBlock polys₁ cr₁ := by
    intro cr₁ hcr₁ hpt₁
    obtain ⟨hcU, hkU, hcO, hkO, _, _, _, _, _, hopt₁⟩ := hCat₁.2.1 cr₁ hcr₁
    obtain ⟨hsegU, hsegO⟩ := opt_pt_in_segs polys₁ cr₁.cU cr₁.kU cr₁.cO cr₁.kO cr₁ hopt₁
    have hneU : (cr₁.cU, cr₁.kU) ≠ (i.val, m) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      rw [h1, h2, hActSeg₁] at hsegU
      exact hpt₁ (hAC_sub hsegU)
    have hneO : (cr₁.cO, cr₁.kO) ≠ (i.val, m) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      rw [h1, h2, hActSeg₁] at hsegO
      exact hpt₁ (hAC_sub hsegO)
    have hsU := hShiftSync cr₁.cU hcU cr₁.kU hkU hneU
    have hsO := hShiftSync cr₁.cO hcO cr₁.kO hkO hneO
    have hopt₂ := opt_congr polys₁ polys₂ cr₁.cU cr₁.kU
      (shiftTriEdge i.val m cr₁.cU cr₁.kU) cr₁.cO cr₁.kO
      (shiftTriEdge i.val m cr₁.cO cr₁.kO) cr₁
      hsU.2.1 hsU.2.2.1 hsO.2.1 hsO.2.2.1 hopt₁
    have hmem₂ := hCat₂.2.2.1 cr₁.cU (hlen ▸ hcU) _ hsU.1 cr₁.cO (hlen ▸ hcO) _ hsO.1 _ hopt₂
    refine ⟨hneU, hneO, hmem₂, ?_⟩
    unfold CrossingCornerBlock
    dsimp only
    apply List.map_congr_left
    intro j _
    exact hGermOut cr₁.pt hpt₁ _

  have hExt₂ : ∀ cr₂ ∈ rawPolyCrossings polys₂, cr₂.pt ∉ T2D →
      ∃ cr₁ ∈ rawPolyCrossings polys₁, cr₁.pt ∉ T2D ∧
        cr₂ = { cr₁ with kU := shiftTriEdge i.val m cr₁.cU cr₁.kU,
                         kO := shiftTriEdge i.val m cr₁.cO cr₁.kO } := by
    intro cr₂ hcr₂ hpt₂
    obtain ⟨hcU₂, hkU₂, hcO₂, hkO₂, _, _, _, _, _, hopt₂⟩ := hCat₂.2.1 cr₂ hcr₂
    obtain ⟨hsegU₂, hsegO₂⟩ := opt_pt_in_segs polys₂ cr₂.cU cr₂.kU cr₂.cO cr₂.kO cr₂ hopt₂
    have hkU_pre : ∃ kU₁ < (polys₁.getD cr₂.cU []).length,
        (cr₂.cU, kU₁) ≠ (i.val, m) ∧ cr₂.kU = shiftTriEdge i.val m cr₂.cU kU₁ := by
      rcases hShiftSurj cr₂.cU hcU₂ cr₂.kU hkU₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hpre
      · exfalso; rw [h1, h2, hActSeg₂_a] at hsegU₂; exact hpt₂ (hAB_sub hsegU₂)
      · exfalso; rw [h1, h2, hActSeg₂_b] at hsegU₂; exact hpt₂ (hBC_sub hsegU₂)
      · exact hpre
    have hkO_pre : ∃ kO₁ < (polys₁.getD cr₂.cO []).length,
        (cr₂.cO, kO₁) ≠ (i.val, m) ∧ cr₂.kO = shiftTriEdge i.val m cr₂.cO kO₁ := by
      rcases hShiftSurj cr₂.cO hcO₂ cr₂.kO hkO₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hpre
      · exfalso; rw [h1, h2, hActSeg₂_a] at hsegO₂; exact hpt₂ (hAB_sub hsegO₂)
      · exfalso; rw [h1, h2, hActSeg₂_b] at hsegO₂; exact hpt₂ (hBC_sub hsegO₂)
      · exact hpre
    obtain ⟨kU₁, hkU₁, hneU₁, hkU_eq⟩ := hkU_pre
    obtain ⟨kO₁, hkO₁, hneO₁, hkO_eq⟩ := hkO_pre
    have hcU₁ : cr₂.cU < polys₁.length := hlen.symm ▸ hcU₂
    have hcO₁ : cr₂.cO < polys₁.length := hlen.symm ▸ hcO₂
    have hsU := hShiftSync cr₂.cU hcU₁ kU₁ hkU₁ hneU₁
    have hsO := hShiftSync cr₂.cO hcO₁ kO₁ hkO₁ hneO₁
    dsimp only at hsU hsO
    rw [← hkU_eq] at hsU
    rw [← hkO_eq] at hsO
    have hopt₁ := opt_congr polys₂ polys₁ cr₂.cU cr₂.kU kU₁ cr₂.cO cr₂.kO kO₁ cr₂
      hsU.2.1.symm hsU.2.2.1.symm hsO.2.1.symm hsO.2.2.1.symm hopt₂
    let cr₁ : RawPolyCrossing := { cr₂ with kU := kU₁, kO := kO₁ }
    have hmem₁ := hCat₁.2.2.1 cr₂.cU hcU₁ kU₁ hkU₁ cr₂.cO hcO₁ kO₁ hkO₁ cr₁ hopt₁
    refine ⟨cr₁, hmem₁, hpt₂, ?_⟩
    cases cr₂
    dsimp only [cr₁] at hkU_eq hkO_eq ⊢
    rw [← hkU_eq, ← hkO_eq]

  exact ⟨hlen, hSurf₂, hCat₁, hCat₂, hRayOut, hRayIn, hGermOut, hFree0,
    hShiftSync, hShiftSurj, hNonIncDisj, hExt₁, hExt₂⟩


theorem perm_equiv_of_cyclic_event_sync (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (hSync : CyclicEventExtractionSync polys₁ polys₂) :
    DiagramPermEquiv
      (extractCheckerboardLink polys₁ scs q)
      (extractCheckerboardLink polys₂ scs q) :=
by
  rcases hSync with ⟨h_plen, hBnd₁, hBnd₂, h_cr, σ_cr, hCrSync, hCompSync⟩

  
  have h_getD : ∀ {α : Type} (xs : List α) (idx : ℕ) (d : α) (h : idx < xs.length),
      xs.getD idx d = xs[idx]'h := by
    intro α xs idx d h
    exact List.getD_eq_getElem xs d h

  have h_find_unique : ∀ {α : Type} (xs : List α) (pred : α → Bool) (x₀ : α),
      x₀ ∈ xs → pred x₀ = true → (∀ x ∈ xs, pred x = true → x = x₀) →
      xs.find? pred = some x₀ := by
    intro α xs pred x₀ hx₀ hp₀ huniq
    have his : (xs.find? pred).isSome = true :=
      List.find?_isSome.mpr ⟨x₀, hx₀, hp₀⟩
    cases h : xs.find? pred with
    | none => simp [h] at his
    | some y =>
        exact congrArg some (huniq y (List.mem_of_find?_eq_some h) (List.find?_some h))

  have h_flatMap_comm : ∀ {α β γ : Type} (l₁ : List α) (l₂ : List β) (H : α → β → List γ),
      (l₁.flatMap (fun a => l₂.flatMap (fun b => H a b))).Perm
        (l₂.flatMap (fun b => l₁.flatMap (fun a => H a b))) := by
    intro α β γ l₁ l₂ H
    induction l₁ with
    | nil => simp
    | cons a tl ih =>
        simp only [List.flatMap_cons]
        exact (ih.append_left (l₂.flatMap (fun b => H a b))).trans
          (List.flatMap_append_perm l₂ (fun b => H a b)
            (fun b => tl.flatMap (fun a' => H a' b)))

  have h_ind_range : ∀ {γ : Type} (M c₀ : ℕ), c₀ < M → ∀ x : γ,
      (List.range M).flatMap (fun c => if c₀ == c then [x] else []) = [x] := by
    intro γ M
    induction M with
    | zero => intro c₀ hc₀; omega
    | succ M ih =>
        intro c₀ hc₀ x
        rw [List.range_succ, List.flatMap_append]
        by_cases heq : c₀ = M
        · subst heq
          have h_nil : (List.range c₀).flatMap (fun c => if c₀ == c then [x] else []) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro c hc
            rw [List.mem_range] at hc
            have hne : c₀ ≠ c := by omega
            simp [hne]
          rw [h_nil]
          simp
        · have hlt : c₀ < M := by omega
          rw [ih c₀ hlt x]
          simp [heq]

  have h_rot_perm : ∀ {α : Type} (xs : List α) (rot : ℕ),
      (xs.drop rot ++ xs.take rot).Perm xs := by
    intro α xs rot
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])

  have h_rot_len : ∀ {α : Type} (xs : List α) (rot : ℕ),
      rot ≤ xs.length → (xs.drop rot ++ xs.take rot).length = xs.length := by
    intro α xs rot hrot
    simp only [List.length_append, List.length_drop, List.length_take]
    omega

  have h_rot_getElem : ∀ {α : Type} (xs : List α) (rot : ℕ) (hrot : rot ≤ xs.length)
      (idx : ℕ) (hidx : idx < xs.length),
      (xs.drop rot ++ xs.take rot)[idx]'(by rw [h_rot_len xs rot hrot]; exact hidx) =
        xs[(idx + rot) % xs.length]'(Nat.mod_lt _ (by omega)) := by
    intro α xs rot hrot idx hidx
    let M := xs.length
    by_cases hlt : idx < (xs.drop rot).length
    · rw [List.getElem_append_left hlt, List.getElem_drop]
      have hlt' : idx + rot < M := by simp [M] at hlt ⊢; omega
      have hmod : (idx + rot) % M = rot + idx := by rw [Nat.mod_eq_of_lt hlt', Nat.add_comm]
      congr 1
      exact hmod.symm
    · have hge : (xs.drop rot).length ≤ idx := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge, List.getElem_take]
      have hd_len : (xs.drop rot).length = M - rot := List.length_drop
      have hsub_lt : idx - (M - rot) < M := by omega
      have hsum : idx + rot = (idx - (M - rot)) + M := by omega
      have hmod : (idx + rot) % M = idx - (M - rot) := by
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      congr 1
      rw [hd_len, hmod]

  
  let evToPort : ℝ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun ev => (ev.2.1, ev.2.2.1, ev.2.2.2)
  let buildPairs : List (ℕ × ℕ × ℕ) → ℕ → List (ℕ × ℕ × ℕ) := fun ps s =>
    if ps.isEmpty then []
    else
      (List.range ps.length).map (fun idx =>
        let pOut := ps.getD idx (0, 0, 0)
        let pIn := ps.getD ((idx + 1) % ps.length) (0, 0, 0)
        (4 * pOut.1 + pOut.2.2, 4 * pIn.1 + pIn.2.1, s))

  have h_build_evs : ∀ (evs : List (ℝ × ℕ × ℕ × ℕ)) (s : ℕ),
      (if evs.isEmpty then []
       else
         (List.range evs.length).map (fun idx =>
           let evOut := evs.getD idx (0, 0, 0, 0)
           let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
           (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, s))) =
      buildPairs (evs.map evToPort) s := by
    intro evs s
    cases evs with
    | nil => rfl
    | cons hd tl =>
        apply List.ext_getElem (by simp [buildPairs])
        intro idx h1 h2
        have hidx : idx < (hd :: tl).length := by simpa using h1
        have hnxt : (idx + 1) % (hd :: tl).length < (hd :: tl).length :=
          Nat.mod_lt _ (by simp)
        have hm_ne : ((hd :: tl).map evToPort).isEmpty = false := by simp
        simp only [List.isEmpty_cons, hm_ne, Bool.false_eq_true, ↓reduceIte,
          List.getElem_map, List.getElem_range, buildPairs, List.length_map]
        rw [h_getD (hd :: tl) idx (0, 0, 0, 0) hidx,
            h_getD (hd :: tl) ((idx + 1) % (hd :: tl).length) (0, 0, 0, 0) hnxt,
            h_getD ((hd :: tl).map evToPort) idx (0, 0, 0) (by simpa using hidx),
            h_getD ((hd :: tl).map evToPort) ((idx + 1) % (hd :: tl).length) (0, 0, 0)
              (by simpa using hnxt)]
        simp only [List.getElem_map, evToPort]

  have h_build_out : ∀ (ps : List (ℕ × ℕ × ℕ)) (s : ℕ),
      (buildPairs ps s).map Prod.fst = ps.map (fun p => 4 * p.1 + p.2.2) := by
    intro ps s
    cases ps with
    | nil => rfl
    | cons hd tl =>
        apply List.ext_getElem (by simp [buildPairs])
        intro idx h1 h2
        have hidx : idx < (hd :: tl).length := by simpa using h2
        simp only [buildPairs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
        rw [h_getD (hd :: tl) idx (0, 0, 0) hidx]

  have h_build_in : ∀ (ps : List (ℕ × ℕ × ℕ)) (s : ℕ),
      ((buildPairs ps s).map (fun e => e.2.1)).Perm (ps.map (fun p => 4 * p.1 + p.2.1)) := by
    intro ps s
    have h_eq : (buildPairs ps s).map (fun e => e.2.1) =
        (ps.drop 1 ++ ps.take 1).map (fun p => 4 * p.1 + p.2.1) := by
      cases ps with
      | nil => rfl
      | cons hd tl =>
          have h1le : 1 ≤ (hd :: tl).length := by simp
          apply List.ext_getElem (by simp [buildPairs])
          intro idx h1 h2
          have hidx : idx < (hd :: tl).length := by simpa [buildPairs] using h1
          have hnxt : (idx + 1) % (hd :: tl).length < (hd :: tl).length :=
            Nat.mod_lt _ (by simp)
          simp only [buildPairs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.getElem_map, List.getElem_range]
          rw [h_getD (hd :: tl) ((idx + 1) % (hd :: tl).length) (0, 0, 0) hnxt,
              h_rot_getElem (hd :: tl) 1 h1le idx hidx]
    rw [h_eq]
    exact (h_rot_perm ps 1).map _

  have h_build_rot : ∀ (ps : List (ℕ × ℕ × ℕ)) (s rot : ℕ),
      rot ≤ ps.length →
      buildPairs (ps.drop rot ++ ps.take rot) s =
        (buildPairs ps s).drop rot ++ (buildPairs ps s).take rot := by
    intro ps s rot hrot
    cases ps with
    | nil =>
        have hrot0 : rot = 0 := by simpa using hrot
        subst hrot0
        rfl
    | cons hd tl =>
        let xs := hd :: tl
        let M := xs.length
        have hM_pos : 1 ≤ M := by simp [M, xs]
        let ys := xs.drop rot ++ xs.take rot
        have hys_len : ys.length = M := h_rot_len xs rot hrot
        have hys_ne_nil : ys ≠ [] := by
          intro h_y
          have := congrArg List.length h_y
          simp [hys_len, M, xs] at this
        have hys_ne : ys.isEmpty = false := by
          cases hy : ys with
          | nil => exact (hys_ne_nil hy).elim
          | cons _ _ => rfl
        let zs := buildPairs xs s
        have hzs_len : zs.length = M := by simp [zs, buildPairs, xs, M]
        have hrot_zs : rot ≤ zs.length := by rw [hzs_len]; exact hrot
        change buildPairs ys s = zs.drop rot ++ zs.take rot
        apply List.ext_getElem
        · simp [buildPairs, hys_ne_nil, hys_len, h_rot_len zs rot hrot_zs, hzs_len]
        · intro idx h1 h2
          have hidx : idx < M := by simpa [buildPairs, hys_ne_nil, hys_len] using h1
          have hnxt : (idx + 1) % M < M := Nat.mod_lt _ (by omega)
          have hidx_rot : (idx + rot) % M < M := Nat.mod_lt _ (by omega)
          have h_lhs : (buildPairs ys s)[idx]'h1 =
              (4 * (ys[idx]'(by omega)).1 + (ys[idx]'(by omega)).2.2,
               4 * (ys[(idx + 1) % M]'(by omega)).1 + (ys[(idx + 1) % M]'(by omega)).2.1,
               s) := by
            dsimp only [buildPairs]
            simp only [hys_ne, Bool.false_eq_true, ↓reduceIte, List.getElem_map,
              List.getElem_range, hys_len]
            rw [h_getD ys idx (0, 0, 0) (by omega),
                h_getD ys ((idx + 1) % M) (0, 0, 0) (by omega)]
          have h_rhs1 : (zs.drop rot ++ zs.take rot)[idx]'h2 =
              zs[(idx + rot) % M]'(by rw [hzs_len]; exact hidx_rot) := by
            simpa [hzs_len] using h_rot_getElem zs rot hrot_zs idx (by rw [hzs_len]; exact hidx)
          have h_rhs2 : zs[(idx + rot) % M]'(by rw [hzs_len]; exact hidx_rot) =
              (4 * (xs[(idx + rot) % M]'hidx_rot).1 + (xs[(idx + rot) % M]'hidx_rot).2.2,
               4 * (xs[((idx + rot) % M + 1) % M]'(Nat.mod_lt _ (by omega))).1 +
                 (xs[((idx + rot) % M + 1) % M]'(Nat.mod_lt _ (by omega))).2.1,
               s) := by
            dsimp only [zs, buildPairs, xs]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.getElem_map, List.getElem_range]
            have h_in2 : ((idx + rot) % M + 1) % xs.length < xs.length :=
              Nat.mod_lt _ (by omega)
            rw [h_getD xs ((idx + rot) % M) (0, 0, 0) hidx_rot,
                h_getD xs (((idx + rot) % M + 1) % xs.length) (0, 0, 0) h_in2]
          rw [h_lhs, h_rhs1, h_rhs2]
          have hy1 : ys[idx]'(by omega) = xs[(idx + rot) % M]'hidx_rot :=
            h_rot_getElem xs rot hrot idx hidx
          have hy2 : ys[(idx + 1) % M]'(by omega) =
              xs[((idx + 1) % M + rot) % M]'(Nat.mod_lt _ (by omega)) :=
            h_rot_getElem xs rot hrot ((idx + 1) % M) hnxt
          have hmod_eq : ((idx + 1) % M + rot) % M = ((idx + rot) % M + 1) % M := by
            rw [Nat.mod_add_mod, Nat.mod_add_mod]
            congr 1
            omega
          have hy2' : xs[((idx + 1) % M + rot) % M]'(Nat.mod_lt _ (by omega)) =
              xs[((idx + rot) % M + 1) % M]'(Nat.mod_lt _ (by omega)) := by
            congr 1
          rw [hy1, hy2, hy2']

  
  let genOut : ℕ → (ℕ → Bool) → List ℕ := fun k b =>
    (List.range k).flatMap (fun r => [4 * r + 2, 4 * r + (if b r then 1 else 3)])
  let genIn : ℕ → (ℕ → Bool) → List ℕ := fun k b =>
    (List.range k).flatMap (fun r => [4 * r + 0, 4 * r + (if b r then 3 else 1)])

  have h_genOut_props : ∀ (k : ℕ) (b : ℕ → Bool),
      (genOut k b).length = 2 * k ∧
      (∀ x ∈ genOut k b, x < 4 * k) ∧
      (genOut k b).Nodup := by
    intro k b
    induction k with
    | zero => simp [genOut]
    | succ k ih =>
        rcases ih with ⟨hlen, hlt, hnd⟩
        have h_eq : genOut (k + 1) b =
            genOut k b ++ [4 * k + 2, 4 * k + (if b k then 1 else 3)] := by
          simp [genOut, List.range_succ]
        rw [h_eq]
        refine ⟨by simp [hlen]; omega, ?_, ?_⟩
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx1 | hx2
          · have := hlt x hx1; omega
          · cases hbk : b k <;> simp [hbk] at hx2 <;> omega
        · rw [List.nodup_append]
          refine ⟨hnd, ?_, ?_⟩
          · cases hbk : b k <;> simp
          · intro x hx y hy
            have := hlt x hx
            cases hbk : b k <;> simp [hbk] at hy <;> omega

  have h_genIn_props : ∀ (k : ℕ) (b : ℕ → Bool),
      (genIn k b).length = 2 * k ∧
      (∀ x ∈ genIn k b, x < 4 * k) ∧
      (genIn k b).Nodup := by
    intro k b
    induction k with
    | zero => simp [genIn]
    | succ k ih =>
        rcases ih with ⟨hlen, hlt, hnd⟩
        have h_eq : genIn (k + 1) b =
            genIn k b ++ [4 * k + 0, 4 * k + (if b k then 3 else 1)] := by
          simp [genIn, List.range_succ]
        rw [h_eq]
        refine ⟨by simp [hlen]; omega, ?_, ?_⟩
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx1 | hx2
          · have := hlt x hx1; omega
          · cases hbk : b k <;> simp [hbk] at hx2 <;> omega
        · rw [List.nodup_append]
          refine ⟨hnd, ?_, ?_⟩
          · cases hbk : b k <;> simp
          · intro x hx y hy
            have := hlt x hx
            cases hbk : b k <;> simp [hbk] at hy <;> omega

  have h_gen_disj : ∀ (k : ℕ) (b : ℕ → Bool) (x : ℕ),
      x ∈ genOut k b → x ∈ genIn k b → False := by
    intro k b x hx1 hx2
    simp only [genOut, genIn, List.mem_flatMap, List.mem_range] at hx1 hx2
    rcases hx1 with ⟨r₁, _, hr₁⟩
    rcases hx2 with ⟨r₂, _, hr₂⟩
    have hr_eq : r₁ = r₂ := by
      cases hb1 : b r₁ <;> cases hb2 : b r₂ <;> simp [hb1, hb2] at hr₁ hr₂ <;> omega
    subst hr_eq
    cases hb1 : b r₁ <;> simp [hb1] at hr₁ hr₂ <;> omega

  have h_gen_cov : ∀ (k : ℕ) (b : ℕ → Bool) (p : ℕ),
      p < 4 * k → p ∈ genOut k b ∨ p ∈ genIn k b := by
    intro k b p hp
    let r := p / 4
    have hr_lt : r < k := by omega
    have hr_mem : r ∈ List.range k := List.mem_range.mpr hr_lt
    have hp_mod : p = 4 * r + 0 ∨ p = 4 * r + 1 ∨ p = 4 * r + 2 ∨ p = 4 * r + 3 := by omega
    cases hpos : b r
    · rcases hp_mod with h0 | h1 | h2 | h3
      · right; simp only [genIn, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h0]⟩
      · right; simp only [genIn, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h1]⟩
      · left; simp only [genOut, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h2]⟩
      · left; simp only [genOut, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h3]⟩
    · rcases hp_mod with h0 | h1 | h2 | h3
      · right; simp only [genIn, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h0]⟩
      · left; simp only [genOut, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h1]⟩
      · left; simp only [genOut, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h2]⟩
      · right; simp only [genIn, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h3]⟩

  let dirArcsOf : List (List R3) → List (ℕ × ℕ × ℕ) := fun polys =>
    let crs := rawPolyCrossings polys
    (List.range polys.length).flatMap (fun c =>
      let evs := compCrossingEvents crs c
      if evs.isEmpty then []
      else
        (List.range evs.length).map (fun idx =>
          let evOut := evs.getD idx (0, 0, 0, 0)
          let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
          (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0)))

  let portArcOf : List (List R3) → ℕ → ℕ := fun polys p =>
    let allDirArcs := dirArcsOf polys
    match (List.range allDirArcs.length).find? (fun k =>
      let e := allDirArcs.getD k (0, 0, 0)
      (e.1 == p) || (e.2.1 == p)) with
    | some k => k + 1
    | none => 0

  have h_single : ∀ (polys : List (List R3)),
      (∀ cr ∈ rawPolyCrossings polys, cr.cU < polys.length ∧ cr.cO < polys.length) →
      let crs := rawPolyCrossings polys
      let n := crs.length
      let L := extractCheckerboardLink polys scs q
      let arcs := dirArcsOf polys
      L.crossings.length = n ∧
      L.numSecondComps = q ∧
      L.portSurfComp.length = 4 * n ∧
      (∀ (r : Fin n) (hr : r.val < L.crossings.length),
        L.crossings[r.val]'hr =
          (portArcOf polys (4 * r.val),
           portArcOf polys (4 * r.val + 1),
           portArcOf polys (4 * r.val + 2),
           portArcOf polys (4 * r.val + 3),
           (crs[r.val]'r.isLt).isPos)) ∧
      arcs.length = 2 * n ∧
      (arcs.map Prod.fst).Nodup ∧
      (∀ p < 4 * n, ∃ k : Fin arcs.length,
        (arcs[k.val]'k.isLt).1 = p ∨ (arcs[k.val]'k.isLt).2.1 = p) ∧
      (∀ (p : ℕ) (k : Fin arcs.length), p < 4 * n →
        ((arcs[k.val]'k.isLt).1 = p ∨ (arcs[k.val]'k.isLt).2.1 = p) →
        portArcOf polys p = k.val + 1 ∧
        L.portSurfComp.getD p 0 = (arcs[k.val]'k.isLt).2.2) := by
    intro polys hBnd crs n L arcs
    let isPosAt : ℕ → Bool := fun r =>
      match crs[r]? with | some cr => cr.isPos | none => true
    let rawPortItem : ℕ → ℕ → List (ℕ × ℕ × ℕ) := fun c r =>
      match crs[r]? with
      | none => []
      | some cr =>
          (if cr.cU == c then [(r, 0, 2)] else []) ++
          (if cr.cO == c then
            [(r, if cr.isPos then 3 else 1, if cr.isPos then 1 else 3)]
           else [])
    have h_evs_perm : ∀ c : ℕ,
        ((compCrossingEvents crs c).map evToPort).Perm
          ((List.range n).flatMap (rawPortItem c)) := by
      intro c
      have h_ms := (List.mergeSort_perm
        ((List.range n).flatMap (fun r =>
          match crs[r]? with
          | none => []
          | some cr =>
              (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
              (if cr.cO == c then
                [((cr.kO : ℝ) + cr.sO, r,
                  if cr.isPos then 3 else 1,
                  if cr.isPos then 1 else 3)]
               else [])))
        polyEventLe).map evToPort
      have h_map_eq :
          (((List.range n).flatMap (fun r =>
            match crs[r]? with
            | none => []
            | some cr =>
                (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
                (if cr.cO == c then
                  [((cr.kO : ℝ) + cr.sO, r,
                    if cr.isPos then 3 else 1,
                    if cr.isPos then 1 else 3)]
                 else []))).map evToPort) =
          (List.range n).flatMap (rawPortItem c) := by
        rw [List.map_flatMap]
        apply List.flatMap_congr
        intro r _
        dsimp only [rawPortItem]
        cases crs[r]? with
        | none => rfl
        | some cr => dsimp only; split_ifs <;> rfl
      rw [h_map_eq] at h_ms
      exact h_ms

    let targetPortEvs : List (ℕ × ℕ × ℕ) :=
      (List.range n).flatMap (fun r =>
        [(r, 0, 2), (r, if isPosAt r then 3 else 1, if isPosAt r then 1 else 3)])

    have h_all_ports_perm :
        ((List.range polys.length).flatMap (fun c =>
          (compCrossingEvents crs c).map evToPort)).Perm targetPortEvs := by
      have hp1 :
          ((List.range polys.length).flatMap (fun c =>
            (compCrossingEvents crs c).map evToPort)).Perm
          ((List.range polys.length).flatMap (fun c =>
            (List.range n).flatMap (rawPortItem c))) :=
        List.Perm.flatMap_left (List.range polys.length) (fun c _ => h_evs_perm c)
      have hp2 := h_flatMap_comm (List.range polys.length) (List.range n) rawPortItem
      have hp3 :
          ((List.range n).flatMap (fun r =>
            (List.range polys.length).flatMap (fun c => rawPortItem c r))).Perm
          targetPortEvs := by
        apply List.Perm.flatMap_left (List.range n)
        intro r hr_mem
        have hr : r < crs.length := List.mem_range.mp hr_mem
        let cr := crs[r]'hr
        have hcr_mem : cr ∈ crs := List.getElem_mem hr
        obtain ⟨hcU, hcO⟩ := hBnd cr hcr_mem
        have hget : crs[r]? = some cr := List.getElem?_eq_getElem hr
        have h_item : (fun c => rawPortItem c r) =
            (fun c =>
              (if cr.cU == c then [(r, 0, 2)] else []) ++
              (if cr.cO == c then
                [(r, if cr.isPos then 3 else 1, if cr.isPos then 1 else 3)]
               else [])) := by
          funext c
          simp [rawPortItem, hget]
        have h_pos : isPosAt r = cr.isPos := by simp [isPosAt, hget]
        rw [h_item, h_pos]
        have h_split := (List.flatMap_append_perm (List.range polys.length)
          (fun c => if cr.cU == c then [(r, 0, 2)] else [])
          (fun c => if cr.cO == c then
            [(r, if cr.isPos then 3 else 1, if cr.isPos then 1 else 3)] else [])).symm
        rw [h_ind_range polys.length cr.cU hcU (r, 0, 2),
            h_ind_range polys.length cr.cO hcO
              (r, if cr.isPos then 3 else 1, if cr.isPos then 1 else 3)] at h_split
        exact h_split
      exact hp1.trans (hp2.trans hp3)

    have h_arcs_eq : arcs =
        (List.range polys.length).flatMap (fun c =>
          buildPairs ((compCrossingEvents crs c).map evToPort) (scs.getD c 0)) := by
      dsimp only [arcs, dirArcsOf]
      apply List.flatMap_congr
      intro c _
      exact h_build_evs (compCrossingEvents crs c) (scs.getD c 0)

    have h_out_perm : (arcs.map Prod.fst).Perm (genOut n isPosAt) := by
      have h1 : arcs.map Prod.fst =
          ((List.range polys.length).flatMap (fun c =>
            (compCrossingEvents crs c).map evToPort)).map (fun p => 4 * p.1 + p.2.2) := by
        rw [h_arcs_eq, List.map_flatMap, List.map_flatMap]
        apply List.flatMap_congr
        intro c _
        exact h_build_out _ _
      have h2 : targetPortEvs.map (fun p => 4 * p.1 + p.2.2) = genOut n isPosAt := by
        dsimp only [targetPortEvs, genOut]
        rw [List.map_flatMap]
        apply List.flatMap_congr
        intro r _
        rfl
      rw [h1, ← h2]
      exact h_all_ports_perm.map _

    have h_in_perm : (arcs.map (fun e => e.2.1)).Perm (genIn n isPosAt) := by
      have h1 : (arcs.map (fun e => e.2.1)).Perm
          (((List.range polys.length).flatMap (fun c =>
            (compCrossingEvents crs c).map evToPort)).map (fun p => 4 * p.1 + p.2.1)) := by
        rw [h_arcs_eq, List.map_flatMap, List.map_flatMap]
        exact List.Perm.flatMap_left (List.range polys.length) (fun c _ => h_build_in _ _)
      have h2 : targetPortEvs.map (fun p => 4 * p.1 + p.2.1) = genIn n isPosAt := by
        dsimp only [targetPortEvs, genIn]
        rw [List.map_flatMap]
        apply List.flatMap_congr
        intro r _
        rfl
      rw [← h2]
      exact h1.trans (h_all_ports_perm.map _)

    obtain ⟨hout_len, _, hout_nd⟩ := h_genOut_props n isPosAt
    obtain ⟨_, _, hin_nd⟩ := h_genIn_props n isPosAt
    have harcs_len : arcs.length = 2 * n := by
      have h := h_out_perm.length_eq
      simpa [hout_len] using h
    have harcs_out_nd : (arcs.map Prod.fst).Nodup := h_out_perm.nodup_iff.mpr hout_nd
    have harcs_in_nd : (arcs.map (fun e => e.2.1)).Nodup := h_in_perm.nodup_iff.mpr hin_nd

    have h_disj_ports : ∀ x ∈ arcs.map Prod.fst, ∀ y ∈ arcs.map (fun e => e.2.1), x ≠ y := by
      intro x hx y hy hxy
      subst hxy
      exact h_gen_disj n isPosAt x (h_out_perm.mem_iff.mp hx) (h_in_perm.mem_iff.mp hy)

    have h_ex_port : ∀ p < 4 * n, ∃ k : Fin arcs.length,
        (arcs[k.val]'k.isLt).1 = p ∨ (arcs[k.val]'k.isLt).2.1 = p := by
      intro p hp
      rcases h_gen_cov n isPosAt p hp with h_o | h_i
      · have hm : p ∈ arcs.map Prod.fst := h_out_perm.mem_iff.mpr h_o
        rw [List.mem_iff_getElem] at hm
        rcases hm with ⟨idx, hidx, heq⟩
        have hidx' : idx < arcs.length := by simpa using hidx
        exact ⟨⟨idx, hidx'⟩, Or.inl (by simpa using heq)⟩
      · have hm : p ∈ arcs.map (fun e => e.2.1) := h_in_perm.mem_iff.mpr h_i
        rw [List.mem_iff_getElem] at hm
        rcases hm with ⟨idx, hidx, heq⟩
        have hidx' : idx < arcs.length := by simpa using hidx
        exact ⟨⟨idx, hidx'⟩, Or.inr (by simpa using heq)⟩

    have h_uniq_port : ∀ (p : ℕ) (k₁ k₂ : Fin arcs.length),
        ((arcs[k₁.val]'k₁.isLt).1 = p ∨ (arcs[k₁.val]'k₁.isLt).2.1 = p) →
        ((arcs[k₂.val]'k₂.isLt).1 = p ∨ (arcs[k₂.val]'k₂.isLt).2.1 = p) →
        k₁ = k₂ := by
      intro p k₁ k₂ h1 h2
      rcases h1 with h1o | h1i <;> rcases h2 with h2o | h2i
      · have h_eq : (arcs.map Prod.fst)[k₁.val]'(by simp [k₁.isLt]) =
            (arcs.map Prod.fst)[k₂.val]'(by simp [k₂.isLt]) := by
          simp [h1o, h2o]
        exact Fin.ext ((harcs_out_nd.getElem_inj_iff).mp h_eq)
      · exact (h_disj_ports p
          (by rw [← h1o]; exact List.mem_map_of_mem (List.getElem_mem k₁.isLt))
          p
          (by rw [← h2i]; exact List.mem_map_of_mem (List.getElem_mem k₂.isLt))
          rfl).elim
      · exact (h_disj_ports p
          (by rw [← h2o]; exact List.mem_map_of_mem (List.getElem_mem k₂.isLt))
          p
          (by rw [← h1i]; exact List.mem_map_of_mem (List.getElem_mem k₁.isLt))
          rfl).elim
      · have h_eq : (arcs.map (fun e => e.2.1))[k₁.val]'(by simp [k₁.isLt]) =
            (arcs.map (fun e => e.2.1))[k₂.val]'(by simp [k₂.isLt]) := by
          simp [h1i, h2i]
        exact Fin.ext ((harcs_in_nd.getElem_inj_iff).mp h_eq)

    have h_eval_port : ∀ (p : ℕ) (k : Fin arcs.length), p < 4 * n →
        ((arcs[k.val]'k.isLt).1 = p ∨ (arcs[k.val]'k.isLt).2.1 = p) →
        portArcOf polys p = k.val + 1 ∧
        L.portSurfComp.getD p 0 = (arcs[k.val]'k.isLt).2.2 := by
      intro p k hp hk
      have h_pred_true : ∀ e : ℕ × ℕ × ℕ, (e.1 = p ∨ e.2.1 = p) ↔
          (((e.1 == p) || (e.2.1 == p)) = true) := by
        intro e; simp
      have h_find_idx :
          (List.range arcs.length).find? (fun idx =>
            let e := arcs.getD idx (0, 0, 0)
            (e.1 == p) || (e.2.1 == p)) = some k.val := by
        apply h_find_unique _ _ k.val (List.mem_range.mpr k.isLt)
        · dsimp only
          rw [h_getD arcs k.val (0, 0, 0) k.isLt]
          exact (h_pred_true _).mp hk
        · intro idx hidx hpr
          have hidx_lt : idx < arcs.length := List.mem_range.mp hidx
          dsimp only at hpr
          rw [h_getD arcs idx (0, 0, 0) hidx_lt] at hpr
          have hk' := h_uniq_port p ⟨idx, hidx_lt⟩ k ((h_pred_true _).mpr hpr) hk
          exact congrArg Fin.val hk'
      have h_find_elem :
          arcs.find? (fun e => (e.1 == p) || (e.2.1 == p)) =
            some (arcs[k.val]'k.isLt) := by
        apply h_find_unique _ _ (arcs[k.val]'k.isLt) (List.getElem_mem k.isLt)
          ((h_pred_true _).mp hk)
        intro e he hpr
        rw [List.mem_iff_getElem] at he
        rcases he with ⟨idx, hidx, rfl⟩
        have hk' := h_uniq_port p ⟨idx, hidx⟩ k ((h_pred_true _).mpr hpr) hk
        have hv : idx = k.val := congrArg Fin.val hk'
        subst hv
        rfl
      refine ⟨?_, ?_⟩
      · dsimp only [portArcOf]
        change (match (List.range arcs.length).find? (fun idx =>
            let e := arcs.getD idx (0, 0, 0)
            (e.1 == p) || (e.2.1 == p)) with
          | some idx => idx + 1 | none => 0) = k.val + 1
        rw [h_find_idx]
      · have h_psc_def : L.portSurfComp = (List.range (4 * n)).map (fun q_p =>
            match arcs.find? (fun e => (e.1 == q_p) || (e.2.1 == q_p)) with
            | some e => e.2.2 | none => 0) := rfl
        rw [h_psc_def, h_getD _ p 0 (by simp [hp])]
        simp only [List.getElem_map, List.getElem_range]
        rw [h_find_elem]

    refine ⟨by simp [L, extractCheckerboardLink, n, crs],
            rfl,
            by simp [L, extractCheckerboardLink, n, crs],
            ?_, harcs_len, harcs_out_nd, h_ex_port, h_eval_port⟩
    intro r hr
    have h_cr_def : L.crossings = (List.range n).map (fun r' =>
        (portArcOf polys (4 * r'),
         portArcOf polys (4 * r' + 1),
         portArcOf polys (4 * r' + 2),
         portArcOf polys (4 * r' + 3),
         match crs[r']? with | some cr => cr.isPos | none => true)) := rfl
    simp only [h_cr_def, List.getElem_map, List.getElem_range]
    rw [List.getElem?_eq_getElem r.isLt]

  
  set L₁ := extractCheckerboardLink polys₁ scs q
  set L₂ := extractCheckerboardLink polys₂ scs q
  let crs₁ := rawPolyCrossings polys₁
  let crs₂ := rawPolyCrossings polys₂
  let n₀ := crs₁.length
  let arcs₁ := dirArcsOf polys₁
  let arcs₂ := dirArcsOf polys₂

  obtain ⟨hL₁_cr, hL₁_nsc, hL₁_psc, hCrForm₁, hArcs₁_len, hArcs₁_out_nd, _, hEval₁⟩ :=
    h_single polys₁ hBnd₁
  obtain ⟨hL₂_cr_raw, hL₂_nsc, hL₂_psc_raw, hCrForm₂, hArcs₂_len_raw, _, hEx₂_raw, hEval₂_raw⟩ :=
    h_single polys₂ hBnd₂
  change L₁.crossings.length = n₀ at hL₁_cr
  change L₁.numSecondComps = q at hL₁_nsc
  change L₁.portSurfComp.length = 4 * n₀ at hL₁_psc
  change arcs₁.length = 2 * n₀ at hArcs₁_len
  change L₂.crossings.length = crs₂.length at hL₂_cr_raw
  change L₂.numSecondComps = q at hL₂_nsc
  change L₂.portSurfComp.length = 4 * crs₂.length at hL₂_psc_raw
  change arcs₂.length = 2 * crs₂.length at hArcs₂_len_raw
  have hL₂_cr : L₂.crossings.length = n₀ := hL₂_cr_raw.trans h_cr
  have hL₂_psc : L₂.portSurfComp.length = 4 * n₀ := by rw [hL₂_psc_raw, h_cr]
  have hArcs₂_len : arcs₂.length = 2 * n₀ := by rw [hArcs₂_len_raw, h_cr]

  
  let β_cr : ℕ → ℕ := fun p =>
    if h : p / 4 < n₀ then 4 * (σ_cr ⟨p / 4, h⟩).val + p % 4 else p

  have hβ_cr : ∀ (r₀ : ℕ) (hr₀ : r₀ < n₀) (j : ℕ), j < 4 →
      β_cr (4 * r₀ + j) = 4 * (σ_cr ⟨r₀, hr₀⟩).val + j := by
    intro r₀ hr₀ j hj
    have hdiv : (4 * r₀ + j) / 4 = r₀ := by omega
    have hmod : (4 * r₀ + j) % 4 = j := by omega
    have hlt_div : (4 * r₀ + j) / 4 < n₀ := by omega
    simp only [β_cr, hlt_div, ↓reduceDIte]
    have hfin : (⟨(4 * r₀ + j) / 4, hlt_div⟩ : Fin n₀) = ⟨r₀, hr₀⟩ := Fin.ext hdiv
    rw [hfin, hmod]

  have h_ev₂_bnds : ∀ (c : ℕ) (ev : ℝ × ℕ × ℕ × ℕ),
      ev ∈ compCrossingEvents crs₂ c →
      ev.2.1 < n₀ ∧ ev.2.2.1 < 4 ∧ ev.2.2.2 < 4 := by
    intro c ev hev
    have hmem := (List.mergeSort_perm _ polyEventLe).mem_iff.mp hev
    simp only [List.mem_flatMap, List.mem_range] at hmem
    rcases hmem with ⟨r, hr, hr_ev⟩
    have hr_n₀ : r < n₀ := by dsimp only [n₀, crs₁]; rw [← h_cr]; exact hr
    cases hget : crs₂[r]? with
    | none => simp [hget] at hr_ev
    | some cr =>
        rw [hget] at hr_ev
        dsimp only at hr_ev
        rw [List.mem_append] at hr_ev
        rcases hr_ev with hU | hO
        · by_cases hcU : (cr.cU == c) = true
          · simp [hcU] at hU
            subst hU
            exact ⟨hr_n₀, by simp, by simp⟩
          · simp [hcU] at hU
        · by_cases hcO : (cr.cO == c) = true
          · cases hpos : cr.isPos <;> simp [hcO, hpos] at hO <;>
              (subst hO; exact ⟨hr_n₀, by simp, by simp⟩)
          · simp [hcO] at hO

  let A₂ := arcs₂.map (fun e => (β_cr e.1, β_cr e.2.1, e.2.2))

  have hA₂_perm : A₂.Perm arcs₁ := by
    have hA₂_eq : A₂ =
        (List.range polys₁.length).flatMap (fun c =>
          (buildPairs ((compCrossingEvents crs₂ c).map evToPort) (scs.getD c 0)).map
            (fun e => (β_cr e.1, β_cr e.2.1, e.2.2))) := by
      dsimp only [A₂, arcs₂, dirArcsOf]
      rw [← h_plen, List.map_flatMap]
      apply List.flatMap_congr
      intro c _
      rw [h_build_evs (compCrossingEvents crs₂ c) (scs.getD c 0)]
    have harcs₁_eq : arcs₁ =
        (List.range polys₁.length).flatMap (fun c =>
          buildPairs ((compCrossingEvents crs₁ c).map evToPort) (scs.getD c 0)) := by
      dsimp only [arcs₁, dirArcsOf]
      apply List.flatMap_congr
      intro c _
      exact h_build_evs (compCrossingEvents crs₁ c) (scs.getD c 0)
    rw [hA₂_eq, harcs₁_eq]
    apply List.Perm.flatMap_left (List.range polys₁.length)
    intro c hc_mem
    have hc : c < polys₁.length := List.mem_range.mp hc_mem
    obtain ⟨_, rot, hrot_le, hRotEq⟩ := hCompSync c hc
    let evs₁ := compCrossingEvents crs₁ c
    let evs₂ := compCrossingEvents crs₂ c
    let ports₁ := evs₁.map evToPort
    let ports₂_mapped := evs₂.map (fun ev =>
      (if hr : ev.2.1 < n₀ then (σ_cr ⟨ev.2.1, hr⟩).val else ev.2.1,
       ev.2.2.1, ev.2.2.2))
    have h_map_build :
        (buildPairs (evs₂.map evToPort) (scs.getD c 0)).map
          (fun e => (β_cr e.1, β_cr e.2.1, e.2.2)) =
        buildPairs ports₂_mapped (scs.getD c 0) := by
      by_cases h_nil : evs₂ = []
      · simp [ports₂_mapped, h_nil, buildPairs]
      · have h_ev_pos : 0 < evs₂.length := by
          cases h : evs₂ with
          | nil => exact (h_nil h).elim
          | cons _ _ => simp
        have h_ev_map_ne : evs₂.map evToPort ≠ [] := by
          intro h; apply h_nil; simpa using h
        have h_pm_ne_nil : ports₂_mapped ≠ [] := by
          intro h; apply h_nil; simpa [ports₂_mapped] using h
        have h_ev_ne : (evs₂.map evToPort).isEmpty = false := by
          cases h : evs₂.map evToPort with
          | nil => exact (h_ev_map_ne h).elim
          | cons _ _ => rfl
        have h_pm_ne : ports₂_mapped.isEmpty = false := by
          cases h : ports₂_mapped with
          | nil => exact (h_pm_ne_nil h).elim
          | cons _ _ => rfl
        have hpm_len : ports₂_mapped.length = evs₂.length := by simp [ports₂_mapped]
        apply List.ext_getElem
        · simp [buildPairs, h_nil, h_pm_ne_nil, hpm_len]
        · intro idx h1 h2
          have hidx : idx < evs₂.length := by
            simpa [buildPairs, h_nil] using h1
          have hnxt : (idx + 1) % evs₂.length < evs₂.length :=
            Nat.mod_lt _ h_ev_pos
          have hev_out_mem : evs₂[idx]'hidx ∈ evs₂ := List.getElem_mem hidx
          have hev_in_mem : evs₂[(idx + 1) % evs₂.length]'hnxt ∈ evs₂ := List.getElem_mem hnxt
          obtain ⟨ho1, _, ho3⟩ := h_ev₂_bnds c (evs₂[idx]'hidx) hev_out_mem
          obtain ⟨hi1, hi2, _⟩ := h_ev₂_bnds c (evs₂[(idx + 1) % evs₂.length]'hnxt) hev_in_mem
          have h_lhs :
              ((buildPairs (evs₂.map evToPort) (scs.getD c 0)).map
                (fun e => (β_cr e.1, β_cr e.2.1, e.2.2)))[idx]'h1 =
              (β_cr (4 * (evs₂[idx]'hidx).2.1 + (evs₂[idx]'hidx).2.2.2),
               β_cr (4 * (evs₂[(idx + 1) % evs₂.length]'hnxt).2.1 +
                 (evs₂[(idx + 1) % evs₂.length]'hnxt).2.2.1),
               scs.getD c 0) := by
            dsimp only [buildPairs]
            simp only [h_ev_ne, Bool.false_eq_true, ↓reduceIte, List.length_map,
              List.getElem_map, List.getElem_range]
            rw [h_getD (evs₂.map evToPort) idx (0, 0, 0) (by simpa using hidx),
                h_getD (evs₂.map evToPort) ((idx + 1) % evs₂.length) (0, 0, 0)
                  (by simpa using hnxt)]
            simp only [List.getElem_map, evToPort]
          have h_rhs :
              (buildPairs ports₂_mapped (scs.getD c 0))[idx]'h2 =
              (4 * (σ_cr ⟨(evs₂[idx]'hidx).2.1, ho1⟩).val + (evs₂[idx]'hidx).2.2.2,
               4 * (σ_cr ⟨(evs₂[(idx + 1) % evs₂.length]'hnxt).2.1, hi1⟩).val +
                 (evs₂[(idx + 1) % evs₂.length]'hnxt).2.2.1,
               scs.getD c 0) := by
            dsimp only [buildPairs]
            simp only [h_pm_ne, Bool.false_eq_true, ↓reduceIte, List.getElem_map,
              List.getElem_range, hpm_len]
            rw [h_getD ports₂_mapped idx (0, 0, 0) (by rw [hpm_len]; exact hidx),
                h_getD ports₂_mapped ((idx + 1) % evs₂.length) (0, 0, 0)
                  (by rw [hpm_len]; exact hnxt)]
            simp only [ports₂_mapped, List.getElem_map, ho1, hi1, ↓reduceDIte]
          rw [h_lhs, h_rhs, hβ_cr _ ho1 _ ho3, hβ_cr _ hi1 _ hi2]
    change ((buildPairs (evs₂.map evToPort) (scs.getD c 0)).map
        (fun e => (β_cr e.1, β_cr e.2.1, e.2.2))).Perm
      (buildPairs ports₁ (scs.getD c 0))
    have hrot_p1 : rot ≤ ports₁.length := by simpa [ports₁, evs₁, crs₁] using hrot_le
    have hRotEq' : ports₂_mapped = ports₁.drop rot ++ ports₁.take rot := hRotEq
    rw [h_map_build, hRotEq', h_build_rot ports₁ (scs.getD c 0) rot hrot_p1]
    exact h_rot_perm _ rot

  have harcs₁_nd : arcs₁.Nodup := List.Nodup.of_map Prod.fst hArcs₁_out_nd
  have hA₂_nd : A₂.Nodup := hA₂_perm.nodup_iff.mpr harcs₁_nd
  have hA₂_len : A₂.length = 2 * n₀ := by simp [A₂, hArcs₂_len]

  have h_mem_arcs₁ : ∀ k : Fin (2 * n₀),
      ∃ idx : ℕ, ∃ hidx : idx < arcs₁.length,
        arcs₁[idx]'hidx = A₂[k.val]'(by rw [hA₂_len]; exact k.isLt) := by
    intro k
    have hk_A₂ : k.val < A₂.length := by rw [hA₂_len]; exact k.isLt
    have hm : A₂[k.val]'hk_A₂ ∈ arcs₁ :=
      hA₂_perm.mem_iff.mp (List.getElem_mem hk_A₂)
    exact List.mem_iff_getElem.mp hm

  let f_idx : Fin (2 * n₀) → Fin (2 * n₀) := fun k =>
    let idx := Classical.choose (h_mem_arcs₁ k)
    have hspec := Classical.choose_spec (h_mem_arcs₁ k)
    ⟨idx, by rw [← hArcs₁_len]; exact hspec.1⟩

  have hf_spec : ∀ k : Fin (2 * n₀),
      arcs₁[(f_idx k).val]'(by rw [hArcs₁_len]; exact (f_idx k).isLt) =
        A₂[k.val]'(by rw [hA₂_len]; exact k.isLt) := by
    intro k
    exact (Classical.choose_spec (h_mem_arcs₁ k)).2

  have hf_inj : Function.Injective f_idx := by
    intro k₁ k₂ heq
    have h1 := hf_spec k₁
    have h2 := hf_spec k₂
    have helem : A₂[k₁.val]'(by rw [hA₂_len]; exact k₁.isLt) =
        A₂[k₂.val]'(by rw [hA₂_len]; exact k₂.isLt) := by
      rw [← h1, ← h2]
      congr 1
      exact congrArg Fin.val heq
    exact Fin.ext ((hA₂_nd.getElem_inj_iff).mp helem)

  let ψ : Equiv.Perm (Fin (2 * n₀)) :=
    Equiv.ofBijective f_idx (Finite.injective_iff_bijective.mp hf_inj)

  have hψ_spec : ∀ k : Fin (2 * n₀),
      arcs₁[(ψ k).val]'(by rw [hArcs₁_len]; exact (ψ k).isLt) =
        (β_cr (arcs₂[k.val]'(by rw [hArcs₂_len]; exact k.isLt)).1,
         β_cr (arcs₂[k.val]'(by rw [hArcs₂_len]; exact k.isLt)).2.1,
         (arcs₂[k.val]'(by rw [hArcs₂_len]; exact k.isLt)).2.2) := by
    intro k
    have h := hf_spec k
    simpa [ψ, A₂] using h

  let π_arc : ℕ → ℕ := fun a =>
    if ha : 1 ≤ a ∧ a ≤ 2 * n₀ then (ψ.symm ⟨a - 1, by omega⟩).val + 1 else a

  have hπ_arc_bij : Set.BijOn π_arc (Set.Icc 1 (2 * n₀)) (Set.Icc 1 (2 * n₀)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rcases ha with ⟨ha1, ha2⟩
      simp only [π_arc, ha1, ha2, and_self, ↓reduceDIte]
      have hlt := (ψ.symm ⟨a - 1, by omega⟩).isLt
      exact ⟨by omega, by omega⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      rcases ha₁ with ⟨ha₁_1, ha₁_2⟩
      rcases ha₂ with ⟨ha₂_1, ha₂_2⟩
      simp only [π_arc, ha₁_1, ha₁_2, ha₂_1, ha₂_2, and_self, ↓reduceDIte] at heq
      have hfin : ψ.symm ⟨a₁ - 1, by omega⟩ = ψ.symm ⟨a₂ - 1, by omega⟩ :=
        Fin.ext (by omega)
      have harg := ψ.symm.injective hfin
      have hval : a₁ - 1 = a₂ - 1 := congrArg Fin.val harg
      omega
    · intro b hb
      rcases hb with ⟨hb1, hb2⟩
      let k₀ : Fin (2 * n₀) := ⟨b - 1, by omega⟩
      let a := (ψ k₀).val + 1
      have ha1 : 1 ≤ a := by dsimp [a]; omega
      have ha2 : a ≤ 2 * n₀ := by have := (ψ k₀).isLt; dsimp [a]; omega
      refine ⟨a, ⟨ha1, ha2⟩, ?_⟩
      simp only [π_arc, ha1, ha2, and_self, ↓reduceDIte]
      have hfin : (⟨a - 1, by omega⟩ : Fin (2 * n₀)) = ψ k₀ := Fin.ext (by simp [a])
      rw [hfin, ψ.symm_apply_apply]
      dsimp only [k₀]
      omega

  have hπ_arc_apply : ∀ k : Fin (2 * n₀), π_arc ((ψ k).val + 1) = k.val + 1 := by
    intro k
    have h1 : 1 ≤ (ψ k).val + 1 := by omega
    have h2 : (ψ k).val + 1 ≤ 2 * n₀ := by have := (ψ k).isLt; omega
    simp only [π_arc, h1, h2, and_self, ↓reduceDIte]
    have hfin : (⟨(ψ k).val + 1 - 1, by omega⟩ : Fin (2 * n₀)) = ψ k := Fin.ext (by simp)
    rw [hfin, ψ.symm_apply_apply]

  have hPortSync : ∀ (r : Fin n₀) (j : ℕ), j < 4 →
      π_arc (portArcOf polys₁ (4 * (σ_cr r).val + j)) = portArcOf polys₂ (4 * r.val + j) ∧
      L₂.portSurfComp.getD (4 * r.val + j) 0 =
        L₁.portSurfComp.getD (4 * (σ_cr r).val + j) 0 := by
    intro r j hj
    let p₂ := 4 * r.val + j
    let p₁ := 4 * (σ_cr r).val + j
    have hp₂_lt_n₀ : p₂ < 4 * n₀ := by have := r.isLt; dsimp [p₂, n₀]; omega
    have hp₂_lt : p₂ < 4 * crs₂.length := by dsimp [crs₂]; rw [h_cr]; exact hp₂_lt_n₀
    have hp₁_lt : p₁ < 4 * n₀ := by have := (σ_cr r).isLt; dsimp only [p₁, n₀, crs₁] at *; omega
    obtain ⟨k₂, hk₂_match⟩ := hEx₂_raw p₂ hp₂_lt
    have hk₂_lt : k₂.val < 2 * n₀ := by rw [← hArcs₂_len]; exact k₂.isLt
    let k₂' : Fin (2 * n₀) := ⟨k₂.val, hk₂_lt⟩
    obtain ⟨hpa₂, hpsc₂⟩ := hEval₂_raw p₂ k₂ hp₂_lt hk₂_match
    have hβ_p₂ : β_cr p₂ = p₁ := hβ_cr r.val r.isLt j hj
    have h_sync_k := hψ_spec k₂'
    let k₁ : Fin arcs₁.length := ⟨(ψ k₂').val, by rw [hArcs₁_len]; exact (ψ k₂').isLt⟩
    have hk₁_match : (arcs₁[k₁.val]'k₁.isLt).1 = p₁ ∨ (arcs₁[k₁.val]'k₁.isLt).2.1 = p₁ := by
      rcases hk₂_match with hm1 | hm2
      · left
        have hs := congrArg Prod.fst h_sync_k
        dsimp only [k₁, k₂', arcs₁, arcs₂] at hm1 hs ⊢
        rw [hs, hm1, hβ_p₂]
      · right
        have hs := congrArg (fun x => x.2.1) h_sync_k
        dsimp only [k₁, k₂', arcs₁, arcs₂] at hm2 hs ⊢
        rw [hs, hm2, hβ_p₂]
    obtain ⟨hpa₁, hpsc₁⟩ := hEval₁ p₁ k₁ hp₁_lt hk₁_match
    have h_surf_eq : (arcs₂[k₂.val]'k₂.isLt).2.2 = (arcs₁[k₁.val]'k₁.isLt).2.2 := by
      have hs := congrArg (fun x => x.2.2) h_sync_k
      dsimp only [k₁, k₂', arcs₁, arcs₂] at hs ⊢
      exact hs.symm
    refine ⟨?_, ?_⟩
    · rw [hpa₁, hpa₂]
      exact hπ_arc_apply k₂'
    · change (extractCheckerboardLink polys₂ scs q).portSurfComp.getD p₂ 0 =
        (extractCheckerboardLink polys₁ scs q).portSurfComp.getD p₁ 0
      rw [hpsc₂, hpsc₁]
      exact h_surf_eq

  
  have h_flat4_len : ∀ {α : Type} (xs : List α) (f : α → List Bool),
      (∀ x, (f x).length = 4) → (xs.flatMap f).length = 4 * xs.length := by
    intro α xs f hf
    induction xs with
    | nil => simp
    | cons hd tl ih => simp [ih, hf hd]; omega

  have h_flat4_get : ∀ {α : Type} (xs : List α) (f : α → List Bool)
      (hf : ∀ x, (f x).length = 4) (r : ℕ) (hr : r < xs.length) (j : ℕ) (hj : j < 4),
      (xs.flatMap f)[4 * r + j]'(by rw [h_flat4_len xs f hf]; omega) =
        (f (xs[r]'hr))[j]'(by rw [hf]; exact hj) := by
    intro α xs f hf
    induction xs with
    | nil => intro r hr; simp at hr
    | cons hd tl ih =>
        intro r hr j hj
        rcases r with _ | r'
        · simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
          exact List.getElem_append_left (by rw [hf]; exact hj)
        · simp only [List.flatMap_cons, List.getElem_cons_succ]
          rw [List.getElem_append_right (by rw [hf]; omega)]
          have h_sub : 4 * (r' + 1) + j - (f hd).length = 4 * r' + j := by rw [hf]; omega
          simpa [h_sub] using ih r' (by simpa using hr) j hj

  have h_ccb_len : ∀ (polys : List (List R3)) (cr : RawPolyCrossing),
      (CrossingCornerBlock polys cr).length = 4 := by
    intro polys cr
    simp [CrossingCornerBlock]

  have hL₁_cc_eq : L₁.cornerColor = crs₁.flatMap (CrossingCornerBlock polys₁) := rfl
  have hL₂_cc_eq : L₂.cornerColor = crs₂.flatMap (CrossingCornerBlock polys₂) := rfl
  have hL₁_cc_len : L₁.cornerColor.length = 4 * n₀ := by
    rw [hL₁_cc_eq, h_flat4_len crs₁ _ (h_ccb_len polys₁)]
  have hL₂_cc_len : L₂.cornerColor.length = 4 * n₀ := by
    rw [hL₂_cc_eq, h_flat4_len crs₂ _ (h_ccb_len polys₂), h_cr]

  have hCC_sync : ∀ (r : Fin n₀) (j : ℕ), j < 4 →
      L₂.cornerColor.getD (4 * r.val + j) false =
        L₁.cornerColor.getD (4 * (σ_cr r).val + j) false := by
    intro r j hj
    have hr₂ : r.val < crs₂.length := Nat.lt_of_lt_of_eq r.isLt h_cr.symm
    have h2_lt : 4 * r.val + j < L₂.cornerColor.length := by
      rw [hL₂_cc_len]; have := r.isLt; dsimp only [n₀, crs₁] at *; omega
    have h1_lt : 4 * (σ_cr r).val + j < L₁.cornerColor.length := by
      rw [hL₁_cc_len]; have := (σ_cr r).isLt; dsimp only [n₀, crs₁] at *; omega
    rw [h_getD L₂.cornerColor (4 * r.val + j) false h2_lt,
        h_getD L₁.cornerColor (4 * (σ_cr r).val + j) false h1_lt]
    have hg₂ := h_flat4_get crs₂ (CrossingCornerBlock polys₂) (h_ccb_len polys₂) r.val hr₂ j hj
    have hg₁ := h_flat4_get crs₁ (CrossingCornerBlock polys₁) (h_ccb_len polys₁)
      (σ_cr r).val (σ_cr r).isLt j hj
    have h_blk := (hCrSync r).2
    calc L₂.cornerColor[4 * r.val + j]'h2_lt
        = (CrossingCornerBlock polys₂ (crs₂[r.val]'hr₂))[j]'(by rw [h_ccb_len]; exact hj) := hg₂
      _ = (CrossingCornerBlock polys₁ (crs₁[(σ_cr r).val]'(σ_cr r).isLt))[j]'(by rw [h_ccb_len]; exact hj) := by
          congr 1
      _ = L₁.cornerColor[4 * (σ_cr r).val + j]'h1_lt := hg₁.symm

  let freeComps₁ := (List.range polys₁.length).filter (fun c =>
    (compCrossingEvents crs₁ c).isEmpty)
  let freeComps₂ := (List.range polys₂.length).filter (fun c =>
    (compCrossingEvents crs₂ c).isEmpty)

  have h_fc_eq : freeComps₂ = freeComps₁ := by
    dsimp only [freeComps₁, freeComps₂, crs₁, crs₂]
    rw [← h_plen]
    apply List.filter_congr
    intro c hc_mem
    have hc : c < polys₁.length := List.mem_range.mp hc_mem
    obtain ⟨_, rot, hrot_le, hRotEq⟩ := hCompSync c hc
    have hlen_eq := congrArg List.length hRotEq
    simp only [List.length_map, List.length_append, List.length_drop, List.length_take] at hlen_eq
    rw [Nat.min_eq_left hrot_le] at hlen_eq
    have hevs_len : (compCrossingEvents (rawPolyCrossings polys₂) c).length =
        (compCrossingEvents (rawPolyCrossings polys₁) c).length := by
      omega
    cases h1 : compCrossingEvents (rawPolyCrossings polys₁) c <;>
      cases h2 : compCrossingEvents (rawPolyCrossings polys₂) c <;> simp_all

  have h_nf : L₂.numFree = L₁.numFree := by
    change freeComps₂.length = freeComps₁.length
    rw [h_fc_eq]
  have hL₁_frc_len : L₁.freeRightColor.length = L₁.numFree := by
    simp [L₁, extractCheckerboardLink]
  have hL₂_frc_len : L₂.freeRightColor.length = L₁.numFree := by
    rw [← h_nf]; simp [L₂, extractCheckerboardLink]
  have hL₁_fsc_len : L₁.freeSurfComp.length = L₁.numFree := by
    simp [L₁, extractCheckerboardLink]
  have hL₂_fsc_len : L₂.freeSurfComp.length = L₁.numFree := by
    rw [← h_nf]; simp [L₂, extractCheckerboardLink]

  have hFRC_eq : L₂.freeRightColor = L₁.freeRightColor := by
    change freeComps₂.map (FreeEdge0RightGerm polys₂) = freeComps₁.map (FreeEdge0RightGerm polys₁)
    rw [h_fc_eq]
    apply List.map_congr_left
    intro c hc_mem
    dsimp only [freeComps₁] at hc_mem
    rw [List.mem_filter, List.mem_range] at hc_mem
    rcases hc_mem with ⟨hc, hempty⟩
    exact (hCompSync c hc).1 (List.isEmpty_iff.mp hempty)

  have hFSC_eq : L₂.freeSurfComp = L₁.freeSurfComp := by
    change freeComps₂.map (fun c => scs.getD c 0) = freeComps₁.map (fun c => scs.getD c 0)
    rw [h_fc_eq]

  
  let e_n : Fin n₀ ≃ Fin L₁.crossings.length := finCongr hL₁_cr.symm
  let σ_cr' : Equiv.Perm (Fin L₁.crossings.length) := e_n.symm.trans (σ_cr.trans e_n)
  let σ_free : Equiv.Perm (Fin L₁.numFree) := Equiv.refl (Fin L₁.numFree)

  refine ⟨hL₂_cr.trans hL₁_cr.symm,
          h_nf,
          hL₂_nsc.trans hL₁_nsc.symm,
          by rw [hL₁_cc_len, hL₁_cr],
          by rw [hL₂_cc_len, hL₁_cr],
          by rw [hL₁_psc, hL₁_cr],
          by rw [hL₂_psc, hL₁_cr],
          hL₁_frc_len,
          hL₂_frc_len,
          hL₁_fsc_len,
          hL₂_fsc_len,
          σ_cr', π_arc, σ_free,
          by rw [hL₁_cr]; exact hπ_arc_bij,
          ?_, ?_, ?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp [hL₂_cr, hL₁_cr])
    intro r hr₂ hr_fn
    simp only [List.getElem_ofFn]
    let r₀ : Fin n₀ := ⟨r, by rw [← hL₂_cr]; exact hr₂⟩
    have hσ_val : (σ_cr' ⟨r, by simpa using hr_fn⟩).val = (σ_cr r₀).val := rfl
    have hcr₂ := hCrForm₂ ⟨r, Nat.lt_of_lt_of_eq r₀.isLt h_cr.symm⟩ hr₂
    have hcr₁ : L₁.crossings[(σ_cr' ⟨r, by simpa using hr_fn⟩).val]'(σ_cr' ⟨r, by simpa using hr_fn⟩).isLt =
        (portArcOf polys₁ (4 * (σ_cr r₀).val),
         portArcOf polys₁ (4 * (σ_cr r₀).val + 1),
         portArcOf polys₁ (4 * (σ_cr r₀).val + 2),
         portArcOf polys₁ (4 * (σ_cr r₀).val + 3),
         (crs₁[(σ_cr r₀).val]'(σ_cr r₀).isLt).isPos) := by
      have h := hCrForm₁ (σ_cr r₀) (by rw [hL₁_cr]; exact (σ_cr r₀).isLt)
      simpa [hσ_val] using h
    rw [hcr₂, hcr₁]
    simp only [Prod.mk.injEq]
    refine ⟨((hPortSync r₀ 0 (by omega)).1).symm,
            ((hPortSync r₀ 1 (by omega)).1).symm,
            ((hPortSync r₀ 2 (by omega)).1).symm,
            ((hPortSync r₀ 3 (by omega)).1).symm,
            (hCrSync r₀).1⟩
  · intro r j hj
    let r₀ : Fin n₀ := e_n.symm r
    exact hCC_sync r₀ j hj
  · intro r j hj
    let r₀ : Fin n₀ := e_n.symm r
    exact (hPortSync r₀ j hj).2
  · rw [hFRC_eq]
    apply List.ext_getElem (by simp [hL₁_frc_len])
    intro u hu₁ hu₂
    simp only [List.getElem_ofFn, σ_free]
    exact (h_getD L₁.freeRightColor u false hu₁).symm
  · rw [hFSC_eq]
    apply List.ext_getElem (by simp [hL₁_fsc_len])
    intro u hu₁ hu₂
    simp only [List.getElem_ofFn, σ_free]
    exact (h_getD L₁.freeSurfComp u 0 hu₁).symm

