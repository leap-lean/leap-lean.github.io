import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part16
import Submission.RasmussenObstruction.Part17

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem r2_corner_fwd_to_bigon_event_sync (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (c_v k_v : ℕ)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hBase : IsR2TriCornerBase polys₁ i L₁ A B C c_v k_v)
    (hSideABC :
      let T_abc := openSegment ℝ (projXY A) (projXY B) ∪ openSegment ℝ (projXY B) (projXY C)
      let Pv := polys₁.getD c_v []
      let k_in := (k_v + Pv.length - 1) % Pv.length
      (polyEdgeSeg2D polys₁ c_v k_in ∩ T_abc).Nonempty ∧
      (polyEdgeSeg2D polys₁ c_v k_v ∩ T_abc).Nonempty) :
    R2BigonEventSync polys₁ polys₂ :=
by
  rcases hCom with ⟨hReg₁, hReg₂, hm_ge1, hDetABC, ⟨hlen₁₂, hOtherPolys, hP₁_eq, hP₂_eq⟩,
    hImg₁_inter, hImg_disj, _hMid⟩
  rcases hSync with ⟨_hlen_sync, _hSurf₂, hCat₁, hCat₂, _hRayExt, _hRayInt, _hGermExt,
    hFreeGerm, hEdgeFwd, hEdgeBwd, hBg3DDisj, hCrFwd, hCrBwd⟩
  rcases hBase with ⟨hPrevInter, hNextInter, hc_v, hk_v, hv_int, hBg_in, hBg_out,
    hp_in_out, hp_out_out, hOtherBgDisj⟩
  set m := L₁.length
  set a := projXY A
  set b := projXY B
  set c := projXY C
  set T2D := triHull2D (a, b, c)
  set D := det2D (b.1 - a.1, b.2 - a.2) (c.1 - a.1, c.2 - a.2)
  have hD : D ≠ 0 := by
    change det2XY A B C ≠ 0 at hDetABC
    simpa [D, det2D, det2XY, a, b, c] using hDetABC
  
  have hBarySum : ∀ x : ℝ × ℝ,
      (r2TriBary a b c x).1 + (r2TriBary a b c x).2.1 + (r2TriBary a b c x).2.2 = 1 := by
    intro x; dsimp [r2TriBary]; ring
  have hBaryRecon : ∀ x : ℝ × ℝ,
      (r2TriBary a b c x).1 • a + (r2TriBary a b c x).2.1 • b + (r2TriBary a b c x).2.2 • c = x := by
    intro x
    ext
    · change (1 - det2D (x.1 - a.1, x.2 - a.2) (c.1 - a.1, c.2 - a.2) / D -
          det2D (b.1 - a.1, b.2 - a.2) (x.1 - a.1, x.2 - a.2) / D) * a.1 +
        (det2D (x.1 - a.1, x.2 - a.2) (c.1 - a.1, c.2 - a.2) / D) * b.1 +
        (det2D (b.1 - a.1, b.2 - a.2) (x.1 - a.1, x.2 - a.2) / D) * c.1 = x.1
      field_simp [hD]
      dsimp only [D, det2D]; ring
    · change (1 - det2D (x.1 - a.1, x.2 - a.2) (c.1 - a.1, c.2 - a.2) / D -
          det2D (b.1 - a.1, b.2 - a.2) (x.1 - a.1, x.2 - a.2) / D) * a.2 +
        (det2D (x.1 - a.1, x.2 - a.2) (c.1 - a.1, c.2 - a.2) / D) * b.2 +
        (det2D (b.1 - a.1, b.2 - a.2) (x.1 - a.1, x.2 - a.2) / D) * c.2 = x.2
      field_simp [hD]
      dsimp only [D, det2D]; ring
  have hBaryUniq : ∀ (x : ℝ × ℝ) (w₁ w₂ w₃ : ℝ),
      w₁ + w₂ + w₃ = 1 → w₁ • a + w₂ • b + w₃ • c = x →
      r2TriBary a b c x = (w₁, w₂, w₃) := by
    intro x w₁ w₂ w₃ hw hx
    have hx1 : x.1 = w₁ * a.1 + w₂ * b.1 + w₃ * c.1 := by
      have := congrArg Prod.fst hx; simpa using this.symm
    have hx2 : x.2 = w₁ * a.2 + w₂ * b.2 + w₃ * c.2 := by
      have := congrArg Prod.snd hx; simpa using this.symm
    have hw1 : w₁ = 1 - w₂ - w₃ := by linarith
    have hβ : (r2TriBary a b c x).2.1 = w₂ := by
      dsimp [r2TriBary]; rw [hx1, hx2, hw1]
      change _ / D = w₂; field_simp [hD]; dsimp only [D, det2D]; ring
    have hγ : (r2TriBary a b c x).2.2 = w₃ := by
      dsimp [r2TriBary]; rw [hx1, hx2, hw1]
      change _ / D = w₃; field_simp [hD]; dsimp only [D, det2D]; ring
    have hα : (r2TriBary a b c x).1 = w₁ := by
      have hsum := hBarySum x; linarith
    exact Prod.ext hα (Prod.ext hβ hγ)
  have hBary_a : r2TriBary a b c a = (1, 0, 0) :=
    hBaryUniq a 1 0 0 (by ring) (by simp)
  have hBary_b : r2TriBary a b c b = (0, 1, 0) :=
    hBaryUniq b 0 1 0 (by ring) (by simp)
  have hBary_c : r2TriBary a b c c = (0, 0, 1) :=
    hBaryUniq c 0 0 1 (by ring) (by simp)
  have hBaryAff : ∀ (x y : ℝ × ℝ) (u v : ℝ), u + v = 1 →
      r2TriBary a b c (u • x + v • y) =
        (u * (r2TriBary a b c x).1 + v * (r2TriBary a b c y).1,
         u * (r2TriBary a b c x).2.1 + v * (r2TriBary a b c y).2.1,
         u * (r2TriBary a b c x).2.2 + v * (r2TriBary a b c y).2.2) := by
    intro x y u v huv
    apply hBaryUniq
    · have hx := hBarySum x; have hy := hBarySum y
      calc
        (u * (r2TriBary a b c x).1 + v * (r2TriBary a b c y).1) +
        (u * (r2TriBary a b c x).2.1 + v * (r2TriBary a b c y).2.1) +
        (u * (r2TriBary a b c x).2.2 + v * (r2TriBary a b c y).2.2)
            = u * ((r2TriBary a b c x).1 + (r2TriBary a b c x).2.1 + (r2TriBary a b c x).2.2) +
              v * ((r2TriBary a b c y).1 + (r2TriBary a b c y).2.1 + (r2TriBary a b c y).2.2) := by ring
        _ = u * 1 + v * 1 := by rw [hx, hy]
        _ = 1 := by linarith
    · have hx := hBaryRecon x; have hy := hBaryRecon y
      calc
        (u * (r2TriBary a b c x).1 + v * (r2TriBary a b c y).1) • a +
        (u * (r2TriBary a b c x).2.1 + v * (r2TriBary a b c y).2.1) • b +
        (u * (r2TriBary a b c x).2.2 + v * (r2TriBary a b c y).2.2) • c
            = u • ((r2TriBary a b c x).1 • a + (r2TriBary a b c x).2.1 • b + (r2TriBary a b c x).2.2 • c) +
              v • ((r2TriBary a b c y).1 • a + (r2TriBary a b c y).2.1 • b + (r2TriBary a b c y).2.2 • c) := by
                ext <;> simp <;> ring
        _ = u • x + v • y := by rw [hx, hy]
  have hHullComb : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (v₁ v₂ v₃ : E) (w₁ w₂ w₃ : ℝ),
      0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₁ + w₂ + w₃ = 1 →
      w₁ • v₁ + w₂ • v₂ + w₃ • v₃ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) := by
    intro E _ _ v₁ v₂ v₃ w₁ w₂ w₃ hw₁ hw₂ hw₃ hsum
    have hv₁ : v₁ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) := subset_convexHull ℝ _ (by simp)
    have hv₂ : v₂ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) := subset_convexHull ℝ _ (by simp)
    have hv₃ : v₃ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) := subset_convexHull ℝ _ (by simp)
    have hconv := convex_convexHull ℝ ({v₁, v₂, v₃} : Set E)
    by_cases h23 : w₂ + w₃ = 0
    · have hw₂0 : w₂ = 0 := by linarith
      have hw₃0 : w₃ = 0 := by linarith
      have hw₁1 : w₁ = 1 := by linarith
      simpa [hw₁1, hw₂0, hw₃0] using hv₁
    · have h23_pos : 0 < w₂ + w₃ := lt_of_le_of_ne (by linarith) (Ne.symm h23)
      have h23_ne : w₂ + w₃ ≠ 0 := ne_of_gt h23_pos
      have hq : (w₂ / (w₂ + w₃)) • v₂ + (w₃ / (w₂ + w₃)) • v₃ ∈
          convexHull ℝ ({v₁, v₂, v₃} : Set E) :=
        hconv hv₂ hv₃ (div_nonneg hw₂ (le_of_lt h23_pos)) (div_nonneg hw₃ (le_of_lt h23_pos))
          (by field_simp [h23_ne])
      have hp : w₁ • v₁ + (w₂ + w₃) • ((w₂ / (w₂ + w₃)) • v₂ + (w₃ / (w₂ + w₃)) • v₃) ∈
          convexHull ℝ ({v₁, v₂, v₃} : Set E) :=
        hconv hv₁ hq hw₁ (le_of_lt h23_pos) (by linarith)
      simpa [smul_add, smul_smul, mul_div_cancel₀ _ h23_ne, add_assoc] using hp
  have hT2D_iff : ∀ x : ℝ × ℝ, x ∈ T2D ↔
      0 ≤ (r2TriBary a b c x).1 ∧ 0 ≤ (r2TriBary a b c x).2.1 ∧ 0 ≤ (r2TriBary a b c x).2.2 := by
    intro x; constructor
    · intro hx
      have hsub : T2D ⊆ {z : ℝ × ℝ |
          0 ≤ (r2TriBary a b c z).1 ∧ 0 ≤ (r2TriBary a b c z).2.1 ∧ 0 ≤ (r2TriBary a b c z).2.2} := by
        apply convexHull_min
        · intro z hz
          rcases hz with rfl | rfl | rfl
          · simp [hBary_a]
          · simp [hBary_b]
          · simp [hBary_c]
        · intro x₁ hx₁ x₂ hx₂ u v hu hv huv
          rw [Set.mem_setOf_eq, hBaryAff x₁ x₂ u v huv]
          exact ⟨by nlinarith [hx₁.1, hx₂.1], by nlinarith [hx₁.2.1, hx₂.2.1],
            by nlinarith [hx₁.2.2, hx₂.2.2]⟩
      exact hsub hx
    · rintro ⟨h1, h2, h3⟩
      have hrec := hBaryRecon x
      rw [← hrec]
      exact hHullComb a b c _ _ _ h1 h2 h3 (hBarySum x)
  have hSeg_ab_iff : ∀ x : ℝ × ℝ, x ∈ segment ℝ a b ↔
      0 ≤ (r2TriBary a b c x).1 ∧ 0 ≤ (r2TriBary a b c x).2.1 ∧ (r2TriBary a b c x).2.2 = 0 := by
    intro x; constructor
    · rw [segment_eq_image]
      rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      rw [hBaryUniq _ (1 - θ) θ 0 (by ring) (by simp)]
      exact ⟨by linarith, hθ0, rfl⟩
    · rintro ⟨h1, h2, h3⟩
      rw [segment_eq_image]
      refine ⟨(r2TriBary a b c x).2.1, ⟨h2, ?_⟩, ?_⟩
      · have := hBarySum x; linarith
      · have hrec := hBaryRecon x
        have h1_eq : (r2TriBary a b c x).1 = 1 - (r2TriBary a b c x).2.1 := by
          have := hBarySum x; linarith
        calc
          (1 - (r2TriBary a b c x).2.1) • a + (r2TriBary a b c x).2.1 • b
              = (r2TriBary a b c x).1 • a + (r2TriBary a b c x).2.1 • b + (r2TriBary a b c x).2.2 • c := by
                rw [h1_eq, h3]; simp
          _ = x := hrec
  have hSeg_bc_iff : ∀ x : ℝ × ℝ, x ∈ segment ℝ b c ↔
      (r2TriBary a b c x).1 = 0 ∧ 0 ≤ (r2TriBary a b c x).2.1 ∧ 0 ≤ (r2TriBary a b c x).2.2 := by
    intro x; constructor
    · rw [segment_eq_image]
      rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      rw [hBaryUniq _ 0 (1 - θ) θ (by ring) (by simp)]
      exact ⟨rfl, by linarith, hθ0⟩
    · rintro ⟨h1, h2, h3⟩
      rw [segment_eq_image]
      refine ⟨(r2TriBary a b c x).2.2, ⟨h3, ?_⟩, ?_⟩
      · have := hBarySum x; linarith
      · have hrec := hBaryRecon x
        have h2_eq : (r2TriBary a b c x).2.1 = 1 - (r2TriBary a b c x).2.2 := by
          have := hBarySum x; linarith
        calc
          (1 - (r2TriBary a b c x).2.2) • b + (r2TriBary a b c x).2.2 • c
              = (r2TriBary a b c x).1 • a + (r2TriBary a b c x).2.1 • b + (r2TriBary a b c x).2.2 • c := by
                rw [h1, h2_eq]; simp
          _ = x := hrec
  have hSeg_ca_iff : ∀ x : ℝ × ℝ, x ∈ segment ℝ c a ↔
      0 ≤ (r2TriBary a b c x).1 ∧ (r2TriBary a b c x).2.1 = 0 ∧ 0 ≤ (r2TriBary a b c x).2.2 := by
    intro x; constructor
    · rw [segment_eq_image]
      rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have hcomb : (1 - θ) • c + θ • a = θ • a + (0 : ℝ) • b + (1 - θ) • c := by
        ext <;> simp <;> ring
      rw [hBaryUniq _ θ 0 (1 - θ) (by ring) hcomb.symm]
      exact ⟨hθ0, rfl, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      rw [segment_eq_image]
      refine ⟨(r2TriBary a b c x).1, ⟨h1, ?_⟩, ?_⟩
      · have := hBarySum x; linarith
      · have hrec := hBaryRecon x
        have h3_eq : (r2TriBary a b c x).2.2 = 1 - (r2TriBary a b c x).1 := by
          have := hBarySum x; linarith
        calc
          (1 - (r2TriBary a b c x).1) • c + (r2TriBary a b c x).1 • a
              = (r2TriBary a b c x).1 • a + (r2TriBary a b c x).2.1 • b + (r2TriBary a b c x).2.2 • c := by
                rw [h2, h3_eq]; ext <;> simp <;> ring
          _ = x := hrec
  have hTriInt_iff : ∀ x : ℝ × ℝ, x ∈ triInt2D (a, b, c) ↔
      0 < (r2TriBary a b c x).1 ∧ 0 < (r2TriBary a b c x).2.1 ∧ 0 < (r2TriBary a b c x).2.2 := by
    intro x
    change x ∈ T2D \ (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) ↔ _
    rw [Set.mem_diff, hT2D_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hnot⟩
      refine ⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_, lt_of_le_of_ne h3 ?_⟩
      · intro heq; exact hnot (Or.inl (Or.inr ((hSeg_bc_iff x).2 ⟨heq.symm, h2, h3⟩)))
      · intro heq; exact hnot (Or.inr ((hSeg_ca_iff x).2 ⟨h1, heq.symm, h3⟩))
      · intro heq; exact hnot (Or.inl (Or.inl ((hSeg_ab_iff x).2 ⟨h1, h2, heq.symm⟩)))
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩, ?_⟩
      rintro ((hab | hbc) | hca)
      · have := (hSeg_ab_iff x).1 hab; linarith
      · have := (hSeg_bc_iff x).1 hbc; linarith
      · have := (hSeg_ca_iff x).1 hca; linarith
  
  have hRayExit : ∀ (v p : ℝ × ℝ),
      v ∈ triInt2D (a, b, c) → p ∉ T2D →
      (segment ℝ v p ∩ (openSegment ℝ a b ∪ openSegment ℝ b c)).Nonempty →
      ∃ (isAB : Bool) (τ t : ℝ),
        0 < τ ∧ τ < 1 ∧ 0 < t ∧ t < 1 ∧
        (1 - τ) • v + τ • p =
          (if isAB then (1 - t) • a + t • b else (1 - t) • b + t • c) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ 1 → (((1 - s) • v + s • p) ∈ T2D ↔ s ≤ τ)) ∧
        Disjoint (segment ℝ v p) (segment ℝ a c) ∧
        Disjoint (segment ℝ v p) (if isAB then segment ℝ b c else segment ℝ a b) ∧
        (let d_tri := if isAB then (b.1 - a.1, b.2 - a.2) else (c.1 - b.1, c.2 - b.2)
         let lam := if isAB then (r2TriBary a b c v).2.2 else (r2TriBary a b c v).1
         0 < lam ∧ det2D d_tri (p.1 - v.1, p.2 - v.2) = -(lam / τ) * D) := by
    intro v p hv hp ⟨q_star, hq_seg, hq_abc⟩
    obtain ⟨hv1, hv2, hv3⟩ := (hTriInt_iff v).1 hv
    rw [segment_eq_image] at hq_seg
    obtain ⟨τ, ⟨hτ0, hτ1⟩, hq_eq⟩ := hq_seg
    have hq_T2D : q_star ∈ T2D := by
      rcases hq_abc with hq_ab | hq_bc
      · exact segment_subset_convexHull (by simp) (by simp) (openSegment_subset_segment ℝ a b hq_ab)
      · exact segment_subset_convexHull (by simp) (by simp) (openSegment_subset_segment ℝ b c hq_bc)
    have hτ_ne1 : τ ≠ 1 := by
      intro h1; subst h1; simp at hq_eq; exact hp (hq_eq ▸ hq_T2D)
    have hτ_lt1 : τ < 1 := lt_of_le_of_ne hτ1 hτ_ne1
    have hτ_ne0 : τ ≠ 0 := by
      intro h0; subst h0; simp at hq_eq; subst hq_eq
      rcases hq_abc with hq_ab | hq_bc
      · have := (hSeg_ab_iff v).1 (openSegment_subset_segment ℝ a b hq_ab); linarith
      · have := (hSeg_bc_iff v).1 (openSegment_subset_segment ℝ b c hq_bc); linarith
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ_ne0)
    
    have hRayRep : ∀ s : ℝ, (1 - s) • v + s • p = (1 - s / τ) • v + (s / τ) • q_star := by
      intro s
      rw [← hq_eq]
      ext <;> { simp; field_simp [hτ_ne0]; ring }
    rcases hq_abc with hq_ab | hq_bc
    · rw [openSegment_eq_image] at hq_ab
      obtain ⟨t, ⟨ht0, ht1⟩, hq_t⟩ := hq_ab
      have hq_bary : r2TriBary a b c q_star = (1 - t, t, 0) :=
        hBaryUniq q_star (1 - t) t 0 (by ring) (by simpa using hq_t)
      refine ⟨true, τ, t, hτ_pos, hτ_lt1, ht0, ht1, by simpa [hq_eq] using hq_t.symm, ?_, ?_, ?_, ?_⟩
      · intro s hs0 _hs1
        rw [hRayRep s, hT2D_iff, hBaryAff v q_star (1 - s / τ) (s / τ) (by ring), hq_bary]
        have hsτ_nonneg : 0 ≤ s / τ := div_nonneg hs0 (le_of_lt hτ_pos)
        constructor
        · rintro ⟨_, _, hγ⟩
          have h1 : 0 ≤ 1 - s / τ := by
            by_contra hneg; push_neg at hneg
            have : (1 - s / τ) * (r2TriBary a b c v).2.2 + s / τ * 0 < 0 := by nlinarith
            linarith
          exact (div_le_one hτ_pos).1 (by linarith)
        · intro hsτ
          have h1 : 0 ≤ 1 - s / τ := by have := (div_le_one hτ_pos).2 hsτ; linarith
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · rw [Set.disjoint_left]
        intro z hz_vp hz_ac
        rw [segment_symm ℝ a c] at hz_ac
        obtain ⟨_, hz_β, hz_γ⟩ := (hSeg_ca_iff z).1 hz_ac
        rw [segment_eq_image] at hz_vp
        obtain ⟨s, ⟨hs0, _hs1⟩, hzs⟩ := hz_vp
        dsimp only at hzs; subst hzs
        rw [hRayRep s, hBaryAff v q_star (1 - s / τ) (s / τ) (by ring), hq_bary] at hz_β hz_γ
        have hsτ_nonneg : 0 ≤ s / τ := div_nonneg hs0 (le_of_lt hτ_pos)
        by_cases hs : s ≤ τ
        · have h1 : 0 ≤ 1 - s / τ := by have := (div_le_one hτ_pos).2 hs; linarith
          by_cases hs0_eq : s = 0
          · subst hs0_eq; simp at hz_β; linarith
          · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs0_eq)
            have : 0 < s / τ := div_pos hs_pos hτ_pos
            nlinarith
        · push_neg at hs
          have h1 : 1 - s / τ < 0 := by have := (one_lt_div hτ_pos).2 hs; linarith
          nlinarith
      · simp only [ ↓reduceIte ]
        rw [Set.disjoint_left]
        intro z hz_vp hz_bc
        obtain ⟨hz_α, _, hz_γ⟩ := (hSeg_bc_iff z).1 hz_bc
        rw [segment_eq_image] at hz_vp
        obtain ⟨s, ⟨hs0, _hs1⟩, hzs⟩ := hz_vp
        dsimp only at hzs; subst hzs
        rw [hRayRep s, hBaryAff v q_star (1 - s / τ) (s / τ) (by ring), hq_bary] at hz_α hz_γ
        have hsτ_nonneg : 0 ≤ s / τ := div_nonneg hs0 (le_of_lt hτ_pos)
        by_cases hs : s ≤ τ
        · have h1 : 0 ≤ 1 - s / τ := by have := (div_le_one hτ_pos).2 hs; linarith
          by_cases hs0_eq : s = 0
          · subst hs0_eq; simp at hz_α; linarith
          · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs0_eq)
            have : 0 < s / τ := div_pos hs_pos hτ_pos
            have : 0 < 1 - t := by linarith
            nlinarith
        · push_neg at hs
          have h1 : 1 - s / τ < 0 := by have := (one_lt_div hτ_pos).2 hs; linarith
          nlinarith
      · simp only [ ↓reduceIte ]
        refine ⟨hv3, ?_⟩
        have hv_rec := hBaryRecon v
        have hv_sum := hBarySum v
        have hqp1 : τ * (p.1 - v.1) = ((1 - t) * a.1 + t * b.1) - v.1 := by
          have h1 := congrArg Prod.fst hq_eq
          have h2 := congrArg Prod.fst hq_t
          simp at h1 h2; linarith
        have hqp2 : τ * (p.2 - v.2) = ((1 - t) * a.2 + t * b.2) - v.2 := by
          have h1 := congrArg Prod.snd hq_eq
          have h2 := congrArg Prod.snd hq_t
          simp at h1 h2; linarith
        have hv1_eq : v.1 = (1 - (r2TriBary a b c v).2.1 - (r2TriBary a b c v).2.2) * a.1 +
            (r2TriBary a b c v).2.1 * b.1 + (r2TriBary a b c v).2.2 * c.1 := by
          have h := congrArg Prod.fst hv_rec; simp at h
          have ha_eq : (r2TriBary a b c v).1 = 1 - (r2TriBary a b c v).2.1 - (r2TriBary a b c v).2.2 := by linarith
          rw [ha_eq] at h; linarith
        have hv2_eq : v.2 = (1 - (r2TriBary a b c v).2.1 - (r2TriBary a b c v).2.2) * a.2 +
            (r2TriBary a b c v).2.1 * b.2 + (r2TriBary a b c v).2.2 * c.2 := by
          have h := congrArg Prod.snd hv_rec; simp at h
          have ha_eq : (r2TriBary a b c v).1 = 1 - (r2TriBary a b c v).2.1 - (r2TriBary a b c v).2.2 := by linarith
          rw [ha_eq] at h; linarith
        have hmul : τ * det2D (b.1 - a.1, b.2 - a.2) (p.1 - v.1, p.2 - v.2) =
            -(r2TriBary a b c v).2.2 * D := by
          calc
            τ * det2D (b.1 - a.1, b.2 - a.2) (p.1 - v.1, p.2 - v.2)
                = (b.1 - a.1) * (τ * (p.2 - v.2)) - (b.2 - a.2) * (τ * (p.1 - v.1)) := by
                  dsimp [det2D]; ring
            _ = -(r2TriBary a b c v).2.2 * D := by
                  rw [hqp1, hqp2, hv1_eq, hv2_eq]; dsimp [D, det2D]; ring
        field_simp [hτ_ne0]
        linarith
    · rw [openSegment_eq_image] at hq_bc
      obtain ⟨t, ⟨ht0, ht1⟩, hq_t⟩ := hq_bc
      have hq_bary : r2TriBary a b c q_star = (0, 1 - t, t) :=
        hBaryUniq q_star 0 (1 - t) t (by ring) (by simpa using hq_t)
      refine ⟨false, τ, t, hτ_pos, hτ_lt1, ht0, ht1, by simpa [hq_eq] using hq_t.symm, ?_, ?_, ?_, ?_⟩
      · intro s hs0 _hs1
        rw [hRayRep s, hT2D_iff, hBaryAff v q_star (1 - s / τ) (s / τ) (by ring), hq_bary]
        have hsτ_nonneg : 0 ≤ s / τ := div_nonneg hs0 (le_of_lt hτ_pos)
        constructor
        · rintro ⟨hα, _, _⟩
          have h1 : 0 ≤ 1 - s / τ := by
            by_contra hneg; push_neg at hneg
            have : (1 - s / τ) * (r2TriBary a b c v).1 + s / τ * 0 < 0 := by nlinarith
            linarith
          exact (div_le_one hτ_pos).1 (by linarith)
        · intro hsτ
          have h1 : 0 ≤ 1 - s / τ := by have := (div_le_one hτ_pos).2 hsτ; linarith
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · rw [Set.disjoint_left]
        intro z hz_vp hz_ac
        rw [segment_symm ℝ a c] at hz_ac
        obtain ⟨hz_α, hz_β, _⟩ := (hSeg_ca_iff z).1 hz_ac
        rw [segment_eq_image] at hz_vp
        obtain ⟨s, ⟨hs0, _hs1⟩, hzs⟩ := hz_vp
        dsimp only at hzs; subst hzs
        rw [hRayRep s, hBaryAff v q_star (1 - s / τ) (s / τ) (by ring), hq_bary] at hz_α hz_β
        have hsτ_nonneg : 0 ≤ s / τ := div_nonneg hs0 (le_of_lt hτ_pos)
        by_cases hs : s ≤ τ
        · have h1 : 0 ≤ 1 - s / τ := by have := (div_le_one hτ_pos).2 hs; linarith
          by_cases hs0_eq : s = 0
          · subst hs0_eq; simp at hz_β; linarith
          · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs0_eq)
            have : 0 < s / τ := div_pos hs_pos hτ_pos
            have : 0 < 1 - t := by linarith
            nlinarith
        · push_neg at hs
          have h1 : 1 - s / τ < 0 := by have := (one_lt_div hτ_pos).2 hs; linarith
          nlinarith
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Set.disjoint_left]
        intro z hz_vp hz_ab
        obtain ⟨hz_α, _, hz_γ⟩ := (hSeg_ab_iff z).1 hz_ab
        rw [segment_eq_image] at hz_vp
        obtain ⟨s, ⟨hs0, _hs1⟩, hzs⟩ := hz_vp
        dsimp only at hzs; subst hzs
        rw [hRayRep s, hBaryAff v q_star (1 - s / τ) (s / τ) (by ring), hq_bary] at hz_α hz_γ
        have hsτ_nonneg : 0 ≤ s / τ := div_nonneg hs0 (le_of_lt hτ_pos)
        by_cases hs : s ≤ τ
        · have h1 : 0 ≤ 1 - s / τ := by have := (div_le_one hτ_pos).2 hs; linarith
          by_cases hs0_eq : s = 0
          · subst hs0_eq; simp at hz_γ; linarith
          · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs0_eq)
            have : 0 < s / τ := div_pos hs_pos hτ_pos
            nlinarith
        · push_neg at hs
          have h1 : 1 - s / τ < 0 := by have := (one_lt_div hτ_pos).2 hs; linarith
          nlinarith
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hv1, ?_⟩
        have hv_rec := hBaryRecon v
        have hv_sum := hBarySum v
        have hqp1 : τ * (p.1 - v.1) = ((1 - t) * b.1 + t * c.1) - v.1 := by
          have h1 := congrArg Prod.fst hq_eq
          have h2 := congrArg Prod.fst hq_t
          simp at h1 h2; linarith
        have hqp2 : τ * (p.2 - v.2) = ((1 - t) * b.2 + t * c.2) - v.2 := by
          have h1 := congrArg Prod.snd hq_eq
          have h2 := congrArg Prod.snd hq_t
          simp at h1 h2; linarith
        have hv1_eq : v.1 = (r2TriBary a b c v).1 * a.1 +
            (r2TriBary a b c v).2.1 * b.1 + (1 - (r2TriBary a b c v).1 - (r2TriBary a b c v).2.1) * c.1 := by
          have h := congrArg Prod.fst hv_rec; simp at h
          have hc_eq : (r2TriBary a b c v).2.2 = 1 - (r2TriBary a b c v).1 - (r2TriBary a b c v).2.1 := by linarith
          rw [hc_eq] at h; linarith
        have hv2_eq : v.2 = (r2TriBary a b c v).1 * a.2 +
            (r2TriBary a b c v).2.1 * b.2 + (1 - (r2TriBary a b c v).1 - (r2TriBary a b c v).2.1) * c.2 := by
          have h := congrArg Prod.snd hv_rec; simp at h
          have hc_eq : (r2TriBary a b c v).2.2 = 1 - (r2TriBary a b c v).1 - (r2TriBary a b c v).2.1 := by linarith
          rw [hc_eq] at h; linarith
        have hmul : τ * det2D (c.1 - b.1, c.2 - b.2) (p.1 - v.1, p.2 - v.2) =
            -(r2TriBary a b c v).1 * D := by
          calc
            τ * det2D (c.1 - b.1, c.2 - b.2) (p.1 - v.1, p.2 - v.2)
                = (c.1 - b.1) * (τ * (p.2 - v.2)) - (c.2 - b.2) * (τ * (p.1 - v.1)) := by
                  dsimp [det2D]; ring
            _ = -(r2TriBary a b c v).1 * D := by
                  rw [hqp1, hqp2, hv1_eq, hv2_eq]; dsimp [D, det2D]; ring
        field_simp [hτ_ne0]
        linarith
  
  have hGetD : ∀ {α : Type} (xs : List α) (k : ℕ) (hk : k < xs.length) (d : α),
      xs.getD k d = xs[k]'hk := by
    intro α xs k hk d; simp [List.getD, hk]
  set Pv := polys₁.getD c_v []
  set N₁ := Pv.length
  have hPv_eq : Pv = polys₁[c_v]'hc_v := hGetD polys₁ c_v hc_v []
  have hPv_mem : Pv ∈ polys₁ := hPv_eq ▸ List.getElem_mem hc_v
  have hN₁_ge3 : 3 ≤ N₁ := (hReg₁.1.2.1 Pv hPv_mem).1
  set k_in := (k_v + N₁ - 1) % N₁
  set k_next := (k_v + 1) % N₁
  have hk_in_lt : k_in < N₁ := Nat.mod_lt _ (by omega)
  have hk_next_lt : k_next < N₁ := Nat.mod_lt _ (by omega)
  have hk_in_succ : (k_in + 1) % N₁ = k_v := by
    by_cases hk0 : k_v = 0
    · have hk_in_eq : k_in = N₁ - 1 := by
        dsimp only [k_in]; rw [hk0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hk_in_eq, hk0, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · have hk_in_eq : k_in = k_v - 1 := by
        dsimp only [k_in]
        have h1 : k_v + N₁ - 1 = (k_v - 1) + N₁ := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hk_in_eq, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hk_v]
  have hk_in_ne_kv : k_in ≠ k_v := by
    intro heq
    have hsucc := hk_in_succ
    rw [heq] at hsucc
    by_cases hk1 : k_v + 1 < N₁
    · rw [Nat.mod_eq_of_lt hk1] at hsucc; omega
    · have hkv_last : k_v + 1 = N₁ := by omega
      rw [hkv_last, Nat.mod_self] at hsucc; omega
  set Q_in := Pv.getD k_in 0
  set V := Pv.getD k_v 0
  set Q_out := Pv.getD k_next 0
  set p_in := projXY Q_in
  set v := projXY V
  set p_out := projXY Q_out
  have hSeg_in_eq : polyEdgeSeg2D polys₁ c_v k_in = segment ℝ p_in v := by
    dsimp only [polyEdgeSeg2D, p_in, v, Q_in, V, Pv, N₁]
    rw [hk_in_succ]
  have hSeg_out_eq : polyEdgeSeg2D polys₁ c_v k_v = segment ℝ v p_out := by
    rfl
  have hSide_in_vp : (segment ℝ v p_in ∩ (openSegment ℝ a b ∪ openSegment ℝ b c)).Nonempty := by
    have h1 := hSideABC.1
    rw [hSeg_in_eq, segment_symm ℝ p_in v] at h1
    exact h1
  have hSide_out_vp : (segment ℝ v p_out ∩ (openSegment ℝ a b ∪ openSegment ℝ b c)).Nonempty := by
    have h2 := hSideABC.2
    rw [hSeg_out_eq] at h2
    exact h2
  obtain ⟨inIsAB, τ_in, t_in, hτ_in_pos, hτ_in_lt1, ht_in_pos, ht_in_lt1, hq_in_ray,
    hRay_in_T2D, hDisj_in_ac_vp, hDisj_in_opp_vp, hlam_in_pos, hDet_in_vp⟩ :=
    hRayExit v p_in hv_int hp_in_out hSide_in_vp
  obtain ⟨outIsAB, s_out, t_out, hs_out_pos, hs_out_lt1, ht_out_pos, ht_out_lt1, hq_out_ray,
    hRay_out_T2D, hDisj_out_ac, hDisj_out_opp, hlam_out_pos, hDet_out⟩ :=
    hRayExit v p_out hv_int hp_out_out hSide_out_vp
  set s_in := 1 - τ_in
  have hs_in_pos : 0 < s_in := by dsimp only [s_in]; linarith
  have hs_in_lt1 : s_in < 1 := by dsimp only [s_in]; linarith
  set q_in := if inIsAB then (1 - t_in) • a + t_in • b else (1 - t_in) • b + t_in • c
  set q_out := if outIsAB then (1 - t_out) • a + t_out • b else (1 - t_out) • b + t_out • c
  have hq_in_seg : (1 - s_in) • p_in + s_in • v = q_in := by
    have h1 : (1 - s_in) • p_in + s_in • v = (1 - τ_in) • v + τ_in • p_in := by
      dsimp only [s_in]; ext <;> simp <;> ring
    rw [h1]; exact hq_in_ray
  have hSeg_in_T2D : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (((1 - s) • p_in + s • v) ∈ T2D ↔ s_in ≤ s) := by
    intro s hs0 hs1
    have h1 : (1 - s) • p_in + s • v = (1 - (1 - s)) • v + (1 - s) • p_in := by
      ext <;> simp <;> ring
    rw [h1, hRay_in_T2D (1 - s) (by linarith) (by linarith)]
    dsimp only [s_in]; constructor <;> intro h <;> linarith
  have hDisj_in_ac : Disjoint (segment ℝ p_in v) (segment ℝ a c) := by
    rw [segment_symm ℝ p_in v]; exact hDisj_in_ac_vp
  have hDisj_in_opp : Disjoint (segment ℝ p_in v) (if inIsAB then segment ℝ b c else segment ℝ a b) := by
    rw [segment_symm ℝ p_in v]; exact hDisj_in_opp_vp
  set d_tri_in := if inIsAB then (b.1 - a.1, b.2 - a.2) else (c.1 - b.1, c.2 - b.2)
  set d_tri_out := if outIsAB then (b.1 - a.1, b.2 - a.2) else (c.1 - b.1, c.2 - b.2)
  set lam_in := if inIsAB then (r2TriBary a b c v).2.2 else (r2TriBary a b c v).1
  set lam_out := if outIsAB then (r2TriBary a b c v).2.2 else (r2TriBary a b c v).1
  have hDet_in : det2D d_tri_in (v.1 - p_in.1, v.2 - p_in.2) = (lam_in / τ_in) * D := by
    have hneg : det2D d_tri_in (v.1 - p_in.1, v.2 - p_in.2) =
        -det2D d_tri_in (p_in.1 - v.1, p_in.2 - v.2) := by
      dsimp only [det2D]; ring
    rw [hneg, hDet_in_vp]; ring
  have hDet_in_ne : det2D d_tri_in (v.1 - p_in.1, v.2 - p_in.2) ≠ 0 := by
    rw [hDet_in]
    exact mul_ne_zero (div_ne_zero (ne_of_gt hlam_in_pos) (ne_of_gt hτ_in_pos)) hD
  have hDet_out_ne : det2D d_tri_out (p_out.1 - v.1, p_out.2 - v.2) ≠ 0 := by
    rw [hDet_out]
    exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero (ne_of_gt hlam_out_pos) (ne_of_gt hs_out_pos))) hD
  have hDet_prod_neg :
      det2D d_tri_in (v.1 - p_in.1, v.2 - p_in.2) *
        det2D d_tri_out (p_out.1 - v.1, p_out.2 - v.2) < 0 := by
    rw [hDet_in, hDet_out]
    have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD
    have hpos1 : 0 < lam_in / τ_in := div_pos hlam_in_pos hτ_in_pos
    have hpos2 : 0 < lam_out / s_out := div_pos hlam_out_pos hs_out_pos
    have hpos3 : 0 < (lam_in / τ_in) * (lam_out / s_out) * D ^ 2 :=
      mul_pos (mul_pos hpos1 hpos2) hD2
    nlinarith
  
  set P₁ := polys₁.getD i.val []
  have hP₁_get : P₁ = L₁ ++ [A, C] ++ L₂ := by
    dsimp only [P₁]; rw [hGetD polys₁ i.val i.isLt []]; exact hP₁_eq
  have hP₁_len : P₁.length = m + 2 + L₂.length := by
    rw [hP₁_get]; simp [m]; omega
  have hP₁_m : P₁.getD m 0 = A := by
    have hm_lt : m < P₁.length := by omega
    rw [hGetD P₁ m hm_lt 0]
    simp only [hP₁_get, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    simp [m]
  have hP₁_m1 : P₁.getD (m + 1) 0 = C := by
    have hm1_lt : m + 1 < P₁.length := by omega
    rw [hGetD P₁ (m + 1) hm1_lt 0]
    simp only [hP₁_get, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    have hsub : m + 1 - L₁.length = 1 := by dsimp only [m]; omega
    simp [hsub]
  have hSeg_im : polyEdgeSeg2D polys₁ i.val m = segment ℝ a c := by
    dsimp only [polyEdgeSeg2D]
    change segment ℝ (projXY (P₁.getD m 0)) (projXY (P₁.getD ((m + 1) % P₁.length) 0)) = segment ℝ a c
    rw [Nat.mod_eq_of_lt (by omega), hP₁_m, hP₁_m1]
  have hOtherEdgesAvoidInt : ∀ (c₀ k₀ : ℕ),
      c₀ < polys₁.length → k₀ < (polys₁.getD c₀ []).length →
      (c₀, k₀) ≠ (i.val, m) → (c₀, k₀) ≠ (c_v, k_in) → (c₀, k₀) ≠ (c_v, k_v) →
      ∀ s : ℝ, 0 < s → s < 1 →
        let P₀ := polys₁.getD c₀ []
        (1 - s) • projXY (P₀.getD k₀ 0) + s • projXY (P₀.getD ((k₀ + 1) % P₀.length) 0) ∉ T2D := by
    intro c₀ k₀ hc₀ hk₀ hne_im hne_in hne_out s hs0 hs1 P₀ hz_T2D
    have hz_seg : (1 - s) • projXY (P₀.getD k₀ 0) + s • projXY (P₀.getD ((k₀ + 1) % P₀.length) 0) ∈
        polyEdgeSeg2D polys₁ c₀ k₀ := by
      dsimp only [polyEdgeSeg2D, P₀]
      rw [segment_eq_image]
      exact ⟨s, ⟨le_of_lt hs0, le_of_lt hs1⟩, rfl⟩
    by_cases hprev : (c₀, k₀) = (i.val, m - 1)
    · injection hprev with hc_eq hk_eq
      subst hc_eq hk_eq
      have hmem : (1 - s) • projXY (P₁.getD (m - 1) 0) +
          s • projXY (P₁.getD ((m - 1 + 1) % P₁.length) 0) ∈ ({a} : Set (ℝ × ℝ)) := by
        rw [← hPrevInter]; exact ⟨hz_seg, hz_T2D⟩
      rw [Set.mem_singleton_iff] at hmem
      have hmod : (m - 1 + 1) % P₁.length = m := by
        rw [Nat.sub_add_cancel hm_ge1, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hP₁_m] at hmem
      have hP₁_mem : P₁ ∈ polys₁ := by
        dsimp only [P₁]; rw [hGetD polys₁ i.val i.isLt []]; exact List.getElem_mem i.isLt
      have hne_end : projXY (P₁[(m - 1 + 1) % P₁.length]'(Nat.mod_lt _ (by omega))) ≠
          projXY (P₁[m - 1]'(by omega)) :=
        hReg₁.2.1 P₁ hP₁_mem ⟨m - 1, by omega⟩
      rw [ ← hGetD P₁ ((m - 1 + 1) % P₁.length) (Nat.mod_lt _ (by omega)) 0,
           ← hGetD P₁ (m - 1) (by omega) 0, hmod, hP₁_m ] at hne_end
      apply hne_end
      have h1 := congrArg Prod.fst hmem
      have h2 := congrArg Prod.snd hmem
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      have h1s : 1 - s ≠ 0 := by linarith
      have hp1 : a.1 = (projXY (P₁.getD (m - 1) 0)).1 := by
        have : (1 - s) * ((projXY (P₁.getD (m - 1) 0)).1 - a.1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h0 | h0
        · exact False.elim (h1s h0)
        · linarith
      have hp2 : a.2 = (projXY (P₁.getD (m - 1) 0)).2 := by
        have : (1 - s) * ((projXY (P₁.getD (m - 1) 0)).2 - a.2) = 0 := by linarith
        rcases mul_eq_zero.1 this with h0 | h0
        · exact False.elim (h1s h0)
        · linarith
      exact Prod.ext hp1 hp2
    · by_cases hnext : (c₀, k₀) = (i.val, m + 1)
      · injection hnext with hc_eq hk_eq
        subst hc_eq hk_eq
        have hmem : (1 - s) • projXY (P₁.getD (m + 1) 0) +
            s • projXY (P₁.getD ((m + 1 + 1) % P₁.length) 0) ∈ ({c} : Set (ℝ × ℝ)) := by
          rw [← hNextInter]; exact ⟨hz_seg, hz_T2D⟩
        rw [Set.mem_singleton_iff] at hmem
        rw [hP₁_m1] at hmem
        have hP₁_mem : P₁ ∈ polys₁ := by
          dsimp only [P₁]; rw [hGetD polys₁ i.val i.isLt []]; exact List.getElem_mem i.isLt
        have hne_end : projXY (P₁[(m + 1 + 1) % P₁.length]'(Nat.mod_lt _ (by omega))) ≠
            projXY (P₁[m + 1]'(by omega)) :=
          hReg₁.2.1 P₁ hP₁_mem ⟨m + 1, by omega⟩
        rw [ ← hGetD P₁ ((m + 1 + 1) % P₁.length) (Nat.mod_lt _ (by omega)) 0,
             ← hGetD P₁ (m + 1) (by omega) 0, hP₁_m1 ] at hne_end
        apply hne_end
        have h1 := congrArg Prod.fst hmem
        have h2 := congrArg Prod.snd hmem
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
        have hs_ne : s ≠ 0 := ne_of_gt hs0
        have hp1 : (projXY (P₁.getD ((m + 1 + 1) % P₁.length) 0)).1 = c.1 := by
          have : s * ((projXY (P₁.getD ((m + 1 + 1) % P₁.length) 0)).1 - c.1) = 0 := by linarith
          rcases mul_eq_zero.1 this with h0 | h0
          · exact False.elim (hs_ne h0)
          · linarith
        have hp2 : (projXY (P₁.getD ((m + 1 + 1) % P₁.length) 0)).2 = c.2 := by
          have : s * ((projXY (P₁.getD ((m + 1 + 1) % P₁.length) 0)).2 - c.2) = 0 := by linarith
          rcases mul_eq_zero.1 this with h0 | h0
          · exact False.elim (hs_ne h0)
          · linarith
        exact Prod.ext hp1 hp2
      · have hBg : IsNonIncBgEdgeIdx polys₁ i m c₀ k₀ := ⟨hc₀, hk₀, hprev, hne_im, hnext⟩
        exact Set.disjoint_left.1 (hOtherBgDisj c₀ k₀ hBg hne_in hne_out) hz_seg hz_T2D
  
  have hUnpackCr : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
      edgePairCrossingOpt polys cU kU cO kO = some cr →
      let PU := polys.getD cU []
      let PO := polys.getD cO []
      let p1 := PU.getD kU 0
      let p2 := PU.getD ((kU + 1) % PU.length) 0
      let q1 := PO.getD kO 0
      let q2 := PO.getD ((kO + 1) % PO.length) 0
      let a1 := projXY p1; let a2 := projXY p2
      let b1 := projXY q1; let b2 := projXY q2
      cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO ∧ cr.kO = kO ∧
      0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
      cr.du = (a2.1 - a1.1, a2.2 - a1.2) ∧
      cr.doVec = (b2.1 - b1.1, b2.2 - b1.2) ∧
      det2D cr.du cr.doVec ≠ 0 ∧
      cr.pt = (1 - cr.sU) • a1 + cr.sU • a2 ∧
      cr.pt = (1 - cr.sO) • b1 + cr.sO • b2 ∧
      (1 - cr.sU) * projZ p1 + cr.sU * projZ p2 < (1 - cr.sO) * projZ q1 + cr.sO * projZ q2 := by
    intro polys cU kU cO kO cr hopt
    dsimp only [edgePairCrossingOpt] at hopt
    set PU := polys.getD cU []
    set PO := polys.getD cO []
    set p1 := PU.getD kU 0
    set p2 := PU.getD ((kU + 1) % PU.length) 0
    set q1 := PO.getD kO 0
    set q2 := PO.getD ((kO + 1) % PO.length) 0
    set a1 := projXY p1; set a2 := projXY p2
    set b1 := projXY q1; set b2 := projXY q2
    set det := (a2.1 - a1.1) * (b2.2 - b1.2) - (a2.2 - a1.2) * (b2.1 - b1.1)
    by_cases hdet0 : @decide (det = 0) (Classical.propDecidable _) = true
    · rw [if_pos hdet0] at hopt; cases hopt
    · rw [if_neg hdet0] at hopt
      have hdet_ne : det ≠ 0 := by
        intro h0; exact hdet0 (decide_eq_true h0)
      by_cases hcond : @decide
          (0 < ((b1.1 - a1.1) * (b2.2 - b1.2) - (b1.2 - a1.2) * (b2.1 - b1.1)) / det ∧
           ((b1.1 - a1.1) * (b2.2 - b1.2) - (b1.2 - a1.2) * (b2.1 - b1.1)) / det < 1 ∧
           0 < ((b1.1 - a1.1) * (a2.2 - a1.2) - (b1.2 - a1.2) * (a2.1 - a1.1)) / det ∧
           ((b1.1 - a1.1) * (a2.2 - a1.2) - (b1.2 - a1.2) * (a2.1 - a1.1)) / det < 1 ∧
           projZ p1 + (((b1.1 - a1.1) * (b2.2 - b1.2) - (b1.2 - a1.2) * (b2.1 - b1.1)) / det) *
             (projZ p2 - projZ p1) <
           projZ q1 + (((b1.1 - a1.1) * (a2.2 - a1.2) - (b1.2 - a1.2) * (a2.1 - a1.1)) / det) *
             (projZ q2 - projZ q1))
          (Classical.propDecidable _) = true
      · rw [if_pos hcond] at hopt
        injection hopt with hcr; subst hcr
        obtain ⟨hs0, hs1, ht0, ht1, hz⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hcond
        refine ⟨rfl, rfl, rfl, rfl, hs0, hs1, ht0, ht1, rfl, rfl, hdet_ne, ?_, ?_, ?_⟩
        · ext <;> {
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          }
        · ext <;> {
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            field_simp [hdet_ne]
            dsimp only [det]; ring
          }
        · dsimp only; linarith
      · rw [if_neg hcond] at hopt; cases hopt
  
  set crs₁ := rawPolyCrossings polys₁
  set crs₂ := rawPolyCrossings polys₂
  set n := crs₁.length
  have hCrCornerNoCross : ∀ (s₁ s₂ : ℝ),
      0 < s₁ → s₁ < 1 → 0 < s₂ → s₂ < 1 →
      (1 - s₁) • p_in + s₁ • v = (1 - s₂) • v + s₂ • p_out →
      det2D (v.1 - p_in.1, v.2 - p_in.2) (p_out.1 - v.1, p_out.2 - v.2) = 0 := by
    intro s₁ s₂ _hs₁0 hs₁1 _hs₂0 _hs₂1 hpt
    have h1 := congrArg Prod.fst hpt
    have h2 := congrArg Prod.snd hpt
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    have h1s : 1 - s₁ ≠ 0 := by linarith
    have hmul : (1 - s₁) * det2D (v.1 - p_in.1, v.2 - p_in.2) (p_out.1 - v.1, p_out.2 - v.2) = 0 := by
      have eq1 : (1 - s₁) * (v.1 - p_in.1) = -s₂ * (p_out.1 - v.1) := by linarith
      have eq2 : (1 - s₁) * (v.2 - p_in.2) = -s₂ * (p_out.2 - v.2) := by linarith
      calc
        (1 - s₁) * det2D (v.1 - p_in.1, v.2 - p_in.2) (p_out.1 - v.1, p_out.2 - v.2)
            = ((1 - s₁) * (v.1 - p_in.1)) * (p_out.2 - v.2) -
              ((1 - s₁) * (v.2 - p_in.2)) * (p_out.1 - v.1) := by dsimp only [det2D]; ring
        _ = 0 := by rw [eq1, eq2]; ring
    exact (mul_eq_zero.1 hmul).resolve_left h1s
  have hPolys1Avoid : ∀ cr₁ ∈ crs₁, cr₁.pt ∉ T2D := by
    intro cr₁ hcr₁ hpt_T2D
    obtain ⟨hcU, hkU, hcO, hkO, hsU0, hsU1, hsO0, hsO1, hdet_raw, hopt⟩ := hCat₁.2.1 cr₁ hcr₁
    obtain ⟨_, _, _, _, _, _, _, _, hdu, hdo, hdet, hptU, hptO, _⟩ :=
      hUnpackCr polys₁ cr₁.cU cr₁.kU cr₁.cO cr₁.kO cr₁ hopt
    have hU_cand : (cr₁.cU, cr₁.kU) = (i.val, m) ∨
        (cr₁.cU, cr₁.kU) = (c_v, k_in) ∨ (cr₁.cU, cr₁.kU) = (c_v, k_v) := by
      by_contra hnot; push_neg at hnot
      exact hOtherEdgesAvoidInt cr₁.cU cr₁.kU hcU hkU hnot.1 hnot.2.1 hnot.2.2
        cr₁.sU hsU0 hsU1 (hptU ▸ hpt_T2D)
    have hO_cand : (cr₁.cO, cr₁.kO) = (i.val, m) ∨
        (cr₁.cO, cr₁.kO) = (c_v, k_in) ∨ (cr₁.cO, cr₁.kO) = (c_v, k_v) := by
      by_contra hnot; push_neg at hnot
      exact hOtherEdgesAvoidInt cr₁.cO cr₁.kO hcO hkO hnot.1 hnot.2.1 hnot.2.2
        cr₁.sO hsO0 hsO1 (hptO ▸ hpt_T2D)
    have hsegU : cr₁.pt ∈ polyEdgeSeg2D polys₁ cr₁.cU cr₁.kU := by
      rw [hptU]; dsimp only [polyEdgeSeg2D]; rw [segment_eq_image]
      exact ⟨cr₁.sU, ⟨le_of_lt hsU0, le_of_lt hsU1⟩, rfl⟩
    have hsegO : cr₁.pt ∈ polyEdgeSeg2D polys₁ cr₁.cO cr₁.kO := by
      rw [hptO]; dsimp only [polyEdgeSeg2D]; rw [segment_eq_image]
      exact ⟨cr₁.sO, ⟨le_of_lt hsO0, le_of_lt hsO1⟩, rfl⟩
    have hne_pair : (cr₁.cU, cr₁.kU) ≠ (cr₁.cO, cr₁.kO) := by
      intro heq; injection heq with h1 h2
      apply hdet; rw [hdu, hdo, h1, h2]; dsimp only [det2D]; ring
    rcases hU_cand with hU | hU | hU <;> rcases hO_cand with hO | hO | hO
    · exact hne_pair (hU.trans hO.symm)
    · injection hU with hU1 hU2; injection hO with hO1 hO2
      rw [hU1, hU2, hSeg_im] at hsegU; rw [hO1, hO2, hSeg_in_eq] at hsegO
      exact Set.disjoint_left.1 hDisj_in_ac hsegO hsegU
    · injection hU with hU1 hU2; injection hO with hO1 hO2
      rw [hU1, hU2, hSeg_im] at hsegU; rw [hO1, hO2, hSeg_out_eq] at hsegO
      exact Set.disjoint_left.1 hDisj_out_ac hsegO hsegU
    · injection hU with hU1 hU2; injection hO with hO1 hO2
      rw [hU1, hU2, hSeg_in_eq] at hsegU; rw [hO1, hO2, hSeg_im] at hsegO
      exact Set.disjoint_left.1 hDisj_in_ac hsegU hsegO
    · exact hne_pair (hU.trans hO.symm)
    · injection hU with hU1 hU2; injection hO with hO1 hO2
      have hp1 : cr₁.pt = (1 - cr₁.sU) • p_in + cr₁.sU • v := by
        dsimp only [p_in, v, Q_in, V, Pv, N₁] at hptU ⊢
        rw [hU1, hU2, hk_in_succ] at hptU; exact hptU
      have hp2 : cr₁.pt = (1 - cr₁.sO) • v + cr₁.sO • p_out := by
        dsimp only [v, p_out, V, Q_out, k_next, Pv, N₁] at hptO ⊢
        rw [hO1, hO2] at hptO; exact hptO
      have hdu' : cr₁.du = (v.1 - p_in.1, v.2 - p_in.2) := by
        dsimp only [p_in, v, Q_in, V, Pv, N₁] at hdu ⊢
        rw [hU1, hU2, hk_in_succ] at hdu; exact hdu
      have hdo' : cr₁.doVec = (p_out.1 - v.1, p_out.2 - v.2) := by
        dsimp only [v, p_out, V, Q_out, k_next, Pv, N₁] at hdo ⊢
        rw [hO1, hO2] at hdo; exact hdo
      apply hdet; rw [hdu', hdo']
      exact hCrCornerNoCross cr₁.sU cr₁.sO hsU0 hsU1 hsO0 hsO1 (hp1.symm.trans hp2)
    · injection hU with hU1 hU2; injection hO with hO1 hO2
      rw [hU1, hU2, hSeg_out_eq] at hsegU; rw [hO1, hO2, hSeg_im] at hsegO
      exact Set.disjoint_left.1 hDisj_out_ac hsegU hsegO
    · injection hU with hU1 hU2; injection hO with hO1 hO2
      have hp1 : cr₁.pt = (1 - cr₁.sU) • v + cr₁.sU • p_out := by
        dsimp only [v, p_out, V, Q_out, k_next, Pv, N₁] at hptU ⊢
        rw [hU1, hU2] at hptU; exact hptU
      have hp2 : cr₁.pt = (1 - cr₁.sO) • p_in + cr₁.sO • v := by
        dsimp only [p_in, v, Q_in, V, Pv, N₁] at hptO ⊢
        rw [hO1, hO2, hk_in_succ] at hptO; exact hptO
      have hdu' : cr₁.du = (p_out.1 - v.1, p_out.2 - v.2) := by
        dsimp only [v, p_out, V, Q_out, k_next, Pv, N₁] at hdu ⊢
        rw [hU1, hU2] at hdu; exact hdu
      have hdo' : cr₁.doVec = (v.1 - p_in.1, v.2 - p_in.2) := by
        dsimp only [p_in, v, Q_in, V, Pv, N₁] at hdo ⊢
        rw [hO1, hO2, hk_in_succ] at hdo; exact hdo
      have h0 := hCrCornerNoCross cr₁.sO cr₁.sU hsO0 hsO1 hsU0 hsU1 (hp2.symm.trans hp1)
      apply hdet; rw [hdu', hdo']
      have : det2D (p_out.1 - v.1, p_out.2 - v.2) (v.1 - p_in.1, v.2 - p_in.2) =
          -det2D (v.1 - p_in.1, v.2 - p_in.2) (p_out.1 - v.1, p_out.2 - v.2) := by
        dsimp only [det2D]; ring
      rw [this, h0, neg_zero]
    · exact hne_pair (hU.trans hO.symm)
  
  have hExtBound_in : ∀ cr₁ ∈ crs₁,
      ((cr₁.cU, cr₁.kU) = (c_v, k_in) → cr₁.sU < s_in) ∧
      ((cr₁.cO, cr₁.kO) = (c_v, k_in) → cr₁.sO < s_in) := by
    intro cr₁ hcr₁
    have hout := hPolys1Avoid cr₁ hcr₁
    obtain ⟨_, _, _, _, hsU0, hsU1, hsO0, hsO1, _, hopt⟩ := hCat₁.2.1 cr₁ hcr₁
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hptU, hptO, _⟩ :=
      hUnpackCr polys₁ cr₁.cU cr₁.kU cr₁.cO cr₁.kO cr₁ hopt
    constructor
    · intro hU; injection hU with h1 h2
      by_contra hge; push_neg at hge
      have hpt : cr₁.pt = (1 - cr₁.sU) • p_in + cr₁.sU • v := by
        dsimp only [p_in, v, Q_in, V, Pv, N₁] at hptU ⊢
        rw [h1, h2, hk_in_succ] at hptU; exact hptU
      exact hout (hpt ▸ (hSeg_in_T2D cr₁.sU (le_of_lt hsU0) (le_of_lt hsU1)).2 hge)
    · intro hO; injection hO with h1 h2
      by_contra hge; push_neg at hge
      have hpt : cr₁.pt = (1 - cr₁.sO) • p_in + cr₁.sO • v := by
        dsimp only [p_in, v, Q_in, V, Pv, N₁] at hptO ⊢
        rw [h1, h2, hk_in_succ] at hptO; exact hptO
      exact hout (hpt ▸ (hSeg_in_T2D cr₁.sO (le_of_lt hsO0) (le_of_lt hsO1)).2 hge)
  have hExtBound_out : ∀ cr₁ ∈ crs₁,
      ((cr₁.cU, cr₁.kU) = (c_v, k_v) → s_out < cr₁.sU) ∧
      ((cr₁.cO, cr₁.kO) = (c_v, k_v) → s_out < cr₁.sO) := by
    intro cr₁ hcr₁
    have hout := hPolys1Avoid cr₁ hcr₁
    obtain ⟨_, _, _, _, hsU0, hsU1, hsO0, hsO1, _, hopt⟩ := hCat₁.2.1 cr₁ hcr₁
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hptU, hptO, _⟩ :=
      hUnpackCr polys₁ cr₁.cU cr₁.kU cr₁.cO cr₁.kO cr₁ hopt
    constructor
    · intro hU; injection hU with h1 h2
      by_contra hle; push_neg at hle
      have hpt : cr₁.pt = (1 - cr₁.sU) • v + cr₁.sU • p_out := by
        dsimp only [v, p_out, V, Q_out, k_next, Pv, N₁] at hptU ⊢
        rw [h1, h2] at hptU; exact hptU
      exact hout (hpt ▸ (hRay_out_T2D cr₁.sU (le_of_lt hsU0) (le_of_lt hsU1)).2 hle)
    · intro hO; injection hO with h1 h2
      by_contra hle; push_neg at hle
      have hpt : cr₁.pt = (1 - cr₁.sO) • v + cr₁.sO • p_out := by
        dsimp only [v, p_out, V, Q_out, k_next, Pv, N₁] at hptO ⊢
        rw [h1, h2] at hptO; exact hptO
      exact hout (hpt ▸ (hRay_out_T2D cr₁.sO (le_of_lt hsO0) (le_of_lt hsO1)).2 hle)
  
  have hProjXY_aff : ∀ (X₁ X₂ : R3) (u w : ℝ),
      projXY (u • X₁ + w • X₂) = u • projXY X₁ + w • projXY X₂ := by
    intro X₁ X₂ u w; ext <;> simp [projXY]
  have hProjZ_aff : ∀ (X₁ X₂ : R3) (u w : ℝ),
      projZ (u • X₁ + w • X₂) = u * projZ X₁ + w * projZ X₂ := by
    intro X₁ X₂ u w; simp [projZ]
  have hGap_aff : ∀ (X₁ X₂ : R3) (u w : ℝ), u + w = 1 →
      r2TriHeightGap A B C (u • X₁ + w • X₂) =
        u * r2TriHeightGap A B C X₁ + w * r2TriHeightGap A B C X₂ := by
    intro X₁ X₂ u w huw
    dsimp only [r2TriHeightGap]
    change projZ (u • X₁ + w • X₂) -
        ((r2TriBary a b c (projXY (u • X₁ + w • X₂))).1 * projZ A +
         (r2TriBary a b c (projXY (u • X₁ + w • X₂))).2.1 * projZ B +
         (r2TriBary a b c (projXY (u • X₁ + w • X₂))).2.2 * projZ C) = _
    rw [hProjXY_aff, hProjZ_aff, hBaryAff _ _ u w huw]
    ring
  have hGapZeroHull : ∀ X : R3, projXY X ∈ T2D → r2TriHeightGap A B C X = 0 →
      X ∈ convexHull ℝ ({A, B, C} : Set R3) := by
    intro X hX_T2D hX_gap
    obtain ⟨hw1, hw2, hw3⟩ := (hT2D_iff (projXY X)).1 hX_T2D
    set w := r2TriBary a b c (projXY X)
    have hY_mem : w.1 • A + w.2.1 • B + w.2.2 • C ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      hHullComb A B C w.1 w.2.1 w.2.2 hw1 hw2 hw3 (hBarySum (projXY X))
    have hXY : X = w.1 • A + w.2.1 • B + w.2.2 • C := by
      have hrec := hBaryRecon (projXY X)
      have h0 := congrArg Prod.fst hrec
      have h1 := congrArg Prod.snd hrec
      dsimp only [r2TriHeightGap] at hX_gap
      change projZ X - (w.1 * projZ A + w.2.1 * projZ B + w.2.2 * projZ C) = 0 at hX_gap
      ext j; fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        simp only [projXY, a, b, c, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h0
        exact h0.symm
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        simp only [projXY, a, b, c, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h1
        exact h1.symm
      · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        simp only [projZ] at hX_gap
        linarith
    exact hXY ▸ hY_mem
  have hSubsegGapPos : ∀ (S_end : Set R3) (X₁ X₂ : R3),
      Convex ℝ S_end →
      Disjoint S_end (convexHull ℝ ({A, B, C} : Set R3)) →
      X₁ ∈ S_end → X₂ ∈ S_end →
      projXY X₁ ∈ T2D → projXY X₂ ∈ T2D →
      0 < r2TriHeightGap A B C X₁ * r2TriHeightGap A B C X₂ := by
    intro S_end X₁ X₂ hConvS hDisjS hX₁S hX₂S hX₁T hX₂T
    have hNoZero : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        (1 - θ) * r2TriHeightGap A B C X₁ + θ * r2TriHeightGap A B C X₂ ≠ 0 := by
      intro θ hθ0 hθ1 hzero
      set Z := (1 - θ) • X₁ + θ • X₂
      have hZS : Z ∈ S_end := hConvS hX₁S hX₂S (by linarith) hθ0 (by ring)
      have hZT : projXY Z ∈ T2D := by
        rw [hProjXY_aff]
        exact convex_convexHull ℝ _ hX₁T hX₂T (by linarith) hθ0 (by ring)
      have hZgap : r2TriHeightGap A B C Z = 0 := by
        rw [hGap_aff X₁ X₂ (1 - θ) θ (by ring)]; exact hzero
      exact Set.disjoint_left.1 hDisjS hZS (hGapZeroHull Z hZT hZgap)
    have h1_ne : r2TriHeightGap A B C X₁ ≠ 0 := by
      have := hNoZero 0 (le_refl 0) zero_le_one; simpa using this
    have h2_ne : r2TriHeightGap A B C X₂ ≠ 0 := by
      have := hNoZero 1 zero_le_one (le_refl 1); simpa using this
    by_contra hle; push_neg at hle
    have hlt : r2TriHeightGap A B C X₁ * r2TriHeightGap A B C X₂ < 0 :=
      lt_of_le_of_ne hle (mul_ne_zero h1_ne h2_ne)
    set g₁ := r2TriHeightGap A B C X₁
    set g₂ := r2TriHeightGap A B C X₂
    have hdiff_ne : g₁ - g₂ ≠ 0 := by
      intro heq; have : g₁ = g₂ := sub_eq_zero.1 heq
      rw [this] at hlt; nlinarith [sq_nonneg g₂]
    set θ_star := g₁ / (g₁ - g₂)
    have hθ0 : 0 ≤ θ_star := by
      rcases mul_neg_iff.1 hlt with ⟨hg₁, hg₂⟩ | ⟨hg₁, hg₂⟩
      · exact div_nonneg (le_of_lt hg₁) (by linarith)
      · exact div_nonneg_of_nonpos (le_of_lt hg₁) (by linarith)
    have hθ1 : θ_star ≤ 1 := by
      rcases mul_neg_iff.1 hlt with ⟨hg₁, hg₂⟩ | ⟨hg₁, hg₂⟩
      · have hpos : 0 < g₁ - g₂ := by linarith
        rw [div_le_one hpos]; linarith
      · have hneg : g₁ - g₂ < 0 := by linarith
        rw [div_le_one_of_neg hneg]; linarith
    apply hNoZero θ_star hθ0 hθ1
    change (1 - g₁ / (g₁ - g₂)) * g₁ + (g₁ / (g₁ - g₂)) * g₂ = 0
    field_simp [hdiff_ne]; ring
  
  set X_in : R3 := (1 - s_in) • Q_in + s_in • V
  set A_in : R3 := if inIsAB then A else B
  set B_in : R3 := if inIsAB then B else C
  set Y_in : R3 := (1 - t_in) • A_in + t_in • B_in
  set X_out : R3 := (1 - s_out) • V + s_out • Q_out
  set A_out : R3 := if outIsAB then A else B
  set B_out : R3 := if outIsAB then B else C
  set Y_out : R3 := (1 - t_out) • A_out + t_out • B_out
  have hXY_in : projXY X_in = q_in := by
    rw [hProjXY_aff]; exact hq_in_seg
  have hXY_Y_in : projXY Y_in = q_in := by
    dsimp only [Y_in, A_in, B_in, q_in]
    rw [hProjXY_aff]; split_ifs <;> rfl
  have hXY_out : projXY X_out = q_out := by
    rw [hProjXY_aff]; exact hq_out_ray
  have hXY_Y_out : projXY Y_out = q_out := by
    dsimp only [Y_out, A_out, B_out, q_out]
    rw [hProjXY_aff]; split_ifs <;> rfl
  have hGap_Y_zero : ∀ (isAB_flag : Bool) (t : ℝ),
      r2TriHeightGap A B C ((1 - t) • (if isAB_flag then A else B) + t • (if isAB_flag then B else C)) = 0 := by
    intro isAB_flag t
    cases isAB_flag
    · dsimp only [Bool.false_eq_true, ↓reduceIte, r2TriHeightGap]
      rw [hProjXY_aff, hProjZ_aff]
      change (1 - t) * projZ B + t * projZ C -
        ((r2TriBary a b c ((1 - t) • b + t • c)).1 * projZ A +
         (r2TriBary a b c ((1 - t) • b + t • c)).2.1 * projZ B +
         (r2TriBary a b c ((1 - t) • b + t • c)).2.2 * projZ C) = 0
      rw [hBaryUniq _ 0 (1 - t) t (by ring) (by simp)]; ring
    · dsimp only [↓reduceIte, r2TriHeightGap]
      rw [hProjXY_aff, hProjZ_aff]
      change (1 - t) * projZ A + t * projZ B -
        ((r2TriBary a b c ((1 - t) • a + t • b)).1 * projZ A +
         (r2TriBary a b c ((1 - t) • a + t • b)).2.1 * projZ B +
         (r2TriBary a b c ((1 - t) • a + t • b)).2.2 * projZ C) = 0
      rw [hBaryUniq _ (1 - t) t 0 (by ring) (by simp)]; ring
  have hGap_Xin_eq : r2TriHeightGap A B C X_in = projZ X_in - projZ Y_in := by
    have hY0 : r2TriHeightGap A B C Y_in = 0 := hGap_Y_zero inIsAB t_in
    dsimp only [r2TriHeightGap] at hY0 ⊢
    rw [hXY_in, hXY_Y_in] at *
    linarith
  have hGap_Xout_eq : r2TriHeightGap A B C X_out = projZ X_out - projZ Y_out := by
    have hY0 : r2TriHeightGap A B C Y_out = 0 := hGap_Y_zero outIsAB t_out
    dsimp only [r2TriHeightGap] at hY0 ⊢
    rw [hXY_out, hXY_Y_out] at *
    linarith
  have hXin_seg3D : X_in ∈ segment ℝ Q_in V := by
    rw [segment_eq_image]; exact ⟨s_in, ⟨le_of_lt hs_in_pos, le_of_lt hs_in_lt1⟩, rfl⟩
  have hXout_seg3D : X_out ∈ segment ℝ V Q_out := by
    rw [segment_eq_image]; exact ⟨s_out, ⟨le_of_lt hs_out_pos, le_of_lt hs_out_lt1⟩, rfl⟩
  have hDisj3D_in : Disjoint (segment ℝ Q_in V) (convexHull ℝ ({A, B, C} : Set R3)) := by
    have h := hBg3DDisj c_v k_in hBg_in
    dsimp only [Q_in, V, Pv, N₁] at h ⊢
    rw [hk_in_succ] at h; exact h
  have hDisj3D_out : Disjoint (segment ℝ V Q_out) (convexHull ℝ ({A, B, C} : Set R3)) := by
    exact hBg3DDisj c_v k_v hBg_out
  have hv_T2D : v ∈ T2D := hv_int.1
  have hXin_T2D : projXY X_in ∈ T2D := by
    rw [hProjXY_aff]; exact (hSeg_in_T2D s_in (le_of_lt hs_in_pos) (le_of_lt hs_in_lt1)).2 (le_refl s_in)
  have hXout_T2D : projXY X_out ∈ T2D := by
    rw [hProjXY_aff]; exact (hRay_out_T2D s_out (le_of_lt hs_out_pos) (le_of_lt hs_out_lt1)).2 (le_refl s_out)
  have hGap_in_pos : 0 < r2TriHeightGap A B C X_in * r2TriHeightGap A B C V :=
    hSubsegGapPos (segment ℝ Q_in V) X_in V (convex_segment Q_in V) hDisj3D_in
      hXin_seg3D (right_mem_segment ℝ Q_in V) hXin_T2D hv_T2D
  have hGap_out_pos : 0 < r2TriHeightGap A B C V * r2TriHeightGap A B C X_out :=
    hSubsegGapPos (segment ℝ V Q_out) V X_out (convex_segment V Q_out) hDisj3D_out
      (left_mem_segment ℝ V Q_out) hXout_seg3D hv_T2D hXout_T2D
  have hGapV_ne : r2TriHeightGap A B C V ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hGap_in_pos; exact lt_irrefl 0 hGap_in_pos
  set corOver : Bool := @decide (0 < r2TriHeightGap A B C V) (Classical.propDecidable _)
  
  set P₂ := polys₂.getD i.val []
  have hi₂_lt : i.val < polys₂.length := hlen₁₂ ▸ i.isLt
  have hP₂_get : P₂ = L₁ ++ [A, B, C] ++ L₂ := by
    dsimp only [P₂]; rw [hGetD polys₂ i.val hi₂_lt []]; exact hP₂_eq
  have hP₂_len : P₂.length = m + 3 + L₂.length := by
    rw [hP₂_get]; simp [m]; omega
  have hP₂_m : P₂.getD m 0 = A := by
    have hlt : m < P₂.length := by omega
    rw [hGetD P₂ m hlt 0]; simp only [hP₂_get, List.append_assoc]
    rw [List.getElem_append_right (by omega)]; simp [m]
  have hP₂_m1 : P₂.getD (m + 1) 0 = B := by
    have hlt : m + 1 < P₂.length := by omega
    rw [hGetD P₂ (m + 1) hlt 0]; simp only [hP₂_get, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    have hsub : m + 1 - L₁.length = 1 := by dsimp only [m]; omega
    simp [hsub]
  have hP₂_m2 : P₂.getD (m + 2) 0 = C := by
    have hlt : m + 2 < P₂.length := by omega
    rw [hGetD P₂ (m + 2) hlt 0]; simp only [hP₂_get, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    have hsub : m + 2 - L₁.length = 2 := by dsimp only [m]; omega
    simp [hsub]
  set k_tri_in : ℕ := if inIsAB then m else m + 1
  set k_tri_out : ℕ := if outIsAB then m else m + 1
  set k_in' : ℕ := shiftTriEdge i.val m c_v k_in
  set k_v' : ℕ := shiftTriEdge i.val m c_v k_v
  have hk_tri_in_lt : k_tri_in < P₂.length := by dsimp only [k_tri_in]; split_ifs <;> omega
  have hk_tri_out_lt : k_tri_out < P₂.length := by dsimp only [k_tri_out]; split_ifs <;> omega
  have hTri_in_ends :
      P₂.getD k_tri_in 0 = A_in ∧ P₂.getD ((k_tri_in + 1) % P₂.length) 0 = B_in := by
    dsimp only [k_tri_in, A_in, B_in]
    cases inIsAB
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨hP₂_m1, hP₂_m2⟩
    · simp only [↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨hP₂_m, hP₂_m1⟩
  have hTri_out_ends :
      P₂.getD k_tri_out 0 = A_out ∧ P₂.getD ((k_tri_out + 1) % P₂.length) 0 = B_out := by
    dsimp only [k_tri_out, A_out, B_out]
    cases outIsAB
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨hP₂_m1, hP₂_m2⟩
    · simp only [↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨hP₂_m, hP₂_m1⟩
  obtain ⟨hk_in'_lt, hCor_in_v0, hCor_in_v1, hSeg2_in_eq⟩ :=
    hEdgeFwd c_v hc_v k_in hk_in_lt hBg_in.2.2.2.1
  obtain ⟨hk_v'_lt, hCor_out_v0, hCor_out_v1, hSeg2_out_eq⟩ :=
    hEdgeFwd c_v hc_v k_v hk_v hBg_out.2.2.2.1
  set Pv₂ := polys₂.getD c_v []
  have hcv₂_lt : c_v < polys₂.length := hlen₁₂ ▸ hc_v
  have hCor_in_ends :
      Pv₂.getD k_in' 0 = Q_in ∧ Pv₂.getD ((k_in' + 1) % Pv₂.length) 0 = V := by
    refine ⟨hCor_in_v0, ?_⟩
    rw [hCor_in_v1]; dsimp only [V, Pv, N₁]; rw [hk_in_succ]
  have hCor_out_ends :
      Pv₂.getD k_v' 0 = V ∧ Pv₂.getD ((k_v' + 1) % Pv₂.length) 0 = Q_out :=
    ⟨hCor_out_v0, hCor_out_v1⟩
  
  have hEvalCr : ∀ (cU kU cO kO : ℕ) (s t : ℝ),
      let PU := polys₂.getD cU []
      let PO := polys₂.getD cO []
      let p1 := PU.getD kU 0; let p2 := PU.getD ((kU + 1) % PU.length) 0
      let q1 := PO.getD kO 0; let q2 := PO.getD ((kO + 1) % PO.length) 0
      let a1 := projXY p1; let a2 := projXY p2
      let b1 := projXY q1; let b2 := projXY q2
      0 < s → s < 1 → 0 < t → t < 1 →
      det2D (a2.1 - a1.1, a2.2 - a1.2) (b2.1 - b1.1, b2.2 - b1.2) ≠ 0 →
      (1 - s) • a1 + s • a2 = (1 - t) • b1 + t • b2 →
      (1 - s) * projZ p1 + s * projZ p2 < (1 - t) * projZ q1 + t * projZ q2 →
      ∃ cr : RawPolyCrossing,
        edgePairCrossingOpt polys₂ cU kU cO kO = some cr ∧
        cr.cU = cU ∧ cr.kU = kU ∧ cr.sU = s ∧
        cr.cO = cO ∧ cr.kO = kO ∧ cr.sO = t ∧
        cr.pt = (1 - s) • a1 + s • a2 ∧
        cr.isPos = @decide (0 < det2D (b2.1 - b1.1, b2.2 - b1.2) (a2.1 - a1.1, a2.2 - a1.2))
          (Classical.propDecidable _) := by
    intro cU kU cO kO s t PU PO p1 p2 q1 q2 a1 a2 b1 b2 hs0 hs1 ht0 ht1 hdet hpt hz
    dsimp only [edgePairCrossingOpt]
    set det := (a2.1 - a1.1) * (b2.2 - b1.2) - (a2.2 - a1.2) * (b2.1 - b1.1)
    have hdet' : det ≠ 0 := hdet
    have hdec0 : @decide (det = 0) (Classical.propDecidable _) = false :=
      decide_eq_false hdet'
    have hpt1 := congrArg Prod.fst hpt
    have hpt2 := congrArg Prod.snd hpt
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hpt1 hpt2
    have hba1 : b1.1 - a1.1 = s * (a2.1 - a1.1) - t * (b2.1 - b1.1) := by linarith
    have hba2 : b1.2 - a1.2 = s * (a2.2 - a1.2) - t * (b2.2 - b1.2) := by linarith
    have hs_eq : ((b1.1 - a1.1) * (b2.2 - b1.2) - (b1.2 - a1.2) * (b2.1 - b1.1)) / det = s := by
      rw [hba1, hba2]; field_simp [hdet']; dsimp only [det]; ring
    have ht_eq : ((b1.1 - a1.1) * (a2.2 - a1.2) - (b1.2 - a1.2) * (a2.1 - a1.1)) / det = t := by
      rw [hba1, hba2]; field_simp [hdet']; dsimp only [det]; ring
    have hz_lt : projZ p1 + s * (projZ p2 - projZ p1) < projZ q1 + t * (projZ q2 - projZ q1) := by
      linarith
    rw [if_neg (by rw [hdec0]; decide)]
    rw [hs_eq, ht_eq]
    have hcond_true : @decide (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
        projZ p1 + s * (projZ p2 - projZ p1) < projZ q1 + t * (projZ q2 - projZ q1))
        (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) ⟨hs0, hs1, ht0, ht1, hz_lt⟩
    rw [if_pos hcond_true]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    ext <;> {
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    }
  
  set cO : ℕ := if corOver then c_v else i.val
  set cU : ℕ := if corOver then i.val else c_v
  have hcO_lt : cO < polys₁.length := by dsimp only [cO]; split_ifs; exact hc_v; exact i.isLt
  have hcU_lt : cU < polys₁.length := by dsimp only [cU]; split_ifs; exact i.isLt; exact hc_v
  have hAB_vec_in : (projXY B_in).1 - (projXY A_in).1 = d_tri_in.1 ∧
      (projXY B_in).2 - (projXY A_in).2 = d_tri_in.2 := by
    dsimp only [A_in, B_in, d_tri_in, a, b, c]; cases inIsAB <;> simp
  have hAB_vec_out : (projXY B_out).1 - (projXY A_out).1 = d_tri_out.1 ∧
      (projXY B_out).2 - (projXY A_out).2 = d_tri_out.2 := by
    dsimp only [A_out, B_out, d_tri_out, a, b, c]; cases outIsAB <;> simp
  have hLocalCrossingsExist :
      ∃ cr_in cr_out : RawPolyCrossing,
        cr_in ∈ crs₂ ∧ cr_out ∈ crs₂ ∧
        cr_in.pt = q_in ∧ cr_out.pt = q_out ∧
        cr_in.cU = cU ∧ cr_in.cO = cO ∧
        cr_out.cU = cU ∧ cr_out.cO = cO ∧
        cr_in.kU = (if corOver then k_tri_in else k_in') ∧
        cr_in.sU = (if corOver then t_in else s_in) ∧
        cr_in.kO = (if corOver then k_in' else k_tri_in) ∧
        cr_in.sO = (if corOver then s_in else t_in) ∧
        cr_out.kU = (if corOver then k_tri_out else k_v') ∧
        cr_out.sU = (if corOver then t_out else s_out) ∧
        cr_out.kO = (if corOver then k_v' else k_tri_out) ∧
        cr_out.sO = (if corOver then s_out else t_out) ∧
        cr_in.isPos = !cr_out.isPos := by
    by_cases hCO : corOver = true
    · have hGapV_pos : 0 < r2TriHeightGap A B C V := of_decide_eq_true hCO
      have hGapXin_pos : 0 < r2TriHeightGap A B C X_in := by nlinarith [hGap_in_pos]
      have hGapXout_pos : 0 < r2TriHeightGap A B C X_out := by nlinarith [hGap_out_pos]
      have hz_in : (1 - t_in) * projZ A_in + t_in * projZ B_in <
          (1 - s_in) * projZ Q_in + s_in * projZ V := by
        have h1 : projZ Y_in < projZ X_in := by linarith [hGap_Xin_eq]
        simpa [X_in, Y_in, hProjZ_aff] using h1
      have hz_out : (1 - t_out) * projZ A_out + t_out * projZ B_out <
          (1 - s_out) * projZ V + s_out * projZ Q_out := by
        have h1 : projZ Y_out < projZ X_out := by linarith [hGap_Xout_eq]
        simpa [X_out, Y_out, hProjZ_aff] using h1
      have hEval_in := hEvalCr i.val k_tri_in c_v k_in' t_in s_in
        ht_in_pos ht_in_lt1 hs_in_pos hs_in_lt1
        (by
          change det2D ((projXY (P₂.getD ((k_tri_in + 1) % P₂.length) 0)).1 - (projXY (P₂.getD k_tri_in 0)).1,
                        (projXY (P₂.getD ((k_tri_in + 1) % P₂.length) 0)).2 - (projXY (P₂.getD k_tri_in 0)).2)
                       ((projXY (Pv₂.getD ((k_in' + 1) % Pv₂.length) 0)).1 - (projXY (Pv₂.getD k_in' 0)).1,
                        (projXY (Pv₂.getD ((k_in' + 1) % Pv₂.length) 0)).2 - (projXY (Pv₂.getD k_in' 0)).2) ≠ 0
          rw [hTri_in_ends.1, hTri_in_ends.2, hCor_in_ends.1, hCor_in_ends.2,
              hAB_vec_in.1, hAB_vec_in.2]
          exact hDet_in_ne)
        (by
          change (1 - t_in) • projXY (P₂.getD k_tri_in 0) + t_in • projXY (P₂.getD ((k_tri_in + 1) % P₂.length) 0) =
                 (1 - s_in) • projXY (Pv₂.getD k_in' 0) + s_in • projXY (Pv₂.getD ((k_in' + 1) % Pv₂.length) 0)
          rw [hTri_in_ends.1, hTri_in_ends.2, hCor_in_ends.1, hCor_in_ends.2,
              ← hProjXY_aff, ← hProjXY_aff]
          exact hXY_Y_in.trans hXY_in.symm)
        (by
          change (1 - t_in) * projZ (P₂.getD k_tri_in 0) + t_in * projZ (P₂.getD ((k_tri_in + 1) % P₂.length) 0) <
                 (1 - s_in) * projZ (Pv₂.getD k_in' 0) + s_in * projZ (Pv₂.getD ((k_in' + 1) % Pv₂.length) 0)
          rw [hTri_in_ends.1, hTri_in_ends.2, hCor_in_ends.1, hCor_in_ends.2]
          exact hz_in)
      have hEval_out := hEvalCr i.val k_tri_out c_v k_v' t_out s_out
        ht_out_pos ht_out_lt1 hs_out_pos hs_out_lt1
        (by
          change det2D ((projXY (P₂.getD ((k_tri_out + 1) % P₂.length) 0)).1 - (projXY (P₂.getD k_tri_out 0)).1,
                        (projXY (P₂.getD ((k_tri_out + 1) % P₂.length) 0)).2 - (projXY (P₂.getD k_tri_out 0)).2)
                       ((projXY (Pv₂.getD ((k_v' + 1) % Pv₂.length) 0)).1 - (projXY (Pv₂.getD k_v' 0)).1,
                        (projXY (Pv₂.getD ((k_v' + 1) % Pv₂.length) 0)).2 - (projXY (Pv₂.getD k_v' 0)).2) ≠ 0
          rw [hTri_out_ends.1, hTri_out_ends.2, hCor_out_ends.1, hCor_out_ends.2,
              hAB_vec_out.1, hAB_vec_out.2]
          exact hDet_out_ne)
        (by
          change (1 - t_out) • projXY (P₂.getD k_tri_out 0) + t_out • projXY (P₂.getD ((k_tri_out + 1) % P₂.length) 0) =
                 (1 - s_out) • projXY (Pv₂.getD k_v' 0) + s_out • projXY (Pv₂.getD ((k_v' + 1) % Pv₂.length) 0)
          rw [hTri_out_ends.1, hTri_out_ends.2, hCor_out_ends.1, hCor_out_ends.2,
              ← hProjXY_aff, ← hProjXY_aff]
          exact hXY_Y_out.trans hXY_out.symm)
        (by
          change (1 - t_out) * projZ (P₂.getD k_tri_out 0) + t_out * projZ (P₂.getD ((k_tri_out + 1) % P₂.length) 0) <
                 (1 - s_out) * projZ (Pv₂.getD k_v' 0) + s_out * projZ (Pv₂.getD ((k_v' + 1) % Pv₂.length) 0)
          rw [hTri_out_ends.1, hTri_out_ends.2, hCor_out_ends.1, hCor_out_ends.2]
          exact hz_out)
      obtain ⟨cr_in, hopt_in, hcU_in, hkU_in, hsU_in, hcO_in, hkO_in, hsO_in, hpt_in, hpos_in⟩ := hEval_in
      obtain ⟨cr_out, hopt_out, hcU_out, hkU_out, hsU_out, hcO_out, hkO_out, hsO_out, hpt_out, hpos_out⟩ := hEval_out
      have hmem_in : cr_in ∈ crs₂ := hCat₂.2.2.1 i.val hi₂_lt k_tri_in hk_tri_in_lt c_v hcv₂_lt k_in' hk_in'_lt cr_in hopt_in
      have hmem_out : cr_out ∈ crs₂ := hCat₂.2.2.1 i.val hi₂_lt k_tri_out hk_tri_out_lt c_v hcv₂_lt k_v' hk_v'_lt cr_out hopt_out
      refine ⟨cr_in, cr_out, hmem_in, hmem_out, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change cr_in.pt = q_in
        rw [hpt_in, hTri_in_ends.1, hTri_in_ends.2, ← hProjXY_aff]; exact hXY_Y_in
      · change cr_out.pt = q_out
        rw [hpt_out, hTri_out_ends.1, hTri_out_ends.2, ← hProjXY_aff]; exact hXY_Y_out
      · simp [hcU_in, cU, hCO]
      · simp [hcO_in, cO, hCO]
      · simp [hcU_out, cU, hCO]
      · simp [hcO_out, cO, hCO]
      · simp [hkU_in, hCO]
      · simp [hsU_in, hCO]
      · simp [hkO_in, hCO]
      · simp [hsO_in, hCO]
      · simp [hkU_out, hCO]
      · simp [hsU_out, hCO]
      · simp [hkO_out, hCO]
      · simp [hsO_out, hCO]
      · rw [hpos_in, hpos_out]
        have hd1 : det2D ((projXY (Pv₂.getD ((k_in' + 1) % Pv₂.length) 0)).1 - (projXY (Pv₂.getD k_in' 0)).1,
                          (projXY (Pv₂.getD ((k_in' + 1) % Pv₂.length) 0)).2 - (projXY (Pv₂.getD k_in' 0)).2)
                         ((projXY (P₂.getD ((k_tri_in + 1) % P₂.length) 0)).1 - (projXY (P₂.getD k_tri_in 0)).1,
                          (projXY (P₂.getD ((k_tri_in + 1) % P₂.length) 0)).2 - (projXY (P₂.getD k_tri_in 0)).2) =
            -det2D d_tri_in (v.1 - p_in.1, v.2 - p_in.2) := by
          rw [hCor_in_ends.1, hCor_in_ends.2, hTri_in_ends.1, hTri_in_ends.2, hAB_vec_in.1, hAB_vec_in.2]
          dsimp only [det2D, p_in, v]; ring
        have hd2 : det2D ((projXY (Pv₂.getD ((k_v' + 1) % Pv₂.length) 0)).1 - (projXY (Pv₂.getD k_v' 0)).1,
                          (projXY (Pv₂.getD ((k_v' + 1) % Pv₂.length) 0)).2 - (projXY (Pv₂.getD k_v' 0)).2)
                         ((projXY (P₂.getD ((k_tri_out + 1) % P₂.length) 0)).1 - (projXY (P₂.getD k_tri_out 0)).1,
                          (projXY (P₂.getD ((k_tri_out + 1) % P₂.length) 0)).2 - (projXY (P₂.getD k_tri_out 0)).2) =
            -det2D d_tri_out (p_out.1 - v.1, p_out.2 - v.2) := by
          rw [hCor_out_ends.1, hCor_out_ends.2, hTri_out_ends.1, hTri_out_ends.2, hAB_vec_out.1, hAB_vec_out.2]
          dsimp only [det2D, v, p_out]; ring
        rw [hd1, hd2]
        by_cases h1 : 0 < -det2D d_tri_in (v.1 - p_in.1, v.2 - p_in.2)
        · have h2 : ¬ (0 < -det2D d_tri_out (p_out.1 - v.1, p_out.2 - v.2)) := by
            nlinarith [hDet_prod_neg]
          rw [decide_eq_true h1, decide_eq_false h2]; rfl
        · have h1_neg : -det2D d_tri_in (v.1 - p_in.1, v.2 - p_in.2) < 0 :=
            lt_of_le_of_ne (le_of_not_gt h1) (neg_ne_zero.2 hDet_in_ne)
          have h2 : 0 < -det2D d_tri_out (p_out.1 - v.1, p_out.2 - v.2) := by
            nlinarith [hDet_prod_neg]
          rw [decide_eq_false h1, decide_eq_true h2]; rfl
    · have hCO_f : corOver = false := Bool.eq_false_iff.2 hCO
      have hGapV_le : r2TriHeightGap A B C V ≤ 0 := le_of_not_gt (of_decide_eq_false hCO_f)
      have hGapV_neg : r2TriHeightGap A B C V < 0 := lt_of_le_of_ne hGapV_le hGapV_ne
      have hGapXin_neg : r2TriHeightGap A B C X_in < 0 := by nlinarith [hGap_in_pos]
      have hGapXout_neg : r2TriHeightGap A B C X_out < 0 := by nlinarith [hGap_out_pos]
      have hz_in : (1 - s_in) * projZ Q_in + s_in * projZ V <
          (1 - t_in) * projZ A_in + t_in * projZ B_in := by
        have h1 : projZ X_in < projZ Y_in := by linarith [hGap_Xin_eq]
        simpa [X_in, Y_in, hProjZ_aff] using h1
      have hz_out : (1 - s_out) * projZ V + s_out * projZ Q_out <
          (1 - t_out) * projZ A_out + t_out * projZ B_out := by
        have h1 : projZ X_out < projZ Y_out := by linarith [hGap_Xout_eq]
        simpa [X_out, Y_out, hProjZ_aff] using h1
      have hEval_in := hEvalCr c_v k_in' i.val k_tri_in s_in t_in
        hs_in_pos hs_in_lt1 ht_in_pos ht_in_lt1
        (by
          change det2D ((projXY (Pv₂.getD ((k_in' + 1) % Pv₂.length) 0)).1 - (projXY (Pv₂.getD k_in' 0)).1,
                        (projXY (Pv₂.getD ((k_in' + 1) % Pv₂.length) 0)).2 - (projXY (Pv₂.getD k_in' 0)).2)
                       ((projXY (P₂.getD ((k_tri_in + 1) % P₂.length) 0)).1 - (projXY (P₂.getD k_tri_in 0)).1,
                        (projXY (P₂.getD ((k_tri_in + 1) % P₂.length) 0)).2 - (projXY (P₂.getD k_tri_in 0)).2) ≠ 0
          rw [hCor_in_ends.1, hCor_in_ends.2, hTri_in_ends.1, hTri_in_ends.2,
              hAB_vec_in.1, hAB_vec_in.2]
          have : det2D (v.1 - p_in.1, v.2 - p_in.2) d_tri_in =
              -det2D d_tri_in (v.1 - p_in.1, v.2 - p_in.2) := by dsimp only [det2D]; ring
          change det2D (v.1 - p_in.1, v.2 - p_in.2) d_tri_in ≠ 0
          rw [this]; exact neg_ne_zero.2 hDet_in_ne)
        (by
          change (1 - s_in) • projXY (Pv₂.getD k_in' 0) + s_in • projXY (Pv₂.getD ((k_in' + 1) % Pv₂.length) 0) =
                 (1 - t_in) • projXY (P₂.getD k_tri_in 0) + t_in • projXY (P₂.getD ((k_tri_in + 1) % P₂.length) 0)
          rw [hCor_in_ends.1, hCor_in_ends.2, hTri_in_ends.1, hTri_in_ends.2,
              ← hProjXY_aff, ← hProjXY_aff]
          exact hXY_in.trans hXY_Y_in.symm)
        (by
          change (1 - s_in) * projZ (Pv₂.getD k_in' 0) + s_in * projZ (Pv₂.getD ((k_in' + 1) % Pv₂.length) 0) <
                 (1 - t_in) * projZ (P₂.getD k_tri_in 0) + t_in * projZ (P₂.getD ((k_tri_in + 1) % P₂.length) 0)
          rw [hCor_in_ends.1, hCor_in_ends.2, hTri_in_ends.1, hTri_in_ends.2]
          exact hz_in)
      have hEval_out := hEvalCr c_v k_v' i.val k_tri_out s_out t_out
        hs_out_pos hs_out_lt1 ht_out_pos ht_out_lt1
        (by
          change det2D ((projXY (Pv₂.getD ((k_v' + 1) % Pv₂.length) 0)).1 - (projXY (Pv₂.getD k_v' 0)).1,
                        (projXY (Pv₂.getD ((k_v' + 1) % Pv₂.length) 0)).2 - (projXY (Pv₂.getD k_v' 0)).2)
                       ((projXY (P₂.getD ((k_tri_out + 1) % P₂.length) 0)).1 - (projXY (P₂.getD k_tri_out 0)).1,
                        (projXY (P₂.getD ((k_tri_out + 1) % P₂.length) 0)).2 - (projXY (P₂.getD k_tri_out 0)).2) ≠ 0
          rw [hCor_out_ends.1, hCor_out_ends.2, hTri_out_ends.1, hTri_out_ends.2,
              hAB_vec_out.1, hAB_vec_out.2]
          have : det2D (p_out.1 - v.1, p_out.2 - v.2) d_tri_out =
              -det2D d_tri_out (p_out.1 - v.1, p_out.2 - v.2) := by dsimp only [det2D]; ring
          change det2D (p_out.1 - v.1, p_out.2 - v.2) d_tri_out ≠ 0
          rw [this]; exact neg_ne_zero.2 hDet_out_ne)
        (by
          change (1 - s_out) • projXY (Pv₂.getD k_v' 0) + s_out • projXY (Pv₂.getD ((k_v' + 1) % Pv₂.length) 0) =
                 (1 - t_out) • projXY (P₂.getD k_tri_out 0) + t_out • projXY (P₂.getD ((k_tri_out + 1) % P₂.length) 0)
          rw [hCor_out_ends.1, hCor_out_ends.2, hTri_out_ends.1, hTri_out_ends.2,
              ← hProjXY_aff, ← hProjXY_aff]
          exact hXY_out.trans hXY_Y_out.symm)
        (by
          change (1 - s_out) * projZ (Pv₂.getD k_v' 0) + s_out * projZ (Pv₂.getD ((k_v' + 1) % Pv₂.length) 0) <
                 (1 - t_out) * projZ (P₂.getD k_tri_out 0) + t_out * projZ (P₂.getD ((k_tri_out + 1) % P₂.length) 0)
          rw [hCor_out_ends.1, hCor_out_ends.2, hTri_out_ends.1, hTri_out_ends.2]
          exact hz_out)
      obtain ⟨cr_in, hopt_in, hcU_in, hkU_in, hsU_in, hcO_in, hkO_in, hsO_in, hpt_in, hpos_in⟩ := hEval_in
      obtain ⟨cr_out, hopt_out, hcU_out, hkU_out, hsU_out, hcO_out, hkO_out, hsO_out, hpt_out, hpos_out⟩ := hEval_out
      have hmem_in : cr_in ∈ crs₂ := hCat₂.2.2.1 c_v hcv₂_lt k_in' hk_in'_lt i.val hi₂_lt k_tri_in hk_tri_in_lt cr_in hopt_in
      have hmem_out : cr_out ∈ crs₂ := hCat₂.2.2.1 c_v hcv₂_lt k_v' hk_v'_lt i.val hi₂_lt k_tri_out hk_tri_out_lt cr_out hopt_out
      refine ⟨cr_in, cr_out, hmem_in, hmem_out, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change cr_in.pt = q_in
        rw [hpt_in, hCor_in_ends.1, hCor_in_ends.2, ← hProjXY_aff]; exact hXY_in
      · change cr_out.pt = q_out
        rw [hpt_out, hCor_out_ends.1, hCor_out_ends.2, ← hProjXY_aff]; exact hXY_out
      · simp [hcU_in, cU, hCO_f]
      · simp [hcO_in, cO, hCO_f]
      · simp [hcU_out, cU, hCO_f]
      · simp [hcO_out, cO, hCO_f]
      · simp [hkU_in, hCO_f]
      · simp [hsU_in, hCO_f]
      · simp [hkO_in, hCO_f]
      · simp [hsO_in, hCO_f]
      · simp [hkU_out, hCO_f]
      · simp [hsU_out, hCO_f]
      · simp [hkO_out, hCO_f]
      · simp [hsO_out, hCO_f]
      · rw [hpos_in, hpos_out]
        have hd1 : det2D ((projXY (P₂.getD ((k_tri_in + 1) % P₂.length) 0)).1 - (projXY (P₂.getD k_tri_in 0)).1,
                          (projXY (P₂.getD ((k_tri_in + 1) % P₂.length) 0)).2 - (projXY (P₂.getD k_tri_in 0)).2)
                         ((projXY (Pv₂.getD ((k_in' + 1) % Pv₂.length) 0)).1 - (projXY (Pv₂.getD k_in' 0)).1,
                          (projXY (Pv₂.getD ((k_in' + 1) % Pv₂.length) 0)).2 - (projXY (Pv₂.getD k_in' 0)).2) =
            det2D d_tri_in (v.1 - p_in.1, v.2 - p_in.2) := by
          rw [hTri_in_ends.1, hTri_in_ends.2, hCor_in_ends.1, hCor_in_ends.2, hAB_vec_in.1, hAB_vec_in.2]
        have hd2 : det2D ((projXY (P₂.getD ((k_tri_out + 1) % P₂.length) 0)).1 - (projXY (P₂.getD k_tri_out 0)).1,
                          (projXY (P₂.getD ((k_tri_out + 1) % P₂.length) 0)).2 - (projXY (P₂.getD k_tri_out 0)).2)
                         ((projXY (Pv₂.getD ((k_v' + 1) % Pv₂.length) 0)).1 - (projXY (Pv₂.getD k_v' 0)).1,
                          (projXY (Pv₂.getD ((k_v' + 1) % Pv₂.length) 0)).2 - (projXY (Pv₂.getD k_v' 0)).2) =
            det2D d_tri_out (p_out.1 - v.1, p_out.2 - v.2) := by
          rw [hTri_out_ends.1, hTri_out_ends.2, hCor_out_ends.1, hCor_out_ends.2, hAB_vec_out.1, hAB_vec_out.2]
        rw [hd1, hd2]
        by_cases h1 : 0 < det2D d_tri_in (v.1 - p_in.1, v.2 - p_in.2)
        · have h2 : ¬ (0 < det2D d_tri_out (p_out.1 - v.1, p_out.2 - v.2)) := by
            nlinarith [hDet_prod_neg]
          rw [decide_eq_true h1, decide_eq_false h2]; rfl
        · have h1_neg : det2D d_tri_in (v.1 - p_in.1, v.2 - p_in.2) < 0 :=
            lt_of_le_of_ne (le_of_not_gt h1) hDet_in_ne
          have h2 : 0 < det2D d_tri_out (p_out.1 - v.1, p_out.2 - v.2) := by
            nlinarith [hDet_prod_neg]
          rw [decide_eq_false h1, decide_eq_true h2]; rfl
  obtain ⟨cr_in, cr_out, hcr_in_mem, hcr_out_mem, hcr_in_pt, hcr_out_pt,
    hcr_in_cU, hcr_in_cO, hcr_out_cU, hcr_out_cO,
    hcr_in_kU, hcr_in_sU, hcr_in_kO, hcr_in_sO,
    hcr_out_kU, hcr_out_sU, hcr_out_kO, hcr_out_sO, hcr_opp_sign⟩ := hLocalCrossingsExist
  have hcr_in_ne_out : cr_in ≠ cr_out := by
    intro heq
    have h1 := congrArg RawPolyCrossing.isPos heq
    have h2 : cr_out.isPos = !cr_out.isPos := h1.symm.trans hcr_opp_sign
    revert h2; cases cr_out.isPos <;> decide
  
  have hτ_tri_ne : (k_tri_in : ℝ) + t_in ≠ (k_tri_out : ℝ) + t_out := by
    intro heq
    have hk_eq : k_tri_in = k_tri_out := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle : (k_tri_in : ℝ) + 1 ≤ (k_tri_out : ℝ) := by exact_mod_cast hlt
        linarith
      · have hle : (k_tri_out : ℝ) + 1 ≤ (k_tri_in : ℝ) := by exact_mod_cast hgt
        linarith
    have ht_eq : t_in = t_out := by rw [hk_eq] at heq; linarith
    have hin_out_flag : inIsAB = outIsAB := by
      dsimp only [k_tri_in, k_tri_out] at hk_eq
      cases inIsAB <;> cases outIsAB
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte] at hk_eq; omega
      · simp only [Bool.false_eq_true, ↓reduceIte] at hk_eq; omega
      · rfl
    have hq_eq : q_in = q_out := by
      dsimp only [q_in, q_out]; rw [hin_out_flag, ht_eq]
    obtain ⟨idx_in, hidx_in, hget_in⟩ := List.mem_iff_getElem.1 hcr_in_mem
    obtain ⟨idx_out, hidx_out, hget_out⟩ := List.mem_iff_getElem.1 hcr_out_mem
    have hfin_eq : (⟨idx_in, hidx_in⟩ : Fin crs₂.length) = ⟨idx_out, hidx_out⟩ := by
      apply hCat₂.2.2.2.1
      dsimp only
      rw [hget_in, hget_out, hcr_in_pt, hcr_out_pt, hq_eq]
    have hidx_eq : idx_in = idx_out := congrArg Fin.val hfin_eq
    subst hidx_eq
    exact hcr_in_ne_out (hget_in.symm.trans hget_out)
  
  have hPolys2EdgesAvoidInt : ∀ (c₂ k₂ : ℕ),
      c₂ < polys₂.length → k₂ < (polys₂.getD c₂ []).length →
      (c₂, k₂) ≠ (i.val, m) → (c₂, k₂) ≠ (i.val, m + 1) →
      (c₂, k₂) ≠ (c_v, k_in') → (c₂, k₂) ≠ (c_v, k_v') →
      ∀ s : ℝ, 0 < s → s < 1 →
        let Q₂ := polys₂.getD c₂ []
        (1 - s) • projXY (Q₂.getD k₂ 0) + s • projXY (Q₂.getD ((k₂ + 1) % Q₂.length) 0) ∉ T2D := by
    intro c₂ k₂ hc₂ hk₂ hne_m hne_m1 hne_in' hne_v' s hs0 hs1 Q₂ hz_T2D
    rcases hEdgeBwd c₂ hc₂ k₂ hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k₁, hk₁_lt, hne_im, rfl⟩
    · exact hne_m rfl
    · exact hne_m1 rfl
    · have hc₂_lt₁ : c₂ < polys₁.length := hlen₁₂.symm ▸ hc₂
      have hne_in₁ : (c₂, k₁) ≠ (c_v, k_in) := by
        intro heq; injection heq with h1 h2; subst h1 h2; exact hne_in' rfl
      have hne_v₁ : (c₂, k₁) ≠ (c_v, k_v) := by
        intro heq; injection heq with h1 h2; subst h1 h2; exact hne_v' rfl
      obtain ⟨_, hv0, hv1, _⟩ := hEdgeFwd c₂ hc₂_lt₁ k₁ hk₁_lt hne_im
      dsimp only [Q₂] at hz_T2D
      rw [hv0, hv1] at hz_T2D
      exact hOtherEdgesAvoidInt c₂ k₁ hc₂_lt₁ hk₁_lt hne_im hne_in₁ hne_v₁ s hs0 hs1 hz_T2D
  have hSeg2_m : polyEdgeSeg2D polys₂ i.val m = segment ℝ a b := by
    dsimp only [polyEdgeSeg2D]
    change segment ℝ (projXY (P₂.getD m 0)) (projXY (P₂.getD ((m + 1) % P₂.length) 0)) = segment ℝ a b
    rw [Nat.mod_eq_of_lt (by omega), hP₂_m, hP₂_m1]
  have hSeg2_m1 : polyEdgeSeg2D polys₂ i.val (m + 1) = segment ℝ b c := by
    dsimp only [polyEdgeSeg2D]
    change segment ℝ (projXY (P₂.getD (m + 1) 0)) (projXY (P₂.getD ((m + 2) % P₂.length) 0)) = segment ℝ b c
    rw [Nat.mod_eq_of_lt (by omega), hP₂_m1, hP₂_m2]
  have hSeg2_in : polyEdgeSeg2D polys₂ c_v k_in' = segment ℝ p_in v := by
    rw [hSeg2_in_eq, hSeg_in_eq]
  have hSeg2_out : polyEdgeSeg2D polys₂ c_v k_v' = segment ℝ v p_out := by
    rw [hSeg2_out_eq, hSeg_out_eq]
  have hLocalExhaust : ∀ cr₂ ∈ crs₂, cr₂.pt ∈ T2D → cr₂ = cr_in ∨ cr₂ = cr_out := by
    intro cr₂ hcr₂ hpt_T2D
    obtain ⟨hcU, hkU, hcO, hkO, hsU0, hsU1, hsO0, hsO1, _, hopt⟩ := hCat₂.2.1 cr₂ hcr₂
    obtain ⟨_, _, _, _, _, _, _, _, hdu, hdo, hdet, hptU, hptO, hz_lt⟩ :=
      hUnpackCr polys₂ cr₂.cU cr₂.kU cr₂.cO cr₂.kO cr₂ hopt
    have hU_cand : (cr₂.cU, cr₂.kU) = (i.val, m) ∨ (cr₂.cU, cr₂.kU) = (i.val, m + 1) ∨
        (cr₂.cU, cr₂.kU) = (c_v, k_in') ∨ (cr₂.cU, cr₂.kU) = (c_v, k_v') := by
      by_contra hnot; push_neg at hnot
      exact hPolys2EdgesAvoidInt cr₂.cU cr₂.kU hcU hkU hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2
        cr₂.sU hsU0 hsU1 (hptU ▸ hpt_T2D)
    have hO_cand : (cr₂.cO, cr₂.kO) = (i.val, m) ∨ (cr₂.cO, cr₂.kO) = (i.val, m + 1) ∨
        (cr₂.cO, cr₂.kO) = (c_v, k_in') ∨ (cr₂.cO, cr₂.kO) = (c_v, k_v') := by
      by_contra hnot; push_neg at hnot
      exact hPolys2EdgesAvoidInt cr₂.cO cr₂.kO hcO hkO hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2
        cr₂.sO hsO0 hsO1 (hptO ▸ hpt_T2D)
    have hsegU : cr₂.pt ∈ polyEdgeSeg2D polys₂ cr₂.cU cr₂.kU := by
      rw [hptU]; dsimp only [polyEdgeSeg2D]; rw [segment_eq_image]
      exact ⟨cr₂.sU, ⟨le_of_lt hsU0, le_of_lt hsU1⟩, rfl⟩
    have hsegO : cr₂.pt ∈ polyEdgeSeg2D polys₂ cr₂.cO cr₂.kO := by
      rw [hptO]; dsimp only [polyEdgeSeg2D]; rw [segment_eq_image]
      exact ⟨cr₂.sO, ⟨le_of_lt hsO0, le_of_lt hsO1⟩, rfl⟩
    have hne_pair : (cr₂.cU, cr₂.kU) ≠ (cr₂.cO, cr₂.kO) := by
      intro heq; injection heq with h1 h2
      apply hdet; rw [hdu, hdo, h1, h2]; dsimp only [det2D]; ring
    
    have hTriSubNoCross : ∀ (s₁ s₂ : ℝ), 0 < s₁ → s₁ < 1 → 0 < s₂ → s₂ < 1 →
        (1 - s₁) • a + s₁ • b ≠ (1 - s₂) • b + s₂ • c := by
      intro s₁ s₂ _ _ hs₂0 _ heq
      have hb1 := hBaryUniq ((1 - s₁) • a + s₁ • b) (1 - s₁) s₁ 0 (by ring) (by simp)
      have hb2 := hBaryUniq ((1 - s₂) • b + s₂ • c) 0 (1 - s₂) s₂ (by ring) (by simp)
      rw [heq, hb2] at hb1
      have h3 := congrArg (fun x => x.2.2) hb1
      dsimp only at h3; linarith
    
    have hInHitTri : ∀ kt : ℕ, (kt = m ∨ kt = m + 1) →
        (segment ℝ p_in v ∩ polyEdgeSeg2D polys₂ i.val kt).Nonempty → kt = k_tri_in := by
      intro kt hkt ⟨z, hz_in, hz_tri⟩
      rcases hkt with rfl | rfl
      · rw [hSeg2_m] at hz_tri
        cases hin : inIsAB
        · rw [hin] at hDisj_in_opp; simp only [Bool.false_eq_true, ↓reduceIte] at hDisj_in_opp
          exact False.elim (Set.disjoint_left.1 hDisj_in_opp hz_in hz_tri)
        · simp [k_tri_in, hin]
      · rw [hSeg2_m1] at hz_tri
        cases hin : inIsAB
        · simp [k_tri_in, hin]
        · rw [hin] at hDisj_in_opp; simp only [↓reduceIte] at hDisj_in_opp
          exact False.elim (Set.disjoint_left.1 hDisj_in_opp hz_in hz_tri)
    have hOutHitTri : ∀ kt : ℕ, (kt = m ∨ kt = m + 1) →
        (segment ℝ v p_out ∩ polyEdgeSeg2D polys₂ i.val kt).Nonempty → kt = k_tri_out := by
      intro kt hkt ⟨z, hz_out, hz_tri⟩
      rcases hkt with rfl | rfl
      · rw [hSeg2_m] at hz_tri
        cases hout : outIsAB
        · rw [hout] at hDisj_out_opp; simp only [Bool.false_eq_true, ↓reduceIte] at hDisj_out_opp
          exact False.elim (Set.disjoint_left.1 hDisj_out_opp hz_out hz_tri)
        · simp [k_tri_out, hout]
      · rw [hSeg2_m1] at hz_tri
        cases hout : outIsAB
        · simp [k_tri_out, hout]
        · rw [hout] at hDisj_out_opp; simp only [↓reduceIte] at hDisj_out_opp
          exact False.elim (Set.disjoint_left.1 hDisj_out_opp hz_out hz_tri)
    
    have hUniquePt : ∀ cr_ref ∈ crs₂, cr₂.pt = cr_ref.pt → cr₂ = cr_ref := by
      intro cr_ref href hpt_eq
      obtain ⟨r₁, hr₁, hg₁⟩ := List.mem_iff_getElem.1 hcr₂
      obtain ⟨r₂, hr₂, hg₂⟩ := List.mem_iff_getElem.1 href
      have hfin : (⟨r₁, hr₁⟩ : Fin crs₂.length) = ⟨r₂, hr₂⟩ := by
        apply hCat₂.2.2.2.1; dsimp only; rw [hg₁, hg₂, hpt_eq]
      have hr : r₁ = r₂ := congrArg Fin.val hfin
      subst hr; exact hg₁.symm.trans hg₂
    have hUniqueCramer : ∀ (a1 a2 b1 b2 : ℝ × ℝ) (s₁ t₁ s₂ t₂ : ℝ),
        det2D (a2.1 - a1.1, a2.2 - a1.2) (b2.1 - b1.1, b2.2 - b1.2) ≠ 0 →
        (1 - s₁) • a1 + s₁ • a2 = (1 - t₁) • b1 + t₁ • b2 →
        (1 - s₂) • a1 + s₂ • a2 = (1 - t₂) • b1 + t₂ • b2 →
        s₁ = s₂ ∧ t₁ = t₂ := by
      intro a1 a2 b1 b2 s₁ t₁ s₂ t₂ hdet0 heq1 heq2
      have h1x := congrArg Prod.fst heq1; have h1y := congrArg Prod.snd heq1
      have h2x := congrArg Prod.fst heq2; have h2y := congrArg Prod.snd heq2
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1x h1y h2x h2y
      have dx_eq : (s₁ - s₂) * (a2.1 - a1.1) = (t₁ - t₂) * (b2.1 - b1.1) := by linarith
      have dy_eq : (s₁ - s₂) * (a2.2 - a1.2) = (t₁ - t₂) * (b2.2 - b1.2) := by linarith
      have hs0 : (s₁ - s₂) * det2D (a2.1 - a1.1, a2.2 - a1.2) (b2.1 - b1.1, b2.2 - b1.2) = 0 := by
        calc
          (s₁ - s₂) * det2D (a2.1 - a1.1, a2.2 - a1.2) (b2.1 - b1.1, b2.2 - b1.2)
              = ((s₁ - s₂) * (a2.1 - a1.1)) * (b2.2 - b1.2) -
                ((s₁ - s₂) * (a2.2 - a1.2)) * (b2.1 - b1.1) := by dsimp only [det2D]; ring
          _ = 0 := by rw [dx_eq, dy_eq]; ring
      have hs_eq : s₁ = s₂ := sub_eq_zero.1 ((mul_eq_zero.1 hs0).resolve_right hdet0)
      have ht0 : (t₁ - t₂) * det2D (a2.1 - a1.1, a2.2 - a1.2) (b2.1 - b1.1, b2.2 - b1.2) = 0 := by
        calc
          (t₁ - t₂) * det2D (a2.1 - a1.1, a2.2 - a1.2) (b2.1 - b1.1, b2.2 - b1.2)
              = (a2.1 - a1.1) * ((t₁ - t₂) * (b2.2 - b1.2)) -
                (a2.2 - a1.2) * ((t₁ - t₂) * (b2.1 - b1.1)) := by dsimp only [det2D]; ring
          _ = 0 := by rw [← dx_eq, ← dy_eq]; ring
      have ht_eq : t₁ = t₂ := sub_eq_zero.1 ((mul_eq_zero.1 ht0).resolve_right hdet0)
      exact ⟨hs_eq, ht_eq⟩
    
    have hU_grp : ((cr₂.cU = i.val ∧ (cr₂.kU = m ∨ cr₂.kU = m + 1)) ∨
        (cr₂.cU, cr₂.kU) = (c_v, k_in') ∨ (cr₂.cU, cr₂.kU) = (c_v, k_v')) := by
      rcases hU_cand with h | h | h | h
      · injection h with h1 h2; exact Or.inl ⟨h1, Or.inl h2⟩
      · injection h with h1 h2; exact Or.inl ⟨h1, Or.inr h2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hO_grp : ((cr₂.cO = i.val ∧ (cr₂.kO = m ∨ cr₂.kO = m + 1)) ∨
        (cr₂.cO, cr₂.kO) = (c_v, k_in') ∨ (cr₂.cO, cr₂.kO) = (c_v, k_v')) := by
      rcases hO_cand with h | h | h | h
      · injection h with h1 h2; exact Or.inl ⟨h1, Or.inl h2⟩
      · injection h with h1 h2; exact Or.inl ⟨h1, Or.inr h2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rcases hU_grp with ⟨hUc, hUk⟩ | hU_in | hU_out <;>
      rcases hO_grp with ⟨hOc, hOk⟩ | hO_in | hO_out
    · 
      rcases hUk with hUk | hUk <;> rcases hOk with hOk | hOk
      · exact False.elim (hne_pair (Prod.ext (hUc.trans hOc.symm) (hUk.trans hOk.symm)))
      · have hp1 : cr₂.pt = (1 - cr₂.sU) • a + cr₂.sU • b := by
          have hm_mod : (m + 1) % P₂.length = m + 1 := Nat.mod_eq_of_lt (by omega)
          dsimp only [a, b]
          rw [hUc, hUk] at hptU; dsimp only [P₂] at hm_mod hP₂_m hP₂_m1
          rw [hm_mod, hP₂_m, hP₂_m1] at hptU; exact hptU
        have hp2 : cr₂.pt = (1 - cr₂.sO) • b + cr₂.sO • c := by
          have hm_mod : (m + 1 + 1) % P₂.length = m + 2 := Nat.mod_eq_of_lt (by omega)
          dsimp only [b, c]
          rw [hOc, hOk] at hptO; dsimp only [P₂] at hm_mod hP₂_m1 hP₂_m2
          rw [hm_mod, hP₂_m1, hP₂_m2] at hptO; exact hptO
        exact False.elim (hTriSubNoCross cr₂.sU cr₂.sO hsU0 hsU1 hsO0 hsO1 (hp1.symm.trans hp2))
      · have hp1 : cr₂.pt = (1 - cr₂.sU) • b + cr₂.sU • c := by
          have hm_mod : (m + 1 + 1) % P₂.length = m + 2 := Nat.mod_eq_of_lt (by omega)
          dsimp only [b, c]
          rw [hUc, hUk] at hptU; dsimp only [P₂] at hm_mod hP₂_m1 hP₂_m2
          rw [hm_mod, hP₂_m1, hP₂_m2] at hptU; exact hptU
        have hp2 : cr₂.pt = (1 - cr₂.sO) • a + cr₂.sO • b := by
          have hm_mod : (m + 1) % P₂.length = m + 1 := Nat.mod_eq_of_lt (by omega)
          dsimp only [a, b]
          rw [hOc, hOk] at hptO; dsimp only [P₂] at hm_mod hP₂_m hP₂_m1
          rw [hm_mod, hP₂_m, hP₂_m1] at hptO; exact hptO
        exact False.elim (hTriSubNoCross cr₂.sO cr₂.sU hsO0 hsO1 hsU0 hsU1 (hp2.symm.trans hp1))
      · exact False.elim (hne_pair (Prod.ext (hUc.trans hOc.symm) (hUk.trans hOk.symm)))
    · 
      injection hO_in with hOc hOk
      have hkt : cr₂.kU = k_tri_in := by
        apply hInHitTri cr₂.kU hUk
        refine ⟨cr₂.pt, ?_, ?_⟩
        · rw [← hSeg2_in, ← hOc, ← hOk]; exact hsegO
        · rw [← hUc]; exact hsegU
      have hp1 : cr₂.pt = (1 - cr₂.sU) • projXY A_in + cr₂.sU • projXY B_in := by
        have ht1 := hTri_in_ends.1; have ht2 := hTri_in_ends.2
        dsimp only [P₂] at ht1 ht2
        rw [hUc, hkt, ht1, ht2] at hptU; exact hptU
      have hp2 : cr₂.pt = (1 - cr₂.sO) • p_in + cr₂.sO • v := by
        have hc1 := hCor_in_ends.1; have hc2 := hCor_in_ends.2
        dsimp only [Pv₂] at hc1 hc2; dsimp only [p_in, v]
        rw [hOc, hOk, hc1, hc2] at hptO; exact hptO
      have hdet_ref : det2D ((projXY B_in).1 - (projXY A_in).1, (projXY B_in).2 - (projXY A_in).2)
          (v.1 - p_in.1, v.2 - p_in.2) ≠ 0 := by
        rw [hAB_vec_in.1, hAB_vec_in.2]; exact hDet_in_ne
      have href_eq : (1 - t_in) • projXY A_in + t_in • projXY B_in = (1 - s_in) • p_in + s_in • v := by
        rw [← hProjXY_aff, hXY_Y_in, hq_in_seg]
      obtain ⟨hst1, _⟩ := hUniqueCramer (projXY A_in) (projXY B_in) p_in v
        cr₂.sU cr₂.sO t_in s_in hdet_ref (hp1.symm.trans hp2) href_eq
      left; apply hUniquePt cr_in hcr_in_mem
      rw [hp1, hst1, ← hProjXY_aff, hXY_Y_in, hcr_in_pt]
    · 
      injection hO_out with hOc hOk
      have hkt : cr₂.kU = k_tri_out := by
        apply hOutHitTri cr₂.kU hUk
        refine ⟨cr₂.pt, ?_, ?_⟩
        · rw [← hSeg2_out, ← hOc, ← hOk]; exact hsegO
        · rw [← hUc]; exact hsegU
      have hp1 : cr₂.pt = (1 - cr₂.sU) • projXY A_out + cr₂.sU • projXY B_out := by
        have ht1 := hTri_out_ends.1; have ht2 := hTri_out_ends.2
        dsimp only [P₂] at ht1 ht2
        rw [hUc, hkt, ht1, ht2] at hptU; exact hptU
      have hp2 : cr₂.pt = (1 - cr₂.sO) • v + cr₂.sO • p_out := by
        have hc1 := hCor_out_ends.1; have hc2 := hCor_out_ends.2
        dsimp only [Pv₂] at hc1 hc2; dsimp only [v, p_out]
        rw [hOc, hOk, hc1, hc2] at hptO; exact hptO
      have hdet_ref : det2D ((projXY B_out).1 - (projXY A_out).1, (projXY B_out).2 - (projXY A_out).2)
          (p_out.1 - v.1, p_out.2 - v.2) ≠ 0 := by
        rw [hAB_vec_out.1, hAB_vec_out.2]; exact hDet_out_ne
      have href_eq : (1 - t_out) • projXY A_out + t_out • projXY B_out = (1 - s_out) • v + s_out • p_out := by
        rw [← hProjXY_aff, hXY_Y_out, hq_out_ray]
      obtain ⟨hst1, _⟩ := hUniqueCramer (projXY A_out) (projXY B_out) v p_out
        cr₂.sU cr₂.sO t_out s_out hdet_ref (hp1.symm.trans hp2) href_eq
      right; apply hUniquePt cr_out hcr_out_mem
      rw [hp1, hst1, ← hProjXY_aff, hXY_Y_out, hcr_out_pt]
    · 
      injection hU_in with hUc hUk
      have hkt : cr₂.kO = k_tri_in := by
        apply hInHitTri cr₂.kO hOk
        refine ⟨cr₂.pt, ?_, ?_⟩
        · rw [← hSeg2_in, ← hUc, ← hUk]; exact hsegU
        · rw [← hOc]; exact hsegO
      have hp1 : cr₂.pt = (1 - cr₂.sU) • p_in + cr₂.sU • v := by
        have hc1 := hCor_in_ends.1; have hc2 := hCor_in_ends.2
        dsimp only [Pv₂] at hc1 hc2; dsimp only [p_in, v]
        rw [hUc, hUk, hc1, hc2] at hptU; exact hptU
      have hp2 : cr₂.pt = (1 - cr₂.sO) • projXY A_in + cr₂.sO • projXY B_in := by
        have ht1 := hTri_in_ends.1; have ht2 := hTri_in_ends.2
        dsimp only [P₂] at ht1 ht2
        rw [hOc, hkt, ht1, ht2] at hptO; exact hptO
      have hdet_ref : det2D ((projXY B_in).1 - (projXY A_in).1, (projXY B_in).2 - (projXY A_in).2)
          (v.1 - p_in.1, v.2 - p_in.2) ≠ 0 := by
        rw [hAB_vec_in.1, hAB_vec_in.2]; exact hDet_in_ne
      have href_eq : (1 - t_in) • projXY A_in + t_in • projXY B_in = (1 - s_in) • p_in + s_in • v := by
        rw [← hProjXY_aff, hXY_Y_in, hq_in_seg]
      obtain ⟨hst1, _⟩ := hUniqueCramer (projXY A_in) (projXY B_in) p_in v
        cr₂.sO cr₂.sU t_in s_in hdet_ref (hp2.symm.trans hp1) href_eq
      left; apply hUniquePt cr_in hcr_in_mem
      rw [hp2, hst1, ← hProjXY_aff, hXY_Y_in, hcr_in_pt]
    · exact False.elim (hne_pair (hU_in.trans hO_in.symm))
    · 
      injection hU_in with hUc hUk; injection hO_out with hOc hOk
      have hc_in1 := hCor_in_ends.1; have hc_in2 := hCor_in_ends.2
      have hc_out1 := hCor_out_ends.1; have hc_out2 := hCor_out_ends.2
      dsimp only [Pv₂] at hc_in1 hc_in2 hc_out1 hc_out2
      have hp1 : cr₂.pt = (1 - cr₂.sU) • p_in + cr₂.sU • v := by
        dsimp only [p_in, v]; rw [hUc, hUk, hc_in1, hc_in2] at hptU; exact hptU
      have hp2 : cr₂.pt = (1 - cr₂.sO) • v + cr₂.sO • p_out := by
        dsimp only [v, p_out]; rw [hOc, hOk, hc_out1, hc_out2] at hptO; exact hptO
      have hdu' : cr₂.du = (v.1 - p_in.1, v.2 - p_in.2) := by
        dsimp only [p_in, v]; rw [hUc, hUk, hc_in1, hc_in2] at hdu; exact hdu
      have hdo' : cr₂.doVec = (p_out.1 - v.1, p_out.2 - v.2) := by
        dsimp only [v, p_out]; rw [hOc, hOk, hc_out1, hc_out2] at hdo; exact hdo
      exact False.elim (hdet (by rw [hdu', hdo']; exact hCrCornerNoCross cr₂.sU cr₂.sO hsU0 hsU1 hsO0 hsO1 (hp1.symm.trans hp2)))
    · 
      injection hU_out with hUc hUk
      have hkt : cr₂.kO = k_tri_out := by
        apply hOutHitTri cr₂.kO hOk
        refine ⟨cr₂.pt, ?_, ?_⟩
        · rw [← hSeg2_out, ← hUc, ← hUk]; exact hsegU
        · rw [← hOc]; exact hsegO
      have hp1 : cr₂.pt = (1 - cr₂.sU) • v + cr₂.sU • p_out := by
        have hc1 := hCor_out_ends.1; have hc2 := hCor_out_ends.2
        dsimp only [Pv₂] at hc1 hc2; dsimp only [v, p_out]
        rw [hUc, hUk, hc1, hc2] at hptU; exact hptU
      have hp2 : cr₂.pt = (1 - cr₂.sO) • projXY A_out + cr₂.sO • projXY B_out := by
        have ht1 := hTri_out_ends.1; have ht2 := hTri_out_ends.2
        dsimp only [P₂] at ht1 ht2
        rw [hOc, hkt, ht1, ht2] at hptO; exact hptO
      have hdet_ref : det2D ((projXY B_out).1 - (projXY A_out).1, (projXY B_out).2 - (projXY A_out).2)
          (p_out.1 - v.1, p_out.2 - v.2) ≠ 0 := by
        rw [hAB_vec_out.1, hAB_vec_out.2]; exact hDet_out_ne
      have href_eq : (1 - t_out) • projXY A_out + t_out • projXY B_out = (1 - s_out) • v + s_out • p_out := by
        rw [← hProjXY_aff, hXY_Y_out, hq_out_ray]
      obtain ⟨hst1, _⟩ := hUniqueCramer (projXY A_out) (projXY B_out) v p_out
        cr₂.sO cr₂.sU t_out s_out hdet_ref (hp2.symm.trans hp1) href_eq
      right; apply hUniquePt cr_out hcr_out_mem
      rw [hp2, hst1, ← hProjXY_aff, hXY_Y_out, hcr_out_pt]
    · 
      injection hU_out with hUc hUk; injection hO_in with hOc hOk
      have hc_in1 := hCor_in_ends.1; have hc_in2 := hCor_in_ends.2
      have hc_out1 := hCor_out_ends.1; have hc_out2 := hCor_out_ends.2
      dsimp only [Pv₂] at hc_in1 hc_in2 hc_out1 hc_out2
      have hp1 : cr₂.pt = (1 - cr₂.sU) • v + cr₂.sU • p_out := by
        dsimp only [v, p_out]; rw [hUc, hUk, hc_out1, hc_out2] at hptU; exact hptU
      have hp2 : cr₂.pt = (1 - cr₂.sO) • p_in + cr₂.sO • v := by
        dsimp only [p_in, v]; rw [hOc, hOk, hc_in1, hc_in2] at hptO; exact hptO
      have hdu' : cr₂.du = (p_out.1 - v.1, p_out.2 - v.2) := by
        dsimp only [v, p_out]; rw [hUc, hUk, hc_out1, hc_out2] at hdu; exact hdu
      have hdo' : cr₂.doVec = (v.1 - p_in.1, v.2 - p_in.2) := by
        dsimp only [p_in, v]; rw [hOc, hOk, hc_in1, hc_in2] at hdo; exact hdo
      have h0 := hCrCornerNoCross cr₂.sO cr₂.sU hsO0 hsO1 hsU0 hsU1 (hp2.symm.trans hp1)
      apply False.elim (hdet ?_)
      rw [hdu', hdo']
      have : det2D (p_out.1 - v.1, p_out.2 - v.2) (v.1 - p_in.1, v.2 - p_in.2) =
          -det2D (v.1 - p_in.1, v.2 - p_in.2) (p_out.1 - v.1, p_out.2 - v.2) := by
        dsimp only [det2D]; ring
      rw [this, h0, neg_zero]
    · exact False.elim (hne_pair (hU_out.trans hO_out.symm))
  
  have hShiftStrictMono : ∀ (c₀ k₁ k₂ : ℕ),
      k₁ < k₂ → shiftTriEdge i.val m c₀ k₁ < shiftTriEdge i.val m c₀ k₂ := by
    intro c₀ k₁ k₂ hlt
    dsimp only [shiftTriEdge]
    split_ifs <;> omega
  have hShiftInj : ∀ (c₀ k₁ k₂ : ℕ),
      shiftTriEdge i.val m c₀ k₁ = shiftTriEdge i.val m c₀ k₂ → k₁ = k₂ := by
    intro c₀ k₁ k₂ heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact False.elim (ne_of_lt (hShiftStrictMono c₀ k₁ k₂ hlt) heq)
    · rfl
    · exact False.elim (ne_of_gt (hShiftStrictMono c₀ k₂ k₁ hgt) heq)
  set shiftCr : RawPolyCrossing → RawPolyCrossing := fun cr =>
    { cr with kU := shiftTriEdge i.val m cr.cU cr.kU,
              kO := shiftTriEdge i.val m cr.cO cr.kO }
  have hShiftCrInj : Function.Injective shiftCr := by
    intro x y hxy
    cases x; cases y
    dsimp only [shiftCr] at hxy
    injection hxy with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    subst h1 h3 h4 h6 h7 h8 h9 h10
    rw [hShiftInj _ _ _ h2, hShiftInj _ _ _ h5]
  set cr_pos : RawPolyCrossing := if cr_in.isPos then cr_in else cr_out
  set cr_neg : RawPolyCrossing := if cr_in.isPos then cr_out else cr_in
  have hcr_out_isPos : cr_out.isPos = !cr_in.isPos := by
    rw [hcr_opp_sign, Bool.not_not]
  have hcr_pos_props : cr_pos ∈ crs₂ ∧ cr_pos.pt ∈ T2D ∧
      cr_pos.isPos = true ∧ cr_pos.cU = cU ∧ cr_pos.cO = cO := by
    dsimp only [cr_pos]
    cases h : cr_in.isPos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hcr_out_mem, ?_, ?_, hcr_out_cU, hcr_out_cO⟩
      · rw [hcr_out_pt, ← hXY_out]; exact hXout_T2D
      · rw [hcr_out_isPos, h]; rfl
    · simp only [↓reduceIte]
      refine ⟨hcr_in_mem, ?_, h, hcr_in_cU, hcr_in_cO⟩
      rw [hcr_in_pt, ← hXY_in]; exact hXin_T2D
  have hcr_neg_props : cr_neg ∈ crs₂ ∧ cr_neg.pt ∈ T2D ∧
      cr_neg.isPos = false ∧ cr_neg.cU = cU ∧ cr_neg.cO = cO := by
    dsimp only [cr_neg]
    cases h : cr_in.isPos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hcr_in_mem, ?_, h, hcr_in_cU, hcr_in_cO⟩
      rw [hcr_in_pt, ← hXY_in]; exact hXin_T2D
    · simp only [↓reduceIte]
      refine ⟨hcr_out_mem, ?_, ?_, hcr_out_cU, hcr_out_cO⟩
      · rw [hcr_out_pt, ← hXY_out]; exact hXout_T2D
      · rw [hcr_out_isPos, h]; rfl
  have hcr_pos_ne_neg : cr_pos ≠ cr_neg := by
    intro heq
    have := congrArg RawPolyCrossing.isPos heq
    rw [hcr_pos_props.2.2.1, hcr_neg_props.2.2.1] at this
    cases this
  set tgt : List RawPolyCrossing := crs₁.map shiftCr ++ [cr_pos, cr_neg]
  have htgt_nodup : tgt.Nodup := by
    rw [List.nodup_append]
    refine ⟨hCat₁.1.map hShiftCrInj, ?_, ?_⟩
    · simp [hcr_pos_ne_neg]
    · intro x hx y hy heq
      subst heq
      obtain ⟨cr₁, hcr₁, rfl⟩ := List.mem_map.1 hx
      have hout : (shiftCr cr₁).pt ∉ T2D := hPolys1Avoid cr₁ hcr₁
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h <;> rw [h] at hout
      · exact hout hcr_pos_props.2.1
      · exact hout hcr_neg_props.2.1
  have hPerm_crs : crs₂.Perm tgt := by
    rw [List.perm_ext_iff_of_nodup hCat₂.1 htgt_nodup]
    intro cr
    constructor
    · intro hcr
      by_cases hpt : cr.pt ∈ T2D
      · rcases hLocalExhaust cr hcr hpt with h | h <;> rw [h]
        · apply List.mem_append_right
          dsimp only [cr_pos, cr_neg]
          cases cr_in.isPos <;> simp
        · apply List.mem_append_right
          dsimp only [cr_pos, cr_neg]
          cases cr_in.isPos <;> simp
      · obtain ⟨cr₁, hcr₁, _, rfl⟩ := hCrBwd cr hcr hpt
        exact List.mem_append_left _ (List.mem_map_of_mem hcr₁)
    · intro hcr
      rcases List.mem_append.1 hcr with hmap | hloc
      · obtain ⟨cr₁, hcr₁, rfl⟩ := List.mem_map.1 hmap
        exact (hCrFwd cr₁ hcr₁ (hPolys1Avoid cr₁ hcr₁)).2.2.1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hloc
        rcases hloc with rfl | rfl
        · exact hcr_pos_props.1
        · exact hcr_neg_props.1
  have htgt_len : tgt.length = n + 2 := by
    simp [tgt, n]
  have h_cr : crs₂.length = n + 2 := hPerm_crs.length_eq.trans htgt_len
  
  have htgt_in_crs₂ : ∀ j : Fin tgt.length, ∃ k : Fin crs₂.length,
      crs₂[k.val]'k.isLt = tgt[j.val]'j.isLt := by
    intro j
    have hmem : tgt[j.val]'j.isLt ∈ crs₂ :=
      hPerm_crs.mem_iff.2 (List.getElem_mem j.isLt)
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨⟨k, hk⟩, hget⟩
  let f_idx : Fin tgt.length → Fin crs₂.length := fun j => Classical.choose (htgt_in_crs₂ j)
  have hf_idx_spec : ∀ j : Fin tgt.length,
      crs₂[(f_idx j).val]'(f_idx j).isLt = tgt[j.val]'j.isLt :=
    fun j => Classical.choose_spec (htgt_in_crs₂ j)
  have hf_idx_inj : Function.Injective f_idx := by
    intro j₁ j₂ heq
    have h1 := hf_idx_spec j₁
    have h2 := hf_idx_spec j₂
    rw [heq] at h1
    have hget_eq : tgt[j₁.val]'j₁.isLt = tgt[j₂.val]'j₂.isLt := h1.symm.trans h2
    exact Fin.ext ((htgt_nodup.getElem_inj_iff).1 hget_eq)
  have hf_idx_bij : Function.Bijective f_idx :=
    (Fintype.bijective_iff_injective_and_card f_idx).2
      ⟨hf_idx_inj, by simp [hPerm_crs.length_eq]⟩
  let σ_cr : Equiv.Perm (Fin crs₂.length) :=
    (finCongr hPerm_crs.length_eq).trans (Equiv.ofBijective f_idx hf_idx_bij)
  have hσ_spec : ∀ (k : ℕ) (hk : k < crs₂.length),
      crs₂[(σ_cr ⟨k, hk⟩).val]'(σ_cr ⟨k, hk⟩).isLt =
        tgt[k]'(hPerm_crs.length_eq ▸ hk) := by
    intro k hk
    exact hf_idx_spec ⟨k, hPerm_crs.length_eq ▸ hk⟩
  have hσ_r : ∀ (r : ℕ) (hr : r < n) (hr₂ : r < crs₂.length),
      crs₂[(σ_cr ⟨r, hr₂⟩).val]'(σ_cr ⟨r, hr₂⟩).isLt = shiftCr (crs₁[r]'hr) := by
    intro r hr hr₂
    rw [hσ_spec r hr₂]
    dsimp only [tgt]
    rw [List.getElem_append_left (by simp [n, hr]), List.getElem_map]
  have hσ_pos : ∀ (hn₂ : n < crs₂.length),
      crs₂[(σ_cr ⟨n, hn₂⟩).val]'(σ_cr ⟨n, hn₂⟩).isLt = cr_pos := by
    intro hn₂
    rw [hσ_spec n hn₂]
    dsimp only [tgt]
    rw [List.getElem_append_right (by simp [n])]
    simp [n]
  have hσ_neg : ∀ (hn1₂ : n + 1 < crs₂.length),
      crs₂[(σ_cr ⟨n + 1, hn1₂⟩).val]'(σ_cr ⟨n + 1, hn1₂⟩).isLt = cr_neg := by
    intro hn1₂
    rw [hσ_spec (n + 1) hn1₂]
    dsimp only [tgt]
    rw [List.getElem_append_right (by simp [n])]
    have hsub : n + 1 - (crs₁.map shiftCr).length = 1 := by simp [n]
    simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
  
  let rMap : ℕ → ℕ := fun r =>
    if hr : r < crs₂.length then (σ_cr.symm ⟨r, hr⟩).val else r
  have hrMap_σ : ∀ x : Fin crs₂.length, rMap (σ_cr x).val = x.val := by
    intro x
    dsimp only [rMap]
    rw [dif_pos (σ_cr x).isLt]
    have hfin : (⟨(σ_cr x).val, (σ_cr x).isLt⟩ : Fin crs₂.length) = σ_cr x := Fin.ext rfl
    rw [hfin, Equiv.symm_apply_apply]
  let hn_lt : n < crs₂.length := Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right Nat.zero_lt_two) h_cr.symm
  let hn1_lt : n + 1 < crs₂.length := Nat.lt_of_lt_of_eq (Nat.lt_succ_self (n + 1)) h_cr.symm
  let idx_pos : Fin crs₂.length := σ_cr ⟨n, hn_lt⟩
  let idx_neg : Fin crs₂.length := σ_cr ⟨n + 1, hn1_lt⟩
  let idx_in : Fin crs₂.length := if cr_in.isPos then idx_pos else idx_neg
  let idx_out : Fin crs₂.length := if cr_in.isPos then idx_neg else idx_pos
  let idxFwd : ℕ → ℕ := fun r =>
    if hr : r < n then
      (σ_cr ⟨r, Nat.lt_of_lt_of_eq (Nat.lt_add_right 2 hr) h_cr.symm⟩).val
    else r
  have hrMap_fwd : ∀ r < n, rMap (idxFwd r) = r := by
    intro r hr
    dsimp only [idxFwd]
    rw [dif_pos hr]
    exact hrMap_σ ⟨r, Nat.lt_of_lt_of_eq (Nat.lt_add_right 2 hr) h_cr.symm⟩
  have hrMap_pos : rMap idx_pos.val = n := hrMap_σ ⟨n, hn_lt⟩
  have hrMap_neg : rMap idx_neg.val = n + 1 := hrMap_σ ⟨n + 1, hn1_lt⟩
  have hcrs₂_in : crs₂[idx_in.val]'idx_in.isLt = cr_in := by
    by_cases h : cr_in.isPos = true
    · have hi : idx_in = idx_pos := if_pos h
      have hget : crs₂[idx_in.val]'idx_in.isLt = crs₂[idx_pos.val]'idx_pos.isLt := by rw [hi]
      rw [hget]; dsimp only [idx_pos]; rw [hσ_pos hn_lt]
      dsimp only [cr_pos]; rw [if_pos h]
    · have hf : cr_in.isPos = false := Bool.eq_false_iff.2 h
      have hi : idx_in = idx_neg := if_neg h
      have hget : crs₂[idx_in.val]'idx_in.isLt = crs₂[idx_neg.val]'idx_neg.isLt := by rw [hi]
      rw [hget]; dsimp only [idx_neg]; rw [hσ_neg hn1_lt]
      dsimp only [cr_neg]; rw [if_neg h]
  have hcrs₂_out : crs₂[idx_out.val]'idx_out.isLt = cr_out := by
    by_cases h : cr_in.isPos = true
    · have hi : idx_out = idx_neg := if_pos h
      have hget : crs₂[idx_out.val]'idx_out.isLt = crs₂[idx_neg.val]'idx_neg.isLt := by rw [hi]
      rw [hget]; dsimp only [idx_neg]; rw [hσ_neg hn1_lt]
      dsimp only [cr_neg]; rw [if_pos h]
    · have hi : idx_out = idx_pos := if_neg h
      have hget : crs₂[idx_out.val]'idx_out.isLt = crs₂[idx_pos.val]'idx_pos.isLt := by rw [hi]
      rw [hget]; dsimp only [idx_pos]; rw [hσ_pos hn_lt]
      dsimp only [cr_pos]; rw [if_neg h]
  have hrMap_in : rMap idx_in.val = (if cr_in.isPos then n else n + 1) := by
    dsimp only [idx_in]; cases cr_in.isPos <;> simp [hrMap_pos, hrMap_neg]
  have hrMap_out : rMap idx_out.val = (if cr_in.isPos then n + 1 else n) := by
    dsimp only [idx_out]; cases cr_in.isPos <;> simp [hrMap_pos, hrMap_neg]
  
  let Φ : ℕ → (ℝ × ℕ × ℕ × ℕ) → (ℝ × ℕ × ℕ × ℕ) := fun c0 ev =>
    (if c0 = i.val ∧ (m : ℝ) ≤ ev.1 then ev.1 + 1 else ev.1,
     idxFwd ev.2.1, ev.2.2.1, ev.2.2.2)
  let emitOne : ℕ → ℕ → RawPolyCrossing → List (ℝ × ℕ × ℕ × ℕ) := fun c0 r cr =>
    (if cr.cU == c0 then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
    (if cr.cO == c0 then
      [((cr.kO : ℝ) + cr.sO, r,
        if cr.isPos then 3 else 1,
        if cr.isPos then 1 else 3)]
     else [])
  have hPermFlatMap : ∀ {α β : Type} {xs ys : List α} (F : α → List β),
      xs.Perm ys → (xs.flatMap F).Perm (ys.flatMap F) := by
    intro α β xs ys F hperm
    induction hperm with
    | nil => rfl
    | cons x _ ih => simpa only [List.flatMap_cons] using ih.append_left (F x)
    | swap x y l =>
        simp only [List.flatMap_cons, ← List.append_assoc]
        exact List.perm_append_comm.append_right (l.flatMap F)
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hRangePerm : (List.range crs₂.length).Perm
      ((List.range n).map idxFwd ++ [idx_in.val, idx_out.val]) := by
    let g_idx : ℕ → ℕ := fun k =>
      if hk : k < n + 2 then
        (σ_cr ⟨k, Nat.lt_of_lt_of_eq hk h_cr.symm⟩).val
      else k
    have hg_nodup : ((List.range (n + 2)).map g_idx).Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro x hx y hy heq
      rw [List.mem_range] at hx hy
      dsimp only [g_idx] at heq
      rw [dif_pos hx, dif_pos hy] at heq
      have hfin := σ_cr.injective (Fin.ext heq)
      exact congrArg Fin.val hfin
    have hperm1 : (List.range crs₂.length).Perm ((List.range (n + 2)).map g_idx) := by
      rw [List.perm_ext_iff_of_nodup List.nodup_range hg_nodup]
      intro r
      rw [List.mem_range, List.mem_map]
      constructor
      · intro hr
        refine ⟨(σ_cr.symm ⟨r, hr⟩).val, ?_, ?_⟩
        · rw [List.mem_range, ← h_cr]; exact (σ_cr.symm ⟨r, hr⟩).isLt
        · dsimp only [g_idx]
          have hlt : (σ_cr.symm ⟨r, hr⟩).val < n + 2 := h_cr ▸ (σ_cr.symm ⟨r, hr⟩).isLt
          rw [dif_pos hlt]
          have hfin : (⟨(σ_cr.symm ⟨r, hr⟩).val, Nat.lt_of_lt_of_eq hlt h_cr.symm⟩ : Fin crs₂.length) =
              σ_cr.symm ⟨r, hr⟩ := Fin.ext rfl
          rw [hfin, Equiv.apply_symm_apply]
      · rintro ⟨k, hk, rfl⟩
        rw [List.mem_range] at hk
        dsimp only [g_idx]; rw [dif_pos hk]
        exact (σ_cr ⟨k, Nat.lt_of_lt_of_eq hk h_cr.symm⟩).isLt
    have hrng_eq : List.range (n + 2) = List.range n ++ [n, n + 1] := by
      rw [List.range_succ, List.range_succ, List.append_assoc]; rfl
    have hmap_eq : (List.range (n + 2)).map g_idx =
        (List.range n).map idxFwd ++ [idx_pos.val, idx_neg.val] := by
      rw [hrng_eq, List.map_append]
      congr 1
      · apply List.map_congr_left
        intro k hk
        rw [List.mem_range] at hk
        dsimp only [g_idx, idxFwd]
        rw [dif_pos (Nat.lt_add_right 2 hk), dif_pos hk]
      · dsimp only [List.map, g_idx, idx_pos, idx_neg]
        rw [dif_pos (Nat.lt_add_of_pos_right Nat.zero_lt_two),
            dif_pos (Nat.lt_succ_self (n + 1))]
    rw [hmap_eq] at hperm1
    have htail_perm : ([idx_pos.val, idx_neg.val] : List ℕ).Perm [idx_in.val, idx_out.val] := by
      by_cases h : cr_in.isPos = true
      · have hi : idx_in = idx_pos := if_pos h
        have ho : idx_out = idx_neg := if_pos h
        rw [hi, ho]
      · have hi : idx_in = idx_neg := if_neg h
        have ho : idx_out = idx_pos := if_neg h
        rw [hi, ho]
        exact List.Perm.swap idx_neg.val idx_pos.val []
    exact hperm1.trans (htail_perm.append_left _)
  have hShiftTime : ∀ (c0 k : ℕ) (s : ℝ),
      0 < s → s < 1 → (c0, k) ≠ (i.val, m) →
      ((shiftTriEdge i.val m c0 k : ℕ) : ℝ) + s =
        (if c0 = i.val ∧ (m : ℝ) ≤ (k : ℝ) + s then ((k : ℝ) + s) + 1 else (k : ℝ) + s) := by
    intro c0 k s hs0 hs1 hne
    dsimp only [shiftTriEdge]
    by_cases h1 : c0 = i.val ∧ m < k
    · have h2 : c0 = i.val ∧ (m : ℝ) ≤ (k : ℝ) + s := by
        refine ⟨h1.1, ?_⟩
        have hmk : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1.2
        linarith
      rw [if_pos h1, if_pos h2]; push_cast; ring
    · have h2 : ¬(c0 = i.val ∧ (m : ℝ) ≤ (k : ℝ) + s) := by
        rintro ⟨hc, hle⟩
        apply h1; refine ⟨hc, ?_⟩
        have hkm : k ≠ m := fun hk => hne (Prod.ext hc hk)
        by_contra hnot
        have hlt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnot) hkm
        have hmk : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
        linarith
      rw [if_neg h1, if_neg h2]
  have hEmitShift : ∀ (c0 r : ℕ) (hr : r < n),
      emitOne c0 (idxFwd r) (shiftCr (crs₁[r]'hr)) =
        (emitOne c0 r (crs₁[r]'hr)).map (Φ c0) := by
    intro c0 r hr
    set cr₁ := crs₁[r]'hr
    have hcr₁_mem : cr₁ ∈ crs₁ := List.getElem_mem hr
    obtain ⟨_, _, _, _, hsU0, hsU1, hsO0, hsO1, _, _⟩ := hCat₁.2.1 cr₁ hcr₁_mem
    obtain ⟨hneU, hneO, _, _⟩ := hCrFwd cr₁ hcr₁_mem (hPolys1Avoid cr₁ hcr₁_mem)
    dsimp only [emitOne, shiftCr]
    rw [List.map_append]
    congr 1
    · by_cases hU : (cr₁.cU == c0) = true
      · have hcU : c0 = cr₁.cU := (beq_iff_eq.1 hU).symm
        rw [if_pos hU, if_pos hU]
        dsimp only [List.map, Φ]
        rw [← hcU] at hneU ⊢
        rw [hShiftTime c0 cr₁.kU cr₁.sU hsU0 hsU1 hneU]
      · rw [if_neg hU, if_neg hU]; rfl
    · by_cases hO : (cr₁.cO == c0) = true
      · have hcO : c0 = cr₁.cO := (beq_iff_eq.1 hO).symm
        rw [if_pos hO, if_pos hO]
        dsimp only [List.map, Φ]
        rw [← hcO] at hneO ⊢
        rw [hShiftTime c0 cr₁.kO cr₁.sO hsO0 hsO1 hneO]
      · rw [if_neg hO, if_neg hO]; rfl
  have hEvsPerm : ∀ c0 : ℕ,
      (compCrossingEvents crs₂ c0).Perm
        ((compCrossingEvents crs₁ c0).map (Φ c0) ++
          emitOne c0 idx_in.val cr_in ++ emitOne c0 idx_out.val cr_out) := by
    intro c0
    let F₂ : ℕ → List (ℝ × ℕ × ℕ × ℕ) := fun r =>
      match crs₂[r]? with
      | none => []
      | some cr => emitOne c0 r cr
    let F₁ : ℕ → List (ℝ × ℕ × ℕ × ℕ) := fun r =>
      match crs₁[r]? with
      | none => []
      | some cr => emitOne c0 r cr
    have hp_sort₂ : (compCrossingEvents crs₂ c0).Perm ((List.range crs₂.length).flatMap F₂) :=
      List.mergeSort_perm _ _
    have hp_sort₁ : ((List.range n).flatMap F₁).Perm (compCrossingEvents crs₁ c0) :=
      (List.mergeSort_perm _ _).symm
    have hp_rng : ((List.range crs₂.length).flatMap F₂).Perm
        (((List.range n).map idxFwd ++ [idx_in.val, idx_out.val]).flatMap F₂) :=
      hPermFlatMap F₂ hRangePerm
    have hflat_eq : (((List.range n).map idxFwd ++ [idx_in.val, idx_out.val]).flatMap F₂) =
        ((List.range n).flatMap F₁).map (Φ c0) ++
          emitOne c0 idx_in.val cr_in ++ emitOne c0 idx_out.val cr_out := by
      rw [List.flatMap_append, List.flatMap_map]
      have hhead : ((List.range n).flatMap (fun r => F₂ (idxFwd r))) =
          ((List.range n).flatMap F₁).map (Φ c0) := by
        rw [List.map_flatMap]
        apply List.flatMap_congr
        intro r hr
        rw [List.mem_range] at hr
        have hidx_lt : idxFwd r < crs₂.length := by
          dsimp only [idxFwd]; rw [dif_pos hr]
          exact (σ_cr ⟨r, Nat.lt_of_lt_of_eq (Nat.lt_add_right 2 hr) h_cr.symm⟩).isLt
        have hcrs₂_r : crs₂[idxFwd r]'hidx_lt = shiftCr (crs₁[r]'hr) := by
          dsimp only [idxFwd]
          have hfin_eq : idxFwd r =
              (σ_cr ⟨r, Nat.lt_of_lt_of_eq (Nat.lt_add_right 2 hr) h_cr.symm⟩).val := dif_pos hr
          have hget : crs₂[idxFwd r]'hidx_lt =
              crs₂[(σ_cr ⟨r, Nat.lt_of_lt_of_eq (Nat.lt_add_right 2 hr) h_cr.symm⟩).val]'
                (σ_cr ⟨r, Nat.lt_of_lt_of_eq (Nat.lt_add_right 2 hr) h_cr.symm⟩).isLt := by
            congr 1
          rw [hget]
          exact hσ_r r hr _
        dsimp only [F₂, F₁]
        rw [List.getElem?_eq_getElem hidx_lt, List.getElem?_eq_getElem hr, hcrs₂_r]
        exact hEmitShift c0 r hr
      have htail : ([idx_in.val, idx_out.val].flatMap F₂) =
          emitOne c0 idx_in.val cr_in ++ emitOne c0 idx_out.val cr_out := by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        dsimp only [F₂]
        rw [List.getElem?_eq_getElem idx_in.isLt, List.getElem?_eq_getElem idx_out.isLt,
            hcrs₂_in, hcrs₂_out]
      rw [hhead, htail, ← List.append_assoc]
    rw [hflat_eq] at hp_rng
    have hp_map₁ : (((List.range n).flatMap F₁).map (Φ c0)).Perm
        ((compCrossingEvents crs₁ c0).map (Φ c0)) := hp_sort₁.map (Φ c0)
    exact hp_sort₂.trans (hp_rng.trans (((hp_map₁.append_right _).append_right _)))
  
  have hMemEvs1 : ∀ (c0 : ℕ) (ev : ℝ × ℕ × ℕ × ℕ),
      ev ∈ compCrossingEvents crs₁ c0 →
      ∃ (r : ℕ) (_ : r < n) (k : ℕ) (s : ℝ),
        ev.1 = (k : ℝ) + s ∧ ev.2.1 = r ∧
        0 < s ∧ s < 1 ∧
        k < (polys₁.getD c0 []).length ∧
        (c0, k) ≠ (i.val, m) ∧
        (c0 = c_v ∧ k = k_in → s < s_in) ∧
        (c0 = c_v ∧ k = k_v → s_out < s) := by
    intro c0 ev hev
    have hev_raw : ev ∈ (List.range n).flatMap (fun r =>
        match crs₁[r]? with
        | none => []
        | some cr => emitOne c0 r cr) :=
      (List.mergeSort_perm _ _).subset hev
    rw [List.mem_flatMap] at hev_raw
    obtain ⟨r, hr_mem, hev_r⟩ := hev_raw
    rw [List.mem_range] at hr_mem
    rw [List.getElem?_eq_getElem hr_mem] at hev_r
    set cr₁ := crs₁[r]'hr_mem
    have hcr₁_mem : cr₁ ∈ crs₁ := List.getElem_mem hr_mem
    obtain ⟨_, hkU, _, hkO, hsU0, hsU1, hsO0, hsO1, _, _⟩ := hCat₁.2.1 cr₁ hcr₁_mem
    obtain ⟨hneU, hneO, _, _⟩ := hCrFwd cr₁ hcr₁_mem (hPolys1Avoid cr₁ hcr₁_mem)
    have hb_in := hExtBound_in cr₁ hcr₁_mem
    have hb_out := hExtBound_out cr₁ hcr₁_mem
    dsimp only [emitOne] at hev_r
    rcases List.mem_append.1 hev_r with hU | hO
    · by_cases hcU_b : (cr₁.cU == c0) = true
      · rw [if_pos hcU_b, List.mem_singleton] at hU
        have hcU : cr₁.cU = c0 := beq_iff_eq.1 hcU_b
        subst hU
        refine ⟨r, hr_mem, cr₁.kU, cr₁.sU, rfl, rfl, hsU0, hsU1, hcU ▸ hkU, hcU ▸ hneU, ?_, ?_⟩
        · rintro ⟨hc, hk⟩; exact hb_in.1 (Prod.ext (hcU.trans hc) hk)
        · rintro ⟨hc, hk⟩; exact hb_out.1 (Prod.ext (hcU.trans hc) hk)
      · rw [if_neg hcU_b] at hU; cases hU
    · by_cases hcO_b : (cr₁.cO == c0) = true
      · rw [if_pos hcO_b, List.mem_singleton] at hO
        have hcO : cr₁.cO = c0 := beq_iff_eq.1 hcO_b
        subst hO
        refine ⟨r, hr_mem, cr₁.kO, cr₁.sO, rfl, rfl, hsO0, hsO1, hcO ▸ hkO, hcO ▸ hneO, ?_, ?_⟩
        · rintro ⟨hc, hk⟩; exact hb_in.2 (Prod.ext (hcO.trans hc) hk)
        · rintro ⟨hc, hk⟩; exact hb_out.2 (Prod.ext (hcO.trans hc) hk)
      · rw [if_neg hcO_b] at hO; cases hO
  have hPortMapPhi : ∀ (c0 : ℕ) {L : List (ℝ × ℕ × ℕ × ℕ)},
      (∀ x ∈ L, x ∈ compCrossingEvents crs₁ c0) →
      (L.map (Φ c0)).map (r2EventPortPair rMap) = L.map (r2EventPortPair id) := by
    intro c0 L hsub
    rw [List.map_map]
    apply List.map_congr_left
    intro ev hev
    obtain ⟨r, hr, _, _, _, hr_eq, _, _, _, _, _, _⟩ := hMemEvs1 c0 ev (hsub ev hev)
    dsimp only [Function.comp_apply, r2EventPortPair, Φ, id]
    rw [hr_eq, hrMap_fwd r hr]
  have hPhiMono : ∀ (c0 : ℕ) (a₁ a₂ : ℝ × ℕ × ℕ × ℕ),
      a₁.1 < a₂.1 → (Φ c0 a₁).1 < (Φ c0 a₂).1 := by
    intro c0 a₁ a₂ hlt
    dsimp only [Φ]
    split_ifs with h1 h2
    · linarith
    · exact False.elim (h2 ⟨h1.1, le_of_lt (lt_of_le_of_lt h1.2 hlt)⟩)
    · linarith
    · exact hlt
  have hPwPhi : ∀ (c0 : ℕ) {L : List (ℝ × ℕ × ℕ × ℕ)},
      List.Pairwise (fun a b => a.1 < b.1) L →
      List.Pairwise (fun a b => a.1 < b.1) (L.map (Φ c0)) := by
    intro c0 L hpw
    exact List.pairwise_map.2 (hpw.imp (fun {a₁ a₂} h => hPhiMono c0 a₁ a₂ h))
  
  have hEqOfPermLt : ∀ {L₁ L₂ : List (ℝ × ℕ × ℕ × ℕ)},
      L₁.Perm L₂ →
      List.Pairwise (fun a b => a.1 < b.1) L₁ →
      List.Pairwise (fun a b => a.1 < b.1) L₂ →
      L₁ = L₂ := by
    intro L₁
    induction L₁ with
    | nil =>
        intro L₂ hp _ _
        exact hp.nil_eq
    | cons x xs ih =>
        intro L₂ hp hpw1 hpw2
        cases L₂ with
        | nil => cases hp.length_eq
        | cons y ys =>
            obtain ⟨hx_xs, hpw_xs⟩ := List.pairwise_cons.1 hpw1
            obtain ⟨hy_ys, hpw_ys⟩ := List.pairwise_cons.1 hpw2
            have hx_mem : x ∈ y :: ys := hp.subset List.mem_cons_self
            have hy_mem : y ∈ x :: xs := hp.symm.subset List.mem_cons_self
            have hxy : x = y := by
              rcases List.mem_cons.1 hx_mem with h | hx_in
              · exact h
              · rcases List.mem_cons.1 hy_mem with h | hy_in
                · exact h.symm
                · exact False.elim (lt_asymm (hx_xs y hy_in) (hy_ys x hx_in))
            subst hxy
            exact congrArg (List.cons x) (ih hp.cons_inv hpw_xs hpw_ys)
  have hSplitLt : ∀ (θ : ℝ) (L : List (ℝ × ℕ × ℕ × ℕ)),
      List.Pairwise (fun a b => a.1 < b.1) L →
      ∃ L₁ L₂ : List (ℝ × ℕ × ℕ × ℕ),
        L = L₁ ++ L₂ ∧
        List.Pairwise (fun a b => a.1 < b.1) L₁ ∧
        List.Pairwise (fun a b => a.1 < b.1) L₂ ∧
        (∀ x ∈ L₁, x.1 < θ) ∧
        (∀ x ∈ L₂, θ ≤ x.1) := by
    intro θ L
    induction L with
    | nil =>
        intro _
        exact ⟨[], [], rfl, List.Pairwise.nil, List.Pairwise.nil, by simp, by simp⟩
    | cons hd tl ih =>
        intro hpw
        obtain ⟨hhd, htl⟩ := List.pairwise_cons.1 hpw
        by_cases hlt : hd.1 < θ
        · obtain ⟨L₁, L₂, rfl, hpw1, hpw2, h1, h2⟩ := ih htl
          refine ⟨hd :: L₁, L₂, rfl, ?_, hpw2, ?_, h2⟩
          · exact List.pairwise_cons.2 ⟨fun z hz => hhd z (List.mem_append_left L₂ hz), hpw1⟩
          · intro z hz
            rcases List.mem_cons.1 hz with rfl | hzl
            · exact hlt
            · exact h1 z hzl
        · push_neg at hlt
          refine ⟨[], hd :: tl, rfl, List.Pairwise.nil, hpw, by simp, ?_⟩
          intro z hz
          rcases List.mem_cons.1 hz with rfl | hzt
          · exact hlt
          · exact le_of_lt (lt_of_le_of_lt hlt (hhd z hzt))
  have hPwSep : ∀ (θ : ℝ) {L₁ L₂ : List (ℝ × ℕ × ℕ × ℕ)},
      List.Pairwise (fun a b => a.1 < b.1) L₁ →
      List.Pairwise (fun a b => a.1 < b.1) L₂ →
      (∀ a ∈ L₁, a.1 ≤ θ) →
      (∀ b ∈ L₂, θ < b.1) →
      List.Pairwise (fun a b => a.1 < b.1) (L₁ ++ L₂) := by
    intro θ L₁ L₂ h1 h2 hle hlt
    exact List.pairwise_append.2 ⟨h1, h2, fun a ha b hb => lt_of_le_of_lt (hle a ha) (hlt b hb)⟩
  have hPermSwapMid : ∀ {α : Type} (X Y Z : List α),
      (X ++ Y ++ Z).Perm (X ++ Z ++ Y) := by
    intro α X Y Z
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left X List.perm_append_comm
  have hPermWrap : ∀ {α : Type} (M : List α) (x y : α),
      (M ++ [x, y]).Perm ([y] ++ M ++ [x]) := by
    intro α M x y
    have h1 : (M ++ [x, y]).Perm (M ++ [y, x]) :=
      List.Perm.append_left M (List.Perm.swap y x [])
    have h2 : M ++ [y, x] = (M ++ [y]) ++ [x] := (List.append_assoc M [y] [x]).symm
    have h3 : ((M ++ [y]) ++ [x]).Perm (([y] ++ M) ++ [x]) :=
      List.Perm.append_right [x] List.perm_append_comm
    rw [h2] at h1
    exact h1.trans h3
  
  let e_tri_in : ℝ × ℕ × ℕ × ℕ :=
    ((k_tri_in : ℝ) + t_in, idx_in.val,
     if corOver then 0 else (if cr_in.isPos then 3 else 1),
     if corOver then 2 else (if cr_in.isPos then 1 else 3))
  let e_tri_out : ℝ × ℕ × ℕ × ℕ :=
    ((k_tri_out : ℝ) + t_out, idx_out.val,
     if corOver then 0 else (if cr_out.isPos then 3 else 1),
     if corOver then 2 else (if cr_out.isPos then 1 else 3))
  let e_cor_in : ℝ × ℕ × ℕ × ℕ :=
    ((k_in' : ℝ) + s_in, idx_in.val,
     if corOver then (if cr_in.isPos then 3 else 1) else 0,
     if corOver then (if cr_in.isPos then 1 else 3) else 2)
  let e_cor_out : ℝ × ℕ × ℕ × ℕ :=
    ((k_v' : ℝ) + s_out, idx_out.val,
     if corOver then (if cr_out.isPos then 3 else 1) else 0,
     if corOver then (if cr_out.isPos then 1 else 3) else 2)
  let triInFirst : Bool :=
    @decide ((k_tri_in : ℝ) + t_in < (k_tri_out : ℝ) + t_out) (Classical.propDecidable _)
  let evs_tri_sorted : List (ℝ × ℕ × ℕ × ℕ) :=
    if triInFirst then [e_tri_in, e_tri_out] else [e_tri_out, e_tri_in]
  let corPosFirst : Bool := cr_in.isPos
  let triPosFirst : Bool := if triInFirst then cr_in.isPos else cr_out.isPos
  let oPosFirst : Bool := if corOver then corPosFirst else triPosFirst
  let uPosFirst : Bool := if corOver then triPosFirst else corPosFirst
  let pO := bigonPortO n oPosFirst
  let pU := bigonPortU n uPosFirst
  let passO : List (ℕ × ℕ) := [(pO.1, pO.2.1), (pO.2.2.1, pO.2.2.2)]
  let passU : List (ℕ × ℕ) := [(pU.1, pU.2.1), (pU.2.2.1, pU.2.2.2)]
  let pass_cor : List (ℕ × ℕ) := [e_cor_in, e_cor_out].map (r2EventPortPair rMap)
  let pass_tri : List (ℕ × ℕ) := evs_tri_sorted.map (r2EventPortPair rMap)
  have hPass_cor_eq : pass_cor = (if corOver then passO else passU) := by
    dsimp only [pass_cor, passO, passU, pO, pU, bigonPortO, bigonPortU,
      oPosFirst, uPosFirst, corPosFirst, e_cor_in, e_cor_out, r2EventPortPair, List.map]
    rw [hrMap_in, hrMap_out, hcr_out_isPos]
    cases corOver <;> cases cr_in.isPos <;> simp <;> omega
  have hPass_tri_eq : pass_tri = (if corOver then passU else passO) := by
    by_cases hTF : triInFirst = true
    · dsimp only [pass_tri, evs_tri_sorted, passO, passU, pO, pU, bigonPortO, bigonPortU,
        oPosFirst, uPosFirst, triPosFirst]
      rw [if_pos hTF, if_pos hTF]
      dsimp only [List.map, e_tri_in, e_tri_out, r2EventPortPair]
      rw [hrMap_in, hrMap_out, hcr_out_isPos]
      cases corOver <;> cases cr_in.isPos <;> simp <;> omega
    · dsimp only [pass_tri, evs_tri_sorted, passO, passU, pO, pU, bigonPortO, bigonPortU,
        oPosFirst, uPosFirst, triPosFirst]
      rw [if_neg hTF, if_neg hTF]
      dsimp only [List.map, e_tri_in, e_tri_out, r2EventPortPair]
      rw [hrMap_in, hrMap_out, hcr_out_isPos]
      cases corOver <;> cases cr_in.isPos <;> simp <;> omega
  have hTriSorted_pw : List.Pairwise (fun a b => a.1 < b.1) evs_tri_sorted := by
    by_cases hTF : triInFirst = true
    · have hlt : (k_tri_in : ℝ) + t_in < (k_tri_out : ℝ) + t_out :=
        @of_decide_eq_true _ (Classical.propDecidable _) hTF
      dsimp only [evs_tri_sorted]
      rw [if_pos hTF]
      simp [e_tri_in, e_tri_out, hlt]
    · have hFF : triInFirst = false := Bool.eq_false_iff.2 hTF
      have hge : ¬((k_tri_in : ℝ) + t_in < (k_tri_out : ℝ) + t_out) :=
        @of_decide_eq_false _ (Classical.propDecidable _) hFF
      have hgt : (k_tri_out : ℝ) + t_out < (k_tri_in : ℝ) + t_in :=
        lt_of_le_of_ne (le_of_not_gt hge) hτ_tri_ne.symm
      dsimp only [evs_tri_sorted]
      rw [if_neg hTF]
      simp [e_tri_in, e_tri_out, hgt]
  have hTriSorted_bounds : ∀ x ∈ evs_tri_sorted, (m : ℝ) < x.1 ∧ x.1 < (m : ℝ) + 2 := by
    intro x hx
    have hmem : x = e_tri_in ∨ x = e_tri_out := by
      dsimp only [evs_tri_sorted] at hx
      by_cases hTF : triInFirst = true
      · rw [if_pos hTF] at hx
        simpa using hx
      · rw [if_neg hTF] at hx
        have hx' : x = e_tri_out ∨ x = e_tri_in := by simpa using hx
        exact hx'.symm
    rcases hmem with rfl | rfl
    · dsimp only [e_tri_in, k_tri_in]
      cases inIsAB <;> simp only [↓reduceIte, Bool.false_eq_true] <;> push_cast <;>
        constructor <;> linarith
    · dsimp only [e_tri_out, k_tri_out]
      cases outIsAB <;> simp only [↓reduceIte, Bool.false_eq_true] <;> push_cast <;>
        constructor <;> linarith
  have hTriSorted_perm : ([e_tri_in, e_tri_out]).Perm evs_tri_sorted := by
    dsimp only [evs_tri_sorted]
    by_cases hTF : triInFirst = true
    · rw [if_pos hTF]
    · rw [if_neg hTF]
      exact List.Perm.swap e_tri_out e_tri_in []
  
  have hEmitLocal_other : ∀ c0 : ℕ, c0 ≠ cO → c0 ≠ cU →
      emitOne c0 idx_in.val cr_in ++ emitOne c0 idx_out.val cr_out = [] := by
    intro c0 hneO hneU
    have hbU : (cU == c0) = false := beq_eq_false_iff_ne.2 (Ne.symm hneU)
    have hbO : (cO == c0) = false := beq_eq_false_iff_ne.2 (Ne.symm hneO)
    dsimp only [emitOne]
    rw [hcr_in_cU, hcr_in_cO, hcr_out_cU, hcr_out_cO, hbU, hbO]
    simp
  have hEmitLocal_tri_sep : c_v ≠ i.val →
      (emitOne i.val idx_in.val cr_in ++ emitOne i.val idx_out.val cr_out).Perm evs_tri_sorted := by
    intro hne_cv
    suffices h1 : emitOne i.val idx_in.val cr_in ++ emitOne i.val idx_out.val cr_out =
        [e_tri_in, e_tri_out] by
      rw [h1]; exact hTriSorted_perm
    dsimp only [emitOne, e_tri_in, e_tri_out]
    rw [hcr_in_cU, hcr_in_cO, hcr_out_cU, hcr_out_cO,
        hcr_in_kU, hcr_in_sU, hcr_in_kO, hcr_in_sO,
        hcr_out_kU, hcr_out_sU, hcr_out_kO, hcr_out_sO]
    cases hCO : corOver
    · have hcU_ne : (cU == i.val) = false := by simp [cU, hCO, hne_cv]
      have hcO_eq : (cO == i.val) = true := by simp [cO, hCO]
      rw [hcU_ne, hcO_eq]; simp
    · have hcU_eq : (cU == i.val) = true := by simp [cU, hCO]
      have hcO_ne : (cO == i.val) = false := by simp [cO, hCO, hne_cv]
      rw [hcU_eq, hcO_ne]; simp
  have hEmitLocal_cor_sep : c_v ≠ i.val →
      emitOne c_v idx_in.val cr_in ++ emitOne c_v idx_out.val cr_out = [e_cor_in, e_cor_out] := by
    intro hne_cv
    dsimp only [emitOne, e_cor_in, e_cor_out]
    rw [hcr_in_cU, hcr_in_cO, hcr_out_cU, hcr_out_cO,
        hcr_in_kU, hcr_in_sU, hcr_in_kO, hcr_in_sO,
        hcr_out_kU, hcr_out_sU, hcr_out_kO, hcr_out_sO]
    cases hCO : corOver
    · have hcU_eq : (cU == c_v) = true := by simp [cU, hCO]
      have hcO_ne : (cO == c_v) = false := by simp [cO, hCO, Ne.symm hne_cv]
      rw [hcU_eq, hcO_ne]; simp
    · have hcU_ne : (cU == c_v) = false := by simp [cU, hCO, Ne.symm hne_cv]
      have hcO_eq : (cO == c_v) = true := by simp [cO, hCO]
      rw [hcU_ne, hcO_eq]; simp
  have hEmitLocal_same : c_v = i.val →
      (emitOne i.val idx_in.val cr_in ++ emitOne i.val idx_out.val cr_out).Perm
        (evs_tri_sorted ++ [e_cor_in, e_cor_out]) := by
    intro heq_cv
    have hcU_eq : (cU == i.val) = true := by dsimp only [cU]; rw [heq_cv]; cases corOver <;> simp
    have hcO_eq : (cO == i.val) = true := by dsimp only [cO]; rw [heq_cv]; cases corOver <;> simp
    have h4 : (emitOne i.val idx_in.val cr_in ++ emitOne i.val idx_out.val cr_out).Perm
        ([e_tri_in, e_tri_out] ++ [e_cor_in, e_cor_out]) := by
      by_cases hCO : corOver = true
      · have hlhs : emitOne i.val idx_in.val cr_in ++ emitOne i.val idx_out.val cr_out =
            [e_tri_in, e_cor_in, e_tri_out, e_cor_out] := by
          dsimp only [emitOne, e_tri_in, e_tri_out, e_cor_in, e_cor_out]
          rw [hcr_in_cU, hcr_in_cO, hcr_out_cU, hcr_out_cO, hcU_eq, hcO_eq,
              hcr_in_kU, hcr_in_sU, hcr_in_kO, hcr_in_sO,
              hcr_out_kU, hcr_out_sU, hcr_out_kO, hcr_out_sO, hCO]
          simp
        rw [hlhs]
        exact List.Perm.cons _ (List.Perm.swap _ _ _)
      · have hCO_f : corOver = false := Bool.eq_false_iff.2 hCO
        have hlhs : emitOne i.val idx_in.val cr_in ++ emitOne i.val idx_out.val cr_out =
            [e_cor_in, e_tri_in, e_cor_out, e_tri_out] := by
          dsimp only [emitOne, e_tri_in, e_tri_out, e_cor_in, e_cor_out]
          rw [hcr_in_cU, hcr_in_cO, hcr_out_cU, hcr_out_cO, hcU_eq, hcO_eq,
              hcr_in_kU, hcr_in_sU, hcr_in_kO, hcr_in_sO,
              hcr_out_kU, hcr_out_sU, hcr_out_kO, hcr_out_sO, hCO_f]
          simp
        rw [hlhs]
        have hp1 : ([e_cor_in, e_tri_in, e_cor_out, e_tri_out]).Perm
            [e_tri_in, e_cor_in, e_cor_out, e_tri_out] := List.Perm.swap _ _ _
        have hp2 : ([e_tri_in, e_cor_in, e_cor_out, e_tri_out]).Perm
            [e_tri_in, e_cor_in, e_tri_out, e_cor_out] :=
          List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))
        have hp3 : ([e_tri_in, e_cor_in, e_tri_out, e_cor_out]).Perm
            [e_tri_in, e_tri_out, e_cor_in, e_cor_out] :=
          List.Perm.cons _ (List.Perm.swap _ _ _)
        exact hp1.trans (hp2.trans hp3)
    exact h4.trans (hTriSorted_perm.append_right _)
  
  have hPhi_i_bounds : ∀ ev ∈ compCrossingEvents crs₁ i.val,
      (ev.1 < (m : ℝ) → (Φ i.val ev).1 = ev.1) ∧
      ((m : ℝ) ≤ ev.1 → (m : ℝ) + 2 < (Φ i.val ev).1) := by
    intro ev hev
    obtain ⟨_, _, k, s, hev1, _, hs0, hs1, _, hne_im, _, _⟩ := hMemEvs1 i.val ev hev
    have hkm : k ≠ m := fun hk => hne_im (Prod.ext rfl hk)
    constructor
    · intro hlt
      dsimp only [Φ]
      rw [if_neg (fun h => not_le_of_gt hlt h.2)]
    · intro hge
      dsimp only [Φ]
      rw [if_pos ⟨rfl, hge⟩]
      have hmk : m < k := by
        by_contra hle
        have hlt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hle) hkm
        have h1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
        linarith
      have h1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
      linarith
  have hPhi_cv_time : ∀ ev ∈ compCrossingEvents crs₁ c_v,
      (k_v = 0 → e_cor_out.1 < (Φ c_v ev).1 ∧ (Φ c_v ev).1 < e_cor_in.1) ∧
      (0 < k_v →
        (ev.1 < (k_v : ℝ) → (Φ c_v ev).1 < e_cor_in.1) ∧
        ((k_v : ℝ) ≤ ev.1 → e_cor_out.1 < (Φ c_v ev).1)) := by
    intro ev hev
    obtain ⟨_, _, k, s, hev1, _, hs0, hs1, hk_lt, hne_im, hbin, hbout⟩ := hMemEvs1 c_v ev hev
    have hk_lt_N₁ : k < N₁ := hk_lt
    have hphi1 : (Φ c_v ev).1 = ((shiftTriEdge i.val m c_v k : ℕ) : ℝ) + s := by
      dsimp only [Φ]
      rw [hev1, ← hShiftTime c_v k s hs0 hs1 hne_im]
    have hlow : k ≤ k_in → (Φ c_v ev).1 < e_cor_in.1 := by
      intro hle
      rw [hphi1]; dsimp only [e_cor_in]
      rcases lt_or_eq_of_le hle with hlt | rfl
      · have hsh := hShiftStrictMono c_v k k_in hlt
        have h1 : ((shiftTriEdge i.val m c_v k : ℕ) : ℝ) + 1 ≤ (k_in' : ℝ) := by exact_mod_cast hsh
        linarith
      · have hs_lt := hbin ⟨rfl, rfl⟩
        dsimp only [k_in']; linarith
    have hhigh : k_v ≤ k → e_cor_out.1 < (Φ c_v ev).1 := by
      intro hge
      rw [hphi1]; dsimp only [e_cor_out]
      rcases lt_or_eq_of_le hge with hgt | h_eq
      · have hsh := hShiftStrictMono c_v k_v k hgt
        have h1 : (k_v' : ℝ) + 1 ≤ ((shiftTriEdge i.val m c_v k : ℕ) : ℝ) := by exact_mod_cast hsh
        linarith
      · subst h_eq
        have hs_gt := hbout ⟨rfl, rfl⟩
        dsimp only [k_v']; linarith
    refine ⟨?_, ?_⟩
    · intro hkv0
      have hkin_eq : k_in = N₁ - 1 := by
        dsimp only [k_in]; rw [hkv0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      exact ⟨hhigh (by omega), hlow (by omega)⟩
    · intro hkv_pos
      have hkin_eq : k_in = k_v - 1 := by
        dsimp only [k_in]
        have h1 : k_v + N₁ - 1 = (k_v - 1) + N₁ := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨?_, ?_⟩
      · intro hlt
        apply hlow
        have hk_lt_kv : k < k_v := by
          by_contra hge
          have h1 : (k_v : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hge)
          linarith
        omega
      · intro hge
        apply hhigh
        by_contra hlt_kv
        have h1 : (k : ℝ) + 1 ≤ (k_v : ℝ) := by exact_mod_cast (Nat.lt_of_not_le hlt_kv)
        linarith
  
  refine ⟨hReg₁.1.1, hlen₁₂.symm, hCat₁, hCat₂, hFreeGerm,
    h_cr, σ_cr, cO, cU, oPosFirst, uPosFirst, hcO_lt, hcU_lt, ?_, ?_, ?_, ?_⟩
  · 
    intro r
    have hr₂ : r.val < crs₂.length :=
      Nat.lt_of_lt_of_eq (Nat.lt_add_right 2 r.isLt) h_cr.symm
    have hcr_b_eq : crs₂[(σ_cr ⟨r.val, hr₂⟩).val]'(σ_cr ⟨r.val, hr₂⟩).isLt =
        shiftCr (crs₁[r.val]'r.isLt) := hσ_r r.val r.isLt hr₂
    have hcr_s_mem : crs₁[r.val]'r.isLt ∈ crs₁ := List.getElem_mem r.isLt
    have hblk := (hCrFwd (crs₁[r.val]'r.isLt) hcr_s_mem
      (hPolys1Avoid (crs₁[r.val]'r.isLt) hcr_s_mem)).2.2.2
    dsimp only
    rw [hcr_b_eq]
    exact ⟨rfl, rfl, rfl, hblk⟩
  · 
    dsimp only
    rw [hσ_pos hn_lt]
    exact ⟨hcr_pos_props.2.2.1, hcr_pos_props.2.2.2.1, hcr_pos_props.2.2.2.2⟩
  · 
    dsimp only
    rw [hσ_neg hn1_lt]
    exact ⟨hcr_neg_props.2.2.1, hcr_neg_props.2.2.2.1, hcr_neg_props.2.2.2.2⟩
  · 
    let ports_s : ℕ → List (ℕ × ℕ) := fun c0 =>
      (compCrossingEvents crs₁ c0).map (r2EventPortPair id)
    let ports_b : ℕ → List (ℕ × ℕ) := fun c0 =>
      (compCrossingEvents crs₂ c0).map (r2EventPortPair rMap)
    change (∀ c0 < polys₁.length, c0 ≠ cO → c0 ≠ cU → ports_b c0 = ports_s c0) ∧
      ((cO ≠ cU ∧
        (∃ A_p B_p : List (ℕ × ℕ), ports_s cO = A_p ++ B_p ∧
          IsCyclicPortRot (A_p ++ passO ++ B_p) (ports_b cO)) ∧
        (∃ A_p B_p : List (ℕ × ℕ), ports_s cU = A_p ++ B_p ∧
          IsCyclicPortRot (A_p ++ passU ++ B_p) (ports_b cU))) ∨
       (cO = cU ∧
        ∃ A_p B_p C_p : List (ℕ × ℕ), ports_s cO = A_p ++ B_p ++ C_p ∧
          (IsCyclicPortRot (A_p ++ passO ++ B_p ++ passU ++ C_p) (ports_b cO) ∨
           IsCyclicPortRot (A_p ++ passU ++ B_p ++ passO ++ C_p) (ports_b cO))))
    refine ⟨?_, ?_⟩
    · 
      intro c0 hc0 hneO hneU
      have hp := hEvsPerm c0
      rw [List.append_assoc, hEmitLocal_other c0 hneO hneU, List.append_nil] at hp
      have hpw2 := hCat₂.2.2.2.2 c0 (hlen₁₂ ▸ hc0)
      have hpw1 : List.Pairwise (fun a b => a.1 < b.1)
          ((compCrossingEvents crs₁ c0).map (Φ c0)) :=
        hPwPhi c0 (hCat₁.2.2.2.2 c0 hc0)
      have hevs_eq : compCrossingEvents crs₂ c0 = (compCrossingEvents crs₁ c0).map (Φ c0) :=
        hEqOfPermLt hp hpw2 hpw1
      dsimp only [ports_b, ports_s]
      rw [hevs_eq]
      exact hPortMapPhi c0 (fun _ hx => hx)
    · have hRotEq : ∀ {xs ys : List (ℕ × ℕ)}, ys = xs → IsCyclicPortRot xs ys := by
        intro xs ys h; exact ⟨[], xs, rfl, by rw [h, List.append_nil]⟩
      by_cases hcv_ne : c_v ≠ i.val
      · 
        left
        have hcO_ne_cU : cO ≠ cU := by
          dsimp only [cO, cU]; cases corOver <;> simp [hcv_ne, Ne.symm hcv_ne]
        
        have hSplice_i : ∃ A_p B_p : List (ℕ × ℕ),
            ports_s i.val = A_p ++ B_p ∧
            IsCyclicPortRot (A_p ++ pass_tri ++ B_p) (ports_b i.val) := by
          obtain ⟨E₁, E₂, hE_eq, hpwE₁, hpwE₂, hE₁_lt, hE₂_ge⟩ :=
            hSplitLt (m : ℝ) (compCrossingEvents crs₁ i.val) (hCat₁.2.2.2.2 i.val i.isLt)
          have hsub₁ : ∀ x ∈ E₁, x ∈ compCrossingEvents crs₁ i.val := by
            rw [hE_eq]; exact fun x hx => List.mem_append_left E₂ hx
          have hsub₂ : ∀ x ∈ E₂, x ∈ compCrossingEvents crs₁ i.val := by
            rw [hE_eq]; exact fun x hx => List.mem_append_right E₁ hx
          set rhs := E₁.map (Φ i.val) ++ evs_tri_sorted ++ E₂.map (Φ i.val)
          have hperm_rhs : (compCrossingEvents crs₂ i.val).Perm rhs := by
            have hp := hEvsPerm i.val
            rw [List.append_assoc] at hp
            have hp2 := hp.trans ((hEmitLocal_tri_sep hcv_ne).append_left _)
            rw [hE_eq, List.map_append] at hp2
            exact hp2.trans (hPermSwapMid _ _ _)
          have hpw_E₁m : List.Pairwise (fun a b => a.1 < b.1) (E₁.map (Φ i.val)) := hPwPhi i.val hpwE₁
          have hpw_E₂m : List.Pairwise (fun a b => a.1 < b.1) (E₂.map (Φ i.val)) := hPwPhi i.val hpwE₂
          have hpw_12 : List.Pairwise (fun a b => a.1 < b.1) (E₁.map (Φ i.val) ++ evs_tri_sorted) := by
            apply hPwSep (m : ℝ) hpw_E₁m hTriSorted_pw
            · intro z hz
              obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz
              rw [(hPhi_i_bounds ev (hsub₁ ev hev)).1 (hE₁_lt ev hev)]
              exact le_of_lt (hE₁_lt ev hev)
            · exact fun z hz => (hTriSorted_bounds z hz).1
          have hpw_rhs : List.Pairwise (fun a b => a.1 < b.1) rhs := by
            apply hPwSep ((m : ℝ) + 2) hpw_12 hpw_E₂m
            · intro z hz
              rcases List.mem_append.1 hz with hz1 | hz2
              · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz1
                rw [(hPhi_i_bounds ev (hsub₁ ev hev)).1 (hE₁_lt ev hev)]
                have := hE₁_lt ev hev; linarith
              · exact le_of_lt (hTriSorted_bounds z hz2).2
            · intro z hz
              obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz
              exact (hPhi_i_bounds ev (hsub₂ ev hev)).2 (hE₂_ge ev hev)
          have hevs_eq : compCrossingEvents crs₂ i.val = rhs :=
            hEqOfPermLt hperm_rhs (hCat₂.2.2.2.2 i.val hi₂_lt) hpw_rhs
          refine ⟨E₁.map (r2EventPortPair id), E₂.map (r2EventPortPair id), ?_, ?_⟩
          · dsimp only [ports_s]; rw [hE_eq, List.map_append]
          · apply hRotEq
            dsimp only [ports_b, rhs, pass_tri] at hevs_eq ⊢
            rw [hevs_eq, List.map_append, List.map_append,
                hPortMapPhi i.val hsub₁, hPortMapPhi i.val hsub₂]
        
        have hSplice_cv : ∃ A_p B_p : List (ℕ × ℕ),
            ports_s c_v = A_p ++ B_p ∧
            IsCyclicPortRot (A_p ++ pass_cor ++ B_p) (ports_b c_v) := by
          have hp_base : (compCrossingEvents crs₂ c_v).Perm
              ((compCrossingEvents crs₁ c_v).map (Φ c_v) ++ [e_cor_in, e_cor_out]) := by
            have hp := hEvsPerm c_v
            rw [List.append_assoc, hEmitLocal_cor_sep hcv_ne] at hp
            exact hp
          by_cases hkv0 : k_v = 0
          · 
            set rhs := [e_cor_out] ++ (compCrossingEvents crs₁ c_v).map (Φ c_v) ++ [e_cor_in]
            have hperm_rhs : (compCrossingEvents crs₂ c_v).Perm rhs :=
              hp_base.trans (hPermWrap _ _ _)
            have hk_v'_0 : k_v' = 0 := by
              dsimp only [k_v', shiftTriEdge]
              rw [if_neg (fun h => hcv_ne h.1), hkv0]
            have hk_in'_eq : k_in' = N₁ - 1 := by
              dsimp only [k_in', shiftTriEdge, k_in]
              rw [if_neg (fun h => hcv_ne h.1), hkv0, Nat.zero_add]
              exact Nat.mod_eq_of_lt (by omega)
            have hcor_out_lt_in : e_cor_out.1 < e_cor_in.1 := by
              dsimp only [e_cor_out, e_cor_in]
              rw [hk_v'_0, hk_in'_eq]
              have hN1 : (2 : ℝ) ≤ ((N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N₁ - 1 by omega)
              push_cast; linarith
            have hpw_mid : List.Pairwise (fun a b => a.1 < b.1)
                ((compCrossingEvents crs₁ c_v).map (Φ c_v)) :=
              hPwPhi c_v (hCat₁.2.2.2.2 c_v hc_v)
            have hpw_left : List.Pairwise (fun a b => a.1 < b.1)
                ([e_cor_out] ++ (compCrossingEvents crs₁ c_v).map (Φ c_v)) := by
              apply hPwSep e_cor_out.1 (List.pairwise_singleton _ _) hpw_mid
              · simp
              · intro z hz
                obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz
                exact ((hPhi_cv_time ev hev).1 hkv0).1
            have hpw_rhs : List.Pairwise (fun a b => a.1 < b.1) rhs := by
              apply List.pairwise_append.2 ⟨hpw_left, List.pairwise_singleton _ _, ?_⟩
              intro z hz w hw
              rw [List.mem_singleton] at hw; subst hw
              rcases List.mem_append.1 hz with hz1 | hz2
              · rw [List.mem_singleton] at hz1; subst hz1; exact hcor_out_lt_in
              · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz2
                exact ((hPhi_cv_time ev hev).1 hkv0).2
            have hevs_eq : compCrossingEvents crs₂ c_v = rhs :=
              hEqOfPermLt hperm_rhs (hCat₂.2.2.2.2 c_v hcv₂_lt) hpw_rhs
            refine ⟨ports_s c_v, [], by simp, ?_⟩
            refine ⟨ports_s c_v ++ [r2EventPortPair rMap e_cor_in],
              [r2EventPortPair rMap e_cor_out], ?_, ?_⟩
            · dsimp only [pass_cor, List.map]; simp [List.append_assoc]
            · dsimp only [ports_b, ports_s, rhs] at hevs_eq ⊢
              rw [hevs_eq, List.map_append, List.map_append,
                  hPortMapPhi c_v (fun _ hx => hx)]
              simp [List.append_assoc]
          · 
            have hkv_pos : 0 < k_v := Nat.pos_of_ne_zero hkv0
            obtain ⟨E₁, E₂, hE_eq, hpwE₁, hpwE₂, hE₁_lt, hE₂_ge⟩ :=
              hSplitLt (k_v : ℝ) (compCrossingEvents crs₁ c_v) (hCat₁.2.2.2.2 c_v hc_v)
            have hsub₁ : ∀ x ∈ E₁, x ∈ compCrossingEvents crs₁ c_v := by
              rw [hE_eq]; exact fun x hx => List.mem_append_left E₂ hx
            have hsub₂ : ∀ x ∈ E₂, x ∈ compCrossingEvents crs₁ c_v := by
              rw [hE_eq]; exact fun x hx => List.mem_append_right E₁ hx
            set rhs := E₁.map (Φ c_v) ++ [e_cor_in, e_cor_out] ++ E₂.map (Φ c_v)
            have hperm_rhs : (compCrossingEvents crs₂ c_v).Perm rhs := by
              rw [hE_eq, List.map_append] at hp_base
              exact hp_base.trans (hPermSwapMid _ _ _)
            have hkin_lt_kv : k_in < k_v := by
              dsimp only [k_in]
              have h1 : k_v + N₁ - 1 = (k_v - 1) + N₁ := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
            have hkin'_lt_kv' : k_in' < k_v' := hShiftStrictMono c_v k_in k_v hkin_lt_kv
            have hcor_in_lt_out : e_cor_in.1 < e_cor_out.1 := by
              dsimp only [e_cor_in, e_cor_out]
              have h1 : (k_in' : ℝ) + 1 ≤ (k_v' : ℝ) := by exact_mod_cast hkin'_lt_kv'
              linarith
            have hpw_cor : List.Pairwise (fun a b => a.1 < b.1) [e_cor_in, e_cor_out] := by
              simp [hcor_in_lt_out]
            have hpw_E₁m : List.Pairwise (fun a b => a.1 < b.1) (E₁.map (Φ c_v)) := hPwPhi c_v hpwE₁
            have hpw_E₂m : List.Pairwise (fun a b => a.1 < b.1) (E₂.map (Φ c_v)) := hPwPhi c_v hpwE₂
            have hpw_12 : List.Pairwise (fun a b => a.1 < b.1)
                (E₁.map (Φ c_v) ++ [e_cor_in, e_cor_out]) := by
              apply List.pairwise_append.2 ⟨hpw_E₁m, hpw_cor, ?_⟩
              intro z hz w hw
              obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz
              have hz_lt := ((hPhi_cv_time ev (hsub₁ ev hev)).2 hkv_pos).1 (hE₁_lt ev hev)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact hz_lt
              · exact lt_trans hz_lt hcor_in_lt_out
            have hpw_rhs : List.Pairwise (fun a b => a.1 < b.1) rhs := by
              apply hPwSep e_cor_out.1 hpw_12 hpw_E₂m
              · intro z hz
                rcases List.mem_append.1 hz with hz1 | hz2
                · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz1
                  exact le_of_lt (lt_trans (((hPhi_cv_time ev (hsub₁ ev hev)).2 hkv_pos).1 (hE₁_lt ev hev)) hcor_in_lt_out)
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
                  rcases hz2 with rfl | rfl
                  · exact le_of_lt hcor_in_lt_out
                  · exact le_refl _
              · intro z hz
                obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz
                exact ((hPhi_cv_time ev (hsub₂ ev hev)).2 hkv_pos).2 (hE₂_ge ev hev)
            have hevs_eq : compCrossingEvents crs₂ c_v = rhs :=
              hEqOfPermLt hperm_rhs (hCat₂.2.2.2.2 c_v hcv₂_lt) hpw_rhs
            refine ⟨E₁.map (r2EventPortPair id), E₂.map (r2EventPortPair id), ?_, ?_⟩
            · dsimp only [ports_s]; rw [hE_eq, List.map_append]
            · apply hRotEq
              dsimp only [ports_b, rhs, pass_cor] at hevs_eq ⊢
              rw [hevs_eq, List.map_append, List.map_append,
                  hPortMapPhi c_v hsub₁, hPortMapPhi c_v hsub₂]
        refine ⟨hcO_ne_cU, ?_, ?_⟩
        · dsimp only [cO]
          cases hCO : corOver
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hp_eq : pass_tri = passO := by rw [hPass_tri_eq, hCO]; rfl
            rw [← hp_eq]; exact hSplice_i
          · simp only [↓reduceIte]
            have hp_eq : pass_cor = passO := by rw [hPass_cor_eq, hCO]; rfl
            rw [← hp_eq]; exact hSplice_cv
        · dsimp only [cU]
          cases hCO : corOver
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hp_eq : pass_cor = passU := by rw [hPass_cor_eq, hCO]; rfl
            rw [← hp_eq]; exact hSplice_cv
          · simp only [↓reduceIte]
            have hp_eq : pass_tri = passU := by rw [hPass_tri_eq, hCO]; rfl
            rw [← hp_eq]; exact hSplice_i
      · 
        push_neg at hcv_ne
        right
        have hcO_eq_i : cO = i.val := by dsimp only [cO]; rw [hcv_ne]; cases corOver <;> rfl
        have hcU_eq_i : cU = i.val := by dsimp only [cU]; rw [hcv_ne]; cases corOver <;> rfl
        refine ⟨hcO_eq_i.trans hcU_eq_i.symm, ?_⟩
        rw [hcO_eq_i]
        have hp_base : (compCrossingEvents crs₂ i.val).Perm
            ((compCrossingEvents crs₁ i.val).map (Φ i.val) ++
              evs_tri_sorted ++ [e_cor_in, e_cor_out]) := by
          have hp := hEvsPerm i.val
          rw [List.append_assoc] at hp
          have hp2 := hp.trans ((hEmitLocal_same hcv_ne).append_left _)
          simpa only [List.append_assoc] using hp2
        have hN₁_eq_P₁ : N₁ = P₁.length := by dsimp only [N₁, Pv, P₁]; rw [hcv_ne]
        have hkv_noninc : k_v ≠ m - 1 ∧ k_v ≠ m ∧ k_v ≠ m + 1 := by
          refine ⟨fun h => hBg_out.2.2.1 (Prod.ext hcv_ne h),
                  fun h => hBg_out.2.2.2.1 (Prod.ext hcv_ne h),
                  fun h => hBg_out.2.2.2.2 (Prod.ext hcv_ne h)⟩
        have hkin_noninc : k_in ≠ m - 1 ∧ k_in ≠ m ∧ k_in ≠ m + 1 := by
          refine ⟨fun h => hBg_in.2.2.1 (Prod.ext hcv_ne h),
                  fun h => hBg_in.2.2.2.1 (Prod.ext hcv_ne h),
                  fun h => hBg_in.2.2.2.2 (Prod.ext hcv_ne h)⟩
        
        have hCorTriDisj : ∀ (A_p B_p C_p : List (ℕ × ℕ)),
            IsCyclicPortRot (A_p ++ pass_cor ++ B_p ++ pass_tri ++ C_p) (ports_b i.val) →
            IsCyclicPortRot (A_p ++ passO ++ B_p ++ passU ++ C_p) (ports_b i.val) ∨
            IsCyclicPortRot (A_p ++ passU ++ B_p ++ passO ++ C_p) (ports_b i.val) := by
          intro A_p B_p C_p hrot
          cases hCO : corOver
          · right
            have h1 : pass_cor = passU := by rw [hPass_cor_eq, hCO]; rfl
            have h2 : pass_tri = passO := by rw [hPass_tri_eq, hCO]; rfl
            rw [← h1, ← h2]; exact hrot
          · left
            have h1 : pass_cor = passO := by rw [hPass_cor_eq, hCO]; rfl
            have h2 : pass_tri = passU := by rw [hPass_tri_eq, hCO]; rfl
            rw [← h1, ← h2]; exact hrot
        have hTriCorDisj : ∀ (A_p B_p C_p : List (ℕ × ℕ)),
            IsCyclicPortRot (A_p ++ pass_tri ++ B_p ++ pass_cor ++ C_p) (ports_b i.val) →
            IsCyclicPortRot (A_p ++ passO ++ B_p ++ passU ++ C_p) (ports_b i.val) ∨
            IsCyclicPortRot (A_p ++ passU ++ B_p ++ passO ++ C_p) (ports_b i.val) := by
          intro A_p B_p C_p hrot
          cases hCO : corOver
          · left
            have h1 : pass_tri = passO := by rw [hPass_tri_eq, hCO]; rfl
            have h2 : pass_cor = passU := by rw [hPass_cor_eq, hCO]; rfl
            rw [← h1, ← h2]; exact hrot
          · right
            have h1 : pass_tri = passU := by rw [hPass_tri_eq, hCO]; rfl
            have h2 : pass_cor = passO := by rw [hPass_cor_eq, hCO]; rfl
            rw [← h1, ← h2]; exact hrot
        by_cases hkv0 : k_v = 0
        · 
          have hkin_eq : k_in = N₁ - 1 := by
            dsimp only [k_in]; rw [hkv0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          have hm_lt_kin : m + 1 < k_in := by
            have := hkin_noninc.2.2; omega
          have hk_v'_0 : k_v' = 0 := by
            dsimp only [k_v', shiftTriEdge]; rw [hcv_ne, hkv0]
            rw [if_neg (by omega)]
          have hk_in'_N₁ : k_in' = N₁ := by
            dsimp only [k_in', shiftTriEdge]; rw [hcv_ne, if_pos ⟨rfl, by omega⟩, hkin_eq]
            omega
          obtain ⟨E₁, E₂, hE_eq, hpwE₁, hpwE₂, hE₁_lt, hE₂_ge⟩ :=
            hSplitLt (m : ℝ) (compCrossingEvents crs₁ i.val) (hCat₁.2.2.2.2 i.val i.isLt)
          have hsub₁ : ∀ x ∈ E₁, x ∈ compCrossingEvents crs₁ i.val := by
            rw [hE_eq]; exact fun x hx => List.mem_append_left E₂ hx
          have hsub₂ : ∀ x ∈ E₂, x ∈ compCrossingEvents crs₁ i.val := by
            rw [hE_eq]; exact fun x hx => List.mem_append_right E₁ hx
          set rhs := [e_cor_out] ++ E₁.map (Φ i.val) ++ evs_tri_sorted ++ E₂.map (Φ i.val) ++ [e_cor_in]
          have hperm_rhs : (compCrossingEvents crs₂ i.val).Perm rhs := by
            rw [hE_eq, List.map_append] at hp_base
            have hp_mid : (E₁.map (Φ i.val) ++ E₂.map (Φ i.val) ++ evs_tri_sorted).Perm
                (E₁.map (Φ i.val) ++ evs_tri_sorted ++ E₂.map (Φ i.val)) :=
              hPermSwapMid _ _ _
            have hp1 := hp_base.trans (hp_mid.append_right [e_cor_in, e_cor_out])
            have hp2 := hPermWrap (E₁.map (Φ i.val) ++ evs_tri_sorted ++ E₂.map (Φ i.val)) e_cor_in e_cor_out
            have hp3 := hp1.trans hp2
            simpa only [rhs, List.append_assoc] using hp3
          have hpw_E₁m : List.Pairwise (fun a b => a.1 < b.1) (E₁.map (Φ i.val)) := hPwPhi i.val hpwE₁
          have hpw_E₂m : List.Pairwise (fun a b => a.1 < b.1) (E₂.map (Φ i.val)) := hPwPhi i.val hpwE₂
          have hcor_out_lt_m : e_cor_out.1 < (m : ℝ) := by
            dsimp only [e_cor_out]; rw [hk_v'_0]
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
            push_cast; linarith
          have hm2_lt_cor_in : (m : ℝ) + 2 < e_cor_in.1 := by
            dsimp only [e_cor_in]; rw [hk_in'_N₁]
            have hN_ge : m + 3 ≤ N₁ := by omega
            have h1 : (m : ℝ) + 3 ≤ (N₁ : ℝ) := by exact_mod_cast hN_ge
            linarith
          have hpw_a : List.Pairwise (fun a b => a.1 < b.1) ([e_cor_out] ++ E₁.map (Φ i.val)) := by
            apply hPwSep e_cor_out.1 (List.pairwise_singleton _ _) hpw_E₁m (by simp)
            intro z hz
            obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz
            have hev_cv : ev ∈ compCrossingEvents crs₁ c_v := hcv_ne.symm ▸ hsub₁ ev hev
            have hgt := ((hPhi_cv_time ev hev_cv).1 hkv0).1
            rw [hcv_ne] at hgt; exact hgt
          have hpw_b : List.Pairwise (fun a b => a.1 < b.1)
              ([e_cor_out] ++ E₁.map (Φ i.val) ++ evs_tri_sorted) := by
            apply hPwSep (m : ℝ) hpw_a hTriSorted_pw
            · intro z hz
              rcases List.mem_append.1 hz with hz1 | hz2
              · rw [List.mem_singleton] at hz1; subst hz1; exact le_of_lt hcor_out_lt_m
              · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz2
                rw [(hPhi_i_bounds ev (hsub₁ ev hev)).1 (hE₁_lt ev hev)]
                exact le_of_lt (hE₁_lt ev hev)
            · exact fun z hz => (hTriSorted_bounds z hz).1
          have hpw_c : List.Pairwise (fun a b => a.1 < b.1)
              ([e_cor_out] ++ E₁.map (Φ i.val) ++ evs_tri_sorted ++ E₂.map (Φ i.val)) := by
            apply hPwSep ((m : ℝ) + 2) hpw_b hpw_E₂m
            · intro z hz
              rcases List.mem_append.1 hz with hz1 | hz2
              · rcases List.mem_append.1 hz1 with hz1a | hz1b
                · rw [List.mem_singleton] at hz1a; subst hz1a; linarith
                · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz1b
                  rw [(hPhi_i_bounds ev (hsub₁ ev hev)).1 (hE₁_lt ev hev)]
                  have := hE₁_lt ev hev; linarith
              · exact le_of_lt (hTriSorted_bounds z hz2).2
            · intro z hz
              obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz
              exact (hPhi_i_bounds ev (hsub₂ ev hev)).2 (hE₂_ge ev hev)
          have hpw_rhs : List.Pairwise (fun a b => a.1 < b.1) rhs := by
            apply List.pairwise_append.2 ⟨hpw_c, List.pairwise_singleton _ _, ?_⟩
            intro z hz w hw
            rw [List.mem_singleton] at hw; subst hw
            rcases List.mem_append.1 hz with hz1 | hz2
            · rcases List.mem_append.1 hz1 with hz1a | hz1b
              · rcases List.mem_append.1 hz1a with hz0 | hzE1
                · rw [List.mem_singleton] at hz0; subst hz0; linarith
                · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hzE1
                  have hev_cv : ev ∈ compCrossingEvents crs₁ c_v := hcv_ne.symm ▸ hsub₁ ev hev
                  have hlt := ((hPhi_cv_time ev hev_cv).1 hkv0).2
                  rw [hcv_ne] at hlt; exact hlt
              · exact lt_trans (hTriSorted_bounds z hz1b).2 hm2_lt_cor_in
            · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz2
              have hev_cv : ev ∈ compCrossingEvents crs₁ c_v := hcv_ne.symm ▸ hsub₂ ev hev
              have hlt := ((hPhi_cv_time ev hev_cv).1 hkv0).2
              rw [hcv_ne] at hlt; exact hlt
          have hevs_eq : compCrossingEvents crs₂ i.val = rhs :=
            hEqOfPermLt hperm_rhs (hCat₂.2.2.2.2 i.val hi₂_lt) hpw_rhs
          refine ⟨E₁.map (r2EventPortPair id), E₂.map (r2EventPortPair id), [], ?_, ?_⟩
          · dsimp only [ports_s]; rw [hE_eq, List.map_append, List.append_nil]
          · apply hTriCorDisj
            refine ⟨E₁.map (r2EventPortPair id) ++ pass_tri ++ E₂.map (r2EventPortPair id) ++
              [r2EventPortPair rMap e_cor_in], [r2EventPortPair rMap e_cor_out], ?_, ?_⟩
            · dsimp only [pass_cor, List.map]; simp [List.append_assoc]
            · dsimp only [ports_b, pass_tri, rhs] at hevs_eq ⊢
              rw [hevs_eq]
              simp only [List.map_append, List.map, hPortMapPhi i.val hsub₁,
                hPortMapPhi i.val hsub₂, List.append_assoc]
        · 
          have hkv_pos : 0 < k_v := Nat.pos_of_ne_zero hkv0
          have hkin_eq : k_in = k_v - 1 := by
            dsimp only [k_in]
            have h1 : k_v + N₁ - 1 = (k_v - 1) + N₁ := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hkin'_lt_kv' : k_in' < k_v' := hShiftStrictMono c_v k_in k_v (by omega)
          have hcor_in_lt_out : e_cor_in.1 < e_cor_out.1 := by
            dsimp only [e_cor_in, e_cor_out]
            have h1 : (k_in' : ℝ) + 1 ≤ (k_v' : ℝ) := by exact_mod_cast hkin'_lt_kv'
            linarith
          have hpw_cor : List.Pairwise (fun a b => a.1 < b.1) [e_cor_in, e_cor_out] := by
            simp [hcor_in_lt_out]
          have hkv_cases : k_v < m - 1 ∨ m + 2 < k_v := by
            have := hkv_noninc.1; have := hkv_noninc.2.1; have := hkv_noninc.2.2
            have := hkin_noninc.1; have := hkin_noninc.2.1; have := hkin_noninc.2.2
            omega
          rcases hkv_cases with hkv_before | hkv_after
          · 
            have hk_v'_eq : k_v' = k_v := by
              dsimp only [k_v', shiftTriEdge]; rw [if_neg (by omega)]
            have hcor_out_lt_m : e_cor_out.1 < (m : ℝ) := by
              dsimp only [e_cor_out]; rw [hk_v'_eq]
              have h1 : (k_v : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k_v < m by omega)
              linarith
            obtain ⟨E₁, E_rest, hE_eq1, hpwE₁, hpwRest, hE₁_lt, hRest_ge⟩ :=
              hSplitLt (k_v : ℝ) (compCrossingEvents crs₁ i.val) (hCat₁.2.2.2.2 i.val i.isLt)
            obtain ⟨E₂, E₃, hE_eq2, hpwE₂, hpwE₃, hE₂_lt, hE₃_ge⟩ :=
              hSplitLt (m : ℝ) E_rest hpwRest
            have hE_all : compCrossingEvents crs₁ i.val = E₁ ++ E₂ ++ E₃ := by
              rw [hE_eq1, hE_eq2, List.append_assoc]
            have hsub₁ : ∀ x ∈ E₁, x ∈ compCrossingEvents crs₁ i.val := by
              rw [hE_all]; exact fun x hx => List.mem_append_left E₃ (List.mem_append_left E₂ hx)
            have hsub₂ : ∀ x ∈ E₂, x ∈ compCrossingEvents crs₁ i.val := by
              rw [hE_all]; exact fun x hx => List.mem_append_left E₃ (List.mem_append_right E₁ hx)
            have hsub₃ : ∀ x ∈ E₃, x ∈ compCrossingEvents crs₁ i.val := by
              rw [hE_all]; exact fun x hx => List.mem_append_right (E₁ ++ E₂) hx
            have hE₂_ge : ∀ x ∈ E₂, (k_v : ℝ) ≤ x.1 :=
              fun x hx => hRest_ge x (hE_eq2 ▸ List.mem_append_left E₃ hx)
            set rhs := E₁.map (Φ i.val) ++ [e_cor_in, e_cor_out] ++ E₂.map (Φ i.val) ++
              evs_tri_sorted ++ E₃.map (Φ i.val)
            have hperm_rhs : (compCrossingEvents crs₂ i.val).Perm rhs := by
              rw [hE_all, List.map_append, List.map_append] at hp_base
              set M₁ := E₁.map (Φ i.val); set M₂ := E₂.map (Φ i.val); set M₃ := E₃.map (Φ i.val)
              set Tc := [e_cor_in, e_cor_out]
              have hp1 : (((M₁ ++ M₂) ++ M₃ ++ evs_tri_sorted) ++ Tc).Perm
                  (((M₁ ++ M₂) ++ evs_tri_sorted ++ M₃) ++ Tc) :=
                (hPermSwapMid (M₁ ++ M₂) M₃ evs_tri_sorted).append_right Tc
              have hp2 := hp_base.trans hp1
              have heq2 : ((M₁ ++ M₂) ++ evs_tri_sorted ++ M₃) ++ Tc =
                  M₁ ++ (M₂ ++ evs_tri_sorted ++ M₃) ++ Tc := by simp [List.append_assoc]
              rw [heq2] at hp2
              have hp3 := hp2.trans (hPermSwapMid M₁ (M₂ ++ evs_tri_sorted ++ M₃) Tc)
              simpa only [rhs, M₁, M₂, M₃, Tc, List.append_assoc] using hp3
            have hpw_E₁m : List.Pairwise (fun a b => a.1 < b.1) (E₁.map (Φ i.val)) := hPwPhi i.val hpwE₁
            have hpw_E₂m : List.Pairwise (fun a b => a.1 < b.1) (E₂.map (Φ i.val)) := hPwPhi i.val hpwE₂
            have hpw_E₃m : List.Pairwise (fun a b => a.1 < b.1) (E₃.map (Φ i.val)) := hPwPhi i.val hpwE₃
            have hpw_a : List.Pairwise (fun a b => a.1 < b.1)
                (E₁.map (Φ i.val) ++ [e_cor_in, e_cor_out]) := by
              apply List.pairwise_append.2 ⟨hpw_E₁m, hpw_cor, ?_⟩
              intro z hz w hw
              obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz
              have hev_cv : ev ∈ compCrossingEvents crs₁ c_v := hcv_ne.symm ▸ hsub₁ ev hev
              have hlt := ((hPhi_cv_time ev hev_cv).2 hkv_pos).1 (hE₁_lt ev hev)
              rw [hcv_ne] at hlt
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact hlt
              · exact lt_trans hlt hcor_in_lt_out
            have hpw_b : List.Pairwise (fun a b => a.1 < b.1)
                (E₁.map (Φ i.val) ++ [e_cor_in, e_cor_out] ++ E₂.map (Φ i.val)) := by
              apply hPwSep e_cor_out.1 hpw_a hpw_E₂m
              · intro z hz
                rcases List.mem_append.1 hz with hz1 | hz2
                · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz1
                  have hev_cv : ev ∈ compCrossingEvents crs₁ c_v := hcv_ne.symm ▸ hsub₁ ev hev
                  have hlt := ((hPhi_cv_time ev hev_cv).2 hkv_pos).1 (hE₁_lt ev hev)
                  rw [hcv_ne] at hlt; exact le_of_lt (lt_trans hlt hcor_in_lt_out)
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
                  rcases hz2 with rfl | rfl
                  · exact le_of_lt hcor_in_lt_out
                  · exact le_refl _
              · intro z hz
                obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz
                have hev_cv : ev ∈ compCrossingEvents crs₁ c_v := hcv_ne.symm ▸ hsub₂ ev hev
                have hgt := ((hPhi_cv_time ev hev_cv).2 hkv_pos).2 (hE₂_ge ev hev)
                rw [hcv_ne] at hgt; exact hgt
            have hpw_c : List.Pairwise (fun a b => a.1 < b.1)
                (E₁.map (Φ i.val) ++ [e_cor_in, e_cor_out] ++ E₂.map (Φ i.val) ++ evs_tri_sorted) := by
              apply hPwSep (m : ℝ) hpw_b hTriSorted_pw
              · intro z hz
                rcases List.mem_append.1 hz with hz1 | hz2
                · rcases List.mem_append.1 hz1 with hz1a | hz1b
                  · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz1a
                    have hlt_m : ev.1 < (m : ℝ) := by
                      have := hE₁_lt ev hev
                      have h1 : (k_v : ℝ) < (m : ℝ) := by exact_mod_cast (show k_v < m by omega)
                      linarith
                    rw [(hPhi_i_bounds ev (hsub₁ ev hev)).1 hlt_m]; exact le_of_lt hlt_m
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1b
                    rcases hz1b with rfl | rfl
                    · exact le_of_lt (lt_trans hcor_in_lt_out hcor_out_lt_m)
                    · exact le_of_lt hcor_out_lt_m
                · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz2
                  rw [(hPhi_i_bounds ev (hsub₂ ev hev)).1 (hE₂_lt ev hev)]
                  exact le_of_lt (hE₂_lt ev hev)
              · exact fun z hz => (hTriSorted_bounds z hz).1
            have hpw_rhs : List.Pairwise (fun a b => a.1 < b.1) rhs := by
              apply hPwSep ((m : ℝ) + 2) hpw_c hpw_E₃m
              · intro z hz
                rcases List.mem_append.1 hz with hz1 | hz2
                · rcases List.mem_append.1 hz1 with hz1a | hz1b
                  · rcases List.mem_append.1 hz1a with hz0 | hzcor
                    · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz0
                      have hlt_m : ev.1 < (m : ℝ) := by
                        have := hE₁_lt ev hev
                        have h1 : (k_v : ℝ) < (m : ℝ) := by exact_mod_cast (show k_v < m by omega)
                        linarith
                      rw [(hPhi_i_bounds ev (hsub₁ ev hev)).1 hlt_m]; linarith
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hzcor
                      rcases hzcor with rfl | rfl <;> linarith
                  · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz1b
                    rw [(hPhi_i_bounds ev (hsub₂ ev hev)).1 (hE₂_lt ev hev)]
                    have := hE₂_lt ev hev; linarith
                · exact le_of_lt (hTriSorted_bounds z hz2).2
              · intro z hz
                obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz
                exact (hPhi_i_bounds ev (hsub₃ ev hev)).2 (hE₃_ge ev hev)
            have hevs_eq : compCrossingEvents crs₂ i.val = rhs :=
              hEqOfPermLt hperm_rhs (hCat₂.2.2.2.2 i.val hi₂_lt) hpw_rhs
            refine ⟨E₁.map (r2EventPortPair id), E₂.map (r2EventPortPair id),
              E₃.map (r2EventPortPair id), ?_, ?_⟩
            · dsimp only [ports_s]; rw [hE_all, List.map_append, List.map_append]
            · apply hCorTriDisj
              apply hRotEq
              dsimp only [ports_b, rhs, pass_cor, pass_tri] at hevs_eq ⊢
              rw [hevs_eq]
              simp only [List.map_append, hPortMapPhi i.val hsub₁,
                hPortMapPhi i.val hsub₂, hPortMapPhi i.val hsub₃, List.append_assoc]
          · 
            have hk_in'_eq : k_in' = k_v := by
              dsimp only [k_in', shiftTriEdge]
              rw [hcv_ne, if_pos ⟨rfl, by omega⟩]; omega
            have hm2_lt_cor_in : (m : ℝ) + 2 < e_cor_in.1 := by
              dsimp only [e_cor_in]; rw [hk_in'_eq]
              have h1 : (m : ℝ) + 3 ≤ (k_v : ℝ) := by exact_mod_cast hkv_after
              linarith
            obtain ⟨E₁, E_rest, hE_eq1, hpwE₁, hpwRest, hE₁_lt, hRest_ge⟩ :=
              hSplitLt (m : ℝ) (compCrossingEvents crs₁ i.val) (hCat₁.2.2.2.2 i.val i.isLt)
            obtain ⟨E₂, E₃, hE_eq2, hpwE₂, hpwE₃, hE₂_lt, hE₃_ge⟩ :=
              hSplitLt (k_v : ℝ) E_rest hpwRest
            have hE_all : compCrossingEvents crs₁ i.val = E₁ ++ E₂ ++ E₃ := by
              rw [hE_eq1, hE_eq2, List.append_assoc]
            have hsub₁ : ∀ x ∈ E₁, x ∈ compCrossingEvents crs₁ i.val := by
              rw [hE_all]; exact fun x hx => List.mem_append_left E₃ (List.mem_append_left E₂ hx)
            have hsub₂ : ∀ x ∈ E₂, x ∈ compCrossingEvents crs₁ i.val := by
              rw [hE_all]; exact fun x hx => List.mem_append_left E₃ (List.mem_append_right E₁ hx)
            have hsub₃ : ∀ x ∈ E₃, x ∈ compCrossingEvents crs₁ i.val := by
              rw [hE_all]; exact fun x hx => List.mem_append_right (E₁ ++ E₂) hx
            have hE₂_ge : ∀ x ∈ E₂, (m : ℝ) ≤ x.1 :=
              fun x hx => hRest_ge x (hE_eq2 ▸ List.mem_append_left E₃ hx)
            set rhs := E₁.map (Φ i.val) ++ evs_tri_sorted ++ E₂.map (Φ i.val) ++
              [e_cor_in, e_cor_out] ++ E₃.map (Φ i.val)
            have hperm_rhs : (compCrossingEvents crs₂ i.val).Perm rhs := by
              rw [hE_all, List.map_append, List.map_append] at hp_base
              set M₁ := E₁.map (Φ i.val); set M₂ := E₂.map (Φ i.val); set M₃ := E₃.map (Φ i.val)
              set Tc := [e_cor_in, e_cor_out]
              have heq1 : ((M₁ ++ M₂ ++ M₃) ++ evs_tri_sorted) ++ Tc =
                  (M₁ ++ (M₂ ++ M₃) ++ evs_tri_sorted) ++ Tc := by simp [List.append_assoc]
              rw [heq1] at hp_base
              have hp1 := hp_base.trans ((hPermSwapMid M₁ (M₂ ++ M₃) evs_tri_sorted).append_right Tc)
              have heq2 : (M₁ ++ evs_tri_sorted ++ (M₂ ++ M₃)) ++ Tc =
                  (M₁ ++ evs_tri_sorted ++ M₂) ++ M₃ ++ Tc := by simp [List.append_assoc]
              rw [heq2] at hp1
              have hp2 := hp1.trans (hPermSwapMid (M₁ ++ evs_tri_sorted ++ M₂) M₃ Tc)
              simpa only [rhs, M₁, M₂, M₃, Tc, List.append_assoc] using hp2
            have hpw_E₁m : List.Pairwise (fun a b => a.1 < b.1) (E₁.map (Φ i.val)) := hPwPhi i.val hpwE₁
            have hpw_E₂m : List.Pairwise (fun a b => a.1 < b.1) (E₂.map (Φ i.val)) := hPwPhi i.val hpwE₂
            have hpw_E₃m : List.Pairwise (fun a b => a.1 < b.1) (E₃.map (Φ i.val)) := hPwPhi i.val hpwE₃
            have hpw_a : List.Pairwise (fun a b => a.1 < b.1)
                (E₁.map (Φ i.val) ++ evs_tri_sorted) := by
              apply hPwSep (m : ℝ) hpw_E₁m hTriSorted_pw
              · intro z hz
                obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz
                rw [(hPhi_i_bounds ev (hsub₁ ev hev)).1 (hE₁_lt ev hev)]
                exact le_of_lt (hE₁_lt ev hev)
              · exact fun z hz => (hTriSorted_bounds z hz).1
            have hpw_b : List.Pairwise (fun a b => a.1 < b.1)
                (E₁.map (Φ i.val) ++ evs_tri_sorted ++ E₂.map (Φ i.val)) := by
              apply hPwSep ((m : ℝ) + 2) hpw_a hpw_E₂m
              · intro z hz
                rcases List.mem_append.1 hz with hz1 | hz2
                · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz1
                  rw [(hPhi_i_bounds ev (hsub₁ ev hev)).1 (hE₁_lt ev hev)]
                  have := hE₁_lt ev hev; linarith
                · exact le_of_lt (hTriSorted_bounds z hz2).2
              · intro z hz
                obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz
                exact (hPhi_i_bounds ev (hsub₂ ev hev)).2 (hE₂_ge ev hev)
            have hpw_c : List.Pairwise (fun a b => a.1 < b.1)
                (E₁.map (Φ i.val) ++ evs_tri_sorted ++ E₂.map (Φ i.val) ++ [e_cor_in, e_cor_out]) := by
              apply List.pairwise_append.2 ⟨hpw_b, hpw_cor, ?_⟩
              intro z hz w hw
              have hz_lt_in : z.1 < e_cor_in.1 := by
                rcases List.mem_append.1 hz with hz1 | hz2
                · rcases List.mem_append.1 hz1 with hz1a | hz1b
                  · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz1a
                    rw [(hPhi_i_bounds ev (hsub₁ ev hev)).1 (hE₁_lt ev hev)]
                    have := hE₁_lt ev hev; linarith
                  · exact lt_trans (hTriSorted_bounds z hz1b).2 hm2_lt_cor_in
                · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz2
                  have hev_cv : ev ∈ compCrossingEvents crs₁ c_v := hcv_ne.symm ▸ hsub₂ ev hev
                  have hlt := ((hPhi_cv_time ev hev_cv).2 hkv_pos).1 (hE₂_lt ev hev)
                  rw [hcv_ne] at hlt; exact hlt
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact hz_lt_in
              · exact lt_trans hz_lt_in hcor_in_lt_out
            have hpw_rhs : List.Pairwise (fun a b => a.1 < b.1) rhs := by
              apply hPwSep e_cor_out.1 hpw_c hpw_E₃m
              · intro z hz
                rcases List.mem_append.1 hz with hz1 | hz2
                · rcases List.mem_append.1 hz1 with hz1a | hz1b
                  · rcases List.mem_append.1 hz1a with hz0 | hztri
                    · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz0
                      rw [(hPhi_i_bounds ev (hsub₁ ev hev)).1 (hE₁_lt ev hev)]
                      have := hE₁_lt ev hev; linarith
                    · have := (hTriSorted_bounds z hztri).2; linarith
                  · obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz1b
                    have hev_cv : ev ∈ compCrossingEvents crs₁ c_v := hcv_ne.symm ▸ hsub₂ ev hev
                    have hlt := ((hPhi_cv_time ev hev_cv).2 hkv_pos).1 (hE₂_lt ev hev)
                    rw [hcv_ne] at hlt; exact le_of_lt (lt_trans hlt hcor_in_lt_out)
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz2
                  rcases hz2 with rfl | rfl
                  · exact le_of_lt hcor_in_lt_out
                  · exact le_refl _
              · intro z hz
                obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hz
                have hev_cv : ev ∈ compCrossingEvents crs₁ c_v := hcv_ne.symm ▸ hsub₃ ev hev
                have hgt := ((hPhi_cv_time ev hev_cv).2 hkv_pos).2
                  (by
                    have h1 := hE₃_ge ev hev
                    exact h1)
                rw [hcv_ne] at hgt; exact hgt
            have hevs_eq : compCrossingEvents crs₂ i.val = rhs :=
              hEqOfPermLt hperm_rhs (hCat₂.2.2.2.2 i.val hi₂_lt) hpw_rhs
            refine ⟨E₁.map (r2EventPortPair id), E₂.map (r2EventPortPair id),
              E₃.map (r2EventPortPair id), ?_, ?_⟩
            · dsimp only [ports_s]; rw [hE_all, List.map_append, List.map_append]
            · apply hTriCorDisj
              apply hRotEq
              dsimp only [ports_b, rhs, pass_cor, pass_tri] at hevs_eq ⊢
              rw [hevs_eq]
              simp only [List.map_append, hPortMapPhi i.val hsub₁,
                hPortMapPhi i.val hsub₂, hPortMapPhi i.val hsub₃, List.append_assoc]


theorem r2_tri_to_discrete_bigon (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (hKit : CurlStabilizesValidSpec)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hSurf : IsValidSurfLabeling polys₁ scs q)
    (hVal₁ : IsValidCheckerboardLink (extractCheckerboardLink polys₁ scs q))
    (hVal₂ : IsValidCheckerboardLink (extractCheckerboardLink polys₂ scs q))
    (hGeom :
      let T2D := triHull2D (projXY A, projXY B, projXY C)
      polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩ T2D = {projXY A} ∧
      polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩ T2D = {projXY C} ∧
      ((∃ c₀ k₀ : ℕ,
          let P₀ := polys₁.getD c₀ []
          IsNonIncBgEdgeIdx polys₁ i L₁.length c₀ k₀ ∧
          projXY (P₀.getD k₀ 0) ∉ T2D ∧
          projXY (P₀.getD ((k₀ + 1) % P₀.length) 0) ∉ T2D ∧
          Disjoint (polyEdgeSeg2D polys₁ c₀ k₀) (segment ℝ (projXY A) (projXY C)) ∧
          (polyEdgeSeg2D polys₁ c₀ k₀ ∩ openSegment ℝ (projXY A) (projXY B)).Nonempty ∧
          (polyEdgeSeg2D polys₁ c₀ k₀ ∩ openSegment ℝ (projXY B) (projXY C)).Nonempty ∧
          (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k → (c, k) ≠ (c₀, k₀) →
            Disjoint (polyEdgeSeg2D polys₁ c k) T2D)) ∨
       (∃ c_v k_v : ℕ,
          let Pv := polys₁.getD c_v []
          let k_in := (k_v + Pv.length - 1) % Pv.length
          c_v < polys₁.length ∧ k_v < Pv.length ∧
          projXY (Pv.getD k_v 0) ∈ triInt2D (projXY A, projXY B, projXY C) ∧
          IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_in ∧
          IsNonIncBgEdgeIdx polys₁ i L₁.length c_v k_v ∧
          projXY (Pv.getD k_in 0) ∉ T2D ∧
          projXY (Pv.getD ((k_v + 1) % Pv.length) 0) ∉ T2D ∧
          (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
            (c, k) ≠ (c_v, k_in) → (c, k) ≠ (c_v, k_v) →
            Disjoint (polyEdgeSeg2D polys₁ c k) T2D) ∧
          (((polyEdgeSeg2D polys₁ c_v k_in ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty ∧
            (polyEdgeSeg2D polys₁ c_v k_v ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty) ∨
           ((polyEdgeSeg2D polys₁ c_v k_in ∩
              (openSegment ℝ (projXY A) (projXY B) ∪ openSegment ℝ (projXY B) (projXY C))).Nonempty ∧
            (polyEdgeSeg2D polys₁ c_v k_v ∩
              (openSegment ℝ (projXY A) (projXY B) ∪ openSegment ℝ (projXY B) (projXY C))).Nonempty))))) :
    IsDiscreteR2BigonInsert
      (extractCheckerboardLink polys₁ scs q)
      (extractCheckerboardLink polys₂ scs q) ∨
    IsDiscreteR2BigonInsert
      (extractCheckerboardLink polys₂ scs q)
      (extractCheckerboardLink polys₁ scs q) :=
by
  rcases hGeom with ⟨hPrev, hNext, hBranch⟩
  rcases hBranch with ⟨c₀, k₀, hBg, hp₀, hp₁, hDisjAC, hAB, hBC, hOther⟩ |
    ⟨c_v, k_v, hc_v, hk_v, hv_int, hBg_in, hBg_out, hp_in, hp_out, hOther, hSides⟩
  · exact Or.inl
      (r2_bigon_event_sync_to_discrete_insert polys₁ polys₂ scs q
        hKit hSurf hSync.2.1 hVal₁ hVal₂
        (r2_chord_to_bigon_event_sync polys₁ polys₂ scs q i L₁ A B C L₂ c₀ k₀
          hCom hSync ⟨hPrev, hNext, hBg, hp₀, hp₁, hDisjAC, hAB, hBC, hOther⟩))
  · have hBase : IsR2TriCornerBase polys₁ i L₁ A B C c_v k_v :=
      ⟨hPrev, hNext, hc_v, hk_v, hv_int, hBg_in, hBg_out, hp_in, hp_out, hOther⟩
    rcases hSides with hSideAC | hSideABC
    · exact Or.inr
        (r2_bigon_event_sync_to_discrete_insert polys₂ polys₁ scs q
          hKit hSync.2.1 hSurf hVal₂ hVal₁
          (r2_corner_bwd_to_bigon_event_sync polys₁ polys₂ scs q i L₁ A B C L₂ c_v k_v
            hCom hSync hBase hSideAC))
    · exact Or.inl
        (r2_bigon_event_sync_to_discrete_insert polys₁ polys₂ scs q
          hKit hSurf hSync.2.1 hVal₁ hVal₂
          (r2_corner_fwd_to_bigon_event_sync polys₁ polys₂ scs q i L₁ A B C L₂ c_v k_v
            hCom hSync hBase hSideABC))


theorem discrete_r1_insert_to_fwd (L_s L_b : CheckerboardLink)
    (hKit : CurlStabilizesValidSpec)
    (hVal_s : IsValidCheckerboardLink L_s)
    (hVal_b : IsValidCheckerboardLink L_b)
    (hIns : IsDiscreteR1Insert L_s L_b) :
    NonR3TemplateFwd L_s L_b :=
by
  rcases hKit with ⟨_hKit_refl, _hKit_symm, hKit_trans, hKit_val, hKit_free, hKit_r1pos,
    hKit_comb, hKit_relabel, _hKit_permFree, _hKit_permCr, hKit_sigmaEq⟩

  have getD_append_left : ∀ {α : Type} (as bs : List α) (d : α) (i : ℕ),
      i < as.length → (as ++ bs).getD i d = as.getD i d := by
    intro α as bs d i hi
    have h1 : i < (as ++ bs).length := by rw [List.length_append]; omega
    rw [List.getD_eq_getElem (as ++ bs) d h1, List.getD_eq_getElem as d hi,
        List.getElem_append_left hi]

  have getD_append_right : ∀ {α : Type} (as bs : List α) (d : α) (i : ℕ),
      as.length ≤ i → i - as.length < bs.length →
      (as ++ bs).getD i d = bs.getD (i - as.length) d := by
    intro α as bs d i hlo hhi
    have h1 : i < (as ++ bs).length := by rw [List.length_append]; omega
    rw [List.getD_eq_getElem (as ++ bs) d h1, List.getD_eq_getElem bs d hhi,
        List.getElem_append_right hlo]

  have getD_take_eq : ∀ {α : Type} (xs ys : List α) (d : α) (k i : ℕ),
      xs.take k = ys → ys.length = k → k ≤ xs.length → i < k →
      xs.getD i d = ys.getD i d := by
    intro α xs ys d k i htk hk hx hi
    have hi_x : i < xs.length := by omega
    have hi_y : i < ys.length := by omega
    have hi_tk : i < (xs.take k).length := by rw [List.length_take]; omega
    rw [List.getD_eq_getElem xs d hi_x, List.getD_eq_getElem ys d hi_y]
    have h_eq : (xs.take k)[i]'hi_tk = ys[i]'hi_y := by subst htk; rfl
    rw [← h_eq, List.getElem_take]

  have getD_map_eq : ∀ {α β : Type} (xs : List α) (f : α → β) (da : α) (db : β) (i : ℕ),
      i < xs.length → (xs.map f).getD i db = f (xs.getD i da) := by
    intro α β xs f da db i hi
    have him : i < (xs.map f).length := by simp [hi]
    rw [List.getD_eq_getElem (xs.map f) db him, List.getD_eq_getElem xs da hi, List.getElem_map]

  have arcs_len : ∀ D : PlanarDiagram, (diagramAllArcsFlat D).length = 4 * D.length := by
    intro D
    induction D with
    | nil => rfl
    | cons c tl ih =>
      change ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat tl).length =
        4 * (tl.length + 1)
      rw [List.length_append, ih]
      simp
      omega

  have arcs_append : ∀ D₁ D₂ : PlanarDiagram,
      diagramAllArcsFlat (D₁ ++ D₂) = diagramAllArcsFlat D₁ ++ diagramAllArcsFlat D₂ := by
    intro D₁ D₂
    induction D₁ with
    | nil => rfl
    | cons c tl ih =>
      change [c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat (tl ++ D₂) =
        ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat tl) ++ diagramAllArcsFlat D₂
      rw [ih, List.append_assoc]

  have arcs_relabel : ∀ (π : ℕ → ℕ) (D : PlanarDiagram),
      diagramAllArcsFlat (relabelCrossingArcs π D) = (diagramAllArcsFlat D).map π := by
    intro π D
    induction D with
    | nil => rfl
    | cons c tl ih =>
      change [π c.1, π c.2.1, π c.2.2.1, π c.2.2.2.1] ++
          diagramAllArcsFlat (relabelCrossingArcs π tl) =
        ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat tl).map π
      rw [ih, List.map_append]
      rfl

  have arcs_getD_div_mod : ∀ (D : PlanarDiagram) (p : ℕ), p < 4 * D.length →
      (diagramAllArcsFlat D).getD p 0 =
        let c := D.getD (p / 4) (0, 0, 0, 0, true)
        match p % 4 with
        | 0 => c.1
        | 1 => c.2.1
        | 2 => c.2.2.1
        | _ => c.2.2.2.1 := by
    intro D
    induction D with
    | nil => intro p hp; simp at hp
    | cons c₀ tl ih =>
      intro p hp
      have h_app : diagramAllArcsFlat (c₀ :: tl) =
          [c₀.1, c₀.2.1, c₀.2.2.1, c₀.2.2.2.1] ++ diagramAllArcsFlat tl := rfl
      rw [h_app]
      by_cases hp4 : p < 4
      · rw [getD_append_left _ _ 0 p (by simp; omega)]
        have hdiv : p / 4 = 0 := by omega
        rw [hdiv]
        have hget0 : (c₀ :: tl).getD 0 (0, 0, 0, 0, true) = c₀ := rfl
        rw [hget0]
        rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;> rfl
      · have htl_len : p - 4 < 4 * tl.length := by simp at hp; omega
        rw [getD_append_right _ _ 0 p (by simp; omega) (by rw [arcs_len]; exact htl_len)]
        simp only [List.length_cons, List.length_nil]
        rw [ih (p - 4) htl_len]
        have hdiv : p / 4 = (p - 4) / 4 + 1 := by omega
        have hmod : p % 4 = (p - 4) % 4 := by omega
        rw [hdiv, hmod]
        rfl

  have refPortIn_congr : ∀ (D₁ D₂ : PlanarDiagram),
      D₁.length = D₂.length →
      (∀ r < D₁.length,
        crossingIsPos (D₁.getD r (0, 0, 0, 0, true)) =
          crossingIsPos (D₂.getD r (0, 0, 0, 0, true))) →
      ∀ p : ℕ, refPortIn D₁ p = refPortIn D₂ p := by
    intro D₁ D₂ hLen hSign p
    unfold refPortIn
    dsimp only
    by_cases hr : p / 4 < D₁.length
    · have hr₂ : p / 4 < D₂.length := hLen ▸ hr
      have hs := hSign (p / 4) hr
      rw [List.getD_eq_getElem D₁ _ hr, List.getD_eq_getElem D₂ _ hr₂] at hs
      simp [hr, hr₂, hs]
    · have hr₂ : ¬ p / 4 < D₂.length := by omega
      simp [hr, hr₂]

  have validate_candidate_sync : ∀ (B W K : CheckerboardLink),
      IsValidCheckerboardLink B →
      IsValidCheckerboardLink W →
      1 ≤ B.crossings.length →
      W.crossings.length = B.crossings.length →
      K.crossings.length = B.crossings.length →
      (diagramAllArcsFlat K.crossings).Perm (diagramAllArcsFlat W.crossings) →
      K.numFree = B.numFree →
      K.numSecondComps = B.numSecondComps →
      (∀ r < B.crossings.length,
        crossingIsPos (K.crossings.getD r (0, 0, 0, 0, true)) =
          crossingIsPos (B.crossings.getD r (0, 0, 0, 0, true))) →
      (∀ p < 4 * B.crossings.length,
        (diagramAllArcsFlat K.crossings).getD (sigmaArcFlat B.crossings p) 0 =
          (diagramAllArcsFlat K.crossings).getD p 0) →
      K.cornerColor = B.cornerColor →
      K.portSurfComp = B.portSurfComp →
      K.freeRightColor = B.freeRightColor →
      K.freeSurfComp = B.freeSurfComp →
      IsValidCheckerboardLink K ∧ DiagramPermEquiv B K := by
    intro B W K hVB hVW h1B hLenW hLenK hPerm hNF hNS hSignK hArcEq hCCK hPSCK hFRCK hFSCK
    have ins_perm : ∀ (x : ℕ) (l : List ℕ), (insertSortedNat x l).Perm (x :: l) := by
      intro x l
      induction l with
      | nil => exact List.Perm.refl [x]
      | cons y ys ih =>
        unfold insertSortedNat
        split_ifs
        · exact List.Perm.refl (x :: y :: ys)
        · exact (ih.cons y).trans (List.Perm.swap x y ys)
    have ins_pw : ∀ (x : ℕ) (l : List ℕ),
        l.Pairwise (· ≤ ·) → (insertSortedNat x l).Pairwise (· ≤ ·) := by
      intro x l hl
      induction l with
      | nil => exact List.pairwise_singleton (· ≤ ·) x
      | cons y ys ih =>
        rw [List.pairwise_cons] at hl
        unfold insertSortedNat
        split_ifs with hxy
        · have hle : x ≤ y := (Nat.ble_eq).mp hxy
          rw [List.pairwise_cons]
          refine ⟨?_, List.pairwise_cons.mpr hl⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hmem
          · exact hle
          · exact le_trans hle (hl.1 z hmem)
        · have hyx : y ≤ x := by
            cases hb : Nat.ble x y
            · have hgt : ¬ x ≤ y := fun h => by rw [(Nat.ble_eq).mpr h] at hb; cases hb
              omega
            · rw [hb] at hxy; exact False.elim (hxy rfl)
          rw [List.pairwise_cons]
          refine ⟨?_, ih hl.2⟩
          intro z hz
          have hz' : z ∈ x :: ys := (ins_perm x ys).mem_iff.mp hz
          rcases List.mem_cons.mp hz' with rfl | hmem
          · exact hyx
          · exact hl.1 z hmem
    have sort_perm_pw : ∀ xs : List ℕ,
        (sortNatList xs).Perm xs ∧ (sortNatList xs).Pairwise (· ≤ ·) := by
      intro xs
      induction xs with
      | nil => exact ⟨List.Perm.refl [], List.Pairwise.nil⟩
      | cons x tl ih =>
        unfold sortNatList
        exact ⟨(ins_perm x (sortNatList tl)).trans (ih.1.cons x), ins_pw x (sortNatList tl) ih.2⟩
    have hWFW : IsWellFormedDiagram W.crossings := by
      rcases hVW.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
      · omega
      · exact hwf
    have hSortEq : sortNatList (diagramAllArcsFlat K.crossings) =
        sortNatList (diagramAllArcsFlat W.crossings) := by
      have hpK := sort_perm_pw (diagramAllArcsFlat K.crossings)
      have hpW := sort_perm_pw (diagramAllArcsFlat W.crossings)
      have hPermSort : (sortNatList (diagramAllArcsFlat K.crossings)).Perm
          (sortNatList (diagramAllArcsFlat W.crossings)) :=
        hpK.1.trans (hPerm.trans hpW.1.symm)
      exact hPermSort.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpK.2 hpW.2
    have hWFK : IsWellFormedDiagram K.crossings := by
      unfold IsWellFormedDiagram isWellFormedDiagramBool at hWFW ⊢
      rw [hLenK, ← hLenW, hSortEq]
      exact hWFW
    have hModelCount : ∀ (N a : ℕ),
        List.count a ((List.range N).flatMap (fun k => [k + 1, k + 1])) ≤ 2 := by
      intro N a
      induction N with
      | zero => simp
      | succ N ih =>
        rw [List.range_succ, List.flatMap_append, List.count_append]
        change List.count a ((List.range N).flatMap (fun k => [k + 1, k + 1])) +
          List.count a [N + 1, N + 1] ≤ 2
        by_cases ha : a = N + 1
        · subst ha
          have hzero : List.count (N + 1) ((List.range N).flatMap (fun k => [k + 1, k + 1])) = 0 := by
            rw [List.count_eq_zero]
            intro hx
            rw [List.mem_flatMap] at hx
            rcases hx with ⟨k, hk, hkx⟩
            rw [List.mem_range] at hk
            simp at hkx
            omega
          rw [hzero]
          simp
        · have hzero : List.count a [N + 1, N + 1] = 0 := by
            rw [List.count_eq_zero]
            simp [ha]
          rw [hzero]
          omega
    have hSortModel : sortNatList (diagramAllArcsFlat K.crossings) =
        (List.range (2 * K.crossings.length)).flatMap (fun k => [k + 1, k + 1]) := by
      have h := hWFK
      unfold IsWellFormedDiagram isWellFormedDiagramBool at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.2
    have hCountLe2 : ∀ a : ℕ, List.count a (diagramAllArcsFlat K.crossings) ≤ 2 := by
      intro a
      have hc := (sort_perm_pw (diagramAllArcsFlat K.crossings)).1.count_eq a
      rw [hSortModel] at hc
      rw [← hc]
      exact hModelCount (2 * K.crossings.length) a
    have hCombB := hKit_comb B hVB h1B
    have hSigK : ∀ p < 4 * B.crossings.length,
        sigmaArcFlat K.crossings p = sigmaArcFlat B.crossings p := by
      intro p hp
      set m := B.crossings.length
      set arcsK := diagramAllArcsFlat K.crossings
      have hArcsK_len : arcsK.length = 4 * m := by
        dsimp [arcsK]; rw [arcs_len K.crossings, hLenK]
      have hRangeMap : (List.range (4 * m)).map (fun i => arcsK.getD i 0) = arcsK := by
        apply List.ext_getElem
        · simp [hArcsK_len]
        · intro i _ hi2
          simp only [List.getElem_map, List.getElem_range]
          exact List.getD_eq_getElem arcsK 0 hi2
      have hBp := hCombB.2.1 p hp
      set q := sigmaArcFlat B.crossings p
      have hq_lt : q < 4 * m := hBp.2.1
      have hq_ne : q ≠ p := hBp.2.2.1
      set a := arcsK.getD p 0
      have hqa : arcsK.getD q 0 = a := hArcEq p hp
      let pred : ℕ → Bool := fun r => (r != p) && (arcsK.getD r 0 == a)
      have hpred_q : pred q = true := by
        dsimp [pred]
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
        exact ⟨hq_ne, hqa⟩
      unfold sigmaArcFlat
      dsimp only
      rw [hLenK]
      change (match List.find? pred (List.range (4 * m)) with | some r => r | none => p) = q
      cases hFind : List.find? pred (List.range (4 * m)) with
      | none =>
        have hnone := (List.find?_eq_none.mp hFind) q (List.mem_range.mpr hq_lt)
        exact False.elim (hnone hpred_q)
      | some r =>
        dsimp only
        have hr_lt : r < 4 * m := List.mem_range.mp (List.mem_of_find?_eq_some hFind)
        have hr_pred : pred r = true := List.find?_some hFind
        dsimp [pred] at hr_pred
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hr_pred
        rcases hr_pred with ⟨hr_ne_p, hra⟩
        by_contra hr_ne_q
        have hp_ne_q : p ≠ q := hq_ne.symm
        have hp_ne_r : p ≠ r := hr_ne_p.symm
        have hq_ne_r : q ≠ r := fun h => hr_ne_q h.symm
        have hNodup3 : ([p, q, r] : List ℕ).Nodup := by
          simp [hp_ne_q, hp_ne_r, hq_ne_r]
        have hSub3 : ∀ x ∈ ([p, q, r] : List ℕ), x ∈ List.range (4 * m) := by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> exact List.mem_range.mpr ‹_›
        obtain ⟨u, hu_perm, hu_subl⟩ := hNodup3.subperm hSub3
        let f : ℕ → ℕ := fun i => arcsK.getD i 0
        have hmap3 : ([p, q, r] : List ℕ).map f = [a, a, a] := by
          change [arcsK.getD p 0, arcsK.getD q 0, arcsK.getD r 0] = [a, a, a]
          rw [hqa, hra]
        have hc_u : List.count a (u.map f) = 3 := by
          rw [(hu_perm.map f).count_eq a, hmap3]
          simp
        have hc_le : List.count a (u.map f) ≤ List.count a arcsK := by
          rw [← hRangeMap]
          exact (hu_subl.map f).count_le a
        have hc2 := hCountLe2 a
        omega
    have hRefK : ∀ p : ℕ, refPortIn K.crossings p = refPortIn B.crossings p :=
      refPortIn_congr K.crossings B.crossings hLenK (fun r hr => hSignK r (hLenK ▸ hr))
    have hVK : IsValidCheckerboardLink K := by
      rcases hVB with ⟨_, hVB_ccl, hVB_frcl, hVB_pscl, hVB_fscl,
        hVB_cb1, hVB_cb2, hVB_psig, hVB_popp, hVB_ple, hVB_fle, hVB_surj⟩
      refine ⟨Or.inr ⟨hWFK, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        have hpB : p < 4 * B.crossings.length := by omega
        rw [hRefK, hRefK, hSigK p hpB]
        exact (hCombB.2.1 p hpB).2.2.2.2.1
      · rw [hCCK, hLenK]; exact hVB_ccl
      · rw [hFRCK, hNF]; exact hVB_frcl
      · rw [hPSCK, hLenK]; exact hVB_pscl
      · rw [hFSCK, hNF]; exact hVB_fscl
      · intro r hr j hj
        rw [hCCK]
        exact hVB_cb1 r (by omega) j hj
      · intro r hr j hj
        rw [hCCK, hSigK (4 * r + j) (by omega)]
        exact hVB_cb2 r (by omega) j hj
      · intro p hp
        rw [hPSCK, hSigK p (by omega)]
        exact hVB_psig p (by omega)
      · intro r hr j hj
        rw [hPSCK]
        exact hVB_popp r (by omega) j hj
      · rw [hPSCK, hNS]; exact hVB_ple
      · rw [hFSCK, hNS]; exact hVB_fle
      · rw [hPSCK, hFSCK, hNS]; exact hVB_surj
    exact ⟨hVK, hKit_sigmaEq B K hVB hVK h1B hLenK hNF hNS hSignK hSigK hCCK hPSCK hFRCK hFSCK⟩

  have tail_cc_eq : ∀ (B : CheckerboardLink) (m : ℕ) (cc₀ : List Bool),
      IsValidCheckerboardLink B →
      B.crossings.length = m + 1 →
      cc₀.length = 4 * m →
      B.cornerColor.take (4 * m) = cc₀ →
      let c₀ := B.cornerColor.getD (4 * m) false
      (B.cornerColor.getD (4 * m + 1) false = !c₀ ∧
       B.cornerColor.getD (4 * m + 2) false = c₀ ∧
       B.cornerColor.getD (4 * m + 3) false = !c₀ ∧
       B.cornerColor = cc₀ ++ [c₀, !c₀, c₀, !c₀]) := by
    intro B m cc₀ hVB hLenB hLenCC hTake
    rcases hVB with ⟨_, hVB_cc, _, _, _, hVB_cb1, _, _, _, _, _, _⟩
    dsimp only
    set c₀ := B.cornerColor.getD (4 * m) false
    have hB_cc_len : B.cornerColor.length = 4 * (m + 1) := by rw [hVB_cc, hLenB]
    have hCB1 := hVB_cb1 m (by omega)
    have hc1 : B.cornerColor.getD (4 * m + 1) false = !c₀ := by
      simpa [c₀] using hCB1 0 (by decide)
    have hc2 : B.cornerColor.getD (4 * m + 2) false = c₀ := by
      have h := hCB1 1 (by decide)
      change B.cornerColor.getD (4 * m + 2) false = !B.cornerColor.getD (4 * m + 1) false at h
      rw [hc1, Bool.not_not] at h
      exact h
    have hc3 : B.cornerColor.getD (4 * m + 3) false = !c₀ := by
      have h := hCB1 2 (by decide)
      change B.cornerColor.getD (4 * m + 3) false = !B.cornerColor.getD (4 * m + 2) false at h
      rw [hc2] at h
      exact h
    refine ⟨hc1, hc2, hc3, ?_⟩
    apply List.ext_getElem
    · rw [hB_cc_len, List.length_append, hLenCC]; simp; omega
    · intro k hk₁ hk₂
      rw [← List.getD_eq_getElem B.cornerColor false hk₁,
          ← List.getD_eq_getElem (cc₀ ++ [c₀, !c₀, c₀, !c₀]) false hk₂]
      by_cases hk : k < 4 * m
      · rw [getD_append_left cc₀ _ false k (by omega)]
        exact getD_take_eq B.cornerColor cc₀ false (4 * m) k hTake hLenCC (by omega) hk
      · rw [getD_append_right cc₀ _ false k (by omega) (by simp [hLenCC]; omega)]
        rw [hLenCC]
        rcases (by omega : k = 4 * m ∨ k = 4 * m + 1 ∨ k = 4 * m + 2 ∨ k = 4 * m + 3) with
          rfl | rfl | rfl | rfl
        · have hsub : 4 * m - 4 * m = 0 := by omega
          rw [hsub]; rfl
        · have hsub : 4 * m + 1 - 4 * m = 1 := by omega
          rw [hsub, hc1]; rfl
        · have hsub : 4 * m + 2 - 4 * m = 2 := by omega
          rw [hsub, hc2]; rfl
        · have hsub : 4 * m + 3 - 4 * m = 3 := by omega
          rw [hsub, hc3]; rfl

  have tail_psc_eq : ∀ (B : CheckerboardLink) (m : ℕ) (psc₀ : List ℕ),
      IsValidCheckerboardLink B →
      B.crossings.length = m + 1 →
      psc₀.length = 4 * m →
      B.portSurfComp.take (4 * m) = psc₀ →
      (∃ p_even, (p_even = 4 * m ∨ p_even = 4 * m + 2) ∧
        (sigmaArcFlat B.crossings p_even = 4 * m + 1 ∨
         sigmaArcFlat B.crossings p_even = 4 * m + 3)) →
      let α := B.portSurfComp.getD (4 * m) 0
      (∀ j < 4, B.portSurfComp.getD (4 * m + j) 0 = α) ∧
      B.portSurfComp = psc₀ ++ [α, α, α, α] := by
    intro B m psc₀ hVB hLenB hLenPSC hTake ⟨p_even, hp_ev, hq_odd⟩
    rcases hVB with ⟨_, _, _, hVB_psc, _, _, _, hVB_psig, hVB_popp, _, _, _⟩
    dsimp only
    set α := B.portSurfComp.getD (4 * m) 0
    have hB_psc_len : B.portSurfComp.length = 4 * (m + 1) := by rw [hVB_psc, hLenB]
    have hOppPSC := hVB_popp m (by omega)
    have ha2 : B.portSurfComp.getD (4 * m + 2) 0 = α := by
      simpa [α] using hOppPSC 0 (by decide)
    have ha31 : B.portSurfComp.getD (4 * m + 3) 0 = B.portSurfComp.getD (4 * m + 1) 0 := by
      simpa using hOppPSC 1 (by decide)
    have hp_lt : p_even < 4 * B.crossings.length := by
      rcases hp_ev with rfl | rfl <;> omega
    have hp_val : B.portSurfComp.getD p_even 0 = α := by
      rcases hp_ev with rfl | rfl
      · rfl
      · exact ha2
    have hq_val : B.portSurfComp.getD (sigmaArcFlat B.crossings p_even) 0 = α := by
      rw [hVB_psig p_even hp_lt, hp_val]
    have ha1 : B.portSurfComp.getD (4 * m + 1) 0 = α := by
      rcases hq_odd with hq1 | hq3
      · rw [hq1] at hq_val; exact hq_val
      · rw [hq3, ha31] at hq_val; exact hq_val
    have ha3 : B.portSurfComp.getD (4 * m + 3) 0 = α := ha31.trans ha1
    have hall4 : ∀ j < 4, B.portSurfComp.getD (4 * m + j) 0 = α := by
      intro j hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · exact rfl
      · exact ha1
      · exact ha2
      · exact ha3
    refine ⟨hall4, ?_⟩
    apply List.ext_getElem
    · rw [hB_psc_len, List.length_append, hLenPSC]; simp; omega
    · intro k hk₁ hk₂
      rw [← List.getD_eq_getElem B.portSurfComp 0 hk₁,
          ← List.getD_eq_getElem (psc₀ ++ [α, α, α, α]) 0 hk₂]
      by_cases hk : k < 4 * m
      · rw [getD_append_left psc₀ _ 0 k (by omega)]
        exact getD_take_eq B.portSurfComp psc₀ 0 (4 * m) k hTake hLenPSC (by omega) hk
      · rw [getD_append_right psc₀ _ 0 k (by omega) (by simp [hLenPSC]; omega)]
        rw [hLenPSC]
        rcases (by omega : k = 4 * m ∨ k = 4 * m + 1 ∨ k = 4 * m + 2 ∨ k = 4 * m + 3) with
          rfl | rfl | rfl | rfl
        · have hsub : 4 * m - 4 * m = 0 := by omega
          rw [hsub]; rfl
        · have hsub : 4 * m + 1 - 4 * m = 1 := by omega
          rw [hsub, ha1]; rfl
        · have hsub : 4 * m + 2 - 4 * m = 2 := by omega
          rw [hsub, ha2]; rfl
        · have hsub : 4 * m + 3 - 4 * m = 3 := by omega
          rw [hsub, ha3]; rfl

  rcases hIns with ⟨M_s, M_b, sPos, hP_s, hP_b, hLen_b, hSec, hSign, hSign_n, hCC, hPSC, hBranch⟩
  set n := M_s.crossings.length
  have hMs_len : M_s.crossings.length = n := rfl
  have hMb_len : M_b.crossings.length = n + 1 := hLen_b
  have hVal_Ms : IsValidCheckerboardLink M_s := hKit_val L_s M_s hVal_s hP_s
  have hVal_Mb : IsValidCheckerboardLink M_b := hKit_val L_b M_b hVal_b hP_b
  have hMs_cc_len : M_s.cornerColor.length = 4 * n := hVal_Ms.2.1
  have hMs_psc_len : M_s.portSurfComp.length = 4 * n := hVal_Ms.2.2.2.1
  have h1_Db : 1 ≤ M_b.crossings.length := by omega
  have hComb_Mb := hKit_comb M_b hVal_Mb h1_Db

  rcases hBranch with
    ⟨h1_nf, hMb_nf, hMb_frc, hMb_fsc, hMb_psc0, hSig_pre, hSig_2, hSig_13⟩ |
    ⟨h1_n, hMb_nf, hMb_frc, hMb_fsc, pOut, uFirst, hpOut_lt, hpOut_out,
      hSig_ext, hSig_pOut, hSig_loop, hSig_e2⟩
  · 
    set c₀ := M_b.cornerColor.getD (4 * n + 1) false
    set f' := M_s.numFree - 1
    set α := M_s.freeSurfComp.getD f' 0
    obtain ⟨hc1_eq, _, _, hMb_cc_raw⟩ := tail_cc_eq M_b n M_s.cornerColor hVal_Mb hMb_len hMs_cc_len hCC
    have hc0_not : M_b.cornerColor.getD (4 * n) false = !c₀ := by
      have h : c₀ = !M_b.cornerColor.getD (4 * n) false := hc1_eq
      rw [h, Bool.not_not]
    have hMb_cc : M_b.cornerColor = M_s.cornerColor ++ [!c₀, c₀, !c₀, c₀] := by
      rw [hc0_not, Bool.not_not] at hMb_cc_raw
      exact hMb_cc_raw
    have hBridge_free : ∃ p_even, (p_even = 4 * n ∨ p_even = 4 * n + 2) ∧
        (sigmaArcFlat M_b.crossings p_even = 4 * n + 1 ∨ sigmaArcFlat M_b.crossings p_even = 4 * n + 3) := by
      refine ⟨4 * n + 2, Or.inr rfl, ?_⟩
      rw [hSig_2]
      cases sPos <;> simp
    obtain ⟨_, hMb_psc_raw⟩ := tail_psc_eq M_b n M_s.portSurfComp hVal_Mb hMb_len hMs_psc_len hPSC hBridge_free
    have hMb_psc : M_b.portSurfComp = M_s.portSurfComp ++ [α, α, α, α] := by
      have h0 : M_b.portSurfComp.getD (4 * n) 0 = α := hMb_psc0
      rw [h0] at hMb_psc_raw
      exact hMb_psc_raw
    let W := applyFreeCurl M_s c₀
    have hVal_W : IsValidCheckerboardLink W := hKit_free M_s c₀ hVal_Ms h1_nf
    have hW_len_n1 : W.crossings.length = n + 1 := by
      dsimp [W, applyFreeCurl]; rw [List.length_append]; rfl
    have hLen_W : W.crossings.length = M_b.crossings.length := hW_len_n1.trans hMb_len.symm
    have hArcsW : diagramAllArcsFlat W.crossings =
        diagramAllArcsFlat M_s.crossings ++ [2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 2] :=
      arcs_append M_s.crossings [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 2, true)]
    have hDs_arcs_len : (diagramAllArcsFlat M_s.crossings).length = 4 * n := arcs_len M_s.crossings

    cases sPos
    · 
      simp only [Bool.false_eq_true, ↓reduceIte] at hSig_2 hSig_13
      have hSig_0 : sigmaArcFlat M_b.crossings (4 * n) = 4 * n + 3 := by
        have hinv := (hComb_Mb.2.1 (4 * n + 3) (by omega)).2.2.2.1
        rw [hSig_13] at hinv
        exact hinv
      have hSig_1 : sigmaArcFlat M_b.crossings (4 * n + 1) = 4 * n + 2 := by
        have hinv := (hComb_Mb.2.1 (4 * n + 2) (by omega)).2.2.2.1
        rw [hSig_2] at hinv
        exact hinv
      let K : CheckerboardLink :=
        { crossings := M_s.crossings ++ [(2 * n + 1, 2 * n + 2, 2 * n + 2, 2 * n + 1, false)]
          numFree := f'
          cornerColor := M_s.cornerColor ++ [!c₀, c₀, !c₀, c₀]
          freeRightColor := M_s.freeRightColor.take f'
          numSecondComps := M_s.numSecondComps
          portSurfComp := M_s.portSurfComp ++ [α, α, α, α]
          freeSurfComp := M_s.freeSurfComp.take f' }
      have hK_len_n1 : K.crossings.length = n + 1 := by
        dsimp [K]; rw [List.length_append]; rfl
      have hLen_K : K.crossings.length = M_b.crossings.length := hK_len_n1.trans hMb_len.symm
      have hArcsK : diagramAllArcsFlat K.crossings =
          diagramAllArcsFlat M_s.crossings ++ [2 * n + 1, 2 * n + 2, 2 * n + 2, 2 * n + 1] :=
        arcs_append M_s.crossings [(2 * n + 1, 2 * n + 2, 2 * n + 2, 2 * n + 1, false)]
      have hPerm_KW : (diagramAllArcsFlat K.crossings).Perm (diagramAllArcsFlat W.crossings) := by
        rw [hArcsK, hArcsW]
        apply List.Perm.append_left
        exact List.Perm.cons (2 * n + 1)
          ((List.Perm.cons (2 * n + 2) (List.Perm.swap (2 * n + 1) (2 * n + 2) [])).trans
            (List.Perm.swap (2 * n + 1) (2 * n + 2) [2 * n + 2]))
      have hSign_K : ∀ r < M_b.crossings.length,
          crossingIsPos (K.crossings.getD r (0, 0, 0, 0, true)) =
            crossingIsPos (M_b.crossings.getD r (0, 0, 0, 0, true)) := by
        intro r hr
        by_cases hrn : r < n
        · have hget : K.crossings.getD r (0, 0, 0, 0, true) =
              M_s.crossings.getD r (0, 0, 0, 0, true) :=
            getD_append_left M_s.crossings _ _ r hrn
          rw [hget, hSign r hrn]
        · have hr_eq : r = n := by omega
          subst hr_eq
          have hget : K.crossings.getD n (0, 0, 0, 0, true) =
              (2 * n + 1, 2 * n + 2, 2 * n + 2, 2 * n + 1, false) := by
            change (M_s.crossings ++ [(2 * n + 1, 2 * n + 2, 2 * n + 2, 2 * n + 1, false)]).getD n
              (0, 0, 0, 0, true) = _
            rw [getD_append_right M_s.crossings _ _ n (by omega) (by simp [hMs_len]),
                hMs_len, Nat.sub_self]
            rfl
          rw [hget, hSign_n]
          rfl
      have hArcEq_K : ∀ p < 4 * M_b.crossings.length,
          (diagramAllArcsFlat K.crossings).getD (sigmaArcFlat M_b.crossings p) 0 =
            (diagramAllArcsFlat K.crossings).getD p 0 := by
        intro p hp
        by_cases hp4n : p < 4 * n
        · have h1n_loc : 1 ≤ n := by omega
          have hCs := (hKit_comb M_s hVal_Ms h1n_loc).2.1 p hp4n
          have hq_lt : sigmaArcFlat M_s.crossings p < 4 * n := hCs.2.1
          have hq_eq : sigmaArcFlat M_b.crossings p = sigmaArcFlat M_s.crossings p := hSig_pre p hp4n
          rw [hq_eq, hArcsK,
              getD_append_left _ _ 0 (sigmaArcFlat M_s.crossings p) (by omega),
              getD_append_left _ _ 0 p (by omega)]
          exact hCs.2.2.2.2.2.1
        · have hTail0 : (diagramAllArcsFlat K.crossings).getD (4 * n) 0 = 2 * n + 1 := by
            rw [hArcsK, getD_append_right _ _ 0 (4 * n) (by omega) (by simp [hDs_arcs_len])]
            rw [hDs_arcs_len, Nat.sub_self]; rfl
          have hTail1 : (diagramAllArcsFlat K.crossings).getD (4 * n + 1) 0 = 2 * n + 2 := by
            rw [hArcsK, getD_append_right _ _ 0 (4 * n + 1) (by omega) (by simp [hDs_arcs_len])]
            have hsub : 4 * n + 1 - (diagramAllArcsFlat M_s.crossings).length = 1 := by omega
            rw [hsub]; rfl
          have hTail2 : (diagramAllArcsFlat K.crossings).getD (4 * n + 2) 0 = 2 * n + 2 := by
            rw [hArcsK, getD_append_right _ _ 0 (4 * n + 2) (by omega) (by simp [hDs_arcs_len])]
            have hsub : 4 * n + 2 - (diagramAllArcsFlat M_s.crossings).length = 2 := by omega
            rw [hsub]; rfl
          have hTail3 : (diagramAllArcsFlat K.crossings).getD (4 * n + 3) 0 = 2 * n + 1 := by
            rw [hArcsK, getD_append_right _ _ 0 (4 * n + 3) (by omega) (by simp [hDs_arcs_len])]
            have hsub : 4 * n + 3 - (diagramAllArcsFlat M_s.crossings).length = 3 := by omega
            rw [hsub]; rfl
          rcases (by omega : p = 4 * n ∨ p = 4 * n + 1 ∨ p = 4 * n + 2 ∨ p = 4 * n + 3) with
            rfl | rfl | rfl | rfl
          · rw [hSig_0, hTail3, hTail0]
          · rw [hSig_1, hTail2, hTail1]
          · rw [hSig_2, hTail1, hTail2]
          · rw [hSig_13, hTail0, hTail3]
      obtain ⟨hVal_K, hPerm_Mb_K⟩ :=
        validate_candidate_sync M_b W K hVal_Mb hVal_W h1_Db hLen_W hLen_K hPerm_KW
          hMb_nf.symm hSec.symm hSign_K hArcEq_K
          hMb_cc.symm hMb_psc.symm hMb_frc.symm hMb_fsc.symm
      have hPerm_Lb_K : DiagramPermEquiv L_b K := hKit_trans L_b M_b K hP_b hPerm_Mb_K
      refine ⟨M_s, K, hVal_Ms, hVal_K,
        Relation.ReflTransGen.single ⟨hVal_s, hVal_Ms, Or.inl hP_s⟩,
        Relation.ReflTransGen.single ⟨hVal_b, hVal_K, Or.inl hPerm_Lb_K⟩,
        Or.inr (Or.inl ⟨h1_nf, c₀, rfl⟩)⟩

    · 
      simp only [↓reduceIte] at hSig_2 hSig_13
      have hSig_0 : sigmaArcFlat M_b.crossings (4 * n) = 4 * n + 1 := by
        have hinv := (hComb_Mb.2.1 (4 * n + 1) (by omega)).2.2.2.1
        rw [hSig_13] at hinv
        exact hinv
      have hSig_3 : sigmaArcFlat M_b.crossings (4 * n + 3) = 4 * n + 2 := by
        have hinv := (hComb_Mb.2.1 (4 * n + 2) (by omega)).2.2.2.1
        rw [hSig_2] at hinv
        exact hinv
      have hSign_W : ∀ r < M_b.crossings.length,
          crossingIsPos (W.crossings.getD r (0, 0, 0, 0, true)) =
            crossingIsPos (M_b.crossings.getD r (0, 0, 0, 0, true)) := by
        intro r hr
        by_cases hrn : r < n
        · have hget : W.crossings.getD r (0, 0, 0, 0, true) =
              M_s.crossings.getD r (0, 0, 0, 0, true) :=
            getD_append_left M_s.crossings _ _ r hrn
          rw [hget, hSign r hrn]
        · have hr_eq : r = n := by omega
          subst hr_eq
          have hget : W.crossings.getD n (0, 0, 0, 0, true) =
              (2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 2, true) := by
            change (M_s.crossings ++ [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 2, true)]).getD n
              (0, 0, 0, 0, true) = _
            rw [getD_append_right M_s.crossings _ _ n (by omega) (by simp [hMs_len]),
                hMs_len, Nat.sub_self]
            rfl
          rw [hget, hSign_n]
          rfl
      have hArcEq_W : ∀ p < 4 * M_b.crossings.length,
          (diagramAllArcsFlat W.crossings).getD (sigmaArcFlat M_b.crossings p) 0 =
            (diagramAllArcsFlat W.crossings).getD p 0 := by
        intro p hp
        by_cases hp4n : p < 4 * n
        · have h1n_loc : 1 ≤ n := by omega
          have hCs := (hKit_comb M_s hVal_Ms h1n_loc).2.1 p hp4n
          have hq_lt : sigmaArcFlat M_s.crossings p < 4 * n := hCs.2.1
          have hq_eq : sigmaArcFlat M_b.crossings p = sigmaArcFlat M_s.crossings p := hSig_pre p hp4n
          rw [hq_eq, hArcsW,
              getD_append_left _ _ 0 (sigmaArcFlat M_s.crossings p) (by omega),
              getD_append_left _ _ 0 p (by omega)]
          exact hCs.2.2.2.2.2.1
        · have hTail0 : (diagramAllArcsFlat W.crossings).getD (4 * n) 0 = 2 * n + 1 := by
            rw [hArcsW, getD_append_right _ _ 0 (4 * n) (by omega) (by simp [hDs_arcs_len])]
            rw [hDs_arcs_len, Nat.sub_self]; rfl
          have hTail1 : (diagramAllArcsFlat W.crossings).getD (4 * n + 1) 0 = 2 * n + 1 := by
            rw [hArcsW, getD_append_right _ _ 0 (4 * n + 1) (by omega) (by simp [hDs_arcs_len])]
            have hsub : 4 * n + 1 - (diagramAllArcsFlat M_s.crossings).length = 1 := by omega
            rw [hsub]; rfl
          have hTail2 : (diagramAllArcsFlat W.crossings).getD (4 * n + 2) 0 = 2 * n + 2 := by
            rw [hArcsW, getD_append_right _ _ 0 (4 * n + 2) (by omega) (by simp [hDs_arcs_len])]
            have hsub : 4 * n + 2 - (diagramAllArcsFlat M_s.crossings).length = 2 := by omega
            rw [hsub]; rfl
          have hTail3 : (diagramAllArcsFlat W.crossings).getD (4 * n + 3) 0 = 2 * n + 2 := by
            rw [hArcsW, getD_append_right _ _ 0 (4 * n + 3) (by omega) (by simp [hDs_arcs_len])]
            have hsub : 4 * n + 3 - (diagramAllArcsFlat M_s.crossings).length = 3 := by omega
            rw [hsub]; rfl
          rcases (by omega : p = 4 * n ∨ p = 4 * n + 1 ∨ p = 4 * n + 2 ∨ p = 4 * n + 3) with
            rfl | rfl | rfl | rfl
          · rw [hSig_0, hTail1, hTail0]
          · rw [hSig_13, hTail0, hTail1]
          · rw [hSig_2, hTail3, hTail2]
          · rw [hSig_3, hTail2, hTail3]
      obtain ⟨_, hPerm_Mb_W⟩ :=
        validate_candidate_sync M_b W W hVal_Mb hVal_W h1_Db hLen_W hLen_W
          (List.Perm.refl _) hMb_nf.symm hSec.symm hSign_W hArcEq_W
          hMb_cc.symm hMb_psc.symm hMb_frc.symm hMb_fsc.symm
      have hPerm_Lb_W : DiagramPermEquiv L_b W := hKit_trans L_b M_b W hP_b hPerm_Mb_W
      have hStab_Ls_W : CurlStabilizes L_s W :=
        Relation.ReflTransGen.head
          ⟨hVal_s, hVal_Ms, Or.inl hP_s⟩
          (Relation.ReflTransGen.single ⟨hVal_Ms, hVal_W, Or.inr (Or.inl ⟨h1_nf, c₀, rfl⟩)⟩)
      have hStab_Lb_W : CurlStabilizes L_b W :=
        Relation.ReflTransGen.single ⟨hVal_b, hVal_W, Or.inl hPerm_Lb_W⟩
      exact ⟨W, W, hVal_W, hVal_W, hStab_Ls_W, hStab_Lb_W, Or.inl rfl⟩

  · 
    set pIn := sigmaArcFlat M_s.crossings pOut
    set pU_in := 4 * n
    set pU_out := 4 * n + 2
    set pO_in := if sPos then 4 * n + 3 else 4 * n + 1
    set pO_out := if sPos then 4 * n + 1 else 4 * n + 3
    set e1_in := if uFirst then pU_in else pO_in
    set e1_out := if uFirst then pU_out else pO_out
    set e2_in := if uFirst then pO_in else pU_in
    set e2_out := if uFirst then pO_out else pU_out

    have hComb_Ms := hKit_comb M_s hVal_Ms h1_n
    have hpOut_props := hComb_Ms.2.1 pOut hpOut_lt
    set a₀ := (diagramAllArcsFlat M_s.crossings).getD pOut 0
    have ha₀_mem : a₀ ∈ Set.Icc 1 (2 * n) := hpOut_props.1
    have hpIn_lt : pIn < 4 * n := hpOut_props.2.1
    have hpIn_ne : pIn ≠ pOut := hpOut_props.2.2.1
    have hSig_pIn_Ds : sigmaArcFlat M_s.crossings pIn = pOut := hpOut_props.2.2.2.1
    have hpIn_in : refPortIn M_s.crossings pIn = true := by
      have h := hpOut_props.2.2.2.2.1
      rw [hpOut_out] at h
      exact h
    have ha₀_pIn : (diagramAllArcsFlat M_s.crossings).getD pIn 0 = a₀ := hpOut_props.2.2.2.2.2.1
    have ha₀_iff_Ds : ∀ p < 4 * n,
        (diagramAllArcsFlat M_s.crossings).getD p 0 = a₀ ↔ (p = pOut ∨ p = pIn) := by
      intro p hp
      constructor
      · intro heq
        by_cases hpo : p = pOut
        · exact Or.inl hpo
        · exact Or.inr ((hComb_Ms.2.2.1 pOut p hpOut_lt hp hpo).mp heq)
      · rintro (rfl | rfl)
        · rfl
        · exact ha₀_pIn

    let π : ℕ → ℕ := fun x => Equiv.swap a₀ (2 * n) x
    have h2n_mem : 2 * n ∈ Set.Icc 1 (2 * n) := ⟨by omega, le_rfl⟩
    have hπ_maps : Set.MapsTo π (Set.Icc 1 (2 * n)) (Set.Icc 1 (2 * n)) := by
      intro x hx
      dsimp only [π]
      by_cases hx1 : x = a₀
      · subst hx1; rw [Equiv.swap_apply_left]; exact h2n_mem
      · by_cases hx2 : x = 2 * n
        · subst hx2; rw [Equiv.swap_apply_right]; exact ha₀_mem
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]; exact hx
    have hπ_bij : Set.BijOn π (Set.Icc 1 (2 * n)) (Set.Icc 1 (2 * n)) := by
      refine ⟨hπ_maps, (Equiv.swap a₀ (2 * n)).injective.injOn, ?_⟩
      intro y hy
      refine ⟨π y, hπ_maps hy, ?_⟩
      dsimp only [π]
      exact Equiv.swap_apply_self a₀ (2 * n) y

    let M₁ : CheckerboardLink := { M_s with crossings := relabelCrossingArcs π M_s.crossings }
    have hM₁_len : M₁.crossings.length = n := by simp [M₁, relabelCrossingArcs, hMs_len]
    have h1_D₁ : 1 ≤ M₁.crossings.length := by omega
    obtain ⟨hPerm_Ms_M₁, hSig_D₁⟩ := hKit_relabel M_s π hVal_Ms h1_n hπ_bij
    have hVal_M₁ : IsValidCheckerboardLink M₁ := hKit_val M_s M₁ hVal_Ms hPerm_Ms_M₁
    have hPerm_Ls_M₁ : DiagramPermEquiv L_s M₁ := hKit_trans L_s M_s M₁ hP_s hPerm_Ms_M₁
    have hComb_M₁ := hKit_comb M₁ hVal_M₁ h1_D₁

    have hDs_arcs_len : (diagramAllArcsFlat M_s.crossings).length = 4 * n := arcs_len M_s.crossings
    have hArc_D₁_get : ∀ p < 4 * n,
        (diagramAllArcsFlat M₁.crossings).getD p 0 = π ((diagramAllArcsFlat M_s.crossings).getD p 0) := by
      intro p hp
      change (diagramAllArcsFlat (relabelCrossingArcs π M_s.crossings)).getD p 0 = _
      rw [arcs_relabel π M_s.crossings]
      exact getD_map_eq (diagramAllArcsFlat M_s.crossings) π 0 0 p (by omega)

    have h2n_iff_D₁ : ∀ p < 4 * n,
        (diagramAllArcsFlat M₁.crossings).getD p 0 = 2 * n ↔ (p = pOut ∨ p = pIn) := by
      intro p hp
      rw [hArc_D₁_get p hp]
      have hπ_a₀ : π a₀ = 2 * n := Equiv.swap_apply_left a₀ (2 * n)
      rw [← hπ_a₀, (Equiv.swap a₀ (2 * n)).injective.eq_iff]
      exact ha₀_iff_Ds p hp

    have hSign_D₁_Ds : ∀ r < n,
        crossingIsPos (M₁.crossings.getD r (0, 0, 0, 0, true)) =
          crossingIsPos (M_s.crossings.getD r (0, 0, 0, 0, true)) := by
      intro r hr
      have hr1 : r < M₁.crossings.length := by omega
      rw [List.getD_eq_getElem M₁.crossings _ hr1, List.getD_eq_getElem M_s.crossings _ hr]
      simp [M₁, relabelCrossingArcs, crossingIsPos]

    have hRef_D₁ : ∀ p : ℕ, refPortIn M₁.crossings p = refPortIn M_s.crossings p :=
      refPortIn_congr M₁.crossings M_s.crossings hM₁_len (fun r hr => hSign_D₁_Ds r (hM₁_len ▸ hr))

    have hEnt_eq : entryPortOfArc M₁.crossings (2 * n) = pIn := by
      have hEnt := hComb_M₁.2.2.2 (2 * n) (by rw [hM₁_len]; exact h2n_mem)
      rcases hEnt with ⟨hEnt_lt, hEnt_arc, hEnt_in⟩
      rw [hM₁_len] at hEnt_lt
      rcases (h2n_iff_D₁ _ hEnt_lt).mp hEnt_arc with h_out | h_in
      · rw [h_out, hRef_D₁ pOut, hpOut_out] at hEnt_in
        cases hEnt_in
      · exact h_in

    set baseCr := replaceArcAtEntry M₁.crossings (2 * n) (2 * n + 2)
    have hBase_len : baseCr.length = n := by
      simp [baseCr, replaceArcAtEntry, hM₁_len]
    have hSign_base : ∀ r < n,
        crossingIsPos (baseCr.getD r (0, 0, 0, 0, true)) =
          crossingIsPos (M_s.crossings.getD r (0, 0, 0, 0, true)) := by
      intro r hr
      have hrb : r < baseCr.length := by omega
      rw [List.getD_eq_getElem baseCr _ hrb]
      simp only [baseCr, replaceArcAtEntry, List.getElem_map, List.getElem_range, crossingIsPos]
      exact hSign_D₁_Ds r hr

    have hBase_arc : ∀ p < 4 * n,
        (diagramAllArcsFlat baseCr).getD p 0 =
          if p = pIn then 2 * n + 2 else (diagramAllArcsFlat M₁.crossings).getD p 0 := by
      intro p hp
      have hp_b : p < 4 * baseCr.length := by omega
      have hp_1 : p < 4 * M₁.crossings.length := by omega
      rw [arcs_getD_div_mod baseCr p hp_b, arcs_getD_div_mod M₁.crossings p hp_1]
      have hr_b : p / 4 < baseCr.length := by omega
      have h_get_b : baseCr.getD (p / 4) (0, 0, 0, 0, true) =
          (let c := M₁.crossings.getD (p / 4) (0, 0, 0, 0, true)
           let upd := fun j cur => if cur == 2 * n && refPortIn M₁.crossings (4 * (p / 4) + j) then 2 * n + 2 else cur
           (upd 0 c.1, upd 1 c.2.1, upd 2 c.2.2.1, upd 3 c.2.2.2.1, c.2.2.2.2)) := by
        rw [List.getD_eq_getElem baseCr _ hr_b]
        simp [baseCr, replaceArcAtEntry]
      rw [h_get_b]
      have h_cond_eq : ∀ (cur : ℕ),
          (cur = (diagramAllArcsFlat M₁.crossings).getD p 0) →
          (if (cur == 2 * n) && refPortIn M₁.crossings p then 2 * n + 2 else cur) =
            (if p = pIn then 2 * n + 2 else cur) := by
        intro cur hcur
        by_cases hp_in : p = pIn
        · subst hp_in
          have hcur2n : cur = 2 * n := hcur.trans ((h2n_iff_D₁ pIn hpIn_lt).mpr (Or.inr rfl))
          have href_in : refPortIn M₁.crossings pIn = true := (hRef_D₁ pIn).trans hpIn_in
          simp [hcur2n, href_in]
        · have hfalse : ((cur == 2 * n) && refPortIn M₁.crossings p) = false := by
            cases hb : (cur == 2 * n) && refPortIn M₁.crossings p
            · rfl
            · simp only [Bool.and_eq_true, beq_iff_eq] at hb
              have h2n_p : (diagramAllArcsFlat M₁.crossings).getD p 0 = 2 * n := hcur.symm.trans hb.1
              rcases (h2n_iff_D₁ p hp).mp h2n_p with h_out | h_in
              · have href_out : refPortIn M₁.crossings pOut = false := (hRef_D₁ pOut).trans hpOut_out
                rw [h_out, href_out] at hb
                cases hb.2
              · exact False.elim (hp_in h_in)
          rw [hfalse]
          simp [hp_in]
      rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with h0 | h1 | h2 | h3
      · have h4 : 4 * (p / 4) + 0 = p := by omega
        have hcur : (M₁.crossings.getD (p / 4) (0, 0, 0, 0, true)).1 =
            (diagramAllArcsFlat M₁.crossings).getD p 0 := by
          rw [arcs_getD_div_mod M₁.crossings p hp_1, h0]; rfl
        simpa [h0, h4] using h_cond_eq _ hcur
      · have h4 : 4 * (p / 4) + 1 = p := by omega
        have hcur : (M₁.crossings.getD (p / 4) (0, 0, 0, 0, true)).2.1 =
            (diagramAllArcsFlat M₁.crossings).getD p 0 := by
          rw [arcs_getD_div_mod M₁.crossings p hp_1, h1]; rfl
        simpa [h1, h4] using h_cond_eq _ hcur
      · have h4 : 4 * (p / 4) + 2 = p := by omega
        have hcur : (M₁.crossings.getD (p / 4) (0, 0, 0, 0, true)).2.2.1 =
            (diagramAllArcsFlat M₁.crossings).getD p 0 := by
          rw [arcs_getD_div_mod M₁.crossings p hp_1, h2]; rfl
        simpa [h2, h4] using h_cond_eq _ hcur
      · have h4 : 4 * (p / 4) + 3 = p := by omega
        have hcur : (M₁.crossings.getD (p / 4) (0, 0, 0, 0, true)).2.2.2.1 =
            (diagramAllArcsFlat M₁.crossings).getD p 0 := by
          rw [arcs_getD_div_mod M₁.crossings p hp_1, h3]; rfl
        simpa [h3, h4] using h_cond_eq _ hcur

    let W := applyR1Add M₁ R1Variant.posRight
    have hVal_W : IsValidCheckerboardLink W := hKit_r1pos M₁ hVal_M₁ h1_D₁
    have hW_cr_eq : W.crossings = baseCr ++ [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)] := by
      dsimp [W, applyR1Add]
      rw [hM₁_len]
    have hLen_W : W.crossings.length = M_b.crossings.length := by
      rw [hW_cr_eq, List.length_append, hBase_len, hMb_len]; rfl
    have hArcs_W_eq : diagramAllArcsFlat W.crossings =
        diagramAllArcsFlat baseCr ++ [2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n] := by
      rw [hW_cr_eq]
      exact arcs_append baseCr [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)]

    let v : R1Variant :=
      match sPos, uFirst with
      | true,  true  => R1Variant.posLeft
      | true,  false => R1Variant.posRight
      | false, true  => R1Variant.negRight
      | false, false => R1Variant.negLeft
    let K := applyR1Add M₁ v

    let newCr : Crossing :=
      match sPos, uFirst with
      | true,  true  => (2 * n, 2 * n + 2, 2 * n + 1, 2 * n + 1, true)
      | true,  false => (2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)
      | false, true  => (2 * n, 2 * n + 1, 2 * n + 1, 2 * n + 2, false)
      | false, false => (2 * n + 1, 2 * n, 2 * n + 2, 2 * n + 1, false)
    have hK_cr_eq : K.crossings = baseCr ++ [newCr] := by
      dsimp [K, applyR1Add]
      rw [hM₁_len]
      cases sPos <;> cases uFirst <;> rfl
    have hLen_K : K.crossings.length = M_b.crossings.length := by
      rw [hK_cr_eq, List.length_append, hBase_len, hMb_len]; rfl

    have hArcs_K_eq : diagramAllArcsFlat K.crossings =
        diagramAllArcsFlat baseCr ++ [newCr.1, newCr.2.1, newCr.2.2.1, newCr.2.2.2.1] := by
      rw [hK_cr_eq]
      exact arcs_append baseCr [newCr]

    have hPerm_KW : (diagramAllArcsFlat K.crossings).Perm (diagramAllArcsFlat W.crossings) := by
      rw [hArcs_K_eq, hArcs_W_eq]
      apply List.Perm.append_left
      cases sPos <;> cases uFirst
      · dsimp [newCr]
        exact List.Perm.cons (2 * n + 1)
          ((List.Perm.cons (2 * n) (List.Perm.swap (2 * n + 1) (2 * n + 2) [])).trans
            ((List.Perm.swap (2 * n + 1) (2 * n) [2 * n + 2]).trans
              (List.Perm.cons (2 * n + 1) (List.Perm.swap (2 * n + 2) (2 * n) []))))
      · dsimp [newCr]
        exact (List.Perm.swap (2 * n + 1) (2 * n) [2 * n + 1, 2 * n + 2]).trans
          ((List.Perm.cons (2 * n + 1) (List.Perm.swap (2 * n + 1) (2 * n) [2 * n + 2])).trans
            (List.Perm.cons (2 * n + 1)
              (List.Perm.cons (2 * n + 1) (List.Perm.swap (2 * n + 2) (2 * n) []))))
      · dsimp [newCr]
        exact List.Perm.refl _
      · dsimp [newCr]
        exact (List.Perm.swap (2 * n + 2) (2 * n) [2 * n + 1, 2 * n + 1]).trans
          ((List.Perm.cons (2 * n + 2) (List.Perm.swap (2 * n + 1) (2 * n) [2 * n + 1])).trans
            ((List.Perm.swap (2 * n + 1) (2 * n + 2) [2 * n, 2 * n + 1]).trans
              ((List.Perm.cons (2 * n + 1)
                (List.Perm.cons (2 * n + 2) (List.Perm.swap (2 * n + 1) (2 * n) []))).trans
                (List.Perm.cons (2 * n + 1)
                  (List.Perm.swap (2 * n + 1) (2 * n + 2) [2 * n])))))

    set cR := M_s.cornerColor.getD pIn false
    set α := M_s.portSurfComp.getD pIn 0
    have hMb_cR : M_b.cornerColor.getD pIn false = cR :=
      getD_take_eq M_b.cornerColor M_s.cornerColor false (4 * n) pIn
        hCC hMs_cc_len (by rw [hVal_Mb.2.1, hMb_len]; omega) hpIn_lt
    have hMb_α : M_b.portSurfComp.getD pIn 0 = α :=
      getD_take_eq M_b.portSurfComp M_s.portSurfComp 0 (4 * n) pIn
        hPSC hMs_psc_len (by rw [hVal_Mb.2.2.2.1, hMb_len]; omega) hpIn_lt

    have he2_lt : e2_out < 4 * M_b.crossings.length := by
      cases sPos <;> cases uFirst <;> dsimp [e2_out, pO_out, pU_out] <;> omega
    have he1_out_lt : e1_out < 4 * M_b.crossings.length := by
      cases sPos <;> cases uFirst <;> dsimp [e1_out, pO_out, pU_out] <;> omega
    have hMb_e2_col : M_b.cornerColor.getD e2_out false = !cR := by
      have hcol := (hComb_Mb.2.1 e2_out he2_lt).2.2.2.2.2.2
      rw [hSig_e2, hMb_cR] at hcol
      exact Bool.not_inj (by rw [Bool.not_not, ← hcol])

    obtain ⟨hc1_b, hc2_b, hc3_b, hMb_cc_tail⟩ :=
      tail_cc_eq M_b n M_s.cornerColor hVal_Mb hMb_len hMs_cc_len hCC
    set c₀_b := M_b.cornerColor.getD (4 * n) false

    have hCC_K : K.cornerColor = M_b.cornerColor := by
      dsimp [K, applyR1Add]
      rw [hM₁_len, hEnt_eq]
      change (M_s.cornerColor ++ _) = M_b.cornerColor
      rw [hMb_cc_tail]
      cases sPos <;> cases uFirst
      · dsimp [v, e2_out, pO_out, pU_out] at hMb_e2_col ⊢
        have hc0 : c₀_b = !cR := hc2_b.symm.trans hMb_e2_col
        rw [hc0, Bool.not_not]
      · dsimp [v, e2_out, pO_out, pU_out] at hMb_e2_col ⊢
        have hc0 : c₀_b = cR := Bool.not_inj (hc3_b.symm.trans hMb_e2_col)
        rw [hc0]
      · dsimp [v, e2_out, pO_out, pU_out] at hMb_e2_col ⊢
        have hc0 : c₀_b = !cR := hc2_b.symm.trans hMb_e2_col
        rw [hc0, Bool.not_not]
      · dsimp [v, e2_out, pO_out, pU_out] at hMb_e2_col ⊢
        have hc0 : c₀_b = cR := Bool.not_inj (hc1_b.symm.trans hMb_e2_col)
        rw [hc0]

    have hSig_e2_in_inv : sigmaArcFlat M_b.crossings e2_in = e1_out := by
      have hinv := (hComb_Mb.2.1 e1_out he1_out_lt).2.2.2.1
      rw [hSig_loop] at hinv
      exact hinv
    have hBridge_act : ∃ p_even, (p_even = 4 * n ∨ p_even = 4 * n + 2) ∧
        (sigmaArcFlat M_b.crossings p_even = 4 * n + 1 ∨
         sigmaArcFlat M_b.crossings p_even = 4 * n + 3) := by
      cases uFirst
      · refine ⟨4 * n, Or.inl rfl, ?_⟩
        have h : sigmaArcFlat M_b.crossings (4 * n) = e1_out := hSig_e2_in_inv
        rw [h]
        cases sPos <;> simp [e1_out, pO_out]
      · refine ⟨4 * n + 2, Or.inr rfl, ?_⟩
        have h : sigmaArcFlat M_b.crossings (4 * n + 2) = e2_in := hSig_loop
        rw [h]
        cases sPos <;> simp [e2_in, pO_in]

    obtain ⟨hTailPSC_all, hMb_psc_tail⟩ :=
      tail_psc_eq M_b n M_s.portSurfComp hVal_Mb hMb_len hMs_psc_len hPSC hBridge_act
    set α_b := M_b.portSurfComp.getD (4 * n) 0
    have hα_eq : α_b = α := by
      have he2_psc : M_b.portSurfComp.getD e2_out 0 = α_b := by
        cases sPos <;> cases uFirst
        · exact hTailPSC_all 2 (by decide)
        · exact hTailPSC_all 3 (by decide)
        · exact hTailPSC_all 2 (by decide)
        · exact hTailPSC_all 1 (by decide)
      have hsig_psc := hVal_Mb.2.2.2.2.2.2.2.1 e2_out he2_lt
      rw [hSig_e2, hMb_α, he2_psc] at hsig_psc
      exact hsig_psc.symm
    have hPSC_K : K.portSurfComp = M_b.portSurfComp := by
      have hK_psc : K.portSurfComp = M_s.portSurfComp ++ [α, α, α, α] := by
        dsimp [K, applyR1Add]
        rw [hM₁_len, hEnt_eq]
      rw [hK_psc, hMb_psc_tail, hα_eq]

    have hSig_e1_in_inv : sigmaArcFlat M_b.crossings e1_in = pOut := by
      have hinv := (hComb_Mb.2.1 pOut (by omega)).2.2.2.1
      rw [hSig_pOut] at hinv
      exact hinv
    have hSig_pIn_Db : sigmaArcFlat M_b.crossings pIn = e2_out := by
      have hinv := (hComb_Mb.2.1 e2_out he2_lt).2.2.2.1
      rw [hSig_e2] at hinv
      exact hinv

    have hBase_arcs_len : (diagramAllArcsFlat baseCr).length = 4 * n := by
      rw [arcs_len baseCr, hBase_len]

    have hK_arc_pre : ∀ m < 4 * n,
        (diagramAllArcsFlat K.crossings).getD m 0 =
          if m = pIn then 2 * n + 2 else (diagramAllArcsFlat M₁.crossings).getD m 0 := by
      intro m hm
      rw [hArcs_K_eq, getD_append_left _ _ 0 m (by omega)]
      exact hBase_arc m hm

    have hK_arc_pOut : (diagramAllArcsFlat K.crossings).getD pOut 0 = 2 * n := by
      rw [hK_arc_pre pOut hpOut_lt]
      simp only [Ne.symm hpIn_ne, ↓reduceIte]
      exact (h2n_iff_D₁ pOut hpOut_lt).mpr (Or.inl rfl)
    have hK_arc_pIn : (diagramAllArcsFlat K.crossings).getD pIn 0 = 2 * n + 2 := by
      rw [hK_arc_pre pIn hpIn_lt]
      simp only [↓reduceIte]

    have hK_tail_get : ∀ j < 4,
        (diagramAllArcsFlat K.crossings).getD (4 * n + j) 0 =
          [newCr.1, newCr.2.1, newCr.2.2.1, newCr.2.2.2.1].getD j 0 := by
      intro j hj
      rw [hArcs_K_eq, getD_append_right _ _ 0 (4 * n + j) (by omega) (by simp [hBase_arcs_len]; omega)]
      have hsub : 4 * n + j - (diagramAllArcsFlat baseCr).length = j := by omega
      rw [hsub]

    have hK_arc_e1_in : (diagramAllArcsFlat K.crossings).getD e1_in 0 = 2 * n := by
      cases sPos <;> cases uFirst
      · exact hK_tail_get 1 (by decide)
      · exact hK_tail_get 0 (by decide)
      · exact hK_tail_get 3 (by decide)
      · exact hK_tail_get 0 (by decide)
    have hK_arc_e1_out : (diagramAllArcsFlat K.crossings).getD e1_out 0 = 2 * n + 1 := by
      cases sPos <;> cases uFirst
      · exact hK_tail_get 3 (by decide)
      · exact hK_tail_get 2 (by decide)
      · exact hK_tail_get 1 (by decide)
      · exact hK_tail_get 2 (by decide)
    have hK_arc_e2_in : (diagramAllArcsFlat K.crossings).getD e2_in 0 = 2 * n + 1 := by
      cases sPos <;> cases uFirst
      · exact hK_tail_get 0 (by decide)
      · exact hK_tail_get 1 (by decide)
      · exact hK_tail_get 0 (by decide)
      · exact hK_tail_get 3 (by decide)
    have hK_arc_e2_out : (diagramAllArcsFlat K.crossings).getD e2_out 0 = 2 * n + 2 := by
      cases sPos <;> cases uFirst
      · exact hK_tail_get 2 (by decide)
      · exact hK_tail_get 3 (by decide)
      · exact hK_tail_get 2 (by decide)
      · exact hK_tail_get 1 (by decide)

    have hArcEq_K : ∀ p < 4 * M_b.crossings.length,
        (diagramAllArcsFlat K.crossings).getD (sigmaArcFlat M_b.crossings p) 0 =
          (diagramAllArcsFlat K.crossings).getD p 0 := by
      intro p hp
      by_cases hp4n : p < 4 * n
      · by_cases hpo : p = pOut
        · subst hpo
          rw [hSig_pOut, hK_arc_e1_in, hK_arc_pOut]
        · by_cases hpi : p = pIn
          · subst hpi
            rw [hSig_pIn_Db, hK_arc_e2_out, hK_arc_pIn]
          · have hq_eq : sigmaArcFlat M_b.crossings p = sigmaArcFlat M_s.crossings p :=
              hSig_ext p hp4n hpo hpi
            have hq_lt : sigmaArcFlat M_s.crossings p < 4 * n := (hComb_Ms.2.1 p hp4n).2.1
            have hq_ne_in : sigmaArcFlat M_s.crossings p ≠ pIn := by
              intro h_eq
              apply hpo
              have hinv := (hComb_Ms.2.1 p hp4n).2.2.2.1
              rw [h_eq, hSig_pIn_Ds] at hinv
              exact hinv.symm
            rw [hq_eq, hK_arc_pre (sigmaArcFlat M_s.crossings p) hq_lt, hK_arc_pre p hp4n]
            simp only [hq_ne_in, hpi, ↓reduceIte]
            rw [← hSig_D₁ p hp4n]
            exact (hComb_M₁.2.1 p (by omega)).2.2.2.2.2.1
      · have hp_e : p = e1_in ∨ p = e1_out ∨ p = e2_in ∨ p = e2_out := by
          have hp_b : 4 * n ≤ p ∧ p < 4 * n + 4 := by omega
          cases sPos <;> cases uFirst <;>
            dsimp [e1_in, e1_out, e2_in, e2_out, pU_in, pU_out, pO_in, pO_out] <;> omega
        rcases hp_e with rfl | rfl | rfl | rfl
        · rw [hSig_e1_in_inv, hK_arc_pOut, hK_arc_e1_in]
        · rw [hSig_loop, hK_arc_e2_in, hK_arc_e1_out]
        · rw [hSig_e2_in_inv, hK_arc_e1_out, hK_arc_e2_in]
        · rw [hSig_e2, hK_arc_pIn, hK_arc_e2_out]

    have hSign_K : ∀ r < M_b.crossings.length,
        crossingIsPos (K.crossings.getD r (0, 0, 0, 0, true)) =
          crossingIsPos (M_b.crossings.getD r (0, 0, 0, 0, true)) := by
      intro r hr
      rw [hK_cr_eq]
      by_cases hrn : r < n
      · rw [getD_append_left baseCr [newCr] _ r (by omega), hSign_base r hrn, hSign r hrn]
      · have hr_eq : r = n := by omega
        subst hr_eq
        have hget : (baseCr ++ [newCr]).getD n (0, 0, 0, 0, true) = newCr := by
          rw [getD_append_right baseCr [newCr] (0, 0, 0, 0, true) n (by omega) (by simp [hBase_len]),
              hBase_len, Nat.sub_self]
          rfl
        rw [hget, hSign_n]
        cases sPos <;> cases uFirst <;> rfl

    have hNF_K : K.numFree = M_b.numFree := by
      dsimp [K, applyR1Add]
      cases sPos <;> cases uFirst <;> exact hMb_nf.symm
    have hNS_K : K.numSecondComps = M_b.numSecondComps := by
      dsimp [K, applyR1Add]
      cases sPos <;> cases uFirst <;> exact hSec.symm
    have hFRC_K : K.freeRightColor = M_b.freeRightColor := by
      dsimp [K, applyR1Add]
      cases sPos <;> cases uFirst <;> exact hMb_frc.symm
    have hFSC_K : K.freeSurfComp = M_b.freeSurfComp := by
      dsimp [K, applyR1Add]
      cases sPos <;> cases uFirst <;> exact hMb_fsc.symm

    obtain ⟨hVal_K, hPerm_Mb_K⟩ :=
      validate_candidate_sync M_b W K hVal_Mb hVal_W h1_Db hLen_W hLen_K hPerm_KW
        hNF_K hNS_K hSign_K hArcEq_K hCC_K hPSC_K hFRC_K hFSC_K
    have hPerm_Lb_K : DiagramPermEquiv L_b K := hKit_trans L_b M_b K hP_b hPerm_Mb_K

    refine ⟨M₁, K, hVal_M₁, hVal_K,
      Relation.ReflTransGen.single ⟨hVal_s, hVal_M₁, Or.inl hPerm_Ls_M₁⟩,
      Relation.ReflTransGen.single ⟨hVal_b, hVal_K, Or.inl hPerm_Lb_K⟩,
      Or.inr (Or.inr (Or.inl ⟨h1_D₁, v, rfl⟩))⟩

