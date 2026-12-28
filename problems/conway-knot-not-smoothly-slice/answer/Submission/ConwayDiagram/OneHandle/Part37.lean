import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part06

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem generic_ray_tet_and_subdiv_parity : senc_LocalRayParityToolkitProp :=
by
  have hR3Ext : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hMkR3 : ∀ x y z : ℝ,
      (BraidClosure.mkR3 x y z) 0 = x ∧
      (BraidClosure.mkR3 x y z) 1 = y ∧
      (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; simp [BraidClosure.mkR3]
  have hInnerR3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have hNormSqR3 : ∀ u : R3, ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
    intro u
    have hsq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hsq
    have h0 : ‖u.ofLp 0‖ ^ 2 = (u 0) ^ 2 := by simp [Real.norm_eq_abs]
    have h1 : ‖u.ofLp 1‖ ^ 2 = (u 1) ^ 2 := by simp [Real.norm_eq_abs]
    have h2 : ‖u.ofLp 2‖ ^ 2 = (u 2) ^ 2 := by simp [Real.norm_eq_abs]
    linarith
  have hCramerVec : ∀ e₁ e₂ v w : R3,
      det3Vec w e₂ v • e₁ + det3Vec e₁ w v • e₂ + det3Vec e₁ e₂ w • v =
        det3Vec e₁ e₂ v • w := by
    intro e₁ e₂ v w
    apply hR3Ext <;> { simp [det3Vec]; ring }
  have hDetCrossSelf : ∀ e₁ e₂ : R3,
      det3Vec e₁ e₂ (crossR3 e₁ e₂) =
        (crossR3 e₁ e₂ 0) ^ 2 + (crossR3 e₁ e₂ 1) ^ 2 + (crossR3 e₁ e₂ 2) ^ 2 := by
    intro e₁ e₂; simp [det3Vec, crossR3, BraidClosure.mkR3]; ring
  have hCrossNePos : ∀ u : R3, u ≠ 0 → 0 < (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
    intro u hu
    by_contra hle
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    exact hu (hR3Ext u 0 h0 h1 h2)
  have hColIffCross : ∀ t : R3 × R3 × R3,
      Collinear ℝ (surfTriVerts t) ↔ crossR3 (t.2.1 - t.1) (t.2.2 - t.1) = 0 := by
    intro ⟨a, b, c⟩
    have ha_mem : a ∈ (surfTriVerts (a, b, c)) := by simp [surfTriVerts]
    constructor
    · intro hCol
      obtain ⟨u, hu⟩ := (collinear_iff_of_mem ha_mem).mp hCol
      obtain ⟨r₁, hr₁⟩ := hu b (by simp [surfTriVerts])
      obtain ⟨r₂, hr₂⟩ := hu c (by simp [surfTriVerts])
      have hb : b - a = r₁ • u := by rw [hr₁, vadd_eq_add, add_sub_cancel_right]
      have hc : c - a = r₂ • u := by rw [hr₂, vadd_eq_add, add_sub_cancel_right]
      rw [hb, hc]
      apply hR3Ext <;> { simp [crossR3, BraidClosure.mkR3]; ring }
    · intro hCross
      let d₁ := b - a
      let d₂ := c - a
      change crossR3 d₁ d₂ = 0 at hCross
      by_cases he1 : d₁ = 0
      · have hba : b = a := sub_eq_zero.mp he1
        have hSet : surfTriVerts (a, b, c) = ({a, c} : Set R3) := by
          ext x; simp [surfTriVerts, hba]
        rw [hSet]
        exact collinear_pair ℝ a c
      · have hCoordNe : d₁ 0 ≠ 0 ∨ d₁ 1 ≠ 0 ∨ d₁ 2 ≠ 0 := by
          by_contra hall
          have h0 : d₁ 0 = 0 := not_ne_iff.mp fun h => hall (Or.inl h)
          have h1 : d₁ 1 = 0 := not_ne_iff.mp fun h => hall (Or.inr (Or.inl h))
          have h2 : d₁ 2 = 0 := not_ne_iff.mp fun h => hall (Or.inr (Or.inr h))
          exact he1 (hR3Ext d₁ 0 h0 h1 h2)
        have hc0 : d₁ 1 * d₂ 2 - d₁ 2 * d₂ 1 = 0 := by
          have h := congrArg (fun z : R3 => z 0) hCross
          simpa [crossR3, (hMkR3 _ _ _).1] using h
        have hc1 : d₁ 2 * d₂ 0 - d₁ 0 * d₂ 2 = 0 := by
          have h := congrArg (fun z : R3 => z 1) hCross
          simpa [crossR3, (hMkR3 _ _ _).2.1] using h
        have hc2 : d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0 = 0 := by
          have h := congrArg (fun z : R3 => z 2) hCross
          simpa [crossR3, (hMkR3 _ _ _).2.2] using h
        have hProp : ∃ r : ℝ, d₂ = r • d₁ := by
          rcases hCoordNe with h0 | h1 | h2
          · refine ⟨d₂ 0 / d₁ 0, hR3Ext _ _ ?_ ?_ ?_⟩
            · change d₂ 0 = (d₂ 0 / d₁ 0) * d₁ 0; exact (div_mul_cancel₀ _ h0).symm
            · change d₂ 1 = (d₂ 0 / d₁ 0) * d₁ 1; field_simp [h0]; linarith
            · change d₂ 2 = (d₂ 0 / d₁ 0) * d₁ 2; field_simp [h0]; linarith
          · refine ⟨d₂ 1 / d₁ 1, hR3Ext _ _ ?_ ?_ ?_⟩
            · change d₂ 0 = (d₂ 1 / d₁ 1) * d₁ 0; field_simp [h1]; linarith
            · change d₂ 1 = (d₂ 1 / d₁ 1) * d₁ 1; exact (div_mul_cancel₀ _ h1).symm
            · change d₂ 2 = (d₂ 1 / d₁ 1) * d₁ 2; field_simp [h1]; linarith
          · refine ⟨d₂ 2 / d₁ 2, hR3Ext _ _ ?_ ?_ ?_⟩
            · change d₂ 0 = (d₂ 2 / d₁ 2) * d₁ 0; field_simp [h2]; linarith
            · change d₂ 1 = (d₂ 2 / d₁ 2) * d₁ 1; field_simp [h2]; linarith
            · change d₂ 2 = (d₂ 2 / d₁ 2) * d₁ 2; exact (div_mul_cancel₀ _ h2).symm
        obtain ⟨r, hr⟩ := hProp
        rw [collinear_iff_of_mem ha_mem]
        refine ⟨d₁, fun p hp => ?_⟩
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by dsimp [d₁]; simp⟩
        · refine ⟨r, ?_⟩
          rw [vadd_eq_add, ← hr]; dsimp [d₂]; abel
  have hTriHullIff : ∀ t : R3 × R3 × R3, ∀ x : R3,
      x ∈ surfTriHull t ↔
        ∃ b₁ b₂ : ℝ, 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ b₁ + b₂ ≤ 1 ∧
          x = t.1 + b₁ • (t.2.1 - t.1) + b₂ • (t.2.2 - t.1) := by
    intro ⟨a, b, c⟩ x
    let S : Set R3 := {z | ∃ b₁ b₂ : ℝ, 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ b₁ + b₂ ≤ 1 ∧
      z = a + b₁ • (b - a) + b₂ • (c - a)}
    constructor
    · intro hx
      have hConvS : Convex ℝ S := by
        intro z₁ hz₁ z₂ hz₂ α β hα hβ hαβ
        rcases hz₁ with ⟨b₁, b₂, hb₁, hb₂, hbs, rfl⟩
        rcases hz₂ with ⟨c₁, c₂, hc₁, hc₂, hcs, rfl⟩
        refine ⟨α * b₁ + β * c₁, α * b₂ + β * c₂, by positivity, by positivity, by nlinarith, ?_⟩
        calc α • (a + b₁ • (b - a) + b₂ • (c - a)) + β • (a + c₁ • (b - a) + c₂ • (c - a))
            = (α + β) • a + (α * b₁ + β * c₁) • (b - a) + (α * b₂ + β * c₂) • (c - a) := by
                module
          _ = a + (α * b₁ + β * c₁) • (b - a) + (α * b₂ + β * c₂) • (c - a) := by
                rw [hαβ, one_smul]
      have hSub : surfTriVerts (a, b, c) ⊆ S := by
        intro z hz
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 1, le_rfl, by norm_num, by norm_num, by simp⟩
      exact convexHull_min hSub hConvS hx
    · rintro ⟨b₁, b₂, hb₁, hb₂, hbs, rfl⟩
      have ha : a ∈ surfTriHull (a, b, c) := subset_convexHull ℝ _ (by simp [surfTriVerts])
      have hb : b ∈ surfTriHull (a, b, c) := subset_convexHull ℝ _ (by simp [surfTriVerts])
      have hc : c ∈ surfTriHull (a, b, c) := subset_convexHull ℝ _ (by simp [surfTriVerts])
      have hConv := convex_convexHull ℝ (surfTriVerts (a, b, c))
      by_cases hs : b₁ + b₂ = 0
      · have hb1z : b₁ = 0 := by linarith
        have hb2z : b₂ = 0 := by linarith
        simpa [hb1z, hb2z] using ha
      · have hs_pos : 0 < b₁ + b₂ := lt_of_le_of_ne (add_nonneg hb₁ hb₂) (Ne.symm hs)
        let s := b₁ + b₂
        let q := (b₁ / s) • b + (b₂ / s) • c
        have hq : q ∈ surfTriHull (a, b, c) :=
          hConv hb hc (div_nonneg hb₁ (le_of_lt hs_pos)) (div_nonneg hb₂ (le_of_lt hs_pos))
            (by dsimp [s]; field_simp)
        have hp : (1 - s) • a + s • q ∈ surfTriHull (a, b, c) :=
          hConv ha hq (by dsimp [s]; linarith) (le_of_lt hs_pos) (by ring)
        have hEq : (1 - s) • a + s • q = a + b₁ • (b - a) + b₂ • (c - a) := by
          dsimp [q]
          rw [smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ (ne_of_gt hs_pos), mul_div_cancel₀ _ (ne_of_gt hs_pos)]
          dsimp [s]; module
        rwa [← hEq]
  have hCoordUniq : ∀ t : R3 × R3 × R3, ¬ Collinear ℝ (surfTriVerts t) →
      ∀ b₁ b₂ c₁ c₂ : ℝ,
        b₁ • (t.2.1 - t.1) + b₂ • (t.2.2 - t.1) = c₁ • (t.2.1 - t.1) + c₂ • (t.2.2 - t.1) →
        b₁ = c₁ ∧ b₂ = c₂ := by
    intro t hNC b₁ b₂ c₁ c₂ hEq
    let e₁ := t.2.1 - t.1
    let e₂ := t.2.2 - t.1
    let ν := crossR3 e₁ e₂
    have hν : ν ≠ 0 := fun h0 => hNC ((hColIffCross t).mpr h0)
    have hS : 0 < det3Vec e₁ e₂ ν := by rw [hDetCrossSelf]; exact hCrossNePos ν hν
    have h1 := congrArg (fun z => det3Vec z e₂ ν) hEq
    have h2 := congrArg (fun z => det3Vec e₁ z ν) hEq
    have h1L : det3Vec (b₁ • e₁ + b₂ • e₂) e₂ ν = b₁ * det3Vec e₁ e₂ ν := by
      simp [det3Vec]; ring
    have h1R : det3Vec (c₁ • e₁ + c₂ • e₂) e₂ ν = c₁ * det3Vec e₁ e₂ ν := by
      simp [det3Vec]; ring
    have h2L : det3Vec e₁ (b₁ • e₁ + b₂ • e₂) ν = b₂ * det3Vec e₁ e₂ ν := by
      simp [det3Vec]; ring
    have h2R : det3Vec e₁ (c₁ • e₁ + c₂ • e₂) ν = c₂ * det3Vec e₁ e₂ ν := by
      simp [det3Vec]; ring
    rw [h1L, h1R] at h1
    rw [h2L, h2R] at h2
    exact ⟨mul_right_cancel₀ (ne_of_gt hS) h1, mul_right_cancel₀ (ne_of_gt hS) h2⟩
  have hEdgesSubHull : ∀ t : R3 × R3 × R3, surfTriEdges t ⊆ surfTriHull t := by
    intro ⟨a, b, c⟩ x hx
    rcases hx with (hab | hbc) | hca
    · exact segment_subset_convexHull (by simp [surfTriVerts]) (by simp [surfTriVerts]) hab
    · exact segment_subset_convexHull (by simp [surfTriVerts]) (by simp [surfTriVerts]) hbc
    · exact segment_subset_convexHull (by simp [surfTriVerts]) (by simp [surfTriVerts]) hca
  have hTriOpenIff : ∀ t : R3 × R3 × R3, ¬ Collinear ℝ (surfTriVerts t) →
      ∀ b₁ b₂ : ℝ,
        t.1 + b₁ • (t.2.1 - t.1) + b₂ • (t.2.2 - t.1) ∈ surfTriOpen t ↔
          (0 < b₁ ∧ 0 < b₂ ∧ b₁ + b₂ < 1) := by
    intro ⟨a, b, c⟩ hNC b₁ b₂
    constructor
    · rintro ⟨hHull, hNotEdge⟩
      obtain ⟨c₁, c₂, hc₁, hc₂, hcs, hEq⟩ := (hTriHullIff (a, b, c) _).mp hHull
      have hEq_sub : b₁ • (b - a) + b₂ • (c - a) = c₁ • (b - a) + c₂ • (c - a) :=
        add_left_cancel (a := a) (by simpa only [add_assoc] using hEq)
      rcases hCoordUniq (a, b, c) hNC b₁ b₂ c₁ c₂ hEq_sub with ⟨rfl, rfl⟩
      have hb1_ne : b₁ ≠ 0 := by
        intro hb1z; apply hNotEdge; right; rw [segment_eq_image]
        exact ⟨1 - b₂, ⟨by linarith, by linarith⟩, by rw [hb1z]; module⟩
      have hb2_ne : b₂ ≠ 0 := by
        intro hb2z; apply hNotEdge; left; left; rw [segment_eq_image]
        exact ⟨b₁, ⟨hc₁, by linarith⟩, by rw [hb2z]; module⟩
      have hbs_ne : b₁ + b₂ ≠ 1 := by
        intro hbs1; apply hNotEdge; left; right; rw [segment_eq_image]
        exact ⟨b₂, ⟨hc₂, by linarith⟩, by rw [show b₁ = 1 - b₂ by linarith]; module⟩
      exact ⟨lt_of_le_of_ne hc₁ hb1_ne.symm, lt_of_le_of_ne hc₂ hb2_ne.symm,
        lt_of_le_of_ne hcs hbs_ne⟩
    · rintro ⟨hb₁, hb₂, hbs⟩
      refine ⟨(hTriHullIff (a, b, c) _).mpr ⟨b₁, b₂, le_of_lt hb₁, le_of_lt hb₂, le_of_lt hbs, rfl⟩, ?_⟩
      rintro ((hab | hbc) | hca)
      · rw [segment_eq_image] at hab; rcases hab with ⟨θ, _, hEq⟩
        have hEq' : θ • (b - a) + (0 : ℝ) • (c - a) = b₁ • (b - a) + b₂ • (c - a) := by
          apply add_left_cancel (a := a)
          calc a + (θ • (b - a) + (0 : ℝ) • (c - a)) = (1 - θ) • a + θ • b := by module
            _ = a + (b₁ • (b - a) + b₂ • (c - a)) := by simpa only [add_assoc] using hEq
        linarith [(hCoordUniq (a, b, c) hNC θ 0 b₁ b₂ hEq').2]
      · rw [segment_eq_image] at hbc; rcases hbc with ⟨θ, _, hEq⟩
        have hEq' : (1 - θ) • (b - a) + θ • (c - a) = b₁ • (b - a) + b₂ • (c - a) := by
          apply add_left_cancel (a := a)
          calc a + ((1 - θ) • (b - a) + θ • (c - a)) = (1 - θ) • b + θ • c := by module
            _ = a + (b₁ • (b - a) + b₂ • (c - a)) := by simpa only [add_assoc] using hEq
        have hpair := hCoordUniq (a, b, c) hNC (1 - θ) θ b₁ b₂ hEq'
        linarith
      · rw [segment_eq_image] at hca; rcases hca with ⟨θ, _, hEq⟩
        have hEq' : (0 : ℝ) • (b - a) + (1 - θ) • (c - a) = b₁ • (b - a) + b₂ • (c - a) := by
          apply add_left_cancel (a := a)
          calc a + ((0 : ℝ) • (b - a) + (1 - θ) • (c - a)) = (1 - θ) • c + θ • a := by module
            _ = a + (b₁ • (b - a) + b₂ • (c - a)) := by simpa only [add_assoc] using hEq
        linarith [(hCoordUniq (a, b, c) hNC 0 (1 - θ) b₁ b₂ hEq').1]
  have hRayHit1 : ∀ (t : R3 × R3 × R3) (p v : R3),
      senc_rayHitZ2 t p v = 1 ↔ (∃ lam : ℝ, 0 < lam ∧ p + lam • v ∈ surfTriHull t) := by
    intro t p v
    have hdec := @decide_eq_true_eq (∃ lam : ℝ, 0 < lam ∧ p + lam • v ∈ surfTriHull t)
      (Classical.propDecidable _)
    unfold senc_rayHitZ2; split_ifs with hd
    · exact ⟨fun _ => hdec.mp hd, fun _ => rfl⟩
    · exact ⟨fun h01 => absurd h01.symm one_ne_zero, fun hP => absurd (hdec.mpr hP) hd⟩
  have hRayHit0 : ∀ (t : R3 × R3 × R3) (p v : R3),
      senc_rayHitZ2 t p v = 0 ↔ ¬ (∃ lam : ℝ, 0 < lam ∧ p + lam • v ∈ surfTriHull t) := by
    intro t p v
    have hdec := @decide_eq_true_eq (∃ lam : ℝ, 0 < lam ∧ p + lam • v ∈ surfTriHull t)
      (Classical.propDecidable _)
    unfold senc_rayHitZ2; split_ifs with hd
    · exact ⟨fun h10 => absurd h10 one_ne_zero, fun hnP => absurd (hdec.mp hd) hnP⟩
    · exact ⟨fun _ hP => hd (hdec.mpr hP), fun _ => rfl⟩
  unfold senc_LocalRayParityToolkitProp
  refine ⟨?_, ?_, ?_, ?_⟩
  · 
    classical
    intro normals segs p₀ v₀ r hNorm hSeg hr
    let nSeg : R3 × R3 → R3 := fun s =>
      let u₁ := s.1 - p₀
      let u₂ := s.2 - p₀
      let w := crossR3 u₁ u₂
      if w ≠ 0 then w
      else if u₁ 0 ≠ 0 ∨ u₁ 1 ≠ 0 then BraidClosure.mkR3 (-u₁ 1) (u₁ 0) 0
      else BraidClosure.mkR3 1 0 0
    have hnSeg_props : ∀ s ∈ segs,
        nSeg s ≠ 0 ∧ inner ℝ (nSeg s) (s.1 - p₀) = 0 ∧ inner ℝ (nSeg s) (s.2 - p₀) = 0 := by
      intro s hs
      have hp_not : p₀ ∉ segment ℝ s.1 s.2 := hSeg s hs
      have hu1_ne : s.1 - p₀ ≠ 0 := by
        intro h0
        have heq : s.1 = p₀ := sub_eq_zero.mp h0
        exact hp_not (heq ▸ left_mem_segment ℝ s.1 s.2)
      let u₁ := s.1 - p₀
      let u₂ := s.2 - p₀
      let w := crossR3 u₁ u₂
      by_cases hw : w ≠ 0
      · have hDef : nSeg s = w := by
          dsimp only [nSeg]
          exact if_pos hw
        rw [hDef]
        refine ⟨hw, ?_, ?_⟩
        · change inner ℝ w u₁ = 0
          rw [hInnerR3]; dsimp only [w, crossR3]
          rw [(hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, (hMkR3 _ _ _).2.2]; ring
        · change inner ℝ w u₂ = 0
          rw [hInnerR3]; dsimp only [w, crossR3]
          rw [(hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, (hMkR3 _ _ _).2.2]; ring
      · have hw0 : w = 0 := not_ne_iff.mp hw
        by_cases h01 : u₁ 0 ≠ 0 ∨ u₁ 1 ≠ 0
        · have hDef : nSeg s = BraidClosure.mkR3 (-u₁ 1) (u₁ 0) 0 := by
            dsimp only [nSeg]; simp only [show ¬(crossR3 (s.1 - p₀) (s.2 - p₀) ≠ 0) from hw,
              show (s.1 - p₀) 0 ≠ 0 ∨ (s.1 - p₀) 1 ≠ 0 from h01, ↓reduceIte]
            rfl
          rw [hDef]
          refine ⟨?_, ?_, ?_⟩
          · intro h0
            have hc0 : -u₁ 1 = 0 := by
              have h := congrArg (fun z : R3 => z 0) h0
              simpa [(hMkR3 _ _ _).1] using h
            have hc1 : u₁ 0 = 0 := by
              have h := congrArg (fun z : R3 => z 1) h0
              simpa [(hMkR3 _ _ _).2.1] using h
            rcases h01 with hne0 | hne1
            · exact hne0 hc1
            · exact hne1 (by linarith)
          · change inner ℝ (BraidClosure.mkR3 (-u₁ 1) (u₁ 0) 0) u₁ = 0
            rw [hInnerR3, (hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, (hMkR3 _ _ _).2.2]; ring
          · change inner ℝ (BraidClosure.mkR3 (-u₁ 1) (u₁ 0) 0) u₂ = 0
            have hw2 : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0 := by
              have h := congrArg (fun z : R3 => z 2) hw0
              simpa [w, crossR3, (hMkR3 _ _ _).2.2] using h
            rw [hInnerR3, (hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, (hMkR3 _ _ _).2.2]; linarith
        · have hDef : nSeg s = BraidClosure.mkR3 1 0 0 := by
            dsimp only [nSeg]; simp only [show ¬(crossR3 (s.1 - p₀) (s.2 - p₀) ≠ 0) from hw,
              show ¬((s.1 - p₀) 0 ≠ 0 ∨ (s.1 - p₀) 1 ≠ 0) from h01, ↓reduceIte]
          have hu1_0 : u₁ 0 = 0 := not_ne_iff.mp fun h => h01 (Or.inl h)
          have hu1_1 : u₁ 1 = 0 := not_ne_iff.mp fun h => h01 (Or.inr h)
          rw [hDef]
          have hu1_2 : u₁ 2 ≠ 0 := by
            intro h2; exact hu1_ne (hR3Ext u₁ 0 hu1_0 hu1_1 h2)
          have hw1 : u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2 = 0 := by
            have h := congrArg (fun z : R3 => z 1) hw0
            simpa [w, crossR3, (hMkR3 _ _ _).2.1] using h
          rw [hu1_0, zero_mul, sub_zero] at hw1
          have hu2_0 : u₂ 0 = 0 := (mul_eq_zero.mp hw1).resolve_left hu1_2
          refine ⟨?_, ?_, ?_⟩
          · intro h0
            have h := congrArg (fun z : R3 => z 0) h0
            simp [(hMkR3 _ _ _).1] at h
          · change inner ℝ (BraidClosure.mkR3 1 0 0) u₁ = 0
            rw [hInnerR3, (hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, (hMkR3 _ _ _).2.2, hu1_0]; ring
          · change inner ℝ (BraidClosure.mkR3 1 0 0) u₂ = 0
            rw [hInnerR3, (hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, (hMkR3 _ _ _).2.2, hu2_0]; ring
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      have h := congrArg (fun z : R3 => z 0) h0
      simp [e₀, (hMkR3 _ _ _).1] at h
    let L : List R3 := e₀ :: (normals ++ segs.map nSeg)
    have hL_ne : ∀ n ∈ L, n ≠ 0 := by
      intro n hn
      simp only [L, List.mem_cons, List.mem_append, List.mem_map] at hn
      rcases hn with rfl | hn_norm | ⟨s, hs, rfl⟩
      · exact he₀_ne
      · exact hNorm n hn_norm
      · exact (hnSeg_props s hs).1
    let M : ℕ := L.length
    let K : ℝ := 1 + ((2 * M : ℕ) : ℝ) ^ 2
    have hK_pos : 0 < K := by dsimp [K]; positivity
    let r_base : ℝ := min 1 (r / (4 * K))
    have hr_base_pos : 0 < r_base := lt_min one_pos (div_pos hr (by positivity))
    let ε : ℝ := if v₀ 0 + r_base = 0 then r_base / 2 else r_base
    have hε_pos : 0 < ε := by dsimp [ε]; split_ifs <;> linarith
    have hε_le : ε ≤ r_base := by dsimp [ε]; split_ifs <;> linarith
    have hv0_eps_ne : v₀ 0 + ε ≠ 0 := by
      dsimp [ε]; split_ifs with hEq
      · linarith
      · exact hEq
    let γ : ℕ → R3 := fun k => v₀ + ε • BraidClosure.mkR3 1 (k : ℝ) ((k : ℝ) ^ 2)
    have hγ_ball : ∀ k ≤ 2 * M, γ k ∈ Metric.ball v₀ r := by
      intro k hk
      rw [Metric.mem_ball, dist_eq_norm]
      have hk_le : (k : ℝ) ≤ ((2 * M : ℕ) : ℝ) := Nat.cast_le.mpr hk
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk_sq_le : (k : ℝ) ^ 2 ≤ K := by dsimp [K]; nlinarith
      have hk_le_K : (k : ℝ) ≤ K := by dsimp [K]; nlinarith [sq_nonneg ((k : ℝ) - 1)]
      have h1_le_K : (1 : ℝ) ≤ K := by dsimp [K]; nlinarith [sq_nonneg ((2 * M : ℕ) : ℝ)]
      have hεK_le : ε * K ≤ r / 4 := by
        have hrb : r_base ≤ r / (4 * K) := min_le_right _ _
        have hprod : r_base * (4 * K) ≤ r := (le_div_iff₀ (by positivity)).mp hrb
        nlinarith
      have hDiff : γ k - v₀ = ε • BraidClosure.mkR3 1 (k : ℝ) ((k : ℝ) ^ 2) :=
        add_sub_cancel_left _ _
      have hc0 : |(γ k - v₀) 0| ≤ r / 4 := by
        rw [hDiff]; simp [BraidClosure.mkR3, abs_of_pos hε_pos]; nlinarith
      have hc1 : |(γ k - v₀) 1| ≤ r / 4 := by
        rw [hDiff]; simp [BraidClosure.mkR3, abs_mul, abs_of_pos hε_pos, abs_of_nonneg hk_nonneg]
        nlinarith
      have hc2 : |(γ k - v₀) 2| ≤ r / 4 := by
        rw [hDiff]; simp [BraidClosure.mkR3, abs_mul, abs_of_pos hε_pos]; nlinarith
      have hnsq := hNormSqR3 (γ k - v₀)
      have hsq0 : ((γ k - v₀) 0) ^ 2 ≤ (r / 4) ^ 2 := by
        rw [← sq_abs ((γ k - v₀) 0)]; nlinarith [abs_nonneg ((γ k - v₀) 0)]
      have hsq1 : ((γ k - v₀) 1) ^ 2 ≤ (r / 4) ^ 2 := by
        rw [← sq_abs ((γ k - v₀) 1)]; nlinarith [abs_nonneg ((γ k - v₀) 1)]
      have hsq2 : ((γ k - v₀) 2) ^ 2 ≤ (r / 4) ^ 2 := by
        rw [← sq_abs ((γ k - v₀) 2)]; nlinarith [abs_nonneg ((γ k - v₀) 2)]
      nlinarith [norm_nonneg (γ k - v₀)]
    let B : R3 → Finset ℕ := fun n =>
      (Finset.range (2 * M + 1)).filter (fun k => inner ℝ n (γ k) = 0)
    have hB_card : ∀ n : R3, n ≠ 0 → (B n).card ≤ 2 := by
      intro n hn
      by_contra hgt
      rw [not_le] at hgt
      obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp (by omega : 0 < (B n).card)
      have hCardErase : 1 < ((B n).erase k₁).card := by
        rw [Finset.card_erase_of_mem hk₁]; omega
      obtain ⟨k₂, hk₂_er, k₃, hk₃_er, hk23⟩ := Finset.one_lt_card.mp hCardErase
      have hk12 : k₁ ≠ k₂ := (Finset.mem_erase.mp hk₂_er).1.symm
      have hk13 : k₁ ≠ k₃ := (Finset.mem_erase.mp hk₃_er).1.symm
      have hk₂ : k₂ ∈ B n := Finset.mem_of_mem_erase hk₂_er
      have hk₃ : k₃ ∈ B n := Finset.mem_of_mem_erase hk₃_er
      have hP : ∀ k ∈ B n,
          (inner ℝ n v₀ + ε * n 0) + (ε * n 1) * (k : ℝ) + (ε * n 2) * (k : ℝ) ^ 2 = 0 := by
        intro k hk
        have hz : inner ℝ n (γ k) = 0 := (Finset.mem_filter.mp hk).2
        dsimp [γ] at hz
        rw [inner_add_right, inner_smul_right, hInnerR3 n (BraidClosure.mkR3 _ _ _),
          (hMkR3 _ _ _).1, (hMkR3 _ _ _).2.1, (hMkR3 _ _ _).2.2] at hz
        linarith
      have hp1 := hP k₁ hk₁
      have hp2 := hP k₂ hk₂
      have hp3 := hP k₃ hk₃
      let t₁ : ℝ := (k₁ : ℝ)
      let t₂ : ℝ := (k₂ : ℝ)
      let t₃ : ℝ := (k₃ : ℝ)
      have ht21 : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hk12.symm)
      have ht32 : t₃ - t₂ ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hk23.symm)
      have ht31 : t₃ - t₁ ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hk13.symm)
      let c₀ := inner ℝ n v₀ + ε * n 0
      let c₁ := ε * n 1
      let c₂ := ε * n 2
      have hVand : (t₂ - t₁) * (t₃ - t₂) * (t₃ - t₁) * c₂ = 0 := by
        calc (t₂ - t₁) * (t₃ - t₂) * (t₃ - t₁) * c₂
            = (t₃ - t₂) * (c₀ + c₁ * t₁ + c₂ * t₁ ^ 2) -
              (t₃ - t₁) * (c₀ + c₁ * t₂ + c₂ * t₂ ^ 2) +
              (t₂ - t₁) * (c₀ + c₁ * t₃ + c₂ * t₃ ^ 2) := by ring
          _ = (t₃ - t₂) * 0 - (t₃ - t₁) * 0 + (t₂ - t₁) * 0 := by rw [hp1, hp2, hp3]
          _ = 0 := by ring
      have hc₂ : c₂ = 0 := by
        have hprod : (t₂ - t₁) * (t₃ - t₂) * (t₃ - t₁) ≠ 0 :=
          mul_ne_zero (mul_ne_zero ht21 ht32) ht31
        exact (mul_eq_zero.mp hVand).resolve_left hprod
      have hLin : (t₂ - t₁) * c₁ = 0 := by
        have : (t₂ - t₁) * c₁ = (c₀ + c₁ * t₂ + c₂ * t₂ ^ 2) - (c₀ + c₁ * t₁ + c₂ * t₁ ^ 2) -
            c₂ * (t₂ ^ 2 - t₁ ^ 2) := by ring
        rw [this, hp2, hp1, hc₂]; ring
      have hc₁ : c₁ = 0 := (mul_eq_zero.mp hLin).resolve_left ht21
      have hc₀ : c₀ = 0 := by linarith [hp1, show c₁ * t₁ = 0 by rw [hc₁, zero_mul],
        show c₂ * t₁ ^ 2 = 0 by rw [hc₂, zero_mul]]
      have hn2 : n 2 = 0 := (mul_eq_zero.mp hc₂).resolve_left (ne_of_gt hε_pos)
      have hn1 : n 1 = 0 := (mul_eq_zero.mp hc₁).resolve_left (ne_of_gt hε_pos)
      have hc0_exp : n 0 * (v₀ 0 + ε) = 0 := by
        have : c₀ = n 0 * (v₀ 0 + ε) := by
          dsimp [c₀]; rw [hInnerR3, hn1, hn2]; ring
        linarith
      have hn0 : n 0 = 0 := (mul_eq_zero.mp hc0_exp).resolve_right hv0_eps_ne
      exact hn (hR3Ext n 0 hn0 hn1 hn2)
    let bad : Finset ℕ := L.foldr (fun n acc => B n ∪ acc) ∅
    have hBad_card : ∀ l : List R3, (∀ n ∈ l, n ≠ 0) →
        (l.foldr (fun n acc => B n ∪ acc) ∅).card ≤ 2 * l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.foldr_cons, List.length_cons]
        have ha : (B a).card ≤ 2 := hB_card a (hl a List.mem_cons_self)
        have htl : (tl.foldr (fun n acc => B n ∪ acc) ∅).card ≤ 2 * tl.length :=
          ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
        have hun := Finset.card_union_le (B a) (tl.foldr (fun n acc => B n ∪ acc) ∅)
        omega
    have hBad_mem_gen : ∀ (l : List R3), ∀ n ∈ l,
        B n ⊆ l.foldr (fun m acc => B m ∪ acc) ∅ := by
      intro l
      induction l with
      | nil => intro n hn; cases hn
      | cons a tl ih =>
        intro n hn
        simp only [List.mem_cons] at hn
        simp only [List.foldr_cons]
        rcases hn with rfl | htl
        · exact Finset.subset_union_left
        · exact (ih n htl).trans Finset.subset_union_right
    have hBad_lt : bad.card < (Finset.range (2 * M + 1)).card := by
      rw [Finset.card_range]
      have hbc : bad.card ≤ 2 * M := hBad_card L hL_ne
      omega
    have hDiff_ne : (Finset.range (2 * M + 1) \ bad).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact absurd (Finset.card_le_card hempty) (not_le_of_gt hBad_lt)
    obtain ⟨k, hk_diff⟩ := hDiff_ne
    have hk_range : k ∈ Finset.range (2 * M + 1) := (Finset.mem_sdiff.mp hk_diff).1
    have hk_not_bad : k ∉ bad := (Finset.mem_sdiff.mp hk_diff).2
    have hk_le : k ≤ 2 * M := by have := Finset.mem_range.mp hk_range; omega
    have hGood : ∀ n ∈ L, inner ℝ n (γ k) ≠ 0 := by
      intro n hn hz
      exact hk_not_bad (hBad_mem_gen L n hn (Finset.mem_filter.mpr ⟨hk_range, hz⟩))
    refine ⟨γ k, hγ_ball k hk_le, ?_, ?_, ?_⟩
    · intro hv0
      have := hGood e₀ (by simp [L])
      rw [hv0, inner_zero_right] at this
      exact this rfl
    · intro n hn
      exact hGood n (by simp [L, hn])
    · intro s hs μ hmem
      have hns_in : nSeg s ∈ L := by
        simp only [L, List.mem_cons, List.mem_append, List.mem_map]
        exact Or.inr (Or.inr ⟨s, hs, rfl⟩)
      have hinner_v : inner ℝ (nSeg s) (γ k) ≠ 0 := hGood (nSeg s) hns_in
      have ⟨_, horth1, horth2⟩ := hnSeg_props s hs
      rw [segment_eq_image] at hmem
      rcases hmem with ⟨θ, hθ, hEq⟩
      have hVec : μ • γ k = (1 - θ) • (s.1 - p₀) + θ • (s.2 - p₀) := by
        apply add_left_cancel (a := p₀)
        calc p₀ + μ • γ k = (1 - θ) • s.1 + θ • s.2 := hEq.symm
          _ = p₀ + ((1 - θ) • (s.1 - p₀) + θ • (s.2 - p₀)) := by module
      have hInL : inner ℝ (nSeg s) (μ • γ k) = μ * inner ℝ (nSeg s) (γ k) :=
        inner_smul_right _ _ _
      have hInR : inner ℝ (nSeg s) ((1 - θ) • (s.1 - p₀) + θ • (s.2 - p₀)) = 0 := by
        rw [inner_add_right, inner_smul_right, inner_smul_right, horth1, horth2]; ring
      have hInEq : μ * inner ℝ (nSeg s) (γ k) = 0 := by
        rw [← hInL, hVec, hInR]
      have hμ0 : μ = 0 := (mul_eq_zero.mp hInEq).resolve_right hinner_v
      rw [hμ0, zero_smul, add_zero] at hEq
      exact hSeg s hs (by rw [segment_eq_image]; exact ⟨θ, hθ, hEq⟩)
  · 
    intro t hNonCol
    let a := t.1
    let b := t.2.1
    let c := t.2.2
    let e₁ := b - a
    let e₂ := c - a
    have hRayPlaneIff : ∀ (p v : R3) (hDv : det3Vec e₁ e₂ v ≠ 0) (lam b₁ b₂ : ℝ),
        p + lam • v = a + b₁ • e₁ + b₂ • e₂ ↔
          (lam = det3Vec e₁ e₂ (a - p) / det3Vec e₁ e₂ v ∧
           b₁ = det3Vec (p - a) e₂ v / det3Vec e₁ e₂ v ∧
           b₂ = det3Vec e₁ (p - a) v / det3Vec e₁ e₂ v) := by
      intro p v hDv lam b₁ b₂
      constructor
      · intro hEq
        have hSub : p - a = b₁ • e₁ + b₂ • e₂ - lam • v := by
          calc p - a = (p + lam • v) - a - lam • v := by abel
            _ = (a + b₁ • e₁ + b₂ • e₂) - a - lam • v := by rw [hEq]
            _ = b₁ • e₁ + b₂ • e₂ - lam • v := by abel
        have hb1 : det3Vec (p - a) e₂ v = b₁ * det3Vec e₁ e₂ v := by
          rw [hSub]; simp [det3Vec]; ring
        have hb2 : det3Vec e₁ (p - a) v = b₂ * det3Vec e₁ e₂ v := by
          rw [hSub]; simp [det3Vec]; ring
        have hlam : det3Vec e₁ e₂ (a - p) = lam * det3Vec e₁ e₂ v := by
          have hneg : a - p = -(p - a) := by abel
          rw [hneg, hSub]; simp [det3Vec]; ring
        exact ⟨by rw [hlam, mul_div_cancel_right₀ _ hDv],
               by rw [hb1, mul_div_cancel_right₀ _ hDv],
               by rw [hb2, mul_div_cancel_right₀ _ hDv]⟩
      · rintro ⟨rfl, rfl, rfl⟩
        have hCr := congrArg ((det3Vec e₁ e₂ v)⁻¹ • ·) (hCramerVec e₁ e₂ v (p - a))
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hDv, one_smul] at hCr
        have hNeg : det3Vec e₁ e₂ (p - a) = - det3Vec e₁ e₂ (a - p) := by
          have : p - a = -(a - p) := by abel
          rw [this]; simp [det3Vec]; ring
        rw [hNeg] at hCr
        have hDiv1 : (det3Vec e₁ e₂ v)⁻¹ * det3Vec (p - a) e₂ v =
            det3Vec (p - a) e₂ v / det3Vec e₁ e₂ v := inv_mul_eq_div _ _
        have hDiv2 : (det3Vec e₁ e₂ v)⁻¹ * det3Vec e₁ (p - a) v =
            det3Vec e₁ (p - a) v / det3Vec e₁ e₂ v := inv_mul_eq_div _ _
        have hDiv3 : (det3Vec e₁ e₂ v)⁻¹ * (-det3Vec e₁ e₂ (a - p)) =
            -(det3Vec e₁ e₂ (a - p) / det3Vec e₁ e₂ v) := by ring
        rw [hDiv1, hDiv2, hDiv3, neg_smul] at hCr
        have hStep : a + (p - a) + (det3Vec e₁ e₂ (a - p) / det3Vec e₁ e₂ v) • v =
            a + ((det3Vec (p - a) e₂ v / det3Vec e₁ e₂ v) • e₁ +
                 (det3Vec e₁ (p - a) v / det3Vec e₁ e₂ v) • e₂ +
                 -((det3Vec e₁ e₂ (a - p) / det3Vec e₁ e₂ v) • v)) +
            (det3Vec e₁ e₂ (a - p) / det3Vec e₁ e₂ v) • v := by
          congr 1; congr 1; exact hCr.symm
        calc p + (det3Vec e₁ e₂ (a - p) / det3Vec e₁ e₂ v) • v
            = a + (p - a) + (det3Vec e₁ e₂ (a - p) / det3Vec e₁ e₂ v) • v := by abel
          _ = a + ((det3Vec (p - a) e₂ v / det3Vec e₁ e₂ v) • e₁ +
                   (det3Vec e₁ (p - a) v / det3Vec e₁ e₂ v) • e₂ +
                   -((det3Vec e₁ e₂ (a - p) / det3Vec e₁ e₂ v) • v)) +
              (det3Vec e₁ e₂ (a - p) / det3Vec e₁ e₂ v) • v := hStep
          _ = a + (det3Vec (p - a) e₂ v / det3Vec e₁ e₂ v) • e₁ +
                (det3Vec e₁ (p - a) v / det3Vec e₁ e₂ v) • e₂ := by abel
    constructor
    · intro p₀ v₀ hp₀ hDv₀ hNoEdge₀
      have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
        fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
      have hDetCont : ∀ {X : Type} [TopologicalSpace X] (f g h : X → R3),
          Continuous f → Continuous g → Continuous h →
          Continuous (fun x => det3Vec (f x) (g x) (h x)) := by
        intro X _ f g h hf hg hh
        dsimp only [det3Vec]
        exact (((hContCoord 0).comp hf).mul
            (((hContCoord 1).comp hg).mul ((hContCoord 2).comp hh) |>.sub
             (((hContCoord 2).comp hg).mul ((hContCoord 1).comp hh)))).sub
          (((hContCoord 1).comp hf).mul
            (((hContCoord 0).comp hg).mul ((hContCoord 2).comp hh) |>.sub
             (((hContCoord 2).comp hg).mul ((hContCoord 0).comp hh)))) |>.add
          (((hContCoord 2).comp hf).mul
            (((hContCoord 0).comp hg).mul ((hContCoord 1).comp hh) |>.sub
             (((hContCoord 1).comp hg).mul ((hContCoord 0).comp hh))))
      have hExistsδ₁ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ Metric.ball p₀ δ₁ ⊆ (surfTriHull t)ᶜ := by
        by_cases hPlane₀ : det3Vec e₁ e₂ (a - p₀) ≠ 0
        · have hContP : Continuous (fun p' : R3 => det3Vec e₁ e₂ (a - p')) :=
            hDetCont _ _ _ continuous_const continuous_const (continuous_const.sub continuous_id)
          obtain ⟨δ₁, hδ₁, hB₁⟩ :=
            Metric.isOpen_iff.mp (isOpen_ne.preimage hContP) p₀ hPlane₀
          refine ⟨δ₁, hδ₁, fun p' hp' hIn => hB₁ hp' ?_⟩
          obtain ⟨c₁, c₂, _, _, _, hEq⟩ := (hTriHullIff t p').mp hIn
          have h0 : (0 : ℝ) = det3Vec e₁ e₂ (a - p') / det3Vec e₁ e₂ v₀ :=
            ((hRayPlaneIff p' v₀ hDv₀ 0 c₁ c₂).mp (by simpa using hEq)).1
          exact (div_eq_zero_iff.mp h0.symm).resolve_right hDv₀
        · have hZ : det3Vec e₁ e₂ (a - p₀) = 0 := not_ne_iff.mp hPlane₀
          let g₁ : R3 → ℝ := fun p' => det3Vec (p' - a) e₂ v₀ / det3Vec e₁ e₂ v₀
          let g₂ : R3 → ℝ := fun p' => det3Vec e₁ (p' - a) v₀ / det3Vec e₁ e₂ v₀
          have hg₁ : Continuous g₁ :=
            (hDetCont _ _ _ (continuous_id.sub continuous_const) continuous_const continuous_const).div_const _
          have hg₂ : Continuous g₂ :=
            (hDetCont _ _ _ continuous_const (continuous_id.sub continuous_const) continuous_const).div_const _
          have hEq₀ : p₀ = a + g₁ p₀ • e₁ + g₂ p₀ • e₂ := by
            have h := (hRayPlaneIff p₀ v₀ hDv₀ 0 (g₁ p₀) (g₂ p₀)).mpr
              ⟨by rw [hZ, zero_div], rfl, rfl⟩
            simpa using h
          have hNotB : ¬ (0 ≤ g₁ p₀ ∧ 0 ≤ g₂ p₀ ∧ g₁ p₀ + g₂ p₀ ≤ 1) := by
            rintro ⟨h1, h2, h3⟩
            exact hp₀ ((hTriHullIff t p₀).mpr ⟨g₁ p₀, g₂ p₀, h1, h2, h3, hEq₀⟩)
          have hOpenOut : IsOpen {p' : R3 | ¬ (0 ≤ g₁ p' ∧ 0 ≤ g₂ p' ∧ g₁ p' + g₂ p' ≤ 1)} := by
            have hCl : IsClosed {p' : R3 | 0 ≤ g₁ p' ∧ 0 ≤ g₂ p' ∧ g₁ p' + g₂ p' ≤ 1} :=
              (isClosed_le continuous_const hg₁).inter
                ((isClosed_le continuous_const hg₂).inter
                  (isClosed_le (hg₁.add hg₂) continuous_const))
            exact hCl.isOpen_compl
          obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp hOpenOut p₀ hNotB
          refine ⟨δ₁, hδ₁, fun p' hp' hIn => ?_⟩
          obtain ⟨c₁, c₂, hc₁, hc₂, hcs, hEq⟩ := (hTriHullIff t p').mp hIn
          have hCr := (hRayPlaneIff p' v₀ hDv₀ 0 c₁ c₂).mp (by simpa using hEq)
          have hc1_eq : g₁ p' = c₁ := hCr.2.1.symm
          have hc2_eq : g₂ p' = c₂ := hCr.2.2.symm
          exact hB₁ hp' ⟨hc1_eq ▸ hc₁, hc2_eq ▸ hc₂, by linarith⟩
      obtain ⟨δ₁, hδ₁, hBall₁⟩ := hExistsδ₁
      let D_fn : R3 → ℝ := fun v => det3Vec e₁ e₂ v
      have hContD : Continuous D_fn :=
        hDetCont _ _ _ continuous_const continuous_const continuous_id
      have hOpenD : IsOpen {v : R3 | D_fn v ≠ 0} :=
        isOpen_ne.preimage hContD
      obtain ⟨δ₂, hδ₂, hBall₂⟩ := Metric.isOpen_iff.mp hOpenD v₀ hDv₀
      let N_lam : R3 × R3 → ℝ := fun q => det3Vec e₁ e₂ (a - q.1)
      let N_b1 : R3 × R3 → ℝ := fun q => det3Vec (q.1 - a) e₂ q.2
      let N_b2 : R3 × R3 → ℝ := fun q => det3Vec e₁ (q.1 - a) q.2
      let D_pr : R3 × R3 → ℝ := fun q => D_fn q.2
      have hContNlam : Continuous N_lam :=
        hDetCont _ _ _ continuous_const continuous_const (continuous_const.sub continuous_fst)
      have hContNb1 : Continuous N_b1 :=
        hDetCont _ _ _ (continuous_fst.sub continuous_const) continuous_const continuous_snd
      have hContNb2 : Continuous N_b2 :=
        hDetCont _ _ _ continuous_const (continuous_fst.sub continuous_const) continuous_snd
      have hContDpr : Continuous D_pr := hContD.comp continuous_snd
      let lamHit : R3 × R3 → ℝ := fun q => N_lam q / D_pr q
      let b1Hit : R3 × R3 → ℝ := fun q => N_b1 q / D_pr q
      let b2Hit : R3 × R3 → ℝ := fun q => N_b2 q / D_pr q
      have hCA_lam : ContinuousAt lamHit (p₀, v₀) :=
        hContNlam.continuousAt.div hContDpr.continuousAt hDv₀
      have hCA_b1 : ContinuousAt b1Hit (p₀, v₀) :=
        hContNb1.continuousAt.div hContDpr.continuousAt hDv₀
      have hCA_b2 : ContinuousAt b2Hit (p₀, v₀) :=
        hContNb2.continuousAt.div hContDpr.continuousAt hDv₀
      have hCA_sum : ContinuousAt (fun q => b1Hit q + b2Hit q) (p₀, v₀) :=
        hCA_b1.add hCA_b2
      by_cases hHit₀ : ∃ lam : ℝ, 0 < lam ∧ p₀ + lam • v₀ ∈ surfTriHull t
      · have hZ2_0 : senc_rayHitZ2 t p₀ v₀ = 1 := (hRayHit1 t p₀ v₀).mpr hHit₀
        rcases hHit₀ with ⟨lam₀, hlam₀_pos, hHull₀⟩
        obtain ⟨β₁, β₂, _, _, _, hEq₀⟩ := (hTriHullIff t _).mp hHull₀
        have hCr₀ := (hRayPlaneIff p₀ v₀ hDv₀ lam₀ β₁ β₂).mp hEq₀
        have hlam_eq : lamHit (p₀, v₀) = lam₀ := hCr₀.1.symm
        have hb1_eq : b1Hit (p₀, v₀) = β₁ := hCr₀.2.1.symm
        have hb2_eq : b2Hit (p₀, v₀) = β₂ := hCr₀.2.2.symm
        have hOpen₀ : a + β₁ • e₁ + β₂ • e₂ ∈ surfTriOpen t :=
          ⟨hEq₀ ▸ hHull₀, hEq₀ ▸ hNoEdge₀ lam₀ hlam₀_pos⟩
        have hStrict₀ := (hTriOpenIff t hNonCol β₁ β₂).mp hOpen₀
        have hEv1 : ∀ᶠ q in nhds (p₀, v₀), 0 < lamHit q :=
          continuousAt_const.eventually_lt hCA_lam (by rw [hlam_eq]; exact hlam₀_pos)
        have hEv2 : ∀ᶠ q in nhds (p₀, v₀), 0 < b1Hit q :=
          continuousAt_const.eventually_lt hCA_b1 (by rw [hb1_eq]; exact hStrict₀.1)
        have hEv3 : ∀ᶠ q in nhds (p₀, v₀), 0 < b2Hit q :=
          continuousAt_const.eventually_lt hCA_b2 (by rw [hb2_eq]; exact hStrict₀.2.1)
        have hEv4 : ∀ᶠ q in nhds (p₀, v₀), b1Hit q + b2Hit q < 1 :=
          hCA_sum.eventually_lt continuousAt_const (by rw [hb1_eq, hb2_eq]; exact hStrict₀.2.2)
        obtain ⟨δ₃, hδ₃, hBall₃⟩ :=
          Metric.eventually_nhds_iff_ball.mp (hEv1.and (hEv2.and (hEv3.and hEv4)))
        let δ := min δ₁ (min δ₂ δ₃)
        refine ⟨δ, lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
        intro p' hp' v' hv'
        have hp'1 : p' ∈ Metric.ball p₀ δ₁ :=
          Metric.ball_subset_ball (min_le_left _ _) hp'
        have hv'2 : v' ∈ Metric.ball v₀ δ₂ :=
          Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hv'
        have hqv3 : (p', v') ∈ Metric.ball (p₀, v₀) δ₃ := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨Metric.mem_ball.mp (Metric.ball_subset_ball
                  (le_trans (min_le_right _ _) (min_le_right _ _)) hp'),
                 Metric.mem_ball.mp (Metric.ball_subset_ball
                  (le_trans (min_le_right _ _) (min_le_right _ _)) hv')⟩
        have hDv' : det3Vec e₁ e₂ v' ≠ 0 := hBall₂ hv'2
        rcases hBall₃ (p', v') hqv3 with ⟨hL_pos, hB1_pos, hB2_pos, hBS_lt⟩
        have hPlane' : p' + lamHit (p', v') • v' =
            a + b1Hit (p', v') • e₁ + b2Hit (p', v') • e₂ :=
          (hRayPlaneIff p' v' hDv' _ _ _).mpr ⟨rfl, rfl, rfl⟩
        have hInOpen' : p' + lamHit (p', v') • v' ∈ surfTriOpen t := by
          rw [hPlane']
          exact (hTriOpenIff t hNonCol _ _).mpr ⟨hB1_pos, hB2_pos, hBS_lt⟩
        refine ⟨hBall₁ hp'1, hDv', ?_, ?_⟩
        · intro lam hlam_pos hEdge
          have hHull : p' + lam • v' ∈ surfTriHull t := hEdgesSubHull t hEdge
          obtain ⟨c₁, c₂, _, _, _, hEq'⟩ := (hTriHullIff t _).mp hHull
          have hLamEq : lam = lamHit (p', v') :=
            ((hRayPlaneIff p' v' hDv' lam c₁ c₂).mp hEq').1
          rw [hLamEq] at hEdge
          exact hInOpen'.2 hEdge
        · rw [hZ2_0, (hRayHit1 t p' v').mpr ⟨lamHit (p', v'), hL_pos, hInOpen'.1⟩]
      · have hZ2_0 : senc_rayHitZ2 t p₀ v₀ = 0 := (hRayHit0 t p₀ v₀).mpr hHit₀
        by_cases hLamNeg : lamHit (p₀, v₀) < 0
        · have hEv : ∀ᶠ q in nhds (p₀, v₀), lamHit q < 0 :=
            hCA_lam.eventually_lt continuousAt_const hLamNeg
          obtain ⟨δ₃, hδ₃, hBall₃⟩ := Metric.eventually_nhds_iff_ball.mp hEv
          let δ := min δ₁ (min δ₂ δ₃)
          refine ⟨δ, lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
          intro p' hp' v' hv'
          have hp'1 : p' ∈ Metric.ball p₀ δ₁ := Metric.ball_subset_ball (min_le_left _ _) hp'
          have hv'2 : v' ∈ Metric.ball v₀ δ₂ :=
            Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hv'
          have hqv3 : (p', v') ∈ Metric.ball (p₀, v₀) δ₃ := by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            exact ⟨Metric.mem_ball.mp (Metric.ball_subset_ball
                    (le_trans (min_le_right _ _) (min_le_right _ _)) hp'),
                   Metric.mem_ball.mp (Metric.ball_subset_ball
                    (le_trans (min_le_right _ _) (min_le_right _ _)) hv')⟩
          have hDv' : det3Vec e₁ e₂ v' ≠ 0 := hBall₂ hv'2
          have hL_neg : lamHit (p', v') < 0 := hBall₃ (p', v') hqv3
          have hNoHull' : ¬ ∃ lam : ℝ, 0 < lam ∧ p' + lam • v' ∈ surfTriHull t := by
            rintro ⟨lam, hlam_pos, hHull⟩
            obtain ⟨c₁, c₂, _, _, _, hEq'⟩ := (hTriHullIff t _).mp hHull
            have hLamEq := ((hRayPlaneIff p' v' hDv' lam c₁ c₂).mp hEq').1
            linarith
          refine ⟨hBall₁ hp'1, hDv', ?_, ?_⟩
          · intro lam hlam_pos hEdge
            exact hNoHull' ⟨lam, hlam_pos, hEdgesSubHull t hEdge⟩
          · rw [hZ2_0, (hRayHit0 t p' v').mpr hNoHull']
        · have hLamNonneg : 0 ≤ lamHit (p₀, v₀) := not_lt.mp hLamNeg
          have hPlane₀ : p₀ + lamHit (p₀, v₀) • v₀ =
              a + b1Hit (p₀, v₀) • e₁ + b2Hit (p₀, v₀) • e₂ :=
            (hRayPlaneIff p₀ v₀ hDv₀ _ _ _).mpr ⟨rfl, rfl, rfl⟩
          have hNotInHull₀ : p₀ + lamHit (p₀, v₀) • v₀ ∉ surfTriHull t := by
            rcases eq_or_lt_of_le hLamNonneg with hZero | hPos
            · rw [← hZero, zero_smul, add_zero]; exact hp₀
            · intro hIn; exact hHit₀ ⟨lamHit (p₀, v₀), hPos, hIn⟩
          have hBadBary₀ : ¬ (0 ≤ b1Hit (p₀, v₀) ∧ 0 ≤ b2Hit (p₀, v₀) ∧
              b1Hit (p₀, v₀) + b2Hit (p₀, v₀) ≤ 1) := by
            rintro ⟨hb1, hb2, hbs⟩
            exact hNotInHull₀ ((hTriHullIff t _).mpr ⟨_, _, hb1, hb2, hbs, hPlane₀⟩)
          have hEvOut : ∀ᶠ q in nhds (p₀, v₀),
              ¬ (0 ≤ b1Hit q ∧ 0 ≤ b2Hit q ∧ b1Hit q + b2Hit q ≤ 1) := by
            by_cases hb1 : 0 ≤ b1Hit (p₀, v₀)
            · by_cases hb2 : 0 ≤ b2Hit (p₀, v₀)
              · have hbs : 1 < b1Hit (p₀, v₀) + b2Hit (p₀, v₀) := by
                  by_contra hle; exact hBadBary₀ ⟨hb1, hb2, not_lt.mp hle⟩
                exact (continuousAt_const.eventually_lt hCA_sum hbs).mono
                  (fun _ h hconj => by linarith [hconj.2.2])
              · exact (hCA_b2.eventually_lt continuousAt_const (not_le.mp hb2)).mono
                  (fun _ h hconj => by linarith [hconj.2.1])
            · exact (hCA_b1.eventually_lt continuousAt_const (not_le.mp hb1)).mono
                (fun _ h hconj => by linarith [hconj.1])
          obtain ⟨δ₃, hδ₃, hBall₃⟩ := Metric.eventually_nhds_iff_ball.mp hEvOut
          let δ := min δ₁ (min δ₂ δ₃)
          refine ⟨δ, lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
          intro p' hp' v' hv'
          have hp'1 : p' ∈ Metric.ball p₀ δ₁ := Metric.ball_subset_ball (min_le_left _ _) hp'
          have hv'2 : v' ∈ Metric.ball v₀ δ₂ :=
            Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hv'
          have hqv3 : (p', v') ∈ Metric.ball (p₀, v₀) δ₃ := by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            exact ⟨Metric.mem_ball.mp (Metric.ball_subset_ball
                    (le_trans (min_le_right _ _) (min_le_right _ _)) hp'),
                   Metric.mem_ball.mp (Metric.ball_subset_ball
                    (le_trans (min_le_right _ _) (min_le_right _ _)) hv')⟩
          have hDv' : det3Vec e₁ e₂ v' ≠ 0 := hBall₂ hv'2
          have hOut' := hBall₃ (p', v') hqv3
          have hNoLineHull : ∀ lam : ℝ, p' + lam • v' ∉ surfTriHull t := by
            intro lam hHull
            obtain ⟨c₁, c₂, hc₁, hc₂, hcs, hEq'⟩ := (hTriHullIff t _).mp hHull
            have hCr' := (hRayPlaneIff p' v' hDv' lam c₁ c₂).mp hEq'
            have hc1_eq : b1Hit (p', v') = c₁ := hCr'.2.1.symm
            have hc2_eq : b2Hit (p', v') = c₂ := hCr'.2.2.symm
            exact hOut' ⟨hc1_eq ▸ hc₁, hc2_eq ▸ hc₂, by linarith⟩
          have hNoHull' : ¬ ∃ lam : ℝ, 0 < lam ∧ p' + lam • v' ∈ surfTriHull t := by
            rintro ⟨lam, _, hHull⟩; exact hNoLineHull lam hHull
          refine ⟨hBall₁ hp'1, hDv', ?_, ?_⟩
          · intro lam _ hEdge
            exact hNoLineHull lam (hEdgesSubHull t hEdge)
          · rw [hZ2_0, (hRayHit0 t p' v').mpr hNoHull']
    · intro v s₀ hDv hs₀
      let z_star : R3 := (1 / 3 : ℝ) • (a + b + c)
      have hz_eq : z_star = a + (1 / 3 : ℝ) • e₁ + (1 / 3 : ℝ) • e₂ := by
        dsimp [z_star, e₁, e₂]; module
      have hz_open : z_star ∈ surfTriOpen t := by
        rw [hz_eq]
        exact (hTriOpenIff t hNonCol (1 / 3) (1 / 3)).mpr ⟨by norm_num, by norm_num, by norm_num⟩
      have hz_line : ∀ μ : ℝ, z_star + μ • v ∈ surfTriHull t → μ = 0 := by
        intro μ hHull
        obtain ⟨b₁, b₂, _, _, _, hEq⟩ := (hTriHullIff t _).mp hHull
        have hCr := (hRayPlaneIff z_star v hDv μ b₁ b₂).mp hEq
        have hNum : det3Vec e₁ e₂ (a - z_star) = 0 := by
          have hdiff : a - z_star = -(1 / 3 : ℝ) • e₁ - (1 / 3 : ℝ) • e₂ := by
            rw [hz_eq]; module
          rw [hdiff]; simp [det3Vec]; ring
        rw [hCr.1, hNum, zero_div]
      let q_minus : R3 := z_star - s₀ • v
      let q_plus : R3 := z_star + s₀ • v
      refine ⟨hz_open, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hIn
        have hEq : q_minus = z_star + (-s₀) • v := by dsimp [q_minus]; module
        have := hz_line (-s₀) (hEq ▸ hIn)
        linarith
      · intro hIn
        have := hz_line s₀ hIn
        linarith
      · intro lam _ hEdge
        have hEq : q_minus + lam • v = z_star + (lam - s₀) • v := by dsimp [q_minus]; module
        have hμ0 : lam - s₀ = 0 := hz_line (lam - s₀) (hEq ▸ hEdgesSubHull t hEdge)
        have hPt : q_minus + lam • v = z_star := by rw [hEq, hμ0, zero_smul, add_zero]
        exact hz_open.2 (hPt ▸ hEdge)
      · intro lam hlam_pos hEdge
        have hEq : q_plus + lam • v = z_star + (lam + s₀) • v := by dsimp [q_plus]; module
        have hμ0 : lam + s₀ = 0 := hz_line (lam + s₀) (hEq ▸ hEdgesSubHull t hEdge)
        linarith
      · rw [hRayHit1]
        refine ⟨s₀, hs₀, ?_⟩
        have hEq : q_minus + s₀ • v = z_star := by dsimp [q_minus]; abel
        rw [hEq]; exact hz_open.1
      · rw [hRayHit0]
        rintro ⟨lam, hlam_pos, hHull⟩
        have hEq : q_plus + lam • v = z_star + (lam + s₀) • v := by dsimp [q_plus]; module
        have hμ0 : lam + s₀ = 0 := hz_line (lam + s₀) (hEq ▸ hHull)
        linarith
  · 
    have hMidInSeg : ∀ (x y z u q : R3) (rx ry rz : ℝ),
        rx ≤ ry → ry ≤ rz →
        x = rx • u + q → y = ry • u + q → z = rz • u + q →
        convexHull ℝ ({x, y, z} : Set R3) ⊆ segment ℝ x z := by
      intro x y z u q rx ry rz hxy hyz hx hy hz
      refine convexHull_min ?_ (convex_segment x z)
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hpx | hpy | hpz
      · rw [hpx]; exact left_mem_segment ℝ x z
      · rw [hpy]
        by_cases hEq : rx = rz
        · have hry : ry = rx := by linarith
          have hyx : y = x := by rw [hy, hx, hry]
          rw [hyx]; exact left_mem_segment ℝ x z
        · have hlt : rx < rz := lt_of_le_of_ne (le_trans hxy hyz) hEq
          let θ : ℝ := (ry - rx) / (rz - rx)
          rw [segment_eq_image]
          refine ⟨θ, ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
          rw [hx, hz]
          have hcoef : (1 - θ) * rx + θ * rz = ry := by
            dsimp [θ]; field_simp [ne_of_gt hlt]; ring
          calc (1 - θ) • (rx • u + q) + θ • (rz • u + q)
              = ((1 - θ) * rx + θ * rz) • u + ((1 - θ) + θ) • q := by module
            _ = ry • u + q := by rw [hcoef, sub_add_cancel, one_smul]
            _ = y := hy.symm
      · rw [hpz]; exact right_mem_segment ℝ x z
    have hColHullSubEdges : ∀ F : R3 × R3 × R3,
        Collinear ℝ (surfTriVerts F) → surfTriHull F ⊆ surfTriEdges F := by
      intro ⟨a, b, c⟩ hCol
      have ha_mem : a ∈ surfTriVerts (a, b, c) := by simp [surfTriVerts]
      obtain ⟨u, hu⟩ := (collinear_iff_of_mem ha_mem).mp hCol
      obtain ⟨rb, hrb⟩ := hu b (by simp [surfTriVerts])
      obtain ⟨rc, hrc⟩ := hu c (by simp [surfTriVerts])
      have ha : a = (0 : ℝ) • u + a := by simp
      have hb : b = rb • u + a := by simpa [vadd_eq_add] using hrb
      have hc : c = rc • u + a := by simpa [vadd_eq_add] using hrc
      rcases le_total 0 rb with h0b | hb0
      · rcases le_total rb rc with hbc | hcb
        · exact (hMidInSeg a b c u a 0 rb rc h0b hbc ha hb hc).trans
            (fun x hx => Or.inr (by rwa [segment_symm]))
        · rcases le_total 0 rc with h0c | hc0
          · have hSet : surfTriVerts (a, b, c) = ({a, c, b} : Set R3) := by
              ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            unfold surfTriHull; rw [hSet]
            exact (hMidInSeg a c b u a 0 rc rb h0c hcb ha hc hb).trans
              (fun x hx => Or.inl (Or.inl hx))
          · have hSet : surfTriVerts (a, b, c) = ({c, a, b} : Set R3) := by
              ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            unfold surfTriHull; rw [hSet]
            exact (hMidInSeg c a b u a rc 0 rb hc0 h0b hc ha hb).trans
              (fun x hx => Or.inl (Or.inr (by rwa [segment_symm])))
      · rcases le_total rb rc with hbc | hcb
        · rcases le_total 0 rc with h0c | hc0
          · have hSet : surfTriVerts (a, b, c) = ({b, a, c} : Set R3) := by
              ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            unfold surfTriHull; rw [hSet]
            exact (hMidInSeg b a c u a rb 0 rc hb0 h0c hb ha hc).trans
              (fun x hx => Or.inl (Or.inr hx))
          · have hSet : surfTriVerts (a, b, c) = ({b, c, a} : Set R3) := by
              ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            unfold surfTriHull; rw [hSet]
            exact (hMidInSeg b c a u a rb rc 0 hbc hc0 hb hc ha).trans
              (fun x hx => Or.inl (Or.inl (by rwa [segment_symm])))
        · have hSet : surfTriVerts (a, b, c) = ({c, b, a} : Set R3) := by
            ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          unfold surfTriHull; rw [hSet]
          exact (hMidInSeg c b a u a rc rb 0 hcb hb0 hc hb ha).trans
            (fun x hx => Or.inr hx)
    have hPencil : ∀ (c d : Fin 4 → ℝ),
        (∑ k : Fin 4, d k = 0) →
        (∃ k₀ : Fin 4, d k₀ ≠ 0) →
        (∃ t₀ : ℝ, ∀ k : Fin 4, 0 ≤ c k + d k * t₀) →
        (∀ t : ℝ, (∀ m : Fin 4, 0 ≤ c m + d m * t) →
          ∀ j k : Fin 4, j ≠ k → ¬ (c j + d j * t = 0 ∧ c k + d k * t = 0)) →
        (∀ t : ℝ, (∀ m : Fin 4, 0 ≤ c m + d m * t) →
          ∀ k : Fin 4, d k = 0 → c k + d k * t ≠ 0) →
        ∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧
          ∀ k : Fin 4,
            (∃ t : ℝ, c k + d k * t = 0 ∧ ∀ j : Fin 4, 0 ≤ c j + d j * t) ↔
              (k = k₁ ∨ k = k₂) := by
      classical
      intro c d hSumD ⟨k₀, hk₀⟩ ⟨t₀, ht₀⟩ hNoPair hZeroSlope
      have hSum4 : d 0 + d 1 + d 2 + d 3 = 0 := by
        simpa [Fin.sum_univ_four] using hSumD
      let S_pos : Finset (Fin 4) := Finset.univ.filter (fun k => 0 < d k)
      let S_neg : Finset (Fin 4) := Finset.univ.filter (fun k => d k < 0)
      have hPos_ne : S_pos.Nonempty := by
        by_contra hempty
        have hall : ∀ k : Fin 4, d k ≤ 0 := by
          intro k
          by_contra hgt
          exact hempty ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, not_le.mp hgt⟩⟩
        have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
        fin_cases k₀ <;>
          simp only [Fin.zero_eta, Fin.mk_one,
            show (⟨2, by decide⟩ : Fin 4) = 2 from rfl,
            show (⟨3, by decide⟩ : Fin 4) = 3 from rfl] at hk₀ <;>
          exact hk₀ (by linarith)
      have hNeg_ne : S_neg.Nonempty := by
        by_contra hempty
        have hall : ∀ k : Fin 4, 0 ≤ d k := by
          intro k
          by_contra hlt
          exact hempty ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, not_le.mp hlt⟩⟩
        have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
        fin_cases k₀ <;>
          simp only [Fin.zero_eta, Fin.mk_one,
            show (⟨2, by decide⟩ : Fin 4) = 2 from rfl,
            show (⟨3, by decide⟩ : Fin 4) = 3 from rfl] at hk₀ <;>
          exact hk₀ (by linarith)
      let r : Fin 4 → ℝ := fun k => -c k / d k
      let t_min : ℝ := S_pos.sup' hPos_ne r
      let t_max : ℝ := S_neg.inf' hNeg_ne r
      have hc_pos_of_zero : ∀ k : Fin 4, d k = 0 → 0 < c k := by
        intro k hdk
        have hge : 0 ≤ c k + d k * t₀ := ht₀ k
        have hne : c k + d k * t₀ ≠ 0 := hZeroSlope t₀ ht₀ k hdk
        rw [hdk, zero_mul, add_zero] at hge hne
        exact lt_of_le_of_ne hge hne.symm
      have hFeasIff : ∀ t : ℝ, (∀ j : Fin 4, 0 ≤ c j + d j * t) ↔ (t_min ≤ t ∧ t ≤ t_max) := by
        intro t
        constructor
        · intro ht
          refine ⟨(Finset.sup'_le_iff hPos_ne r).mpr (fun j hj => ?_),
                  (Finset.le_inf'_iff hNeg_ne r).mpr (fun j hj => ?_)⟩
          · have hdj : 0 < d j := (Finset.mem_filter.mp hj).2
            dsimp [r]
            exact (div_le_iff₀ hdj).mpr (by linarith [ht j])
          · have hdj : d j < 0 := (Finset.mem_filter.mp hj).2
            have hndj : 0 < -d j := neg_pos.mpr hdj
            have hle : t ≤ c j / (-d j) := (le_div_iff₀ hndj).mpr (by linarith [ht j])
            have heq : c j / (-d j) = r j := by dsimp [r]; rw [div_neg, neg_div]
            rwa [← heq]
        · rintro ⟨hlo, hhi⟩ j
          rcases lt_trichotomy (d j) 0 with hneg | hzero | hpos
          · have hj : j ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hneg⟩
            have htr : t ≤ r j := le_trans hhi (Finset.inf'_le r hj)
            have hndj : 0 < -d j := neg_pos.mpr hneg
            have heq : r j = c j / (-d j) := by dsimp [r]; rw [div_neg, neg_div]
            have hmul : t * (-d j) ≤ c j := (le_div_iff₀ hndj).mp (heq ▸ htr)
            linarith
          · have hcp := hc_pos_of_zero j hzero
            rw [hzero, zero_mul, add_zero]; exact le_of_lt hcp
          · have hj : j ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
            have hrt : r j ≤ t := le_trans (Finset.le_sup' r hj) hlo
            have hmul : -c j ≤ t * d j := (div_le_iff₀ hpos).mp hrt
            linarith
      have ht_ord : t_min ≤ t_max := by
        have ⟨h1, h2⟩ := (hFeasIff t₀).mp ht₀
        exact le_trans h1 h2
      obtain ⟨k₁, hk₁_mem, hk₁_eq⟩ := Finset.exists_mem_eq_sup' hPos_ne r
      obtain ⟨k₂, hk₂_mem, hk₂_eq⟩ := Finset.exists_mem_eq_inf' hNeg_ne r
      have hdk₁ : 0 < d k₁ := (Finset.mem_filter.mp hk₁_mem).2
      have hdk₂ : d k₂ < 0 := (Finset.mem_filter.mp hk₂_mem).2
      have hk12 : k₁ ≠ k₂ := by
        intro hEq; rw [hEq] at hdk₁; linarith
      have hFeas_min : ∀ j : Fin 4, 0 ≤ c j + d j * t_min :=
        (hFeasIff t_min).mpr ⟨le_rfl, ht_ord⟩
      have hFeas_max : ∀ j : Fin 4, 0 ≤ c j + d j * t_max :=
        (hFeasIff t_max).mpr ⟨ht_ord, le_rfl⟩
      have hZero_k₁ : c k₁ + d k₁ * t_min = 0 := by
        change c k₁ + d k₁ * S_pos.sup' hPos_ne r = 0
        rw [hk₁_eq]
        dsimp [r]; field_simp [ne_of_gt hdk₁]; ring
      have hZero_k₂ : c k₂ + d k₂ * t_max = 0 := by
        change c k₂ + d k₂ * S_neg.inf' hNeg_ne r = 0
        rw [hk₂_eq]
        dsimp [r]; field_simp [ne_of_lt hdk₂]; ring
      refine ⟨k₁, k₂, hk12, fun k => ⟨?_, ?_⟩⟩
      · rintro ⟨t, hzk, hfeas⟩
        have ⟨hlo, hhi⟩ := (hFeasIff t).mp hfeas
        rcases lt_trichotomy (d k) 0 with hneg | hzero | hpos
        · right
          have hk_in : k ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hneg⟩
          have htr : t = r k := by
            dsimp [r]; field_simp [ne_of_lt hneg]; linarith
          have hle_r : t_max ≤ r k := Finset.inf'_le r hk_in
          have ht_eq : t = t_max := le_antisymm hhi (htr ▸ hle_r)
          rw [ht_eq] at hzk
          by_contra hne
          exact hNoPair t_max hFeas_max k k₂ hne ⟨hzk, hZero_k₂⟩
        · exfalso
          exact hZeroSlope t hfeas k hzero hzk
        · left
          have hk_in : k ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos⟩
          have htr : t = r k := by
            dsimp [r]; field_simp [ne_of_gt hpos]; linarith
          have hge_r : r k ≤ t_min := Finset.le_sup' r hk_in
          have ht_eq : t = t_min := le_antisymm (htr ▸ hge_r) hlo
          rw [ht_eq] at hzk
          by_contra hne
          exact hNoPair t_min hFeas_min k k₁ hne ⟨hzk, hZero_k₁⟩
      · rintro (rfl | rfl)
        · exact ⟨t_min, hZero_k₁, hFeas_min⟩
        · exact ⟨t_max, hZero_k₂, hFeas_max⟩
    have hCoreNonCol3 : ∀ (w₀ w₁ w₂ w₃ p₀ v : R3),
        ¬ Collinear ℝ (surfTriVerts (w₀, w₁, w₂)) →
        p₀ ∉ convexHull ℝ ({w₀, w₁, w₂, w₃} : Set R3) →
        v ≠ 0 →
        (∀ F ∈ [(w₁, w₂, w₃), (w₀, w₂, w₃), (w₀, w₁, w₃), (w₀, w₁, w₂)],
          ¬ Collinear ℝ (surfTriVerts F) → det3Vec (F.2.1 - F.1) (F.2.2 - F.1) v ≠ 0) →
        (∀ e ∈ [(w₀, w₁), (w₀, w₂), (w₀, w₃), (w₁, w₂), (w₁, w₃), (w₂, w₃)],
          ∀ lam : ℝ, 0 < lam → p₀ + lam • v ∉ segment ℝ e.1 e.2) →
        senc_rayHitZ2 (w₁, w₂, w₃) p₀ v + senc_rayHitZ2 (w₀, w₂, w₃) p₀ v +
          senc_rayHitZ2 (w₀, w₁, w₃) p₀ v + senc_rayHitZ2 (w₀, w₁, w₂) p₀ v = 0 := by
      intro w₀ w₁ w₂ w₃ p₀ v hNC3 hp₀ hv hFace hEdge
      let W : Fin 4 → R3 := ![w₀, w₁, w₂, w₃]
      let face : Fin 4 → R3 × R3 × R3 :=
        ![(w₁, w₂, w₃), (w₀, w₂, w₃), (w₀, w₁, w₃), (w₀, w₁, w₂)]
      have hEdgePair : ∀ (a b : Fin 4), a ≠ b →
          ∀ lam : ℝ, 0 < lam → p₀ + lam • v ∉ segment ℝ (W a) (W b) := by
        intro a b hab lam hlam
        fin_cases a <;> fin_cases b <;> try (exact absurd rfl hab)
        · exact hEdge (w₀, w₁) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
        · exact hEdge (w₀, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
        · exact hEdge (w₀, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
        · rw [segment_symm]; exact hEdge (w₀, w₁) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
        · exact hEdge (w₁, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
        · exact hEdge (w₁, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
        · rw [segment_symm]; exact hEdge (w₀, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
        · rw [segment_symm]; exact hEdge (w₁, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
        · exact hEdge (w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
        · rw [segment_symm]; exact hEdge (w₀, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
        · rw [segment_symm]; exact hEdge (w₁, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
        · rw [segment_symm]; exact hEdge (w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
      have hTwoZeroSeg : ∀ (γ : Fin 4 → ℝ) (j k : Fin 4),
          j ≠ k → (∀ m : Fin 4, 0 ≤ γ m) → (∑ m : Fin 4, γ m = 1) →
          γ j = 0 → γ k = 0 →
          ∃ a b : Fin 4, a ≠ b ∧ (∑ m : Fin 4, γ m • W m) ∈ segment ℝ (W a) (W b) := by
        intro γ j k hjk hge hsum hzj hzk
        rw [Fin.sum_univ_four] at hsum ⊢
        fin_cases j <;> fin_cases k <;> try (exact absurd rfl hjk)
        · change γ 0 = 0 at hzj; change γ 1 = 0 at hzk
          refine ⟨2, 3, by decide, ?_⟩; rw [segment_eq_image]
          exact ⟨γ 3, ⟨hge 3, by linarith [hge 2]⟩, by
            rw [hzj, hzk, show γ 2 = 1 - γ 3 by linarith]; module⟩
        · change γ 0 = 0 at hzj; change γ 2 = 0 at hzk
          refine ⟨1, 3, by decide, ?_⟩; rw [segment_eq_image]
          exact ⟨γ 3, ⟨hge 3, by linarith [hge 1]⟩, by
            rw [hzj, hzk, show γ 1 = 1 - γ 3 by linarith]; module⟩
        · change γ 0 = 0 at hzj; change γ 3 = 0 at hzk
          refine ⟨1, 2, by decide, ?_⟩; rw [segment_eq_image]
          exact ⟨γ 2, ⟨hge 2, by linarith [hge 1]⟩, by
            rw [hzj, hzk, show γ 1 = 1 - γ 2 by linarith]; module⟩
        · change γ 1 = 0 at hzj; change γ 0 = 0 at hzk
          refine ⟨2, 3, by decide, ?_⟩; rw [segment_eq_image]
          exact ⟨γ 3, ⟨hge 3, by linarith [hge 2]⟩, by
            rw [hzj, hzk, show γ 2 = 1 - γ 3 by linarith]; module⟩
        · change γ 1 = 0 at hzj; change γ 2 = 0 at hzk
          refine ⟨0, 3, by decide, ?_⟩; rw [segment_eq_image]
          exact ⟨γ 3, ⟨hge 3, by linarith [hge 0]⟩, by
            rw [hzj, hzk, show γ 0 = 1 - γ 3 by linarith]; module⟩
        · change γ 1 = 0 at hzj; change γ 3 = 0 at hzk
          refine ⟨0, 2, by decide, ?_⟩; rw [segment_eq_image]
          exact ⟨γ 2, ⟨hge 2, by linarith [hge 0]⟩, by
            rw [hzj, hzk, show γ 0 = 1 - γ 2 by linarith]; module⟩
        · change γ 2 = 0 at hzj; change γ 0 = 0 at hzk
          refine ⟨1, 3, by decide, ?_⟩; rw [segment_eq_image]
          exact ⟨γ 3, ⟨hge 3, by linarith [hge 1]⟩, by
            rw [hzj, hzk, show γ 1 = 1 - γ 3 by linarith]; module⟩
        · change γ 2 = 0 at hzj; change γ 1 = 0 at hzk
          refine ⟨0, 3, by decide, ?_⟩; rw [segment_eq_image]
          exact ⟨γ 3, ⟨hge 3, by linarith [hge 0]⟩, by
            rw [hzj, hzk, show γ 0 = 1 - γ 3 by linarith]; module⟩
        · change γ 2 = 0 at hzj; change γ 3 = 0 at hzk
          refine ⟨0, 1, by decide, ?_⟩; rw [segment_eq_image]
          exact ⟨γ 1, ⟨hge 1, by linarith [hge 0]⟩, by
            rw [hzj, hzk, show γ 0 = 1 - γ 1 by linarith]; module⟩
        · change γ 3 = 0 at hzj; change γ 0 = 0 at hzk
          refine ⟨1, 2, by decide, ?_⟩; rw [segment_eq_image]
          exact ⟨γ 2, ⟨hge 2, by linarith [hge 1]⟩, by
            rw [hzj, hzk, show γ 1 = 1 - γ 2 by linarith]; module⟩
        · change γ 3 = 0 at hzj; change γ 1 = 0 at hzk
          refine ⟨0, 2, by decide, ?_⟩; rw [segment_eq_image]
          exact ⟨γ 2, ⟨hge 2, by linarith [hge 0]⟩, by
            rw [hzj, hzk, show γ 0 = 1 - γ 2 by linarith]; module⟩
        · change γ 3 = 0 at hzj; change γ 2 = 0 at hzk
          refine ⟨0, 1, by decide, ?_⟩; rw [segment_eq_image]
          exact ⟨γ 1, ⟨hge 1, by linarith [hge 0]⟩, by
            rw [hzj, hzk, show γ 0 = 1 - γ 1 by linarith]; module⟩
      have hTetHullIff : ∀ x : R3,
          x ∈ convexHull ℝ ({w₀, w₁, w₂, w₃} : Set R3) ↔
            ∃ γ : Fin 4 → ℝ, (∀ k : Fin 4, 0 ≤ γ k) ∧ (∑ k : Fin 4, γ k = 1) ∧
              (∑ k : Fin 4, γ k • W k = x) := by
        intro x
        let S₄ : Set R3 := {z | ∃ γ : Fin 4 → ℝ, (∀ k, 0 ≤ γ k) ∧ (∑ k, γ k = 1) ∧
          (∑ k, γ k • W k = z)}
        constructor
        · intro hx
          have hConv : Convex ℝ S₄ := by
            intro z₁ hz₁ z₂ hz₂ α β hα hβ hαβ
            rcases hz₁ with ⟨γ₁, hge₁, hs₁, rfl⟩
            rcases hz₂ with ⟨γ₂, hge₂, hs₂, rfl⟩
            refine ⟨fun k => α * γ₁ k + β * γ₂ k,
              fun k => add_nonneg (mul_nonneg hα (hge₁ k)) (mul_nonneg hβ (hge₂ k)), ?_, ?_⟩
            · rw [Fin.sum_univ_four] at hs₁ hs₂ ⊢; nlinarith
            · simp only [Fin.sum_univ_four]; module
          have hSub : ({w₀, w₁, w₂, w₃} : Set R3) ⊆ S₄ := by
            intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · refine ⟨![1, 0, 0, 0], ?_, by simp [Fin.sum_univ_four], by simp [Fin.sum_univ_four, W]⟩
              intro k; fin_cases k <;> norm_num
            · refine ⟨![0, 1, 0, 0], ?_, by simp [Fin.sum_univ_four], by simp [Fin.sum_univ_four, W]⟩
              intro k; fin_cases k <;> norm_num
            · refine ⟨![0, 0, 1, 0], ?_, by simp [Fin.sum_univ_four], by simp [Fin.sum_univ_four, W]⟩
              intro k; fin_cases k <;> norm_num
            · refine ⟨![0, 0, 0, 1], ?_, by simp [Fin.sum_univ_four], by simp [Fin.sum_univ_four, W]⟩
              intro k; fin_cases k <;> norm_num
          exact convexHull_min hSub hConv hx
        · rintro ⟨γ, hge, hsum, rfl⟩
          rw [Fin.sum_univ_four] at hsum ⊢
          have hw0 : w₀ ∈ convexHull ℝ ({w₀, w₁, w₂, w₃} : Set R3) :=
            subset_convexHull ℝ _ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true])
          have hw1 : w₁ ∈ convexHull ℝ ({w₀, w₁, w₂, w₃} : Set R3) :=
            subset_convexHull ℝ _ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true])
          have hw2 : w₂ ∈ convexHull ℝ ({w₀, w₁, w₂, w₃} : Set R3) :=
            subset_convexHull ℝ _ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true])
          have hw3 : w₃ ∈ convexHull ℝ ({w₀, w₁, w₂, w₃} : Set R3) :=
            subset_convexHull ℝ _ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true])
          have hC := convex_convexHull ℝ ({w₀, w₁, w₂, w₃} : Set R3)
          have h0 := hge 0; have h1 := hge 1; have h2 := hge 2; have h3 := hge 3
          by_cases hs01 : γ 0 + γ 1 = 0
          · have hz0 : γ 0 = 0 := by linarith
            have hz1 : γ 1 = 0 := by linarith
            have hs23 : γ 2 + γ 3 = 1 := by linarith
            simpa [W, hz0, hz1] using hC hw2 hw3 h2 h3 hs23
          · by_cases hs23 : γ 2 + γ 3 = 0
            · have hz2 : γ 2 = 0 := by linarith
              have hz3 : γ 3 = 0 := by linarith
              have hs01' : γ 0 + γ 1 = 1 := by linarith
              simpa [W, hz2, hz3] using hC hw0 hw1 h0 h1 hs01'
            · have hp01 : 0 < γ 0 + γ 1 := lt_of_le_of_ne (add_nonneg h0 h1) (Ne.symm hs01)
              have hp23 : 0 < γ 2 + γ 3 := lt_of_le_of_ne (add_nonneg h2 h3) (Ne.symm hs23)
              let s01 := γ 0 + γ 1
              let s23 := γ 2 + γ 3
              let q01 := (γ 0 / s01) • w₀ + (γ 1 / s01) • w₁
              let q23 := (γ 2 / s23) • w₂ + (γ 3 / s23) • w₃
              have hq01 : q01 ∈ convexHull ℝ ({w₀, w₁, w₂, w₃} : Set R3) :=
                hC hw0 hw1 (div_nonneg h0 (le_of_lt hp01)) (div_nonneg h1 (le_of_lt hp01))
                  (by dsimp [s01]; field_simp)
              have hq23 : q23 ∈ convexHull ℝ ({w₀, w₁, w₂, w₃} : Set R3) :=
                hC hw2 hw3 (div_nonneg h2 (le_of_lt hp23)) (div_nonneg h3 (le_of_lt hp23))
                  (by dsimp [s23]; field_simp)
              have hcomb : s01 • q01 + s23 • q23 ∈ convexHull ℝ ({w₀, w₁, w₂, w₃} : Set R3) :=
                hC hq01 hq23 (le_of_lt hp01) (le_of_lt hp23) (by dsimp [s01, s23]; linarith)
              have hEq : s01 • q01 + s23 • q23 =
                  γ 0 • W 0 + γ 1 • W 1 + γ 2 • W 2 + γ 3 • W 3 := by
                dsimp [q01, q23, W]
                rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
                  mul_div_cancel₀ _ (ne_of_gt hp01), mul_div_cancel₀ _ (ne_of_gt hp01),
                  mul_div_cancel₀ _ (ne_of_gt hp23), mul_div_cancel₀ _ (ne_of_gt hp23)]
                abel
              rwa [← hEq]
      have hFaceHullIff : ∀ (k : Fin 4) (x : R3),
          x ∈ surfTriHull (face k) ↔
            ∃ γ : Fin 4 → ℝ, γ k = 0 ∧ (∀ j : Fin 4, 0 ≤ γ j) ∧
              (∑ j : Fin 4, γ j = 1) ∧ (∑ j : Fin 4, γ j • W j = x) := by
        intro k x
        fin_cases k
        · change x ∈ surfTriHull (w₁, w₂, w₃) ↔
            ∃ γ : Fin 4 → ℝ, γ 0 = 0 ∧ (∀ j : Fin 4, 0 ≤ γ j) ∧
              (∑ j : Fin 4, γ j = 1) ∧ (∑ j : Fin 4, γ j • W j = x)
          rw [hTriHullIff]
          constructor
          · rintro ⟨b₁, b₂, hb₁, hb₂, hbs, rfl⟩
            refine ⟨![0, 1 - b₁ - b₂, b₁, b₂], rfl, ?_, by simp [Fin.sum_univ_four]; ring,
              by simp [Fin.sum_univ_four, W]; module⟩
            intro j; fin_cases j <;> simp <;> linarith
          · rintro ⟨γ, hz0, hge, hsum, rfl⟩
            rw [Fin.sum_univ_four] at hsum ⊢
            refine ⟨γ 2, γ 3, hge 2, hge 3, by linarith [hge 1], ?_⟩
            have h1 : γ 1 = 1 - γ 2 - γ 3 := by linarith
            change γ 0 • w₀ + γ 1 • w₁ + γ 2 • w₂ + γ 3 • w₃ =
              w₁ + γ 2 • (w₂ - w₁) + γ 3 • (w₃ - w₁)
            rw [hz0, h1]; module
        · change x ∈ surfTriHull (w₀, w₂, w₃) ↔
            ∃ γ : Fin 4 → ℝ, γ 1 = 0 ∧ (∀ j : Fin 4, 0 ≤ γ j) ∧
              (∑ j : Fin 4, γ j = 1) ∧ (∑ j : Fin 4, γ j • W j = x)
          rw [hTriHullIff]
          constructor
          · rintro ⟨b₁, b₂, hb₁, hb₂, hbs, rfl⟩
            refine ⟨![1 - b₁ - b₂, 0, b₁, b₂], rfl, ?_, by simp [Fin.sum_univ_four]; ring,
              by simp [Fin.sum_univ_four, W]; module⟩
            intro j; fin_cases j <;> simp <;> linarith
          · rintro ⟨γ, hz1, hge, hsum, rfl⟩
            rw [Fin.sum_univ_four] at hsum ⊢
            refine ⟨γ 2, γ 3, hge 2, hge 3, by linarith [hge 0], ?_⟩
            have h0 : γ 0 = 1 - γ 2 - γ 3 := by linarith
            change γ 0 • w₀ + γ 1 • w₁ + γ 2 • w₂ + γ 3 • w₃ =
              w₀ + γ 2 • (w₂ - w₀) + γ 3 • (w₃ - w₀)
            rw [hz1, h0]; module
        · change x ∈ surfTriHull (w₀, w₁, w₃) ↔
            ∃ γ : Fin 4 → ℝ, γ 2 = 0 ∧ (∀ j : Fin 4, 0 ≤ γ j) ∧
              (∑ j : Fin 4, γ j = 1) ∧ (∑ j : Fin 4, γ j • W j = x)
          rw [hTriHullIff]
          constructor
          · rintro ⟨b₁, b₂, hb₁, hb₂, hbs, rfl⟩
            refine ⟨![1 - b₁ - b₂, b₁, 0, b₂], rfl, ?_, by simp [Fin.sum_univ_four]; ring,
              by simp [Fin.sum_univ_four, W]; module⟩
            intro j; fin_cases j <;> simp <;> linarith
          · rintro ⟨γ, hz2, hge, hsum, rfl⟩
            rw [Fin.sum_univ_four] at hsum ⊢
            refine ⟨γ 1, γ 3, hge 1, hge 3, by linarith [hge 0], ?_⟩
            have h0 : γ 0 = 1 - γ 1 - γ 3 := by linarith
            change γ 0 • w₀ + γ 1 • w₁ + γ 2 • w₂ + γ 3 • w₃ =
              w₀ + γ 1 • (w₁ - w₀) + γ 3 • (w₃ - w₀)
            rw [hz2, h0]; module
        · change x ∈ surfTriHull (w₀, w₁, w₂) ↔
            ∃ γ : Fin 4 → ℝ, γ 3 = 0 ∧ (∀ j : Fin 4, 0 ≤ γ j) ∧
              (∑ j : Fin 4, γ j = 1) ∧ (∑ j : Fin 4, γ j • W j = x)
          rw [hTriHullIff]
          constructor
          · rintro ⟨b₁, b₂, hb₁, hb₂, hbs, rfl⟩
            refine ⟨![1 - b₁ - b₂, b₁, b₂, 0], rfl, ?_, by simp [Fin.sum_univ_four]; ring,
              by simp [Fin.sum_univ_four, W]; module⟩
            intro j; fin_cases j <;> simp <;> linarith
          · rintro ⟨γ, hz3, hge, hsum, rfl⟩
            rw [Fin.sum_univ_four] at hsum ⊢
            refine ⟨γ 1, γ 2, hge 1, hge 2, by linarith [hge 0], ?_⟩
            have h0 : γ 0 = 1 - γ 1 - γ 2 := by linarith
            change γ 0 • w₀ + γ 1 • w₁ + γ 2 • w₂ + γ 3 • w₃ =
              w₀ + γ 1 • (w₁ - w₀) + γ 2 • (w₂ - w₀)
            rw [hz3, h0]; module
      by_cases hHitTet : ∃ lam₀ : ℝ, 0 < lam₀ ∧
          p₀ + lam₀ • v ∈ convexHull ℝ ({w₀, w₁, w₂, w₃} : Set R3)
      · rcases hHitTet with ⟨lam₀, hlam₀_pos, hInTet₀⟩
        let e₁ := w₁ - w₀
        let e₂ := w₂ - w₀
        let e₃ := w₃ - w₀
        let Δ := det3Vec e₁ e₂ e₃
        have hD3 : det3Vec e₁ e₂ v ≠ 0 :=
          hFace (w₀, w₁, w₂) (by simp only [List.mem_cons, true_or, or_true]) hNC3
        have hActivePair : ∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧
            ∀ k : Fin 4,
              (∃ lam : ℝ, 0 < lam ∧ p₀ + lam • v ∈ surfTriHull (face k)) ↔
                (k = k₁ ∨ k = k₂) := by
          by_cases hΔ : Δ ≠ 0
          · let c : Fin 4 → ℝ :=
              ![1 - det3Vec (p₀ - w₀) e₂ e₃ / Δ - det3Vec e₁ (p₀ - w₀) e₃ / Δ -
                  det3Vec e₁ e₂ (p₀ - w₀) / Δ,
                det3Vec (p₀ - w₀) e₂ e₃ / Δ,
                det3Vec e₁ (p₀ - w₀) e₃ / Δ,
                det3Vec e₁ e₂ (p₀ - w₀) / Δ]
            let d : Fin 4 → ℝ :=
              ![-(det3Vec v e₂ e₃ / Δ + det3Vec e₁ v e₃ / Δ + det3Vec e₁ e₂ v / Δ),
                det3Vec v e₂ e₃ / Δ,
                det3Vec e₁ v e₃ / Δ,
                det3Vec e₁ e₂ v / Δ]
            have hBaryUniq : ∀ (x : R3) (γ : Fin 4 → ℝ),
                (∑ k : Fin 4, γ k = 1) →
                ((∑ k : Fin 4, γ k • W k = x) ↔
                  (γ 1 = det3Vec (x - w₀) e₂ e₃ / Δ ∧
                   γ 2 = det3Vec e₁ (x - w₀) e₃ / Δ ∧
                   γ 3 = det3Vec e₁ e₂ (x - w₀) / Δ ∧
                   γ 0 = 1 - γ 1 - γ 2 - γ 3)) := by
              intro x γ hsum
              rw [Fin.sum_univ_four] at hsum ⊢
              constructor
              · intro hEq
                have hSub : x - w₀ = γ 1 • e₁ + γ 2 • e₂ + γ 3 • e₃ := by
                  have h0 : γ 0 = 1 - γ 1 - γ 2 - γ 3 := by linarith
                  rw [← hEq, h0]; dsimp [W, e₁, e₂, e₃]; module
                have h1 : det3Vec (x - w₀) e₂ e₃ = γ 1 * Δ := by
                  rw [hSub]; dsimp [Δ]; simp [det3Vec]; ring
                have h2 : det3Vec e₁ (x - w₀) e₃ = γ 2 * Δ := by
                  rw [hSub]; dsimp [Δ]; simp [det3Vec]; ring
                have h3 : det3Vec e₁ e₂ (x - w₀) = γ 3 * Δ := by
                  rw [hSub]; dsimp [Δ]; simp [det3Vec]; ring
                exact ⟨by rw [h1, mul_div_cancel_right₀ _ hΔ],
                       by rw [h2, mul_div_cancel_right₀ _ hΔ],
                       by rw [h3, mul_div_cancel_right₀ _ hΔ],
                       by linarith⟩
              · rintro ⟨h1, h2, h3, h0⟩
                have hCr := congrArg (Δ⁻¹ • ·) (hCramerVec e₁ e₂ e₃ (x - w₀))
                have hΔ' : det3Vec e₁ e₂ e₃ ≠ 0 := hΔ
                dsimp only [Δ] at hCr
                simp only [smul_add, smul_smul, inv_mul_cancel₀ hΔ', one_smul] at hCr
                have hVec : γ 1 • e₁ + γ 2 • e₂ + γ 3 • e₃ = x - w₀ := by
                  rw [h1, h2, h3]; dsimp only [Δ]
                  simpa only [inv_mul_eq_div] using hCr
                calc γ 0 • W 0 + γ 1 • W 1 + γ 2 • W 2 + γ 3 • W 3
                    = w₀ + (γ 1 • e₁ + γ 2 • e₂ + γ 3 • e₃) := by
                        rw [h0]; dsimp [W, e₁, e₂, e₃]; module
                  _ = w₀ + (x - w₀) := by rw [hVec]
                  _ = x := add_sub_cancel _ _
            have hRayBaryIff : ∀ (t : ℝ) (γ : Fin 4 → ℝ),
                (∑ k : Fin 4, γ k = 1 ∧ ∑ k : Fin 4, γ k • W k = p₀ + t • v) ↔
                  ∀ k : Fin 4, γ k = c k + d k * t := by
              intro t γ
              constructor
              · rintro ⟨hsum, hEq⟩
                rcases (hBaryUniq (p₀ + t • v) γ hsum).mp hEq with ⟨h1, h2, h3, h0⟩
                have hd1 : det3Vec (p₀ + t • v - w₀) e₂ e₃ / Δ = c 1 + d 1 * t := by
                  dsimp [c, d]; rw [← mul_div_right_comm, ← add_div]
                  congr 1; simp [det3Vec]; ring
                have hd2 : det3Vec e₁ (p₀ + t • v - w₀) e₃ / Δ = c 2 + d 2 * t := by
                  dsimp [c, d]; rw [← mul_div_right_comm, ← add_div]
                  congr 1; simp [det3Vec]; ring
                have hd3 : det3Vec e₁ e₂ (p₀ + t • v - w₀) / Δ = c 3 + d 3 * t := by
                  dsimp [c, d]; rw [← mul_div_right_comm, ← add_div]
                  congr 1; simp [det3Vec]; ring
                intro k; fin_cases k
                · dsimp [c, d] at hd1 hd2 hd3 ⊢; linarith
                · exact h1.trans hd1
                · exact h2.trans hd2
                · exact h3.trans hd3
              · intro hγ
                have hsum : ∑ k : Fin 4, γ k = 1 := by
                  rw [Fin.sum_univ_four, hγ 0, hγ 1, hγ 2, hγ 3]
                  dsimp [c, d]; ring
                refine ⟨hsum, (hBaryUniq (p₀ + t • v) γ hsum).mpr ?_⟩
                have hd1 : c 1 + d 1 * t = det3Vec (p₀ + t • v - w₀) e₂ e₃ / Δ := by
                  dsimp [c, d]; rw [← mul_div_right_comm, ← add_div]
                  congr 1; simp [det3Vec]; ring
                have hd2 : c 2 + d 2 * t = det3Vec e₁ (p₀ + t • v - w₀) e₃ / Δ := by
                  dsimp [c, d]; rw [← mul_div_right_comm, ← add_div]
                  congr 1; simp [det3Vec]; ring
                have hd3 : c 3 + d 3 * t = det3Vec e₁ e₂ (p₀ + t • v - w₀) / Δ := by
                  dsimp [c, d]; rw [← mul_div_right_comm, ← add_div]
                  congr 1; simp [det3Vec]; ring
                exact ⟨(hγ 1).trans hd1, (hγ 2).trans hd2, (hγ 3).trans hd3, by
                  rw [hγ 0, hγ 1, hγ 2, hγ 3]; dsimp [c, d]; ring⟩
            have hd_ne : ∀ k : Fin 4, d k ≠ 0 := by
              intro k
              fin_cases k
              · change d 0 ≠ 0
                have hNC0 : ¬ Collinear ℝ (surfTriVerts (w₁, w₂, w₃)) := by
                  intro hC0
                  have hCr0 := (hColIffCross (w₁, w₂, w₃)).mp hC0
                  have hΔ0 : Δ = - (crossR3 (w₂ - w₁) (w₃ - w₁) 0 * (w₀ - w₁) 0 +
                      crossR3 (w₂ - w₁) (w₃ - w₁) 1 * (w₀ - w₁) 1 +
                      crossR3 (w₂ - w₁) (w₃ - w₁) 2 * (w₀ - w₁) 2) := by
                    dsimp [Δ, e₁, e₂, e₃]; simp [det3Vec, crossR3, BraidClosure.mkR3]; ring
                  rw [hCr0] at hΔ0; simp at hΔ0; exact hΔ hΔ0
                have hF0 := hFace (w₁, w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) hNC0
                have hEq0 : d 0 = - det3Vec (w₂ - w₁) (w₃ - w₁) v / Δ := by
                  dsimp [d, e₁, e₂, e₃]
                  field_simp [hΔ]; simp [det3Vec]; ring
                rw [hEq0]
                exact div_ne_zero (neg_ne_zero.mpr hF0) hΔ
              · change d 1 ≠ 0
                have hNC1 : ¬ Collinear ℝ (surfTriVerts (w₀, w₂, w₃)) := by
                  intro hC1
                  have hCr1 := (hColIffCross (w₀, w₂, w₃)).mp hC1
                  have hΔ1 : Δ = crossR3 e₂ e₃ 0 * e₁ 0 + crossR3 e₂ e₃ 1 * e₁ 1 +
                      crossR3 e₂ e₃ 2 * e₁ 2 := by
                    dsimp [Δ]; simp [det3Vec, crossR3, BraidClosure.mkR3]; ring
                  rw [show w₂ - w₀ = e₂ from rfl, show w₃ - w₀ = e₃ from rfl] at hCr1
                  rw [hCr1] at hΔ1; simp at hΔ1; exact hΔ hΔ1
                have hF1 := hFace (w₀, w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) hNC1
                have hEq1 : det3Vec v e₂ e₃ = det3Vec (w₂ - w₀) (w₃ - w₀) v := by
                  dsimp [e₂, e₃]; simp [det3Vec]; ring
                dsimp [d]; rw [hEq1]; exact div_ne_zero hF1 hΔ
              · change d 2 ≠ 0
                have hNC2 : ¬ Collinear ℝ (surfTriVerts (w₀, w₁, w₃)) := by
                  intro hC2
                  have hCr2 := (hColIffCross (w₀, w₁, w₃)).mp hC2
                  have hΔ2 : Δ = - (crossR3 e₁ e₃ 0 * e₂ 0 + crossR3 e₁ e₃ 1 * e₂ 1 +
                      crossR3 e₁ e₃ 2 * e₂ 2) := by
                    dsimp [Δ]; simp [det3Vec, crossR3, BraidClosure.mkR3]; ring
                  rw [show w₁ - w₀ = e₁ from rfl, show w₃ - w₀ = e₃ from rfl] at hCr2
                  rw [hCr2] at hΔ2; simp at hΔ2; exact hΔ hΔ2
                have hF2 := hFace (w₀, w₁, w₃) (by simp only [List.mem_cons, true_or, or_true]) hNC2
                have hEq2 : det3Vec e₁ v e₃ = - det3Vec (w₁ - w₀) (w₃ - w₀) v := by
                  dsimp [e₁, e₃]; simp [det3Vec]; ring
                dsimp [d]; rw [hEq2]; exact div_ne_zero (neg_ne_zero.mpr hF2) hΔ
              · change d 3 ≠ 0
                dsimp [d]; exact div_ne_zero hD3 hΔ
            obtain ⟨γ₀, hge₀, hsum₀, hEq₀⟩ := (hTetHullIff _).mp hInTet₀
            have hγ₀_eq := (hRayBaryIff lam₀ γ₀).mp ⟨hsum₀, hEq₀⟩
            have hFeas_lam₀ : ∀ k : Fin 4, 0 ≤ c k + d k * lam₀ := by
              intro k; rw [← hγ₀_eq k]; exact hge₀ k
            have hNotFeas_zero : ¬ (∀ m : Fin 4, 0 ≤ c m) := by
              intro hall
              have hEqZ := (hRayBaryIff 0 c).mpr (fun k => by ring)
              rw [zero_smul, add_zero] at hEqZ
              exact hp₀ ((hTetHullIff p₀).mpr ⟨c, hall, hEqZ.1, hEqZ.2⟩)
            have hPosOfFeas : ∀ t : ℝ, (∀ m : Fin 4, 0 ≤ c m + d m * t) → 0 < t := by
              intro t ht
              by_contra hle
              have ht_le : t ≤ 0 := not_lt.mp hle
              apply hNotFeas_zero
              intro m
              have hId : (lam₀ - t) * c m =
                  lam₀ * (c m + d m * t) + (-t) * (c m + d m * lam₀) := by ring
              have h1 := ht m; have h2 := hFeas_lam₀ m
              nlinarith
            have hNoPair : ∀ t : ℝ, (∀ m : Fin 4, 0 ≤ c m + d m * t) →
                ∀ j k : Fin 4, j ≠ k → ¬ (c j + d j * t = 0 ∧ c k + d k * t = 0) := by
              intro t ht j k hjk ⟨hzj, hzk⟩
              have ht_pos : 0 < t := hPosOfFeas t ht
              let γ_t : Fin 4 → ℝ := fun m => c m + d m * t
              have ⟨hsum_t, hEq_t⟩ := (hRayBaryIff t γ_t).mpr (fun _ => rfl)
              obtain ⟨a, b, hab, hSeg_ab⟩ := hTwoZeroSeg γ_t j k hjk ht hsum_t hzj hzk
              rw [hEq_t] at hSeg_ab
              exact hEdgePair a b hab t ht_pos hSeg_ab
            obtain ⟨k₁, k₂, hk12, hIff⟩ := hPencil c d
              (by simp [Fin.sum_univ_four, d]; ring)
              ⟨3, hd_ne 3⟩
              ⟨lam₀, hFeas_lam₀⟩
              hNoPair
              (fun t _ k hdk => absurd hdk (hd_ne k))
            refine ⟨k₁, k₂, hk12, fun k => ?_⟩
            rw [← hIff k]
            constructor
            · rintro ⟨lam, _, hInFace⟩
              obtain ⟨γ, hzk, hge, hsum, hEq⟩ := (hFaceHullIff k _).mp hInFace
              have hγ := (hRayBaryIff lam γ).mp ⟨hsum, hEq⟩
              exact ⟨lam, by rw [← hγ k]; exact hzk, fun j => by rw [← hγ j]; exact hge j⟩
            · rintro ⟨t, hzk, hfeas⟩
              have ht_pos : 0 < t := hPosOfFeas t hfeas
              let γ_t : Fin 4 → ℝ := fun m => c m + d m * t
              have ⟨hsum_t, hEq_t⟩ := (hRayBaryIff t γ_t).mpr (fun _ => rfl)
              exact ⟨t, ht_pos, (hFaceHullIff k _).mpr ⟨γ_t, hzk, hfeas, hsum_t, hEq_t⟩⟩
          · have hΔ0 : Δ = 0 := not_ne_iff.mp hΔ
            let ν₃ := crossR3 e₁ e₂
            have hν₃ : ν₃ ≠ 0 := fun h0 => hNC3 ((hColIffCross (w₀, w₁, w₂)).mpr h0)
            have hS₃ : 0 < det3Vec e₁ e₂ ν₃ := by rw [hDetCrossSelf]; exact hCrossNePos ν₃ hν₃
            let S₃ := det3Vec e₁ e₂ ν₃
            let α₁ := det3Vec e₃ e₂ ν₃ / S₃
            let α₂ := det3Vec e₁ e₃ ν₃ / S₃
            let α₀ := 1 - α₁ - α₂
            have hw₃_comb : e₃ = α₁ • e₁ + α₂ • e₂ := by
              have hCr := hCramerVec e₁ e₂ ν₃ e₃
              have hΔ' : det3Vec e₁ e₂ e₃ = 0 := hΔ0
              rw [hΔ', zero_smul, add_zero] at hCr
              have hCr' := congrArg (S₃⁻¹ • ·) hCr
              dsimp only [S₃] at hCr'
              simp only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hS₃), one_smul] at hCr'
              dsimp only [α₁, α₂, S₃]
              simpa only [inv_mul_eq_div] using hCr'.symm
            have hTetInPlane : ∀ x ∈ convexHull ℝ ({w₀, w₁, w₂, w₃} : Set R3),
                det3Vec e₁ e₂ (x - w₀) = 0 := by
              intro x hx
              obtain ⟨γ, _, hsum, rfl⟩ := (hTetHullIff x).mp hx
              rw [Fin.sum_univ_four] at hsum ⊢
              have hSub : (γ 0 • W 0 + γ 1 • W 1 + γ 2 • W 2 + γ 3 • W 3) - w₀ =
                  (γ 1 + γ 3 * α₁) • e₁ + (γ 2 + γ 3 * α₂) • e₂ := by
                have h0 : γ 0 = 1 - γ 1 - γ 2 - γ 3 := by linarith
                have hw3_eq : w₃ = w₀ + α₁ • e₁ + α₂ • e₂ := by
                  calc w₃ = w₀ + e₃ := by dsimp [e₃]; abel
                    _ = w₀ + α₁ • e₁ + α₂ • e₂ := by rw [hw₃_comb, add_assoc]
                dsimp [W]; rw [h0, hw3_eq]; dsimp [e₁, e₂]; module
              rw [hSub]; simp [det3Vec]; ring
            have hLamUniq : ∀ lam : ℝ,
                p₀ + lam • v ∈ convexHull ℝ ({w₀, w₁, w₂, w₃} : Set R3) → lam = lam₀ := by
              intro lam hIn
              have hz1 := hTetInPlane _ hIn
              have hz0 := hTetInPlane _ hInTet₀
              have hdiff : det3Vec e₁ e₂ (p₀ + lam • v - w₀) -
                  det3Vec e₁ e₂ (p₀ + lam₀ • v - w₀) = (lam - lam₀) * det3Vec e₁ e₂ v := by
                simp [det3Vec]; ring
              rw [hz1, hz0, sub_self] at hdiff
              have := (mul_eq_zero.mp hdiff.symm).resolve_right hD3
              linarith
            let q_star : R3 := p₀ + lam₀ • v
            have hq_det : det3Vec e₁ e₂ (q_star - w₀) = 0 := hTetInPlane q_star hInTet₀
            let β₁ := det3Vec (q_star - w₀) e₂ ν₃ / S₃
            let β₂ := det3Vec e₁ (q_star - w₀) ν₃ / S₃
            let β₀ := 1 - β₁ - β₂
            have hq_comb : q_star - w₀ = β₁ • e₁ + β₂ • e₂ := by
              have hCr := hCramerVec e₁ e₂ ν₃ (q_star - w₀)
              rw [hq_det, zero_smul, add_zero] at hCr
              have hCr' := congrArg (S₃⁻¹ • ·) hCr
              dsimp only [S₃] at hCr'
              simp only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hS₃), one_smul] at hCr'
              dsimp only [β₁, β₂, S₃]
              simpa only [inv_mul_eq_div] using hCr'.symm
            let c : Fin 4 → ℝ := ![β₀, β₁, β₂, 0]
            let d : Fin 4 → ℝ := ![α₀, α₁, α₂, -1]
            have hRadonIff : ∀ γ : Fin 4 → ℝ,
                (∑ k : Fin 4, γ k = 1 ∧ ∑ k : Fin 4, γ k • W k = q_star) ↔
                  ∃ s : ℝ, ∀ k : Fin 4, γ k = c k + d k * s := by
              intro γ
              simp only [Fin.sum_univ_four]
              constructor
              · rintro ⟨hsum, hEq⟩
                have hSub : (γ 1 + γ 3 * α₁) • e₁ + (γ 2 + γ 3 * α₂) • e₂ =
                    β₁ • e₁ + β₂ • e₂ := by
                  rw [← hq_comb, ← hEq]
                  have h0 : γ 0 = 1 - γ 1 - γ 2 - γ 3 := by linarith
                  have hw3_eq : w₃ = w₀ + α₁ • e₁ + α₂ • e₂ := by
                    calc w₃ = w₀ + e₃ := by dsimp [e₃]; abel
                      _ = w₀ + α₁ • e₁ + α₂ • e₂ := by rw [hw₃_comb, add_assoc]
                  dsimp [W]; rw [h0, hw3_eq]; dsimp [e₁, e₂]; module
                have ⟨hEq1, hEq2⟩ := hCoordUniq (w₀, w₁, w₂) hNC3 _ _ _ _ hSub
                refine ⟨-γ 3, fun k => ?_⟩
                fin_cases k
                · dsimp [c, d, β₀, α₀]; linarith
                · dsimp [c, d]; linarith
                · dsimp [c, d]; linarith
                · dsimp [c, d]; ring
              · rintro ⟨s, hγ⟩
                have hs_sum : γ 0 + γ 1 + γ 2 + γ 3 = 1 := by
                  rw [hγ 0, hγ 1, hγ 2, hγ 3]; dsimp [c, d, β₀, α₀]; ring
                refine ⟨hs_sum, ?_⟩
                rw [hγ 0, hγ 1, hγ 2, hγ 3]
                have hw3_eq : w₃ = w₀ + α₁ • e₁ + α₂ • e₂ := by
                  calc w₃ = w₀ + e₃ := by dsimp [e₃]; abel
                    _ = w₀ + α₁ • e₁ + α₂ • e₂ := by rw [hw₃_comb, add_assoc]
                have hq_eq : q_star = w₀ + β₁ • e₁ + β₂ • e₂ := by
                  calc q_star = w₀ + (q_star - w₀) := by abel
                    _ = w₀ + β₁ • e₁ + β₂ • e₂ := by rw [hq_comb, add_assoc]
                dsimp [c, d, W, β₀, α₀]
                rw [hw3_eq, hq_eq]; dsimp [e₁, e₂]; module
            obtain ⟨γ₀, hge₀, hsum₀, hEq₀⟩ := (hTetHullIff q_star).mp hInTet₀
            obtain ⟨s₀, hs₀⟩ := (hRadonIff γ₀).mp ⟨hsum₀, hEq₀⟩
            have hFeas_s₀ : ∀ k : Fin 4, 0 ≤ c k + d k * s₀ := by
              intro k; rw [← hs₀ k]; exact hge₀ k
            have hNoPair : ∀ s : ℝ, (∀ m : Fin 4, 0 ≤ c m + d m * s) →
                ∀ j k : Fin 4, j ≠ k → ¬ (c j + d j * s = 0 ∧ c k + d k * s = 0) := by
              intro s hs j k hjk ⟨hzj, hzk⟩
              let γ_s : Fin 4 → ℝ := fun m => c m + d m * s
              have ⟨hsum_s, hEq_s⟩ := (hRadonIff γ_s).mpr ⟨s, fun _ => rfl⟩
              obtain ⟨a, b, hab, hSeg_ab⟩ := hTwoZeroSeg γ_s j k hjk hs hsum_s hzj hzk
              rw [hEq_s] at hSeg_ab
              exact hEdgePair a b hab lam₀ hlam₀_pos hSeg_ab
            have hZeroSlope : ∀ s : ℝ, (∀ m : Fin 4, 0 ≤ c m + d m * s) →
                ∀ k : Fin 4, d k = 0 → c k + d k * s ≠ 0 := by
              intro s hs k hdk hzk
              let γ_s : Fin 4 → ℝ := fun m => c m + d m * s
              have ⟨hsum_s, hEq_s⟩ := (hRadonIff γ_s).mpr ⟨s, fun _ => rfl⟩
              have hInFace_k : q_star ∈ surfTriHull (face k) :=
                (hFaceHullIff k q_star).mpr ⟨γ_s, hzk, hs, hsum_s, hEq_s⟩
              have hw3_eq : w₃ = α₀ • w₀ + α₁ • w₁ + α₂ • w₂ := by
                calc w₃ = w₀ + e₃ := by dsimp [e₃]; abel
                  _ = w₀ + (α₁ • e₁ + α₂ • e₂) := by rw [hw₃_comb]
                  _ = α₀ • w₀ + α₁ • w₁ + α₂ • w₂ := by dsimp [α₀, e₁, e₂]; module
              have hCol_k : Collinear ℝ (surfTriVerts (face k)) := by
                fin_cases k
                · have hα0 : α₀ = 0 := hdk
                  have hα12 : α₁ + α₂ = 1 := by dsimp [α₀] at hα0; linarith
                  have hw3' : w₃ - w₁ = α₂ • (w₂ - w₁) := by
                    rw [hw3_eq, hα0, show α₁ = 1 - α₂ by linarith]; module
                  rw [hColIffCross]; dsimp [face]; rw [hw3']
                  apply hR3Ext <;> { simp [crossR3, BraidClosure.mkR3]; ring }
                · have hα1 : α₁ = 0 := hdk
                  have hw3' : w₃ - w₀ = α₂ • (w₂ - w₀) := by
                    dsimp [e₃, e₁, e₂] at hw₃_comb; rw [hw₃_comb, hα1, zero_smul, zero_add]
                  rw [hColIffCross]; dsimp [face]; rw [hw3']
                  apply hR3Ext <;> { simp [crossR3, BraidClosure.mkR3]; ring }
                · have hα2 : α₂ = 0 := hdk
                  have hw3' : w₃ - w₀ = α₁ • (w₁ - w₀) := by
                    dsimp [e₃, e₁, e₂] at hw₃_comb; rw [hw₃_comb, hα2, zero_smul, add_zero]
                  rw [hColIffCross]; dsimp [face]; rw [hw3']
                  apply hR3Ext <;> { simp [crossR3, BraidClosure.mkR3]; ring }
                · exfalso; dsimp [d] at hdk; norm_num at hdk
              have hInEdge : p₀ + lam₀ • v ∈ surfTriEdges (face k) :=
                hColHullSubEdges (face k) hCol_k hInFace_k
              fin_cases k
              · rcases hInEdge with (h1 | h2) | h3
                · exact hEdge (w₁, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam₀ hlam₀_pos h1
                · exact hEdge (w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam₀ hlam₀_pos h2
                · rw [segment_symm] at h3
                  exact hEdge (w₁, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam₀ hlam₀_pos h3
              · rcases hInEdge with (h1 | h2) | h3
                · exact hEdge (w₀, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam₀ hlam₀_pos h1
                · exact hEdge (w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam₀ hlam₀_pos h2
                · rw [segment_symm] at h3
                  exact hEdge (w₀, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam₀ hlam₀_pos h3
              · rcases hInEdge with (h1 | h2) | h3
                · exact hEdge (w₀, w₁) (by simp only [List.mem_cons, true_or, or_true]) lam₀ hlam₀_pos h1
                · exact hEdge (w₁, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam₀ hlam₀_pos h2
                · rw [segment_symm] at h3
                  exact hEdge (w₀, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam₀ hlam₀_pos h3
              · rcases hInEdge with (h1 | h2) | h3
                · exact hEdge (w₀, w₁) (by simp only [List.mem_cons, true_or, or_true]) lam₀ hlam₀_pos h1
                · exact hEdge (w₁, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam₀ hlam₀_pos h2
                · rw [segment_symm] at h3
                  exact hEdge (w₀, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam₀ hlam₀_pos h3
            obtain ⟨k₁, k₂, hk12, hIff⟩ := hPencil c d
              (by simp [Fin.sum_univ_four, d, α₀]; ring)
              ⟨3, by dsimp [d]; norm_num⟩
              ⟨s₀, hFeas_s₀⟩
              hNoPair
              hZeroSlope
            refine ⟨k₁, k₂, hk12, fun k => ?_⟩
            rw [← hIff k]
            constructor
            · rintro ⟨lam, _, hInFace⟩
              have hSub : surfTriVerts (face k) ⊆ ({w₀, w₁, w₂, w₃} : Set R3) := by
                fin_cases k <;> {
                  intro z hz
                  dsimp only [face] at hz
                  simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
                  tauto
                }
              have hLam_eq : lam = lam₀ := hLamUniq lam (convexHull_mono hSub hInFace)
              rw [hLam_eq] at hInFace
              obtain ⟨γ, hzk, hge, hsum, hEq⟩ := (hFaceHullIff k q_star).mp hInFace
              obtain ⟨s, hs⟩ := (hRadonIff γ).mp ⟨hsum, hEq⟩
              exact ⟨s, by rw [← hs k]; exact hzk, fun j => by rw [← hs j]; exact hge j⟩
            · rintro ⟨s, hzk, hfeas⟩
              let γ_s : Fin 4 → ℝ := fun m => c m + d m * s
              have ⟨hsum_s, hEq_s⟩ := (hRadonIff γ_s).mpr ⟨s, fun _ => rfl⟩
              exact ⟨lam₀, hlam₀_pos, (hFaceHullIff k q_star).mpr ⟨γ_s, hzk, hfeas, hsum_s, hEq_s⟩⟩
        obtain ⟨k₁, k₂, hk12, hHitIff⟩ := hActivePair
        have hVal : ∀ k : Fin 4,
            senc_rayHitZ2 (face k) p₀ v = if k = k₁ ∨ k = k₂ then 1 else 0 := by
          intro k
          by_cases hk : k = k₁ ∨ k = k₂
          · simp only [hk, ↓reduceIte]
            exact (hRayHit1 (face k) p₀ v).mpr ((hHitIff k).mpr hk)
          · simp only [hk, ↓reduceIte]
            exact (hRayHit0 (face k) p₀ v).mpr (fun hh => hk ((hHitIff k).mp hh))
        have h0 : senc_rayHitZ2 (w₁, w₂, w₃) p₀ v =
            if (0 : Fin 4) = k₁ ∨ (0 : Fin 4) = k₂ then 1 else 0 := hVal 0
        have h1 : senc_rayHitZ2 (w₀, w₂, w₃) p₀ v =
            if (1 : Fin 4) = k₁ ∨ (1 : Fin 4) = k₂ then 1 else 0 := hVal 1
        have h2 : senc_rayHitZ2 (w₀, w₁, w₃) p₀ v =
            if (2 : Fin 4) = k₁ ∨ (2 : Fin 4) = k₂ then 1 else 0 := hVal 2
        have h3 : senc_rayHitZ2 (w₀, w₁, w₂) p₀ v =
            if (3 : Fin 4) = k₁ ∨ (3 : Fin 4) = k₂ then 1 else 0 := hVal 3
        rw [h0, h1, h2, h3]
        fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hk12 | decide
      · have hMissFace : ∀ k : Fin 4, senc_rayHitZ2 (face k) p₀ v = 0 := by
          intro k
          rw [hRayHit0]
          rintro ⟨lam, hlam_pos, hInFace⟩
          have hSub : surfTriVerts (face k) ⊆ ({w₀, w₁, w₂, w₃} : Set R3) := by
            fin_cases k <;> {
              intro z hz
              dsimp only [face] at hz
              simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
              tauto
            }
          exact hHitTet ⟨lam, hlam_pos, convexHull_mono hSub hInFace⟩
        have h0 : senc_rayHitZ2 (w₁, w₂, w₃) p₀ v = 0 := hMissFace 0
        have h1 : senc_rayHitZ2 (w₀, w₂, w₃) p₀ v = 0 := hMissFace 1
        have h2 : senc_rayHitZ2 (w₀, w₁, w₃) p₀ v = 0 := hMissFace 2
        have h3 : senc_rayHitZ2 (w₀, w₁, w₂) p₀ v = 0 := hMissFace 3
        rw [h0, h1, h2, h3]; decide
    intro w₀ w₁ w₂ w₃ p₀ v F₀ F₁ F₂ F₃ hp₀ hv hFace hEdge
    dsimp only [F₀, F₁, F₂, F₃] at hFace ⊢
    have hHitPerm : ∀ a b c a' b' c' : R3,
        surfTriVerts (a, b, c) = surfTriVerts (a', b', c') →
        senc_rayHitZ2 (a, b, c) p₀ v = senc_rayHitZ2 (a', b', c') p₀ v := by
      intro a b c a' b' c' hEq
      unfold senc_rayHitZ2 surfTriHull
      rw [hEq]
    by_cases hNC3 : ¬ Collinear ℝ (surfTriVerts (w₀, w₁, w₂))
    · exact hCoreNonCol3 w₀ w₁ w₂ w₃ p₀ v hNC3 hp₀ hv hFace hEdge
    · by_cases hNC2 : ¬ Collinear ℝ (surfTriVerts (w₀, w₁, w₃))
      · have hSet4 : ({w₀, w₁, w₃, w₂} : Set R3) = {w₀, w₁, w₂, w₃} := by
          ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hFace' : ∀ F ∈ [(w₁, w₃, w₂), (w₀, w₃, w₂), (w₀, w₁, w₂), (w₀, w₁, w₃)],
            ¬ Collinear ℝ (surfTriVerts F) → det3Vec (F.2.1 - F.1) (F.2.2 - F.1) v ≠ 0 := by
          intro F hF hNCF
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
          rcases hF with rfl | rfl | rfl | rfl
          · have hV : surfTriVerts (w₁, w₂, w₃) = surfTriVerts (w₁, w₃, w₂) := by
              ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            have h0 := hFace (w₁, w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) (hV ▸ hNCF)
            intro hz; apply h0; simp [det3Vec] at hz ⊢; linarith
          · have hV : surfTriVerts (w₀, w₂, w₃) = surfTriVerts (w₀, w₃, w₂) := by
              ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            have h1 := hFace (w₀, w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) (hV ▸ hNCF)
            intro hz; apply h1; simp [det3Vec] at hz ⊢; linarith
          · exact hFace (w₀, w₁, w₂) (by simp only [List.mem_cons, true_or, or_true]) hNCF
          · exact hFace (w₀, w₁, w₃) (by simp only [List.mem_cons, true_or, or_true]) hNCF
        have hEdge' : ∀ e ∈ [(w₀, w₁), (w₀, w₃), (w₀, w₂), (w₁, w₃), (w₁, w₂), (w₃, w₂)],
            ∀ lam : ℝ, 0 < lam → p₀ + lam • v ∉ segment ℝ e.1 e.2 := by
          intro e he lam hlam
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hEdge (w₀, w₁) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
          · exact hEdge (w₀, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
          · exact hEdge (w₀, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
          · exact hEdge (w₁, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
          · exact hEdge (w₁, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
          · rw [segment_symm]
            exact hEdge (w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
        have hRes := hCoreNonCol3 w₀ w₁ w₃ w₂ p₀ v hNC2 (hSet4 ▸ hp₀) hv hFace' hEdge'
        have hp0 : senc_rayHitZ2 (w₁, w₂, w₃) p₀ v = senc_rayHitZ2 (w₁, w₃, w₂) p₀ v :=
          hHitPerm _ _ _ _ _ _ (by ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
        have hp1 : senc_rayHitZ2 (w₀, w₂, w₃) p₀ v = senc_rayHitZ2 (w₀, w₃, w₂) p₀ v :=
          hHitPerm _ _ _ _ _ _ (by ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
        rw [hp0, hp1]
        linear_combination hRes
      · by_cases hNC1 : ¬ Collinear ℝ (surfTriVerts (w₀, w₂, w₃))
        · have hNC1' : ¬ Collinear ℝ (surfTriVerts (w₀, w₃, w₂)) := by
            have hV : surfTriVerts (w₀, w₃, w₂) = surfTriVerts (w₀, w₂, w₃) := by
              ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            rwa [hV]
          have hSet4 : ({w₀, w₃, w₂, w₁} : Set R3) = {w₀, w₁, w₂, w₃} := by
            ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          have hFace' : ∀ F ∈ [(w₃, w₂, w₁), (w₀, w₂, w₁), (w₀, w₃, w₁), (w₀, w₃, w₂)],
              ¬ Collinear ℝ (surfTriVerts F) → det3Vec (F.2.1 - F.1) (F.2.2 - F.1) v ≠ 0 := by
            intro F hF hNCF
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
            rcases hF with rfl | rfl | rfl | rfl
            · have hV : surfTriVerts (w₁, w₂, w₃) = surfTriVerts (w₃, w₂, w₁) := by
                ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              have h0 := hFace (w₁, w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) (hV ▸ hNCF)
              intro hz; apply h0; simp [det3Vec] at hz ⊢; linarith
            · have hV : surfTriVerts (w₀, w₁, w₂) = surfTriVerts (w₀, w₂, w₁) := by
                ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              have h3 := hFace (w₀, w₁, w₂) (by simp only [List.mem_cons, true_or, or_true]) (hV ▸ hNCF)
              intro hz; apply h3; simp [det3Vec] at hz ⊢; linarith
            · have hV : surfTriVerts (w₀, w₁, w₃) = surfTriVerts (w₀, w₃, w₁) := by
                ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              have h2 := hFace (w₀, w₁, w₃) (by simp only [List.mem_cons, true_or, or_true]) (hV ▸ hNCF)
              intro hz; apply h2; simp [det3Vec] at hz ⊢; linarith
            · have hV : surfTriVerts (w₀, w₂, w₃) = surfTriVerts (w₀, w₃, w₂) := by
                ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              have h1 := hFace (w₀, w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) (hV ▸ hNCF)
              intro hz; apply h1; simp [det3Vec] at hz ⊢; linarith
          have hEdge' : ∀ e ∈ [(w₀, w₃), (w₀, w₂), (w₀, w₁), (w₃, w₂), (w₃, w₁), (w₂, w₁)],
              ∀ lam : ℝ, 0 < lam → p₀ + lam • v ∉ segment ℝ e.1 e.2 := by
            intro e he lam hlam
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hEdge (w₀, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
            · exact hEdge (w₀, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
            · exact hEdge (w₀, w₁) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
            · rw [segment_symm]
              exact hEdge (w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
            · rw [segment_symm]
              exact hEdge (w₁, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
            · rw [segment_symm]
              exact hEdge (w₁, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
          have hRes := hCoreNonCol3 w₀ w₃ w₂ w₁ p₀ v hNC1' (hSet4 ▸ hp₀) hv hFace' hEdge'
          have hp0 : senc_rayHitZ2 (w₁, w₂, w₃) p₀ v = senc_rayHitZ2 (w₃, w₂, w₁) p₀ v :=
            hHitPerm _ _ _ _ _ _ (by ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
          have hp1 : senc_rayHitZ2 (w₀, w₂, w₃) p₀ v = senc_rayHitZ2 (w₀, w₃, w₂) p₀ v :=
            hHitPerm _ _ _ _ _ _ (by ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
          have hp2 : senc_rayHitZ2 (w₀, w₁, w₃) p₀ v = senc_rayHitZ2 (w₀, w₃, w₁) p₀ v :=
            hHitPerm _ _ _ _ _ _ (by ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
          have hp3 : senc_rayHitZ2 (w₀, w₁, w₂) p₀ v = senc_rayHitZ2 (w₀, w₂, w₁) p₀ v :=
            hHitPerm _ _ _ _ _ _ (by ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
          rw [hp0, hp1, hp2, hp3]
          linear_combination hRes
        · by_cases hNC0 : ¬ Collinear ℝ (surfTriVerts (w₁, w₂, w₃))
          · have hNC0' : ¬ Collinear ℝ (surfTriVerts (w₃, w₁, w₂)) := by
              have hV : surfTriVerts (w₃, w₁, w₂) = surfTriVerts (w₁, w₂, w₃) := by
                ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              rwa [hV]
            have hSet4 : ({w₃, w₁, w₂, w₀} : Set R3) = {w₀, w₁, w₂, w₃} := by
              ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            have hFace' : ∀ F ∈ [(w₁, w₂, w₀), (w₃, w₂, w₀), (w₃, w₁, w₀), (w₃, w₁, w₂)],
                ¬ Collinear ℝ (surfTriVerts F) → det3Vec (F.2.1 - F.1) (F.2.2 - F.1) v ≠ 0 := by
              intro F hF hNCF
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
              rcases hF with rfl | rfl | rfl | rfl
              · have hV : surfTriVerts (w₀, w₁, w₂) = surfTriVerts (w₁, w₂, w₀) := by
                  ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
                have h3 := hFace (w₀, w₁, w₂) (by simp only [List.mem_cons, true_or, or_true]) (hV ▸ hNCF)
                intro hz; apply h3; simp [det3Vec] at hz ⊢; linarith
              · have hV : surfTriVerts (w₀, w₂, w₃) = surfTriVerts (w₃, w₂, w₀) := by
                  ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
                have h1 := hFace (w₀, w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) (hV ▸ hNCF)
                intro hz; apply h1; simp [det3Vec] at hz ⊢; linarith
              · have hV : surfTriVerts (w₀, w₁, w₃) = surfTriVerts (w₃, w₁, w₀) := by
                  ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
                have h2 := hFace (w₀, w₁, w₃) (by simp only [List.mem_cons, true_or, or_true]) (hV ▸ hNCF)
                intro hz; apply h2; simp [det3Vec] at hz ⊢; linarith
              · have hV : surfTriVerts (w₁, w₂, w₃) = surfTriVerts (w₃, w₁, w₂) := by
                  ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
                have h0 := hFace (w₁, w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) (hV ▸ hNCF)
                intro hz; apply h0; simp [det3Vec] at hz ⊢; linarith
            have hEdge' : ∀ e ∈ [(w₃, w₁), (w₃, w₂), (w₃, w₀), (w₁, w₂), (w₁, w₀), (w₂, w₀)],
                ∀ lam : ℝ, 0 < lam → p₀ + lam • v ∉ segment ℝ e.1 e.2 := by
              intro e he lam hlam
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl
              · rw [segment_symm]
                exact hEdge (w₁, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
              · rw [segment_symm]
                exact hEdge (w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
              · rw [segment_symm]
                exact hEdge (w₀, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
              · exact hEdge (w₁, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
              · rw [segment_symm]
                exact hEdge (w₀, w₁) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
              · rw [segment_symm]
                exact hEdge (w₀, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam hlam
            have hRes := hCoreNonCol3 w₃ w₁ w₂ w₀ p₀ v hNC0' (hSet4 ▸ hp₀) hv hFace' hEdge'
            have hp0 : senc_rayHitZ2 (w₁, w₂, w₃) p₀ v = senc_rayHitZ2 (w₃, w₁, w₂) p₀ v :=
              hHitPerm _ _ _ _ _ _ (by ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
            have hp1 : senc_rayHitZ2 (w₀, w₂, w₃) p₀ v = senc_rayHitZ2 (w₃, w₂, w₀) p₀ v :=
              hHitPerm _ _ _ _ _ _ (by ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
            have hp2 : senc_rayHitZ2 (w₀, w₁, w₃) p₀ v = senc_rayHitZ2 (w₃, w₁, w₀) p₀ v :=
              hHitPerm _ _ _ _ _ _ (by ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
            have hp3 : senc_rayHitZ2 (w₀, w₁, w₂) p₀ v = senc_rayHitZ2 (w₁, w₂, w₀) p₀ v :=
              hHitPerm _ _ _ _ _ _ (by ext; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
            rw [hp0, hp1, hp2, hp3]
            linear_combination hRes
          · have hC3 : Collinear ℝ (surfTriVerts (w₀, w₁, w₂)) := not_not.mp hNC3
            have hC2 : Collinear ℝ (surfTriVerts (w₀, w₁, w₃)) := not_not.mp hNC2
            have hC1 : Collinear ℝ (surfTriVerts (w₀, w₂, w₃)) := not_not.mp hNC1
            have hC0 : Collinear ℝ (surfTriVerts (w₁, w₂, w₃)) := not_not.mp hNC0
            have hz0 : senc_rayHitZ2 (w₁, w₂, w₃) p₀ v = 0 := by
              rw [hRayHit0]; rintro ⟨lam, hlam, hIn⟩
              rcases hColHullSubEdges _ hC0 hIn with (h1 | h2) | h3
              · exact hEdge (w₁, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam hlam h1
              · exact hEdge (w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam h2
              · rw [segment_symm] at h3
                exact hEdge (w₁, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam h3
            have hz1 : senc_rayHitZ2 (w₀, w₂, w₃) p₀ v = 0 := by
              rw [hRayHit0]; rintro ⟨lam, hlam, hIn⟩
              rcases hColHullSubEdges _ hC1 hIn with (h1 | h2) | h3
              · exact hEdge (w₀, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam hlam h1
              · exact hEdge (w₂, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam h2
              · rw [segment_symm] at h3
                exact hEdge (w₀, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam h3
            have hz2 : senc_rayHitZ2 (w₀, w₁, w₃) p₀ v = 0 := by
              rw [hRayHit0]; rintro ⟨lam, hlam, hIn⟩
              rcases hColHullSubEdges _ hC2 hIn with (h1 | h2) | h3
              · exact hEdge (w₀, w₁) (by simp only [List.mem_cons, true_or, or_true]) lam hlam h1
              · exact hEdge (w₁, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam h2
              · rw [segment_symm] at h3
                exact hEdge (w₀, w₃) (by simp only [List.mem_cons, true_or, or_true]) lam hlam h3
            have hz3 : senc_rayHitZ2 (w₀, w₁, w₂) p₀ v = 0 := by
              rw [hRayHit0]; rintro ⟨lam, hlam, hIn⟩
              rcases hColHullSubEdges _ hC3 hIn with (h1 | h2) | h3
              · exact hEdge (w₀, w₁) (by simp only [List.mem_cons, true_or, or_true]) lam hlam h1
              · exact hEdge (w₁, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam hlam h2
              · rw [segment_symm] at h3
                exact hEdge (w₀, w₂) (by simp only [List.mem_cons, true_or, or_true]) lam hlam h3
            rw [hz0, hz1, hz2, hz3]; decide
  · 
    have hNodupAppend : ∀ {α : Type} (l₁ l₂ : List α),
        l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup := by
      intro α l₁ l₂ h1 h2 hdisj
      induction l₁ with
      | nil => simpa using h2
      | cons a tl ih =>
        rw [List.nodup_cons] at h1
        rw [List.cons_append, List.nodup_cons, List.mem_append]
        refine ⟨fun hm => ?_, ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
        rcases hm with htl | hl2
        · exact h1.1 htl
        · exact hdisj a List.mem_cons_self hl2
    have hNodupFlatMap : ∀ {α β : Type} (l : List α) (f : α → List β),
        l.Nodup → (∀ x ∈ l, (f x).Nodup) →
        (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ f x, z ∉ f y) →
        (l.flatMap f).Nodup := by
      intro α β l f hl hfn hdisj
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hl
        rw [List.flatMap_cons]
        refine hNodupAppend (f a) (tl.flatMap f) (hfn a List.mem_cons_self)
          (ih hl.2 (fun x hx => hfn x (List.mem_cons_of_mem a hx))
            (fun x hx y hy hxy =>
              hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy))
          ?_
        intro z hz hm
        rw [List.mem_flatMap] at hm
        rcases hm with ⟨b, hb, hzb⟩
        have hab : a ≠ b := fun hEq => hl.1 (hEq ▸ hb)
        exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hab z hz hzb
    have hLexPosSmul : ∀ (x y a b : R3) (c : ℝ),
        0 < c → senc_lexLtR3 a b → y - x = c • (b - a) → senc_lexLtR3 x y := by
      intro x y a b c hc hab hxy
      have hc_coord : ∀ m : Fin 3, y m - x m = c * (b m - a m) := by
        intro m; simpa using congrArg (fun z : R3 => z m) hxy
      have h0 := hc_coord 0; have h1 := hc_coord 1; have h2 := hc_coord 2
      unfold senc_lexLtR3 at hab ⊢
      rcases hab with ha0 | ⟨he0, ha1 | ⟨he1, ha2⟩⟩
      · left; nlinarith
      · right; exact ⟨by nlinarith, Or.inl (by nlinarith)⟩
      · right; exact ⟨by nlinarith, Or.inr ⟨by nlinarith, by nlinarith⟩⟩
    have hTriDiamLe : ∀ (v₀ v₁ v₂ : R3) (B : ℝ),
        0 ≤ B → ‖v₁ - v₀‖ ≤ B → ‖v₂ - v₀‖ ≤ B → ‖v₂ - v₁‖ ≤ B →
        ∀ x ∈ surfTriHull (v₀, v₁, v₂), ∀ y ∈ surfTriHull (v₀, v₁, v₂), ‖x - y‖ ≤ B := by
      intro v₀ v₁ v₂ B hB h10 h20 h21 x hx y hy
      have hVertsIn : ∀ w ∈ surfTriVerts (v₀, v₁, v₂),
          surfTriVerts (v₀, v₁, v₂) ⊆ Metric.closedBall w B := by
        intro w hw z hz
        rw [Metric.mem_closedBall, dist_eq_norm]
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw hz
        rcases hw with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
        · rw [sub_self, norm_zero]; exact hB
        · exact h10
        · exact h20
        · rw [norm_sub_rev]; exact h10
        · rw [sub_self, norm_zero]; exact hB
        · exact h21
        · rw [norm_sub_rev]; exact h20
        · rw [norm_sub_rev]; exact h21
        · rw [sub_self, norm_zero]; exact hB
      have hx_to_verts : surfTriVerts (v₀, v₁, v₂) ⊆ Metric.closedBall x B := by
        intro w hw
        have hx_in : x ∈ Metric.closedBall w B :=
          convexHull_min (hVertsIn w hw) (convex_closedBall w B) hx
        rwa [Metric.mem_closedBall, dist_comm, ← Metric.mem_closedBall] at hx_in
      have hy_in : y ∈ Metric.closedBall x B :=
        convexHull_min hx_to_verts (convex_closedBall x B) hy
      rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy_in
    have hPairUniquePartner : ∀ {α : Type} (Q : α → Prop) (τ₁ τ₂ : α),
        τ₁ ≠ τ₂ → (∀ x, Q x ↔ (x = τ₁ ∨ x = τ₂)) →
        ∀ τ, Q τ → ∃! τ', Q τ' ∧ τ' ≠ τ := by
      intro α Q τ₁ τ₂ hne hiff τ hQ
      rcases (hiff τ).mp hQ with rfl | rfl
      · refine ⟨τ₂, ⟨(hiff τ₂).mpr (Or.inr rfl), hne.symm⟩, ?_⟩
        rintro τ' ⟨hQ', hne'⟩
        rcases (hiff τ').mp hQ' with rfl | rfl
        · exact absurd rfl hne'
        · rfl
      · refine ⟨τ₁, ⟨(hiff τ₁).mpr (Or.inl rfl), hne⟩, ?_⟩
        rintro τ' ⟨hQ', hne'⟩
        rcases (hiff τ').mp hQ' with rfl | rfl
        · rfl
        · exact absurd rfl hne'
    intro N t hN hNonCol hLex1 hLex2
    let subs := senc_barySubdivTri N t
    let u₀ := t.1
    let u₁ := t.2.1
    let u₂ := t.2.2
    let d₁ := u₁ - u₀
    let d₂ := u₂ - u₀
    let D := max (‖u₁ - u₀‖) (max (‖u₂ - u₀‖) (‖u₂ - u₁‖))
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hInvN_pos : 0 < 1 / (N : ℝ) := div_pos one_pos hN_pos
    let P : ℕ → ℕ → R3 := senc_baryGridPt N t
    have hP_eq : ∀ i j : ℕ, P i j = u₀ + ((i : ℝ) / (N : ℝ)) • d₁ + ((j : ℝ) / (N : ℝ)) • d₂ := by
      intro i j
      dsimp [P]; unfold senc_baryGridPt
      have h1 : (1 : ℝ) - ((i : ℝ) + (j : ℝ)) / (N : ℝ) =
          1 - (i : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) := by ring
      rw [h1]; dsimp [u₀, u₁, u₂, d₁, d₂]; module
    have hP_inj : ∀ i₁ j₁ i₂ j₂ : ℕ, P i₁ j₁ = P i₂ j₂ ↔ (i₁ = i₂ ∧ j₁ = j₂) := by
      intro i₁ j₁ i₂ j₂
      constructor
      · intro hEq
        rw [hP_eq, hP_eq] at hEq
        have hSub : ((i₁ : ℝ) / (N : ℝ)) • d₁ + ((j₁ : ℝ) / (N : ℝ)) • d₂ =
            ((i₂ : ℝ) / (N : ℝ)) • d₁ + ((j₂ : ℝ) / (N : ℝ)) • d₂ :=
          add_left_cancel (a := u₀) (by simpa only [add_assoc] using hEq)
        obtain ⟨hc1, hc2⟩ := hCoordUniq t hNonCol _ _ _ _ hSub
        have hi_r : (i₁ : ℝ) = (i₂ : ℝ) := by field_simp [hN_ne] at hc1; exact hc1
        have hj_r : (j₁ : ℝ) = (j₂ : ℝ) := by field_simp [hN_ne] at hc2; exact hc2
        exact ⟨Nat.cast_injective hi_r, Nat.cast_injective hj_r⟩
      · rintro ⟨rfl, rfl⟩; rfl
    let upTri : ℕ → ℕ → R3 × R3 × R3 := fun i j => (P i j, P (i + 1) j, P i (j + 1))
    let dnTri : ℕ → ℕ → R3 × R3 × R3 := fun i j => (P (i + 1) j, P i (j + 1), P (i + 1) (j + 1))
    have hUp_inj : ∀ i₁ j₁ i₂ j₂ : ℕ, upTri i₁ j₁ = upTri i₂ j₂ ↔ (i₁ = i₂ ∧ j₁ = j₂) := by
      intro i₁ j₁ i₂ j₂
      constructor
      · intro h; exact (hP_inj i₁ j₁ i₂ j₂).mp (congrArg Prod.fst h)
      · rintro ⟨rfl, rfl⟩; rfl
    have hDn_inj : ∀ i₁ j₁ i₂ j₂ : ℕ, dnTri i₁ j₁ = dnTri i₂ j₂ ↔ (i₁ = i₂ ∧ j₁ = j₂) := by
      intro i₁ j₁ i₂ j₂
      constructor
      · intro h
        obtain ⟨hi, hj⟩ := (hP_inj (i₁ + 1) j₁ (i₂ + 1) j₂).mp (congrArg Prod.fst h)
        exact ⟨by omega, hj⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have hUp_ne_Dn : ∀ i₁ j₁ i₂ j₂ : ℕ, upTri i₁ j₁ ≠ dnTri i₂ j₂ := by
      intro i₁ j₁ i₂ j₂ hEq
      have h1 := (hP_inj i₁ j₁ (i₂ + 1) j₂).mp (congrArg Prod.fst hEq)
      have h2 := (hP_inj (i₁ + 1) j₁ i₂ (j₂ + 1)).mp (congrArg (fun q => q.2.1) hEq)
      omega
    have hMemSubs : ∀ τ : R3 × R3 × R3,
        τ ∈ subs ↔
          (∃ i j : ℕ, i + j + 1 ≤ N ∧ τ = upTri i j) ∨
          (∃ i j : ℕ, i + j + 2 ≤ N ∧ τ = dnTri i j) := by
      intro τ
      dsimp [subs]; unfold senc_barySubdivTri
      simp only [List.mem_flatMap, List.mem_range]
      constructor
      · rintro ⟨i, hi, j, hj, hmem⟩
        split_ifs at hmem with h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · exact Or.inl ⟨i, j, by omega, rfl⟩
          · exact Or.inr ⟨i, j, h2, rfl⟩
        · simp only [List.mem_singleton] at hmem
          exact Or.inl ⟨i, j, by omega, hmem⟩
      · rintro (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
        · refine ⟨i, by omega, j, by omega, ?_⟩
          split_ifs <;> simp [upTri, P]
        · refine ⟨i, by omega, j, by omega, ?_⟩
          split_ifs; simp [dnTri, P]
    have hSubsNodup : subs.Nodup := by
      dsimp [subs]; unfold senc_barySubdivTri
      refine hNodupFlatMap (List.range N) _ List.nodup_range (fun i hi => ?_)
        (fun i₁ _ i₂ _ hne τ h1 h2 => ?_)
      · refine hNodupFlatMap (List.range (N - i)) _ List.nodup_range (fun j hj => ?_)
          (fun j₁ _ j₂ _ hjne τ h1 h2 => ?_)
        · split_ifs
          · rw [List.nodup_cons, List.mem_singleton]
            exact ⟨hUp_ne_Dn i j i j, List.nodup_singleton _⟩
          · exact List.nodup_singleton _
        · split_ifs at h1 h2 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          · rcases h1 with rfl | rfl <;> rcases h2 with hEq | hEq
            · exact hjne ((hUp_inj i j₁ i j₂).mp hEq).2
            · exact hUp_ne_Dn i j₁ i j₂ hEq
            · exact hUp_ne_Dn i j₂ i j₁ hEq.symm
            · exact hjne ((hDn_inj i j₁ i j₂).mp hEq).2
          · rcases h1 with rfl | rfl
            · exact hjne ((hUp_inj i j₁ i j₂).mp h2).2
            · exact hUp_ne_Dn i j₂ i j₁ h2.symm
          · rcases h2 with hEq | hEq
            · exact hjne ((hUp_inj i j₁ i j₂).mp (h1.symm.trans hEq)).2
            · exact hUp_ne_Dn i j₁ i j₂ (h1.symm.trans hEq)
          · exact hjne ((hUp_inj i j₁ i j₂).mp (h1.symm.trans h2)).2
      · rw [List.mem_flatMap] at h1 h2
        rcases h1 with ⟨j₁, _, hm1⟩
        rcases h2 with ⟨j₂, _, hm2⟩
        split_ifs at hm1 hm2 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
        · rcases hm1 with rfl | rfl <;> rcases hm2 with hEq | hEq
          · exact hne ((hUp_inj i₁ j₁ i₂ j₂).mp hEq).1
          · exact hUp_ne_Dn i₁ j₁ i₂ j₂ hEq
          · exact hUp_ne_Dn i₂ j₂ i₁ j₁ hEq.symm
          · exact hne ((hDn_inj i₁ j₁ i₂ j₂).mp hEq).1
        · rcases hm1 with rfl | rfl
          · exact hne ((hUp_inj i₁ j₁ i₂ j₂).mp hm2).1
          · exact hUp_ne_Dn i₂ j₂ i₁ j₁ hm2.symm
        · rcases hm2 with hEq | hEq
          · exact hne ((hUp_inj i₁ j₁ i₂ j₂).mp (hm1.symm.trans hEq)).1
          · exact hUp_ne_Dn i₁ j₁ i₂ j₂ (hm1.symm.trans hEq)
        · exact hne ((hUp_inj i₁ j₁ i₂ j₂).mp (hm1.symm.trans hm2)).1
    have hDiff_H : ∀ i j : ℕ, P (i + 1) j - P i j = (1 / (N : ℝ)) • (u₁ - u₀) := by
      intro i j
      rw [hP_eq, hP_eq, Nat.cast_add_one, add_div]
      dsimp [d₁, d₂]; module
    have hDiff_V : ∀ i j : ℕ, P i (j + 1) - P i j = (1 / (N : ℝ)) • (u₂ - u₀) := by
      intro i j
      rw [hP_eq, hP_eq, Nat.cast_add_one, add_div]
      dsimp [d₁, d₂]; module
    have hDiff_D : ∀ i j : ℕ, P i (j + 1) - P (i + 1) j = (1 / (N : ℝ)) • (u₂ - u₁) := by
      intro i j
      rw [hP_eq, hP_eq, Nat.cast_add_one, Nat.cast_add_one, add_div, add_div]
      dsimp [d₁, d₂]; module
    have hPtInHull : ∀ i j : ℕ, i + j ≤ N → P i j ∈ surfTriHull t := by
      intro i j hij
      rw [hP_eq, hTriHullIff]
      have hij_r : (i : ℝ) + (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hij
      refine ⟨(i : ℝ) / (N : ℝ), (j : ℝ) / (N : ℝ),
        div_nonneg (Nat.cast_nonneg i) (le_of_lt hN_pos),
        div_nonneg (Nat.cast_nonneg j) (le_of_lt hN_pos), ?_, rfl⟩
      rw [← add_div, div_le_one hN_pos]; exact hij_r
    have hSubCellProps : ∀ τ ∈ subs,
        senc_lexLtR3 τ.1 τ.2.1 ∧
        senc_lexLtR3 τ.2.1 τ.2.2 ∧
        ¬ Collinear ℝ (surfTriVerts τ) ∧
        surfTriHull τ ⊆ surfTriHull t ∧
        ∀ x ∈ surfTriHull τ, ∀ y ∈ surfTriHull τ, ‖x - y‖ ≤ D / (N : ℝ) := by
      intro τ hτ
      have hD_nn : 0 ≤ D := le_trans (norm_nonneg _) (le_max_left _ _)
      have hDN_nn : 0 ≤ D / (N : ℝ) := div_nonneg hD_nn (le_of_lt hN_pos)
      have h10_le : ‖(1 / (N : ℝ)) • (u₁ - u₀)‖ ≤ D / (N : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hInvN_pos), one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hN_pos)
      have h20_le : ‖(1 / (N : ℝ)) • (u₂ - u₀)‖ ≤ D / (N : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hInvN_pos), one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt hN_pos)
      have h21_le : ‖(1 / (N : ℝ)) • (u₂ - u₁)‖ ≤ D / (N : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hInvN_pos), one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt hN_pos)
      have hν : crossR3 d₁ d₂ ≠ 0 := fun h0 => hNonCol ((hColIffCross t).mpr h0)
      rcases (hMemSubs τ).mp hτ with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
      · refine ⟨hLexPosSmul _ _ u₀ u₁ _ hInvN_pos hLex1 (hDiff_H i j),
                hLexPosSmul _ _ u₁ u₂ _ hInvN_pos hLex2 (hDiff_D i j), ?_, ?_, ?_⟩
        · rw [hColIffCross]; dsimp [upTri]
          rw [hDiff_H i j, hDiff_V i j]
          have hCrScale : crossR3 ((1 / (N : ℝ)) • d₁) ((1 / (N : ℝ)) • d₂) =
              ((1 / (N : ℝ)) ^ 2) • crossR3 d₁ d₂ := by
            apply hR3Ext <;> { simp [crossR3, BraidClosure.mkR3]; ring }
          rw [hCrScale]
          exact smul_ne_zero (pow_ne_zero 2 (ne_of_gt hInvN_pos)) hν
        · refine convexHull_min ?_ (convex_convexHull ℝ (surfTriVerts t))
          intro z hz
          simp only [surfTriVerts, upTri, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact hPtInHull i j (by omega)
          · exact hPtInHull (i + 1) j (by omega)
          · exact hPtInHull i (j + 1) (by omega)
        · exact hTriDiamLe (P i j) (P (i + 1) j) (P i (j + 1)) (D / (N : ℝ)) hDN_nn
            (by rw [hDiff_H]; exact h10_le)
            (by rw [hDiff_V]; exact h20_le)
            (by rw [hDiff_D]; exact h21_le)
      · refine ⟨hLexPosSmul _ _ u₁ u₂ _ hInvN_pos hLex2 (hDiff_D i j),
                hLexPosSmul _ _ u₀ u₁ _ hInvN_pos hLex1 (hDiff_H i (j + 1)), ?_, ?_, ?_⟩
        · rw [hColIffCross]; dsimp [dnTri]
          rw [hDiff_D i j, hDiff_V (i + 1) j]
          have hCrScale : crossR3 ((1 / (N : ℝ)) • (u₂ - u₁)) ((1 / (N : ℝ)) • d₂) =
              (-((1 / (N : ℝ)) ^ 2)) • crossR3 d₁ d₂ := by
            dsimp [d₁, d₂]; apply hR3Ext <;> { simp [crossR3, BraidClosure.mkR3]; ring }
          rw [hCrScale]
          exact smul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt hInvN_pos))) hν
        · refine convexHull_min ?_ (convex_convexHull ℝ (surfTriVerts t))
          intro z hz
          simp only [surfTriVerts, dnTri, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact hPtInHull (i + 1) j (by omega)
          · exact hPtInHull i (j + 1) (by omega)
          · exact hPtInHull (i + 1) (j + 1) (by omega)
        · exact hTriDiamLe (P (i + 1) j) (P i (j + 1)) (P (i + 1) (j + 1)) (D / (N : ℝ)) hDN_nn
            (by rw [hDiff_D]; exact h21_le)
            (by rw [hDiff_V]; exact h20_le)
            (by rw [hDiff_H]; exact h10_le)
    let edgeH : ℕ → ℕ → R3 × R3 := fun i j => (P i j, P (i + 1) j)
    let edgeV : ℕ → ℕ → R3 × R3 := fun i j => (P i j, P i (j + 1))
    let edgeD : ℕ → ℕ → R3 × R3 := fun i j => (P (i + 1) j, P i (j + 1))
    have hEdgeH_inj : ∀ i₁ j₁ i₂ j₂, edgeH i₁ j₁ = edgeH i₂ j₂ ↔ (i₁ = i₂ ∧ j₁ = j₂) := by
      intro i₁ j₁ i₂ j₂
      exact ⟨fun h => (hP_inj _ _ _ _).mp (congrArg Prod.fst h), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    have hEdgeV_inj : ∀ i₁ j₁ i₂ j₂, edgeV i₁ j₁ = edgeV i₂ j₂ ↔ (i₁ = i₂ ∧ j₁ = j₂) := by
      intro i₁ j₁ i₂ j₂
      exact ⟨fun h => (hP_inj _ _ _ _).mp (congrArg Prod.fst h), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
    have hEdgeD_inj : ∀ i₁ j₁ i₂ j₂, edgeD i₁ j₁ = edgeD i₂ j₂ ↔ (i₁ = i₂ ∧ j₁ = j₂) := by
      intro i₁ j₁ i₂ j₂
      constructor
      · intro h
        have ⟨hi, hj⟩ := (hP_inj _ _ _ _).mp (congrArg Prod.fst h)
        exact ⟨by omega, hj⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have hHV_ne : ∀ i₁ j₁ i₂ j₂, edgeH i₁ j₁ ≠ edgeV i₂ j₂ := by
      intro i₁ j₁ i₂ j₂ h
      have h1 := (hP_inj _ _ _ _).mp (congrArg Prod.fst h)
      have h2 := (hP_inj _ _ _ _).mp (congrArg Prod.snd h)
      omega
    have hHD_ne : ∀ i₁ j₁ i₂ j₂, edgeH i₁ j₁ ≠ edgeD i₂ j₂ := by
      intro i₁ j₁ i₂ j₂ h
      have h1 := (hP_inj _ _ _ _).mp (congrArg Prod.fst h)
      have h2 := (hP_inj _ _ _ _).mp (congrArg Prod.snd h)
      omega
    have hVD_ne : ∀ i₁ j₁ i₂ j₂, edgeV i₁ j₁ ≠ edgeD i₂ j₂ := by
      intro i₁ j₁ i₂ j₂ h
      have h1 := (hP_inj _ _ _ _).mp (congrArg Prod.fst h)
      have h2 := (hP_inj _ _ _ _).mp (congrArg Prod.snd h)
      omega
    have hOwnerH : ∀ i j : ℕ, i + j + 1 ≤ N → ∀ τ,
        (τ ∈ subs ∧ edgeH i j ∈ senc_triLexEdges τ) ↔
          (τ = upTri i j ∨ (1 ≤ j ∧ τ = dnTri i (j - 1))) := by
      intro i j hij τ
      constructor
      · rintro ⟨hτ, he⟩
        rcases (hMemSubs τ).mp hτ with ⟨i', j', _, rfl⟩ | ⟨i', j', _, rfl⟩
        · simp only [senc_triLexEdges, upTri, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with h | h | h
          · obtain ⟨rfl, rfl⟩ := (hEdgeH_inj i j i' j').mp h; exact Or.inl rfl
          · exact absurd h (hHV_ne i j i' j')
          · exact absurd h (hHD_ne i j i' j')
        · simp only [senc_triLexEdges, dnTri, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with h | h | h
          · exact absurd h (hHD_ne i j i' j')
          · exact absurd h (hHV_ne i j (i' + 1) j')
          · obtain ⟨rfl, rfl⟩ := (hEdgeH_inj i j i' (j' + 1)).mp h
            exact Or.inr ⟨by omega, rfl⟩
      · rintro (rfl | ⟨hj1, rfl⟩)
        · exact ⟨(hMemSubs _).mpr (Or.inl ⟨i, j, hij, rfl⟩),
            by simp [senc_triLexEdges, upTri, edgeH]⟩
        · refine ⟨(hMemSubs _).mpr (Or.inr ⟨i, j - 1, by omega, rfl⟩), ?_⟩
          simp only [senc_triLexEdges, dnTri, edgeH, List.mem_cons]
          exact Or.inr (Or.inr (Or.inl (by rw [Nat.sub_add_cancel hj1])))
    have hOwnerV : ∀ i j : ℕ, i + j + 1 ≤ N → ∀ τ,
        (τ ∈ subs ∧ edgeV i j ∈ senc_triLexEdges τ) ↔
          (τ = upTri i j ∨ (1 ≤ i ∧ τ = dnTri (i - 1) j)) := by
      intro i j hij τ
      constructor
      · rintro ⟨hτ, he⟩
        rcases (hMemSubs τ).mp hτ with ⟨i', j', _, rfl⟩ | ⟨i', j', _, rfl⟩
        · simp only [senc_triLexEdges, upTri, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with h | h | h
          · exact absurd h.symm (hHV_ne i' j' i j)
          · obtain ⟨rfl, rfl⟩ := (hEdgeV_inj i j i' j').mp h; exact Or.inl rfl
          · exact absurd h (hVD_ne i j i' j')
        · simp only [senc_triLexEdges, dnTri, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with h | h | h
          · exact absurd h (hVD_ne i j i' j')
          · obtain ⟨rfl, rfl⟩ := (hEdgeV_inj i j (i' + 1) j').mp h
            exact Or.inr ⟨by omega, rfl⟩
          · exact absurd h.symm (hHV_ne i' (j' + 1) i j)
      · rintro (rfl | ⟨hi1, rfl⟩)
        · exact ⟨(hMemSubs _).mpr (Or.inl ⟨i, j, hij, rfl⟩),
            by simp [senc_triLexEdges, upTri, edgeV]⟩
        · refine ⟨(hMemSubs _).mpr (Or.inr ⟨i - 1, j, by omega, rfl⟩), ?_⟩
          simp only [senc_triLexEdges, dnTri, edgeV, List.mem_cons]
          exact Or.inr (Or.inl (by rw [Nat.sub_add_cancel hi1]))
    have hOwnerD : ∀ i j : ℕ, i + j + 1 ≤ N → ∀ τ,
        (τ ∈ subs ∧ edgeD i j ∈ senc_triLexEdges τ) ↔
          (τ = upTri i j ∨ (i + j + 2 ≤ N ∧ τ = dnTri i j)) := by
      intro i j hij τ
      constructor
      · rintro ⟨hτ, he⟩
        rcases (hMemSubs τ).mp hτ with ⟨i', j', _, rfl⟩ | ⟨i', j', hij', rfl⟩
        · simp only [senc_triLexEdges, upTri, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with h | h | h
          · exact absurd h.symm (hHD_ne i' j' i j)
          · exact absurd h.symm (hVD_ne i' j' i j)
          · obtain ⟨rfl, rfl⟩ := (hEdgeD_inj i j i' j').mp h; exact Or.inl rfl
        · simp only [senc_triLexEdges, dnTri, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with h | h | h
          · obtain ⟨rfl, rfl⟩ := (hEdgeD_inj i j i' j').mp h
            exact Or.inr ⟨hij', rfl⟩
          · exact absurd h.symm (hVD_ne (i' + 1) j' i j)
          · exact absurd h.symm (hHD_ne i' (j' + 1) i j)
      · rintro (rfl | ⟨hij2, rfl⟩)
        · exact ⟨(hMemSubs _).mpr (Or.inl ⟨i, j, hij, rfl⟩),
            by simp [senc_triLexEdges, upTri, edgeD]⟩
        · exact ⟨(hMemSubs _).mpr (Or.inr ⟨i, j, hij2, rfl⟩),
            by simp [senc_triLexEdges, dnTri, edgeD]⟩
    have hSubSegOpen : ∀ (a b : R3) (k : ℕ), k < N →
        let e₁ := (1 - (k : ℝ) / (N : ℝ)) • a + ((k : ℝ) / (N : ℝ)) • b
        let e₂ := (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) • a + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • b
        (1 / 2 : ℝ) • (e₁ + e₂) ∈ openSegment ℝ a b := by
      intro a b k hk e₁ e₂
      let θ : ℝ := (2 * (k : ℝ) + 1) / (2 * (N : ℝ))
      have hk_lt : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
      have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      refine ⟨1 - θ, θ, sub_pos.mpr hθ1, hθ0, sub_add_cancel 1 θ, ?_⟩
      have hc1 : 1 - θ = (1 / 2 : ℝ) *
          ((1 - (k : ℝ) / (N : ℝ)) + (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ))) := by
        dsimp [θ]; push_cast; field_simp [hN_ne]; ring
      have hc2 : θ = (1 / 2 : ℝ) * ((k : ℝ) / (N : ℝ) + ((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        dsimp [θ]; push_cast; field_simp [hN_ne]; ring
      dsimp [e₁, e₂]; rw [hc1, hc2]; module
    have hBdryH_eq : ∀ k : ℕ,
        P k 0 = (1 - (k : ℝ) / (N : ℝ)) • u₀ + ((k : ℝ) / (N : ℝ)) • u₁ := by
      intro k; rw [hP_eq]; simp [d₁]; module
    have hBdryV_eq : ∀ k : ℕ,
        P 0 k = (1 - (k : ℝ) / (N : ℝ)) • u₀ + ((k : ℝ) / (N : ℝ)) • u₂ := by
      intro k; rw [hP_eq]; simp [d₂]; module
    have hBdryD_eq : ∀ k : ℕ, k ≤ N →
        P (N - k) k = (1 - (k : ℝ) / (N : ℝ)) • u₁ + ((k : ℝ) / (N : ℝ)) • u₂ := by
      intro k hk
      rw [hP_eq, Nat.cast_sub hk]
      have hdiv : ((N : ℝ) - (k : ℝ)) / (N : ℝ) = 1 - (k : ℝ) / (N : ℝ) := by
        field_simp [hN_ne]
      rw [hdiv]; dsimp [d₁, d₂]; module
    refine ⟨hSubsNodup, hSubCellProps, ?_, ?_, ?_⟩
    · intro e₁ e₂ ⟨τ₀, hτ₀, he₀⟩
      have hClass :
          (∃ i j : ℕ, i + j + 1 ≤ N ∧ (e₁, e₂) = edgeH i j) ∨
          (∃ i j : ℕ, i + j + 1 ≤ N ∧ (e₁, e₂) = edgeV i j) ∨
          (∃ i j : ℕ, i + j + 1 ≤ N ∧ (e₁, e₂) = edgeD i j) := by
        rcases (hMemSubs τ₀).mp hτ₀ with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
        · simp only [senc_triLexEdges, upTri, List.mem_cons, List.not_mem_nil, or_false] at he₀
          rcases he₀ with h | h | h
          · exact Or.inl ⟨i, j, hij, h⟩
          · exact Or.inr (Or.inl ⟨i, j, hij, h⟩)
          · exact Or.inr (Or.inr ⟨i, j, hij, h⟩)
        · simp only [senc_triLexEdges, dnTri, List.mem_cons, List.not_mem_nil, or_false] at he₀
          rcases he₀ with h | h | h
          · exact Or.inr (Or.inr ⟨i, j, by omega, h⟩)
          · exact Or.inr (Or.inl ⟨i + 1, j, by omega, h⟩)
          · exact Or.inl ⟨i, j + 1, by omega, h⟩
      rcases hClass with ⟨i, j, hij, hEqE⟩ | ⟨i, j, hij, hEqE⟩ | ⟨i, j, hij, hEqE⟩
      · have he1 : e₁ = P i j := congrArg Prod.fst hEqE
        have he2 : e₂ = P (i + 1) j := congrArg Prod.snd hEqE
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · left
          refine ⟨⟨u₀, u₁, by simp [senc_triLexEdges, u₀, u₁], i, by omega,
            he1.trans (hBdryH_eq i), he2.trans (hBdryH_eq (i + 1)), ?_⟩, ?_⟩
          · rw [he1, he2, hBdryH_eq i, hBdryH_eq (i + 1)]
            exact hSubSegOpen u₀ u₁ i (by omega)
          · rw [hEqE]
            refine ⟨upTri i 0, (hOwnerH i 0 hij _).mpr (Or.inl rfl), fun τ hτ => ?_⟩
            rcases (hOwnerH i 0 hij τ).mp hτ with rfl | ⟨h1, _⟩
            · rfl
            · omega
        · right
          refine ⟨?_, ?_⟩
          · rw [he1, he2, hP_eq, hP_eq, Nat.cast_add_one]
            have hMid : (1 / 2 : ℝ) • ((u₀ + ((i : ℝ) / (N : ℝ)) • d₁ + ((j : ℝ) / (N : ℝ)) • d₂) +
                (u₀ + (((i : ℝ) + 1) / (N : ℝ)) • d₁ + ((j : ℝ) / (N : ℝ)) • d₂)) =
                u₀ + ((2 * (i : ℝ) + 1) / (2 * (N : ℝ))) • d₁ + ((j : ℝ) / (N : ℝ)) • d₂ := by
              have hc : (1 / 2 : ℝ) * ((i : ℝ) / (N : ℝ) + ((i : ℝ) + 1) / (N : ℝ)) =
                  (2 * (i : ℝ) + 1) / (2 * (N : ℝ)) := by field_simp [hN_ne]; ring
              calc (1 / 2 : ℝ) • ((u₀ + ((i : ℝ) / (N : ℝ)) • d₁ + ((j : ℝ) / (N : ℝ)) • d₂) +
                    (u₀ + (((i : ℝ) + 1) / (N : ℝ)) • d₁ + ((j : ℝ) / (N : ℝ)) • d₂))
                  = u₀ + ((1 / 2 : ℝ) * ((i : ℝ) / (N : ℝ) + ((i : ℝ) + 1) / (N : ℝ))) • d₁ +
                      ((j : ℝ) / (N : ℝ)) • d₂ := by module
                _ = u₀ + ((2 * (i : ℝ) + 1) / (2 * (N : ℝ))) • d₁ + ((j : ℝ) / (N : ℝ)) • d₂ := by
                    rw [hc]
            rw [hMid]
            refine (hTriOpenIff t hNonCol _ _).mpr ⟨?_, ?_, ?_⟩
            · exact div_pos (by positivity) (by linarith)
            · exact div_pos (Nat.cast_pos.mpr hj_pos) hN_pos
            · have hij_r : (i : ℝ) + (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hij
              have hsum : (2 * (i : ℝ) + 1) / (2 * (N : ℝ)) + (j : ℝ) / (N : ℝ) =
                  (2 * ((i : ℝ) + (j : ℝ)) + 1) / (2 * (N : ℝ)) := by field_simp [hN_ne]; ring
              rw [hsum, div_lt_one (by linarith)]; linarith
          · intro τ hτ heτ
            rw [hEqE] at heτ ⊢
            have hPair := hPairUniquePartner
              (fun q => q ∈ subs ∧ edgeH i j ∈ senc_triLexEdges q)
              (upTri i j) (dnTri i (j - 1)) (hUp_ne_Dn i j i (j - 1))
              (fun q => (hOwnerH i j hij q).trans
                ⟨fun h => h.imp_right And.right, fun h => h.imp_right (fun h2 => ⟨hj_pos, h2⟩)⟩)
              τ ⟨hτ, heτ⟩
            rcases hPair with ⟨τ', ⟨⟨h1, h2⟩, h3⟩, huniq⟩
            exact ⟨τ', ⟨h1, h3, h2⟩, fun σ ⟨hs1, hs3, hs2⟩ => huniq σ ⟨⟨hs1, hs2⟩, hs3⟩⟩
      · have he1 : e₁ = P i j := congrArg Prod.fst hEqE
        have he2 : e₂ = P i (j + 1) := congrArg Prod.snd hEqE
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · left
          refine ⟨⟨u₀, u₂, by simp [senc_triLexEdges, u₀, u₂], j, by omega,
            he1.trans (hBdryV_eq j), he2.trans (hBdryV_eq (j + 1)), ?_⟩, ?_⟩
          · rw [he1, he2, hBdryV_eq j, hBdryV_eq (j + 1)]
            exact hSubSegOpen u₀ u₂ j (by omega)
          · rw [hEqE]
            refine ⟨upTri 0 j, (hOwnerV 0 j hij _).mpr (Or.inl rfl), fun τ hτ => ?_⟩
            rcases (hOwnerV 0 j hij τ).mp hτ with rfl | ⟨h1, _⟩
            · rfl
            · omega
        · right
          refine ⟨?_, ?_⟩
          · rw [he1, he2, hP_eq, hP_eq, Nat.cast_add_one]
            have hMid : (1 / 2 : ℝ) • ((u₀ + ((i : ℝ) / (N : ℝ)) • d₁ + ((j : ℝ) / (N : ℝ)) • d₂) +
                (u₀ + ((i : ℝ) / (N : ℝ)) • d₁ + (((j : ℝ) + 1) / (N : ℝ)) • d₂)) =
                u₀ + ((i : ℝ) / (N : ℝ)) • d₁ + ((2 * (j : ℝ) + 1) / (2 * (N : ℝ))) • d₂ := by
              have hc : (1 / 2 : ℝ) * ((j : ℝ) / (N : ℝ) + ((j : ℝ) + 1) / (N : ℝ)) =
                  (2 * (j : ℝ) + 1) / (2 * (N : ℝ)) := by field_simp [hN_ne]; ring
              calc (1 / 2 : ℝ) • ((u₀ + ((i : ℝ) / (N : ℝ)) • d₁ + ((j : ℝ) / (N : ℝ)) • d₂) +
                    (u₀ + ((i : ℝ) / (N : ℝ)) • d₁ + (((j : ℝ) + 1) / (N : ℝ)) • d₂))
                  = u₀ + ((i : ℝ) / (N : ℝ)) • d₁ +
                      ((1 / 2 : ℝ) * ((j : ℝ) / (N : ℝ) + ((j : ℝ) + 1) / (N : ℝ))) • d₂ := by module
                _ = u₀ + ((i : ℝ) / (N : ℝ)) • d₁ + ((2 * (j : ℝ) + 1) / (2 * (N : ℝ))) • d₂ := by
                    rw [hc]
            rw [hMid]
            refine (hTriOpenIff t hNonCol _ _).mpr ⟨?_, ?_, ?_⟩
            · exact div_pos (Nat.cast_pos.mpr hi_pos) hN_pos
            · exact div_pos (by positivity) (by linarith)
            · have hij_r : (i : ℝ) + (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hij
              have hsum : (i : ℝ) / (N : ℝ) + (2 * (j : ℝ) + 1) / (2 * (N : ℝ)) =
                  (2 * ((i : ℝ) + (j : ℝ)) + 1) / (2 * (N : ℝ)) := by field_simp [hN_ne]; ring
              rw [hsum, div_lt_one (by linarith)]; linarith
          · intro τ hτ heτ
            rw [hEqE] at heτ ⊢
            have hPair := hPairUniquePartner
              (fun q => q ∈ subs ∧ edgeV i j ∈ senc_triLexEdges q)
              (upTri i j) (dnTri (i - 1) j) (hUp_ne_Dn i j (i - 1) j)
              (fun q => (hOwnerV i j hij q).trans
                ⟨fun h => h.imp_right And.right, fun h => h.imp_right (fun h2 => ⟨hi_pos, h2⟩)⟩)
              τ ⟨hτ, heτ⟩
            rcases hPair with ⟨τ', ⟨⟨h1, h2⟩, h3⟩, huniq⟩
            exact ⟨τ', ⟨h1, h3, h2⟩, fun σ ⟨hs1, hs3, hs2⟩ => huniq σ ⟨⟨hs1, hs2⟩, hs3⟩⟩
      · have he1 : e₁ = P (i + 1) j := congrArg Prod.fst hEqE
        have he2 : e₂ = P i (j + 1) := congrArg Prod.snd hEqE
        by_cases hij2 : i + j + 2 ≤ N
        · right
          refine ⟨?_, ?_⟩
          · rw [he1, he2, hP_eq, hP_eq, Nat.cast_add_one, Nat.cast_add_one]
            have hMid : (1 / 2 : ℝ) • ((u₀ + (((i : ℝ) + 1) / (N : ℝ)) • d₁ + ((j : ℝ) / (N : ℝ)) • d₂) +
                (u₀ + ((i : ℝ) / (N : ℝ)) • d₁ + (((j : ℝ) + 1) / (N : ℝ)) • d₂)) =
                u₀ + ((2 * (i : ℝ) + 1) / (2 * (N : ℝ))) • d₁ +
                  ((2 * (j : ℝ) + 1) / (2 * (N : ℝ))) • d₂ := by
              have hc1 : (1 / 2 : ℝ) * (((i : ℝ) + 1) / (N : ℝ) + (i : ℝ) / (N : ℝ)) =
                  (2 * (i : ℝ) + 1) / (2 * (N : ℝ)) := by field_simp [hN_ne]; ring
              have hc2 : (1 / 2 : ℝ) * ((j : ℝ) / (N : ℝ) + ((j : ℝ) + 1) / (N : ℝ)) =
                  (2 * (j : ℝ) + 1) / (2 * (N : ℝ)) := by field_simp [hN_ne]; ring
              calc (1 / 2 : ℝ) • ((u₀ + (((i : ℝ) + 1) / (N : ℝ)) • d₁ + ((j : ℝ) / (N : ℝ)) • d₂) +
                    (u₀ + ((i : ℝ) / (N : ℝ)) • d₁ + (((j : ℝ) + 1) / (N : ℝ)) • d₂))
                  = u₀ + ((1 / 2 : ℝ) * (((i : ℝ) + 1) / (N : ℝ) + (i : ℝ) / (N : ℝ))) • d₁ +
                      ((1 / 2 : ℝ) * ((j : ℝ) / (N : ℝ) + ((j : ℝ) + 1) / (N : ℝ))) • d₂ := by module
                _ = u₀ + ((2 * (i : ℝ) + 1) / (2 * (N : ℝ))) • d₁ +
                      ((2 * (j : ℝ) + 1) / (2 * (N : ℝ))) • d₂ := by rw [hc1, hc2]
            rw [hMid]
            refine (hTriOpenIff t hNonCol _ _).mpr ⟨?_, ?_, ?_⟩
            · exact div_pos (by positivity) (by linarith)
            · exact div_pos (by positivity) (by linarith)
            · have hij_r : (i : ℝ) + (j : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hij2
              have hsum : (2 * (i : ℝ) + 1) / (2 * (N : ℝ)) + (2 * (j : ℝ) + 1) / (2 * (N : ℝ)) =
                  (2 * ((i : ℝ) + (j : ℝ) + 1)) / (2 * (N : ℝ)) := by field_simp [hN_ne]; ring
              rw [hsum, div_lt_one (by linarith)]; linarith
          · intro τ hτ heτ
            rw [hEqE] at heτ ⊢
            have hPair := hPairUniquePartner
              (fun q => q ∈ subs ∧ edgeD i j ∈ senc_triLexEdges q)
              (upTri i j) (dnTri i j) (hUp_ne_Dn i j i j)
              (fun q => (hOwnerD i j hij q).trans
                ⟨fun h => h.imp_right And.right, fun h => h.imp_right (fun h2 => ⟨hij2, h2⟩)⟩)
              τ ⟨hτ, heτ⟩
            rcases hPair with ⟨τ', ⟨⟨h1, h2⟩, h3⟩, huniq⟩
            exact ⟨τ', ⟨h1, h3, h2⟩, fun σ ⟨hs1, hs3, hs2⟩ => huniq σ ⟨⟨hs1, hs2⟩, hs3⟩⟩
        · left
          have hi_eq : i + 1 = N - j := by omega
          have hi_eq2 : i = N - (j + 1) := by omega
          have he1_bdry : e₁ = (1 - (j : ℝ) / (N : ℝ)) • u₁ + ((j : ℝ) / (N : ℝ)) • u₂ := by
            rw [he1, hi_eq]; exact hBdryD_eq j (by omega)
          have he2_bdry : e₂ = (1 - ((j + 1 : ℕ) : ℝ) / (N : ℝ)) • u₁ +
              (((j + 1 : ℕ) : ℝ) / (N : ℝ)) • u₂ := by
            rw [he2, hi_eq2]; exact hBdryD_eq (j + 1) (by omega)
          refine ⟨⟨u₁, u₂, by simp [senc_triLexEdges, u₁, u₂], j, by omega,
            he1_bdry, he2_bdry, ?_⟩, ?_⟩
          · rw [he1_bdry, he2_bdry]
            exact hSubSegOpen u₁ u₂ j (by omega)
          · rw [hEqE]
            refine ⟨upTri i j, (hOwnerD i j hij _).mpr (Or.inl rfl), fun τ hτ => ?_⟩
            rcases (hOwnerD i j hij τ).mp hτ with rfl | ⟨h2, _⟩
            · rfl
            · exact absurd h2 hij2
    · intro a b hab k hk e₁ e₂
      simp only [senc_triLexEdges, List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with h | h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have hPairEq : (e₁, e₂) = edgeH k 0 := by
          dsimp [e₁, e₂, edgeH, u₀, u₁]
          rw [hBdryH_eq k, hBdryH_eq (k + 1)]
        rw [hPairEq]
        refine ⟨upTri k 0, (hOwnerH k 0 (by omega) _).mpr (Or.inl rfl), fun τ hτ => ?_⟩
        rcases (hOwnerH k 0 (by omega) τ).mp hτ with rfl | ⟨h1, _⟩
        · rfl
        · omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have hPairEq : (e₁, e₂) = edgeV 0 k := by
          dsimp [e₁, e₂, edgeV, u₀, u₂]
          rw [hBdryV_eq k, hBdryV_eq (k + 1)]
        rw [hPairEq]
        refine ⟨upTri 0 k, (hOwnerV 0 k (by omega) _).mpr (Or.inl rfl), fun τ hτ => ?_⟩
        rcases (hOwnerV 0 k (by omega) τ).mp hτ with rfl | ⟨h1, _⟩
        · rfl
        · omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have hPairEq : (e₁, e₂) = edgeD (N - 1 - k) k := by
          dsimp [e₁, e₂, edgeD, u₁, u₂]
          have h1 : N - 1 - k + 1 = N - k := by omega
          have h2 : N - 1 - k = N - (k + 1) := by omega
          rw [h1, h2, hBdryD_eq k (by omega), hBdryD_eq (k + 1) (by omega)]
        rw [hPairEq]
        have hij : (N - 1 - k) + k + 1 ≤ N := by omega
        refine ⟨upTri (N - 1 - k) k, (hOwnerD _ _ hij _).mpr (Or.inl rfl), fun τ hτ => ?_⟩
        rcases (hOwnerD _ _ hij τ).mp hτ with rfl | ⟨h2, _⟩
        · rfl
        · omega
    · intro p₀ v hDv hNoEdges
      have hUpHullXY : ∀ (i j : ℕ) (X Y : ℝ), i + j + 1 ≤ N →
          (u₀ + (X / (N : ℝ)) • d₁ + (Y / (N : ℝ)) • d₂ ∈ surfTriHull (upTri i j) ↔
            ((i : ℝ) ≤ X ∧ (j : ℝ) ≤ Y ∧ X + Y ≤ (i : ℝ) + (j : ℝ) + 1)) := by
        intro i j X Y hij
        rw [hTriHullIff]
        dsimp only [upTri]
        rw [hDiff_H i j, hDiff_V i j]
        constructor
        · rintro ⟨c₁, c₂, hc₁, hc₂, hcs, hEq⟩
          have hRhs : P i j + c₁ • (1 / (N : ℝ)) • d₁ + c₂ • (1 / (N : ℝ)) • d₂ =
              u₀ + (((i : ℝ) + c₁) / (N : ℝ)) • d₁ + (((j : ℝ) + c₂) / (N : ℝ)) • d₂ := by
            rw [hP_eq, add_div, add_div]; dsimp [d₁, d₂]; module
          rw [hRhs] at hEq
          have hSub := add_left_cancel (a := u₀) (by simpa only [add_assoc] using hEq)
          obtain ⟨hx, hy⟩ := hCoordUniq t hNonCol _ _ _ _ hSub
          have hx' : X = (i : ℝ) + c₁ := by field_simp [hN_ne] at hx; exact hx
          have hy' : Y = (j : ℝ) + c₂ := by field_simp [hN_ne] at hy; exact hy
          exact ⟨by linarith, by linarith, by linarith⟩
        · rintro ⟨hXi, hYj, hXY⟩
          refine ⟨X - (i : ℝ), Y - (j : ℝ), by linarith, by linarith, by linarith, ?_⟩
          rw [hP_eq]
          have hx : (i : ℝ) / (N : ℝ) + (X - (i : ℝ)) * (1 / (N : ℝ)) = X / (N : ℝ) := by
            field_simp [hN_ne]; ring
          have hy : (j : ℝ) / (N : ℝ) + (Y - (j : ℝ)) * (1 / (N : ℝ)) = Y / (N : ℝ) := by
            field_simp [hN_ne]; ring
          calc u₀ + (X / (N : ℝ)) • d₁ + (Y / (N : ℝ)) • d₂
              = u₀ + ((i : ℝ) / (N : ℝ) + (X - (i : ℝ)) * (1 / (N : ℝ))) • d₁ +
                  ((j : ℝ) / (N : ℝ) + (Y - (j : ℝ)) * (1 / (N : ℝ))) • d₂ := by rw [hx, hy]
            _ = u₀ + ((i : ℝ) / (N : ℝ)) • d₁ + ((j : ℝ) / (N : ℝ)) • d₂ +
                  (X - (i : ℝ)) • (1 / (N : ℝ)) • d₁ + (Y - (j : ℝ)) • (1 / (N : ℝ)) • d₂ := by
                    dsimp [d₁, d₂]; module
      have hUpOpenXY : ∀ (i j : ℕ) (X Y : ℝ), i + j + 1 ≤ N →
          u₀ + (X / (N : ℝ)) • d₁ + (Y / (N : ℝ)) • d₂ ∈ surfTriOpen (upTri i j) →
            ((i : ℝ) < X ∧ X < (i : ℝ) + 1 ∧ (j : ℝ) < Y ∧ Y < (j : ℝ) + 1 ∧
              X + Y < (i : ℝ) + (j : ℝ) + 1) := by
        intro i j X Y hij hOpen
        have hNC_up : ¬ Collinear ℝ (surfTriVerts (upTri i j)) :=
          (hSubCellProps (upTri i j) ((hMemSubs _).mpr (Or.inl ⟨i, j, hij, rfl⟩))).2.2.1
        have hEq : u₀ + (X / (N : ℝ)) • d₁ + (Y / (N : ℝ)) • d₂ =
            (upTri i j).1 + (X - (i : ℝ)) • ((upTri i j).2.1 - (upTri i j).1) +
              (Y - (j : ℝ)) • ((upTri i j).2.2 - (upTri i j).1) := by
          dsimp [upTri]; rw [hDiff_H i j, hDiff_V i j, hP_eq]
          have hx : X / (N : ℝ) = (i : ℝ) / (N : ℝ) + (X - (i : ℝ)) * (1 / (N : ℝ)) := by
            field_simp [hN_ne]; ring
          have hy : Y / (N : ℝ) = (j : ℝ) / (N : ℝ) + (Y - (j : ℝ)) * (1 / (N : ℝ)) := by
            field_simp [hN_ne]; ring
          rw [hx, hy]; dsimp [d₁, d₂]; module
        rw [hEq] at hOpen
        obtain ⟨h1, h2, h3⟩ := (hTriOpenIff (upTri i j) hNC_up _ _).mp hOpen
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have hDnHullXY : ∀ (i j : ℕ) (X Y : ℝ), i + j + 2 ≤ N →
          (X ≤ (i : ℝ) + 1 ∧ Y ≤ (j : ℝ) + 1 ∧ (i : ℝ) + (j : ℝ) + 1 ≤ X + Y) →
          u₀ + (X / (N : ℝ)) • d₁ + (Y / (N : ℝ)) • d₂ ∈ surfTriHull (dnTri i j) := by
        intro i j X Y _ ⟨hXi, hYj, hXY⟩
        rw [hTriHullIff]; dsimp only [dnTri]
        rw [hDiff_D i j, hDiff_V (i + 1) j]
        refine ⟨(i : ℝ) + 1 - X, X + Y - ((i : ℝ) + (j : ℝ) + 1),
          by linarith, by linarith, by linarith, ?_⟩
        rw [hP_eq, Nat.cast_add_one]
        have hx : X / (N : ℝ) = ((i : ℝ) + 1) / (N : ℝ) - ((i : ℝ) + 1 - X) * (1 / (N : ℝ)) := by
          field_simp [hN_ne]; ring
        have hy : Y / (N : ℝ) = (j : ℝ) / (N : ℝ) +
            ((i : ℝ) + 1 - X + (X + Y - ((i : ℝ) + (j : ℝ) + 1))) * (1 / (N : ℝ)) := by
          field_simp [hN_ne]; ring
        rw [hx, hy]; dsimp [d₁, d₂]; module
      have hDnOpenXY : ∀ (i j : ℕ) (X Y : ℝ), i + j + 2 ≤ N →
          u₀ + (X / (N : ℝ)) • d₁ + (Y / (N : ℝ)) • d₂ ∈ surfTriOpen (dnTri i j) →
            ((i : ℝ) < X ∧ X < (i : ℝ) + 1 ∧ (j : ℝ) < Y ∧ Y < (j : ℝ) + 1 ∧
              (i : ℝ) + (j : ℝ) + 1 < X + Y) := by
        intro i j X Y hij hOpen
        have hNC_dn : ¬ Collinear ℝ (surfTriVerts (dnTri i j)) :=
          (hSubCellProps (dnTri i j) ((hMemSubs _).mpr (Or.inr ⟨i, j, hij, rfl⟩))).2.2.1
        have hEq : u₀ + (X / (N : ℝ)) • d₁ + (Y / (N : ℝ)) • d₂ =
            (dnTri i j).1 + ((i : ℝ) + 1 - X) • ((dnTri i j).2.1 - (dnTri i j).1) +
              (X + Y - ((i : ℝ) + (j : ℝ) + 1)) • ((dnTri i j).2.2 - (dnTri i j).1) := by
          dsimp [dnTri]; rw [hDiff_D i j, hDiff_V (i + 1) j, hP_eq, Nat.cast_add_one]
          have hx : X / (N : ℝ) = ((i : ℝ) + 1) / (N : ℝ) - ((i : ℝ) + 1 - X) * (1 / (N : ℝ)) := by
            field_simp [hN_ne]; ring
          have hy : Y / (N : ℝ) = (j : ℝ) / (N : ℝ) +
              ((i : ℝ) + 1 - X + (X + Y - ((i : ℝ) + (j : ℝ) + 1))) * (1 / (N : ℝ)) := by
            field_simp [hN_ne]; ring
          rw [hx, hy]; dsimp [d₁, d₂]; module
        rw [hEq] at hOpen
        obtain ⟨h1, h2, h3⟩ := (hTriOpenIff (dnTri i j) hNC_dn _ _).mp hOpen
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have hCoverHull : ∀ x ∈ surfTriHull t, ∃ τ ∈ subs, x ∈ surfTriHull τ := by
        intro x hx
        obtain ⟨b₁, b₂, hb₁, hb₂, hbs, rfl⟩ := (hTriHullIff t x).mp hx
        let X := (N : ℝ) * b₁
        let Y := (N : ℝ) * b₂
        have hPtEq : t.1 + b₁ • (t.2.1 - t.1) + b₂ • (t.2.2 - t.1) =
            u₀ + (X / (N : ℝ)) • d₁ + (Y / (N : ℝ)) • d₂ := by
          dsimp [X, Y, u₀, d₁, d₂]
          rw [mul_div_cancel_left₀ _ hN_ne, mul_div_cancel_left₀ _ hN_ne]
        rw [hPtEq]
        have hX0 : 0 ≤ X := mul_nonneg (le_of_lt hN_pos) hb₁
        have hY0 : 0 ≤ Y := mul_nonneg (le_of_lt hN_pos) hb₂
        have hXYN : X + Y ≤ (N : ℝ) := by dsimp [X, Y]; nlinarith
        by_cases hXN : X = (N : ℝ)
        · have hY_zero : Y = 0 := by linarith
          refine ⟨upTri (N - 1) 0, (hMemSubs _).mpr (Or.inl ⟨N - 1, 0, by omega, rfl⟩), ?_⟩
          rw [hUpHullXY (N - 1) 0 X Y (by omega), Nat.cast_sub hN, Nat.cast_one, Nat.cast_zero]
          exact ⟨by linarith, by linarith, by linarith⟩
        · have hX_lt_N : X < (N : ℝ) := lt_of_le_of_ne (by linarith) hXN
          let i : ℕ := (Int.floor X).toNat
          have hflX_nn : 0 ≤ Int.floor X := Int.floor_nonneg.mpr hX0
          have hi_cast : (i : ℝ) = (Int.floor X : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hflX_nn
          have hi_le : (i : ℝ) ≤ X := by rw [hi_cast]; exact Int.floor_le X
          have hX_lt_i1 : X < (i : ℝ) + 1 := by rw [hi_cast]; exact Int.lt_floor_add_one X
          have hi_lt_N_r : (i : ℝ) < (N : ℝ) := lt_of_le_of_lt hi_le hX_lt_N
          have hi_lt_N : i < N := Nat.cast_lt.mp hi_lt_N_r
          have hY_le_Ni : Y ≤ (N : ℝ) - (i : ℝ) := by linarith
          by_cases hYNi : Y = (N : ℝ) - (i : ℝ)
          · have hX_eq_i : X = (i : ℝ) := by linarith
            refine ⟨upTri i (N - i - 1),
              (hMemSubs _).mpr (Or.inl ⟨i, N - i - 1, by omega, rfl⟩), ?_⟩
            rw [hUpHullXY i (N - i - 1) X Y (by omega)]
            have hNi_cast : ((N - i - 1 : ℕ) : ℝ) = (N : ℝ) - (i : ℝ) - 1 := by
              have h1 : N - i - 1 + i + 1 = N := by omega
              have h1_r : ((N - i - 1 : ℕ) : ℝ) + (i : ℝ) + 1 = (N : ℝ) := by exact_mod_cast h1
              linarith
            rw [hNi_cast]
            exact ⟨by linarith, by linarith, by linarith⟩
          · have hY_lt_Ni : Y < (N : ℝ) - (i : ℝ) := lt_of_le_of_ne hY_le_Ni hYNi
            let j : ℕ := (Int.floor Y).toNat
            have hflY_nn : 0 ≤ Int.floor Y := Int.floor_nonneg.mpr hY0
            have hj_cast : (j : ℝ) = (Int.floor Y : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg hflY_nn
            have hj_le : (j : ℝ) ≤ Y := by rw [hj_cast]; exact Int.floor_le Y
            have hY_lt_j1 : Y < (j : ℝ) + 1 := by rw [hj_cast]; exact Int.lt_floor_add_one Y
            have hij_lt_N_r : ((i + j : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith
            have hij_lt_N : i + j < N := Nat.cast_lt.mp hij_lt_N_r
            by_cases hDiag : X + Y ≤ (i : ℝ) + (j : ℝ) + 1
            · refine ⟨upTri i j, (hMemSubs _).mpr (Or.inl ⟨i, j, by omega, rfl⟩), ?_⟩
              exact (hUpHullXY i j X Y (by omega)).mpr ⟨hi_le, hj_le, hDiag⟩
            · have hij1_lt_N_r : ((i + j + 1 : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith
              have hij1_lt_N : i + j + 1 < N := Nat.cast_lt.mp hij1_lt_N_r
              refine ⟨dnTri i j, (hMemSubs _).mpr (Or.inr ⟨i, j, by omega, rfl⟩), ?_⟩
              exact hDnHullXY i j X Y (by omega) ⟨by linarith, by linarith, by linarith⟩
      have hOpenDisj : ∀ τ₁ ∈ subs, ∀ τ₂ ∈ subs, ∀ x : R3,
          x ∈ surfTriOpen τ₁ → x ∈ surfTriOpen τ₂ → τ₁ = τ₂ := by
        intro τ₁ hτ₁ τ₂ hτ₂ x hx1 hx2
        have hx_t : x ∈ surfTriHull t := (hSubCellProps τ₁ hτ₁).2.2.2.1 hx1.1
        obtain ⟨b₁, b₂, _, _, _, rfl⟩ := (hTriHullIff t x).mp hx_t
        let X := (N : ℝ) * b₁
        let Y := (N : ℝ) * b₂
        have hPtEq : t.1 + b₁ • (t.2.1 - t.1) + b₂ • (t.2.2 - t.1) =
            u₀ + (X / (N : ℝ)) • d₁ + (Y / (N : ℝ)) • d₂ := by
          dsimp [X, Y, u₀, d₁, d₂]
          rw [mul_div_cancel_left₀ _ hN_ne, mul_div_cancel_left₀ _ hN_ne]
        rw [hPtEq] at hx1 hx2
        have hPinNat : ∀ a b : ℕ, (a : ℝ) < X → X < (b : ℝ) + 1 →
            (b : ℝ) < X → X < (a : ℝ) + 1 → a = b := by
          intro a b ha1 hb2 hb1 ha2
          have hab1_r : (a : ℝ) < ((b + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hba1_r : (b : ℝ) < ((a + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hab1 : a < b + 1 := Nat.cast_lt.mp hab1_r
          have hba1 : b < a + 1 := Nat.cast_lt.mp hba1_r
          omega
        have hPinNatY : ∀ a b : ℕ, (a : ℝ) < Y → Y < (b : ℝ) + 1 →
            (b : ℝ) < Y → Y < (a : ℝ) + 1 → a = b := by
          intro a b ha1 hb2 hb1 ha2
          have hab1_r : (a : ℝ) < ((b + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hba1_r : (b : ℝ) < ((a + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hab1 : a < b + 1 := Nat.cast_lt.mp hab1_r
          have hba1 : b < a + 1 := Nat.cast_lt.mp hba1_r
          omega
        rcases (hMemSubs τ₁).mp hτ₁ with ⟨i₁, j₁, hij₁, rfl⟩ | ⟨i₁, j₁, hij₁, rfl⟩ <;>
          rcases (hMemSubs τ₂).mp hτ₂ with ⟨i₂, j₂, hij₂, rfl⟩ | ⟨i₂, j₂, hij₂, rfl⟩
        · obtain ⟨a1, a2, a3, a4, _⟩ := hUpOpenXY i₁ j₁ X Y hij₁ hx1
          obtain ⟨b1, b2, b3, b4, _⟩ := hUpOpenXY i₂ j₂ X Y hij₂ hx2
          rw [hPinNat i₁ i₂ a1 b2 b1 a2, hPinNatY j₁ j₂ a3 b4 b3 a4]
        · obtain ⟨a1, a2, a3, a4, a5⟩ := hUpOpenXY i₁ j₁ X Y hij₁ hx1
          obtain ⟨b1, b2, b3, b4, b5⟩ := hDnOpenXY i₂ j₂ X Y hij₂ hx2
          have hi := hPinNat i₁ i₂ a1 b2 b1 a2
          have hj := hPinNatY j₁ j₂ a3 b4 b3 a4
          subst hi; subst hj; exfalso; linarith
        · obtain ⟨a1, a2, a3, a4, a5⟩ := hDnOpenXY i₁ j₁ X Y hij₁ hx1
          obtain ⟨b1, b2, b3, b4, b5⟩ := hUpOpenXY i₂ j₂ X Y hij₂ hx2
          have hi := hPinNat i₁ i₂ a1 b2 b1 a2
          have hj := hPinNatY j₁ j₂ a3 b4 b3 a4
          subst hi; subst hj; exfalso; linarith
        · obtain ⟨a1, a2, a3, a4, _⟩ := hDnOpenXY i₁ j₁ X Y hij₁ hx1
          obtain ⟨b1, b2, b3, b4, _⟩ := hDnOpenXY i₂ j₂ X Y hij₂ hx2
          rw [hPinNat i₁ i₂ a1 b2 b1 a2, hPinNatY j₁ j₂ a3 b4 b3 a4]
      have hLamUniqT : ∀ lam₁ lam₂ : ℝ,
          p₀ + lam₁ • v ∈ surfTriHull t → p₀ + lam₂ • v ∈ surfTriHull t → lam₁ = lam₂ := by
        intro lam₁ lam₂ h1 h2
        obtain ⟨a₁, b₁, _, _, _, heq1⟩ := (hTriHullIff t _).mp h1
        obtain ⟨a₂, b₂, _, _, _, heq2⟩ := (hTriHullIff t _).mp h2
        have hDiff : (lam₁ - lam₂) • v = (a₁ - a₂) • d₁ + (b₁ - b₂) • d₂ := by
          apply add_left_cancel (a := p₀ + lam₂ • v)
          calc (p₀ + lam₂ • v) + (lam₁ - lam₂) • v = p₀ + lam₁ • v := by module
            _ = t.1 + a₁ • d₁ + b₁ • d₂ := heq1
            _ = (t.1 + a₂ • d₁ + b₂ • d₂) + ((a₁ - a₂) • d₁ + (b₁ - b₂) • d₂) := by module
            _ = (p₀ + lam₂ • v) + ((a₁ - a₂) • d₁ + (b₁ - b₂) • d₂) := by rw [← heq2]
        have hDet := congrArg (det3Vec d₁ d₂) hDiff
        have hL : det3Vec d₁ d₂ ((lam₁ - lam₂) • v) = (lam₁ - lam₂) * det3Vec d₁ d₂ v := by
          simp [det3Vec]; ring
        have hR : det3Vec d₁ d₂ ((a₁ - a₂) • d₁ + (b₁ - b₂) • d₂) = 0 := by
          simp [det3Vec]; ring
        rw [hL, hR] at hDet
        linarith [(mul_eq_zero.mp hDet).resolve_right hDv]
      by_cases hHitT : ∃ lam₀ : ℝ, 0 < lam₀ ∧ p₀ + lam₀ • v ∈ surfTriHull t
      · have hRhs : senc_rayHitZ2 t p₀ v = 1 := (hRayHit1 t p₀ v).mpr hHitT
        rcases hHitT with ⟨lam₀, hlam₀_pos, hInT₀⟩
        let q_star := p₀ + lam₀ • v
        obtain ⟨τ₀, hτ₀_mem, hq_in_τ₀⟩ := hCoverHull q_star hInT₀
        have hq_open_τ₀ : q_star ∈ surfTriOpen τ₀ :=
          ⟨hq_in_τ₀, hNoEdges τ₀ hτ₀_mem lam₀ hlam₀_pos⟩
        have hSubHitIff : ∀ τ ∈ subs,
            senc_rayHitZ2 τ p₀ v = if τ = τ₀ then 1 else 0 := by
          classical
          intro τ hτ
          by_cases hEq : τ = τ₀
          · subst hEq
            simp only [↓reduceIte]
            exact (hRayHit1 τ p₀ v).mpr ⟨lam₀, hlam₀_pos, hq_in_τ₀⟩
          · simp only [hEq, ↓reduceIte]
            rw [hRayHit0]
            rintro ⟨lam, hlam_pos, hInτ⟩
            have hInT : p₀ + lam • v ∈ surfTriHull t := (hSubCellProps τ hτ).2.2.2.1 hInτ
            have hLamEq : lam = lam₀ := hLamUniqT lam lam₀ hInT hInT₀
            rw [hLamEq] at hInτ
            have hOpenτ : q_star ∈ surfTriOpen τ := ⟨hInτ, hNoEdges τ hτ lam₀ hlam₀_pos⟩
            exact hEq (hOpenDisj τ hτ τ₀ hτ₀_mem q_star hOpenτ hq_open_τ₀)
        have hListSum1 : ∀ (l : List (R3 × R3 × R3)) (f : (R3 × R3 × R3) → ZMod 2),
            l.Nodup → τ₀ ∈ l → (∀ x ∈ l, x ≠ τ₀ → f x = 0) → f τ₀ = 1 →
            (l.map f).sum = 1 := by
          intro l f hl hmem hf0 hf1
          induction l with
          | nil => cases hmem
          | cons a tl ih =>
            rw [List.nodup_cons] at hl
            simp only [List.mem_cons] at hmem
            simp only [List.map_cons, List.sum_cons]
            rcases hmem with rfl | htl
            · have hZeroTl : (tl.map f).sum = 0 := by
                refine List.sum_eq_zero ?_
                intro y hy
                rw [List.mem_map] at hy
                rcases hy with ⟨x, hx, rfl⟩
                exact hf0 x (List.mem_cons_of_mem τ₀ hx) (fun hEq => hl.1 (hEq ▸ hx))
              rw [hf1, hZeroTl, add_zero]
            · have ha0 : f a = 0 :=
                hf0 a List.mem_cons_self (fun hEq => hl.1 (hEq ▸ htl))
              rw [ha0, zero_add]
              exact ih hl.2 htl (fun x hx => hf0 x (List.mem_cons_of_mem a hx))
        rw [hRhs]
        exact hListSum1 subs (fun τ => senc_rayHitZ2 τ p₀ v) hSubsNodup hτ₀_mem
          (fun x hx hne => by
            have h := hSubHitIff x hx
            simp only [hne, ↓reduceIte] at h; exact h)
          (by
            have h := hSubHitIff τ₀ hτ₀_mem
            simp only [↓reduceIte] at h; exact h)
      · have hRhs : senc_rayHitZ2 t p₀ v = 0 := (hRayHit0 t p₀ v).mpr hHitT
        rw [hRhs]
        unfold senc_rayParity
        refine List.sum_eq_zero ?_
        intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨τ, hτ, rfl⟩
        rw [hRayHit0]
        rintro ⟨lam, hlam_pos, hInτ⟩
        exact hHitT ⟨lam, hlam_pos, (hSubCellProps τ hτ).2.2.2.1 hInτ⟩


theorem conforming_sphere_lex_subdiv_and_edge_pairing (hLoc : senc_LocalRayParityToolkitProp)
    (K : List (R3 × R3 × R3))
    (hConf : IsConformingTriList K)
    (hMan : PolySphereManifoldSpec K)
    (δ_mesh : ℝ) (hδ_mesh : 0 < δ_mesh) :
    ∃ K_sub : List (R3 × R3 × R3),
      K_sub.Nodup ∧
      (∀ τ ∈ K_sub,
        senc_lexLtR3 τ.1 τ.2.1 ∧
        senc_lexLtR3 τ.2.1 τ.2.2 ∧
        ¬ Collinear ℝ (surfTriVerts τ) ∧
        surfTriHull τ ⊆ surfCarrier K ∧
        ∀ x ∈ surfTriHull τ, ∀ y ∈ surfTriHull τ, ‖x - y‖ < δ_mesh) ∧
      (∀ τ ∈ K_sub, ∀ e ∈ senc_triLexEdges τ,
        ∃! τ' : R3 × R3 × R3, τ' ∈ K_sub ∧ τ' ≠ τ ∧ e ∈ senc_triLexEdges τ') ∧
      (∀ p₀ v : R3,
        (∀ t ∈ K, det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v ≠ 0) →
        (∀ τ ∈ K_sub, ∀ lam : ℝ, 0 < lam → p₀ + lam • v ∉ surfTriEdges τ) →
        senc_rayParity K_sub p₀ v = senc_rayParity K p₀ v) :=
by
  classical
  have hLex_irrefl : ∀ x : R3, ¬ senc_lexLtR3 x x := by
    rintro x (h0 | ⟨_, h1 | ⟨_, h2⟩⟩)
    · exact lt_irrefl _ h0
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2

  have hLex_trans : ∀ {x y z : R3}, senc_lexLtR3 x y → senc_lexLtR3 y z → senc_lexLtR3 x z := by
    rintro x y z (hx0 | ⟨hx0, hx1 | ⟨hx1, hx2⟩⟩) (hy0 | ⟨hy0, hy1 | ⟨hy1, hy2⟩⟩)
    · exact Or.inl (lt_trans hx0 hy0)
    · exact Or.inl (lt_of_lt_of_eq hx0 hy0)
    · exact Or.inl (lt_of_lt_of_eq hx0 hy0)
    · exact Or.inl (lt_of_eq_of_lt hx0 hy0)
    · exact Or.inr ⟨hx0.trans hy0, Or.inl (lt_trans hx1 hy1)⟩
    · exact Or.inr ⟨hx0.trans hy0, Or.inl (lt_of_lt_of_eq hx1 hy1)⟩
    · exact Or.inl (lt_of_eq_of_lt hx0 hy0)
    · exact Or.inr ⟨hx0.trans hy0, Or.inl (lt_of_eq_of_lt hx1 hy1)⟩
    · exact Or.inr ⟨hx0.trans hy0, Or.inr ⟨hx1.trans hy1, lt_trans hx2 hy2⟩⟩

  have hLex_asymm : ∀ {x y : R3}, senc_lexLtR3 x y → ¬ senc_lexLtR3 y x :=
    fun hxy hyx => hLex_irrefl _ (hLex_trans hxy hyx)

  have hLex_ne : ∀ {x y : R3}, senc_lexLtR3 x y → x ≠ y := by
    rintro x y hxy rfl
    exact hLex_irrefl x hxy

  have hLex_trichotomy : ∀ {x y : R3}, x ≠ y → senc_lexLtR3 x y ∨ senc_lexLtR3 y x := by
    intro x y hne
    rcases lt_trichotomy (x 0) (y 0) with h0 | h0 | h0
    · exact Or.inl (Or.inl h0)
    · rcases lt_trichotomy (x 1) (y 1) with h1 | h1 | h1
      · exact Or.inl (Or.inr ⟨h0, Or.inl h1⟩)
      · rcases lt_trichotomy (x 2) (y 2) with h2 | h2 | h2
        · exact Or.inl (Or.inr ⟨h0, Or.inr ⟨h1, h2⟩⟩)
        · exfalso
          apply hne
          ext i
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
        · exact Or.inr (Or.inr ⟨h0.symm, Or.inr ⟨h1.symm, h2⟩⟩)
      · exact Or.inr (Or.inr ⟨h0.symm, Or.inl h1⟩)
    · exact Or.inr (Or.inl h0)

  have hVertsDistinct : ∀ t : R3 × R3 × R3,
      ¬ Collinear ℝ (surfTriVerts t) → t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t hnc
    refine ⟨?_, ?_, ?_⟩
    · intro h12
      apply hnc
      have hEq : surfTriVerts t = ({t.1, t.2.2} : Set R3) := by
        ext z
        simp [surfTriVerts, h12]
      rw [hEq]
      exact collinear_pair ℝ t.1 t.2.2
    · intro h23
      apply hnc
      have hEq : surfTriVerts t = ({t.1, t.2.1} : Set R3) := by
        ext z
        simp [surfTriVerts, h23]
      rw [hEq]
      exact collinear_pair ℝ t.1 t.2.1
    · intro h31
      apply hnc
      have hEq : surfTriVerts t = ({t.1, t.2.1} : Set R3) := by
        ext z
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, h31]
        tauto
      rw [hEq]
      exact collinear_pair ℝ t.1 t.2.1

  let sortTriLex : R3 × R3 × R3 → R3 × R3 × R3 := fun t =>
    if senc_lexLtR3 t.1 t.2.1 then
      if senc_lexLtR3 t.2.1 t.2.2 then (t.1, t.2.1, t.2.2)
      else if senc_lexLtR3 t.1 t.2.2 then (t.1, t.2.2, t.2.1)
      else (t.2.2, t.1, t.2.1)
    else
      if senc_lexLtR3 t.1 t.2.2 then (t.2.1, t.1, t.2.2)
      else if senc_lexLtR3 t.2.1 t.2.2 then (t.2.1, t.2.2, t.1)
      else (t.2.2, t.2.1, t.1)

  have hSortPerm : ∀ t : R3 × R3 × R3,
      sortTriLex t = (t.1, t.2.1, t.2.2) ∨
      sortTriLex t = (t.1, t.2.2, t.2.1) ∨
      sortTriLex t = (t.2.2, t.1, t.2.1) ∨
      sortTriLex t = (t.2.1, t.1, t.2.2) ∨
      sortTriLex t = (t.2.1, t.2.2, t.1) ∨
      sortTriLex t = (t.2.2, t.2.1, t.1) := by
    intro t
    dsimp only [sortTriLex]
    split_ifs <;> tauto

  have hSortLex : ∀ t : R3 × R3 × R3,
      ¬ Collinear ℝ (surfTriVerts t) →
      senc_lexLtR3 (sortTriLex t).1 (sortTriLex t).2.1 ∧
      senc_lexLtR3 (sortTriLex t).2.1 (sortTriLex t).2.2 := by
    intro t hnc
    obtain ⟨hab, hbc, hca⟩ := hVertsDistinct t hnc
    dsimp only [sortTriLex]
    by_cases h12 : senc_lexLtR3 t.1 t.2.1
    · by_cases h23 : senc_lexLtR3 t.2.1 t.2.2
      · rw [if_pos h12, if_pos h23]
        exact ⟨h12, h23⟩
      · by_cases h13 : senc_lexLtR3 t.1 t.2.2
        · rw [if_pos h12, if_neg h23, if_pos h13]
          rcases hLex_trichotomy hbc with h | h
          · exact absurd h h23
          · exact ⟨h13, h⟩
        · rw [if_pos h12, if_neg h23, if_neg h13]
          rcases hLex_trichotomy hca.symm with h | h
          · exact absurd h h13
          · exact ⟨h, h12⟩
    · by_cases h13 : senc_lexLtR3 t.1 t.2.2
      · rw [if_neg h12, if_pos h13]
        rcases hLex_trichotomy hab with h | h
        · exact absurd h h12
        · exact ⟨h, h13⟩
      · by_cases h23 : senc_lexLtR3 t.2.1 t.2.2
        · rw [if_neg h12, if_neg h13, if_pos h23]
          rcases hLex_trichotomy hca.symm with h | h
          · exact absurd h h13
          · exact ⟨h23, h⟩
        · rw [if_neg h12, if_neg h13, if_neg h23]
          rcases hLex_trichotomy hab with hba | hba
          · exact absurd hba h12
          · rcases hLex_trichotomy hbc with hcb | hcb
            · exact absurd hcb h23
            · exact ⟨hcb, hba⟩

  have hSortVerts : ∀ t : R3 × R3 × R3, surfTriVerts (sortTriLex t) = surfTriVerts t := by
    intro t
    rcases hSortPerm t with h | h | h | h | h | h
    · rw [h]
    · rw [h]; ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [h]; ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [h]; ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [h]; ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [h]; ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

  have hSortHull : ∀ t : R3 × R3 × R3, surfTriHull (sortTriLex t) = surfTriHull t := by
    intro t
    unfold surfTriHull
    rw [hSortVerts t]

  have hSortNonCol : ∀ t : R3 × R3 × R3,
      ¬ Collinear ℝ (surfTriVerts t) → ¬ Collinear ℝ (surfTriVerts (sortTriLex t)) := by
    intro t hnc
    rwa [hSortVerts t]

  have hSortEdges : ∀ t : R3 × R3 × R3, surfTriEdges (sortTriLex t) = surfTriEdges t := by
    intro t
    have s12 : segment ℝ t.2.1 t.1 = segment ℝ t.1 t.2.1 := segment_symm ℝ t.2.1 t.1
    have s23 : segment ℝ t.2.2 t.2.1 = segment ℝ t.2.1 t.2.2 := segment_symm ℝ t.2.2 t.2.1
    have s31 : segment ℝ t.1 t.2.2 = segment ℝ t.2.2 t.1 := segment_symm ℝ t.1 t.2.2
    rcases hSortPerm t with h | h | h | h | h | h
    · rw [h]
    · rw [h]; ext z; simp only [surfTriEdges, Set.mem_union, s12, s23, s31]; tauto
    · rw [h]; ext z; simp only [surfTriEdges, Set.mem_union]; tauto
    · rw [h]; ext z; simp only [surfTriEdges, Set.mem_union, s12, s23, s31]; tauto
    · rw [h]; ext z; simp only [surfTriEdges, Set.mem_union]; tauto
    · rw [h]; ext z; simp only [surfTriEdges, Set.mem_union, s12, s23, s31]; tauto

  have hSortOpen : ∀ t : R3 × R3 × R3, surfTriOpen (sortTriLex t) = surfTriOpen t := by
    intro t
    unfold surfTriOpen
    rw [hSortHull t, hSortEdges t]

  have hSortHit : ∀ (t : R3 × R3 × R3) (p₀ v : R3),
      senc_rayHitZ2 (sortTriLex t) p₀ v = senc_rayHitZ2 t p₀ v := by
    intro t p₀ v
    unfold senc_rayHitZ2
    simp only [hSortHull t]

  have hSortDetNe : ∀ (t : R3 × R3 × R3) (v : R3),
      det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v ≠ 0 →
      det3Vec ((sortTriLex t).2.1 - (sortTriLex t).1)
        ((sortTriLex t).2.2 - (sortTriLex t).1) v ≠ 0 := by
    intro t v hne
    have hSign :
        det3Vec ((sortTriLex t).2.1 - (sortTriLex t).1)
          ((sortTriLex t).2.2 - (sortTriLex t).1) v =
          det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v ∨
        det3Vec ((sortTriLex t).2.1 - (sortTriLex t).1)
          ((sortTriLex t).2.2 - (sortTriLex t).1) v =
          -det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v := by
      rcases hSortPerm t with h | h | h | h | h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr (by simp only [det3Vec, PiLp.sub_apply]; ring)
      · exact Or.inl (by simp only [det3Vec, PiLp.sub_apply]; ring)
      · exact Or.inr (by simp only [det3Vec, PiLp.sub_apply]; ring)
      · exact Or.inl (by simp only [det3Vec, PiLp.sub_apply]; ring)
      · exact Or.inr (by simp only [det3Vec, PiLp.sub_apply]; ring)
    rcases hSign with hEq | hNeg
    · rwa [hEq]
    · rw [hNeg]
      exact neg_ne_zero.mpr hne

  have hLexEdges_ordered : ∀ s : R3 × R3 × R3,
      senc_lexLtR3 s.1 s.2.1 → senc_lexLtR3 s.2.1 s.2.2 →
      ∀ x y : R3, (x, y) ∈ senc_triLexEdges s ↔
        x ∈ surfTriVerts s ∧ y ∈ surfTriVerts s ∧ senc_lexLtR3 x y := by
    intro s h01 h12 x y
    have h02 : senc_lexLtR3 s.1 s.2.2 := hLex_trans h01 h12
    constructor
    · intro hmem
      simp only [senc_triLexEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp [surfTriVerts], by simp [surfTriVerts], h01⟩
      · exact ⟨by simp [surfTriVerts], by simp [surfTriVerts], h02⟩
      · exact ⟨by simp [surfTriVerts], by simp [surfTriVerts], h12⟩
    · rintro ⟨hx, hy, hxy⟩
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd hxy (hLex_irrefl _)
      · simp [senc_triLexEdges]
      · simp [senc_triLexEdges]
      · exact absurd hxy (hLex_asymm h01)
      · exact absurd hxy (hLex_irrefl _)
      · simp [senc_triLexEdges]
      · exact absurd hxy (hLex_asymm h02)
      · exact absurd hxy (hLex_asymm h12)
      · exact absurd hxy (hLex_irrefl _)

  have hSortLexEdges_iff : ∀ t : R3 × R3 × R3,
      ¬ Collinear ℝ (surfTriVerts t) →
      ∀ x y : R3, (x, y) ∈ senc_triLexEdges (sortTriLex t) ↔
        x ∈ surfTriVerts t ∧ y ∈ surfTriVerts t ∧ senc_lexLtR3 x y := by
    intro t hnc x y
    obtain ⟨h01, h12⟩ := hSortLex t hnc
    rw [hLexEdges_ordered (sortTriLex t) h01 h12 x y, hSortVerts t]

  have hNodupK : K.Nodup := hMan.2.1
  have hVertsUniq : ∀ t₁ ∈ K, ∀ t₂ ∈ K, surfTriVerts t₁ = surfTriVerts t₂ → t₁ = t₂ :=
    hMan.2.2.2.1
  have hEdgeIncTwo : ∀ t₀ ∈ K, ∀ a ∈ surfTriVerts t₀, ∀ b ∈ surfTriVerts t₀, a ≠ b →
      ∃! t' : R3 × R3 × R3,
        t' ∈ K ∧ t' ≠ t₀ ∧ a ∈ surfTriVerts t' ∧ b ∈ surfTriVerts t' :=
    hMan.2.2.2.2.1

  have hSegCollinear : ∀ p q : R3, Collinear ℝ (segment ℝ p q) := by
    intro p q
    refine (collinear_iff_exists_forall_eq_smul_vadd (segment ℝ p q)).mpr ⟨p, q - p, ?_⟩
    rintro z ⟨a, b, _, _, hab, rfl⟩
    refine ⟨b, ?_⟩
    rw [vadd_eq_add]
    calc a • p + b • q
        = b • (q - p) + (a + b) • p := by rw [smul_sub, add_smul]; abel
      _ = b • (q - p) + p := by rw [hab, one_smul]

  have hExMissingVert : ∀ t₁ ∈ K, ∀ t₂ ∈ K, t₁ ≠ t₂ →
      ∃ w ∈ surfTriVerts t₁, w ∉ surfTriVerts t₂ := by
    intro t₁ ht₁ t₂ ht₂ hne
    have hVne : surfTriVerts t₁ ≠ surfTriVerts t₂ := fun hEq => hne (hVertsUniq t₁ ht₁ t₂ ht₂ hEq)
    obtain ⟨hab, hbc, hca⟩ := hVertsDistinct t₁ (hConf.2.1 t₁ ht₁)
    rw [← Set.not_subset]
    intro hSub
    have h1 : t₁.1 ∈ surfTriVerts t₂ := hSub (by simp [surfTriVerts])
    have h2 : t₁.2.1 ∈ surfTriVerts t₂ := hSub (by simp [surfTriVerts])
    have h3 : t₁.2.2 ∈ surfTriVerts t₂ := hSub (by simp [surfTriVerts])
    simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
    rcases h1 with e1 | e1 | e1 <;> rcases h2 with e2 | e2 | e2 <;> rcases h3 with e3 | e3 | e3
    · exact hab (e1.trans e2.symm)
    · exact hab (e1.trans e2.symm)
    · exact hab (e1.trans e2.symm)
    · exact hca (e3.trans e1.symm)
    · exact hbc (e2.trans e3.symm)
    · apply hVne; simp only [surfTriVerts, e1, e2, e3]
    · exact hca (e3.trans e1.symm)
    · apply hVne; ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, e1, e2, e3]; tauto
    · exact hbc (e2.trans e3.symm)
    · exact hbc (e2.trans e3.symm)
    · exact hca (e3.trans e1.symm)
    · apply hVne; ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, e1, e2, e3]; tauto
    · exact hab (e1.trans e2.symm)
    · exact hab (e1.trans e2.symm)
    · exact hab (e1.trans e2.symm)
    · apply hVne; ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, e1, e2, e3]; tauto
    · exact hca (e3.trans e1.symm)
    · exact hbc (e2.trans e3.symm)
    · exact hbc (e2.trans e3.symm)
    · apply hVne; ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, e1, e2, e3]; tauto
    · exact hca (e3.trans e1.symm)
    · apply hVne; ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff, e1, e2, e3]; tauto
    · exact hbc (e2.trans e3.symm)
    · exact hca (e3.trans e1.symm)
    · exact hab (e1.trans e2.symm)
    · exact hab (e1.trans e2.symm)
    · exact hab (e1.trans e2.symm)

  have hInterSubSeg : ∀ t₁ ∈ K, ∀ t₂ ∈ K, t₁ ≠ t₂ →
      ∃ p q : R3, surfTriHull t₁ ∩ surfTriHull t₂ ⊆ segment ℝ p q ∧
        segment ℝ p q ⊆ surfTriEdges t₁ := by
    intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨w, hw1, hw2⟩ := hExMissingVert t₁ ht₁ t₂ ht₂ hne
    have hHullInter := hConf.2.2.2 t₁ ht₁ t₂ ht₂
    simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw1
    rcases hw1 with rfl | rfl | rfl
    · refine ⟨t₁.2.1, t₁.2.2, ?_, fun z hz => Or.inl (Or.inr hz)⟩
      rw [hHullInter, ← convexHull_pair]
      refine convexHull_mono ?_
      rintro z ⟨hz1, hz2⟩
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
      rcases hz1 with rfl | h2 | h3
      · exact absurd hz2 hw2
      · exact Or.inl h2
      · exact Or.inr h3
    · refine ⟨t₁.2.2, t₁.1, ?_, fun z hz => Or.inr hz⟩
      rw [hHullInter, ← convexHull_pair]
      refine convexHull_mono ?_
      rintro z ⟨hz1, hz2⟩
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
      rcases hz1 with h1 | rfl | h3
      · exact Or.inr h1
      · exact absurd hz2 hw2
      · exact Or.inl h3
    · refine ⟨t₁.1, t₁.2.1, ?_, fun z hz => Or.inl (Or.inl hz)⟩
      rw [hHullInter, ← convexHull_pair]
      refine convexHull_mono ?_
      rintro z ⟨hz1, hz2⟩
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
      rcases hz1 with h1 | h2 | rfl
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd hz2 hw2

  have hNoSharedSubTri : ∀ t₁ ∈ K, ∀ t₂ ∈ K, ∀ τ : R3 × R3 × R3,
      ¬ Collinear ℝ (surfTriVerts τ) →
      surfTriHull τ ⊆ surfTriHull t₁ →
      surfTriHull τ ⊆ surfTriHull t₂ →
      t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ τ hnc hSub₁ hSub₂
    by_contra hne
    obtain ⟨p, q, hSeg, _⟩ := hInterSubSeg t₁ ht₁ t₂ ht₂ hne
    have hSub : surfTriVerts τ ⊆ segment ℝ p q := fun z hz =>
      hSeg ⟨hSub₁ (subset_convexHull ℝ (surfTriVerts τ) hz),
            hSub₂ (subset_convexHull ℝ (surfTriVerts τ) hz)⟩
    exact hnc (Collinear.subset hSub (hSegCollinear p q))

  have hOpenPtUniqueTri : ∀ t₁ ∈ K, ∀ t₂ ∈ K, ∀ m : R3,
      m ∈ surfTriOpen t₁ → m ∈ surfTriHull t₂ → t₂ = t₁ := by
    intro t₁ ht₁ t₂ ht₂ m hm₁ hm₂
    by_contra hne
    obtain ⟨p, q, hSeg, hEd⟩ := hInterSubSeg t₁ ht₁ t₂ ht₂ (Ne.symm hne)
    exact hm₁.2 (hEd (hSeg ⟨hm₁.1, hm₂⟩))

  have hOpenSegVsSegCollinear : ∀ u v w m : R3,
      m ∈ openSegment ℝ u v → m ∈ segment ℝ v w → Collinear ℝ ({u, v, w} : Set R3) := by
    intro u v w m hm_uv hm_vw
    rcases hm_uv with ⟨α, β, hα, _, hαβ, hEq1⟩
    rcases hm_vw with ⟨γ, δ, _, _, hγδ, hEq2⟩
    have hα_ne : α ≠ 0 := ne_of_gt hα
    have hDiff : α • (u - v) = δ • (w - v) := by
      calc α • (u - v)
          = (α • u + β • v) - (α + β) • v := by rw [smul_sub, add_smul]; abel
        _ = m - v := by rw [hEq1, hαβ, one_smul]
        _ = (γ • v + δ • w) - (γ + δ) • v := by rw [hEq2, hγδ, one_smul]
        _ = δ • (w - v) := by rw [smul_sub, add_smul]; abel
    refine (collinear_iff_exists_forall_eq_smul_vadd ({u, v, w} : Set R3)).mpr ⟨v, w - v, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨α⁻¹ * δ, ?_⟩
      rw [vadd_eq_add, ← smul_smul]
      calc p = α⁻¹ • (α • (p - v)) + v := by rw [inv_smul_smul₀ hα_ne, sub_add_cancel]
        _ = α⁻¹ • (δ • (w - v)) + v := by rw [hDiff]
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

  have hOpenSegForcesVerts : ∀ t₀ ∈ K, ∀ t₂ ∈ K,
      ∀ a ∈ surfTriVerts t₀, ∀ b ∈ surfTriVerts t₀, a ≠ b →
      ∀ m ∈ openSegment ℝ a b, m ∈ surfTriHull t₂ →
      a ∈ surfTriVerts t₂ ∧ b ∈ surfTriVerts t₂ := by
    intro t₀ ht₀ t₂ ht₂ a ha₀ b hb₀ hab m hm_open hm_t₂
    have hm_t₀ : m ∈ surfTriHull t₀ :=
      segment_subset_convexHull ha₀ hb₀ (openSegment_subset_segment ℝ a b hm_open)
    have hm_inter : m ∈ convexHull ℝ (surfTriVerts t₀ ∩ surfTriVerts t₂) := by
      rw [← hConf.2.2.2 t₀ ht₀ t₂ ht₂]
      exact ⟨hm_t₀, hm_t₂⟩
    have hExThird : ∃ c : R3, surfTriVerts t₀ = ({a, b, c} : Set R3) := by
      have ha' := ha₀
      have hb' := hb₀
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb'
      rcases ha' with ha1 | ha2 | ha3 <;> rcases hb' with hb1 | hb2 | hb3
      · exact absurd (ha1.trans hb1.symm) hab
      · rw [ha1, hb2]; exact ⟨t₀.2.2, rfl⟩
      · rw [ha1, hb3]; refine ⟨t₀.2.1, ?_⟩; ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · rw [ha2, hb1]; refine ⟨t₀.2.2, ?_⟩; ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · exact absurd (ha2.trans hb2.symm) hab
      · rw [ha2, hb3]; refine ⟨t₀.1, ?_⟩; ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · rw [ha3, hb1]; refine ⟨t₀.2.1, ?_⟩; ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · rw [ha3, hb2]; refine ⟨t₀.1, ?_⟩; ext z; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · exact absurd (ha3.trans hb3.symm) hab
    obtain ⟨c, hc_eq⟩ := hExThird
    have hnc₀ : ¬ Collinear ℝ (surfTriVerts t₀) := hConf.2.1 t₀ ht₀
    refine ⟨?_, ?_⟩
    · by_contra ha₂
      have hSub_bc : surfTriVerts t₀ ∩ surfTriVerts t₂ ⊆ ({b, c} : Set R3) := by
        rintro z ⟨hz₀, hz₂⟩
        rw [hc_eq] at hz₀
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₀ ⊢
        rcases hz₀ with rfl | hbc
        · exact absurd hz₂ ha₂
        · exact hbc
      have hm_bc : m ∈ segment ℝ b c := by
        rw [← convexHull_pair]
        exact convexHull_mono hSub_bc hm_inter
      have hCol : Collinear ℝ ({a, b, c} : Set R3) :=
        hOpenSegVsSegCollinear a b c m hm_open hm_bc
      rw [← hc_eq] at hCol
      exact hnc₀ hCol
    · by_contra hb₂
      have hSub_ac : surfTriVerts t₀ ∩ surfTriVerts t₂ ⊆ ({a, c} : Set R3) := by
        rintro z ⟨hz₀, hz₂⟩
        rw [hc_eq] at hz₀
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₀ ⊢
        rcases hz₀ with rfl | rfl | hc
        · exact Or.inl rfl
        · exact absurd hz₂ hb₂
        · exact Or.inr hc
      have hm_ac : m ∈ segment ℝ a c := by
        rw [← convexHull_pair]
        exact convexHull_mono hSub_ac hm_inter
      have hm_ba : m ∈ openSegment ℝ b a := by
        rwa [openSegment_symm ℝ a b] at hm_open
      have hCol : Collinear ℝ ({b, a, c} : Set R3) :=
        hOpenSegVsSegCollinear b a c m hm_ba hm_ac
      have hSetEq : ({b, a, c} : Set R3) = surfTriVerts t₀ := by
        rw [hc_eq]
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hSetEq] at hCol
      exact hnc₀ hCol

  let triDiam : R3 × R3 × R3 → ℝ := fun s =>
    max (‖s.2.1 - s.1‖) (max (‖s.2.2 - s.1‖) (‖s.2.2 - s.2.1‖))
  let D_max : ℝ := K.foldr (fun t acc => max (triDiam (sortTriLex t)) acc) 1
  have hDmax_props : 1 ≤ D_max ∧ ∀ t ∈ K, triDiam (sortTriLex t) ≤ D_max := by
    have hFold : ∀ L : List (R3 × R3 × R3),
        1 ≤ L.foldr (fun t acc => max (triDiam (sortTriLex t)) acc) 1 ∧
        ∀ t ∈ L, triDiam (sortTriLex t) ≤
          L.foldr (fun t acc => max (triDiam (sortTriLex t)) acc) 1 := by
      intro L
      induction L with
      | nil => exact ⟨le_rfl, by simp⟩
      | cons a as ih =>
        refine ⟨le_trans ih.1 (le_max_right _ _), fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact le_max_left _ _
        · exact le_trans (ih.2 t hmem) (le_max_right _ _)
    exact hFold K
  obtain ⟨hDmax_ge1, hDmax_le⟩ := hDmax_props

  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * D_max / δ_mesh)
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMeshLt : D_max / (N : ℝ) < δ_mesh := by
    have hN₀_le : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left N₀ 1)
    have h1 : 2 * D_max / δ_mesh < (N : ℝ) := lt_of_lt_of_le hN₀ hN₀_le
    have h2 : 2 * D_max < (N : ℝ) * δ_mesh := (div_lt_iff₀ hδ_mesh).mp h1
    exact (div_lt_iff₀ hN_pos).mpr (by linarith)

  let subsOf : R3 × R3 × R3 → List (R3 × R3 × R3) :=
    fun t => senc_barySubdivTri N (sortTriLex t)
  let K_sub : List (R3 × R3 × R3) := K.flatMap subsOf

  have hLocSub : ∀ t ∈ K,
      let s := sortTriLex t
      (subsOf t).Nodup ∧
      (∀ τ ∈ subsOf t,
        senc_lexLtR3 τ.1 τ.2.1 ∧
        senc_lexLtR3 τ.2.1 τ.2.2 ∧
        ¬ Collinear ℝ (surfTriVerts τ) ∧
        surfTriHull τ ⊆ surfTriHull s ∧
        ∀ x ∈ surfTriHull τ, ∀ y ∈ surfTriHull τ, ‖x - y‖ ≤ triDiam s / (N : ℝ)) ∧
      (∀ (e₁ e₂ : R3), (∃ τ ∈ subsOf t, (e₁, e₂) ∈ senc_triLexEdges τ) →
        ((∃ (a b : R3), (a, b) ∈ senc_triLexEdges s ∧
            ∃ k < N,
              e₁ = (1 - (k : ℝ) / (N : ℝ)) • a + ((k : ℝ) / (N : ℝ)) • b ∧
              e₂ = (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) • a +
                (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • b ∧
              (1 / 2 : ℝ) • (e₁ + e₂) ∈ openSegment ℝ a b) ∧
          ∃! τ : R3 × R3 × R3, τ ∈ subsOf t ∧ (e₁, e₂) ∈ senc_triLexEdges τ) ∨
        ((1 / 2 : ℝ) • (e₁ + e₂) ∈ surfTriOpen s ∧
          ∀ τ ∈ subsOf t, (e₁, e₂) ∈ senc_triLexEdges τ →
            ∃! τ' : R3 × R3 × R3, τ' ∈ subsOf t ∧ τ' ≠ τ ∧ (e₁, e₂) ∈ senc_triLexEdges τ')) ∧
      (∀ (a b : R3), (a, b) ∈ senc_triLexEdges s →
        ∀ k < N,
          let e₁ := (1 - (k : ℝ) / (N : ℝ)) • a + ((k : ℝ) / (N : ℝ)) • b
          let e₂ := (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) • a +
            (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • b
          ∃! τ : R3 × R3 × R3, τ ∈ subsOf t ∧ (e₁, e₂) ∈ senc_triLexEdges τ) ∧
      (∀ (p₀ v : R3),
        det3Vec (s.2.1 - s.1) (s.2.2 - s.1) v ≠ 0 →
        (∀ τ ∈ subsOf t, ∀ lam : ℝ, 0 < lam → p₀ + lam • v ∉ surfTriEdges τ) →
        senc_rayParity (subsOf t) p₀ v = senc_rayHitZ2 s p₀ v) := by
    intro t ht
    have hnc := hConf.2.1 t ht
    obtain ⟨h01, h12⟩ := hSortLex t hnc
    exact hLoc.2.2.2 N (sortTriLex t) hN1 (hSortNonCol t hnc) h01 h12

  have hKsub_props : ∀ τ ∈ K_sub,
      senc_lexLtR3 τ.1 τ.2.1 ∧
      senc_lexLtR3 τ.2.1 τ.2.2 ∧
      ¬ Collinear ℝ (surfTriVerts τ) ∧
      surfTriHull τ ⊆ surfCarrier K ∧
      ∀ x ∈ surfTriHull τ, ∀ y ∈ surfTriHull τ, ‖x - y‖ < δ_mesh := by
    intro τ hτ
    rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_sub⟩
    obtain ⟨hL1, hL2, hNC_τ, hHull_τ, hDiam_τ⟩ := (hLocSub t ht).2.1 τ hτ_sub
    refine ⟨hL1, hL2, hNC_τ, ?_, ?_⟩
    · intro z hz
      have hz_t : z ∈ surfTriHull t := by
        rw [← hSortHull t]
        exact hHull_τ hz
      exact Set.mem_biUnion ht hz_t
    · intro x hx y hy
      have h1 : ‖x - y‖ ≤ triDiam (sortTriLex t) / (N : ℝ) := hDiam_τ x hx y hy
      have h2 : triDiam (sortTriLex t) / (N : ℝ) ≤ D_max / (N : ℝ) :=
        div_le_div_of_nonneg_right (hDmax_le t ht) (le_of_lt hN_pos)
      exact lt_of_le_of_lt (le_trans h1 h2) hMeshLt

  have hKsub_nodup : K_sub.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun t ht => (hLocSub t ht).1, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ hNodupK
    intro t₁ t₂ ht₁ ht₂ hne
    rw [Function.onFun, List.disjoint_left]
    intro τ hτ₁ hτ₂
    obtain ⟨_, _, hNC_τ, hHull₁, _⟩ := (hLocSub t₁ ht₁).2.1 τ hτ₁
    obtain ⟨_, _, _, hHull₂, _⟩ := (hLocSub t₂ ht₂).2.1 τ hτ₂
    rw [hSortHull t₁] at hHull₁
    rw [hSortHull t₂] at hHull₂
    exact hne (hNoSharedSubTri t₁ ht₁ t₂ ht₂ τ hNC_τ hHull₁ hHull₂)

  have hEdgeMidInHull : ∀ {t : R3 × R3 × R3}, t ∈ K →
      ∀ {τ : R3 × R3 × R3}, τ ∈ subsOf t →
      ∀ {e₁ e₂ : R3}, (e₁, e₂) ∈ senc_triLexEdges τ →
      (1 / 2 : ℝ) • (e₁ + e₂) ∈ surfTriHull t := by
    intro t ht τ hτ e₁ e₂ he
    have hHull_sub : surfTriHull τ ⊆ surfTriHull t := by
      rw [← hSortHull t]
      exact ((hLocSub t ht).2.1 τ hτ).2.2.2.1
    have hVerts_sub : surfTriVerts τ ⊆ surfTriHull t :=
      Set.Subset.trans (subset_convexHull ℝ (surfTriVerts τ)) hHull_sub
    have he_verts : e₁ ∈ surfTriVerts τ ∧ e₂ ∈ surfTriVerts τ := by
      simp only [senc_triLexEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp [surfTriVerts], by simp [surfTriVerts]⟩
      · exact ⟨by simp [surfTriVerts], by simp [surfTriVerts]⟩
      · exact ⟨by simp [surfTriVerts], by simp [surfTriVerts]⟩
    have hConv : Convex ℝ (surfTriHull t) := convex_convexHull ℝ (surfTriVerts t)
    have hMid := hConv (hVerts_sub he_verts.1) (hVerts_sub he_verts.2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rwa [← smul_add] at hMid

  have hKsub_edgePair : ∀ τ ∈ K_sub, ∀ e ∈ senc_triLexEdges τ,
      ∃! τ' : R3 × R3 × R3, τ' ∈ K_sub ∧ τ' ≠ τ ∧ e ∈ senc_triLexEdges τ' := by
    intro τ hτ ⟨e₁, e₂⟩ he
    rcases List.mem_flatMap.mp hτ with ⟨t₀, ht₀, hτ₀⟩
    let m : R3 := (1 / 2 : ℝ) • (e₁ + e₂)
    rcases (hLocSub t₀ ht₀).2.2.1 e₁ e₂ ⟨τ, hτ₀, he⟩ with
      ⟨⟨a, b, hab_lex₀, k, hkN, he₁_eq, he₂_eq, hm_open⟩, ⟨τ_u₀, ⟨_, _⟩, hτu₀_uniq⟩⟩ |
      ⟨hm_open_sort, hIntPartner⟩
    · have hτ_eq_u₀ : τ = τ_u₀ := hτu₀_uniq τ ⟨hτ₀, he⟩
      have hIntraUniq : ∀ τ'' ∈ subsOf t₀, (e₁, e₂) ∈ senc_triLexEdges τ'' → τ'' = τ := by
        intro τ'' hτ''_mem hτ''_ed
        exact (hτu₀_uniq τ'' ⟨hτ''_mem, hτ''_ed⟩).trans hτ_eq_u₀.symm
      obtain ⟨ha₀, hb₀, hab_lt⟩ := (hSortLexEdges_iff t₀ (hConf.2.1 t₀ ht₀) a b).mp hab_lex₀
      have hab_ne : a ≠ b := hLex_ne hab_lt
      obtain ⟨t₁, ⟨ht₁, ht₁_ne, ha₁, hb₁⟩, hUniq_t₁⟩ :=
        hEdgeIncTwo t₀ ht₀ a ha₀ b hb₀ hab_ne
      have hab_lex₁ : (a, b) ∈ senc_triLexEdges (sortTriLex t₁) :=
        (hSortLexEdges_iff t₁ (hConf.2.1 t₁ ht₁) a b).mpr ⟨ha₁, hb₁, hab_lt⟩
      obtain ⟨τ₁, ⟨hτ₁_sub, hτ₁_edge_raw⟩, hUniq_τ₁_raw⟩ :=
        (hLocSub t₁ ht₁).2.2.2.1 a b hab_lex₁ k hkN
      dsimp only at hτ₁_edge_raw hUniq_τ₁_raw
      have hτ₁_edge : (e₁, e₂) ∈ senc_triLexEdges τ₁ := by
        rw [he₁_eq, he₂_eq]
        exact hτ₁_edge_raw
      have hτ₁_ne_τ : τ₁ ≠ τ := by
        intro hEq
        rw [hEq] at hτ₁_sub
        obtain ⟨_, _, hNC_τ, hHull₁, _⟩ := (hLocSub t₁ ht₁).2.1 τ hτ₁_sub
        obtain ⟨_, _, _, hHull₀, _⟩ := (hLocSub t₀ ht₀).2.1 τ hτ₀
        rw [hSortHull t₁] at hHull₁
        rw [hSortHull t₀] at hHull₀
        exact ht₁_ne (hNoSharedSubTri t₁ ht₁ t₀ ht₀ τ hNC_τ hHull₁ hHull₀)
      refine ⟨τ₁, ⟨List.mem_flatMap.mpr ⟨t₁, ht₁, hτ₁_sub⟩, hτ₁_ne_τ, hτ₁_edge⟩, ?_⟩
      rintro τ'' ⟨hτ''_mem, hτ''_ne, hτ''_edge⟩
      rcases List.mem_flatMap.mp hτ''_mem with ⟨t₂, ht₂, hτ''_sub⟩
      have ht₂_ne : t₂ ≠ t₀ := by
        rintro rfl
        exact hτ''_ne (hIntraUniq τ'' hτ''_sub hτ''_edge)
      have hm_t₂ : m ∈ surfTriHull t₂ := hEdgeMidInHull ht₂ hτ''_sub hτ''_edge
      obtain ⟨ha₂, hb₂⟩ :=
        hOpenSegForcesVerts t₀ ht₀ t₂ ht₂ a ha₀ b hb₀ hab_ne m hm_open hm_t₂
      have ht₂_eq : t₂ = t₁ := hUniq_t₁ t₂ ⟨ht₂, ht₂_ne, ha₂, hb₂⟩
      rw [ht₂_eq] at hτ''_sub
      refine hUniq_τ₁_raw τ'' ⟨hτ''_sub, ?_⟩
      rw [← he₁_eq, ← he₂_eq]
      exact hτ''_edge
    · have hm_open₀ : m ∈ surfTriOpen t₀ := by
        rwa [hSortOpen t₀] at hm_open_sort
      obtain ⟨τ', ⟨hτ'_sub, hτ'_ne, hτ'_edge⟩, hUniq_int⟩ := hIntPartner τ hτ₀ he
      refine ⟨τ', ⟨List.mem_flatMap.mpr ⟨t₀, ht₀, hτ'_sub⟩, hτ'_ne, hτ'_edge⟩, ?_⟩
      rintro τ'' ⟨hτ''_mem, hτ''_ne, hτ''_edge⟩
      rcases List.mem_flatMap.mp hτ''_mem with ⟨t₂, ht₂, hτ''_sub⟩
      have hm_t₂ : m ∈ surfTriHull t₂ := hEdgeMidInHull ht₂ hτ''_sub hτ''_edge
      have ht₂_eq : t₂ = t₀ := hOpenPtUniqueTri t₀ ht₀ t₂ ht₂ m hm_open₀ hm_t₂
      rw [ht₂_eq] at hτ''_sub
      exact hUniq_int τ'' ⟨hτ''_sub, hτ''_ne, hτ''_edge⟩

  have hKsub_parity : ∀ p₀ v : R3,
      (∀ t ∈ K, det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v ≠ 0) →
      (∀ τ ∈ K_sub, ∀ lam : ℝ, 0 < lam → p₀ + lam • v ∉ surfTriEdges τ) →
      senc_rayParity K_sub p₀ v = senc_rayParity K p₀ v := by
    intro p₀ v hDetK hAvoidSub
    have hRaySublist : ∀ L : List (R3 × R3 × R3),
        (∀ t ∈ L, t ∈ K) →
        senc_rayParity (L.flatMap subsOf) p₀ v = senc_rayParity L p₀ v := by
      intro L
      induction L with
      | nil =>
        intro _
        rfl
      | cons t ts ih =>
        intro hSubL
        have ht : t ∈ K := hSubL t List.mem_cons_self
        have hts : ∀ x ∈ ts, x ∈ K := fun x hx => hSubL x (List.mem_cons_of_mem t hx)
        have hSingle : senc_rayParity (subsOf t) p₀ v = senc_rayHitZ2 t p₀ v := by
          have h1 := (hLocSub t ht).2.2.2.2 p₀ v
            (hSortDetNe t v (hDetK t ht))
            (fun τ hτ => hAvoidSub τ (List.mem_flatMap.mpr ⟨t, ht, hτ⟩))
          exact h1.trans (hSortHit t p₀ v)
        have hStep : senc_rayParity ((t :: ts).flatMap subsOf) p₀ v =
            senc_rayParity (subsOf t) p₀ v + senc_rayParity (ts.flatMap subsOf) p₀ v := by
          unfold senc_rayParity
          rw [List.flatMap_cons, List.map_append, List.sum_append]
        have hCons : senc_rayParity (t :: ts) p₀ v =
            senc_rayHitZ2 t p₀ v + senc_rayParity ts p₀ v := by
          unfold senc_rayParity
          rw [List.map_cons, List.sum_cons]
        rw [hStep, hSingle, ih hts, hCons]
    exact hRaySublist K (fun t ht => ht)

  exact ⟨K_sub, hKsub_nodup, hKsub_props, hKsub_edgePair, hKsub_parity⟩


theorem prism_cobordism_generic_ray_and_parity_eq (hLoc : senc_LocalRayParityToolkitProp)
    (N : ℕ) (hN : 1 ≤ N)
    (S : List (R3 × R3 × R3))
    (hNodup : S.Nodup)
    (hLex : ∀ τ ∈ S, senc_lexLtR3 τ.1 τ.2.1 ∧ senc_lexLtR3 τ.2.1 τ.2.2)
    (hEdgePair : ∀ τ ∈ S, ∀ e ∈ senc_triLexEdges τ,
      ∃! τ' : R3 × R3 × R3, τ' ∈ S ∧ τ' ≠ τ ∧ e ∈ senc_triLexEdges τ')
    (G : ℕ → R3 → R3)
    (p₀ v_target : R3) (r_ball : ℝ) (hr_ball : 0 < r_ball)
    (extra_normals : List R3) (hNorm : ∀ n ∈ extra_normals, n ≠ 0)
    (extra_segs : List (R3 × R3)) (hSeg : ∀ s ∈ extra_segs, p₀ ∉ segment ℝ s.1 s.2)
    (hHullMiss : ∀ r < N, ∀ τ ∈ S,
      p₀ ∉ convexHull ℝ
        ({G r τ.1, G r τ.2.1, G r τ.2.2,
          G (r + 1) τ.1, G (r + 1) τ.2.1, G (r + 1) τ.2.2} : Set R3)) :
    ∃ v_cob ∈ Metric.ball v_target r_ball,
      v_cob ≠ 0 ∧
      (∀ n ∈ extra_normals, inner ℝ n v_cob ≠ 0) ∧
      (∀ s ∈ extra_segs, ∀ μ : ℝ, p₀ + μ • v_cob ∉ segment ℝ s.1 s.2) ∧
      senc_rayParity (S.map (fun τ => (G 0 τ.1, G 0 τ.2.1, G 0 τ.2.2))) p₀ v_cob =
        senc_rayParity (S.map (fun τ => (G N τ.1, G N τ.2.1, G N τ.2.2))) p₀ v_cob :=
by
  classical
  let _ := hN
  let prismHullSet : ℕ → R3 × R3 × R3 → Set R3 := fun r τ =>
    ({G r τ.1, G r τ.2.1, G r τ.2.2,
      G (r + 1) τ.1, G (r + 1) τ.2.1, G (r + 1) τ.2.2} : Set R3)
  let prismTets : ℕ → R3 × R3 × R3 → List (R3 × R3 × R3 × R3) := fun r τ =>
    [(G r τ.1, G r τ.2.1, G r τ.2.2, G (r + 1) τ.2.2),
     (G r τ.1, G r τ.2.1, G (r + 1) τ.2.1, G (r + 1) τ.2.2),
     (G r τ.1, G (r + 1) τ.1, G (r + 1) τ.2.1, G (r + 1) τ.2.2)]
  let allTets : List (R3 × R3 × R3 × R3) :=
    (List.range N).flatMap (fun r => S.flatMap (prismTets r))
  let tetFaces : R3 × R3 × R3 × R3 → List (R3 × R3 × R3) := fun Δ =>
    [(Δ.2.1, Δ.2.2.1, Δ.2.2.2),
     (Δ.1, Δ.2.2.1, Δ.2.2.2),
     (Δ.1, Δ.2.1, Δ.2.2.2),
     (Δ.1, Δ.2.1, Δ.2.2.1)]
  let tetEdges : R3 × R3 × R3 × R3 → List (R3 × R3) := fun Δ =>
    [(Δ.1, Δ.2.1), (Δ.1, Δ.2.2.1), (Δ.1, Δ.2.2.2),
     (Δ.2.1, Δ.2.2.1), (Δ.2.1, Δ.2.2.2), (Δ.2.2.1, Δ.2.2.2)]

  have hTetMiss : ∀ Δ ∈ allTets,
      p₀ ∉ convexHull ℝ ({Δ.1, Δ.2.1, Δ.2.2.1, Δ.2.2.2} : Set R3) := by
    intro Δ hΔ
    rcases List.mem_flatMap.mp hΔ with ⟨r, hr_mem, hΔ_S⟩
    have hr : r < N := List.mem_range.mp hr_mem
    rcases List.mem_flatMap.mp hΔ_S with ⟨τ, hτ, hΔ_p⟩
    have hSub : ({Δ.1, Δ.2.1, Δ.2.2.1, Δ.2.2.2} : Set R3) ⊆ prismHullSet r τ := by
      dsimp only [prismTets] at hΔ_p
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hΔ_p
      rcases hΔ_p with rfl | rfl | rfl <;>
        · intro x hx
          dsimp only [prismHullSet]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          tauto
    exact fun hp => hHullMiss r hr τ hτ (convexHull_mono hSub hp)

  have hTetEdgeMiss : ∀ Δ ∈ allTets, ∀ e ∈ tetEdges Δ, p₀ ∉ segment ℝ e.1 e.2 := by
    intro Δ hΔ e he hp
    have hMem : e.1 ∈ ({Δ.1, Δ.2.1, Δ.2.2.1, Δ.2.2.2} : Set R3) ∧
        e.2 ∈ ({Δ.1, Δ.2.1, Δ.2.2.1, Δ.2.2.2} : Set R3) := by
      dsimp only [tetEdges] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact hTetMiss Δ hΔ ((segment_subset_convexHull (𝕜 := ℝ) hMem.1 hMem.2) hp)

  let faceNormals : List R3 :=
    (allTets.flatMap tetFaces).filterMap (fun F =>
      let m := crossR3 (F.2.1 - F.1) (F.2.2 - F.1)
      if m = 0 then none else some m)
  let allNormals : List R3 := extra_normals ++ faceNormals
  let allSegs : List (R3 × R3) := extra_segs ++ allTets.flatMap tetEdges

  have hAllNorm : ∀ n ∈ allNormals, n ≠ 0 := by
    intro n hn
    rcases List.mem_append.mp hn with h1 | h2
    · exact hNorm n h1
    · rcases List.mem_filterMap.mp h2 with ⟨F, _, hOpt⟩
      dsimp only at hOpt
      by_cases hz : crossR3 (F.2.1 - F.1) (F.2.2 - F.1) = 0
      · simp only [hz, ↓reduceIte] at hOpt
        cases hOpt
      · simp only [hz, ↓reduceIte] at hOpt
        exact (Option.some.inj hOpt) ▸ hz

  have hAllSeg : ∀ s ∈ allSegs, p₀ ∉ segment ℝ s.1 s.2 := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact hSeg s h1
    · rcases List.mem_flatMap.mp h2 with ⟨Δ, hΔ, hs_Δ⟩
      exact hTetEdgeMiss Δ hΔ s hs_Δ

  obtain ⟨v_cob, hv_ball, hv_ne, hv_norm, hv_seg⟩ :=
    hLoc.1 allNormals allSegs p₀ v_target r_ball hAllNorm hAllSeg hr_ball

  have hInnerCross : ∀ u w v : R3, inner ℝ (crossR3 u w) v = det3Vec u w v := by
    intro u w v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3, det3Vec]
    ring

  have hCrossNeZero : ∀ t : R3 × R3 × R3,
      ¬ Collinear ℝ (surfTriVerts t) → crossR3 (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 := by
    rintro ⟨a, b, c⟩ hnc hcr
    apply hnc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    have h0 : (b 1 - a 1) * (c 2 - a 2) - (b 2 - a 2) * (c 1 - a 1) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 0) hcr
    have h1 : (b 2 - a 2) * (c 0 - a 0) - (b 0 - a 0) * (c 2 - a 2) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 1) hcr
    have h2 : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 2) hcr
    by_cases hba : b = a
    · refine ⟨a, c - a, fun p hp => ?_⟩
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hba]⟩
      · exact ⟨1, by simp⟩
    · have hex : ∃ k : Fin 3, b k - a k ≠ 0 := by
        by_contra hall
        apply hba
        ext k
        have hk : b k - a k = 0 := Classical.not_not.mp (not_exists.mp hall k)
        linarith
      obtain ⟨k, hbk⟩ := hex
      refine ⟨a, b - a, fun p hp => ?_⟩
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hpa | hpb | hpc
      · rw [hpa]; exact ⟨0, by simp⟩
      · rw [hpb]; exact ⟨1, by simp⟩
      · rw [hpc]
        refine ⟨(c k - a k) / (b k - a k), ?_⟩
        ext i
        change c i = ((c k - a k) / (b k - a k)) * (b i - a i) + a i
        fin_cases k <;> fin_cases i <;> dsimp at hbk ⊢ <;> field_simp [hbk] <;> linarith

  have hTetParity : ∀ Δ ∈ allTets,
      senc_rayHitZ2 (Δ.2.1, Δ.2.2.1, Δ.2.2.2) p₀ v_cob +
      senc_rayHitZ2 (Δ.1, Δ.2.2.1, Δ.2.2.2) p₀ v_cob +
      senc_rayHitZ2 (Δ.1, Δ.2.1, Δ.2.2.2) p₀ v_cob +
      senc_rayHitZ2 (Δ.1, Δ.2.1, Δ.2.2.1) p₀ v_cob = 0 := by
    intro Δ hΔ
    refine hLoc.2.2.1 Δ.1 Δ.2.1 Δ.2.2.1 Δ.2.2.2 p₀ v_cob (hTetMiss Δ hΔ) hv_ne ?_ ?_
    · intro F hF hnc
      have hn_ne : ¬ crossR3 (F.2.1 - F.1) (F.2.2 - F.1) = 0 := hCrossNeZero F hnc
      have hn_mem : crossR3 (F.2.1 - F.1) (F.2.2 - F.1) ∈ allNormals := by
        refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨F, ?_, ?_⟩)
        · exact List.mem_flatMap.mpr ⟨Δ, hΔ, hF⟩
        · dsimp only
          simp only [hn_ne, ↓reduceIte]
      rw [← hInnerCross]
      exact hv_norm _ hn_mem
    · intro e he lam _
      have he_mem : e ∈ allSegs :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨Δ, hΔ, he⟩)
      exact hv_seg e he_mem lam

  let sliceHit : ℕ → R3 × R3 × R3 → ZMod 2 := fun m τ =>
    senc_rayHitZ2 (G m τ.1, G m τ.2.1, G m τ.2.2) p₀ v_cob
  let wallHit : ℕ → R3 × R3 → ZMod 2 := fun r e =>
    senc_rayHitZ2 (G r e.1, G r e.2, G (r + 1) e.2) p₀ v_cob +
    senc_rayHitZ2 (G r e.1, G (r + 1) e.1, G (r + 1) e.2) p₀ v_cob

  have hPrism : ∀ r < N, ∀ τ ∈ S,
      sliceHit r τ + sliceHit (r + 1) τ +
      (wallHit r (τ.1, τ.2.1) + wallHit r (τ.1, τ.2.2) + wallHit r (τ.2.1, τ.2.2)) = 0 := by
    intro r hr τ hτ
    have hMemTets : ∀ Δ ∈ prismTets r τ, Δ ∈ allTets := fun Δ hΔ =>
      List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, List.mem_flatMap.mpr ⟨τ, hτ, hΔ⟩⟩
    have h0 := hTetParity (G r τ.1, G r τ.2.1, G r τ.2.2, G (r + 1) τ.2.2)
      (hMemTets _ List.mem_cons_self)
    have h1 := hTetParity (G r τ.1, G r τ.2.1, G (r + 1) τ.2.1, G (r + 1) τ.2.2)
      (hMemTets _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h2 := hTetParity (G r τ.1, G (r + 1) τ.1, G (r + 1) τ.2.1, G (r + 1) τ.2.2)
      (hMemTets _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    dsimp only [sliceHit, wallHit] at h0 h1 h2 ⊢
    set s₀ : ZMod 2 := senc_rayHitZ2 (G r τ.1, G r τ.2.1, G r τ.2.2) p₀ v_cob
    set s₁ : ZMod 2 := senc_rayHitZ2 (G (r + 1) τ.1, G (r + 1) τ.2.1, G (r + 1) τ.2.2) p₀ v_cob
    set a₀₁ : ZMod 2 := senc_rayHitZ2 (G r τ.1, G r τ.2.1, G (r + 1) τ.2.1) p₀ v_cob
    set b₀₁ : ZMod 2 := senc_rayHitZ2 (G r τ.1, G (r + 1) τ.1, G (r + 1) τ.2.1) p₀ v_cob
    set a₀₂ : ZMod 2 := senc_rayHitZ2 (G r τ.1, G r τ.2.2, G (r + 1) τ.2.2) p₀ v_cob
    set b₀₂ : ZMod 2 := senc_rayHitZ2 (G r τ.1, G (r + 1) τ.1, G (r + 1) τ.2.2) p₀ v_cob
    set a₁₂ : ZMod 2 := senc_rayHitZ2 (G r τ.2.1, G r τ.2.2, G (r + 1) τ.2.2) p₀ v_cob
    set b₁₂ : ZMod 2 := senc_rayHitZ2 (G r τ.2.1, G (r + 1) τ.2.1, G (r + 1) τ.2.2) p₀ v_cob
    set d₁ : ZMod 2 := senc_rayHitZ2 (G r τ.1, G r τ.2.1, G (r + 1) τ.2.2) p₀ v_cob
    set d₂ : ZMod 2 := senc_rayHitZ2 (G r τ.1, G (r + 1) τ.2.1, G (r + 1) τ.2.2) p₀ v_cob
    calc s₀ + s₁ + ((a₀₁ + b₀₁) + (a₀₂ + b₀₂) + (a₁₂ + b₁₂))
        = (a₁₂ + a₀₂ + d₁ + s₀) + (b₁₂ + d₂ + d₁ + a₀₁) + (s₁ + d₂ + b₀₂ + b₀₁) -
            (d₁ + d₁) - (d₂ + d₂) := by abel
      _ = 0 + 0 + 0 - 0 - 0 := by
            rw [h0, h1, h2, CharTwo.add_self_eq_zero d₁, CharTwo.add_self_eq_zero d₂]
      _ = 0 := by simp

  have hLexIrrefl : ∀ x : R3, ¬ senc_lexLtR3 x x := by
    rintro x (h0 | ⟨_, h1 | ⟨_, h2⟩⟩)
    · exact lt_irrefl _ h0
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2

  let edgeAt : Fin S.length × Fin 3 → R3 × R3 := fun p =>
    let τ := S[p.1.val]'p.1.isLt
    match p.2.val with
    | 0 => (τ.1, τ.2.1)
    | 1 => (τ.1, τ.2.2)
    | _ => (τ.2.1, τ.2.2)

  have hEdgeAt_iff : ∀ (i : Fin S.length) (e : R3 × R3),
      e ∈ senc_triLexEdges (S[i.val]'i.isLt) ↔ ∃ j : Fin 3, edgeAt (i, j) = e := by
    intro i e
    constructor
    · intro he
      simp only [senc_triLexEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp [edgeAt, senc_triLexEdges]

  have hSlotInj : ∀ (i : Fin S.length) (j₁ j₂ : Fin 3),
      edgeAt (i, j₁) = edgeAt (i, j₂) → j₁ = j₂ := by
    intro i j₁ j₂ hEq
    obtain ⟨h12, h23⟩ := hLex (S[i.val]'i.isLt) (List.getElem_mem i.isLt)
    have hne12 : (S[i.val]'i.isLt).1 ≠ (S[i.val]'i.isLt).2.1 :=
      fun h => hLexIrrefl _ (h ▸ h12)
    have hne23 : (S[i.val]'i.isLt).2.1 ≠ (S[i.val]'i.isLt).2.2 :=
      fun h => hLexIrrefl _ (h ▸ h23)
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exact absurd (congrArg Prod.snd hEq) hne23
    · exact absurd (congrArg Prod.fst hEq) hne12
    · exact absurd (congrArg Prod.snd hEq).symm hne23
    · rfl
    · exact absurd (congrArg Prod.fst hEq) hne12
    · exact absurd (congrArg Prod.fst hEq).symm hne12
    · exact absurd (congrArg Prod.fst hEq).symm hne12
    · rfl

  have hUniqueFlag : ∀ p : Fin S.length × Fin 3,
      ∃ q : Fin S.length × Fin 3,
        (q.1 ≠ p.1 ∧ edgeAt q = edgeAt p) ∧
        ∀ q' : Fin S.length × Fin 3, q'.1 ≠ p.1 ∧ edgeAt q' = edgeAt p → q' = q := by
    rintro ⟨i, j⟩
    let τ := S[i.val]'i.isLt
    have hτ_mem : τ ∈ S := List.getElem_mem i.isLt
    have he_mem : edgeAt (i, j) ∈ senc_triLexEdges τ :=
      (hEdgeAt_iff i (edgeAt (i, j))).mpr ⟨j, rfl⟩
    obtain ⟨τ', ⟨hτ'_mem, hτ'_ne, he_mem'⟩, hτ'_uniq⟩ := hEdgePair τ hτ_mem (edgeAt (i, j)) he_mem
    obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hτ'_mem
    let i' : Fin S.length := ⟨k, hk⟩
    have hi'_get : S[i'.val]'i'.isLt = τ' := hk_eq
    have he_mem_i' : edgeAt (i, j) ∈ senc_triLexEdges (S[i'.val]'i'.isLt) := by
      rwa [hi'_get]
    obtain ⟨j', hj'⟩ := (hEdgeAt_iff i' (edgeAt (i, j))).mp he_mem_i'
    have hi'_ne : i' ≠ i := by
      intro hEq
      have hSame : S[i'.val]'i'.isLt = τ :=
        congrArg (fun x : Fin S.length => S[x.val]'x.isLt) hEq
      exact hτ'_ne (hi'_get.symm.trans hSame)
    refine ⟨(i', j'), ⟨hi'_ne, hj'⟩, ?_⟩
    rintro ⟨i'', j''⟩ ⟨hi''_ne, hj''_eq⟩
    dsimp only at hi''_ne hj''_eq
    let τ'' := S[i''.val]'i''.isLt
    have hτ''_mem : τ'' ∈ S := List.getElem_mem i''.isLt
    have hτ''_ne : τ'' ≠ τ := by
      intro hEq
      have hidx : i''.val = i.val := (List.Nodup.getElem_inj_iff hNodup).mp hEq
      exact hi''_ne (Fin.ext hidx)
    have he_mem'' : edgeAt (i, j) ∈ senc_triLexEdges τ'' :=
      (hEdgeAt_iff i'' (edgeAt (i, j))).mpr ⟨j'', hj''_eq⟩
    have hτ''_eq_τ' : τ'' = τ' := hτ'_uniq τ'' ⟨hτ''_mem, hτ''_ne, he_mem''⟩
    have hi''_eq_i' : i'' = i' := by
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff hNodup).mp (hτ''_eq_τ'.trans hi'_get.symm)
    subst hi''_eq_i'
    have hj''_eq_j' : j'' = j' := hSlotInj i' j'' j' (hj''_eq.trans hj'.symm)
    exact Prod.ext rfl hj''_eq_j'

  let mate : Fin S.length × Fin 3 → Fin S.length × Fin 3 :=
    fun p => Classical.choose (hUniqueFlag p)
  have hMate_ne : ∀ p, (mate p).1 ≠ p.1 :=
    fun p => (Classical.choose_spec (hUniqueFlag p)).1.1
  have hMate_edge : ∀ p, edgeAt (mate p) = edgeAt p :=
    fun p => (Classical.choose_spec (hUniqueFlag p)).1.2
  have hMate_uniq : ∀ p q, q.1 ≠ p.1 ∧ edgeAt q = edgeAt p → q = mate p :=
    fun p => (Classical.choose_spec (hUniqueFlag p)).2
  have hMate_invol : ∀ p, mate (mate p) = p :=
    fun p => (hMate_uniq (mate p) p ⟨(hMate_ne p).symm, (hMate_edge p).symm⟩).symm

  have hWallSumZero : ∀ r : ℕ,
      ∑ i : Fin S.length,
        (wallHit r ((S[i.val]'i.isLt).1, (S[i.val]'i.isLt).2.1) +
         wallHit r ((S[i.val]'i.isLt).1, (S[i.val]'i.isLt).2.2) +
         wallHit r ((S[i.val]'i.isLt).2.1, (S[i.val]'i.isLt).2.2)) = 0 := by
    intro r
    have hInv : ∑ p : Fin S.length × Fin 3, wallHit r (edgeAt p) = 0 :=
      Finset.sum_involution (fun p _ => mate p)
        (fun p _ => by rw [hMate_edge p]; exact CharTwo.add_self_eq_zero _)
        (fun p _ _ hEq => hMate_ne p (congrArg Prod.fst hEq))
        (fun p _ => Finset.mem_univ (mate p))
        (fun p _ => hMate_invol p)
    rw [Fintype.sum_prod_type] at hInv
    rw [← hInv]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fin.sum_univ_three]
    rfl

  let sliceSum : ℕ → ZMod 2 := fun m =>
    ∑ i : Fin S.length, sliceHit m (S[i.val]'i.isLt)

  have hStep : ∀ r < N, sliceSum r = sliceSum (r + 1) := by
    intro r hr
    have hSumPrism :
        ∑ i : Fin S.length,
          (sliceHit r (S[i.val]'i.isLt) + sliceHit (r + 1) (S[i.val]'i.isLt) +
           (wallHit r ((S[i.val]'i.isLt).1, (S[i.val]'i.isLt).2.1) +
            wallHit r ((S[i.val]'i.isLt).1, (S[i.val]'i.isLt).2.2) +
            wallHit r ((S[i.val]'i.isLt).2.1, (S[i.val]'i.isLt).2.2))) = 0 := by
      trans ∑ _i : Fin S.length, (0 : ZMod 2)
      · exact Finset.sum_congr rfl (fun i _ => hPrism r hr (S[i.val]'i.isLt) (List.getElem_mem i.isLt))
      · exact Finset.sum_const_zero
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hWallSumZero r, add_zero] at hSumPrism
    exact CharTwo.add_eq_zero.mp hSumPrism

  have hTel : ∀ k ≤ N, sliceSum 0 = sliceSum k := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ k ih =>
      intro hk
      exact (ih (Nat.le_of_succ_le hk)).trans (hStep k (Nat.lt_of_succ_le hk))

  have hParityEq : ∀ m : ℕ,
      senc_rayParity (S.map (fun τ => (G m τ.1, G m τ.2.1, G m τ.2.2))) p₀ v_cob =
        sliceSum m := by
    intro m
    unfold senc_rayParity
    rw [List.map_map]
    conv_lhs => rw [← List.ofFn_getElem (xs := S)]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl

  refine ⟨v_cob, hv_ball, hv_ne, ?_, ?_, ?_⟩
  · intro n hn
    exact hv_norm n (List.mem_append_left _ hn)
  · intro s hs
    exact hv_seg s (List.mem_append_left _ hs)
  · exact (hParityEq 0).trans ((hTel N le_rfl).trans (hParityEq N).symm)


theorem planar_rotation_family_and_ray_equivariance : (∀ (K : List (R3 × R3 × R3)) (y v : R3) (c : ℝ),
      0 < c →
      (senc_isGenericRayDir K y (c • v) ↔ senc_isGenericRayDir K y v) ∧
      senc_rayParity K y (c • v) = senc_rayParity K y v) ∧
    (∀ u₁ : R3, u₁ ≠ 0 →
      ∃ w_perp : R3,
        w_perp ≠ 0 ∧
        inner ℝ w_perp u₁ = 0 ∧
        ∀ (u₂ v_mid : R3),
          ‖u₁‖ = 1 → ‖u₂‖ = 1 →
          u₂ - inner ℝ u₁ u₂ • u₁ = 0 →
          ‖v_mid‖ = 1 →
          inner ℝ w_perp v_mid ≠ 0 →
          v_mid - inner ℝ u₁ v_mid • u₁ ≠ 0 ∧
          u₂ - inner ℝ v_mid u₂ • v_mid ≠ 0) ∧
    (∀ (p₀ u₁ u₂ : R3),
      ‖u₁‖ = 1 → ‖u₂‖ = 1 →
      u₂ - inner ℝ u₁ u₂ • u₁ ≠ 0 →
      ∃ (H_rot : ℝ × R3 → R3) (A_end A_end_inv : R3 →ᵃ[ℝ] R3),
        Continuous H_rot ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z : R3, z ≠ p₀ → H_rot (s, z) ≠ p₀) ∧
        (∀ z : R3, H_rot (0, z) = z) ∧
        (∀ z : R3, H_rot (1, z) = A_end z) ∧
        (∀ z : R3, A_end_inv (A_end z) = z) ∧
        (∀ z : R3, A_end (A_end_inv z) = z) ∧
        A_end p₀ = p₀ ∧
        A_end_inv.linear u₂ = u₁ ∧
        (∀ w : R3, ‖A_end_inv.linear w‖ = ‖w‖) ∧
        (∀ (t : R3 × R3 × R3) (v : R3),
          senc_rayHitZ2 (A_end t.1, A_end t.2.1, A_end t.2.2) p₀ v =
            senc_rayHitZ2 t p₀ (A_end_inv.linear v)) ∧
        (∀ (a b v : R3) (μ : ℝ),
          p₀ + μ • (A_end_inv.linear v) ∈ segment ℝ a b ↔
            p₀ + μ • v ∈ segment ℝ (A_end a) (A_end b))) :=
by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro K y v c hc
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc
    have hNeIff : c • v ≠ 0 ↔ v ≠ 0 := by
      constructor
      · intro hcv hv0
        rw [hv0, smul_zero] at hcv
        exact hcv rfl
      · intro hv
        exact smul_ne_zero hc_ne hv
    have hDetScale : ∀ u w : R3, det3Vec u w (c • v) = c * det3Vec u w v := by
      intro u w
      unfold det3Vec
      simp [PiLp.smul_apply]
      ring
    have hDetIff : ∀ u w : R3, det3Vec u w (c • v) ≠ 0 ↔ det3Vec u w v ≠ 0 := by
      intro u w
      rw [hDetScale u w]
      constructor
      · intro h h0
        apply h
        rw [h0, mul_zero]
      · intro h
        exact mul_ne_zero hc_ne h
    have hRaySetIff : ∀ S : Set R3,
        (∃ lam : ℝ, 0 < lam ∧ y + lam • (c • v) ∈ S) ↔
        (∃ lam : ℝ, 0 < lam ∧ y + lam • v ∈ S) := by
      intro S
      constructor
      · rintro ⟨lam, hlam, hmem⟩
        refine ⟨lam * c, mul_pos hlam hc, ?_⟩
        rw [← smul_smul]
        exact hmem
      · rintro ⟨μ, hμ, hmem⟩
        refine ⟨μ * c⁻¹, mul_pos hμ hcinv_pos, ?_⟩
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
        exact hmem
    refine ⟨?_, ?_⟩
    · unfold senc_isGenericRayDir
      constructor
      · rintro ⟨hcv_ne, hcv_det, hcv_edges⟩
        refine ⟨hNeIff.mp hcv_ne,
          fun t ht => (hDetIff (t.2.1 - t.1) (t.2.2 - t.1)).mp (hcv_det t ht),
          fun t ht μ hμ hmem => ?_⟩
        obtain ⟨lam, hlam, hmem'⟩ := (hRaySetIff (surfTriEdges t)).mpr ⟨μ, hμ, hmem⟩
        exact hcv_edges t ht lam hlam hmem'
      · rintro ⟨hv_ne, hv_det, hv_edges⟩
        refine ⟨hNeIff.mpr hv_ne,
          fun t ht => (hDetIff (t.2.1 - t.1) (t.2.2 - t.1)).mpr (hv_det t ht),
          fun t ht lam hlam hmem => ?_⟩
        obtain ⟨μ, hμ, hmem'⟩ := (hRaySetIff (surfTriEdges t)).mp ⟨lam, hlam, hmem⟩
        exact hv_edges t ht μ hμ hmem'
    · have hHitEq : ∀ t : R3 × R3 × R3,
          senc_rayHitZ2 t y (c • v) = senc_rayHitZ2 t y v := by
        intro t
        unfold senc_rayHitZ2
        by_cases h : ∃ lam : ℝ, 0 < lam ∧ y + lam • v ∈ surfTriHull t
        · have h' : ∃ lam : ℝ, 0 < lam ∧ y + lam • (c • v) ∈ surfTriHull t :=
            (hRaySetIff (surfTriHull t)).mpr h
          simp [h, h']
        · have h' : ¬ ∃ lam : ℝ, 0 < lam ∧ y + lam • (c • v) ∈ surfTriHull t :=
            fun hh => h ((hRaySetIff (surfTriHull t)).mp hh)
          simp [h, h']
      unfold senc_rayParity
      congr 1
      exact List.map_congr_left (fun t _ => hHitEq t)
  · intro u₁ _hu₁_ne
    let w_perp : R3 :=
      if u₁ 0 ≠ 0 ∨ u₁ 1 ≠ 0 then
        BraidClosure.mkR3 (-(u₁ 1)) (u₁ 0) 0
      else
        BraidClosure.mkR3 1 0 0
    have hw_ne_orth : w_perp ≠ 0 ∧ inner ℝ w_perp u₁ = 0 := by
      by_cases h01 : u₁ 0 ≠ 0 ∨ u₁ 1 ≠ 0
      · have hw_eq : w_perp = BraidClosure.mkR3 (-(u₁ 1)) (u₁ 0) 0 := by
          dsimp only [w_perp]
          simp only [h01, ↓reduceIte]
        rw [hw_eq]
        refine ⟨?_, ?_⟩
        · intro hzero
          have h0 : -(u₁ 1) = 0 := by
            simpa [BraidClosure.mkR3] using congrArg (fun x : R3 => x 0) hzero
          have h1 : u₁ 0 = 0 := by
            simpa [BraidClosure.mkR3] using congrArg (fun x : R3 => x 1) hzero
          have hu11 : u₁ 1 = 0 := neg_eq_zero.mp h0
          rcases h01 with hu0_ne | hu1_ne
          · exact hu0_ne h1
          · exact hu1_ne hu11
        · rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp [BraidClosure.mkR3]
          ring
      · have hw_eq : w_perp = BraidClosure.mkR3 1 0 0 := by
          dsimp only [w_perp]
          simp only [h01, ↓reduceIte]
        have h01' : ¬ u₁ 0 ≠ 0 ∧ ¬ u₁ 1 ≠ 0 := not_or.mp h01
        have hu10 : u₁ 0 = 0 := Classical.not_not.mp h01'.1
        rw [hw_eq]
        refine ⟨?_, ?_⟩
        · intro hzero
          have h0 : (1 : ℝ) = 0 := by
            simpa [BraidClosure.mkR3] using congrArg (fun x : R3 => x 0) hzero
          norm_num at h0
        · rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp [BraidClosure.mkR3, hu10]
    refine ⟨w_perp, hw_ne_orth.1, hw_ne_orth.2, ?_⟩
    intro u₂ v_mid _hu₁_norm hu₂_norm hCol _hvm_norm hwv
    refine ⟨?_, ?_⟩
    · intro hEq1
      have hvm_eq : v_mid = inner ℝ u₁ v_mid • u₁ := sub_eq_zero.mp hEq1
      apply hwv
      rw [hvm_eq, inner_smul_right, hw_ne_orth.2, mul_zero]
    · intro hEq2
      let α : ℝ := inner ℝ u₁ u₂
      let β : ℝ := inner ℝ v_mid u₂
      have hu₂_u₁ : u₂ = α • u₁ := sub_eq_zero.mp hCol
      have hu₂_vm : u₂ = β • v_mid := sub_eq_zero.mp hEq2
      have hβ_ne : β ≠ 0 := by
        intro hβ0
        have hu₂0 : u₂ = 0 := by rw [hu₂_vm, hβ0, zero_smul]
        rw [hu₂0, norm_zero] at hu₂_norm
        norm_num at hu₂_norm
      have hvm_u₁ : v_mid = (β⁻¹ * α) • u₁ := by
        calc v_mid = β⁻¹ • (β • v_mid) := (inv_smul_smul₀ hβ_ne v_mid).symm
          _ = β⁻¹ • u₂ := by rw [← hu₂_vm]
          _ = β⁻¹ • (α • u₁) := by rw [hu₂_u₁]
          _ = (β⁻¹ * α) • u₁ := smul_smul β⁻¹ α u₁
      apply hwv
      rw [hvm_u₁, inner_smul_right, hw_ne_orth.2, mul_zero]
  · intro p₀ u₁ u₂ hu₁ hu₂ hIndep
    let e₁ : R3 := u₁
    let c : ℝ := inner ℝ u₁ u₂
    let w₀ : R3 := u₂ - c • e₁
    let d : ℝ := ‖w₀‖
    have hd_pos : 0 < d := norm_pos_iff.mpr hIndep
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    let e₂ : R3 := d⁻¹ • w₀
    have he₁₁ : inner ℝ e₁ e₁ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu₁]
      norm_num
    have he₁w₀ : inner ℝ e₁ w₀ = 0 := by
      change inner ℝ e₁ (u₂ - c • e₁) = 0
      rw [inner_sub_right, inner_smul_right, he₁₁]
      change c - c * 1 = 0
      ring
    have he₁₂ : inner ℝ e₁ e₂ = 0 := by
      change inner ℝ e₁ (d⁻¹ • w₀) = 0
      rw [inner_smul_right, he₁w₀, mul_zero]
    have he₂₁ : inner ℝ e₂ e₁ = 0 := by
      rw [real_inner_comm, he₁₂]
    have he₂_norm : ‖e₂‖ = 1 := by
      change ‖d⁻¹ • w₀‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hd_pos)),
        inv_mul_cancel₀ hd_ne]
    have he₂₂ : inner ℝ e₂ e₂ = 1 := by
      rw [real_inner_self_eq_norm_sq, he₂_norm]
      norm_num
    have hu₂_decomp : u₂ = c • e₁ + d • e₂ := by
      have hdw : d • e₂ = w₀ := smul_inv_smul₀ hd_ne w₀
      rw [hdw]
      change u₂ = c • e₁ + (u₂ - c • e₁)
      abel
    have he₁u₂ : inner ℝ e₁ u₂ = c := rfl
    have he₂u₂ : inner ℝ e₂ u₂ = d := by
      calc inner ℝ e₂ u₂
          = inner ℝ e₂ (c • e₁ + d • e₂) := congrArg (inner ℝ e₂) hu₂_decomp
        _ = c * inner ℝ e₂ e₁ + d * inner ℝ e₂ e₂ := by
            rw [inner_add_right, inner_smul_right, inner_smul_right]
        _ = d := by
            rw [he₂₁, he₂₂]
            ring
    have hcd_sq : c ^ 2 + d ^ 2 = 1 := by
      have h1 : inner ℝ u₂ u₂ = 1 := by
        rw [real_inner_self_eq_norm_sq, hu₂]
        norm_num
      have h2 : inner ℝ u₂ u₂ = c ^ 2 + d ^ 2 := by
        calc inner ℝ u₂ u₂
            = inner ℝ u₂ (c • e₁ + d • e₂) := congrArg (inner ℝ u₂) hu₂_decomp
          _ = c * inner ℝ u₂ e₁ + d * inner ℝ u₂ e₂ := by
              rw [inner_add_right, inner_smul_right, inner_smul_right]
          _ = c * inner ℝ e₁ u₂ + d * inner ℝ e₂ u₂ := by
              rw [real_inner_comm u₂ e₁, real_inner_comm u₂ e₂]
          _ = c ^ 2 + d ^ 2 := by
              rw [he₁u₂, he₂u₂]
              ring
      linarith
    let rotFun (a b : ℝ) (x : R3) : R3 :=
      x + ((a - 1) * inner ℝ e₁ x - b * inner ℝ e₂ x) • e₁ +
        (b * inner ℝ e₁ x + (a - 1) * inner ℝ e₂ x) • e₂
    let rotLin (a b : ℝ) : R3 →ₗ[ℝ] R3 :=
      { toFun := rotFun a b
        map_add' := fun x y => by
          ext i
          simp only [rotFun, inner_add_right, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        map_smul' := fun r x => by
          ext i
          simp only [rotFun, inner_smul_right, RingHom.id_apply, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul]
          ring }
    have hRot_apply : ∀ (a b : ℝ) (x : R3), rotLin a b x = rotFun a b x :=
      fun _ _ _ => rfl
    have hRot_id : ∀ x : R3, rotLin 1 0 x = x := by
      intro x
      ext i
      simp [hRot_apply, rotFun]
    have hInner_e1_rot : ∀ (a b : ℝ) (x : R3),
        inner ℝ e₁ (rotLin a b x) = a * inner ℝ e₁ x - b * inner ℝ e₂ x := by
      intro a b x
      rw [hRot_apply]
      dsimp only [rotFun]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, he₁₁, he₁₂]
      ring
    have hInner_e2_rot : ∀ (a b : ℝ) (x : R3),
        inner ℝ e₂ (rotLin a b x) = b * inner ℝ e₁ x + a * inner ℝ e₂ x := by
      intro a b x
      rw [hRot_apply]
      dsimp only [rotFun]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, he₂₁, he₂₂]
      ring
    have hRot_comp : ∀ (a' b' a b : ℝ) (x : R3),
        rotLin a' b' (rotLin a b x) = rotLin (a' * a - b' * b) (a' * b + b' * a) x := by
      intro a' b' a b x
      rw [hRot_apply a' b' (rotLin a b x)]
      dsimp only [rotFun]
      rw [hInner_e1_rot, hInner_e2_rot, hRot_apply a b x,
        hRot_apply (a' * a - b' * b) (a' * b + b' * a) x]
      dsimp only [rotFun]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hRot_adj : ∀ (a b : ℝ) (x y : R3),
        inner ℝ (rotLin a b x) y = inner ℝ x (rotLin a (-b) y) := by
      intro a b x y
      have hL : inner ℝ (rotLin a b x) y =
          inner ℝ x y + ((a - 1) * inner ℝ e₁ x - b * inner ℝ e₂ x) * inner ℝ e₁ y +
            (b * inner ℝ e₁ x + (a - 1) * inner ℝ e₂ x) * inner ℝ e₂ y := by
        rw [real_inner_comm y (rotLin a b x), hRot_apply a b x]
        dsimp only [rotFun]
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_comm x y, real_inner_comm e₁ y, real_inner_comm e₂ y]
      have hR : inner ℝ x (rotLin a (-b) y) =
          inner ℝ x y + ((a - 1) * inner ℝ e₁ y - (-b) * inner ℝ e₂ y) * inner ℝ e₁ x +
            ((-b) * inner ℝ e₁ y + (a - 1) * inner ℝ e₂ y) * inner ℝ e₂ x := by
        rw [hRot_apply a (-b) y]
        dsimp only [rotFun]
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_comm e₁ x, real_inner_comm e₂ x]
      rw [hL, hR]
      ring
    have hRotInv_u₂ : rotLin c (-d) u₂ = u₁ := by
      rw [hRot_apply]
      dsimp only [rotFun]
      rw [he₁u₂, he₂u₂]
      conv_lhs => rw [show u₂ = c • e₁ + d • e₂ from hu₂_decomp]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc (c * e₁ i + d * e₂ i) + ((c - 1) * c - (-d) * d) * e₁ i +
            ((-d) * c + (c - 1) * d) * e₂ i
          = (c ^ 2 + d ^ 2) * e₁ i := by ring
        _ = u₁ i := by rw [hcd_sq, one_mul]
    have hRot_left_inv : ∀ w : R3, rotLin c (-d) (rotLin c d w) = w := by
      intro w
      rw [hRot_comp, show c * c - (-d) * d = c ^ 2 + d ^ 2 by ring, hcd_sq,
        show c * d + (-d) * c = 0 by ring, hRot_id]
    have hRot_right_inv : ∀ w : R3, rotLin c d (rotLin c (-d) w) = w := by
      intro w
      rw [hRot_comp, show c * c - d * (-d) = c ^ 2 + d ^ 2 by ring, hcd_sq,
        show c * (-d) + d * c = 0 by ring, hRot_id]
    have hRotInv_iso : ∀ w : R3, ‖rotLin c (-d) w‖ = ‖w‖ := by
      intro w
      have hsq : ‖rotLin c (-d) w‖ ^ 2 = ‖w‖ ^ 2 := by
        calc ‖rotLin c (-d) w‖ ^ 2
            = inner ℝ (rotLin c (-d) w) (rotLin c (-d) w) :=
              (real_inner_self_eq_norm_sq _).symm
          _ = inner ℝ w (rotLin c (-(-d)) (rotLin c (-d) w)) :=
              hRot_adj c (-d) w (rotLin c (-d) w)
          _ = inner ℝ w (rotLin c d (rotLin c (-d) w)) := by rw [neg_neg]
          _ = inner ℝ w w := by rw [hRot_right_inv]
          _ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    let H_rot : ℝ × R3 → R3 := fun p =>
      p₀ + rotLin ((1 - p.1) + p.1 * c) (p.1 * d) (p.2 - p₀)
    let A_end : R3 →ᵃ[ℝ] R3 :=
      { toFun := fun z => p₀ + rotLin c d (z - p₀)
        linear := rotLin c d
        map_vadd' := fun z v => by
          rw [vadd_eq_add, vadd_eq_add, show v + z - p₀ = v + (z - p₀) by abel, map_add]
          abel }
    let A_end_inv : R3 →ᵃ[ℝ] R3 :=
      { toFun := fun z => p₀ + rotLin c (-d) (z - p₀)
        linear := rotLin c (-d)
        map_vadd' := fun z v => by
          rw [vadd_eq_add, vadd_eq_add, show v + z - p₀ = v + (z - p₀) by abel, map_add]
          abel }
    have hCont_H : Continuous H_rot := by
      have ha : Continuous (fun p : ℝ × R3 => (1 - p.1) + p.1 * c) :=
        (continuous_const.sub continuous_fst).add (continuous_fst.mul continuous_const)
      have hb : Continuous (fun p : ℝ × R3 => p.1 * d) :=
        continuous_fst.mul continuous_const
      have hz : Continuous (fun p : ℝ × R3 => p.2 - p₀) :=
        continuous_snd.sub continuous_const
      have hi1 : Continuous (fun p : ℝ × R3 => inner ℝ e₁ (p.2 - p₀)) :=
        continuous_const.inner hz
      have hi2 : Continuous (fun p : ℝ × R3 => inner ℝ e₂ (p.2 - p₀)) :=
        continuous_const.inner hz
      have hc1 : Continuous (fun p : ℝ × R3 =>
          (((1 - p.1) + p.1 * c - 1) * inner ℝ e₁ (p.2 - p₀) -
            (p.1 * d) * inner ℝ e₂ (p.2 - p₀)) • e₁) :=
        (((ha.sub continuous_const).mul hi1).sub (hb.mul hi2)).smul continuous_const
      have hc2 : Continuous (fun p : ℝ × R3 =>
          ((p.1 * d) * inner ℝ e₁ (p.2 - p₀) +
            ((1 - p.1) + p.1 * c - 1) * inner ℝ e₂ (p.2 - p₀)) • e₂) :=
        ((hb.mul hi1).add ((ha.sub continuous_const).mul hi2)).smul continuous_const
      exact continuous_const.add ((hz.add hc1).add hc2)
    have hAvoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z : R3, z ≠ p₀ → H_rot (s, z) ≠ p₀ := by
      intro s hs z hz hEq
      let a : ℝ := (1 - s) + s * c
      let b : ℝ := s * d
      let r : ℝ := a ^ 2 + b ^ 2
      have hr_pos : 0 < r := by
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · dsimp only [r, a, b]
          norm_num
        · have hb_pos : 0 < b := mul_pos hs_pos hd_pos
          have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb_pos
          have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
          dsimp only [r]
          linarith
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hRot0 : rotLin a b (z - p₀) = 0 := add_eq_left.mp hEq
      have hInv := congrArg (rotLin (a / r) (-(b / r))) hRot0
      have hCoef1 : (a / r) * a - -(b / r) * b = 1 := by
        calc (a / r) * a - -(b / r) * b
            = (a ^ 2 + b ^ 2) / r := by ring
          _ = r / r := rfl
          _ = 1 := div_self hr_ne
      rw [map_zero, hRot_comp, hCoef1,
        show (a / r) * b + -(b / r) * a = 0 by ring,
        hRot_id] at hInv
      exact hz (sub_eq_zero.mp hInv)
    have hH0 : ∀ z : R3, H_rot (0, z) = z := by
      intro z
      change p₀ + rotLin ((1 - 0) + 0 * c) (0 * d) (z - p₀) = z
      rw [show (1 - (0 : ℝ)) + 0 * c = 1 by ring, show (0 : ℝ) * d = 0 by ring, hRot_id]
      abel
    have hH1 : ∀ z : R3, H_rot (1, z) = A_end z := by
      intro z
      change p₀ + rotLin ((1 - 1) + 1 * c) (1 * d) (z - p₀) = p₀ + rotLin c d (z - p₀)
      rw [show (1 - (1 : ℝ)) + 1 * c = c by ring, one_mul]
    have hLeftInv : ∀ z : R3, A_end_inv (A_end z) = z := by
      intro z
      change p₀ + rotLin c (-d) ((p₀ + rotLin c d (z - p₀)) - p₀) = z
      rw [add_sub_cancel_left, hRot_left_inv]
      abel
    have hRightInv : ∀ z : R3, A_end (A_end_inv z) = z := by
      intro z
      change p₀ + rotLin c d ((p₀ + rotLin c (-d) (z - p₀)) - p₀) = z
      rw [add_sub_cancel_left, hRot_right_inv]
      abel
    have hFix : A_end p₀ = p₀ := by
      change p₀ + rotLin c d (p₀ - p₀) = p₀
      rw [sub_self, map_zero, add_zero]
    have hRayFwd : ∀ (v : R3) (μ : ℝ),
        A_end (p₀ + μ • A_end_inv.linear v) = p₀ + μ • v := by
      intro v μ
      change p₀ + rotLin c d ((p₀ + μ • rotLin c (-d) v) - p₀) = p₀ + μ • v
      rw [add_sub_cancel_left, map_smul, hRot_right_inv]
    have hRayBwd : ∀ (v : R3) (μ : ℝ),
        A_end_inv (p₀ + μ • v) = p₀ + μ • A_end_inv.linear v := by
      intro v μ
      change p₀ + rotLin c (-d) ((p₀ + μ • v) - p₀) = p₀ + μ • rotLin c (-d) v
      rw [add_sub_cancel_left, map_smul]
    have hHitEq : ∀ (t : R3 × R3 × R3) (v : R3),
        senc_rayHitZ2 (A_end t.1, A_end t.2.1, A_end t.2.2) p₀ v =
          senc_rayHitZ2 t p₀ (A_end_inv.linear v) := by
      intro t v
      have hHullImg : surfTriHull (A_end t.1, A_end t.2.1, A_end t.2.2) =
          A_end '' surfTriHull t := by
        unfold surfTriHull surfTriVerts
        rw [AffineMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq,
          Set.image_singleton]
      have hHitIff :
          (∃ lam : ℝ, 0 < lam ∧ p₀ + lam • v ∈
            surfTriHull (A_end t.1, A_end t.2.1, A_end t.2.2)) ↔
          (∃ lam : ℝ, 0 < lam ∧ p₀ + lam • A_end_inv.linear v ∈ surfTriHull t) := by
        rw [hHullImg]
        constructor
        · rintro ⟨lam, hlam, x, hx, hx_eq⟩
          refine ⟨lam, hlam, ?_⟩
          have hEq : p₀ + lam • A_end_inv.linear v = x := by
            rw [← hRayBwd, ← hx_eq, hLeftInv]
          rwa [hEq]
        · rintro ⟨lam, hlam, hx⟩
          exact ⟨lam, hlam, p₀ + lam • A_end_inv.linear v, hx, hRayFwd v lam⟩
      unfold senc_rayHitZ2
      by_cases h : ∃ lam : ℝ, 0 < lam ∧ p₀ + lam • A_end_inv.linear v ∈ surfTriHull t
      · have h' := hHitIff.mpr h
        simp [h, h']
      · have h' : ¬ ∃ lam : ℝ, 0 < lam ∧ p₀ + lam • v ∈
            surfTriHull (A_end t.1, A_end t.2.1, A_end t.2.2) :=
          fun hh => h (hHitIff.mp hh)
        simp [h, h']
    have hSegEq : ∀ (a b v : R3) (μ : ℝ),
        p₀ + μ • A_end_inv.linear v ∈ segment ℝ a b ↔
          p₀ + μ • v ∈ segment ℝ (A_end a) (A_end b) := by
      intro a b v μ
      have hSegImg : segment ℝ (A_end a) (A_end b) = A_end '' segment ℝ a b := by
        rw [← convexHull_pair, ← convexHull_pair, AffineMap.image_convexHull,
          Set.image_insert_eq, Set.image_singleton]
      rw [hSegImg]
      constructor
      · intro hx
        exact ⟨p₀ + μ • A_end_inv.linear v, hx, hRayFwd v μ⟩
      · rintro ⟨x, hx, hx_eq⟩
        have hEq : p₀ + μ • A_end_inv.linear v = x := by
          rw [← hRayBwd, ← hx_eq, hLeftInv]
        rwa [hEq]
    exact ⟨H_rot, A_end, A_end_inv, hCont_H, hAvoid, hH0, hH1, hLeftInv, hRightInv,
      hFix, hRotInv_u₂, hRotInv_iso, hHitEq, hSegEq⟩


theorem conforming_list_ray_stability_exterior_and_jump (hLoc : senc_LocalRayParityToolkitProp)
    (K : List (R3 × R3 × R3))
    (hConf : IsConformingTriList K)
    (hNodup : K.Nodup)
    (hVertsUniq : ∀ t₁ ∈ K, ∀ t₂ ∈ K, surfTriVerts t₁ = surfTriVerts t₂ → t₁ = t₂) :
    IsCompact (surfCarrier K) ∧
    (surfCarrier K).Nonempty ∧
    (∀ y : R3, y ∉ surfCarrier K → ∃ v : R3, senc_isGenericRayDir K y v) ∧
    (∀ (y₀ v₀ : R3), y₀ ∉ surfCarrier K → senc_isGenericRayDir K y₀ v₀ →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ y' ∈ Metric.ball y₀ δ, ∀ v' ∈ Metric.ball v₀ δ,
          y' ∉ surfCarrier K ∧
          senc_isGenericRayDir K y' v' ∧
          senc_rayParity K y' v' = senc_rayParity K y₀ v₀) ∧
    (∃ R_ext : ℝ, 0 < R_ext ∧
      ∀ y : R3, y ∉ closedCube3 R_ext →
        y ∉ surfCarrier K ∧
        ∃ v : R3, senc_isGenericRayDir K y v ∧ senc_rayParity K y v = 0) ∧
    (∀ t₀ ∈ K,
      let z_star : R3 := (1 / 3 : ℝ) • (t₀.1 + t₀.2.1 + t₀.2.2)
      ∀ ε : ℝ, 0 < ε →
        ∃ q_minus q_plus v : R3,
          q_minus ∈ Metric.ball z_star ε ∧ q_minus ∉ surfCarrier K ∧
          senc_isGenericRayDir K q_minus v ∧
          q_plus ∈ Metric.ball z_star ε ∧ q_plus ∉ surfCarrier K ∧
          senc_isGenericRayDir K q_plus v ∧
          senc_rayParity K q_minus v = senc_rayParity K q_plus v + 1) :=
by
  classical
  have hCompCarrier : ∀ L : List (R3 × R3 × R3), IsCompact (surfCarrier L) :=
    fun L => (List.finite_toSet L).isCompact_biUnion (fun t _ =>
      Set.Finite.isCompact_convexHull ℝ (((Set.finite_singleton t.2.2).insert t.2.1).insert t.1))

  have hCompSurf : IsCompact (surfCarrier K) := hCompCarrier K

  have hMemCarrierIff : ∀ (L : List (R3 × R3 × R3)) (y : R3),
      y ∈ surfCarrier L ↔ ∃ t ∈ L, y ∈ surfTriHull t := by
    intro L y
    simp [surfCarrier]

  have hTriVertInHull : ∀ τ : R3 × R3 × R3,
      τ.1 ∈ surfTriHull τ ∧ τ.2.1 ∈ surfTriHull τ ∧ τ.2.2 ∈ surfTriHull τ := by
    intro τ
    refine ⟨subset_convexHull ℝ (surfTriVerts τ) (by simp [surfTriVerts]),
      subset_convexHull ℝ (surfTriVerts τ) (by simp [surfTriVerts]),
      subset_convexHull ℝ (surfTriVerts τ) (by simp [surfTriVerts])⟩

  have hEdgesSubHull : ∀ τ : R3 × R3 × R3, surfTriEdges τ ⊆ surfTriHull τ := by
    intro τ x hx
    have hv := hTriVertInHull τ
    have hConv : Convex ℝ (surfTriHull τ) := convex_convexHull ℝ (surfTriVerts τ)
    rcases hx with (h1 | h2) | h3
    · exact hConv.segment_subset hv.1 hv.2.1 h1
    · exact hConv.segment_subset hv.2.1 hv.2.2 h2
    · exact hConv.segment_subset hv.2.2 hv.1 h3

  have hNeSurf : (surfCarrier K).Nonempty := by
    cases hK : K with
    | nil => exact False.elim (hConf.1 hK)
    | cons t_init _ =>
      exact ⟨t_init.1, Set.mem_biUnion List.mem_cons_self (hTriVertInHull t_init).1⟩

  have hInnerCross : ∀ u w v : R3, inner ℝ (crossR3 u w) v = det3Vec u w v := by
    intro u w v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3, det3Vec]
    ring

  have hCrossNeZero : ∀ t : R3 × R3 × R3,
      ¬ Collinear ℝ (surfTriVerts t) → crossR3 (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 := by
    rintro ⟨a, b, c⟩ hnc hcr
    apply hnc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    have h0 : (b 1 - a 1) * (c 2 - a 2) - (b 2 - a 2) * (c 1 - a 1) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 0) hcr
    have h1 : (b 2 - a 2) * (c 0 - a 0) - (b 0 - a 0) * (c 2 - a 2) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 1) hcr
    have h2 : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 2) hcr
    by_cases hba : b = a
    · refine ⟨a, c - a, fun p hp => ?_⟩
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hba]⟩
      · exact ⟨1, by simp⟩
    · have hex : ∃ k : Fin 3, b k - a k ≠ 0 := by
        by_contra hall
        apply hba
        ext k
        have hk : b k - a k = 0 := Classical.not_not.mp (not_exists.mp hall k)
        linarith
      obtain ⟨k, hbk⟩ := hex
      refine ⟨a, b - a, fun p hp => ?_⟩
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hpa | hpb | hpc
      · rw [hpa]; exact ⟨0, by simp⟩
      · rw [hpb]; exact ⟨1, by simp⟩
      · rw [hpc]
        refine ⟨(c k - a k) / (b k - a k), ?_⟩
        ext i
        change c i = ((c k - a k) / (b k - a k)) * (b i - a i) + a i
        fin_cases k <;> fin_cases i <;> dsimp at hbk ⊢ <;> field_simp [hbk] <;> linarith

  let normals_K : List R3 := K.map (fun t => crossR3 (t.2.1 - t.1) (t.2.2 - t.1))
  have hNormalsK_ne : ∀ n ∈ normals_K, n ≠ 0 := by
    intro n hn
    rcases List.mem_map.mp hn with ⟨t, ht, rfl⟩
    exact hCrossNeZero t (hConf.2.1 t ht)

  let triSegsList : List (R3 × R3 × R3) → List (R3 × R3) :=
    fun L => L.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])

  have hSegInEdges : ∀ (L : List (R3 × R3 × R3)) (s : R3 × R3),
      s ∈ triSegsList L → ∃ t ∈ L, segment ℝ s.1 s.2 ⊆ surfTriEdges t := by
    intro L s hs
    rcases List.mem_flatMap.mp hs with ⟨t, ht, hs_mem⟩
    refine ⟨t, ht, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
    rcases hs_mem with rfl | rfl | rfl
    · intro x hx; exact Or.inl (Or.inl hx)
    · intro x hx; exact Or.inl (Or.inr hx)
    · intro x hx; exact Or.inr hx

  have hSegsK_sub : ∀ s ∈ triSegsList K, segment ℝ s.1 s.2 ⊆ surfCarrier K := by
    intro s hs x hx
    obtain ⟨t, ht, hSub⟩ := hSegInEdges K s hs
    exact Set.mem_biUnion ht (hEdgesSubHull t (hSub hx))

  have hEdgesFromSegs : ∀ (L : List (R3 × R3 × R3)) (p v : R3),
      (∀ s ∈ triSegsList L, ∀ μ : ℝ, p + μ • v ∉ segment ℝ s.1 s.2) →
      ∀ τ ∈ L, ∀ lam : ℝ, 0 < lam → p + lam • v ∉ surfTriEdges τ := by
    intro L p v hAvoid τ hτ lam _ hMem
    rcases hMem with (h1 | h2) | h3
    · exact hAvoid (τ.1, τ.2.1) (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) lam h1
    · exact hAvoid (τ.2.1, τ.2.2) (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) lam h2
    · exact hAvoid (τ.2.2, τ.1) (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) lam h3

  have hExGen : ∀ y : R3, y ∉ surfCarrier K → ∃ v : R3, senc_isGenericRayDir K y v := by
    intro y hy
    have hSegsMiss : ∀ s ∈ triSegsList K, y ∉ segment ℝ s.1 s.2 :=
      fun s hs hy_seg => hy (hSegsK_sub s hs hy_seg)
    obtain ⟨v, _, hv_ne, hv_norm, hv_seg⟩ :=
      hLoc.1 normals_K (triSegsList K) y (BraidClosure.mkR3 1 0 0) 1
        hNormalsK_ne hSegsMiss zero_lt_one
    refine ⟨v, hv_ne, ?_, hEdgesFromSegs K y v hv_seg⟩
    intro t ht
    rw [← hInnerCross]
    exact hv_norm _ (List.mem_map.mpr ⟨t, ht, rfl⟩)

  have hListStab : ∀ (L : List (R3 × R3 × R3)) (y₀ v₀ : R3),
      (∀ t ∈ L, ¬ Collinear ℝ (surfTriVerts t)) →
      (∀ t ∈ L, y₀ ∉ surfTriHull t) →
      (∀ t ∈ L, det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v₀ ≠ 0) →
      (∀ t ∈ L, ∀ lam : ℝ, 0 < lam → y₀ + lam • v₀ ∉ surfTriEdges t) →
      ∃ δ_L : ℝ, 0 < δ_L ∧
        ∀ y' ∈ Metric.ball y₀ δ_L, ∀ v' ∈ Metric.ball v₀ δ_L,
          (∀ t ∈ L, y' ∉ surfTriHull t) ∧
          (∀ t ∈ L, det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v' ≠ 0) ∧
          (∀ t ∈ L, ∀ lam : ℝ, 0 < lam → y' + lam • v' ∉ surfTriEdges t) ∧
          senc_rayParity L y' v' = senc_rayParity L y₀ v₀ := by
    intro L y₀ v₀
    induction L with
    | nil =>
      intro _ _ _ _
      refine ⟨1, zero_lt_one, fun y' _ v' _ => ⟨?_, ?_, ?_, rfl⟩⟩
      · intro _ ht; cases ht
      · intro _ ht; cases ht
      · intro _ ht; cases ht
    | cons t ts ih =>
      intro hNC hMiss hDet hEdge
      obtain ⟨δ_t, hδ_t_pos, hBall_t⟩ :=
        (hLoc.2.1 t (hNC t List.mem_cons_self)).1 y₀ v₀
          (hMiss t List.mem_cons_self)
          (hDet t List.mem_cons_self)
          (hEdge t List.mem_cons_self)
      obtain ⟨δ_ts, hδ_ts_pos, hBall_ts⟩ :=
        ih (fun τ hτ => hNC τ (List.mem_cons_of_mem t hτ))
           (fun τ hτ => hMiss τ (List.mem_cons_of_mem t hτ))
           (fun τ hτ => hDet τ (List.mem_cons_of_mem t hτ))
           (fun τ hτ => hEdge τ (List.mem_cons_of_mem t hτ))
      refine ⟨min δ_t δ_ts, lt_min hδ_t_pos hδ_ts_pos, fun y' hy' v' hv' => ?_⟩
      obtain ⟨ht_miss, ht_det, ht_edge, ht_hit⟩ :=
        hBall_t y' (Metric.ball_subset_ball (min_le_left _ _) hy')
                   v' (Metric.ball_subset_ball (min_le_left _ _) hv')
      obtain ⟨hts_miss, hts_det, hts_edge, hts_par⟩ :=
        hBall_ts y' (Metric.ball_subset_ball (min_le_right _ _) hy')
                    v' (Metric.ball_subset_ball (min_le_right _ _) hv')
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ_ts
        · exact ht_miss
        · exact hts_miss τ hτ_ts
      · intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ_ts
        · exact ht_det
        · exact hts_det τ hτ_ts
      · intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ_ts
        · exact ht_edge
        · exact hts_edge τ hτ_ts
      · unfold senc_rayParity at hts_par ⊢
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ht_hit, hts_par]

  have hStab : ∀ (y₀ v₀ : R3), y₀ ∉ surfCarrier K → senc_isGenericRayDir K y₀ v₀ →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ y' ∈ Metric.ball y₀ δ, ∀ v' ∈ Metric.ball v₀ δ,
          y' ∉ surfCarrier K ∧
          senc_isGenericRayDir K y' v' ∧
          senc_rayParity K y' v' = senc_rayParity K y₀ v₀ := by
    intro y₀ v₀ hy₀ ⟨hv₀_ne, hv₀_det, hv₀_edge⟩
    have hy₀_miss : ∀ t ∈ K, y₀ ∉ surfTriHull t :=
      fun t ht h => hy₀ (Set.mem_biUnion ht h)
    obtain ⟨δ_K, hδ_K_pos, hBall_K⟩ :=
      hListStab K y₀ v₀ hConf.2.1 hy₀_miss hv₀_det hv₀_edge
    have hv₀_norm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    let δ : ℝ := min δ_K (‖v₀‖ / 2)
    have hδ_pos : 0 < δ := lt_min hδ_K_pos (half_pos hv₀_norm_pos)
    refine ⟨δ, hδ_pos, fun y' hy' v' hv' => ?_⟩
    obtain ⟨hy'_miss, hv'_det, hv'_edge, hParEq⟩ :=
      hBall_K y' (Metric.ball_subset_ball (min_le_left _ _) hy')
                 v' (Metric.ball_subset_ball (min_le_left _ _) hv')
    have hy'_not_surf : y' ∉ surfCarrier K := by
      intro hy'_in
      rcases (hMemCarrierIff K y').mp hy'_in with ⟨t, ht, hy'_t⟩
      exact hy'_miss t ht hy'_t
    have hv'_ne : v' ≠ 0 := by
      rintro rfl
      have hlt : dist (0 : R3) v₀ < ‖v₀‖ / 2 :=
        lt_of_lt_of_le (Metric.mem_ball.mp hv') (min_le_right _ _)
      rw [dist_eq_norm, zero_sub, norm_neg] at hlt
      linarith
    exact ⟨hy'_not_surf, ⟨hv'_ne, hv'_det, hv'_edge⟩, hParEq⟩

  have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i

  have hExtGoal : ∃ R_ext : ℝ, 0 < R_ext ∧
      ∀ y : R3, y ∉ closedCube3 R_ext →
        y ∉ surfCarrier K ∧
        ∃ v : R3, senc_isGenericRayDir K y v ∧ senc_rayParity K y v = 0 := by
    obtain ⟨z_max, _, hz_max⟩ :=
      hCompSurf.exists_isMaxOn hNeSurf continuous_norm.continuousOn
    have hz_max' : ∀ z ∈ surfCarrier K, ‖z‖ ≤ ‖z_max‖ := isMaxOn_iff.mp hz_max
    let R_ext : ℝ := ‖z_max‖ + 1
    have hR_ext_pos : 0 < R_ext := by
      dsimp only [R_ext]
      linarith [norm_nonneg z_max]
    have hSurfInOpenCube : surfCarrier K ⊆ openCube3 R_ext := by
      intro z hz i
      have h1 : |z i| ≤ ‖z‖ := hCoord_le_norm z i
      have h2 : ‖z‖ ≤ ‖z_max‖ := hz_max' z hz
      dsimp only [R_ext]
      linarith
    refine ⟨R_ext, hR_ext_pos, fun y hy_out => ?_⟩
    have hy_not_surf : y ∉ surfCarrier K :=
      fun hz => hy_out (fun i => le_of_lt (hSurfInOpenCube hz i))
    refine ⟨hy_not_surf, ?_⟩
    have hex_i : ∃ i₀ : Fin 3, R_ext < |y i₀| := by
      by_contra hall
      apply hy_out
      intro i
      by_contra hi
      exact hall ⟨i, not_le.mp hi⟩
    obtain ⟨i₀, hi₀⟩ := hex_i
    let σ : ℝ := if 0 ≤ y i₀ then 1 else -1
    let e_out : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i₀ then σ else 0)
    have he_out_i0 : e_out i₀ = σ := by
      change (if i₀ = i₀ then σ else 0) = σ
      simp
    obtain ⟨v, hv_ball, hv_ne, hv_norm, _⟩ :=
      hLoc.1 normals_K [] y e_out (1 / 2) hNormalsK_ne
        (fun _ hs => nomatch hs) (by norm_num)
    have hv_close : |v i₀ - σ| < 1 / 2 := by
      have h1 : |(v - e_out) i₀| ≤ ‖v - e_out‖ := hCoord_le_norm (v - e_out) i₀
      have h2 : ‖v - e_out‖ < 1 / 2 := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hv_ball
      have h3 : (v - e_out) i₀ = v i₀ - σ := by
        change v i₀ - e_out i₀ = v i₀ - σ
        rw [he_out_i0]
      rw [← h3]
      exact lt_of_le_of_lt h1 h2
    have hRayOut : ∀ lam : ℝ, 0 < lam → R_ext < |(y + lam • v) i₀| := by
      intro lam hlam
      have hray_coord : (y + lam • v) i₀ = y i₀ + lam * v i₀ := rfl
      rw [hray_coord]
      by_cases hy0 : 0 ≤ y i₀
      · have hσ : σ = 1 := by simp [σ, hy0]
        rw [hσ] at hv_close
        have hv_gt : 1 / 2 < v i₀ := by linarith [(abs_lt.mp hv_close).1]
        have hy_gt : R_ext < y i₀ := by rwa [abs_of_nonneg hy0] at hi₀
        have hpos_prod : 0 < lam * v i₀ := mul_pos hlam (by linarith)
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · have hσ : σ = -1 := by simp [σ, hy0]
        have hy_neg : y i₀ < 0 := not_le.mp hy0
        rw [hσ] at hv_close
        have hv_lt : v i₀ < -(1 / 2) := by linarith [(abs_lt.mp hv_close).2]
        have hy_gt : R_ext < -y i₀ := by rwa [abs_of_neg hy_neg] at hi₀
        have hpos_prod : 0 < lam * (-v i₀) := mul_pos hlam (by linarith)
        have hsum_gt : R_ext < -(y i₀ + lam * v i₀) := by linarith
        exact lt_of_lt_of_le hsum_gt (neg_le_abs _)
    have hRayMissSurf : ∀ lam : ℝ, 0 < lam → y + lam • v ∉ surfCarrier K := by
      intro lam hlam hMem
      have hlt : |(y + lam • v) i₀| < R_ext := hSurfInOpenCube hMem i₀
      linarith [hRayOut lam hlam]
    have hv_gen : senc_isGenericRayDir K y v := by
      refine ⟨hv_ne, ?_, ?_⟩
      · intro t ht
        rw [← hInnerCross]
        exact hv_norm _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
      · intro t ht lam hlam hEdge
        exact hRayMissSurf lam hlam (Set.mem_biUnion ht (hEdgesSubHull t hEdge))
    have hv_par : senc_rayParity K y v = 0 := by
      unfold senc_rayParity
      refine List.sum_eq_zero ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      unfold senc_rayHitZ2
      have hNoHit : ¬ ∃ lam : ℝ, 0 < lam ∧ y + lam • v ∈ surfTriHull t := by
        rintro ⟨lam, hlam, hInHull⟩
        exact hRayMissSurf lam hlam (Set.mem_biUnion ht hInHull)
      simp [hNoHit]
    exact ⟨v, hv_gen, hv_par⟩

  have hThreeInThree : ∀ {a b c p u w : R3},
      a ≠ b → b ≠ c → c ≠ a →
      a ∈ ({p, u, w} : Set R3) →
      b ∈ ({p, u, w} : Set R3) →
      c ∈ ({p, u, w} : Set R3) →
      p ∈ ({a, b, c} : Set R3) := by
    intro a b c p u w hab hbc hca ha hb hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc ⊢
    rcases ha with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hb with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact False.elim (hab rfl)
      · rcases hc with rfl | rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact False.elim (hca rfl)
        · exact False.elim (hbc rfl)
    · rcases hb with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · rcases hc with rfl | rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact False.elim (hbc rfl)
        · exact False.elim (hca rfl)
      · exact False.elim (hab rfl)

  have hSumJump : ∀ (L : List (R3 × R3 × R3)) (t₀ : R3 × R3 × R3)
      (f g : R3 × R3 × R3 → ZMod 2),
      L.Nodup → t₀ ∈ L → f t₀ = g t₀ + 1 →
      (∀ t ∈ L, t ≠ t₀ → f t = g t) →
      (L.map f).sum = (L.map g).sum + 1 := by
    intro L t₀ f g hND hMem hJump_t0 hOther
    induction L with
    | nil => nomatch hMem
    | cons a as ih =>
      rcases List.nodup_cons.mp hND with ⟨ha_not_mem, hND_as⟩
      rcases List.mem_cons.mp hMem with rfl | ht0_as
      · have hMapEq : as.map f = as.map g := by
          refine List.map_congr_left (fun t ht => hOther t (List.mem_cons_of_mem t₀ ht) ?_)
          rintro rfl
          exact ha_not_mem ht
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hJump_t0, hMapEq]
        abel
      · have ha_ne : a ≠ t₀ := by
          rintro rfl
          exact ha_not_mem ht0_as
        have hfa : f a = g a := hOther a List.mem_cons_self ha_ne
        have hIH : (as.map f).sum = (as.map g).sum + 1 :=
          ih hND_as ht0_as (fun t ht hne => hOther t (List.mem_cons_of_mem a ht) hne)
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hfa, hIH]
        abel

  have hJumpGoal : ∀ t₀ ∈ K,
      let z_star : R3 := (1 / 3 : ℝ) • (t₀.1 + t₀.2.1 + t₀.2.2)
      ∀ ε : ℝ, 0 < ε →
        ∃ q_minus q_plus v : R3,
          q_minus ∈ Metric.ball z_star ε ∧ q_minus ∉ surfCarrier K ∧
          senc_isGenericRayDir K q_minus v ∧
          q_plus ∈ Metric.ball z_star ε ∧ q_plus ∉ surfCarrier K ∧
          senc_isGenericRayDir K q_plus v ∧
          senc_rayParity K q_minus v = senc_rayParity K q_plus v + 1 := by
    intro t₀ ht₀ z_star ε hε
    have hnc₀ : ¬ Collinear ℝ (surfTriVerts t₀) := hConf.2.1 t₀ ht₀
    let ν₀ : R3 := crossR3 (t₀.2.1 - t₀.1) (t₀.2.2 - t₀.1)
    have hν₀_ne : ν₀ ≠ 0 := hCrossNeZero t₀ hnc₀
    have hdet_ν₀ : det3Vec (t₀.2.1 - t₀.1) (t₀.2.2 - t₀.1) ν₀ ≠ 0 := by
      rw [← hInnerCross]
      exact inner_self_eq_zero.not.mpr hν₀_ne
    have hz_open₀ : z_star ∈ surfTriOpen t₀ :=
      ((hLoc.2.1 t₀ hnc₀).2 ν₀ 1 hdet_ν₀ zero_lt_one).1
    have hz_hull₀ : z_star ∈ surfTriHull t₀ := hz_open₀.1
    have hz_not_edges₀ : z_star ∉ surfTriEdges t₀ := hz_open₀.2

    have hv12_ne : t₀.1 ≠ t₀.2.1 := by
      intro hEq
      have hVertsEq : surfTriVerts t₀ = ({t₀.2.1, t₀.2.2} : Set R3) := by
        ext x; simp [surfTriVerts, hEq]
      exact hnc₀ (hVertsEq ▸ collinear_pair ℝ t₀.2.1 t₀.2.2)
    have hv23_ne : t₀.2.1 ≠ t₀.2.2 := by
      intro hEq
      have hVertsEq : surfTriVerts t₀ = ({t₀.1, t₀.2.2} : Set R3) := by
        ext x; simp [surfTriVerts, hEq]
      exact hnc₀ (hVertsEq ▸ collinear_pair ℝ t₀.1 t₀.2.2)
    have hv31_ne : t₀.2.2 ≠ t₀.1 := by
      intro hEq
      have hVertsEq : surfTriVerts t₀ = ({t₀.1, t₀.2.1} : Set R3) := by
        ext x; simp only [surfTriVerts, hEq, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact hnc₀ (hVertsEq ▸ collinear_pair ℝ t₀.1 t₀.2.1)

    have hz_miss_other : ∀ t ∈ K, t ≠ t₀ → z_star ∉ surfTriHull t := by
      intro t ht ht_ne hz_t
      have hz_inter : z_star ∈ convexHull ℝ (surfTriVerts t₀ ∩ surfTriVerts t) := by
        rw [← hConf.2.2.2 t₀ ht₀ t ht]
        exact ⟨hz_hull₀, hz_t⟩
      have h1_in : t₀.1 ∈ surfTriVerts t := by
        by_contra h1_not
        have hSub : surfTriVerts t₀ ∩ surfTriVerts t ⊆ ({t₀.2.1, t₀.2.2} : Set R3) := by
          rintro x ⟨hx0, hxt⟩
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
          rcases hx0 with rfl | h2 | h3
          · exact False.elim (h1_not hxt)
          · exact Or.inl h2
          · exact Or.inr h3
        have hz_seg : z_star ∈ segment ℝ t₀.2.1 t₀.2.2 := by
          rw [← convexHull_pair t₀.2.1 t₀.2.2]
          exact convexHull_mono hSub hz_inter
        exact hz_not_edges₀ (Or.inl (Or.inr hz_seg))
      have h2_in : t₀.2.1 ∈ surfTriVerts t := by
        by_contra h2_not
        have hSub : surfTriVerts t₀ ∩ surfTriVerts t ⊆ ({t₀.2.2, t₀.1} : Set R3) := by
          rintro x ⟨hx0, hxt⟩
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
          rcases hx0 with h1 | rfl | h3
          · exact Or.inr h1
          · exact False.elim (h2_not hxt)
          · exact Or.inl h3
        have hz_seg : z_star ∈ segment ℝ t₀.2.2 t₀.1 := by
          rw [← convexHull_pair t₀.2.2 t₀.1]
          exact convexHull_mono hSub hz_inter
        exact hz_not_edges₀ (Or.inr hz_seg)
      have h3_in : t₀.2.2 ∈ surfTriVerts t := by
        by_contra h3_not
        have hSub : surfTriVerts t₀ ∩ surfTriVerts t ⊆ ({t₀.1, t₀.2.1} : Set R3) := by
          rintro x ⟨hx0, hxt⟩
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
          rcases hx0 with h1 | h2 | rfl
          · exact Or.inl h1
          · exact Or.inr h2
          · exact False.elim (h3_not hxt)
        have hz_seg : z_star ∈ segment ℝ t₀.1 t₀.2.1 := by
          rw [← convexHull_pair t₀.1 t₀.2.1]
          exact convexHull_mono hSub hz_inter
        exact hz_not_edges₀ (Or.inl (Or.inl hz_seg))
      have hSub0 : surfTriVerts t₀ ⊆ surfTriVerts t := by
        intro x hx
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact h1_in
        · exact h2_in
        · exact h3_in
      have hSub1 : surfTriVerts t ⊆ surfTriVerts t₀ := by
        intro x hx
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact hThreeInThree hv12_ne hv23_ne hv31_ne h1_in h2_in h3_in
        · have hPerm2 : surfTriVerts t = ({t.2.1, t.1, t.2.2} : Set R3) := by
            ext y; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          exact hThreeInThree hv12_ne hv23_ne hv31_ne
            (hPerm2 ▸ h1_in) (hPerm2 ▸ h2_in) (hPerm2 ▸ h3_in)
        · have hPerm3 : surfTriVerts t = ({t.2.2, t.1, t.2.1} : Set R3) := by
            ext y; simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          exact hThreeInThree hv12_ne hv23_ne hv31_ne
            (hPerm3 ▸ h1_in) (hPerm3 ▸ h2_in) (hPerm3 ▸ h3_in)
      exact ht_ne (hVertsUniq t ht t₀ ht₀ (Set.Subset.antisymm hSub1 hSub0))

    have hz_miss_segs : ∀ s ∈ triSegsList K, z_star ∉ segment ℝ s.1 s.2 := by
      intro s hs hz_seg
      obtain ⟨t, ht, hSubEdge⟩ := hSegInEdges K s hs
      by_cases ht_eq : t = t₀
      · subst ht_eq
        exact hz_not_edges₀ (hSubEdge hz_seg)
      · exact hz_miss_other t ht ht_eq (hEdgesSubHull t (hSubEdge hz_seg))

    obtain ⟨v, _, hv_ne, hv_norm, hv_line⟩ :=
      hLoc.1 normals_K (triSegsList K) z_star (BraidClosure.mkR3 1 0 0) 1
        hNormalsK_ne hz_miss_segs zero_lt_one
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hv_det : ∀ t ∈ K, det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v ≠ 0 := by
      intro t ht
      rw [← hInnerCross]
      exact hv_norm _ (List.mem_map.mpr ⟨t, ht, rfl⟩)

    let K_other : List (R3 × R3 × R3) :=
      K.filter (fun t => decide (t ≠ t₀))
    let C_other : Set R3 := surfCarrier K_other
    have hOpen_compl : IsOpen C_otherᶜ :=
      isOpen_compl_iff.mpr (hCompCarrier K_other).isClosed
    have hz_not_other : z_star ∈ C_otherᶜ := by
      intro hz_in
      rcases (hMemCarrierIff K_other z_star).mp hz_in with ⟨t, ht_filt, hz_t⟩
      simp only [K_other, List.mem_filter, decide_eq_true_eq] at ht_filt
      exact hz_miss_other t ht_filt.1 ht_filt.2 hz_t
    obtain ⟨r_sep, hr_sep_pos, hBall_sep⟩ :=
      Metric.isOpen_iff.mp hOpen_compl z_star hz_not_other

    let s₀ : ℝ := min (ε / (2 * ‖v‖)) (r_sep / (2 * ‖v‖))
    have h2v_pos : 0 < 2 * ‖v‖ := by positivity
    have hs₀_pos : 0 < s₀ := lt_min (div_pos hε h2v_pos) (div_pos hr_sep_pos h2v_pos)
    have hs₀_lt_eps : s₀ * ‖v‖ < ε := by
      have hle : s₀ * (2 * ‖v‖) ≤ ε := (le_div_iff₀ h2v_pos).mp (min_le_left _ _)
      have hpos : 0 < s₀ * ‖v‖ := mul_pos hs₀_pos hv_norm_pos
      linarith
    have hs₀_lt_sep : s₀ * ‖v‖ < r_sep := by
      have hle : s₀ * (2 * ‖v‖) ≤ r_sep := (le_div_iff₀ h2v_pos).mp (min_le_right _ _)
      have hpos : 0 < s₀ * ‖v‖ := mul_pos hs₀_pos hv_norm_pos
      linarith

    let q_minus : R3 := z_star - s₀ • v
    let q_plus : R3 := z_star + s₀ • v

    have hdist_qm : dist q_minus z_star = s₀ * ‖v‖ := by
      rw [dist_eq_norm]
      have hsub : q_minus - z_star = -(s₀ • v) := by dsimp [q_minus]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs₀_pos]
    have hdist_qp : dist q_plus z_star = s₀ * ‖v‖ := by
      rw [dist_eq_norm]
      have hsub : q_plus - z_star = s₀ • v := by dsimp [q_plus]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs₀_pos]

    have hqm_ball : q_minus ∈ Metric.ball z_star ε := by
      rw [Metric.mem_ball, hdist_qm]; exact hs₀_lt_eps
    have hqp_ball : q_plus ∈ Metric.ball z_star ε := by
      rw [Metric.mem_ball, hdist_qp]; exact hs₀_lt_eps
    have hqm_not_other : q_minus ∉ C_other :=
      hBall_sep (by rw [Metric.mem_ball, hdist_qm]; exact hs₀_lt_sep)
    have hqp_not_other : q_plus ∉ C_other :=
      hBall_sep (by rw [Metric.mem_ball, hdist_qp]; exact hs₀_lt_sep)

    obtain ⟨_, hqm_not_t0, hqp_not_t0, _, _, hHit_t0_m, hHit_t0_p⟩ :=
      (hLoc.2.1 t₀ hnc₀).2 v s₀ (hv_det t₀ ht₀) hs₀_pos

    have hqm_not_surf : q_minus ∉ surfCarrier K := by
      intro hIn
      rcases (hMemCarrierIff K q_minus).mp hIn with ⟨t, ht, hqt⟩
      by_cases ht_eq : t = t₀
      · subst ht_eq; exact hqm_not_t0 hqt
      · have ht_filt : t ∈ K_other := by
          simp only [K_other, List.mem_filter, decide_eq_true_eq]
          exact ⟨ht, ht_eq⟩
        exact hqm_not_other (Set.mem_biUnion ht_filt hqt)

    have hqp_not_surf : q_plus ∉ surfCarrier K := by
      intro hIn
      rcases (hMemCarrierIff K q_plus).mp hIn with ⟨t, ht, hqt⟩
      by_cases ht_eq : t = t₀
      · subst ht_eq; exact hqp_not_t0 hqt
      · have ht_filt : t ∈ K_other := by
          simp only [K_other, List.mem_filter, decide_eq_true_eq]
          exact ⟨ht, ht_eq⟩
        exact hqp_not_other (Set.mem_biUnion ht_filt hqt)

    have hqm_gen : senc_isGenericRayDir K q_minus v := by
      refine ⟨hv_ne, hv_det, hEdgesFromSegs K q_minus v ?_⟩
      intro s hs μ hMem
      have hShift : q_minus + μ • v = z_star + (μ - s₀) • v := by
        dsimp [q_minus]; module
      rw [hShift] at hMem
      exact hv_line s hs (μ - s₀) hMem

    have hqp_gen : senc_isGenericRayDir K q_plus v := by
      refine ⟨hv_ne, hv_det, hEdgesFromSegs K q_plus v ?_⟩
      intro s hs μ hMem
      have hShift : q_plus + μ • v = z_star + (μ + s₀) • v := by
        dsimp [q_plus]; module
      rw [hShift] at hMem
      exact hv_line s hs (μ + s₀) hMem

    have hHit_other : ∀ t ∈ K, t ≠ t₀ →
        senc_rayHitZ2 t q_minus v = senc_rayHitZ2 t q_plus v := by
      intro t ht ht_ne
      have ht_filt : t ∈ K_other := by
        simp only [K_other, List.mem_filter, decide_eq_true_eq]
        exact ⟨ht, ht_ne⟩
      have hHitIff :
          (∃ lam : ℝ, 0 < lam ∧ q_minus + lam • v ∈ surfTriHull t) ↔
          (∃ lam : ℝ, 0 < lam ∧ q_plus + lam • v ∈ surfTriHull t) := by
        constructor
        · rintro ⟨lam, hlam_pos, hInHull⟩
          have hShift1 : q_minus + lam • v = z_star + (lam - s₀) • v := by
            dsimp [q_minus]; module
          have hInOther : z_star + (lam - s₀) • v ∈ C_other := by
            rw [← hShift1]
            exact Set.mem_biUnion ht_filt hInHull
          have hNotBall : z_star + (lam - s₀) • v ∉ Metric.ball z_star r_sep :=
            fun hB => hBall_sep hB hInOther
          rw [Metric.mem_ball, not_lt, dist_eq_norm, add_sub_cancel_left,
              norm_smul, Real.norm_eq_abs] at hNotBall
          have hlt_mul : s₀ * ‖v‖ < |lam - s₀| * ‖v‖ := lt_of_lt_of_le hs₀_lt_sep hNotBall
          have hs₀_lt_abs : s₀ < |lam - s₀| := by nlinarith
          have hs₀_lt_diff : s₀ < lam - s₀ := by
            rcases lt_abs.mp hs₀_lt_abs with hpos_d | hneg_d
            · exact hpos_d
            · exfalso; linarith
          refine ⟨lam - 2 * s₀, by linarith, ?_⟩
          have hShift2 : q_plus + (lam - 2 * s₀) • v = q_minus + lam • v := by
            dsimp [q_minus, q_plus]; module
          rw [hShift2]
          exact hInHull
        · rintro ⟨lam', hlam'_pos, hInHull⟩
          refine ⟨lam' + 2 * s₀, by linarith, ?_⟩
          have hShift : q_minus + (lam' + 2 * s₀) • v = q_plus + lam' • v := by
            dsimp [q_minus, q_plus]; module
          rw [hShift]
          exact hInHull
      unfold senc_rayHitZ2
      simp only [hHitIff]

    have hParJump : senc_rayParity K q_minus v = senc_rayParity K q_plus v + 1 := by
      unfold senc_rayParity
      refine hSumJump K t₀
        (fun t => senc_rayHitZ2 t q_minus v)
        (fun t => senc_rayHitZ2 t q_plus v)
        hNodup ht₀ ?_ hHit_other
      rw [hHit_t0_m, hHit_t0_p, zero_add]

    exact ⟨q_minus, q_plus, v, hqm_ball, hqm_not_surf, hqm_gen,
      hqp_ball, hqp_not_surf, hqp_gen, hParJump⟩

  exact ⟨hCompSurf, hNeSurf, hExGen, hStab, hExtGoal, hJumpGoal⟩


theorem poly_sphere_ray_parity_invariance_and_nullhomotopy (_hLoc : senc_LocalRayParityToolkitProp)
    (K : List (R3 × R3 × R3))
    (hConf : IsConformingTriList K)
    (hMan : PolySphereManifoldSpec K) :
    ∃ Ω_par : R3 → ZMod 2,
      (∀ y : R3, y ∉ surfCarrier K →
        ∀ v : R3, senc_isGenericRayDir K y v → Ω_par y = senc_rayParity K y v) ∧
      IsOpen {y : R3 | y ∉ surfCarrier K ∧ Ω_par y = 0} ∧
      IsOpen {y : R3 | y ∉ surfCarrier K ∧ Ω_par y = 1} ∧
      (∃ R_ext : ℝ, 0 < R_ext ∧
        ∀ y : R3, y ∉ closedCube3 R_ext → y ∉ surfCarrier K ∧ Ω_par y = 0) ∧
      (∀ t₀ ∈ K,
        let z_star : R3 := (1 / 3 : ℝ) • (t₀.1 + t₀.2.1 + t₀.2.2)
        ∀ ε : ℝ, 0 < ε →
          ∃ q₀ q₁ : R3,
            q₀ ∈ Metric.ball z_star ε ∧ q₀ ∉ surfCarrier K ∧ Ω_par q₀ = 0 ∧
            q₁ ∈ Metric.ball z_star ε ∧ q₁ ∉ surfCarrier K ∧ Ω_par q₁ = 1) ∧
      (∀ (p₀ q_star : R3) (H : ℝ × R3 → R3),
        ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ surfCarrier K) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ surfCarrier K, H (s, z) ≠ p₀) →
        (∀ z ∈ surfCarrier K, H (0, z) = z) →
        (∀ z ∈ surfCarrier K, H (1, z) = q_star) →
        p₀ ∉ surfCarrier K ∧ Ω_par p₀ = 0) :=
by
  classical
  obtain ⟨hCompSurf, hNeSurf, hExGen, hStab, hExtRaw, hJumpRaw⟩ :=
    conforming_list_ray_stability_exterior_and_jump _hLoc K hConf hMan.2.1 hMan.2.2.2.1
  obtain ⟨hPosScale, hPerpBridge, hRotFam⟩ := planar_rotation_family_and_ray_equivariance

  have hInnerCross : ∀ u w v : R3, inner ℝ (crossR3 u w) v = det3Vec u w v := by
    intro u w v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3, det3Vec]
    ring

  have hCrossNeZero : ∀ t : R3 × R3 × R3,
      ¬ Collinear ℝ (surfTriVerts t) → crossR3 (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 := by
    rintro ⟨a, b, c⟩ hnc hcr
    apply hnc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    have h0 : (b 1 - a 1) * (c 2 - a 2) - (b 2 - a 2) * (c 1 - a 1) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 0) hcr
    have h1 : (b 2 - a 2) * (c 0 - a 0) - (b 0 - a 0) * (c 2 - a 2) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 1) hcr
    have h2 : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
      simpa [crossR3, BraidClosure.mkR3] using congrArg (fun x : R3 => x 2) hcr
    by_cases hba : b = a
    · refine ⟨a, c - a, fun p hp => ?_⟩
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hba]⟩
      · exact ⟨1, by simp⟩
    · have hex : ∃ k : Fin 3, b k - a k ≠ 0 := by
        by_contra hall
        apply hba
        ext k
        have hk : b k - a k = 0 := Classical.not_not.mp (not_exists.mp hall k)
        linarith
      obtain ⟨k, hbk⟩ := hex
      refine ⟨a, b - a, fun p hp => ?_⟩
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hpa | hpb | hpc
      · rw [hpa]; exact ⟨0, by simp⟩
      · rw [hpb]; exact ⟨1, by simp⟩
      · rw [hpc]
        refine ⟨(c k - a k) / (b k - a k), ?_⟩
        ext i
        change c i = ((c k - a k) / (b k - a k)) * (b i - a i) + a i
        fin_cases k <;> fin_cases i <;> dsimp at hbk ⊢ <;> field_simp [hbk] <;> linarith

  let normals_K : List R3 := K.map (fun t => crossR3 (t.2.1 - t.1) (t.2.2 - t.1))
  have hNormalsK_ne : ∀ n ∈ normals_K, n ≠ 0 := by
    intro n hn
    rcases List.mem_map.mp hn with ⟨t, ht, rfl⟩
    exact hCrossNeZero t (hConf.2.1 t ht)

  let triSegsList : List (R3 × R3 × R3) → List (R3 × R3) :=
    fun L => L.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])

  have hTriVertInHull : ∀ τ : R3 × R3 × R3,
      τ.1 ∈ surfTriHull τ ∧ τ.2.1 ∈ surfTriHull τ ∧ τ.2.2 ∈ surfTriHull τ := by
    intro τ
    refine ⟨subset_convexHull ℝ (surfTriVerts τ) (by simp [surfTriVerts]),
      subset_convexHull ℝ (surfTriVerts τ) (by simp [surfTriVerts]),
      subset_convexHull ℝ (surfTriVerts τ) (by simp [surfTriVerts])⟩

  have hTriSegsSubSurf : ∀ L : List (R3 × R3 × R3),
      (∀ τ ∈ L, surfTriHull τ ⊆ surfCarrier K) →
      ∀ s ∈ triSegsList L, segment ℝ s.1 s.2 ⊆ surfCarrier K := by
    intro L hSub s hs
    rcases List.mem_flatMap.mp hs with ⟨τ, hτ, hs_mem⟩
    have hv := hTriVertInHull τ
    have hConvHull : Convex ℝ (surfTriHull τ) := convex_convexHull ℝ (surfTriVerts τ)
    have hSegHull : segment ℝ s.1 s.2 ⊆ surfTriHull τ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
      rcases hs_mem with rfl | rfl | rfl
      · exact hConvHull.segment_subset hv.1 hv.2.1
      · exact hConvHull.segment_subset hv.2.1 hv.2.2
      · exact hConvHull.segment_subset hv.2.2 hv.1
    exact Set.Subset.trans hSegHull (hSub τ hτ)

  have hSegsK_sub : ∀ s ∈ triSegsList K, segment ℝ s.1 s.2 ⊆ surfCarrier K :=
    hTriSegsSubSurf K (fun t ht x hx => Set.mem_biUnion ht hx)

  have hEdgesFromSegs : ∀ (L : List (R3 × R3 × R3)) (p v : R3),
      (∀ s ∈ triSegsList L, ∀ μ : ℝ, p + μ • v ∉ segment ℝ s.1 s.2) →
      ∀ τ ∈ L, ∀ lam : ℝ, 0 < lam → p + lam • v ∉ surfTriEdges τ := by
    intro L p v hAvoid τ hτ lam _ hMem
    rcases hMem with (h1 | h2) | h3
    · exact hAvoid (τ.1, τ.2.1)
        (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) lam h1
    · exact hAvoid (τ.2.1, τ.2.2)
        (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) lam h2
    · exact hAvoid (τ.2.2, τ.1)
        (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) lam h3

  have hHomotopyBridge : ∀ (p₀ : R3) (H : ℝ × R3 → R3) (v_target : R3) (r_ball : ℝ),
      0 < r_ball →
      ∀ (extraSegs : List (R3 × R3 × R3) → List (R3 × R3)),
        ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ surfCarrier K) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ surfCarrier K, H (s, z) ≠ p₀) →
        (∀ z ∈ surfCarrier K, H (0, z) = z) →
        (∀ S : List (R3 × R3 × R3),
          (∀ τ ∈ S, surfTriHull τ ⊆ surfCarrier K) →
          ∀ s ∈ extraSegs S, p₀ ∉ segment ℝ s.1 s.2) →
        p₀ ∉ surfCarrier K ∧
        ∃ (K_sub : List (R3 × R3 × R3)) (v_cob : R3),
          (∀ τ ∈ K_sub, surfTriHull τ ⊆ surfCarrier K) ∧
          (∀ p v : R3,
            (∀ t ∈ K, det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v ≠ 0) →
            (∀ τ ∈ K_sub, ∀ lam : ℝ, 0 < lam → p + lam • v ∉ surfTriEdges τ) →
            senc_rayParity K_sub p v = senc_rayParity K p v) ∧
          v_cob ∈ Metric.ball v_target r_ball ∧
          senc_isGenericRayDir K p₀ v_cob ∧
          (∀ s ∈ extraSegs K_sub, ∀ μ : ℝ, p₀ + μ • v_cob ∉ segment ℝ s.1 s.2) ∧
          senc_rayParity K p₀ v_cob =
            senc_rayParity (K_sub.map (fun τ => (H (1, τ.1), H (1, τ.2.1), H (1, τ.2.2))))
              p₀ v_cob := by
    intro p₀ H v_target r_ball hr_ball extraSegs hContH hAvoidH hH0 hExtraMiss
    have hp₀_not_surf : p₀ ∉ surfCarrier K := by
      intro hp₀
      exact hAvoidH 0 ⟨le_rfl, zero_le_one⟩ p₀ hp₀ (hH0 p₀ hp₀)
    refine ⟨hp₀_not_surf, ?_⟩
    let W : Set (ℝ × R3) := Set.Icc (0 : ℝ) 1 ×ˢ surfCarrier K
    have hCompW : IsCompact W := isCompact_Icc.prod hCompSurf
    obtain ⟨z_ne, hz_ne⟩ := hNeSurf
    have hNeW : W.Nonempty := ⟨(0, z_ne), ⟨le_rfl, zero_le_one⟩, hz_ne⟩
    have hContNorm : ContinuousOn (fun q : ℝ × R3 => ‖H q - p₀‖) W :=
      (hContH.sub continuousOn_const).norm
    obtain ⟨q_min, hq_min, hMinW⟩ := hCompW.exists_isMinOn hNeW hContNorm
    let ε₀ : ℝ := ‖H q_min - p₀‖
    have hε₀_pos : 0 < ε₀ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hAvoidH q_min.1 hq_min.1 q_min.2 hq_min.2))
    have hClear : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ surfCarrier K, ε₀ ≤ ‖H (s, z) - p₀‖ :=
      fun s hs z hz => isMinOn_iff.mp hMinW (s, z) ⟨hs, hz⟩
    obtain ⟨δ_uc, hδ_uc_pos, hUC⟩ :=
      Metric.uniformContinuousOn_iff.mp
        (hCompW.uniformContinuousOn_of_continuous hContH) (ε₀ / 2) (by linarith)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ_uc)
    let N : ℕ := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right N₀ 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hInvN_lt : 1 / (N : ℝ) < δ_uc := by
      have hN₀_le : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left N₀ 1)
      have h1 : 1 / δ_uc < (N : ℝ) := lt_of_lt_of_le hN₀ hN₀_le
      have hprod : 1 < (N : ℝ) * δ_uc := (div_lt_iff₀ hδ_uc_pos).mp h1
      exact (div_lt_iff₀ hN_pos).mpr (by linarith)
    obtain ⟨K_sub, hNodup_sub, hProps_sub, hEdgePair_sub, hParity_sub⟩ :=
      conforming_sphere_lex_subdiv_and_edge_pairing _hLoc K hConf hMan δ_uc hδ_uc_pos
    have hSubSurf : ∀ τ ∈ K_sub, surfTriHull τ ⊆ surfCarrier K :=
      fun τ hτ => (hProps_sub τ hτ).2.2.2.1
    let G : ℕ → R3 → R3 := fun r x => H ((r : ℝ) / (N : ℝ), x)
    have hHullMiss : ∀ r < N, ∀ τ ∈ K_sub,
        p₀ ∉ convexHull ℝ
          ({G r τ.1, G r τ.2.1, G r τ.2.2,
            G (r + 1) τ.1, G (r + 1) τ.2.1, G (r + 1) τ.2.2} : Set R3) := by
      intro r hr τ hτ hp_in
      let c_pt : R3 := G r τ.1
      have hr_Icc : (r : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (Nat.cast_nonneg r) (le_of_lt hN_pos), ?_⟩
        rw [div_le_one hN_pos]
        exact_mod_cast Nat.le_of_lt hr
      have hr1_Icc : ((r + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos), ?_⟩
        rw [div_le_one hN_pos]
        exact_mod_cast hr
      have hτ_verts := hTriVertInHull τ
      have hτ1_surf : τ.1 ∈ surfCarrier K := hSubSurf τ hτ hτ_verts.1
      have hDiam_τ := (hProps_sub τ hτ).2.2.2.2
      have hVertInBall : ∀ (r' : ℕ), (r' = r ∨ r' = r + 1) →
          ∀ x ∈ surfTriHull τ, G r' x ∈ Metric.ball c_pt (ε₀ / 2) := by
        intro r' hr' x hx
        have hx_surf : x ∈ surfCarrier K := hSubSurf τ hτ hx
        have hr'_Icc : (r' : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
          rcases hr' with rfl | rfl
          · exact hr_Icc
          · exact hr1_Icc
        have ht_dist : dist ((r' : ℝ) / (N : ℝ)) ((r : ℝ) / (N : ℝ)) < δ_uc := by
          rw [Real.dist_eq]
          rcases hr' with rfl | rfl
          · simp [hδ_uc_pos]
          · have hdiff : (((r + 1 : ℕ) : ℝ) / (N : ℝ)) - ((r : ℝ) / (N : ℝ)) = 1 / (N : ℝ) := by
              push_cast
              ring
            rw [hdiff, abs_of_pos (div_pos zero_lt_one hN_pos)]
            exact hInvN_lt
        have hx_dist : dist x τ.1 < δ_uc := by
          rw [dist_eq_norm]
          exact hDiam_τ x hx τ.1 hτ_verts.1
        have hprod_dist : dist ((r' : ℝ) / (N : ℝ), x) ((r : ℝ) / (N : ℝ), τ.1) < δ_uc := by
          rw [Prod.dist_eq]
          exact max_lt ht_dist hx_dist
        exact hUC ((r' : ℝ) / (N : ℝ), x) ⟨hr'_Icc, hx_surf⟩
          ((r : ℝ) / (N : ℝ), τ.1) ⟨hr_Icc, hτ1_surf⟩ hprod_dist
      have hSubBall : ({G r τ.1, G r τ.2.1, G r τ.2.2,
          G (r + 1) τ.1, G (r + 1) τ.2.1, G (r + 1) τ.2.2} : Set R3) ⊆
          Metric.ball c_pt (ε₀ / 2) := by
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hVertInBall r (Or.inl rfl) τ.1 hτ_verts.1
        · exact hVertInBall r (Or.inl rfl) τ.2.1 hτ_verts.2.1
        · exact hVertInBall r (Or.inl rfl) τ.2.2 hτ_verts.2.2
        · exact hVertInBall (r + 1) (Or.inr rfl) τ.1 hτ_verts.1
        · exact hVertInBall (r + 1) (Or.inr rfl) τ.2.1 hτ_verts.2.1
        · exact hVertInBall (r + 1) (Or.inr rfl) τ.2.2 hτ_verts.2.2
      have hp_ball : p₀ ∈ Metric.ball c_pt (ε₀ / 2) :=
        convexHull_min hSubBall (convex_ball c_pt (ε₀ / 2)) hp_in
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hp_ball
      have hp_ge : ε₀ ≤ ‖c_pt - p₀‖ := hClear ((r : ℝ) / (N : ℝ)) hr_Icc τ.1 hτ1_surf
      linarith
    let allExtraSegs : List (R3 × R3) :=
      (triSegsList K ++ triSegsList K_sub) ++ extraSegs K_sub
    have hAllSegMiss : ∀ s ∈ allExtraSegs, p₀ ∉ segment ℝ s.1 s.2 := by
      intro s hs
      rcases List.mem_append.mp hs with hKKsub | hEx
      · rcases List.mem_append.mp hKKsub with hK_s | hKsub_s
        · exact fun hp => hp₀_not_surf (hSegsK_sub s hK_s hp)
        · exact fun hp => hp₀_not_surf (hTriSegsSubSurf K_sub hSubSurf s hKsub_s hp)
      · exact hExtraMiss K_sub hSubSurf s hEx
    obtain ⟨v_cob, hv_ball, hv_ne, hv_norm, hv_seg, hv_parEq⟩ :=
      prism_cobordism_generic_ray_and_parity_eq _hLoc N hN1 K_sub hNodup_sub
        (fun τ hτ => ⟨(hProps_sub τ hτ).1, (hProps_sub τ hτ).2.1⟩)
        hEdgePair_sub G p₀ v_target r_ball hr_ball
        normals_K hNormalsK_ne allExtraSegs hAllSegMiss hHullMiss
    have hv_detK : ∀ t ∈ K, det3Vec (t.2.1 - t.1) (t.2.2 - t.1) v_cob ≠ 0 := by
      intro t ht
      rw [← hInnerCross]
      exact hv_norm _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have hv_edgesK : ∀ t ∈ K, ∀ lam : ℝ, 0 < lam → p₀ + lam • v_cob ∉ surfTriEdges t :=
      hEdgesFromSegs K p₀ v_cob
        (fun s hs => hv_seg s (List.mem_append_left _ (List.mem_append_left _ hs)))
    have hv_edgesSub : ∀ τ ∈ K_sub, ∀ lam : ℝ, 0 < lam → p₀ + lam • v_cob ∉ surfTriEdges τ :=
      hEdgesFromSegs K_sub p₀ v_cob
        (fun s hs => hv_seg s (List.mem_append_left _ (List.mem_append_right _ hs)))
    have hv_extra : ∀ s ∈ extraSegs K_sub, ∀ μ : ℝ, p₀ + μ • v_cob ∉ segment ℝ s.1 s.2 :=
      fun s hs => hv_seg s (List.mem_append_right _ hs)
    have hMap0 : K_sub.map (fun τ => (G 0 τ.1, G 0 τ.2.1, G 0 τ.2.2)) = K_sub := by
      conv_rhs => rw [← List.map_id K_sub]
      refine List.map_congr_left (fun τ hτ => ?_)
      have hvt := hTriVertInHull τ
      have h0div : ((0 : ℕ) : ℝ) / (N : ℝ) = 0 := by simp
      dsimp only [G, id]
      rw [h0div, hH0 τ.1 (hSubSurf τ hτ hvt.1),
        hH0 τ.2.1 (hSubSurf τ hτ hvt.2.1),
        hH0 τ.2.2 (hSubSurf τ hτ hvt.2.2)]
    have hMapN : K_sub.map (fun τ => (G N τ.1, G N τ.2.1, G N τ.2.2)) =
        K_sub.map (fun τ => (H (1, τ.1), H (1, τ.2.1), H (1, τ.2.2))) := by
      refine List.map_congr_left (fun τ _ => ?_)
      dsimp only [G]
      rw [div_self hN_ne]
    rw [hMap0, hMapN] at hv_parEq
    refine ⟨K_sub, v_cob, hSubSurf, hParity_sub, hv_ball,
      ⟨hv_ne, hv_detK, hv_edgesK⟩, hv_extra, ?_⟩
    exact (hParity_sub p₀ v_cob hv_detK hv_edgesSub).symm.trans hv_parEq

  have hDirIndepLinIndep : ∀ (y u₁ u₂ : R3),
      y ∉ surfCarrier K →
      ‖u₁‖ = 1 → ‖u₂‖ = 1 →
      senc_isGenericRayDir K y u₁ →
      senc_isGenericRayDir K y u₂ →
      u₂ - inner ℝ u₁ u₂ • u₁ ≠ 0 →
      senc_rayParity K y u₁ = senc_rayParity K y u₂ := by
    intro y u₁ u₂ hy hu₁_norm hu₂_norm hu₁_gen hu₂_gen hIndep
    obtain ⟨H_rot, A_end, A_end_inv, hCont_rot, hAvoid_rot, hRot0, hRot1,
      _, _, _, hLin_u, hIso_A, hHitEq, hSegEq⟩ :=
      hRotFam y u₁ u₂ hu₁_norm hu₂_norm hIndep
    obtain ⟨δ₁, hδ₁_pos, hStab₁⟩ := hStab y u₁ hy hu₁_gen
    obtain ⟨δ₂, hδ₂_pos, hStab₂⟩ := hStab y u₂ hy hu₂_gen
    let δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    let extraSegsRot : List (R3 × R3 × R3) → List (R3 × R3) :=
      fun S => (triSegsList S).map (fun s => (A_end s.1, A_end s.2))
    have hExtraMissRot : ∀ S : List (R3 × R3 × R3),
        (∀ τ ∈ S, surfTriHull τ ⊆ surfCarrier K) →
        ∀ s ∈ extraSegsRot S, y ∉ segment ℝ s.1 s.2 := by
      intro S hSub s hs hy_seg
      rcases List.mem_map.mp hs with ⟨e, he, rfl⟩
      have hy_zero : y + (0 : ℝ) • (0 : R3) ∈ segment ℝ (A_end e.1) (A_end e.2) := by
        simpa using hy_seg
      have hy_orig : y ∈ segment ℝ e.1 e.2 := by
        simpa using (hSegEq e.1 e.2 0 0).mpr hy_zero
      exact hy (hTriSegsSubSurf S hSub e he hy_orig)
    obtain ⟨_, K_sub, v_cob, _, hParity_sub, hv_ball, _, hv_extra, hBridgeEq⟩ :=
      hHomotopyBridge y H_rot u₂ δ hδ_pos extraSegsRot
        hCont_rot.continuousOn
        (fun s hs z hz => hAvoid_rot s hs z (fun hEq => hy (hEq ▸ hz)))
        (fun z _ => hRot0 z) hExtraMissRot
    have hv_ball₂ : v_cob ∈ Metric.ball u₂ δ₂ :=
      Metric.ball_subset_ball (min_le_right δ₁ δ₂) hv_ball
    have hPar_u₂ : senc_rayParity K y v_cob = senc_rayParity K y u₂ :=
      (hStab₂ y (Metric.mem_ball_self hδ₂_pos) v_cob hv_ball₂).2.2
    let v₁' : R3 := A_end_inv.linear v_cob
    have hv₁'_ball₁ : v₁' ∈ Metric.ball u₁ δ₁ := by
      rw [Metric.mem_ball, dist_eq_norm, ← hLin_u, ← LinearMap.map_sub, hIso_A]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hv_ball) (min_le_left δ₁ δ₂)
    obtain ⟨_, hv₁'_gen, hPar_u₁⟩ :=
      hStab₁ y (Metric.mem_ball_self hδ₁_pos) v₁' hv₁'_ball₁
    have hv₁'_edgesSub : ∀ τ ∈ K_sub, ∀ lam : ℝ, 0 < lam → y + lam • v₁' ∉ surfTriEdges τ := by
      refine hEdgesFromSegs K_sub y v₁' (fun e he μ hMem => ?_)
      have hMemA : y + μ • v_cob ∈ segment ℝ (A_end e.1) (A_end e.2) :=
        (hSegEq e.1 e.2 v_cob μ).mp hMem
      exact hv_extra (A_end e.1, A_end e.2) (List.mem_map.mpr ⟨e, he, rfl⟩) μ hMemA
    have hTopEq : senc_rayParity
        (K_sub.map (fun τ => (H_rot (1, τ.1), H_rot (1, τ.2.1), H_rot (1, τ.2.2)))) y v_cob =
        senc_rayParity K_sub y v₁' := by
      unfold senc_rayParity
      rw [List.map_map]
      congr 1
      refine List.map_congr_left (fun τ _ => ?_)
      dsimp only [Function.comp_apply]
      rw [hRot1 τ.1, hRot1 τ.2.1, hRot1 τ.2.2, hHitEq τ v_cob]
    calc senc_rayParity K y u₁
        = senc_rayParity K y v₁' := hPar_u₁.symm
      _ = senc_rayParity K_sub y v₁' := (hParity_sub y v₁' hv₁'_gen.2.1 hv₁'_edgesSub).symm
      _ = senc_rayParity
            (K_sub.map (fun τ => (H_rot (1, τ.1), H_rot (1, τ.2.1), H_rot (1, τ.2.2))))
            y v_cob := hTopEq.symm
      _ = senc_rayParity K y v_cob := hBridgeEq.symm
      _ = senc_rayParity K y u₂ := hPar_u₂

  have hNormalize : ∀ (y v : R3), senc_isGenericRayDir K y v →
      ‖(‖v‖⁻¹ • v)‖ = 1 ∧
      senc_isGenericRayDir K y (‖v‖⁻¹ • v) ∧
      senc_rayParity K y (‖v‖⁻¹ • v) = senc_rayParity K y v := by
    intro y v hv
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv.1
    have hc_pos : 0 < ‖v‖⁻¹ := inv_pos.mpr hv_pos
    obtain ⟨hGenIff, hParEq⟩ := hPosScale K y v ‖v‖⁻¹ hc_pos
    refine ⟨?_, hGenIff.mpr hv, hParEq⟩
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos), inv_mul_cancel₀ (ne_of_gt hv_pos)]

  have hDirIndep : ∀ (y : R3), y ∉ surfCarrier K →
      ∀ (v₁ v₂ : R3), senc_isGenericRayDir K y v₁ → senc_isGenericRayDir K y v₂ →
        senc_rayParity K y v₁ = senc_rayParity K y v₂ := by
    intro y hy v₁ v₂ hv₁ hv₂
    obtain ⟨hu₁_norm, hu₁_gen, hu₁_par⟩ := hNormalize y v₁ hv₁
    obtain ⟨hu₂_norm, hu₂_gen, hu₂_par⟩ := hNormalize y v₂ hv₂
    set u₁ : R3 := ‖v₁‖⁻¹ • v₁
    set u₂ : R3 := ‖v₂‖⁻¹ • v₂
    rw [← hu₁_par, ← hu₂_par]
    by_cases hIndep : u₂ - inner ℝ u₁ u₂ • u₁ ≠ 0
    · exact hDirIndepLinIndep y u₁ u₂ hy hu₁_norm hu₂_norm hu₁_gen hu₂_gen hIndep
    · have hIndep0 : u₂ - inner ℝ u₁ u₂ • u₁ = 0 := Classical.not_not.mp hIndep
      have hu₁_ne : u₁ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hu₁_norm; norm_num at hu₁_norm
      obtain ⟨w_perp, hw_ne, _, hw_bridge⟩ := hPerpBridge u₁ hu₁_ne
      have hNormAug : ∀ n ∈ w_perp :: normals_K, n ≠ 0 := by
        intro n hn
        rcases List.mem_cons.mp hn with rfl | hmem
        · exact hw_ne
        · exact hNormalsK_ne n hmem
      have hSegsMissY : ∀ s ∈ triSegsList K, y ∉ segment ℝ s.1 s.2 :=
        fun s hs hy_s => hy (hSegsK_sub s hs hy_s)
      obtain ⟨v_mid, _, hv_mid_ne, hv_mid_norm, hv_mid_seg⟩ :=
        _hLoc.1 (w_perp :: normals_K) (triSegsList K) y w_perp 1 hNormAug hSegsMissY zero_lt_one
      have hv_mid_gen : senc_isGenericRayDir K y v_mid :=
        ⟨hv_mid_ne,
         fun t ht => by
           rw [← hInnerCross]
           exact hv_mid_norm _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩)),
         hEdgesFromSegs K y v_mid hv_mid_seg⟩
      obtain ⟨hu_mid_norm, hu_mid_gen, _⟩ := hNormalize y v_mid hv_mid_gen
      set u_mid : R3 := ‖v_mid‖⁻¹ • v_mid
      have hw_umid : inner ℝ w_perp u_mid ≠ 0 := by
        rw [inner_smul_right]
        exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv_mid_ne))
          (hv_mid_norm w_perp List.mem_cons_self)
      obtain ⟨hIndep1, hIndep2⟩ := hw_bridge u₂ u_mid hu₁_norm hu₂_norm hIndep0 hu_mid_norm hw_umid
      exact (hDirIndepLinIndep y u₁ u_mid hy hu₁_norm hu_mid_norm hu₁_gen hu_mid_gen hIndep1).trans
        (hDirIndepLinIndep y u_mid u₂ hy hu_mid_norm hu₂_norm hu_mid_gen hu₂_gen hIndep2)

  let Ω_par : R3 → ZMod 2 := fun y =>
    if hy : y ∉ surfCarrier K then senc_rayParity K y (Classical.choose (hExGen y hy)) else 0

  have hClause1 : ∀ y : R3, y ∉ surfCarrier K →
      ∀ v : R3, senc_isGenericRayDir K y v → Ω_par y = senc_rayParity K y v := by
    intro y hy v hv
    dsimp only [Ω_par]
    simp only [hy]
    exact hDirIndep y hy (Classical.choose (hExGen y hy)) v
      (Classical.choose_spec (hExGen y hy)) hv

  have hOpenVal : ∀ c : ZMod 2, IsOpen {y : R3 | y ∉ surfCarrier K ∧ Ω_par y = c} := by
    intro c
    rw [Metric.isOpen_iff]
    rintro y₀ ⟨hy₀, hΩ₀⟩
    let v₀ : R3 := Classical.choose (hExGen y₀ hy₀)
    have hv₀ : senc_isGenericRayDir K y₀ v₀ := Classical.choose_spec (hExGen y₀ hy₀)
    obtain ⟨δ, hδ, hBall⟩ := hStab y₀ v₀ hy₀ hv₀
    refine ⟨δ, hδ, fun y' hy' => ?_⟩
    obtain ⟨hy'_not, hv₀', hEqPar⟩ := hBall y' hy' v₀ (Metric.mem_ball_self hδ)
    refine ⟨hy'_not, ?_⟩
    rw [hClause1 y' hy'_not v₀ hv₀', hEqPar, ← hClause1 y₀ hy₀ v₀ hv₀, hΩ₀]

  refine ⟨Ω_par, hClause1, hOpenVal 0, hOpenVal 1, ?_, ?_, ?_⟩
  · obtain ⟨R_ext, hR_ext, hExt⟩ := hExtRaw
    refine ⟨R_ext, hR_ext, fun y hy => ?_⟩
    obtain ⟨hy_not, v, hv_gen, hv_zero⟩ := hExt y hy
    exact ⟨hy_not, (hClause1 y hy_not v hv_gen).trans hv_zero⟩
  · intro t₀ ht₀ z_star ε hε
    obtain ⟨q_minus, q_plus, v, hqm_ball, hqm_not, hqm_gen, hqp_ball, hqp_not, hqp_gen, hJumpEq⟩ :=
      hJumpRaw t₀ ht₀ ε hε
    have hΩ_jump : Ω_par q_minus = Ω_par q_plus + 1 := by
      rw [hClause1 q_minus hqm_not v hqm_gen, hClause1 q_plus hqp_not v hqp_gen, hJumpEq]
    have hCases : Ω_par q_plus = 0 ∨ Ω_par q_plus = 1 := by
      generalize Ω_par q_plus = c
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hCases with hp0 | hp1
    · rw [hp0, zero_add] at hΩ_jump
      exact ⟨q_plus, q_minus, hqp_ball, hqp_not, hp0, hqm_ball, hqm_not, hΩ_jump⟩
    · have hm0 : Ω_par q_minus = 0 := by
        rw [hΩ_jump, hp1]
        exact CharTwo.add_self_eq_zero (1 : ZMod 2)
      exact ⟨q_minus, q_plus, hqm_ball, hqm_not, hm0, hqp_ball, hqp_not, hp1⟩
  · intro p₀ q_star H hContH hAvoidH hH0 hH1
    obtain ⟨z₀, hz₀⟩ := hNeSurf
    have hq_ne : q_star ≠ p₀ := by
      rw [← hH1 z₀ hz₀]
      exact hAvoidH 1 ⟨zero_le_one, le_rfl⟩ z₀ hz₀
    have hp₀_not_qseg : p₀ ∉ segment ℝ q_star q_star := by
      rw [segment_same]
      exact fun h => hq_ne h.symm
    obtain ⟨hp₀_not_surf, K_sub, v_cob, hSubSurf, _, _, hv_cob_gen, hv_cob_qstar, hBridgeEq⟩ :=
      hHomotopyBridge p₀ H (BraidClosure.mkR3 1 0 0) 1 zero_lt_one (fun _ => [(q_star, q_star)])
        hContH hAvoidH hH0
        (fun _ _ s hs => by rcases List.mem_singleton.mp hs with rfl; exact hp₀_not_qseg)
    have hHullConst : surfTriHull (q_star, q_star, q_star) = ({q_star} : Set R3) := by
      unfold surfTriHull surfTriVerts
      have hSet : ({q_star, q_star, q_star} : Set R3) = {q_star} := by ext x; simp
      rw [hSet, convexHull_singleton]
    have hTopZero : senc_rayParity
        (K_sub.map (fun τ => (H (1, τ.1), H (1, τ.2.1), H (1, τ.2.2)))) p₀ v_cob = 0 := by
      unfold senc_rayParity
      refine List.sum_eq_zero ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      rcases List.mem_map.mp ht with ⟨τ, hτ, rfl⟩
      have hvt := hTriVertInHull τ
      rw [hH1 τ.1 (hSubSurf τ hτ hvt.1),
        hH1 τ.2.1 (hSubSurf τ hτ hvt.2.1),
        hH1 τ.2.2 (hSubSurf τ hτ hvt.2.2)]
      unfold senc_rayHitZ2
      have hNoHit : ¬ ∃ lam : ℝ, 0 < lam ∧ p₀ + lam • v_cob ∈ surfTriHull (q_star, q_star, q_star) := by
        rw [hHullConst]
        rintro ⟨lam, _, hEq⟩
        rw [Set.mem_singleton_iff] at hEq
        have hInSeg : p₀ + lam • v_cob ∈ segment ℝ q_star q_star := by
          rw [hEq, segment_same]
          exact rfl
        exact hv_cob_qstar (q_star, q_star) (List.mem_singleton.mpr rfl) lam hInSeg
      simp [hNoHit]
    refine ⟨hp₀_not_surf, ?_⟩
    rw [hClause1 p₀ hp₀_not_surf v_cob hv_cob_gen, hBridgeEq, hTopZero]


theorem bicollar_parity_ball_and_chamber_partition (_hTK : PAOrientedToolkitProp)
    (K : List (R3 × R3 × R3))
    (hConf : IsConformingTriList K)
    (b_two : R3 → R3)
    (hPA_two : IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 (7 / 8)) b_two)
    (hInj_two : Set.InjOn b_two (closedCube3 (9 / 8) \ openCube3 (7 / 8)))
    (hImg_bdry : b_two '' plCubeBdry 1 = surfCarrier K)
    (Ω_par : R3 → ZMod 2)
    (hOpen0 : IsOpen {y : R3 | y ∉ surfCarrier K ∧ Ω_par y = 0})
    (hOpen1 : IsOpen {y : R3 | y ∉ surfCarrier K ∧ Ω_par y = 1})
    (hExt0 : ∃ R_ext : ℝ, 0 < R_ext ∧
      ∀ y : R3, y ∉ closedCube3 R_ext → y ∉ surfCarrier K ∧ Ω_par y = 0)
    (hJump : ∀ t₀ ∈ K,
      let z_star : R3 := (1 / 3 : ℝ) • (t₀.1 + t₀.2.1 + t₀.2.2)
      ∀ ε : ℝ, 0 < ε →
        ∃ q₀ q₁ : R3,
          q₀ ∈ Metric.ball z_star ε ∧ q₀ ∉ surfCarrier K ∧ Ω_par q₀ = 0 ∧
          q₁ ∈ Metric.ball z_star ε ∧ q₁ ∉ surfCarrier K ∧ Ω_par q₁ = 1) :
    let B : Set R3 := surfCarrier K ∪ {y : R3 | y ∉ surfCarrier K ∧ Ω_par y = 1}
    let O_in : Set R3 := b_two '' (openCube3 1 \ closedCube3 (7 / 8))
    let O_out : Set R3 := b_two '' (openCube3 (9 / 8) \ closedCube3 1)
    IsCompact B ∧
    interior B = {y : R3 | y ∉ surfCarrier K ∧ Ω_par y = 1} ∧
    Bᶜ = {y : R3 | y ∉ surfCarrier K ∧ Ω_par y = 0} ∧
    B \ interior B = surfCarrier K ∧
    closure (interior B) = B ∧
    ((O_in ⊆ interior B ∧ Disjoint O_out B) ∨ (O_out ⊆ interior B ∧ Disjoint O_in B)) ∧
    (∃ cells_B : List PolyCell3, IsPolyCellPartition B cells_B) :=
by
  classical
  intro B O_in O_out
  let S : Set R3 := surfCarrier K
  let U₀ : Set R3 := {y : R3 | y ∉ surfCarrier K ∧ Ω_par y = 0}
  let U₁ : Set R3 := {y : R3 | y ∉ surfCarrier K ∧ Ω_par y = 1}
  let K_shell : Set R3 := closedCube3 (9 / 8) \ openCube3 (7 / 8)
  let W_shell : Set R3 := openCube3 (9 / 8) \ closedCube3 (7 / 8)
  let W_in : Set R3 := openCube3 1 \ closedCube3 (7 / 8)
  let W_out : Set R3 := openCube3 (9 / 8) \ closedCube3 1

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hNorm_le_two_sup :
      ∀ (u : R3) (M : ℝ), 0 ≤ M → (∀ i : Fin 3, |u i| ≤ M) → ‖u‖ ≤ 2 * M := by
    intro u M hM hu
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ M ^ 2 := by
      intro i
      have hi : |u i| ≤ M := hu i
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
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith
  have hOpenCube : ∀ r : ℝ, IsOpen (openCube3 r) := by
    intro r
    have hEq : openCube3 r = ⋂ i : Fin 3, {x : R3 | |x i| < r} := by
      ext x
      simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube : ∀ r : ℝ, IsClosed (closedCube3 r) := by
    intro r
    have hEq : closedCube3 r = ⋂ i : Fin 3, {x : R3 | |x i| ≤ r} := by
      ext x
      simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ r : ℝ, IsCompact (closedCube3 r) := by
    intro r
    let M : ℝ := max r 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M))
      (hClosedCube r) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x M (le_max_right r 0)
      (fun i => le_trans (hx i) (le_max_left r 0))
  have hComp_Kshell : IsCompact K_shell :=
    (hCompactCube (9 / 8)).diff (hOpenCube (7 / 8))

  have hZMod2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h01_ne : (0 : ZMod 2) ≠ 1 := by decide
  have hDisj_U01 : Disjoint U₀ U₁ := by
    rw [Set.disjoint_left]
    intro y hy0 hy1
    exact h01_ne (hy0.2.symm.trans hy1.2)
  have hNotS_union : ∀ y : R3, y ∉ S → y ∈ U₀ ∪ U₁ := by
    intro y hyS
    rcases hZMod2 (Ω_par y) with h0 | h1
    · exact Or.inl ⟨hyS, h0⟩
    · exact Or.inr ⟨hyS, h1⟩
  have hCompl_B : Bᶜ = U₀ := by
    ext y
    constructor
    · intro hy
      have hyS : y ∉ S := fun hs => hy (Or.inl hs)
      have hy1 : y ∉ U₁ := fun h1 => hy (Or.inr h1)
      exact (hNotS_union y hyS).resolve_right hy1
    · rintro ⟨hyS, h0⟩ hyB
      rcases hyB with hs | ⟨_, h1⟩
      · exact hyS hs
      · exact h01_ne (h0.symm.trans h1)
  have hClosed_B : IsClosed B := by
    rw [← isOpen_compl_iff, hCompl_B]
    exact hOpen0
  obtain ⟨R_ext, hR_ext_pos, hExt⟩ := hExt0
  have hB_sub_Rext : B ⊆ closedCube3 R_ext := by
    intro y hyB
    by_contra hy_out
    have hy0 : y ∈ U₀ := hExt y hy_out
    have hy_compl : y ∈ Bᶜ := by rwa [hCompl_B]
    exact hy_compl hyB
  have hComp_B : IsCompact B :=
    IsCompact.of_isClosed_subset (hCompactCube R_ext) hClosed_B hB_sub_Rext

  have hOpen_Wshell : IsOpen W_shell :=
    (hOpenCube (9 / 8)).sdiff (hClosedCube (7 / 8))
  have hWshell_sub_K : W_shell ⊆ K_shell := by
    intro u hu
    exact ⟨fun i => le_of_lt (hu.1 i), fun ho => hu.2 (fun i => le_of_lt (ho i))⟩
  have hWshell_sub_intK : W_shell ⊆ interior K_shell :=
    interior_maximal hWshell_sub_K hOpen_Wshell
  have hBdry_sub_Wshell : plCubeBdry 1 ⊆ W_shell := by
    intro u hu
    refine ⟨fun i => lt_of_le_of_lt (hu.1 i) (by norm_num), ?_⟩
    intro hcl
    exact hu.2 (fun i => lt_of_le_of_lt (hcl i) (by norm_num))
  have hBdry_sub_K : plCubeBdry 1 ⊆ K_shell :=
    Set.Subset.trans hBdry_sub_Wshell hWshell_sub_K
  have hWshell_diff_bdry : W_shell \ plCubeBdry 1 ⊆ W_in ∪ W_out := by
    intro u ⟨huW, hnb⟩
    by_cases hcl1 : u ∈ closedCube3 1
    · left
      have hop1 : u ∈ openCube3 1 := by
        by_contra hnop1
        exact hnb ⟨hcl1, hnop1⟩
      exact ⟨hop1, huW.2⟩
    · exact Or.inr ⟨huW.1, hcl1⟩
  have hWin_sub_K : W_in ⊆ K_shell := by
    intro u hu
    exact ⟨fun i => le_trans (le_of_lt (hu.1 i)) (by norm_num),
      fun ho => hu.2 (fun i => le_of_lt (ho i))⟩
  have hWin_not_bdry : ∀ u ∈ W_in, u ∉ plCubeBdry 1 :=
    fun u hu hb => hb.2 hu.1
  have hWout_sub_K : W_out ⊆ K_shell := by
    intro u hu
    exact ⟨fun i => le_of_lt (hu.1 i),
      fun ho => hu.2 (fun i => le_trans (le_of_lt (ho i)) (by norm_num))⟩
  have hWout_not_bdry : ∀ u ∈ W_out, u ∉ plCubeBdry 1 :=
    fun u hu hb => hu.2 hb.1
  have hOin_sub_U01 : O_in ⊆ U₀ ∪ U₁ := by
    rintro y ⟨u, hu, rfl⟩
    apply hNotS_union
    change b_two u ∉ surfCarrier K
    rw [← hImg_bdry]
    rintro ⟨v, hv, hEq⟩
    have hvu : v = u := hInj_two (hBdry_sub_K hv) (hWin_sub_K hu) hEq
    exact hWin_not_bdry u hu (hvu ▸ hv)
  have hOout_sub_U01 : O_out ⊆ U₀ ∪ U₁ := by
    rintro y ⟨u, hu, rfl⟩
    apply hNotS_union
    change b_two u ∉ surfCarrier K
    rw [← hImg_bdry]
    rintro ⟨v, hv, hEq⟩
    have hvu : v = u := hInj_two (hBdry_sub_K hv) (hWout_sub_K hu) hEq
    exact hWout_not_bdry u hu (hvu ▸ hv)

  have hOpenBoxConv : ∀ a b : R3, Convex ℝ (openBox3 a b) := by
    intro a b x hx y hy α β hα hβ hαβ i
    change a i < α * x i + β * y i ∧ α * x i + β * y i < b i
    have hxi := hx i
    have hyi := hy i
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      rw [hβ1]
      exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
    · have hlo1 : α * a i < α * x i := mul_lt_mul_of_pos_left hxi.1 hα_pos
      have hlo2 : β * a i ≤ β * y i := mul_le_mul_of_nonneg_left (le_of_lt hyi.1) hβ
      have hlo_sum : α * a i + β * a i = a i := by
        calc α * a i + β * a i = (α + β) * a i := by ring
          _ = a i := by rw [hαβ, one_mul]
      have hhi1 : α * x i < α * b i := mul_lt_mul_of_pos_left hxi.2 hα_pos
      have hhi2 : β * y i ≤ β * b i := mul_le_mul_of_nonneg_left (le_of_lt hyi.2) hβ
      have hhi_sum : α * b i + β * b i = b i := by
        calc α * b i + β * b i = (α + β) * b i := by ring
          _ = b i := by rw [hαβ, one_mul]
      exact ⟨by linarith, by linarith⟩
  have hOpenShellPreconn : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      IsPreconnected (openCube3 r₂ \ closedCube3 r₁) := by
    intro r₁ r₂ hr₁ hr₁₂
    let m : ℝ := (r₁ + r₂) / 2
    have hm_lo : r₁ < m := by dsimp [m]; linarith
    have hm_hi : m < r₂ := by dsimp [m]; linarith
    have hMemBox : ∀ (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) (u : R3),
        a₀ < u 0 → u 0 < b₀ → a₁ < u 1 → u 1 < b₁ → a₂ < u 2 → u 2 < b₂ →
        u ∈ openBox3 (BraidClosure.mkR3 a₀ a₁ a₂) (BraidClosure.mkR3 b₀ b₁ b₂) := by
      intro a₀ a₁ a₂ b₀ b₁ b₂ u h0a h0b h1a h1b h2a h2b j
      fin_cases j
      · change (BraidClosure.mkR3 a₀ a₁ a₂) 0 < u 0 ∧ u 0 < (BraidClosure.mkR3 b₀ b₁ b₂) 0
        simp [BraidClosure.mkR3, h0a, h0b]
      · change (BraidClosure.mkR3 a₀ a₁ a₂) 1 < u 1 ∧ u 1 < (BraidClosure.mkR3 b₀ b₁ b₂) 1
        simp [BraidClosure.mkR3, h1a, h1b]
      · change (BraidClosure.mkR3 a₀ a₁ a₂) 2 < u 2 ∧ u 2 < (BraidClosure.mkR3 b₀ b₁ b₂) 2
        simp [BraidClosure.mkR3, h2a, h2b]
    have hInCube : ∀ u : R3,
        -r₂ < u 0 → u 0 < r₂ → -r₂ < u 1 → u 1 < r₂ → -r₂ < u 2 → u 2 < r₂ →
        u ∈ openCube3 r₂ := by
      intro u h0a h0b h1a h1b h2a h2b j
      fin_cases j
      · change |u 0| < r₂; exact abs_lt.mpr ⟨h0a, h0b⟩
      · change |u 1| < r₂; exact abs_lt.mpr ⟨h1a, h1b⟩
      · change |u 2| < r₂; exact abs_lt.mpr ⟨h2a, h2b⟩
    let S₀p : Set R3 := openBox3 (BraidClosure.mkR3 r₁ (-r₂) (-r₂)) (BraidClosure.mkR3 r₂ r₂ r₂)
    let S₀m : Set R3 := openBox3 (BraidClosure.mkR3 (-r₂) (-r₂) (-r₂)) (BraidClosure.mkR3 (-r₁) r₂ r₂)
    let S₁p : Set R3 := openBox3 (BraidClosure.mkR3 (-r₂) r₁ (-r₂)) (BraidClosure.mkR3 r₂ r₂ r₂)
    let S₁m : Set R3 := openBox3 (BraidClosure.mkR3 (-r₂) (-r₂) (-r₂)) (BraidClosure.mkR3 r₂ (-r₁) r₂)
    let S₂p : Set R3 := openBox3 (BraidClosure.mkR3 (-r₂) (-r₂) r₁) (BraidClosure.mkR3 r₂ r₂ r₂)
    let S₂m : Set R3 := openBox3 (BraidClosure.mkR3 (-r₂) (-r₂) (-r₂)) (BraidClosure.mkR3 r₂ r₂ (-r₁))
    have hP0p : IsPreconnected S₀p := (hOpenBoxConv _ _).isPreconnected
    have hP0m : IsPreconnected S₀m := (hOpenBoxConv _ _).isPreconnected
    have hP1p : IsPreconnected S₁p := (hOpenBoxConv _ _).isPreconnected
    have hP1m : IsPreconnected S₁m := (hOpenBoxConv _ _).isPreconnected
    have hP2p : IsPreconnected S₂p := (hOpenBoxConv _ _).isPreconnected
    have hP2m : IsPreconnected S₂m := (hOpenBoxConv _ _).isPreconnected
    have hU1 : IsPreconnected (S₀p ∪ S₁p) := by
      refine hP0p.union (BraidClosure.mkR3 m m 0) ?_ ?_ hP1p
      · refine hMemBox _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [BraidClosure.mkR3] <;> linarith
      · refine hMemBox _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [BraidClosure.mkR3] <;> linarith
    have hU2 : IsPreconnected ((S₀p ∪ S₁p) ∪ S₁m) := by
      refine hU1.union (BraidClosure.mkR3 m (-m) 0) ?_ ?_ hP1m
      · left; refine hMemBox _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [BraidClosure.mkR3] <;> linarith
      · refine hMemBox _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [BraidClosure.mkR3] <;> linarith
    have hU3 : IsPreconnected (((S₀p ∪ S₁p) ∪ S₁m) ∪ S₂p) := by
      refine hU2.union (BraidClosure.mkR3 m 0 m) ?_ ?_ hP2p
      · left; left; refine hMemBox _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [BraidClosure.mkR3] <;> linarith
      · refine hMemBox _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [BraidClosure.mkR3] <;> linarith
    have hU4 : IsPreconnected ((((S₀p ∪ S₁p) ∪ S₁m) ∪ S₂p) ∪ S₂m) := by
      refine hU3.union (BraidClosure.mkR3 m 0 (-m)) ?_ ?_ hP2m
      · left; left; left; refine hMemBox _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [BraidClosure.mkR3] <;> linarith
      · refine hMemBox _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [BraidClosure.mkR3] <;> linarith
    have hU5 : IsPreconnected (((((S₀p ∪ S₁p) ∪ S₁m) ∪ S₂p) ∪ S₂m) ∪ S₀m) := by
      refine hU4.union (BraidClosure.mkR3 (-m) m 0) ?_ ?_ hP0m
      · left; left; left; right; refine hMemBox _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [BraidClosure.mkR3] <;> linarith
      · refine hMemBox _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [BraidClosure.mkR3] <;> linarith
    have hEqSlabs :
        openCube3 r₂ \ closedCube3 r₁ = (((((S₀p ∪ S₁p) ∪ S₁m) ∪ S₂p) ∪ S₂m) ∪ S₀m) := by
      ext u
      constructor
      · rintro ⟨ho, hncl⟩
        have hb0 := abs_lt.mp (ho 0)
        have hb1 := abs_lt.mp (ho 1)
        have hb2 := abs_lt.mp (ho 2)
        obtain ⟨i₀, hi₀⟩ := not_forall.mp hncl
        have hgt : r₁ < |u i₀| := not_le.mp hi₀
        fin_cases i₀
        · change r₁ < |u 0| at hgt
          rcases lt_abs.mp hgt with hpos | hneg
          · left; left; left; left; left
            exact hMemBox _ _ _ _ _ _ u hpos hb0.2 hb1.1 hb1.2 hb2.1 hb2.2
          · right
            exact hMemBox _ _ _ _ _ _ u hb0.1 (by linarith) hb1.1 hb1.2 hb2.1 hb2.2
        · change r₁ < |u 1| at hgt
          rcases lt_abs.mp hgt with hpos | hneg
          · left; left; left; left; right
            exact hMemBox _ _ _ _ _ _ u hb0.1 hb0.2 hpos hb1.2 hb2.1 hb2.2
          · left; left; left; right
            exact hMemBox _ _ _ _ _ _ u hb0.1 hb0.2 hb1.1 (by linarith) hb2.1 hb2.2
        · change r₁ < |u 2| at hgt
          rcases lt_abs.mp hgt with hpos | hneg
          · left; left; right
            exact hMemBox _ _ _ _ _ _ u hb0.1 hb0.2 hb1.1 hb1.2 hpos hb2.2
          · left; right
            exact hMemBox _ _ _ _ _ _ u hb0.1 hb0.2 hb1.1 hb1.2 hb2.1 (by linarith)
      · intro hu
        rcases hu with ((((h0p | h1p) | h1m) | h2p) | h2m) | h0m
        · have c0 := h0p 0; have c1 := h0p 1; have c2 := h0p 2
          simp [BraidClosure.mkR3] at c0 c1 c2
          exact ⟨hInCube u (by linarith) c0.2 c1.1 c1.2 c2.1 c2.2,
            fun hcl => by linarith [(abs_le.mp (hcl 0)).2]⟩
        · have c0 := h1p 0; have c1 := h1p 1; have c2 := h1p 2
          simp [BraidClosure.mkR3] at c0 c1 c2
          exact ⟨hInCube u c0.1 c0.2 (by linarith) c1.2 c2.1 c2.2,
            fun hcl => by linarith [(abs_le.mp (hcl 1)).2]⟩
        · have c0 := h1m 0; have c1 := h1m 1; have c2 := h1m 2
          simp [BraidClosure.mkR3] at c0 c1 c2
          exact ⟨hInCube u c0.1 c0.2 c1.1 (by linarith) c2.1 c2.2,
            fun hcl => by linarith [(abs_le.mp (hcl 1)).1]⟩
        · have c0 := h2p 0; have c1 := h2p 1; have c2 := h2p 2
          simp [BraidClosure.mkR3] at c0 c1 c2
          exact ⟨hInCube u c0.1 c0.2 c1.1 c1.2 (by linarith) c2.2,
            fun hcl => by linarith [(abs_le.mp (hcl 2)).2]⟩
        · have c0 := h2m 0; have c1 := h2m 1; have c2 := h2m 2
          simp [BraidClosure.mkR3] at c0 c1 c2
          exact ⟨hInCube u c0.1 c0.2 c1.1 c1.2 c2.1 (by linarith),
            fun hcl => by linarith [(abs_le.mp (hcl 2)).1]⟩
        · have c0 := h0m 0; have c1 := h0m 1; have c2 := h0m 2
          simp [BraidClosure.mkR3] at c0 c1 c2
          exact ⟨hInCube u c0.1 (by linarith) c1.1 c1.2 c2.1 c2.2,
            fun hcl => by linarith [(abs_le.mp (hcl 0)).1]⟩
    rw [hEqSlabs]
    exact hU5

  have hPre_Oin : IsPreconnected O_in :=
    (hOpenShellPreconn (7 / 8) 1 (by norm_num) (by norm_num)).image b_two
      (hPA_two.1.mono hWin_sub_K)
  have hPre_Oout : IsPreconnected O_out :=
    (hOpenShellPreconn 1 (9 / 8) (by norm_num) (by norm_num)).image b_two
      (hPA_two.1.mono hWout_sub_K)
  have hOin_cases : O_in ⊆ U₀ ∨ O_in ⊆ U₁ :=
    hPre_Oin.subset_or_subset hOpen0 hOpen1 hDisj_U01 hOin_sub_U01
  have hOout_cases : O_out ⊆ U₀ ∨ O_out ⊆ U₁ :=
    hPre_Oout.subset_or_subset hOpen0 hOpen1 hDisj_U01 hOout_sub_U01

  obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil K hConf.1
  let z_star : R3 := (1 / 3 : ℝ) • (t₀.1 + t₀.2.1 + t₀.2.2)
  have hz_hull : z_star ∈ surfTriHull t₀ := by
    have hConvH : Convex ℝ (surfTriHull t₀) := convex_convexHull ℝ (surfTriVerts t₀)
    have hSubH : surfTriVerts t₀ ⊆ surfTriHull t₀ := subset_convexHull ℝ (surfTriVerts t₀)
    have ht1 : t₀.1 ∈ surfTriHull t₀ := hSubH (Or.inl rfl)
    have ht2 : t₀.2.1 ∈ surfTriHull t₀ := hSubH (Or.inr (Or.inl rfl))
    have ht3 : t₀.2.2 ∈ surfTriHull t₀ := hSubH (Or.inr (Or.inr rfl))
    let m_bc : R3 := (1 / 2 : ℝ) • t₀.2.1 + (1 / 2 : ℝ) • t₀.2.2
    have hm_bc : m_bc ∈ surfTriHull t₀ :=
      hConvH ht2 ht3 (by norm_num) (by norm_num) (by norm_num)
    have hz_comb : (1 / 3 : ℝ) • t₀.1 + (2 / 3 : ℝ) • m_bc ∈ surfTriHull t₀ :=
      hConvH ht1 hm_bc (by norm_num) (by norm_num) (by norm_num)
    have hz_eq : (1 / 3 : ℝ) • t₀.1 + (2 / 3 : ℝ) • m_bc = z_star := by
      ext i; simp [z_star, m_bc]; ring
    rwa [hz_eq] at hz_comb
  have hz_in_S : z_star ∈ surfCarrier K := Set.mem_biUnion ht₀ hz_hull
  have hOpen_imgW : IsOpen (b_two '' W_shell) :=
    _hTK.2.2.1 K_shell W_shell b_two hComp_Kshell hPA_two hInj_two hOpen_Wshell hWshell_sub_intK
  have hz_in_imgW : z_star ∈ b_two '' W_shell := by
    rw [← hImg_bdry] at hz_in_S
    exact Set.image_mono hBdry_sub_Wshell hz_in_S
  obtain ⟨ε_j, hε_j_pos, hBall_j⟩ := Metric.isOpen_iff.mp hOpen_imgW z_star hz_in_imgW
  obtain ⟨q₀, q₁, hq₀_ball, hq₀_notS, hq₀_0, hq₁_ball, hq₁_notS, hq₁_1⟩ :=
    hJump t₀ ht₀ ε_j hε_j_pos
  have hq₀_in_O : q₀ ∈ O_in ∪ O_out := by
    obtain ⟨u, huW, rfl⟩ := hBall_j hq₀_ball
    have hnb : u ∉ plCubeBdry 1 := by
      intro hb
      apply hq₀_notS
      rw [← hImg_bdry]
      exact ⟨u, hb, rfl⟩
    rcases hWshell_diff_bdry ⟨huW, hnb⟩ with hin | hout
    · exact Or.inl ⟨u, hin, rfl⟩
    · exact Or.inr ⟨u, hout, rfl⟩
  have hq₁_in_O : q₁ ∈ O_in ∪ O_out := by
    obtain ⟨u, huW, rfl⟩ := hBall_j hq₁_ball
    have hnb : u ∉ plCubeBdry 1 := by
      intro hb
      apply hq₁_notS
      rw [← hImg_bdry]
      exact ⟨u, hb, rfl⟩
    rcases hWshell_diff_bdry ⟨huW, hnb⟩ with hin | hout
    · exact Or.inl ⟨u, hin, rfl⟩
    · exact Or.inr ⟨u, hout, rfl⟩
  have hSide_dichot : (O_in ⊆ U₁ ∧ O_out ⊆ U₀) ∨ (O_out ⊆ U₁ ∧ O_in ⊆ U₀) := by
    rcases hOin_cases with hIn0 | hIn1 <;> rcases hOout_cases with hOut0 | hOut1
    · exfalso
      have hq1_0 : q₁ ∈ U₀ := by
        rcases hq₁_in_O with h | h
        · exact hIn0 h
        · exact hOut0 h
      exact Set.disjoint_left.mp hDisj_U01 hq1_0 ⟨hq₁_notS, hq₁_1⟩
    · exact Or.inr ⟨hOut1, hIn0⟩
    · exact Or.inl ⟨hIn1, hOut0⟩
    · exfalso
      have hq0_1 : q₀ ∈ U₁ := by
        rcases hq₀_in_O with h | h
        · exact hIn1 h
        · exact hOut1 h
      exact Set.disjoint_left.mp hDisj_U01 ⟨hq₀_notS, hq₀_0⟩ hq0_1

  have hS_meets_both : ∀ z ∈ S, ∀ ε : ℝ, 0 < ε →
      (∃ y₀ ∈ U₀, dist y₀ z < ε) ∧ (∃ y₁ ∈ U₁, dist y₁ z < ε) := by
    intro z hz ε hε
    have hz_img : z ∈ b_two '' plCubeBdry 1 := by rwa [hImg_bdry]
    rcases hz_img with ⟨u, hu_bdry, rfl⟩
    obtain ⟨δ_c, hδ_c_pos, hCont_u⟩ :=
      Metric.continuousOn_iff.mp hPA_two.1 u (hBdry_sub_K hu_bdry) ε hε
    let t : ℝ := min (1 / 16) (δ_c / 4)
    have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
    have ht_le1 : t ≤ 1 / 16 := min_le_left _ _
    have ht_le2 : t ≤ δ_c / 4 := min_le_right _ _
    have h1mt_pos : 0 < 1 - t := by linarith
    have h1pt_pos : 0 < 1 + t := by linarith
    have hu_norm : ‖u‖ ≤ 2 := by simpa using hNorm_le_two_sup u 1 zero_le_one hu_bdry.1
    obtain ⟨i₀, hi₀⟩ := not_forall.mp hu_bdry.2
    have hui₀_eq : |u i₀| = 1 := le_antisymm (hu_bdry.1 i₀) (not_lt.mp hi₀)
    let u_in : R3 := (1 - t) • u
    let u_out : R3 := (1 + t) • u
    have hu_in_Win : u_in ∈ W_in := by
      refine ⟨fun i => ?_, fun hcl => ?_⟩
      · change |(1 - t) * u i| < 1
        rw [abs_mul, abs_of_pos h1mt_pos]
        nlinarith [hu_bdry.1 i, abs_nonneg (u i)]
      · have h78 : |(1 - t) * u i₀| ≤ 7 / 8 := hcl i₀
        rw [abs_mul, abs_of_pos h1mt_pos, hui₀_eq, mul_one] at h78
        linarith
    have hu_out_Wout : u_out ∈ W_out := by
      refine ⟨fun i => ?_, fun hcl => ?_⟩
      · change |(1 + t) * u i| < 9 / 8
        rw [abs_mul, abs_of_pos h1pt_pos]
        nlinarith [hu_bdry.1 i, abs_nonneg (u i)]
      · have h1 : |(1 + t) * u i₀| ≤ 1 := hcl i₀
        rw [abs_mul, abs_of_pos h1pt_pos, hui₀_eq, mul_one] at h1
        linarith
    have hu_in_sub : u_in - u = (-t) • u := by
      ext i; simp [u_in]; ring
    have hu_out_sub : u_out - u = t • u := by
      ext i; simp [u_out]; ring
    have hdist_in : dist u_in u < δ_c := by
      rw [dist_eq_norm, hu_in_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      nlinarith
    have hdist_out : dist u_out u < δ_c := by
      rw [dist_eq_norm, hu_out_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      nlinarith
    have hw_in_dist : dist (b_two u_in) (b_two u) < ε :=
      hCont_u u_in (hWin_sub_K hu_in_Win) hdist_in
    have hw_out_dist : dist (b_two u_out) (b_two u) < ε :=
      hCont_u u_out (hWout_sub_K hu_out_Wout) hdist_out
    have hw_in_mem : b_two u_in ∈ O_in := ⟨u_in, hu_in_Win, rfl⟩
    have hw_out_mem : b_two u_out ∈ O_out := ⟨u_out, hu_out_Wout, rfl⟩
    rcases hSide_dichot with ⟨hIn1, hOut0⟩ | ⟨hOut1, hIn0⟩
    · exact ⟨⟨b_two u_out, hOut0 hw_out_mem, hw_out_dist⟩,
        ⟨b_two u_in, hIn1 hw_in_mem, hw_in_dist⟩⟩
    · exact ⟨⟨b_two u_in, hIn0 hw_in_mem, hw_in_dist⟩,
        ⟨b_two u_out, hOut1 hw_out_mem, hw_out_dist⟩⟩

  have hInt_B : interior B = U₁ := by
    apply Set.Subset.antisymm
    · intro z hz_int
      rcases interior_subset hz_int with hzS | hz1
      · exfalso
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
        obtain ⟨y₀, hy₀_U0, hdist⟩ := (hS_meets_both z hzS ε hε).1
        have hy₀_B : y₀ ∈ B := interior_subset (hBall hdist)
        have hy₀_compl : y₀ ∈ Bᶜ := by rwa [hCompl_B]
        exact hy₀_compl hy₀_B
      · exact hz1
    · exact interior_maximal Set.subset_union_right hOpen1

  have hBdry_B : B \ interior B = surfCarrier K := by
    rw [hInt_B]
    ext y
    constructor
    · rintro ⟨hyB, hny1⟩
      exact hyB.resolve_right hny1
    · intro hyS
      exact ⟨Or.inl hyS, fun h1 => h1.1 hyS⟩

  have hReg_B : closure (interior B) = B := by
    apply Set.Subset.antisymm
    · exact closure_minimal interior_subset hClosed_B
    · intro z hzB
      rcases hzB with hzS | hz1
      · rw [hInt_B, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨y₁, hy₁_U1, hdist⟩ := (hS_meets_both z hzS ε hε).2
        exact ⟨y₁, hy₁_U1, by rwa [dist_comm]⟩
      · rw [hInt_B]
        exact subset_closure hz1

  have hSubU0_disj : ∀ X : Set R3, X ⊆ U₀ → Disjoint X B := by
    intro X hSub
    rw [Set.disjoint_left]
    intro y hyX hyB
    have hy_compl : y ∈ Bᶜ := by
      rw [hCompl_B]
      exact hSub hyX
    exact hy_compl hyB

  have hDichot_col :
      (O_in ⊆ interior B ∧ Disjoint O_out B) ∨ (O_out ⊆ interior B ∧ Disjoint O_in B) := by
    rw [hInt_B]
    rcases hSide_dichot with ⟨hIn1, hOut0⟩ | ⟨hOut1, hIn0⟩
    · exact Or.inl ⟨hIn1, hSubU0_disj O_out hOut0⟩
    · exact Or.inr ⟨hOut1, hSubU0_disj O_in hIn0⟩

  have hTriPlane : ∀ t ∈ K,
      let ν_t : R3 := crossR3 (t.2.1 - t.1) (t.2.2 - t.1)
      let d_t : ℝ := inner ℝ ν_t t.1
      ν_t ≠ 0 ∧ ∀ x ∈ surfTriHull t, inner ℝ ν_t x = d_t := by
    rintro ⟨a, b, c⟩ ht
    let u : R3 := b - a
    let v : R3 := c - a
    let ν_t : R3 := crossR3 u v
    let d_t : ℝ := inner ℝ ν_t a
    have hν_ne : ν_t ≠ 0 := by
      intro hν0
      apply hConf.2.1 (a, b, c) ht
      have hc0 : u 1 * v 2 - u 2 * v 1 = 0 := by
        simpa [ν_t, crossR3, BraidClosure.mkR3] using congrArg (fun w : R3 => w 0) hν0
      have hc1 : u 2 * v 0 - u 0 * v 2 = 0 := by
        simpa [ν_t, crossR3, BraidClosure.mkR3] using congrArg (fun w : R3 => w 1) hν0
      have hc2 : u 0 * v 1 - u 1 * v 0 = 0 := by
        simpa [ν_t, crossR3, BraidClosure.mkR3] using congrArg (fun w : R3 => w 2) hν0
      rw [surfTriVerts, collinear_iff_exists_forall_eq_smul_vadd]
      by_cases hu0 : u 0 = 0
      · by_cases hu1 : u 1 = 0
        · by_cases hu2 : u 2 = 0
          · have hu_zero : u = 0 := by
              ext i; fin_cases i <;> simp [hu0, hu1, hu2]
            have hba : b = a := sub_eq_zero.mp hu_zero
            refine ⟨a, v, fun p hp => ?_⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
            rcases hp with hp | hp | hp
            · rw [hp]; exact ⟨0, by simp⟩
            · rw [hp, hba]; exact ⟨0, by simp⟩
            · rw [hp]; exact ⟨1, by simp [v, vadd_eq_add]⟩
          · refine ⟨a, u, fun p hp => ?_⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
            rcases hp with hp | hp | hp
            · rw [hp]; exact ⟨0, by simp⟩
            · rw [hp]; exact ⟨1, by simp [u, vadd_eq_add]⟩
            · rw [hp]
              refine ⟨v 2 / u 2, ?_⟩
              ext i
              have hmul : (v 2 / u 2) * u i = v i := by
                fin_cases i <;> dsimp <;> field_simp [hu2] <;> nlinarith [hc0, hc1, hc2]
              change c i = (v 2 / u 2) * u i + a i
              rw [hmul]; dsimp [v]; ring
        · refine ⟨a, u, fun p hp => ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          rcases hp with hp | hp | hp
          · rw [hp]; exact ⟨0, by simp⟩
          · rw [hp]; exact ⟨1, by simp [u, vadd_eq_add]⟩
          · rw [hp]
            refine ⟨v 1 / u 1, ?_⟩
            ext i
            have hmul : (v 1 / u 1) * u i = v i := by
              fin_cases i <;> dsimp <;> field_simp [hu1] <;> nlinarith [hc0, hc1, hc2]
            change c i = (v 1 / u 1) * u i + a i
            rw [hmul]; dsimp [v]; ring
      · refine ⟨a, u, fun p hp => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with hp | hp | hp
        · rw [hp]; exact ⟨0, by simp⟩
        · rw [hp]; exact ⟨1, by simp [u, vadd_eq_add]⟩
        · rw [hp]
          refine ⟨v 0 / u 0, ?_⟩
          ext i
          have hmul : (v 0 / u 0) * u i = v i := by
            fin_cases i <;> dsimp <;> field_simp [hu0] <;> nlinarith [hc0, hc1, hc2]
          change c i = (v 0 / u 0) * u i + a i
          rw [hmul]; dsimp [v]; ring
    have hOrth_u : inner ℝ ν_t u = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [ν_t, crossR3, BraidClosure.mkR3]
      ring
    have hOrth_v : inner ℝ ν_t v = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [ν_t, crossR3, BraidClosure.mkR3]
      ring
    let H_t : Set R3 := {x : R3 | inner ℝ ν_t x = d_t}
    have hVerts_Ht : surfTriVerts (a, b, c) ⊆ H_t := by
      intro p hp
      change inner ℝ ν_t p = inner ℝ ν_t a
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp | hp
      · rw [hp]
      · rw [hp]
        have hsub : inner ℝ ν_t (b - a) = 0 := hOrth_u
        rw [inner_sub_right] at hsub
        linarith
      · rw [hp]
        have hsub : inner ℝ ν_t (c - a) = 0 := hOrth_v
        rw [inner_sub_right] at hsub
        linarith
    have hConv_Ht : Convex ℝ H_t := by
      intro x hx y hy α β _ _ hαβ
      change inner ℝ ν_t (α • x + β • y) = d_t
      have hx' : inner ℝ ν_t x = d_t := hx
      have hy' : inner ℝ ν_t y = d_t := hy
      rw [inner_add_right, inner_smul_right, inner_smul_right, hx', hy']
      calc α * d_t + β * d_t = (α + β) * d_t := by ring
        _ = d_t := by rw [hαβ, one_mul]
    exact ⟨hν_ne, convexHull_min hVerts_Ht hConv_Ht⟩

  have hCellConv : ∀ Q : PolyCell3, Convex ℝ (polyCellSet Q) := by
    intro Q x hx y hy α β hα hβ hαβ p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc α * inner ℝ p.1 x + β * inner ℝ p.1 y
        ≤ α * p.2 + β * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) hα)
            (mul_le_mul_of_nonneg_left (hy p hp) hβ)
      _ = (α + β) * p.2 := by ring
      _ = p.2 := by rw [hαβ, one_mul]

  let seedCells : List PolyCell3 :=
    K.map (fun t =>
      let ν_t : R3 := crossR3 (t.2.1 - t.1) (t.2.2 - t.1)
      [(ν_t, inner ℝ ν_t t.1)])
  have hChamber_B : ∃ cells_B : List PolyCell3, IsPolyCellPartition B cells_B := by
    refine _hTK.2.2.2.2 B R_ext seedCells hR_ext_pos hClosed_B hB_sub_Rext hReg_B ?_
    intro Q _hQ_ne _hQ_sub hQ_side hQ_inter
    have hIntQ_sub : interior (polyCellSet Q) ⊆ U₁ ∪ U₀ := by
      intro x₀ hx₀_int
      have hx₀_notS : x₀ ∉ S := by
        intro hx₀_S
        obtain ⟨t, ht, hx₀_hull⟩ := Set.mem_iUnion₂.mp hx₀_S
        let ν_t : R3 := crossR3 (t.2.1 - t.1) (t.2.2 - t.1)
        let d_t : ℝ := inner ℝ ν_t t.1
        obtain ⟨hν_ne, hHull_eq⟩ := hTriPlane t ht
        have hx₀_eq : inner ℝ ν_t x₀ = d_t := hHull_eq x₀ hx₀_hull
        have hSeed_mem : [(ν_t, d_t)] ∈ seedCells := List.mem_map_of_mem ht
        have hSide_t := hQ_side [(ν_t, d_t)] hSeed_mem (ν_t, d_t) (List.mem_singleton_self _) hν_ne
        obtain ⟨δ, hδ_pos, hBallQ⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
        have hnorm_pos : 0 < ‖ν_t‖ := norm_pos_iff.mpr hν_ne
        let s : ℝ := δ / (2 * ‖ν_t‖)
        have hs_pos : 0 < s := div_pos hδ_pos (mul_pos zero_lt_two hnorm_pos)
        have hs_mul : s * ‖ν_t‖ = δ / 2 := by
          dsimp [s]
          field_simp [ne_of_gt hnorm_pos]
        let x_pos : R3 := x₀ + s • ν_t
        let x_neg : R3 := x₀ - s • ν_t
        have hx_pos_Q : x_pos ∈ polyCellSet Q := by
          apply interior_subset
          apply hBallQ
          rw [Metric.mem_ball, dist_eq_norm, show x_pos - x₀ = s • ν_t by dsimp [x_pos]; abel,
            norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hs_mul]
          linarith
        have hx_neg_Q : x_neg ∈ polyCellSet Q := by
          apply interior_subset
          apply hBallQ
          rw [Metric.mem_ball, dist_eq_norm, show x_neg - x₀ = -(s • ν_t) by dsimp [x_neg]; abel,
            norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hs_mul]
          linarith
        have hInner_self : inner ℝ ν_t ν_t = ‖ν_t‖ ^ 2 := real_inner_self_eq_norm_sq ν_t
        have hpos_gt : d_t < inner ℝ ν_t x_pos := by
          have hEq : inner ℝ ν_t x_pos = d_t + s * ‖ν_t‖ ^ 2 := by
            dsimp [x_pos]
            rw [inner_add_right, inner_smul_right, hx₀_eq, hInner_self]
          rw [hEq]
          nlinarith [mul_pos hs_pos (sq_pos_of_pos hnorm_pos)]
        have hneg_lt : inner ℝ ν_t x_neg < d_t := by
          have hEq : inner ℝ ν_t x_neg = d_t - s * ‖ν_t‖ ^ 2 := by
            dsimp [x_neg]
            rw [inner_sub_right, inner_smul_right, hx₀_eq, hInner_self]
          rw [hEq]
          nlinarith [mul_pos hs_pos (sq_pos_of_pos hnorm_pos)]
        rcases hSide_t with hle | hge
        · linarith [hle x_pos hx_pos_Q]
        · linarith [hge x_neg hx_neg_Q]
      rcases hNotS_union x₀ hx₀_notS with h0 | h1
      · exact Or.inr h0
      · exact Or.inl h1
    rw [hInt_B] at hQ_inter ⊢
    exact ((hCellConv Q).interior.isPreconnected).subset_left_of_subset_union
      hOpen1 hOpen0 hDisj_U01.symm hIntQ_sub hQ_inter

  exact ⟨hComp_B, hInt_B, hCompl_B, hBdry_B, hReg_B, hDichot_col, hChamber_B⟩

