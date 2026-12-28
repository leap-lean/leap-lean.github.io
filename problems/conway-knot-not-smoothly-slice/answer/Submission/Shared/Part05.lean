import ChallengeDeps
import Mathlib
import Submission.Shared.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem corner_triangle_chord_alternatives (Q₀ : List (ℝ × ℝ))
    (hSimple : IsSimplePoly2D Q₀) (hLen4 : 4 ≤ Q₀.length)
    (h0 : 0 < Q₀.length) (h1 : 1 < Q₀.length) (hlast : Q₀.length - 1 < Q₀.length)
    (hNonCol : det2D (Q₀[0]'h0 - Q₀[Q₀.length - 1]'hlast) (Q₀[1]'h1 - Q₀[Q₀.length - 1]'hlast) ≠ 0) :
    let M := Q₀.length
    let b := Q₀[0]'h0
    let c := Q₀[1]'h1
    let a := Q₀[M - 1]'hlast
    IsPreconnected (triInt2D (a, b, c)) ∧
    b ∉ segment ℝ a c ∧
    ((Disjoint (openSegment ℝ a c) (polyEdgeSet2D Q₀) ∧
      Disjoint (triInt2D (a, b, c)) (polyEdgeSet2D Q₀) ∧
      (∀ p ∈ openSegment ℝ a c, ∀ r : ℝ, 0 < r →
        ∃ p_in ∈ Metric.ball p r, p_in ∈ triInt2D (a, b, c)) ∧
      (∃ m ∈ openSegment ℝ a c, ∀ r : ℝ, 0 < r →
        ∃ p_out ∈ Metric.ball m r, p_out ∉ triHull2D (a, b, c))) ∨
     (∃ (d : ℕ) (hd : d < M),
      2 ≤ d ∧ d + 2 ≤ M ∧
      let q_d := Q₀[d]'hd
      Disjoint (openSegment ℝ b q_d) (polyEdgeSet2D Q₀) ∧
      openSegment ℝ b q_d ⊆ triInt2D (a, b, c) ∧
      (∀ δ : ℝ, 0 < δ → ∃ p₀ ∈ Metric.ball b δ, p₀ ∈ openSegment ℝ b q_d) ∧
      (∃ α_s β_s : ℝ, 0 < α_s ∧ 0 < β_s ∧
        det2D (b - q_d) (c - q_d) = α_s * det2D (b - a) (c - a) ∧
        det2D (b - a) (q_d - a) = β_s * det2D (b - a) (c - a)) ∧
      (∀ δ : ℝ, 0 < δ →
        (∃ z₁ ∈ Metric.ball b δ,
          z₁ ∈ openSegment ℝ b c ∧ z₁ ∉ segment ℝ b q_d ∧ z₁ ∉ triHull2D (a, b, q_d)) ∧
        (∃ z₂ ∈ Metric.ball b δ,
          z₂ ∈ openSegment ℝ a b ∧ z₂ ∉ segment ℝ b q_d ∧ z₂ ∉ triHull2D (q_d, b, c))))) :=
by
  dsimp only
  let M := Q₀.length
  let b := Q₀[0]'h0
  let c := Q₀[1]'h1
  let a := Q₀[M - 1]'hlast
  have hNonCol' : det2D (b - a) (c - a) ≠ 0 := hNonCol
  
  let Δ : ℝ := det2D (a - b) (c - b)
  have hΔ_eq : Δ = -det2D (b - a) (c - a) := by
    dsimp only [Δ, det2D]
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  have hΔ : Δ ≠ 0 := by
    intro hzero
    apply hNonCol'
    linarith
  let α : ℝ × ℝ → ℝ := fun z => det2D (z - b) (c - b) / Δ
  let β : ℝ × ℝ → ℝ := fun z => det2D (a - b) (z - b) / Δ
  have hα_a : α a = 1 := div_self hΔ
  have hβ_a : β a = 0 := by
    dsimp only [β, det2D]
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  have hα_b : α b = 0 := by
    dsimp only [α, det2D]
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  have hβ_b : β b = 0 := by
    dsimp only [β, det2D]
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  have hα_c : α c = 0 := by
    dsimp only [α, det2D]
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  have hβ_c : β c = 1 := div_self hΔ
  have hRecon : ∀ z : ℝ × ℝ, (1 - α z - β z) • b + α z • a + β z • c = z := by
    intro z
    ext <;> {
      dsimp only [α, β]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [hΔ]
      dsimp only [Δ, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    }
  have hα_aff : ∀ (x y : ℝ × ℝ) (t : ℝ), α ((1 - t) • x + t • y) = (1 - t) * α x + t * α y := by
    intro x y t
    dsimp only [α, det2D]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hβ_aff : ∀ (x y : ℝ × ℝ) (t : ℝ), β ((1 - t) • x + t • y) = (1 - t) * β x + t * β y := by
    intro x y t
    dsimp only [β, det2D]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  
  have hHull : ∀ z : ℝ × ℝ, z ∈ triHull2D (a, b, c) ↔ 0 ≤ α z ∧ 0 ≤ β z ∧ α z + β z ≤ 1 := by
    intro z
    constructor
    · intro hz
      let T : Set (ℝ × ℝ) := {w | 0 ≤ α w ∧ 0 ≤ β w ∧ α w + β w ≤ 1}
      have hSub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ T := by
        intro w hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨by simp [hα_a], by simp [hβ_a], by simp [hα_a, hβ_a]⟩
        · exact ⟨by simp [hα_b], by simp [hβ_b], by simp [hα_b, hβ_b]⟩
        · exact ⟨by simp [hα_c], by simp [hβ_c], by simp [hα_c, hβ_c]⟩
      have hConvT : Convex ℝ T := by
        intro x hx y hy u v hu hv huv
        have hu_eq : u = 1 - v := by linarith
        rw [hu_eq]
        have hα_xy := hα_aff x y v
        have hβ_xy := hβ_aff x y v
        rcases hx with ⟨hx1, hx2, hx3⟩
        rcases hy with ⟨hy1, hy2, hy3⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hα_xy]; nlinarith
        · rw [hβ_xy]; nlinarith
        · rw [hα_xy, hβ_xy]; nlinarith
      exact convexHull_min hSub hConvT hz
    · rintro ⟨hα0, hβ0, hsum1⟩
      have ha_mem : a ∈ triHull2D (a, b, c) :=
        subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
      have hb_mem : b ∈ triHull2D (a, b, c) :=
        subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
      have hc_mem : c ∈ triHull2D (a, b, c) :=
        subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
      have hConvH : Convex ℝ (triHull2D (a, b, c)) :=
        convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
      let s : ℝ := α z + β z
      by_cases hs0 : s = 0
      · have hαz0 : α z = 0 := by dsimp only [s] at hs0; linarith
        have hβz0 : β z = 0 := by dsimp only [s] at hs0; linarith
        have hz_eq : z = b := by
          rw [← hRecon z, hαz0, hβz0]
          simp
        rw [hz_eq]
        exact hb_mem
      · have hs_pos : 0 < s := lt_of_le_of_ne (by dsimp only [s]; linarith) (Ne.symm hs0)
        let w : ℝ × ℝ := (α z / s) • a + (β z / s) • c
        have hw_mem : w ∈ triHull2D (a, b, c) := by
          refine hConvH ha_mem hc_mem (div_nonneg hα0 (le_of_lt hs_pos))
            (div_nonneg hβ0 (le_of_lt hs_pos)) ?_
          rw [← add_div]
          exact div_self hs0
        have hz_mem : (1 - s) • b + s • w ∈ triHull2D (a, b, c) :=
          hConvH hb_mem hw_mem (by dsimp only [s]; linarith) (le_of_lt hs_pos) (by ring)
        have hz_eq : (1 - s) • b + s • w = z := by
          calc (1 - s) • b + s • w
              = (1 - α z - β z) • b + (s * (α z / s)) • a + (s * (β z / s)) • c := by
                  dsimp only [w, s]
                  ext <;> simp <;> ring
            _ = (1 - α z - β z) • b + α z • a + β z • c := by
                  rw [mul_div_cancel₀ _ hs0, mul_div_cancel₀ _ hs0]
            _ = z := hRecon z
        rwa [hz_eq] at hz_mem
  have hSegAB : ∀ z : ℝ × ℝ, z ∈ segment ℝ a b ↔ β z = 0 ∧ 0 ≤ α z ∧ α z ≤ 1 := by
    intro z
    rw [segment_symm ℝ a b, segment_eq_image ℝ b a]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hα_t : α ((1 - t) • b + t • a) = t := by
        rw [hα_aff, hα_b, hα_a]; ring
      have hβ_t : β ((1 - t) • b + t • a) = 0 := by
        rw [hβ_aff, hβ_b, hβ_a]; ring
      exact ⟨hβ_t, by linarith, by linarith⟩
    · rintro ⟨hβ0, hα0, hα1⟩
      refine ⟨α z, ⟨hα0, hα1⟩, ?_⟩
      calc (1 - α z) • b + α z • a
          = (1 - α z - β z) • b + α z • a + β z • c := by rw [hβ0]; simp
        _ = z := hRecon z
  have hSegBC : ∀ z : ℝ × ℝ, z ∈ segment ℝ b c ↔ α z = 0 ∧ 0 ≤ β z ∧ β z ≤ 1 := by
    intro z
    rw [segment_eq_image ℝ b c]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hα_t : α ((1 - t) • b + t • c) = 0 := by
        rw [hα_aff, hα_b, hα_c]; ring
      have hβ_t : β ((1 - t) • b + t • c) = t := by
        rw [hβ_aff, hβ_b, hβ_c]; ring
      exact ⟨hα_t, by linarith, by linarith⟩
    · rintro ⟨hα0, hβ0, hβ1⟩
      refine ⟨β z, ⟨hβ0, hβ1⟩, ?_⟩
      calc (1 - β z) • b + β z • c
          = (1 - α z - β z) • b + α z • a + β z • c := by rw [hα0]; simp
        _ = z := hRecon z
  have hSegCA : ∀ z : ℝ × ℝ, z ∈ segment ℝ c a ↔ 0 ≤ α z ∧ 0 ≤ β z ∧ α z + β z = 1 := by
    intro z
    rw [segment_eq_image ℝ c a]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hα_t : α ((1 - t) • c + t • a) = t := by
        rw [hα_aff, hα_c, hα_a]; ring
      have hβ_t : β ((1 - t) • c + t • a) = 1 - t := by
        rw [hβ_aff, hβ_c, hβ_a]; ring
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hα0, hβ0, hsum⟩
      refine ⟨α z, ⟨hα0, by linarith⟩, ?_⟩
      have h1 : 1 - α z - β z = 0 := by linarith
      have h2 : 1 - α z = β z := by linarith
      calc (1 - α z) • c + α z • a
          = (1 - α z - β z) • b + α z • a + β z • c := by
              rw [h1, h2]; ext <;> simp <;> ring
        _ = z := hRecon z
  have hb_not_ac : b ∉ segment ℝ a c := by
    rw [segment_symm ℝ a c, hSegCA]
    rintro ⟨_, _, hsum⟩
    rw [hα_b, hβ_b] at hsum
    norm_num at hsum
  have hOpenAC : ∀ z : ℝ × ℝ, z ∈ openSegment ℝ a c ↔ 0 < α z ∧ 0 < β z ∧ α z + β z = 1 := by
    intro z
    rw [openSegment_symm ℝ a c, openSegment_eq_image ℝ c a]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hα_t : α ((1 - t) • c + t • a) = t := by
        rw [hα_aff, hα_c, hα_a]; ring
      have hβ_t : β ((1 - t) • c + t • a) = 1 - t := by
        rw [hβ_aff, hβ_c, hβ_a]; ring
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hα0, hβ0, hsum⟩
      refine ⟨α z, ⟨hα0, by linarith⟩, ?_⟩
      have h1 : 1 - α z - β z = 0 := by linarith
      have h2 : 1 - α z = β z := by linarith
      calc (1 - α z) • c + α z • a
          = (1 - α z - β z) • b + α z • a + β z • c := by
              rw [h1, h2]; ext <;> simp <;> ring
        _ = z := hRecon z
  have hTriInt : ∀ z : ℝ × ℝ, z ∈ triInt2D (a, b, c) ↔ 0 < α z ∧ 0 < β z ∧ α z + β z < 1 := by
    intro z
    simp only [triInt2D, triEdges2D, Set.mem_diff, Set.mem_union, hHull, hSegAB, hSegBC, hSegCA]
    constructor
    · rintro ⟨⟨hα0, hβ0, hsum1⟩, hnot⟩
      have hβ_ne : β z ≠ 0 := by
        intro h0z
        exact hnot (Or.inl (Or.inl ⟨h0z, hα0, by linarith⟩))
      have hα_ne : α z ≠ 0 := by
        intro h0z
        exact hnot (Or.inl (Or.inr ⟨h0z, hβ0, by linarith⟩))
      have hsum_ne : α z + β z ≠ 1 := by
        intro h1z
        exact hnot (Or.inr ⟨hα0, hβ0, h1z⟩)
      exact ⟨lt_of_le_of_ne hα0 (Ne.symm hα_ne),
             lt_of_le_of_ne hβ0 (Ne.symm hβ_ne),
             lt_of_le_of_ne hsum1 hsum_ne⟩
    · rintro ⟨hα_pos, hβ_pos, hsum_lt⟩
      refine ⟨⟨le_of_lt hα_pos, le_of_lt hβ_pos, le_of_lt hsum_lt⟩, ?_⟩
      rintro ((⟨hβ0, _, _⟩ | ⟨hα0, _, _⟩) | ⟨_, _, hsum1⟩) <;> linarith
  have hTriPre : IsPreconnected (triInt2D (a, b, c)) := by
    have hConvInt : Convex ℝ (triInt2D (a, b, c)) := by
      intro x hx y hy u v hu hv huv
      rw [hTriInt] at hx hy ⊢
      have hu_eq : u = 1 - v := by linarith
      have h1v : 0 ≤ 1 - v := by linarith
      rw [hu_eq, hα_aff, hβ_aff]
      rcases hx with ⟨hx1, hx2, hx3⟩
      rcases hy with ⟨hy1, hy2, hy3⟩
      by_cases hv0 : v = 0
      · subst hv0
        exact ⟨by linarith, by linarith, by linarith⟩
      · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
        refine ⟨?_, ?_, ?_⟩
        · linarith [mul_nonneg h1v (le_of_lt hx1), mul_pos hv_pos hy1]
        · linarith [mul_nonneg h1v (le_of_lt hx2), mul_pos hv_pos hy2]
        · have h_le1 : (1 - v) * (α x + β x) ≤ 1 - v := by
            have := mul_le_mul_of_nonneg_left (le_of_lt hx3) h1v
            linarith
          have h_lt2 : v * (α y + β y) < v := by
            have := mul_lt_mul_of_pos_left hy3 hv_pos
            linarith
          linarith
    exact hConvInt.isPreconnected
  
  have hRayBall : ∀ (u v : ℝ × ℝ) (r : ℝ), 0 < r →
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) • u + t • v ∈ Metric.ball u r := by
    intro u v r hr
    let D : ℝ := |v.1 - u.1| + |v.2 - u.2| + 1
    have hD_pos : 0 < D := by
      dsimp only [D]; linarith [abs_nonneg (v.1 - u.1), abs_nonneg (v.2 - u.2)]
    let t : ℝ := min (1 / 2) (r / (2 * D))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr (by linarith))
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have htD : t * (2 * D) ≤ r :=
      (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * D)).mp (min_le_right _ _)
    refine ⟨t, ⟨ht_pos, ht_lt1⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
    have h1 : ((1 - t) • u + t • v - u).1 = t * (v.1 - u.1) := by simp; ring
    have h2 : ((1 - t) • u + t • v - u).2 = t * (v.2 - u.2) := by simp; ring
    rw [h1, h2, abs_mul, abs_mul, abs_of_pos ht_pos]
    have hb1 : t * |v.1 - u.1| ≤ t * D :=
      mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith [abs_nonneg (v.2 - u.2)]) (le_of_lt ht_pos)
    have hb2 : t * |v.2 - u.2| ≤ t * D :=
      mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith [abs_nonneg (v.1 - u.1)]) (le_of_lt ht_pos)
    have htD_pos : 0 < t * D := mul_pos ht_pos hD_pos
    exact ⟨by linarith, by linarith⟩
  
  obtain ⟨_, hNeAdj, hAdjInter, hDisjNonAdj⟩ := hSimple
  have hGetEq : ∀ (u v : ℕ) (hu : u < M) (hv : v < M), u = v → Q₀[u]'hu = Q₀[v]'hv := by
    rintro u _ hu hv rfl
    rfl
  let edge : Fin M → Set (ℝ × ℝ) := fun i =>
    segment ℝ (Q₀[i.val]'i.isLt) (Q₀[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
  have hVertMemEdge : ∀ (j k : Fin M), Q₀[j.val]'j.isLt ∈ edge k →
      j.val = k.val ∨ j.val = (k.val + 1) % M := by
    intro j k hmem
    by_contra h_neither
    push_neg at h_neither
    rcases h_neither with ⟨hjk, hjk1⟩
    have hj_self : Q₀[j.val]'j.isLt ∈ edge j := left_mem_segment ℝ _ _
    by_cases h_adj : (j.val + 1) % M = k.val
    · have hk1_mod : (k.val + 1) % M = (j.val + 2) % M := by
        calc (k.val + 1) % M
            = ((j.val + 1) % M + 1) % M := by rw [← h_adj]
          _ = (j.val + 1 + 1) % M := Nat.mod_add_mod (j.val + 1) M 1
          _ = (j.val + 2) % M := rfl
      have h_ek : edge k =
          segment ℝ (Q₀[(j.val + 1) % M]'(Nat.mod_lt _ h0))
            (Q₀[(j.val + 2) % M]'(Nat.mod_lt _ h0)) := by
        dsimp only [edge]
        rw [hGetEq k.val ((j.val + 1) % M) _ _ h_adj.symm,
            hGetEq ((k.val + 1) % M) ((j.val + 2) % M) _ _ hk1_mod]
      rw [h_ek] at hmem
      have h_eq : Q₀[j.val]'j.isLt = Q₀[(j.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
        hAdjInter j ⟨hj_self, hmem⟩
      exact hNeAdj j h_eq
    · exact Set.disjoint_left.mp (hDisjNonAdj j k hjk h_adj (Ne.symm hjk1)) hj_self hmem
  have hVertInj : ∀ (i j : Fin M), Q₀[i.val]'i.isLt = Q₀[j.val]'j.isLt → i.val = j.val := by
    intro i j hij
    have hi_mem : Q₀[i.val]'i.isLt ∈ edge j := by
      rw [hij]
      exact left_mem_segment ℝ _ _
    rcases hVertMemEdge i j hi_mem with h_eq | h_next
    · exact h_eq
    · exfalso
      apply hNeAdj j
      rw [← hij]
      exact hGetEq i.val ((j.val + 1) % M) _ _ h_next
  have hVertNotOpenEdge : ∀ (j k : Fin M),
      Q₀[j.val]'j.isLt ∉ openSegment ℝ (Q₀[k.val]'k.isLt)
        (Q₀[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    intro j k hmem
    have hmem_seg : Q₀[j.val]'j.isLt ∈ edge k := openSegment_subset_segment ℝ _ _ hmem
    rcases hVertMemEdge j k hmem_seg with h_eq | h_next
    · rw [hGetEq j.val k.val j.isLt k.isLt h_eq] at hmem
      exact hNeAdj k (left_mem_openSegment_iff.mp hmem)
    · rw [hGetEq j.val ((k.val + 1) % M) j.isLt (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) h_next] at hmem
      exact hNeAdj k (right_mem_openSegment_iff.mp hmem)
  have hEdge0 : edge ⟨0, h0⟩ = segment ℝ b c := by
    dsimp only [edge, b, c]
    have hmod1 : (0 + 1) % M = 1 := Nat.mod_eq_of_lt h1
    rw [hGetEq ((0 + 1) % M) 1 _ _ hmod1]
  have hEdgeLast : edge ⟨M - 1, hlast⟩ = segment ℝ a b := by
    dsimp only [edge, a, b]
    have hmod0 : (M - 1 + 1) % M = 0 := by
      have hm : M - 1 + 1 = M := by omega
      rw [hm, Nat.mod_self]
    rw [hGetEq ((M - 1 + 1) % M) 0 _ _ hmod0]
  have hEdgeDecomp : ∀ p ∈ polyEdgeSet2D Q₀,
      p ∈ segment ℝ b c ∨ p ∈ segment ℝ a b ∨
      ∃ (k : ℕ) (hk : k < M) (hk1 : k + 1 < M),
        1 ≤ k ∧ k + 2 ≤ M ∧ p ∈ segment ℝ (Q₀[k]'hk) (Q₀[k + 1]'hk1) := by
    intro p hp
    rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
    change p ∈ edge i at hi
    by_cases hi0 : i.val = 0
    · left
      have hfi : i = ⟨0, h0⟩ := Fin.ext hi0
      rwa [hfi, hEdge0] at hi
    · by_cases hil : i.val = M - 1
      · right; left
        have hfi : i = ⟨M - 1, hlast⟩ := Fin.ext hil
        rwa [hfi, hEdgeLast] at hi
      · right; right
        have hk1_lt : i.val + 1 < M := by omega
        refine ⟨i.val, i.isLt, hk1_lt, by omega, by omega, ?_⟩
        have hmod : (i.val + 1) % M = i.val + 1 := Nat.mod_eq_of_lt hk1_lt
        dsimp only [edge] at hi
        rwa [hGetEq ((i.val + 1) % M) (i.val + 1) _ _ hmod] at hi
  have hIntAvoid : ∀ (j : ℕ) (hj : j < M), 2 ≤ j → j + 2 ≤ M →
      Q₀[j]'hj ∉ segment ℝ b c ∧ Q₀[j]'hj ∉ segment ℝ a b := by
    intro j hj hj2 hjM
    constructor
    · intro hmem
      rw [← hEdge0] at hmem
      rcases hVertMemEdge ⟨j, hj⟩ ⟨0, h0⟩ hmem with h_eq | h_next
      · dsimp only at h_eq; omega
      · dsimp only at h_next
        rw [Nat.mod_eq_of_lt h1] at h_next
        omega
    · intro hmem
      rw [← hEdgeLast] at hmem
      rcases hVertMemEdge ⟨j, hj⟩ ⟨M - 1, hlast⟩ hmem with h_eq | h_next
      · dsimp only at h_eq; omega
      · dsimp only at h_next
        have hm : M - 1 + 1 = M := by omega
        rw [hm, Nat.mod_self] at h_next
        omega
  have hNonCornerEdge : ∀ (k : ℕ) (hk : k < M) (hk1 : k + 1 < M), 1 ≤ k → k + 2 ≤ M →
      let p₀ := Q₀[k]'hk
      let p₁ := Q₀[k + 1]'hk1
      ¬(p₀ = a ∧ p₁ = c) ∧ ¬(p₀ = c ∧ p₁ = a) ∧
      a ∉ openSegment ℝ p₀ p₁ ∧ c ∉ openSegment ℝ p₀ p₁ ∧
      Disjoint (openSegment ℝ p₀ p₁) (segment ℝ b c) ∧
      Disjoint (openSegment ℝ p₀ p₁) (segment ℝ a b) := by
    intro k hk hk1 hk_ge1 hk_leM
    dsimp only
    have hmod_k : (k + 1) % M = k + 1 := Nat.mod_eq_of_lt hk1
    have h_ek : edge ⟨k, hk⟩ = segment ℝ (Q₀[k]'hk) (Q₀[k + 1]'hk1) := by
      dsimp only [edge]
      rw [hGetEq ((k + 1) % M) (k + 1) _ _ hmod_k]
    have h_open_eq : openSegment ℝ (Q₀[k]'hk) (Q₀[k + 1]'hk1) =
        openSegment ℝ (Q₀[k]'hk) (Q₀[(k + 1) % M]'(Nat.mod_lt _ h0)) := by
      rw [hGetEq ((k + 1) % M) (k + 1) _ _ hmod_k]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨hp0_a, _⟩
      have h_idx := hVertInj ⟨k, hk⟩ ⟨M - 1, hlast⟩ hp0_a
      dsimp only at h_idx; omega
    · rintro ⟨hp0_c, hp1_a⟩
      have h_idx0 := hVertInj ⟨k, hk⟩ ⟨1, h1⟩ hp0_c
      have h_idx1 := hVertInj ⟨k + 1, hk1⟩ ⟨M - 1, hlast⟩ hp1_a
      dsimp only at h_idx0 h_idx1; omega
    · rw [h_open_eq]
      exact hVertNotOpenEdge ⟨M - 1, hlast⟩ ⟨k, hk⟩
    · rw [h_open_eq]
      exact hVertNotOpenEdge ⟨1, h1⟩ ⟨k, hk⟩
    · rw [Set.disjoint_left]
      intro z hz_open hz_bc
      have hz_ek : z ∈ edge ⟨k, hk⟩ := by
        rw [h_ek]
        exact openSegment_subset_segment ℝ _ _ hz_open
      rw [← hEdge0] at hz_bc
      have hz_ne_p0 : z ≠ Q₀[k]'hk := by
        rintro rfl
        rw [h_open_eq] at hz_open
        exact hVertNotOpenEdge ⟨k, hk⟩ ⟨k, hk⟩ hz_open
      by_cases hk_one : k = 1
      · have hmod1 : (0 + 1) % M = 1 := Nat.mod_eq_of_lt h1
        have hmod2 : (0 + 2) % M = 2 := Nat.mod_eq_of_lt (by omega)
        have h_e1 : segment ℝ (Q₀[(0 + 1) % M]'(Nat.mod_lt _ h0))
            (Q₀[(0 + 2) % M]'(Nat.mod_lt _ h0)) = edge ⟨k, hk⟩ := by
          rw [h_ek]
          subst hk_one
          rw [hGetEq ((0 + 1) % M) 1 _ _ hmod1, hGetEq ((0 + 2) % M) 2 _ _ hmod2]
        have h_inter := hAdjInter ⟨0, h0⟩
        change edge ⟨0, h0⟩ ∩ _ ⊆ _ at h_inter
        rw [h_e1] at h_inter
        have hz_eq : z = Q₀[(0 + 1) % M]'(Nat.mod_lt _ h0) := h_inter ⟨hz_bc, hz_ek⟩
        apply hz_ne_p0
        rw [hz_eq]
        exact hGetEq ((0 + 1) % M) k _ _ (hmod1.trans hk_one.symm)
      · have h0_ne_k : (0 : ℕ) ≠ k := by omega
        have h01_ne_k : (0 + 1) % M ≠ k := by rw [Nat.mod_eq_of_lt h1]; omega
        have hk1_ne_0 : (k + 1) % M ≠ 0 := by rw [hmod_k]; omega
        exact Set.disjoint_left.mp (hDisjNonAdj ⟨0, h0⟩ ⟨k, hk⟩ h0_ne_k h01_ne_k hk1_ne_0)
          hz_bc hz_ek
    · rw [Set.disjoint_left]
      intro z hz_open hz_ab
      have hz_ek : z ∈ edge ⟨k, hk⟩ := by
        rw [h_ek]
        exact openSegment_subset_segment ℝ _ _ hz_open
      rw [← hEdgeLast] at hz_ab
      have hz_ne_p1 : z ≠ Q₀[k + 1]'hk1 := by
        rintro rfl
        rw [h_open_eq] at hz_open
        exact hVertNotOpenEdge ⟨k + 1, hk1⟩ ⟨k, hk⟩ hz_open
      by_cases hk_pen : k = M - 2
      · have hmod_p1 : (k + 1) % M = M - 1 := by
          rw [hmod_k]; omega
        have hmod_p2 : (k + 2) % M = 0 := by
          have hm : k + 2 = M := by omega
          rw [hm, Nat.mod_self]
        have h_elast : segment ℝ (Q₀[(k + 1) % M]'(Nat.mod_lt _ h0))
            (Q₀[(k + 2) % M]'(Nat.mod_lt _ h0)) = edge ⟨M - 1, hlast⟩ := by
          rw [hEdgeLast]
          dsimp only [a, b]
          rw [hGetEq ((k + 1) % M) (M - 1) _ _ hmod_p1, hGetEq ((k + 2) % M) 0 _ _ hmod_p2]
        have h_inter := hAdjInter ⟨k, hk⟩
        change edge ⟨k, hk⟩ ∩ _ ⊆ _ at h_inter
        rw [h_elast] at h_inter
        have hz_eq : z = Q₀[(k + 1) % M]'(Nat.mod_lt _ h0) := h_inter ⟨hz_ek, hz_ab⟩
        apply hz_ne_p1
        rw [hz_eq]
        exact hGetEq ((k + 1) % M) (k + 1) _ _ hmod_k
      · have hk_ne_l : k ≠ M - 1 := by omega
        have hk1_ne_l : (k + 1) % M ≠ M - 1 := by rw [hmod_k]; omega
        have hl1_ne_k : (M - 1 + 1) % M ≠ k := by
          have hm : M - 1 + 1 = M := by omega
          rw [hm, Nat.mod_self]; omega
        exact Set.disjoint_left.mp (hDisjNonAdj ⟨k, hk⟩ ⟨M - 1, hlast⟩ hk_ne_l hk1_ne_l hl1_ne_k)
          hz_ek hz_ab
  
  have hSectorExit : ∀ (p₀ p₁ p : ℝ × ℝ),
      p ∈ openSegment ℝ p₀ p₁ →
      0 < α p → 0 < β p → α p + β p ≤ 1 →
      α p₀ + β p₀ < 1 → (α p₀ < 0 ∨ β p₀ < 0) →
      ∃ z_star ∈ openSegment ℝ p₀ p₁, z_star ∈ segment ℝ a b ∨ z_star ∈ segment ℝ b c := by
    intro p₀ p₁ p hp hα_p hβ_p hsum_p hsum_p0 hneg_p0
    rw [openSegment_eq_image ℝ p₀ p₁] at hp
    rcases hp with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    let p_pt : ℝ × ℝ := (1 - s) • p₀ + s • p₁
    change 0 < α p_pt at hα_p
    change 0 < β p_pt at hβ_p
    change α p_pt + β p_pt ≤ 1 at hsum_p
    let θ_α : ℝ := if α p₀ < 0 then -α p₀ / (α p_pt - α p₀) else 0
    let θ_β : ℝ := if β p₀ < 0 then -β p₀ / (β p_pt - β p₀) else 0
    let θ_star : ℝ := max θ_α θ_β
    have hθα_bounds : 0 ≤ θ_α ∧ θ_α < 1 ∧ (α p₀ < 0 → 0 < θ_α) := by
      dsimp only [θ_α]
      split_ifs with hlt
      · have hden : 0 < α p_pt - α p₀ := by linarith
        exact ⟨le_of_lt (div_pos (by linarith) hden),
               (div_lt_one hden).mpr (by linarith),
               fun _ => div_pos (by linarith) hden⟩
      · exact ⟨le_refl 0, by norm_num, fun h => False.elim (hlt h)⟩
    have hθβ_bounds : 0 ≤ θ_β ∧ θ_β < 1 ∧ (β p₀ < 0 → 0 < θ_β) := by
      dsimp only [θ_β]
      split_ifs with hlt
      · have hden : 0 < β p_pt - β p₀ := by linarith
        exact ⟨le_of_lt (div_pos (by linarith) hden),
               (div_lt_one hden).mpr (by linarith),
               fun _ => div_pos (by linarith) hden⟩
      · exact ⟨le_refl 0, by norm_num, fun h => False.elim (hlt h)⟩
    have hθ_pos : 0 < θ_star := by
      rcases hneg_p0 with hα_neg | hβ_neg
      · exact lt_of_lt_of_le (hθα_bounds.2.2 hα_neg) (le_max_left _ _)
      · exact lt_of_lt_of_le (hθβ_bounds.2.2 hβ_neg) (le_max_right _ _)
    have hθ_lt1 : θ_star < 1 := max_lt hθα_bounds.2.1 hθβ_bounds.2.1
    let z_star : ℝ × ℝ := (1 - θ_star) • p₀ + θ_star • p_pt
    have hz_open : z_star ∈ openSegment ℝ p₀ p₁ := by
      rw [openSegment_eq_image ℝ p₀ p₁]
      refine ⟨θ_star * s, ⟨mul_pos hθ_pos hs0, by nlinarith⟩, ?_⟩
      dsimp only [z_star, p_pt]
      ext <;> simp <;> ring
    have hα_z_eq : α z_star = (1 - θ_star) * α p₀ + θ_star * α p_pt := hα_aff p₀ p_pt θ_star
    have hβ_z_eq : β z_star = (1 - θ_star) * β p₀ + θ_star * β p_pt := hβ_aff p₀ p_pt θ_star
    have hα_z_nonneg : 0 ≤ α z_star := by
      by_cases hlt : α p₀ < 0
      · have hden : 0 < α p_pt - α p₀ := by linarith
        have hθ_ge : -α p₀ / (α p_pt - α p₀) ≤ θ_star := by
          have h_eq : θ_α = -α p₀ / (α p_pt - α p₀) := if_pos hlt
          rw [← h_eq]
          exact le_max_left _ _
        have hmul : (-α p₀ / (α p_pt - α p₀)) * (α p_pt - α p₀) ≤ θ_star * (α p_pt - α p₀) :=
          mul_le_mul_of_nonneg_right hθ_ge (le_of_lt hden)
        rw [div_mul_cancel₀ _ (ne_of_gt hden)] at hmul
        rw [hα_z_eq]
        linarith
      · rw [hα_z_eq]
        nlinarith
    have hβ_z_nonneg : 0 ≤ β z_star := by
      by_cases hlt : β p₀ < 0
      · have hden : 0 < β p_pt - β p₀ := by linarith
        have hθ_ge : -β p₀ / (β p_pt - β p₀) ≤ θ_star := by
          have h_eq : θ_β = -β p₀ / (β p_pt - β p₀) := if_pos hlt
          rw [← h_eq]
          exact le_max_right _ _
        have hmul : (-β p₀ / (β p_pt - β p₀)) * (β p_pt - β p₀) ≤ θ_star * (β p_pt - β p₀) :=
          mul_le_mul_of_nonneg_right hθ_ge (le_of_lt hden)
        rw [div_mul_cancel₀ _ (ne_of_gt hden)] at hmul
        rw [hβ_z_eq]
        linarith
      · rw [hβ_z_eq]
        nlinarith
    have hsum_z_le1 : α z_star + β z_star ≤ 1 := by
      rw [hα_z_eq, hβ_z_eq]
      nlinarith
    refine ⟨z_star, hz_open, ?_⟩
    rcases max_choice θ_α θ_β with h_maxα | h_maxβ
    · right
      have hlt : α p₀ < 0 := by
        by_contra hge
        have h0z : θ_α = 0 := if_neg hge
        change θ_star = θ_α at h_maxα
        linarith
      have hden : α p_pt - α p₀ ≠ 0 := by linarith
      have hθ_val : θ_star = -α p₀ / (α p_pt - α p₀) := by
        change θ_star = θ_α at h_maxα
        rw [h_maxα]
        exact if_pos hlt
      have hα_zero : α z_star = 0 := by
        calc α z_star
            = α p₀ + θ_star * (α p_pt - α p₀) := by rw [hα_z_eq]; ring
          _ = α p₀ + (-α p₀ / (α p_pt - α p₀)) * (α p_pt - α p₀) := by rw [hθ_val]
          _ = 0 := by rw [div_mul_cancel₀ _ hden]; ring
      rw [hSegBC]
      exact ⟨hα_zero, hβ_z_nonneg, by linarith⟩
    · left
      have hlt : β p₀ < 0 := by
        by_contra hge
        have h0z : θ_β = 0 := if_neg hge
        change θ_star = θ_β at h_maxβ
        linarith
      have hden : β p_pt - β p₀ ≠ 0 := by linarith
      have hθ_val : θ_star = -β p₀ / (β p_pt - β p₀) := by
        change θ_star = θ_β at h_maxβ
        rw [h_maxβ]
        exact if_pos hlt
      have hβ_zero : β z_star = 0 := by
        calc β z_star
            = β p₀ + θ_star * (β p_pt - β p₀) := by rw [hβ_z_eq]; ring
          _ = β p₀ + (-β p₀ / (β p_pt - β p₀)) * (β p_pt - β p₀) := by rw [hθ_val]
          _ = 0 := by rw [div_mul_cancel₀ _ hden]; ring
      rw [hSegAB]
      exact ⟨hβ_zero, hα_z_nonneg, by linarith⟩
  
  refine ⟨hTriPre, hb_not_ac, ?_⟩
  let τ : ℝ × ℝ → ℝ := fun z => α z + β z
  let P_in : Fin M → Prop := fun j =>
    2 ≤ j.val ∧ j.val + 2 ≤ M ∧ Q₀[j.val]'j.isLt ∈ triHull2D (a, b, c)
  letI : DecidablePred P_in := fun _ => Classical.propDecidable _
  let S_in : Finset (Fin M) := Finset.univ.filter P_in
  by_cases hSin : S_in.Nonempty
  · 
    right
    obtain ⟨d_fin, hd_mem, hd_min⟩ :=
      Finset.exists_min_image S_in (fun j : Fin M => τ (Q₀[j.val]'j.isLt)) hSin
    have hd_props : P_in d_fin := (Finset.mem_filter.mp hd_mem).2
    rcases hd_props with ⟨hd2, hdM, hq_hull⟩
    let d : ℕ := d_fin.val
    have hd : d < M := d_fin.isLt
    let q_d : ℝ × ℝ := Q₀[d]'hd
    obtain ⟨hq_α0, hq_β0, hq_sum1⟩ := (hHull q_d).mp hq_hull
    obtain ⟨hq_not_bc, hq_not_ab⟩ := hIntAvoid d hd hd2 hdM
    have hq_α_pos : 0 < α q_d := by
      have hne : α q_d ≠ 0 := by
        intro h0z
        exact hq_not_bc ((hSegBC q_d).mpr ⟨h0z, hq_β0, by linarith⟩)
      exact lt_of_le_of_ne hq_α0 (Ne.symm hne)
    have hq_β_pos : 0 < β q_d := by
      have hne : β q_d ≠ 0 := by
        intro h0z
        exact hq_not_ab ((hSegAB q_d).mpr ⟨h0z, hq_α0, by linarith⟩)
      exact lt_of_le_of_ne hq_β0 (Ne.symm hne)
    have hOpenSubTri : openSegment ℝ b q_d ⊆ triInt2D (a, b, c) := by
      intro p hp
      rw [openSegment_eq_image ℝ b q_d] at hp
      rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rw [hTriInt, hα_aff, hβ_aff, hα_b, hβ_b]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hSubTauOut : ∀ (m : ℕ) (hm : m < M), 1 ≤ m → τ (Q₀[m]'hm) < τ q_d →
        α (Q₀[m]'hm) < 0 ∨ β (Q₀[m]'hm) < 0 := by
      intro m hm hm1 hlt_tau
      have hm_ne1 : m ≠ 1 := by
        rintro rfl
        have hc_tau : τ (Q₀[1]'hm) = 1 := by
          change α c + β c = 1
          rw [hα_c, hβ_c]; norm_num
        dsimp only [τ] at hlt_tau
        linarith
      have hm_nelast : m ≠ M - 1 := by
        rintro rfl
        have ha_tau : τ (Q₀[M - 1]'hm) = 1 := by
          change α a + β a = 1
          rw [hα_a, hβ_a]; norm_num
        dsimp only [τ] at hlt_tau
        linarith
      have hm2 : 2 ≤ m := by omega
      have hmM : m + 2 ≤ M := by omega
      have h_not_hull : Q₀[m]'hm ∉ triHull2D (a, b, c) := by
        intro h_in_hull
        have hm_Sin : (⟨m, hm⟩ : Fin M) ∈ S_in :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2, hmM, h_in_hull⟩
        have h_ge := hd_min ⟨m, hm⟩ hm_Sin
        dsimp only [q_d, d] at hlt_tau
        linarith
      rw [hHull] at h_not_hull
      by_contra h_both_nonneg
      push_neg at h_both_nonneg
      exact h_not_hull ⟨h_both_nonneg.1, h_both_nonneg.2, by dsimp only [τ] at hlt_tau; linarith⟩
    have hDisjBQd : Disjoint (openSegment ℝ b q_d) (polyEdgeSet2D Q₀) := by
      rw [Set.disjoint_left]
      intro p hp_seg hp_edge
      have hp_tri : p ∈ triInt2D (a, b, c) := hOpenSubTri hp_seg
      obtain ⟨hp_α, hp_β, _⟩ := (hTriInt p).mp hp_tri
      have hp_tau_lt : τ p < τ q_d := by
        rw [openSegment_eq_image ℝ b q_d] at hp_seg
        rcases hp_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        dsimp only [τ]
        rw [hα_aff, hβ_aff, hα_b, hβ_b]
        nlinarith
      rcases hEdgeDecomp p hp_edge with hp_bc | hp_ab | ⟨k, hk, hk1, hk_ge1, hk_leM, hp_ek⟩
      · have h0z := ((hSegBC p).mp hp_bc).1
        linarith
      · have h0z := ((hSegAB p).mp hp_ab).1
        linarith
      · obtain ⟨_, _, _, _, hDisj_bc, hDisj_ab⟩ := hNonCornerEdge k hk hk1 hk_ge1 hk_leM
        let p₀ := Q₀[k]'hk
        let p₁ := Q₀[k + 1]'hk1
        have hp_ne_p0 : p ≠ p₀ := by
          rintro rfl
          rcases hSubTauOut k hk hk_ge1 hp_tau_lt with hneg | hneg <;> linarith
        have hp_ne_p1 : p ≠ p₁ := by
          rintro rfl
          rcases hSubTauOut (k + 1) hk1 (by omega) hp_tau_lt with hneg | hneg <;> linarith
        rw [← insert_endpoints_openSegment ℝ p₀ p₁] at hp_ek
        have hp_open : p ∈ openSegment ℝ p₀ p₁ := by
          rcases hp_ek with rfl | rfl | h_in
          · exact False.elim (hp_ne_p0 rfl)
          · exact False.elim (hp_ne_p1 rfl)
          · exact h_in
        have h_tau_end : τ p₀ < τ q_d ∨ τ p₁ < τ q_d := by
          have hp_img := hp_open
          rw [openSegment_eq_image ℝ p₀ p₁] at hp_img
          rcases hp_img with ⟨s, ⟨hs0, hs1⟩, hps⟩
          have h_aff_tau : τ p = (1 - s) * τ p₀ + s * τ p₁ := by
            rw [← hps]
            dsimp only [τ]
            rw [hα_aff, hβ_aff]
            ring
          by_contra h_both_ge
          push_neg at h_both_ge
          nlinarith
        rcases h_tau_end with h_lt0 | h_lt1
        · have hneg0 := hSubTauOut k hk hk_ge1 h_lt0
          obtain ⟨z_star, hz_open, hz_side⟩ :=
            hSectorExit p₀ p₁ p hp_open hp_α hp_β (by dsimp only [τ] at hp_tau_lt; linarith)
              (by dsimp only [τ] at h_lt0; linarith) hneg0
          rcases hz_side with hz_ab | hz_bc
          · exact Set.disjoint_left.mp hDisj_ab hz_open hz_ab
          · exact Set.disjoint_left.mp hDisj_bc hz_open hz_bc
        · have hneg1 := hSubTauOut (k + 1) hk1 (by omega) h_lt1
          have hp_open_sym : p ∈ openSegment ℝ p₁ p₀ := by
            rwa [openSegment_symm ℝ p₁ p₀]
          obtain ⟨z_star, hz_open, hz_side⟩ :=
            hSectorExit p₁ p₀ p hp_open_sym hp_α hp_β (by dsimp only [τ] at hp_tau_lt; linarith)
              (by dsimp only [τ] at h_lt1; linarith) hneg1
          rw [openSegment_symm ℝ p₁ p₀] at hz_open
          rcases hz_side with hz_ab | hz_bc
          · exact Set.disjoint_left.mp hDisj_ab hz_open hz_ab
          · exact Set.disjoint_left.mp hDisj_bc hz_open hz_bc
    refine ⟨d, hd, hd2, hdM, ?_⟩
    change Disjoint (openSegment ℝ b q_d) (polyEdgeSet2D Q₀) ∧
      openSegment ℝ b q_d ⊆ triInt2D (a, b, c) ∧
      (∀ δ : ℝ, 0 < δ → ∃ p₀ ∈ Metric.ball b δ, p₀ ∈ openSegment ℝ b q_d) ∧
      (∃ α_s β_s : ℝ, 0 < α_s ∧ 0 < β_s ∧
        det2D (b - q_d) (c - q_d) = α_s * det2D (b - a) (c - a) ∧
        det2D (b - a) (q_d - a) = β_s * det2D (b - a) (c - a)) ∧
      (∀ δ : ℝ, 0 < δ →
        (∃ z₁ ∈ Metric.ball b δ,
          z₁ ∈ openSegment ℝ b c ∧ z₁ ∉ segment ℝ b q_d ∧ z₁ ∉ triHull2D (a, b, q_d)) ∧
        (∃ z₂ ∈ Metric.ball b δ,
          z₂ ∈ openSegment ℝ a b ∧ z₂ ∉ segment ℝ b q_d ∧ z₂ ∉ triHull2D (q_d, b, c)))
    refine ⟨hDisjBQd, hOpenSubTri, ?_, ?_, ?_⟩
    · intro δ hδ
      obtain ⟨t, ht, hball⟩ := hRayBall b q_d δ hδ
      refine ⟨(1 - t) • b + t • q_d, hball, ?_⟩
      rw [openSegment_eq_image ℝ b q_d]
      exact ⟨t, ht, rfl⟩
    · refine ⟨α q_d, β q_d, hq_α_pos, hq_β_pos, ?_, ?_⟩
      · dsimp only [α]
        field_simp [hΔ]
        dsimp only [Δ, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      · dsimp only [β]
        field_simp [hΔ]
        dsimp only [Δ, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
    · 
      let ϕ : ℝ × ℝ → ℝ := fun w => det2D (q_d - b) (w - b) / Δ
      have hϕ_aff : ∀ (x y : ℝ × ℝ) (t : ℝ), ϕ ((1 - t) • x + t • y) = (1 - t) * ϕ x + t * ϕ y := by
        intro x y t
        dsimp only [ϕ, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hϕ_b : ϕ b = 0 := by
        dsimp only [ϕ, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      have hϕ_q : ϕ q_d = 0 := by
        dsimp only [ϕ, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      have hϕ_c : ϕ c = α q_d := rfl
      have hϕ_a : ϕ a = -β q_d := by
        dsimp only [ϕ, β, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      have hHull_abq : ∀ w ∈ triHull2D (a, b, q_d), ϕ w ≤ 0 := by
        have hSub : ({a, b, q_d} : Set (ℝ × ℝ)) ⊆ {w | ϕ w ≤ 0} := by
          intro w hw
          rcases hw with rfl | rfl | rfl
          · change ϕ a ≤ 0; rw [hϕ_a]; linarith
          · change ϕ b ≤ 0; rw [hϕ_b]
          · change ϕ q_d ≤ 0; rw [hϕ_q]
        have hConv : Convex ℝ {w : ℝ × ℝ | ϕ w ≤ 0} := by
          intro x hx y hy u v hu hv huv
          change ϕ (u • x + v • y) ≤ 0
          have hu_eq : u = 1 - v := by linarith
          rw [hu_eq, hϕ_aff]
          change ϕ x ≤ 0 at hx
          change ϕ y ≤ 0 at hy
          nlinarith
        exact fun w hw => convexHull_min hSub hConv hw
      have hHull_qbc : ∀ w ∈ triHull2D (q_d, b, c), 0 ≤ ϕ w := by
        have hSub : ({q_d, b, c} : Set (ℝ × ℝ)) ⊆ {w | 0 ≤ ϕ w} := by
          intro w hw
          rcases hw with rfl | rfl | rfl
          · change 0 ≤ ϕ q_d; rw [hϕ_q]
          · change 0 ≤ ϕ b; rw [hϕ_b]
          · change 0 ≤ ϕ c; rw [hϕ_c]; linarith
        have hConv : Convex ℝ {w : ℝ × ℝ | 0 ≤ ϕ w} := by
          intro x hx y hy u v hu hv huv
          change 0 ≤ ϕ (u • x + v • y)
          have hu_eq : u = 1 - v := by linarith
          rw [hu_eq, hϕ_aff]
          change 0 ≤ ϕ x at hx
          change 0 ≤ ϕ y at hy
          nlinarith
        exact fun w hw => convexHull_min hSub hConv hw
      have hSeg_sub_abq : segment ℝ b q_d ⊆ triHull2D (a, b, q_d) :=
        segment_subset_convexHull (by simp) (by simp)
      have hSeg_sub_qbc : segment ℝ b q_d ⊆ triHull2D (q_d, b, c) :=
        segment_subset_convexHull (by simp) (by simp)
      intro δ hδ
      constructor
      · obtain ⟨t₁, ht₁, hball₁⟩ := hRayBall b c δ hδ
        let z₁ : ℝ × ℝ := (1 - t₁) • b + t₁ • c
        have hz₁_open : z₁ ∈ openSegment ℝ b c := by
          rw [openSegment_eq_image ℝ b c]
          exact ⟨t₁, ht₁, rfl⟩
        have hϕ_z₁ : 0 < ϕ z₁ := by
          dsimp only [z₁]
          rw [hϕ_aff, hϕ_b, hϕ_c]
          nlinarith [ht₁.1]
        have hz₁_not_hull : z₁ ∉ triHull2D (a, b, q_d) := fun h =>
          not_le_of_gt hϕ_z₁ (hHull_abq z₁ h)
        exact ⟨z₁, hball₁, hz₁_open, fun h => hz₁_not_hull (hSeg_sub_abq h), hz₁_not_hull⟩
      · obtain ⟨t₂, ht₂, hball₂⟩ := hRayBall b a δ hδ
        let z₂ : ℝ × ℝ := (1 - t₂) • b + t₂ • a
        have hz₂_open : z₂ ∈ openSegment ℝ a b := by
          rw [openSegment_symm ℝ a b, openSegment_eq_image ℝ b a]
          exact ⟨t₂, ht₂, rfl⟩
        have hϕ_z₂ : ϕ z₂ < 0 := by
          dsimp only [z₂]
          rw [hϕ_aff, hϕ_b, hϕ_a]
          nlinarith [ht₂.1]
        have hz₂_not_hull : z₂ ∉ triHull2D (q_d, b, c) := fun h =>
          not_le_of_gt hϕ_z₂ (hHull_qbc z₂ h)
        exact ⟨z₂, hball₂, hz₂_open, fun h => hz₂_not_hull (hSeg_sub_qbc h), hz₂_not_hull⟩
  · 
    left
    have hHullVertAC : ∀ (m : ℕ) (hm : m < M), 1 ≤ m →
        Q₀[m]'hm ∈ triHull2D (a, b, c) → Q₀[m]'hm = a ∨ Q₀[m]'hm = c := by
      intro m hm hm1 h_in
      by_cases hm_c : m = 1
      · right
        exact hGetEq m 1 hm h1 hm_c
      · by_cases hm_a : m = M - 1
        · left
          exact hGetEq m (M - 1) hm hlast hm_a
        · exfalso
          have hm2 : 2 ≤ m := by omega
          have hmM : m + 2 ≤ M := by omega
          have hm_Sin : (⟨m, hm⟩ : Fin M) ∈ S_in :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2, hmM, h_in⟩
          exact hSin ⟨⟨m, hm⟩, hm_Sin⟩
    have hOneWayStraddle : ∀ (u₀ u₁ : ℝ × ℝ),
        α u₀ + β u₀ = 1 → α u₁ + β u₁ = 1 →
        β u₀ ≤ 0 → 1 ≤ β u₁ → ¬(u₀ = a ∧ u₁ = c) →
        a ∈ openSegment ℝ u₀ u₁ ∨ c ∈ openSegment ℝ u₀ u₁ := by
      intro u₀ u₁ hsum0 hsum1 hβ0_le hβ1_ge h_not_ac
      have hden_pos : 0 < β u₁ - β u₀ := by linarith
      have h_strict : β u₀ < 0 ∨ 1 < β u₁ := by
        by_contra h_eqs
        push_neg at h_eqs
        have hβ0_eq : β u₀ = 0 := le_antisymm hβ0_le h_eqs.1
        have hβ1_eq : β u₁ = 1 := le_antisymm h_eqs.2 hβ1_ge
        have hα0_eq : α u₀ = 1 := by linarith
        have hα1_eq : α u₁ = 0 := by linarith
        have hu0_a : u₀ = a := by
          rw [← hRecon u₀, hα0_eq, hβ0_eq]
          simp
        have hu1_c : u₁ = c := by
          rw [← hRecon u₁, hα1_eq, hβ1_eq]
          simp
        exact h_not_ac ⟨hu0_a, hu1_c⟩
      rcases h_strict with hβ0_neg | hβ1_gt1
      · left
        rw [openSegment_eq_image ℝ u₀ u₁]
        let t_a : ℝ := -β u₀ / (β u₁ - β u₀)
        have ht_pos : 0 < t_a := div_pos (by linarith) hden_pos
        have ht_lt1 : t_a < 1 := (div_lt_one hden_pos).mpr (by linarith)
        refine ⟨t_a, ⟨ht_pos, ht_lt1⟩, ?_⟩
        let w_a : ℝ × ℝ := (1 - t_a) • u₀ + t_a • u₁
        have hβ_wa : β w_a = 0 := by
          calc β w_a
              = β u₀ + t_a * (β u₁ - β u₀) := by dsimp only [w_a]; rw [hβ_aff]; ring
            _ = β u₀ + (-β u₀ / (β u₁ - β u₀)) * (β u₁ - β u₀) := rfl
            _ = 0 := by rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)]; ring
        have hα_wa : α w_a = 1 := by
          have hsum_wa : α w_a + β w_a = 1 := by
            dsimp only [w_a]
            rw [hα_aff, hβ_aff]
            linear_combination (1 - t_a) * hsum0 + t_a * hsum1
          linarith
        calc w_a = (1 - α w_a - β w_a) • b + α w_a • a + β w_a • c := (hRecon w_a).symm
          _ = a := by rw [hα_wa, hβ_wa]; simp
      · right
        rw [openSegment_eq_image ℝ u₀ u₁]
        let t_c : ℝ := (1 - β u₀) / (β u₁ - β u₀)
        have ht_pos : 0 < t_c := div_pos (by linarith) hden_pos
        have ht_lt1 : t_c < 1 := (div_lt_one hden_pos).mpr (by linarith)
        refine ⟨t_c, ⟨ht_pos, ht_lt1⟩, ?_⟩
        let w_c : ℝ × ℝ := (1 - t_c) • u₀ + t_c • u₁
        have hβ_wc : β w_c = 1 := by
          calc β w_c
              = β u₀ + t_c * (β u₁ - β u₀) := by dsimp only [w_c]; rw [hβ_aff]; ring
            _ = β u₀ + ((1 - β u₀) / (β u₁ - β u₀)) * (β u₁ - β u₀) := rfl
            _ = 1 := by rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)]; ring
        have hα_wc : α w_c = 0 := by
          have hsum_wc : α w_c + β w_c = 1 := by
            dsimp only [w_c]
            rw [hα_aff, hβ_aff]
            linear_combination (1 - t_c) * hsum0 + t_c * hsum1
          linarith
        calc w_c = (1 - α w_c - β w_c) • b + α w_c • a + β w_c • c := (hRecon w_c).symm
          _ = c := by rw [hα_wc, hβ_wc]; simp
    have hAvoid : ∀ p : ℝ × ℝ, 0 < α p → 0 < β p → α p + β p ≤ 1 → p ∉ polyEdgeSet2D Q₀ := by
      intro p hp_α hp_β hp_sum hp_edge
      rcases hEdgeDecomp p hp_edge with hp_bc | hp_ab | ⟨k, hk, hk1, hk_ge1, hk_leM, hp_ek⟩
      · have h0z := ((hSegBC p).mp hp_bc).1
        linarith
      · have h0z := ((hSegAB p).mp hp_ab).1
        linarith
      · obtain ⟨h_not_ac, h_not_ca, ha_not_open, hc_not_open, hDisj_bc, hDisj_ab⟩ :=
          hNonCornerEdge k hk hk1 hk_ge1 hk_leM
        let p₀ := Q₀[k]'hk
        let p₁ := Q₀[k + 1]'hk1
        have hp0_ac : p₀ ∈ triHull2D (a, b, c) → p₀ = a ∨ p₀ = c := hHullVertAC k hk hk_ge1
        have hp1_ac : p₁ ∈ triHull2D (a, b, c) → p₁ = a ∨ p₁ = c := hHullVertAC (k + 1) hk1 (by omega)
        have hp_hull : p ∈ triHull2D (a, b, c) :=
          (hHull p).mpr ⟨le_of_lt hp_α, le_of_lt hp_β, hp_sum⟩
        have hp_ne_a : p ≠ a := by
          rintro rfl; rw [hβ_a] at hp_β; linarith
        have hp_ne_c : p ≠ c := by
          rintro rfl; rw [hα_c] at hp_α; linarith
        have hp_ne_p0 : p ≠ p₀ := by
          rintro rfl
          rcases hp0_ac hp_hull with h_a | h_c
          · exact hp_ne_a h_a
          · exact hp_ne_c h_c
        have hp_ne_p1 : p ≠ p₁ := by
          rintro rfl
          rcases hp1_ac hp_hull with h_a | h_c
          · exact hp_ne_a h_a
          · exact hp_ne_c h_c
        rw [← insert_endpoints_openSegment ℝ p₀ p₁] at hp_ek
        have hp_open : p ∈ openSegment ℝ p₀ p₁ := by
          rcases hp_ek with rfl | rfl | h_in
          · exact False.elim (hp_ne_p0 rfl)
          · exact False.elim (hp_ne_p1 rfl)
          · exact h_in
        by_cases hsum0_lt : α p₀ + β p₀ < 1
        · have hp0_not_hull : p₀ ∉ triHull2D (a, b, c) := by
            intro h_in
            rcases hp0_ac h_in with h_a | h_c
            · rw [h_a, hα_a, hβ_a] at hsum0_lt; norm_num at hsum0_lt
            · rw [h_c, hα_c, hβ_c] at hsum0_lt; norm_num at hsum0_lt
          have hneg0 : α p₀ < 0 ∨ β p₀ < 0 := by
            rw [hHull] at hp0_not_hull
            by_contra h_nonneg
            push_neg at h_nonneg
            exact hp0_not_hull ⟨h_nonneg.1, h_nonneg.2, le_of_lt hsum0_lt⟩
          obtain ⟨z_star, hz_open, hz_side⟩ :=
            hSectorExit p₀ p₁ p hp_open hp_α hp_β hp_sum hsum0_lt hneg0
          rcases hz_side with hz_ab | hz_bc
          · exact Set.disjoint_left.mp hDisj_ab hz_open hz_ab
          · exact Set.disjoint_left.mp hDisj_bc hz_open hz_bc
        · by_cases hsum1_lt : α p₁ + β p₁ < 1
          · have hp1_not_hull : p₁ ∉ triHull2D (a, b, c) := by
              intro h_in
              rcases hp1_ac h_in with h_a | h_c
              · rw [h_a, hα_a, hβ_a] at hsum1_lt; norm_num at hsum1_lt
              · rw [h_c, hα_c, hβ_c] at hsum1_lt; norm_num at hsum1_lt
            have hneg1 : α p₁ < 0 ∨ β p₁ < 0 := by
              rw [hHull] at hp1_not_hull
              by_contra h_nonneg
              push_neg at h_nonneg
              exact hp1_not_hull ⟨h_nonneg.1, h_nonneg.2, le_of_lt hsum1_lt⟩
            have hp_open_sym : p ∈ openSegment ℝ p₁ p₀ := by
              rwa [openSegment_symm ℝ p₁ p₀]
            obtain ⟨z_star, hz_open, hz_side⟩ :=
              hSectorExit p₁ p₀ p hp_open_sym hp_α hp_β hp_sum hsum1_lt hneg1
            rw [openSegment_symm ℝ p₁ p₀] at hz_open
            rcases hz_side with hz_ab | hz_bc
            · exact Set.disjoint_left.mp hDisj_ab hz_open hz_ab
            · exact Set.disjoint_left.mp hDisj_bc hz_open hz_bc
          · 
            have hsum0_ge : 1 ≤ α p₀ + β p₀ := not_lt.mp hsum0_lt
            have hsum1_ge : 1 ≤ α p₁ + β p₁ := not_lt.mp hsum1_lt
            have hp_img := hp_open
            rw [openSegment_eq_image ℝ p₀ p₁] at hp_img
            rcases hp_img with ⟨s, ⟨hs0, hs1⟩, hps⟩
            have h_aff_sum : α p + β p = (1 - s) * (α p₀ + β p₀) + s * (α p₁ + β p₁) := by
              rw [← hps, hα_aff, hβ_aff]; ring
            have h_aff_β : β p = (1 - s) * β p₀ + s * β p₁ := by
              rw [← hps, hβ_aff]
            have hsum0_eq : α p₀ + β p₀ = 1 := by nlinarith
            have hsum1_eq : α p₁ + β p₁ = 1 := by nlinarith
            have hp_sum_eq : α p + β p = 1 := by nlinarith
            have hp_β_lt1 : β p < 1 := by linarith
            have hβ0_out : β p₀ ≤ 0 ∨ 1 ≤ β p₀ := by
              by_contra h_in
              push_neg at h_in
              have hp0_hull : p₀ ∈ triHull2D (a, b, c) :=
                (hHull p₀).mpr ⟨by linarith, le_of_lt h_in.1, le_of_eq hsum0_eq⟩
              rcases hp0_ac hp0_hull with h_a | h_c
              · rw [h_a, hβ_a] at h_in; linarith
              · rw [h_c, hβ_c] at h_in; linarith
            have hβ1_out : β p₁ ≤ 0 ∨ 1 ≤ β p₁ := by
              by_contra h_in
              push_neg at h_in
              have hp1_hull : p₁ ∈ triHull2D (a, b, c) :=
                (hHull p₁).mpr ⟨by linarith, le_of_lt h_in.1, le_of_eq hsum1_eq⟩
              rcases hp1_ac hp1_hull with h_a | h_c
              · rw [h_a, hβ_a] at h_in; linarith
              · rw [h_c, hβ_c] at h_in; linarith
            rcases hβ0_out with hβ0_le | hβ0_ge <;> rcases hβ1_out with hβ1_le | hβ1_ge
            · nlinarith
            · rcases hOneWayStraddle p₀ p₁ hsum0_eq hsum1_eq hβ0_le hβ1_ge h_not_ac with ha_in | hc_in
              · exact ha_not_open ha_in
              · exact hc_not_open hc_in
            · have h_not_p1_ac : ¬(p₁ = a ∧ p₀ = c) := fun ⟨h1a, h0c⟩ => h_not_ca ⟨h0c, h1a⟩
              rcases hOneWayStraddle p₁ p₀ hsum1_eq hsum0_eq hβ1_le hβ0_ge h_not_p1_ac with ha_in | hc_in
              · rw [openSegment_symm ℝ p₁ p₀] at ha_in
                exact ha_not_open ha_in
              · rw [openSegment_symm ℝ p₁ p₀] at hc_in
                exact hc_not_open hc_in
            · nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro p hp_ac
      obtain ⟨h1p, h2p, h3p⟩ := (hOpenAC p).mp hp_ac
      exact hAvoid p h1p h2p (le_of_eq h3p)
    · rw [Set.disjoint_left]
      intro p hp_tri
      obtain ⟨h1p, h2p, h3p⟩ := (hTriInt p).mp hp_tri
      exact hAvoid p h1p h2p (le_of_lt h3p)
    · intro p hp_ac r hr
      obtain ⟨h1p, h2p, h3p⟩ := (hOpenAC p).mp hp_ac
      obtain ⟨t, ⟨ht0, ht1⟩, hball⟩ := hRayBall p b r hr
      refine ⟨(1 - t) • p + t • b, hball, ?_⟩
      rw [hTriInt, hα_aff, hβ_aff, hα_b, hβ_b]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · let m : ℝ × ℝ := (1 - (1 / 2 : ℝ)) • c + (1 / 2 : ℝ) • a
      have hm_α : α m = 1 / 2 := by
        dsimp only [m]; rw [hα_aff, hα_c, hα_a]; ring
      have hm_β : β m = 1 / 2 := by
        dsimp only [m]; rw [hβ_aff, hβ_c, hβ_a]; ring
      have hm_ac : m ∈ openSegment ℝ a c :=
        (hOpenAC m).mpr ⟨by linarith, by linarith, by linarith⟩
      refine ⟨m, hm_ac, ?_⟩
      intro r hr
      obtain ⟨t, ⟨ht0, _⟩, hball⟩ := hRayBall m ((2 : ℝ) • m - b) r hr
      let p_out : ℝ × ℝ := (1 - t) • m + t • ((2 : ℝ) • m - b)
      refine ⟨p_out, hball, ?_⟩
      have hp_eq : p_out = (1 - (-t)) • m + (-t) • b := by
        dsimp only [p_out]; ext <;> simp <;> ring
      rw [hHull]
      rintro ⟨_, _, hsum_le⟩
      rw [hp_eq, hα_aff, hβ_aff, hα_b, hβ_b, hm_α, hm_β] at hsum_le
      linarith


theorem lex_head_ear_and_sweep_subpolys (Q₀ : List (ℝ × ℝ))
    (hLen4 : 4 ≤ Q₀.length)
    (h0 : 0 < Q₀.length) (h1 : 1 < Q₀.length) (hlast : Q₀.length - 1 < Q₀.length)
    (hLex : ∀ j : Fin Q₀.length, j.val ≠ 0 → LexLt2D (Q₀[j.val]'j.isLt) (Q₀[0]'h0)) :
    let M := Q₀.length
    let b := Q₀[0]'h0
    let c := Q₀[1]'h1
    let a := Q₀[M - 1]'hlast
    ((let Q' := rotList2D Q₀ (M - 1)
      let Q₁ := chordPolyLeft Q' 2
      let Q₂ := chordPolyRight Q' 2
      Q₁ = [a, b, c] ∧
      polyEdgeSet2D [a, b, c] = triEdges2D (a, b, c) ∧
      b ∈ polyEdgeSet2D Q₁ ∧
      (∀ p ∈ Q₂, LexLt2D p b) ∧
      ∀ (h0' : 0 < Q'.length) (h2' : 2 < Q'.length),
        Q'[0]'h0' = a ∧ Q'[2]'h2' = c)) ∧
    (∀ (d : ℕ) (hd : d < M), 2 ≤ d → d + 2 ≤ M →
      let q_d := Q₀[d]'hd
      let Q₁ := chordPolyLeft Q₀ d
      let Q₂ := chordPolyRight Q₀ d
      (Q₁.length = d + 1 ∧
       openSegment ℝ b c ⊆ polyEdgeSet2D Q₁ ∧
       (∀ j : Fin Q₁.length, j.val ≠ 0 → ∀ h0₁ : 0 < Q₁.length,
         LexLt2D (Q₁[j.val]'j.isLt) (Q₁[0]'h0₁)) ∧
       ∀ (h0₁ : 0 < Q₁.length) (h1₁ : 1 < Q₁.length) (hl₁ : Q₁.length - 1 < Q₁.length),
         Q₁[0]'h0₁ = b ∧ Q₁[1]'h1₁ = c ∧ Q₁[Q₁.length - 1]'hl₁ = q_d) ∧
      (Q₂.length = M - d + 1 ∧
       openSegment ℝ a b ⊆ polyEdgeSet2D Q₂ ∧
       (∀ j : Fin Q₂.length, j.val ≠ 0 → ∀ h0₂ : 0 < Q₂.length,
         LexLt2D (Q₂[j.val]'j.isLt) (Q₂[0]'h0₂)) ∧
       ∀ (h0₂ : 0 < Q₂.length) (h1₂ : 1 < Q₂.length) (hl₂ : Q₂.length - 1 < Q₂.length),
         Q₂[0]'h0₂ = b ∧ Q₂[1]'h1₂ = q_d ∧ Q₂[Q₂.length - 1]'hl₂ = a)) :=
by
  intro M b c a
  have hGetEq : ∀ (L : List (ℝ × ℝ)) (i₁ i₂ : ℕ) (h₁ : i₁ < L.length) (h₂ : i₂ < L.length),
      i₁ = i₂ → L[i₁]'h₁ = L[i₂]'h₂ := by
    intro L i₁ i₂ h₁ h₂ heq
    subst heq
    rfl
  have hLeftLen : ∀ (L : List (ℝ × ℝ)) (d : ℕ), d < L.length →
      (chordPolyLeft L d).length = d + 1 := by
    intro L d hd
    simp [chordPolyLeft]
    omega
  have hLeftGet : ∀ (L : List (ℝ × ℝ)) (d i : ℕ)
      (hi₁ : i < (chordPolyLeft L d).length) (hiL : i < L.length),
      (chordPolyLeft L d)[i]'hi₁ = L[i]'hiL := by
    intro L d i hi₁ hiL
    simp only [chordPolyLeft, List.getElem_take]
  have hRightLen : ∀ (L : List (ℝ × ℝ)) (d : ℕ), 0 < L.length →
      (chordPolyRight L d).length = L.length - d + 1 := by
    rintro (_ | ⟨x₀, xs⟩) d h0L
    · simp at h0L
    · simp [chordPolyRight]
  have hRightGet0 : ∀ (L : List (ℝ × ℝ)) (d : ℕ)
      (h0L : 0 < L.length) (h0R : 0 < (chordPolyRight L d).length),
      (chordPolyRight L d)[0]'h0R = L[0]'h0L := by
    rintro (_ | ⟨x₀, xs⟩) d h0L h0R
    · simp at h0L
    · rfl
  have hRightGetSucc : ∀ (L : List (ℝ × ℝ)) (d k : ℕ)
      (hkR : k + 1 < (chordPolyRight L d).length) (hdk : d + k < L.length),
      (chordPolyRight L d)[k + 1]'hkR = L[d + k]'hdk := by
    rintro (_ | ⟨x₀, xs⟩) d k hkR hdk
    · simp at hdk
    · dsimp only [chordPolyRight] at hkR ⊢
      rw [List.getElem_cons_succ, List.getElem_drop]
  constructor
  · intro Q' Q₁ Q₂
    have hQ'Len : Q'.length = M := by
      dsimp only [Q', rotList2D]
      simp only [List.length_append, List.length_drop, List.length_take]
      omega
    have hQ'Get0 : ∀ h0' : 0 < Q'.length, Q'[0]'h0' = a := by
      intro h0'
      have h0_drop : 0 < (Q₀.drop (M - 1)).length := by simp; omega
      have h1_eq : Q'[0]'h0' = (Q₀.drop (M - 1))[0]'h0_drop := by
        dsimp only [Q', rotList2D] at h0' ⊢
        exact List.getElem_append_left h0_drop
      rw [h1_eq, List.getElem_drop]
      exact hGetEq Q₀ _ (M - 1) _ hlast (by omega)
    have hQ'GetPos : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi' : i < Q'.length) (hi0 : i - 1 < M),
        Q'[i]'hi' = Q₀[i - 1]'hi0 := by
      intro i hi1 hi' hi0
      have h_le : (Q₀.drop (M - 1)).length ≤ i := by simp; omega
      have h_take : i - (Q₀.drop (M - 1)).length < (Q₀.take (M - 1)).length := by simp; omega
      have h1_eq : Q'[i]'hi' = (Q₀.take (M - 1))[i - (Q₀.drop (M - 1)).length]'h_take := by
        dsimp only [Q', rotList2D] at hi' ⊢
        exact List.getElem_append_right h_le
      rw [h1_eq, List.getElem_take]
      apply hGetEq Q₀ _ (i - 1) _ hi0
      simp
      omega
    have hQ₁_len : Q₁.length = 3 := hLeftLen Q' 2 (by omega)
    have hQ₁_eq : Q₁ = [a, b, c] := by
      apply List.ext_getElem
      · simpa using hQ₁_len
      · intro i hi₁ hi₂
        rw [hLeftGet Q' 2 i hi₁ (by omega)]
        rcases i with _ | _ | _ | i
        · exact hQ'Get0 (by omega)
        · exact hQ'GetPos 1 (by omega) (by omega) h0
        · exact hQ'GetPos 2 (by omega) (by omega) h1
        · simp at hi₂; omega
    have hTriEdges : polyEdgeSet2D [a, b, c] = triEdges2D (a, b, c) := by
      ext x
      simp only [polyEdgeSet2D, triEdges2D, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨⟨i, hi⟩, hx⟩
        rcases i with _ | _ | _ | i
        · simp at hx; exact Or.inl (Or.inl hx)
        · simp at hx; exact Or.inl (Or.inr hx)
        · simp at hx; exact Or.inr hx
        · simp at hi; omega
      · rintro ((hx | hx) | hx)
        · exact ⟨⟨0, by simp⟩, by simpa using hx⟩
        · exact ⟨⟨1, by simp⟩, by simpa using hx⟩
        · exact ⟨⟨2, by simp⟩, by simpa using hx⟩
    have hb_mem : b ∈ polyEdgeSet2D Q₁ := by
      rw [hQ₁_eq, hTriEdges]
      exact Or.inl (Or.inl (right_mem_segment ℝ a b))
    have hQ₂_lex : ∀ p ∈ Q₂, LexLt2D p b := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hQ₂_len : Q₂.length = M - 1 := by
        have hlen := hRightLen Q' 2 (by omega)
        change Q₂.length = Q'.length - 2 + 1 at hlen
        omega
      rcases i with _ | k
      · rw [hRightGet0 Q' 2 (by omega) hi, hQ'Get0 (by omega)]
        exact hLex ⟨M - 1, hlast⟩ (show M - 1 ≠ 0 by omega)
      · have h2k : 2 + k < Q'.length := by omega
        have hk1 : 2 + k - 1 < M := by omega
        rw [hRightGetSucc Q' 2 k hi h2k, hQ'GetPos (2 + k) (by omega) h2k hk1]
        exact hLex ⟨2 + k - 1, hk1⟩ (show 2 + k - 1 ≠ 0 by omega)
    exact ⟨hQ₁_eq, hTriEdges, hb_mem, hQ₂_lex,
      fun h0' h2' => ⟨hQ'Get0 h0', hQ'GetPos 2 (by omega) h2' h1⟩⟩
  · intro d hd hd2 hdM q_d Q₁ Q₂
    have hLen₁ : Q₁.length = d + 1 := hLeftLen Q₀ d hd
    have h0₁_aux : 0 < Q₁.length := by omega
    have h1₁_aux : 1 < Q₁.length := by omega
    have hSubBC : openSegment ℝ b c ⊆ polyEdgeSet2D Q₁ := by
      unfold polyEdgeSet2D
      apply Set.subset_iUnion_of_subset ⟨0, h0₁_aux⟩
      dsimp only
      have he0 : Q₁[0]'h0₁_aux = b := hLeftGet Q₀ d 0 h0₁_aux h0
      have he1 : Q₁[(0 + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h0₁_aux)) = c := by
        rw [hGetEq Q₁ _ 1 _ h1₁_aux (Nat.mod_eq_of_lt h1₁_aux)]
        exact hLeftGet Q₀ d 1 h1₁_aux h1
      rw [he0, he1]
      exact openSegment_subset_segment ℝ b c
    have hLex₁ : ∀ j : Fin Q₁.length, j.val ≠ 0 → ∀ h0₁ : 0 < Q₁.length,
        LexLt2D (Q₁[j.val]'j.isLt) (Q₁[0]'h0₁) := by
      intro j hj h0₁
      have hjM : j.val < M := by omega
      rw [hLeftGet Q₀ d j.val j.isLt hjM, hLeftGet Q₀ d 0 h0₁ h0]
      exact hLex ⟨j.val, hjM⟩ hj
    have hEnds₁ : ∀ (h0₁ : 0 < Q₁.length) (h1₁ : 1 < Q₁.length) (hl₁ : Q₁.length - 1 < Q₁.length),
        Q₁[0]'h0₁ = b ∧ Q₁[1]'h1₁ = c ∧ Q₁[Q₁.length - 1]'hl₁ = q_d := by
      intro h0₁ h1₁ hl₁
      refine ⟨hLeftGet Q₀ d 0 h0₁ h0, hLeftGet Q₀ d 1 h1₁ h1, ?_⟩
      have hlM : Q₁.length - 1 < M := by omega
      rw [hLeftGet Q₀ d (Q₁.length - 1) hl₁ hlM]
      exact hGetEq Q₀ (Q₁.length - 1) d hlM hd (by omega)
    have hLen₂ : Q₂.length = M - d + 1 := hRightLen Q₀ d h0
    have h0₂_aux : 0 < Q₂.length := by omega
    have hl₂_aux : Q₂.length - 1 < Q₂.length := by omega
    have hQ₂Last : ∀ hl₂ : Q₂.length - 1 < Q₂.length, Q₂[Q₂.length - 1]'hl₂ = a := by
      intro hl₂
      let k_last := M - d - 1
      have hk_lt : k_last + 1 < Q₂.length := by omega
      have hdk_lt : d + k_last < M := by omega
      rw [hGetEq Q₂ (Q₂.length - 1) (k_last + 1) hl₂ hk_lt (by omega)]
      rw [hRightGetSucc Q₀ d k_last hk_lt hdk_lt]
      exact hGetEq Q₀ (d + k_last) (M - 1) hdk_lt hlast (by omega)
    have hSubAB : openSegment ℝ a b ⊆ polyEdgeSet2D Q₂ := by
      unfold polyEdgeSet2D
      apply Set.subset_iUnion_of_subset ⟨Q₂.length - 1, hl₂_aux⟩
      dsimp only
      have he0 : Q₂[Q₂.length - 1]'hl₂_aux = a := hQ₂Last hl₂_aux
      have hmod0 : (Q₂.length - 1 + 1) % Q₂.length = 0 := by
        have hsub : Q₂.length - 1 + 1 = Q₂.length := by omega
        rw [hsub, Nat.mod_self]
      have he1 : Q₂[(Q₂.length - 1 + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hl₂_aux)) = b := by
        rw [hGetEq Q₂ _ 0 _ h0₂_aux hmod0]
        exact hRightGet0 Q₀ d h0 h0₂_aux
      rw [he0, he1]
      exact openSegment_subset_segment ℝ a b
    have hLex₂ : ∀ j : Fin Q₂.length, j.val ≠ 0 → ∀ h0₂ : 0 < Q₂.length,
        LexLt2D (Q₂[j.val]'j.isLt) (Q₂[0]'h0₂) := by
      rintro ⟨j_val, hj_lt⟩ hj_ne h0₂
      rw [hRightGet0 Q₀ d h0 h0₂]
      rcases j_val with _ | k
      · exact False.elim (hj_ne rfl)
      · have hdk : d + k < M := by omega
        rw [hRightGetSucc Q₀ d k hj_lt hdk]
        exact hLex ⟨d + k, hdk⟩ (show d + k ≠ 0 by omega)
    have hEnds₂ : ∀ (h0₂ : 0 < Q₂.length) (h1₂ : 1 < Q₂.length) (hl₂ : Q₂.length - 1 < Q₂.length),
        Q₂[0]'h0₂ = b ∧ Q₂[1]'h1₂ = q_d ∧ Q₂[Q₂.length - 1]'hl₂ = a := by
      intro h0₂ h1₂ hl₂
      refine ⟨hRightGet0 Q₀ d h0 h0₂, ?_, hQ₂Last hl₂⟩
      have hd0 : d + 0 < M := by omega
      have h01_lt : 0 + 1 < Q₂.length := by omega
      rw [hGetEq Q₂ 1 (0 + 1) h1₂ h01_lt rfl, hRightGetSucc Q₀ d 0 h01_lt hd0]
      exact hGetEq Q₀ (d + 0) d hd0 hd (by omega)
    exact ⟨⟨hLen₁, hSubBC, hLex₁, hEnds₁⟩, ⟨hLen₂, hSubAB, hLex₂, hEnds₂⟩⟩


theorem meisters_rotated_head_chord_split (hWind : WindingEngineSpec) (Q : List (ℝ × ℝ))
    (hSimple : IsSimplePoly2D Q) (hLen4 : 4 ≤ Q.length) :
    ∃ (u d : ℕ) (ε : ℤ),
      u < Q.length ∧ 2 ≤ d ∧ d + 2 ≤ Q.length ∧ (ε = 1 ∨ ε = -1) ∧
      (let Q' := rotList2D Q u
       let Q₁ := chordPolyLeft Q' d
       let Q₂ := chordPolyRight Q' d
       IsSimplePoly2D Q' ∧ IsSimplePoly2D Q₁ ∧ IsSimplePoly2D Q₂ ∧
       ∀ (h0 : 0 < Q'.length) (hd : d < Q'.length),
         let q₀ := Q'[0]'h0
         let q_d := Q'[d]'hd
         Disjoint (openSegment ℝ q₀ q_d) (polyEdgeSet2D Q') ∧
         (∀ p ∈ openSegment ℝ q₀ q_d, wRay Q' p = ε) ∧
         (∃ x₁ ∉ polyEdgeSet2D Q₁, wRay Q₁ x₁ = ε) ∧
         (∃ x₂ ∉ polyEdgeSet2D Q₂, wRay Q₂ x₂ = ε) ∧
         (∀ z ∈ polyEdgeSet2D Q₁ \ segment ℝ q₀ q_d, z ∉ polyEdgeSet2D Q₂ ∧ wRay Q₂ z = 0) ∧
         (∀ z ∈ polyEdgeSet2D Q₂ \ segment ℝ q₀ q_d, z ∉ polyEdgeSet2D Q₁ ∧ wRay Q₁ z = 0)) :=
by
  obtain ⟨hBallConst, hRotProps, hHeadSplit⟩ := simple_poly_rot_and_head_chord_split hWind
  obtain ⟨hLexMax, hLexWRayZero, hSector⟩ := lex_max_corner_and_sector_winding hWind
  obtain ⟨u₀, hu₀, hLex₀⟩ := hLexMax Q hSimple
  let Q₀ := rotList2D Q u₀
  obtain ⟨hQ₀_len, _, hQ₀_comp, hRotSimp₀⟩ := hRotProps Q u₀ hu₀
  change Q₀.length = Q.length at hQ₀_len
  obtain ⟨hSimple₀, _, _⟩ := hRotSimp₀ hSimple
  have hLen4₀ : 4 ≤ Q₀.length := by omega
  have h0₀ : 0 < Q₀.length := by omega
  have h1₀ : 1 < Q₀.length := by omega
  have hlast₀ : Q₀.length - 1 < Q₀.length := by omega
  let b := Q₀[0]'h0₀
  let c := Q₀[1]'h1₀
  let a := Q₀[Q₀.length - 1]'hlast₀
  have hLex₀' : ∀ j : Fin Q₀.length, j.val ≠ 0 → LexLt2D (Q₀[j.val]'j.isLt) b :=
    fun j hj => hLex₀ j hj h0₀
  obtain ⟨hNonCol, ε, δ₀, hε, hDetPos, hδ₀, hBall₀, x_in, _, hx_in_tri, _, hx_in_w⟩ :=
    hSector Q₀ hSimple₀ h0₀ h1₀ hlast₀ hLex₀'
  obtain ⟨hTriPre, hb_not_ac, hAlt⟩ :=
    corner_triangle_chord_alternatives Q₀ hSimple₀ hLen4₀ h0₀ h1₀ hlast₀ hNonCol
  have hSubpolys := lex_head_ear_and_sweep_subpolys Q₀ hLen4₀ h0₀ h1₀ hlast₀ hLex₀'
  dsimp only at hSubpolys
  obtain ⟨hEarIdx, hSweepIdx⟩ := hSubpolys
  rcases hAlt with
    ⟨hDisjAC, hDisjTri, hNudgeIn, m_ac, hm_ac, hNudgeOut⟩ |
    ⟨d, hd₀, hd2, hdM, hDisjBQd, hSubTri, hNearB, ⟨α_s, β_s, hα_pos, hβ_pos, hDet₁, hDet₂⟩, hRays⟩
  · let u := (u₀ + (Q₀.length - 1)) % Q.length
    have hu : u < Q.length := Nat.mod_lt _ (by omega)
    have hlastQ : Q₀.length - 1 < Q.length := by omega
    have hQ'_eq : rotList2D Q u = rotList2D Q₀ (Q₀.length - 1) :=
      (hQ₀_comp (Q₀.length - 1) hlastQ).symm
    let Q' := rotList2D Q u
    let Q₁ := chordPolyLeft Q' 2
    let Q₂ := chordPolyRight Q' 2
    obtain ⟨hQ'₀_len, _, _, hRotSimp'⟩ := hRotProps Q₀ (Q₀.length - 1) hlast₀
    obtain ⟨hSimp'₀, hEdges'₀, hWRay'₀⟩ := hRotSimp' hSimple₀
    have hQ'_len : Q'.length = Q₀.length := by
      change (rotList2D Q u).length = Q₀.length
      rw [hQ'_eq]
      exact hQ'₀_len
    have hSimp' : IsSimplePoly2D Q' := by
      change IsSimplePoly2D (rotList2D Q u)
      rw [hQ'_eq]
      exact hSimp'₀
    have hEdges' : polyEdgeSet2D Q' = polyEdgeSet2D Q₀ := by
      change polyEdgeSet2D (rotList2D Q u) = polyEdgeSet2D Q₀
      rw [hQ'_eq]
      exact hEdges'₀
    have hWRay' : ∀ x : ℝ × ℝ, wRay Q' x = wRay Q₀ x := by
      intro x
      change wRay (rotList2D Q u) x = wRay Q₀ x
      rw [hQ'_eq]
      exact hWRay'₀ x
    rw [← hQ'_eq] at hEarIdx
    obtain ⟨hQ₁_abc, hEdgesABC, hb_mem_Q₁, hQ₂_lex, hQ'_ends⟩ := hEarIdx
    change Q₁ = [a, b, c] at hQ₁_abc
    change polyEdgeSet2D [a, b, c] = triEdges2D (a, b, c) at hEdgesABC
    have h0_f : 0 < Q'.length := by omega
    have h2_f : 2 < Q'.length := by omega
    obtain ⟨hq₀_f, hq2_f⟩ := hQ'_ends h0_f h2_f
    have hDisjAC' : Disjoint (openSegment ℝ (Q'[0]'h0_f) (Q'[2]'h2_f)) (polyEdgeSet2D Q') := by
      rw [hq₀_f, hq2_f, hEdges']
      exact hDisjAC
    obtain ⟨hSimp₁, hSimp₂, hUnion, hWRayAdd, hDisjA₁, hDisjA₂, hPreA₁, hPreA₂⟩ :=
      hHeadSplit Q' 2 (by omega) (by omega) hSimp' h0_f h2_f hDisjAC'
    rw [hq₀_f, hq2_f] at hUnion hDisjA₁ hDisjA₂ hPreA₁ hPreA₂
    obtain ⟨hTriOutW, hTriInW, _⟩ := hWind.2.2.2.2.1 a b c ε hε hDetPos
    have hWRayTriInt : ∀ y ∈ triInt2D (a, b, c), wRay Q' y = ε := by
      intro y hy
      rw [hWRay' y]
      exact (hWind.2.2.1 Q₀ (by omega) (triInt2D (a, b, c)) hTriPre hDisjTri
        y hy x_in hx_in_tri).trans hx_in_w
    have hWRayOpenAC : ∀ p ∈ openSegment ℝ a c, wRay Q' p = ε := by
      intro p hp
      have hp_not : p ∉ polyEdgeSet2D Q' := by
        rw [hEdges']
        exact Set.disjoint_left.mp hDisjAC hp
      obtain ⟨r, hr, _, hBallP⟩ := hBallConst Q' (by omega) p hp_not
      obtain ⟨p_in, hp_in_ball, hp_in_tri⟩ := hNudgeIn p hp r hr
      exact (hBallP p_in hp_in_ball).symm.trans (hWRayTriInt p_in hp_in_tri)
    refine ⟨u, 2, ε, hu, by omega, hLen4, hε, ?_⟩
    dsimp only
    refine ⟨hSimp', hSimp₁, hSimp₂, ?_⟩
    intro h0 hd
    obtain ⟨hq₀, hqd⟩ := hQ'_ends h0 hd
    rw [hq₀, hqd]
    refine ⟨?_, hWRayOpenAC, ?_, ?_, ?_, ?_⟩
    · rw [hEdges']
      exact hDisjAC
    · refine ⟨x_in, ?_, ?_⟩
      · change x_in ∉ polyEdgeSet2D Q₁
        rw [hQ₁_abc, hEdgesABC]
        exact hx_in_tri.2
      · change wRay Q₁ x_in = ε
        rw [hQ₁_abc]
        exact hTriInW x_in hx_in_tri
    · have hm_not : m_ac ∉ polyEdgeSet2D Q' := by
        rw [hEdges']
        exact Set.disjoint_left.mp hDisjAC hm_ac
      obtain ⟨r_m, hr_m, hDisjBallM, hBallM⟩ := hBallConst Q' (by omega) m_ac hm_not
      obtain ⟨p_out, hp_out_ball, hp_out_not_hull⟩ := hNudgeOut r_m hr_m
      refine ⟨p_out, ?_, ?_⟩
      · intro hp_out_Q₂
        have hp_union : p_out ∈ polyEdgeSet2D Q' ∪ segment ℝ a c := by
          rw [← hUnion]
          exact Or.inr hp_out_Q₂
        rcases hp_union with hp_Q' | hp_seg
        · exact Set.disjoint_left.mp hDisjBallM hp_out_ball hp_Q'
        · have hSegSub : segment ℝ a c ⊆ triHull2D (a, b, c) := by
            change segment ℝ a c ⊆ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
            exact segment_subset_convexHull (by simp) (by simp)
          exact hp_out_not_hull (hSegSub hp_seg)
      · have hW_Q' : wRay Q' p_out = ε :=
          (hBallM p_out hp_out_ball).trans (hWRayOpenAC m_ac hm_ac)
        have hW_Q₁ : wRay Q₁ p_out = 0 := by
          rw [hQ₁_abc]
          exact hTriOutW p_out hp_out_not_hull
        have hSum := hWRayAdd p_out
        change wRay Q' p_out = wRay Q₁ p_out + wRay Q₂ p_out at hSum
        change wRay Q₂ p_out = ε
        omega
    · intro z hz
      refine ⟨Set.disjoint_left.mp hDisjA₁ hz, ?_⟩
      have hb_A₁ : b ∈ polyEdgeSet2D Q₁ \ segment ℝ a c := ⟨hb_mem_Q₁, hb_not_ac⟩
      have hWb : wRay Q₂ b = 0 := hLexWRayZero Q₂ b hQ₂_lex
      exact (hWind.2.2.1 Q₂ hSimp₂.1 _ hPreA₁ hDisjA₁ z hz b hb_A₁).trans hWb
    · intro z hz
      have hz_not_Q₁ : z ∉ polyEdgeSet2D Q₁ := Set.disjoint_left.mp hDisjA₂ hz
      refine ⟨hz_not_Q₁, ?_⟩
      have hz_Q₀ : z ∈ polyEdgeSet2D Q₀ := by
        rw [← hEdges']
        have hz_union : z ∈ polyEdgeSet2D Q' ∪ segment ℝ a c := by
          rw [← hUnion]
          exact Or.inr hz.1
        rcases hz_union with hz_Q' | hz_seg
        · exact hz_Q'
        · exact False.elim (hz.2 hz_seg)
      have hz_not_hull : z ∉ triHull2D (a, b, c) := by
        intro hz_hull
        have hz_not_edges : z ∉ triEdges2D (a, b, c) := by
          rw [← hEdgesABC, ← hQ₁_abc]
          exact hz_not_Q₁
        have hz_int : z ∈ triInt2D (a, b, c) := ⟨hz_hull, hz_not_edges⟩
        exact Set.disjoint_left.mp hDisjTri hz_int hz_Q₀
      change wRay Q₁ z = 0
      rw [hQ₁_abc]
      exact hTriOutW z hz_not_hull
  · let q_d := Q₀[d]'hd₀
    let Q₁ := chordPolyLeft Q₀ d
    let Q₂ := chordPolyRight Q₀ d
    obtain ⟨hSimp₁, hSimp₂, _, _, hDisjA₁, hDisjA₂, hPreA₁, hPreA₂⟩ :=
      hHeadSplit Q₀ d hd2 hdM hSimple₀ h0₀ hd₀ hDisjBQd
    obtain ⟨⟨hLen₁, hSubBC, hLex₁, hEnds₁⟩, ⟨hLen₂, hSubAB, hLex₂, hEnds₂⟩⟩ :=
      hSweepIdx d hd₀ hd2 hdM
    change Q₁.length = d + 1 at hLen₁
    change Q₂.length = Q₀.length - d + 1 at hLen₂
    have h0₁ : 0 < Q₁.length := by omega
    have h1₁ : 1 < Q₁.length := by omega
    have hl₁ : Q₁.length - 1 < Q₁.length := by omega
    obtain ⟨hQ₁_0, hQ₁_1, hQ₁_l⟩ := hEnds₁ h0₁ h1₁ hl₁
    have hLex₁' : ∀ j : Fin Q₁.length, j.val ≠ 0 → LexLt2D (Q₁[j.val]'j.isLt) (Q₁[0]'h0₁) :=
      fun j hj => hLex₁ j hj h0₁
    obtain ⟨_, ε₁, δ₁, hε₁, hDetPos₁, hδ₁, hBall₁, x₁, _, _, hx₁_not_edge, hx₁_w⟩ :=
      hSector Q₁ hSimp₁ h0₁ h1₁ hl₁ hLex₁'
    rw [hQ₁_0, hQ₁_1, hQ₁_l] at hDetPos₁ hBall₁
    have hε₁_eq : ε₁ = ε := by
      rw [hDet₁] at hDetPos₁
      rcases hε₁ with rfl | rfl <;> rcases hε with rfl | rfl
      · rfl
      · exfalso; push_cast at hDetPos hDetPos₁; nlinarith
      · exfalso; push_cast at hDetPos hDetPos₁; nlinarith
      · rfl
    have h0₂ : 0 < Q₂.length := by omega
    have h1₂ : 1 < Q₂.length := by omega
    have hl₂ : Q₂.length - 1 < Q₂.length := by omega
    obtain ⟨hQ₂_0, hQ₂_1, hQ₂_l⟩ := hEnds₂ h0₂ h1₂ hl₂
    have hLex₂' : ∀ j : Fin Q₂.length, j.val ≠ 0 → LexLt2D (Q₂[j.val]'j.isLt) (Q₂[0]'h0₂) :=
      fun j hj => hLex₂ j hj h0₂
    obtain ⟨_, ε₂, δ₂, hε₂, hDetPos₂, hδ₂, hBall₂, x₂, _, _, hx₂_not_edge, hx₂_w⟩ :=
      hSector Q₂ hSimp₂ h0₂ h1₂ hl₂ hLex₂'
    rw [hQ₂_0, hQ₂_1, hQ₂_l] at hDetPos₂ hBall₂
    have hε₂_eq : ε₂ = ε := by
      rw [hDet₂] at hDetPos₂
      rcases hε₂ with rfl | rfl <;> rcases hε with rfl | rfl
      · rfl
      · exfalso; push_cast at hDetPos hDetPos₂; nlinarith
      · exfalso; push_cast at hDetPos hDetPos₂; nlinarith
      · rfl
    refine ⟨u₀, d, ε, hu₀, hd2, by omega, hε, ?_⟩
    dsimp only
    refine ⟨hSimple₀, hSimp₁, hSimp₂, ?_⟩
    intro h0 hd
    have hq₀_eq : Q₀[0]'h0 = b := rfl
    have hqd_eq : Q₀[d]'hd = q_d := rfl
    change
      Disjoint (openSegment ℝ (Q₀[0]'h0) (Q₀[d]'hd)) (polyEdgeSet2D Q₀) ∧
      (∀ p ∈ openSegment ℝ (Q₀[0]'h0) (Q₀[d]'hd), wRay Q₀ p = ε) ∧
      (∃ x₁ ∉ polyEdgeSet2D Q₁, wRay Q₁ x₁ = ε) ∧
      (∃ x₂ ∉ polyEdgeSet2D Q₂, wRay Q₂ x₂ = ε) ∧
      (∀ z ∈ polyEdgeSet2D Q₁ \ segment ℝ (Q₀[0]'h0) (Q₀[d]'hd),
        z ∉ polyEdgeSet2D Q₂ ∧ wRay Q₂ z = 0) ∧
      (∀ z ∈ polyEdgeSet2D Q₂ \ segment ℝ (Q₀[0]'h0) (Q₀[d]'hd),
        z ∉ polyEdgeSet2D Q₁ ∧ wRay Q₁ z = 0)
    rw [hq₀_eq, hqd_eq]
    refine ⟨hDisjBQd, ?_, ⟨x₁, hx₁_not_edge, hε₁_eq ▸ hx₁_w⟩, ⟨x₂, hx₂_not_edge, hε₂_eq ▸ hx₂_w⟩, ?_, ?_⟩
    · intro p hp
      obtain ⟨p₀, hp₀_ball, hp₀_seg⟩ := hNearB δ₀ hδ₀
      have hp₀_w : wRay Q₀ p₀ = ε := ((hBall₀ p₀ hp₀_ball).1 (hSubTri hp₀_seg)).2
      exact (hWind.2.2.1 Q₀ (by omega) (openSegment ℝ b q_d)
        (convex_openSegment b q_d).isPreconnected hDisjBQd p hp p₀ hp₀_seg).trans hp₀_w
    · intro z hz
      refine ⟨Set.disjoint_left.mp hDisjA₁ hz, ?_⟩
      obtain ⟨z₁, hz₁_ball, hz₁_bc, hz₁_not_chord, hz₁_not_hull⟩ := (hRays δ₂ hδ₂).1
      have hz₁_A₁ : z₁ ∈ polyEdgeSet2D Q₁ \ segment ℝ b q_d :=
        ⟨hSubBC hz₁_bc, hz₁_not_chord⟩
      have hWz₁ : wRay Q₂ z₁ = 0 := (hBall₂ z₁ hz₁_ball).2 hz₁_not_hull
      exact (hWind.2.2.1 Q₂ hSimp₂.1 _ hPreA₁ hDisjA₁ z hz z₁ hz₁_A₁).trans hWz₁
    · intro z hz
      refine ⟨Set.disjoint_left.mp hDisjA₂ hz, ?_⟩
      obtain ⟨z₂, hz₂_ball, hz₂_ab, hz₂_not_chord, hz₂_not_hull⟩ := (hRays δ₁ hδ₁).2
      have hz₂_A₂ : z₂ ∈ polyEdgeSet2D Q₂ \ segment ℝ b q_d :=
        ⟨hSubAB hz₂_ab, hz₂_not_chord⟩
      have hWz₂ : wRay Q₁ z₂ = 0 := (hBall₁ z₂ hz₂_ball).2 hz₂_not_hull
      exact (hWind.2.2.1 Q₁ hSimp₁.1 _ hPreA₂ hDisjA₂ z hz z₂ hz₂_A₂).trans hWz₂


theorem base_merge_and_rotate_poly_triangulation (hWind : WindingEngineSpec) :
    (∀ (Q : List (ℝ × ℝ)) (h3 : Q.length = 3),
      IsSimplePoly2D Q →
      ∃ ε : ℤ, PolyTriangulationData Q ε [(Q[0]'(by omega), Q[1]'(by omega), Q[2]'(by omega))]) ∧
    (∀ (Q' : List (ℝ × ℝ)) (d : ℕ) (ε : ℤ)
        (tris₁ tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      2 ≤ d → d + 2 ≤ Q'.length → (ε = 1 ∨ ε = -1) →
      let Q₁ := chordPolyLeft Q' d
      let Q₂ := chordPolyRight Q' d
      IsSimplePoly2D Q' → IsSimplePoly2D Q₁ → IsSimplePoly2D Q₂ →
      ∀ (h0 : 0 < Q'.length) (hd : d < Q'.length),
        let q₀ := Q'[0]'h0
        let q_d := Q'[d]'hd
        Disjoint (openSegment ℝ q₀ q_d) (polyEdgeSet2D Q') →
        (∀ p ∈ openSegment ℝ q₀ q_d, wRay Q' p = ε) →
        (∀ z ∈ polyEdgeSet2D Q₁ \ segment ℝ q₀ q_d, z ∉ polyEdgeSet2D Q₂ ∧ wRay Q₂ z = 0) →
        (∀ z ∈ polyEdgeSet2D Q₂ \ segment ℝ q₀ q_d, z ∉ polyEdgeSet2D Q₁ ∧ wRay Q₁ z = 0) →
        PolyTriangulationData Q₁ ε tris₁ →
        PolyTriangulationData Q₂ ε tris₂ →
        PolyTriangulationData Q' ε (tris₁ ++ tris₂) ∧
          (⋃ t ∈ tris₁, triHull2D t) ∩ (⋃ t ∈ tris₂, triHull2D t) = segment ℝ q₀ q_d) ∧
    (∀ (Q : List (ℝ × ℝ)) (u : ℕ),
      3 ≤ Q.length → u < Q.length →
      ∀ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData (rotList2D Q u) ε tris →
        PolyTriangulationData Q ε tris) :=
by
  have pillar1 :
      (∀ (Q : List (ℝ × ℝ)) (h3 : Q.length = 3),
        IsSimplePoly2D Q →
        ∃ ε : ℤ, PolyTriangulationData Q ε [(Q[0]'(by omega), Q[1]'(by omega), Q[2]'(by omega))]) ∧
      (∀ (Q : List (ℝ × ℝ)) (u : ℕ),
        3 ≤ Q.length → u < Q.length →
        ∀ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
          PolyTriangulationData (rotList2D Q u) ε tris →
          PolyTriangulationData Q ε tris) := by
    constructor
    · intro Q h3 hSimp
      let a := Q[0]'(by omega)
      let b := Q[1]'(by omega)
      let c := Q[2]'(by omega)
      change ∃ ε : ℤ, PolyTriangulationData Q ε [(a, b, c)]
      have hQ_eq : Q = [a, b, c] := by
        apply List.ext_getElem
        · simp [h3]
        · intro i h1 h2
          match i with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | n + 3 => simp at h2
      rw [hQ_eq]
      have hSimp3 : IsSimplePoly2D [a, b, c] := hQ_eq ▸ hSimp
      have hab : a ≠ b := by simpa using hSimp3.2.1 ⟨0, by simp⟩
      have hbc : b ≠ c := by simpa using hSimp3.2.1 ⟨1, by simp⟩
      have hInt0 : segment ℝ a b ∩ segment ℝ b c ⊆ {b} := by
        simpa using hSimp3.2.2.1 ⟨0, by simp⟩
      have hInt2 : segment ℝ c a ∩ segment ℝ a b ⊆ {a} := by
        simpa using hSimp3.2.2.1 ⟨2, by simp⟩
      have hΔ_ne : det2D (b - a) (c - a) ≠ 0 := by
        intro hΔ0
        have hN_pos : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
          by_contra hle
          have h1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
          have h2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
          apply hab
          ext <;> linarith
        let N := (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2
        let num := (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)
        let t := num / N
        have hN_ne : N ≠ 0 := ne_of_gt hN_pos
        have hΔ_exp : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) = 0 := hΔ0
        have hc_eq : (1 - t) • a + t • b = c := by
          ext
          · apply mul_right_cancel₀ hN_ne
            simp only [t, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            have h1 : ((1 - num / N) * a.1 + num / N * b.1) * N =
                N * a.1 + num * (b.1 - a.1) := by
              calc ((1 - num / N) * a.1 + num / N * b.1) * N
                  = (N - num / N * N) * a.1 + (num / N * N) * b.1 := by ring
                _ = (N - num) * a.1 + num * b.1 := by rw [div_mul_cancel₀ _ hN_ne]
                _ = N * a.1 + num * (b.1 - a.1) := by ring
            rw [h1]
            dsimp only [N, num]
            linear_combination (b.2 - a.2) * hΔ_exp
          · apply mul_right_cancel₀ hN_ne
            simp only [t, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            have h2 : ((1 - num / N) * a.2 + num / N * b.2) * N =
                N * a.2 + num * (b.2 - a.2) := by
              calc ((1 - num / N) * a.2 + num / N * b.2) * N
                  = (N - num / N * N) * a.2 + (num / N * N) * b.2 := by ring
                _ = (N - num) * a.2 + num * b.2 := by rw [div_mul_cancel₀ _ hN_ne]
                _ = N * a.2 + num * (b.2 - a.2) := by ring
            rw [h2]
            dsimp only [N, num]
            linear_combination -(b.1 - a.1) * hΔ_exp
        rcases lt_trichotomy t 0 with ht_neg | ht_zero | ht_pos
        · let u := 1 / (1 - t)
          have hu0 : 0 ≤ u := div_nonneg zero_le_one (by linarith)
          have hu1 : u ≤ 1 := by
            dsimp [u]
            rw [div_le_one (by linarith)]
            linarith
          have ha_bc : a ∈ segment ℝ b c := by
            rw [segment_eq_image]
            refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
            rw [← hc_eq]
            have h1t : 1 - t ≠ 0 := by linarith
            ext <;> dsimp [u] <;> field_simp [h1t] <;> ring
          exact hab (hInt0 ⟨left_mem_segment ℝ a b, ha_bc⟩)
        · rw [ht_zero] at hc_eq
          simp only [sub_zero, one_smul, zero_smul, add_zero] at hc_eq
          have ha_bc : a ∈ segment ℝ b c := by
            rw [← hc_eq]
            exact right_mem_segment ℝ b a
          exact hab (hInt0 ⟨left_mem_segment ℝ a b, ha_bc⟩)
        · by_cases ht1 : t ≤ 1
          · have hc_ab : c ∈ segment ℝ a b := by
              rw [segment_eq_image]
              exact ⟨t, ⟨le_of_lt ht_pos, ht1⟩, hc_eq⟩
            exact hbc (hInt0 ⟨hc_ab, right_mem_segment ℝ b c⟩).symm
          · let s := 1 - 1 / t
            have hs0 : 0 ≤ s := by
              dsimp [s]
              have : 1 / t ≤ 1 := by rw [div_le_one ht_pos]; linarith
              linarith
            have hs1 : s ≤ 1 := by
              dsimp [s]
              have : 0 ≤ 1 / t := by positivity
              linarith
            have hb_ca : b ∈ segment ℝ c a := by
              rw [segment_eq_image]
              refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
              rw [← hc_eq]
              have ht_ne : t ≠ 0 := ne_of_gt ht_pos
              ext <;> dsimp [s] <;> field_simp [ht_ne] <;> ring
            exact hab (hInt2 ⟨hb_ca, right_mem_segment ℝ a b⟩).symm
      let ε : ℤ := if 0 < det2D (b - a) (c - a) then 1 else -1
      have hε_cases : ε = 1 ∨ ε = -1 := by
        dsimp [ε]; split_ifs <;> simp
      have hε_det : 0 < (ε : ℝ) * det2D (b - a) (c - a) := by
        dsimp [ε]
        split_ifs with hpos
        · simpa using hpos
        · have hneg : det2D (b - a) (c - a) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hΔ_ne
          push_cast
          linarith
      have hEdges : polyEdgeSet2D [a, b, c] = triEdges2D (a, b, c) := by
        ext p
        simp only [polyEdgeSet2D, triEdges2D, Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨i, hi⟩
          fin_cases i
          · exact Or.inl (Or.inl (by simpa using hi))
          · exact Or.inl (Or.inr (by simpa using hi))
          · exact Or.inr (by simpa using hi)
        · rintro ((h0 | h1) | h2)
          · exact ⟨⟨0, by simp⟩, by simpa using h0⟩
          · exact ⟨⟨1, by simp⟩, by simpa using h1⟩
          · exact ⟨⟨2, by simp⟩, by simpa using h2⟩
      obtain ⟨hOut, hIn, hUniv⟩ := hWind.2.2.2.2.1 a b c ε hε_cases hε_det
      refine ⟨ε, hε_cases, ?_, List.pairwise_singleton _ _, ?_, ?_, hUniv⟩
      · intro t ht
        simp only [List.mem_singleton] at ht
        subst ht
        simp [hε_det]
      · simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left, hEdges]
        have ha_mem : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hb_mem : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hc_mem : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hConv : Convex ℝ (triHull2D (a, b, c)) := convex_convexHull ℝ _
        rintro p ((hp0 | hp1) | hp2)
        · exact hConv.segment_subset ha_mem hb_mem hp0
        · exact hConv.segment_subset hb_mem hc_mem hp1
        · exact hConv.segment_subset hc_mem ha_mem hp2
      · intro x hx
        rw [hEdges] at hx
        simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left]
        by_cases hxH : x ∈ triHull2D (a, b, c)
        · have hw : wRay [a, b, c] x = ε := hIn x ⟨hxH, hx⟩
          rw [hw]
          exact ⟨⟨fun _ => rfl, fun _ => hxH⟩, Or.inr rfl⟩
        · have hw : wRay [a, b, c] x = 0 := hOut x hxH
          rw [hw]
          have h0_ne : (0 : ℤ) ≠ ε := by rcases hε_cases with h1 | h1 <;> omega
          exact ⟨⟨fun h => False.elim (hxH h), fun h => False.elim (h0_ne h)⟩, Or.inl rfl⟩
    · intro Q u h3 hu ε tris hPT
      let M := Q.length
      have hM0 : 0 < M := by omega
      let Q' := rotList2D Q u
      have hLen' : Q'.length = M := by
        simp [Q', rotList2D, M]
        omega
      have hGet' : ∀ (i : ℕ) (hi' : i < Q'.length),
          Q'[i]'hi' = Q[(u + i) % M]'(Nat.mod_lt _ hM0) := by
        intro i hi'
        have hiM : i < M := by omega
        dsimp only [Q', rotList2D] at hi' ⊢
        rw [List.getElem_append]
        split_ifs with hlt
        · rw [List.getElem_drop]
          have hu_i : u + i < M := by
            simp only [List.length_drop] at hlt
            omega
          have h_idx : u + i = (u + i) % M := (Nat.mod_eq_of_lt hu_i).symm
          simp only [← h_idx]
        · rw [List.getElem_take]
          have h_idx : i - (Q.drop u).length = (u + i) % M := by
            have hDrop : (Q.drop u).length = M - u := by simp [M]
            have h_sum : u + i = M + (i - (Q.drop u).length) := by omega
            have h_rem : i - (Q.drop u).length < M := by omega
            rw [h_sum, Nat.add_mod_left, Nat.mod_eq_of_lt h_rem]
          simp only [h_idx]
      let σ : Fin Q'.length ≃ Fin Q.length := {
        toFun := fun i => ⟨(u + i.val) % M, Nat.mod_lt _ hM0⟩
        invFun := fun j => ⟨(j.val + (M - u)) % M, by rw [hLen']; exact Nat.mod_lt _ hM0⟩
        left_inv := fun i => by
          ext
          dsimp only
          rw [Nat.mod_add_mod]
          have h1 : u + i.val + (M - u) = M + i.val := by omega
          have hiM : i.val < M := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hiM]
        right_inv := fun j => by
          ext
          dsimp only
          rw [Nat.add_mod_mod]
          have h1 : u + (j.val + (M - u)) = M + j.val := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
      }
      have hNextIdx : ∀ k : ℕ,
          (u + (k + 1) % Q'.length) % M = ((u + k) % M + 1) % M := by
        intro k
        rw [hLen', Nat.add_mod_mod, Nat.mod_add_mod, ← Nat.add_assoc]
      have hEnd1 : ∀ i : Fin Q'.length,
          Q'[i.val]'i.isLt = Q[(σ i).val]'(σ i).isLt := fun i => hGet' i.val i.isLt
      have hEnd2 : ∀ i : Fin Q'.length,
          Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            Q[((σ i).val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (σ i).isLt)) := by
        intro i
        rw [hGet']
        have hidx : (u + (i.val + 1) % Q'.length) % M = ((σ i).val + 1) % Q.length :=
          hNextIdx i.val
        simp only [hidx]
      have hMem : ∀ p : ℝ × ℝ, p ∈ Q' ↔ p ∈ Q := by
        intro p
        dsimp only [Q', rotList2D]
        rw [List.mem_append, or_comm, ← List.mem_append, List.take_append_drop]
      have hEdgeEq : polyEdgeSet2D Q' = polyEdgeSet2D Q := by
        ext p
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          rw [hEnd1 i, hEnd2 i] at hi
          exact ⟨σ i, hi⟩
        · rintro ⟨j, hj⟩
          refine ⟨σ.symm j, ?_⟩
          rw [hEnd1 (σ.symm j), hEnd2 (σ.symm j), σ.apply_symm_apply]
          exact hj
      have hWRayEq : ∀ x : ℝ × ℝ, wRay Q' x = wRay Q x := by
        intro x
        simp only [wRay, ← Fin.sum_univ_def]
        rw [← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hEnd1 i, hEnd2 i]
      obtain ⟨hε, hTris, hPair, hSub, hChar, hUniv⟩ := hPT
      refine ⟨hε, ?_, hPair, ?_, ?_, ?_⟩
      · intro t ht
        obtain ⟨h1, h2, h3t, h4⟩ := hTris t ht
        exact ⟨(hMem t.1).mp h1, (hMem t.2.1).mp h2, (hMem t.2.2).mp h3t, h4⟩
      · rwa [← hEdgeEq]
      · intro x hx
        rw [← hEdgeEq] at hx
        rw [← hWRayEq x]
        exact hChar x hx
      · intro hε1 x
        rw [← hWRayEq x]
        exact hUniv hε1 x
  have pillar2 :
      (∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 → IsOpen (triInt2D t)) ∧
      (∀ (P : List (ℝ × ℝ)) (x : ℝ × ℝ),
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
          (x.1 + δ, x.2 + δ ^ 2) ∉ polyEdgeSet2D P ∧
          wRay P (x.1 + δ, x.2 + δ ^ 2) = wRay P x) := by
    constructor
    · rintro ⟨a, b, c⟩ hΔ
      let Δ := det2D (b - a) (c - a)
      have hΔ_ne : Δ ≠ 0 := hΔ
      let nα : ℝ × ℝ → ℝ := fun p => (p.1 - a.1) * (c.2 - a.2) - (p.2 - a.2) * (c.1 - a.1)
      let nβ : ℝ × ℝ → ℝ := fun p => (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)
      let α : ℝ × ℝ → ℝ := fun p => nα p / Δ
      let β : ℝ × ℝ → ℝ := fun p => nβ p / Δ
      let γ : ℝ × ℝ → ℝ := fun p => 1 - α p - β p
      have hΔ_def : Δ = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := rfl
      have hRecon : ∀ p : ℝ × ℝ, γ p • a + α p • b + β p • c = p := by
        intro p
        ext
        · apply mul_right_cancel₀ hΔ_ne
          simp only [γ, α, β, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          calc ((1 - nα p / Δ - nβ p / Δ) * a.1 + nα p / Δ * b.1 + nβ p / Δ * c.1) * Δ
              = (Δ - nα p / Δ * Δ - nβ p / Δ * Δ) * a.1 + (nα p / Δ * Δ) * b.1 +
                  (nβ p / Δ * Δ) * c.1 := by ring
            _ = (Δ - nα p - nβ p) * a.1 + nα p * b.1 + nβ p * c.1 := by
                rw [div_mul_cancel₀ _ hΔ_ne, div_mul_cancel₀ _ hΔ_ne]
            _ = p.1 * Δ := by rw [hΔ_def]; dsimp only [nα, nβ]; ring
        · apply mul_right_cancel₀ hΔ_ne
          simp only [γ, α, β, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          calc ((1 - nα p / Δ - nβ p / Δ) * a.2 + nα p / Δ * b.2 + nβ p / Δ * c.2) * Δ
              = (Δ - nα p / Δ * Δ - nβ p / Δ * Δ) * a.2 + (nα p / Δ * Δ) * b.2 +
                  (nβ p / Δ * Δ) * c.2 := by ring
            _ = (Δ - nα p - nβ p) * a.2 + nα p * b.2 + nβ p * c.2 := by
                rw [div_mul_cancel₀ _ hΔ_ne, div_mul_cancel₀ _ hΔ_ne]
            _ = p.2 * Δ := by rw [hΔ_def]; dsimp only [nα, nβ]; ring
      have hUniq : ∀ (w₀ w₁ w₂ : ℝ) (p : ℝ × ℝ),
          w₀ + w₁ + w₂ = 1 → w₀ • a + w₁ • b + w₂ • c = p →
          α p = w₁ ∧ β p = w₂ ∧ γ p = w₀ := by
        intro w₀ w₁ w₂ p hw hp
        subst hp
        have hw0 : w₀ = 1 - w₁ - w₂ := by linarith
        subst hw0
        have hα_val : α ((1 - w₁ - w₂) • a + w₁ • b + w₂ • c) = w₁ := by
          dsimp only [α]
          rw [div_eq_iff hΔ_ne, hΔ_def]
          dsimp only [nα]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        have hβ_val : β ((1 - w₁ - w₂) • a + w₁ • b + w₂ • c) = w₂ := by
          dsimp only [β]
          rw [div_eq_iff hΔ_ne, hΔ_def]
          dsimp only [nβ]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        refine ⟨hα_val, hβ_val, ?_⟩
        dsimp only [γ]
        rw [hα_val, hβ_val]
      have hHullSub : triHull2D (a, b, c) ⊆ {p | 0 ≤ α p ∧ 0 ≤ β p ∧ 0 ≤ γ p} := by
        apply convexHull_min
        · intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          change 0 ≤ α p ∧ 0 ≤ β p ∧ 0 ≤ γ p
          rcases hp with hp | hp | hp <;> rw [hp]
          · obtain ⟨h1, h2, h3⟩ := hUniq 1 0 0 a (by ring) (by simp)
            rw [h1, h2, h3]; norm_num
          · obtain ⟨h1, h2, h3⟩ := hUniq 0 1 0 b (by ring) (by simp)
            rw [h1, h2, h3]; norm_num
          · obtain ⟨h1, h2, h3⟩ := hUniq 0 0 1 c (by ring) (by simp)
            rw [h1, h2, h3]; norm_num
        · rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ u v hu hv huv
          have hAffα : α (u • x + v • y) = u * α x + v * α y := by
            apply mul_right_cancel₀ hΔ_ne
            dsimp only [α]
            calc nα (u • x + v • y) / Δ * Δ = nα (u • x + v • y) := div_mul_cancel₀ _ hΔ_ne
              _ = u * nα x + v * nα y := by
                  have hv' : v = 1 - u := by linarith
                  subst hv'
                  dsimp only [nα]
                  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                  ring
              _ = u * (nα x / Δ * Δ) + v * (nα y / Δ * Δ) := by
                  rw [div_mul_cancel₀ _ hΔ_ne, div_mul_cancel₀ _ hΔ_ne]
              _ = (u * (nα x / Δ) + v * (nα y / Δ)) * Δ := by ring
          have hAffβ : β (u • x + v • y) = u * β x + v * β y := by
            apply mul_right_cancel₀ hΔ_ne
            dsimp only [β]
            calc nβ (u • x + v • y) / Δ * Δ = nβ (u • x + v • y) := div_mul_cancel₀ _ hΔ_ne
              _ = u * nβ x + v * nβ y := by
                  have hv' : v = 1 - u := by linarith
                  subst hv'
                  dsimp only [nβ]
                  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                  ring
              _ = u * (nβ x / Δ * Δ) + v * (nβ y / Δ * Δ) := by
                  rw [div_mul_cancel₀ _ hΔ_ne, div_mul_cancel₀ _ hΔ_ne]
              _ = (u * (nβ x / Δ) + v * (nβ y / Δ)) * Δ := by ring
          have hAffγ : γ (u • x + v • y) = u * γ x + v * γ y := by
            dsimp only [γ]
            rw [hAffα, hAffβ]
            calc 1 - (u * α x + v * α y) - (u * β x + v * β y)
                = (u + v) - (u * α x + v * α y) - (u * β x + v * β y) := by rw [huv]
              _ = u * (1 - α x - β x) + v * (1 - α y - β y) := by ring
          exact ⟨by rw [hAffα]; positivity, by rw [hAffβ]; positivity, by rw [hAffγ]; positivity⟩
      have hIntEq : triInt2D (a, b, c) =
          {p | 0 < α p} ∩ ({p | 0 < β p} ∩ {p | 0 < γ p}) := by
        ext p
        change (p ∈ triHull2D (a, b, c) ∧ p ∉ triEdges2D (a, b, c)) ↔
          (0 < α p ∧ 0 < β p ∧ 0 < γ p)
        constructor
        · rintro ⟨hpH, hpE⟩
          obtain ⟨hα0, hβ0, hγ0⟩ := hHullSub hpH
          refine ⟨lt_of_le_of_ne hα0 ?_, lt_of_le_of_ne hβ0 ?_, lt_of_le_of_ne hγ0 ?_⟩
          · intro h0
            apply hpE
            right
            rw [segment_eq_image]
            refine ⟨1 - β p, ⟨by dsimp [γ] at hγ0; linarith, by linarith⟩, ?_⟩
            have hp_rec := hRecon p
            rw [← h0] at hp_rec
            have hγ_eq : γ p = 1 - β p := by dsimp [γ]; linarith
            rw [hγ_eq] at hp_rec
            ext
            · have h1 := congrArg Prod.fst hp_rec
              simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1 ⊢
              linarith
            · have h2 := congrArg Prod.snd hp_rec
              simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2 ⊢
              linarith
          · intro h0
            apply hpE
            left; left
            rw [segment_eq_image]
            refine ⟨α p, ⟨hα0, by dsimp [γ] at hγ0; linarith⟩, ?_⟩
            have hp_rec := hRecon p
            rw [← h0] at hp_rec
            have hγ_eq : γ p = 1 - α p := by dsimp [γ]; linarith
            rw [hγ_eq] at hp_rec
            ext
            · have h1 := congrArg Prod.fst hp_rec
              simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1 ⊢
              linarith
            · have h2 := congrArg Prod.snd hp_rec
              simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2 ⊢
              linarith
          · intro h0
            apply hpE
            left; right
            rw [segment_eq_image]
            refine ⟨β p, ⟨hβ0, by dsimp [γ] at h0; linarith⟩, ?_⟩
            have hp_rec := hRecon p
            rw [← h0] at hp_rec
            have hα_eq : α p = 1 - β p := by dsimp [γ] at h0; linarith
            rw [hα_eq] at hp_rec
            ext
            · have h1 := congrArg Prod.fst hp_rec
              simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1 ⊢
              linarith
            · have h2 := congrArg Prod.snd hp_rec
              simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2 ⊢
              linarith
        · rintro ⟨hα, hβ, hγ⟩
          refine ⟨?_, ?_⟩
          · let s := α p + β p
            have hs_pos : 0 < s := by dsimp [s]; linarith
            have hs_ne : s ≠ 0 := ne_of_gt hs_pos
            let q := (α p / s) • b + (β p / s) • c
            have hConv : Convex ℝ (triHull2D (a, b, c)) := convex_convexHull ℝ _
            have ha_mem : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
            have hb_mem : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
            have hc_mem : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
            have hq_mem : q ∈ triHull2D (a, b, c) := by
              apply hConv.segment_subset hb_mem hc_mem
              rw [segment_eq_image]
              refine ⟨β p / s, ⟨by positivity, by rw [div_le_one hs_pos]; dsimp [s]; linarith⟩, ?_⟩
              dsimp only [q]
              have h1 : 1 - β p / s = α p / s := by
                field_simp [hs_ne]; dsimp [s]; ring
              rw [h1]
            apply hConv.segment_subset ha_mem hq_mem
            rw [segment_eq_image]
            refine ⟨s, ⟨le_of_lt hs_pos, by dsimp [s]; dsimp [γ] at hγ; linarith⟩, ?_⟩
            dsimp only
            have hp_rec := hRecon p
            have h1s : 1 - s = γ p := by dsimp [s, γ]; ring
            calc (1 - s) • a + s • q
                = γ p • a + α p • b + β p • c := by
                  rw [h1s]
                  ext <;> simp only [q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                    smul_eq_mul] <;> field_simp [hs_ne] <;> ring
              _ = p := hp_rec
          · rintro ((hp_ab | hp_bc) | hp_ca)
            · rw [segment_eq_image] at hp_ab
              rcases hp_ab with ⟨θ, _, hpt⟩
              have hpt' : (1 - θ) • a + θ • b + (0 : ℝ) • c = p := by simpa using hpt
              obtain ⟨_, hβ0, _⟩ := hUniq (1 - θ) θ 0 p (by ring) hpt'
              linarith
            · rw [segment_eq_image] at hp_bc
              rcases hp_bc with ⟨θ, _, hpt⟩
              have hpt' : (0 : ℝ) • a + (1 - θ) • b + θ • c = p := by simpa using hpt
              obtain ⟨_, _, hγ0⟩ := hUniq 0 (1 - θ) θ p (by ring) hpt'
              linarith
            · rw [segment_eq_image] at hp_ca
              rcases hp_ca with ⟨θ, _, hpt⟩
              have hpt' : θ • a + (0 : ℝ) • b + (1 - θ) • c = p := by
                rw [zero_smul, add_zero, add_comm]
                exact hpt
              obtain ⟨hα0, _, _⟩ := hUniq θ 0 (1 - θ) p (by ring) hpt'
              linarith
      rw [hIntEq]
      have hContα : Continuous α := by unfold α nα; fun_prop
      have hContβ : Continuous β := by unfold β nβ; fun_prop
      have hContγ : Continuous γ := by unfold γ; fun_prop
      exact (isOpen_lt continuous_const hContα).inter
        ((isOpen_lt continuous_const hContβ).inter (isOpen_lt continuous_const hContγ))
    · have hEdgeUp : ∀ (a b x : ℝ × ℝ), a.2 ≤ b.2 →
          ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
            (x.1 + δ, x.2 + δ ^ 2) ∉ segment ℝ a b ∧
            edgeCrossInt a b (x.1 + δ, x.2 + δ ^ 2) = edgeCrossInt a b x := by
        intro a b x hab2
        rcases eq_or_lt_of_le hab2 with hEq2 | hLt2
        · have hCrossZero : ∀ z : ℝ × ℝ, edgeCrossInt a b z = 0 := by
            intro z
            unfold edgeCrossInt
            split_ifs with h1 _ h2 <;> linarith
          by_cases hx2 : x.2 < a.2
          · refine ⟨min 1 (a.2 - x.2), lt_min zero_lt_one (by linarith), ?_⟩
            intro δ hδ0 hδ_lt
            have hδ1 : δ < 1 := lt_of_lt_of_le hδ_lt (min_le_left _ _)
            have hδ_gap : δ < a.2 - x.2 := lt_of_lt_of_le hδ_lt (min_le_right _ _)
            refine ⟨?_, by rw [hCrossZero, hCrossZero]⟩
            rw [segment_eq_image]
            rintro ⟨θ, _, hpt⟩
            have h2 := congrArg Prod.snd hpt
            dsimp at h2
            rw [← hEq2] at h2
            nlinarith
          · refine ⟨1, zero_lt_one, ?_⟩
            intro δ hδ0 _
            refine ⟨?_, by rw [hCrossZero, hCrossZero]⟩
            rw [segment_eq_image]
            rintro ⟨θ, _, hpt⟩
            have h2 := congrArg Prod.snd hpt
            dsimp at h2
            rw [← hEq2] at h2
            nlinarith [sq_pos_of_pos hδ0]
        · let dy := b.2 - a.2
          let dx := b.1 - a.1
          have hdy : 0 < dy := by dsimp [dy]; linarith
          let C : ℝ × ℝ → ℝ := fun z => (z.1 - a.1) * dy - dx * (z.2 - a.2)
          let δ_base : ℝ := min 1 (dy / (2 * (|dx| + 1)))
          have hδ_base_pos : 0 < δ_base :=
            lt_min zero_lt_one (div_pos hdy (by positivity))
          let δ_C : ℝ := if C x < 0 then min δ_base (-C x / (dy + |dx| + 1)) else δ_base
          have hδ_C_pos : 0 < δ_C := by
            dsimp [δ_C]
            split_ifs with hCx
            · exact lt_min hδ_base_pos (div_pos (by linarith) (by positivity))
            · exact hδ_base_pos
          have hδ_C_le : δ_C ≤ δ_base := by
            dsimp [δ_C]; split_ifs <;> simp
          let δ₀ : ℝ :=
            if x.2 < a.2 then min δ_C (a.2 - x.2)
            else if x.2 < b.2 then min δ_C (b.2 - x.2)
            else δ_C
          have hδ₀_pos : 0 < δ₀ := by
            dsimp [δ₀]
            split_ifs with h1 h2
            · exact lt_min hδ_C_pos (by linarith)
            · exact lt_min hδ_C_pos (by linarith)
            · exact hδ_C_pos
          have hδ₀_le_C : δ₀ ≤ δ_C := by
            dsimp [δ₀]; split_ifs <;> simp
          refine ⟨δ₀, hδ₀_pos, ?_⟩
          intro δ hδ0 hδ_lt
          let y : ℝ × ℝ := (x.1 + δ, x.2 + δ ^ 2)
          have hδ_lt_C : δ < δ_C := lt_of_lt_of_le hδ_lt hδ₀_le_C
          have hδ_lt_base : δ < δ_base := lt_of_lt_of_le hδ_lt_C hδ_C_le
          have hδ1 : δ < 1 := lt_of_lt_of_le hδ_lt_base (min_le_left _ _)
          have hδ_slope : δ < dy / (2 * (|dx| + 1)) :=
            lt_of_lt_of_le hδ_lt_base (min_le_right _ _)
          have hsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ0
          have hsq_lt : δ ^ 2 < δ := by nlinarith
          have hShift_pos : 0 < dy - δ * dx := by
            have h1 : δ * (2 * (|dx| + 1)) < dy :=
              (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|dx| + 1))).mp hδ_slope
            have h2 : δ * dx ≤ δ * |dx| := mul_le_mul_of_nonneg_left (le_abs_self dx) (le_of_lt hδ0)
            nlinarith [abs_nonneg dx]
          have hCy_eq : C y = C x + δ * (dy - δ * dx) := by
            dsimp [C, y, dy, dx]; ring
          have hC_props : C y ≠ 0 ∧ (C y < 0 ↔ C x < 0) := by
            by_cases hCx : C x < 0
            · have hEqC : δ_C = min δ_base (-C x / (dy + |dx| + 1)) := by simp [δ_C, hCx]
              have hδ_C_bound : δ < -C x / (dy + |dx| + 1) :=
                lt_of_lt_of_le (hEqC ▸ hδ_lt_C) (min_le_right _ _)
              have hMulBound : δ * (dy + |dx| + 1) < -C x :=
                (lt_div_iff₀ (by positivity : (0 : ℝ) < dy + |dx| + 1)).mp hδ_C_bound
              have hSlopeUpper : dy - δ * dx < dy + |dx| + 1 := by
                have hneg : -dx ≤ |dx| := neg_le_abs dx
                nlinarith [abs_nonneg dx]
              have hCy_neg : C y < 0 := by
                rw [hCy_eq]
                have : δ * (dy - δ * dx) < δ * (dy + |dx| + 1) :=
                  mul_lt_mul_of_pos_left hSlopeUpper hδ0
                linarith
              exact ⟨ne_of_lt hCy_neg, by simp [hCy_neg, hCx]⟩
            · have hCx_ge : 0 ≤ C x := le_of_not_gt hCx
              have hCy_pos : 0 < C y := by
                rw [hCy_eq]
                have : 0 < δ * (dy - δ * dx) := mul_pos hδ0 hShift_pos
                linarith
              exact ⟨ne_of_gt hCy_pos,
                ⟨fun h => False.elim (not_lt_of_gt hCy_pos h),
                 fun h => False.elim (hCx h)⟩⟩
          have hNotSeg : y ∉ segment ℝ a b := by
            rw [segment_eq_image]
            rintro ⟨θ, _, hpt⟩
            apply hC_props.1
            rw [← hpt]
            dsimp [C, dy, dx]
            ring
          have hHeightIff : (a.2 ≤ y.2 ∧ y.2 < b.2) ↔ (a.2 ≤ x.2 ∧ x.2 < b.2) := by
            by_cases h1 : x.2 < a.2
            · have hEq0 : δ₀ = min δ_C (a.2 - x.2) := by simp [δ₀, h1]
              have hgap : δ < a.2 - x.2 := lt_of_lt_of_le (hEq0 ▸ hδ_lt) (min_le_right _ _)
              have hy2 : y.2 < a.2 := by dsimp [y]; linarith
              exact ⟨fun h => False.elim (by linarith), fun h => False.elim (by linarith)⟩
            · have h1_ge : a.2 ≤ x.2 := le_of_not_gt h1
              by_cases h2 : x.2 < b.2
              · have hEq0 : δ₀ = min δ_C (b.2 - x.2) := by simp [δ₀, h1, h2]
                have hgap : δ < b.2 - x.2 := lt_of_lt_of_le (hEq0 ▸ hδ_lt) (min_le_right _ _)
                have hy_lo : a.2 ≤ y.2 := by dsimp [y]; linarith
                have hy_hi : y.2 < b.2 := by dsimp [y]; linarith
                exact ⟨fun _ => ⟨h1_ge, h2⟩, fun _ => ⟨hy_lo, hy_hi⟩⟩
              · have h2_ge : b.2 ≤ x.2 := le_of_not_gt h2
                have hy_hi : b.2 ≤ y.2 := by dsimp [y]; linarith
                exact ⟨fun h => False.elim (by linarith), fun h => False.elim (by linarith)⟩
          have hCross : ∀ z : ℝ × ℝ,
              edgeCrossInt a b z = if (a.2 ≤ z.2 ∧ z.2 < b.2) then (if C z < 0 then 1 else 0) else 0 := by
            intro z
            unfold edgeCrossInt
            by_cases hA : a.2 ≤ z.2 ∧ z.2 < b.2
            · have hIffC : (z.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (z.2 - a.2) ↔ C z < 0 := by
                dsimp [C, dy, dx]; constructor <;> intro h <;> linarith
              rw [if_pos hA, if_pos hA]
              simp only [hIffC]
            · have hNotB : ¬ (b.2 ≤ z.2 ∧ z.2 < a.2) := by intro hB; linarith
              rw [if_neg hA, if_neg hNotB, if_neg hA]
          refine ⟨hNotSeg, ?_⟩
          rw [hCross y, hCross x]
          by_cases hH : a.2 ≤ x.2 ∧ x.2 < b.2
          · have hHy : a.2 ≤ y.2 ∧ y.2 < b.2 := hHeightIff.mpr hH
            simp only [hH, hHy]
            by_cases hCx : C x < 0
            · simp [hCx, hC_props.2.mpr hCx]
            · have hCy : ¬ (C y < 0) := fun h => hCx (hC_props.2.mp h)
              simp [hCx, hCy]
          · have hHy : ¬ (a.2 ≤ y.2 ∧ y.2 < b.2) := fun h => hH (hHeightIff.mp h)
            simp [hH, hHy]
      have hEdgeAll : ∀ (a b x : ℝ × ℝ),
          ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
            (x.1 + δ, x.2 + δ ^ 2) ∉ segment ℝ a b ∧
            edgeCrossInt a b (x.1 + δ, x.2 + δ ^ 2) = edgeCrossInt a b x := by
        intro a b x
        rcases le_or_gt a.2 b.2 with hab | hba
        · exact hEdgeUp a b x hab
        · obtain ⟨δ₀, hδ₀, hP⟩ := hEdgeUp b a x (le_of_lt hba)
          refine ⟨δ₀, hδ₀, fun δ h1 h2 => ?_⟩
          obtain ⟨hNotSeg, hCrossEq⟩ := hP δ h1 h2
          rw [segment_symm ℝ b a] at hNotSeg
          rw [hWind.1 a b _, hWind.1 a b x] at hCrossEq
          exact ⟨hNotSeg, by omega⟩
      intro P x
      cases P with
      | nil =>
        refine ⟨1, zero_lt_one, fun δ _ _ => ⟨?_, rfl⟩⟩
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        rintro ⟨i, _⟩
        exact Fin.elim0 i
      | cons p₀ ps =>
        let P := p₀ :: ps
        have hP_pos : 0 < P.length := by simp [P]
        have hEx : ∀ i : Fin P.length,
            ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
              (x.1 + δ, x.2 + δ ^ 2) ∉
                segment ℝ (P[i.val]'i.isLt)
                  (P[(i.val + 1) % P.length]'(Nat.mod_lt _ hP_pos)) ∧
              edgeCrossInt (P[i.val]'i.isLt)
                (P[(i.val + 1) % P.length]'(Nat.mod_lt _ hP_pos))
                (x.1 + δ, x.2 + δ ^ 2) =
              edgeCrossInt (P[i.val]'i.isLt)
                (P[(i.val + 1) % P.length]'(Nat.mod_lt _ hP_pos)) x :=
          fun i => hEdgeAll _ _ x
        choose d_fn hd_pos hd_prop using hEx
        classical
        let i0 : Fin P.length := ⟨0, hP_pos⟩
        let S_d : Finset ℝ := (Finset.univ : Finset (Fin P.length)).image d_fn
        have hS_ne : S_d.Nonempty := ⟨d_fn i0,
          Finset.mem_image_of_mem d_fn (Finset.mem_univ i0)⟩
        let δ₀ := S_d.min' hS_ne
        have hδ₀_pos : 0 < δ₀ := by
          obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem S_d hS_ne)
          dsimp [δ₀]; rw [← hi₀]; exact hd_pos i₀
        refine ⟨δ₀, hδ₀_pos, fun δ hδ0 hδ_lt => ?_⟩
        have hAll : ∀ i : Fin P.length, δ < d_fn i := fun i =>
          lt_of_lt_of_le hδ_lt (Finset.min'_le S_d (d_fn i)
            (Finset.mem_image_of_mem d_fn (Finset.mem_univ i)))
        refine ⟨?_, ?_⟩
        · simp only [polyEdgeSet2D, Set.mem_iUnion]
          rintro ⟨i, hi⟩
          exact (hd_prop i δ hδ0 (hAll i)).1 hi
        · simp only [wRay, ← Fin.sum_univ_def]
          exact Finset.sum_congr rfl (fun i _ => (hd_prop i δ hδ0 (hAll i)).2)
  have pillar3 : ∀ (Q' : List (ℝ × ℝ)) (d : ℕ)
      (hd2 : 2 ≤ d) (hd2Q' : d + 2 ≤ Q'.length)
      (h0 : 0 < Q'.length) (hd : d < Q'.length),
      let q₀ := Q'[0]'h0
      let q_d := Q'[d]'hd
      let Q₁ := chordPolyLeft Q' d
      let Q₂ := chordPolyRight Q' d
      (∀ p ∈ Q₁, p ∈ Q') ∧
      (∀ p ∈ Q₂, p ∈ Q') ∧
      segment ℝ q₀ q_d ⊆ polyEdgeSet2D Q₁ ∧
      segment ℝ q₀ q_d ⊆ polyEdgeSet2D Q₂ ∧
      polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂ = polyEdgeSet2D Q' ∪ segment ℝ q₀ q_d ∧
      (∀ x : ℝ × ℝ, wRay Q' x = wRay Q₁ x + wRay Q₂ x) := by
    intro Q' d hd2 hd2Q' h0 hd
    have hChordRight_eq : ∀ (L : List (ℝ × ℝ)) (hL : 0 < L.length),
        chordPolyRight L d = (L[0]'hL) :: L.drop d := by
      rintro (_ | ⟨x₀, xs⟩) hL
      · simp at hL
      · rfl
    intro q₀ q_d Q₁ Q₂
    let M := Q'.length
    let K := M - d
    have hK2 : 2 ≤ K := by omega
    have hdK : d + K = M := by omega
    have hLen₁ : Q₁.length = d + 1 := by
      simp [Q₁, chordPolyLeft]
      omega
    have hQ₂_eq : Q₂ = q₀ :: Q'.drop d := hChordRight_eq Q' h0
    have hLen₂ : Q₂.length = K + 1 := by
      rw [hQ₂_eq, List.length_cons, List.length_drop]
    have hVert₁ : ∀ p ∈ Q₁, p ∈ Q' := fun p hp => List.mem_of_mem_take hp
    have hVert₂ : ∀ p ∈ Q₂, p ∈ Q' := by
      intro p hp
      rw [hQ₂_eq] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact List.getElem_mem h0
      · exact List.mem_of_mem_drop hp'
    have hGet₁ : ∀ (k : ℕ) (hk₁ : k < Q₁.length) (hk' : k < Q'.length),
        Q₁[k]'hk₁ = Q'[k]'hk' := by
      intro k hk₁ hk'
      dsimp only [Q₁, chordPolyLeft]
      exact List.getElem_take
    have hGet₂_zero : ∀ h0₂ : 0 < Q₂.length, Q₂[0]'h0₂ = q₀ := by
      intro h0₂
      simp [hQ₂_eq]
    have hGet₂_succ : ∀ (m : ℕ) (hm₂ : m + 1 < Q₂.length) (hdm : d + m < Q'.length),
        Q₂[m + 1]'hm₂ = Q'[d + m]'hdm := by
      intro m hm₂ hdm
      simp [hQ₂_eq, List.getElem_drop]
    have hEdge₁_lt : ∀ (k : ℕ) (hkd : k < d) (hk₁ : k < Q₁.length) (hk' : k < Q'.length),
        Q₁[k]'hk₁ = Q'[k]'hk' ∧
        Q₁[(k + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁)) =
          Q'[(k + 1) % Q'.length]'(Nat.mod_lt _ h0) := by
      intro k hkd hk₁ hk'
      refine ⟨hGet₁ k hk₁ hk', ?_⟩
      have hm₁ : (k + 1) % Q₁.length = k + 1 := Nat.mod_eq_of_lt (by omega)
      have hm' : (k + 1) % Q'.length = k + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hm₁, hm']
      exact hGet₁ (k + 1) (by omega) (by omega)
    have hEdge₁_last : ∀ hd₁ : d < Q₁.length,
        Q₁[d]'hd₁ = q_d ∧
        Q₁[(d + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hd₁)) = q₀ := by
      intro hd₁
      refine ⟨hGet₁ d hd₁ hd, ?_⟩
      have hm₁ : (d + 1) % Q₁.length = 0 := by rw [hLen₁, Nat.mod_self]
      simp only [hm₁]
      exact hGet₁ 0 (by omega) h0
    have hEdge₂_zero : ∀ h0₂ : 0 < Q₂.length,
        Q₂[0]'h0₂ = q₀ ∧
        Q₂[(0 + 1) % Q₂.length]'(Nat.mod_lt _ h0₂) = q_d := by
      intro h0₂
      refine ⟨hGet₂_zero h0₂, ?_⟩
      have hm₂ : (0 + 1) % Q₂.length = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hm₂]
      have h1 := hGet₂_succ 0 (by omega) (by omega)
      simpa [q_d] using h1
    have hEdge₂_succ : ∀ (m : ℕ) (hmK : m < K) (hm₂ : m + 1 < Q₂.length) (hdm : d + m < Q'.length),
        Q₂[m + 1]'hm₂ = Q'[d + m]'hdm ∧
        Q₂[(m + 1 + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm₂)) =
          Q'[(d + m + 1) % Q'.length]'(Nat.mod_lt _ h0) := by
      intro m hmK hm₂ hdm
      refine ⟨hGet₂_succ m hm₂ hdm, ?_⟩
      by_cases hm1 : m + 1 < K
      · have hmod₂ : (m + 1 + 1) % Q₂.length = (m + 1) + 1 := Nat.mod_eq_of_lt (by omega)
        have hmod' : (d + m + 1) % Q'.length = d + (m + 1) := Nat.mod_eq_of_lt (by omega)
        simp only [hmod₂, hmod']
        exact hGet₂_succ (m + 1) (by omega) (by omega)
      · have hm_eq : m + 1 = K := by omega
        have hmod₂ : (m + 1 + 1) % Q₂.length = 0 := by
          have : m + 1 + 1 = Q₂.length := by omega
          rw [this, Nat.mod_self]
        have hmod' : (d + m + 1) % Q'.length = 0 := by
          have : d + m + 1 = Q'.length := by omega
          rw [this, Nat.mod_self]
        simp only [hmod₂, hmod']
        exact hGet₂_zero (by omega)
    have hSegSub₁ : segment ℝ q₀ q_d ⊆ polyEdgeSet2D Q₁ := by
      intro z hz
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      let id_last : Fin Q₁.length := ⟨d, by omega⟩
      refine ⟨id_last, ?_⟩
      obtain ⟨he1, he2⟩ := hEdge₁_last id_last.isLt
      dsimp only [id_last] at he1 he2 ⊢
      rw [he1, he2, segment_symm ℝ q_d q₀]
      exact hz
    have hSegSub₂ : segment ℝ q₀ q_d ⊆ polyEdgeSet2D Q₂ := by
      intro z hz
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      let id0 : Fin Q₂.length := ⟨0, by omega⟩
      refine ⟨id0, ?_⟩
      obtain ⟨he1, he2⟩ := hEdge₂_zero id0.isLt
      dsimp only [id0] at he1 he2 ⊢
      rw [he1, he2]
      exact hz
    have hEdgeUnion : polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂ = polyEdgeSet2D Q' ∪ segment ℝ q₀ q_d := by
      apply Set.Subset.antisymm
      · rintro z (hz₁ | hz₂)
        · simp only [polyEdgeSet2D, Set.mem_iUnion] at hz₁
          rcases hz₁ with ⟨i, hi⟩
          by_cases hid : i.val < d
          · left
            simp only [polyEdgeSet2D, Set.mem_iUnion]
            have hi' : i.val < Q'.length := by omega
            obtain ⟨he1, he2⟩ := hEdge₁_lt i.val hid i.isLt hi'
            rw [he1, he2] at hi
            exact ⟨⟨i.val, hi'⟩, hi⟩
          · right
            have hi_eq : i.val = d := by omega
            have hd₁ : d < Q₁.length := by omega
            have hi_seg : z ∈ segment ℝ (Q₁[d]'hd₁)
                (Q₁[(d + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hd₁))) := by
              simpa only [hi_eq] using hi
            obtain ⟨he1, he2⟩ := hEdge₁_last hd₁
            rw [he1, he2, segment_symm ℝ q_d q₀] at hi_seg
            exact hi_seg
        · simp only [polyEdgeSet2D, Set.mem_iUnion] at hz₂
          rcases hz₂ with ⟨j, hj⟩
          cases h_j : j.val with
          | zero =>
            right
            have h0₂ : 0 < Q₂.length := by omega
            have hj_seg : z ∈ segment ℝ (Q₂[0]'h0₂) (Q₂[(0 + 1) % Q₂.length]'(Nat.mod_lt _ h0₂)) := by
              simpa only [h_j] using hj
            obtain ⟨he1, he2⟩ := hEdge₂_zero h0₂
            rw [he1, he2] at hj_seg
            exact hj_seg
          | succ m =>
            left
            simp only [polyEdgeSet2D, Set.mem_iUnion]
            have hm₂ : m + 1 < Q₂.length := h_j ▸ j.isLt
            have hmK : m < K := by omega
            have hdm : d + m < Q'.length := by omega
            have hj_seg : z ∈ segment ℝ (Q₂[m + 1]'hm₂)
                (Q₂[(m + 1 + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm₂))) := by
              simpa only [h_j] using hj
            obtain ⟨he1, he2⟩ := hEdge₂_succ m hmK hm₂ hdm
            rw [he1, he2] at hj_seg
            exact ⟨⟨d + m, hdm⟩, hj_seg⟩
      · rintro z (hz' | hz_seg)
        · simp only [polyEdgeSet2D, Set.mem_iUnion] at hz'
          rcases hz' with ⟨k, hk⟩
          by_cases hkd : k.val < d
          · left
            simp only [polyEdgeSet2D, Set.mem_iUnion]
            have hk₁ : k.val < Q₁.length := by omega
            obtain ⟨he1, he2⟩ := hEdge₁_lt k.val hkd hk₁ k.isLt
            refine ⟨⟨k.val, hk₁⟩, ?_⟩
            dsimp only
            rw [he1, he2]
            exact hk
          · right
            simp only [polyEdgeSet2D, Set.mem_iUnion]
            let m := k.val - d
            have hmK : m < K := by omega
            have hm₂ : m + 1 < Q₂.length := by omega
            have hdm_eq : d + m = k.val := by omega
            have hdm : d + m < Q'.length := hdm_eq.symm ▸ k.isLt
            obtain ⟨he1, he2⟩ := hEdge₂_succ m hmK hm₂ hdm
            refine ⟨⟨m + 1, hm₂⟩, ?_⟩
            dsimp only
            rw [he1, he2]
            simpa only [hdm_eq] using hk
        · exact Or.inl (hSegSub₁ hz_seg)
    have hAddW : ∀ x : ℝ × ℝ, wRay Q' x = wRay Q₁ x + wRay Q₂ x := by
      intro x
      simp only [wRay, ← Fin.sum_univ_def]
      let e₁ : Fin (d + 1) ≃ Fin Q₁.length := finCongr hLen₁.symm
      let e₂ : Fin (K + 1) ≃ Fin Q₂.length := finCongr hLen₂.symm
      let e' : Fin (d + K) ≃ Fin Q'.length := finCongr hdK
      rw [← Equiv.sum_comp e₁, ← Equiv.sum_comp e₂, ← Equiv.sum_comp e']
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_add]
      have hSum1 : (∑ i : Fin d,
          edgeCrossInt (Q₁[(e₁ i.castSucc).val]'(e₁ i.castSucc).isLt)
            (Q₁[((e₁ i.castSucc).val + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (e₁ i.castSucc).isLt))) x) =
        (∑ i : Fin d,
          edgeCrossInt (Q'[(e' (Fin.castAdd K i)).val]'(e' (Fin.castAdd K i)).isLt)
            (Q'[((e' (Fin.castAdd K i)).val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (e' (Fin.castAdd K i)).isLt))) x) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hv1 : (e₁ i.castSucc).val = i.val := rfl
        have hv2 : (e' (Fin.castAdd K i)).val = i.val := rfl
        simp only [hv1, hv2]
        obtain ⟨he1, he2⟩ := hEdge₁_lt i.val i.isLt _ _
        rw [he1, he2]
      have hLast1 :
          edgeCrossInt (Q₁[(e₁ (Fin.last d)).val]'(e₁ (Fin.last d)).isLt)
            (Q₁[((e₁ (Fin.last d)).val + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (e₁ (Fin.last d)).isLt))) x =
          edgeCrossInt q_d q₀ x := by
        have hv : (e₁ (Fin.last d)).val = d := rfl
        simp only [hv]
        obtain ⟨he1, he2⟩ := hEdge₁_last _
        rw [he1, he2]
      have hFirst2 :
          edgeCrossInt (Q₂[(e₂ 0).val]'(e₂ 0).isLt)
            (Q₂[((e₂ 0).val + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (e₂ 0).isLt))) x =
          edgeCrossInt q₀ q_d x := by
        have hv : (e₂ 0).val = 0 := rfl
        simp only [hv]
        obtain ⟨he1, he2⟩ := hEdge₂_zero _
        rw [he1, he2]
      have hSum2 : (∑ m : Fin K,
          edgeCrossInt (Q₂[(e₂ m.succ).val]'(e₂ m.succ).isLt)
            (Q₂[((e₂ m.succ).val + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (e₂ m.succ).isLt))) x) =
        (∑ m : Fin K,
          edgeCrossInt (Q'[(e' (Fin.natAdd d m)).val]'(e' (Fin.natAdd d m)).isLt)
            (Q'[((e' (Fin.natAdd d m)).val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (e' (Fin.natAdd d m)).isLt))) x) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        have hv1 : (e₂ m.succ).val = m.val + 1 := rfl
        have hv2 : (e' (Fin.natAdd d m)).val = d + m.val := rfl
        simp only [hv1, hv2]
        obtain ⟨he1, he2⟩ := hEdge₂_succ m.val m.isLt _ _
        rw [he1, he2]
      rw [hSum1, hLast1, hFirst2, hSum2, hWind.1 q₀ q_d x]
      omega
    exact ⟨hVert₁, hVert₂, hSegSub₁, hSegSub₂, hEdgeUnion, hAddW⟩
  have pillar4 : ∀ (Q' Q₁ Q₂ : List (ℝ × ℝ)) (q₀ q_d : ℝ × ℝ) (ε : ℤ)
      (hLen' : 3 ≤ Q'.length) (hLen₁ : 3 ≤ Q₁.length) (hLen₂ : 3 ≤ Q₂.length)
      (hε : ε = 1 ∨ ε = -1)
      (hq₀ : q₀ ∈ Q') (hq_d : q_d ∈ Q')
      (hVert₁ : ∀ p ∈ Q₁, p ∈ Q') (hVert₂ : ∀ p ∈ Q₂, p ∈ Q')
      (hSubEdge : polyEdgeSet2D Q' ⊆ polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂)
      (hAddW : ∀ x : ℝ × ℝ, wRay Q' x = wRay Q₁ x + wRay Q₂ x)
      (hDisjOpen : Disjoint (openSegment ℝ q₀ q_d) (polyEdgeSet2D Q'))
      (hWRayOpen : ∀ p ∈ openSegment ℝ q₀ q_d, wRay Q' p = ε)
      (hSep₁ : ∀ z ∈ polyEdgeSet2D Q₁ \ segment ℝ q₀ q_d, z ∉ polyEdgeSet2D Q₂ ∧ wRay Q₂ z = 0)
      (hSep₂ : ∀ z ∈ polyEdgeSet2D Q₂ \ segment ℝ q₀ q_d, z ∉ polyEdgeSet2D Q₁ ∧ wRay Q₁ z = 0)
      (x₀ : ℝ × ℝ) (hx₀₁ : x₀ ∉ polyEdgeSet2D Q₁) (hx₀₂ : x₀ ∉ polyEdgeSet2D Q₂),
      ¬ (wRay Q₁ x₀ = ε ∧ wRay Q₂ x₀ = ε) := by
    intro Q' Q₁ Q₂ q₀ q_d ε hLen' hLen₁ hLen₂ hε hq₀ hq_d hVert₁ hVert₂
      hSubEdge hAddW hDisjOpen hWRayOpen hSep₁ hSep₂ x₀ hx₀₁ hx₀₂
    rintro ⟨hw₁₀, hw₂₀⟩
    classical
    have hClosedPoly : ∀ L : List (ℝ × ℝ), IsClosed (polyEdgeSet2D L) := by
      intro L
      unfold polyEdgeSet2D
      apply isClosed_iUnion_of_finite
      intro i
      rw [segment_eq_image]
      apply IsCompact.isClosed
      exact isCompact_Icc.image (by fun_prop)
    let E : Set (ℝ × ℝ) := polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂
    have hClosedE : IsClosed E := (hClosedPoly Q₁).union (hClosedPoly Q₂)
    have hx₀_not_E : x₀ ∉ E := by
      rintro (h1 | h2)
      · exact hx₀₁ h1
      · exact hx₀₂ h2
    obtain ⟨r, hr_pos, hBallSub⟩ := Metric.isOpen_iff.mp hClosedE.isOpen_compl x₀ hx₀_not_E
    let Y_pos : Finset ℝ :=
      ((Q'.map Prod.snd).toFinset.filter (fun z => x₀.2 < z)).image (fun z => z - x₀.2)
    let η : ℝ := if h : Y_pos.Nonempty then min r (Y_pos.min' h) / 2 else r / 2
    have hη_pos : 0 < η := by
      dsimp only [η]
      split_ifs with hne
      · obtain ⟨z, hz_filt, hz_eq⟩ := Finset.mem_image.mp (Finset.min'_mem Y_pos hne)
        have hz_gt : x₀.2 < z := (Finset.mem_filter.mp hz_filt).2
        have hmin_pos : 0 < Y_pos.min' hne := by linarith
        have : 0 < min r (Y_pos.min' hne) := lt_min hr_pos hmin_pos
        linarith
      · linarith
    have hη_lt_r : η < r := by
      dsimp only [η]
      split_ifs with hne
      · have : min r (Y_pos.min' hne) ≤ r := min_le_left _ _
        linarith
      · linarith
    let y : ℝ × ℝ := (x₀.1, x₀.2 + η)
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
      have h1 : (y - x₀).1 = 0 := by dsimp [y]; ring
      have h2 : (y - x₀).2 = η := by dsimp [y]; ring
      rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, abs_of_pos hη_pos]
      exact max_lt hr_pos hη_lt_r
    have hy_not_E : y ∉ E := hBallSub hy_ball
    have hy_ne_vert : ∀ v ∈ Q', y.2 ≠ v.2 := by
      intro v hv
      by_cases hv_le : v.2 ≤ x₀.2
      · dsimp [y]; linarith
      · have hv_gt : x₀.2 < v.2 := lt_of_not_ge hv_le
        have hv_mem_Y : v.2 - x₀.2 ∈ Y_pos := by
          apply Finset.mem_image_of_mem
          rw [Finset.mem_filter, List.mem_toFinset, List.mem_map]
          exact ⟨⟨v, hv, rfl⟩, hv_gt⟩
        have hne : Y_pos.Nonempty := ⟨v.2 - x₀.2, hv_mem_Y⟩
        have hη_eq : η = min r (Y_pos.min' hne) / 2 := dif_pos hne
        have hmin_le : Y_pos.min' hne ≤ v.2 - x₀.2 := Finset.min'_le Y_pos _ hv_mem_Y
        have hmin_r : min r (Y_pos.min' hne) ≤ Y_pos.min' hne := min_le_right _ _
        dsimp [y]
        linarith
    have hx₀_ball : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr_pos
    have hw₁_y : wRay Q₁ y = ε := by
      have hDisj₁ : Disjoint (Metric.ball x₀ r) (polyEdgeSet2D Q₁) :=
        Set.disjoint_left.mpr (fun z hz hz₁ => hBallSub hz (Or.inl hz₁))
      rw [hWind.2.2.1 Q₁ hLen₁ _ (convex_ball x₀ r).isPreconnected hDisj₁ y hy_ball x₀ hx₀_ball]
      exact hw₁₀
    have hw₂_y : wRay Q₂ y = ε := by
      have hDisj₂ : Disjoint (Metric.ball x₀ r) (polyEdgeSet2D Q₂) :=
        Set.disjoint_left.mpr (fun z hz hz₂ => hBallSub hz (Or.inr hz₂))
      rw [hWind.2.2.1 Q₂ hLen₂ _ (convex_ball x₀ r).isPreconnected hDisj₂ y hy_ball x₀ hx₀_ball]
      exact hw₂₀
    have hSegRoot : ∀ (a b : ℝ × ℝ), y.2 ≠ a.2 → y.2 ≠ b.2 → ∀ t : ℝ,
        (t, y.2) ∈ segment ℝ a b ↔
          (((a.2 < y.2 ∧ y.2 < b.2) ∨ (b.2 < y.2 ∧ y.2 < a.2)) ∧
            t = a.1 + (y.2 - a.2) / (b.2 - a.2) * (b.1 - a.1)) := by
      intro a b hya hyb t
      rw [segment_eq_image]
      constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, hpt⟩
        have h1 := congrArg Prod.fst hpt
        have h2 := congrArg Prod.snd hpt
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
        have hab2 : b.2 - a.2 ≠ 0 := by
          intro h0
          have heq : b.2 = a.2 := by linarith
          rw [heq] at h2
          exact hya (by linarith)
        have hθ_ne0 : θ ≠ 0 := by
          intro h0; rw [h0] at h2; apply hya; linarith
        have hθ_ne1 : θ ≠ 1 := by
          intro h1'; rw [h1'] at h2; apply hyb; linarith
        have hθ_gt0 : 0 < θ := lt_of_le_of_ne hθ0 hθ_ne0.symm
        have hθ_lt1 : θ < 1 := lt_of_le_of_ne hθ1 hθ_ne1
        have hθ_eq : θ = (y.2 - a.2) / (b.2 - a.2) := by
          rw [eq_div_iff hab2]
          linarith
        refine ⟨?_, ?_⟩
        · rcases lt_or_gt_of_ne hab2 with hneg | hpos
          · right
            constructor
            · have : 0 < (1 - θ) * (a.2 - b.2) := mul_pos (by linarith) (by linarith)
              linarith
            · have : 0 < θ * (a.2 - b.2) := mul_pos hθ_gt0 (by linarith)
              linarith
          · left
            constructor
            · have : 0 < θ * (b.2 - a.2) := mul_pos hθ_gt0 hpos
              linarith
            · have : 0 < (1 - θ) * (b.2 - a.2) := mul_pos (by linarith) hpos
              linarith
        · rw [← h1, hθ_eq]
          ring
      · rintro ⟨hOrd, ht_eq⟩
        let θ := (y.2 - a.2) / (b.2 - a.2)
        have hθ_bounds : (0 ≤ θ ∧ θ ≤ 1) ∧ b.2 - a.2 ≠ 0 := by
          rcases hOrd with ⟨ha_lt, hb_gt⟩ | ⟨hb_lt, ha_gt⟩
          · have hpos : 0 < b.2 - a.2 := by linarith
            refine ⟨⟨div_nonneg (by linarith) (le_of_lt hpos),
              (div_le_one hpos).mpr (by linarith)⟩, ne_of_gt hpos⟩
          · have hpos : 0 < a.2 - b.2 := by linarith
            have hθ_alt : θ = (a.2 - y.2) / (a.2 - b.2) := by
              dsimp [θ]
              rw [div_eq_div_iff (by linarith) (ne_of_gt hpos)]
              ring
            refine ⟨⟨by rw [hθ_alt]; exact div_nonneg (by linarith) (le_of_lt hpos),
              by rw [hθ_alt]; exact (div_le_one hpos).mpr (by linarith)⟩, by linarith⟩
        refine ⟨θ, hθ_bounds.1, ?_⟩
        dsimp only
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          dsimp only [θ]
          rw [ht_eq]
          ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          apply mul_right_cancel₀ hθ_bounds.2
          calc ((1 - θ) * a.2 + θ * b.2) * (b.2 - a.2)
              = a.2 * (b.2 - a.2) + (θ * (b.2 - a.2)) * (b.2 - a.2) := by ring
            _ = a.2 * (b.2 - a.2) + (y.2 - a.2) * (b.2 - a.2) := by
                dsimp only [θ]; rw [div_mul_cancel₀ _ hθ_bounds.2]
            _ = y.2 * (b.2 - a.2) := by ring
    let edgeRoots : List (ℝ × ℝ) → Finset ℝ := fun L =>
      (Finset.univ : Finset (Fin L.length)).biUnion (fun i =>
        let a := L[i.val]'i.isLt
        let b := L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        if (a.2 < y.2 ∧ y.2 < b.2) ∨ (b.2 < y.2 ∧ y.2 < a.2) then
          {a.1 + (y.2 - a.2) / (b.2 - a.2) * (b.1 - a.1)}
        else ∅)
    have hMemRoots : ∀ (L : List (ℝ × ℝ)), (∀ p ∈ L, p ∈ Q') → ∀ t : ℝ,
        t ∈ edgeRoots L ↔ (t, y.2) ∈ polyEdgeSet2D L := by
      intro L hVertL t
      simp only [edgeRoots, polyEdgeSet2D, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Set.mem_iUnion]
      refine exists_congr (fun i => ?_)
      have hya : y.2 ≠ (L[i.val]'i.isLt).2 := hy_ne_vert _ (hVertL _ (List.getElem_mem _))
      have hyb : y.2 ≠ (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2 :=
        hy_ne_vert _ (hVertL _ (List.getElem_mem _))
      rw [hSegRoot _ _ hya hyb t]
      split_ifs with hOrd
      · simp only [Finset.mem_singleton, hOrd, true_and]
      · simp only [Finset.notMem_empty, hOrd, false_and]
    let T_east : Finset ℝ := (edgeRoots Q₁ ∪ edgeRoots Q₂).filter (fun t => y.1 < t)
    have hMemTEast : ∀ t : ℝ, t ∈ T_east ↔ (t, y.2) ∈ E ∧ y.1 < t := by
      intro t
      simp only [T_east, E, Finset.mem_filter, Finset.mem_union, Set.mem_union,
        hMemRoots Q₁ hVert₁ t, hMemRoots Q₂ hVert₂ t]
    let S_abs : ℝ := (Q'.map (fun v : ℝ × ℝ => |v.1|)).sum
    have hListNonneg : ∀ r ∈ Q'.map (fun v : ℝ × ℝ => |v.1|), (0 : ℝ) ≤ r := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨v, _, rfl⟩
      exact abs_nonneg v.1
    have hS_nonneg : 0 ≤ S_abs := List.sum_nonneg hListNonneg
    let t_big : ℝ := |y.1| + S_abs + 1
    have hy_lt_big : y.1 < t_big := by
      dsimp [t_big]
      linarith [le_abs_self y.1]
    have hVert_lt_big : ∀ v ∈ Q', v.1 < t_big := by
      intro v hv
      have hv_le_S : |v.1| ≤ S_abs :=
        List.single_le_sum hListNonneg |v.1| (List.mem_map.mpr ⟨v, hv, rfl⟩)
      dsimp [t_big]
      linarith [le_abs_self v.1, abs_nonneg y.1]
    have hFarEdgeUp : ∀ (a b : ℝ × ℝ), a.2 ≤ b.2 → a.1 < t_big → b.1 < t_big →
        edgeCrossInt a b (t_big, y.2) = 0 := by
      intro a b hab ha hb
      unfold edgeCrossInt
      by_cases h1 : a.2 ≤ y.2 ∧ y.2 < b.2
      · have hNotCross : ¬ ((t_big - a.1) * (b.2 - a.2) < (b.1 - a.1) * (y.2 - a.2)) := by
          have hId : (t_big - a.1) * (b.2 - a.2) - (b.1 - a.1) * (y.2 - a.2) =
              (t_big - a.1) * (b.2 - y.2) + (t_big - b.1) * (y.2 - a.2) := by ring
          have hp1 : 0 < (t_big - a.1) * (b.2 - y.2) := mul_pos (by linarith) (by linarith)
          have hp2 : 0 ≤ (t_big - b.1) * (y.2 - a.2) := mul_nonneg (by linarith) (by linarith)
          linarith
        rw [if_pos h1, if_neg hNotCross]
      · have hNot2 : ¬ (b.2 ≤ y.2 ∧ y.2 < a.2) := by intro h2; linarith
        rw [if_neg h1, if_neg hNot2]
    have hFarEdge : ∀ (a b : ℝ × ℝ), a.1 < t_big → b.1 < t_big →
        edgeCrossInt a b (t_big, y.2) = 0 := by
      intro a b ha hb
      rcases le_or_gt a.2 b.2 with hab | hba
      · exact hFarEdgeUp a b hab ha hb
      · have h0 := hFarEdgeUp b a (le_of_lt hba) hb ha
        rw [hWind.1 a b (t_big, y.2)] at h0
        omega
    have hw₁_far : wRay Q₁ (t_big, y.2) = 0 := by
      simp only [wRay, ← Fin.sum_univ_def]
      apply Finset.sum_eq_zero
      intro i _
      exact hFarEdge _ _
        (hVert_lt_big _ (hVert₁ _ (List.getElem_mem _)))
        (hVert_lt_big _ (hVert₁ _ (List.getElem_mem _)))
    have hT_ne : T_east.Nonempty := by
      by_contra hEmpty
      have hDisjRay : Disjoint (segment ℝ y (t_big, y.2)) (polyEdgeSet2D Q₁) := by
        rw [Set.disjoint_left]
        intro z hz_seg hz₁
        rw [segment_eq_image] at hz_seg
        rcases hz_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        by_cases hθ_zero : θ = 0
        · subst hθ_zero
          simp only [sub_zero, one_smul, zero_smul, add_zero] at hz₁
          exact hy_not_E (Or.inl hz₁)
        · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_zero)
          let zpt := (1 - θ) • y + θ • (t_big, y.2)
          have hz2 : zpt.2 = y.2 := by
            simp only [zpt, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
          have hz1_gt : y.1 < zpt.1 := by
            simp only [zpt, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            have : 0 < θ * (t_big - y.1) := mul_pos hθ_pos (by linarith)
            linarith
          have hz_pair : (zpt.1, y.2) ∈ E := by
            rw [← hz2, Prod.mk.eta]
            exact Or.inl hz₁
          exact hEmpty ⟨zpt.1, (hMemTEast zpt.1).mpr ⟨hz_pair, hz1_gt⟩⟩
      have hw_eq := hWind.2.2.1 Q₁ hLen₁ (segment ℝ y (t_big, y.2))
        (convex_segment y (t_big, y.2)).isPreconnected hDisjRay
        y (left_mem_segment ℝ y _) (t_big, y.2) (right_mem_segment ℝ y _)
      rw [hw₁_y, hw₁_far] at hw_eq
      rcases hε with h1 | h1 <;> omega
    let t_min := T_east.min' hT_ne
    obtain ⟨hp_in_E, hy_lt_tmin⟩ := (hMemTEast t_min).mp (Finset.min'_mem T_east hT_ne)
    let p_star : ℝ × ℝ := (t_min, y.2)
    have hSegAvoid : ∀ z ∈ segment ℝ y p_star, z ≠ p_star → z ∉ E := by
      intro z hz hne hzE
      rw [segment_eq_image] at hz
      rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, hpt⟩
      by_cases hθ_zero : θ = 0
      · rw [hθ_zero] at hpt
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hpt
        rw [← hpt] at hzE
        exact hy_not_E hzE
      · have hθ_ne1 : θ ≠ 1 := by
          intro h1; rw [h1] at hpt
          simp only [sub_self, zero_smul, one_smul, zero_add] at hpt
          exact hne hpt.symm
        have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_zero)
        have hθ_lt1 : θ < 1 := lt_of_le_of_ne hθ1 hθ_ne1
        have hz2 : z.2 = y.2 := by
          rw [← hpt]
          simp only [p_star, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        have hz1_gt : y.1 < z.1 := by
          rw [← hpt]
          simp only [p_star, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          have : 0 < θ * (t_min - y.1) := mul_pos hθ_pos (by linarith)
          linarith
        have hz1_lt : z.1 < t_min := by
          rw [← hpt]
          simp only [p_star, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          have : 0 < (1 - θ) * (t_min - y.1) := mul_pos (by linarith) (by linarith)
          linarith
        have hz_pair : (z.1, y.2) ∈ E := by
          rw [← hz2, Prod.mk.eta]; exact hzE
        have hz_mem : z.1 ∈ T_east := (hMemTEast z.1).mpr ⟨hz_pair, hz1_gt⟩
        have hle : t_min ≤ z.1 := Finset.min'_le T_east z.1 hz_mem
        linarith
    by_cases hp_chord : p_star ∈ segment ℝ q₀ q_d
    · have hp_ne_q₀ : p_star ≠ q₀ := by
        intro heq
        exact hy_ne_vert q₀ hq₀ (by simpa [p_star] using congrArg Prod.snd heq)
      have hp_ne_qd : p_star ≠ q_d := by
        intro heq
        exact hy_ne_vert q_d hq_d (by simpa [p_star] using congrArg Prod.snd heq)
      rw [← insert_endpoints_openSegment ℝ q₀ q_d] at hp_chord
      rcases hp_chord with rfl | rfl | hp_open
      · exact hp_ne_q₀ rfl
      · exact hp_ne_qd rfl
      · have hp_not_Q' : p_star ∉ polyEdgeSet2D Q' :=
          Set.disjoint_left.mp hDisjOpen hp_open
        have hDisjQ' : Disjoint (segment ℝ y p_star) (polyEdgeSet2D Q') := by
          rw [Set.disjoint_left]
          intro z hz hzQ'
          by_cases hzp : z = p_star
          · rw [hzp] at hzQ'; exact hp_not_Q' hzQ'
          · exact hSegAvoid z hz hzp (hSubEdge hzQ')
        have hw_eq := hWind.2.2.1 Q' hLen' (segment ℝ y p_star)
          (convex_segment y p_star).isPreconnected hDisjQ'
          y (left_mem_segment ℝ y p_star) p_star (right_mem_segment ℝ y p_star)
        rw [hAddW y, hw₁_y, hw₂_y, hWRayOpen p_star hp_open] at hw_eq
        rcases hε with h1 | h1 <;> omega
    · rcases hp_in_E with hp₁ | hp₂
      · obtain ⟨hp_not₂, hw₂_p⟩ := hSep₁ p_star ⟨hp₁, hp_chord⟩
        have hDisj₂ : Disjoint (segment ℝ y p_star) (polyEdgeSet2D Q₂) := by
          rw [Set.disjoint_left]
          intro z hz hz₂
          by_cases hzp : z = p_star
          · rw [hzp] at hz₂; exact hp_not₂ hz₂
          · exact hSegAvoid z hz hzp (Or.inr hz₂)
        have hw_eq := hWind.2.2.1 Q₂ hLen₂ (segment ℝ y p_star)
          (convex_segment y p_star).isPreconnected hDisj₂
          y (left_mem_segment ℝ y p_star) p_star (right_mem_segment ℝ y p_star)
        rw [hw₂_y, hw₂_p] at hw_eq
        rcases hε with h1 | h1 <;> omega
      · obtain ⟨hp_not₁, hw₁_p⟩ := hSep₂ p_star ⟨hp₂, hp_chord⟩
        have hDisj₁ : Disjoint (segment ℝ y p_star) (polyEdgeSet2D Q₁) := by
          rw [Set.disjoint_left]
          intro z hz hz₁
          by_cases hzp : z = p_star
          · rw [hzp] at hz₁; exact hp_not₁ hz₁
          · exact hSegAvoid z hz hzp (Or.inl hz₁)
        have hw_eq := hWind.2.2.1 Q₁ hLen₁ (segment ℝ y p_star)
          (convex_segment y p_star).isPreconnected hDisj₁
          y (left_mem_segment ℝ y p_star) p_star (right_mem_segment ℝ y p_star)
        rw [hw₁_y, hw₁_p] at hw_eq
        rcases hε with h1 | h1 <;> omega
  obtain ⟨hBase3, hRot⟩ := pillar1
  obtain ⟨hTriOpen, hParabPerturb⟩ := pillar2
  refine ⟨hBase3, ?_, hRot⟩
  intro Q' d ε tris₁ tris₂ hd2 hd2Q' hε Q₁ Q₂ hSimp' hSimp₁ hSimp₂ h0 hd q₀ q_d
    hDisjOpen hWRayOpen hSep₁ hSep₂ hPT₁ hPT₂
  obtain ⟨hVert₁, hVert₂, hSegSub₁, hSegSub₂, hEdgeUnion, hAddW⟩ :=
    pillar3 Q' d hd2 hd2Q' h0 hd
  have hSubEdge : polyEdgeSet2D Q' ⊆ polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂ :=
    Set.subset_union_left.trans hEdgeUnion.symm.subset
  have hMutExcl := pillar4 Q' Q₁ Q₂ q₀ q_d ε
    hSimp'.1 hSimp₁.1 hSimp₂.1 hε
    (List.getElem_mem h0) (List.getElem_mem hd)
    hVert₁ hVert₂ hSubEdge hAddW hDisjOpen hWRayOpen hSep₁ hSep₂
  obtain ⟨_, hTris₁, hPair₁, hEdgeSub₁, hChar₁, _⟩ := hPT₁
  obtain ⟨_, hTris₂, hPair₂, hEdgeSub₂, hChar₂, _⟩ := hPT₂
  let D₁ : Set (ℝ × ℝ) := ⋃ t ∈ tris₁, triHull2D t
  let D₂ : Set (ℝ × ℝ) := ⋃ t ∈ tris₂, triHull2D t
  let D : Set (ℝ × ℝ) := ⋃ t ∈ tris₁ ++ tris₂, triHull2D t
  have hMemD : ∀ x : ℝ × ℝ, x ∈ D ↔ x ∈ D₁ ∨ x ∈ D₂ := by
    intro x
    simp only [D, D₁, D₂, Set.mem_iUnion, List.mem_append]
    exact ⟨fun ⟨t, ht, hx⟩ => ht.elim (fun h1 => Or.inl ⟨t, h1, hx⟩) (fun h2 => Or.inr ⟨t, h2, hx⟩),
      fun h => h.elim (fun ⟨t, h1, hx⟩ => ⟨t, Or.inl h1, hx⟩) (fun ⟨t, h2, hx⟩ => ⟨t, Or.inr h2, hx⟩)⟩
  have hCharOff : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q' →
      ((x ∈ D ↔ wRay Q' x = ε) ∧ (wRay Q' x = 0 ∨ wRay Q' x = ε)) := by
    intro x hx
    have hq₀_edge : q₀ ∈ polyEdgeSet2D Q' := by
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      exact ⟨⟨0, h0⟩, left_mem_segment ℝ _ _⟩
    have hqd_edge : q_d ∈ polyEdgeSet2D Q' := by
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      exact ⟨⟨d, hd⟩, left_mem_segment ℝ _ _⟩
    by_cases hx_seg : x ∈ segment ℝ q₀ q_d
    · have hx_ne_q₀ : x ≠ q₀ := fun heq => hx (heq ▸ hq₀_edge)
      have hx_ne_qd : x ≠ q_d := fun heq => hx (heq ▸ hqd_edge)
      rw [← insert_endpoints_openSegment ℝ q₀ q_d] at hx_seg
      rcases hx_seg with rfl | rfl | hx_open
      · exact False.elim (hx_ne_q₀ rfl)
      · exact False.elim (hx_ne_qd rfl)
      · have hw : wRay Q' x = ε := hWRayOpen x hx_open
        have hxD : x ∈ D := (hMemD x).mpr (Or.inl (hEdgeSub₁ (hSegSub₁ (openSegment_subset_segment ℝ q₀ q_d hx_open))))
        rw [hw]
        exact ⟨⟨fun _ => rfl, fun _ => hxD⟩, Or.inr rfl⟩
    · have hx_not_union : x ∉ polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂ := by
        rw [hEdgeUnion]
        rintro (h1 | h2)
        · exact hx h1
        · exact hx_seg h2
      have hx₁ : x ∉ polyEdgeSet2D Q₁ := fun h => hx_not_union (Or.inl h)
      have hx₂ : x ∉ polyEdgeSet2D Q₂ := fun h => hx_not_union (Or.inr h)
      obtain ⟨hIff₁, hOr₁⟩ := hChar₁ x hx₁
      obtain ⟨hIff₂, hOr₂⟩ := hChar₂ x hx₂
      have hEx := hMutExcl x hx₁ hx₂
      rw [hMemD x, hIff₁, hIff₂, hAddW x]
      have hε_ne : ε ≠ 0 := by rcases hε with h1 | h1 <;> omega
      rcases hOr₁ with hw1 | hw1 <;> rcases hOr₂ with hw2 | hw2
      · rw [hw1, hw2]; simp [hε_ne.symm]
      · rw [hw1, hw2]; simp
      · rw [hw1, hw2]; simp
      · exact False.elim (hEx ⟨hw1, hw2⟩)
  refine ⟨⟨hε, ?_, ?_, ?_, hCharOff, ?_⟩, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with ht₁ | ht₂
    · obtain ⟨h1, h2, h3, h4⟩ := hTris₁ t ht₁
      exact ⟨hVert₁ _ h1, hVert₁ _ h2, hVert₁ _ h3, h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hTris₂ t ht₂
      exact ⟨hVert₂ _ h1, hVert₂ _ h2, hVert₂ _ h3, h4⟩
  · rw [List.pairwise_append]
    refine ⟨hPair₁, hPair₂, ?_⟩
    intro t₁ ht₁ t₂ ht₂
    by_contra hNotDisj
    obtain ⟨x₀, hx₀₁, hx₀₂⟩ := Set.not_disjoint_iff.mp hNotDisj
    have hDet₁ : det2D (t₁.2.1 - t₁.1) (t₁.2.2 - t₁.1) ≠ 0 := by
      intro h0
      have hpos := (hTris₁ t₁ ht₁).2.2.2
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hDet₂ : det2D (t₂.2.1 - t₂.1) (t₂.2.2 - t₂.1) ≠ 0 := by
      intro h0
      have hpos := (hTris₂ t₂ ht₂).2.2.2
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hOpen : IsOpen (triInt2D t₁ ∩ triInt2D t₂) :=
      (hTriOpen t₁ hDet₁).inter (hTriOpen t₂ hDet₂)
    obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen x₀ ⟨hx₀₁, hx₀₂⟩
    obtain ⟨δ₁, hδ₁_pos, hP₁⟩ := hParabPerturb Q₁ x₀
    obtain ⟨δ₂, hδ₂_pos, hP₂⟩ := hParabPerturb Q₂ x₀
    let δ := min (min δ₁ δ₂) (min r 1) / 2
    have hδ_pos : 0 < δ := by
      have : 0 < min (min δ₁ δ₂) (min r 1) :=
        lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hr_pos zero_lt_one)
      dsimp [δ]; linarith
    have hδ_lt1 : δ < 1 := by
      have : min (min δ₁ δ₂) (min r 1) ≤ 1 :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      dsimp [δ]; linarith
    have hδ_ltr : δ < r := by
      have : min (min δ₁ δ₂) (min r 1) ≤ r :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp [δ]; linarith
    have hδ_ltδ₁ : δ < δ₁ := by
      have : min (min δ₁ δ₂) (min r 1) ≤ δ₁ :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      dsimp [δ]; linarith
    have hδ_ltδ₂ : δ < δ₂ := by
      have : min (min δ₁ δ₂) (min r 1) ≤ δ₂ :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      dsimp [δ]; linarith
    let y : ℝ × ℝ := (x₀.1 + δ, x₀.2 + δ ^ 2)
    have hsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    have hsq_lt : δ ^ 2 < δ := by nlinarith
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
      have hf : (y - x₀).1 = δ := by dsimp [y]; ring
      have hs : (y - x₀).2 = δ ^ 2 := by dsimp [y]; ring
      rw [hf, hs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ_pos, abs_of_pos hsq_pos]
      exact max_lt hδ_ltr (lt_trans hsq_lt hδ_ltr)
    obtain ⟨hy_int₁, hy_int₂⟩ := hBall hy_ball
    have hyD₁ : y ∈ D₁ := Set.mem_biUnion ht₁ hy_int₁.1
    have hyD₂ : y ∈ D₂ := Set.mem_biUnion ht₂ hy_int₂.1
    have hy_not₁ : y ∉ polyEdgeSet2D Q₁ := (hP₁ δ hδ_pos hδ_ltδ₁).1
    have hy_not₂ : y ∉ polyEdgeSet2D Q₂ := (hP₂ δ hδ_pos hδ_ltδ₂).1
    have hw₁ : wRay Q₁ y = ε := (hChar₁ y hy_not₁).1.mp hyD₁
    have hw₂ : wRay Q₂ y = ε := (hChar₂ y hy_not₂).1.mp hyD₂
    exact hMutExcl y hy_not₁ hy_not₂ ⟨hw₁, hw₂⟩
  · intro x hx
    rcases hSubEdge hx with hx₁ | hx₂
    · exact (hMemD x).mpr (Or.inl (hEdgeSub₁ hx₁))
    · exact (hMemD x).mpr (Or.inr (hEdgeSub₂ hx₂))
  · intro hε1 x
    obtain ⟨δ₀, hδ₀_pos, hP⟩ := hParabPerturb Q' x
    obtain ⟨hy_not, hw_eq⟩ := hP (δ₀ / 2) (by linarith) (by linarith)
    have hOr := (hCharOff _ hy_not).2
    rw [hw_eq, hε1] at hOr
    exact hOr
  · apply Set.Subset.antisymm
    · rintro x ⟨hxD₁, hxD₂⟩
      by_contra hx_not_seg
      have hε_ne : ε ≠ 0 := by rcases hε with h1 | h1 <;> omega
      by_cases hx₁ : x ∈ polyEdgeSet2D Q₁
      · obtain ⟨hx_not₂, hw₂_0⟩ := hSep₁ x ⟨hx₁, hx_not_seg⟩
        have hw₂_ε : wRay Q₂ x = ε := (hChar₂ x hx_not₂).1.mp hxD₂
        omega
      · by_cases hx₂ : x ∈ polyEdgeSet2D Q₂
        · obtain ⟨hx_not₁, hw₁_0⟩ := hSep₂ x ⟨hx₂, hx_not_seg⟩
          have hw₁_ε : wRay Q₁ x = ε := (hChar₁ x hx_not₁).1.mp hxD₁
          omega
        · have hw₁_ε : wRay Q₁ x = ε := (hChar₁ x hx₁).1.mp hxD₁
          have hw₂_ε : wRay Q₂ x = ε := (hChar₂ x hx₂).1.mp hxD₂
          exact hMutExcl x hx₁ hx₂ ⟨hw₁_ε, hw₂_ε⟩
    · intro x hx
      exact ⟨hEdgeSub₁ (hSegSub₁ hx), hEdgeSub₂ (hSegSub₂ hx)⟩


theorem strict_convex_ccw_parabola_and_chord_hull_split : (∀ M : ℕ, StrictConvexCCW (parabolaPoly M)) ∧
    (∀ (C : List (ℝ × ℝ)) (u : ℕ),
      u < C.length → StrictConvexCCW C → StrictConvexCCW (rotList2D C u)) ∧
    (∀ (C : List (ℝ × ℝ)) (d : ℕ),
      2 ≤ d → d + 2 ≤ C.length → StrictConvexCCW C →
      let C₁ := chordPolyLeft C d
      let C₂ := chordPolyRight C d
      StrictConvexCCW C₁ ∧ StrictConvexCCW C₂ ∧
      ∀ (h0 : 0 < C.length) (hd : d < C.length),
        let c₀ := C[0]'h0
        let c_d := C[d]'hd
        let convC := convexHull ℝ {p | p ∈ C}
        let convC₁ := convexHull ℝ {p | p ∈ C₁}
        let convC₂ := convexHull ℝ {p | p ∈ C₂}
        (∀ p ∈ convC₁, det2D (c_d - c₀) (p - c₀) ≤ 0) ∧
        (∀ p ∈ convC₂, (0 : ℝ) ≤ det2D (c_d - c₀) (p - c₀)) ∧
        (∀ p ∈ convC, det2D (c_d - c₀) (p - c₀) ≤ 0 → p ∈ convC₁) ∧
        convC₁ ∩ convC₂ = segment ℝ c₀ c_d ∧
        convC₁ ∪ convC₂ = convC) :=
by
  have hGetEq : ∀ (L : List (ℝ × ℝ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb hab
    subst hab
    rfl
  have hDetSwap : ∀ u v : ℝ × ℝ, det2D v u = -det2D u v := by
    intro u v
    dsimp [det2D]
    ring
  have hDetSubSelf : ∀ u a : ℝ × ℝ, det2D u (a - a) = 0 := by
    intro u a
    simp [det2D]
  have hDetCyclic : ∀ A B P : ℝ × ℝ,
      det2D (B - A) (P - A) = det2D (P - B) (A - B) ∧
      det2D (B - A) (P - A) = det2D (A - P) (B - P) := by
    intro A B P
    constructor <;> simp [det2D] <;> ring
  have hDetAffComb : ∀ (u a x y : ℝ × ℝ) (α β : ℝ),
      α + β = 1 →
      det2D u ((α • x + β • y) - a) = α * det2D u (x - a) + β * det2D u (y - a) := by
    intro u a x y α β hab
    rw [show (α • x + β • y) - a = (α • x + β • y) - (α + β) • a by rw [hab, one_smul]]
    simp [det2D]
    ring
  have hDetCramer : ∀ c₀ c₁ c_d z : ℝ × ℝ,
      (0 : ℝ) < det2D (c₁ - c₀) (c_d - c₀) →
      det2D (c_d - c₀) (z - c₀) = 0 →
      let lam := det2D (c₁ - c₀) (z - c₀) / det2D (c₁ - c₀) (c_d - c₀)
      z = (1 - lam) • c₀ + lam • c_d := by
    intro c₀ c₁ c_d z hΔ₀ hCol lam
    let Δ := det2D (c₁ - c₀) (c_d - c₀)
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ₀
    have h1 : Δ * (z.1 - c₀.1) =
        -det2D (c_d - c₀) (z - c₀) * (c₁.1 - c₀.1) +
          det2D (c₁ - c₀) (z - c₀) * (c_d.1 - c₀.1) := by
      dsimp [Δ, det2D]
      ring
    have h2 : Δ * (z.2 - c₀.2) =
        -det2D (c_d - c₀) (z - c₀) * (c₁.2 - c₀.2) +
          det2D (c₁ - c₀) (z - c₀) * (c_d.2 - c₀.2) := by
      dsimp [Δ, det2D]
      ring
    rw [hCol, neg_zero, zero_mul, zero_add] at h1 h2
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc z.1 = c₀.1 + (Δ * (z.1 - c₀.1)) / Δ := by field_simp [hΔ_ne]; ring
        _ = c₀.1 + (det2D (c₁ - c₀) (z - c₀) * (c_d.1 - c₀.1)) / Δ := by rw [h1]
        _ = (1 - lam) * c₀.1 + lam * c_d.1 := by dsimp [lam, Δ]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc z.2 = c₀.2 + (Δ * (z.2 - c₀.2)) / Δ := by field_simp [hΔ_ne]; ring
        _ = c₀.2 + (det2D (c₁ - c₀) (z - c₀) * (c_d.2 - c₀.2)) / Δ := by rw [h2]
        _ = (1 - lam) * c₀.2 + lam * c_d.2 := by dsimp [lam, Δ]; ring
  refine ⟨?_, ?_, ?_⟩
  · 
    intro M i j k hij hjk hk
    simp only [parabolaPoly, List.getElem_ofFn]
    have h_id :
        det2D (((j : ℝ), (j : ℝ) ^ 2) - ((i : ℝ), (i : ℝ) ^ 2))
              (((k : ℝ), (k : ℝ) ^ 2) - ((i : ℝ), (i : ℝ) ^ 2)) =
          ((j : ℝ) - (i : ℝ)) * ((k : ℝ) - (i : ℝ)) * ((k : ℝ) - (j : ℝ)) := by
      simp [det2D]
      ring
    rw [h_id]
    have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    have hjkR : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
    have hikR : (i : ℝ) < (k : ℝ) := lt_trans hijR hjkR
    exact mul_pos (mul_pos (sub_pos.mpr hijR) (sub_pos.mpr hikR)) (sub_pos.mpr hjkR)
  · 
    intro C u hu hCCW
    have hRotLen : (rotList2D C u).length = C.length := by
      simp [rotList2D]
      omega
    have hRotA : ∀ (m : ℕ) (hm : m < (rotList2D C u).length) (h_lt : u + m < C.length),
        (rotList2D C u)[m]'hm = C[u + m]'h_lt := by
      intro m hm h_lt
      have h_drop : m < (C.drop u).length := by simp; omega
      have h1 : (rotList2D C u)[m]'hm = (C.drop u)[m]'h_drop := by
        dsimp [rotList2D]
        exact List.getElem_append_left h_drop
      rw [h1, List.getElem_drop]
    have hRotB : ∀ (m : ℕ) (hm : m < (rotList2D C u).length) (h_ge : C.length ≤ u + m),
        (rotList2D C u)[m]'hm = C[u + m - C.length]'(by omega) := by
      intro m hm h_ge
      have h_nlt : (C.drop u).length ≤ m := by simp; omega
      have h_take : m - (C.drop u).length < (C.take u).length := by simp; omega
      have h1 : (rotList2D C u)[m]'hm = (C.take u)[m - (C.drop u).length]'h_take := by
        dsimp [rotList2D]
        exact List.getElem_append_right h_nlt
      rw [h1, List.getElem_take]
      apply hGetEq
      simp
      omega
    intro i j k hij hjk hk
    have hkC : k < C.length := by omega
    by_cases huk : u + k < C.length
    · rw [hRotA j (Nat.lt_trans hjk hk) (by omega),
          hRotA i (Nat.lt_trans hij (Nat.lt_trans hjk hk)) (by omega),
          hRotA k hk huk]
      exact hCCW (u + i) (u + j) (u + k) (by omega) (by omega) huk
    · by_cases huj : u + j < C.length
      · rw [hRotA j (Nat.lt_trans hjk hk) huj,
            hRotA i (Nat.lt_trans hij (Nat.lt_trans hjk hk)) (by omega),
            hRotB k hk (by omega)]
        rw [(hDetCyclic _ _ _).2]
        exact hCCW (u + k - C.length) (u + i) (u + j) (by omega) (by omega) huj
      · by_cases hui : u + i < C.length
        · rw [hRotB j (Nat.lt_trans hjk hk) (by omega),
              hRotA i (Nat.lt_trans hij (Nat.lt_trans hjk hk)) hui,
              hRotB k hk (by omega)]
          rw [(hDetCyclic _ _ _).1]
          exact hCCW (u + j - C.length) (u + k - C.length) (u + i) (by omega) (by omega) hui
        · rw [hRotB j (Nat.lt_trans hjk hk) (by omega),
              hRotB i (Nat.lt_trans hij (Nat.lt_trans hjk hk)) (by omega),
              hRotB k hk (by omega)]
          exact hCCW (u + i - C.length) (u + j - C.length) (u + k - C.length)
            (by omega) (by omega) (by omega)
  · 
    intro C d hd2 hdM hCCW C₁ C₂
    have hC₁Len : C₁.length = d + 1 := by
      dsimp [C₁, chordPolyLeft]
      simp
      omega
    have hC₁Get : ∀ (m : ℕ) (hm : m < C₁.length), C₁[m]'hm = C[m]'(by omega) := by
      intro m hm
      dsimp [C₁, chordPolyLeft] at hm ⊢
      rw [List.getElem_take]
    have hCCW₁ : StrictConvexCCW C₁ := by
      intro i j k hij hjk hk
      rw [hC₁Get j (Nat.lt_trans hjk hk),
          hC₁Get i (Nat.lt_trans hij (Nat.lt_trans hjk hk)),
          hC₁Get k hk]
      exact hCCW i j k hij hjk (by omega)
    let ϕ : ℕ → ℕ := fun m => if m = 0 then 0 else d + m - 1
    have hϕ_mono : ∀ a b : ℕ, a < b → ϕ a < ϕ b := by
      intro a b hab
      dsimp [ϕ]
      split_ifs <;> omega
    have hC₂Len : C₂.length = C.length - d + 1 := by
      rcases C with _ | ⟨x₀, xs⟩
      · simp at hdM
      · dsimp [C₂, chordPolyRight]
        simp
    have hϕ_lt : ∀ m : ℕ, m < C₂.length → ϕ m < C.length := by
      intro m hm
      dsimp [ϕ]
      split_ifs <;> omega
    have hC₂Get : ∀ (m : ℕ) (hm : m < C₂.length), C₂[m]'hm = C[ϕ m]'(hϕ_lt m hm) := by
      intro m hm
      rcases C with _ | ⟨x₀, xs⟩
      · simp at hdM
      · rcases m with _ | m'
        · simp [C₂, chordPolyRight, ϕ]
        · dsimp [C₂, chordPolyRight] at hm ⊢
          rw [List.getElem_cons_succ, List.getElem_drop]
          apply hGetEq (x₀ :: xs)
          dsimp [ϕ]
    have hCCW₂ : StrictConvexCCW C₂ := by
      intro i j k hij hjk hk
      rw [hC₂Get j (Nat.lt_trans hjk hk),
          hC₂Get i (Nat.lt_trans hij (Nat.lt_trans hjk hk)),
          hC₂Get k hk]
      exact hCCW (ϕ i) (ϕ j) (ϕ k) (hϕ_mono i j hij) (hϕ_mono j k hjk) (hϕ_lt k hk)
    refine ⟨hCCW₁, hCCW₂, ?_⟩
    intro h0 hd c₀ c_d convC convC₁ convC₂
    have hHullNonpos : ∀ (S : Set (ℝ × ℝ)) (u a : ℝ × ℝ),
        (∀ p ∈ S, det2D u (p - a) ≤ 0) →
        ∀ p ∈ convexHull ℝ S, det2D u (p - a) ≤ 0 := by
      intro S u a hS
      have hConv : Convex ℝ {p : ℝ × ℝ | det2D u (p - a) ≤ 0} := by
        intro x hx y hy α β hα hβ hab
        change det2D u ((α • x + β • y) - a) ≤ 0
        rw [hDetAffComb u a x y α β hab]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα hx)
          (mul_nonpos_of_nonneg_of_nonpos hβ hy)
      exact convexHull_min hS hConv
    have hHullNonneg : ∀ (S : Set (ℝ × ℝ)) (u a : ℝ × ℝ),
        (∀ p ∈ S, (0 : ℝ) ≤ det2D u (p - a)) →
        ∀ p ∈ convexHull ℝ S, (0 : ℝ) ≤ det2D u (p - a) := by
      intro S u a hS
      have hConv : Convex ℝ {p : ℝ × ℝ | (0 : ℝ) ≤ det2D u (p - a)} := by
        intro x hx y hy α β hα hβ hab
        change (0 : ℝ) ≤ det2D u ((α • x + β • y) - a)
        rw [hDetAffComb u a x y α β hab]
        exact add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy)
      exact convexHull_min hS hConv
    have hHalf₁ : ∀ p ∈ convC₁, det2D (c_d - c₀) (p - c₀) ≤ 0 := by
      apply hHullNonpos
      intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨m, hm, rfl⟩
      rw [hC₁Get m hm]
      by_cases hm0 : m = 0
      · rw [hGetEq C m 0 (by omega) h0 hm0]
        exact le_of_eq (hDetSubSelf (c_d - c₀) c₀)
      · by_cases hmd : m = d
        · rw [hGetEq C m d (by omega) hd hmd]
          exact le_of_eq (by dsimp [det2D]; ring)
        · have hpos := hCCW 0 m d (by omega) (by omega) hd
          have hswap : det2D (c_d - c₀) (C[m]'(by omega) - c₀) =
              -det2D (C[m]'(by omega) - c₀) (c_d - c₀) := hDetSwap _ _
          dsimp [c₀, c_d] at hswap ⊢
          linarith
    have hHalf₂ : ∀ p ∈ convC₂, (0 : ℝ) ≤ det2D (c_d - c₀) (p - c₀) := by
      apply hHullNonneg
      intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨m, hm, rfl⟩
      rw [hC₂Get m hm]
      by_cases hm0 : m = 0
      · rw [hGetEq C (ϕ m) 0 (hϕ_lt m hm) h0 (by simp [ϕ, hm0])]
        exact le_of_eq (hDetSubSelf (c_d - c₀) c₀).symm
      · by_cases hm1 : m = 1
        · rw [hGetEq C (ϕ m) d (hϕ_lt m hm) hd (by simp [ϕ, hm1])]
          exact le_of_eq (by dsimp [det2D]; ring)
        · have hpos := hCCW 0 d (ϕ m) (by omega) (by simp [ϕ, hm0]; omega) (hϕ_lt m hm)
          exact le_of_lt hpos
    have h1_lt : 1 < C.length := by omega
    have hd1_lt : d + 1 < C.length := by omega
    let c₁ := C[1]'h1_lt
    let c_d1 := C[d + 1]'hd1_lt
    have hSupp₀ : ∀ z ∈ convC, (0 : ℝ) ≤ det2D (c₁ - c₀) (z - c₀) := by
      apply hHullNonneg
      intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨m, hm, rfl⟩
      by_cases hm0 : m = 0
      · rw [hGetEq C m 0 hm h0 hm0]
        exact le_of_eq (hDetSubSelf (c₁ - c₀) c₀).symm
      · by_cases hm1 : m = 1
        · rw [hGetEq C m 1 hm h1_lt hm1]
          exact le_of_eq (by dsimp [det2D]; ring)
        · exact le_of_lt (hCCW 0 1 m (by omega) (by omega) hm)
    have hSupp_d : ∀ z ∈ convC, (0 : ℝ) ≤ det2D (c_d1 - c_d) (z - c_d) := by
      apply hHullNonneg
      intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨m, hm, rfl⟩
      by_cases hmd_lt : m < d
      · have hpos := hCCW m d (d + 1) hmd_lt (by omega) hd1_lt
        have hcyc := (hDetCyclic (C[m]'hm) c_d c_d1).1
        linarith
      · by_cases hmd_eq : m = d
        · rw [hGetEq C m d hm hd hmd_eq]
          exact le_of_eq (hDetSubSelf (c_d1 - c_d) c_d).symm
        · by_cases hmd1_eq : m = d + 1
          · rw [hGetEq C m (d + 1) hm hd1_lt hmd1_eq]
            exact le_of_eq (by dsimp [det2D]; ring)
          · exact le_of_lt (hCCW d (d + 1) m (by omega) (by omega) hm)
    have hΔ₀ : (0 : ℝ) < det2D (c₁ - c₀) (c_d - c₀) :=
      hCCW 0 1 d (by omega) (by omega) hd
    have hΔ_d : (0 : ℝ) < det2D (c_d1 - c_d) (c₀ - c_d) := by
      have hpos := hCCW 0 d (d + 1) (by omega) (by omega) hd1_lt
      have hcyc := (hDetCyclic c₀ c_d c_d1).1
      linarith
    have hZeroSeg : ∀ z ∈ convC, det2D (c_d - c₀) (z - c₀) = 0 → z ∈ segment ℝ c₀ c_d := by
      intro z hz hCol
      let lam := det2D (c₁ - c₀) (z - c₀) / det2D (c₁ - c₀) (c_d - c₀)
      have hz_eq : z = (1 - lam) • c₀ + lam • c_d := hDetCramer c₀ c₁ c_d z hΔ₀ hCol
      have hlam0 : 0 ≤ lam := div_nonneg (hSupp₀ z hz) (le_of_lt hΔ₀)
      have hsd := hSupp_d z hz
      have hsd_eq : det2D (c_d1 - c_d) (z - c_d) = (1 - lam) * det2D (c_d1 - c_d) (c₀ - c_d) := by
        rw [hz_eq]
        simp [det2D]
        ring
      rw [hsd_eq] at hsd
      have hlam1 : lam ≤ 1 := by nlinarith
      rw [segment_eq_image ℝ c₀ c_d]
      exact ⟨lam, ⟨hlam0, hlam1⟩, hz_eq.symm⟩
    have hSub₁ : convC₁ ⊆ convC := by
      apply convexHull_mono
      intro p hp
      exact List.take_subset (d + 1) C hp
    have hSub₂ : convC₂ ⊆ convC := by
      apply convexHull_mono
      intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨m, hm, rfl⟩
      rw [hC₂Get m hm]
      exact List.getElem_mem _
    have hc₀_mem₁ : c₀ ∈ C₁ := by
      have h := List.getElem_mem (l := C₁) (n := 0) (by omega)
      rwa [hC₁Get 0 (by omega)] at h
    have hcd_mem₁ : c_d ∈ C₁ := by
      have h := List.getElem_mem (l := C₁) (n := d) (by omega)
      rwa [hC₁Get d (by omega)] at h
    have hc₀_mem₂ : c₀ ∈ C₂ := by
      have h := List.getElem_mem (l := C₂) (n := 0) (by omega)
      rw [hC₂Get 0 (by omega), hGetEq C (ϕ 0) 0 (hϕ_lt 0 (by omega)) h0 (by dsimp [ϕ])] at h
      exact h
    have hcd_mem₂ : c_d ∈ C₂ := by
      have h := List.getElem_mem (l := C₂) (n := 1) (by omega)
      rw [hC₂Get 1 (by omega), hGetEq C (ϕ 1) d (hϕ_lt 1 (by omega)) hd (by simp [ϕ])] at h
      exact h
    have hSeg₁ : segment ℝ c₀ c_d ⊆ convC₁ :=
      segment_subset_convexHull hc₀_mem₁ hcd_mem₁
    have hSeg₂ : segment ℝ c₀ c_d ⊆ convC₂ :=
      segment_subset_convexHull hc₀_mem₂ hcd_mem₂
    have hInter : convC₁ ∩ convC₂ = segment ℝ c₀ c_d := by
      apply Set.Subset.antisymm
      · intro p hp
        have hpC : p ∈ convC := hSub₁ hp.1
        have hCol : det2D (c_d - c₀) (p - c₀) = 0 :=
          le_antisymm (hHalf₁ p hp.1) (hHalf₂ p hp.2)
        exact hZeroSeg p hpC hCol
      · exact Set.subset_inter hSeg₁ hSeg₂
    have hOneSide : ∀ (H G : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ),
        Convex ℝ H → Convex ℝ G →
        (∀ x y : ℝ × ℝ, ∀ a b : ℝ, a + b = 1 → g (a • x + b • y) = a * g x + b * g y) →
        (∀ m ∈ H, g m = 0 → m ∈ G) →
        ∀ x ∈ H, (g x ≤ 0 → x ∈ G) →
        ∀ y ∈ H, (g y ≤ 0 → y ∈ G) →
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        g (a • x + b • y) ≤ 0 → a • x + b • y ∈ G := by
      intro H G g hH hG hg_aff hZeroG
      have hMixed : ∀ x y : ℝ × ℝ, x ∈ H → y ∈ H → x ∈ G →
          g x ≤ 0 → 0 < g y →
          ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
          a * g x + b * g y ≤ 0 → a • x + b • y ∈ G := by
        intro x y hxH hyH hxG hgx hgy a b ha hb hab hgz
        by_cases hgx0 : g x = 0
        · rw [hgx0, mul_zero, zero_add] at hgz
          have hb0 : b = 0 := by nlinarith
          have ha1 : a = 1 := by linarith
          simpa [ha1, hb0] using hxG
        · have hgx_lt : g x < 0 := lt_of_le_of_ne hgx hgx0
          let d_xy : ℝ := g y - g x
          have hd_xy : 0 < d_xy := by dsimp [d_xy]; linarith
          let t_star : ℝ := -g x / d_xy
          have ht_pos : 0 < t_star := div_pos (neg_pos.mpr hgx_lt) hd_xy
          have h1t_eq : 1 - t_star = g y / d_xy := by
            dsimp only [t_star]
            field_simp [ne_of_gt hd_xy]
            dsimp [d_xy]
            ring
          have h1t_pos : 0 < 1 - t_star := by
            rw [h1t_eq]
            exact div_pos hgy hd_xy
          let m_star : ℝ × ℝ := (1 - t_star) • x + t_star • y
          have hmH : m_star ∈ H :=
            hH hxH hyH (le_of_lt h1t_pos) (le_of_lt ht_pos) (by ring)
          have hgm : g m_star = 0 := by
            dsimp [m_star]
            rw [hg_aff x y (1 - t_star) t_star (by ring), h1t_eq]
            dsimp only [t_star]
            field_simp [ne_of_gt hd_xy]
            ring
          have hmG : m_star ∈ G := hZeroG m_star hmH hgm
          let s : ℝ := b / t_star
          have hs_nonneg : 0 ≤ s := div_nonneg hb (le_of_lt ht_pos)
          have hst : s * t_star = b := div_mul_cancel₀ b (ne_of_gt ht_pos)
          have hs_mul : s * (-g x) = b * d_xy := by
            calc s * (-g x) = s * (t_star * d_xy) := by
                  dsimp only [t_star]
                  rw [div_mul_cancel₀ _ (ne_of_gt hd_xy)]
              _ = (s * t_star) * d_xy := by ring
              _ = b * d_xy := by rw [hst]
          have h1s_mul : (1 - s) * (-g x) = -g x - b * d_xy := by
            linear_combination -hs_mul
          have hnum_nonneg : 0 ≤ -g x - b * d_xy := by
            dsimp [d_xy]
            nlinarith
          have h1s_nonneg : 0 ≤ 1 - s := by
            have hprod : 0 ≤ (1 - s) * (-g x) := by linarith
            exact nonneg_of_mul_nonneg_left hprod (neg_pos.mpr hgx_lt)
          have ha_eq : a = (1 - s) + s * (1 - t_star) := by
            calc a = 1 - b := by linarith
              _ = 1 - s * t_star := by rw [← hst]
              _ = (1 - s) + s * (1 - t_star) := by ring
          have hcomb : a • x + b • y = (1 - s) • x + s • m_star := by
            rw [ha_eq, ← hst]
            ext <;> simp [m_star] <;> ring
          rw [hcomb]
          exact hG hxG hmG h1s_nonneg hs_nonneg (by ring)
      intro x hxH hx y hyH hy a b ha hb hab hgz_comb
      have hgz : a * g x + b * g y ≤ 0 := by
        rwa [hg_aff x y a b hab] at hgz_comb
      rcases le_or_gt (g x) 0 with hgx | hgx
      · rcases le_or_gt (g y) 0 with hgy | hgy
        · exact hG (hx hgx) (hy hgy) ha hb hab
        · exact hMixed x y hxH hyH (hx hgx) hgx hgy a b ha hb hab hgz
      · rcases le_or_gt (g y) 0 with hgy | hgy
        · rw [add_comm (a • x) (b • y)]
          exact hMixed y x hyH hxH (hy hgy) hgy hgx b a hb ha (by linarith) (by linarith)
        · exfalso
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rw [hb1] at hgz
            linarith
          · have h1 : 0 < a * g x := mul_pos ha_pos hgx
            have h2 : 0 ≤ b * g y := mul_nonneg hb (le_of_lt hgy)
            linarith
    let ell : ℝ × ℝ → ℝ := fun p => det2D (c_d - c₀) (p - c₀)
    let S_good : Set (ℝ × ℝ) :=
      {p | p ∈ convC ∧ (ell p ≤ 0 → p ∈ convC₁) ∧ (0 ≤ ell p → p ∈ convC₂)}
    have hConvS : Convex ℝ S_good := by
      intro x hx y hy a b ha hb hab
      refine ⟨convex_convexHull ℝ {p | p ∈ C} hx.1 hy.1 ha hb hab, ?_, ?_⟩
      · intro hz_le
        exact hOneSide convC convC₁ ell
          (convex_convexHull ℝ _) (convex_convexHull ℝ _)
          (fun p q α β hαβ => hDetAffComb (c_d - c₀) c₀ p q α β hαβ)
          (fun m hm h0_m => hSeg₁ (hZeroSeg m hm h0_m))
          x hx.1 hx.2.1 y hy.1 hy.2.1 a b ha hb hab hz_le
      · intro hz_ge
        have hz_neg : -ell (a • x + b • y) ≤ 0 := by linarith
        exact hOneSide convC convC₂ (fun p => -ell p)
          (convex_convexHull ℝ _) (convex_convexHull ℝ _)
          (fun p q α β hαβ => by
            dsimp [ell]
            rw [hDetAffComb (c_d - c₀) c₀ p q α β hαβ]
            ring)
          (fun m hm h0_m => hSeg₂ (hZeroSeg m hm (by dsimp [ell] at h0_m; linarith)))
          x hx.1 (fun h => hx.2.2 (by linarith))
          y hy.1 (fun h => hy.2.2 (by linarith))
          a b ha hb hab hz_neg
    have hSubS : {p : ℝ × ℝ | p ∈ C} ⊆ S_good := by
      intro p hp
      have hpC : p ∈ convC := subset_convexHull ℝ {q | q ∈ C} hp
      rcases List.mem_iff_getElem.mp hp with ⟨m, hm, rfl⟩
      by_cases hmd : m ≤ d
      · have hp_mem₁ : C[m]'hm ∈ C₁ := by
          have h := List.getElem_mem (l := C₁) (n := m) (by omega)
          rwa [hC₁Get m (by omega)] at h
        have hp₁ : C[m]'hm ∈ convC₁ := subset_convexHull ℝ {q | q ∈ C₁} hp_mem₁
        have hle : ell (C[m]'hm) ≤ 0 := hHalf₁ _ hp₁
        refine ⟨hpC, fun _ => hp₁, ?_⟩
        intro hge
        exact hSeg₂ (hZeroSeg _ hpC (le_antisymm hle hge))
      · have hp_mem₂ : C[m]'hm ∈ C₂ := by
          have hk : m - d + 1 < C₂.length := by omega
          have h := List.getElem_mem (l := C₂) (n := m - d + 1) hk
          rwa [hC₂Get (m - d + 1) hk,
               hGetEq C (ϕ (m - d + 1)) m (hϕ_lt _ hk) hm (by dsimp [ϕ]; omega)] at h
        have hp₂ : C[m]'hm ∈ convC₂ := subset_convexHull ℝ {q | q ∈ C₂} hp_mem₂
        have hge : 0 ≤ ell (C[m]'hm) := hHalf₂ _ hp₂
        refine ⟨hpC, ?_, fun _ => hp₂⟩
        intro hle
        exact hSeg₁ (hZeroSeg _ hpC (le_antisymm hle hge))
    have hHullS : convC ⊆ S_good := convexHull_min hSubS hConvS
    have hMemHalf₁ : ∀ p ∈ convC, det2D (c_d - c₀) (p - c₀) ≤ 0 → p ∈ convC₁ := by
      intro p hp hle
      exact (hHullS hp).2.1 hle
    have hUnion : convC₁ ∪ convC₂ = convC := by
      apply Set.Subset.antisymm
      · exact Set.union_subset hSub₁ hSub₂
      · intro p hp
        rcases le_total (ell p) 0 with hle | hge
        · exact Or.inl ((hHullS hp).2.1 hle)
        · exact Or.inr ((hHullS hp).2.2 hge)
    exact ⟨hHalf₁, hHalf₂, hMemHalf₁, hInter, hUnion⟩


theorem convex_homeo_base_paste_and_rotate : (∀ (Q C : List (ℝ × ℝ)) (hQ : Q.length = 3) (hC : C.length = 3),
      (0 : ℝ) < det2D (Q[1]'(by omega) - Q[0]'(by omega)) (Q[2]'(by omega) - Q[0]'(by omega)) →
      StrictConvexCCW C →
      ∃ uTris Φ,
        ConvexHomeoData Q C [(Q[0]'(by omega), Q[1]'(by omega), Q[2]'(by omega))] uTris Φ) ∧
    (∀ (Q' C' : List (ℝ × ℝ)) (d : ℕ)
        (tris₁ tris₂ uTris₁ uTris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ),
      C'.length = Q'.length → 2 ≤ d → d + 2 ≤ Q'.length →
      ∀ (h0Q : 0 < Q'.length) (hdQ : d < Q'.length)
        (h0C : 0 < C'.length) (hdC : d < C'.length),
        let q₀ := Q'[0]'h0Q
        let q_d := Q'[d]'hdQ
        let c₀ := C'[0]'h0C
        let c_d := C'[d]'hdC
        let Q₁ := chordPolyLeft Q' d
        let Q₂ := chordPolyRight Q' d
        let C₁ := chordPolyLeft C' d
        let C₂ := chordPolyRight C' d
        let convC' := convexHull ℝ {p | p ∈ C'}
        let convC₁ := convexHull ℝ {p | p ∈ C₁}
        let convC₂ := convexHull ℝ {p | p ∈ C₂}
        (∀ p ∈ convC₁, det2D (c_d - c₀) (p - c₀) ≤ 0) →
        (∀ p ∈ convC₂, (0 : ℝ) ≤ det2D (c_d - c₀) (p - c₀)) →
        (∀ p ∈ convC', det2D (c_d - c₀) (p - c₀) ≤ 0 → p ∈ convC₁) →
        convC₁ ∩ convC₂ = segment ℝ c₀ c_d →
        convC₁ ∪ convC₂ = convC' →
        (⋃ t ∈ tris₁, triHull2D t) ∩ (⋃ t ∈ tris₂, triHull2D t) = segment ℝ q₀ q_d →
        ConvexHomeoData Q₁ C₁ tris₁ uTris₁ Φ₁ →
        ConvexHomeoData Q₂ C₂ tris₂ uTris₂ Φ₂ →
        ∃ uTris Φ, ConvexHomeoData Q' C' (tris₁ ++ tris₂) uTris Φ) ∧
    (∀ (Q C : List (ℝ × ℝ)) (u : ℕ),
      3 ≤ Q.length → C.length = Q.length → u < Q.length →
      ∀ tris uTris Φ,
        ConvexHomeoData (rotList2D Q u) (rotList2D C u) tris uTris Φ →
        ConvexHomeoData Q C tris uTris Φ) ∧
    (∀ (Q : List (ℝ × ℝ)) tris uTris Φ,
      ConvexHomeoData Q (parabolaPoly Q.length) tris uTris Φ →
      ParabolaHomeoData Q tris uTris Φ) :=
by
  have getElem_eq_of_idx : ∀ {α : Type} (L : List α) {i j : ℕ} (h : i = j)
      (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj := by
    rintro α L i _ rfl hi hj
    rfl
  have hEdgeSetFromAff : ∀ (Q C : List (ℝ × ℝ)) (Φ : ℝ × ℝ → ℝ × ℝ),
      C.length = Q.length →
      (∀ i : Fin Q.length, ∀ hiC : i.val < C.length, ∀ hjC : (i.val + 1) % Q.length < C.length,
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          Φ ((1 - α) • C[i.val]'hiC + α • C[(i.val + 1) % Q.length]'hjC) =
            (1 - α) • Q[i.val]'i.isLt +
              α • Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) →
      Φ '' polyEdgeSet2D C = polyEdgeSet2D Q := by
    intro Q C Φ hCLen hEdgeAff
    ext y
    simp only [polyEdgeSet2D, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, ⟨iC, hx⟩, rfl⟩
      let iQ : Fin Q.length := ⟨iC.val, hCLen ▸ iC.isLt⟩
      have hj_eq : (iC.val + 1) % C.length = (iQ.val + 1) % Q.length :=
        congrArg ((iC.val + 1) % ·) hCLen
      have hiC' : iQ.val < C.length := iC.isLt
      have hjC' : (iQ.val + 1) % Q.length < C.length := by
        rw [← hj_eq]
        exact Nat.mod_lt _ (Nat.zero_lt_of_lt iC.isLt)
      rw [segment_eq_image ℝ] at hx
      rcases hx with ⟨α, hα, rfl⟩
      have hc0 : C[iC.val]'iC.isLt = C[iQ.val]'hiC' := rfl
      have hc1 :
          C[(iC.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iC.isLt)) =
            C[(iQ.val + 1) % Q.length]'hjC' :=
        getElem_eq_of_idx C hj_eq _ _
      rw [hc0, hc1, hEdgeAff iQ hiC' hjC' α hα]
      refine ⟨iQ, ?_⟩
      rw [segment_eq_image ℝ]
      exact ⟨α, hα, rfl⟩
    · rintro ⟨iQ, hy⟩
      rw [segment_eq_image ℝ] at hy
      rcases hy with ⟨α, hα, rfl⟩
      let iC : Fin C.length := ⟨iQ.val, hCLen.symm ▸ iQ.isLt⟩
      have hj_eq : (iC.val + 1) % C.length = (iQ.val + 1) % Q.length :=
        congrArg ((iQ.val + 1) % ·) hCLen
      have hiC' : iQ.val < C.length := iC.isLt
      have hjC' : (iQ.val + 1) % Q.length < C.length := by
        rw [← hj_eq]
        exact Nat.mod_lt _ (Nat.zero_lt_of_lt iC.isLt)
      refine ⟨(1 - α) • C[iQ.val]'hiC' + α • C[(iQ.val + 1) % Q.length]'hjC', ?_,
        hEdgeAff iQ hiC' hjC' α hα⟩
      refine ⟨iC, ?_⟩
      have hc0 : C[iC.val]'iC.isLt = C[iQ.val]'hiC' := rfl
      have hc1 :
          C[(iC.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iC.isLt)) =
            C[(iQ.val + 1) % Q.length]'hjC' :=
        getElem_eq_of_idx C hj_eq _ _
      rw [hc0, hc1, segment_eq_image ℝ]
      exact ⟨α, hα, rfl⟩
  have hCombInHull : ∀ (L : List (ℝ × ℝ)) {a b : ℝ × ℝ},
      a ∈ L → b ∈ L → ∀ {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
      (1 - α) • a + α • b ∈ convexHull ℝ {p | p ∈ L} := by
    intro L a b ha hb α hα
    have haH : a ∈ convexHull ℝ {p | p ∈ L} := subset_convexHull ℝ {p | p ∈ L} ha
    have hbH : b ∈ convexHull ℝ {p | p ∈ L} := subset_convexHull ℝ {p | p ∈ L} hb
    have hseg : (1 - α) • a + α • b ∈ segment ℝ a b := by
      rw [segment_eq_image ℝ]
      exact ⟨α, hα, rfl⟩
    exact (convex_convexHull ℝ {p | p ∈ L}).segment_subset haH hbH hseg
  have hAffBij : ∀ (a00 a01 a10 a11 d0 d1 : ℝ),
      a00 * a11 - a01 * a10 ≠ 0 →
      Function.Bijective
        (fun p : ℝ × ℝ => (a00 * p.1 + a01 * p.2 + d0, a10 * p.1 + a11 * p.2 + d1)) := by
    intro a00 a01 a10 a11 d0 d1 hdet
    let det : ℝ := a00 * a11 - a01 * a10
    have hdet' : det ≠ 0 := hdet
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y =>
        ((a11 * (y.1 - d0) - a01 * (y.2 - d1)) / det,
         (-a10 * (y.1 - d0) + a00 * (y.2 - d1)) / det),
       ?_, ?_⟩
    · intro p
      ext <;> dsimp only <;> rw [div_eq_iff hdet'] <;> dsimp [det] <;> ring
    · intro y
      ext <;> dsimp only
      · apply mul_right_cancel₀ hdet'
        rw [add_mul, add_mul, mul_assoc a00, div_mul_cancel₀ _ hdet',
          mul_assoc a01, div_mul_cancel₀ _ hdet']
        dsimp [det]
        ring
      · apply mul_right_cancel₀ hdet'
        rw [add_mul, add_mul, mul_assoc a10, div_mul_cancel₀ _ hdet',
          mul_assoc a11, div_mul_cancel₀ _ hdet']
        dsimp [det]
        ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · 
    intro Q C hQ hC hDetQ hCCW
    rcases Q with _ | ⟨q₀, _ | ⟨q₁, _ | ⟨q₂, _ | _⟩⟩⟩ <;> try simp at hQ
    rcases C with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩⟩ <;> try simp at hC
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hDetQ ⊢
    have hΔQ : (0 : ℝ) < det2D (q₁ - q₀) (q₂ - q₀) := hDetQ
    have hΔC : (0 : ℝ) < det2D (c₁ - c₀) (c₂ - c₀) :=
      hCCW 0 1 2 (by omega) (by omega) (by simp)
    have hΔC_ne : det2D (c₁ - c₀) (c₂ - c₀) ≠ 0 := ne_of_gt hΔC
    let u1 : ℝ × ℝ := c₁ - c₀
    let u2 : ℝ × ℝ := c₂ - c₀
    let v1 : ℝ × ℝ := q₁ - q₀
    let v2 : ℝ × ℝ := q₂ - q₀
    let ΔC : ℝ := det2D u1 u2
    have hΔC_ne' : ΔC ≠ 0 := hΔC_ne
    let m00 : ℝ := (v1.1 * u2.2 - v2.1 * u1.2) / ΔC
    let m01 : ℝ := (-v1.1 * u2.1 + v2.1 * u1.1) / ΔC
    let m10 : ℝ := (v1.2 * u2.2 - v2.2 * u1.2) / ΔC
    let m11 : ℝ := (-v1.2 * u2.1 + v2.2 * u1.1) / ΔC
    let b0 : ℝ := q₀.1 - m00 * c₀.1 - m01 * c₀.2
    let b1 : ℝ := q₀.2 - m10 * c₀.1 - m11 * c₀.2
    let L_lin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun p => (m00 * p.1 + m01 * p.2, m10 * p.1 + m11 * p.2)
      map_add' := fun p q => by ext <;> dsimp <;> ring
      map_smul' := fun r p => by ext <;> dsimp <;> ring
    }
    let Φ_aff : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
      L_lin.toAffineMap + AffineMap.const ℝ (ℝ × ℝ) (b0, b1)
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p => Φ_aff p
    have hΦ_eval : ∀ p : ℝ × ℝ,
        Φ p = (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1) := by
      intro p
      ext <;> simp [Φ, Φ_aff, L_lin]
    have hm0_u1 : m00 * u1.1 + m01 * u1.2 = v1.1 := by
      dsimp only [m00, m01]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔC_ne']
      dsimp [ΔC, det2D]
      ring
    have hm1_u1 : m10 * u1.1 + m11 * u1.2 = v1.2 := by
      dsimp only [m10, m11]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔC_ne']
      dsimp [ΔC, det2D]
      ring
    have hm0_u2 : m00 * u2.1 + m01 * u2.2 = v2.1 := by
      dsimp only [m00, m01]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔC_ne']
      dsimp [ΔC, det2D]
      ring
    have hm1_u2 : m10 * u2.1 + m11 * u2.2 = v2.2 := by
      dsimp only [m10, m11]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔC_ne']
      dsimp [ΔC, det2D]
      ring
    have hDetM_mul : (m00 * m11 - m01 * m10) * ΔC = det2D v1 v2 := by
      calc (m00 * m11 - m01 * m10) * ΔC
          = (m00 * u1.1 + m01 * u1.2) * (m10 * u2.1 + m11 * u2.2) -
              (m00 * u2.1 + m01 * u2.2) * (m10 * u1.1 + m11 * u1.2) := by
            dsimp [ΔC, det2D]
            ring
        _ = det2D v1 v2 := by
            rw [hm0_u1, hm1_u2, hm0_u2, hm1_u1]
            dsimp [det2D]
            ring
    have hDetM_eq : m00 * m11 - m01 * m10 = det2D v1 v2 / ΔC :=
      eq_div_of_mul_eq hΔC_ne' hDetM_mul
    have hDetM_pos : (0 : ℝ) < m00 * m11 - m01 * m10 := by
      rw [hDetM_eq]
      exact div_pos hΔQ hΔC
    have hc₀ : Φ c₀ = q₀ := by
      rw [hΦ_eval]
      ext <;> dsimp [b0, b1] <;> ring
    have hc₁ : Φ c₁ = q₁ := by
      rw [hΦ_eval]
      ext
      · calc m00 * c₁.1 + m01 * c₁.2 + b0
            = q₀.1 + (m00 * u1.1 + m01 * u1.2) := by dsimp [b0, u1]; ring
          _ = q₁.1 := by rw [hm0_u1]; dsimp [v1]; ring
      · calc m10 * c₁.1 + m11 * c₁.2 + b1
            = q₀.2 + (m10 * u1.1 + m11 * u1.2) := by dsimp [b1, u1]; ring
          _ = q₁.2 := by rw [hm1_u1]; dsimp [v1]; ring
    have hc₂ : Φ c₂ = q₂ := by
      rw [hΦ_eval]
      ext
      · calc m00 * c₂.1 + m01 * c₂.2 + b0
            = q₀.1 + (m00 * u2.1 + m01 * u2.2) := by dsimp [b0, u2]; ring
          _ = q₂.1 := by rw [hm0_u2]; dsimp [v2]; ring
      · calc m10 * c₂.1 + m11 * c₂.2 + b1
            = q₀.2 + (m10 * u2.1 + m11 * u2.2) := by dsimp [b1, u2]; ring
          _ = q₂.2 := by rw [hm1_u2]; dsimp [v2]; ring
    have hΦ_vert : ∀ (k : ℕ) (hkC : k < [c₀, c₁, c₂].length) (hkQ : k < [q₀, q₁, q₂].length),
        Φ ([c₀, c₁, c₂][k]'hkC) = [q₀, q₁, q₂][k]'hkQ := by
      intro k hkC hkQ
      rcases k with _ | _ | _ | k
      · exact hc₀
      · exact hc₁
      · exact hc₂
      · simp at hkC; omega
    have hΦ_comb : ∀ (x y : ℝ × ℝ) (α : ℝ),
        Φ ((1 - α) • x + α • y) = (1 - α) • Φ x + α • Φ y := by
      intro x y α
      ext <;> simp [hΦ_eval] <;> ring
    have hImgTri : Φ '' triHull2D (c₀, c₁, c₂) = triHull2D (q₀, q₁, q₂) := by
      change (⇑Φ_aff) '' convexHull ℝ ({c₀, c₁, c₂} : Set (ℝ × ℝ)) =
        convexHull ℝ ({q₀, q₁, q₂} : Set (ℝ × ℝ))
      rw [Φ_aff.image_convexHull]
      have hSetImg : (⇑Φ_aff) '' ({c₀, c₁, c₂} : Set (ℝ × ℝ)) = ({q₀, q₁, q₂} : Set (ℝ × ℝ)) := by
        simp [Set.image_insert_eq, Set.image_singleton, show ⇑Φ_aff = Φ from rfl, hc₀, hc₁, hc₂]
      rw [hSetImg]
    have hSetC : {p : ℝ × ℝ | p ∈ [c₀, c₁, c₂]} = ({c₀, c₁, c₂} : Set (ℝ × ℝ)) := by
      ext p
      simp
    have hBijGlobal : Function.Bijective Φ := by
      have hfun : Φ = fun p : ℝ × ℝ =>
          (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1) := by
        funext p
        exact hΦ_eval p
      rw [hfun]
      exact hAffBij m00 m01 m10 m11 b0 b1 (ne_of_gt hDetM_pos)
    have hEdgeAff3 :
        ∀ i : Fin [q₀, q₁, q₂].length,
          ∀ hiC : i.val < [c₀, c₁, c₂].length,
          ∀ hjC : (i.val + 1) % [q₀, q₁, q₂].length < [c₀, c₁, c₂].length,
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            Φ ((1 - α) • [c₀, c₁, c₂][i.val]'hiC +
                α • [c₀, c₁, c₂][(i.val + 1) % [q₀, q₁, q₂].length]'hjC) =
              (1 - α) • [q₀, q₁, q₂][i.val]'i.isLt +
                α • [q₀, q₁, q₂][(i.val + 1) % [q₀, q₁, q₂].length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) := by
      intro i hiC hjC α _
      rw [hΦ_comb, hΦ_vert i.val hiC i.isLt,
        hΦ_vert ((i.val + 1) % [q₀, q₁, q₂].length) hjC (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))]
    refine ⟨[(c₀, c₁, c₂)], Φ, ?_⟩
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, hEdgeAff3⟩
    · rw [hSetC]
      simp [triHull2D]
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      exact ⟨by simp, by simp, by simp, hΔQ⟩
    · intro u hu
      simp only [List.mem_singleton] at hu
      subst hu
      exact hΔC
    · have hDom : convexHull ℝ {p | p ∈ [c₀, c₁, c₂]} = triHull2D (c₀, c₁, c₂) := by
        rw [hSetC, triHull2D]
      have hCod : (⋃ t ∈ [(q₀, q₁, q₂)], triHull2D t) = triHull2D (q₀, q₁, q₂) := by
        simp
      rw [hDom, hCod]
      refine ⟨?_, hBijGlobal.injective.injOn, ?_⟩
      · intro p hp
        rw [← hImgTri]
        exact Set.mem_image_of_mem Φ hp
      · rw [Set.SurjOn, hImgTri]
    · exact hEdgeSetFromAff [q₀, q₁, q₂] [c₀, c₁, c₂] Φ rfl hEdgeAff3
    · intro k hk
      dsimp only
      have hu0 : [(c₀, c₁, c₂)][k.val]'hk = (c₀, c₁, c₂) := by simp
      have ht0 : [(q₀, q₁, q₂)][k.val]'k.isLt = (q₀, q₁, q₂) := by simp
      rw [hu0, ht0]
      exact ⟨hImgTri, m00, m01, m10, m11, b0, b1, hDetM_pos, fun p _ => hΦ_eval p⟩
  · 
    intro Q' C' d tris₁ tris₂ uTris₁ uTris₂ Φ₁ Φ₂ hCLen hd2 hd2Q h0Q hdQ h0C hdC
    dsimp only
    intro hHalf₁ hHalf₂ hMemHalf₁ hInterC hUnionC hInterD hHomeo₁ hHomeo₂
    classical
    have hLeftLen : ∀ (L : List (ℝ × ℝ)), d < L.length → (chordPolyLeft L d).length = d + 1 := by
      intro L hdL
      simp [chordPolyLeft]
      omega
    have hLeftGet : ∀ (L : List (ℝ × ℝ)) (k : ℕ)
        (hk : k < (chordPolyLeft L d).length) (hkL : k < L.length),
        (chordPolyLeft L d)[k]'hk = L[k]'hkL := by
      intro L k hk hkL
      simp [chordPolyLeft]
    have hLeftMem : ∀ (L : List (ℝ × ℝ)) {p : ℝ × ℝ}, p ∈ chordPolyLeft L d → p ∈ L := by
      intro L p hp
      exact List.mem_of_mem_take hp
    have hRightLen : ∀ (L : List (ℝ × ℝ)),
        0 < L.length → (chordPolyRight L d).length = L.length - d + 1 := by
      rintro (_ | ⟨x₀, xs⟩) h0L
      · simp at h0L
      · simp [chordPolyRight]
    have hRightGet0 : ∀ (L : List (ℝ × ℝ)) (h0L : 0 < L.length)
        (h0R : 0 < (chordPolyRight L d).length),
        (chordPolyRight L d)[0]'h0R = L[0]'h0L := by
      rintro (_ | ⟨x₀, xs⟩) h0L h0R
      · simp at h0L
      · rfl
    have hRightGetSucc : ∀ (L : List (ℝ × ℝ)) (h0L : 0 < L.length) (k : ℕ)
        (hkR : k + 1 < (chordPolyRight L d).length) (hdk : d + k < L.length),
        (chordPolyRight L d)[k + 1]'hkR = L[d + k]'hdk := by
      rintro (_ | ⟨x₀, xs⟩) h0L k hkR hdk
      · simp at h0L
      · simp only [chordPolyRight, List.getElem_cons_succ, List.getElem_drop]
    have hRightMem : ∀ (L : List (ℝ × ℝ)) {p : ℝ × ℝ}, p ∈ chordPolyRight L d → p ∈ L := by
      rintro (_ | ⟨x₀, xs⟩) p hp
      · simp [chordPolyRight] at hp
      · simp only [chordPolyRight, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact List.mem_cons_self
        · exact List.mem_of_mem_drop hp
    let q₀ := Q'[0]'h0Q
    let q_d := Q'[d]'hdQ
    let c₀ := C'[0]'h0C
    let c_d := C'[d]'hdC
    let Q₁ := chordPolyLeft Q' d
    let Q₂ := chordPolyRight Q' d
    let C₁ := chordPolyLeft C' d
    let C₂ := chordPolyRight C' d
    let convC' := convexHull ℝ {p | p ∈ C'}
    let convC₁ := convexHull ℝ {p | p ∈ C₁}
    let convC₂ := convexHull ℝ {p | p ∈ C₂}
    have hQ₁Len : Q₁.length = d + 1 := hLeftLen Q' hdQ
    have hC₁Len : C₁.length = d + 1 := hLeftLen C' hdC
    have hQ₂Len : Q₂.length = Q'.length - d + 1 := hRightLen Q' h0Q
    have hC₂Len : C₂.length = C'.length - d + 1 := hRightLen C' h0C
    rcases hHomeo₁ with ⟨_, hLenU₁, hCovU₁, hTris₁, hUTris₁, hBij₁, _, hCell₁, hEdge₁⟩
    rcases hHomeo₂ with ⟨_, hLenU₂, hCovU₂, hTris₂, hUTris₂, hBij₂, _, hCell₂, hEdge₂⟩
    let Φ : ℝ × ℝ → ℝ × ℝ := fun p =>
      if det2D (c_d - c₀) (p - c₀) ≤ 0 then Φ₁ p else Φ₂ p
    have hSeam₁ : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Φ₁ ((1 - α) • c₀ + α • c_d) = (1 - α) • q₀ + α • q_d := by
      intro α hα
      let i₁ : Fin Q₁.length := ⟨d, by omega⟩
      have hmod₁ : (i₁.val + 1) % Q₁.length = 0 := by
        dsimp [i₁]
        rw [hQ₁Len, Nat.mod_self]
      have hiC₁ : i₁.val < C₁.length := by dsimp [i₁]; omega
      have hjC₁ : (i₁.val + 1) % Q₁.length < C₁.length := by rw [hmod₁]; omega
      let β : ℝ := 1 - α
      have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
      have h := hEdge₁ i₁ hiC₁ hjC₁ β hβ
      dsimp only at h
      have hc_i : C₁[i₁.val]'hiC₁ = c_d := hLeftGet C' d hiC₁ hdC
      have hc_j : C₁[(i₁.val + 1) % Q₁.length]'hjC₁ = c₀ := by
        have h0C₁ : 0 < C₁.length := by omega
        exact (getElem_eq_of_idx C₁ hmod₁ hjC₁ h0C₁).trans (hLeftGet C' 0 h0C₁ h0C)
      have hq_i : Q₁[i₁.val]'i₁.isLt = q_d := hLeftGet Q' d i₁.isLt hdQ
      have hq_j :
          Q₁[(i₁.val + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) = q₀ := by
        have h0Q₁ : 0 < Q₁.length := by omega
        exact (getElem_eq_of_idx Q₁ hmod₁ _ h0Q₁).trans (hLeftGet Q' 0 h0Q₁ h0Q)
      rw [hc_i, hc_j, hq_i, hq_j] at h
      have hswapC : (1 - β) • c_d + β • c₀ = (1 - α) • c₀ + α • c_d := by
        ext <;> simp [β] <;> ring
      have hswapQ : (1 - β) • q_d + β • q₀ = (1 - α) • q₀ + α • q_d := by
        ext <;> simp [β] <;> ring
      rw [← hswapC, h, hswapQ]
    have hSeam₂ : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Φ₂ ((1 - α) • c₀ + α • c_d) = (1 - α) • q₀ + α • q_d := by
      intro α hα
      let i₂ : Fin Q₂.length := ⟨0, by omega⟩
      have hmod₂ : (i₂.val + 1) % Q₂.length = 1 := by
        dsimp [i₂]
        exact Nat.mod_eq_of_lt (by omega)
      have hiC₂ : i₂.val < C₂.length := by dsimp [i₂]; omega
      have hjC₂ : (i₂.val + 1) % Q₂.length < C₂.length := by rw [hmod₂]; omega
      have h := hEdge₂ i₂ hiC₂ hjC₂ α hα
      dsimp only at h
      have hc_i : C₂[i₂.val]'hiC₂ = c₀ := hRightGet0 C' h0C hiC₂
      have hc_j : C₂[(i₂.val + 1) % Q₂.length]'hjC₂ = c_d := by
        have h1C₂ : 0 + 1 < C₂.length := by omega
        have hd0 : d + 0 < C'.length := by omega
        exact (getElem_eq_of_idx C₂ hmod₂ hjC₂ h1C₂).trans
          ((hRightGetSucc C' h0C 0 h1C₂ hd0).trans (getElem_eq_of_idx C' (by omega) hd0 hdC))
      have hq_i : Q₂[i₂.val]'i₂.isLt = q₀ := hRightGet0 Q' h0Q i₂.isLt
      have hq_j :
          Q₂[(i₂.val + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) = q_d := by
        have h1Q₂ : 0 + 1 < Q₂.length := by omega
        have hd0 : d + 0 < Q'.length := by omega
        exact (getElem_eq_of_idx Q₂ hmod₂ _ h1Q₂).trans
          ((hRightGetSucc Q' h0Q 0 h1Q₂ hd0).trans (getElem_eq_of_idx Q' (by omega) hd0 hdQ))
      rw [hc_i, hc_j, hq_i, hq_j] at h
      exact h
    have hEq₁ : ∀ p ∈ convC₁, Φ p = Φ₁ p := by
      intro p hp
      dsimp only [Φ]
      split_ifs with hle
      · rfl
      · exact False.elim (hle (hHalf₁ p hp))
    have hEq₂ : ∀ p ∈ convC₂, Φ p = Φ₂ p := by
      intro p hp
      dsimp only [Φ]
      split_ifs with hle
      · have hp' : p ∈ convC' := by
          change p ∈ convexHull ℝ {p | p ∈ C'}
          rw [← hUnionC]
          exact Or.inr hp
        have hp₁ : p ∈ convC₁ := hMemHalf₁ p hp' hle
        have hp_seg : p ∈ segment ℝ c₀ c_d := hInterC ▸ ⟨hp₁, hp⟩
        rw [segment_eq_image ℝ] at hp_seg
        rcases hp_seg with ⟨α, hα, rfl⟩
        rw [hSeam₁ α hα, hSeam₂ α hα]
      · rfl
    have hCross : ∀ x ∈ convC₁, ∀ y ∈ convC₂, Φ₁ x = Φ₂ y → x = y := by
      intro x hx y hy hxy
      have hxD₁ : Φ₁ x ∈ ⋃ t ∈ tris₁, triHull2D t := hBij₁.mapsTo hx
      have hyD₂ : Φ₁ x ∈ ⋃ t ∈ tris₂, triHull2D t := hxy ▸ hBij₂.mapsTo hy
      have hq_seg : Φ₁ x ∈ segment ℝ q₀ q_d := hInterD ▸ ⟨hxD₁, hyD₂⟩
      rw [segment_eq_image ℝ] at hq_seg
      rcases hq_seg with ⟨α, hα, hq_eq⟩
      dsimp only at hq_eq
      let p_α : ℝ × ℝ := (1 - α) • c₀ + α • c_d
      have hp_seg : p_α ∈ segment ℝ c₀ c_d := by
        rw [segment_eq_image ℝ]
        exact ⟨α, hα, rfl⟩
      have hp_inter : p_α ∈ convC₁ ∩ convC₂ := hInterC.symm ▸ hp_seg
      have hx_eq : x = p_α :=
        hBij₁.injOn hx hp_inter.1 (by rw [hSeam₁ α hα, hq_eq])
      have hy_eq : y = p_α :=
        hBij₂.injOn hy hp_inter.2 (by rw [hSeam₂ α hα, hq_eq, hxy])
      exact hx_eq.trans hy_eq.symm
    have hBiUnionAppend : ∀ (L₁ L₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        (⋃ w ∈ L₁ ++ L₂, triHull2D w) = (⋃ w ∈ L₁, triHull2D w) ∪ (⋃ w ∈ L₂, triHull2D w) := by
      intro L₁ L₂
      ext p
      simp only [List.mem_append, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨w, hw | hw, hp⟩
        · exact Or.inl ⟨w, hw, hp⟩
        · exact Or.inr ⟨w, hw, hp⟩
      · rintro (⟨w, hw, hp⟩ | ⟨w, hw, hp⟩)
        · exact ⟨w, Or.inl hw, hp⟩
        · exact ⟨w, Or.inr hw, hp⟩
    have hEdgeAff' :
        ∀ i : Fin Q'.length, ∀ hiC : i.val < C'.length,
          ∀ hjC : (i.val + 1) % Q'.length < C'.length,
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            Φ ((1 - α) • C'[i.val]'hiC + α • C'[(i.val + 1) % Q'.length]'hjC) =
              (1 - α) • Q'[i.val]'i.isLt +
                α • Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) := by
      intro i hiC hjC α hα
      by_cases hi : i.val < d
      · let i₁ : Fin Q₁.length := ⟨i.val, by omega⟩
        have hmodQ₁ : (i₁.val + 1) % Q₁.length = i.val + 1 := by
          dsimp [i₁]
          exact Nat.mod_eq_of_lt (by omega)
        have hmodQ' : (i.val + 1) % Q'.length = i.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hiC₁ : i₁.val < C₁.length := by dsimp [i₁]; omega
        have hjC₁ : (i₁.val + 1) % Q₁.length < C₁.length := by rw [hmodQ₁]; omega
        have hc_i : C₁[i₁.val]'hiC₁ = C'[i.val]'hiC := hLeftGet C' i.val hiC₁ hiC
        have hc_j : C₁[(i₁.val + 1) % Q₁.length]'hjC₁ = C'[(i.val + 1) % Q'.length]'hjC := by
          have hi1C₁ : i.val + 1 < C₁.length := by omega
          have hi1C' : i.val + 1 < C'.length := by omega
          exact (getElem_eq_of_idx C₁ hmodQ₁ hjC₁ hi1C₁).trans
            ((hLeftGet C' (i.val + 1) hi1C₁ hi1C').trans
              (getElem_eq_of_idx C' hmodQ'.symm hi1C' hjC))
        have hq_i : Q₁[i₁.val]'i₁.isLt = Q'[i.val]'i.isLt := hLeftGet Q' i.val i₁.isLt i.isLt
        have hq_j :
            Q₁[(i₁.val + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) =
              Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) := by
          have hi1Q₁ : i.val + 1 < Q₁.length := by omega
          have hi1Q' : i.val + 1 < Q'.length := by omega
          exact (getElem_eq_of_idx Q₁ hmodQ₁ _ hi1Q₁).trans
            ((hLeftGet Q' (i.val + 1) hi1Q₁ hi1Q').trans
              (getElem_eq_of_idx Q' hmodQ'.symm hi1Q' _))
        rw [← hc_i, ← hc_j, ← hq_i, ← hq_j]
        have hp_in :
            (1 - α) • C₁[i₁.val]'hiC₁ + α • C₁[(i₁.val + 1) % Q₁.length]'hjC₁ ∈ convC₁ :=
          hCombInHull C₁ (List.getElem_mem _) (List.getElem_mem _) hα
        rw [hEq₁ _ hp_in]
        exact hEdge₁ i₁ hiC₁ hjC₁ α hα
      · have hdi : d ≤ i.val := Nat.le_of_not_lt hi
        let k : ℕ := i.val - d
        let m : ℕ := k + 1
        have hdk_eq : d + k = i.val := by omega
        have hmQ₂ : m < Q₂.length := by dsimp [m, k]; omega
        let i₂ : Fin Q₂.length := ⟨m, hmQ₂⟩
        have hiC₂ : i₂.val < C₂.length := by dsimp [i₂, m, k]; omega
        have hjC₂ : (i₂.val + 1) % Q₂.length < C₂.length := by
          have : (i₂.val + 1) % Q₂.length < Q₂.length := Nat.mod_lt _ (by omega)
          omega
        have hc_i : C₂[i₂.val]'hiC₂ = C'[i.val]'hiC := by
          have hdkC : d + k < C'.length := by omega
          exact (hRightGetSucc C' h0C k hiC₂ hdkC).trans
            (getElem_eq_of_idx C' hdk_eq hdkC hiC)
        have hq_i : Q₂[i₂.val]'i₂.isLt = Q'[i.val]'i.isLt := by
          have hdkQ : d + k < Q'.length := by omega
          exact (hRightGetSucc Q' h0Q k i₂.isLt hdkQ).trans
            (getElem_eq_of_idx Q' hdk_eq hdkQ i.isLt)
        have hc_j : C₂[(i₂.val + 1) % Q₂.length]'hjC₂ = C'[(i.val + 1) % Q'.length]'hjC := by
          by_cases hi1 : i.val + 1 < Q'.length
          · have hmodQ₂ : (i₂.val + 1) % Q₂.length = (k + 1) + 1 := by
              dsimp [i₂, m, k]
              exact Nat.mod_eq_of_lt (by omega)
            have hmodQ' : (i.val + 1) % Q'.length = d + (k + 1) := by
              rw [Nat.mod_eq_of_lt hi1]
              omega
            have hk1C₂ : (k + 1) + 1 < C₂.length := by omega
            have hdk1C : d + (k + 1) < C'.length := by omega
            exact (getElem_eq_of_idx C₂ hmodQ₂ hjC₂ hk1C₂).trans
              ((hRightGetSucc C' h0C (k + 1) hk1C₂ hdk1C).trans
                (getElem_eq_of_idx C' hmodQ'.symm hdk1C hjC))
          · have hi1_eq : i.val + 1 = Q'.length := by omega
            have hm1_eq : i₂.val + 1 = Q₂.length := by dsimp [i₂, m, k]; omega
            have hmodQ₂ : (i₂.val + 1) % Q₂.length = 0 := by rw [hm1_eq, Nat.mod_self]
            have hmodQ' : (i.val + 1) % Q'.length = 0 := by rw [hi1_eq, Nat.mod_self]
            have h0C₂ : 0 < C₂.length := by omega
            exact (getElem_eq_of_idx C₂ hmodQ₂ hjC₂ h0C₂).trans
              ((hRightGet0 C' h0C h0C₂).trans (getElem_eq_of_idx C' hmodQ'.symm h0C hjC))
        have hq_j :
            Q₂[(i₂.val + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) =
              Q'[(i.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) := by
          by_cases hi1 : i.val + 1 < Q'.length
          · have hmodQ₂ : (i₂.val + 1) % Q₂.length = (k + 1) + 1 := by
              dsimp [i₂, m, k]
              exact Nat.mod_eq_of_lt (by omega)
            have hmodQ' : (i.val + 1) % Q'.length = d + (k + 1) := by
              rw [Nat.mod_eq_of_lt hi1]
              omega
            have hk1Q₂ : (k + 1) + 1 < Q₂.length := by omega
            have hdk1Q : d + (k + 1) < Q'.length := by omega
            exact (getElem_eq_of_idx Q₂ hmodQ₂ _ hk1Q₂).trans
              ((hRightGetSucc Q' h0Q (k + 1) hk1Q₂ hdk1Q).trans
                (getElem_eq_of_idx Q' hmodQ'.symm hdk1Q _))
          · have hi1_eq : i.val + 1 = Q'.length := by omega
            have hm1_eq : i₂.val + 1 = Q₂.length := by dsimp [i₂, m, k]; omega
            have hmodQ₂ : (i₂.val + 1) % Q₂.length = 0 := by rw [hm1_eq, Nat.mod_self]
            have hmodQ' : (i.val + 1) % Q'.length = 0 := by rw [hi1_eq, Nat.mod_self]
            have h0Q₂ : 0 < Q₂.length := by omega
            exact (getElem_eq_of_idx Q₂ hmodQ₂ _ h0Q₂).trans
              ((hRightGet0 Q' h0Q h0Q₂).trans (getElem_eq_of_idx Q' hmodQ'.symm h0Q _))
        rw [← hc_i, ← hc_j, ← hq_i, ← hq_j]
        have hp_in :
            (1 - α) • C₂[i₂.val]'hiC₂ + α • C₂[(i₂.val + 1) % Q₂.length]'hjC₂ ∈ convC₂ :=
          hCombInHull C₂ (List.getElem_mem _) (List.getElem_mem _) hα
        rw [hEq₂ _ hp_in]
        exact hEdge₂ i₂ hiC₂ hjC₂ α hα
    refine ⟨uTris₁ ++ uTris₂, Φ, ?_⟩
    refine ⟨hCLen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hEdgeAff'⟩
    · rw [List.length_append, List.length_append, hLenU₁, hLenU₂]
    · rw [hBiUnionAppend, hCovU₁, hCovU₂, hUnionC]
    · intro t ht
      rw [List.mem_append] at ht
      rcases ht with ht₁ | ht₂
      · obtain ⟨h1, h2, h3, hdet⟩ := hTris₁ t ht₁
        exact ⟨hLeftMem Q' h1, hLeftMem Q' h2, hLeftMem Q' h3, hdet⟩
      · obtain ⟨h1, h2, h3, hdet⟩ := hTris₂ t ht₂
        exact ⟨hRightMem Q' h1, hRightMem Q' h2, hRightMem Q' h3, hdet⟩
    · intro u hu
      rw [List.mem_append] at hu
      rcases hu with hu₁ | hu₂
      · exact hUTris₁ u hu₁
      · exact hUTris₂ u hu₂
    · refine ⟨?_, ?_, ?_⟩
      · intro p hp
        change Φ p ∈ ⋃ t ∈ tris₁ ++ tris₂, triHull2D t
        rw [hBiUnionAppend]
        rw [← hUnionC] at hp
        rcases hp with hp₁ | hp₂
        · rw [hEq₁ p hp₁]
          exact Or.inl (hBij₁.mapsTo hp₁)
        · rw [hEq₂ p hp₂]
          exact Or.inr (hBij₂.mapsTo hp₂)
      · intro x hx y hy hxy
        rw [← hUnionC] at hx hy
        rcases hx with hx₁ | hx₂ <;> rcases hy with hy₁ | hy₂
        · rw [hEq₁ x hx₁, hEq₁ y hy₁] at hxy
          exact hBij₁.injOn hx₁ hy₁ hxy
        · rw [hEq₁ x hx₁, hEq₂ y hy₂] at hxy
          exact hCross x hx₁ y hy₂ hxy
        · rw [hEq₂ x hx₂, hEq₁ y hy₁] at hxy
          exact (hCross y hy₁ x hx₂ hxy.symm).symm
        · rw [hEq₂ x hx₂, hEq₂ y hy₂] at hxy
          exact hBij₂.injOn hx₂ hy₂ hxy
      · intro q hq
        rw [hBiUnionAppend] at hq
        rcases hq with hq₁ | hq₂
        · obtain ⟨x, hx₁, rfl⟩ := hBij₁.surjOn hq₁
          exact ⟨x, hUnionC ▸ Or.inl hx₁, hEq₁ x hx₁⟩
        · obtain ⟨x, hx₂, rfl⟩ := hBij₂.surjOn hq₂
          exact ⟨x, hUnionC ▸ Or.inr hx₂, hEq₂ x hx₂⟩
    · exact hEdgeSetFromAff Q' C' Φ hCLen hEdgeAff'
    · intro k hk
      dsimp only
      by_cases hk₁ : k.val < tris₁.length
      · have hku₁ : k.val < uTris₁.length := hLenU₁ ▸ hk₁
        have hu_eq : (uTris₁ ++ uTris₂)[k.val]'hk = uTris₁[k.val]'hku₁ := by
          simp [hku₁]
        have ht_eq : (tris₁ ++ tris₂)[k.val]'k.isLt = tris₁[k.val]'hk₁ := by
          simp [hk₁]
        rw [hu_eq, ht_eq]
        have hEqOn₁ : Set.EqOn Φ Φ₁ (triHull2D (uTris₁[k.val]'hku₁)) := by
          intro p hp
          apply hEq₁
          change p ∈ convexHull ℝ {p | p ∈ chordPolyLeft C' d}
          rw [← hCovU₁]
          exact Set.mem_biUnion (List.getElem_mem _) hp
        obtain ⟨hImg₁, m00, m01, m10, m11, b0, b1, hDet, hAff₁⟩ := hCell₁ ⟨k.val, hk₁⟩ hku₁
        refine ⟨hEqOn₁.image_eq.trans hImg₁, m00, m01, m10, m11, b0, b1, hDet, ?_⟩
        intro p hp
        exact (hEqOn₁ hp).trans (hAff₁ p hp)
      · have hku₁ : ¬ k.val < uTris₁.length := by omega
        have hk_lt : k.val < tris₁.length + tris₂.length := by
          simpa only [List.length_append] using k.isLt
        have hku_lt : k.val < uTris₁.length + uTris₂.length := by
          simpa only [List.length_append] using hk
        let j : ℕ := k.val - tris₁.length
        have hj_t : j < tris₂.length := by dsimp [j]; omega
        have hj_u : j < uTris₂.length := by dsimp [j]; omega
        have hsub_u : k.val - uTris₁.length < uTris₂.length := by omega
        have hu_eq : (uTris₁ ++ uTris₂)[k.val]'hk = uTris₂[j]'hj_u := by
          have h1 : (uTris₁ ++ uTris₂)[k.val]'hk = uTris₂[k.val - uTris₁.length]'hsub_u := by
            simp [List.getElem_append, hku₁]
          exact h1.trans (getElem_eq_of_idx uTris₂ (by dsimp [j]; omega) hsub_u hj_u)
        have ht_eq : (tris₁ ++ tris₂)[k.val]'k.isLt = tris₂[j]'hj_t := by
          simp [List.getElem_append, hk₁, j]
        rw [hu_eq, ht_eq]
        have hEqOn₂ : Set.EqOn Φ Φ₂ (triHull2D (uTris₂[j]'hj_u)) := by
          intro p hp
          apply hEq₂
          change p ∈ convexHull ℝ {p | p ∈ chordPolyRight C' d}
          rw [← hCovU₂]
          exact Set.mem_biUnion (List.getElem_mem _) hp
        obtain ⟨hImg₂, m00, m01, m10, m11, b0, b1, hDet, hAff₂⟩ := hCell₂ ⟨j, hj_t⟩ hj_u
        refine ⟨hEqOn₂.image_eq.trans hImg₂, m00, m01, m10, m11, b0, b1, hDet, ?_⟩
        intro p hp
        exact (hEqOn₂ hp).trans (hAff₂ p hp)
  · 
    intro Q C u hLen3 hCLen hu tris uTris Φ hRot
    have hRotLen : ∀ (L : List (ℝ × ℝ)), u < L.length → (rotList2D L u).length = L.length := by
      intro L huL
      simp [rotList2D]
      omega
    have hRotMem : ∀ (L : List (ℝ × ℝ)) (p : ℝ × ℝ), p ∈ rotList2D L u ↔ p ∈ L := by
      intro L p
      rw [rotList2D, List.mem_append, or_comm, ← List.mem_append, List.take_append_drop]
    have hRotGet : ∀ (L : List (ℝ × ℝ)) (huL : u < L.length) (j : ℕ)
        (hjR : j < (rotList2D L u).length) (hjM : (u + j) % L.length < L.length),
        (rotList2D L u)[j]'hjR = L[(u + j) % L.length]'hjM := by
      intro L huL j hjR hjM
      have hjL : j < L.length := by rw [hRotLen L huL] at hjR; exact hjR
      by_cases hj : j < L.length - u
      · have h1 : (rotList2D L u)[j]'hjR = L[u + j]'(by omega) := by
          simp [rotList2D, hj]
        have hmod : u + j = (u + j) % L.length := (Nat.mod_eq_of_lt (by omega)).symm
        exact h1.trans (getElem_eq_of_idx L hmod _ hjM)
      · let k : ℕ := j - (L.length - u)
        have hkL : k < L.length := by dsimp [k]; omega
        have h1 : (rotList2D L u)[j]'hjR = L[k]'hkL := by
          simp [rotList2D, List.getElem_append, hj, k]
        have hmod : k = (u + j) % L.length := by
          have huj : u + j = k + L.length := by dsimp [k]; omega
          rw [huj, Nat.add_mod_right, Nat.mod_eq_of_lt hkL]
        exact h1.trans (getElem_eq_of_idx L hmod hkL hjM)
    have huC : u < C.length := hCLen ▸ hu
    have hSetC : {p : ℝ × ℝ | p ∈ rotList2D C u} = {p : ℝ × ℝ | p ∈ C} := by
      ext p
      exact hRotMem C p
    rcases hRot with ⟨_, hLenU, hCovU, hTris, hUTris, hBij, _, hCell, hEdgeRot⟩
    rw [hSetC] at hCovU hBij
    let M : ℕ := Q.length
    have hEdgeAff :
        ∀ i : Fin Q.length, ∀ hiC : i.val < C.length,
          ∀ hjC : (i.val + 1) % Q.length < C.length,
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            Φ ((1 - α) • C[i.val]'hiC + α • C[(i.val + 1) % Q.length]'hjC) =
              (1 - α) • Q[i.val]'i.isLt +
                α • Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) := by
      intro i hiC hjC α hα
      let j_val : ℕ := (i.val + M - u) % M
      have hj_lt : j_val < M := Nat.mod_lt _ (by dsimp [M]; omega)
      have h_uj : (u + j_val) % M = i.val := by
        by_cases hui : u ≤ i.val
        · let r : ℕ := i.val - u
          have hr_lt : r < M := by dsimp [r, M]; omega
          have hj_eq : j_val = r := by
            dsimp [j_val]
            rw [show i.val + M - u = r + M by dsimp [r, M]; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
          rw [hj_eq, show u + r = i.val by dsimp [r]; omega, Nat.mod_eq_of_lt i.isLt]
        · have hlt : i.val + M - u < M := by dsimp [M]; omega
          have hj_eq : j_val = i.val + M - u := Nat.mod_eq_of_lt hlt
          rw [hj_eq, show u + (i.val + M - u) = i.val + M by dsimp [M]; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have h_uj1 : (u + (j_val + 1) % M) % M = (i.val + 1) % M := by
        calc (u + (j_val + 1) % M) % M
            = (u % M + ((j_val + 1) % M) % M) % M := Nat.add_mod u ((j_val + 1) % M) M
          _ = (u % M + (j_val + 1) % M) % M := by rw [Nat.mod_mod]
          _ = (u + (j_val + 1)) % M := (Nat.add_mod u (j_val + 1) M).symm
          _ = (u + j_val + 1) % M := by rw [← Nat.add_assoc]
          _ = ((u + j_val) % M + 1 % M) % M := Nat.add_mod (u + j_val) 1 M
          _ = (i.val + 1 % M) % M := by rw [h_uj]
          _ = (i.val % M + 1 % M) % M :=
              congrArg (fun x => (x + 1 % M) % M) (Nat.mod_eq_of_lt i.isLt).symm
          _ = (i.val + 1) % M := (Nat.add_mod i.val 1 M).symm
      have hQ'Len : (rotList2D Q u).length = M := hRotLen Q hu
      have hC'Len : (rotList2D C u).length = M := (hRotLen C huC).trans hCLen
      let j : Fin (rotList2D Q u).length := ⟨j_val, hQ'Len.symm ▸ hj_lt⟩
      have hjC_rot : j.val < (rotList2D C u).length := by dsimp [j]; rw [hC'Len]; exact hj_lt
      have hj1C_rot : (j.val + 1) % (rotList2D Q u).length < (rotList2D C u).length := by
        dsimp [j]
        rw [hQ'Len, hC'Len]
        exact Nat.mod_lt _ (by dsimp [M]; omega)
      have h := hEdgeRot j hjC_rot hj1C_rot α hα
      dsimp only at h
      have hc_i : (rotList2D C u)[j.val]'hjC_rot = C[i.val]'hiC := by
        have hmC : (u + j_val) % C.length < C.length := by rw [hCLen, h_uj]; exact i.isLt
        have hidx : (u + j_val) % C.length = i.val := by rw [hCLen, h_uj]
        exact (hRotGet C huC j_val hjC_rot hmC).trans (getElem_eq_of_idx C hidx hmC hiC)
      have hc_j :
          (rotList2D C u)[(j.val + 1) % (rotList2D Q u).length]'hj1C_rot =
            C[(i.val + 1) % Q.length]'hjC := by
        have hmod_len : (j.val + 1) % (rotList2D Q u).length = (j_val + 1) % M := by
          dsimp [j]
          rw [hQ'Len]
        have hj1_lt_C' : (j_val + 1) % M < (rotList2D C u).length := by
          rw [hC'Len]
          exact Nat.mod_lt _ (by dsimp [M]; omega)
        have hmC : (u + (j_val + 1) % M) % C.length < C.length := by
          rw [hCLen, h_uj1]
          exact Nat.mod_lt _ (by dsimp [M]; omega)
        have hidx : (u + (j_val + 1) % M) % C.length = (i.val + 1) % Q.length := by
          rw [hCLen]
          exact h_uj1
        exact (getElem_eq_of_idx (rotList2D C u) hmod_len hj1C_rot hj1_lt_C').trans
          ((hRotGet C huC ((j_val + 1) % M) hj1_lt_C' hmC).trans
            (getElem_eq_of_idx C hidx hmC hjC))
      have hq_i : (rotList2D Q u)[j.val]'j.isLt = Q[i.val]'i.isLt := by
        have hmQ : (u + j_val) % Q.length < Q.length := by
          change (u + j_val) % M < M
          rw [h_uj]
          exact i.isLt
        exact (hRotGet Q hu j_val j.isLt hmQ).trans (getElem_eq_of_idx Q h_uj hmQ i.isLt)
      have hq_j :
          (rotList2D Q u)[(j.val + 1) % (rotList2D Q u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
            Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) := by
        have hmod_len : (j.val + 1) % (rotList2D Q u).length = (j_val + 1) % M := by
          dsimp [j]
          rw [hQ'Len]
        have hj1_lt_Q' : (j_val + 1) % M < (rotList2D Q u).length := by
          rw [hQ'Len]
          exact Nat.mod_lt _ (by dsimp [M]; omega)
        have hmQ : (u + (j_val + 1) % M) % Q.length < Q.length := by
          change (u + (j_val + 1) % M) % M < M
          rw [h_uj1]
          exact Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        exact (getElem_eq_of_idx (rotList2D Q u) hmod_len _ hj1_lt_Q').trans
          ((hRotGet Q hu ((j_val + 1) % M) hj1_lt_Q' hmQ).trans
            (getElem_eq_of_idx Q h_uj1 hmQ _))
      rw [hc_i, hc_j, hq_i, hq_j] at h
      exact h
    refine ⟨hCLen, hLenU, hCovU, ?_, hUTris, hBij,
      hEdgeSetFromAff Q C Φ hCLen hEdgeAff, hCell, hEdgeAff⟩
    intro t ht
    obtain ⟨h1, h2, h3, hdet⟩ := hTris t ht
    exact ⟨(hRotMem Q t.1).mp h1, (hRotMem Q t.2.1).mp h2, (hRotMem Q t.2.2).mp h3, hdet⟩
  · 
    intro Q tris uTris Φ hCH
    rcases hCH with ⟨hPLen, hLenU, hCovU, hTris, hUTris, hBij, hEdgeImg, hCell, hEdge⟩
    refine ⟨hLenU, hCovU, hTris, hUTris, hBij, hEdgeImg, hCell, ?_⟩
    intro i α hα
    have hiC : i.val < (parabolaPoly Q.length).length := by
      rw [hPLen]
      exact i.isLt
    have hjC : (i.val + 1) % Q.length < (parabolaPoly Q.length).length := by
      rw [hPLen]
      exact Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
    simpa [parabolaPoly] using hEdge i hiC hjC α hα


theorem meisters_polygon_triangulation_and_parabola_homeo (hWind : WindingEngineSpec)
    (Q : List (ℝ × ℝ))
    (hSimple : IsSimplePoly2D Q) :
    ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      PolyTriangulationData Q ε tris ∧
      (ε = 1 →
        ∃ (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
          ParabolaHomeoData Q tris uTris Φ) :=
by
  have hLenRot : ∀ (L : List (ℝ × ℝ)) (u : ℕ), u < L.length → (rotList2D L u).length = L.length := by
    intro L u hu
    simp [rotList2D]
    omega
  have hLenLeft : ∀ (L : List (ℝ × ℝ)) (d : ℕ), d < L.length → (chordPolyLeft L d).length = d + 1 := by
    intro L d hd
    simp [chordPolyLeft]
    omega
  have hLenRight : ∀ (L : List (ℝ × ℝ)) (d : ℕ),
      0 < L.length → d < L.length → (chordPolyRight L d).length = L.length - d + 1 := by
    rintro (_ | ⟨x₀, xs⟩) d h0 hd
    · simp at h0
    · simp [chordPolyRight]
  have hInd : ∀ M : ℕ, ∀ Q : List (ℝ × ℝ), Q.length = M → IsSimplePoly2D Q →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q ε tris ∧
        (ε = 1 → ∀ C : List (ℝ × ℝ), C.length = Q.length → StrictConvexCCW C →
          ∃ (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
            ConvexHomeoData Q C tris uTris Φ) := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro Q hQM hSimp
      have hLen3_le : 3 ≤ Q.length := hSimp.1
      by_cases hM3 : Q.length = 3
      · obtain ⟨ε, hPT⟩ := (base_merge_and_rotate_poly_triangulation hWind).1 Q hM3 hSimp
        refine ⟨ε, [(Q[0]'(by omega), Q[1]'(by omega), Q[2]'(by omega))], hPT, ?_⟩
        intro hε1 C hCLen hCCW
        have hC3 : C.length = 3 := hCLen.trans hM3
        have hTriMem :
            (Q[0]'(by omega), Q[1]'(by omega), Q[2]'(by omega)) ∈
              [(Q[0]'(by omega), Q[1]'(by omega), Q[2]'(by omega))] := by simp
        have hDetEps := (hPT.2.1 _ hTriMem).2.2.2
        have hDetPos : (0 : ℝ) < det2D (Q[1]'(by omega) - Q[0]'(by omega))
            (Q[2]'(by omega) - Q[0]'(by omega)) := by
          simpa [hε1] using hDetEps
        exact convex_homeo_base_paste_and_rotate.1 Q C hM3 hC3 hDetPos hCCW
      · have hLen4 : 4 ≤ Q.length := by omega
        obtain ⟨u, d, ε, hu, hd2, hdM, hε_cases, hSimp', hSimp₁, hSimp₂, hChordProps⟩ :=
          meisters_rotated_head_chord_split hWind Q hSimp hLen4
        let Q' := rotList2D Q u
        let Q₁ := chordPolyLeft Q' d
        let Q₂ := chordPolyRight Q' d
        have hQ'Len : Q'.length = Q.length := hLenRot Q u hu
        have h0Q' : 0 < Q'.length := by omega
        have hdQ' : d < Q'.length := by omega
        obtain ⟨hDisjOpen, hWRayOpen, ⟨x₁, hx₁_not, hx₁_w⟩, ⟨x₂, hx₂_not, hx₂_w⟩, hSep₁, hSep₂⟩ :=
          hChordProps h0Q' hdQ'
        have hQ₁Len : Q₁.length = d + 1 := hLenLeft Q' d hdQ'
        have hQ₂Len : Q₂.length = Q'.length - d + 1 := hLenRight Q' d h0Q' hdQ'
        have hLt₁ : Q₁.length < M := by omega
        have hLt₂ : Q₂.length < M := by omega
        obtain ⟨ε₁, tris₁, hPT₁, hCH₁⟩ := ih Q₁.length hLt₁ Q₁ rfl hSimp₁
        obtain ⟨ε₂, tris₂, hPT₂, hCH₂⟩ := ih Q₂.length hLt₂ Q₂ rfl hSimp₂
        have hε₁ : ε₁ = ε := by
          have hOr₁ := (hPT₁.2.2.2.2.1 x₁ hx₁_not).2
          rw [hx₁_w] at hOr₁
          rcases hε_cases with h1 | h1 <;> omega
        have hε₂ : ε₂ = ε := by
          have hOr₂ := (hPT₂.2.2.2.2.1 x₂ hx₂_not).2
          rw [hx₂_w] at hOr₂
          rcases hε_cases with h1 | h1 <;> omega
        rw [hε₁] at hPT₁ hCH₁
        rw [hε₂] at hPT₂ hCH₂
        have hd2Q' : d + 2 ≤ Q'.length := by omega
        obtain ⟨hPT', hInterD⟩ :=
          (base_merge_and_rotate_poly_triangulation hWind).2.1
            Q' d ε tris₁ tris₂ hd2 hd2Q' hε_cases hSimp' hSimp₁ hSimp₂
            h0Q' hdQ' hDisjOpen hWRayOpen hSep₁ hSep₂ hPT₁ hPT₂
        have hPT : PolyTriangulationData Q ε (tris₁ ++ tris₂) :=
          (base_merge_and_rotate_poly_triangulation hWind).2.2
            Q u hLen3_le hu ε (tris₁ ++ tris₂) hPT'
        refine ⟨ε, tris₁ ++ tris₂, hPT, ?_⟩
        intro hε1 C hCLen hCCW
        have huC : u < C.length := by omega
        let C' := rotList2D C u
        have hC'Len : C'.length = Q'.length := by
          rw [hLenRot C u huC, hQ'Len, hCLen]
        have hCCW' : StrictConvexCCW C' :=
          strict_convex_ccw_parabola_and_chord_hull_split.2.1 C u huC hCCW
        have hd2C' : d + 2 ≤ C'.length := by omega
        have h0C' : 0 < C'.length := by omega
        have hdC' : d < C'.length := by omega
        obtain ⟨hCCW₁, hCCW₂, hSplitProps⟩ :=
          strict_convex_ccw_parabola_and_chord_hull_split.2.2 C' d hd2 hd2C' hCCW'
        obtain ⟨hHalf₁, hHalf₂, hMemHalf₁, hInterC, hUnionC⟩ :=
          hSplitProps h0C' hdC'
        have hC₁Len : (chordPolyLeft C' d).length = Q₁.length := by
          rw [hLenLeft C' d hdC', hQ₁Len]
        have hC₂Len : (chordPolyRight C' d).length = Q₂.length := by
          rw [hLenRight C' d h0C' hdC', hQ₂Len, hC'Len]
        obtain ⟨uTris₁, Φ₁, hHomeo₁⟩ := hCH₁ hε1 (chordPolyLeft C' d) hC₁Len hCCW₁
        obtain ⟨uTris₂, Φ₂, hHomeo₂⟩ := hCH₂ hε1 (chordPolyRight C' d) hC₂Len hCCW₂
        obtain ⟨uTris, Φ, hHomeo'⟩ :=
          convex_homeo_base_paste_and_rotate.2.1
            Q' C' d tris₁ tris₂ uTris₁ uTris₂ Φ₁ Φ₂
            hC'Len hd2 hd2Q' h0Q' hdQ' h0C' hdC'
            hHalf₁ hHalf₂ hMemHalf₁ hInterC hUnionC hInterD hHomeo₁ hHomeo₂
        exact ⟨uTris, Φ,
          convex_homeo_base_paste_and_rotate.2.2.1
            Q C u hLen3_le hCLen hu (tris₁ ++ tris₂) uTris Φ hHomeo'⟩
  obtain ⟨ε, tris, hPT, hCH⟩ := hInd Q.length Q rfl hSimple
  refine ⟨ε, tris, hPT, ?_⟩
  intro hε1
  have hParabLen : (parabolaPoly Q.length).length = Q.length := by
    simp [parabolaPoly]
  have hParabCCW : StrictConvexCCW (parabolaPoly Q.length) :=
    strict_convex_ccw_parabola_and_chord_hull_split.1 Q.length
  obtain ⟨uTris, Φ, hConvHomeo⟩ := hCH hε1 (parabolaPoly Q.length) hParabLen hParabCCW
  exact ⟨uTris, Φ, convex_homeo_base_paste_and_rotate.2.2.2 Q tris uTris Φ hConvHomeo⟩

