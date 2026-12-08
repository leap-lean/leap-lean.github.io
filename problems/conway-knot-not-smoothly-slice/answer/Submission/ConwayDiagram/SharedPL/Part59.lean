import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part58

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem hinge_chart_edge_incidence_two (K : List (R3 × R3 × R3))
    (hConf : IsConformingTriList K)
    (hVertsUniq : ∀ t₁ ∈ K, ∀ t₂ ∈ K, surfTriVerts t₁ = surfTriVerts t₂ → t₁ = t₂)
    (t₀ : R3 × R3 × R3) (ht₀ : t₀ ∈ K)
    (a b p : R3) (ha : a ∈ surfTriVerts t₀) (hb : b ∈ surfTriVerts t₀)
    (hab : a ≠ b) (hp : p ∈ openSegment ℝ a b)
    (g : ℝ × ℝ → R3) (u₁ u₂_pos u₂_neg : R3) (δ_surf : ℝ)
    (hδ_surf : 0 < δ_surf)
    (hInjG : Set.InjOn g (closedSquare2 1))
    (hMapsG : Set.MapsTo g (closedSquare2 1) (surfCarrier K))
    (hG_pos : ∀ w : ℝ × ℝ, |w.1| ≤ 1 → 0 ≤ w.2 → w.2 ≤ 1 →
      g w = p + w.1 • u₁ + w.2 • u₂_pos)
    (hG_neg : ∀ w : ℝ × ℝ, |w.1| ≤ 1 → -1 ≤ w.2 → w.2 ≤ 0 →
      g w = p + w.1 • u₁ + w.2 • u₂_neg)
    (hSurjLoc : ∀ y ∈ surfCarrier K, ‖y - p‖ < δ_surf →
      ∃ w : ℝ × ℝ, |w.1| < 1 ∧ |w.2| < 1 ∧ g w = y) :
    ∃! t' : R3 × R3 × R3,
      t' ∈ K ∧ t' ≠ t₀ ∧ a ∈ surfTriVerts t' ∧ b ∈ surfTriVerts t' :=
by
  classical
  
  have hp_seg : p ∈ segment ℝ a b := openSegment_subset_segment ℝ a b hp
  obtain ⟨α₀, β₀, hα₀, hβ₀, hαβ₀, hp_eq⟩ := hp
  let d : R3 := b - a
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hdd_pos : 0 < inner ℝ d d :=
    lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hd_ne))
  have hdd_ne : inner ℝ d d ≠ 0 := ne_of_gt hdd_pos
  have hp_hull₀ : p ∈ surfTriHull t₀ := segment_subset_convexHull ha hb hp_seg
  let η₀ : ℝ := min α₀ β₀ / 2
  have hη₀_pos : 0 < η₀ := by
    dsimp only [η₀]
    linarith [lt_min hα₀ hβ₀]
  have hSegLineInCarrier : ∀ μ : ℝ, |μ| ≤ η₀ → p + μ • d ∈ surfCarrier K := by
    intro μ hμ
    rcases abs_le.mp hμ with ⟨hμ_lo, hμ_hi⟩
    have hle1 : η₀ ≤ α₀ / 2 := by dsimp only [η₀]; linarith [min_le_left α₀ β₀]
    have hle2 : η₀ ≤ β₀ / 2 := by dsimp only [η₀]; linarith [min_le_right α₀ β₀]
    have hseg_μ : p + μ • d ∈ segment ℝ a b := by
      refine ⟨α₀ - μ, β₀ + μ, by linarith, by linarith, by linarith, ?_⟩
      dsimp only [d]
      rw [← hp_eq]
      module
    exact Set.mem_biUnion ht₀ (segment_subset_convexHull ha hb hseg_μ)

  have hAffCollinear : ∀ (u v w : R3) (r : ℝ),
      u = (1 - r) • v + r • w → Collinear ℝ ({u, v, w} : Set R3) := by
    intro u v w r hu
    have hv_mem : v ∈ ({u, v, w} : Set R3) := by simp
    rw [collinear_iff_of_mem hv_mem]
    refine ⟨w - v, ?_⟩
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨r, ?_⟩
      rw [vadd_eq_add, hu]
      module
    · exact ⟨0, by simp [vadd_eq_add]⟩
    · refine ⟨1, ?_⟩
      rw [one_smul, vadd_eq_add]
      abel

  have hThirdVert : ∀ t ∈ K, a ∈ surfTriVerts t → b ∈ surfTriVerts t →
      ∃ c : R3, c ≠ a ∧ c ≠ b ∧ surfTriVerts t = ({a, b, c} : Set R3) := by
    rintro ⟨q₁, q₂, q₃⟩ ht ha_t hb_t
    have hnc : ¬ Collinear ℝ (surfTriVerts (q₁, q₂, q₃)) := hConf.2.1 (q₁, q₂, q₃) ht
    have hEx : ∃ c : R3, surfTriVerts (q₁, q₂, q₃) = ({a, b, c} : Set R3) := by
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at ha_t hb_t
      rcases ha_t with ha1 | ha2 | ha3 <;> rcases hb_t with hb1 | hb2 | hb3
      · exact absurd (ha1.trans hb1.symm) hab
      · exact ⟨q₃, by ext z; simp [surfTriVerts, ha1, hb2]⟩
      · exact ⟨q₂, by ext z; simp [surfTriVerts, ha1, hb3]; tauto⟩
      · exact ⟨q₃, by ext z; simp [surfTriVerts, ha2, hb1]; tauto⟩
      · exact absurd (ha2.trans hb2.symm) hab
      · exact ⟨q₁, by ext z; simp [surfTriVerts, ha2, hb3]; tauto⟩
      · exact ⟨q₂, by ext z; simp [surfTriVerts, ha3, hb1]; tauto⟩
      · exact ⟨q₁, by ext z; simp [surfTriVerts, ha3, hb2]; tauto⟩
      · exact absurd (ha3.trans hb3.symm) hab
    obtain ⟨c, hc_eq⟩ := hEx
    refine ⟨c, ?_, ?_, hc_eq⟩
    · intro hca
      apply hnc
      rw [hc_eq, hca]
      refine Collinear.subset ?_ (collinear_pair ℝ a b)
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto
    · intro hcb
      apply hnc
      rw [hc_eq, hcb]
      refine Collinear.subset ?_ (collinear_pair ℝ a b)
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto

  have hBary3 : ∀ (u v w z : R3),
      z ∈ convexHull ℝ ({u, v, w} : Set R3) ↔
        ∃ w₁ w₂ w₃ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
          z = w₁ • u + w₂ • v + w₃ • w := by
    intro u v w z
    let B : Set R3 := {x : R3 | ∃ w₁ w₂ w₃ : ℝ,
      0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧ x = w₁ • u + w₂ • v + w₃ • w}
    have hSub : ({u, v, w} : Set R3) ⊆ B := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    have hConvB : Convex ℝ B := by
      rintro x ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, hxsum, rfl⟩
             y ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, hysum, rfl⟩ α β hα hβ hαβ
      refine ⟨α * x₁ + β * y₁, α * x₂ + β * y₂, α * x₃ + β * y₃,
        by positivity, by positivity, by positivity, ?_, ?_⟩
      · calc (α * x₁ + β * y₁) + (α * x₂ + β * y₂) + (α * x₃ + β * y₃)
            = α * (x₁ + x₂ + x₃) + β * (y₁ + y₂ + y₃) := by ring
          _ = α * 1 + β * 1 := by rw [hxsum, hysum]
          _ = 1 := by linarith
      · module
    constructor
    · intro hz
      exact convexHull_min hSub hConvB hz
    · rintro ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hwsum, rfl⟩
      have hConvH : Convex ℝ (convexHull ℝ ({u, v, w} : Set R3)) := convex_convexHull ℝ _
      have huH : u ∈ convexHull ℝ ({u, v, w} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hvH : v ∈ convexHull ℝ ({u, v, w} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hwH : w ∈ convexHull ℝ ({u, v, w} : Set R3) := subset_convexHull ℝ _ (by simp)
      rcases lt_or_eq_of_le (add_nonneg hw₂ hw₃) with hs_pos | hs_zero
      · let s : ℝ := w₂ + w₃
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        have hqH : (w₂ / s) • v + (w₃ / s) • w ∈ convexHull ℝ ({u, v, w} : Set R3) := by
          refine hConvH hvH hwH (div_nonneg hw₂ (le_of_lt hs_pos))
            (div_nonneg hw₃ (le_of_lt hs_pos)) ?_
          dsimp only [s]
          rw [← add_div, div_self hs_ne]
        have hzH : w₁ • u + s • ((w₂ / s) • v + (w₃ / s) • w) ∈
            convexHull ℝ ({u, v, w} : Set R3) :=
          hConvH huH hqH hw₁ (le_of_lt hs_pos) (by dsimp only [s]; linarith)
        have hEq : w₁ • u + s • ((w₂ / s) • v + (w₃ / s) • w) =
            w₁ • u + w₂ • v + w₃ • w := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne,
            mul_div_cancel₀ _ hs_ne, add_assoc]
        rwa [hEq] at hzH
      · have hw₂0 : w₂ = 0 := by linarith
        have hw₃0 : w₃ = 0 := by linarith
        have hw₁1 : w₁ = 1 := by linarith
        rw [hw₁1, hw₂0, hw₃0]
        simpa using huH

  
  obtain ⟨c₀, _, _, hVerts₀⟩ := hThirdVert t₀ ht₀ ha hb
  have hIncOfMemP : ∀ t ∈ K, p ∈ surfTriHull t → a ∈ surfTriVerts t ∧ b ∈ surfTriVerts t := by
    intro t ht hp_t
    have hp_inter : p ∈ surfTriHull t₀ ∩ surfTriHull t := ⟨hp_hull₀, hp_t⟩
    rw [hConf.2.2.2 t₀ ht₀ t ht] at hp_inter
    have hnc₀ : ¬ Collinear ℝ (surfTriVerts t₀) := hConf.2.1 t₀ ht₀
    refine ⟨?_, ?_⟩
    · by_contra ha_not
      have hsub : surfTriVerts t₀ ∩ surfTriVerts t ⊆ ({b, c₀} : Set R3) := by
        intro z ⟨hz₀, hzt⟩
        rw [hVerts₀] at hz₀
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₀ ⊢
        rcases hz₀ with rfl | hbc
        · exact absurd hzt ha_not
        · exact hbc
      have hp_bc : p ∈ segment ℝ b c₀ := by
        rw [← convexHull_pair (𝕜 := ℝ) b c₀]
        exact convexHull_mono hsub hp_inter
      rcases hp_bc with ⟨u, v, _, _, huv, hp_bc_eq⟩
      let r : ℝ := (u - β₀) / α₀
      have hα₀_ne : α₀ ≠ 0 := ne_of_gt hα₀
      have ha_aff : a = (1 - r) • c₀ + r • b := by
        have hsmul : α₀ • a = α₀ • ((1 - r) • c₀ + r • b) := by
          have hr1 : α₀ * r = u - β₀ := mul_div_cancel₀ (u - β₀) hα₀_ne
          have hr2 : α₀ * (1 - r) = v := by
            have h1 : α₀ * (1 - r) = α₀ - α₀ * r := by ring
            linarith
          calc α₀ • a = (α₀ • a + β₀ • b) - β₀ • b := by abel
            _ = (u • b + v • c₀) - β₀ • b := by rw [hp_eq, hp_bc_eq]
            _ = v • c₀ + (u - β₀) • b := by module
            _ = (α₀ * (1 - r)) • c₀ + (α₀ * r) • b := by rw [hr1, hr2]
            _ = α₀ • ((1 - r) • c₀ + r • b) := by rw [smul_add, smul_smul, smul_smul]
        exact (smul_right_inj hα₀_ne).mp hsmul
      have hcol := hAffCollinear a c₀ b r ha_aff
      have hset : ({a, c₀, b} : Set R3) = surfTriVerts t₀ := by
        rw [hVerts₀]; ext z; simp [or_comm]
      rw [hset] at hcol
      exact hnc₀ hcol
    · by_contra hb_not
      have hsub : surfTriVerts t₀ ∩ surfTriVerts t ⊆ ({a, c₀} : Set R3) := by
        intro z ⟨hz₀, hzt⟩
        rw [hVerts₀] at hz₀
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₀ ⊢
        rcases hz₀ with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hzt hb_not
        · exact Or.inr rfl
      have hp_ac : p ∈ segment ℝ a c₀ := by
        rw [← convexHull_pair (𝕜 := ℝ) a c₀]
        exact convexHull_mono hsub hp_inter
      rcases hp_ac with ⟨u, v, _, _, huv, hp_ac_eq⟩
      let r : ℝ := (u - α₀) / β₀
      have hβ₀_ne : β₀ ≠ 0 := ne_of_gt hβ₀
      have hb_aff : b = (1 - r) • c₀ + r • a := by
        have hsmul : β₀ • b = β₀ • ((1 - r) • c₀ + r • a) := by
          have hr1 : β₀ * r = u - α₀ := mul_div_cancel₀ (u - α₀) hβ₀_ne
          have hr2 : β₀ * (1 - r) = v := by
            have h1 : β₀ * (1 - r) = β₀ - β₀ * r := by ring
            linarith
          calc β₀ • b = (α₀ • a + β₀ • b) - α₀ • a := by abel
            _ = (u • a + v • c₀) - α₀ • a := by rw [hp_eq, hp_ac_eq]
            _ = v • c₀ + (u - α₀) • a := by module
            _ = (β₀ * (1 - r)) • c₀ + (β₀ * r) • a := by rw [hr1, hr2]
            _ = β₀ • ((1 - r) • c₀ + r • a) := by rw [smul_add, smul_smul, smul_smul]
        exact (smul_right_inj hβ₀_ne).mp hsmul
      have hcol := hAffCollinear b c₀ a r hb_aff
      have hset : ({b, c₀, a} : Set R3) = surfTriVerts t₀ := by
        rw [hVerts₀]; ext z; simp [or_comm, or_left_comm]
      rw [hset] at hcol
      exact hnc₀ hcol

  have hClosedHull : ∀ t : R3 × R3 × R3, IsClosed (surfTriHull t) := by
    intro t
    have hFin : (surfTriVerts t).Finite := by
      dsimp only [surfTriVerts]
      exact ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
    exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed
  have hClosedUnion : ∀ L : List (R3 × R3 × R3), IsClosed (⋃ t ∈ L, surfTriHull t) := by
    intro L
    induction L with
    | nil => simp
    | cons t ts ih =>
      have hEq : (⋃ x ∈ t :: ts, surfTriHull x) = surfTriHull t ∪ (⋃ x ∈ ts, surfTriHull x) := by
        ext z; simp
      rw [hEq]
      exact (hClosedHull t).union ih

  let K_non : List (R3 × R3 × R3) :=
    K.filter (fun t => @decide (¬ (a ∈ surfTriVerts t ∧ b ∈ surfTriVerts t))
      (Classical.propDecidable _))
  let C_far : Set R3 := ⋃ t ∈ K_non, surfTriHull t
  have hp_not_far : p ∉ C_far := by
    simp only [C_far, K_non, Set.mem_iUnion, List.mem_filter]
    rintro ⟨t, ⟨ht, hdec⟩, hpt⟩
    have hnot : ¬ (a ∈ surfTriVerts t ∧ b ∈ surfTriVerts t) :=
      @of_decide_eq_true (¬ (a ∈ surfTriVerts t ∧ b ∈ surfTriVerts t))
        (Classical.propDecidable _) hdec
    exact hnot (hIncOfMemP t ht hpt)
  obtain ⟨ε_far, hε_far, hBallFar⟩ :=
    Metric.isOpen_iff.mp (isOpen_compl_iff.mpr (hClosedUnion K_non)) p hp_not_far
  have hNearInEab : ∀ y ∈ surfCarrier K, ‖y - p‖ < ε_far →
      ∃ t ∈ K, a ∈ surfTriVerts t ∧ b ∈ surfTriVerts t ∧ y ∈ surfTriHull t := by
    intro y hy hnorm
    have hy_not_far : y ∉ C_far := by
      refine hBallFar ?_
      rwa [Metric.mem_ball, dist_eq_norm]
    simp only [surfCarrier, Set.mem_iUnion] at hy
    rcases hy with ⟨t, ht, hyt⟩
    by_cases hab_t : a ∈ surfTriVerts t ∧ b ∈ surfTriVerts t
    · exact ⟨t, ht, hab_t.1, hab_t.2, hyt⟩
    · exfalso
      apply hy_not_far
      simp only [C_far, K_non, Set.mem_iUnion, List.mem_filter]
      exact ⟨t, ⟨ht, @decide_eq_true _ (Classical.propDecidable _) hab_t⟩, hyt⟩

  have hInterPair : ∀ t₁ ∈ K, ∀ t₂ ∈ K, t₁ ≠ t₂ →
      a ∈ surfTriVerts t₁ → b ∈ surfTriVerts t₁ →
      a ∈ surfTriVerts t₂ → b ∈ surfTriVerts t₂ →
      surfTriHull t₁ ∩ surfTriHull t₂ = segment ℝ a b := by
    intro t₁ ht₁ t₂ ht₂ hne ha₁ hb₁ ha₂ hb₂
    obtain ⟨c₁, hc₁a, hc₁b, hv₁⟩ := hThirdVert t₁ ht₁ ha₁ hb₁
    obtain ⟨c₂, _, _, hv₂⟩ := hThirdVert t₂ ht₂ ha₂ hb₂
    have hc₁₂ : c₁ ≠ c₂ := by
      intro heq
      apply hne
      apply hVertsUniq t₁ ht₁ t₂ ht₂
      rw [hv₁, hv₂, heq]
    have hv_inter : surfTriVerts t₁ ∩ surfTriVerts t₂ = ({a, b} : Set R3) := by
      rw [hv₁, hv₂]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hz2⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rcases hz2 with h1 | h2 | h3
          · exact absurd h1 hc₁a
          · exact absurd h2 hc₁b
          · exact absurd h3 hc₁₂
      · rintro (rfl | rfl) <;> simp
    rw [hConf.2.2.2 t₁ ht₁ t₂ ht₂, hv_inter, convexHull_pair]

  have hFunnelList : ∀ (L : List (R3 × R3 × R3)) (P : Set R3),
      IsPreconnected P → P.Nonempty → Disjoint P (segment ℝ a b) →
      (∀ t ∈ L, t ∈ K ∧ a ∈ surfTriVerts t ∧ b ∈ surfTriVerts t) →
      P ⊆ (⋃ t ∈ L, surfTriHull t) →
      ∃ t ∈ L, P ⊆ surfTriHull t := by
    intro L
    induction L with
    | nil =>
      intro P _ ⟨y, hy⟩ _ _ hSub
      have hy_empty : y ∈ (⋃ t ∈ ([] : List (R3 × R3 × R3)), surfTriHull t) := hSub hy
      simp at hy_empty
    | cons t ts ih =>
      intro P hPre hNe hDisj hL hSub
      have ht_props := hL t List.mem_cons_self
      have hts_props : ∀ s ∈ ts, s ∈ K ∧ a ∈ surfTriVerts s ∧ b ∈ surfTriVerts s :=
        fun s hs => hL s (List.mem_cons_of_mem t hs)
      by_cases ht_in_ts : t ∈ ts
      · have hEqU : (⋃ x ∈ t :: ts, surfTriHull x) = (⋃ x ∈ ts, surfTriHull x) := by
          ext z; simp only [Set.mem_iUnion, List.mem_cons]
          constructor
          · rintro ⟨x, rfl | hx, hzx⟩
            · exact ⟨x, ht_in_ts, hzx⟩
            · exact ⟨x, hx, hzx⟩
          · rintro ⟨x, hx, hzx⟩
            exact ⟨x, Or.inr hx, hzx⟩
        rw [hEqU] at hSub
        obtain ⟨s, hs, hPs⟩ := ih P hPre hNe hDisj hts_props hSub
        exact ⟨s, List.mem_cons_of_mem t hs, hPs⟩
      · let U : Set R3 := surfTriHull t
        let V : Set R3 := ⋃ s ∈ ts, surfTriHull s
        have hSubUV : P ⊆ U ∪ V := by
          intro z hz
          have hz' := hSub hz
          simp only [Set.mem_iUnion, List.mem_cons] at hz'
          rcases hz' with ⟨s, rfl | hs, hzs⟩
          · exact Or.inl hzs
          · exact Or.inr (Set.mem_biUnion hs hzs)
        have hDisjP_UV : P ∩ (U ∩ V) = ∅ := by
          apply Set.Subset.antisymm _ (Set.empty_subset _)
          rintro z ⟨hzP, hzU, hzV⟩
          simp only [V, Set.mem_iUnion] at hzV
          rcases hzV with ⟨s, hs, hzs⟩
          have hne_ts : t ≠ s := fun heq => ht_in_ts (heq ▸ hs)
          have hs_props := hts_props s hs
          have hz_seg : z ∈ segment ℝ a b := by
            rw [← hInterPair t ht_props.1 s hs_props.1 hne_ts
              ht_props.2.1 ht_props.2.2 hs_props.2.1 hs_props.2.2]
            exact ⟨hzU, hzs⟩
          exact Set.disjoint_left.mp hDisj hzP hz_seg
        rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hPre)
            U V (hClosedHull t) (hClosedUnion ts) hSubUV hDisjP_UV with hPU | hPV
        · exact ⟨t, List.mem_cons_self, hPU⟩
        · obtain ⟨s, hs, hPs⟩ := ih P hPre hNe hDisj hts_props hPV
          exact ⟨s, List.mem_cons_of_mem t hs, hPs⟩

  have hFunnel : ∀ P : Set R3,
      IsPreconnected P → P.Nonempty → Disjoint P (segment ℝ a b) →
      (∀ y ∈ P, ∃ t ∈ K, a ∈ surfTriVerts t ∧ b ∈ surfTriVerts t ∧ y ∈ surfTriHull t) →
      ∃ t ∈ K, a ∈ surfTriVerts t ∧ b ∈ surfTriVerts t ∧ P ⊆ surfTriHull t := by
    intro P hPre hNe hDisj hCov
    let E_ab : List (R3 × R3 × R3) :=
      K.filter (fun t => @decide (a ∈ surfTriVerts t ∧ b ∈ surfTriVerts t)
        (Classical.propDecidable _))
    have hE_props : ∀ t ∈ E_ab, t ∈ K ∧ a ∈ surfTriVerts t ∧ b ∈ surfTriVerts t := by
      intro t ht
      rcases List.mem_filter.mp ht with ⟨htK, hdec⟩
      obtain ⟨ha_t, hb_t⟩ :=
        @of_decide_eq_true (a ∈ surfTriVerts t ∧ b ∈ surfTriVerts t)
          (Classical.propDecidable _) hdec
      exact ⟨htK, ha_t, hb_t⟩
    have hP_sub : P ⊆ ⋃ t ∈ E_ab, surfTriHull t := by
      intro y hy
      obtain ⟨t, htK, ha_t, hb_t, hyt⟩ := hCov y hy
      have htE : t ∈ E_ab :=
        List.mem_filter.mpr ⟨htK, @decide_eq_true _ (Classical.propDecidable _) ⟨ha_t, hb_t⟩⟩
      exact Set.mem_biUnion htE hyt
    obtain ⟨t, htE, hPt⟩ := hFunnelList E_ab P hPre hNe hDisj hE_props hP_sub
    obtain ⟨htK, ha_t, hb_t⟩ := hE_props t htE
    exact ⟨t, htK, ha_t, hb_t, hPt⟩

  
  have hTriProps : ∀ t ∈ K, a ∈ surfTriVerts t → b ∈ surfTriVerts t →
      (∀ δ : ℝ, 0 < δ → ∃ q ∈ surfTriHull t, ‖q - p‖ < δ ∧ q ∉ segment ℝ a b) ∧
      (∃ n : R3, n ≠ 0 ∧ inner ℝ n d = 0 ∧
        (∀ z ∈ surfTriHull t, 0 ≤ inner ℝ n (z - p)) ∧
        (∀ z ∈ surfTriHull t, z ∈ segment ℝ a b ↔ inner ℝ n (z - p) = 0) ∧
        (∀ z₁ ∈ surfTriHull t, ∀ z₂ ∈ surfTriHull t,
          inner ℝ (z₁ - p) d = inner ℝ (z₂ - p) d →
          inner ℝ n (z₁ - p) = inner ℝ n (z₂ - p) → z₁ = z₂)) := by
    intro t ht ha_t hb_t
    obtain ⟨c, _, _, hv_t⟩ := hThirdVert t ht ha_t hb_t
    let κ : ℝ := inner ℝ (c - a) d / inner ℝ d d
    let n : R3 := (c - a) - κ • d
    have hnd : inner ℝ n d = 0 := by
      dsimp only [n, κ]
      rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hdd_ne, sub_self]
    have hn_ne : n ≠ 0 := by
      intro hn0
      have hc_aff : c = (1 - κ) • a + κ • b := by
        have hsub0 : c - a = κ • d := sub_eq_zero.mp hn0
        calc c = a + (c - a) := by abel
          _ = a + κ • (b - a) := by rw [hsub0]
          _ = (1 - κ) • a + κ • b := by module
      have hcol := hAffCollinear c a b κ hc_aff
      have hset : ({c, a, b} : Set R3) = surfTriVerts t := by
        rw [hv_t]; ext z; simp [or_comm, or_left_comm]
      rw [hset] at hcol
      exact hConf.2.1 t ht hcol
    have hnn_pos : 0 < inner ℝ n n :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hn_ne))
    have hnn_ne : inner ℝ n n ≠ 0 := ne_of_gt hnn_pos
    have hDecomp : ∀ z ∈ surfTriHull t, ∃ w₁ w₂ w₃ : ℝ,
        0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
        z = w₁ • a + w₂ • b + w₃ • c ∧
        z - p = (w₂ + w₃ * κ - β₀) • d + w₃ • n := by
      intro z hz
      have hz' : z ∈ convexHull ℝ ({a, b, c} : Set R3) := by
        dsimp only [surfTriHull] at hz
        rwa [hv_t] at hz
      obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hwsum, hz_eq⟩ := (hBary3 a b c z).mp hz'
      refine ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hwsum, hz_eq, ?_⟩
      have hw₁_eq : w₁ = 1 - w₂ - w₃ := by linarith
      have hα₀_eq : α₀ = 1 - β₀ := by linarith
      rw [hz_eq, ← hp_eq, hw₁_eq, hα₀_eq]
      dsimp only [n, d]
      module
    have hNonnegN : ∀ z ∈ surfTriHull t, 0 ≤ inner ℝ n (z - p) := by
      intro z hz
      obtain ⟨_, _, w₃, _, _, hw₃, _, _, hzp⟩ := hDecomp z hz
      rw [hzp, inner_add_right, real_inner_smul_right, real_inner_smul_right, hnd,
        mul_zero, zero_add]
      exact mul_nonneg hw₃ (le_of_lt hnn_pos)
    have hSegIff : ∀ z ∈ surfTriHull t, z ∈ segment ℝ a b ↔ inner ℝ n (z - p) = 0 := by
      intro z hz
      constructor
      · rintro ⟨u, v, _, _, huv, rfl⟩
        have hu_eq : u = 1 - v := by linarith
        have hα₀_eq : α₀ = 1 - β₀ := by linarith
        have hdiff : (u • a + v • b) - p = (v - β₀) • d := by
          rw [← hp_eq, hu_eq, hα₀_eq]
          dsimp only [d]
          module
        rw [hdiff, real_inner_smul_right, hnd, mul_zero]
      · intro hiz0
        obtain ⟨w₁, w₂, w₃, hw₁, hw₂, _, hwsum, hz_eq, hzp⟩ := hDecomp z hz
        rw [hzp, inner_add_right, real_inner_smul_right, real_inner_smul_right, hnd,
          mul_zero, zero_add] at hiz0
        have hw₃0 : w₃ = 0 := (mul_eq_zero.mp hiz0).resolve_right hnn_ne
        refine ⟨w₁, w₂, hw₁, hw₂, by linarith, ?_⟩
        rw [hz_eq, hw₃0, zero_smul, add_zero]
    have hRecover : ∀ z ∈ surfTriHull t,
        z - p = (inner ℝ (z - p) d / inner ℝ d d) • d +
                (inner ℝ n (z - p) / inner ℝ n n) • n := by
      intro z hz
      obtain ⟨_, w₂, w₃, _, _, _, _, _, hzp⟩ := hDecomp z hz
      let ξ : ℝ := w₂ + w₃ * κ - β₀
      have hzp' : z - p = ξ • d + w₃ • n := hzp
      have hid : inner ℝ (z - p) d = ξ * inner ℝ d d := by
        rw [hzp', inner_add_left, real_inner_smul_left, real_inner_smul_left, hnd,
          mul_zero, add_zero]
      have hin : inner ℝ n (z - p) = w₃ * inner ℝ n n := by
        rw [hzp', inner_add_right, real_inner_smul_right, real_inner_smul_right, hnd,
          mul_zero, zero_add]
      rw [hid, hin, mul_div_cancel_right₀ ξ hdd_ne, mul_div_cancel_right₀ w₃ hnn_ne]
      exact hzp'
    have hUniqHull : ∀ z₁ ∈ surfTriHull t, ∀ z₂ ∈ surfTriHull t,
        inner ℝ (z₁ - p) d = inner ℝ (z₂ - p) d →
        inner ℝ n (z₁ - p) = inner ℝ n (z₂ - p) → z₁ = z₂ := by
      intro z₁ hz₁ z₂ hz₂ hd_eq hn_eq
      have hsub_eq : z₁ - p = z₂ - p := by
        rw [hRecover z₁ hz₁, hRecover z₂ hz₂, hd_eq, hn_eq]
      calc z₁ = (z₁ - p) + p := (sub_add_cancel z₁ p).symm
        _ = (z₂ - p) + p := by rw [hsub_eq]
        _ = z₂ := sub_add_cancel z₂ p
    refine ⟨?_, ⟨n, hn_ne, hnd, hNonnegN, hSegIff, hUniqHull⟩⟩
    intro δ hδ
    let den : ℝ := 2 * (‖c - p‖ + 1)
    have hden_pos : 0 < den := by dsimp only [den]; linarith [norm_nonneg (c - p)]
    let lam : ℝ := min (1 / 2 : ℝ) (δ / den)
    have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hδ hden_pos)
    have hlam_le_half : lam ≤ 1 / 2 := min_le_left _ _
    have hlam_le_div : lam ≤ δ / den := min_le_right _ _
    let q : R3 := (1 - lam) • p + lam • c
    have hp_hull_t : p ∈ surfTriHull t := segment_subset_convexHull ha_t hb_t hp_seg
    have hc_hull_t : c ∈ surfTriHull t := by
      refine subset_convexHull ℝ (surfTriVerts t) ?_
      rw [hv_t]; simp
    have hq_hull : q ∈ surfTriHull t :=
      (convex_convexHull ℝ _) hp_hull_t hc_hull_t (by linarith) (le_of_lt hlam_pos) (by ring)
    have hqp_eq : q - p = lam • (c - p) := by dsimp only [q]; module
    have hq_norm : ‖q - p‖ < δ := by
      rw [hqp_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hlam_pos)]
      have hmul := mul_le_mul_of_nonneg_right hlam_le_div (le_of_lt hden_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)] at hmul
      dsimp only [den] at hmul
      have hnn : 0 ≤ ‖c - p‖ := norm_nonneg (c - p)
      nlinarith
    have hq_not_seg : q ∉ segment ℝ a b := by
      rw [hSegIff q hq_hull]
      have hcp_decomp : c - p = (κ - β₀) • d + n := by
        have hα₀_eq : α₀ = 1 - β₀ := by linarith
        rw [← hp_eq, hα₀_eq]
        dsimp only [n, d]
        module
      have hq_in : inner ℝ n (q - p) = lam * inner ℝ n n := by
        rw [hqp_eq, hcp_decomp, smul_add, smul_smul, inner_add_right,
          real_inner_smul_right, real_inner_smul_right, hnd, mul_zero, zero_add]
      rw [hq_in]
      exact ne_of_gt (mul_pos hlam_pos hnn_pos)
    exact ⟨q, hq_hull, hq_norm, hq_not_seg⟩

  
  let H_pos : Set (ℝ × ℝ) := {w : ℝ × ℝ | |w.1| ≤ 1 ∧ 0 ≤ w.2 ∧ w.2 ≤ 1}
  let H_neg : Set (ℝ × ℝ) := {w : ℝ × ℝ | |w.1| ≤ 1 ∧ -1 ≤ w.2 ∧ w.2 ≤ 0}
  have hSqUnion : closedSquare2 1 = H_pos ∪ H_neg := by
    ext w
    simp only [closedSquare2, H_pos, H_neg, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hw1, hw2⟩
      rcases abs_le.mp hw2 with ⟨hw2a, hw2b⟩
      rcases le_total (0 : ℝ) w.2 with hpos | hneg
      · exact Or.inl ⟨hw1, hpos, hw2b⟩
      · exact Or.inr ⟨hw1, hw2a, hneg⟩
    · rintro (⟨hw1, hw2a, hw2b⟩ | ⟨hw1, hw2a, hw2b⟩)
      · exact ⟨hw1, abs_le.mpr ⟨by linarith, hw2b⟩⟩
      · exact ⟨hw1, abs_le.mpr ⟨hw2a, by linarith⟩⟩
  have hClosedHpos : IsClosed H_pos :=
    (isClosed_le continuous_fst.abs continuous_const).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hClosedHneg : IsClosed H_neg :=
    (isClosed_le continuous_fst.abs continuous_const).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  let f_pos : ℝ × ℝ → R3 := fun w => p + w.1 • u₁ + w.2 • u₂_pos
  let f_neg : ℝ × ℝ → R3 := fun w => p + w.1 • u₁ + w.2 • u₂_neg
  have hContFpos : Continuous f_pos :=
    (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  have hContFneg : Continuous f_neg :=
    (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  have hEqFpos : Set.EqOn g f_pos H_pos := fun w ⟨h1, h2a, h2b⟩ => hG_pos w h1 h2a h2b
  have hEqFneg : Set.EqOn g f_neg H_neg := fun w ⟨h1, h2a, h2b⟩ => hG_neg w h1 h2a h2b
  have hContG : ContinuousOn g (closedSquare2 1) := by
    rw [hSqUnion]
    exact (hContFpos.continuousOn.congr hEqFpos).union_of_isClosed
      (hContFneg.continuousOn.congr hEqFneg) hClosedHpos hClosedHneg
  have hg00 : g (0, 0) = p := by
    simpa using hG_pos (0, 0) (by norm_num) (by norm_num) (by norm_num)

  let M_g : ℝ := ‖u₁‖ + ‖u₂_pos‖ + ‖u₂_neg‖ + 1
  have hMg_pos : 0 < M_g := by
    dsimp only [M_g]
    linarith [norm_nonneg u₁, norm_nonneg u₂_pos, norm_nonneg u₂_neg]
  have h2Mg_pos : 0 < 2 * M_g := by linarith
  let r : ℝ := min 1 (ε_far / (2 * M_g))
  have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hε_far h2Mg_pos)
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr_le_one : r ≤ 1 := min_le_left _ _
  have hr_le_div : r ≤ ε_far / (2 * M_g) := min_le_right _ _
  let scaleR : ℝ × ℝ → ℝ × ℝ := fun w => (r * w.1, r * w.2)
  let g' : ℝ × ℝ → R3 := fun w => g (scaleR w)
  let u₁' : R3 := r • u₁
  let u₂_pos' : R3 := r • u₂_pos
  let u₂_neg' : R3 := r • u₂_neg
  have hMapsScale : Set.MapsTo scaleR (closedSquare2 1) (closedSquare2 1) := by
    intro w ⟨hw1, hw2⟩
    refine ⟨?_, ?_⟩
    · change |r * w.1| ≤ 1
      rw [abs_mul, abs_of_pos hr_pos]
      nlinarith [abs_nonneg w.1]
    · change |r * w.2| ≤ 1
      rw [abs_mul, abs_of_pos hr_pos]
      nlinarith [abs_nonneg w.2]
  have hContScale : Continuous scaleR :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  have hContG' : ContinuousOn g' (closedSquare2 1) :=
    hContG.comp hContScale.continuousOn hMapsScale
  have hInjG' : Set.InjOn g' (closedSquare2 1) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hsc : scaleR w₁ = scaleR w₂ := hInjG (hMapsScale hw₁) (hMapsScale hw₂) hEq
    have h1 : r * w₁.1 = r * w₂.1 := congrArg Prod.fst hsc
    have h2 : r * w₁.2 = r * w₂.2 := congrArg Prod.snd hsc
    exact Prod.ext (mul_left_cancel₀ hr_ne h1) (mul_left_cancel₀ hr_ne h2)
  have hG_pos' : ∀ w : ℝ × ℝ, |w.1| ≤ 1 → 0 ≤ w.2 → w.2 ≤ 1 →
      g' w = p + w.1 • u₁' + w.2 • u₂_pos' := by
    intro w hw1 hw2a hw2b
    have hr1 : |r * w.1| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr_pos]; nlinarith [abs_nonneg w.1]
    have hr2a : 0 ≤ r * w.2 := mul_nonneg (le_of_lt hr_pos) hw2a
    have hr2b : r * w.2 ≤ 1 := by nlinarith
    dsimp only [g', scaleR, u₁', u₂_pos']
    rw [hG_pos (r * w.1, r * w.2) hr1 hr2a hr2b, mul_comm r w.1, mul_comm r w.2,
      mul_smul, mul_smul]
  have hG_neg' : ∀ w : ℝ × ℝ, |w.1| ≤ 1 → -1 ≤ w.2 → w.2 ≤ 0 →
      g' w = p + w.1 • u₁' + w.2 • u₂_neg' := by
    intro w hw1 hw2a hw2b
    have hr1 : |r * w.1| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr_pos]; nlinarith [abs_nonneg w.1]
    have hr2a : -1 ≤ r * w.2 := by nlinarith
    have hr2b : r * w.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr_pos) hw2b
    dsimp only [g', scaleR, u₁', u₂_neg']
    rw [hG_neg (r * w.1, r * w.2) hr1 hr2a hr2b, mul_comm r w.1, mul_comm r w.2,
      mul_smul, mul_smul]
  have hg'00 : g' (0, 0) = p := by
    simpa using hG_pos' (0, 0) (by norm_num) (by norm_num) (by norm_num)
  have hBallG' : ∀ w ∈ closedSquare2 1, g' w ∈ surfCarrier K ∧ ‖g' w - p‖ < ε_far := by
    intro w hw
    refine ⟨hMapsG (hMapsScale hw), ?_⟩
    have hrmul : r * (2 * M_g) ≤ ε_far := by
      have h := mul_le_mul_of_nonneg_right hr_le_div (le_of_lt h2Mg_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt h2Mg_pos)] at h
    rcases hw with ⟨hw1, hw2⟩
    rcases abs_le.mp hw2 with ⟨hw2a, hw2b⟩
    have hn1 : 0 ≤ ‖u₁‖ := norm_nonneg u₁
    have hnp : 0 ≤ ‖u₂_pos‖ := norm_nonneg u₂_pos
    have hnn : 0 ≤ ‖u₂_neg‖ := norm_nonneg u₂_neg
    rcases le_total (0 : ℝ) w.2 with hpos | hneg
    · have hsub : g' w - p = w.1 • u₁' + w.2 • u₂_pos' := by
        rw [hG_pos' w hw1 hpos hw2b]; abel
      rw [hsub]
      have htri : ‖w.1 • u₁' + w.2 • u₂_pos'‖ ≤ |w.1| * (r * ‖u₁‖) + |w.2| * (r * ‖u₂_pos‖) := by
        calc ‖w.1 • u₁' + w.2 • u₂_pos'‖
            ≤ ‖w.1 • u₁'‖ + ‖w.2 • u₂_pos'‖ := norm_add_le _ _
          _ = |w.1| * (r * ‖u₁‖) + |w.2| * (r * ‖u₂_pos‖) := by
              simp only [u₁', u₂_pos', norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      have hb1 : |w.1| * (r * ‖u₁‖) ≤ r * ‖u₁‖ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hw1 (mul_nonneg (le_of_lt hr_pos) hn1)
      have hb2 : |w.2| * (r * ‖u₂_pos‖) ≤ r * ‖u₂_pos‖ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hw2 (mul_nonneg (le_of_lt hr_pos) hnp)
      dsimp only [M_g] at hrmul
      nlinarith
    · have hsub : g' w - p = w.1 • u₁' + w.2 • u₂_neg' := by
        rw [hG_neg' w hw1 hw2a hneg]; abel
      rw [hsub]
      have htri : ‖w.1 • u₁' + w.2 • u₂_neg'‖ ≤ |w.1| * (r * ‖u₁‖) + |w.2| * (r * ‖u₂_neg‖) := by
        calc ‖w.1 • u₁' + w.2 • u₂_neg'‖
            ≤ ‖w.1 • u₁'‖ + ‖w.2 • u₂_neg'‖ := norm_add_le _ _
          _ = |w.1| * (r * ‖u₁‖) + |w.2| * (r * ‖u₂_neg‖) := by
              simp only [u₁', u₂_neg', norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      have hb1 : |w.1| * (r * ‖u₁‖) ≤ r * ‖u₁‖ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hw1 (mul_nonneg (le_of_lt hr_pos) hn1)
      have hb2 : |w.2| * (r * ‖u₂_neg‖) ≤ r * ‖u₂_neg‖ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hw2 (mul_nonneg (le_of_lt hr_pos) hnn)
      dsimp only [M_g] at hrmul
      nlinarith

  have hSqEqProd : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    ext w
    simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
  have hCompSq : IsCompact (closedSquare2 1) := by
    rw [hSqEqProd]
    exact isCompact_Icc.prod isCompact_Icc
  let K_ann : Set (ℝ × ℝ) := {w : ℝ × ℝ | w ∈ closedSquare2 1 ∧ (r ≤ |w.1| ∨ r ≤ |w.2|)}
  have hClosedAnn : IsClosed K_ann :=
    hCompSq.isClosed.inter
      ((isClosed_le continuous_const continuous_fst.abs).union
        (isClosed_le continuous_const continuous_snd.abs))
  have hCompAnn : IsCompact K_ann :=
    IsCompact.of_isClosed_subset hCompSq hClosedAnn (fun _ hw => hw.1)
  have hNeAnn : K_ann.Nonempty :=
    ⟨(1, 0), ⟨by norm_num, by norm_num⟩, Or.inl (by simpa using hr_le_one)⟩
  have hContDistAnn : ContinuousOn (fun w : ℝ × ℝ => ‖g w - p‖) K_ann :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).comp_continuousOn
      (hContG.mono (fun _ hw => hw.1))
  obtain ⟨w_min, hw_min_ann, hMinAnn⟩ := hCompAnn.exists_isMinOn hNeAnn hContDistAnn
  have hMinAnn' : ∀ w ∈ K_ann, ‖g w_min - p‖ ≤ ‖g w - p‖ := isMinOn_iff.mp hMinAnn
  have hNormWminPos : 0 < ‖g w_min - p‖ := by
    rcases lt_or_eq_of_le (norm_nonneg (g w_min - p)) with hpos | hzero
    · exact hpos
    · exfalso
      have hge0 : g w_min = g (0, 0) := by
        rw [hg00]
        exact sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
      have hw0 : w_min = (0, 0) := hInjG hw_min_ann.1 ⟨by norm_num, by norm_num⟩ hge0
      rcases hw_min_ann.2 with h1 | h2
      · rw [hw0] at h1; simp at h1; linarith
      · rw [hw0] at h2; simp at h2; linarith
  let δ' : ℝ := min δ_surf ‖g w_min - p‖
  have hδ' : 0 < δ' := lt_min hδ_surf hNormWminPos
  have hSurjLoc' : ∀ y ∈ surfCarrier K, ‖y - p‖ < δ' →
      ∃ w : ℝ × ℝ, |w.1| < 1 ∧ |w.2| < 1 ∧ g' w = y := by
    intro y hy hnorm
    have hlt_surf : ‖y - p‖ < δ_surf := lt_of_lt_of_le hnorm (min_le_left _ _)
    have hlt_wmin : ‖y - p‖ < ‖g w_min - p‖ := lt_of_lt_of_le hnorm (min_le_right _ _)
    obtain ⟨w, hw1, hw2, hgw⟩ := hSurjLoc y hy hlt_surf
    have hw_sq : w ∈ closedSquare2 1 := ⟨le_of_lt hw1, le_of_lt hw2⟩
    have hw_lt_r : |w.1| < r ∧ |w.2| < r := by
      refine ⟨?_, ?_⟩
      · by_contra hge1
        have hle := hMinAnn' w ⟨hw_sq, Or.inl (not_lt.mp hge1)⟩
        rw [hgw] at hle
        linarith
      · by_contra hge2
        have hle := hMinAnn' w ⟨hw_sq, Or.inr (not_lt.mp hge2)⟩
        rw [hgw] at hle
        linarith
    refine ⟨(w.1 / r, w.2 / r), ?_, ?_, ?_⟩
    · change |w.1 / r| < 1
      rw [abs_div, abs_of_pos hr_pos]
      exact (div_lt_one hr_pos).mpr hw_lt_r.1
    · change |w.2 / r| < 1
      rw [abs_div, abs_of_pos hr_pos]
      exact (div_lt_one hr_pos).mpr hw_lt_r.2
    · dsimp only [g', scaleR]
      rw [mul_div_cancel₀ w.1 hr_ne, mul_div_cancel₀ w.2 hr_ne, Prod.mk.eta, hgw]

  let L_pos' : ℝ × ℝ → R3 := fun z => z.1 • u₁' + z.2 • u₂_pos'
  let L_neg' : ℝ × ℝ → R3 := fun z => z.1 • u₁' + z.2 • u₂_neg'
  have hKerPos : ∀ z : ℝ × ℝ, L_pos' z = 0 → z = (0, 0) := by
    intro z hz0
    let den : ℝ := 4 * (|z.1| + |z.2| + 1)
    have hden_pos : 0 < den := by dsimp only [den]; linarith [abs_nonneg z.1, abs_nonneg z.2]
    let s : ℝ := 1 / den
    have hs_pos : 0 < s := div_pos zero_lt_one hden_pos
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hs_mul : s * den = 1 := one_div_mul_cancel (ne_of_gt hden_pos)
    have hs1 : |s * z.1| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hs_pos]
      dsimp only [den] at hs_mul
      nlinarith [abs_nonneg z.1, abs_nonneg z.2]
    have hs2 : |s * z.2| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hs_pos]
      dsimp only [den] at hs_mul
      nlinarith [abs_nonneg z.1, abs_nonneg z.2]
    rcases abs_le.mp hs2 with ⟨hs2_lo, hs2_hi⟩
    let q₀ : ℝ × ℝ := (0, 1 / 2)
    let q₁ : ℝ × ℝ := (s * z.1, 1 / 2 + s * z.2)
    have hq₀_sq : q₀ ∈ closedSquare2 1 := ⟨by norm_num, by norm_num⟩
    have hq₁_sq : q₁ ∈ closedSquare2 1 :=
      ⟨le_trans hs1 (by norm_num), abs_le.mpr ⟨by dsimp only [q₁]; linarith, by dsimp only [q₁]; linarith⟩⟩
    have hg_eq : g' q₁ = g' q₀ := by
      have h0 : g' q₀ = p + (1 / 2 : ℝ) • u₂_pos' := by
        simpa [q₀] using hG_pos' q₀ (by norm_num) (by norm_num) (by norm_num)
      have h1 : g' q₁ = p + (s * z.1) • u₁' + (1 / 2 + s * z.2) • u₂_pos' :=
        hG_pos' q₁ (le_trans hs1 (by norm_num)) (by dsimp only [q₁]; linarith)
          (by dsimp only [q₁]; linarith)
      have hlin : (s * z.1) • u₁' + (1 / 2 + s * z.2) • u₂_pos' =
          (1 / 2 : ℝ) • u₂_pos' + s • L_pos' z := by
        dsimp only [L_pos']; module
      rw [h1, add_assoc, hlin, hz0, smul_zero, add_zero, h0]
    have hq_eq : q₁ = q₀ := hInjG' hq₁_sq hq₀_sq hg_eq
    have hz1 : z.1 = 0 :=
      (mul_eq_zero.mp (show s * z.1 = 0 from congrArg Prod.fst hq_eq)).resolve_left hs_ne
    have hz2 : z.2 = 0 := by
      have htmp : 1 / 2 + s * z.2 = 1 / 2 := congrArg Prod.snd hq_eq
      exact (mul_eq_zero.mp (show s * z.2 = 0 by linarith)).resolve_left hs_ne
    exact Prod.ext hz1 hz2

  have hInjLpos : ∀ z₁ z₂ : ℝ × ℝ, L_pos' z₁ = L_pos' z₂ → z₁ = z₂ := by
    intro z₁ z₂ hEq
    have hdiff : L_pos' (z₁.1 - z₂.1, z₁.2 - z₂.2) = 0 := by
      calc L_pos' (z₁.1 - z₂.1, z₁.2 - z₂.2)
          = L_pos' z₁ - L_pos' z₂ := by dsimp only [L_pos']; module
        _ = 0 := sub_eq_zero.mpr hEq
    have hzero := hKerPos (z₁.1 - z₂.1, z₁.2 - z₂.2) hdiff
    exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst hzero))
      (sub_eq_zero.mp (congrArg Prod.snd hzero))

  have hKerNeg : ∀ z : ℝ × ℝ, L_neg' z = 0 → z = (0, 0) := by
    intro z hz0
    let den : ℝ := 4 * (|z.1| + |z.2| + 1)
    have hden_pos : 0 < den := by dsimp only [den]; linarith [abs_nonneg z.1, abs_nonneg z.2]
    let s : ℝ := 1 / den
    have hs_pos : 0 < s := div_pos zero_lt_one hden_pos
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hs_mul : s * den = 1 := one_div_mul_cancel (ne_of_gt hden_pos)
    have hs1 : |s * z.1| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hs_pos]
      dsimp only [den] at hs_mul
      nlinarith [abs_nonneg z.1, abs_nonneg z.2]
    have hs2 : |s * z.2| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hs_pos]
      dsimp only [den] at hs_mul
      nlinarith [abs_nonneg z.1, abs_nonneg z.2]
    rcases abs_le.mp hs2 with ⟨hs2_lo, hs2_hi⟩
    let q₀ : ℝ × ℝ := (0, -(1 / 2))
    let q₁ : ℝ × ℝ := (s * z.1, -(1 / 2) + s * z.2)
    have hq₀_sq : q₀ ∈ closedSquare2 1 := ⟨by norm_num, by norm_num⟩
    have hq₁_sq : q₁ ∈ closedSquare2 1 :=
      ⟨le_trans hs1 (by norm_num), abs_le.mpr ⟨by dsimp only [q₁]; linarith, by dsimp only [q₁]; linarith⟩⟩
    have hg_eq : g' q₁ = g' q₀ := by
      have h0 : g' q₀ = p + (-(1 / 2 : ℝ)) • u₂_neg' := by
        simpa [q₀] using hG_neg' q₀ (by norm_num) (by norm_num) (by norm_num)
      have h1 : g' q₁ = p + (s * z.1) • u₁' + (-(1 / 2) + s * z.2) • u₂_neg' :=
        hG_neg' q₁ (le_trans hs1 (by norm_num)) (by dsimp only [q₁]; linarith)
          (by dsimp only [q₁]; linarith)
      have hlin : (s * z.1) • u₁' + (-(1 / 2) + s * z.2) • u₂_neg' =
          (-(1 / 2 : ℝ)) • u₂_neg' + s • L_neg' z := by
        dsimp only [L_neg']; module
      rw [h1, add_assoc, hlin, hz0, smul_zero, add_zero, h0]
    have hq_eq : q₁ = q₀ := hInjG' hq₁_sq hq₀_sq hg_eq
    have hz1 : z.1 = 0 :=
      (mul_eq_zero.mp (show s * z.1 = 0 from congrArg Prod.fst hq_eq)).resolve_left hs_ne
    have hz2 : z.2 = 0 := by
      have htmp : -(1 / 2 : ℝ) + s * z.2 = -(1 / 2 : ℝ) := congrArg Prod.snd hq_eq
      exact (mul_eq_zero.mp (show s * z.2 = 0 by linarith)).resolve_left hs_ne
    exact Prod.ext hz1 hz2

  have hInjLneg : ∀ z₁ z₂ : ℝ × ℝ, L_neg' z₁ = L_neg' z₂ → z₁ = z₂ := by
    intro z₁ z₂ hEq
    have hdiff : L_neg' (z₁.1 - z₂.1, z₁.2 - z₂.2) = 0 := by
      calc L_neg' (z₁.1 - z₂.1, z₁.2 - z₂.2)
          = L_neg' z₁ - L_neg' z₂ := by dsimp only [L_neg']; module
        _ = 0 := sub_eq_zero.mpr hEq
    have hzero := hKerNeg (z₁.1 - z₂.1, z₁.2 - z₂.2) hdiff
    exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst hzero))
      (sub_eq_zero.mp (congrArg Prod.snd hzero))

  let den_d : ℝ := 2 * (‖d‖ + 1)
  have hdend_pos : 0 < den_d := by dsimp only [den_d]; linarith [norm_nonneg d]
  let η : ℝ := min η₀ (δ' / den_d)
  have hη_pos : 0 < η := lt_min hη₀_pos (div_pos hδ' hdend_pos)
  have hη_ne : η ≠ 0 := ne_of_gt hη_pos
  have hη_le_η₀ : η ≤ η₀ := min_le_left _ _
  have hη_le_div : η ≤ δ' / den_d := min_le_right _ _
  have hη_norm : η * ‖d‖ < δ' := by
    have hmul := mul_le_mul_of_nonneg_right hη_le_div (le_of_lt hdend_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt hdend_pos)] at hmul
    dsimp only [den_d] at hmul
    have hnn : 0 ≤ ‖d‖ := norm_nonneg d
    nlinarith
  have hy_plus_mem : p + η • d ∈ surfCarrier K :=
    hSegLineInCarrier η (by rw [abs_of_pos hη_pos]; exact hη_le_η₀)
  have hy_minus_mem : p + (-η) • d ∈ surfCarrier K :=
    hSegLineInCarrier (-η) (by rw [abs_neg, abs_of_pos hη_pos]; exact hη_le_η₀)
  have hy_plus_lt : ‖(p + η • d) - p‖ < δ' := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
    exact hη_norm
  have hy_minus_lt : ‖(p + (-η) • d) - p‖ < δ' := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]
    exact hη_norm
  obtain ⟨z_plus, hzp1, hzp2, hgz_plus⟩ := hSurjLoc' (p + η • d) hy_plus_mem hy_plus_lt
  obtain ⟨z_minus, hzm1, hzm2, hgz_minus⟩ := hSurjLoc' (p + (-η) • d) hy_minus_mem hy_minus_lt

  have hBranches :
      ((∃ γ : ℝ, γ ≠ 0 ∧ u₁' = γ • d) ∧
        ∀ w ∈ closedSquare2 1, (∃ μ : ℝ, g' w = p + μ • d) ↔ w.2 = 0) ∨
      (∃ c_pos c_neg : ℝ,
        ∀ w ∈ closedSquare2 1,
          (∃ μ : ℝ, g' w = p + μ • d) ↔
            w.1 = (if 0 ≤ w.2 then c_pos * w.2 else c_neg * w.2)) := by
    by_cases hz0 : z_plus.2 = 0 ∨ z_minus.2 = 0
    · left
      have hExXi : ∃ ξ : ℝ, ξ • u₁' = d := by
        rcases hz0 with hzp_zero | hzm_zero
        · refine ⟨z_plus.1 / η, ?_⟩
          have hg_z : g' z_plus = p + z_plus.1 • u₁' := by
            have h := hG_pos' z_plus (le_of_lt hzp1) (le_of_eq hzp_zero.symm)
              (by linarith [hzp_zero])
            simpa [hzp_zero] using h
          have heq : z_plus.1 • u₁' = η • d := add_left_cancel (hg_z.symm.trans hgz_plus)
          calc (z_plus.1 / η) • u₁' = η⁻¹ • (z_plus.1 • u₁') := by rw [div_eq_inv_mul, mul_smul]
            _ = η⁻¹ • (η • d) := by rw [heq]
            _ = d := inv_smul_smul₀ hη_ne d
        · refine ⟨-z_minus.1 / η, ?_⟩
          have hg_z : g' z_minus = p + z_minus.1 • u₁' := by
            have h := hG_pos' z_minus (le_of_lt hzm1) (le_of_eq hzm_zero.symm)
              (by linarith [hzm_zero])
            simpa [hzm_zero] using h
          have heq : z_minus.1 • u₁' = (-η) • d := add_left_cancel (hg_z.symm.trans hgz_minus)
          have heq_neg : (-z_minus.1) • u₁' = η • d := by
            calc (-z_minus.1) • u₁' = -(z_minus.1 • u₁') := neg_smul _ _
              _ = -((-η) • d) := by rw [heq]
              _ = η • d := by rw [neg_smul, neg_neg]
          calc (-z_minus.1 / η) • u₁'
              = η⁻¹ • ((-z_minus.1) • u₁') := by rw [div_eq_inv_mul, mul_smul]
            _ = η⁻¹ • (η • d) := by rw [heq_neg]
            _ = d := inv_smul_smul₀ hη_ne d
      obtain ⟨ξ, hξ_eq⟩ := hExXi
      have hξ_ne : ξ ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hξ_eq; exact hd_ne hξ_eq.symm
      let γ : ℝ := ξ⁻¹
      have hγ_ne : γ ≠ 0 := inv_ne_zero hξ_ne
      have hu₁'_eq : u₁' = γ • d := by
        dsimp only [γ]
        rw [← hξ_eq, inv_smul_smul₀ hξ_ne]
      refine ⟨⟨γ, hγ_ne, hu₁'_eq⟩, ?_⟩
      intro w ⟨hw1, hw2⟩
      rcases abs_le.mp hw2 with ⟨hw2a, hw2b⟩
      constructor
      · rintro ⟨μ, hgw⟩
        have hμd : μ • d = (μ * ξ) • u₁' := by rw [← hξ_eq, mul_smul]
        rcases le_total (0 : ℝ) w.2 with hpos | hneg
        · have h1 : p + L_pos' w = p + L_pos' (μ * ξ, 0) := by
            have hlhs : g' w = p + L_pos' w := by
              simpa [L_pos', add_assoc] using hG_pos' w hw1 hpos hw2b
            have hrhs : p + μ • d = p + L_pos' (μ * ξ, 0) := by
              simp [L_pos', hμd]
            exact hlhs.symm.trans (hgw.trans hrhs)
          have hw_eq := hInjLpos w (μ * ξ, 0) (add_left_cancel h1)
          exact congrArg Prod.snd hw_eq
        · have h1 : p + L_neg' w = p + L_neg' (μ * ξ, 0) := by
            have hlhs : g' w = p + L_neg' w := by
              simpa [L_neg', add_assoc] using hG_neg' w hw1 hw2a hneg
            have hrhs : p + μ • d = p + L_neg' (μ * ξ, 0) := by
              simp [L_neg', hμd]
            exact hlhs.symm.trans (hgw.trans hrhs)
          have hw_eq := hInjLneg w (μ * ξ, 0) (add_left_cancel h1)
          exact congrArg Prod.snd hw_eq
      · intro hw2_zero
        refine ⟨w.1 * γ, ?_⟩
        have h := hG_pos' w hw1 (le_of_eq hw2_zero.symm) (by linarith)
        rw [hw2_zero, zero_smul, add_zero, hu₁'_eq, smul_smul] at h
        exact h
    · right
      rcases not_or.mp hz0 with ⟨hzp_ne0, hzm_ne0⟩
      let m : ℝ × ℝ := ((z_plus.1 + z_minus.1) / 2, (z_plus.2 + z_minus.2) / 2)
      have hm1 : |m.1| ≤ 1 := by
        dsimp only [m]
        have htri : |z_plus.1 + z_minus.1| ≤ |z_plus.1| + |z_minus.1| := abs_add_le _ _
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hm2 : |m.2| ≤ 1 := by
        dsimp only [m]
        have htri : |z_plus.2 + z_minus.2| ≤ |z_plus.2| + |z_minus.2| := abs_add_le _ _
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hm_sq : m ∈ closedSquare2 1 := ⟨hm1, hm2⟩
      have hExV : ∃ v_pos v_neg : ℝ × ℝ,
          v_pos.2 ≠ 0 ∧ v_neg.2 ≠ 0 ∧ L_pos' v_pos = d ∧ L_neg' v_neg = d := by
        rcases lt_trichotomy z_plus.2 0 with hzp_neg | hzp_zero | hzp_pos
        · rcases lt_trichotomy z_minus.2 0 with hzm_neg | hzm_zero | hzm_pos
          · exfalso
            have hm2_neg : m.2 < 0 := by dsimp only [m]; linarith
            have h1 : z_plus.1 • u₁' + z_plus.2 • u₂_neg' = η • d := by
              have hg := hG_neg' z_plus (le_of_lt hzp1) (by linarith [(abs_lt.mp hzp2).1])
                (le_of_lt hzp_neg)
              rw [add_assoc] at hg
              exact add_left_cancel (hg.symm.trans hgz_plus)
            have h2 : z_minus.1 • u₁' + z_minus.2 • u₂_neg' = (-η) • d := by
              have hg := hG_neg' z_minus (le_of_lt hzm1) (by linarith [(abs_lt.mp hzm2).1])
                (le_of_lt hzm_neg)
              rw [add_assoc] at hg
              exact add_left_cancel (hg.symm.trans hgz_minus)
            have hgm : g' m = g' (0, 0) := by
              rw [hg'00, hG_neg' m hm1 (by linarith [(abs_le.mp hm2).1]) (le_of_lt hm2_neg)]
              have hmid : m.1 • u₁' + m.2 • u₂_neg' =
                  (1 / 2 : ℝ) • ((z_plus.1 • u₁' + z_plus.2 • u₂_neg') +
                                 (z_minus.1 • u₁' + z_minus.2 • u₂_neg')) := by
                dsimp only [m]; module
              rw [add_assoc, hmid, h1, h2]
              module
            have hm_eq := hInjG' hm_sq ⟨by norm_num, by norm_num⟩ hgm
            have hm2_zero : m.2 = 0 := congrArg Prod.snd hm_eq
            linarith
          · exact absurd hzm_zero hzm_ne0
          · refine ⟨(-z_minus.1 / η, -z_minus.2 / η), (z_plus.1 / η, z_plus.2 / η),
              div_ne_zero (neg_ne_zero.mpr hzm_ne0) hη_ne,
              div_ne_zero hzp_ne0 hη_ne, ?_, ?_⟩
            · have h2 : z_minus.1 • u₁' + z_minus.2 • u₂_pos' = (-η) • d := by
                have hg := hG_pos' z_minus (le_of_lt hzm1) (le_of_lt hzm_pos)
                  (by linarith [(abs_lt.mp hzm2).2])
                rw [add_assoc] at hg
                exact add_left_cancel (hg.symm.trans hgz_minus)
              have hneg2 : (-z_minus.1) • u₁' + (-z_minus.2) • u₂_pos' = η • d := by
                calc (-z_minus.1) • u₁' + (-z_minus.2) • u₂_pos'
                    = -(z_minus.1 • u₁' + z_minus.2 • u₂_pos') := by module
                  _ = -((-η) • d) := by rw [h2]
                  _ = η • d := by module
              calc L_pos' (-z_minus.1 / η, -z_minus.2 / η)
                  = η⁻¹ • ((-z_minus.1) • u₁' + (-z_minus.2) • u₂_pos') := by
                      dsimp only [L_pos']
                      rw [div_eq_inv_mul, div_eq_inv_mul, smul_add, mul_smul, mul_smul]
                _ = η⁻¹ • (η • d) := by rw [hneg2]
                _ = d := inv_smul_smul₀ hη_ne d
            · have h1 : z_plus.1 • u₁' + z_plus.2 • u₂_neg' = η • d := by
                have hg := hG_neg' z_plus (le_of_lt hzp1) (by linarith [(abs_lt.mp hzp2).1])
                  (le_of_lt hzp_neg)
                rw [add_assoc] at hg
                exact add_left_cancel (hg.symm.trans hgz_plus)
              calc L_neg' (z_plus.1 / η, z_plus.2 / η)
                  = η⁻¹ • (z_plus.1 • u₁' + z_plus.2 • u₂_neg') := by
                      dsimp only [L_neg']
                      rw [div_eq_inv_mul, div_eq_inv_mul, smul_add, mul_smul, mul_smul]
                _ = η⁻¹ • (η • d) := by rw [h1]
                _ = d := inv_smul_smul₀ hη_ne d
        · exact absurd hzp_zero hzp_ne0
        · rcases lt_trichotomy z_minus.2 0 with hzm_neg | hzm_zero | hzm_pos
          · refine ⟨(z_plus.1 / η, z_plus.2 / η), (-z_minus.1 / η, -z_minus.2 / η),
              div_ne_zero hzp_ne0 hη_ne,
              div_ne_zero (neg_ne_zero.mpr hzm_ne0) hη_ne, ?_, ?_⟩
            · have h1 : z_plus.1 • u₁' + z_plus.2 • u₂_pos' = η • d := by
                have hg := hG_pos' z_plus (le_of_lt hzp1) (le_of_lt hzp_pos)
                  (by linarith [(abs_lt.mp hzp2).2])
                rw [add_assoc] at hg
                exact add_left_cancel (hg.symm.trans hgz_plus)
              calc L_pos' (z_plus.1 / η, z_plus.2 / η)
                  = η⁻¹ • (z_plus.1 • u₁' + z_plus.2 • u₂_pos') := by
                      dsimp only [L_pos']
                      rw [div_eq_inv_mul, div_eq_inv_mul, smul_add, mul_smul, mul_smul]
                _ = η⁻¹ • (η • d) := by rw [h1]
                _ = d := inv_smul_smul₀ hη_ne d
            · have h2 : z_minus.1 • u₁' + z_minus.2 • u₂_neg' = (-η) • d := by
                have hg := hG_neg' z_minus (le_of_lt hzm1) (by linarith [(abs_lt.mp hzm2).1])
                  (le_of_lt hzm_neg)
                rw [add_assoc] at hg
                exact add_left_cancel (hg.symm.trans hgz_minus)
              have hneg2 : (-z_minus.1) • u₁' + (-z_minus.2) • u₂_neg' = η • d := by
                calc (-z_minus.1) • u₁' + (-z_minus.2) • u₂_neg'
                    = -(z_minus.1 • u₁' + z_minus.2 • u₂_neg') := by module
                  _ = -((-η) • d) := by rw [h2]
                  _ = η • d := by module
              calc L_neg' (-z_minus.1 / η, -z_minus.2 / η)
                  = η⁻¹ • ((-z_minus.1) • u₁' + (-z_minus.2) • u₂_neg') := by
                      dsimp only [L_neg']
                      rw [div_eq_inv_mul, div_eq_inv_mul, smul_add, mul_smul, mul_smul]
                _ = η⁻¹ • (η • d) := by rw [hneg2]
                _ = d := inv_smul_smul₀ hη_ne d
          · exact absurd hzm_zero hzm_ne0
          · exfalso
            have hm2_pos : 0 < m.2 := by dsimp only [m]; linarith
            have h1 : z_plus.1 • u₁' + z_plus.2 • u₂_pos' = η • d := by
              have hg := hG_pos' z_plus (le_of_lt hzp1) (le_of_lt hzp_pos)
                (by linarith [(abs_lt.mp hzp2).2])
              rw [add_assoc] at hg
              exact add_left_cancel (hg.symm.trans hgz_plus)
            have h2 : z_minus.1 • u₁' + z_minus.2 • u₂_pos' = (-η) • d := by
              have hg := hG_pos' z_minus (le_of_lt hzm1) (le_of_lt hzm_pos)
                (by linarith [(abs_lt.mp hzm2).2])
              rw [add_assoc] at hg
              exact add_left_cancel (hg.symm.trans hgz_minus)
            have hgm : g' m = g' (0, 0) := by
              rw [hg'00, hG_pos' m hm1 (le_of_lt hm2_pos) (by linarith [(abs_le.mp hm2).2])]
              have hmid : m.1 • u₁' + m.2 • u₂_pos' =
                  (1 / 2 : ℝ) • ((z_plus.1 • u₁' + z_plus.2 • u₂_pos') +
                                 (z_minus.1 • u₁' + z_minus.2 • u₂_pos')) := by
                dsimp only [m]; module
              rw [add_assoc, hmid, h1, h2]
              module
            have hm_eq := hInjG' hm_sq ⟨by norm_num, by norm_num⟩ hgm
            have hm2_zero : m.2 = 0 := congrArg Prod.snd hm_eq
            linarith
      obtain ⟨v_pos, v_neg, hvp2_ne, hvn2_ne, hLvp, hLvn⟩ := hExV
      refine ⟨v_pos.1 / v_pos.2, v_neg.1 / v_neg.2, ?_⟩
      intro w ⟨hw1, hw2⟩
      rcases abs_le.mp hw2 with ⟨hw2a, hw2b⟩
      by_cases hw2_nonneg : 0 ≤ w.2
      · simp only [hw2_nonneg, ↓reduceIte]
        have hgw_eq : g' w = p + L_pos' w := by
          simpa [L_pos', add_assoc] using hG_pos' w hw1 hw2_nonneg hw2b
        constructor
        · rintro ⟨μ, hgw⟩
          have hμ : p + L_pos' w = p + L_pos' (μ * v_pos.1, μ * v_pos.2) := by
            have hrhs : p + μ • d = p + L_pos' (μ * v_pos.1, μ * v_pos.2) := by
              rw [← hLvp]
              dsimp only [L_pos']
              rw [smul_add, mul_smul, mul_smul]
            exact hgw_eq.symm.trans (hgw.trans hrhs)
          have hw_eq := hInjLpos w (μ * v_pos.1, μ * v_pos.2) (add_left_cancel hμ)
          have hw1_eq : w.1 = μ * v_pos.1 := congrArg Prod.fst hw_eq
          have hw2_eq : w.2 = μ * v_pos.2 := congrArg Prod.snd hw_eq
          have hcanc : (v_pos.1 / v_pos.2) * v_pos.2 = v_pos.1 :=
            div_mul_cancel₀ v_pos.1 hvp2_ne
          calc w.1 = μ * v_pos.1 := hw1_eq
            _ = μ * ((v_pos.1 / v_pos.2) * v_pos.2) := by rw [hcanc]
            _ = (v_pos.1 / v_pos.2) * (μ * v_pos.2) := by ring
            _ = (v_pos.1 / v_pos.2) * w.2 := by rw [← hw2_eq]
        · intro hw1_slope
          refine ⟨w.2 / v_pos.2, ?_⟩
          have hc1 : w.1 = (w.2 / v_pos.2) * v_pos.1 := by rw [hw1_slope]; ring
          have hc2 : w.2 = (w.2 / v_pos.2) * v_pos.2 := (div_mul_cancel₀ w.2 hvp2_ne).symm
          have hLp_eq : L_pos' w = (w.2 / v_pos.2) • d := by
            calc L_pos' w = w.1 • u₁' + w.2 • u₂_pos' := rfl
              _ = ((w.2 / v_pos.2) * v_pos.1) • u₁' + ((w.2 / v_pos.2) * v_pos.2) • u₂_pos' :=
                  congrArg₂ (· + ·) (congrArg (· • u₁') hc1) (congrArg (· • u₂_pos') hc2)
              _ = (w.2 / v_pos.2) • L_pos' v_pos := by
                  dsimp only [L_pos']; rw [smul_add, mul_smul, mul_smul]
              _ = (w.2 / v_pos.2) • d := by rw [hLvp]
          rw [hgw_eq, hLp_eq]
      · simp only [hw2_nonneg, ↓reduceIte]
        have hw2_le0 : w.2 ≤ 0 := le_of_not_ge hw2_nonneg
        have hgw_eq : g' w = p + L_neg' w := by
          simpa [L_neg', add_assoc] using hG_neg' w hw1 hw2a hw2_le0
        constructor
        · rintro ⟨μ, hgw⟩
          have hμ : p + L_neg' w = p + L_neg' (μ * v_neg.1, μ * v_neg.2) := by
            have hrhs : p + μ • d = p + L_neg' (μ * v_neg.1, μ * v_neg.2) := by
              rw [← hLvn]
              dsimp only [L_neg']
              rw [smul_add, mul_smul, mul_smul]
            exact hgw_eq.symm.trans (hgw.trans hrhs)
          have hw_eq := hInjLneg w (μ * v_neg.1, μ * v_neg.2) (add_left_cancel hμ)
          have hw1_eq : w.1 = μ * v_neg.1 := congrArg Prod.fst hw_eq
          have hw2_eq : w.2 = μ * v_neg.2 := congrArg Prod.snd hw_eq
          have hcanc : (v_neg.1 / v_neg.2) * v_neg.2 = v_neg.1 :=
            div_mul_cancel₀ v_neg.1 hvn2_ne
          calc w.1 = μ * v_neg.1 := hw1_eq
            _ = μ * ((v_neg.1 / v_neg.2) * v_neg.2) := by rw [hcanc]
            _ = (v_neg.1 / v_neg.2) * (μ * v_neg.2) := by ring
            _ = (v_neg.1 / v_neg.2) * w.2 := by rw [← hw2_eq]
        · intro hw1_slope
          refine ⟨w.2 / v_neg.2, ?_⟩
          have hc1 : w.1 = (w.2 / v_neg.2) * v_neg.1 := by rw [hw1_slope]; ring
          have hc2 : w.2 = (w.2 / v_neg.2) * v_neg.2 := (div_mul_cancel₀ w.2 hvn2_ne).symm
          have hLn_eq : L_neg' w = (w.2 / v_neg.2) • d := by
            calc L_neg' w = w.1 • u₁' + w.2 • u₂_neg' := rfl
              _ = ((w.2 / v_neg.2) * v_neg.1) • u₁' + ((w.2 / v_neg.2) * v_neg.2) • u₂_neg' :=
                  congrArg₂ (· + ·) (congrArg (· • u₁') hc1) (congrArg (· • u₂_neg') hc2)
              _ = (w.2 / v_neg.2) • L_neg' v_neg := by
                  dsimp only [L_neg']; rw [smul_add, mul_smul, mul_smul]
              _ = (w.2 / v_neg.2) • d := by rw [hLvn]
          rw [hgw_eq, hLn_eq]

  
  have hG'_in_Eab : ∀ w ∈ closedSquare2 1,
      ∃ t ∈ K, a ∈ surfTriVerts t ∧ b ∈ surfTriVerts t ∧ g' w ∈ surfTriHull t := by
    intro w hw
    obtain ⟨hmem, hlt⟩ := hBallG' w hw
    exact hNearInEab (g' w) hmem hlt

  have hSegIffLine : ∀ w ∈ closedSquare2 1,
      g' w ∈ segment ℝ a b ↔ ∃ μ : ℝ, g' w = p + μ • d := by
    intro w hw
    constructor
    · rintro ⟨u, v, _, _, huv, heq⟩
      refine ⟨v - β₀, ?_⟩
      have hu_eq : u = 1 - v := by linarith
      have hα₀_eq : α₀ = 1 - β₀ := by linarith
      rw [← heq, ← hp_eq, hu_eq, hα₀_eq]
      dsimp only [d]
      module
    · rintro ⟨μ, hgw⟩
      obtain ⟨t, ht, ha_t, hb_t, hgw_hull⟩ := hG'_in_Eab w hw
      obtain ⟨_, ⟨n, _, hnd, _, hSegIff_t, _⟩⟩ := hTriProps t ht ha_t hb_t
      rw [hSegIff_t (g' w) hgw_hull]
      have hdiff : g' w - p = μ • d := by rw [hgw]; abel
      rw [hdiff, real_inner_smul_right, hnd, mul_zero]

  have hTwoTris : ∃ t₁ t₂ : R3 × R3 × R3,
      t₁ ∈ K ∧ t₂ ∈ K ∧ t₁ ≠ t₂ ∧
      a ∈ surfTriVerts t₁ ∧ b ∈ surfTriVerts t₁ ∧
      a ∈ surfTriVerts t₂ ∧ b ∈ surfTriVerts t₂ ∧
      g' '' closedSquare2 1 ⊆ surfTriHull t₁ ∪ surfTriHull t₂ := by
    have hAbsConv : ∀ {x y α β : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 →
        |x| ≤ 1 → |y| ≤ 1 → |α * x + β * y| ≤ 1 := by
      intro x y α β hα hβ hαβ hx hy
      calc |α * x + β * y| ≤ |α * x| + |β * y| := abs_add_le _ _
        _ = α * |x| + β * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
        _ ≤ α * 1 + β * 1 := add_le_add (mul_le_mul_of_nonneg_left hx hα)
              (mul_le_mul_of_nonneg_left hy hβ)
        _ = 1 := by linarith
    rcases hBranches with ⟨⟨γ, hγ_ne, hu₁'_eq⟩, hBr1⟩ | ⟨c_pos, c_neg, hBr2⟩
    · 
      let S₁ : Set (ℝ × ℝ) := {w : ℝ × ℝ | w ∈ closedSquare2 1 ∧ 0 < w.2}
      let S₂ : Set (ℝ × ℝ) := {w : ℝ × ℝ | w ∈ closedSquare2 1 ∧ w.2 < 0}
      have hConvS₁ : Convex ℝ S₁ := by
        rintro x ⟨⟨hx1, hx2⟩, hxp⟩ y ⟨⟨hy1, hy2⟩, hyp⟩ α β hα hβ hαβ
        refine ⟨⟨hAbsConv hα hβ hαβ hx1 hy1, hAbsConv hα hβ hαβ hx2 hy2⟩, ?_⟩
        change 0 < α * x.2 + β * y.2
        rcases lt_or_eq_of_le hα with hα_pos | rfl
        · nlinarith
        · have hβ1 : β = 1 := by linarith
          rw [hβ1]; linarith
      have hConvS₂ : Convex ℝ S₂ := by
        rintro x ⟨⟨hx1, hx2⟩, hxn⟩ y ⟨⟨hy1, hy2⟩, hyn⟩ α β hα hβ hαβ
        refine ⟨⟨hAbsConv hα hβ hαβ hx1 hy1, hAbsConv hα hβ hαβ hx2 hy2⟩, ?_⟩
        change α * x.2 + β * y.2 < 0
        rcases lt_or_eq_of_le hα with hα_pos | rfl
        · nlinarith
        · have hβ1 : β = 1 := by linarith
          rw [hβ1]; linarith
      have h01_S₁ : ((0 : ℝ), (1 : ℝ)) ∈ S₁ := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
      have h0m1_S₂ : ((0 : ℝ), (-1 : ℝ)) ∈ S₂ := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
      have hPreImg₁ : IsPreconnected (g' '' S₁) :=
        hConvS₁.isPreconnected.image g' (hContG'.mono (fun _ hw => hw.1))
      have hPreImg₂ : IsPreconnected (g' '' S₂) :=
        hConvS₂.isPreconnected.image g' (hContG'.mono (fun _ hw => hw.1))
      have hDisj₁ : Disjoint (g' '' S₁) (segment ℝ a b) := by
        rw [Set.disjoint_left]
        rintro _ ⟨w, ⟨hw_sq, hw_pos⟩, rfl⟩ hseg
        have hw0 : w.2 = 0 := (hBr1 w hw_sq).mp ((hSegIffLine w hw_sq).mp hseg)
        linarith
      have hDisj₂ : Disjoint (g' '' S₂) (segment ℝ a b) := by
        rw [Set.disjoint_left]
        rintro _ ⟨w, ⟨hw_sq, hw_neg⟩, rfl⟩ hseg
        have hw0 : w.2 = 0 := (hBr1 w hw_sq).mp ((hSegIffLine w hw_sq).mp hseg)
        linarith
      obtain ⟨t₁, ht₁, ha₁, hb₁, hSub₁⟩ := hFunnel (g' '' S₁) hPreImg₁
        ⟨g' (0, 1), Set.mem_image_of_mem g' h01_S₁⟩ hDisj₁
        (by rintro _ ⟨w, hw, rfl⟩; exact hG'_in_Eab w hw.1)
      obtain ⟨t₂, ht₂, ha₂, hb₂, hSub₂⟩ := hFunnel (g' '' S₂) hPreImg₂
        ⟨g' (0, -1), Set.mem_image_of_mem g' h0m1_S₂⟩ hDisj₂
        (by rintro _ ⟨w, hw, rfl⟩; exact hG'_in_Eab w hw.1)
      have hCover : g' '' closedSquare2 1 ⊆ surfTriHull t₁ ∪ surfTriHull t₂ := by
        rintro _ ⟨w, hw_sq, rfl⟩
        rcases lt_trichotomy w.2 0 with hw_neg | hw_zero | hw_pos
        · exact Or.inr (hSub₂ (Set.mem_image_of_mem g' ⟨hw_sq, hw_neg⟩))
        · have hseg : g' w ∈ segment ℝ a b :=
            (hSegIffLine w hw_sq).mpr ((hBr1 w hw_sq).mpr hw_zero)
          exact Or.inl (segment_subset_convexHull ha₁ hb₁ hseg)
        · exact Or.inl (hSub₁ (Set.mem_image_of_mem g' ⟨hw_sq, hw_pos⟩))
      have hne₁₂ : t₁ ≠ t₂ := by
        intro heq₁₂
        rw [← heq₁₂] at hSub₂
        obtain ⟨_, ⟨n, _, hnd, hNonnegN, hSegIff_t₁, hUniq_t₁⟩⟩ :=
          hTriProps t₁ ht₁ ha₁ hb₁
        have hg01_hull : g' (0, 1) ∈ surfTriHull t₁ :=
          hSub₁ (Set.mem_image_of_mem g' h01_S₁)
        have hg0m1_hull : g' (0, -1) ∈ surfTriHull t₁ :=
          hSub₂ (Set.mem_image_of_mem g' h0m1_S₂)
        have hg01_not_seg : g' (0, 1) ∉ segment ℝ a b :=
          Set.disjoint_left.mp hDisj₁ (Set.mem_image_of_mem g' h01_S₁)
        have hg0m1_not_seg : g' (0, -1) ∉ segment ℝ a b :=
          Set.disjoint_left.mp hDisj₂ (Set.mem_image_of_mem g' h0m1_S₂)
        have hpos_01 : 0 < inner ℝ n (g' (0, 1) - p) :=
          lt_of_le_of_ne (hNonnegN _ hg01_hull)
            (Ne.symm ((hSegIff_t₁ _ hg01_hull).not.mp hg01_not_seg))
        have hpos_0m1 : 0 < inner ℝ n (g' (0, -1) - p) :=
          lt_of_le_of_ne (hNonnegN _ hg0m1_hull)
            (Ne.symm ((hSegIff_t₁ _ hg0m1_hull).not.mp hg0m1_not_seg))
        have hg01_sub : g' (0, 1) - p = u₂_pos' := by
          have h := hG_pos' (0, 1) (by norm_num) (by norm_num) (by norm_num)
          rw [h]; module
        have hg0m1_sub : g' (0, -1) - p = -u₂_neg' := by
          have h := hG_neg' (0, -1) (by norm_num) (by norm_num) (by norm_num)
          rw [h]; module
        let α_pos : ℝ := inner ℝ n u₂_pos'
        let α_neg : ℝ := -inner ℝ n u₂_neg'
        have hα_pos : 0 < α_pos := by dsimp only [α_pos]; rwa [← hg01_sub]
        have hα_neg : 0 < α_neg := by
          dsimp only [α_neg]; rw [← inner_neg_right, ← hg0m1_sub]; exact hpos_0m1
        let r₀ : ℝ := α_neg / α_pos
        have hr₀_pos : 0 < r₀ := div_pos hα_neg hα_pos
        have hγdd_ne : γ * inner ℝ d d ≠ 0 := mul_ne_zero hγ_ne hdd_ne
        let κ_u : ℝ := (-inner ℝ u₂_neg' d - r₀ * inner ℝ u₂_pos' d) / (γ * inner ℝ d d)
        let D_den : ℝ := 1 + r₀ + |κ_u|
        have hD_gt1 : 1 < D_den := by dsimp only [D_den]; linarith [abs_nonneg κ_u]
        have hD_pos : 0 < D_den := by linarith
        let s_star : ℝ := 1 / D_den
        let t_star : ℝ := r₀ * s_star
        let u_star : ℝ := κ_u * s_star
        have hs_pos : 0 < s_star := div_pos zero_lt_one hD_pos
        have hs_le1 : s_star ≤ 1 := div_le_one_of_le₀ (le_of_lt hD_gt1) (le_of_lt hD_pos)
        have ht_pos : 0 < t_star := mul_pos hr₀_pos hs_pos
        have ht_le1 : t_star ≤ 1 := by
          dsimp only [t_star, s_star]
          rw [mul_one_div]
          exact div_le_one_of_le₀ (by dsimp only [D_den]; linarith [abs_nonneg κ_u])
            (le_of_lt hD_pos)
        have hu_le1 : |u_star| ≤ 1 := by
          dsimp only [u_star, s_star]
          rw [abs_mul, abs_of_pos hs_pos, mul_one_div]
          exact div_le_one_of_le₀ (by dsimp only [D_den]; linarith) (le_of_lt hD_pos)
        let q_pos : ℝ × ℝ := (u_star, t_star)
        let q_neg : ℝ × ℝ := (0, -s_star)
        have hq_pos_S₁ : q_pos ∈ S₁ :=
          ⟨⟨hu_le1, abs_le.mpr ⟨by linarith, ht_le1⟩⟩, ht_pos⟩
        have hq_neg_S₂ : q_neg ∈ S₂ :=
          ⟨⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩, by linarith⟩
        have hg_qp_hull : g' q_pos ∈ surfTriHull t₁ :=
          hSub₁ (Set.mem_image_of_mem g' hq_pos_S₁)
        have hg_qn_hull : g' q_neg ∈ surfTriHull t₁ :=
          hSub₂ (Set.mem_image_of_mem g' hq_neg_S₂)
        have hg_qp_sub : g' q_pos - p = (u_star * γ) • d + t_star • u₂_pos' := by
          have h := hG_pos' q_pos hu_le1 (le_of_lt ht_pos) ht_le1
          rw [h, hu₁'_eq]
          module
        have hg_qn_sub : g' q_neg - p = -(s_star • u₂_neg') := by
          have h := hG_neg' q_neg (by norm_num) (by linarith) (by linarith)
          dsimp only [q_neg] at h
          rw [h]
          module
        have hid_eq : inner ℝ (g' q_pos - p) d = inner ℝ (g' q_neg - p) d := by
          have hlhs : inner ℝ (g' q_pos - p) d =
              (u_star * γ) * inner ℝ d d + t_star * inner ℝ u₂_pos' d := by
            rw [hg_qp_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
          have hrhs : inner ℝ (g' q_neg - p) d = -(s_star * inner ℝ u₂_neg' d) := by
            rw [hg_qn_sub, inner_neg_left, real_inner_smul_left]
          have hκ_mul : κ_u * (γ * inner ℝ d d) =
              -inner ℝ u₂_neg' d - r₀ * inner ℝ u₂_pos' d :=
            div_mul_cancel₀ _ hγdd_ne
          rw [hlhs, hrhs]
          dsimp only [u_star, t_star]
          calc (κ_u * s_star * γ) * inner ℝ d d + (r₀ * s_star) * inner ℝ u₂_pos' d
              = s_star * (κ_u * (γ * inner ℝ d d) + r₀ * inner ℝ u₂_pos' d) := by ring
            _ = s_star * ((-inner ℝ u₂_neg' d - r₀ * inner ℝ u₂_pos' d) +
                  r₀ * inner ℝ u₂_pos' d) := by rw [hκ_mul]
            _ = -(s_star * inner ℝ u₂_neg' d) := by ring
        have hin_eq : inner ℝ n (g' q_pos - p) = inner ℝ n (g' q_neg - p) := by
          have hlhs : inner ℝ n (g' q_pos - p) = t_star * inner ℝ n u₂_pos' := by
            rw [hg_qp_sub, inner_add_right, real_inner_smul_right,
              real_inner_smul_right, hnd, mul_zero, zero_add]
          have hrhs : inner ℝ n (g' q_neg - p) = -(s_star * inner ℝ n u₂_neg') := by
            rw [hg_qn_sub, inner_neg_right, real_inner_smul_right]
          have hr₀_mul : r₀ * α_pos = α_neg := div_mul_cancel₀ _ (ne_of_gt hα_pos)
          rw [hlhs, hrhs]
          dsimp only [t_star]
          calc (r₀ * s_star) * inner ℝ n u₂_pos'
              = s_star * (r₀ * α_pos) := by dsimp only [α_pos]; ring
            _ = s_star * α_neg := by rw [hr₀_mul]
            _ = -(s_star * inner ℝ n u₂_neg') := by dsimp only [α_neg]; ring
        have hg_coll : g' q_pos = g' q_neg :=
          hUniq_t₁ (g' q_pos) hg_qp_hull (g' q_neg) hg_qn_hull hid_eq hin_eq
        have hq_coll : q_pos = q_neg := hInjG' hq_pos_S₁.1 hq_neg_S₂.1 hg_coll
        have ht_eq_ns : t_star = -s_star := congrArg Prod.snd hq_coll
        linarith
      exact ⟨t₁, t₂, ht₁, ht₂, hne₁₂, ha₁, hb₁, ha₂, hb₂, hCover⟩
    · 
      let c_line : ℝ → ℝ := fun y => if 0 ≤ y then c_pos * y else c_neg * y
      let S₁ : Set (ℝ × ℝ) := {w : ℝ × ℝ | w ∈ closedSquare2 1 ∧ w.1 < c_line w.2}
      let S₂ : Set (ℝ × ℝ) := {w : ℝ × ℝ | w ∈ closedSquare2 1 ∧ c_line w.2 < w.1}
      let S₁_pos : Set (ℝ × ℝ) :=
        {w : ℝ × ℝ | |w.1| ≤ 1 ∧ 0 ≤ w.2 ∧ w.2 ≤ 1 ∧ w.1 < c_pos * w.2}
      let S₁_neg : Set (ℝ × ℝ) :=
        {w : ℝ × ℝ | |w.1| ≤ 1 ∧ -1 ≤ w.2 ∧ w.2 ≤ 0 ∧ w.1 < c_neg * w.2}
      have hConvS₁pos : Convex ℝ S₁_pos := by
        rintro x ⟨hx1, hx2a, hx2b, hxl⟩ y ⟨hy1, hy2a, hy2b, hyl⟩ α β hα hβ hαβ
        refine ⟨hAbsConv hα hβ hαβ hx1 hy1,
          show 0 ≤ α * x.2 + β * y.2 by nlinarith,
          show α * x.2 + β * y.2 ≤ 1 by nlinarith, ?_⟩
        change α * x.1 + β * y.1 < c_pos * (α * x.2 + β * y.2)
        rcases lt_or_eq_of_le hα with hα_pos | rfl
        · nlinarith
        · have hβ1 : β = 1 := by linarith
          rw [hβ1]; linarith
      have hConvS₁neg : Convex ℝ S₁_neg := by
        rintro x ⟨hx1, hx2a, hx2b, hxl⟩ y ⟨hy1, hy2a, hy2b, hyl⟩ α β hα hβ hαβ
        refine ⟨hAbsConv hα hβ hαβ hx1 hy1,
          show -1 ≤ α * x.2 + β * y.2 by nlinarith,
          show α * x.2 + β * y.2 ≤ 0 by nlinarith, ?_⟩
        change α * x.1 + β * y.1 < c_neg * (α * x.2 + β * y.2)
        rcases lt_or_eq_of_le hα with hα_pos | rfl
        · nlinarith
        · have hβ1 : β = 1 := by linarith
          rw [hβ1]; linarith
      have hEqS₁ : S₁ = S₁_pos ∪ S₁_neg := by
        ext w
        simp only [S₁, S₁_pos, S₁_neg, closedSquare2, c_line, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨⟨hw1, hw2⟩, hlt⟩
          rcases abs_le.mp hw2 with ⟨hw2a, hw2b⟩
          by_cases h0 : 0 ≤ w.2
          · simp only [h0, ↓reduceIte] at hlt
            exact Or.inl ⟨hw1, h0, hw2b, hlt⟩
          · simp only [h0, ↓reduceIte] at hlt
            exact Or.inr ⟨hw1, hw2a, by linarith, hlt⟩
        · rintro (⟨hw1, hw2a, hw2b, hlt⟩ | ⟨hw1, hw2a, hw2b, hlt⟩)
          · refine ⟨⟨hw1, abs_le.mpr ⟨by linarith, hw2b⟩⟩, ?_⟩
            simp only [hw2a, ↓reduceIte]; exact hlt
          · refine ⟨⟨hw1, abs_le.mpr ⟨hw2a, by linarith⟩⟩, ?_⟩
            rcases lt_or_eq_of_le hw2b with hneg | hzero
            · have hn0 : ¬ (0 ≤ w.2) := not_le.mpr hneg
              simp only [hn0, ↓reduceIte]; exact hlt
            · rw [hzero] at hlt ⊢
              simp only [le_refl, ↓reduceIte, mul_zero] at hlt ⊢
              exact hlt
      have hPreS₁ : IsPreconnected S₁ := by
        rw [hEqS₁]
        refine hConvS₁pos.isPreconnected.union (-(1 / 2 : ℝ), (0 : ℝ)) ?_ ?_
          hConvS₁neg.isPreconnected
        · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
        · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

      let S₂_pos : Set (ℝ × ℝ) :=
        {w : ℝ × ℝ | |w.1| ≤ 1 ∧ 0 ≤ w.2 ∧ w.2 ≤ 1 ∧ c_pos * w.2 < w.1}
      let S₂_neg : Set (ℝ × ℝ) :=
        {w : ℝ × ℝ | |w.1| ≤ 1 ∧ -1 ≤ w.2 ∧ w.2 ≤ 0 ∧ c_neg * w.2 < w.1}
      have hConvS₂pos : Convex ℝ S₂_pos := by
        rintro x ⟨hx1, hx2a, hx2b, hxr⟩ y ⟨hy1, hy2a, hy2b, hyr⟩ α β hα hβ hαβ
        refine ⟨hAbsConv hα hβ hαβ hx1 hy1,
          show 0 ≤ α * x.2 + β * y.2 by nlinarith,
          show α * x.2 + β * y.2 ≤ 1 by nlinarith, ?_⟩
        change c_pos * (α * x.2 + β * y.2) < α * x.1 + β * y.1
        rcases lt_or_eq_of_le hα with hα_pos | rfl
        · nlinarith
        · have hβ1 : β = 1 := by linarith
          rw [hβ1]; linarith
      have hConvS₂neg : Convex ℝ S₂_neg := by
        rintro x ⟨hx1, hx2a, hx2b, hxr⟩ y ⟨hy1, hy2a, hy2b, hyr⟩ α β hα hβ hαβ
        refine ⟨hAbsConv hα hβ hαβ hx1 hy1,
          show -1 ≤ α * x.2 + β * y.2 by nlinarith,
          show α * x.2 + β * y.2 ≤ 0 by nlinarith, ?_⟩
        change c_neg * (α * x.2 + β * y.2) < α * x.1 + β * y.1
        rcases lt_or_eq_of_le hα with hα_pos | rfl
        · nlinarith
        · have hβ1 : β = 1 := by linarith
          rw [hβ1]; linarith
      have hEqS₂ : S₂ = S₂_pos ∪ S₂_neg := by
        ext w
        simp only [S₂, S₂_pos, S₂_neg, closedSquare2, c_line, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨⟨hw1, hw2⟩, hgt⟩
          rcases abs_le.mp hw2 with ⟨hw2a, hw2b⟩
          by_cases h0 : 0 ≤ w.2
          · simp only [h0, ↓reduceIte] at hgt
            exact Or.inl ⟨hw1, h0, hw2b, hgt⟩
          · simp only [h0, ↓reduceIte] at hgt
            exact Or.inr ⟨hw1, hw2a, by linarith, hgt⟩
        · rintro (⟨hw1, hw2a, hw2b, hgt⟩ | ⟨hw1, hw2a, hw2b, hgt⟩)
          · refine ⟨⟨hw1, abs_le.mpr ⟨by linarith, hw2b⟩⟩, ?_⟩
            simp only [hw2a, ↓reduceIte]; exact hgt
          · refine ⟨⟨hw1, abs_le.mpr ⟨hw2a, by linarith⟩⟩, ?_⟩
            rcases lt_or_eq_of_le hw2b with hneg | hzero
            · have hn0 : ¬ (0 ≤ w.2) := not_le.mpr hneg
              simp only [hn0, ↓reduceIte]; exact hgt
            · rw [hzero] at hgt ⊢
              simp only [le_refl, ↓reduceIte, mul_zero] at hgt ⊢
              exact hgt
      have hPreS₂ : IsPreconnected S₂ := by
        rw [hEqS₂]
        refine hConvS₂pos.isPreconnected.union ((1 / 2 : ℝ), (0 : ℝ)) ?_ ?_
          hConvS₂neg.isPreconnected
        · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
        · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

      have hmhalf_S₁ : (-(1 / 2 : ℝ), (0 : ℝ)) ∈ S₁ := by
        refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
        simp [c_line]
      have hphalf_S₂ : ((1 / 2 : ℝ), (0 : ℝ)) ∈ S₂ := by
        refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
        simp [c_line]
      have hPreImg₁ : IsPreconnected (g' '' S₁) :=
        hPreS₁.image g' (hContG'.mono (fun _ hw => hw.1))
      have hPreImg₂ : IsPreconnected (g' '' S₂) :=
        hPreS₂.image g' (hContG'.mono (fun _ hw => hw.1))
      have hDisj₁ : Disjoint (g' '' S₁) (segment ℝ a b) := by
        rw [Set.disjoint_left]
        rintro _ ⟨w, ⟨hw_sq, hw_lt⟩, rfl⟩ hseg
        have hw_eq : w.1 = c_line w.2 := (hBr2 w hw_sq).mp ((hSegIffLine w hw_sq).mp hseg)
        linarith
      have hDisj₂ : Disjoint (g' '' S₂) (segment ℝ a b) := by
        rw [Set.disjoint_left]
        rintro _ ⟨w, ⟨hw_sq, hw_gt⟩, rfl⟩ hseg
        have hw_eq : w.1 = c_line w.2 := (hBr2 w hw_sq).mp ((hSegIffLine w hw_sq).mp hseg)
        linarith
      obtain ⟨t₁, ht₁, ha₁, hb₁, hSub₁⟩ := hFunnel (g' '' S₁) hPreImg₁
        ⟨g' (-(1 / 2), 0), Set.mem_image_of_mem g' hmhalf_S₁⟩ hDisj₁
        (by rintro _ ⟨w, hw, rfl⟩; exact hG'_in_Eab w hw.1)
      obtain ⟨t₂, ht₂, ha₂, hb₂, hSub₂⟩ := hFunnel (g' '' S₂) hPreImg₂
        ⟨g' (1 / 2, 0), Set.mem_image_of_mem g' hphalf_S₂⟩ hDisj₂
        (by rintro _ ⟨w, hw, rfl⟩; exact hG'_in_Eab w hw.1)
      have hCover : g' '' closedSquare2 1 ⊆ surfTriHull t₁ ∪ surfTriHull t₂ := by
        rintro _ ⟨w, hw_sq, rfl⟩
        rcases lt_trichotomy w.1 (c_line w.2) with hw_lt | hw_eq | hw_gt
        · exact Or.inl (hSub₁ (Set.mem_image_of_mem g' ⟨hw_sq, hw_lt⟩))
        · have hseg : g' w ∈ segment ℝ a b :=
            (hSegIffLine w hw_sq).mpr ((hBr2 w hw_sq).mpr hw_eq)
          exact Or.inl (segment_subset_convexHull ha₁ hb₁ hseg)
        · exact Or.inr (hSub₂ (Set.mem_image_of_mem g' ⟨hw_sq, hw_gt⟩))
      have hne₁₂ : t₁ ≠ t₂ := by
        intro heq₁₂
        rw [← heq₁₂] at hSub₂
        obtain ⟨_, ⟨n, _, _, hNonnegN, hSegIff_t₁, _⟩⟩ := hTriProps t₁ ht₁ ha₁ hb₁
        have hgm_hull : g' (-(1 / 2), 0) ∈ surfTriHull t₁ :=
          hSub₁ (Set.mem_image_of_mem g' hmhalf_S₁)
        have hgp_hull : g' (1 / 2, 0) ∈ surfTriHull t₁ :=
          hSub₂ (Set.mem_image_of_mem g' hphalf_S₂)
        have hgm_not_seg : g' (-(1 / 2), 0) ∉ segment ℝ a b :=
          Set.disjoint_left.mp hDisj₁ (Set.mem_image_of_mem g' hmhalf_S₁)
        have hgp_not_seg : g' (1 / 2, 0) ∉ segment ℝ a b :=
          Set.disjoint_left.mp hDisj₂ (Set.mem_image_of_mem g' hphalf_S₂)
        have hpos_m : 0 < inner ℝ n (g' (-(1 / 2), 0) - p) :=
          lt_of_le_of_ne (hNonnegN _ hgm_hull)
            (Ne.symm ((hSegIff_t₁ _ hgm_hull).not.mp hgm_not_seg))
        have hpos_p : 0 < inner ℝ n (g' (1 / 2, 0) - p) :=
          lt_of_le_of_ne (hNonnegN _ hgp_hull)
            (Ne.symm ((hSegIff_t₁ _ hgp_hull).not.mp hgp_not_seg))
        have hgm_sub : g' (-(1 / 2), 0) - p = (-(1 / 2 : ℝ)) • u₁' := by
          have h := hG_pos' (-(1 / 2), 0) (by norm_num) (by norm_num) (by norm_num)
          rw [h]; module
        have hgp_sub : g' (1 / 2, 0) - p = (1 / 2 : ℝ) • u₁' := by
          have h := hG_pos' (1 / 2, 0) (by norm_num) (by norm_num) (by norm_num)
          rw [h]; module
        rw [hgm_sub, real_inner_smul_right] at hpos_m
        rw [hgp_sub, real_inner_smul_right] at hpos_p
        linarith
      exact ⟨t₁, t₂, ht₁, ht₂, hne₁₂, ha₁, hb₁, ha₂, hb₂, hCover⟩

  obtain ⟨t₁, t₂, ht₁, ht₂, hne₁₂, ha₁, hb₁, ha₂, hb₂, hCover⟩ := hTwoTris

  have hAtMostTwo : ∀ t₃ ∈ K, a ∈ surfTriVerts t₃ → b ∈ surfTriVerts t₃ →
      t₃ = t₁ ∨ t₃ = t₂ := by
    intro t₃ ht₃ ha₃ hb₃
    by_contra hnot
    rcases not_or.mp hnot with ⟨hne₃₁, hne₃₂⟩
    obtain ⟨hRay₃, _⟩ := hTriProps t₃ ht₃ ha₃ hb₃
    obtain ⟨q, hq_hull₃, hq_norm, hq_not_seg⟩ := hRay₃ δ' hδ'
    have hq_car : q ∈ surfCarrier K := Set.mem_biUnion ht₃ hq_hull₃
    obtain ⟨w, hw1, hw2, hgw_q⟩ := hSurjLoc' q hq_car hq_norm
    have hq_cov : q ∈ surfTriHull t₁ ∪ surfTriHull t₂ :=
      hCover ⟨w, ⟨le_of_lt hw1, le_of_lt hw2⟩, hgw_q⟩
    rcases hq_cov with hq₁ | hq₂
    · have hq_seg : q ∈ segment ℝ a b := by
        rw [← hInterPair t₃ ht₃ t₁ ht₁ hne₃₁ ha₃ hb₃ ha₁ hb₁]
        exact ⟨hq_hull₃, hq₁⟩
      exact hq_not_seg hq_seg
    · have hq_seg : q ∈ segment ℝ a b := by
        rw [← hInterPair t₃ ht₃ t₂ ht₂ hne₃₂ ha₃ hb₃ ha₂ hb₂]
        exact ⟨hq_hull₃, hq₂⟩
      exact hq_not_seg hq_seg

  rcases hAtMostTwo t₀ ht₀ ha hb with ht₀_eq₁ | ht₀_eq₂
  · refine ⟨t₂, ⟨ht₂, ?_, ha₂, hb₂⟩, ?_⟩
    · rw [ht₀_eq₁]; exact hne₁₂.symm
    · rintro t' ⟨ht', hne', ha', hb'⟩
      rcases hAtMostTwo t' ht' ha' hb' with rfl | rfl
      · exact absurd ht₀_eq₁.symm hne'
      · rfl
  · refine ⟨t₁, ⟨ht₁, ?_, ha₁, hb₁⟩, ?_⟩
    · rw [ht₀_eq₂]; exact hne₁₂
    · rintro t' ⟨ht', hne', ha', hb'⟩
      rcases hAtMostTwo t' ht' ha' hb' with rfl | rfl
      · rfl
      · exact absurd ht₀_eq₂.symm hne'


theorem punctured_cube_bdry_nbhd_preconnected (x₀ : R3) (hx₀ : x₀ ∈ plCubeBdry 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
        IsPreconnected {x : R3 | x ∈ plCubeBdry 1 ∧ x ≠ x₀ ∧ ∀ i : Fin 3, |x i - x₀ i| < r} :=
by
  classical
  let U : R3 → ℝ → Set R3 := fun p₀ r =>
    {x : R3 | x ∈ plCubeBdry 1 ∧ x ≠ p₀ ∧ ∀ i : Fin 3, |x i - p₀ i| < r}
  change ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Set.Ioo (0 : ℝ) r₀, IsPreconnected (U x₀ r)

  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hNeOfCoord : ∀ {x y : R3} (i : Fin 3), x i ≠ y i → x ≠ y := by
    intro x y i hne heq
    exact hne (congrArg (fun z : R3 => z i) heq)
  have hNotAllEq : ∀ {x y : R3}, x ≠ y → ¬ (x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2) := by
    rintro x y hne ⟨h0, h1, h2⟩
    apply hne
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hBdryIff : ∀ x : R3,
      x ∈ plCubeBdry 1 ↔
        (|x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1) ∧ (|x 0| = 1 ∨ |x 1| = 1 ∨ |x 2| = 1) := by
    intro x
    constructor
    · rintro ⟨hclosed, hnotopen⟩
      refine ⟨⟨hclosed 0, hclosed 1, hclosed 2⟩, ?_⟩
      by_contra hnone
      have h0 : |x 0| ≠ 1 := fun e => hnone (Or.inl e)
      have h1 : |x 1| ≠ 1 := fun e => hnone (Or.inr (Or.inl e))
      have h2 : |x 2| ≠ 1 := fun e => hnone (Or.inr (Or.inr e))
      apply hnotopen
      intro i
      fin_cases i
      · exact lt_of_le_of_ne (hclosed 0) h0
      · exact lt_of_le_of_ne (hclosed 1) h1
      · exact lt_of_le_of_ne (hclosed 2) h2
    · rintro ⟨⟨hc0, hc1, hc2⟩, heq⟩
      refine ⟨?_, ?_⟩
      · intro i
        fin_cases i
        · exact hc0
        · exact hc1
        · exact hc2
      · intro hopen
        have h0 : |x 0| < 1 := hopen 0
        have h1 : |x 1| < 1 := hopen 1
        have h2 : |x 2| < 1 := hopen 2
        rcases heq with e0 | e1 | e2 <;> linarith

  let box3 : Set ℝ → Set ℝ → Set ℝ → Set R3 := fun S₀ S₁ S₂ =>
    {x : R3 | x 0 ∈ S₀ ∧ x 1 ∈ S₁ ∧ x 2 ∈ S₂}
  have hBoxPre : ∀ {S₀ S₁ S₂ : Set ℝ},
      Convex ℝ S₀ → Convex ℝ S₁ → Convex ℝ S₂ → IsPreconnected (box3 S₀ S₁ S₂) := by
    intro S₀ S₁ S₂ h0 h1 h2
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    have hc0 : (a • x + b • y) 0 = a • x 0 + b • y 0 := rfl
    have hc1 : (a • x + b • y) 1 = a • x 1 + b • y 1 := rfl
    have hc2 : (a • x + b • y) 2 = a • x 2 + b • y 2 := rfl
    change (a • x + b • y) 0 ∈ S₀ ∧ (a • x + b • y) 1 ∈ S₁ ∧ (a • x + b • y) 2 ∈ S₂
    refine ⟨?_, ?_, ?_⟩
    · rw [hc0]; exact h0 hx.1 hy.1 ha hb hab
    · rw [hc1]; exact h1 hx.2.1 hy.2.1 ha hb hab
    · rw [hc2]; exact h2 hx.2.2 hy.2.2 ha hb hab

  let T : Equiv.Perm (Fin 3) → (Fin 3 → ℝ) → R3 → R3 := fun π s x =>
    WithLp.toLp 2 (fun i : Fin 3 => s i * x (π i))
  have hT_app : ∀ (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ) (x : R3) (i : Fin 3),
      (T π s x) i = s i * x (π i) := by
    intro π s x i; simp [T]
  have hContT : ∀ (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ), Continuous (T π s) := by
    intro π s
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i =>
        continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (π i)))
  have hLeftT : ∀ (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ),
      (∀ i : Fin 3, s i = 1 ∨ s i = -1) →
      ∀ x : R3, T π.symm (fun j => s (π.symm j)) (T π s x) = x := by
    intro π s hs x
    ext j
    change (T π.symm (fun k => s (π.symm k)) (T π s x)) j = x j
    rw [hT_app, hT_app, Equiv.apply_symm_apply]
    rcases hs (π.symm j) with h1 | hneg1
    · rw [h1]; ring
    · rw [hneg1]; ring
  have hMapsU : ∀ (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ),
      (∀ i : Fin 3, s i = 1 ∨ s i = -1) →
      ∀ (z₀ : R3) (r : ℝ) (z : R3), z ∈ U z₀ r → T π s z ∈ U (T π s z₀) r := by
    intro π s hs z₀ r z ⟨⟨hz_closed, hz_notopen⟩, hz_ne, hz_dist⟩
    have hs_abs : ∀ i : Fin 3, |s i| = 1 := by
      intro i
      rcases hs i with h | h <;> simp [h]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i
      rw [hT_app, abs_mul, hs_abs i, one_mul]
      exact hz_closed (π i)
    · intro hopen
      apply hz_notopen
      intro j
      have hlt : |(T π s z) (π.symm j)| < 1 := hopen (π.symm j)
      rw [hT_app, Equiv.apply_symm_apply, abs_mul, hs_abs (π.symm j), one_mul] at hlt
      exact hlt
    · intro hEq
      apply hz_ne
      calc z = T π.symm (fun j => s (π.symm j)) (T π s z) := (hLeftT π s hs z).symm
        _ = T π.symm (fun j => s (π.symm j)) (T π s z₀) := by rw [hEq]
        _ = z₀ := hLeftT π s hs z₀
    · intro i
      rw [hT_app, hT_app, ← mul_sub, abs_mul, hs_abs i, one_mul]
      exact hz_dist (π i)
  have hPreTrans : ∀ (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ),
      (∀ i : Fin 3, s i = 1 ∨ s i = -1) →
      ∀ (z₀ : R3) (r : ℝ), IsPreconnected (U (T π s z₀) r) → IsPreconnected (U z₀ r) := by
    intro π s hs z₀ r hPre
    let s_inv : Fin 3 → ℝ := fun j => s (π.symm j)
    have hs_inv : ∀ j : Fin 3, s_inv j = 1 ∨ s_inv j = -1 := fun j => hs (π.symm j)
    have hImg : T π.symm s_inv '' U (T π s z₀) r = U z₀ r := by
      apply Set.Subset.antisymm
      · rintro _ ⟨y, hy, rfl⟩
        have hmem := hMapsU π.symm s_inv hs_inv (T π s z₀) r y hy
        rwa [hLeftT π s hs z₀] at hmem
      · intro z hz
        exact ⟨T π s z, hMapsU π s hs z₀ r z hz, hLeftT π s hs z⟩
    rw [← hImg]
    exact hPre.image (T π.symm s_inv) (hContT π.symm s_inv).continuousOn

  let s₀ : Fin 3 → ℝ := fun j => if 0 ≤ x₀ j then 1 else -1
  have hs₀_pm : ∀ j : Fin 3, s₀ j = 1 ∨ s₀ j = -1 := by
    intro j
    dsimp only [s₀]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hs₀_mul : ∀ j : Fin 3, s₀ j * x₀ j = |x₀ j| := by
    intro j
    dsimp only [s₀]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hReduce : ∀ π : Equiv.Perm (Fin 3),
      (∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
        IsPreconnected (U (BraidClosure.mkR3 (|x₀ (π 0)|) (|x₀ (π 1)|) (|x₀ (π 2)|)) r)) →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Set.Ioo (0 : ℝ) r₀, IsPreconnected (U x₀ r) := by
    intro π ⟨r₀, hr₀, hPre⟩
    let s : Fin 3 → ℝ := fun i => s₀ (π i)
    have hs : ∀ i : Fin 3, s i = 1 ∨ s i = -1 := fun i => hs₀_pm (π i)
    have hTx₀ : T π s x₀ = BraidClosure.mkR3 (|x₀ (π 0)|) (|x₀ (π 1)|) (|x₀ (π 2)|) := by
      ext i
      change (T π s x₀) i = (BraidClosure.mkR3 (|x₀ (π 0)|) (|x₀ (π 1)|) (|x₀ (π 2)|)) i
      rw [hT_app]
      dsimp only [s]
      rw [hs₀_mul (π i)]
      fin_cases i
      · exact (hMk0 _ _ _).symm
      · exact (hMk1 _ _ _).symm
      · exact (hMk2 _ _ _).symm
    refine ⟨r₀, hr₀, fun r hr => ?_⟩
    apply hPreTrans π s hs x₀ r
    rw [hTx₀]
    exact hPre r hr

  have hTangBounds : ∀ {a₀ r t : ℝ}, |a₀| + r < 1 → t ∈ Set.Ioo (a₀ - r) (a₀ + r) →
      |t| < 1 ∧ |t - a₀| < r := by
    intro a₀ r t har ⟨ht1, ht2⟩
    have ha1 : -a₀ ≤ |a₀| := neg_le_abs a₀
    have ha2 : a₀ ≤ |a₀| := le_abs_self a₀
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hTangFromDist : ∀ {a₀ r t : ℝ}, |a₀| + r < 1 → |t - a₀| < r →
      t ∈ Set.Ioo (a₀ - r) (a₀ + r) ∧ |t| < 1 := by
    intro a₀ r t har hdist
    rcases abs_lt.mp hdist with ⟨hd1, hd2⟩
    have ha1 : -a₀ ≤ |a₀| := neg_le_abs a₀
    have ha2 : a₀ ≤ |a₀| := le_abs_self a₀
    exact ⟨⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hPinFromDist : ∀ {r t : ℝ}, r < 1 / 2 → |t| ≤ 1 → |t - 1| < r →
      t ∈ Set.Ioc (1 - r) 1 ∧ (|t| = 1 → t = 1) := by
    intro r t hr hle hdist
    rcases abs_lt.mp hdist with ⟨hd1, _⟩
    rcases abs_le.mp hle with ⟨_, hle2⟩
    have ht_pos : 0 < t := by linarith
    refine ⟨⟨by linarith, hle2⟩, fun habs => ?_⟩
    rwa [abs_of_pos ht_pos] at habs
  have hPinBounds : ∀ {r t : ℝ}, r < 1 / 2 → t ∈ Set.Ioc (1 - r) 1 →
      |t| ≤ 1 ∧ |t - 1| < r := by
    intro r t hr ⟨ht1, ht2⟩
    exact ⟨abs_le.mpr ⟨by linarith, ht2⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

  have hCase1 : ∀ a₀ b₀ : ℝ, |a₀| < 1 → |b₀| < 1 →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
        IsPreconnected (U (BraidClosure.mkR3 a₀ b₀ 1) r) := by
    intro a₀ b₀ ha₀ hb₀
    let p₀ : R3 := BraidClosure.mkR3 a₀ b₀ 1
    let r₀ : ℝ := min (1 / 2) (min (1 - |a₀|) (1 - |b₀|))
    have hr₀ : 0 < r₀ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
    refine ⟨r₀, hr₀, fun r ⟨hr_pos, hr_lt⟩ => ?_⟩
    have hr_half : r < 1 / 2 := lt_of_lt_of_le hr_lt (min_le_left _ _)
    have hr_min2 : r < min (1 - |a₀|) (1 - |b₀|) := lt_of_lt_of_le hr_lt (min_le_right _ _)
    have har : |a₀| + r < 1 := by linarith [min_le_left (1 - |a₀|) (1 - |b₀|)]
    have hbr : |b₀| + r < 1 := by linarith [min_le_right (1 - |a₀|) (1 - |b₀|)]
    let R_N : Set R3 := box3 (Set.Ioo (a₀ - r) (a₀ + r)) (Set.Ioo b₀ (b₀ + r)) {1}
    let R_E : Set R3 := box3 (Set.Ioo a₀ (a₀ + r)) (Set.Ioo (b₀ - r) (b₀ + r)) {1}
    let R_S : Set R3 := box3 (Set.Ioo (a₀ - r) (a₀ + r)) (Set.Ioo (b₀ - r) b₀) {1}
    let R_W : Set R3 := box3 (Set.Ioo (a₀ - r) a₀) (Set.Ioo (b₀ - r) (b₀ + r)) {1}
    have hPN : IsPreconnected R_N := hBoxPre (convex_Ioo _ _) (convex_Ioo _ _) (convex_singleton _)
    have hPE : IsPreconnected R_E := hBoxPre (convex_Ioo _ _) (convex_Ioo _ _) (convex_singleton _)
    have hPS : IsPreconnected R_S := hBoxPre (convex_Ioo _ _) (convex_Ioo _ _) (convex_singleton _)
    have hPW : IsPreconnected R_W := hBoxPre (convex_Ioo _ _) (convex_Ioo _ _) (convex_singleton _)
    have hNE : IsPreconnected (R_N ∪ R_E) := by
      refine hPN.union (BraidClosure.mkR3 (a₀ + r / 2) (b₀ + r / 2) 1) ?_ ?_ hPE
      · exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩, hMk2 _ _ _⟩
      · exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩, hMk2 _ _ _⟩
    have hNES : IsPreconnected ((R_N ∪ R_E) ∪ R_S) := by
      refine hNE.union (BraidClosure.mkR3 (a₀ + r / 2) (b₀ - r / 2) 1) ?_ ?_ hPS
      · right
        exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩, hMk2 _ _ _⟩
      · exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩, hMk2 _ _ _⟩
    have hNESW : IsPreconnected (((R_N ∪ R_E) ∪ R_S) ∪ R_W) := by
      refine hNES.union (BraidClosure.mkR3 (a₀ - r / 2) (b₀ - r / 2) 1) ?_ ?_ hPW
      · right
        exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩, hMk2 _ _ _⟩
      · exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩, hMk2 _ _ _⟩
    have hSubU1 : ∀ x : R3,
        x 0 ∈ Set.Ioo (a₀ - r) (a₀ + r) →
        x 1 ∈ Set.Ioo (b₀ - r) (b₀ + r) →
        x 2 = 1 → x ≠ p₀ → x ∈ U p₀ r := by
      intro x hx0 hx1 hx2 hne
      obtain ⟨h0_abs, h0_dist⟩ := hTangBounds har hx0
      obtain ⟨h1_abs, h1_dist⟩ := hTangBounds hbr hx1
      have hx2_abs : |x 2| = 1 := by rw [hx2]; norm_num
      refine ⟨(hBdryIff x).mpr ⟨⟨le_of_lt h0_abs, le_of_lt h1_abs, le_of_eq hx2_abs⟩, Or.inr (Or.inr hx2_abs)⟩,
        hne, fun i => ?_⟩
      fin_cases i
      · change |x 0 - p₀ 0| < r; dsimp only [p₀]; rw [hMk0]; exact h0_dist
      · change |x 1 - p₀ 1| < r; dsimp only [p₀]; rw [hMk1]; exact h1_dist
      · change |x 2 - p₀ 2| < r; dsimp only [p₀]; rw [hMk2, hx2, sub_self, abs_zero]; exact hr_pos
    have hEq : U p₀ r = (((R_N ∪ R_E) ∪ R_S) ∪ R_W) := by
      apply Set.Subset.antisymm
      · intro x ⟨hx_bdry, hx_ne, hx_dist⟩
        rcases (hBdryIff x).mp hx_bdry with ⟨⟨hc0, hc1, hc2⟩, heq_bdry⟩
        have hd0 : |x 0 - a₀| < r := by simpa only [p₀, hMk0] using hx_dist 0
        have hd1 : |x 1 - b₀| < r := by simpa only [p₀, hMk1] using hx_dist 1
        have hd2 : |x 2 - 1| < r := by simpa only [p₀, hMk2] using hx_dist 2
        obtain ⟨hx0_Ioo, hx0_lt1⟩ := hTangFromDist har hd0
        obtain ⟨hx1_Ioo, hx1_lt1⟩ := hTangFromDist hbr hd1
        obtain ⟨_, hx2_eq_imp⟩ := hPinFromDist hr_half hc2 hd2
        have hx2_abs1 : |x 2| = 1 := by
          rcases heq_bdry with e0 | e1 | e2
          · linarith
          · linarith
          · exact e2
        have hx2_eq1 : x 2 = 1 := hx2_eq_imp hx2_abs1
        have hnot_both : ¬ (x 0 = a₀ ∧ x 1 = b₀) := by
          rintro ⟨e0, e1⟩
          exact hNotAllEq hx_ne ⟨e0.trans (hMk0 a₀ b₀ 1).symm,
            e1.trans (hMk1 a₀ b₀ 1).symm, hx2_eq1.trans (hMk2 a₀ b₀ 1).symm⟩
        rcases lt_trichotomy (x 1) b₀ with hy_lt | hy_eq | hy_gt
        · exact Or.inl (Or.inr ⟨hx0_Ioo, ⟨hx1_Ioo.1, hy_lt⟩, hx2_eq1⟩)
        · rcases lt_trichotomy (x 0) a₀ with hx_lt | hx_eq | hx_gt
          · exact Or.inr ⟨⟨hx0_Ioo.1, hx_lt⟩, hx1_Ioo, hx2_eq1⟩
          · exact absurd ⟨hx_eq, hy_eq⟩ hnot_both
          · exact Or.inl (Or.inl (Or.inr ⟨⟨hx_gt, hx0_Ioo.2⟩, hx1_Ioo, hx2_eq1⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨hx0_Ioo, ⟨hy_gt, hx1_Ioo.2⟩, hx2_eq1⟩))
      · intro x hx
        rcases hx with ((⟨hx0, hx1, hx2⟩ | ⟨hx0, hx1, hx2⟩) | ⟨hx0, hx1, hx2⟩) | ⟨hx0, hx1, hx2⟩
        · exact hSubU1 x hx0 ⟨by linarith [hx1.1], hx1.2⟩ hx2
            (hNeOfCoord 1 (by dsimp only [p₀]; rw [hMk1]; linarith [hx1.1]))
        · exact hSubU1 x ⟨by linarith [hx0.1], hx0.2⟩ hx1 hx2
            (hNeOfCoord 0 (by dsimp only [p₀]; rw [hMk0]; linarith [hx0.1]))
        · exact hSubU1 x hx0 ⟨hx1.1, by linarith [hx1.2]⟩ hx2
            (hNeOfCoord 1 (by dsimp only [p₀]; rw [hMk1]; linarith [hx1.2]))
        · exact hSubU1 x ⟨hx0.1, by linarith [hx0.2]⟩ hx1 hx2
            (hNeOfCoord 0 (by dsimp only [p₀]; rw [hMk0]; linarith [hx0.2]))
    rw [hEq]
    exact hNESW

  have hCase2 : ∀ a₀ : ℝ, |a₀| < 1 →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
        IsPreconnected (U (BraidClosure.mkR3 a₀ 1 1) r) := by
    intro a₀ ha₀
    let p₀ : R3 := BraidClosure.mkR3 a₀ 1 1
    let r₀ : ℝ := min (1 / 2) (1 - |a₀|)
    have hr₀ : 0 < r₀ := lt_min (by norm_num) (by linarith)
    refine ⟨r₀, hr₀, fun r ⟨hr_pos, hr_lt⟩ => ?_⟩
    have hr_half : r < 1 / 2 := lt_of_lt_of_le hr_lt (min_le_left _ _)
    have har : |a₀| + r < 1 := by linarith [lt_of_lt_of_le hr_lt (min_le_right _ _)]
    let C₁ : Set R3 := box3 (Set.Ioo (a₀ - r) (a₀ + r)) (Set.Ioo (1 - r) 1) {1}
    let C₂ : Set R3 := box3 (Set.Ioo a₀ (a₀ + r)) (Set.Ioc (1 - r) 1) {1}
    let C₃ : Set R3 := box3 (Set.Ioo (a₀ - r) a₀) (Set.Ioc (1 - r) 1) {1}
    let C₄ : Set R3 := box3 (Set.Ioo a₀ (a₀ + r)) {1} (Set.Ioc (1 - r) 1)
    let C₅ : Set R3 := box3 (Set.Ioo (a₀ - r) (a₀ + r)) {1} (Set.Ioo (1 - r) 1)
    have hP1 : IsPreconnected C₁ := hBoxPre (convex_Ioo _ _) (convex_Ioo _ _) (convex_singleton _)
    have hP2 : IsPreconnected C₂ := hBoxPre (convex_Ioo _ _) (convex_Ioc _ _) (convex_singleton _)
    have hP3 : IsPreconnected C₃ := hBoxPre (convex_Ioo _ _) (convex_Ioc _ _) (convex_singleton _)
    have hP4 : IsPreconnected C₄ := hBoxPre (convex_Ioo _ _) (convex_singleton _) (convex_Ioc _ _)
    have hP5 : IsPreconnected C₅ := hBoxPre (convex_Ioo _ _) (convex_singleton _) (convex_Ioo _ _)
    have h12 : IsPreconnected (C₁ ∪ C₂) := by
      refine hP1.union (BraidClosure.mkR3 (a₀ + r / 2) (1 - r / 2) 1) ?_ ?_ hP2
      · exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩, hMk2 _ _ _⟩
      · exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩, hMk2 _ _ _⟩
    have h123 : IsPreconnected ((C₁ ∪ C₂) ∪ C₃) := by
      refine h12.union (BraidClosure.mkR3 (a₀ - r / 2) (1 - r / 2) 1) ?_ ?_ hP3
      · left
        exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩, hMk2 _ _ _⟩
      · exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩, hMk2 _ _ _⟩
    have h1234 : IsPreconnected (((C₁ ∪ C₂) ∪ C₃) ∪ C₄) := by
      refine h123.union (BraidClosure.mkR3 (a₀ + r / 2) 1 1) ?_ ?_ hP4
      · left; right
        exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          ⟨by rw [hMk1]; linarith, by rw [hMk1]⟩, hMk2 _ _ _⟩
      · exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          hMk1 _ _ _, ⟨by rw [hMk2]; linarith, by rw [hMk2]⟩⟩
    have h12345 : IsPreconnected ((((C₁ ∪ C₂) ∪ C₃) ∪ C₄) ∪ C₅) := by
      refine h1234.union (BraidClosure.mkR3 (a₀ + r / 2) 1 (1 - r / 2)) ?_ ?_ hP5
      · right
        exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          hMk1 _ _ _, ⟨by rw [hMk2]; linarith, by rw [hMk2]; linarith⟩⟩
      · exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          hMk1 _ _ _, ⟨by rw [hMk2]; linarith, by rw [hMk2]; linarith⟩⟩
    have hOneInIoc : (1 : ℝ) ∈ Set.Ioc (1 - r) 1 := ⟨by linarith, le_rfl⟩
    have hSubU2 : ∀ x : R3,
        x 0 ∈ Set.Ioo (a₀ - r) (a₀ + r) →
        x 1 ∈ Set.Ioc (1 - r) 1 →
        x 2 ∈ Set.Ioc (1 - r) 1 →
        (x 1 = 1 ∨ x 2 = 1) → x ≠ p₀ → x ∈ U p₀ r := by
      intro x hx0 hx1 hx2 hpin hne
      obtain ⟨h0_abs, h0_dist⟩ := hTangBounds har hx0
      obtain ⟨h1_abs, h1_dist⟩ := hPinBounds hr_half hx1
      obtain ⟨h2_abs, h2_dist⟩ := hPinBounds hr_half hx2
      have hbdry_or : |x 0| = 1 ∨ |x 1| = 1 ∨ |x 2| = 1 := by
        rcases hpin with e1 | e2
        · exact Or.inr (Or.inl (by rw [e1]; norm_num))
        · exact Or.inr (Or.inr (by rw [e2]; norm_num))
      refine ⟨(hBdryIff x).mpr ⟨⟨le_of_lt h0_abs, h1_abs, h2_abs⟩, hbdry_or⟩, hne, fun i => ?_⟩
      fin_cases i
      · change |x 0 - p₀ 0| < r; dsimp only [p₀]; rw [hMk0]; exact h0_dist
      · change |x 1 - p₀ 1| < r; dsimp only [p₀]; rw [hMk1]; exact h1_dist
      · change |x 2 - p₀ 2| < r; dsimp only [p₀]; rw [hMk2]; exact h2_dist
    have hEq : U p₀ r = ((((C₁ ∪ C₂) ∪ C₃) ∪ C₄) ∪ C₅) := by
      apply Set.Subset.antisymm
      · intro x ⟨hx_bdry, hx_ne, hx_dist⟩
        rcases (hBdryIff x).mp hx_bdry with ⟨⟨hc0, hc1, hc2⟩, heq_bdry⟩
        have hd0 : |x 0 - a₀| < r := by simpa only [p₀, hMk0] using hx_dist 0
        have hd1 : |x 1 - 1| < r := by simpa only [p₀, hMk1] using hx_dist 1
        have hd2 : |x 2 - 1| < r := by simpa only [p₀, hMk2] using hx_dist 2
        obtain ⟨hx0_Ioo, hx0_lt1⟩ := hTangFromDist har hd0
        obtain ⟨hx1_Ioc, hx1_eq_imp⟩ := hPinFromDist hr_half hc1 hd1
        obtain ⟨hx2_Ioc, hx2_eq_imp⟩ := hPinFromDist hr_half hc2 hd2
        have hpin12 : x 1 = 1 ∨ x 2 = 1 := by
          rcases heq_bdry with e0 | e1 | e2
          · linarith
          · exact Or.inl (hx1_eq_imp e1)
          · exact Or.inr (hx2_eq_imp e2)
        rcases lt_or_eq_of_le hx2_Ioc.2 with hz_lt | hz_eq
        · have hy_eq : x 1 = 1 := hpin12.resolve_right (ne_of_lt hz_lt)
          exact Or.inr ⟨hx0_Ioo, hy_eq, ⟨hx2_Ioc.1, hz_lt⟩⟩
        · rcases lt_or_eq_of_le hx1_Ioc.2 with hy_lt | hy_eq
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hx0_Ioo, ⟨hx1_Ioc.1, hy_lt⟩, hz_eq⟩)))
          · have hx0_ne : x 0 ≠ a₀ := fun e0 =>
              hNotAllEq hx_ne ⟨e0.trans (hMk0 a₀ 1 1).symm,
                hy_eq.trans (hMk1 a₀ 1 1).symm, hz_eq.trans (hMk2 a₀ 1 1).symm⟩
            rcases lt_trichotomy (x 0) a₀ with hx_lt | hx_eq | hx_gt
            · exact Or.inl (Or.inl (Or.inr ⟨⟨hx0_Ioo.1, hx_lt⟩, hx1_Ioc, hz_eq⟩))
            · exact absurd hx_eq hx0_ne
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hx_gt, hx0_Ioo.2⟩, hx1_Ioc, hz_eq⟩)))
      · intro x hx
        rcases hx with (((⟨hx0, hx1, hx2⟩ | ⟨hx0, hx1, hx2⟩) | ⟨hx0, hx1, hx2⟩) | ⟨hx0, hx1, hx2⟩) |
            ⟨hx0, hx1, hx2⟩
        · exact hSubU2 x hx0 (Set.Ioo_subset_Ioc_self hx1) (hx2.symm ▸ hOneInIoc) (Or.inr hx2)
            (hNeOfCoord 1 (by dsimp only [p₀]; rw [hMk1]; exact ne_of_lt hx1.2))
        · exact hSubU2 x ⟨by linarith [hx0.1], hx0.2⟩ hx1 (hx2.symm ▸ hOneInIoc) (Or.inr hx2)
            (hNeOfCoord 0 (by dsimp only [p₀]; rw [hMk0]; linarith [hx0.1]))
        · exact hSubU2 x ⟨hx0.1, by linarith [hx0.2]⟩ hx1 (hx2.symm ▸ hOneInIoc) (Or.inr hx2)
            (hNeOfCoord 0 (by dsimp only [p₀]; rw [hMk0]; linarith [hx0.2]))
        · exact hSubU2 x ⟨by linarith [hx0.1], hx0.2⟩ (hx1.symm ▸ hOneInIoc) hx2 (Or.inl hx1)
            (hNeOfCoord 0 (by dsimp only [p₀]; rw [hMk0]; linarith [hx0.1]))
        · exact hSubU2 x hx0 (hx1.symm ▸ hOneInIoc) (Set.Ioo_subset_Ioc_self hx2) (Or.inl hx1)
            (hNeOfCoord 2 (by dsimp only [p₀]; rw [hMk2]; exact ne_of_lt hx2.2))
    rw [hEq]
    exact h12345

  have hCase3 : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
      IsPreconnected (U (BraidClosure.mkR3 1 1 1) r) := by
    let p₀ : R3 := BraidClosure.mkR3 1 1 1
    refine ⟨1 / 2, by norm_num, fun r ⟨hr_pos, hr_half⟩ => ?_⟩
    let B₂₀ : Set R3 := box3 (Set.Ioo (1 - r) 1) (Set.Ioc (1 - r) 1) {1}
    let B₂₁ : Set R3 := box3 (Set.Ioc (1 - r) 1) (Set.Ioo (1 - r) 1) {1}
    let B₁₀ : Set R3 := box3 (Set.Ioo (1 - r) 1) {1} (Set.Ioc (1 - r) 1)
    let B₁₂ : Set R3 := box3 (Set.Ioc (1 - r) 1) {1} (Set.Ioo (1 - r) 1)
    let B₀₁ : Set R3 := box3 {1} (Set.Ioo (1 - r) 1) (Set.Ioc (1 - r) 1)
    let B₀₂ : Set R3 := box3 {1} (Set.Ioc (1 - r) 1) (Set.Ioo (1 - r) 1)
    have hP20 : IsPreconnected B₂₀ := hBoxPre (convex_Ioo _ _) (convex_Ioc _ _) (convex_singleton _)
    have hP21 : IsPreconnected B₂₁ := hBoxPre (convex_Ioc _ _) (convex_Ioo _ _) (convex_singleton _)
    have hP10 : IsPreconnected B₁₀ := hBoxPre (convex_Ioo _ _) (convex_singleton _) (convex_Ioc _ _)
    have hP12 : IsPreconnected B₁₂ := hBoxPre (convex_Ioc _ _) (convex_singleton _) (convex_Ioo _ _)
    have hP01 : IsPreconnected B₀₁ := hBoxPre (convex_singleton _) (convex_Ioo _ _) (convex_Ioc _ _)
    have hP02 : IsPreconnected B₀₂ := hBoxPre (convex_singleton _) (convex_Ioc _ _) (convex_Ioo _ _)
    have hU2 : IsPreconnected (B₂₀ ∪ B₂₁) := by
      refine hP20.union (BraidClosure.mkR3 (1 - r / 2) (1 - r / 2) 1) ?_ ?_ hP21
      · exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩, hMk2 _ _ _⟩
      · exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩, hMk2 _ _ _⟩
    have hU3 : IsPreconnected ((B₂₀ ∪ B₂₁) ∪ B₁₀) := by
      refine hU2.union (BraidClosure.mkR3 (1 - r / 2) 1 1) ?_ ?_ hP10
      · left
        exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          ⟨by rw [hMk1]; linarith, by rw [hMk1]⟩, hMk2 _ _ _⟩
      · exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          hMk1 _ _ _, ⟨by rw [hMk2]; linarith, by rw [hMk2]⟩⟩
    have hU4 : IsPreconnected (((B₂₀ ∪ B₂₁) ∪ B₁₀) ∪ B₁₂) := by
      refine hU3.union (BraidClosure.mkR3 (1 - r / 2) 1 (1 - r / 2)) ?_ ?_ hP12
      · right
        exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          hMk1 _ _ _, ⟨by rw [hMk2]; linarith, by rw [hMk2]; linarith⟩⟩
      · exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]; linarith⟩,
          hMk1 _ _ _, ⟨by rw [hMk2]; linarith, by rw [hMk2]; linarith⟩⟩
    have hU5 : IsPreconnected ((((B₂₀ ∪ B₂₁) ∪ B₁₀) ∪ B₁₂) ∪ B₀₁) := by
      refine hU4.union (BraidClosure.mkR3 1 (1 - r / 2) 1) ?_ ?_ hP01
      · left; left; right
        exact ⟨⟨by rw [hMk0]; linarith, by rw [hMk0]⟩,
          ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩, hMk2 _ _ _⟩
      · exact ⟨hMk0 _ _ _, ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩,
          ⟨by rw [hMk2]; linarith, by rw [hMk2]⟩⟩
    have hU6 : IsPreconnected (((((B₂₀ ∪ B₂₁) ∪ B₁₀) ∪ B₁₂) ∪ B₀₁) ∪ B₀₂) := by
      refine hU5.union (BraidClosure.mkR3 1 (1 - r / 2) (1 - r / 2)) ?_ ?_ hP02
      · right
        exact ⟨hMk0 _ _ _, ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩,
          ⟨by rw [hMk2]; linarith, by rw [hMk2]; linarith⟩⟩
      · exact ⟨hMk0 _ _ _, ⟨by rw [hMk1]; linarith, by rw [hMk1]; linarith⟩,
          ⟨by rw [hMk2]; linarith, by rw [hMk2]; linarith⟩⟩
    have hOneInIoc : (1 : ℝ) ∈ Set.Ioc (1 - r) 1 := ⟨by linarith, le_rfl⟩
    have hSubU3 : ∀ x : R3,
        x 0 ∈ Set.Ioc (1 - r) 1 →
        x 1 ∈ Set.Ioc (1 - r) 1 →
        x 2 ∈ Set.Ioc (1 - r) 1 →
        (x 0 = 1 ∨ x 1 = 1 ∨ x 2 = 1) → x ≠ p₀ → x ∈ U p₀ r := by
      intro x hx0 hx1 hx2 hpin hne
      obtain ⟨h0_abs, h0_dist⟩ := hPinBounds hr_half hx0
      obtain ⟨h1_abs, h1_dist⟩ := hPinBounds hr_half hx1
      obtain ⟨h2_abs, h2_dist⟩ := hPinBounds hr_half hx2
      have hbdry_or : |x 0| = 1 ∨ |x 1| = 1 ∨ |x 2| = 1 := by
        rcases hpin with e0 | e1 | e2
        · exact Or.inl (by rw [e0]; norm_num)
        · exact Or.inr (Or.inl (by rw [e1]; norm_num))
        · exact Or.inr (Or.inr (by rw [e2]; norm_num))
      refine ⟨(hBdryIff x).mpr ⟨⟨h0_abs, h1_abs, h2_abs⟩, hbdry_or⟩, hne, fun i => ?_⟩
      fin_cases i
      · change |x 0 - p₀ 0| < r; dsimp only [p₀]; rw [hMk0]; exact h0_dist
      · change |x 1 - p₀ 1| < r; dsimp only [p₀]; rw [hMk1]; exact h1_dist
      · change |x 2 - p₀ 2| < r; dsimp only [p₀]; rw [hMk2]; exact h2_dist
    have hEq : U p₀ r = (((((B₂₀ ∪ B₂₁) ∪ B₁₀) ∪ B₁₂) ∪ B₀₁) ∪ B₀₂) := by
      apply Set.Subset.antisymm
      · intro x ⟨hx_bdry, hx_ne, hx_dist⟩
        rcases (hBdryIff x).mp hx_bdry with ⟨⟨hc0, hc1, hc2⟩, heq_bdry⟩
        have hd0 : |x 0 - 1| < r := by simpa only [p₀, hMk0] using hx_dist 0
        have hd1 : |x 1 - 1| < r := by simpa only [p₀, hMk1] using hx_dist 1
        have hd2 : |x 2 - 1| < r := by simpa only [p₀, hMk2] using hx_dist 2
        obtain ⟨hx0_Ioc, hx0_eq_imp⟩ := hPinFromDist hr_half hc0 hd0
        obtain ⟨hx1_Ioc, hx1_eq_imp⟩ := hPinFromDist hr_half hc1 hd1
        obtain ⟨hx2_Ioc, hx2_eq_imp⟩ := hPinFromDist hr_half hc2 hd2
        have hnot_all1 : ¬ (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1) := by
          rintro ⟨e0, e1, e2⟩
          exact hNotAllEq hx_ne ⟨e0.trans (hMk0 1 1 1).symm,
            e1.trans (hMk1 1 1 1).symm, e2.trans (hMk2 1 1 1).symm⟩
        rcases heq_bdry with e0_abs | e1_abs | e2_abs
        · have e0 : x 0 = 1 := hx0_eq_imp e0_abs
          rcases lt_or_eq_of_le hx1_Ioc.2 with h1_lt | e1
          · exact Or.inl (Or.inr ⟨e0, ⟨hx1_Ioc.1, h1_lt⟩, hx2_Ioc⟩)
          · have h2_lt : x 2 < 1 :=
              lt_of_le_of_ne hx2_Ioc.2 (fun e2 => hnot_all1 ⟨e0, e1, e2⟩)
            exact Or.inr ⟨e0, hx1_Ioc, ⟨hx2_Ioc.1, h2_lt⟩⟩
        · have e1 : x 1 = 1 := hx1_eq_imp e1_abs
          rcases lt_or_eq_of_le hx0_Ioc.2 with h0_lt | e0
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hx0_Ioc.1, h0_lt⟩, e1, hx2_Ioc⟩)))
          · have h2_lt : x 2 < 1 :=
              lt_of_le_of_ne hx2_Ioc.2 (fun e2 => hnot_all1 ⟨e0, e1, e2⟩)
            exact Or.inl (Or.inl (Or.inr ⟨hx0_Ioc, e1, ⟨hx2_Ioc.1, h2_lt⟩⟩))
        · have e2 : x 2 = 1 := hx2_eq_imp e2_abs
          rcases lt_or_eq_of_le hx0_Ioc.2 with h0_lt | e0
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨hx0_Ioc.1, h0_lt⟩, hx1_Ioc, e2⟩))))
          · have h1_lt : x 1 < 1 :=
              lt_of_le_of_ne hx1_Ioc.2 (fun e1 => hnot_all1 ⟨e0, e1, e2⟩)
            exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hx0_Ioc, ⟨hx1_Ioc.1, h1_lt⟩, e2⟩))))
      · intro x hx
        rcases hx with ((((⟨hx0, hx1, hx2⟩ | ⟨hx0, hx1, hx2⟩) | ⟨hx0, hx1, hx2⟩) | ⟨hx0, hx1, hx2⟩) |
            ⟨hx0, hx1, hx2⟩) | ⟨hx0, hx1, hx2⟩
        · exact hSubU3 x (Set.Ioo_subset_Ioc_self hx0) hx1 (hx2.symm ▸ hOneInIoc)
            (Or.inr (Or.inr hx2)) (hNeOfCoord 0 (by dsimp only [p₀]; rw [hMk0]; exact ne_of_lt hx0.2))
        · exact hSubU3 x hx0 (Set.Ioo_subset_Ioc_self hx1) (hx2.symm ▸ hOneInIoc)
            (Or.inr (Or.inr hx2)) (hNeOfCoord 1 (by dsimp only [p₀]; rw [hMk1]; exact ne_of_lt hx1.2))
        · exact hSubU3 x (Set.Ioo_subset_Ioc_self hx0) (hx1.symm ▸ hOneInIoc) hx2
            (Or.inr (Or.inl hx1)) (hNeOfCoord 0 (by dsimp only [p₀]; rw [hMk0]; exact ne_of_lt hx0.2))
        · exact hSubU3 x hx0 (hx1.symm ▸ hOneInIoc) (Set.Ioo_subset_Ioc_self hx2)
            (Or.inr (Or.inl hx1)) (hNeOfCoord 2 (by dsimp only [p₀]; rw [hMk2]; exact ne_of_lt hx2.2))
        · exact hSubU3 x (hx0.symm ▸ hOneInIoc) (Set.Ioo_subset_Ioc_self hx1) hx2
            (Or.inl hx0) (hNeOfCoord 1 (by dsimp only [p₀]; rw [hMk1]; exact ne_of_lt hx1.2))
        · exact hSubU3 x (hx0.symm ▸ hOneInIoc) hx1 (Set.Ioo_subset_Ioc_self hx2)
            (Or.inl hx0) (hNeOfCoord 2 (by dsimp only [p₀]; rw [hMk2]; exact ne_of_lt hx2.2))
    rw [hEq]
    exact hU6

  have hLt : ∀ j : Fin 3, |x₀ j| ≠ 1 → |(|x₀ j|)| < 1 := by
    intro j hj
    rw [abs_of_nonneg (abs_nonneg (x₀ j))]
    exact lt_of_le_of_ne (hx₀.1 j) hj
  have hSw01 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 ∧
      (Equiv.swap (0 : Fin 3) 1) 1 = 0 ∧
      (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have hSw02 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 ∧
      (Equiv.swap (0 : Fin 3) 2) 1 = 1 ∧
      (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  have hSw12 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 ∧
      (Equiv.swap (1 : Fin 3) 2) 1 = 2 ∧
      (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  by_cases h0 : |x₀ 0| = 1 <;> by_cases h1 : |x₀ 1| = 1 <;> by_cases h2 : |x₀ 2| = 1
  · apply hReduce (Equiv.refl (Fin 3))
    simp only [Equiv.refl_apply, h0, h1, h2]
    exact hCase3
  · apply hReduce (Equiv.swap (0 : Fin 3) 2)
    rw [hSw02.1, hSw02.2.1, hSw02.2.2, h1, h0]
    exact hCase2 (|x₀ 2|) (hLt 2 h2)
  · apply hReduce (Equiv.swap (0 : Fin 3) 1)
    rw [hSw01.1, hSw01.2.1, hSw01.2.2, h0, h2]
    exact hCase2 (|x₀ 1|) (hLt 1 h1)
  · apply hReduce (Equiv.swap (0 : Fin 3) 2)
    rw [hSw02.1, hSw02.2.1, hSw02.2.2, h0]
    exact hCase1 (|x₀ 2|) (|x₀ 1|) (hLt 2 h2) (hLt 1 h1)
  · apply hReduce (Equiv.refl (Fin 3))
    simp only [Equiv.refl_apply, h1, h2]
    exact hCase2 (|x₀ 0|) (hLt 0 h0)
  · apply hReduce (Equiv.swap (1 : Fin 3) 2)
    rw [hSw12.1, hSw12.2.1, hSw12.2.2, h1]
    exact hCase1 (|x₀ 0|) (|x₀ 2|) (hLt 0 h0) (hLt 2 h2)
  · apply hReduce (Equiv.refl (Fin 3))
    simp only [Equiv.refl_apply, h2]
    exact hCase1 (|x₀ 0|) (|x₀ 1|) (hLt 0 h0) (hLt 1 h1)
  · exfalso
    rcases (hBdryIff x₀).mp hx₀ with ⟨_, heq⟩
    rcases heq with e0 | e1 | e2
    · exact h0 e0
    · exact h1 e1
    · exact h2 e2


theorem star_cycle_walk_from_degree_two (K : List (R3 × R3 × R3))
    (hConf : IsConformingTriList K)
    (hNodup : K.Nodup)
    (hVertsUniq : ∀ t₁ ∈ K, ∀ t₂ ∈ K, surfTriVerts t₁ = surfTriVerts t₂ → t₁ = t₂)
    (hEdgeTwo : ∀ t₀ ∈ K, ∀ a ∈ surfTriVerts t₀, ∀ b ∈ surfTriVerts t₀, a ≠ b →
      ∃! t' : R3 × R3 × R3,
        t' ∈ K ∧ t' ≠ t₀ ∧ a ∈ surfTriVerts t' ∧ b ∈ surfTriVerts t')
    (v : R3) (hv : v ∈ surfVertFinset K)
    (hStarConn : ∀ A : Set (R3 × R3 × R3),
      (∃ t₀ ∈ K, v ∈ surfTriVerts t₀ ∧ t₀ ∈ A) →
      (∀ t₁ ∈ K, v ∈ surfTriVerts t₁ → t₁ ∈ A →
        ∀ t₂ ∈ K, v ∈ surfTriVerts t₂ →
        (∃ u : R3, u ≠ v ∧ u ∈ surfTriVerts t₁ ∧ u ∈ surfTriVerts t₂) →
        t₂ ∈ A) →
      ∀ t ∈ K, v ∈ surfTriVerts t → t ∈ A) :
    ∃ lk : List R3,
      3 ≤ lk.length ∧
      lk.Nodup ∧
      (∀ u ∈ lk, u ∈ surfVertFinset K ∧ u ≠ v) ∧
      ∀ t ∈ K,
        (v ∈ surfTriVerts t ↔
          ∃ i : Fin lk.length,
            surfTriVerts t =
              {v, lk[i.val]'i.isLt,
               lk[(i.val + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) :=
by
  classical
  let _ := hNodup
  have hTriDistinct : ∀ t ∈ K, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    rintro ⟨a, b, c⟩ ht
    have hnc : ¬ Collinear ℝ (surfTriVerts (a, b, c)) := hConf.2.1 (a, b, c) ht
    change a ≠ b ∧ b ≠ c ∧ c ≠ a
    refine ⟨?_, ?_, ?_⟩
    · intro hab
      subst hab
      have hset : ({a, a, c} : Set R3) = {a, c} := by ext z; simp
      apply hnc
      dsimp only [surfTriVerts]
      rw [hset]
      exact collinear_pair ℝ a c
    · intro hbc
      subst hbc
      have hset : ({a, b, b} : Set R3) = {a, b} := by ext z; simp
      apply hnc
      dsimp only [surfTriVerts]
      rw [hset]
      exact collinear_pair ℝ a b
    · intro hca
      subst hca
      have hset : ({c, b, c} : Set R3) = {c, b} := by ext z; simp [or_comm]
      apply hnc
      dsimp only [surfTriVerts]
      rw [hset]
      exact collinear_pair ℝ c b

  have hMemVertFinset : ∀ u : R3, u ∈ surfVertFinset K ↔ u ∈ K.flatMap surfTriVertList := by
    intro u
    dsimp only [surfVertFinset]
    exact @List.mem_toFinset R3 (Classical.decEq R3) (K.flatMap surfTriVertList) u

  have hVertListIff : ∀ (t : R3 × R3 × R3) (u : R3),
      u ∈ surfTriVertList t ↔ u ∈ surfTriVerts t := by
    rintro ⟨a, b, c⟩ u
    simp [surfTriVertList, surfTriVerts]

  have hVertFinsetIff : ∀ u : R3, u ∈ surfVertFinset K ↔ ∃ t ∈ K, u ∈ surfTriVerts t := by
    intro u
    rw [hMemVertFinset u, List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hu⟩
      exact ⟨t, ht, (hVertListIff t u).mp hu⟩
    · rintro ⟨t, ht, hu⟩
      exact ⟨t, ht, (hVertListIff t u).mpr hu⟩

  have hThirdExists : ∃ thirdVert : (R3 × R3 × R3) → R3 → R3,
      ∀ (t : R3 × R3 × R3) (u : R3),
        t ∈ K → v ∈ surfTriVerts t → u ∈ surfTriVerts t → u ≠ v →
        (thirdVert t u ∈ surfTriVerts t ∧ thirdVert t u ≠ v ∧ thirdVert t u ≠ u) ∧
        surfTriVerts t = {v, u, thirdVert t u} ∧
        thirdVert t (thirdVert t u) = u := by
    let tv : (R3 × R3 × R3) → R3 → R3 := fun t u =>
      if t.1 ≠ v ∧ t.1 ≠ u then t.1
      else if t.2.1 ≠ v ∧ t.2.1 ≠ u then t.2.1
      else t.2.2
    refine ⟨tv, ?_⟩
    rintro ⟨a, b, c⟩ u ht hv_t hu_t huv
    obtain ⟨hab, hbc, hca⟩ := hTriDistinct (a, b, c) ht
    dsimp only at hab hbc hca
    have hba : b ≠ a := hab.symm
    have hcb : c ≠ b := hbc.symm
    have hac : a ≠ c := hca.symm
    simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv_t hu_t
    rcases hv_t with hv_eq | hv_eq | hv_eq <;> rcases hu_t with hu_eq | hu_eq | hu_eq
    · exact absurd (hu_eq.trans hv_eq.symm) huv
    · have ht1 : tv (a, b, c) u = c := by
        dsimp only [tv]; simp [hv_eq, hu_eq]
      have ht2 : tv (a, b, c) c = u := by
        dsimp only [tv]; simp [hv_eq, hu_eq, hba, hbc]
      rw [ht1]
      refine ⟨⟨by simp [surfTriVerts], by rw [hv_eq]; exact hca, by rw [hu_eq]; exact hcb⟩, ?_, ht2⟩
      rw [hv_eq, hu_eq]; rfl
    · have ht1 : tv (a, b, c) u = b := by
        dsimp only [tv]; simp [hv_eq, hu_eq, hba, hbc]
      have ht2 : tv (a, b, c) b = u := by
        dsimp only [tv]; simp [hv_eq, hu_eq]
      rw [ht1]
      refine ⟨⟨by simp [surfTriVerts], by rw [hv_eq]; exact hba, by rw [hu_eq]; exact hbc⟩, ?_, ht2⟩
      ext z; simp only [surfTriVerts, hv_eq, hu_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · have ht1 : tv (a, b, c) u = c := by
        dsimp only [tv]; simp [hv_eq, hu_eq]
      have ht2 : tv (a, b, c) c = u := by
        dsimp only [tv]; simp [hv_eq, hu_eq, hab, hac]
      rw [ht1]
      refine ⟨⟨by simp [surfTriVerts], by rw [hv_eq]; exact hcb, by rw [hu_eq]; exact hca⟩, ?_, ht2⟩
      ext z; simp only [surfTriVerts, hv_eq, hu_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · exact absurd (hu_eq.trans hv_eq.symm) huv
    · have ht1 : tv (a, b, c) u = a := by
        dsimp only [tv]; simp [hv_eq, hu_eq, hab, hac]
      have ht2 : tv (a, b, c) a = u := by
        dsimp only [tv]; simp [hv_eq, hu_eq]
      rw [ht1]
      refine ⟨⟨by simp [surfTriVerts], by rw [hv_eq]; exact hab, by rw [hu_eq]; exact hac⟩, ?_, ht2⟩
      ext z; simp only [surfTriVerts, hv_eq, hu_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · have ht1 : tv (a, b, c) u = b := by
        dsimp only [tv]; simp [hv_eq, hu_eq, hbc, hba]
      have ht2 : tv (a, b, c) b = u := by
        dsimp only [tv]; simp [hv_eq, hu_eq, hac, hab]
      rw [ht1]
      refine ⟨⟨by simp [surfTriVerts], by rw [hv_eq]; exact hbc, by rw [hu_eq]; exact hba⟩, ?_, ht2⟩
      ext z; simp only [surfTriVerts, hv_eq, hu_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · have ht1 : tv (a, b, c) u = a := by
        dsimp only [tv]; simp [hv_eq, hu_eq, hac, hab]
      have ht2 : tv (a, b, c) a = u := by
        dsimp only [tv]; simp [hv_eq, hu_eq, hbc, hba]
      rw [ht1]
      refine ⟨⟨by simp [surfTriVerts], by rw [hv_eq]; exact hac, by rw [hu_eq]; exact hab⟩, ?_, ht2⟩
      ext z; simp only [surfTriVerts, hv_eq, hu_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · exact absurd (hu_eq.trans hv_eq.symm) huv
  obtain ⟨thirdVert, hThirdSpec⟩ := hThirdExists

  let IsStarState : (R3 × R3 × R3) × R3 → Prop := fun s =>
    s.1 ∈ K ∧ v ∈ surfTriVerts s.1 ∧ s.2 ∈ surfTriVerts s.1 ∧ s.2 ≠ v
  let isPartner : (R3 × R3 × R3) → R3 → (R3 × R3 × R3) → Prop := fun t u t' =>
    t' ∈ K ∧ t' ≠ t ∧ v ∈ surfTriVerts t' ∧ u ∈ surfTriVerts t'

  have hPartnerExists : ∃ partner : (R3 × R3 × R3) → R3 → (R3 × R3 × R3),
      (∀ {t : R3 × R3 × R3} {u : R3}, IsStarState (t, u) → isPartner t u (partner t u)) ∧
      (∀ {t : R3 × R3 × R3} {u : R3} {t' : R3 × R3 × R3},
        IsStarState (t, u) → isPartner t u t' → partner t u = t') := by
    let pfn : (R3 × R3 × R3) → R3 → (R3 × R3 × R3) := fun t u =>
      if h : ∃ t', isPartner t u t' then Classical.choose h else t
    have hpSpec : ∀ {t : R3 × R3 × R3} {u : R3},
        IsStarState (t, u) → isPartner t u (pfn t u) := by
      intro t u hs
      obtain ⟨t₀', ht₀', _⟩ := hEdgeTwo t hs.1 v hs.2.1 u hs.2.2.1 hs.2.2.2.symm
      have hEx : ∃ t', isPartner t u t' := ⟨t₀', ht₀'⟩
      dsimp only [pfn]
      simp only [hEx, ↓reduceDIte]
      exact Classical.choose_spec hEx
    refine ⟨pfn, hpSpec, ?_⟩
    intro t u t' hs ht'
    obtain ⟨_, _, huniq⟩ := hEdgeTwo t hs.1 v hs.2.1 u hs.2.2.1 hs.2.2.2.symm
    exact (huniq (pfn t u) (hpSpec hs)).trans (huniq t' ht').symm
  obtain ⟨partner, hPartnerSpec, hPartnerEq⟩ := hPartnerExists

  let α : (R3 × R3 × R3) × R3 → (R3 × R3 × R3) × R3 := fun s => (s.1, thirdVert s.1 s.2)
  let β : (R3 × R3 × R3) × R3 → (R3 × R3 × R3) × R3 := fun s => (partner s.1 s.2, s.2)

  have hAlphaState : ∀ {s : (R3 × R3 × R3) × R3}, IsStarState s → IsStarState (α s) := by
    intro s hs
    obtain ⟨hmem, hnev, _⟩ := (hThirdSpec s.1 s.2 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).1
    exact ⟨hs.1, hs.2.1, hmem, hnev⟩

  have hAlphaInv : ∀ {s : (R3 × R3 × R3) × R3}, IsStarState s → α (α s) = s := by
    intro s hs
    exact Prod.ext rfl (hThirdSpec s.1 s.2 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).2.2

  have hAlphaNe2 : ∀ {s : (R3 × R3 × R3) × R3}, IsStarState s → (α s).2 ≠ s.2 := by
    intro s hs
    exact (hThirdSpec s.1 s.2 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).1.2.2

  have hBetaState : ∀ {s : (R3 × R3 × R3) × R3}, IsStarState s → IsStarState (β s) := by
    rintro ⟨t, u⟩ hs
    have hp := hPartnerSpec hs
    exact ⟨hp.1, hp.2.2.1, hp.2.2.2, hs.2.2.2⟩

  have hBetaInv : ∀ {s : (R3 × R3 × R3) × R3}, IsStarState s → β (β s) = s := by
    rintro ⟨t, u⟩ hs
    have hp := hPartnerSpec hs
    have hback : isPartner (partner t u) u t := ⟨hs.1, hp.2.1.symm, hs.2.1, hs.2.2.1⟩
    exact Prod.ext (hPartnerEq (hBetaState hs) hback) rfl

  have hBetaNe1 : ∀ {s : (R3 × R3 × R3) × R3}, IsStarState s → (β s).1 ≠ s.1 := by
    rintro ⟨t, u⟩ hs
    exact (hPartnerSpec hs).2.1

  have hSameSecond : ∀ {x y : (R3 × R3 × R3) × R3},
      IsStarState x → IsStarState y → y.2 = x.2 → y = x ∨ y = β x := by
    rintro ⟨tx, ux⟩ ⟨ty, uy⟩ hx hy h2
    dsimp only at h2
    by_cases h1 : ty = tx
    · exact Or.inl (Prod.ext h1 h2)
    · have hpart : isPartner tx ux ty := ⟨hy.1, h1, hy.2.1, h2 ▸ hy.2.2.1⟩
      exact Or.inr (Prod.ext (hPartnerEq hx hpart).symm h2)

  let stepStar : (R3 × R3 × R3) × R3 → (R3 × R3 × R3) × R3 := fun s => β (α s)
  let prevStar : (R3 × R3 × R3) × R3 → (R3 × R3 × R3) × R3 := fun s => α (β s)

  have hStepState : ∀ {s : (R3 × R3 × R3) × R3}, IsStarState s → IsStarState (stepStar s) := by
    intro s hs
    exact hBetaState (hAlphaState hs)

  have hPrevStep : ∀ {s : (R3 × R3 × R3) × R3}, IsStarState s → prevStar (stepStar s) = s := by
    intro s hs
    dsimp only [prevStar, stepStar]
    rw [hBetaInv (hAlphaState hs), hAlphaInv hs]

  have hStepNe1 : ∀ {s : (R3 × R3 × R3) × R3}, IsStarState s → (stepStar s).1 ≠ s.1 := by
    intro s hs
    exact hBetaNe1 (hAlphaState hs)

  have hTriEqStep : ∀ {s : (R3 × R3 × R3) × R3},
      IsStarState s → surfTriVerts s.1 = {v, s.2, (stepStar s).2} := by
    intro s hs
    exact (hThirdSpec s.1 s.2 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).2.1

  have hIterState : ∀ (d : ℕ) {s : (R3 × R3 × R3) × R3},
      IsStarState s → IsStarState ((stepStar^[d]) s) := by
    intro d
    induction d with
    | zero =>
      intro s hs
      simpa using hs
    | succ d ih =>
      intro s hs
      rw [Function.iterate_succ_apply']
      exact hStepState (ih hs)

  have hIterCancel : ∀ (a d : ℕ) {s : (R3 × R3 × R3) × R3},
      IsStarState s → (stepStar^[a + d]) s = (stepStar^[a]) s → (stepStar^[d]) s = s := by
    intro a
    induction a with
    | zero =>
      intro d s _ h
      simpa using h
    | succ a ih =>
      intro d s hs h
      have h' : stepStar ((stepStar^[a + d]) s) = stepStar ((stepStar^[a]) s) := by
        have h1 : (stepStar^[(a + d) + 1]) s = (stepStar^[a + 1]) s := by
          simpa only [Nat.succ_add] using h
        rwa [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h1
      have hprev := congrArg prevStar h'
      rw [hPrevStep (hIterState (a + d) hs), hPrevStep (hIterState a hs)] at hprev
      exact ih d hs hprev

  have hNoAlpha : ∀ (d : ℕ) (s : (R3 × R3 × R3) × R3),
      IsStarState s → (stepStar^[d]) s ≠ α s := by
    intro d
    refine Nat.strong_induction_on d ?_
    intro n ih
    rcases n with _ | _ | m
    · intro s hs hEq
      rw [Function.iterate_zero_apply] at hEq
      exact hAlphaNe2 hs (congrArg Prod.snd hEq).symm
    · intro s hs hEq
      change stepStar s = α s at hEq
      have h1 : (stepStar s).1 = (α s).1 := congrArg Prod.fst hEq
      exact hStepNe1 hs h1
    · intro s hs hEq
      have hEq' : stepStar ((stepStar^[m]) (stepStar s)) = α s := by
        have h1 : (stepStar^[(m + 1) + 1]) s = α s := hEq
        rwa [Function.iterate_succ_apply', Function.iterate_succ_apply] at h1
      have hConj : prevStar (stepStar ((stepStar^[m]) (stepStar s))) = prevStar (α s) :=
        congrArg prevStar hEq'
      rw [hPrevStep (hIterState m (hStepState hs))] at hConj
      exact ih m (by omega) (stepStar s) (hStepState hs) hConj

  have hNoBeta : ∀ (d : ℕ) (s : (R3 × R3 × R3) × R3),
      IsStarState s → (stepStar^[d]) s ≠ β s := by
    intro d
    rcases d with _ | k
    · intro s hs hEq
      rw [Function.iterate_zero_apply] at hEq
      exact hBetaNe1 hs (congrArg Prod.fst hEq).symm
    · intro s hs hEq
      rw [Function.iterate_succ_apply'] at hEq
      have hb : β (stepStar ((stepStar^[k]) s)) = β (β s) := congrArg β hEq
      dsimp only [stepStar] at hb
      rw [hBetaInv (hAlphaState (hIterState k hs)), hBetaInv hs] at hb
      have ha : α (α ((stepStar^[k]) s)) = α s := congrArg α hb
      rw [hAlphaInv (hIterState k hs)] at ha
      exact hNoAlpha k s hs ha

  have hExistsPosAdd : ∀ {a b : ℕ}, a < b → ∃ c : ℕ, 0 < c ∧ b = a + c := by
    intro a b
    induction b with
    | zero =>
      intro h
      omega
    | succ b ih =>
      intro h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hlt
      · exact ⟨1, Nat.zero_lt_one, rfl⟩
      · obtain ⟨c, hc, rfl⟩ := ih hlt
        exact ⟨c + 1, Nat.succ_pos c, (Nat.add_assoc a c 1).symm⟩

  have hPosSucc : ∀ {n : ℕ}, 0 < n → ∃ m : ℕ, n = m + 1 := by
    intro n hn
    rcases n with _ | m
    · omega
    · exact ⟨m, rfl⟩

  have hs₀Exists : ∃ s₀ : (R3 × R3 × R3) × R3, IsStarState s₀ := by
    obtain ⟨t₀, ht₀, hv_t₀⟩ := (hVertFinsetIff v).mp hv
    let u₀ : R3 := if t₀.1 ≠ v then t₀.1 else t₀.2.1
    have hu₀_mem : u₀ ∈ surfTriVerts t₀ := by
      dsimp only [u₀]
      split_ifs <;> simp [surfTriVerts]
    have hu₀_ne : u₀ ≠ v := by
      dsimp only [u₀]
      split_ifs with h1
      · exact h1
      · have h1_eq : t₀.1 = v := Classical.not_not.mp h1
        rw [← h1_eq]
        exact (hTriDistinct t₀ ht₀).1.symm
    exact ⟨(t₀, u₀), ht₀, hv_t₀, hu₀_mem, hu₀_ne⟩
  obtain ⟨s₀, hs₀⟩ := hs₀Exists

  let stateFinset : Finset ((R3 × R3 × R3) × R3) :=
    (K.toFinset ×ˢ surfVertFinset K).filter (fun s => IsStarState s)
  have hMemStateFinset : ∀ {s : (R3 × R3 × R3) × R3}, IsStarState s → s ∈ stateFinset := by
    intro s hs
    simp only [stateFinset, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨List.mem_toFinset.mpr hs.1, (hVertFinsetIff s.2).mpr ⟨s.1, hs.1, hs.2.2.1⟩⟩, hs⟩

  have hPerEx : ∃ d : ℕ, 0 < d ∧ (stepStar^[d]) s₀ = s₀ := by
    have hCardLt : stateFinset.card < (Finset.range (stateFinset.card + 1)).card := by
      rw [Finset.card_range]
      omega
    have hMaps : Set.MapsTo (fun m : ℕ => (stepStar^[m]) s₀)
        ↑(Finset.range (stateFinset.card + 1)) ↑stateFinset := by
      intro m _
      exact Finset.mem_coe.mpr (hMemStateFinset (hIterState m hs₀))
    obtain ⟨x, _, y, _, hxy_ne, hxy_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hCardLt hMaps
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · obtain ⟨c, hc_pos, hy_eq⟩ := hExistsPosAdd hlt
      rw [hy_eq] at hxy_eq
      exact ⟨c, hc_pos, hIterCancel x c hs₀ hxy_eq.symm⟩
    · exact absurd rfl hxy_ne
    · obtain ⟨c, hc_pos, hx_eq⟩ := hExistsPosAdd hgt
      rw [hx_eq] at hxy_eq
      exact ⟨c, hc_pos, hIterCancel y c hs₀ hxy_eq⟩

  have hMinPer : ∃ L : ℕ,
      0 < L ∧ (stepStar^[L]) s₀ = s₀ ∧
      ∀ {d : ℕ}, d < L → ¬ (0 < d ∧ (stepStar^[d]) s₀ = s₀) :=
    ⟨Nat.find hPerEx, (Nat.find_spec hPerEx).1, (Nat.find_spec hPerEx).2,
     fun hd => Nat.find_min hPerEx hd⟩
  obtain ⟨L, hL_pos, hL_per, hL_min⟩ := hMinPer

  have hOrbitInj : ∀ {i j : ℕ}, i < j → j < L → (stepStar^[i]) s₀ ≠ (stepStar^[j]) s₀ := by
    intro i j hij hjL heq
    obtain ⟨c, hc_pos, hj_eq⟩ := hExistsPosAdd hij
    rw [hj_eq] at heq
    have hc_per : (stepStar^[c]) s₀ = s₀ := hIterCancel i c hs₀ heq.symm
    have hc_lt : c < L := by omega
    exact hL_min hc_lt ⟨hc_pos, hc_per⟩

  have hL_ne1 : L ≠ 1 := by
    intro h1
    have hstep1 : stepStar s₀ = s₀ := by
      have hp1 : (stepStar^[1]) s₀ = s₀ := h1 ▸ hL_per
      exact hp1
    exact hStepNe1 hs₀ (congrArg Prod.fst hstep1)

  have hL_ne2 : L ≠ 2 := by
    intro h2
    let s₁ := stepStar s₀
    have hs₁ : IsStarState s₁ := hStepState hs₀
    have hstep2 : stepStar s₁ = s₀ := by
      have hp2 : (stepStar^[2]) s₀ = s₀ := h2 ▸ hL_per
      exact hp2
    have hs₁_snd : (stepStar s₁).2 = s₀.2 := congrArg Prod.snd hstep2
    have hV0 : surfTriVerts s₀.1 = {v, s₀.2, s₁.2} := hTriEqStep hs₀
    have hV1 : surfTriVerts s₁.1 = {v, s₁.2, (stepStar s₁).2} := hTriEqStep hs₁
    rw [hs₁_snd] at hV1
    have hSetEq : surfTriVerts s₁.1 = surfTriVerts s₀.1 := by
      rw [hV1, hV0]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    exact hStepNe1 hs₀ (hVertsUniq s₁.1 hs₁.1 s₀.1 hs₀.1 hSetEq)

  have hL_ge3 : 3 ≤ L := by omega
  obtain ⟨L_pred, hL_pred⟩ := hPosSucc hL_pos

  let lk : List R3 := (List.range L).map (fun k => ((stepStar^[k]) s₀).2)
  have hLkLen : lk.length = L := by simp [lk]
  have hLkGet : ∀ (m : ℕ) (hm : m < lk.length), lk[m]'hm = ((stepStar^[m]) s₀).2 := by
    intro m hm
    simp [lk]

  have hSecondInjLt : ∀ {a b : ℕ}, a < b → b < L →
      ((stepStar^[a]) s₀).2 ≠ ((stepStar^[b]) s₀).2 := by
    intro a b hab hbL h2
    rcases hSameSecond (hIterState a hs₀) (hIterState b hs₀) h2.symm with heq | hbeta
    · exact hOrbitInj hab hbL heq.symm
    · obtain ⟨c, _, hbc⟩ := hExistsPosAdd hab
      have hbc' : b = c + a := by omega
      rw [hbc', Function.iterate_add_apply] at hbeta
      exact hNoBeta c ((stepStar^[a]) s₀) (hIterState a hs₀) hbeta

  have hLkNodup : lk.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro x hx y hy hEq
    have hxL : x < L := List.mem_range.mp hx
    have hyL : y < L := List.mem_range.mp hy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd hEq (hSecondInjLt hlt hyL)
    · rfl
    · exact absurd hEq.symm (hSecondInjLt hgt hxL)

  have hLkVerts : ∀ u ∈ lk, u ∈ surfVertFinset K ∧ u ≠ v := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨k, _, rfl⟩
    have hk : IsStarState ((stepStar^[k]) s₀) := hIterState k hs₀
    exact ⟨(hVertFinsetIff _).mpr ⟨_, hk.1, hk.2.2.1⟩, hk.2.2.2⟩

  have hCycleTri : ∀ (k : ℕ) (hkL : k < L),
      let i : Fin lk.length := ⟨k, hLkLen.symm ▸ hkL⟩
      surfTriVerts ((stepStar^[k]) s₀).1 =
        {v, lk[i.val]'i.isLt,
         lk[(i.val + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} := by
    intro k hkL
    dsimp only
    have hi_lt : k < lk.length := hLkLen.symm ▸ hkL
    have hmod_lt : (k + 1) % lk.length < lk.length :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt hi_lt)
    rw [hLkGet k hi_lt, hLkGet ((k + 1) % lk.length) hmod_lt]
    have hNextEq : ((stepStar^[(k + 1) % lk.length]) s₀).2 =
        (stepStar ((stepStar^[k]) s₀)).2 := by
      rw [hLkLen]
      by_cases hk1 : k + 1 < L
      · rw [Nat.mod_eq_of_lt hk1, Function.iterate_succ_apply']
      · have hk_eq : k + 1 = L := by omega
        calc ((stepStar^[(k + 1) % L]) s₀).2
            = ((stepStar^[L % L]) s₀).2 := by rw [hk_eq]
          _ = ((stepStar^[0]) s₀).2 := by rw [Nat.mod_self]
          _ = s₀.2 := by rw [Function.iterate_zero_apply]
          _ = ((stepStar^[L]) s₀).2 := by rw [hL_per]
          _ = ((stepStar^[k + 1]) s₀).2 := by rw [hk_eq]
          _ = (stepStar ((stepStar^[k]) s₀)).2 := by rw [Function.iterate_succ_apply']
    rw [hNextEq]
    exact hTriEqStep (hIterState k hs₀)

  let A : Set (R3 × R3 × R3) := {t | ∃ k < L, t = ((stepStar^[k]) s₀).1}
  have hAllInA : ∀ t ∈ K, v ∈ surfTriVerts t → t ∈ A := by
    apply hStarConn A
    · exact ⟨s₀.1, hs₀.1, hs₀.2.1, 0, hL_pos, rfl⟩
    · rintro t₁ ht₁ hv_t₁ ⟨k, hkL, rfl⟩ t₂ ht₂ hv_t₂ ⟨u, huv, hu_t₁, hu_t₂⟩
      let sk := (stepStar^[k]) s₀
      have hsk : IsStarState sk := hIterState k hs₀
      by_cases hEqT : t₂ = sk.1
      · exact ⟨k, hkL, hEqT⟩
      · have hu_cases : u = sk.2 ∨ u = (α sk).2 := by
          have hverts : surfTriVerts sk.1 = {v, sk.2, (stepStar sk).2} := hTriEqStep hsk
          change u ∈ surfTriVerts sk.1 at hu_t₁
          rw [hverts] at hu_t₁
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_t₁
          rcases hu_t₁ with rfl | h2 | h3
          · exact absurd rfl huv
          · exact Or.inl h2
          · exact Or.inr h3
        rcases hu_cases with hu2 | hu3
        · have hpart : isPartner sk.1 sk.2 t₂ := ⟨ht₂, hEqT, hv_t₂, hu2 ▸ hu_t₂⟩
          have ht₂_eq : t₂ = (prevStar sk).1 := (hPartnerEq hsk hpart).symm
          rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
          · have hsk_step : sk = stepStar ((stepStar^[L_pred]) s₀) := by
              calc sk = s₀ := by dsimp only [sk]; rw [hk0, Function.iterate_zero_apply]
                _ = (stepStar^[L]) s₀ := hL_per.symm
                _ = (stepStar^[L_pred + 1]) s₀ := by rw [hL_pred]
                _ = stepStar ((stepStar^[L_pred]) s₀) := Function.iterate_succ_apply' stepStar L_pred s₀
            have hprev_eq : prevStar sk = (stepStar^[L_pred]) s₀ := by
              rw [hsk_step, hPrevStep (hIterState L_pred hs₀)]
            exact ⟨L_pred, by omega, ht₂_eq.trans (congrArg Prod.fst hprev_eq)⟩
          · obtain ⟨m, hm_eq⟩ := hPosSucc hk_pos
            have hsk_step : sk = stepStar ((stepStar^[m]) s₀) := by
              calc sk = (stepStar^[m + 1]) s₀ := by dsimp only [sk]; rw [hm_eq]
                _ = stepStar ((stepStar^[m]) s₀) := Function.iterate_succ_apply' stepStar m s₀
            have hprev_eq : prevStar sk = (stepStar^[m]) s₀ := by
              rw [hsk_step, hPrevStep (hIterState m hs₀)]
            exact ⟨m, by omega, ht₂_eq.trans (congrArg Prod.fst hprev_eq)⟩
        · have hpart : isPartner (α sk).1 (α sk).2 t₂ := ⟨ht₂, hEqT, hv_t₂, hu3 ▸ hu_t₂⟩
          have ht₂_eq : t₂ = ((stepStar^[k + 1]) s₀).1 := by
            have h1 : t₂ = (stepStar sk).1 := (hPartnerEq (hAlphaState hsk) hpart).symm
            have h2 : stepStar sk = (stepStar^[k + 1]) s₀ :=
              (Function.iterate_succ_apply' stepStar k s₀).symm
            exact h1.trans (congrArg Prod.fst h2)
          by_cases hk1 : k + 1 < L
          · exact ⟨k + 1, hk1, ht₂_eq⟩
          · have hk_eq : k + 1 = L := by omega
            have hwrap : (stepStar^[k + 1]) s₀ = (stepStar^[0]) s₀ := by
              calc (stepStar^[k + 1]) s₀ = (stepStar^[L]) s₀ := by rw [hk_eq]
                _ = s₀ := hL_per
                _ = (stepStar^[0]) s₀ := (Function.iterate_zero_apply stepStar s₀).symm
            exact ⟨0, hL_pos, ht₂_eq.trans (congrArg Prod.fst hwrap)⟩

  refine ⟨lk, hLkLen ▸ hL_ge3, hLkNodup, hLkVerts, ?_⟩
  intro t ht
  constructor
  · intro hv_t
    obtain ⟨k, hkL, rfl⟩ := hAllInA t ht hv_t
    exact ⟨⟨k, hLkLen.symm ▸ hkL⟩, hCycleTri k hkL⟩
  · rintro ⟨i, hSetEq⟩
    rw [hSetEq]
    exact Set.mem_insert v _


theorem poly_sphere_connected_and_vertex_links (K : List (R3 × R3 × R3))
    (hSphere : IsPoly2Sphere K) :
    PolySphereManifoldSpec K :=
by
  classical
  obtain ⟨hConf, domTris, f, hConfDom, hCarrierDom, hContF, hInjF, hAffF, hImgF⟩ := hSphere

  
  let faceSet : Fin 3 → ℝ → Set R3 := fun k σ =>
    {x : R3 | (∀ i : Fin 3, |x i| ≤ 1) ∧ x k = σ}
  have hFaceConv : ∀ (k : Fin 3) (σ : ℝ), Convex ℝ (faceSet k σ) := by
    intro k σ x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · intro i
      have hcoord : (a • x + b • y) i = a * x i + b * y i := rfl
      rw [hcoord]
      calc |a * x i + b * y i|
          ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) ha)
              (mul_le_mul_of_nonneg_left (hy.1 i) hb)
        _ = 1 := by linarith
    · have hcoord : (a • x + b • y) k = a * x k + b * y k := rfl
      rw [hcoord, hx.2, hy.2]
      calc a * σ + b * σ = (a + b) * σ := by ring
        _ = σ := by rw [hab, one_mul]
  have hFacePre : ∀ (k : Fin 3) (σ : ℝ), IsPreconnected (faceSet k σ) :=
    fun k σ => (hFaceConv k σ).isPreconnected
  have hMkCube1 : ∀ a b c : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 →
      ∀ i : Fin 3, |(BraidClosure.mkR3 a b c) i| ≤ 1 := by
    intro a b c ha hb hc i
    fin_cases i <;> simp [BraidClosure.mkR3, ha, hb, hc]
  let U_pos : Set R3 := (faceSet 0 1 ∪ faceSet 1 1) ∪ faceSet 2 1
  let U_neg : Set R3 := (faceSet 0 (-1) ∪ faceSet 1 (-1)) ∪ faceSet 2 (-1)
  have hPrePos01 : IsPreconnected (faceSet 0 1 ∪ faceSet 1 1) := by
    refine (hFacePre 0 1).union (BraidClosure.mkR3 1 1 1) ?_ ?_ (hFacePre 1 1)
    · exact ⟨hMkCube1 1 1 1 (by norm_num) (by norm_num) (by norm_num), by simp [BraidClosure.mkR3]⟩
    · exact ⟨hMkCube1 1 1 1 (by norm_num) (by norm_num) (by norm_num), by simp [BraidClosure.mkR3]⟩
  have hPrePos : IsPreconnected U_pos := by
    refine hPrePos01.union (BraidClosure.mkR3 1 1 1) ?_ ?_ (hFacePre 2 1)
    · left
      exact ⟨hMkCube1 1 1 1 (by norm_num) (by norm_num) (by norm_num), by simp [BraidClosure.mkR3]⟩
    · exact ⟨hMkCube1 1 1 1 (by norm_num) (by norm_num) (by norm_num), by simp [BraidClosure.mkR3]⟩
  have hPreNeg01 : IsPreconnected (faceSet 0 (-1) ∪ faceSet 1 (-1)) := by
    refine (hFacePre 0 (-1)).union (BraidClosure.mkR3 (-1) (-1) (-1)) ?_ ?_ (hFacePre 1 (-1))
    · exact ⟨hMkCube1 (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num),
        by simp [BraidClosure.mkR3]⟩
    · exact ⟨hMkCube1 (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num),
        by simp [BraidClosure.mkR3]⟩
  have hPreNeg : IsPreconnected U_neg := by
    refine hPreNeg01.union (BraidClosure.mkR3 (-1) (-1) (-1)) ?_ ?_ (hFacePre 2 (-1))
    · left
      exact ⟨hMkCube1 (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num),
        by simp [BraidClosure.mkR3]⟩
    · exact ⟨hMkCube1 (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num),
        by simp [BraidClosure.mkR3]⟩
  have hPreAllFaces : IsPreconnected (U_pos ∪ U_neg) := by
    refine hPrePos.union (BraidClosure.mkR3 1 (-1) (-1)) ?_ ?_ hPreNeg
    · left; left
      exact ⟨hMkCube1 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num),
        by simp [BraidClosure.mkR3]⟩
    · right
      exact ⟨hMkCube1 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num),
        by simp [BraidClosure.mkR3]⟩
  have hFaceSubBdry : ∀ (k : Fin 3) (σ : ℝ), (σ = 1 ∨ σ = -1) →
      faceSet k σ ⊆ plCubeBdry 1 := by
    intro k σ hσ x hx
    refine ⟨hx.1, ?_⟩
    intro hopen
    have hlt : |x k| < 1 := hopen k
    rw [hx.2] at hlt
    rcases hσ with rfl | rfl <;> norm_num at hlt
  have hBdryEqFaces : plCubeBdry 1 = U_pos ∪ U_neg := by
    apply Set.Subset.antisymm
    · intro x hx
      rcases hx with ⟨hclosed, hnotopen⟩
      have hnotopen' : ∃ k : Fin 3, 1 ≤ |x k| := by
        by_contra hall
        apply hnotopen
        intro i
        exact lt_of_not_ge fun hge => hall ⟨i, hge⟩
      rcases hnotopen' with ⟨k, hk_ge⟩
      have hk_le : |x k| ≤ 1 := hclosed k
      have hk_abs : |x k| = 1 := le_antisymm hk_le hk_ge
      have hk_val : x k = 1 ∨ x k = -1 := eq_or_eq_neg_of_abs_eq hk_abs
      fin_cases k
      · rcases hk_val with hpos | hneg
        · exact Or.inl (Or.inl (Or.inl ⟨hclosed, hpos⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨hclosed, hneg⟩))
      · rcases hk_val with hpos | hneg
        · exact Or.inl (Or.inl (Or.inr ⟨hclosed, hpos⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨hclosed, hneg⟩))
      · rcases hk_val with hpos | hneg
        · exact Or.inl (Or.inr ⟨hclosed, hpos⟩)
        · exact Or.inr (Or.inr ⟨hclosed, hneg⟩)
    · intro x hx
      rcases hx with ((h0p | h1p) | h2p) | ((h0n | h1n) | h2n)
      · exact hFaceSubBdry 0 1 (Or.inl rfl) h0p
      · exact hFaceSubBdry 1 1 (Or.inl rfl) h1p
      · exact hFaceSubBdry 2 1 (Or.inl rfl) h2p
      · exact hFaceSubBdry 0 (-1) (Or.inr rfl) h0n
      · exact hFaceSubBdry 1 (-1) (Or.inr rfl) h1n
      · exact hFaceSubBdry 2 (-1) (Or.inr rfl) h2n
  have hPreBdry : IsPreconnected (plCubeBdry 1) := by
    rw [hBdryEqFaces]
    exact hPreAllFaces
  have hPreCarrier : IsPreconnected (surfCarrier K) := by
    rw [← hImgF]
    exact hPreBdry.image f hContF

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hOpenCube1 : IsOpen (openCube3 1) := by
    have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i
      have hi : |x i| ≤ 1 := hx i
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hCompBdry : IsCompact (plCubeBdry 1) := hCompactCube1.diff hOpenCube1
  have : CompactSpace ↥(plCubeBdry 1) := isCompact_iff_compactSpace.mp hCompBdry
  let f_sub : ↥(plCubeBdry 1) → ↥(surfCarrier K) :=
    fun x => ⟨f x.1, by rw [← hImgF]; exact Set.mem_image_of_mem f x.2⟩
  have hCont_dom : Continuous ((plCubeBdry 1).domRestrict f) :=
    continuousOn_iff_continuous_domRestrict.mp hContF
  have hCont_sub : Continuous f_sub :=
    hCont_dom.subtype_mk (fun x => by rw [← hImgF]; exact Set.mem_image_of_mem f x.2)
  have hInj_sub : Function.Injective f_sub := by
    intro x₁ x₂ heq
    have hval : f x₁.1 = f x₂.1 := congrArg Subtype.val heq
    exact Subtype.ext (hInjF x₁.2 x₂.2 hval)
  have hSurj_sub : Function.Surjective f_sub := by
    intro y
    have hy : y.1 ∈ f '' plCubeBdry 1 := by rw [hImgF]; exact y.2
    rcases hy with ⟨x, hx, hfx⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  let e_sph : ↥(plCubeBdry 1) ≃ ↥(surfCarrier K) :=
    Equiv.ofBijective f_sub ⟨hInj_sub, hSurj_sub⟩
  have he_cont : Continuous e_sph := by
    have hEqFun : (e_sph : ↥(plCubeBdry 1) → ↥(surfCarrier K)) = f_sub := by
      funext x
      exact Equiv.ofBijective_apply f_sub ⟨hInj_sub, hSurj_sub⟩ x
    rwa [hEqFun]
  have he_symm_cont : Continuous e_sph.symm :=
    he_cont.continuous_symm_of_equiv_compact_to_t2
  have hf_symm : ∀ (y : R3) (hy : y ∈ surfCarrier K),
      f (e_sph.symm ⟨y, hy⟩).1 = y := by
    intro y hy
    have h1 : e_sph (e_sph.symm ⟨y, hy⟩) = ⟨y, hy⟩ := e_sph.apply_symm_apply ⟨y, hy⟩
    have h2 : (e_sph (e_sph.symm ⟨y, hy⟩)).1 = f (e_sph.symm ⟨y, hy⟩).1 :=
      congrArg Subtype.val (Equiv.ofBijective_apply f_sub ⟨hInj_sub, hSurj_sub⟩ _)
    exact h2.symm.trans (congrArg Subtype.val h1)
  have hInvClose : ∀ (y₀ : R3) (hy₀ : y₀ ∈ surfCarrier K) (δ : ℝ), 0 < δ →
      ∃ δ' : ℝ, 0 < δ' ∧ ∀ (y : R3) (hy : y ∈ surfCarrier K),
        ‖y - y₀‖ < δ' →
        ‖(e_sph.symm ⟨y, hy⟩).1 - (e_sph.symm ⟨y₀, hy₀⟩).1‖ < δ := by
    intro y₀ hy₀ δ hδ
    have hContAt : ContinuousAt (fun z : ↥(surfCarrier K) => (e_sph.symm z).1) ⟨y₀, hy₀⟩ :=
      (continuous_subtype_val.comp he_symm_cont).continuousAt
    obtain ⟨δ', hδ', hBall⟩ := Metric.continuousAt_iff.mp hContAt δ hδ
    refine ⟨δ', hδ', fun y hy hlt => ?_⟩
    have hd : dist (⟨y, hy⟩ : ↥(surfCarrier K)) ⟨y₀, hy₀⟩ < δ' := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact hlt
    have hout := hBall hd
    rwa [dist_eq_norm] at hout

  
  have hTriDistinct : ∀ t : R3 × R3 × R3, ¬ Collinear ℝ (surfTriVerts t) →
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro ⟨a, b, c⟩ hnc
    change a ≠ b ∧ b ≠ c ∧ c ≠ a
    refine ⟨?_, ?_, ?_⟩
    · intro hab
      subst hab
      have hset : ({a, a, c} : Set R3) = {a, c} := by ext z; simp
      apply hnc
      dsimp only [surfTriVerts]
      rw [hset]
      exact collinear_pair ℝ a c
    · intro hbc
      subst hbc
      have hset : ({a, b, b} : Set R3) = {a, b} := by ext z; simp
      apply hnc
      dsimp only [surfTriVerts]
      rw [hset]
      exact collinear_pair ℝ a b
    · intro hca
      subst hca
      have hset : ({c, b, c} : Set R3) = {c, b} := by ext z; simp [or_comm]
      apply hnc
      dsimp only [surfTriVerts]
      rw [hset]
      exact collinear_pair ℝ c b

  have hBarySegCollinear : ∀ u v w : R3,
      (1 / 3 : ℝ) • (u + v + w) ∈ segment ℝ u v →
      Collinear ℝ ({u, v, w} : Set R3) := by
    intro u v w hseg
    rcases hseg with ⟨α, β, _, _, hαβ, heq⟩
    rw [collinear_iff_of_mem (Set.mem_insert u {v, w})]
    refine ⟨v - u, ?_⟩
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | hzw
    · exact ⟨0, by simp [vadd_eq_add]⟩
    · refine ⟨1, ?_⟩
      rw [one_smul, vadd_eq_add]
      abel
    · subst z
      refine ⟨3 * β - 1, ?_⟩
      rw [vadd_eq_add]
      have hw : w = (3 : ℝ) • ((1 / 3 : ℝ) • (u + v + w)) - u - v := by module
      have hα_eq : α = 1 - β := by linarith
      rw [hw, ← heq, hα_eq]
      module

  have hBaryInOpen : ∀ t : R3 × R3 × R3, ¬ Collinear ℝ (surfTriVerts t) →
      (1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2) ∈ surfTriOpen t := by
    intro ⟨a, b, c⟩ hnc
    refine ⟨?_, ?_⟩
    · have hconv : Convex ℝ (surfTriHull (a, b, c)) := convex_convexHull ℝ _
      have ha : a ∈ surfTriHull (a, b, c) :=
        subset_convexHull ℝ (surfTriVerts (a, b, c)) (by simp [surfTriVerts])
      have hb : b ∈ surfTriHull (a, b, c) :=
        subset_convexHull ℝ (surfTriVerts (a, b, c)) (by simp [surfTriVerts])
      have hc : c ∈ surfTriHull (a, b, c) :=
        subset_convexHull ℝ (surfTriVerts (a, b, c)) (by simp [surfTriVerts])
      have hm : (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c ∈ surfTriHull (a, b, c) :=
        hconv hb hc (by norm_num) (by norm_num) (by norm_num)
      have hbary : (1 / 3 : ℝ) • a + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c) ∈
          surfTriHull (a, b, c) :=
        hconv ha hm (by norm_num) (by norm_num) (by norm_num)
      have heq : (1 / 3 : ℝ) • a + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c) =
          (1 / 3 : ℝ) • (a + b + c) := by module
      rwa [← heq]
    · intro hedges
      dsimp only [surfTriEdges] at hedges
      rcases hedges with (hab | hbc) | hca
      · exact hnc (hBarySegCollinear a b c hab)
      · have hsum : a + b + c = b + c + a := by abel
        rw [hsum] at hbc
        have hcol := hBarySegCollinear b c a hbc
        have hset : ({b, c, a} : Set R3) = surfTriVerts (a, b, c) := by
          ext z; simp [surfTriVerts, or_comm, or_left_comm]
        rw [hset] at hcol
        exact hnc hcol
      · have hsum : a + b + c = c + a + b := by abel
        rw [hsum] at hca
        have hcol := hBarySegCollinear c a b hca
        have hset : ({c, a, b} : Set R3) = surfTriVerts (a, b, c) := by
          ext z; simp [surfTriVerts, or_comm, or_left_comm]
        rw [hset] at hcol
        exact hnc hcol

  have hSumEqOfVertsEq : ∀ t₁ t₂ : R3 × R3 × R3,
      ¬ Collinear ℝ (surfTriVerts t₁) →
      ¬ Collinear ℝ (surfTriVerts t₂) →
      surfTriVerts t₁ = surfTriVerts t₂ →
      t₁.1 + t₁.2.1 + t₁.2.2 = t₂.1 + t₂.2.1 + t₂.2.2 := by
    intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ hnc₁ hnc₂ hveq
    obtain ⟨hab₁, hbc₁, hca₁⟩ := hTriDistinct (a₁, b₁, c₁) hnc₁
    obtain ⟨hab₂, hbc₂, hca₂⟩ := hTriDistinct (a₂, b₂, c₂) hnc₂
    let F₁ : Finset R3 := {a₁, b₁, c₁}
    let F₂ : Finset R3 := {a₂, b₂, c₂}
    have hF_eq : F₁ = F₂ := by
      apply Finset.coe_inj.mp
      simpa only [F₁, F₂, Finset.coe_insert, Finset.coe_singleton, surfTriVerts] using hveq
    have ha₁_not : a₁ ∉ ({b₁, c₁} : Finset R3) := by
      simp [hab₁, Ne.symm hca₁]
    have hb₁_not : b₁ ∉ ({c₁} : Finset R3) := by
      simp [hbc₁]
    have ha₂_not : a₂ ∉ ({b₂, c₂} : Finset R3) := by
      simp [hab₂, Ne.symm hca₂]
    have hb₂_not : b₂ ∉ ({c₂} : Finset R3) := by
      simp [hbc₂]
    have hsum₁ : ∑ x ∈ F₁, x = a₁ + b₁ + c₁ := by
      dsimp only [F₁]
      rw [Finset.sum_insert ha₁_not, Finset.sum_insert hb₁_not, Finset.sum_singleton, add_assoc]
    have hsum₂ : ∑ x ∈ F₂, x = a₂ + b₂ + c₂ := by
      dsimp only [F₂]
      rw [Finset.sum_insert ha₂_not, Finset.sum_insert hb₂_not, Finset.sum_singleton, add_assoc]
    calc a₁ + b₁ + c₁ = ∑ x ∈ F₁, x := hsum₁.symm
      _ = ∑ x ∈ F₂, x := by rw [hF_eq]
      _ = a₂ + b₂ + c₂ := hsum₂

  have hIdxVertsNe : ∀ (i j : ℕ) (hi : i < K.length) (hj : j < K.length),
      i < j → surfTriVerts (K[i]'hi) ≠ surfTriVerts (K[j]'hj) := by
    intro i j hi hj hij hveq
    have hnc_i : ¬ Collinear ℝ (surfTriVerts (K[i]'hi)) := hConf.2.1 _ (List.getElem_mem hi)
    have hnc_j : ¬ Collinear ℝ (surfTriVerts (K[j]'hj)) := hConf.2.1 _ (List.getElem_mem hj)
    have hsum := hSumEqOfVertsEq (K[i]'hi) (K[j]'hj) hnc_i hnc_j hveq
    have hopen_i := hBaryInOpen (K[i]'hi) hnc_i
    have hopen_j := hBaryInOpen (K[j]'hj) hnc_j
    rw [← hsum] at hopen_j
    have hdisj := (List.pairwise_iff_getElem.mp hConf.2.2.1) i j hi hj hij
    exact Set.disjoint_left.mp hdisj hopen_i hopen_j

  have hNodup : K.Nodup := by
    change List.Pairwise (· ≠ ·) K
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    exact hIdxVertsNe i j hi hj hij (congrArg surfTriVerts heq)

  have hListMemIdx : ∀ (L : List (R3 × R3 × R3)) (t : R3 × R3 × R3), t ∈ L →
      ∃ (i : ℕ) (hi : i < L.length), L[i]'hi = t := by
    intro L
    induction L with
    | nil =>
      intro t ht; cases ht
    | cons x xs ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := ih t hmem
        exact ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩

  have hVertsUniq : ∀ t₁ ∈ K, ∀ t₂ ∈ K, surfTriVerts t₁ = surfTriVerts t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hveq
    obtain ⟨i, hi, rfl⟩ := hListMemIdx K t₁ ht₁
    obtain ⟨j, hj, rfl⟩ := hListMemIdx K t₂ ht₂
    rcases lt_trichotomy i j with hij | hij | hji
    · exact absurd hveq (hIdxVertsNe i j hi hj hij)
    · subst hij; rfl
    · exact absurd hveq.symm (hIdxVertsNe j i hj hi hji)

  have hMemVertFinset : ∀ (L : List (R3 × R3 × R3)) (v : R3),
      v ∈ surfVertFinset L ↔ v ∈ L.flatMap surfTriVertList := by
    intro L v
    dsimp only [surfVertFinset]
    exact @List.mem_toFinset R3 (Classical.decEq R3) (L.flatMap surfTriVertList) v

  have hAffAdd : ∀ (A : R3 →ᵃ[ℝ] R3) (x u : R3), A (x + u) = A x + A.linear u := by
    intro A x u
    calc A (x + u) = A (u +ᵥ x) := by rw [vadd_eq_add, add_comm]
      _ = A.linear u +ᵥ A x := AffineMap.map_vadd A x u
      _ = A x + A.linear u := by rw [vadd_eq_add, add_comm]

  
  have hEdgeTwo : ∀ t₀ ∈ K, ∀ a ∈ surfTriVerts t₀, ∀ b ∈ surfTriVerts t₀, a ≠ b →
      ∃! t' : R3 × R3 × R3,
        t' ∈ K ∧ t' ≠ t₀ ∧ a ∈ surfTriVerts t' ∧ b ∈ surfTriVerts t' := by
    intro t₀ ht₀ a ha b hb hab
    let γ_seg : ℝ → R3 := fun θ => (1 - θ) • a + θ • b
    have hInjSeg : Set.InjOn γ_seg (Set.Ioo (0 : ℝ) 1) := by
      intro θ₁ _ θ₂ _ heq
      have hdiff : (θ₁ - θ₂) • (b - a) = 0 := by
        calc (θ₁ - θ₂) • (b - a)
            = ((1 - θ₁) • a + θ₁ • b) - ((1 - θ₂) • a + θ₂ • b) := by module
          _ = 0 := sub_eq_zero.mpr heq
      rcases smul_eq_zero.mp hdiff with hθ | hba
      · linarith
      · exact absurd (sub_eq_zero.mp hba).symm hab
    have hSubOpenSeg : γ_seg '' Set.Ioo (0 : ℝ) 1 ⊆ openSegment ℝ a b := by
      rintro y ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      exact ⟨1 - θ, θ, by linarith, hθ0, by ring, rfl⟩
    have hInfOpenSeg : (openSegment ℝ a b).Infinite :=
      ((Set.Ioo_infinite zero_lt_one).image hInjSeg).mono hSubOpenSeg
    let F_bad : Finset R3 := (surfVertFinset domTris).image f
    obtain ⟨p, hp_open, hp_not_bad⟩ := hInfOpenSeg.exists_notMem_finset F_bad
    have hp_hull : p ∈ surfTriHull t₀ :=
      segment_subset_convexHull ha hb (openSegment_subset_segment ℝ a b hp_open)
    have hp_carrier : p ∈ surfCarrier K := Set.mem_biUnion ht₀ hp_hull
    let x₀ : R3 := (e_sph.symm ⟨p, hp_carrier⟩).1
    have hx₀ : x₀ ∈ plCubeBdry 1 := (e_sph.symm ⟨p, hp_carrier⟩).2
    have hfx₀ : f x₀ = p := hf_symm p hp_carrier
    have hNotVert : x₀ ∉ surfVertFinset domTris := by
      intro hmem
      apply hp_not_bad
      rw [← hfx₀]
      exact Finset.mem_image_of_mem f hmem
    obtain ⟨d_pos, d_neg, v₁, v₂_pos, v₂_neg, ψ, δ,
        hδ, hd_pos, hd_neg, hInjΨ, hΨ_pos, hΨ_neg, hΨ_surj⟩ :=
      cube_bdry_nonvert_hinge_chart domTris hConfDom hCarrierDom x₀ hx₀ hNotVert
    have hMapsΨ : Set.MapsTo ψ (closedSquare2 1) (plCubeBdry 1) := by
      intro w hw
      rcases le_total (0 : ℝ) w.2 with hw2_pos | hw2_neg
      · have hmem := (hΨ_pos w hw.1 hw2_pos (le_trans (le_abs_self w.2) hw.2)).2
        rw [← hCarrierDom]
        exact Set.mem_biUnion hd_pos hmem
      · have hmem := (hΨ_neg w hw.1 (by linarith [(abs_le.mp hw.2).1]) hw2_neg).2
        rw [← hCarrierDom]
        exact Set.mem_biUnion hd_neg hmem
    obtain ⟨A_pos, hEq_pos⟩ := hAffF d_pos hd_pos
    obtain ⟨A_neg, hEq_neg⟩ := hAffF d_neg hd_neg
    have hΨ00_pos := hΨ_pos (0, 0) (by norm_num) (by norm_num) (by norm_num)
    have hΨ00_neg := hΨ_neg (0, 0) (by norm_num) (by norm_num) (by norm_num)
    have hΨ00_eq : ψ (0, 0) = x₀ := by
      simpa using hΨ00_pos.1
    have hx₀_in_pos : x₀ ∈ surfTriHull d_pos := hΨ00_eq ▸ hΨ00_pos.2
    have hx₀_in_neg : x₀ ∈ surfTriHull d_neg := hΨ00_eq ▸ hΨ00_neg.2
    have hApos_x₀ : A_pos x₀ = p := (hEq_pos hx₀_in_pos).symm.trans hfx₀
    have hAneg_x₀ : A_neg x₀ = p := (hEq_neg hx₀_in_neg).symm.trans hfx₀
    have hΨ10_pos := hΨ_pos (1, 0) (by norm_num) (by norm_num) (by norm_num)
    have hΨ10_neg := hΨ_neg (1, 0) (by norm_num) (by norm_num) (by norm_num)
    have hΨ10_eq : ψ (1, 0) = x₀ + v₁ := by
      simpa using hΨ10_pos.1
    have hx₁_in_pos : x₀ + v₁ ∈ surfTriHull d_pos := hΨ10_eq ▸ hΨ10_pos.2
    have hx₁_in_neg : x₀ + v₁ ∈ surfTriHull d_neg := hΨ10_eq ▸ hΨ10_neg.2
    have hLinV₁_eq : A_pos.linear v₁ = A_neg.linear v₁ := by
      have h1 : f (x₀ + v₁) = p + A_pos.linear v₁ := by
        rw [hEq_pos hx₁_in_pos, hAffAdd, hApos_x₀]
      have h2 : f (x₀ + v₁) = p + A_neg.linear v₁ := by
        rw [hEq_neg hx₁_in_neg, hAffAdd, hAneg_x₀]
      exact add_left_cancel (h1.symm.trans h2)
    let g : ℝ × ℝ → R3 := f ∘ ψ
    let u₁ : R3 := A_pos.linear v₁
    let u₂_pos : R3 := A_pos.linear v₂_pos
    let u₂_neg : R3 := A_neg.linear v₂_neg
    have hInjG : Set.InjOn g (closedSquare2 1) := hInjF.comp hInjΨ hMapsΨ
    have hMapsG : Set.MapsTo g (closedSquare2 1) (surfCarrier K) := by
      intro w hw
      rw [← hImgF]
      exact Set.mem_image_of_mem f (hMapsΨ hw)
    have hG_pos : ∀ w : ℝ × ℝ, |w.1| ≤ 1 → 0 ≤ w.2 → w.2 ≤ 1 →
        g w = p + w.1 • u₁ + w.2 • u₂_pos := by
      intro w hw1 hw2a hw2b
      obtain ⟨hψ_eq, hψ_mem⟩ := hΨ_pos w hw1 hw2a hw2b
      change f (ψ w) = p + w.1 • u₁ + w.2 • u₂_pos
      rw [hEq_pos hψ_mem, hψ_eq, add_assoc, hAffAdd, map_add, map_smul, map_smul,
        hApos_x₀, ← add_assoc]
    have hG_neg : ∀ w : ℝ × ℝ, |w.1| ≤ 1 → -1 ≤ w.2 → w.2 ≤ 0 →
        g w = p + w.1 • u₁ + w.2 • u₂_neg := by
      intro w hw1 hw2a hw2b
      obtain ⟨hψ_eq, hψ_mem⟩ := hΨ_neg w hw1 hw2a hw2b
      change f (ψ w) = p + w.1 • u₁ + w.2 • u₂_neg
      rw [hEq_neg hψ_mem, hψ_eq, add_assoc, hAffAdd, map_add, map_smul, map_smul,
        hAneg_x₀, ← hLinV₁_eq, ← add_assoc]
    obtain ⟨δ_surf, hδ_surf, hClose_p⟩ := hInvClose p hp_carrier δ hδ
    have hSurjLoc : ∀ y ∈ surfCarrier K, ‖y - p‖ < δ_surf →
        ∃ w : ℝ × ℝ, |w.1| < 1 ∧ |w.2| < 1 ∧ g w = y := by
      intro y hy hnorm
      let y_dom : R3 := (e_sph.symm ⟨y, hy⟩).1
      have hy_dom : y_dom ∈ plCubeBdry 1 := (e_sph.symm ⟨y, hy⟩).2
      have hdist_dom : ‖y_dom - x₀‖ < δ := hClose_p y hy hnorm
      obtain ⟨w, hw1, hw2, hψw⟩ := hΨ_surj y_dom hy_dom hdist_dom
      refine ⟨w, hw1, hw2, ?_⟩
      change f (ψ w) = y
      rw [hψw]
      exact hf_symm y hy
    exact hinge_chart_edge_incidence_two K hConf hVertsUniq t₀ ht₀ a b p ha hb hab hp_open
      g u₁ u₂_pos u₂_neg δ_surf hδ_surf hInjG hMapsG hG_pos hG_neg hSurjLoc

  
  have hTriFinsetProps : ∀ t ∈ K,
      (({t.1, t.2.1, t.2.2} : Finset R3) : Set R3) = surfTriVerts t ∧
      ({t.1, t.2.1, t.2.2} : Finset R3) ⊆ surfVertFinset K ∧
      ({t.1, t.2.1, t.2.2} : Finset R3).card = 3 := by
    intro t ht
    obtain ⟨hab, hbc, hca⟩ := hTriDistinct t (hConf.2.1 t ht)
    refine ⟨by simp [surfTriVerts], ?_, ?_⟩
    · intro u hu
      rw [hMemVertFinset K u, List.mem_flatMap]
      refine ⟨t, ht, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> simp [surfTriVertList]
    · have ha_not : t.1 ∉ ({t.2.1, t.2.2} : Finset R3) := by simp [hab, Ne.symm hca]
      have hb_not : t.2.1 ∉ ({t.2.2} : Finset R3) := by simp [hbc]
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
        Finset.card_singleton]

  have hCard4 : 4 ≤ (surfVertFinset K).card := by
    have hKne : K ≠ [] := hConf.1
    let t₀ : R3 × R3 × R3 := K.head hKne
    have ht₀ : t₀ ∈ K := List.head_mem hKne
    obtain ⟨hab₀, _, _⟩ := hTriDistinct t₀ (hConf.2.1 t₀ ht₀)
    have ha₀ : t₀.1 ∈ surfTriVerts t₀ := by simp [surfTriVerts]
    have hb₀ : t₀.2.1 ∈ surfTriVerts t₀ := by simp [surfTriVerts]
    obtain ⟨t', ⟨ht', hne_t', _, _⟩, _⟩ := hEdgeTwo t₀ ht₀ t₀.1 ha₀ t₀.2.1 hb₀ hab₀
    obtain ⟨hCoe₀, hSub₀, hCard₀⟩ := hTriFinsetProps t₀ ht₀
    obtain ⟨hCoe', hSub', hCard'⟩ := hTriFinsetProps t' ht'
    by_contra hlt4
    have hle3 : (surfVertFinset K).card ≤ 3 := by omega
    have hle₀ : (surfVertFinset K).card ≤ ({t₀.1, t₀.2.1, t₀.2.2} : Finset R3).card := by
      rw [hCard₀]; exact hle3
    have hle' : (surfVertFinset K).card ≤ ({t'.1, t'.2.1, t'.2.2} : Finset R3).card := by
      rw [hCard']; exact hle3
    have hEq₀ : ({t₀.1, t₀.2.1, t₀.2.2} : Finset R3) = surfVertFinset K :=
      Finset.eq_of_subset_of_card_le hSub₀ hle₀
    have hEq' : ({t'.1, t'.2.1, t'.2.2} : Finset R3) = surfVertFinset K :=
      Finset.eq_of_subset_of_card_le hSub' hle'
    have hVertsEq : surfTriVerts t' = surfTriVerts t₀ := by
      rw [← hCoe', ← hCoe₀, hEq', hEq₀]
    exact hne_t' (hVertsUniq t' ht' t₀ ht₀ hVertsEq)

  
  have hClosedUnion : ∀ L : List (R3 × R3 × R3),
      IsClosed (⋃ t ∈ L, surfTriHull t) := by
    intro L
    induction L with
    | nil => simp
    | cons t ts ih =>
      have hEq : (⋃ x ∈ t :: ts, surfTriHull x) = surfTriHull t ∪ (⋃ x ∈ ts, surfTriHull x) := by
        ext z; simp
      rw [hEq]
      have hFin : (surfTriVerts t).Finite := by
        dsimp only [surfTriVerts]
        exact ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
      exact ((Set.Finite.isCompact_convexHull ℝ hFin).isClosed).union ih

  have hSegCollinearOfMem : ∀ a b c : R3, a ∈ segment ℝ b c →
      Collinear ℝ ({a, b, c} : Set R3) := by
    intro a b c hseg
    rcases hseg with ⟨α, β, _, _, hαβ, heq⟩
    have hc_mem : c ∈ ({a, b, c} : Set R3) := by simp
    rw [collinear_iff_of_mem hc_mem]
    refine ⟨b - c, ?_⟩
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨α, ?_⟩
      rw [vadd_eq_add, ← heq]
      have hβ : β = 1 - α := by linarith
      rw [hβ]
      module
    · refine ⟨1, ?_⟩
      rw [one_smul, vadd_eq_add]
      abel
    · exact ⟨0, by simp [vadd_eq_add]⟩

  have hLinks : ∀ v ∈ surfVertFinset K,
      ∃ lk : List R3,
        3 ≤ lk.length ∧
        lk.Nodup ∧
        (∀ u ∈ lk, u ∈ surfVertFinset K ∧ u ≠ v) ∧
        ∀ t ∈ K,
          (v ∈ surfTriVerts t ↔
            ∃ i : Fin lk.length,
              surfTriVerts t =
                {v, lk[i.val]'i.isLt,
                 lk[(i.val + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}) := by
    intro v hv
    have hv_flat : v ∈ K.flatMap surfTriVertList := (hMemVertFinset K v).mp hv
    rcases List.mem_flatMap.mp hv_flat with ⟨t_v, ht_v, hv_list⟩
    have hv_verts : v ∈ surfTriVerts t_v := by
      simpa [surfTriVertList, surfTriVerts] using hv_list
    have hv_carrier : v ∈ surfCarrier K :=
      Set.mem_biUnion ht_v (subset_convexHull ℝ (surfTriVerts t_v) hv_verts)
    let x_v : R3 := (e_sph.symm ⟨v, hv_carrier⟩).1
    have hx_v : x_v ∈ plCubeBdry 1 := (e_sph.symm ⟨v, hv_carrier⟩).2
    have hfx_v : f x_v = v := hf_symm v hv_carrier

    have hNotInNonInc : ∀ t ∈ K, v ∉ surfTriVerts t → v ∉ surfTriHull t := by
      intro t ht hv_not hv_hull
      have hv_inter : v ∈ surfTriHull t_v ∩ surfTriHull t :=
        ⟨subset_convexHull ℝ (surfTriVerts t_v) hv_verts, hv_hull⟩
      rw [hConf.2.2.2 t_v ht_v t ht] at hv_inter
      have hnc_tv : ¬ Collinear ℝ (surfTriVerts t_v) := hConf.2.1 t_v ht_v
      rcases t_v with ⟨a, b, c⟩
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv_verts
      rcases hv_verts with rfl | rfl | rfl
      · have hsub : surfTriVerts (v, b, c) ∩ surfTriVerts t ⊆ ({b, c} : Set R3) := by
          intro z ⟨hz1, hz2⟩
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
          rcases hz1 with rfl | hbc
          · exact absurd hz2 hv_not
          · exact hbc
        have hseg : v ∈ segment ℝ b c := by
          rw [← convexHull_pair (𝕜 := ℝ) b c]
          exact convexHull_mono hsub hv_inter
        exact hnc_tv (hSegCollinearOfMem v b c hseg)
      · have hsub : surfTriVerts (a, v, c) ∩ surfTriVerts t ⊆ ({a, c} : Set R3) := by
          intro z ⟨hz1, hz2⟩
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
          rcases hz1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hz2 hv_not
          · exact Or.inr rfl
        have hseg : v ∈ segment ℝ a c := by
          rw [← convexHull_pair (𝕜 := ℝ) a c]
          exact convexHull_mono hsub hv_inter
        have hcol := hSegCollinearOfMem v a c hseg
        have hset : ({v, a, c} : Set R3) = surfTriVerts (a, v, c) := by
          ext z; simp [surfTriVerts, or_left_comm]
        rw [hset] at hcol
        exact hnc_tv hcol
      · have hsub : surfTriVerts (a, b, v) ∩ surfTriVerts t ⊆ ({a, b} : Set R3) := by
          intro z ⟨hz1, hz2⟩
          simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 ⊢
          rcases hz1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hz2 hv_not
        have hseg : v ∈ segment ℝ a b := by
          rw [← convexHull_pair (𝕜 := ℝ) a b]
          exact convexHull_mono hsub hv_inter
        have hcol := hSegCollinearOfMem v a b hseg
        have hset : ({v, a, b} : Set R3) = surfTriVerts (a, b, v) := by
          ext z; simp [surfTriVerts, or_comm, or_left_comm]
        rw [hset] at hcol
        exact hnc_tv hcol

    obtain ⟨r₀, hr₀, hPuncPre⟩ := punctured_cube_bdry_nbhd_preconnected x_v hx_v
    let L_non : List (R3 × R3 × R3) :=
      K.filter (fun t => @decide (v ∉ surfTriVerts t) (Classical.propDecidable _))
    let C_non : Set R3 := ⋃ t ∈ L_non, surfTriHull t
    have hClosedNon : IsClosed C_non := hClosedUnion L_non
    have hv_not_Cnon : v ∉ C_non := by
      simp only [C_non, L_non, Set.mem_iUnion, List.mem_filter]
      rintro ⟨t, ⟨ht, hdec⟩, hvh⟩
      have hv_not : v ∉ surfTriVerts t :=
        @of_decide_eq_true (v ∉ surfTriVerts t) (Classical.propDecidable _) hdec
      exact hNotInNonInc t ht hv_not hvh
    have hOpenComplNon : IsOpen (C_nonᶜ) := isOpen_compl_iff.mpr hClosedNon
    have hv_in_compl : f x_v ∈ C_nonᶜ := by
      rw [hfx_v]; exact hv_not_Cnon
    have hNhdsF : f ⁻¹' (C_nonᶜ) ∈ nhdsWithin x_v (plCubeBdry 1) :=
      (hContF x_v hx_v).preimage_mem_nhdsWithin (hOpenComplNon.mem_nhds hv_in_compl)
    obtain ⟨δ_f, hδ_f, hBall_f⟩ := Metric.mem_nhdsWithin_iff.mp hNhdsF
    let r : ℝ := min (r₀ / 2) (δ_f / 4)
    have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
    have hr_lt_r₀ : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h2r_lt_δf : 2 * r < δ_f := by
      have hle : r ≤ δ_f / 4 := min_le_right _ _
      linarith
    let U_r : Set R3 := {x : R3 | x ∈ plCubeBdry 1 ∧ x ≠ x_v ∧ ∀ i : Fin 3, |x i - x_v i| < r}
    let P : Set R3 := f '' U_r
    have hPreUr : IsPreconnected U_r := hPuncPre r ⟨hr_pos, hr_lt_r₀⟩
    have hPreP : IsPreconnected P := hPreUr.image f (hContF.mono (fun _ hx => hx.1))
    have hUr_props : ∀ x ∈ U_r, f x ∈ surfCarrier K ∧ f x ∉ C_non ∧ f x ≠ v := by
      intro x ⟨hx_bdry, hx_ne, hx_coord⟩
      have hnorm_lt : ‖x - x_v‖ < 2 * r := by
        have hsq : ∀ i : Fin 3, |x i - x_v i| ^ 2 < r ^ 2 := by
          intro i
          have hi : |x i - x_v i| < r := hx_coord i
          have h0 : 0 ≤ |x i - x_v i| := abs_nonneg _
          nlinarith
        have hnorm_sq : ‖x - x_v‖ ^ 2 = ∑ i : Fin 3, ‖(x - x_v).ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (x - x_v)
        rw [Fin.sum_univ_three] at hnorm_sq
        have h0' : ‖(x - x_v).ofLp 0‖ ^ 2 = |x 0 - x_v 0| ^ 2 := by simp [Real.norm_eq_abs]
        have h1' : ‖(x - x_v).ofLp 1‖ ^ 2 = |x 1 - x_v 1| ^ 2 := by simp [Real.norm_eq_abs]
        have h2' : ‖(x - x_v).ofLp 2‖ ^ 2 = |x 2 - x_v 2| ^ 2 := by simp [Real.norm_eq_abs]
        have hsq0 := hsq 0
        have hsq1 := hsq 1
        have hsq2 := hsq 2
        have hnn : 0 ≤ ‖x - x_v‖ := norm_nonneg _
        nlinarith
      have hdist_f : x ∈ Metric.ball x_v δ_f ∩ plCubeBdry 1 := by
        refine ⟨?_, hx_bdry⟩
        rw [Metric.mem_ball, dist_eq_norm]
        linarith
      refine ⟨?_, hBall_f hdist_f, ?_⟩
      · rw [← hImgF]; exact Set.mem_image_of_mem f hx_bdry
      · intro hfv
        rw [← hfx_v] at hfv
        exact hx_ne (hInjF hx_bdry hx_v hfv)

    obtain ⟨δ_ray, hδ_ray, hClose_v⟩ := hInvClose v hv_carrier r hr_pos
    have hRayInP : ∀ t_s ∈ K, v ∈ surfTriVerts t_s →
        ∃ y_s : R3, y_s ∈ P ∧ y_s ∈ surfTriHull t_s ∧ y_s ≠ v := by
      intro t_s ht_s hv_s
      obtain ⟨hab_s, _, _⟩ := hTriDistinct t_s (hConf.2.1 t_s ht_s)
      let u_s : R3 := if t_s.1 ≠ v then t_s.1 else t_s.2.1
      have hu_s_mem : u_s ∈ surfTriVerts t_s := by
        dsimp only [u_s]
        split_ifs <;> simp [surfTriVerts]
      have hu_s_ne : u_s ≠ v := by
        dsimp only [u_s]
        split_ifs with h1
        · exact h1
        · have h1_eq : t_s.1 = v := Classical.not_not.mp h1
          rw [← h1_eq]
          exact hab_s.symm
      have hden_pos : 0 < 2 * (‖u_s - v‖ + 1) := by linarith [norm_nonneg (u_s - v)]
      let lam : ℝ := min (1 / 2 : ℝ) (δ_ray / (2 * (‖u_s - v‖ + 1)))
      have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hδ_ray hden_pos)
      have hlam_le_half : lam ≤ 1 / 2 := min_le_left _ _
      have hlam_le_div : lam ≤ δ_ray / (2 * (‖u_s - v‖ + 1)) := min_le_right _ _
      let y_s : R3 := (1 - lam) • v + lam • u_s
      have hy_s_hull : y_s ∈ surfTriHull t_s :=
        (convex_convexHull ℝ _) (subset_convexHull ℝ _ hv_s) (subset_convexHull ℝ _ hu_s_mem)
          (by linarith) (le_of_lt hlam_pos) (by ring)
      have hy_s_carrier : y_s ∈ surfCarrier K := Set.mem_biUnion ht_s hy_s_hull
      have hdiff_eq : y_s - v = lam • (u_s - v) := by
        dsimp only [y_s]; module
      have hy_s_ne : y_s ≠ v := by
        intro heq
        have hzero : lam • (u_s - v) = 0 := by rw [← hdiff_eq, sub_eq_zero.mpr heq]
        rcases smul_eq_zero.mp hzero with hlam0 | hu0
        · linarith
        · exact hu_s_ne (sub_eq_zero.mp hu0)
      have hnorm_y : ‖y_s - v‖ < δ_ray := by
        rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hlam_pos)]
        have hmul := mul_le_mul_of_nonneg_right hlam_le_div (le_of_lt hden_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)] at hmul
        have hnn : 0 ≤ ‖u_s - v‖ := norm_nonneg _
        nlinarith
      let x_s : R3 := (e_sph.symm ⟨y_s, hy_s_carrier⟩).1
      have hx_s_bdry : x_s ∈ plCubeBdry 1 := (e_sph.symm ⟨y_s, hy_s_carrier⟩).2
      have hfx_s : f x_s = y_s := hf_symm y_s hy_s_carrier
      have hx_s_ne : x_s ≠ x_v := by
        intro heq
        apply hy_s_ne
        rw [← hfx_s, heq, hfx_v]
      have hx_s_close : ‖x_s - x_v‖ < r := hClose_v y_s hy_s_carrier hnorm_y
      have hx_s_Ur : x_s ∈ U_r := by
        refine ⟨hx_s_bdry, hx_s_ne, fun i => ?_⟩
        have hcoord : |(x_s - x_v) i| ≤ ‖x_s - x_v‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x_s - x_v) i
        have hsub_i : (x_s - x_v) i = x_s i - x_v i := rfl
        rw [hsub_i] at hcoord
        exact lt_of_le_of_lt hcoord hx_s_close
      exact ⟨y_s, ⟨x_s, hx_s_Ur, hfx_s⟩, hy_s_hull, hy_s_ne⟩

    have hStarConn : ∀ A : Set (R3 × R3 × R3),
        (∃ t₀ ∈ K, v ∈ surfTriVerts t₀ ∧ t₀ ∈ A) →
        (∀ t₁ ∈ K, v ∈ surfTriVerts t₁ → t₁ ∈ A →
          ∀ t₂ ∈ K, v ∈ surfTriVerts t₂ →
          (∃ u : R3, u ≠ v ∧ u ∈ surfTriVerts t₁ ∧ u ∈ surfTriVerts t₂) →
          t₂ ∈ A) →
        ∀ t ∈ K, v ∈ surfTriVerts t → t ∈ A := by
      intro A ⟨t₀, ht₀, hv_t₀, ht₀_A⟩ hStep t_bad ht_bad hv_bad
      by_contra hnotA
      let L₁ : List (R3 × R3 × R3) :=
        K.filter (fun t => @decide (v ∈ surfTriVerts t ∧ t ∈ A) (Classical.propDecidable _))
      let L₂ : List (R3 × R3 × R3) :=
        K.filter (fun t => @decide (v ∈ surfTriVerts t ∧ t ∉ A) (Classical.propDecidable _))
      let C₁ : Set R3 := ⋃ t ∈ L₁, surfTriHull t
      let C₂ : Set R3 := ⋃ t ∈ L₂, surfTriHull t
      have hClosedC₁ : IsClosed C₁ := hClosedUnion L₁
      have hClosedC₂ : IsClosed C₂ := hClosedUnion L₂
      have hP_sub : P ⊆ C₁ ∪ C₂ := by
        rintro y ⟨x, hx_Ur, rfl⟩
        obtain ⟨hfx_car, hfx_not_non, _⟩ := hUr_props x hx_Ur
        simp only [surfCarrier, Set.mem_iUnion] at hfx_car
        rcases hfx_car with ⟨t, ht, hfxt⟩
        have hv_in_t : v ∈ surfTriVerts t := by
          by_contra hv_notin
          apply hfx_not_non
          simp only [C_non, L_non, Set.mem_iUnion, List.mem_filter]
          exact ⟨t, ⟨ht, @decide_eq_true _ (Classical.propDecidable _) hv_notin⟩, hfxt⟩
        by_cases htA : t ∈ A
        · left
          simp only [C₁, L₁, Set.mem_iUnion, List.mem_filter]
          exact ⟨t, ⟨ht, @decide_eq_true _ (Classical.propDecidable _) ⟨hv_in_t, htA⟩⟩, hfxt⟩
        · right
          simp only [C₂, L₂, Set.mem_iUnion, List.mem_filter]
          exact ⟨t, ⟨ht, @decide_eq_true _ (Classical.propDecidable _) ⟨hv_in_t, htA⟩⟩, hfxt⟩
      have hInterSubV : C₁ ∩ C₂ ⊆ ({v} : Set R3) := by
        rintro y ⟨hy1, hy2⟩
        simp only [C₁, C₂, L₁, L₂, Set.mem_iUnion, List.mem_filter] at hy1 hy2
        rcases hy1 with ⟨t₁, ⟨ht₁, hdec₁⟩, hy_t₁⟩
        rcases hy2 with ⟨t₂, ⟨ht₂, hdec₂⟩, hy_t₂⟩
        obtain ⟨hv₁, ht₁A⟩ :=
          @of_decide_eq_true (v ∈ surfTriVerts t₁ ∧ t₁ ∈ A) (Classical.propDecidable _) hdec₁
        obtain ⟨hv₂, ht₂notA⟩ :=
          @of_decide_eq_true (v ∈ surfTriVerts t₂ ∧ t₂ ∉ A) (Classical.propDecidable _) hdec₂
        have hy_int : y ∈ convexHull ℝ (surfTriVerts t₁ ∩ surfTriVerts t₂) := by
          rw [← hConf.2.2.2 t₁ ht₁ t₂ ht₂]
          exact ⟨hy_t₁, hy_t₂⟩
        have hverts_sub : surfTriVerts t₁ ∩ surfTriVerts t₂ ⊆ ({v} : Set R3) := by
          intro u ⟨hu1, hu2⟩
          simp only [Set.mem_singleton_iff]
          by_contra huv
          exact ht₂notA (hStep t₁ ht₁ hv₁ ht₁A t₂ ht₂ hv₂ ⟨u, huv, hu1, hu2⟩)
        rw [← convexHull_singleton (𝕜 := ℝ) v]
        exact convexHull_mono hverts_sub hy_int
      have hDisjPInter : P ∩ (C₁ ∩ C₂) = ∅ := by
        apply Set.Subset.antisymm _ (Set.empty_subset _)
        rintro y ⟨⟨x, hx_Ur, rfl⟩, hy_int⟩
        have hy_v : f x = v := Set.mem_singleton_iff.mp (hInterSubV hy_int)
        exact (hUr_props x hx_Ur).2.2 hy_v
      have hOrSub : P ⊆ C₁ ∨ P ⊆ C₂ :=
        (isPreconnected_iff_subset_of_disjoint_closed.mp hPreP)
          C₁ C₂ hClosedC₁ hClosedC₂ hP_sub hDisjPInter
      obtain ⟨y₁, hy₁_P, hy₁_hull, hy₁_ne⟩ := hRayInP t₀ ht₀ hv_t₀
      obtain ⟨y₂, hy₂_P, hy₂_hull, hy₂_ne⟩ := hRayInP t_bad ht_bad hv_bad
      have hy₁_C₁ : y₁ ∈ C₁ := by
        simp only [C₁, L₁, Set.mem_iUnion, List.mem_filter]
        exact ⟨t₀, ⟨ht₀, @decide_eq_true _ (Classical.propDecidable _) ⟨hv_t₀, ht₀_A⟩⟩, hy₁_hull⟩
      have hy₂_C₂ : y₂ ∈ C₂ := by
        simp only [C₂, L₂, Set.mem_iUnion, List.mem_filter]
        exact ⟨t_bad, ⟨ht_bad, @decide_eq_true _ (Classical.propDecidable _) ⟨hv_bad, hnotA⟩⟩,
          hy₂_hull⟩
      rcases hOrSub with hSub₁ | hSub₂
      · exact hy₂_ne (Set.mem_singleton_iff.mp (hInterSubV ⟨hSub₁ hy₂_P, hy₂_C₂⟩))
      · exact hy₁_ne (Set.mem_singleton_iff.mp (hInterSubV ⟨hy₁_C₁, hSub₂ hy₁_P⟩))

    exact star_cycle_walk_from_degree_two K hConf hNodup hVertsUniq hEdgeTwo v hv hStarConn

  exact ⟨hPreCarrier, hNodup, hCard4, hVertsUniq, hEdgeTwo, hLinks⟩


theorem poly_sphere_link_cycle_and_zero_saddle_split (K : List (R3 × R3 × R3))
    (hConf : IsConformingTriList K)
    (hMan : PolySphereManifoldSpec K)
    (hGen : IsGenericHeightDir K (BraidClosure.mkR3 0 0 1)) :
    (∀ v ∈ surfVertFinset K, ∃ lk : List R3, FullLinkCycle K v lk) ∧
    (∀ v ∈ surfVertFinset K,
      surfMidTriCount K (BraidClosure.mkR3 0 0 1) v < 4 →
      (∃ t₁ ∈ K, v ∈ surfTriVerts t₁ ∧ ∃ u₀ ∈ surfTriVerts t₁, u₀ 2 < v 2) →
      (∃ t₂ ∈ K, v ∈ surfTriVerts t₂ ∧ ∃ w₀ ∈ surfTriVerts t₂, v 2 < w₀ 2) →
      ∃ down_u up_w : List R3, VertexLinkArcSplit K v down_u up_w) :=
by
  classical
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hInnerE2 : ∀ x : R3, inner ℝ e₂ x = x 2 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [e₂, BraidClosure.mkR3]
  have hMemFinset : ∀ x : R3, x ∈ surfVertFinset K ↔ x ∈ K.flatMap surfTriVertList := by
    intro x
    dsimp only [surfVertFinset]
    exact @List.mem_toFinset R3 (Classical.decEq R3) (K.flatMap surfTriVertList) x
  have hVertListIff : ∀ (t : R3 × R3 × R3) (x : R3),
      x ∈ surfTriVertList t ↔ x ∈ surfTriVerts t := by
    intro t x
    simp [surfTriVertList, surfTriVerts]
  have hUniqueZ : ∀ u ∈ surfVertFinset K, ∀ w ∈ surfVertFinset K, u 2 = w 2 → u = w := by
    intro u hu w hw heq
    apply hGen.2 u ((hMemFinset u).mp hu) w ((hMemFinset w).mp hw)
    rw [hInnerE2, hInnerE2]
    exact heq
  have hGetCongr : ∀ {α : Type _} (M : List α) (a b : ℕ)
      (ha : a < M.length) (hb : b < M.length), a = b → M[a]'ha = M[b]'hb := by
    intro _ M a b ha hb hab
    subst hab
    rfl
  have mod_add_eq : ∀ (x y d : ℕ), ((x % d) + y) % d = (x + y) % d := by
    intro x y d
    rw [Nat.add_mod (x % d) y d, Nat.mod_mod, ← Nat.add_mod]
  have succ_mod_inj : ∀ {a b d : ℕ}, a < d → b < d → (a + 1) % d = (b + 1) % d → a = b := by
    intro a b d ha hb heq
    by_cases ha1 : a + 1 < d <;> by_cases hb1 : b + 1 < d
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at heq
      omega
    · have hbd : b + 1 = d := by omega
      rw [Nat.mod_eq_of_lt ha1, hbd, Nat.mod_self] at heq
      omega
    · have had : a + 1 = d := by omega
      rw [had, Nat.mod_self, Nat.mod_eq_of_lt hb1] at heq
      omega
    · omega
  have no_two_cycle_mod : ∀ {a b d : ℕ},
      3 ≤ d → a < d → b < d → a = (b + 1) % d → (a + 1) % d = b → False := by
    intro a b d hd3 ha hb hab hba
    by_cases hb1 : b + 1 < d
    · rw [Nat.mod_eq_of_lt hb1] at hab
      by_cases ha1 : a + 1 < d
      · rw [Nat.mod_eq_of_lt ha1] at hba
        omega
      · have had : a + 1 = d := by omega
        rw [had, Nat.mod_self] at hba
        omega
    · have hbd : b + 1 = d := by omega
      rw [hbd, Nat.mod_self] at hab
      have ha1 : a + 1 < d := by omega
      rw [Nat.mod_eq_of_lt ha1] at hba
      omega

  have hConj1 : ∀ v ∈ surfVertFinset K, ∃ lk : List R3, FullLinkCycle K v lk := by
    intro v hv
    obtain ⟨lk, hd3, hNodup, hLkVerts, hLkIff⟩ := hMan.2.2.2.2.2 v hv
    let d : ℕ := lk.length
    have hd_pos : 0 < d := by omega
    let P_ex : ℕ → Prop := fun r =>
      ∀ hr : r < d,
        ∃ t ∈ K,
          surfTriVerts t =
            {v, lk[r]'hr, lk[(r + 1) % d]'(Nat.mod_lt _ hd_pos)}
    rcases List.mem_flatMap.mp ((hMemFinset v).mp hv) with ⟨t₀, ht₀_K, hv_t₀_list⟩
    have hv_t₀ : v ∈ surfTriVerts t₀ := (hVertListIff t₀ v).mp hv_t₀_list
    obtain ⟨i₀, ht₀_verts⟩ := (hLkIff t₀ ht₀_K).mp hv_t₀
    have hr₀ : i₀.val < d := i₀.isLt
    have hPr₀ : P_ex i₀.val := fun _ => ⟨t₀, ht₀_K, ht₀_verts⟩
    have hStep : ∀ r : ℕ, r < d → P_ex r → P_ex ((r + 1) % d) := by
      intro r hr hPr
      obtain ⟨t_r, ht_r_K, ht_r_verts⟩ := hPr hr
      have hr1 : (r + 1) % d < d := Nat.mod_lt _ hd_pos
      let u : R3 := lk[(r + 1) % d]'hr1
      have hu_ne_v : u ≠ v := (hLkVerts u (List.getElem_mem hr1)).2
      have hv_ne_u : v ≠ u := hu_ne_v.symm
      have hv_in_tr : v ∈ surfTriVerts t_r := by
        rw [ht_r_verts]; exact Or.inl rfl
      have hu_in_tr : u ∈ surfTriVerts t_r := by
        rw [ht_r_verts]; exact Or.inr (Or.inr rfl)
      obtain ⟨t', ⟨ht'_K, ht'_ne, hv_t', hu_t'⟩, _⟩ :=
        hMan.2.2.2.2.1 t_r ht_r_K v hv_in_tr u hu_in_tr hv_ne_u
      obtain ⟨j, ht'_verts⟩ := (hLkIff t' ht'_K).mp hv_t'
      have hu_cases : u = v ∨ u = lk[j.val]'j.isLt ∨
          u = lk[(j.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) := by
        simpa only [ht'_verts, Set.mem_insert_iff, Set.mem_singleton_iff] using hu_t'
      rcases hu_cases with huv | huj | huj1
      · exact absurd huv hu_ne_v
      · have hj_eq : (r + 1) % d = j.val :=
          (List.Nodup.getElem_inj_iff hNodup).mp huj
        intro hr1'
        refine ⟨t', ht'_K, ?_⟩
        have h1 : lk[j.val]'j.isLt = lk[(r + 1) % d]'hr1' :=
          hGetCongr lk j.val ((r + 1) % d) j.isLt hr1' hj_eq.symm
        have h2 : lk[(j.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
            lk[((r + 1) % d + 1) % d]'(Nat.mod_lt _ hd_pos) :=
          hGetCongr lk ((j.val + 1) % d) (((r + 1) % d + 1) % d) _ _ (by rw [hj_eq])
        rw [ht'_verts, h1, h2]
      · exfalso
        have hj1_eq : (r + 1) % d = (j.val + 1) % d :=
          (List.Nodup.getElem_inj_iff hNodup).mp huj1
        have hrj : r = j.val := succ_mod_inj hr j.isLt hj1_eq
        have h1 : lk[j.val]'j.isLt = lk[r]'hr :=
          hGetCongr lk j.val r j.isLt hr hrj.symm
        have h2 : lk[(j.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
            lk[(r + 1) % d]'hr1 :=
          hGetCongr lk ((j.val + 1) % d) ((r + 1) % d) _ hr1 hj1_eq.symm
        have hSameVerts : surfTriVerts t' = surfTriVerts t_r := by
          rw [ht'_verts, ht_r_verts, h1, h2]
        exact ht'_ne (hMan.2.2.2.1 t' ht'_K t_r ht_r_K hSameVerts)
    have hOrbit : ∀ s : ℕ, P_ex ((i₀.val + s) % d) := by
      intro s
      induction s with
      | zero =>
        rw [Nat.add_zero, Nat.mod_eq_of_lt hr₀]
        exact hPr₀
      | succ s ih =>
        have hNext := hStep ((i₀.val + s) % d) (Nat.mod_lt _ hd_pos) ih
        have hIdx : ((i₀.val + s) % d + 1) % d = (i₀.val + (s + 1)) % d := by
          rw [mod_add_eq, Nat.add_assoc]
        rwa [hIdx] at hNext
    refine ⟨lk, hd3, hNodup, hLkVerts, hLkIff, ?_⟩
    intro i
    let s : ℕ := i.val + d - i₀.val
    have hIdx : (i₀.val + s) % d = i.val := by
      have hadd : i₀.val + s = i.val + d := by dsimp only [s]; omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hPi : P_ex i.val := by
      have h := hOrbit s
      rwa [hIdx] at h
    exact hPi i.isLt

  have hRotFull : ∀ {v : R3} {lk : List R3} (sh : ℕ),
      FullLinkCycle K v lk → sh < lk.length → FullLinkCycle K v (lk.rotate sh) := by
    intro v lk sh hFull hsh
    let d : ℕ := lk.length
    let L : List R3 := lk.rotate sh
    have hd3 : 3 ≤ d := hFull.1
    have hd_pos : 0 < d := by omega
    have hLenL : L.length = d := List.length_rotate lk sh
    have hPairEq : ∀ r : Fin L.length,
        ({v, L[r.val]'r.isLt,
          L[(r.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} : Set R3) =
        {v, lk[(r.val + sh) % d]'(Nat.mod_lt _ hd_pos),
          lk[((r.val + sh) % d + 1) % d]'(Nat.mod_lt _ hd_pos)} := by
      intro r
      have hr1_L : (r.val + 1) % L.length < L.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)
      have h1 : L[r.val]'r.isLt = lk[(r.val + sh) % d]'(Nat.mod_lt _ hd_pos) := by
        dsimp only [L]
        rw [List.getElem_rotate]
      have hmod1 : (r.val + 1) % L.length = (r.val + 1) % d :=
        congrArg ((r.val + 1) % ·) hLenL
      have hIdx2 : ((r.val + 1) % L.length + sh) % lk.length = ((r.val + sh) % d + 1) % d := by
        change ((r.val + 1) % L.length + sh) % d = ((r.val + sh) % d + 1) % d
        rw [hmod1, mod_add_eq (r.val + 1) sh d,
            show r.val + 1 + sh = r.val + sh + 1 by omega,
            ← mod_add_eq (r.val + sh) 1 d]
      have h2 : L[(r.val + 1) % L.length]'hr1_L =
          lk[((r.val + sh) % d + 1) % d]'(Nat.mod_lt _ hd_pos) := by
        dsimp only [L]
        rw [List.getElem_rotate]
        exact hGetCongr lk _ _ _ _ hIdx2
      rw [h1, h2]
    refine ⟨by rw [List.length_rotate]; exact hd3, List.nodup_rotate.mpr hFull.2.1, ?_, ?_, ?_⟩
    · intro u hu
      exact hFull.2.2.1 u (List.mem_rotate.mp hu)
    · intro t ht
      rw [hFull.2.2.2.1 t ht]
      constructor
      · rintro ⟨i, hi_verts⟩
        let r_val : ℕ := (i.val + d - sh) % d
        have hr_lt : r_val < L.length := by rw [hLenL]; exact Nat.mod_lt _ hd_pos
        refine ⟨⟨r_val, hr_lt⟩, ?_⟩
        rw [hPairEq ⟨r_val, hr_lt⟩]
        have hInv : (r_val + sh) % d = i.val := by
          dsimp only [r_val]
          rw [mod_add_eq, show i.val + d - sh + sh = i.val + d by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        have h1 : lk[(r_val + sh) % d]'(Nat.mod_lt _ hd_pos) = lk[i.val]'i.isLt :=
          hGetCongr lk _ _ _ _ hInv
        have h2 : lk[((r_val + sh) % d + 1) % d]'(Nat.mod_lt _ hd_pos) =
            lk[(i.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
          hGetCongr lk _ _ _ _ (by rw [hInv])
        rw [h1, h2, hi_verts]
      · rintro ⟨r, hr_verts⟩
        refine ⟨⟨(r.val + sh) % d, Nat.mod_lt _ hd_pos⟩, ?_⟩
        rw [hr_verts, hPairEq r]
    · intro r
      obtain ⟨t, ht_K, ht_verts⟩ := hFull.2.2.2.2 ⟨(r.val + sh) % d, Nat.mod_lt _ hd_pos⟩
      refine ⟨t, ht_K, ?_⟩
      rw [hPairEq r]
      exact ht_verts

  refine ⟨hConj1, ?_⟩
  intro v hv hMidLt4 hExLo hExHi
  obtain ⟨lk, hFullLk⟩ := hConj1 v hv
  let d : ℕ := lk.length
  have hd3 : 3 ≤ d := hFullLk.1
  have hd_pos : 0 < d := by omega

  have hDichot : ∀ {M : List R3}, FullLinkCycle K v M → ∀ u ∈ M, ¬ (u 2 < v 2) ↔ v 2 < u 2 := by
    intro M hM u hu
    obtain ⟨hu_fin, hu_ne⟩ := hM.2.2.1 u hu
    have hu_ne_z : u 2 ≠ v 2 := fun hzeq => hu_ne (hUniqueZ u hu_fin v hv hzeq)
    constructor
    · intro hnot
      exact lt_of_le_of_ne (not_lt.mp hnot) hu_ne_z.symm
    · intro hgt hlt
      linarith

  have hHasLo : ∃ r_lo : ℕ, ∃ hr_lo : r_lo < d, (lk[r_lo]'hr_lo) 2 < v 2 := by
    rcases hExLo with ⟨t₁, ht₁_K, hv_t₁, u₀, hu₀_t₁, hu₀_lt⟩
    obtain ⟨i₁, ht₁_verts⟩ := (hFullLk.2.2.2.1 t₁ ht₁_K).mp hv_t₁
    have hu₀_cases : u₀ = v ∨ u₀ = lk[i₁.val]'i₁.isLt ∨
        u₀ = lk[(i₁.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) := by
      simpa only [ht₁_verts, Set.mem_insert_iff, Set.mem_singleton_iff] using hu₀_t₁
    rcases hu₀_cases with rfl | rfl | rfl
    · linarith
    · exact ⟨i₁.val, i₁.isLt, hu₀_lt⟩
    · exact ⟨(i₁.val + 1) % d, Nat.mod_lt _ hd_pos, hu₀_lt⟩

  have hHasHi : ∃ r_hi : ℕ, ∃ hr_hi : r_hi < d, v 2 < (lk[r_hi]'hr_hi) 2 := by
    rcases hExHi with ⟨t₂, ht₂_K, hv_t₂, w₀, hw₀_t₂, hw₀_gt⟩
    obtain ⟨i₂, ht₂_verts⟩ := (hFullLk.2.2.2.1 t₂ ht₂_K).mp hv_t₂
    have hw₀_cases : w₀ = v ∨ w₀ = lk[i₂.val]'i₂.isLt ∨
        w₀ = lk[(i₂.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) := by
      simpa only [ht₂_verts, Set.mem_insert_iff, Set.mem_singleton_iff] using hw₀_t₂
    rcases hw₀_cases with rfl | rfl | rfl
    · linarith
    · exact ⟨i₂.val, i₂.isLt, hw₀_gt⟩
    · exact ⟨(i₂.val + 1) % d, Nat.mod_lt _ hd_pos, hw₀_gt⟩

  obtain ⟨r_lo, hr_lo, hr_lo_lt⟩ := hHasLo
  obtain ⟨r_hi, hr_hi, hr_hi_gt⟩ := hHasHi

  have hExTrans : ∃ i₀ : ℕ, ∃ hi₀ : i₀ < d,
      v 2 < (lk[i₀]'hi₀) 2 ∧ (lk[(i₀ + 1) % d]'(Nat.mod_lt _ hd_pos)) 2 < v 2 := by
    by_contra hNoTrans
    have hPropUp : ∀ i : ℕ, ∀ hi : i < d,
        v 2 < (lk[i]'hi) 2 → v 2 < (lk[(i + 1) % d]'(Nat.mod_lt _ hd_pos)) 2 := by
      intro i hi hi_up
      have hnot_dn : ¬ ((lk[(i + 1) % d]'(Nat.mod_lt _ hd_pos)) 2 < v 2) :=
        fun hi_dn => hNoTrans ⟨i, hi, hi_up, hi_dn⟩
      exact (hDichot hFullLk _ (List.getElem_mem _)).mp hnot_dn
    have hAllUp : ∀ s : ℕ, v 2 < (lk[(r_hi + s) % d]'(Nat.mod_lt _ hd_pos)) 2 := by
      intro s
      induction s with
      | zero =>
        have hEq : lk[(r_hi + 0) % d]'(Nat.mod_lt _ hd_pos) = lk[r_hi]'hr_hi :=
          hGetCongr lk _ _ _ _ (by rw [Nat.add_zero, Nat.mod_eq_of_lt hr_hi])
        rw [hEq]
        exact hr_hi_gt
      | succ s ih =>
        have hNext := hPropUp ((r_hi + s) % d) (Nat.mod_lt _ hd_pos) ih
        have hEq : lk[((r_hi + s) % d + 1) % d]'(Nat.mod_lt _ hd_pos) =
            lk[(r_hi + (s + 1)) % d]'(Nat.mod_lt _ hd_pos) :=
          hGetCongr lk _ _ _ _ (by rw [mod_add_eq, Nat.add_assoc])
        rwa [hEq] at hNext
    let s₀ : ℕ := r_lo + d - r_hi
    have hAtLo := hAllUp s₀
    have hEqLo : lk[(r_hi + s₀) % d]'(Nat.mod_lt _ hd_pos) = lk[r_lo]'hr_lo := by
      refine hGetCongr lk _ _ _ _ ?_
      have hadd : r_hi + s₀ = r_lo + d := by dsimp only [s₀]; omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lo]
    rw [hEqLo] at hAtLo
    linarith

  obtain ⟨i₀, hi₀, hi₀_up, hi₀_dn⟩ := hExTrans
  let sh : ℕ := (i₀ + 1) % d
  have hsh : sh < d := Nat.mod_lt _ hd_pos
  let L : List R3 := lk.rotate sh
  have hFullL : FullLinkCycle K v L := hRotFull sh hFullLk hsh
  have hLenL : L.length = d := List.length_rotate lk sh
  have hn3 : 3 ≤ L.length := hFullL.1
  have hn_pos : 0 < L.length := by omega
  have hLastLt : L.length - 1 < L.length := by omega

  have hL0 : (L[0]'hn_pos) 2 < v 2 := by
    have hEq : L[0]'hn_pos = lk[sh]'hsh := by
      dsimp only [L]
      rw [List.getElem_rotate]
      exact hGetCongr lk _ _ _ _ (by rw [Nat.zero_add, Nat.mod_eq_of_lt hsh])
    rw [hEq]
    exact hi₀_dn

  have hLast : v 2 < (L[L.length - 1]'hLastLt) 2 := by
    have hEq : L[L.length - 1]'hLastLt = lk[i₀]'hi₀ := by
      dsimp only [L]
      rw [List.getElem_rotate]
      refine hGetCongr lk _ _ _ _ ?_
      change ((L.length - 1 + sh) % d) = i₀
      rw [hLenL, Nat.add_comm (d - 1) sh]
      dsimp only [sh]
      rw [mod_add_eq (i₀ + 1) (d - 1) d,
          show i₀ + 1 + (d - 1) = i₀ + d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi₀]
    rw [hEq]
    exact hi₀_up

  let tL : Fin L.length → R3 × R3 × R3 := fun r => Classical.choose (hFullL.2.2.2.2 r)
  have htL_K : ∀ r : Fin L.length, tL r ∈ K :=
    fun r => (Classical.choose_spec (hFullL.2.2.2.2 r)).1
  have htL_verts : ∀ r : Fin L.length,
      surfTriVerts (tL r) =
        {v, L[r.val]'r.isLt,
         L[(r.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} :=
    fun r => (Classical.choose_spec (hFullL.2.2.2.2 r)).2

  have htL_inj : Function.Injective tL := by
    intro r₁ r₂ hEqT
    have hSetEq :
        ({v, L[r₁.val]'r₁.isLt,
          L[(r₁.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₁.isLt))} : Set R3) =
        {v, L[r₂.val]'r₂.isLt,
          L[(r₂.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₂.isLt))} := by
      rw [← htL_verts r₁, ← htL_verts r₂, hEqT]
    have hMem1 : L[r₁.val]'r₁.isLt ∈
        ({v, L[r₂.val]'r₂.isLt,
          L[(r₂.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₂.isLt))} : Set R3) := by
      rw [← hSetEq]; exact Or.inr (Or.inl rfl)
    have hMem2 : L[(r₁.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₁.isLt)) ∈
        ({v, L[r₂.val]'r₂.isLt,
          L[(r₂.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₂.isLt))} : Set R3) := by
      rw [← hSetEq]; exact Or.inr (Or.inr rfl)
    have hNeV1 : L[r₁.val]'r₁.isLt ≠ v :=
      (hFullL.2.2.1 _ (List.getElem_mem _)).2
    have hNeV2 : L[(r₁.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₁.isLt)) ≠ v :=
      (hFullL.2.2.1 _ (List.getElem_mem _)).2
    have hCases1 : r₁.val = r₂.val ∨ r₁.val = (r₂.val + 1) % L.length := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hMem1
      rcases hMem1 with h_v | h_eq | h_next
      · exact absurd h_v hNeV1
      · exact Or.inl ((List.Nodup.getElem_inj_iff hFullL.2.1).mp h_eq)
      · exact Or.inr ((List.Nodup.getElem_inj_iff hFullL.2.1).mp h_next)
    have hCases2 : (r₁.val + 1) % L.length = r₂.val ∨
        (r₁.val + 1) % L.length = (r₂.val + 1) % L.length := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hMem2
      rcases hMem2 with h_v | h_eq | h_next
      · exact absurd h_v hNeV2
      · exact Or.inl ((List.Nodup.getElem_inj_iff hFullL.2.1).mp h_eq)
      · exact Or.inr ((List.Nodup.getElem_inj_iff hFullL.2.1).mp h_next)
    rcases hCases1 with heq | h12
    · exact Fin.ext heq
    · rcases hCases2 with h21 | heq1
      · exact False.elim (no_two_cycle_mod hn3 r₁.isLt r₂.isLt h12 h21)
      · exact Fin.ext (succ_mod_inj r₁.isLt r₂.isLt heq1)

  let midPred : (R3 × R3 × R3) → Bool := fun t =>
    @decide (v ∈ surfTriVertList t ∧
      (∃ u ∈ surfTriVertList t, inner ℝ e₂ u < inner ℝ e₂ v) ∧
      (∃ w ∈ surfTriVertList t, inner ℝ e₂ v < inner ℝ e₂ w))
      (Classical.propDecidable _)
  let L_mid : List (R3 × R3 × R3) := K.filter midPred
  have hMidLen : L_mid.length < 4 := hMidLt4

  have htL_mid : ∀ r : Fin L.length,
      (((L[r.val]'r.isLt) 2 < v 2 ∧
          v 2 < (L[(r.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) 2) ∨
       (v 2 < (L[r.val]'r.isLt) 2 ∧
          (L[(r.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) 2 < v 2)) →
      tL r ∈ L_mid := by
    intro r hFlip
    dsimp only [L_mid, midPred]
    rw [List.mem_filter]
    refine ⟨htL_K r, ?_⟩
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
    have hv_in : v ∈ surfTriVertList (tL r) := by
      rw [hVertListIff, htL_verts r]; exact Or.inl rfl
    have h0_in : L[r.val]'r.isLt ∈ surfTriVertList (tL r) := by
      rw [hVertListIff, htL_verts r]; exact Or.inr (Or.inl rfl)
    have h1_in : L[(r.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) ∈
        surfTriVertList (tL r) := by
      rw [hVertListIff, htL_verts r]; exact Or.inr (Or.inr rfl)
    refine ⟨hv_in, ?_⟩
    rcases hFlip with ⟨h_dn, h_up⟩ | ⟨h_up, h_dn⟩
    · exact ⟨⟨L[r.val]'r.isLt, h0_in, by rw [hInnerE2, hInnerE2]; exact h_dn⟩,
             ⟨L[(r.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)), h1_in,
              by rw [hInnerE2, hInnerE2]; exact h_up⟩⟩
    · exact ⟨⟨L[(r.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)), h1_in,
              by rw [hInnerE2, hInnerE2]; exact h_dn⟩,
             ⟨L[r.val]'r.isLt, h0_in, by rw [hInnerE2, hInnerE2]; exact h_up⟩⟩

  have hEx1 : ∃ k : ℕ, ∃ hk : k < L.length, v 2 < (L[k]'hk) 2 :=
    ⟨L.length - 1, hLastLt, hLast⟩
  let a : ℕ := Nat.find hEx1
  obtain ⟨ha_lt, ha_up⟩ := Nat.find_spec hEx1
  have ha_ge1 : 1 ≤ a := by
    by_contra hlt1
    have ha0 : a = 0 := by omega
    have hEq : L[a]'ha_lt = L[0]'hn_pos := hGetCongr L a 0 ha_lt hn_pos ha0
    rw [hEq] at ha_up
    linarith
  have hBelowA : ∀ k : ℕ, k < a → ∀ hk : k < L.length, (L[k]'hk) 2 < v 2 := by
    intro k hk_a hk
    have hnot : ¬ (v 2 < (L[k]'hk) 2) := fun hgt => Nat.find_min hEx1 hk_a ⟨hk, hgt⟩
    by_contra hnot_lt
    exact hnot ((hDichot hFullL _ (List.getElem_mem hk)).mp hnot_lt)

  have hPureUp : ∀ m : ℕ, a ≤ m → ∀ hm : m < L.length, v 2 < (L[m]'hm) 2 := by
    intro m ham hm
    by_contra hnot_up
    have hm_dn : (L[m]'hm) 2 < v 2 := by
      by_contra hnot_dn
      exact hnot_up ((hDichot hFullL _ (List.getElem_mem hm)).mp hnot_dn)
    have hEx2 : ∃ s₁ : ℕ, ∃ hs₁ : s₁ < L.length, a ≤ s₁ ∧ (L[s₁]'hs₁) 2 < v 2 :=
      ⟨m, hm, ham, hm_dn⟩
    let s₁ : ℕ := Nat.find hEx2
    obtain ⟨hs₁_lt, ha_le_s₁, hs₁_dn⟩ := Nat.find_spec hEx2
    have ha_lt_s₁ : a < s₁ := by
      rcases Nat.eq_or_lt_of_le ha_le_s₁ with heq | hlt
      · exfalso
        have hEq : L[s₁]'hs₁_lt = L[a]'ha_lt := hGetCongr L s₁ a hs₁_lt ha_lt heq.symm
        rw [hEq] at hs₁_dn
        linarith
      · exact hlt
    have hs₁_lt_last : s₁ < L.length - 1 := by
      by_contra hge
      have heq : s₁ = L.length - 1 := by omega
      have hEq : L[s₁]'hs₁_lt = L[L.length - 1]'hLastLt :=
        hGetCongr L s₁ (L.length - 1) hs₁_lt hLastLt heq
      rw [hEq] at hs₁_dn
      linarith
    have hs₁m1_lt : s₁ - 1 < L.length := by omega
    have hs₁m1_up : v 2 < (L[s₁ - 1]'hs₁m1_lt) 2 := by
      have hmin := Nat.find_min hEx2 (show s₁ - 1 < s₁ by omega)
      have hnot_dn : ¬ ((L[s₁ - 1]'hs₁m1_lt) 2 < v 2) :=
        fun hdn => hmin ⟨hs₁m1_lt, by omega, hdn⟩
      exact (hDichot hFullL _ (List.getElem_mem hs₁m1_lt)).mp hnot_dn

    have hEx3 : ∃ s₂ : ℕ, ∃ hs₂ : s₂ < L.length, s₁ ≤ s₂ ∧ v 2 < (L[s₂]'hs₂) 2 :=
      ⟨L.length - 1, hLastLt, by omega, hLast⟩
    let s₂ : ℕ := Nat.find hEx3
    obtain ⟨hs₂_lt, hs₁_le_s₂, hs₂_up⟩ := Nat.find_spec hEx3
    have hs₁_lt_s₂ : s₁ < s₂ := by
      rcases Nat.eq_or_lt_of_le hs₁_le_s₂ with heq | hlt
      · exfalso
        have hEq : L[s₂]'hs₂_lt = L[s₁]'hs₁_lt := hGetCongr L s₂ s₁ hs₂_lt hs₁_lt heq.symm
        rw [hEq] at hs₂_up
        linarith
      · exact hlt
    have hs₂m1_lt : s₂ - 1 < L.length := by omega
    have hs₂m1_dn : (L[s₂ - 1]'hs₂m1_lt) 2 < v 2 := by
      have hmin := Nat.find_min hEx3 (show s₂ - 1 < s₂ by omega)
      have hnot_up' : ¬ (v 2 < (L[s₂ - 1]'hs₂m1_lt) 2) :=
        fun hup => hmin ⟨hs₂m1_lt, by omega, hup⟩
      by_contra hnot_dn
      exact hnot_up' ((hDichot hFullL _ (List.getElem_mem hs₂m1_lt)).mp hnot_dn)

    let r₁ : Fin L.length := ⟨a - 1, by omega⟩
    let r₂ : Fin L.length := ⟨s₁ - 1, by omega⟩
    let r₃ : Fin L.length := ⟨s₂ - 1, by omega⟩
    let r₄ : Fin L.length := ⟨L.length - 1, hLastLt⟩

    have hr1_mid : tL r₁ ∈ L_mid := by
      apply htL_mid r₁
      left
      refine ⟨hBelowA (a - 1) (by omega) _, ?_⟩
      have hEq : L[(r₁.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₁.isLt)) =
          L[a]'ha_lt := by
        refine hGetCongr L _ _ _ _ ?_
        dsimp only [r₁]
        rw [show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt ha_lt]
      rw [hEq]
      exact ha_up

    have hr2_mid : tL r₂ ∈ L_mid := by
      apply htL_mid r₂
      right
      refine ⟨hs₁m1_up, ?_⟩
      have hEq : L[(r₂.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₂.isLt)) =
          L[s₁]'hs₁_lt := by
        refine hGetCongr L _ _ _ _ ?_
        dsimp only [r₂]
        rw [show s₁ - 1 + 1 = s₁ by omega, Nat.mod_eq_of_lt hs₁_lt]
      rw [hEq]
      exact hs₁_dn

    have hr3_mid : tL r₃ ∈ L_mid := by
      apply htL_mid r₃
      left
      refine ⟨hs₂m1_dn, ?_⟩
      have hEq : L[(r₃.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₃.isLt)) =
          L[s₂]'hs₂_lt := by
        refine hGetCongr L _ _ _ _ ?_
        dsimp only [r₃]
        rw [show s₂ - 1 + 1 = s₂ by omega, Nat.mod_eq_of_lt hs₂_lt]
      rw [hEq]
      exact hs₂_up

    have hr4_mid : tL r₄ ∈ L_mid := by
      apply htL_mid r₄
      right
      refine ⟨hLast, ?_⟩
      have hEq : L[(r₄.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₄.isLt)) =
          L[0]'hn_pos := by
        refine hGetCongr L _ _ _ _ ?_
        dsimp only [r₄]
        rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
      rw [hEq]
      exact hL0

    have hr12 : r₁ ≠ r₂ := by intro h; have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega
    have hr13 : r₁ ≠ r₃ := by intro h; have := congrArg Fin.val h; dsimp [r₁, r₃] at this; omega
    have hr14 : r₁ ≠ r₄ := by intro h; have := congrArg Fin.val h; dsimp [r₁, r₄] at this; omega
    have hr23 : r₂ ≠ r₃ := by intro h; have := congrArg Fin.val h; dsimp [r₂, r₃] at this; omega
    have hr24 : r₂ ≠ r₄ := by intro h; have := congrArg Fin.val h; dsimp [r₂, r₄] at this; omega
    have hr34 : r₃ ≠ r₄ := by intro h; have := congrArg Fin.val h; dsimp [r₃, r₄] at this; omega

    let fourTris : List (R3 × R3 × R3) := [tL r₁, tL r₂, tL r₃, tL r₄]
    have hFourNodup : fourTris.Nodup := by
      dsimp only [fourTris]
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ?_, ?_, List.nodup_nil⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => hr12 (htL_inj h), fun h => hr13 (htL_inj h), fun h => hr14 (htL_inj h)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => hr23 (htL_inj h), fun h => hr24 (htL_inj h)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact fun h => hr34 (htL_inj h)
      · exact List.not_mem_nil
    have hFourSub : fourTris ⊆ L_mid := by
      intro t ht
      simp only [fourTris, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact hr1_mid
      · exact hr2_mid
      · exact hr3_mid
      · exact hr4_mid
    have h4le : 4 ≤ L_mid.length := (hFourNodup.subperm hFourSub).length_le
    omega

  let down_u : List R3 := L.take a
  let up_w : List R3 := (L.drop a).reverse
  refine ⟨down_u, up_w, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [down_u]
    rw [List.length_take]
    omega
  · dsimp only [up_w]
    rw [List.length_reverse, List.length_drop]
    omega
  · intro u hu
    dsimp only [down_u] at hu
    rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
    have hk_a : k < a := by rw [List.length_take] at hk; omega
    have hk_L : k < L.length := Nat.lt_trans hk_a ha_lt
    rw [List.getElem_take]
    exact ⟨(hFullL.2.2.1 _ (List.getElem_mem hk_L)).1, hBelowA k hk_a hk_L⟩
  · intro w hw
    dsimp only [up_w] at hw
    have hw_drop : w ∈ L.drop a := List.mem_reverse.mp hw
    rcases List.mem_iff_getElem.mp hw_drop with ⟨k, hk, rfl⟩
    have hak_L : a + k < L.length := by rw [List.length_drop] at hk; omega
    rw [List.getElem_drop]
    exact ⟨(hFullL.2.2.1 _ (List.getElem_mem hak_L)).1, hPureUp (a + k) (by omega) hak_L⟩
  · dsimp only [down_u, up_w]
    rw [List.reverse_reverse, List.take_append_drop]
    exact hFullL


theorem partial_reeb_tube_base_cap_and_strad_cycle (K : List (R3 × R3 × R3))
    (hConf : IsConformingTriList K)
    (hMan : PolySphereManifoldSpec K) :
    (∀ (v₀ : R3) (z₁ : ℝ) (lk₀ : List R3),
      v₀ ∈ surfVertFinset K →
      v₀ 2 < z₁ →
      (∀ u ∈ surfVertFinset K, u = v₀ ∨ z₁ ≤ u 2) →
      FullLinkCycle K v₀ lk₀ →
      let C₀ := lk₀.map (fun u => (v₀, u))
      (∀ e ∈ C₀, e.1 = v₀) ∧ PartialReebTubeAt K (v₀ 2) z₁ [] C₀) ∧
    (∀ (z_lo z_hi : ℝ) (T : List (R3 × R3 × R3)) (C : List (R3 × R3))
        (v : R3) (lk : List R3),
      PartialReebTubeAt K z_lo z_hi T C →
      v ∈ surfVertFinset K →
      v 2 = z_hi →
      (∃ e ∈ C, e.2 = v) →
      FullLinkCycle K v lk →
      (∀ u ∈ lk, u 2 ≤ z_lo) →
      (∀ e ∈ C, e.2 = v) ∧ (∀ t ∈ K, InTubeVisited K T C t)) ∧
    (∀ (z_lo z_hi : ℝ) (T : List (R3 × R3 × R3)) (C : List (R3 × R3)),
      PartialReebTubeAt K z_lo z_hi T C →
      (∀ t ∈ K, ∀ v ∈ surfTriVerts t, v 2 ≤ z_lo ∨ z_hi ≤ v 2) →
      (∀ t ∈ K, (∃ u ∈ surfTriVerts t, u 2 ≤ z_lo) → InTubeVisited K T C t) →
      StradEdgeCycleAt K z_lo z_hi C) :=
by
  classical
  have hMemFinset : ∀ v : R3, v ∈ surfVertFinset K ↔ v ∈ K.flatMap surfTriVertList := by
    intro v
    dsimp only [surfVertFinset]
    exact @List.mem_toFinset R3 (Classical.decEq R3) (K.flatMap surfTriVertList) v
  have hTriVertInFinset : ∀ t ∈ K, ∀ v ∈ surfTriVerts t, v ∈ surfVertFinset K := by
    intro t ht v hv
    rw [hMemFinset]
    have hv_list : v ∈ surfTriVertList t := by
      simpa [surfTriVerts, surfTriVertList] using hv
    exact List.mem_flatMap.mpr ⟨t, ht, hv_list⟩
  have hTriSetUnion : ∀ v₀ a b : R3,
      ({v₀, a, b} : Set R3) = ({v₀, a} : Set R3) ∪ {v₀, b} := by
    intro v₀ a b
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
  have hGetEq : ∀ {α : Type _} (L : List α) (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    intro α L i j hi hj hij
    subst hij
    rfl
  have hListMemIdx : ∀ {α : Type _} (L : List α) (x : α), x ∈ L →
      ∃ (j : ℕ) (hj : j < L.length), L[j]'hj = x := by
    intro α L
    induction L with
    | nil =>
      intro x hx
      cases hx
    | cons a as ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := ih x hmem
        exact ⟨j + 1, Nat.succ_lt_succ hj, rfl⟩
  have hModStep : ∀ a s d : ℕ, ((a + s) % d + 1) % d = (a + (s + 1)) % d := by
    intro a s d
    rw [Nat.mod_add_mod, Nat.add_assoc]
  have hModReach : ∀ a j d : ℕ, a < d → j < d → (a + (j + d - a)) % d = j := by
    intro a j d ha hj
    have hsum : a + (j + d - a) = j + d := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hSuccModInj : ∀ i j M : ℕ, i < M → j < M → (i + 1) % M = (j + 1) % M → i = j := by
    intro i j M hi hj hmod
    by_cases hi1 : i + 1 = M <;> by_cases hj1 : j + 1 = M
    · omega
    · have hj_lt : j + 1 < M := by omega
      rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt hj_lt] at hmod
      omega
    · have hi_lt : i + 1 < M := by omega
      rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt hi_lt] at hmod
      omega
    · have hi_lt : i + 1 < M := by omega
      have hj_lt : j + 1 < M := by omega
      rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hmod
      omega
  have hClosedHull : ∀ t : R3 × R3 × R3, IsClosed (surfTriHull t) := by
    intro t
    have hFin : (surfTriVerts t).Finite :=
      ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
    exact (hFin.isCompact_convexHull ℝ).isClosed
  have hClosedCarrier : ∀ L : List (R3 × R3 × R3), IsClosed (surfCarrier L) := by
    intro L
    induction L with
    | nil =>
      have hEq : surfCarrier [] = ∅ := by
        ext x
        simp [surfCarrier]
      rw [hEq]
      exact isClosed_empty
    | cons a as ih =>
      have hEq : surfCarrier (a :: as) = surfTriHull a ∪ surfCarrier as := by
        ext x
        simp [surfCarrier]
      rw [hEq]
      exact (hClosedHull a).union ih
  have hStarExhaust : ∀ (Q : (R3 × R3 × R3) → Prop),
      (∃ t₀ ∈ K, Q t₀) →
      (∀ t₁ ∈ K, Q t₁ → ∀ w ∈ surfTriVerts t₁, ∀ t₂ ∈ K, w ∈ surfTriVerts t₂ → Q t₂) →
      ∀ t ∈ K, Q t := by
    intro Q ⟨t₀, ht₀K, hQt₀⟩ hStar t_bad ht_bad
    by_contra hnQ_bad
    let K₁ : List (R3 × R3 × R3) := K.filter (fun t => decide (Q t))
    let K₂ : List (R3 × R3 × R3) := K.filter (fun t => !decide (Q t))
    have hCov : surfCarrier K ⊆ surfCarrier K₁ ∪ surfCarrier K₂ := by
      intro y hy
      simp only [surfCarrier, Set.mem_iUnion] at hy
      rcases hy with ⟨t, htK, hyt⟩
      by_cases hQt : Q t
      · left
        have ht₁ : t ∈ K₁ := by
          dsimp only [K₁]
          rw [List.mem_filter]
          exact ⟨htK, by simp [hQt]⟩
        exact Set.mem_biUnion ht₁ hyt
      · right
        have ht₂ : t ∈ K₂ := by
          dsimp only [K₂]
          rw [List.mem_filter]
          exact ⟨htK, by simp [hQt]⟩
        exact Set.mem_biUnion ht₂ hyt
    have ht₀_hull : t₀.1 ∈ surfTriHull t₀ :=
      subset_convexHull ℝ (surfTriVerts t₀) (by simp [surfTriVerts])
    have ht₀_K₁ : t₀ ∈ K₁ := by
      dsimp only [K₁]
      rw [List.mem_filter]
      exact ⟨ht₀K, by simp [hQt₀]⟩
    have hNe₁ : (surfCarrier K ∩ surfCarrier K₁).Nonempty :=
      ⟨t₀.1, Set.mem_biUnion ht₀K ht₀_hull, Set.mem_biUnion ht₀_K₁ ht₀_hull⟩
    have ht_bad_hull : t_bad.1 ∈ surfTriHull t_bad :=
      subset_convexHull ℝ (surfTriVerts t_bad) (by simp [surfTriVerts])
    have ht_bad_K₂ : t_bad ∈ K₂ := by
      dsimp only [K₂]
      rw [List.mem_filter]
      exact ⟨ht_bad, by simp [hnQ_bad]⟩
    have hNe₂ : (surfCarrier K ∩ surfCarrier K₂).Nonempty :=
      ⟨t_bad.1, Set.mem_biUnion ht_bad ht_bad_hull, Set.mem_biUnion ht_bad_K₂ ht_bad_hull⟩
    obtain ⟨y, _, hy₁, hy₂⟩ :=
      isPreconnected_closed_iff.mp hMan.1 (surfCarrier K₁) (surfCarrier K₂)
        (hClosedCarrier K₁) (hClosedCarrier K₂) hCov hNe₁ hNe₂
    simp only [surfCarrier, Set.mem_iUnion] at hy₁ hy₂
    rcases hy₁ with ⟨t₁, ht₁_K₁, hy_t₁⟩
    rcases hy₂ with ⟨t₂, ht₂_K₂, hy_t₂⟩
    have ht₁_mem := List.mem_filter.mp ht₁_K₁
    have ht₂_mem := List.mem_filter.mp ht₂_K₂
    have ht₁K : t₁ ∈ K := ht₁_mem.1
    have hQt₁ : Q t₁ := by
      by_contra hnQt₁
      have hb := ht₁_mem.2
      simp [hnQt₁] at hb
    have ht₂K : t₂ ∈ K := ht₂_mem.1
    have hnQt₂ : ¬ Q t₂ := by
      intro hQt₂
      have hb := ht₂_mem.2
      simp [hQt₂] at hb
    have hy_inter : y ∈ surfTriHull t₁ ∩ surfTriHull t₂ := ⟨hy_t₁, hy_t₂⟩
    rw [hConf.2.2.2 t₁ ht₁K t₂ ht₂K] at hy_inter
    have hVertsNe : (surfTriVerts t₁ ∩ surfTriVerts t₂).Nonempty := by
      by_contra hEmpty
      rw [Set.not_nonempty_iff_eq_empty.mp hEmpty, convexHull_empty] at hy_inter
      exact hy_inter
    rcases hVertsNe with ⟨w, hw₁, hw₂⟩
    exact hnQt₂ (hStar t₁ ht₁K hQt₁ w hw₁ t₂ ht₂K hw₂)
  refine ⟨?_, ?_, ?_⟩
  · intro v₀ z₁ lk₀ hv₀ hz₁ hMin hLk₀
    dsimp only
    let C₀ : List (R3 × R3) := lk₀.map (fun u => (v₀, u))
    have hlen : C₀.length = lk₀.length := List.length_map _
    refine ⟨?_, ?_⟩
    · intro e he
      rcases List.mem_map.mp he with ⟨u, _, rfl⟩
      rfl
    · refine ⟨hz₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlen]
        exact hLk₀.1
      · exact List.Nodup.map (fun u₁ u₂ h => (Prod.mk.inj h).2) hLk₀.2.1
      · intro e he
        rcases List.mem_map.mp he with ⟨u, hu_lk, rfl⟩
        obtain ⟨hu_fin, hu_ne⟩ := hLk₀.2.2.1 u hu_lk
        rcases hMin u hu_fin with hu_eq | hu_ge
        · exact absurd hu_eq hu_ne
        · exact ⟨hv₀, hu_fin, le_rfl, hu_ge⟩
      · intro i
        dsimp only
        have hi' : i.val < lk₀.length := by simpa using i.isLt
        have hn_c : (i.val + 1) % C₀.length < C₀.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt (by simpa [C₀] using i.isLt))
        have hn_lk : (i.val + 1) % lk₀.length < lk₀.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt hi')
        have he₀ : C₀[i.val]'(by simpa [C₀] using i.isLt) = (v₀, lk₀[i.val]'hi') := by
          simp [C₀]
        let j1 : ℕ := (i.val + 1) % C₀.length
        have hj1_lk : j1 < lk₀.length := by
          dsimp only [j1]
          rw [congrArg ((i.val + 1) % ·) hlen]
          exact hn_lk
        have he₁_raw : C₀[j1]'hn_c = (v₀, lk₀[j1]'hj1_lk) := by simp [C₀]
        have hlk_eq : lk₀[j1]'hj1_lk = lk₀[(i.val + 1) % lk₀.length]'hn_lk :=
          hGetEq lk₀ j1 ((i.val + 1) % lk₀.length) hj1_lk hn_lk
            (congrArg ((i.val + 1) % ·) hlen)
        have he₁ : C₀[(i.val + 1) % C₀.length]'hn_c =
            (v₀, lk₀[(i.val + 1) % lk₀.length]'hn_lk) :=
          he₁_raw.trans (congrArg (Prod.mk v₀) hlk_eq)
        change ((C₀[i.val]'(by simpa [C₀] using i.isLt)).1 =
            (C₀[(i.val + 1) % C₀.length]'hn_c).1 ∨
            (C₀[i.val]'(by simpa [C₀] using i.isLt)).2 =
            (C₀[(i.val + 1) % C₀.length]'hn_c).2) ∧
          ∃ t ∈ K, surfTriVerts t =
            ({(C₀[i.val]'(by simpa [C₀] using i.isLt)).1,
              (C₀[i.val]'(by simpa [C₀] using i.isLt)).2} : Set R3) ∪
            {(C₀[(i.val + 1) % C₀.length]'hn_c).1,
              (C₀[(i.val + 1) % C₀.length]'hn_c).2}
        rw [he₀, he₁]
        refine ⟨Or.inl rfl, ?_⟩
        obtain ⟨t, htK, ht_verts⟩ := hLk₀.2.2.2.2 ⟨i.val, hi'⟩
        refine ⟨t, htK, ?_⟩
        rw [ht_verts]
        exact hTriSetUnion v₀ _ _
      · intro t ht
        cases ht
      · rintro t₀ (ht₀_nil | ⟨ht₀K, _⟩) w hw_t₀ hw_le t htK hw_t
        · cases ht₀_nil
        · have hw_fin : w ∈ surfVertFinset K := hTriVertInFinset t₀ ht₀K w hw_t₀
          rcases hMin w hw_fin with hw_eq | hw_ge
          · rw [hw_eq] at hw_t
            obtain ⟨j, ht_verts⟩ := (hLk₀.2.2.2.1 t htK).mp hw_t
            let jc : Fin C₀.length := ⟨j.val, by rw [hlen]; exact j.isLt⟩
            have hn_c : (jc.val + 1) % C₀.length < C₀.length :=
              Nat.mod_lt _ (Nat.zero_lt_of_lt jc.isLt)
            have hn_lk : (j.val + 1) % lk₀.length < lk₀.length :=
              Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)
            have he₀ : C₀[jc.val]'jc.isLt = (v₀, lk₀[j.val]'j.isLt) := by simp [C₀, jc]
            let j1 : ℕ := (jc.val + 1) % C₀.length
            have hj1_lk : j1 < lk₀.length := by
              dsimp only [j1, jc]
              rw [congrArg ((j.val + 1) % ·) hlen]
              exact hn_lk
            have he₁_raw : C₀[j1]'hn_c = (v₀, lk₀[j1]'hj1_lk) := by simp [C₀]
            have hlk_eq : lk₀[j1]'hj1_lk = lk₀[(j.val + 1) % lk₀.length]'hn_lk :=
              hGetEq lk₀ j1 ((j.val + 1) % lk₀.length) hj1_lk hn_lk
                (congrArg ((j.val + 1) % ·) hlen)
            have he₁ : C₀[(jc.val + 1) % C₀.length]'hn_c =
                (v₀, lk₀[(j.val + 1) % lk₀.length]'hn_lk) :=
              he₁_raw.trans (congrArg (Prod.mk v₀) hlk_eq)
            right
            refine ⟨htK, jc, ?_⟩
            change surfTriVerts t =
              ({(C₀[jc.val]'jc.isLt).1, (C₀[jc.val]'jc.isLt).2} : Set R3) ∪
              {(C₀[(jc.val + 1) % C₀.length]'hn_c).1,
                (C₀[(jc.val + 1) % C₀.length]'hn_c).2}
            rw [ht_verts, he₀, he₁]
            exact hTriSetUnion v₀ _ _
          · linarith
  · intro z_lo z_hi T C v lk hTube _hv _hv_z hHit hLk hLkLo
    let M : ℕ := C.length
    have hM_ge3 : 3 ≤ M := hTube.2.1
    have hM_pos : 0 < M := by omega
    let d : ℕ := lk.length
    have hd_ge3 : 3 ≤ d := hLk.1
    have hd_pos : 0 < d := by omega
    have hz_lt : z_lo < z_hi := hTube.1
    have hAllC : ∀ e ∈ C, e.2 = v := by
      rcases hHit with ⟨e_hit, he_hit_mem, he_hit_v⟩
      obtain ⟨i_star, hi_star, rfl⟩ := hListMemIdx C e_hit he_hit_mem
      have hi_star_M : i_star < M := hi_star
      have hStepC : ∀ (i : ℕ) (hi : i < M),
          (C[i]'hi).2 = v → (C[(i + 1) % M]'(Nat.mod_lt _ hM_pos)).2 = v := by
        intro i hi hi_v
        let e₀ := C[i]'hi
        let e₁ := C[(i + 1) % M]'(Nat.mod_lt _ hM_pos)
        obtain ⟨t_i, ht_i_K, ht_i_verts⟩ := (hTube.2.2.2.2.1 ⟨i, hi⟩).2
        have hv_in_ti : v ∈ surfTriVerts t_i := by
          rw [ht_i_verts]
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact Or.inl (Or.inr hi_v.symm)
        obtain ⟨r, ht_i_lk⟩ := (hLk.2.2.2.1 t_i ht_i_K).mp hv_in_ti
        have he₁_in_ti : e₁.2 ∈ surfTriVerts t_i := by
          rw [ht_i_verts]
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact Or.inr (Or.inr rfl)
        rw [ht_i_lk] at he₁_in_ti
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁_in_ti
        have he₁_hi : z_hi ≤ e₁.2 2 := (hTube.2.2.2.1 e₁ (List.getElem_mem _)).2.2.2
        rcases he₁_in_ti with h_eq | h_eq | h_eq
        · exact h_eq
        · exfalso
          have hlo : (lk[r.val]'r.isLt) 2 ≤ z_lo := hLkLo _ (List.getElem_mem r.isLt)
          rw [← h_eq] at hlo
          linarith
        · exfalso
          have hlo : (lk[(r.val + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) 2 ≤ z_lo :=
            hLkLo _ (List.getElem_mem _)
          rw [← h_eq] at hlo
          linarith
      have hCycC : ∀ s : ℕ, (C[(i_star + s) % M]'(Nat.mod_lt _ hM_pos)).2 = v := by
        intro s
        induction s with
        | zero =>
          have h0 : C[(i_star + 0) % M]'(Nat.mod_lt _ hM_pos) = C[i_star]'hi_star :=
            hGetEq C _ _ _ _ (by simp [Nat.mod_eq_of_lt hi_star_M])
          rw [h0]
          exact he_hit_v
        | succ s ih =>
          have hnext := hStepC ((i_star + s) % M) (Nat.mod_lt _ hM_pos) ih
          have h1 : C[(i_star + (s + 1)) % M]'(Nat.mod_lt _ hM_pos) =
              C[((i_star + s) % M + 1) % M]'(Nat.mod_lt _ hM_pos) :=
            hGetEq C _ _ _ _ (hModStep i_star s M).symm
          rw [h1]
          exact hnext
      intro e he
      obtain ⟨j, hj, rfl⟩ := hListMemIdx C e he
      have hj_eq : C[j]'hj = C[(i_star + (j + M - i_star)) % M]'(Nat.mod_lt _ hM_pos) :=
        hGetEq C _ _ _ _ (hModReach i_star j M hi_star_M hj).symm
      rw [hj_eq]
      exact hCycC (j + M - i_star)
    obtain ⟨t_start, ht_start_K, ht_start_verts⟩ := (hTube.2.2.2.2.1 ⟨0, hM_pos⟩).2
    have hVis_start : InTubeVisited K T C t_start :=
      Or.inr ⟨ht_start_K, ⟨0, hM_pos⟩, ht_start_verts⟩
    have hv_in_start : v ∈ surfTriVerts t_start := by
      have he0_v : (C[0]'hM_pos).2 = v := hAllC (C[0]'hM_pos) (List.getElem_mem hM_pos)
      rw [ht_start_verts]
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact Or.inl (Or.inr he0_v.symm)
    have hStarV : ∀ t ∈ K, v ∈ surfTriVerts t → InTubeVisited K T C t := by
      obtain ⟨r₀, ht_start_lk⟩ := (hLk.2.2.2.1 t_start ht_start_K).mp hv_in_start
      have hr₀_in_start : lk[r₀.val]'r₀.isLt ∈ surfTriVerts t_start := by
        rw [ht_start_lk]
        exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      have hLkVis : ∀ s : ℕ, ∃ t_a : R3 × R3 × R3,
          InTubeVisited K T C t_a ∧
          lk[(r₀.val + s) % d]'(Nat.mod_lt _ hd_pos) ∈ surfTriVerts t_a := by
        intro s
        induction s with
        | zero =>
          refine ⟨t_start, hVis_start, ?_⟩
          have h0 : lk[(r₀.val + 0) % d]'(Nat.mod_lt _ hd_pos) = lk[r₀.val]'r₀.isLt :=
            hGetEq lk _ _ _ _ (by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt r₀.isLt)
          rw [h0]
          exact hr₀_in_start
        | succ s ih =>
          rcases ih with ⟨t_a, hVis_a, hu_in_ta⟩
          let idx_s : ℕ := (r₀.val + s) % d
          have hidx_s : idx_s < d := Nat.mod_lt _ hd_pos
          let u_s : R3 := lk[idx_s]'hidx_s
          have hu_s_lo : u_s 2 ≤ z_lo := hLkLo u_s (List.getElem_mem hidx_s)
          obtain ⟨t_m, ht_m_K, ht_m_verts⟩ := hLk.2.2.2.2 ⟨idx_s, hidx_s⟩
          have hu_in_tm : u_s ∈ surfTriVerts t_m := by
            rw [ht_m_verts]
            exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          have hVis_m : InTubeVisited K T C t_m :=
            hTube.2.2.2.2.2.2 t_a hVis_a u_s hu_in_ta hu_s_lo t_m ht_m_K hu_in_tm
          refine ⟨t_m, hVis_m, ?_⟩
          have h1 : lk[(r₀.val + (s + 1)) % d]'(Nat.mod_lt _ hd_pos) =
              lk[(idx_s + 1) % d]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_s)) :=
            hGetEq lk _ _ _ _ (hModStep r₀.val s d).symm
          rw [h1, ht_m_verts]
          exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      intro t htK hv_t
      obtain ⟨j, ht_lk⟩ := (hLk.2.2.2.1 t htK).mp hv_t
      have hj_in_t : lk[j.val]'j.isLt ∈ surfTriVerts t := by
        rw [ht_lk]
        exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      obtain ⟨t_a, hVis_a, hj_in_ta_mod⟩ := hLkVis (j.val + d - r₀.val)
      have hj_eq : lk[(r₀.val + (j.val + d - r₀.val)) % d]'(Nat.mod_lt _ hd_pos) =
          lk[j.val]'j.isLt :=
        hGetEq lk _ _ _ _ (hModReach r₀.val j.val d r₀.isLt j.isLt)
      rw [hj_eq] at hj_in_ta_mod
      have hj_lo : (lk[j.val]'j.isLt) 2 ≤ z_lo := hLkLo _ (List.getElem_mem j.isLt)
      exact hTube.2.2.2.2.2.2 t_a hVis_a (lk[j.val]'j.isLt) hj_in_ta_mod hj_lo t htK hj_in_t
    refine ⟨hAllC, hStarExhaust (InTubeVisited K T C) ⟨t_start, ht_start_K, hVis_start⟩ ?_⟩
    intro t₁ _ht₁K hVis₁ w hw₁ t₂ ht₂K hw₂
    rcases hVis₁ with ht₁_T | ⟨ht₁K', i_c, ht₁_verts⟩
    · have hw_lo : w 2 ≤ z_lo := (hTube.2.2.2.2.2.1 t₁ ht₁_T).2 w hw₁
      exact hTube.2.2.2.2.2.2 t₁ (Or.inl ht₁_T) w hw₁ hw_lo t₂ ht₂K hw₂
    · let e_c0 := C[i_c.val]'i_c.isLt
      let e_c1 := C[(i_c.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_c.isLt))
      have hw₁_set : w ∈ ({e_c0.1, e_c0.2} : Set R3) ∪ {e_c1.1, e_c1.2} := by
        rwa [← ht₁_verts]
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁_set
      rcases hw₁_set with (hweq | hweq) | (hweq | hweq)
      · have hw_lo : w 2 ≤ z_lo := by
          rw [hweq]
          exact (hTube.2.2.2.1 e_c0 (List.getElem_mem _)).2.2.1
        exact hTube.2.2.2.2.2.2 t₁ (Or.inr ⟨ht₁K', i_c, ht₁_verts⟩) w hw₁ hw_lo t₂ ht₂K hw₂
      · have hv_eq : w = v := hweq.trans (hAllC e_c0 (List.getElem_mem _))
        rw [hv_eq] at hw₂
        exact hStarV t₂ ht₂K hw₂
      · have hw_lo : w 2 ≤ z_lo := by
          rw [hweq]
          exact (hTube.2.2.2.1 e_c1 (List.getElem_mem _)).2.2.1
        exact hTube.2.2.2.2.2.2 t₁ (Or.inr ⟨ht₁K', i_c, ht₁_verts⟩) w hw₁ hw_lo t₂ ht₂K hw₂
      · have hv_eq : w = v := hweq.trans (hAllC e_c1 (List.getElem_mem _))
        rw [hv_eq] at hw₂
        exact hStarV t₂ ht₂K hw₂
  · intro z_lo z_hi T C hTube hSlab hExhLo
    have hz_lt : z_lo < z_hi := hTube.1
    have hStradPair : ∀ (i : Fin C.length),
        let e₀ := C[i.val]'i.isLt
        let e₁ := C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        ∀ u ∈ ({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2},
        ∀ w ∈ ({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2},
          u 2 ≤ z_lo → z_hi ≤ w 2 → (u, w) = e₀ ∨ (u, w) = e₁ := by
      intro i
      dsimp only
      intro u hu w hw hu_lo hw_hi
      let e₀ := C[i.val]'i.isLt
      let e₁ := C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      have he₀_b := hTube.2.2.2.1 e₀ (List.getElem_mem _)
      have he₁_b := hTube.2.2.2.1 e₁ (List.getElem_mem _)
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
      have hu_1 : u = e₀.1 ∨ u = e₁.1 := by
        rcases hu with (h | h) | (h | h)
        · exact Or.inl h
        · exfalso; rw [h] at hu_lo; linarith [he₀_b.2.2.2]
        · exact Or.inr h
        · exfalso; rw [h] at hu_lo; linarith [he₁_b.2.2.2]
      have hw_2 : w = e₀.2 ∨ w = e₁.2 := by
        rcases hw with (h | h) | (h | h)
        · exfalso; rw [h] at hw_hi; linarith [he₀_b.2.2.1]
        · exact Or.inl h
        · exfalso; rw [h] at hw_hi; linarith [he₁_b.2.2.1]
        · exact Or.inr h
      rcases (hTube.2.2.2.2.1 i).1 with hshare1 | hshare2
      · have hu_e0 : u = e₀.1 := by
          rcases hu_1 with h | h
          · exact h
          · exact h.trans hshare1.symm
        rcases hw_2 with hw0 | hw1
        · exact Or.inl (Prod.ext hu_e0 hw0)
        · exact Or.inr (Prod.ext (hu_e0.trans hshare1) hw1)
      · have hw_e0 : w = e₀.2 := by
          rcases hw_2 with h | h
          · exact h
          · exact h.trans hshare2.symm
        rcases hu_1 with hu0 | hu1
        · exact Or.inl (Prod.ext hu0 hw_e0)
        · exact Or.inr (Prod.ext hu1 (hw_e0.trans hshare2))
    have hC7 : ∀ t ∈ K,
        ((∃ u ∈ surfTriVerts t, u 2 ≤ z_lo) ∧ (∃ w ∈ surfTriVerts t, z_hi ≤ w 2)) →
          ∃ i : Fin C.length,
            let e₀ := C[i.val]'i.isLt
            let e₁ := C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
            surfTriVerts t = {e₀.1, e₀.2} ∪ {e₁.1, e₁.2} := by
      intro t htK ⟨hex_lo, ⟨w, hw_t, hw_hi⟩⟩
      rcases hExhLo t htK hex_lo with htT | ⟨_, i, ht_verts⟩
      · exfalso
        have hw_lo : w 2 ≤ z_lo := (hTube.2.2.2.2.2.1 t htT).2 w hw_t
        linarith
      · exact ⟨i, ht_verts⟩
    refine ⟨hTube.1, hTube.2.1, hTube.2.2.1, hSlab, hTube.2.2.2.1, hTube.2.2.2.2.1,
      hC7, ?_, ?_⟩
    · intro t htK u hu_t w hw_t hu_lo hw_hi
      obtain ⟨i, ht_verts⟩ := hC7 t htK ⟨⟨u, hu_t, hu_lo⟩, ⟨w, hw_t, hw_hi⟩⟩
      dsimp only at ht_verts
      rw [ht_verts] at hu_t hw_t
      rcases hStradPair i u hu_t w hw_t hu_lo hw_hi with huw | huw
      · rw [huw]
        exact List.getElem_mem _
      · rw [huw]
        exact List.getElem_mem _
    · intro i j
      dsimp only
      intro u hu w hw hu_lo hw_hi
      have hi_pair := hStradPair i u hu.1 w hw.1 hu_lo hw_hi
      have hj_pair := hStradPair j u hu.2 w hw.2 hu_lo hw_hi
      rcases hi_pair with hi0 | hi1 <;> rcases hj_pair with hj0 | hj1
      · have heq : C[i.val]'i.isLt = C[j.val]'j.isLt := hi0.symm.trans hj0
        exact Or.inl (Fin.ext ((List.Nodup.getElem_inj_iff hTube.2.2.1).mp heq))
      · have heq : C[i.val]'i.isLt =
            C[(j.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
          hi0.symm.trans hj1
        have hidx : i.val = (j.val + 1) % C.length :=
          (List.Nodup.getElem_inj_iff hTube.2.2.1).mp heq
        exact Or.inr (Or.inr ⟨hidx.symm, hj1⟩)
      · have heq : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            C[j.val]'j.isLt :=
          hi1.symm.trans hj0
        have hidx : (i.val + 1) % C.length = j.val :=
          (List.Nodup.getElem_inj_iff hTube.2.2.1).mp heq
        exact Or.inr (Or.inl ⟨hidx, hi1⟩)
      · have heq : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            C[(j.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
          hi1.symm.trans hj1
        have hmod : (i.val + 1) % C.length = (j.val + 1) % C.length :=
          (List.Nodup.getElem_inj_iff hTube.2.2.1).mp heq
        exact Or.inl (Fin.ext (hSuccModInj i.val j.val C.length i.isLt j.isLt hmod))


theorem partial_reeb_tube_intermediate_split_step (K : List (R3 × R3 × R3))
    (hConf : IsConformingTriList K)
    (hMan : PolySphereManifoldSpec K)
    (hGen : IsGenericHeightDir K (BraidClosure.mkR3 0 0 1))
    (z_lo z_next : ℝ) (v : R3)
    (T_lo : List (R3 × R3 × R3)) (C_lo : List (R3 × R3))
    (down_u up_w : List R3)
    (hv : v ∈ surfVertFinset K)
    (hz_lo : z_lo < v 2)
    (hz_next : v 2 < z_next)
    (hGapLo : ∀ u ∈ surfVertFinset K, u 2 < v 2 → u 2 ≤ z_lo)
    (hGapHi : ∀ w ∈ surfVertFinset K, v 2 < w 2 → z_next ≤ w 2)
    (hTube : PartialReebTubeAt K z_lo (v 2) T_lo C_lo)
    (hHit : ∃ e ∈ C_lo, e.2 = v)
    (hArc : VertexLinkArcSplit K v down_u up_w) :
    ∃ (T_hi : List (R3 × R3 × R3)) (C_hi : List (R3 × R3)),
      PartialReebTubeAt K (v 2) z_next T_hi C_hi ∧
      VertexLinkSplitAt v C_lo C_hi ∧
      (∀ t : R3 × R3 × R3, InTubeVisited K T_lo C_lo t → InTubeVisited K T_hi C_hi t) ∧
      (∀ t : R3 × R3 × R3,
        InTubeVisited K T_hi C_hi t → ¬ InTubeVisited K T_lo C_lo t →
          ∀ w ∈ surfTriVerts t, v 2 ≤ w 2) :=
by
  classical
  have _ := And.intro hConf hMan
  
  have hSetSwap : ∀ a x y : R3, ({a, x, y} : Set R3) = {a, y, x} := by
    intro a x y
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
  have hQuadSet1 : ∀ a b c : R3, ({a, b} : Set R3) ∪ {c, b} = {c, a, b} := by
    intro a b c
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl) <;> simp
  have hQuadSet2 : ∀ a b c : R3, ({a, b} : Set R3) ∪ {a, c} = {a, b, c} := by
    intro a b c
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl) <;> simp
  have hQuadSet3 : ∀ a b c : R3, ({a, c} : Set R3) ∪ {b, c} = {a, b, c} := by
    intro a b c
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl) <;> simp
  have hGetCongr : ∀ {α : Type _} (L : List α) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    intro α L i j hi hj hij
    subst hij
    rfl
  have hInnerE2 : ∀ d : R3, inner ℝ (BraidClosure.mkR3 0 0 1) d = d 2 := by
    intro d
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
  have hMemFinset : ∀ x : R3, x ∈ surfVertFinset K ↔ x ∈ K.flatMap surfTriVertList := by
    intro x
    dsimp only [surfVertFinset]
    exact @List.mem_toFinset R3 (Classical.decEq R3) (K.flatMap surfTriVertList) x
  have hTriVertInFinset : ∀ t ∈ K, ∀ x ∈ surfTriVerts t, x ∈ surfVertFinset K := by
    intro t ht x hx
    rw [hMemFinset]
    have hx_list : x ∈ surfTriVertList t := by
      simpa [surfTriVerts, surfTriVertList] using hx
    exact List.mem_flatMap.mpr ⟨t, ht, hx_list⟩
  have hUniqueZ : ∀ u ∈ surfVertFinset K, ∀ w ∈ surfVertFinset K, u 2 = w 2 → u = w := by
    intro u hu w hw heq
    apply hGen.2 u ((hMemFinset u).mp hu) w ((hMemFinset w).mp hw)
    rw [hInnerE2, hInnerE2]
    exact heq
  have hListMemIdx : ∀ {α : Type _} (L : List α) (x : α), x ∈ L →
      ∃ (j : ℕ) (hj : j < L.length), L[j]'hj = x := by
    intro α L
    induction L with
    | nil =>
      intro x hx
      cases hx
    | cons a as ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := ih x hmem
        exact ⟨j + 1, Nat.succ_lt_succ hj, rfl⟩
  have hModTwo : ∀ {x d : ℕ}, x < 2 * d →
      (x < d → x % d = x) ∧ (d ≤ x → x % d = x - d) := by
    intro x d hx2
    refine ⟨fun hlt => Nat.mod_eq_of_lt hlt, fun hge => ?_⟩
    have hsplit : x = (x - d) + d := by omega
    have hsub_lt : x - d < d := by omega
    calc x % d = ((x - d) + d) % d := by rw [← hsplit]
      _ = (x - d) % d := Nat.add_mod_right (x - d) d
      _ = x - d := Nat.mod_eq_of_lt hsub_lt
  have hModSuccInj : ∀ {d a b : ℕ}, a < d → b < d → (a + 1) % d = (b + 1) % d → a = b := by
    intro d a b ha hb hEq
    have ha2 : a + 1 < 2 * d := by omega
    have hb2 : b + 1 < 2 * d := by omega
    by_cases ha1 : a + 1 < d <;> by_cases hb1 : b + 1 < d
    · rw [(hModTwo ha2).1 ha1, (hModTwo hb2).1 hb1] at hEq; omega
    · rw [(hModTwo ha2).1 ha1, (hModTwo hb2).2 (Nat.le_of_not_lt hb1)] at hEq; omega
    · rw [(hModTwo ha2).2 (Nat.le_of_not_lt ha1), (hModTwo hb2).1 hb1] at hEq; omega
    · rw [(hModTwo ha2).2 (Nat.le_of_not_lt ha1), (hModTwo hb2).2 (Nat.le_of_not_lt hb1)] at hEq
      omega
  have hModShiftStep : ∀ {d sh r : ℕ}, sh < d → r < d →
      (sh + (r + 1) % d) % d = ((sh + r) % d + 1) % d := by
    intro d sh r hsh hr
    have hr1_2 : r + 1 < 2 * d := by omega
    have hsr_2 : sh + r < 2 * d := by omega
    by_cases hr1 : r + 1 < d
    · rw [(hModTwo hr1_2).1 hr1]
      have hsr1_2 : sh + (r + 1) < 2 * d := by omega
      by_cases hsr : sh + r < d
      · rw [(hModTwo hsr_2).1 hsr]
        by_cases hsr1 : sh + (r + 1) < d
        · have hsr1' : sh + r + 1 < d := by omega
          have hsr1'_2 : sh + r + 1 < 2 * d := by omega
          rw [(hModTwo hsr1_2).1 hsr1, (hModTwo hsr1'_2).1 hsr1']
          omega
        · have hge1 : d ≤ sh + (r + 1) := Nat.le_of_not_lt hsr1
          have hge1' : d ≤ sh + r + 1 := by omega
          have hsr1'_2 : sh + r + 1 < 2 * d := by omega
          rw [(hModTwo hsr1_2).2 hge1, (hModTwo hsr1'_2).2 hge1']
          omega
      · have hge : d ≤ sh + r := Nat.le_of_not_lt hsr
        rw [(hModTwo hsr_2).2 hge]
        have hge1 : d ≤ sh + (r + 1) := by omega
        have hlt_sub : sh + r - d + 1 < d := by omega
        have hsub_2 : sh + r - d + 1 < 2 * d := by omega
        rw [(hModTwo hsr1_2).2 hge1, (hModTwo hsub_2).1 hlt_sub]
        omega
    · have hr_ge : d ≤ r + 1 := Nat.le_of_not_lt hr1
      rw [(hModTwo hr1_2).2 hr_ge]
      have hr_eq : r + 1 - d = 0 := by omega
      rw [hr_eq, Nat.add_zero, Nat.mod_eq_of_lt hsh]
      by_cases hsr : sh + r < d
      · rw [(hModTwo hsr_2).1 hsr, show sh + r + 1 = d by omega, Nat.mod_self]
        omega
      · have hge : d ≤ sh + r := Nat.le_of_not_lt hsr
        rw [(hModTwo hsr_2).2 hge]
        have hsub1 : sh + r - d + 1 = sh := by omega
        rw [hsub1, Nat.mod_eq_of_lt hsh]
  have hModShiftInv : ∀ {d sh i : ℕ}, sh < d → i < d →
      (sh + (i + d - sh) % d) % d = i := by
    intro d sh i hsh hi
    have hid_2 : i + d - sh < 2 * d := by omega
    by_cases hid : i + d - sh < d
    · rw [(hModTwo hid_2).1 hid]
      have hsum : sh + (i + d - sh) = i + d := by omega
      have hsum_2 : i + d < 2 * d := by omega
      rw [hsum, (hModTwo hsum_2).2 (by omega)]
      omega
    · have hge : d ≤ i + d - sh := Nat.le_of_not_lt hid
      rw [(hModTwo hid_2).2 hge]
      have hsum : sh + (i + d - sh - d) = i := by omega
      rw [hsum, Nat.mod_eq_of_lt hi]
  have hModShiftInj : ∀ {d sh r₁ r₂ : ℕ}, sh < d → r₁ < d → r₂ < d →
      (sh + r₁) % d = (sh + r₂) % d → r₁ = r₂ := by
    intro d sh r₁ r₂ hsh hr₁ hr₂ hEq
    have h1_2 : sh + r₁ < 2 * d := by omega
    have h2_2 : sh + r₂ < 2 * d := by omega
    by_cases h1 : sh + r₁ < d <;> by_cases h2 : sh + r₂ < d
    · rw [(hModTwo h1_2).1 h1, (hModTwo h2_2).1 h2] at hEq; omega
    · rw [(hModTwo h1_2).1 h1, (hModTwo h2_2).2 (Nat.le_of_not_lt h2)] at hEq; omega
    · rw [(hModTwo h1_2).2 (Nat.le_of_not_lt h1), (hModTwo h2_2).1 h2] at hEq; omega
    · rw [(hModTwo h1_2).2 (Nat.le_of_not_lt h1), (hModTwo h2_2).2 (Nat.le_of_not_lt h2)] at hEq
      omega
  have hRotPerm : ∀ {α : Type _} (L : List α) (sh : ℕ),
      (L.drop sh ++ L.take sh).Perm L := by
    intro α L sh
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hRotGet : ∀ {α : Type _} (L : List α) (sh : ℕ) (hsh : sh < L.length)
      (r : ℕ) (hr : r < (L.drop sh ++ L.take sh).length),
      (L.drop sh ++ L.take sh)[r]'hr =
        L[(sh + r) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hsh)) := by
    intro α L sh hsh r hr
    have hlenR : (L.drop sh ++ L.take sh).length = L.length := (hRotPerm L sh).length_eq
    have hrL : r < L.length := Nat.lt_of_lt_of_eq hr hlenR
    have hlenDrop : (L.drop sh).length = L.length - sh := List.length_drop
    have hsr2 : sh + r < 2 * L.length := by omega
    by_cases hlt : r < (L.drop sh).length
    · rw [List.getElem_append_left hlt, List.getElem_drop]
      have hsr_lt : sh + r < L.length := by omega
      exact hGetCongr L _ _ (by rw [(hModTwo hsr2).1 hsr_lt])
    · have hge : (L.drop sh).length ≤ r := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge, List.getElem_take]
      have hsr_ge : L.length ≤ sh + r := by omega
      exact hGetCongr L _ _ (by rw [(hModTwo hsr2).2 hsr_ge]; omega)

  
  have hLinkShift : ∀ (lk : List R3) (sh : ℕ),
      FullLinkCycle K v lk → sh < lk.length →
      FullLinkCycle K v (lk.drop sh ++ lk.take sh) := by
    intro lk sh hLk hsh
    let L := lk.drop sh ++ lk.take sh
    have hPerm : L.Perm lk := hRotPerm lk sh
    have hLen : L.length = lk.length := hPerm.length_eq
    have hd_pos : 0 < lk.length := Nat.zero_lt_of_lt hsh
    have hPairEq : ∀ (r : ℕ) (hr : r < L.length),
        ({v, L[r]'hr,
          L[(r + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))} : Set R3) =
        {v, lk[(sh + r) % lk.length]'(Nat.mod_lt _ hd_pos),
         lk[((sh + r) % lk.length + 1) % lk.length]'(Nat.mod_lt _ hd_pos)} := by
      intro r hr
      have hr_lk : r < lk.length := Nat.lt_of_lt_of_eq hr hLen
      have h1 : L[r]'hr = lk[(sh + r) % lk.length]'(Nat.mod_lt _ hd_pos) :=
        hRotGet lk sh hsh r hr
      have hr1_L : (r + 1) % L.length < L.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hr)
      have h2 : L[(r + 1) % L.length]'hr1_L =
          lk[((sh + r) % lk.length + 1) % lk.length]'(Nat.mod_lt _ hd_pos) := by
        rw [hRotGet lk sh hsh ((r + 1) % L.length) hr1_L]
        refine hGetCongr lk _ _ ?_
        rw [hLen]
        exact hModShiftStep hsh hr_lk
      rw [h1, h2]
    refine ⟨by rw [hLen]; exact hLk.1, hPerm.nodup_iff.mpr hLk.2.1, ?_, ?_, ?_⟩
    · intro u hu
      exact hLk.2.2.1 u (hPerm.mem_iff.mp hu)
    · intro t ht
      rw [hLk.2.2.2.1 t ht]
      constructor
      · rintro ⟨i, hi_eq⟩
        let r : ℕ := (i.val + lk.length - sh) % lk.length
        have hr_lk : r < lk.length := Nat.mod_lt _ hd_pos
        have hr_L : r < L.length := by rw [hLen]; exact hr_lk
        refine ⟨⟨r, hr_L⟩, ?_⟩
        dsimp only
        rw [hPairEq r hr_L]
        have hinv : (sh + r) % lk.length = i.val := hModShiftInv hsh i.isLt
        have hA : lk[(sh + r) % lk.length]'(Nat.mod_lt _ hd_pos) = lk[i.val]'i.isLt :=
          hGetCongr lk _ _ hinv
        have hB : lk[((sh + r) % lk.length + 1) % lk.length]'(Nat.mod_lt _ hd_pos) =
            lk[(i.val + 1) % lk.length]'(Nat.mod_lt _ hd_pos) :=
          hGetCongr lk _ _ (by rw [hinv])
        rw [hA, hB]
        exact hi_eq
      · rintro ⟨r, hr_eq⟩
        refine ⟨⟨(sh + r.val) % lk.length, Nat.mod_lt _ hd_pos⟩, ?_⟩
        dsimp only
        rw [← hPairEq r.val r.isLt]
        exact hr_eq
    · intro r
      rw [hPairEq r.val r.isLt]
      exact hLk.2.2.2.2 ⟨(sh + r.val) % lk.length, Nat.mod_lt _ hd_pos⟩

  have hLinkRev : ∀ (lk : List R3),
      FullLinkCycle K v lk → FullLinkCycle K v lk.reverse := by
    intro lk hLk
    let d := lk.length
    have hd3 : 3 ≤ d := hLk.1
    have hd_pos : 0 < d := by omega
    let R := lk.reverse
    have hLen : R.length = d := List.length_reverse
    let revIdx : ℕ → ℕ := fun j => if j + 1 < d then d - 2 - j else d - 1
    have hRevLt : ∀ j < d, revIdx j < d := by
      intro j hj
      dsimp only [revIdx]
      split_ifs <;> omega
    have hRevInv : ∀ j < d, revIdx (revIdx j) = j := by
      intro j hj
      dsimp only [revIdx]
      split_ifs with h1 h2 h3 <;> omega
    have hPairRev : ∀ (j : ℕ) (hj : j < R.length),
        ({v, R[j]'hj,
          R[(j + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))} : Set R3) =
        {v, lk[revIdx j]'(hRevLt j (Nat.lt_of_lt_of_eq hj hLen)),
         lk[(revIdx j + 1) % d]'(Nat.mod_lt _ hd_pos)} := by
      intro j hj
      have hj_d : j < d := Nat.lt_of_lt_of_eq hj hLen
      by_cases hj1 : j + 1 < d
      · have hrev_eq : revIdx j = d - 2 - j := ite_eq_left hj1
        have hi1_lt : revIdx j + 1 < d := by omega
        have hj1_mod : (j + 1) % R.length = j + 1 := by
          rw [hLen]; exact Nat.mod_eq_of_lt hj1
        have hi1_mod : (revIdx j + 1) % d = d - 1 - j := by
          rw [Nat.mod_eq_of_lt hi1_lt]; omega
        have hRj : R[j]'hj = lk[(revIdx j + 1) % d]'(Nat.mod_lt _ hd_pos) := by
          dsimp only [R]
          rw [List.getElem_reverse]
          exact hGetCongr lk _ _ (by rw [hi1_mod])
        have hRj1 : R[(j + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) =
            lk[revIdx j]'(hRevLt j hj_d) := by
          have hcongrR : R[(j + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) =
              R[j + 1]'(by rw [hLen]; exact hj1) := hGetCongr R _ _ hj1_mod
          rw [hcongrR]
          dsimp only [R]
          rw [List.getElem_reverse]
          exact hGetCongr lk _ _ (by rw [hrev_eq]; dsimp only [d]; omega)
        rw [hRj, hRj1]
        exact hSetSwap v _ _
      · have hj_eq : j = d - 1 := by omega
        have hrev_eq : revIdx j = d - 1 := ite_eq_right hj1
        have hj1_mod : (j + 1) % R.length = 0 := by
          rw [hLen, show j + 1 = d by omega, Nat.mod_self]
        have hi1_mod : (revIdx j + 1) % d = 0 := by
          rw [show revIdx j + 1 = d by omega, Nat.mod_self]
        have hRj : R[j]'hj = lk[(revIdx j + 1) % d]'(Nat.mod_lt _ hd_pos) := by
          dsimp only [R]
          rw [List.getElem_reverse]
          exact hGetCongr lk _ _ (by rw [hi1_mod]; omega)
        have hRj1 : R[(j + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) =
            lk[revIdx j]'(hRevLt j hj_d) := by
          have hcongrR : R[(j + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj)) =
              R[0]'(by rw [hLen]; exact hd_pos) := hGetCongr R _ _ hj1_mod
          rw [hcongrR]
          dsimp only [R]
          rw [List.getElem_reverse]
          exact hGetCongr lk _ _ (by rw [hrev_eq]; dsimp only [d]; omega)
        rw [hRj, hRj1]
        exact hSetSwap v _ _
    refine ⟨by rw [hLen]; exact hd3, List.nodup_reverse.mpr hLk.2.1, ?_, ?_, ?_⟩
    · intro u hu
      exact hLk.2.2.1 u (List.mem_reverse.mp hu)
    · intro t ht
      rw [hLk.2.2.2.1 t ht]
      constructor
      · rintro ⟨i, hi_eq⟩
        let j := revIdx i.val
        have hj_d : j < d := hRevLt i.val i.isLt
        have hj_R : j < R.length := by rw [hLen]; exact hj_d
        refine ⟨⟨j, hj_R⟩, ?_⟩
        dsimp only
        rw [hPairRev j hj_R]
        have hinv : revIdx j = i.val := hRevInv i.val i.isLt
        have hA : lk[revIdx j]'(hRevLt j hj_d) = lk[i.val]'i.isLt := hGetCongr lk _ _ hinv
        have hB : lk[(revIdx j + 1) % d]'(Nat.mod_lt _ hd_pos) =
            lk[(i.val + 1) % d]'(Nat.mod_lt _ hd_pos) :=
          hGetCongr lk _ _ (by rw [hinv])
        rw [hA, hB]
        exact hi_eq
      · rintro ⟨j, hj_eq⟩
        refine ⟨⟨revIdx j.val, hRevLt j.val (Nat.lt_of_lt_of_eq j.isLt hLen)⟩, ?_⟩
        dsimp only
        rw [← hPairRev j.val j.isLt]
        exact hj_eq
    · intro j
      rw [hPairRev j.val j.isLt]
      exact hLk.2.2.2.2 ⟨revIdx j.val, hRevLt j.val (Nat.lt_of_lt_of_eq j.isLt hLen)⟩

  have hArcRev : VertexLinkArcSplit K v down_u.reverse up_w.reverse := by
    refine ⟨by rw [List.length_reverse]; exact hArc.1,
            by rw [List.length_reverse]; exact hArc.2.1, ?_, ?_, ?_⟩
    · intro u hu
      exact hArc.2.2.1 u (List.mem_reverse.mp hu)
    · intro w hw
      exact hArc.2.2.2.1 w (List.mem_reverse.mp hw)
    · have hRev1 : FullLinkCycle K v (up_w ++ down_u.reverse) := by
        have htmp := hLinkRev (down_u ++ up_w.reverse) hArc.2.2.2.2
        rwa [List.reverse_append, List.reverse_reverse] at htmp
      have hsh_lt : up_w.length < (up_w ++ down_u.reverse).length := by
        rw [List.length_append, List.length_reverse]
        have h1 := hArc.1
        omega
      have hShifted := hLinkShift (up_w ++ down_u.reverse) up_w.length hRev1 hsh_lt
      have hEqList : (up_w ++ down_u.reverse).drop up_w.length ++
          (up_w ++ down_u.reverse).take up_w.length =
          down_u.reverse ++ up_w.reverse.reverse := by
        rw [List.reverse_reverse]
        refine List.ext_getElem ?_ ?_
        · have hlenPerm := (hRotPerm (up_w ++ down_u.reverse) up_w.length).length_eq
          rw [hlenPerm, List.length_append, List.length_append]
          omega
        · intro k hk1 hk2
          have hlen1 : ((up_w ++ down_u.reverse).drop up_w.length ++
              (up_w ++ down_u.reverse).take up_w.length).length =
              up_w.length + down_u.reverse.length := by
            rw [(hRotPerm (up_w ++ down_u.reverse) up_w.length).length_eq, List.length_append]
          rw [hRotGet (up_w ++ down_u.reverse) up_w.length hsh_lt k hk1]
          have hsum2 : up_w.length + k < 2 * (up_w ++ down_u.reverse).length := by
            rw [List.length_append]; omega
          by_cases hk_lt : k < down_u.reverse.length
          · rw [List.getElem_append_left hk_lt]
            have hlt_tot : up_w.length + k < (up_w ++ down_u.reverse).length := by
              rw [List.length_append]; omega
            have hmod : (up_w.length + k) % (up_w ++ down_u.reverse).length = up_w.length + k :=
              (hModTwo hsum2).1 hlt_tot
            have hcongr := hGetCongr (up_w ++ down_u.reverse)
              (Nat.mod_lt _ (Nat.zero_lt_of_lt hsh_lt)) hlt_tot hmod
            rw [hcongr, List.getElem_append_right (Nat.le_add_right _ _)]
            exact hGetCongr down_u.reverse _ _ (by omega)
          · have hk_ge : down_u.reverse.length ≤ k := Nat.le_of_not_lt hk_lt
            rw [List.getElem_append_right hk_ge]
            have hge_tot : (up_w ++ down_u.reverse).length ≤ up_w.length + k := by
              rw [List.length_append]; omega
            have hmod : (up_w.length + k) % (up_w ++ down_u.reverse).length =
                k - down_u.reverse.length := by
              rw [(hModTwo hsum2).2 hge_tot, List.length_append]; omega
            have hk_sub_lt : k - down_u.reverse.length < up_w.length := by
              rw [List.length_append] at hk2; omega
            have hsub_tot : k - down_u.reverse.length < (up_w ++ down_u.reverse).length := by
              rw [List.length_append]; omega
            have hcongr := hGetCongr (up_w ++ down_u.reverse)
              (Nat.mod_lt _ (Nat.zero_lt_of_lt hsh_lt)) hsub_tot hmod
            rw [hcongr, List.getElem_append_left hk_sub_lt]
      rwa [hEqList] at hShifted

  
  let StarPkg : List R3 → List R3 → Prop := fun du uw =>
    1 ≤ du.length ∧
    1 ≤ uw.length ∧
    du.Nodup ∧
    uw.Nodup ∧
    (∀ u ∈ du, u ∈ surfVertFinset K ∧ u 2 < v 2) ∧
    (∀ w ∈ uw, w ∈ surfVertFinset K ∧ v 2 < w 2) ∧
    (∀ (h0d : 0 < du.length) (hLd : du.length - 1 < du.length)
       (h0u : 0 < uw.length) (hLu : uw.length - 1 < uw.length),
      let u₀ := du[0]'h0d
      let u_last := du[du.length - 1]'hLd
      let w₀ := uw[0]'h0u
      let w_last := uw[uw.length - 1]'hLu
      (u₀, w₀) ≠ (u_last, w_last) ∧
      (∃ t ∈ K, surfTriVerts t = {v, u₀, w₀}) ∧
      (∃ t ∈ K, surfTriVerts t = {v, u_last, w_last}) ∧
      (∀ (s : ℕ) (hs : s + 1 < du.length),
        ∃ t ∈ K, surfTriVerts t = {v, du[s]'(Nat.lt_of_succ_lt hs), du[s + 1]'hs}) ∧
      (∀ (s : ℕ) (hs : s + 1 < uw.length),
        ∃ t ∈ K, surfTriVerts t = {v, uw[s]'(Nat.lt_of_succ_lt hs), uw[s + 1]'hs}) ∧
      (∀ t ∈ K, v ∈ surfTriVerts t →
        surfTriVerts t = {v, u₀, w₀} ∨
        surfTriVerts t = {v, u_last, w_last} ∨
        (∃ (s : ℕ) (hs : s + 1 < du.length),
          surfTriVerts t = {v, du[s]'(Nat.lt_of_succ_lt hs), du[s + 1]'hs}) ∨
        (∃ (s : ℕ) (hs : s + 1 < uw.length),
          surfTriVerts t = {v, uw[s]'(Nat.lt_of_succ_lt hs), uw[s + 1]'hs})) ∧
      (∀ (s : ℕ) (hs : s < du.length), ∀ t ∈ K,
        v ∈ surfTriVerts t → du[s]'hs ∈ surfTriVerts t →
        (s = 0 ∧ surfTriVerts t = {v, u₀, w₀}) ∨
        (0 < s ∧ surfTriVerts t =
          {v, du[s - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le s 1) hs), du[s]'hs}) ∨
        (∃ hs1 : s + 1 < du.length,
          surfTriVerts t = {v, du[s]'hs, du[s + 1]'hs1}) ∨
        (s + 1 = du.length ∧ surfTriVerts t = {v, u_last, w_last})))

  have hStarOfArc : ∀ (du uw : List R3), VertexLinkArcSplit K v du uw → StarPkg du uw := by
    intro du uw hA
    let a := du.length
    let b := uw.length
    have ha1 : 1 ≤ a := hA.1
    have hb1 : 1 ≤ b := hA.2.1
    let lk := du ++ uw.reverse
    have hLk : FullLinkCycle K v lk := hA.2.2.2.2
    have hLenLk : lk.length = a + b := by
      dsimp only [lk, a, b]; rw [List.length_append, List.length_reverse]
    have hab3 : 3 ≤ a + b := by rw [← hLenLk]; exact hLk.1
    have hNodupDu : du.Nodup := (List.nodup_append.mp hLk.2.1).1
    have hNodupUw : uw.Nodup := List.nodup_reverse.mp (List.nodup_append.mp hLk.2.1).2.1
    have hLkLeft : ∀ (k : ℕ) (hk : k < a),
        lk[k]'(by rw [hLenLk]; omega) = du[k]'hk := by
      intro k hk
      dsimp only [lk]
      exact List.getElem_append_left hk
    have hLkRight : ∀ (m : ℕ) (hm : m < b),
        lk[a + m]'(by rw [hLenLk]; omega) = uw[b - 1 - m]'(by omega) := by
      intro m hm
      have hge : du.length ≤ a + m := by dsimp only [a]; omega
      have h1 : lk[a + m]'(by rw [hLenLk]; omega) =
          (uw.reverse)[a + m - du.length]'(by rw [List.length_reverse]; dsimp only [a, b]; omega) := by
        dsimp only [lk]
        exact List.getElem_append_right hge
      rw [h1, List.getElem_reverse]
      exact hGetCongr uw _ _ (by dsimp only [a, b]; omega)
    refine ⟨ha1, hb1, hNodupDu, hNodupUw, hA.2.2.1, hA.2.2.2.1, ?_⟩
    intro h0d hLd h0u hLu
    let u₀ := du[0]'h0d
    let u_last := du[a - 1]'hLd
    let w₀ := uw[0]'h0u
    let w_last := uw[b - 1]'hLu
    have hPairAt : ∀ (i : ℕ) (hi : i < lk.length),
        let next := (i + 1) % lk.length
        have hn : next < lk.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
        (i = a + b - 1 → ({v, lk[i]'hi, lk[next]'hn} : Set R3) = {v, u₀, w₀}) ∧
        (i = a - 1 → ({v, lk[i]'hi, lk[next]'hn} : Set R3) = {v, u_last, w_last}) ∧
        (∀ hs : i + 1 < a,
          ({v, lk[i]'hi, lk[next]'hn} : Set R3) =
            {v, du[i]'(Nat.lt_of_succ_lt hs), du[i + 1]'hs}) ∧
        (∀ hhi : a ≤ i ∧ i + 1 < a + b,
          ({v, lk[i]'hi, lk[next]'hn} : Set R3) =
            {v, uw[a + b - 2 - i]'(by omega), uw[a + b - 1 - i]'(by omega)}) := by
      intro i hi
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hi_eq
        have hnext0 : (i + 1) % lk.length = 0 := by
          rw [hLenLk, show i + 1 = a + b by omega, Nat.mod_self]
        have h1 : lk[i]'hi = w₀ := by
          have hc : lk[i]'hi = lk[a + (b - 1)]'(by rw [hLenLk]; omega) :=
            hGetCongr lk _ _ (by omega)
          rw [hc, hLkRight (b - 1) (by omega)]
          exact hGetCongr uw _ _ (by omega)
        have h2 : lk[(i + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = u₀ := by
          have hc : lk[(i + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) =
              lk[0]'(by rw [hLenLk]; omega) := hGetCongr lk _ _ hnext0
          rw [hc, hLkLeft 0 h0d]
        rw [h1, h2]
        exact hSetSwap v w₀ u₀
      · intro hi_eq
        have hnext_a : (i + 1) % lk.length = a := by
          rw [hLenLk, show i + 1 = a by omega, Nat.mod_eq_of_lt (by omega)]
        have h1 : lk[i]'hi = u_last := by
          have hc : lk[i]'hi = lk[a - 1]'(by rw [hLenLk]; omega) := hGetCongr lk _ _ hi_eq
          rw [hc, hLkLeft (a - 1) hLd]
        have h2 : lk[(i + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = w_last := by
          have hc : lk[(i + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) =
              lk[a + 0]'(by rw [hLenLk]; omega) := hGetCongr lk _ _ hnext_a
          rw [hc, hLkRight 0 h0u]
          exact hGetCongr uw _ _ (by omega)
        rw [h1, h2]
      · intro hs
        have hnext_i1 : (i + 1) % lk.length = i + 1 := by
          rw [hLenLk, Nat.mod_eq_of_lt (by omega)]
        have h1 : lk[i]'hi = du[i]'(Nat.lt_of_succ_lt hs) := by
          have hc : lk[i]'hi = lk[i]'(by rw [hLenLk]; omega) := rfl
          rw [hc, hLkLeft i (Nat.lt_of_succ_lt hs)]
        have h2 : lk[(i + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) =
            du[i + 1]'hs := by
          have hc : lk[(i + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) =
              lk[i + 1]'(by rw [hLenLk]; omega) := hGetCongr lk _ _ hnext_i1
          rw [hc, hLkLeft (i + 1) hs]
        rw [h1, h2]
      · rintro ⟨hge_a, hlt_ab⟩
        let m := i - a
        have hm1_lt : m + 1 < b := by omega
        have hm_lt : m < b := by omega
        have hnext_i1 : (i + 1) % lk.length = a + (m + 1) := by
          rw [hLenLk, Nat.mod_eq_of_lt hlt_ab]; omega
        have h1 : lk[i]'hi = uw[a + b - 1 - i]'(by omega) := by
          have hc : lk[i]'hi = lk[a + m]'(by rw [hLenLk]; omega) :=
            hGetCongr lk _ _ (by omega)
          rw [hc, hLkRight m hm_lt]
          exact hGetCongr uw _ _ (by omega)
        have h2 : lk[(i + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) =
            uw[a + b - 2 - i]'(by omega) := by
          have hc : lk[(i + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) =
              lk[a + (m + 1)]'(by rw [hLenLk]; omega) := hGetCongr lk _ _ hnext_i1
          rw [hc, hLkRight (m + 1) hm1_lt]
          exact hGetCongr uw _ _ (by omega)
        rw [h1, h2]
        exact hSetSwap v _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hEq
      have h1 : u₀ = u_last := (Prod.mk.inj hEq).1
      have h2 : w₀ = w_last := (Prod.mk.inj hEq).2
      by_cases ha2 : 2 ≤ a
      · have hidx := (List.Nodup.getElem_inj_iff hNodupDu).mp h1
        omega
      · have hb2 : 2 ≤ b := by omega
        have hidx := (List.Nodup.getElem_inj_iff hNodupUw).mp h2
        omega
    · have hi : a + b - 1 < lk.length := by rw [hLenLk]; omega
      obtain ⟨t, htK, htV⟩ := hLk.2.2.2.2 ⟨a + b - 1, hi⟩
      dsimp only at htV
      rw [(hPairAt (a + b - 1) hi).1 rfl] at htV
      exact ⟨t, htK, htV⟩
    · have hi : a - 1 < lk.length := by rw [hLenLk]; omega
      obtain ⟨t, htK, htV⟩ := hLk.2.2.2.2 ⟨a - 1, hi⟩
      dsimp only at htV
      rw [(hPairAt (a - 1) hi).2.1 rfl] at htV
      exact ⟨t, htK, htV⟩
    · intro s hs
      have hi : s < lk.length := by rw [hLenLk]; omega
      obtain ⟨t, htK, htV⟩ := hLk.2.2.2.2 ⟨s, hi⟩
      dsimp only at htV
      rw [(hPairAt s hi).2.2.1 hs] at htV
      exact ⟨t, htK, htV⟩
    · intro s hs
      let i := a + (b - 2 - s)
      have hi : i < lk.length := by rw [hLenLk]; omega
      obtain ⟨t, htK, htV⟩ := hLk.2.2.2.2 ⟨i, hi⟩
      dsimp only at htV
      rw [(hPairAt i hi).2.2.2 ⟨by omega, by omega⟩] at htV
      refine ⟨t, htK, ?_⟩
      have hc1 : uw[a + b - 2 - i]'(by omega) = uw[s]'(Nat.lt_of_succ_lt hs) :=
        hGetCongr uw _ _ (by omega)
      have hc2 : uw[a + b - 1 - i]'(by omega) = uw[s + 1]'hs :=
        hGetCongr uw _ _ (by omega)
      rwa [hc1, hc2] at htV
    · intro t ht hv_in
      obtain ⟨i, htV⟩ := (hLk.2.2.2.1 t ht).mp hv_in
      have hi_ab : i.val < a + b := by rw [← hLenLk]; exact i.isLt
      by_cases h1 : i.val = a + b - 1
      · left; rwa [(hPairAt i.val i.isLt).1 h1] at htV
      · by_cases h2 : i.val = a - 1
        · right; left; rwa [(hPairAt i.val i.isLt).2.1 h2] at htV
        · by_cases h3 : i.val + 1 < a
          · right; right; left
            refine ⟨i.val, h3, ?_⟩
            rwa [(hPairAt i.val i.isLt).2.2.1 h3] at htV
          · right; right; right
            have h4 : a ≤ i.val ∧ i.val + 1 < a + b := ⟨by omega, by omega⟩
            let s := a + b - 2 - i.val
            have hs : s + 1 < b := by omega
            refine ⟨s, hs, ?_⟩
            rw [(hPairAt i.val i.isLt).2.2.2 h4] at htV
            have hc1 : uw[a + b - 2 - i.val]'(by omega) = uw[s]'(Nat.lt_of_succ_lt hs) := rfl
            have hc2 : uw[a + b - 1 - i.val]'(by omega) = uw[s + 1]'hs :=
              hGetCongr uw _ _ (by omega)
            rwa [hc1, hc2] at htV
    · intro s hs t ht hv_in hdu_in
      obtain ⟨i, htV⟩ := (hLk.2.2.2.1 t ht).mp hv_in
      have hi_ab : i.val < a + b := by rw [← hLenLk]; exact i.isLt
      have hs_lk : s < lk.length := by rw [hLenLk]; omega
      have hdu_lt : (du[s]'hs) 2 < v 2 := (hA.2.2.1 _ (List.getElem_mem hs)).2
      have hdu_ne_v : du[s]'hs ≠ v := fun heq => by rw [heq] at hdu_lt; linarith
      have hlks_eq : lk[s]'hs_lk = du[s]'hs := hLkLeft s hs
      rw [htV] at hdu_in
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdu_in
      rcases hdu_in with hv_eq | hi_eq | hi1_eq
      · exact absurd hv_eq hdu_ne_v
      · rw [← hlks_eq] at hi_eq
        have hs_eq_i : s = i.val := (List.Nodup.getElem_inj_iff hLk.2.1).mp hi_eq
        by_cases hs1 : s + 1 < a
        · right; right; left
          refine ⟨hs1, ?_⟩
          have hi1 : i.val + 1 < a := by omega
          rw [(hPairAt i.val i.isLt).2.2.1 hi1] at htV
          have hc1 : du[i.val]'(Nat.lt_of_succ_lt hi1) = du[s]'hs :=
            hGetCongr du _ _ hs_eq_i.symm
          have hc2 : du[i.val + 1]'hi1 = du[s + 1]'hs1 :=
            hGetCongr du _ _ (by omega)
          rwa [hc1, hc2] at htV
        · right; right; right
          have hs_last : s + 1 = a := by omega
          have hi_last : i.val = a - 1 := by omega
          rw [(hPairAt i.val i.isLt).2.1 hi_last] at htV
          exact ⟨hs_last, htV⟩
      · rw [← hlks_eq] at hi1_eq
        have hs_eq_next : s = (i.val + 1) % lk.length :=
          (List.Nodup.getElem_inj_iff hLk.2.1).mp hi1_eq
        have hi1_2 : i.val + 1 < 2 * lk.length := by omega
        by_cases hs0 : s = 0
        · left
          have hi_top : i.val = a + b - 1 := by
            by_cases hlt : i.val + 1 < lk.length
            · rw [(hModTwo hi1_2).1 hlt] at hs_eq_next; omega
            · omega
          rw [(hPairAt i.val i.isLt).1 hi_top] at htV
          exact ⟨hs0, htV⟩
        · right; left
          have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
          have hlt : i.val + 1 < lk.length := by
            by_contra hge
            rw [(hModTwo hi1_2).2 (Nat.le_of_not_lt hge)] at hs_eq_next
            omega
          rw [(hModTwo hi1_2).1 hlt] at hs_eq_next
          have hi1_a : i.val + 1 < a := by omega
          rw [(hPairAt i.val i.isLt).2.2.1 hi1_a] at htV
          have hc1 : du[i.val]'(Nat.lt_of_succ_lt hi1_a) =
              du[s - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le s 1) hs) :=
            hGetCongr du _ _ (by omega)
          have hc2 : du[i.val + 1]'hi1_a = du[s]'hs :=
            hGetCongr du _ _ (by omega)
          rw [hc1, hc2] at htV
          exact ⟨hs_pos, htV⟩

  
  let M := C_lo.length
  have hM3 : 3 ≤ M := hTube.2.1
  have hM_pos : 0 < M := by omega
  have hCloNodup : C_lo.Nodup := hTube.2.2.1
  have hCloBnds := hTube.2.2.2.1
  have hCloAdj := hTube.2.2.2.2.1
  have hTloBnds := hTube.2.2.2.2.2.1
  have hTloStar := hTube.2.2.2.2.2.2

  let slabVerts : ∀ (C : List (R3 × R3)) (i : ℕ), i < C.length → Set R3 :=
    fun C i hi =>
      let e₀ := C[i]'hi
      let e₁ := C[(i + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
      ({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2}
  have hSlabCongr : ∀ (C : List (R3 × R3)) {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
      i = j → slabVerts C i hi = slabVerts C j hj := by
    intro C i j hi hj hij
    subst hij
    rfl

  have hStradPair : ∀ (i : ℕ) (hi : i < M) (u w : R3),
      u ∈ slabVerts C_lo i hi → w ∈ slabVerts C_lo i hi →
      u 2 < v 2 → z_lo < w 2 →
      (u, w) = C_lo[i]'hi ∨
      (u, w) = C_lo[(i + 1) % M]'(Nat.mod_lt _ hM_pos) := by
    intro i hi u w hu hw hu_lt hw_gt
    let e₀ := C_lo[i]'hi
    let e₁ := C_lo[(i + 1) % M]'(Nat.mod_lt _ hM_pos)
    have he₀ := hCloBnds e₀ (List.getElem_mem hi)
    have he₁ := hCloBnds e₁ (List.getElem_mem (Nat.mod_lt _ hM_pos))
    have hshare := (hCloAdj ⟨i, hi⟩).1
    dsimp only [slabVerts] at hu hw
    change u ∈ ({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2} at hu
    change w ∈ ({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2} at hw
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
    have hu_fst : u = e₀.1 ∨ u = e₁.1 := by
      rcases hu with (rfl | rfl) | (rfl | rfl)
      · exact Or.inl rfl
      · exfalso; linarith [he₀.2.2.2]
      · exact Or.inr rfl
      · exfalso; linarith [he₁.2.2.2]
    have hw_snd : w = e₀.2 ∨ w = e₁.2 := by
      rcases hw with (rfl | rfl) | (rfl | rfl)
      · exfalso; linarith [he₀.2.2.1]
      · exact Or.inl rfl
      · exfalso; linarith [he₁.2.2.1]
      · exact Or.inr rfl
    rcases hshare with h11 | h22
    · change e₀.1 = e₁.1 at h11
      rcases hu_fst with rfl | rfl <;> rcases hw_snd with rfl | rfl
      · exact Or.inl (Prod.ext rfl rfl)
      · exact Or.inr (Prod.ext h11 rfl)
      · exact Or.inl (Prod.ext h11.symm rfl)
      · exact Or.inr (Prod.ext rfl rfl)
    · change e₀.2 = e₁.2 at h22
      rcases hu_fst with rfl | rfl <;> rcases hw_snd with rfl | rfl
      · exact Or.inl (Prod.ext rfl rfl)
      · exact Or.inl (Prod.ext rfl h22.symm)
      · exact Or.inr (Prod.ext rfl h22)
      · exact Or.inr (Prod.ext rfl rfl)

  have hVInj : ∀ (i j : ℕ) (hi : i < M) (hj : j < M),
      slabVerts C_lo i hi = slabVerts C_lo j hj → i = j := by
    intro i j hi hj hEqV
    let e_i0 := C_lo[i]'hi
    let e_i1 := C_lo[(i + 1) % M]'(Nat.mod_lt _ hM_pos)
    have hb_i0 := hCloBnds e_i0 (List.getElem_mem hi)
    have hb_i1 := hCloBnds e_i1 (List.getElem_mem (Nat.mod_lt _ hM_pos))
    have hi0_in1 : e_i0.1 ∈ slabVerts C_lo j hj := by
      rw [← hEqV]; exact Or.inl (Or.inl rfl)
    have hi0_in2 : e_i0.2 ∈ slabVerts C_lo j hj := by
      rw [← hEqV]; exact Or.inl (Or.inr rfl)
    have hi1_in1 : e_i1.1 ∈ slabVerts C_lo j hj := by
      rw [← hEqV]; exact Or.inr (Or.inl rfl)
    have hi1_in2 : e_i1.2 ∈ slabVerts C_lo j hj := by
      rw [← hEqV]; exact Or.inr (Or.inr rfl)
    have h0_mem := hStradPair j hj e_i0.1 e_i0.2 hi0_in1 hi0_in2
      (by linarith [hb_i0.2.2.1]) (by linarith [hb_i0.2.2.2])
    have h1_mem := hStradPair j hj e_i1.1 e_i1.2 hi1_in1 hi1_in2
      (by linarith [hb_i1.2.2.1]) (by linarith [hb_i1.2.2.2])
    rcases h0_mem with h00 | h01
    · exact (List.Nodup.getElem_inj_iff hCloNodup).mp h00
    · rcases h1_mem with h10 | h11
      · have hij1 : i = (j + 1) % M := (List.Nodup.getElem_inj_iff hCloNodup).mp h01
        have hji1 : (i + 1) % M = j := (List.Nodup.getElem_inj_iff hCloNodup).mp h10
        have hj2 : j + 1 < 2 * M := by omega
        have hi2 : i + 1 < 2 * M := by omega
        by_cases hj_lt : j + 1 < M <;> by_cases hi_lt : i + 1 < M
        · rw [(hModTwo hj2).1 hj_lt] at hij1
          rw [(hModTwo hi2).1 hi_lt] at hji1
          omega
        · rw [(hModTwo hj2).1 hj_lt] at hij1
          rw [(hModTwo hi2).2 (Nat.le_of_not_lt hi_lt)] at hji1
          omega
        · rw [(hModTwo hj2).2 (Nat.le_of_not_lt hj_lt)] at hij1
          rw [(hModTwo hi2).1 hi_lt] at hji1
          omega
        · rw [(hModTwo hj2).2 (Nat.le_of_not_lt hj_lt)] at hij1
          omega
      · have hmod_eq : (i + 1) % M = (j + 1) % M :=
          (List.Nodup.getElem_inj_iff hCloNodup).mp h11
        exact hModSuccInj hi hj hmod_eq

  have hHitEnd : ∀ {du uw : List R3}, StarPkg du uw → ∀ e ∈ C_lo, e.2 = v → e.1 ∈ du := by
    intro du uw hSt e he he2
    obtain ⟨r, hr, rfl⟩ := hListMemIdx C_lo e he
    obtain ⟨t_r, ht_r_K, ht_r_V⟩ := (hCloAdj ⟨r, hr⟩).2
    have hb_r := hCloBnds (C_lo[r]'hr) he
    have he1_lt : (C_lo[r]'hr).1 2 < v 2 := by linarith [hb_r.2.2.1]
    have hv_in_tr : v ∈ surfTriVerts t_r := by
      rw [ht_r_V, ← he2]; exact Or.inl (Or.inr rfl)
    have he1_in_tr : (C_lo[r]'hr).1 ∈ surfTriVerts t_r := by
      rw [ht_r_V]; exact Or.inl (Or.inl rfl)
    have h0d : 0 < du.length := hSt.1
    have hLd : du.length - 1 < du.length := by have h := hSt.1; omega
    have h0u : 0 < uw.length := hSt.2.1
    have hLu : uw.length - 1 < uw.length := by have h := hSt.2.1; omega
    have hClass := (hSt.2.2.2.2.2.2 h0d hLd h0u hLu).2.2.2.2.2.1 t_r ht_r_K hv_in_tr
    rcases hClass with hL | hR | ⟨s, hs, hDn⟩ | ⟨s, hs, hUp⟩
    · rw [hL] at he1_in_tr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1_in_tr
      rcases he1_in_tr with hEq | hEq | hEq
      · exfalso; rw [hEq] at he1_lt; linarith
      · rw [hEq]; exact List.getElem_mem h0d
      · exfalso
        have hw0 := (hSt.2.2.2.2.2.1 _ (List.getElem_mem h0u)).2
        rw [hEq] at he1_lt; linarith
    · rw [hR] at he1_in_tr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1_in_tr
      rcases he1_in_tr with hEq | hEq | hEq
      · exfalso; rw [hEq] at he1_lt; linarith
      · rw [hEq]; exact List.getElem_mem hLd
      · exfalso
        have hwL := (hSt.2.2.2.2.2.1 _ (List.getElem_mem hLu)).2
        rw [hEq] at he1_lt; linarith
    · rw [hDn] at he1_in_tr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1_in_tr
      rcases he1_in_tr with hEq | hEq | hEq
      · exfalso; rw [hEq] at he1_lt; linarith
      · rw [hEq]; exact List.getElem_mem (Nat.lt_of_succ_lt hs)
      · rw [hEq]; exact List.getElem_mem hs
    · rw [hUp] at he1_in_tr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1_in_tr
      rcases he1_in_tr with hEq | hEq | hEq
      · exfalso; rw [hEq] at he1_lt; linarith
      · exfalso
        have hws := (hSt.2.2.2.2.2.1 _ (List.getElem_mem (Nat.lt_of_succ_lt hs))).2
        rw [hEq] at he1_lt; linarith
      · exfalso
        have hws1 := (hSt.2.2.2.2.2.1 _ (List.getElem_mem hs)).2
        rw [hEq] at he1_lt; linarith

  have hStar0 : StarPkg down_u up_w := hStarOfArc down_u up_w hArc
  let StarVis : R3 → Prop := fun u => ∀ t ∈ K, u ∈ surfTriVerts t → InTubeVisited K T_lo C_lo t

  have hVisToStar0 : ∀ u ∈ down_u, ∀ t₀, InTubeVisited K T_lo C_lo t₀ →
      u ∈ surfTriVerts t₀ → StarVis u := by
    intro u hu t₀ hVis₀ hu_t₀ t ht hu_t
    obtain ⟨hu_fin, hu_lt⟩ := hStar0.2.2.2.2.1 u hu
    exact hTloStar t₀ hVis₀ u hu_t₀ (hGapLo u hu_fin hu_lt) t ht hu_t

  have hStarVis0 : ∀ u ∈ down_u, StarVis u := by
    have h0d : 0 < down_u.length := hStar0.1
    have hLd : down_u.length - 1 < down_u.length := by have h := hStar0.1; omega
    have h0u : 0 < up_w.length := hStar0.2.1
    have hLu : up_w.length - 1 < up_w.length := by have h := hStar0.2.1; omega
    have hCore0 := hStar0.2.2.2.2.2.2 h0d hLd h0u hLu
    obtain ⟨e_hit, he_hit_mem, he_hit_2⟩ := hHit
    obtain ⟨r_t, hr_t, rfl⟩ := hListMemIdx C_lo e_hit he_hit_mem
    have he1_du : (C_lo[r_t]'hr_t).1 ∈ down_u := hHitEnd hStar0 _ he_hit_mem he_hit_2
    obtain ⟨s_star, hs_star, hs_eq⟩ := hListMemIdx down_u _ he1_du
    obtain ⟨t_hit, ht_hit_K, ht_hit_V⟩ := (hCloAdj ⟨r_t, hr_t⟩).2
    have hVis_hit : InTubeVisited K T_lo C_lo t_hit := Or.inr ⟨ht_hit_K, ⟨r_t, hr_t⟩, ht_hit_V⟩
    have hs_star_vis : StarVis (down_u[s_star]'hs_star) := by
      refine hVisToStar0 _ (List.getElem_mem hs_star) t_hit hVis_hit ?_
      rw [hs_eq, ht_hit_V]
      exact Or.inl (Or.inl rfl)
    have hDownInd : ∀ (d : ℕ) (hd : d ≤ s_star),
        StarVis (down_u[s_star - d]'(by omega)) := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa only [Nat.sub_zero] using hs_star_vis
      | succ d ih =>
        intro hd1
        have hprev := ih (by omega)
        have hs_sub : (s_star - (d + 1)) + 1 < down_u.length := by omega
        obtain ⟨t_d, ht_d_K, ht_d_V⟩ := hCore0.2.2.2.1 (s_star - (d + 1)) hs_sub
        have hidx_eq : down_u[(s_star - (d + 1)) + 1]'hs_sub =
            down_u[s_star - d]'(by omega) := hGetCongr down_u _ _ (by omega)
        have hVis_d : InTubeVisited K T_lo C_lo t_d :=
          hprev t_d ht_d_K (by rw [ht_d_V, ← hidx_eq]; exact Or.inr (Or.inr rfl))
        exact hVisToStar0 _ (List.getElem_mem (Nat.lt_of_succ_lt hs_sub)) t_d hVis_d
          (by rw [ht_d_V]; exact Or.inr (Or.inl rfl))
    have hVis0 : StarVis (down_u[0]'h0d) := by
      have h := hDownInd s_star (le_rfl)
      have hc : down_u[s_star - s_star]'(by omega) = down_u[0]'h0d :=
        hGetCongr down_u _ _ (Nat.sub_self s_star)
      rwa [hc] at h
    have hUpInd : ∀ (s : ℕ) (hs : s < down_u.length), StarVis (down_u[s]'hs) := by
      intro s
      induction s with
      | zero =>
        intro _
        exact hVis0
      | succ s ih =>
        intro hs1
        have hprev := ih (Nat.lt_of_succ_lt hs1)
        obtain ⟨t_s, ht_s_K, ht_s_V⟩ := hCore0.2.2.2.1 s hs1
        have hVis_s : InTubeVisited K T_lo C_lo t_s :=
          hprev t_s ht_s_K (by rw [ht_s_V]; exact Or.inr (Or.inl rfl))
        exact hVisToStar0 _ (List.getElem_mem hs1) t_s hVis_s
          (by rw [ht_s_V]; exact Or.inr (Or.inr rfl))
    intro u hu
    obtain ⟨s, hs, rfl⟩ := hListMemIdx down_u u hu
    exact hUpInd s hs

  have hExistsTrans : ∃ i₀ : Fin M,
      (C_lo[i₀.val]'i₀.isLt).2 ≠ v ∧
      (C_lo[(i₀.val + 1) % M]'(Nat.mod_lt _ hM_pos)).2 = v := by
    have h0d : 0 < down_u.length := hStar0.1
    have hLd : down_u.length - 1 < down_u.length := by have h := hStar0.1; omega
    have h0u : 0 < up_w.length := hStar0.2.1
    have hLu : up_w.length - 1 < up_w.length := by have h := hStar0.2.1; omega
    have hCore0 := hStar0.2.2.2.2.2.2 h0d hLd h0u hLu
    obtain ⟨t_L, ht_L_K, ht_L_V⟩ := hCore0.2.1
    have hVis_tL : InTubeVisited K T_lo C_lo t_L :=
      hStarVis0 (down_u[0]'h0d) (List.getElem_mem h0d) t_L ht_L_K
        (by rw [ht_L_V]; exact Or.inr (Or.inl rfl))
    have hSlab_tL : IsTubeSlabTri K C_lo t_L := by
      rcases hVis_tL with ht_T | ht_S
      · exfalso
        have hv_le := (hTloBnds t_L ht_T).2 v (by rw [ht_L_V]; exact Or.inl rfl)
        linarith
      · exact ht_S
    rcases hSlab_tL with ⟨_, i_L, ht_L_slab⟩
    change surfTriVerts t_L = slabVerts C_lo i_L.val i_L.isLt at ht_L_slab
    have hu0_in : down_u[0]'h0d ∈ slabVerts C_lo i_L.val i_L.isLt := by
      rw [← ht_L_slab, ht_L_V]; exact Or.inr (Or.inl rfl)
    have hw0_in : up_w[0]'h0u ∈ slabVerts C_lo i_L.val i_L.isLt := by
      rw [← ht_L_slab, ht_L_V]; exact Or.inr (Or.inr rfl)
    have hu0_lt : (down_u[0]'h0d) 2 < v 2 := (hStar0.2.2.2.2.1 _ (List.getElem_mem h0d)).2
    have hw0_gt : v 2 < (up_w[0]'h0u) 2 := (hStar0.2.2.2.2.2.1 _ (List.getElem_mem h0u)).2
    have heL_mem : (down_u[0]'h0d, up_w[0]'h0u) ∈ C_lo := by
      rcases hStradPair i_L.val i_L.isLt _ _ hu0_in hw0_in hu0_lt (by linarith) with hEq | hEq
      · rw [hEq]; exact List.getElem_mem _
      · rw [hEq]; exact List.getElem_mem _
    obtain ⟨r_f, hr_f, hrf_eq⟩ := hListMemIdx C_lo (down_u[0]'h0d, up_w[0]'h0u) heL_mem
    have hrf_ne : (C_lo[r_f]'hr_f).2 ≠ v := by
      rw [hrf_eq]; dsimp only
      intro hEq; rw [hEq] at hw0_gt; linarith
    obtain ⟨e_hit, he_hit_mem, he_hit_2⟩ := hHit
    obtain ⟨r_t, hr_t, hrt_eq⟩ := hListMemIdx C_lo e_hit he_hit_mem
    have hrt_eq_v : (C_lo[r_t]'hr_t).2 = v := by rw [hrt_eq]; exact he_hit_2
    by_contra hNoTrans
    have hStepNe : ∀ (i : ℕ) (hi : i < M), (C_lo[i]'hi).2 ≠ v →
        (C_lo[(i + 1) % M]'(Nat.mod_lt _ hM_pos)).2 ≠ v := by
      intro i hi hne hEqv
      exact hNoTrans ⟨⟨i, hi⟩, hne, hEqv⟩
    have hAllNe : ∀ k : ℕ,
        (C_lo[(r_f + k) % M]'(Nat.mod_lt _ hM_pos)).2 ≠ v := by
      intro k
      induction k with
      | zero =>
        have hc : C_lo[(r_f + 0) % M]'(Nat.mod_lt _ hM_pos) = C_lo[r_f]'hr_f :=
          hGetCongr C_lo _ _ (by rw [Nat.add_zero, Nat.mod_eq_of_lt hr_f])
        rwa [hc]
      | succ k ih =>
        have hstep := hStepNe ((r_f + k) % M) (Nat.mod_lt _ hM_pos) ih
        have hmod_step : ((r_f + k) % M + 1) % M = (r_f + (k + 1)) % M :=
          Nat.mod_add_mod (r_f + k) M 1
        have hc : C_lo[(r_f + (k + 1)) % M]'(Nat.mod_lt _ hM_pos) =
            C_lo[((r_f + k) % M + 1) % M]'(Nat.mod_lt _ hM_pos) :=
          hGetCongr C_lo _ _ hmod_step.symm
        rwa [hc]
    let k_hit := r_t + M - r_f
    have hk_mod : (r_f + k_hit) % M = r_t := by
      have hsum : r_f + k_hit = r_t + M := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr_t]
    have hne_rt := hAllNe k_hit
    have hc : C_lo[(r_f + k_hit) % M]'(Nat.mod_lt _ hM_pos) = C_lo[r_t]'hr_t :=
      hGetCongr C_lo _ _ hk_mod
    rw [hc] at hne_rt
    exact hne_rt hrt_eq_v

  obtain ⟨i₀, hi₀_ne, hi₀_eq⟩ := hExistsTrans
  have hVi₀_disj :
      ∀ (h0d0 : 0 < down_u.length) (hLd0 : down_u.length - 1 < down_u.length)
        (h0u0 : 0 < up_w.length) (hLu0 : up_w.length - 1 < up_w.length),
        slabVerts C_lo i₀.val i₀.isLt = {v, down_u[0]'h0d0, up_w[0]'h0u0} ∨
        slabVerts C_lo i₀.val i₀.isLt =
          {v, down_u[down_u.length - 1]'hLd0, up_w[up_w.length - 1]'hLu0} := by
    intro h0d0 hLd0 h0u0 hLu0
    have hCore0 := hStar0.2.2.2.2.2.2 h0d0 hLd0 h0u0 hLu0
    obtain ⟨t₀, ht₀_K, ht₀_V⟩ := (hCloAdj i₀).2
    let e₀ := C_lo[i₀.val]'i₀.isLt
    let e₁ := C_lo[(i₀.val + 1) % M]'(Nat.mod_lt _ hM_pos)
    have hb₀ := hCloBnds e₀ (List.getElem_mem i₀.isLt)
    have he₀_1_lt : e₀.1 2 < v 2 := by linarith [hb₀.2.2.1]
    have he₀_2_ne_z : e₀.2 2 ≠ v 2 := fun hzeq =>
      hi₀_ne (hUniqueZ e₀.2 hb₀.2.1 v hv hzeq)
    have he₀_2_gt : v 2 < e₀.2 2 := lt_of_le_of_ne hb₀.2.2.2 he₀_2_ne_z.symm
    have hv_in : v ∈ surfTriVerts t₀ := by
      rw [ht₀_V]; right; right; exact hi₀_eq.symm
    have he₀1_in : e₀.1 ∈ surfTriVerts t₀ := by
      rw [ht₀_V]; left; left; rfl
    have he₀2_in : e₀.2 ∈ surfTriVerts t₀ := by
      rw [ht₀_V]; left; right; rfl
    rcases hCore0.2.2.2.2.2.1 t₀ ht₀_K hv_in with hL | hR | ⟨s, hs, hDn⟩ | ⟨s, hs, hUp⟩
    · left
      change surfTriVerts t₀ = slabVerts C_lo i₀.val i₀.isLt at ht₀_V
      rw [← ht₀_V]; exact hL
    · right
      change surfTriVerts t₀ = slabVerts C_lo i₀.val i₀.isLt at ht₀_V
      rw [← ht₀_V]; exact hR
    · exfalso
      rw [hDn] at he₀2_in
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₀2_in
      rcases he₀2_in with hEq | hEq | hEq
      · rw [hEq] at he₀_2_gt; linarith
      · have hlt := (hStar0.2.2.2.2.1 _ (List.getElem_mem (Nat.lt_of_succ_lt hs))).2
        rw [hEq] at he₀_2_gt; linarith
      · have hlt := (hStar0.2.2.2.2.1 _ (List.getElem_mem hs)).2
        rw [hEq] at he₀_2_gt; linarith
    · exfalso
      rw [hUp] at he₀1_in
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₀1_in
      rcases he₀1_in with hEq | hEq | hEq
      · rw [hEq] at he₀_1_lt; linarith
      · have hgt := (hStar0.2.2.2.2.2.1 _ (List.getElem_mem (Nat.lt_of_succ_lt hs))).2
        rw [hEq] at he₀_1_lt; linarith
      · have hgt := (hStar0.2.2.2.2.2.1 _ (List.getElem_mem hs)).2
        rw [hEq] at he₀_1_lt; linarith

  have hAligned : ∃ (du uw : List R3)
      (h0d : 0 < du.length) (hLd : du.length - 1 < du.length)
      (h0u : 0 < uw.length) (hLu : uw.length - 1 < uw.length),
      StarPkg du uw ∧
      (∀ u ∈ du, StarVis u) ∧
      slabVerts C_lo i₀.val i₀.isLt = {v, du[0]'h0d, uw[0]'h0u} := by
    have h0d0 : 0 < down_u.length := hStar0.1
    have hLd0 : down_u.length - 1 < down_u.length := by have h := hStar0.1; omega
    have h0u0 : 0 < up_w.length := hStar0.2.1
    have hLu0 : up_w.length - 1 < up_w.length := by have h := hStar0.2.1; omega
    rcases hVi₀_disj h0d0 hLd0 h0u0 hLu0 with hLeft | hRight
    · exact ⟨down_u, up_w, h0d0, hLd0, h0u0, hLu0, hStar0, hStarVis0, hLeft⟩
    · have hStarR : StarPkg down_u.reverse up_w.reverse :=
        hStarOfArc down_u.reverse up_w.reverse hArcRev
      have h0dR : 0 < down_u.reverse.length := by rw [List.length_reverse]; exact h0d0
      have hLdR : down_u.reverse.length - 1 < down_u.reverse.length := by
        rw [List.length_reverse]; exact hLd0
      have h0uR : 0 < up_w.reverse.length := by rw [List.length_reverse]; exact h0u0
      have hLuR : up_w.reverse.length - 1 < up_w.reverse.length := by
        rw [List.length_reverse]; exact hLu0
      refine ⟨down_u.reverse, up_w.reverse, h0dR, hLdR, h0uR, hLuR, hStarR, ?_, ?_⟩
      · intro u hu
        exact hStarVis0 u (List.mem_reverse.mp hu)
      · have hc1 : (down_u.reverse)[0]'h0dR = down_u[down_u.length - 1]'hLd0 := by
          rw [List.getElem_reverse]; exact hGetCongr down_u _ _ (by omega)
        have hc2 : (up_w.reverse)[0]'h0uR = up_w[up_w.length - 1]'hLu0 := by
          rw [List.getElem_reverse]; exact hGetCongr up_w _ _ (by omega)
        rw [hc1, hc2]
        exact hRight

  
  obtain ⟨du, uw, h0d, hLd, h0u, hLu, hStar, hStarVis, hVi₀⟩ := hAligned
  let a := du.length
  let b := uw.length
  have ha1 : 1 ≤ a := hStar.1
  have hb1 : 1 ≤ b := hStar.2.1
  have hNodupDu : du.Nodup := hStar.2.2.1
  have hNodupUw : uw.Nodup := hStar.2.2.2.1
  have hDuBnds := hStar.2.2.2.2.1
  have hUwBnds := hStar.2.2.2.2.2.1
  have hCore := hStar.2.2.2.2.2.2 h0d hLd h0u hLu
  let u₀ := du[0]'h0d
  let u_last := du[a - 1]'hLd
  let w₀ := uw[0]'h0u
  let w_last := uw[b - 1]'hLu
  let e_L : R3 × R3 := (u₀, w₀)
  let e_R : R3 × R3 := (u_last, w_last)
  have heL_ne_eR : e_L ≠ e_R := hCore.1
  have hu₀_lt : u₀ 2 < v 2 := (hDuBnds u₀ (List.getElem_mem h0d)).2
  have huL_lt : u_last 2 < v 2 := (hDuBnds u_last (List.getElem_mem hLd)).2
  have hw₀_gt : v 2 < w₀ 2 := (hUwBnds w₀ (List.getElem_mem h0u)).2
  have hwL_gt : v 2 < w_last 2 := (hUwBnds w_last (List.getElem_mem hLu)).2

  let C' := rotEdgeList C_lo i₀.val
  have hC'Perm : C'.Perm C_lo := hRotPerm C_lo i₀.val
  have hC'Len : C'.length = M := hC'Perm.length_eq
  have hC'Nodup : C'.Nodup := hC'Perm.nodup_iff.mpr hCloNodup
  have hC'Get : ∀ (r : ℕ) (hr : r < C'.length),
      C'[r]'hr = C_lo[(i₀.val + r) % M]'(Nat.mod_lt _ hM_pos) :=
    fun r hr => hRotGet C_lo i₀.val i₀.isLt r hr
  have hC'SlabEq : ∀ (r : ℕ) (hr : r < C'.length),
      slabVerts C' r hr = slabVerts C_lo ((i₀.val + r) % M) (Nat.mod_lt _ hM_pos) := by
    intro r hr
    have hr_M : r < M := Nat.lt_of_lt_of_eq hr hC'Len
    have h1 : C'[r]'hr = C_lo[(i₀.val + r) % M]'(Nat.mod_lt _ hM_pos) := hC'Get r hr
    have hr1_lt : (r + 1) % C'.length < C'.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hr)
    have h2 : C'[(r + 1) % C'.length]'hr1_lt =
        C_lo[((i₀.val + r) % M + 1) % M]'(Nat.mod_lt _ hM_pos) := by
      rw [hC'Get ((r + 1) % C'.length) hr1_lt]
      refine hGetCongr C_lo _ _ ?_
      rw [hC'Len]
      exact hModShiftStep i₀.isLt hr_M
    dsimp only [slabVerts]
    rw [h1, h2]
  have hV'Inj : ∀ (r₁ r₂ : ℕ) (hr₁ : r₁ < C'.length) (hr₂ : r₂ < C'.length),
      slabVerts C' r₁ hr₁ = slabVerts C' r₂ hr₂ → r₁ = r₂ := by
    intro r₁ r₂ hr₁ hr₂ hEq
    rw [hC'SlabEq r₁ hr₁, hC'SlabEq r₂ hr₂] at hEq
    have hmod_eq := hVInj _ _ (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos) hEq
    exact hModShiftInj i₀.isLt (Nat.lt_of_lt_of_eq hr₁ hC'Len)
      (Nat.lt_of_lt_of_eq hr₂ hC'Len) hmod_eq
  have hSlabLoIffC' : ∀ t : R3 × R3 × R3,
      IsTubeSlabTri K C_lo t ↔
        t ∈ K ∧ ∃ (r : ℕ) (hr : r < C'.length), surfTriVerts t = slabVerts C' r hr := by
    intro t
    constructor
    · rintro ⟨htK, idx, htV⟩
      let r := (idx.val + M - i₀.val) % M
      have hr_M : r < M := Nat.mod_lt _ hM_pos
      have hr_C' : r < C'.length := by rw [hC'Len]; exact hr_M
      refine ⟨htK, r, hr_C', ?_⟩
      rw [hC'SlabEq r hr_C']
      have hinv : (i₀.val + r) % M = idx.val := hModShiftInv i₀.isLt idx.isLt
      have hc0 : C_lo[(i₀.val + r) % M]'(Nat.mod_lt _ hM_pos) = C_lo[idx.val]'idx.isLt :=
        hGetCongr C_lo _ _ hinv
      have hc1 : C_lo[((i₀.val + r) % M + 1) % M]'(Nat.mod_lt _ hM_pos) =
          C_lo[(idx.val + 1) % M]'(Nat.mod_lt _ hM_pos) :=
        hGetCongr C_lo _ _ (by rw [hinv])
      dsimp only [slabVerts]
      rw [hc0, hc1]
      exact htV
    · rintro ⟨htK, r, hr, htV⟩
      refine ⟨htK, ⟨(i₀.val + r) % M, Nat.mod_lt _ hM_pos⟩, ?_⟩
      change surfTriVerts t = slabVerts C_lo ((i₀.val + r) % M) (Nat.mod_lt _ hM_pos)
      rw [← hC'SlabEq r hr]
      exact htV

  have h0_C' : 0 < C'.length := by rw [hC'Len]; omega
  have h1_C' : 1 < C'.length := by rw [hC'Len]; omega
  have hV'0 : slabVerts C' 0 h0_C' = {v, u₀, w₀} := by
    rw [hC'SlabEq 0 h0_C']
    have hmod0 : (i₀.val + 0) % M = i₀.val := by rw [Nat.add_zero, Nat.mod_eq_of_lt i₀.isLt]
    have hc0 : C_lo[(i₀.val + 0) % M]'(Nat.mod_lt _ hM_pos) = C_lo[i₀.val]'i₀.isLt :=
      hGetCongr C_lo _ _ hmod0
    have hc1 : C_lo[((i₀.val + 0) % M + 1) % M]'(Nat.mod_lt _ hM_pos) =
        C_lo[(i₀.val + 1) % M]'(Nat.mod_lt _ hM_pos) :=
      hGetCongr C_lo _ _ (by rw [hmod0])
    dsimp only [slabVerts] at hVi₀ ⊢
    rw [hc0, hc1]
    exact hVi₀
  have hC'0_eq : C'[0]'h0_C' = e_L := by
    have hc0 : C'[0]'h0_C' = C_lo[i₀.val]'i₀.isLt := by
      rw [hC'Get 0 h0_C']
      exact hGetCongr C_lo _ _ (by rw [Nat.add_zero, Nat.mod_eq_of_lt i₀.isLt])
    have hb0 := hCloBnds (C'[0]'h0_C') (hC'Perm.mem_iff.mp (List.getElem_mem h0_C'))
    have hne_v : (C'[0]'h0_C').2 ≠ v := by rw [hc0]; exact hi₀_ne
    have hin1 : (C'[0]'h0_C').1 ∈ ({v, u₀, w₀} : Set R3) := by
      rw [← hV'0]; exact Or.inl (Or.inl rfl)
    have hin2 : (C'[0]'h0_C').2 ∈ ({v, u₀, w₀} : Set R3) := by
      rw [← hV'0]; exact Or.inl (Or.inr rfl)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hin1 hin2
    have h1_eq : (C'[0]'h0_C').1 = u₀ := by
      rcases hin1 with hEq | hEq | hEq
      · exfalso; rw [hEq] at hb0; linarith [hb0.2.2.1]
      · exact hEq
      · exfalso; rw [hEq] at hb0; linarith [hb0.2.2.1]
    have h2_eq : (C'[0]'h0_C').2 = w₀ := by
      rcases hin2 with hEq | hEq | hEq
      · exact absurd hEq hne_v
      · exfalso; rw [hEq] at hb0; linarith [hb0.2.2.2]
      · exact hEq
    exact Prod.ext h1_eq h2_eq
  have hC'1_eq : C'[1]'h1_C' = (u₀, v) := by
    have hc1 : C'[1]'h1_C' = C_lo[(i₀.val + 1) % M]'(Nat.mod_lt _ hM_pos) := hC'Get 1 h1_C'
    have h2_eq : (C'[1]'h1_C').2 = v := by rw [hc1]; exact hi₀_eq
    have hb1 := hCloBnds (C'[1]'h1_C') (hC'Perm.mem_iff.mp (List.getElem_mem h1_C'))
    have h1_mod : (0 + 1) % C'.length = 1 := Nat.mod_eq_of_lt h1_C'
    have hin1 : (C'[1]'h1_C').1 ∈ ({v, u₀, w₀} : Set R3) := by
      rw [← hV'0]
      dsimp only [slabVerts]
      right; left
      exact hGetCongr C' _ _ h1_mod.symm |> congrArg Prod.fst
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hin1
    have h1_eq : (C'[1]'h1_C').1 = u₀ := by
      rcases hin1 with hEq | hEq | hEq
      · exfalso; rw [hEq] at hb1; linarith [hb1.2.2.1]
      · exact hEq
      · exfalso; rw [hEq] at hb1; linarith [hb1.2.2.1]
    exact Prod.ext h1_eq h2_eq

  have ha2_le : a + 2 ≤ M := by
    have hTriStradInClo : ∀ (t : R3 × R3 × R3) (u w : R3),
        t ∈ K → u ∈ du → u ∈ surfTriVerts t → w ∈ surfTriVerts t →
        z_lo < w 2 → (u, w) ∈ C_lo := by
      intro t u w htK hu_du hu_t hw_t hw_gt
      have hVis := hStarVis u hu_du t htK hu_t
      rcases hVis with htT | ⟨_, idx, htS⟩
      · exfalso
        have hle := (hTloBnds t htT).2 w hw_t
        linarith
      · have hu_lt := (hDuBnds u hu_du).2
        change surfTriVerts t = slabVerts C_lo idx.val idx.isLt at htS
        have hu_in : u ∈ slabVerts C_lo idx.val idx.isLt := by
          rw [← htS]; exact hu_t
        have hw_in : w ∈ slabVerts C_lo idx.val idx.isLt := by
          rw [← htS]; exact hw_t
        rcases hStradPair idx.val idx.isLt u w hu_in hw_in hu_lt hw_gt with hEq | hEq
        · rw [hEq]; exact List.getElem_mem _
        · rw [hEq]; exact List.getElem_mem _
    obtain ⟨t_L, ht_L_K, ht_L_V⟩ := hCore.2.1
    obtain ⟨t_R, ht_R_K, ht_R_V⟩ := hCore.2.2.1
    have heL_in : e_L ∈ C_lo :=
      hTriStradInClo t_L u₀ w₀ ht_L_K (List.getElem_mem h0d)
        (by rw [ht_L_V]; exact Or.inr (Or.inl rfl))
        (by rw [ht_L_V]; exact Or.inr (Or.inr rfl)) (by linarith)
    have heR_in : e_R ∈ C_lo :=
      hTriStradInClo t_R u_last w_last ht_R_K (List.getElem_mem hLd)
        (by rw [ht_R_V]; exact Or.inr (Or.inl rfl))
        (by rw [ht_R_V]; exact Or.inr (Or.inr rfl)) (by linarith)
    have hDuV_in : ∀ u ∈ du, (u, v) ∈ C_lo := by
      intro u hu
      obtain ⟨s, hs, rfl⟩ := hListMemIdx du u hu
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · exact hTriStradInClo t_L (du[0]'hs) v ht_L_K hu
          (by rw [ht_L_V]; exact Or.inr (Or.inl rfl))
          (by rw [ht_L_V]; exact Or.inl rfl) hz_lo
      · have hs1 : (s - 1) + 1 < a := by omega
        obtain ⟨t_s, ht_s_K, ht_s_V⟩ := hCore.2.2.2.1 (s - 1) hs1
        have hc : du[(s - 1) + 1]'hs1 = du[s]'hs := hGetCongr du _ _ (by omega)
        exact hTriStradInClo t_s (du[s]'hs) v ht_s_K hu
          (by rw [ht_s_V, hc]; exact Or.inr (Or.inr rfl))
          (by rw [ht_s_V]; exact Or.inl rfl) hz_lo
    let L_fan : List (R3 × R3) := [e_L] ++ du.map (fun u => (u, v)) ++ [e_R]
    have hLfan_len : L_fan.length = a + 2 := by
      dsimp only [L_fan, a]; simp only [List.length_append, List.length_map, List.length_singleton]
      omega
    have hMapNodup : (du.map (fun u => (u, v))).Nodup :=
      hNodupDu.map (fun u₁ u₂ h => (Prod.mk.inj h).1)
    have heL_not_map : e_L ∉ du.map (fun u => (u, v)) := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨u, _, hEq⟩
      have hwEq : v = w₀ := (Prod.mk.inj hEq).2
      rw [hwEq] at hw₀_gt; linarith
    have heR_not_map : e_R ∉ du.map (fun u => (u, v)) := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨u, _, hEq⟩
      have hwEq : v = w_last := (Prod.mk.inj hEq).2
      rw [hwEq] at hwL_gt; linarith
    have hNodup1 : ([e_L] ++ du.map (fun u => (u, v))).Nodup := by
      rw [List.singleton_append, List.nodup_cons]
      exact ⟨heL_not_map, hMapNodup⟩
    have hLfan_nodup : L_fan.Nodup := by
      dsimp only [L_fan]
      rw [List.nodup_append]
      refine ⟨hNodup1, List.nodup_singleton e_R, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton] at hy
      subst hy
      subst hxy
      rcases List.mem_append.mp hx with h1 | h2
      · rw [List.mem_singleton] at h1
        exact heL_ne_eR h1.symm
      · exact heR_not_map h2
    have hSubFin : L_fan.toFinset ⊆ C_lo.toFinset := by
      intro e he
      rw [List.mem_toFinset] at he ⊢
      dsimp only [L_fan] at he
      rcases List.mem_append.mp he with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · rw [List.mem_singleton] at h1; rwa [h1]
        · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
          exact hDuV_in u hu
      · rw [List.mem_singleton] at h3; rwa [h3]
    have hCardLe := Finset.card_le_card hSubFin
    rw [List.toFinset_card_of_nodup hLfan_nodup, List.toFinset_card_of_nodup hCloNodup,
        hLfan_len] at hCardLe
    exact hCardLe

  have hC'Span : ∀ (r : ℕ) (hr : r < C'.length),
      ∃ t ∈ K, surfTriVerts t = slabVerts C' r hr := by
    intro r hr
    rw [hC'SlabEq r hr]
    exact (hCloAdj ⟨(i₀.val + r) % M, Nat.mod_lt _ hM_pos⟩).2

  have hWalk : ∀ (s : ℕ) (hs : s < a),
      C'[s + 1]'(by rw [hC'Len]; omega) = (du[s]'hs, v) ∧
      (s = 0 → slabVerts C' 0 h0_C' = {v, u₀, w₀}) ∧
      (∀ hpos : 0 < s,
        slabVerts C' s (by rw [hC'Len]; omega) =
          {v, du[s - 1]'(by omega), du[s]'hs}) := by
    intro s
    induction s with
    | zero =>
      intro hs
      refine ⟨?_, fun _ => hV'0, fun hpos => absurd hpos (Nat.lt_irrefl 0)⟩
      exact hC'1_eq
    | succ s ih =>
      intro hs1
      have hs : s < a := Nat.lt_of_succ_lt hs1
      obtain ⟨hCs1, hVs0, hVsPos⟩ := ih hs
      have hs1_C' : s + 1 < C'.length := by rw [hC'Len]; omega
      have hs2_C' : s + 2 < C'.length := by rw [hC'Len]; omega
      have hs1_mod : ((s + 1) + 1) % C'.length = s + 2 :=
        Nat.mod_eq_of_lt hs2_C'
      obtain ⟨t_cur, ht_cur_K, ht_cur_V⟩ := hC'Span (s + 1) hs1_C'
      have hv_in : v ∈ surfTriVerts t_cur := by
        rw [ht_cur_V]
        dsimp only [slabVerts]
        left; right
        exact (congrArg Prod.snd hCs1).symm
      have hdus_in : du[s]'hs ∈ surfTriVerts t_cur := by
        rw [ht_cur_V]
        dsimp only [slabVerts]
        left; left
        exact (congrArg Prod.fst hCs1).symm
      have hVs1_eq : slabVerts C' (s + 1) hs1_C' = {v, du[s]'hs, du[s + 1]'hs1} := by
        rcases hCore.2.2.2.2.2.2 s hs t_cur ht_cur_K hv_in hdus_in with
          ⟨hs0, hEqL⟩ | ⟨hs_pos, hEqPrev⟩ | ⟨hs1', hEqNext⟩ | ⟨hs_end, _⟩
        · exfalso
          rw [ht_cur_V, ← hVs0 hs0] at hEqL
          have hinj := hV'Inj (s + 1) 0 hs1_C' h0_C' hEqL
          omega
        · exfalso
          have hs_C' : s < C'.length := by rw [hC'Len]; omega
          have hcPrev : ({v, du[s - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le s 1) hs), du[s]'hs} : Set R3) =
              slabVerts C' s hs_C' := (hVsPos hs_pos).symm
          rw [ht_cur_V, hcPrev] at hEqPrev
          have hinj := hV'Inj (s + 1) s hs1_C' hs_C' hEqPrev
          omega
        · rw [← ht_cur_V]
          exact hEqNext
        · exfalso; omega
      have hCs2_eq : C'[s + 2]'hs2_C' = (du[s + 1]'hs1, v) := by
        have hb2 := hCloBnds (C'[s + 2]'hs2_C') (hC'Perm.mem_iff.mp (List.getElem_mem hs2_C'))
        have hc_mod : C'[((s + 1) + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hs1_C')) =
            C'[s + 2]'hs2_C' := hGetCongr C' _ _ hs1_mod
        have hin1 : (C'[s + 2]'hs2_C').1 ∈ ({v, du[s]'hs, du[s + 1]'hs1} : Set R3) := by
          rw [← hVs1_eq]
          dsimp only [slabVerts]
          right; left; rw [hc_mod]
        have hin2 : (C'[s + 2]'hs2_C').2 ∈ ({v, du[s]'hs, du[s + 1]'hs1} : Set R3) := by
          rw [← hVs1_eq]
          dsimp only [slabVerts]
          right; right; rw [hc_mod]; rfl
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hin1 hin2
        have hdus_lt : (du[s]'hs) 2 < v 2 := (hDuBnds _ (List.getElem_mem hs)).2
        have hdus1_lt : (du[s + 1]'hs1) 2 < v 2 := (hDuBnds _ (List.getElem_mem hs1)).2
        have h2_eq : (C'[s + 2]'hs2_C').2 = v := by
          rcases hin2 with hEq | hEq | hEq
          · exact hEq
          · exfalso; rw [hEq] at hb2; linarith [hb2.2.2.2]
          · exfalso; rw [hEq] at hb2; linarith [hb2.2.2.2]
        have h1_eq : (C'[s + 2]'hs2_C').1 = du[s + 1]'hs1 := by
          rcases hin1 with hEq | hEq | hEq
          · exfalso; rw [hEq] at hb2; linarith [hb2.2.2.1]
          · exfalso
            have hPairEq : C'[s + 2]'hs2_C' = C'[s + 1]'hs1_C' := by
              rw [hCs1]; exact Prod.ext hEq h2_eq
            have hidx := (List.Nodup.getElem_inj_iff hC'Nodup).mp hPairEq
            omega
          · exact hEq
        exact Prod.ext h1_eq h2_eq
      refine ⟨hCs2_eq, fun h0 => by omega, fun _ => ?_⟩
      exact hVs1_eq

  have ha_C' : a < C'.length := by rw [hC'Len]; omega
  have ha1_C' : a + 1 < C'.length := by rw [hC'Len]; omega
  have hVa_and_Ca1 :
      slabVerts C' a ha_C' = {v, u_last, w_last} ∧ C'[a + 1]'ha1_C' = e_R := by
    obtain ⟨hCa_raw, hV0_last, hVpos_last⟩ := hWalk (a - 1) hLd
    have hCa : C'[a]'ha_C' = (u_last, v) := by
      have hc : C'[a]'ha_C' = C'[(a - 1) + 1]'(by rw [hC'Len]; omega) :=
        hGetCongr C' _ _ (by omega)
      rw [hc]; exact hCa_raw
    obtain ⟨t_a, ht_a_K, ht_a_V⟩ := hC'Span a ha_C'
    have hv_in : v ∈ surfTriVerts t_a := by
      rw [ht_a_V]; dsimp only [slabVerts]; left; right
      exact (congrArg Prod.snd hCa).symm
    have hdu_in : u_last ∈ surfTriVerts t_a := by
      rw [ht_a_V]; dsimp only [slabVerts]; left; left
      exact (congrArg Prod.fst hCa).symm
    have hVa_eq : slabVerts C' a ha_C' = {v, u_last, w_last} := by
      rcases hCore.2.2.2.2.2.2 (a - 1) hLd t_a ht_a_K hv_in hdu_in with
        ⟨ha0, hEqL⟩ | ⟨ha_pos, hEqPrev⟩ | ⟨hs1', _⟩ | ⟨_, hEqR⟩
      · exfalso
        rw [ht_a_V, ← hV0_last ha0] at hEqL
        have hinj := hV'Inj a 0 ha_C' h0_C' hEqL
        omega
      · exfalso
        have ham1_C' : a - 1 < C'.length := by rw [hC'Len]; omega
        have hcPrev :
            ({v, du[(a - 1) - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le (a - 1) 1) hLd), u_last} : Set R3) =
              slabVerts C' (a - 1) ham1_C' := (hVpos_last ha_pos).symm
        rw [ht_a_V, hcPrev] at hEqPrev
        have hinj := hV'Inj a (a - 1) ha_C' ham1_C' hEqPrev
        omega
      · exfalso; omega
      · rw [← ht_a_V]; exact hEqR
    have hCa1_eq : C'[a + 1]'ha1_C' = e_R := by
      have hb_a1 := hCloBnds (C'[a + 1]'ha1_C') (hC'Perm.mem_iff.mp (List.getElem_mem ha1_C'))
      have ha_mod : (a + 1) % C'.length = a + 1 := Nat.mod_eq_of_lt ha1_C'
      have hc_mod : C'[(a + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ha_C')) =
          C'[a + 1]'ha1_C' := hGetCongr C' _ _ ha_mod
      have hin1 : (C'[a + 1]'ha1_C').1 ∈ ({v, u_last, w_last} : Set R3) := by
        rw [← hVa_eq]; dsimp only [slabVerts]; right; left; rw [hc_mod]
      have hin2 : (C'[a + 1]'ha1_C').2 ∈ ({v, u_last, w_last} : Set R3) := by
        rw [← hVa_eq]; dsimp only [slabVerts]; right; right; rw [hc_mod]; rfl
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hin1 hin2
      have h1_eq : (C'[a + 1]'ha1_C').1 = u_last := by
        rcases hin1 with hEq | hEq | hEq
        · exfalso; rw [hEq] at hb_a1; linarith [hb_a1.2.2.1]
        · exact hEq
        · exfalso; rw [hEq] at hb_a1; linarith [hb_a1.2.2.1]
      have h2_eq : (C'[a + 1]'ha1_C').2 = w_last := by
        rcases hin2 with hEq | hEq | hEq
        · exfalso
          have hPairEq : C'[a + 1]'ha1_C' = C'[a]'ha_C' := by
            rw [hCa]; exact Prod.ext h1_eq hEq
          have hidx := (List.Nodup.getElem_inj_iff hC'Nodup).mp hPairEq
          omega
        · exfalso; rw [hEq] at hb_a1; linarith [hb_a1.2.2.2]
        · exact hEq
      exact Prod.ext h1_eq h2_eq
    exact ⟨hVa_eq, hCa1_eq⟩

  let ext_rest : List (R3 × R3) := C'.drop (a + 2)
  have hC'Decomp : C' = [e_L] ++ du.map (fun u => (u, v)) ++ [e_R] ++ ext_rest := by
    let L_fan : List (R3 × R3) := [e_L] ++ du.map (fun u => (u, v)) ++ [e_R]
    have hTakeEq : C'.take (a + 2) = L_fan := by
      refine List.ext_getElem ?_ ?_
      · rw [List.length_take, hC'Len, min_eq_left ha2_le]
        dsimp only [L_fan, a]
        simp only [List.length_append, List.length_map, List.length_singleton]
        omega
      · intro k hk1 hk2
        rw [List.getElem_take]
        have hk_lt : k < a + 2 := by
          rw [List.length_take, hC'Len, min_eq_left ha2_le] at hk1; exact hk1
        by_cases hk0 : k = 0
        · subst hk0
          rw [hC'0_eq]
          rfl
        · by_cases hka : k ≤ a
          · have hs : k - 1 < a := by omega
            have hcC : C'[k]'(by omega) = C'[(k - 1) + 1]'(by rw [hC'Len]; omega) :=
              hGetCongr C' _ _ (by omega)
            rw [hcC, (hWalk (k - 1) hs).1]
            dsimp only [L_fan]
            have hk_lt1 : k < ([e_L] ++ du.map (fun u => (u, v))).length := by
              simp only [List.length_append, List.length_singleton, List.length_map]; omega
            rw [List.getElem_append_left hk_lt1,
                List.getElem_append_right (by simp only [List.length_singleton]; omega),
                List.getElem_map]
            simp only [List.length_singleton]
          · have hk_end : k = a + 1 := by omega
            subst hk_end
            rw [hVa_and_Ca1.2]
            dsimp only [L_fan]
            have hlen1 : ([e_L] ++ du.map (fun u => (u, v))).length = a + 1 := by
              simp only [List.length_append, List.length_singleton, List.length_map]; dsimp only [a]; omega
            rw [List.getElem_append_right (by omega)]
            exact hGetCongr [e_R] Nat.zero_lt_one _ (by omega)
    calc C' = C'.take (a + 2) ++ C'.drop (a + 2) := (List.take_append_drop (a + 2) C').symm
      _ = L_fan ++ ext_rest := by rw [hTakeEq]
      _ = [e_L] ++ du.map (fun u => (u, v)) ++ [e_R] ++ ext_rest := rfl

  have hExtBounds : ∀ e ∈ ext_rest,
      e.1 ∈ surfVertFinset K ∧ e.2 ∈ surfVertFinset K ∧ e.1 2 ≤ z_lo ∧ v 2 < e.2 2 := by
    intro e he
    have hNodupSplit : ([e_L] ++ du.map (fun u => (u, v)) ++ [e_R]).Nodup ∧
        ext_rest.Nodup ∧
        ∀ x ∈ [e_L] ++ du.map (fun u => (u, v)) ++ [e_R], ∀ y ∈ ext_rest, x ≠ y := by
      have htmp := hC'Nodup
      rw [hC'Decomp] at htmp
      exact List.nodup_append.mp htmp
    have he_in_C' : e ∈ C' := by
      rw [hC'Decomp]; exact List.mem_append_right _ he
    have he_in_Clo : e ∈ C_lo := hC'Perm.mem_iff.mp he_in_C'
    obtain ⟨he1_fin, he2_fin, he1_le, he2_ge⟩ := hCloBnds e he_in_Clo
    have he2_ne_v : e.2 ≠ v := by
      intro hEqv
      have he1_du : e.1 ∈ du := hHitEnd hStar e he_in_Clo hEqv
      have he_in_fan : e ∈ [e_L] ++ du.map (fun u => (u, v)) ++ [e_R] := by
        have he_eta : e = (e.1, v) := Prod.ext rfl hEqv
        rw [he_eta]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨e.1, he1_du, rfl⟩))
      exact hNodupSplit.2.2 e he_in_fan e he rfl
    have he2_ne_z : e.2 2 ≠ v 2 := fun hzeq => he2_ne_v (hUniqueZ e.2 he2_fin v hv hzeq)
    exact ⟨he1_fin, he2_fin, he1_le, lt_of_le_of_ne he2_ge he2_ne_z.symm⟩

  
  let C_hi : List (R3 × R3) := [e_L] ++ uw.map (fun w => (v, w)) ++ [e_R] ++ ext_rest
  let T_dn : List (R3 × R3 × R3) :=
    K.filter (fun t =>
      @decide (∃ (s : ℕ) (hs : s + 1 < a),
        surfTriVerts t = {v, du[s]'(Nat.lt_of_succ_lt hs), du[s + 1]'hs})
        (Classical.propDecidable _))
  let T_hi : List (R3 × R3 × R3) := T_lo ++ T_dn

  have hLenC'Eq : C'.length = a + 2 + ext_rest.length := by
    rw [hC'Decomp]
    dsimp only [a]
    simp only [List.length_append, List.length_map, List.length_singleton]
    omega
  have hLenChiEq : C_hi.length = b + 2 + ext_rest.length := by
    dsimp only [C_hi, b]
    simp only [List.length_append, List.length_map, List.length_singleton]
    omega
  have hChi3 : 3 ≤ C_hi.length := by rw [hLenChiEq]; omega
  have hChi_pos : 0 < C_hi.length := by omega

  have hChiGet0 : C_hi[0]'hChi_pos = e_L := rfl
  have hChiGetMid : ∀ (s : ℕ) (hs : s < b),
      C_hi[s + 1]'(by rw [hLenChiEq]; omega) = (v, uw[s]'hs) := by
    intro s hs
    dsimp only [C_hi]
    have hlt2 : s + 1 < ([e_L] ++ uw.map (fun w => (v, w)) ++ [e_R]).length := by
      simp only [List.length_append, List.length_singleton, List.length_map]; dsimp only [b] at hs; omega
    have hlt1 : s + 1 < ([e_L] ++ uw.map (fun w => (v, w))).length := by
      simp only [List.length_append, List.length_singleton, List.length_map]; dsimp only [b] at hs; omega
    rw [List.getElem_append_left hlt2, List.getElem_append_left hlt1,
        List.getElem_append_right (by simp only [List.length_singleton]; omega),
        List.getElem_map]
    exact congrArg (Prod.mk v) (hGetCongr uw _ _ (by simp only [List.length_singleton]; omega))
  have hChiGetR : C_hi[b + 1]'(by rw [hLenChiEq]; omega) = e_R := by
    dsimp only [C_hi]
    have hlt2 : b + 1 < ([e_L] ++ uw.map (fun w => (v, w)) ++ [e_R]).length := by
      simp only [List.length_append, List.length_singleton, List.length_map]; dsimp only [b]; omega
    have hlen1 : ([e_L] ++ uw.map (fun w => (v, w))).length = b + 1 := by
      simp only [List.length_append, List.length_singleton, List.length_map]; dsimp only [b]; omega
    rw [List.getElem_append_left hlt2, List.getElem_append_right (by omega)]
    exact hGetCongr [e_R] _ Nat.zero_lt_one (by omega)
  have hChiGetExt : ∀ (q : ℕ) (hq : q < ext_rest.length),
      C_hi[b + 2 + q]'(by rw [hLenChiEq]; omega) = ext_rest[q]'hq := by
    intro q hq
    dsimp only [C_hi]
    have hlen_pre : ([e_L] ++ uw.map (fun w => (v, w)) ++ [e_R]).length = b + 2 := by
      simp only [List.length_append, List.length_singleton, List.length_map]; dsimp only [b]; omega
    have hge : ([e_L] ++ uw.map (fun w => (v, w)) ++ [e_R]).length ≤ b + 2 + q := by omega
    rw [List.getElem_append_right hge]
    exact hGetCongr ext_rest _ _ (by omega)
  have hC'GetExt : ∀ (q : ℕ) (hq : q < ext_rest.length),
      C'[a + 2 + q]'(by rw [hLenC'Eq]; omega) = ext_rest[q]'hq := by
    intro q hq
    dsimp only [ext_rest]
    rw [List.getElem_drop]

  have hZone4Match : ∀ (q : ℕ) (hq : q ≤ ext_rest.length),
      C_hi[b + 1 + q]'(by rw [hLenChiEq]; omega) =
        C'[a + 1 + q]'(by rw [hLenC'Eq]; omega) ∧
      C_hi[(b + 1 + q + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos) =
        C'[(a + 1 + q + 1) % C'.length]'(Nat.mod_lt _ h0_C') := by
    intro q hq
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos q with rfl | hq_pos
      · simp only [Nat.add_zero]
        rw [hChiGetR, hVa_and_Ca1.2]
      · have hq1 : q - 1 < ext_rest.length := by omega
        have hc1 : C_hi[b + 1 + q]'(by rw [hLenChiEq]; omega) =
            C_hi[b + 2 + (q - 1)]'(by rw [hLenChiEq]; omega) := hGetCongr C_hi _ _ (by omega)
        have hc2 : C'[a + 1 + q]'(by rw [hLenC'Eq]; omega) =
            C'[a + 2 + (q - 1)]'(by rw [hLenC'Eq]; omega) := hGetCongr C' _ _ (by omega)
        rw [hc1, hc2, hChiGetExt (q - 1) hq1, hC'GetExt (q - 1) hq1]
    · by_cases hq_lt : q < ext_rest.length
      · have hm1 : (b + 1 + q + 1) % C_hi.length = b + 2 + q := by
          rw [Nat.mod_eq_of_lt (by rw [hLenChiEq]; omega)]; omega
        have hm2 : (a + 1 + q + 1) % C'.length = a + 2 + q := by
          rw [Nat.mod_eq_of_lt (by rw [hLenC'Eq]; omega)]; omega
        have hc1 : C_hi[(b + 1 + q + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos) =
            C_hi[b + 2 + q]'(by rw [hLenChiEq]; omega) := hGetCongr C_hi _ _ hm1
        have hc2 : C'[(a + 1 + q + 1) % C'.length]'(Nat.mod_lt _ h0_C') =
            C'[a + 2 + q]'(by rw [hLenC'Eq]; omega) := hGetCongr C' _ _ hm2
        rw [hc1, hc2, hChiGetExt q hq_lt, hC'GetExt q hq_lt]
      · have hq_eq : q = ext_rest.length := by omega
        have hm1 : (b + 1 + q + 1) % C_hi.length = 0 := by
          rw [show b + 1 + q + 1 = C_hi.length by rw [hLenChiEq]; omega, Nat.mod_self]
        have hm2 : (a + 1 + q + 1) % C'.length = 0 := by
          rw [show a + 1 + q + 1 = C'.length by rw [hLenC'Eq]; omega, Nat.mod_self]
        have hc1 : C_hi[(b + 1 + q + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos) =
            C_hi[0]'hChi_pos := hGetCongr C_hi _ _ hm1
        have hc2 : C'[(a + 1 + q + 1) % C'.length]'(Nat.mod_lt _ h0_C') =
            C'[0]'h0_C' := hGetCongr C' _ _ hm2
        rw [hc1, hc2, hChiGet0, hC'0_eq]

  have hChiZones :
      (slabVerts C_hi 0 hChi_pos = {v, u₀, w₀} ∧
       (C_hi[0]'hChi_pos).2 = (C_hi[(0 + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos)).2) ∧
      (∀ (s : ℕ) (hs : s + 1 < b),
        let hi : s + 1 < C_hi.length := by rw [hLenChiEq]; omega
        slabVerts C_hi (s + 1) hi = {v, uw[s]'(Nat.lt_of_succ_lt hs), uw[s + 1]'hs} ∧
        (C_hi[s + 1]'hi).1 = (C_hi[(s + 1 + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos)).1) ∧
      (let hb_lt : b < C_hi.length := by rw [hLenChiEq]; omega
       slabVerts C_hi b hb_lt = {v, u_last, w_last} ∧
       (C_hi[b]'hb_lt).2 = (C_hi[(b + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos)).2) ∧
      (∀ (q : ℕ) (hq : q ≤ ext_rest.length),
        let hi : b + 1 + q < C_hi.length := by rw [hLenChiEq]; omega
        let hr : a + 1 + q < C'.length := by rw [hLenC'Eq]; omega
        slabVerts C_hi (b + 1 + q) hi = slabVerts C' (a + 1 + q) hr) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1_lt : 1 < C_hi.length := by omega
      have hm1 : (0 + 1) % C_hi.length = 1 := Nat.mod_eq_of_lt h1_lt
      have hc1 : C_hi[(0 + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos) =
          C_hi[0 + 1]'(by rw [hLenChiEq]; omega) := hGetCongr C_hi _ _ hm1
      dsimp only [slabVerts]
      rw [hChiGet0, hc1, hChiGetMid 0 h0u]
      exact ⟨hQuadSet1 u₀ w₀ v, rfl⟩
    · intro s hs
      have hi : s + 1 < C_hi.length := by rw [hLenChiEq]; omega
      have hs2_lt : s + 2 < C_hi.length := by rw [hLenChiEq]; omega
      have hm : (s + 1 + 1) % C_hi.length = (s + 1) + 1 := Nat.mod_eq_of_lt hs2_lt
      have hc : C_hi[(s + 1 + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos) =
          C_hi[(s + 1) + 1]'(by rw [hLenChiEq]; omega) := hGetCongr C_hi _ _ hm
      dsimp only [slabVerts]
      rw [hChiGetMid s (Nat.lt_of_succ_lt hs), hc, hChiGetMid (s + 1) hs]
      exact ⟨hQuadSet2 v _ _, rfl⟩
    · have hb_lt : b < C_hi.length := by rw [hLenChiEq]; omega
      have hb1_lt : b + 1 < C_hi.length := by rw [hLenChiEq]; omega
      have hm : (b + 1) % C_hi.length = b + 1 := Nat.mod_eq_of_lt hb1_lt
      have hc_b : C_hi[b]'hb_lt = C_hi[(b - 1) + 1]'(by rw [hLenChiEq]; omega) :=
        hGetCongr C_hi _ _ (by omega)
      have hc_b1 : C_hi[(b + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos) =
          C_hi[b + 1]'hb1_lt := hGetCongr C_hi _ _ hm
      dsimp only [slabVerts]
      rw [hc_b, hChiGetMid (b - 1) hLu, hc_b1, hChiGetR]
      exact ⟨hQuadSet3 v u_last w_last, rfl⟩
    · intro q hq
      obtain ⟨hEq0, hEq1⟩ := hZone4Match q hq
      dsimp only [slabVerts]
      rw [hEq0, hEq1]

  have hChiNodup : C_hi.Nodup := by
    let A := uw.map (fun w => (v, w))
    let B := [e_L] ++ ([e_R] ++ ext_rest)
    have hANodup : A.Nodup := hNodupUw.map (fun w₁ w₂ h => (Prod.mk.inj h).2)
    have hSubB : List.Sublist B C' := by
      rw [hC'Decomp, List.append_assoc ([e_L] ++ du.map (fun u => (u, v))) [e_R] ext_rest]
      exact List.Sublist.append (List.sublist_append_left [e_L] _) (List.Sublist.refl _)
    have hBNodup : B.Nodup := hC'Nodup.sublist hSubB
    have hABNodup : (A ++ B).Nodup := by
      rw [List.nodup_append]
      refine ⟨hANodup, hBNodup, ?_⟩
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
      have hy1_lt : y.1 2 < v 2 := by
        dsimp only [B] at hy
        rcases List.mem_append.mp hy with h1 | h23
        · rw [List.mem_singleton] at h1; rw [h1]; exact hu₀_lt
        · rcases List.mem_append.mp h23 with h2 | h3
          · rw [List.mem_singleton] at h2; rw [h2]; exact huL_lt
          · linarith [(hExtBounds y h3).2.2.1]
      have hv_eq : v = y.1 := (Prod.mk.inj hxy).1
      rw [← hv_eq] at hy1_lt
      linarith
    have hPermChi : C_hi.Perm (A ++ B) := by
      have hEqChi : C_hi = ([e_L] ++ A) ++ ([e_R] ++ ext_rest) := by
        dsimp only [C_hi, A]; simp only [List.append_assoc]
      have hEqAB : A ++ B = (A ++ [e_L]) ++ ([e_R] ++ ext_rest) := by
        dsimp only [B]; simp only [List.append_assoc]
      rw [hEqChi, hEqAB]
      exact List.perm_append_comm.append_right ([e_R] ++ ext_rest)
    exact hPermChi.nodup_iff.mpr hABNodup

  have hChiBnds : ∀ e ∈ C_hi,
      e.1 ∈ surfVertFinset K ∧ e.2 ∈ surfVertFinset K ∧ e.1 2 ≤ v 2 ∧ z_next ≤ e.2 2 := by
    intro e he
    dsimp only [C_hi] at he
    rcases List.mem_append.mp he with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · rw [List.mem_singleton] at h1; rw [h1]
          have hu_fin := (hDuBnds u₀ (List.getElem_mem h0d)).1
          have hw_fin := (hUwBnds w₀ (List.getElem_mem h0u)).1
          exact ⟨hu_fin, hw_fin, le_of_lt hu₀_lt, hGapHi w₀ hw_fin hw₀_gt⟩
        · rcases List.mem_map.mp h2 with ⟨w, hw, rfl⟩
          obtain ⟨hw_fin, hw_gt⟩ := hUwBnds w hw
          exact ⟨hv, hw_fin, le_rfl, hGapHi w hw_fin hw_gt⟩
      · rw [List.mem_singleton] at h3; rw [h3]
        have hu_fin := (hDuBnds u_last (List.getElem_mem hLd)).1
        have hw_fin := (hUwBnds w_last (List.getElem_mem hLu)).1
        exact ⟨hu_fin, hw_fin, le_of_lt huL_lt, hGapHi w_last hw_fin hwL_gt⟩
    · obtain ⟨he1_fin, he2_fin, he1_le, he2_gt⟩ := hExtBounds e h4
      exact ⟨he1_fin, he2_fin, by linarith, hGapHi e.2 he2_fin he2_gt⟩

  have hChiAdj : ∀ i : Fin C_hi.length,
      let e₀ := C_hi[i.val]'i.isLt
      let e₁ := C_hi[(i.val + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos)
      (e₀.1 = e₁.1 ∨ e₀.2 = e₁.2) ∧
      ∃ t ∈ K, surfTriVerts t = ({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2} := by
    intro i
    dsimp only
    have hi_len : i.val < b + 2 + ext_rest.length := by rw [← hLenChiEq]; exact i.isLt
    by_cases hi0 : i.val = 0
    · have hc0 : C_hi[i.val]'i.isLt = C_hi[0]'hChi_pos := hGetCongr C_hi _ _ hi0
      have hc1 : C_hi[(i.val + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos) =
          C_hi[(0 + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos) :=
        hGetCongr C_hi _ _ (by rw [hi0])
      rw [hc0, hc1]
      refine ⟨Or.inr hChiZones.1.2, ?_⟩
      change ∃ t ∈ K, surfTriVerts t = slabVerts C_hi 0 hChi_pos
      rw [hChiZones.1.1]
      exact hCore.2.1
    · by_cases hib : i.val < b
      · let s := i.val - 1
        have hs : s + 1 < b := by omega
        have hc0 : C_hi[i.val]'i.isLt = C_hi[s + 1]'(by rw [hLenChiEq]; omega) :=
          hGetCongr C_hi _ _ (by omega)
        have hc1 : C_hi[(i.val + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos) =
            C_hi[(s + 1 + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos) :=
          hGetCongr C_hi _ _ (by congr 1; omega)
        rw [hc0, hc1]
        refine ⟨Or.inl (hChiZones.2.1 s hs).2, ?_⟩
        change ∃ t ∈ K, surfTriVerts t = slabVerts C_hi (s + 1) _
        rw [(hChiZones.2.1 s hs).1]
        exact hCore.2.2.2.2.1 s hs
      · by_cases hi_eq_b : i.val = b
        · have hb_lt : b < C_hi.length := by rw [hLenChiEq]; omega
          have hc0 : C_hi[i.val]'i.isLt = C_hi[b]'hb_lt := hGetCongr C_hi _ _ hi_eq_b
          have hc1 : C_hi[(i.val + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos) =
              C_hi[(b + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos) :=
            hGetCongr C_hi _ _ (by rw [hi_eq_b])
          rw [hc0, hc1]
          refine ⟨Or.inr hChiZones.2.2.1.2, ?_⟩
          change ∃ t ∈ K, surfTriVerts t = slabVerts C_hi b hb_lt
          rw [hChiZones.2.2.1.1]
          exact hCore.2.2.1
        · let q := i.val - (b + 1)
          have hq : q ≤ ext_rest.length := by omega
          have hi_q : i.val = b + 1 + q := by omega
          obtain ⟨hEq0, hEq1⟩ := hZone4Match q hq
          have hc0 : C_hi[i.val]'i.isLt = C_hi[b + 1 + q]'(by rw [hLenChiEq]; omega) :=
            hGetCongr C_hi _ _ hi_q
          have hc1 : C_hi[(i.val + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos) =
              C_hi[(b + 1 + q + 1) % C_hi.length]'(Nat.mod_lt _ hChi_pos) :=
            hGetCongr C_hi _ _ (by rw [hi_q])
          rw [hc0, hc1, hEq0, hEq1]
          let r := a + 1 + q
          have hr_C' : r < C'.length := by rw [hLenC'Eq]; omega
          have hr_M : r < M := Nat.lt_of_lt_of_eq hr_C' hC'Len
          have hC'0_r : C'[r]'hr_C' = C_lo[(i₀.val + r) % M]'(Nat.mod_lt _ hM_pos) :=
            hC'Get r hr_C'
          have hC'1_r : C'[(r + 1) % C'.length]'(Nat.mod_lt _ h0_C') =
              C_lo[((i₀.val + r) % M + 1) % M]'(Nat.mod_lt _ hM_pos) := by
            rw [hC'Get ((r + 1) % C'.length) (Nat.mod_lt _ h0_C')]
            refine hGetCongr C_lo _ _ ?_
            rw [hC'Len]
            exact hModShiftStep i₀.isLt hr_M
          rw [hC'0_r, hC'1_r]
          exact hCloAdj ⟨(i₀.val + r) % M, Nat.mod_lt _ hM_pos⟩

  have hTdnIff : ∀ t : R3 × R3 × R3,
      t ∈ T_dn ↔
        t ∈ K ∧ ∃ (s : ℕ) (hs : s + 1 < a),
          surfTriVerts t = {v, du[s]'(Nat.lt_of_succ_lt hs), du[s + 1]'hs} := by
    intro t
    dsimp only [T_dn]
    rw [List.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _)]

  have hThiBnds : ∀ t ∈ T_hi, t ∈ K ∧ ∀ w ∈ surfTriVerts t, w 2 ≤ v 2 := by
    intro t ht
    rcases List.mem_append.mp ht with htLo | htDn
    · obtain ⟨htK, htw⟩ := hTloBnds t htLo
      exact ⟨htK, fun w hw => le_trans (htw w hw) (le_of_lt hz_lo)⟩
    · obtain ⟨htK, s, hs, htV⟩ := (hTdnIff t).mp htDn
      refine ⟨htK, ?_⟩
      intro w hw
      rw [htV] at hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt (hDuBnds _ (List.getElem_mem (Nat.lt_of_succ_lt hs))).2
      · exact le_of_lt (hDuBnds _ (List.getElem_mem hs)).2

  let IsUpFanTri : R3 × R3 × R3 → Prop := fun t =>
    t ∈ K ∧ ∃ (s : ℕ) (hs : s + 1 < b),
      surfTriVerts t = {v, uw[s]'(Nat.lt_of_succ_lt hs), uw[s + 1]'hs}

  have hVisIff : ∀ t : R3 × R3 × R3,
      InTubeVisited K T_hi C_hi t ↔ InTubeVisited K T_lo C_lo t ∨ IsUpFanTri t := by
    intro t
    constructor
    · rintro (htThi | ⟨htK, i, htSlabHi⟩)
      · rcases List.mem_append.mp htThi with htLo | htDn
        · exact Or.inl (Or.inl htLo)
        · obtain ⟨htK, s, hs, htV⟩ := (hTdnIff t).mp htDn
          exact Or.inl (hStarVis (du[s]'(Nat.lt_of_succ_lt hs))
            (List.getElem_mem (Nat.lt_of_succ_lt hs)) t htK
            (by rw [htV]; exact Or.inr (Or.inl rfl)))
      · have hi_len : i.val < b + 2 + ext_rest.length := by rw [← hLenChiEq]; exact i.isLt
        change surfTriVerts t = slabVerts C_hi i.val i.isLt at htSlabHi
        by_cases hi0 : i.val = 0
        · left; right
          rw [hSlabLoIffC']
          refine ⟨htK, 0, h0_C', ?_⟩
          rw [htSlabHi, hSlabCongr C_hi _ hChi_pos hi0, hChiZones.1.1, hV'0]
        · by_cases hib : i.val < b
          · right
            let s := i.val - 1
            have hs : s + 1 < b := by omega
            refine ⟨htK, s, hs, ?_⟩
            have hi_eq : i.val = s + 1 := by omega
            rw [htSlabHi, hSlabCongr C_hi _ (by rw [hLenChiEq]; omega) hi_eq,
                (hChiZones.2.1 s hs).1]
          · by_cases hi_eq_b : i.val = b
            · left; right
              rw [hSlabLoIffC']
              refine ⟨htK, a, ha_C', ?_⟩
              rw [htSlabHi, hSlabCongr C_hi _ (by rw [hLenChiEq]; omega) hi_eq_b,
                  hChiZones.2.2.1.1, hVa_and_Ca1.1]
            · left; right
              rw [hSlabLoIffC']
              let q := i.val - (b + 1)
              have hq : q ≤ ext_rest.length := by omega
              have hi_q : i.val = b + 1 + q := by omega
              refine ⟨htK, a + 1 + q, by rw [hLenC'Eq]; omega, ?_⟩
              rw [htSlabHi, hSlabCongr C_hi _ (by rw [hLenChiEq]; omega) hi_q,
                  hChiZones.2.2.2 q hq]
    · rintro ((htLo | hSlabLo) | ⟨htK, s, hs, htUp⟩)
      · exact Or.inl (List.mem_append_left _ htLo)
      · obtain ⟨htK, r, hr, htV⟩ := (hSlabLoIffC' t).mp hSlabLo
        have hr_len : r < a + 2 + ext_rest.length := by rw [← hLenC'Eq]; exact hr
        by_cases hr0 : r = 0
        · right
          refine ⟨htK, ⟨0, hChi_pos⟩, ?_⟩
          change surfTriVerts t = slabVerts C_hi 0 hChi_pos
          rw [htV, hSlabCongr C' _ h0_C' hr0, hV'0, hChiZones.1.1]
        · by_cases hra : r < a
          · left
            apply List.mem_append_right
            rw [hTdnIff]
            have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
            let s := r - 1
            have hs : s + 1 < a := by omega
            refine ⟨htK, s, hs, ?_⟩
            rw [htV, (hWalk r hra).2.2 hr_pos]
            have hc : du[r]'hra = du[s + 1]'hs := hGetCongr du _ _ (by omega)
            rw [hc]
          · by_cases hr_eq_a : r = a
            · right
              have hb_lt : b < C_hi.length := by rw [hLenChiEq]; omega
              refine ⟨htK, ⟨b, hb_lt⟩, ?_⟩
              change surfTriVerts t = slabVerts C_hi b hb_lt
              rw [htV, hSlabCongr C' _ ha_C' hr_eq_a, hVa_and_Ca1.1, hChiZones.2.2.1.1]
            · right
              let q := r - (a + 1)
              have hq : q ≤ ext_rest.length := by omega
              have hr_q : r = a + 1 + q := by omega
              have hi_lt : b + 1 + q < C_hi.length := by rw [hLenChiEq]; omega
              refine ⟨htK, ⟨b + 1 + q, hi_lt⟩, ?_⟩
              change surfTriVerts t = slabVerts C_hi (b + 1 + q) hi_lt
              rw [htV, hSlabCongr C' _ (by rw [hLenC'Eq]; omega) hr_q,
                  ← hChiZones.2.2.2 q hq]
      · right
        have hi_lt : s + 1 < C_hi.length := by rw [hLenChiEq]; omega
        refine ⟨htK, ⟨s + 1, hi_lt⟩, ?_⟩
        change surfTriVerts t = slabVerts C_hi (s + 1) hi_lt
        rw [htUp, (hChiZones.2.1 s hs).1]

  have hFullStarV : ∀ t ∈ K, v ∈ surfTriVerts t → InTubeVisited K T_hi C_hi t := by
    intro t ht hv_in
    rcases hCore.2.2.2.2.2.1 t ht hv_in with hL | hR | ⟨s, hs, hDn⟩ | ⟨s, hs, hUp⟩
    · right
      refine ⟨ht, ⟨0, hChi_pos⟩, ?_⟩
      change surfTriVerts t = slabVerts C_hi 0 hChi_pos
      rw [hL, hChiZones.1.1]
    · right
      have hb_lt : b < C_hi.length := by rw [hLenChiEq]; omega
      refine ⟨ht, ⟨b, hb_lt⟩, ?_⟩
      change surfTriVerts t = slabVerts C_hi b hb_lt
      rw [hR, hChiZones.2.2.1.1]
    · left
      apply List.mem_append_right
      rw [hTdnIff]
      exact ⟨ht, s, hs, hDn⟩
    · exact (hVisIff t).mpr (Or.inr ⟨ht, s, hs, hUp⟩)

  have hThiStar : ∀ t₀ : R3 × R3 × R3, InTubeVisited K T_hi C_hi t₀ →
      ∀ w ∈ surfTriVerts t₀, w 2 ≤ v 2 →
        ∀ t ∈ K, w ∈ surfTriVerts t → InTubeVisited K T_hi C_hi t := by
    intro t₀ hVis₀ w hw_t₀ hw_le t ht hw_t
    by_cases hwv : w = v
    · subst hwv
      exact hFullStarV t ht hw_t
    · have ht₀_K : t₀ ∈ K := by
        rcases hVis₀ with htThi | ⟨htK, _⟩
        · exact (hThiBnds t₀ htThi).1
        · exact htK
      have hw_fin : w ∈ surfVertFinset K := hTriVertInFinset t₀ ht₀_K w hw_t₀
      have hw_ne_z : w 2 ≠ v 2 := fun hzeq => hwv (hUniqueZ w hw_fin v hv hzeq)
      have hw_lt : w 2 < v 2 := lt_of_le_of_ne hw_le hw_ne_z
      have hw_le_zlo : w 2 ≤ z_lo := hGapLo w hw_fin hw_lt
      rcases (hVisIff t₀).mp hVis₀ with hVisLo₀ | ⟨_, s, hs, htUp₀⟩
      · exact (hVisIff t).mpr (Or.inl (hTloStar t₀ hVisLo₀ w hw_t₀ hw_le_zlo t ht hw_t))
      · exfalso
        rw [htUp₀] at hw_t₀
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw_t₀
        rcases hw_t₀ with rfl | rfl | rfl
        · linarith
        · linarith [(hUwBnds _ (List.getElem_mem (Nat.lt_of_succ_lt hs))).2]
        · linarith [(hUwBnds _ (List.getElem_mem hs)).2]

  have hTubeHi : PartialReebTubeAt K (v 2) z_next T_hi C_hi :=
    ⟨hz_next, hChi3, hChiNodup, hChiBnds, hChiAdj, hThiBnds, hThiStar⟩

  have hSplitOut : VertexLinkSplitAt v C_lo C_hi := by
    refine ⟨i₀.val, 0, e_L, e_R, du, uw, ext_rest,
      i₀.isLt, hChi_pos, heL_ne_eR, hu₀_lt, hw₀_gt, huL_lt, hwL_gt,
      ha1, fun u hu => (hDuBnds u hu).2,
      hb1, fun w hw => (hUwBnds w hw).2,
      fun e he => ⟨by linarith [(hExtBounds e he).2.2.1], (hExtBounds e he).2.2.2⟩,
      hC'Decomp, ?_⟩
    dsimp only [rotEdgeList]
    rw [List.drop_zero, List.take_zero, List.append_nil]

  refine ⟨T_hi, C_hi, hTubeHi, hSplitOut, ?_, ?_⟩
  · intro t hVisLo
    exact (hVisIff t).mpr (Or.inl hVisLo)
  · intro t hVisHi hNotLo w hw
    rcases (hVisIff t).mp hVisHi with hVisLo | ⟨_, s, hs, htUp⟩
    · exact absurd hVisLo hNotLo
    · rw [htUp] at hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt (hUwBnds _ (List.getElem_mem (Nat.lt_of_succ_lt hs))).2
      · exact le_of_lt (hUwBnds _ (List.getElem_mem hs)).2

