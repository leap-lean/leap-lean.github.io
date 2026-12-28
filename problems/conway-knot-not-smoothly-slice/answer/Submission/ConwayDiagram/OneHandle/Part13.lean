import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part12

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ortho_join_proj_int_vert_punctured_disk : ∀ (W_core : Set R3) (stars_base : List (R3 × List R3)) (S_raw : List AnnTri3),
      S_raw = stars_base.flatMap (fun s => pullbackStarTris s.1 s.2) →
      (∀ t₁ ∈ S_raw, ∀ t₂ ∈ S_raw,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) →
      HasLocalJoinRayData W_core (annSurfCarrier S_raw) stars_base →
      ∀ q ∈ annSurfVerts S_raw,
        q ∉ stars_base.map Prod.fst →
        q ∈ interior W_core →
        ∃ Z_q : Set R3,
          IsPreconnected Z_q ∧
          (∀ t ∈ S_raw, q ∉ ({t.1, t.2.1, t.2.2} : Set R3) → Disjoint Z_q (annTriSet t)) ∧
          Z_q ⊆ annSurfCarrier S_raw \ {q} ∧
          (∀ t ∈ S_raw, q ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
            (Z_q ∩ (annTriSet t \ {q})).Nonempty) :=
by
  classical
  intro W_core stars_base S_raw hSraw hSimp hJoin q hq_verts hq_not_b hq_int
  have hInner : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have r3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hmk0 : ∀ a b c : ℝ, BraidClosure.mkR3 a b c 0 = a :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hmk1 : ∀ a b c : ℝ, BraidClosure.mkR3 a b c 1 = b :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hmk2 : ∀ a b c : ℝ, BraidClosure.mkR3 a b c 2 = c :=
    fun a b c => by simp [BraidClosure.mkR3]

  
  have hCompCarrier : ∀ L : List AnnTri3, IsCompact (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
      have hEmpty : annSurfCarrier [] = ∅ := by
        ext y
        simp [annSurfCarrier]
      rw [hEmpty]
      exact isCompact_empty
    | cons t ts ih =>
      have hCons : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y
        simp [annSurfCarrier]
      rw [hCons]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
      exact (Set.Finite.isCompact_convexHull ℝ hFin).union ih

  
  have hq_t0_ex : ∃ t₀ ∈ S_raw, q ∈ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) := by
    have hmem : q ∈ S_raw.flatMap (fun t => [t.1, t.2.1, t.2.2]) :=
      (@List.mem_dedup _ (Classical.decEq R3) _ _).mp hq_verts
    rcases List.mem_flatMap.mp hmem with ⟨t₀, ht₀, hq_list⟩
    refine ⟨t₀, ht₀, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_list
    rcases hq_list with rfl | rfl | rfl <;> simp
  obtain ⟨t₀, ht₀, hq_in_t₀⟩ := hq_t0_ex
  have hq_t₀_tri : q ∈ annTriSet t₀ := subset_convexHull ℝ _ hq_in_t₀
  have hq_car : q ∈ annSurfCarrier S_raw := ⟨t₀, ht₀, hq_t₀_tri⟩

  have hq_ne_b : ∀ t ∈ S_raw, q ≠ t.1 := by
    intro t ht hEq
    rw [hSraw, List.mem_flatMap] at ht
    rcases ht with ⟨s, hs, ht_star⟩
    dsimp only [pullbackStarTris] at ht_star
    rcases List.mem_map.mp ht_star with ⟨j, _, hj_eq⟩
    have ht1 : t.1 = s.1 := (congrArg Prod.fst hj_eq).symm
    apply hq_not_b
    rw [hEq, ht1]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩

  
  obtain ⟨d_q, ε_q, hd_nz, hε_pos, hRayInj, hDet3, hLift⟩ := hJoin q hq_car
  have hd_self_pos : 0 < inner ℝ d_q d_q := by
    by_contra hnot
    have hle : inner ℝ d_q d_q ≤ 0 := le_of_not_gt hnot
    rw [hInner] at hle
    have h0 : d_q 0 = 0 := by nlinarith [sq_nonneg (d_q 0), sq_nonneg (d_q 1), sq_nonneg (d_q 2)]
    have h1 : d_q 1 = 0 := by nlinarith [sq_nonneg (d_q 0), sq_nonneg (d_q 1), sq_nonneg (d_q 2)]
    have h2 : d_q 2 = 0 := by nlinarith [sq_nonneg (d_q 0), sq_nonneg (d_q 1), sq_nonneg (d_q 2)]
    exact hd_nz (r3_ext h0 h1 h2)

  
  let e₁ : R3 :=
    if d_q 0 ≠ 0 ∨ d_q 1 ≠ 0 then
      BraidClosure.mkR3 (-d_q 1) (d_q 0) 0
    else
      BraidClosure.mkR3 0 (-d_q 2) (d_q 1)
  let e₂ : R3 := crossR3 e₁ d_q
  let κ_q : ℝ := inner ℝ e₁ e₁

  have he₁_props : 0 < κ_q ∧ inner ℝ e₁ d_q = 0 := by
    by_cases hbr : d_q 0 ≠ 0 ∨ d_q 1 ≠ 0
    · have he₁_eq : e₁ = BraidClosure.mkR3 (-d_q 1) (d_q 0) 0 := by simp [e₁, hbr]
      have hc0 : e₁ 0 = -d_q 1 := by rw [he₁_eq, hmk0]
      have hc1 : e₁ 1 = d_q 0 := by rw [he₁_eq, hmk1]
      have hc2 : e₁ 2 = 0 := by rw [he₁_eq, hmk2]
      refine ⟨?_, ?_⟩
      · dsimp only [κ_q]
        rw [hInner, hc0, hc1, hc2]
        rcases hbr with h0 | h1
        · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (d_q 1)]
        · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (d_q 0)]
      · rw [hInner, hc0, hc1, hc2]
        ring
    · have he₁_eq : e₁ = BraidClosure.mkR3 0 (-d_q 2) (d_q 1) := by simp [e₁, hbr]
      have hd0 : d_q 0 = 0 := Classical.not_not.mp (fun h => hbr (Or.inl h))
      have hd1 : d_q 1 = 0 := Classical.not_not.mp (fun h => hbr (Or.inr h))
      have hd2 : d_q 2 ≠ 0 := by
        intro hd2_eq
        exact hd_nz (r3_ext hd0 hd1 hd2_eq)
      have hc0 : e₁ 0 = 0 := by rw [he₁_eq, hmk0]
      have hc1 : e₁ 1 = -d_q 2 := by rw [he₁_eq, hmk1]
      have hc2 : e₁ 2 = d_q 1 := by rw [he₁_eq, hmk2]
      refine ⟨?_, ?_⟩
      · dsimp only [κ_q]
        rw [hInner, hc0, hc1, hc2]
        nlinarith [sq_pos_of_ne_zero hd2, sq_nonneg (d_q 1)]
      · rw [hInner, hc0, hc1, hc2]
        ring
  have hκ_pos : 0 < κ_q := he₁_props.1
  have he₁_orth : inner ℝ e₁ d_q = 0 := he₁_props.2

  have he₂0 : e₂ 0 = e₁ 1 * d_q 2 - e₁ 2 * d_q 1 := hmk0 _ _ _
  have he₂1 : e₂ 1 = e₁ 2 * d_q 0 - e₁ 0 * d_q 2 := hmk1 _ _ _
  have he₂2 : e₂ 2 = e₁ 0 * d_q 1 - e₁ 1 * d_q 0 := hmk2 _ _ _

  have he₁_e₂ : inner ℝ e₁ e₂ = 0 := by rw [hInner, he₂0, he₂1, he₂2]; ring
  have he₂_e₁ : inner ℝ e₂ e₁ = 0 := by rw [hInner, he₂0, he₂1, he₂2]; ring
  have he₂_d : inner ℝ e₂ d_q = 0 := by rw [hInner, he₂0, he₂1, he₂2]; ring
  have he₂_self : inner ℝ e₂ e₂ = κ_q * inner ℝ d_q d_q := by
    have hLag : inner ℝ e₂ e₂ + (inner ℝ e₁ d_q) ^ 2 = inner ℝ e₁ e₁ * inner ℝ d_q d_q := by
      rw [hInner e₂ e₂, hInner e₁ d_q, hInner e₁ e₁, hInner d_q d_q, he₂0, he₂1, he₂2]
      ring
    dsimp only [κ_q]
    rw [he₁_orth] at hLag
    linarith
  have he₂_pos : 0 < inner ℝ e₂ e₂ := by
    rw [he₂_self]
    exact mul_pos hκ_pos hd_self_pos

  let π_q : R3 → ℝ × ℝ := fun y => (inner ℝ e₁ (y - q), inner ℝ e₂ (y - q))
  let ι_q : ℝ × ℝ → R3 := fun u =>
    q + (u.1 / κ_q) • e₁ + (u.2 / inner ℝ e₂ e₂) • e₂

  have hCont_π : Continuous π_q :=
    (continuous_const.inner (continuous_id.sub continuous_const)).prodMk
      (continuous_const.inner (continuous_id.sub continuous_const))
  have hπ_q0 : π_q q = (0, 0) := by simp [π_q]
  have hπ_aff : ∀ (y₁ y₂ : R3) (α β : ℝ), α + β = 1 →
      π_q (α • y₁ + β • y₂) = α • π_q y₁ + β • π_q y₂ := by
    intro y₁ y₂ α β hαβ
    have hsub : (α • y₁ + β • y₂) - q = α • (y₁ - q) + β • (y₂ - q) := by
      calc (α • y₁ + β • y₂) - q
          = (α • y₁ + β • y₂) - (1 : ℝ) • q := by rw [one_smul]
        _ = (α • y₁ + β • y₂) - (α + β) • q := by rw [hαβ]
        _ = α • (y₁ - q) + β • (y₂ - q) := by rw [add_smul, smul_sub, smul_sub]; abel
    ext <;> dsimp only [π_q] <;>
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right] <;> rfl

  have hπ_fiber : ∀ y₁ y₂ : R3, π_q y₁ = π_q y₂ → ∃ lam : ℝ, y₂ - y₁ = lam • d_q := by
    intro y₁ y₂ hEq
    let v : R3 := y₂ - y₁
    have hv_sub : v = (y₂ - q) - (y₁ - q) := (sub_sub_sub_cancel_right y₂ y₁ q).symm
    have hEq1 : inner ℝ e₁ (y₁ - q) = inner ℝ e₁ (y₂ - q) := congrArg Prod.fst hEq
    have hEq2 : inner ℝ e₂ (y₁ - q) = inner ℝ e₂ (y₂ - q) := congrArg Prod.snd hEq
    have hv1 : inner ℝ e₁ v = 0 := by rw [hv_sub, inner_sub_right, hEq1, sub_self]
    have hv2 : inner ℝ e₂ v = 0 := by rw [hv_sub, inner_sub_right, hEq2, sub_self]
    refine ⟨inner ℝ d_q v / inner ℝ d_q d_q, ?_⟩
    have hIdB : ∀ i : Fin 3,
        inner ℝ e₂ v * e₂ i + inner ℝ d_q d_q * inner ℝ e₁ v * e₁ i +
          inner ℝ e₁ e₁ * inner ℝ d_q v * d_q i -
          inner ℝ e₁ e₁ * inner ℝ d_q d_q * v i =
        inner ℝ e₁ d_q *
          (inner ℝ e₁ v * d_q i + inner ℝ d_q v * e₁ i - inner ℝ e₁ d_q * v i) := by
      intro i
      rw [hInner e₂ v, hInner d_q d_q, hInner e₁ v, hInner e₁ e₁, hInner d_q v, hInner e₁ d_q]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, he₂0, he₂1, he₂2] <;> ring
    have hCoord : ∀ i : Fin 3, v i = (inner ℝ d_q v / inner ℝ d_q d_q) * d_q i := by
      intro i
      have hi := hIdB i
      rw [hv1, hv2, he₁_orth] at hi
      have hd_ne : inner ℝ d_q d_q ≠ 0 := ne_of_gt hd_self_pos
      have hmul : inner ℝ e₁ e₁ * inner ℝ d_q d_q * v i =
          inner ℝ e₁ e₁ * inner ℝ d_q v * d_q i := by linarith
      field_simp [hd_ne]
      nlinarith [hmul, hκ_pos]
    exact r3_ext (hCoord 0) (hCoord 1) (hCoord 2)

  have hπ_sec : ∀ (u : ℝ × ℝ) (s_t : ℝ), π_q (ι_q u + s_t • d_q) = u := by
    intro u s_t
    have hsub : (ι_q u + s_t • d_q) - q =
        (u.1 / κ_q) • e₁ + (u.2 / inner ℝ e₂ e₂) • e₂ + s_t • d_q := by
      dsimp only [ι_q]
      abel
    ext
    · dsimp only [π_q]
      rw [hsub, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right]
      change (u.1 / κ_q) * κ_q + (u.2 / inner ℝ e₂ e₂) * inner ℝ e₁ e₂ + s_t * inner ℝ e₁ d_q = u.1
      rw [he₁_e₂, he₁_orth, div_mul_cancel₀ u.1 (ne_of_gt hκ_pos)]
      ring
    · dsimp only [π_q]
      rw [hsub, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right]
      rw [he₂_e₁, he₂_d, div_mul_cancel₀ u.2 (ne_of_gt he₂_pos)]
      ring

  have hι_small : ∀ δ_lift : ℝ, 0 < δ_lift →
      ∃ δ_0 : ℝ, 0 < δ_0 ∧
        ∀ u : ℝ × ℝ, |u.1| ≤ δ_0 → |u.2| ≤ δ_0 → ‖ι_q u - q‖ < δ_lift := by
    intro δ_lift hδ_lift_pos
    let C_ι : ℝ := ‖e₁‖ / κ_q + ‖e₂‖ / inner ℝ e₂ e₂ + 1
    have hterm1 : 0 ≤ ‖e₁‖ / κ_q := div_nonneg (norm_nonneg e₁) (le_of_lt hκ_pos)
    have hterm2 : 0 ≤ ‖e₂‖ / inner ℝ e₂ e₂ := div_nonneg (norm_nonneg e₂) (le_of_lt he₂_pos)
    have hC_pos : 0 < C_ι := by dsimp only [C_ι]; linarith
    let δ_0 : ℝ := δ_lift / (2 * C_ι)
    have hδ0_pos : 0 < δ_0 := div_pos hδ_lift_pos (by linarith)
    refine ⟨δ_0, hδ0_pos, ?_⟩
    intro u hu1 hu2
    have hsub : ι_q u - q = (u.1 / κ_q) • e₁ + (u.2 / inner ℝ e₂ e₂) • e₂ := by
      dsimp only [ι_q]
      abel
    have htri : ‖ι_q u - q‖ ≤ (|u.1| / κ_q) * ‖e₁‖ + (|u.2| / inner ℝ e₂ e₂) * ‖e₂‖ := by
      rw [hsub]
      calc ‖(u.1 / κ_q) • e₁ + (u.2 / inner ℝ e₂ e₂) • e₂‖
          ≤ ‖(u.1 / κ_q) • e₁‖ + ‖(u.2 / inner ℝ e₂ e₂) • e₂‖ := norm_add_le _ _
        _ = |u.1 / κ_q| * ‖e₁‖ + |u.2 / inner ℝ e₂ e₂| * ‖e₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = (|u.1| / κ_q) * ‖e₁‖ + (|u.2| / inner ℝ e₂ e₂) * ‖e₂‖ := by
            rw [abs_div, abs_div, abs_of_pos hκ_pos, abs_of_pos he₂_pos]
    have hb1 : (|u.1| / κ_q) * ‖e₁‖ ≤ δ_0 * (‖e₁‖ / κ_q) := by
      have hdiv : |u.1| / κ_q ≤ δ_0 / κ_q := div_le_div_of_nonneg_right hu1 (le_of_lt hκ_pos)
      calc (|u.1| / κ_q) * ‖e₁‖
          ≤ (δ_0 / κ_q) * ‖e₁‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg e₁)
        _ = δ_0 * (‖e₁‖ / κ_q) := by ring
    have hb2 : (|u.2| / inner ℝ e₂ e₂) * ‖e₂‖ ≤ δ_0 * (‖e₂‖ / inner ℝ e₂ e₂) := by
      have hdiv : |u.2| / inner ℝ e₂ e₂ ≤ δ_0 / inner ℝ e₂ e₂ :=
        div_le_div_of_nonneg_right hu2 (le_of_lt he₂_pos)
      calc (|u.2| / inner ℝ e₂ e₂) * ‖e₂‖
          ≤ (δ_0 / inner ℝ e₂ e₂) * ‖e₂‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg e₂)
        _ = δ_0 * (‖e₂‖ / inner ℝ e₂ e₂) := by ring
    have hδC : δ_0 * C_ι = δ_lift / 2 := by
      dsimp only [δ_0]
      field_simp [ne_of_gt hC_pos]
    have hstrict : δ_0 * (‖e₁‖ / κ_q + ‖e₂‖ / inner ℝ e₂ e₂) < δ_0 * C_ι := by
      dsimp only [C_ι]
      linarith
    linarith

  have hDet_eq : ∀ b u v : R3,
      det2D (π_q u - π_q b) (π_q v - π_q b) = κ_q * det3Vec (u - b) d_q (v - b) := by
    intro b u v
    let x : R3 := u - b
    let y : R3 := v - b
    have hx_sub : x = (u - q) - (b - q) := (sub_sub_sub_cancel_right u b q).symm
    have hy_sub : y = (v - q) - (b - q) := (sub_sub_sub_cancel_right v b q).symm
    have hux : π_q u - π_q b = (inner ℝ e₁ x, inner ℝ e₂ x) := by
      ext <;> dsimp only [π_q, Prod.fst_sub, Prod.snd_sub] <;>
        rw [← inner_sub_right, ← hx_sub]
    have hvy : π_q v - π_q b = (inner ℝ e₁ y, inner ℝ e₂ y) := by
      ext <;> dsimp only [π_q, Prod.fst_sub, Prod.snd_sub] <;>
        rw [← inner_sub_right, ← hy_sub]
    rw [hux, hvy]
    have hIdC : det2D (inner ℝ e₁ x, inner ℝ e₂ x) (inner ℝ e₁ y, inner ℝ e₂ y) =
        inner ℝ e₁ e₁ * det3Vec x d_q y + inner ℝ e₁ d_q * det3Vec e₁ x y := by
      dsimp only [det2D, det3Vec]
      rw [hInner e₁ x, hInner e₂ x, hInner e₁ y, hInner e₂ y, hInner e₁ e₁, hInner e₁ d_q,
          he₂0, he₂1, he₂2]
      ring
    rw [hIdC, he₁_orth]
    dsimp only [κ_q, x, y]
    ring

  have hDet2_pos : ∀ t ∈ S_raw, q ∈ annTriSet t →
      0 < det2D (π_q t.2.1 - π_q t.1) (π_q t.2.2 - π_q t.1) := by
    intro t ht hq_t
    have ht' := ht
    rw [hSraw, List.mem_flatMap] at ht'
    rcases ht' with ⟨s, hs, ht_star⟩
    rw [hDet_eq t.1 t.2.1 t.2.2]
    exact mul_pos hκ_pos (hDet3 s hs t ht_star hq_t)

  
  have hSegExcl : ∀ a c : R3, det2D (π_q a) (π_q c) ≠ 0 →
      q ∉ convexHull ℝ ({a, c} : Set R3) := by
    intro a c hD hq_hull
    rw [convexHull_pair] at hq_hull
    rcases hq_hull with ⟨α, β, _, _, hαβ, hcomb⟩
    have hπ_comb : α • π_q a + β • π_q c = (0, 0) := by
      calc α • π_q a + β • π_q c
          = π_q (α • a + β • c) := (hπ_aff a c α β hαβ).symm
        _ = π_q q := by rw [hcomb]
        _ = (0, 0) := hπ_q0
    have h1 : α * (π_q a).1 + β * (π_q c).1 = 0 := congrArg Prod.fst hπ_comb
    have h2 : α * (π_q a).2 + β * (π_q c).2 = 0 := congrArg Prod.snd hπ_comb
    have hαD : α * det2D (π_q a) (π_q c) = 0 := by
      calc α * det2D (π_q a) (π_q c)
          = (α * (π_q a).1 + β * (π_q c).1) * (π_q c).2 -
              (α * (π_q a).2 + β * (π_q c).2) * (π_q c).1 := by
            dsimp only [det2D]; ring
        _ = 0 := by rw [h1, h2]; ring
    have hβD : β * det2D (π_q a) (π_q c) = 0 := by
      calc β * det2D (π_q a) (π_q c)
          = (π_q a).1 * (α * (π_q a).2 + β * (π_q c).2) -
              (π_q a).2 * (α * (π_q a).1 + β * (π_q c).1) := by
            dsimp only [det2D]; ring
        _ = 0 := by rw [h1, h2]; ring
    have hα0 : α = 0 := (mul_eq_zero.mp hαD).resolve_right hD
    have hβ0 : β = 0 := (mul_eq_zero.mp hβD).resolve_right hD
    linarith

  have hNonIncPt : ∀ t ∈ S_raw, q ∉ ({t.1, t.2.1, t.2.2} : Set R3) → q ∉ annTriSet t := by
    intro t ht hq_not hq_tri
    have hInter : q ∈ annTriSet t₀ ∩ annTriSet t := ⟨hq_t₀_tri, hq_tri⟩
    rw [hSimp t₀ ht₀ t ht] at hInter
    have hDet_t₀ : 0 < det2D (π_q t₀.2.1 - π_q t₀.1) (π_q t₀.2.2 - π_q t₀.1) :=
      hDet2_pos t₀ ht₀ hq_t₀_tri
    have hq_cases : q = t₀.2.1 ∨ q = t₀.2.2 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq_in_t₀
      rcases hq_in_t₀ with h1 | h2 | h3
      · exfalso; exact hq_ne_b t₀ ht₀ h1
      · exact Or.inl h2
      · exact Or.inr h3
    rcases hq_cases with hq_eq | hq_eq
    · have hSub : (({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ ({t.1, t.2.1, t.2.2} : Set R3)) ⊆
          ({t₀.1, t₀.2.2} : Set R3) := by
        intro x hx
        rcases hx with ⟨hx0, hxt⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
        rcases hx0 with rfl | hmid | rfl
        · exact Or.inl rfl
        · exfalso; rw [← hq_eq] at hmid; rw [hmid] at hxt; exact hq_not hxt
        · exact Or.inr rfl
      have hq_seg : q ∈ convexHull ℝ ({t₀.1, t₀.2.2} : Set R3) :=
        convexHull_mono hSub hInter
      have hD_ne : det2D (π_q t₀.1) (π_q t₀.2.2) ≠ 0 := by
        have hπ_mid : π_q t₀.2.1 = (0, 0) := by rw [← hq_eq]; exact hπ_q0
        have hEqD : det2D (π_q t₀.2.1 - π_q t₀.1) (π_q t₀.2.2 - π_q t₀.1) =
            -det2D (π_q t₀.1) (π_q t₀.2.2) := by
          rw [hπ_mid]
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
          ring
        linarith
      exact hSegExcl t₀.1 t₀.2.2 hD_ne hq_seg
    · have hSub : (({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ ({t.1, t.2.1, t.2.2} : Set R3)) ⊆
          ({t₀.1, t₀.2.1} : Set R3) := by
        intro x hx
        rcases hx with ⟨hx0, hxt⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 ⊢
        rcases hx0 with rfl | rfl | hend
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso; rw [← hq_eq] at hend; rw [hend] at hxt; exact hq_not hxt
      have hq_seg : q ∈ convexHull ℝ ({t₀.1, t₀.2.1} : Set R3) :=
        convexHull_mono hSub hInter
      have hD_ne : det2D (π_q t₀.1) (π_q t₀.2.1) ≠ 0 := by
        have hπ_end : π_q t₀.2.2 = (0, 0) := by rw [← hq_eq]; exact hπ_q0
        have hEqD : det2D (π_q t₀.2.1 - π_q t₀.1) (π_q t₀.2.2 - π_q t₀.1) =
            det2D (π_q t₀.1) (π_q t₀.2.1) := by
          rw [hπ_end]
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
          ring
        linarith
      exact hSegExcl t₀.1 t₀.2.1 hD_ne hq_seg

  let S_non : List AnnTri3 :=
    S_raw.filter (fun t => decide (q ∉ ({t.1, t.2.1, t.2.2} : Set R3)))
  have hClosed_Snon : IsClosed (annSurfCarrier S_non) := (hCompCarrier S_non).isClosed
  have hq_not_Snon : q ∉ annSurfCarrier S_non := by
    rintro ⟨t, ht_non, hq_tri⟩
    rcases List.mem_filter.mp ht_non with ⟨ht, hdec⟩
    exact hNonIncPt t ht (of_decide_eq_true hdec) hq_tri
  let U_safe : Set R3 := interior W_core \ annSurfCarrier S_non
  have hOpen_Usafe : IsOpen U_safe := isOpen_interior.sdiff hClosed_Snon
  have hq_Usafe : q ∈ U_safe := ⟨hq_int, hq_not_Snon⟩
  obtain ⟨ε_open, hε_open_pos, hBall_Usafe⟩ := Metric.isOpen_iff.mp hOpen_Usafe q hq_Usafe
  let r_q : ℝ := min (ε_q / 2) (ε_open / 2)
  have hr_pos : 0 < r_q := lt_min (half_pos hε_pos) (half_pos hε_open_pos)
  have hr_lt : r_q < ε_q := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have hr_lt_open : r_q < ε_open := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_open_pos)
  have hClosedBall_Usafe : Metric.closedBall q r_q ⊆ U_safe :=
    (Metric.closedBall_subset_ball hr_lt_open).trans hBall_Usafe
  have hBall_W : Metric.closedBall q r_q ⊆ W_core :=
    fun y hy => interior_subset (hClosedBall_Usafe hy).1
  have hDisj_ball : ∀ t ∈ S_raw, q ∉ ({t.1, t.2.1, t.2.2} : Set R3) →
      Disjoint (Metric.closedBall q r_q) (annTriSet t) := by
    intro t ht hq_not
    rw [Set.disjoint_left]
    intro y hy_ball hy_tri
    have ht_non : t ∈ S_non := List.mem_filter.mpr ⟨ht, decide_eq_true hq_not⟩
    exact (hClosedBall_Usafe hy_ball).2 ⟨t, ht_non, hy_tri⟩

  
  obtain ⟨δ_lift, hδ_lift_pos, hExLift⟩ := hLift hq_int r_q hr_pos hr_lt hBall_W
  obtain ⟨δ_0, hδ0_pos, hι_bound⟩ := hι_small δ_lift hδ_lift_pos

  let D_box : Set (ℝ × ℝ) := {u : ℝ × ℝ | |u.1| ≤ δ_0 ∧ |u.2| ≤ δ_0}
  let K_loc : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier S_raw ∧ y ∈ Metric.closedBall q r_q ∧ π_q y ∈ D_box}
  let Z_q : Set R3 :=
    {y : R3 | y ∈ K_loc ∧ |(π_q y).1| < δ_0 ∧ |(π_q y).2| < δ_0 ∧ π_q y ≠ (0, 0)}

  have hComp_Sraw : IsCompact (annSurfCarrier S_raw) := hCompCarrier S_raw
  have hClosed_Kloc : IsClosed K_loc := by
    have hEq_Kloc : K_loc =
        annSurfCarrier S_raw ∩
          (Metric.closedBall q r_q ∩
            ({y : R3 | |(π_q y).1| ≤ δ_0} ∩ {y : R3 | |(π_q y).2| ≤ δ_0})) := by
      ext y
      simp only [K_loc, D_box, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [hEq_Kloc]
    exact hComp_Sraw.isClosed.inter
      (Metric.isClosed_closedBall.inter
        ((isClosed_le (continuous_fst.comp hCont_π).abs continuous_const).inter
          (isClosed_le (continuous_snd.comp hCont_π).abs continuous_const)))
  have hComp_Kloc : IsCompact K_loc :=
    IsCompact.of_isClosed_subset hComp_Sraw hClosed_Kloc (fun _ hy => hy.1)

  have hBij : Set.BijOn π_q K_loc D_box := by
    refine ⟨fun _ hy => hy.2.2, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ hEq
      have hy₁_ball : y₁ ∈ Metric.ball q ε_q := Metric.closedBall_subset_ball hr_lt hy₁.2.1
      have hy₂_ball : y₂ ∈ Metric.ball q ε_q := Metric.closedBall_subset_ball hr_lt hy₂.2.1
      obtain ⟨lam, hlam⟩ := hπ_fiber y₁ y₂ hEq
      have hlam0 : lam = 0 :=
        hRayInj y₁ ⟨hy₁.1, hy₁_ball⟩ y₂ ⟨hy₂.1, hy₂_ball⟩ lam hlam
      rw [hlam0, zero_smul] at hlam
      exact (sub_eq_zero.mp hlam).symm
    · intro u hu
      have hnorm : ‖ι_q u - q‖ < δ_lift := hι_bound u hu.1 hu.2
      obtain ⟨s_t, hs_t⟩ := hExLift (ι_q u) hnorm
      let y : R3 := ι_q u + s_t • d_q
      have hπy : π_q y = u := hπ_sec u s_t
      refine ⟨y, ⟨hs_t.1, hs_t.2, ?_⟩, hπy⟩
      rw [hπy]
      exact hu

  have hPreconn_Zq : IsPreconnected Z_q := by
    have : CompactSpace ↥K_loc := isCompact_iff_compactSpace.mp hComp_Kloc
    let e : ↥K_loc ≃ ↥D_box := hBij.equiv
    have hCont_e : Continuous e :=
      Continuous.subtype_mk (hCont_π.comp continuous_subtype_val) (fun x => hBij.mapsTo x.2)
    let hHomeo : ↥K_loc ≃ₜ ↥D_box := hCont_e.homeoOfEquivCompactToT2
    have hHomeo_val : ∀ x : ↥K_loc, (hHomeo x).1 = π_q x.1 := fun _ => rfl
    have hInv_apply : ∀ u : ↥D_box,
        (hHomeo.symm u).1 ∈ K_loc ∧ π_q (hHomeo.symm u).1 = u.1 := by
      intro u
      refine ⟨(hHomeo.symm u).2, ?_⟩
      rw [← hHomeo_val (hHomeo.symm u)]
      exact congrArg Subtype.val (hHomeo.apply_symm_apply u)
    have hApply_inv : ∀ y : R3, ∀ hy : y ∈ K_loc,
        (hHomeo.symm ⟨π_q y, hBij.mapsTo hy⟩).1 = y := by
      intro y hy
      have hEq : (⟨π_q y, hBij.mapsTo hy⟩ : ↥D_box) = hHomeo ⟨y, hy⟩ :=
        Subtype.ext (hHomeo_val ⟨y, hy⟩).symm
      rw [hEq]
      exact congrArg Subtype.val (hHomeo.symm_apply_apply ⟨y, hy⟩)

    let c_fn : ℝ → ℝ := fun t => max (-δ_0) (min δ_0 t)
    have hc_abs : ∀ t : ℝ, |c_fn t| ≤ δ_0 := by
      intro t
      dsimp only [c_fn]
      exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hc_id : ∀ t : ℝ, |t| ≤ δ_0 → c_fn t = t := by
      intro t ht
      rcases abs_le.mp ht with ⟨hlo, hhi⟩
      dsimp only [c_fn]
      rw [min_eq_right hhi, max_eq_right hlo]
    let clamp : ℝ × ℝ → ↥D_box := fun u =>
      ⟨(c_fn u.1, c_fn u.2), ⟨hc_abs u.1, hc_abs u.2⟩⟩
    have hCont_clamp : Continuous clamp :=
      Continuous.subtype_mk
        ((continuous_const.max (continuous_const.min continuous_fst)).prodMk
          (continuous_const.max (continuous_const.min continuous_snd)))
        (fun u => ⟨hc_abs u.1, hc_abs u.2⟩)
    let σ_ext : ℝ × ℝ → R3 := fun u => (hHomeo.symm (clamp u)).1
    have hCont_σext : Continuous σ_ext :=
      continuous_subtype_val.comp (hHomeo.symm.continuous.comp hCont_clamp)

    let P_2D : Set (ℝ × ℝ) := {u : ℝ × ℝ | |u.1| < δ_0 ∧ |u.2| < δ_0 ∧ u ≠ (0, 0)}
    let Q₁ : Set (ℝ × ℝ) := Set.Ioo 0 δ_0 ×ˢ Set.Ioo (-δ_0) δ_0
    let Q₂ : Set (ℝ × ℝ) := Set.Ioo (-δ_0) δ_0 ×ˢ Set.Ioo 0 δ_0
    let Q₃ : Set (ℝ × ℝ) := Set.Ioo (-δ_0) 0 ×ˢ Set.Ioo (-δ_0) δ_0
    let Q₄ : Set (ℝ × ℝ) := Set.Ioo (-δ_0) δ_0 ×ˢ Set.Ioo (-δ_0) 0
    have hPQ₁ : IsPreconnected Q₁ := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
    have hPQ₂ : IsPreconnected Q₂ := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
    have hPQ₃ : IsPreconnected Q₃ := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
    have hPQ₄ : IsPreconnected Q₄ := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
    have hPQ₁₂ : IsPreconnected (Q₁ ∪ Q₂) := by
      refine hPQ₁.union (δ_0 / 2, δ_0 / 2) ?_ ?_ hPQ₂
      · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hPQ₁₂₃ : IsPreconnected ((Q₁ ∪ Q₂) ∪ Q₃) := by
      refine hPQ₁₂.union (-δ_0 / 2, δ_0 / 2) ?_ ?_ hPQ₃
      · exact Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hPQ₁₂₃₄ : IsPreconnected (((Q₁ ∪ Q₂) ∪ Q₃) ∪ Q₄) := by
      refine hPQ₁₂₃.union (-δ_0 / 2, -δ_0 / 2) ?_ ?_ hPQ₄
      · exact Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hP2D_eq : P_2D = (((Q₁ ∪ Q₂) ∪ Q₃) ∪ Q₄) := by
      ext u
      simp only [P_2D, Q₁, Q₂, Q₃, Q₄, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Ioo]
      constructor
      · rintro ⟨hu1, hu2, hne⟩
        rcases abs_lt.mp hu1 with ⟨h1lo, h1hi⟩
        rcases abs_lt.mp hu2 with ⟨h2lo, h2hi⟩
        rcases lt_trichotomy u.1 0 with hneg | hzero | hpos
        · exact Or.inl (Or.inr ⟨⟨h1lo, hneg⟩, ⟨h2lo, h2hi⟩⟩)
        · have hu2_ne : u.2 ≠ 0 := by
            intro hu2_z
            exact hne (Prod.ext hzero hu2_z)
          rcases lt_or_gt_of_ne hu2_ne with h2neg | h2pos
          · exact Or.inr ⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2neg⟩⟩
          · exact Or.inl (Or.inl (Or.inr ⟨⟨h1lo, h1hi⟩, ⟨h2pos, h2hi⟩⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨⟨hpos, h1hi⟩, ⟨h2lo, h2hi⟩⟩))
      · rintro (((⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ | ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩) |
          ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩) | ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩)
        · refine ⟨abs_lt.mpr ⟨by linarith, h1b⟩, abs_lt.mpr ⟨h2a, h2b⟩, ?_⟩
          intro hEq0; have := congrArg Prod.fst hEq0; dsimp at this; linarith
        · refine ⟨abs_lt.mpr ⟨h1a, h1b⟩, abs_lt.mpr ⟨by linarith, h2b⟩, ?_⟩
          intro hEq0; have := congrArg Prod.snd hEq0; dsimp at this; linarith
        · refine ⟨abs_lt.mpr ⟨h1a, by linarith⟩, abs_lt.mpr ⟨h2a, h2b⟩, ?_⟩
          intro hEq0; have := congrArg Prod.fst hEq0; dsimp at this; linarith
        · refine ⟨abs_lt.mpr ⟨h1a, h1b⟩, abs_lt.mpr ⟨h2a, by linarith⟩, ?_⟩
          intro hEq0; have := congrArg Prod.snd hEq0; dsimp at this; linarith
    have hPre_P2D : IsPreconnected P_2D := by
      rw [hP2D_eq]
      exact hPQ₁₂₃₄

    have hZq_img : Z_q = σ_ext '' P_2D := by
      ext y
      constructor
      · intro hy
        rcases hy with ⟨hyK, hy1, hy2, hyne⟩
        have huP : π_q y ∈ P_2D := ⟨hy1, hy2, hyne⟩
        refine ⟨π_q y, huP, ?_⟩
        have hclamp_eq : clamp (π_q y) = ⟨π_q y, hBij.mapsTo hyK⟩ := by
          apply Subtype.ext
          exact Prod.ext (hc_id _ (le_of_lt hy1)) (hc_id _ (le_of_lt hy2))
        dsimp only [σ_ext]
        rw [hclamp_eq]
        exact hApply_inv y hyK
      · rintro ⟨u, huP, rfl⟩
        rcases huP with ⟨hu1, hu2, hune⟩
        have huD : u ∈ D_box := ⟨le_of_lt hu1, le_of_lt hu2⟩
        have hclamp_eq : clamp u = ⟨u, huD⟩ := by
          apply Subtype.ext
          exact Prod.ext (hc_id _ huD.1) (hc_id _ huD.2)
        have hσK : σ_ext u ∈ K_loc ∧ π_q (σ_ext u) = u := by
          dsimp only [σ_ext]
          rw [hclamp_eq]
          exact hInv_apply ⟨u, huD⟩
        refine ⟨hσK.1, ?_, ?_, ?_⟩
        · rw [hσK.2]; exact hu1
        · rw [hσK.2]; exact hu2
        · rw [hσK.2]; exact hune
    rw [hZq_img]
    exact hPre_P2D.image σ_ext hCont_σext.continuousOn

  
  refine ⟨Z_q, hPreconn_Zq, ?_, ?_, ?_⟩
  · intro t ht hq_not
    exact (hDisj_ball t ht hq_not).mono_left (fun _ hy => hy.1.2.1)
  · intro y hy
    refine ⟨hy.1.1, ?_⟩
    intro hyq
    rw [Set.mem_singleton_iff] at hyq
    have hne : π_q y ≠ (0, 0) := hy.2.2.2
    rw [hyq, hπ_q0] at hne
    exact hne rfl
  · intro t ht hq_in_t
    let B_t : ℝ := max (|(π_q t.1).1|) (|(π_q t.1).2|)
    have hBt_nonneg : 0 ≤ B_t := le_trans (abs_nonneg _) (le_max_left _ _)
    have hDen1_pos : 0 < ‖t.1 - q‖ + 1 := by linarith [norm_nonneg (t.1 - q)]
    have hDen2_pos : 0 < 2 * (B_t + 1) := by linarith
    let τ : ℝ := min (1 / 2) (min (r_q / (‖t.1 - q‖ + 1)) (δ_0 / (2 * (B_t + 1))))
    have hτ_pos : 0 < τ :=
      lt_min (by norm_num) (lt_min (div_pos hr_pos hDen1_pos) (div_pos hδ0_pos hDen2_pos))
    have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
    have hτ_le_r : τ ≤ r_q / (‖t.1 - q‖ + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hτ_le_δ : τ ≤ δ_0 / (2 * (B_t + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    let y_τ : R3 := (1 - τ) • q + τ • t.1
    have hq_tri_t : q ∈ annTriSet t := subset_convexHull ℝ _ hq_in_t
    have ht1_tri_t : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hy_tri : y_τ ∈ annTriSet t :=
      (convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)) hq_tri_t ht1_tri_t
        (by linarith) (le_of_lt hτ_pos) (by ring)
    have hy_sub_q : y_τ - q = τ • (t.1 - q) := by
      dsimp only [y_τ]
      calc (1 - τ) • q + τ • t.1 - q
          = (1 - τ) • q + τ • t.1 - (1 : ℝ) • q := by rw [one_smul]
        _ = τ • (t.1 - q) := by rw [sub_smul, one_smul, smul_sub]; abel
    have hy_ne_q : y_τ ≠ q := by
      intro hEq
      have hzero : y_τ - q = 0 := sub_eq_zero.mpr hEq
      rw [hy_sub_q] at hzero
      have ht1_ne_q : t.1 - q ≠ 0 := sub_ne_zero.mpr (hq_ne_b t ht).symm
      exact smul_ne_zero (ne_of_gt hτ_pos) ht1_ne_q hzero
    have hy_ball : y_τ ∈ Metric.closedBall q r_q := by
      rw [Metric.mem_closedBall, dist_eq_norm, hy_sub_q, norm_smul, Real.norm_eq_abs,
          abs_of_pos hτ_pos]
      have hmul : τ * (‖t.1 - q‖ + 1) ≤ r_q := (le_div_iff₀ hDen1_pos).mp hτ_le_r
      linarith
    have hπ_yτ : π_q y_τ = τ • π_q t.1 := by
      calc π_q y_τ
          = (1 - τ) • π_q q + τ • π_q t.1 := hπ_aff q t.1 (1 - τ) τ (by ring)
        _ = (1 - τ) • (0, 0) + τ • π_q t.1 := by rw [hπ_q0]
        _ = τ • π_q t.1 := by ext <;> simp
    have hmul_δ : τ * (2 * (B_t + 1)) ≤ δ_0 := (le_div_iff₀ hDen2_pos).mp hτ_le_δ
    have hτBt_lt : τ * B_t < δ_0 := by nlinarith [hBt_nonneg, hτ_pos]
    have hy_coord1 : |(π_q y_τ).1| < δ_0 := by
      rw [hπ_yτ]
      dsimp only [Prod.smul_fst, smul_eq_mul]
      rw [abs_mul, abs_of_pos hτ_pos]
      have hle : τ * |(π_q t.1).1| ≤ τ * B_t :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hτ_pos)
      linarith
    have hy_coord2 : |(π_q y_τ).2| < δ_0 := by
      rw [hπ_yτ]
      dsimp only [Prod.smul_snd, smul_eq_mul]
      rw [abs_mul, abs_of_pos hτ_pos]
      have hle : τ * |(π_q t.1).2| ≤ τ * B_t :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hτ_pos)
      linarith
    have hy_Kloc : y_τ ∈ K_loc :=
      ⟨⟨t, ht, hy_tri⟩, hy_ball, ⟨le_of_lt hy_coord1, le_of_lt hy_coord2⟩⟩
    have hq_Kloc : q ∈ K_loc := by
      refine ⟨hq_car, Metric.mem_closedBall_self (le_of_lt hr_pos), ?_⟩
      rw [hπ_q0]
      exact ⟨by simpa using le_of_lt hδ0_pos, by simpa using le_of_lt hδ0_pos⟩
    have hπ_yτ_ne : π_q y_τ ≠ (0, 0) := by
      intro hπ0
      have hEq_π : π_q y_τ = π_q q := by rw [hπ0, hπ_q0]
      exact hy_ne_q (hBij.injOn hy_Kloc hq_Kloc hEq_π)
    exact ⟨y_τ, ⟨hy_Kloc, hy_coord1, hy_coord2, hπ_yτ_ne⟩, ⟨hy_tri, hy_ne_q⟩⟩


theorem sd2_ortho_join_proj_nodup_edges_and_int_disk : ∀ (h_tilde Φ_step : R3 → R3) (Y_m : Set R3)
      (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ : ℝ) (K : List AnnTri3)
      (c_shell c_slit η₀ R_box ε_top ε_bot : ℝ)
      (Ψ_K Φ_bic f₂_fn : R3 → ℝ) (π₀ ρ_out : R3 → R3)
      (cells_core cells_MK : List PolyCell3)
      (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                      Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
      (planes_1 planes_2 : List (R3 × ℝ)) (G₁ : R3 → ℝ)
      (sgn : ℝ)
      (stars : List ((Fin (combSd K₀).n × Fin (combSd K₀).n ×
                      Fin (combSd K₀).n × Fin (combSd K₀).n) ×
                     PolyCell3 × R3 × List R3))
      (S_raw : List AnnTri3),
      (∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i)) →
      0 < δ_r → 4 * δ_r ≤ r₀ → 0 < μ_r → 2 * μ_r ≤ δ_r →
      0 < ℓ_a → ℓ_a < ℓ_b → ℓ_b < ℓ₁' → ℓ₁' < ℓ₂ →
      (sgn = 1 ∨ sgn = -1) →
      IsSd2CoreSlitBundle h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
        c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
        cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ →
      IsSd2RawStarData K₀ V_S₀ sideOfSimp cellsOfTet₁ Ψ_K c_slit sgn stars S_raw →
      (let W_core : Set R3 :=
         {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧
           |max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|) - r₀| ≤ c_shell};
       annSurfCarrier S_raw =
         {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * c_slit} →
       (stars.map (fun s => s.2.2.1)).Nodup →
       (∀ s₁ ∈ stars, ∀ s₂ ∈ stars, ∀ q ∈ s₂.2.2.2, s₁.2.2.1 ≠ q) →
       (∀ t₁ ∈ S_raw, ∀ t₂ ∈ S_raw,
         annTriSet t₁ ∩ annTriSet t₂ =
           convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) →
       (∀ s₁ ∈ stars, ∀ j₁ : Fin s₁.2.2.2.length,
         let u₁ := s₁.2.2.2[j₁.val]'j₁.isLt
         let v₁ := s₁.2.2.2[(j₁.val + 1) % s₁.2.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
         ∀ t₂ ∈ S_raw, t₂.1 ≠ s₁.2.2.1 →
           (1 / 2 : ℝ) • (u₁ + v₁) ∈ annTriSet t₂ →
           ({t₂.2.1, t₂.2.2} : Set R3) = {u₁, v₁}) →
       (annDirEdges S_raw).Nodup ∧
       (∀ s ∈ stars, ∀ j : Fin s.2.2.2.length,
         let u₁ := s.2.2.2[j.val]'j.isLt
         let v₁ := s.2.2.2[(j.val + 1) % s.2.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
         (1 / 2 : ℝ) • (u₁ + v₁) ∈ interior W_core →
         (v₁, u₁) ∈ annDirEdges S_raw) ∧
       (∀ q ∈ annSurfVerts S_raw,
         q ∉ stars.map (fun s => s.2.2.1) →
         q ∈ interior W_core →
         ∃ Z_q : Set R3,
           IsPreconnected Z_q ∧
           (∀ t ∈ S_raw, q ∉ ({t.1, t.2.1, t.2.2} : Set R3) → Disjoint Z_q (annTriSet t)) ∧
           Z_q ⊆ annSurfCarrier S_raw \ {q} ∧
           (∀ t ∈ S_raw, q ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
             (Z_q ∩ (annTriSet t \ {q})).Nonempty))) :=
by
  intro h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
    c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
    cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁
    sgn stars S_raw
    _hGPA_Φ _hδ_pos _hr₀_ge _hμ_pos _hμ_le _hℓa_pos _hℓab _hℓb1 _hℓ12
    hSgn hBundle hRaw W_core hCarrier hNodup_b hDisj_bq hSimpInter hRimConf
  let stars_base : List (R3 × List R3) := stars.map (fun s => (s.2.2.1, s.2.2.2))
  have hJoin : HasLocalJoinRayData W_core (annSurfCarrier S_raw) stars_base :=
    sd2_join_ray_local_inj_and_ivt_lift h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁
      sgn stars S_raw hSgn hBundle hRaw hCarrier
  have hSraw_base : S_raw = stars_base.flatMap (fun s => pullbackStarTris s.1 s.2) := by
    dsimp only [stars_base]
    rw [List.flatMap_map]
    exact hRaw.2.1
  have hNodup_base : (stars_base.map Prod.fst).Nodup := by
    dsimp only [stars_base]
    rw [List.map_map]
    exact hNodup_b
  have hStarProps_base : ∀ s ∈ stars_base,
      3 ≤ s.2.length ∧ s.2.Nodup ∧ (annDirEdges (pullbackStarTris s.1 s.2)).Nodup := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
    obtain ⟨w_H, d_H, _, hSlice⟩ := hRaw.2.2.2 s₀ hs₀
    exact ⟨hSlice.1, hSlice.2.1, hSlice.2.2.2.2.2.2.2.2.2.1⟩
  have hDisj_base : ∀ s₁ ∈ stars_base, ∀ s₂ ∈ stars_base, ∀ q ∈ s₂.2, s₁.1 ≠ q := by
    intro s₁ hs₁ s₂ hs₂ q hq
    rcases List.mem_map.mp hs₁ with ⟨a₁, ha₁, rfl⟩
    rcases List.mem_map.mp hs₂ with ⟨a₂, ha₂, rfl⟩
    exact hDisj_bq a₁ ha₁ a₂ ha₂ q hq
  have hRimConf_base : ∀ s₁ ∈ stars_base, ∀ j₁ : Fin s₁.2.length,
      let u₁ := s₁.2[j₁.val]'j₁.isLt
      let v₁ := s₁.2[(j₁.val + 1) % s₁.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
      ∀ t₂ ∈ S_raw, t₂.1 ≠ s₁.1 →
        (1 / 2 : ℝ) • (u₁ + v₁) ∈ annTriSet t₂ →
        ({t₂.2.1, t₂.2.2} : Set R3) = {u₁, v₁} := by
    intro s₁ hs₁
    rcases List.mem_map.mp hs₁ with ⟨a₁, ha₁, rfl⟩
    exact hRimConf a₁ ha₁
  obtain ⟨hNodup_edges, hIntMid_base⟩ :=
    ortho_join_proj_nodup_dir_edges_and_rim_cancel W_core stars_base S_raw
      hSraw_base hNodup_base hStarProps_base hDisj_base hSimpInter hRimConf_base hJoin
  have hIntMid : ∀ s ∈ stars, ∀ j : Fin s.2.2.2.length,
      let u₁ := s.2.2.2[j.val]'j.isLt
      let v₁ := s.2.2.2[(j.val + 1) % s.2.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      (1 / 2 : ℝ) • (u₁ + v₁) ∈ interior W_core →
      (v₁, u₁) ∈ annDirEdges S_raw := by
    intro s hs
    exact hIntMid_base (s.2.2.1, s.2.2.2) (List.mem_map_of_mem hs)
  have hIntVert : ∀ q ∈ annSurfVerts S_raw,
      q ∉ stars.map (fun s => s.2.2.1) →
      q ∈ interior W_core →
      ∃ Z_q : Set R3,
        IsPreconnected Z_q ∧
        (∀ t ∈ S_raw, q ∉ ({t.1, t.2.1, t.2.2} : Set R3) → Disjoint Z_q (annTriSet t)) ∧
        Z_q ⊆ annSurfCarrier S_raw \ {q} ∧
        (∀ t ∈ S_raw, q ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
          (Z_q ∩ (annTriSet t \ {q})).Nonempty) := by
    intro q hqV hqNb hqInt
    have hqNb_base : q ∉ stars_base.map Prod.fst := by
      dsimp only [stars_base]
      rwa [List.map_map]
    exact ortho_join_proj_int_vert_punctured_disk W_core stars_base S_raw
      hSraw_base hSimpInter hJoin q hqV hqNb_base hqInt
  exact ⟨hNodup_edges, hIntMid, hIntVert⟩


theorem sd2_vertex_fan_and_collar_bdry_alignment : ∀ (h_tilde Φ_step : R3 → R3) (W_core : Set R3)
      (p : ℝ × ℝ) (ℓ_b ℓ₂ r_col_top r_col_bot : ℝ)
      (stars_base : List (R3 × List R3)) (S_raw : List AnnTri3),
      Continuous h_tilde →
      Function.Injective h_tilde →
      0 < ℓ_b → ℓ_b < ℓ₂ → 0 < r_col_top → 0 < r_col_bot →
      S_raw = stars_base.flatMap (fun s => pullbackStarTris s.1 s.2) →
      (stars_base.map Prod.fst).Nodup →
      (∀ s ∈ stars_base, 3 ≤ s.2.length ∧ s.2.Nodup) →
      (∀ s₁ ∈ stars_base, ∀ s₂ ∈ stars_base, ∀ q ∈ s₂.2, s₁.1 ≠ q) →
      S_raw.Nodup →
      (annDirEdges S_raw).Nodup →
      (∀ t ∈ S_raw, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) →
      (∀ t₁ ∈ S_raw, ∀ t₂ ∈ S_raw,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) →
      annSurfCarrier S_raw ⊆ W_core →
      (∀ y ∈ annSurfCarrier S_raw, |Φ_step y 0| ≤ ℓ₂ ∧ (y ∉ interior W_core ↔ |Φ_step y 0| = ℓ₂)) →
      (∀ y ∈ annSurfCarrier S_raw, ℓ_b ≤ |Φ_step y 0| → h_tilde (Φ_step y) = y) →
      {y : R3 | y ∈ annSurfCarrier S_raw ∧ ℓ_b ≤ |Φ_step y 0|} =
        h_tilde '' ({x : R3 | ℓ_b ≤ x 0 ∧ x 0 ≤ ℓ₂ ∧
                      max (|x 1 - p.1|) (|x 2 - p.2|) = r_col_top} ∪
                    {x : R3 | -ℓ₂ ≤ x 0 ∧ x 0 ≤ -ℓ_b ∧
                      max (|x 1 - p.1|) (|x 2 - p.2|) = r_col_bot}) →
      (∀ t ∈ S_raw,
        |Φ_step t.1 0| < ℓ₂ ∧
        (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (annTriSet t)) ∧
        ((∀ y ∈ annTriSet t, |Φ_step y 0| ≤ ℓ_b) ∨
         (∀ y ∈ annTriSet t, ℓ_b ≤ |Φ_step y 0|))) →
      (∀ s ∈ stars_base, ∀ j : Fin s.2.length,
        let u₁ := s.2[j.val]'j.isLt
        let v₁ := s.2[(j.val + 1) % s.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        (1 / 2 : ℝ) • (u₁ + v₁) ∈ interior W_core →
        (v₁, u₁) ∈ annDirEdges S_raw) →
      (∀ q ∈ annSurfVerts S_raw,
        q ∉ stars_base.map Prod.fst →
        q ∈ interior W_core →
        ∃ Z_q : Set R3,
          IsPreconnected Z_q ∧
          (∀ t ∈ S_raw, q ∉ ({t.1, t.2.1, t.2.2} : Set R3) → Disjoint Z_q (annTriSet t)) ∧
          Z_q ⊆ annSurfCarrier S_raw \ {q} ∧
          (∀ t ∈ S_raw, q ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
            (Z_q ∩ (annTriSet t \ {q})).Nonempty)) →
      (∀ v ∈ annSurfVerts S_raw, IsValidVertexFan (annLinkArrows S_raw v) v) ∧
      annBdryCarrier S_raw =
        h_tilde '' ({x : R3 | x 0 = ℓ₂ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_col_top} ∪
                    {x : R3 | x 0 = -ℓ₂ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_col_bot}) ∧
      (∀ t ∈ S_raw, ∀ y ∈ annTriSet t,
        Φ_step y 0 = ℓ₂ ∨ Φ_step y 0 = -ℓ₂ → y ∈ annBdryCarrier S_raw) ∧
      (∀ e ∈ annBdryEdges S_raw,
        (Φ_step e.1 0 = ℓ₂ ∧ Φ_step e.2 0 = ℓ₂) ∨
        (Φ_step e.1 0 = -ℓ₂ ∧ Φ_step e.2 0 = -ℓ₂)) :=
by
  have hs1 :
      ∀ (arrows : List (R3 × R3)) (v : R3),
        (arrows.map Prod.fst).Nodup →
        (arrows.map Prod.snd).Nodup →
        (∀ e ∈ arrows, e.1 ≠ v ∧ e.2 ≠ v ∧ e.1 ≠ e.2) →
        (∃ x y z : R3, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ (x, y) ∈ arrows ∧ (y, z) ∈ arrows) →
        (∀ S : Set R3,
          (∀ e ∈ arrows, e.1 ∈ S ↔ e.2 ∈ S) →
          (∀ e ∈ arrows, e.1 ∈ S) ∨ (∀ e ∈ arrows, e.1 ∉ S)) →
        IsValidVertexFan arrows v := by
    intro arrows v hFst hSnd hValid hThree hConn
    letI : DecidableEq R3 := Classical.decEq R3
    have hArrNodup : arrows.Nodup := List.Nodup.of_map Prod.fst hFst
    have hOutUniq : ∀ {a c₁ c₂ : R3}, (a, c₁) ∈ arrows → (a, c₂) ∈ arrows → c₁ = c₂ := by
      intro a c₁ c₂ h1 h2
      rcases List.mem_iff_getElem.mp h1 with ⟨i, hi, eq1⟩
      rcases List.mem_iff_getElem.mp h2 with ⟨j, hj, eq2⟩
      have hi' : i < (arrows.map Prod.fst).length := by simpa using hi
      have hj' : j < (arrows.map Prod.fst).length := by simpa using hj
      have hEqFst : (arrows.map Prod.fst)[i]'hi' = (arrows.map Prod.fst)[j]'hj' := by
        simp [eq1, eq2]
      have hij : i = j := (hFst.getElem_inj_iff).mp hEqFst
      subst hij
      have hPair : (a, c₁) = (a, c₂) := eq1.symm.trans eq2
      exact (Prod.mk.inj hPair).2
    have hInUniq : ∀ {a₁ a₂ c : R3}, (a₁, c) ∈ arrows → (a₂, c) ∈ arrows → a₁ = a₂ := by
      intro a₁ a₂ c h1 h2
      rcases List.mem_iff_getElem.mp h1 with ⟨i, hi, eq1⟩
      rcases List.mem_iff_getElem.mp h2 with ⟨j, hj, eq2⟩
      have hi' : i < (arrows.map Prod.snd).length := by simpa using hi
      have hj' : j < (arrows.map Prod.snd).length := by simpa using hj
      have hEqSnd : (arrows.map Prod.snd)[i]'hi' = (arrows.map Prod.snd)[j]'hj' := by
        simp [eq1, eq2]
      have hij : i = j := (hSnd.getElem_inj_iff).mp hEqSnd
      subst hij
      have hPair : (a₁, c) = (a₂, c) := eq1.symm.trans eq2
      exact (Prod.mk.inj hPair).1
    have hExtend : ∀ (u₀ : R3), u₀ ≠ v →
        ∀ (fuel : ℕ) (us : List R3),
          us.length + fuel = arrows.length + 1 →
          us ≠ [] →
          (∀ h0 : 0 < us.length, us[0]'h0 = u₀) →
          us.Nodup →
          (∀ u ∈ us, u ≠ v) →
          (∀ k : ℕ, (hk : k + 1 < us.length) →
            (us[k]'(Nat.lt_of_succ_lt hk), us[k + 1]'hk) ∈ arrows) →
          ∃ vs : List R3,
            vs ≠ [] ∧
            (∀ h0 : 0 < vs.length, vs[0]'h0 = u₀) ∧
            vs.Nodup ∧
            (∀ u ∈ vs, u ≠ v) ∧
            (∀ k : ℕ, (hk : k + 1 < vs.length) →
              (vs[k]'(Nat.lt_of_succ_lt hk), vs[k + 1]'hk) ∈ arrows) ∧
            ((∀ hL : vs.length - 1 < vs.length, (vs[vs.length - 1]'hL, u₀) ∈ arrows) ∨
             (∀ hL : vs.length - 1 < vs.length, ∀ w : R3, (vs[vs.length - 1]'hL, w) ∉ arrows)) := by
      intro u₀ hu₀_v fuel
      induction fuel with
      | zero =>
        intro us hLen hus_ne hus0 hus_nodup hus_v hus_chain
        have hPos : 0 < us.length := List.length_pos_of_ne_nil hus_ne
        have hLastLt : us.length - 1 < us.length := Nat.sub_lt hPos Nat.zero_lt_one
        by_cases hNext : ∃ w : R3, (us[us.length - 1]'hLastLt, w) ∈ arrows
        · rcases hNext with ⟨w, hw⟩
          by_cases hw_mem : w ∈ us
          · rcases List.mem_iff_getElem.mp hw_mem with ⟨k, hk, hwk⟩
            have hk0 : k = 0 := by
              by_contra hk_ne
              have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne
              have hk_pred : (k - 1) + 1 < us.length := by omega
              have hEdge1 : (us[k - 1]'(Nat.lt_of_succ_lt hk_pred), us[k]'hk) ∈ arrows := by
                convert hus_chain (k - 1) hk_pred using 2
                congr 1; omega
              have hEdge2 : (us[us.length - 1]'hLastLt, us[k]'hk) ∈ arrows := by
                rwa [← hwk] at hw
              have hEqVert := hInUniq hEdge1 hEdge2
              have hEqIdx : k - 1 = us.length - 1 := (hus_nodup.getElem_inj_iff).mp hEqVert
              omega
            subst hk0
            have hwu₀ : w = u₀ := by rw [← hwk, hus0 hPos]
            rw [hwu₀] at hw
            exact ⟨us, hus_ne, hus0, hus_nodup, hus_v, hus_chain, Or.inl (fun _ => hw)⟩
          · exfalso
            have hSub : us.toFinset ⊆ (arrows.map Prod.fst).toFinset := by
              intro z hz
              rw [List.mem_toFinset] at hz ⊢
              rcases List.mem_iff_getElem.mp hz with ⟨k, hk, rfl⟩
              by_cases hk_last : k + 1 < us.length
              · exact List.mem_map.mpr ⟨(us[k], us[k + 1]'hk_last), hus_chain k hk_last, rfl⟩
              · have hk_eq : k = us.length - 1 := by omega
                subst hk_eq
                exact List.mem_map.mpr ⟨(us[us.length - 1]'hLastLt, w), hw, rfl⟩
            have hCard1 : us.toFinset.card = us.length := List.toFinset_card_of_nodup hus_nodup
            have hCard2 : (arrows.map Prod.fst).toFinset.card ≤ arrows.length := by
              simpa using List.toFinset_card_le (arrows.map Prod.fst)
            have hCardLe := Finset.card_le_card hSub
            omega
        · push_neg at hNext
          exact ⟨us, hus_ne, hus0, hus_nodup, hus_v, hus_chain, Or.inr (fun _ => hNext)⟩
      | succ f ih =>
        intro us hLen hus_ne hus0 hus_nodup hus_v hus_chain
        have hPos : 0 < us.length := List.length_pos_of_ne_nil hus_ne
        have hLastLt : us.length - 1 < us.length := Nat.sub_lt hPos Nat.zero_lt_one
        by_cases hNext : ∃ w : R3, (us[us.length - 1]'hLastLt, w) ∈ arrows
        · rcases hNext with ⟨w, hw⟩
          by_cases hw_mem : w ∈ us
          · rcases List.mem_iff_getElem.mp hw_mem with ⟨k, hk, hwk⟩
            have hk0 : k = 0 := by
              by_contra hk_ne
              have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne
              have hk_pred : (k - 1) + 1 < us.length := by omega
              have hEdge1 : (us[k - 1]'(Nat.lt_of_succ_lt hk_pred), us[k]'hk) ∈ arrows := by
                convert hus_chain (k - 1) hk_pred using 2
                congr 1; omega
              have hEdge2 : (us[us.length - 1]'hLastLt, us[k]'hk) ∈ arrows := by
                rwa [← hwk] at hw
              have hEqVert := hInUniq hEdge1 hEdge2
              have hEqIdx : k - 1 = us.length - 1 := (hus_nodup.getElem_inj_iff).mp hEqVert
              omega
            subst hk0
            have hwu₀ : w = u₀ := by rw [← hwk, hus0 hPos]
            rw [hwu₀] at hw
            exact ⟨us, hus_ne, hus0, hus_nodup, hus_v, hus_chain, Or.inl (fun _ => hw)⟩
          · let us' := us ++ [w]
            have hw_ne_v : w ≠ v := (hValid _ hw).2.1
            refine ih us' ?_ ?_ ?_ ?_ ?_ ?_
            · simp [us']; omega
            · simp [us']
            · intro h0'
              rw [List.getElem_append_left hPos]
              exact hus0 hPos
            · exact List.nodup_append.mpr ⟨hus_nodup, List.nodup_singleton w,
                fun x hx y hy hxy => by simp at hy; subst hy; subst hxy; exact hw_mem hx⟩
            · intro u hu
              rcases List.mem_append.mp hu with hu1 | hu2
              · exact hus_v u hu1
              · simp at hu2; subst hu2; exact hw_ne_v
            · intro k hk'
              simp [us'] at hk'
              by_cases hk_lt : k + 1 < us.length
              · rw [List.getElem_append_left (Nat.lt_of_succ_lt hk_lt),
                    List.getElem_append_left hk_lt]
                exact hus_chain k hk_lt
              · have hk_eq : k = us.length - 1 := by omega
                subst hk_eq
                rw [List.getElem_append_left hLastLt]
                have hIdx : us.length - 1 + 1 = us.length := by omega
                simp only [us', hIdx, List.getElem_append_right (le_refl us.length), Nat.sub_self,
                  List.getElem_singleton]
                exact hw
        · push_neg at hNext
          exact ⟨us, hus_ne, hus0, hus_nodup, hus_v, hus_chain, Or.inr (fun _ => hNext)⟩
    by_cases hSource : ∃ u₀ ∈ arrows.map Prod.fst, u₀ ∉ arrows.map Prod.snd
    · rcases hSource with ⟨u₀, hu₀_fst, hu₀_nsnd⟩
      rcases List.mem_map.mp hu₀_fst with ⟨e₀, he₀, rfl⟩
      have hu₀_v : e₀.1 ≠ v := (hValid e₀ he₀).1
      obtain ⟨us, hus_ne, hus0, hus_nodup, hus_v, hus_chain, hEnd⟩ :=
        hExtend e₀.1 hu₀_v arrows.length [e₀.1] (by simp; omega) (by simp) (by simp)
          (List.nodup_singleton _) (by simp [hu₀_v]) (by intro k hk; simp at hk)
      have hPos : 0 < us.length := List.length_pos_of_ne_nil hus_ne
      have hLastLt : us.length - 1 < us.length := Nat.sub_lt hPos Nat.zero_lt_one
      have hSink : ∀ w : R3, (us[us.length - 1]'hLastLt, w) ∉ arrows := by
        rcases hEnd with hCyc | hSnk
        · exfalso
          exact hu₀_nsnd (List.mem_map.mpr ⟨_, hCyc hLastLt, rfl⟩)
        · exact hSnk hLastLt
      let S : Set R3 := {u : R3 | u ∈ us}
      have hS_closed : ∀ e ∈ arrows, e.1 ∈ S ↔ e.2 ∈ S := by
        intro e he
        rcases e with ⟨a, c⟩
        constructor
        · intro ha
          rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
          have hk_lt : k + 1 < us.length := by
            by_contra hge
            have hk_eq : k = us.length - 1 := by omega
            subst hk_eq
            exact hSink c he
          have hc_eq : c = us[k + 1]'hk_lt := hOutUniq he (hus_chain k hk_lt)
          rw [hc_eq]
          exact List.getElem_mem _
        · intro hc
          rcases List.mem_iff_getElem.mp hc with ⟨k, hk, rfl⟩
          have hk_pos : 0 < k := by
            by_contra hk0
            have hk_z : k = 0 := by omega
            subst hk_z
            rw [hus0 hPos] at he
            exact hu₀_nsnd (List.mem_map.mpr ⟨(a, e₀.1), he, rfl⟩)
          have hk_pred : (k - 1) + 1 < us.length := by omega
          have hEdge : (us[k - 1]'(Nat.lt_of_succ_lt hk_pred), us[k]'hk) ∈ arrows := by
            convert hus_chain (k - 1) hk_pred using 2
            congr 1; omega
          have ha_eq : a = us[k - 1]'(Nat.lt_of_succ_lt hk_pred) := hInUniq he hEdge
          rw [ha_eq]
          exact List.getElem_mem _
      have he₀_in_S : e₀.1 ∈ S := by
        rw [← hus0 hPos]
        exact List.getElem_mem _
      have hAllS : ∀ e ∈ arrows, e.1 ∈ S := by
        rcases hConn S hS_closed with hAll | hNone
        · exact hAll
        · exfalso; exact hNone e₀ he₀ he₀_in_S
      have he₀2_in_S : e₀.2 ∈ S := (hS_closed e₀ he₀).mp he₀_in_S
      have hus_ge2 : 2 ≤ us.length := by
        rcases List.mem_iff_getElem.mp he₀_in_S with ⟨i₁, hi₁, h1⟩
        rcases List.mem_iff_getElem.mp he₀2_in_S with ⟨i₂, hi₂, h2⟩
        have hne : i₁ ≠ i₂ := by
          intro heq; subst heq
          exact (hValid e₀ he₀).2.2 (h1.symm.trans h2)
        omega
      have hv_notin : v ∉ us := fun hv => hus_v v hv rfl
      refine ⟨us, hus_nodup, hv_notin, Or.inr ⟨hus_ge2, ?_⟩⟩
      let pathArrows := (List.finRange (us.length - 1)).map fun i =>
        (us[i.val]'(by omega), us[i.val + 1]'(by omega))
      have hPathFstNodup : (pathArrows.map Prod.fst).Nodup := by
        rw [List.map_map, List.nodup_iff_injective_getElem]
        intro i j hij
        simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply] at hij
        exact Fin.ext ((hus_nodup.getElem_inj_iff).mp hij)
      have hPathNodup : pathArrows.Nodup := List.Nodup.of_map Prod.fst hPathFstNodup
      rw [List.perm_ext_iff_of_nodup hArrNodup hPathNodup]
      intro e
      constructor
      · intro he
        have haS : e.1 ∈ us := hAllS e he
        rcases List.mem_iff_getElem.mp haS with ⟨k, hk, hk_eq⟩
        have hk_lt : k < us.length - 1 := by
          by_contra hge
          have hk_last : k = us.length - 1 := by omega
          subst hk_last
          have he' : (us[us.length - 1]'hLastLt, e.2) ∈ arrows := by rwa [hk_eq]
          exact hSink e.2 he'
        have hc_eq : e.2 = us[k + 1]'(by omega) := by
          have he' : (us[k]'hk, e.2) ∈ arrows := by rwa [hk_eq]
          exact hOutUniq he' (hus_chain k (by omega))
        refine List.mem_map.mpr ⟨⟨k, hk_lt⟩, List.mem_finRange _, ?_⟩
        exact Prod.ext hk_eq hc_eq.symm
      · intro he
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        exact hus_chain i.val (by omega)
    · push_neg at hSource
      have hEqFstSnd : ∀ u : R3, u ∈ arrows.map Prod.fst ↔ u ∈ arrows.map Prod.snd := by
        have hSub : (arrows.map Prod.fst).toFinset ⊆ (arrows.map Prod.snd).toFinset := by
          intro u hu
          rw [List.mem_toFinset] at hu ⊢
          exact hSource u hu
        have hCardFst : (arrows.map Prod.fst).toFinset.card = arrows.length := by
          rw [List.toFinset_card_of_nodup hFst, List.length_map]
        have hCardSnd : (arrows.map Prod.snd).toFinset.card = arrows.length := by
          rw [List.toFinset_card_of_nodup hSnd, List.length_map]
        have hEqSet : (arrows.map Prod.fst).toFinset = (arrows.map Prod.snd).toFinset :=
          Finset.eq_of_subset_of_card_le hSub (by omega)
        intro u
        simpa only [List.mem_toFinset] using Finset.ext_iff.mp hEqSet u
      rcases hThree with ⟨x₀, y₀, z₀, hxy, hyz, hxz, hMem1, hMem2⟩
      have hx₀_v : x₀ ≠ v := (hValid (x₀, y₀) hMem1).1
      obtain ⟨us, hus_ne, hus0, hus_nodup, hus_v, hus_chain, hEnd⟩ :=
        hExtend x₀ hx₀_v arrows.length [x₀] (by simp; omega) (by simp) (by simp)
          (List.nodup_singleton _) (by simp [hx₀_v]) (by intro k hk; simp at hk)
      have hPos : 0 < us.length := List.length_pos_of_ne_nil hus_ne
      have hLastLt : us.length - 1 < us.length := Nat.sub_lt hPos Nat.zero_lt_one
      have hClose : (us[us.length - 1]'hLastLt, x₀) ∈ arrows := by
        rcases hEnd with hCyc | hSnk
        · exact hCyc hLastLt
        · exfalso
          have hInFst : us[us.length - 1]'hLastLt ∈ arrows.map Prod.fst := by
            by_cases h1 : us.length = 1
            · have hIdx : us.length - 1 = 0 := by omega
              have hEqX : us[us.length - 1]'hLastLt = x₀ := by
                simpa [hIdx] using hus0 hPos
              rw [hEqX]
              exact List.mem_map.mpr ⟨(x₀, y₀), hMem1, rfl⟩
            · have hPred : (us.length - 2) + 1 < us.length := by omega
              have hEdge : (us[us.length - 2]'(Nat.lt_of_succ_lt hPred),
                            us[us.length - 1]'hLastLt) ∈ arrows := by
                convert hus_chain (us.length - 2) hPred using 2
                congr 1; omega
              exact (hEqFstSnd _).mpr (List.mem_map.mpr ⟨_, hEdge, rfl⟩)
          rcases List.mem_map.mp hInFst with ⟨e, he, he_fst⟩
          have he' : (us[us.length - 1]'hLastLt, e.2) ∈ arrows := by rwa [← he_fst]
          exact hSnk hLastLt e.2 he'
      have hCycStep : ∀ j : Fin us.length,
          (us[j.val]'j.isLt,
           us[(j.val + 1) % us.length]'(Nat.mod_lt _ hPos)) ∈ arrows := by
        intro j
        by_cases hj : j.val + 1 < us.length
        · have hMod : (j.val + 1) % us.length = j.val + 1 := Nat.mod_eq_of_lt hj
          convert hus_chain j.val hj using 2
          congr 1
        · have hj_eq : j.val = us.length - 1 := by omega
          have hMod : (j.val + 1) % us.length = 0 := by
            rw [show j.val + 1 = us.length by omega, Nat.mod_self]
          have h0_eq : us[(j.val + 1) % us.length]'(Nat.mod_lt _ hPos) = x₀ := by
            simpa [hMod] using hus0 hPos
          rw [h0_eq]
          convert hClose using 2
          congr 1
      let S : Set R3 := {u : R3 | u ∈ us}
      have hS_closed : ∀ e ∈ arrows, e.1 ∈ S ↔ e.2 ∈ S := by
        intro e he
        rcases e with ⟨a, c⟩
        constructor
        · intro ha
          rcases List.mem_iff_getElem.mp ha with ⟨j, hj, rfl⟩
          have hc_eq : c = us[(j + 1) % us.length]'(Nat.mod_lt _ hPos) :=
            hOutUniq he (hCycStep ⟨j, hj⟩)
          rw [hc_eq]
          exact List.getElem_mem _
        · intro hc
          rcases List.mem_iff_getElem.mp hc with ⟨j, hj, rfl⟩
          let jp : ℕ := (j + us.length - 1) % us.length
          have hjp_lt : jp < us.length := Nat.mod_lt _ hPos
          have hjp_succ : (jp + 1) % us.length = j := by
            dsimp only [jp]
            by_cases hj0 : j = 0
            · subst hj0
              simp only [zero_add]
              rw [Nat.mod_eq_of_lt (by omega : us.length - 1 < us.length),
                  show us.length - 1 + 1 = us.length by omega, Nat.mod_self]
            · rw [show j + us.length - 1 = (j - 1) + us.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j - 1 < us.length),
                  show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
          have hEdge : (us[jp]'hjp_lt, us[j]'hj) ∈ arrows := by
            convert hCycStep ⟨jp, hjp_lt⟩ using 2
            congr 1; exact hjp_succ.symm
          have ha_eq : a = us[jp]'hjp_lt := hInUniq he hEdge
          rw [ha_eq]
          exact List.getElem_mem _
      have hx₀_in_S : x₀ ∈ S := by
        rw [← hus0 hPos]
        exact List.getElem_mem _
      have hAllS : ∀ e ∈ arrows, e.1 ∈ S := by
        rcases hConn S hS_closed with hAll | hNone
        · exact hAll
        · exfalso; exact hNone (x₀, y₀) hMem1 hx₀_in_S
      have hy₀_in_S : y₀ ∈ S := hAllS (y₀, z₀) hMem2
      have hz₀_in_S : z₀ ∈ S := (hS_closed (y₀, z₀) hMem2).mp hy₀_in_S
      have hus_ge3 : 3 ≤ us.length := by
        rcases List.mem_iff_getElem.mp hx₀_in_S with ⟨i₁, hi₁, h1⟩
        rcases List.mem_iff_getElem.mp hy₀_in_S with ⟨i₂, hi₂, h2⟩
        rcases List.mem_iff_getElem.mp hz₀_in_S with ⟨i₃, hi₃, h3⟩
        have h12 : i₁ ≠ i₂ := by intro h; subst h; exact hxy (h1.symm.trans h2)
        have h23 : i₂ ≠ i₃ := by intro h; subst h; exact hyz (h2.symm.trans h3)
        have h13 : i₁ ≠ i₃ := by intro h; subst h; exact hxz (h1.symm.trans h3)
        omega
      have hv_notin : v ∉ us := fun hv => hus_v v hv rfl
      refine ⟨us, hus_nodup, hv_notin, Or.inl ⟨hus_ge3, ?_⟩⟩
      let cycArrows := (List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt, us[(i.val + 1) % us.length]'(Nat.mod_lt _ hPos))
      have hCycFstNodup : (cycArrows.map Prod.fst).Nodup := by
        rw [List.map_map, List.nodup_iff_injective_getElem]
        intro i j hij
        simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply] at hij
        exact Fin.ext ((hus_nodup.getElem_inj_iff).mp hij)
      have hCycNodup : cycArrows.Nodup := List.Nodup.of_map Prod.fst hCycFstNodup
      rw [List.perm_ext_iff_of_nodup hArrNodup hCycNodup]
      intro e
      constructor
      · intro he
        have haS : e.1 ∈ us := hAllS e he
        rcases List.mem_iff_getElem.mp haS with ⟨j, hj, hj_eq⟩
        have hc_eq : e.2 = us[(j + 1) % us.length]'(Nat.mod_lt _ hPos) := by
          have he' : (us[j]'hj, e.2) ∈ arrows := by rwa [hj_eq]
          exact hOutUniq he' (hCycStep ⟨j, hj⟩)
        refine List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_finRange _, ?_⟩
        exact Prod.ext hj_eq hc_eq.symm
      · intro he
        rcases List.mem_map.mp he with ⟨i, _, rfl⟩
        exact hCycStep i
  have hs2 :
      ∀ (stars_base : List (R3 × List R3)) (S_raw : List AnnTri3),
        S_raw = stars_base.flatMap (fun s => pullbackStarTris s.1 s.2) →
        (stars_base.map Prod.fst).Nodup →
        (∀ s ∈ stars_base, 3 ≤ s.2.length ∧ s.2.Nodup) →
        (∀ s₁ ∈ stars_base, ∀ s₂ ∈ stars_base, ∀ q ∈ s₂.2, s₁.1 ≠ q) →
        (annDirEdges S_raw).Nodup →
        (∀ t ∈ S_raw, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) →
        (∀ t₁ ∈ S_raw, ∀ t₂ ∈ S_raw,
          annTriSet t₁ ∩ annTriSet t₂ =
            convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) →
        (∀ e ∈ annBdryEdges S_raw,
          ∃ s ∈ stars_base, ∃ j : Fin s.2.length,
            (s.1, s.2[j.val]'j.isLt,
              s.2[(j.val + 1) % s.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∈ S_raw ∧
            e = (s.2[j.val]'j.isLt,
                 s.2[(j.val + 1) % s.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) ∧
        (∀ v ∈ stars_base.map Prod.fst, IsValidVertexFan (annLinkArrows S_raw v) v) ∧
        (∀ q ∈ annSurfVerts S_raw,
          q ∉ stars_base.map Prod.fst →
          ∀ Z_q : Set R3,
            IsPreconnected Z_q →
            (∀ t ∈ S_raw, q ∉ ({t.1, t.2.1, t.2.2} : Set R3) → Disjoint Z_q (annTriSet t)) →
            Z_q ⊆ annSurfCarrier S_raw \ {q} →
            (∀ t ∈ S_raw, q ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
              (Z_q ∩ (annTriSet t \ {q})).Nonempty) →
            let arrows := annLinkArrows S_raw q
            (arrows.map Prod.fst).Nodup ∧
            (arrows.map Prod.snd).Nodup ∧
            (∀ e ∈ arrows, e.1 ≠ q ∧ e.2 ≠ q ∧ e.1 ≠ e.2) ∧
            (∃ x y z : R3, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ (x, y) ∈ arrows ∧ (y, z) ∈ arrows) ∧
            (∀ S : Set R3,
              (∀ e ∈ arrows, e.1 ∈ S ↔ e.2 ∈ S) →
              (∀ e ∈ arrows, e.1 ∈ S) ∨ (∀ e ∈ arrows, e.1 ∉ S))) := by
    intro stars_base S_raw hSraw hNodup_base hLenNodup hDisj_base hNodup_edges hNonColl hSimpInter
    have hStarTriMem : ∀ s ∈ stars_base, ∀ j : Fin s.2.length,
        (s.1, s.2[j.val]'j.isLt,
         s.2[(j.val + 1) % s.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∈ S_raw := by
      intro s hs j
      rw [hSraw, List.mem_flatMap]
      exact ⟨s, hs, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
    have hModPrevSucc : ∀ {k j : ℕ}, 1 ≤ k → j < k → ((j + k - 1) % k + 1) % k = j := by
      intro k j hk1 hj
      by_cases hj0 : j = 0
      · subst hj0
        simp only [zero_add]
        rw [Nat.mod_eq_of_lt (by omega : k - 1 < k),
            show k - 1 + 1 = k by omega, Nat.mod_self]
      · rw [show j + k - 1 = (j - 1) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j - 1 < k),
            show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [annBdryEdges, List.mem_filter, decide_eq_true_eq] at he
      rcases he with ⟨he_dir, he_nrev⟩
      simp only [annDirEdges, List.mem_flatMap] at he_dir
      rcases he_dir with ⟨t, ht_S, he_t⟩
      have ht_S' := ht_S
      rw [hSraw, List.mem_flatMap] at ht_S'
      rcases ht_S' with ⟨s, hs, ht_star⟩
      rcases List.mem_map.mp ht_star with ⟨j, _, rfl⟩
      have hk3 : 3 ≤ s.2.length := (hLenNodup s hs).1
      have hk_pos : 0 < s.2.length := by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
      rcases he_t with rfl | rfl | rfl
      · exfalso
        let jp : Fin s.2.length := ⟨(j.val + s.2.length - 1) % s.2.length, Nat.mod_lt _ hk_pos⟩
        have hjp_succ : (jp.val + 1) % s.2.length = j.val :=
          hModPrevSucc (by omega) j.isLt
        have ht_prev := hStarTriMem s hs jp
        apply he_nrev
        simp only [annDirEdges, List.mem_flatMap]
        refine ⟨(s.1, s.2[jp.val]'jp.isLt,
                 s.2[(jp.val + 1) % s.2.length]'(Nat.mod_lt _ hk_pos)), ht_prev, ?_⟩
        simp only [List.mem_cons]
        right; right; left
        refine Prod.ext ?_ rfl
        simp only [hjp_succ]
      · exact ⟨s, hs, j, ht_S, rfl⟩
      · exfalso
        let jn : Fin s.2.length := ⟨(j.val + 1) % s.2.length, Nat.mod_lt _ hk_pos⟩
        have ht_next := hStarTriMem s hs jn
        apply he_nrev
        simp only [annDirEdges, List.mem_flatMap]
        exact ⟨_, ht_next, List.mem_cons_self⟩
    · intro v hv_cent
      let arrowFn : AnnTri3 → Option (R3 × R3) := fun t =>
        if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
        else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
        else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
        else none
      have hLinkEq : annLinkArrows S_raw v =
          stars_base.flatMap (fun s => (pullbackStarTris s.1 s.2).filterMap arrowFn) := by
        change S_raw.filterMap arrowFn = _
        rw [hSraw, List.filterMap_flatMap]
      have hNonMatch : ∀ s : R3 × List R3, s.1 ≠ v → (∀ q ∈ s.2, v ≠ q) →
          (pullbackStarTris s.1 s.2).filterMap arrowFn = [] := by
        intro s hs_ne hs_disj
        rw [List.filterMap_eq_nil_iff]
        intro t ht
        rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
        have hv1 : v ≠ s.1 := hs_ne.symm
        have hv2 : v ≠ s.2[j.val]'j.isLt := hs_disj _ (List.getElem_mem _)
        have hv3 : v ≠ s.2[(j.val + 1) % s.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
          hs_disj _ (List.getElem_mem _)
        simp [arrowFn, hv1, hv2, hv3]
      have hMatch : ∀ qs : List R3,
          (pullbackStarTris v qs).filterMap arrowFn =
            (List.finRange qs.length).map (fun j =>
              (qs[j.val]'j.isLt,
               qs[(j.val + 1) % qs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
        intro qs
        unfold pullbackStarTris
        rw [List.filterMap_map]
        ext1
        all_goals simp [arrowFn]
      rcases List.mem_map.mp hv_cent with ⟨s₀, hs₀, hv_s₀⟩
      have hv_not_rim : ∀ s ∈ stars_base, ∀ q ∈ s.2, v ≠ q := by
        intro s hs q hq
        rw [← hv_s₀]
        exact hDisj_base s₀ hs₀ s hs q hq
      have hInd : ∀ L : List (R3 × List R3),
          (L.map Prod.fst).Nodup →
          v ∈ L.map Prod.fst →
          (∀ s ∈ L, s ∈ stars_base) →
          ∃ s ∈ L, s.1 = v ∧
            L.flatMap (fun s' => (pullbackStarTris s'.1 s'.2).filterMap arrowFn) =
              (List.finRange s.2.length).map (fun j =>
                (s.2[j.val]'j.isLt,
                 s.2[(j.val + 1) % s.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
        intro L
        induction L with
        | nil => intro _ hv_nil _; simp at hv_nil
        | cons hd tl ih =>
          intro hNodL hv_L hSubL
          simp only [List.map_cons, List.nodup_cons] at hNodL
          rcases hNodL with ⟨hNotTl, hNodTl⟩
          by_cases hhd : hd.1 = v
          · refine ⟨hd, List.mem_cons_self, hhd, ?_⟩
            simp only [List.flatMap_cons]
            have hTlNil : tl.flatMap (fun s' => (pullbackStarTris s'.1 s'.2).filterMap arrowFn) = [] := by
              rw [List.flatMap_eq_nil_iff]
              intro s' hs'
              have hs'_ne : s'.1 ≠ v := by
                intro heq; apply hNotTl
                rw [hhd, ← heq]
                exact List.mem_map_of_mem hs'
              exact hNonMatch s' hs'_ne (hv_not_rim s' (hSubL s' (List.mem_cons_of_mem _ hs')))
            rw [hTlNil, List.append_nil, hhd, hMatch]
          · simp only [List.mem_map] at hv_L
            rcases hv_L with ⟨s₁, hs₁, hs₁_eq⟩
            rcases List.mem_cons.mp hs₁ with rfl | hs₁_tl
            · exact absurd hs₁_eq hhd
            · obtain ⟨s, hs_tl, hs_eq, hFlatTl⟩ :=
                ih hNodTl (List.mem_map.mpr ⟨s₁, hs₁_tl, hs₁_eq⟩)
                  (fun s' hs' => hSubL s' (List.mem_cons_of_mem _ hs'))
              refine ⟨s, List.mem_cons_of_mem _ hs_tl, hs_eq, ?_⟩
              simp only [List.flatMap_cons]
              rw [hNonMatch hd hhd (hv_not_rim hd (hSubL hd List.mem_cons_self)),
                  List.nil_append, hFlatTl]
      obtain ⟨s, hs_mem, hs_eq, hFlatEq⟩ := hInd stars_base hNodup_base hv_cent (fun _ h => h)
      obtain ⟨hs_len, hs_nodup⟩ := hLenNodup s hs_mem
      have hv_not_s2 : v ∉ s.2 := fun h => hv_not_rim s hs_mem v h rfl
      refine ⟨s.2, hs_nodup, hv_not_s2, Or.inl ⟨hs_len, ?_⟩⟩
      rw [hLinkEq, hFlatEq]
    · intro q hq_verts hq_ncent Z_q hPre_Z hDisj_Z hSub_Z hHit_Z
      let arrowFn : AnnTri3 → Option (R3 × R3) := fun t =>
        if @decide (q = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
        else if @decide (q = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
        else if @decide (q = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
        else none
      have hTriDist : ∀ t ∈ S_raw, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
        intro t ht
        have hnc := hNonColl t ht
        refine ⟨?_, ?_, ?_⟩
        · intro h; apply hnc; refine Collinear.subset ?_ (collinear_pair ℝ t.1 t.2.2)
          intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inl h.symm
          · exact Or.inr rfl
        · intro h; apply hnc; refine Collinear.subset ?_ (collinear_pair ℝ t.1 t.2.1)
          intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr h.symm
        · intro h; apply hnc; refine Collinear.subset ?_ (collinear_pair ℝ t.1 t.2.1)
          intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inl h.symm
      have hArrowSpec : ∀ t ∈ S_raw, ∀ e : R3 × R3, arrowFn t = some e →
          ({t.1, t.2.1, t.2.2} : Set R3) = {q, e.1, e.2} ∧
          (e.1 ≠ q ∧ e.2 ≠ q ∧ e.1 ≠ e.2) ∧
          (q, e.1) ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (R3 × R3)) ∧
          (e.2, q) ∈ ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (R3 × R3)) := by
        intro t ht e hfn
        obtain ⟨h12, h23, h13⟩ := hTriDist t ht
        dsimp only [arrowFn] at hfn
        simp only [decide_eq_true_eq] at hfn
        split_ifs at hfn with hq1 hq2 hq3
        · injection hfn with he; subst he; subst hq1
          refine ⟨rfl, ⟨h12.symm, h13.symm, h23⟩, by simp, by simp⟩
        · injection hfn with he; subst he; subst hq2
          refine ⟨?_, ⟨h23.symm, h12, h13.symm⟩, by simp, by simp⟩
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · injection hfn with he; subst he; subst hq3
          refine ⟨?_, ⟨h13, h23, h12⟩, by simp, by simp⟩
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hArrowSome : ∀ t : AnnTri3, q ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
          ∃ e : R3 × R3, arrowFn t = some e := by
        intro t hqt
        dsimp only [arrowFn]
        simp only [decide_eq_true_eq]
        split_ifs with h1 h2 h3
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hqt
          rcases hqt with rfl | rfl | rfl <;> contradiction
      have hDegNodup : ∀ K : List AnnTri3,
          (∀ t ∈ K, t ∈ S_raw) →
          (annDirEdges K).Nodup →
          (((K.filterMap arrowFn).map Prod.fst).Nodup ∧
           ((K.filterMap arrowFn).map Prod.snd).Nodup) := by
        intro K
        induction K with
        | nil => intro _ _; simp
        | cons t ts ih =>
          intro hSubK hNodK
          simp only [annDirEdges, List.flatMap_cons, List.nodup_append] at hNodK
          rcases hNodK with ⟨_, hNodTs, hDisjEdges⟩
          obtain ⟨hFstTs, hSndTs⟩ := ih (fun t' ht' => hSubK t' (List.mem_cons_of_mem _ ht')) hNodTs
          cases hOpt : arrowFn t with
          | none =>
            simp only [List.filterMap_cons_none hOpt]
            exact ⟨hFstTs, hSndTs⟩
          | some e =>
            simp only [List.filterMap_cons_some hOpt, List.map_cons, List.nodup_cons]
            obtain ⟨_, _, hOut_t, hIn_t⟩ := hArrowSpec t (hSubK t List.mem_cons_self) e hOpt
            refine ⟨⟨?_, hFstTs⟩, ⟨?_, hSndTs⟩⟩
            · intro hMemFst
              rcases List.mem_map.mp hMemFst with ⟨e', he', he'_fst⟩
              rcases List.mem_filterMap.mp he' with ⟨t', ht', hOpt'⟩
              obtain ⟨_, _, hOut_t', _⟩ :=
                hArrowSpec t' (hSubK t' (List.mem_cons_of_mem _ ht')) e' hOpt'
              have hInTs : (q, e.1) ∈ ts.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) := by
                rw [← he'_fst]
                exact List.mem_flatMap.mpr ⟨t', ht', hOut_t'⟩
              exact hDisjEdges (q, e.1) hOut_t (q, e.1) hInTs rfl
            · intro hMemSnd
              rcases List.mem_map.mp hMemSnd with ⟨e', he', he'_snd⟩
              rcases List.mem_filterMap.mp he' with ⟨t', ht', hOpt'⟩
              obtain ⟨_, _, _, hIn_t'⟩ :=
                hArrowSpec t' (hSubK t' (List.mem_cons_of_mem _ ht')) e' hOpt'
              have hInTs : (e.2, q) ∈ ts.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) := by
                rw [← he'_snd]
                exact List.mem_flatMap.mpr ⟨t', ht', hIn_t'⟩
              exact hDisjEdges (e.2, q) hIn_t (e.2, q) hInTs rfl
      obtain ⟨hNodFst, hNodSnd⟩ := hDegNodup S_raw (fun _ h => h) hNodup_edges
      have hValid : ∀ e ∈ annLinkArrows S_raw q, e.1 ≠ q ∧ e.2 ≠ q ∧ e.1 ≠ e.2 := by
        intro e he
        rcases List.mem_filterMap.mp he with ⟨t, ht, hOpt⟩
        exact (hArrowSpec t ht e hOpt).2.1
      have hThree : ∃ x y z : R3, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
          (x, y) ∈ annLinkArrows S_raw q ∧ (y, z) ∈ annLinkArrows S_raw q := by
        have hq_flat : q ∈ S_raw.flatMap (fun t => [t.1, t.2.1, t.2.2]) := by
          simpa only [annSurfVerts, List.mem_dedup] using hq_verts
        rcases List.mem_flatMap.mp hq_flat with ⟨t₀, ht₀, hq_t₀⟩
        rw [hSraw, List.mem_flatMap] at ht₀
        rcases ht₀ with ⟨s, hs, ht₀_star⟩
        rcases List.mem_map.mp ht₀_star with ⟨j_t, _, rfl⟩
        have hq_ne_s1 : q ≠ s.1 := fun h => hq_ncent (h ▸ List.mem_map_of_mem hs)
        have hq_in_s2 : q ∈ s.2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_t₀
          rcases hq_t₀ with h1 | rfl | rfl
          · exact absurd h1 hq_ne_s1
          · exact List.getElem_mem _
          · exact List.getElem_mem _
        obtain ⟨hs_len, hs_nodup⟩ := hLenNodup s hs
        have hk_pos : 0 < s.2.length := by omega
        rcases List.mem_iff_getElem.mp hq_in_s2 with ⟨j₀, hj₀, hq_j₀⟩
        let jn : Fin s.2.length := ⟨(j₀ + 1) % s.2.length, Nat.mod_lt _ hk_pos⟩
        let jp : Fin s.2.length := ⟨(j₀ + s.2.length - 1) % s.2.length, Nat.mod_lt _ hk_pos⟩
        have hjp_succ : (jp.val + 1) % s.2.length = j₀ := hModPrevSucc (by omega) hj₀
        have hjn_ne_jp : jn.val ≠ jp.val := by
          dsimp only [jn, jp]
          by_cases h0 : j₀ = 0
          · subst h0
            rw [Nat.mod_eq_of_lt (by omega : 1 < s.2.length), zero_add,
                Nat.mod_eq_of_lt (by omega : s.2.length - 1 < s.2.length)]
            omega
          · by_cases hlast : j₀ + 1 = s.2.length
            · rw [hlast, Nat.mod_self,
                  show j₀ + s.2.length - 1 = (j₀ - 1) + s.2.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j₀ - 1 < s.2.length)]
              omega
            · rw [Nat.mod_eq_of_lt (by omega : j₀ + 1 < s.2.length),
                  show j₀ + s.2.length - 1 = (j₀ - 1) + s.2.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j₀ - 1 < s.2.length)]
              omega
        have hjn_ne_j0 : jn.val ≠ j₀ := by
          dsimp only [jn]
          by_cases hlast : j₀ + 1 = s.2.length
          · rw [hlast, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega : j₀ + 1 < s.2.length)]; omega
        have hjp_ne_j0 : jp.val ≠ j₀ := by
          intro heq
          have := hjp_succ
          rw [heq] at this
          exact hjn_ne_j0 this
        let x := s.2[jn.val]'jn.isLt
        let y := s.1
        let z := s.2[jp.val]'jp.isLt
        have hxy : x ≠ y := (hDisj_base s hs s hs x (List.getElem_mem _)).symm
        have hyz : y ≠ z := hDisj_base s hs s hs z (List.getElem_mem _)
        have hxz : x ≠ z := fun h => hjn_ne_jp ((hs_nodup.getElem_inj_iff).mp h)
        have hqx : q ≠ x := fun h => by
          rw [← hq_j₀] at h
          exact hjn_ne_j0 ((hs_nodup.getElem_inj_iff).mp h.symm)
        have hqz : q ≠ z := fun h => by
          rw [← hq_j₀] at h
          exact hjp_ne_j0 ((hs_nodup.getElem_inj_iff).mp h.symm)
        refine ⟨x, y, z, hxy, hyz, hxz, ?_, ?_⟩
        · refine List.mem_filterMap.mpr ⟨(y, s.2[j₀]'hj₀, x), hStarTriMem s hs ⟨j₀, hj₀⟩, ?_⟩
          dsimp only [arrowFn, y]
          simp [hq_ne_s1, hq_j₀]
        · have ht_prev : (y, z, s.2[(jp.val + 1) % s.2.length]'(Nat.mod_lt _ hk_pos)) ∈ S_raw :=
            hStarTriMem s hs jp
          have hs_jp1 : s.2[(jp.val + 1) % s.2.length]'(Nat.mod_lt _ hk_pos) = q := by
            rw [← hq_j₀]; congr 1
          refine List.mem_filterMap.mpr ⟨_, ht_prev, ?_⟩
          dsimp only [arrowFn, y]
          simp [hq_ne_s1, hqz, hs_jp1]
      have hClosedUnion : ∀ (P : AnnTri3 → Prop) (L : List AnnTri3),
          IsClosed {z : R3 | ∃ t ∈ L, P t ∧ z ∈ annTriSet t} := by
        intro P L
        induction L with
        | nil =>
          convert isClosed_empty
          ext z; simp
        | cons t ts ih =>
          have hEq : {z : R3 | ∃ t' ∈ t :: ts, P t' ∧ z ∈ annTriSet t'} =
              {z : R3 | P t ∧ z ∈ annTriSet t} ∪ {z : R3 | ∃ t' ∈ ts, P t' ∧ z ∈ annTriSet t'} := by
            ext z; simp [List.mem_cons, or_and_right, exists_or]
          rw [hEq]
          refine IsClosed.union ?_ ih
          by_cases hPt : P t
          · convert (Set.Finite.isCompact_convexHull ℝ
              (((Set.finite_singleton t.2.2).insert t.2.1).insert t.1)).isClosed using 1
            ext z; simp [hPt, annTriSet]
          · convert isClosed_empty
            ext z; simp [hPt]
      have hConn : ∀ S : Set R3,
          (∀ e ∈ annLinkArrows S_raw q, e.1 ∈ S ↔ e.2 ∈ S) →
          (∀ e ∈ annLinkArrows S_raw q, e.1 ∈ S) ∨ (∀ e ∈ annLinkArrows S_raw q, e.1 ∉ S) := by
        intro S hS_inv
        let U₁ : Set R3 := {z : R3 | ∃ t ∈ S_raw, (∃ e, arrowFn t = some e ∧ e.1 ∈ S) ∧ z ∈ annTriSet t}
        let U₂ : Set R3 := {z : R3 | ∃ t ∈ S_raw, (∃ e, arrowFn t = some e ∧ e.1 ∉ S) ∧ z ∈ annTriSet t}
        have hClosed₁ : IsClosed U₁ := hClosedUnion _ S_raw
        have hClosed₂ : IsClosed U₂ := hClosedUnion _ S_raw
        have hSub_U : Z_q ⊆ U₁ ∪ U₂ := by
          intro z hz
          obtain ⟨⟨t, ht, hzt⟩, _⟩ := hSub_Z hz
          have hqt : q ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
            by_contra hnq
            exact Set.disjoint_left.mp (hDisj_Z t ht hnq) hz hzt
          obtain ⟨e, he_opt⟩ := hArrowSome t hqt
          by_cases heS : e.1 ∈ S
          · exact Or.inl ⟨t, ht, ⟨e, he_opt, heS⟩, hzt⟩
          · exact Or.inr ⟨t, ht, ⟨e, he_opt, heS⟩, hzt⟩
        have hDisj_U : Z_q ∩ (U₁ ∩ U₂) = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro z ⟨hz_Z, ⟨t₁, ht₁, ⟨e₁, he₁_opt, he₁_S⟩, hz_t₁⟩, ⟨t₂, ht₂, ⟨e₂, he₂_opt, he₂_nS⟩, hz_t₂⟩⟩
          have hz_neq : z ≠ q := (hSub_Z hz_Z).2
          have he₁_arr : e₁ ∈ annLinkArrows S_raw q := List.mem_filterMap.mpr ⟨t₁, ht₁, he₁_opt⟩
          have he₂_arr : e₂ ∈ annLinkArrows S_raw q := List.mem_filterMap.mpr ⟨t₂, ht₂, he₂_opt⟩
          have he₁2_S : e₁.2 ∈ S := (hS_inv e₁ he₁_arr).mp he₁_S
          have he₂2_nS : e₂.2 ∉ S := fun h => he₂_nS ((hS_inv e₂ he₂_arr).mpr h)
          have hSet₁ := (hArrowSpec t₁ ht₁ e₁ he₁_opt).1
          have hSet₂ := (hArrowSpec t₂ ht₂ e₂ he₂_opt).1
          have hInterSub : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} ⊆ {q} := by
            rw [hSet₁, hSet₂]
            intro w ⟨hw1, hw2⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 hw2 ⊢
            rcases hw1 with rfl | rfl | rfl
            · rfl
            · rcases hw2 with rfl | hw2' | hw2'
              · rfl
              · exact absurd (hw2' ▸ he₁_S) he₂_nS
              · exact absurd (hw2' ▸ he₁_S) he₂2_nS
            · rcases hw2 with rfl | hw2' | hw2'
              · rfl
              · exact absurd (hw2' ▸ he₁2_S) he₂_nS
              · exact absurd (hw2' ▸ he₁2_S) he₂2_nS
          have hz_inter : z ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hz_t₁, hz_t₂⟩
          rw [hSimpInter t₁ ht₁ t₂ ht₂] at hz_inter
          have hz_q : z ∈ ({q} : Set R3) := by
            rw [← @convexHull_singleton ℝ R3 _ _ _ _ q]
            exact convexHull_mono hInterSub hz_inter
          exact hz_neq hz_q
        rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hPre_Z)
            U₁ U₂ hClosed₁ hClosed₂ hSub_U hDisj_U with hZ1 | hZ2
        · left
          intro e he
          by_contra he_nS
          rcases List.mem_filterMap.mp he with ⟨t, ht, he_opt⟩
          have hqt : q ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
            rw [(hArrowSpec t ht e he_opt).1]; simp
          obtain ⟨z, hz_Z, hz_t, _⟩ := hHit_Z t ht hqt
          have hz_U1 : z ∈ U₁ := hZ1 hz_Z
          have hz_U2 : z ∈ U₂ := ⟨t, ht, ⟨e, he_opt, he_nS⟩, hz_t⟩
          exact Set.eq_empty_iff_forall_notMem.mp hDisj_U z ⟨hz_Z, hz_U1, hz_U2⟩
        · right
          intro e he
          intro he_S
          rcases List.mem_filterMap.mp he with ⟨t, ht, he_opt⟩
          have hqt : q ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
            rw [(hArrowSpec t ht e he_opt).1]; simp
          obtain ⟨z, hz_Z, hz_t, _⟩ := hHit_Z t ht hqt
          have hz_U1 : z ∈ U₁ := ⟨t, ht, ⟨e, he_opt, he_S⟩, hz_t⟩
          have hz_U2 : z ∈ U₂ := hZ2 hz_Z
          exact Set.eq_empty_iff_forall_notMem.mp hDisj_U z ⟨hz_Z, hz_U1, hz_U2⟩
      exact ⟨hNodFst, hNodSnd, hValid, hThree, hConn⟩
  have hs3 :
      ∀ (h_tilde Φ_step : R3 → R3) (p : ℝ × ℝ) (ℓ_b ℓ₂ σ₀ r_col : ℝ)
        (S_raw : List AnnTri3) (q : R3),
        Continuous h_tilde →
        Function.Injective h_tilde →
        0 < ℓ_b → ℓ_b < ℓ₂ → 0 < r_col →
        (σ₀ = 1 ∨ σ₀ = -1) →
        (∃ t₀ ∈ S_raw, q ∈ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3)) →
        Φ_step q 0 = σ₀ * ℓ₂ →
        (∀ t ∈ S_raw, q ≠ t.1) →
        (∀ t ∈ S_raw, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) →
        (∀ t₁ ∈ S_raw, ∀ t₂ ∈ S_raw,
          annTriSet t₁ ∩ annTriSet t₂ =
            convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) →
        (∀ x : R3, ℓ_b ≤ σ₀ * x 0 → σ₀ * x 0 ≤ ℓ₂ →
          max (|x 1 - p.1|) (|x 2 - p.2|) = r_col → h_tilde x ∈ annSurfCarrier S_raw) →
        (∀ y ∈ annSurfCarrier S_raw, ℓ_b ≤ σ₀ * Φ_step y 0 →
          h_tilde (Φ_step y) = y ∧ max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) = r_col) →
        (∀ t ∈ S_raw,
          |Φ_step t.1 0| < ℓ₂ ∧
          (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (annTriSet t)) ∧
          ((∀ y ∈ annTriSet t, |Φ_step y 0| ≤ ℓ_b) ∨
           (∀ y ∈ annTriSet t, ℓ_b ≤ |Φ_step y 0|))) →
        ∃ Z_q : Set R3,
          IsPreconnected Z_q ∧
          (∀ t ∈ S_raw, q ∉ ({t.1, t.2.1, t.2.2} : Set R3) → Disjoint Z_q (annTriSet t)) ∧
          Z_q ⊆ annSurfCarrier S_raw \ {q} ∧
          (∀ t ∈ S_raw, q ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
            (Z_q ∩ (annTriSet t \ {q})).Nonempty) := by
    intro h_tilde Φ_step p ℓ_b ℓ₂ σ₀ r_col S_raw q
      hCont_ht hInj_ht hℓb_pos hℓb_lt_ℓ2 hr_col hσ₀ hq_mem hΦq0 hq_ne_cent hNonColl hSimpInter
      hColFwd hColRev hTriAff
    have hℓ2_pos : 0 < ℓ₂ := lt_trans hℓb_pos hℓb_lt_ℓ2
    have hσ₀_sq : σ₀ * σ₀ = 1 := by rcases hσ₀ with rfl | rfl <;> norm_num
    have hσ₀_abs : ∀ z : ℝ, |σ₀ * z| = |z| := by
      intro z; rcases hσ₀ with rfl | rfl <;> simp
    rcases hq_mem with ⟨t₀, ht₀, hq_t₀⟩
    have hq_in_t₀ : q ∈ annTriSet t₀ := subset_convexHull ℝ _ hq_t₀
    have hq_surf : q ∈ annSurfCarrier S_raw := ⟨t₀, ht₀, hq_in_t₀⟩
    let x_q : R3 := Φ_step q
    have hx_q0 : x_q 0 = σ₀ * ℓ₂ := hΦq0
    have hσ_xq0 : σ₀ * x_q 0 = ℓ₂ := by rw [hx_q0, ← mul_assoc, hσ₀_sq, one_mul]
    obtain ⟨hht_xq, hx_qM⟩ := hColRev q hq_surf (by linarith)
    have hq_not_noninc : ∀ t ∈ S_raw, q ∉ ({t.1, t.2.1, t.2.2} : Set R3) → q ∉ annTriSet t := by
      intro t ht hnq hq_in_t
      have hTwoOther : ∃ a b : R3, ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) = {q, a, b} := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq_t₀
        rcases hq_t₀ with rfl | rfl | rfl
        · exact ⟨t₀.2.1, t₀.2.2, rfl⟩
        · refine ⟨t₀.1, t₀.2.2, ?_⟩
          ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · refine ⟨t₀.1, t₀.2.1, ?_⟩
          ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rcases hTwoOther with ⟨a, b, hSet_t₀⟩
      have hInterSub : ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ {t.1, t.2.1, t.2.2} ⊆ {a, b} := by
        rw [hSet_t₀]
        intro w ⟨hw0, hwt⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw0 ⊢
        rcases hw0 with rfl | hw_ab
        · exact absurd hwt hnq
        · exact hw_ab
      have hq_inter : q ∈ annTriSet t₀ ∩ annTriSet t := ⟨hq_in_t₀, hq_in_t⟩
      rw [hSimpInter t₀ ht₀ t ht] at hq_inter
      have hq_seg : q ∈ segment ℝ a b := by
        rw [← convexHull_pair a b]
        exact convexHull_mono hInterSub hq_inter
      rw [segment_eq_image_lineMap] at hq_seg
      rcases hq_seg with ⟨μ, _, hμ_eq⟩
      have hCol : Collinear ℝ ({q, a, b} : Set R3) := by
        rw [← hμ_eq]
        exact collinear_insert_of_mem_affineSpan_pair (AffineMap.lineMap_mem_affineSpan_pair μ a b)
      rw [← hSet_t₀] at hCol
      exact hNonColl t₀ ht₀ hCol
    let U_bad : Set R3 :=
      {y : R3 | ∃ t ∈ S_raw, q ∉ ({t.1, t.2.1, t.2.2} : Set R3) ∧ y ∈ annTriSet t}
    have hClosed_bad : IsClosed U_bad := by
      have hClosedL : ∀ L : List AnnTri3,
          IsClosed {y : R3 | ∃ t ∈ L, q ∉ ({t.1, t.2.1, t.2.2} : Set R3) ∧ y ∈ annTriSet t} := by
        intro L
        induction L with
        | nil =>
          convert isClosed_empty
          ext y; simp
        | cons t ts ih =>
          have hEq : {y : R3 | ∃ t' ∈ t :: ts, q ∉ ({t'.1, t'.2.1, t'.2.2} : Set R3) ∧ y ∈ annTriSet t'} =
              {y : R3 | q ∉ ({t.1, t.2.1, t.2.2} : Set R3) ∧ y ∈ annTriSet t} ∪
              {y : R3 | ∃ t' ∈ ts, q ∉ ({t'.1, t'.2.1, t'.2.2} : Set R3) ∧ y ∈ annTriSet t'} := by
            ext y; simp [List.mem_cons, or_and_right, exists_or]
          rw [hEq]
          refine IsClosed.union ?_ ih
          by_cases hqt : q ∈ ({t.1, t.2.1, t.2.2} : Set R3)
          · convert isClosed_empty
            ext y; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hnq _; exact absurd hqt hnq
          · convert (Set.Finite.isCompact_convexHull ℝ
              (((Set.finite_singleton t.2.2).insert t.2.1).insert t.1)).isClosed using 1
            ext y; simp only [Set.mem_setOf_eq, annTriSet]
            exact ⟨fun h => h.2, fun h => ⟨hqt, h⟩⟩
      exact hClosedL S_raw
    have hx_q_good : x_q ∈ h_tilde ⁻¹' U_badᶜ := by
      change ¬ ∃ t ∈ S_raw, q ∉ ({t.1, t.2.1, t.2.2} : Set R3) ∧ h_tilde x_q ∈ annTriSet t
      rintro ⟨t, ht, hnq, hqt⟩
      have hqt' : q ∈ annTriSet t := by rwa [← hht_xq]
      exact hq_not_noninc t ht hnq hqt'
    have hOpen_good : IsOpen (h_tilde ⁻¹' U_badᶜ) :=
      hClosed_bad.isOpen_compl.preimage hCont_ht
    obtain ⟨r_avoid, hr_avoid, hBall_good⟩ := Metric.isOpen_iff.mp hOpen_good x_q hx_q_good
    let g₁ : ℝ := if |x_q 1 - p.1| < r_col then (r_col - |x_q 1 - p.1|) / 2 else r_col
    let g₂ : ℝ := if |x_q 2 - p.2| < r_col then (r_col - |x_q 2 - p.2|) / 2 else r_col
    have hg₁_pos : 0 < g₁ := by dsimp [g₁]; split_ifs with h <;> linarith
    have hg₂_pos : 0 < g₂ := by dsimp [g₂]; split_ifs with h <;> linarith
    let δ₀ : ℝ := min ((ℓ₂ - ℓ_b) / 2) (min (r_col / 2) (min (r_avoid / 3) (min g₁ g₂)))
    have hδ₀_pos : 0 < δ₀ :=
      lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (lt_min hg₁_pos hg₂_pos)))
    have hδ₀_le_ℓ : δ₀ ≤ (ℓ₂ - ℓ_b) / 2 := min_le_left _ _
    have hδ₀_le_r : δ₀ ≤ r_col / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ₀_le_av : δ₀ ≤ r_avoid / 3 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ₀_le_g1 : δ₀ ≤ g₁ :=
      le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hδ₀_le_g2 : δ₀ ≤ g₂ :=
      le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    let P_int : Set R3 :=
      {x : R3 | ℓ₂ - δ₀ < σ₀ * x 0 ∧ σ₀ * x 0 < ℓ₂ ∧
        max (|x 1 - p.1|) (|x 2 - p.2|) = r_col ∧
        |x 1 - x_q 1| < δ₀ ∧ |x 2 - x_q 2| < δ₀}
    let Z_q : Set R3 := h_tilde '' P_int
    have hConvLtLo : ∀ {a b c u v : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → c < u → c < v →
        c < a * u + b * v := by
      intro a b c u v ha hb hab hu hv
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        calc c = (a + b) * c := by rw [hab, one_mul]
          _ = a * c + b * c := by ring
          _ < a * u + b * v := add_lt_add_of_lt_of_le
              (mul_lt_mul_of_pos_left hu ha_pos) (mul_le_mul_of_nonneg_left (le_of_lt hv) hb)
    have hConvLtHi : ∀ {a b d u v : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → u < d → v < d →
        a * u + b * v < d := by
      intro a b d u v ha hb hab hu hv
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        calc a * u + b * v < a * d + b * d := add_lt_add_of_lt_of_le
              (mul_lt_mul_of_pos_left hu ha_pos) (mul_le_mul_of_nonneg_left (le_of_lt hv) hb)
          _ = (a + b) * d := by ring
          _ = d := by rw [hab, one_mul]
    have hConvAbsLt : ∀ {a b c r u v : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        |u - c| < r → |v - c| < r → |(a * u + b * v) - c| < r := by
      intro a b c r u v ha hb hab hu hv
      rw [abs_lt] at hu hv ⊢
      have hEq : (a * u + b * v) - c = a * (u - c) + b * (v - c) := by
        calc (a * u + b * v) - c = (a * u + b * v) - (a + b) * c := by rw [hab, one_mul]
          _ = a * (u - c) + b * (v - c) := by ring
      rw [hEq]
      exact ⟨hConvLtLo ha hb hab hu.1 hv.1, hConvLtHi ha hb hab hu.2 hv.2⟩
    have hConvAbsLe : ∀ {a b c r u v : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        |u - c| ≤ r → |v - c| ≤ r → |(a * u + b * v) - c| ≤ r := by
      intro a b c r u v ha hb hab hu hv
      rw [abs_le] at hu hv ⊢
      have hEq : (a * u + b * v) - c = a * (u - c) + b * (v - c) := by
        calc (a * u + b * v) - c = (a * u + b * v) - (a + b) * c := by rw [hab, one_mul]
          _ = a * (u - c) + b * (v - c) := by ring
      rw [hEq]
      exact ⟨by nlinarith, by nlinarith⟩
    have hSameSignWall : ∀ {u u₀ c : ℝ}, |u₀ - c| = r_col → |u - c| = r_col → |u - u₀| < δ₀ →
        u = u₀ := by
      intro u u₀ c hu₀ hu hdiff
      rcases eq_or_eq_neg_of_abs_eq hu₀ with h0p | h0n <;>
        rcases eq_or_eq_neg_of_abs_eq hu with hp | hn
      · linarith
      · exfalso; have := (abs_lt.mp hdiff).1; have := (abs_lt.mp hdiff).2; linarith
      · exfalso; have := (abs_lt.mp hdiff).1; have := (abs_lt.mp hdiff).2; linarith
      · linarith
    have hPre_Pint : IsPreconnected P_int := by
      have hxq1_le : |x_q 1 - p.1| ≤ r_col := le_trans (le_max_left _ _) (le_of_eq hx_qM)
      have hxq2_le : |x_q 2 - p.2| ≤ r_col := le_trans (le_max_right _ _) (le_of_eq hx_qM)
      by_cases hlt1 : |x_q 1 - p.1| < r_col
      · have hxq2_eq : |x_q 2 - p.2| = r_col := by
          rcases max_choice (|x_q 1 - p.1|) (|x_q 2 - p.2|) with hm1 | hm2 <;> linarith
        have hg1_eq : g₁ = (r_col - |x_q 1 - p.1|) / 2 := if_pos hlt1
        have hP_eq : P_int = {x : R3 | ℓ₂ - δ₀ < σ₀ * x 0 ∧ σ₀ * x 0 < ℓ₂ ∧
            x 2 = x_q 2 ∧ |x 1 - x_q 1| < δ₀} := by
          ext x; constructor
          · rintro ⟨h0a, h0b, hM, h1d, h2d⟩
            have hx1_lt : |x 1 - p.1| < r_col := by
              have htri := abs_add_le (x 1 - x_q 1) (x_q 1 - p.1)
              rw [sub_add_sub_cancel] at htri
              linarith
            have hx2_eq : |x 2 - p.2| = r_col := by
              rcases max_choice (|x 1 - p.1|) (|x 2 - p.2|) with hm1 | hm2 <;> linarith
            exact ⟨h0a, h0b, hSameSignWall hxq2_eq hx2_eq h2d, h1d⟩
          · rintro ⟨h0a, h0b, hx2, h1d⟩
            have hx1_lt : |x 1 - p.1| < r_col := by
              have htri := abs_add_le (x 1 - x_q 1) (x_q 1 - p.1)
              rw [sub_add_sub_cancel] at htri
              linarith
            refine ⟨h0a, h0b, ?_, h1d, by simp [hx2, hδ₀_pos]⟩
            rw [hx2, hxq2_eq, max_eq_right (le_of_lt hx1_lt)]
        rw [hP_eq]
        refine Convex.isPreconnected ?_
        intro x hx y hy a b ha hb hab
        rcases hx with ⟨hx0a, hx0b, hx2, hx1⟩
        rcases hy with ⟨hy0a, hy0b, hy2, hy1⟩
        refine ⟨?_, ?_, ?_, hConvAbsLt ha hb hab hx1 hy1⟩
        · rw [show σ₀ * (a • x + b • y) 0 = a * (σ₀ * x 0) + b * (σ₀ * y 0) by
            change σ₀ * (a * x 0 + b * y 0) = _; ring]
          exact hConvLtLo ha hb hab hx0a hy0a
        · rw [show σ₀ * (a • x + b • y) 0 = a * (σ₀ * x 0) + b * (σ₀ * y 0) by
            change σ₀ * (a * x 0 + b * y 0) = _; ring]
          exact hConvLtHi ha hb hab hx0b hy0b
        · change a * x 2 + b * y 2 = x_q 2
          rw [hx2, hy2]; linear_combination hab * x_q 2
      · by_cases hlt2 : |x_q 2 - p.2| < r_col
        · have hxq1_eq : |x_q 1 - p.1| = r_col := le_antisymm hxq1_le (not_lt.mp hlt1)
          have hg2_eq : g₂ = (r_col - |x_q 2 - p.2|) / 2 := if_pos hlt2
          have hP_eq : P_int = {x : R3 | ℓ₂ - δ₀ < σ₀ * x 0 ∧ σ₀ * x 0 < ℓ₂ ∧
              x 1 = x_q 1 ∧ |x 2 - x_q 2| < δ₀} := by
            ext x; constructor
            · rintro ⟨h0a, h0b, hM, h1d, h2d⟩
              have hx2_lt : |x 2 - p.2| < r_col := by
                have htri := abs_add_le (x 2 - x_q 2) (x_q 2 - p.2)
                rw [sub_add_sub_cancel] at htri
                linarith
              have hx1_eq : |x 1 - p.1| = r_col := by
                rcases max_choice (|x 1 - p.1|) (|x 2 - p.2|) with hm1 | hm2 <;> linarith
              exact ⟨h0a, h0b, hSameSignWall hxq1_eq hx1_eq h1d, h2d⟩
            · rintro ⟨h0a, h0b, hx1, h2d⟩
              have hx2_lt : |x 2 - p.2| < r_col := by
                have htri := abs_add_le (x 2 - x_q 2) (x_q 2 - p.2)
                rw [sub_add_sub_cancel] at htri
                linarith
              refine ⟨h0a, h0b, ?_, by simp [hx1, hδ₀_pos], h2d⟩
              rw [hx1, hxq1_eq, max_eq_left (le_of_lt hx2_lt)]
          rw [hP_eq]
          refine Convex.isPreconnected ?_
          intro x hx y hy a b ha hb hab
          rcases hx with ⟨hx0a, hx0b, hx1, hx2⟩
          rcases hy with ⟨hy0a, hy0b, hy1, hy2⟩
          refine ⟨?_, ?_, ?_, hConvAbsLt ha hb hab hx2 hy2⟩
          · rw [show σ₀ * (a • x + b • y) 0 = a * (σ₀ * x 0) + b * (σ₀ * y 0) by
              change σ₀ * (a * x 0 + b * y 0) = _; ring]
            exact hConvLtLo ha hb hab hx0a hy0a
          · rw [show σ₀ * (a • x + b • y) 0 = a * (σ₀ * x 0) + b * (σ₀ * y 0) by
              change σ₀ * (a * x 0 + b * y 0) = _; ring]
            exact hConvLtHi ha hb hab hx0b hy0b
          · change a * x 1 + b * y 1 = x_q 1
            rw [hx1, hy1]; linear_combination hab * x_q 1
        · have hxq1_eq : |x_q 1 - p.1| = r_col := le_antisymm hxq1_le (not_lt.mp hlt1)
          have hxq2_eq : |x_q 2 - p.2| = r_col := le_antisymm hxq2_le (not_lt.mp hlt2)
          let R₁ : Set R3 := {x : R3 | ℓ₂ - δ₀ < σ₀ * x 0 ∧ σ₀ * x 0 < ℓ₂ ∧
            x 1 = x_q 1 ∧ |x 2 - p.2| ≤ r_col ∧ |x 2 - x_q 2| < δ₀}
          let R₂ : Set R3 := {x : R3 | ℓ₂ - δ₀ < σ₀ * x 0 ∧ σ₀ * x 0 < ℓ₂ ∧
            |x 1 - p.1| ≤ r_col ∧ |x 1 - x_q 1| < δ₀ ∧ x 2 = x_q 2}
          have hP_union : P_int = R₁ ∪ R₂ := by
            ext x; constructor
            · rintro ⟨h0a, h0b, hM, h1d, h2d⟩
              have h1_le : |x 1 - p.1| ≤ r_col := le_trans (le_max_left _ _) (le_of_eq hM)
              have h2_le : |x 2 - p.2| ≤ r_col := le_trans (le_max_right _ _) (le_of_eq hM)
              rcases max_choice (|x 1 - p.1|) (|x 2 - p.2|) with hm1 | hm2
              · rw [hm1] at hM
                exact Or.inl ⟨h0a, h0b, hSameSignWall hxq1_eq hM h1d, h2_le, h2d⟩
              · rw [hm2] at hM
                exact Or.inr ⟨h0a, h0b, h1_le, h1d, hSameSignWall hxq2_eq hM h2d⟩
            · rintro (⟨h0a, h0b, hx1, h2_le, h2d⟩ | ⟨h0a, h0b, h1_le, h1d, hx2⟩)
              · refine ⟨h0a, h0b, ?_, by simp [hx1, hδ₀_pos], h2d⟩
                rw [hx1, hxq1_eq, max_eq_left h2_le]
              · refine ⟨h0a, h0b, ?_, h1d, by simp [hx2, hδ₀_pos]⟩
                rw [hx2, hxq2_eq, max_eq_right h1_le]
          have hConv1 : Convex ℝ R₁ := by
            intro x hx y hy a b ha hb hab
            rcases hx with ⟨hx0a, hx0b, hx1, hx2_le, hx2d⟩
            rcases hy with ⟨hy0a, hy0b, hy1, hy2_le, hy2d⟩
            refine ⟨?_, ?_, ?_, hConvAbsLe ha hb hab hx2_le hy2_le, hConvAbsLt ha hb hab hx2d hy2d⟩
            · rw [show σ₀ * (a • x + b • y) 0 = a * (σ₀ * x 0) + b * (σ₀ * y 0) by
                change σ₀ * (a * x 0 + b * y 0) = _; ring]
              exact hConvLtLo ha hb hab hx0a hy0a
            · rw [show σ₀ * (a • x + b • y) 0 = a * (σ₀ * x 0) + b * (σ₀ * y 0) by
                change σ₀ * (a * x 0 + b * y 0) = _; ring]
              exact hConvLtHi ha hb hab hx0b hy0b
            · change a * x 1 + b * y 1 = x_q 1
              rw [hx1, hy1]; linear_combination hab * x_q 1
          have hConv2 : Convex ℝ R₂ := by
            intro x hx y hy a b ha hb hab
            rcases hx with ⟨hx0a, hx0b, hx1_le, hx1d, hx2⟩
            rcases hy with ⟨hy0a, hy0b, hy1_le, hy1d, hy2⟩
            refine ⟨?_, ?_, hConvAbsLe ha hb hab hx1_le hy1_le, hConvAbsLt ha hb hab hx1d hy1d, ?_⟩
            · rw [show σ₀ * (a • x + b • y) 0 = a * (σ₀ * x 0) + b * (σ₀ * y 0) by
                change σ₀ * (a * x 0 + b * y 0) = _; ring]
              exact hConvLtLo ha hb hab hx0a hy0a
            · rw [show σ₀ * (a • x + b • y) 0 = a * (σ₀ * x 0) + b * (σ₀ * y 0) by
                change σ₀ * (a * x 0 + b * y 0) = _; ring]
              exact hConvLtHi ha hb hab hx0b hy0b
            · change a * x 2 + b * y 2 = x_q 2
              rw [hx2, hy2]; linear_combination hab * x_q 2
          let x_mid : R3 := BraidClosure.mkR3 (σ₀ * (ℓ₂ - δ₀ / 2)) (x_q 1) (x_q 2)
          have hx_mid0 : σ₀ * x_mid 0 = ℓ₂ - δ₀ / 2 := by
            change σ₀ * (σ₀ * (ℓ₂ - δ₀ / 2)) = _
            rw [← mul_assoc, hσ₀_sq, one_mul]
          have hx_mid_R1 : x_mid ∈ R₁ := by
            refine ⟨by rw [hx_mid0]; linarith, by rw [hx_mid0]; linarith, ?_, ?_, ?_⟩
            · simp [x_mid, BraidClosure.mkR3]
            · simp [x_mid, BraidClosure.mkR3, hxq2_eq]
            · simp [x_mid, BraidClosure.mkR3, hδ₀_pos]
          have hx_mid_R2 : x_mid ∈ R₂ := by
            refine ⟨by rw [hx_mid0]; linarith, by rw [hx_mid0]; linarith, ?_, ?_, ?_⟩
            · simp [x_mid, BraidClosure.mkR3, hxq1_eq]
            · simp [x_mid, BraidClosure.mkR3, hδ₀_pos]
            · simp [x_mid, BraidClosure.mkR3]
          rw [hP_union]
          exact IsPreconnected.union x_mid hx_mid_R1 hx_mid_R2
            hConv1.isPreconnected hConv2.isPreconnected
    have hPre_Z : IsPreconnected Z_q := hPre_Pint.image h_tilde hCont_ht.continuousOn
    have hDisj_Z : ∀ t ∈ S_raw, q ∉ ({t.1, t.2.1, t.2.2} : Set R3) → Disjoint Z_q (annTriSet t) := by
      intro t ht hnq
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx_P, rfl⟩ hxt
      rcases hx_P with ⟨h0a, h0b, _, h1d, h2d⟩
      have h0_diff : |x 0 - x_q 0| < δ₀ := by
        rw [← hσ₀_abs (x 0 - x_q 0), mul_sub, hσ_xq0, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hsq0 : (x 0 - x_q 0) ^ 2 < δ₀ ^ 2 := by
        have := abs_lt.mp h0_diff; nlinarith
      have hsq1 : (x 1 - x_q 1) ^ 2 < δ₀ ^ 2 := by
        have := abs_lt.mp h1d; nlinarith
      have hsq2 : (x 2 - x_q 2) ^ 2 < δ₀ ^ 2 := by
        have := abs_lt.mp h2d; nlinarith
      have hNormSq : ‖x - x_q‖ ^ 2 = (x 0 - x_q 0) ^ 2 + (x 1 - x_q 1) ^ 2 + (x 2 - x_q 2) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        have h0' : ‖(x - x_q).ofLp 0‖ ^ 2 = (x 0 - x_q 0) ^ 2 := by simp [Real.norm_eq_abs]
        have h1' : ‖(x - x_q).ofLp 1‖ ^ 2 = (x 1 - x_q 1) ^ 2 := by simp [Real.norm_eq_abs]
        have h2' : ‖(x - x_q).ofLp 2‖ ^ 2 = (x 2 - x_q 2) ^ 2 := by simp [Real.norm_eq_abs]
        linarith
      have hDist_lt : dist x x_q < r_avoid := by
        rw [dist_eq_norm]
        have hnn : 0 ≤ ‖x - x_q‖ := norm_nonneg _
        nlinarith
      have hx_good := hBall_good hDist_lt
      simp only [Set.mem_preimage, Set.mem_compl_iff, U_bad, Set.mem_setOf_eq] at hx_good
      exact hx_good ⟨t, ht, hnq, hxt⟩
    have hSub_Z : Z_q ⊆ annSurfCarrier S_raw \ {q} := by
      rintro _ ⟨x, ⟨h0a, h0b, hM, _, _⟩, rfl⟩
      refine ⟨hColFwd x (by linarith) (le_of_lt h0b) hM, ?_⟩
      intro heq
      rw [← hht_xq] at heq
      have hx_eq := hInj_ht heq
      rw [hx_eq, hσ_xq0] at h0b
      exact lt_irrefl ℓ₂ h0b
    have hHit_Z : ∀ t ∈ S_raw, q ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
        (Z_q ∩ (annTriSet t \ {q})).Nonempty := by
      intro t ht hqt
      have hq_in_t : q ∈ annTriSet t := subset_convexHull ℝ _ hqt
      have ht1_in_t : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      obtain ⟨ht1_lt, ⟨B_t, hBt_eq⟩, hDich⟩ := hTriAff t ht
      have hCol_t : ∀ y ∈ annTriSet t, ℓ_b ≤ |Φ_step y 0| := by
        rcases hDich with hLo | hHi
        · exfalso
          have hle := hLo q hq_in_t
          rw [hΦq0, hσ₀_abs, abs_of_pos hℓ2_pos] at hle
          linarith
        · exact hHi
      have hσ_t1_lt : σ₀ * Φ_step t.1 0 < ℓ₂ :=
        lt_of_le_of_lt (le_trans (le_abs_self _) (by rw [hσ₀_abs])) ht1_lt
      let Δ_t : ℝ := ℓ₂ - σ₀ * Φ_step t.1 0
      have hΔ_pos : 0 < Δ_t := by dsimp [Δ_t]; linarith
      let M_t : ℝ := max Δ_t (max (|Φ_step t.1 1 - x_q 1|) (|Φ_step t.1 2 - x_q 2|)) + 1
      have hΔ_lt_M : Δ_t < M_t := by
        dsimp [M_t]; linarith [le_max_left Δ_t (max (|Φ_step t.1 1 - x_q 1|) (|Φ_step t.1 2 - x_q 2|))]
      have h1_lt_M : |Φ_step t.1 1 - x_q 1| < M_t := by
        dsimp [M_t]
        have h1 := le_max_left (|Φ_step t.1 1 - x_q 1|) (|Φ_step t.1 2 - x_q 2|)
        have h2 := le_max_right Δ_t (max (|Φ_step t.1 1 - x_q 1|) (|Φ_step t.1 2 - x_q 2|))
        linarith
      have h2_lt_M : |Φ_step t.1 2 - x_q 2| < M_t := by
        dsimp [M_t]
        have h1 := le_max_right (|Φ_step t.1 1 - x_q 1|) (|Φ_step t.1 2 - x_q 2|)
        have h2 := le_max_right Δ_t (max (|Φ_step t.1 1 - x_q 1|) (|Φ_step t.1 2 - x_q 2|))
        linarith
      have hM_pos : 0 < M_t := lt_trans hΔ_pos hΔ_lt_M
      let τ : ℝ := min (1 / 2) (δ₀ / (2 * M_t))
      have hτ_pos : 0 < τ := lt_min (by norm_num) (div_pos hδ₀_pos (by linarith))
      have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
      have hτ_le_div : τ ≤ δ₀ / (2 * M_t) := min_le_right _ _
      have hτM_lt : τ * M_t < δ₀ := by
        have hle : τ * (2 * M_t) ≤ δ₀ :=
          (le_div_iff₀ (by linarith : 0 < 2 * M_t)).mp hτ_le_div
        linarith [mul_pos hτ_pos hM_pos]
      let y_τ : R3 := AffineMap.lineMap q t.1 τ
      have hy_τ_in_t : y_τ ∈ annTriSet t := by
        refine (convex_convexHull ℝ _).segment_subset hq_in_t ht1_in_t ?_
        rw [segment_eq_image_lineMap]
        exact ⟨τ, ⟨le_of_lt hτ_pos, by linarith⟩, rfl⟩
      have hy_τ_neq : y_τ ≠ q := by
        intro heq
        have hmod : (1 - τ) • q + τ • t.1 = q := by
          rwa [← AffineMap.lineMap_apply_module]
        have hsub : τ • (t.1 - q) = 0 := by
          calc τ • (t.1 - q) = ((1 - τ) • q + τ • t.1) - q := by module
            _ = q - q := by rw [hmod]
            _ = 0 := sub_self q
        rcases smul_eq_zero.mp hsub with hτ0 | hdiff0
        · linarith
        · exact hq_ne_cent t ht (sub_eq_zero.mp hdiff0).symm
      let x_τ : R3 := Φ_step y_τ
      have hx_τ_eq : x_τ = (1 - τ) • x_q + τ • Φ_step t.1 := by
        calc x_τ = B_t (AffineMap.lineMap q t.1 τ) := hBt_eq hy_τ_in_t
          _ = AffineMap.lineMap (B_t q) (B_t t.1) τ := B_t.apply_lineMap _ _ _
          _ = AffineMap.lineMap x_q (Φ_step t.1) τ := by
              rw [← hBt_eq hq_in_t, ← hBt_eq ht1_in_t]
          _ = (1 - τ) • x_q + τ • Φ_step t.1 := AffineMap.lineMap_apply_module _ _ _
      have hσ_xτ0 : σ₀ * x_τ 0 = ℓ₂ - τ * Δ_t := by
        have h0 : x_τ 0 = (1 - τ) * x_q 0 + τ * Φ_step t.1 0 := by
          rw [hx_τ_eq]; rfl
        calc σ₀ * x_τ 0 = (1 - τ) * (σ₀ * x_q 0) + τ * (σ₀ * Φ_step t.1 0) := by rw [h0]; ring
          _ = (1 - τ) * ℓ₂ + τ * (ℓ₂ - Δ_t) := by rw [hσ_xq0]; dsimp [Δ_t]; ring
          _ = ℓ₂ - τ * Δ_t := by ring
      have hx_τ0_lo : ℓ₂ - δ₀ < σ₀ * x_τ 0 := by
        rw [hσ_xτ0]; nlinarith
      have hx_τ0_hi : σ₀ * x_τ 0 < ℓ₂ := by
        rw [hσ_xτ0]; nlinarith
      have hx_τ1_lt : |x_τ 1 - x_q 1| < δ₀ := by
        have h1 : x_τ 1 - x_q 1 = τ * (Φ_step t.1 1 - x_q 1) := by
          have hc : x_τ 1 = (1 - τ) * x_q 1 + τ * Φ_step t.1 1 := by rw [hx_τ_eq]; rfl
          linarith
        rw [h1, abs_mul, abs_of_pos hτ_pos]
        nlinarith [abs_nonneg (Φ_step t.1 1 - x_q 1)]
      have hx_τ2_lt : |x_τ 2 - x_q 2| < δ₀ := by
        have h2 : x_τ 2 - x_q 2 = τ * (Φ_step t.1 2 - x_q 2) := by
          have hc : x_τ 2 = (1 - τ) * x_q 2 + τ * Φ_step t.1 2 := by rw [hx_τ_eq]; rfl
          linarith
        rw [h2, abs_mul, abs_of_pos hτ_pos]
        nlinarith [abs_nonneg (Φ_step t.1 2 - x_q 2)]
      obtain ⟨hht_xτ, hx_τM⟩ := hColRev y_τ ⟨t, ht, hy_τ_in_t⟩ (by linarith)
      have hx_τ_P : x_τ ∈ P_int := ⟨hx_τ0_lo, hx_τ0_hi, hx_τM, hx_τ1_lt, hx_τ2_lt⟩
      exact ⟨y_τ, ⟨x_τ, hx_τ_P, hht_xτ⟩, hy_τ_in_t, hy_τ_neq⟩
    exact ⟨Z_q, hPre_Z, hDisj_Z, hSub_Z, hHit_Z⟩
  have hs4 :
      ∀ (h_tilde Φ_step : R3 → R3) (p : ℝ × ℝ) (ℓ_b ℓ₂ σ₀ r_col : ℝ)
        (stars_base : List (R3 × List R3)) (S_raw : List AnnTri3),
        Continuous h_tilde →
        Function.Injective h_tilde →
        0 < ℓ_b → ℓ_b < ℓ₂ → 0 < r_col →
        (σ₀ = 1 ∨ σ₀ = -1) →
        S_raw = stars_base.flatMap (fun s => pullbackStarTris s.1 s.2) →
        (stars_base.map Prod.fst).Nodup →
        (∀ s ∈ stars_base, 3 ≤ s.2.length ∧ s.2.Nodup) →
        (∀ s₁ ∈ stars_base, ∀ s₂ ∈ stars_base, ∀ q ∈ s₂.2, s₁.1 ≠ q) →
        (∀ t ∈ S_raw, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) →
        (∀ t₁ ∈ S_raw, ∀ t₂ ∈ S_raw,
          annTriSet t₁ ∩ annTriSet t₂ =
            convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) →
        (∀ y ∈ annSurfCarrier S_raw, |Φ_step y 0| ≤ ℓ₂) →
        (∀ x : R3, ℓ_b ≤ σ₀ * x 0 → σ₀ * x 0 ≤ ℓ₂ →
          max (|x 1 - p.1|) (|x 2 - p.2|) = r_col →
          h_tilde x ∈ annSurfCarrier S_raw ∧ Φ_step (h_tilde x) = x) →
        (∀ y ∈ annSurfCarrier S_raw, ℓ_b ≤ σ₀ * Φ_step y 0 →
          h_tilde (Φ_step y) = y ∧ max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) = r_col) →
        (∀ t ∈ S_raw,
          |Φ_step t.1 0| < ℓ₂ ∧
          (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (annTriSet t)) ∧
          ((∀ y ∈ annTriSet t, |Φ_step y 0| ≤ ℓ_b) ∨
           (∀ y ∈ annTriSet t, ℓ_b ≤ |Φ_step y 0|))) →
        h_tilde '' {x : R3 | x 0 = σ₀ * ℓ₂ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_col} ⊆
          annBdryCarrier S_raw := by
    intro h_tilde Φ_step p ℓ_b ℓ₂ σ₀ r_col stars_base S_raw
      hCont_ht hInj_ht hℓb_pos hℓb_lt_ℓ2 hr_col hσ₀ hSraw hNodup_base hLenNodup hDisj_base
      hNonColl hSimpInter hΦ_le_ℓ2 hColFwd hColRev hTriAff
    letI : DecidableEq R3 := Classical.decEq R3
    have hℓ2_pos : 0 < ℓ₂ := lt_trans hℓb_pos hℓb_lt_ℓ2
    have hσ₀_sq : σ₀ * σ₀ = 1 := by rcases hσ₀ with rfl | rfl <;> norm_num
    have hσ₀_ne : σ₀ ≠ 0 := by rcases hσ₀ with rfl | rfl <;> norm_num
    have hσ₀_abs : ∀ z : ℝ, |σ₀ * z| = |z| := by
      intro z; rcases hσ₀ with rfl | rfl <;> simp
    have hClosedBdry : IsClosed (annBdryCarrier S_raw) := by
      have hClosedL : ∀ L : List (R3 × R3),
          IsClosed {y : R3 | ∃ e ∈ L, y ∈ segment ℝ e.1 e.2} := by
        intro L
        induction L with
        | nil =>
          convert isClosed_empty
          ext y; simp
        | cons e es ih =>
          have hEq : {y : R3 | ∃ e' ∈ e :: es, y ∈ segment ℝ e'.1 e'.2} =
              segment ℝ e.1 e.2 ∪ {y : R3 | ∃ e' ∈ es, y ∈ segment ℝ e'.1 e'.2} := by
            ext y; simp [List.mem_cons]
          rw [hEq, ← convexHull_pair e.1 e.2]
          exact ((Set.Finite.isCompact_convexHull ℝ
            ((Set.finite_singleton e.2).insert e.1)).isClosed).union ih
      exact hClosedL (annBdryEdges S_raw)
    let mkWallPt (i_wall : Bool) (ε_w s₀ s_free : ℝ) : R3 :=
      if i_wall then BraidClosure.mkR3 s₀ (p.1 + ε_w * r_col) (p.2 + s_free)
      else BraidClosure.mkR3 s₀ (p.1 + s_free) (p.2 + ε_w * r_col)
    let sFix (i_wall : Bool) (X : R3) : ℝ :=
      if i_wall then X 1 - p.1 else X 2 - p.2
    let sFree (i_wall : Bool) (X : R3) : ℝ :=
      if i_wall then X 2 - p.2 else X 1 - p.1
    have hWall0 : ∀ i_wall ε_w s₀ s, (mkWallPt i_wall ε_w s₀ s) 0 = s₀ := by
      intro i_wall ε_w s₀ s; cases i_wall <;> simp [mkWallPt, BraidClosure.mkR3]
    have hWallFix : ∀ i_wall ε_w s₀ s, sFix i_wall (mkWallPt i_wall ε_w s₀ s) = ε_w * r_col := by
      intro i_wall ε_w s₀ s; cases i_wall <;> simp [mkWallPt, sFix, BraidClosure.mkR3]
    have hWallFree : ∀ i_wall ε_w s₀ s, sFree i_wall (mkWallPt i_wall ε_w s₀ s) = s := by
      intro i_wall ε_w s₀ s; cases i_wall <;> simp [mkWallPt, sFree, BraidClosure.mkR3]
    have hWallRecons : ∀ i_wall ε_w (X : R3),
        sFix i_wall X = ε_w * r_col → X = mkWallPt i_wall ε_w (X 0) (sFree i_wall X) := by
      intro i_wall ε_w X hfix
      ext j
      fin_cases j <;> cases i_wall <;> simp [mkWallPt, sFix, sFree, BraidClosure.mkR3] at hfix ⊢ <;> linarith
    have hWallMax : ∀ i_wall (ε_w s₀ s : ℝ), (ε_w = 1 ∨ ε_w = -1) → |s| ≤ r_col →
        max (|(mkWallPt i_wall ε_w s₀ s) 1 - p.1|) (|(mkWallPt i_wall ε_w s₀ s) 2 - p.2|) = r_col := by
      intro i_wall ε_w s₀ s hε_w hs
      cases i_wall <;> rcases hε_w with rfl | rfl <;>
        simp [mkWallPt, BraidClosure.mkR3, abs_of_pos hr_col, hs]
    have hWallCont : ∀ i_wall ε_w s₀, Continuous (fun s : ℝ => mkWallPt i_wall ε_w s₀ s) := by
      intro i_wall ε_w s₀
      let v_dir : R3 := if i_wall then BraidClosure.mkR3 0 0 1 else BraidClosure.mkR3 0 1 0
      have hEq : (fun s : ℝ => mkWallPt i_wall ε_w s₀ s) =
          fun s : ℝ => mkWallPt i_wall ε_w s₀ 0 + s • v_dir := by
        funext s
        ext j
        fin_cases j <;> cases i_wall <;> simp [mkWallPt, v_dir, BraidClosure.mkR3]
      rw [hEq]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hsFree_comb : ∀ i_wall (a b : ℝ) (X Y : R3),
        a + b = 1 →
        sFree i_wall (a • X + b • Y) = a * sFree i_wall X + b * sFree i_wall Y := by
      intro i_wall a b X Y hab
      cases i_wall
      · change (a * X 1 + b * Y 1) - p.1 = a * (X 1 - p.1) + b * (Y 1 - p.1)
        calc (a * X 1 + b * Y 1) - p.1 = (a * X 1 + b * Y 1) - (a + b) * p.1 := by rw [hab, one_mul]
          _ = a * (X 1 - p.1) + b * (Y 1 - p.1) := by ring
      · change (a * X 2 + b * Y 2) - p.2 = a * (X 2 - p.2) + b * (Y 2 - p.2)
        calc (a * X 2 + b * Y 2) - p.2 = (a * X 2 + b * Y 2) - (a + b) * p.2 := by rw [hab, one_mul]
          _ = a * (X 2 - p.2) + b * (Y 2 - p.2) := by ring
    have hsFix_aff : ∀ i_wall (a b : ℝ) (X Y : R3),
        a + b = 1 →
        sFix i_wall (a • X + b • Y) = a * sFix i_wall X + b * sFix i_wall Y := by
      intro i_wall a b X Y hab
      cases i_wall
      · change (a * X 2 + b * Y 2) - p.2 = a * (X 2 - p.2) + b * (Y 2 - p.2)
        calc (a * X 2 + b * Y 2) - p.2 = (a * X 2 + b * Y 2) - (a + b) * p.2 := by rw [hab, one_mul]
          _ = a * (X 2 - p.2) + b * (Y 2 - p.2) := by ring
      · change (a * X 1 + b * Y 1) - p.1 = a * (X 1 - p.1) + b * (Y 1 - p.1)
        calc (a * X 1 + b * Y 1) - p.1 = (a * X 1 + b * Y 1) - (a + b) * p.1 := by rw [hab, one_mul]
          _ = a * (X 1 - p.1) + b * (Y 1 - p.1) := by ring
    have hOpenSideInBdry : ∀ (i_wall : Bool) (ε_w s' : ℝ),
        (ε_w = 1 ∨ ε_w = -1) →
        |s'| < r_col →
        let x' := mkWallPt i_wall ε_w (σ₀ * ℓ₂) s'
        h_tilde x' ∉ annSurfVerts S_raw →
        h_tilde x' ∈ annBdryCarrier S_raw := by
      intro i_wall ε_w s' hε_w hs'_lt x' hz'_nvert
      let z' := h_tilde x'
      have hx'0 : x' 0 = σ₀ * ℓ₂ := hWall0 i_wall ε_w (σ₀ * ℓ₂) s'
      have hσ_x'0 : σ₀ * x' 0 = ℓ₂ := by rw [hx'0, ← mul_assoc, hσ₀_sq, one_mul]
      have hx'M : max (|x' 1 - p.1|) (|x' 2 - p.2|) = r_col :=
        hWallMax i_wall ε_w (σ₀ * ℓ₂) s' hε_w (le_of_lt hs'_lt)
      obtain ⟨hz'_surf, hΦ_z'⟩ := hColFwd x' (by linarith) (by linarith) hx'M
      rcases hz'_surf with ⟨t₁, ht₁, hz'_t₁⟩
      have ht₁_star := ht₁
      rw [hSraw, List.mem_flatMap] at ht₁_star
      rcases ht₁_star with ⟨s₁, hs₁, ht₁_map⟩
      rcases List.mem_map.mp ht₁_map with ⟨j₁, _, rfl⟩
      let b₁ : R3 := s₁.1
      let u₁ : R3 := s₁.2[j₁.val]'j₁.isLt
      let v₁ : R3 := s₁.2[(j₁.val + 1) % s₁.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
      change z' ∈ annTriSet (b₁, u₁, v₁) at hz'_t₁
      change (b₁, u₁, v₁) ∈ S_raw at ht₁
      have huv_dir : (u₁, v₁) ∈ annDirEdges S_raw := by
        simp only [annDirEdges, List.mem_flatMap]
        exact ⟨(b₁, u₁, v₁), ht₁, by simp⟩
      have hu₁_vert : u₁ ∈ annSurfVerts S_raw := by
        simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap]
        exact ⟨(b₁, u₁, v₁), ht₁, by simp⟩
      have hv₁_vert : v₁ ∈ annSurfVerts S_raw := by
        simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap]
        exact ⟨(b₁, u₁, v₁), ht₁, by simp⟩
      have hz'_t₁_copy := hz'_t₁
      have hHullEq : annTriSet (b₁, u₁, v₁) = convexJoin ℝ {b₁} (segment ℝ u₁ v₁) := by
        unfold annTriSet
        rw [show ({b₁, u₁, v₁} : Set R3) = insert b₁ {u₁, v₁} from rfl,
            convexHull_insert ⟨u₁, Set.mem_insert u₁ {v₁}⟩, convexHull_pair]
      rw [hHullEq, mem_convexJoin] at hz'_t₁_copy
      rcases hz'_t₁_copy with ⟨a_b, ha_b, p_uv, hp_uv, hz'_seg⟩
      rw [Set.mem_singleton_iff] at ha_b; subst ha_b
      rw [segment_eq_image_lineMap] at hp_uv hz'_seg
      rcases hp_uv with ⟨μ, hμ, rfl⟩
      rcases hz'_seg with ⟨τ, hτ, hτ_eq⟩
      obtain ⟨hb₁_lt, ⟨B₁, hB₁_eq⟩, _⟩ := hTriAff (b₁, u₁, v₁) ht₁
      have hb₁_in_t₁ : b₁ ∈ annTriSet (b₁, u₁, v₁) := subset_convexHull ℝ _ (by simp)
      have hu₁_in_t₁ : u₁ ∈ annTriSet (b₁, u₁, v₁) := subset_convexHull ℝ _ (by simp)
      have hv₁_in_t₁ : v₁ ∈ annTriSet (b₁, u₁, v₁) := subset_convexHull ℝ _ (by simp)
      have hpuv_in_t₁ : AffineMap.lineMap u₁ v₁ μ ∈ annTriSet (b₁, u₁, v₁) :=
        (convex_convexHull ℝ _).segment_subset hu₁_in_t₁ hv₁_in_t₁
          (by rw [segment_eq_image_lineMap]; exact ⟨μ, hμ, rfl⟩)
      have hx'_comb : x' = (1 - τ) • Φ_step b₁ + τ • ((1 - μ) • Φ_step u₁ + μ • Φ_step v₁) := by
        calc x' = Φ_step z' := hΦ_z'.symm
          _ = B₁ z' := hB₁_eq hz'_t₁
          _ = B₁ (AffineMap.lineMap b₁ (AffineMap.lineMap u₁ v₁ μ) τ) := by rw [hτ_eq]
          _ = AffineMap.lineMap (B₁ b₁) (B₁ (AffineMap.lineMap u₁ v₁ μ)) τ :=
              B₁.apply_lineMap _ _ _
          _ = AffineMap.lineMap (Φ_step b₁) (AffineMap.lineMap (Φ_step u₁) (Φ_step v₁) μ) τ := by
              rw [B₁.apply_lineMap, ← hB₁_eq hb₁_in_t₁, ← hB₁_eq hu₁_in_t₁, ← hB₁_eq hv₁_in_t₁]
          _ = (1 - τ) • Φ_step b₁ + τ • ((1 - μ) • Φ_step u₁ + μ • Φ_step v₁) := by
              rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
      have hσ_b₁ : σ₀ * Φ_step b₁ 0 < ℓ₂ :=
        lt_of_le_of_lt (le_trans (le_abs_self _) (by rw [hσ₀_abs])) hb₁_lt
      have hσ_u₁ : σ₀ * Φ_step u₁ 0 ≤ ℓ₂ :=
        le_trans (le_trans (le_abs_self _) (by rw [hσ₀_abs]))
          (hΦ_le_ℓ2 u₁ ⟨(b₁, u₁, v₁), ht₁, hu₁_in_t₁⟩)
      have hσ_v₁ : σ₀ * Φ_step v₁ 0 ≤ ℓ₂ :=
        le_trans (le_trans (le_abs_self _) (by rw [hσ₀_abs]))
          (hΦ_le_ℓ2 v₁ ⟨(b₁, u₁, v₁), ht₁, hv₁_in_t₁⟩)
      have hCoord0 : ℓ₂ = (1 - τ) * (σ₀ * Φ_step b₁ 0) +
          τ * ((1 - μ) * (σ₀ * Φ_step u₁ 0) + μ * (σ₀ * Φ_step v₁ 0)) := by
        have hc : x' 0 = (1 - τ) * Φ_step b₁ 0 + τ * ((1 - μ) * Φ_step u₁ 0 + μ * Φ_step v₁ 0) := by
          rw [hx'_comb]; rfl
        calc ℓ₂ = σ₀ * x' 0 := hσ_x'0.symm
          _ = _ := by rw [hc]; ring
      rcases hμ with ⟨hμ0, hμ1⟩
      rcases hτ with ⟨hτ0, hτ1⟩
      have hSuv_le : (1 - μ) * (σ₀ * Φ_step u₁ 0) + μ * (σ₀ * Φ_step v₁ 0) ≤ ℓ₂ := by nlinarith
      have hτ_eq_one : τ = 1 := by
        by_contra hne
        have hlt1 : τ < 1 := lt_of_le_of_ne hτ1 hne
        nlinarith
      subst hτ_eq_one
      simp only [AffineMap.lineMap_apply_one] at hτ_eq
      have hz'_seg_uv : z' ∈ segment ℝ u₁ v₁ := by
        rw [segment_eq_image_lineMap]
        exact ⟨μ, ⟨hμ0, hμ1⟩, hτ_eq⟩
      have hμ_ne0 : μ ≠ 0 := by
        intro h0; subst h0
        simp only [AffineMap.lineMap_apply_zero] at hτ_eq
        change z' ∉ annSurfVerts S_raw at hz'_nvert
        rw [← hτ_eq] at hz'_nvert
        exact hz'_nvert hu₁_vert
      have hμ_ne1 : μ ≠ 1 := by
        intro h1; subst h1
        simp only [AffineMap.lineMap_apply_one] at hτ_eq
        change z' ∉ annSurfVerts S_raw at hz'_nvert
        rw [← hτ_eq] at hz'_nvert
        exact hz'_nvert hv₁_vert
      let w₁ : ℝ := 1 - μ
      let w₂ : ℝ := μ
      have hw₁_pos : 0 < w₁ := by dsimp [w₁]; exact lt_of_le_of_ne (by linarith) (by intro h; apply hμ_ne1; linarith)
      have hw₂_pos : 0 < w₂ := lt_of_le_of_ne hμ0 (Ne.symm hμ_ne0)
      have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; ring
      have hσ_u₁_eq : σ₀ * Φ_step u₁ 0 = ℓ₂ := by
        simp only [sub_self, zero_mul, zero_add, one_mul] at hCoord0
        nlinarith
      have hσ_v₁_eq : σ₀ * Φ_step v₁ 0 = ℓ₂ := by
        simp only [sub_self, zero_mul, zero_add, one_mul] at hCoord0
        nlinarith
      have hXu0 : Φ_step u₁ 0 = σ₀ * ℓ₂ := by
        calc Φ_step u₁ 0 = σ₀ * (σ₀ * Φ_step u₁ 0) := by rw [← mul_assoc, hσ₀_sq, one_mul]
          _ = σ₀ * ℓ₂ := by rw [hσ_u₁_eq]
      have hXv0 : Φ_step v₁ 0 = σ₀ * ℓ₂ := by
        calc Φ_step v₁ 0 = σ₀ * (σ₀ * Φ_step v₁ 0) := by rw [← mul_assoc, hσ₀_sq, one_mul]
          _ = σ₀ * ℓ₂ := by rw [hσ_v₁_eq]
      have hx'_uv : x' = w₁ • Φ_step u₁ + w₂ • Φ_step v₁ := by
        simpa [w₁, w₂] using hx'_comb
      have hvu_ndir : (v₁, u₁) ∉ annDirEdges S_raw := by
        intro hvu_dir
        simp only [annDirEdges, List.mem_flatMap] at hvu_dir
        rcases hvu_dir with ⟨t₂, ht₂, hvu_t₂⟩
        have ht₂_star := ht₂
        rw [hSraw, List.mem_flatMap] at ht₂_star
        rcases ht₂_star with ⟨s₂, hs₂, ht₂_map⟩
        rcases List.mem_map.mp ht₂_map with ⟨j₂, _, rfl⟩
        let b₂ : R3 := s₂.1
        let u₂ : R3 := s₂.2[j₂.val]'j₂.isLt
        let v₂ : R3 := s₂.2[(j₂.val + 1) % s₂.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₂.isLt))
        change (b₂, u₂, v₂) ∈ S_raw at ht₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvu_t₂
        have hu₂v₂ : u₂ = v₁ ∧ v₂ = u₁ := by
          rcases hvu_t₂ with h1 | h2 | h3
          · exfalso
            have hb2_eq : b₂ = v₁ := (Prod.mk.inj h1).1.symm
            exact hDisj_base s₂ hs₂ s₁ hs₁ v₁ (List.getElem_mem _) hb2_eq
          · exact ⟨(Prod.mk.inj h2).1.symm, (Prod.mk.inj h2).2.symm⟩
          · exfalso
            have hb2_eq : b₂ = u₁ := (Prod.mk.inj h3).2.symm
            exact hDisj_base s₂ hs₂ s₁ hs₁ u₁ (List.getElem_mem _) hb2_eq
        rcases hu₂v₂ with ⟨hu₂_eq, hv₂_eq⟩
        have ht₂' : (b₂, v₁, u₁) ∈ S_raw := by rwa [← hu₂_eq, ← hv₂_eq]
        have hb₁_ne_b₂ : b₁ ≠ b₂ := by
          intro hb_eq
          rcases List.mem_iff_getElem.mp hs₁ with ⟨idx₁, hidx₁, hs₁_idx⟩
          rcases List.mem_iff_getElem.mp hs₂ with ⟨idx₂, hidx₂, hs₂_idx⟩
          have hidx₁' : idx₁ < (stars_base.map Prod.fst).length := by simpa using hidx₁
          have hidx₂' : idx₂ < (stars_base.map Prod.fst).length := by simpa using hidx₂
          have hFstEq : (stars_base.map Prod.fst)[idx₁]'hidx₁' =
              (stars_base.map Prod.fst)[idx₂]'hidx₂' := by
            simp [hs₁_idx, hs₂_idx, b₁, b₂] at hb_eq ⊢
            exact hb_eq
          have hIdxEq : idx₁ = idx₂ := (hNodup_base.getElem_inj_iff).mp hFstEq
          subst hIdxEq
          have hs_eq : s₁ = s₂ := hs₁_idx.symm.trans hs₂_idx
          subst hs_eq
          obtain ⟨hk1_3, hs1_nod⟩ := hLenNodup s₁ hs₁
          have hj2_eq : j₂.val = (j₁.val + 1) % s₁.2.length :=
            (hs1_nod.getElem_inj_iff).mp hu₂_eq
          have hj1_eq : (j₂.val + 1) % s₁.2.length = j₁.val :=
            (hs1_nod.getElem_inj_iff).mp hv₂_eq
          rw [hj2_eq] at hj1_eq
          by_cases hc1 : j₁.val + 2 < s₁.2.length
          · rw [Nat.mod_eq_of_lt (by omega : j₁.val + 1 < s₁.2.length),
                Nat.mod_eq_of_lt hc1] at hj1_eq
            omega
          · by_cases hc2 : j₁.val + 2 = s₁.2.length
            · rw [Nat.mod_eq_of_lt (by omega : j₁.val + 1 < s₁.2.length),
                  show j₁.val + 1 + 1 = s₁.2.length by omega, Nat.mod_self] at hj1_eq
              omega
            · have hc3 : j₁.val + 1 = s₁.2.length := by omega
              rw [hc3, Nat.mod_self, zero_add,
                  Nat.mod_eq_of_lt (by omega : 1 < s₁.2.length)] at hj1_eq
              omega
        have hInterSeg : annTriSet (b₁, u₁, v₁) ∩ annTriSet (b₂, v₁, u₁) = segment ℝ u₁ v₁ := by
          rw [hSimpInter (b₁, u₁, v₁) ht₁ (b₂, v₁, u₁) ht₂', ← convexHull_pair u₁ v₁]
          congr 1
          have hb₁_nu : b₁ ≠ u₁ := hDisj_base s₁ hs₁ s₁ hs₁ u₁ (List.getElem_mem _)
          have hb₁_nv : b₁ ≠ v₁ := hDisj_base s₁ hs₁ s₁ hs₁ v₁ (List.getElem_mem _)
          ext w
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hw1, hw2⟩
            rcases hw1 with rfl | rfl | rfl
            · rcases hw2 with h_b | h_v | h_u
              · exact absurd h_b hb₁_ne_b₂
              · exact absurd h_v hb₁_nv
              · exact absurd h_u hb₁_nu
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
            · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
        have hPinTri : ∀ t ∈ S_raw, z' ∈ annTriSet t →
            ∀ y ∈ annTriSet t,
              h_tilde (Φ_step y) = y ∧ sFix i_wall (Φ_step y) = ε_w * r_col := by
          intro t ht hz'_in_t
          obtain ⟨_, ⟨B_t, hBt_eq⟩, hDich_t⟩ := hTriAff t ht
          have hAbsGe : ∀ y ∈ annTriSet t, ℓ_b ≤ |Φ_step y 0| := by
            rcases hDich_t with hLo | hHi
            · exfalso
              have hle := hLo z' hz'_in_t
              rw [hΦ_z', hx'0, hσ₀_abs, abs_of_pos hℓ2_pos] at hle
              linarith
            · exact hHi
          have hSignGe : ∀ y ∈ annTriSet t, ℓ_b ≤ σ₀ * Φ_step y 0 := by
            intro y hy
            by_contra hlt
            have hAbs_y := hAbsGe y hy
            rw [← hσ₀_abs (Φ_step y 0)] at hAbs_y
            have hNeg : σ₀ * Φ_step y 0 ≤ -ℓ_b := by
              rcases le_abs.mp hAbs_y with h1 | h2 <;> linarith
            let θ₀ : ℝ := ℓ₂ / (ℓ₂ - σ₀ * Φ_step y 0)
            have hDen_pos : 0 < ℓ₂ - σ₀ * Φ_step y 0 := by linarith
            have hθ₀_pos : 0 < θ₀ := div_pos hℓ2_pos hDen_pos
            have hθ₀_lt1 : θ₀ < 1 := (div_lt_one hDen_pos).mpr (by linarith)
            let y₀ : R3 := AffineMap.lineMap z' y θ₀
            have hy₀_in_t : y₀ ∈ annTriSet t :=
              (convex_convexHull ℝ _).segment_subset hz'_in_t hy
                (by rw [segment_eq_image_lineMap]; exact ⟨θ₀, ⟨le_of_lt hθ₀_pos, le_of_lt hθ₀_lt1⟩, rfl⟩)
            have hΦ_y₀ : Φ_step y₀ = (1 - θ₀) • x' + θ₀ • Φ_step y := by
              calc Φ_step y₀ = B_t (AffineMap.lineMap z' y θ₀) := hBt_eq hy₀_in_t
                _ = AffineMap.lineMap (B_t z') (B_t y) θ₀ := B_t.apply_lineMap _ _ _
                _ = AffineMap.lineMap x' (Φ_step y) θ₀ := by
                    rw [← hBt_eq hz'_in_t, hΦ_z', ← hBt_eq hy]
                _ = (1 - θ₀) • x' + θ₀ • Φ_step y := AffineMap.lineMap_apply_module _ _ _
            have hZero0 : σ₀ * Φ_step y₀ 0 = 0 := by
              have hc : Φ_step y₀ 0 = (1 - θ₀) * x' 0 + θ₀ * Φ_step y 0 := by rw [hΦ_y₀]; rfl
              calc σ₀ * Φ_step y₀ 0
                  = (1 - θ₀) * (σ₀ * x' 0) + θ₀ * (σ₀ * Φ_step y 0) := by rw [hc]; ring
                _ = ℓ₂ - θ₀ * (ℓ₂ - σ₀ * Φ_step y 0) := by rw [hσ_x'0]; ring
                _ = 0 := by dsimp [θ₀]; rw [div_mul_cancel₀ _ (ne_of_gt hDen_pos), sub_self]
            have hAbs0 : |Φ_step y₀ 0| = 0 := by
              rw [← hσ₀_abs (Φ_step y₀ 0), hZero0, abs_zero]
            have hGe_y₀ := hAbsGe y₀ hy₀_in_t
            linarith
          intro y hy
          obtain ⟨hht_y, hMy⟩ := hColRev y ⟨t, ht, hy⟩ (hSignGe y hy)
          refine ⟨hht_y, ?_⟩
          let gap : ℝ := r_col - |s'|
          have hgap_pos : 0 < gap := by dsimp [gap]; linarith
          let D_y : ℝ := |sFree i_wall (Φ_step y) - s'| + |sFix i_wall (Φ_step y) - ε_w * r_col| + 1
          have hDy_pos : 0 < D_y := by
            dsimp [D_y]
            linarith [abs_nonneg (sFree i_wall (Φ_step y) - s'),
                      abs_nonneg (sFix i_wall (Φ_step y) - ε_w * r_col)]
          let θ : ℝ := min (1 / 2) (min gap r_col / (2 * D_y))
          have hθ_pos : 0 < θ :=
            lt_min (by norm_num) (div_pos (lt_min hgap_pos hr_col) (by linarith))
          have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
          have hθ_le_div : θ ≤ min gap r_col / (2 * D_y) := min_le_right _ _
          have hθD_lt : θ * D_y < min gap r_col := by
            have hle : θ * (2 * D_y) ≤ min gap r_col :=
              (le_div_iff₀ (by linarith : 0 < 2 * D_y)).mp hθ_le_div
            linarith [mul_pos hθ_pos hDy_pos]
          let y_θ : R3 := AffineMap.lineMap z' y θ
          have hy_θ_in_t : y_θ ∈ annTriSet t :=
            (convex_convexHull ℝ _).segment_subset hz'_in_t hy
              (by rw [segment_eq_image_lineMap]; exact ⟨θ, ⟨le_of_lt hθ_pos, by linarith⟩, rfl⟩)
          have hΦ_yθ : Φ_step y_θ = (1 - θ) • x' + θ • Φ_step y := by
            calc Φ_step y_θ = B_t (AffineMap.lineMap z' y θ) := hBt_eq hy_θ_in_t
              _ = AffineMap.lineMap (B_t z') (B_t y) θ := B_t.apply_lineMap _ _ _
              _ = AffineMap.lineMap x' (Φ_step y) θ := by
                  rw [← hBt_eq hz'_in_t, hΦ_z', ← hBt_eq hy]
              _ = (1 - θ) • x' + θ • Φ_step y := AffineMap.lineMap_apply_module _ _ _
          have hsFree_yθ : |sFree i_wall (Φ_step y_θ)| < r_col := by
            have hEq : sFree i_wall (Φ_step y_θ) = s' + θ * (sFree i_wall (Φ_step y) - s') := by
              rw [hΦ_yθ, hsFree_comb i_wall (1 - θ) θ x' (Φ_step y) (by ring),
                  hWallFree i_wall ε_w (σ₀ * ℓ₂) s']
              ring
            have htri := abs_add_le s' (θ * (sFree i_wall (Φ_step y) - s'))
            rw [← hEq, abs_mul, abs_of_pos hθ_pos] at htri
            have hlt_gap : θ * D_y < gap := lt_of_lt_of_le hθD_lt (min_le_left _ _)
            have hD_ge : |sFree i_wall (Φ_step y) - s'| < D_y := by
              dsimp [D_y]; linarith [abs_nonneg (sFix i_wall (Φ_step y) - ε_w * r_col)]
            dsimp [gap] at hlt_gap
            nlinarith
          have hMy_θ := (hColRev y_θ ⟨t, ht, hy_θ_in_t⟩ (hSignGe y_θ hy_θ_in_t)).2
          have hMaxFixFree : max (|sFix i_wall (Φ_step y_θ)|) (|sFree i_wall (Φ_step y_θ)|) = r_col := by
            cases i_wall
            · simpa [sFix, sFree, max_comm] using hMy_θ
            · simpa [sFix, sFree] using hMy_θ
          have hsFix_abs : |sFix i_wall (Φ_step y_θ)| = r_col := by
            rcases max_choice (|sFix i_wall (Φ_step y_θ)|) (|sFree i_wall (Φ_step y_θ)|) with hm1 | hm2 <;>
              linarith
          have hsFix_step : sFix i_wall (Φ_step y_θ) =
              ε_w * r_col + θ * (sFix i_wall (Φ_step y) - ε_w * r_col) := by
            rw [hΦ_yθ, hsFix_aff i_wall (1 - θ) θ x' (Φ_step y) (by ring),
                hWallFix i_wall ε_w (σ₀ * ℓ₂) s']
            ring
          have hDiffFix_lt : |sFix i_wall (Φ_step y_θ) - ε_w * r_col| < r_col := by
            have h1 : sFix i_wall (Φ_step y_θ) - ε_w * r_col =
                θ * (sFix i_wall (Φ_step y) - ε_w * r_col) := by linarith
            rw [h1, abs_mul, abs_of_pos hθ_pos]
            have hlt_r : θ * D_y < r_col := lt_of_lt_of_le hθD_lt (min_le_right _ _)
            have hD_ge : |sFix i_wall (Φ_step y) - ε_w * r_col| < D_y := by
              dsimp [D_y]; linarith [abs_nonneg (sFree i_wall (Φ_step y) - s')]
            nlinarith [abs_nonneg (sFix i_wall (Φ_step y) - ε_w * r_col)]
          have hεr_abs : |ε_w * r_col| = r_col := by
            rcases hε_w with rfl | rfl <;> simp [abs_of_pos hr_col]
          have hsFix_yθ_eq : sFix i_wall (Φ_step y_θ) = ε_w * r_col := by
            rcases eq_or_eq_neg_of_abs_eq hsFix_abs with hp | hn <;>
              rcases hε_w with rfl | rfl
            · linarith
            · exfalso; have := (abs_lt.mp hDiffFix_lt).2; linarith
            · exfalso; have := (abs_lt.mp hDiffFix_lt).1; linarith
            · linarith
          have hMul0 : θ * (sFix i_wall (Φ_step y) - ε_w * r_col) = 0 := by linarith
          rcases mul_eq_zero.mp hMul0 with hθ0 | hsub0
          · linarith
          · linarith
        have hu₁_in_t₂ : u₁ ∈ annTriSet (b₂, v₁, u₁) := subset_convexHull ℝ _ (by simp)
        have hv₁_in_t₂ : v₁ ∈ annTriSet (b₂, v₁, u₁) := subset_convexHull ℝ _ (by simp)
        have hb₂_in_t₂ : b₂ ∈ annTriSet (b₂, v₁, u₁) := subset_convexHull ℝ _ (by simp)
        have hz'_in_t₂ : z' ∈ annTriSet (b₂, v₁, u₁) :=
          (convex_convexHull ℝ _).segment_subset hu₁_in_t₂ hv₁_in_t₂ hz'_seg_uv
        have hPin₁ := hPinTri (b₁, u₁, v₁) ht₁ hz'_t₁
        have hPin₂ := hPinTri (b₂, v₁, u₁) ht₂' hz'_in_t₂
        let X_u := Φ_step u₁
        let X_v := Φ_step v₁
        let X_b1 := Φ_step b₁
        let X_b2 := Φ_step b₂
        have hu_ne_v : u₁ ≠ v₁ := by
          intro huv
          apply hNonColl (b₁, u₁, v₁) ht₁
          refine Collinear.subset ?_ (collinear_pair ℝ b₁ u₁)
          intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
          rcases hw with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr huv.symm
        let D_uv : ℝ := sFree i_wall X_v - sFree i_wall X_u
        have hDuv_ne : D_uv ≠ 0 := by
          intro h0
          have hs_eq : sFree i_wall X_v = sFree i_wall X_u := by dsimp [D_uv] at h0; linarith
          have hX_eq : X_v = X_u := by
            rw [hWallRecons i_wall ε_w X_v (hPin₁ v₁ hv₁_in_t₁).2,
                hWallRecons i_wall ε_w X_u (hPin₁ u₁ hu₁_in_t₁).2,
                hXv0, hXu0, hs_eq]
          have huv_eq : v₁ = u₁ := by
            calc v₁ = h_tilde X_v := (hPin₁ v₁ hv₁_in_t₁).1.symm
              _ = h_tilde X_u := by rw [hX_eq]
              _ = u₁ := (hPin₁ u₁ hu₁_in_t₁).1
          exact hu_ne_v huv_eq.symm
        have hs'_comb : s' = w₁ * sFree i_wall X_u + w₂ * sFree i_wall X_v := by
          calc s' = sFree i_wall x' := (hWallFree i_wall ε_w (σ₀ * ℓ₂) s').symm
            _ = w₁ * sFree i_wall X_u + w₂ * sFree i_wall X_v := by
                rw [hx'_uv]; exact hsFree_comb i_wall w₁ w₂ X_u X_v hw_sum
        obtain ⟨hb₂_lt, _, _⟩ := hTriAff (b₂, v₁, u₁) ht₂'
        have hσ_b₂ : σ₀ * X_b2 0 < ℓ₂ :=
          lt_of_le_of_lt (le_trans (le_abs_self _) (by rw [hσ₀_abs])) hb₂_lt
        let Δ₁ : ℝ := ℓ₂ - σ₀ * X_b1 0
        let Δ₂ : ℝ := ℓ₂ - σ₀ * X_b2 0
        have hΔ₁_pos : 0 < Δ₁ := by dsimp [Δ₁]; linarith
        have hΔ₂_pos : 0 < Δ₂ := by dsimp [Δ₂]; linarith
        let q₁_r : ℝ := (sFree i_wall X_b1 - sFree i_wall X_u) / D_uv
        let q₂_r : ℝ := (sFree i_wall X_b2 - sFree i_wall X_u) / D_uv
        let C₁ : ℝ := |q₁_r| + 1
        let C₂ : ℝ := |q₂_r| + 1
        have hC₁_ge1 : 1 ≤ C₁ := by dsimp [C₁]; linarith [abs_nonneg q₁_r]
        have hC₂_ge1 : 1 ≤ C₂ := by dsimp [C₂]; linarith [abs_nonneg q₂_r]
        let w_min : ℝ := min w₁ w₂
        have hw_min_pos : 0 < w_min := lt_min hw₁_pos hw₂_pos
        have hw_min_le1 : w_min ≤ w₁ := min_le_left _ _
        have hw_min_le2 : w_min ≤ w₂ := min_le_right _ _
        let δ : ℝ := (1 / 2) * min (ℓ₂ - ℓ_b) (min (Δ₁ * w_min / C₁) (Δ₂ * w_min / C₂))
        have hδ_pos : 0 < δ := by
          dsimp [δ]
          exact mul_pos (by norm_num) (lt_min (by linarith)
            (lt_min (div_pos (mul_pos hΔ₁_pos hw_min_pos) (by linarith))
                    (div_pos (mul_pos hΔ₂_pos hw_min_pos) (by linarith))))
        let x_star : R3 := mkWallPt i_wall ε_w (σ₀ * (ℓ₂ - δ)) s'
        have hLiftStar : ∀ (t_k : AnnTri3) (b_k : R3),
            t_k ∈ S_raw →
            z' ∈ annTriSet t_k →
            b_k ∈ annTriSet t_k →
            u₁ ∈ annTriSet t_k →
            v₁ ∈ annTriSet t_k →
            0 < ℓ₂ - σ₀ * Φ_step b_k 0 →
            δ ≤ (1 / 2) * ((ℓ₂ - σ₀ * Φ_step b_k 0) * w_min /
              (|(sFree i_wall (Φ_step b_k) - sFree i_wall X_u) / D_uv| + 1)) →
            ∃ y_k ∈ annTriSet t_k, Φ_step y_k = x_star ∧ h_tilde x_star = y_k := by
          intro t_k b_k htk hz'_tk hbk_tk hu_tk hv_tk hΔk_pos hδ_le_k
          let X_bk := Φ_step b_k
          let Δ_k := ℓ₂ - σ₀ * X_bk 0
          let q_k := (sFree i_wall X_bk - sFree i_wall X_u) / D_uv
          let C_k := |q_k| + 1
          have hCk_ge1 : 1 ≤ C_k := by dsimp [C_k]; linarith [abs_nonneg q_k]
          have hCk_pos : 0 < C_k := by linarith
          let τ_k := δ / Δ_k
          have hτk_pos : 0 < τ_k := div_pos hδ_pos hΔk_pos
          have hτk_Ck : τ_k * C_k ≤ w_min / 2 := by
            have h1 : τ_k ≤ (1 / 2) * (w_min / C_k) := by
              rw [div_le_iff₀ hΔk_pos]
              calc δ ≤ (1 / 2) * (Δ_k * w_min / C_k) := hδ_le_k
                _ = (1 / 2) * (w_min / C_k) * Δ_k := by ring
            have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hCk_pos)
            calc τ_k * C_k ≤ (1 / 2) * (w_min / C_k) * C_k := h2
              _ = (1 / 2) * w_min := by rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hCk_pos)]
              _ = w_min / 2 := by ring
          have hτk_lt1 : τ_k < 1 := by
            have : τ_k ≤ τ_k * C_k := le_mul_of_one_le_right (le_of_lt hτk_pos) hCk_ge1
            linarith
          let β_k := w₂ - τ_k * q_k
          let α_k := 1 - τ_k - β_k
          have hq_abs_le : |τ_k * q_k| ≤ w_min / 2 := by
            rw [abs_mul, abs_of_pos hτk_pos]
            have : |q_k| ≤ C_k := by dsimp [C_k]; linarith
            nlinarith
          have hβk_pos : 0 < β_k := by
            have := le_abs_self (τ_k * q_k)
            dsimp [β_k]; linarith
          have h1q_le : |1 - q_k| ≤ C_k := by
            have htri := abs_sub_le (1 : ℝ) 0 q_k
            simp only [sub_zero, abs_one, zero_sub, abs_neg] at htri
            dsimp [C_k]; linarith
          have hαk_pos : 0 < α_k := by
            have hα_eq : α_k = w₁ - τ_k * (1 - q_k) := by
              dsimp [α_k, β_k]; linarith
            have hprod_le : |τ_k * (1 - q_k)| ≤ w_min / 2 := by
              rw [abs_mul, abs_of_pos hτk_pos]
              nlinarith
            have := le_abs_self (τ_k * (1 - q_k))
            linarith
          let μ_k := β_k / (1 - τ_k)
          have h1τ_pos : 0 < 1 - τ_k := by linarith
          have hμk_0 : 0 ≤ μ_k := le_of_lt (div_pos hβk_pos h1τ_pos)
          have hμk_1 : μ_k ≤ 1 := by
            rw [div_le_one h1τ_pos]
            dsimp [α_k] at hαk_pos; linarith
          let y_k := AffineMap.lineMap b_k (AffineMap.lineMap u₁ v₁ μ_k) (1 - τ_k)
          have hp_k_in : AffineMap.lineMap u₁ v₁ μ_k ∈ annTriSet t_k :=
            (convex_convexHull ℝ _).segment_subset hu_tk hv_tk
              (by rw [segment_eq_image_lineMap]; exact ⟨μ_k, ⟨hμk_0, hμk_1⟩, rfl⟩)
          have hy_k_in : y_k ∈ annTriSet t_k :=
            (convex_convexHull ℝ _).segment_subset hbk_tk hp_k_in
              (by rw [segment_eq_image_lineMap]; exact ⟨1 - τ_k, ⟨by linarith, by linarith⟩, rfl⟩)
          obtain ⟨_, ⟨B_k, hBk_eq⟩, _⟩ := hTriAff t_k htk
          have hΦ_yk_comb : Φ_step y_k = τ_k • X_bk + (α_k • X_u + β_k • X_v) := by
            calc Φ_step y_k = B_k (AffineMap.lineMap b_k (AffineMap.lineMap u₁ v₁ μ_k) (1 - τ_k)) :=
                  hBk_eq hy_k_in
              _ = AffineMap.lineMap (B_k b_k) (B_k (AffineMap.lineMap u₁ v₁ μ_k)) (1 - τ_k) :=
                  B_k.apply_lineMap _ _ _
              _ = AffineMap.lineMap X_bk (AffineMap.lineMap X_u X_v μ_k) (1 - τ_k) := by
                  rw [B_k.apply_lineMap, ← hBk_eq hbk_tk, ← hBk_eq hu_tk, ← hBk_eq hv_tk]
              _ = (1 - (1 - τ_k)) • X_bk + (1 - τ_k) • ((1 - μ_k) • X_u + μ_k • X_v) := by
                  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
              _ = τ_k • X_bk + (α_k • X_u + β_k • X_v) := by
                  have hm1 : (1 - τ_k) * μ_k = β_k := mul_div_cancel₀ β_k (ne_of_gt h1τ_pos)
                  have hm2 : (1 - τ_k) * (1 - μ_k) = α_k := by
                    dsimp [α_k]; linarith
                  rw [sub_sub_cancel, smul_add, smul_smul, smul_smul, hm2, hm1]
          have hPin_tk := hPinTri t_k htk hz'_tk
          have hZ_fix : sFix i_wall (Φ_step y_k) = ε_w * r_col := (hPin_tk y_k hy_k_in).2
          have hZ_0 : (Φ_step y_k) 0 = σ₀ * (ℓ₂ - δ) := by
            have hc : (Φ_step y_k) 0 = τ_k * X_bk 0 + (α_k * X_u 0 + β_k * X_v 0) := by
              rw [hΦ_yk_comb]; rfl
            have hσZ : σ₀ * (Φ_step y_k) 0 = ℓ₂ - δ := by
              calc σ₀ * (Φ_step y_k) 0
                  = τ_k * (σ₀ * X_bk 0) + α_k * (σ₀ * X_u 0) + β_k * (σ₀ * X_v 0) := by
                    rw [hc]; ring
                _ = τ_k * (ℓ₂ - Δ_k) + (α_k + β_k) * ℓ₂ := by
                    rw [hσ_u₁_eq, hσ_v₁_eq]; dsimp [Δ_k]; ring
                _ = ℓ₂ - τ_k * Δ_k := by dsimp [α_k]; ring
                _ = ℓ₂ - δ := by dsimp [τ_k]; rw [div_mul_cancel₀ _ (ne_of_gt hΔk_pos)]
            calc (Φ_step y_k) 0 = σ₀ * (σ₀ * (Φ_step y_k) 0) := by rw [← mul_assoc, hσ₀_sq, one_mul]
              _ = σ₀ * (ℓ₂ - δ) := by rw [hσZ]
          have hZ_free : sFree i_wall (Φ_step y_k) = s' := by
            have h1 : α_k • X_u + β_k • X_v = (1 - τ_k) • ((1 - μ_k) • X_u + μ_k • X_v) := by
              have hm1 : (1 - τ_k) * μ_k = β_k := mul_div_cancel₀ β_k (ne_of_gt h1τ_pos)
              have hm2 : (1 - τ_k) * (1 - μ_k) = α_k := by dsimp [α_k]; linarith
              rw [smul_add, smul_smul, smul_smul, hm2, hm1]
            rw [hΦ_yk_comb, h1,
                hsFree_comb i_wall τ_k (1 - τ_k) X_bk _ (by ring),
                hsFree_comb i_wall (1 - μ_k) μ_k X_u X_v (by ring)]
            have hm1 : (1 - τ_k) * μ_k = β_k := mul_div_cancel₀ β_k (ne_of_gt h1τ_pos)
            have hm2 : (1 - τ_k) * (1 - μ_k) = α_k := by dsimp [α_k]; linarith
            calc τ_k * sFree i_wall X_bk + (1 - τ_k) * ((1 - μ_k) * sFree i_wall X_u + μ_k * sFree i_wall X_v)
                = τ_k * sFree i_wall X_bk + α_k * sFree i_wall X_u + β_k * sFree i_wall X_v := by
                  linear_combination hm2 * sFree i_wall X_u + hm1 * sFree i_wall X_v
              _ = sFree i_wall X_u + τ_k * (sFree i_wall X_bk - sFree i_wall X_u) + β_k * D_uv := by
                  dsimp [α_k, D_uv]; ring
              _ = sFree i_wall X_u + w₂ * D_uv := by
                  dsimp [β_k, q_k]
                  have hcancel : (sFree i_wall X_bk - sFree i_wall X_u) / D_uv * D_uv =
                      sFree i_wall X_bk - sFree i_wall X_u := div_mul_cancel₀ _ hDuv_ne
                  linear_combination -τ_k * hcancel
              _ = w₁ * sFree i_wall X_u + w₂ * sFree i_wall X_v := by
                  dsimp [D_uv]; linear_combination -hw_sum * sFree i_wall X_u
              _ = s' := hs'_comb.symm
          have hΦ_eq_star : Φ_step y_k = x_star := by
            rw [hWallRecons i_wall ε_w (Φ_step y_k) hZ_fix, hZ_0, hZ_free]
          have hht_star : h_tilde x_star = y_k := by
            rw [← hΦ_eq_star, (hPin_tk y_k hy_k_in).1]
          exact ⟨y_k, hy_k_in, hΦ_eq_star, hht_star⟩
        have hδ_le1 : δ ≤ (1 / 2) * (Δ₁ * w_min / C₁) := by
          dsimp [δ]
          exact mul_le_mul_of_nonneg_left
            (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
        have hδ_le2 : δ ≤ (1 / 2) * (Δ₂ * w_min / C₂) := by
          dsimp [δ]
          exact mul_le_mul_of_nonneg_left
            (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
        obtain ⟨y₁, hy₁_in, hΦ_y₁, hht_1⟩ :=
          hLiftStar (b₁, u₁, v₁) b₁ ht₁ hz'_t₁ hb₁_in_t₁ hu₁_in_t₁ hv₁_in_t₁ hΔ₁_pos hδ_le1
        obtain ⟨y₂, hy₂_in, _, hht_2⟩ :=
          hLiftStar (b₂, v₁, u₁) b₂ ht₂' hz'_in_t₂ hb₂_in_t₂ hu₁_in_t₂ hv₁_in_t₂ hΔ₂_pos hδ_le2
        have hy₁_eq_y₂ : y₁ = y₂ := hht_1.symm.trans hht_2
        have hy₁_seg : y₁ ∈ segment ℝ u₁ v₁ := by
          rw [← hInterSeg]
          exact ⟨hy₁_in, hy₁_eq_y₂ ▸ hy₂_in⟩
        rw [segment_eq_image_lineMap] at hy₁_seg
        rcases hy₁_seg with ⟨ν, _, hν_eq⟩
        have hx_star_uv : x_star = (1 - ν) • X_u + ν • X_v := by
          calc x_star = Φ_step y₁ := hΦ_y₁.symm
            _ = B₁ y₁ := hB₁_eq hy₁_in
            _ = B₁ (AffineMap.lineMap u₁ v₁ ν) := by rw [hν_eq]
            _ = AffineMap.lineMap (B₁ u₁) (B₁ v₁) ν := B₁.apply_lineMap _ _ _
            _ = (1 - ν) • X_u + ν • X_v := by
                rw [← hB₁_eq hu₁_in_t₁, ← hB₁_eq hv₁_in_t₁, AffineMap.lineMap_apply_module]
        have hx_star0 : x_star 0 = σ₀ * ℓ₂ := by
          have hc : x_star 0 = (1 - ν) * X_u 0 + ν * X_v 0 := by rw [hx_star_uv]; rfl
          rw [hc, hXu0, hXv0]; ring
        have hx_star0' : x_star 0 = σ₀ * (ℓ₂ - δ) := hWall0 i_wall ε_w (σ₀ * (ℓ₂ - δ)) s'
        have hEq_ℓ : ℓ₂ - δ = ℓ₂ :=
          mul_left_cancel₀ hσ₀_ne (hx_star0'.symm.trans hx_star0)
        linarith
      have huv_bdry : (u₁, v₁) ∈ annBdryEdges S_raw := by
        simp only [annBdryEdges, List.mem_filter, decide_eq_true_eq]
        exact ⟨huv_dir, hvu_ndir⟩
      exact ⟨(u₁, v₁), huv_bdry, hz'_seg_uv⟩
    rintro _ ⟨x, ⟨hx0, hxM⟩, rfl⟩
    rw [← hClosedBdry.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hWallDecomp : ∃ (i_wall : Bool) (ε_w s_target : ℝ),
        (ε_w = 1 ∨ ε_w = -1) ∧ |s_target| ≤ r_col ∧
        x = mkWallPt i_wall ε_w (σ₀ * ℓ₂) s_target := by
      have h1_le : |x 1 - p.1| ≤ r_col := le_trans (le_max_left _ _) (le_of_eq hxM)
      have h2_le : |x 2 - p.2| ≤ r_col := le_trans (le_max_right _ _) (le_of_eq hxM)
      rcases max_choice (|x 1 - p.1|) (|x 2 - p.2|) with hm1 | hm2
      · rw [hm1] at hxM
        rcases eq_or_eq_neg_of_abs_eq hxM with hp | hn
        · refine ⟨true, 1, x 2 - p.2, Or.inl rfl, h2_le, ?_⟩
          have hrec := hWallRecons true 1 x (by simp [sFix, hp])
          rw [hx0] at hrec; exact hrec
        · refine ⟨true, -1, x 2 - p.2, Or.inr rfl, h2_le, ?_⟩
          have hrec := hWallRecons true (-1) x (by simp [sFix, hn])
          rw [hx0] at hrec; exact hrec
      · rw [hm2] at hxM
        rcases eq_or_eq_neg_of_abs_eq hxM with hp | hn
        · refine ⟨false, 1, x 1 - p.1, Or.inl rfl, h1_le, ?_⟩
          have hrec := hWallRecons false 1 x (by simp [sFix, hp])
          rw [hx0] at hrec; exact hrec
        · refine ⟨false, -1, x 1 - p.1, Or.inr rfl, h1_le, ?_⟩
          have hrec := hWallRecons false (-1) x (by simp [sFix, hn])
          rw [hx0] at hrec; exact hrec
    rcases hWallDecomp with ⟨i_wall, ε_w, s_target, hε_w, hs_t_le, hx_wall⟩
    let g : ℝ → R3 := fun s => h_tilde (mkWallPt i_wall ε_w (σ₀ * ℓ₂) s)
    have hCont_g : Continuous g := hCont_ht.comp (hWallCont i_wall ε_w (σ₀ * ℓ₂))
    obtain ⟨δ_s, hδs_pos, hδs_dist⟩ :=
      Metric.continuousAt_iff.mp hCont_g.continuousAt ε hε
    let a_I : ℝ := max (-r_col) (s_target - δ_s)
    let b_I : ℝ := min r_col (s_target + δ_s)
    have hab_lt : a_I < b_I := by
      rcases abs_le.mp hs_t_le with ⟨hst_lo, hst_hi⟩
      dsimp [a_I, b_I]
      exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    let N : ℕ := (annSurfVerts S_raw).length
    let s_sample : Fin (N + 1) → ℝ := fun m =>
      a_I + ((m.val : ℝ) + 1) / ((N : ℝ) + 2) * (b_I - a_I)
    have hSampleBounds : ∀ m : Fin (N + 1), a_I < s_sample m ∧ s_sample m < b_I := by
      intro m
      have hm_lt : (m.val : ℝ) + 1 < (N : ℝ) + 2 := by
        have : m.val < N + 1 := m.isLt
        exact_mod_cast Nat.succ_lt_succ this
      have hDen_pos : 0 < (N : ℝ) + 2 := by positivity
      have hFrac_pos : 0 < ((m.val : ℝ) + 1) / ((N : ℝ) + 2) := div_pos (by positivity) hDen_pos
      have hFrac_lt1 : ((m.val : ℝ) + 1) / ((N : ℝ) + 2) < 1 := (div_lt_one hDen_pos).mpr hm_lt
      have hDiff_pos : 0 < b_I - a_I := sub_pos.mpr hab_lt
      dsimp [s_sample]
      exact ⟨by nlinarith, by nlinarith⟩
    have hInjSample : Function.Injective (fun m : Fin (N + 1) => g (s_sample m)) := by
      intro m₁ m₂ hEqG
      have hEqW := hInj_ht hEqG
      have hEqS : s_sample m₁ = s_sample m₂ := by
        simpa only [hWallFree] using congrArg (sFree i_wall) hEqW
      dsimp [s_sample] at hEqS
      have hDiff_ne : b_I - a_I ≠ 0 := ne_of_gt (sub_pos.mpr hab_lt)
      have hDen_ne : (N : ℝ) + 2 ≠ 0 := by positivity
      have hDivEq : ((m₁.val : ℝ) + 1) / ((N : ℝ) + 2) = ((m₂.val : ℝ) + 1) / ((N : ℝ) + 2) :=
        mul_right_cancel₀ hDiff_ne (add_left_cancel hEqS)
      have hNumEq : (m₁.val : ℝ) = (m₂.val : ℝ) := by
        have := (div_left_inj' hDen_ne).mp hDivEq
        linarith
      exact Fin.ext (Nat.cast_inj.mp hNumEq)
    have hExistsAvoid : ∃ m₀ : Fin (N + 1), g (s_sample m₀) ∉ annSurfVerts S_raw := by
      by_contra hAllIn
      push_neg at hAllIn
      have hImgSub : Finset.univ.image (fun m : Fin (N + 1) => g (s_sample m)) ⊆
          (annSurfVerts S_raw).toFinset := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
        exact List.mem_toFinset.mpr (hAllIn m)
      have hCardImg : (Finset.univ.image (fun m : Fin (N + 1) => g (s_sample m))).card = N + 1 := by
        rw [Finset.card_image_of_injective _ hInjSample, Finset.card_univ, Fintype.card_fin]
      have hCardVerts : (annSurfVerts S_raw).toFinset.card ≤ N :=
        List.toFinset_card_le (annSurfVerts S_raw)
      have hLe := Finset.card_le_card hImgSub
      omega
    rcases hExistsAvoid with ⟨m₀, hm₀_nvert⟩
    obtain ⟨hm₀_lo, hm₀_hi⟩ := hSampleBounds m₀
    have hs_m₀_abs : |s_sample m₀| < r_col := by
      rw [abs_lt]
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hm₀_lo,
             lt_of_lt_of_le hm₀_hi (min_le_left _ _)⟩
    have hs_m₀_dist : dist (s_sample m₀) s_target < δ_s := by
      rw [Real.dist_eq, abs_lt]
      have hlo : s_target - δ_s < s_sample m₀ := lt_of_le_of_lt (le_max_right _ _) hm₀_lo
      have hhi : s_sample m₀ < s_target + δ_s := lt_of_lt_of_le hm₀_hi (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    refine ⟨g (s_sample m₀), hOpenSideInBdry i_wall ε_w (s_sample m₀) hε_w hs_m₀_abs hm₀_nvert, ?_⟩
    rw [hx_wall, dist_comm]
    exact hδs_dist hs_m₀_dist
  intro h_tilde Φ_step W_core p ℓ_b ℓ₂ r_col_top r_col_bot stars_base S_raw
    hCont_ht hInj_ht hℓb_pos hℓb_lt_ℓ2 hr_top hr_bot
    hSraw hNodup_base hLenNodup hDisj_base
    _hNodup_S hNodup_edges hNonColl hSimpInter
    _hSubW hBdryChar hLeft_col hCollarEq hTriAff hIntMid hIntVert
  have hℓ2_pos : 0 < ℓ₂ := lt_trans hℓb_pos hℓb_lt_ℓ2
  have hΦ_le_ℓ2 : ∀ y ∈ annSurfCarrier S_raw, |Φ_step y 0| ≤ ℓ₂ :=
    fun y hy => (hBdryChar y hy).1
  have hColFwdTop : ∀ x : R3, ℓ_b ≤ (1 : ℝ) * x 0 → (1 : ℝ) * x 0 ≤ ℓ₂ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r_col_top →
      h_tilde x ∈ annSurfCarrier S_raw ∧ Φ_step (h_tilde x) = x := by
    intro x hlo hhi hM
    have hx_img : h_tilde x ∈ {y : R3 | y ∈ annSurfCarrier S_raw ∧ ℓ_b ≤ |Φ_step y 0|} := by
      rw [hCollarEq]
      exact ⟨x, Or.inl ⟨by linarith, by linarith, hM⟩, rfl⟩
    rcases hx_img with ⟨hy_surf, hy_ge⟩
    exact ⟨hy_surf, hInj_ht (hLeft_col (h_tilde x) hy_surf hy_ge)⟩
  have hColFwdBot : ∀ x : R3, ℓ_b ≤ (-1 : ℝ) * x 0 → (-1 : ℝ) * x 0 ≤ ℓ₂ →
      max (|x 1 - p.1|) (|x 2 - p.2|) = r_col_bot →
      h_tilde x ∈ annSurfCarrier S_raw ∧ Φ_step (h_tilde x) = x := by
    intro x hlo hhi hM
    have hx_img : h_tilde x ∈ {y : R3 | y ∈ annSurfCarrier S_raw ∧ ℓ_b ≤ |Φ_step y 0|} := by
      rw [hCollarEq]
      exact ⟨x, Or.inr ⟨by linarith, by linarith, hM⟩, rfl⟩
    rcases hx_img with ⟨hy_surf, hy_ge⟩
    exact ⟨hy_surf, hInj_ht (hLeft_col (h_tilde x) hy_surf hy_ge)⟩
  have hColRevTop : ∀ y ∈ annSurfCarrier S_raw, ℓ_b ≤ (1 : ℝ) * Φ_step y 0 →
      h_tilde (Φ_step y) = y ∧ max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) = r_col_top := by
    intro y hy hlo
    have hAbs_ge : ℓ_b ≤ |Φ_step y 0| := le_trans (by linarith) (le_abs_self _)
    have hht := hLeft_col y hy hAbs_ge
    have hy_mem : y ∈ {z : R3 | z ∈ annSurfCarrier S_raw ∧ ℓ_b ≤ |Φ_step z 0|} := ⟨hy, hAbs_ge⟩
    rw [hCollarEq] at hy_mem
    rcases hy_mem with ⟨x, hx_u, hht_x⟩
    have hx_eq : Φ_step y = x := hInj_ht (hht.trans hht_x.symm)
    rw [hx_eq]
    rcases hx_u with ⟨_, _, hM⟩ | ⟨_, hx_hi, _⟩
    · exact ⟨hht_x, hM⟩
    · exfalso; rw [hx_eq] at hlo; linarith
  have hColRevBot : ∀ y ∈ annSurfCarrier S_raw, ℓ_b ≤ (-1 : ℝ) * Φ_step y 0 →
      h_tilde (Φ_step y) = y ∧ max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) = r_col_bot := by
    intro y hy hlo
    have hAbs_ge : ℓ_b ≤ |Φ_step y 0| := le_trans (by linarith) (neg_le_abs _)
    have hht := hLeft_col y hy hAbs_ge
    have hy_mem : y ∈ {z : R3 | z ∈ annSurfCarrier S_raw ∧ ℓ_b ≤ |Φ_step z 0|} := ⟨hy, hAbs_ge⟩
    rw [hCollarEq] at hy_mem
    rcases hy_mem with ⟨x, hx_u, hht_x⟩
    have hx_eq : Φ_step y = x := hInj_ht (hht.trans hht_x.symm)
    rw [hx_eq]
    rcases hx_u with ⟨hx_lo, _, _⟩ | ⟨_, _, hM⟩
    · exfalso; rw [hx_eq] at hlo; linarith
    · exact ⟨hht_x, hM⟩
  have hTouchSub : ∀ y ∈ annSurfCarrier S_raw,
      Φ_step y 0 = ℓ₂ ∨ Φ_step y 0 = -ℓ₂ →
      y ∈ h_tilde '' ({x : R3 | x 0 = ℓ₂ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_col_top} ∪
                      {x : R3 | x 0 = -ℓ₂ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_col_bot}) := by
    intro y hy hΦ0
    rcases hΦ0 with hPos | hNeg
    · obtain ⟨hht, hM⟩ := hColRevTop y hy (by linarith)
      exact ⟨Φ_step y, Or.inl ⟨hPos, hM⟩, hht⟩
    · obtain ⟨hht, hM⟩ := hColRevBot y hy (by linarith)
      exact ⟨Φ_step y, Or.inr ⟨hNeg, hM⟩, hht⟩
  obtain ⟨hSpokeCancel, hCentFan, hRimLink⟩ :=
    hs2 stars_base S_raw hSraw hNodup_base hLenNodup hDisj_base hNodup_edges hNonColl hSimpInter
  have hBdryEdges : ∀ e ∈ annBdryEdges S_raw,
      (Φ_step e.1 0 = ℓ₂ ∧ Φ_step e.2 0 = ℓ₂) ∨
      (Φ_step e.1 0 = -ℓ₂ ∧ Φ_step e.2 0 = -ℓ₂) := by
    intro e he
    have he_nrev : (e.2, e.1) ∉ annDirEdges S_raw := by
      simp only [annBdryEdges, List.mem_filter, decide_eq_true_eq] at he
      exact he.2
    obtain ⟨s, hs, j, ht_S, rfl⟩ := hSpokeCancel e he
    let u₁ := s.2[j.val]'j.isLt
    let v₁ := s.2[(j.val + 1) % s.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
    let m : R3 := (1 / 2 : ℝ) • (u₁ + v₁)
    have hm_nint : m ∉ interior W_core := fun hm_int => he_nrev (hIntMid s hs j hm_int)
    have hu₁_in : u₁ ∈ annTriSet (s.1, u₁, v₁) := subset_convexHull ℝ _ (by simp)
    have hv₁_in : v₁ ∈ annTriSet (s.1, u₁, v₁) := subset_convexHull ℝ _ (by simp)
    have hm_line : m = AffineMap.lineMap u₁ v₁ (1 / 2 : ℝ) := by
      rw [AffineMap.lineMap_apply_module]
      module
    have hm_in : m ∈ annTriSet (s.1, u₁, v₁) :=
      (convex_convexHull ℝ _).segment_subset hu₁_in hv₁_in
        (by rw [segment_eq_image_lineMap]; exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hm_line.symm⟩)
    have hm_abs : |Φ_step m 0| = ℓ₂ :=
      (hBdryChar m ⟨(s.1, u₁, v₁), ht_S, hm_in⟩).2.mp hm_nint
    have hu₁_abs : |Φ_step u₁ 0| ≤ ℓ₂ := hΦ_le_ℓ2 u₁ ⟨(s.1, u₁, v₁), ht_S, hu₁_in⟩
    have hv₁_abs : |Φ_step v₁ 0| ≤ ℓ₂ := hΦ_le_ℓ2 v₁ ⟨(s.1, u₁, v₁), ht_S, hv₁_in⟩
    obtain ⟨_, ⟨B, hB_eq⟩, _⟩ := hTriAff (s.1, u₁, v₁) ht_S
    have hΦ_m : Φ_step m = (1 / 2 : ℝ) • Φ_step u₁ + (1 / 2 : ℝ) • Φ_step v₁ := by
      calc Φ_step m = B (AffineMap.lineMap u₁ v₁ (1 / 2 : ℝ)) := by rw [← hm_line, hB_eq hm_in]
        _ = AffineMap.lineMap (B u₁) (B v₁) (1 / 2 : ℝ) := B.apply_lineMap _ _ _
        _ = (1 / 2 : ℝ) • Φ_step u₁ + (1 / 2 : ℝ) • Φ_step v₁ := by
            rw [← hB_eq hu₁_in, ← hB_eq hv₁_in, AffineMap.lineMap_apply_module]
            norm_num
    have hΦ_m0 : Φ_step m 0 = (1 / 2 : ℝ) * Φ_step u₁ 0 + (1 / 2 : ℝ) * Φ_step v₁ 0 := by
      rw [hΦ_m]; rfl
    rcases abs_le.mp hu₁_abs with ⟨hu_lo, hu_hi⟩
    rcases abs_le.mp hv₁_abs with ⟨hv_lo, hv_hi⟩
    rcases eq_or_eq_neg_of_abs_eq hm_abs with hm_pos | hm_neg
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hBdryCarrier : annBdryCarrier S_raw =
      h_tilde '' ({x : R3 | x 0 = ℓ₂ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_col_top} ∪
                  {x : R3 | x 0 = -ℓ₂ ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_col_bot}) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨e, he, hy_seg⟩
      obtain ⟨s, _, j, ht_S, he_eq⟩ := hSpokeCancel e he
      have he1_in : e.1 ∈ annTriSet (s.1, s.2[j.val]'j.isLt,
          s.2[(j.val + 1) % s.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
        rw [he_eq]; exact subset_convexHull ℝ _ (by simp)
      have he2_in : e.2 ∈ annTriSet (s.1, s.2[j.val]'j.isLt,
          s.2[(j.val + 1) % s.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
        rw [he_eq]; exact subset_convexHull ℝ _ (by simp)
      have hy_in : y ∈ annTriSet (s.1, s.2[j.val]'j.isLt,
          s.2[(j.val + 1) % s.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) :=
        (convex_convexHull ℝ _).segment_subset he1_in he2_in hy_seg
      rw [segment_eq_image_lineMap] at hy_seg
      rcases hy_seg with ⟨μ, _, rfl⟩
      obtain ⟨_, ⟨B, hB_eq⟩, _⟩ := hTriAff _ ht_S
      have hΦ_y : Φ_step (AffineMap.lineMap e.1 e.2 μ) =
          (1 - μ) • Φ_step e.1 + μ • Φ_step e.2 := by
        calc Φ_step (AffineMap.lineMap e.1 e.2 μ)
            = B (AffineMap.lineMap e.1 e.2 μ) := hB_eq hy_in
          _ = AffineMap.lineMap (B e.1) (B e.2) μ := B.apply_lineMap _ _ _
          _ = (1 - μ) • Φ_step e.1 + μ • Φ_step e.2 := by
              rw [← hB_eq he1_in, ← hB_eq he2_in, AffineMap.lineMap_apply_module]
      have hΦ_y0 : Φ_step (AffineMap.lineMap e.1 e.2 μ) 0 =
          (1 - μ) * Φ_step e.1 0 + μ * Φ_step e.2 0 := by rw [hΦ_y]; rfl
      apply hTouchSub _ ⟨_, ht_S, hy_in⟩
      rcases hBdryEdges e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [hΦ_y0, h1, h2]; ring
      · right; rw [hΦ_y0, h1, h2]; ring
    · rw [Set.image_union]
      refine Set.union_subset ?_ ?_
      · have hTop := hs4 h_tilde Φ_step p ℓ_b ℓ₂ 1 r_col_top stars_base S_raw
          hCont_ht hInj_ht hℓb_pos hℓb_lt_ℓ2 hr_top (Or.inl rfl)
          hSraw hNodup_base hLenNodup hDisj_base hNonColl hSimpInter
          hΦ_le_ℓ2 hColFwdTop hColRevTop hTriAff
        simpa only [one_mul] using hTop
      · have hBot := hs4 h_tilde Φ_step p ℓ_b ℓ₂ (-1) r_col_bot stars_base S_raw
          hCont_ht hInj_ht hℓb_pos hℓb_lt_ℓ2 hr_bot (Or.inr rfl)
          hSraw hNodup_base hLenNodup hDisj_base hNonColl hSimpInter
          hΦ_le_ℓ2 hColFwdBot hColRevBot hTriAff
        simpa only [neg_one_mul] using hBot
  have hTouch : ∀ t ∈ S_raw, ∀ y ∈ annTriSet t,
      Φ_step y 0 = ℓ₂ ∨ Φ_step y 0 = -ℓ₂ → y ∈ annBdryCarrier S_raw := by
    intro t ht y hy hΦ0
    rw [hBdryCarrier]
    exact hTouchSub y ⟨t, ht, hy⟩ hΦ0
  have hFans : ∀ v ∈ annSurfVerts S_raw, IsValidVertexFan (annLinkArrows S_raw v) v := by
    intro v hv
    by_cases hv_cent : v ∈ stars_base.map Prod.fst
    · exact hCentFan v hv_cent
    · have hv_ne_cent : ∀ t ∈ S_raw, v ≠ t.1 := by
        intro t ht heq
        rw [hSraw, List.mem_flatMap] at ht
        rcases ht with ⟨s, hs, ht_map⟩
        rcases List.mem_map.mp ht_map with ⟨_, _, rfl⟩
        exact hv_cent (heq ▸ List.mem_map_of_mem hs)
      have hv_flat : v ∈ S_raw.flatMap (fun t => [t.1, t.2.1, t.2.2]) := by
        simpa only [annSurfVerts, List.mem_dedup] using hv
      rcases List.mem_flatMap.mp hv_flat with ⟨t₀, ht₀, hv_t₀⟩
      have hv_set : v ∈ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_t₀
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hv_t₀
      have hv_surf : v ∈ annSurfCarrier S_raw := ⟨t₀, ht₀, subset_convexHull ℝ _ hv_set⟩
      have hExistsZ : ∃ Z_v : Set R3,
          IsPreconnected Z_v ∧
          (∀ t ∈ S_raw, v ∉ ({t.1, t.2.1, t.2.2} : Set R3) → Disjoint Z_v (annTriSet t)) ∧
          Z_v ⊆ annSurfCarrier S_raw \ {v} ∧
          (∀ t ∈ S_raw, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
            (Z_v ∩ (annTriSet t \ {v})).Nonempty) := by
        by_cases hv_int : v ∈ interior W_core
        · exact hIntVert v hv hv_cent hv_int
        · have hv_abs : |Φ_step v 0| = ℓ₂ := (hBdryChar v hv_surf).2.mp hv_int
          rcases eq_or_eq_neg_of_abs_eq hv_abs with hPos | hNeg
          · exact hs3 h_tilde Φ_step p ℓ_b ℓ₂ 1 r_col_top S_raw v
              hCont_ht hInj_ht hℓb_pos hℓb_lt_ℓ2 hr_top (Or.inl rfl)
              ⟨t₀, ht₀, hv_set⟩ (by linarith) hv_ne_cent hNonColl hSimpInter
              (fun x hlo hhi hM => (hColFwdTop x hlo hhi hM).1) hColRevTop hTriAff
          · exact hs3 h_tilde Φ_step p ℓ_b ℓ₂ (-1) r_col_bot S_raw v
              hCont_ht hInj_ht hℓb_pos hℓb_lt_ℓ2 hr_bot (Or.inr rfl)
              ⟨t₀, ht₀, hv_set⟩ (by linarith) hv_ne_cent hNonColl hSimpInter
              (fun x hlo hhi hM => (hColFwdBot x hlo hhi hM).1) hColRevBot hTriAff
      rcases hExistsZ with ⟨Z_v, hPre_Z, hDisj_Z, hSub_Z, hHit_Z⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ :=
        hRimLink v hv hv_cent Z_v hPre_Z hDisj_Z hSub_Z hHit_Z
      exact hs1 (annLinkArrows S_raw v) v h1 h2 h3 h4 h5
  exact ⟨hFans, hBdryCarrier, hTouch, hBdryEdges⟩


theorem sd2_signed_level_sheet_slicing_and_collar : ∀ (hStar : SlicePolygonStarProp)
      (h_tilde Φ_step : R3 → R3) (Y_m : Set R3)
      (p : ℝ × ℝ) (r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ : ℝ) (K : List AnnTri3)
      (c_shell c_slit η₀ R_box ε_top ε_bot : ℝ)
      (Ψ_K Φ_bic f₂_fn : R3 → ℝ) (π₀ ρ_out : R3 → R3)
      (cells_core cells_MK : List PolyCell3)
      (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
      (S₀ : List (Fin K₀.n × Fin K₀.n × Fin K₀.n))
      (sideOfSimp : Finset (Fin K₀.n) → ℝ)
      (cellsOfTet₁ : (Fin (combSd K₀).n × Fin (combSd K₀).n ×
                      Fin (combSd K₀).n × Fin (combSd K₀).n) → List PolyCell3)
      (planes_1 planes_2 : List (R3 × ℝ)) (G₁ : R3 → ℝ)
      (sgn : ℝ),
      Continuous h_tilde →
      Function.Injective h_tilde →
      (∀ i : Fin 3, IsGlobalPA (fun z => Φ_step z i)) →
      0 < δ_r → 4 * δ_r ≤ r₀ → 0 < μ_r → 2 * μ_r ≤ δ_r →
      0 < ℓ_a → ℓ_a < ℓ_b → ℓ_b < ℓ₁' → ℓ₁' < ℓ₂ →
      (sgn = 1 ∨ sgn = -1) →
      IsSd2CoreSlitBundle h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
        c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
        cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ →
      (let W_core : Set R3 :=
         {z : R3 | z ∈ Y_m ∧ |Φ_step z 0| ≤ ℓ₂ ∧
           |max (|Φ_step z 1 - p.1|) (|Φ_step z 2 - p.2|) - r₀| ≤ c_shell};
       let r_slit : ℝ := 2 * c_slit * η₀;
       ∃ S_raw : List AnnTri3,
         IsSd2SignedSliceStarBundle K₀ V_S₀ sideOfSimp cellsOfTet₁ Ψ_K c_slit sgn S_raw ∧
         annSurfCarrier S_raw =
           {y : R3 | y ∈ W_core ∧ Ψ_K y ≤ 3 / 4 ∧ Φ_bic y = sgn * c_slit} ∧
         annBdryCarrier S_raw =
           h_tilde '' ({x : R3 | x 0 = ℓ₂ ∧
                         max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + sgn * ε_top * r_slit} ∪
                       {x : R3 | x 0 = -ℓ₂ ∧
                         max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + sgn * ε_bot * r_slit}) ∧
         {y : R3 | y ∈ annSurfCarrier S_raw ∧ ℓ_b ≤ |Φ_step y 0|} =
           h_tilde '' ({x : R3 | ℓ_b ≤ x 0 ∧ x 0 ≤ ℓ₂ ∧
                         max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + sgn * ε_top * r_slit} ∪
                       {x : R3 | -ℓ₂ ≤ x 0 ∧ x 0 ≤ -ℓ_b ∧
                         max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ + sgn * ε_bot * r_slit}) ∧
         (∀ t ∈ S_raw,
           |Φ_step t.1 0| < ℓ₂ ∧
           (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (annTriSet t)) ∧
           ((∀ y ∈ annTriSet t, |Φ_step y 0| ≤ ℓ_b) ∨
            ((∀ y ∈ annTriSet t, ℓ_b ≤ |Φ_step y 0|) ∧
             ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn h_tilde A (Φ_step '' annTriSet t)))) ∧
         (∀ t ∈ S_raw, ∀ y ∈ annTriSet t,
           Φ_step y 0 = ℓ₂ ∨ Φ_step y 0 = -ℓ₂ → y ∈ annBdryCarrier S_raw) ∧
         (∀ e ∈ annBdryEdges S_raw,
           (Φ_step e.1 0 = ℓ₂ ∧ Φ_step e.2 0 = ℓ₂) ∨
           (Φ_step e.1 0 = -ℓ₂ ∧ Φ_step e.2 0 = -ℓ₂))) :=
by
  intro hStar h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
    c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
    cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ sgn
    hCont_ht hInj_ht hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12 hSgn hBundle
    W_core r_slit
  obtain ⟨stars, S_raw, hRaw, hCarrier, hCollar, hTriAff⟩ :=
    sd2_active_join_stars_and_collar_sheets hStar h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ sgn
      hInj_ht hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12 hSgn hBundle
  obtain ⟨hNodup_b, hDisj_bq, hNodup_S, hNonColl, hSimpInter, hRimConf⟩ :=
    sd2_subcell_common_face_and_simplicial_inter h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ sgn stars S_raw
      hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12 hSgn hBundle hRaw
  obtain ⟨hNodup_edges, hIntMid, hIntVert⟩ :=
    sd2_ortho_join_proj_nodup_edges_and_int_disk h_tilde Φ_step Y_m p r₀ δ_r μ_r ℓ_a ℓ_b ℓ₁' ℓ₂ K
      c_shell c_slit η₀ R_box ε_top ε_bot Ψ_K Φ_bic f₂_fn π₀ ρ_out
      cells_core cells_MK K₀ V_S₀ S₀ sideOfSimp cellsOfTet₁ planes_1 planes_2 G₁ sgn stars S_raw
      hGPA_Φ hδ_pos hr₀_ge hμ_pos hμ_le hℓa_pos hℓab hℓb1 hℓ12 hSgn hBundle hRaw
      hCarrier hNodup_b hDisj_bq hSimpInter hRimConf
  obtain ⟨_, hc_slit, hη₀_pos, hr_slit_lt, _, _, hε_top, hε_bot,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, hLeft_col, hSlit_bdry, _, _, hAbs_bic, _⟩ := hBundle
  have hc_slit_pos : 0 < c_slit := by linarith [hc_slit.1]
  have hr_slit_pos : 0 < r_slit := mul_pos (mul_pos zero_lt_two hc_slit_pos) hη₀_pos
  have hr_slit_lt_r₀ : r_slit < r₀ := by
    change 2 * c_slit * η₀ < r₀
    linarith
  let r_col_top : ℝ := r₀ + sgn * ε_top * r_slit
  let r_col_bot : ℝ := r₀ + sgn * ε_bot * r_slit
  have hr_top_pos : 0 < r_col_top := by
    dsimp only [r_col_top]
    rcases hSgn with rfl | rfl <;> rcases hε_top with rfl | rfl <;> linarith
  have hr_bot_pos : 0 < r_col_bot := by
    dsimp only [r_col_bot]
    rcases hSgn with rfl | rfl <;> rcases hε_bot with rfl | rfl <;> linarith
  let stars_base : List (R3 × List R3) := stars.map (fun s => (s.2.2.1, s.2.2.2))
  have hSraw_base : S_raw = stars_base.flatMap (fun s => pullbackStarTris s.1 s.2) := by
    dsimp only [stars_base]
    rw [List.flatMap_map]
    exact hRaw.2.1
  have hNodup_base : (stars_base.map Prod.fst).Nodup := by
    dsimp only [stars_base]
    rw [List.map_map]
    exact hNodup_b
  have hLenNodup_base : ∀ s ∈ stars_base, 3 ≤ s.2.length ∧ s.2.Nodup := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
    obtain ⟨w_H, d_H, _, hSlice⟩ := hRaw.2.2.2 s₀ hs₀
    exact ⟨hSlice.1, hSlice.2.1⟩
  have hDisj_base : ∀ s₁ ∈ stars_base, ∀ s₂ ∈ stars_base, ∀ q ∈ s₂.2, s₁.1 ≠ q := by
    intro s₁ hs₁ s₂ hs₂ q hq
    rcases List.mem_map.mp hs₁ with ⟨a₁, ha₁, rfl⟩
    rcases List.mem_map.mp hs₂ with ⟨a₂, ha₂, rfl⟩
    exact hDisj_bq a₁ ha₁ a₂ ha₂ q hq
  have hSubW : annSurfCarrier S_raw ⊆ W_core := by
    intro y hy
    rw [hCarrier] at hy
    exact hy.1
  have hBdryChar : ∀ y ∈ annSurfCarrier S_raw,
      |Φ_step y 0| ≤ ℓ₂ ∧ (y ∉ interior W_core ↔ |Φ_step y 0| = ℓ₂) := by
    intro y hy
    have hy' := hy
    rw [hCarrier] at hy'
    rcases hy' with ⟨hyW, hy34, hyBic⟩
    have hΨ_eq : Ψ_K y = c_slit := by
      have hAbs := hAbs_bic y hyW hy34
      rw [hyBic] at hAbs
      have hsgn_abs : |sgn * c_slit| = c_slit := by
        rcases hSgn with rfl | rfl
        · rw [one_mul, abs_of_pos hc_slit_pos]
        · rw [neg_one_mul, abs_neg, abs_of_pos hc_slit_pos]
      linarith
    have hIff := (hSlit_bdry y hyW hΨ_eq).2
    refine ⟨hyW.2.1, ?_⟩
    constructor
    · intro hyNint
      exact hIff.mp ⟨hyW, hyNint⟩
    · intro hEq
      exact (hIff.mpr hEq).2
  have hLeft_surf : ∀ y ∈ annSurfCarrier S_raw, ℓ_b ≤ |Φ_step y 0| → h_tilde (Φ_step y) = y :=
    fun y hy hge => hLeft_col y (hSubW hy) hge
  have hTriAff_base : ∀ t ∈ S_raw,
      |Φ_step t.1 0| < ℓ₂ ∧
      (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (annTriSet t)) ∧
      ((∀ y ∈ annTriSet t, |Φ_step y 0| ≤ ℓ_b) ∨
       (∀ y ∈ annTriSet t, ℓ_b ≤ |Φ_step y 0|)) := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hTriAff t ht
    exact ⟨h1, h2, h3.imp id And.left⟩
  have hIntMid_base : ∀ s ∈ stars_base, ∀ j : Fin s.2.length,
      let u₁ := s.2[j.val]'j.isLt
      let v₁ := s.2[(j.val + 1) % s.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      (1 / 2 : ℝ) • (u₁ + v₁) ∈ interior W_core →
      (v₁, u₁) ∈ annDirEdges S_raw := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
    exact hIntMid s₀ hs₀
  have hIntVert_base : ∀ q ∈ annSurfVerts S_raw,
      q ∉ stars_base.map Prod.fst →
      q ∈ interior W_core →
      ∃ Z_q : Set R3,
        IsPreconnected Z_q ∧
        (∀ t ∈ S_raw, q ∉ ({t.1, t.2.1, t.2.2} : Set R3) → Disjoint Z_q (annTriSet t)) ∧
        Z_q ⊆ annSurfCarrier S_raw \ {q} ∧
        (∀ t ∈ S_raw, q ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
          (Z_q ∩ (annTriSet t \ {q})).Nonempty) := by
    intro q hqV hqNb hqInt
    have hqNb' : q ∉ stars.map (fun s => s.2.2.1) := by
      dsimp only [stars_base] at hqNb
      rwa [List.map_map] at hqNb
    exact hIntVert q hqV hqNb' hqInt
  obtain ⟨hFans, hBdryCarrier, hTouch, hBdryEdges⟩ :=
    sd2_vertex_fan_and_collar_bdry_alignment h_tilde Φ_step W_core p ℓ_b ℓ₂ r_col_top r_col_bot
      stars_base S_raw
      hCont_ht hInj_ht (lt_trans hℓa_pos hℓab) (lt_trans hℓb1 hℓ12) hr_top_pos hr_bot_pos
      hSraw_base hNodup_base hLenNodup_base hDisj_base
      hNodup_S hNodup_edges hNonColl hSimpInter
      hSubW hBdryChar hLeft_surf hCollar hTriAff_base hIntMid_base hIntVert_base
  have hOri : IsOrientedTriSurf2 S_raw :=
    ⟨hNodup_S, hNodup_edges, hNonColl, hSimpInter, hFans⟩
  have hStarBundle : IsSd2SignedSliceStarBundle K₀ V_S₀ sideOfSimp cellsOfTet₁ Ψ_K c_slit sgn S_raw :=
    ⟨hOri, ⟨stars, hRaw⟩⟩
  exact ⟨S_raw, hStarBundle, hCarrier, hBdryCarrier, hCollar, hTriAff, hTouch, hBdryEdges⟩


theorem sd2_open_collar_shell_maps_to_int_core : ∀ (hTK : PAOrientedToolkitProp)
      (h_tilde Φ_step : R3 → R3) (W_core : Set R3)
      (p : ℝ × ℝ) (r₀ ℓ_b ℓ₂ c_shell : ℝ)
      (cells_core : List PolyCell3),
      Continuous h_tilde →
      Function.Injective h_tilde →
      0 < c_shell →
      ℓ_b < ℓ₂ →
      IsPolyCellPartition W_core cells_core →
      (∀ y ∈ W_core, ℓ_b ≤ |Φ_step y 0| → h_tilde (Φ_step y) = y) →
      (∀ x : R3, ℓ_b ≤ |x 0| → |x 0| ≤ ℓ₂ →
        |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| ≤ c_shell →
        h_tilde x ∈ W_core ∧ Φ_step (h_tilde x) = x) →
      (∀ H ∈ cells_core,
        (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (polyCellSet H)) ∧
        ((∀ y ∈ polyCellSet H, |Φ_step y 0| ≤ ℓ_b) ∨
         ((∀ y ∈ polyCellSet H, ℓ_b ≤ |Φ_step y 0|) ∧
          ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn h_tilde A (Φ_step '' polyCellSet H)))) →
      ∀ x : R3,
        ℓ_b < |x 0| → |x 0| < ℓ₂ →
        |max (|x 1 - p.1|) (|x 2 - p.2|) - r₀| < c_shell →
        h_tilde x ∈ interior W_core :=
by
  classical
  intro hTK h_tilde Φ_step W_core p r₀ ℓ_b ℓ₂ c_shell cells_core
    hCont_ht hInj_ht _hc_shell _hℓb_lt_ℓ2 hPart_core hCol_inv hCol_fwd hCell_aff
    x hx_lo hx_hi hx_rad
  rcases hTK with ⟨_, _, hTK_open, _, _⟩
  have hCont_coord : ∀ i : Fin 3, Continuous (fun z : R3 => z i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_inner : ∀ u : R3, Continuous (fun z : R3 => inner ℝ u z) := by
    intro u
    have hEq : (fun z : R3 => inner ℝ u z) =
        (fun z : R3 => z 0 * u 0 + z 1 * u 1 + z 2 * u 2) := by
      funext z
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change z 0 * u 0 + z 1 * u 1 + z 2 * u 2 = z 0 * u 0 + z 1 * u 1 + z 2 * u 2
      rfl
    rw [hEq]
    exact (((hCont_coord 0).mul continuous_const).add
      ((hCont_coord 1).mul continuous_const)).add
      ((hCont_coord 2).mul continuous_const)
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
  have hClosedCell : ∀ Q : PolyCell3, IsClosed (polyCellSet Q) := by
    intro Q
    have hEq : polyCellSet Q = ⋂ q : R3 × ℝ, ⋂ (_ : q ∈ Q), {z : R3 | inner ℝ q.1 z ≤ q.2} := by
      ext z
      simp [polyCellSet]
    rw [hEq]
    exact isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_le (hCont_inner q.1) continuous_const
  have hConvCell : ∀ Q : PolyCell3, Convex ℝ (polyCellSet Q) := by
    intro Q z₁ hz₁ z₂ hz₂ α β hα hβ hαβ q hq
    have h1 : inner ℝ q.1 z₁ ≤ q.2 := hz₁ q hq
    have h2 : inner ℝ q.1 z₂ ≤ q.2 := hz₂ q hq
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc α * inner ℝ q.1 z₁ + β * inner ℝ q.1 z₂
        ≤ α * q.2 + β * q.2 :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hα) (mul_le_mul_of_nonneg_left h2 hβ)
      _ = (α + β) * q.2 := by ring
      _ = q.2 := by rw [hαβ, one_mul]
  let B_open : Set R3 :=
    {x' : R3 | ℓ_b < |x' 0| ∧ |x' 0| < ℓ₂ ∧
      |max (|x' 1 - p.1|) (|x' 2 - p.2|) - r₀| < c_shell}
  have hOpen_B : IsOpen B_open := by
    have h1 : IsOpen {x' : R3 | ℓ_b < |x' 0|} :=
      isOpen_lt continuous_const (hCont_coord 0).abs
    have h2 : IsOpen {x' : R3 | |x' 0| < ℓ₂} :=
      isOpen_lt (hCont_coord 0).abs continuous_const
    have hCont_rad : Continuous (fun x' : R3 =>
        |max (|x' 1 - p.1|) (|x' 2 - p.2|) - r₀|) :=
      ((((hCont_coord 1).sub continuous_const).abs.max
        ((hCont_coord 2).sub continuous_const).abs).sub continuous_const).abs
    have h3 : IsOpen {x' : R3 | |max (|x' 1 - p.1|) (|x' 2 - p.2|) - r₀| < c_shell} :=
      isOpen_lt hCont_rad continuous_const
    exact h1.inter (h2.inter h3)
  have hx_B : x ∈ B_open := ⟨hx_lo, hx_hi, hx_rad⟩
  have hB_fwd : ∀ x' ∈ B_open, h_tilde x' ∈ W_core ∧ Φ_step (h_tilde x') = x' :=
    fun x' hx' => hCol_fwd x' (le_of_lt hx'.1) (le_of_lt hx'.2.1) (le_of_lt hx'.2.2)
  obtain ⟨ε, hε_pos, hBall_B⟩ := Metric.isOpen_iff.mp hOpen_B x hx_B
  let δ : ℝ := ε / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let a : R3 := BraidClosure.mkR3 (x 0 - δ) (x 1 - δ) (x 2 - δ)
  let b : R3 := BraidClosure.mkR3 (x 0 + δ) (x 1 + δ) (x 2 + δ)
  let X_box : Set R3 := closedBox3 a b
  have ha_coord : ∀ i : Fin 3, a i = x i - δ := by
    intro i; fin_cases i <;> simp [a, BraidClosure.mkR3]
  have hb_coord : ∀ i : Fin 3, b i = x i + δ := by
    intro i; fin_cases i <;> simp [b, BraidClosure.mkR3]
  have hx_obox : x ∈ openBox3 a b := by
    intro i; rw [ha_coord i, hb_coord i]; exact ⟨by linarith, by linarith⟩
  have hSub_cball : X_box ⊆ Metric.closedBall x (2 * δ) := by
    intro x' hx'
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine hNorm_le_two_sup (x' - x) δ (le_of_lt hδ_pos) (fun i => ?_)
    have hi := hx' i
    rw [ha_coord i, hb_coord i] at hi
    change |x' i - x i| ≤ δ
    exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hXbox_sub_B : X_box ⊆ B_open := by
    intro x' hx'
    refine hBall_B ?_
    rw [Metric.mem_ball]
    have hle : dist x' x ≤ 2 * δ := Metric.mem_closedBall.mp (hSub_cball hx')
    dsimp only [δ] at hle
    linarith
  have hBoxCellSet : polyCellSet (boxPolyCell a b) = X_box := by
    ext z
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, X_box, closedBox3, Set.mem_setOf_eq]
    have hInner : ∀ (c₀ c₁ c₂ : ℝ),
        inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) z = c₀ * z 0 + c₁ * z 1 + c₂ * z 2 := by
      intro c₀ c₁ c₂
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change z 0 * c₀ + z 1 * c₁ + z 2 * c₂ = c₀ * z 0 + c₁ * z 1 + c₂ * z 2
      ring
    simp only [hInner]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> dsimp <;> constructor <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hClosed_Xbox : IsClosed X_box := by
    rw [← hBoxCellSet]
    exact hClosedCell (boxPolyCell a b)
  have hConv_Xbox : Convex ℝ X_box := by
    rw [← hBoxCellSet]
    exact hConvCell (boxPolyCell a b)
  have hCompact_Xbox : IsCompact X_box :=
    IsCompact.of_isClosed_subset (isCompact_closedBall x (2 * δ)) hClosed_Xbox hSub_cball
  have hOpen_obox : IsOpen (openBox3 a b) := by
    have hEq : openBox3 a b = ⋂ i : Fin 3, ({z : R3 | a i < z i} ∩ {z : R3 | z i < b i}) := by
      ext z; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)
  have hObox_sub_Xbox : openBox3 a b ⊆ X_box :=
    fun z hz i => ⟨le_of_lt (hz i).1, le_of_lt (hz i).2⟩
  have hInt_Xbox : interior X_box = openBox3 a b := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
      intro i
      let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then r / 4 else 0)
      have hv_norm : ‖v‖ < r := by
        have hv_le : ‖v‖ ≤ 2 * (r / 4) := by
          refine hNorm_le_two_sup v (r / 4) (by linarith) (fun j => ?_)
          change |if j = i then r / 4 else 0| ≤ r / 4
          split_ifs
          · rw [abs_of_pos (by linarith)]
          · rw [abs_zero]; linarith
        linarith
      have h_plus : z + v ∈ X_box :=
        interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
      have h_minus : z - v ∈ X_box :=
        interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
      have hvi : v i = r / 4 := by change (if i = i then r / 4 else 0) = r / 4; simp
      have h1 : a i ≤ (z - v) i := (h_minus i).1
      have h2 : (z + v) i ≤ b i := (h_plus i).2
      change a i ≤ z i - v i at h1; change z i + v i ≤ b i at h2
      rw [hvi] at h1 h2
      exact ⟨by linarith, by linarith⟩
    · exact interior_maximal hObox_sub_Xbox hOpen_obox
  have hClos_obox : closure (openBox3 a b) = X_box := by
    have hNeInt : (interior X_box).Nonempty := by
      rw [hInt_Xbox]
      exact ⟨x, hx_obox⟩
    rw [← hInt_Xbox, hConv_Xbox.closure_interior_eq_closure_of_nonempty_interior hNeInt]
    exact hClosed_Xbox.closure_eq
  have hAffShift : ∀ (M : R3 →ᵃ[ℝ] R3) (p₀ d : R3), M (p₀ + d) = M.linear d + M p₀ := by
    intro M p₀ d
    simpa [vadd_eq_add, add_comm] using M.map_vadd p₀ d
  let H_of : Fin cells_core.length → PolyCell3 := fun k => cells_core[k]
  let P_col : Fin cells_core.length → Prop :=
    fun k => ∃ y ∈ polyCellSet (H_of k), ℓ_b < |Φ_step y 0|
  have hColPairExists : ∀ k : Fin cells_core.length, P_col k →
      ∃ p_BA : (R3 →ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] R3),
        Set.EqOn Φ_step p_BA.1 (polyCellSet (H_of k)) ∧
        Set.EqOn h_tilde p_BA.2 (Φ_step '' polyCellSet (H_of k)) ∧
        (∀ z : R3, p_BA.2 (p_BA.1 z) = z) ∧
        (∀ w : R3, p_BA.1 (p_BA.2 w) = w) := by
    intro k ⟨y_wit, hy_wit, hgt_wit⟩
    have hH_mem : H_of k ∈ cells_core := by
      dsimp only [H_of]
      rw [Fin.getElem_fin]
      exact List.getElem_mem _
    obtain ⟨⟨B, hEqB⟩, hDich⟩ := hCell_aff (H_of k) hH_mem
    rcases hDich with hLeAll | ⟨hGeAll, A, hEqA⟩
    · exfalso
      linarith [hLeAll y_wit hy_wit]
    · have hAB_cell : ∀ z ∈ polyCellSet (H_of k), A (B z) = z := by
        intro z hz
        have hzW : z ∈ W_core := by
          rw [hPart_core.2.2]
          exact ⟨H_of k, hH_mem, hz⟩
        have hht : h_tilde (Φ_step z) = z := hCol_inv z hzW (hGeAll z hz)
        have hA_eq : h_tilde (Φ_step z) = A (Φ_step z) :=
          hEqA ⟨z, hz, rfl⟩
        rw [← hEqB hz, ← hA_eq, hht]
      obtain ⟨z₀, hz₀_int⟩ := hPart_core.1 (H_of k) hH_mem
      obtain ⟨ρ, hρ_pos, hBall_z₀⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀_int
      have hz₀_cell : z₀ ∈ polyCellSet (H_of k) := interior_subset hz₀_int
      have hAB_z₀ : A (B z₀) = z₀ := hAB_cell z₀ hz₀_cell
      have hLin_inv : ∀ v : R3, A.linear (B.linear v) = v := by
        intro v
        have hv1_pos : 0 < ‖v‖ + 1 := by linarith [norm_nonneg v]
        have hdenom_pos : 0 < 2 * (‖v‖ + 1) := by linarith
        let s : ℝ := ρ / (2 * (‖v‖ + 1))
        have hs_pos : 0 < s := div_pos hρ_pos hdenom_pos
        have hsv_norm : ‖s • v‖ < ρ := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
          have hle : s * ‖v‖ ≤ s * (‖v‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hs_pos)
          have heq : s * (‖v‖ + 1) = ρ / 2 := by
            dsimp only [s]
            calc ρ / (2 * (‖v‖ + 1)) * (‖v‖ + 1)
                = (ρ / 2) / (‖v‖ + 1) * (‖v‖ + 1) := by rw [div_mul_eq_div_div]
              _ = ρ / 2 := div_mul_cancel₀ (ρ / 2) (ne_of_gt hv1_pos)
          linarith
        have hpert_mem : z₀ + s • v ∈ polyCellSet (H_of k) :=
          interior_subset (hBall_z₀ (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
            exact hsv_norm))
        have hpert_eq : A (B (z₀ + s • v)) = z₀ + s • v := hAB_cell _ hpert_mem
        have hExpand : A (B (z₀ + s • v)) = s • A.linear (B.linear v) + z₀ := by
          rw [hAffShift B z₀ (s • v), add_comm (B.linear (s • v)) (B z₀),
            hAffShift A (B z₀) (B.linear (s • v)), map_smul, map_smul, hAB_z₀]
        rw [hExpand, add_comm z₀ (s • v)] at hpert_eq
        have hsmul_eq : s • A.linear (B.linear v) = s • v := add_right_cancel hpert_eq
        calc A.linear (B.linear v)
            = s⁻¹ • (s • A.linear (B.linear v)) :=
              (inv_smul_smul₀ (ne_of_gt hs_pos) _).symm
          _ = s⁻¹ • (s • v) := by rw [hsmul_eq]
          _ = v := inv_smul_smul₀ (ne_of_gt hs_pos) v
      have hAB_all : ∀ z : R3, A (B z) = z := by
        intro z
        have hz_decomp : z = z₀ + (z - z₀) := (add_sub_cancel z₀ z).symm
        calc A (B z)
            = A (B (z₀ + (z - z₀))) := by rw [← hz_decomp]
          _ = A (B z₀ + B.linear (z - z₀)) := by
              rw [hAffShift B z₀ (z - z₀), add_comm]
          _ = A.linear (B.linear (z - z₀)) + A (B z₀) := hAffShift A (B z₀) _
          _ = (z - z₀) + z₀ := by rw [hLin_inv (z - z₀), hAB_z₀]
          _ = z := sub_add_cancel z z₀
      have hInj_Blin : Function.Injective B.linear :=
        Function.LeftInverse.injective hLin_inv
      let e_B : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo B.linear hInj_Blin
      have hBA_all : ∀ w : R3, B (A w) = w := by
        intro w
        let z : R3 := z₀ + e_B.symm (w - B z₀)
        have hBz : B z = w := by
          dsimp only [z]
          rw [hAffShift B z₀ (e_B.symm (w - B z₀))]
          have he : B.linear (e_B.symm (w - B z₀)) = w - B z₀ := by
            change e_B (e_B.symm (w - B z₀)) = w - B z₀
            exact e_B.apply_symm_apply (w - B z₀)
          rw [he, sub_add_cancel]
        rw [← hBz, hAB_all z, hBz]
      exact ⟨(B, A), hEqB, hEqA, hAB_all, hBA_all⟩
  let pair_of : Fin cells_core.length → (R3 →ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] R3) :=
    fun k => if hk : P_col k then Classical.choose (hColPairExists k hk)
             else (AffineMap.id ℝ R3, AffineMap.id ℝ R3)
  let B_of : Fin cells_core.length → (R3 →ᵃ[ℝ] R3) := fun k => (pair_of k).1
  let A_of : Fin cells_core.length → (R3 →ᵃ[ℝ] R3) := fun k => (pair_of k).2
  have hBA_spec : ∀ k : Fin cells_core.length, P_col k →
      Set.EqOn Φ_step (B_of k) (polyCellSet (H_of k)) ∧
      Set.EqOn h_tilde (A_of k) (Φ_step '' polyCellSet (H_of k)) ∧
      (∀ z : R3, A_of k (B_of k z) = z) ∧
      (∀ w : R3, B_of k (A_of k w) = w) := by
    intro k hk
    dsimp only [B_of, A_of, pair_of]
    rw [dif_pos hk]
    exact Classical.choose_spec (hColPairExists k hk)
  let pullbackCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3 :=
    fun A H => H.map (fun q => (LinearMap.adjoint A.linear q.1, q.2 - inner ℝ q.1 (A 0)))
  have hPullbackMem : ∀ (A : R3 →ᵃ[ℝ] R3) (H : PolyCell3) (x' : R3),
      x' ∈ polyCellSet (pullbackCell A H) ↔ A x' ∈ polyCellSet H := by
    intro A H x'
    simp only [polyCellSet, pullbackCell, List.mem_map, Set.mem_setOf_eq]
    have hAx' : A x' = A.linear x' + A 0 := by
      simpa [zero_add] using hAffShift A 0 x'
    constructor
    · intro h q hq
      have h1 := h (LinearMap.adjoint A.linear q.1, q.2 - inner ℝ q.1 (A 0)) ⟨q, hq, rfl⟩
      dsimp only at h1
      rw [LinearMap.adjoint_inner_left] at h1
      rw [hAx', inner_add_right]
      linarith
    · rintro h _ ⟨q, hq, rfl⟩
      dsimp only
      rw [LinearMap.adjoint_inner_left]
      have h1 := h q hq
      rw [hAx', inner_add_right] at h1
      linarith
  let Q_of : Fin cells_core.length → PolyCell3 :=
    fun k => boxPolyCell a b ++ pullbackCell (A_of k) (H_of k)
  have hQ_mem : ∀ (k : Fin cells_core.length) (x' : R3),
      x' ∈ polyCellSet (Q_of k) ↔ x' ∈ X_box ∧ A_of k x' ∈ polyCellSet (H_of k) := by
    intro k x'
    have hApp : x' ∈ polyCellSet (Q_of k) ↔
        x' ∈ polyCellSet (boxPolyCell a b) ∧
        x' ∈ polyCellSet (pullbackCell (A_of k) (H_of k)) := by
      simp only [Q_of, polyCellSet, List.mem_append, Set.mem_setOf_eq]
      exact ⟨fun h => ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩,
             fun ⟨h1, h2⟩ q hq => hq.elim (h1 q) (h2 q)⟩
    rw [hApp, hBoxCellSet, hPullbackMem]
  have hQ_sub : ∀ k : Fin cells_core.length, polyCellSet (Q_of k) ⊆ X_box :=
    fun k x' hx' => ((hQ_mem k x').mp hx').1
  have hQ_eqOn : ∀ k : Fin cells_core.length, P_col k →
      Set.EqOn h_tilde (A_of k) (polyCellSet (Q_of k)) := by
    intro k hk x' hx'
    obtain ⟨hEqB, hEqA, _, hBA⟩ := hBA_spec k hk
    have hz : A_of k x' ∈ polyCellSet (H_of k) := ((hQ_mem k x').mp hx').2
    have hΦz : Φ_step (A_of k x') = x' := by
      rw [hEqB hz, hBA x']
    exact hEqA ⟨A_of k x', hz, hΦz⟩
  have hQ_fwd : ∀ k : Fin cells_core.length, P_col k →
      ∀ x' ∈ X_box, h_tilde x' ∈ polyCellSet (H_of k) → x' ∈ polyCellSet (Q_of k) := by
    intro k hk x' hx' hht_mem
    obtain ⟨hEqB, _, hAB, _⟩ := hBA_spec k hk
    have hΦht : Φ_step (h_tilde x') = x' := (hB_fwd x' (hXbox_sub_B hx')).2
    have hBht : B_of k (h_tilde x') = x' := by
      rw [← hEqB hht_mem, hΦht]
    have hAx' : A_of k x' = h_tilde x' := by
      calc A_of k x' = A_of k (B_of k (h_tilde x')) := by rw [hBht]
        _ = h_tilde x' := hAB (h_tilde x')
    refine (hQ_mem k x').mpr ⟨hx', ?_⟩
    rw [hAx']
    exact hht_mem
  have hQ_int : ∀ k : Fin cells_core.length, P_col k →
      ∀ x' ∈ interior (polyCellSet (Q_of k)),
        h_tilde x' ∈ interior (polyCellSet (H_of k)) := by
    intro k hk x' hx'_int
    obtain ⟨_, _, hAB, hBA⟩ := hBA_spec k hk
    have hx'_Q : x' ∈ polyCellSet (Q_of k) := interior_subset hx'_int
    have hht_eq : h_tilde x' = A_of k x' := hQ_eqOn k hk hx'_Q
    let O_k : Set R3 := (B_of k) ⁻¹' interior (polyCellSet (Q_of k))
    have hOpen_Ok : IsOpen O_k :=
      isOpen_interior.preimage (B_of k).continuous_of_finiteDimensional
    have hSub_Ok : O_k ⊆ polyCellSet (H_of k) := by
      intro z hz
      have hBz_Q : B_of k z ∈ polyCellSet (Q_of k) := interior_subset hz
      have hABz : A_of k (B_of k z) ∈ polyCellSet (H_of k) := ((hQ_mem k _).mp hBz_Q).2
      rwa [hAB z] at hABz
    have hht_Ok : h_tilde x' ∈ O_k := by
      change B_of k (h_tilde x') ∈ interior (polyCellSet (Q_of k))
      rw [hht_eq, hBA x']
      exact hx'_int
    exact interior_maximal hSub_Ok hOpen_Ok hht_Ok
  let activeIdx : List (Fin cells_core.length) :=
    (List.finRange cells_core.length).filter
      (fun k => decide (P_col k ∧ (interior (polyCellSet (Q_of k))).Nonempty))
  let cells_X : List PolyCell3 := activeIdx.map Q_of
  have hClosedUnion : ∀ L : List PolyCell3,
      IsClosed {x' : R3 | ∃ Q ∈ L, x' ∈ polyCellSet Q} := by
    intro L
    induction L with
    | nil =>
        have hEq : {x' : R3 | ∃ Q ∈ ([] : List PolyCell3), x' ∈ polyCellSet Q} = ∅ := by
          ext x'; simp
        rw [hEq]
        exact isClosed_empty
    | cons Q Qs ih =>
        have hEq : {x' : R3 | ∃ Q' ∈ Q :: Qs, x' ∈ polyCellSet Q'} =
            polyCellSet Q ∪ {x' : R3 | ∃ Q' ∈ Qs, x' ∈ polyCellSet Q'} := by
          ext x'
          simp only [List.mem_cons, Set.mem_setOf_eq, Set.mem_union]
          exact ⟨fun ⟨Q', hQ', hx'⟩ =>
                   hQ'.elim (fun h => Or.inl (by rwa [← h])) (fun h => Or.inr ⟨Q', h, hx'⟩),
                 fun h => h.elim (fun hx' => ⟨Q, Or.inl rfl, hx'⟩)
                   (fun ⟨Q', hQ', hx'⟩ => ⟨Q', Or.inr hQ', hx'⟩)⟩
        rw [hEq]
        exact (hClosedCell Q).union ih
  have hFiniteBaire : ∀ (L : List (Fin cells_core.length)) (U : Set R3),
      IsOpen U → U.Nonempty →
      (∀ w ∈ U, ∃ k ∈ L, h_tilde w ∈ polyCellSet (H_of k)) →
      ∃ k ∈ L, ∃ V : Set R3,
        IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ w ∈ V, h_tilde w ∈ polyCellSet (H_of k) := by
    intro L
    induction L with
    | nil =>
        intro U _ ⟨u₀, hu₀⟩ hCov
        rcases hCov u₀ hu₀ with ⟨k, hk, _⟩
        simp at hk
    | cons k₀ ks ih =>
        intro U hOpenU hNeU hCov
        let C₀ : Set R3 := h_tilde ⁻¹' polyCellSet (H_of k₀)
        have hClosed_C₀ : IsClosed C₀ := (hClosedCell (H_of k₀)).preimage hCont_ht
        by_cases hSub : U ⊆ C₀
        · exact ⟨k₀, List.mem_cons.mpr (Or.inl rfl), U, hOpenU, hNeU, Set.Subset.rfl,
            fun w hw => hSub hw⟩
        · obtain ⟨u₁, hu₁U, hu₁_not⟩ := Set.not_subset.mp hSub
          let U' : Set R3 := U \ C₀
          have hOpenU' : IsOpen U' := hOpenU.sdiff hClosed_C₀
          have hNeU' : U'.Nonempty := ⟨u₁, hu₁U, hu₁_not⟩
          have hCov' : ∀ w ∈ U', ∃ k ∈ ks, h_tilde w ∈ polyCellSet (H_of k) := by
            intro w ⟨hwU, hw_not⟩
            rcases hCov w hwU with ⟨k, hk_cons, hwk⟩
            rcases List.mem_cons.mp hk_cons with rfl | hk_ks
            · exact False.elim (hw_not hwk)
            · exact ⟨k, hk_ks, hwk⟩
          obtain ⟨k₁, hk₁_ks, V, hOpenV, hNeV, hSubVU', hV_cell⟩ :=
            ih U' hOpenU' hNeU' hCov'
          exact ⟨k₁, List.mem_cons.mpr (Or.inr hk₁_ks), V, hOpenV, hNeV,
            Set.Subset.trans hSubVU' Set.diff_subset, hV_cell⟩
  have hNodup_act : activeIdx.Nodup :=
    List.Nodup.filter _ (List.nodup_finRange cells_core.length)
  have hPart_Xbox : IsPolyCellPartition X_box cells_X := by
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      rcases List.mem_map.mp hQ with ⟨k, hk, rfl⟩
      exact (of_decide_eq_true (List.mem_filter.mp hk).2).2
    · intro i j hij
      have hlen_eq : cells_X.length = activeIdx.length := by simp [cells_X]
      have hi_lt : i.val < activeIdx.length := hlen_eq ▸ i.isLt
      have hj_lt : j.val < activeIdx.length := hlen_eq ▸ j.isLt
      let k_i : Fin cells_core.length := activeIdx[i.val]'hi_lt
      let k_j : Fin cells_core.length := activeIdx[j.val]'hj_lt
      have hCell_i : cells_X[i] = Q_of k_i := by
        rw [Fin.getElem_fin]
        exact List.getElem_map Q_of
      have hCell_j : cells_X[j] = Q_of k_j := by
        rw [Fin.getElem_fin]
        exact List.getElem_map Q_of
      have hki_mem : k_i ∈ activeIdx := List.getElem_mem _
      have hkj_mem : k_j ∈ activeIdx := List.getElem_mem _
      have hP_ki : P_col k_i := (of_decide_eq_true (List.mem_filter.mp hki_mem).2).1
      have hP_kj : P_col k_j := (of_decide_eq_true (List.mem_filter.mp hkj_mem).2).1
      have hne_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
      have hne_k : k_i ≠ k_j := by
        intro hEq
        exact hne_val ((hNodup_act.getElem_inj_iff).mp hEq)
      rw [hCell_i, hCell_j, Set.disjoint_left]
      intro x' hx'_i hx'_j
      have hht_i : h_tilde x' ∈ interior (polyCellSet cells_core[k_i]) :=
        hQ_int k_i hP_ki x' hx'_i
      have hht_j : h_tilde x' ∈ interior (polyCellSet cells_core[k_j]) :=
        hQ_int k_j hP_kj x' hx'_j
      exact Set.disjoint_left.mp (hPart_core.2.1 k_i k_j hne_k) hht_i hht_j
    · let S_cov : Set R3 := {x' : R3 | ∃ Q ∈ cells_X, x' ∈ polyCellSet Q}
      change X_box = S_cov
      have hScov_sub : S_cov ⊆ X_box := by
        rintro x' ⟨Q, hQ, hx'⟩
        rcases List.mem_map.mp hQ with ⟨k, _, rfl⟩
        exact hQ_sub k hx'
      have hClosed_Scov : IsClosed S_cov := hClosedUnion cells_X
      let colIdx : List (Fin cells_core.length) :=
        (List.finRange cells_core.length).filter (fun k => decide (P_col k))
      have hObox_cov_col : ∀ w ∈ openBox3 a b,
          ∃ k ∈ colIdx, h_tilde w ∈ polyCellSet (H_of k) := by
        intro w hw
        have hw_B : w ∈ B_open := hXbox_sub_B (hObox_sub_Xbox hw)
        obtain ⟨hw_W, hΦw⟩ := hB_fwd w hw_B
        rw [hPart_core.2.2] at hw_W
        rcases hw_W with ⟨H, hH_mem, hw_H⟩
        rcases List.mem_iff_getElem.mp hH_mem with ⟨idx, hidx, rfl⟩
        let k : Fin cells_core.length := ⟨idx, hidx⟩
        have hk_H : H_of k = cells_core[idx]'hidx := Fin.getElem_fin cells_core k hidx
        have hw_Hk : h_tilde w ∈ polyCellSet (H_of k) := by
          rw [hk_H]
          exact hw_H
        have hP_k : P_col k := by
          refine ⟨h_tilde w, hw_Hk, ?_⟩
          rw [hΦw]
          exact hw_B.1
        refine ⟨k, ?_, hw_Hk⟩
        exact List.mem_filter.mpr ⟨by simp, decide_eq_true hP_k⟩
      have hObox_sub_Scov : openBox3 a b ⊆ S_cov := by
        intro x' hx'_obox
        rw [← hClosed_Scov.closure_eq, mem_closure_iff]
        intro O hOpenO hx'O
        let U : Set R3 := O ∩ openBox3 a b
        have hOpenU : IsOpen U := hOpenO.inter hOpen_obox
        have hNeU : U.Nonempty := ⟨x', hx'O, hx'_obox⟩
        have hCovU : ∀ w ∈ U, ∃ k ∈ colIdx, h_tilde w ∈ polyCellSet (H_of k) :=
          fun w hw => hObox_cov_col w hw.2
        obtain ⟨k₀, hk₀_col, V, hOpenV, hNeV, hSubVU, hV_cell⟩ :=
          hFiniteBaire colIdx U hOpenU hNeU hCovU
        have hP_k₀ : P_col k₀ := of_decide_eq_true (List.mem_filter.mp hk₀_col).2
        have hSubV_Q : V ⊆ polyCellSet (Q_of k₀) := by
          intro w hw
          have hw_Xbox : w ∈ X_box := hObox_sub_Xbox (hSubVU hw).2
          exact hQ_fwd k₀ hP_k₀ w hw_Xbox (hV_cell w hw)
        have hSubV_int : V ⊆ interior (polyCellSet (Q_of k₀)) :=
          interior_maximal hSubV_Q hOpenV
        obtain ⟨v₀, hv₀V⟩ := hNeV
        have hIntNe_k₀ : (interior (polyCellSet (Q_of k₀))).Nonempty :=
          ⟨v₀, hSubV_int hv₀V⟩
        have hk₀_act : k₀ ∈ activeIdx :=
          List.mem_filter.mpr ⟨by simp, decide_eq_true ⟨hP_k₀, hIntNe_k₀⟩⟩
        have hQk₀_mem : Q_of k₀ ∈ cells_X := List.mem_map.mpr ⟨k₀, hk₀_act, rfl⟩
        exact ⟨v₀, (hSubVU hv₀V).1, Q_of k₀, hQk₀_mem, hSubV_Q hv₀V⟩
      have hXbox_sub_Scov : X_box ⊆ S_cov := by
        rw [← hClos_obox]
        exact closure_minimal hObox_sub_Scov hClosed_Scov
      exact Set.Subset.antisymm hXbox_sub_Scov hScov_sub
  have hPA_Xbox : IsPiecewiseAffineMapOn X_box h_tilde := by
    refine ⟨hCont_ht.continuousOn, cells_X, hPart_Xbox, ?_⟩
    intro Q hQ
    rcases List.mem_map.mp hQ with ⟨k, hk, rfl⟩
    have hP_k : P_col k := (of_decide_eq_true (List.mem_filter.mp hk).2).1
    exact ⟨A_of k, hQ_eqOn k hP_k⟩
  have hOpen_img : IsOpen (h_tilde '' openBox3 a b) :=
    hTK_open X_box (openBox3 a b) h_tilde hCompact_Xbox hPA_Xbox
      hInj_ht.injOn hOpen_obox (by rw [hInt_Xbox])
  have hImg_sub_W : h_tilde '' openBox3 a b ⊆ W_core := by
    rintro _ ⟨x', hx', rfl⟩
    exact (hB_fwd x' (hXbox_sub_B (hObox_sub_Xbox hx'))).1
  exact interior_maximal hImg_sub_W hOpen_img (Set.mem_image_of_mem h_tilde hx_obox)


theorem sd2_collar_rim_sub_ann_bdry_carrier : ∀ (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
        IsOrientedTriSurf2 S →
        (let S' := cutSurfByPlanes planes S;
         (S ≠ [] → S' ≠ []) ∧
         IsOrientedTriSurf2 S' ∧
         annSurfCarrier S' = annSurfCarrier S ∧
         annBdryCarrier S' = annBdryCarrier S ∧
         annNegTwoChi S' = annNegTwoChi S ∧
         (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
         (∀ t' ∈ S', ∀ p ∈ planes,
           (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
           (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))))
      (h_tilde Φ_step : R3 → R3) (W_core : Set R3)
      (p : ℝ × ℝ) (r₀ ℓ_b ℓ₂ : ℝ)
      (cells_core : List PolyCell3) (S_surf : List AnnTri3),
      Continuous h_tilde →
      Function.Injective h_tilde →
      (∀ i : Fin 3, Continuous (fun z => Φ_step z i)) →
      0 < r₀ →
      0 < ℓ_b →
      ℓ_b < ℓ₂ →
      IsPolyCellPartition W_core cells_core →
      (∀ H ∈ cells_core, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (polyCellSet H)) →
      IsOrientedTriSurf2 S_surf →
      annSurfCarrier S_surf ⊆ W_core →
      (∀ y ∈ annSurfCarrier S_surf, ℓ_b ≤ |Φ_step y 0| →
        |Φ_step y 0| ≤ ℓ₂ ∧
        max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) = r₀ ∧
        h_tilde (Φ_step y) = y) →
      (∀ x : R3, |x 0| = ℓ₂ → max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ →
        h_tilde x ∈ annSurfCarrier S_surf ∧ Φ_step (h_tilde x) = x) →
      ∀ x : R3, |x 0| = ℓ₂ → max (|x 1 - p.1|) (|x 2 - p.2|) = r₀ →
        h_tilde x ∈ annBdryCarrier S_surf :=
by
  
  have hAffAdd : ∀ (f : R3 →ᵃ[ℝ] (ℝ × ℝ)) (q v : R3),
      f (q + v) = f q + f.linear v := by
    intro f q v
    have h := f.map_vadd q v
    simpa only [vadd_eq_add, add_comm] using h

  have hAffSub : ∀ (f : R3 →ᵃ[ℝ] (ℝ × ℝ)) (q₁ q₂ : R3),
      f q₂ - f q₁ = f.linear (q₂ - q₁) := by
    intro f q₁ q₂
    have h := hAffAdd f q₁ (q₂ - q₁)
    rw [add_sub_cancel] at h
    rw [h, add_sub_cancel_left]

  have hTriBary : ∀ (v₁ v₂ v₃ y : R3),
      y ∈ annTriSet (v₁, v₂, v₃) ↔
        ∃ α₁ α₂ α₃ : ℝ, 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧
          α₁ + α₂ + α₃ = 1 ∧ y = α₁ • v₁ + α₂ • v₂ + α₃ • v₃ := by
    intro v₁ v₂ v₃ y
    constructor
    · intro hy
      let S_b : Set R3 := {z : R3 | ∃ α₁ α₂ α₃ : ℝ, 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧
        α₁ + α₂ + α₃ = 1 ∧ z = α₁ • v₁ + α₂ • v₂ + α₃ • v₃}
      have hSub : ({v₁, v₂, v₃} : Set R3) ⊆ S_b := by
        rintro z (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ S_b := by
        rintro z₁ ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hα, rfl⟩
               z₂ ⟨β₁, β₂, β₃, hβ₁, hβ₂, hβ₃, hβ, rfl⟩ a b ha hb hab
        have hsum1 : (a * α₁ + b * β₁) + (a * α₂ + b * β₂) + (a * α₃ + b * β₃) = 1 := by
          calc (a * α₁ + b * β₁) + (a * α₂ + b * β₂) + (a * α₃ + b * β₃)
              = a * (α₁ + α₂ + α₃) + b * (β₁ + β₂ + β₃) := by ring
            _ = a * 1 + b * 1 := by rw [hα, hβ]
            _ = 1 := by linarith
        refine ⟨a * α₁ + b * β₁, a * α₂ + b * β₂, a * α₃ + b * β₃,
          by positivity, by positivity, by positivity, hsum1, ?_⟩
        simp only [add_smul, smul_add, mul_smul]
        abel
      exact convexHull_min hSub hConv hy
    · rintro ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hsum, rfl⟩
      have hv₁ : v₁ ∈ annTriSet (v₁, v₂, v₃) := subset_convexHull ℝ _ (by simp)
      have hv₂ : v₂ ∈ annTriSet (v₁, v₂, v₃) := subset_convexHull ℝ _ (by simp)
      have hv₃ : v₃ ∈ annTriSet (v₁, v₂, v₃) := subset_convexHull ℝ _ (by simp)
      have hConv : Convex ℝ (annTriSet (v₁, v₂, v₃)) := convex_convexHull ℝ _
      by_cases h23 : α₂ + α₃ = 0
      · have h2 : α₂ = 0 := by linarith
        have h3 : α₃ = 0 := by linarith
        have h1 : α₁ = 1 := by linarith
        subst h1; subst h2; subst h3
        simpa using hv₁
      · have h23_pos : 0 < α₂ + α₃ := lt_of_le_of_ne (by linarith) (Ne.symm h23)
        let q : R3 := (α₂ / (α₂ + α₃)) • v₂ + (α₃ / (α₂ + α₃)) • v₃
        have hq : q ∈ annTriSet (v₁, v₂, v₃) :=
          hConv hv₂ hv₃ (by positivity) (by positivity) (by rw [← add_div, div_self h23])
        have hcomb : α₁ • v₁ + (α₂ + α₃) • q ∈ annTriSet (v₁, v₂, v₃) :=
          hConv hv₁ hq hα₁ (le_of_lt h23_pos) (by linarith)
        have hEq : α₁ • v₁ + (α₂ + α₃) • q = α₁ • v₁ + α₂ • v₂ + α₃ • v₃ := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h23,
            mul_div_cancel₀ _ h23, add_assoc]
        rwa [hEq] at hcomb

  have hNonColDist : ∀ {u v w : R3}, ¬ Collinear ℝ ({u, v, w} : Set R3) →
      u ≠ v ∧ v ≠ w ∧ u ≠ w := by
    intro u v w hnc
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact hnc ((collinear_pair ℝ u w).subset (by
        rintro z (rfl | rfl | rfl) <;> simp))
    · rintro rfl
      exact hnc ((collinear_pair ℝ u v).subset (by
        rintro z (rfl | rfl | rfl) <;> simp))
    · rintro rfl
      exact hnc ((collinear_pair ℝ u v).subset (by
        rintro z (rfl | rfl | rfl) <;> simp))

  have hCycSetEq : ∀ (t : AnnTri3) (a b c : R3),
      (t = (a, b, c) ∨ t = (c, a, b) ∨ t = (b, c, a)) →
      ({t.1, t.2.1, t.2.2} : Set R3) = {a, b, c} := by
    intro t a b c hcyc
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hcyc with rfl | rfl | rfl <;> tauto

  have hOffSeg : ∀ {a b c q : R3} {γ_p : ℝ},
      ¬ Collinear ℝ ({a, b, c} : Set R3) →
      q ∈ segment ℝ a b →
      γ_p ∈ Set.Ioo (0 : ℝ) 1 →
      (1 - γ_p) • q + γ_p • c ∉ segment ℝ a b := by
    intro a b c q γ_p hnc hq hγ hmem
    rw [segment_eq_image] at hq hmem
    rcases hq with ⟨μ, _, rfl⟩
    rcases hmem with ⟨β, _, hEq⟩
    dsimp only at hEq ⊢
    have hγ_ne : γ_p ≠ 0 := ne_of_gt hγ.1
    have hRel : γ_p • (c - a) = (β - (1 - γ_p) * μ) • (b - a) := by
      calc γ_p • (c - a)
          = ((1 - γ_p) • ((1 - μ) • a + μ • b) + γ_p • c) -
              (a + ((1 - γ_p) * μ) • (b - a)) := by
            simp only [smul_add, smul_sub, sub_smul, mul_smul, one_smul]
            abel
        _ = ((1 - β) • a + β • b) - (a + ((1 - γ_p) * μ) • (b - a)) := by rw [← hEq]
        _ = (β - (1 - γ_p) * μ) • (b - a) := by
            simp only [smul_sub, sub_smul, one_smul]
            abel
    have hc_eq : c = (γ_p⁻¹ * (β - (1 - γ_p) * μ)) • (b - a) + a := by
      have h1 := congr_arg (fun z : R3 => γ_p⁻¹ • z) hRel
      simp only [smul_smul, inv_mul_cancel₀ hγ_ne, one_smul] at h1
      calc c = (c - a) + a := (sub_add_cancel c a).symm
        _ = (γ_p⁻¹ * (β - (1 - γ_p) * μ)) • (b - a) + a := by rw [h1]
    apply hnc
    rw [collinear_iff_of_mem (show a ∈ ({a, b, c} : Set R3) by simp)]
    refine ⟨b - a, ?_⟩
    rintro z (rfl | rfl | rfl)
    · exact ⟨0, by simp [vadd_eq_add]⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
    · exact ⟨γ_p⁻¹ * (β - (1 - γ_p) * μ), by simpa only [vadd_eq_add] using hc_eq⟩

  
  have hS2 : ∀ (t : AnnTri3) (ψ_aff : R3 →ᵃ[ℝ] (ℝ × ℝ)) (y_star : R3) (r_star : ℝ),
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      0 < r_star →
      y_star ∈ annTriSet t →
      y_star ≠ t.1 →
      y_star ≠ t.2.1 →
      y_star ≠ t.2.2 →
      (ψ_aff y_star).2 = 0 →
      (∀ y ∈ Metric.ball y_star r_star ∩ annTriSet t, 0 ≤ (ψ_aff y).2) →
      Set.InjOn ψ_aff (Metric.ball y_star r_star ∩ annTriSet t) →
      ∃ (a b c : R3) (lam : ℝ),
        (t = (a, b, c) ∨ t = (c, a, b) ∨ t = (b, c, a)) ∧
        lam ∈ Set.Ioo (0 : ℝ) 1 ∧
        y_star = (1 - lam) • a + lam • b := by
    rintro ⟨v₁, v₂, v₃⟩ ψ_aff y_star r_star hnc_t hr_star_pos hy_t
      hy_ne_1 hy_ne_2 hy_ne_3 hψ_zero hψ_nn hψ_inj
    obtain ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hα_sum, hy_bary⟩ := (hTriBary v₁ v₂ v₃ y_star).mp hy_t
    by_cases hα₃_0 : α₃ = 0
    · refine ⟨v₁, v₂, v₃, α₂, Or.inl rfl, ⟨?_, ?_⟩, ?_⟩
      · rcases lt_or_eq_of_le hα₂ with hpos | hzero
        · exact hpos
        · exfalso; apply hy_ne_1
          have h1 : α₁ = 1 := by linarith
          rw [hy_bary, h1, ← hzero, hα₃_0]; simp
      · have hpos₁ : 0 < α₁ := by
          rcases lt_or_eq_of_le hα₁ with hpos | hzero
          · exact hpos
          · exfalso; apply hy_ne_2
            have h2 : α₂ = 1 := by linarith
            rw [hy_bary, ← hzero, h2, hα₃_0]; simp
        linarith
      · have h1 : α₁ = 1 - α₂ := by linarith
        rw [hy_bary, h1, hα₃_0]; simp
    · by_cases hα₁_0 : α₁ = 0
      · refine ⟨v₂, v₃, v₁, α₃, Or.inr (Or.inl rfl), ⟨?_, ?_⟩, ?_⟩
        · exact lt_of_le_of_ne hα₃ (Ne.symm hα₃_0)
        · have hpos₂ : 0 < α₂ := by
            rcases lt_or_eq_of_le hα₂ with hpos | hzero
            · exact hpos
            · exfalso; apply hy_ne_3
              have h3 : α₃ = 1 := by linarith
              rw [hy_bary, hα₁_0, ← hzero, h3]; simp
          linarith
        · have h2 : α₂ = 1 - α₃ := by linarith
          rw [hy_bary, hα₁_0, h2]; simp
      · by_cases hα₂_0 : α₂ = 0
        · refine ⟨v₃, v₁, v₂, α₁, Or.inr (Or.inr rfl), ⟨?_, ?_⟩, ?_⟩
          · exact lt_of_le_of_ne hα₁ (Ne.symm hα₁_0)
          · have hpos₃ : 0 < α₃ := lt_of_le_of_ne hα₃ (Ne.symm hα₃_0)
            linarith
          · have h3 : α₃ = 1 - α₁ := by linarith
            rw [hy_bary, hα₂_0, h3]
            simp only [zero_smul, add_zero]
            abel
        · exfalso
          have hα₁_pos : 0 < α₁ := lt_of_le_of_ne hα₁ (Ne.symm hα₁_0)
          have hα₂_pos : 0 < α₂ := lt_of_le_of_ne hα₂ (Ne.symm hα₂_0)
          have hα₃_pos : 0 < α₃ := lt_of_le_of_ne hα₃ (Ne.symm hα₃_0)
          let u₁ : R3 := v₁ - v₂
          let u₂ : R3 := v₂ - v₃
          let D_n : ℝ := ‖u₁‖ + ‖u₂‖ + 1
          have hden_pos : 0 < D_n := by positivity
          let η : ℝ := (1 / 4 : ℝ) * min α₁ (min α₂ (min α₃ (r_star / D_n)))
          have hη_pos : 0 < η := by positivity
          have hη_le1 : η ≤ α₁ / 4 := by
            dsimp only [η]; linarith [min_le_left α₁ (min α₂ (min α₃ (r_star / D_n)))]
          have hη_le2 : η ≤ α₂ / 4 := by
            dsimp only [η]
            have hm1 := min_le_right α₁ (min α₂ (min α₃ (r_star / D_n)))
            have hm2 := min_le_left α₂ (min α₃ (r_star / D_n))
            linarith
          have hη_le3 : η ≤ α₃ / 4 := by
            dsimp only [η]
            have hm1 := min_le_right α₁ (min α₂ (min α₃ (r_star / D_n)))
            have hm2 := min_le_right α₂ (min α₃ (r_star / D_n))
            have hm3 := min_le_left α₃ (r_star / D_n)
            linarith
          have hη_ler : η ≤ (r_star / D_n) / 4 := by
            dsimp only [η]
            have hm1 := min_le_right α₁ (min α₂ (min α₃ (r_star / D_n)))
            have hm2 := min_le_right α₂ (min α₃ (r_star / D_n))
            have hm3 := min_le_right α₃ (r_star / D_n)
            linarith
          let pt : ℝ → ℝ → R3 := fun s₁ s₂ => y_star + (s₁ • u₁ + s₂ • u₂)
          have hpt_mem : ∀ s₁ s₂ : ℝ, |s₁| ≤ η → |s₂| ≤ η →
              pt s₁ s₂ ∈ Metric.ball y_star r_star ∩ annTriSet (v₁, v₂, v₃) := by
            intro s₁ s₂ hs₁ hs₂
            rcases abs_le.mp hs₁ with ⟨hs₁_lo, hs₁_hi⟩
            rcases abs_le.mp hs₂ with ⟨hs₂_lo, hs₂_hi⟩
            refine ⟨?_, ?_⟩
            · rw [Metric.mem_ball, dist_eq_norm]
              have hdiff : pt s₁ s₂ - y_star = s₁ • u₁ + s₂ • u₂ := by
                dsimp only [pt]; abel
              rw [hdiff]
              have htri : ‖s₁ • u₁ + s₂ • u₂‖ ≤ |s₁| * ‖u₁‖ + |s₂| * ‖u₂‖ := by
                calc ‖s₁ • u₁ + s₂ • u₂‖ ≤ ‖s₁ • u₁‖ + ‖s₂ • u₂‖ := norm_add_le _ _
                  _ = |s₁| * ‖u₁‖ + |s₂| * ‖u₂‖ := by
                      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
              have hle_η : |s₁| * ‖u₁‖ + |s₂| * ‖u₂‖ ≤ η * (‖u₁‖ + ‖u₂‖) := by
                calc |s₁| * ‖u₁‖ + |s₂| * ‖u₂‖
                    ≤ η * ‖u₁‖ + η * ‖u₂‖ :=
                      add_le_add (mul_le_mul_of_nonneg_right hs₁ (norm_nonneg _))
                                 (mul_le_mul_of_nonneg_right hs₂ (norm_nonneg _))
                  _ = η * (‖u₁‖ + ‖u₂‖) := by ring
              have hlt_r : η * D_n ≤ r_star / 4 := by
                have h1 := mul_le_mul_of_nonneg_right hη_ler (le_of_lt hden_pos)
                have h2 : (r_star / D_n) / 4 * D_n = r_star / 4 := by
                  field_simp [ne_of_gt hden_pos]
                linarith
              dsimp only [D_n] at hlt_r
              nlinarith [norm_nonneg u₁, norm_nonneg u₂]
            · rw [hTriBary]
              refine ⟨α₁ + s₁, α₂ - s₁ + s₂, α₃ - s₂,
                by linarith, by linarith, by linarith, by linarith, ?_⟩
              dsimp only [pt, u₁, u₂]
              rw [hy_bary]
              simp only [add_smul, sub_smul, smul_sub]
              abel
          have hψ_pt : ∀ s₁ s₂ : ℝ,
              ψ_aff (pt s₁ s₂) = ψ_aff y_star + s₁ • ψ_aff.linear u₁ + s₂ • ψ_aff.linear u₂ := by
            intro s₁ s₂
            dsimp only [pt]
            rw [hAffAdd, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul, add_assoc]
          have hLu₁_2 : (ψ_aff.linear u₁).2 = 0 := by
            have hp_nn := hψ_nn (pt η 0)
              (hpt_mem η 0 (le_of_eq (abs_of_pos hη_pos)) (by simp [le_of_lt hη_pos]))
            have hm_nn := hψ_nn (pt (-η) 0)
              (hpt_mem (-η) 0 (by simp [abs_of_pos hη_pos]) (by simp [le_of_lt hη_pos]))
            rw [hψ_pt η 0] at hp_nn
            rw [hψ_pt (-η) 0] at hm_nn
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hψ_zero] at hp_nn hm_nn
            nlinarith
          have hLu₂_2 : (ψ_aff.linear u₂).2 = 0 := by
            have hp_nn := hψ_nn (pt 0 η)
              (hpt_mem 0 η (by simp [le_of_lt hη_pos]) (le_of_eq (abs_of_pos hη_pos)))
            have hm_nn := hψ_nn (pt 0 (-η))
              (hpt_mem 0 (-η) (by simp [le_of_lt hη_pos]) (by simp [abs_of_pos hη_pos]))
            rw [hψ_pt 0 η] at hp_nn
            rw [hψ_pt 0 (-η)] at hm_nn
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hψ_zero] at hp_nn hm_nn
            nlinarith
          let δ₁ : ℝ := (ψ_aff.linear u₁).1
          let δ₂ : ℝ := (ψ_aff.linear u₂).1
          have hy_ball_t : y_star ∈ Metric.ball y_star r_star ∩ annTriSet (v₁, v₂, v₃) :=
            ⟨Metric.mem_ball_self hr_star_pos, hy_t⟩
          by_cases hδ₁ : δ₁ = 0
          · have hp_mem := hpt_mem η 0 (le_of_eq (abs_of_pos hη_pos)) (by simp [le_of_lt hη_pos])
            have hψ_eq_y : ψ_aff (pt η 0) = ψ_aff y_star := by
              rw [hψ_pt η 0]
              ext
              · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
                dsimp only [δ₁] at hδ₁
                rw [hδ₁]
                ring
              · simp [hLu₁_2]
            have hpt_eq : pt η 0 = y_star := hψ_inj hp_mem hy_ball_t hψ_eq_y
            have h1 : η • u₁ = 0 := by
              calc η • u₁ = pt η 0 - y_star := by
                    dsimp only [pt]; simp only [zero_smul, add_zero]; abel
                _ = 0 := by rw [hpt_eq, sub_self]
            have hu₁_zero : u₁ = 0 := (smul_eq_zero.mp h1).resolve_left (ne_of_gt hη_pos)
            exact (hNonColDist hnc_t).1 (sub_eq_zero.mp hu₁_zero)
          · let M : ℝ := |δ₁| + |δ₂|
            have hM_pos : 0 < M := add_pos_of_pos_of_nonneg (abs_pos.mpr hδ₁) (abs_nonneg δ₂)
            let s₁ : ℝ := η * (δ₂ / M)
            let s₂ : ℝ := -η * (δ₁ / M)
            have hs₁_le : |s₁| ≤ η := by
              dsimp only [s₁]
              rw [abs_mul, abs_of_pos hη_pos, abs_div, abs_of_pos hM_pos]
              have hdiv_le : |δ₂| / M ≤ 1 :=
                (div_le_one hM_pos).mpr (by dsimp only [M]; linarith [abs_nonneg δ₁])
              nlinarith
            have hs₂_le : |s₂| ≤ η := by
              dsimp only [s₂]
              rw [neg_mul, abs_neg, abs_mul, abs_of_pos hη_pos, abs_div, abs_of_pos hM_pos]
              have hdiv_le : |δ₁| / M ≤ 1 :=
                (div_le_one hM_pos).mpr (by dsimp only [M]; linarith [abs_nonneg δ₂])
              nlinarith
            have hp_mem := hpt_mem s₁ s₂ hs₁_le hs₂_le
            have hψ_eq_y : ψ_aff (pt s₁ s₂) = ψ_aff y_star := by
              rw [hψ_pt s₁ s₂]
              ext
              · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
                dsimp only [s₁, s₂, δ₁, δ₂]
                ring
              · simp [hLu₁_2, hLu₂_2]
            have hpt_eq : pt s₁ s₂ = y_star := hψ_inj hp_mem hy_ball_t hψ_eq_y
            have hlin_zero : s₁ • u₁ + s₂ • u₂ = 0 := by
              calc s₁ • u₁ + s₂ • u₂ = pt s₁ s₂ - y_star := by dsimp only [pt]; abel
                _ = 0 := by rw [hpt_eq, sub_self]
            have hs₂_ne : s₂ ≠ 0 := by
              dsimp only [s₂]
              exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hη_pos))
                (div_ne_zero hδ₁ (ne_of_gt hM_pos))
            by_cases hs₁_0 : s₁ = 0
            · rw [hs₁_0, zero_smul, zero_add] at hlin_zero
              have hu₂_zero : u₂ = 0 := (smul_eq_zero.mp hlin_zero).resolve_left hs₂_ne
              exact (hNonColDist hnc_t).2.1 (sub_eq_zero.mp hu₂_zero)
            · have hv₁_eq : v₁ = (-s₂ / s₁) • u₂ + v₂ := by
                have h1 : s₁ • u₁ = (-s₂) • u₂ := by
                  calc s₁ • u₁ = (s₁ • u₁ + s₂ • u₂) - s₂ • u₂ := by abel
                    _ = 0 - s₂ • u₂ := by rw [hlin_zero]
                    _ = (-s₂) • u₂ := by simp [neg_smul]
                have h2 := congr_arg (fun z : R3 => s₁⁻¹ • z) h1
                simp only [smul_smul, inv_mul_cancel₀ hs₁_0, one_smul] at h2
                calc v₁ = u₁ + v₂ := (sub_add_cancel v₁ v₂).symm
                  _ = (s₁⁻¹ * -s₂) • u₂ + v₂ := by rw [h2]
                  _ = (-s₂ / s₁) • u₂ + v₂ := by rw [div_eq_inv_mul, mul_comm]
              apply hnc_t
              rw [collinear_iff_of_mem (show v₂ ∈ ({v₁, v₂, v₃} : Set R3) by simp)]
              refine ⟨u₂, ?_⟩
              rintro z (rfl | rfl | rfl)
              · exact ⟨-s₂ / s₁, by simpa only [vadd_eq_add] using hv₁_eq⟩
              · exact ⟨0, by simp [vadd_eq_add]⟩
              · exact ⟨-1, by simp [u₂, vadd_eq_add]⟩

  
  have hS3 : ∀ (S' : List AnnTri3) (ψ : R3 → ℝ × ℝ)
      (t₁ : AnnTri3) (a b c₁ y_star : R3) (lam r_star : ℝ),
      IsOrientedTriSurf2 S' →
      (∀ t' ∈ S', ∃ ψ_aff : R3 →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn ψ ψ_aff (annTriSet t')) →
      t₁ ∈ S' →
      (t₁ = (a, b, c₁) ∨ t₁ = (c₁, a, b) ∨ t₁ = (b, c₁, a)) →
      lam ∈ Set.Ioo (0 : ℝ) 1 →
      y_star = (1 - lam) • a + lam • b →
      0 < r_star →
      (ψ y_star).2 = 0 →
      (∀ y ∈ Metric.ball y_star r_star ∩ annSurfCarrier S', 0 ≤ (ψ y).2) →
      Set.InjOn ψ (Metric.ball y_star r_star ∩ annSurfCarrier S') →
      (a, b) ∈ annBdryEdges S' := by
    intro S' ψ t₁ a b c₁ y_star lam r_star
      hOri' hψ_aff ht₁ ht₁_cyc hlam hy_edge hr_star_pos hψ_zero hψ_nn hψ_inj
    have hab_dir : (a, b) ∈ annDirEdges S' := by
      unfold annDirEdges
      rw [List.mem_flatMap]
      refine ⟨t₁, ht₁, ?_⟩
      rcases ht₁_cyc with rfl | rfl | rfl <;> simp

    have hSet_t₁ : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) = {a, b, c₁} :=
      hCycSetEq t₁ a b c₁ ht₁_cyc
    have hnc_abc₁ : ¬ Collinear ℝ ({a, b, c₁} : Set R3) := hSet_t₁ ▸ (hOri'.2.2.1 t₁ ht₁)
    obtain ⟨hab_ne, _, hac₁_ne⟩ := hNonColDist hnc_abc₁

    unfold annBdryEdges
    rw [List.mem_filter]
    refine ⟨hab_dir, ?_⟩
    rw [@decide_eq_true_eq ((b, a) ∉ annDirEdges S') (Classical.propDecidable _)]
    intro hba_dir
    unfold annDirEdges at hba_dir
    rw [List.mem_flatMap] at hba_dir
    rcases hba_dir with ⟨t₂, ht₂, hba_t₂⟩
    obtain ⟨c₂, ht₂_cyc⟩ : ∃ c₂ : R3, t₂ = (b, a, c₂) ∨ t₂ = (c₂, b, a) ∨ t₂ = (a, c₂, b) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hba_t₂
      rcases hba_t₂ with h1 | h2 | h3
      · exact ⟨t₂.2.2, Or.inl (by cases t₂; cases h1; rfl)⟩
      · exact ⟨t₂.1, Or.inr (Or.inl (by cases t₂; cases h2; rfl))⟩
      · exact ⟨t₂.2.1, Or.inr (Or.inr (by cases t₂; cases h3; rfl))⟩

    have hSet_t₂ : ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) = {a, b, c₂} := by
      have hcyc' : t₂ = (a, c₂, b) ∨ t₂ = (b, a, c₂) ∨ t₂ = (c₂, b, a) := by
        rcases ht₂_cyc with h | h | h <;> tauto
      have h1 := hCycSetEq t₂ a c₂ b hcyc'
      rw [h1]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hnc_abc₂ : ¬ Collinear ℝ ({a, b, c₂} : Set R3) := hSet_t₂ ▸ (hOri'.2.2.1 t₂ ht₂)
    obtain ⟨_, _, hac₂_ne⟩ := hNonColDist hnc_abc₂

    
    have hc₂_ne_c₁ : c₂ ≠ c₁ := by
      rintro rfl
      have hMemLink : ∀ {t : AnnTri3} {u w : R3}, t ∈ S' → a ≠ u → a ≠ w →
          (t = (a, u, w) ∨ t = (w, a, u) ∨ t = (u, w, a)) →
          (u, w) ∈ annLinkArrows S' a := by
        intro t u w ht hau haw hcyc
        unfold annLinkArrows
        rw [List.mem_filterMap]
        refine ⟨t, ht, ?_⟩
        rcases hcyc with rfl | rfl | rfl
        · simp
        · simp [haw]
        · simp [hau, haw]
      have hArr1 : (b, c₂) ∈ annLinkArrows S' a := hMemLink ht₁ hab_ne hac₂_ne ht₁_cyc
      have hArr2 : (c₂, b) ∈ annLinkArrows S' a :=
        hMemLink ht₂ hac₂_ne hab_ne (by rcases ht₂_cyc with h | h | h <;> tauto)
      have ha_vert : a ∈ annSurfVerts S' := by
        unfold annSurfVerts
        let _ : DecidableEq R3 := Classical.decEq R3
        refine List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t₁, ht₁, ?_⟩)
        rcases ht₁_cyc with rfl | rfl | rfl <;> simp
      rcases hOri'.2.2.2.2 a ha_vert with ⟨us, hus_nodup, _, hFan⟩
      rcases hFan with ⟨hLen3, hPerm⟩ | ⟨hLen2, hPerm⟩
      · have hm1 := hPerm.mem_iff.mp hArr1
        have hm2 := hPerm.mem_iff.mp hArr2
        rw [List.mem_map] at hm1 hm2
        rcases hm1 with ⟨i, _, hi_eq⟩
        rcases hm2 with ⟨j, _, hj_eq⟩
        rcases Prod.mk.inj hi_eq with ⟨hib, hic⟩
        rcases Prod.mk.inj hj_eq with ⟨hjc, hjb⟩
        have hji : j.val = (i.val + 1) % us.length :=
          (hus_nodup.getElem_inj_iff).mp (hjc.trans hic.symm)
        have hij : (j.val + 1) % us.length = i.val :=
          (hus_nodup.getElem_inj_iff).mp (hjb.trans hib.symm)
        have hi_lt : i.val < us.length := i.isLt
        have hj_lt : j.val < us.length := j.isLt
        by_cases hi1 : i.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hi1] at hji
          by_cases hj1 : j.val + 1 < us.length
          · rw [Nat.mod_eq_of_lt hj1] at hij
            omega
          · have hj_end : j.val + 1 = us.length := by omega
            rw [hj_end, Nat.mod_self] at hij
            omega
        · have hi_end : i.val + 1 = us.length := by omega
          rw [hi_end, Nat.mod_self] at hji
          have hj1 : j.val + 1 < us.length := by omega
          rw [Nat.mod_eq_of_lt hj1] at hij
          omega
      · have hm1 := hPerm.mem_iff.mp hArr1
        have hm2 := hPerm.mem_iff.mp hArr2
        rw [List.mem_map] at hm1 hm2
        rcases hm1 with ⟨i, _, hi_eq⟩
        rcases hm2 with ⟨j, _, hj_eq⟩
        rcases Prod.mk.inj hi_eq with ⟨hib, hic⟩
        rcases Prod.mk.inj hj_eq with ⟨hjc, hjb⟩
        have hji : j.val = i.val + 1 :=
          (hus_nodup.getElem_inj_iff).mp (hjc.trans hic.symm)
        have hij : j.val + 1 = i.val :=
          (hus_nodup.getElem_inj_iff).mp (hjb.trans hib.symm)
        omega

    have hInter_seg : annTriSet t₁ ∩ annTriSet t₂ = segment ℝ a b := by
      rw [hOri'.2.2.2.1 t₁ ht₁ t₂ ht₂, hSet_t₁, hSet_t₂]
      have hVertInter : ({a, b, c₁} : Set R3) ∩ {a, b, c₂} = {a, b} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, h2⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · rcases h2 with hza | hzb | hzc
            · exact Or.inl hza
            · exact Or.inr hzb
            · exact False.elim (hc₂_ne_c₁ hzc.symm)
        · rintro (rfl | rfl) <;> simp
      rw [hVertInter, convexHull_pair]

    let D_ba : ℝ := ‖b - a‖ + 1
    have hlam_pos : 0 < lam := hlam.1
    have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam.2
    have hba_den_pos : 0 < D_ba := by positivity
    let δ_lam : ℝ := (1 / 2 : ℝ) * min ((1 / 2 : ℝ) * min lam (1 - lam)) ((r_star / D_ba) / 4)
    have hδ_lam_pos : 0 < δ_lam := by positivity
    have hδ_lam_le_lam : δ_lam ≤ lam / 4 := by
      dsimp only [δ_lam]
      have h1 := min_le_left ((1 / 2 : ℝ) * min lam (1 - lam)) ((r_star / D_ba) / 4)
      have h2 := min_le_left lam (1 - lam)
      linarith
    have hδ_lam_le_1lam : δ_lam ≤ (1 - lam) / 4 := by
      dsimp only [δ_lam]
      have h1 := min_le_left ((1 / 2 : ℝ) * min lam (1 - lam)) ((r_star / D_ba) / 4)
      have h2 := min_le_right lam (1 - lam)
      linarith
    have hδ_lam_le_r : δ_lam ≤ (r_star / D_ba) / 8 := by
      dsimp only [δ_lam]
      have h1 := min_le_right ((1 / 2 : ℝ) * min lam (1 - lam)) ((r_star / D_ba) / 4)
      linarith

    let a' : R3 := y_star - δ_lam • (b - a)
    let b' : R3 := y_star + δ_lam • (b - a)
    have hba'_diff : b' - a' = (2 * δ_lam) • (b - a) := by
      dsimp only [a', b']
      rw [two_mul, add_smul]
      abel

    have hSeg_τ : ∀ τ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        y_star + τ • (b' - a') ∈ segment ℝ a b := by
      intro τ hτ
      rw [segment_eq_image]
      have hτ_lo : -δ_lam ≤ 2 * τ * δ_lam := by nlinarith [hτ.1]
      have hτ_hi : 2 * τ * δ_lam ≤ δ_lam := by nlinarith [hτ.2]
      refine ⟨lam + 2 * τ * δ_lam, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp only
      have hτ_mul : τ * (2 * δ_lam) = 2 * τ * δ_lam := by ring
      rw [hy_edge, hba'_diff, smul_smul, hτ_mul]
      simp only [sub_smul, add_smul, smul_sub, one_smul]
      abel

    have hSub_ab_t₁ : segment ℝ a b ⊆ annTriSet t₁ := hInter_seg ▸ Set.inter_subset_left
    have hSub_ab_t₂ : segment ℝ a b ⊆ annTriSet t₂ := hInter_seg ▸ Set.inter_subset_right

    have hy_seg : y_star ∈ segment ℝ a b := by
      simpa using hSeg_τ 0 ⟨by norm_num, by norm_num⟩
    have ha'_seg : a' ∈ segment ℝ a b := by
      have h := hSeg_τ (-(1 / 2 : ℝ)) ⟨le_rfl, by norm_num⟩
      have hEq : y_star + (-(1 / 2 : ℝ)) • (b' - a') = a' := by
        dsimp only [a']
        rw [hba'_diff, smul_smul]
        have hm : -(1 / 2 : ℝ) * (2 * δ_lam) = -δ_lam := by ring
        rw [hm, neg_smul, ← sub_eq_add_neg]
      rwa [hEq] at h
    have hb'_seg : b' ∈ segment ℝ a b := by
      have h := hSeg_τ (1 / 2 : ℝ) ⟨by norm_num, le_rfl⟩
      have hEq : y_star + (1 / 2 : ℝ) • (b' - a') = b' := by
        dsimp only [b']
        rw [hba'_diff, smul_smul]
        have hm : (1 / 2 : ℝ) * (2 * δ_lam) = δ_lam := by ring
        rw [hm]
      rwa [hEq] at h

    have hba'_norm : ‖b' - a'‖ < r_star / 2 := by
      rw [hba'_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1 : (2 * δ_lam) * D_ba ≤ r_star / 4 := by
        have hm := mul_le_mul_of_nonneg_right hδ_lam_le_r (le_of_lt hba_den_pos)
        have hd : (r_star / D_ba) / 8 * D_ba = r_star / 8 := by
          field_simp [ne_of_gt hba_den_pos]
        linarith
      dsimp only [D_ba] at h1
      nlinarith [norm_nonneg (b - a)]

    have ha'_ball : a' ∈ Metric.ball y_star r_star := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hd : a' - y_star = -(δ_lam • (b - a)) := by dsimp only [a']; abel
      have hba_n : ‖b' - a'‖ = 2 * (δ_lam * ‖b - a‖) := by
        rw [hba'_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc]
      rw [hd, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_lam_pos]
      linarith
    have hb'_ball : b' ∈ Metric.ball y_star r_star := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hd : b' - y_star = δ_lam • (b - a) := by dsimp only [b']; abel
      have hba_n : ‖b' - a'‖ = 2 * (δ_lam * ‖b - a‖) := by
        rw [hba'_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc]
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_lam_pos]
      linarith

    obtain ⟨ψ₁, hψ₁_eq⟩ := hψ_aff t₁ ht₁
    have ha'_2 : (ψ a').2 = 0 ∧ (ψ b').2 = 0 := by
      have hnn_a : 0 ≤ (ψ a').2 := hψ_nn a' ⟨ha'_ball, ⟨t₁, ht₁, hSub_ab_t₁ ha'_seg⟩⟩
      have hnn_b : 0 ≤ (ψ b').2 := hψ_nn b' ⟨hb'_ball, ⟨t₁, ht₁, hSub_ab_t₁ hb'_seg⟩⟩
      have hsum : (ψ a').2 + (ψ b').2 = 2 * (ψ y_star).2 := by
        rw [hψ₁_eq (hSub_ab_t₁ ha'_seg), hψ₁_eq (hSub_ab_t₁ hb'_seg), hψ₁_eq (hSub_ab_t₁ hy_seg)]
        have ha_eq : a' = y_star + (-(δ_lam • (b - a))) := by dsimp only [a']; abel
        have hb_eq : b' = y_star + δ_lam • (b - a) := rfl
        rw [ha_eq, hb_eq, hAffAdd, hAffAdd, LinearMap.map_neg]
        simp only [Prod.snd_add, Prod.snd_neg]
        ring
      rw [hψ_zero] at hsum
      exact ⟨by linarith, by linarith⟩

    let Δ_u : ℝ := (ψ b').1 - (ψ a').1
    have hΔ_u_ne : Δ_u ≠ 0 := by
      intro h0
      have hψ_ab_eq : ψ b' = ψ a' := by
        ext
        · dsimp only [Δ_u] at h0; linarith
        · rw [ha'_2.2, ha'_2.1]
      have hb'_eq_a' : b' = a' :=
        hψ_inj ⟨hb'_ball, ⟨t₁, ht₁, hSub_ab_t₁ hb'_seg⟩⟩
               ⟨ha'_ball, ⟨t₁, ht₁, hSub_ab_t₁ ha'_seg⟩⟩ hψ_ab_eq
      have hdiff0 : (2 * δ_lam) • (b - a) = 0 := by
        rw [← hba'_diff, hb'_eq_a', sub_self]
      have hba0 : b - a = 0 :=
        (smul_eq_zero.mp hdiff0).resolve_left (ne_of_gt (by positivity))
      exact hab_ne (sub_eq_zero.mp hba0).symm

    let u_base : ℝ := (ψ y_star).1
    have hψ_ystar_pair : ψ y_star = (u_base, 0) := Prod.ext rfl hψ_zero

    
    have hWing : ∀ (t_k : AnnTri3) (c_k : R3),
        t_k ∈ S' →
        c_k ∈ annTriSet t_k →
        ¬ Collinear ℝ ({a, b, c_k} : Set R3) →
        segment ℝ a b ⊆ annTriSet t_k →
        ∃ δ_k : ℝ, 0 < δ_k ∧
          ∀ d ∈ Set.Ioo (0 : ℝ) δ_k,
            ∃ p_k ∈ Metric.ball y_star r_star ∩ annTriSet t_k,
              p_k ∉ segment ℝ a b ∧ ψ p_k = (u_base, d) := by
      intro t_k c_k ht_k hc_k hnc_k hsub_k
      obtain ⟨ψ_k, hψ_k⟩ := hψ_aff t_k ht_k
      let D_ck : ℝ := ‖c_k - y_star‖ + 1
      have hck_den_pos : 0 < D_ck := by positivity
      let ε_k : ℝ := min (1 / 4 : ℝ) ((r_star / D_ck) / 4)
      have hε_k_pos : 0 < ε_k := by positivity
      have hε_k_le14 : ε_k ≤ 1 / 4 := min_le_left _ _
      have hε_k_ler : ε_k ≤ (r_star / D_ck) / 4 := min_le_right _ _

      let P_k : ℝ → ℝ → R3 := fun τ γ_p => (1 - γ_p) • (y_star + τ • (b' - a')) + γ_p • c_k
      have hPk_mem : ∀ τ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ γ_p ∈ Set.Icc (0 : ℝ) ε_k,
          P_k τ γ_p ∈ Metric.ball y_star r_star ∩ annTriSet t_k := by
        intro τ hτ γ_p hγ
        have hγ_le14 : γ_p ≤ 1 / 4 := le_trans hγ.2 hε_k_le14
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : P_k τ γ_p - y_star =
              (τ * (1 - γ_p)) • (b' - a') + γ_p • (c_k - y_star) := by
            dsimp only [P_k]
            rw [mul_comm τ (1 - γ_p)]
            simp only [sub_smul, smul_add, smul_sub, mul_smul, one_smul]
            abel
          rw [hdiff]
          have htri : ‖(τ * (1 - γ_p)) • (b' - a') + γ_p • (c_k - y_star)‖ ≤
              |τ * (1 - γ_p)| * ‖b' - a'‖ + γ_p * ‖c_k - y_star‖ := by
            calc ‖(τ * (1 - γ_p)) • (b' - a') + γ_p • (c_k - y_star)‖
                ≤ ‖(τ * (1 - γ_p)) • (b' - a')‖ + ‖γ_p • (c_k - y_star)‖ := norm_add_le _ _
              _ = |τ * (1 - γ_p)| * ‖b' - a'‖ + γ_p * ‖c_k - y_star‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                    abs_of_nonneg hγ.1]
          have hτ_abs : |τ| ≤ 1 / 2 := abs_le.mpr hτ
          have h1γ_nn : 0 ≤ 1 - γ_p := by linarith
          have hτ1γ_le : |τ * (1 - γ_p)| ≤ 1 / 2 := by
            rw [abs_mul, abs_of_nonneg h1γ_nn]
            nlinarith [hγ.1]
          have hterm1 : |τ * (1 - γ_p)| * ‖b' - a'‖ ≤ r_star / 4 := by
            nlinarith [norm_nonneg (b' - a')]
          have hterm2 : γ_p * D_ck ≤ r_star / 4 := by
            have hγ_ler : γ_p ≤ (r_star / D_ck) / 4 := le_trans hγ.2 hε_k_ler
            have hm := mul_le_mul_of_nonneg_right hγ_ler (le_of_lt hck_den_pos)
            have hd : (r_star / D_ck) / 4 * D_ck = r_star / 4 := by
              field_simp [ne_of_gt hck_den_pos]
            linarith
          dsimp only [D_ck] at hterm2
          nlinarith [norm_nonneg (c_k - y_star)]
        · exact (convex_convexHull ℝ _) (hsub_k (hSeg_τ τ hτ)) hc_k
            (by linarith) hγ.1 (by ring)

      have hL_ba : ψ_k.linear (b' - a') = (Δ_u, 0) := by
        rw [← hAffSub ψ_k a' b', ← hψ_k (hsub_k hb'_seg), ← hψ_k (hsub_k ha'_seg)]
        ext <;> simp [Δ_u, ha'_2.1, ha'_2.2]

      let w_k : ℝ := (ψ_k.linear (c_k - y_star)).1
      let h_k : ℝ := (ψ_k.linear (c_k - y_star)).2
      have hL_ck : ψ_k.linear (c_k - y_star) = (w_k, h_k) := rfl

      have hψ_Pk : ∀ τ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ γ_p ∈ Set.Icc (0 : ℝ) ε_k,
          ψ (P_k τ γ_p) = (u_base + τ * (1 - γ_p) * Δ_u + γ_p * w_k, γ_p * h_k) := by
        intro τ hτ γ_p hγ
        have hm := hPk_mem τ hτ γ_p hγ
        have hP_eq : P_k τ γ_p =
            y_star + ((τ * (1 - γ_p)) • (b' - a') + γ_p • (c_k - y_star)) := by
          dsimp only [P_k]
          rw [mul_comm τ (1 - γ_p)]
          simp only [sub_smul, smul_add, smul_sub, mul_smul, one_smul]
          abel
        rw [hψ_k hm.2, hP_eq, hAffAdd, ← hψ_k (hsub_k hy_seg), hψ_ystar_pair,
          LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul, hL_ba, hL_ck]
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          ring

      have hΔ_abs_pos : 0 < |Δ_u| := abs_pos.mpr hΔ_u_ne
      let D_wk : ℝ := |w_k| + 1
      have hwk_den_pos : 0 < D_wk := by positivity

      have hTauBound : ∀ {γ_p : ℝ}, 0 ≤ γ_p → γ_p ≤ 1 / 4 →
          γ_p ≤ (|Δ_u| / D_wk) / 4 →
          -(γ_p * w_k) / ((1 - γ_p) * Δ_u) ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
        intro γ_p hγ_nn hγ_14 hγ_bd
        rw [Set.mem_Icc, ← abs_le]
        have h1γ_pos : 0 < 1 - γ_p := by linarith
        have hnum_le : γ_p * |w_k| ≤ |Δ_u| / 4 := by
          have h1 : γ_p * D_wk ≤ |Δ_u| / 4 := by
            have hm := mul_le_mul_of_nonneg_right hγ_bd (le_of_lt hwk_den_pos)
            have hd : (|Δ_u| / D_wk) / 4 * D_wk = |Δ_u| / 4 := by
              field_simp [ne_of_gt hwk_den_pos]
            linarith
          dsimp only [D_wk] at h1
          nlinarith [abs_nonneg w_k]
        have hden_ge : (3 / 4 : ℝ) * |Δ_u| ≤ (1 - γ_p) * |Δ_u| :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hΔ_abs_pos)
        rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg hγ_nn, abs_of_pos h1γ_pos,
          div_le_iff₀ (mul_pos h1γ_pos hΔ_abs_pos)]
        linarith

      have hh_k_nn : 0 ≤ h_k := by
        have hm := hPk_mem 0 ⟨by norm_num, by norm_num⟩ ε_k ⟨le_of_lt hε_k_pos, le_rfl⟩
        have hnn := hψ_nn (P_k 0 ε_k) ⟨hm.1, ⟨t_k, ht_k, hm.2⟩⟩
        rw [hψ_Pk 0 ⟨by norm_num, by norm_num⟩ ε_k ⟨le_of_lt hε_k_pos, le_rfl⟩] at hnn
        dsimp only at hnn
        nlinarith

      have hh_k_pos : 0 < h_k := by
        rcases lt_or_eq_of_le hh_k_nn with hpos | hzero
        · exact hpos
        · exfalso
          let γ₀ : ℝ := min ε_k ((|Δ_u| / D_wk) / 4)
          have hγ₀_pos : 0 < γ₀ := by positivity
          have hγ₀_le_ε : γ₀ ≤ ε_k := min_le_left _ _
          have hγ₀_le_14 : γ₀ ≤ 1 / 4 := le_trans hγ₀_le_ε hε_k_le14
          have hγ₀_bd : γ₀ ≤ (|Δ_u| / D_wk) / 4 := min_le_right _ _
          let τ₀ : ℝ := -(γ₀ * w_k) / ((1 - γ₀) * Δ_u)
          have hτ₀_icc : τ₀ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
            hTauBound (le_of_lt hγ₀_pos) hγ₀_le_14 hγ₀_bd
          have hm₀ := hPk_mem τ₀ hτ₀_icc γ₀ ⟨le_of_lt hγ₀_pos, hγ₀_le_ε⟩
          have h1γ₀_ne : 1 - γ₀ ≠ 0 := by linarith
          have hψ_eq0 : ψ (P_k τ₀ γ₀) = ψ y_star := by
            rw [hψ_Pk τ₀ hτ₀_icc γ₀ ⟨le_of_lt hγ₀_pos, hγ₀_le_ε⟩, hψ_ystar_pair, ← hzero]
            ext
            · dsimp only [τ₀]
              field_simp [h1γ₀_ne, hΔ_u_ne]
              ring
            · simp
          have hP_eq_y : P_k τ₀ γ₀ = y_star :=
            hψ_inj ⟨hm₀.1, ⟨t_k, ht_k, hm₀.2⟩⟩
                   ⟨Metric.mem_ball_self hr_star_pos, ⟨t₁, ht₁, hSub_ab_t₁ hy_seg⟩⟩ hψ_eq0
          have hP_in_seg : P_k τ₀ γ₀ ∈ segment ℝ a b := by
            rw [hP_eq_y]
            exact hy_seg
          exact hOffSeg hnc_k (hSeg_τ τ₀ hτ₀_icc) ⟨hγ₀_pos, by linarith⟩ hP_in_seg

      let δ_k : ℝ := min (ε_k * h_k) (((|Δ_u| / D_wk) / 4) * h_k)
      refine ⟨δ_k, by positivity, ?_⟩
      intro d hd
      let γ_d : ℝ := d / h_k
      have hγ_d_pos : 0 < γ_d := div_pos hd.1 hh_k_pos
      have hγ_d_le_ε : γ_d ≤ ε_k := by
        dsimp only [γ_d]
        rw [div_le_iff₀ hh_k_pos]
        exact le_trans (le_of_lt hd.2) (min_le_left _ _)
      have hγ_d_le_14 : γ_d ≤ 1 / 4 := le_trans hγ_d_le_ε hε_k_le14
      have hγ_d_bd : γ_d ≤ (|Δ_u| / D_wk) / 4 := by
        dsimp only [γ_d]
        rw [div_le_iff₀ hh_k_pos]
        exact le_trans (le_of_lt hd.2) (min_le_right _ _)
      let τ_d : ℝ := -(γ_d * w_k) / ((1 - γ_d) * Δ_u)
      have hτ_d_icc : τ_d ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
        hTauBound (le_of_lt hγ_d_pos) hγ_d_le_14 hγ_d_bd
      have hm_d := hPk_mem τ_d hτ_d_icc γ_d ⟨le_of_lt hγ_d_pos, hγ_d_le_ε⟩
      have h1γ_d_ne : 1 - γ_d ≠ 0 := by linarith
      refine ⟨P_k τ_d γ_d, hm_d,
        hOffSeg hnc_k (hSeg_τ τ_d hτ_d_icc) ⟨hγ_d_pos, by linarith⟩, ?_⟩
      rw [hψ_Pk τ_d hτ_d_icc γ_d ⟨le_of_lt hγ_d_pos, hγ_d_le_ε⟩]
      ext
      · dsimp only [τ_d]
        field_simp [h1γ_d_ne, hΔ_u_ne]
        ring
      · dsimp only [γ_d]
        exact div_mul_cancel₀ d (ne_of_gt hh_k_pos)

    have hc₁_mem : c₁ ∈ annTriSet t₁ :=
      subset_convexHull ℝ _ (by rw [hSet_t₁]; simp)
    have hc₂_mem : c₂ ∈ annTriSet t₂ :=
      subset_convexHull ℝ _ (by rw [hSet_t₂]; simp)

    obtain ⟨δ_w1, hδ_w1_pos, hRay1⟩ := hWing t₁ c₁ ht₁ hc₁_mem hnc_abc₁ hSub_ab_t₁
    obtain ⟨δ_w2, hδ_w2_pos, hRay2⟩ := hWing t₂ c₂ ht₂ hc₂_mem hnc_abc₂ hSub_ab_t₂

    let d_coll : ℝ := (1 / 2 : ℝ) * min δ_w1 δ_w2
    have hd_coll_pos : 0 < d_coll := by positivity
    have hd_lt1 : d_coll < δ_w1 := by
      dsimp only [d_coll]; linarith [min_le_left δ_w1 δ_w2]
    have hd_lt2 : d_coll < δ_w2 := by
      dsimp only [d_coll]; linarith [min_le_right δ_w1 δ_w2]

    obtain ⟨p₁, hp₁_mem, hp₁_off, hp₁_ψ⟩ := hRay1 d_coll ⟨hd_coll_pos, hd_lt1⟩
    obtain ⟨p₂, hp₂_mem, _, hp₂_ψ⟩ := hRay2 d_coll ⟨hd_coll_pos, hd_lt2⟩

    have hp_eq : p₁ = p₂ :=
      hψ_inj ⟨hp₁_mem.1, ⟨t₁, ht₁, hp₁_mem.2⟩⟩
             ⟨hp₂_mem.1, ⟨t₂, ht₂, hp₂_mem.2⟩⟩
             (hp₁_ψ.trans hp₂_ψ.symm)
    have hp₁_in_seg : p₁ ∈ segment ℝ a b := by
      rw [← hInter_seg]
      exact ⟨hp₁_mem.2, hp_eq ▸ hp₂_mem.2⟩
    exact hp₁_off hp₁_in_seg

  
  have hClosedSegList : ∀ L : List (R3 × R3),
      IsClosed {y : R3 | ∃ e ∈ L, y ∈ segment ℝ e.1 e.2} := by
    intro L
    induction L with
    | nil =>
        have hEmpty : {y : R3 | ∃ e ∈ ([] : List (R3 × R3)), y ∈ segment ℝ e.1 e.2} = ∅ := by
          ext y; simp
        rw [hEmpty]
        exact isClosed_empty
    | cons e es ih =>
        have hSegClosed : IsClosed (segment ℝ e.1 e.2) := by
          rw [← convexHull_pair]
          exact (Set.Finite.isCompact_convexHull ℝ
            ((Set.finite_singleton e.2).insert e.1)).isClosed
        have hUnion : {y : R3 | ∃ e' ∈ e :: es, y ∈ segment ℝ e'.1 e'.2} =
            segment ℝ e.1 e.2 ∪ {y : R3 | ∃ e' ∈ es, y ∈ segment ℝ e'.1 e'.2} := by
          ext y
          simp only [List.mem_cons, exists_eq_or_imp, Set.mem_ofPred_eq, Set.mem_union]
        rw [hUnion]
        exact hSegClosed.union ih

  
  intro hCutPlanes h_tilde Φ_step W_core p r₀ ℓ_b ℓ₂ cells_core S_surf
    hCont_ht hInj_ht hCont_Φ hr₀_pos hℓb_pos hℓb_lt_ℓ2
    hPart_core hAff_core hOri_surf hSub_W hCol_fwd hCol_bwd
  have hℓ₂_pos : 0 < ℓ₂ := lt_trans hℓb_pos hℓb_lt_ℓ2

  
  let planes : List (R3 × ℝ) := cells_core.flatMap id
  let S' : List AnnTri3 := cutSurfByPlanes planes S_surf
  obtain ⟨_, hOri', hCar', hBdry', _, _, hSign'⟩ := hCutPlanes planes S_surf hOri_surf

  have hAff' : ∀ t' ∈ S', ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_step B (annTriSet t') := by
    intro t' ht'
    rcases t' with ⟨a, b, c⟩
    let c_t : R3 := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
    have hc_tri : c_t ∈ annTriSet (a, b, c) :=
      (hTriBary a b c c_t).mpr ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num,
        by norm_num, rfl⟩
    have hc_car : c_t ∈ annSurfCarrier S_surf := by
      rw [← hCar']
      exact ⟨(a, b, c), ht', hc_tri⟩
    have hc_W : c_t ∈ W_core := hSub_W hc_car
    rw [hPart_core.2.2] at hc_W
    rcases hc_W with ⟨H, hH, hc_H⟩
    have hConv_H : Convex ℝ (polyCellSet H) := by
      intro y₁ hy₁ y₂ hy₂ α β hα hβ hαβ q hq
      have h1 : inner ℝ q.1 y₁ ≤ q.2 := hy₁ q hq
      have h2 : inner ℝ q.1 y₂ ≤ q.2 := hy₂ q hq
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc α * inner ℝ q.1 y₁ + β * inner ℝ q.1 y₂
          ≤ α * q.2 + β * q.2 :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hα) (mul_le_mul_of_nonneg_left h2 hβ)
        _ = (α + β) * q.2 := by ring
        _ = q.2 := by rw [hαβ, one_mul]
    have hVerts_H : ({a, b, c} : Set R3) ⊆ polyCellSet H := by
      intro v hv q hq
      have hq_planes : q ∈ planes := List.mem_flatMap.mpr ⟨H, hH, hq⟩
      have ha_tri : a ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hb_tri : b ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
      have hc_tri' : c ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
      rcases hSign' (a, b, c) ht' q hq_planes with hle | hge
      · exact hle v (subset_convexHull ℝ _ hv)
      · have hga : q.2 ≤ inner ℝ q.1 a := hge a ha_tri
        have hgb : q.2 ≤ inner ℝ q.1 b := hge b hb_tri
        have hgc : q.2 ≤ inner ℝ q.1 c := hge c hc_tri'
        have hct : inner ℝ q.1 c_t ≤ q.2 := hc_H q hq
        dsimp only [c_t] at hct
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right] at hct
        rcases hv with rfl | rfl | rfl <;> linarith
    have hSub_H : annTriSet (a, b, c) ⊆ polyCellSet H := convexHull_min hVerts_H hConv_H
    obtain ⟨B, hB⟩ := hAff_core H hH
    exact ⟨B, hB.mono hSub_H⟩

  have hClosedBdry : IsClosed (annBdryCarrier S') := hClosedSegList (annBdryEdges S')

  intro x hx0 hxm
  rw [← hBdry', ← hClosedBdry.closure_eq, Metric.mem_closure_iff]
  intro ε hε

  
  let V_bad : Set R3 := {v : R3 | v ∈ annSurfVerts S'}
  have hFin_bad : V_bad.Finite := List.finite_toSet (annSurfVerts S')

  obtain ⟨σ₀, hσ₀_sgn, hx0_eq⟩ : ∃ σ₀ : ℝ, (σ₀ = 1 ∨ σ₀ = -1) ∧ x 0 = σ₀ * ℓ₂ := by
    rcases (abs_eq (le_of_lt hℓ₂_pos)).mp hx0 with hpos | hneg
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  have hσ₀_sq : σ₀ * σ₀ = 1 := by rcases hσ₀_sgn with rfl | rfl <;> norm_num
  have hσ₀_abs : |σ₀| = 1 := by rcases hσ₀_sgn with rfl | rfl <;> norm_num

  obtain ⟨b_side, τ_side, u₀, hτ_sgn, hu₀_abs, hx1_eq, hx2_eq⟩ :
      ∃ (b_side : Bool) (τ_side u₀ : ℝ),
        (τ_side = 1 ∨ τ_side = -1) ∧ |u₀| ≤ r₀ ∧
        x 1 = (if b_side then p.1 + τ_side * r₀ else p.1 + u₀) ∧
        x 2 = (if b_side then p.2 + u₀ else p.2 + τ_side * r₀) := by
    rcases le_total (|x 1 - p.1|) (|x 2 - p.2|) with hle | hle
    · have h2 : |x 2 - p.2| = r₀ := by rwa [max_eq_right hle] at hxm
      have h1 : |x 1 - p.1| ≤ r₀ := by linarith
      rcases (abs_eq (le_of_lt hr₀_pos)).mp h2 with hp2 | hn2
      · exact ⟨false, 1, x 1 - p.1, Or.inl rfl, h1, by simp, by simp; linarith⟩
      · exact ⟨false, -1, x 1 - p.1, Or.inr rfl, h1, by simp, by simp; linarith⟩
    · have h1 : |x 1 - p.1| = r₀ := by rwa [max_eq_left hle] at hxm
      have h2 : |x 2 - p.2| ≤ r₀ := by linarith
      rcases (abs_eq (le_of_lt hr₀_pos)).mp h1 with hp1 | hn1
      · exact ⟨true, 1, x 2 - p.2, Or.inl rfl, h2, by simp; linarith, by simp⟩
      · exact ⟨true, -1, x 2 - p.2, Or.inr rfl, h2, by simp; linarith, by simp⟩
  have hτ_sq : τ_side * τ_side = 1 := by rcases hτ_sgn with rfl | rfl <;> norm_num
  have hτ_abs : |τ_side| = 1 := by rcases hτ_sgn with rfl | rfl <;> norm_num

  let γ : ℝ → R3 := fun u =>
    if b_side then
      BraidClosure.mkR3 (σ₀ * ℓ₂) (p.1 + τ_side * r₀) (p.2 + u)
    else
      BraidClosure.mkR3 (σ₀ * ℓ₂) (p.1 + u) (p.2 + τ_side * r₀)

  have hγ_u0 : γ u₀ = x := by
    ext i
    fin_cases i
    · cases b_side <;> simpa [γ, BraidClosure.mkR3] using hx0_eq.symm
    · cases b_side <;> simpa [γ, BraidClosure.mkR3] using hx1_eq.symm
    · cases b_side <;> simpa [γ, BraidClosure.mkR3] using hx2_eq.symm

  have hCont_γ : Continuous γ := by
    cases b_side
    · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const
      · exact continuous_const.add continuous_id
      · exact continuous_const
    · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const.add continuous_id

  have hInj_γ : Function.Injective γ := by
    intro u₁ u₂ hEq
    cases b_side
    · have h1 := congr_arg (fun z : R3 => z 1) hEq
      dsimp [γ, BraidClosure.mkR3] at h1
      linarith
    · have h2 := congr_arg (fun z : R3 => z 2) hEq
      dsimp [γ, BraidClosure.mkR3] at h2
      linarith

  have hγ_rim : ∀ u ∈ Set.Icc (-r₀) r₀,
      |γ u 0| = ℓ₂ ∧ max (|γ u 1 - p.1|) (|γ u 2 - p.2|) = r₀ := by
    intro u hu
    have hu_abs : |u| ≤ r₀ := abs_le.mpr hu
    have h0 : |γ u 0| = ℓ₂ := by
      have hc0 : γ u 0 = σ₀ * ℓ₂ := by cases b_side <;> rfl
      rw [hc0, abs_mul, hσ₀_abs, one_mul, abs_of_pos hℓ₂_pos]
    refine ⟨h0, ?_⟩
    cases b_side
    · have hc1 : γ u 1 = p.1 + u := rfl
      have hc2 : γ u 2 = p.2 + τ_side * r₀ := rfl
      rw [hc1, hc2, add_sub_cancel_left, add_sub_cancel_left, abs_mul, hτ_abs, one_mul,
        abs_of_pos hr₀_pos, max_eq_right hu_abs]
    · have hc1 : γ u 1 = p.1 + τ_side * r₀ := rfl
      have hc2 : γ u 2 = p.2 + u := rfl
      rw [hc1, hc2, add_sub_cancel_left, add_sub_cancel_left, abs_mul, hτ_abs, one_mul,
        abs_of_pos hr₀_pos, max_eq_left hu_abs]

  obtain ⟨δ, hδ_pos, hδ_close⟩ :=
    Metric.continuousAt_iff.mp (hCont_ht.comp hCont_γ).continuousAt ε hε

  let a_u : ℝ := max (-r₀) (u₀ - δ / 2)
  let b_u : ℝ := min r₀ (u₀ + δ / 2)
  rcases abs_le.mp hu₀_abs with ⟨hu₀_lo, hu₀_hi⟩
  have ha_lt_b : a_u < b_u := by
    dsimp only [a_u, b_u]
    refine max_lt ?_ ?_
    · exact lt_min (by linarith) (by linarith)
    · exact lt_min (by linarith) (by linarith)

  let B_u : Set ℝ := (h_tilde ∘ γ) ⁻¹' V_bad
  have hFin_Bu : B_u.Finite := hFin_bad.preimage (hInj_ht.comp hInj_γ).injOn
  obtain ⟨u_star, hu_ioo, hu_not_bad⟩ :=
    ((Set.Ioo_infinite ha_lt_b).sdiff hFin_Bu).nonempty

  have hu_star_gt : -r₀ < u_star := lt_of_le_of_lt (le_max_left _ _) hu_ioo.1
  have hu_star_lt : u_star < r₀ := lt_of_lt_of_le hu_ioo.2 (min_le_left _ _)
  have hu_star_abs : |u_star| < r₀ := abs_lt.mpr ⟨hu_star_gt, hu_star_lt⟩
  have hu_star_icc : u_star ∈ Set.Icc (-r₀) r₀ := ⟨le_of_lt hu_star_gt, le_of_lt hu_star_lt⟩
  have hu_star_dist : dist u_star u₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    have hlo : u₀ - δ / 2 < u_star := lt_of_le_of_lt (le_max_right _ _) hu_ioo.1
    have hhi : u_star < u₀ + δ / 2 := lt_of_lt_of_le hu_ioo.2 (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩

  let y_star : R3 := h_tilde (γ u_star)
  have hy_dist : dist (h_tilde x) y_star < ε := by
    rw [dist_comm, ← hγ_u0]
    exact hδ_close hu_star_dist
  have hy_not_bad : y_star ∉ V_bad := hu_not_bad
  obtain ⟨hγ_star_0, hγ_star_m⟩ := hγ_rim u_star hu_star_icc
  obtain ⟨hy_car_surf, hΦ_ystar⟩ := hCol_bwd (γ u_star) hγ_star_0 hγ_star_m
  have hy_car : y_star ∈ annSurfCarrier S' := by rwa [hCar']

  let j_fix : Fin 3 := if b_side then 1 else 2
  let j_tan : Fin 3 := if b_side then 2 else 1
  let p_fix : ℝ := if b_side then p.1 else p.2
  let p_tan : ℝ := if b_side then p.2 else p.1

  have hΦ_ystar_0 : σ₀ * Φ_step y_star 0 = ℓ₂ := by
    have hc : Φ_step y_star 0 = σ₀ * ℓ₂ := by
      rw [hΦ_ystar]
      cases b_side <;> rfl
    rw [hc, ← mul_assoc, hσ₀_sq, one_mul]

  have hΦ_ystar_fix : τ_side * (Φ_step y_star j_fix - p_fix) = r₀ := by
    have hc : Φ_step y_star j_fix = p_fix + τ_side * r₀ := by
      rw [hΦ_ystar]
      cases b_side <;> rfl
    rw [hc, add_sub_cancel_left, ← mul_assoc, hτ_sq, one_mul]

  have hΦ_ystar_tan : |Φ_step y_star j_tan - p_tan| < r₀ := by
    have hc : Φ_step y_star j_tan = p_tan + u_star := by
      rw [hΦ_ystar]
      cases b_side <;> rfl
    rwa [hc, add_sub_cancel_left]

  let U_star : Set R3 :=
    {z : R3 | ℓ_b < σ₀ * Φ_step z 0} ∩
    ({z : R3 | 0 < τ_side * (Φ_step z j_fix - p_fix)} ∩
     {z : R3 | |Φ_step z j_tan - p_tan| < r₀})

  have hOpen_U : IsOpen U_star :=
    (isOpen_lt continuous_const (continuous_const.mul (hCont_Φ 0))).inter
      ((isOpen_lt continuous_const
          (continuous_const.mul ((hCont_Φ j_fix).sub continuous_const))).inter
        (isOpen_lt ((hCont_Φ j_tan).sub continuous_const).abs continuous_const))

  have hy_in_U : y_star ∈ U_star :=
    ⟨show ℓ_b < σ₀ * Φ_step y_star 0 by rw [hΦ_ystar_0]; exact hℓb_lt_ℓ2,
     ⟨show 0 < τ_side * (Φ_step y_star j_fix - p_fix) by rw [hΦ_ystar_fix]; exact hr₀_pos,
      hΦ_ystar_tan⟩⟩

  obtain ⟨r_star, hr_star_pos, hBall_sub_U⟩ := Metric.isOpen_iff.mp hOpen_U y_star hy_in_U

  let ψ : R3 → ℝ × ℝ := fun y => (Φ_step y j_tan, ℓ₂ - σ₀ * Φ_step y 0)

  have hψ_aff : ∀ t' ∈ S', ∃ ψ_aff : R3 →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn ψ ψ_aff (annTriSet t') := by
    intro t' ht'
    obtain ⟨B, hB⟩ := hAff' t' ht'
    let L_G : R3 →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun z => (z j_tan, -σ₀ * z 0)
      map_add' := fun z₁ z₂ => by
        ext
        · simp only [PiLp.add_apply, Prod.fst_add]
        · simp only [PiLp.add_apply, Prod.snd_add]; ring
      map_smul' := fun c z => by
        ext
        · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst]
        · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_snd]; ring
    }
    let G : R3 →ᵃ[ℝ] (ℝ × ℝ) := {
      toFun := fun z => (z j_tan, ℓ₂ - σ₀ * z 0)
      linear := L_G
      map_vadd' := fun z v => by
        ext
        · simp only [L_G, vadd_eq_add, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
            Prod.fst_add]
        · simp only [L_G, vadd_eq_add, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
            Prod.snd_add]; ring
    }
    refine ⟨G.comp B, ?_⟩
    intro y hy
    have hBy : Φ_step y = B y := hB hy
    change (Φ_step y j_tan, ℓ₂ - σ₀ * Φ_step y 0) = ((B y) j_tan, ℓ₂ - σ₀ * (B y) 0)
    rw [hBy]

  have hψ_zero : (ψ y_star).2 = 0 := by
    dsimp only [ψ]
    rw [hΦ_ystar_0, sub_self]

  have hBall_collar : ∀ y ∈ Metric.ball y_star r_star ∩ annSurfCarrier S',
      |Φ_step y 0| ≤ ℓ₂ ∧
      max (|Φ_step y 1 - p.1|) (|Φ_step y 2 - p.2|) = r₀ ∧
      h_tilde (Φ_step y) = y ∧
      Φ_step y j_fix = p_fix + τ_side * r₀ := by
    rintro y ⟨hy_ball, hy_car'⟩
    obtain ⟨hy_U0, hy_Ufix, hy_Utan⟩ := hBall_sub_U hy_ball
    have hy_U0' : ℓ_b < σ₀ * Φ_step y 0 := hy_U0
    have hy_Ufix' : 0 < τ_side * (Φ_step y j_fix - p_fix) := hy_Ufix
    have hy_Utan' : |Φ_step y j_tan - p_tan| < r₀ := hy_Utan
    have hσ_le_abs : σ₀ * Φ_step y 0 ≤ |Φ_step y 0| := by
      rcases hσ₀_sgn with rfl | rfl
      · simpa using le_abs_self (Φ_step y 0)
      · simpa using neg_le_abs (Φ_step y 0)
    have hℓb_le : ℓ_b ≤ |Φ_step y 0| := le_trans (le_of_lt hy_U0') hσ_le_abs
    have hy_surf : y ∈ annSurfCarrier S_surf := by rwa [← hCar']
    obtain ⟨hle_ℓ2, hmax_r0, hht_inv⟩ := hCol_fwd y hy_surf hℓb_le
    have hmax_fix_tan : max (|Φ_step y j_fix - p_fix|) (|Φ_step y j_tan - p_tan|) = r₀ := by
      cases b_side
      · simpa [j_fix, j_tan, p_fix, p_tan, max_comm] using hmax_r0
      · simpa [j_fix, j_tan, p_fix, p_tan] using hmax_r0
    have habs_fix : |Φ_step y j_fix - p_fix| = r₀ := by
      have hle_r0 : |Φ_step y j_fix - p_fix| ≤ r₀ := by
        rw [← hmax_fix_tan]; exact le_max_left _ _
      rcases lt_or_eq_of_le hle_r0 with hlt | heq
      · exfalso
        have hm_lt : max (|Φ_step y j_fix - p_fix|) (|Φ_step y j_tan - p_tan|) < r₀ :=
          max_lt hlt hy_Utan'
        linarith
      · exact heq
    have hfix_val : Φ_step y j_fix = p_fix + τ_side * r₀ := by
      rcases hτ_sgn with rfl | rfl
      · have hpos : 0 < Φ_step y j_fix - p_fix := by linarith [hy_Ufix']
        rw [abs_of_pos hpos] at habs_fix
        linarith
      · have hneg : Φ_step y j_fix - p_fix < 0 := by linarith [hy_Ufix']
        rw [abs_of_neg hneg] at habs_fix
        linarith
    exact ⟨hle_ℓ2, hmax_r0, hht_inv, hfix_val⟩

  have hψ_nn : ∀ y ∈ Metric.ball y_star r_star ∩ annSurfCarrier S', 0 ≤ (ψ y).2 := by
    intro y hy
    obtain ⟨hle_ℓ2, _, _, _⟩ := hBall_collar y hy
    have hσ_le_abs : σ₀ * Φ_step y 0 ≤ |Φ_step y 0| := by
      rcases hσ₀_sgn with rfl | rfl
      · simpa using le_abs_self (Φ_step y 0)
      · simpa using neg_le_abs (Φ_step y 0)
    dsimp only [ψ]
    linarith

  have hψ_inj : Set.InjOn ψ (Metric.ball y_star r_star ∩ annSurfCarrier S') := by
    intro y₁ hy₁ y₂ hy₂ hEq
    obtain ⟨_, _, hinv₁, hfix₁⟩ := hBall_collar y₁ hy₁
    obtain ⟨_, _, hinv₂, hfix₂⟩ := hBall_collar y₂ hy₂
    have h1 := congr_arg Prod.fst hEq
    have h2 := congr_arg Prod.snd hEq
    dsimp only [ψ] at h1 h2
    have h0_eq : Φ_step y₁ 0 = Φ_step y₂ 0 := by
      have hmul : σ₀ * Φ_step y₁ 0 = σ₀ * Φ_step y₂ 0 := by linarith
      calc Φ_step y₁ 0 = (σ₀ * σ₀) * Φ_step y₁ 0 := by rw [hσ₀_sq, one_mul]
        _ = σ₀ * (σ₀ * Φ_step y₁ 0) := by ring
        _ = σ₀ * (σ₀ * Φ_step y₂ 0) := by rw [hmul]
        _ = (σ₀ * σ₀) * Φ_step y₂ 0 := by ring
        _ = Φ_step y₂ 0 := by rw [hσ₀_sq, one_mul]
    have hfix_eq : Φ_step y₁ j_fix = Φ_step y₂ j_fix := by rw [hfix₁, hfix₂]
    have hΦ_eq : Φ_step y₁ = Φ_step y₂ := by
      ext i
      fin_cases i
      · exact h0_eq
      · cases b_side
        · exact h1
        · exact hfix_eq
      · cases b_side
        · exact hfix_eq
        · exact h1
    calc y₁ = h_tilde (Φ_step y₁) := hinv₁.symm
      _ = h_tilde (Φ_step y₂) := by rw [hΦ_eq]
      _ = y₂ := hinv₂

  
  rcases hy_car with ⟨t₁, ht₁, hy_t₁⟩
  have hVerts_t₁ : t₁.1 ∈ annSurfVerts S' ∧ t₁.2.1 ∈ annSurfVerts S' ∧ t₁.2.2 ∈ annSurfVerts S' := by
    unfold annSurfVerts
    let _ : DecidableEq R3 := Classical.decEq R3
    exact ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t₁, ht₁, by simp⟩),
           List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t₁, ht₁, by simp⟩),
           List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t₁, ht₁, by simp⟩)⟩
  have hy_ne_1 : y_star ≠ t₁.1 := fun h => hy_not_bad (h ▸ hVerts_t₁.1)
  have hy_ne_2 : y_star ≠ t₁.2.1 := fun h => hy_not_bad (h ▸ hVerts_t₁.2.1)
  have hy_ne_3 : y_star ≠ t₁.2.2 := fun h => hy_not_bad (h ▸ hVerts_t₁.2.2)

  obtain ⟨ψ₁, hψ₁_eq⟩ := hψ_aff t₁ ht₁
  have hψ₁_zero : (ψ₁ y_star).2 = 0 := by rw [← hψ₁_eq hy_t₁, hψ_zero]
  have hψ₁_nn : ∀ y ∈ Metric.ball y_star r_star ∩ annTriSet t₁, 0 ≤ (ψ₁ y).2 := by
    intro y hy
    rw [← hψ₁_eq hy.2]
    exact hψ_nn y ⟨hy.1, ⟨t₁, ht₁, hy.2⟩⟩
  have hψ₁_inj : Set.InjOn ψ₁ (Metric.ball y_star r_star ∩ annTriSet t₁) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    apply hψ_inj ⟨hy₁.1, ⟨t₁, ht₁, hy₁.2⟩⟩ ⟨hy₂.1, ⟨t₁, ht₁, hy₂.2⟩⟩
    rw [hψ₁_eq hy₁.2, hψ₁_eq hy₂.2, hEq]

  obtain ⟨a, b, c₁, lam, ht₁_cyc, hlam, hy_edge⟩ :=
    hS2 t₁ ψ₁ y_star r_star (hOri'.2.2.1 t₁ ht₁) hr_star_pos hy_t₁
      hy_ne_1 hy_ne_2 hy_ne_3 hψ₁_zero hψ₁_nn hψ₁_inj

  have hab_bdry : (a, b) ∈ annBdryEdges S' :=
    hS3 S' ψ t₁ a b c₁ y_star lam r_star hOri' hψ_aff ht₁ ht₁_cyc
      hlam hy_edge hr_star_pos hψ_zero hψ_nn hψ_inj

  have hy_in_seg : y_star ∈ segment ℝ a b := by
    rw [segment_eq_image]
    exact ⟨lam, ⟨le_of_lt hlam.1, le_of_lt hlam.2⟩, hy_edge.symm⟩
  exact ⟨y_star, ⟨(a, b), hab_bdry, hy_in_seg⟩, hy_dist⟩


theorem oriented_tri_surf2_bdry_seg_and_fan_euler : ∀ (n : ℕ) (pos : Fin n → R3) (S₀ : List (Fin n × Fin n × Fin n)),
      Function.Injective pos →
      (let S := S₀.map (fun τ => (pos τ.1, pos τ.2.1, pos τ.2.2));
       IsOrientedTriSurf2 S →
       (∀ τ ∈ S₀, (dTriFinset τ).card = 3) ∧
       S₀.Nodup ∧
       (∀ v₁ v₂ : Fin n, v₁ ≠ v₂ →
         (∃ τ ∈ S₀, ({v₁, v₂} : Finset (Fin n)) ⊆ dTriFinset τ) →
         (∃ s ∈ Set.Ioo (0 : ℝ) 1, (1 - s) • pos v₁ + s • pos v₂ ∈ annBdryCarrier S) →
         (S₀.toFinset.filter (fun τ => ({v₁, v₂} : Finset (Fin n)) ⊆ dTriFinset τ)).card = 1) ∧
       (∀ v : Fin n, (∃ τ ∈ S₀, v ∈ dTriFinset τ) →
         let N_v := Finset.univ.filter
           (fun u : Fin n => u ≠ v ∧ ∃ τ ∈ S₀, v ∈ dTriFinset τ ∧ u ∈ dTriFinset τ);
         let T_v := S₀.toFinset.filter (fun τ => v ∈ dTriFinset τ);
         ((pos v ∈ annBdryCarrier S → (N_v.card : ℤ) - (T_v.card : ℤ) = 1) ∧
          ((∀ u ∈ N_v, (S₀.toFinset.filter
              (fun τ => ({v, u} : Finset (Fin n)) ⊆ dTriFinset τ)).card = 2) →
            (N_v.card : ℤ) - (T_v.card : ℤ) = 0)))) :=
by
  intro n pos S₀ hInj
  let Φ : Fin n × Fin n × Fin n → AnnTri3 := fun τ => (pos τ.1, pos τ.2.1, pos τ.2.2)
  let S : List AnnTri3 := S₀.map Φ
  change IsOrientedTriSurf2 S → _
  rintro ⟨hSNodup, hDirNodup, hNonColl, hInter, hFan⟩
  have hS0Nodup : S₀.Nodup := List.Nodup.of_map Φ hSNodup
  have hΦInj : Function.Injective Φ := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ hEq
    dsimp [Φ] at hEq
    rcases Prod.mk.inj hEq with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext (hInj h1) (Prod.ext (hInj h2) (hInj h3))
  have hTriNe : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    have hnc := hNonColl t ht
    refine ⟨?_, ?_, ?_⟩
    · intro h12
      apply hnc
      have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by
        ext x; simp [h12]
      rw [hset]
      exact collinear_pair ℝ t.1 t.2.2
    · intro h23
      apply hnc
      have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by
        ext x; simp [h23]
      rw [hset]
      exact collinear_pair ℝ t.1 t.2.1
    · intro h31
      apply hnc
      have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by
        ext x; simp [h31]; tauto
      rw [hset]
      exact collinear_pair ℝ t.1 t.2.1
  have hTri3 : ∀ τ ∈ S₀, (dTriFinset τ).card = 3 := by
    intro τ hτ
    have ht : Φ τ ∈ S := List.mem_map.mpr ⟨τ, hτ, rfl⟩
    obtain ⟨hp12, hp23, hp31⟩ := hTriNe (Φ τ) ht
    have h12 : τ.1 ≠ τ.2.1 := fun h => hp12 (congrArg pos h)
    have h23 : τ.2.1 ≠ τ.2.2 := fun h => hp23 (congrArg pos h)
    have h31 : τ.2.2 ≠ τ.1 := fun h => hp31 (congrArg pos h)
    dsimp [dTriFinset]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h31.symm]
  have hPosSupp : ∀ {a b c : R3} {α β γ : ℝ} {I : Set R3},
      ¬ Collinear ℝ ({a, b, c} : Set R3) →
      0 < α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      I ⊆ ({a, b, c} : Set R3) →
      α • a + β • b + γ • c ∈ convexHull ℝ I →
      a ∈ I := by
    intro a b c α β γ I hnc hα _ _ hsum hI hy
    by_contra ha
    have hI_bc : I ⊆ ({b, c} : Set R3) := by
      intro x hx
      rcases hI hx with rfl | hbc
      · exact False.elim (ha hx)
      · exact hbc
    have hy_seg : α • a + β • b + γ • c ∈ segment ℝ b c := by
      rw [← convexHull_pair]
      exact convexHull_mono hI_bc hy
    rcases hy_seg with ⟨u, v, _, _, huv, heq⟩
    have hα_ne : α ≠ 0 := ne_of_gt hα
    have hu_eq : u = 1 - v := by linarith
    have hβ_eq : β = 1 - α - γ := by linarith
    let r₀ : ℝ := α⁻¹ * (v - γ)
    have ha_line : a = r₀ • (c - b) + b := by
      ext i
      have hi : (u • b + v • c) i = (α • a + β • b + γ • c) i :=
        congrArg (fun x : R3 => x i) heq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      rw [hu_eq, hβ_eq] at hi
      have hdiff : α * (a i - b i) = (v - γ) * (c i - b i) := by linarith
      dsimp [r₀]
      calc a i = α⁻¹ * (α * (a i - b i)) + b i := by field_simp [hα_ne]; ring
        _ = α⁻¹ * ((v - γ) * (c i - b i)) + b i := by rw [hdiff]
        _ = α⁻¹ * (v - γ) * (c i - b i) + b i := by ring
    apply hnc
    rw [collinear_iff_of_mem (by simp : b ∈ ({a, b, c} : Set R3))]
    refine ⟨c - b, ?_⟩
    intro p hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨r₀, by rw [vadd_eq_add]; exact ha_line⟩
    · exact ⟨0, by rw [vadd_eq_add, zero_smul, zero_add]⟩
    · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
  have hVertSupp : ∀ {t : AnnTri3} {p : R3} {I : Set R3},
      t ∈ S →
      p ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      I ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
      p ∈ convexHull ℝ I →
      p ∈ I := by
    intro t p I ht hp hI hp_conv
    have hnc := hNonColl t ht
    rcases hp with rfl | rfl | rfl
    · refine hPosSupp hnc zero_lt_one le_rfl le_rfl (by ring) hI ?_
      simpa using hp_conv
    · have hperm : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.1, t.2.2} := by
        ext x; simp; tauto
      rw [hperm] at hnc hI
      refine hPosSupp hnc zero_lt_one le_rfl le_rfl (by ring) hI ?_
      simpa using hp_conv
    · have hperm : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.2, t.1, t.2.1} := by
        ext x; simp; tauto
      rw [hperm] at hnc hI
      refine hPosSupp hnc zero_lt_one le_rfl le_rfl (by ring) hI ?_
      simpa using hp_conv
  have hSegLeft : ∀ {t : AnnTri3} {p₁ p₂ : R3} {s : ℝ} {I : Set R3},
      t ∈ S →
      p₁ ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      p₂ ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      s ∈ Set.Ioo (0 : ℝ) 1 →
      I ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
      (1 - s) • p₁ + s • p₂ ∈ convexHull ℝ I →
      p₁ ∈ I := by
    intro t p₁ p₂ s I ht hp₁ hp₂ hs hI hconv
    by_cases hp12 : p₁ = p₂
    · subst hp12
      have hcomb : (1 - s) • p₁ + s • p₁ = p₁ := by
        rw [← add_smul, sub_add_cancel, one_smul]
      rw [hcomb] at hconv
      exact hVertSupp ht hp₁ hI hconv
    · have hnc := hNonColl t ht
      have h1s_pos : 0 < 1 - s := by linarith [hs.2]
      have hs_nn : 0 ≤ s := le_of_lt hs.1
      have hsum : (1 - s) + s + 0 = 1 := by ring
      have hp₁' : p₁ = t.1 ∨ p₁ = t.2.1 ∨ p₁ = t.2.2 := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp₁
      have hp₂' : p₂ = t.1 ∨ p₂ = t.2.1 ∨ p₂ = t.2.2 := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp₂
      have hexists_w : ∃ w : R3, ({t.1, t.2.1, t.2.2} : Set R3) = {p₁, p₂, w} := by
        rcases hp₁' with h1 | h1 | h1
        · rcases hp₂' with h2 | h2 | h2
          · exact False.elim (hp12 (h1.trans h2.symm))
          · exact ⟨t.2.2, by rw [h1, h2]⟩
          · exact ⟨t.2.1, by rw [h1, h2]; ext x; simp; tauto⟩
        · rcases hp₂' with h2 | h2 | h2
          · exact ⟨t.2.2, by rw [h1, h2]; ext x; simp; tauto⟩
          · exact False.elim (hp12 (h1.trans h2.symm))
          · exact ⟨t.1, by rw [h1, h2]; ext x; simp; tauto⟩
        · rcases hp₂' with h2 | h2 | h2
          · exact ⟨t.2.1, by rw [h1, h2]; ext x; simp; tauto⟩
          · exact ⟨t.1, by rw [h1, h2]; ext x; simp; tauto⟩
          · exact False.elim (hp12 (h1.trans h2.symm))
      obtain ⟨w, hw⟩ := hexists_w
      rw [hw] at hnc hI
      refine hPosSupp hnc h1s_pos hs_nn le_rfl hsum hI ?_
      simpa using hconv
  have hSegSupp : ∀ {t : AnnTri3} {p₁ p₂ : R3} {s : ℝ} {I : Set R3},
      t ∈ S →
      p₁ ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      p₂ ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      s ∈ Set.Ioo (0 : ℝ) 1 →
      I ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
      (1 - s) • p₁ + s • p₂ ∈ convexHull ℝ I →
      p₁ ∈ I ∧ p₂ ∈ I := by
    intro t p₁ p₂ s I ht hp₁ hp₂ hs hI hconv
    refine ⟨hSegLeft ht hp₁ hp₂ hs hI hconv, ?_⟩
    have hs' : 1 - s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hconv' : (1 - (1 - s)) • p₂ + (1 - s) • p₁ ∈ convexHull ℝ I := by
      rw [sub_sub_cancel, add_comm]
      exact hconv
    exact hSegLeft ht hp₂ hp₁ hs' hI hconv'
  let triEdges : AnnTri3 → List (R3 × R3) :=
    fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
  have hDirUniq : ∀ (L : List AnnTri3), (L.flatMap triEdges).Nodup →
      ∀ t₁ ∈ L, ∀ t₂ ∈ L, ∀ e ∈ triEdges t₁, e ∈ triEdges t₂ → t₁ = t₂ := by
    intro L
    induction L with
    | nil => intro _ t₁ ht₁; cases ht₁
    | cons t ts ih =>
      intro hnd t₁ ht₁ t₂ ht₂ e he₁ he₂
      rw [List.flatMap_cons] at hnd
      have hdisj : ∀ a ∈ triEdges t, ∀ b ∈ ts.flatMap triEdges, a ≠ b :=
        (List.nodup_append.mp hnd).2.2
      have hnd_ts : (ts.flatMap triEdges).Nodup :=
        (List.nodup_append.mp hnd).2.1
      rcases List.mem_cons.mp ht₁ with rfl | ht₁_ts <;>
        rcases List.mem_cons.mp ht₂ with rfl | ht₂_ts
      · rfl
      · exfalso
        exact hdisj e he₁ e (List.mem_flatMap.mpr ⟨t₂, ht₂_ts, he₂⟩) rfl
      · exfalso
        exact hdisj e he₂ e (List.mem_flatMap.mpr ⟨t₁, ht₁_ts, he₁⟩) rfl
      · exact ih hnd_ts t₁ ht₁_ts t₂ ht₂_ts e he₁ he₂
  have hDirUniqS0 : ∀ τ₁ ∈ S₀, ∀ τ₂ ∈ S₀, ∀ e : R3 × R3,
      e ∈ triEdges (Φ τ₁) → e ∈ triEdges (Φ τ₂) → τ₁ = τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ e he₁ he₂
    apply hΦInj
    exact hDirUniq S hDirNodup (Φ τ₁) (List.mem_map.mpr ⟨τ₁, hτ₁, rfl⟩)
      (Φ τ₂) (List.mem_map.mpr ⟨τ₂, hτ₂, rfl⟩) e he₁ he₂
  have hSubIffDir : ∀ (τ : Fin n × Fin n × Fin n) (u₁ u₂ : Fin n), u₁ ≠ u₂ →
      (({u₁, u₂} : Finset (Fin n)) ⊆ dTriFinset τ ↔
        (pos u₁, pos u₂) ∈ triEdges (Φ τ) ∨ (pos u₂, pos u₁) ∈ triEdges (Φ τ)) := by
    intro τ u₁ u₂ hu
    constructor
    · intro hsub
      have hu₁ : u₁ ∈ dTriFinset τ := hsub (by simp)
      have hu₂ : u₂ ∈ dTriFinset τ := hsub (by simp)
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
      dsimp [triEdges, Φ]
      rcases hu₁ with rfl | rfl | rfl <;> rcases hu₂ with rfl | rfl | rfl
      · exact False.elim (hu rfl)
      · left; simp
      · right; simp
      · right; simp
      · exact False.elim (hu rfl)
      · left; simp
      · left; simp
      · right; simp
      · exact False.elim (hu rfl)
    · intro hdir
      dsimp [triEdges, Φ] at hdir
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hdir with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          { cases hInj ha; cases hInj hb; rcases hx with rfl | rfl <;> simp }
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
        rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          { cases hInj ha; cases hInj hb; rcases hx with rfl | rfl <;> simp }
  have hConj3 : ∀ v₁ v₂ : Fin n, v₁ ≠ v₂ →
      (∃ τ ∈ S₀, ({v₁, v₂} : Finset (Fin n)) ⊆ dTriFinset τ) →
      (∃ s ∈ Set.Ioo (0 : ℝ) 1, (1 - s) • pos v₁ + s • pos v₂ ∈ annBdryCarrier S) →
      (S₀.toFinset.filter (fun τ => ({v₁, v₂} : Finset (Fin n)) ⊆ dTriFinset τ)).card = 1 := by
    rintro v₁ v₂ hv₁₂ ⟨τ₁, hτ₁, hsub₁⟩ ⟨s, hs, hq_bdry⟩
    set q : R3 := (1 - s) • pos v₁ + s • pos v₂
    rcases hq_bdry with ⟨⟨p₁, p₂⟩, he_bdry, hq_seg⟩
    dsimp only at hq_seg
    have he_filt := List.mem_filter.mp he_bdry
    have he_dir : (p₁, p₂) ∈ annDirEdges S := he_filt.1
    have he_rev : (p₂, p₁) ∉ annDirEdges S := by
      simpa only [decide_eq_true_eq] using he_filt.2
    obtain ⟨t₂, ht₂, he_t₂⟩ := List.mem_flatMap.mp he_dir
    have hp₁₂_sub : ({p₁, p₂} : Set R3) ⊆ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he_t₂
      rcases he_t₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have hq_conv_p : q ∈ convexHull ℝ ({p₁, p₂} : Set R3) := by
      rwa [convexHull_pair]
    have hq_t₂ : q ∈ annTriSet t₂ := convexHull_mono hp₁₂_sub hq_conv_p
    have ht₁ : Φ τ₁ ∈ S := List.mem_map.mpr ⟨τ₁, hτ₁, rfl⟩
    have hv₁_t₁ : pos v₁ ∈ ({(Φ τ₁).1, (Φ τ₁).2.1, (Φ τ₁).2.2} : Set R3) := by
      have hv₁ : v₁ ∈ dTriFinset τ₁ := hsub₁ (by simp)
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv₁
      dsimp [Φ]; rcases hv₁ with rfl | rfl | rfl <;> simp
    have hv₂_t₁ : pos v₂ ∈ ({(Φ τ₁).1, (Φ τ₁).2.1, (Φ τ₁).2.2} : Set R3) := by
      have hv₂ : v₂ ∈ dTriFinset τ₁ := hsub₁ (by simp)
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv₂
      dsimp [Φ]; rcases hv₂ with rfl | rfl | rfl <;> simp
    have hq_seg_v : q ∈ segment ℝ (pos v₁) (pos v₂) :=
      ⟨1 - s, s, by linarith [hs.2], le_of_lt hs.1, by ring, rfl⟩
    have hq_t₁ : q ∈ annTriSet (Φ τ₁) := by
      have hq_conv_v : q ∈ convexHull ℝ ({pos v₁, pos v₂} : Set R3) := by
        rwa [convexHull_pair]
      refine convexHull_mono ?_ hq_conv_v
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hv₁_t₁
      · exact hv₂_t₁
    have hq_inter : q ∈ convexHull ℝ
        (({(Φ τ₁).1, (Φ τ₁).2.1, (Φ τ₁).2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
      rw [← hInter (Φ τ₁) ht₁ t₂ ht₂]
      exact ⟨hq_t₁, hq_t₂⟩
    have hv_in_t₂ := hSegSupp ht₁ hv₁_t₁ hv₂_t₁ hs Set.inter_subset_left hq_inter
    have hv_in_p := hSegSupp ht₂ hv_in_t₂.1.2 hv_in_t₂.2.2 hs hp₁₂_sub hq_conv_p
    have hpv_ne : pos v₁ ≠ pos v₂ := fun h => hv₁₂ (hInj h)
    have h_match : (pos v₁, pos v₂) = (p₁, p₂) ∨ (pos v₂, pos v₁) = (p₁, p₂) := by
      rcases hv_in_p.1 with h1 | h1 <;> rcases hv_in_p.2 with h2 | h2
      · exfalso; exact hpv_ne (h1.trans h2.symm)
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h2 h1)
      · exfalso; exact hpv_ne (h1.trans h2.symm)
    have hEqSing : S₀.toFinset.filter (fun τ => ({v₁, v₂} : Finset (Fin n)) ⊆ dTriFinset τ) = {τ₁} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ₁, hsub₁⟩, ?_⟩
      intro τ hτ_mem
      rcases Finset.mem_filter.mp hτ_mem with ⟨hτ_fin, hsub_τ⟩
      have hτ : τ ∈ S₀ := List.mem_toFinset.mp hτ_fin
      have hd_τ := (hSubIffDir τ v₁ v₂ hv₁₂).mp hsub_τ
      have hd_τ₁ := (hSubIffDir τ₁ v₁ v₂ hv₁₂).mp hsub₁
      rcases h_match with hm | hm
      · have hrev_eq : (pos v₂, pos v₁) = (p₂, p₁) :=
          Prod.ext (Prod.mk.inj hm).2 (Prod.mk.inj hm).1
        have he_τ : (p₁, p₂) ∈ triEdges (Φ τ) := by
          rcases hd_τ with h | h
          · rwa [hm] at h
          · rw [hrev_eq] at h
            exact False.elim (he_rev (List.mem_flatMap.mpr ⟨Φ τ, List.mem_map.mpr ⟨τ, hτ, rfl⟩, h⟩))
        have he_τ₁ : (p₁, p₂) ∈ triEdges (Φ τ₁) := by
          rcases hd_τ₁ with h | h
          · rwa [hm] at h
          · rw [hrev_eq] at h
            exact False.elim (he_rev (List.mem_flatMap.mpr ⟨Φ τ₁, ht₁, h⟩))
        exact hDirUniqS0 τ hτ τ₁ hτ₁ (p₁, p₂) he_τ he_τ₁
      · have hrev_eq : (pos v₁, pos v₂) = (p₂, p₁) :=
          Prod.ext (Prod.mk.inj hm).2 (Prod.mk.inj hm).1
        have he_τ : (p₁, p₂) ∈ triEdges (Φ τ) := by
          rcases hd_τ with h | h
          · rw [hrev_eq] at h
            exact False.elim (he_rev (List.mem_flatMap.mpr ⟨Φ τ, List.mem_map.mpr ⟨τ, hτ, rfl⟩, h⟩))
          · rwa [hm] at h
        have he_τ₁ : (p₁, p₂) ∈ triEdges (Φ τ₁) := by
          rcases hd_τ₁ with h | h
          · rw [hrev_eq] at h
            exact False.elim (he_rev (List.mem_flatMap.mpr ⟨Φ τ₁, ht₁, h⟩))
          · rwa [hm] at h
        exact hDirUniqS0 τ hτ τ₁ hτ₁ (p₁, p₂) he_τ he_τ₁
    rw [hEqSing, Finset.card_singleton]
  refine ⟨hTri3, hS0Nodup, hConj3, ?_⟩
  rintro v ⟨τ₀, hτ₀, hv_τ₀⟩
  let N_v := Finset.univ.filter
    (fun u : Fin n => u ≠ v ∧ ∃ τ ∈ S₀, v ∈ dTriFinset τ ∧ u ∈ dTriFinset τ)
  let T_v := S₀.toFinset.filter (fun τ => v ∈ dTriFinset τ)
  change (pos v ∈ annBdryCarrier S → (N_v.card : ℤ) - (T_v.card : ℤ) = 1) ∧
    ((∀ u ∈ N_v, (S₀.toFinset.filter
        (fun τ => ({v, u} : Finset (Fin n)) ⊆ dTriFinset τ)).card = 2) →
      (N_v.card : ℤ) - (T_v.card : ℤ) = 0)
  have ht₀ : Φ τ₀ ∈ S := List.mem_map.mpr ⟨τ₀, hτ₀, rfl⟩
  have hv_t₀_set : pos v ∈ ({(Φ τ₀).1, (Φ τ₀).2.1, (Φ τ₀).2.2} : Set R3) := by
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv_τ₀
    dsimp [Φ]; rcases hv_τ₀ with rfl | rfl | rfl <;> simp
  have hv_surf : pos v ∈ annSurfVerts S := by
    dsimp [annSurfVerts]
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    refine ⟨Φ τ₀, ht₀, ?_⟩
    have hv_cases : pos v = (Φ τ₀).1 ∨ pos v = (Φ τ₀).2.1 ∨ pos v = (Φ τ₀).2.2 := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hv_t₀_set
    rcases hv_cases with h | h | h <;> simp [h]
  have hLinkMem : ∀ a b : R3, (a, b) ∈ annLinkArrows S (pos v) ↔
      ∃ t ∈ S, (pos v = t.1 ∧ a = t.2.1 ∧ b = t.2.2) ∨
               (pos v = t.2.1 ∧ a = t.2.2 ∧ b = t.1) ∨
               (pos v = t.2.2 ∧ a = t.1 ∧ b = t.2.1) := by
    intro a b
    unfold annLinkArrows
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hopt⟩
      refine ⟨t, ht, ?_⟩
      by_cases h1 : pos v = t.1
      · rw [if_pos (by simpa only [decide_eq_true_eq] using h1)] at hopt
        rcases Prod.mk.inj (Option.some.inj hopt) with ⟨ha, hb⟩
        exact Or.inl ⟨h1, ha.symm, hb.symm⟩
      · rw [if_neg (by simpa only [decide_eq_true_eq] using h1)] at hopt
        by_cases h2 : pos v = t.2.1
        · rw [if_pos (by simpa only [decide_eq_true_eq] using h2)] at hopt
          rcases Prod.mk.inj (Option.some.inj hopt) with ⟨ha, hb⟩
          exact Or.inr (Or.inl ⟨h2, ha.symm, hb.symm⟩)
        · rw [if_neg (by simpa only [decide_eq_true_eq] using h2)] at hopt
          by_cases h3 : pos v = t.2.2
          · rw [if_pos (by simpa only [decide_eq_true_eq] using h3)] at hopt
            rcases Prod.mk.inj (Option.some.inj hopt) with ⟨ha, hb⟩
            exact Or.inr (Or.inr ⟨h3, ha.symm, hb.symm⟩)
          · rw [if_neg (by simpa only [decide_eq_true_eq] using h3)] at hopt
            cases hopt
    · rintro ⟨t, ht, hcases⟩
      obtain ⟨hne12, hne23, hne31⟩ := hTriNe t ht
      refine ⟨t, ht, ?_⟩
      rcases hcases with ⟨h1, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩
      · rw [if_pos (by simpa only [decide_eq_true_eq] using h1)]
      · have hn1 : pos v ≠ t.1 := by rw [h2]; exact hne12.symm
        rw [if_neg (by simpa only [decide_eq_true_eq] using hn1),
            if_pos (by simpa only [decide_eq_true_eq] using h2)]
      · have hn1 : pos v ≠ t.1 := by rw [h3]; exact hne31
        have hn2 : pos v ≠ t.2.1 := by rw [h3]; exact hne23.symm
        rw [if_neg (by simpa only [decide_eq_true_eq] using hn1),
            if_neg (by simpa only [decide_eq_true_eq] using hn2),
            if_pos (by simpa only [decide_eq_true_eq] using h3)]
  have hOutIff : ∀ q : R3,
      (pos v, q) ∈ annDirEdges S ↔ ∃ r : R3, (q, r) ∈ annLinkArrows S (pos v) := by
    intro q
    simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, hLinkMem]
    constructor
    · rintro ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨t.2.2, t, ht, Or.inl ⟨h1, h2, rfl⟩⟩
      · exact ⟨t.1, t, ht, Or.inr (Or.inl ⟨h1, h2, rfl⟩)⟩
      · exact ⟨t.2.1, t, ht, Or.inr (Or.inr ⟨h1, h2, rfl⟩)⟩
    · rintro ⟨r, t, ht, ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩⟩
      · exact ⟨t, ht, Or.inl ⟨h1, rfl⟩⟩
      · exact ⟨t, ht, Or.inr (Or.inl ⟨h1, rfl⟩)⟩
      · exact ⟨t, ht, Or.inr (Or.inr ⟨h1, rfl⟩)⟩
  have hInIff : ∀ q : R3,
      (q, pos v) ∈ annDirEdges S ↔ ∃ l : R3, (l, q) ∈ annLinkArrows S (pos v) := by
    intro q
    simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, hLinkMem]
    constructor
    · rintro ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨t.2.2, t, ht, Or.inr (Or.inl ⟨h2, rfl, h1⟩)⟩
      · exact ⟨t.1, t, ht, Or.inr (Or.inr ⟨h2, rfl, h1⟩)⟩
      · exact ⟨t.2.1, t, ht, Or.inl ⟨h2, rfl, h1⟩⟩
    · rintro ⟨l, t, ht, ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩⟩
      · exact ⟨t, ht, Or.inr (Or.inr ⟨rfl, h1⟩)⟩
      · exact ⟨t, ht, Or.inl ⟨rfl, h1⟩⟩
      · exact ⟨t, ht, Or.inr (Or.inl ⟨rfl, h1⟩)⟩
  have hTvCard : T_v.card = (annLinkArrows S (pos v)).length := by
    let f_arr : AnnTri3 → Option (R3 × R3) := fun t =>
      if @decide (pos v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
      else if @decide (pos v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
      else if @decide (pos v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
      else none
    have hArrEq : annLinkArrows S (pos v) = S₀.filterMap (f_arr ∘ Φ) := by
      change (S₀.map Φ).filterMap f_arr = S₀.filterMap (f_arr ∘ Φ)
      exact List.filterMap_map
    have hLenFilter : ∀ L : List (Fin n × Fin n × Fin n),
        (L.filterMap (f_arr ∘ Φ)).length = (L.filter (fun τ => decide (v ∈ dTriFinset τ))).length := by
      intro L
      induction L with
      | nil => rfl
      | cons τ τs ih =>
        by_cases hv : v ∈ dTriFinset τ
        · have hsome : ∃ p, (f_arr ∘ Φ) τ = some p := by
            dsimp [f_arr, Φ]
            by_cases h1 : pos v = pos τ.1
            · exact ⟨(pos τ.2.1, pos τ.2.2), by rw [if_pos (by simpa only [decide_eq_true_eq] using h1)]⟩
            · rw [if_neg (by simpa only [decide_eq_true_eq] using h1)]
              by_cases h2 : pos v = pos τ.2.1
              · exact ⟨(pos τ.2.2, pos τ.1), by rw [if_pos (by simpa only [decide_eq_true_eq] using h2)]⟩
              · rw [if_neg (by simpa only [decide_eq_true_eq] using h2)]
                have h3 : pos v = pos τ.2.2 := by
                  simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact False.elim (h1 rfl)
                  · exact False.elim (h2 rfl)
                  · rfl
                exact ⟨(pos τ.1, pos τ.2.1), by rw [if_pos (by simpa only [decide_eq_true_eq] using h3)]⟩
          obtain ⟨p, hp⟩ := hsome
          rw [List.filterMap_cons, hp, List.filter_cons, if_pos (decide_eq_true hv)]
          simp only [List.length_cons, ih]
        · have hnone : (f_arr ∘ Φ) τ = none := by
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
            have h1 : pos v ≠ pos τ.1 := fun h => hv.1 (hInj h)
            have h2 : pos v ≠ pos τ.2.1 := fun h => hv.2.1 (hInj h)
            have h3 : pos v ≠ pos τ.2.2 := fun h => hv.2.2 (hInj h)
            dsimp [f_arr, Φ]
            rw [if_neg (by simpa only [decide_eq_true_eq] using h1),
                if_neg (by simpa only [decide_eq_true_eq] using h2),
                if_neg (by simpa only [decide_eq_true_eq] using h3)]
          have hdec_f : ¬ (decide (v ∈ dTriFinset τ) = true) := by
            simpa only [decide_eq_true_eq] using hv
          rw [List.filterMap_cons, hnone, List.filter_cons, if_neg hdec_f]
          exact ih
    let L_v := S₀.filter (fun τ => decide (v ∈ dTriFinset τ))
    have hLv_nodup : L_v.Nodup := hS0Nodup.filter _
    have hLv_finset : L_v.toFinset = T_v := by
      ext τ
      simp [L_v, T_v]
    rw [← hLv_finset, List.toFinset_card_of_nodup hLv_nodup, hArrEq, hLenFilter]
  obtain ⟨us, hus_nodup, hpv_not_mem, hFanCases⟩ := hFan (pos v) hv_surf
  have hUsMem : ∀ q : R3, q ∈ us ↔ ∃ e ∈ annLinkArrows S (pos v), q = e.1 ∨ q = e.2 := by
    intro q
    constructor
    · intro hq
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
      rcases hFanCases with ⟨_, hPerm₁⟩ | ⟨h2, hPerm₂⟩
      · refine ⟨(us[k]'hk, us[(k + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))), ?_, Or.inl rfl⟩
        rw [hPerm₁.mem_iff, List.mem_map]
        exact ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
      · by_cases hk0 : k = 0
        · subst hk0
          have h0_lt : 0 < us.length - 1 := by omega
          refine ⟨(us[0]'(by omega), us[0 + 1]'(by omega)), ?_, Or.inl rfl⟩
          rw [hPerm₂.mem_iff, List.mem_map]
          exact ⟨⟨0, h0_lt⟩, List.mem_finRange _, rfl⟩
        · have hkm1_lt : k - 1 < us.length - 1 := by omega
          refine ⟨(us[k - 1]'(by omega), us[k]'hk), ?_, Or.inr rfl⟩
          rw [hPerm₂.mem_iff, List.mem_map]
          refine ⟨⟨k - 1, hkm1_lt⟩, List.mem_finRange _, ?_⟩
          simp only [Prod.mk.injEq, true_and]
          congr 1
          omega
    · rintro ⟨e, he, hqe⟩
      rcases hFanCases with ⟨_, hPerm₁⟩ | ⟨_, hPerm₂⟩
      · rw [hPerm₁.mem_iff, List.mem_map] at he
        rcases he with ⟨i, _, rfl⟩
        rcases hqe with rfl | rfl <;> exact List.getElem_mem _
      · rw [hPerm₂.mem_iff, List.mem_map] at he
        rcases he with ⟨i, _, rfl⟩
        rcases hqe with rfl | rfl <;> exact List.getElem_mem _
  have hUsDir : ∀ q : R3, q ∈ us ↔ (pos v, q) ∈ annDirEdges S ∨ (q, pos v) ∈ annDirEdges S := by
    intro q
    rw [hUsMem, hOutIff, hInIff]
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl | rfl⟩
      · exact Or.inl ⟨b, hab⟩
      · exact Or.inr ⟨a, hab⟩
    · rintro (⟨r, hr⟩ | ⟨l, hl⟩)
      · exact ⟨(q, r), hr, Or.inl rfl⟩
      · exact ⟨(l, q), hl, Or.inr rfl⟩
  have hUsNv : ∀ q : R3, q ∈ us ↔ ∃ u ∈ N_v, pos u = q := by
    intro q
    constructor
    · intro hq
      have hq_ne : q ≠ pos v := fun h => hpv_not_mem (h ▸ hq)
      have hdir := (hUsDir q).mp hq
      have hex_τ : ∃ τ ∈ S₀, (pos v, q) ∈ triEdges (Φ τ) ∨ (q, pos v) ∈ triEdges (Φ τ) := by
        rcases hdir with h1 | h2
        · obtain ⟨t, ht, het⟩ := List.mem_flatMap.mp h1
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp ht
          exact ⟨τ, hτ, Or.inl het⟩
        · obtain ⟨t, ht, het⟩ := List.mem_flatMap.mp h2
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp ht
          exact ⟨τ, hτ, Or.inr het⟩
      obtain ⟨τ, hτ, he_τ⟩ := hex_τ
      have hex_u : ∃ u : Fin n, v ∈ dTriFinset τ ∧ u ∈ dTriFinset τ ∧ pos u = q := by
        dsimp [triEdges, Φ] at he_τ
        rcases he_τ with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨τ.2.1, by simp [dTriFinset, hInj ha], by simp [dTriFinset], hb.symm⟩
          · exact ⟨τ.2.2, by simp [dTriFinset, hInj ha], by simp [dTriFinset], hb.symm⟩
          · exact ⟨τ.1, by simp [dTriFinset, hInj ha], by simp [dTriFinset], hb.symm⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
          rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨τ.1, by simp [dTriFinset, hInj hb], by simp [dTriFinset], ha.symm⟩
          · exact ⟨τ.2.1, by simp [dTriFinset, hInj hb], by simp [dTriFinset], ha.symm⟩
          · exact ⟨τ.2.2, by simp [dTriFinset, hInj hb], by simp [dTriFinset], ha.symm⟩
      obtain ⟨u, hv_in, hu_in, hpu⟩ := hex_u
      have hu_ne : u ≠ v := fun h => hq_ne (hpu.symm.trans (congrArg pos h))
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_ne, τ, hτ, hv_in, hu_in⟩, hpu⟩
    · rintro ⟨u, hu_mem, rfl⟩
      rcases (Finset.mem_filter.mp hu_mem).2 with ⟨hu_ne, τ, hτ, hv_in, hu_in⟩
      have hsub : ({v, u} : Finset (Fin n)) ⊆ dTriFinset τ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have ht : Φ τ ∈ S := List.mem_map.mpr ⟨τ, hτ, rfl⟩
      rw [hUsDir]
      rcases (hSubIffDir τ v u hu_ne.symm).mp hsub with h1 | h2
      · exact Or.inl (List.mem_flatMap.mpr ⟨Φ τ, ht, h1⟩)
      · exact Or.inr (List.mem_flatMap.mpr ⟨Φ τ, ht, h2⟩)
  have hNvCard : N_v.card = us.length := by
    classical
    have hImgEq : N_v.image pos = us.toFinset := by
      ext q
      simp only [Finset.mem_image, List.mem_toFinset]
      exact (hUsNv q).symm
    calc N_v.card = (N_v.image pos).card := (Finset.card_image_of_injective N_v hInj).symm
      _ = us.toFinset.card := congrArg Finset.card hImgEq
      _ = us.length := List.toFinset_card_of_nodup hus_nodup
  refine ⟨?_, ?_⟩
  · intro hv_bdry
    rcases hv_bdry with ⟨⟨p₁, p₂⟩, he_bdry, hpv_seg⟩
    dsimp only at hpv_seg
    have he_filt := List.mem_filter.mp he_bdry
    have he_dir : (p₁, p₂) ∈ annDirEdges S := he_filt.1
    have he_rev : (p₂, p₁) ∉ annDirEdges S := by
      simpa only [decide_eq_true_eq] using he_filt.2
    obtain ⟨t₂, ht₂, he_t₂⟩ := List.mem_flatMap.mp he_dir
    have hp₁₂_sub : ({p₁, p₂} : Set R3) ⊆ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he_t₂
      rcases he_t₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have hpv_conv_p : pos v ∈ convexHull ℝ ({p₁, p₂} : Set R3) := by
      rwa [convexHull_pair]
    have hpv_t₂ : pos v ∈ annTriSet t₂ := convexHull_mono hp₁₂_sub hpv_conv_p
    have hpv_t₀ : pos v ∈ annTriSet (Φ τ₀) :=
      subset_convexHull ℝ ({(Φ τ₀).1, (Φ τ₀).2.1, (Φ τ₀).2.2} : Set R3) hv_t₀_set
    have hpv_inter : pos v ∈ convexHull ℝ
        (({(Φ τ₀).1, (Φ τ₀).2.1, (Φ τ₀).2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
      rw [← hInter (Φ τ₀) ht₀ t₂ ht₂]
      exact ⟨hpv_t₀, hpv_t₂⟩
    have hpv_in_t₂ : pos v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) :=
      (hVertSupp ht₀ hv_t₀_set Set.inter_subset_left hpv_inter).2
    have hpv_in_p : pos v = p₁ ∨ pos v = p₂ :=
      hVertSupp ht₂ hpv_in_t₂ hp₁₂_sub hpv_conv_p
    rcases hFanCases with ⟨h3, hPerm₁⟩ | ⟨h2, hPerm₂⟩
    · exfalso
      have hBothDir : ∀ q ∈ us, (pos v, q) ∈ annDirEdges S ∧ (q, pos v) ∈ annDirEdges S := by
        intro q hq
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
        refine ⟨?_, ?_⟩
        · rw [hOutIff]
          refine ⟨us[(k + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)), ?_⟩
          rw [hPerm₁.mem_iff, List.mem_map]
          exact ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
        · rw [hInIff]
          let j : ℕ := if k = 0 then us.length - 1 else k - 1
          have hj : j < us.length := by dsimp [j]; split_ifs <;> omega
          have hj_mod : (j + 1) % us.length = k := by
            dsimp [j]
            split_ifs with hk0
            · subst hk0
              have hsub1 : us.length - 1 + 1 = us.length := by omega
              rw [hsub1, Nat.mod_self]
            · have hsub2 : k - 1 + 1 = k := by omega
              rw [hsub2, Nat.mod_eq_of_lt hk]
          refine ⟨us[j]'hj, ?_⟩
          rw [hPerm₁.mem_iff, List.mem_map]
          refine ⟨⟨j, hj⟩, List.mem_finRange _, ?_⟩
          simp only [Prod.mk.injEq, true_and]
          congr 1
      rcases hpv_in_p with hp1 | hp2
      · have hp₂_us : p₂ ∈ us := by
          rw [hUsDir]
          left
          rwa [hp1]
        have hrev_in := (hBothDir p₂ hp₂_us).2
        rw [hp1] at hrev_in
        exact he_rev hrev_in
      · have hp₁_us : p₁ ∈ us := by
          rw [hUsDir]
          right
          rwa [hp2]
        have hrev_in := (hBothDir p₁ hp₁_us).1
        rw [hp2] at hrev_in
        exact he_rev hrev_in
    · have hLenArr : (annLinkArrows S (pos v)).length = us.length - 1 := by
        rw [hPerm₂.length_eq, List.length_map, List.length_finRange]
      rw [hNvCard, hTvCard, hLenArr]
      omega
  · intro hDeg2
    rcases hFanCases with ⟨_, hPerm₁⟩ | ⟨h2, hPerm₂⟩
    · have hLenArr : (annLinkArrows S (pos v)).length = us.length := by
        rw [hPerm₁.length_eq, List.length_map, List.length_finRange]
      rw [hNvCard, hTvCard, hLenArr]
      omega
    · exfalso
      let q₀ : R3 := us[0]'(by omega)
      have hq₀_us : q₀ ∈ us := List.getElem_mem _
      obtain ⟨u₀, hu₀_mem, hu₀_pos⟩ := (hUsNv q₀).mp hq₀_us
      have hu₀_ne : u₀ ≠ v := (Finset.mem_filter.mp hu₀_mem).2.1
      obtain ⟨τ₁, τ₂, hτ₁₂_ne, hPairEq⟩ := Finset.card_eq_two.mp (hDeg2 u₀ hu₀_mem)
      have hτ₁_mem : τ₁ ∈ S₀.toFinset.filter
          (fun τ => ({v, u₀} : Finset (Fin n)) ⊆ dTriFinset τ) := by
        rw [hPairEq]; simp
      have hτ₂_mem : τ₂ ∈ S₀.toFinset.filter
          (fun τ => ({v, u₀} : Finset (Fin n)) ⊆ dTriFinset τ) := by
        rw [hPairEq]; simp
      rcases Finset.mem_filter.mp hτ₁_mem with ⟨hτ₁_fin, hsub₁⟩
      rcases Finset.mem_filter.mp hτ₂_mem with ⟨hτ₂_fin, hsub₂⟩
      have hτ₁ : τ₁ ∈ S₀ := List.mem_toFinset.mp hτ₁_fin
      have hτ₂ : τ₂ ∈ S₀ := List.mem_toFinset.mp hτ₂_fin
      have hq₀_in : (q₀, pos v) ∈ annDirEdges S := by
        by_contra hnot
        have hd₁ := (hSubIffDir τ₁ v u₀ hu₀_ne.symm).mp hsub₁
        have hd₂ := (hSubIffDir τ₂ v u₀ hu₀_ne.symm).mp hsub₂
        rw [hu₀_pos] at hd₁ hd₂
        have he₁ : (pos v, q₀) ∈ triEdges (Φ τ₁) := by
          rcases hd₁ with h | h
          · exact h
          · exact False.elim (hnot (List.mem_flatMap.mpr ⟨Φ τ₁, List.mem_map.mpr ⟨τ₁, hτ₁, rfl⟩, h⟩))
        have he₂ : (pos v, q₀) ∈ triEdges (Φ τ₂) := by
          rcases hd₂ with h | h
          · exact h
          · exact False.elim (hnot (List.mem_flatMap.mpr ⟨Φ τ₂, List.mem_map.mpr ⟨τ₂, hτ₂, rfl⟩, h⟩))
        exact hτ₁₂_ne (hDirUniqS0 τ₁ hτ₁ τ₂ hτ₂ (pos v, q₀) he₁ he₂)
      obtain ⟨l, hl_arr⟩ := (hInIff q₀).mp hq₀_in
      rw [hPerm₂.mem_iff, List.mem_map] at hl_arr
      rcases hl_arr with ⟨i, _, hi_eq⟩
      have hi_snd : us[i.val + 1]'(by omega) = us[0]'(by omega) := (Prod.mk.inj hi_eq).2
      have hi_idx : i.val + 1 = 0 := (List.Nodup.getElem_inj_iff hus_nodup).mp hi_snd
      omega

