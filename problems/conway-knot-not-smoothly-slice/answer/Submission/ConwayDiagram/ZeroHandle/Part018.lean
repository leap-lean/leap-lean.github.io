import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_hyperplane_staircase_refinement : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (K : ZHLoopMan3 N_base),
      IsValidZHLoopMan3 M_carr M_bdry K →
      ∀ (planes : List (Fin K.n → ℝ)),
        ∃ (K_cut : ZHLoopMan3 N_base)
          (ι_cut : (Fin K_cut.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
          (Ψ_cut : (Fin K.n → ℝ) → (Fin K_cut.n → ℝ)),
          IsZHCarrierManifoldRefinement M_carr M_bdry K K_cut ι_cut Ψ_cut ∧
          IsSignDefiniteOnPlanes (zhToDummyCombMan K) (zhToDummyCombMan K_cut) ι_cut planes :=
by
  have h_s1 :
      ∀ (N_base : ℕ) (W : ZHLoopMan3 N_base),
        (W.tets.map tetFinset).Nodup →
        (∀ t ∈ W.tets, (tetFinset t).card = 4) →
        (∀ v : Fin W.n,
          (∀ t ∈ W.tets, v ∈ tetFinset t →
            0 < det3Vec (W.starPos v t.2.1 - W.starPos v t.1)
              (W.starPos v t.2.2.1 - W.starPos v t.1)
              (W.starPos v t.2.2.2 - W.starPos v t.1)) ∧
          Set.InjOn (W.starGeom v) (W.closedStar v)) →
        ∀ t₁ ∈ W.tets, ∀ t₂ ∈ W.tets, t₁ ≠ t₂ → ∀ x y z : Fin W.n,
          ¬ (zhTetHasOrientedFace t₁ x y z = true ∧ zhTetHasOrientedFace t₂ x y z = true) := by
    intro N_base W hNodup hCard4 hStar t₁ ht₁ t₂ ht₂ hne x y z
    rintro ⟨hF₁, hF₂⟩
    have hFaceDet : ∀ (t : Fin W.n × Fin W.n × Fin W.n × Fin W.n),
        zhTetHasOrientedFace t x y z = true →
        ∃ d : Fin W.n, tetFinset t = {x, y, z, d} ∧
          ∀ P : Fin W.n → R3,
            det3Vec (P y - P x) (P z - P x) (P d - P x) =
              - det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1) := by
      rintro ⟨v₀, v₁, v₂, v₃⟩ hF
      simp only [zhTetHasOrientedFace, zhEvenCycle3, Bool.or_eq_true, decide_eq_true_eq] at hF
      rcases hF with ((h1 | h2) | h3) | h4
      · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        · refine ⟨v₀, ?_, fun P => ?_⟩
          · ext u; simp [tetFinset]; tauto
          · unfold det3Vec; simp only [PiLp.sub_apply]; ring
      · rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        · refine ⟨v₁, ?_, fun P => ?_⟩
          · ext u; simp [tetFinset]; tauto
          · unfold det3Vec; simp only [PiLp.sub_apply]; ring
      · rcases h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        · refine ⟨v₂, ?_, fun P => ?_⟩
          · ext u; simp [tetFinset]; tauto
          · unfold det3Vec; simp only [PiLp.sub_apply]; ring
      · rcases h4 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        · refine ⟨v₃, ?_, fun P => ?_⟩
          · ext u; simp [tetFinset]; tauto
          · unfold det3Vec; simp only [PiLp.sub_apply]; ring
    obtain ⟨d₁, hSet₁, hDet₁⟩ := hFaceDet t₁ hF₁
    obtain ⟨d₂, hSet₂, hDet₂⟩ := hFaceDet t₂ hF₂
    let P : Fin W.n → R3 := W.starPos x
    have hx₁ : x ∈ tetFinset t₁ := by rw [hSet₁]; simp
    have hx₂ : x ∈ tetFinset t₂ := by rw [hSet₂]; simp
    have hPos₁ := (hStar x).1 t₁ ht₁ hx₁
    have hPos₂ := (hStar x).1 t₂ ht₂ hx₂
    let D₁ : ℝ := det3Vec (P y - P x) (P z - P x) (P d₁ - P x)
    let D₂ : ℝ := det3Vec (P y - P x) (P z - P x) (P d₂ - P x)
    have hD₁ : D₁ < 0 := by dsimp [D₁, P]; rw [hDet₁ (W.starPos x)]; linarith
    have hD₂ : D₂ < 0 := by dsimp [D₂, P]; rw [hDet₂ (W.starPos x)]; linarith
    have hd₂_not_xyz : d₂ ∉ ({x, y, z} : Finset (Fin W.n)) := by
      intro hmem
      have hsub : tetFinset t₂ ⊆ ({x, y, z} : Finset (Fin W.n)) := by
        rw [hSet₂]
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hmem ⊢
        rcases hu with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact hmem
      have hcard_le : (tetFinset t₂).card ≤ ({x, y, z} : Finset (Fin W.n)).card :=
        Finset.card_le_card hsub
      have hcard3 : ({x, y, z} : Finset (Fin W.n)).card ≤ 3 := by
        calc ({x, y, z} : Finset (Fin W.n)).card
            ≤ ({y, z} : Finset (Fin W.n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({z} : Finset (Fin W.n)).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      have h4 := hCard4 t₂ ht₂
      omega
    have hd₁_ne_d₂ : d₁ ≠ d₂ := by
      rintro rfl
      have hTets_nodup : W.tets.Nodup := List.Nodup.of_map tetFinset hNodup
      have hSetEq : tetFinset t₁ = tetFinset t₂ := by rw [hSet₁, hSet₂]
      exact hne ((List.nodup_map_iff_inj_on hTets_nodup).mp hNodup t₁ ht₁ t₂ ht₂ hSetEq)
    have hd₂_not_t₁ : d₂ ∉ tetFinset t₁ := by
      rw [hSet₁]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd₂_not_xyz ⊢
      push_neg at hd₂_not_xyz ⊢
      exact ⟨hd₂_not_xyz.1, hd₂_not_xyz.2.1, hd₂_not_xyz.2.2, hd₁_ne_d₂.symm⟩
    let u : R3 := P y - P x
    let v : R3 := P z - P x
    let w₁ : R3 := P d₁ - P x
    let w₂ : R3 := P d₂ - P x
    have hD₁_ne : D₁ ≠ 0 := ne_of_lt hD₁
    let α : ℝ := det3Vec w₂ v w₁ / D₁
    let β : ℝ := det3Vec u w₂ w₁ / D₁
    let γ : ℝ := D₂ / D₁
    have hγ_pos : 0 < γ := div_pos_of_neg_of_neg hD₂ hD₁
    have hCramerGen : ∀ (a₁ a₂ a₃ b₀ : R3) (k : Fin 3),
        b₀.ofLp k * det3Vec a₁ a₂ a₃ =
          det3Vec b₀ a₂ a₃ * a₁.ofLp k + det3Vec a₁ b₀ a₃ * a₂.ofLp k + det3Vec a₁ a₂ b₀ * a₃.ofLp k := by
      intro a₁ a₂ a₃ b₀ k
      unfold det3Vec
      fin_cases k <;> dsimp <;> ring
    have hCramer : w₂ = α • u + β • v + γ • w₁ := by
      ext k
      have hPoly : w₂.ofLp k * D₁ =
          det3Vec w₂ v w₁ * u.ofLp k + det3Vec u w₂ w₁ * v.ofLp k + D₂ * w₁.ofLp k :=
        hCramerGen u v w₁ w₂ k
      change w₂.ofLp k = α * u.ofLp k + β * v.ofLp k + γ * w₁.ofLp k
      dsimp [α, β, γ]
      calc w₂.ofLp k = (w₂.ofLp k * D₁) / D₁ := (mul_div_cancel_right₀ _ hD₁_ne).symm
        _ = (det3Vec w₂ v w₁ * u.ofLp k + det3Vec u w₂ w₁ * v.ofLp k + D₂ * w₁.ofLp k) / D₁ := by
            rw [hPoly]
        _ = det3Vec w₂ v w₁ / D₁ * u.ofLp k + det3Vec u w₂ w₁ / D₁ * v.ofLp k + D₂ / D₁ * w₁.ofLp k := by
            ring
    let denom : ℝ := 12 * (1 + |α| + |β| + γ)
    have h_abs_α : 0 ≤ |α| := abs_nonneg α
    have h_abs_β : 0 ≤ |β| := abs_nonneg β
    have hdenom_pos : 0 < denom := by dsimp [denom]; linarith
    let δ : ℝ := 1 / denom
    have hδ_pos : 0 < δ := div_pos zero_lt_one hdenom_pos
    have hδ_mul : δ * denom = 1 := div_mul_cancel₀ 1 (ne_of_gt hdenom_pos)
    have hδ_le : δ ≤ 1 / 12 := by
      have : 12 * δ ≤ δ * denom := by dsimp [denom]; nlinarith
      linarith
    have hδα_abs : |δ * α| ≤ 1 / 12 := by
      rw [abs_mul, abs_of_pos hδ_pos]
      have : 12 * (δ * |α|) ≤ δ * denom := by dsimp [denom]; nlinarith
      linarith
    have hδβ_abs : |δ * β| ≤ 1 / 12 := by
      rw [abs_mul, abs_of_pos hδ_pos]
      have : 12 * (δ * |β|) ≤ δ * denom := by dsimp [denom]; nlinarith
      linarith
    have hδγ_pos : 0 < δ * γ := mul_pos hδ_pos hγ_pos
    have hδγ_le : δ * γ ≤ 1 / 12 := by
      have : 12 * (δ * γ) ≤ δ * denom := by dsimp [denom]; nlinarith
      linarith
    have hα_lo : -(1 / 12) ≤ δ * α := (abs_le.mp hδα_abs).1
    have hα_hi : δ * α ≤ 1 / 12 := (abs_le.mp hδα_abs).2
    have hβ_lo : -(1 / 12) ≤ δ * β := (abs_le.mp hδβ_abs).1
    have hβ_hi : δ * β ≤ 1 / 12 := (abs_le.mp hδβ_abs).2
    let q₂ : Fin W.n → ℝ :=
      (1 / 3 - δ) • Pi.single x 1 + (1 / 3 : ℝ) • Pi.single y 1 +
      (1 / 3 : ℝ) • Pi.single z 1 + δ • Pi.single d₂ 1
    let q₁ : Fin W.n → ℝ :=
      (1 / 3 - δ * (α + β + γ)) • Pi.single x 1 + (1 / 3 + δ * α) • Pi.single y 1 +
      (1 / 3 + δ * β) • Pi.single z 1 + (δ * γ) • Pi.single d₁ 1
    have hSingle_nonneg : ∀ (r i : Fin W.n), (0 : ℝ) ≤ (Pi.single r (1 : ℝ) : Fin W.n → ℝ) i := by
      intro r i
      by_cases h : i = r <;> simp [h]
    have hSingle_sum : ∀ (r : Fin W.n), ∑ i : Fin W.n, (Pi.single r (1 : ℝ) : Fin W.n → ℝ) i = 1 := by
      intro r
      simp
    have hStarGeom_single : ∀ (r : Fin W.n), W.starGeom x (Pi.single r 1) = P r := by
      intro r
      unfold ZHLoopMan3.starGeom
      rw [Finset.sum_eq_single r]
      · simp [P]
      · intro i _ hir; simp [hir]
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
    have hStarGeom_lin : ∀ (c₁ c₂ c₃ c₄ : ℝ) (r₁ r₂ r₃ r₄ : Fin W.n),
        W.starGeom x (c₁ • Pi.single r₁ 1 + c₂ • Pi.single r₂ 1 +
          c₃ • Pi.single r₃ 1 + c₄ • Pi.single r₄ 1) =
        c₁ • P r₁ + c₂ • P r₂ + c₃ • P r₃ + c₄ • P r₄ := by
      intro c₁ c₂ c₃ c₄ r₁ r₂ r₃ r₄
      unfold ZHLoopMan3.starGeom
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
        mul_smul, ← Finset.smul_sum]
      change c₁ • W.starGeom x (Pi.single r₁ 1) + c₂ • W.starGeom x (Pi.single r₂ 1) +
        c₃ • W.starGeom x (Pi.single r₃ 1) + c₄ • W.starGeom x (Pi.single r₄ 1) = _
      rw [hStarGeom_single, hStarGeom_single, hStarGeom_single, hStarGeom_single]
    have hq₂_star : q₂ ∈ W.closedStar x := by
      refine ⟨t₂, ht₂, hx₂, ?_, ?_, ?_⟩
      · intro i
        dsimp [q₂]
        have hc1 : 0 ≤ 1 / 3 - δ := by linarith
        have hc4 : 0 ≤ δ := le_of_lt hδ_pos
        exact add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg hc1 (hSingle_nonneg x i))
          (mul_nonneg (by norm_num) (hSingle_nonneg y i)))
          (mul_nonneg (by norm_num) (hSingle_nonneg z i)))
          (mul_nonneg hc4 (hSingle_nonneg d₂ i))
      · dsimp [q₂]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSingle_sum]
        ring
      · intro i hi
        rw [hSet₂] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        push_neg at hi
        dsimp [q₂]
        simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
    have hq₁_star : q₁ ∈ W.closedStar x := by
      refine ⟨t₁, ht₁, hx₁, ?_, ?_, ?_⟩
      · intro i
        dsimp [q₁]
        have hc1 : 0 ≤ 1 / 3 - δ * (α + β + γ) := by linarith
        have hc2 : 0 ≤ 1 / 3 + δ * α := by linarith
        have hc3 : 0 ≤ 1 / 3 + δ * β := by linarith
        have hc4 : 0 ≤ δ * γ := le_of_lt hδγ_pos
        exact add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg hc1 (hSingle_nonneg x i))
          (mul_nonneg hc2 (hSingle_nonneg y i)))
          (mul_nonneg hc3 (hSingle_nonneg z i)))
          (mul_nonneg hc4 (hSingle_nonneg d₁ i))
      · dsimp [q₁]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSingle_sum]
        ring
      · intro i hi
        rw [hSet₁] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        push_neg at hi
        dsimp [q₁]
        simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
    have hGeomEq : W.starGeom x q₁ = W.starGeom x q₂ := by
      dsimp [q₁, q₂]
      rw [hStarGeom_lin, hStarGeom_lin]
      have hPd₂ : P d₂ = P x + (α • (P y - P x) + β • (P z - P x) + γ • (P d₁ - P x)) := by
        calc P d₂ = P x + w₂ := by dsimp [w₂]; abel
          _ = P x + (α • u + β • v + γ • w₁) := by rw [hCramer]
      rw [hPd₂]
      ext k
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hqEq : q₁ = q₂ := (hStar x).2 hq₁_star hq₂_star hGeomEq
    have hq₁_d₂ : q₁ d₂ = 0 := by
      rw [hSet₁] at hd₂_not_t₁
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd₂_not_t₁
      dsimp [q₁]
      simp [hd₂_not_t₁.1, hd₂_not_t₁.2.1, hd₂_not_t₁.2.2.1, hd₂_not_t₁.2.2.2]
    have hq₂_d₂ : q₂ d₂ = δ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd₂_not_xyz
      push_neg at hd₂_not_xyz
      dsimp [q₂]
      simp [hd₂_not_xyz.1, hd₂_not_xyz.2.1, hd₂_not_xyz.2.2]
    rw [hqEq, hq₂_d₂] at hq₁_d₂
    linarith
  have h_s2 :
      ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (K : ZHLoopMan3 N_base),
        IsValidZHLoopMan3 M_carr M_bdry K →
        ∀ (a b : Fin K.n) (lam : ℝ),
          a ≠ b → K.isSimplexOf {a, b} → 0 < lam → lam < 1 →
          let K' := zhStellarBisectMan K a b lam
          let ι := zhStellarBisectIncl K a b lam
          let Ψ := zhStellarBisectInv K a b lam
          K'.tets ≠ [] ∧
          (K'.tets.map tetFinset).Nodup ∧
          (∀ t' ∈ K'.tets, (tetFinset t').card = 4) ∧
          (∀ v : Fin K'.n, ∃ t' ∈ K'.tets, v ∈ tetFinset t') ∧
          (∀ v : Fin K'.n,
            (∀ t' ∈ K'.tets, v ∈ tetFinset t' →
              0 < det3Vec (K'.starPos v t'.2.1 - K'.starPos v t'.1)
                (K'.starPos v t'.2.2.1 - K'.starPos v t'.1)
                (K'.starPos v t'.2.2.2 - K'.starPos v t'.1)) ∧
            Set.InjOn (K'.starGeom v) (K'.closedStar v)) ∧
          IsPreconnected K'.carrier ∧
          Set.MapsTo K'.baseMap K'.carrier M_carr ∧
          Set.MapsTo ι K'.carrier K.carrier ∧
          Set.MapsTo Ψ K.carrier K'.carrier ∧
          (∀ w ∈ K'.carrier, Ψ (ι w) = w) ∧
          (∀ z ∈ K.carrier, ι (Ψ z) = z) ∧
          (∀ w : Fin K'.n → ℝ, K.baseMap (ι w) = K'.baseMap w) ∧
          (∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
            ι '' (simplexCarrier K'.n (tetFinset t')) ⊆ simplexCarrier K.n (tetFinset t)) ∧
          (∀ i : Fin K.n, ι (Pi.single i.castSucc 1) = Pi.single i 1) ∧
          ι (Pi.single (Fin.last K.n) 1) = lam • Pi.single a 1 + (1 - lam) • Pi.single b 1 ∧
          ¬ K'.isSimplexOf {a.castSucc, b.castSucc} ∧
          (∀ u v : Fin K.n, K'.isSimplexOf {u.castSucc, v.castSucc} → K.isSimplexOf {u, v}) := by
    clear h_s1
    intro N_base M_carr M_bdry K hValid a b lam hab hEdge hlam0 hlam1
    rcases hValid with ⟨hTets_ne, hNodup, hCard4, hVertCov, _, hStarK, _, _, _, hPreconnK, hBaseMapsK, _⟩
    let K' := zhStellarBisectMan K a b lam
    let ι := zhStellarBisectIncl K a b lam
    let Ψ := zhStellarBisectInv K a b lam
    let m : Fin (K.n + 1) := Fin.last K.n
    have h1mlam_pos : 0 < 1 - lam := by linarith
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
    have h1mlam_ne : 1 - lam ≠ 0 := ne_of_gt h1mlam_pos
    have hPhi_inj : ∀ oldV : Fin K.n, Function.Injective (phiBisect oldV) := by
      intro oldV u₁ u₂ hEq
      unfold phiBisect at hEq
      split_ifs at hEq with h1 h2
      · rw [h1, h2]
      · exact False.elim ((Fin.castSucc_ne_last u₂) hEq.symm)
      · exact False.elim ((Fin.castSucc_ne_last u₁) hEq)
      · exact Fin.castSucc_injective K.n hEq
    have hTetMap : ∀ {n₂ : ℕ} (φ : Fin K.n → Fin n₂) (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        tetFinset (mapTet4 φ t) = (tetFinset t).image φ := by
      intro n₂ φ t
      ext u
      simp [tetFinset, mapTet4]
    have hEmit_cases : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n}
        {t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)},
        t' ∈ stellarBisectEmitTet a b t →
        ((a ∈ tetFinset t ∧ b ∈ tetFinset t) ∧
          (t' = mapTet4 (phiBisect b) t ∨ t' = mapTet4 (phiBisect a) t)) ∨
        (¬ (a ∈ tetFinset t ∧ b ∈ tetFinset t) ∧ t' = mapTet4 Fin.castSucc t) := by
      intro t t' ht'
      unfold stellarBisectEmitTet at ht'
      by_cases hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t
      · simp only [decide_eq_true hSplit, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'
        exact Or.inl ⟨hSplit, ht'⟩
      · simp only [decide_eq_false hSplit, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at ht'
        exact Or.inr ⟨hSplit, ht'⟩
    have hCast_mem_parent : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n}
        {t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)} (i : Fin K.n),
        t' ∈ stellarBisectEmitTet a b t → i.castSucc ∈ tetFinset t' → i ∈ tetFinset t := by
      intro t t' i ht' hi
      rcases hEmit_cases ht' with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩
      · rw [hTetMap] at hi
        rcases Finset.mem_image.mp hi with ⟨u, hu, hEq⟩
        unfold phiBisect at hEq
        split_ifs at hEq with hub
        · exact False.elim ((Fin.castSucc_ne_last i) hEq.symm)
        · rwa [← Fin.castSucc_injective K.n hEq]
      · rw [hTetMap] at hi
        rcases Finset.mem_image.mp hi with ⟨u, hu, hEq⟩
        unfold phiBisect at hEq
        split_ifs at hEq with hua
        · exact False.elim ((Fin.castSucc_ne_last i) hEq.symm)
        · rwa [← Fin.castSucc_injective K.n hEq]
      · rw [hTetMap] at hi
        rcases Finset.mem_image.mp hi with ⟨u, hu, hEq⟩
        rwa [← Fin.castSucc_injective K.n hEq]
    have hLast_mem_parent : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n}
        {t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)},
        t' ∈ stellarBisectEmitTet a b t → m ∈ tetFinset t' →
        a ∈ tetFinset t ∧ b ∈ tetFinset t := by
      intro t t' ht' hm
      rcases hEmit_cases ht' with ⟨hSplit, _⟩ | ⟨_, rfl⟩
      · exact hSplit
      · rw [hTetMap] at hm
        rcases Finset.mem_image.mp hm with ⟨u, _, hEq⟩
        exact False.elim ((Fin.castSucc_ne_last u) hEq)
    have hNotBothAB : ∀ {t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)},
        t' ∈ K'.tets → ¬ (a.castSucc ∈ tetFinset t' ∧ b.castSucc ∈ tetFinset t') := by
      rintro t' ht' ⟨ha', hb'⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, _, ht'_em⟩
      rcases hEmit_cases ht'_em with ⟨_, rfl | rfl⟩ | ⟨hNotSplit, rfl⟩
      · rw [hTetMap] at hb'
        rcases Finset.mem_image.mp hb' with ⟨u, _, hEq⟩
        unfold phiBisect at hEq
        split_ifs at hEq with hub
        · exact (Fin.castSucc_ne_last b) hEq.symm
        · exact hub (Fin.castSucc_injective K.n hEq)
      · rw [hTetMap] at ha'
        rcases Finset.mem_image.mp ha' with ⟨u, _, hEq⟩
        unfold phiBisect at hEq
        split_ifs at hEq with hua
        · exact (Fin.castSucc_ne_last a) hEq.symm
        · exact hua (Fin.castSucc_injective K.n hEq)
      · refine hNotSplit ⟨?_, ?_⟩
        · rw [hTetMap] at ha'
          rcases Finset.mem_image.mp ha' with ⟨u, hu, hEq⟩
          rwa [← Fin.castSucc_injective K.n hEq]
        · rw [hTetMap] at hb'
          rcases Finset.mem_image.mp hb' with ⟨u, hu, hEq⟩
          rwa [← Fin.castSucc_injective K.n hEq]
    have hK'_ne : K'.tets ≠ [] := by
      obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil K.tets hTets_ne
      have hEmit_ne : stellarBisectEmitTet a b t₀ ≠ [] := by
        unfold stellarBisectEmitTet
        split_ifs <;> simp
      obtain ⟨t'₀, ht'₀⟩ := List.exists_mem_of_ne_nil _ hEmit_ne
      exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨t₀, ht₀, ht'₀⟩)
    have hK'_nodup : (K'.tets.map tetFinset).Nodup := by
      let recoverParent : Finset (Fin (K.n + 1)) → Finset (Fin K.n) := fun S' =>
        if m ∈ S' then Finset.univ.filter (fun i => i.castSucc ∈ S') ∪ {a, b}
        else Finset.univ.filter (fun i => i.castSucc ∈ S')
      have hRecover : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
          (S' : Finset (Fin (K.n + 1))),
          S' ∈ (stellarBisectEmitTet a b t).map tetFinset →
          recoverParent S' = tetFinset t := by
        intro t S' hS'
        rcases List.mem_map.mp hS' with ⟨t', ht', rfl⟩
        rcases hEmit_cases ht' with ⟨⟨ha_t, hb_t⟩, rfl | rfl⟩ | ⟨_, rfl⟩
        · have hm_in : m ∈ tetFinset (mapTet4 (phiBisect b) t) := by
            rw [hTetMap]
            exact Finset.mem_image.mpr ⟨b, hb_t, by simp [phiBisect, m]⟩
          dsimp [recoverParent]
          rw [if_pos hm_in]
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, hTetMap, Finset.mem_image]
          constructor
          · rintro (⟨u, hu, hEq⟩ | rfl | rfl)
            · unfold phiBisect at hEq
              split_ifs at hEq with hub
              · exact False.elim ((Fin.castSucc_ne_last i) hEq.symm)
              · rwa [← Fin.castSucc_injective K.n hEq]
            · exact ha_t
            · exact hb_t
          · intro hi
            by_cases hib : i = b
            · exact Or.inr (Or.inr hib)
            · exact Or.inl ⟨i, hi, by simp [phiBisect, hib]⟩
        · have hm_in : m ∈ tetFinset (mapTet4 (phiBisect a) t) := by
            rw [hTetMap]
            exact Finset.mem_image.mpr ⟨a, ha_t, by simp [phiBisect, m]⟩
          dsimp [recoverParent]
          rw [if_pos hm_in]
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, hTetMap, Finset.mem_image]
          constructor
          · rintro (⟨u, hu, hEq⟩ | rfl | rfl)
            · unfold phiBisect at hEq
              split_ifs at hEq with hua
              · exact False.elim ((Fin.castSucc_ne_last i) hEq.symm)
              · rwa [← Fin.castSucc_injective K.n hEq]
            · exact ha_t
            · exact hb_t
          · intro hi
            by_cases hia : i = a
            · exact Or.inr (Or.inl hia)
            · exact Or.inl ⟨i, hi, by simp [phiBisect, hia]⟩
        · have hm_not : m ∉ tetFinset (mapTet4 Fin.castSucc t) := by
            rw [hTetMap]
            intro hm_img
            rcases Finset.mem_image.mp hm_img with ⟨u, _, hEq⟩
            exact (Fin.castSucc_ne_last u) hEq
          dsimp [recoverParent]
          rw [if_neg hm_not]
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hTetMap, Finset.mem_image,
            Fin.castSucc_inj, exists_eq_right]
      change ((K.tets.flatMap (stellarBisectEmitTet a b)).map tetFinset).Nodup
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro t _
        unfold stellarBisectEmitTet
        split_ifs with hSplit
        · obtain ⟨ha_t, _⟩ := of_decide_eq_true hSplit
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
            List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, and_true]
          intro hEq
          have ha_in : a.castSucc ∈ tetFinset (mapTet4 (phiBisect b) t) := by
            rw [hTetMap]
            exact Finset.mem_image.mpr ⟨a, ha_t, by simp [phiBisect, hab]⟩
          rw [hEq, hTetMap] at ha_in
          rcases Finset.mem_image.mp ha_in with ⟨u, _, hEq_u⟩
          unfold phiBisect at hEq_u
          split_ifs at hEq_u with hua
          · exact (Fin.castSucc_ne_last a) hEq_u.symm
          · exact hua (Fin.castSucc_injective K.n hEq_u)
        · simp
      · have hTets_nodup : K.tets.Nodup := List.Nodup.of_map tetFinset hNodup
        have hInjOn := (List.nodup_map_iff_inj_on hTets_nodup).mp hNodup
        refine List.Nodup.pairwise_of_set_pairwise hTets_nodup ?_
        intro t₁ ht₁ t₂ ht₂ hne S' hS₁ hS₂
        have hEq : tetFinset t₁ = tetFinset t₂ := by
          rw [← hRecover t₁ S' hS₁, ← hRecover t₂ S' hS₂]
        exact hne (hInjOn t₁ ht₁ t₂ ht₂ hEq)
    have hK'_card4 : ∀ t' ∈ K'.tets, (tetFinset t').card = 4 := by
      intro t' ht'
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
      rcases hEmit_cases ht'_em with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩
      · rw [hTetMap, Finset.card_image_of_injective _ (hPhi_inj b)]; exact hCard4 t ht
      · rw [hTetMap, Finset.card_image_of_injective _ (hPhi_inj a)]; exact hCard4 t ht
      · rw [hTetMap, Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)]; exact hCard4 t ht
    have hK'_vertCov : ∀ v : Fin K'.n, ∃ t' ∈ K'.tets, v ∈ tetFinset t' := by
      intro v
      refine Fin.lastCases ?_ ?_ v
      · obtain ⟨_, t₀, ht₀, hab_sub⟩ := hEdge
        have ha₀ : a ∈ tetFinset t₀ := hab_sub (by simp)
        have hb₀ : b ∈ tetFinset t₀ := hab_sub (by simp)
        refine ⟨mapTet4 (phiBisect b) t₀, List.mem_flatMap.mpr ⟨t₀, ht₀, ?_⟩, ?_⟩
        · unfold stellarBisectEmitTet
          rw [if_pos (decide_eq_true ⟨ha₀, hb₀⟩)]
          simp
        · rw [hTetMap]
          exact Finset.mem_image.mpr ⟨b, hb₀, by simp [phiBisect]⟩
      · intro i
        obtain ⟨t, ht, hi⟩ := hVertCov i
        by_cases hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t
        · by_cases hib : i = b
          · subst hib
            refine ⟨mapTet4 (phiBisect a) t, List.mem_flatMap.mpr ⟨t, ht, ?_⟩, ?_⟩
            · unfold stellarBisectEmitTet
              rw [if_pos (decide_eq_true hSplit)]
              simp
            · rw [hTetMap]
              exact Finset.mem_image.mpr ⟨i, hi, by simp [phiBisect, hab.symm]⟩
          · refine ⟨mapTet4 (phiBisect b) t, List.mem_flatMap.mpr ⟨t, ht, ?_⟩, ?_⟩
            · unfold stellarBisectEmitTet
              rw [if_pos (decide_eq_true hSplit)]
              simp
            · rw [hTetMap]
              exact Finset.mem_image.mpr ⟨i, hi, by simp [phiBisect, hib]⟩
        · refine ⟨mapTet4 Fin.castSucc t, List.mem_flatMap.mpr ⟨t, ht, ?_⟩, ?_⟩
          · unfold stellarBisectEmitTet
            rw [if_neg (by simpa using hSplit)]
            simp
          · rw [hTetMap]
            exact Finset.mem_image_of_mem _ hi
    let c : Fin K.n → ℝ := fun i => if i = a then lam else if i = b then 1 - lam else 0
    have hc_nonneg : ∀ i : Fin K.n, 0 ≤ c i := by
      intro i
      dsimp [c]
      split_ifs <;> linarith
    have hc_sum : ∑ i : Fin K.n, c i = 1 := by
      calc ∑ i : Fin K.n, c i
          = ∑ i : Fin K.n, ((if i = a then lam else 0) + (if i = b then 1 - lam else 0)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [c]
            by_cases hia : i = a
            · subst hia; simp [hab]
            · simp [hia]
        _ = (∑ i : Fin K.n, if i = a then lam else 0) +
            (∑ i : Fin K.n, if i = b then 1 - lam else 0) := Finset.sum_add_distrib
        _ = lam + (1 - lam) := by simp
        _ = 1 := by ring
    have hIota_cast : ∀ i : Fin K.n, ι (Pi.single i.castSucc 1) = Pi.single i 1 := by
      intro i
      ext j
      change (Pi.single i.castSucc (1 : ℝ) : Fin (K.n + 1) → ℝ) j.castSucc +
        (Pi.single i.castSucc (1 : ℝ) : Fin (K.n + 1) → ℝ) m * c j =
        (Pi.single i (1 : ℝ) : Fin K.n → ℝ) j
      have hm_zero : (Pi.single i.castSucc (1 : ℝ) : Fin (K.n + 1) → ℝ) m = 0 :=
        Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm _
      rw [hm_zero, zero_mul, add_zero]
      by_cases hij : j = i
      · subst hij; simp
      · rw [Pi.single_eq_of_ne (fun h => hij (Fin.castSucc_injective K.n h)),
            Pi.single_eq_of_ne hij]
    have hIota_last : ι (Pi.single m 1) = lam • Pi.single a 1 + (1 - lam) • Pi.single b 1 := by
      ext j
      change (Pi.single m (1 : ℝ) : Fin (K.n + 1) → ℝ) j.castSucc +
        (Pi.single m (1 : ℝ) : Fin (K.n + 1) → ℝ) m * c j =
        lam * (Pi.single a (1 : ℝ) : Fin K.n → ℝ) j +
        (1 - lam) * (Pi.single b (1 : ℝ) : Fin K.n → ℝ) j
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last j) _, Pi.single_eq_same, zero_add, one_mul]
      dsimp [c]
      by_cases hja : j = a
      · subst hja; simp [hab.symm]
      · by_cases hjb : j = b
        · subst hjb; simp [hja]
        · simp [hja, hjb]
    have hBaseMap_eq : ∀ w : Fin K'.n → ℝ, K.baseMap (ι w) = K'.baseMap w := by
      intro w
      unfold ZHLoopMan3.baseMap
      change ∑ i : Fin K.n, (w i.castSucc + w m * c i) • K.baseVert i =
        ∑ u : Fin (K.n + 1), w u • zhStellarBisectBaseVert K a b lam u
      rw [Fin.sum_univ_castSucc]
      simp only [zhStellarBisectBaseVert, Fin.lastCases_castSucc, Fin.lastCases_last, add_smul,
        Finset.sum_add_distrib]
      congr 1
      calc ∑ i : Fin K.n, (w m * c i) • K.baseVert i
          = ∑ i : Fin K.n, ((if i = a then w m * lam else 0) • K.baseVert i +
              (if i = b then w m * (1 - lam) else 0) • K.baseVert i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [c]
            by_cases hia : i = a
            · subst hia; simp [hab]
            · by_cases hib : i = b
              · subst hib; simp [hia]
              · simp [hia, hib]
        _ = (∑ i : Fin K.n, (if i = a then w m * lam else 0) • K.baseVert i) +
            (∑ i : Fin K.n, (if i = b then w m * (1 - lam) else 0) • K.baseVert i) :=
            Finset.sum_add_distrib
        _ = (w m * lam) • K.baseVert a + (w m * (1 - lam)) • K.baseVert b := by
            rw [Finset.sum_eq_single a (fun i _ hia => by simp [hia]) (fun ha => False.elim (ha (Finset.mem_univ a))),
                Finset.sum_eq_single b (fun i _ hib => by simp [hib]) (fun hb => False.elim (hb (Finset.mem_univ b)))]
            simp
        _ = w m • (lam • K.baseVert a + (1 - lam) • K.baseVert b) := by
            rw [smul_add, mul_smul, mul_smul]
    have hStarGeom_eq : ∀ (v : Fin K'.n) (w : Fin K'.n → ℝ),
        K.starGeom (zhBisectAnchor a v) (ι w) = K'.starGeom v w := by
      intro v w
      let v₀ := zhBisectAnchor a v
      unfold ZHLoopMan3.starGeom
      change ∑ i : Fin K.n, (w i.castSucc + w m * c i) • K.starPos v₀ i =
        ∑ u : Fin (K.n + 1), w u • zhStellarBisectStarPos K a b lam v u
      rw [Fin.sum_univ_castSucc]
      simp only [zhStellarBisectStarPos, Fin.lastCases_castSucc, Fin.lastCases_last, add_smul,
        Finset.sum_add_distrib]
      congr 1
      calc ∑ i : Fin K.n, (w m * c i) • K.starPos v₀ i
          = ∑ i : Fin K.n, ((if i = a then w m * lam else 0) • K.starPos v₀ i +
              (if i = b then w m * (1 - lam) else 0) • K.starPos v₀ i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [c]
            by_cases hia : i = a
            · subst hia; simp [hab]
            · by_cases hib : i = b
              · subst hib; simp [hia]
              · simp [hia, hib]
        _ = (∑ i : Fin K.n, (if i = a then w m * lam else 0) • K.starPos v₀ i) +
            (∑ i : Fin K.n, (if i = b then w m * (1 - lam) else 0) • K.starPos v₀ i) :=
            Finset.sum_add_distrib
        _ = (w m * lam) • K.starPos v₀ a + (w m * (1 - lam)) • K.starPos v₀ b := by
            rw [Finset.sum_eq_single a (fun i _ hia => by simp [hia]) (fun ha => False.elim (ha (Finset.mem_univ a))),
                Finset.sum_eq_single b (fun i _ hib => by simp [hib]) (fun hb => False.elim (hb (Finset.mem_univ b)))]
            simp
        _ = w m • (lam • K.starPos v₀ a + (1 - lam) • K.starPos v₀ b) := by
            rw [smul_add, mul_smul, mul_smul]
    have hSimp_emit : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n}
        {t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)}
        {w : Fin K'.n → ℝ},
        t' ∈ stellarBisectEmitTet a b t →
        w ∈ simplexCarrier K'.n (tetFinset t') →
        ι w ∈ simplexCarrier K.n (tetFinset t) := by
      intro t t' w ht' ⟨hw_nonneg, hw_sum, hw_supp⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        exact add_nonneg (hw_nonneg i.castSucc) (mul_nonneg (hw_nonneg m) (hc_nonneg i))
      · calc ∑ i : Fin K.n, ι w i
            = (∑ i : Fin K.n, w i.castSucc) + w m * (∑ i : Fin K.n, c i) := by
              change ∑ i : Fin K.n, (w i.castSucc + w m * c i) = _
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = (∑ i : Fin K.n, w i.castSucc) + w m := by rw [hc_sum, mul_one]
          _ = ∑ u : Fin (K.n + 1), w u := (Fin.sum_univ_castSucc w).symm
          _ = 1 := hw_sum
      · intro i hi_not
        have hcast_not : i.castSucc ∉ tetFinset t' :=
          fun h_in => hi_not (hCast_mem_parent i ht' h_in)
        have hwi : w i.castSucc = 0 := hw_supp i.castSucc hcast_not
        have hwm_ci : w m * c i = 0 := by
          by_cases hm_in : m ∈ tetFinset t'
          · obtain ⟨ha_t, hb_t⟩ := hLast_mem_parent ht' hm_in
            have hia : i ≠ a := fun h => hi_not (h ▸ ha_t)
            have hib : i ≠ b := fun h => hi_not (h ▸ hb_t)
            have hci : c i = 0 := by dsimp [c]; simp [hia, hib]
            rw [hci, mul_zero]
          · rw [hw_supp m hm_in, zero_mul]
        change w i.castSucc + w m * c i = 0
        rw [hwi, hwm_ci, add_zero]
    have hSimp_sub : ∀ t' ∈ K'.tets, ∃ t ∈ K.tets,
        ι '' (simplexCarrier K'.n (tetFinset t')) ⊆ simplexCarrier K.n (tetFinset t) := by
      intro t' ht'
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
      refine ⟨t, ht, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hSimp_emit ht'_em hw
    have hMaps_iota : Set.MapsTo ι K'.carrier K.carrier := by
      rintro w ⟨t', ht', hw⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
      exact ⟨t, ht, hSimp_emit ht'_em hw⟩
    have hMaps_baseK' : Set.MapsTo K'.baseMap K'.carrier M_carr := by
      intro w hw
      rw [← hBaseMap_eq w]
      exact hBaseMapsK (hMaps_iota hw)
    have hRight_inv_all : ∀ z : Fin K.n → ℝ, ι (Ψ z) = z := by
      intro z
      ext i
      let theta : ℝ := max 0 (min (z a / lam) (z b / (1 - lam)))
      change (Ψ z) i.castSucc + (Ψ z) m * c i = z i
      have h1 : (Ψ z) i.castSucc = z i - c i * theta := by
        simp [Ψ, zhStellarBisectInv, Fin.lastCases_castSucc, c, theta]
      have h2 : (Ψ z) m = theta := by
        simp [Ψ, zhStellarBisectInv, Fin.lastCases_last, m, theta]
      rw [h1, h2]
      ring
    have hMaps_psi : Set.MapsTo Ψ K.carrier K'.carrier := by
      rintro z ⟨t, ht, ⟨hz_nonneg, hz_sum, hz_supp⟩⟩
      let theta : ℝ := max 0 (min (z a / lam) (z b / (1 - lam)))
      have hza_div : 0 ≤ z a / lam := div_nonneg (hz_nonneg a) (le_of_lt hlam0)
      have hzb_div : 0 ≤ z b / (1 - lam) := div_nonneg (hz_nonneg b) (le_of_lt h1mlam_pos)
      have hmin_nonneg : 0 ≤ min (z a / lam) (z b / (1 - lam)) := le_min hza_div hzb_div
      have htheta_eq : theta = min (z a / lam) (z b / (1 - lam)) := max_eq_right hmin_nonneg
      have htheta_nonneg : 0 ≤ theta := by linarith
      have htheta_le_a : lam * theta ≤ z a := by
        rw [htheta_eq]
        have h1 : min (z a / lam) (z b / (1 - lam)) ≤ z a / lam := min_le_left _ _
        calc lam * min (z a / lam) (z b / (1 - lam))
            ≤ lam * (z a / lam) := mul_le_mul_of_nonneg_left h1 (le_of_lt hlam0)
          _ = z a := mul_div_cancel₀ _ hlam_ne
      have htheta_le_b : (1 - lam) * theta ≤ z b := by
        rw [htheta_eq]
        have h1 : min (z a / lam) (z b / (1 - lam)) ≤ z b / (1 - lam) := min_le_right _ _
        calc (1 - lam) * min (z a / lam) (z b / (1 - lam))
            ≤ (1 - lam) * (z b / (1 - lam)) := mul_le_mul_of_nonneg_left h1 (le_of_lt h1mlam_pos)
          _ = z b := mul_div_cancel₀ _ h1mlam_ne
      have hPsi_cast : ∀ i : Fin K.n, Ψ z i.castSucc = z i - c i * theta := fun i => by
        simp [Ψ, zhStellarBisectInv, Fin.lastCases_castSucc, c, theta]
      have hPsi_last : Ψ z (Fin.last K.n) = theta := by
        simp [Ψ, zhStellarBisectInv, Fin.lastCases_last, theta]
      have hPsi_nonneg : ∀ u : Fin (K.n + 1), 0 ≤ Ψ z u := by
        intro u
        refine Fin.lastCases ?_ ?_ u
        · rw [hPsi_last]; exact htheta_nonneg
        · intro i
          rw [hPsi_cast i]
          dsimp [c]
          by_cases hia : i = a
          · subst i; simp only [↓reduceIte]; linarith
          · by_cases hib : i = b
            · subst i; simp only [hia, ↓reduceIte]; linarith
            · simp only [hia, hib, ↓reduceIte, zero_mul, sub_zero]; exact hz_nonneg i
      have hPsi_sum : ∑ u : Fin (K.n + 1), Ψ z u = 1 := by
        rw [Fin.sum_univ_castSucc]
        simp only [hPsi_cast, hPsi_last, sub_eq_add_neg, Finset.sum_add_distrib,
          Finset.sum_neg_distrib, ← Finset.sum_mul, hz_sum, hc_sum, one_mul]
        ring
      by_cases hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t
      · rcases le_total (z a / lam) (z b / (1 - lam)) with hle_ab | hle_ba
        · refine ⟨mapTet4 (phiBisect a) t, List.mem_flatMap.mpr ⟨t, ht, ?_⟩,
            hPsi_nonneg, hPsi_sum, ?_⟩
          · unfold stellarBisectEmitTet
            rw [if_pos (decide_eq_true hSplit)]
            simp
          · intro u
            refine Fin.lastCases ?_ ?_ u
            · intro hu_not
              exfalso
              apply hu_not
              rw [hTetMap]
              exact Finset.mem_image.mpr ⟨a, hSplit.1, by simp [phiBisect]⟩
            · intro i hu_not
              rw [hPsi_cast i]
              by_cases hia : i = a
              · subst i
                have hth : theta = z a / lam := by rw [htheta_eq, min_eq_left hle_ab]
                dsimp [c]
                simp only [↓reduceIte, hth, mul_div_cancel₀ _ hlam_ne, sub_self]
              · have hi_not : i ∉ tetFinset t := by
                  intro hi_in
                  apply hu_not
                  rw [hTetMap]
                  exact Finset.mem_image.mpr ⟨i, hi_in, by simp [phiBisect, hia]⟩
                have hzi : z i = 0 := hz_supp i hi_not
                have hle1 : 0 ≤ z i - c i * theta := by rw [← hPsi_cast i]; exact hPsi_nonneg i.castSucc
                have hle2 : z i - c i * theta ≤ z i :=
                  sub_le_self _ (mul_nonneg (hc_nonneg i) htheta_nonneg)
                linarith
        · refine ⟨mapTet4 (phiBisect b) t, List.mem_flatMap.mpr ⟨t, ht, ?_⟩,
            hPsi_nonneg, hPsi_sum, ?_⟩
          · unfold stellarBisectEmitTet
            rw [if_pos (decide_eq_true hSplit)]
            simp
          · intro u
            refine Fin.lastCases ?_ ?_ u
            · intro hu_not
              exfalso
              apply hu_not
              rw [hTetMap]
              exact Finset.mem_image.mpr ⟨b, hSplit.2, by simp [phiBisect]⟩
            · intro i hu_not
              rw [hPsi_cast i]
              by_cases hib : i = b
              · subst i
                have hth : theta = z b / (1 - lam) := by rw [htheta_eq, min_eq_right hle_ba]
                dsimp [c]
                simp only [hab.symm, ↓reduceIte, hth, mul_div_cancel₀ _ h1mlam_ne, sub_self]
              · have hi_not : i ∉ tetFinset t := by
                  intro hi_in
                  apply hu_not
                  rw [hTetMap]
                  exact Finset.mem_image.mpr ⟨i, hi_in, by simp [phiBisect, hib]⟩
                have hzi : z i = 0 := hz_supp i hi_not
                have hle1 : 0 ≤ z i - c i * theta := by rw [← hPsi_cast i]; exact hPsi_nonneg i.castSucc
                have hle2 : z i - c i * theta ≤ z i :=
                  sub_le_self _ (mul_nonneg (hc_nonneg i) htheta_nonneg)
                linarith
      · have htheta_zero : theta = 0 := by
          rw [htheta_eq]
          by_cases ha_in : a ∈ tetFinset t
          · have hb_not : b ∉ tetFinset t := fun hb_in => hSplit ⟨ha_in, hb_in⟩
            have hzb : z b = 0 := hz_supp b hb_not
            have : min (z a / lam) (z b / (1 - lam)) ≤ 0 := by
              rw [hzb, zero_div]; exact min_le_right _ _
            linarith
          · have hza : z a = 0 := hz_supp a ha_in
            have : min (z a / lam) (z b / (1 - lam)) ≤ 0 := by
              rw [hza, zero_div]; exact min_le_left _ _
            linarith
        refine ⟨mapTet4 Fin.castSucc t, List.mem_flatMap.mpr ⟨t, ht, ?_⟩,
          hPsi_nonneg, hPsi_sum, ?_⟩
        · unfold stellarBisectEmitTet
          rw [if_neg (by simpa using hSplit)]
          simp
        · intro u
          refine Fin.lastCases ?_ ?_ u
          · intro _; rw [hPsi_last]; exact htheta_zero
          · intro i hu_not
            have hi_not : i ∉ tetFinset t := by
              intro hi_in
              apply hu_not
              rw [hTetMap]
              exact Finset.mem_image_of_mem Fin.castSucc hi_in
            rw [hPsi_cast i, htheta_zero, mul_zero, sub_zero]
            exact hz_supp i hi_not
    have hLeft_inv : ∀ w ∈ K'.carrier, Ψ (ι w) = w := by
      rintro w ⟨t', ht', ⟨hw_nonneg, _, hw_supp⟩⟩
      have hZeroAB : w a.castSucc = 0 ∨ w b.castSucc = 0 := by
        by_cases ha' : a.castSucc ∈ tetFinset t'
        · have hb' : b.castSucc ∉ tetFinset t' := fun hb_in => hNotBothAB ht' ⟨ha', hb_in⟩
          exact Or.inr (hw_supp b.castSucc hb')
        · exact Or.inl (hw_supp a.castSucc ha')
      have hIota_a : (ι w) a / lam = w a.castSucc / lam + w m := by
        change (w a.castSucc + w m * c a) / lam = _
        dsimp [c]
        simp only [↓reduceIte]
        field_simp [hlam_ne]
      have hIota_b : (ι w) b / (1 - lam) = w b.castSucc / (1 - lam) + w m := by
        change (w b.castSucc + w m * c b) / (1 - lam) = _
        dsimp [c]
        simp only [hab.symm, ↓reduceIte]
        field_simp [h1mlam_ne]
      have hMin_eq : min ((ι w) a / lam) ((ι w) b / (1 - lam)) = w m := by
        rw [hIota_a, hIota_b]
        have hwa_div : 0 ≤ w a.castSucc / lam := div_nonneg (hw_nonneg _) (le_of_lt hlam0)
        have hwb_div : 0 ≤ w b.castSucc / (1 - lam) := div_nonneg (hw_nonneg _) (le_of_lt h1mlam_pos)
        rcases hZeroAB with hwa0 | hwb0
        · rw [hwa0, zero_div, zero_add]
          exact min_eq_left (by linarith)
        · rw [hwb0, zero_div, zero_add]
          exact min_eq_right (by linarith)
      have hTheta_eq : max (0 : ℝ) (min ((ι w) a / lam) ((ι w) b / (1 - lam))) = w m := by
        rw [hMin_eq]
        exact max_eq_right (hw_nonneg m)
      ext u
      refine Fin.lastCases ?_ ?_ u
      · simpa [Ψ, zhStellarBisectInv, Fin.lastCases_last, m] using hTheta_eq
      · intro i
        have hCast : Ψ (ι w) i.castSucc =
            (ι w) i - c i * max (0 : ℝ) (min ((ι w) a / lam) ((ι w) b / (1 - lam))) := by
          simp [Ψ, zhStellarBisectInv, Fin.lastCases_castSucc, c]
        rw [hCast, hTheta_eq]
        change (w i.castSucc + w m * c i) - c i * w m = w i.castSucc
        ring
    have hCont_psi : Continuous Ψ := by
      have hCont_a : Continuous (fun z : Fin K.n → ℝ => z a / lam) :=
        (continuous_apply a : Continuous (fun z : Fin K.n → ℝ => z a)).div_const lam
      have hCont_b : Continuous (fun z : Fin K.n → ℝ => z b / (1 - lam)) :=
        (continuous_apply b : Continuous (fun z : Fin K.n → ℝ => z b)).div_const (1 - lam)
      have hCont_theta : Continuous (fun z : Fin K.n → ℝ =>
          max (0 : ℝ) (min (z a / lam) (z b / (1 - lam)))) :=
        continuous_const.max (hCont_a.min hCont_b)
      refine continuous_pi fun u => ?_
      refine Fin.lastCases ?_ ?_ u
      · simp only [Ψ, zhStellarBisectInv, Fin.lastCases_last]
        exact hCont_theta
      · intro i
        simp only [Ψ, zhStellarBisectInv, Fin.lastCases_castSucc]
        exact (continuous_apply i : Continuous (fun z : Fin K.n → ℝ => z i)).sub
          ((continuous_const : Continuous (fun _ : Fin K.n → ℝ => c i)).mul hCont_theta)
    have hCarr_eq : K'.carrier = Ψ '' K.carrier := by
      ext w
      constructor
      · intro hw
        exact ⟨ι w, hMaps_iota hw, hLeft_inv w hw⟩
      · rintro ⟨z, hz, rfl⟩
        exact hMaps_psi hz
    have hPreconnK' : IsPreconnected K'.carrier := by
      rw [hCarr_eq]
      exact hPreconnK.image Ψ hCont_psi.continuousOn
    have hCard4_distinct : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        (tetFinset t).card = 4 →
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
      rintro ⟨v₀, v₁, v₂, v₃⟩ h4
      have hle3 : ∀ (p q r : Fin K.n), ({p, q, r} : Finset (Fin K.n)).card ≤ 3 := by
        intro p q r
        calc ({p, q, r} : Finset (Fin K.n)).card
            ≤ ({q, r} : Finset (Fin K.n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({r} : Finset (Fin K.n)).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hEq <;> dsimp at hEq <;> subst hEq
      · have hsub : tetFinset (v₀, v₀, v₂, v₃) ⊆ {v₀, v₂, v₃} := by
          intro u hu; simp [tetFinset] at hu ⊢; tauto
        have := le_trans (Finset.card_le_card hsub) (hle3 v₀ v₂ v₃); omega
      · have hsub : tetFinset (v₀, v₁, v₀, v₃) ⊆ {v₀, v₁, v₃} := by
          intro u hu; simp [tetFinset] at hu ⊢; tauto
        have := le_trans (Finset.card_le_card hsub) (hle3 v₀ v₁ v₃); omega
      · have hsub : tetFinset (v₀, v₁, v₂, v₀) ⊆ {v₀, v₁, v₂} := by
          intro u hu; simp [tetFinset] at hu ⊢; tauto
        have := le_trans (Finset.card_le_card hsub) (hle3 v₀ v₁ v₂); omega
      · have hsub : tetFinset (v₀, v₁, v₁, v₃) ⊆ {v₀, v₁, v₃} := by
          intro u hu; simp [tetFinset] at hu ⊢; tauto
        have := le_trans (Finset.card_le_card hsub) (hle3 v₀ v₁ v₃); omega
      · have hsub : tetFinset (v₀, v₁, v₂, v₁) ⊆ {v₀, v₁, v₂} := by
          intro u hu; simp [tetFinset] at hu ⊢; tauto
        have := le_trans (Finset.card_le_card hsub) (hle3 v₀ v₁ v₂); omega
      · have hsub : tetFinset (v₀, v₁, v₂, v₂) ⊆ {v₀, v₁, v₂} := by
          intro u hu; simp [tetFinset] at hu ⊢; tauto
        have := le_trans (Finset.card_le_card hsub) (hle3 v₀ v₁ v₂); omega
    have hDetScale : ∀ (P : Fin K.n → R3) (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
        (j k : Fin K.n) (μ : ℝ),
        (tetFinset t).card = 4 → j ∈ tetFinset t → k ∈ tetFinset t → j ≠ k →
        let Q : Fin K.n → R3 := fun u => if u = k then (1 - μ) • P j + μ • P k else P u
        det3Vec (Q t.2.1 - Q t.1) (Q t.2.2.1 - Q t.1) (Q t.2.2.2 - Q t.1) =
          μ * det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1) := by
      rintro P ⟨v₀, v₁, v₂, v₃⟩ j k μ h4 hj hk hjk
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct (v₀, v₁, v₂, v₃) h4
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hj hk
      intro Q
      rcases hj with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl
      all_goals try exact False.elim (hjk rfl)
      all_goals
        dsimp [Q]
        simp only [↓reduceIte, h01, h02, h03, h12, h13, h23,
          h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
        unfold det3Vec
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    have hAnchor_mem : ∀ (v : Fin K'.n) {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n}
        {t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)},
        t' ∈ stellarBisectEmitTet a b t → v ∈ tetFinset t' →
        zhBisectAnchor a v ∈ tetFinset t := by
      intro v t t' ht'
      refine Fin.lastCases ?_ ?_ v
      · intro hv_last
        simp only [zhBisectAnchor, Fin.lastCases_last]
        exact (hLast_mem_parent ht' hv_last).1
      · intro i hvi
        simp only [zhBisectAnchor, Fin.lastCases_castSucc, id_eq]
        exact hCast_mem_parent i ht' hvi
    have hStarK' : ∀ v : Fin K'.n,
        (∀ t' ∈ K'.tets, v ∈ tetFinset t' →
          0 < det3Vec (K'.starPos v t'.2.1 - K'.starPos v t'.1)
            (K'.starPos v t'.2.2.1 - K'.starPos v t'.1)
            (K'.starPos v t'.2.2.2 - K'.starPos v t'.1)) ∧
        Set.InjOn (K'.starGeom v) (K'.closedStar v) := by
      intro v
      let v₀ := zhBisectAnchor a v
      let P₀ := K.starPos v₀
      refine ⟨?_, ?_⟩
      · intro t' ht' hv_in
        rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
        have hv₀_in : v₀ ∈ tetFinset t := hAnchor_mem v ht'_em hv_in
        have hPos₀ := (hStarK v₀).1 t ht hv₀_in
        have h4 := hCard4 t ht
        rcases hEmit_cases ht'_em with ⟨⟨ha_t, hb_t⟩, rfl | rfl⟩ | ⟨_, rfl⟩
        · let Q : Fin K.n → R3 := fun u => if u = b then (1 - (1 - lam)) • P₀ a + (1 - lam) • P₀ b else P₀ u
          have hPosEq : ∀ u : Fin K.n, K'.starPos v (phiBisect b u) = Q u := by
            intro u
            dsimp [K', zhStellarBisectMan, zhStellarBisectStarPos, phiBisect, Q, P₀, v₀]
            by_cases hub : u = b
            · subst hub
              rw [if_pos rfl, if_pos rfl, Fin.lastCases_last]
              congr 2; ring
            · rw [if_neg hub, if_neg hub, Fin.lastCases_castSucc]
          change 0 < det3Vec (K'.starPos v (phiBisect b t.2.1) - K'.starPos v (phiBisect b t.1))
            (K'.starPos v (phiBisect b t.2.2.1) - K'.starPos v (phiBisect b t.1))
            (K'.starPos v (phiBisect b t.2.2.2) - K'.starPos v (phiBisect b t.1))
          rw [hPosEq, hPosEq, hPosEq, hPosEq, hDetScale P₀ t a b (1 - lam) h4 ha_t hb_t hab]
          exact mul_pos h1mlam_pos hPos₀
        · let Q : Fin K.n → R3 := fun u => if u = a then (1 - lam) • P₀ b + lam • P₀ a else P₀ u
          have hPosEq : ∀ u : Fin K.n, K'.starPos v (phiBisect a u) = Q u := by
            intro u
            dsimp [K', zhStellarBisectMan, zhStellarBisectStarPos, phiBisect, Q, P₀, v₀]
            by_cases hua : u = a
            · subst hua
              rw [if_pos rfl, if_pos rfl, Fin.lastCases_last, add_comm]
            · rw [if_neg hua, if_neg hua, Fin.lastCases_castSucc]
          change 0 < det3Vec (K'.starPos v (phiBisect a t.2.1) - K'.starPos v (phiBisect a t.1))
            (K'.starPos v (phiBisect a t.2.2.1) - K'.starPos v (phiBisect a t.1))
            (K'.starPos v (phiBisect a t.2.2.2) - K'.starPos v (phiBisect a t.1))
          rw [hPosEq, hPosEq, hPosEq, hPosEq, hDetScale P₀ t b a lam h4 hb_t ha_t hab.symm]
          exact mul_pos hlam0 hPos₀
        · have hPosEq : ∀ u : Fin K.n, K'.starPos v u.castSucc = P₀ u := fun u => by
            simp [K', zhStellarBisectMan, zhStellarBisectStarPos, P₀, v₀]
          change 0 < det3Vec (K'.starPos v t.2.1.castSucc - K'.starPos v t.1.castSucc)
            (K'.starPos v t.2.2.1.castSucc - K'.starPos v t.1.castSucc)
            (K'.starPos v t.2.2.2.castSucc - K'.starPos v t.1.castSucc)
          rw [hPosEq, hPosEq, hPosEq, hPosEq]
          exact hPos₀
      · intro w₁ hw₁ w₂ hw₂ hGeomEq
        have hw₁_carr : w₁ ∈ K'.carrier := by
          rcases hw₁ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
        have hw₂_carr : w₂ ∈ K'.carrier := by
          rcases hw₂ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
        have hStar_w₁ : ι w₁ ∈ K.closedStar v₀ := by
          rcases hw₁ with ⟨t', ht', hv_in, hw⟩
          rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
          exact ⟨t, ht, hAnchor_mem v ht'_em hv_in, hSimp_emit ht'_em hw⟩
        have hStar_w₂ : ι w₂ ∈ K.closedStar v₀ := by
          rcases hw₂ with ⟨t', ht', hv_in, hw⟩
          rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
          exact ⟨t, ht, hAnchor_mem v ht'_em hv_in, hSimp_emit ht'_em hw⟩
        have hEq_iota : ι w₁ = ι w₂ := by
          apply (hStarK v₀).2 hStar_w₁ hStar_w₂
          rw [hStarGeom_eq v w₁, hStarGeom_eq v w₂, hGeomEq]
        calc w₁ = Ψ (ι w₁) := (hLeft_inv w₁ hw₁_carr).symm
          _ = Ψ (ι w₂) := congrArg Ψ hEq_iota
          _ = w₂ := hLeft_inv w₂ hw₂_carr
    have hNotSimpAB : ¬ K'.isSimplexOf {a.castSucc, b.castSucc} := by
      rintro ⟨_, t', ht', hsub⟩
      exact hNotBothAB ht' ⟨hsub (by simp), hsub (by simp)⟩
    have hProjSimp : ∀ u v : Fin K.n, K'.isSimplexOf {u.castSucc, v.castSucc} → K.isSimplexOf {u, v} := by
      rintro u v ⟨_, t', ht', hsub⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
      have hu : u ∈ tetFinset t := hCast_mem_parent u ht'_em (hsub (by simp))
      have hv : v ∈ tetFinset t := hCast_mem_parent v ht'_em (hsub (by simp))
      refine ⟨by simp, t, ht, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact ⟨hK'_ne, hK'_nodup, hK'_card4, hK'_vertCov, hStarK', hPreconnK', hMaps_baseK',
      hMaps_iota, hMaps_psi, hLeft_inv, fun z _ => hRight_inv_all z, hBaseMap_eq,
      hSimp_sub, hIota_cast, hIota_last, hNotSimpAB, hProjSimp⟩
  have h_s3 :
      ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (K : ZHLoopMan3 N_base),
        IsValidZHLoopMan3 M_carr M_bdry K →
        ∀ (a b : Fin K.n) (lam : ℝ),
          a ≠ b → K.isSimplexOf {a, b} → 0 < lam → lam < 1 →
          let K' := zhStellarBisectMan K a b lam
          let ι := zhStellarBisectIncl K a b lam
          (∀ f : Finset (Fin K'.n), f.card = 3 → K'.isSimplexOf f →
            (K'.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
            (K'.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) ∧
          (∀ e : Finset (Fin K'.n), e.card = 2 → K'.isSimplexOf e →
            let lkEdges := (K'.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
            let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
            IsSimpleGraphConn lkVerts lkEdges ∧
            ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ e ⊆ f) →
              (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
              ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
                (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
            ((¬ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ e ⊆ f) →
              ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
          (∀ w ∈ K'.carrier, ι w ∈ K.bdryCarrier ↔ w ∈ K'.bdryCarrier) ∧
          (∀ i : Fin K.n,
            (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ i.castSucc ∈ f') ↔
              (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ i ∈ f₀)) ∧
          ((∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ Fin.last K.n ∈ f') ↔
            (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ ({a, b} : Finset (Fin K.n)) ⊆ f₀)) := by
    clear h_s1 h_s2
    intro N_base M_carr M_bdry K hValid a b lam hab hEdge hlam0 hlam1
    rcases hValid with ⟨_, hNodup, hCard4, _, _, _, hFaceDegK, hEdgeLkK, _, _, _, _⟩
    let K' := zhStellarBisectMan K a b lam
    let ι := zhStellarBisectIncl K a b lam
    let m : Fin (K.n + 1) := Fin.last K.n
    let a' : Fin (K.n + 1) := a.castSucc
    let b' : Fin (K.n + 1) := b.castSucc
    have h1mlam_pos : 0 < 1 - lam := by linarith
    have hTets_nodup : K.tets.Nodup := List.Nodup.of_map tetFinset hNodup
    have hTetInj := (List.nodup_map_iff_inj_on hTets_nodup).mp hNodup
    have hPhi_inj : ∀ oldV : Fin K.n, Function.Injective (phiBisect oldV) := by
      intro oldV u₁ u₂ hEq
      unfold phiBisect at hEq
      split_ifs at hEq with h1 h2
      · rw [h1, h2]
      · exact False.elim ((Fin.castSucc_ne_last u₂) hEq.symm)
      · exact False.elim ((Fin.castSucc_ne_last u₁) hEq)
      · exact Fin.castSucc_injective K.n hEq
    have hImgSdiff : ∀ {n₁ n₂ : ℕ} {φ : Fin n₁ → Fin n₂},
        Function.Injective φ → ∀ s t : Finset (Fin n₁),
          (s.image φ) \ (t.image φ) = (s \ t).image φ := by
      intro n₁ n₂ φ hφ s t
      ext u'
      simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
        exact ⟨u, ⟨hu, fun hut => hnot ⟨u, hut, rfl⟩⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hut⟩, rfl⟩
        refine ⟨⟨u, hu, rfl⟩, ?_⟩
        rintro ⟨w, hwt, hEq⟩
        exact hut ((hφ hEq) ▸ hwt)
    have hTetMap : ∀ {n₂ : ℕ} (φ : Fin K.n → Fin n₂) (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        tetFinset (mapTet4 φ t) = (tetFinset t).image φ := by
      intro n₂ φ t; ext u; simp [tetFinset, mapTet4]
    have hEmit_cases : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n}
        {t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)},
        t' ∈ stellarBisectEmitTet a b t →
        ((a ∈ tetFinset t ∧ b ∈ tetFinset t) ∧
          (t' = mapTet4 (phiBisect b) t ∨ t' = mapTet4 (phiBisect a) t)) ∨
        (¬ (a ∈ tetFinset t ∧ b ∈ tetFinset t) ∧ t' = mapTet4 Fin.castSucc t) := by
      intro t t' ht'
      unfold stellarBisectEmitTet at ht'
      by_cases hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t
      · simp only [decide_eq_true hSplit, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'
        exact Or.inl ⟨hSplit, ht'⟩
      · simp only [decide_eq_false hSplit, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at ht'
        exact Or.inr ⟨hSplit, ht'⟩
    have hCast_mem_parent : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n}
        {t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)} (i : Fin K.n),
        t' ∈ stellarBisectEmitTet a b t → i.castSucc ∈ tetFinset t' → i ∈ tetFinset t := by
      intro t t' i ht' hi
      rcases hEmit_cases ht' with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩
      · rw [hTetMap] at hi
        rcases Finset.mem_image.mp hi with ⟨u, hu, hEq⟩
        unfold phiBisect at hEq
        split_ifs at hEq with hub
        · exact False.elim ((Fin.castSucc_ne_last i) hEq.symm)
        · rwa [← Fin.castSucc_injective K.n hEq]
      · rw [hTetMap] at hi
        rcases Finset.mem_image.mp hi with ⟨u, hu, hEq⟩
        unfold phiBisect at hEq
        split_ifs at hEq with hua
        · exact False.elim ((Fin.castSucc_ne_last i) hEq.symm)
        · rwa [← Fin.castSucc_injective K.n hEq]
      · rw [hTetMap] at hi
        rcases Finset.mem_image.mp hi with ⟨u, hu, hEq⟩
        rwa [← Fin.castSucc_injective K.n hEq]
    have hLast_mem_parent : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n}
        {t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)},
        t' ∈ stellarBisectEmitTet a b t → m ∈ tetFinset t' →
        a ∈ tetFinset t ∧ b ∈ tetFinset t := by
      intro t t' ht' hm
      rcases hEmit_cases ht' with ⟨hSplit, _⟩ | ⟨_, rfl⟩
      · exact hSplit
      · rw [hTetMap] at hm
        rcases Finset.mem_image.mp hm with ⟨u, _, hEq⟩
        exact False.elim ((Fin.castSucc_ne_last u) hEq)
    have hNotBothAB : ∀ {t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)},
        t' ∈ K'.tets → ¬ (a' ∈ tetFinset t' ∧ b' ∈ tetFinset t') := by
      rintro t' ht' ⟨ha', hb'⟩
      rcases List.mem_flatMap.mp ht' with ⟨t, _, ht'_em⟩
      rcases hEmit_cases ht'_em with ⟨_, rfl | rfl⟩ | ⟨hNotSplit, rfl⟩
      · rw [hTetMap] at hb'
        rcases Finset.mem_image.mp hb' with ⟨u, _, hEq⟩
        unfold phiBisect at hEq
        split_ifs at hEq with hub
        · exact (Fin.castSucc_ne_last b) hEq.symm
        · exact hub (Fin.castSucc_injective K.n hEq)
      · rw [hTetMap] at ha'
        rcases Finset.mem_image.mp ha' with ⟨u, _, hEq⟩
        unfold phiBisect at hEq
        split_ifs at hEq with hua
        · exact (Fin.castSucc_ne_last a) hEq.symm
        · exact hua (Fin.castSucc_injective K.n hEq)
      · refine hNotSplit ⟨hCast_mem_parent a ht'_em ha', hCast_mem_parent b ht'_em hb'⟩
    have hFilterLen_eq : ∀ {α β : Type} (L : List α) (g : α → List β) (p : β → Bool) (q : α → Bool),
        (∀ x ∈ L, ((g x).filter p).length = if q x then 1 else 0) →
        ((L.flatMap g).filter p).length = (L.filter q).length := by
      intro α β L g p q h
      induction L with
      | nil => rfl
      | cons x xs ih =>
          rw [List.flatMap_cons, List.filter_append, List.length_append,
            h x (by simp), ih (fun y hy => h y (by simp [hy]))]
          cases hq : q x <;> simp [hq] <;> omega
    have hFilterLen_zero : ∀ {α β : Type} (L : List α) (g : α → List β) (p : β → Bool),
        (∀ x ∈ L, ((g x).filter p).length = 0) →
        ((L.flatMap g).filter p).length = 0 := by
      intro α β L g p h
      rw [hFilterLen_eq L g p (fun _ => false) (fun x hx => by simp [h x hx])]
      simp
    have hFilterLen_two : ∀ {α β : Type} (L : List α) (g : α → List β) (p : β → Bool) (x₀ : α),
        L.Nodup → x₀ ∈ L →
        ((g x₀).filter p).length = 2 →
        (∀ x ∈ L, x ≠ x₀ → ((g x).filter p).length = 0) →
        ((L.flatMap g).filter p).length = 2 := by
      intro α β L g p x₀ hnd hx₀ h2 h0
      induction L with
      | nil => cases hx₀
      | cons x xs ih =>
          rcases List.nodup_cons.mp hnd with ⟨hx_not_xs, hnd_xs⟩
          rw [List.flatMap_cons, List.filter_append, List.length_append]
          rcases List.mem_cons.mp hx₀ with rfl | hx₀_xs
          · have hRest : ((xs.flatMap g).filter p).length = 0 :=
              hFilterLen_zero xs g p (fun y hy => h0 y (by simp [hy]) (fun hEq => hx_not_xs (hEq ▸ hy)))
            rw [h2, hRest]
          · have hne : x ≠ x₀ := fun hEq => hx_not_xs (hEq ▸ hx₀_xs)
            rw [h0 x (by simp) hne, zero_add]
            exact ih hnd_xs hx₀_xs (fun y hy hy0 => h0 y (by simp [hy]) hy0)
    have hFlatMap_congr : ∀ {α β : Type} (L : List α) (f₁ f₂ : α → List β),
        (∀ x ∈ L, f₁ x = f₂ x) → L.flatMap f₁ = L.flatMap f₂ := by
      intro α β L f₁ f₂ h
      induction L with
      | nil => rfl
      | cons x xs ih =>
          rw [List.flatMap_cons, List.flatMap_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    have hFilterMap_flatMap : ∀ {α β γ : Type} (L : List α) (emit : α → List β)
        (p : β → Bool) (G : β → γ),
        ((L.flatMap emit).filter p).map G =
          L.flatMap (fun x => ((emit x).filter p).map G) := by
      intro α β γ L emit p G
      induction L with
      | nil => rfl
      | cons x xs ih =>
          rw [List.flatMap_cons, List.filter_append, List.map_append, List.flatMap_cons, ih]
    have hFlatMap_ite_map : ∀ {α γ : Type} (L : List α) (q : α → Bool) (H : α → γ),
        L.flatMap (fun x => if q x then [H x] else []) = (L.filter q).map H := by
      intro α γ L q H
      induction L with
      | nil => rfl
      | cons x xs ih =>
          rw [List.flatMap_cons]
          cases hq : q x <;> simp [hq, ih]
    have hFaceF1 : ∀ (f₀ : Finset (Fin K.n)),
        f₀.card = 3 → ¬ ({a, b} ⊆ f₀) →
        let f' := f₀.image Fin.castSucc
        (K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length =
          (K.tets.filter (fun t => decide (f₀ ⊆ tetFinset t))).length := by
      intro f₀ hf₀_card hNotAB f'
      refine hFilterLen_eq K.tets (stellarBisectEmitTet a b)
        (fun t' => decide (f' ⊆ tetFinset t')) (fun t => decide (f₀ ⊆ tetFinset t)) ?_
      intro t ht
      by_cases hSub : f₀ ⊆ tetFinset t
      · simp only [decide_eq_true hSub, ↓reduceIte]
        unfold stellarBisectEmitTet
        by_cases hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t
        · simp only [decide_eq_true hSplit, ↓reduceIte]
          have hNotBothOut : ¬ (a ∉ f₀ ∧ b ∉ f₀) := by
            rintro ⟨ha_out, hb_out⟩
            have hsub_sdiff : f₀ ⊆ (tetFinset t \ {a}) \ {b} := by
              intro u hu
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hSub hu, ?_⟩, ?_⟩
              · rw [Finset.mem_singleton]; exact fun hEq => ha_out (hEq ▸ hu)
              · rw [Finset.mem_singleton]; exact fun hEq => hb_out (hEq ▸ hu)
            have hc1 : (tetFinset t \ {a}).card = 3 := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hSplit.1, hCard4 t ht]
            have hb_in_er : b ∈ tetFinset t \ {a} := by
              simp [hSplit.2, hab.symm]
            have hc2 : ((tetFinset t \ {a}) \ {b}).card = 2 := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hb_in_er, hc1]
            have := Finset.card_le_card hsub_sdiff
            omega
          by_cases hb_in : b ∈ f₀
          · have ha_out : a ∉ f₀ := fun ha_in => hNotAB (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption)
            have h1 : decide (f' ⊆ tetFinset (mapTet4 (phiBisect b) t)) = false := by
              refine decide_eq_false fun hsub1 => ?_
              have hb'_in : b' ∈ tetFinset (mapTet4 (phiBisect b) t) :=
                hsub1 (Finset.mem_image_of_mem _ hb_in)
              rw [hTetMap] at hb'_in
              rcases Finset.mem_image.mp hb'_in with ⟨u, _, hEq⟩
              unfold phiBisect at hEq
              split_ifs at hEq with hub
              · exact (Fin.castSucc_ne_last b) hEq.symm
              · exact hub (Fin.castSucc_injective K.n hEq)
            have h2 : decide (f' ⊆ tetFinset (mapTet4 (phiBisect a) t)) = true := by
              refine decide_eq_true ?_
              rw [hTetMap]
              intro u' hu'
              rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
              have hua : u ≠ a := fun hEq => ha_out (hEq ▸ hu)
              exact Finset.mem_image.mpr ⟨u, hSub hu, by simp [phiBisect, hua]⟩
            simp [List.filter, h1, h2]
          · have ha_in : a ∈ f₀ := by
              by_contra ha_out
              exact hNotBothOut ⟨ha_out, hb_in⟩
            have h1 : decide (f' ⊆ tetFinset (mapTet4 (phiBisect b) t)) = true := by
              refine decide_eq_true ?_
              rw [hTetMap]
              intro u' hu'
              rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
              have hub : u ≠ b := fun hEq => hb_in (hEq ▸ hu)
              exact Finset.mem_image.mpr ⟨u, hSub hu, by simp [phiBisect, hub]⟩
            have h2 : decide (f' ⊆ tetFinset (mapTet4 (phiBisect a) t)) = false := by
              refine decide_eq_false fun hsub2 => ?_
              have ha'_in : a' ∈ tetFinset (mapTet4 (phiBisect a) t) :=
                hsub2 (Finset.mem_image_of_mem _ ha_in)
              rw [hTetMap] at ha'_in
              rcases Finset.mem_image.mp ha'_in with ⟨u, _, hEq⟩
              unfold phiBisect at hEq
              split_ifs at hEq with hua
              · exact (Fin.castSucc_ne_last a) hEq.symm
              · exact hua (Fin.castSucc_injective K.n hEq)
            simp [List.filter, h1, h2]
        · simp only [decide_eq_false hSplit, Bool.false_eq_true, ↓reduceIte]
          have h1 : decide (f' ⊆ tetFinset (mapTet4 Fin.castSucc t)) = true := by
            refine decide_eq_true ?_
            rw [hTetMap]
            exact Finset.image_subset_image hSub
          simp [List.filter, h1]
      · simp only [decide_eq_false hSub, Bool.false_eq_true, ↓reduceIte]
        have hEmpty : ((stellarBisectEmitTet a b t).filter
            (fun t' => decide (f' ⊆ tetFinset t'))) = [] := by
          refine List.filter_eq_nil_iff.mpr fun t' ht' => ?_
          simp only [decide_eq_true_eq]
          intro hsub'
          apply hSub
          intro u hu
          exact hCast_mem_parent u ht' (hsub' (Finset.mem_image_of_mem _ hu))
        rw [hEmpty]; rfl
    have hFaceF3a : ∀ (x : Fin K.n), x ≠ a → x ≠ b →
        let F₀ : Finset (Fin K.n) := {a, b, x}
        let f' : Finset (Fin (K.n + 1)) := {a', x.castSucc, m}
        (K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length =
          (K.tets.filter (fun t => decide (F₀ ⊆ tetFinset t))).length := by
      intro x hxa hxb F₀ f'
      refine hFilterLen_eq K.tets (stellarBisectEmitTet a b)
        (fun t' => decide (f' ⊆ tetFinset t')) (fun t => decide (F₀ ⊆ tetFinset t)) ?_
      intro t _
      by_cases hSub : F₀ ⊆ tetFinset t
      · have ha_t : a ∈ tetFinset t := hSub (by simp [F₀])
        have hb_t : b ∈ tetFinset t := hSub (by simp [F₀])
        have hx_t : x ∈ tetFinset t := hSub (by simp [F₀])
        have hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t := ⟨ha_t, hb_t⟩
        simp only [decide_eq_true hSub, ↓reduceIte]
        unfold stellarBisectEmitTet
        simp only [decide_eq_true hSplit, ↓reduceIte]
        have h1 : decide (f' ⊆ tetFinset (mapTet4 (phiBisect b) t)) = true := by
          refine decide_eq_true ?_
          rw [hTetMap]
          intro u' hu'
          simp only [f', Finset.mem_insert, Finset.mem_singleton] at hu'
          rcases hu' with rfl | rfl | rfl
          · exact Finset.mem_image.mpr ⟨a, ha_t, by simp [phiBisect, hab, a']⟩
          · exact Finset.mem_image.mpr ⟨x, hx_t, by simp [phiBisect, hxb]⟩
          · exact Finset.mem_image.mpr ⟨b, hb_t, by simp [phiBisect, m]⟩
        have h2 : decide (f' ⊆ tetFinset (mapTet4 (phiBisect a) t)) = false := by
          refine decide_eq_false fun hsub2 => ?_
          have ha'_in : a' ∈ tetFinset (mapTet4 (phiBisect a) t) := hsub2 (by simp [f'])
          rw [hTetMap] at ha'_in
          rcases Finset.mem_image.mp ha'_in with ⟨u, _, hEq⟩
          unfold phiBisect at hEq
          split_ifs at hEq with hua
          · exact (Fin.castSucc_ne_last a) hEq.symm
          · exact hua (Fin.castSucc_injective K.n hEq)
        simp [List.filter, h1, h2]
      · simp only [decide_eq_false hSub, Bool.false_eq_true, ↓reduceIte]
        have hEmpty : ((stellarBisectEmitTet a b t).filter
            (fun t' => decide (f' ⊆ tetFinset t'))) = [] := by
          refine List.filter_eq_nil_iff.mpr fun t' ht' => ?_
          simp only [decide_eq_true_eq]
          intro hsub'
          apply hSub
          obtain ⟨ha_t, hb_t⟩ := hLast_mem_parent ht' (hsub' (by simp [f']))
          have hx_t : x ∈ tetFinset t := hCast_mem_parent x ht' (hsub' (by simp [f']))
          intro u hu
          simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        rw [hEmpty]; rfl
    have hFaceF3b : ∀ (x : Fin K.n), x ≠ a → x ≠ b →
        let F₀ : Finset (Fin K.n) := {a, b, x}
        let f' : Finset (Fin (K.n + 1)) := {b', x.castSucc, m}
        (K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length =
          (K.tets.filter (fun t => decide (F₀ ⊆ tetFinset t))).length := by
      intro x hxa hxb F₀ f'
      refine hFilterLen_eq K.tets (stellarBisectEmitTet a b)
        (fun t' => decide (f' ⊆ tetFinset t')) (fun t => decide (F₀ ⊆ tetFinset t)) ?_
      intro t _
      by_cases hSub : F₀ ⊆ tetFinset t
      · have ha_t : a ∈ tetFinset t := hSub (by simp [F₀])
        have hb_t : b ∈ tetFinset t := hSub (by simp [F₀])
        have hx_t : x ∈ tetFinset t := hSub (by simp [F₀])
        have hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t := ⟨ha_t, hb_t⟩
        simp only [decide_eq_true hSub, ↓reduceIte]
        unfold stellarBisectEmitTet
        simp only [decide_eq_true hSplit, ↓reduceIte]
        have h1 : decide (f' ⊆ tetFinset (mapTet4 (phiBisect b) t)) = false := by
          refine decide_eq_false fun hsub1 => ?_
          have hb'_in : b' ∈ tetFinset (mapTet4 (phiBisect b) t) := hsub1 (by simp [f'])
          rw [hTetMap] at hb'_in
          rcases Finset.mem_image.mp hb'_in with ⟨u, _, hEq⟩
          unfold phiBisect at hEq
          split_ifs at hEq with hub
          · exact (Fin.castSucc_ne_last b) hEq.symm
          · exact hub (Fin.castSucc_injective K.n hEq)
        have h2 : decide (f' ⊆ tetFinset (mapTet4 (phiBisect a) t)) = true := by
          refine decide_eq_true ?_
          rw [hTetMap]
          intro u' hu'
          simp only [f', Finset.mem_insert, Finset.mem_singleton] at hu'
          rcases hu' with rfl | rfl | rfl
          · exact Finset.mem_image.mpr ⟨b, hb_t, by simp [phiBisect, hab.symm, b']⟩
          · exact Finset.mem_image.mpr ⟨x, hx_t, by simp [phiBisect, hxa]⟩
          · exact Finset.mem_image.mpr ⟨a, ha_t, by simp [phiBisect, m]⟩
        simp [List.filter, h1, h2]
      · simp only [decide_eq_false hSub, Bool.false_eq_true, ↓reduceIte]
        have hEmpty : ((stellarBisectEmitTet a b t).filter
            (fun t' => decide (f' ⊆ tetFinset t'))) = [] := by
          refine List.filter_eq_nil_iff.mpr fun t' ht' => ?_
          simp only [decide_eq_true_eq]
          intro hsub'
          apply hSub
          obtain ⟨ha_t, hb_t⟩ := hLast_mem_parent ht' (hsub' (by simp [f']))
          have hx_t : x ∈ tetFinset t := hCast_mem_parent x ht' (hsub' (by simp [f']))
          intro u hu
          simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        rw [hEmpty]; rfl
    have hFaceF2 : ∀ (s₀ : Finset (Fin K.n)),
        s₀.card = 2 → a ∉ s₀ → b ∉ s₀ →
        let f' : Finset (Fin (K.n + 1)) := insert m (s₀.image Fin.castSucc)
        ((K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length = 2 ∨
         (K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length = 0) ∧
        (K'.isSimplexOf f' →
          (K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length = 2) := by
      intro s₀ hs₀_card ha_not hb_not f'
      let F_par : Finset (Fin K.n) := insert a (insert b s₀)
      have hFpar_card : F_par.card = 4 := by
        have hb_s : b ∉ s₀ := hb_not
        have ha_bs : a ∉ insert b s₀ := by simp [hab, ha_not]
        rw [Finset.card_insert_of_notMem ha_bs, Finset.card_insert_of_notMem hb_s, hs₀_card]
      have hEmit_F2 : ∀ t ∈ K.tets,
          ((stellarBisectEmitTet a b t).filter (fun t' => decide (f' ⊆ tetFinset t'))).length =
            if tetFinset t = F_par then 2 else 0 := by
        intro t ht
        by_cases hEq : tetFinset t = F_par
        · rw [if_pos hEq]
          have ha_t : a ∈ tetFinset t := by rw [hEq]; simp [F_par]
          have hb_t : b ∈ tetFinset t := by rw [hEq]; simp [F_par]
          have hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t := ⟨ha_t, hb_t⟩
          unfold stellarBisectEmitTet
          simp only [decide_eq_true hSplit, ↓reduceIte]
          have h1 : decide (f' ⊆ tetFinset (mapTet4 (phiBisect b) t)) = true := by
            refine decide_eq_true ?_
            rw [hTetMap]
            intro u' hu'
            rcases Finset.mem_insert.mp hu' with rfl | hu'_s
            · exact Finset.mem_image.mpr ⟨b, hb_t, by simp [phiBisect, m]⟩
            · rcases Finset.mem_image.mp hu'_s with ⟨u, hu, rfl⟩
              have hub : u ≠ b := fun h => hb_not (h ▸ hu)
              have hu_t : u ∈ tetFinset t := by rw [hEq]; simp [F_par, hu]
              exact Finset.mem_image.mpr ⟨u, hu_t, by simp [phiBisect, hub]⟩
          have h2 : decide (f' ⊆ tetFinset (mapTet4 (phiBisect a) t)) = true := by
            refine decide_eq_true ?_
            rw [hTetMap]
            intro u' hu'
            rcases Finset.mem_insert.mp hu' with rfl | hu'_s
            · exact Finset.mem_image.mpr ⟨a, ha_t, by simp [phiBisect, m]⟩
            · rcases Finset.mem_image.mp hu'_s with ⟨u, hu, rfl⟩
              have hua : u ≠ a := fun h => ha_not (h ▸ hu)
              have hu_t : u ∈ tetFinset t := by rw [hEq]; simp [F_par, hu]
              exact Finset.mem_image.mpr ⟨u, hu_t, by simp [phiBisect, hua]⟩
          simp [List.filter, h1, h2]
        · rw [if_neg hEq]
          have hEmpty : ((stellarBisectEmitTet a b t).filter
              (fun t' => decide (f' ⊆ tetFinset t'))) = [] := by
            refine List.filter_eq_nil_iff.mpr fun t' ht' => ?_
            simp only [decide_eq_true_eq]
            intro hsub'
            apply hEq
            obtain ⟨ha_t, hb_t⟩ := hLast_mem_parent ht' (hsub' (by simp [f']))
            have hSub_par : F_par ⊆ tetFinset t := by
              intro u hu
              simp only [F_par, Finset.mem_insert] at hu
              rcases hu with rfl | rfl | hu_s
              · exact ha_t
              · exact hb_t
              · exact hCast_mem_parent u ht'
                  (hsub' (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu_s)))
            exact (Finset.eq_of_subset_of_card_le hSub_par (by rw [hCard4 t ht, hFpar_card])).symm
          rw [hEmpty]; rfl
      by_cases hEx : ∃ t₀ ∈ K.tets, tetFinset t₀ = F_par
      · rcases hEx with ⟨t₀, ht₀, hEq₀⟩
        have hLen2 : (K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length = 2 := by
          refine hFilterLen_two K.tets (stellarBisectEmitTet a b)
            (fun t' => decide (f' ⊆ tetFinset t')) t₀ hTets_nodup ht₀ ?_ ?_
          · rw [hEmit_F2 t₀ ht₀, if_pos hEq₀]
          · intro t ht hne
            have hne_set : tetFinset t ≠ F_par := fun hEq => hne (hTetInj t ht t₀ ht₀ (hEq.trans hEq₀.symm))
            rw [hEmit_F2 t ht, if_neg hne_set]
        exact ⟨Or.inl hLen2, fun _ => hLen2⟩
      · have hLen0 : (K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length = 0 := by
          refine hFilterLen_zero K.tets (stellarBisectEmitTet a b)
            (fun t' => decide (f' ⊆ tetFinset t')) fun t ht => ?_
          have hne_set : tetFinset t ≠ F_par := fun hEq => hEx ⟨t, ht, hEq⟩
          rw [hEmit_F2 t ht, if_neg hne_set]
        refine ⟨Or.inr hLen0, fun ⟨_, t', ht', hsub'⟩ => ?_⟩
        exfalso
        have hmem_filt : t' ∈ K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t')) :=
          List.mem_filter.mpr ⟨ht', decide_eq_true hsub'⟩
        have hpos : 0 < (K'.tets.filter (fun t' => decide (f' ⊆ tetFinset t'))).length :=
          List.length_pos_of_mem hmem_filt
        omega
    have hDecompFace3 : ∀ (f' : Finset (Fin (K.n + 1))),
        f'.card = 3 → ¬ ({a', b'} ⊆ f') →
        (∃ f₀ : Finset (Fin K.n), f₀.card = 3 ∧ ¬ ({a, b} ⊆ f₀) ∧ f' = f₀.image Fin.castSucc) ∨
        (∃ x : Fin K.n, x ≠ a ∧ x ≠ b ∧ f' = {a', x.castSucc, m}) ∨
        (∃ x : Fin K.n, x ≠ a ∧ x ≠ b ∧ f' = {b', x.castSucc, m}) ∨
        (∃ s₀ : Finset (Fin K.n), s₀.card = 2 ∧ a ∉ s₀ ∧ b ∉ s₀ ∧ f' = insert m (s₀.image Fin.castSucc)) := by
      intro f' hf'_card hNotAB'
      let s₀ : Finset (Fin K.n) := Finset.univ.filter (fun i => i.castSucc ∈ f')
      by_cases hm : m ∈ f'
      · have hf'_eq : f' = insert m (s₀.image Fin.castSucc) := by
          ext u
          refine Fin.lastCases ?_ ?_ u
          · simp [m, hm]
          · intro i
            simp [s₀, m, (Fin.castSucc_ne_last i)]
        have hm_not_s : m ∉ s₀.image Fin.castSucc := by
          intro hm_im
          rcases Finset.mem_image.mp hm_im with ⟨i, _, hEq⟩
          exact (Fin.castSucc_ne_last i) hEq
        have hs₀_card : s₀.card = 2 := by
          have h1 : f'.card = (s₀.image Fin.castSucc).card + 1 := by
            rw [hf'_eq, Finset.card_insert_of_notMem hm_not_s]
          rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)] at h1
          omega
        by_cases ha_s : a ∈ s₀
        · have hb_not_s : b ∉ s₀ := fun hb_s => hNotAB' (by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact (Finset.mem_filter.mp ha_s).2
            · exact (Finset.mem_filter.mp hb_s).2)
          have hcard1 : (s₀.erase a).card = 1 := by
            rw [Finset.card_erase_of_mem ha_s, hs₀_card]
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
          have hx_mem : x ∈ s₀.erase a := by rw [hx_eq]; simp
          have hxa : x ≠ a := (Finset.mem_erase.mp hx_mem).1
          have hx_s : x ∈ s₀ := (Finset.mem_erase.mp hx_mem).2
          have hxb : x ≠ b := fun hEq => hb_not_s (hEq ▸ hx_s)
          have hs₀_eq : s₀ = {a, x} := by
            rw [← Finset.insert_erase ha_s, hx_eq]
          refine Or.inr (Or.inl ⟨x, hxa, hxb, ?_⟩)
          rw [hf'_eq, hs₀_eq]
          ext u; simp [a', m]; tauto
        · by_cases hb_s : b ∈ s₀
          · have hcard1 : (s₀.erase b).card = 1 := by
              rw [Finset.card_erase_of_mem hb_s, hs₀_card]
            obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
            have hx_mem : x ∈ s₀.erase b := by rw [hx_eq]; simp
            have hxb : x ≠ b := (Finset.mem_erase.mp hx_mem).1
            have hx_s : x ∈ s₀ := (Finset.mem_erase.mp hx_mem).2
            have hxa : x ≠ a := fun hEq => ha_s (hEq ▸ hx_s)
            have hs₀_eq : s₀ = {b, x} := by
              rw [← Finset.insert_erase hb_s, hx_eq]
            refine Or.inr (Or.inr (Or.inl ⟨x, hxa, hxb, ?_⟩))
            rw [hf'_eq, hs₀_eq]
            ext u; simp [b', m]; tauto
          · exact Or.inr (Or.inr (Or.inr ⟨s₀, hs₀_card, ha_s, hb_s, hf'_eq⟩))
      · have hf'_eq : f' = s₀.image Fin.castSucc := by
          ext u
          refine Fin.lastCases ?_ ?_ u
          · simp [m, hm]
          · intro i; simp [s₀]
        have hs₀_card : s₀.card = 3 := by
          have h1 := hf'_card
          rw [hf'_eq, Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)] at h1
          exact h1
        have hNotAB_s₀ : ¬ ({a, b} ⊆ s₀) := by
          intro hsub
          apply hNotAB'
          rw [hf'_eq]
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_image_of_mem _ (hsub (by simp))
          · exact Finset.mem_image_of_mem _ (hsub (by simp))
        exact Or.inl ⟨s₀, hs₀_card, hNotAB_s₀, hf'_eq⟩
    have hConj1 : ∀ f' : Finset (Fin K'.n), f'.card = 3 → K'.isSimplexOf f' →
        (K'.tets.filter (fun t => decide (f' ⊆ tetFinset t))).length = 1 ∨
        (K'.tets.filter (fun t => decide (f' ⊆ tetFinset t))).length = 2 := by
      intro f' hf'_card hf'_simp
      have hNotAB' : ¬ ({a', b'} ⊆ f') := by
        rcases hf'_simp with ⟨_, t', ht', hsub⟩
        intro hab_sub
        exact hNotBothAB ht' ⟨hsub (hab_sub (by simp)), hsub (hab_sub (by simp))⟩
      rcases hDecompFace3 f' hf'_card hNotAB' with
        ⟨f₀, hf₀_card, hNotAB₀, rfl⟩ |
        ⟨x, hxa, hxb, rfl⟩ |
        ⟨x, hxa, hxb, rfl⟩ |
        ⟨s₀, hs₀_card, ha_s, hb_s, rfl⟩
      · rw [hFaceF1 f₀ hf₀_card hNotAB₀]
        have hf₀_simp : K.isSimplexOf f₀ := by
          rcases hf'_simp with ⟨_, t', ht', hsub⟩
          rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
          have hne₀ : f₀.Nonempty := Finset.card_pos.mp (show 0 < f₀.card by omega)
          refine ⟨hne₀, t, ht, fun u hu => hCast_mem_parent u ht'_em
            (hsub (Finset.mem_image_of_mem _ hu))⟩
        exact hFaceDegK f₀ hf₀_card hf₀_simp
      · rw [hFaceF3a x hxa hxb]
        have hF₀_card : ({a, b, x} : Finset (Fin K.n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hxa.symm]),
              Finset.card_insert_of_notMem (by simp [hxb.symm]), Finset.card_singleton]
        have hF₀_simp : K.isSimplexOf {a, b, x} := by
          rcases hf'_simp with ⟨_, t', ht', hsub⟩
          rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
          obtain ⟨ha_t, hb_t⟩ := hLast_mem_parent ht'_em (hsub (by simp [m]))
          have hx_t : x ∈ tetFinset t := hCast_mem_parent x ht'_em (hsub (by simp))
          refine ⟨by simp, t, ht, fun u hu => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        exact hFaceDegK {a, b, x} hF₀_card hF₀_simp
      · rw [hFaceF3b x hxa hxb]
        have hF₀_card : ({a, b, x} : Finset (Fin K.n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hxa.symm]),
              Finset.card_insert_of_notMem (by simp [hxb.symm]), Finset.card_singleton]
        have hF₀_simp : K.isSimplexOf {a, b, x} := by
          rcases hf'_simp with ⟨_, t', ht', hsub⟩
          rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
          obtain ⟨ha_t, hb_t⟩ := hLast_mem_parent ht'_em (hsub (by simp [m]))
          have hx_t : x ∈ tetFinset t := hCast_mem_parent x ht'_em (hsub (by simp))
          refine ⟨by simp, t, ht, fun u hu => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        exact hFaceDegK {a, b, x} hF₀_card hF₀_simp
      · exact Or.inr ((hFaceF2 s₀ hs₀_card ha_s hb_s).2 hf'_simp)
    have hBdryFace_iff : ∀ (f' : Finset (Fin K'.n)),
        K'.isBdryFace f' ↔
          (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ ¬ ({a, b} ⊆ f₀) ∧ f' = f₀.image Fin.castSucc) ∨
          (∃ x : Fin K.n, x ≠ a ∧ x ≠ b ∧ K.isBdryFace {a, b, x} ∧
            (f' = {a', x.castSucc, m} ∨ f' = {b', x.castSucc, m})) := by
      intro f'
      constructor
      · rintro ⟨hf'_card, hlen1⟩
        have hmem_filt := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_eq_add_one hlen1)
        rcases hmem_filt with ⟨t', ht'_filt⟩
        rcases List.mem_filter.mp ht'_filt with ⟨ht', hsub_dec⟩
        have hf'_simp : K'.isSimplexOf f' :=
          ⟨Finset.card_pos.mp (show 0 < f'.card by omega), t', ht', of_decide_eq_true hsub_dec⟩
        have hNotAB' : ¬ ({a', b'} ⊆ f') := fun hab_sub =>
          hNotBothAB ht' ⟨(of_decide_eq_true hsub_dec) (hab_sub (by simp)),
            (of_decide_eq_true hsub_dec) (hab_sub (by simp))⟩
        rcases hDecompFace3 f' hf'_card hNotAB' with
          ⟨f₀, hf₀_card, hNotAB₀, rfl⟩ |
          ⟨x, hxa, hxb, rfl⟩ |
          ⟨x, hxa, hxb, rfl⟩ |
          ⟨s₀, hs₀_card, ha_s, hb_s, rfl⟩
        · rw [hFaceF1 f₀ hf₀_card hNotAB₀] at hlen1
          exact Or.inl ⟨f₀, ⟨hf₀_card, hlen1⟩, hNotAB₀, rfl⟩
        · rw [hFaceF3a x hxa hxb] at hlen1
          have hF₀_card : ({a, b, x} : Finset (Fin K.n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, Ne.symm hxa]),
                Finset.card_insert_of_notMem (by simp [Ne.symm hxb]), Finset.card_singleton]
          exact Or.inr ⟨x, hxa, hxb, ⟨hF₀_card, hlen1⟩, Or.inl rfl⟩
        · rw [hFaceF3b x hxa hxb] at hlen1
          have hF₀_card : ({a, b, x} : Finset (Fin K.n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, Ne.symm hxa]),
                Finset.card_insert_of_notMem (by simp [Ne.symm hxb]), Finset.card_singleton]
          exact Or.inr ⟨x, hxa, hxb, ⟨hF₀_card, hlen1⟩, Or.inr rfl⟩
        · have hlen2 : (K'.tets.filter (fun t => decide (insert m (s₀.image Fin.castSucc) ⊆ tetFinset t))).length = 2 :=
            (hFaceF2 s₀ hs₀_card ha_s hb_s).2 hf'_simp
          exact absurd (hlen1.symm.trans hlen2) (by decide)
      · rintro (⟨f₀, ⟨hf₀_card, hlen1⟩, hNotAB₀, rfl⟩ | ⟨x, hxa, hxb, ⟨_, hlen1⟩, rfl | rfl⟩)
        · refine ⟨?_, ?_⟩
          · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)]; exact hf₀_card
          · rwa [hFaceF1 f₀ hf₀_card hNotAB₀]
        · refine ⟨?_, ?_⟩
          · have ha_ne_x : a' ≠ x.castSucc := fun h => hxa (Fin.castSucc_injective K.n h).symm
            rw [Finset.card_insert_of_notMem (by simp [ha_ne_x, a', m, (Fin.castSucc_ne_last a)]),
                Finset.card_insert_of_notMem (by simp [m, (Fin.castSucc_ne_last x)]),
                Finset.card_singleton]
          · rwa [hFaceF3a x hxa hxb]
        · refine ⟨?_, ?_⟩
          · have hb_ne_x : b' ≠ x.castSucc := fun h => hxb (Fin.castSucc_injective K.n h).symm
            rw [Finset.card_insert_of_notMem (by simp [hb_ne_x, b', m, (Fin.castSucc_ne_last b)]),
                Finset.card_insert_of_notMem (by simp [m, (Fin.castSucc_ne_last x)]),
                Finset.card_singleton]
          · rwa [hFaceF3b x hxa hxb]
    let c : Fin K.n → ℝ := fun i => if i = a then lam else if i = b then 1 - lam else 0
    have hc_nonneg : ∀ i : Fin K.n, 0 ≤ c i := by
      intro i; dsimp [c]; split_ifs <;> linarith
    have hc_sum : ∑ i : Fin K.n, c i = 1 := by
      calc ∑ i : Fin K.n, c i
          = ∑ i : Fin K.n, ((if i = a then lam else 0) + (if i = b then 1 - lam else 0)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [c]
            by_cases hia : i = a
            · subst hia; simp [hab]
            · simp [hia]
        _ = (∑ i : Fin K.n, if i = a then lam else 0) +
            (∑ i : Fin K.n, if i = b then 1 - lam else 0) := Finset.sum_add_distrib
        _ = lam + (1 - lam) := by simp
        _ = 1 := by ring
    have hConj3 : ∀ w ∈ K'.carrier, ι w ∈ K.bdryCarrier ↔ w ∈ K'.bdryCarrier := by
      rintro w ⟨t', ht', ⟨hw_nonneg, hw_sum, hw_supp⟩⟩
      have hIota_nonneg : ∀ i : Fin K.n, 0 ≤ ι w i := fun i =>
        add_nonneg (hw_nonneg i.castSucc) (mul_nonneg (hw_nonneg m) (hc_nonneg i))
      have hIota_sum : ∑ i : Fin K.n, ι w i = 1 := by
        calc ∑ i : Fin K.n, ι w i
            = (∑ i : Fin K.n, w i.castSucc) + w m * (∑ i : Fin K.n, c i) := by
              change ∑ i : Fin K.n, (w i.castSucc + w m * c i) = _
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = (∑ i : Fin K.n, w i.castSucc) + w m := by rw [hc_sum, mul_one]
          _ = ∑ u : Fin (K.n + 1), w u := (Fin.sum_univ_castSucc w).symm
          _ = 1 := hw_sum
      constructor
      · rintro ⟨f₀, hf₀_bdry, ⟨_, _, hIota_supp⟩⟩
        have hwi_supp : ∀ i : Fin K.n, i ∉ f₀ → w i.castSucc = 0 := by
          intro i hi_not
          have h0 : w i.castSucc + w m * c i = 0 := hIota_supp i hi_not
          have h1 : 0 ≤ w i.castSucc := hw_nonneg i.castSucc
          have h2 : 0 ≤ w m * c i := mul_nonneg (hw_nonneg m) (hc_nonneg i)
          linarith
        by_cases hAB_f₀ : ({a, b} : Finset (Fin K.n)) ⊆ f₀
        · have ha_f₀ : a ∈ f₀ := hAB_f₀ (by simp)
          have hb_f₀ : b ∈ f₀ := hAB_f₀ (by simp)
          have hcard1 : ((f₀.erase a).erase b).card = 1 := by
            have hb_er : b ∈ f₀.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb_f₀⟩
            rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha_f₀, hf₀_bdry.1]
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
          have hx_mem : x ∈ (f₀.erase a).erase b := by rw [hx_eq]; simp
          have hxb : x ≠ b := (Finset.mem_erase.mp hx_mem).1
          have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).1
          have hx_f₀ : x ∈ f₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).2
          have hf₀_eq : f₀ = {a, b, x} := by
            have hb_er : b ∈ f₀.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb_f₀⟩
            rw [← Finset.insert_erase ha_f₀, ← Finset.insert_erase hb_er, hx_eq]
          have hBdry_abx : K.isBdryFace {a, b, x} := hf₀_eq ▸ hf₀_bdry
          have hZeroAB : w a' = 0 ∨ w b' = 0 := by
            by_cases ha' : a' ∈ tetFinset t'
            · exact Or.inr (hw_supp b' (fun hb' => hNotBothAB ht' ⟨ha', hb'⟩))
            · exact Or.inl (hw_supp a' ha')
          rcases hZeroAB with hwa0 | hwb0
          · refine ⟨{b', x.castSucc, m},
              (hBdryFace_iff _).mpr (Or.inr ⟨x, hxa, hxb, hBdry_abx, Or.inr rfl⟩),
              hw_nonneg, hw_sum, ?_⟩
            intro u
            refine Fin.lastCases ?_ ?_ u
            · intro hm_not; exact False.elim (hm_not (by simp [m]))
            · intro i hi_not
              by_cases hia : i = a
              · subst i; exact hwa0
              · have hi_not_f₀ : i ∉ f₀ := by
                  rw [hf₀_eq]
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hi_not ⊢
                  rintro (rfl | rfl | rfl)
                  · exact hia rfl
                  · exact hi_not (Or.inl rfl)
                  · exact hi_not (Or.inr (Or.inl rfl))
                exact hwi_supp i hi_not_f₀
          · refine ⟨{a', x.castSucc, m},
              (hBdryFace_iff _).mpr (Or.inr ⟨x, hxa, hxb, hBdry_abx, Or.inl rfl⟩),
              hw_nonneg, hw_sum, ?_⟩
            intro u
            refine Fin.lastCases ?_ ?_ u
            · intro hm_not; exact False.elim (hm_not (by simp [m]))
            · intro i hi_not
              by_cases hib : i = b
              · subst i; exact hwb0
              · have hi_not_f₀ : i ∉ f₀ := by
                  rw [hf₀_eq]
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hi_not ⊢
                  rintro (rfl | rfl | rfl)
                  · exact hi_not (Or.inl rfl)
                  · exact hib rfl
                  · exact hi_not (Or.inr (Or.inl rfl))
                exact hwi_supp i hi_not_f₀
        · have hwm0 : w m = 0 := by
            by_cases ha_f₀ : a ∈ f₀
            · have hb_not : b ∉ f₀ := fun hb_f₀ => hAB_f₀ (fun u hu => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl <;> assumption)
              have h0 : w b.castSucc + w m * c b = 0 := hIota_supp b hb_not
              have hcb : c b = 1 - lam := by dsimp [c]; simp [hab.symm]
              rw [hcb] at h0
              have h1 := hw_nonneg b.castSucc
              have h2 := hw_nonneg m
              nlinarith
            · have h0 : w a.castSucc + w m * c a = 0 := hIota_supp a ha_f₀
              have hca : c a = lam := by dsimp [c]; simp
              rw [hca] at h0
              have h1 := hw_nonneg a.castSucc
              have h2 := hw_nonneg m
              nlinarith
          refine ⟨f₀.image Fin.castSucc,
            (hBdryFace_iff _).mpr (Or.inl ⟨f₀, hf₀_bdry, hAB_f₀, rfl⟩),
            hw_nonneg, hw_sum, ?_⟩
          intro u
          refine Fin.lastCases ?_ ?_ u
          · intro _; exact hwm0
          · intro i hi_not
            exact hwi_supp i (fun hi_in => hi_not (Finset.mem_image_of_mem _ hi_in))
      · rintro ⟨f', hf'_bdry, ⟨_, _, hw_f'⟩⟩
        rcases (hBdryFace_iff f').mp hf'_bdry with
          ⟨f₀, hf₀_bdry, _, rfl⟩ | ⟨x, _, _, hf₀_bdry, rfl | rfl⟩
        · refine ⟨f₀, hf₀_bdry, hIota_nonneg, hIota_sum, ?_⟩
          intro i hi_not
          have hm_not : m ∉ f₀.image Fin.castSucc := by
            intro hm_im
            rcases Finset.mem_image.mp hm_im with ⟨u, _, hEq⟩
            exact (Fin.castSucc_ne_last u) hEq
          have hi'_not : i.castSucc ∉ f₀.image Fin.castSucc := by
            intro hi_im
            rcases Finset.mem_image.mp hi_im with ⟨u, hu, hEq⟩
            exact hi_not ((Fin.castSucc_injective K.n hEq) ▸ hu)
          change w i.castSucc + w m * c i = 0
          rw [hw_f' i.castSucc hi'_not, hw_f' m hm_not, zero_mul, add_zero]
        · refine ⟨{a, b, x}, hf₀_bdry, hIota_nonneg, hIota_sum, ?_⟩
          intro i hi_not
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi_not
          have hia : i ≠ a := fun h => hi_not (Or.inl h)
          have hib : i ≠ b := fun h => hi_not (Or.inr (Or.inl h))
          have hix : i ≠ x := fun h => hi_not (Or.inr (Or.inr h))
          have hi'_not : i.castSucc ∉ ({a', x.castSucc, m} : Finset (Fin K'.n)) := by
            intro hi_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
            rcases hi_mem with h1 | h2 | h3
            · exact hia (Fin.castSucc_injective K.n h1)
            · exact hix (Fin.castSucc_injective K.n h2)
            · exact (Fin.castSucc_ne_last i) h3
          change w i.castSucc + w m * c i = 0
          have hci : c i = 0 := by dsimp [c]; simp [hia, hib]
          rw [hw_f' i.castSucc hi'_not, hci, mul_zero, add_zero]
        · refine ⟨{a, b, x}, hf₀_bdry, hIota_nonneg, hIota_sum, ?_⟩
          intro i hi_not
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi_not
          have hia : i ≠ a := fun h => hi_not (Or.inl h)
          have hib : i ≠ b := fun h => hi_not (Or.inr (Or.inl h))
          have hix : i ≠ x := fun h => hi_not (Or.inr (Or.inr h))
          have hi'_not : i.castSucc ∉ ({b', x.castSucc, m} : Finset (Fin K'.n)) := by
            intro hi_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
            rcases hi_mem with h1 | h2 | h3
            · exact hib (Fin.castSucc_injective K.n h1)
            · exact hix (Fin.castSucc_injective K.n h2)
            · exact (Fin.castSucc_ne_last i) h3
          change w i.castSucc + w m * c i = 0
          have hci : c i = 0 := by dsimp [c]; simp [hia, hib]
          rw [hw_f' i.castSucc hi'_not, hci, mul_zero, add_zero]
    have hTransportEdgeLk : ∀ (e₀ : Finset (Fin K.n)) (e' : Finset (Fin K'.n))
        (φ : Fin K.n → Fin K'.n),
        e₀.card = 2 → K.isSimplexOf e₀ → Function.Injective φ →
        ((K'.tets.filter (fun t' => decide (e' ⊆ tetFinset t'))).map (fun t' => tetFinset t' \ e') =
          ((K.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)).map
            (Finset.image φ)) →
        ((∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ e' ⊆ f') ↔
          (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ e₀ ⊆ f₀)) →
        let lkEdges := (K'.tets.filter (fun t' => decide (e' ⊆ tetFinset t'))).map
          (fun t' => tetFinset t' \ e')
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ e' ⊆ f) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ e' ⊆ f) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro e₀ e' φ he₀_card he₀_simp hφ hEdgesEq hBdryEq
      obtain ⟨⟨hV₀_ne, hV₀_conn⟩, hBdry₀, hInt₀⟩ := hEdgeLkK e₀ he₀_card he₀_simp
      let lkEdges₀ := (K.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)
      let lkVerts₀ := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₀, u ∈ s)
      let lkEdges := (K'.tets.filter (fun t' => decide (e' ⊆ tetFinset t'))).map
        (fun t' => tetFinset t' \ e')
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      have hEdges_map : lkEdges = lkEdges₀.map (Finset.image φ) := hEdgesEq
      have hVerts_eq : lkVerts = lkVerts₀.image φ := by
        ext u'
        simp only [lkVerts, lkVerts₀, hEdges_map, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, Finset.mem_image]
        constructor
        · intro hex
          rcases hex with ⟨s', ⟨s, hs, rfl⟩, hu'⟩
          rcases Finset.mem_image.mp hu' with ⟨w, hw_s, rfl⟩
          exact ⟨w, ⟨s, hs, hw_s⟩, rfl⟩
        · rintro ⟨w, ⟨s, hs, hw_s⟩, rfl⟩
          exact ⟨s.image φ, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem _ hw_s⟩
      have hDeg_eq : ∀ w : Fin K.n,
          (lkEdges.filter (fun s' => decide (φ w ∈ s'))).length =
            (lkEdges₀.filter (fun s => decide (w ∈ s))).length := by
        intro w
        rw [hEdges_map, List.filter_map, List.length_map]
        have hPred : ((fun s' => decide (φ w ∈ s')) ∘ Finset.image φ) =
            (fun s => decide (w ∈ s)) := by
          funext s
          simp [Finset.mem_image, hφ.eq_iff]
        rw [hPred]
      have hConn' : IsSimpleGraphConn lkVerts lkEdges := by
        rw [hVerts_eq]
        refine ⟨hV₀_ne.image φ, ?_⟩
        intro u' hu' v' hv'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        have hWalk := hV₀_conn u hu v hv
        clear hu hv hu' hv'
        induction hWalk with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hStep ih =>
            rcases hStep with ⟨s, hs, hx_s, hy_s⟩
            refine Relation.ReflTransGen.tail ih ⟨s.image φ, ?_,
              Finset.mem_image_of_mem _ hx_s, Finset.mem_image_of_mem _ hy_s⟩
            rw [hEdges_map]
            exact List.mem_map.mpr ⟨s, hs, rfl⟩
      refine ⟨hConn', ?_, ?_⟩
      · intro hBd'
        obtain ⟨hCard2, hDeg12⟩ := hBdry₀ (hBdryEq.mp hBd')
        refine ⟨?_, ?_⟩
        · have hFiltEq : lkVerts.filter (fun u' => (lkEdges.filter (fun s' => decide (u' ∈ s'))).length = 1) =
              (lkVerts₀.filter (fun w => (lkEdges₀.filter (fun s => decide (w ∈ s))).length = 1)).image φ := by
            ext u'
            rw [hVerts_eq]
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨w, hw, rfl⟩, hdeg1⟩
              rw [hDeg_eq w] at hdeg1
              exact ⟨w, ⟨hw, hdeg1⟩, rfl⟩
            · rintro ⟨w, ⟨hw, hdeg1⟩, rfl⟩
              rw [← hDeg_eq w] at hdeg1
              exact ⟨⟨w, hw, rfl⟩, hdeg1⟩
          rw [hFiltEq, Finset.card_image_of_injective _ hφ]
          exact hCard2
        · intro u' hu'
          change u' ∈ lkVerts at hu'
          change (lkEdges.filter (fun s => decide (u' ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u' ∈ s))).length = 2
          rw [hVerts_eq] at hu'
          rcases Finset.mem_image.mp hu' with ⟨w, hw, rfl⟩
          rw [hDeg_eq w]
          exact hDeg12 w hw
      · intro hNotBd' u' hu'
        change u' ∈ lkVerts at hu'
        change (lkEdges.filter (fun s => decide (u' ∈ s))).length = 2
        have hDeg2 := hInt₀ (fun hBd₀ => hNotBd' (hBdryEq.mpr hBd₀))
        rw [hVerts_eq] at hu'
        rcases Finset.mem_image.mp hu' with ⟨w, hw, rfl⟩
        rw [hDeg_eq w]
        exact hDeg2 w hw
    have hConj2 : ∀ e' : Finset (Fin K'.n), e'.card = 2 → K'.isSimplexOf e' →
        let lkEdges := (K'.tets.filter (fun t => decide (e' ⊆ tetFinset t))).map (fun t => tetFinset t \ e')
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ e' ⊆ f) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ e' ⊆ f) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro e' he'_card he'_simp
      have hNotAB' : ¬ ({a', b'} ⊆ e') := by
        rcases he'_simp with ⟨_, t', ht', hsub⟩
        intro hab_sub
        exact hNotBothAB ht' ⟨hsub (hab_sub (by simp)), hsub (hab_sub (by simp))⟩
      by_cases hm_in : m ∈ e'
      · have hcard1 : (e'.erase m).card = 1 := by
          rw [Finset.card_erase_of_mem hm_in, he'_card]
        obtain ⟨w', hw'_eq⟩ := Finset.card_eq_one.mp hcard1
        have hw'_mem : w' ∈ e'.erase m := by rw [hw'_eq]; simp
        have hw'_ne_m : w' ≠ m := (Finset.mem_erase.mp hw'_mem).1
        have he'_eq : e' = {w', m} := by
          rw [← Finset.insert_erase hm_in, hw'_eq]
          ext u; simp [or_comm]
        have hw'_cast : ∃ x : Fin K.n, x.castSucc = w' := by
          revert hw'_ne_m
          refine Fin.lastCases ?_ ?_ w'
          · intro h; exact False.elim (h rfl)
          · intro x _; exact ⟨x, rfl⟩
        rcases hw'_cast with ⟨x, rfl⟩
        rw [he'_eq] at he'_simp ⊢
        by_cases hxa : x = a
        · subst x
          change _ ∧ _ ∧ _
          refine hTransportEdgeLk {a, b} {a', m} Fin.castSucc
            (Finset.card_pair hab) hEdge (Fin.castSucc_injective K.n) ?_ ?_
          · change (((K.tets.flatMap (stellarBisectEmitTet a b)).filter _).map _) = _
            rw [hFilterMap_flatMap, List.map_map]
            have hRhsEq : List.map (Finset.image Fin.castSucc ∘ fun t => tetFinset t \ {a, b})
                (K.tets.filter (fun t => decide (({a, b} : Finset (Fin K.n)) ⊆ tetFinset t))) =
                List.map (fun t => (tetFinset t \ {a, b}).image Fin.castSucc)
                  (K.tets.filter (fun t => decide (({a, b} : Finset (Fin K.n)) ⊆ tetFinset t))) := rfl
            rw [hRhsEq, ← hFlatMap_ite_map K.tets (fun t => decide (({a, b} : Finset (Fin K.n)) ⊆ tetFinset t))
              (fun t => (tetFinset t \ {a, b}).image Fin.castSucc)]
            refine hFlatMap_congr K.tets _ _ fun t _ => ?_
            by_cases hSub : ({a, b} : Finset (Fin K.n)) ⊆ tetFinset t
            · have ha_t : a ∈ tetFinset t := hSub (by simp)
              have hb_t : b ∈ tetFinset t := hSub (by simp)
              have hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t := ⟨ha_t, hb_t⟩
              simp only [decide_eq_true hSub, ↓reduceIte]
              unfold stellarBisectEmitTet
              simp only [decide_eq_true hSplit, ↓reduceIte]
              have h1 : decide (({a', m} : Finset (Fin K'.n)) ⊆ tetFinset (mapTet4 (phiBisect b) t)) = true := by
                refine decide_eq_true ?_
                rw [hTetMap]
                intro u' hu'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
                rcases hu' with rfl | rfl
                · exact Finset.mem_image.mpr ⟨a, ha_t, by simp [phiBisect, hab, a']⟩
                · exact Finset.mem_image.mpr ⟨b, hb_t, by simp [phiBisect, m]⟩
              have h2 : decide (({a', m} : Finset (Fin K'.n)) ⊆ tetFinset (mapTet4 (phiBisect a) t)) = false := by
                refine decide_eq_false fun hsub2 => ?_
                have ha'_in : a' ∈ tetFinset (mapTet4 (phiBisect a) t) := hsub2 (by simp)
                rw [hTetMap] at ha'_in
                rcases Finset.mem_image.mp ha'_in with ⟨u, _, hEq⟩
                unfold phiBisect at hEq
                split_ifs at hEq with hua
                · exact (Fin.castSucc_ne_last a) hEq.symm
                · exact hua (Fin.castSucc_injective K.n hEq)
              simp only [List.filter, h1, h2, List.map]
              congr 1
              have hPairImg : ({a', m} : Finset (Fin K'.n)) = ({a, b} : Finset (Fin K.n)).image (phiBisect b) := by
                ext u'; simp [phiBisect, hab, a', m]
              rw [hTetMap, hPairImg, hImgSdiff (hPhi_inj b)]
              refine Finset.image_congr fun u hu => ?_
              have hub : u ≠ b := fun hEq => (Finset.mem_sdiff.mp hu).2 (by simp [hEq])
              simp [phiBisect, hub]
            · simp only [decide_eq_false hSub, Bool.false_eq_true, ↓reduceIte]
              have hEmpty : ((stellarBisectEmitTet a b t).filter
                  (fun t' => decide (({a', m} : Finset (Fin K'.n)) ⊆ tetFinset t'))) = [] := by
                refine List.filter_eq_nil_iff.mpr fun t' ht' => ?_
                simp only [decide_eq_true_eq]
                intro hsub'
                obtain ⟨ha_t, hb_t⟩ := hLast_mem_parent ht' (hsub' (by simp))
                exact hSub (fun u hu => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl <;> assumption)
              rw [hEmpty]; rfl
          · constructor
            · rintro ⟨f', hf'_bdry, hsub'⟩
              rcases (hBdryFace_iff f').mp hf'_bdry with
                ⟨f₀, _, _, rfl⟩ | ⟨y, _, _, hBd, _⟩
              · exfalso
                have hm_f : m ∈ f₀.image Fin.castSucc := hsub' (by simp)
                rcases Finset.mem_image.mp hm_f with ⟨u, _, hEq⟩
                exact (Fin.castSucc_ne_last u) hEq
              · exact ⟨{a, b, y}, hBd, fun u hu => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                  rcases hu with rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)⟩
            · rintro ⟨f₀, hf₀_bdry, hab_f₀⟩
              have ha_f₀ : a ∈ f₀ := hab_f₀ (by simp)
              have hb_f₀ : b ∈ f₀ := hab_f₀ (by simp)
              have hcard1' : ((f₀.erase a).erase b).card = 1 := by
                have hb_er : b ∈ f₀.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb_f₀⟩
                rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha_f₀, hf₀_bdry.1]
              obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard1'
              have hy_mem : y ∈ (f₀.erase a).erase b := by rw [hy_eq]; simp
              have hyb : y ≠ b := (Finset.mem_erase.mp hy_mem).1
              have hya : y ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_mem).2).1
              have hf₀_eq : f₀ = {a, b, y} := by
                have hb_er : b ∈ f₀.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb_f₀⟩
                rw [← Finset.insert_erase ha_f₀, ← Finset.insert_erase hb_er, hy_eq]
              refine ⟨{a', y.castSucc, m},
                (hBdryFace_iff _).mpr (Or.inr ⟨y, hya, hyb, hf₀_eq ▸ hf₀_bdry, Or.inl rfl⟩), ?_⟩
              intro u' hu'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu' ⊢
              rcases hu' with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr rfl)
        · by_cases hxb : x = b
          · subst x
            change _ ∧ _ ∧ _
            refine hTransportEdgeLk {a, b} {b', m} Fin.castSucc
              (Finset.card_pair hab) hEdge (Fin.castSucc_injective K.n) ?_ ?_
            · change (((K.tets.flatMap (stellarBisectEmitTet a b)).filter _).map _) = _
              rw [hFilterMap_flatMap, List.map_map]
              have hRhsEq : List.map (Finset.image Fin.castSucc ∘ fun t => tetFinset t \ {a, b})
                  (K.tets.filter (fun t => decide (({a, b} : Finset (Fin K.n)) ⊆ tetFinset t))) =
                  List.map (fun t => (tetFinset t \ {a, b}).image Fin.castSucc)
                    (K.tets.filter (fun t => decide (({a, b} : Finset (Fin K.n)) ⊆ tetFinset t))) := rfl
              rw [hRhsEq, ← hFlatMap_ite_map K.tets (fun t => decide (({a, b} : Finset (Fin K.n)) ⊆ tetFinset t))
                (fun t => (tetFinset t \ {a, b}).image Fin.castSucc)]
              refine hFlatMap_congr K.tets _ _ fun t _ => ?_
              by_cases hSub : ({a, b} : Finset (Fin K.n)) ⊆ tetFinset t
              · have ha_t : a ∈ tetFinset t := hSub (by simp)
                have hb_t : b ∈ tetFinset t := hSub (by simp)
                have hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t := ⟨ha_t, hb_t⟩
                simp only [decide_eq_true hSub, ↓reduceIte]
                unfold stellarBisectEmitTet
                simp only [decide_eq_true hSplit, ↓reduceIte]
                have h1 : decide (({b', m} : Finset (Fin K'.n)) ⊆ tetFinset (mapTet4 (phiBisect b) t)) = false := by
                  refine decide_eq_false fun hsub1 => ?_
                  have hb'_in : b' ∈ tetFinset (mapTet4 (phiBisect b) t) := hsub1 (by simp)
                  rw [hTetMap] at hb'_in
                  rcases Finset.mem_image.mp hb'_in with ⟨u, _, hEq⟩
                  unfold phiBisect at hEq
                  split_ifs at hEq with hub
                  · exact (Fin.castSucc_ne_last b) hEq.symm
                  · exact hub (Fin.castSucc_injective K.n hEq)
                have h2 : decide (({b', m} : Finset (Fin K'.n)) ⊆ tetFinset (mapTet4 (phiBisect a) t)) = true := by
                  refine decide_eq_true ?_
                  rw [hTetMap]
                  intro u' hu'
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
                  rcases hu' with rfl | rfl
                  · exact Finset.mem_image.mpr ⟨b, hb_t, by simp [phiBisect, hab.symm, b']⟩
                  · exact Finset.mem_image.mpr ⟨a, ha_t, by simp [phiBisect, m]⟩
                simp only [List.filter, h1, h2, List.map]
                congr 1
                have hPairImg : ({b', m} : Finset (Fin K'.n)) = ({a, b} : Finset (Fin K.n)).image (phiBisect a) := by
                  ext u'; simp [phiBisect, hab.symm, b', m]; tauto
                rw [hTetMap, hPairImg, hImgSdiff (hPhi_inj a)]
                refine Finset.image_congr fun u hu => ?_
                have hua : u ≠ a := fun hEq => (Finset.mem_sdiff.mp hu).2 (by simp [hEq])
                simp [phiBisect, hua]
              · simp only [decide_eq_false hSub, Bool.false_eq_true, ↓reduceIte]
                have hEmpty : ((stellarBisectEmitTet a b t).filter
                    (fun t' => decide (({b', m} : Finset (Fin K'.n)) ⊆ tetFinset t'))) = [] := by
                  refine List.filter_eq_nil_iff.mpr fun t' ht' => ?_
                  simp only [decide_eq_true_eq]
                  intro hsub'
                  obtain ⟨ha_t, hb_t⟩ := hLast_mem_parent ht' (hsub' (by simp))
                  exact hSub (fun u hu => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl <;> assumption)
                rw [hEmpty]; rfl
            · constructor
              · rintro ⟨f', hf'_bdry, hsub'⟩
                rcases (hBdryFace_iff f').mp hf'_bdry with
                  ⟨f₀, _, _, rfl⟩ | ⟨y, _, _, hBd, _⟩
                · exfalso
                  have hm_f : m ∈ f₀.image Fin.castSucc := hsub' (by simp)
                  rcases Finset.mem_image.mp hm_f with ⟨u, _, hEq⟩
                  exact (Fin.castSucc_ne_last u) hEq
                · exact ⟨{a, b, y}, hBd, fun u hu => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                    rcases hu with rfl | rfl
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl rfl)⟩
              · rintro ⟨f₀, hf₀_bdry, hab_f₀⟩
                have ha_f₀ : a ∈ f₀ := hab_f₀ (by simp)
                have hb_f₀ : b ∈ f₀ := hab_f₀ (by simp)
                have hcard1' : ((f₀.erase a).erase b).card = 1 := by
                  have hb_er : b ∈ f₀.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb_f₀⟩
                  rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha_f₀, hf₀_bdry.1]
                obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard1'
                have hy_mem : y ∈ (f₀.erase a).erase b := by rw [hy_eq]; simp
                have hyb : y ≠ b := (Finset.mem_erase.mp hy_mem).1
                have hya : y ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_mem).2).1
                have hf₀_eq : f₀ = {a, b, y} := by
                  have hb_er : b ∈ f₀.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb_f₀⟩
                  rw [← Finset.insert_erase ha_f₀, ← Finset.insert_erase hb_er, hy_eq]
                refine ⟨{b', y.castSucc, m},
                  (hBdryFace_iff _).mpr (Or.inr ⟨y, hya, hyb, hf₀_eq ▸ hf₀_bdry, Or.inr rfl⟩), ?_⟩
                intro u' hu'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu' ⊢
                rcases hu' with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inr rfl)
          · let F₀ : Finset (Fin K.n) := {a, b, x}
            have hF₀_card : F₀.card = 3 := by
              dsimp [F₀]
              rw [Finset.card_insert_of_notMem (by simp [hab, Ne.symm hxa]),
                  Finset.card_insert_of_notMem (by simp [Ne.symm hxb]), Finset.card_singleton]
            have hF₀_simp : K.isSimplexOf F₀ := by
              rcases he'_simp with ⟨_, t', ht', hsub'⟩
              rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
              obtain ⟨ha_t, hb_t⟩ := hLast_mem_parent ht'_em (hsub' (by simp))
              have hx_t : x ∈ tetFinset t := hCast_mem_parent x ht'_em (hsub' (by simp))
              refine ⟨by simp [F₀], t, ht, fun u hu => ?_⟩
              simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl <;> assumption
            have hBdryE3 : (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ ({x.castSucc, m} : Finset (Fin K'.n)) ⊆ f') ↔
                K.isBdryFace F₀ := by
              constructor
              · rintro ⟨f', hf'_bdry, hsub'⟩
                rcases (hBdryFace_iff f').mp hf'_bdry with
                  ⟨f₀, _, _, rfl⟩ | ⟨y, hya, hyb, hBd, hOr⟩
                · exfalso
                  have hm_f : m ∈ f₀.image Fin.castSucc := hsub' (by simp)
                  rcases Finset.mem_image.mp hm_f with ⟨u, _, hEq⟩
                  exact (Fin.castSucc_ne_last u) hEq
                · have hx_in : x.castSucc ∈ f' := hsub' (by simp)
                  have hxy : x = y := by
                    rcases hOr with rfl | rfl
                    · simp only [Finset.mem_insert, Finset.mem_singleton, m,
                        (Fin.castSucc_ne_last x), or_false] at hx_in
                      rcases hx_in with h1 | h2
                      · exact False.elim (hxa (Fin.castSucc_injective K.n h1))
                      · exact Fin.castSucc_injective K.n h2
                    · simp only [Finset.mem_insert, Finset.mem_singleton, m,
                        (Fin.castSucc_ne_last x), or_false] at hx_in
                      rcases hx_in with h1 | h2
                      · exact False.elim (hxb (Fin.castSucc_injective K.n h1))
                      · exact Fin.castSucc_injective K.n h2
                  subst hxy; exact hBd
              · intro hBd
                refine ⟨{a', x.castSucc, m},
                  (hBdryFace_iff _).mpr (Or.inr ⟨x, hxa, hxb, hBd, Or.inl rfl⟩), ?_⟩
                intro u' hu'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu' ⊢
                rcases hu' with rfl | rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
            let L_abx := K.tets.filter (fun t => decide (F₀ ⊆ tetFinset t))
            have hEmitE3 : ∀ t ∈ K.tets,
                (((stellarBisectEmitTet a b t).filter
                  (fun t' => decide (({x.castSucc, m} : Finset (Fin K'.n)) ⊆ tetFinset t'))).map
                  (fun t' => tetFinset t' \ {x.castSucc, m})) =
                  if decide (F₀ ⊆ tetFinset t) then
                    [insert a' ((tetFinset t \ F₀).image Fin.castSucc),
                     insert b' ((tetFinset t \ F₀).image Fin.castSucc)]
                  else [] := by
              intro t _
              by_cases hSub : F₀ ⊆ tetFinset t
              · have ha_t : a ∈ tetFinset t := hSub (by simp [F₀])
                have hb_t : b ∈ tetFinset t := hSub (by simp [F₀])
                have hx_t : x ∈ tetFinset t := hSub (by simp [F₀])
                have hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t := ⟨ha_t, hb_t⟩
                simp only [decide_eq_true hSub, ↓reduceIte]
                unfold stellarBisectEmitTet
                simp only [decide_eq_true hSplit, ↓reduceIte]
                have h1 : decide (({x.castSucc, m} : Finset (Fin K'.n)) ⊆ tetFinset (mapTet4 (phiBisect b) t)) = true := by
                  refine decide_eq_true ?_
                  rw [hTetMap]
                  intro u' hu'
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
                  rcases hu' with rfl | rfl
                  · exact Finset.mem_image.mpr ⟨x, hx_t, by simp [phiBisect, hxb]⟩
                  · exact Finset.mem_image.mpr ⟨b, hb_t, by simp [phiBisect, m]⟩
                have h2 : decide (({x.castSucc, m} : Finset (Fin K'.n)) ⊆ tetFinset (mapTet4 (phiBisect a) t)) = true := by
                  refine decide_eq_true ?_
                  rw [hTetMap]
                  intro u' hu'
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
                  rcases hu' with rfl | rfl
                  · exact Finset.mem_image.mpr ⟨x, hx_t, by simp [phiBisect, hxa]⟩
                  · exact Finset.mem_image.mpr ⟨a, ha_t, by simp [phiBisect, m]⟩
                simp only [List.filter, h1, h2, List.map]
                congr 1
                · ext u'
                  rw [hTetMap]
                  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert,
                    Finset.mem_singleton, F₀]
                  constructor
                  · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
                    by_cases hub : u = b
                    · subst hub; exact False.elim (hnot (Or.inr (by simp [phiBisect, m])))
                    · simp only [phiBisect, hub, ↓reduceIte] at hnot ⊢
                      by_cases hua : u = a
                      · subst hua; exact Or.inl rfl
                      · have hux : u ≠ x := fun h => hnot (Or.inl (by rw [h]))
                        exact Or.inr ⟨u, ⟨hu, by simp [hua, hub, hux]⟩, rfl⟩
                  · rintro (rfl | ⟨u, ⟨hu, hnotF⟩, rfl⟩)
                    · refine ⟨⟨a, ha_t, by simp [phiBisect, hab, a']⟩, ?_⟩
                      rintro (h1 | h2)
                      · exact hxa (Fin.castSucc_injective K.n h1).symm
                      · exact (Fin.castSucc_ne_last a) h2
                    · simp only [not_or] at hnotF
                      refine ⟨⟨u, hu, by simp [phiBisect, hnotF.2.1]⟩, ?_⟩
                      rintro (h1 | h2)
                      · exact hnotF.2.2 (Fin.castSucc_injective K.n h1)
                      · exact (Fin.castSucc_ne_last u) h2
                · congr 1
                  ext u'
                  rw [hTetMap]
                  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert,
                    Finset.mem_singleton, F₀]
                  constructor
                  · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
                    by_cases hua : u = a
                    · subst hua; exact False.elim (hnot (Or.inr (by simp [phiBisect, m])))
                    · simp only [phiBisect, hua, ↓reduceIte] at hnot ⊢
                      by_cases hub : u = b
                      · subst hub; exact Or.inl rfl
                      · have hux : u ≠ x := fun h => hnot (Or.inl (by rw [h]))
                        exact Or.inr ⟨u, ⟨hu, by simp [hua, hub, hux]⟩, rfl⟩
                  · rintro (rfl | ⟨u, ⟨hu, hnotF⟩, rfl⟩)
                    · refine ⟨⟨b, hb_t, by simp [phiBisect, hab.symm, b']⟩, ?_⟩
                      rintro (h1 | h2)
                      · exact hxb (Fin.castSucc_injective K.n h1).symm
                      · exact (Fin.castSucc_ne_last b) h2
                    · simp only [not_or] at hnotF
                      refine ⟨⟨u, hu, by simp [phiBisect, hnotF.1]⟩, ?_⟩
                      rintro (h1 | h2)
                      · exact hnotF.2.2 (Fin.castSucc_injective K.n h1)
                      · exact (Fin.castSucc_ne_last u) h2
              · simp only [decide_eq_false hSub, Bool.false_eq_true, ↓reduceIte]
                have hEmpty : ((stellarBisectEmitTet a b t).filter
                    (fun t' => decide (({x.castSucc, m} : Finset (Fin K'.n)) ⊆ tetFinset t'))) = [] := by
                  refine List.filter_eq_nil_iff.mpr fun t' ht' => ?_
                  simp only [decide_eq_true_eq]
                  intro hsub'
                  obtain ⟨ha_t, hb_t⟩ := hLast_mem_parent ht' (hsub' (by simp))
                  have hx_t : x ∈ tetFinset t := hCast_mem_parent x ht' (hsub' (by simp))
                  exact hSub (fun u hu => by
                    simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl | rfl <;> assumption)
                rw [hEmpty]; rfl
            have hFlat_ite2 : ∀ {α γ : Type} (L : List α) (q : α → Bool) (G₁ G₂ : α → γ),
                L.flatMap (fun z => if q z then [G₁ z, G₂ z] else []) =
                  (L.filter q).flatMap (fun z => [G₁ z, G₂ z]) := by
              intro α γ L q G₁ G₂
              induction L with
              | nil => rfl
              | cons z zs ih =>
                  rw [List.flatMap_cons]
                  cases hq : q z <;> simp [hq, ih]
            let lkEdges := (K'.tets.filter (fun t => decide (({x.castSucc, m} : Finset (Fin K'.n)) ⊆ tetFinset t))).map
              (fun t => tetFinset t \ {x.castSucc, m})
            let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
            have hLkEdges_eq : lkEdges = L_abx.flatMap (fun t =>
                [insert a' ((tetFinset t \ F₀).image Fin.castSucc),
                 insert b' ((tetFinset t \ F₀).image Fin.castSucc)]) := by
              change (((K.tets.flatMap (stellarBisectEmitTet a b)).filter _).map _) = _
              rw [hFilterMap_flatMap, hFlatMap_congr K.tets _ _ hEmitE3, hFlat_ite2]
            have hFourthVert : ∀ t ∈ L_abx, ∃ y : Fin K.n,
                y ≠ a ∧ y ≠ b ∧ y ≠ x ∧ tetFinset t = insert y F₀ ∧ tetFinset t \ F₀ = {y} := by
              intro t ht_L
              rcases List.mem_filter.mp ht_L with ⟨ht, hSub_dec⟩
              have hSub : F₀ ⊆ tetFinset t := of_decide_eq_true hSub_dec
              have hcard1' : (tetFinset t \ F₀).card = 1 := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSub, hCard4 t ht, hF₀_card]
              obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard1'
              have hy_mem : y ∈ tetFinset t \ F₀ := by rw [hy_eq]; simp
              rcases Finset.mem_sdiff.mp hy_mem with ⟨hy_t, hy_notF⟩
              simp only [F₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hy_notF
              refine ⟨y, hy_notF.1, hy_notF.2.1, hy_notF.2.2, ?_, hy_eq⟩
              ext u
              constructor
              · intro hu
                by_cases huF : u ∈ F₀
                · exact Finset.mem_insert_of_mem huF
                · have hu_s : u ∈ tetFinset t \ F₀ := Finset.mem_sdiff.mpr ⟨hu, huF⟩
                  rw [hy_eq] at hu_s
                  rw [Finset.mem_singleton.mp hu_s]
                  exact Finset.mem_insert_self _ _
              · intro hu
                rcases Finset.mem_insert.mp hu with rfl | huF
                · exact hy_t
                · exact hSub huF
            rcases hFaceDegK F₀ hF₀_card hF₀_simp with hLen1 | hLen2
            · change L_abx.length = 1 at hLen1
              obtain ⟨t₁, ht₁_eq⟩ := List.length_eq_one_iff.mp hLen1
              have ht₁_mem : t₁ ∈ L_abx := by rw [ht₁_eq]; simp
              obtain ⟨y₁, hy₁a, hy₁b, _, _, hy₁_sdiff⟩ := hFourthVert t₁ ht₁_mem
              let y₁' : Fin K'.n := y₁.castSucc
              have ha'b' : a' ≠ b' := fun h => hab (Fin.castSucc_injective K.n h)
              have hy₁a' : y₁' ≠ a' := fun h => hy₁a (Fin.castSucc_injective K.n h)
              have hy₁b' : y₁' ≠ b' := fun h => hy₁b (Fin.castSucc_injective K.n h)
              have hEdges1 : lkEdges = [{a', y₁'}, {b', y₁'}] := by
                rw [hLkEdges_eq, ht₁_eq, List.flatMap_singleton, hy₁_sdiff]
                simp [y₁']
              have hVerts1 : lkVerts = {a', b', y₁'} := by
                ext u'
                simp only [lkVerts, hEdges1, Finset.mem_filter, Finset.mem_univ, true_and,
                  List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
                  Finset.mem_insert, Finset.mem_singleton]
                tauto
              have hAdj_ay : ∃ c ∈ lkEdges, a' ∈ c ∧ y₁' ∈ c :=
                ⟨{a', y₁'}, by rw [hEdges1]; simp, by simp, by simp⟩
              have hAdj_ya : ∃ c ∈ lkEdges, y₁' ∈ c ∧ a' ∈ c :=
                ⟨{a', y₁'}, by rw [hEdges1]; simp, by simp, by simp⟩
              have hAdj_by : ∃ c ∈ lkEdges, b' ∈ c ∧ y₁' ∈ c :=
                ⟨{b', y₁'}, by rw [hEdges1]; simp, by simp, by simp⟩
              have hAdj_yb : ∃ c ∈ lkEdges, y₁' ∈ c ∧ b' ∈ c :=
                ⟨{b', y₁'}, by rw [hEdges1]; simp, by simp, by simp⟩
              have hConn1 : IsSimpleGraphConn lkVerts lkEdges := by
                rw [hVerts1]
                refine ⟨by simp, fun u hu v hv => ?_⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
                rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
                · exact Relation.ReflTransGen.refl
                · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hAdj_ay) hAdj_yb
                · exact Relation.ReflTransGen.single hAdj_ay
                · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hAdj_by) hAdj_ya
                · exact Relation.ReflTransGen.refl
                · exact Relation.ReflTransGen.single hAdj_by
                · exact Relation.ReflTransGen.single hAdj_ya
                · exact Relation.ReflTransGen.single hAdj_yb
                · exact Relation.ReflTransGen.refl
              have hDeg_a : (lkEdges.filter (fun s => decide (a' ∈ s))).length = 1 := by
                rw [hEdges1]; simp [List.filter, ha'b', hy₁a'.symm]
              have hDeg_b : (lkEdges.filter (fun s => decide (b' ∈ s))).length = 1 := by
                rw [hEdges1]; simp [List.filter, ha'b'.symm, hy₁b'.symm]
              have hDeg_y : (lkEdges.filter (fun s => decide (y₁' ∈ s))).length = 2 := by
                rw [hEdges1]; simp [List.filter]
              refine ⟨hConn1, ?_, ?_⟩
              · intro _
                refine ⟨?_, ?_⟩
                · have hFilt1 : lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
                      {a', b'} := by
                    ext u'
                    rw [hVerts1]
                    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl | rfl, hdeg⟩
                      · exact Or.inl rfl
                      · exact Or.inr rfl
                      · rw [hDeg_y] at hdeg; omega
                    · rintro (rfl | rfl)
                      · exact ⟨Or.inl rfl, hDeg_a⟩
                      · exact ⟨Or.inr (Or.inl rfl), hDeg_b⟩
                  rw [hFilt1, Finset.card_pair ha'b']
                · intro u' hu'
                  change u' ∈ lkVerts at hu'
                  change (lkEdges.filter (fun s => decide (u' ∈ s))).length = 1 ∨
                    (lkEdges.filter (fun s => decide (u' ∈ s))).length = 2
                  rw [hVerts1] at hu'
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
                  rcases hu' with rfl | rfl | rfl
                  · exact Or.inl hDeg_a
                  · exact Or.inl hDeg_b
                  · exact Or.inr hDeg_y
              · intro hNotBd
                exact False.elim (hNotBd (hBdryE3.mpr ⟨hF₀_card, hLen1⟩))
            · change L_abx.length = 2 at hLen2
              obtain ⟨t₁, t₂, ht₁₂_eq⟩ := List.length_eq_two.mp hLen2
              have hL_nodup : L_abx.Nodup := hTets_nodup.filter _
              rw [ht₁₂_eq] at hL_nodup
              have ht₁_ne_t₂ : t₁ ≠ t₂ := by
                rcases List.nodup_cons.mp hL_nodup with ⟨hnot, _⟩
                exact fun hEq => hnot (by simp [hEq])
              have ht₁_mem : t₁ ∈ L_abx := by rw [ht₁₂_eq]; simp
              have ht₂_mem : t₂ ∈ L_abx := by rw [ht₁₂_eq]; simp
              obtain ⟨y₁, hy₁a, hy₁b, _, ht₁_set, hy₁_sdiff⟩ := hFourthVert t₁ ht₁_mem
              obtain ⟨y₂, hy₂a, hy₂b, _, ht₂_set, hy₂_sdiff⟩ := hFourthVert t₂ ht₂_mem
              have hy₁_ne_y₂ : y₁ ≠ y₂ := by
                intro hEq
                have ht₁_K : t₁ ∈ K.tets := (List.mem_filter.mp ht₁_mem).1
                have ht₂_K : t₂ ∈ K.tets := (List.mem_filter.mp ht₂_mem).1
                have hSetEq : tetFinset t₁ = tetFinset t₂ := by rw [ht₁_set, ht₂_set, hEq]
                exact ht₁_ne_t₂ (hTetInj t₁ ht₁_K t₂ ht₂_K hSetEq)
              let y₁' : Fin K'.n := y₁.castSucc
              let y₂' : Fin K'.n := y₂.castSucc
              have ha'b' : a' ≠ b' := fun h => hab (Fin.castSucc_injective K.n h)
              have hy₁a' : y₁' ≠ a' := fun h => hy₁a (Fin.castSucc_injective K.n h)
              have hy₁b' : y₁' ≠ b' := fun h => hy₁b (Fin.castSucc_injective K.n h)
              have hy₂a' : y₂' ≠ a' := fun h => hy₂a (Fin.castSucc_injective K.n h)
              have hy₂b' : y₂' ≠ b' := fun h => hy₂b (Fin.castSucc_injective K.n h)
              have hy₁y₂' : y₁' ≠ y₂' := fun h => hy₁_ne_y₂ (Fin.castSucc_injective K.n h)
              have hEdges2 : lkEdges = [{a', y₁'}, {b', y₁'}, {a', y₂'}, {b', y₂'}] := by
                rw [hLkEdges_eq, ht₁₂_eq]
                simp [List.flatMap, hy₁_sdiff, hy₂_sdiff, y₁', y₂']
              have hVerts2 : lkVerts = {a', b', y₁', y₂'} := by
                ext u'
                simp only [lkVerts, hEdges2, Finset.mem_filter, Finset.mem_univ, true_and,
                  List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
                  Finset.mem_insert, Finset.mem_singleton]
                tauto
              have hToA : ∀ u' ∈ ({a', b', y₁', y₂'} : Finset (Fin K'.n)),
                  Relation.ReflTransGen (fun p q => ∃ c ∈ lkEdges, p ∈ c ∧ q ∈ c) u' a' := by
                intro u' hu'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
                rcases hu' with rfl | rfl | rfl | rfl
                · exact Relation.ReflTransGen.refl
                · have hStep1 : ∃ c ∈ lkEdges, b' ∈ c ∧ y₁' ∈ c :=
                    ⟨{b', y₁'}, by rw [hEdges2]; simp, by simp, by simp⟩
                  have hStep2 : ∃ c ∈ lkEdges, y₁' ∈ c ∧ a' ∈ c :=
                    ⟨{a', y₁'}, by rw [hEdges2]; simp, by simp, by simp⟩
                  exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hStep1) hStep2
                · exact Relation.ReflTransGen.single ⟨{a', y₁'}, by rw [hEdges2]; simp, by simp, by simp⟩
                · exact Relation.ReflTransGen.single ⟨{a', y₂'}, by rw [hEdges2]; simp, by simp, by simp⟩
              have hSymmWalk : ∀ {p q : Fin K'.n},
                  Relation.ReflTransGen (fun r₁ r₂ => ∃ c ∈ lkEdges, r₁ ∈ c ∧ r₂ ∈ c) p q →
                  Relation.ReflTransGen (fun r₁ r₂ => ∃ c ∈ lkEdges, r₁ ∈ c ∧ r₂ ∈ c) q p := by
                intro p q hW
                induction hW with
                | refl => exact Relation.ReflTransGen.refl
                | tail _ hStep ih =>
                    rcases hStep with ⟨c, hc, h1, h2⟩
                    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨c, hc, h2, h1⟩) ih
              have hConn2 : IsSimpleGraphConn lkVerts lkEdges := by
                rw [hVerts2]
                exact ⟨by simp, fun u hu v hv =>
                  Relation.ReflTransGen.trans (hToA u hu) (hSymmWalk (hToA v hv))⟩
              refine ⟨hConn2, ?_, ?_⟩
              · intro hBd
                have hBdF := hBdryE3.mp hBd
                have h1 := hBdF.2
                change L_abx.length = 1 at h1
                omega
              · intro _ u' hu'
                change u' ∈ lkVerts at hu'
                change (lkEdges.filter (fun s => decide (u' ∈ s))).length = 2
                rw [hVerts2] at hu'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
                rcases hu' with rfl | rfl | rfl | rfl
                · rw [hEdges2]; simp [List.filter, ha'b', hy₁a'.symm, hy₂a'.symm]
                · rw [hEdges2]; simp [List.filter, ha'b'.symm, hy₁b'.symm, hy₂b'.symm]
                · rw [hEdges2]; simp [List.filter, hy₁a', hy₁b', hy₁y₂']
                · rw [hEdges2]; simp [List.filter, hy₂a', hy₂b', hy₁y₂'.symm]
      · let e₀ : Finset (Fin K.n) := Finset.univ.filter (fun i => i.castSucc ∈ e')
        have he'_eq : e' = e₀.image Fin.castSucc := by
          ext u'
          refine Fin.lastCases ?_ ?_ u'
          · simp [m, hm_in]
          · intro i; simp [e₀]
        have he₀_card : e₀.card = 2 := by
          have h1 := he'_card
          rw [he'_eq, Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)] at h1
          exact h1
        have he₀_simp : K.isSimplexOf e₀ := by
          rcases he'_simp with ⟨_, t', ht', hsub'⟩
          rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_em⟩
          refine ⟨Finset.card_pos.mp (show 0 < e₀.card by omega), t, ht, fun u hu =>
            hCast_mem_parent u ht'_em (hsub' (by rw [he'_eq]; exact Finset.mem_image_of_mem _ hu))⟩
        have hNotAB_e₀ : ¬ ({a, b} ⊆ e₀) := by
          intro hab_sub
          apply hNotAB'
          rw [he'_eq]
          intro u' hu'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
          rcases hu' with rfl | rfl
          · exact Finset.mem_image_of_mem _ (hab_sub (by simp))
          · exact Finset.mem_image_of_mem _ (hab_sub (by simp))
        by_cases ha_e : a ∈ e₀
        · have hb_not_e : b ∉ e₀ := fun hb_e => hNotAB_e₀ (fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> assumption)
          have hcard1 : (e₀.erase a).card = 1 := by
            rw [Finset.card_erase_of_mem ha_e, he₀_card]
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
          have hx_mem : x ∈ e₀.erase a := by rw [hx_eq]; simp
          have hxa : x ≠ a := (Finset.mem_erase.mp hx_mem).1
          have hx_e : x ∈ e₀ := (Finset.mem_erase.mp hx_mem).2
          have hxb : x ≠ b := fun hEq => hb_not_e (hEq ▸ hx_e)
          have he₀_eq : e₀ = {a, x} := by rw [← Finset.insert_erase ha_e, hx_eq]
          have he'_ax : e' = {a', x.castSucc} := by
            rw [he'_eq, he₀_eq]; ext u'; simp [a']
          rw [he'_ax]
          change _ ∧ _ ∧ _
          refine hTransportEdgeLk {a, x} {a', x.castSucc} (phiBisect b)
            (he₀_eq ▸ he₀_card) (he₀_eq ▸ he₀_simp) (hPhi_inj b) ?_ ?_
          · change (((K.tets.flatMap (stellarBisectEmitTet a b)).filter _).map _) = _
            rw [hFilterMap_flatMap, List.map_map]
            have hRhsEq : List.map (Finset.image (phiBisect b) ∘ fun t => tetFinset t \ {a, x})
                (K.tets.filter (fun t => decide (({a, x} : Finset (Fin K.n)) ⊆ tetFinset t))) =
                List.map (fun t => (tetFinset t \ {a, x}).image (phiBisect b))
                  (K.tets.filter (fun t => decide (({a, x} : Finset (Fin K.n)) ⊆ tetFinset t))) := rfl
            rw [hRhsEq, ← hFlatMap_ite_map K.tets (fun t => decide (({a, x} : Finset (Fin K.n)) ⊆ tetFinset t))
              (fun t => (tetFinset t \ {a, x}).image (phiBisect b))]
            refine hFlatMap_congr K.tets _ _ fun t _ => ?_
            have hPairPhi : ({a', x.castSucc} : Finset (Fin K'.n)) = ({a, x} : Finset (Fin K.n)).image (phiBisect b) := by
              ext u'; simp [phiBisect, hab, hxb, a']
            by_cases hSub : ({a, x} : Finset (Fin K.n)) ⊆ tetFinset t
            · have ha_t : a ∈ tetFinset t := hSub (by simp)
              have hx_t : x ∈ tetFinset t := hSub (by simp)
              simp only [decide_eq_true hSub, ↓reduceIte]
              unfold stellarBisectEmitTet
              by_cases hb_t : b ∈ tetFinset t
              · have hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t := ⟨ha_t, hb_t⟩
                simp only [decide_eq_true hSplit, ↓reduceIte]
                have h1 : decide (({a', x.castSucc} : Finset (Fin K'.n)) ⊆ tetFinset (mapTet4 (phiBisect b) t)) = true := by
                  refine decide_eq_true ?_
                  rw [hTetMap, hPairPhi]
                  exact Finset.image_subset_image hSub
                have h2 : decide (({a', x.castSucc} : Finset (Fin K'.n)) ⊆ tetFinset (mapTet4 (phiBisect a) t)) = false := by
                  refine decide_eq_false fun hsub2 => ?_
                  have ha'_in : a' ∈ tetFinset (mapTet4 (phiBisect a) t) := hsub2 (by simp)
                  rw [hTetMap] at ha'_in
                  rcases Finset.mem_image.mp ha'_in with ⟨u, _, hEq⟩
                  unfold phiBisect at hEq
                  split_ifs at hEq with hua
                  · exact (Fin.castSucc_ne_last a) hEq.symm
                  · exact hua (Fin.castSucc_injective K.n hEq)
                simp only [List.filter, h1, h2, List.map]
                congr 1
                rw [hTetMap, hPairPhi, hImgSdiff (hPhi_inj b)]
              · have hNotSplit : ¬ (a ∈ tetFinset t ∧ b ∈ tetFinset t) := fun h => hb_t h.2
                simp only [decide_eq_false hNotSplit, Bool.false_eq_true, ↓reduceIte]
                have hPairCast : ({a', x.castSucc} : Finset (Fin K'.n)) = ({a, x} : Finset (Fin K.n)).image Fin.castSucc := by
                  ext u'; simp [a']
                have h1 : decide (({a', x.castSucc} : Finset (Fin K'.n)) ⊆ tetFinset (mapTet4 Fin.castSucc t)) = true := by
                  refine decide_eq_true ?_
                  rw [hTetMap, hPairCast]
                  exact Finset.image_subset_image hSub
                simp only [List.filter, h1, List.map]
                congr 1
                rw [hTetMap, hPairCast, hImgSdiff (Fin.castSucc_injective K.n)]
                refine Finset.image_congr fun u hu => ?_
                have hub : u ≠ b := fun hEq => hb_t (hEq ▸ (Finset.mem_sdiff.mp hu).1)
                simp [phiBisect, hub]
            · simp only [decide_eq_false hSub, Bool.false_eq_true, ↓reduceIte]
              have hEmpty : ((stellarBisectEmitTet a b t).filter
                  (fun t' => decide (({a', x.castSucc} : Finset (Fin K'.n)) ⊆ tetFinset t'))) = [] := by
                refine List.filter_eq_nil_iff.mpr fun t' ht' => ?_
                simp only [decide_eq_true_eq]
                intro hsub'
                have ha_t := hCast_mem_parent a ht' (hsub' (by simp [a']))
                have hx_t := hCast_mem_parent x ht' (hsub' (by simp))
                exact hSub (fun u hu => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl <;> assumption)
              rw [hEmpty]; rfl
          · constructor
            · rintro ⟨f', hf'_bdry, hsub'⟩
              rcases (hBdryFace_iff f').mp hf'_bdry with
                ⟨f₀, hBd, _, rfl⟩ | ⟨y, hya, hyb, hBd, rfl | rfl⟩
              · refine ⟨f₀, hBd, fun u hu => ?_⟩
                have hu' : u.castSucc ∈ f₀.image Fin.castSucc := by
                  apply hsub'
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                  rcases hu with rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                rcases Finset.mem_image.mp hu' with ⟨v, hv, hEq⟩
                rwa [Fin.castSucc_injective K.n hEq] at hv
              · have hx_in : x.castSucc ∈ ({a', y.castSucc, m} : Finset (Fin K'.n)) := hsub' (by simp)
                simp only [Finset.mem_insert, Finset.mem_singleton, m, (Fin.castSucc_ne_last x), or_false] at hx_in
                have hxy : x = y := by
                  rcases hx_in with h1 | h2
                  · exact False.elim (hxa (Fin.castSucc_injective K.n h1))
                  · exact Fin.castSucc_injective K.n h2
                subst y
                exact ⟨{a, b, x}, hBd, fun u hu => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                  rcases hu with rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr rfl)⟩
              · exfalso
                have ha'_in : a' ∈ ({b', y.castSucc, m} : Finset (Fin K'.n)) := hsub' (by simp)
                simp only [Finset.mem_insert, Finset.mem_singleton, a', m, (Fin.castSucc_ne_last a), or_false] at ha'_in
                rcases ha'_in with h1 | h2
                · exact hab (Fin.castSucc_injective K.n h1)
                · exact hya (Fin.castSucc_injective K.n h2).symm
            · rintro ⟨f₀, hf₀_bdry, hsub₀⟩
              by_cases hAB_f₀ : ({a, b} : Finset (Fin K.n)) ⊆ f₀
              · have hf₀_eq : f₀ = {a, b, x} := by
                  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
                  · intro u hu
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl | rfl
                    · exact hAB_f₀ (by simp)
                    · exact hAB_f₀ (by simp)
                    · exact hsub₀ (by simp)
                  · rw [hf₀_bdry.1, Finset.card_insert_of_notMem (by simp [hab, Ne.symm hxa]),
                        Finset.card_insert_of_notMem (by simp [Ne.symm hxb]), Finset.card_singleton]
                refine ⟨{a', x.castSucc, m},
                  (hBdryFace_iff _).mpr (Or.inr ⟨x, hxa, hxb, hf₀_eq ▸ hf₀_bdry, Or.inl rfl⟩), ?_⟩
                intro u' hu'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu' ⊢
                rcases hu' with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
              · refine ⟨f₀.image Fin.castSucc,
                  (hBdryFace_iff _).mpr (Or.inl ⟨f₀, hf₀_bdry, hAB_f₀, rfl⟩), ?_⟩
                intro u' hu'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
                rcases hu' with rfl | rfl
                · exact Finset.mem_image_of_mem _ (hsub₀ (by simp))
                · exact Finset.mem_image_of_mem _ (hsub₀ (by simp))
        · by_cases hb_e : b ∈ e₀
          · have hcard1 : (e₀.erase b).card = 1 := by
              rw [Finset.card_erase_of_mem hb_e, he₀_card]
            obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
            have hx_mem : x ∈ e₀.erase b := by rw [hx_eq]; simp
            have hxb : x ≠ b := (Finset.mem_erase.mp hx_mem).1
            have hx_e : x ∈ e₀ := (Finset.mem_erase.mp hx_mem).2
            have hxa : x ≠ a := fun hEq => ha_e (hEq ▸ hx_e)
            have he₀_eq : e₀ = {b, x} := by rw [← Finset.insert_erase hb_e, hx_eq]
            have he'_bx : e' = {b', x.castSucc} := by
              rw [he'_eq, he₀_eq]; ext u'; simp [b']
            rw [he'_bx]
            change _ ∧ _ ∧ _
            refine hTransportEdgeLk {b, x} {b', x.castSucc} (phiBisect a)
              (he₀_eq ▸ he₀_card) (he₀_eq ▸ he₀_simp) (hPhi_inj a) ?_ ?_
            · change (((K.tets.flatMap (stellarBisectEmitTet a b)).filter _).map _) = _
              rw [hFilterMap_flatMap, List.map_map]
              have hRhsEq : List.map (Finset.image (phiBisect a) ∘ fun t => tetFinset t \ {b, x})
                  (K.tets.filter (fun t => decide (({b, x} : Finset (Fin K.n)) ⊆ tetFinset t))) =
                  List.map (fun t => (tetFinset t \ {b, x}).image (phiBisect a))
                    (K.tets.filter (fun t => decide (({b, x} : Finset (Fin K.n)) ⊆ tetFinset t))) := rfl
              rw [hRhsEq, ← hFlatMap_ite_map K.tets (fun t => decide (({b, x} : Finset (Fin K.n)) ⊆ tetFinset t))
                (fun t => (tetFinset t \ {b, x}).image (phiBisect a))]
              refine hFlatMap_congr K.tets _ _ fun t _ => ?_
              have hPairPhi : ({b', x.castSucc} : Finset (Fin K'.n)) = ({b, x} : Finset (Fin K.n)).image (phiBisect a) := by
                ext u'; simp [phiBisect, hab.symm, hxa, b']
              by_cases hSub : ({b, x} : Finset (Fin K.n)) ⊆ tetFinset t
              · have hb_t : b ∈ tetFinset t := hSub (by simp)
                have hx_t : x ∈ tetFinset t := hSub (by simp)
                simp only [decide_eq_true hSub, ↓reduceIte]
                unfold stellarBisectEmitTet
                by_cases ha_t : a ∈ tetFinset t
                · have hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t := ⟨ha_t, hb_t⟩
                  simp only [decide_eq_true hSplit, ↓reduceIte]
                  have h1 : decide (({b', x.castSucc} : Finset (Fin K'.n)) ⊆ tetFinset (mapTet4 (phiBisect b) t)) = false := by
                    refine decide_eq_false fun hsub1 => ?_
                    have hb'_in : b' ∈ tetFinset (mapTet4 (phiBisect b) t) := hsub1 (by simp)
                    rw [hTetMap] at hb'_in
                    rcases Finset.mem_image.mp hb'_in with ⟨u, _, hEq⟩
                    unfold phiBisect at hEq
                    split_ifs at hEq with hub
                    · exact (Fin.castSucc_ne_last b) hEq.symm
                    · exact hub (Fin.castSucc_injective K.n hEq)
                  have h2 : decide (({b', x.castSucc} : Finset (Fin K'.n)) ⊆ tetFinset (mapTet4 (phiBisect a) t)) = true := by
                    refine decide_eq_true ?_
                    rw [hTetMap, hPairPhi]
                    exact Finset.image_subset_image hSub
                  simp only [List.filter, h1, h2, List.map]
                  congr 1
                  rw [hTetMap, hPairPhi, hImgSdiff (hPhi_inj a)]
                · have hNotSplit : ¬ (a ∈ tetFinset t ∧ b ∈ tetFinset t) := fun h => ha_t h.1
                  simp only [decide_eq_false hNotSplit, Bool.false_eq_true, ↓reduceIte]
                  have hPairCast : ({b', x.castSucc} : Finset (Fin K'.n)) = ({b, x} : Finset (Fin K.n)).image Fin.castSucc := by
                    ext u'; simp [b']
                  have h1 : decide (({b', x.castSucc} : Finset (Fin K'.n)) ⊆ tetFinset (mapTet4 Fin.castSucc t)) = true := by
                    refine decide_eq_true ?_
                    rw [hTetMap, hPairCast]
                    exact Finset.image_subset_image hSub
                  simp only [List.filter, h1, List.map]
                  congr 1
                  rw [hTetMap, hPairCast, hImgSdiff (Fin.castSucc_injective K.n)]
                  refine Finset.image_congr fun u hu => ?_
                  have hua : u ≠ a := fun hEq => ha_t (hEq ▸ (Finset.mem_sdiff.mp hu).1)
                  simp [phiBisect, hua]
              · simp only [decide_eq_false hSub, Bool.false_eq_true, ↓reduceIte]
                have hEmpty : ((stellarBisectEmitTet a b t).filter
                    (fun t' => decide (({b', x.castSucc} : Finset (Fin K'.n)) ⊆ tetFinset t'))) = [] := by
                  refine List.filter_eq_nil_iff.mpr fun t' ht' => ?_
                  simp only [decide_eq_true_eq]
                  intro hsub'
                  have hb_t := hCast_mem_parent b ht' (hsub' (by simp [b']))
                  have hx_t := hCast_mem_parent x ht' (hsub' (by simp))
                  exact hSub (fun u hu => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl <;> assumption)
                rw [hEmpty]; rfl
            · constructor
              · rintro ⟨f', hf'_bdry, hsub'⟩
                rcases (hBdryFace_iff f').mp hf'_bdry with
                  ⟨f₀, hBd, _, rfl⟩ | ⟨y, hya, hyb, hBd, rfl | rfl⟩
                · refine ⟨f₀, hBd, fun u hu => ?_⟩
                  have hu' : u.castSucc ∈ f₀.image Fin.castSucc := by
                    apply hsub'
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                    rcases hu with rfl | rfl
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                  rcases Finset.mem_image.mp hu' with ⟨v, hv, hEq⟩
                  rwa [Fin.castSucc_injective K.n hEq] at hv
                · exfalso
                  have hb'_in : b' ∈ ({a', y.castSucc, m} : Finset (Fin K'.n)) := hsub' (by simp)
                  simp only [Finset.mem_insert, Finset.mem_singleton, b', m, (Fin.castSucc_ne_last b), or_false] at hb'_in
                  rcases hb'_in with h1 | h2
                  · exact hab.symm (Fin.castSucc_injective K.n h1)
                  · exact hyb (Fin.castSucc_injective K.n h2).symm
                · have hx_in : x.castSucc ∈ ({b', y.castSucc, m} : Finset (Fin K'.n)) := hsub' (by simp)
                  simp only [Finset.mem_insert, Finset.mem_singleton, m, (Fin.castSucc_ne_last x), or_false] at hx_in
                  have hxy : x = y := by
                    rcases hx_in with h1 | h2
                    · exact False.elim (hxb (Fin.castSucc_injective K.n h1))
                    · exact Fin.castSucc_injective K.n h2
                  subst y
                  exact ⟨{a, b, x}, hBd, fun u hu => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
                    rcases hu with rfl | rfl
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr rfl)⟩
              · rintro ⟨f₀, hf₀_bdry, hsub₀⟩
                by_cases hAB_f₀ : ({a, b} : Finset (Fin K.n)) ⊆ f₀
                · have hf₀_eq : f₀ = {a, b, x} := by
                    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
                    · intro u hu
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with rfl | rfl | rfl
                      · exact hAB_f₀ (by simp)
                      · exact hAB_f₀ (by simp)
                      · exact hsub₀ (by simp)
                    · rw [hf₀_bdry.1, Finset.card_insert_of_notMem (by simp [hab, Ne.symm hxa]),
                          Finset.card_insert_of_notMem (by simp [Ne.symm hxb]), Finset.card_singleton]
                  refine ⟨{b', x.castSucc, m},
                    (hBdryFace_iff _).mpr (Or.inr ⟨x, hxa, hxb, hf₀_eq ▸ hf₀_bdry, Or.inr rfl⟩), ?_⟩
                  intro u' hu'
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu' ⊢
                  rcases hu' with rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                · refine ⟨f₀.image Fin.castSucc,
                    (hBdryFace_iff _).mpr (Or.inl ⟨f₀, hf₀_bdry, hAB_f₀, rfl⟩), ?_⟩
                  intro u' hu'
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
                  rcases hu' with rfl | rfl
                  · exact Finset.mem_image_of_mem _ (hsub₀ (by simp))
                  · exact Finset.mem_image_of_mem _ (hsub₀ (by simp))
          · have hBdryE4 : (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ e' ⊆ f') ↔
                (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ e₀ ⊆ f₀) := by
              constructor
              · rintro ⟨f', hf'_bdry, hsub'⟩
                rcases (hBdryFace_iff f').mp hf'_bdry with
                  ⟨f₀, hBd, _, rfl⟩ | ⟨y, hya, hyb, _, rfl | rfl⟩
                · refine ⟨f₀, hBd, fun u hu => ?_⟩
                  have hu' : u.castSucc ∈ f₀.image Fin.castSucc :=
                    hsub' (by rw [he'_eq]; exact Finset.mem_image_of_mem _ hu)
                  rcases Finset.mem_image.mp hu' with ⟨v, hv, hEq⟩
                  rwa [Fin.castSucc_injective K.n hEq] at hv
                · exfalso
                  have he₀_sub_y : e₀ ⊆ {y} := by
                    intro u hu
                    have hu' : u.castSucc ∈ ({a', y.castSucc, m} : Finset (Fin K'.n)) :=
                      hsub' (by rw [he'_eq]; exact Finset.mem_image_of_mem _ hu)
                    simp only [Finset.mem_insert, Finset.mem_singleton, m, (Fin.castSucc_ne_last u),
                      or_false] at hu'
                    rcases hu' with h1 | h2
                    · exact False.elim (ha_e ((Fin.castSucc_injective K.n h1) ▸ hu))
                    · simp [Fin.castSucc_injective K.n h2]
                  have := Finset.card_le_card he₀_sub_y
                  simp [he₀_card] at this
                · exfalso
                  have he₀_sub_y : e₀ ⊆ {y} := by
                    intro u hu
                    have hu' : u.castSucc ∈ ({b', y.castSucc, m} : Finset (Fin K'.n)) :=
                      hsub' (by rw [he'_eq]; exact Finset.mem_image_of_mem _ hu)
                    simp only [Finset.mem_insert, Finset.mem_singleton, m, (Fin.castSucc_ne_last u),
                      or_false] at hu'
                    rcases hu' with h1 | h2
                    · exact False.elim (hb_e ((Fin.castSucc_injective K.n h1) ▸ hu))
                    · simp [Fin.castSucc_injective K.n h2]
                  have := Finset.card_le_card he₀_sub_y
                  simp [he₀_card] at this
              · rintro ⟨f₀, hf₀_bdry, hsub₀⟩
                have hNotAB_f₀ : ¬ ({a, b} ⊆ f₀) := by
                  intro hab_sub
                  have hsub4 : insert a (insert b e₀) ⊆ f₀ := by
                    intro u hu
                    simp only [Finset.mem_insert] at hu
                    rcases hu with rfl | rfl | hu_e
                    · exact hab_sub (by simp)
                    · exact hab_sub (by simp)
                    · exact hsub₀ hu_e
                  have hcard4 : (insert a (insert b e₀)).card = 4 := by
                    rw [Finset.card_insert_of_notMem (by simp [hab, ha_e]),
                        Finset.card_insert_of_notMem hb_e, he₀_card]
                  have := Finset.card_le_card hsub4
                  rw [hcard4, hf₀_bdry.1] at this
                  omega
                refine ⟨f₀.image Fin.castSucc,
                  (hBdryFace_iff _).mpr (Or.inl ⟨f₀, hf₀_bdry, hNotAB_f₀, rfl⟩), ?_⟩
                rw [he'_eq]
                exact Finset.image_subset_image hsub₀
            let L₀ := (K.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)
            let V₀ := Finset.univ.filter (fun u => ∃ s ∈ L₀, u ∈ s)
            let emitE4 : Finset (Fin K.n) → List (Finset (Fin K'.n)) := fun s =>
              if decide (s = {a, b}) then [{a', m}, {b', m}] else [s.image Fin.castSucc]
            have hL₀_nodup : L₀.Nodup := by
              have hFilt_nd : (K.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).Nodup :=
                hTets_nodup.filter _
              refine List.Nodup.map_on ?_ hFilt_nd
              intro t₁ ht₁ t₂ ht₂ hEq_sdiff
              have ht₁_K := (List.mem_filter.mp ht₁).1
              have ht₂_K := (List.mem_filter.mp ht₂).1
              have hsub₁ : e₀ ⊆ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
              have hsub₂ : e₀ ⊆ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
              have hSetEq : tetFinset t₁ = tetFinset t₂ := by
                rw [← Finset.sdiff_union_of_subset hsub₁, hEq_sdiff, Finset.sdiff_union_of_subset hsub₂]
              exact hTetInj t₁ ht₁_K t₂ ht₂_K hSetEq
            have hEmitE4_tet : ∀ t ∈ K.tets,
                (((stellarBisectEmitTet a b t).filter
                  (fun t' => decide (e' ⊆ tetFinset t'))).map (fun t' => tetFinset t' \ e')) =
                  if decide (e₀ ⊆ tetFinset t) then emitE4 (tetFinset t \ e₀) else [] := by
              intro t ht
              by_cases hSub : e₀ ⊆ tetFinset t
              · simp only [decide_eq_true hSub, ↓reduceIte]
                by_cases hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t
                · have hs_eq_ab : tetFinset t \ e₀ = {a, b} := by
                    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
                    · intro u hu
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with rfl | rfl
                      · exact Finset.mem_sdiff.mpr ⟨hSplit.1, ha_e⟩
                      · exact Finset.mem_sdiff.mpr ⟨hSplit.2, hb_e⟩
                    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSub, hCard4 t ht, he₀_card, Finset.card_pair hab]
                  unfold stellarBisectEmitTet emitE4
                  simp only [decide_eq_true hSplit, hs_eq_ab, decide_true, ↓reduceIte]
                  have hPairPhiB : e' = e₀.image (phiBisect b) := by
                    rw [he'_eq]
                    refine Finset.image_congr fun u hu => ?_
                    have hub : u ≠ b := fun h => hb_e (h ▸ hu)
                    simp [phiBisect, hub]
                  have hPairPhiA : e' = e₀.image (phiBisect a) := by
                    rw [he'_eq]
                    refine Finset.image_congr fun u hu => ?_
                    have hua : u ≠ a := fun h => ha_e (h ▸ hu)
                    simp [phiBisect, hua]
                  have h1 : decide (e' ⊆ tetFinset (mapTet4 (phiBisect b) t)) = true := by
                    refine decide_eq_true ?_
                    rw [hTetMap, hPairPhiB]
                    exact Finset.image_subset_image hSub
                  have h2 : decide (e' ⊆ tetFinset (mapTet4 (phiBisect a) t)) = true := by
                    refine decide_eq_true ?_
                    rw [hTetMap, hPairPhiA]
                    exact Finset.image_subset_image hSub
                  simp only [List.filter, h1, h2, List.map]
                  congr 1
                  · rw [hTetMap, hPairPhiB, hImgSdiff (hPhi_inj b), hs_eq_ab]
                    ext u'; simp [phiBisect, hab, a', m]
                  · congr 1
                    rw [hTetMap, hPairPhiA, hImgSdiff (hPhi_inj a), hs_eq_ab]
                    ext u'; simp [phiBisect, hab.symm, b', m]; tauto
                · have hs_ne_ab : tetFinset t \ e₀ ≠ {a, b} := by
                    intro hEq
                    apply hSplit
                    have ha_in : a ∈ tetFinset t \ e₀ := by rw [hEq]; simp
                    have hb_in : b ∈ tetFinset t \ e₀ := by rw [hEq]; simp
                    exact ⟨(Finset.mem_sdiff.mp ha_in).1, (Finset.mem_sdiff.mp hb_in).1⟩
                  unfold stellarBisectEmitTet emitE4
                  simp only [decide_eq_false hSplit, decide_eq_false hs_ne_ab, Bool.false_eq_true, ↓reduceIte]
                  have h1 : decide (e' ⊆ tetFinset (mapTet4 Fin.castSucc t)) = true := by
                    refine decide_eq_true ?_
                    rw [hTetMap, he'_eq]
                    exact Finset.image_subset_image hSub
                  simp only [List.filter, h1, List.map]
                  congr 1
                  rw [hTetMap, he'_eq, hImgSdiff (Fin.castSucc_injective K.n)]
              · simp only [decide_eq_false hSub, Bool.false_eq_true, ↓reduceIte]
                have hEmpty : ((stellarBisectEmitTet a b t).filter
                    (fun t' => decide (e' ⊆ tetFinset t'))) = [] := by
                  refine List.filter_eq_nil_iff.mpr fun t' ht' => ?_
                  simp only [decide_eq_true_eq]
                  intro hsub'
                  exact hSub (fun u hu => hCast_mem_parent u ht'
                    (hsub' (by rw [he'_eq]; exact Finset.mem_image_of_mem _ hu)))
                rw [hEmpty]; rfl
            have hFlat_ite_list : ∀ {α γ : Type} (L : List α) (q : α → Bool) (G : α → List γ),
                L.flatMap (fun z => if q z then G z else []) = (L.filter q).flatMap G := by
              intro α γ L q G
              induction L with
              | nil => rfl
              | cons z zs ih =>
                  rw [List.flatMap_cons]
                  cases hq : q z <;> simp [hq, ih]
            have hEdgesE4_eq : (K'.tets.filter (fun t => decide (e' ⊆ tetFinset t))).map (fun t => tetFinset t \ e') =
                L₀.flatMap emitE4 := by
              change (((K.tets.flatMap (stellarBisectEmitTet a b)).filter _).map _) = _
              rw [hFilterMap_flatMap, hFlatMap_congr K.tets _ _ hEmitE4_tet,
                hFlat_ite_list, List.flatMap_map]
            by_cases hab_L₀ : ({a, b} : Finset (Fin K.n)) ∈ L₀
            · obtain ⟨⟨hV₀_ne, hV₀_conn⟩, hBdry₀, hInt₀⟩ := hEdgeLkK e₀ he₀_card he₀_simp
              let lkEdges := (K'.tets.filter (fun t => decide (e' ⊆ tetFinset t))).map
                (fun t => tetFinset t \ e')
              let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
              have hEdgesEq : lkEdges = L₀.flatMap emitE4 := hEdgesE4_eq
              have hVertsEq : lkVerts = insert m (V₀.image Fin.castSucc) := by
                ext u'
                dsimp only [lkVerts]
                rw [hEdgesEq]
                refine Fin.lastCases ?_ ?_ u'
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_flatMap,
                    Finset.mem_insert, m, true_or, iff_true]
                  exact ⟨{a', m}, ⟨{a, b}, hab_L₀, by simp [emitE4]⟩, by simp [m]⟩
                · intro w
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_flatMap,
                    Finset.mem_insert, m, (Fin.castSucc_ne_last w), false_or, Finset.mem_image,
                    Fin.castSucc_inj, exists_eq_right, V₀]
                  constructor
                  · rintro ⟨s', ⟨s, hs, hs'_em⟩, hw_s'⟩
                    refine ⟨s, hs, ?_⟩
                    dsimp [emitE4] at hs'_em
                    by_cases hs_ab : s = {a, b}
                    · subst s
                      simp only [decide_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs'_em
                      rcases hs'_em with rfl | rfl
                      · simp only [Finset.mem_insert, Finset.mem_singleton, m, (Fin.castSucc_ne_last w),
                          or_false] at hw_s'
                        simp [Fin.castSucc_injective K.n hw_s']
                      · simp only [Finset.mem_insert, Finset.mem_singleton, m, (Fin.castSucc_ne_last w),
                          or_false] at hw_s'
                        simp [Fin.castSucc_injective K.n hw_s']
                    · simp only [decide_eq_false hs_ab, Bool.false_eq_true, ↓reduceIte,
                        List.mem_singleton] at hs'_em
                      subst s'
                      rcases Finset.mem_image.mp hw_s' with ⟨v, hv, hEq⟩
                      rwa [Fin.castSucc_injective K.n hEq] at hv
                  · rintro ⟨s, hs, hw_s⟩
                    by_cases hs_ab : s = {a, b}
                    · subst s
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_s
                      rcases hw_s with rfl | rfl
                      · exact ⟨{a', m}, ⟨{w, b}, hs, by simp [emitE4]⟩, by simp [a']⟩
                      · exact ⟨{b', m}, ⟨{a, w}, hs, by simp [emitE4]⟩, by simp [b']⟩
                    · exact ⟨s.image Fin.castSucc,
                        ⟨s, hs, by simp [emitE4, hs_ab]⟩, Finset.mem_image_of_mem _ hw_s⟩
              have hDeg_cast : ∀ w : Fin K.n,
                  (lkEdges.filter (fun s' => decide (w.castSucc ∈ s'))).length =
                    (L₀.filter (fun s => decide (w ∈ s))).length := by
                intro w
                rw [hEdgesEq]
                refine hFilterLen_eq L₀ emitE4
                  (fun s' => decide (w.castSucc ∈ s')) (fun s => decide (w ∈ s)) ?_
                intro s _
                dsimp [emitE4]
                by_cases hs_ab : s = {a, b}
                · subst s
                  simp only [decide_true, ↓reduceIte]
                  by_cases hwa : w = a
                  · subst w
                    have hab' : a.castSucc ≠ b' := fun h => hab (Fin.castSucc_injective K.n h)
                    simp [List.filter, a', m, (Fin.castSucc_ne_last a), hab']
                  · by_cases hwb : w = b
                    · subst w
                      have hba' : b.castSucc ≠ a' := fun h => hab.symm (Fin.castSucc_injective K.n h)
                      simp [List.filter, b', m, (Fin.castSucc_ne_last b), hba']
                    · have hwa' : w.castSucc ≠ a' := fun h => hwa (Fin.castSucc_injective K.n h)
                      have hwb' : w.castSucc ≠ b' := fun h => hwb (Fin.castSucc_injective K.n h)
                      simp [List.filter, m, (Fin.castSucc_ne_last w), hwa', hwb', hwa, hwb]
                · simp only [decide_eq_false hs_ab, Bool.false_eq_true, ↓reduceIte]
                  by_cases hws : w ∈ s
                  · have hws' : w.castSucc ∈ s.image Fin.castSucc := Finset.mem_image_of_mem _ hws
                    simp [List.filter, hws, hws']
                  · have hws' : w.castSucc ∉ s.image Fin.castSucc := by
                      intro h_im
                      rcases Finset.mem_image.mp h_im with ⟨v, hv, hEq⟩
                      exact hws ((Fin.castSucc_injective K.n hEq) ▸ hv)
                    simp [List.filter, hws, hws']
              have hDeg_m : (lkEdges.filter (fun s' => decide (m ∈ s'))).length = 2 := by
                rw [hEdgesEq]
                refine hFilterLen_two L₀ emitE4 (fun s' => decide (m ∈ s')) {a, b} hL₀_nodup hab_L₀ ?_ ?_
                · simp [emitE4, List.filter]
                · intro s _ hs_ne
                  have hm_not : m ∉ s.image Fin.castSucc := by
                    intro h_im
                    rcases Finset.mem_image.mp h_im with ⟨v, _, hEq⟩
                    exact (Fin.castSucc_ne_last v) hEq
                  simp [emitE4, hs_ne, List.filter, hm_not]
              have ha'_mem : {a', m} ∈ lkEdges := by
                rw [hEdgesEq, List.mem_flatMap]
                exact ⟨{a, b}, hab_L₀, by simp [emitE4]⟩
              have hb'_mem : {b', m} ∈ lkEdges := by
                rw [hEdgesEq, List.mem_flatMap]
                exact ⟨{a, b}, hab_L₀, by simp [emitE4]⟩
              have hWalk_am : Relation.ReflTransGen (fun p q => ∃ c ∈ lkEdges, p ∈ c ∧ q ∈ c) a' m :=
                Relation.ReflTransGen.single ⟨{a', m}, ha'_mem, by simp, by simp⟩
              have hWalk_ma : Relation.ReflTransGen (fun p q => ∃ c ∈ lkEdges, p ∈ c ∧ q ∈ c) m a' :=
                Relation.ReflTransGen.single ⟨{a', m}, ha'_mem, by simp, by simp⟩
              have hWalk_bm : Relation.ReflTransGen (fun p q => ∃ c ∈ lkEdges, p ∈ c ∧ q ∈ c) b' m :=
                Relation.ReflTransGen.single ⟨{b', m}, hb'_mem, by simp, by simp⟩
              have hWalk_mb : Relation.ReflTransGen (fun p q => ∃ c ∈ lkEdges, p ∈ c ∧ q ∈ c) m b' :=
                Relation.ReflTransGen.single ⟨{b', m}, hb'_mem, by simp, by simp⟩
              have hLiftWalk : ∀ u v : Fin K.n,
                  Relation.ReflTransGen (fun p q => ∃ s ∈ L₀, p ∈ s ∧ q ∈ s) u v →
                  Relation.ReflTransGen (fun p q => ∃ c ∈ lkEdges, p ∈ c ∧ q ∈ c) u.castSucc v.castSucc := by
                intro u v hW
                induction hW with
                | refl => exact Relation.ReflTransGen.refl
                | tail _ hStep ih =>
                    rcases hStep with ⟨s, hs, hx_s, hy_s⟩
                    refine Relation.ReflTransGen.trans ih ?_
                    by_cases hs_ab : s = {a, b}
                    · subst s
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_s hy_s
                      rcases hx_s with rfl | rfl <;> rcases hy_s with rfl | rfl
                      · exact Relation.ReflTransGen.refl
                      · exact Relation.ReflTransGen.trans hWalk_am hWalk_mb
                      · exact Relation.ReflTransGen.trans hWalk_bm hWalk_ma
                      · exact Relation.ReflTransGen.refl
                    · refine Relation.ReflTransGen.single ⟨s.image Fin.castSucc, ?_,
                        Finset.mem_image_of_mem _ hx_s, Finset.mem_image_of_mem _ hy_s⟩
                      rw [hEdgesEq, List.mem_flatMap]
                      exact ⟨s, hs, by simp [emitE4, hs_ab]⟩
              have ha_V₀ : a ∈ V₀ := by
                simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨{a, b}, hab_L₀, by simp⟩
              have hConnE4 : IsSimpleGraphConn lkVerts lkEdges := by
                rw [hVertsEq]
                refine ⟨by simp, fun u' hu' v' hv' => ?_⟩
                rcases Finset.mem_insert.mp hu' with rfl | hu'_im <;>
                  rcases Finset.mem_insert.mp hv' with rfl | hv'_im
                · exact Relation.ReflTransGen.refl
                · rcases Finset.mem_image.mp hv'_im with ⟨v, hv, rfl⟩
                  exact Relation.ReflTransGen.trans hWalk_ma (hLiftWalk a v (hV₀_conn a ha_V₀ v hv))
                · rcases Finset.mem_image.mp hu'_im with ⟨u, hu, rfl⟩
                  exact Relation.ReflTransGen.trans (hLiftWalk u a (hV₀_conn u hu a ha_V₀)) hWalk_am
                · rcases Finset.mem_image.mp hu'_im with ⟨u, hu, rfl⟩
                  rcases Finset.mem_image.mp hv'_im with ⟨v, hv, rfl⟩
                  exact hLiftWalk u v (hV₀_conn u hu v hv)
              refine ⟨hConnE4, ?_, ?_⟩
              · intro hBd'
                obtain ⟨hCard2, hDeg12⟩ := hBdry₀ (hBdryE4.mp hBd')
                refine ⟨?_, ?_⟩
                · have hFiltEq : lkVerts.filter (fun u' => (lkEdges.filter (fun s' => decide (u' ∈ s'))).length = 1) =
                      (V₀.filter (fun w => (L₀.filter (fun s => decide (w ∈ s))).length = 1)).image Fin.castSucc := by
                    ext u'
                    rw [hVertsEq]
                    refine Fin.lastCases ?_ ?_ u'
                    · constructor
                      · intro h_in
                        have h2 : (lkEdges.filter (fun s' => decide (m ∈ s'))).length = 1 :=
                          (Finset.mem_filter.mp h_in).2
                        omega
                      · intro h_im
                        rcases Finset.mem_image.mp h_im with ⟨w, _, hEq⟩
                        exact False.elim ((Fin.castSucc_ne_last w) hEq)
                    · intro w
                      simp [m, (Fin.castSucc_ne_last w), hDeg_cast w]
                  rw [hFiltEq, Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)]
                  exact hCard2
                · intro u' hu'
                  change u' ∈ lkVerts at hu'
                  change (lkEdges.filter (fun s => decide (u' ∈ s))).length = 1 ∨
                    (lkEdges.filter (fun s => decide (u' ∈ s))).length = 2
                  rw [hVertsEq] at hu'
                  rcases Finset.mem_insert.mp hu' with rfl | hu'_im
                  · exact Or.inr hDeg_m
                  · rcases Finset.mem_image.mp hu'_im with ⟨w, hw, rfl⟩
                    rw [hDeg_cast w]
                    exact hDeg12 w hw
              · intro hNotBd' u' hu'
                change u' ∈ lkVerts at hu'
                change (lkEdges.filter (fun s => decide (u' ∈ s))).length = 2
                have hDeg2 := hInt₀ (fun hBd₀ => hNotBd' (hBdryE4.mpr hBd₀))
                rw [hVertsEq] at hu'
                rcases Finset.mem_insert.mp hu' with rfl | hu'_im
                · exact hDeg_m
                · rcases Finset.mem_image.mp hu'_im with ⟨w, hw, rfl⟩
                  rw [hDeg_cast w]
                  exact hDeg2 w hw
            · change _ ∧ _ ∧ _
              refine hTransportEdgeLk e₀ e' Fin.castSucc
                he₀_card he₀_simp (Fin.castSucc_injective K.n) ?_ hBdryE4
              rw [hEdgesE4_eq]
              have hMap_eq : ∀ {α β : Type} (L : List α) (f : α → β),
                  L.flatMap (fun z => [f z]) = L.map f := by
                intro α β L f
                induction L with
                | nil => rfl
                | cons z zs ih => rw [List.flatMap_cons, List.singleton_append, List.map_cons, ih]
              rw [← hMap_eq L₀ (Finset.image Fin.castSucc)]
              refine hFlatMap_congr L₀ _ _ fun s hs => ?_
              have hs_ne : s ≠ {a, b} := fun hEq => hab_L₀ (hEq ▸ hs)
              simp [emitE4, hs_ne]
    have hBdryVert_cast : ∀ i : Fin K.n,
        (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ i.castSucc ∈ f') ↔
          (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ i ∈ f₀) := by
      intro i
      constructor
      · rintro ⟨f', hf'_bd, hi_f'⟩
        rcases (hBdryFace_iff f').mp hf'_bd with
          ⟨f₀, hBd, _, rfl⟩ | ⟨x, _, _, hBd, rfl | rfl⟩
        · rcases Finset.mem_image.mp hi_f' with ⟨u, hu, hEq⟩
          exact ⟨f₀, hBd, (Fin.castSucc_injective K.n hEq) ▸ hu⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, a', m, Fin.castSucc_inj,
            (Fin.castSucc_ne_last i), or_false] at hi_f'
          rcases hi_f' with rfl | rfl
          · exact ⟨{i, b, x}, hBd, by simp⟩
          · exact ⟨{a, b, i}, hBd, by simp⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, b', m, Fin.castSucc_inj,
            (Fin.castSucc_ne_last i), or_false] at hi_f'
          rcases hi_f' with rfl | rfl
          · exact ⟨{a, i, x}, hBd, by simp⟩
          · exact ⟨{a, b, i}, hBd, by simp⟩
      · rintro ⟨f₀, hBd, hi_f₀⟩
        by_cases hAB : ({a, b} : Finset (Fin K.n)) ⊆ f₀
        · have ha_f₀ : a ∈ f₀ := hAB (by simp)
          have hb_f₀ : b ∈ f₀ := hAB (by simp)
          have hcard1' : ((f₀.erase a).erase b).card = 1 := by
            have hb_er : b ∈ f₀.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb_f₀⟩
            rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha_f₀, hBd.1]
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1'
          have hx_mem : x ∈ (f₀.erase a).erase b := by rw [hx_eq]; simp
          have hxb : x ≠ b := (Finset.mem_erase.mp hx_mem).1
          have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).1
          have hf₀_eq : f₀ = {a, b, x} := by
            have hb_er : b ∈ f₀.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb_f₀⟩
            rw [← Finset.insert_erase ha_f₀, ← Finset.insert_erase hb_er, hx_eq]
          rw [hf₀_eq] at hi_f₀
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi_f₀
          rcases hi_f₀ with rfl | rfl | rfl
          · exact ⟨{a', x.castSucc, m},
              (hBdryFace_iff _).mpr (Or.inr ⟨x, hxa, hxb, hf₀_eq ▸ hBd, Or.inl rfl⟩),
              by simp [a']⟩
          · exact ⟨{b', x.castSucc, m},
              (hBdryFace_iff _).mpr (Or.inr ⟨x, hxa, hxb, hf₀_eq ▸ hBd, Or.inr rfl⟩),
              by simp [b']⟩
          · exact ⟨{a', i.castSucc, m},
              (hBdryFace_iff _).mpr (Or.inr ⟨i, hxa, hxb, hf₀_eq ▸ hBd, Or.inl rfl⟩),
              by simp⟩
        · exact ⟨f₀.image Fin.castSucc,
            (hBdryFace_iff _).mpr (Or.inl ⟨f₀, hBd, hAB, rfl⟩),
            Finset.mem_image_of_mem _ hi_f₀⟩
    have hBdryVert_last :
        (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ Fin.last K.n ∈ f') ↔
          (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ ({a, b} : Finset (Fin K.n)) ⊆ f₀) := by
      constructor
      · rintro ⟨f', hf'_bd, hm_f'⟩
        rcases (hBdryFace_iff f').mp hf'_bd with
          ⟨f₀, _, _, rfl⟩ | ⟨x, _, _, hBd, _⟩
        · rcases Finset.mem_image.mp hm_f' with ⟨u, _, hEq⟩
          exact False.elim ((Fin.castSucc_ne_last u) hEq)
        · exact ⟨{a, b, x}, hBd, fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            rcases hu with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)⟩
      · rintro ⟨f₀, hBd, hAB⟩
        have ha_f₀ : a ∈ f₀ := hAB (by simp)
        have hb_f₀ : b ∈ f₀ := hAB (by simp)
        have hcard1' : ((f₀.erase a).erase b).card = 1 := by
          have hb_er : b ∈ f₀.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb_f₀⟩
          rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha_f₀, hBd.1]
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1'
        have hx_mem : x ∈ (f₀.erase a).erase b := by rw [hx_eq]; simp
        have hxb : x ≠ b := (Finset.mem_erase.mp hx_mem).1
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).1
        have hf₀_eq : f₀ = {a, b, x} := by
          have hb_er : b ∈ f₀.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb_f₀⟩
          rw [← Finset.insert_erase ha_f₀, ← Finset.insert_erase hb_er, hx_eq]
        exact ⟨{a', x.castSucc, m},
          (hBdryFace_iff _).mpr (Or.inr ⟨x, hxa, hxb, hf₀_eq ▸ hBd, Or.inl rfl⟩),
          by simp [m]⟩
    exact ⟨hConj1, hConj2, hConj3, hBdryVert_cast, hBdryVert_last⟩
  have h_s4 :
      ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (K : ZHLoopMan3 N_base),
        IsValidZHLoopMan3 M_carr M_bdry K →
        ∀ (a b : Fin K.n) (lam : ℝ),
          a ≠ b → K.isSimplexOf {a, b} →
          let K' := zhStellarBisectMan K a b lam
          (∀ i : Fin K.n,
            (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ i.castSucc ∈ f') ↔
              (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ i ∈ f₀)) →
          ((∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ Fin.last K.n ∈ f') ↔
            (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ ({a, b} : Finset (Fin K.n)) ⊆ f₀)) →
          ∀ v : Fin K'.n,
            let lkTris := (K'.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
            let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K'.n))).filter
              (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
            let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
            IsSimpleGraphConn lkVerts lkTris ∧
            ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ v ∈ f) →
              (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
            ((¬ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ v ∈ f) →
              (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) := by
    clear h_s1 h_s2 h_s3
    intro N_base M_carr M_bdry K hValid a b lam hab hEdge K' hBdryVert_cast hBdryVert_last
    rcases hValid with ⟨_, hNodup, hCard4, _, _, _, _, hEdgeLkK, hVertLkK, _, _, _⟩
    let m : Fin (K.n + 1) := Fin.last K.n
    let a' : Fin (K.n + 1) := a.castSucc
    let b' : Fin (K.n + 1) := b.castSucc
    have ha'b' : a' ≠ b' := fun h => hab (Fin.castSucc_injective K.n h)
    have hTets_nodup : K.tets.Nodup := List.Nodup.of_map tetFinset hNodup
    have hTetInj := (List.nodup_map_iff_inj_on hTets_nodup).mp hNodup
    have hPhi_inj : ∀ oldV : Fin K.n, Function.Injective (phiBisect oldV) := by
      intro oldV u₁ u₂ hEq
      unfold phiBisect at hEq
      split_ifs at hEq with h1 h2
      · rw [h1, h2]
      · exact False.elim ((Fin.castSucc_ne_last u₂) hEq.symm)
      · exact False.elim ((Fin.castSucc_ne_last u₁) hEq)
      · exact Fin.castSucc_injective K.n hEq
    have hImg_inj : ∀ {n₁ n₂ : ℕ} {φ : Fin n₁ → Fin n₂},
        Function.Injective φ → Function.Injective (Finset.image φ) := by
      intro n₁ n₂ φ hφ s₁ s₂ hEq
      ext u
      have h1 : φ u ∈ s₁.image φ ↔ φ u ∈ s₂.image φ := by rw [hEq]
      simpa [Finset.mem_image, hφ.eq_iff] using h1
    have hImgSdiff : ∀ {n₁ n₂ : ℕ} {φ : Fin n₁ → Fin n₂},
        Function.Injective φ → ∀ s t : Finset (Fin n₁),
          (s.image φ) \ (t.image φ) = (s \ t).image φ := by
      intro n₁ n₂ φ hφ s t
      ext u'
      simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
        exact ⟨u, ⟨hu, fun hut => hnot ⟨u, hut, rfl⟩⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hut⟩, rfl⟩
        refine ⟨⟨u, hu, rfl⟩, ?_⟩
        rintro ⟨w, hwt, hEq⟩
        exact hut ((hφ hEq) ▸ hwt)
    have hCardSplit : ∀ {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p],
        (S.filter p).card + (S.filter (fun x => ¬ p x)).card = S.card :=
      fun _ p => Finset.card_filter_add_card_filter_not p
    have hTetMap : ∀ {n₂ : ℕ} (φ : Fin K.n → Fin n₂) (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        tetFinset (mapTet4 φ t) = (tetFinset t).image φ := by
      intro n₂ φ t; ext u; simp [tetFinset, mapTet4]
    have hEmit_cases : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n}
        {t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)},
        t' ∈ stellarBisectEmitTet a b t →
        ((a ∈ tetFinset t ∧ b ∈ tetFinset t) ∧
          (t' = mapTet4 (phiBisect b) t ∨ t' = mapTet4 (phiBisect a) t)) ∨
        (¬ (a ∈ tetFinset t ∧ b ∈ tetFinset t) ∧ t' = mapTet4 Fin.castSucc t) := by
      intro t t' ht'
      unfold stellarBisectEmitTet at ht'
      by_cases hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t
      · simp only [decide_eq_true hSplit, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht'
        exact Or.inl ⟨hSplit, ht'⟩
      · simp only [decide_eq_false hSplit, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at ht'
        exact Or.inr ⟨hSplit, ht'⟩
    have hCast_mem_parent : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n}
        {t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)} (i : Fin K.n),
        t' ∈ stellarBisectEmitTet a b t → i.castSucc ∈ tetFinset t' → i ∈ tetFinset t := by
      intro t t' i ht' hi
      rcases hEmit_cases ht' with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩
      · rw [hTetMap] at hi
        rcases Finset.mem_image.mp hi with ⟨u, hu, hEq⟩
        unfold phiBisect at hEq
        split_ifs at hEq with hub
        · exact False.elim ((Fin.castSucc_ne_last i) hEq.symm)
        · rwa [← Fin.castSucc_injective K.n hEq]
      · rw [hTetMap] at hi
        rcases Finset.mem_image.mp hi with ⟨u, hu, hEq⟩
        unfold phiBisect at hEq
        split_ifs at hEq with hua
        · exact False.elim ((Fin.castSucc_ne_last i) hEq.symm)
        · rwa [← Fin.castSucc_injective K.n hEq]
      · rw [hTetMap] at hi
        rcases Finset.mem_image.mp hi with ⟨u, hu, hEq⟩
        rwa [← Fin.castSucc_injective K.n hEq]
    have hLast_mem_parent : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n}
        {t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)},
        t' ∈ stellarBisectEmitTet a b t → m ∈ tetFinset t' →
        a ∈ tetFinset t ∧ b ∈ tetFinset t := by
      intro t t' ht' hm
      rcases hEmit_cases ht' with ⟨hSplit, _⟩ | ⟨_, rfl⟩
      · exact hSplit
      · rw [hTetMap] at hm
        rcases Finset.mem_image.mp hm with ⟨u, _, hEq⟩
        exact False.elim ((Fin.castSucc_ne_last u) hEq)
    have hFlatMap_congr : ∀ {α β : Type} (L : List α) (f₁ f₂ : α → List β),
        (∀ x ∈ L, f₁ x = f₂ x) → L.flatMap f₁ = L.flatMap f₂ := by
      intro α β L f₁ f₂ h
      induction L with
      | nil => rfl
      | cons x xs ih =>
          rw [List.flatMap_cons, List.flatMap_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    have hFilterMap_flatMap : ∀ {α β γ : Type} (L : List α) (emit : α → List β)
        (p : β → Bool) (G : β → γ),
        ((L.flatMap emit).filter p).map G =
          L.flatMap (fun x => ((emit x).filter p).map G) := by
      intro α β γ L emit p G
      induction L with
      | nil => rfl
      | cons x xs ih =>
          rw [List.flatMap_cons, List.filter_append, List.map_append, List.flatMap_cons, ih]
    have hFlatMap_ite_map : ∀ {α γ : Type} (L : List α) (q : α → Bool) (H : α → γ),
        L.flatMap (fun x => if q x then [H x] else []) = (L.filter q).map H := by
      intro α γ L q H
      induction L with
      | nil => rfl
      | cons x xs ih =>
          rw [List.flatMap_cons]
          cases hq : q x <;> simp [hq, ih]
    have hFlat_ite_list : ∀ {α γ : Type} (L : List α) (q : α → Bool) (G : α → List γ),
        L.flatMap (fun z => if q z then G z else []) = (L.filter q).flatMap G := by
      intro α γ L q G
      induction L with
      | nil => rfl
      | cons z zs ih =>
          rw [List.flatMap_cons]
          cases hq : q z <;> simp [hq, ih]
    have hTransportVertLk : ∀ (v₀ : Fin K.n) (v' : Fin K'.n) (φ : Fin K.n → Fin K'.n),
        Function.Injective φ →
        ((K'.tets.filter (fun t' => decide (v' ∈ tetFinset t'))).map (fun t' => tetFinset t' \ {v'}) =
          ((K.tets.filter (fun t => decide (v₀ ∈ tetFinset t))).map (fun t => tetFinset t \ {v₀})).map
            (Finset.image φ)) →
        ((∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') ↔
          (∃ f₀ : Finset (Fin K.n), K.isBdryFace f₀ ∧ v₀ ∈ f₀)) →
        let lkTris := (K'.tets.filter (fun t => decide (v' ∈ tetFinset t))).map (fun t => tetFinset t \ {v'})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K'.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
        let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
        IsSimpleGraphConn lkVerts lkTris ∧
        ((∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ v' ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ v' ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) := by
      intro v₀ v' φ hφ hTrisEq hBdryEq
      obtain ⟨⟨hV₀_ne, hV₀_conn⟩, hBdry₀, hInt₀⟩ := hVertLkK v₀
      let T₀ := (K.tets.filter (fun t => decide (v₀ ∈ tetFinset t))).map (fun t => tetFinset t \ {v₀})
      let E₀ := (Finset.univ : Finset (Finset (Fin K.n))).filter (fun s => s.card = 2 ∧ ∃ f ∈ T₀, s ⊆ f)
      let V₀ := Finset.univ.filter (fun u => ∃ f ∈ T₀, u ∈ f)
      let lkTris := (K'.tets.filter (fun t => decide (v' ∈ tetFinset t))).map (fun t => tetFinset t \ {v'})
      let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K'.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
      let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
      have hTris_map : lkTris = T₀.map (Finset.image φ) := hTrisEq
      have hLen_eq : lkTris.length = T₀.length := by rw [hTris_map, List.length_map]
      have hVerts_eq : lkVerts = V₀.image φ := by
        ext u'
        simp only [lkVerts, V₀, hTris_map, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, Finset.mem_image]
        constructor
        · intro hex
          rcases hex with ⟨f', ⟨f, hf, rfl⟩, hu'⟩
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨f, hf, hu⟩, rfl⟩
        · rintro ⟨u, ⟨f, hf, hu⟩, rfl⟩
          exact ⟨f.image φ, ⟨f, hf, rfl⟩, Finset.mem_image_of_mem _ hu⟩
      have hEdges_eq : lkEdgesSet = E₀.image (Finset.image φ) := by
        ext s'
        simp only [lkEdgesSet, E₀, hTris_map, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, Finset.mem_image]
        constructor
        · rintro ⟨hs'_card, _, ⟨f₀, hf₀, rfl⟩, hsub'⟩
          let s₀ := f₀.filter (fun u => φ u ∈ s')
          have hs₀_img : s₀.image φ = s' := by
            ext w'
            simp only [s₀, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨u, ⟨_, hφu⟩, rfl⟩; exact hφu
            · intro hw'
              rcases Finset.mem_image.mp (hsub' hw') with ⟨u, hu_f₀, rfl⟩
              exact ⟨u, ⟨hu_f₀, hw'⟩, rfl⟩
          have hs₀_card : s₀.card = 2 := by
            have := hs'_card
            rw [← hs₀_img, Finset.card_image_of_injective _ hφ] at this
            exact this
          exact ⟨s₀, ⟨hs₀_card, f₀, hf₀, Finset.filter_subset _ _⟩, hs₀_img⟩
        · rintro ⟨s₀, ⟨hs₀_card, f₀, hf₀, hsub₀⟩, rfl⟩
          exact ⟨by rw [Finset.card_image_of_injective _ hφ]; exact hs₀_card,
            f₀.image φ, ⟨f₀, hf₀, rfl⟩, Finset.image_subset_image hsub₀⟩
      have hV_card : lkVerts.card = V₀.card := by
        rw [hVerts_eq, Finset.card_image_of_injective _ hφ]
      have hE_card : lkEdgesSet.card = E₀.card := by
        rw [hEdges_eq, Finset.card_image_of_injective _ (hImg_inj hφ)]
      have hConn' : IsSimpleGraphConn lkVerts lkTris := by
        rw [hVerts_eq]
        refine ⟨hV₀_ne.image φ, fun u' hu' w' hw' => ?_⟩
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
        have hWalk := hV₀_conn u hu w hw
        clear hu hw hu' hw'
        induction hWalk with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hStep ih =>
            rcases hStep with ⟨f, hf, hx_f, hy_f⟩
            refine Relation.ReflTransGen.tail ih ⟨f.image φ, ?_,
              Finset.mem_image_of_mem _ hx_f, Finset.mem_image_of_mem _ hy_f⟩
            rw [hTris_map]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
      refine ⟨hConn', ?_, ?_⟩
      · intro hBd'
        rw [hV_card, hE_card, hLen_eq]
        exact hBdry₀ (hBdryEq.mp hBd')
      · intro hNotBd'
        rw [hV_card, hE_card, hLen_eq]
        exact hInt₀ (fun hBd₀ => hNotBd' (hBdryEq.mpr hBd₀))
    intro v
    refine Fin.lastCases ?_ ?_ v
    · change _ ∧ _ ∧ _
      let e_ab : Finset (Fin K.n) := {a, b}
      have he_ab_card : e_ab.card = 2 := Finset.card_pair hab
      obtain ⟨_, hBdryEdge_ab, hIntEdge_ab⟩ := hEdgeLkK e_ab he_ab_card hEdge
      let L_E := (K.tets.filter (fun t => decide (e_ab ⊆ tetFinset t))).map (fun t => tetFinset t \ e_ab)
      let L_V := Finset.univ.filter (fun u => ∃ s ∈ L_E, u ∈ s)
      let emitM : Finset (Fin K.n) → List (Finset (Fin K'.n)) := fun s =>
        [insert a' (s.image Fin.castSucc), insert b' (s.image Fin.castSucc)]
      have hLE_ne : L_E ≠ [] := by
        rcases hEdge with ⟨_, t₀, ht₀, hsub₀⟩
        have hmem : t₀ ∈ K.tets.filter (fun t => decide (e_ab ⊆ tetFinset t)) :=
          List.mem_filter.mpr ⟨ht₀, decide_eq_true hsub₀⟩
        exact List.ne_nil_of_mem (List.mem_map.mpr ⟨t₀, hmem, rfl⟩)
      have hLE_nodup : L_E.Nodup := by
        refine List.Nodup.map_on ?_ (hTets_nodup.filter _)
        intro t₁ ht₁ t₂ ht₂ hEq_s
        have ht₁_K := (List.mem_filter.mp ht₁).1
        have ht₂_K := (List.mem_filter.mp ht₂).1
        have hsub₁ : e_ab ⊆ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
        have hsub₂ : e_ab ⊆ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
        have hSetEq : tetFinset t₁ = tetFinset t₂ := by
          rw [← Finset.sdiff_union_of_subset hsub₁, hEq_s, Finset.sdiff_union_of_subset hsub₂]
        exact hTetInj t₁ ht₁_K t₂ ht₂_K hSetEq
      have hLE_props : ∀ s ∈ L_E, s.card = 2 ∧ a ∉ s ∧ b ∉ s := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨t, ht_f, rfl⟩
        rcases List.mem_filter.mp ht_f with ⟨ht, hsub_dec⟩
        have hsub : e_ab ⊆ tetFinset t := of_decide_eq_true hsub_dec
        refine ⟨?_, ?_, ?_⟩
        · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hCard4 t ht, he_ab_card]
        · intro ha_in; exact (Finset.mem_sdiff.mp ha_in).2 (by simp [e_ab])
        · intro hb_in; exact (Finset.mem_sdiff.mp hb_in).2 (by simp [e_ab])
      have ha_not_LV : a ∉ L_V := by
        simp only [L_V, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨s, hs, ha_s⟩
        exact (hLE_props s hs).2.1 ha_s
      have hb_not_LV : b ∉ L_V := by
        simp only [L_V, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨s, hs, hb_s⟩
        exact (hLE_props s hs).2.2 hb_s
      have hEmitM_tet : ∀ t ∈ K.tets,
          (((stellarBisectEmitTet a b t).filter (fun t' => decide (m ∈ tetFinset t'))).map
            (fun t' => tetFinset t' \ {m})) =
            if decide (e_ab ⊆ tetFinset t) then emitM (tetFinset t \ e_ab) else [] := by
        intro t _
        by_cases hSub : e_ab ⊆ tetFinset t
        · have ha_t : a ∈ tetFinset t := hSub (by simp [e_ab])
          have hb_t : b ∈ tetFinset t := hSub (by simp [e_ab])
          have hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t := ⟨ha_t, hb_t⟩
          simp only [decide_eq_true hSub, ↓reduceIte]
          unfold stellarBisectEmitTet emitM
          simp only [decide_eq_true hSplit, ↓reduceIte]
          have h1 : decide (m ∈ tetFinset (mapTet4 (phiBisect b) t)) = true := by
            refine decide_eq_true ?_
            rw [hTetMap]; exact Finset.mem_image.mpr ⟨b, hb_t, by simp [phiBisect, m]⟩
          have h2 : decide (m ∈ tetFinset (mapTet4 (phiBisect a) t)) = true := by
            refine decide_eq_true ?_
            rw [hTetMap]; exact Finset.mem_image.mpr ⟨a, ha_t, by simp [phiBisect, m]⟩
          simp only [List.filter, h1, h2, List.map]
          congr 1
          · ext u'
            rw [hTetMap]
            simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton,
              Finset.mem_insert, e_ab]
            constructor
            · rintro ⟨⟨u, hu, rfl⟩, hne_m⟩
              by_cases hub : u = b
              · subst hub; exact False.elim (hne_m (by simp [phiBisect, m]))
              · simp only [phiBisect, hub, ↓reduceIte]
                by_cases hua : u = a
                · subst hua; exact Or.inl rfl
                · exact Or.inr ⟨u, ⟨hu, by simp [hua, hub]⟩, rfl⟩
            · rintro (rfl | ⟨u, ⟨hu, hnot_ab⟩, rfl⟩)
              · exact ⟨⟨a, ha_t, by simp [phiBisect, hab, a']⟩, Fin.castSucc_ne_last a⟩
              · simp only [not_or] at hnot_ab
                exact ⟨⟨u, hu, by simp [phiBisect, hnot_ab.2]⟩, Fin.castSucc_ne_last u⟩
          · congr 1
            ext u'
            rw [hTetMap]
            simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton,
              Finset.mem_insert, e_ab]
            constructor
            · rintro ⟨⟨u, hu, rfl⟩, hne_m⟩
              by_cases hua : u = a
              · subst hua; exact False.elim (hne_m (by simp [phiBisect, m]))
              · simp only [phiBisect, hua, ↓reduceIte]
                by_cases hub : u = b
                · subst hub; exact Or.inl rfl
                · exact Or.inr ⟨u, ⟨hu, by simp [hua, hub]⟩, rfl⟩
            · rintro (rfl | ⟨u, ⟨hu, hnot_ab⟩, rfl⟩)
              · exact ⟨⟨b, hb_t, by simp [phiBisect, hab.symm, b']⟩, Fin.castSucc_ne_last b⟩
              · simp only [not_or] at hnot_ab
                exact ⟨⟨u, hu, by simp [phiBisect, hnot_ab.1]⟩, Fin.castSucc_ne_last u⟩
        · simp only [decide_eq_false hSub, Bool.false_eq_true, ↓reduceIte]
          have hEmpty : ((stellarBisectEmitTet a b t).filter
              (fun t' => decide (m ∈ tetFinset t'))) = [] := by
            refine List.filter_eq_nil_iff.mpr fun t' ht' => ?_
            simp only [decide_eq_true_eq]
            intro hm_in
            obtain ⟨ha_t, hb_t⟩ := hLast_mem_parent ht' hm_in
            exact hSub (fun u hu => by
              simp only [e_ab, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption)
          rw [hEmpty]; rfl
      let lkTris := (K'.tets.filter (fun t => decide (m ∈ tetFinset t))).map (fun t => tetFinset t \ {m})
      let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K'.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
      let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
      have hTrisM_eq : lkTris = L_E.flatMap emitM := by
        change (((K.tets.flatMap (stellarBisectEmitTet a b)).filter _).map _) = _
        rw [hFilterMap_flatMap, hFlatMap_congr K.tets _ _ hEmitM_tet,
          hFlat_ite_list, List.flatMap_map]
      have hTrisM_len : lkTris.length = 2 * L_E.length := by
        rw [hTrisM_eq]
        have h2 : ∀ L : List (Finset (Fin K.n)), (L.flatMap emitM).length = 2 * L.length := by
          intro L
          induction L with
          | nil => rfl
          | cons s ss ih => simp [List.flatMap_cons, emitM, ih]; omega
        exact h2 L_E
      obtain ⟨s₀, hs₀_LE⟩ := List.exists_mem_of_ne_nil L_E hLE_ne
      have hs₀_ne : s₀.Nonempty := Finset.card_pos.mp (by linarith [(hLE_props s₀ hs₀_LE).1])
      obtain ⟨u₀, hu₀_s₀⟩ := hs₀_ne
      have hVertsM_eq : lkVerts = insert a' (insert b' (L_V.image Fin.castSucc)) := by
        ext u'
        dsimp only [lkVerts]
        rw [hTrisM_eq]
        refine Fin.lastCases ?_ ?_ u'
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_flatMap,
            Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨f', ⟨s, _, hf'⟩, hm_f'⟩
            dsimp [emitM] at hf'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
            rcases hf' with rfl | rfl
            · simp only [Finset.mem_insert, Finset.mem_image] at hm_f'
              rcases hm_f' with h1 | ⟨w, _, h2⟩
              · exact False.elim ((Fin.castSucc_ne_last a) h1.symm)
              · exact False.elim ((Fin.castSucc_ne_last w) h2)
            · simp only [Finset.mem_insert, Finset.mem_image] at hm_f'
              rcases hm_f' with h1 | ⟨w, _, h2⟩
              · exact False.elim ((Fin.castSucc_ne_last b) h1.symm)
              · exact False.elim ((Fin.castSucc_ne_last w) h2)
          · rintro (h1 | h2 | ⟨w, _, h3⟩)
            · exact False.elim ((Fin.castSucc_ne_last a) h1.symm)
            · exact False.elim ((Fin.castSucc_ne_last b) h2.symm)
            · exact False.elim ((Fin.castSucc_ne_last w) h3)
        · intro w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_flatMap,
            Finset.mem_insert, Finset.mem_image, Fin.castSucc_inj, exists_eq_right, a', b', L_V]
          constructor
          · rintro ⟨f', ⟨s, hs, hf'⟩, hw_f'⟩
            dsimp [emitM] at hf'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
            rcases hf' with rfl | rfl
            · simp only [Finset.mem_insert, Finset.mem_image, a', Fin.castSucc_inj, exists_eq_right] at hw_f'
              rcases hw_f' with rfl | hw_s
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨s, hs, hw_s⟩)
            · simp only [Finset.mem_insert, Finset.mem_image, b', Fin.castSucc_inj, exists_eq_right] at hw_f'
              rcases hw_f' with rfl | hw_s
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨s, hs, hw_s⟩)
          · rintro (rfl | rfl | ⟨s, hs, hw_s⟩)
            · exact ⟨insert w.castSucc (s₀.image Fin.castSucc), ⟨s₀, hs₀_LE, by simp [emitM, a']⟩, by simp⟩
            · exact ⟨insert w.castSucc (s₀.image Fin.castSucc), ⟨s₀, hs₀_LE, by simp [emitM, b']⟩, by simp⟩
            · exact ⟨insert a' (s.image Fin.castSucc), ⟨s, hs, by simp [emitM]⟩,
                Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw_s)⟩
      have hVertsM_card : lkVerts.card = 2 + L_V.card := by
        rw [hVertsM_eq]
        have hb'_not : b' ∉ L_V.image Fin.castSucc := by
          intro hb_im
          rcases Finset.mem_image.mp hb_im with ⟨w, hw, hEq⟩
          exact hb_not_LV ((Fin.castSucc_injective K.n hEq) ▸ hw)
        have ha'_not : a' ∉ insert b' (L_V.image Fin.castSucc) := by
          simp only [Finset.mem_insert, Finset.mem_image, not_or]
          refine ⟨ha'b', ?_⟩
          rintro ⟨w, hw, hEq⟩
          exact ha_not_LV ((Fin.castSucc_injective K.n hEq) ▸ hw)
        rw [Finset.card_insert_of_notMem ha'_not, Finset.card_insert_of_notMem hb'_not,
            Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)]
        omega
      have hNoAB_edge : ∀ e ∈ lkEdgesSet, ¬ (a' ∈ e ∧ b' ∈ e) := by
        rintro e he ⟨ha'_e, hb'_e⟩
        rcases (Finset.mem_filter.mp he).2.2 with ⟨f', hf', hsub_e⟩
        rw [hTrisM_eq, List.mem_flatMap] at hf'
        rcases hf' with ⟨s, hs, hf'_em⟩
        obtain ⟨_, ha_not_s, hb_not_s⟩ := hLE_props s hs
        dsimp [emitM] at hf'_em
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'_em
        rcases hf'_em with rfl | rfl
        · have hb'_in := hsub_e hb'_e
          simp only [Finset.mem_insert, Finset.mem_image] at hb'_in
          rcases hb'_in with h1 | ⟨w, hw, h2⟩
          · exact ha'b' h1.symm
          · exact hb_not_s ((Fin.castSucc_injective K.n h2) ▸ hw)
        · have ha'_in := hsub_e ha'_e
          simp only [Finset.mem_insert, Finset.mem_image] at ha'_in
          rcases ha'_in with h1 | ⟨w, hw, h2⟩
          · exact ha'b' h1
          · exact ha_not_s ((Fin.castSucc_injective K.n h2) ▸ hw)
      let E_a := lkEdgesSet.filter (fun e => a' ∈ e)
      let E_not_a := lkEdgesSet.filter (fun e => a' ∉ e)
      let E_b := E_not_a.filter (fun e => b' ∈ e)
      let E_eq := E_not_a.filter (fun e => b' ∉ e)
      have hEa_eq : E_a = L_V.image (fun u => ({a', u.castSucc} : Finset (Fin K'.n))) := by
        ext e
        simp only [E_a, lkEdgesSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨⟨he_card, f', hf', hsub_e⟩, ha'_e⟩
          rw [hTrisM_eq, List.mem_flatMap] at hf'
          rcases hf' with ⟨s, hs, hf'_em⟩
          obtain ⟨_, ha_not_s, _⟩ := hLE_props s hs
          dsimp [emitM] at hf'_em
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'_em
          rcases hf'_em with rfl | rfl
          · have hc1 : (e.erase a').card = 1 := by rw [Finset.card_erase_of_mem ha'_e, he_card]
            obtain ⟨w', hw'_eq⟩ := Finset.card_eq_one.mp hc1
            have hw'_mem : w' ∈ e.erase a' := by rw [hw'_eq]; simp
            have hw'_ne_a : w' ≠ a' := (Finset.mem_erase.mp hw'_mem).1
            have hw'_e : w' ∈ e := (Finset.mem_erase.mp hw'_mem).2
            have hw'_in_f := hsub_e hw'_e
            simp only [Finset.mem_insert, hw'_ne_a, false_or, Finset.mem_image] at hw'_in_f
            rcases hw'_in_f with ⟨u, hu_s, rfl⟩
            refine ⟨u, ?_, ?_⟩
            · simp only [L_V, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨s, hs, hu_s⟩
            · rw [← Finset.insert_erase ha'_e, hw'_eq]
          · exfalso
            have ha'_in := hsub_e ha'_e
            simp only [Finset.mem_insert, ha'b', false_or, Finset.mem_image] at ha'_in
            rcases ha'_in with ⟨u, hu_s, hEq⟩
            exact ha_not_s ((Fin.castSucc_injective K.n hEq) ▸ hu_s)
        · rintro ⟨u, hu_LV, rfl⟩
          have hua : u ≠ a := fun hEq => ha_not_LV (hEq ▸ hu_LV)
          have ha'_ne_u : a' ≠ u.castSucc := fun h => hua (Fin.castSucc_injective K.n h).symm
          simp only [L_V, Finset.mem_filter, Finset.mem_univ, true_and] at hu_LV
          rcases hu_LV with ⟨s, hs, hu_s⟩
          refine ⟨⟨Finset.card_pair ha'_ne_u, insert a' (s.image Fin.castSucc), ?_, ?_⟩, by simp⟩
          · rw [hTrisM_eq, List.mem_flatMap]; exact ⟨s, hs, by simp [emitM]⟩
          · intro x' hx'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu_s)
      have hEb_eq : E_b = L_V.image (fun u => ({b', u.castSucc} : Finset (Fin K'.n))) := by
        ext e
        simp only [E_b, E_not_a, lkEdgesSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨he_card, f', hf', hsub_e⟩, _⟩, hb'_e⟩
          rw [hTrisM_eq, List.mem_flatMap] at hf'
          rcases hf' with ⟨s, hs, hf'_em⟩
          obtain ⟨_, _, hb_not_s⟩ := hLE_props s hs
          dsimp [emitM] at hf'_em
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'_em
          rcases hf'_em with rfl | rfl
          · exfalso
            have hb'_in := hsub_e hb'_e
            simp only [Finset.mem_insert, ha'b'.symm, false_or, Finset.mem_image] at hb'_in
            rcases hb'_in with ⟨u, hu_s, hEq⟩
            exact hb_not_s ((Fin.castSucc_injective K.n hEq) ▸ hu_s)
          · have hc1 : (e.erase b').card = 1 := by rw [Finset.card_erase_of_mem hb'_e, he_card]
            obtain ⟨w', hw'_eq⟩ := Finset.card_eq_one.mp hc1
            have hw'_mem : w' ∈ e.erase b' := by rw [hw'_eq]; simp
            have hw'_ne_b : w' ≠ b' := (Finset.mem_erase.mp hw'_mem).1
            have hw'_e : w' ∈ e := (Finset.mem_erase.mp hw'_mem).2
            have hw'_in_f := hsub_e hw'_e
            simp only [Finset.mem_insert, hw'_ne_b, false_or, Finset.mem_image] at hw'_in_f
            rcases hw'_in_f with ⟨u, hu_s, rfl⟩
            refine ⟨u, ?_, ?_⟩
            · simp only [L_V, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨s, hs, hu_s⟩
            · rw [← Finset.insert_erase hb'_e, hw'_eq]
        · rintro ⟨u, hu_LV, rfl⟩
          have hub : u ≠ b := fun hEq => hb_not_LV (hEq ▸ hu_LV)
          have hua : u ≠ a := fun hEq => ha_not_LV (hEq ▸ hu_LV)
          have hb'_ne_u : b' ≠ u.castSucc := fun h => hub (Fin.castSucc_injective K.n h).symm
          have ha'_ne_u : a' ≠ u.castSucc := fun h => hua (Fin.castSucc_injective K.n h).symm
          simp only [L_V, Finset.mem_filter, Finset.mem_univ, true_and] at hu_LV
          rcases hu_LV with ⟨s, hs, hu_s⟩
          refine ⟨⟨⟨Finset.card_pair hb'_ne_u, insert b' (s.image Fin.castSucc), ?_, ?_⟩, ?_⟩, by simp⟩
          · rw [hTrisM_eq, List.mem_flatMap]; exact ⟨s, hs, by simp [emitM]⟩
          · intro x' hx'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu_s)
          · simp [ha'b', ha'_ne_u]
      have hEeq_eq : E_eq = L_E.toFinset.image (Finset.image Fin.castSucc) := by
        ext e
        simp only [E_eq, E_not_a, lkEdgesSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨⟨⟨he_card, f', hf', hsub_e⟩, ha'_not_e⟩, hb'_not_e⟩
          rw [hTrisM_eq, List.mem_flatMap] at hf'
          rcases hf' with ⟨s, hs, hf'_em⟩
          have hs_card := (hLE_props s hs).1
          have hsub_s : e ⊆ s.image Fin.castSucc := by
            dsimp [emitM] at hf'_em
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'_em
            rcases hf'_em with rfl | rfl
            · intro x' hx'
              rcases Finset.mem_insert.mp (hsub_e hx') with rfl | hx'_s
              · exact False.elim (ha'_not_e hx')
              · exact hx'_s
            · intro x' hx'
              rcases Finset.mem_insert.mp (hsub_e hx') with rfl | hx'_s
              · exact False.elim (hb'_not_e hx')
              · exact hx'_s
          have hs'_card : (s.image Fin.castSucc).card = 2 := by
            rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hs_card]
          exact ⟨s, hs, (Finset.eq_of_subset_of_card_le hsub_s (by omega)).symm⟩
        · rintro ⟨s, hs, rfl⟩
          obtain ⟨hs_card, ha_not_s, hb_not_s⟩ := hLE_props s hs
          have hs'_card : (s.image Fin.castSucc).card = 2 := by
            rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n), hs_card]
          refine ⟨⟨⟨hs'_card, insert a' (s.image Fin.castSucc), ?_, Finset.subset_insert _ _⟩, ?_⟩, ?_⟩
          · rw [hTrisM_eq, List.mem_flatMap]; exact ⟨s, hs, by simp [emitM]⟩
          · intro ha_im
            rcases Finset.mem_image.mp ha_im with ⟨w, hw, hEq⟩
            exact ha_not_s ((Fin.castSucc_injective K.n hEq) ▸ hw)
          · intro hb_im
            rcases Finset.mem_image.mp hb_im with ⟨w, hw, hEq⟩
            exact hb_not_s ((Fin.castSucc_injective K.n hEq) ▸ hw)
      have hEa_card : E_a.card = L_V.card := by
        rw [hEa_eq]
        refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ _ hEq => ?_
        have hu₁a : a' ≠ u₁.castSucc := fun h => ha_not_LV ((Fin.castSucc_injective K.n h).symm ▸ hu₁)
        have hmem : u₁.castSucc ∈ ({a', u₂.castSucc} : Finset (Fin K'.n)) := by
          rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, hu₁a.symm, false_or] at hmem
        exact Fin.castSucc_injective K.n hmem
      have hEb_card : E_b.card = L_V.card := by
        rw [hEb_eq]
        refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ _ hEq => ?_
        have hu₁b : b' ≠ u₁.castSucc := fun h => hb_not_LV ((Fin.castSucc_injective K.n h).symm ▸ hu₁)
        have hmem : u₁.castSucc ∈ ({b', u₂.castSucc} : Finset (Fin K'.n)) := by
          rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton, hu₁b.symm, false_or] at hmem
        exact Fin.castSucc_injective K.n hmem
      have hEeq_card : E_eq.card = L_E.length := by
        rw [hEeq_eq, Finset.card_image_of_injective _ (hImg_inj (Fin.castSucc_injective K.n)),
            List.toFinset_card_of_nodup hLE_nodup]
      have hEm_card : lkEdgesSet.card = 2 * L_V.card + L_E.length := by
        have hSplit1 := hCardSplit lkEdgesSet (fun e => a' ∈ e)
        have hSplit2 := hCardSplit E_not_a (fun e => b' ∈ e)
        change E_a.card + E_not_a.card = lkEdgesSet.card at hSplit1
        change E_b.card + E_eq.card = E_not_a.card at hSplit2
        omega
      have hToA : ∀ x' ∈ lkVerts,
          Relation.ReflTransGen (fun p q => ∃ c ∈ lkTris, p ∈ c ∧ q ∈ c) x' a' := by
        intro x' hx'
        rw [hVertsM_eq] at hx'
        rcases Finset.mem_insert.mp hx' with rfl | hx'_rest
        · exact Relation.ReflTransGen.refl
        · rcases Finset.mem_insert.mp hx'_rest with rfl | hx'_LV
          · have hb_tri : insert b' (s₀.image Fin.castSucc) ∈ lkTris := by
              rw [hTrisM_eq, List.mem_flatMap]; exact ⟨s₀, hs₀_LE, by simp [emitM]⟩
            have ha_tri : insert a' (s₀.image Fin.castSucc) ∈ lkTris := by
              rw [hTrisM_eq, List.mem_flatMap]; exact ⟨s₀, hs₀_LE, by simp [emitM]⟩
            refine Relation.ReflTransGen.tail
              (Relation.ReflTransGen.single ⟨insert b' (s₀.image Fin.castSucc), hb_tri,
                by simp, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu₀_s₀)⟩)
              ⟨insert a' (s₀.image Fin.castSucc), ha_tri,
                Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu₀_s₀), by simp⟩
          · rcases Finset.mem_image.mp hx'_LV with ⟨u, hu_LV, rfl⟩
            simp only [L_V, Finset.mem_filter, Finset.mem_univ, true_and] at hu_LV
            rcases hu_LV with ⟨s, hs, hu_s⟩
            have ha_tri : insert a' (s.image Fin.castSucc) ∈ lkTris := by
              rw [hTrisM_eq, List.mem_flatMap]; exact ⟨s, hs, by simp [emitM]⟩
            exact Relation.ReflTransGen.single ⟨insert a' (s.image Fin.castSucc), ha_tri,
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu_s), by simp⟩
      have hSymmWalkM : ∀ {p q : Fin K'.n},
          Relation.ReflTransGen (fun r₁ r₂ => ∃ c ∈ lkTris, r₁ ∈ c ∧ r₂ ∈ c) p q →
          Relation.ReflTransGen (fun r₁ r₂ => ∃ c ∈ lkTris, r₁ ∈ c ∧ r₂ ∈ c) q p := by
        intro p q hW
        induction hW with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hStep ih =>
            rcases hStep with ⟨c, hc, h1, h2⟩
            exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨c, hc, h2, h1⟩) ih
      have hConnM : IsSimpleGraphConn lkVerts lkTris := by
        refine ⟨⟨a', by rw [hVertsM_eq]; simp⟩, fun u hu w hw =>
          Relation.ReflTransGen.trans (hToA u hu) (hSymmWalkM (hToA w hw))⟩
      let deg : Fin K.n → ℕ := fun u => (L_E.filter (fun s => decide (u ∈ s))).length
      have hDeg_eq_sum : ∀ u ∈ L_V,
          deg u = ∑ s ∈ L_E.toFinset, if u ∈ s then (1 : ℕ) else 0 := by
        intro u _
        have hToFin : (L_E.filter (fun s => decide (u ∈ s))).toFinset =
            L_E.toFinset.filter (fun s => u ∈ s) := by
          ext s; simp
        calc deg u
            = (L_E.filter (fun s => decide (u ∈ s))).toFinset.card :=
              (List.toFinset_card_of_nodup (hLE_nodup.filter _)).symm
          _ = (L_E.toFinset.filter (fun s => u ∈ s)).card := by rw [hToFin]
          _ = ∑ s ∈ L_E.toFinset, if u ∈ s then (1 : ℕ) else 0 := by
              rw [Finset.card_filter]
      have hSumDeg : ∑ u ∈ L_V, deg u = 2 * L_E.length := by
        calc ∑ u ∈ L_V, deg u
            = ∑ u ∈ L_V, ∑ s ∈ L_E.toFinset, if u ∈ s then (1 : ℕ) else 0 :=
              Finset.sum_congr rfl fun u hu => hDeg_eq_sum u hu
          _ = ∑ s ∈ L_E.toFinset, ∑ u ∈ L_V, if u ∈ s then (1 : ℕ) else 0 :=
              Finset.sum_comm
          _ = ∑ s ∈ L_E.toFinset, 2 := by
              refine Finset.sum_congr rfl fun s hs => ?_
              rw [← Finset.card_filter]
              have hs_LE : s ∈ L_E := List.mem_toFinset.mp hs
              have hFilt_s : L_V.filter (fun u => u ∈ s) = s := by
                ext u
                simp only [L_V, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h => h.2, fun hu_s => ⟨⟨s, hs_LE, hu_s⟩, hu_s⟩⟩
              rw [hFilt_s]
              exact (hLE_props s hs_LE).1
          _ = 2 * L_E.length := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm, List.toFinset_card_of_nodup hLE_nodup]
      refine ⟨hConnM, ?_, ?_⟩
      · intro hBd_m
        obtain ⟨hCardDeg1, hDeg12⟩ := hBdryEdge_ab (hBdryVert_last.mp hBd_m)
        let V₁ := L_V.filter (fun u => deg u = 1)
        let V₂ := L_V.filter (fun u => ¬ (deg u = 1))
        have hV1_card : V₁.card = 2 := hCardDeg1
        have hV_split : V₁.card + V₂.card = L_V.card :=
          hCardSplit L_V (fun u => deg u = 1)
        have hSum_split : (∑ u ∈ V₁, deg u) + (∑ u ∈ V₂, deg u) = ∑ u ∈ L_V, deg u :=
          Finset.sum_filter_add_sum_filter_not L_V (fun u => deg u = 1) deg
        have hSum_V1 : ∑ u ∈ V₁, deg u = V₁.card := by
          calc ∑ u ∈ V₁, deg u = ∑ _ ∈ V₁, 1 :=
                Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
            _ = V₁.card := by simp
        have hSum_V2 : ∑ u ∈ V₂, deg u = 2 * V₂.card := by
          calc ∑ u ∈ V₂, deg u = ∑ _ ∈ V₂, 2 := by
                refine Finset.sum_congr rfl fun u hu => ?_
                rcases Finset.mem_filter.mp hu with ⟨hu_LV, hnot1⟩
                rcases hDeg12 u hu_LV with h1 | h2
                · exact False.elim (hnot1 h1)
                · exact h2
            _ = 2 * V₂.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hSum_V1, hSum_V2, hSumDeg] at hSum_split
        rw [hVertsM_card, hEm_card, hTrisM_len]
        omega
      · intro hNotBd_m
        have hDeg2 := hIntEdge_ab (fun hBd_ab => hNotBd_m (hBdryVert_last.mpr hBd_ab))
        have hSum_all2 : ∑ u ∈ L_V, deg u = 2 * L_V.card := by
          calc ∑ u ∈ L_V, deg u = ∑ _ ∈ L_V, 2 := Finset.sum_congr rfl fun u hu => hDeg2 u hu
            _ = 2 * L_V.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hSum_all2] at hSumDeg
        rw [hVertsM_card, hEm_card, hTrisM_len]
        omega
    · intro z
      by_cases hza : z = a
      · subst z
        change _ ∧ _ ∧ _
        refine hTransportVertLk a a' (phiBisect b) (hPhi_inj b) ?_ (hBdryVert_cast a)
        change (((K.tets.flatMap (stellarBisectEmitTet a b)).filter _).map _) = _
        rw [hFilterMap_flatMap, List.map_map]
        have hRhsEq : List.map (Finset.image (phiBisect b) ∘ fun t => tetFinset t \ {a})
            (K.tets.filter (fun t => decide (a ∈ tetFinset t))) =
            List.map (fun t => (tetFinset t \ {a}).image (phiBisect b))
              (K.tets.filter (fun t => decide (a ∈ tetFinset t))) := rfl
        rw [hRhsEq, ← hFlatMap_ite_map K.tets (fun t => decide (a ∈ tetFinset t))
          (fun t => (tetFinset t \ {a}).image (phiBisect b))]
        refine hFlatMap_congr K.tets _ _ fun t _ => ?_
        have hSingPhi : ({a'} : Finset (Fin K'.n)) = ({a} : Finset (Fin K.n)).image (phiBisect b) := by
          ext u'; simp [phiBisect, hab, a']
        by_cases hz_t : a ∈ tetFinset t
        · simp only [decide_eq_true hz_t, ↓reduceIte]
          unfold stellarBisectEmitTet
          by_cases hb_t : b ∈ tetFinset t
          · have hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t := ⟨hz_t, hb_t⟩
            simp only [decide_eq_true hSplit, ↓reduceIte]
            have h1 : decide (a' ∈ tetFinset (mapTet4 (phiBisect b) t)) = true := by
              refine decide_eq_true ?_
              rw [hTetMap]; exact Finset.mem_image.mpr ⟨a, hz_t, by simp [phiBisect, hab, a']⟩
            have h2 : decide (a' ∈ tetFinset (mapTet4 (phiBisect a) t)) = false := by
              refine decide_eq_false fun ha'_in => ?_
              rw [hTetMap] at ha'_in
              rcases Finset.mem_image.mp ha'_in with ⟨u, _, hEq⟩
              unfold phiBisect at hEq
              split_ifs at hEq with huz
              · exact (Fin.castSucc_ne_last a) hEq.symm
              · exact huz (Fin.castSucc_injective K.n hEq)
            simp only [List.filter, h1, h2, List.map]
            congr 1
            rw [hTetMap, hSingPhi, hImgSdiff (hPhi_inj b)]
          · have hNotSplit : ¬ (a ∈ tetFinset t ∧ b ∈ tetFinset t) := fun h => hb_t h.2
            simp only [decide_eq_false hNotSplit, Bool.false_eq_true, ↓reduceIte]
            have h1 : decide (a' ∈ tetFinset (mapTet4 Fin.castSucc t)) = true := by
              refine decide_eq_true ?_
              rw [hTetMap]; exact Finset.mem_image_of_mem _ hz_t
            simp only [List.filter, h1, List.map]
            congr 1
            have hSingCast : ({a'} : Finset (Fin K'.n)) = ({a} : Finset (Fin K.n)).image Fin.castSucc := by
              ext u'; simp [a']
            rw [hTetMap, hSingCast, hImgSdiff (Fin.castSucc_injective K.n)]
            refine Finset.image_congr fun u hu => ?_
            have hub : u ≠ b := fun hEq => hb_t (hEq ▸ (Finset.mem_sdiff.mp hu).1)
            simp [phiBisect, hub]
        · simp only [decide_eq_false hz_t, Bool.false_eq_true, ↓reduceIte]
          have hEmpty : ((stellarBisectEmitTet a b t).filter
              (fun t' => decide (a' ∈ tetFinset t'))) = [] := by
            refine List.filter_eq_nil_iff.mpr fun t' ht' => ?_
            simp only [decide_eq_true_eq]
            intro ha'_in
            exact hz_t (hCast_mem_parent a ht' ha'_in)
          rw [hEmpty]; rfl
      · by_cases hzb : z = b
        · subst z
          change _ ∧ _ ∧ _
          refine hTransportVertLk b b' (phiBisect a) (hPhi_inj a) ?_ (hBdryVert_cast b)
          change (((K.tets.flatMap (stellarBisectEmitTet a b)).filter _).map _) = _
          rw [hFilterMap_flatMap, List.map_map]
          have hRhsEq : List.map (Finset.image (phiBisect a) ∘ fun t => tetFinset t \ {b})
              (K.tets.filter (fun t => decide (b ∈ tetFinset t))) =
              List.map (fun t => (tetFinset t \ {b}).image (phiBisect a))
                (K.tets.filter (fun t => decide (b ∈ tetFinset t))) := rfl
          rw [hRhsEq, ← hFlatMap_ite_map K.tets (fun t => decide (b ∈ tetFinset t))
            (fun t => (tetFinset t \ {b}).image (phiBisect a))]
          refine hFlatMap_congr K.tets _ _ fun t _ => ?_
          have hSingPhi : ({b'} : Finset (Fin K'.n)) = ({b} : Finset (Fin K.n)).image (phiBisect a) := by
            ext u'; simp [phiBisect, hab.symm, b']
          by_cases hz_t : b ∈ tetFinset t
          · simp only [decide_eq_true hz_t, ↓reduceIte]
            unfold stellarBisectEmitTet
            by_cases ha_t : a ∈ tetFinset t
            · have hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t := ⟨ha_t, hz_t⟩
              simp only [decide_eq_true hSplit, ↓reduceIte]
              have h1 : decide (b' ∈ tetFinset (mapTet4 (phiBisect b) t)) = false := by
                refine decide_eq_false fun hb'_in => ?_
                rw [hTetMap] at hb'_in
                rcases Finset.mem_image.mp hb'_in with ⟨u, _, hEq⟩
                unfold phiBisect at hEq
                split_ifs at hEq with huz
                · exact (Fin.castSucc_ne_last b) hEq.symm
                · exact huz (Fin.castSucc_injective K.n hEq)
              have h2 : decide (b' ∈ tetFinset (mapTet4 (phiBisect a) t)) = true := by
                refine decide_eq_true ?_
                rw [hTetMap]; exact Finset.mem_image.mpr ⟨b, hz_t, by simp [phiBisect, hab.symm, b']⟩
              simp only [List.filter, h1, h2, List.map]
              congr 1
              rw [hTetMap, hSingPhi, hImgSdiff (hPhi_inj a)]
            · have hNotSplit : ¬ (a ∈ tetFinset t ∧ b ∈ tetFinset t) := fun h => ha_t h.1
              simp only [decide_eq_false hNotSplit, Bool.false_eq_true, ↓reduceIte]
              have h1 : decide (b' ∈ tetFinset (mapTet4 Fin.castSucc t)) = true := by
                refine decide_eq_true ?_
                rw [hTetMap]; exact Finset.mem_image_of_mem _ hz_t
              simp only [List.filter, h1, List.map]
              congr 1
              have hSingCast : ({b'} : Finset (Fin K'.n)) = ({b} : Finset (Fin K.n)).image Fin.castSucc := by
                ext u'; simp [b']
              rw [hTetMap, hSingCast, hImgSdiff (Fin.castSucc_injective K.n)]
              refine Finset.image_congr fun u hu => ?_
              have hua : u ≠ a := fun hEq => ha_t (hEq ▸ (Finset.mem_sdiff.mp hu).1)
              simp [phiBisect, hua]
          · simp only [decide_eq_false hz_t, Bool.false_eq_true, ↓reduceIte]
            have hEmpty : ((stellarBisectEmitTet a b t).filter
                (fun t' => decide (b' ∈ tetFinset t'))) = [] := by
              refine List.filter_eq_nil_iff.mpr fun t' ht' => ?_
              simp only [decide_eq_true_eq]
              intro hb'_in
              exact hz_t (hCast_mem_parent b ht' hb'_in)
            rw [hEmpty]; rfl
        · let z' : Fin K'.n := z.castSucc
          let T₀ := (K.tets.filter (fun t => decide (z ∈ tetFinset t))).map (fun t => tetFinset t \ {z})
          let E₀ := (Finset.univ : Finset (Finset (Fin K.n))).filter (fun s => s.card = 2 ∧ ∃ f ∈ T₀, s ⊆ f)
          let V₀ := Finset.univ.filter (fun u => ∃ f ∈ T₀, u ∈ f)
          let emitZ : Finset (Fin K.n) → List (Finset (Fin K'.n)) := fun f =>
            if decide (({a, b} : Finset (Fin K.n)) ⊆ f) then
              [f.image (phiBisect b), f.image (phiBisect a)]
            else
              [f.image Fin.castSucc]
          have hT₀_nodup : T₀.Nodup := by
            refine List.Nodup.map_on ?_ (hTets_nodup.filter _)
            intro t₁ ht₁ t₂ ht₂ hEq_s
            have ht₁_K := (List.mem_filter.mp ht₁).1
            have ht₂_K := (List.mem_filter.mp ht₂).1
            have hz₁ : ({z} : Finset (Fin K.n)) ⊆ tetFinset t₁ :=
              Finset.singleton_subset_iff.mpr (of_decide_eq_true (List.mem_filter.mp ht₁).2)
            have hz₂ : ({z} : Finset (Fin K.n)) ⊆ tetFinset t₂ :=
              Finset.singleton_subset_iff.mpr (of_decide_eq_true (List.mem_filter.mp ht₂).2)
            have hSetEq : tetFinset t₁ = tetFinset t₂ := by
              rw [← Finset.sdiff_union_of_subset hz₁, hEq_s, Finset.sdiff_union_of_subset hz₂]
            exact hTetInj t₁ ht₁_K t₂ ht₂_K hSetEq
          have hT₀_props : ∀ f ∈ T₀, f.card = 3 ∧ z ∉ f := by
            intro f hf
            rcases List.mem_map.mp hf with ⟨t, ht_f, rfl⟩
            rcases List.mem_filter.mp ht_f with ⟨ht, hz_dec⟩
            have hz_t : z ∈ tetFinset t := of_decide_eq_true hz_dec
            refine ⟨?_, by simp⟩
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hz_t, hCard4 t ht]
          have hEmitZ_tet : ∀ t ∈ K.tets,
              (((stellarBisectEmitTet a b t).filter (fun t' => decide (z' ∈ tetFinset t'))).map
                (fun t' => tetFinset t' \ {z'})) =
                if decide (z ∈ tetFinset t) then emitZ (tetFinset t \ {z}) else [] := by
            intro t _
            by_cases hz_t : z ∈ tetFinset t
            · simp only [decide_eq_true hz_t, ↓reduceIte]
              by_cases hSplit : a ∈ tetFinset t ∧ b ∈ tetFinset t
              · have hAB_sub : ({a, b} : Finset (Fin K.n)) ⊆ tetFinset t \ {z} := by
                  intro u hu
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl
                  · exact Finset.mem_sdiff.mpr ⟨hSplit.1, by simp [Ne.symm hza]⟩
                  · exact Finset.mem_sdiff.mpr ⟨hSplit.2, by simp [Ne.symm hzb]⟩
                unfold stellarBisectEmitTet emitZ
                simp only [decide_eq_true hSplit, decide_eq_true hAB_sub, ↓reduceIte]
                have hSingB : ({z'} : Finset (Fin K'.n)) = ({z} : Finset (Fin K.n)).image (phiBisect b) := by
                  ext u'; simp [phiBisect, hzb, z']
                have hSingA : ({z'} : Finset (Fin K'.n)) = ({z} : Finset (Fin K.n)).image (phiBisect a) := by
                  ext u'; simp [phiBisect, hza, z']
                have h1 : decide (z' ∈ tetFinset (mapTet4 (phiBisect b) t)) = true := by
                  refine decide_eq_true ?_
                  rw [hTetMap]; exact Finset.mem_image.mpr ⟨z, hz_t, by simp [phiBisect, hzb, z']⟩
                have h2 : decide (z' ∈ tetFinset (mapTet4 (phiBisect a) t)) = true := by
                  refine decide_eq_true ?_
                  rw [hTetMap]; exact Finset.mem_image.mpr ⟨z, hz_t, by simp [phiBisect, hza, z']⟩
                simp only [List.filter, h1, h2, List.map]
                congr 1
                · rw [hTetMap, hSingB, hImgSdiff (hPhi_inj b)]
                · congr 1
                  rw [hTetMap, hSingA, hImgSdiff (hPhi_inj a)]
              · have hNotAB_sub : ¬ (({a, b} : Finset (Fin K.n)) ⊆ tetFinset t \ {z}) := by
                  intro hsub
                  exact hSplit ⟨(Finset.mem_sdiff.mp (hsub (by simp))).1,
                    (Finset.mem_sdiff.mp (hsub (by simp))).1⟩
                unfold stellarBisectEmitTet emitZ
                simp only [decide_eq_false hSplit, decide_eq_false hNotAB_sub, Bool.false_eq_true, ↓reduceIte]
                have hSingCast : ({z'} : Finset (Fin K'.n)) = ({z} : Finset (Fin K.n)).image Fin.castSucc := by
                  ext u'; simp [z']
                have h1 : decide (z' ∈ tetFinset (mapTet4 Fin.castSucc t)) = true := by
                  refine decide_eq_true ?_
                  rw [hTetMap]; exact Finset.mem_image_of_mem _ hz_t
                simp only [List.filter, h1, List.map]
                congr 1
                rw [hTetMap, hSingCast, hImgSdiff (Fin.castSucc_injective K.n)]
            · simp only [decide_eq_false hz_t, Bool.false_eq_true, ↓reduceIte]
              have hEmpty : ((stellarBisectEmitTet a b t).filter
                  (fun t' => decide (z' ∈ tetFinset t'))) = [] := by
                refine List.filter_eq_nil_iff.mpr fun t' ht' => ?_
                simp only [decide_eq_true_eq]
                intro hz'_in
                exact hz_t (hCast_mem_parent z ht' hz'_in)
              rw [hEmpty]; rfl
          have hTrisZ_eq : (K'.tets.filter (fun t => decide (z.castSucc ∈ tetFinset t))).map
              (fun t => tetFinset t \ {z.castSucc}) = T₀.flatMap emitZ := by
            change (((K.tets.flatMap (stellarBisectEmitTet a b)).filter _).map _) = _
            rw [hFilterMap_flatMap, hFlatMap_congr K.tets _ _ hEmitZ_tet,
              hFlat_ite_list, List.flatMap_map]
          let S_ab := T₀.filter (fun f => decide (({a, b} : Finset (Fin K.n)) ⊆ f))
          by_cases hSab_ne : S_ab = []
          · change _ ∧ _ ∧ _
            refine hTransportVertLk z z.castSucc Fin.castSucc (Fin.castSucc_injective K.n) ?_
              (hBdryVert_cast z)
            rw [hTrisZ_eq]
            have hMap_eq : ∀ {α β : Type} (L : List α) (g : α → β),
                L.flatMap (fun x => [g x]) = L.map g := by
              intro α β L g
              induction L with
              | nil => rfl
              | cons x xs ih => rw [List.flatMap_cons, List.singleton_append, List.map_cons, ih]
            rw [← hMap_eq T₀ (Finset.image Fin.castSucc)]
            refine hFlatMap_congr T₀ _ _ fun f hf => ?_
            have hNotSub : ¬ (({a, b} : Finset (Fin K.n)) ⊆ f) := by
              intro hsub
              have hmem : f ∈ S_ab := List.mem_filter.mpr ⟨hf, decide_eq_true hsub⟩
              rw [hSab_ne] at hmem
              cases hmem
            simp [emitZ, hNotSub]
          · obtain ⟨⟨hV₀_ne, hV₀_conn⟩, hBdry₀, hInt₀⟩ := hVertLkK z
            obtain ⟨f_wit, hfwit_Sab⟩ := List.exists_mem_of_ne_nil S_ab hSab_ne
            have hfwit_T₀ : f_wit ∈ T₀ := (List.mem_filter.mp hfwit_Sab).1
            have hfwit_AB : ({a, b} : Finset (Fin K.n)) ⊆ f_wit :=
              of_decide_eq_true (List.mem_filter.mp hfwit_Sab).2
            let d := S_ab.length
            let lkTris := (K'.tets.filter (fun t => decide (z.castSucc ∈ tetFinset t))).map
              (fun t => tetFinset t \ {z.castSucc})
            let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K'.n))).filter
              (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
            let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
            have hTris_eq : lkTris = T₀.flatMap emitZ := hTrisZ_eq
            have hLen_add : lkTris.length = T₀.length + d := by
              rw [hTris_eq]
              have hGen : ∀ L : List (Finset (Fin K.n)),
                  (L.flatMap emitZ).length =
                    L.length + (L.filter (fun f => decide (({a, b} : Finset (Fin K.n)) ⊆ f))).length := by
                intro L
                induction L with
                | nil => rfl
                | cons f fs ih =>
                    rw [List.flatMap_cons, List.length_append, ih]
                    by_cases hsub : ({a, b} : Finset (Fin K.n)) ⊆ f
                    · simp [emitZ, hsub]; omega
                    · simp [emitZ, hsub]; omega
              exact hGen T₀
            have hVertsZ_eq : lkVerts = insert m (V₀.image Fin.castSucc) := by
              ext u'
              dsimp only [lkVerts]
              rw [hTris_eq]
              refine Fin.lastCases ?_ ?_ u'
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_flatMap,
                  Finset.mem_insert, m, true_or, iff_true]
                refine ⟨f_wit.image (phiBisect b), ⟨f_wit, hfwit_T₀, ?_⟩, ?_⟩
                · simp [emitZ, hfwit_AB]
                · exact Finset.mem_image.mpr ⟨b, hfwit_AB (by simp), by simp [phiBisect]⟩
              · intro w
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_flatMap,
                  Finset.mem_insert, m, (Fin.castSucc_ne_last w), false_or, Finset.mem_image,
                  Fin.castSucc_inj, exists_eq_right, V₀]
                constructor
                · rintro ⟨f', ⟨f, hf, hf'_em⟩, hw_f'⟩
                  refine ⟨f, hf, ?_⟩
                  dsimp [emitZ] at hf'_em
                  by_cases hsub : ({a, b} : Finset (Fin K.n)) ⊆ f
                  · simp only [decide_eq_true hsub, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf'_em
                    rcases hf'_em with rfl | rfl
                    · rcases Finset.mem_image.mp hw_f' with ⟨u, hu, hEq⟩
                      unfold phiBisect at hEq
                      split_ifs at hEq with hub
                      · exact False.elim ((Fin.castSucc_ne_last w) hEq.symm)
                      · rwa [← Fin.castSucc_injective K.n hEq]
                    · rcases Finset.mem_image.mp hw_f' with ⟨u, hu, hEq⟩
                      unfold phiBisect at hEq
                      split_ifs at hEq with hua
                      · exact False.elim ((Fin.castSucc_ne_last w) hEq.symm)
                      · rwa [← Fin.castSucc_injective K.n hEq]
                  · simp only [decide_eq_false hsub, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hf'_em
                    subst hf'_em
                    rcases Finset.mem_image.mp hw_f' with ⟨u, hu, hEq⟩
                    rwa [← Fin.castSucc_injective K.n hEq]
                · rintro ⟨f, hf, hw_f⟩
                  by_cases hsub : ({a, b} : Finset (Fin K.n)) ⊆ f
                  · by_cases hwb : w = b
                    · subst hwb
                      exact ⟨f.image (phiBisect a), ⟨f, hf, by simp [emitZ, hsub]⟩,
                        Finset.mem_image.mpr ⟨w, hw_f, by simp [phiBisect, hab.symm]⟩⟩
                    · exact ⟨f.image (phiBisect b), ⟨f, hf, by simp [emitZ, hsub]⟩,
                        Finset.mem_image.mpr ⟨w, hw_f, by simp [phiBisect, hwb]⟩⟩
                  · exact ⟨f.image Fin.castSucc, ⟨f, hf, by simp [emitZ, hsub]⟩,
                      Finset.mem_image_of_mem _ hw_f⟩
            have hVertsZ_card : lkVerts.card = V₀.card + 1 := by
              rw [hVertsZ_eq]
              have hm_not : m ∉ V₀.image Fin.castSucc := by
                intro hm_im
                rcases Finset.mem_image.mp hm_im with ⟨w, _, hEq⟩
                exact (Fin.castSucc_ne_last w) hEq
              rw [Finset.card_insert_of_notMem hm_not,
                  Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)]
            have hab_E₀ : ({a, b} : Finset (Fin K.n)) ∈ E₀ := by
              simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨Finset.card_pair hab, f_wit, hfwit_T₀, hfwit_AB⟩
            have hE₀_pos : 1 ≤ E₀.card := Finset.card_pos.mpr ⟨{a, b}, hab_E₀⟩
            have hNoAB_triZ : ∀ f' ∈ lkTris, ¬ ({a', b'} ⊆ f') := by
              intro f' hf' hab'
              rw [hTris_eq, List.mem_flatMap] at hf'
              rcases hf' with ⟨f, _, hf'_em⟩
              dsimp [emitZ] at hf'_em
              by_cases hsub : ({a, b} : Finset (Fin K.n)) ⊆ f
              · simp only [decide_eq_true hsub, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf'_em
                rcases hf'_em with rfl | rfl
                · have hb'_in : b' ∈ f.image (phiBisect b) := hab' (by simp)
                  rcases Finset.mem_image.mp hb'_in with ⟨u, _, hEq⟩
                  unfold phiBisect at hEq
                  split_ifs at hEq with hub
                  · exact (Fin.castSucc_ne_last b) hEq.symm
                  · exact hub (Fin.castSucc_injective K.n hEq)
                · have ha'_in : a' ∈ f.image (phiBisect a) := hab' (by simp)
                  rcases Finset.mem_image.mp ha'_in with ⟨u, _, hEq⟩
                  unfold phiBisect at hEq
                  split_ifs at hEq with hua
                  · exact (Fin.castSucc_ne_last a) hEq.symm
                  · exact hua (Fin.castSucc_injective K.n hEq)
              · simp only [decide_eq_false hsub, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hf'_em
                subst hf'_em
                apply hsub
                intro u hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl
                · have ha'_in : a' ∈ f.image Fin.castSucc := hab' (by simp)
                  rcases Finset.mem_image.mp ha'_in with ⟨w, hw, hEq⟩
                  have hwa : w = u := Fin.castSucc_injective K.n hEq
                  rwa [← hwa]
                · have hb'_in : b' ∈ f.image Fin.castSucc := hab' (by simp)
                  rcases Finset.mem_image.mp hb'_in with ⟨w, hw, hEq⟩
                  have hwb : w = u := Fin.castSucc_injective K.n hEq
                  rwa [← hwb]
            let E'_out := lkEdgesSet.filter (fun s' => m ∉ s')
            let E'_in := lkEdgesSet.filter (fun s' => m ∈ s')
            have hEout_eq : E'_out = (E₀.erase {a, b}).image (Finset.image Fin.castSucc) := by
              ext s'
              simp only [E'_out, lkEdgesSet, E₀, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro ⟨⟨hs'_card, f', hf', hsub'⟩, hm_not_s'⟩
                let s₀ : Finset (Fin K.n) := Finset.univ.filter (fun i : Fin K.n => i.castSucc ∈ s')
                have hs'_eq : s' = s₀.image Fin.castSucc := by
                  ext u'
                  refine Fin.lastCases ?_ ?_ u'
                  · simp [m, hm_not_s']
                  · intro i; simp [s₀]
                have hs₀_card : s₀.card = 2 := by
                  have := hs'_card
                  rw [hs'_eq, Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)] at this
                  exact this
                have hs₀_ne_ab : s₀ ≠ {a, b} := by
                  intro hEq
                  apply hNoAB_triZ f' hf'
                  intro u' hu'
                  apply hsub'
                  rw [hs'_eq, hEq]
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
                  rcases hu' with rfl | rfl
                  · exact Finset.mem_image_of_mem _ (by simp)
                  · exact Finset.mem_image_of_mem _ (by simp)
                rw [hTris_eq, List.mem_flatMap] at hf'
                rcases hf' with ⟨f, hf, hf'_em⟩
                have hs₀_sub_f : s₀ ⊆ f := by
                  intro i hi
                  have hi' : i.castSucc ∈ f' := hsub' (by rw [hs'_eq]; exact Finset.mem_image_of_mem _ hi)
                  dsimp [emitZ] at hf'_em
                  by_cases hsub : ({a, b} : Finset (Fin K.n)) ⊆ f
                  · simp only [decide_eq_true hsub, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf'_em
                    rcases hf'_em with rfl | rfl
                    · rcases Finset.mem_image.mp hi' with ⟨u, hu, hEq⟩
                      unfold phiBisect at hEq
                      split_ifs at hEq with hub
                      · exact False.elim ((Fin.castSucc_ne_last i) hEq.symm)
                      · rwa [← Fin.castSucc_injective K.n hEq]
                    · rcases Finset.mem_image.mp hi' with ⟨u, hu, hEq⟩
                      unfold phiBisect at hEq
                      split_ifs at hEq with hua
                      · exact False.elim ((Fin.castSucc_ne_last i) hEq.symm)
                      · rwa [← Fin.castSucc_injective K.n hEq]
                  · simp only [decide_eq_false hsub, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hf'_em
                    subst hf'_em
                    rcases Finset.mem_image.mp hi' with ⟨u, hu, hEq⟩
                    rwa [← Fin.castSucc_injective K.n hEq]
                exact ⟨s₀, ⟨hs₀_ne_ab, hs₀_card, f, hf, hs₀_sub_f⟩, hs'_eq.symm⟩
              · rintro ⟨s₀, ⟨hs₀_ne_ab, hs₀_card, f, hf, hs₀_sub_f⟩, rfl⟩
                have hs'_card : (s₀.image Fin.castSucc).card = 2 := by
                  rw [Finset.card_image_of_injective _ (Fin.castSucc_injective K.n)]; exact hs₀_card
                have hm_not : m ∉ s₀.image Fin.castSucc := by
                  intro hm_im
                  rcases Finset.mem_image.mp hm_im with ⟨w, _, hEq⟩
                  exact (Fin.castSucc_ne_last w) hEq
                have hNotBoth_s₀ : ¬ ({a, b} ⊆ s₀) := by
                  intro hsub_ab
                  exact hs₀_ne_ab (Finset.eq_of_subset_of_card_le hsub_ab
                    (by rw [hs₀_card, Finset.card_pair hab])).symm
                refine ⟨⟨hs'_card, ?_⟩, hm_not⟩
                by_cases hsub : ({a, b} : Finset (Fin K.n)) ⊆ f
                · by_cases hb_s₀ : b ∈ s₀
                  · have ha_not_s₀ : a ∉ s₀ := fun ha_s₀ => hNotBoth_s₀ (fun u hu => by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with rfl | rfl <;> assumption)
                    refine ⟨f.image (phiBisect a), ?_, ?_⟩
                    · rw [hTris_eq, List.mem_flatMap]; exact ⟨f, hf, by simp [emitZ, hsub]⟩
                    · intro u' hu'
                      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
                      have hua : u ≠ a := fun hEq => ha_not_s₀ (hEq ▸ hu)
                      exact Finset.mem_image.mpr ⟨u, hs₀_sub_f hu, by simp [phiBisect, hua]⟩
                  · refine ⟨f.image (phiBisect b), ?_, ?_⟩
                    · rw [hTris_eq, List.mem_flatMap]; exact ⟨f, hf, by simp [emitZ, hsub]⟩
                    · intro u' hu'
                      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
                      have hub : u ≠ b := fun hEq => hb_s₀ (hEq ▸ hu)
                      exact Finset.mem_image.mpr ⟨u, hs₀_sub_f hu, by simp [phiBisect, hub]⟩
                · refine ⟨f.image Fin.castSucc, ?_, Finset.image_subset_image hs₀_sub_f⟩
                  rw [hTris_eq, List.mem_flatMap]; exact ⟨f, hf, by simp [emitZ, hsub]⟩
            have hEout_card : E'_out.card = E₀.card - 1 := by
              rw [hEout_eq, Finset.card_image_of_injective _ (hImg_inj (Fin.castSucc_injective K.n)),
                  Finset.card_erase_of_mem hab_E₀]
            let X_z : Finset (Fin K.n) :=
              Finset.univ.filter (fun x => x ≠ a ∧ x ≠ b ∧ ({a, b, x} : Finset (Fin K.n)) ∈ T₀)
            have hEin_eq : E'_in = (insert a (insert b X_z)).image
                (fun u => ({u.castSucc, m} : Finset (Fin K'.n))) := by
              ext s'
              simp only [E'_in, lkEdgesSet, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_image, Finset.mem_insert, X_z]
              constructor
              · rintro ⟨⟨hs'_card, f', hf', hsub'⟩, hm_s'⟩
                have hc1 : (s'.erase m).card = 1 := by rw [Finset.card_erase_of_mem hm_s', hs'_card]
                obtain ⟨w', hw'_eq⟩ := Finset.card_eq_one.mp hc1
                have hw'_mem : w' ∈ s'.erase m := by rw [hw'_eq]; simp
                have hw'_ne_m : w' ≠ m := (Finset.mem_erase.mp hw'_mem).1
                have hw'_s' : w' ∈ s' := (Finset.mem_erase.mp hw'_mem).2
                have hs'_pair : s' = {w', m} := by
                  rw [← Finset.insert_erase hm_s', hw'_eq]; ext q; simp [or_comm]
                have hw'_cast : ∃ u : Fin K.n, u.castSucc = w' := by
                  revert hw'_ne_m
                  refine Fin.lastCases ?_ ?_ w'
                  · intro h; exact False.elim (h rfl)
                  · intro u _; exact ⟨u, rfl⟩
                rcases hw'_cast with ⟨u, rfl⟩
                rw [hTris_eq, List.mem_flatMap] at hf'
                rcases hf' with ⟨f, hf, hf'_em⟩
                have hAB_f : ({a, b} : Finset (Fin K.n)) ⊆ f := by
                  by_contra hNotSub
                  dsimp [emitZ] at hf'_em
                  simp only [decide_eq_false hNotSub, Bool.false_eq_true, ↓reduceIte,
                    List.mem_singleton] at hf'_em
                  subst hf'_em
                  rcases Finset.mem_image.mp (hsub' hm_s') with ⟨q, _, hEq⟩
                  exact (Fin.castSucc_ne_last q) hEq
                have hu_f : u ∈ f := by
                  have hu_f' : u.castSucc ∈ f' := hsub' hw'_s'
                  dsimp [emitZ] at hf'_em
                  simp only [decide_eq_true hAB_f, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf'_em
                  rcases hf'_em with rfl | rfl
                  · rcases Finset.mem_image.mp hu_f' with ⟨q, hq, hEq⟩
                    unfold phiBisect at hEq
                    split_ifs at hEq with hqb
                    · exact False.elim ((Fin.castSucc_ne_last u) hEq.symm)
                    · rwa [← Fin.castSucc_injective K.n hEq]
                  · rcases Finset.mem_image.mp hu_f' with ⟨q, hq, hEq⟩
                    unfold phiBisect at hEq
                    split_ifs at hEq with hqa
                    · exact False.elim ((Fin.castSucc_ne_last u) hEq.symm)
                    · rwa [← Fin.castSucc_injective K.n hEq]
                refine ⟨u, ?_, hs'_pair.symm⟩
                by_cases hua : u = a
                · exact Or.inl hua
                · by_cases hub : u = b
                  · exact Or.inr (Or.inl hub)
                  · refine Or.inr (Or.inr ⟨hua, hub, ?_⟩)
                    have hau : a ≠ u := Ne.symm hua
                    have hbu : b ≠ u := Ne.symm hub
                    have hf_eq : ({a, b, u} : Finset (Fin K.n)) = f := by
                      refine Finset.eq_of_subset_of_card_le ?_ ?_
                      · intro q hq
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                        rcases hq with rfl | rfl | rfl
                        · exact hAB_f (by simp)
                        · exact hAB_f (by simp)
                        · exact hu_f
                      · rw [(hT₀_props f hf).1,
                            Finset.card_insert_of_notMem (by simp [hab, hau]),
                            Finset.card_insert_of_notMem (by simp [hbu]), Finset.card_singleton]
                    rwa [hf_eq]
              · rintro ⟨u, hu_mem, rfl⟩
                have hu_card : ({u.castSucc, m} : Finset (Fin K'.n)).card = 2 :=
                  Finset.card_pair (Fin.castSucc_ne_last u)
                refine ⟨⟨hu_card, ?_⟩, by simp⟩
                rcases hu_mem with rfl | rfl | ⟨hua, hub, habu_T₀⟩
                · refine ⟨f_wit.image (phiBisect b), ?_, ?_⟩
                  · rw [hTris_eq, List.mem_flatMap]; exact ⟨f_wit, hfwit_T₀, by simp [emitZ, hfwit_AB]⟩
                  · intro q' hq'
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
                    rcases hq' with rfl | rfl
                    · exact Finset.mem_image.mpr ⟨u, hfwit_AB (by simp), by simp [phiBisect, hab]⟩
                    · exact Finset.mem_image.mpr ⟨b, hfwit_AB (by simp), by simp [phiBisect, m]⟩
                · refine ⟨f_wit.image (phiBisect a), ?_, ?_⟩
                  · rw [hTris_eq, List.mem_flatMap]; exact ⟨f_wit, hfwit_T₀, by simp [emitZ, hfwit_AB]⟩
                  · intro q' hq'
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
                    rcases hq' with rfl | rfl
                    · exact Finset.mem_image.mpr ⟨u, hfwit_AB (by simp), by simp [phiBisect, hab.symm]⟩
                    · exact Finset.mem_image.mpr ⟨a, hfwit_AB (by simp), by simp [phiBisect, m]⟩
                · have hsub_abu : ({a, b} : Finset (Fin K.n)) ⊆ {a, b, u} := by
                    intro q hq
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
                    tauto
                  refine ⟨({a, b, u} : Finset (Fin K.n)).image (phiBisect b), ?_, ?_⟩
                  · rw [hTris_eq, List.mem_flatMap]; exact ⟨{a, b, u}, habu_T₀, by simp [emitZ, hsub_abu]⟩
                  · intro q' hq'
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
                    rcases hq' with rfl | rfl
                    · exact Finset.mem_image.mpr ⟨u, by simp, by simp [phiBisect, hub]⟩
                    · exact Finset.mem_image.mpr ⟨b, by simp, by simp [phiBisect, m]⟩
            have hSab_toFin : S_ab.toFinset = X_z.image (fun x => ({a, b, x} : Finset (Fin K.n))) := by
              ext f
              simp only [S_ab, X_z, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
                Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hf_T₀, hAB_f⟩
                have hc1 : (f \ {a, b}).card = 1 := by
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB_f,
                      (hT₀_props f hf_T₀).1, Finset.card_pair hab]
                obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc1
                have hx_mem : x ∈ f \ {a, b} := by rw [hx_eq]; simp
                rcases Finset.mem_sdiff.mp hx_mem with ⟨_, hx_not_ab⟩
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not_ab
                have hf_eq : ({a, b, x} : Finset (Fin K.n)) = f := by
                  ext q
                  constructor
                  · intro hq
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                    rcases hq with rfl | rfl | rfl
                    · exact hAB_f (by simp)
                    · exact hAB_f (by simp)
                    · exact (Finset.mem_sdiff.mp hx_mem).1
                  · intro hq
                    by_cases hq_ab : q ∈ ({a, b} : Finset (Fin K.n))
                    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq_ab ⊢
                      tauto
                    · have hq_s : q ∈ f \ {a, b} := Finset.mem_sdiff.mpr ⟨hq, hq_ab⟩
                      rw [hx_eq] at hq_s
                      simp [Finset.mem_singleton.mp hq_s]
                exact ⟨x, ⟨hx_not_ab.1, hx_not_ab.2, hf_eq ▸ hf_T₀⟩, hf_eq⟩
              · rintro ⟨x, ⟨_, _, habx_T₀⟩, rfl⟩
                refine ⟨habx_T₀, fun q hq => ?_⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
                tauto
            have hXz_card : X_z.card = d := by
              have hInj_abx : Set.InjOn (fun x : Fin K.n => ({a, b, x} : Finset (Fin K.n))) X_z := by
                intro x₁ hx₁ x₂ _ hEq
                dsimp only at hEq
                rcases (Finset.mem_filter.mp hx₁).2 with ⟨hx₁a, hx₁b, _⟩
                have hmem : x₁ ∈ ({a, b, x₂} : Finset (Fin K.n)) := by rw [← hEq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton, hx₁a, hx₁b, false_or] at hmem
                exact hmem
              calc X_z.card
                  = (X_z.image (fun x => ({a, b, x} : Finset (Fin K.n)))).card :=
                    (Finset.card_image_of_injOn hInj_abx).symm
                _ = S_ab.toFinset.card := by rw [hSab_toFin]
                _ = d := List.toFinset_card_of_nodup (hT₀_nodup.filter _)
            have hEin_card : E'_in.card = 2 + d := by
              have hPairM_inj : Function.Injective (fun u : Fin K.n => ({u.castSucc, m} : Finset (Fin K'.n))) := by
                intro u₁ u₂ hEq
                dsimp only at hEq
                have hmem : u₁.castSucc ∈ ({u₂.castSucc, m} : Finset (Fin K'.n)) := by rw [← hEq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton, m, (Fin.castSucc_ne_last u₁), or_false] at hmem
                exact Fin.castSucc_injective K.n hmem
              have hb_not_Xz : b ∉ X_z := by simp [X_z]
              have ha_not_bXz : a ∉ insert b X_z := by simp [X_z, hab]
              rw [hEin_eq, Finset.card_image_of_injective _ hPairM_inj,
                  Finset.card_insert_of_notMem ha_not_bXz,
                  Finset.card_insert_of_notMem hb_not_Xz, hXz_card]
              omega
            have hEdgesZ_card : lkEdgesSet.card = (2 + d) + (E₀.card - 1) := by
              have hSplit := hCardSplit lkEdgesSet (fun s' => m ∈ s')
              change E'_in.card + E'_out.card = lkEdgesSet.card at hSplit
              omega
            have hTri_witB : f_wit.image (phiBisect b) ∈ lkTris := by
              rw [hTris_eq, List.mem_flatMap]; exact ⟨f_wit, hfwit_T₀, by simp [emitZ, hfwit_AB]⟩
            have hTri_witA : f_wit.image (phiBisect a) ∈ lkTris := by
              rw [hTris_eq, List.mem_flatMap]; exact ⟨f_wit, hfwit_T₀, by simp [emitZ, hfwit_AB]⟩
            have ha'_witB : a' ∈ f_wit.image (phiBisect b) :=
              Finset.mem_image.mpr ⟨a, hfwit_AB (by simp), by simp [phiBisect, hab, a']⟩
            have hm_witB : m ∈ f_wit.image (phiBisect b) :=
              Finset.mem_image.mpr ⟨b, hfwit_AB (by simp), by simp [phiBisect, m]⟩
            have hb'_witA : b' ∈ f_wit.image (phiBisect a) :=
              Finset.mem_image.mpr ⟨b, hfwit_AB (by simp), by simp [phiBisect, hab.symm, b']⟩
            have hm_witA : m ∈ f_wit.image (phiBisect a) :=
              Finset.mem_image.mpr ⟨a, hfwit_AB (by simp), by simp [phiBisect, m]⟩
            have hW_am : Relation.ReflTransGen (fun p q => ∃ c ∈ lkTris, p ∈ c ∧ q ∈ c) a' m :=
              Relation.ReflTransGen.single ⟨f_wit.image (phiBisect b), hTri_witB, ha'_witB, hm_witB⟩
            have hW_ma : Relation.ReflTransGen (fun p q => ∃ c ∈ lkTris, p ∈ c ∧ q ∈ c) m a' :=
              Relation.ReflTransGen.single ⟨f_wit.image (phiBisect b), hTri_witB, hm_witB, ha'_witB⟩
            have hW_bm : Relation.ReflTransGen (fun p q => ∃ c ∈ lkTris, p ∈ c ∧ q ∈ c) b' m :=
              Relation.ReflTransGen.single ⟨f_wit.image (phiBisect a), hTri_witA, hb'_witA, hm_witA⟩
            have hW_mb : Relation.ReflTransGen (fun p q => ∃ c ∈ lkTris, p ∈ c ∧ q ∈ c) m b' :=
              Relation.ReflTransGen.single ⟨f_wit.image (phiBisect a), hTri_witA, hm_witA, hb'_witA⟩
            have hLiftWalkZ : ∀ u w : Fin K.n,
                Relation.ReflTransGen (fun p q => ∃ f ∈ T₀, p ∈ f ∧ q ∈ f) u w →
                Relation.ReflTransGen (fun p q => ∃ c ∈ lkTris, p ∈ c ∧ q ∈ c) u.castSucc w.castSucc := by
              intro u w hW
              induction hW with
              | refl => exact Relation.ReflTransGen.refl
              | @tail x y _ hStep ih =>
                  rcases hStep with ⟨f, hf, hx_f, hy_f⟩
                  refine Relation.ReflTransGen.trans ih ?_
                  by_cases hsub : ({a, b} : Finset (Fin K.n)) ⊆ f
                  · by_cases hxb : x = b
                    · subst hxb
                      by_cases hya : y = a
                      · subst hya
                        exact Relation.ReflTransGen.trans hW_bm hW_ma
                      · refine Relation.ReflTransGen.single ⟨f.image (phiBisect a), ?_,
                          Finset.mem_image.mpr ⟨x, hx_f, by simp [phiBisect, hab.symm]⟩,
                          Finset.mem_image.mpr ⟨y, hy_f, by simp [phiBisect, hya]⟩⟩
                        rw [hTris_eq, List.mem_flatMap]; exact ⟨f, hf, by simp [emitZ, hsub]⟩
                    · by_cases hyb : y = b
                      · subst hyb
                        by_cases hxa' : x = a
                        · subst hxa'
                          exact Relation.ReflTransGen.trans hW_am hW_mb
                        · refine Relation.ReflTransGen.single ⟨f.image (phiBisect a), ?_,
                            Finset.mem_image.mpr ⟨x, hx_f, by simp [phiBisect, hxa']⟩,
                            Finset.mem_image.mpr ⟨y, hy_f, by simp [phiBisect, hab.symm]⟩⟩
                          rw [hTris_eq, List.mem_flatMap]; exact ⟨f, hf, by simp [emitZ, hsub]⟩
                      · refine Relation.ReflTransGen.single ⟨f.image (phiBisect b), ?_,
                          Finset.mem_image.mpr ⟨x, hx_f, by simp [phiBisect, hxb]⟩,
                          Finset.mem_image.mpr ⟨y, hy_f, by simp [phiBisect, hyb]⟩⟩
                        rw [hTris_eq, List.mem_flatMap]; exact ⟨f, hf, by simp [emitZ, hsub]⟩
                  · refine Relation.ReflTransGen.single ⟨f.image Fin.castSucc, ?_,
                      Finset.mem_image_of_mem _ hx_f, Finset.mem_image_of_mem _ hy_f⟩
                    rw [hTris_eq, List.mem_flatMap]; exact ⟨f, hf, by simp [emitZ, hsub]⟩
            have ha_V₀ : a ∈ V₀ := by
              simp only [V₀, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨f_wit, hfwit_T₀, hfwit_AB (by simp)⟩
            have hConnZ : IsSimpleGraphConn lkVerts lkTris := by
              rw [hVertsZ_eq]
              refine ⟨by simp, fun u' hu' w' hw' => ?_⟩
              rcases Finset.mem_insert.mp hu' with rfl | hu'_im <;>
                rcases Finset.mem_insert.mp hw' with rfl | hw'_im
              · exact Relation.ReflTransGen.refl
              · rcases Finset.mem_image.mp hw'_im with ⟨w, hw, rfl⟩
                exact Relation.ReflTransGen.trans hW_ma (hLiftWalkZ a w (hV₀_conn a ha_V₀ w hw))
              · rcases Finset.mem_image.mp hu'_im with ⟨u, hu, rfl⟩
                exact Relation.ReflTransGen.trans (hLiftWalkZ u a (hV₀_conn u hu a ha_V₀)) hW_am
              · rcases Finset.mem_image.mp hu'_im with ⟨u, hu, rfl⟩
                rcases Finset.mem_image.mp hw'_im with ⟨w, hw, rfl⟩
                exact hLiftWalkZ u w (hV₀_conn u hu w hw)
            refine ⟨hConnZ, ?_, ?_⟩
            · intro hBd_z'
              have hEuler₀ : (V₀.card : ℤ) - (E₀.card : ℤ) + (T₀.length : ℤ) = 1 :=
                hBdry₀ ((hBdryVert_cast z).mp hBd_z')
              rw [hVertsZ_card, hEdgesZ_card, hLen_add]
              omega
            · intro hNotBd_z'
              have hEuler₀ : (V₀.card : ℤ) - (E₀.card : ℤ) + (T₀.length : ℤ) = 2 :=
                hInt₀ (fun hBd_z => hNotBd_z' ((hBdryVert_cast z).mpr hBd_z))
              rw [hVertsZ_card, hEdgesZ_card, hLen_add]
              omega
  have h_s5 :
      ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)),
        (∀ (K₀ : ZHLoopMan3 N_base),
          IsValidZHLoopMan3 M_carr M_bdry K₀ →
          ∀ (a b : Fin K₀.n) (lam : ℝ),
            a ≠ b → K₀.isSimplexOf {a, b} → 0 < lam → lam < 1 →
            let K' := zhStellarBisectMan K₀ a b lam
            let ι := zhStellarBisectIncl K₀ a b lam
            let Ψ := zhStellarBisectInv K₀ a b lam
            IsZHCarrierManifoldRefinement M_carr M_bdry K₀ K' ι Ψ ∧
            (∀ i : Fin K₀.n, ι (Pi.single i.castSucc 1) = Pi.single i 1) ∧
            ι (Pi.single (Fin.last K₀.n) 1) = lam • Pi.single a 1 + (1 - lam) • Pi.single b 1 ∧
            ¬ K'.isSimplexOf {a.castSucc, b.castSucc} ∧
            (∀ u v : Fin K₀.n, K'.isSimplexOf {u.castSucc, v.castSucc} → K₀.isSimplexOf {u, v})) →
        ∀ (K : ZHLoopMan3 N_base),
          IsValidZHLoopMan3 M_carr M_bdry K →
          ∀ (planes : List (Fin K.n → ℝ)),
            ∃ (K_cut : ZHLoopMan3 N_base)
              (ι_cut : (Fin K_cut.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
              (Ψ_cut : (Fin K.n → ℝ) → (Fin K_cut.n → ℝ)),
              IsZHCarrierManifoldRefinement M_carr M_bdry K K_cut ι_cut Ψ_cut ∧
              IsSignDefiniteOnPlanes (zhToDummyCombMan K) (zhToDummyCombMan K_cut) ι_cut planes := by
    clear h_s1 h_s2 h_s3 h_s4
    intro N_base M_carr M_bdry hBisect
    have hRef_id : ∀ (K₀ : ZHLoopMan3 N_base),
        IsValidZHLoopMan3 M_carr M_bdry K₀ →
        IsZHCarrierManifoldRefinement M_carr M_bdry K₀ K₀ LinearMap.id id := by
      intro K₀ hVal₀
      refine ⟨hVal₀, fun _ hw => hw, fun _ hw => hw, fun _ _ => rfl, fun _ _ => rfl,
        fun _ => rfl, fun t' ht' => ⟨t', ht', by simp⟩, fun _ _ => Iff.rfl⟩
    have hRef_comp : ∀ {K₀ K₁ K₂ : ZHLoopMan3 N_base}
        {ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)} {Ψ₁ : (Fin K₀.n → ℝ) → (Fin K₁.n → ℝ)}
        {ι₂ : (Fin K₂.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)} {Ψ₂ : (Fin K₁.n → ℝ) → (Fin K₂.n → ℝ)},
        IsZHCarrierManifoldRefinement M_carr M_bdry K₀ K₁ ι₁ Ψ₁ →
        IsZHCarrierManifoldRefinement M_carr M_bdry K₁ K₂ ι₂ Ψ₂ →
        IsZHCarrierManifoldRefinement M_carr M_bdry K₀ K₂ (ι₁.comp ι₂) (Ψ₂ ∘ Ψ₁) := by
      rintro K₀ K₁ K₂ ι₁ Ψ₁ ι₂ Ψ₂
        ⟨_, hM_ι₁, hM_Ψ₁, hL₁, hR₁, hB₁, hS₁, hBd₁⟩
        ⟨hVal₂, hM_ι₂, hM_Ψ₂, hL₂, hR₂, hB₂, hS₂, hBd₂⟩
      refine ⟨hVal₂, hM_ι₁.comp hM_ι₂, hM_Ψ₂.comp hM_Ψ₁, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        change Ψ₂ (Ψ₁ (ι₁ (ι₂ w))) = w
        rw [hL₁ (ι₂ w) (hM_ι₂ hw), hL₂ w hw]
      · intro z hz
        change ι₁ (ι₂ (Ψ₂ (Ψ₁ z))) = z
        rw [hR₂ (Ψ₁ z) (hM_Ψ₁ hz), hR₁ z hz]
      · intro w
        change K₀.baseMap (ι₁ (ι₂ w)) = K₂.baseMap w
        rw [hB₁ (ι₂ w), hB₂ w]
      · intro t₂ ht₂
        obtain ⟨t₁, ht₁, hSub₂⟩ := hS₂ t₂ ht₂
        obtain ⟨t₀, ht₀, hSub₁⟩ := hS₁ t₁ ht₁
        refine ⟨t₀, ht₀, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        exact hSub₁ (Set.mem_image_of_mem ι₁ (hSub₂ (Set.mem_image_of_mem ι₂ hw)))
      · intro w hw
        exact (hBd₁ (ι₂ w) (hM_ι₂ hw)).trans (hBd₂ w hw)
    have hLinPull : ∀ {m₁ m₂ : ℕ} (L : (Fin m₂ → ℝ) →ₗ[ℝ] (Fin m₁ → ℝ))
        (β : Fin m₁ → ℝ) (w : Fin m₂ → ℝ),
        ∑ i : Fin m₁, β i * L w i =
          ∑ u : Fin m₂, (∑ i : Fin m₁, β i * L (Pi.single u 1) i) * w u := by
      intro m₁ m₂ L β w
      have hw_decomp : w = ∑ u : Fin m₂, w u • Pi.single u (1 : ℝ) := by
        ext u
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single u (fun v _ hvu => by simp [Pi.single_eq_of_ne hvu.symm])
          (fun hu => False.elim (hu (Finset.mem_univ u)))]
        simp
      have hLw : ∀ i : Fin m₁, L w i = ∑ u : Fin m₂, w u * L (Pi.single u 1) i := by
        intro i
        conv_lhs => rw [hw_decomp]
        rw [map_sum]
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      calc ∑ i : Fin m₁, β i * L w i
          = ∑ i : Fin m₁, ∑ u : Fin m₂, β i * (w u * L (Pi.single u 1) i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hLw i, Finset.mul_sum]
        _ = ∑ u : Fin m₂, ∑ i : Fin m₁, (β i * L (Pi.single u 1) i) * w u := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ u : Fin m₂, (∑ i : Fin m₁, β i * L (Pi.single u 1) i) * w u := by
            refine Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
    let activePairs : ∀ (W : ZHLoopMan3 N_base), (Fin W.n → ℝ) → Finset (Fin W.n × Fin W.n) :=
      fun W β => @Finset.filter _
        (fun p : Fin W.n × Fin W.n =>
          β p.1 < 0 ∧ 0 < β p.2 ∧ ∃ t ∈ W.tets, p.1 ∈ tetFinset t ∧ p.2 ∈ tetFinset t)
        (Classical.decPred _) Finset.univ
    have hSinglePlane : ∀ (c : ℕ) (K₀ : ZHLoopMan3 N_base) (β : Fin K₀.n → ℝ),
        (activePairs K₀ β).card = c →
        IsValidZHLoopMan3 M_carr M_bdry K₀ →
        ∃ (K₁ : ZHLoopMan3 N_base)
          (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ))
          (Ψ₁ : (Fin K₀.n → ℝ) → (Fin K₁.n → ℝ)),
          IsZHCarrierManifoldRefinement M_carr M_bdry K₀ K₁ ι₁ Ψ₁ ∧
          IsSignDefiniteOnPlanes (zhToDummyCombMan K₀) (zhToDummyCombMan K₁) ι₁ [β] := by
      intro c
      refine @Nat.strongRecOn
        (fun c => ∀ (K₀ : ZHLoopMan3 N_base) (β : Fin K₀.n → ℝ),
          (activePairs K₀ β).card = c →
          IsValidZHLoopMan3 M_carr M_bdry K₀ →
          ∃ (K₁ : ZHLoopMan3 N_base)
            (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ))
            (Ψ₁ : (Fin K₀.n → ℝ) → (Fin K₁.n → ℝ)),
            IsZHCarrierManifoldRefinement M_carr M_bdry K₀ K₁ ι₁ Ψ₁ ∧
            IsSignDefiniteOnPlanes (zhToDummyCombMan K₀) (zhToDummyCombMan K₁) ι₁ [β])
        c (fun c ih K₀ β hc hVal₀ => ?_)
      by_cases hAct : (activePairs K₀ β).Nonempty
      · obtain ⟨⟨a, b⟩, hab_mem⟩ := hAct
        have hab_prop : β a < 0 ∧ 0 < β b ∧ ∃ t ∈ K₀.tets, a ∈ tetFinset t ∧ b ∈ tetFinset t :=
          (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ (a, b)).mp hab_mem |>.2
        rcases hab_prop with ⟨hβa, hβb, t_ab, ht_ab, ha_t, hb_t⟩
        have hab : a ≠ b := by rintro rfl; linarith
        have hEdge : K₀.isSimplexOf {a, b} := by
          refine ⟨by simp, t_ab, ht_ab, ?_⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hdiff_pos : 0 < β b - β a := by linarith
        let lam : ℝ := β b / (β b - β a)
        have hlam0 : 0 < lam := div_pos hβb hdiff_pos
        have hlam1 : lam < 1 := (div_lt_one hdiff_pos).mpr (by linarith)
        obtain ⟨hRef_s, hIota_cast, hIota_last, hNotSimpAB, hProjSimp⟩ :=
          hBisect K₀ hVal₀ a b lam hab hEdge hlam0 hlam1
        let K' := zhStellarBisectMan K₀ a b lam
        let ι_s := zhStellarBisectIncl K₀ a b lam
        let Ψ_s := zhStellarBisectInv K₀ a b lam
        let β' : Fin K'.n → ℝ := fun u => ∑ i : Fin K₀.n, β i * ι_s (Pi.single u 1) i
        have hβ'_cast : ∀ i : Fin K₀.n, β' i.castSucc = β i := by
          intro i
          dsimp [β']
          rw [hIota_cast i, Finset.sum_eq_single i
            (fun j _ hji => by simp [Pi.single_eq_of_ne hji])
            (fun hi => False.elim (hi (Finset.mem_univ i)))]
          simp
        have hβ'_last : β' (Fin.last K₀.n) = 0 := by
          dsimp [β']
          rw [hIota_last]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          have h1 : (∑ i : Fin K₀.n, β i * (lam * (Pi.single a (1 : ℝ) : Fin K₀.n → ℝ) i)) = lam * β a := by
            rw [Finset.sum_eq_single a
              (fun i _ hia => by simp [Pi.single_eq_of_ne hia])
              (fun ha => False.elim (ha (Finset.mem_univ a)))]
            simp [mul_comm]
          have h2 : (∑ i : Fin K₀.n, β i * ((1 - lam) * (Pi.single b (1 : ℝ) : Fin K₀.n → ℝ) i)) = (1 - lam) * β b := by
            rw [Finset.sum_eq_single b
              (fun i _ hib => by simp [Pi.single_eq_of_ne hib])
              (fun hb => False.elim (hb (Finset.mem_univ b)))]
            simp [mul_comm]
          rw [h1, h2]
          dsimp [lam]
          field_simp [ne_of_gt hdiff_pos]
          ring
        let projPair : Fin K'.n × Fin K'.n → Fin K₀.n × Fin K₀.n :=
          fun p' => (zhBisectAnchor a p'.1, zhBisectAnchor a p'.2)
        have hAnchor_castEq : ∀ (u' : Fin (K₀.n + 1)), u' ≠ Fin.last K₀.n →
            (zhBisectAnchor a u').castSucc = u' := by
          intro u'
          refine Fin.lastCases ?_ ?_ u'
          · intro h; exact False.elim (h rfl)
          · intro i _; simp [zhBisectAnchor]
        have hInj_proj : Set.InjOn projPair (activePairs K' β' : Set (Fin K'.n × Fin K'.n)) := by
          rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
          have hp₁ := (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ (u₁, v₁)).mp h₁ |>.2
          have hp₂ := (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ (u₂, v₂)).mp h₂ |>.2
          have hu₁_ne : u₁ ≠ Fin.last K₀.n := by rintro rfl; linarith [hp₁.1, hβ'_last]
          have hv₁_ne : v₁ ≠ Fin.last K₀.n := by rintro rfl; linarith [hp₁.2.1, hβ'_last]
          have hu₂_ne : u₂ ≠ Fin.last K₀.n := by rintro rfl; linarith [hp₂.1, hβ'_last]
          have hv₂_ne : v₂ ≠ Fin.last K₀.n := by rintro rfl; linarith [hp₂.2.1, hβ'_last]
          have hEq1 : zhBisectAnchor a u₁ = zhBisectAnchor a u₂ := congrArg Prod.fst hEq
          have hEq2 : zhBisectAnchor a v₁ = zhBisectAnchor a v₂ := congrArg Prod.snd hEq
          ext1
          · rw [← hAnchor_castEq u₁ hu₁_ne, ← hAnchor_castEq u₂ hu₂_ne, hEq1]
          · rw [← hAnchor_castEq v₁ hv₁_ne, ← hAnchor_castEq v₂ hv₂_ne, hEq2]
        have hSub_erase : (activePairs K' β').image projPair ⊆ (activePairs K₀ β).erase (a, b) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨⟨u', v'⟩, hp', rfl⟩
          have hp'_prop := (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ (u', v')).mp hp' |>.2
          rcases hp'_prop with ⟨hβu', hβv', t', ht', hu'_t, hv'_t⟩
          have hu'_ne : u' ≠ Fin.last K₀.n := by rintro rfl; linarith [hβ'_last]
          have hv'_ne : v' ≠ Fin.last K₀.n := by rintro rfl; linarith [hβ'_last]
          let u := zhBisectAnchor a u'
          let v := zhBisectAnchor a v'
          have hu_eq : u.castSucc = u' := hAnchor_castEq u' hu'_ne
          have hv_eq : v.castSucc = v' := hAnchor_castEq v' hv'_ne
          have hSimp' : K'.isSimplexOf {u.castSucc, v.castSucc} := by
            refine ⟨by simp, t', ht', ?_⟩
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · rwa [hu_eq]
            · rwa [hv_eq]
          have hne_ab : (u, v) ≠ (a, b) := by
            intro hEq_ab
            have hua : u = a := congrArg Prod.fst hEq_ab
            have hvb : v = b := congrArg Prod.snd hEq_ab
            rw [hua, hvb] at hSimp'
            exact hNotSimpAB hSimp'
          obtain ⟨_, t₀, ht₀, huv_sub⟩ := hProjSimp u v hSimp'
          refine Finset.mem_erase.mpr ⟨hne_ab, ?_⟩
          refine (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ (u, v)).mpr ⟨Finset.mem_univ _, ?_⟩
          refine ⟨?_, ?_, t₀, ht₀, huv_sub (by simp), huv_sub (by simp)⟩
          · rw [← hβ'_cast u, hu_eq]; exact hβu'
          · rw [← hβ'_cast v, hv_eq]; exact hβv'
        have hCard_lt : (activePairs K' β').card < c := by
          calc (activePairs K' β').card
              = ((activePairs K' β').image projPair).card :=
                (Finset.card_image_of_injOn hInj_proj).symm
            _ ≤ ((activePairs K₀ β).erase (a, b)).card := Finset.card_le_card hSub_erase
            _ < (activePairs K₀ β).card := Finset.card_erase_lt_of_mem hab_mem
            _ = c := hc
        obtain ⟨K₁, ι₁, Ψ₁, hRef₁, hSign₁⟩ :=
          ih (activePairs K' β').card hCard_lt K' β' rfl hRef_s.1
        refine ⟨K₁, ι_s.comp ι₁, Ψ₁ ∘ Ψ_s, hRef_comp hRef_s hRef₁, ?_⟩
        intro α hα t₁ ht₁
        rw [List.mem_singleton.mp hα]
        rcases hSign₁ β' (List.mem_singleton_self β') t₁ ht₁ with hNeg | hPos
        · left
          intro w hw
          change ∑ i : Fin K₀.n, β i * ι_s (ι₁ w) i ≤ 0
          rw [hLinPull ι_s β (ι₁ w)]
          exact hNeg w hw
        · right
          intro w hw
          change 0 ≤ ∑ i : Fin K₀.n, β i * ι_s (ι₁ w) i
          rw [hLinPull ι_s β (ι₁ w)]
          exact hPos w hw
      · refine ⟨K₀, LinearMap.id, id, hRef_id K₀ hVal₀, ?_⟩
        intro α hα t' ht'
        rw [List.mem_singleton.mp hα]
        by_cases hHasNeg : ∃ a ∈ tetFinset t', β a < 0
        · left
          rcases hHasNeg with ⟨a, ha_in, hβa⟩
          intro w ⟨hw_nonneg, _, hw_supp⟩
          refine Finset.sum_nonpos fun i _ => ?_
          change β i * w i ≤ 0
          by_cases hi : i ∈ tetFinset t'
          · have hβi_le : β i ≤ 0 := by
              by_contra hpos
              push_neg at hpos
              apply hAct
              exact ⟨(a, i), (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ (a, i)).mpr
                ⟨Finset.mem_univ _, hβa, hpos, t', ht', ha_in, hi⟩⟩
            exact mul_nonpos_of_nonpos_of_nonneg hβi_le (hw_nonneg i)
          · rw [hw_supp i hi, mul_zero]
        · right
          push_neg at hHasNeg
          intro w ⟨hw_nonneg, _, hw_supp⟩
          refine Finset.sum_nonneg fun i _ => ?_
          change 0 ≤ β i * w i
          by_cases hi : i ∈ tetFinset t'
          · exact mul_nonneg (hHasNeg i hi) (hw_nonneg i)
          · rw [hw_supp i hi, mul_zero]
    have hMulti : ∀ (k : ℕ) (K : ZHLoopMan3 N_base),
        IsValidZHLoopMan3 M_carr M_bdry K →
        ∀ (planes : List (Fin K.n → ℝ)), planes.length = k →
        ∃ (K_cut : ZHLoopMan3 N_base)
          (ι_cut : (Fin K_cut.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
          (Ψ_cut : (Fin K.n → ℝ) → (Fin K_cut.n → ℝ)),
          IsZHCarrierManifoldRefinement M_carr M_bdry K K_cut ι_cut Ψ_cut ∧
          IsSignDefiniteOnPlanes (zhToDummyCombMan K) (zhToDummyCombMan K_cut) ι_cut planes := by
      intro k
      induction k with
      | zero =>
          intro K hVal planes hk
          rw [List.eq_nil_of_length_eq_zero hk]
          refine ⟨K, LinearMap.id, id, hRef_id K hVal, ?_⟩
          rintro α ⟨⟩
      | succ k ih =>
          intro K hVal planes hk
          rcases planes with _ | ⟨α, rest⟩
          · simp at hk
          · simp only [List.length_cons, Nat.add_right_cancel_iff] at hk
            obtain ⟨K₁, ι₁, Ψ₁, hRef₁, hSign_α⟩ :=
              hSinglePlane (activePairs K α).card K α rfl hVal
            let rest' : List (Fin K₁.n → ℝ) :=
              rest.map (fun β u => ∑ i : Fin K.n, β i * ι₁ (Pi.single u 1) i)
            have hlen' : rest'.length = k := by simp [rest', hk]
            obtain ⟨K₂, ι₂, Ψ₂, hRef₂, hSign_rest⟩ := ih K₁ hRef₁.1 rest' hlen'
            refine ⟨K₂, ι₁.comp ι₂, Ψ₂ ∘ Ψ₁, hRef_comp hRef₁ hRef₂, ?_⟩
            intro γ hγ t₂ ht₂
            rcases List.mem_cons.mp hγ with rfl | hγ_rest
            · obtain ⟨t₁, ht₁, hSub₂⟩ := hRef₂.2.2.2.2.2.2.1 t₂ ht₂
              rcases hSign_α γ (List.mem_singleton_self γ) t₁ ht₁ with hNeg | hPos
              · left
                intro w hw
                exact hNeg (ι₂ w) (hSub₂ (Set.mem_image_of_mem ι₂ hw))
              · right
                intro w hw
                exact hPos (ι₂ w) (hSub₂ (Set.mem_image_of_mem ι₂ hw))
            · let γ' : Fin K₁.n → ℝ := fun u => ∑ i : Fin K.n, γ i * ι₁ (Pi.single u 1) i
              have hγ'_mem : γ' ∈ rest' := List.mem_map.mpr ⟨γ, hγ_rest, rfl⟩
              rcases hSign_rest γ' hγ'_mem t₂ ht₂ with hNeg | hPos
              · left
                intro w hw
                change ∑ i : Fin K.n, γ i * ι₁ (ι₂ w) i ≤ 0
                rw [hLinPull ι₁ γ (ι₂ w)]
                exact hNeg w hw
              · right
                intro w hw
                change 0 ≤ ∑ i : Fin K.n, γ i * ι₁ (ι₂ w) i
                rw [hLinPull ι₁ γ (ι₂ w)]
                exact hPos w hw
    intro K hVal planes
    exact hMulti planes.length K hVal planes rfl
  intro N_base M_carr M_bdry K hValid planes
  refine h_s5 N_base M_carr M_bdry (fun K₀ hVal₀ a b lam hab hEdge hlam0 hlam1 => ?_) K hValid planes
  obtain ⟨hK'_ne, hK'_nodup, hK'_card4, hK'_vertCov, hStarK', hPreconnK', hMaps_baseK',
    hMaps_iota, hMaps_psi, hLeft_inv, hRight_inv, hBaseMap_eq, hSimp_sub,
    hIota_cast, hIota_last, hNotSimpAB, hProjSimp⟩ :=
    h_s2 N_base M_carr M_bdry K₀ hVal₀ a b lam hab hEdge hlam0 hlam1
  obtain ⟨hFaceDeg', hEdgeLk', hBdryCarr_iff, hBdryVert_cast, hBdryVert_last⟩ :=
    h_s3 N_base M_carr M_bdry K₀ hVal₀ a b lam hab hEdge hlam0 hlam1
  have hOrientCancel' :=
    h_s1 N_base (zhStellarBisectMan K₀ a b lam) hK'_nodup hK'_card4 hStarK'
  have hVertLk' :=
    h_s4 N_base M_carr M_bdry K₀ hVal₀ a b lam hab hEdge hBdryVert_cast hBdryVert_last
  have hValid' : IsValidZHLoopMan3 M_carr M_bdry (zhStellarBisectMan K₀ a b lam) :=
    ⟨hK'_ne, hK'_nodup, hK'_card4, hK'_vertCov, hOrientCancel', hStarK',
      hFaceDeg', hEdgeLk', hVertLk', hPreconnK', hMaps_baseK',
      fun _ hf => False.elim (List.not_mem_nil hf)⟩
  exact ⟨⟨hValid', hMaps_iota, hMaps_psi, hLeft_inv, hRight_inv, hBaseMap_eq,
    hSimp_sub, hBdryCarr_iff⟩, hIota_cast, hIota_last, hNotSimpAB, hProjSimp⟩


theorem zh_sd_flag_nodup_and_star_det_pos : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (K₀ : ZHLoopMan3 N_base),
      IsValidZHLoopMan3 M_carr M_bdry K₀ →
      let K₁ := zhSdLoopMan K₀
      K₁.tets ≠ [] ∧
      (K₁.tets.map tetFinset).Nodup ∧
      (∀ q ∈ K₁.tets, (tetFinset q).card = 4) ∧
      (∀ u : Fin K₁.n, ∃ q ∈ K₁.tets, u ∈ tetFinset q) ∧
      (∀ u : Fin K₁.n, ∀ q ∈ K₁.tets, u ∈ tetFinset q →
        0 < det3Vec (K₁.starPos u q.2.1 - K₁.starPos u q.1)
          (K₁.starPos u q.2.2.1 - K₁.starPos u q.1)
          (K₁.starPos u q.2.2.2 - K₁.starPos u q.1)) ∧
      IsBarycentricFlagSubdiv (zhToDummyCombMan K₀) (zhToDummyCombMan K₁)
        (sdSimplexDef (zhToDummyCombMan K₀)) (zhSdInclusion K₀) :=
by
  intro N_base M_carr M_bdry K₀ hValid₀
  dsimp only
  let D₀ : CombMan3 := zhToDummyCombMan K₀
  let K₁ : ZHLoopMan3 N_base := zhSdLoopMan K₀
  let D₁ : CombMan3 := zhToDummyCombMan K₁
  obtain ⟨hTetsNe₀, hNodup₀, hTetCard4₀, _, _, hStar₀, _⟩ := hValid₀
  have hStarDet₀ : ∀ v : Fin K₀.n, ∀ t ∈ K₀.tets, v ∈ tetFinset t →
      0 < det3Vec (K₀.starPos v t.2.1 - K₀.starPos v t.1)
        (K₀.starPos v t.2.2.1 - K₀.starPos v t.1)
        (K₀.starPos v t.2.2.2 - K₀.starPos v t.1) :=
    fun v => (hStar₀ v).1

  
  have hCard3 : ∀ x y z : Fin K₀.n, ({x, y, z} : Finset (Fin K₀.n)).card ≤ 3 := by
    intro x y z
    have h1 : ({x, y, z} : Finset (Fin K₀.n)).card ≤ ({y, z} : Finset (Fin K₀.n)).card + 1 :=
      Finset.card_insert_le x {y, z}
    have h2 : ({y, z} : Finset (Fin K₀.n)).card ≤ ({z} : Finset (Fin K₀.n)).card + 1 :=
      Finset.card_insert_le y {z}
    have h3 : ({z} : Finset (Fin K₀.n)).card = 1 := Finset.card_singleton z
    omega

  have hTetDistinct : ∀ t ∈ K₀.tets,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    rintro ⟨a, b, c, d⟩ ht
    have h4 : (tetFinset (a, b, c, d)).card = 4 := hTetCard4₀ (a, b, c, d) ht
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hEq
      have hSub : tetFinset (a, b, c, d) = {b, c, d} := by
        dsimp only [tetFinset]; rw [hEq, Finset.insert_idem]
      have hle := hCard3 b c d; rw [← hSub] at hle; omega
    · intro hEq
      have hSub : tetFinset (a, b, c, d) = {b, c, d} := by
        dsimp only [tetFinset]; rw [hEq, Finset.insert_comm c b, Finset.insert_idem]
      have hle := hCard3 b c d; rw [← hSub] at hle; omega
    · intro hEq
      have hSub : tetFinset (a, b, c, d) = {b, c, d} := by
        ext w; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, hEq]
        constructor
        · rintro (h | h | h | h) <;> simp only [h, true_or, or_true]
        · rintro (h | h | h) <;> simp only [h, true_or, or_true]
      have hle := hCard3 b c d; rw [← hSub] at hle; omega
    · intro hEq
      have hSub : tetFinset (a, b, c, d) = {a, c, d} := by
        dsimp only [tetFinset]; rw [hEq, Finset.insert_idem]
      have hle := hCard3 a c d; rw [← hSub] at hle; omega
    · intro hEq
      have hSub : tetFinset (a, b, c, d) = {a, c, d} := by
        dsimp only [tetFinset]; rw [hEq, Finset.insert_comm d c, Finset.pair_comm d d]
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h) <;> simp only [h, true_or, or_true]
        · rintro (h | h | h) <;> simp only [h, true_or, or_true]
      have hle := hCard3 a c d; rw [← hSub] at hle; omega
    · intro hEq
      have hSub : tetFinset (a, b, c, d) = {a, b, d} := by
        ext w; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton, hEq]
        constructor
        · rintro (h | h | h | h) <;> simp only [h, true_or, or_true]
        · rintro (h | h | h) <;> simp only [h, true_or, or_true]
      have hle := hCard3 a b d; rw [← hSub] at hle; omega

  have hSimplex_mk : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (s : Finset (Fin K₀.n)), s.Nonempty → s ⊆ tetFinset t →
      sdSimplexDef D₀ (sdMkInTet D₀ t ht s) = s := by
    intro t ht s hs_ne hs_sub
    have hs_mem : s ∈ sdVertFinset D₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ne, t, ht, hs_sub⟩
    unfold sdMkInTet
    simp only [hs_mem, ↓reduceDIte]
    unfold sdSimplexDef
    rw [(sdVertEquiv D₀).symm_apply_apply]

  
  have hF1 : Function.Injective (sdSimplexDef D₀) := by
    intro u₁ u₂ hEq
    exact (sdVertEquiv D₀).symm.injective (Subtype.ext hEq)

  have hF2 : ∀ u : Fin D₁.n, D₀.isSimplexOf (sdSimplexDef D₀ u) := by
    intro u
    exact (Finset.mem_filter.mp ((sdVertEquiv D₀).symm u).2).2

  have hF3 : ∀ s : Finset (Fin D₀.n), D₀.isSimplexOf s → ∃ u : Fin D₁.n, sdSimplexDef D₀ u = s := by
    intro s hs
    have hs' : s ∈ sdVertFinset D₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
    refine ⟨sdVertEquiv D₀ ⟨s, hs'⟩, ?_⟩
    unfold sdSimplexDef
    rw [(sdVertEquiv D₀).symm_apply_apply]

  have hF4 : ∀ u : Fin D₁.n,
      zhSdInclusion K₀ (simpBarycenter D₁.n {u}) = simpBarycenter D₀.n (sdSimplexDef D₀ u) := by
    intro u
    funext i
    change ∑ v : Fin (sdVertCard D₀),
        simpBarycenter (sdVertCard D₀) {u} v * simpBarycenter K₀.n (sdSimplexDef D₀ v) i =
      simpBarycenter K₀.n (sdSimplexDef D₀ u) i
    rw [Finset.sum_eq_single u]
    · have hu_bary : simpBarycenter (sdVertCard D₀) {u} u = 1 := by
        simp only [simpBarycenter, Finset.mem_singleton_self, ↓reduceIte,
          Finset.card_singleton, Nat.cast_one, div_one]
      rw [hu_bary, one_mul]
    · intro v _ hvu
      have hv_not : v ∉ ({u} : Finset (Fin (sdVertCard D₀))) := by
        simpa only [Finset.mem_singleton] using hvu
      have hv_bary : simpBarycenter (sdVertCard D₀) {u} v = 0 := by
        simp only [simpBarycenter, hv_not, ↓reduceIte]
      rw [hv_bary, zero_mul]
    · intro hu_not
      exact absurd (Finset.mem_univ u) hu_not

  
  have hC1 : K₁.tets ≠ [] := by
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil K₀.tets hTetsNe₀
    let mk₀ := sdMkInTet D₀ t₀ ht₀
    let q₀ := (mk₀ {t₀.1}, mk₀ {t₀.1, t₀.2.1}, mk₀ {t₀.1, t₀.2.1, t₀.2.2.1},
      mk₀ {t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2})
    have hq₀_emit : q₀ ∈ sdTetEmit D₀ t₀ ht₀ := by
      unfold sdTetEmit
      exact List.mem_cons_self
    have hq₀ : q₀ ∈ K₁.tets :=
      List.mem_flatMap.mpr ⟨⟨t₀, ht₀⟩, List.mem_attach _ _, hq₀_emit⟩
    intro hNil
    rw [hNil] at hq₀
    cases hq₀

  let evPerm4 {α : Type} (a b c d : α) : List (α × α × α × α) :=
    [(a, b, c, d), (a, c, d, b), (a, d, b, c),
     (b, a, d, c), (b, c, a, d), (b, d, c, a),
     (c, a, b, d), (c, b, d, a), (c, d, a, b),
     (d, a, c, b), (d, b, a, c), (d, c, b, a)]
  let odPerm4 {α : Type} (a b c d : α) : List (α × α × α × α) :=
    [(a, b, d, c), (a, d, c, b), (a, c, b, d),
     (b, a, c, d), (b, d, a, c), (b, c, d, a),
     (c, a, d, b), (c, d, b, a), (c, b, a, d),
     (d, a, b, c), (d, c, a, b), (d, b, c, a)]
  let perm4 {α : Type} (a b c d : α) : List (α × α × α × α) :=
    evPerm4 a b c d ++ odPerm4 a b c d

  let evTupleGen {α β : Type} (mk : Finset α → β) [DecidableEq α] (p : α × α × α × α) :
      β × β × β × β :=
    (mk {p.1}, mk {p.1, p.2.1}, mk {p.1, p.2.1, p.2.2.1}, mk {p.1, p.2.1, p.2.2.1, p.2.2.2})

  let odTupleGen {α β : Type} (mk : Finset α → β) [DecidableEq α] (p : α × α × α × α) :
      β × β × β × β :=
    (mk {p.1}, mk {p.1, p.2.1}, mk {p.1, p.2.1, p.2.2.1, p.2.2.2}, mk {p.1, p.2.1, p.2.2.1})

  have hEmitGen : ∀ {α β : Type} [DecidableEq α] (mk : Finset α → β) (a b c d : α),
      let ev := fun x₀ x₁ x₂ x₃ => (mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃})
      let od := fun x₀ x₁ x₂ x₃ => (mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂, x₃}, mk {x₀, x₁, x₂})
      [ev a b c d, ev a c d b, ev a d b c,
       ev b a d c, ev b c a d, ev b d c a,
       ev c a b d, ev c b d a, ev c d a b,
       ev d a c b, ev d b a c, ev d c b a,
       od a b d c, od a d c b, od a c b d,
       od b a c d, od b d a c, od b c d a,
       od c a d b, od c d b a, od c b a d,
       od d a b c, od d c a b, od d b c a] =
      (evPerm4 a b c d).map (evTupleGen mk) ++
      (odPerm4 a b c d).map (odTupleGen mk) :=
    fun _ _ _ _ _ => rfl

  let chainFinset (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) : Finset (Fin (sdVertCard D₀)) :=
    let mk := sdMkInTet D₀ t ht
    {mk {p.1}, mk {p.1, p.2.1}, mk {p.1, p.2.1, p.2.2.1}, mk {p.1, p.2.1, p.2.2.1, p.2.2.2}}

  have hEmitDecomp : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets),
      sdTetEmit D₀ t ht =
        (evPerm4 t.1 t.2.1 t.2.2.1 t.2.2.2).map (evTupleGen (sdMkInTet D₀ t ht)) ++
        (odPerm4 t.1 t.2.1 t.2.2.1 t.2.2.2).map (odTupleGen (sdMkInTet D₀ t ht)) := by
    intro t ht
    unfold sdTetEmit
    exact hEmitGen (sdMkInTet D₀ t ht) t.1 t.2.1 t.2.2.1 t.2.2.2

  have hMapTetFinsetEmit : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets),
      (sdTetEmit D₀ t ht).map tetFinset =
        (perm4 t.1 t.2.1 t.2.2.1 t.2.2.2).map (chainFinset t ht) := by
    intro t ht
    rw [hEmitDecomp t ht]
    dsimp only [perm4]
    rw [List.map_append, List.map_append, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left (fun p _ => ?_)
    dsimp only [Function.comp_apply, odTupleGen, chainFinset, tetFinset]
    let mk := sdMkInTet D₀ t ht
    change insert (mk {p.1}) (insert (mk {p.1, p.2.1})
        {mk {p.1, p.2.1, p.2.2.1, p.2.2.2}, mk {p.1, p.2.1, p.2.2.1}}) =
      insert (mk {p.1}) (insert (mk {p.1, p.2.1})
        {mk {p.1, p.2.1, p.2.2.1}, mk {p.1, p.2.1, p.2.2.1, p.2.2.2}})
    rw [Finset.pair_comm (mk {p.1, p.2.1, p.2.2.1, p.2.2.2}) (mk {p.1, p.2.1, p.2.2.1})]

  have hPerm4PropsGen : ∀ {α : Type} [DecidableEq α] {a b c d : α},
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ p ∈ perm4 a b c d,
        (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
         p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2) ∧
        ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset α) = {a, b, c, d} := by
    intro α _ a b c d hab hac had hbc hbd hcd p hp
    have hab' := hab.symm; have hac' := hac.symm; have had' := had.symm
    have hbc' := hbc.symm; have hbd' := hbd.symm; have hcd' := hcd.symm
    have hPermSet : ∀ x₀ x₁ x₂ x₃ : α,
        x₀ ∈ ({a, b, c, d} : Finset α) →
        x₁ ∈ ({a, b, c, d} : Finset α) →
        x₂ ∈ ({a, b, c, d} : Finset α) →
        x₃ ∈ ({a, b, c, d} : Finset α) →
        a ∈ ({x₀, x₁, x₂, x₃} : Finset α) →
        b ∈ ({x₀, x₁, x₂, x₃} : Finset α) →
        c ∈ ({x₀, x₁, x₂, x₃} : Finset α) →
        d ∈ ({x₀, x₁, x₂, x₃} : Finset α) →
        ({x₀, x₁, x₂, x₃} : Finset α) = {a, b, c, d} := by
      intro x₀ x₁ x₂ x₃ h0 h1 h2 h3 ha hb hc hd
      apply Finset.Subset.antisymm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
    rcases List.mem_append.mp hp with hp_ev | hp_od
    · simp only [evPerm4, List.mem_cons, List.not_mem_nil, or_false] at hp_ev
      rcases hp_ev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨by simp only [ne_eq, hab, hac, had, hbc, hbd, hcd, hab', hac', had', hbc', hbd', hcd',
            not_false_eq_true, and_self],
          hPermSet _ _ _ _
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])⟩
    · simp only [odPerm4, List.mem_cons, List.not_mem_nil, or_false] at hp_od
      rcases hp_od with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨by simp only [ne_eq, hab, hac, had, hbc, hbd, hcd, hab', hac', had', hbc', hbd', hcd',
            not_false_eq_true, and_self],
          hPermSet _ _ _ _
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
            (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])⟩

  have hPerm4Props : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (_ : t ∈ K₀.tets)
      (p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      p ∈ perm4 t.1 t.2.1 t.2.2.1 t.2.2.2 →
      (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
       p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2) ∧
      ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin K₀.n)) = tetFinset t := by
    intro t ht p hp
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hTetDistinct t ht
    exact hPerm4PropsGen hab hac had hbc hbd hcd p hp

  have hSubPrefix4 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      ({x₀} : Finset α) ⊆ {x₀, x₁, x₂, x₃} ∧
      ({x₀, x₁} : Finset α) ⊆ {x₀, x₁, x₂, x₃} ∧
      ({x₀, x₁, x₂} : Finset α) ⊆ {x₀, x₁, x₂, x₃} := by
    intro α _ x₀ x₁ x₂ x₃
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rw [Finset.mem_singleton.mp hz]
      simp only [Finset.mem_insert, true_or]
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with h | h <;> simp only [h, true_or, or_true]
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with h | h | h <;> simp only [h, true_or, or_true]

  have hPrefixSubs : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      p ∈ perm4 t.1 t.2.1 t.2.2.1 t.2.2.2 →
      let mk := sdMkInTet D₀ t ht
      let s₁ : Finset (Fin K₀.n) := {p.1}
      let s₂ : Finset (Fin K₀.n) := {p.1, p.2.1}
      let s₃ : Finset (Fin K₀.n) := {p.1, p.2.1, p.2.2.1}
      let s₄ : Finset (Fin K₀.n) := {p.1, p.2.1, p.2.2.1, p.2.2.2}
      sdSimplexDef D₀ (mk s₁) = s₁ ∧
      sdSimplexDef D₀ (mk s₂) = s₂ ∧
      sdSimplexDef D₀ (mk s₃) = s₃ ∧
      sdSimplexDef D₀ (mk s₄) = s₄ ∧
      s₁.card = 1 ∧ s₂.card = 2 ∧ s₃.card = 3 ∧ s₄.card = 4 := by
    intro t ht p hp
    obtain ⟨⟨hx01, hx02, _, hx12, _, _⟩, hs4_eq⟩ := hPerm4Props t ht p hp
    obtain ⟨h14, h24, h34⟩ := hSubPrefix4 p.1 p.2.1 p.2.2.1 p.2.2.2
    dsimp only
    have hs1_sub : ({p.1} : Finset (Fin K₀.n)) ⊆ tetFinset t := hs4_eq ▸ h14
    have hs2_sub : ({p.1, p.2.1} : Finset (Fin K₀.n)) ⊆ tetFinset t := hs4_eq ▸ h24
    have hs3_sub : ({p.1, p.2.1, p.2.2.1} : Finset (Fin K₀.n)) ⊆ tetFinset t := hs4_eq ▸ h34
    have hs4_sub : ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin K₀.n)) ⊆ tetFinset t :=
      hs4_eq.subset
    have hc3 : ({p.1, p.2.1, p.2.2.1} : Finset (Fin K₀.n)).card = 3 := by
      have hnot : p.1 ∉ ({p.2.1, p.2.2.1} : Finset (Fin K₀.n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, hx01, hx02, or_self, not_false_eq_true]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hx12]
    refine ⟨hSimplex_mk t ht _ (Finset.singleton_nonempty _) hs1_sub,
      hSimplex_mk t ht _ (Finset.insert_nonempty _ _) hs2_sub,
      hSimplex_mk t ht _ (Finset.insert_nonempty _ _) hs3_sub,
      hSimplex_mk t ht _ (Finset.insert_nonempty _ _) hs4_sub,
      Finset.card_singleton p.1,
      Finset.card_pair hx01,
      hc3,
      by rw [hs4_eq, hTetCard4₀ t ht]⟩

  
  have hAnchorMem : ∀ u : Fin (sdVertCard D₀), zhSdAnchor K₀ u ∈ sdSimplexDef D₀ u := by
    intro u
    unfold zhSdAnchor
    exact Finset.min'_mem _ _

  have hAnchorInTet : ∀ (u : Fin (sdVertCard D₀))
      (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (q : Fin (sdVertCard D₀) × Fin (sdVertCard D₀) × Fin (sdVertCard D₀) × Fin (sdVertCard D₀)),
      q ∈ sdTetEmit D₀ t ht → u ∈ tetFinset q → zhSdAnchor K₀ u ∈ tetFinset t := by
    intro u t ht q hq_emit hu_q
    have hmem_map : tetFinset q ∈ (perm4 t.1 t.2.1 t.2.2.1 t.2.2.2).map (chainFinset t ht) := by
      rw [← hMapTetFinsetEmit t ht]
      exact List.mem_map_of_mem hq_emit
    obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hmem_map
    rw [← hp_eq] at hu_q
    obtain ⟨hmk1, hmk2, hmk3, hmk4, _⟩ := hPrefixSubs t ht p hp
    obtain ⟨h14, h24, h34⟩ := hSubPrefix4 p.1 p.2.1 p.2.2.1 p.2.2.2
    have hs4_eq := (hPerm4Props t ht p hp).2
    have hSub_u : sdSimplexDef D₀ u ⊆ ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin K₀.n)) := by
      dsimp only [chainFinset] at hu_q
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_q
      rcases hu_q with hu | hu | hu | hu
      · rw [hu, hmk1]; exact h14
      · rw [hu, hmk2]; exact h24
      · rw [hu, hmk3]; exact h34
      · rw [hu, hmk4]
    rw [hs4_eq] at hSub_u
    exact hSub_u (hAnchorMem u)

  have hStarGeomBary : ∀ (v₀ : Fin K₀.n) (s : Finset (Fin K₀.n)),
      K₀.starGeom v₀ (simpBarycenter K₀.n s) =
        ((1 : ℝ) / (s.card : ℝ)) • ∑ i ∈ s, K₀.starPos v₀ i := by
    intro v₀ s
    unfold ZHLoopMan3.starGeom simpBarycenter
    simp only [ite_smul, zero_smul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.smul_sum]

  have hStarChainPos : ∀ (u : Fin (sdVertCard D₀))
      (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      p ∈ perm4 t.1 t.2.1 t.2.2.1 t.2.2.2 →
      let P := K₀.starPos (zhSdAnchor K₀ u)
      let mk := sdMkInTet D₀ t ht
      K₁.starPos u (mk {p.1}) = P p.1 ∧
      K₁.starPos u (mk {p.1, p.2.1}) = ((1 : ℝ) / 2) • (P p.1 + P p.2.1) ∧
      K₁.starPos u (mk {p.1, p.2.1, p.2.2.1}) = ((1 : ℝ) / 3) • (P p.1 + (P p.2.1 + P p.2.2.1)) ∧
      K₁.starPos u (mk {p.1, p.2.1, p.2.2.1, p.2.2.2}) =
        ((1 : ℝ) / 4) • (P p.1 + (P p.2.1 + (P p.2.2.1 + P p.2.2.2))) := by
    intro u t ht p hp
    obtain ⟨⟨hx01, hx02, hx03, hx12, hx13, hx23⟩, _⟩ := hPerm4Props t ht p hp
    obtain ⟨hmk1, hmk2, hmk3, hmk4, hc1, hc2, hc3, hc4⟩ := hPrefixSubs t ht p hp
    dsimp only
    change zhSdStarPos K₀ u _ = _ ∧ zhSdStarPos K₀ u _ = _ ∧
      zhSdStarPos K₀ u _ = _ ∧ zhSdStarPos K₀ u _ = _
    unfold zhSdStarPos
    dsimp only
    rw [hmk1, hmk2, hmk3, hmk4, hStarGeomBary, hStarGeomBary, hStarGeomBary, hStarGeomBary,
      hc1, hc2, hc3, hc4]
    have hnot3 : p.1 ∉ ({p.2.1, p.2.2.1} : Finset (Fin K₀.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, hx01, hx02, or_self, not_false_eq_true]
    have hnot4a : p.1 ∉ ({p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin K₀.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, hx01, hx02, hx03, or_self, not_false_eq_true]
    have hnot4b : p.2.1 ∉ ({p.2.2.1, p.2.2.2} : Finset (Fin K₀.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, hx12, hx13, or_self, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_singleton]; norm_num
    · rw [Finset.sum_pair hx01]; norm_num
    · rw [Finset.sum_insert hnot3, Finset.sum_pair hx12]; norm_num
    · rw [Finset.sum_insert hnot4a, Finset.sum_insert hnot4b, Finset.sum_pair hx23]; norm_num

  have hDetChainEv : ∀ p₀ p₁ p₂ p₃ : R3,
      det3Vec (((1 : ℝ) / 2) • (p₀ + p₁) - p₀)
        (((1 : ℝ) / 3) • (p₀ + (p₁ + p₂)) - p₀)
        (((1 : ℝ) / 4) • (p₀ + (p₁ + (p₂ + p₃))) - p₀) =
      ((1 : ℝ) / 24) * det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) := by
    intro p₀ p₁ p₂ p₃
    simp only [det3Vec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDetChainOd : ∀ p₀ p₁ p₂ p₃ : R3,
      det3Vec (((1 : ℝ) / 2) • (p₀ + p₁) - p₀)
        (((1 : ℝ) / 4) • (p₀ + (p₁ + (p₂ + p₃))) - p₀)
        (((1 : ℝ) / 3) • (p₀ + (p₁ + p₂)) - p₀) =
      -((1 : ℝ) / 24) * det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) := by
    intro p₀ p₁ p₂ p₃
    simp only [det3Vec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDetEvPerm : ∀ (pa pb pc pd : R3) (q : R3 × R3 × R3 × R3),
      q ∈ evPerm4 pa pb pc pd →
      det3Vec (q.2.1 - q.1) (q.2.2.1 - q.1) (q.2.2.2 - q.1) =
        det3Vec (pb - pa) (pc - pa) (pd - pa) := by
    intro pa pb pc pd q hq
    simp only [evPerm4, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [det3Vec, PiLp.sub_apply]; try ring)

  have hDetOdPerm : ∀ (pa pb pc pd : R3) (q : R3 × R3 × R3 × R3),
      q ∈ odPerm4 pa pb pc pd →
      det3Vec (q.2.1 - q.1) (q.2.2.1 - q.1) (q.2.2.2 - q.1) =
        -det3Vec (pb - pa) (pc - pa) (pd - pa) := by
    intro pa pb pc pd q hq
    simp only [odPerm4, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [det3Vec, PiLp.sub_apply]; try ring)

  have hC5 : ∀ u : Fin K₁.n, ∀ q ∈ K₁.tets, u ∈ tetFinset q →
      0 < det3Vec (K₁.starPos u q.2.1 - K₁.starPos u q.1)
        (K₁.starPos u q.2.2.1 - K₁.starPos u q.1)
        (K₁.starPos u q.2.2.2 - K₁.starPos u q.1) := by
    intro u q hq hu_q
    obtain ⟨⟨t, ht⟩, _, hq_emit⟩ := List.mem_flatMap.mp hq
    dsimp only at hq_emit
    have hv₀_t : zhSdAnchor K₀ u ∈ tetFinset t := hAnchorInTet u t ht q hq_emit hu_q
    let P := K₀.starPos (zhSdAnchor K₀ u)
    have hPos_t : 0 < det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1) :=
      hStarDet₀ (zhSdAnchor K₀ u) t ht hv₀_t
    rw [hEmitDecomp t ht] at hq_emit
    rcases List.mem_append.mp hq_emit with hq_ev | hq_od
    · obtain ⟨p, hp_ev, rfl⟩ := List.mem_map.mp hq_ev
      have hp_perm : p ∈ perm4 t.1 t.2.1 t.2.2.1 t.2.2.2 := List.mem_append_left _ hp_ev
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hStarChainPos u t ht p hp_perm
      dsimp only [evTupleGen]
      rw [hb1, hb2, hb3, hb4, hDetChainEv]
      have hPermP : (P p.1, P p.2.1, P p.2.2.1, P p.2.2.2) ∈
          evPerm4 (P t.1) (P t.2.1) (P t.2.2.1) (P t.2.2.2) := by
        change (fun q : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n =>
            (P q.1, P q.2.1, P q.2.2.1, P q.2.2.2)) p ∈
          (evPerm4 t.1 t.2.1 t.2.2.1 t.2.2.2).map
            (fun q => (P q.1, P q.2.1, P q.2.2.1, P q.2.2.2))
        exact List.mem_map_of_mem hp_ev
      rw [hDetEvPerm (P t.1) (P t.2.1) (P t.2.2.1) (P t.2.2.2) _ hPermP]
      exact mul_pos (by norm_num) hPos_t
    · obtain ⟨p, hp_od, rfl⟩ := List.mem_map.mp hq_od
      have hp_perm : p ∈ perm4 t.1 t.2.1 t.2.2.1 t.2.2.2 := List.mem_append_right _ hp_od
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hStarChainPos u t ht p hp_perm
      dsimp only [odTupleGen]
      rw [hb1, hb2, hb3, hb4, hDetChainOd]
      have hPermP : (P p.1, P p.2.1, P p.2.2.1, P p.2.2.2) ∈
          odPerm4 (P t.1) (P t.2.1) (P t.2.2.1) (P t.2.2.2) := by
        change (fun q : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n =>
            (P q.1, P q.2.1, P q.2.2.1, P q.2.2.2)) p ∈
          (odPerm4 t.1 t.2.1 t.2.2.1 t.2.2.2).map
            (fun q => (P q.1, P q.2.1, P q.2.2.1, P q.2.2.2))
        exact List.mem_map_of_mem hp_od
      rw [hDetOdPerm (P t.1) (P t.2.1) (P t.2.2.1) (P t.2.2.2) _ hPermP]
      have hEq : -((1 : ℝ) / 24) * -det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1)
          (P t.2.2.2 - P t.1) =
          ((1 : ℝ) / 24) * det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1) := by
        ring
      rw [hEq]
      exact mul_pos (by norm_num) hPos_t

  
  have hChainImage : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      p ∈ perm4 t.1 t.2.1 t.2.2.1 t.2.2.2 →
      (chainFinset t ht p).image (sdSimplexDef D₀) =
        ({({p.1} : Finset (Fin K₀.n)), {p.1, p.2.1}, {p.1, p.2.1, p.2.2.1},
          {p.1, p.2.1, p.2.2.1, p.2.2.2}} : Finset (Finset (Fin K₀.n))) := by
    intro t ht p hp
    obtain ⟨hmk1, hmk2, hmk3, hmk4, _⟩ := hPrefixSubs t ht p hp
    dsimp only [chainFinset]
    rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
      hmk1, hmk2, hmk3, hmk4]

  have hChainCard4 : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
      (p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      p ∈ perm4 t.1 t.2.1 t.2.2.1 t.2.2.2 →
      (chainFinset t ht p).card = 4 := by
    intro t ht p hp
    obtain ⟨_, _, _, _, hc1, hc2, hc3, hc4⟩ := hPrefixSubs t ht p hp
    rw [← Finset.card_image_of_injective _ hF1, hChainImage t ht p hp]
    have h12 : ({p.1} : Finset (Fin K₀.n)) ≠ {p.1, p.2.1} :=
      fun h => by have := congrArg Finset.card h; omega
    have h13 : ({p.1} : Finset (Fin K₀.n)) ≠ {p.1, p.2.1, p.2.2.1} :=
      fun h => by have := congrArg Finset.card h; omega
    have h14 : ({p.1} : Finset (Fin K₀.n)) ≠ {p.1, p.2.1, p.2.2.1, p.2.2.2} :=
      fun h => by have := congrArg Finset.card h; omega
    have h23 : ({p.1, p.2.1} : Finset (Fin K₀.n)) ≠ {p.1, p.2.1, p.2.2.1} :=
      fun h => by have := congrArg Finset.card h; omega
    have h24 : ({p.1, p.2.1} : Finset (Fin K₀.n)) ≠ {p.1, p.2.1, p.2.2.1, p.2.2.2} :=
      fun h => by have := congrArg Finset.card h; omega
    have h34 : ({p.1, p.2.1, p.2.2.1} : Finset (Fin K₀.n)) ≠ {p.1, p.2.1, p.2.2.1, p.2.2.2} :=
      fun h => by have := congrArg Finset.card h; omega
    have hn1 : ({p.1} : Finset (Fin K₀.n)) ∉
        ({({p.1, p.2.1} : Finset (Fin K₀.n)), {p.1, p.2.1, p.2.2.1},
          {p.1, p.2.1, p.2.2.1, p.2.2.2}} : Finset (Finset (Fin K₀.n))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, h12, h13, h14, or_self, not_false_eq_true]
    have hn2 : ({p.1, p.2.1} : Finset (Fin K₀.n)) ∉
        ({({p.1, p.2.1, p.2.2.1} : Finset (Fin K₀.n)),
          {p.1, p.2.1, p.2.2.1, p.2.2.2}} : Finset (Finset (Fin K₀.n))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, h23, h24, or_self, not_false_eq_true]
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2, Finset.card_pair h34]

  have hC3 : ∀ q ∈ K₁.tets, (tetFinset q).card = 4 := by
    intro q hq
    obtain ⟨⟨t, ht⟩, _, hq_emit⟩ := List.mem_flatMap.mp hq
    have hmem : tetFinset q ∈ (perm4 t.1 t.2.1 t.2.2.1 t.2.2.2).map (chainFinset t ht) := by
      rw [← hMapTetFinsetEmit t ht]
      exact List.mem_map_of_mem hq_emit
    obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hmem
    rw [← hp_eq]
    exact hChainCard4 t ht p hp

  have hPerm4Nodup : ∀ {α : Type} {a b c d : α},
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (perm4 a b c d).Nodup := by
    intro α a b c d hab hac had hbc hbd hcd
    have hab' := hab.symm; have hac' := hac.symm; have had' := had.symm
    have hbc' := hbc.symm; have hbd' := hbd.symm; have hcd' := hcd.symm
    simp only [perm4, evPerm4, odPerm4, List.cons_append, List.nil_append,
      List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
      hab, hac, had, hbc, hbd, hcd, hab', hac', had', hbc', hbd', hcd',
      false_and, and_false, or_false, not_false_eq_true, and_self]

  have hC2 : (K₁.tets.map tetFinset).Nodup := by
    change ((D₀.tets.attach.flatMap (fun ⟨t, ht⟩ => sdTetEmit D₀ t ht)).map tetFinset).Nodup
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩ _
      dsimp only [Function.comp_def]
      rw [hMapTetFinsetEmit t ht]
      refine List.Nodup.map_on ?_ ?_
      · rintro ⟨x₀, x₁, x₂, x₃⟩ hp ⟨y₀, y₁, y₂, y₃⟩ hp' hEq
        obtain ⟨⟨hx01, hx02, hx03, hx12, hx13, hx23⟩, _⟩ := hPerm4Props t ht _ hp
        obtain ⟨_, _, _, _, hc1, hc2, hc3, hc4⟩ := hPrefixSubs t ht _ hp
        obtain ⟨_, _, _, _, hc1', hc2', hc3', hc4'⟩ := hPrefixSubs t ht _ hp'
        dsimp only at hx01 hx02 hx03 hx12 hx13 hx23 hc1 hc2 hc3 hc4 hc1' hc2' hc3' hc4'
        have hImgEq : ({({x₀} : Finset (Fin K₀.n)), {x₀, x₁}, {x₀, x₁, x₂}, {x₀, x₁, x₂, x₃}} :
              Finset (Finset (Fin K₀.n))) =
            {({y₀} : Finset (Fin K₀.n)), {y₀, y₁}, {y₀, y₁, y₂}, {y₀, y₁, y₂, y₃}} := by
          rw [← hChainImage t ht _ hp, ← hChainImage t ht _ hp', hEq]
        have hMemRhs : ∀ s ∈ ({({x₀} : Finset (Fin K₀.n)), {x₀, x₁}, {x₀, x₁, x₂},
              {x₀, x₁, x₂, x₃}} : Finset (Finset (Fin K₀.n))),
            s = {y₀} ∨ s = {y₀, y₁} ∨ s = {y₀, y₁, y₂} ∨ s = {y₀, y₁, y₂, y₃} := by
          intro s hs
          rw [hImgEq] at hs
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hs
        have hs1_eq : ({x₀} : Finset (Fin K₀.n)) = {y₀} := by
          rcases hMemRhs {x₀}
              (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or]) with
              h | h | h | h
          · exact h
          · exfalso; have := congrArg Finset.card h; omega
          · exfalso; have := congrArg Finset.card h; omega
          · exfalso; have := congrArg Finset.card h; omega
        have hx0 : x₀ = y₀ := Finset.singleton_inj.mp hs1_eq
        have hs2_eq : ({x₀, x₁} : Finset (Fin K₀.n)) = {y₀, y₁} := by
          rcases hMemRhs {x₀, x₁}
              (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) with
              h | h | h | h
          · exfalso; have := congrArg Finset.card h; omega
          · exact h
          · exfalso; have := congrArg Finset.card h; omega
          · exfalso; have := congrArg Finset.card h; omega
        have hx1 : x₁ = y₁ := by
          have hmem : x₁ ∈ ({y₀, y₁} : Finset (Fin K₀.n)) := by
            rw [← hs2_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h10 | h11
          · exact absurd (hx0.trans h10.symm) hx01
          · exact h11
        have hs3_eq : ({x₀, x₁, x₂} : Finset (Fin K₀.n)) = {y₀, y₁, y₂} := by
          rcases hMemRhs {x₀, x₁, x₂}
              (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]) with
              h | h | h | h
          · exfalso; have := congrArg Finset.card h; omega
          · exfalso; have := congrArg Finset.card h; omega
          · exact h
          · exfalso; have := congrArg Finset.card h; omega
        have hx2 : x₂ = y₂ := by
          have hmem : x₂ ∈ ({y₀, y₁, y₂} : Finset (Fin K₀.n)) := by
            rw [← hs3_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h20 | h21 | h22
          · exact absurd (hx0.trans h20.symm) hx02
          · exact absurd (hx1.trans h21.symm) hx12
          · exact h22
        have hs4_eq : ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = {y₀, y₁, y₂, y₃} := by
          rcases hMemRhs {x₀, x₁, x₂, x₃}
              (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]) with
              h | h | h | h
          · exfalso; have := congrArg Finset.card h; omega
          · exfalso; have := congrArg Finset.card h; omega
          · exfalso; have := congrArg Finset.card h; omega
          · exact h
        have hx3 : x₃ = y₃ := by
          have hmem : x₃ ∈ ({y₀, y₁, y₂, y₃} : Finset (Fin K₀.n)) := by
            rw [← hs4_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h30 | h31 | h32 | h33
          · exact absurd (hx0.trans h30.symm) hx03
          · exact absurd (hx1.trans h31.symm) hx13
          · exact absurd (hx2.trans h32.symm) hx23
          · exact h33
        rw [hx0, hx1, hx2, hx3]
      · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hTetDistinct t ht
        exact hPerm4Nodup hab hac had hbc hbd hcd
    · have hTetsNodup₀ : D₀.tets.Nodup := List.Nodup.of_map tetFinset hNodup₀
      have hAttachPw : List.Pairwise (· ≠ ·) D₀.tets.attach :=
        List.nodup_iff_pairwise_ne.mp (List.nodup_attach.mpr hTetsNodup₀)
      refine hAttachPw.imp ?_
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hne_sub
      rw [Function.onFun, List.disjoint_left]
      intro S hS₁ hS₂
      dsimp only [Function.comp_def] at hS₁ hS₂
      rw [hMapTetFinsetEmit t₁ ht₁] at hS₁
      rw [hMapTetFinsetEmit t₂ ht₂] at hS₂
      obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hS₁
      obtain ⟨p₂, hp₂, hChainEq⟩ := List.mem_map.mp hS₂
      obtain ⟨_, _, _, _, _, _, _, hc4_1⟩ := hPrefixSubs t₁ ht₁ p₁ hp₁
      obtain ⟨_, _, _, _, hc1_2, hc2_2, hc3_2, _⟩ := hPrefixSubs t₂ ht₂ p₂ hp₂
      have hs4_t₁ := (hPerm4Props t₁ ht₁ p₁ hp₁).2
      have hs4_t₂ := (hPerm4Props t₂ ht₂ p₂ hp₂).2
      have hImgEq : ({({p₂.1} : Finset (Fin K₀.n)), {p₂.1, p₂.2.1}, {p₂.1, p₂.2.1, p₂.2.2.1},
            {p₂.1, p₂.2.1, p₂.2.2.1, p₂.2.2.2}} : Finset (Finset (Fin K₀.n))) =
          {({p₁.1} : Finset (Fin K₀.n)), {p₁.1, p₁.2.1}, {p₁.1, p₁.2.1, p₁.2.2.1},
            {p₁.1, p₁.2.1, p₁.2.2.1, p₁.2.2.2}} := by
        rw [← hChainImage t₂ ht₂ p₂ hp₂, ← hChainImage t₁ ht₁ p₁ hp₁, hChainEq]
      have hMem4 : ({p₁.1, p₁.2.1, p₁.2.2.1, p₁.2.2.2} : Finset (Fin K₀.n)) ∈
          ({({p₂.1} : Finset (Fin K₀.n)), {p₂.1, p₂.2.1}, {p₂.1, p₂.2.1, p₂.2.2.1},
            {p₂.1, p₂.2.1, p₂.2.2.1, p₂.2.2.2}} : Finset (Finset (Fin K₀.n))) := by
        rw [hImgEq]
        simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hMem4
      have hEq4 : ({p₁.1, p₁.2.1, p₁.2.2.1, p₁.2.2.2} : Finset (Fin K₀.n)) =
          {p₂.1, p₂.2.1, p₂.2.2.1, p₂.2.2.2} := by
        rcases hMem4 with h | h | h | h
        · exfalso; have := congrArg Finset.card h; omega
        · exfalso; have := congrArg Finset.card h; omega
        · exfalso; have := congrArg Finset.card h; omega
        · exact h
      have hTetEq : tetFinset t₁ = tetFinset t₂ := by
        rw [← hs4_t₁, hEq4, hs4_t₂]
      have ht_eq : t₁ = t₂ :=
        (List.nodup_map_iff_inj_on hTetsNodup₀).mp hNodup₀ t₁ ht₁ t₂ ht₂ hTetEq
      exact hne_sub (Subtype.ext ht_eq)

  
  have hMemPerm2 : ∀ {u v z₁ z₂ : Fin K₀.n},
      (z₁ = u ∨ z₁ = v) → (z₂ = u ∨ z₂ = v) → z₁ ≠ z₂ →
      (z₁ = u ∧ z₂ = v) ∨ (z₁ = v ∧ z₂ = u) := by
    intro u v z₁ z₂ hz₁ hz₂ hne
    rcases hz₁ with h1u | h1v <;> rcases hz₂ with h2u | h2v
    · exact absurd (h1u.trans h2u.symm) hne
    · exact Or.inl ⟨h1u, h2v⟩
    · exact Or.inr ⟨h1v, h2u⟩
    · exact absurd (h1v.trans h2v.symm) hne

  have hMemPerm3 : ∀ {u v w y₁ y₂ y₃ : Fin K₀.n},
      (y₁ = u ∨ y₁ = v ∨ y₁ = w) →
      (y₂ = u ∨ y₂ = v ∨ y₂ = w) →
      (y₃ = u ∨ y₃ = v ∨ y₃ = w) →
      y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      (y₁, y₂, y₃) ∈ [(u, v, w), (u, w, v), (v, u, w), (v, w, u), (w, u, v), (w, v, u)] := by
    intro u v w y₁ y₂ y₃ hy₁ hy₂ hy₃ h12 h13 h23
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hy₁ with h1u | h1v | h1w
    · have hy₂' : y₂ = v ∨ y₂ = w := by
        rcases hy₂ with h | h | h
        · exact absurd (h1u.trans h.symm) h12
        · exact Or.inl h
        · exact Or.inr h
      have hy₃' : y₃ = v ∨ y₃ = w := by
        rcases hy₃ with h | h | h
        · exact absurd (h1u.trans h.symm) h13
        · exact Or.inl h
        · exact Or.inr h
      rcases hMemPerm2 hy₂' hy₃' h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · left; rw [h1u, h2, h3]
      · right; left; rw [h1u, h2, h3]
    · have hy₂' : y₂ = u ∨ y₂ = w := by
        rcases hy₂ with h | h | h
        · exact Or.inl h
        · exact absurd (h1v.trans h.symm) h12
        · exact Or.inr h
      have hy₃' : y₃ = u ∨ y₃ = w := by
        rcases hy₃ with h | h | h
        · exact Or.inl h
        · exact absurd (h1v.trans h.symm) h13
        · exact Or.inr h
      rcases hMemPerm2 hy₂' hy₃' h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · right; right; left; rw [h1v, h2, h3]
      · right; right; right; left; rw [h1v, h2, h3]
    · have hy₂' : y₂ = u ∨ y₂ = v := by
        rcases hy₂ with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (h1w.trans h.symm) h12
      have hy₃' : y₃ = u ∨ y₃ = v := by
        rcases hy₃ with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (h1w.trans h.symm) h13
      rcases hMemPerm2 hy₂' hy₃' h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · right; right; right; right; left; rw [h1w, h2, h3]
      · right; right; right; right; right; rw [h1w, h2, h3]

  have hMemPerm4 : ∀ {a b c d x₀ x₁ x₂ x₃ : Fin K₀.n},
      x₀ ∈ ({a, b, c, d} : Finset (Fin K₀.n)) →
      x₁ ∈ ({a, b, c, d} : Finset (Fin K₀.n)) →
      x₂ ∈ ({a, b, c, d} : Finset (Fin K₀.n)) →
      x₃ ∈ ({a, b, c, d} : Finset (Fin K₀.n)) →
      x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      (x₀, x₁, x₂, x₃) ∈ perm4 a b c d := by
    intro a b c d x₀ x₁ x₂ x₃ hx₀ hx₁ hx₂ hx₃ h01 h02 h03 h12 h13 h23
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀ hx₁ hx₂ hx₃
    rcases hx₀ with h0a | h0b | h0c | h0d
    · have hx₁' : x₁ = b ∨ x₁ = c ∨ x₁ = d := by
        rcases hx₁ with h | h | h | h
        · exact absurd (h0a.trans h.symm) h01
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hx₂' : x₂ = b ∨ x₂ = c ∨ x₂ = d := by
        rcases hx₂ with h | h | h | h
        · exact absurd (h0a.trans h.symm) h02
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hx₃' : x₃ = b ∨ x₃ = c ∨ x₃ = d := by
        rcases hx₃ with h | h | h | h
        · exact absurd (h0a.trans h.symm) h03
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have h3 := hMemPerm3 hx₁' hx₂' hx₃' h12 h13 h23
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      change (x₀, (x₁, x₂, x₃)) ∈ perm4 a b c d
      rw [h0a]
      rcases h3 with h | h | h | h | h | h <;>
        (rw [h]; simp only [perm4, evPerm4, odPerm4, List.mem_append, List.mem_cons, true_or, or_true])
    · have hx₁' : x₁ = a ∨ x₁ = c ∨ x₁ = d := by
        rcases hx₁ with h | h | h | h
        · exact Or.inl h
        · exact absurd (h0b.trans h.symm) h01
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hx₂' : x₂ = a ∨ x₂ = c ∨ x₂ = d := by
        rcases hx₂ with h | h | h | h
        · exact Or.inl h
        · exact absurd (h0b.trans h.symm) h02
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hx₃' : x₃ = a ∨ x₃ = c ∨ x₃ = d := by
        rcases hx₃ with h | h | h | h
        · exact Or.inl h
        · exact absurd (h0b.trans h.symm) h03
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have h3 := hMemPerm3 hx₁' hx₂' hx₃' h12 h13 h23
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      change (x₀, (x₁, x₂, x₃)) ∈ perm4 a b c d
      rw [h0b]
      rcases h3 with h | h | h | h | h | h <;>
        (rw [h]; simp only [perm4, evPerm4, odPerm4, List.mem_append, List.mem_cons, true_or, or_true])
    · have hx₁' : x₁ = a ∨ x₁ = b ∨ x₁ = d := by
        rcases hx₁ with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd (h0c.trans h.symm) h01
        · exact Or.inr (Or.inr h)
      have hx₂' : x₂ = a ∨ x₂ = b ∨ x₂ = d := by
        rcases hx₂ with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd (h0c.trans h.symm) h02
        · exact Or.inr (Or.inr h)
      have hx₃' : x₃ = a ∨ x₃ = b ∨ x₃ = d := by
        rcases hx₃ with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd (h0c.trans h.symm) h03
        · exact Or.inr (Or.inr h)
      have h3 := hMemPerm3 hx₁' hx₂' hx₃' h12 h13 h23
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      change (x₀, (x₁, x₂, x₃)) ∈ perm4 a b c d
      rw [h0c]
      rcases h3 with h | h | h | h | h | h <;>
        (rw [h]; simp only [perm4, evPerm4, odPerm4, List.mem_append, List.mem_cons, true_or, or_true])
    · have hx₁' : x₁ = a ∨ x₁ = b ∨ x₁ = c := by
        rcases hx₁ with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (h0d.trans h.symm) h01
      have hx₂' : x₂ = a ∨ x₂ = b ∨ x₂ = c := by
        rcases hx₂ with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (h0d.trans h.symm) h02
      have hx₃' : x₃ = a ∨ x₃ = b ∨ x₃ = c := by
        rcases hx₃ with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (h0d.trans h.symm) h03
      have h3 := hMemPerm3 hx₁' hx₂' hx₃' h12 h13 h23
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      change (x₀, (x₁, x₂, x₃)) ∈ perm4 a b c d
      rw [h0d]
      rcases h3 with h | h | h | h | h | h <;>
        (rw [h]; simp only [perm4, evPerm4, odPerm4, List.mem_append, List.mem_cons, true_or, or_true])

  have hF5 : ∀ σ : Finset (Fin D₁.n),
      D₁.isSimplexOf σ ↔
        (σ.Nonempty ∧
          ∀ a ∈ σ, ∀ b ∈ σ, sdSimplexDef D₀ a ⊆ sdSimplexDef D₀ b ∨
            sdSimplexDef D₀ b ⊆ sdSimplexDef D₀ a) := by
    intro σ
    constructor
    · rintro ⟨hσ_ne, q, hq, hσ_sub⟩
      refine ⟨hσ_ne, ?_⟩
      obtain ⟨⟨t, ht⟩, _, hq_emit⟩ := List.mem_flatMap.mp hq
      have hmem : tetFinset q ∈ (perm4 t.1 t.2.1 t.2.2.1 t.2.2.2).map (chainFinset t ht) := by
        rw [← hMapTetFinsetEmit t ht]
        exact List.mem_map_of_mem hq_emit
      obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hmem
      obtain ⟨hmk1, hmk2, hmk3, hmk4, _⟩ := hPrefixSubs t ht p hp
      let c₁ : Finset (Fin K₀.n) := {p.1}
      let c₂ : Finset (Fin K₀.n) := {p.1, p.2.1}
      let c₃ : Finset (Fin K₀.n) := {p.1, p.2.1, p.2.2.1}
      let c₄ : Finset (Fin K₀.n) := {p.1, p.2.1, p.2.2.1, p.2.2.2}
      have hc12 : c₁ ⊆ c₂ := by
        intro z hz; rw [Finset.mem_singleton.mp hz]; simp only [c₂, Finset.mem_insert, true_or]
      have hc23 : c₂ ⊆ c₃ := by
        intro z hz; simp only [c₂, c₃, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with h | h <;> simp only [h, true_or, or_true]
      obtain ⟨hc14, hc24, hc34⟩ := hSubPrefix4 p.1 p.2.1 p.2.2.1 p.2.2.2
      have hc13 : c₁ ⊆ c₃ := hc12.trans hc23
      have hInChain : ∀ u ∈ σ,
          sdSimplexDef D₀ u = c₁ ∨ sdSimplexDef D₀ u = c₂ ∨
          sdSimplexDef D₀ u = c₃ ∨ sdSimplexDef D₀ u = c₄ := by
        intro u hu
        have hu_q : u ∈ chainFinset t ht p := by rw [hp_eq]; exact hσ_sub hu
        dsimp only [chainFinset] at hu_q
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_q
        rcases hu_q with h | h | h | h
        · left; rw [h, hmk1]
        · right; left; rw [h, hmk2]
        · right; right; left; rw [h, hmk3]
        · right; right; right; rw [h, hmk4]
      intro a ha b hb
      rcases hInChain a ha with ha1 | ha2 | ha3 | ha4 <;>
        rcases hInChain b hb with hb1 | hb2 | hb3 | hb4
      · left; rw [ha1, hb1]
      · left; rw [ha1, hb2]; exact hc12
      · left; rw [ha1, hb3]; exact hc13
      · left; rw [ha1, hb4]; exact hc14
      · right; rw [ha2, hb1]; exact hc12
      · left; rw [ha2, hb2]
      · left; rw [ha2, hb3]; exact hc23
      · left; rw [ha2, hb4]; exact hc24
      · right; rw [ha3, hb1]; exact hc13
      · right; rw [ha3, hb2]; exact hc23
      · left; rw [ha3, hb3]
      · left; rw [ha3, hb4]; exact hc34
      · right; rw [ha4, hb1]; exact hc14
      · right; rw [ha4, hb2]; exact hc24
      · right; rw [ha4, hb3]; exact hc34
      · left; rw [ha4, hb4]
    · rintro ⟨hσ_ne, hComp⟩
      have hSubOfCardLe : ∀ a ∈ σ, ∀ b ∈ σ,
          (sdSimplexDef D₀ a).card ≤ (sdSimplexDef D₀ b).card →
          sdSimplexDef D₀ a ⊆ sdSimplexDef D₀ b := by
        intro a ha b hb hle
        rcases hComp a ha b hb with hab | hba
        · exact hab
        · rw [Finset.eq_of_subset_of_card_le hba hle]
      obtain ⟨u_max, hu_max, hMaxCard⟩ :=
        Finset.exists_max_image σ (fun u => (sdSimplexDef D₀ u).card) hσ_ne
      obtain ⟨_, t, ht, hMaxSub⟩ := hF2 u_max
      have hAllSub : ∀ a ∈ σ, sdSimplexDef D₀ a ⊆ tetFinset t := fun a ha =>
        (hSubOfCardLe a ha u_max hu_max (hMaxCard a ha)).trans hMaxSub
      have hCardBounds : ∀ a ∈ σ, 1 ≤ (sdSimplexDef D₀ a).card ∧ (sdSimplexDef D₀ a).card ≤ 4 := by
        intro a ha
        have hpos : 0 < (sdSimplexDef D₀ a).card := Finset.card_pos.mpr (hF2 a).1
        have hle : (sdSimplexDef D₀ a).card ≤ (tetFinset t).card := Finset.card_le_card (hAllSub a ha)
        rw [hTetCard4₀ t ht] at hle
        exact ⟨by omega, hle⟩
      have hPeelStep : ∀ (r' : ℕ), 1 ≤ r' → ∀ (S : Finset (Fin K₀.n)),
          S.card = r' + 1 →
          (∀ a ∈ σ, (sdSimplexDef D₀ a).card ≤ r' + 1 → sdSimplexDef D₀ a ⊆ S) →
          ∃ (x : Fin K₀.n) (S' : Finset (Fin K₀.n)),
            x ∈ S ∧ S'.card = r' ∧ x ∉ S' ∧ insert x S' = S ∧
            (∀ a ∈ σ, (sdSimplexDef D₀ a).card ≤ r' → sdSimplexDef D₀ a ⊆ S') := by
        intro r' hr' S hS_card hInv
        let σ_le := σ.filter (fun a => (sdSimplexDef D₀ a).card ≤ r')
        by_cases hNe : σ_le.Nonempty
        · obtain ⟨u_s, hu_s_mem, hMax_s⟩ :=
            Finset.exists_max_image σ_le (fun a => (sdSimplexDef D₀ a).card) hNe
          obtain ⟨hu_s, hle_s⟩ := Finset.mem_filter.mp hu_s_mem
          let M := sdSimplexDef D₀ u_s
          have hM_sub_S : M ⊆ S := hInv u_s hu_s (by omega)
          have hNotSub : ¬ (S ⊆ M) := by
            intro hSM
            have hle := Finset.card_le_card hSM
            change S.card ≤ M.card at hle
            have hle_M : M.card ≤ r' := hle_s
            omega
          obtain ⟨x, hx_S, hx_not_M⟩ := Finset.not_subset.mp hNotSub
          refine ⟨x, S.erase x, hx_S, ?_, Finset.notMem_erase x S, Finset.insert_erase hx_S, ?_⟩
          · have hc := Finset.card_erase_of_mem hx_S
            omega
          · intro a ha ha_le
            have ha_mem : a ∈ σ_le := Finset.mem_filter.mpr ⟨ha, ha_le⟩
            have ha_sub_M : sdSimplexDef D₀ a ⊆ M :=
              hSubOfCardLe a ha u_s hu_s (hMax_s a ha_mem)
            exact ha_sub_M.trans (Finset.subset_erase.mpr ⟨hM_sub_S, hx_not_M⟩)
        · have hS_pos : 0 < S.card := by omega
          obtain ⟨x, hx_S⟩ := Finset.card_pos.mp hS_pos
          refine ⟨x, S.erase x, hx_S, ?_, Finset.notMem_erase x S, Finset.insert_erase hx_S, ?_⟩
          · have hc := Finset.card_erase_of_mem hx_S
            omega
          · intro a ha ha_le
            exfalso
            exact hNe ⟨a, Finset.mem_filter.mpr ⟨ha, ha_le⟩⟩
      let S₄ : Finset (Fin K₀.n) := tetFinset t
      have hCard₄ : S₄.card = 4 := hTetCard4₀ t ht
      have hInv₄ : ∀ a ∈ σ, (sdSimplexDef D₀ a).card ≤ 4 → sdSimplexDef D₀ a ⊆ S₄ :=
        fun a ha _ => hAllSub a ha
      obtain ⟨x₃, S₃, _, hCard₃, hx₃_not, hIns₃, hInv₃⟩ :=
        hPeelStep 3 (by omega) S₄ hCard₄ hInv₄
      obtain ⟨x₂, S₂, _, hCard₂, hx₂_not, hIns₂, hInv₂⟩ :=
        hPeelStep 2 (by omega) S₃ hCard₃ hInv₃
      obtain ⟨x₁, S₁, _, hCard₁, hx₁_not, hIns₁, hInv₁⟩ :=
        hPeelStep 1 (by omega) S₂ hCard₂ hInv₂
      obtain ⟨x₀, hS₁_eq⟩ := Finset.card_eq_one.mp hCard₁
      have hS₂_eq : S₂ = {x₀, x₁} := by
        rw [← hIns₁, hS₁_eq, Finset.pair_comm]
      have hS₃_eq : S₃ = {x₀, x₁, x₂} := by
        rw [← hIns₂, hS₂_eq, Finset.insert_comm x₂ x₀, Finset.pair_comm x₂ x₁]
      have hS₄_eq : S₄ = {x₀, x₁, x₂, x₃} := by
        rw [← hIns₃, hS₃_eq, Finset.insert_comm x₃ x₀, Finset.insert_comm x₃ x₁,
          Finset.pair_comm x₃ x₂]
      have hx01 : x₀ ≠ x₁ := by
        intro hEq; apply hx₁_not; rw [hS₁_eq, hEq]; exact Finset.mem_singleton_self x₁
      have hx02 : x₀ ≠ x₂ := by
        intro hEq; apply hx₂_not; rw [hS₂_eq, hEq]
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
      have hx12 : x₁ ≠ x₂ := by
        intro hEq; apply hx₂_not; rw [hS₂_eq, hEq]
        simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
      have hx03 : x₀ ≠ x₃ := by
        intro hEq; apply hx₃_not; rw [hS₃_eq, hEq]
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
      have hx13 : x₁ ≠ x₃ := by
        intro hEq; apply hx₃_not; rw [hS₃_eq, hEq]
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      have hx23 : x₂ ≠ x₃ := by
        intro hEq; apply hx₃_not; rw [hS₃_eq, hEq]
        simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
      have hTetSetEq : ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = {t.1, t.2.1, t.2.2.1, t.2.2.2} :=
        hS₄_eq.symm
      have hx₀_in : x₀ ∈ ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)) := by
        rw [← hTetSetEq]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
      have hx₁_in : x₁ ∈ ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)) := by
        rw [← hTetSetEq]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      have hx₂_in : x₂ ∈ ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)) := by
        rw [← hTetSetEq]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      have hx₃_in : x₃ ∈ ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₀.n)) := by
        rw [← hTetSetEq]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
      have hp_mem : (x₀, x₁, x₂, x₃) ∈ perm4 t.1 t.2.1 t.2.2.1 t.2.2.2 :=
        hMemPerm4 hx₀_in hx₁_in hx₂_in hx₃_in hx01 hx02 hx03 hx12 hx13 hx23
      have hChainInMap : chainFinset t ht (x₀, x₁, x₂, x₃) ∈ (sdTetEmit D₀ t ht).map tetFinset := by
        rw [hMapTetFinsetEmit t ht]
        exact List.mem_map_of_mem hp_mem
      obtain ⟨q, hq_emit, hq_fin⟩ := List.mem_map.mp hChainInMap
      have hq_tets : q ∈ D₁.tets :=
        List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, hq_emit⟩
      obtain ⟨hmk1, hmk2, hmk3, hmk4, _⟩ := hPrefixSubs t ht (x₀, x₁, x₂, x₃) hp_mem
      dsimp only at hmk1 hmk2 hmk3 hmk4
      refine ⟨hσ_ne, q, hq_tets, ?_⟩
      intro a ha
      rw [hq_fin]
      dsimp only [chainFinset]
      obtain ⟨hc_lo, hc_hi⟩ := hCardBounds a ha
      have hCases : (sdSimplexDef D₀ a).card = 1 ∨ (sdSimplexDef D₀ a).card = 2 ∨
          (sdSimplexDef D₀ a).card = 3 ∨ (sdSimplexDef D₀ a).card = 4 := by omega
      rcases hCases with hc | hc | hc | hc
      · have hEqS : sdSimplexDef D₀ a = {x₀} := by
          rw [← hS₁_eq]
          exact Finset.eq_of_subset_of_card_le (hInv₁ a ha (by omega)) (by omega)
        have ha_eq : a = sdMkInTet D₀ t ht {x₀} := hF1 (hEqS.trans hmk1.symm)
        rw [ha_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
      · have hEqS : sdSimplexDef D₀ a = {x₀, x₁} := by
          rw [← hS₂_eq]
          exact Finset.eq_of_subset_of_card_le (hInv₂ a ha (by omega)) (by omega)
        have ha_eq : a = sdMkInTet D₀ t ht {x₀, x₁} := hF1 (hEqS.trans hmk2.symm)
        rw [ha_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · have hEqS : sdSimplexDef D₀ a = {x₀, x₁, x₂} := by
          rw [← hS₃_eq]
          exact Finset.eq_of_subset_of_card_le (hInv₃ a ha (by omega)) (by omega)
        have ha_eq : a = sdMkInTet D₀ t ht {x₀, x₁, x₂} := hF1 (hEqS.trans hmk3.symm)
        rw [ha_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · have hEqS : sdSimplexDef D₀ a = {x₀, x₁, x₂, x₃} := by
          rw [← hS₄_eq]
          exact Finset.eq_of_subset_of_card_le (hInv₄ a ha (by omega)) (by omega)
        have ha_eq : a = sdMkInTet D₀ t ht {x₀, x₁, x₂, x₃} := hF1 (hEqS.trans hmk4.symm)
        rw [ha_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]

  have hC4 : ∀ u : Fin K₁.n, ∃ q ∈ K₁.tets, u ∈ tetFinset q := by
    intro u
    have hSimp : D₁.isSimplexOf ({u} : Finset (Fin D₁.n)) := by
      refine (hF5 {u}).mpr ⟨Finset.singleton_nonempty u, ?_⟩
      intro a ha b hb
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact Or.inl Finset.Subset.rfl
    obtain ⟨_, q, hq, hsub⟩ := hSimp
    exact ⟨q, hq, Finset.singleton_subset_iff.mp hsub⟩

  exact ⟨hC1, hC2, hC3, hC4, hC5, ⟨hF1, hF2, hF3, hF4, hF5⟩⟩

