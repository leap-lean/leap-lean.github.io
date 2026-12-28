import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part75

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ear_shell_combinatorial_dir_edges : ∀ (hWind : WindingEngineSpec) (P : List (ℝ × ℝ))
      (ear_idx : List (Fin P.length × Fin P.length × Fin P.length)),
      IsSimplePoly2D P →
      ear_idx.length + 2 = P.length →
      PolyTriangulationData P 1 (ear_idx.map (eval2DTri P)) →
      IsConforming2DTriList (ear_idx.map (eval2DTri P)) →
      ∀ (hpos : 0 < P.length),
        let bdryIdx : ℕ → Fin P.length := fun r => ⟨r % P.length, Nat.mod_lt r hpos⟩
        let dirEdges := ear_idx.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
        let bdryEdges := (List.range P.length).map (fun r =>
          (bdryIdx r, bdryIdx ((r + 1) % P.length)))
        ∃ intEdges : List (Fin P.length × Fin P.length),
          intEdges.Nodup ∧
          (∀ e ∈ intEdges, e.1.val + 1 < e.2.val ∧ ¬ (e.1.val = 0 ∧ e.2.val + 1 = P.length)) ∧
          (∀ e ∈ intEdges,
            Disjoint (openSegment ℝ (P[e.1.val]'e.1.isLt) (P[e.2.val]'e.2.isLt)) (polyEdgeSet2D P) ∧
            ∀ p ∈ openSegment ℝ (P[e.1.val]'e.1.isLt) (P[e.2.val]'e.2.isLt), wRay P p = 1) ∧
          List.Pairwise (fun e₁ e₂ =>
            Disjoint (openSegment ℝ (P[e₁.1.val]'e₁.1.isLt) (P[e₁.2.val]'e₁.2.isLt))
                     (openSegment ℝ (P[e₂.1.val]'e₂.1.isLt) (P[e₂.2.val]'e₂.2.isLt))) intEdges ∧
          (intEdges.length + 3 ≤ P.length →
            ear_idx ≠ [] ∧
            (∀ α : Fin P.length, ∃ τ ∈ ear_idx, α = τ.1 ∨ α = τ.2.1 ∨ α = τ.2.2) ∧
            (∀ j : Fin P.length,
              let jn : Fin P.length := ⟨(j.val + 1) % P.length, Nat.mod_lt _ hpos⟩
              ∃ τ ∈ ear_idx,
                (j = τ.1 ∨ j = τ.2.1 ∨ j = τ.2.2) ∧
                (jn = τ.1 ∨ jn = τ.2.1 ∨ jn = τ.2.2)) ∧
            dirEdges.Nodup ∧
            dirEdges.Perm (bdryEdges ++ intEdges ++ intEdges.map Prod.swap)) :=
by
  have simple_poly2d_inc_normal_jump_and_fwd_ray :
      ∀ (_hWind : WindingEngineSpec) (P : List (ℝ × ℝ)),
        IsSimplePoly2D P →
        (∀ x : ℝ × ℝ, wRay P x = 0 ∨ wRay P x = 1) →
        IsClosed (polyEdgeSet2D P) ∧
        (∀ i j : Fin P.length, P[i.val]'i.isLt = P[j.val]'j.isLt → i = j) ∧
        (∀ k j : Fin P.length,
          P[k.val]'k.isLt ∉ openSegment ℝ (P[j.val]'j.isLt)
            (P[(j.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) ∧
        (∀ w ∈ polyEdgeSet2D P, ∀ ε : ℝ, 0 < ε →
          ∃ z ∈ Metric.ball w ε, z ∉ polyEdgeSet2D P ∧ wRay P z = 0) ∧
        (∀ (u : Fin P.length) (q_end : ℝ × ℝ),
          q_end ≠ P[u.val]'u.isLt →
          openSegment ℝ (P[u.val]'u.isLt) q_end ⊆ polyEdgeSet2D P →
          (let a := P[u.val]'u.isLt
           let nL := (-(q_end.2 - a.2), q_end.1 - a.1)
           ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
             ∃ η : ℝ, 0 < η ∧ η < r ∧ wRay P (((1 - s) • a + s • q_end) + η • nL) = 1) →
          ∃ lam : ℝ, 0 < lam ∧
            q_end - P[u.val]'u.isLt =
              lam • (P[(u.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt)) -
                     P[u.val]'u.isLt)) := by
    intro hWind P hSimp hWRay01
    have hm3 : 3 ≤ P.length := hSimp.1
    have hm_pos : 0 < P.length := by omega
    let nxt : Fin P.length → Fin P.length :=
      fun i => ⟨(i.val + 1) % P.length, Nat.mod_lt _ hm_pos⟩
    let E : Fin P.length → Set (ℝ × ℝ) :=
      fun i => segment ℝ (P[i.val]'i.isLt) (P[(nxt i).val]'(nxt i).isLt)
    have hGetEq : ∀ {a b : ℕ} (ha : a < P.length) (hb : b < P.length),
        a = b → P[a]'ha = P[b]'hb := by
      intro a b ha hb h
      subst h
      rfl
    have hCompSeg : ∀ a b : ℝ × ℝ, IsCompact (segment ℝ a b) := by
      intro a b
      rw [← convexHull_pair]
      exact Set.Finite.isCompact_convexHull ℝ (Set.toFinite _)
    have hClosedSeg : ∀ a b : ℝ × ℝ, IsClosed (segment ℝ a b) :=
      fun a b => (hCompSeg a b).isClosed
    have hClosedE : IsClosed (polyEdgeSet2D P) := by
      unfold polyEdgeSet2D
      exact isClosed_iUnion_of_finite fun i => hClosedSeg _ _
    have hOpenNe : ∀ {a b x : ℝ × ℝ}, a ≠ b → x ∈ openSegment ℝ a b → x ≠ a ∧ x ≠ b := by
      intro a b x hab hx
      rcases hx with ⟨α, β, hα, hβ, hαβ, rfl⟩
      constructor
      · intro hEq
        have h1 : β • (b - a) = 0 := by
          have hα' : α = 1 - β := by linarith
          rw [hα'] at hEq
          calc β • (b - a) = ((1 - β) • a + β • b) - a := by
                rw [sub_smul, one_smul, smul_sub]; abel
            _ = a - a := by rw [hEq]
            _ = 0 := sub_self a
        rcases smul_eq_zero.mp h1 with hβ0 | hsub0
        · linarith
        · exact hab (sub_eq_zero.mp hsub0).symm
      · intro hEq
        have h1 : α • (a - b) = 0 := by
          have hβ' : β = 1 - α := by linarith
          rw [hβ'] at hEq
          calc α • (a - b) = (α • a + (1 - α) • b) - b := by
                rw [sub_smul, one_smul, smul_sub]; abel
            _ = b - b := by rw [hEq]
            _ = 0 := sub_self b
        rcases smul_eq_zero.mp h1 with hα0 | hsub0
        · linarith
        · exact hab (sub_eq_zero.mp hsub0)
    have hSegMemOpen : ∀ {a b x : ℝ × ℝ}, x ∈ segment ℝ a b → x ≠ a → x ≠ b →
        ∃ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) • a + t • b = x := by
      intro a b x hx hxa hxb
      rcases hx with ⟨α, β, hα, hβ, hαβ, rfl⟩
      have hα_pos : 0 < α := lt_of_le_of_ne hα (by
        intro h0
        subst h0
        simp only [zero_add] at hαβ
        subst hαβ
        simp only [zero_smul, one_smul, zero_add] at hxb
        exact hxb rfl)
      have hβ_pos : 0 < β := lt_of_le_of_ne hβ (by
        intro h0
        subst h0
        simp only [add_zero] at hαβ
        subst hαβ
        simp only [one_smul, zero_smul, add_zero] at hxa
        exact hxa rfl)
      refine ⟨β, ⟨hβ_pos, by linarith⟩, ?_⟩
      have hα' : α = 1 - β := by linarith
      rw [hα']
    have hVertInc : ∀ k j : Fin P.length, P[k.val]'k.isLt ∈ E j →
        k.val = j.val ∨ k.val = (j.val + 1) % P.length := by
      intro k j hMem
      by_contra hNot
      push Not at hNot
      rcases hNot with ⟨hkj, hkjn⟩
      have hMemK : P[k.val]'k.isLt ∈ E k := left_mem_segment ℝ _ _
      by_cases hkn : (k.val + 1) % P.length = j.val
      · have hj2 : (j.val + 1) % P.length = (k.val + 2) % P.length := by
          calc (j.val + 1) % P.length = ((k.val + 1) % P.length + 1) % P.length := by rw [hkn]
            _ = (k.val + 2) % P.length := Nat.mod_add_mod (k.val + 1) P.length 1
        have hSegEq : E j =
            segment ℝ (P[(k.val + 1) % P.length]'(Nat.mod_lt _ hm_pos))
              (P[(k.val + 2) % P.length]'(Nat.mod_lt _ hm_pos)) := by
          dsimp only [E, nxt]
          rw [hGetEq j.isLt _ hkn.symm, hGetEq _ _ hj2]
        rw [hSegEq] at hMem
        have hSub := hSimp.2.2.1 k ⟨hMemK, hMem⟩
        rw [Set.mem_singleton_iff] at hSub
        exact hSimp.2.1 k hSub
      · have hDisj := hSimp.2.2.2 k j hkj hkn (Ne.symm hkjn)
        exact Set.disjoint_left.mp hDisj hMemK hMem
    have hInjP : ∀ i j : Fin P.length, P[i.val]'i.isLt = P[j.val]'j.isLt → i = j := by
      intro i j hEq
      have hMem : P[i.val]'i.isLt ∈ E j := by
        rw [hEq]
        exact left_mem_segment ℝ _ _
      rcases hVertInc i j hMem with hij | hijn
      · exact Fin.ext hij
      · exfalso
        have hEq2 : P[j.val]'j.isLt = P[(nxt j).val]'(nxt j).isLt := by
          rw [← hEq]
          exact hGetEq i.isLt _ hijn
        exact hSimp.2.1 j hEq2
    have hNoPolyVertOnOpen : ∀ k j : Fin P.length,
        P[k.val]'k.isLt ∉ openSegment ℝ (P[j.val]'j.isLt) (P[(nxt j).val]'(nxt j).isLt) := by
      intro k j hOpen
      have hNe := hOpenNe (hSimp.2.1 j) hOpen
      rcases hVertInc k j (openSegment_subset_segment ℝ _ _ hOpen) with hkj | hkjn
      · exact hNe.1 (hGetEq k.isLt j.isLt hkj)
      · exact hNe.2 (hGetEq k.isLt (nxt j).isLt hkjn)
    have hOpenPolyDisj : ∀ j i : Fin P.length, i ≠ j →
        Disjoint (openSegment ℝ (P[j.val]'j.isLt) (P[(nxt j).val]'(nxt j).isLt)) (E i) := by
      intro j i hij
      rw [Set.disjoint_left]
      intro x hxOpen hxEi
      have hNe := hOpenNe (hSimp.2.1 j) hxOpen
      have hxEj : x ∈ E j := openSegment_subset_segment ℝ _ _ hxOpen
      by_cases hji : (j.val + 1) % P.length = i.val
      · have hi2 : (i.val + 1) % P.length = (j.val + 2) % P.length := by
          calc (i.val + 1) % P.length = ((j.val + 1) % P.length + 1) % P.length := by rw [hji]
            _ = (j.val + 2) % P.length := Nat.mod_add_mod (j.val + 1) P.length 1
        have hEiEq : E i =
            segment ℝ (P[(j.val + 1) % P.length]'(Nat.mod_lt _ hm_pos))
              (P[(j.val + 2) % P.length]'(Nat.mod_lt _ hm_pos)) := by
          dsimp only [E, nxt]
          rw [hGetEq i.isLt _ hji.symm, hGetEq _ _ hi2]
        rw [hEiEq] at hxEi
        have hSub := hSimp.2.2.1 j ⟨hxEj, hxEi⟩
        rw [Set.mem_singleton_iff] at hSub
        exact hNe.2 hSub
      · by_cases hij_mod : (i.val + 1) % P.length = j.val
        · have hj2 : (j.val + 1) % P.length = (i.val + 2) % P.length := by
            calc (j.val + 1) % P.length = ((i.val + 1) % P.length + 1) % P.length := by rw [hij_mod]
              _ = (i.val + 2) % P.length := Nat.mod_add_mod (i.val + 1) P.length 1
          have hEjEq : E j =
              segment ℝ (P[(i.val + 1) % P.length]'(Nat.mod_lt _ hm_pos))
                (P[(i.val + 2) % P.length]'(Nat.mod_lt _ hm_pos)) := by
            dsimp only [E, nxt]
            rw [hGetEq j.isLt _ hij_mod.symm, hGetEq _ _ hj2]
          rw [hEjEq] at hxEj
          have hSub := hSimp.2.2.1 i ⟨hxEi, hxEj⟩
          rw [Set.mem_singleton_iff] at hSub
          exact hNe.1 (hSub.trans (hGetEq _ j.isLt hij_mod))
        · have hval_ne : j.val ≠ i.val := fun hv => hij (Fin.ext hv).symm
          exact Set.disjoint_left.mp (hSimp.2.2.2 j i hval_ne hji hij_mod) hxEj hxEi
    have hOpenJump : ∀ (j : Fin P.length) (s₀ : ℝ), s₀ ∈ Set.Ioo (0 : ℝ) 1 →
        let a := P[j.val]'j.isLt
        let b := P[(nxt j).val]'(nxt j).isLt
        let p₀ := (1 - s₀) • a + s₀ • b
        let nL := (-(b.2 - a.2), b.1 - a.1)
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
          p₀ + η • nL ∉ polyEdgeSet2D P ∧
          p₀ - η • nL ∉ polyEdgeSet2D P ∧
          wRay P (p₀ + η • nL) = 1 ∧
          wRay P (p₀ - η • nL) = 0 := by
      intro j s₀ hs₀ a b p₀ nL
      have hab : a ≠ b := hSimp.2.1 j
      have hSqPos : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
        by_contra hle
        have h1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
        have h2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
        exact hab (Prod.ext (by linarith) (by linarith))
      let s_lo : ℝ := min s₀ (1 / 2)
      let s_hi : ℝ := max s₀ (1 / 2)
      have hs_lo : s_lo ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_min hs₀.1 (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
      have hs_hi : s_hi ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt hs₀.2 (by norm_num)⟩
      let q_lo : ℝ × ℝ := (1 - s_lo) • a + s_lo • b
      let q_hi : ℝ × ℝ := (1 - s_hi) • a + s_hi • b
      let mid : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
      have hq_lo_open : q_lo ∈ openSegment ℝ a b :=
        ⟨1 - s_lo, s_lo, by linarith [hs_lo.2], hs_lo.1, by ring, rfl⟩
      have hq_hi_open : q_hi ∈ openSegment ℝ a b :=
        ⟨1 - s_hi, s_hi, by linarith [hs_hi.2], hs_hi.1, by ring, rfl⟩
      let K₀ : Set (ℝ × ℝ) := segment ℝ q_lo q_hi
      have hK₀_sub : K₀ ⊆ openSegment ℝ a b :=
        (convex_openSegment a b).segment_subset hq_lo_open hq_hi_open
      have hp₀_K₀ : p₀ ∈ K₀ := by
        rcases le_total s₀ (1 / 2) with hle | hge
        · have hEq : q_lo = p₀ := by dsimp only [q_lo, s_lo, p₀]; rw [min_eq_left hle]
          rw [← hEq]; exact left_mem_segment ℝ _ _
        · have hEq : q_hi = p₀ := by dsimp only [q_hi, s_hi, p₀]; rw [max_eq_left hge]
          rw [← hEq]; exact right_mem_segment ℝ _ _
      have hmid_K₀ : mid ∈ K₀ := by
        rcases le_total s₀ (1 / 2) with hle | hge
        · have hEq : q_hi = mid := by
            dsimp only [q_hi, s_hi, mid]
            rw [max_eq_right hle]
            norm_num
          rw [← hEq]; exact right_mem_segment ℝ _ _
        · have hEq : q_lo = mid := by
            dsimp only [q_lo, s_lo, mid]
            rw [min_eq_right hge]
            norm_num
          rw [← hEq]; exact left_mem_segment ℝ _ _
      let E_other : Set (ℝ × ℝ) := ⋃ i ∈ Finset.univ.erase j, E i
      have hCompK₀ : IsCompact K₀ := hCompSeg q_lo q_hi
      have hCompOther : IsCompact E_other :=
        (Finset.univ.erase j).finite_toSet.isCompact_biUnion fun i _ => hCompSeg _ _
      have hNxtNe : nxt j ≠ j := by
        intro hEq
        have hv : (j.val + 1) % P.length = j.val := congrArg Fin.val hEq
        rcases Nat.lt_or_eq_of_le (show j.val + 1 ≤ P.length by omega) with hlt | heq
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [heq, Nat.mod_self] at hv; omega
      have hNeOther : E_other.Nonempty :=
        ⟨b, Set.mem_biUnion (Finset.mem_erase.mpr ⟨hNxtNe, Finset.mem_univ _⟩)
          (left_mem_segment ℝ _ _)⟩
      obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hMin⟩ :=
        (hCompK₀.prod hCompOther).exists_isMinOn
          (Set.Nonempty.prod ⟨q_lo, left_mem_segment ℝ _ _⟩ hNeOther)
          continuous_dist.continuousOn
      have hMin' : ∀ q ∈ K₀, ∀ y ∈ E_other, dist x₀ y₀ ≤ dist q y :=
        fun q hq y hy => isMinOn_iff.mp hMin (q, y) ⟨hq, hy⟩
      have hxy_ne : x₀ ≠ y₀ := by
        intro hEq
        rw [← hEq] at hy₀
        simp only [E_other, Set.mem_iUnion, Finset.mem_erase] at hy₀
        rcases hy₀ with ⟨i, ⟨hij, _⟩, hxEi⟩
        exact Set.disjoint_left.mp (hOpenPolyDisj j i hij) (hK₀_sub hx₀) hxEi
      have hd_pos : 0 < dist x₀ y₀ := dist_pos.mpr hxy_ne
      obtain ⟨δ₀, hδ₀_pos, hδ₀_jump⟩ := hWind.2.2.2.1 P hSimp j
      have hnL_denom : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
      let η₀ : ℝ := min δ₀ (dist x₀ y₀ / (‖nL‖ + 1))
      have hη₀_pos : 0 < η₀ := lt_min hδ₀_pos (div_pos hd_pos hnL_denom)
      have hShiftOff : ∀ (q : ℝ × ℝ) (σ : ℝ), q ∈ K₀ → σ ≠ 0 →
          |σ| < dist x₀ y₀ / (‖nL‖ + 1) → q + σ • nL ∉ polyEdgeSet2D P := by
        intro q σ hq hσ_ne hσ_lt hMemE
        unfold polyEdgeSet2D at hMemE
        rw [Set.mem_iUnion] at hMemE
        rcases hMemE with ⟨i, hiMem⟩
        by_cases hij : i = j
        · rw [hij] at hiMem
          have hqEj : q ∈ E j := openSegment_subset_segment ℝ _ _ (hK₀_sub hq)
          rcases hqEj with ⟨α₁, β₁, _, _, hαβ₁, hqEq⟩
          rcases hiMem with ⟨α₂, β₂, _, _, hαβ₂, hzEq⟩
          have hDetZ : det2D (b - a) ((q + σ • nL) - a) = 0 := by
            rw [← hzEq]
            have hα₂ : α₂ = 1 - β₂ := by linarith
            rw [hα₂]
            simp only [a, b, nxt, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
            ring
          have hDetCalc : det2D (b - a) ((q + σ • nL) - a) =
              σ * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
            rw [← hqEq]
            have hα₁ : α₁ = 1 - β₁ := by linarith
            rw [hα₁]
            simp only [a, b, nL, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
            ring
          rw [hDetCalc] at hDetZ
          exact mul_ne_zero hσ_ne (ne_of_gt hSqPos) hDetZ
        · have hzOther : q + σ • nL ∈ E_other :=
            Set.mem_biUnion (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩) hiMem
          have hle := hMin' q hq (q + σ • nL) hzOther
          have hdist : dist q (q + σ • nL) = |σ| * ‖nL‖ := by
            rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
          have hlt1 : |σ| * (‖nL‖ + 1) < dist x₀ y₀ := (lt_div_iff₀ hnL_denom).mp hσ_lt
          have hlt2 : |σ| * ‖nL‖ ≤ |σ| * (‖nL‖ + 1) := by nlinarith [abs_nonneg σ]
          linarith
      refine ⟨η₀, hη₀_pos, ?_⟩
      intro η hη_pos hη_lt
      have hη_δ₀ : η < δ₀ := lt_of_lt_of_le hη_lt (min_le_left _ _)
      have hη_d : η < dist x₀ y₀ / (‖nL‖ + 1) := lt_of_lt_of_le hη_lt (min_le_right _ _)
      have hSegShiftMem : ∀ (q : ℝ × ℝ) (σ : ℝ), q ∈ K₀ →
          q + σ • nL ∈ segment ℝ (q_lo + σ • nL) (q_hi + σ • nL) := by
        intro q σ ⟨α, β, hα, hβ, hαβ, hqEq⟩
        refine ⟨α, β, hα, hβ, hαβ, ?_⟩
        rw [← hqEq]
        have hα' : α = 1 - β := by linarith
        rw [hα']
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
      have hSegShiftDisj : ∀ σ : ℝ, σ ≠ 0 → |σ| < dist x₀ y₀ / (‖nL‖ + 1) →
          Disjoint (segment ℝ (q_lo + σ • nL) (q_hi + σ • nL)) (polyEdgeSet2D P) := by
        intro σ hσ_ne hσ_lt
        rw [Set.disjoint_left]
        rintro z ⟨α, β, hα, hβ, hαβ, rfl⟩
        have hEq : α • (q_lo + σ • nL) + β • (q_hi + σ • nL) = (α • q_lo + β • q_hi) + σ • nL := by
          have hα' : α = 1 - β := by linarith
          rw [hα']
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
        rw [hEq]
        exact hShiftOff (α • q_lo + β • q_hi) σ ⟨α, β, hα, hβ, hαβ, rfl⟩ hσ_ne hσ_lt
      have hPosAbs : |η| < dist x₀ y₀ / (‖nL‖ + 1) := by rwa [abs_of_pos hη_pos]
      have hNegAbs : |-η| < dist x₀ y₀ / (‖nL‖ + 1) := by rwa [abs_neg, abs_of_pos hη_pos]
      have hp₀_pos_off : p₀ + η • nL ∉ polyEdgeSet2D P :=
        hShiftOff p₀ η hp₀_K₀ (ne_of_gt hη_pos) hPosAbs
      have hp₀_neg_off : p₀ - η • nL ∉ polyEdgeSet2D P := by
        simpa only [sub_eq_add_neg, neg_smul] using
          hShiftOff p₀ (-η) hp₀_K₀ (neg_ne_zero.mpr (ne_of_gt hη_pos)) hNegAbs
      have hw_pos : wRay P (p₀ + η • nL) = wRay P (mid + η • nL) :=
        hWind.2.2.1 P hm3 _ (convex_segment _ _).isPreconnected
          (hSegShiftDisj η (ne_of_gt hη_pos) hPosAbs)
          _ (hSegShiftMem p₀ η hp₀_K₀) _ (hSegShiftMem mid η hmid_K₀)
      have hw_neg : wRay P (p₀ - η • nL) = wRay P (mid - η • nL) := by
        simpa only [sub_eq_add_neg, neg_smul] using
          hWind.2.2.1 P hm3 _ (convex_segment _ _).isPreconnected
            (hSegShiftDisj (-η) (neg_ne_zero.mpr (ne_of_gt hη_pos)) hNegAbs)
            _ (hSegShiftMem p₀ (-η) hp₀_K₀) _ (hSegShiftMem mid (-η) hmid_K₀)
      have hJumpMid : wRay P (mid + η • nL) - wRay P (mid - η • nL) = 1 :=
        (hδ₀_jump η hη_pos hη_δ₀).2.2
      have h01_pos := hWRay01 (p₀ + η • nL)
      have h01_neg := hWRay01 (p₀ - η • nL)
      exact ⟨hp₀_pos_off, hp₀_neg_off, by omega, by omega⟩
    refine ⟨hClosedE, hInjP, hNoPolyVertOnOpen, ?_, ?_⟩
    · intro w hw ε hε
      unfold polyEdgeSet2D at hw
      rw [Set.mem_iUnion] at hw
      rcases hw with ⟨j, hwEj⟩
      let a := P[j.val]'j.isLt
      let b := P[(nxt j).val]'(nxt j).isLt
      let nL := (-(b.2 - a.2), b.1 - a.1)
      rcases hwEj with ⟨α₀, t₀, hα₀, ht₀, hαt₀, hwEq⟩
      have ht₀_le : t₀ ≤ 1 := by linarith
      have hba_denom : 0 < ‖b - a‖ + 1 := by linarith [norm_nonneg (b - a)]
      let δ_s : ℝ := min (1 / 2) (ε / (2 * (‖b - a‖ + 1)))
      have hδs_pos : 0 < δ_s := lt_min (by norm_num) (div_pos hε (by linarith))
      have hδs_le : δ_s ≤ 1 / 2 := min_le_left _ _
      let s₀ : ℝ := (1 - δ_s) * t₀ + (1 / 2) * δ_s
      have hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1 := by
        dsimp only [s₀]
        exact ⟨by nlinarith, by nlinarith⟩
      let p₀ : ℝ × ℝ := (1 - s₀) • a + s₀ • b
      have hp₀_diff : p₀ - w = (δ_s * (1 / 2 - t₀)) • (b - a) := by
        rw [← hwEq]
        have hα₀' : α₀ = 1 - t₀ := by linarith
        rw [hα₀']
        dsimp only [p₀, s₀, a, b, nxt]
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
      have hp₀_norm : ‖p₀ - w‖ < ε / 2 := by
        rw [hp₀_diff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδs_pos]
        have hhalf : |1 / 2 - t₀| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h1 : δ_s * |1 / 2 - t₀| * ‖b - a‖ ≤ δ_s * (1 / 2) * ‖b - a‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf (le_of_lt hδs_pos))
            (norm_nonneg _)
        have h2 : δ_s * (‖b - a‖ + 1) ≤ ε / 2 := by
          have hle : δ_s ≤ ε / (2 * (‖b - a‖ + 1)) := min_le_right _ _
          have h3 := mul_le_mul_of_nonneg_right hle (le_of_lt hba_denom)
          have h4 : ε / (2 * (‖b - a‖ + 1)) * (‖b - a‖ + 1) = ε / 2 := by
            field_simp [ne_of_gt hba_denom]
          linarith
        nlinarith [norm_nonneg (b - a), hδs_pos]
      obtain ⟨η₀, hη₀_pos, hJump⟩ := hOpenJump j s₀ hs₀
      have hnL_denom : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
      let η : ℝ := (min η₀ (ε / (2 * (‖nL‖ + 1)))) / 2
      have hη_pos : 0 < η := div_pos (lt_min hη₀_pos (div_pos hε (by linarith))) (by norm_num)
      have hη_lt₀ : η < η₀ := by
        dsimp only [η]
        linarith [min_le_left η₀ (ε / (2 * (‖nL‖ + 1)))]
      have hη_norm : ‖η • nL‖ < ε / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
        have hle : η < ε / (2 * (‖nL‖ + 1)) := by
          have hpos' := hη_pos
          dsimp only [η] at hpos' ⊢
          linarith [min_le_right η₀ (ε / (2 * (‖nL‖ + 1)))]
        have h1 := (lt_div_iff₀ (show (0 : ℝ) < 2 * (‖nL‖ + 1) by linarith)).mp hle
        nlinarith [norm_nonneg nL]
      obtain ⟨_, hz_off, _, hz_w0⟩ := hJump η hη_pos hη_lt₀
      refine ⟨p₀ - η • nL, ?_, hz_off, hz_w0⟩
      rw [Metric.mem_ball, dist_eq_norm, show (p₀ - η • nL) - w = (p₀ - w) - η • nL by abel]
      calc ‖(p₀ - w) - η • nL‖ ≤ ‖p₀ - w‖ + ‖η • nL‖ := norm_sub_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hp₀_norm hη_norm
        _ = ε := by ring
    · intro u q_end hq_ne hSubE hPlusRay
      let a := P[u.val]'u.isLt
      let u_prev : Fin P.length := ⟨(u.val + P.length - 1) % P.length, Nat.mod_lt _ hm_pos⟩
      let u_next : Fin P.length := nxt u
      have hup_nxt : (u_prev.val + 1) % P.length = u.val := by
        dsimp only [u_prev]
        rw [Nat.mod_add_mod]
        have h1 : u.val + P.length - 1 + 1 = u.val + P.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
      have hPrevUnique : ∀ i : Fin P.length, (i.val + 1) % P.length = u.val → i = u_prev := by
        intro i hi
        apply Fin.ext
        dsimp only [u_prev]
        rcases Nat.lt_or_eq_of_le (show i.val + 1 ≤ P.length by omega) with hlt | heq
        · rw [Nat.mod_eq_of_lt hlt] at hi
          have h1 : u.val + P.length - 1 = i.val + P.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · rw [heq, Nat.mod_self] at hi
          have h1 : u.val + P.length - 1 = P.length - 1 := by omega
          rw [h1, Nat.mod_eq_of_lt (by omega)]
          omega
      let F_noninc : Set (ℝ × ℝ) :=
        ⋃ i : Fin P.length, if i = u ∨ i = u_prev then ∅ else E i
      have hClosedF : IsClosed F_noninc := by
        refine isClosed_iUnion_of_finite fun i => ?_
        split_ifs
        · exact isClosed_empty
        · exact hClosedSeg _ _
      have ha_not_F : a ∉ F_noninc := by
        intro hMem
        simp only [F_noninc, Set.mem_iUnion] at hMem
        rcases hMem with ⟨i, hiMem⟩
        split_ifs at hiMem with hcond
        · exact hiMem
        · push Not at hcond
          rcases hVertInc u i hiMem with hui | huin
          · exact hcond.1 (Fin.ext hui).symm
          · exact hcond.2 (hPrevUnique i huin.symm)
      obtain ⟨ρ_u, hρu_pos, hBallF⟩ := Metric.isOpen_iff.mp hClosedF.isOpen_compl a ha_not_F
      have hPrevNe : P[u_prev.val]'u_prev.isLt ≠ a := by
        have h1 := hSimp.2.1 u_prev
        rwa [hGetEq _ u.isLt hup_nxt] at h1
      have hNextNe : P[u_next.val]'u_next.isLt ≠ a := Ne.symm (hSimp.2.1 u)
      let ρ_u' : ℝ :=
        min ρ_u (min ‖P[u_prev.val]'u_prev.isLt - a‖ ‖P[u_next.val]'u_next.isLt - a‖)
      have hρu'_pos : 0 < ρ_u' :=
        lt_min hρu_pos (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hPrevNe))
          (norm_pos_iff.mpr (sub_ne_zero.mpr hNextNe)))
      have hqe_denom : 0 < ‖q_end - a‖ + 1 := by linarith [norm_nonneg (q_end - a)]
      let s₁ : ℝ := min (1 / 2) (ρ_u' / (2 * (‖q_end - a‖ + 1)))
      have hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_min (by norm_num) (div_pos hρu'_pos (by linarith)),
         lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
      let q₁ : ℝ × ℝ := (1 - s₁) • a + s₁ • q_end
      have hq₁_open : q₁ ∈ openSegment ℝ a q_end :=
        ⟨1 - s₁, s₁, by linarith [hs₁.2], hs₁.1, by ring, rfl⟩
      have hq₁_diff : q₁ - a = s₁ • (q_end - a) := by
        dsimp only [q₁]
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
      have hq₁_norm_lt : ‖q₁ - a‖ < ρ_u' := by
        rw [hq₁_diff, norm_smul, Real.norm_of_nonneg (le_of_lt hs₁.1)]
        have hle : s₁ ≤ ρ_u' / (2 * (‖q_end - a‖ + 1)) := min_le_right _ _
        have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt hqe_denom)
        have h2 : ρ_u' / (2 * (‖q_end - a‖ + 1)) * (‖q_end - a‖ + 1) = ρ_u' / 2 := by
          field_simp [ne_of_gt hqe_denom]
        nlinarith [norm_nonneg (q_end - a), hs₁.1, hρu'_pos]
      have hq₁_ne_a : q₁ ≠ a := (hOpenNe (Ne.symm hq_ne) hq₁_open).1
      have hq₁_ne_prev : q₁ ≠ P[u_prev.val]'u_prev.isLt := by
        intro hEq
        rw [hEq] at hq₁_norm_lt
        have hle : ρ_u' ≤ ‖P[u_prev.val]'u_prev.isLt - a‖ :=
          le_trans (min_le_right _ _) (le_trans (min_le_left _ _) le_rfl)
        linarith
      have hq₁_ne_next : q₁ ≠ P[u_next.val]'u_next.isLt := by
        intro hEq
        rw [hEq] at hq₁_norm_lt
        have hle : ρ_u' ≤ ‖P[u_next.val]'u_next.isLt - a‖ :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
      have hq₁_memE : q₁ ∈ polyEdgeSet2D P := hSubE hq₁_open
      unfold polyEdgeSet2D at hq₁_memE
      rw [Set.mem_iUnion] at hq₁_memE
      rcases hq₁_memE with ⟨i, hq₁_Ei⟩
      have hq₁_ball : q₁ ∈ Metric.ball a ρ_u := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_lt_of_le hq₁_norm_lt (min_le_left _ _)
      have hq₁_notF : q₁ ∉ F_noninc := hBallF hq₁_ball
      have hi_cases : i = u ∨ i = u_prev := by
        by_contra hNot
        apply hq₁_notF
        simp only [F_noninc, Set.mem_iUnion]
        refine ⟨i, ?_⟩
        simp only [hNot, ↓reduceIte]
        exact hq₁_Ei
      rcases hi_cases with rfl | rfl
      · obtain ⟨t₁, ht₁, ht₁_eq⟩ := hSegMemOpen hq₁_Ei hq₁_ne_a hq₁_ne_next
        refine ⟨t₁ / s₁, div_pos ht₁.1 hs₁.1, ?_⟩
        have hRel : s₁ • (q_end - a) = t₁ • (P[u_next.val]'u_next.isLt - a) := by
          rw [← hq₁_diff, ← ht₁_eq]
          dsimp only [a, u_next, nxt]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
        have hs₁_ne : s₁ ≠ 0 := ne_of_gt hs₁.1
        ext
        · have h1 := congrArg Prod.fst hRel
          simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul] at h1 ⊢
          calc q_end.1 - a.1 = (s₁ * (q_end.1 - a.1)) / s₁ := by field_simp [hs₁_ne]
            _ = (t₁ * ((P[u_next.val]'u_next.isLt).1 - a.1)) / s₁ := by rw [h1]
            _ = t₁ / s₁ * ((P[u_next.val]'u_next.isLt).1 - a.1) := by ring
        · have h2 := congrArg Prod.snd hRel
          simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul] at h2 ⊢
          calc q_end.2 - a.2 = (s₁ * (q_end.2 - a.2)) / s₁ := by field_simp [hs₁_ne]
            _ = (t₁ * ((P[u_next.val]'u_next.isLt).2 - a.2)) / s₁ := by rw [h2]
            _ = t₁ / s₁ * ((P[u_next.val]'u_next.isLt).2 - a.2) := by ring
      · exfalso
        change q₁ ∈ E u_prev at hq₁_Ei
        have hEup : E u_prev = segment ℝ (P[u_prev.val]'u_prev.isLt) a := by
          dsimp only [E, nxt, a]
          rw [hGetEq _ u.isLt hup_nxt]
        rw [hEup] at hq₁_Ei
        obtain ⟨t₁, ht₁, ht₁_eq⟩ := hSegMemOpen hq₁_Ei hq₁_ne_prev hq₁_ne_a
        let μ : ℝ := (1 - t₁) / s₁
        have hμ_pos : 0 < μ := div_pos (by linarith [ht₁.2]) hs₁.1
        have hRel : s₁ • (q_end - a) = -(1 - t₁) • (a - P[u_prev.val]'u_prev.isLt) := by
          rw [← hq₁_diff, ← ht₁_eq]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
        have hs₁_ne : s₁ ≠ 0 := ne_of_gt hs₁.1
        have hVecEq : q_end - a = (-μ) • (a - P[u_prev.val]'u_prev.isLt) := by
          dsimp only [μ]
          ext
          · have h1 := congrArg Prod.fst hRel
            simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul] at h1 ⊢
            calc q_end.1 - a.1 = (s₁ * (q_end.1 - a.1)) / s₁ := by field_simp [hs₁_ne]
              _ = (-(1 - t₁) * (a.1 - (P[u_prev.val]'u_prev.isLt).1)) / s₁ := by rw [h1]
              _ = -((1 - t₁) / s₁) * (a.1 - (P[u_prev.val]'u_prev.isLt).1) := by ring
          · have h2 := congrArg Prod.snd hRel
            simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul] at h2 ⊢
            calc q_end.2 - a.2 = (s₁ * (q_end.2 - a.2)) / s₁ := by field_simp [hs₁_ne]
              _ = (-(1 - t₁) * (a.2 - (P[u_prev.val]'u_prev.isLt).2)) / s₁ := by rw [h2]
              _ = -((1 - t₁) / s₁) * (a.2 - (P[u_prev.val]'u_prev.isLt).2) := by ring
        obtain ⟨η₀, hη₀_pos, hJumpPrev⟩ := hOpenJump u_prev t₁ ht₁
        obtain ⟨η, hη_pos, hη_lt, hw1⟩ := hPlusRay s₁ hs₁ (η₀ / μ) (div_pos hη₀_pos hμ_pos)
        have hδ_pos : 0 < μ * η := mul_pos hμ_pos hη_pos
        have hδ_lt : μ * η < η₀ := by
          have h1 := (lt_div_iff₀ hμ_pos).mp hη_lt
          linarith
        obtain ⟨_, _, _, hw0⟩ := hJumpPrev (μ * η) hδ_pos hδ_lt
        have hPtEq :
            ((1 - s₁) • a + s₁ • q_end) + η • (-(q_end.2 - a.2), q_end.1 - a.1) =
            ((1 - t₁) • (P[u_prev.val]'u_prev.isLt) + t₁ • (P[(nxt u_prev).val]'(nxt u_prev).isLt)) -
              (μ * η) • (-((P[(nxt u_prev).val]'(nxt u_prev).isLt).2 - (P[u_prev.val]'u_prev.isLt).2),
                         (P[(nxt u_prev).val]'(nxt u_prev).isLt).1 - (P[u_prev.val]'u_prev.isLt).1) := by
          have hNxtEq : P[(nxt u_prev).val]'(nxt u_prev).isLt = a :=
            hGetEq (nxt u_prev).isLt u.isLt hup_nxt
          rw [hNxtEq, show (1 - s₁) • a + s₁ • q_end = q₁ from rfl, ht₁_eq]
          have hc1 := congrArg Prod.fst hVecEq
          have hc2 := congrArg Prod.snd hVecEq
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hc1 hc2
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          · rw [hc2]; ring
          · rw [hc1]; ring
        rw [hPtEq] at hw1
        omega

  have conforming_ear_mesh_local_edge_laws :
      ∀ (P : List (ℝ × ℝ))
        (ear_idx : List (Fin P.length × Fin P.length × Fin P.length)),
        IsConforming2DTriList (ear_idx.map (eval2DTri P)) →
        let dirEdges := ear_idx.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
        let D₀ : Set (ℝ × ℝ) := ⋃ τ ∈ ear_idx, triHull2D (eval2DTri P τ)
        dirEdges.Nodup ∧
        (∀ e ∈ dirEdges, e.1 ≠ e.2 ∧ P[e.1.val]'e.1.isLt ≠ P[e.2.val]'e.2.isLt) ∧
        (∀ τ ∈ ear_idx, IsOpen (triInt2D (eval2DTri P τ))) ∧
        (∀ e ∈ dirEdges,
          let a := P[e.1.val]'e.1.isLt
          let b := P[e.2.val]'e.2.isLt
          let nL := (-(b.2 - a.2), b.1 - a.1)
          ∃ τ ∈ ear_idx, ∀ q ∈ openSegment ℝ a b, ∃ r : ℝ, 0 < r ∧
            ∀ η : ℝ, 0 < η → η < r → q + η • nL ∈ triInt2D (eval2DTri P τ)) ∧
        (∀ e ∈ dirEdges, (e.2, e.1) ∈ dirEdges →
          ∀ z ∈ openSegment ℝ (P[e.1.val]'e.1.isLt) (P[e.2.val]'e.2.isLt),
            ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ D₀) ∧
        (∀ e ∈ dirEdges,
          let a := P[e.1.val]'e.1.isLt
          let b := P[e.2.val]'e.2.isLt
          let nL := (-(b.2 - a.2), b.1 - a.1)
          ∀ q ∈ openSegment ℝ a b,
            (∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ η < ρ ∧ q - η • nL ∈ D₀) →
            ∃ e' ∈ dirEdges,
              P[e'.1.val]'e'.1.isLt = b ∧ P[e'.2.val]'e'.2.isLt = a) ∧
        (∀ e ∈ dirEdges, ∀ τ' ∈ ear_idx, ∀ w : Fin P.length,
          (w = τ'.1 ∨ w = τ'.2.1 ∨ w = τ'.2.2) →
          P[w.val]'w.isLt ∉ openSegment ℝ (P[e.1.val]'e.1.isLt) (P[e.2.val]'e.2.isLt)) ∧
        (∀ e₁ ∈ dirEdges, ∀ e₂ ∈ dirEdges,
          ¬ (P[e₂.1.val]'e₂.1.isLt ∈ ({P[e₁.1.val]'e₁.1.isLt, P[e₁.2.val]'e₁.2.isLt} : Set (ℝ × ℝ)) ∧
             P[e₂.2.val]'e₂.2.isLt ∈ ({P[e₁.1.val]'e₁.1.isLt, P[e₁.2.val]'e₁.2.isLt} : Set (ℝ × ℝ))) →
          Disjoint (openSegment ℝ (P[e₁.1.val]'e₁.1.isLt) (P[e₁.2.val]'e₁.2.isLt))
                   (openSegment ℝ (P[e₂.1.val]'e₂.1.isLt) (P[e₂.2.val]'e₂.2.isLt))) ∧
        (∀ (u v₁ v₂ : Fin P.length),
          (u, v₁) ∈ dirEdges → (u, v₂) ∈ dirEdges →
          ∀ (w_pos : ℝ × ℝ) (lam₁ lam₂ : ℝ),
            0 < lam₁ → 0 < lam₂ →
            P[v₁.val]'v₁.isLt - P[u.val]'u.isLt = lam₁ • w_pos →
            P[v₂.val]'v₂.isLt - P[u.val]'u.isLt = lam₂ • w_pos →
            v₁ = v₂) := by
    classical
    intro P ear_idx hConf dirEdges D₀
    let bary2 : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
      fun a b c x => det2D (x - a) (c - a) / det2D (b - a) (c - a)
    let bary3 : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
      fun a b c x => det2D (b - a) (x - a) / det2D (b - a) (c - a)
    let bary1 : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
      fun a b c x => 1 - bary2 a b c x - bary3 a b c x
    have hBaryRecons : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) → ∀ x : ℝ × ℝ,
        bary1 a b c x • a + bary2 a b c x • b + bary3 a b c x • c = x := by
      intro a b c hΔ x
      let Δ := det2D (b - a) (c - a)
      have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
      have hΔ_eq : Δ = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := rfl
      change (1 - det2D (x - a) (c - a) / Δ - det2D (b - a) (x - a) / Δ) • a +
        (det2D (x - a) (c - a) / Δ) • b + (det2D (b - a) (x - a) / Δ) • c = x
      ext <;> simp only [det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
        field_simp [hΔ_ne] <;> rw [hΔ_eq] <;> ring
    have hBaryUnique : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) →
        ∀ {α₁ α₂ α₃ : ℝ} {x : ℝ × ℝ}, α₁ + α₂ + α₃ = 1 →
          α₁ • a + α₂ • b + α₃ • c = x →
          bary1 a b c x = α₁ ∧ bary2 a b c x = α₂ ∧ bary3 a b c x = α₃ := by
      intro a b c hΔ α₁ α₂ α₃ x hsum hx
      let Δ := det2D (b - a) (c - a)
      have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
      have hα₁ : α₁ = 1 - α₂ - α₃ := by linarith
      have hb2 : bary2 a b c x = α₂ := by
        change det2D (x - a) (c - a) / Δ = α₂
        have hnum : det2D (x - a) (c - a) = α₂ * Δ := by
          rw [← hx, hα₁]
          dsimp only [Δ, det2D]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hnum, mul_div_cancel_right₀ α₂ hΔ_ne]
      have hb3 : bary3 a b c x = α₃ := by
        change det2D (b - a) (x - a) / Δ = α₃
        have hnum : det2D (b - a) (x - a) = α₃ * Δ := by
          rw [← hx, hα₁]
          dsimp only [Δ, det2D]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hnum, mul_div_cancel_right₀ α₃ hΔ_ne]
      refine ⟨?_, hb2, hb3⟩
      dsimp only [bary1]
      rw [hb2, hb3, hα₁]
    have hBaryAff : ∀ (a b c x y : ℝ × ℝ) {α β : ℝ}, α + β = 1 →
        bary1 a b c (α • x + β • y) = α * bary1 a b c x + β * bary1 a b c y ∧
        bary2 a b c (α • x + β • y) = α * bary2 a b c x + β * bary2 a b c y ∧
        bary3 a b c (α • x + β • y) = α * bary3 a b c x + β * bary3 a b c y := by
      intro a b c x y α β hαβ
      have hα : α = 1 - β := by linarith
      rw [hα]
      let invΔ := (det2D (b - a) (c - a))⁻¹
      change (1 - det2D (((1 - β) • x + β • y) - a) (c - a) * invΔ -
                det2D (b - a) (((1 - β) • x + β • y) - a) * invΔ =
              (1 - β) * (1 - det2D (x - a) (c - a) * invΔ - det2D (b - a) (x - a) * invΔ) +
              β * (1 - det2D (y - a) (c - a) * invΔ - det2D (b - a) (y - a) * invΔ)) ∧
             (det2D (((1 - β) • x + β • y) - a) (c - a) * invΔ =
              (1 - β) * (det2D (x - a) (c - a) * invΔ) + β * (det2D (y - a) (c - a) * invΔ)) ∧
             (det2D (b - a) (((1 - β) • x + β • y) - a) * invΔ =
              (1 - β) * (det2D (b - a) (x - a) * invΔ) + β * (det2D (b - a) (y - a) * invΔ))
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    have hBaryVerts : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) →
        (bary1 a b c a = 1 ∧ bary2 a b c a = 0 ∧ bary3 a b c a = 0) ∧
        (bary1 a b c b = 0 ∧ bary2 a b c b = 1 ∧ bary3 a b c b = 0) ∧
        (bary1 a b c c = 0 ∧ bary2 a b c c = 0 ∧ bary3 a b c c = 1) := by
      intro a b c hΔ
      exact ⟨hBaryUnique hΔ (by ring) (by simp),
             hBaryUnique hΔ (by ring) (by simp),
             hBaryUnique hΔ (by ring) (by simp)⟩
    have hHullChar : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) → ∀ x : ℝ × ℝ,
        x ∈ triHull2D (a, b, c) ↔
          0 ≤ bary1 a b c x ∧ 0 ≤ bary2 a b c x ∧ 0 ≤ bary3 a b c x := by
      intro a b c hΔ x
      obtain ⟨hVa, hVb, hVc⟩ := hBaryVerts hΔ
      constructor
      · intro hx
        have hSub : ({a, b, c} : Set (ℝ × ℝ)) ⊆
            {y | 0 ≤ bary1 a b c y ∧ 0 ≤ bary2 a b c y ∧ 0 ≤ bary3 a b c y} := by
          rintro y (rfl | rfl | rfl)
          · exact ⟨by linarith [hVa.1], by linarith [hVa.2.1], by linarith [hVa.2.2]⟩
          · exact ⟨by linarith [hVb.1], by linarith [hVb.2.1], by linarith [hVb.2.2]⟩
          · exact ⟨by linarith [hVc.1], by linarith [hVc.2.1], by linarith [hVc.2.2]⟩
        have hConv : Convex ℝ {y | 0 ≤ bary1 a b c y ∧ 0 ≤ bary2 a b c y ∧ 0 ≤ bary3 a b c y} := by
          intro u hu v hv α β hα hβ hαβ
          obtain ⟨hA1, hA2, hA3⟩ := hBaryAff a b c u v hαβ
          exact ⟨by rw [hA1]; exact add_nonneg (mul_nonneg hα hu.1) (mul_nonneg hβ hv.1),
                 by rw [hA2]; exact add_nonneg (mul_nonneg hα hu.2.1) (mul_nonneg hβ hv.2.1),
                 by rw [hA3]; exact add_nonneg (mul_nonneg hα hu.2.2) (mul_nonneg hβ hv.2.2)⟩
        exact convexHull_min hSub hConv hx
      · rintro ⟨h1, h2, h3⟩
        have hRec := hBaryRecons hΔ x
        have ha_mem : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hb_mem : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hc_mem : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hConv : Convex ℝ (triHull2D (a, b, c)) := convex_convexHull ℝ _
        let s23 := bary2 a b c x + bary3 a b c x
        rcases eq_or_lt_of_le (add_nonneg h2 h3) with hs0 | hs_pos
        · have hb2_0 : bary2 a b c x = 0 := by linarith
          have hb3_0 : bary3 a b c x = 0 := by linarith
          have hb1_1 : bary1 a b c x = 1 := by dsimp only [bary1]; linarith
          rw [← hRec, hb1_1, hb2_0, hb3_0]
          simpa using ha_mem
        · let w := (bary2 a b c x / s23) • b + (bary3 a b c x / s23) • c
          have hw_mem : w ∈ triHull2D (a, b, c) :=
            hConv hb_mem hc_mem (div_nonneg h2 (le_of_lt hs_pos)) (div_nonneg h3 (le_of_lt hs_pos))
              (by dsimp only [s23]; field_simp [ne_of_gt hs_pos])
          have hx_eq : bary1 a b c x • a + s23 • w = x := by
            dsimp only [w]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hs_pos),
              mul_div_cancel₀ _ (ne_of_gt hs_pos), ← add_assoc]
            exact hRec
          rw [← hx_eq]
          exact hConv ha_mem hw_mem h1 (le_of_lt hs_pos) (by dsimp only [bary1, s23]; ring)
    have hIntChar : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) → ∀ x : ℝ × ℝ,
        x ∈ triInt2D (a, b, c) ↔
          0 < bary1 a b c x ∧ 0 < bary2 a b c x ∧ 0 < bary3 a b c x := by
      intro a b c hΔ x
      constructor
      · rintro ⟨hxHull, hxNotE⟩
        dsimp only [triEdges2D] at hxNotE
        obtain ⟨h1, h2, h3⟩ := (hHullChar hΔ x).mp hxHull
        have hRec := hBaryRecons hΔ x
        have h1_ne : bary1 a b c x ≠ 0 := by
          intro h0
          apply hxNotE
          left; right
          refine ⟨bary2 a b c x, bary3 a b c x, h2, h3, by dsimp only [bary1] at h0; linarith, ?_⟩
          conv_rhs => rw [← hRec]
          rw [h0, zero_smul, zero_add]
        have h2_ne : bary2 a b c x ≠ 0 := by
          intro h0
          apply hxNotE
          right
          refine ⟨bary3 a b c x, bary1 a b c x, h3, h1, by dsimp only [bary1] at h0 ⊢; linarith, ?_⟩
          conv_rhs => rw [← hRec]
          rw [h0, zero_smul, add_zero, add_comm]
        have h3_ne : bary3 a b c x ≠ 0 := by
          intro h0
          apply hxNotE
          left; left
          refine ⟨bary1 a b c x, bary2 a b c x, h1, h2, by dsimp only [bary1] at h0 ⊢; linarith, ?_⟩
          conv_rhs => rw [← hRec]
          rw [h0, zero_smul, add_zero]
        exact ⟨lt_of_le_of_ne h1 h1_ne.symm, lt_of_le_of_ne h2 h2_ne.symm,
               lt_of_le_of_ne h3 h3_ne.symm⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨(hHullChar hΔ x).mpr ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩, ?_⟩
        dsimp only [triEdges2D]
        rintro ((⟨α, β, _, _, hαβ, rfl⟩ | ⟨α, β, _, _, hαβ, rfl⟩) | ⟨α, β, _, _, hαβ, rfl⟩)
        · have hb3 := (hBaryUnique hΔ (show α + β + 0 = 1 by linarith)
            (show α • a + β • b + 0 • c = α • a + β • b by simp)).2.2
          linarith
        · have hb1 := (hBaryUnique hΔ (show 0 + α + β = 1 by linarith)
            (show 0 • a + α • b + β • c = α • b + β • c by simp)).1
          linarith
        · have hb2 := (hBaryUnique hΔ (show β + 0 + α = 1 by linarith)
            (show β • a + 0 • b + α • c = α • c + β • a by simp [add_comm])).2.1
          linarith
    have hContBary : ∀ a b c : ℝ × ℝ,
        Continuous (bary1 a b c) ∧ Continuous (bary2 a b c) ∧ Continuous (bary3 a b c) := by
      intro a b c
      have hc2 : Continuous (bary2 a b c) := by
        dsimp only [bary2, det2D]
        exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
          ((continuous_snd.sub continuous_const).mul continuous_const)).div_const _
      have hc3 : Continuous (bary3 a b c) := by
        dsimp only [bary3, det2D]
        exact ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
          (continuous_const.mul (continuous_fst.sub continuous_const))).div_const _
      exact ⟨(continuous_const.sub hc2).sub hc3, hc2, hc3⟩
    have hOpenTri : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) →
        IsOpen (triInt2D (a, b, c)) := by
      intro a b c hΔ
      obtain ⟨hc1, hc2, hc3⟩ := hContBary a b c
      have hEq : triInt2D (a, b, c) =
          {x | 0 < bary1 a b c x} ∩ ({x | 0 < bary2 a b c x} ∩ {x | 0 < bary3 a b c x}) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact hIntChar hΔ x
      rw [hEq]
      exact (isOpen_lt continuous_const hc1).inter
        ((isOpen_lt continuous_const hc2).inter (isOpen_lt continuous_const hc3))
    have hClosedHull : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D t) := by
      intro t
      exact (Set.Finite.isCompact_convexHull ℝ (Set.toFinite ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)))).isClosed
    have hSupp : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) →
        ∀ {S : Set (ℝ × ℝ)} {x : ℝ × ℝ}, S ⊆ ({a, b, c} : Set (ℝ × ℝ)) → x ∈ convexHull ℝ S →
          (0 < bary1 a b c x → a ∈ S) ∧
          (0 < bary2 a b c x → b ∈ S) ∧
          (0 < bary3 a b c x → c ∈ S) := by
      intro a b c hΔ S x hS hx
      obtain ⟨hVa, hVb, hVc⟩ := hBaryVerts hΔ
      refine ⟨?_, ?_, ?_⟩
      · intro hpos
        by_contra ha_not
        have hSub0 : S ⊆ {y | bary1 a b c y ≤ 0} := by
          intro y hy
          change bary1 a b c y ≤ 0
          rcases hS hy with hy_eq | hy_eq | hy_eq
          · rw [hy_eq] at hy; exact absurd hy ha_not
          · rw [hy_eq]; linarith [hVb.1]
          · rw [hy_eq]; linarith [hVc.1]
        have hConv0 : Convex ℝ {y | bary1 a b c y ≤ 0} := by
          intro u hu v hv α β hα hβ hαβ
          change bary1 a b c u ≤ 0 at hu
          change bary1 a b c v ≤ 0 at hv
          change bary1 a b c (α • u + β • v) ≤ 0
          rw [(hBaryAff a b c u v hαβ).1]
          nlinarith
        have hle : bary1 a b c x ≤ 0 := convexHull_min hSub0 hConv0 hx
        linarith
      · intro hpos
        by_contra hb_not
        have hSub0 : S ⊆ {y | bary2 a b c y ≤ 0} := by
          intro y hy
          change bary2 a b c y ≤ 0
          rcases hS hy with hy_eq | hy_eq | hy_eq
          · rw [hy_eq]; linarith [hVa.2.1]
          · rw [hy_eq] at hy; exact absurd hy hb_not
          · rw [hy_eq]; linarith [hVc.2.1]
        have hConv0 : Convex ℝ {y | bary2 a b c y ≤ 0} := by
          intro u hu v hv α β hα hβ hαβ
          change bary2 a b c u ≤ 0 at hu
          change bary2 a b c v ≤ 0 at hv
          change bary2 a b c (α • u + β • v) ≤ 0
          rw [(hBaryAff a b c u v hαβ).2.1]
          nlinarith
        have hle : bary2 a b c x ≤ 0 := convexHull_min hSub0 hConv0 hx
        linarith
      · intro hpos
        by_contra hc_not
        have hSub0 : S ⊆ {y | bary3 a b c y ≤ 0} := by
          intro y hy
          change bary3 a b c y ≤ 0
          rcases hS hy with hy_eq | hy_eq | hy_eq
          · rw [hy_eq]; linarith [hVa.2.2]
          · rw [hy_eq]; linarith [hVb.2.2]
          · rw [hy_eq] at hy; exact absurd hy hc_not
        have hConv0 : Convex ℝ {y | bary3 a b c y ≤ 0} := by
          intro u hu v hv α β hα hβ hαβ
          change bary3 a b c u ≤ 0 at hu
          change bary3 a b c v ≤ 0 at hv
          change bary3 a b c (α • u + β • v) ≤ 0
          rw [(hBaryAff a b c u v hαβ).2.2]
          nlinarith
        have hle : bary3 a b c x ≤ 0 := convexHull_min hSub0 hConv0 hx
        linarith
    have hRotTri : ∀ a b c : ℝ × ℝ,
        det2D (c - b) (a - b) = det2D (b - a) (c - a) ∧
        ({b, c, a} : Set (ℝ × ℝ)) = {a, b, c} ∧
        triHull2D (b, c, a) = triHull2D (a, b, c) ∧
        triInt2D (b, c, a) = triInt2D (a, b, c) := by
      intro a b c
      have hDet : det2D (c - b) (a - b) = det2D (b - a) (c - a) := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      have hSet : ({b, c, a} : Set (ℝ × ℝ)) = {a, b, c} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hHull : triHull2D (b, c, a) = triHull2D (a, b, c) := by
        dsimp only [triHull2D]; rw [hSet]
      have hEdges : triEdges2D (b, c, a) = triEdges2D (a, b, c) := by
        ext z; simp only [triEdges2D, Set.mem_union]; tauto
      exact ⟨hDet, hSet, hHull, by dsimp only [triInt2D]; rw [hHull, hEdges]⟩
    have hTriDet : ∀ k : Fin ear_idx.length,
        let t := eval2DTri P (ear_idx[k.val]'k.isLt)
        0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
      intro k
      exact hConf.2.1 _ (List.mem_map_of_mem (List.getElem_mem k.isLt))
    have hDetDist : ∀ {a b c : ℝ × ℝ}, 0 < det2D (b - a) (c - a) →
        a ≠ b ∧ b ≠ c ∧ c ≠ a := by
      intro a b c hΔ
      refine ⟨?_, ?_, ?_⟩
      · intro hEq; rw [hEq] at hΔ; simp [det2D] at hΔ
      · intro hEq; rw [hEq] at hΔ
        have h0 : det2D (c - a) (c - a) = 0 := by simp [det2D]; ring
        linarith
      · intro hEq; rw [hEq] at hΔ; simp [det2D] at hΔ
    have hIndexEdgeShift : ∀ (k : Fin ear_idx.length) (e : Fin P.length × Fin P.length),
        let τ := ear_idx[k.val]'k.isLt
        e ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] →
        let t := eval2DTri P τ
        let a := P[e.1.val]'e.1.isLt
        let b := P[e.2.val]'e.2.isLt
        ∃ c : ℝ × ℝ,
          0 < det2D (b - a) (c - a) ∧
          ({a, b, c} : Set (ℝ × ℝ)) = {t.1, t.2.1, t.2.2} ∧
          triHull2D (a, b, c) = triHull2D t ∧
          triInt2D (a, b, c) = triInt2D t := by
      intro k e τ hMem t a b
      have hΔ₀ := hTriDet k
      dsimp only [t, eval2DTri] at hΔ₀ ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with h1 | h2 | h3
      · cases h1
        exact ⟨P[τ.2.2.val]'τ.2.2.isLt, hΔ₀, rfl, rfl, rfl⟩
      · cases h2
        obtain ⟨hd1, hs1, hh1, hi1⟩ := hRotTri (P[τ.1.val]'τ.1.isLt)
          (P[τ.2.1.val]'τ.2.1.isLt) (P[τ.2.2.val]'τ.2.2.isLt)
        exact ⟨P[τ.1.val]'τ.1.isLt, by linarith, hs1, hh1, hi1⟩
      · cases h3
        obtain ⟨hd1, hs1, hh1, hi1⟩ := hRotTri (P[τ.1.val]'τ.1.isLt)
          (P[τ.2.1.val]'τ.2.1.isLt) (P[τ.2.2.val]'τ.2.2.isLt)
        obtain ⟨hd2, hs2, hh2, hi2⟩ := hRotTri (P[τ.2.1.val]'τ.2.1.isLt)
          (P[τ.2.2.val]'τ.2.2.isLt) (P[τ.1.val]'τ.1.isLt)
        exact ⟨P[τ.2.1.val]'τ.2.1.isLt, by linarith, hs2.trans hs1, hh2.trans hh1, hi2.trans hi1⟩
    have hDirMemIdx : ∀ e ∈ dirEdges, ∃ k : Fin ear_idx.length,
        let τ := ear_idx[k.val]'k.isLt
        e ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] := by
      intro e he
      dsimp only [dirEdges] at he
      rw [List.mem_flatMap] at he
      rcases he with ⟨τ, hτ, hMem⟩
      rcases List.mem_iff_getElem.mp hτ with ⟨k, hk, hEq⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      dsimp only
      rwa [hEq]
    have hOneSidedBall : ∀ (a b c : ℝ × ℝ), 0 < det2D (b - a) (c - a) →
        ∀ q ∈ openSegment ℝ a b, ∃ ρ_q : ℝ, 0 < ρ_q ∧
          ∀ z ∈ Metric.ball q ρ_q,
            0 < bary1 a b c z ∧ 0 < bary2 a b c z ∧
            (0 < det2D (b - a) (z - a) → z ∈ triInt2D (a, b, c)) ∧
            (0 ≤ det2D (b - a) (z - a) → z ∈ triHull2D (a, b, c)) := by
      intro a b c hΔ q hq
      rcases hq with ⟨α, β, hα, hβ, hαβ, rfl⟩
      obtain ⟨hb1_q, hb2_q, _⟩ := hBaryUnique hΔ (show α + β + 0 = 1 by linarith)
        (show α • a + β • b + 0 • c = α • a + β • b by simp)
      obtain ⟨hc1, hc2, _⟩ := hContBary a b c
      let U := {z : ℝ × ℝ | 0 < bary1 a b c z} ∩ {z : ℝ × ℝ | 0 < bary2 a b c z}
      have hOpenU : IsOpen U := (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)
      have hqU : α • a + β • b ∈ U :=
        ⟨show 0 < bary1 a b c (α • a + β • b) by linarith,
         show 0 < bary2 a b c (α • a + β • b) by linarith⟩
      obtain ⟨ρ_q, hρ_pos, hSubU⟩ := Metric.isOpen_iff.mp hOpenU _ hqU
      refine ⟨ρ_q, hρ_pos, ?_⟩
      intro z hz
      obtain ⟨hz1, hz2⟩ := hSubU hz
      refine ⟨hz1, hz2, ?_, ?_⟩
      · intro hDetPos
        exact (hIntChar hΔ z).mpr ⟨hz1, hz2, div_pos hDetPos hΔ⟩
      · intro hDetNonneg
        exact (hHullChar hΔ z).mpr ⟨le_of_lt hz1, le_of_lt hz2, div_nonneg hDetNonneg (le_of_lt hΔ)⟩
    have hIndexPosShift : ∀ (k : Fin ear_idx.length) (e : Fin P.length × Fin P.length),
        let τ := ear_idx[k.val]'k.isLt
        e ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] →
        let a := P[e.1.val]'e.1.isLt
        let b := P[e.2.val]'e.2.isLt
        let nL := (-(b.2 - a.2), b.1 - a.1)
        ∀ q ∈ openSegment ℝ a b, ∃ r : ℝ, 0 < r ∧
          ∀ η : ℝ, 0 < η → η < r → q + η • nL ∈ triInt2D (eval2DTri P τ) := by
      intro k e τ hMem a b nL q hq
      obtain ⟨c, hΔ, _, _, hIntEq⟩ := hIndexEdgeShift k e hMem
      have hab : a ≠ b := (hDetDist hΔ).1
      have hSqPos : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
        by_contra hle
        have h1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
        have h2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
        exact hab (Prod.ext (by linarith) (by linarith))
      obtain ⟨ρ_q, hρ_pos, hBall⟩ := hOneSidedBall a b c hΔ q hq
      have hnL_denom : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
      refine ⟨ρ_q / (‖nL‖ + 1), div_pos hρ_pos hnL_denom, ?_⟩
      intro η hη_pos hη_lt
      have hz_ball : q + η • nL ∈ Metric.ball q ρ_q := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
        have h1 := (lt_div_iff₀ hnL_denom).mp hη_lt
        nlinarith [norm_nonneg nL]
      rcases hq with ⟨α, β, _, _, hαβ, hqEq⟩
      have hDetPos : 0 < det2D (b - a) ((q + η • nL) - a) := by
        have hEq : det2D (b - a) ((q + η • nL) - a) = η * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
          rw [← hqEq]
          have hα' : α = 1 - β := by linarith
          rw [hα']
          simp only [nL, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hEq]
        exact mul_pos hη_pos hSqPos
      rw [← hIntEq]
      exact (hBall _ hz_ball).2.2.1 hDetPos
    have hPairDisjIdx : ∀ k₁ k₂ : Fin ear_idx.length, k₁ ≠ k₂ →
        Disjoint (triInt2D (eval2DTri P (ear_idx[k₁.val]'k₁.isLt)))
                 (triInt2D (eval2DTri P (ear_idx[k₂.val]'k₂.isLt))) := by
      intro k₁ k₂ hne
      have hPair : List.Pairwise
          (fun τ₁ τ₂ => Disjoint (triInt2D (eval2DTri P τ₁)) (triInt2D (eval2DTri P τ₂)))
          ear_idx :=
        (List.pairwise_map (R := fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂))).mp hConf.2.2.1
      rw [List.pairwise_iff_getElem] at hPair
      have hval_ne : k₁.val ≠ k₂.val := fun hv => hne (Fin.ext hv)
      rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact hPair k₁.val k₂.val k₁.isLt k₂.isLt hlt
      · exact (hPair k₂.val k₁.val k₂.isLt k₁.isLt hgt).symm
    have hTriDistinctIdx : ∀ k : Fin ear_idx.length,
        let τ := ear_idx[k.val]'k.isLt
        τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := by
      intro k τ
      obtain ⟨h12, h23, h31⟩ := hDetDist (hTriDet k)
      exact ⟨fun h => h12 (congrArg (fun idx : Fin P.length => P[idx.val]'idx.isLt) h),
             fun h => h23 (congrArg (fun idx : Fin P.length => P[idx.val]'idx.isLt) h),
             fun h => h31 (congrArg (fun idx : Fin P.length => P[idx.val]'idx.isLt) h)⟩
    have hSameRayIdx : ∀ (k₁ k₂ : Fin ear_idx.length) (u v₁ v₂ : Fin P.length),
        let τ₁ := ear_idx[k₁.val]'k₁.isLt
        let τ₂ := ear_idx[k₂.val]'k₂.isLt
        (u, v₁) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] →
        (u, v₂) ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] →
        ∀ (w_pos : ℝ × ℝ) (lam₁ lam₂ : ℝ),
          0 < lam₁ → 0 < lam₂ →
          P[v₁.val]'v₁.isLt - P[u.val]'u.isLt = lam₁ • w_pos →
          P[v₂.val]'v₂.isLt - P[u.val]'u.isLt = lam₂ • w_pos →
          k₁ = k₂ ∧ v₁ = v₂ := by
      intro k₁ k₂ u v₁ v₂ τ₁ τ₂ hm₁ hm₂ w_pos lam₁ lam₂ hlam₁ hlam₂ hvec₁ hvec₂
      let pu := P[u.val]'u.isLt
      let s_star : ℝ := (min lam₁ lam₂) / 2
      have hs_pos : 0 < s_star := div_pos (lt_min hlam₁ hlam₂) (by norm_num)
      let q_star : ℝ × ℝ := pu + s_star • w_pos
      have hq_open₁ : q_star ∈ openSegment ℝ pu (P[v₁.val]'v₁.isLt) := by
        let θ₁ := s_star / lam₁
        have hθ₁_pos : 0 < θ₁ := div_pos hs_pos hlam₁
        have hθ₁_lt : θ₁ < 1 := by
          dsimp only [θ₁, s_star]
          have hle : min lam₁ lam₂ ≤ lam₁ := min_le_left _ _
          exact (div_lt_one hlam₁).mpr (by linarith)
        refine ⟨1 - θ₁, θ₁, by linarith, hθ₁_pos, by ring, ?_⟩
        have hEq : (1 - θ₁) • pu + θ₁ • (P[v₁.val]'v₁.isLt) = pu + θ₁ • (P[v₁.val]'v₁.isLt - pu) := by
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
        rw [hEq, hvec₁, smul_smul, div_mul_cancel₀ _ (ne_of_gt hlam₁)]
      have hq_open₂ : q_star ∈ openSegment ℝ pu (P[v₂.val]'v₂.isLt) := by
        let θ₂ := s_star / lam₂
        have hθ₂_pos : 0 < θ₂ := div_pos hs_pos hlam₂
        have hθ₂_lt : θ₂ < 1 := by
          dsimp only [θ₂, s_star]
          have hle : min lam₁ lam₂ ≤ lam₂ := min_le_right _ _
          exact (div_lt_one hlam₂).mpr (by linarith)
        refine ⟨1 - θ₂, θ₂, by linarith, hθ₂_pos, by ring, ?_⟩
        have hEq : (1 - θ₂) • pu + θ₂ • (P[v₂.val]'v₂.isLt) = pu + θ₂ • (P[v₂.val]'v₂.isLt - pu) := by
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
        rw [hEq, hvec₂, smul_smul, div_mul_cancel₀ _ (ne_of_gt hlam₂)]
      obtain ⟨r₁, hr₁_pos, hShift₁⟩ := hIndexPosShift k₁ (u, v₁) hm₁ q_star hq_open₁
      obtain ⟨r₂, hr₂_pos, hShift₂⟩ := hIndexPosShift k₂ (u, v₂) hm₂ q_star hq_open₂
      let n_plus : ℝ × ℝ := (-w_pos.2, w_pos.1)
      let γ : ℝ := (min (r₁ * lam₁) (r₂ * lam₂)) / 2
      have hγ_pos : 0 < γ := div_pos (lt_min (mul_pos hr₁_pos hlam₁) (mul_pos hr₂_pos hlam₂)) (by norm_num)
      have hη₁_lt : γ / lam₁ < r₁ := by
        rw [div_lt_iff₀ hlam₁]
        have hpos' := hγ_pos
        dsimp only [γ] at hpos' ⊢
        linarith [min_le_left (r₁ * lam₁) (r₂ * lam₂)]
      have hη₂_lt : γ / lam₂ < r₂ := by
        rw [div_lt_iff₀ hlam₂]
        have hpos' := hγ_pos
        dsimp only [γ] at hpos' ⊢
        linarith [min_le_right (r₁ * lam₁) (r₂ * lam₂)]
      have hMem₁ := hShift₁ (γ / lam₁) (div_pos hγ_pos hlam₁) hη₁_lt
      have hMem₂ := hShift₂ (γ / lam₂) (div_pos hγ_pos hlam₂) hη₂_lt
      have hPt₁ : q_star + (γ / lam₁) • (-((P[v₁.val]'v₁.isLt).2 - pu.2), (P[v₁.val]'v₁.isLt).1 - pu.1) =
          q_star + γ • n_plus := by
        have hc1 := congrArg Prod.fst hvec₁
        have hc2 := congrArg Prod.snd hvec₁
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc1 hc2
        have hne1 : lam₁ ≠ 0 := ne_of_gt hlam₁
        ext <;> simp only [n_plus, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · dsimp only [pu]; rw [hc2]; field_simp [hne1]
        · dsimp only [pu]; rw [hc1]; field_simp [hne1]
      have hPt₂ : q_star + (γ / lam₂) • (-((P[v₂.val]'v₂.isLt).2 - pu.2), (P[v₂.val]'v₂.isLt).1 - pu.1) =
          q_star + γ • n_plus := by
        have hc1 := congrArg Prod.fst hvec₂
        have hc2 := congrArg Prod.snd hvec₂
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc1 hc2
        have hne2 : lam₂ ≠ 0 := ne_of_gt hlam₂
        ext <;> simp only [n_plus, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · dsimp only [pu]; rw [hc2]; field_simp [hne2]
        · dsimp only [pu]; rw [hc1]; field_simp [hne2]
      rw [hPt₁] at hMem₁
      rw [hPt₂] at hMem₂
      have hk_eq : k₁ = k₂ := by
        by_contra hkne
        exact Set.disjoint_left.mp (hPairDisjIdx k₁ k₂ hkne) hMem₁ hMem₂
      subst hk_eq
      refine ⟨rfl, ?_⟩
      obtain ⟨hd12, hd23, hd31⟩ := hTriDistinctIdx k₁
      dsimp only [τ₁] at hm₁ hm₂
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm₁ hm₂
      rcases hm₁ with ⟨h1u, h1v⟩ | ⟨h1u, h1v⟩ | ⟨h1u, h1v⟩ <;>
        rcases hm₂ with ⟨h2u, h2v⟩ | ⟨h2u, h2v⟩ | ⟨h2u, h2v⟩
      · exact h1v.trans h2v.symm
      · exfalso; exact hd12 (h1u.symm.trans h2u)
      · exfalso; exact hd31 (h2u.symm.trans h1u)
      · exfalso; exact hd12 (h2u.symm.trans h1u)
      · exact h1v.trans h2v.symm
      · exfalso; exact hd23 (h1u.symm.trans h2u)
      · exfalso; exact hd31 (h1u.symm.trans h2u)
      · exfalso; exact hd23 (h2u.symm.trans h1u)
      · exact h1v.trans h2v.symm
    have hDirNe : ∀ e ∈ dirEdges, e.1 ≠ e.2 ∧ P[e.1.val]'e.1.isLt ≠ P[e.2.val]'e.2.isLt := by
      intro e he
      obtain ⟨k, hkMem⟩ := hDirMemIdx e he
      obtain ⟨c, hΔ, _, _, _⟩ := hIndexEdgeShift k e hkMem
      have hab : P[e.1.val]'e.1.isLt ≠ P[e.2.val]'e.2.isLt := (hDetDist hΔ).1
      exact ⟨fun hEq => hab (by rw [hEq]), hab⟩
    have hDirNodup : dirEdges.Nodup := by
      have hMapFin : (List.finRange ear_idx.length).map (fun k => ear_idx[k.val]'k.isLt) = ear_idx := by
        apply List.ext_getElem
        · simp
        · intro i hi₁ hi₂; simp
      have hDirEq : dirEdges = (List.finRange ear_idx.length).flatMap (fun k =>
          let τ := ear_idx[k.val]'k.isLt
          [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) := by
        dsimp only [dirEdges]
        conv_lhs => rw [← hMapFin]
        rw [List.flatMap_map]
      rw [hDirEq, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro k _
        obtain ⟨hd12, hd23, hd31⟩ := hTriDistinctIdx k
        dsimp only
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, List.nodup_singleton _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
          rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hd12 h1
          · exact hd31 h1.symm
        · simp only [List.mem_singleton, Prod.mk.injEq]
          rintro ⟨h1, _⟩
          exact hd23 h1
      · refine (List.nodup_finRange ear_idx.length).pairwise_of_forall_ne ?_
        intro k₁ _ k₂ _ hne e hm₁ hm₂
        have hk := (hSameRayIdx k₁ k₂ e.1 e.2 e.2 hm₁ hm₂
          (P[e.2.val]'e.2.isLt - P[e.1.val]'e.1.isLt) 1 1 zero_lt_one zero_lt_one
          (by simp) (by simp)).1
        exact hne hk
    refine ⟨hDirNodup, hDirNe, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ hτ
      have hΔ : 0 < det2D ((eval2DTri P τ).2.1 - (eval2DTri P τ).1)
                          ((eval2DTri P τ).2.2 - (eval2DTri P τ).1) :=
        hConf.2.1 _ (List.mem_map_of_mem hτ)
      exact hOpenTri hΔ
    · intro e he a b nL
      obtain ⟨k, hkMem⟩ := hDirMemIdx e he
      exact ⟨ear_idx[k.val]'k.isLt, List.getElem_mem k.isLt, hIndexPosShift k e hkMem⟩
    · intro e he hSwap z hz
      let a := P[e.1.val]'e.1.isLt
      let b := P[e.2.val]'e.2.isLt
      obtain ⟨k₁, hm₁⟩ := hDirMemIdx e he
      obtain ⟨c₁, hΔ₁, _, hHull₁, _⟩ := hIndexEdgeShift k₁ e hm₁
      obtain ⟨k₂, hm₂⟩ := hDirMemIdx (e.2, e.1) hSwap
      obtain ⟨c₂, hΔ₂, _, hHull₂, _⟩ := hIndexEdgeShift k₂ (e.2, e.1) hm₂
      have hz_symm : z ∈ openSegment ℝ b a := by rwa [openSegment_symm]
      obtain ⟨ρ₁, hρ₁_pos, hBall₁⟩ := hOneSidedBall a b c₁ hΔ₁ z hz
      obtain ⟨ρ₂, hρ₂_pos, hBall₂⟩ := hOneSidedBall b a c₂ hΔ₂ z hz_symm
      refine ⟨min ρ₁ ρ₂, lt_min hρ₁_pos hρ₂_pos, ?_⟩
      intro x hx
      have hx₁ : x ∈ Metric.ball z ρ₁ :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))
      have hx₂ : x ∈ Metric.ball z ρ₂ :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _))
      have hDetFlip : det2D (a - b) (x - b) = -det2D (b - a) (x - a) := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rcases le_total 0 (det2D (b - a) (x - a)) with hge | hle
      · have hxH₁ : x ∈ triHull2D (eval2DTri P (ear_idx[k₁.val]'k₁.isLt)) := by
          rw [← hHull₁]; exact (hBall₁ x hx₁).2.2.2 hge
        exact Set.mem_biUnion (List.getElem_mem k₁.isLt) hxH₁
      · have hge₂ : 0 ≤ det2D (a - b) (x - b) := by linarith
        have hxH₂ : x ∈ triHull2D (eval2DTri P (ear_idx[k₂.val]'k₂.isLt)) := by
          rw [← hHull₂]; exact (hBall₂ x hx₂).2.2.2 hge₂
        exact Set.mem_biUnion (List.getElem_mem k₂.isLt) hxH₂
    · intro e he a b nL q hq hPull
      obtain ⟨k₁, hm₁⟩ := hDirMemIdx e he
      obtain ⟨c₁, hΔ₁, hSet₁, hHull₁, _⟩ := hIndexEdgeShift k₁ e hm₁
      have hab : a ≠ b := (hDetDist hΔ₁).1
      have hSqPos : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
        by_contra hle
        have h1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
        have h2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
        exact hab (Prod.ext (by linarith) (by linarith))
      let C_miss : Set (ℝ × ℝ) :=
        ⋃ k : Fin ear_idx.length,
          if q ∈ triHull2D (eval2DTri P (ear_idx[k.val]'k.isLt)) then ∅
          else triHull2D (eval2DTri P (ear_idx[k.val]'k.isLt))
      have hClosedMiss : IsClosed C_miss := by
        refine isClosed_iUnion_of_finite fun k => ?_
        split_ifs
        · exact isClosed_empty
        · exact hClosedHull _
      have hq_not_miss : q ∉ C_miss := by
        intro hMem
        simp only [C_miss, Set.mem_iUnion] at hMem
        rcases hMem with ⟨k, hkMem⟩
        split_ifs at hkMem with hqIn
        · exact hkMem
        · exact hqIn hkMem
      obtain ⟨ρ_miss, hρm_pos, hBallMiss⟩ :=
        Metric.isOpen_iff.mp hClosedMiss.isOpen_compl q hq_not_miss
      have hnL_denom : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
      obtain ⟨η, hη_pos, hη_lt, hz_D0⟩ := hPull (ρ_miss / (‖nL‖ + 1)) (div_pos hρm_pos hnL_denom)
      let z_minus := q - η • nL
      have hz_ball : z_minus ∈ Metric.ball q ρ_miss := by
        dsimp only [z_minus]
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
          norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
        have h1 := (lt_div_iff₀ hnL_denom).mp hη_lt
        nlinarith [norm_nonneg nL]
      have hz_not_miss : z_minus ∉ C_miss := hBallMiss hz_ball
      simp only [D₀, Set.mem_iUnion] at hz_D0
      rcases hz_D0 with ⟨τ₂, hτ₂, hz_H₂⟩
      rcases List.mem_iff_getElem.mp hτ₂ with ⟨idx₂, hidx₂, hτ₂_eq⟩
      let k₂ : Fin ear_idx.length := ⟨idx₂, hidx₂⟩
      have hz_Hk₂ : z_minus ∈ triHull2D (eval2DTri P (ear_idx[k₂.val]'k₂.isLt)) := by
        dsimp only [k₂]; rwa [hτ₂_eq]
      have hq_Hk₂ : q ∈ triHull2D (eval2DTri P (ear_idx[k₂.val]'k₂.isLt)) := by
        by_contra hqNot
        apply hz_not_miss
        simp only [C_miss, Set.mem_iUnion]
        refine ⟨k₂, ?_⟩
        simp only [hqNot, ↓reduceIte]
        exact hz_Hk₂
      have hq_H₂ : q ∈ triHull2D (eval2DTri P τ₂) := by dsimp only [k₂] at hq_Hk₂; rwa [← hτ₂_eq]
      let t₁ := eval2DTri P (ear_idx[k₁.val]'k₁.isLt)
      let t₂ := eval2DTri P τ₂
      have hq_H₁ : q ∈ triHull2D t₁ := by
        rw [← hHull₁]
        rcases hq with ⟨α, β, hα, hβ, hαβ, rfl⟩
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp [a])) (subset_convexHull ℝ _ (by simp [b]))
          ⟨α, β, le_of_lt hα, le_of_lt hβ, hαβ, rfl⟩
      have hInterEq := hConf.2.2.2 t₁ (List.mem_map_of_mem (List.getElem_mem k₁.isLt))
        t₂ (List.mem_map_of_mem hτ₂)
      have hq_inter : q ∈ convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
        rw [← hInterEq]
        exact ⟨hq_H₁, hq_H₂⟩
      have hSubS₁ : (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}) ⊆ {a, b, c₁} := by
        rw [hSet₁]; exact Set.inter_subset_left
      rcases hq with ⟨α, β, hα, hβ, hαβ, hqEq⟩
      obtain ⟨hb1_q, hb2_q, _⟩ := hBaryUnique hΔ₁ (show α + β + 0 = 1 by linarith)
        (show α • a + β • b + 0 • c₁ = q by simp [hqEq])
      have ha_in : a ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set (ℝ × ℝ)) :=
        ((hSupp hΔ₁ hSubS₁ hq_inter).1 (by linarith)).2
      have hb_in : b ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set (ℝ × ℝ)) :=
        ((hSupp hΔ₁ hSubS₁ hq_inter).2.1 (by linarith)).2
      have hDetNeg : det2D (b - a) (z_minus - a) < 0 := by
        have hEq : det2D (b - a) (z_minus - a) = -η * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
          dsimp only [z_minus]
          rw [← hqEq]
          have hα' : α = 1 - β := by linarith
          rw [hα']
          simp only [nL, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hEq]
        nlinarith
      have hΔ₂ : 0 < det2D (t₂.2.1 - t₂.1) (t₂.2.2 - t₂.1) :=
        hConf.2.1 t₂ (List.mem_map_of_mem hτ₂)
      obtain ⟨ht12, ht23, ht31⟩ := hDetDist hΔ₂
      have hNoFwd : ∀ c₂ : ℝ × ℝ, 0 < det2D (b - a) (c₂ - a) →
          triHull2D (a, b, c₂) = triHull2D t₂ → False := by
        intro c₂ hΔc hHullEq
        have hz_in : z_minus ∈ triHull2D (a, b, c₂) := by rwa [hHullEq]
        have hb3_nonneg : 0 ≤ bary3 a b c₂ z_minus := ((hHullChar hΔc z_minus).mp hz_in).2.2
        have hb3_neg : bary3 a b c₂ z_minus < 0 := div_neg_of_neg_of_pos hDetNeg hΔc
        linarith
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_in hb_in
      rcases ha_in with ha1 | ha2 | ha3 <;> rcases hb_in with hb1 | hb2 | hb3
      · exfalso; exact hab (ha1.trans hb1.symm)
      · exfalso
        apply hNoFwd t₂.2.2
        · rw [ha1, hb2]; exact hΔ₂
        · rw [ha1, hb2]
      · refine ⟨(τ₂.2.2, τ₂.1), List.mem_flatMap.mpr ⟨τ₂, hτ₂, by simp⟩, hb3.symm, ha1.symm⟩
      · refine ⟨(τ₂.1, τ₂.2.1), List.mem_flatMap.mpr ⟨τ₂, hτ₂, by simp⟩, hb1.symm, ha2.symm⟩
      · exfalso; exact hab (ha2.trans hb2.symm)
      · exfalso
        obtain ⟨hd1, _, hh1, _⟩ := hRotTri t₂.1 t₂.2.1 t₂.2.2
        apply hNoFwd t₂.1
        · rw [ha2, hb3]; linarith
        · rw [ha2, hb3]; exact hh1
      · exfalso
        obtain ⟨hd1, _, hh1, _⟩ := hRotTri t₂.1 t₂.2.1 t₂.2.2
        obtain ⟨hd2, _, hh2, _⟩ := hRotTri t₂.2.1 t₂.2.2 t₂.1
        apply hNoFwd t₂.2.1
        · rw [ha3, hb1]; linarith
        · rw [ha3, hb1]; exact hh2.trans hh1
      · refine ⟨(τ₂.2.1, τ₂.2.2), List.mem_flatMap.mpr ⟨τ₂, hτ₂, by simp⟩, hb2.symm, ha3.symm⟩
      · exfalso; exact hab (ha3.trans hb3.symm)
    · intro e he τ' hτ' w hw hpw_open
      let a := P[e.1.val]'e.1.isLt
      let b := P[e.2.val]'e.2.isLt
      let pw := P[w.val]'w.isLt
      obtain ⟨k₁, hm₁⟩ := hDirMemIdx e he
      obtain ⟨c₁, hΔ₁, hSet₁, hHull₁, _⟩ := hIndexEdgeShift k₁ e hm₁
      have hab : a ≠ b := (hDetDist hΔ₁).1
      let t₁ := eval2DTri P (ear_idx[k₁.val]'k₁.isLt)
      let t₂ := eval2DTri P τ'
      have hpw_S₂ : pw ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set (ℝ × ℝ)) := by
        dsimp only [pw, t₂, eval2DTri]
        rcases hw with rfl | rfl | rfl <;> simp
      have hpw_H₂ : pw ∈ triHull2D t₂ := subset_convexHull ℝ _ hpw_S₂
      rcases hpw_open with ⟨α, β, hα, hβ, hαβ, hpw_eq⟩
      have hpw_H₁ : pw ∈ triHull2D t₁ := by
        rw [← hHull₁]
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          ⟨α, β, le_of_lt hα, le_of_lt hβ, hαβ, hpw_eq⟩
      have hInterEq := hConf.2.2.2 t₁ (List.mem_map_of_mem (List.getElem_mem k₁.isLt))
        t₂ (List.mem_map_of_mem hτ')
      have hpw_inter : pw ∈ convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
        rw [← hInterEq]; exact ⟨hpw_H₁, hpw_H₂⟩
      have hSubS₁ : (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}) ⊆ {a, b, c₁} := by
        rw [hSet₁]; exact Set.inter_subset_left
      obtain ⟨hb1_pw, hb2_pw, _⟩ := hBaryUnique hΔ₁ (show α + β + 0 = 1 by linarith)
        (show α • a + β • b + 0 • c₁ = pw by dsimp only [a, b, pw]; simp [hpw_eq])
      have ha_S₂ : a ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set (ℝ × ℝ)) :=
        ((hSupp hΔ₁ hSubS₁ hpw_inter).1 (by linarith)).2
      have hb_S₂ : b ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set (ℝ × ℝ)) :=
        ((hSupp hΔ₁ hSubS₁ hpw_inter).2.1 (by linarith)).2
      have hpw_eq' : α • a + β • b = pw := hpw_eq
      have hpw_ne_a : pw ≠ a := by
        intro hEq
        have h1 : β • (b - a) = 0 := by
          have hα' : α = 1 - β := by linarith
          rw [← hpw_eq', hα'] at hEq
          calc β • (b - a) = ((1 - β) • a + β • b) - a := by
                rw [sub_smul, one_smul, smul_sub]; abel
            _ = a - a := by rw [hEq]
            _ = 0 := sub_self a
        rcases smul_eq_zero.mp h1 with hβ0 | hsub0
        · linarith
        · exact hab (sub_eq_zero.mp hsub0).symm
      have hpw_ne_b : pw ≠ b := by
        intro hEq
        have h1 : α • (a - b) = 0 := by
          have hβ' : β = 1 - α := by linarith
          rw [← hpw_eq', hβ'] at hEq
          calc α • (a - b) = (α • a + (1 - α) • b) - b := by
                rw [sub_smul, one_smul, smul_sub]; abel
            _ = b - b := by rw [hEq]
            _ = 0 := sub_self b
        rcases smul_eq_zero.mp h1 with hα0 | hsub0
        · linarith
        · exact hab (sub_eq_zero.mp hsub0)
      have hPigeon : ({t₂.1, t₂.2.1, t₂.2.2} : Set (ℝ × ℝ)) ⊆ {a, b, pw} := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_S₂ hb_S₂ hpw_S₂
        rintro y (rfl | rfl | rfl) <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        · by_contra hNot
          push Not at hNot
          rcases ha_S₂ with h | h | h
          · exact hNot.1 h.symm
          · rcases hb_S₂ with hb | hb | hb
            · exact hNot.2.1 hb.symm
            · exact hab (h.trans hb.symm)
            · rcases hpw_S₂ with hp | hp | hp
              · exact hNot.2.2 hp.symm
              · exact hpw_ne_a (hp.trans h.symm)
              · exact hpw_ne_b (hp.trans hb.symm)
          · rcases hb_S₂ with hb | hb | hb
            · exact hNot.2.1 hb.symm
            · rcases hpw_S₂ with hp | hp | hp
              · exact hNot.2.2 hp.symm
              · exact hpw_ne_b (hp.trans hb.symm)
              · exact hpw_ne_a (hp.trans h.symm)
            · exact hab (h.trans hb.symm)
        · by_contra hNot
          push Not at hNot
          rcases ha_S₂ with h | h | h
          · rcases hb_S₂ with hb | hb | hb
            · exact hab (h.trans hb.symm)
            · exact hNot.2.1 hb.symm
            · rcases hpw_S₂ with hp | hp | hp
              · exact hpw_ne_a (hp.trans h.symm)
              · exact hNot.2.2 hp.symm
              · exact hpw_ne_b (hp.trans hb.symm)
          · exact hNot.1 h.symm
          · rcases hb_S₂ with hb | hb | hb
            · rcases hpw_S₂ with hp | hp | hp
              · exact hpw_ne_b (hp.trans hb.symm)
              · exact hNot.2.2 hp.symm
              · exact hpw_ne_a (hp.trans h.symm)
            · exact hNot.2.1 hb.symm
            · exact hab (h.trans hb.symm)
        · by_contra hNot
          push Not at hNot
          rcases ha_S₂ with h | h | h
          · rcases hb_S₂ with hb | hb | hb
            · exact hab (h.trans hb.symm)
            · rcases hpw_S₂ with hp | hp | hp
              · exact hpw_ne_a (hp.trans h.symm)
              · exact hpw_ne_b (hp.trans hb.symm)
              · exact hNot.2.2 hp.symm
            · exact hNot.2.1 hb.symm
          · rcases hb_S₂ with hb | hb | hb
            · rcases hpw_S₂ with hp | hp | hp
              · exact hpw_ne_b (hp.trans hb.symm)
              · exact hpw_ne_a (hp.trans h.symm)
              · exact hNot.2.2 hp.symm
            · exact hab (h.trans hb.symm)
            · exact hNot.2.1 hb.symm
          · exact hNot.1 h.symm
      have hLine : ∀ y ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set (ℝ × ℝ)), ∃ θ : ℝ, y = a + θ • (b - a) := by
        intro y hy
        rcases hPigeon hy with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · refine ⟨β, ?_⟩
          rw [← hpw_eq']
          have hα' : α = 1 - β := by linarith
          rw [hα']
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
      obtain ⟨θ₁, hθ₁⟩ := hLine t₂.1 (by simp)
      obtain ⟨θ₂, hθ₂⟩ := hLine t₂.2.1 (by simp)
      obtain ⟨θ₃, hθ₃⟩ := hLine t₂.2.2 (by simp)
      have hΔ₂ : 0 < det2D (t₂.2.1 - t₂.1) (t₂.2.2 - t₂.1) :=
        hConf.2.1 t₂ (List.mem_map_of_mem hτ')
      have hDet0 : det2D (t₂.2.1 - t₂.1) (t₂.2.2 - t₂.1) = 0 := by
        rw [hθ₁, hθ₂, hθ₃]
        simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      linarith
    · intro e₁ he₁ e₂ he₂ hNotSame
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      let a₁ := P[e₁.1.val]'e₁.1.isLt
      let b₁ := P[e₁.2.val]'e₁.2.isLt
      let a₂ := P[e₂.1.val]'e₂.1.isLt
      let b₂ := P[e₂.2.val]'e₂.2.isLt
      obtain ⟨k₁, hm₁⟩ := hDirMemIdx e₁ he₁
      obtain ⟨c₁, hΔ₁, hSet₁, hHull₁, _⟩ := hIndexEdgeShift k₁ e₁ hm₁
      obtain ⟨k₂, hm₂⟩ := hDirMemIdx e₂ he₂
      obtain ⟨c₂, hΔ₂, hSet₂, hHull₂, _⟩ := hIndexEdgeShift k₂ e₂ hm₂
      let t₁ := eval2DTri P (ear_idx[k₁.val]'k₁.isLt)
      let t₂ := eval2DTri P (ear_idx[k₂.val]'k₂.isLt)
      rcases hz₁ with ⟨α₁, β₁, hα₁, hβ₁, hαβ₁, hzEq₁⟩
      rcases hz₂ with ⟨α₂, β₂, hα₂, hβ₂, hαβ₂, hzEq₂⟩
      have hz_H₁ : z ∈ triHull2D t₁ := by
        rw [← hHull₁]
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          ⟨α₁, β₁, le_of_lt hα₁, le_of_lt hβ₁, hαβ₁, hzEq₁⟩
      have hz_H₂ : z ∈ triHull2D t₂ := by
        rw [← hHull₂]
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          ⟨α₂, β₂, le_of_lt hα₂, le_of_lt hβ₂, hαβ₂, hzEq₂⟩
      have hInterEq := hConf.2.2.2 t₂ (List.mem_map_of_mem (List.getElem_mem k₂.isLt))
        t₁ (List.mem_map_of_mem (List.getElem_mem k₁.isLt))
      have hz_inter : z ∈ convexHull ℝ (({t₂.1, t₂.2.1, t₂.2.2} : Set (ℝ × ℝ)) ∩ {t₁.1, t₁.2.1, t₁.2.2}) := by
        rw [← hInterEq]; exact ⟨hz_H₂, hz_H₁⟩
      have hSubS₂ : (({t₂.1, t₂.2.1, t₂.2.2} : Set (ℝ × ℝ)) ∩ {t₁.1, t₁.2.1, t₁.2.2}) ⊆ {a₂, b₂, c₂} := by
        rw [hSet₂]; exact Set.inter_subset_left
      obtain ⟨hb1_z2, hb2_z2, _⟩ := hBaryUnique hΔ₂ (show α₂ + β₂ + 0 = 1 by linarith)
        (show α₂ • a₂ + β₂ • b₂ + 0 • c₂ = z by dsimp only [a₂, b₂]; simp [hzEq₂])
      have ha₂_S₁ : a₂ ∈ ({a₁, b₁, c₁} : Set (ℝ × ℝ)) := by
        rw [hSet₁]; exact ((hSupp hΔ₂ hSubS₂ hz_inter).1 (by linarith)).2
      have hb₂_S₁ : b₂ ∈ ({a₁, b₁, c₁} : Set (ℝ × ℝ)) := by
        rw [hSet₁]; exact ((hSupp hΔ₂ hSubS₂ hz_inter).2.1 (by linarith)).2
      obtain ⟨hVa₁, hVb₁, hVc₁⟩ := hBaryVerts hΔ₁
      have hb3_z_zero : bary3 a₁ b₁ c₁ z = 0 :=
        (hBaryUnique hΔ₁ (show α₁ + β₁ + 0 = 1 by linarith)
          (show α₁ • a₁ + β₁ • b₁ + 0 • c₁ = z by dsimp only [a₁, b₁]; simp [hzEq₁])).2.2
      have hb3_z_aff : bary3 a₁ b₁ c₁ z = α₂ * bary3 a₁ b₁ c₁ a₂ + β₂ * bary3 a₁ b₁ c₁ b₂ := by
        rw [← hzEq₂]
        exact (hBaryAff a₁ b₁ c₁ a₂ b₂ hαβ₂).2.2
      have hb3_a₂_nonneg : 0 ≤ bary3 a₁ b₁ c₁ a₂ := by
        rcases ha₂_S₁ with h | h | h <;> rw [h]
        · dsimp only [a₁, b₁]; linarith [hVa₁.2.2]
        · dsimp only [a₁, b₁]; linarith [hVb₁.2.2]
        · dsimp only [a₁, b₁]; linarith [hVc₁.2.2]
      have hb3_b₂_nonneg : 0 ≤ bary3 a₁ b₁ c₁ b₂ := by
        rcases hb₂_S₁ with h | h | h <;> rw [h]
        · dsimp only [a₁, b₁]; linarith [hVa₁.2.2]
        · dsimp only [a₁, b₁]; linarith [hVb₁.2.2]
        · dsimp only [a₁, b₁]; linarith [hVc₁.2.2]
      have hc₁_hit : a₂ = c₁ ∨ b₂ = c₁ := by
        by_contra hNeither
        push Not at hNeither
        apply hNotSame
        constructor
        · rcases ha₂_S₁ with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hNeither.1
        · rcases hb₂_S₁ with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hNeither.2
      rcases hc₁_hit with hc1a | hc1b
      · rw [hc1a] at hb3_z_aff
        dsimp only [a₁, b₁] at hb3_z_aff hb3_z_zero hb3_b₂_nonneg
        rw [hVc₁.2.2] at hb3_z_aff
        nlinarith
      · rw [hc1b] at hb3_z_aff
        dsimp only [a₁, b₁] at hb3_z_aff hb3_z_zero hb3_a₂_nonneg
        rw [hVc₁.2.2] at hb3_z_aff
        nlinarith
    · intro u v₁ v₂ huv₁ huv₂ w_pos lam₁ lam₂ hlam₁ hlam₂ hvec₁ hvec₂
      obtain ⟨k₁, hm₁⟩ := hDirMemIdx (u, v₁) huv₁
      obtain ⟨k₂, hm₂⟩ := hDirMemIdx (u, v₂) huv₂
      exact (hSameRayIdx k₁ k₂ u v₁ v₂ hm₁ hm₂ w_pos lam₁ lam₂ hlam₁ hlam₂ hvec₁ hvec₂).2

  have mesh_dir_edges_twin_split_and_bdry_pinch :
      ∀ (m : ℕ) (_hm3 : 3 ≤ m) (hpos : 0 < m)
        (ear_idx : List (Fin m × Fin m × Fin m)),
        ear_idx.length + 2 = m →
        let bdryIdx : ℕ → Fin m := fun r => ⟨r % m, Nat.mod_lt r hpos⟩
        let dirEdges := ear_idx.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
        let bdryEdges := (List.range m).map (fun r => (bdryIdx r, bdryIdx ((r + 1) % m)))
        let B_dir := dirEdges.filter (fun e => decide ((e.2, e.1) ∉ dirEdges))
        let I_dir := dirEdges.filter (fun e => decide ((e.2, e.1) ∈ dirEdges))
        let intEdges := I_dir.filter (fun e => decide (e.1.val < e.2.val))
        dirEdges.Nodup →
        (∀ e ∈ dirEdges, e.1 ≠ e.2) →
        (∀ u v₁ v₂ : Fin m, (u, v₁) ∈ B_dir → (u, v₂) ∈ B_dir → v₁ = v₂) →
        intEdges.Nodup ∧
        (∀ e ∈ intEdges, e ∈ dirEdges ∧ (e.2, e.1) ∈ dirEdges ∧ e.1.val < e.2.val) ∧
        (intEdges.length + 3 ≤ m →
          ear_idx ≠ [] ∧
          (∀ α : Fin m, ∃ τ ∈ ear_idx, α = τ.1 ∨ α = τ.2.1 ∨ α = τ.2.2) ∧
          ((∀ u v : Fin m, (u, v) ∈ B_dir → v = ⟨(u.val + 1) % m, Nat.mod_lt _ hpos⟩) →
            (∀ j : Fin m,
              let jn : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ hpos⟩
              ∃ τ ∈ ear_idx,
                (j = τ.1 ∨ j = τ.2.1 ∨ j = τ.2.2) ∧
                (jn = τ.1 ∨ jn = τ.2.1 ∨ jn = τ.2.2)) ∧
            dirEdges.Perm (bdryEdges ++ intEdges ++ intEdges.map Prod.swap))) := by
    intro m hm3 hpos ear_idx hEarLen bdryIdx dirEdges bdryEdges B_dir I_dir intEdges
      hDirNodup hDirNe hFstUnique
    have hFlatLen : ∀ L : List (Fin m × Fin m × Fin m),
        (L.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])).length = 3 * L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons τ rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
        omega
    have hDirLen : dirEdges.length = 3 * ear_idx.length := hFlatLen ear_idx
    have hBdirNodup : B_dir.Nodup := hDirNodup.filter _
    have hIdirNodup : I_dir.Nodup := hDirNodup.filter _
    have hIntNodup : intEdges.Nodup := hIdirNodup.filter _
    have hIntMem : ∀ e ∈ intEdges, e ∈ dirEdges ∧ (e.2, e.1) ∈ dirEdges ∧ e.1.val < e.2.val := by
      intro e he
      simp only [intEdges, I_dir, List.mem_filter, decide_eq_true_eq] at he
      exact ⟨he.1.1, he.1.2, he.2⟩
    have hIdirEq : I_dir = dirEdges.filter (fun e => !decide ((e.2, e.1) ∉ dirEdges)) := by
      dsimp only [I_dir]
      congr 1
      funext e
      by_cases h : (e.2, e.1) ∈ dirEdges <;> simp [h]
    have hPermBI : dirEdges.Perm (B_dir ++ I_dir) := by
      dsimp only [B_dir]
      rw [hIdirEq]
      exact (List.filter_append_perm (fun e => decide ((e.2, e.1) ∉ dirEdges)) dirEdges).symm
    have hSwapNodup : (intEdges.map Prod.swap).Nodup := hIntNodup.map Prod.swap_injective
    have hAppendIntNodup : (intEdges ++ intEdges.map Prod.swap).Nodup := by
      rw [List.nodup_append]
      refine ⟨hIntNodup, hSwapNodup, ?_⟩
      intro e₁ he₁ e₂ he₂ hEq
      subst hEq
      have hlt1 : e₁.1.val < e₁.2.val := (hIntMem e₁ he₁).2.2
      rcases List.mem_map.mp he₂ with ⟨e', he', hSwapEq⟩
      have hlt2 : e'.1.val < e'.2.val := (hIntMem e' he').2.2
      rw [← hSwapEq] at hlt1
      dsimp only [Prod.swap] at hlt1
      omega
    have hPermIdir : I_dir.Perm (intEdges ++ intEdges.map Prod.swap) := by
      rw [List.perm_ext_iff_of_nodup hIdirNodup hAppendIntNodup]
      rintro ⟨u, v⟩
      simp only [I_dir, intEdges, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq]
      constructor
      · rintro ⟨huv, hvu⟩
        have hne : u ≠ v := hDirNe (u, v) huv
        have hval_ne : u.val ≠ v.val := fun hv => hne (Fin.ext hv)
        rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact Or.inl ⟨⟨huv, hvu⟩, hlt⟩
        · exact Or.inr ⟨(v, u), ⟨⟨hvu, huv⟩, hgt⟩, rfl⟩
      · rintro (⟨⟨huv, hvu⟩, _⟩ | ⟨⟨a, b⟩, ⟨⟨hab, hba⟩, _⟩, hEq⟩)
        · exact ⟨huv, hvu⟩
        · cases hEq
          exact ⟨hba, hab⟩
    have hPermDir1 : dirEdges.Perm (B_dir ++ (intEdges ++ intEdges.map Prod.swap)) :=
      hPermBI.trans ((List.Perm.refl B_dir).append hPermIdir)
    have hLenSum : dirEdges.length = B_dir.length + 2 * intEdges.length := by
      have h1 := hPermDir1.length_eq
      simp only [List.length_append, List.length_map] at h1
      omega
    have hNodupFst : (B_dir.map Prod.fst).Nodup := by
      rw [List.nodup_map_iff_inj_on hBdirNodup]
      rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
      dsimp only at hEq
      subst hEq
      exact Prod.ext rfl (hFstUnique u₁ v₁ v₂ h₁ h₂)
    have hBdirLe : B_dir.length ≤ m := by
      have h1 : (B_dir.map Prod.fst).length ≤ Fintype.card (Fin m) := hNodupFst.length_le_card
      rw [List.length_map, Fintype.card_fin] at h1
      exact h1
    have hEdgeInTri : ∀ u v : Fin m, (u, v) ∈ dirEdges →
        ∃ τ ∈ ear_idx, (u = τ.1 ∨ u = τ.2.1 ∨ u = τ.2.2) ∧ (v = τ.1 ∨ v = τ.2.1 ∨ v = τ.2.2) := by
      intro u v huv
      dsimp only [dirEdges] at huv
      rw [List.mem_flatMap] at huv
      rcases huv with ⟨τ, hτ, hMem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
      refine ⟨τ, hτ, ?_⟩
      rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    refine ⟨hIntNodup, hIntMem, ?_⟩
    intro hChord
    have hEarNe : ear_idx ≠ [] := by
      intro hNil
      rw [hNil, List.length_nil] at hEarLen
      omega
    have hBdirEqM : B_dir.length = m := by omega
    have hUnivFst : (B_dir.map Prod.fst).toFinset = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [List.toFinset_card_of_nodup hNodupFst, List.length_map, Finset.card_univ,
        Fintype.card_fin, hBdirEqM]
    have hBdirCover : ∀ α : Fin m, ∃ v : Fin m, (α, v) ∈ B_dir := by
      intro α
      have hMem : α ∈ (B_dir.map Prod.fst).toFinset := by
        rw [hUnivFst]
        exact Finset.mem_univ α
      rw [List.mem_toFinset, List.mem_map] at hMem
      rcases hMem with ⟨⟨u, v⟩, huv, hEq⟩
      dsimp only at hEq
      subst hEq
      exact ⟨v, huv⟩
    refine ⟨hEarNe, ?_, ?_⟩
    · intro α
      obtain ⟨v, huv⟩ := hBdirCover α
      have huvDir : (α, v) ∈ dirEdges := (List.mem_filter.mp huv).1
      obtain ⟨τ, hτ, hα, _⟩ := hEdgeInTri α v huvDir
      exact ⟨τ, hτ, hα⟩
    · intro hNext
      refine ⟨?_, ?_⟩
      · intro j jn
        obtain ⟨v, hjv⟩ := hBdirCover j
        have hvEq : v = jn := hNext j v hjv
        rw [hvEq] at hjv
        exact hEdgeInTri j jn (List.mem_filter.mp hjv).1
      · have hBdryNodup : bdryEdges.Nodup := by
          dsimp only [bdryEdges]
          rw [List.nodup_map_iff_inj_on List.nodup_range]
          intro r₁ hr₁ r₂ hr₂ hEq
          rw [List.mem_range] at hr₁ hr₂
          have h1 : (bdryIdx r₁).val = (bdryIdx r₂).val := congrArg (fun p => p.1.val) hEq
          dsimp only [bdryIdx] at h1
          rwa [Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at h1
        have hPermBdry : B_dir.Perm bdryEdges := by
          rw [List.perm_ext_iff_of_nodup hBdirNodup hBdryNodup]
          rintro ⟨u, v⟩
          constructor
          · intro huv
            have hv := hNext u v huv
            dsimp only [bdryEdges]
            rw [List.mem_map]
            refine ⟨u.val, List.mem_range.mpr u.isLt, ?_⟩
            apply Prod.ext
            · exact Fin.ext (Nat.mod_eq_of_lt u.isLt)
            · rw [hv]
              exact Fin.ext (Nat.mod_eq_of_lt (Nat.mod_lt _ hpos))
          · intro hMem
            dsimp only [bdryEdges] at hMem
            rw [List.mem_map] at hMem
            rcases hMem with ⟨r, hr, hEq⟩
            rw [List.mem_range] at hr
            obtain ⟨v', hv'⟩ := hBdirCover (bdryIdx r)
            have hv'Eq := hNext (bdryIdx r) v' hv'
            have hPair : (bdryIdx r, v') = (u, v) := by
              rw [← hEq]
              refine Prod.ext rfl ?_
              rw [hv'Eq]
              apply Fin.ext
              dsimp only [bdryIdx]
              rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (Nat.mod_lt _ hpos)]
            rwa [← hPair]
        rw [List.append_assoc]
        exact hPermDir1.trans (hPermBdry.append (List.Perm.refl _))

  intro hWind P ear_idx hSimp hEarLen hPT hConf hpos bdryIdx dirEdges bdryEdges
  have hm3 : 3 ≤ P.length := hSimp.1
  have hWRay01 : ∀ x : ℝ × ℝ, wRay P x = 0 ∨ wRay P x = 1 := hPT.2.2.2.2.2 rfl
  obtain ⟨hClosedE, hInjP, hNoPolyVertOnOpen, hExtBall, hFwdRay⟩ :=
    simple_poly2d_inc_normal_jump_and_fwd_ray hWind P hSimp hWRay01
  obtain ⟨hDirNodup, hDirNe, hOpenTriInt, hPosShift, hDiamond, hTwinPull,
      hNoMeshVertOnOpen, hOpenDisj, hSameRay⟩ :=
    conforming_ear_mesh_local_edge_laws P ear_idx hConf
  let D₀ : Set (ℝ × ℝ) := ⋃ τ ∈ ear_idx, triHull2D (eval2DTri P τ)
  have hD₀_eq : D₀ = ⋃ t ∈ ear_idx.map (eval2DTri P), triHull2D t := by
    ext x
    simp only [D₀, Set.mem_iUnion, List.mem_map]
    constructor
    · rintro ⟨τ, hτ, hx⟩; exact ⟨eval2DTri P τ, ⟨τ, hτ, rfl⟩, hx⟩
    · rintro ⟨_, ⟨τ, hτ, rfl⟩, hx⟩; exact ⟨τ, hτ, hx⟩
  have hOffD₀ : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D P → (x ∈ D₀ ↔ wRay P x = 1) := by
    intro x hx
    rw [hD₀_eq]
    exact (hPT.2.2.2.2.1 x hx).1
  have hBallNotBdry : ∀ (z : ℝ × ℝ) (r : ℝ), 0 < r → Metric.ball z r ⊆ D₀ →
      z ∉ polyEdgeSet2D P := by
    intro z r hr hSub hzE
    obtain ⟨y, hyBall, hyNotE, hyW0⟩ := hExtBall z hzE r hr
    have hyW1 : wRay P y = 1 := (hOffD₀ y hyNotE).mp (hSub hyBall)
    omega
  have hTriIntInside : ∀ τ ∈ ear_idx, ∀ x ∈ triInt2D (eval2DTri P τ),
      x ∉ polyEdgeSet2D P ∧ wRay P x = 1 := by
    intro τ hτ x hx
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp (hOpenTriInt τ hτ) x hx
    have hBallD₀ : Metric.ball x r ⊆ D₀ :=
      fun y hy => Set.mem_biUnion hτ (hBall hy).1
    have hxNotE : x ∉ polyEdgeSet2D P := hBallNotBdry x r hr hBallD₀
    exact ⟨hxNotE, (hOffD₀ x hxNotE).mp (Set.mem_biUnion hτ hx.1)⟩
  let B_dir := dirEdges.filter (fun e => decide ((e.2, e.1) ∉ dirEdges))
  let I_dir := dirEdges.filter (fun e => decide ((e.2, e.1) ∈ dirEdges))
  let intEdges := I_dir.filter (fun e => decide (e.1.val < e.2.val))
  have hBdir_sub : ∀ e ∈ B_dir,
      openSegment ℝ (P[e.1.val]'e.1.isLt) (P[e.2.val]'e.2.isLt) ⊆ polyEdgeSet2D P := by
    intro e heB q hq
    have heDir : e ∈ dirEdges := (List.mem_filter.mp heB).1
    have hNotSwap : (e.2, e.1) ∉ dirEdges := of_decide_eq_true (List.mem_filter.mp heB).2
    by_contra hqNotE
    obtain ⟨ρ_E, hρE_pos, hBallE⟩ := Metric.isOpen_iff.mp hClosedE.isOpen_compl q hqNotE
    let a := P[e.1.val]'e.1.isLt
    let b := P[e.2.val]'e.2.isLt
    let nL := (-(b.2 - a.2), b.1 - a.1)
    obtain ⟨τ, hτ, hShift⟩ := hPosShift e heDir
    obtain ⟨r_q, hrq_pos, hShiftQ⟩ := hShift q hq
    have hnL_denom : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
    have hPullCond : ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ η < ρ ∧ q - η • nL ∈ D₀ := by
      intro ρ hρ
      let η := (min ρ (min r_q (ρ_E / (‖nL‖ + 1)))) / 2
      have hη_pos : 0 < η :=
        div_pos (lt_min hρ (lt_min hrq_pos (div_pos hρE_pos hnL_denom))) (by norm_num)
      have hη_lt_ρ : η < ρ := by
        dsimp only [η]
        linarith [min_le_left ρ (min r_q (ρ_E / (‖nL‖ + 1)))]
      have hη_lt_rq : η < r_q := by
        dsimp only [η]
        have h1 := min_le_right ρ (min r_q (ρ_E / (‖nL‖ + 1)))
        have h2 := min_le_left r_q (ρ_E / (‖nL‖ + 1))
        linarith
      have hη_lt_ρE : η < ρ_E / (‖nL‖ + 1) := by
        have hpos' := hη_pos
        dsimp only [η] at hpos' ⊢
        have h1 := min_le_right ρ (min r_q (ρ_E / (‖nL‖ + 1)))
        have h2 := min_le_right r_q (ρ_E / (‖nL‖ + 1))
        linarith
      have hη_norm : η * ‖nL‖ < ρ_E := by
        have h1 := (lt_div_iff₀ hnL_denom).mp hη_lt_ρE
        nlinarith [norm_nonneg nL]
      have hPosBall : q + η • nL ∈ Metric.ball q ρ_E := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hη_pos)]
        exact hη_norm
      have hNegBall : q - η • nL ∈ Metric.ball q ρ_E := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (le_of_lt hη_pos)]
        exact hη_norm
      have hSegSub : segment ℝ (q - η • nL) (q + η • nL) ⊆ Metric.ball q ρ_E :=
        (convex_ball q ρ_E).segment_subset hNegBall hPosBall
      have hSegDisj : Disjoint (segment ℝ (q - η • nL) (q + η • nL)) (polyEdgeSet2D P) := by
        rw [Set.disjoint_left]
        intro x hx
        exact hBallE (hSegSub hx)
      have hPosInt : q + η • nL ∈ triInt2D (eval2DTri P τ) := hShiftQ η hη_pos hη_lt_rq
      have hwPos : wRay P (q + η • nL) = 1 := (hTriIntInside τ hτ _ hPosInt).2
      have hwEq : wRay P (q - η • nL) = wRay P (q + η • nL) :=
        hWind.2.2.1 P hm3 _ (convex_segment _ _).isPreconnected hSegDisj
          _ (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)
      have hNegNotE : q - η • nL ∉ polyEdgeSet2D P := hBallE hNegBall
      exact ⟨η, hη_pos, hη_lt_ρ, (hOffD₀ _ hNegNotE).mpr (hwEq.trans hwPos)⟩
    obtain ⟨e', he'Dir, he'1, he'2⟩ := hTwinPull e heDir q hq hPullCond
    have he'Eq : e' = (e.2, e.1) := Prod.ext (hInjP e'.1 e.2 he'1) (hInjP e'.2 e.1 he'2)
    rw [he'Eq] at he'Dir
    exact hNotSwap he'Dir
  have hBdir_ray : ∀ e ∈ B_dir, ∃ lam : ℝ, 0 < lam ∧
      P[e.2.val]'e.2.isLt - P[e.1.val]'e.1.isLt =
        lam • (P[(e.1.val + 1) % P.length]'(Nat.mod_lt _ hpos) - P[e.1.val]'e.1.isLt) := by
    intro e heB
    have heDir : e ∈ dirEdges := (List.mem_filter.mp heB).1
    have hne : P[e.2.val]'e.2.isLt ≠ P[e.1.val]'e.1.isLt := Ne.symm (hDirNe e heDir).2
    obtain ⟨τ, hτ, hShift⟩ := hPosShift e heDir
    refine hFwdRay e.1 (P[e.2.val]'e.2.isLt) hne (hBdir_sub e heB) ?_
    dsimp only
    intro s hs r hr
    have hqs : (1 - s) • (P[e.1.val]'e.1.isLt) + s • (P[e.2.val]'e.2.isLt) ∈
        openSegment ℝ (P[e.1.val]'e.1.isLt) (P[e.2.val]'e.2.isLt) :=
      ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, rfl⟩
    obtain ⟨rq, hrq, hShiftS⟩ := hShift _ hqs
    let η := (min r rq) / 2
    have hη_pos : 0 < η := div_pos (lt_min hr hrq) (by norm_num)
    have hη_lt_r : η < r := by dsimp only [η]; linarith [min_le_left r rq]
    have hη_lt_rq : η < rq := by dsimp only [η]; linarith [min_le_right r rq]
    exact ⟨η, hη_pos, hη_lt_r, (hTriIntInside τ hτ _ (hShiftS η hη_pos hη_lt_rq)).2⟩
  have hFstUnique : ∀ u v₁ v₂ : Fin P.length, (u, v₁) ∈ B_dir → (u, v₂) ∈ B_dir → v₁ = v₂ := by
    intro u v₁ v₂ hv₁ hv₂
    obtain ⟨lam₁, hlam₁, hvec₁⟩ := hBdir_ray (u, v₁) hv₁
    obtain ⟨lam₂, hlam₂, hvec₂⟩ := hBdir_ray (u, v₂) hv₂
    exact hSameRay u v₁ v₂ (List.mem_filter.mp hv₁).1 (List.mem_filter.mp hv₂).1
      _ lam₁ lam₂ hlam₁ hlam₂ hvec₁ hvec₂
  obtain ⟨hIntNodup, hIntMem, hPinch⟩ :=
    mesh_dir_edges_twin_split_and_bdry_pinch P.length hm3 hpos ear_idx hEarLen
      hDirNodup (fun e he => (hDirNe e he).1) hFstUnique
  have hIntInside : ∀ e ∈ intEdges,
      Disjoint (openSegment ℝ (P[e.1.val]'e.1.isLt) (P[e.2.val]'e.2.isLt)) (polyEdgeSet2D P) ∧
      ∀ p ∈ openSegment ℝ (P[e.1.val]'e.1.isLt) (P[e.2.val]'e.2.isLt), wRay P p = 1 := by
    intro e he
    obtain ⟨heDir, hSwapDir, _⟩ := hIntMem e he
    have hDisj : Disjoint (openSegment ℝ (P[e.1.val]'e.1.isLt) (P[e.2.val]'e.2.isLt))
        (polyEdgeSet2D P) := by
      rw [Set.disjoint_left]
      intro p hp
      obtain ⟨r, hr, hBall⟩ := hDiamond e heDir hSwapDir p hp
      exact hBallNotBdry p r hr hBall
    refine ⟨hDisj, ?_⟩
    intro p hp
    obtain ⟨r, hr, hBall⟩ := hDiamond e heDir hSwapDir p hp
    have hpNotE : p ∉ polyEdgeSet2D P := Set.disjoint_left.mp hDisj hp
    exact (hOffD₀ p hpNotE).mp (hBall (Metric.mem_ball_self hr))
  refine ⟨intEdges, hIntNodup, ?_, hIntInside, ?_, ?_⟩
  · intro e he
    obtain ⟨_, _, hlt⟩ := hIntMem e he
    have hDisj := (hIntInside e he).1
    let mid := (1 / 2 : ℝ) • (P[e.1.val]'e.1.isLt) + (1 / 2 : ℝ) • (P[e.2.val]'e.2.isLt)
    have hmid_open : mid ∈ openSegment ℝ (P[e.1.val]'e.1.isLt) (P[e.2.val]'e.2.isLt) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hmid_notE : mid ∉ polyEdgeSet2D P := Set.disjoint_left.mp hDisj hmid_open
    constructor
    · by_contra hle
      have h12 : e.1.val + 1 = e.2.val := by omega
      apply hmid_notE
      unfold polyEdgeSet2D
      rw [Set.mem_iUnion]
      refine ⟨e.1, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      have hMod : (e.1.val + 1) % P.length = e.2.val := by
        rw [h12]; exact Nat.mod_eq_of_lt e.2.isLt
      have hFin : (⟨(e.1.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt e.1.isLt)⟩ : Fin P.length) = e.2 :=
        Fin.ext hMod
      have hEq2 : P[(e.1.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt e.1.isLt)) =
          P[e.2.val]'e.2.isLt :=
        congrArg (fun k : Fin P.length => P[k.val]'k.isLt) hFin
      rw [hEq2]
    · rintro ⟨h0, hlast⟩
      apply hmid_notE
      unfold polyEdgeSet2D
      rw [Set.mem_iUnion]
      refine ⟨e.2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      have hMod : (e.2.val + 1) % P.length = e.1.val := by
        rw [hlast, Nat.mod_self, h0]
      have hFin : (⟨(e.2.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt e.2.isLt)⟩ : Fin P.length) = e.1 :=
        Fin.ext hMod
      have hEq1 : P[(e.2.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt e.2.isLt)) =
          P[e.1.val]'e.1.isLt :=
        congrArg (fun k : Fin P.length => P[k.val]'k.isLt) hFin
      rw [hEq1, add_comm]
  · refine hIntNodup.pairwise_of_forall_ne ?_
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨he₁Dir, _, hlt₁⟩ := hIntMem e₁ he₁
    obtain ⟨he₂Dir, _, hlt₂⟩ := hIntMem e₂ he₂
    refine hOpenDisj e₁ he₁Dir e₂ he₂Dir ?_
    rintro ⟨h21, h22⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h21 h22
    rcases h21 with h1a | h1b <;> rcases h22 with h2a | h2b
    · have hv1 := hInjP e₂.1 e₁.1 h1a
      have hv2 := hInjP e₂.2 e₁.1 h2a
      have hEq : e₂.1 = e₂.2 := hv1.trans hv2.symm
      exact absurd (congrArg Fin.val hEq) (by omega)
    · exact hne (Prod.ext (hInjP e₂.1 e₁.1 h1a) (hInjP e₂.2 e₁.2 h2b)).symm
    · have hv1' : e₂.1.val = e₁.2.val := congrArg Fin.val (hInjP e₂.1 e₁.2 h1b)
      have hv2' : e₂.2.val = e₁.1.val := congrArg Fin.val (hInjP e₂.2 e₁.1 h2a)
      omega
    · have hv1 := hInjP e₂.1 e₁.2 h1b
      have hv2 := hInjP e₂.2 e₁.2 h2b
      have hEq : e₂.1 = e₂.2 := hv1.trans hv2.symm
      exact absurd (congrArg Fin.val hEq) (by omega)
  · intro hChord
    obtain ⟨hEarNe, hVertCov, hFinishBdry⟩ := hPinch hChord
    have hNext : ∀ u v : Fin P.length, (u, v) ∈ B_dir →
        v = ⟨(u.val + 1) % P.length, Nat.mod_lt _ hpos⟩ := by
      intro u v huv
      let un : Fin P.length := ⟨(u.val + 1) % P.length, Nat.mod_lt _ hpos⟩
      obtain ⟨lam, hlam_pos, hvec⟩ := hBdir_ray (u, v) huv
      have hlam_eq : lam = 1 := by
        rcases lt_trichotomy lam 1 with hlt | heq | hgt
        · exfalso
          have hpv_open : P[v.val]'v.isLt ∈
              openSegment ℝ (P[u.val]'u.isLt) (P[un.val]'un.isLt) := by
            refine ⟨1 - lam, lam, by linarith, hlam_pos, by ring, ?_⟩
            have hc1 := congrArg Prod.fst hvec
            have hc2 := congrArg Prod.snd hvec
            simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] at hc1 hc2
            ext <;> simp only [un, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              smul_eq_mul] <;> linarith
          exact hNoPolyVertOnOpen v u hpv_open
        · exact heq
        · exfalso
          let θ := 1 / lam
          have hθ_pos : 0 < θ := div_pos zero_lt_one hlam_pos
          have hθ_lt : θ < 1 := (div_lt_one hlam_pos).mpr hgt
          have hpun_open : P[un.val]'un.isLt ∈
              openSegment ℝ (P[u.val]'u.isLt) (P[v.val]'v.isLt) := by
            refine ⟨1 - θ, θ, by linarith, hθ_pos, by ring, ?_⟩
            have hEq : (1 - θ) • (P[u.val]'u.isLt) + θ • (P[v.val]'v.isLt) =
                (P[u.val]'u.isLt) + θ • (P[v.val]'v.isLt - P[u.val]'u.isLt) := by
              ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
                Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
            rw [hEq, hvec, smul_smul]
            have hmul : θ * lam = 1 := one_div_mul_cancel (ne_of_gt hlam_pos)
            rw [hmul, one_smul]
            ext <;> simp only [un, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
          obtain ⟨τ', hτ', hun_mem⟩ := hVertCov un
          exact hNoMeshVertOnOpen (u, v) (List.mem_filter.mp huv).1 τ' hτ' un hun_mem hpun_open
      have hpv_eq : P[v.val]'v.isLt = P[un.val]'un.isLt := by
        rw [hlam_eq, one_smul] at hvec
        have hc1 := congrArg Prod.fst hvec
        have hc2 := congrArg Prod.snd hvec
        simp only [Prod.fst_sub, Prod.snd_sub] at hc1 hc2
        exact Prod.ext (by linarith) (by linarith)
      exact hInjP v un hpv_eq
    obtain ⟨hBdryCov, hPerm⟩ := hFinishBdry hNext
    exact ⟨hEarNe, hVertCov, hBdryCov, hDirNodup, hPerm⟩


theorem perturbed_poly2d_simple_and_pos_det : ∀ (P : List (ℝ × ℝ)) (ear_idx : List (Fin P.length × Fin P.length × Fin P.length)),
      IsSimplePoly2D P →
      (∀ τ ∈ ear_idx,
        0 < det2D (P[τ.2.1.val]'τ.2.1.isLt - P[τ.1.val]'τ.1.isLt)
                  (P[τ.2.2.val]'τ.2.2.isLt - P[τ.1.val]'τ.1.isLt)) →
      ∃ r_2d : ℝ, 0 < r_2d ∧
        ∀ (V_bdry : List R3) (hLen : V_bdry.length = P.length),
          (∀ k : Fin V_bdry.length,
            ‖projXY (V_bdry[k.val]'k.isLt) - P[k.val]'(hLen ▸ k.isLt)‖ < r_2d) →
          let P' := V_bdry.map projXY
          let ear_v := ear_idx.map (castTriIdx (le_of_eq hLen.symm))
          IsSimplePoly2D P' ∧
          SegmentSimple V_bdry ∧
          (∀ τ ∈ ear_v,
            0 < det2D (projXY (V_bdry[τ.2.1.val]'τ.2.1.isLt) - projXY (V_bdry[τ.1.val]'τ.1.isLt))
                      (projXY (V_bdry[τ.2.2.val]'τ.2.2.isLt) - projXY (V_bdry[τ.1.val]'τ.1.isLt))) :=
by
  intro P ear_idx hSimp hDet

  
  have hFinitePosThreshold : ∀ {α : Type} (L : List α) (Q : α → ℝ → Prop),
      (∀ x ∈ L, ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → Q x r₂ → Q x r₁) →
      (∀ x ∈ L, ∃ r : ℝ, 0 < r ∧ Q x r) →
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ L, Q x r := by
    intro α L Q hMono hEx
    induction L with
    | nil =>
      exact ⟨1, one_pos, fun _ hx => False.elim (List.not_mem_nil hx)⟩
    | cons a as ih =>
      obtain ⟨r_a, hr_a, hQa⟩ := hEx a List.mem_cons_self
      obtain ⟨r_as, hr_as, hQas⟩ := ih
        (fun x hx => hMono x (List.mem_cons_of_mem a hx))
        (fun x hx => hEx x (List.mem_cons_of_mem a hx))
      refine ⟨min r_a r_as, lt_min hr_a hr_as, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx_as
      · exact hMono x List.mem_cons_self _ _ (min_le_left _ _) hQa
      · exact hMono x (List.mem_cons_of_mem a hx_as) _ _ (min_le_right _ _) (hQas x hx_as)

  
  have hAbsFst : ∀ w : ℝ × ℝ, |w.1| ≤ ‖w‖ := fun w => by
    simpa only [Real.norm_eq_abs] using norm_fst_le w
  have hAbsSnd : ∀ w : ℝ × ℝ, |w.2| ≤ ‖w‖ := fun w => by
    simpa only [Real.norm_eq_abs] using norm_snd_le w

  have hDetRaw : ∀ w z : ℝ × ℝ, |det2D w z| ≤ 2 * ‖w‖ * ‖z‖ := by
    intro w z
    have h1 : |w.1 * z.2| ≤ ‖w‖ * ‖z‖ := by
      rw [abs_mul]
      exact mul_le_mul (hAbsFst w) (hAbsSnd z) (abs_nonneg _) (norm_nonneg _)
    have h2 : |w.2 * z.1| ≤ ‖w‖ * ‖z‖ := by
      rw [abs_mul]
      exact mul_le_mul (hAbsSnd w) (hAbsFst z) (abs_nonneg _) (norm_nonneg _)
    have hsub : |w.1 * z.2 - w.2 * z.1| ≤ |w.1 * z.2| + |w.2 * z.1| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (w.1 * z.2) (-(w.2 * z.1))
    dsimp only [det2D]
    linarith

  have hDotRaw : ∀ w z : ℝ × ℝ, |dot2D w z| ≤ 2 * ‖w‖ * ‖z‖ := by
    intro w z
    have h1 : |w.1 * z.1| ≤ ‖w‖ * ‖z‖ := by
      rw [abs_mul]
      exact mul_le_mul (hAbsFst w) (hAbsFst z) (abs_nonneg _) (norm_nonneg _)
    have h2 : |w.2 * z.2| ≤ ‖w‖ * ‖z‖ := by
      rw [abs_mul]
      exact mul_le_mul (hAbsSnd w) (hAbsSnd z) (abs_nonneg _) (norm_nonneg _)
    have hadd : |w.1 * z.1 + w.2 * z.2| ≤ |w.1 * z.1| + |w.2 * z.2| :=
      abs_add_le (w.1 * z.1) (w.2 * z.2)
    dsimp only [dot2D]
    linarith

  have hBilinPert : ∀ (o p q o' p' q' : ℝ × ℝ) (r : ℝ),
      0 < r → r ≤ 1 →
      ‖o' - o‖ < r → ‖p' - p‖ < r → ‖q' - q‖ < r →
      let u := p - o
      let v := q - o
      let u' := p' - o'
      let v' := q' - o'
      let M := ‖u‖ + ‖v‖ + 2
      |det2D u' v' - det2D u v| < 4 * M * r ∧
      |dot2D u' v' - dot2D u v| < 4 * M * r := by
    intro o p q o' p' q' r hr0 hr1 ho hp hq u v u' v' M
    have hu_eq : u' - u = (p' - p) - (o' - o) := by dsimp only [u', u]; abel
    have hv_eq : v' - v = (q' - q) - (o' - o) := by dsimp only [v', v]; abel
    have hu_diff : ‖u' - u‖ < 2 * r := by
      rw [hu_eq]
      linarith [norm_sub_le (p' - p) (o' - o)]
    have hv_diff : ‖v' - v‖ < 2 * r := by
      rw [hv_eq]
      linarith [norm_sub_le (q' - q) (o' - o)]
    have hv'_le : ‖v'‖ ≤ ‖v‖ + 2 := by
      have hv'_split : v' = v + (v' - v) := by abel
      calc ‖v'‖ = ‖v + (v' - v)‖ := congrArg norm hv'_split
        _ ≤ ‖v‖ + ‖v' - v‖ := norm_add_le _ _
        _ ≤ ‖v‖ + 2 := by linarith
    have hv2_pos : 0 < ‖v‖ + 2 := by linarith [norm_nonneg v]
    have hTerm1 : 2 * ‖u' - u‖ * ‖v'‖ < 4 * (‖v‖ + 2) * r := by
      have hle : 2 * ‖u' - u‖ * ‖v'‖ ≤ 2 * ‖u' - u‖ * (‖v‖ + 2) :=
        mul_le_mul_of_nonneg_left hv'_le (by positivity)
      have hlt : 2 * ‖u' - u‖ * (‖v‖ + 2) < 2 * (2 * r) * (‖v‖ + 2) :=
        mul_lt_mul_of_pos_right (by linarith) hv2_pos
      linarith
    have hTerm2 : 2 * ‖u‖ * ‖v' - v‖ ≤ 4 * ‖u‖ * r := by
      have hle : 2 * ‖u‖ * ‖v' - v‖ ≤ 2 * ‖u‖ * (2 * r) :=
        mul_le_mul_of_nonneg_left (le_of_lt hv_diff) (by positivity)
      linarith
    have hDetId : det2D u' v' - det2D u v = det2D (u' - u) v' + det2D u (v' - v) := by
      simp only [det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    have hDotId : dot2D u' v' - dot2D u v = dot2D (u' - u) v' + dot2D u (v' - v) := by
      simp only [dot2D, Prod.fst_sub, Prod.snd_sub]
      ring
    constructor
    · rw [hDetId]
      have htri := abs_add_le (det2D (u' - u) v') (det2D u (v' - v))
      have hb1 := hDetRaw (u' - u) v'
      have hb2 := hDetRaw u (v' - v)
      dsimp only [M]
      linarith
    · rw [hDotId]
      have htri := abs_add_le (dot2D (u' - u) v') (dot2D u (v' - v))
      have hb1 := hDotRaw (u' - u) v'
      have hb2 := hDotRaw u (v' - v)
      dsimp only [M]
      linarith

  
  have hNeOfClose : ∀ (x y x' y' : ℝ × ℝ),
      x ≠ y → ‖x' - x‖ < ‖x - y‖ / 2 → ‖y' - y‖ < ‖x - y‖ / 2 → x' ≠ y' := by
    intro x y x' y' hxy hx' hy' hEq
    have hsplit : x - y = (x - x') + (y' - y) := by rw [hEq]; abel
    have htri : ‖x - y‖ ≤ ‖x - x'‖ + ‖y' - y‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    rw [norm_sub_rev x x'] at htri
    linarith

  let m : ℕ := P.length
  have hm3 : 3 ≤ m := hSimp.1
  have hm_pos : 0 < m := by omega

  let Q₁ : Fin m → ℝ → Prop := fun i r =>
    ∀ a' b' : ℝ × ℝ,
      ‖a' - P[i.val]'i.isLt‖ < r →
      ‖b' - P[(i.val + 1) % m]'(Nat.mod_lt _ hm_pos)‖ < r →
      a' ≠ b'
  obtain ⟨r₁, hr₁, hQ₁⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ i ∈ List.finRange m, Q₁ i r₁ := by
    refine hFinitePosThreshold (List.finRange m) Q₁ ?_ ?_
    · intro i _ r_a r_b hle hQb a' b' ha' hb'
      exact hQb a' b' (lt_of_lt_of_le ha' hle) (lt_of_lt_of_le hb' hle)
    · intro i _
      let a := P[i.val]'i.isLt
      let b := P[(i.val + 1) % m]'(Nat.mod_lt _ hm_pos)
      have hab : a ≠ b := hSimp.2.1 i
      have hd_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      refine ⟨‖a - b‖ / 2, by linarith, fun a' b' ha' hb' => ?_⟩
      exact hNeOfClose a b a' b' hab ha' hb'

  
  have hDotSelfPos : ∀ w : ℝ × ℝ, w ≠ 0 → 0 < dot2D w w := by
    intro w hw
    by_contra hnot
    have hle : w.1 * w.1 + w.2 * w.2 ≤ 0 := not_lt.mp hnot
    have h1 : 0 ≤ w.1 * w.1 := mul_self_nonneg w.1
    have h2 : 0 ≤ w.2 * w.2 := mul_self_nonneg w.2
    have hz1 : w.1 * w.1 = 0 := by linarith
    have hz2 : w.2 * w.2 = 0 := by linarith
    exact hw (Prod.ext (mul_self_eq_zero.mp hz1) (mul_self_eq_zero.mp hz2))

  have hCornerSub : ∀ (a' b' c' : ℝ × ℝ),
      c' ≠ b' →
      (det2D (a' - b') (c' - b') ≠ 0 ∨ dot2D (a' - b') (c' - b') < 0) →
      segment ℝ a' b' ∩ segment ℝ b' c' ⊆ {b'} := by
    rintro a' b' c' hc'b' hCrit p' ⟨hp'1, hp'2⟩
    rw [segment_eq_image₂] at hp'1 hp'2
    rcases hp'1 with ⟨⟨α₁, β₁⟩, ⟨hα₁, hβ₁, hαβ₁⟩, hp'1_eq⟩
    rcases hp'2 with ⟨⟨α₂, β₂⟩, ⟨hα₂, hβ₂, hαβ₂⟩, hp'2_eq⟩
    dsimp only at hα₁ hβ₁ hαβ₁ hp'1_eq hα₂ hβ₂ hαβ₂ hp'2_eq
    let u' := a' - b'
    let v' := c' - b'
    have hEqVec : α₁ • u' = β₂ • v' := by
      dsimp only [u', v']
      calc α₁ • (a' - b')
          = (α₁ • a' + β₁ • b') - (α₁ + β₁) • b' := by rw [smul_sub, add_smul]; abel
        _ = p' - b' := by rw [hp'1_eq, hαβ₁, one_smul]
        _ = (α₂ • b' + β₂ • c') - (α₂ + β₂) • b' := by rw [hp'2_eq, hαβ₂, one_smul]
        _ = β₂ • (c' - b') := by rw [add_smul, smul_sub]; abel
    rcases hCrit with hDetNe | hDotNeg
    · have hDetScale : α₁ * det2D u' v' = 0 := by
        calc α₁ * det2D u' v'
            = det2D (α₁ • u') v' := by simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          _ = det2D (β₂ • v') v' := by rw [hEqVec]
          _ = 0 := by simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hα₁0 : α₁ = 0 := (mul_eq_zero.mp hDetScale).resolve_right hDetNe
      have hβ₁1 : β₁ = 1 := by linarith
      rw [Set.mem_singleton_iff, ← hp'1_eq, hα₁0, hβ₁1, zero_smul, one_smul, zero_add]
    · have hDotScale : α₁ * dot2D u' v' = β₂ * dot2D v' v' := by
        calc α₁ * dot2D u' v'
            = dot2D (α₁ • u') v' := by simp only [dot2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          _ = dot2D (β₂ • v') v' := by rw [hEqVec]
          _ = β₂ * dot2D v' v' := by simp only [dot2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hv'_pos : 0 < dot2D v' v' := hDotSelfPos v' (sub_ne_zero.mpr hc'b')
      have hLhsLe : α₁ * dot2D u' v' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα₁ (le_of_lt hDotNeg)
      have hRhsGe : 0 ≤ β₂ * dot2D v' v' := mul_nonneg hβ₂ (le_of_lt hv'_pos)
      have hRhsZero : β₂ * dot2D v' v' = 0 := by linarith
      have hβ₂0 : β₂ = 0 := (mul_eq_zero.mp hRhsZero).resolve_right (ne_of_gt hv'_pos)
      have hα₂1 : α₂ = 1 := by linarith
      rw [Set.mem_singleton_iff, ← hp'2_eq, hα₂1, hβ₂0, one_smul, zero_smul, add_zero]

  let Q₂ : Fin m → ℝ → Prop := fun i r =>
    ∀ a' b' c' : ℝ × ℝ,
      ‖a' - P[i.val]'i.isLt‖ < r →
      ‖b' - P[(i.val + 1) % m]'(Nat.mod_lt _ hm_pos)‖ < r →
      ‖c' - P[(i.val + 2) % m]'(Nat.mod_lt _ hm_pos)‖ < r →
      segment ℝ a' b' ∩ segment ℝ b' c' ⊆ {b'}
  obtain ⟨r₂, hr₂, hQ₂⟩ : ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ i ∈ List.finRange m, Q₂ i r₂ := by
    refine hFinitePosThreshold (List.finRange m) Q₂ ?_ ?_
    · intro i _ r_a r_b hle hQb a' b' c' ha' hb' hc'
      exact hQb a' b' c' (lt_of_lt_of_le ha' hle) (lt_of_lt_of_le hb' hle) (lt_of_lt_of_le hc' hle)
    · intro i _
      let i₁ : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩
      let i₂ : Fin m := ⟨(i.val + 2) % m, Nat.mod_lt _ hm_pos⟩
      let a := P[i.val]'i.isLt
      let b := P[i₁.val]'i₁.isLt
      let c := P[i₂.val]'i₂.isLt
      let u := a - b
      let v := c - b
      have hab : a ≠ b := hSimp.2.1 i
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hab
      have hbc : b ≠ c := by
        have hStep := hSimp.2.1 i₁
        have hIdxEq : (⟨(i₁.val + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = i₂ :=
          Fin.ext (Nat.mod_add_mod (i.val + 1) m 1)
        have hValEq : P[(i₁.val + 1) % m]'(Nat.mod_lt _ hm_pos) = c :=
          congrArg (fun k : Fin m => P[k.val]'k.isLt) hIdxEq
        rwa [hValEq] at hStep
      have hcb : c ≠ b := Ne.symm hbc
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr hcb
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let M := ‖u‖ + ‖v‖ + 2
      have hM_pos : 0 < M := by dsimp only [M]; linarith [norm_nonneg u, norm_nonneg v]
      by_cases hDetUV : det2D u v ≠ 0
      · have hAbsDetPos : 0 < |det2D u v| := abs_pos.mpr hDetUV
        let r₀ := min (1 : ℝ) (min (‖v‖ / 2) (|det2D u v| / (8 * M)))
        have hr₀_pos : 0 < r₀ :=
          lt_min one_pos (lt_min (by linarith) (div_pos hAbsDetPos (by positivity)))
        have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
        have hr₀_lev : r₀ ≤ ‖v‖ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hr₀_led : r₀ ≤ |det2D u v| / (8 * M) := le_trans (min_le_right _ _) (min_le_right _ _)
        refine ⟨r₀, hr₀_pos, fun a' b' c' ha' hb' hc' => ?_⟩
        have hc'b' : c' ≠ b' :=
          hNeOfClose c b c' b' hcb (lt_of_lt_of_le hc' hr₀_lev) (lt_of_lt_of_le hb' hr₀_lev)
        have hPert := (hBilinPert b a c b' a' c' r₀ hr₀_pos hr₀_le1 hb' ha' hc').1
        have h4Mr : 4 * M * r₀ ≤ |det2D u v| / 2 := by
          have hmul : 8 * M * r₀ ≤ |det2D u v| := by
            have h1 := mul_le_mul_of_nonneg_left hr₀_led (show (0 : ℝ) ≤ 8 * M by positivity)
            rwa [mul_div_cancel₀ _ (ne_of_gt (show (0 : ℝ) < 8 * M by positivity))] at h1
          linarith
        have hDetNe' : det2D (a' - b') (c' - b') ≠ 0 := by
          intro hZero
          rw [hZero, zero_sub, abs_neg] at hPert
          linarith
        exact hCornerSub a' b' c' hc'b' (Or.inl hDetNe')
      · have hDet0 : det2D u v = 0 := Classical.not_not.mp hDetUV
        have hDotUU_pos : 0 < dot2D u u := hDotSelfPos u hu_ne
        have hDotUU_ne : dot2D u u ≠ 0 := ne_of_gt hDotUU_pos
        let lam := dot2D u v / dot2D u u
        have hv_eq : v = lam • u := by
          apply Prod.ext
          · change v.1 = (dot2D u v / dot2D u u) * u.1
            rw [div_mul_eq_mul_div, eq_div_iff hDotUU_ne]
            dsimp only [dot2D, det2D] at hDet0 ⊢
            linear_combination -u.2 * hDet0
          · change v.2 = (dot2D u v / dot2D u u) * u.2
            rw [div_mul_eq_mul_div, eq_div_iff hDotUU_ne]
            dsimp only [dot2D, det2D] at hDet0 ⊢
            linear_combination u.1 * hDet0
        have hlam_neg : lam < 0 := by
          by_contra hlam_not_lt
          have hlam_nn : 0 ≤ lam := not_lt.mp hlam_not_lt
          rcases eq_or_lt_of_le hlam_nn with hlam0 | hlam_pos
          · rw [← hlam0, zero_smul] at hv_eq
            exact hv_ne hv_eq
          · rcases le_or_gt lam 1 with hlam_le1 | hlam_gt1
            · have hc_seg : c ∈ segment ℝ a b := by
                rw [segment_eq_image₂]
                refine ⟨(lam, 1 - lam), ⟨le_of_lt hlam_pos, by linarith, by ring⟩, ?_⟩
                dsimp only
                calc lam • a + (1 - lam) • b
                    = b + lam • (a - b) := by rw [sub_smul, one_smul, smul_sub]; abel
                  _ = b + v := by dsimp only [u] at hv_eq; rw [← hv_eq]
                  _ = c := by dsimp only [v]; abel
              have hc_mem : c ∈ segment ℝ a b ∩ segment ℝ b c :=
                ⟨hc_seg, right_mem_segment ℝ b c⟩
              exact hcb (Set.mem_singleton_iff.mp (hSimp.2.2.1 i hc_mem))
            · let μ := lam⁻¹
              have hμ_pos : 0 < μ := inv_pos.mpr hlam_pos
              have hμ_lt1 : μ < 1 := inv_lt_one_of_one_lt₀ hlam_gt1
              have hμv_eq : μ • v = u := by
                rw [hv_eq, smul_smul, inv_mul_cancel₀ (ne_of_gt hlam_pos), one_smul]
              have ha_seg : a ∈ segment ℝ b c := by
                rw [segment_eq_image₂]
                refine ⟨(1 - μ, μ), ⟨by linarith, le_of_lt hμ_pos, by ring⟩, ?_⟩
                dsimp only
                calc (1 - μ) • b + μ • c
                    = b + μ • (c - b) := by rw [sub_smul, one_smul, smul_sub]; abel
                  _ = b + u := by dsimp only [v] at hμv_eq; rw [hμv_eq]
                  _ = a := by dsimp only [u]; abel
              have ha_mem : a ∈ segment ℝ a b ∩ segment ℝ b c :=
                ⟨left_mem_segment ℝ a b, ha_seg⟩
              exact hab (Set.mem_singleton_iff.mp (hSimp.2.2.1 i ha_mem))
        have hDotUV_neg : dot2D u v < 0 := by
          have hEq : dot2D u v = lam * dot2D u u := (div_mul_cancel₀ (dot2D u v) hDotUU_ne).symm
          rw [hEq]
          exact mul_neg_of_neg_of_pos hlam_neg hDotUU_pos
        let r₀ := min (1 : ℝ) (min (‖v‖ / 2) ((-dot2D u v) / (8 * M)))
        have hr₀_pos : 0 < r₀ :=
          lt_min one_pos (lt_min (by linarith) (div_pos (by linarith) (by positivity)))
        have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
        have hr₀_lev : r₀ ≤ ‖v‖ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hr₀_led : r₀ ≤ (-dot2D u v) / (8 * M) := le_trans (min_le_right _ _) (min_le_right _ _)
        refine ⟨r₀, hr₀_pos, fun a' b' c' ha' hb' hc' => ?_⟩
        have hc'b' : c' ≠ b' :=
          hNeOfClose c b c' b' hcb (lt_of_lt_of_le hc' hr₀_lev) (lt_of_lt_of_le hb' hr₀_lev)
        have hPert := (hBilinPert b a c b' a' c' r₀ hr₀_pos hr₀_le1 hb' ha' hc').2
        have h4Mr : 4 * M * r₀ ≤ (-dot2D u v) / 2 := by
          have hmul : 8 * M * r₀ ≤ -dot2D u v := by
            have h1 := mul_le_mul_of_nonneg_left hr₀_led (show (0 : ℝ) ≤ 8 * M by positivity)
            rwa [mul_div_cancel₀ _ (ne_of_gt (show (0 : ℝ) < 8 * M by positivity))] at h1
          linarith
        have hDotNeg' : dot2D (a' - b') (c' - b') < 0 := by
          have hUpper := (abs_lt.mp hPert).2
          linarith
        exact hCornerSub a' b' c' hc'b' (Or.inr hDotNeg')

  
  have hSegComp : ∀ x y : ℝ × ℝ, IsCompact (segment ℝ x y) := by
    intro x y
    rw [segment_eq_image]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))

  have hSegClose : ∀ (a b a' b' z : ℝ × ℝ) (R : ℝ),
      0 ≤ R → ‖a' - a‖ ≤ R → ‖b' - b‖ ≤ R → z ∈ segment ℝ a' b' →
      ∃ x ∈ segment ℝ a b, ‖z - x‖ ≤ R := by
    intro a b a' b' z R hR ha' hb' hz
    rw [segment_eq_image₂] at hz
    rcases hz with ⟨⟨α, β⟩, ⟨hα, hβ, hαβ⟩, rfl⟩
    dsimp only at hα hβ hαβ ⊢
    refine ⟨α • a + β • b, ?_, ?_⟩
    · rw [segment_eq_image₂]
      exact ⟨(α, β), ⟨hα, hβ, hαβ⟩, rfl⟩
    · have hdiff : (α • a' + β • b') - (α • a + β • b) = α • (a' - a) + β • (b' - b) := by
        rw [smul_sub, smul_sub]; abel
      rw [hdiff]
      calc ‖α • (a' - a) + β • (b' - b)‖
          ≤ ‖α • (a' - a)‖ + ‖β • (b' - b)‖ := norm_add_le _ _
        _ = α * ‖a' - a‖ + β * ‖b' - b‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
        _ ≤ α * R + β * R :=
            add_le_add (mul_le_mul_of_nonneg_left ha' hα) (mul_le_mul_of_nonneg_left hb' hβ)
        _ = (α + β) * R := by ring
        _ = R := by rw [hαβ, one_mul]

  let allPairs : List (Fin m × Fin m) :=
    (List.finRange m).flatMap (fun i => (List.finRange m).map (fun j => (i, j)))
  let Q₃ : (Fin m × Fin m) → ℝ → Prop := fun p r =>
    p.1.val ≠ p.2.val →
    (p.1.val + 1) % m ≠ p.2.val →
    (p.2.val + 1) % m ≠ p.1.val →
    ∀ a₁' b₁' a₂' b₂' : ℝ × ℝ,
      ‖a₁' - P[p.1.val]'p.1.isLt‖ < r →
      ‖b₁' - P[(p.1.val + 1) % m]'(Nat.mod_lt _ hm_pos)‖ < r →
      ‖a₂' - P[p.2.val]'p.2.isLt‖ < r →
      ‖b₂' - P[(p.2.val + 1) % m]'(Nat.mod_lt _ hm_pos)‖ < r →
      Disjoint (segment ℝ a₁' b₁') (segment ℝ a₂' b₂')
  obtain ⟨r₃, hr₃, hQ₃⟩ : ∃ r₃ : ℝ, 0 < r₃ ∧ ∀ p ∈ allPairs, Q₃ p r₃ := by
    refine hFinitePosThreshold allPairs Q₃ ?_ ?_
    · intro p _ r_a r_b hle hQb hne1 hne2 hne3 a₁' b₁' a₂' b₂' ha₁ hb₁ ha₂ hb₂
      exact hQb hne1 hne2 hne3 a₁' b₁' a₂' b₂'
        (lt_of_lt_of_le ha₁ hle) (lt_of_lt_of_le hb₁ hle)
        (lt_of_lt_of_le ha₂ hle) (lt_of_lt_of_le hb₂ hle)
    · rintro ⟨i, j⟩ _
      by_cases hNA : i.val ≠ j.val ∧ (i.val + 1) % m ≠ j.val ∧ (j.val + 1) % m ≠ i.val
      · rcases hNA with ⟨hne1, hne2, hne3⟩
        let a₁ := P[i.val]'i.isLt
        let b₁ := P[(i.val + 1) % m]'(Nat.mod_lt _ hm_pos)
        let a₂ := P[j.val]'j.isLt
        let b₂ := P[(j.val + 1) % m]'(Nat.mod_lt _ hm_pos)
        have hDisj := hSimp.2.2.2 i j hne1 hne2 hne3
        have hCompProd : IsCompact (segment ℝ a₁ b₁ ×ˢ segment ℝ a₂ b₂) :=
          (hSegComp a₁ b₁).prod (hSegComp a₂ b₂)
        have hNeProd : (segment ℝ a₁ b₁ ×ˢ segment ℝ a₂ b₂).Nonempty :=
          ⟨(a₁, a₂), left_mem_segment ℝ a₁ b₁, left_mem_segment ℝ a₂ b₂⟩
        have hContDist : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ‖q.1 - q.2‖)
            (segment ℝ a₁ b₁ ×ˢ segment ℝ a₂ b₂) :=
          (continuous_norm.comp (continuous_fst.sub continuous_snd)).continuousOn
        obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hMin⟩ :=
          hCompProd.exists_isMinOn hNeProd hContDist
        have hMin' : ∀ x ∈ segment ℝ a₁ b₁, ∀ y ∈ segment ℝ a₂ b₂, ‖x₀ - y₀‖ ≤ ‖x - y‖ :=
          fun x hx y hy => isMinOn_iff.mp hMin (x, y) ⟨hx, hy⟩
        have hxy_ne : x₀ ≠ y₀ := fun hEq =>
          Set.disjoint_left.mp hDisj hx₀ (hEq ▸ hy₀)
        let d := ‖x₀ - y₀‖
        have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy_ne)
        refine ⟨d / 3, by linarith, fun _ _ _ a₁' b₁' a₂' b₂' ha₁ hb₁ ha₂ hb₂ => ?_⟩
        rw [Set.disjoint_left]
        intro z hz₁ hz₂
        obtain ⟨x, hx, hzx⟩ :=
          hSegClose a₁ b₁ a₁' b₁' z (d / 3) (by linarith) (le_of_lt ha₁) (le_of_lt hb₁) hz₁
        obtain ⟨y, hy, hzy⟩ :=
          hSegClose a₂ b₂ a₂' b₂' z (d / 3) (by linarith) (le_of_lt ha₂) (le_of_lt hb₂) hz₂
        have hd_le : d ≤ ‖x - y‖ := hMin' x hx y hy
        have htri : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
          calc ‖x - y‖ = ‖(x - z) + (z - y)‖ := congrArg norm (by abel)
            _ ≤ ‖x - z‖ + ‖z - y‖ := norm_add_le _ _
            _ = ‖z - x‖ + ‖z - y‖ := by rw [norm_sub_rev x z]
        linarith
      · refine ⟨1, one_pos, fun hne1 hne2 hne3 => ?_⟩
        exact False.elim (hNA ⟨hne1, hne2, hne3⟩)

  let Q₄ : (Fin m × Fin m × Fin m) → ℝ → Prop := fun τ r =>
    ∀ a' b' c' : ℝ × ℝ,
      ‖a' - P[τ.1.val]'τ.1.isLt‖ < r →
      ‖b' - P[τ.2.1.val]'τ.2.1.isLt‖ < r →
      ‖c' - P[τ.2.2.val]'τ.2.2.isLt‖ < r →
      0 < det2D (b' - a') (c' - a')
  obtain ⟨r₄, hr₄, hQ₄⟩ : ∃ r₄ : ℝ, 0 < r₄ ∧ ∀ τ ∈ ear_idx, Q₄ τ r₄ := by
    refine hFinitePosThreshold ear_idx Q₄ ?_ ?_
    · intro τ _ r_a r_b hle hQb a' b' c' ha' hb' hc'
      exact hQb a' b' c' (lt_of_lt_of_le ha' hle) (lt_of_lt_of_le hb' hle) (lt_of_lt_of_le hc' hle)
    · intro τ hτ
      let a := P[τ.1.val]'τ.1.isLt
      let b := P[τ.2.1.val]'τ.2.1.isLt
      let c := P[τ.2.2.val]'τ.2.2.isLt
      let Δ := det2D (b - a) (c - a)
      have hΔ_pos : 0 < Δ := hDet τ hτ
      let M := ‖b - a‖ + ‖c - a‖ + 2
      have hM_pos : 0 < M := by dsimp only [M]; linarith [norm_nonneg (b - a), norm_nonneg (c - a)]
      let r₀ := min (1 : ℝ) (Δ / (8 * M))
      have hr₀_pos : 0 < r₀ := lt_min one_pos (div_pos hΔ_pos (by positivity))
      have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
      have hr₀_led : r₀ ≤ Δ / (8 * M) := min_le_right _ _
      refine ⟨r₀, hr₀_pos, fun a' b' c' ha' hb' hc' => ?_⟩
      have hPert := (hBilinPert a b c a' b' c' r₀ hr₀_pos hr₀_le1 ha' hb' hc').1
      have h4Mr : 4 * M * r₀ ≤ Δ / 2 := by
        have hmul : 8 * M * r₀ ≤ Δ := by
          have h1 := mul_le_mul_of_nonneg_left hr₀_led (show (0 : ℝ) ≤ 8 * M by positivity)
          rwa [mul_div_cancel₀ _ (ne_of_gt (show (0 : ℝ) < 8 * M by positivity))] at h1
        linarith
      have hLower := (abs_lt.mp hPert).1
      linarith

  
  have hProjComb : ∀ (α β : ℝ) (u v : R3),
      projXY (α • u + β • v) = α • projXY u + β • projXY v := by
    intro α β u v
    ext <;> simp [projXY]

  have hProjSeg : ∀ (u v x : R3),
      x ∈ segment ℝ u v → projXY x ∈ segment ℝ (projXY u) (projXY v) := by
    intro u v x hx
    rw [segment_eq_image₂] at hx ⊢
    rcases hx with ⟨⟨α, β⟩, ⟨hα, hβ, hαβ⟩, rfl⟩
    dsimp only at hα hβ hαβ ⊢
    exact ⟨(α, β), ⟨hα, hβ, hαβ⟩, (hProjComb α β u v).symm⟩

  have hLift3D : ∀ V : List R3, IsSimplePoly2D (V.map projXY) → SegmentSimple V := by
    intro V hSimp2D
    let P' := V.map projXY
    have hLP : P'.length = V.length := List.length_map projXY
    have hGetMod : ∀ (k c : ℕ) (hkP' : (k + c) % P'.length < P'.length)
        (hkV : (k + c) % V.length < V.length),
        P'[(k + c) % P'.length]'hkP' = projXY (V[(k + c) % V.length]'hkV) := by
      intro k c hkP' hkV
      have hmap : P'[(k + c) % P'.length]'hkP' = projXY (V[(k + c) % P'.length]'(hLP ▸ hkP')) := by
        simp [P']
      have hIdxEq : (⟨(k + c) % P'.length, hLP ▸ hkP'⟩ : Fin V.length) =
          ⟨(k + c) % V.length, hkV⟩ := by
        apply Fin.ext
        dsimp only
        rw [hLP]
      exact hmap.trans (congrArg (fun u : Fin V.length => projXY (V[u.val]'u.isLt)) hIdxEq)
    refine ⟨hLP ▸ hSimp2D.1, ?_, ?_, ?_⟩
    · intro i hEq
      let i' : Fin P'.length := ⟨i.val, hLP.symm ▸ i.isLt⟩
      have h0 : P'[i'.val]'i'.isLt = projXY (V[i.val]'i.isLt) := by simp [P', i']
      have h1 : P'[(i'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) =
          projXY (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
        hGetMod i.val 1 _ _
      exact hSimp2D.2.1 i' (by rw [h0, h1, hEq])
    · rintro i x ⟨hx1, hx2⟩
      let i' : Fin P'.length := ⟨i.val, hLP.symm ▸ i.isLt⟩
      let V₀ := V[i.val]'i.isLt
      let V₁ := V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let V₂ := V[(i.val + 2) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      have h0 : P'[i'.val]'i'.isLt = projXY V₀ := by simp [P', i', V₀]
      have h1 : P'[(i'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) = projXY V₁ :=
        hGetMod i.val 1 _ _
      have h2 : P'[(i'.val + 2) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) = projXY V₂ :=
        hGetMod i.val 2 _ _
      have hpx1 : projXY x ∈ segment ℝ (projXY V₀) (projXY V₁) := hProjSeg V₀ V₁ x hx1
      have hpx2 : projXY x ∈ segment ℝ (projXY V₁) (projXY V₂) := hProjSeg V₁ V₂ x hx2
      have hSub2D := hSimp2D.2.2.1 i'
      rw [h0, h1, h2] at hSub2D
      have hpx_eq : projXY x = projXY V₁ := Set.mem_singleton_iff.mp (hSub2D ⟨hpx1, hpx2⟩)
      have hNe2D := hSimp2D.2.1 i'
      rw [h0, h1] at hNe2D
      rw [segment_eq_image₂] at hx1
      rcases hx1 with ⟨⟨α, β⟩, ⟨hα, hβ, hαβ⟩, hx_eq⟩
      dsimp only at hα hβ hαβ hx_eq
      have hSmulZero : α • (projXY V₀ - projXY V₁) = 0 := by
        calc α • (projXY V₀ - projXY V₁)
            = (α • projXY V₀ + β • projXY V₁) - (α + β) • projXY V₁ := by
                rw [smul_sub, add_smul]; abel
          _ = projXY x - projXY V₁ := by rw [← hProjComb α β V₀ V₁, hx_eq, hαβ, one_smul]
          _ = 0 := sub_eq_zero.mpr hpx_eq
      have hα0 : α = 0 := (smul_eq_zero.mp hSmulZero).resolve_right (sub_ne_zero.mpr hNe2D)
      have hβ1 : β = 1 := by linarith
      rw [Set.mem_singleton_iff, ← hx_eq, hα0, hβ1, zero_smul, one_smul, zero_add]
    · intro i j hne1 hne2 hne3
      let i' : Fin P'.length := ⟨i.val, hLP.symm ▸ i.isLt⟩
      let j' : Fin P'.length := ⟨j.val, hLP.symm ▸ j.isLt⟩
      have hne1' : i'.val ≠ j'.val := hne1
      have hne2' : (i'.val + 1) % P'.length ≠ j'.val := by simpa only [i', j', hLP] using hne2
      have hne3' : (j'.val + 1) % P'.length ≠ i'.val := by simpa only [i', j', hLP] using hne3
      have hDisj2D := hSimp2D.2.2.2 i' j' hne1' hne2' hne3'
      have hi0 : P'[i'.val]'i'.isLt = projXY (V[i.val]'i.isLt) := by simp [P', i']
      have hi1 : P'[(i'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) =
          projXY (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
        hGetMod i.val 1 _ _
      have hj0 : P'[j'.val]'j'.isLt = projXY (V[j.val]'j.isLt) := by simp [P', j']
      have hj1 : P'[(j'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j'.isLt)) =
          projXY (V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) :=
        hGetMod j.val 1 _ _
      rw [hi0, hi1, hj0, hj1] at hDisj2D
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact Set.disjoint_left.mp hDisj2D (hProjSeg _ _ x hx1) (hProjSeg _ _ x hx2)

  
  let r_2d := min (min r₁ r₂) (min r₃ r₄)
  have hr_2d_pos : 0 < r_2d := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)
  have hr_le₁ : r_2d ≤ r₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_le₂ : r_2d ≤ r₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr_le₃ : r_2d ≤ r₃ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_le₄ : r_2d ≤ r₄ := le_trans (min_le_right _ _) (min_le_right _ _)

  refine ⟨r_2d, hr_2d_pos, ?_⟩
  intro V_bdry hLen hBound P' ear_v
  have hLenP'V : P'.length = V_bdry.length := List.length_map projXY
  have hLenP' : P'.length = m := hLenP'V.trans hLen

  have hCloseV : ∀ (n : ℕ) (hnV : n < V_bdry.length) (hnP : n < P.length),
      ‖projXY (V_bdry[n]'hnV) - P[n]'hnP‖ < r_2d :=
    fun n hnV _ => hBound ⟨n, hnV⟩

  have hCloseP' : ∀ (n : ℕ) (hnP' : n < P'.length) (hnP : n < P.length),
      ‖P'[n]'hnP' - P[n]'hnP‖ < r_2d := by
    intro n hnP' hnP
    have hmap : P'[n]'hnP' = projXY (V_bdry[n]'(hLenP'V ▸ hnP')) := by simp [P']
    rw [hmap]
    exact hCloseV n (hLenP'V ▸ hnP') hnP

  have hCloseModP' : ∀ (k c : ℕ) (hkP' : (k + c) % P'.length < P'.length)
      (hkP : (k + c) % m < P.length),
      ‖P'[(k + c) % P'.length]'hkP' - P[(k + c) % m]'hkP‖ < r_2d := by
    intro k c hkP' hkP
    have hIdxEq : (⟨(k + c) % m, hkP⟩ : Fin P.length) =
        ⟨(k + c) % P'.length, hLenP' ▸ hkP'⟩ := by
      apply Fin.ext
      dsimp only
      rw [hLenP']
    have hValEq : P[(k + c) % m]'hkP = P[(k + c) % P'.length]'(hLenP' ▸ hkP') :=
      congrArg (fun u : Fin P.length => P[u.val]'u.isLt) hIdxEq
    rw [hValEq]
    exact hCloseP' ((k + c) % P'.length) hkP' (hLenP' ▸ hkP')

  have hSimpP' : IsSimplePoly2D P' := by
    refine ⟨hLenP'.symm ▸ hm3, ?_, ?_, ?_⟩
    · intro i'
      let i : Fin m := ⟨i'.val, hLenP' ▸ i'.isLt⟩
      exact hQ₁ i (List.mem_finRange i)
        (P'[i'.val]'i'.isLt)
        (P'[(i'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)))
        (lt_of_lt_of_le (hCloseP' i'.val i'.isLt i.isLt) hr_le₁)
        (lt_of_lt_of_le (hCloseModP' i'.val 1 _ _) hr_le₁)
    · intro i'
      let i : Fin m := ⟨i'.val, hLenP' ▸ i'.isLt⟩
      exact hQ₂ i (List.mem_finRange i)
        (P'[i'.val]'i'.isLt)
        (P'[(i'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)))
        (P'[(i'.val + 2) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)))
        (lt_of_lt_of_le (hCloseP' i'.val i'.isLt i.isLt) hr_le₂)
        (lt_of_lt_of_le (hCloseModP' i'.val 1 _ _) hr_le₂)
        (lt_of_lt_of_le (hCloseModP' i'.val 2 _ _) hr_le₂)
    · intro i' j' hne1 hne2 hne3
      let i : Fin m := ⟨i'.val, hLenP' ▸ i'.isLt⟩
      let j : Fin m := ⟨j'.val, hLenP' ▸ j'.isLt⟩
      have hPairMem : (i, j) ∈ allPairs := by
        dsimp only [allPairs]
        rw [List.mem_flatMap]
        exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
      have hne1_m : i.val ≠ j.val := hne1
      have hne2_m : (i.val + 1) % m ≠ j.val := by simpa only [i, j, ← hLenP'] using hne2
      have hne3_m : (j.val + 1) % m ≠ i.val := by simpa only [i, j, ← hLenP'] using hne3
      exact hQ₃ (i, j) hPairMem hne1_m hne2_m hne3_m
        (P'[i'.val]'i'.isLt)
        (P'[(i'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)))
        (P'[j'.val]'j'.isLt)
        (P'[(j'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j'.isLt)))
        (lt_of_lt_of_le (hCloseP' i'.val i'.isLt i.isLt) hr_le₃)
        (lt_of_lt_of_le (hCloseModP' i'.val 1 _ _) hr_le₃)
        (lt_of_lt_of_le (hCloseP' j'.val j'.isLt j.isLt) hr_le₃)
        (lt_of_lt_of_le (hCloseModP' j'.val 1 _ _) hr_le₃)

  refine ⟨hSimpP', hLift3D V_bdry hSimpP', ?_⟩
  intro τ hτ
  rcases List.mem_map.mp hτ with ⟨τ₀, hτ₀, rfl⟩
  exact hQ₄ τ₀ hτ₀
    (projXY (V_bdry[τ₀.1.val]'(Nat.lt_of_lt_of_le τ₀.1.isLt (le_of_eq hLen.symm))))
    (projXY (V_bdry[τ₀.2.1.val]'(Nat.lt_of_lt_of_le τ₀.2.1.isLt (le_of_eq hLen.symm))))
    (projXY (V_bdry[τ₀.2.2.val]'(Nat.lt_of_lt_of_le τ₀.2.2.isLt (le_of_eq hLen.symm))))
    (lt_of_lt_of_le (hCloseV τ₀.1.val _ τ₀.1.isLt) hr_le₄)
    (lt_of_lt_of_le (hCloseV τ₀.2.1.val _ τ₀.2.1.isLt) hr_le₄)
    (lt_of_lt_of_le (hCloseV τ₀.2.2.val _ τ₀.2.2.isLt) hr_le₄)


theorem cap_2d_cramer_lift_and_3d_conforming : ∀ (V_bdry : List R3)
      (ear_v : List (Fin V_bdry.length × Fin V_bdry.length × Fin V_bdry.length)),
      let P' := V_bdry.map projXY
      let P_cap := ear_v.map (fun t =>
        (projXY (V_bdry[t.1.val]'t.1.isLt),
         projXY (V_bdry[t.2.1.val]'t.2.1.isLt),
         projXY (V_bdry[t.2.2.val]'t.2.2.isLt)))
      let D_cap := ear_v.map (fun t =>
        (V_bdry[t.1.val]'t.1.isLt, V_bdry[t.2.1.val]'t.2.1.isLt, V_bdry[t.2.2.val]'t.2.2.isLt))
      let D' := ⋃ t ∈ P_cap, triHull2D t
      IsSimplePoly2D P' →
      P'.Nodup →
      IsConforming2DTriList P_cap →
      PolyTriangulationData P' 1 P_cap →
      (∀ j : Fin V_bdry.length,
        let jn : Fin V_bdry.length :=
          ⟨(j.val + 1) % V_bdry.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
        ∃ τ ∈ ear_v,
          (j = τ.1 ∨ j = τ.2.1 ∨ j = τ.2.2) ∧
          (jn = τ.1 ∨ jn = τ.2.1 ∨ jn = τ.2.2)) →
      V_bdry.Nodup ∧
      ∃ L_cap : ℝ × ℝ → R3,
        ContinuousOn L_cap D' ∧
        Set.InjOn L_cap D' ∧
        (∀ t ∈ P_cap, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] R3, Set.EqOn L_cap A (triHull2D t)) ∧
        (∀ k : Fin V_bdry.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let next := (k.val + 1) % V_bdry.length
          have hn : next < V_bdry.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
          L_cap ((1 - α) • projXY (V_bdry[k.val]'k.isLt) + α • projXY (V_bdry[next]'hn)) =
            (1 - α) • (V_bdry[k.val]'k.isLt) + α • (V_bdry[next]'hn)) ∧
        L_cap '' D' = surfCarrier D_cap ∧
        L_cap '' polyEdgeSet2D P' = plEdgeUnion V_bdry ∧
        IsConformingTriList D_cap ∧
        plEdgeUnion V_bdry ⊆ surfCarrier D_cap ∧
        (∀ t ∈ ear_v, ∀ j : Fin V_bdry.length,
          let jn : Fin V_bdry.length :=
            ⟨(j.val + 1) % V_bdry.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
          surfTriHull (V_bdry[t.1.val]'t.1.isLt, V_bdry[t.2.1.val]'t.2.1.isLt,
              V_bdry[t.2.2.val]'t.2.2.isLt) ∩
            segment ℝ (V_bdry[j.val]'j.isLt) (V_bdry[jn.val]'jn.isLt) =
          convexHull ℝ
            (({V_bdry[t.1.val]'t.1.isLt, V_bdry[t.2.1.val]'t.2.1.isLt,
                V_bdry[t.2.2.val]'t.2.2.isLt} : Set R3) ∩
             {V_bdry[j.val]'j.isLt, V_bdry[jn.val]'jn.isLt})) :=
by
  classical
  intro V_bdry ear_v P' P_cap D_cap D' hSimp hNodupP' hConf2D hPT hBdryCov
  have hNodupV : V_bdry.Nodup := List.Nodup.of_map projXY hNodupP'
  have hLenP' : P'.length = V_bdry.length := List.length_map _
  have hProjInjVerts : ∀ u ∈ V_bdry, ∀ v ∈ V_bdry, projXY u = projXY v → u = v := by
    intro u hu v hv hEq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    have hiP : i < P'.length := hLenP'.symm ▸ hi
    have hkP : k < P'.length := hLenP'.symm ▸ hk
    have hPi : P'[i]'hiP = projXY (V_bdry[i]'hi) := by simp [P']
    have hPk : P'[k]'hkP = projXY (V_bdry[k]'hk) := by simp [P']
    have hPeq : P'[i]'hiP = P'[k]'hkP := by rw [hPi, hPk, hEq]
    have hIdxEq : i = k := (hNodupP'.getElem_inj_iff).mp hPeq
    subst hIdxEq
    rfl
  let projTri : R3 × R3 × R3 → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    fun Δ => (projXY Δ.1, projXY Δ.2.1, projXY Δ.2.2)
  have hPcapEq : P_cap = D_cap.map projTri := by
    simp only [P_cap, D_cap, projTri, List.map_map]
    rfl
  have hD'Eq : D' = ⋃ Δ ∈ D_cap, triHull2D (projTri Δ) := by
    ext q
    simp only [D', hPcapEq, Set.mem_iUnion, List.mem_map]
    constructor
    · rintro ⟨_, ⟨Δ, hΔ, rfl⟩, hq⟩
      exact ⟨Δ, hΔ, hq⟩
    · rintro ⟨Δ, hΔ, hq⟩
      exact ⟨projTri Δ, ⟨Δ, hΔ, rfl⟩, hq⟩
  have hVertsMem : ∀ Δ ∈ D_cap, ∀ v ∈ surfTriVerts Δ, v ∈ V_bdry := by
    intro Δ hΔ v hv
    rcases List.mem_map.mp hΔ with ⟨τ, _, rfl⟩
    rcases hv with rfl | rfl | rfl <;> exact List.getElem_mem _
  have hDetPos : ∀ Δ ∈ D_cap,
      0 < det2D ((projTri Δ).2.1 - (projTri Δ).1) ((projTri Δ).2.2 - (projTri Δ).1) := by
    intro Δ hΔ
    apply hConf2D.2.1 (projTri Δ)
    rw [hPcapEq]
    exact List.mem_map_of_mem hΔ
  have hProjAdd : ∀ x y : R3, projXY (x + y) = projXY x + projXY y := by
    intro x y; ext <;> simp [projXY]
  have hProjSub : ∀ x y : R3, projXY (x - y) = projXY x - projXY y := by
    intro x y; ext <;> simp [projXY]
  have hProjSmul : ∀ (r : ℝ) (x : R3), projXY (r • x) = r • projXY x := by
    intro r x; ext <;> simp [projXY, smul_eq_mul]

  let cramerLin : R3 × R3 × R3 → ((ℝ × ℝ) →ₗ[ℝ] R3) := fun Δ =>
    let pa := projXY Δ.1
    let pb := projXY Δ.2.1
    let pc := projXY Δ.2.2
    let d := det2D (pb - pa) (pc - pa)
    { toFun := fun w =>
        (det2D w (pc - pa) / d) • (Δ.2.1 - Δ.1) +
        (det2D (pb - pa) w / d) • (Δ.2.2 - Δ.1)
      map_add' := fun w₁ w₂ => by
        have h1 : det2D (w₁ + w₂) (pc - pa) = det2D w₁ (pc - pa) + det2D w₂ (pc - pa) := by
          simp only [det2D, Prod.fst_add, Prod.snd_add]; ring
        have h2 : det2D (pb - pa) (w₁ + w₂) = det2D (pb - pa) w₁ + det2D (pb - pa) w₂ := by
          simp only [det2D, Prod.fst_add, Prod.snd_add]; ring
        rw [h1, h2, add_div, add_div, add_smul, add_smul]
        abel
      map_smul' := fun r w => by
        have h1 : det2D (r • w) (pc - pa) = r * det2D w (pc - pa) := by
          simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        have h2 : det2D (pb - pa) (r • w) = r * det2D (pb - pa) w := by
          simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        simp only [RingHom.id_apply]
        rw [h1, h2, mul_div_assoc, mul_div_assoc, mul_smul, mul_smul, smul_add] }
  let cramerAff : R3 × R3 × R3 → ((ℝ × ℝ) →ᵃ[ℝ] R3) := fun Δ =>
    AffineMap.mk' (fun q => cramerLin Δ (q - projXY Δ.1) + Δ.1) (cramerLin Δ) (projXY Δ.1) (by
      intro q
      simp [vsub_eq_sub, vadd_eq_add])
  have hCramerApply : ∀ (Δ : R3 × R3 × R3) (q : ℝ × ℝ),
      cramerAff Δ q = cramerLin Δ (q - projXY Δ.1) + Δ.1 := fun _ _ => rfl
  have hCramerCombo : ∀ (Δ : R3 × R3 × R3) (x y : ℝ × ℝ) (α β : ℝ),
      α + β = 1 → cramerAff Δ (α • x + β • y) = α • cramerAff Δ x + β • cramerAff Δ y := by
    intro Δ x y α β hαβ
    simp only [hCramerApply]
    have hsub : (α • x + β • y) - projXY Δ.1 = α • (x - projXY Δ.1) + β • (y - projXY Δ.1) := by
      calc (α • x + β • y) - projXY Δ.1
          = (α • x + β • y) - (α + β) • projXY Δ.1 := by rw [hαβ, one_smul]
        _ = α • (x - projXY Δ.1) + β • (y - projXY Δ.1) := by
            rw [add_smul, smul_sub, smul_sub]; abel
    calc cramerLin Δ ((α • x + β • y) - projXY Δ.1) + Δ.1
        = cramerLin Δ (α • (x - projXY Δ.1) + β • (y - projXY Δ.1)) + (α + β) • Δ.1 := by
            rw [hsub, hαβ, one_smul]
      _ = α • cramerLin Δ (x - projXY Δ.1) + β • cramerLin Δ (y - projXY Δ.1) +
            (α • Δ.1 + β • Δ.1) := by
            rw [map_add, map_smul, map_smul, add_smul]
      _ = α • (cramerLin Δ (x - projXY Δ.1) + Δ.1) +
            β • (cramerLin Δ (y - projXY Δ.1) + Δ.1) := by
            module
  have hCramerVerts : ∀ Δ : R3 × R3 × R3,
      det2D ((projTri Δ).2.1 - (projTri Δ).1) ((projTri Δ).2.2 - (projTri Δ).1) ≠ 0 →
      ∀ v ∈ surfTriVerts Δ, cramerAff Δ (projXY v) = v := by
    intro Δ hd v hv
    dsimp only [projTri] at hd
    rcases hv with rfl | rfl | rfl
    · simp [hCramerApply]
    · simp only [hCramerApply, cramerLin, LinearMap.coe_mk, AddHom.coe_mk]
      have h0 : det2D (projXY Δ.2.1 - projXY Δ.1) (projXY Δ.2.1 - projXY Δ.1) = 0 := by
        dsimp [det2D]; ring
      rw [div_self hd, h0, zero_div, one_smul, zero_smul, add_zero, sub_add_cancel]
    · simp only [hCramerApply, cramerLin, LinearMap.coe_mk, AddHom.coe_mk]
      have h0 : det2D (projXY Δ.2.2 - projXY Δ.1) (projXY Δ.2.2 - projXY Δ.1) = 0 := by
        dsimp [det2D]; ring
      rw [h0, zero_div, div_self hd, zero_smul, one_smul, zero_add, sub_add_cancel]
  have hCramerLeftInv : ∀ Δ : R3 × R3 × R3,
      det2D ((projTri Δ).2.1 - (projTri Δ).1) ((projTri Δ).2.2 - (projTri Δ).1) ≠ 0 →
      ∀ q : ℝ × ℝ, projXY (cramerAff Δ q) = q := by
    intro Δ hd q
    let pa := projXY Δ.1
    let pb := projXY Δ.2.1
    let pc := projXY Δ.2.2
    let d := det2D (pb - pa) (pc - pa)
    have hd' : d ≠ 0 := hd
    simp only [hCramerApply, cramerLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hProjAdd, hProjAdd, hProjSmul, hProjSmul, hProjSub, hProjSub]
    change ((det2D (q - pa) (pc - pa) / d) • (pb - pa) +
        (det2D (pb - pa) (q - pa) / d) • (pc - pa)) + pa = q
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      have h1 : det2D (q - pa) (pc - pa) * (pb.1 - pa.1) +
          det2D (pb - pa) (q - pa) * (pc.1 - pa.1) = (q.1 - pa.1) * d := by
        dsimp only [d, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      calc det2D (q - pa) (pc - pa) / d * (pb.1 - pa.1) +
            det2D (pb - pa) (q - pa) / d * (pc.1 - pa.1) + pa.1
          = (det2D (q - pa) (pc - pa) * (pb.1 - pa.1) +
              det2D (pb - pa) (q - pa) * (pc.1 - pa.1)) / d + pa.1 := by ring
        _ = (q.1 - pa.1) * d / d + pa.1 := by rw [h1]
        _ = q.1 := by rw [mul_div_cancel_right₀ _ hd', sub_add_cancel]
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      have h2 : det2D (q - pa) (pc - pa) * (pb.2 - pa.2) +
          det2D (pb - pa) (q - pa) * (pc.2 - pa.2) = (q.2 - pa.2) * d := by
        dsimp only [d, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      calc det2D (q - pa) (pc - pa) / d * (pb.2 - pa.2) +
            det2D (pb - pa) (q - pa) / d * (pc.2 - pa.2) + pa.2
          = (det2D (q - pa) (pc - pa) * (pb.2 - pa.2) +
              det2D (pb - pa) (q - pa) * (pc.2 - pa.2)) / d + pa.2 := by ring
        _ = (q.2 - pa.2) * d / d + pa.2 := by rw [h2]
        _ = q.2 := by rw [mul_div_cancel_right₀ _ hd', sub_add_cancel]
  have hCramerInj : ∀ Δ : R3 × R3 × R3,
      det2D ((projTri Δ).2.1 - (projTri Δ).1) ((projTri Δ).2.2 - (projTri Δ).1) ≠ 0 →
      Function.Injective (cramerAff Δ) :=
    fun Δ hd => Function.LeftInverse.injective (hCramerLeftInv Δ hd)
  have hCramerHull : ∀ Δ : R3 × R3 × R3,
      det2D ((projTri Δ).2.1 - (projTri Δ).1) ((projTri Δ).2.2 - (projTri Δ).1) ≠ 0 →
      cramerAff Δ '' triHull2D (projTri Δ) = surfTriHull Δ := by
    intro Δ hd
    have hv1 : cramerAff Δ (projXY Δ.1) = Δ.1 := hCramerVerts Δ hd Δ.1 (Or.inl rfl)
    have hv2 : cramerAff Δ (projXY Δ.2.1) = Δ.2.1 := hCramerVerts Δ hd Δ.2.1 (Or.inr (Or.inl rfl))
    have hv3 : cramerAff Δ (projXY Δ.2.2) = Δ.2.2 := hCramerVerts Δ hd Δ.2.2 (Or.inr (Or.inr rfl))
    unfold triHull2D surfTriHull surfTriVerts
    dsimp only [projTri]
    rw [(cramerAff Δ).image_convexHull, Set.image_insert_eq, Set.image_insert_eq,
        Set.image_singleton, hv1, hv2, hv3]
  have hCramerSeg : ∀ (Δ : R3 × R3 × R3) (p q : ℝ × ℝ),
      cramerAff Δ '' segment ℝ p q = segment ℝ (cramerAff Δ p) (cramerAff Δ q) := by
    intro Δ p q
    rw [← convexHull_pair, ← convexHull_pair, (cramerAff Δ).image_convexHull, Set.image_pair]
  have hCramerEdges : ∀ Δ : R3 × R3 × R3,
      det2D ((projTri Δ).2.1 - (projTri Δ).1) ((projTri Δ).2.2 - (projTri Δ).1) ≠ 0 →
      cramerAff Δ '' triEdges2D (projTri Δ) = surfTriEdges Δ := by
    intro Δ hd
    have hv1 : cramerAff Δ (projXY Δ.1) = Δ.1 := hCramerVerts Δ hd Δ.1 (Or.inl rfl)
    have hv2 : cramerAff Δ (projXY Δ.2.1) = Δ.2.1 := hCramerVerts Δ hd Δ.2.1 (Or.inr (Or.inl rfl))
    have hv3 : cramerAff Δ (projXY Δ.2.2) = Δ.2.2 := hCramerVerts Δ hd Δ.2.2 (Or.inr (Or.inr rfl))
    unfold triEdges2D surfTriEdges
    dsimp only [projTri]
    rw [Set.image_union, Set.image_union, hCramerSeg, hCramerSeg, hCramerSeg, hv1, hv2, hv3]
  have hCramerOpen : ∀ Δ : R3 × R3 × R3,
      det2D ((projTri Δ).2.1 - (projTri Δ).1) ((projTri Δ).2.2 - (projTri Δ).1) ≠ 0 →
      cramerAff Δ '' triInt2D (projTri Δ) = surfTriOpen Δ := by
    intro Δ hd
    unfold triInt2D surfTriOpen
    rw [Set.image_sdiff (hCramerInj Δ hd), hCramerHull Δ hd, hCramerEdges Δ hd]

  have hAgree : ∀ Δ₁ ∈ D_cap, ∀ Δ₂ ∈ D_cap,
      ∀ q ∈ triHull2D (projTri Δ₁) ∩ triHull2D (projTri Δ₂),
        cramerAff Δ₁ q = cramerAff Δ₂ q := by
    intro Δ₁ hΔ₁ Δ₂ hΔ₂ q hq
    have ht₁ : projTri Δ₁ ∈ P_cap := by rw [hPcapEq]; exact List.mem_map_of_mem hΔ₁
    have ht₂ : projTri Δ₂ ∈ P_cap := by rw [hPcapEq]; exact List.mem_map_of_mem hΔ₂
    have hd₁ : det2D ((projTri Δ₁).2.1 - (projTri Δ₁).1) ((projTri Δ₁).2.2 - (projTri Δ₁).1) ≠ 0 :=
      ne_of_gt (hDetPos Δ₁ hΔ₁)
    have hd₂ : det2D ((projTri Δ₂).2.1 - (projTri Δ₂).1) ((projTri Δ₂).2.2 - (projTri Δ₂).1) ≠ 0 :=
      ne_of_gt (hDetPos Δ₂ hΔ₂)
    rw [hConf2D.2.2.2 (projTri Δ₁) ht₁ (projTri Δ₂) ht₂] at hq
    let E : Set (ℝ × ℝ) := {x | cramerAff Δ₁ x = cramerAff Δ₂ x}
    have hSubE : ({(projTri Δ₁).1, (projTri Δ₁).2.1, (projTri Δ₁).2.2} : Set (ℝ × ℝ)) ∩
        {(projTri Δ₂).1, (projTri Δ₂).2.1, (projTri Δ₂).2.2} ⊆ E := by
      rintro p ⟨hp₁, hp₂⟩
      obtain ⟨v₁, hv₁, rfl⟩ : ∃ v₁ ∈ surfTriVerts Δ₁, projXY v₁ = p := by
        rcases hp₁ with rfl | rfl | rfl
        · exact ⟨Δ₁.1, Or.inl rfl, rfl⟩
        · exact ⟨Δ₁.2.1, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨Δ₁.2.2, Or.inr (Or.inr rfl), rfl⟩
      obtain ⟨v₂, hv₂, hp₂_eq⟩ : ∃ v₂ ∈ surfTriVerts Δ₂, projXY v₂ = projXY v₁ := by
        rcases hp₂ with hp | hp | hp
        · exact ⟨Δ₂.1, Or.inl rfl, hp.symm⟩
        · exact ⟨Δ₂.2.1, Or.inr (Or.inl rfl), hp.symm⟩
        · exact ⟨Δ₂.2.2, Or.inr (Or.inr rfl), hp.symm⟩
      have hv_eq : v₁ = v₂ :=
        hProjInjVerts v₁ (hVertsMem Δ₁ hΔ₁ v₁ hv₁) v₂ (hVertsMem Δ₂ hΔ₂ v₂ hv₂) hp₂_eq.symm
      change cramerAff Δ₁ (projXY v₁) = cramerAff Δ₂ (projXY v₁)
      rw [hCramerVerts Δ₁ hd₁ v₁ hv₁, hv_eq, hCramerVerts Δ₂ hd₂ v₂ hv₂]
    have hConvE : Convex ℝ E := by
      intro x hx y hy α β _ _ hαβ
      change cramerAff Δ₁ (α • x + β • y) = cramerAff Δ₂ (α • x + β • y)
      rw [hCramerCombo Δ₁ x y α β hαβ, hCramerCombo Δ₂ x y α β hαβ]
      have hx' : cramerAff Δ₁ x = cramerAff Δ₂ x := hx
      have hy' : cramerAff Δ₁ y = cramerAff Δ₂ y := hy
      rw [hx', hy']
    exact convexHull_min hSubE hConvE hq

  let pasteCramer : List (R3 × R3 × R3) → ℝ × ℝ → R3 := fun L =>
    L.foldr (fun Δ acc q => if q ∈ triHull2D (projTri Δ) then cramerAff Δ q else acc q) (fun _ => 0)
  let L_cap : ℝ × ℝ → R3 := pasteCramer D_cap
  have hEqOnList : ∀ L : List (R3 × R3 × R3), (∀ Δ ∈ L, Δ ∈ D_cap) →
      ∀ Δ ∈ L, Set.EqOn (pasteCramer L) (cramerAff Δ) (triHull2D (projTri Δ)) := by
    intro L
    induction L with
    | nil =>
      intro _ Δ hΔ
      nomatch hΔ
    | cons Δ₀ rest ih =>
      intro hSub Δ hΔ q hq
      change (if q ∈ triHull2D (projTri Δ₀) then cramerAff Δ₀ q else pasteCramer rest q) =
        cramerAff Δ q
      split_ifs with hq₀
      · exact hAgree Δ₀ (hSub Δ₀ List.mem_cons_self) Δ (hSub Δ hΔ) q ⟨hq₀, hq⟩
      · rcases List.mem_cons.mp hΔ with rfl | hΔ_rest
        · exact absurd hq hq₀
        · exact ih (fun x hx => hSub x (List.mem_cons_of_mem _ hx)) Δ hΔ_rest hq
  have hEqOn : ∀ Δ ∈ D_cap, Set.EqOn L_cap (cramerAff Δ) (triHull2D (projTri Δ)) :=
    hEqOnList D_cap (fun _ h => h)

  have hAffL : ∀ t ∈ P_cap, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] R3, Set.EqOn L_cap A (triHull2D t) := by
    intro t ht
    rw [hPcapEq] at ht
    rcases List.mem_map.mp ht with ⟨Δ, hΔ, rfl⟩
    exact ⟨cramerAff Δ, hEqOn Δ hΔ⟩

  have hLeftInvD' : ∀ q ∈ D', projXY (L_cap q) = q := by
    intro q hq
    rw [hD'Eq] at hq
    simp only [Set.mem_iUnion] at hq
    rcases hq with ⟨Δ, hΔ, hqΔ⟩
    rw [hEqOn Δ hΔ hqΔ]
    exact hCramerLeftInv Δ (ne_of_gt (hDetPos Δ hΔ)) q
  have hInjL : Set.InjOn L_cap D' := by
    intro q₁ hq₁ q₂ hq₂ hEq
    calc q₁ = projXY (L_cap q₁) := (hLeftInvD' q₁ hq₁).symm
      _ = projXY (L_cap q₂) := by rw [hEq]
      _ = q₂ := hLeftInvD' q₂ hq₂

  have hClosedTri2D : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D t) := by
    intro t
    have hFin : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)).Finite :=
      ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
    unfold triHull2D
    exact Set.Finite.isClosed_convexHull ℝ hFin
  have hContList : ∀ L : List (R3 × R3 × R3), (∀ Δ ∈ L, Δ ∈ D_cap) →
      IsClosed (⋃ Δ ∈ L, triHull2D (projTri Δ)) ∧
      ContinuousOn L_cap (⋃ Δ ∈ L, triHull2D (projTri Δ)) := by
    intro L
    induction L with
    | nil =>
      intro _
      simp [continuousOn_empty]
    | cons Δ₀ rest ih =>
      intro hSub
      have hU : (⋃ Δ ∈ Δ₀ :: rest, triHull2D (projTri Δ)) =
          triHull2D (projTri Δ₀) ∪ (⋃ Δ ∈ rest, triHull2D (projTri Δ)) := by
        ext q; simp
      rw [hU]
      obtain ⟨hClRest, hContRest⟩ := ih (fun x hx => hSub x (List.mem_cons_of_mem _ hx))
      have hCl₀ : IsClosed (triHull2D (projTri Δ₀)) := hClosedTri2D (projTri Δ₀)
      have hCont₀ : ContinuousOn L_cap (triHull2D (projTri Δ₀)) :=
        (cramerAff Δ₀).continuous_of_finiteDimensional.continuousOn.congr
          (hEqOn Δ₀ (hSub Δ₀ List.mem_cons_self))
      exact ⟨hCl₀.union hClRest, hCont₀.union_of_isClosed hContRest hCl₀ hClRest⟩
  have hContL : ContinuousOn L_cap D' := by
    rw [hD'Eq]
    exact (hContList D_cap (fun _ h => h)).2

  have hBdryLin : ∀ k : Fin V_bdry.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let next := (k.val + 1) % V_bdry.length
      have hn : next < V_bdry.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      L_cap ((1 - α) • projXY (V_bdry[k.val]'k.isLt) + α • projXY (V_bdry[next]'hn)) =
        (1 - α) • (V_bdry[k.val]'k.isLt) + α • (V_bdry[next]'hn) := by
    intro k α hα
    dsimp only
    let next := (k.val + 1) % V_bdry.length
    have hn : next < V_bdry.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
    let kn : Fin V_bdry.length := ⟨next, hn⟩
    obtain ⟨τ, hτ, hk_mem, hkn_mem⟩ := hBdryCov k
    let Δ_τ : R3 × R3 × R3 :=
      (V_bdry[τ.1.val]'τ.1.isLt, V_bdry[τ.2.1.val]'τ.2.1.isLt, V_bdry[τ.2.2.val]'τ.2.2.isLt)
    have hΔ_τ : Δ_τ ∈ D_cap := List.mem_map_of_mem hτ
    have hd_τ : det2D ((projTri Δ_τ).2.1 - (projTri Δ_τ).1)
        ((projTri Δ_τ).2.2 - (projTri Δ_τ).1) ≠ 0 := ne_of_gt (hDetPos Δ_τ hΔ_τ)
    have hvk : V_bdry[k.val]'k.isLt ∈ surfTriVerts Δ_τ := by
      rcases hk_mem with h | h | h
      · left; exact congrArg (fun idx : Fin V_bdry.length => V_bdry[idx.val]'idx.isLt) h
      · right; left; exact congrArg (fun idx : Fin V_bdry.length => V_bdry[idx.val]'idx.isLt) h
      · right; right; exact congrArg (fun idx : Fin V_bdry.length => V_bdry[idx.val]'idx.isLt) h
    have hvkn : V_bdry[next]'hn ∈ surfTriVerts Δ_τ := by
      have hkn_eq : V_bdry[next]'hn = V_bdry[kn.val]'kn.isLt := rfl
      rw [hkn_eq]
      rcases hkn_mem with h | h | h
      · left; exact congrArg (fun idx : Fin V_bdry.length => V_bdry[idx.val]'idx.isLt) h
      · right; left; exact congrArg (fun idx : Fin V_bdry.length => V_bdry[idx.val]'idx.isLt) h
      · right; right; exact congrArg (fun idx : Fin V_bdry.length => V_bdry[idx.val]'idx.isLt) h
    have hpk : projXY (V_bdry[k.val]'k.isLt) ∈ triHull2D (projTri Δ_τ) := by
      apply subset_convexHull ℝ
      rcases hvk with h | h | h
      · left; exact congrArg projXY h
      · right; left; exact congrArg projXY h
      · right; right; exact congrArg projXY h
    have hpkn : projXY (V_bdry[next]'hn) ∈ triHull2D (projTri Δ_τ) := by
      apply subset_convexHull ℝ
      rcases hvkn with h | h | h
      · left; exact congrArg projXY h
      · right; left; exact congrArg projXY h
      · right; right; exact congrArg projXY h
    have hq_mem : (1 - α) • projXY (V_bdry[k.val]'k.isLt) + α • projXY (V_bdry[next]'hn) ∈
        triHull2D (projTri Δ_τ) :=
      (convex_convexHull ℝ _) hpk hpkn (by linarith [hα.2]) hα.1 (by ring)
    rw [hEqOn Δ_τ hΔ_τ hq_mem,
        hCramerCombo Δ_τ _ _ (1 - α) α (by ring),
        hCramerVerts Δ_τ hd_τ _ hvk,
        hCramerVerts Δ_τ hd_τ _ hvkn]

  have hLcapHull : ∀ Δ ∈ D_cap, L_cap '' triHull2D (projTri Δ) = surfTriHull Δ := by
    intro Δ hΔ
    rw [(hEqOn Δ hΔ).image_eq, hCramerHull Δ (ne_of_gt (hDetPos Δ hΔ))]
  have hLcapOpen : ∀ Δ ∈ D_cap, L_cap '' triInt2D (projTri Δ) = surfTriOpen Δ := by
    intro Δ hΔ
    have hSub : triInt2D (projTri Δ) ⊆ triHull2D (projTri Δ) := Set.sdiff_subset
    rw [((hEqOn Δ hΔ).mono hSub).image_eq, hCramerOpen Δ (ne_of_gt (hDetPos Δ hΔ))]

  have hImgD' : L_cap '' D' = surfCarrier D_cap := by
    ext y
    simp only [hD'Eq, surfCarrier, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨q, ⟨Δ, hΔ, hq⟩, rfl⟩
      refine ⟨Δ, hΔ, ?_⟩
      rw [← hLcapHull Δ hΔ]
      exact Set.mem_image_of_mem _ hq
    · rintro ⟨Δ, hΔ, hy⟩
      rw [← hLcapHull Δ hΔ] at hy
      rcases hy with ⟨q, hq, rfl⟩
      exact ⟨q, ⟨Δ, hΔ, hq⟩, rfl⟩

  have hImgEdge : L_cap '' polyEdgeSet2D P' = plEdgeUnion V_bdry := by
    ext y
    simp only [polyEdgeSet2D, plEdgeUnion, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, ⟨i, hx⟩, rfl⟩
      have hk_lt : i.val < V_bdry.length := hLenP' ▸ i.isLt
      let k : Fin V_bdry.length := ⟨i.val, hk_lt⟩
      have hnV : (k.val + 1) % V_bdry.length < V_bdry.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      have hPi : P'[i.val]'i.isLt = projXY (V_bdry[k.val]'k.isLt) := by simp [P', k]
      have hPin : P'[(i.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          projXY (V_bdry[(k.val + 1) % V_bdry.length]'hnV) := by
        simp [P', k]
      rw [hPi, hPin, segment_eq_image] at hx
      rcases hx with ⟨α, hα, rfl⟩
      dsimp only
      rw [hBdryLin k α hα]
      refine ⟨k, ?_⟩
      rw [segment_eq_image]
      exact ⟨α, hα, rfl⟩
    · rintro ⟨k, hy⟩
      have hi_lt : k.val < P'.length := hLenP'.symm ▸ k.isLt
      let i : Fin P'.length := ⟨k.val, hi_lt⟩
      have hnV : (k.val + 1) % V_bdry.length < V_bdry.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      rw [segment_eq_image] at hy
      rcases hy with ⟨α, hα, rfl⟩
      dsimp only
      refine ⟨(1 - α) • projXY (V_bdry[k.val]'k.isLt) +
          α • projXY (V_bdry[(k.val + 1) % V_bdry.length]'hnV),
        ⟨i, ?_⟩, hBdryLin k α hα⟩
      have hPi : P'[i.val]'i.isLt = projXY (V_bdry[k.val]'k.isLt) := by simp [P', i]
      have hPin : P'[(i.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          projXY (V_bdry[(k.val + 1) % V_bdry.length]'hnV) := by
        simp [P', i]
      rw [hPi, hPin, segment_eq_image]
      exact ⟨α, hα, rfl⟩

  have hEdgeSubDcap : plEdgeUnion V_bdry ⊆ surfCarrier D_cap := by
    rw [← hImgEdge, ← hImgD']
    exact Set.image_mono hPT.2.2.2.1

  have hDcapNe : D_cap ≠ [] := by
    intro hNil
    apply hConf2D.1
    rw [hPcapEq, hNil, List.map_nil]
  have hNonColD : ∀ Δ ∈ D_cap, ¬ Collinear ℝ (surfTriVerts Δ) := by
    intro Δ hΔ hCol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol
    obtain ⟨p₀, v, hS⟩ := hCol
    obtain ⟨r₁, hr₁⟩ := hS Δ.1 (Or.inl rfl)
    obtain ⟨r₂, hr₂⟩ := hS Δ.2.1 (Or.inr (Or.inl rfl))
    obtain ⟨r₃, hr₃⟩ := hS Δ.2.2 (Or.inr (Or.inr rfl))
    rw [vadd_eq_add] at hr₁ hr₂ hr₃
    have hp₁ : projXY Δ.1 = r₁ • projXY v + projXY p₀ := by
      rw [hr₁, hProjAdd, hProjSmul]
    have hp₂ : projXY Δ.2.1 = r₂ • projXY v + projXY p₀ := by
      rw [hr₂, hProjAdd, hProjSmul]
    have hp₃ : projXY Δ.2.2 = r₃ • projXY v + projXY p₀ := by
      rw [hr₃, hProjAdd, hProjSmul]
    have hdet0 : det2D ((projTri Δ).2.1 - (projTri Δ).1)
        ((projTri Δ).2.2 - (projTri Δ).1) = 0 := by
      dsimp only [projTri]
      rw [hp₁, hp₂, hp₃]
      simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    linarith [hDetPos Δ hΔ]
  have hPairD : List.Pairwise (fun Δ₁ Δ₂ => Disjoint (surfTriOpen Δ₁) (surfTriOpen Δ₂)) D_cap := by
    have hPairP := List.pairwise_iff_getElem.mp hConf2D.2.2.1
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hiP : i < P_cap.length := by rw [hPcapEq, List.length_map]; exact hi
    have hjP : j < P_cap.length := by rw [hPcapEq, List.length_map]; exact hj
    have hP_i : P_cap[i]'hiP = projTri (D_cap[i]'hi) := by simp [hPcapEq]
    have hP_j : P_cap[j]'hjP = projTri (D_cap[j]'hj) := by simp [hPcapEq]
    have hΔ₁ : D_cap[i]'hi ∈ D_cap := List.getElem_mem hi
    have hΔ₂ : D_cap[j]'hj ∈ D_cap := List.getElem_mem hj
    have hD2 : Disjoint (triInt2D (projTri (D_cap[i]'hi))) (triInt2D (projTri (D_cap[j]'hj))) := by
      rw [← hP_i, ← hP_j]
      exact hPairP i j hiP hjP hij
    rw [← hLcapOpen _ hΔ₁, ← hLcapOpen _ hΔ₂, Set.disjoint_left]
    rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
    have hq₁D : q₁ ∈ D' := by
      rw [hD'Eq]; exact Set.mem_iUnion₂.mpr ⟨_, hΔ₁, hq₁.1⟩
    have hq₂D : q₂ ∈ D' := by
      rw [hD'Eq]; exact Set.mem_iUnion₂.mpr ⟨_, hΔ₂, hq₂.1⟩
    have hq_eq : q₁ = q₂ := hInjL hq₁D hq₂D hEq.symm
    exact Set.disjoint_left.mp hD2 hq₁ (hq_eq ▸ hq₂)
  have hInterD : ∀ Δ₁ ∈ D_cap, ∀ Δ₂ ∈ D_cap,
      surfTriHull Δ₁ ∩ surfTriHull Δ₂ = convexHull ℝ (surfTriVerts Δ₁ ∩ surfTriVerts Δ₂) := by
    intro Δ₁ hΔ₁ Δ₂ hΔ₂
    have ht₁ : projTri Δ₁ ∈ P_cap := by rw [hPcapEq]; exact List.mem_map_of_mem hΔ₁
    have ht₂ : projTri Δ₂ ∈ P_cap := by rw [hPcapEq]; exact List.mem_map_of_mem hΔ₂
    have hd₁ : det2D ((projTri Δ₁).2.1 - (projTri Δ₁).1) ((projTri Δ₁).2.2 - (projTri Δ₁).1) ≠ 0 :=
      ne_of_gt (hDetPos Δ₁ hΔ₁)
    have hSub₁ : triHull2D (projTri Δ₁) ⊆ D' := by
      intro q hq; rw [hD'Eq]; exact Set.mem_iUnion₂.mpr ⟨Δ₁, hΔ₁, hq⟩
    have hSub₂ : triHull2D (projTri Δ₂) ⊆ D' := by
      intro q hq; rw [hD'Eq]; exact Set.mem_iUnion₂.mpr ⟨Δ₂, hΔ₂, hq⟩
    let S₁ : Set (ℝ × ℝ) := {(projTri Δ₁).1, (projTri Δ₁).2.1, (projTri Δ₁).2.2}
    let S₂ : Set (ℝ × ℝ) := {(projTri Δ₂).1, (projTri Δ₂).2.1, (projTri Δ₂).2.2}
    have hHullSub : convexHull ℝ (S₁ ∩ S₂) ⊆ triHull2D (projTri Δ₁) :=
      convexHull_mono Set.inter_subset_left
    have hVertImg : cramerAff Δ₁ '' (S₁ ∩ S₂) = surfTriVerts Δ₁ ∩ surfTriVerts Δ₂ := by
      ext v
      constructor
      · rintro ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
        obtain ⟨u₁, hu₁, rfl⟩ : ∃ u₁ ∈ surfTriVerts Δ₁, projXY u₁ = p := by
          rcases hp₁ with rfl | rfl | rfl
          · exact ⟨Δ₁.1, Or.inl rfl, rfl⟩
          · exact ⟨Δ₁.2.1, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨Δ₁.2.2, Or.inr (Or.inr rfl), rfl⟩
        obtain ⟨u₂, hu₂, hp₂_eq⟩ : ∃ u₂ ∈ surfTriVerts Δ₂, projXY u₂ = projXY u₁ := by
          rcases hp₂ with hp | hp | hp
          · exact ⟨Δ₂.1, Or.inl rfl, hp.symm⟩
          · exact ⟨Δ₂.2.1, Or.inr (Or.inl rfl), hp.symm⟩
          · exact ⟨Δ₂.2.2, Or.inr (Or.inr rfl), hp.symm⟩
        have hu_eq : u₁ = u₂ :=
          hProjInjVerts u₁ (hVertsMem Δ₁ hΔ₁ u₁ hu₁) u₂ (hVertsMem Δ₂ hΔ₂ u₂ hu₂) hp₂_eq.symm
        rw [hCramerVerts Δ₁ hd₁ u₁ hu₁]
        exact ⟨hu₁, hu_eq ▸ hu₂⟩
      · rintro ⟨hv₁, hv₂⟩
        refine ⟨projXY v, ⟨?_, ?_⟩, hCramerVerts Δ₁ hd₁ v hv₁⟩
        · rcases hv₁ with rfl | rfl | rfl <;> simp [S₁, projTri]
        · rcases hv₂ with rfl | rfl | rfl <;> simp [S₂, projTri]
    rw [← hLcapHull Δ₁ hΔ₁, ← hLcapHull Δ₂ hΔ₂, ← hInjL.image_inter hSub₁ hSub₂,
        hConf2D.2.2.2 (projTri Δ₁) ht₁ (projTri Δ₂) ht₂,
        ((hEqOn Δ₁ hΔ₁).mono hHullSub).image_eq,
        (cramerAff Δ₁).image_convexHull, hVertImg]
  have hConfDcap : IsConformingTriList D_cap := ⟨hDcapNe, hNonColD, hPairD, hInterD⟩

  have hTriSubSegInter : ∀ (w v₁ v₂ : R3),
      ¬ Collinear ℝ ({w, v₁, v₂} : Set R3) →
      ∀ S : Set R3, S ⊆ ({w, v₁, v₂} : Set R3) →
        convexHull ℝ S ∩ segment ℝ v₁ v₂ = convexHull ℝ (S ∩ {v₁, v₂}) := by
    intro w v₁ v₂ hNonCol S hS
    let S₀ : Set R3 := S ∩ {v₁, v₂}
    apply Set.Subset.antisymm
    · rintro x ⟨hxS, hxSeg⟩
      by_cases hw : w ∈ S
      · have hSEq : S = insert w S₀ := by
          ext y
          constructor
          · intro hy
            rcases hS hy with rfl | hv₁ | hv₂
            · exact Or.inl rfl
            · exact Or.inr ⟨hy, Or.inl hv₁⟩
            · exact Or.inr ⟨hy, Or.inr hv₂⟩
          · rintro (rfl | hy₀)
            · exact hw
            · exact hy₀.1
        by_cases hS₀ : S₀.Nonempty
        · rw [hSEq, convexHull_insert hS₀, convexJoin_singleton_left] at hxS
          simp only [Set.mem_iUnion] at hxS
          rcases hxS with ⟨z, hz₀, hx_wz⟩
          rw [segment_eq_image₂] at hx_wz
          rcases hx_wz with ⟨⟨β, α⟩, ⟨hβ, hα, hβα⟩, hx_comb⟩
          dsimp only at hβ hα hβα hx_comb
          rcases eq_or_lt_of_le hβ with rfl | hβ_pos
          · have hα1 : α = 1 := by linarith
            subst hα1
            have hxz : z = x := by simpa using hx_comb
            exact hxz ▸ hz₀
          · exfalso
            have hz_seg : z ∈ segment ℝ v₁ v₂ := by
              rw [← convexHull_pair]
              exact convexHull_mono Set.inter_subset_right hz₀
            rw [segment_eq_image] at hxSeg hz_seg
            rcases hxSeg with ⟨t, _, hxt⟩
            rcases hz_seg with ⟨s, _, hzs⟩
            dsimp only at hxt hzs
            have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
            let μ : ℝ := (t - α * s) / β
            have hβw : β • (μ • (v₂ - v₁) + v₁) = β • w := by
              have h1 : β * μ = t - α * s := by
                dsimp only [μ]
                field_simp [hβ_ne]
              have hα' : β = 1 - α := by linarith
              calc β • (μ • (v₂ - v₁) + v₁)
                  = (β * μ) • (v₂ - v₁) + β • v₁ := by rw [smul_add, smul_smul]
                _ = (t - α * s) • (v₂ - v₁) + (1 - α) • v₁ := by rw [h1, hα']
                _ = ((1 - t) • v₁ + t • v₂) - α • ((1 - s) • v₁ + s • v₂) := by module
                _ = x - α • z := by rw [hxt, hzs]
                _ = (β • w + α • z) - α • z := by rw [← hx_comb]
                _ = β • w := by abel
            have hw_eq : w = μ • (v₂ - v₁) + v₁ := by
              calc w = β⁻¹ • (β • w) := (inv_smul_smul₀ hβ_ne w).symm
                _ = β⁻¹ • (β • (μ • (v₂ - v₁) + v₁)) := by rw [← hβw]
                _ = μ • (v₂ - v₁) + v₁ := inv_smul_smul₀ hβ_ne _
            apply hNonCol
            rw [collinear_iff_exists_forall_eq_smul_vadd]
            refine ⟨v₁, v₂ - v₁, ?_⟩
            rintro p (rfl | rfl | rfl)
            · exact ⟨μ, by simpa [vadd_eq_add] using hw_eq⟩
            · exact ⟨0, by simp⟩
            · exact ⟨1, by simp [vadd_eq_add]⟩
        · exfalso
          rw [Set.not_nonempty_iff_eq_empty] at hS₀
          have hSSing : S = {w} := by rw [hSEq, hS₀]; ext y; simp
          rw [hSSing, convexHull_singleton, Set.mem_singleton_iff] at hxS
          subst hxS
          rw [← convexHull_pair] at hxSeg
          exact hNonCol (collinear_insert_of_mem_affineSpan_pair
            (convexHull_subset_affineSpan _ hxSeg))
      · have hSub₀ : S ⊆ S₀ := by
          intro y hy
          refine ⟨hy, ?_⟩
          rcases hS hy with rfl | hv₁ | hv₂
          · exact absurd hy hw
          · exact Or.inl hv₁
          · exact Or.inr hv₂
        exact convexHull_mono hSub₀ hxS
    · refine Set.subset_inter (convexHull_mono Set.inter_subset_left) ?_
      rw [← convexHull_pair]
      exact convexHull_mono Set.inter_subset_right

  have hTriSegInter : ∀ t ∈ ear_v, ∀ j : Fin V_bdry.length,
      let jn : Fin V_bdry.length :=
        ⟨(j.val + 1) % V_bdry.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
      surfTriHull (V_bdry[t.1.val]'t.1.isLt, V_bdry[t.2.1.val]'t.2.1.isLt,
          V_bdry[t.2.2.val]'t.2.2.isLt) ∩
        segment ℝ (V_bdry[j.val]'j.isLt) (V_bdry[jn.val]'jn.isLt) =
      convexHull ℝ
        (({V_bdry[t.1.val]'t.1.isLt, V_bdry[t.2.1.val]'t.2.1.isLt,
            V_bdry[t.2.2.val]'t.2.2.isLt} : Set R3) ∩
         {V_bdry[j.val]'j.isLt, V_bdry[jn.val]'jn.isLt}) := by
    intro t ht j jn
    let Δ_t : R3 × R3 × R3 :=
      (V_bdry[t.1.val]'t.1.isLt, V_bdry[t.2.1.val]'t.2.1.isLt, V_bdry[t.2.2.val]'t.2.2.isLt)
    have hΔ_t : Δ_t ∈ D_cap := List.mem_map_of_mem ht
    let vj : R3 := V_bdry[j.val]'j.isLt
    let vjn : R3 := V_bdry[jn.val]'jn.isLt
    have hvj_ne : vj ≠ vjn := by
      intro hEq
      let j' : Fin P'.length := ⟨j.val, hLenP'.symm ▸ j.isLt⟩
      have hPj : P'[j'.val]'j'.isLt = projXY vj := by simp [P', j', vj]
      have hPjn : P'[(j'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j'.isLt)) =
          projXY vjn := by
        simp [P', j', jn, vjn]
      exact hSimp.2.1 j' (by rw [hPj, hPjn, hEq])
    obtain ⟨τ, hτ, hj_mem, hjn_mem⟩ := hBdryCov j
    let Δ_τ : R3 × R3 × R3 :=
      (V_bdry[τ.1.val]'τ.1.isLt, V_bdry[τ.2.1.val]'τ.2.1.isLt, V_bdry[τ.2.2.val]'τ.2.2.isLt)
    have hΔ_τ : Δ_τ ∈ D_cap := List.mem_map_of_mem hτ
    have hvj_τ : vj ∈ surfTriVerts Δ_τ := by
      rcases hj_mem with h | h | h
      · left; exact congrArg (fun idx : Fin V_bdry.length => V_bdry[idx.val]'idx.isLt) h
      · right; left; exact congrArg (fun idx : Fin V_bdry.length => V_bdry[idx.val]'idx.isLt) h
      · right; right; exact congrArg (fun idx : Fin V_bdry.length => V_bdry[idx.val]'idx.isLt) h
    have hvjn_τ : vjn ∈ surfTriVerts Δ_τ := by
      rcases hjn_mem with h | h | h
      · left; exact congrArg (fun idx : Fin V_bdry.length => V_bdry[idx.val]'idx.isLt) h
      · right; left; exact congrArg (fun idx : Fin V_bdry.length => V_bdry[idx.val]'idx.isLt) h
      · right; right; exact congrArg (fun idx : Fin V_bdry.length => V_bdry[idx.val]'idx.isLt) h
    have hSegSub : segment ℝ vj vjn ⊆ surfTriHull Δ_τ := by
      rw [← convexHull_pair]
      apply convexHull_mono
      rintro z (rfl | rfl)
      · exact hvj_τ
      · exact hvjn_τ
    obtain ⟨w, hPerm⟩ : ∃ w : R3, surfTriVerts Δ_τ = {w, vj, vjn} := by
      have hvj_or : vj = Δ_τ.1 ∨ vj = Δ_τ.2.1 ∨ vj = Δ_τ.2.2 := by
        simpa [surfTriVerts] using hvj_τ
      have hvjn_or : vjn = Δ_τ.1 ∨ vjn = Δ_τ.2.1 ∨ vjn = Δ_τ.2.2 := by
        simpa [surfTriVerts] using hvjn_τ
      rcases hvj_or with h1 | h2 | h3 <;> rcases hvjn_or with k1 | k2 | k3
      · exact absurd (h1.trans k1.symm) hvj_ne
      · exact ⟨Δ_τ.2.2, by ext z; simp [surfTriVerts, h1, k2]; tauto⟩
      · exact ⟨Δ_τ.2.1, by ext z; simp [surfTriVerts, h1, k3]; tauto⟩
      · exact ⟨Δ_τ.2.2, by ext z; simp [surfTriVerts, h2, k1]; tauto⟩
      · exact absurd (h2.trans k2.symm) hvj_ne
      · exact ⟨Δ_τ.1, by simp [surfTriVerts, h2, k3]⟩
      · exact ⟨Δ_τ.2.1, by ext z; simp [surfTriVerts, h3, k1]; tauto⟩
      · exact ⟨Δ_τ.1, by ext z; simp [surfTriVerts, h3, k2]; tauto⟩
      · exact absurd (h3.trans k3.symm) hvj_ne
    have hNonColW : ¬ Collinear ℝ ({w, vj, vjn} : Set R3) := by
      rw [← hPerm]
      exact hNonColD Δ_τ hΔ_τ
    have hInterEq : surfTriHull Δ_t ∩ segment ℝ vj vjn =
        (surfTriHull Δ_t ∩ surfTriHull Δ_τ) ∩ segment ℝ vj vjn := by
      ext z
      exact ⟨fun hz => ⟨⟨hz.1, hSegSub hz.2⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩
    have hSubW : surfTriVerts Δ_t ∩ surfTriVerts Δ_τ ⊆ ({w, vj, vjn} : Set R3) := by
      rw [← hPerm]
      exact Set.inter_subset_right
    have hSetSimpl : (surfTriVerts Δ_t ∩ surfTriVerts Δ_τ) ∩ {vj, vjn} =
        surfTriVerts Δ_t ∩ {vj, vjn} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hz; exact ⟨hz.1.1, hz.2⟩
      · rintro ⟨hzt, rfl | rfl⟩
        · exact ⟨⟨hzt, hvj_τ⟩, Or.inl rfl⟩
        · exact ⟨⟨hzt, hvjn_τ⟩, Or.inr rfl⟩
    change surfTriHull Δ_t ∩ segment ℝ vj vjn = convexHull ℝ (surfTriVerts Δ_t ∩ {vj, vjn})
    rw [hInterEq, hInterD Δ_t hΔ_t Δ_τ hΔ_τ,
        hTriSubSegInter w vj vjn hNonColW _ hSubW, hSetSimpl]

  exact ⟨hNodupV, L_cap, hContL, hInjL, hAffL, hBdryLin,
    hImgD', hImgEdge, hConfDcap, hEdgeSubDcap, hTriSegInter⟩


theorem parabola_homeo_open_interior_preconn : ∀ (Q : List (ℝ × ℝ))
      (tris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ : ℝ × ℝ → ℝ × ℝ),
      3 ≤ Q.length →
      ParabolaHomeoData Q tris uTris Φ →
      ((⋃ t ∈ tris, triHull2D t) \ polyEdgeSet2D Q).Nonempty ∧
      IsPreconnected ((⋃ t ∈ tris, triHull2D t) \ polyEdgeSet2D Q) :=
by
  intro Q tris uTris Φ hM3 hPara
  let M : ℕ := Q.length
  let C : List (ℝ × ℝ) := parabolaPoly M
  let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
  let D : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
  let c : ℕ → ℝ × ℝ := fun m => ((m : ℝ), (m : ℝ) ^ 2)
  rcases hPara with ⟨hLenU, hCovU, _, _, hBij, hEdgeImg, hCellAff, _⟩
  have hM_ge3 : 3 ≤ M := hM3
  have hCLen : C.length = M := by
    simp [C, parabolaPoly]
  have hCGet : ∀ (m : ℕ) (hm : m < C.length), C[m]'hm = c m := by
    intro m hm
    simp [C, parabolaPoly, c]
  have hMemC : ∀ p ∈ C, ∃ m < M, p = c m := by
    intro p hp
    obtain ⟨m, hm, hpm⟩ := List.mem_iff_getElem.mp hp
    exact ⟨m, hCLen ▸ hm, by rw [← hpm, hCGet m hm]⟩
  have hCMem : ∀ m < M, c m ∈ {p | p ∈ C} := by
    intro m hm
    have hmC : m < C.length := hCLen.symm ▸ hm
    change c m ∈ C
    rw [← hCGet m hmC]
    exact List.getElem_mem hmC
  let R : ℝ := ((M - 1 : ℕ) : ℝ)
  have hR2 : (2 : ℝ) ≤ R := by
    dsimp only [R]
    exact_mod_cast (show 2 ≤ M - 1 by omega)
  have hR_pos : 0 < R := by linarith
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  let L_i : ℕ → ℝ × ℝ → ℝ := fun i q =>
    q.2 - (2 * (i : ℝ) + 1) * q.1 + (i : ℝ) * ((i : ℝ) + 1)
  let L_top : ℝ × ℝ → ℝ := fun q => R * q.1 - q.2
  have hLi_aff : ∀ (i : ℕ) (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
      L_i i (a • x + b • y) = a * L_i i x + b * L_i i y := by
    intro i x y a b hab
    dsimp only [L_i]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    calc (a * x.2 + b * y.2) - (2 * (i : ℝ) + 1) * (a * x.1 + b * y.1) +
            (i : ℝ) * ((i : ℝ) + 1)
        = (a * x.2 + b * y.2) - (2 * (i : ℝ) + 1) * (a * x.1 + b * y.1) +
            (a + b) * ((i : ℝ) * ((i : ℝ) + 1)) := by rw [hab, one_mul]
      _ = a * (x.2 - (2 * (i : ℝ) + 1) * x.1 + (i : ℝ) * ((i : ℝ) + 1)) +
            b * (y.2 - (2 * (i : ℝ) + 1) * y.1 + (i : ℝ) * ((i : ℝ) + 1)) := by ring
  have hLtop_aff : ∀ (x y : ℝ × ℝ) (a b : ℝ),
      L_top (a • x + b • y) = a * L_top x + b * L_top y := by
    intro x y a b
    dsimp only [L_top]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hEpigraph : ∀ q ∈ convC, q.1 ^ 2 ≤ q.2 := by
    have hSub : {p | p ∈ C} ⊆ {q : ℝ × ℝ | q.1 ^ 2 ≤ q.2} := by
      intro p hp
      obtain ⟨m, _, rfl⟩ := hMemC p hp
      change (c m).1 ^ 2 ≤ (c m).2
      exact le_rfl
    have hConv : Convex ℝ {q : ℝ × ℝ | q.1 ^ 2 ≤ q.2} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hx hy ⊢
      have hdiff : 0 ≤ (a * x.1 ^ 2 + b * y.1 ^ 2) - (a * x.1 + b * y.1) ^ 2 := by
        calc (0 : ℝ)
            ≤ a * b * (x.1 - y.1) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
          _ = (a + b) * (a * x.1 ^ 2 + b * y.1 ^ 2) - (a * x.1 + b * y.1) ^ 2 := by ring
          _ = (a * x.1 ^ 2 + b * y.1 ^ 2) - (a * x.1 + b * y.1) ^ 2 := by rw [hab, one_mul]
      have hlin : a * x.1 ^ 2 + b * y.1 ^ 2 ≤ a * x.2 + b * y.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      linarith
    exact convexHull_min hSub hConv
  have hLi_nonneg : ∀ (i : ℕ), ∀ q ∈ convC, 0 ≤ L_i i q := by
    intro i
    have hSub : {p | p ∈ C} ⊆ {q : ℝ × ℝ | 0 ≤ L_i i q} := by
      intro p hp
      obtain ⟨m, _, rfl⟩ := hMemC p hp
      change 0 ≤ L_i i (c m)
      have hfac : L_i i (c m) = ((m : ℝ) - (i : ℝ)) * ((m : ℝ) - ((i : ℝ) + 1)) := by
        dsimp only [L_i, c]
        ring
      rw [hfac]
      rcases (by omega : m ≤ i ∨ i + 1 ≤ m) with hle | hge
      · have hm : (m : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hle
        nlinarith
      · have hm : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hge
        nlinarith
    have hConv : Convex ℝ {q : ℝ × ℝ | 0 ≤ L_i i q} := by
      intro x hx y hy a b ha hb hab
      change 0 ≤ L_i i (a • x + b • y)
      rw [hLi_aff i x y a b hab]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    exact convexHull_min hSub hConv
  have hLtop_nonneg : ∀ q ∈ convC, 0 ≤ L_top q := by
    have hSub : {p | p ∈ C} ⊆ {q : ℝ × ℝ | 0 ≤ L_top q} := by
      intro p hp
      obtain ⟨m, hm, rfl⟩ := hMemC p hp
      change 0 ≤ L_top (c m)
      have hm_le : m ≤ M - 1 := by omega
      have hmR : (m : ℝ) ≤ R := by
        dsimp only [R]
        exact Nat.cast_le.mpr hm_le
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      dsimp only [L_top, c]
      nlinarith
    have hConv : Convex ℝ {q : ℝ × ℝ | 0 ≤ L_top q} := by
      intro x hx y hy a b ha hb _hab
      change 0 ≤ L_top (a • x + b • y)
      rw [hLtop_aff x y a b]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    exact convexHull_min hSub hConv
  let S_int : Set (ℝ × ℝ) :=
    {q | q ∈ convC ∧ (∀ i : ℕ, i + 1 < M → 0 < L_i i q) ∧ 0 < L_top q}
  have hUC_eq : convC \ polyEdgeSet2D C = S_int := by
    ext q
    constructor
    · rintro ⟨hqC, hqNotE⟩
      have hqSq : q.1 ^ 2 ≤ q.2 := hEpigraph q hqC
      refine ⟨hqC, ?_, ?_⟩
      · intro i hi
        have hnn : 0 ≤ L_i i q := hLi_nonneg i q hqC
        by_contra hNotPos
        have hZero : L_i i q = 0 := by linarith
        have hq2 : q.2 = (2 * (i : ℝ) + 1) * q.1 - (i : ℝ) * ((i : ℝ) + 1) := by
          dsimp only [L_i] at hZero
          linarith
        let α : ℝ := q.1 - (i : ℝ)
        have hprod : α * (α - 1) ≤ 0 := by
          dsimp only [α]
          nlinarith
        have hα0 : 0 ≤ α := by
          by_contra hlt
          nlinarith
        have hα1 : α ≤ 1 := by
          by_contra hgt
          nlinarith
        have hComb : (1 - α) • c i + α • c (i + 1) = q := by
          ext
          · dsimp only [c, α]
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Nat.cast_add, Nat.cast_one]
            ring
          · dsimp only [c, α]
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Nat.cast_add, Nat.cast_one]
            calc (1 - (q.1 - (i : ℝ))) * (i : ℝ) ^ 2 + (q.1 - (i : ℝ)) * ((i : ℝ) + 1) ^ 2
                = (2 * (i : ℝ) + 1) * q.1 - (i : ℝ) * ((i : ℝ) + 1) := by ring
              _ = q.2 := hq2.symm
        have hSeg : q ∈ segment ℝ (c i) (c (i + 1)) := by
          rw [segment_eq_image]
          exact ⟨α, ⟨hα0, hα1⟩, hComb⟩
        apply hqNotE
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        have hiC : i < C.length := by rw [hCLen]; omega
        refine ⟨⟨i, hiC⟩, ?_⟩
        have h1 : C[i]'hiC = c i := hCGet i hiC
        have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiC)) =
            c ((i + 1) % C.length) := hCGet _ _
        rw [h1, h2]
        have hmod : (i + 1) % C.length = i + 1 := by
          rw [hCLen]
          exact Nat.mod_eq_of_lt hi
        rwa [hmod]
      · have hnn : 0 ≤ L_top q := hLtop_nonneg q hqC
        by_contra hNotPos
        have hZero : L_top q = 0 := by linarith
        have hq2 : q.2 = R * q.1 := by
          dsimp only [L_top] at hZero
          linarith
        have hprod : q.1 * (q.1 - R) ≤ 0 := by nlinarith
        have hq1_0 : 0 ≤ q.1 := by
          by_contra hlt
          nlinarith
        have hq1_R : q.1 ≤ R := by
          by_contra hgt
          nlinarith
        let α : ℝ := 1 - q.1 / R
        have hdiv0 : 0 ≤ q.1 / R := div_nonneg hq1_0 (le_of_lt hR_pos)
        have hdiv1 : q.1 / R ≤ 1 := (div_le_one hR_pos).mpr hq1_R
        have hα0 : 0 ≤ α := by dsimp only [α]; linarith
        have hα1 : α ≤ 1 := by dsimp only [α]; linarith
        have hComb : (1 - α) • c (M - 1) + α • c 0 = q := by
          have hc0_eq : c 0 = (0, 0) := by simp [c]
          have hcM1_eq : c (M - 1) = (R, R ^ 2) := rfl
          rw [hcM1_eq, hc0_eq]
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            dsimp only [α]
            field_simp [hR_ne]
            ring
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            calc (1 - α) * R ^ 2 + α * 0
                = R * q.1 := by
                    dsimp only [α]
                    field_simp [hR_ne]
                    ring
              _ = q.2 := hq2.symm
        have hSeg : q ∈ segment ℝ (c (M - 1)) (c 0) := by
          rw [segment_eq_image]
          exact ⟨α, ⟨hα0, hα1⟩, hComb⟩
        apply hqNotE
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        have hm1C : M - 1 < C.length := by rw [hCLen]; omega
        refine ⟨⟨M - 1, hm1C⟩, ?_⟩
        have h1 : C[M - 1]'hm1C = c (M - 1) := hCGet _ _
        have h2 : C[(M - 1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm1C)) =
            c ((M - 1 + 1) % C.length) := hCGet _ _
        rw [h1, h2]
        have hmod : (M - 1 + 1) % C.length = 0 := by
          rw [hCLen, show M - 1 + 1 = M by omega, Nat.mod_self]
        rwa [hmod]
    · rintro ⟨hqC, hLi_pos, hLtop_pos⟩
      refine ⟨hqC, ?_⟩
      intro hqE
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hqE
      rcases hqE with ⟨k, hqSeg⟩
      have h1 : C[k.val]'k.isLt = c k.val := hCGet _ _
      have h2 : C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          c ((k.val + 1) % C.length) := hCGet _ _
      have hmodC : (k.val + 1) % C.length = (k.val + 1) % M :=
        congrArg (fun n => (k.val + 1) % n) hCLen
      rw [h1, h2, hmodC, segment_eq_image] at hqSeg
      rcases hqSeg with ⟨α, _, hComb⟩
      dsimp only at hComb
      have hkM : k.val < M := hCLen ▸ k.isLt
      by_cases hk1 : k.val + 1 < M
      · rw [Nat.mod_eq_of_lt hk1] at hComb
        have h0a : L_i k.val (c k.val) = 0 := by
          dsimp only [L_i, c]
          ring
        have h0b : L_i k.val (c (k.val + 1)) = 0 := by
          dsimp only [L_i, c]
          push_cast
          ring
        have h0q : L_i k.val q = 0 := by
          rw [← hComb, hLi_aff k.val _ _ (1 - α) α (by ring), h0a, h0b]
          ring
        linarith [hLi_pos k.val hk1]
      · have hk_eq : k.val = M - 1 := by omega
        have hmod : (k.val + 1) % M = 0 := by
          rw [show k.val + 1 = M by omega, Nat.mod_self]
        rw [hmod, hk_eq] at hComb
        have h0a : L_top (c (M - 1)) = 0 := by
          dsimp only [L_top, c, R]
          ring
        have h0b : L_top (c 0) = 0 := by
          dsimp only [L_top, c]
          norm_num
        have h0q : L_top q = 0 := by
          rw [← hComb, hLtop_aff _ _ (1 - α) α, h0a, h0b]
          ring
        linarith
  have hNe_UC : (convC \ polyEdgeSet2D C).Nonempty := by
    have hc0 : c 0 ∈ convC := subset_convexHull ℝ {p | p ∈ C} (hCMem 0 (by omega))
    have hc1 : c 1 ∈ convC := subset_convexHull ℝ {p | p ∈ C} (hCMem 1 (by omega))
    have hc2 : c 2 ∈ convC := subset_convexHull ℝ {p | p ∈ C} (hCMem 2 (by omega))
    let m02 : ℝ × ℝ := (1 / 2 : ℝ) • c 0 + (1 / 2 : ℝ) • c 2
    let q_star : ℝ × ℝ := (1 / 2 : ℝ) • c 1 + (1 / 2 : ℝ) • m02
    have hm02 : m02 ∈ convC :=
      (convex_convexHull ℝ {p | p ∈ C}) hc0 hc2 (by norm_num) (by norm_num) (by norm_num)
    have hq_star_C : q_star ∈ convC :=
      (convex_convexHull ℝ {p | p ∈ C}) hc1 hm02 (by norm_num) (by norm_num) (by norm_num)
    have hq_eq : q_star = ((1 : ℝ), (3 / 2 : ℝ)) := by
      ext <;> simp [q_star, m02, c] <;> norm_num
    rw [hUC_eq]
    refine ⟨q_star, hq_star_C, ?_, ?_⟩
    · intro i _
      rw [hq_eq]
      dsimp only [L_i]
      nlinarith [sq_nonneg ((i : ℝ) - 1 / 2)]
    · rw [hq_eq]
      dsimp only [L_top]
      linarith [hR2]
  have hPre_UC : IsPreconnected (convC \ polyEdgeSet2D C) := by
    have hPosComb : ∀ {u v a b : ℝ}, 0 < u → 0 < v → 0 ≤ a → 0 ≤ b → a + b = 1 →
        0 < a * u + b * v := by
      intro u v a b hu hv ha hb hab
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]
        linarith
      · have hau : 0 < a * u := mul_pos ha_pos hu
        have hbv : 0 ≤ b * v := mul_nonneg hb (le_of_lt hv)
        linarith
    have hConvS : Convex ℝ S_int := by
      intro x hx y hy a b ha hb hab
      refine ⟨(convex_convexHull ℝ {p | p ∈ C}) hx.1 hy.1 ha hb hab, ?_, ?_⟩
      · intro i hi
        rw [hLi_aff i x y a b hab]
        exact hPosComb (hx.2.1 i hi) (hy.2.1 i hi) ha hb hab
      · rw [hLtop_aff x y a b]
        exact hPosComb hx.2.2 hy.2.2 ha hb hab
    rw [hUC_eq]
    exact hConvS.isPreconnected
  have hClosedTri : ∀ u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D u) := by
    intro u
    dsimp only [triHull2D]
    have hFin : ({u.1, u.2.1, u.2.2} : Set (ℝ × ℝ)).Finite :=
      ((Set.finite_singleton u.2.2).insert u.2.1).insert u.1
    exact (hFin.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hContTri : ∀ u ∈ uTris, ContinuousOn Φ (triHull2D u) := by
    intro u hu
    obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp hu
    let k : Fin tris.length := ⟨j, hLenU ▸ hj⟩
    obtain ⟨_, m00, m01, m10, m11, b0, b1, _, hAffEq⟩ := hCellAff k hj
    rw [hju] at hAffEq
    let f_aff : ℝ × ℝ → ℝ × ℝ := fun p =>
      (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)
    have hContF : Continuous f_aff :=
      (((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd)).add continuous_const).prodMk
      (((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd)).add continuous_const)
    exact hContF.continuousOn.congr (fun p hp => hAffEq p hp)
  have hUnionCont : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      IsClosed (⋃ w ∈ L, triHull2D w) ∧
      ((∀ w ∈ L, ContinuousOn Φ (triHull2D w)) → ContinuousOn Φ (⋃ w ∈ L, triHull2D w)) := by
    intro L
    induction L with
    | nil =>
      have hEmp : (⋃ w ∈ ([] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), triHull2D w) = ∅ := by
        simp
      rw [hEmp]
      exact ⟨isClosed_empty, fun _ => continuousOn_empty Φ⟩
    | cons w₀ rest ih =>
      have hCons : (⋃ w ∈ w₀ :: rest, triHull2D w) =
          triHull2D w₀ ∪ (⋃ w ∈ rest, triHull2D w) := by
        ext p
        simp
      rw [hCons]
      refine ⟨(hClosedTri w₀).union ih.1, fun hAll => ?_⟩
      exact ContinuousOn.union_of_isClosed
        (hAll w₀ List.mem_cons_self)
        (ih.2 (fun w hw => hAll w (List.mem_cons_of_mem w₀ hw)))
        (hClosedTri w₀) ih.1
  have hContΦ : ContinuousOn Φ convC := by
    dsimp only [convC, C, M]
    rw [← hCovU]
    exact (hUnionCont uTris).2 hContTri
  have hEdgeSub : polyEdgeSet2D C ⊆ convC := by
    simp only [polyEdgeSet2D]
    refine Set.iUnion_subset fun i => ?_
    exact segment_subset_convexHull
      (List.getElem_mem i.isLt)
      (List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
  have hImgOpen : Φ '' (convC \ polyEdgeSet2D C) = D \ polyEdgeSet2D Q := by
    rw [hBij.injOn.image_sdiff_subset hEdgeSub, hBij.image_eq, hEdgeImg]
  refine ⟨?_, ?_⟩
  · change (D \ polyEdgeSet2D Q).Nonempty
    rw [← hImgOpen]
    exact hNe_UC.image Φ
  · change IsPreconnected (D \ polyEdgeSet2D Q)
    rw [← hImgOpen]
    exact hPre_UC.image Φ (hContΦ.mono Set.sdiff_subset)


theorem perturbed_ear_cap_param_and_interior_preconn : ∀ (hWind : WindingEngineSpec),
      (∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
        ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
          PolyTriangulationData Q ε tris ∧
          (ε = 1 →
            ∃ (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
              ParabolaHomeoData Q tris uTris Φ)) →
      ∀ (P : List (ℝ × ℝ))
        (ear_idx : List (Fin P.length × Fin P.length × Fin P.length))
        (rk : Fin P.length → ℕ),
        IsSimplePoly2D P →
        EarShellSpec P ear_idx rk →
        ∃ r_2d : ℝ, 0 < r_2d ∧
          ∀ (V_bdry : List R3) (hLen : V_bdry.length = P.length),
            (∀ k : Fin V_bdry.length,
              ‖projXY (V_bdry[k.val]'k.isLt) - P[k.val]'(hLen ▸ k.isLt)‖ < r_2d) →
            let ear_v := ear_idx.map (castTriIdx (le_of_eq hLen.symm))
            let D_cap := ear_v.map (fun t =>
              (V_bdry[t.1.val]'t.1.isLt, V_bdry[t.2.1.val]'t.2.1.isLt, V_bdry[t.2.2.val]'t.2.2.isLt))
            V_bdry.Nodup ∧
            SegmentSimple V_bdry ∧
            Has2DCapParam V_bdry D_cap ∧
            IsConformingTriList D_cap ∧
            plEdgeUnion V_bdry ⊆ surfCarrier D_cap ∧
            (surfCarrier D_cap \ plEdgeUnion V_bdry).Nonempty ∧
            IsPreconnected (surfCarrier D_cap \ plEdgeUnion V_bdry) ∧
            (∀ t ∈ ear_v, ∀ j : Fin V_bdry.length,
              let jn : Fin V_bdry.length :=
                ⟨(j.val + 1) % V_bdry.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
              surfTriHull (V_bdry[t.1.val]'t.1.isLt, V_bdry[t.2.1.val]'t.2.1.isLt,
                  V_bdry[t.2.2.val]'t.2.2.isLt) ∩
                segment ℝ (V_bdry[j.val]'j.isLt) (V_bdry[jn.val]'jn.isLt) =
              convexHull ℝ
                (({V_bdry[t.1.val]'t.1.isLt, V_bdry[t.2.1.val]'t.2.1.isLt,
                    V_bdry[t.2.2.val]'t.2.2.isLt} : Set R3) ∩
                 {V_bdry[j.val]'j.isLt, V_bdry[jn.val]'jn.isLt})) :=
by
  intro hWind hMeisters P ear_idx rk hSimpP hEar
  have hP3 : 3 ≤ P.length := hSimpP.1
  have hPpos : 0 < P.length := by omega
  have hEarLen : ear_idx.length + 2 = P.length := hEar.1
  have hPT₀ : PolyTriangulationData P 1 (ear_idx.map (eval2DTri P)) := hEar.2.1
  have hConf₀ : IsConforming2DTriList (ear_idx.map (eval2DTri P)) := hEar.2.2.1
  have hWRayP : ∀ x : ℝ × ℝ, wRay P x = 0 ∨ wRay P x = 1 := hPT₀.2.2.2.2.2 rfl

  
  obtain ⟨intEdges, hIntNodup, hIntNonAdj, hIntIn, hIntDisj, hFinish⟩ :=
    ear_shell_combinatorial_dir_edges hWind P ear_idx hSimpP hEarLen hPT₀ hConf₀ hPpos
  have hTriEx : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q ε tris := by
    intro Q hQ
    obtain ⟨ε, tris, hPT, _⟩ := hMeisters Q hQ
    exact ⟨ε, tris, hPT⟩
  have hChordBound : intEdges.length + 3 ≤ P.length :=
    noncrossing_interior_chords_bound hWind hTriEx P intEdges
      hSimpP hWRayP hIntNodup hIntNonAdj hIntIn hIntDisj
  obtain ⟨hEarNe, hVertCovP, hBdryCovP, hDirNodupP, hDirPermP⟩ := hFinish hChordBound

  
  have hDetP : ∀ τ ∈ ear_idx,
      0 < det2D (P[τ.2.1.val]'τ.2.1.isLt - P[τ.1.val]'τ.1.isLt)
                (P[τ.2.2.val]'τ.2.2.isLt - P[τ.1.val]'τ.1.isLt) := by
    intro τ hτ
    exact hConf₀.2.1 (eval2DTri P τ) (List.mem_map_of_mem hτ)
  obtain ⟨r_2d, hr_pos, hPert⟩ :=
    perturbed_poly2d_simple_and_pos_det P ear_idx hSimpP hDetP

  refine ⟨r_2d, hr_pos, ?_⟩
  intro V_bdry hLen hBound ear_v D_cap
  obtain ⟨hSimpP', hSegSimp, hDetV⟩ := hPert V_bdry hLen hBound

  
  have hVpos : 0 < V_bdry.length := by omega
  let P' : List (ℝ × ℝ) := V_bdry.map projXY
  have hLenP'V : P'.length = V_bdry.length := List.length_map _
  have hLenP'P : P'.length = P.length := hLenP'V.trans hLen
  let eIdx : Fin P.length ≃ Fin V_bdry.length := {
    toFun := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (le_of_eq hLen.symm)⟩
    invFun := fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt (le_of_eq hLen)⟩
    left_inv := fun _ => Fin.ext rfl
    right_inv := fun _ => Fin.ext rfl
  }
  let pairMap : Fin P.length × Fin P.length → Fin V_bdry.length × Fin V_bdry.length :=
    fun e => (eIdx e.1, eIdx e.2)
  have hInjPair : Function.Injective pairMap := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
    exact Prod.ext (eIdx.injective (congrArg Prod.fst hEq))
                   (eIdx.injective (congrArg Prod.snd hEq))

  let V_fn : Fin V_bdry.length → ℝ × ℝ := fun k => projXY (V_bdry[k.val]'k.isLt)
  let bdryIdxP : ℕ → Fin P.length := fun r => ⟨r % P.length, Nat.mod_lt r hPpos⟩
  let bdryIdxV : ℕ → Fin V_bdry.length := fun r => ⟨r % V_bdry.length, Nat.mod_lt r hVpos⟩
  let intEdges_v : List (Fin V_bdry.length × Fin V_bdry.length) := intEdges.map pairMap

  have hEarVNe : ear_v ≠ [] := by
    intro hNil
    dsimp only [ear_v] at hNil
    cases hEq : ear_idx with
    | nil => exact hEarNe hEq
    | cons _ _ => rw [hEq] at hNil; cases hNil

  have hDetV_sigma : ∀ τ ∈ ear_v,
      0 < ((1 : ℤ) : ℝ) * det2D (V_fn τ.2.1 - V_fn τ.1) (V_fn τ.2.2 - V_fn τ.1) := by
    intro τ hτ
    simpa only [Int.cast_one, one_mul] using hDetV τ hτ

  have hVertCovV : ∀ α : Fin V_bdry.length, ∃ τ ∈ ear_v,
      α = τ.1 ∨ α = τ.2.1 ∨ α = τ.2.2 := by
    intro α
    obtain ⟨τ, hτ, hMem⟩ := hVertCovP (eIdx.symm α)
    refine ⟨castTriIdx (le_of_eq hLen.symm) τ, List.mem_map_of_mem hτ, ?_⟩
    change α = eIdx τ.1 ∨ α = eIdx τ.2.1 ∨ α = eIdx τ.2.2
    rcases hMem with h1 | h2 | h3
    · left; simpa only [Equiv.apply_symm_apply] using congrArg eIdx h1
    · right; left; simpa only [Equiv.apply_symm_apply] using congrArg eIdx h2
    · right; right; simpa only [Equiv.apply_symm_apply] using congrArg eIdx h3

  have hBdryCovV : ∀ j : Fin V_bdry.length,
      let jn : Fin V_bdry.length :=
        ⟨(j.val + 1) % V_bdry.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
      ∃ τ ∈ ear_v,
        (j = τ.1 ∨ j = τ.2.1 ∨ j = τ.2.2) ∧
        (jn = τ.1 ∨ jn = τ.2.1 ∨ jn = τ.2.2) := by
    intro j jn
    let jP : Fin P.length := eIdx.symm j
    let jnP : Fin P.length := ⟨(jP.val + 1) % P.length, Nat.mod_lt _ hPpos⟩
    let jv : ℕ := j.val
    have hjnEq : eIdx jnP = jn := by
      apply Fin.ext
      change (jv + 1) % P.length = (jv + 1) % V_bdry.length
      exact congrArg (fun n => (jv + 1) % n) hLen.symm
    obtain ⟨τ, hτ, hMemJ, hMemJn⟩ := hBdryCovP jP
    refine ⟨castTriIdx (le_of_eq hLen.symm) τ, List.mem_map_of_mem hτ, ?_, ?_⟩
    · change j = eIdx τ.1 ∨ j = eIdx τ.2.1 ∨ j = eIdx τ.2.2
      rcases hMemJ with h1 | h2 | h3
      · left; simpa only [jP, Equiv.apply_symm_apply] using congrArg eIdx h1
      · right; left; simpa only [jP, Equiv.apply_symm_apply] using congrArg eIdx h2
      · right; right; simpa only [jP, Equiv.apply_symm_apply] using congrArg eIdx h3
    · change jn = eIdx τ.1 ∨ jn = eIdx τ.2.1 ∨ jn = eIdx τ.2.2
      rcases hMemJn with h1 | h2 | h3
      · left; rw [← hjnEq]; exact congrArg eIdx h1
      · right; left; rw [← hjnEq]; exact congrArg eIdx h2
      · right; right; rw [← hjnEq]; exact congrArg eIdx h3

  have hBdryV_match : ∀ r : Fin P'.length, V_fn (bdryIdxV r.val) = P'[r.val]'r.isLt := by
    intro r
    have hrV : r.val < V_bdry.length := hLenP'V ▸ r.isLt
    have hMod : bdryIdxV r.val = ⟨r.val, hrV⟩ := Fin.ext (Nat.mod_eq_of_lt hrV)
    rw [hMod]
    simp [V_fn, P']

  have hFlatCast : ∀ L : List (Fin P.length × Fin P.length × Fin P.length),
      (L.map (castTriIdx (le_of_eq hLen.symm))).flatMap
        (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) =
      (L.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])).map pairMap := by
    intro L
    induction L with
    | nil => rfl
    | cons τ rest ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, List.map_nil, ih]
      rfl

  have hDirMap : ear_v.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) =
      (ear_idx.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])).map pairMap :=
    hFlatCast ear_idx

  have hBdryIdxEq : ∀ r : ℕ, eIdx (bdryIdxP r) = bdryIdxV r := by
    intro r
    apply Fin.ext
    change r % P.length = r % V_bdry.length
    exact congrArg (fun n => r % n) hLen.symm

  have hBdryMap : ((List.range P'.length).map (fun r =>
      (bdryIdxV r, bdryIdxV ((r + 1) % P'.length)))) =
    ((List.range P.length).map (fun r =>
      (bdryIdxP r, bdryIdxP ((r + 1) % P.length)))).map pairMap := by
    rw [hLenP'P, List.map_map]
    apply List.map_congr_left
    intro r _
    exact Prod.ext (hBdryIdxEq r).symm (hBdryIdxEq ((r + 1) % P.length)).symm

  have hSwapMap : intEdges_v.map Prod.swap = (intEdges.map Prod.swap).map pairMap := by
    dsimp only [intEdges_v]
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    rintro ⟨a, b⟩ _
    rfl

  have hDirEdgesV :
      let dirEdges := ear_v.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
      let bdryEdges := (List.range P'.length).map (fun r =>
        (bdryIdxV r, bdryIdxV ((r + 1) % P'.length)))
      dirEdges.Nodup ∧ dirEdges.Perm (bdryEdges ++ intEdges_v ++ intEdges_v.map Prod.swap) := by
    dsimp only
    rw [hDirMap, hBdryMap, hSwapMap]
    have hRhsEq :
        ((List.range P.length).map (fun r => (bdryIdxP r, bdryIdxP ((r + 1) % P.length)))).map pairMap ++
          intEdges_v ++ (intEdges.map Prod.swap).map pairMap =
        (((List.range P.length).map (fun r => (bdryIdxP r, bdryIdxP ((r + 1) % P.length)))) ++
          intEdges ++ intEdges.map Prod.swap).map pairMap := by
      dsimp only [intEdges_v]
      rw [List.map_append, List.map_append]
    rw [hRhsEq]
    exact ⟨List.Nodup.map hInjPair hDirNodupP, (List.map_perm_map_iff hInjPair).mpr hDirPermP⟩

  
  obtain ⟨⟨hWRay_off, ⟨x₀, hx₀_not, hx₀_1⟩⟩, hInjV, _, hPairV, hUnionDisk, hInterV⟩ :=
    indexed_tri_mesh_winding_conforming.2.2 V_bdry.length V_fn 1 P' bdryIdxV ear_v intEdges_v
      (Or.inl rfl) hSimpP' hEarVNe hDetV_sigma hVertCovV hBdryV_match hDirEdgesV

  have hP'_ofFn : P' = List.ofFn V_fn := by
    apply List.ext_getElem
    · simp [P']
    · intro i hi₁ hi₂
      simp [P', V_fn]
  have hNodupP' : P'.Nodup := by
    rw [hP'_ofFn]
    exact List.nodup_ofFn.mpr hInjV

  obtain ⟨ε_M, tris_M, hPT_M, hPara_fn⟩ := hMeisters P' hSimpP'
  have hεM1 : ε_M = 1 := by
    have h0ε : wRay P' x₀ = 0 ∨ wRay P' x₀ = ε_M := (hPT_M.2.2.2.2.1 x₀ hx₀_not).2
    omega
  have hWRay_all : ∀ x : ℝ × ℝ, wRay P' x = 0 ∨ wRay P' x = 1 := hPT_M.2.2.2.2.2 hεM1
  obtain ⟨uTris, Φ, hPara⟩ := hPara_fn hεM1

  
  let P_cap := ear_v.map (fun t =>
    (projXY (V_bdry[t.1.val]'t.1.isLt),
     projXY (V_bdry[t.2.1.val]'t.2.1.isLt),
     projXY (V_bdry[t.2.2.val]'t.2.2.isLt)))
  let D' : Set (ℝ × ℝ) := ⋃ t ∈ P_cap, triHull2D t

  have hPcapNe : P_cap ≠ [] := by
    intro hNil
    dsimp only [P_cap] at hNil
    cases hEq : ear_v with
    | nil => exact hEarVNe hEq
    | cons _ _ => rw [hEq] at hNil; cases hNil
  have hPcapDet : ∀ t ∈ P_cap, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨τ, hτ, rfl⟩
    exact hDetV τ hτ
  have hPcapPair : List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) P_cap :=
    List.pairwise_map.mpr hPairV
  have hPcapInter : ∀ t₁ ∈ P_cap, ∀ t₂ ∈ P_cap,
      triHull2D t₁ ∩ triHull2D t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
    intro t₁ ht₁ t₂ ht₂
    rcases List.mem_map.mp ht₁ with ⟨τ₁, hτ₁, rfl⟩
    rcases List.mem_map.mp ht₂ with ⟨τ₂, hτ₂, rfl⟩
    have hRaw := hInterV τ₁ hτ₁ τ₂ hτ₂
    rw [Set.image_inter hInjV] at hRaw
    simpa only [V_fn, Set.image_insert_eq, Set.image_singleton] using hRaw
  have hConfPcap : IsConforming2DTriList P_cap :=
    ⟨hPcapNe, hPcapDet, hPcapPair, hPcapInter⟩

  have hD'_eq_disk : D' = jordanDisk2D P' := by
    rw [← hUnionDisk]
    ext x
    simp only [D', P_cap, V_fn, Set.mem_iUnion, List.mem_map]
    constructor
    · rintro ⟨_, ⟨τ, hτ, rfl⟩, hx⟩
      exact ⟨τ, hτ, hx⟩
    · rintro ⟨τ, hτ, hx⟩
      exact ⟨_, ⟨τ, hτ, rfl⟩, hx⟩

  have hPTPcap : PolyTriangulationData P' 1 P_cap := by
    refine ⟨Or.inl rfl, ?_, hPcapPair, ?_, ?_, fun _ => hWRay_all⟩
    · intro t ht
      rcases List.mem_map.mp ht with ⟨τ, hτ, rfl⟩
      refine ⟨List.mem_map_of_mem (List.getElem_mem τ.1.isLt),
              List.mem_map_of_mem (List.getElem_mem τ.2.1.isLt),
              List.mem_map_of_mem (List.getElem_mem τ.2.2.isLt), ?_⟩
      simpa only [Int.cast_one, one_mul] using hDetV τ hτ
    · change polyEdgeSet2D P' ⊆ D'
      rw [hD'_eq_disk]
      exact Set.subset_union_left
    · intro x hx
      refine ⟨?_, hWRay_off x hx⟩
      change x ∈ D' ↔ wRay P' x = 1
      rw [hD'_eq_disk]
      simp only [jordanDisk2D, jordanInt2D, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (hEdge | ⟨_, hwNe0⟩)
        · exact absurd hEdge hx
        · rcases hWRay_off x hx with hw0 | hw1
          · exact absurd hw0 hwNe0
          · exact hw1
      · intro hw1
        exact Or.inr ⟨hx, by omega⟩

  
  obtain ⟨hNodupV, L_cap, hContL, hInjL, hAffL, hBdryLinL,
      hImgD', hImgEdge, hConfDcap, hEdgeSubDcap, hTriSegInter⟩ :=
    cap_2d_cramer_lift_and_3d_conforming V_bdry ear_v
      hSimpP' hNodupP' hConfPcap hPTPcap hBdryCovV

  have hCapParam : Has2DCapParam V_bdry D_cap :=
    ⟨hSimpP', P_cap, L_cap, hConfPcap, hPTPcap, hContL, hInjL, hAffL, hBdryLinL, hImgD'⟩

  obtain ⟨hNe_DM, hPre_DM⟩ :=
    parabola_homeo_open_interior_preconn P' tris_M uTris Φ hSimpP'.1 hPara

  have hEqOpen2D : D' \ polyEdgeSet2D P' = (⋃ t ∈ tris_M, triHull2D t) \ polyEdgeSet2D P' := by
    ext x
    simp only [Set.mem_sdiff]
    constructor
    · rintro ⟨hxD, hxNot⟩
      have hw1 : wRay P' x = 1 := ((hPTPcap.2.2.2.2.1 x hxNot).1).mp hxD
      have hwM : wRay P' x = ε_M := hεM1 ▸ hw1
      exact ⟨((hPT_M.2.2.2.2.1 x hxNot).1).mpr hwM, hxNot⟩
    · rintro ⟨hxM, hxNot⟩
      have hwM : wRay P' x = ε_M := ((hPT_M.2.2.2.2.1 x hxNot).1).mp hxM
      have hw1 : wRay P' x = 1 := hεM1 ▸ hwM
      exact ⟨((hPTPcap.2.2.2.2.1 x hxNot).1).mpr hw1, hxNot⟩

  have hImgOpen : L_cap '' (D' \ polyEdgeSet2D P') = surfCarrier D_cap \ plEdgeUnion V_bdry := by
    rw [← hImgD', ← hImgEdge]
    apply Set.Subset.antisymm
    · rintro y ⟨x, ⟨hxD, hxNotE⟩, rfl⟩
      refine ⟨Set.mem_image_of_mem _ hxD, ?_⟩
      rintro ⟨x', hx'E, hEq⟩
      have hx'D : x' ∈ D' := hPTPcap.2.2.2.1 hx'E
      have hxx' : x = x' := hInjL hxD hx'D hEq.symm
      exact hxNotE (hxx' ▸ hx'E)
    · rintro y ⟨⟨x, hxD, rfl⟩, hyNot⟩
      exact ⟨x, ⟨hxD, fun hxE => hyNot (Set.mem_image_of_mem _ hxE)⟩, rfl⟩

  have hNe3D : (surfCarrier D_cap \ plEdgeUnion V_bdry).Nonempty := by
    rw [← hImgOpen, hEqOpen2D]
    exact hNe_DM.image L_cap

  have hPre3D : IsPreconnected (surfCarrier D_cap \ plEdgeUnion V_bdry) := by
    rw [← hImgOpen]
    have hPreD' : IsPreconnected (D' \ polyEdgeSet2D P') := by
      rwa [hEqOpen2D]
    exact hPreD'.image L_cap (hContL.mono Set.sdiff_subset)

  exact ⟨hNodupV, hSegSimp, hCapParam, hConfDcap, hEdgeSubDcap, hNe3D, hPre3D, hTriSegInter⟩


theorem conforming_tri_dir_edges_twin_and_bdry_bound (P : List (ℝ × ℝ))
    (ear_idx : List (Fin P.length × Fin P.length × Fin P.length))
    (hSimp : IsSimplePoly2D P)
    (hPT : PolyTriangulationData P 1 (ear_idx.map (eval2DTri P)))
    (hConf : IsConforming2DTriList (ear_idx.map (eval2DTri P)))
    (hOffBall : ∀ m ∉ polyEdgeSet2D P,
      ∃ r : ℝ, 0 < r ∧ Disjoint (Metric.ball m r) (polyEdgeSet2D P) ∧
        ∀ y ∈ Metric.ball m r, wRay P y = wRay P m)
    (hVertInc : ∀ i k : Fin P.length,
      P[i.val]'i.isLt ∈
        segment ℝ (P[k.val]'k.isLt)
          (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ↔
        (i.val = k.val ∨ i.val = (k.val + 1) % P.length))
    (hP_inj : ∀ i j : Fin P.length, P[i.val]'i.isLt = P[j.val]'j.isLt → i = j)
    (hOpenJump : ∀ k : Fin P.length, ∀ s₀ ∈ Set.Ioo (0 : ℝ) 1,
      let a := P[k.val]'k.isLt
      let b := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let p₀ := (1 - s₀) • a + s₀ • b
      let nL := (-(b.2 - a.2), b.1 - a.1)
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
        p₀ + η • nL ∉ polyEdgeSet2D P ∧
        p₀ - η • nL ∉ polyEdgeSet2D P ∧
        wRay P (p₀ + η • nL) - wRay P (p₀ - η • nL) = 1) :
    (∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ S₁ S₂ : Set (ℝ × ℝ),
        S₁ ⊆ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
        S₂ ⊆ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
        convexHull ℝ S₁ ∩ convexHull ℝ S₂ = convexHull ℝ (S₁ ∩ S₂)) ∧
    ∃ (B_dir intEdges : List (Fin P.length × Fin P.length)),
      3 * ear_idx.length = B_dir.length + 2 * intEdges.length ∧
      B_dir.Nodup ∧
      (B_dir.map Prod.fst).Nodup ∧
      (∀ e ∈ B_dir,
        (∃ τ ∈ ear_idx,
          (e.1 = τ.1 ∨ e.1 = τ.2.1 ∨ e.1 = τ.2.2) ∧
          (e.2 = τ.1 ∨ e.2 = τ.2.1 ∨ e.2 = τ.2.2)) ∧
        ∃ lam : ℝ, 1 ≤ lam ∧
          P[e.2.val]'e.2.isLt - P[e.1.val]'e.1.isLt =
            lam • (P[(e.1.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt e.1.isLt)) -
              P[e.1.val]'e.1.isLt) ∧
          (1 < lam → ∀ τ' ∈ ear_idx, ∀ w : Fin P.length,
            (w = τ'.1 ∨ w = τ'.2.1 ∨ w = τ'.2.2) → w.val ≠ (e.1.val + 1) % P.length)) ∧
      intEdges.Nodup ∧
      (∀ e ∈ intEdges,
        e.1.val < e.2.val ∧
        2 ≤ e.2.val - e.1.val ∧
        (e.2.val - e.1.val) + 2 ≤ P.length ∧
        Disjoint (openSegment ℝ (P[e.1.val]'e.1.isLt) (P[e.2.val]'e.2.isLt)) (polyEdgeSet2D P) ∧
        (∀ p ∈ openSegment ℝ (P[e.1.val]'e.1.isLt) (P[e.2.val]'e.2.isLt), wRay P p = 1)) ∧
      (∀ e₁ ∈ intEdges, ∀ e₂ ∈ intEdges,
        e₁.1.val < e₂.1.val → e₂.1.val < e₁.2.val → e₁.2.val < e₂.2.val →
        Disjoint (segment ℝ (P[e₁.1.val]'e₁.1.isLt) (P[e₁.2.val]'e₁.2.isLt))
          (segment ℝ (P[e₂.1.val]'e₂.1.isLt) (P[e₂.2.val]'e₂.2.isLt))) :=
by
  classical
  
  
  
  let B_S : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Set (ℝ × ℝ) → Set (ℝ × ℝ) :=
    fun t S =>
      {x | 0 ≤ pcr_bary0 t x ∧ 0 ≤ pcr_bary1 t x ∧ 0 ≤ pcr_bary2 t x ∧
        (0 < pcr_bary0 t x → t.1 ∈ S) ∧
        (0 < pcr_bary1 t x → t.2.1 ∈ S) ∧
        (0 < pcr_bary2 t x → t.2.2 ∈ S)}

  have hBaryRecon : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 →
      ∀ x : ℝ × ℝ,
        pcr_bary0 t x • t.1 + pcr_bary1 t x • t.2.1 + pcr_bary2 t x • t.2.2 = x := by
    intro t hΔ x
    let D_val : ℝ := det2D (t.2.1 - t.1) (t.2.2 - t.1)
    have hD_ne : D_val ≠ 0 := hΔ
    have hb1 : D_val * pcr_bary1 t x = det2D (x - t.1) (t.2.2 - t.1) := by
      dsimp only [pcr_bary1]
      exact mul_div_cancel₀ _ hD_ne
    have hb2 : D_val * pcr_bary2 t x = det2D (t.2.1 - t.1) (x - t.1) := by
      dsimp only [pcr_bary2]
      exact mul_div_cancel₀ _ hD_ne
    have hb0 : D_val * pcr_bary0 t x =
        D_val - det2D (x - t.1) (t.2.2 - t.1) - det2D (t.2.1 - t.1) (x - t.1) := by
      calc D_val * pcr_bary0 t x
          = D_val * (1 - pcr_bary1 t x - pcr_bary2 t x) := rfl
        _ = D_val - D_val * pcr_bary1 t x - D_val * pcr_bary2 t x := by ring
        _ = D_val - det2D (x - t.1) (t.2.2 - t.1) - det2D (t.2.1 - t.1) (x - t.1) := by
              rw [hb1, hb2]
    apply (smul_right_inj hD_ne).mp
    calc D_val • (pcr_bary0 t x • t.1 + pcr_bary1 t x • t.2.1 + pcr_bary2 t x • t.2.2)
        = (D_val * pcr_bary0 t x) • t.1 + (D_val * pcr_bary1 t x) • t.2.1 +
            (D_val * pcr_bary2 t x) • t.2.2 := by
            rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      _ = (D_val - det2D (x - t.1) (t.2.2 - t.1) - det2D (t.2.1 - t.1) (x - t.1)) • t.1 +
            det2D (x - t.1) (t.2.2 - t.1) • t.2.1 +
            det2D (t.2.1 - t.1) (x - t.1) • t.2.2 := by
            rw [hb0, hb1, hb2]
      _ = D_val • x := by
            ext <;> dsimp only [D_val, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
              Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

  have hBaryUniq : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 →
      ∀ (w₀ w₁ w₂ : ℝ), w₀ + w₁ + w₂ = 1 →
        let x := w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2
        pcr_bary0 t x = w₀ ∧ pcr_bary1 t x = w₁ ∧ pcr_bary2 t x = w₂ := by
    intro t hΔ w₀ w₁ w₂ hw x
    have hw₀ : w₀ = 1 - w₁ - w₂ := by linarith
    have hb1 : pcr_bary1 t x = w₁ := by
      dsimp only [pcr_bary1, x]
      rw [hw₀]
      have hnum : det2D (((1 - w₁ - w₂) • t.1 + w₁ • t.2.1 + w₂ • t.2.2) - t.1) (t.2.2 - t.1) =
          w₁ * det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
        dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hnum, mul_div_cancel_right₀ _ hΔ]
    have hb2 : pcr_bary2 t x = w₂ := by
      dsimp only [pcr_bary2, x]
      rw [hw₀]
      have hnum : det2D (t.2.1 - t.1) (((1 - w₁ - w₂) • t.1 + w₁ • t.2.1 + w₂ • t.2.2) - t.1) =
          w₂ * det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
        dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hnum, mul_div_cancel_right₀ _ hΔ]
    have hb0 : pcr_bary0 t x = w₀ := by
      dsimp only [pcr_bary0]
      rw [hb1, hb2]
      linarith
    exact ⟨hb0, hb1, hb2⟩

  have hBaryAff : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (x y : ℝ × ℝ) (u₁ u₂ : ℝ),
      u₁ + u₂ = 1 →
      pcr_bary0 t (u₁ • x + u₂ • y) = u₁ * pcr_bary0 t x + u₂ * pcr_bary0 t y ∧
      pcr_bary1 t (u₁ • x + u₂ • y) = u₁ * pcr_bary1 t x + u₂ * pcr_bary1 t y ∧
      pcr_bary2 t (u₁ • x + u₂ • y) = u₁ * pcr_bary2 t x + u₂ * pcr_bary2 t y := by
    intro t x y u₁ u₂ hu
    have hu₁ : u₁ = 1 - u₂ := by linarith
    have ha1 : pcr_bary1 t (u₁ • x + u₂ • y) = u₁ * pcr_bary1 t x + u₂ * pcr_bary1 t y := by
      dsimp only [pcr_bary1]
      rw [hu₁, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
      congr 1
      dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have ha2 : pcr_bary2 t (u₁ • x + u₂ • y) = u₁ * pcr_bary2 t x + u₂ * pcr_bary2 t y := by
      dsimp only [pcr_bary2]
      rw [hu₁, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
      congr 1
      dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨?_, ha1, ha2⟩
    dsimp only [pcr_bary0]
    rw [ha1, ha2, hu₁]
    ring

  have hBaryVerts : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 →
      (pcr_bary0 t t.1 = 1 ∧ pcr_bary1 t t.1 = 0 ∧ pcr_bary2 t t.1 = 0) ∧
      (pcr_bary0 t t.2.1 = 0 ∧ pcr_bary1 t t.2.1 = 1 ∧ pcr_bary2 t t.2.1 = 0) ∧
      (pcr_bary0 t t.2.2 = 0 ∧ pcr_bary1 t t.2.2 = 0 ∧ pcr_bary2 t t.2.2 = 1) ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t hΔ
    have hv0 : pcr_bary0 t t.1 = 1 ∧ pcr_bary1 t t.1 = 0 ∧ pcr_bary2 t t.1 = 0 := by
      simpa using hBaryUniq t hΔ 1 0 0 (by ring)
    have hv1 : pcr_bary0 t t.2.1 = 0 ∧ pcr_bary1 t t.2.1 = 1 ∧ pcr_bary2 t t.2.1 = 0 := by
      simpa using hBaryUniq t hΔ 0 1 0 (by ring)
    have hv2 : pcr_bary0 t t.2.2 = 0 ∧ pcr_bary1 t t.2.2 = 0 ∧ pcr_bary2 t t.2.2 = 1 := by
      simpa using hBaryUniq t hΔ 0 0 1 (by ring)
    refine ⟨hv0, hv1, hv2, ?_, ?_, ?_⟩
    · intro hEq
      have h := hv0.1
      rw [hEq, hv1.1] at h
      norm_num at h
    · intro hEq
      have h := hv1.2.1
      rw [hEq, hv2.2.1] at h
      norm_num at h
    · intro hEq
      have h := hv2.2.2
      rw [hEq, hv0.2.2] at h
      norm_num at h

  have hHullEqBS : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ S : Set (ℝ × ℝ), S ⊆ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
        convexHull ℝ S = B_S t S := by
    intro t hΔ S hS
    obtain ⟨hv0, hv1, hv2, _⟩ := hBaryVerts t (ne_of_gt hΔ)
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · intro p hp
        rcases hS hp with rfl | rfl | rfl
        · simp only [B_S, Set.mem_ofPred_eq]
          rw [hv0.1, hv0.2.1, hv0.2.2]
          exact ⟨by norm_num, by norm_num, by norm_num,
            fun _ => hp, fun h => False.elim (lt_irrefl 0 h), fun h => False.elim (lt_irrefl 0 h)⟩
        · simp only [B_S, Set.mem_ofPred_eq]
          rw [hv1.1, hv1.2.1, hv1.2.2]
          exact ⟨by norm_num, by norm_num, by norm_num,
            fun h => False.elim (lt_irrefl 0 h), fun _ => hp, fun h => False.elim (lt_irrefl 0 h)⟩
        · simp only [B_S, Set.mem_ofPred_eq]
          rw [hv2.1, hv2.2.1, hv2.2.2]
          exact ⟨by norm_num, by norm_num, by norm_num,
            fun h => False.elim (lt_irrefl 0 h), fun h => False.elim (lt_irrefl 0 h), fun _ => hp⟩
      · intro x hx y hy u₁ u₂ hu₁ hu₂ hu₁₂
        obtain ⟨hx0, hx1, hx2, hxs0, hxs1, hxs2⟩ := hx
        obtain ⟨hy0, hy1, hy2, hys0, hys1, hys2⟩ := hy
        obtain ⟨ha0, ha1, ha2⟩ := hBaryAff t x y u₁ u₂ hu₁₂
        simp only [B_S, Set.mem_ofPred_eq]
        rw [ha0, ha1, ha2]
        refine ⟨add_nonneg (mul_nonneg hu₁ hx0) (mul_nonneg hu₂ hy0),
                add_nonneg (mul_nonneg hu₁ hx1) (mul_nonneg hu₂ hy1),
                add_nonneg (mul_nonneg hu₁ hx2) (mul_nonneg hu₂ hy2), ?_, ?_, ?_⟩
        · intro hpos
          by_cases hx_pos : 0 < pcr_bary0 t x
          · exact hxs0 hx_pos
          · have hy_pos : 0 < pcr_bary0 t y := by nlinarith
            exact hys0 hy_pos
        · intro hpos
          by_cases hx_pos : 0 < pcr_bary1 t x
          · exact hxs1 hx_pos
          · have hy_pos : 0 < pcr_bary1 t y := by nlinarith
            exact hys1 hy_pos
        · intro hpos
          by_cases hx_pos : 0 < pcr_bary2 t x
          · exact hxs2 hx_pos
          · have hy_pos : 0 < pcr_bary2 t y := by nlinarith
            exact hys2 hy_pos
    · intro x hx
      simp only [B_S, Set.mem_ofPred_eq] at hx
      obtain ⟨hw0, hw1, hw2, hs0, hs1, hs2⟩ := hx
      let w₀ : ℝ := pcr_bary0 t x
      let w₁ : ℝ := pcr_bary1 t x
      let w₂ : ℝ := pcr_bary2 t x
      have hx_eq : x = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 :=
        (hBaryRecon t (ne_of_gt hΔ) x).symm
      have hw_sum : w₀ + w₁ + w₂ = 1 := by
        dsimp only [w₀, w₁, w₂, pcr_bary0]; ring
      change 0 ≤ w₀ at hw0
      change 0 ≤ w₁ at hw1
      change 0 ≤ w₂ at hw2
      change 0 < w₀ → t.1 ∈ S at hs0
      change 0 < w₁ → t.2.1 ∈ S at hs1
      change 0 < w₂ → t.2.2 ∈ S at hs2
      have hConv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
      rcases eq_or_lt_of_le hw0 with h0z | h0p <;>
      rcases eq_or_lt_of_le hw1 with h1z | h1p <;>
      rcases eq_or_lt_of_le hw2 with h2z | h2p
      · linarith
      · have hw2_one : w₂ = 1 := by linarith
        have hx_c : x = t.2.2 := by
          calc x = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := hx_eq
            _ = t.2.2 := by rw [← h0z, ← h1z, hw2_one]; simp
        rw [hx_c]
        exact subset_convexHull ℝ S (hs2 h2p)
      · have hw1_one : w₁ = 1 := by linarith
        have hx_b : x = t.2.1 := by
          calc x = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := hx_eq
            _ = t.2.1 := by rw [← h0z, hw1_one, ← h2z]; simp
        rw [hx_b]
        exact subset_convexHull ℝ S (hs1 h1p)
      · have hx_bc : x = w₁ • t.2.1 + w₂ • t.2.2 := by
          calc x = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := hx_eq
            _ = w₁ • t.2.1 + w₂ • t.2.2 := by rw [← h0z, zero_smul, zero_add]
        rw [hx_bc]
        exact hConv (subset_convexHull ℝ S (hs1 h1p)) (subset_convexHull ℝ S (hs2 h2p))
          hw1 hw2 (by linarith)
      · have hw0_one : w₀ = 1 := by linarith
        have hx_a : x = t.1 := by
          calc x = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := hx_eq
            _ = t.1 := by rw [hw0_one, ← h1z, ← h2z]; simp
        rw [hx_a]
        exact subset_convexHull ℝ S (hs0 h0p)
      · have hx_ac : x = w₀ • t.1 + w₂ • t.2.2 := by
          calc x = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := hx_eq
            _ = w₀ • t.1 + w₂ • t.2.2 := by rw [← h1z, zero_smul, add_zero]
        rw [hx_ac]
        exact hConv (subset_convexHull ℝ S (hs0 h0p)) (subset_convexHull ℝ S (hs2 h2p))
          hw0 hw2 (by linarith)
      · have hx_ab : x = w₀ • t.1 + w₁ • t.2.1 := by
          calc x = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := hx_eq
            _ = w₀ • t.1 + w₁ • t.2.1 := by rw [← h2z, zero_smul, add_zero]
        rw [hx_ab]
        exact hConv (subset_convexHull ℝ S (hs0 h0p)) (subset_convexHull ℝ S (hs1 h1p))
          hw0 hw1 (by linarith)
      · let s01 : ℝ := w₀ + w₁
        have hs01_pos : 0 < s01 := add_pos h0p h1p
        have hs01_ne : s01 ≠ 0 := ne_of_gt hs01_pos
        let q01 : ℝ × ℝ := (w₀ / s01) • t.1 + (w₁ / s01) • t.2.1
        have hq01_mem : q01 ∈ convexHull ℝ S :=
          hConv (subset_convexHull ℝ S (hs0 h0p)) (subset_convexHull ℝ S (hs1 h1p))
            (div_nonneg hw0 (le_of_lt hs01_pos)) (div_nonneg hw1 (le_of_lt hs01_pos))
            (by dsimp only [s01]; rw [← add_div, div_self hs01_ne])
        have hx_q : x = s01 • q01 + w₂ • t.2.2 := by
          calc x = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := hx_eq
            _ = s01 • q01 + w₂ • t.2.2 := by
                  dsimp only [q01]
                  rw [smul_add, smul_smul, smul_smul,
                      mul_div_cancel₀ _ hs01_ne, mul_div_cancel₀ _ hs01_ne]
        have hs_tot : s01 + w₂ = 1 := by dsimp only [s01]; exact add_assoc w₀ w₁ w₂ ▸ hw_sum
        rw [hx_q]
        exact hConv hq01_mem (subset_convexHull ℝ S (hs2 h2p))
          (le_of_lt hs01_pos) hw2 hs_tot

  have hSubInter : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ S₁ S₂ : Set (ℝ × ℝ),
        S₁ ⊆ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
        S₂ ⊆ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
        convexHull ℝ S₁ ∩ convexHull ℝ S₂ = convexHull ℝ (S₁ ∩ S₂) := by
    intro t hΔ S₁ S₂ hS₁ hS₂
    rw [hHullEqBS t hΔ S₁ hS₁, hHullEqBS t hΔ S₂ hS₂,
        hHullEqBS t hΔ (S₁ ∩ S₂) (Set.inter_subset_left.trans hS₁)]
    ext x
    simp only [B_S, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto

  have hTriHullChar : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ x : ℝ × ℝ,
        x ∈ triHull2D t ↔ 0 ≤ pcr_bary0 t x ∧ 0 ≤ pcr_bary1 t x ∧ 0 ≤ pcr_bary2 t x := by
    intro t hΔ x
    dsimp only [triHull2D]
    rw [hHullEqBS t hΔ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) Set.Subset.rfl]
    simp only [B_S, Set.mem_ofPred_eq]
    have ht1 : t.1 ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) := by simp
    have ht2 : t.2.1 ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) := by simp
    have ht3 : t.2.2 ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) := by simp
    tauto

  have hTriIntChar : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ x : ℝ × ℝ,
        x ∈ triInt2D t ↔ 0 < pcr_bary0 t x ∧ 0 < pcr_bary1 t x ∧ 0 < pcr_bary2 t x := by
    intro t hΔ x
    obtain ⟨_, _, _, h12, h23, h31⟩ := hBaryVerts t (ne_of_gt hΔ)
    have hSub12 : ({t.1, t.2.1} : Set (ℝ × ℝ)) ⊆ {t.1, t.2.1, t.2.2} := by
      rintro y (rfl | rfl) <;> simp
    have hSub23 : ({t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ {t.1, t.2.1, t.2.2} := by
      rintro y (rfl | rfl) <;> simp
    have hSub31 : ({t.2.2, t.1} : Set (ℝ × ℝ)) ⊆ {t.1, t.2.1, t.2.2} := by
      rintro y (rfl | rfl) <;> simp
    have hNot3_12 : t.2.2 ∉ ({t.1, t.2.1} : Set (ℝ × ℝ)) := by
      rintro (h | h)
      · exact h31 h
      · exact h23 h.symm
    have hNot1_23 : t.1 ∉ ({t.2.1, t.2.2} : Set (ℝ × ℝ)) := by
      rintro (h | h)
      · exact h12 h
      · exact h31 h.symm
    have hNot2_31 : t.2.1 ∉ ({t.2.2, t.1} : Set (ℝ × ℝ)) := by
      rintro (h | h)
      · exact h23 h
      · exact h12 h.symm
    have hSegHull : ∀ a b : ℝ × ℝ, segment ℝ a b = convexHull ℝ ({a, b} : Set (ℝ × ℝ)) :=
      fun a b => by rw [convexHull_pair]
    simp only [triInt2D, triEdges2D, Set.mem_sdiff, Set.mem_union]
    rw [hTriHullChar t hΔ x,
        hSegHull t.1 t.2.1, hHullEqBS t hΔ _ hSub12,
        hSegHull t.2.1 t.2.2, hHullEqBS t hΔ _ hSub23,
        hSegHull t.2.2 t.1, hHullEqBS t hΔ _ hSub31]
    simp only [B_S, Set.mem_ofPred_eq]
    have ht1_12 : t.1 ∈ ({t.1, t.2.1} : Set (ℝ × ℝ)) := by simp
    have ht2_12 : t.2.1 ∈ ({t.1, t.2.1} : Set (ℝ × ℝ)) := by simp
    have ht2_23 : t.2.1 ∈ ({t.2.1, t.2.2} : Set (ℝ × ℝ)) := by simp
    have ht3_23 : t.2.2 ∈ ({t.2.1, t.2.2} : Set (ℝ × ℝ)) := by simp
    have ht3_31 : t.2.2 ∈ ({t.2.2, t.1} : Set (ℝ × ℝ)) := by simp
    have ht1_31 : t.1 ∈ ({t.2.2, t.1} : Set (ℝ × ℝ)) := by simp
    constructor
    · rintro ⟨⟨hb0, hb1, hb2⟩, hNotEdge⟩
      refine ⟨?_, ?_, ?_⟩
      · by_contra hle0
        exact hNotEdge (Or.inl (Or.inr ⟨hb0, hb1, hb2,
          fun hp => False.elim (hle0 hp), fun _ => ht2_23, fun _ => ht3_23⟩))
      · by_contra hle1
        exact hNotEdge (Or.inr ⟨hb0, hb1, hb2,
          fun _ => ht1_31, fun hp => False.elim (hle1 hp), fun _ => ht3_31⟩)
      · by_contra hle2
        exact hNotEdge (Or.inl (Or.inl ⟨hb0, hb1, hb2,
          fun _ => ht1_12, fun _ => ht2_12, fun hp => False.elim (hle2 hp)⟩))
    · rintro ⟨hp0, hp1, hp2⟩
      refine ⟨⟨le_of_lt hp0, le_of_lt hp1, le_of_lt hp2⟩, ?_⟩
      rintro ((⟨_, _, _, _, _, hs2⟩ | ⟨_, _, _, hs0, _, _⟩) | ⟨_, _, _, _, hs1, _⟩)
      · exact hNot3_12 (hs2 hp2)
      · exact hNot1_23 (hs0 hp0)
      · exact hNot2_31 (hs1 hp1)

  have hTriIntNe : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) → (triInt2D t).Nonempty := by
    intro t hΔ
    let g : ℝ × ℝ := (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2
    obtain ⟨hg0, hg1, hg2⟩ := hBaryUniq t (ne_of_gt hΔ) (1 / 3) (1 / 3) (1 / 3) (by ring)
    refine ⟨g, (hTriIntChar t hΔ g).mpr ?_⟩
    dsimp only [g] at hg0 hg1 hg2 ⊢
    rw [hg0, hg1, hg2]
    norm_num

  have hOpenSegNeEnd : ∀ (a b z : ℝ × ℝ),
      a ≠ b → z ∈ openSegment ℝ a b → z ≠ a ∧ z ≠ b := by
    intro a b z hab hz
    rw [openSegment_eq_image] at hz
    rcases hz with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    dsimp only
    constructor
    · intro hEq
      have hsmul : s • (b - a) = 0 := by
        calc s • (b - a)
            = ((1 - s) • a + s • b) - a := by module
          _ = a - a := by rw [hEq]
          _ = 0 := sub_self a
      rcases smul_eq_zero.mp hsmul with rfl | hba
      · exact lt_irrefl 0 hs0
      · exact hab (sub_eq_zero.mp hba).symm
    · intro hEq
      have hsmul : (1 - s) • (a - b) = 0 := by
        calc (1 - s) • (a - b)
            = ((1 - s) • a + s • b) - b := by module
          _ = b - b := by rw [hEq]
          _ = 0 := sub_self b
      rcases smul_eq_zero.mp hsmul with hs1' | hab'
      · linarith
      · exact hab (sub_eq_zero.mp hab')

  have hOpenSegSupp : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ u v : ℝ × ℝ,
        u ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
        v ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
        u ≠ v →
        ∀ S : Set (ℝ × ℝ), S ⊆ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
        (openSegment ℝ u v ∩ convexHull ℝ S).Nonempty →
        u ∈ S ∧ v ∈ S := by
    intro t hΔ u v hu hv huv S hS ⟨z, hz_open, hz_S⟩
    obtain ⟨hz_ne_u, hz_ne_v⟩ := hOpenSegNeEnd u v z huv hz_open
    have huv_sub : ({u, v} : Set (ℝ × ℝ)) ⊆ {t.1, t.2.1, t.2.2} := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact hu
      · exact hv
    have hz_uv : z ∈ convexHull ℝ ({u, v} : Set (ℝ × ℝ)) := by
      rw [convexHull_pair]
      exact openSegment_subset_segment ℝ u v hz_open
    have hz_inter : z ∈ convexHull ℝ (({u, v} : Set (ℝ × ℝ)) ∩ S) := by
      rw [← hSubInter t hΔ {u, v} S huv_sub hS]
      exact ⟨hz_uv, hz_S⟩
    constructor
    · by_contra hu_not
      have hsub_v : ({u, v} : Set (ℝ × ℝ)) ∩ S ⊆ {v} := by
        rintro w ⟨hw_uv, hwS⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw_uv
        rcases hw_uv with hwu | hwv
        · rw [hwu] at hwS; exact False.elim (hu_not hwS)
        · exact Set.mem_singleton_iff.mpr hwv
      have hzv : z ∈ ({v} : Set (ℝ × ℝ)) := by
        rw [← (convexHull_singleton v : convexHull ℝ ({v} : Set (ℝ × ℝ)) = {v})]
        exact convexHull_mono hsub_v hz_inter
      exact hz_ne_v (Set.mem_singleton_iff.mp hzv)
    · by_contra hv_not
      have hsub_u : ({u, v} : Set (ℝ × ℝ)) ∩ S ⊆ {u} := by
        rintro w ⟨hw_uv, hwS⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw_uv
        rcases hw_uv with hwu | hwv
        · exact Set.mem_singleton_iff.mpr hwu
        · rw [hwv] at hwS; exact False.elim (hv_not hwS)
      have hzu : z ∈ ({u} : Set (ℝ × ℝ)) := by
        rw [← (convexHull_singleton u : convexHull ℝ ({u} : Set (ℝ × ℝ)) = {u})]
        exact convexHull_mono hsub_u hz_inter
      exact hz_ne_u (Set.mem_singleton_iff.mp hzu)

  have hBaseEdgeNudge : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ s₀ ∈ Set.Ioo (0 : ℝ) 1,
        let z₀ := (1 - s₀) • t.1 + s₀ • t.2.1
        let nL := (-((t.2.1).2 - (t.1).2), (t.2.1).1 - (t.1).1)
        ∃ δ : ℝ, 0 < δ ∧
          (∀ x ∈ Metric.ball z₀ δ, 0 ≤ det2D (t.2.1 - t.1) (x - t.1) → x ∈ triHull2D t) ∧
          (∀ η ∈ Set.Ioo (0 : ℝ) δ, z₀ + η • nL ∈ triInt2D t) ∧
          (∀ η : ℝ, 0 < η → z₀ - η • nL ∉ triHull2D t) := by
    intro t hΔ s₀ ⟨hs₀_pos, hs₀_lt⟩ z₀ nL
    obtain ⟨_, _, _, hab, _, _⟩ := hBaryVerts t (ne_of_gt hΔ)
    have hSqPos : 0 < ((t.2.1).1 - (t.1).1) ^ 2 + ((t.2.1).2 - (t.1).2) ^ 2 := by
      by_contra hLe
      have h1 : ((t.2.1).1 - (t.1).1) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((t.2.1).1 - (t.1).1), sq_nonneg ((t.2.1).2 - (t.1).2)]
      have h2 : ((t.2.1).2 - (t.1).2) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((t.2.1).1 - (t.1).1), sq_nonneg ((t.2.1).2 - (t.1).2)]
      exact hab (Prod.ext (by linarith [sq_eq_zero_iff.mp h1]) (by linarith [sq_eq_zero_iff.mp h2]))
    have hz₀_bary : pcr_bary0 t z₀ = 1 - s₀ ∧ pcr_bary1 t z₀ = s₀ ∧ pcr_bary2 t z₀ = 0 := by
      have h := hBaryUniq t (ne_of_gt hΔ) (1 - s₀) s₀ 0 (by ring)
      simpa only [zero_smul, add_zero] using h
    have hCont1 : Continuous (pcr_bary1 t) := by
      unfold pcr_bary1 det2D
      fun_prop
    have hCont2 : Continuous (pcr_bary2 t) := by
      unfold pcr_bary2 det2D
      fun_prop
    have hCont0 : Continuous (pcr_bary0 t) := by
      unfold pcr_bary0
      exact (continuous_const.sub hCont1).sub hCont2
    let U : Set (ℝ × ℝ) := {x | 0 < pcr_bary0 t x ∧ 0 < pcr_bary1 t x}
    have hOpenU : IsOpen U :=
      (isOpen_lt continuous_const hCont0).inter (isOpen_lt continuous_const hCont1)
    have hz₀U : z₀ ∈ U := by
      simp only [U, Set.mem_ofPred_eq]
      rw [hz₀_bary.1, hz₀_bary.2.1]
      exact ⟨by linarith, hs₀_pos⟩
    obtain ⟨δ₀, hδ₀_pos, hBallU⟩ := Metric.isOpen_iff.mp hOpenU z₀ hz₀U
    have hnL_pos1 : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
    let δ : ℝ := min δ₀ (δ₀ / (‖nL‖ + 1))
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos hδ₀_pos hnL_pos1)
    have hShiftDet : ∀ σ : ℝ,
        det2D (t.2.1 - t.1) ((z₀ + σ • nL) - t.1) =
          σ * (((t.2.1).1 - (t.1).1) ^ 2 + ((t.2.1).2 - (t.1).2) ^ 2) := by
      intro σ
      dsimp only [z₀, nL, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨δ, hδ_pos, ?_, ?_, ?_⟩
    · intro x hx hdet_nonneg
      have hx_ball0 : x ∈ Metric.ball z₀ δ₀ :=
        Metric.ball_subset_ball (min_le_left _ _) hx
      obtain ⟨hx0, hx1⟩ := hBallU hx_ball0
      rw [hTriHullChar t hΔ x]
      exact ⟨le_of_lt hx0, le_of_lt hx1, div_nonneg hdet_nonneg (le_of_lt hΔ)⟩
    · rintro η ⟨hη_pos, hη_lt⟩
      have hη_bound : η * (‖nL‖ + 1) < δ₀ :=
        (lt_div_iff₀ hnL_pos1).mp (lt_of_lt_of_le hη_lt (min_le_right _ _))
      have hInBall : z₀ + η • nL ∈ Metric.ball z₀ δ₀ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos hη_pos]
        exact lt_trans (mul_lt_mul_of_pos_left (lt_add_one ‖nL‖) hη_pos) hη_bound
      obtain ⟨h0_pos, h1_pos⟩ := hBallU hInBall
      rw [hTriIntChar t hΔ]
      refine ⟨h0_pos, h1_pos, ?_⟩
      dsimp only [pcr_bary2]
      rw [hShiftDet η]
      exact div_pos (mul_pos hη_pos hSqPos) hΔ
    · intro η hη_pos hInHull
      obtain ⟨_, _, hb2_nonneg⟩ := (hTriHullChar t hΔ _).mp hInHull
      have hsub_eq : z₀ - η • nL = z₀ + (-η) • nL := by rw [neg_smul, sub_eq_add_neg]
      dsimp only [pcr_bary2] at hb2_nonneg
      rw [hsub_eq, hShiftDet (-η)] at hb2_nonneg
      have hneg_num : -η * (((t.2.1).1 - (t.1).1) ^ 2 + ((t.2.1).2 - (t.1).2) ^ 2) < 0 := by
        nlinarith
      exact absurd hb2_nonneg (not_le_of_gt (div_neg_of_neg_of_pos hneg_num hΔ))

  have hRotTriProps : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D ((rotTri2D t).2.1 - (rotTri2D t).1) ((rotTri2D t).2.2 - (rotTri2D t).1) =
        det2D (t.2.1 - t.1) (t.2.2 - t.1) ∧
      triHull2D (rotTri2D t) = triHull2D t ∧
      triInt2D (rotTri2D t) = triInt2D t := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [rotTri2D, det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    · dsimp only [rotTri2D, triHull2D]
      congr 1
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · have hHull : triHull2D (rotTri2D t) = triHull2D t := by
        dsimp only [rotTri2D, triHull2D]
        congr 1
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      have hEdges : triEdges2D (rotTri2D t) = triEdges2D t := by
        dsimp only [rotTri2D, triEdges2D]
        ext x
        simp only [Set.mem_union]
        tauto
      dsimp only [triInt2D]
      rw [hHull, hEdges]

  have hEdgeNudge : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ p q : ℝ × ℝ,
        (p, q) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
        ∀ s₀ ∈ Set.Ioo (0 : ℝ) 1,
          let z₀ := (1 - s₀) • p + s₀ • q
          let nL := (-(q.2 - p.2), q.1 - p.1)
          ∃ δ : ℝ, 0 < δ ∧
            (∀ x ∈ Metric.ball z₀ δ, 0 ≤ det2D (q - p) (x - p) → x ∈ triHull2D t) ∧
            (∀ η ∈ Set.Ioo (0 : ℝ) δ, z₀ + η • nL ∈ triInt2D t) ∧
            (∀ η : ℝ, 0 < η → z₀ - η • nL ∉ triHull2D t) := by
    intro t hΔ p q hpq s₀ hs₀
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hBaseEdgeNudge t hΔ s₀ hs₀
    · obtain ⟨hDet1, hHull1, hInt1⟩ := hRotTriProps t
      have hΔ1 : 0 < det2D ((rotTri2D t).2.1 - (rotTri2D t).1)
          ((rotTri2D t).2.2 - (rotTri2D t).1) := by rwa [hDet1]
      have h := hBaseEdgeNudge (rotTri2D t) hΔ1 s₀ hs₀
      simp only [hHull1, hInt1] at h
      simpa only [rotTri2D] using h
    · obtain ⟨hDet1, hHull1, hInt1⟩ := hRotTriProps t
      obtain ⟨hDet2, hHull2, hInt2⟩ := hRotTriProps (rotTri2D t)
      have hΔ2 : 0 < det2D ((rotTri2D (rotTri2D t)).2.1 - (rotTri2D (rotTri2D t)).1)
          ((rotTri2D (rotTri2D t)).2.2 - (rotTri2D (rotTri2D t)).1) := by
        rwa [hDet2, hDet1]
      have h := hBaseEdgeNudge (rotTri2D (rotTri2D t)) hΔ2 s₀ hs₀
      simp only [hHull2, hHull1, hInt2, hInt1] at h
      simpa only [rotTri2D] using h

  
  
  
  let m : ℕ := P.length
  have hm3 : 3 ≤ m := hSimp.1
  have hm_pos : 0 < m := by omega
  let getP : Fin m → ℝ × ℝ := fun u => P[u.val]'u.isLt
  let tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := ear_idx.map (eval2DTri P)
  let D : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
  let fEdges : (Fin m × Fin m × Fin m) → List (Fin m × Fin m) :=
    fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]
  let dirEdges : List (Fin m × Fin m) := ear_idx.flatMap fEdges

  have hPT_bin : ∀ x : ℝ × ℝ, wRay P x = 0 ∨ wRay P x = 1 := hPT.2.2.2.2.2 rfl
  have hPT_inD : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D P → (x ∈ D ↔ wRay P x = 1) :=
    fun x hx => (hPT.2.2.2.2.1 x hx).1

  have hDetEar : ∀ τ ∈ ear_idx,
      0 < det2D ((eval2DTri P τ).2.1 - (eval2DTri P τ).1)
        ((eval2DTri P τ).2.2 - (eval2DTri P τ).1) :=
    fun τ hτ => hConf.2.1 (eval2DTri P τ) (List.mem_map_of_mem hτ)

  have hTauVertsNe : ∀ τ ∈ ear_idx, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := by
    intro τ hτ
    obtain ⟨_, _, _, h12, h23, h31⟩ := hBaryVerts (eval2DTri P τ) (ne_of_gt (hDetEar τ hτ))
    exact ⟨fun h => h12 (congrArg getP h),
           fun h => h23 (congrArg getP h),
           fun h => h31 (congrArg getP h)⟩

  have hPairDisjIdx : List.Pairwise
      (fun τ₁ τ₂ => Disjoint (triInt2D (eval2DTri P τ₁)) (triInt2D (eval2DTri P τ₂)))
      ear_idx := by
    have h := hConf.2.2.1
    rwa [List.pairwise_map] at h

  have hEarNodup : ear_idx.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    rw [List.pairwise_iff_getElem] at hPairDisjIdx ⊢
    intro i j hi hj hij hEq
    have hDisj := hPairDisjIdx i j hi hj hij
    rw [hEq] at hDisj
    obtain ⟨x, hx⟩ := hTriIntNe (eval2DTri P (ear_idx[j]'hj))
      (hDetEar (ear_idx[j]'hj) (List.getElem_mem hj))
    exact Set.disjoint_left.mp hDisj hx hx

  have hTriIntDisj : ∀ τ₁ ∈ ear_idx, ∀ τ₂ ∈ ear_idx, τ₁ ≠ τ₂ →
      Disjoint (triInt2D (eval2DTri P τ₁)) (triInt2D (eval2DTri P τ₂)) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ₁
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ₂
    have hij_ne : i ≠ j := fun h => hne (by subst h; rfl)
    rw [List.pairwise_iff_getElem] at hPairDisjIdx
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · exact hPairDisjIdx i j hi hj hij
    · exact (hPairDisjIdx j i hj hi hji).symm

  have hEdgeEvalMem : ∀ (τ : Fin m × Fin m × Fin m) (e : Fin m × Fin m),
      e ∈ fEdges τ →
      (getP e.1, getP e.2) ∈
        [((eval2DTri P τ).1, (eval2DTri P τ).2.1),
         ((eval2DTri P τ).2.1, (eval2DTri P τ).2.2),
         ((eval2DTri P τ).2.2, (eval2DTri P τ).1)] ∧
      (e.1 = τ.1 ∨ e.1 = τ.2.1 ∨ e.1 = τ.2.2) ∧
      (e.2 = τ.1 ∨ e.2 = τ.2.1 ∨ e.2 = τ.2.2) := by
    intro τ e he
    dsimp only [fEdges] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨by simp [eval2DTri, getP], Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨by simp [eval2DTri, getP], Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · exact ⟨by simp [eval2DTri, getP], Or.inr (Or.inr rfl), Or.inl rfl⟩

  have hEdgeNe : ∀ τ ∈ ear_idx, ∀ e ∈ fEdges τ, e.1 ≠ e.2 ∧ getP e.1 ≠ getP e.2 := by
    intro τ hτ e he
    obtain ⟨h12, h23, h31⟩ := hTauVertsNe τ hτ
    dsimp only [fEdges] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    have he_ne : e.1 ≠ e.2 := by
      rcases he with rfl | rfl | rfl
      · exact h12
      · exact h23
      · exact h31
    exact ⟨he_ne, fun hp => he_ne (hP_inj e.1 e.2 hp)⟩

  have hSameDirEdgeEq : ∀ τ₁ ∈ ear_idx, ∀ τ₂ ∈ ear_idx, ∀ e : Fin m × Fin m,
      e ∈ fEdges τ₁ → e ∈ fEdges τ₂ → τ₁ = τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ e he₁ he₂
    by_contra hne
    have hs_half : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨δ₁, hδ₁_pos, _, hIn₁, _⟩ := hEdgeNudge (eval2DTri P τ₁) (hDetEar τ₁ hτ₁)
      (getP e.1) (getP e.2) (hEdgeEvalMem τ₁ e he₁).1 (1 / 2) hs_half
    obtain ⟨δ₂, hδ₂_pos, _, hIn₂, _⟩ := hEdgeNudge (eval2DTri P τ₂) (hDetEar τ₂ hτ₂)
      (getP e.1) (getP e.2) (hEdgeEvalMem τ₂ e he₂).1 (1 / 2) hs_half
    have hmin_pos : 0 < min δ₁ δ₂ := lt_min hδ₁_pos hδ₂_pos
    let η : ℝ := (1 / 2 : ℝ) * min δ₁ δ₂
    have hη_pos : 0 < η := mul_pos (by norm_num) hmin_pos
    have hη_lt_min : η < min δ₁ δ₂ := by dsimp only [η]; linarith
    have hη_1 : η ∈ Set.Ioo (0 : ℝ) δ₁ :=
      ⟨hη_pos, lt_of_lt_of_le hη_lt_min (min_le_left δ₁ δ₂)⟩
    have hη_2 : η ∈ Set.Ioo (0 : ℝ) δ₂ :=
      ⟨hη_pos, lt_of_lt_of_le hη_lt_min (min_le_right δ₁ δ₂)⟩
    exact Set.disjoint_left.mp (hTriIntDisj τ₁ hτ₁ τ₂ hτ₂ hne) (hIn₁ η hη_1) (hIn₂ η hη_2)

  have hDirEdgesNodup : dirEdges.Nodup := by
    dsimp only [dirEdges]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro τ hτ
      obtain ⟨h12, h23, h31⟩ := hTauVertsNe τ hτ
      dsimp only [fEdges]
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ?_, List.nodup_nil⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact h12 h
        · exact h31 h.symm
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        rintro ⟨h, _⟩
        exact h23 h
      · simp
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij e he_i he_j
      have hEq := hSameDirEdgeEq (ear_idx[i]'hi) (List.getElem_mem hi)
        (ear_idx[j]'hj) (List.getElem_mem hj) e he_i he_j
      exact (List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hEarNodup) i j hi hj hij) hEq

  have hEdgeSubHull : ∀ τ ∈ ear_idx, ∀ e ∈ fEdges τ,
      segment ℝ (getP e.1) (getP e.2) ⊆ triHull2D (eval2DTri P τ) := by
    intro τ _ e he
    obtain ⟨_, he1, he2⟩ := hEdgeEvalMem τ e he
    rw [← convexHull_pair]
    refine convexHull_mono ?_
    rintro x (rfl | rfl)
    · rcases he1 with h | h | h <;> simp [h, eval2DTri, getP]
    · rcases he2 with h | h | h <;> simp [h, eval2DTri, getP]

  have hNoVertOnOpenEdge : ∀ τ ∈ ear_idx, ∀ e ∈ fEdges τ,
      ∀ τ' ∈ ear_idx, ∀ w : Fin m,
        (w = τ'.1 ∨ w = τ'.2.1 ∨ w = τ'.2.2) →
        getP w ∉ openSegment ℝ (getP e.1) (getP e.2) := by
    intro τ hτ e he τ' hτ' w hw hPw_open
    obtain ⟨_, hPe_ne⟩ := hEdgeNe τ hτ e he
    obtain ⟨_, he1, he2⟩ := hEdgeEvalMem τ e he
    let V_τ : Set (ℝ × ℝ) := {getP τ.1, getP τ.2.1, getP τ.2.2}
    let V_τ' : Set (ℝ × ℝ) := {getP τ'.1, getP τ'.2.1, getP τ'.2.2}
    have hPw_Vτ' : getP w ∈ V_τ' := by
      rcases hw with h | h | h <;> simp [h, V_τ']
    have hPw_hull_τ : getP w ∈ triHull2D (eval2DTri P τ) :=
      hEdgeSubHull τ hτ e he (openSegment_subset_segment ℝ _ _ hPw_open)
    have hPw_hull_τ' : getP w ∈ triHull2D (eval2DTri P τ') :=
      subset_convexHull ℝ V_τ' hPw_Vτ'
    have hConfEq := hConf.2.2.2 (eval2DTri P τ) (List.mem_map_of_mem hτ)
      (eval2DTri P τ') (List.mem_map_of_mem hτ')
    have hPw_inter : getP w ∈ convexHull ℝ (V_τ ∩ V_τ') := by
      have hmem : getP w ∈ triHull2D (eval2DTri P τ) ∩ triHull2D (eval2DTri P τ') :=
        ⟨hPw_hull_τ, hPw_hull_τ'⟩
      rwa [hConfEq] at hmem
    have hPe1_Vτ : getP e.1 ∈ V_τ := by
      rcases he1 with h | h | h <;> simp [h, V_τ]
    have hPe2_Vτ : getP e.2 ∈ V_τ := by
      rcases he2 with h | h | h <;> simp [h, V_τ]
    obtain ⟨⟨_, hPe1_Vτ'⟩, ⟨_, hPe2_Vτ'⟩⟩ := hOpenSegSupp (eval2DTri P τ) (hDetEar τ hτ)
      (getP e.1) (getP e.2) hPe1_Vτ hPe2_Vτ hPe_ne (V_τ ∩ V_τ') Set.inter_subset_left
      ⟨getP w, hPw_open, hPw_inter⟩
    obtain ⟨h1_eq, h2_eq⟩ := hOpenSegSupp (eval2DTri P τ') (hDetEar τ' hτ')
      (getP e.1) (getP e.2) hPe1_Vτ' hPe2_Vτ' hPe_ne {getP w}
      (by rintro _ rfl; exact hPw_Vτ')
      ⟨getP w, hPw_open, subset_convexHull ℝ {getP w} (Set.mem_singleton _)⟩
    exact hPe_ne ((Set.mem_singleton_iff.mp h1_eq).trans (Set.mem_singleton_iff.mp h2_eq).symm)

  
  
  
  have hExtWitness : ∀ w ∈ polyEdgeSet2D P, ∀ r : ℝ, 0 < r →
      ∃ y ∈ Metric.ball w r, y ∉ D := by
    intro w hw r hr
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hw
    rcases hw with ⟨k, hwk⟩
    let a : ℝ × ℝ := P[k.val]'k.isLt
    let b : ℝ × ℝ := P[(k.val + 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    rw [segment_eq_image] at hwk
    rcases hwk with ⟨t_w, ⟨ht_lo, ht_hi⟩, rfl⟩
    have hba_pos1 : 0 < ‖b - a‖ + 1 := by linarith [norm_nonneg (b - a)]
    have h4ba_pos : 0 < 4 * (‖b - a‖ + 1) := by linarith
    let ε_t : ℝ := min (1 / 4 : ℝ) (r / (4 * (‖b - a‖ + 1)))
    have hε_pos : 0 < ε_t := lt_min (by norm_num) (div_pos hr h4ba_pos)
    have hε_le14 : ε_t ≤ 1 / 4 := min_le_left _ _
    have hε_mul : ε_t * (4 * (‖b - a‖ + 1)) ≤ r :=
      (le_div_iff₀ h4ba_pos).mp (min_le_right _ _)
    let s₀ : ℝ := (1 - ε_t) * t_w + ε_t / 2
    have hs₀_mem : s₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by dsimp only [s₀]; nlinarith, by dsimp only [s₀]; nlinarith⟩
    have hs_diff : |s₀ - t_w| ≤ ε_t := by
      have hsub : s₀ - t_w = ε_t * (1 / 2 - t_w) := by dsimp only [s₀]; ring
      rw [hsub]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    let p₀ : ℝ × ℝ := (1 - s₀) • a + s₀ • b
    have hp₀_dist : ‖p₀ - ((1 - t_w) • a + t_w • b)‖ < r / 4 := by
      have hvec : p₀ - ((1 - t_w) • a + t_w • b) = (s₀ - t_w) • (b - a) := by
        dsimp only [p₀]; module
      rw [hvec, norm_smul, Real.norm_eq_abs]
      calc |s₀ - t_w| * ‖b - a‖
          ≤ ε_t * ‖b - a‖ := mul_le_mul_of_nonneg_right hs_diff (norm_nonneg _)
        _ < ε_t * (‖b - a‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε_pos
        _ ≤ r / 4 := by linarith
    let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
    obtain ⟨η₀, hη₀_pos, hJump⟩ := hOpenJump k s₀ hs₀_mem
    have hnL_pos1 : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
    have h2nL_pos : 0 < 2 * (‖nL‖ + 1) := by linarith
    have hm_nL_pos : 0 < min η₀ (r / (2 * (‖nL‖ + 1))) :=
      lt_min hη₀_pos (div_pos hr h2nL_pos)
    let η : ℝ := (1 / 2 : ℝ) * min η₀ (r / (2 * (‖nL‖ + 1)))
    have hη_pos : 0 < η := mul_pos (by norm_num) hm_nL_pos
    have hη_lt : η < η₀ := by
      calc η = (1 / 2 : ℝ) * min η₀ (r / (2 * (‖nL‖ + 1))) := rfl
        _ < 1 * min η₀ (r / (2 * (‖nL‖ + 1))) := mul_lt_mul_of_pos_right (by norm_num) hm_nL_pos
        _ ≤ η₀ := by rw [one_mul]; exact min_le_left _ _
    have hη_norm : ‖η • nL‖ < r / 2 := by
      have hmul : min η₀ (r / (2 * (‖nL‖ + 1))) * (2 * (‖nL‖ + 1)) ≤ r :=
        (le_div_iff₀ h2nL_pos).mp (min_le_right _ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
      calc η * ‖nL‖
          < η * (‖nL‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη_pos
        _ = (1 / 4 : ℝ) * (min η₀ (r / (2 * (‖nL‖ + 1))) * (2 * (‖nL‖ + 1))) := by
              dsimp only [η]; ring
        _ ≤ (1 / 4 : ℝ) * r := mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ < r / 2 := by linarith
    let y : ℝ × ℝ := p₀ - η • nL
    have hy_ball : y ∈ Metric.ball ((1 - t_w) • a + t_w • b) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsplit : y - ((1 - t_w) • a + t_w • b) =
          (p₀ - ((1 - t_w) • a + t_w • b)) - η • nL := by dsimp only [y]; abel
      rw [hsplit]
      calc ‖(p₀ - ((1 - t_w) • a + t_w • b)) - η • nL‖
          ≤ ‖p₀ - ((1 - t_w) • a + t_w • b)‖ + ‖η • nL‖ := norm_sub_le _ _
        _ < r / 4 + r / 2 := add_lt_add hp₀_dist hη_norm
        _ < r := by linarith
    obtain ⟨hp_plus_not, hy_not, hw_diff⟩ := hJump η ⟨hη_pos, hη_lt⟩
    change p₀ + η • nL ∉ polyEdgeSet2D P at hp_plus_not
    change y ∉ polyEdgeSet2D P at hy_not
    change wRay P (p₀ + η • nL) - wRay P y = 1 at hw_diff
    have hw_y : wRay P y = 0 := by
      rcases hPT_bin (p₀ + η • nL) with h1 | h1 <;> rcases hPT_bin y with h2 | h2 <;> omega
    refine ⟨y, hy_ball, ?_⟩
    intro hyD
    have hw_one : wRay P y = 1 := (hPT_inD y hy_not).mp hyD
    omega

  have hClosedTri : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D t) := by
    intro t
    have hFin : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)).Finite :=
      ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
    exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed

  have hOffBdryProps : ∀ τ ∈ ear_idx, ∀ e ∈ fEdges τ,
      ¬ (openSegment ℝ (getP e.1) (getP e.2) ⊆ polyEdgeSet2D P) →
      (∃ τ' ∈ ear_idx, (e.2, e.1) ∈ fEdges τ') ∧
      Disjoint (openSegment ℝ (getP e.1) (getP e.2)) (polyEdgeSet2D P) ∧
      (∀ p ∈ openSegment ℝ (getP e.1) (getP e.2), wRay P p = 1) ∧
      (e.1.val < e.2.val → 2 ≤ e.2.val - e.1.val ∧ (e.2.val - e.1.val) + 2 ≤ m) := by
    intro τ hτ e he hNotSub
    obtain ⟨he_ne, hPe_ne⟩ := hEdgeNe τ hτ e he
    obtain ⟨he_eval, he1_v, he2_v⟩ := hEdgeEvalMem τ e he
    obtain ⟨q₀, hq₀_open, hq₀_not⟩ := Set.not_subset.mp hNotSub
    have hq₀_open' : q₀ ∈ openSegment ℝ (getP e.1) (getP e.2) := hq₀_open
    rw [openSegment_eq_image] at hq₀_open
    rcases hq₀_open with ⟨s₀, hs₀, hq₀_eq⟩
    obtain ⟨r_q, hr_q_pos, hBallDisj, hBallW⟩ := hOffBall q₀ hq₀_not
    obtain ⟨δ_q, hδ_q_pos, _, hNudgeIn, hNudgeOut⟩ :=
      hEdgeNudge (eval2DTri P τ) (hDetEar τ hτ) (getP e.1) (getP e.2) he_eval s₀ hs₀
    let S_other : Finset (Fin m × Fin m × Fin m) := ear_idx.toFinset.erase τ
    let C_other : Set (ℝ × ℝ) := ⋃ τ' ∈ S_other, triHull2D (eval2DTri P τ')
    have hClosedC : IsClosed C_other :=
      isClosed_biUnion_finset (fun τ' _ => hClosedTri (eval2DTri P τ'))
    have hq₀_in_C : q₀ ∈ C_other := by
      by_contra hq₀_not_C
      obtain ⟨ε, hε_pos, hBallC⟩ :=
        Metric.isOpen_iff.mp hClosedC.isOpen_compl q₀ hq₀_not_C
      let nL : ℝ × ℝ := (-((getP e.2).2 - (getP e.1).2), (getP e.2).1 - (getP e.1).1)
      have hnL_pos1 : 0 < ‖nL‖ + 1 := by linarith [norm_nonneg nL]
      let η : ℝ := (1 / 2 : ℝ) * min δ_q (min (r_q / (‖nL‖ + 1)) (ε / (‖nL‖ + 1)))
      have hmin_pos : 0 < min δ_q (min (r_q / (‖nL‖ + 1)) (ε / (‖nL‖ + 1))) :=
        lt_min hδ_q_pos (lt_min (div_pos hr_q_pos hnL_pos1) (div_pos hε_pos hnL_pos1))
      have hη_pos : 0 < η := mul_pos (by norm_num) hmin_pos
      have hη_lt_δ : η < δ_q := by
        calc η = (1 / 2 : ℝ) * min δ_q (min (r_q / (‖nL‖ + 1)) (ε / (‖nL‖ + 1))) := rfl
          _ < 1 * min δ_q (min (r_q / (‖nL‖ + 1)) (ε / (‖nL‖ + 1))) :=
              mul_lt_mul_of_pos_right (by norm_num) hmin_pos
          _ ≤ δ_q := by rw [one_mul]; exact min_le_left _ _
      have hη_lt_rq : η * ‖nL‖ < r_q := by
        have hmul : min δ_q (min (r_q / (‖nL‖ + 1)) (ε / (‖nL‖ + 1))) * (‖nL‖ + 1) ≤ r_q :=
          (le_div_iff₀ hnL_pos1).mp (le_trans (min_le_right _ _) (min_le_left _ _))
        calc η * ‖nL‖
            < η * (‖nL‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη_pos
          _ = (1 / 2 : ℝ) * (min δ_q (min (r_q / (‖nL‖ + 1)) (ε / (‖nL‖ + 1))) * (‖nL‖ + 1)) := by
                dsimp only [η]; ring
          _ ≤ (1 / 2 : ℝ) * r_q := mul_le_mul_of_nonneg_left hmul (by norm_num)
          _ < r_q := by linarith
      have hη_lt_ε : η * ‖nL‖ < ε := by
        have hmul : min δ_q (min (r_q / (‖nL‖ + 1)) (ε / (‖nL‖ + 1))) * (‖nL‖ + 1) ≤ ε :=
          (le_div_iff₀ hnL_pos1).mp (le_trans (min_le_right _ _) (min_le_right _ _))
        calc η * ‖nL‖
            < η * (‖nL‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη_pos
          _ = (1 / 2 : ℝ) * (min δ_q (min (r_q / (‖nL‖ + 1)) (ε / (‖nL‖ + 1))) * (‖nL‖ + 1)) := by
                dsimp only [η]; ring
          _ ≤ (1 / 2 : ℝ) * ε := mul_le_mul_of_nonneg_left hmul (by norm_num)
          _ < ε := by linarith
      let x_plus : ℝ × ℝ := q₀ + η • nL
      let x_minus : ℝ × ℝ := q₀ - η • nL
      have hx_plus_ball : x_plus ∈ Metric.ball q₀ r_q := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos hη_pos]
        exact hη_lt_rq
      have hx_minus_ball : x_minus ∈ Metric.ball q₀ r_q := by
        rw [Metric.mem_ball, dist_eq_norm, show x_minus - q₀ = -(η • nL) by dsimp [x_minus]; abel,
            norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
        exact hη_lt_rq
      have hx_minus_ε : x_minus ∈ Metric.ball q₀ ε := by
        rw [Metric.mem_ball, dist_eq_norm, show x_minus - q₀ = -(η • nL) by dsimp [x_minus]; abel,
            norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
        exact hη_lt_ε
      have hx_plus_not : x_plus ∉ polyEdgeSet2D P :=
        Set.disjoint_left.mp hBallDisj hx_plus_ball
      have hx_minus_not : x_minus ∉ polyEdgeSet2D P :=
        Set.disjoint_left.mp hBallDisj hx_minus_ball
      have hx_plus_in_τ : x_plus ∈ triInt2D (eval2DTri P τ) := by
        simpa only [hq₀_eq] using hNudgeIn η ⟨hη_pos, hη_lt_δ⟩
      have hx_plus_D : x_plus ∈ D :=
        Set.mem_biUnion (List.mem_map_of_mem hτ) hx_plus_in_τ.1
      have hw_plus : wRay P x_plus = 1 := (hPT_inD x_plus hx_plus_not).mp hx_plus_D
      have hw_minus : wRay P x_minus = 1 := by
        rw [hBallW x_minus hx_minus_ball, ← hBallW x_plus hx_plus_ball, hw_plus]
      have hx_minus_D : x_minus ∈ D := (hPT_inD x_minus hx_minus_not).mpr hw_minus
      simp only [D, tris, Set.mem_iUnion, List.mem_map] at hx_minus_D
      rcases hx_minus_D with ⟨_, ⟨τ', hτ', rfl⟩, hx_minus_τ'⟩
      have hτ'_ne : τ' ≠ τ := by
        intro hEq
        subst hEq
        have hOut : x_minus ∉ triHull2D (eval2DTri P τ') := by
          simpa only [hq₀_eq] using hNudgeOut η hη_pos
        exact hOut hx_minus_τ'
      have hx_minus_C : x_minus ∈ C_other :=
        Set.mem_biUnion (Finset.mem_erase.mpr ⟨hτ'_ne, List.mem_toFinset.mpr hτ'⟩) hx_minus_τ'
      exact hBallC hx_minus_ε hx_minus_C
    simp only [C_other, Set.mem_iUnion] at hq₀_in_C
    rcases hq₀_in_C with ⟨τ', hτ'_S, hq₀_τ'⟩
    have hτ'_ne : τ' ≠ τ := (Finset.mem_erase.mp hτ'_S).1
    have hτ' : τ' ∈ ear_idx := List.mem_toFinset.mp (Finset.mem_erase.mp hτ'_S).2
    let V_τ : Set (ℝ × ℝ) := {getP τ.1, getP τ.2.1, getP τ.2.2}
    let V_τ' : Set (ℝ × ℝ) := {getP τ'.1, getP τ'.2.1, getP τ'.2.2}
    have hq₀_τ : q₀ ∈ triHull2D (eval2DTri P τ) :=
      hEdgeSubHull τ hτ e he (openSegment_subset_segment ℝ _ _ hq₀_open')
    have hConfEq := hConf.2.2.2 (eval2DTri P τ) (List.mem_map_of_mem hτ)
      (eval2DTri P τ') (List.mem_map_of_mem hτ')
    have hq₀_inter : q₀ ∈ convexHull ℝ (V_τ ∩ V_τ') := by
      have hmem : q₀ ∈ triHull2D (eval2DTri P τ) ∩ triHull2D (eval2DTri P τ') := ⟨hq₀_τ, hq₀_τ'⟩
      rwa [hConfEq] at hmem
    have hPe1_Vτ : getP e.1 ∈ V_τ := by
      rcases he1_v with h | h | h <;> simp [h, V_τ]
    have hPe2_Vτ : getP e.2 ∈ V_τ := by
      rcases he2_v with h | h | h <;> simp [h, V_τ]
    obtain ⟨⟨_, hPe1_Vτ'⟩, ⟨_, hPe2_Vτ'⟩⟩ := hOpenSegSupp (eval2DTri P τ) (hDetEar τ hτ)
      (getP e.1) (getP e.2) hPe1_Vτ hPe2_Vτ hPe_ne (V_τ ∩ V_τ') Set.inter_subset_left
      ⟨q₀, hq₀_open', hq₀_inter⟩
    simp only [V_τ', Set.mem_insert_iff, Set.mem_singleton_iff] at hPe1_Vτ' hPe2_Vτ'
    have he1_in_τ' : e.1 = τ'.1 ∨ e.1 = τ'.2.1 ∨ e.1 = τ'.2.2 := by
      rcases hPe1_Vτ' with h | h | h
      · exact Or.inl (hP_inj e.1 τ'.1 h)
      · exact Or.inr (Or.inl (hP_inj e.1 τ'.2.1 h))
      · exact Or.inr (Or.inr (hP_inj e.1 τ'.2.2 h))
    have he2_in_τ' : e.2 = τ'.1 ∨ e.2 = τ'.2.1 ∨ e.2 = τ'.2.2 := by
      rcases hPe2_Vτ' with h | h | h
      · exact Or.inl (hP_inj e.2 τ'.1 h)
      · exact Or.inr (Or.inl (hP_inj e.2 τ'.2.1 h))
      · exact Or.inr (Or.inr (hP_inj e.2 τ'.2.2 h))
    have hTwin : (e.2, e.1) ∈ fEdges τ' := by
      rcases e with ⟨u, v⟩
      dsimp only at he_ne he he1_in_τ' he2_in_τ' ⊢
      rcases he1_in_τ' with rfl | rfl | rfl <;> rcases he2_in_τ' with h2 | h2 | h2
      · exact False.elim (he_ne h2.symm)
      · exfalso
        apply hτ'_ne
        refine (hSameDirEdgeEq τ hτ τ' hτ' (τ'.1, v) he ?_).symm
        rw [h2]; simp [fEdges]
      · rw [h2]; simp [fEdges]
      · rw [h2]; simp [fEdges]
      · exact False.elim (he_ne h2.symm)
      · exfalso
        apply hτ'_ne
        refine (hSameDirEdgeEq τ hτ τ' hτ' (τ'.2.1, v) he ?_).symm
        rw [h2]; simp [fEdges]
      · exfalso
        apply hτ'_ne
        refine (hSameDirEdgeEq τ hτ τ' hτ' (τ'.2.2, v) he ?_).symm
        rw [h2]; simp [fEdges]
      · rw [h2]; simp [fEdges]
      · exact False.elim (he_ne h2.symm)
    have hDisjOpen : Disjoint (openSegment ℝ (getP e.1) (getP e.2)) (polyEdgeSet2D P) := by
      rw [Set.disjoint_left]
      intro z hz_open hz_poly
      rw [openSegment_eq_image] at hz_open
      rcases hz_open with ⟨s, ⟨hs_pos, hs_lt⟩, rfl⟩
      have hs'_mem : 1 - s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      obtain ⟨δ₁, hδ₁_pos, hHalf₁, _, _⟩ := hEdgeNudge (eval2DTri P τ) (hDetEar τ hτ)
        (getP e.1) (getP e.2) he_eval s ⟨hs_pos, hs_lt⟩
      obtain ⟨δ₂, hδ₂_pos, hHalf₂, _, _⟩ := hEdgeNudge (eval2DTri P τ') (hDetEar τ' hτ')
        (getP e.2) (getP e.1) (hEdgeEvalMem τ' (e.2, e.1) hTwin).1 (1 - s) hs'_mem
      have hz_sym : (1 - (1 - s)) • getP e.2 + (1 - s) • getP e.1 =
          (1 - s) • getP e.1 + s • getP e.2 := by module
      rw [hz_sym] at hHalf₂
      let r_z : ℝ := min δ₁ δ₂
      have hr_z_pos : 0 < r_z := lt_min hδ₁_pos hδ₂_pos
      obtain ⟨y, hy_ball, hy_not_D⟩ := hExtWitness _ hz_poly r_z hr_z_pos
      apply hy_not_D
      rcases le_total 0 (det2D (getP e.2 - getP e.1) (y - getP e.1)) with hge | hle
      · exact Set.mem_biUnion (List.mem_map_of_mem hτ)
          (hHalf₁ y (Metric.ball_subset_ball (min_le_left _ _) hy_ball) hge)
      · have hge' : 0 ≤ det2D (getP e.1 - getP e.2) (y - getP e.2) := by
          have hanti : det2D (getP e.1 - getP e.2) (y - getP e.2) =
              -det2D (getP e.2 - getP e.1) (y - getP e.1) := by
            dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
          linarith
        exact Set.mem_biUnion (List.mem_map_of_mem hτ')
          (hHalf₂ y (Metric.ball_subset_ball (min_le_right _ _) hy_ball) hge')
    have hWRayOpen : ∀ p ∈ openSegment ℝ (getP e.1) (getP e.2), wRay P p = 1 := by
      intro p hp
      have hp_not : p ∉ polyEdgeSet2D P := Set.disjoint_left.mp hDisjOpen hp
      have hp_D : p ∈ D :=
        Set.mem_biUnion (List.mem_map_of_mem hτ)
          (hEdgeSubHull τ hτ e he (openSegment_subset_segment ℝ _ _ hp))
      exact (hPT_inD p hp_not).mp hp_D
    refine ⟨⟨τ', hτ', hTwin⟩, hDisjOpen, hWRayOpen, ?_⟩
    intro hlt
    let z_mid : ℝ × ℝ := (1 / 2 : ℝ) • getP e.1 + (1 / 2 : ℝ) • getP e.2
    have hz_mid_open : z_mid ∈ openSegment ℝ (getP e.1) (getP e.2) := by
      rw [openSegment_eq_image]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp only [z_mid]; norm_num⟩
    have hz_mid_not : z_mid ∉ polyEdgeSet2D P := Set.disjoint_left.mp hDisjOpen hz_mid_open
    have he1_lt : e.1.val < m := e.1.isLt
    have he2_lt : e.2.val < m := e.2.isLt
    constructor
    · by_contra hNot2
      have hsucc : (e.1.val + 1) % m = e.2.val := by
        have hEq1 : e.2.val = e.1.val + 1 := by omega
        rw [← hEq1, Nat.mod_eq_of_lt he2_lt]
      have hPe2_eq : P[(e.1.val + 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt e.1.isLt)) = getP e.2 :=
        show getP ⟨(e.1.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt e.1.isLt)⟩ = getP e.2 from
          congrArg getP (Fin.ext hsucc)
      apply hz_mid_not
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      refine ⟨e.1, ?_⟩
      rw [hPe2_eq]
      exact openSegment_subset_segment ℝ _ _ hz_mid_open
    · by_contra hNotWrap
      have hu0 : e.1.val = 0 := by omega
      have hv_end : e.2.val + 1 = m := by omega
      have hsucc : (e.2.val + 1) % m = e.1.val := by
        rw [hv_end, hu0, Nat.mod_self]
      have hPe1_eq : P[(e.2.val + 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt e.2.isLt)) = getP e.1 :=
        show getP ⟨(e.2.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt e.2.isLt)⟩ = getP e.1 from
          congrArg getP (Fin.ext hsucc)
      apply hz_mid_not
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      refine ⟨e.2, ?_⟩
      rw [hPe1_eq, segment_symm]
      exact openSegment_subset_segment ℝ _ _ hz_mid_open

  have hInterleaveDisj : ∀ τ₁ ∈ ear_idx, ∀ e₁ ∈ fEdges τ₁,
      ∀ τ₂ ∈ ear_idx, ∀ e₂ ∈ fEdges τ₂,
        e₁.1.val < e₂.1.val → e₂.1.val < e₁.2.val → e₁.2.val < e₂.2.val →
        Disjoint (segment ℝ (getP e₁.1) (getP e₁.2))
          (segment ℝ (getP e₂.1) (getP e₂.2)) := by
    intro τ₁ hτ₁ e₁ he₁ τ₂ hτ₂ e₂ he₂ h12 h21 h12'
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hne_11_21 : e₁.1 ≠ e₂.1 := fun h => by have := congrArg Fin.val h; omega
    have hne_11_12 : e₁.1 ≠ e₁.2 := fun h => by have := congrArg Fin.val h; omega
    have hne_11_22 : e₁.1 ≠ e₂.2 := fun h => by have := congrArg Fin.val h; omega
    have hne_21_12 : e₂.1 ≠ e₁.2 := fun h => by have := congrArg Fin.val h; omega
    have hne_21_22 : e₂.1 ≠ e₂.2 := fun h => by have := congrArg Fin.val h; omega
    have hne_12_22 : e₁.2 ≠ e₂.2 := fun h => by have := congrArg Fin.val h; omega
    obtain ⟨_, he11_v, he12_v⟩ := hEdgeEvalMem τ₁ e₁ he₁
    obtain ⟨_, he21_v, he22_v⟩ := hEdgeEvalMem τ₂ e₂ he₂
    rw [← insert_endpoints_openSegment] at hx₁ hx₂
    simp only [Set.mem_insert_iff] at hx₁ hx₂
    have hx₁_open : x ∈ openSegment ℝ (getP e₁.1) (getP e₁.2) := by
      rcases hx₁ with rfl | rfl | h_open1
      · rcases hx₂ with hEq | hEq | h_open2
        · exact False.elim (hne_11_21 (hP_inj e₁.1 e₂.1 hEq))
        · exact False.elim (hne_11_22 (hP_inj e₁.1 e₂.2 hEq))
        · exact False.elim (hNoVertOnOpenEdge τ₂ hτ₂ e₂ he₂ τ₁ hτ₁ e₁.1 he11_v h_open2)
      · rcases hx₂ with hEq | hEq | h_open2
        · exact False.elim (hne_21_12 (hP_inj e₂.1 e₁.2 hEq.symm))
        · exact False.elim (hne_12_22 (hP_inj e₁.2 e₂.2 hEq))
        · exact False.elim (hNoVertOnOpenEdge τ₂ hτ₂ e₂ he₂ τ₁ hτ₁ e₁.2 he12_v h_open2)
      · exact h_open1
    have hx₂_open : x ∈ openSegment ℝ (getP e₂.1) (getP e₂.2) := by
      rcases hx₂ with rfl | rfl | h_open2
      · exact False.elim (hNoVertOnOpenEdge τ₁ hτ₁ e₁ he₁ τ₂ hτ₂ e₂.1 he21_v hx₁_open)
      · exact False.elim (hNoVertOnOpenEdge τ₁ hτ₁ e₁ he₁ τ₂ hτ₂ e₂.2 he22_v hx₁_open)
      · exact h_open2
    let V_1 : Set (ℝ × ℝ) := {getP τ₁.1, getP τ₁.2.1, getP τ₁.2.2}
    let V_2 : Set (ℝ × ℝ) := {getP τ₂.1, getP τ₂.2.1, getP τ₂.2.2}
    have hx_t1 : x ∈ triHull2D (eval2DTri P τ₁) :=
      hEdgeSubHull τ₁ hτ₁ e₁ he₁ (openSegment_subset_segment ℝ _ _ hx₁_open)
    have hx_t2 : x ∈ triHull2D (eval2DTri P τ₂) :=
      hEdgeSubHull τ₂ hτ₂ e₂ he₂ (openSegment_subset_segment ℝ _ _ hx₂_open)
    have hConfEq := hConf.2.2.2 (eval2DTri P τ₁) (List.mem_map_of_mem hτ₁)
      (eval2DTri P τ₂) (List.mem_map_of_mem hτ₂)
    have hx_inter : x ∈ convexHull ℝ (V_1 ∩ V_2) := by
      have hmem : x ∈ triHull2D (eval2DTri P τ₁) ∩ triHull2D (eval2DTri P τ₂) := ⟨hx_t1, hx_t2⟩
      rwa [hConfEq] at hmem
    have hPe11_V1 : getP e₁.1 ∈ V_1 := by
      rcases he11_v with h | h | h <;> simp [h, V_1]
    have hPe12_V1 : getP e₁.2 ∈ V_1 := by
      rcases he12_v with h | h | h <;> simp [h, V_1]
    obtain ⟨⟨_, hPe11_V2⟩, ⟨_, hPe12_V2⟩⟩ := hOpenSegSupp (eval2DTri P τ₁) (hDetEar τ₁ hτ₁)
      (getP e₁.1) (getP e₁.2) hPe11_V1 hPe12_V1 (hEdgeNe τ₁ hτ₁ e₁ he₁).2
      (V_1 ∩ V_2) Set.inter_subset_left ⟨x, hx₁_open, hx_inter⟩
    simp only [V_2, Set.mem_insert_iff, Set.mem_singleton_iff] at hPe11_V2 hPe12_V2
    let F₃ : Finset (Fin m) := {τ₂.1, τ₂.2.1, τ₂.2.2}
    let F₄ : Finset (Fin m) := {e₁.1, e₂.1, e₁.2, e₂.2}
    have he11_F3 : e₁.1 ∈ F₃ := by
      rcases hPe11_V2 with h | h | h
      · simp [F₃, hP_inj e₁.1 τ₂.1 h]
      · simp [F₃, hP_inj e₁.1 τ₂.2.1 h]
      · simp [F₃, hP_inj e₁.1 τ₂.2.2 h]
    have he12_F3 : e₁.2 ∈ F₃ := by
      rcases hPe12_V2 with h | h | h
      · simp [F₃, hP_inj e₁.2 τ₂.1 h]
      · simp [F₃, hP_inj e₁.2 τ₂.2.1 h]
      · simp [F₃, hP_inj e₁.2 τ₂.2.2 h]
    have he21_F3 : e₂.1 ∈ F₃ := by
      rcases he21_v with h | h | h <;> simp [h, F₃]
    have he22_F3 : e₂.2 ∈ F₃ := by
      rcases he22_v with h | h | h <;> simp [h, F₃]
    have hSubF : F₄ ⊆ F₃ := by
      intro u hu
      simp only [F₄, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact he11_F3
      · exact he21_F3
      · exact he12_F3
      · exact he22_F3
    have hCard4 : F₄.card = 4 := by
      dsimp only [F₄]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne_12_22]
      · simp [hne_21_12, hne_21_22]
      · simp [hne_11_21, hne_11_12, hne_11_22]
    have hCard3 : F₃.card ≤ 3 := by
      dsimp only [F₃]
      calc ({τ₂.1, τ₂.2.1, τ₂.2.2} : Finset (Fin m)).card
          ≤ ({τ₂.2.1, τ₂.2.2} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({τ₂.2.2} : Finset (Fin m)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    have hLe := Finset.card_le_card hSubF
    omega

  
  
  
  let edgeAt : Fin m → Set (ℝ × ℝ) :=
    fun k => segment ℝ (getP k) (P[(k.val + 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))

  have hClosedSeg : ∀ a b : ℝ × ℝ, IsClosed (segment ℝ a b) := by
    intro a b
    rw [← convexHull_pair]
    exact (Set.Finite.isCompact_convexHull ℝ ((Set.finite_singleton b).insert a)).isClosed

  have hBdryRayLaw : ∀ τ ∈ ear_idx, ∀ e ∈ fEdges τ,
      openSegment ℝ (getP e.1) (getP e.2) ⊆ polyEdgeSet2D P →
      ∃ lam : ℝ, 1 ≤ lam ∧
        getP e.2 - getP e.1 =
          lam • (P[(e.1.val + 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt e.1.isLt)) - getP e.1) ∧
        (1 < lam → ∀ τ' ∈ ear_idx, ∀ w : Fin m,
          (w = τ'.1 ∨ w = τ'.2.1 ∨ w = τ'.2.2) → w.val ≠ (e.1.val + 1) % m) := by
    intro τ hτ e he hSub
    obtain ⟨he_ne, hPe_ne⟩ := hEdgeNe τ hτ e he
    obtain ⟨he_eval, _, _⟩ := hEdgeEvalMem τ e he
    let u : Fin m := e.1
    let v : Fin m := e.2
    let u_next : Fin m := ⟨(u.val + 1) % m, Nat.mod_lt _ hm_pos⟩
    let u_prev : Fin m := ⟨(u.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩
    have hu_lt : u.val < m := u.isLt
    have hprev_succ : (u_prev.val + 1) % m = u.val := by
      dsimp only [u_prev]
      have hsum : u.val + m - 1 + 1 = u.val + m := by omega
      calc ((u.val + m - 1) % m + 1) % m
          = (u.val + m - 1 + 1) % m := Nat.mod_add_mod _ _ _
        _ = (u.val + m) % m := by rw [hsum]
        _ = u.val % m := Nat.add_mod_right _ _
        _ = u.val := Nat.mod_eq_of_lt hu_lt
    have hIncU : ∀ k : Fin m, getP u ∈ edgeAt k → k = u ∨ k = u_prev := by
      intro k hku
      rcases (hVertInc u k).mp hku with huk | hukn
      · exact Or.inl (Fin.ext huk.symm)
      · right
        apply Fin.ext
        dsimp only [u_prev]
        have hk_lt : k.val < m := k.isLt
        by_cases hk1 : k.val + 1 < m
        · have hmod : (k.val + 1) % m = k.val + 1 := Nat.mod_eq_of_lt hk1
          have hu_eq : u.val = k.val + 1 := hukn.trans hmod
          have hsum : u.val + m - 1 = k.val + m := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hk_lt]
        · have hk_end : k.val + 1 = m := by omega
          have hu_zero : u.val = 0 := by rw [hukn, hk_end, Nat.mod_self]
          have hsub : u.val + m - 1 = k.val := by omega
          rw [hsub, Nat.mod_eq_of_lt hk_lt]
    let F_far : Finset (Fin m) := (Finset.univ.erase u).erase u_prev
    let E_far : Set (ℝ × ℝ) := ⋃ k ∈ F_far, edgeAt k
    have hClosedFar : IsClosed E_far :=
      isClosed_biUnion_finset (fun k _ => hClosedSeg _ _)
    have hPu_not_far : getP u ∉ E_far := by
      simp only [E_far, Set.mem_iUnion]
      rintro ⟨k, hk_far, hku⟩
      have hne_prev : k ≠ u_prev := (Finset.mem_erase.mp hk_far).1
      have hne_u : k ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hk_far).2).1
      rcases hIncU k hku with rfl | rfl
      · exact hne_u rfl
      · exact hne_prev rfl
    obtain ⟨r_u, hr_u_pos, hBallFar⟩ :=
      Metric.isOpen_iff.mp hClosedFar.isOpen_compl (getP u) hPu_not_far
    have huv_pos1 : 0 < ‖getP v - getP u‖ + 1 := by linarith [norm_nonneg (getP v - getP u)]
    have h2uv_pos : 0 < 2 * (‖getP v - getP u‖ + 1) := by linarith
    let s₀ : ℝ := min (1 / 2 : ℝ) (r_u / (2 * (‖getP v - getP u‖ + 1)))
    have hs₀_pos : 0 < s₀ := lt_min (by norm_num) (div_pos hr_u_pos h2uv_pos)
    have hs₀_le12 : s₀ ≤ 1 / 2 := min_le_left _ _
    let p_s0 : ℝ × ℝ := (1 - s₀) • getP u + s₀ • getP v
    have hp_s0_open : p_s0 ∈ openSegment ℝ (getP u) (getP v) := by
      rw [openSegment_eq_image]
      exact ⟨s₀, ⟨hs₀_pos, lt_of_le_of_lt hs₀_le12 (by norm_num)⟩, rfl⟩
    have hp_s0_ball : p_s0 ∈ Metric.ball (getP u) r_u := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hvec : p_s0 - getP u = s₀ • (getP v - getP u) := by dsimp only [p_s0]; module
      have hmul : s₀ * (2 * (‖getP v - getP u‖ + 1)) ≤ r_u :=
        (le_div_iff₀ h2uv_pos).mp (min_le_right _ _)
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hs₀_pos]
      calc s₀ * ‖getP v - getP u‖
          < s₀ * (‖getP v - getP u‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hs₀_pos
        _ = (1 / 2 : ℝ) * (s₀ * (2 * (‖getP v - getP u‖ + 1))) := by ring
        _ ≤ (1 / 2 : ℝ) * r_u := mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ < r_u := by linarith
    have hp_s0_ne_u : p_s0 ≠ getP u := (hOpenSegNeEnd _ _ _ hPe_ne hp_s0_open).1
    have hp_s0_poly : p_s0 ∈ polyEdgeSet2D P := hSub hp_s0_open
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hp_s0_poly
    rcases hp_s0_poly with ⟨k₀, hpk₀⟩
    have hk₀_cases : k₀ = u ∨ k₀ = u_prev := by
      by_contra hNot
      have hNot1 : k₀ ≠ u := fun h => hNot (Or.inl h)
      have hNot2 : k₀ ≠ u_prev := fun h => hNot (Or.inr h)
      have hk₀_far : k₀ ∈ F_far :=
        Finset.mem_erase.mpr ⟨hNot2, Finset.mem_erase.mpr ⟨hNot1, Finset.mem_univ k₀⟩⟩
      exact hBallFar hp_s0_ball (Set.mem_biUnion hk₀_far hpk₀)
    have hp_s0_on_u : p_s0 ∈ edgeAt u := by
      rcases hk₀_cases with rfl | rfl
      · exact hpk₀
      · exfalso
        have hPe_prev : P[(u_prev.val + 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt u_prev.isLt)) =
            getP u :=
          show getP ⟨(u_prev.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt u_prev.isLt)⟩ = getP u from
            congrArg getP (Fin.ext hprev_succ)
        change p_s0 ∈ segment ℝ (getP u_prev) _ at hpk₀
        rw [hPe_prev, segment_eq_image] at hpk₀
        rcases hpk₀ with ⟨θ, ⟨hθ_lo, hθ_hi⟩, hθ_eq⟩
        have hθ_lt1 : θ < 1 := by
          rcases lt_or_eq_of_le hθ_hi with hlt | rfl
          · exact hlt
          · exfalso
            apply hp_s0_ne_u
            rw [← hθ_eq]
            simp
        let s₁ : ℝ := s₀ / 2
        let θ' : ℝ := (1 + θ) / 2
        have hs₁_mem : s₁ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos hs₀_pos (by norm_num), by dsimp only [s₁]; linarith⟩
        have hθ'_mem : θ' ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨by dsimp only [θ']; linarith, by dsimp only [θ']; linarith⟩
        let p_s1 : ℝ × ℝ := (1 - s₁) • getP u + s₁ • getP v
        have hp_s1_prev : (1 - θ') • getP u_prev + θ' • getP u = p_s1 := by
          have hmid : p_s1 = (1 / 2 : ℝ) • getP u + (1 / 2 : ℝ) • p_s0 := by
            dsimp only [p_s1, s₁, p_s0]; module
          rw [hmid, ← hθ_eq]
          dsimp only [θ']
          module
        let κ : ℝ := s₁ / (1 - θ')
        have h1θ'_pos : 0 < 1 - θ' := sub_pos.mpr hθ'_mem.2
        have hκ_pos : 0 < κ := div_pos hs₁_mem.1 h1θ'_pos
        have hκ_ne : κ ≠ 0 := ne_of_gt hκ_pos
        have hVecPrev : getP u - getP u_prev = (-κ) • (getP v - getP u) := by
          have hlin : (1 - θ') • (getP u - getP u_prev) = (-s₁) • (getP v - getP u) := by
            calc (1 - θ') • (getP u - getP u_prev)
                = getP u - ((1 - θ') • getP u_prev + θ' • getP u) := by module
              _ = getP u - p_s1 := by rw [hp_s1_prev]
              _ = (-s₁) • (getP v - getP u) := by dsimp only [p_s1]; module
          have h1θ'_ne : 1 - θ' ≠ 0 := ne_of_gt h1θ'_pos
          calc getP u - getP u_prev
              = (1 - θ')⁻¹ • ((1 - θ') • (getP u - getP u_prev)) := by
                  rw [inv_smul_smul₀ h1θ'_ne]
            _ = (1 - θ')⁻¹ • ((-s₁) • (getP v - getP u)) := by rw [hlin]
            _ = (-κ) • (getP v - getP u) := by
                  dsimp only [κ]
                  rw [smul_smul]
                  congr 1
                  field_simp [h1θ'_ne]
        let nL_tri : ℝ × ℝ := (-((getP v).2 - (getP u).2), (getP v).1 - (getP u).1)
        let nL_prev : ℝ × ℝ := (-((getP u).2 - (getP u_prev).2), (getP u).1 - (getP u_prev).1)
        have hnL_rel : nL_prev = (-κ) • nL_tri := by
          have h1 := congrArg Prod.fst hVecPrev
          have h2 := congrArg Prod.snd hVecPrev
          simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
          ext <;> dsimp only [nL_prev, nL_tri, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          · rw [h2]; ring
          · exact h1
        obtain ⟨δ_tri, hδ_tri_pos, _, hTriIn, _⟩ :=
          hEdgeNudge (eval2DTri P τ) (hDetEar τ hτ) (getP u) (getP v) he_eval s₁ hs₁_mem
        obtain ⟨η₀, hη₀_pos, hJumpPrev⟩ := hOpenJump u_prev θ' hθ'_mem
        have hmin_pos : 0 < min η₀ (δ_tri / κ) := lt_min hη₀_pos (div_pos hδ_tri_pos hκ_pos)
        let η₂ : ℝ := (1 / 2 : ℝ) * min η₀ (δ_tri / κ)
        have hη₂_pos : 0 < η₂ := mul_pos (by norm_num) hmin_pos
        have hη₂_lt : η₂ < η₀ := by
          calc η₂ = (1 / 2 : ℝ) * min η₀ (δ_tri / κ) := rfl
            _ < 1 * min η₀ (δ_tri / κ) := mul_lt_mul_of_pos_right (by norm_num) hmin_pos
            _ ≤ η₀ := by rw [one_mul]; exact min_le_left _ _
        let η₁ : ℝ := κ * η₂
        have hη₁_pos : 0 < η₁ := mul_pos hκ_pos hη₂_pos
        have hη₁_lt : η₁ < δ_tri := by
          have hmul : κ * min η₀ (δ_tri / κ) ≤ δ_tri := by
            have := mul_le_mul_of_nonneg_left (min_le_right η₀ (δ_tri / κ)) (le_of_lt hκ_pos)
            rwa [mul_div_cancel₀ _ hκ_ne] at this
          calc η₁ = (1 / 2 : ℝ) * (κ * min η₀ (δ_tri / κ)) := by dsimp only [η₁, η₂]; ring
            _ ≤ (1 / 2 : ℝ) * δ_tri := mul_le_mul_of_nonneg_left hmul (by norm_num)
            _ < 1 * δ_tri := mul_lt_mul_of_pos_right (by norm_num) hδ_tri_pos
            _ = δ_tri := one_mul _
        have hInD : p_s1 + η₁ • nL_tri ∈ D :=
          Set.mem_biUnion (List.mem_map_of_mem hτ) (hTriIn η₁ ⟨hη₁_pos, hη₁_lt⟩).1
        obtain ⟨hp_plus_not, hp_minus_not, hw_diff⟩ := hJumpPrev η₂ ⟨hη₂_pos, hη₂_lt⟩
        have hJump_p0 : (1 - θ') • (P[u_prev.val]'u_prev.isLt) +
            θ' • (P[(u_prev.val + 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt u_prev.isLt))) =
            p_s1 := by
          rw [hPe_prev]; exact hp_s1_prev
        have hJump_nL : (-((P[(u_prev.val + 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt u_prev.isLt))).2 -
              (P[u_prev.val]'u_prev.isLt).2),
            (P[(u_prev.val + 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt u_prev.isLt))).1 -
              (P[u_prev.val]'u_prev.isLt).1) = nL_prev := by
          rw [hPe_prev]
        change _ + η₂ • _ ∉ polyEdgeSet2D P at hp_plus_not
        change _ - η₂ • _ ∉ polyEdgeSet2D P at hp_minus_not
        change wRay P (_ + η₂ • _) - wRay P (_ - η₂ • _) = 1 at hw_diff
        rw [hJump_p0, hJump_nL] at hp_plus_not hp_minus_not hw_diff
        have hPtEq : p_s1 - η₂ • nL_prev = p_s1 + η₁ • nL_tri := by
          rw [hnL_rel]
          dsimp only [η₁]
          module
        have hw_zero : wRay P (p_s1 - η₂ • nL_prev) = 0 := by
          rcases hPT_bin (p_s1 + η₂ • nL_prev) with h1 | h1 <;>
          rcases hPT_bin (p_s1 - η₂ • nL_prev) with h2 | h2 <;> omega
        rw [hPtEq] at hp_minus_not hw_zero
        have hw_one : wRay P (p_s1 + η₁ • nL_tri) = 1 :=
          (hPT_inD _ hp_minus_not).mp hInD
        omega
    change p_s0 ∈ segment ℝ (getP u) (getP u_next) at hp_s0_on_u
    rw [segment_eq_image] at hp_s0_on_u
    rcases hp_s0_on_u with ⟨θ, ⟨hθ_lo, _⟩, hθ_eq⟩
    have hθ_pos : 0 < θ := by
      rcases eq_or_lt_of_le hθ_lo with rfl | hpos
      · exfalso
        apply hp_s0_ne_u
        rw [← hθ_eq]; simp
      · exact hpos
    let lam : ℝ := θ / s₀
    have hlam_pos : 0 < lam := div_pos hθ_pos hs₀_pos
    have hs₀_ne : s₀ ≠ 0 := ne_of_gt hs₀_pos
    have hVecEq : getP v - getP u = lam • (getP u_next - getP u) := by
      have hlin : s₀ • (getP v - getP u) = θ • (getP u_next - getP u) := by
        calc s₀ • (getP v - getP u)
            = p_s0 - getP u := by dsimp only [p_s0]; module
          _ = ((1 - θ) • getP u + θ • getP u_next) - getP u := by rw [← hθ_eq]
          _ = θ • (getP u_next - getP u) := by module
      calc getP v - getP u
          = s₀⁻¹ • (s₀ • (getP v - getP u)) := by rw [inv_smul_smul₀ hs₀_ne]
        _ = s₀⁻¹ • (θ • (getP u_next - getP u)) := by rw [hlin]
        _ = lam • (getP u_next - getP u) := by
            dsimp only [lam]
            rw [smul_smul, div_eq_inv_mul]
    have hlam_ge1 : 1 ≤ lam := by
      by_contra hNotGe
      have hlam_lt1 : lam < 1 := lt_of_not_ge hNotGe
      have hPv_seg : getP v ∈ segment ℝ (getP u) (getP u_next) := by
        rw [segment_eq_image]
        refine ⟨lam, ⟨le_of_lt hlam_pos, le_of_lt hlam_lt1⟩, ?_⟩
        calc (1 - lam) • getP u + lam • getP u_next
            = getP u + lam • (getP u_next - getP u) := by module
          _ = getP u + (getP v - getP u) := by rw [← hVecEq]
          _ = getP v := by abel
      rcases (hVertInc v u).mp hPv_seg with hvu | hvun
      · exact he_ne (Fin.ext hvu).symm
      · have hv_eq_un : v = u_next := Fin.ext hvun
        rw [hv_eq_un] at hVecEq
        have hsmul0 : (1 - lam) • (getP u_next - getP u) = 0 := by
          calc (1 - lam) • (getP u_next - getP u)
              = (getP u_next - getP u) - lam • (getP u_next - getP u) := by module
            _ = (getP u_next - getP u) - (getP u_next - getP u) := by rw [← hVecEq]
            _ = 0 := sub_self _
        rcases smul_eq_zero.mp hsmul0 with h1lam | hdiff0
        · exact absurd (sub_eq_zero.mp h1lam).symm (ne_of_lt hlam_lt1)
        · exact hSimp.2.1 u (sub_eq_zero.mp hdiff0).symm
    refine ⟨lam, hlam_ge1, hVecEq, ?_⟩
    intro hlam_gt1 τ' hτ' w hw hweq
    have hw_eq_un : w = u_next := Fin.ext hweq
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
    have hPun_open : getP w ∈ openSegment ℝ (getP u) (getP v) := by
      rw [hw_eq_un, openSegment_eq_image]
      refine ⟨lam⁻¹, ⟨inv_pos.mpr hlam_pos, inv_lt_one_of_one_lt₀ hlam_gt1⟩, ?_⟩
      calc (1 - lam⁻¹) • getP u + lam⁻¹ • getP v
          = getP u + lam⁻¹ • (getP v - getP u) := by module
        _ = getP u + lam⁻¹ • (lam • (getP u_next - getP u)) := by rw [hVecEq]
        _ = getP u + (getP u_next - getP u) := by rw [inv_smul_smul₀ hlam_ne]
        _ = getP u_next := by abel
    exact hNoVertOnOpenEdge τ hτ e he τ' hτ' w hw hPun_open

  have hBdryFstInj : ∀ τ₁ ∈ ear_idx, ∀ e₁ ∈ fEdges τ₁,
      ∀ τ₂ ∈ ear_idx, ∀ e₂ ∈ fEdges τ₂,
        openSegment ℝ (getP e₁.1) (getP e₁.2) ⊆ polyEdgeSet2D P →
        openSegment ℝ (getP e₂.1) (getP e₂.2) ⊆ polyEdgeSet2D P →
        e₁.1 = e₂.1 → e₁ = e₂ := by
    intro τ₁ hτ₁ e₁ he₁ τ₂ hτ₂ e₂ he₂ hSub₁ hSub₂ he1_eq
    obtain ⟨lam₁, hlam₁_ge, hVec₁, _⟩ := hBdryRayLaw τ₁ hτ₁ e₁ he₁ hSub₁
    obtain ⟨lam₂, hlam₂_ge, hVec₂, _⟩ := hBdryRayLaw τ₂ hτ₂ e₂ he₂ hSub₂
    let u : Fin m := e₁.1
    let u_next : Fin m := ⟨(u.val + 1) % m, Nat.mod_lt _ hm_pos⟩
    have he₂_fst : e₂.1 = u := he1_eq.symm
    have hVec₁' : getP e₁.2 - getP u = lam₁ • (getP u_next - getP u) := hVec₁
    have hVec₂' : getP e₂.2 - getP u = lam₂ • (getP u_next - getP u) := by
      have h_un : P[(e₂.1.val + 1) % m]'(Nat.mod_lt _ (Nat.zero_lt_of_lt e₂.1.isLt)) =
          getP u_next :=
        show getP ⟨(e₂.1.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt e₂.1.isLt)⟩ = getP u_next from
          congrArg getP (Fin.ext (show (e₂.1.val + 1) % m = (u.val + 1) % m by rw [he₂_fst]))
      have h_u : getP e₂.1 = getP u := congrArg getP he₂_fst
      simpa only [h_un, h_u] using hVec₂
    have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le one_pos hlam₁_ge
    have hlam₂_pos : 0 < lam₂ := lt_of_lt_of_le one_pos hlam₂_ge
    have hlam₁_ne : lam₁ ≠ 0 := ne_of_gt hlam₁_pos
    have hlam₂_ne : lam₂ ≠ 0 := ne_of_gt hlam₂_pos
    let s₁ : ℝ := 1 / (2 * lam₁)
    let s₂ : ℝ := 1 / (2 * lam₂)
    have hs₁_mem : s₁ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hs₂_mem : s₂ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    let mid_u : ℝ × ℝ := (1 / 2 : ℝ) • getP u + (1 / 2 : ℝ) • getP u_next
    let nL_u : ℝ × ℝ := (-((getP u_next).2 - (getP u).2), (getP u_next).1 - (getP u).1)
    have hz₁_eq : (1 - s₁) • getP u + s₁ • getP e₁.2 = mid_u := by
      calc (1 - s₁) • getP u + s₁ • getP e₁.2
          = getP u + s₁ • (getP e₁.2 - getP u) := by module
        _ = getP u + s₁ • (lam₁ • (getP u_next - getP u)) := by rw [hVec₁']
        _ = getP u + (s₁ * lam₁) • (getP u_next - getP u) := by rw [smul_smul]
        _ = getP u + (1 / 2 : ℝ) • (getP u_next - getP u) := by
              have hmul : s₁ * lam₁ = 1 / 2 := by dsimp only [s₁]; field_simp [hlam₁_ne]
              rw [hmul]
        _ = mid_u := by dsimp only [mid_u]; module
    have hz₂_eq : (1 - s₂) • getP u + s₂ • getP e₂.2 = mid_u := by
      calc (1 - s₂) • getP u + s₂ • getP e₂.2
          = getP u + s₂ • (getP e₂.2 - getP u) := by module
        _ = getP u + s₂ • (lam₂ • (getP u_next - getP u)) := by rw [hVec₂']
        _ = getP u + (s₂ * lam₂) • (getP u_next - getP u) := by rw [smul_smul]
        _ = getP u + (1 / 2 : ℝ) • (getP u_next - getP u) := by
              have hmul : s₂ * lam₂ = 1 / 2 := by dsimp only [s₂]; field_simp [hlam₂_ne]
              rw [hmul]
        _ = mid_u := by dsimp only [mid_u]; module
    have hnL₁_eq : (-((getP e₁.2).2 - (getP u).2), (getP e₁.2).1 - (getP u).1) = lam₁ • nL_u := by
      have h1 := congrArg Prod.fst hVec₁'
      have h2 := congrArg Prod.snd hVec₁'
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      ext <;> dsimp only [nL_u, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · rw [h2, mul_neg]
      · exact h1
    have hnL₂_eq : (-((getP e₂.2).2 - (getP u).2), (getP e₂.2).1 - (getP u).1) = lam₂ • nL_u := by
      have h1 := congrArg Prod.fst hVec₂'
      have h2 := congrArg Prod.snd hVec₂'
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      ext <;> dsimp only [nL_u, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · rw [h2, mul_neg]
      · exact h1
    have he₂_eval_u : (getP u, getP e₂.2) ∈
        [((eval2DTri P τ₂).1, (eval2DTri P τ₂).2.1),
         ((eval2DTri P τ₂).2.1, (eval2DTri P τ₂).2.2),
         ((eval2DTri P τ₂).2.2, (eval2DTri P τ₂).1)] := by
      simpa only [he₂_fst] using (hEdgeEvalMem τ₂ e₂ he₂).1
    obtain ⟨δ₁, hδ₁_pos, _, hIn₁, _⟩ := hEdgeNudge (eval2DTri P τ₁) (hDetEar τ₁ hτ₁)
      (getP u) (getP e₁.2) (hEdgeEvalMem τ₁ e₁ he₁).1 s₁ hs₁_mem
    obtain ⟨δ₂, hδ₂_pos, _, hIn₂, _⟩ := hEdgeNudge (eval2DTri P τ₂) (hDetEar τ₂ hτ₂)
      (getP u) (getP e₂.2) he₂_eval_u s₂ hs₂_mem
    have hmin_δ_pos : 0 < min δ₁ δ₂ := lt_min hδ₁_pos hδ₂_pos
    let η : ℝ := (1 / 2 : ℝ) * min δ₁ δ₂
    have hη_pos : 0 < η := mul_pos (by norm_num) hmin_δ_pos
    have hη_lt_min : η < min δ₁ δ₂ := by
      calc η = (1 / 2 : ℝ) * min δ₁ δ₂ := rfl
        _ < 1 * min δ₁ δ₂ := mul_lt_mul_of_pos_right (by norm_num) hmin_δ_pos
        _ = min δ₁ δ₂ := one_mul _
    have hη_lt1 : η < δ₁ := lt_of_lt_of_le hη_lt_min (min_le_left δ₁ δ₂)
    have hη_lt2 : η < δ₂ := lt_of_lt_of_le hη_lt_min (min_le_right δ₁ δ₂)
    have hη1_mem : η / lam₁ ∈ Set.Ioo (0 : ℝ) δ₁ :=
      ⟨div_pos hη_pos hlam₁_pos, lt_of_le_of_lt (div_le_self (le_of_lt hη_pos) hlam₁_ge) hη_lt1⟩
    have hη2_mem : η / lam₂ ∈ Set.Ioo (0 : ℝ) δ₂ :=
      ⟨div_pos hη_pos hlam₂_pos, lt_of_le_of_lt (div_le_self (le_of_lt hη_pos) hlam₂_ge) hη_lt2⟩
    have hPt1 : mid_u + η • nL_u ∈ triInt2D (eval2DTri P τ₁) := by
      have h := hIn₁ (η / lam₁) hη1_mem
      rw [hz₁_eq, hnL₁_eq, smul_smul, div_mul_cancel₀ _ hlam₁_ne] at h
      exact h
    have hPt2 : mid_u + η • nL_u ∈ triInt2D (eval2DTri P τ₂) := by
      have h := hIn₂ (η / lam₂) hη2_mem
      rw [hz₂_eq, hnL₂_eq, smul_smul, div_mul_cancel₀ _ hlam₂_ne] at h
      exact h
    have hτ_eq : τ₁ = τ₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hTriIntDisj τ₁ hτ₁ τ₂ hτ₂ hne) hPt1 hPt2
    subst hτ_eq
    obtain ⟨h12, h23, h31⟩ := hTauVertsNe τ₁ hτ₁
    dsimp only [fEdges] at he₁ he₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
    · rfl
    · exact False.elim (h12 he1_eq)
    · exact False.elim (h31 he1_eq.symm)
    · exact False.elim (h12 he1_eq.symm)
    · rfl
    · exact False.elim (h23 he1_eq)
    · exact False.elim (h31 he1_eq)
    · exact False.elim (h23 he1_eq.symm)
    · rfl

  
  
  
  let pB : (Fin m × Fin m) → Bool :=
    fun e => decide (openSegment ℝ (getP e.1) (getP e.2) ⊆ polyEdgeSet2D P)
  let B_dir : List (Fin m × Fin m) := dirEdges.filter pB
  let I_dir : List (Fin m × Fin m) := dirEdges.filter (fun e => !pB e)
  let pLt : (Fin m × Fin m) → Bool := fun e => decide (e.1.val < e.2.val)
  let intEdges : List (Fin m × Fin m) := I_dir.filter pLt
  let intEdges_rev : List (Fin m × Fin m) := I_dir.filter (fun e => !pLt e)

  have hDirLenAux : ∀ L : List (Fin m × Fin m × Fin m),
      (L.flatMap fEdges).length = 3 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons τ rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
      have hf : (fEdges τ).length = 3 := rfl
      omega
  have hDirLen : dirEdges.length = 3 * ear_idx.length := hDirLenAux ear_idx

  have hFilterPartition : ∀ {α : Type} (L : List α) (q : α → Bool),
      (L.filter q).length + (L.filter (fun x => !q x)).length = L.length := by
    intro α L q
    induction L with
    | nil => rfl
    | cons x xs ih =>
      cases hq : q x <;> simp [hq] <;> omega

  have hBI_len : B_dir.length + I_dir.length = dirEdges.length :=
    hFilterPartition dirEdges pB
  have hInt_len : intEdges.length + intEdges_rev.length = I_dir.length :=
    hFilterPartition I_dir pLt

  have hB_nodup : B_dir.Nodup := hDirEdgesNodup.filter pB
  have hI_nodup : I_dir.Nodup := hDirEdgesNodup.filter (fun e => !pB e)
  have hInt_nodup : intEdges.Nodup := hI_nodup.filter pLt
  have hIntRev_nodup : intEdges_rev.Nodup := hI_nodup.filter (fun e => !pLt e)
  have hSwap_nodup : (intEdges.map Prod.swap).Nodup := hInt_nodup.map Prod.swap_injective

  have hSwapInIdir : ∀ e ∈ I_dir, e.swap ∈ I_dir ∧ e.1.val ≠ e.2.val := by
    intro e heI
    obtain ⟨he_dir, hpB_false⟩ := List.mem_filter.mp heI
    have hNotSub : ¬ (openSegment ℝ (getP e.1) (getP e.2) ⊆ polyEdgeSet2D P) := by
      dsimp only [pB] at hpB_false
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hpB_false
    obtain ⟨τ, hτ, he_τ⟩ := List.mem_flatMap.mp he_dir
    obtain ⟨he_ne, _⟩ := hEdgeNe τ hτ e he_τ
    have hval_ne : e.1.val ≠ e.2.val := fun h => he_ne (Fin.ext h)
    obtain ⟨⟨τ', hτ', hTwin⟩, hDisj, _, _⟩ := hOffBdryProps τ hτ e he_τ hNotSub
    have hSwap_dir : e.swap ∈ dirEdges :=
      List.mem_flatMap.mpr ⟨τ', hτ', hTwin⟩
    have hSwapNotSub : ¬ (openSegment ℝ (getP e.swap.1) (getP e.swap.2) ⊆ polyEdgeSet2D P) := by
      intro hSubSwap
      have hmid_open : (1 / 2 : ℝ) • getP e.2 + (1 / 2 : ℝ) • getP e.1 ∈
          openSegment ℝ (getP e.2) (getP e.1) := by
        rw [openSegment_eq_image]
        exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      have hmid_poly : (1 / 2 : ℝ) • getP e.2 + (1 / 2 : ℝ) • getP e.1 ∈ polyEdgeSet2D P :=
        hSubSwap hmid_open
      rw [openSegment_symm] at hmid_open
      exact Set.disjoint_left.mp hDisj hmid_open hmid_poly
    have hSwapI : e.swap ∈ I_dir := by
      refine List.mem_filter.mpr ⟨hSwap_dir, ?_⟩
      dsimp only [pB]
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hSwapNotSub
    exact ⟨hSwapI, hval_ne⟩

  have hPermRev : intEdges_rev.Perm (intEdges.map Prod.swap) := by
    rw [List.perm_ext_iff_of_nodup hIntRev_nodup hSwap_nodup]
    intro x
    constructor
    · intro hx_rev
      obtain ⟨hx_I, hpLt_false⟩ := List.mem_filter.mp hx_rev
      obtain ⟨hx_swap_I, hx_ne⟩ := hSwapInIdir x hx_I
      have hnot_lt : ¬ (x.1.val < x.2.val) := by
        dsimp only [pLt] at hpLt_false
        simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hpLt_false
      have hswap_lt : x.swap.1.val < x.swap.2.val := by
        change x.2.val < x.1.val
        omega
      have hx_swap_int : x.swap ∈ intEdges :=
        List.mem_filter.mpr ⟨hx_swap_I, decide_eq_true hswap_lt⟩
      exact List.mem_map.mpr ⟨x.swap, hx_swap_int, Prod.swap_swap x⟩
    · intro hx_map
      rcases List.mem_map.mp hx_map with ⟨y, hy_int, rfl⟩
      obtain ⟨hy_I, hy_lt_b⟩ := List.mem_filter.mp hy_int
      have hy_lt : y.1.val < y.2.val := of_decide_eq_true hy_lt_b
      obtain ⟨hy_swap_I, _⟩ := hSwapInIdir y hy_I
      refine List.mem_filter.mpr ⟨hy_swap_I, ?_⟩
      dsimp only [pLt]
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      change ¬ (y.2.val < y.1.val)
      omega

  have hRevLen : intEdges_rev.length = intEdges.length := by
    rw [hPermRev.length_eq, List.length_map]

  have hCount : 3 * ear_idx.length = B_dir.length + 2 * intEdges.length := by omega

  have hBfst_nodup : (B_dir.map Prod.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on hB_nodup]
    intro e₁ he₁B e₂ he₂B hfst_eq
    obtain ⟨he₁_dir, hp₁⟩ := List.mem_filter.mp he₁B
    obtain ⟨he₂_dir, hp₂⟩ := List.mem_filter.mp he₂B
    obtain ⟨τ₁, hτ₁, he₁_τ⟩ := List.mem_flatMap.mp he₁_dir
    obtain ⟨τ₂, hτ₂, he₂_τ⟩ := List.mem_flatMap.mp he₂_dir
    exact hBdryFstInj τ₁ hτ₁ e₁ he₁_τ τ₂ hτ₂ e₂ he₂_τ
      (of_decide_eq_true hp₁) (of_decide_eq_true hp₂) hfst_eq

  refine ⟨hSubInter, B_dir, intEdges, hCount, hB_nodup, hBfst_nodup, ?_, hInt_nodup, ?_, ?_⟩
  · intro e heB
    obtain ⟨he_dir, hpB_true⟩ := List.mem_filter.mp heB
    obtain ⟨τ, hτ, he_τ⟩ := List.mem_flatMap.mp he_dir
    obtain ⟨_, he1_v, he2_v⟩ := hEdgeEvalMem τ e he_τ
    exact ⟨⟨τ, hτ, he1_v, he2_v⟩, hBdryRayLaw τ hτ e he_τ (of_decide_eq_true hpB_true)⟩
  · intro e heInt
    obtain ⟨he_I, hpLt_true⟩ := List.mem_filter.mp heInt
    obtain ⟨he_dir, hpB_false⟩ := List.mem_filter.mp he_I
    obtain ⟨τ, hτ, he_τ⟩ := List.mem_flatMap.mp he_dir
    have hlt : e.1.val < e.2.val := of_decide_eq_true hpLt_true
    have hNotSub : ¬ (openSegment ℝ (getP e.1) (getP e.2) ⊆ polyEdgeSet2D P) := by
      dsimp only [pB] at hpB_false
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hpB_false
    obtain ⟨_, hDisj, hW, hBounds⟩ := hOffBdryProps τ hτ e he_τ hNotSub
    obtain ⟨hB1, hB2⟩ := hBounds hlt
    exact ⟨hlt, hB1, hB2, hDisj, hW⟩
  · intro e₁ he₁Int e₂ he₂Int h12 h21 h12'
    obtain ⟨he₁_I, _⟩ := List.mem_filter.mp he₁Int
    obtain ⟨he₁_dir, _⟩ := List.mem_filter.mp he₁_I
    obtain ⟨τ₁, hτ₁, he₁_τ⟩ := List.mem_flatMap.mp he₁_dir
    obtain ⟨he₂_I, _⟩ := List.mem_filter.mp he₂Int
    obtain ⟨he₂_dir, _⟩ := List.mem_filter.mp he₂_I
    obtain ⟨τ₂, hτ₂, he₂_τ⟩ := List.mem_flatMap.mp he₂_dir
    exact hInterleaveDisj τ₁ hτ₁ e₁ he₁_τ τ₂ hτ₂ e₂ he₂_τ h12 h21 h12'


theorem noninterleaving_polygon_chords_bound (hWind : WindingEngineSpec)
    (hTriEx : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q ε tris) :
    (∀ (Q' : List (ℝ × ℝ)) (d k₁ k₂ : ℕ),
      IsSimplePoly2D Q' →
      (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q' → wRay Q' x = 0 ∨ wRay Q' x = 1) →
      2 ≤ d → d + 2 ≤ Q'.length →
      1 ≤ k₁ → k₁ < d → d < k₂ → k₂ < Q'.length →
      ∀ (h0 : 0 < Q'.length) (hd : d < Q'.length)
        (hk₁ : k₁ < Q'.length) (hk₂ : k₂ < Q'.length),
        let q₀ := Q'[0]'h0
        let q_d := Q'[d]'hd
        let Q₁ := chordPolyLeft Q' d
        let Q₂ := chordPolyRight Q' d
        IsSimplePoly2D Q₁ →
        IsSimplePoly2D Q₂ →
        polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂ = polyEdgeSet2D Q' ∪ segment ℝ q₀ q_d →
        (∀ x : ℝ × ℝ, wRay Q' x = wRay Q₁ x + wRay Q₂ x) →
        Disjoint (polyEdgeSet2D Q₁ \ segment ℝ q₀ q_d) (polyEdgeSet2D Q₂) →
        Disjoint (polyEdgeSet2D Q₂ \ segment ℝ q₀ q_d) (polyEdgeSet2D Q₁) →
        Disjoint (openSegment ℝ q₀ q_d) (polyEdgeSet2D Q') →
        (∀ p ∈ openSegment ℝ q₀ q_d, wRay Q' p = 1) →
        Disjoint (openSegment ℝ (Q'[k₁]'hk₁) (Q'[k₂]'hk₂)) (polyEdgeSet2D Q') →
        (∀ p ∈ openSegment ℝ (Q'[k₁]'hk₁) (Q'[k₂]'hk₂), wRay Q' p = 1) →
        Disjoint (segment ℝ q₀ q_d) (segment ℝ (Q'[k₁]'hk₁) (Q'[k₂]'hk₂)) →
        False) ∧
    (∀ (m : ℕ), 3 ≤ m →
      ∀ (intEdges : List (Fin m × Fin m)),
        intEdges.Nodup →
        (∀ e ∈ intEdges,
          e.1.val < e.2.val ∧ 2 ≤ e.2.val - e.1.val ∧ (e.2.val - e.1.val) + 2 ≤ m) →
        (∀ e₁ ∈ intEdges, ∀ e₂ ∈ intEdges,
          ¬ (e₁.1.val < e₂.1.val ∧ e₂.1.val < e₁.2.val ∧ e₁.2.val < e₂.2.val)) →
        intEdges.length ≤ m - 3) :=
by
  have hOffBall : ∀ (P : List (ℝ × ℝ)), 3 ≤ P.length → ∀ m ∉ polyEdgeSet2D P,
      ∃ r : ℝ, 0 < r ∧ Disjoint (Metric.ball m r) (polyEdgeSet2D P) ∧
        ∀ y ∈ Metric.ball m r, wRay P y = wRay P m := by
    intro P hLen3 m hm_not
    have hClosedSeg : ∀ u v : ℝ × ℝ, IsClosed (segment ℝ u v) := by
      intro u v
      rw [segment_eq_image]
      exact (isCompact_Icc.image
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).isClosed
    have hClosedPoly : IsClosed (polyEdgeSet2D P) :=
      isClosed_iUnion_of_finite fun i => hClosedSeg _ _
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hClosedPoly.isOpen_compl m hm_not
    have hDisj : Disjoint (Metric.ball m r) (polyEdgeSet2D P) :=
      Set.disjoint_left.mpr fun y hy hyP => hr_sub hy hyP
    refine ⟨r, hr_pos, hDisj, fun y hy => ?_⟩
    exact hWind.2.2.1 P hLen3 (Metric.ball m r) (convex_ball m r).isPreconnected hDisj
      y hy m (Metric.mem_ball_self hr_pos)
  constructor
  · intro Q' d k₁ k₂ hSimpQ' hwRayQ'_01 hd2 hd_len hk₁_ge hk₁_lt_d hd_lt_k₂ _hk₂_lt
      h0 hd hk₁ hk₂ q₀ q_d Q₁ Q₂ hSimpQ₁ hSimpQ₂ hUnion hwRayAdd hDisj12 hDisj21
      hDisjChord0 hWChord0 hDisjChordK hWChordK hSegDisj

    have hMidOpen : ∀ u v : ℝ × ℝ, (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ∈ openSegment ℝ u v := by
      intro u v
      rw [openSegment_eq_image₂]
      exact ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩

    have hHalfSegCases : ∀ (a b x : ℝ × ℝ),
        x ∈ segment ℝ a ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) →
        x = a ∨ x ∈ openSegment ℝ a b := by
      intro a b x hx
      rw [segment_eq_image] at hx
      rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · left; simp
      · right
        rw [openSegment_eq_image₂]
        refine ⟨(1 - t / 2, t / 2), ⟨by linarith, by linarith, by ring⟩, ?_⟩
        dsimp only
        module

    have hSegDecomp : ∀ (u v z : ℝ × ℝ),
        z ∈ segment ℝ u v → z = u ∨ z = v ∨ z ∈ openSegment ℝ u v := by
      intro u v z hz
      rw [segment_eq_image₂] at hz
      rcases hz with ⟨⟨α, β⟩, ⟨hα, hβ, hαβ⟩, rfl⟩
      dsimp only at hα hβ hαβ ⊢
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · right; left
        have hβ1 : β = 1 := by linarith
        rw [hβ1]; simp
      · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
        · left
          have hα1 : α = 1 := by linarith
          rw [hα1]; simp
        · right; right
          rw [openSegment_eq_image₂]
          exact ⟨(α, β), ⟨hα_pos, hβ_pos, hαβ⟩, rfl⟩

    have hStepDelta : ∀ (m nL : ℝ × ℝ) (δ₀ r : ℝ), 0 < δ₀ → 0 < r →
        ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ m - δ • nL ∈ Metric.ball m r := by
      intro m nL δ₀ r hδ₀ hr
      have hn1 : 0 < 2 * (‖nL‖ + 1) := by linarith [norm_nonneg nL]
      let δ : ℝ := min (δ₀ / 2) (r / (2 * (‖nL‖ + 1)))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hr hn1)
      have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      refine ⟨δ, hδ_pos, hδ_lt, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm,
          show m - δ • nL - m = (-δ) • nL by module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
      have hle : δ ≤ r / (2 * (‖nL‖ + 1)) := min_le_right _ _
      have hmul : δ * (2 * (‖nL‖ + 1)) ≤ r := (le_div_iff₀ hn1).mp hle
      nlinarith [norm_nonneg nL]

    have hGetEq : ∀ (L : List (ℝ × ℝ)) (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        i = j → L[i]'hi = L[j]'hj := by
      rintro L i _ _ _ rfl
      rfl

    have hRightGen : ∀ (L : List (ℝ × ℝ)) (hL0 : 0 < L.length) (hLd : d < L.length),
        let R := chordPolyRight L d
        R.length = L.length - d + 1 ∧
        (∀ hR0 : 0 < R.length, R[0]'hR0 = L[0]'hL0) ∧
        (∀ hR1 : 1 < R.length, R[1]'hR1 = L[d]'hLd) ∧
        (∀ (k : ℕ) (hk : k < L.length), d ≤ k →
          ∀ hr : k - d + 1 < R.length, R[k - d + 1]'hr = L[k]'hk) := by
      rintro (_ | ⟨x₀, xs⟩) hL0 hLd
      · exact absurd hL0 (Nat.not_lt_zero 0)
      · dsimp only [chordPolyRight]
        refine ⟨by simp only [List.length_cons, List.length_drop], fun _ => rfl, ?_, ?_⟩
        · intro hR1
          rw [List.getElem_cons_succ, List.getElem_drop]
          exact hGetEq (x₀ :: xs) _ _ _ _ (by omega)
        · intro k hk hdk hr
          rw [List.getElem_cons_succ, List.getElem_drop]
          exact hGetEq (x₀ :: xs) _ _ _ _ (by omega)

    obtain ⟨hQ₂_len, hQ₂_get0, hQ₂_get1, hQ₂_getShift⟩ := hRightGen Q' h0 hd
    have h0_Q₂ : 0 < Q₂.length := by rw [hQ₂_len]; omega
    have h1_Q₂ : 1 < Q₂.length := by rw [hQ₂_len]; omega
    have hQ₂_e0_end :
        Q₂[(0 + 1) % Q₂.length]'(Nat.mod_lt _ h0_Q₂) = q_d := by
      have hmod : (0 + 1) % Q₂.length = 1 := Nat.mod_eq_of_lt h1_Q₂
      have hidx : Q₂[(0 + 1) % Q₂.length]'(Nat.mod_lt _ h0_Q₂) = Q₂[1]'h1_Q₂ :=
        hGetEq Q₂ _ _ _ _ hmod
      exact hidx.trans (hQ₂_get1 h1_Q₂)

    have hChordSubQ₂ : segment ℝ q₀ q_d ⊆ polyEdgeSet2D Q₂ := by
      intro z hz
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      refine ⟨⟨0, h0_Q₂⟩, ?_⟩
      dsimp only
      rwa [hQ₂_get0 h0_Q₂, hQ₂_e0_end]

    obtain ⟨ε₁, tris₁, hPT₁⟩ := hTriEx Q₁ hSimpQ₁
    obtain ⟨ε₂, tris₂, hPT₂⟩ := hTriEx Q₂ hSimpQ₂
    let q_mid : ℝ × ℝ := (1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q_d
    have hq_mid_open : q_mid ∈ openSegment ℝ q₀ q_d := hMidOpen q₀ q_d
    have hq_mid_not_Q' : q_mid ∉ polyEdgeSet2D Q' :=
      Set.disjoint_left.mp hDisjChord0 hq_mid_open
    have hw_qmid : wRay Q' q_mid = 1 := hWChord0 q_mid hq_mid_open

    obtain ⟨r_q, hr_q_pos, hr_q_disj, hr_q_const⟩ :=
      hOffBall Q' hSimpQ'.1 q_mid hq_mid_not_Q'
    obtain ⟨δ₀_q, hδ₀_q_pos, hJump_q⟩ := hWind.2.2.2.1 Q₂ hSimpQ₂ ⟨0, h0_Q₂⟩
    dsimp only at hJump_q
    rw [hQ₂_get0 h0_Q₂, hQ₂_e0_end] at hJump_q
    let n₀ : ℝ × ℝ := (-(q_d.2 - q₀.2), q_d.1 - q₀.1)
    obtain ⟨δ_q, hδ_q_pos, hδ_q_lt, hw_minus_ball⟩ :=
      hStepDelta q_mid n₀ δ₀_q r_q hδ₀_q_pos hr_q_pos
    obtain ⟨hw_plus_not_Q₂, hw_minus_not_Q₂, hw_q_diff⟩ := hJump_q δ_q hδ_q_pos hδ_q_lt

    let w_plus : ℝ × ℝ := q_mid + δ_q • n₀
    let w_minus : ℝ × ℝ := q_mid - δ_q • n₀
    have hw_minus_not_Q' : w_minus ∉ polyEdgeSet2D Q' :=
      Set.disjoint_left.mp hr_q_disj hw_minus_ball
    have hw_minus_Q' : wRay Q' w_minus = 1 :=
      (hr_q_const w_minus hw_minus_ball).trans hw_qmid
    have hw_minus_not_seg : w_minus ∉ segment ℝ q₀ q_d :=
      fun hs => hw_minus_not_Q₂ (hChordSubQ₂ hs)
    have hw_minus_not_Q₁ : w_minus ∉ polyEdgeSet2D Q₁ := by
      intro h1
      have hU : w_minus ∈ polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂ := Or.inl h1
      rw [hUnion] at hU
      exact hU.elim hw_minus_not_Q' hw_minus_not_seg

    have hε_both : ε₁ = 1 ∧ ε₂ = 1 := by
      have h1 := hPT₁.1
      have h2 := hPT₂.1
      have hw2p := (hPT₂.2.2.2.2.1 w_plus hw_plus_not_Q₂).2
      have hw2m := (hPT₂.2.2.2.2.1 w_minus hw_minus_not_Q₂).2
      have hw1m := (hPT₁.2.2.2.2.1 w_minus hw_minus_not_Q₁).2
      have hadd := hwRayAdd w_minus
      rw [hw_minus_Q'] at hadd
      change wRay Q₂ w_plus - wRay Q₂ w_minus = 1 at hw_q_diff
      omega

    have hwQ₁_01 : ∀ x : ℝ × ℝ, wRay Q₁ x = 0 ∨ wRay Q₁ x = 1 := hPT₁.2.2.2.2.2 hε_both.1
    have hwQ₂_01 : ∀ x : ℝ × ℝ, wRay Q₂ x = 0 ∨ wRay Q₂ x = 1 := hPT₂.2.2.2.2.2 hε_both.2

    let getQ : Fin Q'.length → ℝ × ℝ := fun u => Q'[u.val]'u.isLt
    let nextQ : Fin Q'.length → Fin Q'.length :=
      fun u => ⟨(u.val + 1) % Q'.length, Nat.mod_lt _ h0⟩
    let edgeQ : Fin Q'.length → Set (ℝ × ℝ) :=
      fun u => segment ℝ (getQ u) (getQ (nextQ u))

    have hVertInc : ∀ i r : Fin Q'.length,
        getQ i ∈ edgeQ r → i.val = r.val ∨ i.val = (r.val + 1) % Q'.length := by
      intro i r hi_mem
      by_contra hNot
      have hir : i.val ≠ r.val := fun h => hNot (Or.inl h)
      have hirn : i.val ≠ (r.val + 1) % Q'.length := fun h => hNot (Or.inr h)
      have hi_self : getQ i ∈ edgeQ i := left_mem_segment ℝ _ _
      by_cases hin_r : (i.val + 1) % Q'.length = r.val
      · have hrn_eq : (r.val + 1) % Q'.length = (i.val + 2) % Q'.length := by
          calc (r.val + 1) % Q'.length
              = ((i.val + 1) % Q'.length + 1) % Q'.length := by rw [hin_r]
            _ = (i.val + 1 + 1) % Q'.length := Nat.mod_add_mod _ _ _
            _ = (i.val + 2) % Q'.length := rfl
        let in2 : Fin Q'.length := ⟨(i.val + 2) % Q'.length, Nat.mod_lt _ h0⟩
        have h1 : getQ r = getQ (nextQ i) := congrArg getQ (Fin.ext hin_r.symm)
        have h2 : getQ (nextQ r) = getQ in2 := congrArg getQ (Fin.ext hrn_eq)
        have hi_mem2 : getQ i ∈ segment ℝ (getQ (nextQ i)) (getQ in2) := by
          simpa only [edgeQ, h1, h2] using hi_mem
        have hEqNext : getQ i = getQ (nextQ i) :=
          Set.mem_singleton_iff.mp (hSimpQ'.2.2.1 i ⟨hi_self, hi_mem2⟩)
        exact hSimpQ'.2.1 i hEqNext
      · exact Set.disjoint_left.mp
          (hSimpQ'.2.2.2 i r hir hin_r (Ne.symm hirn)) hi_self hi_mem

    have hVertInj : ∀ i j : Fin Q'.length, getQ i = getQ j → i = j := by
      intro i j hEq
      have hi_mem : getQ i ∈ edgeQ j := by
        dsimp only [edgeQ]
        rw [hEq]
        exact left_mem_segment ℝ _ _
      rcases hVertInc i j hi_mem with hij | hijn
      · exact Fin.ext hij
      · exfalso
        have hPi : getQ i = getQ (nextQ j) := congrArg getQ (Fin.ext hijn)
        exact hSimpQ'.2.1 j (hEq.symm.trans hPi)

    have hNotOpen : ∀ i r : Fin Q'.length,
        getQ i ∉ openSegment ℝ (getQ r) (getQ (nextQ r)) := by
      intro i r hOpen
      have hSeg : getQ i ∈ edgeQ r := openSegment_subset_segment ℝ _ _ hOpen
      rcases hVertInc i r hSeg with hir | hirn
      · have hEq : getQ i = getQ r := congrArg getQ (Fin.ext hir)
        rw [hEq, left_mem_openSegment_iff] at hOpen
        exact hSimpQ'.2.1 r hOpen
      · have hEq : getQ i = getQ (nextQ r) := congrArg getQ (Fin.ext hirn)
        rw [hEq, right_mem_openSegment_iff] at hOpen
        exact hSimpQ'.2.1 r hOpen

    have hOuterZero : ∀ (k : Fin Q'.length) (Q_self Q_other : List (ℝ × ℝ)),
        k.val ≠ 0 → k.val ≠ d →
        3 ≤ Q_other.length →
        (Q_other = Q₁ ∨ Q_other = Q₂) →
        edgeQ k ⊆ polyEdgeSet2D Q_self →
        Disjoint (polyEdgeSet2D Q_self \ segment ℝ q₀ q_d) (polyEdgeSet2D Q_other) →
        getQ k ∉ polyEdgeSet2D Q_other ∧ wRay Q_other (getQ k) = 0 := by
      intro k Q_self Q_other hk_ne0 hk_ned hLenOther hWhichOther hEdgeSub hDisjSO
      let a_k : ℝ × ℝ := getQ k
      let b_k : ℝ × ℝ := getQ (nextQ k)
      let mid_k : ℝ × ℝ := (1 / 2 : ℝ) • a_k + (1 / 2 : ℝ) • b_k

      have hk_sub_Q' : edgeQ k ⊆ polyEdgeSet2D Q' := by
        intro z hz
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        exact ⟨k, hz⟩

      have hHalfDisjChord : Disjoint (segment ℝ a_k mid_k) (segment ℝ q₀ q_d) := by
        rw [Set.disjoint_left]
        intro z hz_half hz_chord
        rcases hHalfSegCases a_k b_k z hz_half with rfl | hz_open
        · have ha_Q' : a_k ∈ polyEdgeSet2D Q' := hk_sub_Q' (left_mem_segment ℝ a_k b_k)
          rcases hSegDecomp q₀ q_d a_k hz_chord with hEq0 | hEqd | hInOpen
          · exact hk_ne0 (congrArg Fin.val (hVertInj k ⟨0, h0⟩ hEq0))
          · exact hk_ned (congrArg Fin.val (hVertInj k ⟨d, hd⟩ hEqd))
          · exact Set.disjoint_left.mp hDisjChord0 hInOpen ha_Q'
        · have hz_Q' : z ∈ polyEdgeSet2D Q' :=
            hk_sub_Q' (openSegment_subset_segment ℝ a_k b_k hz_open)
          rcases hSegDecomp q₀ q_d z hz_chord with rfl | rfl | hInOpen
          · exact hNotOpen ⟨0, h0⟩ k hz_open
          · exact hNotOpen ⟨d, hd⟩ k hz_open
          · exact Set.disjoint_left.mp hDisjChord0 hInOpen hz_Q'

      have hHalfSubSelf : segment ℝ a_k mid_k ⊆ polyEdgeSet2D Q_self \ segment ℝ q₀ q_d := by
        intro z hz
        have hz_edge : z ∈ edgeQ k :=
          (convex_segment a_k b_k).segment_subset
            (left_mem_segment ℝ a_k b_k)
            (openSegment_subset_segment ℝ a_k b_k (hMidOpen a_k b_k)) hz
        exact ⟨hEdgeSub hz_edge, Set.disjoint_left.mp hHalfDisjChord hz⟩

      have hHalfDisjOther : Disjoint (segment ℝ a_k mid_k) (polyEdgeSet2D Q_other) :=
        Disjoint.mono_left hHalfSubSelf hDisjSO

      have ha_not_other : a_k ∉ polyEdgeSet2D Q_other :=
        Set.disjoint_left.mp hHalfDisjOther (left_mem_segment ℝ a_k mid_k)
      have hmid_not_other : mid_k ∉ polyEdgeSet2D Q_other :=
        Set.disjoint_left.mp hHalfDisjOther (right_mem_segment ℝ a_k mid_k)

      obtain ⟨r_m, hr_m_pos, _, hr_m_const⟩ :=
        hOffBall Q_other hLenOther mid_k hmid_not_other
      obtain ⟨δ₀_k, hδ₀_k_pos, hJump_k⟩ := hWind.2.2.2.1 Q' hSimpQ' k
      let n_k : ℝ × ℝ := (-(b_k.2 - a_k.2), b_k.1 - a_k.1)
      obtain ⟨δ_k, hδ_k_pos, hδ_k_lt, hz_minus_ball⟩ :=
        hStepDelta mid_k n_k δ₀_k r_m hδ₀_k_pos hr_m_pos
      obtain ⟨hz_plus_not_Q', hz_minus_not_Q', hz_diff⟩ := hJump_k δ_k hδ_k_pos hδ_k_lt

      let z_plus : ℝ × ℝ := mid_k + δ_k • n_k
      let z_minus : ℝ × ℝ := mid_k - δ_k • n_k
      have hw_zminus_Q' : wRay Q' z_minus = 0 := by
        have hp := hwRayQ'_01 z_plus hz_plus_not_Q'
        have hm := hwRayQ'_01 z_minus hz_minus_not_Q'
        change wRay Q' z_plus - wRay Q' z_minus = 1 at hz_diff
        omega

      have hw_zminus_other : wRay Q_other z_minus = 0 := by
        have hadd := hwRayAdd z_minus
        rw [hw_zminus_Q'] at hadd
        have h1 := hwQ₁_01 z_minus
        have h2 := hwQ₂_01 z_minus
        rcases hWhichOther with rfl | rfl <;> omega

      have hw_mid_other : wRay Q_other mid_k = 0 :=
        (hr_m_const z_minus hz_minus_ball).symm.trans hw_zminus_other
      have hw_ak_other : wRay Q_other a_k = wRay Q_other mid_k :=
        hWind.2.2.1 Q_other hLenOther (segment ℝ a_k mid_k)
          (convex_segment a_k mid_k).isPreconnected hHalfDisjOther
          a_k (left_mem_segment ℝ a_k mid_k)
          mid_k (right_mem_segment ℝ a_k mid_k)
      exact ⟨ha_not_other, hw_ak_other.trans hw_mid_other⟩

    have hk₁_edge_Q₁ : edgeQ ⟨k₁, hk₁⟩ ⊆ polyEdgeSet2D Q₁ := by
      have hQ₁_len : Q₁.length = d + 1 := by
        dsimp only [Q₁, chordPolyLeft]
        rw [List.length_take]
        omega
      have hk₁_Q₁ : k₁ < Q₁.length := by rw [hQ₁_len]; omega
      have hk₁1_Q₁ : k₁ + 1 < Q₁.length := by rw [hQ₁_len]; omega
      have hk₁1_Q' : k₁ + 1 < Q'.length := by omega
      have hmod_Q₁ : (k₁ + 1) % Q₁.length = k₁ + 1 := Nat.mod_eq_of_lt hk₁1_Q₁
      have hmod_Q' : (k₁ + 1) % Q'.length = k₁ + 1 := Nat.mod_eq_of_lt hk₁1_Q'
      have hget0 : Q₁[k₁]'hk₁_Q₁ = Q'[k₁]'hk₁ := by
        dsimp only [Q₁, chordPolyLeft]
        exact List.getElem_take
      have hget1 : Q₁[(k₁ + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁_Q₁)) =
          Q'[(k₁ + 1) % Q'.length]'(Nat.mod_lt _ h0) := by
        have hl : Q₁[(k₁ + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁_Q₁)) =
            Q₁[k₁ + 1]'hk₁1_Q₁ := hGetEq Q₁ _ _ _ _ hmod_Q₁
        have hr : Q'[(k₁ + 1) % Q'.length]'(Nat.mod_lt _ h0) = Q'[k₁ + 1]'hk₁1_Q' :=
          hGetEq Q' _ _ _ _ hmod_Q'
        rw [hl, hr]
        dsimp only [Q₁, chordPolyLeft]
        exact List.getElem_take
      intro z hz
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      refine ⟨⟨k₁, hk₁_Q₁⟩, ?_⟩
      dsimp only at hz ⊢
      rwa [hget0, hget1]

    have hk₂_edge_Q₂ : edgeQ ⟨k₂, hk₂⟩ ⊆ polyEdgeSet2D Q₂ := by
      let r : ℕ := k₂ - d + 1
      have hr_lt : r < Q₂.length := by rw [hQ₂_len]; dsimp only [r]; omega
      have hget0 : Q₂[r]'hr_lt = Q'[k₂]'hk₂ :=
        hQ₂_getShift k₂ hk₂ (by omega) hr_lt
      have hget1 : Q₂[(r + 1) % Q₂.length]'(Nat.mod_lt _ h0_Q₂) =
          Q'[(k₂ + 1) % Q'.length]'(Nat.mod_lt _ h0) := by
        by_cases hk₂1 : k₂ + 1 < Q'.length
        · have hr1_lt : r + 1 < Q₂.length := by rw [hQ₂_len]; dsimp only [r]; omega
          have hmod_Q₂ : (r + 1) % Q₂.length = r + 1 := Nat.mod_eq_of_lt hr1_lt
          have hmod_Q' : (k₂ + 1) % Q'.length = k₂ + 1 := Nat.mod_eq_of_lt hk₂1
          have hl : Q₂[(r + 1) % Q₂.length]'(Nat.mod_lt _ h0_Q₂) = Q₂[r + 1]'hr1_lt :=
            hGetEq Q₂ _ _ _ _ hmod_Q₂
          have hr_eq : Q'[(k₂ + 1) % Q'.length]'(Nat.mod_lt _ h0) = Q'[k₂ + 1]'hk₂1 :=
            hGetEq Q' _ _ _ _ hmod_Q'
          have hshift1 : Q₂[(k₂ + 1) - d + 1]'(by rw [hQ₂_len]; omega) = Q'[k₂ + 1]'hk₂1 :=
            hQ₂_getShift (k₂ + 1) hk₂1 (by omega) (by rw [hQ₂_len]; omega)
          have hidx_r : Q₂[r + 1]'hr1_lt = Q₂[(k₂ + 1) - d + 1]'(by rw [hQ₂_len]; omega) :=
            hGetEq Q₂ _ _ _ _ (by dsimp only [r]; omega)
          rw [hl, hidx_r, hshift1, hr_eq]
        · have hk₂_end : k₂ + 1 = Q'.length := by omega
          have hr_end : r + 1 = Q₂.length := by rw [hQ₂_len]; dsimp only [r]; omega
          have hmod_Q₂ : (r + 1) % Q₂.length = 0 := by rw [hr_end, Nat.mod_self]
          have hmod_Q' : (k₂ + 1) % Q'.length = 0 := by rw [hk₂_end, Nat.mod_self]
          have hl : Q₂[(r + 1) % Q₂.length]'(Nat.mod_lt _ h0_Q₂) = Q₂[0]'h0_Q₂ :=
            hGetEq Q₂ _ _ _ _ hmod_Q₂
          have hr_eq : Q'[(k₂ + 1) % Q'.length]'(Nat.mod_lt _ h0) = Q'[0]'h0 :=
            hGetEq Q' _ _ _ _ hmod_Q'
          rw [hl, hr_eq]
          exact hQ₂_get0 h0_Q₂
      intro z hz
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      refine ⟨⟨r, hr_lt⟩, ?_⟩
      dsimp only at hz ⊢
      rwa [hget0, hget1]

    obtain ⟨hp₁_not_Q₂, hw_p₁_Q₂⟩ :=
      hOuterZero ⟨k₁, hk₁⟩ Q₁ Q₂ (by dsimp; omega) (by dsimp; omega)
        hSimpQ₂.1 (Or.inr rfl) hk₁_edge_Q₁ hDisj12
    obtain ⟨hp₂_not_Q₁, hw_p₂_Q₁⟩ :=
      hOuterZero ⟨k₂, hk₂⟩ Q₂ Q₁ (by dsimp; omega) (by dsimp; omega)
        hSimpQ₁.1 (Or.inl rfl) hk₂_edge_Q₂ hDisj21

    let p₁ : ℝ × ℝ := getQ ⟨k₁, hk₁⟩
    let p₂ : ℝ × ℝ := getQ ⟨k₂, hk₂⟩
    let p_star : ℝ × ℝ := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂

    have hp_star_open : p_star ∈ openSegment ℝ p₁ p₂ := hMidOpen p₁ p₂
    have hw_pstar_Q' : wRay Q' p_star = 1 := hWChordK p_star hp_star_open

    have hOpenAvoidBoth : ∀ z ∈ openSegment ℝ p₁ p₂,
        z ∉ polyEdgeSet2D Q₁ ∧ z ∉ polyEdgeSet2D Q₂ := by
      intro z hz
      have hz_not_Q' : z ∉ polyEdgeSet2D Q' := Set.disjoint_left.mp hDisjChordK hz
      have hz_not_seg : z ∉ segment ℝ q₀ q_d := fun hs =>
        Set.disjoint_left.mp hSegDisj hs (openSegment_subset_segment ℝ p₁ p₂ hz)
      have hz_not_union : z ∉ polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂ := by
        rw [hUnion]
        rintro (h1 | h2)
        · exact hz_not_Q' h1
        · exact hz_not_seg h2
      exact ⟨fun h1 => hz_not_union (Or.inl h1), fun h2 => hz_not_union (Or.inr h2)⟩

    have hDisjHalf1 : Disjoint (segment ℝ p₁ p_star) (polyEdgeSet2D Q₂) := by
      rw [Set.disjoint_left]
      intro x hx
      rcases hHalfSegCases p₁ p₂ x hx with rfl | hx_open
      · exact hp₁_not_Q₂
      · exact (hOpenAvoidBoth x hx_open).2

    have hDisjHalf2 : Disjoint (segment ℝ p₂ p_star) (polyEdgeSet2D Q₁) := by
      rw [Set.disjoint_left]
      intro x hx
      have hx' : x ∈ segment ℝ p₂ ((1 / 2 : ℝ) • p₂ + (1 / 2 : ℝ) • p₁) := by
        simpa only [p_star, add_comm] using hx
      rcases hHalfSegCases p₂ p₁ x hx' with rfl | hx_open
      · exact hp₂_not_Q₁
      · rw [openSegment_symm] at hx_open
        exact (hOpenAvoidBoth x hx_open).1

    have hw_pstar_Q₂ : wRay Q₂ p_star = 0 := by
      have hEq := hWind.2.2.1 Q₂ hSimpQ₂.1 (segment ℝ p₁ p_star)
        (convex_segment p₁ p_star).isPreconnected hDisjHalf1
        p_star (right_mem_segment ℝ p₁ p_star)
        p₁ (left_mem_segment ℝ p₁ p_star)
      exact hEq.trans hw_p₁_Q₂

    have hw_pstar_Q₁ : wRay Q₁ p_star = 0 := by
      have hEq := hWind.2.2.1 Q₁ hSimpQ₁.1 (segment ℝ p₂ p_star)
        (convex_segment p₂ p_star).isPreconnected hDisjHalf2
        p_star (right_mem_segment ℝ p₂ p_star)
        p₂ (left_mem_segment ℝ p₂ p_star)
      exact hEq.trans hw_p₂_Q₁

    have hSum := hwRayAdd p_star
    rw [hw_pstar_Q', hw_pstar_Q₁, hw_pstar_Q₂] at hSum
    omega

  · intro m hm intEdges hNodup hValidL hNoIntL
    have hFinset : ∀ (n : ℕ), 3 ≤ n →
        ∀ (S : Finset (Fin n × Fin n)),
          (∀ e ∈ S, e.1.val < e.2.val ∧ 2 ≤ e.2.val - e.1.val ∧ (e.2.val - e.1.val) + 2 ≤ n) →
          (∀ e₁ ∈ S, ∀ e₂ ∈ S,
            ¬ (e₁.1.val < e₂.1.val ∧ e₂.1.val < e₁.2.val ∧ e₁.2.val < e₂.2.val)) →
          S.card ≤ n - 3 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn S hValid hNoInt
        rcases S.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
        · simp
        · let a : ℕ := e₀.1.val
          let b : ℕ := e₀.2.val
          let d : ℕ := b - a
          have ha_lt : a < n := e₀.1.isLt
          have hb_lt : b < n := e₀.2.isLt
          obtain ⟨hab, hd2, hdn⟩ := hValid e₀ he₀
          have hb_eq : b = a + d := by dsimp only [d]; omega
          have hd1_pos : 0 < d + 1 := by omega
          have hnR_pos : 0 < n - d + 1 := by omega

          let S' : Finset (Fin n × Fin n) := S.erase e₀
          have hCardS' : S.card = 1 + S'.card := by
            have hpos : 0 < S.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
            have her := Finset.card_erase_of_mem he₀
            dsimp only [S']
            omega

          let P_in : Fin n × Fin n → Prop := fun e => a ≤ e.1.val ∧ e.2.val ≤ b
          let S_L : Finset (Fin n × Fin n) := S'.filter P_in
          let S_R : Finset (Fin n × Fin n) := S'.filter (fun e => ¬ P_in e)
          have hCardLR : S_L.card + S_R.card = S'.card :=
            Finset.card_filter_add_card_filter_not P_in

          let g_L : ℕ → Fin (d + 1) := fun u =>
            if h : u - a < d + 1 then ⟨u - a, h⟩ else ⟨0, hd1_pos⟩
          let f_L : Fin n × Fin n → Fin (d + 1) × Fin (d + 1) := fun e =>
            (g_L e.1.val, g_L e.2.val)
          let T_L : Finset (Fin (d + 1) × Fin (d + 1)) := S_L.image f_L

          have hSL_props : ∀ e ∈ S_L,
              e ≠ e₀ ∧ e ∈ S ∧ a ≤ e.1.val ∧ e.2.val ≤ b ∧
              (f_L e).1.val = e.1.val - a ∧ (f_L e).2.val = e.2.val - a := by
            intro e he
            obtain ⟨he_S', ha1, hb2⟩ := Finset.mem_filter.mp he
            obtain ⟨he_ne, he_S⟩ := Finset.mem_erase.mp he_S'
            obtain ⟨he_lt, _, _⟩ := hValid e he_S
            have h1 : e.1.val - a < d + 1 := by omega
            have h2 : e.2.val - a < d + 1 := by omega
            refine ⟨he_ne, he_S, ha1, hb2, ?_, ?_⟩
            · dsimp only [f_L, g_L]; simp only [h1, ↓reduceDIte]
            · dsimp only [f_L, g_L]; simp only [h2, ↓reduceDIte]

          have hInj_L : Set.InjOn f_L ↑S_L := by
            intro e₁ he₁ e₂ he₂ hEq
            obtain ⟨_, he₁_S, ha1_1, _, hf1_1, hf1_2⟩ := hSL_props e₁ he₁
            obtain ⟨_, he₂_S, ha2_1, _, hf2_1, hf2_2⟩ := hSL_props e₂ he₂
            obtain ⟨he1_lt, _, _⟩ := hValid e₁ he₁_S
            obtain ⟨he2_lt, _, _⟩ := hValid e₂ he₂_S
            have hv1 : (f_L e₁).1.val = (f_L e₂).1.val := congrArg (fun p => p.1.val) hEq
            have hv2 : (f_L e₁).2.val = (f_L e₂).2.val := congrArg (fun p => p.2.val) hEq
            rw [hf1_1, hf2_1] at hv1
            rw [hf1_2, hf2_2] at hv2
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

          have hCard_TL : T_L.card = S_L.card := Finset.card_image_of_injOn hInj_L

          have hValid_TL : ∀ w ∈ T_L,
              w.1.val < w.2.val ∧ 2 ≤ w.2.val - w.1.val ∧ (w.2.val - w.1.val) + 2 ≤ d + 1 := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨e, he_SL, rfl⟩
            obtain ⟨he_ne, he_S, ha1, hb2, hf1, hf2⟩ := hSL_props e he_SL
            obtain ⟨he_lt, he_d2, _⟩ := hValid e he_S
            have hne_ab : ¬ (e.1.val = a ∧ e.2.val = b) := by
              rintro ⟨h1, h2⟩
              exact he_ne (Prod.ext (Fin.ext h1) (Fin.ext h2))
            rw [hf1, hf2]
            omega

          have hNoInt_TL : ∀ w₁ ∈ T_L, ∀ w₂ ∈ T_L,
              ¬ (w₁.1.val < w₂.1.val ∧ w₂.1.val < w₁.2.val ∧ w₁.2.val < w₂.2.val) := by
            intro w₁ hw₁ w₂ hw₂ hCross
            rcases Finset.mem_image.mp hw₁ with ⟨e₁, he₁_SL, rfl⟩
            rcases Finset.mem_image.mp hw₂ with ⟨e₂, he₂_SL, rfl⟩
            obtain ⟨_, he₁_S, ha1_1, _, hf1_1, hf1_2⟩ := hSL_props e₁ he₁_SL
            obtain ⟨_, he₂_S, ha2_1, _, hf2_1, hf2_2⟩ := hSL_props e₂ he₂_SL
            obtain ⟨he1_lt, _, _⟩ := hValid e₁ he₁_S
            obtain ⟨he2_lt, _, _⟩ := hValid e₂ he₂_S
            rw [hf1_1, hf2_1, hf1_2, hf2_2] at hCross
            exact hNoInt e₁ he₁_S e₂ he₂_S (by omega)

          let π : ℕ → ℕ := fun u => if u ≤ a then u else u - (d - 1)
          let g_R : ℕ → Fin (n - d + 1) := fun u =>
            if h : π u < n - d + 1 then ⟨π u, h⟩ else ⟨0, hnR_pos⟩
          let f_R : Fin n × Fin n → Fin (n - d + 1) × Fin (n - d + 1) := fun e =>
            (g_R e.1.val, g_R e.2.val)
          let T_R : Finset (Fin (n - d + 1) × Fin (n - d + 1)) := S_R.image f_R

          have hπ_lt : ∀ u : ℕ, u < n → (u ≤ a ∨ b ≤ u) → π u < n - d + 1 := by
            intro u hu hdom
            dsimp only [π]
            split_ifs with hua <;> omega

          have hπ_inj : ∀ u₁ u₂ : ℕ,
              u₁ < n → (u₁ ≤ a ∨ b ≤ u₁) → u₂ < n → (u₂ ≤ a ∨ b ≤ u₂) →
              π u₁ = π u₂ → u₁ = u₂ := by
            intro u₁ u₂ _ h1 _ h2 hEq
            dsimp only [π] at hEq
            split_ifs at hEq <;> omega

          have hπ_lt_iff : ∀ u₁ u₂ : ℕ,
              u₁ < n → (u₁ ≤ a ∨ b ≤ u₁) → u₂ < n → (u₂ ≤ a ∨ b ≤ u₂) →
              (π u₁ < π u₂ ↔ u₁ < u₂) := by
            intro u₁ u₂ _ h1 _ h2
            dsimp only [π]
            split_ifs <;> omega

          have hSR_props : ∀ e ∈ S_R,
              e ≠ e₀ ∧ e ∈ S ∧ (e.1.val ≤ a ∨ b ≤ e.1.val) ∧ (e.2.val ≤ a ∨ b ≤ e.2.val) ∧
              (f_R e).1.val = π e.1.val ∧ (f_R e).2.val = π e.2.val := by
            intro e he
            obtain ⟨he_S', hNotIn⟩ := Finset.mem_filter.mp he
            obtain ⟨he_ne, he_S⟩ := Finset.mem_erase.mp he_S'
            have hNotIn' : ¬ (a ≤ e.1.val ∧ e.2.val ≤ b) := hNotIn
            have hOut1 : e.1.val ≤ a ∨ b ≤ e.1.val := by
              by_contra h1
              have hb_lt_e2 : b < e.2.val := by omega
              exact hNoInt e₀ he₀ e he_S ⟨by omega, by omega, hb_lt_e2⟩
            have hOut2 : e.2.val ≤ a ∨ b ≤ e.2.val := by
              by_contra h2
              have he1_lt_a : e.1.val < a := by omega
              exact hNoInt e he_S e₀ he₀ ⟨he1_lt_a, by omega, by omega⟩
            have h1 : π e.1.val < n - d + 1 := hπ_lt e.1.val e.1.isLt hOut1
            have h2 : π e.2.val < n - d + 1 := hπ_lt e.2.val e.2.isLt hOut2
            refine ⟨he_ne, he_S, hOut1, hOut2, ?_, ?_⟩
            · dsimp only [f_R, g_R]; simp only [h1, ↓reduceDIte]
            · dsimp only [f_R, g_R]; simp only [h2, ↓reduceDIte]

          have hInj_R : Set.InjOn f_R ↑S_R := by
            intro e₁ he₁ e₂ he₂ hEq
            obtain ⟨_, _, ho1_1, ho1_2, hf1_1, hf1_2⟩ := hSR_props e₁ he₁
            obtain ⟨_, _, ho2_1, ho2_2, hf2_1, hf2_2⟩ := hSR_props e₂ he₂
            have hv1 : (f_R e₁).1.val = (f_R e₂).1.val := congrArg (fun p => p.1.val) hEq
            have hv2 : (f_R e₁).2.val = (f_R e₂).2.val := congrArg (fun p => p.2.val) hEq
            rw [hf1_1, hf2_1] at hv1
            rw [hf1_2, hf2_2] at hv2
            exact Prod.ext
              (Fin.ext (hπ_inj e₁.1.val e₂.1.val e₁.1.isLt ho1_1 e₂.1.isLt ho2_1 hv1))
              (Fin.ext (hπ_inj e₁.2.val e₂.2.val e₁.2.isLt ho1_2 e₂.2.isLt ho2_2 hv2))

          have hCard_TR : T_R.card = S_R.card := Finset.card_image_of_injOn hInj_R

          have hValid_TR : ∀ w ∈ T_R,
              w.1.val < w.2.val ∧ 2 ≤ w.2.val - w.1.val ∧ (w.2.val - w.1.val) + 2 ≤ n - d + 1 := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨e, he_SR, rfl⟩
            obtain ⟨he_ne, he_S, ho1, ho2, hf1, hf2⟩ := hSR_props e he_SR
            obtain ⟨he_lt, he_d2, he_dn⟩ := hValid e he_S
            have he2_lt : e.2.val < n := e.2.isLt
            have hne_ab : ¬ (e.1.val = a ∧ e.2.val = b) := by
              rintro ⟨h1, h2⟩
              exact he_ne (Prod.ext (Fin.ext h1) (Fin.ext h2))
            rw [hf1, hf2]
            dsimp only [π]
            split_ifs <;> omega

          have hNoInt_TR : ∀ w₁ ∈ T_R, ∀ w₂ ∈ T_R,
              ¬ (w₁.1.val < w₂.1.val ∧ w₂.1.val < w₁.2.val ∧ w₁.2.val < w₂.2.val) := by
            intro w₁ hw₁ w₂ hw₂ hCross
            rcases Finset.mem_image.mp hw₁ with ⟨e₁, he₁_SR, rfl⟩
            rcases Finset.mem_image.mp hw₂ with ⟨e₂, he₂_SR, rfl⟩
            obtain ⟨_, he₁_S, ho1_1, ho1_2, hf1_1, hf1_2⟩ := hSR_props e₁ he₁_SR
            obtain ⟨_, he₂_S, ho2_1, ho2_2, hf2_1, hf2_2⟩ := hSR_props e₂ he₂_SR
            rw [hf1_1, hf2_1, hf1_2, hf2_2] at hCross
            have hc1 := (hπ_lt_iff e₁.1.val e₂.1.val e₁.1.isLt ho1_1 e₂.1.isLt ho2_1).mp hCross.1
            have hc2 := (hπ_lt_iff e₂.1.val e₁.2.val e₂.1.isLt ho2_1 e₁.2.isLt ho1_2).mp hCross.2.1
            have hc3 := (hπ_lt_iff e₁.2.val e₂.2.val e₁.2.isLt ho1_2 e₂.2.isLt ho2_2).mp hCross.2.2
            exact hNoInt e₁ he₁_S e₂ he₂_S ⟨hc1, hc2, hc3⟩

          have hBound_L : T_L.card ≤ (d + 1) - 3 :=
            ih (d + 1) (by omega) (by omega) T_L hValid_TL hNoInt_TL
          have hBound_R : T_R.card ≤ (n - d + 1) - 3 :=
            ih (n - d + 1) (by omega) (by omega) T_R hValid_TR hNoInt_TR
          omega

    let S : Finset (Fin m × Fin m) := intEdges.toFinset
    have hLen : intEdges.length = S.card := (List.toFinset_card_of_nodup hNodup).symm
    rw [hLen]
    exact hFinset m hm S
      (fun e he => hValidL e (List.mem_toFinset.mp he))
      (fun e₁ he₁ e₂ he₂ => hNoIntL e₁ (List.mem_toFinset.mp he₁) e₂ (List.mem_toFinset.mp he₂))

