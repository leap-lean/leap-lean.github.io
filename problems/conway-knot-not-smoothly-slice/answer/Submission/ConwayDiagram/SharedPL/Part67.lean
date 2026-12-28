import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part27
import Submission.ConwayDiagram.SharedPL.Part66

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rot_rect_chord_straightening_2d : RelPolyHomeo2DSpec →
    ∀ (c_k d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ) (γ : List (ℝ × ℝ)) (aL_tgt aR_tgt : ℝ × ℝ),
      d_k.1 ^ 2 + d_k.2 ^ 2 = 1 →
      0 < ρ_d →
      0 < ρ_n →
      2 ≤ γ.length →
      (∀ h0 : 0 < γ.length, ∀ hL : γ.length - 1 < γ.length,
        let n_k := (-d_k.2, d_k.1)
        let B_k_open := openRotRect2D c_k d_k n_k ρ_d ρ_n
        let aL := γ[0]'h0
        let aR := γ[γ.length - 1]'hL
        ((aL.1 - c_k.1) * d_k.1 + (aL.2 - c_k.2) * d_k.2 = -ρ_d ∧
          |(aL.1 - c_k.1) * n_k.1 + (aL.2 - c_k.2) * n_k.2| < ρ_n) ∧
        ((aR.1 - c_k.1) * d_k.1 + (aR.2 - c_k.2) * d_k.2 = ρ_d ∧
          |(aR.1 - c_k.1) * n_k.1 + (aR.2 - c_k.2) * n_k.2| < ρ_n) ∧
        polyChainSet2D γ \ {aL, aR} ⊆ B_k_open ∧
        (∀ i j : Fin (γ.length - 1),
          let s_i := segment ℝ (γ[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
            (γ[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))
          let s_j := segment ℝ (γ[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
            (γ[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))
          γ[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) ≠
            γ[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∧
          (i.val + 1 = j.val →
            s_i ∩ s_j = {γ[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))}) ∧
          (i.val + 1 < j.val → Disjoint s_i s_j))) →
      ((aL_tgt.1 - c_k.1) * d_k.1 + (aL_tgt.2 - c_k.2) * d_k.2 = -ρ_d ∧
        |(aL_tgt.1 - c_k.1) * (-d_k.2) + (aL_tgt.2 - c_k.2) * d_k.1| < ρ_n) →
      ((aR_tgt.1 - c_k.1) * d_k.1 + (aR_tgt.2 - c_k.2) * d_k.2 = ρ_d ∧
        |(aR_tgt.1 - c_k.1) * (-d_k.2) + (aR_tgt.2 - c_k.2) * d_k.1| < ρ_n) →
      ∀ h0 : 0 < γ.length, ∀ hL : γ.length - 1 < γ.length,
        ∃ (domTris_B tgtTris_B : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
          (φ_B φ_B_inv : ℝ × ℝ → ℝ × ℝ),
          IsPairedTri2D (rotRect2D c_k d_k (-d_k.2, d_k.1) ρ_d ρ_n)
            domTris_B tgtTris_B φ_B φ_B_inv ∧
          φ_B '' polyChainSet2D γ = segment ℝ aL_tgt aR_tgt ∧
          (∀ k : Fin 6,
            let s_d := (vboxBdrySegs c_k d_k ρ_d ρ_n (γ[0]'h0)
              (γ[γ.length - 1]'hL))[k.val]'(by simp [vboxBdrySegs])
            let s_u := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_tgt aR_tgt)[k.val]'(by simp [vboxBdrySegs])
            (∃ d ∈ domTris_B,
              segment ℝ s_d.1 s_d.2 ∈
                ({segment ℝ d.1 d.2.1, segment ℝ d.2.1 d.2.2, segment ℝ d.2.2 d.1} :
                  Set (Set (ℝ × ℝ)))) ∧
            (∃ u ∈ tgtTris_B,
              segment ℝ s_u.1 s_u.2 ∈
                ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
                  Set (Set (ℝ × ℝ)))) ∧
            ∀ α ∈ Set.Icc (0 : ℝ) 1,
              φ_B ((1 - α) • s_d.1 + α • s_d.2) = (1 - α) • s_u.1 + α • s_u.2 ∧
              φ_B_inv ((1 - α) • s_u.1 + α • s_u.2) = (1 - α) • s_d.1 + α • s_d.2) :=
by
  intro hPoly2D
  classical

  have hGetIdx : ∀ {α : Type} {L : List α} {m n : ℕ} {hm : m < L.length} {hn : n < L.length},
      m = n → L[m]'hm = L[n]'hn := by
    rintro _ _ _ _ _ _ rfl; rfl

  have hIdxArith : ∀ (K idx : ℕ), 2 ≤ K → idx < K - 1 →
      idx < K ∧ idx + 1 < K ∧ idx < K + 2 ∧ idx + 1 < K + 2 ∧ 0 < K + 2 ∧
      (K - 2 - idx) < K - 1 ∧
      K - 1 - (K - 2 - idx) = idx + 1 ∧
      K - 2 - (K - 2 - idx) = idx := by
    intro K idx h2 hlt; omega

  have hMapChain : ∀ (f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (C : List (ℝ × ℝ)),
      ⇑f '' polyChainSet2D C = polyChainSet2D (C.map f) := by
    intro f C
    unfold polyChainSet2D
    rw [Set.image_iUnion]
    ext q
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hq⟩
      refine ⟨⟨i.val, by simp⟩, ?_⟩
      rw [image_segment ℝ f] at hq
      simpa only [List.getElem_map] using hq
    · rintro ⟨i, hq⟩
      refine ⟨⟨i.val, by simpa using i.isLt⟩, ?_⟩
      rw [image_segment ℝ f]
      simpa only [List.getElem_map] using hq

  
  have hTopEdge : ∀ {C : List (ℝ × ℝ)} (h2 : 2 ≤ C.length) (r : ℕ)
      (hr : r < (unitSqTopPoly C).length),
      let q_cur := (unitSqTopPoly C)[r]'hr
      let q_nxt := (unitSqTopPoly C)[(r + 1) % (unitSqTopPoly C).length]'(Nat.mod_lt _
        (by simp [unitSqTopPoly]))
      (∀ hr_ch : r < C.length - 1,
        q_cur = C[r]'(by omega) ∧ q_nxt = C[r + 1]'(by omega)) ∧
      (r = C.length - 1 → q_cur = C[C.length - 1]'(by omega) ∧ q_nxt = (1, 1)) ∧
      (r = C.length → q_cur = (1, 1) ∧ q_nxt = (-1, 1)) ∧
      (r = C.length + 1 → q_cur = (-1, 1) ∧ q_nxt = C[0]'(by omega)) := by
    unfold unitSqTopPoly
    intro C h2 r hr
    have hM : (C ++ [(1, 1), (-1, 1)]).length = C.length + 2 := by simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hr_ch
      have hmod : (r + 1) % (C ++ [(1, 1), (-1, 1)]).length = r + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨List.getElem_append_left (by omega), ?_⟩
      have hc : (C ++ [(1, 1), (-1, 1)])[(r + 1) % (C ++ [(1, 1), (-1, 1)]).length]'(by omega) =
          (C ++ [(1, 1), (-1, 1)])[r + 1]'(by omega) := by apply hGetIdx; exact hmod
      rw [hc, List.getElem_append_left (by omega)]
    · intro hr_eq
      subst hr_eq
      have hmod : (C.length - 1 + 1) % (C ++ [(1, 1), (-1, 1)]).length = C.length := by
        rw [show C.length - 1 + 1 = C.length by omega]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨List.getElem_append_left (by omega), ?_⟩
      have hc : (C ++ [(1, 1), (-1, 1)])[(C.length - 1 + 1) % (C ++ [(1, 1), (-1, 1)]).length]'(by omega) =
          (C ++ [(1, 1), (-1, 1)])[C.length]'(by omega) := by apply hGetIdx; exact hmod
      rw [hc, List.getElem_append_right (le_refl _)]
      simp
    · intro hr_eq
      subst hr_eq
      have hmod : (C.length + 1) % (C ++ [(1, 1), (-1, 1)]).length = C.length + 1 :=
        Nat.mod_eq_of_lt (by omega)
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_right (le_refl _)]; simp
      · have hc : (C ++ [(1, 1), (-1, 1)])[(C.length + 1) % (C ++ [(1, 1), (-1, 1)]).length]'(by omega) =
            (C ++ [(1, 1), (-1, 1)])[C.length + 1]'(by omega) := by apply hGetIdx; exact hmod
        rw [hc, List.getElem_append_right (by omega)]
        simp
    · intro hr_eq
      subst hr_eq
      have hmod : (C.length + 1 + 1) % (C ++ [(1, 1), (-1, 1)]).length = 0 := by
        rw [show C.length + 1 + 1 = (C ++ [(1, 1), (-1, 1)]).length by omega, Nat.mod_self]
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]; simp
      · have hc : (C ++ [(1, 1), (-1, 1)])[(C.length + 1 + 1) % (C ++ [(1, 1), (-1, 1)]).length]'(by omega) =
            (C ++ [(1, 1), (-1, 1)])[0]'(by omega) := by apply hGetIdx; exact hmod
        rw [hc, List.getElem_append_left (by omega)]

  have hBotEdge : ∀ {C : List (ℝ × ℝ)} (h2 : 2 ≤ C.length) (r : ℕ)
      (hr : r < (unitSqBotPoly C).length),
      let q_cur := (unitSqBotPoly C)[r]'hr
      let q_nxt := (unitSqBotPoly C)[(r + 1) % (unitSqBotPoly C).length]'(Nat.mod_lt _
        (by simp [unitSqBotPoly]))
      (∀ hr_ch : r < C.length - 1,
        q_cur = C[C.length - 1 - r]'(by omega) ∧ q_nxt = C[C.length - 2 - r]'(by omega)) ∧
      (r = C.length - 1 → q_cur = C[0]'(by omega) ∧ q_nxt = (-1, -1)) ∧
      (r = C.length → q_cur = (-1, -1) ∧ q_nxt = (1, -1)) ∧
      (r = C.length + 1 → q_cur = (1, -1) ∧ q_nxt = C[C.length - 1]'(by omega)) := by
    unfold unitSqBotPoly
    intro C h2 r hr
    have hM : (C.reverse ++ [(-1, -1), (1, -1)]).length = C.length + 2 := by simp
    have hRevLen : C.reverse.length = C.length := List.length_reverse
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hr_ch
      have hmod : (r + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length = r + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_left (by omega), List.getElem_reverse]
      · have hc : (C.reverse ++ [(-1, -1), (1, -1)])[(r + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length]'(by omega) =
            (C.reverse ++ [(-1, -1), (1, -1)])[r + 1]'(by omega) := by apply hGetIdx; exact hmod
        rw [hc, List.getElem_append_left (by omega), List.getElem_reverse]
        apply hGetIdx; omega
    · intro hr_eq
      subst hr_eq
      have hmod : (C.length - 1 + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length = C.length := by
        rw [show C.length - 1 + 1 = C.length by omega]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_left (by omega), List.getElem_reverse]
        apply hGetIdx; omega
      · have hc : (C.reverse ++ [(-1, -1), (1, -1)])[(C.length - 1 + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length]'(by omega) =
            (C.reverse ++ [(-1, -1), (1, -1)])[C.length]'(by omega) := by apply hGetIdx; exact hmod
        rw [hc, List.getElem_append_right (by omega)]
        simp [hRevLen]
    · intro hr_eq
      subst hr_eq
      have hmod : (C.length + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length = C.length + 1 :=
        Nat.mod_eq_of_lt (by omega)
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]; simp [hRevLen]
      · have hc : (C.reverse ++ [(-1, -1), (1, -1)])[(C.length + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length]'(by omega) =
            (C.reverse ++ [(-1, -1), (1, -1)])[C.length + 1]'(by omega) := by apply hGetIdx; exact hmod
        rw [hc, List.getElem_append_right (by omega)]
        simp [hRevLen]
    · intro hr_eq
      subst hr_eq
      have hmod : (C.length + 1 + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length = 0 := by
        rw [show C.length + 1 + 1 = (C.reverse ++ [(-1, -1), (1, -1)]).length by omega, Nat.mod_self]
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]
        simp [hRevLen]
      · have hc : (C.reverse ++ [(-1, -1), (1, -1)])[(C.length + 1 + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length]'(by omega) =
            (C.reverse ++ [(-1, -1), (1, -1)])[0]'(by omega) := by apply hGetIdx; exact hmod
        rw [hc, List.getElem_append_left (by omega), List.getElem_reverse]
        apply hGetIdx; omega


  
  
  
  have hTriHullBary : ∀ (a b c p : ℝ × ℝ),
      p ∈ triHull2D (a, b, c) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          p = α • a + β • b + γ • c := by
    intro a b c p
    constructor
    · intro hp
      let S_bary : Set (ℝ × ℝ) := {q | ∃ α β γ : ℝ,
        0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ q = α • a + β • b + γ • c}
      have hConv : Convex ℝ S_bary := by
        rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
          y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ u v hu hv huv
        refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂,
          by positivity, by positivity, by positivity,
          by linear_combination u * hsum₁ + v * hsum₂ + huv, ?_⟩
        ext <;> dsimp <;> ring
      have hSub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ S_bary := by
        rintro q (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      exact convexHull_min hSub hConv hp
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      unfold triHull2D
      have ha_mem : a ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hb_mem : b ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hc_mem : c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hconv := convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
      rcases eq_or_lt_of_le (show α ≤ 1 by linarith) with rfl | hα_lt
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        rw [hβ0, hγ0]; simpa using ha_mem
      · have h1α_pos : 0 < 1 - α := by linarith
        have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α_pos
        have hbc_mem : (β / (1 - α)) • b + (γ / (1 - α)) • c ∈
            convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) :=
          hconv hb_mem hc_mem (div_nonneg hβ (le_of_lt h1α_pos))
            (div_nonneg hγ (le_of_lt h1α_pos)) (by field_simp [h1α_ne]; linarith)
        have hcomb := hconv ha_mem hbc_mem hα (le_of_lt h1α_pos) (by ring)
        have heq : α • a + (1 - α) • ((β / (1 - α)) • b + (γ / (1 - α)) • c) =
            α • a + β • b + γ • c := by
          ext <;> dsimp <;> field_simp [h1α_ne] <;> ring
        rwa [← heq]

  have hOpenTriAvoidEdges : ∀ {P : List (ℝ × ℝ)}
      {dom : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))},
      (∀ d ∈ dom, 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1)) →
      (∀ d₁ ∈ dom, ∀ d₂ ∈ dom,
        triHull2D d₁ ∩ triHull2D d₂ =
          convexHull ℝ (({d₁.1, d₁.2.1, d₁.2.2} : Set (ℝ × ℝ)) ∩ {d₂.1, d₂.2.1, d₂.2.2})) →
      (∀ i : Fin P.length, ∃ d ∈ dom,
        segment ℝ (P[i.val]'i.isLt)
          (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
          ({segment ℝ d.1 d.2.1, segment ℝ d.2.1 d.2.2, segment ℝ d.2.2 d.1} :
            Set (Set (ℝ × ℝ)))) →
      ∀ d ∈ dom, Disjoint (triInt2D d) (polyEdgeSet2D P) := by
    intro P dom hDet hConf hEdges d hd
    rw [Set.disjoint_left]
    intro x hx_int hx_edge
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hx_edge
    rcases hx_edge with ⟨i, hx_ei⟩
    obtain ⟨di, hdi, hseg_mem⟩ := hEdges i
    have hx_di_edges : x ∈ triEdges2D di := by
      unfold triEdges2D
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hseg_mem
      rcases hseg_mem with h1 | h2 | h3
      · rw [h1] at hx_ei; exact Or.inl (Or.inl hx_ei)
      · rw [h2] at hx_ei; exact Or.inl (Or.inr hx_ei)
      · rw [h3] at hx_ei; exact Or.inr hx_ei
    have hEdgesSubHull : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), triEdges2D t ⊆ triHull2D t := by
      rintro t q ((hq | hq) | hq)
      · exact segment_subset_convexHull (by simp) (by simp) hq
      · exact segment_subset_convexHull (by simp) (by simp) hq
      · exact segment_subset_convexHull (by simp) (by simp) hq
    have hx_inter : x ∈ triHull2D d ∩ triHull2D di := ⟨hx_int.1, hEdgesSubHull di hx_di_edges⟩
    rw [hConf d hd di hdi] at hx_inter
    let Vd : Set (ℝ × ℝ) := {d.1, d.2.1, d.2.2}
    let Vdi : Set (ℝ × ℝ) := {di.1, di.2.1, di.2.2}
    have hdet_d : 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) := hDet d hd
    have hd12 : d.1 ≠ d.2.1 := by
      intro h; rw [h, sub_self] at hdet_d; dsimp [det2D] at hdet_d; linarith
    have hd23 : d.2.1 ≠ d.2.2 := by
      intro h; rw [h] at hdet_d; dsimp [det2D] at hdet_d; linarith
    have hd31 : d.2.2 ≠ d.1 := by
      intro h; rw [h, sub_self] at hdet_d; dsimp [det2D] at hdet_d; linarith
    by_cases h1 : d.1 ∈ Vdi
    · by_cases h2 : d.2.1 ∈ Vdi
      · by_cases h3 : d.2.2 ∈ Vdi
        · let Fd : Finset (ℝ × ℝ) := {d.1, d.2.1, d.2.2}
          let Fdi : Finset (ℝ × ℝ) := {di.1, di.2.1, di.2.2}
          have hcard_d : Fd.card = 3 := by
            dsimp [Fd]
            rw [Finset.card_insert_of_notMem (by simp [hd12, hd31.symm]),
              Finset.card_insert_of_notMem (by simp [hd23]), Finset.card_singleton]
          have hcard_di : Fdi.card ≤ 3 := by
            dsimp [Fdi]
            calc ({di.1, di.2.1, di.2.2} : Finset (ℝ × ℝ)).card
                ≤ ({di.2.1, di.2.2} : Finset (ℝ × ℝ)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({di.2.2} : Finset (ℝ × ℝ)).card + 1 + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = 3 := by simp
          have hsubF : Fd ⊆ Fdi := by
            intro v hv
            simp only [Fd, Finset.mem_insert, Finset.mem_singleton] at hv
            simp only [Fdi, Finset.mem_insert, Finset.mem_singleton]
            rcases hv with rfl | rfl | rfl
            · exact h1
            · exact h2
            · exact h3
          have heqF : Fd = Fdi := Finset.eq_of_subset_of_card_le hsubF (by omega)
          have hMemVd : ∀ v ∈ Vdi, v ∈ Vd := by
            intro v hv
            have hvF : v ∈ Fdi := by simpa [Fdi, Vdi] using hv
            rw [← heqF] at hvF
            simpa [Fd, Vd] using hvF
          have hSegSubEdges : ∀ u ∈ Vd, ∀ v ∈ Vd, segment ℝ u v ⊆ triEdges2D d := by
            intro u hu v hv q hq
            unfold triEdges2D
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · rw [segment_same] at hq; rw [hq]; exact Or.inl (Or.inl (left_mem_segment ℝ _ _))
            · exact Or.inl (Or.inl hq)
            · rw [segment_symm] at hq; exact Or.inr hq
            · rw [segment_symm] at hq; exact Or.inl (Or.inl hq)
            · rw [segment_same] at hq; rw [hq]; exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
            · exact Or.inl (Or.inr hq)
            · exact Or.inr hq
            · rw [segment_symm] at hq; exact Or.inl (Or.inr hq)
            · rw [segment_same] at hq; rw [hq]; exact Or.inr (left_mem_segment ℝ _ _)
          have hx_in_d : x ∈ triEdges2D d := by
            rcases hx_di_edges with (hseg | hseg) | hseg
            · exact hSegSubEdges _ (hMemVd _ (by simp [Vdi])) _ (hMemVd _ (by simp [Vdi])) hseg
            · exact hSegSubEdges _ (hMemVd _ (by simp [Vdi])) _ (hMemVd _ (by simp [Vdi])) hseg
            · exact hSegSubEdges _ (hMemVd _ (by simp [Vdi])) _ (hMemVd _ (by simp [Vdi])) hseg
          exact hx_int.2 hx_in_d
        · have hsub : Vd ∩ Vdi ⊆ ({d.1, d.2.1} : Set (ℝ × ℝ)) := by
            rintro q ⟨hqd, hqdi⟩
            rcases hqd with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (h3 hqdi)
          have hx_seg : x ∈ segment ℝ d.1 d.2.1 := by
            rw [← convexHull_pair]; exact convexHull_mono hsub hx_inter
          exact hx_int.2 (Or.inl (Or.inl hx_seg))
      · have hsub : Vd ∩ Vdi ⊆ ({d.2.2, d.1} : Set (ℝ × ℝ)) := by
          rintro q ⟨hqd, hqdi⟩
          rcases hqd with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact False.elim (h2 hqdi)
          · exact Or.inl rfl
        have hx_seg : x ∈ segment ℝ d.2.2 d.1 := by
          rw [← convexHull_pair]; exact convexHull_mono hsub hx_inter
        exact hx_int.2 (Or.inr hx_seg)
    · have hsub : Vd ∩ Vdi ⊆ ({d.2.1, d.2.2} : Set (ℝ × ℝ)) := by
        rintro q ⟨hqd, hqdi⟩
        rcases hqd with rfl | rfl | rfl
        · exact False.elim (h1 hqdi)
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hx_seg : x ∈ segment ℝ d.2.1 d.2.2 := by
        rw [← convexHull_pair]; exact convexHull_mono hsub hx_inter
      exact hx_int.2 (Or.inl (Or.inr hx_seg))

  
  
  
  intro c_k d_k ρ_d ρ_n γ aL_tgt aR_tgt hd_unit hρ_d hρ_n hγ_len hγ_spec
    haL_tgt haR_tgt h0 hL

  have hρ_d_ne : ρ_d ≠ 0 := ne_of_gt hρ_d
  have hρ_n_ne : ρ_n ≠ 0 := ne_of_gt hρ_n
  obtain ⟨T_aff, hT_apply⟩ : ∃ f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
      ∀ q : ℝ × ℝ, f q = vboxPtDN c_k d_k (ρ_d * q.1) (ρ_n * q.2) :=
    ⟨rrcsToVboxAff c_k d_k ρ_d ρ_n, fun _ => rfl⟩
  obtain ⟨T_inv_aff, hTinv_apply⟩ : ∃ g : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
      ∀ p : ℝ × ℝ, g p =
        (((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2) / ρ_d,
         ((p.1 - c_k.1) * (-d_k.2) + (p.2 - c_k.2) * d_k.1) / ρ_n) :=
    ⟨rrcsToUnitSqAff c_k d_k ρ_d ρ_n, fun _ => rfl⟩
  have hT_left : ∀ q : ℝ × ℝ, T_inv_aff (T_aff q) = q := by
    intro q
    rw [hTinv_apply, hT_apply]
    dsimp [vboxPtDN]
    ext
    · field_simp [hρ_d_ne]
      linear_combination ρ_d * q.1 * hd_unit
    · field_simp [hρ_n_ne]
      linear_combination ρ_n * q.2 * hd_unit
  have hT_right : ∀ p : ℝ × ℝ, T_aff (T_inv_aff p) = p := by
    intro p
    rw [hT_apply, hTinv_apply]
    dsimp [vboxPtDN]
    ext
    · field_simp [hρ_d_ne, hρ_n_ne]
      linear_combination (p.1 - c_k.1) * hd_unit
    · field_simp [hρ_d_ne, hρ_n_ne]
      linear_combination (p.2 - c_k.2) * hd_unit
  have hT_inj : Function.Injective T_aff := Function.LeftInverse.injective hT_left
  have hTinv_inj : Function.Injective T_inv_aff := Function.LeftInverse.injective hT_right

  have hT_det : ∀ a b c : ℝ × ℝ,
      det2D (T_aff b - T_aff a) (T_aff c - T_aff a) =
        ρ_d * ρ_n * det2D (b - a) (c - a) := by
    intro a b c
    rw [hT_apply a, hT_apply b, hT_apply c]
    dsimp [vboxPtDN, det2D]
    linear_combination ρ_d * ρ_n * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) * hd_unit

  have hT_hull : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      ⇑T_aff '' triHull2D t = triHull2D (T_aff t.1, T_aff t.2.1, T_aff t.2.2) := by
    intro t
    unfold triHull2D
    rw [AffineMap.image_convexHull]
    simp
  have hT_edges : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      ⇑T_aff '' triEdges2D t = triEdges2D (T_aff t.1, T_aff t.2.1, T_aff t.2.2) := by
    intro t
    unfold triEdges2D
    simp only [Set.image_union, image_segment]
  have hT_int : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      ⇑T_aff '' triInt2D t = triInt2D (T_aff t.1, T_aff t.2.1, T_aff t.2.2) := by
    intro t
    unfold triInt2D
    rw [Set.image_sdiff hT_inj, hT_hull, hT_edges]

  have hRotRect_iff : ∀ p : ℝ × ℝ,
      p ∈ rotRect2D c_k d_k (-d_k.2, d_k.1) ρ_d ρ_n ↔ T_inv_aff p ∈ closedSquare2 1 := by
    intro p
    rw [hTinv_apply p]
    change (|(p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2| ≤ ρ_d ∧
            |(p.1 - c_k.1) * (-d_k.2) + (p.2 - c_k.2) * d_k.1| ≤ ρ_n) ↔
      (|((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2) / ρ_d| ≤ 1 ∧
       |((p.1 - c_k.1) * (-d_k.2) + (p.2 - c_k.2) * d_k.1) / ρ_n| ≤ 1)
    rw [abs_div, abs_div, abs_of_pos hρ_d, abs_of_pos hρ_n,
      div_le_one hρ_d, div_le_one hρ_n]

  have hOpenRotRect_iff : ∀ p : ℝ × ℝ,
      p ∈ openRotRect2D c_k d_k (-d_k.2, d_k.1) ρ_d ρ_n ↔
        |(T_inv_aff p).1| < 1 ∧ |(T_inv_aff p).2| < 1 := by
    intro p
    rw [hTinv_apply p]
    change (|(p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2| < ρ_d ∧
            |(p.1 - c_k.1) * (-d_k.2) + (p.2 - c_k.2) * d_k.1| < ρ_n) ↔
      (|((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2) / ρ_d| < 1 ∧
       |((p.1 - c_k.1) * (-d_k.2) + (p.2 - c_k.2) * d_k.1) / ρ_n| < 1)
    rw [abs_div, abs_div, abs_of_pos hρ_d, abs_of_pos hρ_n,
      div_lt_one hρ_d, div_lt_one hρ_n]

  let K : ℕ := γ.length
  obtain ⟨haL_d, haR_d, hγ_in_open, hγ_segs⟩ := hγ_spec h0 hL
  obtain ⟨γ_sq, hγ_sq_def⟩ : ∃ L : List (ℝ × ℝ), L = γ.map T_inv_aff := ⟨_, rfl⟩
  have hγ_sq_len : γ_sq.length = K := by rw [hγ_sq_def]; exact List.length_map _
  have hT_γ0 : ∀ h0' : 0 < γ_sq.length, T_aff (γ_sq[0]'h0') = γ[0]'h0 := by
    intro h0'
    have hget : γ_sq[0]'h0' = T_inv_aff (γ[0]'h0) := by simp [hγ_sq_def]
    rw [hget, hT_right]
  have hT_γL : ∀ hL' : γ_sq.length - 1 < γ_sq.length,
      T_aff (γ_sq[γ_sq.length - 1]'hL') = γ[γ.length - 1]'hL := by
    intro hL'
    have hget : γ_sq[γ_sq.length - 1]'hL' = T_inv_aff (γ[γ.length - 1]'hL) := by
      simp [hγ_sq_def]
    rw [hget, hT_right]
  have hSpan_γ : IsUnitSqSpanChain γ_sq := by
    subst hγ_sq_def
    refine ⟨by simp [hγ_len], fun h0_g hL_g => ⟨?_, ?_, ?_, ?_⟩⟩
    · simp only [List.getElem_map, hTinv_apply]
      refine ⟨?_, ?_⟩
      · rw [haL_d.1, neg_div, div_self hρ_d_ne]
      · rw [abs_div, abs_of_pos hρ_n, div_lt_one hρ_n]
        exact haL_d.2
    · simp only [List.length_map, List.getElem_map, hTinv_apply]
      refine ⟨?_, ?_⟩
      · rw [haR_d.1, div_self hρ_d_ne]
      · rw [abs_div, abs_of_pos hρ_n, div_lt_one hρ_n]
        exact haR_d.2
    · have hImgEq : ⇑T_inv_aff '' (polyChainSet2D γ \ {γ[0]'h0, γ[γ.length - 1]'hL}) =
          polyChainSet2D (γ.map T_inv_aff) \
            {(γ.map T_inv_aff)[0]'h0_g,
             (γ.map T_inv_aff)[(γ.map T_inv_aff).length - 1]'hL_g} := by
        rw [Set.image_sdiff hTinv_inj, hMapChain T_inv_aff γ]
        simp
      rw [← hImgEq]
      rintro _ ⟨p, hp, rfl⟩
      exact (hOpenRotRect_iff p).mp (hγ_in_open hp)
    · intro i j
      have hi' : i.val < γ.length - 1 := by simpa using i.isLt
      have hj' : j.val < γ.length - 1 := by simpa using j.isLt
      obtain ⟨hne, hadj, hdisj⟩ := hγ_segs ⟨i.val, hi'⟩ ⟨j.val, hj'⟩
      have hseg_i : segment ℝ ((γ.map T_inv_aff)[i.val]'(by simp; omega))
            ((γ.map T_inv_aff)[i.val + 1]'(by simp; omega)) =
          ⇑T_inv_aff '' segment ℝ (γ[i.val]'(by omega)) (γ[i.val + 1]'(by omega)) := by
        rw [image_segment ℝ T_inv_aff]; simp
      have hseg_j : segment ℝ ((γ.map T_inv_aff)[j.val]'(by simp; omega))
            ((γ.map T_inv_aff)[j.val + 1]'(by simp; omega)) =
          ⇑T_inv_aff '' segment ℝ (γ[j.val]'(by omega)) (γ[j.val + 1]'(by omega)) := by
        rw [image_segment ℝ T_inv_aff]; simp
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        simp only [List.getElem_map] at heq
        exact hne (hTinv_inj heq)
      · intro hij
        rw [hseg_i, hseg_j, ← Set.image_inter hTinv_inj, hadj hij]
        simp
      · intro hij
        rw [hseg_i, hseg_j]
        exact Set.disjoint_image_of_injective hTinv_inj (hdisj hij)

  let yL_tgt : ℝ := (T_inv_aff aL_tgt).2
  let yR_tgt : ℝ := (T_inv_aff aR_tgt).2
  have haL_tgt_1 : (T_inv_aff aL_tgt).1 = -1 := by
    rw [hTinv_apply]; dsimp
    rw [haL_tgt.1, neg_div, div_self hρ_d_ne]
  have hyL_tgt_lt : |yL_tgt| < 1 := by
    dsimp [yL_tgt]; rw [hTinv_apply]; dsimp
    rw [abs_div, abs_of_pos hρ_n, div_lt_one hρ_n]
    exact haL_tgt.2
  have haR_tgt_1 : (T_inv_aff aR_tgt).1 = 1 := by
    rw [hTinv_apply]; dsimp
    rw [haR_tgt.1, div_self hρ_d_ne]
  have hyR_tgt_lt : |yR_tgt| < 1 := by
    dsimp [yR_tgt]; rw [hTinv_apply]; dsimp
    rw [abs_div, abs_of_pos hρ_n, div_lt_one hρ_n]
    exact haR_tgt.2
  have hT_aL_tgt : T_aff (-1, yL_tgt) = aL_tgt := by
    have hp : ((-1 : ℝ), yL_tgt) = T_inv_aff aL_tgt := Prod.ext haL_tgt_1.symm rfl
    rw [hp, hT_right]
  have hT_aR_tgt : T_aff (1, yR_tgt) = aR_tgt := by
    have hp : ((1 : ℝ), yR_tgt) = T_inv_aff aR_tgt := Prod.ext haR_tgt_1.symm rfl
    rw [hp, hT_right]

  let qL_tgt : ℝ × ℝ := (-1, yL_tgt)
  let qR_tgt : ℝ × ℝ := (1, yR_tgt)

  obtain ⟨I_sq, hI_def⟩ : ∃ L : List (ℝ × ℝ), L = subdivSegChain2D K (-1, yL_tgt) (1, yR_tgt) :=
    ⟨_, rfl⟩
  have hSubdivProps :=
    unit_sq_span_chain_subdiv_and_half_polys.1 K yL_tgt yR_tgt hγ_len hyL_tgt_lt hyR_tgt_lt
  dsimp only at hSubdivProps
  rw [← hI_def] at hSubdivProps
  obtain ⟨hI_len, hI_0, hI_last, hI_chainSet, hSpan_I⟩ := hSubdivProps
  clear hI_def

  clear hOpenRotRect_iff hT_edges
    hγ_spec haL_d haR_d hγ_in_open hγ_segs haL_tgt haR_tgt
    haL_tgt_1 hyL_tgt_lt haR_tgt_1 hyR_tgt_lt
    hTinv_apply hTinv_inj hd_unit hρ_d_ne hρ_n_ne

  obtain ⟨hPos_td, hPos_bd⟩ := unit_sq_span_chain_subdiv_and_half_polys.2 γ_sq hSpan_γ
  obtain ⟨hPos_tt, hPos_bt⟩ := unit_sq_span_chain_subdiv_and_half_polys.2 I_sq hSpan_I

  have hWind : WindingEngineSpec := planar_subdivided_polygon_pl_homeo.1
  obtain ⟨tris_td, _, _, hPT_td, _⟩ := planar_subdivided_polygon_pl_homeo.2 _ hPos_td
  obtain ⟨tris_tt, _, _, hPT_tt, _⟩ := planar_subdivided_polygon_pl_homeo.2 _ hPos_tt
  obtain ⟨tris_bd, _, _, hPT_bd, _⟩ := planar_subdivided_polygon_pl_homeo.2 _ hPos_bd
  obtain ⟨tris_bt, _, _, hPT_bt, _⟩ := planar_subdivided_polygon_pl_homeo.2 _ hPos_bt

  have hSimple_td : IsSimplePoly2D (unitSqTopPoly γ_sq) := hPos_td.1
  have hSimple_tt : IsSimplePoly2D (unitSqTopPoly I_sq) := hPos_tt.1
  have hSimple_bd : IsSimplePoly2D (unitSqBotPoly γ_sq) := hPos_bd.1
  have hSimple_bt : IsSimplePoly2D (unitSqBotPoly I_sq) := hPos_bt.1

  have hLen_top : (unitSqTopPoly γ_sq).length = (unitSqTopPoly I_sq).length := by
    simp [unitSqTopPoly, hγ_sq_len, hI_len]
  have hLen_bot : (unitSqBotPoly γ_sq).length = (unitSqBotPoly I_sq).length := by
    simp [unitSqBotPoly, hγ_sq_len, hI_len]

  obtain ⟨dom_top, tgt_top, φ_top, φ_top_inv,
      hNe_dt, hLen_dt, hDet_dt, hDet_tt, hPW_dt, hPW_tt,
      hConf_dt, hConf_tt, _, _, hEdge_dt, hEdge_tt,
      hHull_dt, hHull_tt, _, _, hMaps_top, hMaps_top_inv,
      hLeft_top, hRight_top, hBary_top, hBdryAff_top⟩ :=
    hPoly2D.2 (unitSqTopPoly γ_sq) (unitSqTopPoly I_sq) tris_td tris_tt
      hSimple_td hSimple_tt hLen_top hPT_td hPT_tt

  obtain ⟨dom_bot, tgt_bot, φ_bot, φ_bot_inv,
      hNe_db, hLen_db, hDet_db, hDet_tb, hPW_db, hPW_tb,
      hConf_db, hConf_tb, _, _, hEdge_db, hEdge_tb,
      hHull_db, hHull_tb, _, _, hMaps_bot, hMaps_bot_inv,
      hLeft_bot, hRight_bot, hBary_bot, hBdryAff_bot⟩ :=
    hPoly2D.2 (unitSqBotPoly γ_sq) (unitSqBotPoly I_sq) tris_bd tris_bt
      hSimple_bd hSimple_bt hLen_bot hPT_bd hPT_bt

  obtain ⟨hUnion_dom, hInter_dom⟩ :=
    unit_sq_half_triangulation_partition hWind γ_sq tris_td tris_bd hSpan_γ hPT_td hPT_bd
  obtain ⟨hUnion_tgt, hInter_tgt⟩ :=
    unit_sq_half_triangulation_partition hWind I_sq tris_tt tris_bt hSpan_I hPT_tt hPT_bt
  rw [← hHull_dt, ← hHull_db] at hUnion_dom hInter_dom
  rw [← hHull_tt, ← hHull_tb] at hUnion_tgt hInter_tgt
  clear hPoly2D hWind hPos_td hPos_bd hPos_tt hPos_bt
    hSimple_td hSimple_tt hSimple_bd hSimple_bt hConf_db hConf_tb

  let D_td : Set (ℝ × ℝ) := ⋃ t ∈ dom_top, triHull2D t
  let D_bd : Set (ℝ × ℝ) := ⋃ t ∈ dom_bot, triHull2D t
  let D_tt : Set (ℝ × ℝ) := ⋃ u ∈ tgt_top, triHull2D u
  let D_bt : Set (ℝ × ℝ) := ⋃ u ∈ tgt_bot, triHull2D u

  
  have hChordSegMap : ∀ (i : Fin (K - 1)) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      let p := (1 - α) • (γ_sq[i.val]'(hγ_sq_len.symm ▸ (hIdxArith K i.val hγ_len i.isLt).1)) +
        α • (γ_sq[i.val + 1]'(hγ_sq_len.symm ▸ (hIdxArith K i.val hγ_len i.isLt).2.1))
      let q := (1 - α) • (I_sq[i.val]'(hI_len.symm ▸ (hIdxArith K i.val hγ_len i.isLt).1)) +
        α • (I_sq[i.val + 1]'(hI_len.symm ▸ (hIdxArith K i.val hγ_len i.isLt).2.1))
      φ_top p = q ∧ φ_bot p = q := by
    intro i α hα
    obtain ⟨hi_K, hi1_K, hi_K2, hi1_K2, h0_K2, hr_lt_K, hK1_sub, hK2_sub⟩ :=
      hIdxArith K i.val hγ_len i.isLt
    obtain ⟨hr_K, hr1_K, hr_K2, hr1_K2, _, _, _, _⟩ :=
      hIdxArith K (K - 2 - i.val) hγ_len hr_lt_K
    have hMt_d : (unitSqTopPoly γ_sq).length = K + 2 := by simp [unitSqTopPoly, hγ_sq_len]
    have hMt_t : (unitSqTopPoly I_sq).length = K + 2 := by simp [unitSqTopPoly, hI_len]
    have hMb_d : (unitSqBotPoly γ_sq).length = K + 2 := by simp [unitSqBotPoly, hγ_sq_len]
    have hMb_t : (unitSqBotPoly I_sq).length = K + 2 := by simp [unitSqBotPoly, hI_len]
    have h2g : 2 ≤ γ_sq.length := hγ_sq_len.symm ▸ hγ_len
    have h2I : 2 ≤ I_sq.length := hI_len.symm ▸ hγ_len
    refine ⟨?_, ?_⟩
    · have hi_td : i.val < (unitSqTopPoly γ_sq).length := hMt_d.symm ▸ hi_K2
      have hi_tt : i.val < (unitSqTopPoly I_sq).length := hMt_t.symm ▸ hi_K2
      have hmod_td : (i.val + 1) % (unitSqTopPoly γ_sq).length = i.val + 1 :=
        Nat.mod_eq_of_lt (hMt_d.symm ▸ hi1_K2)
      have hmod_tt : (i.val + 1) % (unitSqTopPoly γ_sq).length < (unitSqTopPoly I_sq).length := by
        rw [hmod_td, hMt_t]; exact hi1_K2
      have htop_i := hBdryAff_top ⟨i.val, hi_td⟩ hi_tt hmod_tt α hα
      obtain ⟨hch_d, _, _, _⟩ := hTopEdge h2g i.val hi_td
      obtain ⟨ed1, ed2⟩ := hch_d (hγ_sq_len.symm ▸ i.isLt)
      obtain ⟨hch_t, _, _, _⟩ := hTopEdge h2I i.val hi_tt
      obtain ⟨et1, et2⟩ := hch_t (hI_len.symm ▸ i.isLt)
      have hc_t : (unitSqTopPoly I_sq)[(i.val + 1) % (unitSqTopPoly γ_sq).length]'hmod_tt =
          (unitSqTopPoly I_sq)[(i.val + 1) % (unitSqTopPoly I_sq).length]'(Nat.mod_lt _
            (hMt_t.symm ▸ h0_K2)) := by
        apply hGetIdx; rw [hLen_top]
      dsimp only at htop_i
      rw [ed1, ed2, et1, hc_t, et2] at htop_i
      exact htop_i
    · obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = K - 2 - i.val := ⟨_, rfl⟩
      rw [← hr_def] at hr_lt_K hr_K hr1_K hr_K2 hr1_K2 hK1_sub hK2_sub
      clear hr_def
      have h1α : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
      have hr_bd : r < (unitSqBotPoly γ_sq).length := hMb_d.symm ▸ hr_K2
      have hr_bt : r < (unitSqBotPoly I_sq).length := hMb_t.symm ▸ hr_K2
      have hmod_bd : (r + 1) % (unitSqBotPoly γ_sq).length = r + 1 :=
        Nat.mod_eq_of_lt (hMb_d.symm ▸ hr1_K2)
      have hmod_bt : (r + 1) % (unitSqBotPoly γ_sq).length < (unitSqBotPoly I_sq).length := by
        rw [hmod_bd, hMb_t]; exact hr1_K2
      have hbot_r := hBdryAff_bot ⟨r, hr_bd⟩ hr_bt hmod_bt (1 - α) h1α
      obtain ⟨hch_d, _, _, _⟩ := hBotEdge h2g r hr_bd
      obtain ⟨ed1, ed2⟩ := hch_d (hγ_sq_len.symm ▸ hr_lt_K)
      obtain ⟨hch_t, _, _, _⟩ := hBotEdge h2I r hr_bt
      obtain ⟨et1, et2⟩ := hch_t (hI_len.symm ▸ hr_lt_K)
      have hc_t : (unitSqBotPoly I_sq)[(r + 1) % (unitSqBotPoly γ_sq).length]'hmod_bt =
          (unitSqBotPoly I_sq)[(r + 1) % (unitSqBotPoly I_sq).length]'(Nat.mod_lt _
            (hMb_t.symm ▸ h0_K2)) := by
        apply hGetIdx; rw [hLen_bot]
      dsimp only at hbot_r
      rw [ed1, ed2, et1, hc_t, et2] at hbot_r
      have hd1' : γ_sq[γ_sq.length - 1 - r]'(by rw [hγ_sq_len, hK1_sub]; exact hi1_K) =
          γ_sq[i.val + 1]'(hγ_sq_len.symm ▸ hi1_K) := by
        apply hGetIdx; rw [hγ_sq_len, hK1_sub]
      have hd2' : γ_sq[γ_sq.length - 2 - r]'(by rw [hγ_sq_len, hK2_sub]; exact hi_K) =
          γ_sq[i.val]'(hγ_sq_len.symm ▸ hi_K) := by
        apply hGetIdx; rw [hγ_sq_len, hK2_sub]
      have ht1' : I_sq[I_sq.length - 1 - r]'(by rw [hI_len, hK1_sub]; exact hi1_K) =
          I_sq[i.val + 1]'(hI_len.symm ▸ hi1_K) := by
        apply hGetIdx; rw [hI_len, hK1_sub]
      have ht2' : I_sq[I_sq.length - 2 - r]'(by rw [hI_len, hK2_sub]; exact hi_K) =
          I_sq[i.val]'(hI_len.symm ▸ hi_K) := by
        apply hGetIdx; rw [hI_len, hK2_sub]
      rw [hd1', hd2', ht1', ht2'] at hbot_r
      have hcomm1 : (1 - (1 - α)) • (γ_sq[i.val + 1]'(hγ_sq_len.symm ▸ hi1_K)) +
          (1 - α) • (γ_sq[i.val]'(hγ_sq_len.symm ▸ hi_K)) =
          (1 - α) • (γ_sq[i.val]'(hγ_sq_len.symm ▸ hi_K)) +
            α • (γ_sq[i.val + 1]'(hγ_sq_len.symm ▸ hi1_K)) := by
        ext <;> dsimp <;> ring
      have hcomm2 : (1 - (1 - α)) • (I_sq[i.val + 1]'(hI_len.symm ▸ hi1_K)) +
          (1 - α) • (I_sq[i.val]'(hI_len.symm ▸ hi_K)) =
          (1 - α) • (I_sq[i.val]'(hI_len.symm ▸ hi_K)) +
            α • (I_sq[i.val + 1]'(hI_len.symm ▸ hi1_K)) := by
        ext <;> dsimp <;> ring
      rwa [hcomm1, hcomm2] at hbot_r

  have hChordAgreeFwd : ∀ p ∈ polyChainSet2D γ_sq,
      φ_top p = φ_bot p ∧ φ_top p ∈ polyChainSet2D I_sq := by
    intro p hp
    simp only [polyChainSet2D, Set.mem_iUnion] at hp ⊢
    rcases hp with ⟨i, hpi⟩
    rw [segment_eq_image] at hpi
    rcases hpi with ⟨α, hα, rfl⟩
    have hiK : i.val < K - 1 := by omega
    obtain ⟨heq1, heq2⟩ := hChordSegMap ⟨i.val, hiK⟩ α hα
    refine ⟨heq1.trans heq2.symm, ⟨i.val, by omega⟩, ?_⟩
    rw [heq1, segment_eq_image]
    exact ⟨α, hα, rfl⟩

  have hChordSurj : ∀ q ∈ polyChainSet2D I_sq,
      ∃ p ∈ polyChainSet2D γ_sq, φ_top p = q ∧ φ_bot p = q := by
    intro q hq
    simp only [polyChainSet2D, Set.mem_iUnion] at hq
    rcases hq with ⟨i, hqi⟩
    rw [segment_eq_image] at hqi
    rcases hqi with ⟨α, hα, rfl⟩
    have hiK : i.val < K - 1 := by omega
    obtain ⟨heq1, heq2⟩ := hChordSegMap ⟨i.val, hiK⟩ α hα
    refine ⟨(1 - α) • (γ_sq[i.val]'(by omega)) + α • (γ_sq[i.val + 1]'(by omega)), ?_, heq1, heq2⟩
    simp only [polyChainSet2D, Set.mem_iUnion]
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    rw [segment_eq_image]
    exact ⟨α, hα, rfl⟩

  have hChordAgreeInv : ∀ q ∈ polyChainSet2D I_sq, φ_top_inv q = φ_bot_inv q := by
    intro q hq
    obtain ⟨p, hp, hpt, hpb⟩ := hChordSurj q hq
    have hp_inter : p ∈ D_td ∩ D_bd := by rwa [hInter_dom]
    calc φ_top_inv q = φ_top_inv (φ_top p) := by rw [hpt]
      _ = p := hLeft_top p hp_inter.1
      _ = φ_bot_inv (φ_bot p) := (hLeft_bot p hp_inter.2).symm
      _ = φ_bot_inv q := by rw [hpb]

  let dom_sq := dom_top ++ dom_bot
  let tgt_sq := tgt_top ++ tgt_bot
  
  obtain ⟨ψ_sq, hψ_def⟩ : ∃ f : ℝ × ℝ → ℝ × ℝ,
      f = fun p => if p ∈ D_td then φ_top p else φ_bot p := ⟨_, rfl⟩
  obtain ⟨ψ_sq_inv, hψinv_def⟩ : ∃ f : ℝ × ℝ → ℝ × ℝ,
      f = fun q => if q ∈ D_tt then φ_top_inv q else φ_bot_inv q := ⟨_, rfl⟩

  have hψ_on_td : ∀ p ∈ D_td, ψ_sq p = φ_top p := by
    intro p hp; rw [hψ_def]; simp only [hp, ↓reduceIte]
  have hψ_on_bd : ∀ p ∈ D_bd, ψ_sq p = φ_bot p := by
    intro p hp
    rw [hψ_def]
    dsimp only
    split_ifs with htd
    · have hp_ch : p ∈ polyChainSet2D γ_sq := by
        rw [← hInter_dom]; exact ⟨htd, hp⟩
      exact (hChordAgreeFwd p hp_ch).1
    · rfl
  have hψinv_on_tt : ∀ q ∈ D_tt, ψ_sq_inv q = φ_top_inv q := by
    intro q hq; rw [hψinv_def]; simp only [hq, ↓reduceIte]
  have hψinv_on_bt : ∀ q ∈ D_bt, ψ_sq_inv q = φ_bot_inv q := by
    intro q hq
    rw [hψinv_def]
    dsimp only
    split_ifs with htt
    · have hq_ch : q ∈ polyChainSet2D I_sq := by
        rw [← hInter_tgt]; exact ⟨htt, hq⟩
      exact hChordAgreeInv q hq_ch
    · rfl
  clear hψ_def hψinv_def

  have hHull_dom_sq : (⋃ t ∈ dom_sq, triHull2D t) = closedSquare2 1 := by
    rw [← hUnion_dom]
    ext p
    simp only [dom_sq, Set.mem_iUnion, Set.mem_union, List.mem_append]
    constructor
    · rintro ⟨t, ht1 | ht2, hpt⟩
      · exact Or.inl ⟨t, ht1, hpt⟩
      · exact Or.inr ⟨t, ht2, hpt⟩
    · rintro (⟨t, ht1, hpt⟩ | ⟨t, ht2, hpt⟩)
      · exact ⟨t, Or.inl ht1, hpt⟩
      · exact ⟨t, Or.inr ht2, hpt⟩
  have hHull_tgt_sq : (⋃ u ∈ tgt_sq, triHull2D u) = closedSquare2 1 := by
    rw [← hUnion_tgt]
    ext q
    simp only [tgt_sq, Set.mem_iUnion, Set.mem_union, List.mem_append]
    constructor
    · rintro ⟨u, hu1 | hu2, hqu⟩
      · exact Or.inl ⟨u, hu1, hqu⟩
      · exact Or.inr ⟨u, hu2, hqu⟩
    · rintro (⟨u, hu1, hqu⟩ | ⟨u, hu2, hqu⟩)
      · exact ⟨u, Or.inl hu1, hqu⟩
      · exact ⟨u, Or.inr hu2, hqu⟩

  have hMaps_ψ : Set.MapsTo ψ_sq (closedSquare2 1) (closedSquare2 1) := by
    intro p hp
    rw [← hUnion_dom] at hp
    rw [← hUnion_tgt]
    rcases hp with htd | hbd
    · rw [hψ_on_td p htd]; exact Or.inl (hMaps_top htd)
    · rw [hψ_on_bd p hbd]; exact Or.inr (hMaps_bot hbd)

  have hMaps_ψinv : Set.MapsTo ψ_sq_inv (closedSquare2 1) (closedSquare2 1) := by
    intro q hq
    rw [← hUnion_tgt] at hq
    rw [← hUnion_dom]
    rcases hq with htt | hbt
    · rw [hψinv_on_tt q htt]; exact Or.inl (hMaps_top_inv htt)
    · rw [hψinv_on_bt q hbt]; exact Or.inr (hMaps_bot_inv hbt)

  have hLeft_ψ : ∀ p ∈ closedSquare2 1, ψ_sq_inv (ψ_sq p) = p := by
    intro p hp
    rw [← hUnion_dom] at hp
    rcases hp with htd | hbd
    · rw [hψ_on_td p htd, hψinv_on_tt _ (hMaps_top htd), hLeft_top p htd]
    · rw [hψ_on_bd p hbd, hψinv_on_bt _ (hMaps_bot hbd), hLeft_bot p hbd]

  have hRight_ψ : ∀ q ∈ closedSquare2 1, ψ_sq (ψ_sq_inv q) = q := by
    intro q hq
    rw [← hUnion_tgt] at hq
    rcases hq with htt | hbt
    · rw [hψinv_on_tt q htt, hψ_on_td _ (hMaps_top_inv htt), hRight_top q htt]
    · rw [hψinv_on_bt q hbt, hψ_on_bd _ (hMaps_bot_inv hbt), hRight_bot q hbt]

  have hPW_dom_sq : List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) dom_sq := by
    rw [List.pairwise_append]
    refine ⟨hPW_dt, hPW_db, fun d₁ hd₁ d₂ hd₂ => ?_⟩
    have hAvoid := hOpenTriAvoidEdges hDet_dt hConf_dt hEdge_dt d₁ hd₁
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hx_inter : x ∈ D_td ∩ D_bd :=
      ⟨Set.mem_biUnion hd₁ hx1.1, Set.mem_biUnion hd₂ hx2.1⟩
    rw [hInter_dom] at hx_inter
    simp only [polyChainSet2D, Set.mem_iUnion] at hx_inter
    rcases hx_inter with ⟨i, hxi⟩
    have hxi_edge : x ∈ polyEdgeSet2D (unitSqTopPoly γ_sq) := by
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      have hM : (unitSqTopPoly γ_sq).length = γ_sq.length + 2 := by simp [unitSqTopPoly]
      obtain ⟨h2g, _⟩ := hSpan_γ
      obtain ⟨hch, _, _, _⟩ := hTopEdge h2g i.val (by omega)
      obtain ⟨e1, e2⟩ := hch i.isLt
      exact ⟨⟨i.val, by omega⟩, by rwa [e1, e2]⟩
    exact Set.disjoint_left.mp hAvoid hx1 hxi_edge

  have hPW_tgt_sq : List.Pairwise (fun u₁ u₂ => Disjoint (triInt2D u₁) (triInt2D u₂)) tgt_sq := by
    rw [List.pairwise_append]
    refine ⟨hPW_tt, hPW_tb, fun u₁ hu₁ u₂ hu₂ => ?_⟩
    have hAvoid := hOpenTriAvoidEdges hDet_tt hConf_tt hEdge_tt u₁ hu₁
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hx_inter : x ∈ D_tt ∩ D_bt :=
      ⟨Set.mem_biUnion hu₁ hx1.1, Set.mem_biUnion hu₂ hx2.1⟩
    rw [hInter_tgt] at hx_inter
    simp only [polyChainSet2D, Set.mem_iUnion] at hx_inter
    rcases hx_inter with ⟨i, hxi⟩
    have hxi_edge : x ∈ polyEdgeSet2D (unitSqTopPoly I_sq) := by
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      have hM : (unitSqTopPoly I_sq).length = I_sq.length + 2 := by simp [unitSqTopPoly]
      obtain ⟨h2I, _⟩ := hSpan_I
      obtain ⟨hch, _, _, _⟩ := hTopEdge h2I i.val (by omega)
      obtain ⟨e1, e2⟩ := hch i.isLt
      exact ⟨⟨i.val, by omega⟩, by rwa [e1, e2]⟩
    exact Set.disjoint_left.mp hAvoid hx1 hxi_edge
  clear hOpenTriAvoidEdges hConf_dt hConf_tt hPW_dt hPW_db hPW_tt hPW_tb

  have hPaired_sq : IsPairedTri2D (closedSquare2 1) dom_sq tgt_sq ψ_sq ψ_sq_inv := by
    refine ⟨List.append_ne_nil_of_left_ne_nil hNe_dt dom_bot,
      by simp [dom_sq, tgt_sq, hLen_dt, hLen_db], ?_, ?_, hPW_dom_sq, hPW_tgt_sq,
      hHull_dom_sq, hHull_tgt_sq, hMaps_ψ, hMaps_ψinv, hLeft_ψ, hRight_ψ, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht1 | ht2
      · exact hDet_dt t ht1
      · exact hDet_db t ht2
    · intro u hu
      rcases List.mem_append.mp hu with hu1 | hu2
      · exact hDet_tt u hu1
      · exact hDet_tb u hu2
    · intro r hr
      dsimp only
      intro α β γ hα hβ hγ hsum
      have hp_hull : ∀ d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
          α • d.1 + β • d.2.1 + γ • d.2.2 ∈ triHull2D d := by
        intro d
        have hd_eq : d = (d.1, d.2.1, d.2.2) := rfl
        rw [hd_eq, hTriHullBary]
        exact ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      by_cases hr_lt : r.val < dom_top.length
      · have hr_tgt : r.val < tgt_top.length := by omega
        have hd_eq : dom_sq[r.val]'r.isLt = dom_top[r.val]'hr_lt :=
          List.getElem_append_left hr_lt
        have hu_eq : tgt_sq[r.val]'hr = tgt_top[r.val]'hr_tgt :=
          List.getElem_append_left hr_tgt
        have hp_td : α • (dom_top[r.val]'hr_lt).1 + β • (dom_top[r.val]'hr_lt).2.1 +
            γ • (dom_top[r.val]'hr_lt).2.2 ∈ D_td :=
          Set.mem_biUnion (List.getElem_mem _) (hp_hull _)
        have hp_sq : α • (dom_top[r.val]'hr_lt).1 + β • (dom_top[r.val]'hr_lt).2.1 +
            γ • (dom_top[r.val]'hr_lt).2.2 ∈ closedSquare2 1 := by
          rw [← hUnion_dom]; exact Or.inl hp_td
        have hfwd : ψ_sq (α • (dom_top[r.val]'hr_lt).1 + β • (dom_top[r.val]'hr_lt).2.1 +
            γ • (dom_top[r.val]'hr_lt).2.2) =
            α • (tgt_top[r.val]'hr_tgt).1 + β • (tgt_top[r.val]'hr_tgt).2.1 +
            γ • (tgt_top[r.val]'hr_tgt).2.2 := by
          rw [hψ_on_td _ hp_td]
          exact (hBary_top ⟨r.val, hr_lt⟩ hr_tgt).2.2.2 α β γ hα hβ hγ hsum
        have hinv : ψ_sq_inv (α • (tgt_top[r.val]'hr_tgt).1 + β • (tgt_top[r.val]'hr_tgt).2.1 +
            γ • (tgt_top[r.val]'hr_tgt).2.2) =
            α • (dom_top[r.val]'hr_lt).1 + β • (dom_top[r.val]'hr_lt).2.1 +
            γ • (dom_top[r.val]'hr_lt).2.2 := by
          rw [← hfwd, hLeft_ψ _ hp_sq]
        rw [hd_eq, hu_eq]
        exact ⟨hfwd, hinv⟩
      · have hr_dom_len : r.val < dom_top.length + dom_bot.length := by
          simpa [dom_sq] using r.isLt
        have hr_bot : r.val - dom_top.length < dom_bot.length := by omega
        have hr_tbot : r.val - tgt_top.length < tgt_bot.length := by omega
        have hd_eq : dom_sq[r.val]'r.isLt = dom_bot[r.val - dom_top.length]'hr_bot :=
          List.getElem_append_right (Nat.le_of_not_lt hr_lt)
        have hu_eq : tgt_sq[r.val]'hr = tgt_bot[r.val - dom_top.length]'(by omega) := by
          rw [List.getElem_append_right (by omega)]
          apply hGetIdx; omega
        have hp_bd : α • (dom_bot[r.val - dom_top.length]'hr_bot).1 +
            β • (dom_bot[r.val - dom_top.length]'hr_bot).2.1 +
            γ • (dom_bot[r.val - dom_top.length]'hr_bot).2.2 ∈ D_bd :=
          Set.mem_biUnion (List.getElem_mem _) (hp_hull _)
        have hp_sq : α • (dom_bot[r.val - dom_top.length]'hr_bot).1 +
            β • (dom_bot[r.val - dom_top.length]'hr_bot).2.1 +
            γ • (dom_bot[r.val - dom_top.length]'hr_bot).2.2 ∈ closedSquare2 1 := by
          rw [← hUnion_dom]; exact Or.inr hp_bd
        have hfwd : ψ_sq (α • (dom_bot[r.val - dom_top.length]'hr_bot).1 +
            β • (dom_bot[r.val - dom_top.length]'hr_bot).2.1 +
            γ • (dom_bot[r.val - dom_top.length]'hr_bot).2.2) =
            α • (tgt_bot[r.val - dom_top.length]'(by omega)).1 +
            β • (tgt_bot[r.val - dom_top.length]'(by omega)).2.1 +
            γ • (tgt_bot[r.val - dom_top.length]'(by omega)).2.2 := by
          rw [hψ_on_bd _ hp_bd]
          exact (hBary_bot ⟨r.val - dom_top.length, hr_bot⟩ (by omega)).2.2.2 α β γ hα hβ hγ hsum
        have hinv : ψ_sq_inv (α • (tgt_bot[r.val - dom_top.length]'(by omega)).1 +
            β • (tgt_bot[r.val - dom_top.length]'(by omega)).2.1 +
            γ • (tgt_bot[r.val - dom_top.length]'(by omega)).2.2) =
            α • (dom_bot[r.val - dom_top.length]'hr_bot).1 +
            β • (dom_bot[r.val - dom_top.length]'hr_bot).2.1 +
            γ • (dom_bot[r.val - dom_top.length]'hr_bot).2.2 := by
          rw [← hfwd, hLeft_ψ _ hp_sq]
        rw [hd_eq, hu_eq]
        exact ⟨hfwd, hinv⟩
  clear hBary_top hBary_bot hDet_dt hDet_db hDet_tt hDet_tb
    hMaps_top hMaps_bot hMaps_top_inv hMaps_bot_inv
    hLeft_top hLeft_bot hRight_top hRight_bot hTriHullBary

  have hChordImg_sq : ψ_sq '' polyChainSet2D γ_sq = segment ℝ qL_tgt qR_tgt := by
    rw [← hI_chainSet]
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp_td : p ∈ D_td := by
        have hp_inter : p ∈ D_td ∩ D_bd := by rwa [hInter_dom]
        exact hp_inter.1
      rw [hψ_on_td p hp_td]
      exact (hChordAgreeFwd p hp).2
    · intro hq
      obtain ⟨p, hp, hpt, _⟩ := hChordSurj q hq
      refine ⟨p, hp, ?_⟩
      have hp_td : p ∈ D_td := by
        have hp_inter : p ∈ D_td ∩ D_bd := by rwa [hInter_dom]
        exact hp_inter.1
      rw [hψ_on_td p hp_td, hpt]

  
  let qL_dom : ℝ × ℝ := γ_sq[0]'(by omega)
  let qR_dom : ℝ × ℝ := γ_sq[γ_sq.length - 1]'(by omega)
  have hT_qL_dom : T_aff qL_dom = γ[0]'h0 := hT_γ0 (by omega)
  have hT_qR_dom : T_aff qR_dom = γ[γ.length - 1]'hL := hT_γL (by omega)

  have hTopCapWitness : ∀ (r_idx : ℕ) (hr_d : r_idx < (unitSqTopPoly γ_sq).length)
      (hr_t : r_idx < (unitSqTopPoly I_sq).length),
      let a_d := (unitSqTopPoly γ_sq)[r_idx]'hr_d
      let b_d := (unitSqTopPoly γ_sq)[(r_idx + 1) % (unitSqTopPoly γ_sq).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt hr_d))
      let a_t := (unitSqTopPoly I_sq)[r_idx]'hr_t
      let b_t := (unitSqTopPoly I_sq)[(r_idx + 1) % (unitSqTopPoly I_sq).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt hr_t))
      (∃ d ∈ dom_sq,
        segment ℝ a_d b_d ∈
          ({segment ℝ d.1 d.2.1, segment ℝ d.2.1 d.2.2, segment ℝ d.2.2 d.1} :
            Set (Set (ℝ × ℝ)))) ∧
      (∃ u ∈ tgt_sq,
        segment ℝ a_t b_t ∈
          ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
            Set (Set (ℝ × ℝ)))) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ψ_sq ((1 - α) • a_d + α • b_d) = (1 - α) • a_t + α • b_t ∧
        ψ_sq_inv ((1 - α) • a_t + α • b_t) = (1 - α) • a_d + α • b_d := by
    intro r_idx hr_d hr_t
    obtain ⟨d, hd, hd_seg⟩ := hEdge_dt ⟨r_idx, hr_d⟩
    obtain ⟨u, hu, hu_seg⟩ := hEdge_tt ⟨r_idx, hr_t⟩
    refine ⟨⟨d, List.mem_append_left _ hd, hd_seg⟩,
      ⟨u, List.mem_append_left _ hu, hu_seg⟩, ?_⟩
    intro α hα
    let p := (1 - α) • ((unitSqTopPoly γ_sq)[r_idx]'hr_d) +
      α • ((unitSqTopPoly γ_sq)[(r_idx + 1) % (unitSqTopPoly γ_sq).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt hr_d)))
    have hp_edge : p ∈ polyEdgeSet2D (unitSqTopPoly γ_sq) := by
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      refine ⟨⟨r_idx, hr_d⟩, ?_⟩
      rw [segment_eq_image]; exact ⟨α, hα, rfl⟩
    have hp_td : p ∈ D_td := by
      dsimp [D_td]; rw [hHull_dt]; exact hPT_td.2.2.2.1 hp_edge
    have hp_sq : p ∈ closedSquare2 1 := by rw [← hUnion_dom]; exact Or.inl hp_td
    have hc_mod : (unitSqTopPoly I_sq)[(r_idx + 1) % (unitSqTopPoly γ_sq).length]'(by
        rw [← hLen_top]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hr_d)) =
        (unitSqTopPoly I_sq)[(r_idx + 1) % (unitSqTopPoly I_sq).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt hr_t)) := by
      apply hGetIdx; rw [hLen_top]
    have hfwd : ψ_sq p = (1 - α) • ((unitSqTopPoly I_sq)[r_idx]'hr_t) +
        α • ((unitSqTopPoly I_sq)[(r_idx + 1) % (unitSqTopPoly I_sq).length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt hr_t))) := by
      rw [hψ_on_td p hp_td]
      have haff := hBdryAff_top ⟨r_idx, hr_d⟩ hr_t
        (by rw [← hLen_top]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hr_d)) α hα
      rwa [hc_mod] at haff
    exact ⟨hfwd, by rw [← hfwd, hLeft_ψ p hp_sq]⟩

  have hBotCapWitness : ∀ (r_idx : ℕ) (hr_d : r_idx < (unitSqBotPoly γ_sq).length)
      (hr_t : r_idx < (unitSqBotPoly I_sq).length),
      let a_d := (unitSqBotPoly γ_sq)[r_idx]'hr_d
      let b_d := (unitSqBotPoly γ_sq)[(r_idx + 1) % (unitSqBotPoly γ_sq).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt hr_d))
      let a_t := (unitSqBotPoly I_sq)[r_idx]'hr_t
      let b_t := (unitSqBotPoly I_sq)[(r_idx + 1) % (unitSqBotPoly I_sq).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt hr_t))
      (∃ d ∈ dom_sq,
        segment ℝ a_d b_d ∈
          ({segment ℝ d.1 d.2.1, segment ℝ d.2.1 d.2.2, segment ℝ d.2.2 d.1} :
            Set (Set (ℝ × ℝ)))) ∧
      (∃ u ∈ tgt_sq,
        segment ℝ a_t b_t ∈
          ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
            Set (Set (ℝ × ℝ)))) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ψ_sq ((1 - α) • a_d + α • b_d) = (1 - α) • a_t + α • b_t ∧
        ψ_sq_inv ((1 - α) • a_t + α • b_t) = (1 - α) • a_d + α • b_d := by
    intro r_idx hr_d hr_t
    obtain ⟨d, hd, hd_seg⟩ := hEdge_db ⟨r_idx, hr_d⟩
    obtain ⟨u, hu, hu_seg⟩ := hEdge_tb ⟨r_idx, hr_t⟩
    refine ⟨⟨d, List.mem_append_right _ hd, hd_seg⟩,
      ⟨u, List.mem_append_right _ hu, hu_seg⟩, ?_⟩
    intro α hα
    let p := (1 - α) • ((unitSqBotPoly γ_sq)[r_idx]'hr_d) +
      α • ((unitSqBotPoly γ_sq)[(r_idx + 1) % (unitSqBotPoly γ_sq).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt hr_d)))
    have hp_edge : p ∈ polyEdgeSet2D (unitSqBotPoly γ_sq) := by
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      refine ⟨⟨r_idx, hr_d⟩, ?_⟩
      rw [segment_eq_image]; exact ⟨α, hα, rfl⟩
    have hp_bd : p ∈ D_bd := by
      dsimp [D_bd]; rw [hHull_db]; exact hPT_bd.2.2.2.1 hp_edge
    have hp_sq : p ∈ closedSquare2 1 := by rw [← hUnion_dom]; exact Or.inr hp_bd
    have hc_mod : (unitSqBotPoly I_sq)[(r_idx + 1) % (unitSqBotPoly γ_sq).length]'(by
        rw [← hLen_bot]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hr_d)) =
        (unitSqBotPoly I_sq)[(r_idx + 1) % (unitSqBotPoly I_sq).length]'(Nat.mod_lt _
        (Nat.zero_lt_of_lt hr_t)) := by
      apply hGetIdx; rw [hLen_bot]
    have hfwd : ψ_sq p = (1 - α) • ((unitSqBotPoly I_sq)[r_idx]'hr_t) +
        α • ((unitSqBotPoly I_sq)[(r_idx + 1) % (unitSqBotPoly I_sq).length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt hr_t))) := by
      rw [hψ_on_bd p hp_bd]
      have haff := hBdryAff_bot ⟨r_idx, hr_d⟩ hr_t
        (by rw [← hLen_bot]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hr_d)) α hα
      rwa [hc_mod] at haff
    exact ⟨hfwd, by rw [← hfwd, hLeft_ψ p hp_sq]⟩

  have hBdry6_sq : ∀ k : Fin 6,
      let s_d := (rrcsUnitSqSegs qL_dom qR_dom)[k.val]'(by simp [rrcsUnitSqSegs])
      let s_u := (rrcsUnitSqSegs qL_tgt qR_tgt)[k.val]'(by simp [rrcsUnitSqSegs])
      (∃ d ∈ dom_sq,
        segment ℝ s_d.1 s_d.2 ∈
          ({segment ℝ d.1 d.2.1, segment ℝ d.2.1 d.2.2, segment ℝ d.2.2 d.1} :
            Set (Set (ℝ × ℝ)))) ∧
      (∃ u ∈ tgt_sq,
        segment ℝ s_u.1 s_u.2 ∈
          ({segment ℝ u.1 u.2.1, segment ℝ u.2.1 u.2.2, segment ℝ u.2.2 u.1} :
            Set (Set (ℝ × ℝ)))) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ψ_sq ((1 - α) • s_d.1 + α • s_d.2) = (1 - α) • s_u.1 + α • s_u.2 ∧
        ψ_sq_inv ((1 - α) • s_u.1 + α • s_u.2) = (1 - α) • s_d.1 + α • s_d.2 := by
    have hMt_d : (unitSqTopPoly γ_sq).length = K + 2 := by simp [unitSqTopPoly, hγ_sq_len]
    have hMt_t : (unitSqTopPoly I_sq).length = K + 2 := by simp [unitSqTopPoly, hI_len]
    have hMb_d : (unitSqBotPoly γ_sq).length = K + 2 := by simp [unitSqBotPoly, hγ_sq_len]
    have hMb_t : (unitSqBotPoly I_sq).length = K + 2 := by simp [unitSqBotPoly, hI_len]
    have hKm1_lt : K - 1 < K + 2 := Nat.lt_of_le_of_lt (Nat.sub_le K 1) (Nat.lt_add_of_pos_right (by norm_num))
    have hK_lt : K < K + 2 := Nat.lt_add_of_pos_right (by norm_num)
    have hKp1_lt : K + 1 < K + 2 := Nat.lt_succ_self (K + 1)
    obtain ⟨h2g, _⟩ := hSpan_γ
    obtain ⟨h2I, _⟩ := hSpan_I
    intro k
    fin_cases k
    · 
      have hw := hBotCapWitness K (hMb_d.symm ▸ hK_lt) (hMb_t.symm ▸ hK_lt)
      obtain ⟨_, _, hKd, _⟩ := hBotEdge h2g K (hMb_d.symm ▸ hK_lt)
      obtain ⟨ed1, ed2⟩ := hKd hγ_sq_len.symm
      obtain ⟨_, _, hKt, _⟩ := hBotEdge h2I K (hMb_t.symm ▸ hK_lt)
      obtain ⟨et1, et2⟩ := hKt hI_len.symm
      dsimp only [rrcsUnitSqSegs] at hw ⊢
      rw [ed1, ed2, et1, et2] at hw
      exact hw
    · 
      have hw := hBotCapWitness (K + 1) (hMb_d.symm ▸ hKp1_lt) (hMb_t.symm ▸ hKp1_lt)
      obtain ⟨_, _, _, hK2d⟩ := hBotEdge h2g (K + 1) (hMb_d.symm ▸ hKp1_lt)
      obtain ⟨ed1, ed2⟩ := hK2d (congrArg (· + 1) hγ_sq_len.symm)
      obtain ⟨_, _, _, hK2t⟩ := hBotEdge h2I (K + 1) (hMb_t.symm ▸ hKp1_lt)
      obtain ⟨et1, et2⟩ := hK2t (congrArg (· + 1) hI_len.symm)
      dsimp only [rrcsUnitSqSegs] at hw ⊢
      rw [ed1, ed2, et1, et2, hI_last] at hw
      exact hw
    · 
      have hw := hTopCapWitness (K - 1) (hMt_d.symm ▸ hKm1_lt) (hMt_t.symm ▸ hKm1_lt)
      obtain ⟨_, hK1d, _, _⟩ := hTopEdge h2g (K - 1) (hMt_d.symm ▸ hKm1_lt)
      obtain ⟨ed1, ed2⟩ := hK1d (congrArg (· - 1) hγ_sq_len.symm)
      obtain ⟨_, hK1t, _, _⟩ := hTopEdge h2I (K - 1) (hMt_t.symm ▸ hKm1_lt)
      obtain ⟨et1, et2⟩ := hK1t (congrArg (· - 1) hI_len.symm)
      dsimp only [rrcsUnitSqSegs] at hw ⊢
      rw [ed1, ed2, et1, et2, hI_last] at hw
      exact hw
    · 
      have hw := hTopCapWitness K (hMt_d.symm ▸ hK_lt) (hMt_t.symm ▸ hK_lt)
      obtain ⟨_, _, hKd, _⟩ := hTopEdge h2g K (hMt_d.symm ▸ hK_lt)
      obtain ⟨ed1, ed2⟩ := hKd hγ_sq_len.symm
      obtain ⟨_, _, hKt, _⟩ := hTopEdge h2I K (hMt_t.symm ▸ hK_lt)
      obtain ⟨et1, et2⟩ := hKt hI_len.symm
      dsimp only [rrcsUnitSqSegs] at hw ⊢
      rw [ed1, ed2, et1, et2] at hw
      exact hw
    · 
      have hw := hTopCapWitness (K + 1) (hMt_d.symm ▸ hKp1_lt) (hMt_t.symm ▸ hKp1_lt)
      obtain ⟨_, _, _, hK2d⟩ := hTopEdge h2g (K + 1) (hMt_d.symm ▸ hKp1_lt)
      obtain ⟨ed1, ed2⟩ := hK2d (congrArg (· + 1) hγ_sq_len.symm)
      obtain ⟨_, _, _, hK2t⟩ := hTopEdge h2I (K + 1) (hMt_t.symm ▸ hKp1_lt)
      obtain ⟨et1, et2⟩ := hK2t (congrArg (· + 1) hI_len.symm)
      dsimp only [rrcsUnitSqSegs] at hw ⊢
      rw [ed1, ed2, et1, et2, hI_0] at hw
      exact hw
    · 
      have hw := hBotCapWitness (K - 1) (hMb_d.symm ▸ hKm1_lt) (hMb_t.symm ▸ hKm1_lt)
      obtain ⟨_, hK1d, _, _⟩ := hBotEdge h2g (K - 1) (hMb_d.symm ▸ hKm1_lt)
      obtain ⟨ed1, ed2⟩ := hK1d (congrArg (· - 1) hγ_sq_len.symm)
      obtain ⟨_, hK1t, _, _⟩ := hBotEdge h2I (K - 1) (hMb_t.symm ▸ hKm1_lt)
      obtain ⟨et1, et2⟩ := hK1t (congrArg (· - 1) hI_len.symm)
      dsimp only [rrcsUnitSqSegs] at hw ⊢
      rw [ed1, ed2, et1, et2, hI_0] at hw
      exact hw
  clear hTopEdge hBotEdge hBdryAff_top hBdryAff_bot
    hEdge_dt hEdge_tt hEdge_db hEdge_tb hTopCapWitness hBotCapWitness
    hPT_td hPT_tt hPT_bd hPT_bt hHull_dt hHull_tt hHull_db hHull_tb
    hψ_on_td hψ_on_bd hψinv_on_tt hψinv_on_bt
    hChordSegMap hChordAgreeFwd hChordSurj hChordAgreeInv

  
  let mapTriT : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun t => (T_aff t.1, T_aff t.2.1, T_aff t.2.2)
  let domTris_B := dom_sq.map mapTriT
  let tgtTris_B := tgt_sq.map mapTriT
  let φ_B : ℝ × ℝ → ℝ × ℝ := fun p => T_aff (ψ_sq (T_inv_aff p))
  let φ_B_inv : ℝ × ℝ → ℝ × ℝ := fun q => T_aff (ψ_sq_inv (T_inv_aff q))

  have hAffComb2 : ∀ (f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (α : ℝ) (a b : ℝ × ℝ),
      f ((1 - α) • a + α • b) = (1 - α) • f a + α • f b := by
    intro f α a b
    have hlin := f.apply_lineMap a b α
    simpa [AffineMap.lineMap_apply_module] using hlin

  have hAffComb3 : ∀ (f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (α β γ : ℝ) (a b c : ℝ × ℝ),
      α + β + γ = 1 →
      f (α • a + β • b + γ • c) = α • f a + β • f b + γ • f c := by
    intro f α β γ a b c hsum
    have hv : α • a + β • b + γ • c = (β • (b - a) + γ • (c - a)) +ᵥ a := by
      have hα : α = 1 - β - γ := by linarith
      rw [hα]; ext <;> dsimp <;> ring
    rw [hv, f.map_vadd, map_add, map_smul, map_smul]
    have hl1 : f.linear (b - a) = f b - f a := f.linear_apply_vsub b a
    have hl2 : f.linear (c - a) = f c - f a := f.linear_apply_vsub c a
    rw [hl1, hl2]
    have hα : α = 1 - β - γ := by linarith
    rw [hα]; ext <;> dsimp <;> ring

  obtain ⟨hNe_sq, hLen_sq, hDet_dom_sq, hDet_tgt_sq, hPW_dsq, hPW_tsq,
      hCov_dsq, hCov_tsq, hMaps_dsq, hMaps_tsq, hLeft_sq, hRight_sq, hBary_sq⟩ := hPaired_sq

  refine ⟨domTris_B, tgtTris_B, φ_B, φ_B_inv, ?_, ?_, ?_⟩
  · 
    refine ⟨by simp [domTris_B, hNe_sq], by simp [domTris_B, tgtTris_B, hLen_sq],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_map.mp ht with ⟨d, hd, rfl⟩
      dsimp [mapTriT]
      rw [hT_det]
      exact mul_pos (mul_pos hρ_d hρ_n) (hDet_dom_sq d hd)
    · intro u hu
      rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
      dsimp [mapTriT]
      rw [hT_det]
      exact mul_pos (mul_pos hρ_d hρ_n) (hDet_tgt_sq v hv)
    · refine hPW_dsq.map mapTriT ?_
      intro d₁ d₂ hdisj
      dsimp [mapTriT]
      rw [← hT_int, ← hT_int]
      exact Set.disjoint_image_of_injective hT_inj hdisj
    · refine hPW_tsq.map mapTriT ?_
      intro u₁ u₂ hdisj
      dsimp [mapTriT]
      rw [← hT_int, ← hT_int]
      exact Set.disjoint_image_of_injective hT_inj hdisj
    · ext p
      simp only [domTris_B, List.mem_map, Set.mem_iUnion, hRotRect_iff]
      constructor
      · rintro ⟨_, ⟨d, hd, rfl⟩, hp⟩
        dsimp [mapTriT] at hp
        rw [← hT_hull] at hp
        rcases hp with ⟨q, hq, rfl⟩
        rw [hT_left, ← hCov_dsq]
        exact Set.mem_biUnion hd hq
      · intro hp
        rw [← hCov_dsq] at hp
        simp only [Set.mem_iUnion] at hp
        rcases hp with ⟨d, hd, hqd⟩
        refine ⟨mapTriT d, ⟨d, hd, rfl⟩, ?_⟩
        dsimp [mapTriT]
        rw [← hT_hull]
        exact ⟨T_inv_aff p, hqd, hT_right p⟩
    · ext p
      simp only [tgtTris_B, List.mem_map, Set.mem_iUnion, hRotRect_iff]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, hp⟩
        dsimp [mapTriT] at hp
        rw [← hT_hull] at hp
        rcases hp with ⟨q, hq, rfl⟩
        rw [hT_left, ← hCov_tsq]
        exact Set.mem_biUnion hu hq
      · intro hp
        rw [← hCov_tsq] at hp
        simp only [Set.mem_iUnion] at hp
        rcases hp with ⟨u, hu, hqu⟩
        refine ⟨mapTriT u, ⟨u, hu, rfl⟩, ?_⟩
        dsimp [mapTriT]
        rw [← hT_hull]
        exact ⟨T_inv_aff p, hqu, hT_right p⟩
    · intro p hp
      rw [hRotRect_iff] at hp ⊢
      dsimp [φ_B]
      rw [hT_left]
      exact hMaps_dsq hp
    · intro q hq
      rw [hRotRect_iff] at hq ⊢
      dsimp [φ_B_inv]
      rw [hT_left]
      exact hMaps_tsq hq
    · intro p hp
      rw [hRotRect_iff] at hp
      dsimp [φ_B, φ_B_inv]
      rw [hT_left, hLeft_sq _ hp, hT_right]
    · intro q hq
      rw [hRotRect_iff] at hq
      dsimp [φ_B, φ_B_inv]
      rw [hT_left, hRight_sq _ hq, hT_right]
    · intro r hr
      dsimp only
      intro α β γ hα hβ hγ hsum
      have hr_dsq : r.val < dom_sq.length := by simpa [domTris_B] using r.isLt
      have hr_tsq : r.val < tgt_sq.length := by simpa [tgtTris_B] using hr
      obtain ⟨hfwd, hinv⟩ := hBary_sq ⟨r.val, hr_dsq⟩ hr_tsq α β γ hα hβ hγ hsum
      simp only [domTris_B, tgtTris_B, List.getElem_map, mapTriT]
      refine ⟨?_, ?_⟩
      · dsimp [φ_B]
        rw [hAffComb3 T_inv_aff α β γ _ _ _ hsum, hT_left, hT_left, hT_left, hfwd,
          hAffComb3 T_aff α β γ _ _ _ hsum]
      · dsimp [φ_B_inv]
        rw [hAffComb3 T_inv_aff α β γ _ _ _ hsum, hT_left, hT_left, hT_left, hinv,
          hAffComb3 T_aff α β γ _ _ _ hsum]
  · 
    have hcomp_eq : φ_B '' polyChainSet2D γ =
        ⇑T_aff '' (ψ_sq '' (⇑T_inv_aff '' polyChainSet2D γ)) := by
      dsimp [φ_B]
      rw [← Set.image_comp, ← Set.image_comp]
      rfl
    rw [hcomp_eq, hMapChain T_inv_aff γ, ← hγ_sq_def,
      hChordImg_sq, image_segment ℝ T_aff, hT_aL_tgt, hT_aR_tgt]
  · 
    have hT_mm : T_aff (-1, -1) = vboxPtDN c_k d_k (-ρ_d) (-ρ_n) := by
      rw [hT_apply]; dsimp; rw [mul_neg_one, mul_neg_one]
    have hT_pm : T_aff (1, -1) = vboxPtDN c_k d_k ρ_d (-ρ_n) := by
      rw [hT_apply]; dsimp; rw [mul_one, mul_neg_one]
    have hT_pp : T_aff (1, 1) = vboxPtDN c_k d_k ρ_d ρ_n := by
      rw [hT_apply]; dsimp; rw [mul_one, mul_one]
    have hT_mp : T_aff (-1, 1) = vboxPtDN c_k d_k (-ρ_d) ρ_n := by
      rw [hT_apply]; dsimp; rw [mul_neg_one, mul_one]
    have hListDom : vboxBdrySegs c_k d_k ρ_d ρ_n (γ[0]'h0) (γ[γ.length - 1]'hL) =
        (rrcsUnitSqSegs qL_dom qR_dom).map (fun s => (T_aff s.1, T_aff s.2)) := by
      simp only [vboxBdrySegs, rrcsUnitSqSegs, List.map_cons, List.map_nil,
        hT_mm, hT_pm, hT_pp, hT_mp, hT_qL_dom, hT_qR_dom]
    have hListTgt : vboxBdrySegs c_k d_k ρ_d ρ_n aL_tgt aR_tgt =
        (rrcsUnitSqSegs qL_tgt qR_tgt).map (fun s => (T_aff s.1, T_aff s.2)) := by
      simp only [vboxBdrySegs, rrcsUnitSqSegs, qL_tgt, qR_tgt, List.map_cons, List.map_nil,
        hT_mm, hT_pm, hT_pp, hT_mp, hT_aL_tgt, hT_aR_tgt]
    have hSegPairDom : ∀ k : Fin 6,
        (vboxBdrySegs c_k d_k ρ_d ρ_n (γ[0]'h0)
          (γ[γ.length - 1]'hL))[k.val]'(by simp [vboxBdrySegs]) =
        (T_aff ((rrcsUnitSqSegs qL_dom qR_dom)[k.val]'(by simp [rrcsUnitSqSegs])).1,
         T_aff ((rrcsUnitSqSegs qL_dom qR_dom)[k.val]'(by simp [rrcsUnitSqSegs])).2) := by
      intro k; simp only [hListDom, List.getElem_map]
    have hSegPairTgt : ∀ k : Fin 6,
        (vboxBdrySegs c_k d_k ρ_d ρ_n aL_tgt aR_tgt)[k.val]'(by simp [vboxBdrySegs]) =
        (T_aff ((rrcsUnitSqSegs qL_tgt qR_tgt)[k.val]'(by simp [rrcsUnitSqSegs])).1,
         T_aff ((rrcsUnitSqSegs qL_tgt qR_tgt)[k.val]'(by simp [rrcsUnitSqSegs])).2) := by
      intro k; simp only [hListTgt, List.getElem_map]
    intro k
    obtain ⟨⟨d, hd, hd_seg⟩, ⟨u, hu, hu_seg⟩, haff_k⟩ := hBdry6_sq k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd_seg hu_seg
    dsimp only
    rw [hSegPairDom k, hSegPairTgt k]
    refine ⟨⟨mapTriT d, List.mem_map_of_mem hd, ?_⟩,
      ⟨mapTriT u, List.mem_map_of_mem hu, ?_⟩, ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      dsimp [mapTriT]
      rcases hd_seg with h1 | h2 | h3
      · left; rw [← image_segment ℝ T_aff, ← image_segment ℝ T_aff, h1]
      · right; left; rw [← image_segment ℝ T_aff, ← image_segment ℝ T_aff, h2]
      · right; right; rw [← image_segment ℝ T_aff, ← image_segment ℝ T_aff, h3]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      dsimp [mapTriT]
      rcases hu_seg with h1 | h2 | h3
      · left; rw [← image_segment ℝ T_aff, ← image_segment ℝ T_aff, h1]
      · right; left; rw [← image_segment ℝ T_aff, ← image_segment ℝ T_aff, h2]
      · right; right; rw [← image_segment ℝ T_aff, ← image_segment ℝ T_aff, h3]
    · intro α hα
      obtain ⟨hfwd, hinv⟩ := haff_k α hα
      refine ⟨?_, ?_⟩
      · dsimp [φ_B]
        rw [hAffComb2 T_inv_aff, hT_left, hT_left, hfwd, hAffComb2 T_aff]
      · dsimp [φ_B_inv]
        rw [hAffComb2 T_inv_aff, hT_left, hT_left, hinv, hAffComb2 T_aff]


theorem ann_box_fan_and_capped_polygons (hWind : WindingEngineSpec)
    (hPoly2D : RelPolyHomeo2DSpec)
    (R₀ : ℝ) (c_k d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ) (β : List (ℝ × ℝ))
    (hR₀ : 2 < R₀)
    (hd_unit : d_k.1 ^ 2 + d_k.2 ^ 2 = 1)
    (hρd : 0 < ρ_d)
    (hρn : 0 < ρ_n)
    (hBk_sub : ∀ p ∈ rotRect2D c_k d_k (-d_k.2, d_k.1) ρ_d ρ_n, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2)
    (hβ_len : 3 ≤ β.length)
    (hSimple : IsSimplePoly2D β)
    (hβ_props : ∀ h0 : 0 < β.length, ∀ hL : β.length - 1 < β.length,
      let n_k := (-d_k.2, d_k.1)
      let aR := β[0]'h0
      let aL := β[β.length - 1]'hL
      ((aR.1 - c_k.1) * d_k.1 + (aR.2 - c_k.2) * d_k.2 = ρ_d ∧
        |(aR.1 - c_k.1) * n_k.1 + (aR.2 - c_k.2) * n_k.2| < ρ_n) ∧
      ((aL.1 - c_k.1) * d_k.1 + (aL.2 - c_k.2) * d_k.2 = -ρ_d ∧
        |(aL.1 - c_k.1) * n_k.1 + (aL.2 - c_k.2) * n_k.2| < ρ_n) ∧
      (∀ p ∈ polyChainSet2D β \ {aR, aL},
        |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧ p ∉ rotRect2D c_k d_k n_k ρ_d ρ_n))
    (h0 : 0 < β.length) (hL : β.length - 1 < β.length) :
    let n_k := (-d_k.2, d_k.1)
    let B_k := rotRect2D c_k d_k n_k ρ_d ρ_n
    let B_k_open := openRotRect2D c_k d_k n_k ρ_d ρ_n
    let aR := β[0]'h0
    let aL := β[β.length - 1]'hL
    let C_mm := vboxPtDN c_k d_k (-ρ_d) (-ρ_n)
    let C_pm := vboxPtDN c_k d_k ρ_d (-ρ_n)
    let C_pp := vboxPtDN c_k d_k ρ_d ρ_n
    let C_mp := vboxPtDN c_k d_k (-ρ_d) ρ_n
    let B_verts : List (ℝ × ℝ) := [C_mm, C_pm, C_pp, C_mp, c_k]
    let fanSegs := vboxBdrySegs c_k d_k ρ_d ρ_n aL aR
    let fanTris := fanSegs.map (fun s => (c_k, s.1, s.2))
    β.Nodup ∧
    B_verts.Nodup ∧
    (∀ p ∈ β, ∀ q ∈ B_verts, p ≠ q) ∧
    (∀ p ∈ β, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) ∧
    (∀ q ∈ B_verts, |q.1| < R₀ / 2 ∧ |q.2| < R₀ / 2) ∧
    (∀ s ∈ fanSegs, 0 < det2D (s.1 - c_k) (s.2 - c_k)) ∧
    List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) fanTris ∧
    (⋃ s ∈ fanSegs, triHull2D (c_k, s.1, s.2)) = B_k ∧
    (∀ s ∈ fanSegs, triHull2D (c_k, s.1, s.2) \ B_k_open = segment ℝ s.1 s.2) ∧
    (∀ t₁ ∈ fanTris, ∀ t₂ ∈ fanTris,
      triHull2D t₁ ∩ triHull2D t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2})) ∧
    ∃ (P_in Q_out'' : List (ℝ × ℝ)) (k_max : ℕ),
      IsSimplePoly2D P_in ∧
      IsSimplePoly2D Q_out'' ∧
      Q_out''.Nodup ∧
      (∀ v ∈ P_in, v ∈ β ∨ v ∈ B_verts) ∧
      (∀ v ∈ Q_out'', v ∈ β ∨ v ∈ B_verts) ∧
      (∃ z₁ : ℝ × ℝ, z₁ ∉ polyEdgeSet2D P_in ∧ wRay P_in z₁ = 1) ∧
      1 ≤ k_max ∧
      k_max < Q_out''.length ∧
      (∀ (hq0 : 0 < Q_out''.length) (hqk : k_max < Q_out''.length),
        (Q_out''[0]'hq0).1 < (Q_out''[k_max]'hqk).1 ∧
        (∀ v ∈ Q_out'', (Q_out''[0]'hq0).1 ≤ v.1 ∧ v.1 ≤ (Q_out''[k_max]'hqk).1) ∧
        (∀ v ∈ P_in, (Q_out''[0]'hq0).1 ≤ v.1 ∧ v.1 ≤ (Q_out''[k_max]'hqk).1) ∧
        (Q_out''[0]'hq0 ∈ polyEdgeSet2D P_in → Q_out''[0]'hq0 ∈ P_in) ∧
        (Q_out''[k_max]'hqk ∈ polyEdgeSet2D P_in → Q_out''[k_max]'hqk ∈ P_in)) ∧
      (∀ x : ℝ × ℝ,
        wRay Q_out'' x = wRay P_in x + (fanSegs.map (fun s => wRay [c_k, s.1, s.2] x)).sum) ∧
      (∀ i : Fin (β.length - 1), ∃ m : Fin P_in.length,
        segment ℝ (β[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
            (β[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) =
          segment ℝ (P_in[m.val]'m.isLt)
            (P_in[(m.val + 1) % P_in.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) ∧
      (∀ s ∈ fanSegs,
        (∃ m : Fin P_in.length,
          segment ℝ s.1 s.2 =
            segment ℝ (P_in[m.val]'m.isLt)
              (P_in[(m.val + 1) % P_in.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) ∨
        (∃ r : Fin Q_out''.length,
          segment ℝ s.1 s.2 =
            segment ℝ (Q_out''[r.val]'r.isLt)
              (Q_out''[(r.val + 1) % Q_out''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))))) ∧
      (∀ r : Fin Q_out''.length,
        let u := Q_out''[r.val]'r.isLt
        let v := Q_out''[(r.val + 1) % Q_out''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
        ∀ z ∈ polyEdgeSet2D P_in ∩ segment ℝ u v,
          (z ∈ P_in ∧ z ∈ ({u, v} : Set (ℝ × ℝ))) ∨
          ∃ m : Fin P_in.length,
            segment ℝ u v =
              segment ℝ (P_in[m.val]'m.isLt)
                (P_in[(m.val + 1) % P_in.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) :=
by
  classical
  
  let uCoord : (ℝ × ℝ) → ℝ × ℝ → ℝ := fun d p => (p.1 - c_k.1) * d.1 + (p.2 - c_k.2) * d.2
  let vCoord : (ℝ × ℝ) → ℝ × ℝ → ℝ := fun d p => (p.1 - c_k.1) * (-d.2) + (p.2 - c_k.2) * d.1
  have hu_vbox : ∀ {d : ℝ × ℝ}, d.1 ^ 2 + d.2 ^ 2 = 1 → ∀ x y : ℝ,
      uCoord d (vboxPtDN c_k d x y) = x := by
    intro d hd x y
    dsimp only [uCoord, vboxPtDN]
    linear_combination x * hd
  have hv_vbox : ∀ {d : ℝ × ℝ}, d.1 ^ 2 + d.2 ^ 2 = 1 → ∀ x y : ℝ,
      vCoord d (vboxPtDN c_k d x y) = y := by
    intro d hd x y
    dsimp only [vCoord, vboxPtDN]
    linear_combination y * hd
  have hvbox_uv : ∀ {d : ℝ × ℝ}, d.1 ^ 2 + d.2 ^ 2 = 1 → ∀ p : ℝ × ℝ,
      vboxPtDN c_k d (uCoord d p) (vCoord d p) = p := by
    intro d hd p
    ext
    · dsimp only [vboxPtDN, uCoord, vCoord]
      linear_combination (p.1 - c_k.1) * hd
    · dsimp only [vboxPtDN, uCoord, vCoord]
      linear_combination (p.2 - c_k.2) * hd
  have huv_inj : ∀ {d : ℝ × ℝ}, d.1 ^ 2 + d.2 ^ 2 = 1 → ∀ {p q : ℝ × ℝ},
      uCoord d p = uCoord d q → vCoord d p = vCoord d q → p = q := by
    intro d hd p q hu hv
    rw [← hvbox_uv hd p, ← hvbox_uv hd q, hu, hv]
  have hu_ck : ∀ d : ℝ × ℝ, uCoord d c_k = 0 := fun d => by simp [uCoord]
  have hv_ck : ∀ d : ℝ × ℝ, vCoord d c_k = 0 := fun d => by simp [vCoord]
  have hu_aff2 : ∀ (d : ℝ × ℝ) {a b : ℝ}, a + b = 1 → ∀ p q : ℝ × ℝ,
      uCoord d (a • p + b • q) = a * uCoord d p + b * uCoord d q := by
    intro d a b hab p q
    have ha : a = 1 - b := by linarith
    subst ha
    dsimp only [uCoord, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hv_aff2 : ∀ (d : ℝ × ℝ) {a b : ℝ}, a + b = 1 → ∀ p q : ℝ × ℝ,
      vCoord d (a • p + b • q) = a * vCoord d p + b * vCoord d q := by
    intro d a b hab p q
    have ha : a = 1 - b := by linarith
    subst ha
    dsimp only [vCoord, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hu_aff3 : ∀ (d : ℝ × ℝ) {a b c : ℝ}, a + b + c = 1 → ∀ p q r : ℝ × ℝ,
      uCoord d (a • p + b • q + c • r) = a * uCoord d p + b * uCoord d q + c * uCoord d r := by
    intro d a b c habc p q r
    have ha : a = 1 - b - c := by linarith
    subst ha
    dsimp only [uCoord, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hv_aff3 : ∀ (d : ℝ × ℝ) {a b c : ℝ}, a + b + c = 1 → ∀ p q r : ℝ × ℝ,
      vCoord d (a • p + b • q + c • r) = a * vCoord d p + b * vCoord d q + c * vCoord d r := by
    intro d a b c habc p q r
    have ha : a = 1 - b - c := by linarith
    subst ha
    dsimp only [vCoord, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hdet_uv : ∀ {d : ℝ × ℝ}, d.1 ^ 2 + d.2 ^ 2 = 1 → ∀ p₁ p₂ p₃ : ℝ × ℝ,
      det2D (p₂ - p₁) (p₃ - p₁) =
        (uCoord d p₂ - uCoord d p₁) * (vCoord d p₃ - vCoord d p₁) -
        (vCoord d p₂ - vCoord d p₁) * (uCoord d p₃ - uCoord d p₁) := by
    intro d hd p₁ p₂ p₃
    dsimp only [det2D, uCoord, vCoord, Prod.fst_sub, Prod.snd_sub]
    linear_combination -((p₂.1 - p₁.1) * (p₃.2 - p₁.2) - (p₂.2 - p₁.2) * (p₃.1 - p₁.1)) * hd
  have hdet_ck : ∀ {d : ℝ × ℝ}, d.1 ^ 2 + d.2 ^ 2 = 1 → ∀ p₂ p₃ : ℝ × ℝ,
      det2D (p₂ - c_k) (p₃ - c_k) = uCoord d p₂ * vCoord d p₃ - vCoord d p₂ * uCoord d p₃ := by
    intro d hd p₂ p₃
    rw [hdet_uv hd c_k p₂ p₃, hu_ck, hv_ck]
    ring
  have hRotRect_conv : ∀ d : ℝ × ℝ, Convex ℝ (rotRect2D c_k d (-d.2, d.1) ρ_d ρ_n) := by
    intro d p hp q hq a b ha hb hab
    have hpu := abs_le.mp hp.1
    have hpv := abs_le.mp hp.2
    have hqu := abs_le.mp hq.1
    have hqv := abs_le.mp hq.2
    have h1 : uCoord d (a • p + b • q) = a * uCoord d p + b * uCoord d q := hu_aff2 d hab p q
    have h2 : vCoord d (a • p + b • q) = a * vCoord d p + b * vCoord d q := hv_aff2 d hab p q
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · change -ρ_d ≤ uCoord d (a • p + b • q)
      rw [h1]
      have hlo : a * (-ρ_d) + b * (-ρ_d) ≤ a * uCoord d p + b * uCoord d q :=
        add_le_add (mul_le_mul_of_nonneg_left hpu.1 ha) (mul_le_mul_of_nonneg_left hqu.1 hb)
      have hsum : a * (-ρ_d) + b * (-ρ_d) = -ρ_d := by linear_combination -ρ_d * hab
      linarith
    · change uCoord d (a • p + b • q) ≤ ρ_d
      rw [h1]
      have hhi : a * uCoord d p + b * uCoord d q ≤ a * ρ_d + b * ρ_d :=
        add_le_add (mul_le_mul_of_nonneg_left hpu.2 ha) (mul_le_mul_of_nonneg_left hqu.2 hb)
      have hsum : a * ρ_d + b * ρ_d = ρ_d := by linear_combination ρ_d * hab
      linarith
    · change -ρ_n ≤ vCoord d (a • p + b • q)
      rw [h2]
      have hlo : a * (-ρ_n) + b * (-ρ_n) ≤ a * vCoord d p + b * vCoord d q :=
        add_le_add (mul_le_mul_of_nonneg_left hpv.1 ha) (mul_le_mul_of_nonneg_left hqv.1 hb)
      have hsum : a * (-ρ_n) + b * (-ρ_n) = -ρ_n := by linear_combination -ρ_n * hab
      linarith
    · change vCoord d (a • p + b • q) ≤ ρ_n
      rw [h2]
      have hhi : a * vCoord d p + b * vCoord d q ≤ a * ρ_n + b * ρ_n :=
        add_le_add (mul_le_mul_of_nonneg_left hpv.2 ha) (mul_le_mul_of_nonneg_left hqv.2 hb)
      have hsum : a * ρ_n + b * ρ_n = ρ_n := by linear_combination ρ_n * hab
      linarith
  have hOpenRotRect_conv : ∀ d : ℝ × ℝ, Convex ℝ (openRotRect2D c_k d (-d.2, d.1) ρ_d ρ_n) := by
    intro d p hp q hq a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hq
    · have hpu := abs_lt.mp hp.1
      have hpv := abs_lt.mp hp.2
      have hqu := abs_lt.mp hq.1
      have hqv := abs_lt.mp hq.2
      have h1 : uCoord d (a • p + b • q) = a * uCoord d p + b * uCoord d q := hu_aff2 d hab p q
      have h2 : vCoord d (a • p + b • q) = a * vCoord d p + b * vCoord d q := hv_aff2 d hab p q
      refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
      · change -ρ_d < uCoord d (a • p + b • q)
        rw [h1]
        have hlo : a * (-ρ_d) + b * (-ρ_d) < a * uCoord d p + b * uCoord d q :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hpu.1 ha_pos)
            (mul_le_mul_of_nonneg_left (le_of_lt hqu.1) hb)
        have hsum : a * (-ρ_d) + b * (-ρ_d) = -ρ_d := by linear_combination -ρ_d * hab
        linarith
      · change uCoord d (a • p + b • q) < ρ_d
        rw [h1]
        have hhi : a * uCoord d p + b * uCoord d q < a * ρ_d + b * ρ_d :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hpu.2 ha_pos)
            (mul_le_mul_of_nonneg_left (le_of_lt hqu.2) hb)
        have hsum : a * ρ_d + b * ρ_d = ρ_d := by linear_combination ρ_d * hab
        linarith
      · change -ρ_n < vCoord d (a • p + b • q)
        rw [h2]
        have hlo : a * (-ρ_n) + b * (-ρ_n) < a * vCoord d p + b * vCoord d q :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hpv.1 ha_pos)
            (mul_le_mul_of_nonneg_left (le_of_lt hqv.1) hb)
        have hsum : a * (-ρ_n) + b * (-ρ_n) = -ρ_n := by linear_combination -ρ_n * hab
        linarith
      · change vCoord d (a • p + b • q) < ρ_n
        rw [h2]
        have hhi : a * vCoord d p + b * vCoord d q < a * ρ_n + b * ρ_n :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hpv.2 ha_pos)
            (mul_le_mul_of_nonneg_left (le_of_lt hqv.2) hb)
        have hsum : a * ρ_n + b * ρ_n = ρ_n := by linear_combination ρ_n * hab
        linarith
  have hMemTriHull : ∀ (A B C p : ℝ × ℝ),
      p ∈ triHull2D (A, B, C) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ p = α • A + β • B + γ • C := by
    clear hWind hPoly2D hR₀ hd_unit hρd hρn hBk_sub hβ_len hSimple hβ_props h0 hL
      hu_vbox hv_vbox hvbox_uv huv_inj hu_ck hv_ck hu_aff2 hv_aff2 hu_aff3 hv_aff3
      hdet_uv hdet_ck hRotRect_conv hOpenRotRect_conv uCoord vCoord
    intro A B C p
    constructor
    · intro hp
      let S : Set (ℝ × ℝ) :=
        {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ q = α • A + β • B + γ • C}
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
        rintro q (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvS : Convex ℝ S := by
        rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
          y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ a b ha hb hab
        refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
          add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hb hα₂),
          add_nonneg (mul_nonneg ha hβ₁) (mul_nonneg hb hβ₂),
          add_nonneg (mul_nonneg ha hγ₁) (mul_nonneg hb hγ₂),
          by linear_combination a * hsum₁ + b * hsum₂ + hab, ?_⟩
        ext <;> simp [smul_eq_mul] <;> ring
      exact convexHull_min hSub hConvS hp
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hA : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hC : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hConv : Convex ℝ (triHull2D (A, B, C)) := convex_convexHull ℝ _
      by_cases hbg : β + γ = 0
      · have hb0 : β = 0 := by linarith
        have hc0 : γ = 0 := by linarith
        have ha1 : α = 1 := by linarith
        subst hb0 hc0 ha1
        simpa using hA
      · have hbg_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbg)
        let q : ℝ × ℝ := (β / (β + γ)) • B + (γ / (β + γ)) • C
        have hq : q ∈ triHull2D (A, B, C) :=
          hConv hB hC (div_nonneg hβ (le_of_lt hbg_pos)) (div_nonneg hγ (le_of_lt hbg_pos))
            (by field_simp)
        have hEq : α • A + β • B + γ • C = α • A + (β + γ) • q := by
          dsimp only [q]
          have hne : β + γ ≠ 0 := ne_of_gt hbg_pos
          ext <;> { simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp; ring }
        rw [hEq]
        exact hConv hA hq hα (le_of_lt hbg_pos) (by linarith)

  
  let n_k : ℝ × ℝ := (-d_k.2, d_k.1)
  let B_k : Set (ℝ × ℝ) := rotRect2D c_k d_k n_k ρ_d ρ_n
  let B_k_open : Set (ℝ × ℝ) := openRotRect2D c_k d_k n_k ρ_d ρ_n
  let aR : ℝ × ℝ := β[0]'h0
  let aL : ℝ × ℝ := β[β.length - 1]'hL
  let C_mm : ℝ × ℝ := vboxPtDN c_k d_k (-ρ_d) (-ρ_n)
  let C_pm : ℝ × ℝ := vboxPtDN c_k d_k ρ_d (-ρ_n)
  let C_pp : ℝ × ℝ := vboxPtDN c_k d_k ρ_d ρ_n
  let C_mp : ℝ × ℝ := vboxPtDN c_k d_k (-ρ_d) ρ_n
  let B_verts : List (ℝ × ℝ) := [C_mm, C_pm, C_pp, C_mp, c_k]
  let fanSegs : List ((ℝ × ℝ) × (ℝ × ℝ)) := vboxBdrySegs c_k d_k ρ_d ρ_n aL aR
  let fanTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fanSegs.map (fun s => (c_k, s.1, s.2))
  obtain ⟨⟨haR_u, haR_v⟩, ⟨haL_u, haL_v⟩, hChain_props⟩ := hβ_props h0 hL

  
  
  
  have hPillar1 :
      B_verts.Nodup ∧
      (∀ q ∈ B_verts, q ∈ B_k) ∧
      (∀ s ∈ fanSegs, 0 < det2D (s.1 - c_k) (s.2 - c_k)) ∧
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) fanTris ∧
      (⋃ s ∈ fanSegs, triHull2D (c_k, s.1, s.2)) = B_k ∧
      (∀ s ∈ fanSegs, triHull2D (c_k, s.1, s.2) \ B_k_open = segment ℝ s.1 s.2) ∧
      (∀ t₁ ∈ fanTris, ∀ t₂ ∈ fanTris,
        triHull2D t₁ ∩ triHull2D t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2})) := by
    have hu_mm : uCoord d_k C_mm = -ρ_d := hu_vbox hd_unit (-ρ_d) (-ρ_n)
    have hv_mm : vCoord d_k C_mm = -ρ_n := hv_vbox hd_unit (-ρ_d) (-ρ_n)
    have hu_pm : uCoord d_k C_pm = ρ_d := hu_vbox hd_unit ρ_d (-ρ_n)
    have hv_pm : vCoord d_k C_pm = -ρ_n := hv_vbox hd_unit ρ_d (-ρ_n)
    have hu_pp : uCoord d_k C_pp = ρ_d := hu_vbox hd_unit ρ_d ρ_n
    have hv_pp : vCoord d_k C_pp = ρ_n := hv_vbox hd_unit ρ_d ρ_n
    have hu_mp : uCoord d_k C_mp = -ρ_d := hu_vbox hd_unit (-ρ_d) ρ_n
    have hv_mp : vCoord d_k C_mp = ρ_n := hv_vbox hd_unit (-ρ_d) ρ_n
    have hu_aR : uCoord d_k aR = ρ_d := haR_u
    have hv_aR_abs : |vCoord d_k aR| < ρ_n := haR_v
    have hu_aL : uCoord d_k aL = -ρ_d := haL_u
    have hv_aL_abs : |vCoord d_k aL| < ρ_n := haL_v
    rcases abs_lt.mp hv_aR_abs with ⟨hvR_lo, hvR_hi⟩
    rcases abs_lt.mp hv_aL_abs with ⟨hvL_lo, hvL_hi⟩

    have hB_nodup : B_verts.Nodup := by
      dsimp only [B_verts]
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h | h | h)
        · have := congrArg (uCoord d_k) h; rw [hu_mm, hu_pm] at this; linarith
        · have := congrArg (uCoord d_k) h; rw [hu_mm, hu_pp] at this; linarith
        · have := congrArg (vCoord d_k) h; rw [hv_mm, hv_mp] at this; linarith
        · have := congrArg (uCoord d_k) h; rw [hu_mm, hu_ck] at this; linarith
      · rw [List.nodup_cons]
        refine ⟨?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (h | h | h)
          · have := congrArg (vCoord d_k) h; rw [hv_pm, hv_pp] at this; linarith
          · have := congrArg (uCoord d_k) h; rw [hu_pm, hu_mp] at this; linarith
          · have := congrArg (uCoord d_k) h; rw [hu_pm, hu_ck] at this; linarith
        · rw [List.nodup_cons]
          refine ⟨?_, ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro (h | h)
            · have := congrArg (uCoord d_k) h; rw [hu_pp, hu_mp] at this; linarith
            · have := congrArg (uCoord d_k) h; rw [hu_pp, hu_ck] at this; linarith
          · rw [List.nodup_cons]
            refine ⟨?_, List.nodup_singleton _⟩
            simp only [List.mem_singleton]
            intro h
            have := congrArg (uCoord d_k) h; rw [hu_mp, hu_ck] at this; linarith

    have hPtInBk : ∀ p : ℝ × ℝ, |uCoord d_k p| ≤ ρ_d → |vCoord d_k p| ≤ ρ_n → p ∈ B_k :=
      fun _ hu hv => ⟨hu, hv⟩
    have hB_in_Bk : ∀ q ∈ B_verts, q ∈ B_k := by
      intro q hq
      dsimp only [B_verts] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | hq_ck
      · exact hPtInBk C_mm (by rw [hu_mm, abs_neg, abs_of_pos hρd]) (by rw [hv_mm, abs_neg, abs_of_pos hρn])
      · exact hPtInBk C_pm (by rw [hu_pm, abs_of_pos hρd]) (by rw [hv_pm, abs_neg, abs_of_pos hρn])
      · exact hPtInBk C_pp (by rw [hu_pp, abs_of_pos hρd]) (by rw [hv_pp, abs_of_pos hρn])
      · exact hPtInBk C_mp (by rw [hu_mp, abs_neg, abs_of_pos hρd]) (by rw [hv_mp, abs_of_pos hρn])
      · rw [hq_ck]
        exact hPtInBk c_k (by rw [hu_ck, abs_zero]; linarith) (by rw [hv_ck, abs_zero]; linarith)
    have haR_in_Bk : aR ∈ B_k :=
      hPtInBk aR (by rw [hu_aR, abs_of_pos hρd]) (le_of_lt hv_aR_abs)
    have haL_in_Bk : aL ∈ B_k :=
      hPtInBk aL (by rw [hu_aL, abs_neg, abs_of_pos hρd]) (le_of_lt hv_aL_abs)

    have hDet0 : 0 < det2D (C_mm - c_k) (C_pm - c_k) := by
      rw [hdet_ck hd_unit, hu_mm, hv_mm, hu_pm, hv_pm]
      have : (-ρ_d) * (-ρ_n) - (-ρ_n) * ρ_d = 2 * ρ_d * ρ_n := by ring
      rw [this]; exact mul_pos (mul_pos zero_lt_two hρd) hρn
    have hDet1 : 0 < det2D (C_pm - c_k) (aR - c_k) := by
      rw [hdet_ck hd_unit, hu_pm, hv_pm, hu_aR]
      have : ρ_d * vCoord d_k aR - (-ρ_n) * ρ_d = ρ_d * (ρ_n + vCoord d_k aR) := by ring
      rw [this]; exact mul_pos hρd (by linarith)
    have hDet2 : 0 < det2D (aR - c_k) (C_pp - c_k) := by
      rw [hdet_ck hd_unit, hu_aR, hu_pp, hv_pp]
      have : ρ_d * ρ_n - vCoord d_k aR * ρ_d = ρ_d * (ρ_n - vCoord d_k aR) := by ring
      rw [this]; exact mul_pos hρd (by linarith)
    have hDet3 : 0 < det2D (C_pp - c_k) (C_mp - c_k) := by
      rw [hdet_ck hd_unit, hu_pp, hv_pp, hu_mp, hv_mp]
      have : ρ_d * ρ_n - ρ_n * (-ρ_d) = 2 * ρ_d * ρ_n := by ring
      rw [this]; exact mul_pos (mul_pos zero_lt_two hρd) hρn
    have hDet4 : 0 < det2D (C_mp - c_k) (aL - c_k) := by
      rw [hdet_ck hd_unit, hu_mp, hv_mp, hu_aL]
      have : (-ρ_d) * vCoord d_k aL - ρ_n * (-ρ_d) = ρ_d * (ρ_n - vCoord d_k aL) := by ring
      rw [this]; exact mul_pos hρd (by linarith)
    have hDet5 : 0 < det2D (aL - c_k) (C_mm - c_k) := by
      rw [hdet_ck hd_unit, hu_aL, hu_mm, hv_mm]
      have : (-ρ_d) * (-ρ_n) - vCoord d_k aL * (-ρ_d) = ρ_d * (ρ_n + vCoord d_k aL) := by ring
      rw [this]; exact mul_pos hρd (by linarith)

    have hFan_det : ∀ s ∈ fanSegs, 0 < det2D (s.1 - c_k) (s.2 - c_k) := by
      intro s hs
      dsimp only [fanSegs, vboxBdrySegs] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hDet0
      · exact hDet1
      · exact hDet2
      · exact hDet3
      · exact hDet4
      · exact hDet5

    
    have hSegBdry : ∀ (A B : ℝ × ℝ), A ∈ B_k → B ∈ B_k →
        ((uCoord d_k A = ρ_d ∧ uCoord d_k B = ρ_d) ∨
         (uCoord d_k A = -ρ_d ∧ uCoord d_k B = -ρ_d) ∨
         (vCoord d_k A = ρ_n ∧ vCoord d_k B = ρ_n) ∨
         (vCoord d_k A = -ρ_n ∧ vCoord d_k B = -ρ_n)) →
        triHull2D (c_k, A, B) \ B_k_open = segment ℝ A B := by
      intro A B hA hB hSide
      ext p
      constructor
      · rintro ⟨hp_tri, hp_not_open⟩
        obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hMemTriHull c_k A B p).mp hp_tri
        rcases eq_or_lt_of_le hα with rfl | hα_pos
        · rw [zero_smul, zero_add]
          exact ⟨β, γ, hβ, hγ, by linarith, rfl⟩
        · exfalso
          apply hp_not_open
          have hck_open : c_k ∈ B_k_open :=
            ⟨by change |uCoord d_k c_k| < ρ_d; rw [hu_ck, abs_zero]; exact hρd,
             by change |vCoord d_k c_k| < ρ_n; rw [hv_ck, abs_zero]; exact hρn⟩
          rcases eq_or_lt_of_le (add_nonneg hβ hγ) with hbg0 | hbg_pos
          · have hb0 : β = 0 := by linarith
            have hc0 : γ = 0 := by linarith
            have ha1 : α = 1 := by linarith
            subst hb0 hc0 ha1
            simpa using hck_open
          · let q : ℝ × ℝ := (β / (β + γ)) • A + (γ / (β + γ)) • B
            have hq_Bk : q ∈ B_k :=
              hRotRect_conv d_k hA hB (div_nonneg hβ (le_of_lt hbg_pos))
                (div_nonneg hγ (le_of_lt hbg_pos)) (by field_simp)
            have hEq : α • c_k + β • A + γ • B = α • c_k + (β + γ) • q := by
              dsimp only [q]
              have hne : β + γ ≠ 0 := ne_of_gt hbg_pos
              ext <;> { simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp; ring }
            rw [hEq]
            have hqu := abs_le.mp hq_Bk.1
            have hqv := abs_le.mp hq_Bk.2
            have hu_val : uCoord d_k (α • c_k + (β + γ) • q) = (β + γ) * uCoord d_k q := by
              rw [hu_aff2 d_k (by linarith) c_k q, hu_ck]; ring
            have hv_val : vCoord d_k (α • c_k + (β + γ) • q) = (β + γ) * vCoord d_k q := by
              rw [hv_aff2 d_k (by linarith) c_k q, hv_ck]; ring
            have hbg_lt1 : β + γ < 1 := by linarith
            refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
            · change -ρ_d < uCoord d_k (α • c_k + (β + γ) • q)
              rw [hu_val]
              have h1 : (β + γ) * (-ρ_d) ≤ (β + γ) * uCoord d_k q :=
                mul_le_mul_of_nonneg_left hqu.1 (le_of_lt hbg_pos)
              have h2 : -ρ_d < (β + γ) * (-ρ_d) := by
                have := mul_lt_mul_of_pos_right hbg_lt1 hρd
                linarith
              linarith
            · change uCoord d_k (α • c_k + (β + γ) • q) < ρ_d
              rw [hu_val]
              calc (β + γ) * uCoord d_k q ≤ (β + γ) * ρ_d :=
                  mul_le_mul_of_nonneg_left hqu.2 (le_of_lt hbg_pos)
                _ < 1 * ρ_d := mul_lt_mul_of_pos_right hbg_lt1 hρd
                _ = ρ_d := one_mul ρ_d
            · change -ρ_n < vCoord d_k (α • c_k + (β + γ) • q)
              rw [hv_val]
              have h1 : (β + γ) * (-ρ_n) ≤ (β + γ) * vCoord d_k q :=
                mul_le_mul_of_nonneg_left hqv.1 (le_of_lt hbg_pos)
              have h2 : -ρ_n < (β + γ) * (-ρ_n) := by
                have := mul_lt_mul_of_pos_right hbg_lt1 hρn
                linarith
              linarith
            · change vCoord d_k (α • c_k + (β + γ) • q) < ρ_n
              rw [hv_val]
              calc (β + γ) * vCoord d_k q ≤ (β + γ) * ρ_n :=
                  mul_le_mul_of_nonneg_left hqv.2 (le_of_lt hbg_pos)
                _ < 1 * ρ_n := mul_lt_mul_of_pos_right hbg_lt1 hρn
                _ = ρ_n := one_mul ρ_n
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨(hMemTriHull c_k A B _).mpr ⟨0, a, b, le_rfl, ha, hb, by linarith, by simp⟩, ?_⟩
        intro hp_open
        rcases hSide with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu : uCoord d_k (a • A + b • B) = ρ_d := by
            rw [hu_aff2 d_k hab A B, h1, h2]; linear_combination ρ_d * hab
          have := (abs_lt.mp hp_open.1).2; change uCoord d_k (a • A + b • B) < ρ_d at this; linarith
        · have hu : uCoord d_k (a • A + b • B) = -ρ_d := by
            rw [hu_aff2 d_k hab A B, h1, h2]; linear_combination -ρ_d * hab
          have := (abs_lt.mp hp_open.1).1; change -ρ_d < uCoord d_k (a • A + b • B) at this; linarith
        · have hv : vCoord d_k (a • A + b • B) = ρ_n := by
            rw [hv_aff2 d_k hab A B, h1, h2]; linear_combination ρ_n * hab
          have := (abs_lt.mp hp_open.2).2; change vCoord d_k (a • A + b • B) < ρ_n at this; linarith
        · have hv : vCoord d_k (a • A + b • B) = -ρ_n := by
            rw [hv_aff2 d_k hab A B, h1, h2]; linear_combination -ρ_n * hab
          have := (abs_lt.mp hp_open.2).1; change -ρ_n < vCoord d_k (a • A + b • B) at this; linarith

    have hFan_bdry : ∀ s ∈ fanSegs, triHull2D (c_k, s.1, s.2) \ B_k_open = segment ℝ s.1 s.2 := by
      intro s hs
      dsimp only [fanSegs, vboxBdrySegs] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hSegBdry C_mm C_pm (hB_in_Bk _ (by simp [B_verts])) (hB_in_Bk _ (by simp [B_verts]))
          (Or.inr (Or.inr (Or.inr ⟨hv_mm, hv_pm⟩)))
      · exact hSegBdry C_pm aR (hB_in_Bk _ (by simp [B_verts])) haR_in_Bk
          (Or.inl ⟨hu_pm, hu_aR⟩)
      · exact hSegBdry aR C_pp haR_in_Bk (hB_in_Bk _ (by simp [B_verts]))
          (Or.inl ⟨hu_aR, hu_pp⟩)
      · exact hSegBdry C_pp C_mp (hB_in_Bk _ (by simp [B_verts])) (hB_in_Bk _ (by simp [B_verts]))
          (Or.inr (Or.inr (Or.inl ⟨hv_pp, hv_mp⟩)))
      · exact hSegBdry C_mp aL (hB_in_Bk _ (by simp [B_verts])) haL_in_Bk
          (Or.inr (Or.inl ⟨hu_mp, hu_aL⟩))
      · exact hSegBdry aL C_mm haL_in_Bk (hB_in_Bk _ (by simp [B_verts]))
          (Or.inr (Or.inl ⟨hu_aL, hu_mm⟩))

    
    have hFan_cov : (⋃ s ∈ fanSegs, triHull2D (c_k, s.1, s.2)) = B_k := by
      apply Set.Subset.antisymm
      · refine Set.iUnion₂_subset fun s hs => convexHull_min ?_ (hRotRect_conv d_k)
        have hck_Bk : c_k ∈ B_k := hB_in_Bk c_k (by simp [B_verts])
        dsimp only [fanSegs, vboxBdrySegs] at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
          { rintro p (hp | hp | hp) <;> rw [hp]
            · exact hck_Bk
            · first | exact haR_in_Bk | exact haL_in_Bk | exact hB_in_Bk _ (by simp [B_verts, C_mm, C_pm, C_pp, C_mp])
            · first | exact haR_in_Bk | exact haL_in_Bk | exact hB_in_Bk _ (by simp [B_verts, C_mm, C_pm, C_pp, C_mp]) }
      · intro p hp
        let u := uCoord d_k p
        let v := vCoord d_k p
        let vR := vCoord d_k aR
        let vL := vCoord d_k aL
        rcases abs_le.mp hp.1 with ⟨hu_lo, hu_hi⟩
        rcases abs_le.mp hp.2 with ⟨hv_lo, hv_hi⟩
        change -ρ_d ≤ u at hu_lo; change u ≤ ρ_d at hu_hi
        change -ρ_n ≤ v at hv_lo; change v ≤ ρ_n at hv_hi
        have hRecon : ∀ (s : (ℝ × ℝ) × (ℝ × ℝ)), s ∈ fanSegs →
            ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
            β * uCoord d_k s.1 + γ * uCoord d_k s.2 = u →
            β * vCoord d_k s.1 + γ * vCoord d_k s.2 = v →
            p ∈ ⋃ s' ∈ fanSegs, triHull2D (c_k, s'.1, s'.2) := by
          intro s hs α β γ hα hβ hγ hsum hru hrv
          refine Set.mem_iUnion₂.mpr ⟨s, hs, (hMemTriHull c_k s.1 s.2 p).mpr ⟨α, β, γ, hα, hβ, hγ, hsum, ?_⟩⟩
          apply huv_inj hd_unit
          · rw [hu_aff3 d_k hsum, hu_ck]; linarith
          · rw [hv_aff3 d_k hsum, hv_ck]; linarith
        have hD0_pos : 0 < 2 * ρ_d * ρ_n := mul_pos (mul_pos zero_lt_two hρd) hρn
        have hρd_ne : ρ_d ≠ 0 := ne_of_gt hρd
        have hρn_ne : ρ_n ≠ 0 := ne_of_gt hρn
        by_cases hSec : ρ_n * |u| ≤ ρ_d * |v|
        · by_cases hv_le0 : v ≤ 0
          · 
            have habs_v : |v| = -v := abs_of_nonpos hv_le0
            rw [habs_v] at hSec
            have hu_abs_bd : |u| * ρ_n ≤ (-v) * ρ_d := by linarith
            have h1 : -u * ρ_n ≤ (-v) * ρ_d := by
              calc -u * ρ_n ≤ |u| * ρ_n := mul_le_mul_of_nonneg_right (neg_le_abs u) (le_of_lt hρn)
                _ ≤ (-v) * ρ_d := hu_abs_bd
            have h2 : u * ρ_n ≤ (-v) * ρ_d := by
              calc u * ρ_n ≤ |u| * ρ_n := mul_le_mul_of_nonneg_right (le_abs_self u) (le_of_lt hρn)
                _ ≤ (-v) * ρ_d := hu_abs_bd
            refine hRecon (C_mm, C_pm) (by simp [fanSegs, vboxBdrySegs, C_mm, C_pm])
              ((ρ_n + v) / ρ_n) ((-ρ_d * v - ρ_n * u) / (2 * ρ_d * ρ_n))
              ((-ρ_d * v + ρ_n * u) / (2 * ρ_d * ρ_n))
              (div_nonneg (by linarith) (le_of_lt hρn))
              (div_nonneg (by linarith) (le_of_lt hD0_pos))
              (div_nonneg (by linarith) (le_of_lt hD0_pos))
              (by field_simp; ring)
              (by rw [hu_mm, hu_pm]; field_simp; ring)
              (by rw [hv_mm, hv_pm]; field_simp; ring)
          · 
            have hv_pos : 0 < v := lt_of_not_ge hv_le0
            have habs_v : |v| = v := abs_of_pos hv_pos
            rw [habs_v] at hSec
            have h1 : -u * ρ_n ≤ v * ρ_d := by
              calc -u * ρ_n ≤ |u| * ρ_n := mul_le_mul_of_nonneg_right (neg_le_abs u) (le_of_lt hρn)
                _ ≤ v * ρ_d := by linarith
            have h2 : u * ρ_n ≤ v * ρ_d := by
              calc u * ρ_n ≤ |u| * ρ_n := mul_le_mul_of_nonneg_right (le_abs_self u) (le_of_lt hρn)
                _ ≤ v * ρ_d := by linarith
            refine hRecon (C_pp, C_mp) (by simp [fanSegs, vboxBdrySegs, C_pp, C_mp])
              ((ρ_n - v) / ρ_n) ((ρ_d * v + ρ_n * u) / (2 * ρ_d * ρ_n))
              ((ρ_d * v - ρ_n * u) / (2 * ρ_d * ρ_n))
              (div_nonneg (by linarith) (le_of_lt hρn))
              (div_nonneg (by linarith) (le_of_lt hD0_pos))
              (div_nonneg (by linarith) (le_of_lt hD0_pos))
              (by field_simp; ring)
              (by rw [hu_pp, hu_mp]; field_simp; ring)
              (by rw [hv_pp, hv_mp]; field_simp; ring)
        · have hSec_lt : ρ_d * |v| < ρ_n * |u| := lt_of_not_ge hSec
          have hu_ne0 : u ≠ 0 := by
            intro hu0
            have hv0 : 0 ≤ ρ_d * |v| := mul_nonneg (le_of_lt hρd) (abs_nonneg v)
            rw [hu0, abs_zero, mul_zero] at hSec_lt
            linarith
          rcases lt_or_gt_of_ne hu_ne0 with hu_neg | hu_pos
          · 
            have habs_u : |u| = -u := abs_of_neg hu_neg
            rw [habs_u] at hSec_lt
            have hv1 : ρ_d * (-v) < ρ_n * (-u) := by
              calc ρ_d * (-v) ≤ ρ_d * |v| := mul_le_mul_of_nonneg_left (neg_le_abs v) (le_of_lt hρd)
                _ < ρ_n * (-u) := hSec_lt
            have hv2 : ρ_d * v < ρ_n * (-u) := by
              calc ρ_d * v ≤ ρ_d * |v| := mul_le_mul_of_nonneg_left (le_abs_self v) (le_of_lt hρd)
                _ < ρ_n * (-u) := hSec_lt
            by_cases hSub4 : -vL * u ≤ ρ_d * v
            · 
              have hD4_pos : 0 < ρ_d * (ρ_n - vL) := mul_pos hρd (by linarith)
              have hD4_ne : ρ_n - vL ≠ 0 := ne_of_gt (by linarith)
              refine hRecon (C_mp, aL) (by simp [fanSegs, vboxBdrySegs, C_mp])
                ((ρ_d + u) / ρ_d) ((ρ_d * v + vL * u) / (ρ_d * (ρ_n - vL)))
                ((-ρ_n * u - ρ_d * v) / (ρ_d * (ρ_n - vL)))
                (div_nonneg (by linarith) (le_of_lt hρd))
                (div_nonneg (by linarith) (le_of_lt hD4_pos))
                (div_nonneg (by linarith) (le_of_lt hD4_pos))
                (by field_simp; ring)
                (by rw [hu_mp, hu_aL]; field_simp; ring)
                (by rw [hv_mp]; change _ + _ * vL = v; field_simp; ring)
            · 
              have hSub4_lt : ρ_d * v < -vL * u := lt_of_not_ge hSub4
              have hD5_pos : 0 < ρ_d * (ρ_n + vL) := mul_pos hρd (by linarith)
              have hD5_ne : ρ_n + vL ≠ 0 := ne_of_gt (by linarith)
              refine hRecon (aL, C_mm) (by simp [fanSegs, vboxBdrySegs, C_mm])
                ((ρ_d + u) / ρ_d) ((-ρ_n * u + ρ_d * v) / (ρ_d * (ρ_n + vL)))
                ((-vL * u - ρ_d * v) / (ρ_d * (ρ_n + vL)))
                (div_nonneg (by linarith) (le_of_lt hρd))
                (div_nonneg (by linarith) (le_of_lt hD5_pos))
                (div_nonneg (by linarith) (le_of_lt hD5_pos))
                (by field_simp; ring)
                (by rw [hu_aL, hu_mm]; field_simp; ring)
                (by rw [hv_mm]; change _ * vL + _ = v; field_simp; ring)
          · 
            have habs_u : |u| = u := abs_of_pos hu_pos
            rw [habs_u] at hSec_lt
            have hv1 : ρ_d * (-v) < ρ_n * u := by
              calc ρ_d * (-v) ≤ ρ_d * |v| := mul_le_mul_of_nonneg_left (neg_le_abs v) (le_of_lt hρd)
                _ < ρ_n * u := hSec_lt
            have hv2 : ρ_d * v < ρ_n * u := by
              calc ρ_d * v ≤ ρ_d * |v| := mul_le_mul_of_nonneg_left (le_abs_self v) (le_of_lt hρd)
                _ < ρ_n * u := hSec_lt
            by_cases hSub3 : ρ_d * v ≤ vR * u
            · 
              have hD1_pos : 0 < ρ_d * (ρ_n + vR) := mul_pos hρd (by linarith)
              have hD1_ne : ρ_n + vR ≠ 0 := ne_of_gt (by linarith)
              refine hRecon (C_pm, aR) (by simp [fanSegs, vboxBdrySegs, C_pm])
                ((ρ_d - u) / ρ_d) ((vR * u - ρ_d * v) / (ρ_d * (ρ_n + vR)))
                ((ρ_n * u + ρ_d * v) / (ρ_d * (ρ_n + vR)))
                (div_nonneg (by linarith) (le_of_lt hρd))
                (div_nonneg (by linarith) (le_of_lt hD1_pos))
                (div_nonneg (by linarith) (le_of_lt hD1_pos))
                (by field_simp; ring)
                (by rw [hu_pm, hu_aR]; field_simp; ring)
                (by rw [hv_pm]; change _ + _ * vR = v; field_simp; ring)
            · 
              have hSub3_lt : vR * u < ρ_d * v := lt_of_not_ge hSub3
              have hD2_pos : 0 < ρ_d * (ρ_n - vR) := mul_pos hρd (by linarith)
              have hD2_ne : ρ_n - vR ≠ 0 := ne_of_gt (by linarith)
              refine hRecon (aR, C_pp) (by simp [fanSegs, vboxBdrySegs, C_pp])
                ((ρ_d - u) / ρ_d) ((ρ_n * u - ρ_d * v) / (ρ_d * (ρ_n - vR)))
                ((ρ_d * v - vR * u) / (ρ_d * (ρ_n - vR)))
                (div_nonneg (by linarith) (le_of_lt hρd))
                (div_nonneg (by linarith) (le_of_lt hD2_pos))
                (div_nonneg (by linarith) (le_of_lt hD2_pos))
                (by field_simp; ring)
                (by rw [hu_aR, hu_pp]; field_simp; ring)
                (by rw [hv_pp]; change _ * vR + _ = v; field_simp; ring)

    
    have hAdjFan : ∀ (A B C : ℝ × ℝ),
        0 < det2D (A - c_k) (B - c_k) →
        0 < det2D (B - c_k) (C - c_k) →
        triHull2D (c_k, A, B) ∩ triHull2D (c_k, B, C) ⊆ segment ℝ c_k B := by
      intro A B C hAB hBC p ⟨hp1, hp2⟩
      obtain ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, hp_eq1⟩ := (hMemTriHull c_k A B p).mp hp1
      obtain ⟨α₂, β₂, γ₂, _, _, hγ₂, hsum₂, hp_eq2⟩ := (hMemTriHull c_k B C p).mp hp2
      have hdet1 : det2D (B - c_k) (p - c_k) = -β₁ * det2D (A - c_k) (B - c_k) := by
        have hα₁' : α₁ = 1 - β₁ - γ₁ := by linarith
        rw [hp_eq1, hα₁']
        dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hdet2 : det2D (B - c_k) (p - c_k) = γ₂ * det2D (B - c_k) (C - c_k) := by
        have hα₂' : α₂ = 1 - β₂ - γ₂ := by linarith
        rw [hp_eq2, hα₂']
        dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hnonneg : 0 ≤ γ₂ * det2D (B - c_k) (C - c_k) := mul_nonneg hγ₂ (le_of_lt hBC)
      have hβ₁_zero : β₁ = 0 := by
        rcases eq_or_lt_of_le hβ₁ with h0' | hpos'
        · exact h0'.symm
        · exfalso
          have hpos_prod : 0 < β₁ * det2D (A - c_k) (B - c_k) := mul_pos hpos' hAB
          linarith
      subst hβ₁_zero
      rw [zero_smul, add_zero] at hp_eq1
      exact ⟨α₁, γ₁, hα₁, hγ₁, by linarith, hp_eq1.symm⟩

    have hSepFan : ∀ (a b : ℝ) (A B C D : ℝ × ℝ),
        a * uCoord d_k A + b * vCoord d_k A ≤ 0 →
        a * uCoord d_k B + b * vCoord d_k B ≤ 0 →
        0 < a * uCoord d_k C + b * vCoord d_k C →
        0 < a * uCoord d_k D + b * vCoord d_k D →
        ∀ p ∈ triHull2D (c_k, A, B) ∩ triHull2D (c_k, C, D), p = c_k := by
      intro a b A B C D hLA hLB hLC hLD p ⟨hp1, hp2⟩
      obtain ⟨α₁, β₁, γ₁, _, hβ₁, hγ₁, hsum₁, hp_eq1⟩ := (hMemTriHull c_k A B p).mp hp1
      obtain ⟨α₂, β₂, γ₂, _, hβ₂, hγ₂, hsum₂, hp_eq2⟩ := (hMemTriHull c_k C D p).mp hp2
      have hLp_le : a * uCoord d_k p + b * vCoord d_k p ≤ 0 := by
        rw [hp_eq1, hu_aff3 d_k hsum₁, hv_aff3 d_k hsum₁, hu_ck, hv_ck]
        have hEq : a * (α₁ * 0 + β₁ * uCoord d_k A + γ₁ * uCoord d_k B) +
            b * (α₁ * 0 + β₁ * vCoord d_k A + γ₁ * vCoord d_k B) =
            β₁ * (a * uCoord d_k A + b * vCoord d_k A) +
            γ₁ * (a * uCoord d_k B + b * vCoord d_k B) := by ring
        rw [hEq]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hβ₁ hLA)
          (mul_nonpos_of_nonneg_of_nonpos hγ₁ hLB)
      have hLp_eq2 : a * uCoord d_k p + b * vCoord d_k p =
          β₂ * (a * uCoord d_k C + b * vCoord d_k C) +
          γ₂ * (a * uCoord d_k D + b * vCoord d_k D) := by
        rw [hp_eq2, hu_aff3 d_k hsum₂, hv_aff3 d_k hsum₂, hu_ck, hv_ck]
        ring
      have hC_nn : 0 ≤ γ₂ * (a * uCoord d_k D + b * vCoord d_k D) := mul_nonneg hγ₂ (le_of_lt hLD)
      have hB_nn : 0 ≤ β₂ * (a * uCoord d_k C + b * vCoord d_k C) := mul_nonneg hβ₂ (le_of_lt hLC)
      have hβ₂_zero : β₂ = 0 := by
        rcases eq_or_lt_of_le hβ₂ with h0' | hpos'
        · exact h0'.symm
        · exfalso; have := mul_pos hpos' hLC; linarith
      have hγ₂_zero : γ₂ = 0 := by
        rcases eq_or_lt_of_le hγ₂ with h0' | hpos'
        · exact h0'.symm
        · exfalso; have := mul_pos hpos' hLD; linarith
      have hα₂_one : α₂ = 1 := by linarith
      rw [hp_eq2, hα₂_one, hβ₂_zero, hγ₂_zero]; simp

    have hFanTrisLen : fanTris.length = 6 := by simp [fanTris, fanSegs, vboxBdrySegs]
    have hPairLt : ∀ i j : Fin 6, i.val < j.val →
        let t₁ := fanTris[i.val]'(by rw [hFanTrisLen]; exact i.isLt)
        let t₂ := fanTris[j.val]'(by rw [hFanTrisLen]; exact j.isLt)
        triHull2D t₁ ∩ triHull2D t₂ ⊆
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}) ∩
            triEdges2D t₁ := by
      have hCkMem : ∀ (A B C D : ℝ × ℝ),
          c_k ∈ convexHull ℝ
            (({c_k, A, B} : Set (ℝ × ℝ)) ∩ {c_k, C, D}) ∩ triEdges2D (c_k, A, B) := by
        intro A B C D
        refine ⟨subset_convexHull ℝ _ ⟨by simp, by simp⟩, ?_⟩
        exact Or.inl (Or.inl (left_mem_segment ℝ c_k A))
      have hAdjMem1 : ∀ (A B C : ℝ × ℝ),
          segment ℝ c_k B ⊆ convexHull ℝ
            (({c_k, A, B} : Set (ℝ × ℝ)) ∩ {c_k, B, C}) ∩ triEdges2D (c_k, A, B) := by
        intro A B C p hp
        have hc_mem : c_k ∈ (({c_k, A, B} : Set (ℝ × ℝ)) ∩ {c_k, B, C}) := ⟨by simp, by simp⟩
        have hB_mem : B ∈ (({c_k, A, B} : Set (ℝ × ℝ)) ∩ {c_k, B, C}) := ⟨by simp, by simp⟩
        refine ⟨segment_subset_convexHull hc_mem hB_mem hp, ?_⟩
        exact Or.inr (by rwa [segment_symm ℝ B c_k])
      have hD0_pos : 0 < 2 * ρ_d * ρ_n := mul_pos (mul_pos zero_lt_two hρd) hρn
      have hDR_pos1 : 0 < ρ_d * (ρ_n + vCoord d_k aR) := mul_pos hρd (by linarith)
      have hDR_pos2 : 0 < ρ_d * (ρ_n - vCoord d_k aR) := mul_pos hρd (by linarith)
      have hDL_pos1 : 0 < ρ_d * (ρ_n + vCoord d_k aL) := mul_pos hρd (by linarith)
      have hDL_pos2 : 0 < ρ_d * (ρ_n - vCoord d_k aL) := mul_pos hρd (by linarith)
      intro i j hij
      fin_cases i <;> fin_cases j <;> (try (dsimp at hij; omega))
      · 
        dsimp only [fanTris, fanSegs, vboxBdrySegs, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        exact (hAdjFan C_mm C_pm aR hDet0 hDet1).trans (hAdjMem1 C_mm C_pm aR)
      · 
        dsimp only [fanTris, fanSegs, vboxBdrySegs, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        intro p hp
        have hp_ck : p = c_k := hSepFan ρ_n ρ_d C_mm C_pm aR C_pp
          (by rw [hu_mm, hv_mm]; linarith) (by rw [hu_pm, hv_pm]; linarith)
          (by rw [hu_aR]; linear_combination hDR_pos1) (by rw [hu_pp, hv_pp]; linarith) p hp
        rw [hp_ck]; exact hCkMem _ _ _ _
      · 
        dsimp only [fanTris, fanSegs, vboxBdrySegs, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        intro p hp
        have hp_ck : p = c_k := hSepFan 0 1 C_mm C_pm C_pp C_mp
          (by rw [hv_mm]; linarith) (by rw [hv_pm]; linarith)
          (by rw [hv_pp]; linarith) (by rw [hv_mp]; linarith) p hp
        rw [hp_ck]; exact hCkMem _ _ _ _
      · 
        dsimp only [fanTris, fanSegs, vboxBdrySegs, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        intro p hp
        have hp_ck : p = c_k := hSepFan (-ρ_n) ρ_d C_mm C_pm C_mp aL
          (by rw [hu_mm, hv_mm]; linarith) (by rw [hu_pm, hv_pm]; linarith)
          (by rw [hu_mp, hv_mp]; linarith) (by rw [hu_aL]; linear_combination hDL_pos1) p hp
        rw [hp_ck]; exact hCkMem _ _ _ _
      · 
        dsimp only [fanTris, fanSegs, vboxBdrySegs, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        intro p hp
        have hp_seg : p ∈ segment ℝ c_k C_mm :=
          hAdjFan aL C_mm C_pm hDet5 hDet0 ⟨hp.2, hp.1⟩
        have hc_mem : c_k ∈ (({c_k, vboxPtDN c_k d_k (-ρ_d) (-ρ_n), vboxPtDN c_k d_k ρ_d (-ρ_n)} : Set (ℝ × ℝ)) ∩
            {c_k, aL, vboxPtDN c_k d_k (-ρ_d) (-ρ_n)}) := ⟨by simp, by simp⟩
        have hM_mem : C_mm ∈ (({c_k, vboxPtDN c_k d_k (-ρ_d) (-ρ_n), vboxPtDN c_k d_k ρ_d (-ρ_n)} : Set (ℝ × ℝ)) ∩
            {c_k, aL, vboxPtDN c_k d_k (-ρ_d) (-ρ_n)}) := ⟨by simp [C_mm], by simp [C_mm]⟩
        exact ⟨segment_subset_convexHull hc_mem hM_mem hp_seg,
          Or.inl (Or.inl hp_seg)⟩
      · 
        dsimp only [fanTris, fanSegs, vboxBdrySegs, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        exact (hAdjFan C_pm aR C_pp hDet1 hDet2).trans (hAdjMem1 C_pm aR C_pp)
      · 
        dsimp only [fanTris, fanSegs, vboxBdrySegs, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        intro p hp
        have hp_ck : p = c_k := hSepFan ρ_n (-ρ_d) C_pp C_mp C_pm aR
          (by rw [hu_pp, hv_pp]; linarith) (by rw [hu_mp, hv_mp]; linarith)
          (by rw [hu_pm, hv_pm]; linarith) (by rw [hu_aR]; linear_combination hDR_pos2) p ⟨hp.2, hp.1⟩
        rw [hp_ck]; exact hCkMem _ _ _ _
      · 
        dsimp only [fanTris, fanSegs, vboxBdrySegs, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        intro p hp
        have hp_ck : p = c_k := hSepFan 1 0 C_mp aL C_pm aR
          (by rw [hu_mp]; linarith) (by rw [hu_aL]; linarith)
          (by rw [hu_pm]; linarith) (by rw [hu_aR]; linarith) p ⟨hp.2, hp.1⟩
        rw [hp_ck]; exact hCkMem _ _ _ _
      · 
        dsimp only [fanTris, fanSegs, vboxBdrySegs, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        intro p hp
        have hp_ck : p = c_k := hSepFan 1 0 aL C_mm C_pm aR
          (by rw [hu_aL]; linarith) (by rw [hu_mm]; linarith)
          (by rw [hu_pm]; linarith) (by rw [hu_aR]; linarith) p ⟨hp.2, hp.1⟩
        rw [hp_ck]; exact hCkMem _ _ _ _
      · 
        dsimp only [fanTris, fanSegs, vboxBdrySegs, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        exact (hAdjFan aR C_pp C_mp hDet2 hDet3).trans (hAdjMem1 aR C_pp C_mp)
      · 
        dsimp only [fanTris, fanSegs, vboxBdrySegs, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        intro p hp
        have hp_ck : p = c_k := hSepFan 1 0 C_mp aL aR C_pp
          (by rw [hu_mp]; linarith) (by rw [hu_aL]; linarith)
          (by rw [hu_aR]; linarith) (by rw [hu_pp]; linarith) p ⟨hp.2, hp.1⟩
        rw [hp_ck]; exact hCkMem _ _ _ _
      · 
        dsimp only [fanTris, fanSegs, vboxBdrySegs, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        intro p hp
        have hp_ck : p = c_k := hSepFan 1 0 aL C_mm aR C_pp
          (by rw [hu_aL]; linarith) (by rw [hu_mm]; linarith)
          (by rw [hu_aR]; linarith) (by rw [hu_pp]; linarith) p ⟨hp.2, hp.1⟩
        rw [hp_ck]; exact hCkMem _ _ _ _
      · 
        dsimp only [fanTris, fanSegs, vboxBdrySegs, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        exact (hAdjFan C_pp C_mp aL hDet3 hDet4).trans (hAdjMem1 C_pp C_mp aL)
      · 
        dsimp only [fanTris, fanSegs, vboxBdrySegs, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        intro p hp
        have hp_ck : p = c_k := hSepFan (-ρ_n) (-ρ_d) C_pp C_mp aL C_mm
          (by rw [hu_pp, hv_pp]; linarith) (by rw [hu_mp, hv_mp]; linarith)
          (by rw [hu_aL]; linear_combination hDL_pos2) (by rw [hu_mm, hv_mm]; linarith) p hp
        rw [hp_ck]; exact hCkMem _ _ _ _
      · 
        dsimp only [fanTris, fanSegs, vboxBdrySegs, List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        exact (hAdjFan C_mp aL C_mm hDet4 hDet5).trans (hAdjMem1 C_mp aL C_mm)

    have hFan_pw : List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) fanTris := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [Set.disjoint_left]
      intro p hp1 hp2
      have hi6 : i < 6 := by rw [← hFanTrisLen]; exact hi
      have hj6 : j < 6 := by rw [← hFanTrisLen]; exact hj
      have hp_ed := (hPairLt ⟨i, hi6⟩ ⟨j, hj6⟩ hij ⟨hp1.1, hp2.1⟩).2
      exact hp1.2 hp_ed

    have hFan_conf : ∀ t₁ ∈ fanTris, ∀ t₂ ∈ fanTris,
        triHull2D t₁ ∩ triHull2D t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set (ℝ × ℝ)) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
      intro t₁ ht₁ t₂ ht₂
      apply Set.Subset.antisymm
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht₁
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht₂
        have hi6 : i < 6 := by rw [← hFanTrisLen]; exact hi
        have hj6 : j < 6 := by rw [← hFanTrisLen]; exact hj
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact fun p hp => (hPairLt ⟨i, hi6⟩ ⟨j, hj6⟩ hij hp).1
        · simp [triHull2D]
        · intro p hp
          have hp' := (hPairLt ⟨j, hj6⟩ ⟨i, hi6⟩ hji ⟨hp.2, hp.1⟩).1
          rwa [Set.inter_comm] at hp'
      · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)

    exact ⟨hB_nodup, hB_in_Bk, hFan_det, hFan_pw, hFan_cov, hFan_bdry, hFan_conf⟩

  
  
  
  have hGetEq : ∀ (L : List (ℝ × ℝ)) {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb h; subst h; rfl

  have hPillar2A : ∀ (M : List (ℝ × ℝ)), IsSimplePoly2D M →
      M.Nodup ∧
      (∀ i j : Fin M.length,
        M[i.val]'i.isLt ∈
          segment ℝ (M[j.val]'j.isLt)
            (M[(j.val + 1) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) →
          i.val = j.val ∨ i.val = (j.val + 1) % M.length) ∧
      (IsSimplePoly2D M.reverse ∧
        polyEdgeSet2D M.reverse = polyEdgeSet2D M ∧
        polyChainSet2D M.reverse = polyChainSet2D M ∧
        ∀ x : ℝ × ℝ, wRay M.reverse x = -wRay M x) ∧
      ∃ (R : List (ℝ × ℝ)) (k_max : ℕ),
        IsSimplePoly2D R ∧
        R.Nodup ∧
        R.length = M.length ∧
        (∀ v : ℝ × ℝ, v ∈ R ↔ v ∈ M) ∧
        polyEdgeSet2D R = polyEdgeSet2D M ∧
        (∀ x : ℝ × ℝ, wRay R x = wRay M x) ∧
        (∀ m : Fin M.length, ∃ r : Fin R.length,
          segment ℝ (M[m.val]'m.isLt)
              (M[(m.val + 1) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) =
            segment ℝ (R[r.val]'r.isLt)
              (R[(r.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) ∧
        (∀ r : Fin R.length, ∃ m : Fin M.length,
          R[r.val]'r.isLt = M[m.val]'m.isLt ∧
          R[(r.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
            M[(m.val + 1) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) ∧
        1 ≤ k_max ∧
        k_max < R.length ∧
        ∀ (hr0 : 0 < R.length) (hrk : k_max < R.length),
          (R[0]'hr0).1 < (R[k_max]'hrk).1 ∧
          ∀ v ∈ R, (R[0]'hr0).1 ≤ v.1 ∧ v.1 ≤ (R[k_max]'hrk).1 := by
    have hSkew := hWind.1
    clear hWind hPoly2D R₀ c_k d_k ρ_d ρ_n β hR₀ hd_unit hρd hρn hBk_sub hβ_len hSimple
      hβ_props h0 hL uCoord vCoord hu_vbox hv_vbox hvbox_uv huv_inj hu_ck hv_ck
      hu_aff2 hv_aff2 hu_aff3 hv_aff3 hdet_uv hdet_ck hRotRect_conv hOpenRotRect_conv
      hMemTriHull n_k B_k B_k_open aR aL C_mm C_pm C_pp C_mp B_verts fanSegs fanTris
      haR_u haR_v haL_u haL_v hChain_props hPillar1
    intro M hM
    let n : ℕ := M.length
    have hn3 : 3 ≤ n := hM.1
    have hn_pos : 0 < n := by omega
    
    have hModSucc2 : ∀ r : ℕ, ((r + 1) % n + 1) % n = (r + 2) % n :=
      fun r => Nat.mod_add_mod _ _ _
    have hPhiLt : ∀ r < n, n - 1 - (r + 1) % n < n := fun r _ => by omega
    have hPhiNext : ∀ r < n, (n - 1 - (r + 1) % n + 1) % n = n - 1 - r := by
      intro r hr
      by_cases hr1 : r + 1 < n
      · have h1 : (r + 1) % n = r + 1 := Nat.mod_eq_of_lt hr1
        have h2 : n - 1 - (r + 1) + 1 = n - 1 - r := by omega
        have h3 : n - 1 - r < n := by omega
        rw [h1, h2, Nat.mod_eq_of_lt h3]
      · have hr_eq : r = n - 1 := by omega
        subst hr_eq
        have h1 : (n - 1 + 1) % n = 0 := by rw [show n - 1 + 1 = n by omega, Nat.mod_self]
        rw [h1, show n - 1 - 0 + 1 = n by omega, Nat.mod_self]
        omega
    have hPhiInv : ∀ r < n, n - 1 - ((n - 1 - (r + 1) % n) + 1) % n = r := by
      intro r hr
      rw [hPhiNext r hr]; omega
    have hRotNext : ∀ u < n, ∀ r < n, ((r + u) % n + 1) % n = ((r + 1) % n + u) % n := by
      intro u _ r _
      calc ((r + u) % n + 1) % n = (r + u + 1) % n := Nat.mod_add_mod _ _ _
        _ = ((r + 1) + u) % n := by rw [Nat.add_right_comm]
        _ = ((r + 1) % n + u) % n := (Nat.mod_add_mod _ _ _).symm
    have hRotInvL : ∀ u < n, ∀ r < n, (((r + u) % n) + (n - u)) % n = r := by
      intro u hu r hr
      rw [Nat.mod_add_mod, show r + u + (n - u) = r + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    have hRotInvR : ∀ u < n, ∀ m < n, ((m + (n - u)) % n + u) % n = m := by
      intro u hu m hm
      rw [Nat.mod_add_mod, show m + (n - u) + u = m + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hm]

    
    have hM_nodup : M.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      apply Fin.ext
      dsimp only at hij ⊢
      by_contra hne
      by_cases h1 : (i + 1) % n = j
      · exact hM.2.1 ⟨i, hi⟩ (hij.trans (hGetEq M hj _ h1.symm))
      · by_cases h2 : (j + 1) % n = i
        · exact hM.2.1 ⟨j, hj⟩ (hij.symm.trans (hGetEq M hi _ h2.symm))
        · have hdisj := hM.2.2.2 ⟨i, hi⟩ ⟨j, hj⟩ hne h1 h2
          rw [Set.disjoint_left] at hdisj
          exact hdisj (left_mem_segment ℝ _ _) (hij ▸ left_mem_segment ℝ _ _)

    have hVertFaith : ∀ i j : Fin M.length,
        M[i.val]'i.isLt ∈
          segment ℝ (M[j.val]'j.isLt)
            (M[(j.val + 1) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) →
          i.val = j.val ∨ i.val = (j.val + 1) % M.length := by
      intro i j hmem
      by_contra hnot
      rcases not_or.mp hnot with ⟨hne1, hne2⟩
      by_cases h3 : (i.val + 1) % n = j.val
      · have heq_a := hGetEq M j.isLt (Nat.mod_lt (i.val + 1) hn_pos) h3.symm
        have heq_b := hGetEq M (Nat.mod_lt (j.val + 1) hn_pos) (Nat.mod_lt (i.val + 2) hn_pos)
          (by rw [← h3]; exact hModSucc2 i.val)
        have hseg_eq :
            segment ℝ (M[j.val]'j.isLt) (M[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos)) =
              segment ℝ (M[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos))
                (M[(i.val + 2) % n]'(Nat.mod_lt _ hn_pos)) := by
          rw [heq_a, heq_b]
        rw [hseg_eq] at hmem
        have hinter : M[i.val]'i.isLt ∈
            segment ℝ (M[i.val]'i.isLt) (M[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos)) ∩
              segment ℝ (M[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos))
                (M[(i.val + 2) % n]'(Nat.mod_lt _ hn_pos)) :=
          ⟨left_mem_segment ℝ _ _, hmem⟩
        have heq : M[i.val]'i.isLt = M[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos) :=
          hM.2.2.1 i hinter
        exact hM.2.1 i heq
      · have hdisj := hM.2.2.2 i j hne1 h3 (Ne.symm hne2)
        rw [Set.disjoint_left] at hdisj
        exact hdisj (left_mem_segment ℝ _ _) hmem

    
    have hr_len : M.reverse.length = n := List.length_reverse
    let φ : Fin n ≃ Fin n := {
      toFun := fun r => ⟨n - 1 - (r.val + 1) % n, hPhiLt r.val r.isLt⟩
      invFun := fun r => ⟨n - 1 - (r.val + 1) % n, hPhiLt r.val r.isLt⟩
      left_inv := fun r => Fin.ext (hPhiInv r.val r.isLt)
      right_inv := fun r => Fin.ext (hPhiInv r.val r.isLt)
    }
    have hRevV0 : ∀ r : Fin M.reverse.length,
        M.reverse[r.val]'r.isLt =
          M[((φ ⟨r.val, hr_len ▸ r.isLt⟩).val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
      rintro ⟨rv, hrv⟩
      rw [List.getElem_reverse]
      exact hGetEq M _ _ (hPhiNext rv (hr_len ▸ hrv)).symm
    have hRevV1 : ∀ r : Fin M.reverse.length,
        M.reverse[(r.val + 1) % M.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
          M[(φ ⟨r.val, hr_len ▸ r.isLt⟩).val]'(φ ⟨r.val, hr_len ▸ r.isLt⟩).isLt := by
      rintro ⟨rv, hrv⟩
      rw [List.getElem_reverse]
      exact hGetEq M _ _
        (by change M.length - 1 - (rv + 1) % M.reverse.length = n - 1 - (rv + 1) % n; rw [hr_len])
    have hRevSeg : ∀ r : Fin M.reverse.length,
        let r₀ : Fin n := ⟨r.val, hr_len ▸ r.isLt⟩
        segment ℝ (M.reverse[r.val]'r.isLt)
            (M.reverse[(r.val + 1) % M.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) =
          segment ℝ (M[(φ r₀).val]'(φ r₀).isLt)
            (M[((φ r₀).val + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
      intro r
      rw [hRevV0 r, hRevV1 r, segment_symm ℝ]

    have hRevSimple : IsSimplePoly2D M.reverse := by
      refine ⟨by rw [hr_len]; exact hn3, ?_, ?_, ?_⟩
      · intro r
        rw [hRevV0 r, hRevV1 r]
        exact Ne.symm (hM.2.1 (φ ⟨r.val, hr_len ▸ r.isLt⟩))
      · rintro ⟨rv, hrv⟩
        let r : Fin M.reverse.length := ⟨rv, hrv⟩
        let r₀ : Fin n := ⟨rv, hr_len ▸ hrv⟩
        let r₁_rev : Fin M.reverse.length :=
          ⟨(rv + 1) % M.reverse.length, Nat.mod_lt _ (Nat.zero_lt_of_lt hrv)⟩
        let r₁ : Fin n := ⟨(rv + 1) % n, Nat.mod_lt _ hn_pos⟩
        have hseg2 :
            segment ℝ (M.reverse[(rv + 1) % M.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrv)))
                (M.reverse[(rv + 2) % M.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrv))) =
              segment ℝ (M[(φ r₁).val]'(φ r₁).isLt)
                (M[((φ r₁).val + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
          have h2 : ((rv + 1) % M.reverse.length + 1) % M.reverse.length =
              (rv + 2) % M.reverse.length := Nat.mod_add_mod (rv + 1) M.reverse.length 1
          have hr₁_eq : φ ⟨r₁_rev.val, hr_len ▸ r₁_rev.isLt⟩ = φ r₁ := by
            apply Fin.ext
            change n - 1 - ((rv + 1) % M.reverse.length + 1) % n = n - 1 - ((rv + 1) % n + 1) % n
            rw [hr_len]
          have hs := hRevSeg r₁_rev
          dsimp only [r₁_rev] at hs
          rw [hGetEq M.reverse _ _ h2.symm]
          exact hs.trans (by rw [hr₁_eq])
        change segment ℝ (M.reverse[r.val]'r.isLt)
            (M.reverse[(r.val + 1) % M.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) ∩
          segment ℝ (M.reverse[(rv + 1) % M.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrv)))
            (M.reverse[(rv + 2) % M.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrv))) ⊆
          {M.reverse[(r.val + 1) % M.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))}
        rw [hRevSeg r, hseg2, hRevV1 r]
        have hφ_link : ((φ r₁).val + 1) % n = (φ r₀).val := by
          change (n - 1 - ((rv + 1) % n + 1) % n + 1) % n = n - 1 - (rv + 1) % n
          exact hPhiNext ((rv + 1) % n) (Nat.mod_lt _ hn_pos)
        have hφ_link2 : (((φ r₀).val) + 1) % n = ((φ r₁).val + 2) % n := by
          rw [← hφ_link]; exact hModSucc2 (φ r₁).val
        intro z ⟨hz1, hz2⟩
        have heq_a := hGetEq M (φ r₀).isLt (Nat.mod_lt ((φ r₁).val + 1) hn_pos) hφ_link.symm
        have heq_b := hGetEq M (Nat.mod_lt ((φ r₀).val + 1) hn_pos) (Nat.mod_lt ((φ r₁).val + 2) hn_pos) hφ_link2
        have hz1' : z ∈ segment ℝ (M[((φ r₁).val + 1) % n]'(Nat.mod_lt _ hn_pos))
            (M[((φ r₁).val + 2) % n]'(Nat.mod_lt _ hn_pos)) := by
          rwa [heq_a, heq_b] at hz1
        have hz_mem := hM.2.2.1 (φ r₁) ⟨hz2, hz1'⟩
        simp only [Set.mem_singleton_iff] at hz_mem ⊢
        exact hz_mem.trans (hGetEq M _ _ hφ_link)
      · rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hne hij1 hji1
        dsimp only at hne hij1 hji1
        let i : Fin M.reverse.length := ⟨iv, hiv⟩
        let j : Fin M.reverse.length := ⟨jv, hjv⟩
        let i₀ : Fin n := ⟨iv, hr_len ▸ hiv⟩
        let j₀ : Fin n := ⟨jv, hr_len ▸ hjv⟩
        change Disjoint
          (segment ℝ (M.reverse[i.val]'i.isLt)
            (M.reverse[(i.val + 1) % M.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
          (segment ℝ (M.reverse[j.val]'j.isLt)
            (M.reverse[(j.val + 1) % M.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))
        rw [hRevSeg i, hRevSeg j]
        apply hM.2.2.2 (φ i₀) (φ j₀)
        · intro heq
          have : i₀ = j₀ := φ.injective (Fin.ext heq)
          exact hne (congrArg Fin.val this)
        · intro heq
          have h1 := hPhiNext i₀.val i₀.isLt
          change ((φ i₀).val + 1) % n = n - 1 - iv at h1
          rw [h1] at heq
          change n - 1 - iv = n - 1 - (jv + 1) % n at heq
          have hmod_lt : (jv + 1) % n < n := Nat.mod_lt _ hn_pos
          have hi_lt : iv < n := i₀.isLt
          have hj_mod : (jv + 1) % M.reverse.length = iv := by
            rw [hr_len]; omega
          exact hji1 hj_mod
        · intro heq
          have h1 := hPhiNext j₀.val j₀.isLt
          change ((φ j₀).val + 1) % n = n - 1 - jv at h1
          rw [h1] at heq
          change n - 1 - jv = n - 1 - (iv + 1) % n at heq
          have hmod_lt : (iv + 1) % n < n := Nat.mod_lt _ hn_pos
          have hj_lt : jv < n := j₀.isLt
          have hi_mod : (iv + 1) % M.reverse.length = jv := by
            rw [hr_len]; omega
          exact hij1 hi_mod

    have hRevEdges : polyEdgeSet2D M.reverse = polyEdgeSet2D M := by
      ext z
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨r, hz⟩
        rw [hRevSeg r] at hz
        exact ⟨φ ⟨r.val, hr_len ▸ r.isLt⟩, hz⟩
      · rintro ⟨m, hz⟩
        let r : Fin M.reverse.length := ⟨(φ m).val, hr_len.symm ▸ (φ m).isLt⟩
        refine ⟨r, ?_⟩
        rw [hRevSeg r]
        have hφ_inv : φ ⟨r.val, hr_len ▸ r.isLt⟩ = m := φ.left_inv m
        simpa only [hφ_inv] using hz

    have hRevChain : polyChainSet2D M.reverse = polyChainSet2D M := by
      ext z
      simp only [polyChainSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hz⟩
        have hi_lt : i.val < n - 1 := by simpa only [hr_len] using i.isLt
        let j : Fin (M.length - 1) := ⟨n - 2 - i.val, by omega⟩
        refine ⟨j, ?_⟩
        rw [List.getElem_reverse, List.getElem_reverse] at hz
        have h1 : M.length - 1 - i.val = j.val + 1 := by dsimp only [j, n]; omega
        have h2 : M.length - 1 - (i.val + 1) = j.val := by dsimp only [j, n]; omega
        have eg1 := hGetEq M (by omega) (Nat.add_lt_of_lt_sub j.isLt) h1
        have eg2 := hGetEq M (by omega)
          (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)) h2
        rw [eg1, eg2, segment_symm ℝ] at hz
        exact hz
      · rintro ⟨j, hz⟩
        have hj_lt : j.val < n - 1 := j.isLt
        let i : Fin (M.reverse.length - 1) := ⟨n - 2 - j.val, by rw [hr_len]; omega⟩
        refine ⟨i, ?_⟩
        rw [List.getElem_reverse, List.getElem_reverse]
        have h1 : M.length - 1 - i.val = j.val + 1 := by dsimp only [i, n]; omega
        have h2 : M.length - 1 - (i.val + 1) = j.val := by dsimp only [i, n]; omega
        have eg1 := hGetEq M (by omega) (Nat.add_lt_of_lt_sub j.isLt) h1
        have eg2 := hGetEq M (by omega)
          (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)) h2
        rw [eg1, eg2, segment_symm ℝ]
        exact hz

    have hRevWind : ∀ x : ℝ × ℝ, wRay M.reverse x = -wRay M x := by
      intro x
      dsimp only [wRay]
      rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
      rw [← Equiv.sum_comp (finCongr hr_len.symm)]
      conv_rhs => rw [← Equiv.sum_comp φ, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r₀ _ => ?_
      let r : Fin M.reverse.length := finCongr hr_len.symm r₀
      have h0_eq : M.reverse[r.val]'r.isLt = M[((φ r₀).val + 1) % n]'(Nat.mod_lt _ hn_pos) :=
        hRevV0 r
      have h1_eq : M.reverse[(r.val + 1) % M.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
          M[(φ r₀).val]'(φ r₀).isLt := hRevV1 r
      change edgeCrossInt (M.reverse[r.val]'r.isLt)
          (M.reverse[(r.val + 1) % M.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) x =
        -edgeCrossInt (M[(φ r₀).val]'(φ r₀).isLt)
          (M[((φ r₀).val + 1) % n]'(Nat.mod_lt _ hn_pos)) x
      rw [h0_eq, h1_eq]
      exact hSkew _ _ x

    
    have hRotProps : ∀ (u : ℕ) (hu : u < n),
        let R := rotList2D M u
        IsSimplePoly2D R ∧
        R.Nodup ∧
        R.length = n ∧
        (∀ v : ℝ × ℝ, v ∈ R ↔ v ∈ M) ∧
        polyEdgeSet2D R = polyEdgeSet2D M ∧
        (∀ x : ℝ × ℝ, wRay R x = wRay M x) ∧
        (∀ hr0 : 0 < R.length, R[0]'hr0 = M[u]'hu) ∧
        (∀ m : Fin M.length, ∃ r : Fin R.length,
          segment ℝ (M[m.val]'m.isLt)
              (M[(m.val + 1) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) =
            segment ℝ (R[r.val]'r.isLt)
              (R[(r.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) ∧
        (∀ r : Fin R.length, ∃ m : Fin M.length,
          R[r.val]'r.isLt = M[m.val]'m.isLt ∧
          R[(r.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
            M[(m.val + 1) % M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) := by
      intro u hu
      have hRot_len : (M.drop u ++ M.take u).length = n := by
        rw [List.length_append, List.length_drop, List.length_take]
        omega
      have hRot_get : ∀ r : ℕ, (hr : r < (M.drop u ++ M.take u).length) →
          (M.drop u ++ M.take u)[r]'hr = M[(r + u) % n]'(Nat.mod_lt _ hn_pos) := by
        intro r hr
        by_cases hlt : r < (M.drop u).length
        · rw [List.getElem_append_left hlt, List.getElem_drop]
          have hlt' : r + u < n := by simp only [List.length_drop] at hlt; omega
          exact hGetEq M _ _ (by rw [Nat.add_comm u r]; exact (Nat.mod_eq_of_lt hlt').symm)
        · have hge : (M.drop u).length ≤ r := Nat.le_of_not_lt hlt
          rw [List.getElem_append_right hge, List.getElem_take]
          have hr_n : r < n := by rw [← hRot_len]; exact hr
          have hdrop : (M.drop u).length = n - u := List.length_drop
          have h1 : r + u = (r - (n - u)) + n := by omega
          have h2 : r - (n - u) < n := by omega
          have hmod : (r + u) % n = r - (n - u) := by
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
          exact hGetEq M _ _ (by simp only [List.length_drop]; exact hmod.symm)
      let R := rotList2D M u
      have hR_len : R.length = n := hRot_len
      have hR_perm : R.Perm M := by
        change (M.drop u ++ M.take u).Perm M
        conv_rhs => rw [← List.take_append_drop u M]
        exact List.perm_append_comm
      have hR_get : ∀ r : ℕ, (hr : r < R.length) →
          R[r]'hr = M[(r + u) % n]'(Nat.mod_lt _ hn_pos) := hRot_get
      let ψ : Fin n ≃ Fin n := {
        toFun := fun r => ⟨(r.val + u) % n, Nat.mod_lt _ hn_pos⟩
        invFun := fun m => ⟨(m.val + (n - u)) % n, Nat.mod_lt _ hn_pos⟩
        left_inv := fun r => Fin.ext (hRotInvL u hu r.val r.isLt)
        right_inv := fun m => Fin.ext (hRotInvR u hu m.val m.isLt)
      }
      have hR_edge : ∀ r : Fin R.length,
          let r₀ : Fin n := ⟨r.val, hR_len ▸ r.isLt⟩
          R[r.val]'r.isLt = M[(ψ r₀).val]'(ψ r₀).isLt ∧
          R[(r.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
            M[((ψ r₀).val + 1) % n]'(Nat.mod_lt _ hn_pos) := by
        rintro ⟨rv, hrv⟩
        let r₀ : Fin n := ⟨rv, hR_len ▸ hrv⟩
        refine ⟨hR_get rv hrv, ?_⟩
        rw [hR_get ((rv + 1) % R.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hrv))]
        apply hGetEq M
        change ((rv + 1) % R.length + u) % n = ((rv + u) % n + 1) % n
        rw [hR_len]
        exact (hRotNext u hu rv r₀.isLt).symm
      have hR_simp : IsSimplePoly2D R := by
        refine ⟨by rw [hR_len]; exact hn3, ?_, ?_, ?_⟩
        · intro r
          rw [(hR_edge r).1, (hR_edge r).2]
          exact hM.2.1 (ψ ⟨r.val, hR_len ▸ r.isLt⟩)
        · rintro ⟨rv, hrv⟩
          let r : Fin R.length := ⟨rv, hrv⟩
          let r₀ : Fin n := ⟨rv, hR_len ▸ hrv⟩
          let r₁ : Fin R.length :=
            ⟨(rv + 1) % R.length, Nat.mod_lt _ (Nat.zero_lt_of_lt hrv)⟩
          have hr₁_eq : R[(rv + 2) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrv)) =
              R[(r₁.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₁.isLt)) :=
            hGetEq R _ _ (Nat.mod_add_mod (rv + 1) R.length 1).symm
          have hψ_r₁ : (ψ ⟨r₁.val, hR_len ▸ r₁.isLt⟩).val = ((ψ r₀).val + 1) % n := by
            change ((rv + 1) % R.length + u) % n = ((rv + u) % n + 1) % n
            rw [hR_len]; exact (hRotNext u hu rv r₀.isLt).symm
          have hψ_r₂ : ((ψ ⟨r₁.val, hR_len ▸ r₁.isLt⟩).val + 1) % n = ((ψ r₀).val + 2) % n := by
            rw [hψ_r₁]; exact hModSucc2 (ψ r₀).val
          have eg2 := hGetEq M (Nat.mod_lt ((ψ ⟨r₁.val, hR_len ▸ r₁.isLt⟩).val + 1) hn_pos)
            (Nat.mod_lt ((ψ r₀).val + 2) hn_pos) hψ_r₂
          change segment ℝ (R[r.val]'r.isLt)
              (R[(r.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) ∩
            segment ℝ (R[r₁.val]'r₁.isLt)
              (R[(rv + 2) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrv))) ⊆
            {R[(r.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))}
          rw [hr₁_eq, (hR_edge r).1, (hR_edge r).2, (hR_edge r₁).2, eg2]
          exact hM.2.2.1 (ψ r₀)
        · rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hne hij1 hji1
          dsimp only at hne hij1 hji1
          let i : Fin R.length := ⟨iv, hiv⟩
          let j : Fin R.length := ⟨jv, hjv⟩
          let i₀ : Fin n := ⟨iv, hR_len ▸ hiv⟩
          let j₀ : Fin n := ⟨jv, hR_len ▸ hjv⟩
          change Disjoint
            (segment ℝ (R[i.val]'i.isLt)
              (R[(i.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
            (segment ℝ (R[j.val]'j.isLt)
              (R[(j.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))
          rw [(hR_edge i).1, (hR_edge i).2, (hR_edge j).1, (hR_edge j).2]
          apply hM.2.2.2 (ψ i₀) (ψ j₀)
          · intro heq
            have : i₀ = j₀ := ψ.injective (Fin.ext heq)
            exact hne (congrArg Fin.val this)
          · intro heq
            have h1 : ((ψ i₀).val + 1) % n = (ψ ⟨(iv + 1) % n, Nat.mod_lt _ hn_pos⟩).val :=
              hRotNext u hu iv i₀.isLt
            rw [h1] at heq
            have : ⟨(iv + 1) % n, Nat.mod_lt _ hn_pos⟩ = j₀ := ψ.injective (Fin.ext heq)
            have hmod : (iv + 1) % R.length = jv := by
              rw [hR_len]; exact congrArg Fin.val this
            exact hij1 hmod
          · intro heq
            have h1 : ((ψ j₀).val + 1) % n = (ψ ⟨(jv + 1) % n, Nat.mod_lt _ hn_pos⟩).val :=
              hRotNext u hu jv j₀.isLt
            rw [h1] at heq
            have : ⟨(jv + 1) % n, Nat.mod_lt _ hn_pos⟩ = i₀ := ψ.injective (Fin.ext heq)
            have hmod : (jv + 1) % R.length = iv := by
              rw [hR_len]; exact congrArg Fin.val this
            exact hji1 hmod
      have hR_edges : polyEdgeSet2D R = polyEdgeSet2D M := by
        ext z
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        constructor
        · rintro ⟨r, hz⟩
          rw [(hR_edge r).1, (hR_edge r).2] at hz
          exact ⟨ψ ⟨r.val, hR_len ▸ r.isLt⟩, hz⟩
        · rintro ⟨m, hz⟩
          let r : Fin R.length := ⟨(ψ.symm m).val, hR_len.symm ▸ (ψ.symm m).isLt⟩
          refine ⟨r, ?_⟩
          rw [(hR_edge r).1, (hR_edge r).2]
          have hinv : ψ ⟨r.val, hR_len ▸ r.isLt⟩ = m := ψ.right_inv m
          simpa only [hinv] using hz
      have hR_wind : ∀ x : ℝ × ℝ, wRay R x = wRay M x := by
        intro x
        dsimp only [wRay]
        rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
        rw [← Equiv.sum_comp (finCongr hR_len.symm)]
        conv_rhs => rw [← Equiv.sum_comp ψ]
        refine Finset.sum_congr rfl fun r₀ _ => ?_
        let r : Fin R.length := finCongr hR_len.symm r₀
        change edgeCrossInt (R[r.val]'r.isLt)
            (R[(r.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) x =
          edgeCrossInt (M[(ψ r₀).val]'(ψ r₀).isLt)
            (M[((ψ r₀).val + 1) % n]'(Nat.mod_lt _ hn_pos)) x
        rw [(hR_edge r).1, (hR_edge r).2]
        rfl
      refine ⟨hR_simp, hR_perm.nodup_iff.mpr hM_nodup, hR_len, fun v => hR_perm.mem_iff,
        hR_edges, hR_wind, ?_, ?_, ?_⟩
      · intro hr0
        rw [hR_get 0 hr0]
        exact hGetEq M _ _ (by rw [Nat.zero_add, Nat.mod_eq_of_lt hu])
      · intro m
        let r : Fin R.length := ⟨(ψ.symm m).val, hR_len.symm ▸ (ψ.symm m).isLt⟩
        refine ⟨r, ?_⟩
        rw [(hR_edge r).1, (hR_edge r).2]
        have hinv : ψ ⟨r.val, hR_len ▸ r.isLt⟩ = m := ψ.right_inv m
        simp only [hinv]
        rfl
      · intro r
        exact ⟨ψ ⟨r.val, hR_len ▸ r.isLt⟩, (hR_edge r).1, (hR_edge r).2⟩

    
    have hUniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_min⟩ :=
      Finset.exists_min_image Finset.univ (fun i : Fin n => (M[i.val]'i.isLt).1) hUniv_ne
    let S_tie : Finset (Fin n) :=
      Finset.univ.filter (fun i : Fin n => (M[i.val]'i.isLt).1 = (M[i₀.val]'i₀.isLt).1)
    have hStie_ne : S_tie.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨i_min, hi_min_mem, hi_min_y⟩ :=
      Finset.exists_min_image S_tie (fun i : Fin n => (M[i.val]'i.isLt).2) hStie_ne
    have hi_min_x : (M[i_min.val]'i_min.isLt).1 = (M[i₀.val]'i₀.isLt).1 :=
      (Finset.mem_filter.mp hi_min_mem).2
    let R := rotList2D M i_min.val
    obtain ⟨hR_simp, hR_nodup, hR_len, hR_mem, hR_edges, hR_wind, hR0_eq, hR_fwd, hR_bwd⟩ :=
      hRotProps i_min.val i_min.isLt
    have hr0_pos : 0 < R.length := by rw [hR_len]; exact hn_pos
    have hRuniv_ne : (Finset.univ : Finset (Fin R.length)).Nonempty :=
      ⟨⟨0, hr0_pos⟩, Finset.mem_univ _⟩
    obtain ⟨k_max_fin, _, hk_max_prop⟩ :=
      Finset.exists_max_image Finset.univ (fun k : Fin R.length => (R[k.val]'k.isLt).1) hRuniv_ne
    let k_max : ℕ := k_max_fin.val
    have hk_lt : k_max < R.length := k_max_fin.isLt
    have hR0_min_all : ∀ v ∈ R, (R[0]'hr0_pos).1 ≤ v.1 := by
      intro v hv
      have hvM : v ∈ M := (hR_mem v).mp hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvM
      rw [hR0_eq hr0_pos, hi_min_x]
      exact hi₀_min ⟨j, hj⟩ (Finset.mem_univ _)
    have hRk_max_all : ∀ v ∈ R, v.1 ≤ (R[k_max]'hk_lt).1 := by
      intro v hv
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hv
      exact hk_max_prop ⟨r, hr⟩ (Finset.mem_univ _)
    have hSpread : (R[0]'hr0_pos).1 < (R[k_max]'hk_lt).1 := by
      have hle : (R[0]'hr0_pos).1 ≤ (R[k_max]'hk_lt).1 :=
        hR0_min_all (R[k_max]'hk_lt) (List.getElem_mem _)
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        let x₀ : ℝ := (R[0]'hr0_pos).1
        let y₀ : ℝ := (R[0]'hr0_pos).2
        have hAllX : ∀ r : Fin R.length, (R[r.val]'r.isLt).1 = x₀ := by
          intro r
          have h1 := hR0_min_all (R[r.val]'r.isLt) (List.getElem_mem _)
          have h2 := hRk_max_all (R[r.val]'r.isLt) (List.getElem_mem _)
          dsimp only [x₀] at *; linarith
        have hAllY : ∀ r : Fin R.length, y₀ ≤ (R[r.val]'r.isLt).2 := by
          intro r
          obtain ⟨m, hm_eq, _⟩ := hR_bwd r
          have hm_tie : m ∈ S_tie := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [← hm_eq, hAllX r]
            dsimp only [x₀]
            rw [hR0_eq hr0_pos, hi_min_x]
          have hy := hi_min_y m hm_tie
          dsimp only [y₀]
          rwa [hR0_eq hr0_pos, hm_eq]
        have h1_lt : 1 < R.length := by rw [hR_len]; omega
        have hn1_lt : R.length - 1 < R.length := by rw [hR_len]; omega
        let y₁ : ℝ := (R[1]'h1_lt).2
        let y_last : ℝ := (R[R.length - 1]'hn1_lt).2
        have hy₁_gt : y₀ < y₁ := by
          have hle1 : y₀ ≤ y₁ := hAllY ⟨1, h1_lt⟩
          rcases lt_or_eq_of_le hle1 with hlt1 | heq1
          · exact hlt1
          · exfalso
            have hne01 := hR_simp.2.1 ⟨0, hr0_pos⟩
            have hmod01 : (0 + 1) % R.length = 1 := Nat.mod_eq_of_lt h1_lt
            rw [hGetEq R _ h1_lt hmod01] at hne01
            apply hne01
            ext
            · exact (hAllX ⟨0, hr0_pos⟩).trans (hAllX ⟨1, h1_lt⟩).symm
            · exact heq1
        have hylast_gt : y₀ < y_last := by
          have hle2 : y₀ ≤ y_last := hAllY ⟨R.length - 1, hn1_lt⟩
          rcases lt_or_eq_of_le hle2 with hlt2 | heq2
          · exact hlt2
          · exfalso
            have hne_last := hR_simp.2.1 ⟨R.length - 1, hn1_lt⟩
            have hmod_last : (R.length - 1 + 1) % R.length = 0 := by
              rw [show R.length - 1 + 1 = R.length by omega, Nat.mod_self]
            rw [hGetEq R _ hr0_pos hmod_last] at hne_last
            apply hne_last
            ext
            · exact (hAllX ⟨R.length - 1, hn1_lt⟩).trans (hAllX ⟨0, hr0_pos⟩).symm
            · exact heq2.symm
        let y_star : ℝ := min y₁ y_last
        have hystar_gt : y₀ < y_star := lt_min hy₁_gt hylast_gt
        have hystar_le1 : y_star ≤ y₁ := min_le_left _ _
        have hystar_le2 : y_star ≤ y_last := min_le_right _ _
        let p_star : ℝ × ℝ := (x₀, y_star)
        have hp_seg0 : p_star ∈ segment ℝ (R[0]'hr0_pos) (R[1]'h1_lt) := by
          let t₁ : ℝ := (y_star - y₀) / (y₁ - y₀)
          have hden1 : 0 < y₁ - y₀ := by linarith
          have hden1_ne : y₁ - y₀ ≠ 0 := ne_of_gt hden1
          refine ⟨1 - t₁, t₁, ?_, div_nonneg (by linarith) (le_of_lt hden1), by ring, ?_⟩
          · have : 1 - t₁ = (y₁ - y_star) / (y₁ - y₀) := by dsimp only [t₁]; field_simp; ring
            rw [this]; exact div_nonneg (by linarith) (le_of_lt hden1)
          · ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul,
                hAllX ⟨0, hr0_pos⟩, hAllX ⟨1, h1_lt⟩, p_star]; ring
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, p_star]
              change (1 - t₁) * y₀ + t₁ * y₁ = y_star
              dsimp only [t₁]; field_simp; ring
        have hp_seglast : p_star ∈ segment ℝ (R[R.length - 1]'hn1_lt) (R[0]'hr0_pos) := by
          let t₂ : ℝ := (y_star - y₀) / (y_last - y₀)
          have hden2 : 0 < y_last - y₀ := by linarith
          have hden2_ne : y_last - y₀ ≠ 0 := ne_of_gt hden2
          refine ⟨t₂, 1 - t₂, div_nonneg (by linarith) (le_of_lt hden2), ?_, by ring, ?_⟩
          · have : 1 - t₂ = (y_last - y_star) / (y_last - y₀) := by dsimp only [t₂]; field_simp; ring
            rw [this]; exact div_nonneg (by linarith) (le_of_lt hden2)
          · ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul,
                hAllX ⟨R.length - 1, hn1_lt⟩, hAllX ⟨0, hr0_pos⟩, p_star]; ring
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, p_star]
              change t₂ * y_last + (1 - t₂) * y₀ = y_star
              dsimp only [t₂]; field_simp; ring
        have hadj := hR_simp.2.2.1 ⟨R.length - 1, hn1_lt⟩
        have hmod_last1 : (R.length - 1 + 1) % R.length = 0 := by
          rw [show R.length - 1 + 1 = R.length by omega, Nat.mod_self]
        have hmod_last2 : (R.length - 1 + 2) % R.length = 1 := by
          rw [show R.length - 1 + 2 = 1 + R.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1_lt]
        rw [hGetEq R _ hr0_pos hmod_last1, hGetEq R _ h1_lt hmod_last2] at hadj
        have hp_eq : p_star = R[0]'hr0_pos := hadj ⟨hp_seglast, hp_seg0⟩
        have hy_eq : y_star = y₀ := congrArg Prod.snd hp_eq
        linarith
    have hk_ge1 : 1 ≤ k_max := by
      by_cases hk0 : k_max = 0
      · exfalso
        have h := hSpread
        rw [hGetEq R hk_lt hr0_pos hk0] at h
        exact lt_irrefl _ h
      · omega
    exact ⟨hM_nodup, hVertFaith, ⟨hRevSimple, hRevEdges, hRevChain, hRevWind⟩,
      R, k_max, hR_simp, hR_nodup, hR_len, hR_mem, hR_edges, hR_wind, hR_fwd, hR_bwd,
      hk_ge1, hk_lt, fun hr0 hrk => ⟨hSpread, fun v hv => ⟨hR0_min_all v hv, hRk_max_all v hv⟩⟩⟩

  have hPillar2B : ∀ (d : ℝ × ℝ) (s_v : ℝ) (γ : List (ℝ × ℝ))
      (h0_γ : 0 < γ.length) (hL_γ : γ.length - 1 < γ.length),
      d.1 ^ 2 + d.2 ^ 2 = 1 →
      (s_v = 1 ∨ s_v = -1) →
      IsSimplePoly2D γ →
      uCoord d (γ[0]'h0_γ) = ρ_d →
      |vCoord d (γ[0]'h0_γ)| < ρ_n →
      uCoord d (γ[γ.length - 1]'hL_γ) = -ρ_d →
      |vCoord d (γ[γ.length - 1]'hL_γ)| < ρ_n →
      (∀ p ∈ polyChainSet2D γ \ {γ[0]'h0_γ, γ[γ.length - 1]'hL_γ},
        p ∉ rotRect2D c_k d (-d.2, d.1) ρ_d ρ_n) →
      IsSimplePoly2D (γ ++ [vboxPtDN c_k d (-ρ_d) (s_v * ρ_n), vboxPtDN c_k d ρ_d (s_v * ρ_n)]) := by
    intro d s_v γ h0_γ hL_γ hd hs_v hSimp_γ hu_aR' hv_aR' hu_aL' hv_aL' hChain_out
    obtain ⟨_, hFaith_γ, _, _⟩ := hPillar2A γ hSimp_γ
    let n := (-d.2, d.1)
    let aR_γ := γ[0]'h0_γ
    let aL_γ := γ[γ.length - 1]'hL_γ
    let K : ℕ := γ.length
    have hK3 : 3 ≤ K := hSimp_γ.1
    let A_L := vboxPtDN c_k d (-ρ_d) (s_v * ρ_n)
    let A_R := vboxPtDN c_k d ρ_d (s_v * ρ_n)
    obtain ⟨P, hP_def⟩ : ∃ P : List (ℝ × ℝ), P = γ ++ [A_L, A_R] := ⟨_, rfl⟩
    rw [← hP_def]
    have hP_len : P.length = K + 2 := by rw [hP_def]; simp [K]
    have hu_AL : uCoord d A_L = -ρ_d := hu_vbox hd (-ρ_d) (s_v * ρ_n)
    have hv_AL : vCoord d A_L = s_v * ρ_n := hv_vbox hd (-ρ_d) (s_v * ρ_n)
    have hu_AR : uCoord d A_R = ρ_d := hu_vbox hd ρ_d (s_v * ρ_n)
    have hv_AR : vCoord d A_R = s_v * ρ_n := hv_vbox hd ρ_d (s_v * ρ_n)
    have habs_sv : |s_v * ρ_n| = ρ_n := by
      rcases hs_v with rfl | rfl <;> simp [abs_of_pos hρn]
    have hAL_Bk : A_L ∈ rotRect2D c_k d n ρ_d ρ_n :=
      ⟨by change |uCoord d A_L| ≤ ρ_d; rw [hu_AL, abs_neg, abs_of_pos hρd],
       by change |vCoord d A_L| ≤ ρ_n; rw [hv_AL, habs_sv]⟩
    have hAR_Bk : A_R ∈ rotRect2D c_k d n ρ_d ρ_n :=
      ⟨by change |uCoord d A_R| ≤ ρ_d; rw [hu_AR, abs_of_pos hρd],
       by change |vCoord d A_R| ≤ ρ_n; rw [hv_AR, habs_sv]⟩
    have haR_Bk : aR_γ ∈ rotRect2D c_k d n ρ_d ρ_n :=
      ⟨by change |uCoord d aR_γ| ≤ ρ_d; rw [hu_aR', abs_of_pos hρd], le_of_lt hv_aR'⟩
    have haL_Bk : aL_γ ∈ rotRect2D c_k d n ρ_d ρ_n :=
      ⟨by change |uCoord d aL_γ| ≤ ρ_d; rw [hu_aL', abs_neg, abs_of_pos hρd], le_of_lt hv_aL'⟩

    have hP_get_lt : ∀ (r : ℕ) (hr : r < K) (hrP : r < P.length), P[r]'hrP = γ[r]'hr := by
      intro r hr hrP
      subst hP_def
      exact List.getElem_append_left hr
    have hP_get_K : ∀ (hrP : K < P.length), P[K]'hrP = A_L := by
      intro hrP
      subst hP_def
      rw [List.getElem_append_right (Nat.le_refl K)]
      simp [K]
    have hP_get_K1 : ∀ (hrP : K + 1 < P.length), P[K + 1]'hrP = A_R := by
      intro hrP
      subst hP_def
      rw [List.getElem_append_right (Nat.le_succ K)]
      have hsub : K + 1 - γ.length = 1 := by dsimp only [K]; omega
      simp [hsub]

    have hP_edge_chain : ∀ (r : ℕ) (hr : r < K - 1) (hrP : r < P.length),
        P[r]'hrP = γ[r]'(by omega) ∧
        P[(r + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrP)) = γ[r + 1]'(by omega) := by
      intro r hr hrP
      refine ⟨hP_get_lt r (by omega) hrP, ?_⟩
      have hmod : (r + 1) % P.length = r + 1 := Nat.mod_eq_of_lt (by rw [hP_len]; omega)
      rw [hGetEq P _ (by rw [hP_len]; omega) hmod]
      exact hP_get_lt (r + 1) (by omega) (by rw [hP_len]; omega)
    have hP_edge_K1 : ∀ (hrP : K - 1 < P.length),
        P[K - 1]'hrP = aL_γ ∧
        P[(K - 1 + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrP)) = A_L := by
      intro hrP
      refine ⟨hP_get_lt (K - 1) hL_γ hrP, ?_⟩
      have hmod : (K - 1 + 1) % P.length = K := by
        rw [show K - 1 + 1 = K by omega, Nat.mod_eq_of_lt (by rw [hP_len]; omega)]
      rw [hGetEq P _ (by rw [hP_len]; omega) hmod]
      exact hP_get_K (by rw [hP_len]; omega)
    have hP_edge_K : ∀ (hrP : K < P.length),
        P[K]'hrP = A_L ∧
        P[(K + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrP)) = A_R := by
      intro hrP
      refine ⟨hP_get_K hrP, ?_⟩
      have hmod : (K + 1) % P.length = K + 1 := Nat.mod_eq_of_lt (by rw [hP_len]; omega)
      rw [hGetEq P _ (by rw [hP_len]; omega) hmod]
      exact hP_get_K1 (by rw [hP_len]; omega)
    have hP_edge_Kplus1 : ∀ (hrP : K + 1 < P.length),
        P[K + 1]'hrP = A_R ∧
        P[(K + 1 + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrP)) = aR_γ := by
      intro hrP
      refine ⟨hP_get_K1 hrP, ?_⟩
      have hmod : (K + 1 + 1) % P.length = 0 := by
        rw [hP_len, show K + 1 + 1 = K + 2 by omega, Nat.mod_self]
      rw [hGetEq P _ (by rw [hP_len]; omega) hmod]
      exact hP_get_lt 0 h0_γ (by rw [hP_len]; omega)

    have hCapSeg_K1 : ∀ z ∈ segment ℝ aL_γ A_L,
        z ∈ rotRect2D c_k d n ρ_d ρ_n ∧ uCoord d z = -ρ_d := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨hRotRect_conv d haL_Bk hAL_Bk ha hb hab, ?_⟩
      rw [hu_aff2 d hab, hu_aL', hu_AL]; linear_combination -ρ_d * hab
    have hCapSeg_K : ∀ z ∈ segment ℝ A_L A_R,
        z ∈ rotRect2D c_k d n ρ_d ρ_n ∧ vCoord d z = s_v * ρ_n := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨hRotRect_conv d hAL_Bk hAR_Bk ha hb hab, ?_⟩
      rw [hv_aff2 d hab, hv_AL, hv_AR]; linear_combination (s_v * ρ_n) * hab
    have hCapSeg_Kp1 : ∀ z ∈ segment ℝ A_R aR_γ,
        z ∈ rotRect2D c_k d n ρ_d ρ_n ∧ uCoord d z = ρ_d := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨hRotRect_conv d hAR_Bk haR_Bk ha hb hab, ?_⟩
      rw [hu_aff2 d hab, hu_AR, hu_aR']; linear_combination ρ_d * hab

    have hChainBoxHit : ∀ (r : ℕ) (hr : r < K - 1) (z : ℝ × ℝ),
        z ∈ segment ℝ (γ[r]'(by omega)) (γ[r + 1]'(by omega)) →
        z ∈ rotRect2D c_k d n ρ_d ρ_n →
        (r = 0 ∧ z = aR_γ) ∨ (r = K - 2 ∧ z = aL_γ) := by
      intro r hr z hz_seg hz_box
      have hz_chain : z ∈ polyChainSet2D γ := by
        simp only [polyChainSet2D, Set.mem_iUnion]
        exact ⟨⟨r, hr⟩, hz_seg⟩
      have hz_end : z = aR_γ ∨ z = aL_γ := by
        by_contra hne_end
        rcases not_or.mp hne_end with ⟨hneR, hneL⟩
        have hmem_diff : z ∈ polyChainSet2D γ \ {aR_γ, aL_γ} :=
          ⟨hz_chain, by simp [hneR, hneL]⟩
        exact hChain_out z hmem_diff hz_box
      have hmod_r : (r + 1) % γ.length = r + 1 := Nat.mod_eq_of_lt (by dsimp only [K] at hr; omega)
      have hz_seg' : z ∈ segment ℝ (γ[r]'(by omega))
          (γ[(r + 1) % γ.length]'(Nat.mod_lt _ h0_γ)) := by
        rwa [hGetEq γ (Nat.mod_lt (r + 1) h0_γ) (by omega) hmod_r]
      rcases hz_end with rfl | rfl
      · have hf := hFaith_γ ⟨0, h0_γ⟩ ⟨r, by omega⟩ hz_seg'
        dsimp only at hf
        rw [hmod_r] at hf
        rcases hf with hr0 | hr0'
        · exact Or.inl ⟨hr0.symm, rfl⟩
        · omega
      · have hf := hFaith_γ ⟨K - 1, hL_γ⟩ ⟨r, by omega⟩ hz_seg'
        dsimp only at hf
        rw [hmod_r] at hf
        rcases hf with hrL | hrL'
        · omega
        · exact Or.inr ⟨by omega, rfl⟩

    refine ⟨by rw [hP_len]; omega, ?_, ?_, ?_⟩
    · 
      rintro ⟨rv, hrv⟩
      have hr_lt : rv < K + 2 := by rw [← hP_len]; exact hrv
      by_cases hr1 : rv < K - 1
      · change P[rv]'hrv ≠ P[(rv + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrv))
        rw [(hP_edge_chain rv hr1 hrv).1, (hP_edge_chain rv hr1 hrv).2]
        have hne := hSimp_γ.2.1 ⟨rv, by omega⟩
        dsimp only at hne
        have hmod : (rv + 1) % γ.length = rv + 1 := Nat.mod_eq_of_lt (by dsimp only [K] at hr1; omega)
        rwa [hGetEq γ (Nat.mod_lt (rv + 1) h0_γ) (by omega) hmod] at hne
      · change P[rv]'hrv ≠ P[(rv + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrv))
        have hr_cases : rv = K - 1 ∨ rv = K ∨ rv = K + 1 := by omega
        rcases hr_cases with hr_eq | hr_eq | hr_eq
        · have hrP : K - 1 < P.length := by rw [hP_len]; omega
          have h0' : P[rv]'hrv = P[K - 1]'hrP := hGetEq P hrv hrP hr_eq
          have h1' : P[(rv + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrv)) =
              P[(K - 1 + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrP)) :=
            hGetEq P _ _ (by rw [hr_eq])
          rw [h0', h1', (hP_edge_K1 hrP).1, (hP_edge_K1 hrP).2]
          intro heq
          have := congrArg (fun q => |vCoord d q|) heq
          rw [hv_AL, habs_sv] at this
          linarith [hv_aL']
        · have hrP : K < P.length := by rw [hP_len]; omega
          have h0' : P[rv]'hrv = P[K]'hrP := hGetEq P hrv hrP hr_eq
          have h1' : P[(rv + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrv)) =
              P[(K + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrP)) :=
            hGetEq P _ _ (by rw [hr_eq])
          rw [h0', h1', (hP_edge_K hrP).1, (hP_edge_K hrP).2]
          intro heq
          have := congrArg (uCoord d) heq
          rw [hu_AL, hu_AR] at this; linarith
        · have hrP : K + 1 < P.length := by rw [hP_len]; omega
          have h0' : P[rv]'hrv = P[K + 1]'hrP := hGetEq P hrv hrP hr_eq
          have h1' : P[(rv + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrv)) =
              P[(K + 1 + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrP)) :=
            hGetEq P _ _ (by rw [hr_eq])
          rw [h0', h1', (hP_edge_Kplus1 hrP).1, (hP_edge_Kplus1 hrP).2]
          intro heq
          have := congrArg (fun q => |vCoord d q|) heq
          rw [hv_AR, habs_sv] at this
          linarith [hv_aR']
    · 
      rintro ⟨rv, hrv⟩
      have hr_lt : rv < K + 2 := by rw [← hP_len]; exact hrv
      have hr1_bound : (rv + 1) % P.length < P.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hrv)
      have hseg2_eq :
          P[(rv + 2) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrv)) =
            P[((rv + 1) % P.length + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr1_bound)) :=
        hGetEq P _ _ (Nat.mod_add_mod (rv + 1) P.length 1).symm
      change segment ℝ (P[rv]'hrv) (P[(rv + 1) % P.length]'hr1_bound) ∩
          segment ℝ (P[(rv + 1) % P.length]'hr1_bound)
            (P[(rv + 2) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrv))) ⊆
        {P[(rv + 1) % P.length]'hr1_bound}
      rw [hseg2_eq]
      by_cases hr_sub : rv < K - 2
      · have hr1_lt : rv + 1 < K - 1 := by omega
        have hr1_mod : (rv + 1) % P.length = rv + 1 := Nat.mod_eq_of_lt (by rw [hP_len]; omega)
        have hrP1 : rv + 1 < P.length := by rw [hP_len]; omega
        have he1 := hP_edge_chain rv (by omega) hrv
        have he2 := hP_edge_chain (rv + 1) hr1_lt hrP1
        have ep1 := hGetEq P hr1_bound hrP1 hr1_mod
        have ep2 := hGetEq P (Nat.mod_lt ((rv + 1) % P.length + 1) (Nat.zero_lt_of_lt hr1_bound))
          (Nat.mod_lt (rv + 1 + 1) (Nat.zero_lt_of_lt hrP1)) (by rw [hr1_mod])
        rw [he1.1, ep1, he2.1, ep2, he2.2]
        have hadj_γ := hSimp_γ.2.2.1 ⟨rv, by omega⟩
        dsimp only at hadj_γ
        have hm1 : (rv + 1) % γ.length = rv + 1 := Nat.mod_eq_of_lt (by dsimp only [K] at hr_sub; omega)
        have hm2 : (rv + 2) % γ.length = rv + 2 := Nat.mod_eq_of_lt (by dsimp only [K] at hr_sub; omega)
        have eg1 := hGetEq γ (Nat.mod_lt (rv + 1) h0_γ) (by omega) hm1
        have eg2 := hGetEq γ (Nat.mod_lt (rv + 2) h0_γ) (by omega) hm2
        rw [eg1, eg2] at hadj_γ
        exact hadj_γ
      · have hr_cases : rv = K - 2 ∨ rv = K - 1 ∨ rv = K ∨ rv = K + 1 := by omega
        rcases hr_cases with hr_eq | hr_eq | hr_eq | hr_eq
        · 
          intro z ⟨hz1, hz2⟩
          have hrP0 : K - 2 < P.length := by rw [hP_len]; omega
          have hrP1 : K - 1 < P.length := by rw [hP_len]; omega
          have hr1_mod : (rv + 1) % P.length = K - 1 := by
            rw [hr_eq, show K - 2 + 1 = K - 1 by omega]
            exact Nat.mod_eq_of_lt hrP1
          have e1a := hGetEq P hrv hrP0 hr_eq
          have e1b := hGetEq P hr1_bound (Nat.mod_lt (K - 2 + 1) (Nat.zero_lt_of_lt hrP0)) (by rw [hr_eq])
          rw [e1a, e1b, (hP_edge_chain (K - 2) (by omega) hrP0).1,
            (hP_edge_chain (K - 2) (by omega) hrP0).2] at hz1
          have e2a := hGetEq P hr1_bound hrP1 hr1_mod
          have e2b := hGetEq P (Nat.mod_lt ((rv + 1) % P.length + 1) (Nat.zero_lt_of_lt hr1_bound))
            (Nat.mod_lt (K - 1 + 1) (Nat.zero_lt_of_lt hrP1)) (by rw [hr1_mod])
          rw [e2a, e2b, (hP_edge_K1 hrP1).1, (hP_edge_K1 hrP1).2] at hz2
          rcases hChainBoxHit (K - 2) (by omega) z hz1 (hCapSeg_K1 z hz2).1 with ⟨h0_bad, _⟩ | ⟨_, hz_aL⟩
          · omega
          · rw [Set.mem_singleton_iff, e2a, (hP_edge_K1 hrP1).1]
            exact hz_aL
        · 
          intro z ⟨hz1, hz2⟩
          have hrP0 : K - 1 < P.length := by rw [hP_len]; omega
          have hrP1 : K < P.length := by rw [hP_len]; omega
          have hr1_mod : (rv + 1) % P.length = K := by
            rw [hr_eq, show K - 1 + 1 = K by omega]
            exact Nat.mod_eq_of_lt hrP1
          have e1a := hGetEq P hrv hrP0 hr_eq
          have e1b := hGetEq P hr1_bound (Nat.mod_lt (K - 1 + 1) (Nat.zero_lt_of_lt hrP0)) (by rw [hr_eq])
          rw [e1a, e1b, (hP_edge_K1 hrP0).1, (hP_edge_K1 hrP0).2] at hz1
          have e2a := hGetEq P hr1_bound hrP1 hr1_mod
          have e2b := hGetEq P (Nat.mod_lt ((rv + 1) % P.length + 1) (Nat.zero_lt_of_lt hr1_bound))
            (Nat.mod_lt (K + 1) (Nat.zero_lt_of_lt hrP1)) (by rw [hr1_mod])
          rw [e2a, e2b, (hP_edge_K hrP1).1, (hP_edge_K hrP1).2] at hz2
          rw [Set.mem_singleton_iff, e2a, hP_get_K hrP1]
          exact huv_inj hd ((hCapSeg_K1 z hz1).2.trans hu_AL.symm) ((hCapSeg_K z hz2).2.trans hv_AL.symm)
        · 
          intro z ⟨hz1, hz2⟩
          have hrP0 : K < P.length := by rw [hP_len]; omega
          have hrP1 : K + 1 < P.length := by rw [hP_len]; omega
          have hr1_mod : (rv + 1) % P.length = K + 1 := by
            rw [hr_eq]; exact Nat.mod_eq_of_lt hrP1
          have e1a := hGetEq P hrv hrP0 hr_eq
          have e1b := hGetEq P hr1_bound (Nat.mod_lt (K + 1) (Nat.zero_lt_of_lt hrP0)) (by rw [hr_eq])
          rw [e1a, e1b, (hP_edge_K hrP0).1, (hP_edge_K hrP0).2] at hz1
          have e2a := hGetEq P hr1_bound hrP1 hr1_mod
          have e2b := hGetEq P (Nat.mod_lt ((rv + 1) % P.length + 1) (Nat.zero_lt_of_lt hr1_bound))
            (Nat.mod_lt (K + 1 + 1) (Nat.zero_lt_of_lt hrP1)) (by rw [hr1_mod])
          rw [e2a, e2b, (hP_edge_Kplus1 hrP1).1, (hP_edge_Kplus1 hrP1).2] at hz2
          rw [Set.mem_singleton_iff, e2a, hP_get_K1 hrP1]
          exact huv_inj hd ((hCapSeg_Kp1 z hz2).2.trans hu_AR.symm) ((hCapSeg_K z hz1).2.trans hv_AR.symm)
        · 
          intro z ⟨hz1, hz2⟩
          have hrP0 : K + 1 < P.length := by rw [hP_len]; omega
          have hrP1 : 0 < P.length := by rw [hP_len]; omega
          have hr1_mod : (rv + 1) % P.length = 0 := by
            rw [hr_eq, hP_len, show K + 1 + 1 = K + 2 by omega, Nat.mod_self]
          have e1a := hGetEq P hrv hrP0 hr_eq
          have e1b := hGetEq P hr1_bound (Nat.mod_lt (K + 1 + 1) (Nat.zero_lt_of_lt hrP0)) (by rw [hr_eq])
          rw [e1a, e1b, (hP_edge_Kplus1 hrP0).1, (hP_edge_Kplus1 hrP0).2] at hz1
          have e2a := hGetEq P hr1_bound hrP1 hr1_mod
          have e2b := hGetEq P (Nat.mod_lt ((rv + 1) % P.length + 1) (Nat.zero_lt_of_lt hr1_bound))
            (Nat.mod_lt (0 + 1) (Nat.zero_lt_of_lt hrP1)) (by rw [hr1_mod])
          rw [e2a, e2b, (hP_edge_chain 0 (by omega) hrP1).1, (hP_edge_chain 0 (by omega) hrP1).2] at hz2
          rcases hChainBoxHit 0 (by omega) z hz2 (hCapSeg_Kp1 z hz1).1 with ⟨_, hz_aR⟩ | ⟨hbad, _⟩
          · rw [Set.mem_singleton_iff, e2a, hP_get_lt 0 h0_γ hrP1]
            exact hz_aR
          · omega
    · 
      have hDisjLt : ∀ (iv jv : ℕ) (hiv : iv < P.length) (hjv : jv < P.length), iv < jv →
          (iv + 1) % P.length ≠ jv →
          (jv + 1) % P.length ≠ iv →
          Disjoint
            (segment ℝ (P[iv]'hiv)
              (P[(iv + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiv))))
            (segment ℝ (P[jv]'hjv)
              (P[(jv + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)))) := by
        intro iv jv hiv hjv hij hij1 hji1
        have hi_lt : iv < K + 2 := by rw [← hP_len]; exact hiv
        have hj_lt : jv < K + 2 := by rw [← hP_len]; exact hjv
        have hne_succ : iv + 1 ≠ jv := by
          intro heq; apply hij1; rw [heq, Nat.mod_eq_of_lt hjv]
        have hnot_wrap : ¬ (iv = 0 ∧ jv = K + 1) := by
          rintro ⟨hi0, hjK1⟩; apply hji1
          rw [hjK1, hi0, hP_len, show K + 1 + 1 = K + 2 by omega, Nat.mod_self]
        by_cases hj_ch : jv < K - 1
        · have hi_ch : iv < K - 1 := by omega
          rw [(hP_edge_chain iv hi_ch hiv).1, (hP_edge_chain iv hi_ch hiv).2,
            (hP_edge_chain jv hj_ch hjv).1, (hP_edge_chain jv hj_ch hjv).2]
          have hiv_γ : iv + 1 < γ.length := by dsimp only [K] at hi_ch; omega
          have hjv_γ : jv + 1 < γ.length := by dsimp only [K] at hj_ch; omega
          have hm_i : iv + 1 = (iv + 1) % γ.length := (Nat.mod_eq_of_lt hiv_γ).symm
          have hm_j : jv + 1 = (jv + 1) % γ.length := (Nat.mod_eq_of_lt hjv_γ).symm
          have eg_i := hGetEq γ hiv_γ (Nat.mod_lt (iv + 1) h0_γ) hm_i
          have eg_j := hGetEq γ hjv_γ (Nat.mod_lt (jv + 1) h0_γ) hm_j
          rw [eg_i, eg_j]
          apply hSimp_γ.2.2.2 ⟨iv, Nat.lt_of_succ_lt hiv_γ⟩ ⟨jv, Nat.lt_of_succ_lt hjv_γ⟩ (ne_of_lt hij)
          · dsimp only; rw [← hm_i]; omega
          · dsimp only; rw [← hm_j]; omega
        · by_cases hi_ch : iv < K - 1
          · rw [Set.disjoint_left]
            intro z hzi hzj
            rw [(hP_edge_chain iv hi_ch hiv).1, (hP_edge_chain iv hi_ch hiv).2] at hzi
            have hj_cases : jv = K - 1 ∨ jv = K ∨ jv = K + 1 := by omega
            have hz_box_and_prop : z ∈ rotRect2D c_k d n ρ_d ρ_n ∧
                ((jv = K - 1 ∧ uCoord d z = -ρ_d) ∨
                 (jv = K ∧ vCoord d z = s_v * ρ_n) ∨
                 (jv = K + 1 ∧ uCoord d z = ρ_d)) := by
              rcases hj_cases with hj_eq | hj_eq | hj_eq
              · have hjP : K - 1 < P.length := by rw [hP_len]; omega
                have ea := hGetEq P hjv hjP hj_eq
                have eb := hGetEq P (Nat.mod_lt (jv + 1) (Nat.zero_lt_of_lt hjv))
                  (Nat.mod_lt (K - 1 + 1) (Nat.zero_lt_of_lt hjP)) (by rw [hj_eq])
                rw [ea, eb, (hP_edge_K1 hjP).1, (hP_edge_K1 hjP).2] at hzj
                exact ⟨(hCapSeg_K1 z hzj).1, Or.inl ⟨hj_eq, (hCapSeg_K1 z hzj).2⟩⟩
              · have hjP : K < P.length := by rw [hP_len]; omega
                have ea := hGetEq P hjv hjP hj_eq
                have eb := hGetEq P (Nat.mod_lt (jv + 1) (Nat.zero_lt_of_lt hjv))
                  (Nat.mod_lt (K + 1) (Nat.zero_lt_of_lt hjP)) (by rw [hj_eq])
                rw [ea, eb, (hP_edge_K hjP).1, (hP_edge_K hjP).2] at hzj
                exact ⟨(hCapSeg_K z hzj).1, Or.inr (Or.inl ⟨hj_eq, (hCapSeg_K z hzj).2⟩)⟩
              · have hjP : K + 1 < P.length := by rw [hP_len]; omega
                have ea := hGetEq P hjv hjP hj_eq
                have eb := hGetEq P (Nat.mod_lt (jv + 1) (Nat.zero_lt_of_lt hjv))
                  (Nat.mod_lt (K + 1 + 1) (Nat.zero_lt_of_lt hjP)) (by rw [hj_eq])
                rw [ea, eb, (hP_edge_Kplus1 hjP).1, (hP_edge_Kplus1 hjP).2] at hzj
                exact ⟨(hCapSeg_Kp1 z hzj).1, Or.inr (Or.inr ⟨hj_eq, (hCapSeg_Kp1 z hzj).2⟩)⟩
            rcases hChainBoxHit iv hi_ch z hzi hz_box_and_prop.1 with ⟨hi0, rfl⟩ | ⟨hiK2, rfl⟩
            · rcases hz_box_and_prop.2 with ⟨_, hu_bad⟩ | ⟨_, hv_bad⟩ | ⟨hjK1, _⟩
              · rw [hu_aR'] at hu_bad; linarith
              · have := congrArg abs hv_bad; rw [habs_sv] at this; linarith [hv_aR']
              · exact hnot_wrap ⟨hi0, hjK1⟩
            · rcases hz_box_and_prop.2 with ⟨hjK1, _⟩ | ⟨_, hv_bad⟩ | ⟨_, hu_bad⟩
              · omega
              · have := congrArg abs hv_bad; rw [habs_sv] at this; linarith [hv_aL']
              · rw [hu_aL'] at hu_bad; linarith
          · have hi_eq : iv = K - 1 := by omega
            have hj_eq : jv = K + 1 := by omega
            rw [Set.disjoint_left]
            intro z hzi hzj
            have hiP : K - 1 < P.length := by rw [hP_len]; omega
            have hjP : K + 1 < P.length := by rw [hP_len]; omega
            have eia := hGetEq P hiv hiP hi_eq
            have eib := hGetEq P (Nat.mod_lt (iv + 1) (Nat.zero_lt_of_lt hiv))
              (Nat.mod_lt (K - 1 + 1) (Nat.zero_lt_of_lt hiP)) (by rw [hi_eq])
            have eja := hGetEq P hjv hjP hj_eq
            have ejb := hGetEq P (Nat.mod_lt (jv + 1) (Nat.zero_lt_of_lt hjv))
              (Nat.mod_lt (K + 1 + 1) (Nat.zero_lt_of_lt hjP)) (by rw [hj_eq])
            rw [eia, eib, (hP_edge_K1 hiP).1, (hP_edge_K1 hiP).2] at hzi
            rw [eja, ejb, (hP_edge_Kplus1 hjP).1, (hP_edge_Kplus1 hjP).2] at hzj
            linarith [(hCapSeg_K1 z hzi).2, (hCapSeg_Kp1 z hzj).2]
      rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hne hij1 hji1
      dsimp only at hne hij1 hji1 ⊢
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact hDisjLt iv jv hiv hjv hij hij1 hji1
      · exact (hDisjLt jv iv hjv hiv hji hji1 hij1).symm

  
  
  
  have hPillar3 : ∀ (d : ℝ × ℝ) (γ : List (ℝ × ℝ))
      (h0_γ : 0 < γ.length) (hL_γ : γ.length - 1 < γ.length),
      d.1 ^ 2 + d.2 ^ 2 = 1 →
      IsSimplePoly2D γ →
      γ.Nodup →
      (∀ x : ℝ × ℝ, wRay γ x = 0 ∨ wRay γ x = 1) →
      uCoord d (γ[0]'h0_γ) = ρ_d →
      |vCoord d (γ[0]'h0_γ)| < ρ_n →
      uCoord d (γ[γ.length - 1]'hL_γ) = -ρ_d →
      |vCoord d (γ[γ.length - 1]'hL_γ)| < ρ_n →
      (∀ p ∈ polyChainSet2D γ \ {γ[0]'h0_γ, γ[γ.length - 1]'hL_γ},
        p ∉ rotRect2D c_k d (-d.2, d.1) ρ_d ρ_n) →
      IsSimplePoly2D (γ ++ [vboxPtDN c_k d (-ρ_d) ρ_n, vboxPtDN c_k d ρ_d ρ_n]) →
      IsSimplePoly2D (γ ++ [vboxPtDN c_k d (-ρ_d) (-ρ_n), vboxPtDN c_k d ρ_d (-ρ_n)]) →
      let P_in := γ ++ [vboxPtDN c_k d (-ρ_d) ρ_n, vboxPtDN c_k d ρ_d ρ_n]
      let Q_out := γ ++ [vboxPtDN c_k d (-ρ_d) (-ρ_n), vboxPtDN c_k d ρ_d (-ρ_n)]
      let fanSegs' := vboxBdrySegs c_k d ρ_d ρ_n (γ[γ.length - 1]'hL_γ) (γ[0]'h0_γ)
      (∃ z₁ : ℝ × ℝ, z₁ ∉ polyEdgeSet2D P_in ∧ wRay P_in z₁ = 1) ∧
      openRotRect2D c_k d (-d.2, d.1) ρ_d ρ_n ⊆ convexHull ℝ {v : ℝ × ℝ | v ∈ Q_out} ∧
      (∀ x : ℝ × ℝ,
        wRay Q_out x = wRay P_in x + (fanSegs'.map (fun s => wRay [c_k, s.1, s.2] x)).sum) ∧
      (∀ w ∈ Q_out, w ∈ polyEdgeSet2D P_in → w ∈ P_in) ∧
      (∀ m : Fin Q_out.length,
        let u := Q_out[m.val]'m.isLt
        let v := Q_out[(m.val + 1) % Q_out.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))
        ∀ z ∈ polyEdgeSet2D P_in ∩ segment ℝ u v,
          (z ∈ P_in ∧ z ∈ ({u, v} : Set (ℝ × ℝ))) ∨
          ∃ k : Fin P_in.length,
            segment ℝ u v =
              segment ℝ (P_in[k.val]'k.isLt)
                (P_in[(k.val + 1) % P_in.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) := by
    intro d γ h0_γ hL_γ hd hSimp_γ hNodup_γ hCCW_γ
      hu_aR' hv_aR' hu_aL' hv_aL' hChain_out hSimp_Pin hSimp_Qout
    let n' := (-d.2, d.1)
    let B_k' := rotRect2D c_k d n' ρ_d ρ_n
    let B_k_open' := openRotRect2D c_k d n' ρ_d ρ_n
    let aR' := γ[0]'h0_γ
    let aL' := γ[γ.length - 1]'hL_γ
    let C_mm' := vboxPtDN c_k d (-ρ_d) (-ρ_n)
    let C_pm' := vboxPtDN c_k d ρ_d (-ρ_n)
    let C_pp' := vboxPtDN c_k d ρ_d ρ_n
    let C_mp' := vboxPtDN c_k d (-ρ_d) ρ_n
    let fanSegs' := vboxBdrySegs c_k d ρ_d ρ_n aL' aR'
    obtain ⟨P_in, hPin_def⟩ : ∃ P_in : List (ℝ × ℝ), P_in = γ ++ [C_mp', C_pp'] := ⟨_, rfl⟩
    obtain ⟨Q_out, hQout_def⟩ : ∃ Q_out : List (ℝ × ℝ), Q_out = γ ++ [C_mm', C_pm'] := ⟨_, rfl⟩
    rw [← hPin_def] at hSimp_Pin ⊢
    rw [← hQout_def] at hSimp_Qout ⊢

    let M : ℕ := γ.length
    have hM3 : 3 ≤ M := hSimp_γ.1
    let K : ℕ := M - 1
    have hM_eq : γ.length = K + 1 := by dsimp only [K, M]; omega
    have hPin_len : P_in.length = ((K + 1) + 1) + 1 := by rw [hPin_def]; simp [hM_eq]
    have hQout_len : Q_out.length = ((K + 1) + 1) + 1 := by rw [hQout_def]; simp [hM_eq]

    have hu_mm' : uCoord d C_mm' = -ρ_d := hu_vbox hd (-ρ_d) (-ρ_n)
    have hv_mm' : vCoord d C_mm' = -ρ_n := hv_vbox hd (-ρ_d) (-ρ_n)
    have hu_pm' : uCoord d C_pm' = ρ_d := hu_vbox hd ρ_d (-ρ_n)
    have hv_pm' : vCoord d C_pm' = -ρ_n := hv_vbox hd ρ_d (-ρ_n)
    have hu_pp' : uCoord d C_pp' = ρ_d := hu_vbox hd ρ_d ρ_n
    have hv_pp' : vCoord d C_pp' = ρ_n := hv_vbox hd ρ_d ρ_n
    have hu_mp' : uCoord d C_mp' = -ρ_d := hu_vbox hd (-ρ_d) ρ_n
    have hv_mp' : vCoord d C_mp' = ρ_n := hv_vbox hd (-ρ_d) ρ_n
    rcases abs_lt.mp hv_aR' with ⟨hvR_lo', hvR_hi'⟩
    rcases abs_lt.mp hv_aL' with ⟨hvL_lo', hvL_hi'⟩

    
    let S_ch : ℝ × ℝ → ℤ := fun x =>
      ∑ i : Fin K, edgeCrossInt (γ[i.val]'(by omega)) (γ[i.val + 1]'(by omega)) x

    have hwRay_tri : ∀ (X Y Z x : ℝ × ℝ),
        wRay [X, Y, Z] x = edgeCrossInt X Y x + edgeCrossInt Y Z x + edgeCrossInt Z X x := by
      intro X Y Z x
      dsimp only [wRay]
      rw [← Fin.sum_univ_def]
      change (∑ i : Fin 3,
        edgeCrossInt ([X, Y, Z][i.val]'i.isLt)
          ([X, Y, Z][(i.val + 1) % 3]'(Nat.mod_lt _ (by decide))) x) = _
      rw [Fin.sum_univ_three]
      rfl

    have hwRay_γ : ∀ x : ℝ × ℝ, wRay γ x = S_ch x + edgeCrossInt aL' aR' x := by
      intro x
      dsimp only [wRay, S_ch]
      rw [← Fin.sum_univ_def, ← Equiv.sum_comp (finCongr hM_eq.symm), Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        let i' : Fin γ.length := finCongr hM_eq.symm i.castSucc
        have hi'_val : i'.val = i.val := rfl
        have hmod : (i'.val + 1) % γ.length = i.val + 1 := by
          rw [hi'_val]; exact Nat.mod_eq_of_lt (by omega)
        change edgeCrossInt (γ[i'.val]'i'.isLt)
            (γ[(i'.val + 1) % γ.length]'(Nat.mod_lt _ h0_γ)) x = _
        rw [hGetEq γ i'.isLt (by omega) hi'_val,
          hGetEq γ (Nat.mod_lt (i'.val + 1) h0_γ) (by omega) hmod]
      · let last' : Fin γ.length := finCongr hM_eq.symm (Fin.last K)
        have hlast_val : last'.val = γ.length - 1 := by change K = γ.length - 1; omega
        have hmod : (last'.val + 1) % γ.length = 0 := by
          change (K + 1) % γ.length = 0
          rw [← hM_eq, Nat.mod_self]
        change edgeCrossInt (γ[last'.val]'last'.isLt)
            (γ[(last'.val + 1) % γ.length]'(Nat.mod_lt _ h0_γ)) x = edgeCrossInt aL' aR' x
        rw [hGetEq γ last'.isLt hL_γ hlast_val,
          hGetEq γ (Nat.mod_lt (last'.val + 1) h0_γ) h0_γ hmod]

    have hwRay_cap : ∀ (A B : ℝ × ℝ) (P : List (ℝ × ℝ)),
        P = γ ++ [A, B] →
        ∀ x : ℝ × ℝ,
          wRay P x = S_ch x + edgeCrossInt aL' A x + edgeCrossInt A B x + edgeCrossInt B aR' x := by
      intro A B P hP x
      have hPlen : P.length = ((K + 1) + 1) + 1 := by rw [hP]; simp [hM_eq]
      have hGet_lt : ∀ (r : ℕ) (hr : r < γ.length) (hrP : r < P.length), P[r]'hrP = γ[r]'hr := by
        intro r hr hrP; subst hP; exact List.getElem_append_left hr
      have hGet_A : ∀ (hrP : K + 1 < P.length), P[K + 1]'hrP = A := by
        intro hrP; subst hP
        rw [List.getElem_append_right (by omega)]
        have : K + 1 - γ.length = 0 := by omega
        simp [this]
      have hGet_B : ∀ (hrP : K + 2 < P.length), P[K + 2]'hrP = B := by
        intro hrP; subst hP
        rw [List.getElem_append_right (by omega)]
        have : K + 2 - γ.length = 1 := by omega
        simp [this]
      dsimp only [wRay, S_ch]
      rw [← Fin.sum_univ_def, ← Equiv.sum_comp (finCongr hPlen.symm)]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      congr 1
      · congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            let idx : Fin P.length := finCongr hPlen.symm i.castSucc.castSucc.castSucc
            have hval : idx.val = i.val := rfl
            have hmod : (idx.val + 1) % P.length = i.val + 1 := by
              rw [hval]; exact Nat.mod_eq_of_lt (by rw [hPlen]; omega)
            have e0 : P[idx.val]'idx.isLt = γ[i.val]'(by omega) := by
              rw [hGetEq P idx.isLt (by rw [hPlen]; omega) hval]
              exact hGet_lt i.val (by omega) (by rw [hPlen]; omega)
            have e1 : P[(idx.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) =
                γ[i.val + 1]'(by omega) := by
              rw [hGetEq P _ (by rw [hPlen]; omega) hmod]
              exact hGet_lt (i.val + 1) (by omega) (by rw [hPlen]; omega)
            change edgeCrossInt (P[idx.val]'idx.isLt)
                (P[(idx.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))) x = _
            rw [e0, e1]
          · let idx : Fin P.length := finCongr hPlen.symm (Fin.last K).castSucc.castSucc
            have hval : idx.val = γ.length - 1 := by change K = γ.length - 1; omega
            have hmod : (idx.val + 1) % P.length = K + 1 :=
              Nat.mod_eq_of_lt (by change K + 1 < P.length; rw [hPlen]; omega)
            have e0 : P[idx.val]'idx.isLt = aL' := by
              rw [hGetEq P idx.isLt (by rw [hPlen]; omega) hval]
              exact hGet_lt (γ.length - 1) hL_γ (by rw [hPlen]; omega)
            have e1 : P[(idx.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) = A := by
              rw [hGetEq P _ (by rw [hPlen]; omega) hmod]
              exact hGet_A (by rw [hPlen]; omega)
            change edgeCrossInt (P[idx.val]'idx.isLt)
                (P[(idx.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))) x = _
            rw [e0, e1]
        · let idx : Fin P.length := finCongr hPlen.symm (Fin.last (K + 1)).castSucc
          have hmod : (idx.val + 1) % P.length = K + 2 :=
            Nat.mod_eq_of_lt (by change K + 2 < P.length; rw [hPlen]; omega)
          have e0 : P[idx.val]'idx.isLt = A := hGet_A idx.isLt
          have e1 : P[(idx.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) = B := by
            rw [hGetEq P _ (by rw [hPlen]; omega) hmod]
            exact hGet_B (by rw [hPlen]; omega)
          change edgeCrossInt (P[idx.val]'idx.isLt)
              (P[(idx.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))) x = _
          rw [e0, e1]
      · let idx : Fin P.length := finCongr hPlen.symm (Fin.last (K + 1 + 1))
        have hmod : (idx.val + 1) % P.length = 0 := by
          change (K + 1 + 1 + 1) % P.length = 0
          rw [← hPlen, Nat.mod_self]
        have e0 : P[idx.val]'idx.isLt = B := hGet_B idx.isLt
        have e1 : P[(idx.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) = aR' := by
          rw [hGetEq P _ (by rw [hPlen]; omega) hmod]
          exact hGet_lt 0 h0_γ (by rw [hPlen]; omega)
        change edgeCrossInt (P[idx.val]'idx.isLt)
            (P[(idx.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))) x = _
        rw [e0, e1]

    have hWind_fan : ∀ x : ℝ × ℝ,
        wRay Q_out x = wRay P_in x + (fanSegs'.map (fun s => wRay [c_k, s.1, s.2] x)).sum := by
      intro x
      rw [hwRay_cap C_mm' C_pm' Q_out hQout_def x, hwRay_cap C_mp' C_pp' P_in hPin_def x]
      dsimp only [fanSegs', vboxBdrySegs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      change _ = _ + (wRay [c_k, C_mm', C_pm'] x + (wRay [c_k, C_pm', aR'] x +
        (wRay [c_k, aR', C_pp'] x + (wRay [c_k, C_pp', C_mp'] x +
        (wRay [c_k, C_mp', aL'] x + (wRay [c_k, aL', C_mm'] x + 0))))))
      rw [hwRay_tri, hwRay_tri, hwRay_tri, hwRay_tri, hwRay_tri, hwRay_tri]
      have s1 := hWind.1 c_k C_mm' x
      have s2 := hWind.1 c_k C_pm' x
      have s3 := hWind.1 c_k aR' x
      have s4 := hWind.1 c_k C_pp' x
      have s5 := hWind.1 c_k C_mp' x
      have s6 := hWind.1 c_k aL' x
      have c1 := hWind.1 aL' C_mp' x
      have c2 := hWind.1 C_mp' C_pp' x
      have c3 := hWind.1 C_pp' aR' x
      omega

    have hWind_top : ∀ x : ℝ × ℝ,
        wRay P_in x + wRay [aL', aR', C_pp'] x + wRay [aL', C_pp', C_mp'] x = wRay γ x := by
      intro x
      rw [hwRay_cap C_mp' C_pp' P_in hPin_def x, hwRay_γ x, hwRay_tri, hwRay_tri]
      have s1 := hWind.1 aL' C_pp' x
      have s2 := hWind.1 aL' C_mp' x
      have s3 := hWind.1 C_mp' C_pp' x
      have s4 := hWind.1 C_pp' aR' x
      omega

    have hWind_bot : ∀ x : ℝ × ℝ,
        wRay Q_out x = wRay γ x + wRay [aR', aL', C_mm'] x + wRay [aR', C_mm', C_pm'] x := by
      intro x
      rw [hwRay_cap C_mm' C_pm' Q_out hQout_def x, hwRay_γ x, hwRay_tri, hwRay_tri]
      have s1 := hWind.1 aL' aR' x
      have s2 := hWind.1 aR' C_mm' x
      omega

    
    have hDet_top1 : 0 < det2D (aR' - aL') (C_pp' - aL') := by
      rw [hdet_uv hd aL' aR' C_pp', hu_aL', hu_aR', hu_pp', hv_pp']
      have : (ρ_d - -ρ_d) * (ρ_n - vCoord d aL') - (vCoord d aR' - vCoord d aL') * (ρ_d - -ρ_d) =
          2 * ρ_d * (ρ_n - vCoord d aR') := by ring
      rw [this]; exact mul_pos (mul_pos zero_lt_two hρd) (by linarith)
    have hDet_top2 : 0 < det2D (C_pp' - aL') (C_mp' - aL') := by
      rw [hdet_uv hd aL' C_pp' C_mp', hu_aL', hu_pp', hv_pp', hu_mp', hv_mp']
      have : (ρ_d - -ρ_d) * (ρ_n - vCoord d aL') - (ρ_n - vCoord d aL') * (-ρ_d - -ρ_d) =
          2 * ρ_d * (ρ_n - vCoord d aL') := by ring
      rw [this]; exact mul_pos (mul_pos zero_lt_two hρd) (by linarith)
    have hDet_bot1 : 0 < det2D (aL' - aR') (C_mm' - aR') := by
      rw [hdet_uv hd aR' aL' C_mm', hu_aR', hu_aL', hu_mm', hv_mm']
      have : (-ρ_d - ρ_d) * (-ρ_n - vCoord d aR') - (vCoord d aL' - vCoord d aR') * (-ρ_d - ρ_d) =
          2 * ρ_d * (ρ_n + vCoord d aL') := by ring
      rw [this]; exact mul_pos (mul_pos zero_lt_two hρd) (by linarith)
    have hDet_bot2 : 0 < det2D (C_mm' - aR') (C_pm' - aR') := by
      rw [hdet_uv hd aR' C_mm' C_pm', hu_aR', hu_mm', hv_mm', hu_pm', hv_pm']
      have : (-ρ_d - ρ_d) * (-ρ_n - vCoord d aR') - (-ρ_n - vCoord d aR') * (ρ_d - ρ_d) =
          2 * ρ_d * (ρ_n + vCoord d aR') := by ring
      rw [this]; exact mul_pos (mul_pos zero_lt_two hρd) (by linarith)

    have haR'_Bk : aR' ∈ B_k' :=
      ⟨by change |uCoord d aR'| ≤ ρ_d; rw [hu_aR', abs_of_pos hρd], le_of_lt hv_aR'⟩
    have haL'_Bk : aL' ∈ B_k' :=
      ⟨by change |uCoord d aL'| ≤ ρ_d; rw [hu_aL', abs_neg, abs_of_pos hρd], le_of_lt hv_aL'⟩
    have hCmm'_Bk : C_mm' ∈ B_k' :=
      ⟨by change |uCoord d C_mm'| ≤ ρ_d; rw [hu_mm', abs_neg, abs_of_pos hρd],
       by change |vCoord d C_mm'| ≤ ρ_n; rw [hv_mm', abs_neg, abs_of_pos hρn]⟩
    have hCpm'_Bk : C_pm' ∈ B_k' :=
      ⟨by change |uCoord d C_pm'| ≤ ρ_d; rw [hu_pm', abs_of_pos hρd],
       by change |vCoord d C_pm'| ≤ ρ_n; rw [hv_pm', abs_neg, abs_of_pos hρn]⟩
    have hCpp'_Bk : C_pp' ∈ B_k' :=
      ⟨by change |uCoord d C_pp'| ≤ ρ_d; rw [hu_pp', abs_of_pos hρd],
       by change |vCoord d C_pp'| ≤ ρ_n; rw [hv_pp', abs_of_pos hρn]⟩
    have hCmp'_Bk : C_mp' ∈ B_k' :=
      ⟨by change |uCoord d C_mp'| ≤ ρ_d; rw [hu_mp', abs_neg, abs_of_pos hρd],
       by change |vCoord d C_mp'| ≤ ρ_n; rw [hv_mp', abs_of_pos hρn]⟩

    have hTriSubBk : ∀ (A B C : ℝ × ℝ), A ∈ B_k' → B ∈ B_k' → C ∈ B_k' →
        triHull2D (A, B, C) ⊆ B_k' := by
      intro A B C hA hB hC
      refine convexHull_min ?_ (hRotRect_conv d)
      rintro p (rfl | rfl | rfl)
      · exact hA
      · exact hB
      · exact hC

    have hWindOutsideBk : ∀ z : ℝ × ℝ, z ∉ B_k' →
        wRay P_in z = wRay γ z ∧ wRay Q_out z = wRay γ z := by
      intro z hz
      have h0_t1 : wRay [aL', aR', C_pp'] z = 0 :=
        (hWind.2.2.2.2.1 aL' aR' C_pp' 1 (Or.inl rfl) (by simpa using hDet_top1)).1 z
          (fun h => hz (hTriSubBk aL' aR' C_pp' haL'_Bk haR'_Bk hCpp'_Bk h))
      have h0_t2 : wRay [aL', C_pp', C_mp'] z = 0 :=
        (hWind.2.2.2.2.1 aL' C_pp' C_mp' 1 (Or.inl rfl) (by simpa using hDet_top2)).1 z
          (fun h => hz (hTriSubBk aL' C_pp' C_mp' haL'_Bk hCpp'_Bk hCmp'_Bk h))
      have h0_b1 : wRay [aR', aL', C_mm'] z = 0 :=
        (hWind.2.2.2.2.1 aR' aL' C_mm' 1 (Or.inl rfl) (by simpa using hDet_bot1)).1 z
          (fun h => hz (hTriSubBk aR' aL' C_mm' haR'_Bk haL'_Bk hCmm'_Bk h))
      have h0_b2 : wRay [aR', C_mm', C_pm'] z = 0 :=
        (hWind.2.2.2.2.1 aR' C_mm' C_pm' 1 (Or.inl rfl) (by simpa using hDet_bot2)).1 z
          (fun h => hz (hTriSubBk aR' C_mm' C_pm' haR'_Bk hCmm'_Bk hCpm'_Bk h))
      have ht := hWind_top z
      have hb := hWind_bot z
      omega

    
    have hBallStep : ∀ (p₀ v : ℝ × ℝ) (r δ : ℝ), 0 < r → 0 < δ →
        δ ≤ r / (2 * (‖v‖ + 1)) →
        p₀ + δ • v ∈ Metric.ball p₀ r ∧ p₀ - δ • v ∈ Metric.ball p₀ r := by
      intro p₀ v r δ hr hδ hδ_le
      have hden : 0 < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
      have hprod : δ * (2 * (‖v‖ + 1)) ≤ r := (le_div_iff₀ hden).mp hδ_le
      have h1 : δ * ‖v‖ ≤ δ * (‖v‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ)
      have hpos_v1 : 0 < δ * (‖v‖ + 1) := mul_pos hδ (by linarith [norm_nonneg v])
      have hlt_r : δ * ‖v‖ < r := by linarith
      refine ⟨Metric.mem_ball.mpr ?_, Metric.mem_ball.mpr ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hδ)]
        exact hlt_r
      · have hsub : p₀ - δ • v - p₀ = -(δ • v) := by abel
        rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ)]
        exact hlt_r

    have hCont_u : Continuous (fun p : ℝ × ℝ => |uCoord d p|) :=
      (((continuous_fst.sub continuous_const).mul continuous_const).add
        ((continuous_snd.sub continuous_const).mul continuous_const)).abs
    have hCont_v : Continuous (fun p : ℝ × ℝ => |vCoord d p|) :=
      (((continuous_fst.sub continuous_const).mul continuous_const).add
        ((continuous_snd.sub continuous_const).mul continuous_const)).abs
    have hClosed_Bk' : IsClosed B_k' := by
      have hEq : B_k' = {p : ℝ × ℝ | |uCoord d p| ≤ ρ_d} ∩ {p : ℝ × ℝ | |vCoord d p| ≤ ρ_n} := rfl
      rw [hEq]
      exact (isClosed_le hCont_u continuous_const).inter (isClosed_le hCont_v continuous_const)
    have hOpen_Bk'_open : IsOpen B_k_open' := by
      have hEq : B_k_open' = {p : ℝ × ℝ | |uCoord d p| < ρ_d} ∩ {p : ℝ × ℝ | |vCoord d p| < ρ_n} := rfl
      rw [hEq]
      exact (isOpen_lt hCont_u continuous_const).inter (isOpen_lt hCont_v continuous_const)

    have h1_γ : 1 < γ.length := by omega
    let p₁ := γ[1]'h1_γ
    let m₀ : ℝ × ℝ := (1 / 2 : ℝ) • aR' + (1 / 2 : ℝ) • p₁
    have hm₀_seg : m₀ ∈ segment ℝ aR' p₁ :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm₀_ne_aR : m₀ ≠ aR' := by
      intro heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only [m₀, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      have hp1_eq : p₁ = aR' := by ext <;> linarith
      have hne0 := hSimp_γ.2.1 ⟨0, h0_γ⟩
      dsimp only at hne0
      have hm01 : (0 + 1) % γ.length = 1 := Nat.mod_eq_of_lt h1_γ
      rw [hGetEq γ (Nat.mod_lt 1 h0_γ) h1_γ hm01] at hne0
      exact hne0 hp1_eq.symm
    have hm₀_ne_aL : m₀ ≠ aL' := by
      intro heq
      have hadj := hSimp_γ.2.2.1 ⟨γ.length - 1, hL_γ⟩
      dsimp only at hadj
      have hm1 : (γ.length - 1 + 1) % γ.length = 0 := by
        rw [show γ.length - 1 + 1 = γ.length by omega, Nat.mod_self]
      have hm2 : (γ.length - 1 + 2) % γ.length = 1 := by
        rw [show γ.length - 1 + 2 = 1 + γ.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h1_γ]
      have eg1 := hGetEq γ (Nat.mod_lt (γ.length - 1 + 1) h0_γ) h0_γ hm1
      have eg2 := hGetEq γ (Nat.mod_lt (γ.length - 1 + 2) h0_γ) h1_γ hm2
      rw [eg1, eg2] at hadj
      have haL_eq_aR : aL' = aR' :=
        hadj ⟨left_mem_segment ℝ aL' aR', heq ▸ hm₀_seg⟩
      have := congrArg (uCoord d) haL_eq_aR
      rw [hu_aL', hu_aR'] at this
      linarith
    have hm₀_out : m₀ ∈ B_k'ᶜ := by
      change m₀ ∉ B_k'
      apply hChain_out m₀
      refine ⟨?_, by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h | h)
        · exact hm₀_ne_aR h
        · exact hm₀_ne_aL h⟩
      simp only [polyChainSet2D, Set.mem_iUnion]
      exact ⟨⟨0, by omega⟩, hm₀_seg⟩
    obtain ⟨r_B, hr_B_pos, hr_B_sub⟩ :=
      Metric.isOpen_iff.mp hClosed_Bk'.isOpen_compl m₀ hm₀_out

    have hEdge0_eq : ∀ (P : List (ℝ × ℝ)), P = γ ++ [C_mp', C_pp'] ∨ P = γ ++ [C_mm', C_pm'] →
        ∀ (h0P : 0 < P.length),
          P[0]'h0P = aR' ∧ P[(0 + 1) % P.length]'(Nat.mod_lt _ h0P) = p₁ := by
      intro P hP h0P
      have h1P : 1 < P.length := by
        rcases hP with rfl | rfl <;> simp
      have hm : (0 + 1) % P.length = 1 := Nat.mod_eq_of_lt h1P
      rw [hGetEq P (Nat.mod_lt (0 + 1) h0P) h1P hm]
      rcases hP with rfl | rfl <;>
        exact ⟨List.getElem_append_left h0_γ, List.getElem_append_left h1_γ⟩

    have hz₁_exists : ∃ z₁ : ℝ × ℝ, z₁ ∉ polyEdgeSet2D P_in ∧ wRay P_in z₁ = 1 := by
      have h0P : 0 < P_in.length := by rw [hPin_len]; omega
      obtain ⟨he0, he1⟩ := hEdge0_eq P_in (Or.inl hPin_def) h0P
      obtain ⟨δ₀, hδ₀, hJump⟩ := hWind.2.2.2.1 P_in hSimp_Pin ⟨0, h0P⟩
      dsimp only at hJump
      rw [he0, he1] at hJump
      let nL₀ : ℝ × ℝ := (-(p₁.2 - aR'.2), p₁.1 - aR'.1)
      let δ : ℝ := min (δ₀ / 2) (r_B / (2 * (‖nL₀‖ + 1)))
      have hden : 0 < 2 * (‖nL₀‖ + 1) := by linarith [norm_nonneg nL₀]
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hr_B_pos hden)
      have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      obtain ⟨hzp_ed, hzm_ed, hdiff⟩ := hJump δ hδ_pos hδ_lt
      change wRay P_in (m₀ + δ • nL₀) - wRay P_in (m₀ - δ • nL₀) = 1 at hdiff
      obtain ⟨hzp_ball, hzm_ball⟩ := hBallStep m₀ nL₀ r_B δ hr_B_pos hδ_pos (min_le_right _ _)
      have hzp_out : m₀ + δ • nL₀ ∉ B_k' := hr_B_sub hzp_ball
      have hzm_out : m₀ - δ • nL₀ ∉ B_k' := hr_B_sub hzm_ball
      have hwp := (hWindOutsideBk _ hzp_out).1
      have hwm := (hWindOutsideBk _ hzm_out).1
      have hccw_p := hCCW_γ (m₀ + δ • nL₀)
      have hccw_m := hCCW_γ (m₀ - δ • nL₀)
      exact ⟨m₀ + δ • nL₀, hzp_ed, by omega⟩

    have hz₂_exists : ∃ z₂ : ℝ × ℝ, z₂ ∉ polyEdgeSet2D Q_out ∧ wRay Q_out z₂ = 1 := by
      have h0Q : 0 < Q_out.length := by rw [hQout_len]; omega
      obtain ⟨he0, he1⟩ := hEdge0_eq Q_out (Or.inr hQout_def) h0Q
      obtain ⟨δ₀, hδ₀, hJump⟩ := hWind.2.2.2.1 Q_out hSimp_Qout ⟨0, h0Q⟩
      dsimp only at hJump
      rw [he0, he1] at hJump
      let nL₀ : ℝ × ℝ := (-(p₁.2 - aR'.2), p₁.1 - aR'.1)
      let δ : ℝ := min (δ₀ / 2) (r_B / (2 * (‖nL₀‖ + 1)))
      have hden : 0 < 2 * (‖nL₀‖ + 1) := by linarith [norm_nonneg nL₀]
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hr_B_pos hden)
      have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      obtain ⟨hzp_ed, _, hdiff⟩ := hJump δ hδ_pos hδ_lt
      change wRay Q_out (m₀ + δ • nL₀) - wRay Q_out (m₀ - δ • nL₀) = 1 at hdiff
      obtain ⟨hzp_ball, hzm_ball⟩ := hBallStep m₀ nL₀ r_B δ hr_B_pos hδ_pos (min_le_right _ _)
      have hwp := (hWindOutsideBk _ (hr_B_sub hzp_ball)).2
      have hwm := (hWindOutsideBk _ (hr_B_sub hzm_ball)).2
      have hccw_p := hCCW_γ (m₀ + δ • nL₀)
      have hccw_m := hCCW_γ (m₀ - δ • nL₀)
      exact ⟨m₀ + δ • nL₀, hzp_ed, by omega⟩

    obtain ⟨z₂, hz₂_ed, hz₂_w⟩ := hz₂_exists
    obtain ⟨ε_out, tris_out, hPT_out, _⟩ := hPoly2D.1 Q_out hSimp_Qout
    have hε_out_one : ε_out = 1 := by
      have h1 := hPT_out.1
      have h2 := (hPT_out.2.2.2.2.1 z₂ hz₂_ed).2
      omega

    
    let g_fn : ℝ × ℝ → ℝ := fun p => det2D (aR' - aL') (p - aL')
    have hg_aff2 : ∀ {a b : ℝ}, a + b = 1 → ∀ p q : ℝ × ℝ,
        g_fn (a • p + b • q) = a * g_fn p + b * g_fn q := by
      intro a b hab p q
      have ha : a = 1 - b := by linarith
      subst ha
      dsimp only [g_fn, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hg_aff3 : ∀ {a b c : ℝ}, a + b + c = 1 → ∀ p q r : ℝ × ℝ,
        g_fn (a • p + b • q + c • r) = a * g_fn p + b * g_fn q + c * g_fn r := by
      intro a b c habc p q r
      have ha : a = 1 - b - c := by linarith
      subst ha
      dsimp only [g_fn, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hg_aL : g_fn aL' = 0 := by simp [g_fn, det2D]
    have hg_aR : g_fn aR' = 0 := by dsimp only [g_fn, det2D]; ring

    let H_pos : Set (ℝ × ℝ) := {p ∈ B_k_open' | 0 < g_fn p}
    have hConv_Hpos : Convex ℝ H_pos := by
      intro p hp q hq a b ha hb hab
      refine ⟨hOpenRotRect_conv d hp.1 hq.1 ha hb hab, ?_⟩
      change 0 < g_fn (a • p + b • q)
      rw [hg_aff2 hab]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith [hq.2]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hp.2)
          (mul_nonneg hb (le_of_lt hq.2))

    have hBkOpen_disj_chain : ∀ (i : ℕ) (hi : i < γ.length - 1),
        Disjoint B_k_open' (segment ℝ (γ[i]'(by omega)) (γ[i + 1]'(by omega))) := by
      intro i hi
      rw [Set.disjoint_left]
      intro p hp_open hp_seg
      have hp_Bk : p ∈ B_k' := ⟨le_of_lt hp_open.1, le_of_lt hp_open.2⟩
      have hp_chain : p ∈ polyChainSet2D γ := by
        simp only [polyChainSet2D, Set.mem_iUnion]
        exact ⟨⟨i, hi⟩, hp_seg⟩
      by_cases hp_end : p = aR' ∨ p = aL'
      · rcases hp_end with rfl | rfl
        · have := hp_open.1; change |uCoord d aR'| < ρ_d at this
          rw [hu_aR', abs_of_pos hρd] at this; linarith
        · have := hp_open.1; change |uCoord d aL'| < ρ_d at this
          rw [hu_aL', abs_neg, abs_of_pos hρd] at this; linarith
      · rcases not_or.mp hp_end with ⟨hneR, hneL⟩
        exact hChain_out p ⟨hp_chain, by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro (h | h)
          · exact hneR h
          · exact hneL h⟩ hp_Bk

    have hDisj_Hpos_γ : Disjoint H_pos (polyEdgeSet2D γ) := by
      rw [Set.disjoint_left]
      intro p hp hp_ed
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hp_ed
      rcases hp_ed with ⟨⟨iv, hiv⟩, hp_seg⟩
      dsimp only at hp_seg
      by_cases hi_lt : iv < γ.length - 1
      · have hm : (iv + 1) % γ.length = iv + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hGetEq γ (Nat.mod_lt (iv + 1) h0_γ) (by omega) hm] at hp_seg
        exact Set.disjoint_left.mp (hBkOpen_disj_chain iv hi_lt) hp.1 hp_seg
      · have hi_eq : iv = γ.length - 1 := by omega
        have hm : (iv + 1) % γ.length = 0 := by
          rw [hi_eq, show γ.length - 1 + 1 = γ.length by omega, Nat.mod_self]
        have ea := hGetEq γ hiv hL_γ hi_eq
        have eb := hGetEq γ (Nat.mod_lt (iv + 1) h0_γ) h0_γ hm
        rw [ea, eb] at hp_seg
        rcases hp_seg with ⟨a, b, _, _, hab, rfl⟩
        have hgp : g_fn (a • aL' + b • aR') = 0 := by
          rw [hg_aff2 hab, hg_aL, hg_aR]; ring
        have := hp.2; change 0 < g_fn (a • aL' + b • aR') at this
        linarith

    let mid_LR : ℝ × ℝ := (1 / 2 : ℝ) • aL' + (1 / 2 : ℝ) • aR'
    have hmid_open : mid_LR ∈ B_k_open' := by
      have hu_m : uCoord d mid_LR = 0 := by
        rw [hu_aff2 d (by norm_num) aL' aR', hu_aL', hu_aR']; ring
      have hv_m : vCoord d mid_LR = (1 / 2 : ℝ) * vCoord d aL' + (1 / 2 : ℝ) * vCoord d aR' :=
        hv_aff2 d (by norm_num) aL' aR'
      refine ⟨?_, abs_lt.mpr ⟨?_, ?_⟩⟩
      · change |uCoord d mid_LR| < ρ_d; rw [hu_m, abs_zero]; exact hρd
      · change -ρ_n < vCoord d mid_LR; rw [hv_m]; linarith
      · change vCoord d mid_LR < ρ_n; rw [hv_m]; linarith
    obtain ⟨r_M, hr_M_pos, hr_M_sub⟩ := Metric.isOpen_iff.mp hOpen_Bk'_open mid_LR hmid_open

    have hwRay_Hpos : ∀ p ∈ H_pos, wRay γ p = 1 := by
      obtain ⟨δ₁, hδ₁, hJumpL⟩ := hWind.2.2.2.1 γ hSimp_γ ⟨γ.length - 1, hL_γ⟩
      dsimp only at hJumpL
      have hm_end : (γ.length - 1 + 1) % γ.length = 0 := by
        rw [show γ.length - 1 + 1 = γ.length by omega, Nat.mod_self]
      rw [hGetEq γ (Nat.mod_lt (γ.length - 1 + 1) h0_γ) h0_γ hm_end] at hJumpL
      let nL_c : ℝ × ℝ := (-(aR'.2 - aL'.2), aR'.1 - aL'.1)
      let δ : ℝ := min (δ₁ / 2) (r_M / (2 * (‖nL_c‖ + 1)))
      have hden : 0 < 2 * (‖nL_c‖ + 1) := by linarith [norm_nonneg nL_c]
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hr_M_pos hden)
      have hδ_lt : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      obtain ⟨hwp_ed, _, hdiff⟩ := hJumpL δ hδ_pos hδ_lt
      change wRay γ (mid_LR + δ • nL_c) - wRay γ (mid_LR - δ • nL_c) = 1 at hdiff
      obtain ⟨hwp_ball, _⟩ := hBallStep mid_LR nL_c r_M δ hr_M_pos hδ_pos (min_le_right _ _)
      have hSLR_pos : 0 < (aR'.1 - aL'.1) ^ 2 + (aR'.2 - aL'.2) ^ 2 := by
        by_cases hx : aR'.1 - aL'.1 = 0
        · have hy : aR'.2 - aL'.2 ≠ 0 := by
            intro hy0
            have ha_eq : aR' = aL' := by ext <;> linarith
            have := congrArg (uCoord d) ha_eq
            rw [hu_aR', hu_aL'] at this; linarith
          have hpos2 : 0 < (aR'.2 - aL'.2) ^ 2 := sq_pos_of_ne_zero hy
          linarith [sq_nonneg (aR'.1 - aL'.1)]
        · have hpos1 : 0 < (aR'.1 - aL'.1) ^ 2 := sq_pos_of_ne_zero hx
          linarith [sq_nonneg (aR'.2 - aL'.2)]
      have hg_wp : 0 < g_fn (mid_LR + δ • nL_c) := by
        have hEq : g_fn (mid_LR + δ • nL_c) = δ * ((aR'.1 - aL'.1) ^ 2 + (aR'.2 - aL'.2) ^ 2) := by
          dsimp only [g_fn, mid_LR, nL_c, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
            Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hEq]; exact mul_pos hδ_pos hSLR_pos
      have hwp_Hpos : mid_LR + δ • nL_c ∈ H_pos := ⟨hr_M_sub hwp_ball, hg_wp⟩
      have hccw_p := hCCW_γ (mid_LR + δ • nL_c)
      have hccw_m := hCCW_γ (mid_LR - δ • nL_c)
      have hwp_one : wRay γ (mid_LR + δ • nL_c) = 1 := by omega
      intro p hp
      rw [hWind.2.2.1 γ hSimp_γ.1 H_pos hConv_Hpos.isPreconnected hDisj_Hpos_γ
        p hp (mid_LR + δ • nL_c) hwp_Hpos]
      exact hwp_one

    let c_top : ℝ × ℝ := (1 / 3 : ℝ) • aL' + (1 / 3 : ℝ) • aR' + (1 / 3 : ℝ) • C_pp'
    have hctop_open : c_top ∈ B_k_open' := by
      have hu_c : uCoord d c_top = ρ_d / 3 := by
        rw [hu_aff3 d (by norm_num) aL' aR' C_pp', hu_aL', hu_aR', hu_pp']; ring
      have hv_c : vCoord d c_top = (vCoord d aL' + vCoord d aR' + ρ_n) / 3 := by
        rw [hv_aff3 d (by norm_num) aL' aR' C_pp', hv_pp']; ring
      refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
      · change -ρ_d < uCoord d c_top; rw [hu_c]; linarith
      · change uCoord d c_top < ρ_d; rw [hu_c]; linarith
      · change -ρ_n < vCoord d c_top; rw [hv_c]; linarith
      · change vCoord d c_top < ρ_n; rw [hv_c]; linarith
    have hg_ctop : 0 < g_fn c_top := by
      have hEq : g_fn c_top = (1 / 3 : ℝ) * det2D (aR' - aL') (C_pp' - aL') := by
        rw [hg_aff3 (by norm_num) aL' aR' C_pp', hg_aL, hg_aR]
        dsimp only [g_fn]; ring
      rw [hEq]; linarith [hDet_top1]
    have hg_mm : g_fn C_mm' ≤ 0 := by
      dsimp only [g_fn]
      rw [hdet_uv hd aL' aR' C_mm', hu_aL', hu_aR', hu_mm', hv_mm']
      have : (ρ_d - -ρ_d) * (-ρ_n - vCoord d aL') - (vCoord d aR' - vCoord d aL') * (-ρ_d - -ρ_d) =
          -(2 * ρ_d * (ρ_n + vCoord d aL')) := by ring
      rw [this]
      have hpos : 0 < 2 * ρ_d * (ρ_n + vCoord d aL') :=
        mul_pos (mul_pos zero_lt_two hρd) (by linarith)
      linarith
    have hg_pm : g_fn C_pm' ≤ 0 := by
      dsimp only [g_fn]
      rw [hdet_uv hd aL' aR' C_pm', hu_aL', hu_aR', hu_pm', hv_pm']
      have : (ρ_d - -ρ_d) * (-ρ_n - vCoord d aL') - (vCoord d aR' - vCoord d aL') * (ρ_d - -ρ_d) =
          -(2 * ρ_d * (ρ_n + vCoord d aR')) := by ring
      rw [this]
      have hpos : 0 < 2 * ρ_d * (ρ_n + vCoord d aR') :=
        mul_pos (mul_pos zero_lt_two hρd) (by linarith)
      linarith
    have hHle0_conv : Convex ℝ {p : ℝ × ℝ | g_fn p ≤ 0} := by
      intro p hp q hq a b ha hb hab
      change g_fn (a • p + b • q) ≤ 0
      rw [hg_aff2 hab]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hp) (mul_nonpos_of_nonneg_of_nonpos hb hq)
    have hctop_not_bot1 : c_top ∉ triHull2D (aR', aL', C_mm') := by
      intro hmem
      have hle : g_fn c_top ≤ 0 := convexHull_min (by
        rintro p (rfl | rfl | rfl)
        · exact le_of_eq hg_aR
        · exact le_of_eq hg_aL
        · exact hg_mm) hHle0_conv hmem
      linarith
    have hctop_not_bot2 : c_top ∉ triHull2D (aR', C_mm', C_pm') := by
      intro hmem
      have hle : g_fn c_top ≤ 0 := convexHull_min (by
        rintro p (rfl | rfl | rfl)
        · exact le_of_eq hg_aR
        · exact hg_mm
        · exact hg_pm) hHle0_conv hmem
      linarith
    have hwRay_Qout_ctop : wRay Q_out c_top = 1 := by
      have hb := hWind_bot c_top
      have hγ_c : wRay γ c_top = 1 := hwRay_Hpos c_top ⟨hctop_open, hg_ctop⟩
      have hb1 : wRay [aR', aL', C_mm'] c_top = 0 :=
        (hWind.2.2.2.2.1 aR' aL' C_mm' 1 (Or.inl rfl) (by simpa using hDet_bot1)).1 c_top hctop_not_bot1
      have hb2 : wRay [aR', C_mm', C_pm'] c_top = 0 :=
        (hWind.2.2.2.2.1 aR' C_mm' C_pm' 1 (Or.inl rfl) (by simpa using hDet_bot2)).1 c_top hctop_not_bot2
      omega

    
    have hCapEdges_char : ∀ (A B : ℝ × ℝ) (P : List (ℝ × ℝ)),
        P = γ ++ [A, B] →
        ∀ (rv : ℕ) (hrv : rv < P.length),
          let u := P[rv]'hrv
          let v := P[(rv + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrv))
          (rv < K ∧ ∃ hr_ch : rv < K, u = γ[rv]'(by omega) ∧ v = γ[rv + 1]'(by omega)) ∨
          (rv = K ∧ u = aL' ∧ v = A) ∨
          (rv = K + 1 ∧ u = A ∧ v = B) ∨
          (rv = K + 2 ∧ u = B ∧ v = aR') := by
      intro A B P hP rv hrv
      have hPlen : P.length = K + 3 := by rw [hP]; simp [hM_eq]
      have hGet_lt : ∀ (r : ℕ) (hr : r < γ.length) (hrP : r < P.length), P[r]'hrP = γ[r]'hr := by
        intro r hr hrP; subst hP; exact List.getElem_append_left hr
      have hGet_A : ∀ (hrP : K + 1 < P.length), P[K + 1]'hrP = A := by
        intro hrP; subst hP; rw [List.getElem_append_right (by omega)]
        have : K + 1 - γ.length = 0 := by omega
        simp [this]
      have hGet_B : ∀ (hrP : K + 2 < P.length), P[K + 2]'hrP = B := by
        intro hrP; subst hP; rw [List.getElem_append_right (by omega)]
        have : K + 2 - γ.length = 1 := by omega
        simp [this]
      by_cases hlt : rv < K
      · refine Or.inl ⟨hlt, hlt, hGet_lt rv (by omega) hrv, ?_⟩
        have hm : (rv + 1) % P.length = rv + 1 := Nat.mod_eq_of_lt (by rw [hPlen]; omega)
        rw [hGetEq P _ (by rw [hPlen]; omega) hm]
        exact hGet_lt (rv + 1) (by omega) (by rw [hPlen]; omega)
      · have hcases : rv = K ∨ rv = K + 1 ∨ rv = K + 2 := by rw [hPlen] at hrv; omega
        rcases hcases with heq | heq | heq
        · right; left; refine ⟨heq, ?_, ?_⟩
          · rw [hGetEq P hrv (by rw [hPlen]; omega) heq]
            exact hGet_lt (γ.length - 1) hL_γ (by rw [hPlen]; omega)
          · have hm : (rv + 1) % P.length = K + 1 := by
              rw [heq]; exact Nat.mod_eq_of_lt (by rw [hPlen]; omega)
            rw [hGetEq P _ (by rw [hPlen]; omega) hm]
            exact hGet_A (by rw [hPlen]; omega)
        · right; right; left; refine ⟨heq, ?_, ?_⟩
          · rw [hGetEq P hrv (by rw [hPlen]; omega) heq]
            exact hGet_A (by rw [hPlen]; omega)
          · have hm : (rv + 1) % P.length = K + 2 := by
              rw [heq]; exact Nat.mod_eq_of_lt (by rw [hPlen]; omega)
            rw [hGetEq P _ (by rw [hPlen]; omega) hm]
            exact hGet_B (by rw [hPlen]; omega)
        · right; right; right; refine ⟨heq, ?_, ?_⟩
          · rw [hGetEq P hrv (by rw [hPlen]; omega) heq]
            exact hGet_B (by rw [hPlen]; omega)
          · have hm : (rv + 1) % P.length = 0 := by
              rw [heq, hPlen, show K + 2 + 1 = K + 3 by omega, Nat.mod_self]
            rw [hGetEq P _ (by rw [hPlen]; omega) hm]
            exact hGet_lt 0 h0_γ (by rw [hPlen]; omega)

    have hDisj_BkOpen_Qout : Disjoint B_k_open' (polyEdgeSet2D Q_out) := by
      rw [Set.disjoint_left]
      intro p hp_open hp_ed
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hp_ed
      rcases hp_ed with ⟨⟨rv, hrv⟩, hp_seg⟩
      dsimp only at hp_seg
      rcases hCapEdges_char C_mm' C_pm' Q_out hQout_def rv hrv with
        ⟨_, hr_ch, hu, hv⟩ | ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩
      · rw [hu, hv] at hp_seg
        exact Set.disjoint_left.mp (hBkOpen_disj_chain rv hr_ch) hp_open hp_seg
      · rw [hu, hv] at hp_seg
        rcases hp_seg with ⟨a, b, _, _, hab, rfl⟩
        have hu_p : uCoord d (a • aL' + b • C_mm') = -ρ_d := by
          rw [hu_aff2 d hab, hu_aL', hu_mm']; linear_combination -ρ_d * hab
        have := (abs_lt.mp hp_open.1).1; change -ρ_d < uCoord d (a • aL' + b • C_mm') at this; linarith
      · rw [hu, hv] at hp_seg
        rcases hp_seg with ⟨a, b, _, _, hab, rfl⟩
        have hv_p : vCoord d (a • C_mm' + b • C_pm') = -ρ_n := by
          rw [hv_aff2 d hab, hv_mm', hv_pm']; linear_combination -ρ_n * hab
        have := (abs_lt.mp hp_open.2).1; change -ρ_n < vCoord d (a • C_mm' + b • C_pm') at this; linarith
      · rw [hu, hv] at hp_seg
        rcases hp_seg with ⟨a, b, _, _, hab, rfl⟩
        have hu_p : uCoord d (a • C_pm' + b • aR') = ρ_d := by
          rw [hu_aff2 d hab, hu_pm', hu_aR']; linear_combination ρ_d * hab
        have := (abs_lt.mp hp_open.1).2; change uCoord d (a • C_pm' + b • aR') < ρ_d at this; linarith

    have hBkOpen_in_conv : B_k_open' ⊆ convexHull ℝ {v : ℝ × ℝ | v ∈ Q_out} := by
      intro p hp_open
      have hp_not_ed : p ∉ polyEdgeSet2D Q_out :=
        Set.disjoint_left.mp hDisj_BkOpen_Qout hp_open
      have hw_p : wRay Q_out p = 1 := by
        rw [hWind.2.2.1 Q_out hSimp_Qout.1 B_k_open'
          (hOpenRotRect_conv d).isPreconnected hDisj_BkOpen_Qout p hp_open c_top hctop_open]
        exact hwRay_Qout_ctop
      have hp_D : p ∈ ⋃ t ∈ tris_out, triHull2D t :=
        (hPT_out.2.2.2.2.1 p hp_not_ed).1.mpr (by rw [hε_out_one]; exact hw_p)
      simp only [Set.mem_iUnion] at hp_D
      rcases hp_D with ⟨t, ht, hp_t⟩
      obtain ⟨ht1, ht2, ht3, _⟩ := hPT_out.2.1 t ht
      refine convexHull_mono ?_ hp_t
      rintro q (rfl | rfl | rfl)
      · exact ht1
      · exact ht2
      · exact ht3

    
    have hPinEdgeBk_char : ∀ z ∈ polyEdgeSet2D P_in, z ∈ B_k' →
        z = aR' ∨ z = aL' ∨
        (uCoord d z = -ρ_d ∧ vCoord d aL' ≤ vCoord d z) ∨
        vCoord d z = ρ_n ∨
        (uCoord d z = ρ_d ∧ vCoord d aR' ≤ vCoord d z) := by
      intro z hz_ed hz_Bk
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hz_ed
      rcases hz_ed with ⟨⟨kv, hkv⟩, hz_seg⟩
      dsimp only at hz_seg
      rcases hCapEdges_char C_mp' C_pp' P_in hPin_def kv hkv with
        ⟨_, hk_ch, hu, hv⟩ | ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩
      · rw [hu, hv] at hz_seg
        have hz_chain : z ∈ polyChainSet2D γ := by
          simp only [polyChainSet2D, Set.mem_iUnion]
          exact ⟨⟨kv, hk_ch⟩, hz_seg⟩
        by_contra hnot
        have hneR : z ≠ aR' := fun h => hnot (Or.inl h)
        have hneL : z ≠ aL' := fun h => hnot (Or.inr (Or.inl h))
        exact hChain_out z ⟨hz_chain, by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro (h | h)
          · exact hneR h
          · exact hneL h⟩ hz_Bk
      · rw [hu, hv] at hz_seg
        rcases hz_seg with ⟨a, b, ha, hb, hab, rfl⟩
        refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
        · rw [hu_aff2 d hab, hu_aL', hu_mp']; linear_combination -ρ_d * hab
        · rw [hv_aff2 d hab, hv_mp']
          have h1 : b * vCoord d aL' ≤ b * ρ_n := mul_le_mul_of_nonneg_left (le_of_lt hvL_hi') hb
          have h2 : a * vCoord d aL' + b * vCoord d aL' = vCoord d aL' := by
            linear_combination vCoord d aL' * hab
          linarith
      · rw [hu, hv] at hz_seg
        rcases hz_seg with ⟨a, b, _, _, hab, rfl⟩
        refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        rw [hv_aff2 d hab, hv_mp', hv_pp']; linear_combination ρ_n * hab
      · rw [hu, hv] at hz_seg
        rcases hz_seg with ⟨a, b, ha, _, hab, rfl⟩
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)))
        · rw [hu_aff2 d hab, hu_pp', hu_aR']; linear_combination ρ_d * hab
        · rw [hv_aff2 d hab, hv_pp']
          have h1 : a * vCoord d aR' ≤ a * ρ_n := mul_le_mul_of_nonneg_left (le_of_lt hvR_hi') ha
          have h2 : a * vCoord d aR' + b * vCoord d aR' = vCoord d aR' := by
            linear_combination vCoord d aR' * hab
          linarith

    have hPinEdge_v_gt : ∀ z ∈ polyEdgeSet2D P_in, z ∈ B_k' → -ρ_n < vCoord d z := by
      intro z hz_ed hz_Bk
      rcases hPinEdgeBk_char z hz_ed hz_Bk with rfl | rfl | ⟨_, hv⟩ | hv | ⟨_, hv⟩
      · exact hvR_lo'
      · exact hvL_lo'
      · linarith
      · linarith
      · linarith

    have hVertMem : ∀ w ∈ Q_out, w ∈ polyEdgeSet2D P_in → w ∈ P_in := by
      intro w hwQ hw_ed
      rw [hQout_def] at hwQ
      rcases List.mem_append.mp hwQ with hw_γ | hw_cap
      · rw [hPin_def]; exact List.mem_append_left _ hw_γ
      · exfalso
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_cap
        rcases hw_cap with rfl | rfl
        · have := hPinEdge_v_gt C_mm' hw_ed hCmm'_Bk; rw [hv_mm'] at this; linarith
        · have := hPinEdge_v_gt C_pm' hw_ed hCpm'_Bk; rw [hv_pm'] at this; linarith

    have haR'_in_Pin : aR' ∈ P_in := by
      rw [hPin_def]; exact List.mem_append_left _ (List.getElem_mem _)
    have haL'_in_Pin : aL' ∈ P_in := by
      rw [hPin_def]; exact List.mem_append_left _ (List.getElem_mem _)

    have hInter_Qout : ∀ m : Fin Q_out.length,
        let u := Q_out[m.val]'m.isLt
        let v := Q_out[(m.val + 1) % Q_out.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))
        ∀ z ∈ polyEdgeSet2D P_in ∩ segment ℝ u v,
          (z ∈ P_in ∧ z ∈ ({u, v} : Set (ℝ × ℝ))) ∨
          ∃ k : Fin P_in.length,
            segment ℝ u v =
              segment ℝ (P_in[k.val]'k.isLt)
                (P_in[(k.val + 1) % P_in.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
      rintro ⟨mv, hmv⟩
      dsimp only
      rintro z ⟨hz_ed, hz_seg⟩
      rcases hCapEdges_char C_mm' C_pm' Q_out hQout_def mv hmv with
        ⟨hm_lt, _, hu, hv⟩ | ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩
      · right
        have hmP : mv < P_in.length := by rw [hPin_len]; omega
        rcases hCapEdges_char C_mp' C_pp' P_in hPin_def mv hmP with
          ⟨_, _, huP, hvP⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · refine ⟨⟨mv, hmP⟩, ?_⟩
          dsimp only
          rw [hu, hv, huP, hvP]
        · omega
        · omega
        · omega
      · 
        left
        rw [hu, hv] at hz_seg ⊢
        rcases hz_seg with ⟨a, b, ha, hb, hab, hseg_eq⟩
        have hz_Bk : z ∈ B_k' := hseg_eq ▸ hRotRect_conv d haL'_Bk hCmm'_Bk ha hb hab
        have hu_z : uCoord d z = -ρ_d := by
          rw [← hseg_eq, hu_aff2 d hab, hu_aL', hu_mm']; linear_combination -ρ_d * hab
        have hv_z : vCoord d z ≤ vCoord d aL' := by
          rw [← hseg_eq, hv_aff2 d hab, hv_mm']
          have h1 : b * (-ρ_n) ≤ b * vCoord d aL' := mul_le_mul_of_nonneg_left (le_of_lt hvL_lo') hb
          have h2 : a * vCoord d aL' + b * vCoord d aL' = vCoord d aL' := by
            linear_combination vCoord d aL' * hab
          linarith
        rcases hPinEdgeBk_char z hz_ed hz_Bk with rfl | rfl | ⟨_, hv_ge⟩ | hv_eq | ⟨hu_eq, _⟩
        · rw [hu_aR'] at hu_z; linarith
        · exact ⟨haL'_in_Pin, Set.mem_insert aL' _⟩
        · have hz_eq : z = aL' := huv_inj hd (hu_z.trans hu_aL'.symm) (le_antisymm hv_z hv_ge)
          rw [hz_eq]; exact ⟨haL'_in_Pin, Set.mem_insert aL' _⟩
        · linarith [hvL_hi']
        · linarith
      · 
        exfalso
        rw [hu, hv] at hz_seg
        rcases hz_seg with ⟨a, b, ha, hb, hab, hseg_eq⟩
        have hz_Bk : z ∈ B_k' := hseg_eq ▸ hRotRect_conv d hCmm'_Bk hCpm'_Bk ha hb hab
        have hv_z : vCoord d z = -ρ_n := by
          rw [← hseg_eq, hv_aff2 d hab, hv_mm', hv_pm']; linear_combination -ρ_n * hab
        have := hPinEdge_v_gt z hz_ed hz_Bk
        linarith
      · 
        left
        rw [hu, hv] at hz_seg ⊢
        rcases hz_seg with ⟨a, b, ha, hb, hab, hseg_eq⟩
        have hz_Bk : z ∈ B_k' := hseg_eq ▸ hRotRect_conv d hCpm'_Bk haR'_Bk ha hb hab
        have hu_z : uCoord d z = ρ_d := by
          rw [← hseg_eq, hu_aff2 d hab, hu_pm', hu_aR']; linear_combination ρ_d * hab
        have hv_z : vCoord d z ≤ vCoord d aR' := by
          rw [← hseg_eq, hv_aff2 d hab, hv_pm']
          have h1 : a * (-ρ_n) ≤ a * vCoord d aR' := mul_le_mul_of_nonneg_left (le_of_lt hvR_lo') ha
          have h2 : a * vCoord d aR' + b * vCoord d aR' = vCoord d aR' := by
            linear_combination vCoord d aR' * hab
          linarith
        rcases hPinEdgeBk_char z hz_ed hz_Bk with rfl | rfl | ⟨hu_eq, _⟩ | hv_eq | ⟨_, hv_ge⟩
        · exact ⟨haR'_in_Pin, Set.mem_insert_of_mem _ rfl⟩
        · rw [hu_aL'] at hu_z; linarith
        · linarith
        · linarith [hvR_hi']
        · have hz_eq : z = aR' := huv_inj hd (hu_z.trans hu_aR'.symm) (le_antisymm hv_z hv_ge)
          rw [hz_eq]; exact ⟨haR'_in_Pin, Set.mem_insert_of_mem _ rfl⟩

    exact ⟨hz₁_exists, hBkOpen_in_conv, hWind_fan, hVertMem, hInter_Qout⟩

  
  
  
  obtain ⟨hB_nodup, hB_in_Bk, hFan_det, hFan_pw, hFan_cov, hFan_bdry, hFan_conf⟩ := hPillar1
  obtain ⟨hβ_nodup, _, ⟨hSimp_βrev, hEd_βrev, hCh_βrev, hWind_βrev⟩, _⟩ := hPillar2A β hSimple

  have hB_bounds : ∀ q ∈ B_verts, |q.1| < R₀ / 2 ∧ |q.2| < R₀ / 2 :=
    fun q hq => hBk_sub q (hB_in_Bk q hq)

  have haR_u' : uCoord d_k aR = ρ_d := haR_u
  have haL_u' : uCoord d_k aL = -ρ_d := haL_u
  have haR_in_Bk₀ : aR ∈ B_k :=
    ⟨by change |uCoord d_k aR| ≤ ρ_d; rw [haR_u', abs_of_pos hρd], le_of_lt haR_v⟩
  have haL_in_Bk₀ : aL ∈ B_k :=
    ⟨by change |uCoord d_k aL| ≤ ρ_d; rw [haL_u', abs_neg, abs_of_pos hρd], le_of_lt haL_v⟩

  have hβ_disj_and_bounds :
      (∀ p ∈ β, ∀ q ∈ B_verts, p ≠ q) ∧
      (∀ p ∈ β, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) := by
    have hEndNotInB : ∀ p : ℝ × ℝ,
        (uCoord d_k p = ρ_d ∨ uCoord d_k p = -ρ_d) → |vCoord d_k p| < ρ_n →
        ∀ q ∈ B_verts, p ≠ q := by
      intro p hpu hpv q hq hpq
      subst hpq
      dsimp only [B_verts] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | hq_ck
      · rw [hv_vbox hd_unit (-ρ_d) (-ρ_n), abs_neg, abs_of_pos hρn] at hpv; linarith
      · rw [hv_vbox hd_unit ρ_d (-ρ_n), abs_neg, abs_of_pos hρn] at hpv; linarith
      · rw [hv_vbox hd_unit ρ_d ρ_n, abs_of_pos hρn] at hpv; linarith
      · rw [hv_vbox hd_unit (-ρ_d) ρ_n, abs_of_pos hρn] at hpv; linarith
      · rw [hq_ck, hu_ck] at hpu
        rcases hpu with h | h <;> linarith
    have hVertProps : ∀ p ∈ β,
        (|p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) ∧ (∀ q ∈ B_verts, p ≠ q) := by
      intro p hp
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hp
      by_cases hm0 : m = 0
      · subst hm0
        exact ⟨hBk_sub aR haR_in_Bk₀, hEndNotInB aR (Or.inl haR_u) haR_v⟩
      · by_cases hmL : m = β.length - 1
        · have heq : β[m]'hm = aL := hGetEq β hm hL hmL
          rw [heq]
          exact ⟨hBk_sub aL haL_in_Bk₀, hEndNotInB aL (Or.inr haL_u) haL_v⟩
        · have hm_chain : β[m]'hm ∈ polyChainSet2D β := by
            simp only [polyChainSet2D, Set.mem_iUnion]
            refine ⟨⟨m - 1, by omega⟩, ?_⟩
            have h1 : m - 1 + 1 = m := by omega
            rw [hGetEq β _ hm h1]
            exact right_mem_segment ℝ _ _
          have hneR : β[m]'hm ≠ aR := fun h => hm0 ((hβ_nodup.getElem_inj_iff).mp h)
          have hneL : β[m]'hm ≠ aL := fun h => hmL ((hβ_nodup.getElem_inj_iff).mp h)
          obtain ⟨hb1, hb2, hnot_Bk⟩ :=
            hChain_props (β[m]'hm) ⟨hm_chain, by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
              rintro (h | h)
              · exact hneR h
              · exact hneL h⟩
          exact ⟨⟨hb1, hb2⟩, fun q hq heq => hnot_Bk (heq ▸ hB_in_Bk q hq)⟩
    exact ⟨fun p hp => (hVertProps p hp).2, fun p hp => (hVertProps p hp).1⟩

  
  have hNorm : ∃ (γ : List (ℝ × ℝ)) (d_star : ℝ × ℝ),
      γ.length = β.length ∧
      IsSimplePoly2D γ ∧
      γ.Nodup ∧
      (∀ x : ℝ × ℝ, wRay γ x = 0 ∨ wRay γ x = 1) ∧
      d_star.1 ^ 2 + d_star.2 ^ 2 = 1 ∧
      rotRect2D c_k d_star (-d_star.2, d_star.1) ρ_d ρ_n = B_k ∧
      openRotRect2D c_k d_star (-d_star.2, d_star.1) ρ_d ρ_n = B_k_open ∧
      (∀ v : ℝ × ℝ, v ∈ γ → v ∈ β) ∧
      vboxPtDN c_k d_star (-ρ_d) ρ_n ∈ B_verts ∧
      vboxPtDN c_k d_star ρ_d ρ_n ∈ B_verts ∧
      vboxPtDN c_k d_star (-ρ_d) (-ρ_n) ∈ B_verts ∧
      vboxPtDN c_k d_star ρ_d (-ρ_n) ∈ B_verts ∧
      (∀ (h0_γ : 0 < γ.length) (hL_γ : γ.length - 1 < γ.length),
        uCoord d_star (γ[0]'h0_γ) = ρ_d ∧
        |vCoord d_star (γ[0]'h0_γ)| < ρ_n ∧
        uCoord d_star (γ[γ.length - 1]'hL_γ) = -ρ_d ∧
        |vCoord d_star (γ[γ.length - 1]'hL_γ)| < ρ_n ∧
        (∀ p ∈ polyChainSet2D γ \ {γ[0]'h0_γ, γ[γ.length - 1]'hL_γ},
          p ∉ rotRect2D c_k d_star (-d_star.2, d_star.1) ρ_d ρ_n) ∧
        (∀ x : ℝ × ℝ,
          ((vboxBdrySegs c_k d_star ρ_d ρ_n (γ[γ.length - 1]'hL_γ) (γ[0]'h0_γ)).map
            (fun s => wRay [c_k, s.1, s.2] x)).sum =
            (fanSegs.map (fun s => wRay [c_k, s.1, s.2] x)).sum) ∧
        (∀ s ∈ fanSegs,
          s ∈ vboxBdrySegs c_k d_star ρ_d ρ_n (γ[γ.length - 1]'hL_γ) (γ[0]'h0_γ))) ∧
      (∀ i : Fin (β.length - 1), ∃ j : Fin (γ.length - 1),
        segment ℝ (β[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
            (β[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) =
          segment ℝ (γ[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
            (γ[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))) := by
    obtain ⟨ε_β, tris_β, hPT_β, _⟩ := hPoly2D.1 β hSimple
    rcases hPT_β.1 with hε1 | hε_neg1
    · 
      refine ⟨β, d_k, rfl, hSimple, hβ_nodup, hPT_β.2.2.2.2.2 hε1, hd_unit, rfl, rfl,
        fun _ hv => hv,
        by simp [B_verts, C_mp], by simp [B_verts, C_pp],
        by simp [B_verts, C_mm], by simp [B_verts, C_pm],
        fun h0_γ hL_γ => ⟨haR_u, haR_v, haL_u, haL_v,
          fun p hp => (hChain_props p hp).2.2,
          fun _ => rfl, fun _ hs => hs⟩,
        fun i => ⟨i, rfl⟩⟩
    · 
      let d_neg : ℝ × ℝ := (-d_k.1, -d_k.2)
      have hd_neg_unit : d_neg.1 ^ 2 + d_neg.2 ^ 2 = 1 := by
        dsimp only [d_neg]; linear_combination hd_unit
      have hCCW_rev : ∀ x : ℝ × ℝ, wRay β.reverse x = 0 ∨ wRay β.reverse x = 1 := by
        obtain ⟨δ₀, hδ₀, hJump⟩ := hWind.2.2.2.1 β hSimple ⟨0, h0⟩
        obtain ⟨hxp_ed, hxm_ed, hdiff⟩ := hJump (δ₀ / 2) (by linarith) (by linarith)
        have hwp := (hPT_β.2.2.2.2.1 _ hxp_ed).2
        have hwm := (hPT_β.2.2.2.2.1 _ hxm_ed).2
        obtain ⟨xm, hxm_ed', hxm_neg1⟩ :
            ∃ xm : ℝ × ℝ, xm ∉ polyEdgeSet2D β ∧ wRay β xm = -1 :=
          ⟨_, hxm_ed, by omega⟩
        have hxm_ed_rev : xm ∉ polyEdgeSet2D β.reverse := by rwa [hEd_βrev]
        have hxm_pos1 : wRay β.reverse xm = 1 := by rw [hWind_βrev, hxm_neg1]; norm_num
        obtain ⟨ε_rev, tris_rev, hPT_rev, _⟩ := hPoly2D.1 β.reverse hSimp_βrev
        have hε_rev1 : ε_rev = 1 := by
          have h1 := hPT_rev.1
          have h2 := (hPT_rev.2.2.2.2.1 xm hxm_ed_rev).2
          omega
        exact hPT_rev.2.2.2.2.2 hε_rev1
      have hu_neg : ∀ p : ℝ × ℝ, uCoord d_neg p = -uCoord d_k p := fun p => by
        dsimp only [uCoord, d_neg]; ring
      have hv_neg : ∀ p : ℝ × ℝ, vCoord d_neg p = -vCoord d_k p := fun p => by
        dsimp only [vCoord, d_neg]; ring
      have hRect_neg : rotRect2D c_k d_neg (-d_neg.2, d_neg.1) ρ_d ρ_n = B_k := by
        ext p
        change (|uCoord d_neg p| ≤ ρ_d ∧ |vCoord d_neg p| ≤ ρ_n) ↔
          (|uCoord d_k p| ≤ ρ_d ∧ |vCoord d_k p| ≤ ρ_n)
        rw [hu_neg, hv_neg, abs_neg, abs_neg]
      have hOpenRect_neg : openRotRect2D c_k d_neg (-d_neg.2, d_neg.1) ρ_d ρ_n = B_k_open := by
        ext p
        change (|uCoord d_neg p| < ρ_d ∧ |vCoord d_neg p| < ρ_n) ↔
          (|uCoord d_k p| < ρ_d ∧ |vCoord d_k p| < ρ_n)
        rw [hu_neg, hv_neg, abs_neg, abs_neg]
      have hvbox_neg : ∀ x y : ℝ, vboxPtDN c_k d_neg x y = vboxPtDN c_k d_k (-x) (-y) := by
        intro x y; ext <;> { dsimp only [vboxPtDN, d_neg]; ring }
      have hC_mp_neg : vboxPtDN c_k d_neg (-ρ_d) ρ_n = C_pm := by
        rw [hvbox_neg]; simp [C_pm]
      have hC_pp_neg : vboxPtDN c_k d_neg ρ_d ρ_n = C_mm := hvbox_neg ρ_d ρ_n
      have hC_mm_neg : vboxPtDN c_k d_neg (-ρ_d) (-ρ_n) = C_pp := by
        rw [hvbox_neg]; simp [C_pp]
      have hC_pm_neg : vboxPtDN c_k d_neg ρ_d (-ρ_n) = C_mp := by
        rw [hvbox_neg]; simp [C_mp]
      refine ⟨β.reverse, d_neg, List.length_reverse, hSimp_βrev,
        List.nodup_reverse.mpr hβ_nodup, hCCW_rev, hd_neg_unit,
        hRect_neg, hOpenRect_neg, fun _ hv => List.mem_reverse.mp hv,
        by rw [hC_mp_neg]; simp [B_verts],
        by rw [hC_pp_neg]; simp [B_verts],
        by rw [hC_mm_neg]; simp [B_verts],
        by rw [hC_pm_neg]; simp [B_verts], ?_, ?_⟩
      · intro h0_γ hL_γ
        have hγ0_eq : β.reverse[0]'h0_γ = aL := by
          rw [List.getElem_reverse]
          exact hGetEq β _ hL (by omega)
        have hγL_eq : β.reverse[β.reverse.length - 1]'hL_γ = aR := by
          rw [List.getElem_reverse]
          exact hGetEq β _ h0 (by simp)
        rw [hγ0_eq, hγL_eq]
        refine ⟨by rw [hu_neg, haL_u']; ring,
          by rw [hv_neg, abs_neg]; exact haL_v,
          by rw [hu_neg, haR_u'],
          by rw [hv_neg, abs_neg]; exact haR_v,
          ?_, ?_, ?_⟩
        · intro p hp
          rw [hCh_βrev, Set.pair_comm] at hp
          rw [hRect_neg]
          exact (hChain_props p hp).2.2
        · intro x
          dsimp only [vboxBdrySegs, fanSegs]
          rw [hC_mm_neg, hC_pm_neg, hC_pp_neg, hC_mp_neg]
          simp only [C_mm, C_pm, C_pp, C_mp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          omega
        · intro s hs
          dsimp only [vboxBdrySegs, fanSegs] at hs ⊢
          rw [hC_mm_neg, hC_pm_neg, hC_pp_neg, hC_mp_neg]
          dsimp only [C_mm, C_pm, C_pp, C_mp]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
      · intro i
        have hi_lt : i.val < β.length - 1 := i.isLt
        let j : Fin (β.reverse.length - 1) :=
          ⟨β.length - 2 - i.val, by rw [List.length_reverse]; omega⟩
        refine ⟨j, ?_⟩
        rw [List.getElem_reverse, List.getElem_reverse]
        have h1 : β.length - 1 - j.val = i.val + 1 := by dsimp only [j]; omega
        have h2 : β.length - 1 - (j.val + 1) = i.val := by dsimp only [j]; omega
        have eg1 := hGetEq β (by omega) (Nat.add_lt_of_lt_sub i.isLt) h1
        have eg2 := hGetEq β (by omega)
          (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) h2
        rw [eg1, eg2, segment_symm ℝ]

  obtain ⟨γ, d_star, hγ_len, hSimp_γ, hNodup_γ, hCCW_γ, hd_star_unit,
    hRect_eq, hOpenRect_eq, hγ_in_β,
    hCmp_star_mem, hCpp_star_mem, hCmm_star_mem, hCpm_star_mem,
    hγ_ends_and_fan, hβ_to_γ_chain⟩ := hNorm

  have h0_γ : 0 < γ.length := by rw [hγ_len]; exact h0
  have hL_γ : γ.length - 1 < γ.length := by rw [hγ_len]; exact hL
  obtain ⟨hu_γ0, hv_γ0, hu_γL, hv_γL, hChain_γ_out, hFanSum_eq, hFanMem_sub⟩ :=
    hγ_ends_and_fan h0_γ hL_γ

  let C_mp_star := vboxPtDN c_k d_star (-ρ_d) ρ_n
  let C_pp_star := vboxPtDN c_k d_star ρ_d ρ_n
  let C_mm_star := vboxPtDN c_k d_star (-ρ_d) (-ρ_n)
  let C_pm_star := vboxPtDN c_k d_star ρ_d (-ρ_n)
  let P_in := γ ++ [C_mp_star, C_pp_star]
  let Q_out := γ ++ [C_mm_star, C_pm_star]

  have hSimp_Pin : IsSimplePoly2D P_in := by
    have h := hPillar2B d_star 1 γ h0_γ hL_γ hd_star_unit (Or.inl rfl) hSimp_γ
      hu_γ0 hv_γ0 hu_γL hv_γL hChain_γ_out
    simpa only [one_mul] using h
  have hSimp_Qout : IsSimplePoly2D Q_out := by
    have h := hPillar2B d_star (-1) γ h0_γ hL_γ hd_star_unit (Or.inr rfl) hSimp_γ
      hu_γ0 hv_γ0 hu_γL hv_γL hChain_γ_out
    simpa only [neg_one_mul] using h

  obtain ⟨hz₁_Pin, hBkOpen_conv, hWind_Qout, hVertMem_QPin, hInter_QPin⟩ :=
    hPillar3 d_star γ h0_γ hL_γ hd_star_unit hSimp_γ hNodup_γ hCCW_γ
      hu_γ0 hv_γ0 hu_γL hv_γL hChain_γ_out hSimp_Pin hSimp_Qout

  obtain ⟨_, _, _, Q_out'', k_max, hSimp_Qout'', hNodup_Qout'', hQout''_len,
    hQout''_mem, _, hQout''_wind, hQout''_fwd, hQout''_bwd, hk_lo, hk_hi, hQout''_ext⟩ :=
    hPillar2A Q_out hSimp_Qout

  have hVerts_Pin : ∀ v ∈ P_in, v ∈ β ∨ v ∈ B_verts := by
    intro v hv
    rcases List.mem_append.mp hv with hv_γ | hv_cap
    · exact Or.inl (hγ_in_β v hv_γ)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_cap
      rcases hv_cap with rfl | rfl
      · exact Or.inr hCmp_star_mem
      · exact Or.inr hCpp_star_mem

  have hVerts_Qout'' : ∀ v ∈ Q_out'', v ∈ β ∨ v ∈ B_verts := by
    intro v hv
    have hvQ : v ∈ Q_out := (hQout''_mem v).mp hv
    rcases List.mem_append.mp hvQ with hv_γ | hv_cap
    · exact Or.inl (hγ_in_β v hv_γ)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_cap
      rcases hv_cap with rfl | rfl
      · exact Or.inr hCmm_star_mem
      · exact Or.inr hCpm_star_mem

  
  have hExt_all : ∀ (hq0 : 0 < Q_out''.length) (hqk : k_max < Q_out''.length),
      (Q_out''[0]'hq0).1 < (Q_out''[k_max]'hqk).1 ∧
      (∀ v ∈ Q_out'', (Q_out''[0]'hq0).1 ≤ v.1 ∧ v.1 ≤ (Q_out''[k_max]'hqk).1) ∧
      (∀ v ∈ P_in, (Q_out''[0]'hq0).1 ≤ v.1 ∧ v.1 ≤ (Q_out''[k_max]'hqk).1) ∧
      (Q_out''[0]'hq0 ∈ polyEdgeSet2D P_in → Q_out''[0]'hq0 ∈ P_in) ∧
      (Q_out''[k_max]'hqk ∈ polyEdgeSet2D P_in → Q_out''[k_max]'hqk ∈ P_in) := by
    intro hq0 hqk
    obtain ⟨hSpread, hX_Qout''⟩ := hQout''_ext hq0 hqk
    let x_lo : ℝ := (Q_out''[0]'hq0).1
    let x_hi : ℝ := (Q_out''[k_max]'hqk).1
    let S_x : Set (ℝ × ℝ) := {p : ℝ × ℝ | x_lo ≤ p.1 ∧ p.1 ≤ x_hi}
    have hConv_Sx : Convex ℝ S_x := by
      intro p hp q hq a b ha hb hab
      refine ⟨?_, ?_⟩
      · change x_lo ≤ a * p.1 + b * q.1
        have h1 : a * x_lo + b * x_lo ≤ a * p.1 + b * q.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp.1 ha) (mul_le_mul_of_nonneg_left hq.1 hb)
        have h2 : a * x_lo + b * x_lo = x_lo := by linear_combination x_lo * hab
        linarith
      · change a * p.1 + b * q.1 ≤ x_hi
        have h1 : a * p.1 + b * q.1 ≤ a * x_hi + b * x_hi :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
        have h2 : a * x_hi + b * x_hi = x_hi := by linear_combination x_hi * hab
        linarith
    have hBkOpen_in_Sx : B_k_open ⊆ S_x := by
      rw [← hOpenRect_eq]
      refine hBkOpen_conv.trans (convexHull_min ?_ hConv_Sx)
      intro v hv
      exact hX_Qout'' v ((hQout''_mem v).mpr hv)
    have hBk_in_Sx : B_k ⊆ S_x := by
      intro p hp
      have hPull : ∀ lam : ℝ, 0 < lam → lam < 1 →
          (1 - lam) • p + lam • c_k ∈ B_k_open := by
        intro lam hlam0 hlam1
        have h1_pos : 0 < 1 - lam := by linarith
        have hu_p := hp.1
        have hv_p := hp.2
        have hu_pull : uCoord d_k ((1 - lam) • p + lam • c_k) = (1 - lam) * uCoord d_k p := by
          rw [hu_aff2 d_k (by ring) p c_k, hu_ck]; ring
        have hv_pull : vCoord d_k ((1 - lam) • p + lam • c_k) = (1 - lam) * vCoord d_k p := by
          rw [hv_aff2 d_k (by ring) p c_k, hv_ck]; ring
        refine ⟨?_, ?_⟩
        · change |uCoord d_k ((1 - lam) • p + lam • c_k)| < ρ_d
          rw [hu_pull, abs_mul, abs_of_pos h1_pos]
          calc (1 - lam) * |uCoord d_k p| ≤ (1 - lam) * ρ_d :=
              mul_le_mul_of_nonneg_left hu_p (le_of_lt h1_pos)
            _ < 1 * ρ_d := mul_lt_mul_of_pos_right (by linarith) hρd
            _ = ρ_d := one_mul ρ_d
        · change |vCoord d_k ((1 - lam) • p + lam • c_k)| < ρ_n
          rw [hv_pull, abs_mul, abs_of_pos h1_pos]
          calc (1 - lam) * |vCoord d_k p| ≤ (1 - lam) * ρ_n :=
              mul_le_mul_of_nonneg_left hv_p (le_of_lt h1_pos)
            _ < 1 * ρ_n := mul_lt_mul_of_pos_right (by linarith) hρn
            _ = ρ_n := one_mul ρ_n
      let D_c : ℝ := 2 * (|c_k.1 - p.1| + 1)
      have hDc_pos : 0 < D_c := by dsimp only [D_c]; linarith [abs_nonneg (c_k.1 - p.1)]
      refine ⟨?_, ?_⟩
      · by_contra hlt_lo
        have hgap : 0 < x_lo - p.1 := by linarith
        let lam : ℝ := min (1 / 2) ((x_lo - p.1) / D_c)
        have hlam0 : 0 < lam := lt_min (by norm_num) (div_pos hgap hDc_pos)
        have hlam1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hmem_Sx := hBkOpen_in_Sx (hPull lam hlam0 hlam1)
        have hlo_lam : x_lo ≤ (1 - lam) * p.1 + lam * c_k.1 := hmem_Sx.1
        have hlam_D : lam * D_c ≤ x_lo - p.1 := (le_div_iff₀ hDc_pos).mp (min_le_right _ _)
        have hdiff_le : c_k.1 - p.1 ≤ |c_k.1 - p.1| + 1 := by linarith [le_abs_self (c_k.1 - p.1)]
        have hmul_le : lam * (c_k.1 - p.1) ≤ lam * (|c_k.1 - p.1| + 1) :=
          mul_le_mul_of_nonneg_left hdiff_le (le_of_lt hlam0)
        have hD_eq : lam * D_c = 2 * (lam * (|c_k.1 - p.1| + 1)) := by dsimp only [D_c]; ring
        have hpull_x : (1 - lam) * p.1 + lam * c_k.1 = p.1 + lam * (c_k.1 - p.1) := by ring
        linarith
      · by_contra hgt_hi
        have hgap : 0 < p.1 - x_hi := by linarith
        let lam : ℝ := min (1 / 2) ((p.1 - x_hi) / D_c)
        have hlam0 : 0 < lam := lt_min (by norm_num) (div_pos hgap hDc_pos)
        have hlam1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hmem_Sx := hBkOpen_in_Sx (hPull lam hlam0 hlam1)
        have hhi_lam : (1 - lam) * p.1 + lam * c_k.1 ≤ x_hi := hmem_Sx.2
        have hlam_D : lam * D_c ≤ p.1 - x_hi := (le_div_iff₀ hDc_pos).mp (min_le_right _ _)
        have hdiff_ge : -(|c_k.1 - p.1| + 1) ≤ c_k.1 - p.1 := by linarith [neg_le_abs (c_k.1 - p.1)]
        have hmul_ge : lam * (-(|c_k.1 - p.1| + 1)) ≤ lam * (c_k.1 - p.1) :=
          mul_le_mul_of_nonneg_left hdiff_ge (le_of_lt hlam0)
        have hD_eq : lam * D_c = 2 * (lam * (|c_k.1 - p.1| + 1)) := by dsimp only [D_c]; ring
        have hpull_x : (1 - lam) * p.1 + lam * c_k.1 = p.1 + lam * (c_k.1 - p.1) := by ring
        linarith
    refine ⟨hSpread, hX_Qout'', ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv_γ | hv_cap
      · exact hX_Qout'' v ((hQout''_mem v).mpr (List.mem_append_left _ hv_γ))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_cap
        rcases hv_cap with rfl | rfl
        · exact hBk_in_Sx (hB_in_Bk _ hCmp_star_mem)
        · exact hBk_in_Sx (hB_in_Bk _ hCpp_star_mem)
    · exact hVertMem_QPin _ ((hQout''_mem _).mp (List.getElem_mem _))
    · exact hVertMem_QPin _ ((hQout''_mem _).mp (List.getElem_mem _))

  
  have hChainEdges_Pin : ∀ i : Fin (β.length - 1), ∃ m : Fin P_in.length,
      segment ℝ (β[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
          (β[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) =
        segment ℝ (P_in[m.val]'m.isLt)
          (P_in[(m.val + 1) % P_in.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) := by
    intro i
    obtain ⟨j, hj_seg⟩ := hβ_to_γ_chain i
    have hj_lt : j.val < γ.length - 1 := j.isLt
    obtain ⟨P_op, hPop⟩ : ∃ P_op : List (ℝ × ℝ), P_op = γ ++ [C_mp_star, C_pp_star] := ⟨_, rfl⟩
    have hPin_op : P_in = P_op := hPop.symm
    rw [hPin_op]
    have hPop_len : P_op.length = γ.length + 2 := by rw [hPop]; simp
    have hGet_lt : ∀ (r : ℕ) (hr : r < γ.length) (hrP : r < P_op.length), P_op[r]'hrP = γ[r]'hr := by
      intro r hr hrP; subst hPop; exact List.getElem_append_left hr
    let m : Fin P_op.length := ⟨j.val, by rw [hPop_len]; omega⟩
    refine ⟨m, hj_seg.trans ?_⟩
    have hm_mod : (m.val + 1) % P_op.length = j.val + 1 :=
      Nat.mod_eq_of_lt (by dsimp only [m]; rw [hPop_len]; omega)
    have e0 : P_op[m.val]'m.isLt = γ[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)) :=
      hGet_lt j.val _ m.isLt
    have e1 : P_op[(m.val + 1) % P_op.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)) =
        γ[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt) := by
      rw [hGetEq P_op _ (by rw [hPop_len]; omega) hm_mod]
      exact hGet_lt (j.val + 1) _ (by rw [hPop_len]; omega)
    rw [e0, e1]

  
  have hFanEdges_Pin_Qout : ∀ s ∈ fanSegs,
      (∃ m : Fin P_in.length,
        segment ℝ s.1 s.2 =
          segment ℝ (P_in[m.val]'m.isLt)
            (P_in[(m.val + 1) % P_in.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) ∨
      (∃ r : Fin Q_out''.length,
        segment ℝ s.1 s.2 =
          segment ℝ (Q_out''[r.val]'r.isLt)
            (Q_out''[(r.val + 1) % Q_out''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) := by
    have hCap3 : ∀ (A B : ℝ × ℝ),
        let P := γ ++ [A, B]
        let aR_s := γ[0]'h0_γ
        let aL_s := γ[γ.length - 1]'hL_γ
        (∃ m : Fin P.length,
          segment ℝ aL_s A = segment ℝ (P[m.val]'m.isLt)
            (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) ∧
        (∃ m : Fin P.length,
          segment ℝ A B = segment ℝ (P[m.val]'m.isLt)
            (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) ∧
        (∃ m : Fin P.length,
          segment ℝ B aR_s = segment ℝ (P[m.val]'m.isLt)
            (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) := by
      intro A B
      obtain ⟨P, hP⟩ : ∃ P : List (ℝ × ℝ), P = γ ++ [A, B] := ⟨_, rfl⟩
      rw [← hP]
      have hPlen : P.length = γ.length + 2 := by rw [hP]; simp
      have hGet0 : ∀ hr : 0 < P.length, P[0]'hr = γ[0]'h0_γ := by
        intro hr; subst hP; exact List.getElem_append_left h0_γ
      have hGetL1 : ∀ hr : γ.length - 1 < P.length, P[γ.length - 1]'hr = γ[γ.length - 1]'hL_γ := by
        intro hr; subst hP; exact List.getElem_append_left hL_γ
      have hGetA : ∀ hr : γ.length < P.length, P[γ.length]'hr = A := by
        intro hr; subst hP; rw [List.getElem_append_right (Nat.le_refl _)]; simp
      have hGetB : ∀ hr : γ.length + 1 < P.length, P[γ.length + 1]'hr = B := by
        intro hr; subst hP; rw [List.getElem_append_right (Nat.le_succ _)]
        have : γ.length + 1 - γ.length = 1 := by omega
        simp [this]
      refine ⟨⟨⟨γ.length - 1, by rw [hPlen]; omega⟩, ?_⟩,
              ⟨⟨γ.length, by rw [hPlen]; omega⟩, ?_⟩,
              ⟨⟨γ.length + 1, by rw [hPlen]; omega⟩, ?_⟩⟩
      · dsimp only
        have hm : (γ.length - 1 + 1) % P.length = γ.length := by
          rw [show γ.length - 1 + 1 = γ.length by omega]
          exact Nat.mod_eq_of_lt (by rw [hPlen]; omega)
        rw [hGetL1 _, hGetEq P _ (by rw [hPlen]; omega) hm, hGetA _]
      · dsimp only
        have hm : (γ.length + 1) % P.length = γ.length + 1 :=
          Nat.mod_eq_of_lt (by rw [hPlen]; omega)
        rw [hGetA _, hGetEq P _ (by rw [hPlen]; omega) hm, hGetB _]
      · dsimp only
        have hm : (γ.length + 1 + 1) % P.length = 0 := by
          rw [hPlen, Nat.mod_self]
        rw [hGetB _, hGetEq P _ (by rw [hPlen]; omega) hm, hGet0 _]
    obtain ⟨hPin_e1, hPin_e2, hPin_e3⟩ := hCap3 C_mp_star C_pp_star
    obtain ⟨hQout_e1, hQout_e2, hQout_e3⟩ := hCap3 C_mm_star C_pm_star
    intro s hs
    have hs' := hFanMem_sub s hs
    dsimp only [vboxBdrySegs] at hs'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨m, hm⟩ := hQout_e2
      obtain ⟨r, hr⟩ := hQout''_fwd m
      exact Or.inr ⟨r, hm.trans hr⟩
    · obtain ⟨m, hm⟩ := hQout_e3
      obtain ⟨r, hr⟩ := hQout''_fwd m
      exact Or.inr ⟨r, hm.trans hr⟩
    · obtain ⟨m, hm⟩ := hPin_e3
      exact Or.inl ⟨m, (segment_symm ℝ _ _).trans hm⟩
    · obtain ⟨m, hm⟩ := hPin_e2
      exact Or.inl ⟨m, (segment_symm ℝ _ _).trans hm⟩
    · obtain ⟨m, hm⟩ := hPin_e1
      exact Or.inl ⟨m, (segment_symm ℝ _ _).trans hm⟩
    · obtain ⟨m, hm⟩ := hQout_e1
      obtain ⟨r, hr⟩ := hQout''_fwd m
      exact Or.inr ⟨r, hm.trans hr⟩

  
  have hInter_Qout''_Pin : ∀ r : Fin Q_out''.length,
      let u := Q_out''[r.val]'r.isLt
      let v := Q_out''[(r.val + 1) % Q_out''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
      ∀ z ∈ polyEdgeSet2D P_in ∩ segment ℝ u v,
        (z ∈ P_in ∧ z ∈ ({u, v} : Set (ℝ × ℝ))) ∨
        ∃ m : Fin P_in.length,
          segment ℝ u v =
            segment ℝ (P_in[m.val]'m.isLt)
              (P_in[(m.val + 1) % P_in.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) := by
    intro r
    obtain ⟨m₀, hu_eq, hv_eq⟩ := hQout''_bwd r
    dsimp only
    rw [hu_eq, hv_eq]
    exact hInter_QPin m₀

  refine ⟨hβ_nodup, hB_nodup, hβ_disj_and_bounds.1, hβ_disj_and_bounds.2, hB_bounds,
    hFan_det, hFan_pw, hFan_cov, hFan_bdry, hFan_conf,
    P_in, Q_out'', k_max,
    hSimp_Pin, hSimp_Qout'', hNodup_Qout'', hVerts_Pin, hVerts_Qout'',
    hz₁_Pin, hk_lo, hk_hi, hExt_all,
    fun x => by rw [hQout''_wind x, hWind_Qout x, hFanSum_eq x],
    hChainEdges_Pin, hFanEdges_Pin_Qout, hInter_Qout''_Pin⟩


theorem ann_outer_bridge_polygons_and_four_region_winding (hWind : WindingEngineSpec)
    (R₀ : ℝ) (P_in Q_out'' : List (ℝ × ℝ)) (k_max : ℕ)
    (hR₀ : 2 < R₀)
    (hSimp_Pin : IsSimplePoly2D P_in)
    (hSimp_Qout : IsSimplePoly2D Q_out'')
    (hNodup_Qout : Q_out''.Nodup)
    (hBound_Pin : ∀ p ∈ P_in, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2)
    (hBound_Qout : ∀ p ∈ Q_out'', |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2)
    (hk_lo : 1 ≤ k_max)
    (hq0 : 0 < Q_out''.length) (hqk : k_max < Q_out''.length)
    (hSpread : (Q_out''[0]'hq0).1 < (Q_out''[k_max]'hqk).1)
    (hX_Qout : ∀ v ∈ Q_out'', (Q_out''[0]'hq0).1 ≤ v.1 ∧ v.1 ≤ (Q_out''[k_max]'hqk).1)
    (hX_Pin : ∀ v ∈ P_in, (Q_out''[0]'hq0).1 ≤ v.1 ∧ v.1 ≤ (Q_out''[k_max]'hqk).1)
    (hMinMem : Q_out''[0]'hq0 ∈ polyEdgeSet2D P_in → Q_out''[0]'hq0 ∈ P_in)
    (hMaxMem : Q_out''[k_max]'hqk ∈ polyEdgeSet2D P_in → Q_out''[k_max]'hqk ∈ P_in)
    (hInterface_QPin : ∀ r : Fin Q_out''.length,
      let u := Q_out''[r.val]'r.isLt
      let v := Q_out''[(r.val + 1) % Q_out''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
      ∀ z ∈ polyEdgeSet2D P_in ∩ segment ℝ u v,
        (z ∈ P_in ∧ z ∈ ({u, v} : Set (ℝ × ℝ))) ∨
        ∃ m : Fin P_in.length,
          segment ℝ u v =
            segment ℝ (P_in[m.val]'m.isLt)
              (P_in[(m.val + 1) % P_in.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) :
    let y_L := (Q_out''[0]'hq0).2
    let y_R := (Q_out''[k_max]'hqk).2
    ∃ (P_bot P_top : List (ℝ × ℝ)),
      IsSimplePoly2D P_bot ∧
      IsSimplePoly2D P_top ∧
      (∀ v ∈ P_bot, v ∈ Q_out'' ∨
        v ∈ ([(-R₀, -R₀), (R₀, -R₀), (R₀, y_R), (R₀, R₀), (-R₀, R₀), (-R₀, y_L)] : List (ℝ × ℝ))) ∧
      (∀ v ∈ P_top, v ∈ Q_out'' ∨
        v ∈ ([(-R₀, -R₀), (R₀, -R₀), (R₀, y_R), (R₀, R₀), (-R₀, R₀), (-R₀, y_L)] : List (ℝ × ℝ))) ∧
      (∃ x₁ : ℝ × ℝ, x₁ ∉ polyEdgeSet2D P_bot ∧ wRay P_bot x₁ = 1) ∧
      (∃ x₂ : ℝ × ℝ, x₂ ∉ polyEdgeSet2D P_top ∧ wRay P_top x₂ = 1) ∧
      (∀ x : ℝ × ℝ, wRay Q_out'' x + wRay P_bot x + wRay P_top x = wRay (squareLoop2D R₀) x) ∧
      (∀ s_rim ∈ vboxOuterRimSegs R₀ y_L y_R,
        (∃ m : Fin P_bot.length,
          segment ℝ s_rim.1 s_rim.2 =
            segment ℝ (P_bot[m.val]'m.isLt)
              (P_bot[(m.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) ∨
        (∃ m : Fin P_top.length,
          segment ℝ s_rim.1 s_rim.2 =
            segment ℝ (P_top[m.val]'m.isLt)
              (P_top[(m.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))))) ∧
      (∀ r : Fin Q_out''.length,
        let u := Q_out''[r.val]'r.isLt
        let v := Q_out''[(r.val + 1) % Q_out''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
        (∃ m : Fin P_bot.length,
          segment ℝ u v =
            segment ℝ (P_bot[m.val]'m.isLt)
              (P_bot[(m.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) ∨
        (∃ m : Fin P_top.length,
          segment ℝ u v =
            segment ℝ (P_top[m.val]'m.isLt)
              (P_top[(m.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))))) ∧
      (let P : Fin 3 → List (ℝ × ℝ) := ![P_in, P_bot, P_top]
       ∀ a b : Fin 3, a ≠ b →
        ∀ z ∈ polyEdgeSet2D (P a) ∩ polyEdgeSet2D (P b),
          (z ∈ P a ∧ z ∈ P b) ∨
          ∃ (i : Fin (P a).length) (j : Fin (P b).length),
            z ∈ segment ℝ ((P a)[i.val]'i.isLt)
                  ((P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
            segment ℝ ((P a)[i.val]'i.isLt)
                ((P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              segment ℝ ((P b)[j.val]'j.isLt)
                ((P b)[(j.val + 1) % (P b).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) :=
by
  classical
  have _ := And.intro hSimp_Pin hNodup_Qout
  have hGetCongr : ∀ (xs : List (ℝ × ℝ)) (i j : ℕ), i = j →
      ∀ (hi : i < xs.length) (hj : j < xs.length), xs[i]'hi = xs[j]'hj := by
    clear * -
    intro xs i j hij hi _
    cases hij
    rfl

  have hCvx1D : ∀ {θ a b : ℝ}, 0 ≤ θ → θ ≤ 1 →
      (∀ {m : ℝ}, m ≤ a → m ≤ b → m ≤ (1 - θ) * a + θ * b) ∧
      (∀ {M : ℝ}, a ≤ M → b ≤ M → (1 - θ) * a + θ * b ≤ M) ∧
      (∀ {B₀ : ℝ}, |a| < B₀ → |b| < B₀ → |(1 - θ) * a + θ * b| < B₀) ∧
      (a < b → b ≤ (1 - θ) * a + θ * b → θ = 1) ∧
      (a < b → (1 - θ) * a + θ * b ≤ a → θ = 0) := by
    clear * -
    intro θ a b hθ0 hθ1
    have h1θ : 0 ≤ 1 - θ := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro m ha hb
      have h1 : 0 ≤ (1 - θ) * (a - m) := mul_nonneg h1θ (by linarith)
      have h2 : 0 ≤ θ * (b - m) := mul_nonneg hθ0 (by linarith)
      linarith
    · intro M ha hb
      have h1 : 0 ≤ (1 - θ) * (M - a) := mul_nonneg h1θ (by linarith)
      have h2 : 0 ≤ θ * (M - b) := mul_nonneg hθ0 (by linarith)
      linarith
    · intro B₀ ha hb
      rcases abs_lt.mp ha with ⟨ha1, ha2⟩
      rcases abs_lt.mp hb with ⟨hb1, hb2⟩
      rcases eq_or_lt_of_le hθ0 with rfl | hθpos
      · simp [abs_lt, ha1, ha2]
      · rw [abs_lt]
        have hlo1 : (1 - θ) * (-B₀) ≤ (1 - θ) * a :=
          mul_le_mul_of_nonneg_left (le_of_lt ha1) h1θ
        have hlo2 : θ * (-B₀) < θ * b := mul_lt_mul_of_pos_left hb1 hθpos
        have hhi1 : (1 - θ) * a ≤ (1 - θ) * B₀ :=
          mul_le_mul_of_nonneg_left (le_of_lt ha2) h1θ
        have hhi2 : θ * b < θ * B₀ := mul_lt_mul_of_pos_left hb2 hθpos
        exact ⟨by linarith, by linarith⟩
    · intro hab hge
      have hnonneg : 0 ≤ (1 - θ) * (b - a) := mul_nonneg h1θ (by linarith)
      have hle : (1 - θ) * (b - a) ≤ 0 := by linarith
      have heq : (1 - θ) * (b - a) = 0 := le_antisymm hle hnonneg
      rcases mul_eq_zero.mp heq with h0 | h0 <;> linarith
    · intro hab hle
      have hnonneg : 0 ≤ θ * (b - a) := mul_nonneg hθ0 (by linarith)
      have hle' : θ * (b - a) ≤ 0 := by linarith
      have heq : θ * (b - a) = 0 := le_antisymm hle' hnonneg
      rcases mul_eq_zero.mp heq with h0 | h0
      · exact h0
      · linarith

  have hSegDecomp : ∀ {u v p : ℝ × ℝ}, p ∈ segment ℝ u v →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
        p.1 = (1 - θ) * u.1 + θ * v.1 ∧ p.2 = (1 - θ) * u.2 + θ * v.2 := by
    clear * -
    intro u v p hp
    rw [segment_eq_image] at hp
    rcases hp with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    exact ⟨θ, hθ0, hθ1, by simp [smul_eq_mul], by simp [smul_eq_mul]⟩

  have hSegBox : ∀ {u v p : ℝ × ℝ} {B₀ : ℝ},
      |u.1| < B₀ → |u.2| < B₀ → |v.1| < B₀ → |v.2| < B₀ →
      p ∈ segment ℝ u v → |p.1| < B₀ ∧ |p.2| < B₀ := by
    clear * - hCvx1D hSegDecomp
    intro u v p B₀ hu1 hu2 hv1 hv2 hp
    obtain ⟨θ, hθ0, hθ1, hp1, hp2⟩ := hSegDecomp hp
    obtain ⟨_, _, hB, _, _⟩ := hCvx1D (a := u.1) (b := v.1) hθ0 hθ1
    obtain ⟨_, _, hB', _, _⟩ := hCvx1D (a := u.2) (b := v.2) hθ0 hθ1
    rw [hp1, hp2]
    exact ⟨hB hu1 hv1, hB' hu2 hv2⟩

  have hSegRange1 : ∀ {u v p : ℝ × ℝ} {lo hi : ℝ},
      lo ≤ u.1 → u.1 ≤ hi → lo ≤ v.1 → v.1 ≤ hi →
      p ∈ segment ℝ u v → lo ≤ p.1 ∧ p.1 ≤ hi := by
    clear * - hCvx1D hSegDecomp
    intro u v p lo hi hulo huhi hvlo hvhi hp
    obtain ⟨θ, hθ0, hθ1, hp1, _⟩ := hSegDecomp hp
    obtain ⟨hLo, hHi, _, _, _⟩ := hCvx1D (a := u.1) (b := v.1) hθ0 hθ1
    rw [hp1]
    exact ⟨hLo hulo hvlo, hHi huhi hvhi⟩

  have hSegHorizPin : ∀ {a_x b_x y : ℝ} {p : ℝ × ℝ},
      a_x < b_x → p ∈ segment ℝ (a_x, y) (b_x, y) →
      p.2 = y ∧ a_x ≤ p.1 ∧ p.1 ≤ b_x ∧
      (p.1 ≤ a_x → p = (a_x, y)) ∧ (b_x ≤ p.1 → p = (b_x, y)) := by
    clear * - hCvx1D hSegDecomp
    intro a_x b_x y p hab hp
    obtain ⟨θ, hθ0, hθ1, hp1, hp2⟩ := hSegDecomp hp
    obtain ⟨hLo, hHi, _, hPinR, hPinL⟩ := hCvx1D (a := a_x) (b := b_x) hθ0 hθ1
    have hy : p.2 = y := by dsimp only at hp2; linarith
    have hlo : a_x ≤ p.1 := by dsimp only at hp1; rw [hp1]; exact hLo le_rfl (le_of_lt hab)
    have hhi : p.1 ≤ b_x := by dsimp only at hp1; rw [hp1]; exact hHi (le_of_lt hab) le_rfl
    refine ⟨hy, hlo, hhi, ?_, ?_⟩
    · intro hle
      have hθ : θ = 0 := by dsimp only at hp1; exact hPinL hab (by linarith)
      ext
      · dsimp only at hp1 ⊢; rw [hp1, hθ]; ring
      · exact hy
    · intro hge
      have hθ : θ = 1 := by dsimp only at hp1; exact hPinR hab (by linarith)
      ext
      · dsimp only at hp1 ⊢; rw [hp1, hθ]; ring
      · exact hy

  have hSegVert : ∀ {x a_y b_y : ℝ} {p : ℝ × ℝ},
      a_y ≤ b_y → p ∈ segment ℝ (x, a_y) (x, b_y) →
      p.1 = x ∧ a_y ≤ p.2 ∧ p.2 ≤ b_y := by
    clear * - hCvx1D hSegDecomp
    intro x a_y b_y p hab hp
    obtain ⟨θ, hθ0, hθ1, hp1, hp2⟩ := hSegDecomp hp
    obtain ⟨hLo, hHi, _, _, _⟩ := hCvx1D (a := a_y) (b := b_y) hθ0 hθ1
    have hx : p.1 = x := by dsimp only at hp1; linarith
    dsimp only at hp2
    rw [hp2]
    exact ⟨hx, hLo le_rfl hab, hHi hab le_rfl⟩

  have hQuadIdx : ∀ (B : List (ℝ × ℝ)) (a₀ a₁ a₂ a₃ : ℝ × ℝ) (G : List (ℝ × ℝ)) (k : ℕ),
      B = [a₀, a₁, a₂, a₃] ++ (G.take (k + 1)).reverse →
      1 ≤ k → ∀ (_hk : k < G.length),
      B.length = k + 5 ∧
      (∀ (h0 : 0 < B.length), B[0]'h0 = a₀) ∧
      (∀ (h1 : 1 < B.length), B[1]'h1 = a₁) ∧
      (∀ (h2 : 2 < B.length), B[2]'h2 = a₂) ∧
      (∀ (h3 : 3 < B.length), B[3]'h3 = a₃) ∧
      (∀ (r : ℕ) (_hr4 : 4 ≤ r) (hr : r < B.length),
        B[r]'hr = G[k + 4 - r]'(by omega)) ∧
      (∀ v ∈ B, v ∈ ([a₀, a₁, a₂, a₃] : List (ℝ × ℝ)) ∨ v ∈ G) := by
    clear * - hGetCongr
    intro B a₀ a₁ a₂ a₃ G k hBdef hk1 hk
    subst hBdef
    have hBlen : ([a₀, a₁, a₂, a₃] ++ (G.take (k + 1)).reverse).length = k + 5 := by
      simp [List.length_reverse, List.length_take]
      omega
    refine ⟨hBlen, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0; rw [List.getElem_append_left (by simp : 0 < ([a₀, a₁, a₂, a₃] : List _).length)]; rfl
    · intro h1; rw [List.getElem_append_left (by simp : 1 < ([a₀, a₁, a₂, a₃] : List _).length)]; rfl
    · intro h2; rw [List.getElem_append_left (by simp : 2 < ([a₀, a₁, a₂, a₃] : List _).length)]; rfl
    · intro h3; rw [List.getElem_append_left (by simp : 3 < ([a₀, a₁, a₂, a₃] : List _).length)]; rfl
    · intro r hr4 hr
      have hge4 : ([a₀, a₁, a₂, a₃] : List (ℝ × ℝ)).length ≤ r := by simp; omega
      have htake_len : (G.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
      rw [List.getElem_append_right hge4, List.getElem_reverse, List.getElem_take]
      exact hGetCongr G _ _ (by simp only [List.length_cons, List.length_nil, htake_len]; omega) _ _
    · intro v hv
      rcases List.mem_append.mp hv with hv4 | hvr
      · exact Or.inl hv4
      · exact Or.inr (List.mem_of_mem_take (List.mem_reverse.mp hvr))

  have hVertEdgeFaith : ∀ (G : List (ℝ × ℝ)), IsSimplePoly2D G →
      ∀ (i j : Fin G.length),
        G[i.val]'i.isLt ∈
          segment ℝ (G[j.val]'j.isLt)
            (G[(j.val + 1) % G.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) →
        i.val = j.val ∨ i.val = (j.val + 1) % G.length := by
    clear * - hGetCongr
    intro G hG i j hmem
    by_contra hne
    rcases not_or.mp hne with ⟨hij, hij1⟩
    have hi_left : G[i.val]'i.isLt ∈
        segment ℝ (G[i.val]'i.isLt)
          (G[(i.val + 1) % G.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
      left_mem_segment ℝ _ _
    by_cases hnext : (i.val + 1) % G.length = j.val
    · have hj_eq1 : G[j.val]'j.isLt =
          G[(i.val + 1) % G.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
        hGetCongr G _ _ hnext.symm _ _
      have hmod2 : (j.val + 1) % G.length = (i.val + 2) % G.length := by
        rw [← hnext, Nat.mod_add_mod]
      have hj_eq2 :
          G[(j.val + 1) % G.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
          G[(i.val + 2) % G.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
        hGetCongr G _ _ hmod2 _ _
      rw [hj_eq1, hj_eq2] at hmem
      have hsub := hG.2.2.1 i ⟨hi_left, hmem⟩
      rw [Set.mem_singleton_iff] at hsub
      exact hG.2.1 i hsub
    · have hdisj := hG.2.2.2 i j hij hnext (Ne.symm hij1)
      exact Set.disjoint_left.mp hdisj hi_left hmem

  have hBotBridgeSimple : ∀ (G : List (ℝ × ℝ)) (k : ℕ),
      IsSimplePoly2D G →
      (∀ p ∈ G, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) →
      1 ≤ k →
      ∀ (h0 : 0 < G.length) (hk : k < G.length),
      (G[0]'h0).1 < (G[k]'hk).1 →
      (∀ v ∈ G, (G[0]'h0).1 ≤ v.1 ∧ v.1 ≤ (G[k]'hk).1) →
      IsSimplePoly2D
        ([(-R₀, (G[0]'h0).2), (-R₀, -R₀), (R₀, -R₀), (R₀, (G[k]'hk).2)] ++
          (G.take (k + 1)).reverse) := by
    clear * - hR₀ hGetCongr hSegBox hSegRange1 hSegHorizPin hSegVert hQuadIdx hVertEdgeFaith
    intro G k hG hBound hk1 h0 hk hSpr hX
    set y0 : ℝ := (G[0]'h0).2
    set yk : ℝ := (G[k]'hk).2
    set wL : ℝ × ℝ := (-R₀, y0)
    set SW : ℝ × ℝ := (-R₀, -R₀)
    set SE : ℝ × ℝ := (R₀, -R₀)
    set wR : ℝ × ℝ := (R₀, yk)
    set B : List (ℝ × ℝ) := [wL, SW, SE, wR] ++ (G.take (k + 1)).reverse
    obtain ⟨hBlen, hB0, hB1, hB2, hB3, hBr, _⟩ := hQuadIdx B wL SW SE wR G k rfl hk1 hk
    have hBpos : 0 < B.length := by omega
    have hg0_b := hBound (G[0]'h0) (List.getElem_mem h0)
    have hgk_b := hBound (G[k]'hk) (List.getElem_mem hk)
    rcases abs_lt.mp hg0_b.1 with ⟨hg0x_lo, hg0x_hi⟩
    rcases abs_lt.mp hg0_b.2 with ⟨hy0_lo, hy0_hi⟩
    rcases abs_lt.mp hgk_b.1 with ⟨hgkx_lo, hgkx_hi⟩
    rcases abs_lt.mp hgk_b.2 with ⟨hyk_lo, hyk_hi⟩

    let E : ∀ r : ℕ, r < B.length → Set (ℝ × ℝ) := fun r hr =>
      segment ℝ (B[r]'hr) (B[(r + 1) % B.length]'(Nat.mod_lt _ hBpos))

    have hE_congr : ∀ {r s : ℕ} (hrs : r = s) (hr : r < B.length) (hs : s < B.length),
        E r hr = E s hs := by
      intro r s hrs _ _
      subst hrs
      rfl

    have hE0_eq : ∀ hr : 0 < B.length, E 0 hr = segment ℝ SW wL := by
      intro hr
      dsimp only [E]
      have h1 : (0 + 1) % B.length = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hB0 hr, hGetCongr B _ 1 h1 _ (by omega), hB1 (by omega), segment_symm]

    have hE1_eq : ∀ hr : 1 < B.length, E 1 hr = segment ℝ SW SE := by
      intro hr
      dsimp only [E]
      have h2 : (1 + 1) % B.length = 2 := Nat.mod_eq_of_lt (by omega)
      rw [hB1 hr, hGetCongr B _ 2 h2 _ (by omega), hB2 (by omega)]

    have hE2_eq : ∀ hr : 2 < B.length, E 2 hr = segment ℝ SE wR := by
      intro hr
      dsimp only [E]
      have h3 : (2 + 1) % B.length = 3 := Nat.mod_eq_of_lt (by omega)
      rw [hB2 hr, hGetCongr B _ 3 h3 _ (by omega), hB3 (by omega)]

    have hE3_eq : ∀ hr : 3 < B.length, E 3 hr = segment ℝ (G[k]'hk) wR := by
      intro hr
      dsimp only [E]
      have h4 : (3 + 1) % B.length = 4 := Nat.mod_eq_of_lt (by omega)
      rw [hB3 hr, hGetCongr B _ 4 h4 _ (by omega), hBr 4 (by omega) (by omega),
          hGetCongr G _ k (by omega) _ hk, segment_symm]

    have hEk4_eq : ∀ hr : k + 4 < B.length, E (k + 4) hr = segment ℝ wL (G[0]'h0) := by
      intro hr
      dsimp only [E]
      have h0_mod : (k + 4 + 1) % B.length = 0 := by
        have heq : k + 4 + 1 = B.length := by omega
        rw [heq, Nat.mod_self]
      rw [hBr (k + 4) (by omega) hr, hGetCongr G _ 0 (by omega) _ h0,
          hGetCongr B _ 0 h0_mod _ (by omega), hB0 (by omega), segment_symm]

    have hEr_chain : ∀ (r : ℕ) (hr4 : 4 ≤ r) (hrk : r < k + 4) (hr : r < B.length),
        E r hr = segment ℝ (G[k + 3 - r]'(by omega))
          (G[(k + 3 - r + 1) % G.length]'(Nat.mod_lt _ h0)) := by
      intro r hr4 hrk hr
      dsimp only [E]
      have hmodB : (r + 1) % B.length = r + 1 := Nat.mod_eq_of_lt (by omega)
      have hmodG : (k + 3 - r + 1) % G.length = k + 4 - r := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hc : B[r]'hr = G[(k + 3 - r + 1) % G.length]'(Nat.mod_lt _ h0) := by
        rw [hBr r hr4 hr]
        exact hGetCongr G _ _ hmodG.symm _ _
      have hn : B[(r + 1) % B.length]'(Nat.mod_lt _ hBpos) = G[k + 3 - r]'(by omega) := by
        rw [hGetCongr B _ (r + 1) hmodB _ (by omega), hBr (r + 1) (by omega) (by omega)]
        exact hGetCongr G _ _ (by omega) _ _
      rw [hc, hn, segment_symm]

    have hGEdgeProps : ∀ (m : ℕ) (hm : m < G.length) {p : ℝ × ℝ},
        p ∈ segment ℝ (G[m]'hm) (G[(m + 1) % G.length]'(Nat.mod_lt _ h0)) →
        |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 ∧ (G[0]'h0).1 ≤ p.1 ∧ p.1 ≤ (G[k]'hk).1 := by
      intro m hm p hp
      have hm1 : (m + 1) % G.length < G.length := Nat.mod_lt _ h0
      have hb1 := hBound (G[m]'hm) (List.getElem_mem hm)
      have hb2 := hBound (G[(m + 1) % G.length]'hm1) (List.getElem_mem hm1)
      have hx1 := hX (G[m]'hm) (List.getElem_mem hm)
      have hx2 := hX (G[(m + 1) % G.length]'hm1) (List.getElem_mem hm1)
      obtain ⟨habs1, habs2⟩ := hSegBox hb1.1 hb1.2 hb2.1 hb2.2 hp
      obtain ⟨hlo, hhi⟩ := hSegRange1 hx1.1 hx1.2 hx2.1 hx2.2 hp
      exact ⟨habs1, habs2, hlo, hhi⟩

    have hE0_props : ∀ (hr : 0 < B.length) {p : ℝ × ℝ}, p ∈ E 0 hr →
        p.1 = -R₀ ∧ -R₀ ≤ p.2 ∧ p.2 ≤ y0 := by
      intro hr p hp; rw [hE0_eq hr] at hp; exact hSegVert (by linarith) hp

    have hE1_props : ∀ (hr : 1 < B.length) {p : ℝ × ℝ}, p ∈ E 1 hr →
        p.2 = -R₀ ∧ -R₀ ≤ p.1 ∧ p.1 ≤ R₀ := by
      intro hr p hp; rw [hE1_eq hr] at hp
      have h := hSegHorizPin (a_x := -R₀) (b_x := R₀) (y := -R₀) (by linarith) hp
      exact ⟨h.1, h.2.1, h.2.2.1⟩

    have hE2_props : ∀ (hr : 2 < B.length) {p : ℝ × ℝ}, p ∈ E 2 hr →
        p.1 = R₀ ∧ -R₀ ≤ p.2 ∧ p.2 ≤ yk := by
      intro hr p hp; rw [hE2_eq hr] at hp; exact hSegVert (by linarith) hp

    have hE3_props : ∀ (hr : 3 < B.length) {p : ℝ × ℝ}, p ∈ E 3 hr →
        p.2 = yk ∧ (G[k]'hk).1 ≤ p.1 ∧ p.1 ≤ R₀ ∧
        (p.1 ≤ (G[k]'hk).1 → p = G[k]'hk) ∧ (R₀ ≤ p.1 → p = wR) := by
      intro hr p hp; rw [hE3_eq hr] at hp
      have hgk_eta : G[k]'hk = ((G[k]'hk).1, yk) := (Prod.mk.eta).symm
      rw [hgk_eta] at hp
      have h := hSegHorizPin (a_x := (G[k]'hk).1) (b_x := R₀) (y := yk) (by linarith) hp
      refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
      intro hle; rw [hgk_eta]; exact h.2.2.2.1 hle

    have hEk4_props : ∀ (hr : k + 4 < B.length) {p : ℝ × ℝ}, p ∈ E (k + 4) hr →
        p.2 = y0 ∧ -R₀ ≤ p.1 ∧ p.1 ≤ (G[0]'h0).1 ∧
        (p.1 ≤ -R₀ → p = wL) ∧ ((G[0]'h0).1 ≤ p.1 → p = G[0]'h0) := by
      intro hr p hp; rw [hEk4_eq hr] at hp
      have hg0_eta : G[0]'h0 = ((G[0]'h0).1, y0) := (Prod.mk.eta).symm
      rw [hg0_eta] at hp
      have h := hSegHorizPin (a_x := -R₀) (b_x := (G[0]'h0).1) (y := y0) (by linarith) hp
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
      intro hge; rw [hg0_eta]; exact h.2.2.2.2 hge

    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i
      by_cases h0i : i.val = 0
      · have hm : (i.val + 1) % B.length = 1 := by rw [h0i, Nat.mod_eq_of_lt (by omega)]
        rw [hGetCongr B _ 0 h0i _ (by omega), hB0 (by omega),
            hGetCongr B _ 1 hm _ (by omega), hB1 (by omega)]
        intro heq; have h2 := congrArg Prod.snd heq; dsimp [wL, SW] at h2; linarith
      · by_cases h1i : i.val = 1
        · have hm : (i.val + 1) % B.length = 2 := by rw [h1i, Nat.mod_eq_of_lt (by omega)]
          rw [hGetCongr B _ 1 h1i _ (by omega), hB1 (by omega),
              hGetCongr B _ 2 hm _ (by omega), hB2 (by omega)]
          intro heq; have h1 := congrArg Prod.fst heq; dsimp [SW, SE] at h1; linarith
        · by_cases h2i : i.val = 2
          · have hm : (i.val + 1) % B.length = 3 := by rw [h2i, Nat.mod_eq_of_lt (by omega)]
            rw [hGetCongr B _ 2 h2i _ (by omega), hB2 (by omega),
                hGetCongr B _ 3 hm _ (by omega), hB3 (by omega)]
            intro heq; have h2 := congrArg Prod.snd heq; dsimp [SE, wR] at h2; linarith
          · by_cases h3i : i.val = 3
            · have hm : (i.val + 1) % B.length = 4 := by rw [h3i, Nat.mod_eq_of_lt (by omega)]
              rw [hGetCongr B _ 3 h3i _ (by omega), hB3 (by omega),
                  hGetCongr B _ 4 hm _ (by omega), hBr 4 (by omega) (by omega),
                  hGetCongr G _ k (by omega) _ hk]
              intro heq; have h1 := congrArg Prod.fst heq; dsimp [wR] at h1; linarith
            · by_cases hk4i : i.val = k + 4
              · have hm : (i.val + 1) % B.length = 0 := by
                  have heq : i.val + 1 = B.length := by omega
                  rw [heq, Nat.mod_self]
                rw [hGetCongr B _ (k + 4) hk4i _ (by omega), hBr (k + 4) (by omega) (by omega),
                    hGetCongr G _ 0 (by omega) _ h0,
                    hGetCongr B _ 0 hm _ (by omega), hB0 (by omega)]
                intro heq; have h1 := congrArg Prod.fst heq; dsimp [wL] at h1; linarith
              · have hm : (i.val + 1) % B.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                rw [hBr i.val (by omega) i.isLt,
                    hGetCongr B _ (i.val + 1) hm _ (by omega),
                    hBr (i.val + 1) (by omega) (by omega)]
                intro heq
                set m : ℕ := k + 3 - i.val
                have hm_lt : m < G.length := by omega
                have hm_mod : (m + 1) % G.length = k + 4 - i.val := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                have hGeq : G[m]'hm_lt = G[(m + 1) % G.length]'(Nat.mod_lt _ h0) := by
                  calc G[m]'hm_lt
                      = G[k + 4 - (i.val + 1)]'(by omega) := hGetCongr G _ _ (by omega) _ _
                    _ = G[k + 4 - i.val]'(by omega) := heq.symm
                    _ = G[(m + 1) % G.length]'(Nat.mod_lt _ h0) :=
                        hGetCongr G _ _ hm_mod.symm _ _
                exact hG.2.1 ⟨m, hm_lt⟩ hGeq
    · intro i p hp
      rcases hp with ⟨hp1_raw, hp2_raw⟩
      have hp1 : p ∈ E i.val i.isLt := hp1_raw
      have hp2 : p ∈ E ((i.val + 1) % B.length) (Nat.mod_lt _ hBpos) := by
        dsimp only [E]
        have hm2 : ((i.val + 1) % B.length + 1) % B.length = (i.val + 2) % B.length := by
          rw [Nat.mod_add_mod]
        rw [hGetCongr B _ _ hm2 _ _]
        exact hp2_raw
      rw [Set.mem_singleton_iff]
      by_cases h0i : i.val = 0
      · have hm : (i.val + 1) % B.length = 1 := by rw [h0i, Nat.mod_eq_of_lt (by omega)]
        rw [hE_congr h0i i.isLt (by omega)] at hp1
        rw [hE_congr hm _ (by omega)] at hp2
        have c1 := hE0_props (by omega) hp1
        have c2 := hE1_props (by omega) hp2
        rw [hGetCongr B _ 1 hm _ (by omega), hB1 (by omega)]
        ext
        · exact c1.1
        · exact c2.1
      · by_cases h1i : i.val = 1
        · have hm : (i.val + 1) % B.length = 2 := by rw [h1i, Nat.mod_eq_of_lt (by omega)]
          rw [hE_congr h1i i.isLt (by omega)] at hp1
          rw [hE_congr hm _ (by omega)] at hp2
          have c1 := hE1_props (by omega) hp1
          have c2 := hE2_props (by omega) hp2
          rw [hGetCongr B _ 2 hm _ (by omega), hB2 (by omega)]
          ext
          · exact c2.1
          · exact c1.1
        · by_cases h2i : i.val = 2
          · have hm : (i.val + 1) % B.length = 3 := by rw [h2i, Nat.mod_eq_of_lt (by omega)]
            rw [hE_congr h2i i.isLt (by omega)] at hp1
            rw [hE_congr hm _ (by omega)] at hp2
            have c1 := hE2_props (by omega) hp1
            have c2 := hE3_props (by omega) hp2
            rw [hGetCongr B _ 3 hm _ (by omega), hB3 (by omega)]
            exact c2.2.2.2.2 (by linarith [c1.1])
          · by_cases h3i : i.val = 3
            · have hm : (i.val + 1) % B.length = 4 := by rw [h3i, Nat.mod_eq_of_lt (by omega)]
              rw [hE_congr h3i i.isLt (by omega)] at hp1
              rw [hE_congr hm _ (by omega), hEr_chain 4 (by omega) (by omega) (by omega)] at hp2
              have c1 := hE3_props (by omega) hp1
              have c2 := hGEdgeProps (k + 3 - 4) (by omega) hp2
              rw [hGetCongr B _ 4 hm _ (by omega), hBr 4 (by omega) (by omega),
                  hGetCongr G _ k (by omega) _ hk]
              exact c1.2.2.2.1 c2.2.2.2
            · by_cases hk3i : i.val = k + 3
              · have hm : (i.val + 1) % B.length = k + 4 := by
                  rw [hk3i, Nat.mod_eq_of_lt (by omega)]
                rw [hE_congr hk3i i.isLt (by omega),
                    hEr_chain (k + 3) (by omega) (by omega) (by omega)] at hp1
                rw [hE_congr hm _ (by omega)] at hp2
                have c1 := hGEdgeProps (k + 3 - (k + 3)) (by omega) hp1
                have c2 := hEk4_props (by omega) hp2
                rw [hGetCongr B _ (k + 4) hm _ (by omega), hBr (k + 4) (by omega) (by omega),
                    hGetCongr G _ 0 (by omega) _ h0]
                exact c2.2.2.2.2 c1.2.2.1
              · by_cases hk4i : i.val = k + 4
                · have hm : (i.val + 1) % B.length = 0 := by
                    have heq : i.val + 1 = B.length := by omega
                    rw [heq, Nat.mod_self]
                  rw [hE_congr hk4i i.isLt (by omega)] at hp1
                  rw [hE_congr hm _ (by omega)] at hp2
                  have c1 := hEk4_props (by omega) hp1
                  have c2 := hE0_props (by omega) hp2
                  rw [hGetCongr B _ 0 hm _ (by omega), hB0 (by omega)]
                  exact c1.2.2.2.1 (by linarith [c2.1])
                · have hm : (i.val + 1) % B.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                  rw [hEr_chain i.val (by omega) (by omega) i.isLt] at hp1
                  rw [hE_congr hm _ (by omega),
                      hEr_chain (i.val + 1) (by omega) (by omega) (by omega)] at hp2
                  set m₀ : ℕ := k + 3 - (i.val + 1)
                  have hm₀_lt : m₀ < G.length := by omega
                  have hm₀1 : (m₀ + 1) % G.length = k + 3 - i.val := by
                    rw [Nat.mod_eq_of_lt (by omega)]; omega
                  have hm₀2 : (m₀ + 2) % G.length = (k + 3 - i.val + 1) % G.length := by
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                  have hg1 : G[k + 3 - i.val]'(by omega) =
                      G[(m₀ + 1) % G.length]'(Nat.mod_lt _ h0) :=
                    hGetCongr G _ _ hm₀1.symm _ _
                  have hg2 : G[(k + 3 - i.val + 1) % G.length]'(Nat.mod_lt _ h0) =
                      G[(m₀ + 2) % G.length]'(Nat.mod_lt _ h0) :=
                    hGetCongr G _ _ hm₀2.symm _ _
                  have hg1' : G[(k + 3 - (i.val + 1) + 1) % G.length]'(Nat.mod_lt _ h0) =
                      G[(m₀ + 1) % G.length]'(Nat.mod_lt _ h0) :=
                    hGetCongr G _ _ rfl _ _
                  rw [hg1, hg2] at hp1
                  rw [hg1'] at hp2
                  have hsub := hG.2.2.1 ⟨m₀, hm₀_lt⟩ ⟨hp2, hp1⟩
                  rw [Set.mem_singleton_iff] at hsub
                  rw [hGetCongr B _ (i.val + 1) hm _ (by omega),
                      hBr (i.val + 1) (by omega) (by omega)]
                  exact hsub.trans (hGetCongr G _ _ (by rw [hm₀1]; omega) _ _)
    · have hDisjLt : ∀ (r s : ℕ) (hr : r < B.length) (hs : s < B.length),
          r + 1 < s → ¬(r = 0 ∧ s = k + 4) → Disjoint (E r hr) (E s hs) := by
        intro r s hr hs hrs hnot0k4
        rw [Set.disjoint_left]
        intro p hpr hps
        by_cases hr0 : r = 0
        · rw [hE_congr hr0 hr (by omega)] at hpr
          have c0 := hE0_props (by omega) hpr
          have hsk4 : s < k + 4 := by omega
          by_cases hs2 : s = 2
          · rw [hE_congr hs2 hs (by omega)] at hps
            linarith [(hE2_props (by omega) hps).1, c0.1]
          · by_cases hs3 : s = 3
            · rw [hE_congr hs3 hs (by omega)] at hps
              linarith [(hE3_props (by omega) hps).2.1, c0.1]
            · rw [hEr_chain s (by omega) hsk4 hs] at hps
              linarith [(abs_lt.mp (hGEdgeProps (k + 3 - s) (by omega) hps).1).1, c0.1]
        · by_cases hr1 : r = 1
          · rw [hE_congr hr1 hr (by omega)] at hpr
            have c1 := hE1_props (by omega) hpr
            by_cases hs3 : s = 3
            · rw [hE_congr hs3 hs (by omega)] at hps
              linarith [(hE3_props (by omega) hps).1, c1.1]
            · by_cases hsk4 : s = k + 4
              · rw [hE_congr hsk4 hs (by omega)] at hps
                linarith [(hEk4_props (by omega) hps).1, c1.1]
              · rw [hEr_chain s (by omega) (by omega) hs] at hps
                linarith [(abs_lt.mp (hGEdgeProps (k + 3 - s) (by omega) hps).2.1).1, c1.1]
          · by_cases hr2 : r = 2
            · rw [hE_congr hr2 hr (by omega)] at hpr
              have c2 := hE2_props (by omega) hpr
              by_cases hsk4 : s = k + 4
              · rw [hE_congr hsk4 hs (by omega)] at hps
                linarith [(hEk4_props (by omega) hps).2.2.1, c2.1]
              · rw [hEr_chain s (by omega) (by omega) hs] at hps
                linarith [(abs_lt.mp (hGEdgeProps (k + 3 - s) (by omega) hps).1).2, c2.1]
            · by_cases hr3 : r = 3
              · rw [hE_congr hr3 hr (by omega)] at hpr
                have c3 := hE3_props (by omega) hpr
                by_cases hsk4 : s = k + 4
                · rw [hE_congr hsk4 hs (by omega)] at hps
                  linarith [c3.2.1, (hEk4_props (by omega) hps).2.2.1, hSpr]
                · rw [hEr_chain s (by omega) (by omega) hs] at hps
                  set ms : ℕ := k + 3 - s
                  have hms_lt : ms < G.length := by omega
                  have cs := hGEdgeProps ms hms_lt hps
                  have hp_eq : p = G[k]'hk := c3.2.2.2.1 cs.2.2.2
                  rw [hp_eq] at hps
                  have hfaith := hVertEdgeFaith G hG ⟨k, hk⟩ ⟨ms, hms_lt⟩ hps
                  dsimp only at hfaith
                  have hms_mod : (ms + 1) % G.length = ms + 1 := Nat.mod_eq_of_lt (by omega)
                  rw [hms_mod] at hfaith
                  omega
              · rw [hEr_chain r (by omega) (by omega) hr] at hpr
                set mr : ℕ := k + 3 - r
                have hmr_lt : mr < G.length := by omega
                by_cases hsk4 : s = k + 4
                · rw [hE_congr hsk4 hs (by omega)] at hps
                  have cr := hGEdgeProps mr hmr_lt hpr
                  have ck4 := hEk4_props (by omega) hps
                  have hp_eq : p = G[0]'h0 := ck4.2.2.2.2 cr.2.2.1
                  rw [hp_eq] at hpr
                  have hfaith := hVertEdgeFaith G hG ⟨0, h0⟩ ⟨mr, hmr_lt⟩ hpr
                  dsimp only at hfaith
                  have hmr_mod : (mr + 1) % G.length = mr + 1 := Nat.mod_eq_of_lt (by omega)
                  rw [hmr_mod] at hfaith
                  omega
                · rw [hEr_chain s (by omega) (by omega) hs] at hps
                  set ms : ℕ := k + 3 - s
                  have hms_lt : ms < G.length := by omega
                  have hmr_mod : (mr + 1) % G.length = mr + 1 := Nat.mod_eq_of_lt (by omega)
                  have hms_mod : (ms + 1) % G.length = ms + 1 := Nat.mod_eq_of_lt (by omega)
                  have hdisj := hG.2.2.2 ⟨mr, hmr_lt⟩ ⟨ms, hms_lt⟩
                    (by dsimp; omega) (by dsimp; rw [hmr_mod]; omega) (by dsimp; rw [hms_mod]; omega)
                  exact Set.disjoint_left.mp hdisj hpr hps
      intro i j hij hij1 hji1
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · have hnot1 : i.val + 1 < j.val := by
          by_contra hle
          have heq1 : (i.val + 1) % B.length = j.val := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          exact hij1 heq1
        have hnot0k4 : ¬(i.val = 0 ∧ j.val = k + 4) := by
          rintro ⟨hi0, hjk4⟩
          apply hji1
          have heq1 : j.val + 1 = B.length := by omega
          rw [heq1, Nat.mod_self, hi0]
        exact hDisjLt i.val j.val i.isLt j.isLt hnot1 hnot0k4
      · exact (hij heq).elim
      · have hnot1 : j.val + 1 < i.val := by
          by_contra hle
          have heq1 : (j.val + 1) % B.length = i.val := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          exact hji1 heq1
        have hnot0k4 : ¬(j.val = 0 ∧ i.val = k + 4) := by
          rintro ⟨hj0, hik4⟩
          apply hij1
          have heq1 : i.val + 1 = B.length := by omega
          rw [heq1, Nat.mod_self, hj0]
        exact (hDisjLt j.val i.val j.isLt i.isLt hnot1 hnot0k4).symm

  have hNegMemSeg : ∀ {a b p : ℝ × ℝ},
      p ∈ segment ℝ (-a) (-b) ↔ -p ∈ segment ℝ a b := by
    clear * -
    intro a b p
    simp only [segment_eq_image, Set.mem_image]
    constructor
    · rintro ⟨θ, hθ, heq⟩
      refine ⟨θ, hθ, ?_⟩
      ext <;> simp [← heq, smul_eq_mul] <;> ring
    · rintro ⟨θ, hθ, heq⟩
      refine ⟨θ, hθ, ?_⟩
      have hp : p = -(-p) := (neg_neg p).symm
      rw [hp, ← heq]
      ext <;> simp [smul_eq_mul] <;> ring

  have hNegSimple : ∀ (L : List (ℝ × ℝ)), IsSimplePoly2D L →
      IsSimplePoly2D (L.map (fun p => -p)) := by
    clear * - hNegMemSeg
    intro L hL
    have hlen : (L.map (fun p => -p)).length = L.length := List.length_map _
    refine ⟨by rw [hlen]; exact hL.1, ?_, ?_, ?_⟩
    · intro i
      have hi : i.val < L.length := by rw [← hlen]; exact i.isLt
      simp only [List.getElem_map, hlen]
      intro heq
      exact hL.2.1 ⟨i.val, hi⟩ (neg_inj.mp heq)
    · intro i p hp
      have hi : i.val < L.length := by rw [← hlen]; exact i.isLt
      simp only [List.getElem_map, hlen] at hp ⊢
      rcases hp with ⟨hp1, hp2⟩
      rw [hNegMemSeg] at hp1 hp2
      have hsub := hL.2.2.1 ⟨i.val, hi⟩ ⟨hp1, hp2⟩
      rw [Set.mem_singleton_iff] at hsub ⊢
      calc p = -(-p) := (neg_neg p).symm
        _ = -L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by rw [hsub]
    · intro i j hij hij1 hji1
      have hi : i.val < L.length := by rw [← hlen]; exact i.isLt
      have hj : j.val < L.length := by rw [← hlen]; exact j.isLt
      have hij1' : (i.val + 1) % L.length ≠ j.val := by
        intro heq; apply hij1; simpa only [hlen] using heq
      have hji1' : (j.val + 1) % L.length ≠ i.val := by
        intro heq; apply hji1; simpa only [hlen] using heq
      rw [Set.disjoint_left]
      intro p hp1 hp2
      simp only [List.getElem_map, hlen] at hp1 hp2
      rw [hNegMemSeg] at hp1 hp2
      exact Set.disjoint_left.mp (hL.2.2.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hij1' hji1') hp1 hp2

  set M : ℕ := Q_out''.length
  have hM3 : 3 ≤ M := hSimp_Qout.1
  set R_k : List (ℝ × ℝ) := rotList2D Q_out'' k_max
  have hRk_len : R_k.length = M := by
    simp [R_k, rotList2D, List.length_drop, List.length_take]
    omega
  have hRk_get : ∀ (r : ℕ) (hr : r < R_k.length),
      R_k[r]'hr = Q_out''[(r + k_max) % M]'(Nat.mod_lt _ hq0) := by
    intro r hr
    have hdrop_len : (Q_out''.drop k_max).length = M - k_max := List.length_drop
    by_cases hlt : r < M - k_max
    · have hlt' : r < (Q_out''.drop k_max).length := by rw [hdrop_len]; exact hlt
      have h1 : R_k[r]'hr = (Q_out''.drop k_max)[r]'hlt' :=
        List.getElem_append_left (as := Q_out''.drop k_max) (bs := Q_out''.take k_max) hlt'
      rw [h1, List.getElem_drop]
      exact hGetCongr Q_out'' _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega) _ _
    · have hge : (Q_out''.drop k_max).length ≤ r := by rw [hdrop_len]; omega
      have h1 : R_k[r]'hr = (Q_out''.take k_max)[r - (Q_out''.drop k_max).length]'(by
          rw [hdrop_len, List.length_take]; omega) :=
        List.getElem_append_right (as := Q_out''.drop k_max) (bs := Q_out''.take k_max) hge
      rw [h1, List.getElem_take]
      have hmod : (r + k_max) % M = r - (Q_out''.drop k_max).length := by
        rw [hdrop_len]
        have heq : r + k_max = (r - (M - k_max)) + M := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact hGetCongr Q_out'' _ _ hmod.symm _ _

  have hRk_mem : ∀ v : ℝ × ℝ, v ∈ R_k ↔ v ∈ Q_out'' := by
    intro v
    dsimp only [R_k, rotList2D]
    conv_rhs => rw [← List.take_append_drop k_max Q_out'']
    exact List.perm_append_comm.mem_iff

  have hRk0 : ∀ h : 0 < R_k.length, R_k[0]'h = Q_out''[k_max]'hqk := by
    intro h; rw [hRk_get 0 h]
    exact hGetCongr Q_out'' _ _ (by simp [Nat.mod_eq_of_lt hqk]) _ hqk

  have hRktop : ∀ h : M - k_max < R_k.length, R_k[M - k_max]'h = Q_out''[0]'hq0 := by
    intro h; rw [hRk_get (M - k_max) h]
    have hmod : (M - k_max + k_max) % M = 0 := by
      have heq : M - k_max + k_max = M := by omega
      rw [heq, Nat.mod_self]
    exact hGetCongr Q_out'' _ _ hmod _ hq0

  have hShiftInj : ∀ {a b : ℕ}, a < M → b < M → (a + k_max) % M = (b + k_max) % M → a = b := by
    intro a b ha hb heq
    have h1 : ((a + k_max) % M + (M - k_max)) % M = ((b + k_max) % M + (M - k_max)) % M := by
      rw [heq]
    rw [Nat.mod_add_mod, Nat.mod_add_mod] at h1
    have ha' : a + k_max + (M - k_max) = a + M := by omega
    have hb' : b + k_max + (M - k_max) = b + M := by omega
    rw [ha', hb', Nat.add_mod_right, Nat.add_mod_right,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
    exact h1

  have hSimp_Rk : IsSimplePoly2D R_k := by
    have hNextIdx : ∀ (r d : ℕ), ((r + d) % M + k_max) % M = ((r + k_max) % M + d) % M := by
      intro r d
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1; omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i
      set i' : Fin M := ⟨(i.val + k_max) % M, Nat.mod_lt _ hq0⟩
      have h1 : R_k[i.val]'i.isLt = Q_out''[i'.val]'i'.isLt := hRk_get i.val i.isLt
      have h2 : R_k[(i.val + 1) % R_k.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          Q_out''[(i'.val + 1) % M]'(Nat.mod_lt _ hq0) := by
        rw [hRk_get]
        exact hGetCongr Q_out'' _ _ (by simp only [hRk_len]; exact hNextIdx i.val 1) _ _
      rw [h1, h2]
      exact hSimp_Qout.2.1 i'
    · intro i p hp
      set i' : Fin M := ⟨(i.val + k_max) % M, Nat.mod_lt _ hq0⟩
      have h1 : R_k[i.val]'i.isLt = Q_out''[i'.val]'i'.isLt := hRk_get i.val i.isLt
      have h2 : R_k[(i.val + 1) % R_k.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          Q_out''[(i'.val + 1) % M]'(Nat.mod_lt _ hq0) := by
        rw [hRk_get]
        exact hGetCongr Q_out'' _ _ (by simp only [hRk_len]; exact hNextIdx i.val 1) _ _
      have h3 : R_k[(i.val + 2) % R_k.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          Q_out''[(i'.val + 2) % M]'(Nat.mod_lt _ hq0) := by
        rw [hRk_get]
        exact hGetCongr Q_out'' _ _ (by simp only [hRk_len]; exact hNextIdx i.val 2) _ _
      rw [h1, h2] at hp
      rw [h3] at hp
      rw [h2]
      exact hSimp_Qout.2.2.1 i' hp
    · intro i j hij hij1 hji1
      set i' : Fin M := ⟨(i.val + k_max) % M, Nat.mod_lt _ hq0⟩
      set j' : Fin M := ⟨(j.val + k_max) % M, Nat.mod_lt _ hq0⟩
      have hi1 : R_k[i.val]'i.isLt = Q_out''[i'.val]'i'.isLt := hRk_get i.val i.isLt
      have hi2 : R_k[(i.val + 1) % R_k.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          Q_out''[(i'.val + 1) % M]'(Nat.mod_lt _ hq0) := by
        rw [hRk_get]
        exact hGetCongr Q_out'' _ _ (by simp only [hRk_len]; exact hNextIdx i.val 1) _ _
      have hj1 : R_k[j.val]'j.isLt = Q_out''[j'.val]'j'.isLt := hRk_get j.val j.isLt
      have hj2 : R_k[(j.val + 1) % R_k.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
          Q_out''[(j'.val + 1) % M]'(Nat.mod_lt _ hq0) := by
        rw [hRk_get]
        exact hGetCongr Q_out'' _ _ (by simp only [hRk_len]; exact hNextIdx j.val 1) _ _
      rw [hi1, hi2, hj1, hj2]
      refine hSimp_Qout.2.2.2 i' j' ?_ ?_ ?_
      · intro heq; exact hij (hShiftInj (by omega) (by omega) heq)
      · intro heq
        rw [← hNextIdx i.val 1] at heq
        have h := hShiftInj (Nat.mod_lt _ hq0) (by omega) heq
        rw [← hRk_len] at h; exact hij1 h
      · intro heq
        rw [← hNextIdx j.val 1] at heq
        have h := hShiftInj (Nat.mod_lt _ hq0) (by omega) heq
        rw [← hRk_len] at h; exact hji1 h

  dsimp only
  set q_min : ℝ × ℝ := Q_out''[0]'hq0
  set q_max : ℝ × ℝ := Q_out''[k_max]'hqk
  set y_L : ℝ := q_min.2
  set y_R : ℝ := q_max.2
  set w_L : ℝ × ℝ := (-R₀, y_L)
  set SW : ℝ × ℝ := (-R₀, -R₀)
  set SE : ℝ × ℝ := (R₀, -R₀)
  set w_R : ℝ × ℝ := (R₀, y_R)
  set NE : ℝ × ℝ := (R₀, R₀)
  set NW : ℝ × ℝ := (-R₀, R₀)
  set P_bot : List (ℝ × ℝ) := [w_L, SW, SE, w_R] ++ (Q_out''.take (k_max + 1)).reverse
  set P_top : List (ℝ × ℝ) := [w_R, NE, NW, w_L] ++ (R_k.take (M - k_max + 1)).reverse

  obtain ⟨hBot_len, hBot0, hBot1, hBot2, hBot3, hBotr, hBot_mem4⟩ :=
    hQuadIdx P_bot w_L SW SE w_R Q_out'' k_max rfl hk_lo hqk
  obtain ⟨hTop_len, hTop0, hTop1, hTop2, hTop3, hTopr, hTop_mem4⟩ :=
    hQuadIdx P_top w_R NE NW w_L R_k (M - k_max) rfl (by omega) (by omega)

  have hqmin_b := hBound_Qout q_min (List.getElem_mem hq0)
  have hqmax_b := hBound_Qout q_max (List.getElem_mem hqk)
  rcases abs_lt.mp hqmin_b.1 with ⟨hqminx_lo, hqminx_hi⟩
  rcases abs_lt.mp hqmin_b.2 with ⟨hyL_lo, hyL_hi⟩
  rcases abs_lt.mp hqmax_b.1 with ⟨hqmaxx_lo, hqmaxx_hi⟩
  rcases abs_lt.mp hqmax_b.2 with ⟨hyR_lo, hyR_hi⟩

  have hSimp_Pbot : IsSimplePoly2D P_bot :=
    hBotBridgeSimple Q_out'' k_max hSimp_Qout hBound_Qout hk_lo hq0 hqk hSpread hX_Qout

  set G_neg : List (ℝ × ℝ) := R_k.map (fun p => -p)
  have hGneg_len : G_neg.length = M := by simp [G_neg, hRk_len]
  have hGneg0_lt : 0 < G_neg.length := by omega
  have hGnegk_lt : M - k_max < G_neg.length := by omega
  have hGneg0 : G_neg[0]'hGneg0_lt = -q_max := by
    simp only [G_neg, List.getElem_map]
    rw [hRk0 (by omega)]
  have hGnegk : G_neg[M - k_max]'hGnegk_lt = -q_min := by
    simp only [G_neg, List.getElem_map]
    rw [hRktop (by omega)]

  have hSimp_Bneg : IsSimplePoly2D
      ([(-R₀, (G_neg[0]'hGneg0_lt).2), (-R₀, -R₀), (R₀, -R₀),
        (R₀, (G_neg[M - k_max]'hGnegk_lt).2)] ++ (G_neg.take (M - k_max + 1)).reverse) := by
    refine hBotBridgeSimple G_neg (M - k_max) (hNegSimple R_k hSimp_Rk) ?_ (by omega)
      hGneg0_lt hGnegk_lt ?_ ?_
    · intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      obtain ⟨h1, h2⟩ := hBound_Qout q ((hRk_mem q).mp hq)
      simpa using And.intro h1 h2
    · rw [hGneg0, hGnegk]
      dsimp only [Prod.fst_neg]
      linarith [hSpread]
    · intro v hv
      rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
      obtain ⟨h1, h2⟩ := hX_Qout q ((hRk_mem q).mp hq)
      rw [hGneg0, hGnegk]
      dsimp only [Prod.fst_neg]
      exact ⟨by linarith, by linarith⟩

  have hMapNegEq :
      (([(-R₀, (G_neg[0]'hGneg0_lt).2), (-R₀, -R₀), (R₀, -R₀),
         (R₀, (G_neg[M - k_max]'hGnegk_lt).2)] ++
        (G_neg.take (M - k_max + 1)).reverse).map (fun p => -p)) = P_top := by
    rw [hGneg0, hGnegk]
    simp only [Prod.snd_neg, List.map_append, List.map_cons, List.map_nil,
      Prod.neg_mk, neg_neg, List.map_reverse]
    congr 1
    dsimp only [G_neg]
    rw [← List.map_take, List.map_map]
    have hcomp : ((fun p : ℝ × ℝ => -p) ∘ fun p : ℝ × ℝ => -p) = id := by
      funext p; exact neg_neg p
    rw [hcomp, List.map_id]

  have hSimp_Ptop : IsSimplePoly2D P_top := by
    rw [← hMapNegEq]
    exact hNegSimple _ hSimp_Bneg

  have hVerts_Pbot : ∀ v ∈ P_bot, v ∈ Q_out'' ∨
      v ∈ ([(-R₀, -R₀), (R₀, -R₀), (R₀, y_R), (R₀, R₀), (-R₀, R₀), (-R₀, y_L)] : List (ℝ × ℝ)) := by
    intro v hv
    rcases hBot_mem4 v hv with h4 | hQ
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 ⊢
      rcases h4 with rfl | rfl | rfl | rfl <;> tauto
    · exact Or.inl hQ

  have hVerts_Ptop : ∀ v ∈ P_top, v ∈ Q_out'' ∨
      v ∈ ([(-R₀, -R₀), (R₀, -R₀), (R₀, y_R), (R₀, R₀), (-R₀, R₀), (-R₀, y_L)] : List (ℝ × ℝ)) := by
    intro v hv
    rcases hTop_mem4 v hv with h4 | hR
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 ⊢
      rcases h4 with rfl | rfl | rfl | rfl <;> tauto
    · exact Or.inl ((hRk_mem v).mp hR)

  have hwRayQuad : ∀ (B : List (ℝ × ℝ)) (a₀ a₁ a₂ a₃ : ℝ × ℝ) (G : List (ℝ × ℝ)) (k : ℕ),
      B = [a₀, a₁, a₂, a₃] ++ (G.take (k + 1)).reverse →
      1 ≤ k → ∀ (h0 : 0 < G.length) (hk : k < G.length) (x : ℝ × ℝ),
      wRay B x =
        edgeCrossInt a₀ a₁ x + edgeCrossInt a₁ a₂ x +
        edgeCrossInt a₂ a₃ x + edgeCrossInt a₃ (G[k]'hk) x -
        (∑ m : Fin k, edgeCrossInt (G[m.val]'(by omega)) (G[m.val + 1]'(by omega)) x) +
        edgeCrossInt (G[0]'h0) a₀ x := by
    clear * - hWind hGetCongr hQuadIdx
    intro B a₀ a₁ a₂ a₃ G k hBdef hk1 h0 hk x
    obtain ⟨hBlen, hB0, hB1, hB2, hB3, hBr, _⟩ := hQuadIdx B a₀ a₁ a₂ a₃ G k hBdef hk1 hk
    have hBpos : 0 < B.length := by omega
    let term : Fin B.length → ℤ := fun i =>
      edgeCrossInt (B[i.val]'i.isLt)
        (B[(i.val + 1) % B.length]'(Nat.mod_lt _ hBpos)) x
    have hw : wRay B x = ∑ i : Fin B.length, term i := (Fin.sum_univ_def term).symm
    have hBlen' : (4 + k) + 1 = B.length := by omega
    rw [hw, ← Fin.sum_congr' term hBlen', Fin.sum_univ_castSucc, Fin.sum_univ_add,
        Fin.sum_univ_four]
    have ht0 : term (Fin.cast hBlen' (Fin.castAdd k (0 : Fin 4)).castSucc) =
        edgeCrossInt a₀ a₁ x := by
      dsimp only [term, Fin.val_cast, Fin.val_castSucc, Fin.val_castAdd, Fin.val_zero]
      have hm : (0 + 1) % B.length = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hB0, hGetCongr B _ 1 hm _ (by omega), hB1]
    have ht1 : term (Fin.cast hBlen' (Fin.castAdd k (1 : Fin 4)).castSucc) =
        edgeCrossInt a₁ a₂ x := by
      dsimp only [term, Fin.val_cast, Fin.val_castSucc, Fin.val_castAdd, Fin.val_one]
      have hm : (1 + 1) % B.length = 2 := Nat.mod_eq_of_lt (by omega)
      rw [hB1, hGetCongr B _ 2 hm _ (by omega), hB2]
    have ht2 : term (Fin.cast hBlen' (Fin.castAdd k (2 : Fin 4)).castSucc) =
        edgeCrossInt a₂ a₃ x := by
      dsimp only [term, Fin.val_cast, Fin.val_castSucc, Fin.val_castAdd]
      have hv : ((2 : Fin 4) : ℕ) = 2 := rfl
      simp only [hv]
      have hm : (2 + 1) % B.length = 3 := Nat.mod_eq_of_lt (by omega)
      rw [hB2, hGetCongr B _ 3 hm _ (by omega), hB3]
    have ht3 : term (Fin.cast hBlen' (Fin.castAdd k (3 : Fin 4)).castSucc) =
        edgeCrossInt a₃ (G[k]'hk) x := by
      dsimp only [term, Fin.val_cast, Fin.val_castSucc, Fin.val_castAdd]
      have hv : ((3 : Fin 4) : ℕ) = 3 := rfl
      simp only [hv]
      have hm : (3 + 1) % B.length = 4 := Nat.mod_eq_of_lt (by omega)
      rw [hB3, hGetCongr B _ 4 hm _ (by omega), hBr 4 (by omega) (by omega),
          hGetCongr G _ k (by omega) _ hk]
    have htLast : term (Fin.cast hBlen' (Fin.last (4 + k))) =
        edgeCrossInt (G[0]'h0) a₀ x := by
      dsimp only [term, Fin.val_cast, Fin.val_last]
      have hm : (4 + k + 1) % B.length = 0 := by rw [hBlen', Nat.mod_self]
      rw [hBr (4 + k) (by omega) (by omega), hGetCongr G _ 0 (by omega) _ h0,
          hGetCongr B _ 0 hm _ (by omega), hB0]
    have hMid : (∑ j : Fin k, term (Fin.cast hBlen' (Fin.natAdd 4 j).castSucc)) =
        - (∑ m : Fin k, edgeCrossInt (G[m.val]'(by omega)) (G[m.val + 1]'(by omega)) x) := by
      have h1 : (∑ j : Fin k, term (Fin.cast hBlen' (Fin.natAdd 4 j).castSucc)) =
          ∑ j : Fin k, edgeCrossInt (G[k - j.val]'(by omega)) (G[k - 1 - j.val]'(by omega)) x := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [term, Fin.val_cast, Fin.val_castSucc, Fin.val_natAdd]
        have hm : (4 + j.val + 1) % B.length = 4 + j.val + 1 := Nat.mod_eq_of_lt (by omega)
        have ha_j : B[4 + j.val]'(by omega) = G[k - j.val]'(by omega) := by
          rw [hBr (4 + j.val) (by omega) (by omega)]
          exact hGetCongr G (k + 4 - (4 + j.val)) (k - j.val) (by omega) _ _
        have hb_j : B[(4 + j.val + 1) % B.length]'(Nat.mod_lt _ hBpos) =
            G[k - 1 - j.val]'(by omega) := by
          rw [hGetCongr B _ (4 + j.val + 1) hm _ (by omega),
              hBr (4 + j.val + 1) (by omega) (by omega)]
          exact hGetCongr G (k + 4 - (4 + j.val + 1)) (k - 1 - j.val) (by omega) _ _
        rw [ha_j, hb_j]
      let revK : Fin k ≃ Fin k := {
        toFun := fun m => ⟨k - 1 - m.val, by omega⟩
        invFun := fun m => ⟨k - 1 - m.val, by omega⟩
        left_inv := fun m => Fin.ext (by dsimp; omega)
        right_inv := fun m => Fin.ext (by dsimp; omega)
      }
      rw [h1, ← Equiv.sum_comp revK]
      have h2 : (∑ m : Fin k, edgeCrossInt (G[k - (revK m).val]'(by omega))
            (G[k - 1 - (revK m).val]'(by omega)) x) =
          ∑ m : Fin k, (- edgeCrossInt (G[m.val]'(by omega)) (G[m.val + 1]'(by omega)) x) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have ha : G[k - (revK m).val]'(by omega) = G[m.val + 1]'(by omega) :=
          hGetCongr G _ _ (by dsimp [revK]; omega) _ _
        have hb : G[k - 1 - (revK m).val]'(by omega) = G[m.val]'(by omega) :=
          hGetCongr G _ _ (by dsimp [revK]; omega) _ _
        rw [ha, hb, hWind.1]
      rw [h2, Finset.sum_neg_distrib]
    rw [ht0, ht1, ht2, ht3, hMid, htLast]
    omega

  have hWindSum : ∀ x : ℝ × ℝ,
      wRay Q_out'' x + wRay P_bot x + wRay P_top x = wRay (squareLoop2D R₀) x := by
    intro x
    have hBotW := hwRayQuad P_bot w_L SW SE w_R Q_out'' k_max rfl hk_lo hq0 hqk x
    have hTopW := hwRayQuad P_top w_R NE NW w_L R_k (M - k_max) rfl (by omega) (by omega) (by omega) x
    rw [hRk0 (by omega), hRktop (by omega)] at hTopW
    let termQ : Fin M → ℤ := fun i =>
      edgeCrossInt (Q_out''[i.val]'i.isLt)
        (Q_out''[(i.val + 1) % M]'(Nat.mod_lt _ hq0)) x
    have hwQ : wRay Q_out'' x = ∑ i : Fin M, termQ i := (Fin.sum_univ_def termQ).symm
    have hM_split : k_max + (M - k_max) = M := by omega
    rw [← Fin.sum_congr' termQ hM_split, Fin.sum_univ_add] at hwQ
    have hQ1 : (∑ m : Fin k_max, termQ (Fin.cast hM_split (Fin.castAdd (M - k_max) m))) =
        ∑ m : Fin k_max, edgeCrossInt (Q_out''[m.val]'(by omega))
          (Q_out''[m.val + 1]'(by omega)) x := by
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [termQ, Fin.val_cast, Fin.val_castAdd]
      have hm : (m.val + 1) % M = m.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hGetCongr Q_out'' _ (m.val + 1) hm _ (by omega)]
    have hQ2 : (∑ m : Fin (M - k_max), termQ (Fin.cast hM_split (Fin.natAdd k_max m))) =
        ∑ m : Fin (M - k_max), edgeCrossInt (R_k[m.val]'(by omega))
          (R_k[m.val + 1]'(by omega)) x := by
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [termQ, Fin.val_cast, Fin.val_natAdd]
      rw [hRk_get m.val (by omega), hRk_get (m.val + 1) (by omega)]
      have h1 : Q_out''[k_max + m.val]'(by omega) =
          Q_out''[(m.val + k_max) % M]'(Nat.mod_lt _ hq0) :=
        hGetCongr Q_out'' _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega) _ _
      have h2 : Q_out''[(k_max + m.val + 1) % M]'(Nat.mod_lt _ hq0) =
          Q_out''[(m.val + 1 + k_max) % M]'(Nat.mod_lt _ hq0) :=
        hGetCongr Q_out'' _ _ (by congr 1; omega) _ _
      rw [h1, h2]
    rw [hQ1, hQ2] at hwQ
    have hSubEast : edgeCrossInt SE w_R x + edgeCrossInt w_R NE x = edgeCrossInt SE NE x := by
      refine hWind.2.1 SE NE w_R x ?_
      rw [segment_eq_image]
      refine ⟨(y_R + R₀) / (2 * R₀), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith) (by linarith)
      · exact (div_le_one (by linarith)).mpr (by linarith)
      · have hR0_ne : R₀ ≠ 0 := by linarith
        ext <;> dsimp [SE, NE, w_R] <;> field_simp <;> ring
    have hSubWest : edgeCrossInt NW w_L x + edgeCrossInt w_L SW x = edgeCrossInt NW SW x := by
      refine hWind.2.1 NW SW w_L x ?_
      rw [segment_eq_image]
      refine ⟨(R₀ - y_L) / (2 * R₀), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith) (by linarith)
      · exact (div_le_one (by linarith)).mpr (by linarith)
      · have hR0_ne : R₀ ≠ 0 := by linarith
        ext <;> dsimp [NW, SW, w_L] <;> field_simp <;> ring
    have hBr1 : edgeCrossInt (Q_out''[k_max]'hqk) w_R x =
        - edgeCrossInt w_R (Q_out''[k_max]'hqk) x := hWind.1 _ _ _
    have hBr2 : edgeCrossInt w_L (Q_out''[0]'hq0) x =
        - edgeCrossInt (Q_out''[0]'hq0) w_L x := hWind.1 _ _ _
    have hwSq : wRay (squareLoop2D R₀) x =
        edgeCrossInt SE NE x + edgeCrossInt NE NW x +
        edgeCrossInt NW SW x + edgeCrossInt SW SE x := by
      let termS : Fin (squareLoop2D R₀).length → ℤ := fun i =>
        edgeCrossInt ((squareLoop2D R₀)[i.val]'i.isLt)
          ((squareLoop2D R₀)[(i.val + 1) % (squareLoop2D R₀).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x
      change ((List.finRange (squareLoop2D R₀).length).map termS).sum = _
      rw [← Fin.sum_univ_def termS]
      change (∑ i : Fin 4, termS i) = _
      rw [Fin.sum_univ_four]
      simp [squareLoop2D, SE, NE, NW, SW]
    dsimp only [q_min, q_max] at hTopW
    rw [hwQ, hBotW, hTopW, hwSq, hBr1, hBr2]
    omega

  have hWRayZeroLow : ∀ (L : List (ℝ × ℝ)) (x : ℝ × ℝ),
      (∀ v ∈ L, x.2 < v.2) → wRay L x = 0 := by
    clear * -
    intro L x hlow
    unfold wRay
    rw [← Fin.sum_univ_def]
    refine Finset.sum_eq_zero fun i _ => ?_
    have ha := hlow (L[i.val]'i.isLt) (List.getElem_mem i.isLt)
    have hb := hlow (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
      (List.getElem_mem _)
    unfold edgeCrossInt
    have h1 : ¬ ((L[i.val]'i.isLt).2 ≤ x.2 ∧
        x.2 < (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2) := by
      rintro ⟨h, _⟩; linarith
    have h2 : ¬ ((L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2 ≤ x.2 ∧
        x.2 < (L[i.val]'i.isLt).2) := by
      rintro ⟨h, _⟩; linarith
    simp [h1, h2]

  have hWRayZeroHigh : ∀ (L : List (ℝ × ℝ)) (x : ℝ × ℝ),
      (∀ v ∈ L, v.2 ≤ x.2) → wRay L x = 0 := by
    clear * -
    intro L x hhigh
    unfold wRay
    rw [← Fin.sum_univ_def]
    refine Finset.sum_eq_zero fun i _ => ?_
    have ha := hhigh (L[i.val]'i.isLt) (List.getElem_mem i.isLt)
    have hb := hhigh (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
      (List.getElem_mem _)
    unfold edgeCrossInt
    have h1 : ¬ ((L[i.val]'i.isLt).2 ≤ x.2 ∧
        x.2 < (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2) := by
      rintro ⟨_, h⟩; linarith
    have h2 : ¬ ((L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2 ≤ x.2 ∧
        x.2 < (L[i.val]'i.isLt).2) := by
      rintro ⟨_, h⟩; linarith
    simp [h1, h2]

  have hBotpos : 0 < P_bot.length := by omega
  have hToppos : 0 < P_top.length := by omega

  have hBotE0 : ∀ (i : Fin P_bot.length), i.val = 0 →
      segment ℝ (P_bot[i.val]'i.isLt)
        (P_bot[(i.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        segment ℝ w_L SW := by
    intro i hi
    have hm : (i.val + 1) % P_bot.length = 1 := by rw [hi, Nat.mod_eq_of_lt (by omega)]
    rw [hGetCongr P_bot _ 0 hi _ (by omega), hBot0,
        hGetCongr P_bot _ 1 hm _ (by omega), hBot1]

  have hBotE1 : ∀ (i : Fin P_bot.length), i.val = 1 →
      segment ℝ (P_bot[i.val]'i.isLt)
        (P_bot[(i.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        segment ℝ SW SE := by
    intro i hi
    have hm : (i.val + 1) % P_bot.length = 2 := by rw [hi, Nat.mod_eq_of_lt (by omega)]
    rw [hGetCongr P_bot _ 1 hi _ (by omega), hBot1,
        hGetCongr P_bot _ 2 hm _ (by omega), hBot2]

  have hBotE2 : ∀ (i : Fin P_bot.length), i.val = 2 →
      segment ℝ (P_bot[i.val]'i.isLt)
        (P_bot[(i.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        segment ℝ SE w_R := by
    intro i hi
    have hm : (i.val + 1) % P_bot.length = 3 := by rw [hi, Nat.mod_eq_of_lt (by omega)]
    rw [hGetCongr P_bot _ 2 hi _ (by omega), hBot2,
        hGetCongr P_bot _ 3 hm _ (by omega), hBot3]

  have hBotE3 : ∀ (i : Fin P_bot.length), i.val = 3 →
      segment ℝ (P_bot[i.val]'i.isLt)
        (P_bot[(i.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        segment ℝ q_max w_R := by
    intro i hi
    have hm : (i.val + 1) % P_bot.length = 4 := by rw [hi, Nat.mod_eq_of_lt (by omega)]
    rw [hGetCongr P_bot _ 3 hi _ (by omega), hBot3,
        hGetCongr P_bot _ 4 hm _ (by omega), hBotr 4 (by omega) (by omega),
        hGetCongr Q_out'' _ k_max (by omega) _ hqk, segment_symm]

  have hBotEk4 : ∀ (i : Fin P_bot.length), i.val = k_max + 4 →
      segment ℝ (P_bot[i.val]'i.isLt)
        (P_bot[(i.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        segment ℝ w_L q_min := by
    intro i hi
    have hm : (i.val + 1) % P_bot.length = 0 := by
      have heq : i.val + 1 = P_bot.length := by omega
      rw [heq, Nat.mod_self]
    rw [hGetCongr P_bot _ (k_max + 4) hi _ (by omega), hBotr (k_max + 4) (by omega) (by omega),
        hGetCongr Q_out'' _ 0 (by omega) _ hq0,
        hGetCongr P_bot _ 0 hm _ (by omega), hBot0, segment_symm]

  have hBotEr : ∀ (i : Fin P_bot.length) (_hi4 : 4 ≤ i.val) (_hik : i.val < k_max + 4),
      P_bot[i.val]'i.isLt = Q_out''[(k_max + 3 - i.val + 1) % M]'(Nat.mod_lt _ hq0) ∧
      P_bot[(i.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        Q_out''[k_max + 3 - i.val]'(by omega) ∧
      segment ℝ (P_bot[i.val]'i.isLt)
          (P_bot[(i.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        segment ℝ (Q_out''[k_max + 3 - i.val]'(by omega))
          (Q_out''[(k_max + 3 - i.val + 1) % M]'(Nat.mod_lt _ hq0)) := by
    intro i hi4 hik
    have hmB : (i.val + 1) % P_bot.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hmQ : (k_max + 3 - i.val + 1) % M = k_max + 4 - i.val := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hc : P_bot[i.val]'i.isLt = Q_out''[(k_max + 3 - i.val + 1) % M]'(Nat.mod_lt _ hq0) := by
      rw [hBotr i.val hi4 i.isLt]
      exact hGetCongr Q_out'' _ _ hmQ.symm _ _
    have hn : P_bot[(i.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        Q_out''[k_max + 3 - i.val]'(by omega) := by
      rw [hGetCongr P_bot _ (i.val + 1) hmB _ (by omega), hBotr (i.val + 1) (by omega) (by omega)]
      exact hGetCongr Q_out'' _ _ (by omega) _ _
    refine ⟨hc, hn, ?_⟩
    rw [hc, hn, segment_symm]

  have hTopE0 : ∀ (i : Fin P_top.length), i.val = 0 →
      segment ℝ (P_top[i.val]'i.isLt)
        (P_top[(i.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        segment ℝ w_R NE := by
    intro i hi
    have hm : (i.val + 1) % P_top.length = 1 := by rw [hi, Nat.mod_eq_of_lt (by omega)]
    rw [hGetCongr P_top _ 0 hi _ (by omega), hTop0,
        hGetCongr P_top _ 1 hm _ (by omega), hTop1]

  have hTopE1 : ∀ (i : Fin P_top.length), i.val = 1 →
      segment ℝ (P_top[i.val]'i.isLt)
        (P_top[(i.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        segment ℝ NE NW := by
    intro i hi
    have hm : (i.val + 1) % P_top.length = 2 := by rw [hi, Nat.mod_eq_of_lt (by omega)]
    rw [hGetCongr P_top _ 1 hi _ (by omega), hTop1,
        hGetCongr P_top _ 2 hm _ (by omega), hTop2]

  have hTopE2 : ∀ (i : Fin P_top.length), i.val = 2 →
      segment ℝ (P_top[i.val]'i.isLt)
        (P_top[(i.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        segment ℝ NW w_L := by
    intro i hi
    have hm : (i.val + 1) % P_top.length = 3 := by rw [hi, Nat.mod_eq_of_lt (by omega)]
    rw [hGetCongr P_top _ 2 hi _ (by omega), hTop2,
        hGetCongr P_top _ 3 hm _ (by omega), hTop3]

  have hTopE3 : ∀ (i : Fin P_top.length), i.val = 3 →
      segment ℝ (P_top[i.val]'i.isLt)
        (P_top[(i.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        segment ℝ w_L q_min := by
    intro i hi
    have hm : (i.val + 1) % P_top.length = 4 := by rw [hi, Nat.mod_eq_of_lt (by omega)]
    rw [hGetCongr P_top _ 3 hi _ (by omega), hTop3,
        hGetCongr P_top _ 4 hm _ (by omega), hTopr 4 (by omega) (by omega),
        hGetCongr R_k _ (M - k_max) (by omega) _ (by omega), hRktop]

  have hTopElast : ∀ (i : Fin P_top.length), i.val = M - k_max + 4 →
      segment ℝ (P_top[i.val]'i.isLt)
        (P_top[(i.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        segment ℝ q_max w_R := by
    intro i hi
    have hm : (i.val + 1) % P_top.length = 0 := by
      have heq : i.val + 1 = P_top.length := by omega
      rw [heq, Nat.mod_self]
    rw [hGetCongr P_top _ (M - k_max + 4) hi _ (by omega),
        hTopr (M - k_max + 4) (by omega) (by omega),
        hGetCongr R_k _ 0 (by omega) _ (by omega), hRk0,
        hGetCongr P_top _ 0 hm _ (by omega), hTop0]

  have hTopEr : ∀ (i : Fin P_top.length) (_hi4 : 4 ≤ i.val) (_hil : i.val < M - k_max + 4),
      P_top[i.val]'i.isLt = Q_out''[(M + 3 - i.val + 1) % M]'(Nat.mod_lt _ hq0) ∧
      P_top[(i.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        Q_out''[M + 3 - i.val]'(by omega) ∧
      segment ℝ (P_top[i.val]'i.isLt)
          (P_top[(i.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        segment ℝ (Q_out''[M + 3 - i.val]'(by omega))
          (Q_out''[(M + 3 - i.val + 1) % M]'(Nat.mod_lt _ hq0)) := by
    intro i hi4 hil
    have hmT : (i.val + 1) % P_top.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hc : P_top[i.val]'i.isLt = Q_out''[(M + 3 - i.val + 1) % M]'(Nat.mod_lt _ hq0) := by
      rw [hTopr i.val hi4 i.isLt, hRk_get _ (by omega)]
      exact hGetCongr Q_out'' _ _ (by congr 1; omega) _ _
    have hn : P_top[(i.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        Q_out''[M + 3 - i.val]'(by omega) := by
      rw [hGetCongr P_top _ (i.val + 1) hmT _ (by omega), hTopr (i.val + 1) (by omega) (by omega),
          hRk_get _ (by omega)]
      have hmQ : (M - k_max + 4 - (i.val + 1) + k_max) % M = M + 3 - i.val := by
        have heq : M - k_max + 4 - (i.val + 1) + k_max = M + 3 - i.val := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]
      exact hGetCongr Q_out'' _ _ hmQ _ _
    refine ⟨hc, hn, ?_⟩
    rw [hc, hn, segment_symm]

  have hQEdgeBound : ∀ (m : ℕ) (hm : m < M) {p : ℝ × ℝ},
      p ∈ segment ℝ (Q_out''[m]'hm) (Q_out''[(m + 1) % M]'(Nat.mod_lt _ hq0)) →
      |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 := by
    intro m hm p hp
    have hb1 := hBound_Qout (Q_out''[m]'hm) (List.getElem_mem hm)
    have hb2 := hBound_Qout (Q_out''[(m + 1) % M]'(Nat.mod_lt _ hq0)) (List.getElem_mem _)
    exact hSegBox hb1.1 hb1.2 hb2.1 hb2.2 hp

  have hPos_Pbot : ∃ x₁ : ℝ × ℝ, x₁ ∉ polyEdgeSet2D P_bot ∧ wRay P_bot x₁ = 1 := by
    set x₁ : ℝ × ℝ := (0, -(3 * R₀ / 4))
    refine ⟨x₁, ?_, ?_⟩
    · intro hmem
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hmem
      rcases hmem with ⟨i, hi_seg⟩
      by_cases hi0 : i.val = 0
      · rw [hBotE0 i hi0, segment_symm] at hi_seg
        linarith [(hSegVert (by linarith) hi_seg).1]
      · by_cases hi1 : i.val = 1
        · rw [hBotE1 i hi1] at hi_seg
          have h := hSegHorizPin (a_x := -R₀) (b_x := R₀) (y := -R₀) (by linarith) hi_seg
          dsimp [x₁] at h; linarith [h.1]
        · by_cases hi2 : i.val = 2
          · rw [hBotE2 i hi2] at hi_seg
            linarith [(hSegVert (by linarith) hi_seg).1]
          · by_cases hi3 : i.val = 3
            · rw [hBotE3 i hi3] at hi_seg
              have hqm : q_max = (q_max.1, y_R) := (Prod.mk.eta).symm
              rw [hqm] at hi_seg
              have h := hSegHorizPin (by linarith) hi_seg
              dsimp [x₁] at h; linarith [h.1]
            · by_cases hik4 : i.val = k_max + 4
              · rw [hBotEk4 i hik4] at hi_seg
                have hqm : q_min = (q_min.1, y_L) := (Prod.mk.eta).symm
                rw [hqm] at hi_seg
                have h := hSegHorizPin (by linarith) hi_seg
                dsimp [x₁] at h; linarith [h.1]
              · rw [(hBotEr i (by omega) (by omega)).2.2] at hi_seg
                have hb := hQEdgeBound (k_max + 3 - i.val) (by omega) hi_seg
                dsimp [x₁] at hb
                linarith [(abs_lt.mp hb.2).1]
    · have hwQ0 : wRay Q_out'' x₁ = 0 := by
        refine hWRayZeroLow Q_out'' x₁ fun v hv => ?_
        dsimp [x₁]; linarith [(abs_lt.mp (hBound_Qout v hv).2).1]
      have hwT0 : wRay P_top x₁ = 0 := by
        refine hWRayZeroLow P_top x₁ fun v hv => ?_
        dsimp [x₁]
        rcases hTop_mem4 v hv with h4 | hR
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
          rcases h4 with rfl | rfl | rfl | rfl <;> dsimp [w_R, NE, NW, w_L] <;> linarith
        · linarith [(abs_lt.mp (hBound_Qout v ((hRk_mem v).mp hR)).2).1]
      have hwSq1 : wRay (squareLoop2D R₀) x₁ = 1 := by
        refine hWind.2.2.2.2.2 R₀ (by linarith) x₁ ?_ ?_
        · dsimp [x₁]; rw [abs_zero]; linarith
        · dsimp [x₁]; rw [abs_neg, abs_of_pos (by linarith)]; linarith
      have hsum := hWindSum x₁
      omega

  have hPos_Ptop : ∃ x₂ : ℝ × ℝ, x₂ ∉ polyEdgeSet2D P_top ∧ wRay P_top x₂ = 1 := by
    set x₂ : ℝ × ℝ := (0, 3 * R₀ / 4)
    refine ⟨x₂, ?_, ?_⟩
    · intro hmem
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hmem
      rcases hmem with ⟨i, hi_seg⟩
      by_cases hi0 : i.val = 0
      · rw [hTopE0 i hi0] at hi_seg
        linarith [(hSegVert (by linarith) hi_seg).1]
      · by_cases hi1 : i.val = 1
        · rw [hTopE1 i hi1, segment_symm] at hi_seg
          have h := hSegHorizPin (a_x := -R₀) (b_x := R₀) (y := R₀) (by linarith) hi_seg
          dsimp [x₂] at h; linarith [h.1]
        · by_cases hi2 : i.val = 2
          · rw [hTopE2 i hi2, segment_symm] at hi_seg
            linarith [(hSegVert (by linarith) hi_seg).1]
          · by_cases hi3 : i.val = 3
            · rw [hTopE3 i hi3] at hi_seg
              have hqm : q_min = (q_min.1, y_L) := (Prod.mk.eta).symm
              rw [hqm] at hi_seg
              have h := hSegHorizPin (by linarith) hi_seg
              dsimp [x₂] at h; linarith [h.1]
            · by_cases hilast : i.val = M - k_max + 4
              · rw [hTopElast i hilast] at hi_seg
                have hqm : q_max = (q_max.1, y_R) := (Prod.mk.eta).symm
                rw [hqm] at hi_seg
                have h := hSegHorizPin (by linarith) hi_seg
                dsimp [x₂] at h; linarith [h.1]
              · rw [(hTopEr i (by omega) (by omega)).2.2] at hi_seg
                have hb := hQEdgeBound (M + 3 - i.val) (by omega) hi_seg
                dsimp [x₂] at hb
                linarith [(abs_lt.mp hb.2).2]
    · have hwQ0 : wRay Q_out'' x₂ = 0 := by
        refine hWRayZeroHigh Q_out'' x₂ fun v hv => ?_
        dsimp [x₂]; linarith [(abs_lt.mp (hBound_Qout v hv).2).2]
      have hwB0 : wRay P_bot x₂ = 0 := by
        refine hWRayZeroHigh P_bot x₂ fun v hv => ?_
        dsimp [x₂]
        rcases hBot_mem4 v hv with h4 | hQ
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
          rcases h4 with rfl | rfl | rfl | rfl <;> dsimp [w_L, SW, SE, w_R] <;> linarith
        · linarith [(abs_lt.mp (hBound_Qout v hQ).2).2]
      have hwSq1 : wRay (squareLoop2D R₀) x₂ = 1 := by
        refine hWind.2.2.2.2.2 R₀ (by linarith) x₂ ?_ ?_
        · dsimp [x₂]; rw [abs_zero]; linarith
        · dsimp [x₂]; rw [abs_of_pos (by linarith)]; linarith
      have hsum := hWindSum x₂
      omega

  have hRimEdges : ∀ s_rim ∈ vboxOuterRimSegs R₀ y_L y_R,
      (∃ m : Fin P_bot.length,
        segment ℝ s_rim.1 s_rim.2 =
          segment ℝ (P_bot[m.val]'m.isLt)
            (P_bot[(m.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) ∨
      (∃ m : Fin P_top.length,
        segment ℝ s_rim.1 s_rim.2 =
          segment ℝ (P_top[m.val]'m.isLt)
            (P_top[(m.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) := by
    intro s_rim hs
    simp only [vboxOuterRimSegs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨⟨1, by omega⟩, (hBotE1 ⟨1, by omega⟩ rfl).symm⟩
    · exact Or.inl ⟨⟨2, by omega⟩, (hBotE2 ⟨2, by omega⟩ rfl).symm⟩
    · exact Or.inr ⟨⟨0, by omega⟩, (hTopE0 ⟨0, by omega⟩ rfl).symm⟩
    · exact Or.inr ⟨⟨1, by omega⟩, (hTopE1 ⟨1, by omega⟩ rfl).symm⟩
    · exact Or.inr ⟨⟨2, by omega⟩, (hTopE2 ⟨2, by omega⟩ rfl).symm⟩
    · exact Or.inl ⟨⟨0, by omega⟩, (hBotE0 ⟨0, by omega⟩ rfl).symm⟩

  have hQEdges : ∀ r : Fin Q_out''.length,
      let u := Q_out''[r.val]'r.isLt
      let v := Q_out''[(r.val + 1) % Q_out''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
      (∃ m : Fin P_bot.length,
        segment ℝ u v =
          segment ℝ (P_bot[m.val]'m.isLt)
            (P_bot[(m.val + 1) % P_bot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) ∨
      (∃ m : Fin P_top.length,
        segment ℝ u v =
          segment ℝ (P_top[m.val]'m.isLt)
            (P_top[(m.val + 1) % P_top.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))) := by
    intro r
    dsimp only
    by_cases hlt : r.val < k_max
    · set m : Fin P_bot.length := ⟨k_max + 3 - r.val, by omega⟩
      refine Or.inl ⟨m, ?_⟩
      rw [(hBotEr m (by dsimp [m]; omega) (by dsimp [m]; omega)).2.2]
      have hu : Q_out''[r.val]'r.isLt = Q_out''[k_max + 3 - m.val]'(by dsimp [m]; omega) :=
        hGetCongr Q_out'' _ _ (by dsimp [m]; omega) _ _
      have hv : Q_out''[(r.val + 1) % M]'(Nat.mod_lt _ hq0) =
          Q_out''[(k_max + 3 - m.val + 1) % M]'(Nat.mod_lt _ hq0) :=
        hGetCongr Q_out'' _ _ (by congr 1; dsimp [m]; omega) _ _
      rw [hu, hv]
    · set m : Fin P_top.length := ⟨M + 3 - r.val, by omega⟩
      refine Or.inr ⟨m, ?_⟩
      rw [(hTopEr m (by dsimp [m]; omega) (by dsimp [m]; omega)).2.2]
      have hu : Q_out''[r.val]'r.isLt = Q_out''[M + 3 - m.val]'(by dsimp [m]; omega) :=
        hGetCongr Q_out'' _ _ (by dsimp [m]; omega) _ _
      have hv : Q_out''[(r.val + 1) % M]'(Nat.mod_lt _ hq0) =
          Q_out''[(M + 3 - m.val + 1) % M]'(Nat.mod_lt _ hq0) :=
        hGetCongr Q_out'' _ _ (by congr 1; dsimp [m]; omega) _ _
      rw [hu, hv]

  let OvProp : List (ℝ × ℝ) → List (ℝ × ℝ) → Prop := fun A B =>
    ∀ z ∈ polyEdgeSet2D A ∩ polyEdgeSet2D B,
      (z ∈ A ∧ z ∈ B) ∨
      ∃ (i : Fin A.length) (j : Fin B.length),
        z ∈ segment ℝ (A[i.val]'i.isLt)
              (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
        segment ℝ (A[i.val]'i.isLt)
            (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          segment ℝ (B[j.val]'j.isLt)
            (B[(j.val + 1) % B.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))

  have hSymmOv : ∀ {A B : List (ℝ × ℝ)}, OvProp A B → OvProp B A := by
    clear * -
    intro A B hAB z hz
    rcases hAB z ⟨hz.2, hz.1⟩ with ⟨hA, hB⟩ | ⟨i, j, hz_seg, hEq⟩
    · exact Or.inl ⟨hB, hA⟩
    · exact Or.inr ⟨j, i, hEq ▸ hz_seg, hEq.symm⟩

  have hPinEdgeProps : ∀ {z : ℝ × ℝ}, z ∈ polyEdgeSet2D P_in →
      |z.1| < R₀ / 2 ∧ |z.2| < R₀ / 2 ∧ q_min.1 ≤ z.1 ∧ z.1 ≤ q_max.1 := by
    intro z hz
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hz
    rcases hz with ⟨m, hm_seg⟩
    have hm1 : (m.val + 1) % P_in.length < P_in.length :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)
    have hb1 := hBound_Pin (P_in[m.val]'m.isLt) (List.getElem_mem m.isLt)
    have hb2 := hBound_Pin (P_in[(m.val + 1) % P_in.length]'hm1) (List.getElem_mem hm1)
    have hx1 := hX_Pin (P_in[m.val]'m.isLt) (List.getElem_mem m.isLt)
    have hx2 := hX_Pin (P_in[(m.val + 1) % P_in.length]'hm1) (List.getElem_mem hm1)
    obtain ⟨ha1, ha2⟩ := hSegBox hb1.1 hb1.2 hb2.1 hb2.2 hm_seg
    obtain ⟨hlo, hhi⟩ := hSegRange1 hx1.1 hx1.2 hx2.1 hx2.2 hm_seg
    exact ⟨ha1, ha2, hlo, hhi⟩

  have hqmax_in_bot : q_max ∈ P_bot := by
    have h4 : P_bot[4]'(by omega) = q_max := by
      rw [hBotr 4 (by omega) (by omega)]
      exact hGetCongr Q_out'' _ k_max (by omega) _ hqk
    rw [← h4]; exact List.getElem_mem _

  have hqmin_in_bot : q_min ∈ P_bot := by
    have hk4 : P_bot[k_max + 4]'(by omega) = q_min := by
      rw [hBotr (k_max + 4) (by omega) (by omega)]
      exact hGetCongr Q_out'' _ 0 (by omega) _ hq0
    rw [← hk4]; exact List.getElem_mem _

  have hqmin_in_top : q_min ∈ P_top := by
    have h4 : P_top[4]'(by omega) = q_min := by
      rw [hTopr 4 (by omega) (by omega), hGetCongr R_k _ (M - k_max) (by omega) _ (by omega),
          hRktop]
    rw [← h4]; exact List.getElem_mem _

  have hqmax_in_top : q_max ∈ P_top := by
    have hl : P_top[M - k_max + 4]'(by omega) = q_max := by
      rw [hTopr (M - k_max + 4) (by omega) (by omega),
          hGetCongr R_k _ 0 (by omega) _ (by omega), hRk0]
    rw [← hl]; exact List.getElem_mem _

  have hwL_in_bot : w_L ∈ P_bot := by rw [← hBot0 (by omega)]; exact List.getElem_mem _
  have hwR_in_bot : w_R ∈ P_bot := by rw [← hBot3 (by omega)]; exact List.getElem_mem _
  have hwR_in_top : w_R ∈ P_top := by rw [← hTop0 (by omega)]; exact List.getElem_mem _
  have hwL_in_top : w_L ∈ P_top := by rw [← hTop3 (by omega)]; exact List.getElem_mem _

  have hOv01 : OvProp P_in P_bot := by
    intro z ⟨hz_in, hz_bot⟩
    obtain ⟨hzx, hzy, hzlo, hzhi⟩ := hPinEdgeProps hz_in
    rcases abs_lt.mp hzx with ⟨hzx1, hzx2⟩
    rcases abs_lt.mp hzy with ⟨hzy1, hzy2⟩
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hz_bot
    rcases hz_bot with ⟨r, hr_seg⟩
    by_cases hr0 : r.val = 0
    · rw [hBotE0 r hr0, segment_symm] at hr_seg
      linarith [(hSegVert (by linarith) hr_seg).1]
    · by_cases hr1 : r.val = 1
      · rw [hBotE1 r hr1] at hr_seg
        linarith [(hSegHorizPin (by linarith) hr_seg).1]
      · by_cases hr2 : r.val = 2
        · rw [hBotE2 r hr2] at hr_seg
          linarith [(hSegVert (by linarith) hr_seg).1]
        · by_cases hr3 : r.val = 3
          · rw [hBotE3 r hr3] at hr_seg
            have hqm_eta : q_max = (q_max.1, y_R) := (Prod.mk.eta).symm
            rw [hqm_eta] at hr_seg
            have hzeq : z = q_max := by
              rw [hqm_eta]
              exact (hSegHorizPin (by linarith) hr_seg).2.2.2.1 hzhi
            rw [hzeq] at hz_in ⊢
            exact Or.inl ⟨hMaxMem hz_in, hqmax_in_bot⟩
          · by_cases hrk4 : r.val = k_max + 4
            · rw [hBotEk4 r hrk4] at hr_seg
              have hqm_eta : q_min = (q_min.1, y_L) := (Prod.mk.eta).symm
              rw [hqm_eta] at hr_seg
              have hzeq : z = q_min := by
                rw [hqm_eta]
                exact (hSegHorizPin (by linarith) hr_seg).2.2.2.2 hzlo
              rw [hzeq] at hz_in ⊢
              exact Or.inl ⟨hMinMem hz_in, hqmin_in_bot⟩
            · obtain ⟨hc, hn, hseg_eq⟩ := hBotEr r (by omega) (by omega)
              set mQ : Fin M := ⟨k_max + 3 - r.val, by omega⟩
              have hz_segQ : z ∈ segment ℝ (Q_out''[mQ.val]'mQ.isLt)
                  (Q_out''[(mQ.val + 1) % M]'(Nat.mod_lt _ hq0)) := by
                rwa [← hseg_eq]
              rcases hInterface_QPin mQ z ⟨hz_in, hz_segQ⟩ with ⟨hzPin, hzUV⟩ | ⟨m_in, hm_eq⟩
              · refine Or.inl ⟨hzPin, ?_⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzUV
                rcases hzUV with rfl | rfl
                · rw [← hn]; exact List.getElem_mem _
                · rw [← hc]; exact List.getElem_mem _
              · refine Or.inr ⟨m_in, r, ?_, ?_⟩
                · rwa [← hm_eq]
                · rw [← hm_eq, hseg_eq]

  have hOv02 : OvProp P_in P_top := by
    intro z ⟨hz_in, hz_top⟩
    obtain ⟨hzx, hzy, hzlo, hzhi⟩ := hPinEdgeProps hz_in
    rcases abs_lt.mp hzx with ⟨hzx1, hzx2⟩
    rcases abs_lt.mp hzy with ⟨hzy1, hzy2⟩
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hz_top
    rcases hz_top with ⟨r, hr_seg⟩
    by_cases hr0 : r.val = 0
    · rw [hTopE0 r hr0] at hr_seg
      linarith [(hSegVert (by linarith) hr_seg).1]
    · by_cases hr1 : r.val = 1
      · rw [hTopE1 r hr1, segment_symm] at hr_seg
        linarith [(hSegHorizPin (by linarith) hr_seg).1]
      · by_cases hr2 : r.val = 2
        · rw [hTopE2 r hr2, segment_symm] at hr_seg
          linarith [(hSegVert (by linarith) hr_seg).1]
        · by_cases hr3 : r.val = 3
          · rw [hTopE3 r hr3] at hr_seg
            have hqm_eta : q_min = (q_min.1, y_L) := (Prod.mk.eta).symm
            rw [hqm_eta] at hr_seg
            have hzeq : z = q_min := by
              rw [hqm_eta]
              exact (hSegHorizPin (by linarith) hr_seg).2.2.2.2 hzlo
            rw [hzeq] at hz_in ⊢
            exact Or.inl ⟨hMinMem hz_in, hqmin_in_top⟩
          · by_cases hrlast : r.val = M - k_max + 4
            · rw [hTopElast r hrlast] at hr_seg
              have hqm_eta : q_max = (q_max.1, y_R) := (Prod.mk.eta).symm
              rw [hqm_eta] at hr_seg
              have hzeq : z = q_max := by
                rw [hqm_eta]
                exact (hSegHorizPin (by linarith) hr_seg).2.2.2.1 hzhi
              rw [hzeq] at hz_in ⊢
              exact Or.inl ⟨hMaxMem hz_in, hqmax_in_top⟩
            · obtain ⟨hc, hn, hseg_eq⟩ := hTopEr r (by omega) (by omega)
              set mQ : Fin M := ⟨M + 3 - r.val, by omega⟩
              have hz_segQ : z ∈ segment ℝ (Q_out''[mQ.val]'mQ.isLt)
                  (Q_out''[(mQ.val + 1) % M]'(Nat.mod_lt _ hq0)) := by
                rwa [← hseg_eq]
              rcases hInterface_QPin mQ z ⟨hz_in, hz_segQ⟩ with ⟨hzPin, hzUV⟩ | ⟨m_in, hm_eq⟩
              · refine Or.inl ⟨hzPin, ?_⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzUV
                rcases hzUV with rfl | rfl
                · rw [← hn]; exact List.getElem_mem _
                · rw [← hc]; exact List.getElem_mem _
              · refine Or.inr ⟨m_in, r, ?_, ?_⟩
                · rwa [← hm_eq]
                · rw [← hm_eq, hseg_eq]

  have hOv12 : OvProp P_bot P_top := by
    intro z ⟨hz_bot, hz_top⟩
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hz_bot hz_top
    rcases hz_bot with ⟨r₁, hr₁_seg⟩
    rcases hz_top with ⟨r₂, hr₂_seg⟩
    set idxB3 : Fin P_bot.length := ⟨3, by omega⟩
    set idxBk4 : Fin P_bot.length := ⟨k_max + 4, by omega⟩
    set idxT3 : Fin P_top.length := ⟨3, by omega⟩
    set idxTlast : Fin P_top.length := ⟨M - k_max + 4, by omega⟩
    have hBridgeEqR :
        segment ℝ (P_bot[idxB3.val]'idxB3.isLt)
          (P_bot[(idxB3.val + 1) % P_bot.length]'(Nat.mod_lt _ hBotpos)) =
        segment ℝ (P_top[idxTlast.val]'idxTlast.isLt)
          (P_top[(idxTlast.val + 1) % P_top.length]'(Nat.mod_lt _ hToppos)) := by
      rw [hBotE3 idxB3 rfl, hTopElast idxTlast rfl]
    have hBridgeEqL :
        segment ℝ (P_bot[idxBk4.val]'idxBk4.isLt)
          (P_bot[(idxBk4.val + 1) % P_bot.length]'(Nat.mod_lt _ hBotpos)) =
        segment ℝ (P_top[idxT3.val]'idxT3.isLt)
          (P_top[(idxT3.val + 1) % P_top.length]'(Nat.mod_lt _ hToppos)) := by
      rw [hBotEk4 idxBk4 rfl, hTopE3 idxT3 rfl]
    by_cases hbr1 : r₁.val = 3
    · refine Or.inr ⟨idxB3, idxTlast, ?_, hBridgeEqR⟩
      rw [hBotE3 idxB3 rfl, ← hBotE3 r₁ hbr1]
      exact hr₁_seg
    · by_cases hbr2 : r₂.val = M - k_max + 4
      · refine Or.inr ⟨idxB3, idxTlast, ?_, hBridgeEqR⟩
        rw [hBridgeEqR, hTopElast idxTlast rfl, ← hTopElast r₂ hbr2]
        exact hr₂_seg
      · by_cases hbl1 : r₁.val = k_max + 4
        · refine Or.inr ⟨idxBk4, idxT3, ?_, hBridgeEqL⟩
          rw [hBotEk4 idxBk4 rfl, ← hBotEk4 r₁ hbl1]
          exact hr₁_seg
        · by_cases hbl2 : r₂.val = 3
          · refine Or.inr ⟨idxBk4, idxT3, ?_, hBridgeEqL⟩
            rw [hBridgeEqL, hTopE3 idxT3 rfl, ← hTopE3 r₂ hbl2]
            exact hr₂_seg
          · by_cases hIn1 : 4 ≤ r₁.val
            · rw [(hBotEr r₁ hIn1 (by omega)).2.2] at hr₁_seg
              set m₁ : ℕ := k_max + 3 - r₁.val
              have hm₁_lt : m₁ < M := by omega
              obtain ⟨hzx, hzy⟩ := hQEdgeBound m₁ hm₁_lt hr₁_seg
              rcases abs_lt.mp hzx with ⟨hzx1, hzx2⟩
              rcases abs_lt.mp hzy with ⟨hzy1, hzy2⟩
              by_cases hr₂0 : r₂.val = 0
              · rw [hTopE0 r₂ hr₂0] at hr₂_seg
                linarith [(hSegVert (by linarith) hr₂_seg).1]
              · by_cases hr₂1 : r₂.val = 1
                · rw [hTopE1 r₂ hr₂1, segment_symm] at hr₂_seg
                  linarith [(hSegHorizPin (by linarith) hr₂_seg).1]
                · by_cases hr₂2 : r₂.val = 2
                  · rw [hTopE2 r₂ hr₂2, segment_symm] at hr₂_seg
                    linarith [(hSegVert (by linarith) hr₂_seg).1]
                  · rw [(hTopEr r₂ (by omega) (by omega)).2.2] at hr₂_seg
                    set m₂ : ℕ := M + 3 - r₂.val
                    have hm₂_lt : m₂ < M := by omega
                    have hm₁_mod : (m₁ + 1) % M = m₁ + 1 := Nat.mod_eq_of_lt (by omega)
                    by_cases hadj1 : m₁ + 1 = m₂
                    · have hm₁2 : (m₁ + 2) % M = (m₂ + 1) % M := by rw [← hadj1]
                      have hg1 : Q_out''[m₂]'hm₂_lt =
                          Q_out''[(m₁ + 1) % M]'(Nat.mod_lt _ hq0) :=
                        hGetCongr Q_out'' _ _ (by rw [hm₁_mod, hadj1]) _ _
                      have hg2 : Q_out''[(m₂ + 1) % M]'(Nat.mod_lt _ hq0) =
                          Q_out''[(m₁ + 2) % M]'(Nat.mod_lt _ hq0) :=
                        hGetCongr Q_out'' _ _ hm₁2.symm _ _
                      rw [hg1, hg2] at hr₂_seg
                      have hsub := hSimp_Qout.2.2.1 ⟨m₁, hm₁_lt⟩ ⟨hr₁_seg, hr₂_seg⟩
                      rw [Set.mem_singleton_iff] at hsub
                      have hzeq : z = q_max :=
                        hsub.trans (hGetCongr Q_out'' _ _ (by rw [hm₁_mod]; omega) _ hqk)
                      rw [hzeq]
                      exact Or.inl ⟨hqmax_in_bot, hqmax_in_top⟩
                    · by_cases hadj2 : (m₂ + 1) % M = m₁
                      · have hm₂2 : (m₂ + 2) % M = (m₁ + 1) % M := by
                          rw [← hadj2, Nat.mod_add_mod]
                        have hg1 : Q_out''[m₁]'hm₁_lt =
                            Q_out''[(m₂ + 1) % M]'(Nat.mod_lt _ hq0) :=
                          hGetCongr Q_out'' _ _ hadj2.symm _ _
                        have hg2 : Q_out''[(m₁ + 1) % M]'(Nat.mod_lt _ hq0) =
                            Q_out''[(m₂ + 2) % M]'(Nat.mod_lt _ hq0) :=
                          hGetCongr Q_out'' _ _ hm₂2.symm _ _
                        rw [hg1, hg2] at hr₁_seg
                        have hsub := hSimp_Qout.2.2.1 ⟨m₂, hm₂_lt⟩ ⟨hr₂_seg, hr₁_seg⟩
                        rw [Set.mem_singleton_iff] at hsub
                        have hm₁_zero : m₁ = 0 := by
                          by_cases hm₂_end : m₂ + 1 < M
                          · rw [Nat.mod_eq_of_lt hm₂_end] at hadj2; omega
                          · have heqM : m₂ + 1 = M := by omega
                            rw [heqM, Nat.mod_self] at hadj2
                            exact hadj2.symm
                        have hzeq : z = q_min :=
                          hsub.trans (hGetCongr Q_out'' _ _ (by rw [hadj2, hm₁_zero]) _ hq0)
                        rw [hzeq]
                        exact Or.inl ⟨hqmin_in_bot, hqmin_in_top⟩
                      · have hdisj := hSimp_Qout.2.2.2 ⟨m₁, hm₁_lt⟩ ⟨m₂, hm₂_lt⟩
                          (by dsimp; omega) (by dsimp; rw [hm₁_mod]; exact hadj1) hadj2
                        exact (Set.disjoint_left.mp hdisj hr₁_seg hr₂_seg).elim
            · by_cases hIn2 : 4 ≤ r₂.val
              · rw [(hTopEr r₂ hIn2 (by omega)).2.2] at hr₂_seg
                obtain ⟨hzx, hzy⟩ := hQEdgeBound (M + 3 - r₂.val) (by omega) hr₂_seg
                rcases abs_lt.mp hzx with ⟨hzx1, hzx2⟩
                rcases abs_lt.mp hzy with ⟨hzy1, hzy2⟩
                by_cases hr₁0 : r₁.val = 0
                · rw [hBotE0 r₁ hr₁0, segment_symm] at hr₁_seg
                  linarith [(hSegVert (by linarith) hr₁_seg).1]
                · by_cases hr₁1 : r₁.val = 1
                  · rw [hBotE1 r₁ hr₁1] at hr₁_seg
                    linarith [(hSegHorizPin (by linarith) hr₁_seg).1]
                  · have hr₁2 : r₁.val = 2 := by omega
                    rw [hBotE2 r₁ hr₁2] at hr₁_seg
                    linarith [(hSegVert (by linarith) hr₁_seg).1]
              · by_cases hr₁0 : r₁.val = 0
                · rw [hBotE0 r₁ hr₁0, segment_symm] at hr₁_seg
                  have c1 := hSegVert (by linarith) hr₁_seg
                  by_cases hr₂0 : r₂.val = 0
                  · rw [hTopE0 r₂ hr₂0] at hr₂_seg
                    linarith [c1.1, (hSegVert (by linarith) hr₂_seg).1]
                  · by_cases hr₂1 : r₂.val = 1
                    · rw [hTopE1 r₂ hr₂1, segment_symm] at hr₂_seg
                      linarith [c1.2.2, (hSegHorizPin (by linarith) hr₂_seg).1]
                    · have hr₂2 : r₂.val = 2 := by omega
                      rw [hTopE2 r₂ hr₂2, segment_symm] at hr₂_seg
                      have c2 := hSegVert (by linarith) hr₂_seg
                      have hzeq : z = w_L := by
                        ext
                        · exact c1.1
                        · exact le_antisymm c1.2.2 c2.2.1
                      rw [hzeq]
                      exact Or.inl ⟨hwL_in_bot, hwL_in_top⟩
                · by_cases hr₁1 : r₁.val = 1
                  · rw [hBotE1 r₁ hr₁1] at hr₁_seg
                    have c1 := hSegHorizPin (by linarith) hr₁_seg
                    by_cases hr₂0 : r₂.val = 0
                    · rw [hTopE0 r₂ hr₂0] at hr₂_seg
                      linarith [c1.1, (hSegVert (by linarith) hr₂_seg).2.1]
                    · by_cases hr₂1 : r₂.val = 1
                      · rw [hTopE1 r₂ hr₂1, segment_symm] at hr₂_seg
                        linarith [c1.1, (hSegHorizPin (by linarith) hr₂_seg).1]
                      · have hr₂2 : r₂.val = 2 := by omega
                        rw [hTopE2 r₂ hr₂2, segment_symm] at hr₂_seg
                        linarith [c1.1, (hSegVert (by linarith) hr₂_seg).2.1]
                  · have hr₁2 : r₁.val = 2 := by omega
                    rw [hBotE2 r₁ hr₁2] at hr₁_seg
                    have c1 := hSegVert (by linarith) hr₁_seg
                    by_cases hr₂0 : r₂.val = 0
                    · rw [hTopE0 r₂ hr₂0] at hr₂_seg
                      have c2 := hSegVert (by linarith) hr₂_seg
                      have hzeq : z = w_R := by
                        ext
                        · exact c1.1
                        · exact le_antisymm c1.2.2 c2.2.1
                      rw [hzeq]
                      exact Or.inl ⟨hwR_in_bot, hwR_in_top⟩
                    · by_cases hr₂1 : r₂.val = 1
                      · rw [hTopE1 r₂ hr₂1, segment_symm] at hr₂_seg
                        linarith [c1.2.2, (hSegHorizPin (by linarith) hr₂_seg).1]
                      · have hr₂2 : r₂.val = 2 := by omega
                        rw [hTopE2 r₂ hr₂2, segment_symm] at hr₂_seg
                        linarith [c1.1, (hSegVert (by linarith) hr₂_seg).1]

  have hInterface3 : let P : Fin 3 → List (ℝ × ℝ) := ![P_in, P_bot, P_top]
      ∀ a b : Fin 3, a ≠ b →
        ∀ z ∈ polyEdgeSet2D (P a) ∩ polyEdgeSet2D (P b),
          (z ∈ P a ∧ z ∈ P b) ∨
          ∃ (i : Fin (P a).length) (j : Fin (P b).length),
            z ∈ segment ℝ ((P a)[i.val]'i.isLt)
                  ((P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
            segment ℝ ((P a)[i.val]'i.isLt)
                ((P a)[(i.val + 1) % (P a).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              segment ℝ ((P b)[j.val]'j.isLt)
                ((P b)[(j.val + 1) % (P b).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
    dsimp only
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact hOv01
    · exact hOv02
    · exact hSymmOv hOv01
    · exact (hab rfl).elim
    · exact hOv12
    · exact hSymmOv hOv02
    · exact hSymmOv hOv12
    · exact (hab rfl).elim

  exact ⟨P_bot, P_top, hSimp_Pbot, hSimp_Ptop, hVerts_Pbot, hVerts_Ptop,
    hPos_Pbot, hPos_Ptop, hWindSum, hRimEdges, hQEdges, hInterface3⟩

