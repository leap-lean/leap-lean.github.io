import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rel_sq_ccw_subdiv_and_model_poly (hWind : WindingEngineSpec)
    (hRotProps : ∀ (P : List (ℝ × ℝ)) (u : ℕ), u < P.length →
      (rotList2D P u).length = P.length ∧
      (IsSimplePoly2D P →
        IsSimplePoly2D (rotList2D P u) ∧
        polyEdgeSet2D (rotList2D P u) = polyEdgeSet2D P ∧
        ∀ x : ℝ × ℝ, wRay (rotList2D P u) x = wRay P x)) :
    (∀ (P_2D : List (ℝ × ℝ)),
      IsSimplePoly2D P_2D →
      (∀ p ∈ P_2D, |p.1| < 3 ∧ |p.2| < 3) →
      ((∃ x₀ ∉ polyEdgeSet2D P_2D, wRay P_2D x₀ = 1) ∨
       (∃ x₀ ∉ polyEdgeSet2D P_2D, wRay P_2D x₀ = -1)) →
      ∃ (Q_tgt : List (ℝ × ℝ)) (d_max : ℕ),
        6 ≤ Q_tgt.length ∧
        2 ≤ d_max ∧
        d_max + 2 ≤ Q_tgt.length ∧
        IsSimplePoly2D Q_tgt ∧
        polyEdgeSet2D Q_tgt = polyEdgeSet2D P_2D ∧
        (∀ p ∈ Q_tgt, |p.1| < 3 ∧ |p.2| < 3) ∧
        (∃ x_in ∉ polyEdgeSet2D Q_tgt, wRay Q_tgt x_in = 1) ∧
        (∀ (h0 : 0 < Q_tgt.length) (hd : d_max < Q_tgt.length),
          (Q_tgt[0]'h0).1 < (Q_tgt[d_max]'hd).1) ∧
        (∀ (h0 : 0 < Q_tgt.length) (j : Fin Q_tgt.length), j.val ≠ 0 →
          LexLt2D (Q_tgt[0]'h0) (Q_tgt[j.val]'j.isLt)) ∧
        (∀ (hd : d_max < Q_tgt.length) (j : Fin Q_tgt.length), j.val ≠ d_max →
          LexLt2D (Q_tgt[j.val]'j.isLt) (Q_tgt[d_max]'hd))) ∧
    (∀ (M d_max : ℕ), 6 ≤ M → 2 ≤ d_max → d_max + 2 ≤ M →
      let Q_mod := relSqModelPoly2D M d_max
      Q_mod.length = M ∧
      IsSimplePoly2D Q_mod ∧
      polyEdgeSet2D Q_mod =
        {p : ℝ × ℝ | p ∈ closedSquare2 (3 / 2) ∧ (|p.1| = 3 / 2 ∨ |p.2| = 3 / 2)} ∧
      (∀ p ∈ Q_mod, |p.1| < 3 ∧ |p.2| < 3) ∧
      ((0, 0) ∉ polyEdgeSet2D Q_mod ∧ wRay Q_mod (0, 0) = 1) ∧
      (∀ (h0 : 0 < Q_mod.length) (hd : d_max < Q_mod.length),
        (Q_mod[0]'h0).1 < (Q_mod[d_max]'hd).1) ∧
      (∀ (h0 : 0 < Q_mod.length) (j : Fin Q_mod.length), j.val ≠ 0 →
        LexLt2D (Q_mod[0]'h0) (Q_mod[j.val]'j.isLt)) ∧
      (∀ (hd : d_max < Q_mod.length) (j : Fin Q_mod.length), j.val ≠ d_max →
        LexLt2D (Q_mod[j.val]'j.isLt) (Q_mod[d_max]'hd)) ∧
      (∀ tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        PolyTriangulationData Q_mod 1 tris →
        (⋃ t ∈ tris, triHull2D t) = closedSquare2 (3 / 2))) :=
by
  classical
  have hGetIdx : ∀ (L : List (ℝ × ℝ)) {i j : ℕ} (_hij : i = j)
      (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj := by
    rintro L i _ rfl _ _
    rfl
  have hGetCongr : ∀ {L₁ L₂ : List (ℝ × ℝ)} (_hL : L₁ = L₂) {i : ℕ}
      (h₁ : i < L₁.length) (h₂ : i < L₂.length), L₁[i]'h₁ = L₂[i]'h₂ := by
    rintro _ _ rfl _ _ _
    rfl
  have hSegHoriz : ∀ (c a b : ℝ), a ≤ b →
      segment ℝ (a, c) (b, c) = {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 = c} := by
    intro c a b hab
    ext ⟨x, y⟩
    rw [segment_eq_image]
    simp only [Set.mem_image, Set.mem_Icc]
    change (∃ t, (0 ≤ t ∧ t ≤ 1) ∧ (1 - t) • (a, c) + t • (b, c) = (x, y)) ↔
      a ≤ x ∧ x ≤ b ∧ y = c
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, hEq⟩
      have hx : (1 - t) * a + t * b = x := congrArg Prod.fst hEq
      have hy : (1 - t) * c + t * c = y := congrArg Prod.snd hEq
      exact ⟨by nlinarith, by nlinarith, by linarith⟩
    · rintro ⟨hxa, hxb, rfl⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have hxa' : x = a := le_antisymm hxb hxa
        subst hxa'
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        ext <;> dsimp <;> ring
      · refine ⟨(x - a) / (b - a),
          ⟨div_nonneg (by linarith) (by linarith),
           (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        have hne : b - a ≠ 0 := by linarith
        ext <;> dsimp
        · field_simp; ring
        · ring
  have hSegVert : ∀ (c a b : ℝ), a ≤ b →
      segment ℝ (c, a) (c, b) = {p : ℝ × ℝ | p.1 = c ∧ a ≤ p.2 ∧ p.2 ≤ b} := by
    intro c a b hab
    ext ⟨x, y⟩
    rw [segment_eq_image]
    simp only [Set.mem_image, Set.mem_Icc]
    change (∃ t, (0 ≤ t ∧ t ≤ 1) ∧ (1 - t) • (c, a) + t • (c, b) = (x, y)) ↔
      x = c ∧ a ≤ y ∧ y ≤ b
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, hEq⟩
      have hx : (1 - t) * c + t * c = x := congrArg Prod.fst hEq
      have hy : (1 - t) * a + t * b = y := congrArg Prod.snd hEq
      exact ⟨by linarith, by nlinarith, by nlinarith⟩
    · rintro ⟨rfl, hya, hyb⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have hya' : y = a := le_antisymm hyb hya
        subst hya'
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        ext <;> dsimp <;> ring
      · refine ⟨(y - a) / (b - a),
          ⟨div_nonneg (by linarith) (by linarith),
           (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        have hne : b - a ≠ 0 := by linarith
        ext <;> dsimp
        · ring
        · field_simp; ring

  refine ⟨?_, ?_⟩
  · 
    have hRevProps : ∀ (P : List (ℝ × ℝ)), IsSimplePoly2D P →
        IsSimplePoly2D P.reverse ∧
        polyEdgeSet2D P.reverse = polyEdgeSet2D P ∧
        ∀ x : ℝ × ℝ, wRay P.reverse x = -wRay P x := by
      intro P hSimp
      let N : ℕ := P.length
      have hN3 : 3 ≤ N := hSimp.1
      have hN0 : 0 < N := by omega
      have hLenRev : P.reverse.length = N := List.length_reverse
      let phiVal : ℕ → ℕ := fun i => N - 1 - ((i + 1) % N)
      have hPhiLt : ∀ i < N, phiVal i < N := fun _ _ => by dsimp [phiVal]; omega
      have hPhiSuccMod : ∀ i < N, (phiVal i + 1) % N = N - 1 - i := by
        intro i hi
        dsimp only [phiVal]
        by_cases hi1 : i + 1 < N
        · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hi_eq : i + 1 = N := by omega
          rw [hi_eq, Nat.mod_self]
          have hsub : N - 1 - 0 + 1 = N := by omega
          rw [hsub, Nat.mod_self]
          omega
      have hPhiInv : ∀ i < N, phiVal (phiVal i) = i := by
        intro i hi
        calc phiVal (phiVal i)
            = N - 1 - ((phiVal i + 1) % N) := rfl
          _ = N - 1 - (N - 1 - i) := by rw [hPhiSuccMod i hi]
          _ = i := by omega
      have hPhiIntertwine : ∀ i < N, (phiVal ((i + 1) % N) + 1) % N = phiVal i := by
        intro i _
        rw [hPhiSuccMod ((i + 1) % N) (Nat.mod_lt _ hN0)]
      let φ : Fin N ≃ Fin N := {
        toFun := fun i => ⟨phiVal i.val, hPhiLt i.val i.isLt⟩
        invFun := fun i => ⟨phiVal i.val, hPhiLt i.val i.isLt⟩
        left_inv := fun i => Fin.ext (hPhiInv i.val i.isLt)
        right_inv := fun i => Fin.ext (hPhiInv i.val i.isLt)
      }
      have hRevGet0 : ∀ (i : ℕ) (hi_r : i < P.reverse.length) (hi : i < N),
          P.reverse[i]'hi_r = P[(phiVal i + 1) % N]'(Nat.mod_lt _ hN0) := by
        intro i hi_r hi
        rw [List.getElem_reverse]
        exact hGetIdx P (hPhiSuccMod i hi).symm _ _
      have hRevGet1 : ∀ (i : ℕ) (hi1_r : (i + 1) % P.reverse.length < P.reverse.length)
          (hi : i < N),
          P.reverse[(i + 1) % P.reverse.length]'hi1_r = P[phiVal i]'(hPhiLt i hi) := by
        intro i hi1_r hi
        rw [List.getElem_reverse]
        exact hGetIdx P (by dsimp [phiVal]; rw [hLenRev]) _ _
      have hRevEdge : ∀ (i : Fin P.reverse.length),
          let hi : i.val < N := Nat.lt_of_lt_of_eq i.isLt hLenRev
          segment ℝ (P.reverse[i.val]'i.isLt)
            (P.reverse[(i.val + 1) % P.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          segment ℝ (P[phiVal i.val]'(hPhiLt i.val hi))
            (P[(phiVal i.val + 1) % N]'(Nat.mod_lt _ hN0)) := by
        intro i
        have hi : i.val < N := Nat.lt_of_lt_of_eq i.isLt hLenRev
        rw [hRevGet0 i.val i.isLt hi, hRevGet1 i.val _ hi, segment_symm]
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨by omega, ?_, ?_, ?_⟩
        · intro i
          have hi : i.val < N := Nat.lt_of_lt_of_eq i.isLt hLenRev
          rw [hRevGet0 i.val i.isLt hi, hRevGet1 i.val _ hi]
          exact (hSimp.2.1 ⟨phiVal i.val, hPhiLt i.val hi⟩).symm
        · intro i
          have hi : i.val < N := Nat.lt_of_lt_of_eq i.isLt hLenRev
          let k : ℕ := (i.val + 1) % P.reverse.length
          have hk_r : k < P.reverse.length := Nat.mod_lt _ (by omega)
          have hk : k < N := Nat.lt_of_lt_of_eq hk_r hLenRev
          have hk_eq : k = (i.val + 1) % N := congrArg ((i.val + 1) % ·) hLenRev
          let j : ℕ := phiVal k
          have hj : j < N := hPhiLt k hk
          have hj1 : (j + 1) % N = phiVal i.val := by
            dsimp [j]; rw [hk_eq]; exact hPhiIntertwine i.val hi
          have hj2 : (j + 2) % N = (phiVal i.val + 1) % N := by
            calc (j + 2) % N = ((j + 1) % N + 1) % N := by rw [Nat.mod_add_mod]
              _ = (phiVal i.val + 1) % N := by rw [hj1]
          have hi2_eq : (i.val + 2) % P.reverse.length = (k + 1) % P.reverse.length := by
            dsimp [k]; rw [Nat.mod_add_mod]
          have hSeg1 : segment ℝ (P.reverse[i.val]'i.isLt) (P.reverse[k]'hk_r) =
              segment ℝ (P[(j + 1) % N]'(Nat.mod_lt _ hN0))
                (P[(j + 2) % N]'(Nat.mod_lt _ hN0)) := by
            rw [hRevEdge i]
            congr 1
            · exact hGetIdx P hj1.symm _ _
            · exact hGetIdx P hj2.symm _ _
          have hSeg2 : segment ℝ (P.reverse[k]'hk_r)
              (P.reverse[(i.val + 2) % P.reverse.length]'(Nat.mod_lt _ (by omega))) =
              segment ℝ (P[j]'hj) (P[(j + 1) % N]'(Nat.mod_lt _ hN0)) := by
            have h2a : P.reverse[(i.val + 2) % P.reverse.length]'(Nat.mod_lt _ (by omega)) =
                P.reverse[(k + 1) % P.reverse.length]'(Nat.mod_lt _ (by omega)) :=
              hGetIdx P.reverse hi2_eq _ _
            rw [h2a, hRevEdge ⟨k, hk_r⟩]
          rw [hSeg1, hSeg2, Set.inter_comm, hRevGet1 i.val _ hi]
          intro p hp
          have hp' := hSimp.2.2.1 ⟨j, hj⟩ hp
          rw [Set.mem_singleton_iff] at hp' ⊢
          exact hp'.trans (hGetIdx P hj1 _ _)
        · intro i₁ i₂ hne h12 h21
          have hi₁ : i₁.val < N := Nat.lt_of_lt_of_eq i₁.isLt hLenRev
          have hi₂ : i₂.val < N := Nat.lt_of_lt_of_eq i₂.isLt hLenRev
          rw [hRevEdge i₁, hRevEdge i₂]
          refine hSimp.2.2.2 ⟨phiVal i₁.val, hPhiLt i₁.val hi₁⟩
            ⟨phiVal i₂.val, hPhiLt i₂.val hi₂⟩ ?_ ?_ ?_
          · intro heq
            dsimp only at heq
            apply hne
            calc i₁.val = phiVal (phiVal i₁.val) := (hPhiInv i₁.val hi₁).symm
              _ = phiVal (phiVal i₂.val) := by rw [heq]
              _ = i₂.val := hPhiInv i₂.val hi₂
          · intro heq
            dsimp only at heq
            apply h21
            rw [congrArg ((i₂.val + 1) % ·) hLenRev]
            have hA := hPhiSuccMod i₁.val hi₁
            change (phiVal i₁.val + 1) % N = phiVal i₂.val at heq
            rw [heq] at hA
            dsimp [phiVal] at hA
            have hmod_lt : (i₂.val + 1) % N < N := Nat.mod_lt _ hN0
            omega
          · intro heq
            dsimp only at heq
            apply h12
            rw [congrArg ((i₁.val + 1) % ·) hLenRev]
            have hA := hPhiSuccMod i₂.val hi₂
            change (phiVal i₂.val + 1) % N = phiVal i₁.val at heq
            rw [heq] at hA
            dsimp [phiVal] at hA
            have hmod_lt : (i₁.val + 1) % N < N := Nat.mod_lt _ hN0
            omega
      · ext p
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        constructor
        · rintro ⟨i, hp⟩
          rw [hRevEdge i] at hp
          exact ⟨⟨phiVal i.val, hPhiLt i.val (Nat.lt_of_lt_of_eq i.isLt hLenRev)⟩, hp⟩
        · rintro ⟨j, hp⟩
          let i_val : ℕ := phiVal j.val
          have hi_N : i_val < N := hPhiLt j.val j.isLt
          have hi_r : i_val < P.reverse.length := hLenRev.symm ▸ hi_N
          refine ⟨⟨i_val, hi_r⟩, ?_⟩
          rw [hRevEdge ⟨i_val, hi_r⟩]
          have hinv : phiVal i_val = j.val := hPhiInv j.val j.isLt
          have hEqSeg : segment ℝ (P[phiVal i_val]'(hPhiLt i_val hi_N))
              (P[(phiVal i_val + 1) % N]'(Nat.mod_lt _ hN0)) =
              segment ℝ (P[j.val]'j.isLt) (P[(j.val + 1) % N]'(Nat.mod_lt _ (by omega))) := by
            congr 1
            · exact hGetIdx P hinv _ _
            · exact hGetIdx P (by rw [hinv]) _ _
          rwa [hEqSeg]
      · intro x
        unfold wRay
        rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
        let g : Fin N → ℤ := fun k =>
          edgeCrossInt (P[k.val]'k.isLt)
            (P[(k.val + 1) % N]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) x
        let eLen : Fin P.reverse.length ≃ Fin N := finCongr hLenRev
        have hTerm : ∀ i : Fin P.reverse.length,
            edgeCrossInt (P.reverse[i.val]'i.isLt)
              (P.reverse[(i.val + 1) % P.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x =
            -g (φ (eLen i)) := by
          intro i
          have hi : i.val < N := Nat.lt_of_lt_of_eq i.isLt hLenRev
          rw [hRevGet0 i.val i.isLt hi, hRevGet1 i.val _ hi, hWind.1]
          rfl
        simp_rw [hTerm]
        rw [Finset.sum_neg_distrib, Equiv.sum_comp eLen (fun k => g (φ k)), Equiv.sum_comp φ g]

    let midSubdiv : List (ℝ × ℝ) → List (ℝ × ℝ) := fun P =>
      List.ofFn (fun m : Fin (2 * P.length) =>
        if m.val % 2 = 0 then
          P[m.val / 2]'(by have := m.isLt; omega)
        else
          (1 / 2 : ℝ) • (P[m.val / 2]'(by have := m.isLt; omega) +
            P[(m.val / 2 + 1) % P.length]'(Nat.mod_lt _ (by have := m.isLt; omega))))
    have hAffInj : ∀ {a b : ℝ × ℝ} (_hab : a ≠ b) {u v : ℝ},
        (1 - u) • a + u • b = (1 - v) • a + v • b → u = v := by
      intro a b hab u v hEq
      have h1 : (1 - u) * a.1 + u * b.1 = (1 - v) * a.1 + v * b.1 := congrArg Prod.fst hEq
      have h2 : (1 - u) * a.2 + u * b.2 = (1 - v) * a.2 + v * b.2 := congrArg Prod.snd hEq
      have hm1 : (u - v) * (b.1 - a.1) = 0 := by linarith
      have hm2 : (u - v) * (b.2 - a.2) = 0 := by linarith
      rcases mul_eq_zero.mp hm1 with huv | hba1
      · linarith
      · rcases mul_eq_zero.mp hm2 with huv | hba2
        · linarith
        · exact absurd (Prod.ext (by linarith) (by linarith)) hab
    have hMidSegProps : ∀ (a b : ℝ × ℝ), a ≠ b →
        let m := (1 / 2 : ℝ) • (a + b)
        m ∈ segment ℝ a b ∧
        segment ℝ a m ∪ segment ℝ m b = segment ℝ a b ∧
        a ≠ m ∧ m ≠ b ∧
        b ∉ segment ℝ a m ∧ a ∉ segment ℝ m b ∧
        segment ℝ a m ∩ segment ℝ m b ⊆ {m} := by
      intro a b hab m
      have hm_eq : m = (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b := by
        dsimp [m]; ext <;> dsimp <;> ring
      have hm_mem : m ∈ segment ℝ a b := by
        rw [segment_eq_image]
        exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hm_eq.symm⟩
      have hSubL : segment ℝ a m ⊆ segment ℝ a b :=
        (convex_segment a b).segment_subset (left_mem_segment ℝ a b) hm_mem
      have hSubR : segment ℝ m b ⊆ segment ℝ a b :=
        (convex_segment a b).segment_subset hm_mem (right_mem_segment ℝ a b)
      have hUnion : segment ℝ a m ∪ segment ℝ m b = segment ℝ a b := by
        refine Set.Subset.antisymm (Set.union_subset hSubL hSubR) ?_
        intro p hp
        rw [segment_eq_image] at hp
        rcases hp with ⟨u, ⟨hu0, hu1⟩, rfl⟩
        rcases le_total u (1 / 2) with hle | hge
        · left
          rw [segment_eq_image]
          refine ⟨2 * u, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp [m]; ext <;> dsimp <;> ring
        · right
          rw [segment_eq_image]
          refine ⟨2 * u - 1, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp [m]; ext <;> dsimp <;> ring
      have hne_am : a ≠ m := by
        intro h
        have h0 : (1 - (0 : ℝ)) • a + (0 : ℝ) • b = (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b := by
          rw [← hm_eq, ← h]; simp
        linarith [hAffInj hab h0]
      have hne_mb : m ≠ b := by
        intro h
        have h1 : (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b = (1 - (1 : ℝ)) • a + (1 : ℝ) • b := by
          rw [← hm_eq, h]; simp
        linarith [hAffInj hab h1]
      have hb_not : b ∉ segment ℝ a m := by
        rw [segment_eq_image]
        rintro ⟨s, ⟨_, hs1⟩, hs_eq⟩
        have hEq : (1 - s / 2) • a + (s / 2) • b = (1 - (1 : ℝ)) • a + (1 : ℝ) • b := by
          calc (1 - s / 2) • a + (s / 2) • b
              = (1 - s) • a + s • m := by dsimp [m]; ext <;> dsimp <;> ring
            _ = b := hs_eq
            _ = (1 - (1 : ℝ)) • a + (1 : ℝ) • b := by simp
        linarith [hAffInj hab hEq]
      have ha_not : a ∉ segment ℝ m b := by
        rw [segment_eq_image]
        rintro ⟨t, ⟨ht0, _⟩, ht_eq⟩
        have hEq : (1 - (1 + t) / 2) • a + ((1 + t) / 2) • b = (1 - (0 : ℝ)) • a + (0 : ℝ) • b := by
          calc (1 - (1 + t) / 2) • a + ((1 + t) / 2) • b
              = (1 - t) • m + t • b := by dsimp [m]; ext <;> dsimp <;> ring
            _ = a := ht_eq
            _ = (1 - (0 : ℝ)) • a + (0 : ℝ) • b := by simp
        linarith [hAffInj hab hEq]
      have hInter : segment ℝ a m ∩ segment ℝ m b ⊆ {m} := by
        rintro p ⟨hp1, hp2⟩
        rw [segment_eq_image] at hp1 hp2
        rcases hp1 with ⟨s, ⟨_, hs1⟩, rfl⟩
        rcases hp2 with ⟨t, ⟨ht0, _⟩, ht_eq⟩
        have hEq : (1 - (1 + t) / 2) • a + ((1 + t) / 2) • b = (1 - s / 2) • a + (s / 2) • b := by
          calc (1 - (1 + t) / 2) • a + ((1 + t) / 2) • b
              = (1 - t) • m + t • b := by dsimp [m]; ext <;> dsimp <;> ring
            _ = (1 - s) • a + s • m := ht_eq
            _ = (1 - s / 2) • a + (s / 2) • b := by dsimp [m]; ext <;> dsimp <;> ring
        have hst := hAffInj hab hEq
        have hs_one : s = 1 := by linarith
        rw [Set.mem_singleton_iff, hs_one]
        simp
      exact ⟨hm_mem, hUnion, hne_am, hne_mb, hb_not, ha_not, hInter⟩

    have hSumPair : ∀ (n : ℕ) (g : ℕ → ℤ),
        ∑ i ∈ Finset.range (2 * n), g i = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1)) := by
      intro n g
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        ring

    have hSubdivProps : ∀ (P : List (ℝ × ℝ)), IsSimplePoly2D P →
        let Q := midSubdiv P
        Q.length = 2 * P.length ∧
        IsSimplePoly2D Q ∧
        polyEdgeSet2D Q = polyEdgeSet2D P ∧
        (∀ x : ℝ × ℝ, wRay Q x = wRay P x) ∧
        ((∀ p ∈ P, |p.1| < 3 ∧ |p.2| < 3) → ∀ q ∈ Q, |q.1| < 3 ∧ |q.2| < 3) := by
      intro P hSimp Q
      let N : ℕ := P.length
      have hN3 : 3 ≤ N := hSimp.1
      have hN0 : 0 < N := by omega
      have hQLen : Q.length = 2 * N := List.length_ofFn
      have hGetEven : ∀ (k : ℕ) (hk : k < N) (h2k : 2 * k < Q.length),
          Q[2 * k]'h2k = P[k]'hk := by
        intro k hk h2k
        dsimp only [Q, midSubdiv]
        rw [List.getElem_ofFn]
        simp only [Nat.mul_mod_right, ↓reduceIte]
        exact hGetIdx P (by omega) _ _
      have hGetOdd : ∀ (k : ℕ) (hk : k < N) (h2k1 : 2 * k + 1 < Q.length),
          Q[2 * k + 1]'h2k1 =
            (1 / 2 : ℝ) • (P[k]'hk + P[(k + 1) % N]'(Nat.mod_lt _ hN0)) := by
        intro k hk h2k1
        dsimp only [Q, midSubdiv]
        rw [List.getElem_ofFn]
        have hmod : (2 * k + 1) % 2 = 1 := by omega
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp only [hmod, one_ne_zero, ↓reduceIte]
        congr 1
        congr 1
        · exact hGetIdx P hdiv _ _
        · exact hGetIdx P (by rw [hdiv]) _ _
      have hMod2k2 : ∀ k < N, (2 * k + 2) % (2 * N) = 2 * ((k + 1) % N) := by
        intro k hk
        by_cases hk1 : k + 1 < N
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk1]; omega
        · have hk_eq : k + 1 = N := by omega
          have h2 : 2 * k + 2 = 2 * N := by omega
          rw [h2, hk_eq, Nat.mod_self, Nat.mod_self, mul_zero]
      have hMod2k3 : ∀ k < N, (2 * k + 3) % (2 * N) = 2 * ((k + 1) % N) + 1 := by
        intro k hk
        by_cases hk1 : k + 1 < N
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk1]; omega
        · have hk_eq : k + 1 = N := by omega
          have h3 : 2 * k + 3 = 1 + 2 * N := by omega
          rw [h3, hk_eq, Nat.add_mod_right, Nat.mod_self, mul_zero, zero_add,
              Nat.mod_eq_of_lt (by omega)]
      have hSubEdgeEven : ∀ (k : ℕ) (hk : k < N) (hi : 2 * k < Q.length),
          segment ℝ (Q[2 * k]'hi) (Q[(2 * k + 1) % Q.length]'(Nat.mod_lt _ (by omega))) =
            segment ℝ (P[k]'hk) ((1 / 2 : ℝ) • (P[k]'hk + P[(k + 1) % N]'(Nat.mod_lt _ hN0))) := by
        intro k hk hi
        have hm1 : (2 * k + 1) % Q.length = 2 * k + 1 := by
          rw [hQLen]; exact Nat.mod_eq_of_lt (by omega)
        rw [hGetEven k hk hi, hGetIdx Q hm1 _ (by omega), hGetOdd k hk (by omega)]
      have hSubEdgeOdd : ∀ (k : ℕ) (hk : k < N) (hi : 2 * k + 1 < Q.length),
          segment ℝ (Q[2 * k + 1]'hi) (Q[(2 * k + 1 + 1) % Q.length]'(Nat.mod_lt _ (by omega))) =
            segment ℝ ((1 / 2 : ℝ) • (P[k]'hk + P[(k + 1) % N]'(Nat.mod_lt _ hN0)))
              (P[(k + 1) % N]'(Nat.mod_lt _ hN0)) := by
        intro k hk hi
        have hm2 : (2 * k + 1 + 1) % Q.length = 2 * ((k + 1) % N) := by
          rw [hQLen]; exact hMod2k2 k hk
        have hlt2 : 2 * ((k + 1) % N) < Q.length := by
          rw [hQLen]; have := Nat.mod_lt (k + 1) hN0; omega
        rw [hGetOdd k hk hi, hGetIdx Q hm2 _ hlt2, hGetEven _ (Nat.mod_lt _ hN0) hlt2]
      have hSubInOrig : ∀ (i : Fin Q.length),
          segment ℝ (Q[i.val]'i.isLt)
            (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by have := i.isLt; omega))) ⊆
          segment ℝ (P[i.val / 2]'(by have := i.isLt; omega))
            (P[(i.val / 2 + 1) % N]'(Nat.mod_lt _ hN0)) := by
        intro i
        let k := i.val / 2
        have hk : k < N := by have := i.isLt; omega
        have hab := hSimp.2.1 ⟨k, hk⟩
        have hMP := hMidSegProps (P[k]'hk) (P[(k + 1) % N]'(Nat.mod_lt _ hN0)) hab
        change segment ℝ (Q[i.val]'i.isLt)
          (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by have := i.isLt; omega))) ⊆
          segment ℝ (P[k]'hk) (P[(k + 1) % N]'(Nat.mod_lt _ hN0))
        by_cases hev : i.val % 2 = 0
        · have hi_eq : i.val = 2 * k := by omega
          have hEq : segment ℝ (Q[i.val]'i.isLt)
              (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by have := i.isLt; omega))) =
              segment ℝ (Q[2 * k]'(by omega))
                (Q[(2 * k + 1) % Q.length]'(Nat.mod_lt _ (by omega))) := by
            congr 1
            · exact hGetIdx Q hi_eq _ _
            · exact hGetIdx Q (by rw [hi_eq]) _ _
          rw [hEq, hSubEdgeEven k hk (by omega), ← hMP.2.1]
          exact Set.subset_union_left
        · have hi_eq : i.val = 2 * k + 1 := by omega
          have hEq : segment ℝ (Q[i.val]'i.isLt)
              (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by have := i.isLt; omega))) =
              segment ℝ (Q[2 * k + 1]'(by omega))
                (Q[(2 * k + 1 + 1) % Q.length]'(Nat.mod_lt _ (by omega))) := by
            congr 1
            · exact hGetIdx Q hi_eq _ _
            · exact hGetIdx Q (by rw [hi_eq]) _ _
          rw [hEq, hSubEdgeOdd k hk (by omega), ← hMP.2.1]
          exact Set.subset_union_right
      refine ⟨hQLen, ?_, ?_, ?_, ?_⟩
      · refine ⟨by omega, ?_, ?_, ?_⟩
        · intro i
          let k := i.val / 2
          have hk : k < N := by have := i.isLt; omega
          have hab := hSimp.2.1 ⟨k, hk⟩
          have hMP := hMidSegProps (P[k]'hk) (P[(k + 1) % N]'(Nat.mod_lt _ hN0)) hab
          by_cases hev : i.val % 2 = 0
          · have hi_eq : i.val = 2 * k := by omega
            have hm1 : (i.val + 1) % Q.length = 2 * k + 1 := by
              calc (i.val + 1) % Q.length = (2 * k + 1) % (2 * N) := by
                    rw [hi_eq]; exact congrArg ((2 * k + 1) % ·) hQLen
                _ = 2 * k + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hGetIdx Q hi_eq _ (by omega), hGetEven k hk (by omega),
                hGetIdx Q hm1 _ (by omega), hGetOdd k hk (by omega)]
            exact hMP.2.2.1
          · have hi_eq : i.val = 2 * k + 1 := by omega
            have hm2 : (i.val + 1) % Q.length = 2 * ((k + 1) % N) := by
              calc (i.val + 1) % Q.length = (2 * k + 2) % (2 * N) := by
                    rw [hi_eq]; exact congrArg ((2 * k + 2) % ·) hQLen
                _ = 2 * ((k + 1) % N) := hMod2k2 k hk
            have hlt2 : 2 * ((k + 1) % N) < Q.length := by
              rw [hQLen]; have := Nat.mod_lt (k + 1) hN0; omega
            rw [hGetIdx Q hi_eq _ (by omega), hGetOdd k hk (by omega),
                hGetIdx Q hm2 _ hlt2, hGetEven _ (Nat.mod_lt _ hN0) hlt2]
            exact hMP.2.2.2.1
        · intro i
          let k := i.val / 2
          have hk : k < N := by have := i.isLt; omega
          have hab := hSimp.2.1 ⟨k, hk⟩
          have hMP := hMidSegProps (P[k]'hk) (P[(k + 1) % N]'(Nat.mod_lt _ hN0)) hab
          by_cases hev : i.val % 2 = 0
          · have hi_eq : i.val = 2 * k := by omega
            have hm1 : (i.val + 1) % Q.length = 2 * k + 1 := by
              calc (i.val + 1) % Q.length = (2 * k + 1) % (2 * N) := by
                    rw [hi_eq]; exact congrArg ((2 * k + 1) % ·) hQLen
                _ = 2 * k + 1 := Nat.mod_eq_of_lt (by omega)
            have hm2 : (i.val + 2) % Q.length = (2 * k + 1 + 1) % Q.length := by rw [hi_eq]
            have hS1 : segment ℝ (Q[i.val]'i.isLt)
                (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega))) =
                segment ℝ (P[k]'hk) ((1 / 2 : ℝ) • (P[k]'hk + P[(k + 1) % N]'(Nat.mod_lt _ hN0))) := by
              calc segment ℝ (Q[i.val]'i.isLt) (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega)))
                  = segment ℝ (Q[2 * k]'(by omega))
                      (Q[(2 * k + 1) % Q.length]'(Nat.mod_lt _ (by omega))) := by
                    congr 1
                    · exact hGetIdx Q hi_eq _ _
                    · exact hGetIdx Q (by rw [hi_eq]) _ _
                _ = _ := hSubEdgeEven k hk (by omega)
            have hS2 : segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega)))
                (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (by omega))) =
                segment ℝ ((1 / 2 : ℝ) • (P[k]'hk + P[(k + 1) % N]'(Nat.mod_lt _ hN0)))
                  (P[(k + 1) % N]'(Nat.mod_lt _ hN0)) := by
              calc segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega)))
                    (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (by omega)))
                  = segment ℝ (Q[2 * k + 1]'(by omega))
                      (Q[(2 * k + 1 + 1) % Q.length]'(Nat.mod_lt _ (by omega))) := by
                    congr 1
                    · exact hGetIdx Q hm1 _ _
                    · exact hGetIdx Q hm2 _ _
                _ = _ := hSubEdgeOdd k hk (by omega)
            rw [hS1, hS2, hGetIdx Q hm1 _ (by omega), hGetOdd k hk (by omega)]
            exact hMP.2.2.2.2.2.2
          · have hi_eq : i.val = 2 * k + 1 := by omega
            let k' := (k + 1) % N
            have hk' : k' < N := Nat.mod_lt _ hN0
            have hm1 : (i.val + 1) % Q.length = 2 * k' := by
              dsimp [k']
              calc (i.val + 1) % Q.length = (2 * k + 2) % (2 * N) := by
                    rw [hi_eq]; exact congrArg ((2 * k + 2) % ·) hQLen
                _ = 2 * ((k + 1) % N) := hMod2k2 k hk
            have hm2 : (i.val + 2) % Q.length = (2 * k' + 1) % Q.length := by
              calc (i.val + 2) % Q.length = (2 * k + 3) % (2 * N) := by
                    rw [hi_eq]; exact congrArg ((2 * k + 3) % ·) hQLen
                _ = 2 * k' + 1 := hMod2k3 k hk
                _ = (2 * k' + 1) % (2 * N) := (Nat.mod_eq_of_lt (by omega)).symm
                _ = (2 * k' + 1) % Q.length := congrArg ((2 * k' + 1) % ·) hQLen.symm
            have hSub1 := hSubInOrig i
            have hS2 : segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega)))
                (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (by omega))) ⊆
                segment ℝ (P[k']'hk') (P[(k' + 1) % N]'(Nat.mod_lt _ hN0)) := by
              have hEq2 : segment ℝ (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega)))
                  (Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (by omega))) =
                  segment ℝ (Q[2 * k']'(by omega))
                    (Q[(2 * k' + 1) % Q.length]'(Nat.mod_lt _ (by omega))) := by
                congr 1
                · exact hGetIdx Q hm1 _ _
                · exact hGetIdx Q hm2 _ _
              rw [hEq2]
              have hRaw := hSubInOrig ⟨2 * k', by omega⟩
              dsimp only at hRaw
              have hdiv : 2 * k' / 2 = k' := by omega
              have hEqOrig : segment ℝ (P[2 * k' / 2]'(by omega))
                  (P[(2 * k' / 2 + 1) % N]'(Nat.mod_lt _ hN0)) =
                  segment ℝ (P[k']'hk') (P[(k' + 1) % N]'(Nat.mod_lt _ hN0)) := by
                congr 1
                · exact hGetIdx P hdiv _ _
                · exact hGetIdx P (by rw [hdiv]) _ _
              exact hEqOrig ▸ hRaw
            intro p ⟨hp1, hp2⟩
            have hp_orig1 : p ∈ segment ℝ (P[k]'hk) (P[k']'hk') := hSub1 hp1
            have hk'1 : (k' + 1) % N = (k + 2) % N := by dsimp [k']; rw [Nat.mod_add_mod]
            have hp_orig2 : p ∈ segment ℝ (P[k']'hk') (P[(k + 2) % N]'(Nat.mod_lt _ hN0)) := by
              have hEqP : segment ℝ (P[k']'hk') (P[(k' + 1) % N]'(Nat.mod_lt _ hN0)) =
                  segment ℝ (P[k']'hk') (P[(k + 2) % N]'(Nat.mod_lt _ hN0)) := by
                congr 1
                exact hGetIdx P hk'1 _ _
              exact hEqP ▸ hS2 hp2
            have hp_eq := hSimp.2.2.1 ⟨k, hk⟩ ⟨hp_orig1, hp_orig2⟩
            rw [Set.mem_singleton_iff] at hp_eq ⊢
            rw [hGetIdx Q hm1 _ (by omega), hGetEven k' hk' (by omega)]
            exact hp_eq
        · intro i j hne h12 h21
          let k₁ := i.val / 2
          let k₂ := j.val / 2
          have hk₁ : k₁ < N := by have := i.isLt; omega
          have hk₂ : k₂ < N := by have := j.isLt; omega
          by_cases hk_eq : k₁ = k₂
          · exfalso
            by_cases hi_ev : i.val % 2 = 0
            · have hj_eq : j.val = i.val + 1 := by omega
              apply h12
              rw [Nat.mod_eq_of_lt (by have := j.isLt; omega)]
              omega
            · have hi_eq : i.val = j.val + 1 := by omega
              apply h21
              rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
              omega
          · by_cases hk12 : (k₁ + 1) % N = k₂
            · rw [Set.disjoint_left]
              intro p hp_i hp_j
              have hp_o1 := hSubInOrig i hp_i
              have hp_o2 := hSubInOrig j hp_j
              have hk2_next : (k₂ + 1) % N = (k₁ + 2) % N := by
                rw [← hk12, Nat.mod_add_mod]
              have hp_o2' : p ∈ segment ℝ (P[(k₁ + 1) % N]'(Nat.mod_lt _ hN0))
                  (P[(k₁ + 2) % N]'(Nat.mod_lt _ hN0)) := by
                have hEqSeg : segment ℝ (P[k₂]'hk₂) (P[(k₂ + 1) % N]'(Nat.mod_lt _ hN0)) =
                    segment ℝ (P[(k₁ + 1) % N]'(Nat.mod_lt _ hN0))
                      (P[(k₁ + 2) % N]'(Nat.mod_lt _ hN0)) := by
                  congr 1
                  · exact hGetIdx P hk12.symm _ _
                  · exact hGetIdx P hk2_next _ _
                exact hEqSeg ▸ hp_o2
              have hp_vtx : p = P[(k₁ + 1) % N]'(Nat.mod_lt _ hN0) :=
                Set.mem_singleton_iff.mp (hSimp.2.2.1 ⟨k₁, hk₁⟩ ⟨hp_o1, hp_o2'⟩)
              by_cases hi_ev : i.val % 2 = 0
              · have hi_eq : i.val = 2 * k₁ := by omega
                have hEqI : segment ℝ (Q[i.val]'i.isLt)
                    (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega))) =
                    segment ℝ (Q[2 * k₁]'(by omega))
                      (Q[(2 * k₁ + 1) % Q.length]'(Nat.mod_lt _ (by omega))) := by
                  congr 1
                  · exact hGetIdx Q hi_eq _ _
                  · exact hGetIdx Q (by rw [hi_eq]) _ _
                rw [hEqI, hSubEdgeEven k₁ hk₁ (by omega), hp_vtx] at hp_i
                exact (hMidSegProps _ _ (hSimp.2.1 ⟨k₁, hk₁⟩)).2.2.2.2.1 hp_i
              · have hi_eq : i.val = 2 * k₁ + 1 := by omega
                have hj_odd : j.val % 2 ≠ 0 := by
                  intro hj_ev
                  have hj_eq : j.val = 2 * k₂ := by omega
                  apply h12
                  calc (i.val + 1) % Q.length = (2 * k₁ + 2) % (2 * N) := by
                        rw [hi_eq]; exact congrArg ((2 * k₁ + 2) % ·) hQLen
                    _ = 2 * ((k₁ + 1) % N) := hMod2k2 k₁ hk₁
                    _ = j.val := by rw [hk12, hj_eq]
                have hj_eq : j.val = 2 * k₂ + 1 := by omega
                have hEqJ : segment ℝ (Q[j.val]'j.isLt)
                    (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (by omega))) =
                    segment ℝ (Q[2 * k₂ + 1]'(by omega))
                      (Q[(2 * k₂ + 1 + 1) % Q.length]'(Nat.mod_lt _ (by omega))) := by
                  congr 1
                  · exact hGetIdx Q hj_eq _ _
                  · exact hGetIdx Q (by rw [hj_eq]) _ _
                have hp_vtx2 : p = P[k₂]'hk₂ := hp_vtx.trans (hGetIdx P hk12 _ _)
                rw [hEqJ, hSubEdgeOdd k₂ hk₂ (by omega), hp_vtx2] at hp_j
                exact (hMidSegProps _ _ (hSimp.2.1 ⟨k₂, hk₂⟩)).2.2.2.2.2.1 hp_j
            · by_cases hk21 : (k₂ + 1) % N = k₁
              · rw [Set.disjoint_left]
                intro p hp_i hp_j
                have hp_o1 := hSubInOrig i hp_i
                have hp_o2 := hSubInOrig j hp_j
                have hk1_next : (k₁ + 1) % N = (k₂ + 2) % N := by
                  rw [← hk21, Nat.mod_add_mod]
                have hp_o1' : p ∈ segment ℝ (P[(k₂ + 1) % N]'(Nat.mod_lt _ hN0))
                    (P[(k₂ + 2) % N]'(Nat.mod_lt _ hN0)) := by
                  have hEqSeg : segment ℝ (P[k₁]'hk₁) (P[(k₁ + 1) % N]'(Nat.mod_lt _ hN0)) =
                      segment ℝ (P[(k₂ + 1) % N]'(Nat.mod_lt _ hN0))
                        (P[(k₂ + 2) % N]'(Nat.mod_lt _ hN0)) := by
                    congr 1
                    · exact hGetIdx P hk21.symm _ _
                    · exact hGetIdx P hk1_next _ _
                  exact hEqSeg ▸ hp_o1
                have hp_vtx : p = P[(k₂ + 1) % N]'(Nat.mod_lt _ hN0) :=
                  Set.mem_singleton_iff.mp (hSimp.2.2.1 ⟨k₂, hk₂⟩ ⟨hp_o2, hp_o1'⟩)
                by_cases hj_ev : j.val % 2 = 0
                · have hj_eq : j.val = 2 * k₂ := by omega
                  have hEqJ : segment ℝ (Q[j.val]'j.isLt)
                      (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (by omega))) =
                      segment ℝ (Q[2 * k₂]'(by omega))
                        (Q[(2 * k₂ + 1) % Q.length]'(Nat.mod_lt _ (by omega))) := by
                    congr 1
                    · exact hGetIdx Q hj_eq _ _
                    · exact hGetIdx Q (by rw [hj_eq]) _ _
                  rw [hEqJ, hSubEdgeEven k₂ hk₂ (by omega), hp_vtx] at hp_j
                  exact (hMidSegProps _ _ (hSimp.2.1 ⟨k₂, hk₂⟩)).2.2.2.2.1 hp_j
                · have hj_eq : j.val = 2 * k₂ + 1 := by omega
                  have hi_odd : i.val % 2 ≠ 0 := by
                    intro hi_ev
                    have hi_eq : i.val = 2 * k₁ := by omega
                    apply h21
                    calc (j.val + 1) % Q.length = (2 * k₂ + 2) % (2 * N) := by
                          rw [hj_eq]; exact congrArg ((2 * k₂ + 2) % ·) hQLen
                      _ = 2 * ((k₂ + 1) % N) := hMod2k2 k₂ hk₂
                      _ = i.val := by rw [hk21, hi_eq]
                  have hi_eq : i.val = 2 * k₁ + 1 := by omega
                  have hEqI : segment ℝ (Q[i.val]'i.isLt)
                      (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega))) =
                      segment ℝ (Q[2 * k₁ + 1]'(by omega))
                        (Q[(2 * k₁ + 1 + 1) % Q.length]'(Nat.mod_lt _ (by omega))) := by
                    congr 1
                    · exact hGetIdx Q hi_eq _ _
                    · exact hGetIdx Q (by rw [hi_eq]) _ _
                  have hp_vtx1 : p = P[k₁]'hk₁ := hp_vtx.trans (hGetIdx P hk21 _ _)
                  rw [hEqI, hSubEdgeOdd k₁ hk₁ (by omega), hp_vtx1] at hp_i
                  exact (hMidSegProps _ _ (hSimp.2.1 ⟨k₁, hk₁⟩)).2.2.2.2.2.1 hp_i
              · exact (hSimp.2.2.2 ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hk_eq hk12 hk21).mono
                  (hSubInOrig i) (hSubInOrig j)
      · ext p
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        constructor
        · rintro ⟨i, hp⟩
          exact ⟨⟨i.val / 2, by have := i.isLt; omega⟩, hSubInOrig i hp⟩
        · rintro ⟨k, hp⟩
          have hab := hSimp.2.1 k
          rw [← (hMidSegProps _ _ hab).2.1] at hp
          rcases hp with hpL | hpR
          · refine ⟨⟨2 * k.val, by omega⟩, ?_⟩
            rwa [hSubEdgeEven k.val k.isLt (by omega)]
          · refine ⟨⟨2 * k.val + 1, by omega⟩, ?_⟩
            rwa [hSubEdgeOdd k.val k.isLt (by omega)]
      · intro x
        unfold wRay
        rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
        let fQ : ℕ → ℤ := fun i =>
          if hi : i < Q.length then
            edgeCrossInt (Q[i]'hi) (Q[(i + 1) % Q.length]'(Nat.mod_lt _ (by omega))) x
          else 0
        let fP : ℕ → ℤ := fun k =>
          if hk : k < N then
            edgeCrossInt (P[k]'hk) (P[(k + 1) % N]'(Nat.mod_lt _ hN0)) x
          else 0
        have hSumQ : (∑ i : Fin Q.length,
            edgeCrossInt (Q[i.val]'i.isLt)
              (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x) =
            ∑ i ∈ Finset.range (2 * N), fQ i := by
          have h1 : (∑ i : Fin Q.length,
              edgeCrossInt (Q[i.val]'i.isLt)
                (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x) =
              ∑ i : Fin Q.length, fQ i.val := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [fQ]; rw [dite_cond_eq_true (eq_true i.isLt)]
          rw [h1, Fin.sum_univ_eq_sum_range, hQLen]
        have hSumP : (∑ k : Fin N,
            edgeCrossInt (P[k.val]'k.isLt)
              (P[(k.val + 1) % N]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) x) =
            ∑ k ∈ Finset.range N, fP k := by
          have h1 : (∑ k : Fin N,
              edgeCrossInt (P[k.val]'k.isLt)
                (P[(k.val + 1) % N]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) x) =
              ∑ k : Fin N, fP k.val := by
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [fP]; rw [dite_cond_eq_true (eq_true k.isLt)]
          rw [h1, Fin.sum_univ_eq_sum_range]
        rw [hSumQ, hSumP, hSumPair]
        refine Finset.sum_congr rfl fun k hk_mem => ?_
        have hk : k < N := Finset.mem_range.mp hk_mem
        have h2k : 2 * k < Q.length := by omega
        have h2k1 : 2 * k + 1 < Q.length := by omega
        dsimp only [fQ, fP]
        rw [dite_cond_eq_true (eq_true h2k), dite_cond_eq_true (eq_true h2k1),
            dite_cond_eq_true (eq_true hk)]
        have hm1 : (2 * k + 1) % Q.length = 2 * k + 1 := by
          rw [hQLen]; exact Nat.mod_eq_of_lt (by omega)
        have hm2 : (2 * k + 1 + 1) % Q.length = 2 * ((k + 1) % N) := by
          rw [hQLen]; exact hMod2k2 k hk
        have hlt2 : 2 * ((k + 1) % N) < Q.length := by
          rw [hQLen]; have := Nat.mod_lt (k + 1) hN0; omega
        rw [hGetEven k hk h2k, hGetIdx Q hm1 _ h2k1, hGetOdd k hk h2k1,
            hGetIdx Q hm2 _ hlt2, hGetEven _ (Nat.mod_lt _ hN0) hlt2]
        exact hWind.2.1 _ _ _ x (hMidSegProps _ _ (hSimp.2.1 ⟨k, hk⟩)).1
      · intro hInSq q hq
        dsimp only [Q, midSubdiv] at hq
        rcases List.mem_ofFn.mp hq with ⟨m, rfl⟩
        by_cases hev : m.val % 2 = 0
        · simp only [hev, ↓reduceIte]
          exact hInSq _ (List.getElem_mem _)
        · simp only [hev, ↓reduceIte]
          have hm_lt : m.val / 2 < P.length := by have := m.isLt; omega
          have hm1_lt : (m.val / 2 + 1) % P.length < P.length := Nat.mod_lt _ hN0
          let pa := P[m.val / 2]'hm_lt
          let pb := P[(m.val / 2 + 1) % P.length]'hm1_lt
          have ha : |pa.1| < 3 ∧ |pa.2| < 3 := hInSq pa (List.getElem_mem _)
          have hb : |pb.1| < 3 ∧ |pb.2| < 3 := hInSq pb (List.getElem_mem _)
          change |(1 / 2 : ℝ) * (pa.1 + pb.1)| < 3 ∧ |(1 / 2 : ℝ) * (pa.2 + pb.2)| < 3
          refine ⟨?_, ?_⟩
          · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith [abs_add_le pa.1 pb.1, ha.1, hb.1]
          · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith [abs_add_le pa.2 pb.2, ha.2, hb.2]

    have hRotGet : ∀ (L : List (ℝ × ℝ)) (u j : ℕ) (hu : u < L.length)
        (hj : j < (rotList2D L u).length),
        (rotList2D L u)[j]'hj = L[(u + j) % L.length]'(Nat.mod_lt _ (by omega)) := by
      intro L u j hu hj
      have hDropLen : (L.drop u).length = L.length - u := List.length_drop
      have hTakeLen : (L.take u).length = u := List.length_take_of_le (Nat.le_of_lt hu)
      have hRotLen : (rotList2D L u).length = L.length := (hRotProps L u hu).1
      have hjL : j < L.length := hRotLen ▸ hj
      have hjApp : j < (L.drop u ++ L.take u).length := by
        rw [List.length_append, hDropLen, hTakeLen]; omega
      trans ((L.drop u ++ L.take u)[j]'hjApp)
      · rfl
      by_cases hlt : j < (L.drop u).length
      · rw [List.getElem_append_left hlt, List.getElem_drop]
        have hlt' : u + j < L.length := by omega
        exact hGetIdx L (Nat.mod_eq_of_lt hlt').symm _ _
      · have hge : (L.drop u).length ≤ j := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right hge, List.getElem_take]
        have hmod : (u + j) % L.length = j - (L.drop u).length := by
          rw [hDropLen]
          have heq : u + j = (j - (L.length - u)) + L.length := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact hGetIdx L hmod.symm _ _

    have hLexMid : ∀ {a b : ℝ × ℝ}, LexLt2D a b →
        LexLt2D a ((1 / 2 : ℝ) • (a + b)) ∧ LexLt2D ((1 / 2 : ℝ) • (a + b)) b := by
      intro a b hab
      rcases hab with h1 | ⟨h1, h2⟩
      · exact ⟨Or.inl (by dsimp; linarith), Or.inl (by dsimp; linarith)⟩
      · exact ⟨Or.inr ⟨by dsimp; linarith, by dsimp; linarith⟩,
               Or.inr ⟨by dsimp; linarith, by dsimp; linarith⟩⟩

    have hLexTrans : ∀ {a b c : ℝ × ℝ}, LexLt2D a b → LexLt2D b c → LexLt2D a c := by
      intro a b c hab hbc
      unfold LexLt2D at hab hbc ⊢
      rw [← Prod.Lex.toLex_lt_toLex] at hab hbc ⊢
      exact lt_trans hab hbc

    have hExtremaRot : ∀ (P : List (ℝ × ℝ)), IsSimplePoly2D P →
        let Q := midSubdiv P
        ∃ (u₀ d_max : ℕ),
          u₀ < Q.length ∧
          2 ≤ d_max ∧
          d_max + 2 ≤ Q.length ∧
          let Q_tgt := rotList2D Q u₀
          (∀ (h0 : 0 < Q_tgt.length) (hd : d_max < Q_tgt.length),
            (Q_tgt[0]'h0).1 < (Q_tgt[d_max]'hd).1) ∧
          (∀ (h0 : 0 < Q_tgt.length) (j : Fin Q_tgt.length), j.val ≠ 0 →
            LexLt2D (Q_tgt[0]'h0) (Q_tgt[j.val]'j.isLt)) ∧
          (∀ (hd : d_max < Q_tgt.length) (j : Fin Q_tgt.length), j.val ≠ d_max →
            LexLt2D (Q_tgt[j.val]'j.isLt) (Q_tgt[d_max]'hd)) := by
      intro P hSimp Q
      let N : ℕ := P.length
      have hN3 : 3 ≤ N := hSimp.1
      have hN0 : 0 < N := by omega
      have hQLen : Q.length = 2 * N := List.length_ofFn
      have hVtxInj : ∀ i j : Fin N, i ≠ j → P[i.val]'i.isLt ≠ P[j.val]'j.isLt := by
        intro i j hij hEq
        have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases h12 : (i.val + 1) % N = j.val
        · exact hSimp.2.1 i (hEq.trans (hGetIdx P h12.symm _ _))
        · by_cases h21 : (j.val + 1) % N = i.val
          · exact hSimp.2.1 j (hEq.symm.trans (hGetIdx P h21.symm _ _))
          · exact Set.disjoint_left.mp (hSimp.2.2.2 i j hij_val h12 h21)
              (left_mem_segment ℝ _ _) (hEq ▸ left_mem_segment ℝ _ _)
      have hUnivNe : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN0⟩, Finset.mem_univ _⟩
      obtain ⟨i_min, _, hMin⟩ :=
        Finset.exists_min_image (Finset.univ : Finset (Fin N))
          (fun k : Fin N => toLex (P[k.val]'k.isLt)) hUnivNe
      obtain ⟨i_max, _, hMax⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin N))
          (fun k : Fin N => toLex (P[k.val]'k.isLt)) hUnivNe
      have hMinStrict : ∀ k : Fin N, k ≠ i_min → LexLt2D (P[i_min.val]'i_min.isLt) (P[k.val]'k.isLt) := by
        intro k hk
        unfold LexLt2D
        rw [← Prod.Lex.toLex_lt_toLex]
        exact lt_of_le_of_ne (hMin k (Finset.mem_univ k))
          (fun h => hVtxInj i_min k hk.symm (toLex.injective h))
      have hMaxStrict : ∀ k : Fin N, k ≠ i_max → LexLt2D (P[k.val]'k.isLt) (P[i_max.val]'i_max.isLt) := by
        intro k hk
        unfold LexLt2D
        rw [← Prod.Lex.toLex_lt_toLex]
        exact lt_of_le_of_ne (hMax k (Finset.mem_univ k))
          (fun h => hVtxInj k i_max hk (toLex.injective h))
      have hMinNeMax : i_min ≠ i_max := by
        intro hEq
        let k₀ : Fin N := ⟨(i_min.val + 1) % N, Nat.mod_lt _ hN0⟩
        have hk₀ : k₀ ≠ i_min := by
          intro hk
          have hv : (i_min.val + 1) % N = i_min.val := Fin.mk.inj hk
          by_cases hlt : i_min.val + 1 < N
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have : i_min.val + 1 = N := by omega
            rw [this, Nat.mod_self] at hv; omega
        have h1 := (Prod.Lex.toLex_lt_toLex).mpr (hMinStrict k₀ hk₀)
        have h2 := (Prod.Lex.toLex_lt_toLex).mpr (hMaxStrict k₀ (hEq ▸ hk₀))
        rw [hEq] at h1
        exact lt_asymm h1 h2
      have hSpanP : (P[i_min.val]'i_min.isLt).1 < (P[i_max.val]'i_max.isLt).1 := by
        have hLexMM := hMinStrict i_max hMinNeMax.symm
        have hle : (P[i_min.val]'i_min.isLt).1 ≤ (P[i_max.val]'i_max.isLt).1 := by
          rcases hLexMM with h1 | ⟨h1, _⟩ <;> linarith
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          let x₀ : ℝ := (P[i_max.val]'i_max.isLt).1
          have hAllX : ∀ k : Fin N, (P[k.val]'k.isLt).1 = x₀ := by
            intro k
            have hlo : (P[i_min.val]'i_min.isLt).1 ≤ (P[k.val]'k.isLt).1 := by
              by_cases hk : k = i_min
              · subst hk; exact le_rfl
              · rcases hMinStrict k hk with h1 | ⟨h1, _⟩ <;> linarith
            have hhi : (P[k.val]'k.isLt).1 ≤ x₀ := by
              by_cases hk : k = i_max
              · subst hk; exact le_rfl
              · rcases hMaxStrict k hk with h1 | ⟨h1, _⟩ <;> linarith
            linarith
          let ip_val : ℕ := (i_max.val + N - 1) % N
          let in_val : ℕ := (i_max.val + 1) % N
          let i_prev : Fin N := ⟨ip_val, Nat.mod_lt _ hN0⟩
          let i_next : Fin N := ⟨in_val, Nat.mod_lt _ hN0⟩
          have hip_succ : (ip_val + 1) % N = i_max.val := by
            by_cases h0m : i_max.val = 0
            · have hip_eq : ip_val = N - 1 := by
                dsimp only [ip_val]
                rw [h0m, zero_add]
                exact Nat.mod_eq_of_lt (by omega)
              rw [hip_eq, show N - 1 + 1 = N by omega, Nat.mod_self, h0m]
            · have hip_eq : ip_val = i_max.val - 1 := by
                dsimp only [ip_val]
                rw [show i_max.val + N - 1 = (i_max.val - 1) + N by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hip_eq, show i_max.val - 1 + 1 = i_max.val by omega,
                  Nat.mod_eq_of_lt i_max.isLt]
          have hip_succ2 : (ip_val + 2) % N = in_val := by
            calc (ip_val + 2) % N = ((ip_val + 1) % N + 1) % N :=
                  (Nat.mod_add_mod (ip_val + 1) N 1).symm
              _ = (i_max.val + 1) % N := by rw [hip_succ]
              _ = in_val := rfl
          have hip_ne : i_prev ≠ i_max := by
            intro h
            have hv : ip_val = i_max.val := Fin.mk.inj h
            rw [hv] at hip_succ
            by_cases hlt : i_max.val + 1 < N
            · rw [Nat.mod_eq_of_lt hlt] at hip_succ; omega
            · have hEqN : i_max.val + 1 = N := by omega
              rw [hEqN, Nat.mod_self] at hip_succ; omega
          have hin_ne : i_next ≠ i_max := by
            intro h
            have hv : (i_max.val + 1) % N = i_max.val := Fin.mk.inj h
            by_cases hlt : i_max.val + 1 < N
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · have hEqN : i_max.val + 1 = N := by omega
              rw [hEqN, Nat.mod_self] at hv; omega
          have hya_lt : (P[i_prev.val]'i_prev.isLt).2 < (P[i_max.val]'i_max.isLt).2 := by
            rcases hMaxStrict i_prev hip_ne with h1 | ⟨_, h2⟩
            · linarith [hAllX i_prev, hAllX i_max]
            · exact h2
          have hyc_lt : (P[i_next.val]'i_next.isLt).2 < (P[i_max.val]'i_max.isLt).2 := by
            rcases hMaxStrict i_next hin_ne with h1 | ⟨_, h2⟩
            · linarith [hAllX i_next, hAllX i_max]
            · exact h2
          let ya := (P[i_prev.val]'i_prev.isLt).2
          let yb := (P[i_max.val]'i_max.isLt).2
          let yc := (P[i_next.val]'i_next.isLt).2
          have hPa : P[i_prev.val]'i_prev.isLt = (x₀, ya) := Prod.ext (hAllX i_prev) rfl
          have hPb : P[(i_prev.val + 1) % N]'(Nat.mod_lt _ hN0) = (x₀, yb) :=
            hGetIdx P hip_succ _ i_max.isLt
          have hPc : P[(i_prev.val + 2) % N]'(Nat.mod_lt _ hN0) = (x₀, yc) := by
            rw [hGetIdx P hip_succ2 _ i_next.isLt]
            exact Prod.ext (hAllX i_next) rfl
          let p_star : ℝ × ℝ := (x₀, max ya yc)
          have hp1 : p_star ∈ segment ℝ (P[i_prev.val]'i_prev.isLt)
              (P[(i_prev.val + 1) % N]'(Nat.mod_lt _ hN0)) := by
            rw [hPa, hPb, hSegVert x₀ ya yb (le_of_lt hya_lt)]
            exact ⟨rfl, le_max_left ya yc, max_le (le_of_lt hya_lt) (le_of_lt hyc_lt)⟩
          have hp2 : p_star ∈ segment ℝ (P[(i_prev.val + 1) % N]'(Nat.mod_lt _ hN0))
              (P[(i_prev.val + 2) % N]'(Nat.mod_lt _ hN0)) := by
            rw [hPb, hPc, segment_symm, hSegVert x₀ yc yb (le_of_lt hyc_lt)]
            exact ⟨rfl, le_max_right ya yc, max_le (le_of_lt hya_lt) (le_of_lt hyc_lt)⟩
          have hp_eq := hSimp.2.2.1 i_prev ⟨hp1, hp2⟩
          rw [Set.mem_singleton_iff, hPb] at hp_eq
          have hy_eq : max ya yc = yb := congrArg Prod.snd hp_eq
          linarith [max_lt hya_lt hyc_lt]

      have hQEven : ∀ (k : ℕ) (hk : k < N) (h2k : 2 * k < Q.length),
          Q[2 * k]'h2k = P[k]'hk := by
        intro k hk h2k
        dsimp only [Q, midSubdiv]
        rw [List.getElem_ofFn]
        simp only [Nat.mul_mod_right, ↓reduceIte]
        exact hGetIdx P (by omega) _ _
      have hQMin : ∀ (m : Fin Q.length), m.val ≠ 2 * i_min.val →
          LexLt2D (P[i_min.val]'i_min.isLt) (Q[m.val]'m.isLt) := by
        intro m hm
        by_cases hev : m.val % 2 = 0
        · let k : Fin N := ⟨m.val / 2, by have := m.isLt; omega⟩
          have hm_eq : m.val = 2 * k.val := by dsimp only [k]; omega
          have hk_ne : k ≠ i_min := fun h => hm (hm_eq.trans (by rw [h]))
          rw [hGetIdx Q hm_eq _ (by omega), hQEven k.val k.isLt (by omega)]
          exact hMinStrict k hk_ne
        · let k : Fin N := ⟨m.val / 2, by have := m.isLt; omega⟩
          let k1 : Fin N := ⟨(k.val + 1) % N, Nat.mod_lt _ hN0⟩
          have hQm : Q[m.val]'m.isLt = (1 / 2 : ℝ) • (P[k.val]'k.isLt + P[k1.val]'k1.isLt) := by
            dsimp only [Q, midSubdiv]
            rw [List.getElem_ofFn]
            simp only [hev, ↓reduceIte]
            rfl
          rw [hQm]
          have hab := hSimp.2.1 k
          have hlt_or : LexLt2D (P[k.val]'k.isLt) (P[k1.val]'k1.isLt) ∨
              LexLt2D (P[k1.val]'k1.isLt) (P[k.val]'k.isLt) := by
            rcases lt_trichotomy (toLex (P[k.val]'k.isLt)) (toLex (P[k1.val]'k1.isLt)) with h | h | h
            · exact Or.inl (Prod.Lex.toLex_lt_toLex.mp h)
            · exact absurd (toLex.injective h) hab
            · exact Or.inr (Prod.Lex.toLex_lt_toLex.mp h)
          rcases hlt_or with hlt | hgt
          · have hmid := (hLexMid hlt).1
            by_cases hk : k = i_min
            · subst hk; exact hmid
            · exact hLexTrans (hMinStrict k hk) hmid
          · have hmid : LexLt2D (P[k1.val]'k1.isLt)
                ((1 / 2 : ℝ) • (P[k.val]'k.isLt + P[k1.val]'k1.isLt)) := by
              rw [add_comm]; exact (hLexMid hgt).1
            by_cases hk1 : k1 = i_min
            · subst hk1; exact hmid
            · exact hLexTrans (hMinStrict k1 hk1) hmid
      have hQMax : ∀ (m : Fin Q.length), m.val ≠ 2 * i_max.val →
          LexLt2D (Q[m.val]'m.isLt) (P[i_max.val]'i_max.isLt) := by
        intro m hm
        by_cases hev : m.val % 2 = 0
        · let k : Fin N := ⟨m.val / 2, by have := m.isLt; omega⟩
          have hm_eq : m.val = 2 * k.val := by dsimp only [k]; omega
          have hk_ne : k ≠ i_max := fun h => hm (hm_eq.trans (by rw [h]))
          rw [hGetIdx Q hm_eq _ (by omega), hQEven k.val k.isLt (by omega)]
          exact hMaxStrict k hk_ne
        · let k : Fin N := ⟨m.val / 2, by have := m.isLt; omega⟩
          let k1 : Fin N := ⟨(k.val + 1) % N, Nat.mod_lt _ hN0⟩
          have hQm : Q[m.val]'m.isLt = (1 / 2 : ℝ) • (P[k.val]'k.isLt + P[k1.val]'k1.isLt) := by
            dsimp only [Q, midSubdiv]
            rw [List.getElem_ofFn]
            simp only [hev, ↓reduceIte]
            rfl
          rw [hQm]
          have hab := hSimp.2.1 k
          have hlt_or : LexLt2D (P[k.val]'k.isLt) (P[k1.val]'k1.isLt) ∨
              LexLt2D (P[k1.val]'k1.isLt) (P[k.val]'k.isLt) := by
            rcases lt_trichotomy (toLex (P[k.val]'k.isLt)) (toLex (P[k1.val]'k1.isLt)) with h | h | h
            · exact Or.inl (Prod.Lex.toLex_lt_toLex.mp h)
            · exact absurd (toLex.injective h) hab
            · exact Or.inr (Prod.Lex.toLex_lt_toLex.mp h)
          rcases hlt_or with hlt | hgt
          · have hmid := (hLexMid hlt).2
            by_cases hk1 : k1 = i_max
            · subst hk1; exact hmid
            · exact hLexTrans hmid (hMaxStrict k1 hk1)
          · have hmid : LexLt2D ((1 / 2 : ℝ) • (P[k.val]'k.isLt + P[k1.val]'k1.isLt))
                (P[k.val]'k.isLt) := by
              rw [add_comm]; exact (hLexMid hgt).2
            by_cases hk : k = i_max
            · subst hk; exact hmid
            · exact hLexTrans hmid (hMaxStrict k hk)

      let u₀ : ℕ := 2 * i_min.val
      let Δ : ℕ := (i_max.val + N - i_min.val) % N
      have hΔ_bounds : 1 ≤ Δ ∧ Δ < N ∧ (u₀ + 2 * Δ) % (2 * N) = 2 * i_max.val := by
        have hne_val : i_min.val ≠ i_max.val := fun h => hMinNeMax (Fin.ext h)
        by_cases hlt : i_min.val < i_max.val
        · have hΔ_eq : Δ = i_max.val - i_min.val := by
            dsimp [Δ]
            rw [show i_max.val + N - i_min.val = (i_max.val - i_min.val) + N by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          refine ⟨by omega, by omega, ?_⟩
          rw [hΔ_eq, show u₀ + 2 * (i_max.val - i_min.val) = 2 * i_max.val by dsimp [u₀]; omega,
              Nat.mod_eq_of_lt (by omega)]
        · have hgt : i_max.val < i_min.val := by omega
          have hΔ_eq : Δ = i_max.val + N - i_min.val := by
            dsimp [Δ]; exact Nat.mod_eq_of_lt (by omega)
          refine ⟨by omega, by omega, ?_⟩
          rw [hΔ_eq,
              show u₀ + 2 * (i_max.val + N - i_min.val) = 2 * i_max.val + 2 * N by dsimp [u₀]; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      let d_max : ℕ := 2 * Δ
      have hu₀ : u₀ < Q.length := by dsimp [u₀]; omega
      have hd2 : 2 ≤ d_max := by dsimp [d_max]; omega
      have hdM : d_max + 2 ≤ Q.length := by dsimp [d_max]; omega
      let Q_tgt := rotList2D Q u₀
      have hQtgtLen : Q_tgt.length = Q.length := (hRotProps Q u₀ hu₀).1
      have hGet0 : ∀ h0 : 0 < Q_tgt.length, Q_tgt[0]'h0 = P[i_min.val]'i_min.isLt := by
        intro h0
        rw [hRotGet Q u₀ 0 hu₀ h0]
        have hm0 : (u₀ + 0) % Q.length = 2 * i_min.val := by
          rw [add_zero, hQLen, Nat.mod_eq_of_lt (by dsimp [u₀]; omega)]
        rw [hGetIdx Q hm0 _ (by omega), hQEven i_min.val i_min.isLt (by omega)]
      have hGetD : ∀ hd : d_max < Q_tgt.length, Q_tgt[d_max]'hd = P[i_max.val]'i_max.isLt := by
        intro hd
        rw [hRotGet Q u₀ d_max hu₀ hd]
        have hmd : (u₀ + d_max) % Q.length = 2 * i_max.val := by
          dsimp [d_max]; rw [hQLen]; exact hΔ_bounds.2.2
        rw [hGetIdx Q hmd _ (by omega), hQEven i_max.val i_max.isLt (by omega)]
      have hModInj : ∀ a b : ℕ, a < Q.length → b < Q.length →
          (u₀ + a) % Q.length = (u₀ + b) % Q.length → a = b := by
        intro a b ha hb hEq
        by_cases ha1 : u₀ + a < Q.length <;> by_cases hb1 : u₀ + b < Q.length
        · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hEq; omega
        · rw [Nat.mod_eq_of_lt ha1,
              show u₀ + b = (u₀ + b - Q.length) + Q.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hEq; omega
        · rw [Nat.mod_eq_of_lt hb1,
              show u₀ + a = (u₀ + a - Q.length) + Q.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hEq; omega
        · rw [show u₀ + a = (u₀ + a - Q.length) + Q.length by omega,
              show u₀ + b = (u₀ + b - Q.length) + Q.length by omega,
              Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
      refine ⟨u₀, d_max, hu₀, hd2, hdM, ?_, ?_, ?_⟩
      · intro h0 hd
        rw [hGet0 h0, hGetD hd]
        exact hSpanP
      · intro h0 j hj0
        rw [hGet0 h0, hRotGet Q u₀ j.val hu₀ j.isLt]
        refine hQMin ⟨(u₀ + j.val) % Q.length, Nat.mod_lt _ (by omega)⟩ ?_
        intro heq
        have h0eq : (u₀ + 0) % Q.length = 2 * i_min.val := by
          rw [add_zero, hQLen, Nat.mod_eq_of_lt (by dsimp [u₀]; omega)]
        exact hj0 (hModInj j.val 0 (hQtgtLen ▸ j.isLt) (by omega) (heq.trans h0eq.symm))
      · intro hd j hjd
        rw [hGetD hd, hRotGet Q u₀ j.val hu₀ j.isLt]
        refine hQMax ⟨(u₀ + j.val) % Q.length, Nat.mod_lt _ (by omega)⟩ ?_
        intro heq
        have hdeq : (u₀ + d_max) % Q.length = 2 * i_max.val := by
          dsimp [d_max]; rw [hQLen]; exact hΔ_bounds.2.2
        exact hjd (hModInj j.val d_max (hQtgtLen ▸ j.isLt) (by omega) (heq.trans hdeq.symm))

    intro P_2D hSimp hInSq hWit
    have hCCW : ∃ P_ccw : List (ℝ × ℝ),
        IsSimplePoly2D P_ccw ∧
        polyEdgeSet2D P_ccw = polyEdgeSet2D P_2D ∧
        (∀ p ∈ P_ccw, |p.1| < 3 ∧ |p.2| < 3) ∧
        (∃ x₀ ∉ polyEdgeSet2D P_ccw, wRay P_ccw x₀ = 1) := by
      rcases hWit with ⟨x₀, hx₀, hw₀⟩ | ⟨x₀, hx₀, hw₀⟩
      · exact ⟨P_2D, hSimp, rfl, hInSq, ⟨x₀, hx₀, hw₀⟩⟩
      · obtain ⟨hRevS, hRevE, hRevW⟩ := hRevProps P_2D hSimp
        refine ⟨P_2D.reverse, hRevS, hRevE, fun p hp => hInSq p (List.mem_reverse.mp hp),
          ⟨x₀, hRevE.symm ▸ hx₀, ?_⟩⟩
        rw [hRevW x₀, hw₀]
        norm_num
    obtain ⟨P_ccw, hSimpC, hEdgesC, hInSqC, ⟨x₀, hx₀C, hw₀C⟩⟩ := hCCW
    obtain ⟨hSubLen, hSubSimp, hSubEdges, hSubWRay, hSubSq⟩ := hSubdivProps P_ccw hSimpC
    obtain ⟨u₀, d_max, hu₀, hd2, hdM, hSpan, hMin, hMax⟩ := hExtremaRot P_ccw hSimpC
    let Q_sub := midSubdiv P_ccw
    let Q_tgt := rotList2D Q_sub u₀
    obtain ⟨hRotLen, hRotRest⟩ := hRotProps Q_sub u₀ hu₀
    obtain ⟨hRotSimp, hRotEdges, hRotW⟩ := hRotRest hSubSimp
    have hN3_C : 3 ≤ P_ccw.length := hSimpC.1
    refine ⟨Q_tgt, d_max, ?_, hd2, ?_, hRotSimp, ?_, ?_, ?_, hSpan, hMin, hMax⟩
    · rw [hRotLen, hSubLen]; omega
    · rw [hRotLen]; exact hdM
    · rw [hRotEdges, hSubEdges, hEdgesC]
    · intro p hp
      rcases List.mem_append.mp hp with hpD | hpT
      · exact hSubSq hInSqC p (List.mem_of_mem_drop hpD)
      · exact hSubSq hInSqC p (List.mem_of_mem_take hpT)
    · refine ⟨x₀, ?_, ?_⟩
      · rwa [hRotEdges, hSubEdges]
      · rw [hRotW x₀, hSubWRay x₀, hw₀C]

  · 
    intro M d_max hM6 hd2 hdM
    dsimp only
    let A : ℕ := d_max - 1
    let B : ℕ := M - d_max - 1
    have hA1 : 1 ≤ A := by dsimp [A]; omega
    have hB1 : 1 ≤ B := by dsimp [B]; omega
    have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA1
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    have hA_ne : (A : ℝ) ≠ 0 := ne_of_gt hA_pos
    have hB_ne : (B : ℝ) ≠ 0 := ne_of_gt hB_pos
    let yE : ℕ → ℝ := fun k => -(3 / 2 : ℝ) + 3 * (k : ℝ) / (A : ℝ)
    let yW : ℕ → ℝ := fun k => (3 / 2 : ℝ) - 3 * (k : ℝ) / (B : ℝ)
    have hyE_0 : yE 0 = -(3 / 2 : ℝ) := by dsimp [yE]; simp
    have hyE_A : yE A = (3 / 2 : ℝ) := by
      dsimp [yE]; rw [mul_div_assoc, div_self hA_ne]; ring
    have hyW_0 : yW 0 = (3 / 2 : ℝ) := by dsimp [yW]; simp
    have hyW_B : yW B = -(3 / 2 : ℝ) := by
      dsimp [yW]; rw [mul_div_assoc, div_self hB_ne]; ring
    have hyE_strict : ∀ {j k : ℕ}, j < k → yE j < yE k := by
      intro j k hjk
      dsimp [yE]
      have hlt : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
      have hdiv : 3 * (j : ℝ) / (A : ℝ) < 3 * (k : ℝ) / (A : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hA_pos
      linarith
    have hyE_mono : ∀ {j k : ℕ}, j ≤ k → yE j ≤ yE k := by
      intro j k hjk
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hyE_strict hlt)
    have hyW_strict : ∀ {j k : ℕ}, j < k → yW k < yW j := by
      intro j k hjk
      dsimp [yW]
      have hlt : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
      have hdiv : 3 * (j : ℝ) / (B : ℝ) < 3 * (k : ℝ) / (B : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hB_pos
      linarith
    have hyW_mono : ∀ {j k : ℕ}, j ≤ k → yW k ≤ yW j := by
      intro j k hjk
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hyW_strict hlt)

    have hBindMap : ∀ (L : List ℕ) (f : ℝ → ℝ × ℝ),
        List.map f (do let a ← L; pure (a : ℝ)) = L.map (fun a : ℕ => f (a : ℝ)) := by
      intro L f
      induction L with
      | nil => rfl
      | cons x xs ih => exact congrArg (f (x : ℝ) :: ·) ih
    let L_S : List (ℝ × ℝ) := [(-(3 / 2 : ℝ), -(3 / 2 : ℝ))]
    let L_E : List (ℝ × ℝ) := (List.range (d_max - 1)).map (fun j =>
      ((3 / 2 : ℝ), -(3 / 2 : ℝ) + 3 * (j : ℝ) / ((d_max - 1 : ℕ) : ℝ)))
    let L_N : List (ℝ × ℝ) := [((3 / 2 : ℝ), (3 / 2 : ℝ))]
    let L_W : List (ℝ × ℝ) := (List.range (M - d_max - 1)).map (fun j =>
      (-(3 / 2 : ℝ), (3 / 2 : ℝ) - 3 * (j : ℝ) / ((M - d_max - 1 : ℕ) : ℝ)))
    have hLE_eq : L_E = (List.range A).map (fun j : ℕ => ((3 / 2 : ℝ), yE j)) :=
      hBindMap (List.range A) (fun j : ℝ => ((3 / 2 : ℝ), -(3 / 2 : ℝ) + 3 * j / (A : ℝ)))
    have hLW_eq : L_W = (List.range B).map (fun j : ℕ => (-(3 / 2 : ℝ), yW j)) :=
      hBindMap (List.range B) (fun j : ℝ => (-(3 / 2 : ℝ), (3 / 2 : ℝ) - 3 * j / (B : ℝ)))
    have hLE_len : L_E.length = A := by rw [hLE_eq, List.length_map, List.length_range]
    have hLW_len : L_W.length = B := by rw [hLW_eq, List.length_map, List.length_range]

    let Q_mod := relSqModelPoly2D M d_max
    have hQ_def : Q_mod = L_S ++ L_E ++ L_N ++ L_W := rfl
    have hRawLen : (L_S ++ L_E ++ L_N ++ L_W).length = M := by
      simp only [List.length_append, hLE_len, hLW_len, L_S, L_N, List.length_cons, List.length_nil]
      omega
    have hLen : Q_mod.length = M := hQ_def ▸ hRawLen
    have hM0 : 0 < Q_mod.length := by omega

    have hGet0 : ∀ h0 : 0 < Q_mod.length, Q_mod[0]'h0 = (-(3 / 2 : ℝ), -(3 / 2 : ℝ)) := by
      intro h0
      have h0_raw : 0 < (L_S ++ L_E ++ L_N ++ L_W).length := by rw [hRawLen]; omega
      rw [hGetCongr hQ_def h0 h0_raw]
      have h1 : 0 < (L_S ++ L_E ++ L_N).length := by simp [L_S]
      have h2 : 0 < (L_S ++ L_E).length := by simp [L_S]
      have h3 : 0 < L_S.length := by simp [L_S]
      rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_append_left h3]
      rfl
    have hGetEast : ∀ (r : ℕ) (hr : r ≤ A) (h : 1 + r < Q_mod.length),
        Q_mod[1 + r]'h = ((3 / 2 : ℝ), yE r) := by
      intro r hr h
      have h_raw : 1 + r < (L_S ++ L_E ++ L_N ++ L_W).length := by rw [hRawLen]; omega
      rw [hGetCongr hQ_def h h_raw]
      have hLenSE : (L_S ++ L_E).length = 1 + A := by simp [L_S, hLE_len]; omega
      have hLenSEN : (L_S ++ L_E ++ L_N).length = 1 + A + 1 := by simp [L_S, L_N, hLE_len]; omega
      rcases eq_or_lt_of_le hr with rfl | hlt
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hsub : 1 + A - (L_S ++ L_E).length = 0 := by omega
        rw [hGetIdx L_N hsub _ (by simp [L_N]), hyE_A]
        rfl
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_right (by simp [L_S])]
        have hsub : 1 + r - L_S.length = r := by simp [L_S]
        have hrE : r < L_E.length := by omega
        rw [hGetIdx L_E hsub _ hrE]
        have hrE' : r < ((List.range A).map (fun j : ℕ => ((3 / 2 : ℝ), yE j))).length := by
          simpa [hLE_eq] using hrE
        rw [hGetCongr hLE_eq hrE hrE', List.getElem_map, List.getElem_range]
    have hGetD : ∀ hd : d_max < Q_mod.length, Q_mod[d_max]'hd = ((3 / 2 : ℝ), (3 / 2 : ℝ)) := by
      intro hd
      have hd_eq : d_max = 1 + A := by dsimp [A]; omega
      rw [hGetIdx Q_mod hd_eq hd (by omega), hGetEast A le_rfl (by omega), hyE_A]
    have hGetWest : ∀ (s : ℕ) (hs : s < B) (h : d_max + 1 + s < Q_mod.length),
        Q_mod[d_max + 1 + s]'h = (-(3 / 2 : ℝ), yW s) := by
      intro s hs h
      have h_raw : d_max + 1 + s < (L_S ++ L_E ++ L_N ++ L_W).length := by rw [hRawLen]; omega
      rw [hGetCongr hQ_def h h_raw]
      have hLenSEN : (L_S ++ L_E ++ L_N).length = d_max + 1 := by
        simp [L_S, L_N, hLE_len, A]; omega
      rw [List.getElem_append_right (by omega)]
      have hsub : d_max + 1 + s - (L_S ++ L_E ++ L_N).length = s := by omega
      have hsW : s < L_W.length := by omega
      rw [hGetIdx L_W hsub _ hsW]
      have hsW' : s < ((List.range B).map (fun j : ℕ => (-(3 / 2 : ℝ), yW j))).length := by
        simpa [hLW_eq] using hsW
      rw [hGetCongr hLW_eq hsW hsW', List.getElem_map, List.getElem_range]
    have hGetWestNext : ∀ (s : ℕ) (hs : s < B),
        Q_mod[(d_max + 1 + s + 1) % Q_mod.length]'(Nat.mod_lt _ hM0) =
          (-(3 / 2 : ℝ), yW (s + 1)) := by
      intro s hs
      by_cases hs1 : s + 1 < B
      · have hm : (d_max + 1 + s + 1) % Q_mod.length = d_max + 1 + (s + 1) := by
          rw [hLen, show d_max + 1 + s + 1 = d_max + 1 + (s + 1) by omega]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hGetIdx Q_mod hm _ (by omega), hGetWest (s + 1) hs1 (by omega)]
      · have hs_eq : s + 1 = B := by omega
        have hm : (d_max + 1 + s + 1) % Q_mod.length = 0 := by
          rw [hLen, show d_max + 1 + s + 1 = M by omega, Nat.mod_self]
        rw [hGetIdx Q_mod hm _ hM0, hGet0 hM0, hs_eq, hyW_B]

    let edgeMod : ℕ → Set (ℝ × ℝ) := fun i =>
      if hi : i < Q_mod.length then
        segment ℝ (Q_mod[i]'hi) (Q_mod[(i + 1) % Q_mod.length]'(Nat.mod_lt _ hM0))
      else ∅
    have hEdge0 : edgeMod 0 =
        {p : ℝ × ℝ | -(3 / 2 : ℝ) ≤ p.1 ∧ p.1 ≤ 3 / 2 ∧ p.2 = -(3 / 2 : ℝ)} := by
      dsimp [edgeMod]
      rw [dite_cond_eq_true (eq_true hM0)]
      have hm1 : (0 + 1) % Q_mod.length = 1 + 0 := by
        rw [hLen]; exact Nat.mod_eq_of_lt (by omega)
      rw [hGet0 hM0, hGetIdx Q_mod hm1 _ (by omega), hGetEast 0 (by omega) (by omega),
          hyE_0, hSegHoriz (-(3 / 2 : ℝ)) (-(3 / 2 : ℝ)) (3 / 2) (by norm_num)]
    have hEdgeEast : ∀ (r : ℕ), r < A →
        edgeMod (1 + r) = {p : ℝ × ℝ | p.1 = (3 / 2 : ℝ) ∧ yE r ≤ p.2 ∧ p.2 ≤ yE (r + 1)} := by
      intro r hr
      have hi : 1 + r < Q_mod.length := by omega
      dsimp [edgeMod]
      rw [dite_cond_eq_true (eq_true hi)]
      have hm1 : (1 + r + 1) % Q_mod.length = 1 + (r + 1) := by
        rw [hLen, show 1 + r + 1 = 1 + (r + 1) by omega]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hGetEast r (by omega) hi, hGetIdx Q_mod hm1 _ (by omega),
          hGetEast (r + 1) (by omega) (by omega),
          hSegVert (3 / 2) (yE r) (yE (r + 1)) (hyE_mono (by omega))]
    have hEdgeNorth : edgeMod d_max =
        {p : ℝ × ℝ | -(3 / 2 : ℝ) ≤ p.1 ∧ p.1 ≤ 3 / 2 ∧ p.2 = (3 / 2 : ℝ)} := by
      have hd : d_max < Q_mod.length := by omega
      dsimp [edgeMod]
      rw [dite_cond_eq_true (eq_true hd)]
      have hm1 : (d_max + 1) % Q_mod.length = d_max + 1 + 0 := by
        rw [hLen]; exact Nat.mod_eq_of_lt (by omega)
      rw [hGetD hd, hGetIdx Q_mod hm1 _ (by omega), hGetWest 0 hB1 (by omega),
          hyW_0, segment_symm, hSegHoriz (3 / 2) (-(3 / 2 : ℝ)) (3 / 2) (by norm_num)]
    have hEdgeWest : ∀ (s : ℕ), s < B →
        edgeMod (d_max + 1 + s) =
          {p : ℝ × ℝ | p.1 = -(3 / 2 : ℝ) ∧ yW (s + 1) ≤ p.2 ∧ p.2 ≤ yW s} := by
      intro s hs
      have hi : d_max + 1 + s < Q_mod.length := by omega
      dsimp [edgeMod]
      rw [dite_cond_eq_true (eq_true hi), hGetWest s hs hi, hGetWestNext s hs, segment_symm,
          hSegVert (-(3 / 2 : ℝ)) (yW (s + 1)) (yW s) (hyW_mono (by omega))]

    have hBdryEq : polyEdgeSet2D Q_mod =
        {p : ℝ × ℝ | p ∈ closedSquare2 (3 / 2) ∧ (|p.1| = 3 / 2 ∨ |p.2| = 3 / 2)} := by
      ext p
      simp only [polyEdgeSet2D, Set.mem_iUnion, closedSquare2]
      change (∃ i : Fin Q_mod.length,
          p ∈ segment ℝ (Q_mod[i.val]'i.isLt)
            (Q_mod[(i.val + 1) % Q_mod.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) ↔
        (|p.1| ≤ 3 / 2 ∧ |p.2| ≤ 3 / 2) ∧ (|p.1| = 3 / 2 ∨ |p.2| = 3 / 2)
      constructor
      · rintro ⟨i, hp⟩
        have hMem : p ∈ edgeMod i.val := by
          dsimp [edgeMod]; rw [dite_cond_eq_true (eq_true i.isLt)]; exact hp
        have hiM : i.val < M := hLen ▸ i.isLt
        by_cases hi0 : i.val = 0
        · rw [hi0, hEdge0] at hMem
          rcases hMem with ⟨hx1, hx2, hy⟩
          exact ⟨⟨abs_le.mpr ⟨hx1, hx2⟩, by rw [hy]; norm_num⟩, Or.inr (by rw [hy]; norm_num)⟩
        · by_cases hid : i.val < d_max
          · let r := i.val - 1
            have hr : r < A := by dsimp [r, A]; omega
            have hi_eq : i.val = 1 + r := by dsimp [r]; omega
            rw [hi_eq, hEdgeEast r hr] at hMem
            rcases hMem with ⟨hx, hy1, hy2⟩
            have hlo : -(3 / 2 : ℝ) ≤ yE r := hyE_0 ▸ hyE_mono (Nat.zero_le r)
            have hhi : yE (r + 1) ≤ (3 / 2 : ℝ) := hyE_A ▸ hyE_mono (by omega)
            exact ⟨⟨by rw [hx]; norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
                   Or.inl (by rw [hx]; norm_num)⟩
          · by_cases hi_eq_d : i.val = d_max
            · rw [hi_eq_d, hEdgeNorth] at hMem
              rcases hMem with ⟨hx1, hx2, hy⟩
              exact ⟨⟨abs_le.mpr ⟨hx1, hx2⟩, by rw [hy]; norm_num⟩, Or.inr (by rw [hy]; norm_num)⟩
            · let s := i.val - (d_max + 1)
              have hs : s < B := by dsimp [s, B]; omega
              have hi_eq : i.val = d_max + 1 + s := by dsimp [s]; omega
              rw [hi_eq, hEdgeWest s hs] at hMem
              rcases hMem with ⟨hx, hy1, hy2⟩
              have hlo : -(3 / 2 : ℝ) ≤ yW (s + 1) := hyW_B ▸ hyW_mono (by omega)
              have hhi : yW s ≤ (3 / 2 : ℝ) := hyW_0 ▸ hyW_mono (Nat.zero_le s)
              exact ⟨⟨by rw [hx]; norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
                     Or.inl (by rw [hx]; norm_num)⟩
      · rintro ⟨⟨hx_abs, hy_abs⟩, hbdry⟩
        rcases abs_le.mp hx_abs with ⟨hx1, hx2⟩
        rcases abs_le.mp hy_abs with ⟨hy1, hy2⟩
        by_cases hy_bot : p.2 = -(3 / 2 : ℝ)
        · refine ⟨⟨0, hM0⟩, ?_⟩
          have h : p ∈ edgeMod 0 := by rw [hEdge0]; exact ⟨hx1, hx2, hy_bot⟩
          dsimp [edgeMod] at h; rwa [dite_cond_eq_true (eq_true hM0)] at h
        · by_cases hy_top : p.2 = (3 / 2 : ℝ)
          · have hd : d_max < Q_mod.length := by omega
            refine ⟨⟨d_max, hd⟩, ?_⟩
            have h : p ∈ edgeMod d_max := by rw [hEdgeNorth]; exact ⟨hx1, hx2, hy_top⟩
            dsimp [edgeMod] at h; rwa [dite_cond_eq_true (eq_true hd)] at h
          · have hy_lt1 : -(3 / 2 : ℝ) < p.2 := lt_of_le_of_ne hy1 (Ne.symm hy_bot)
            have hy_lt2 : p.2 < (3 / 2 : ℝ) := lt_of_le_of_ne hy2 hy_top
            have hx_eq : |p.1| = 3 / 2 := by
              rcases hbdry with h1 | h2
              · exact h1
              · exfalso
                rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 2)).mp h2 with h | h <;> linarith
            rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 2)).mp hx_eq with hx_pos | hx_neg
            · let u : ℝ := (A : ℝ) * (p.2 + 3 / 2) / 3
              have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (le_of_lt hA_pos) (by linarith)) (by norm_num)
              have huA : u < (A : ℝ) := by
                dsimp [u]
                have : (A : ℝ) * (p.2 + 3 / 2) < (A : ℝ) * 3 :=
                  mul_lt_mul_of_pos_left (by linarith) hA_pos
                linarith
              let r : ℕ := (Int.floor u).toNat
              have hfl0 : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu0
              have hr_int : (r : ℤ) = Int.floor u := Int.toNat_of_nonneg hfl0
              have hr_real : (r : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast hr_int
              have hr_lt_real : (r : ℝ) < (A : ℝ) := lt_of_le_of_lt (hr_real ▸ Int.floor_le u) huA
              have hrA : r < A := Nat.cast_lt.mp hr_lt_real
              have hy_lo : yE r ≤ p.2 := by
                have hle : (r : ℝ) ≤ (A : ℝ) * (p.2 + 3 / 2) / 3 := hr_real ▸ Int.floor_le u
                have hdiv : 3 * (r : ℝ) / (A : ℝ) ≤ p.2 + 3 / 2 :=
                  (div_le_iff₀ hA_pos).mpr (by linarith)
                dsimp [yE]; linarith
              have hy_hi : p.2 ≤ yE (r + 1) := by
                have hlt : (A : ℝ) * (p.2 + 3 / 2) / 3 < ((r + 1 : ℕ) : ℝ) := by
                  push_cast; rw [hr_real]; exact Int.lt_floor_add_one u
                have hdiv : p.2 + 3 / 2 < 3 * ((r + 1 : ℕ) : ℝ) / (A : ℝ) :=
                  (lt_div_iff₀ hA_pos).mpr (by linarith)
                dsimp [yE]; linarith
              have hi : 1 + r < Q_mod.length := by omega
              refine ⟨⟨1 + r, hi⟩, ?_⟩
              have h : p ∈ edgeMod (1 + r) := by
                rw [hEdgeEast r hrA]; exact ⟨hx_pos, hy_lo, hy_hi⟩
              dsimp [edgeMod] at h; rwa [dite_cond_eq_true (eq_true hi)] at h
            · let v : ℝ := (B : ℝ) * (3 / 2 - p.2) / 3
              have hv0 : 0 ≤ v := div_nonneg (mul_nonneg (le_of_lt hB_pos) (by linarith)) (by norm_num)
              have hvB : v < (B : ℝ) := by
                dsimp [v]
                have : (B : ℝ) * (3 / 2 - p.2) < (B : ℝ) * 3 :=
                  mul_lt_mul_of_pos_left (by linarith) hB_pos
                linarith
              let s : ℕ := (Int.floor v).toNat
              have hfl0 : 0 ≤ Int.floor v := Int.floor_nonneg.mpr hv0
              have hs_int : (s : ℤ) = Int.floor v := Int.toNat_of_nonneg hfl0
              have hs_real : (s : ℝ) = (Int.floor v : ℝ) := by exact_mod_cast hs_int
              have hs_lt_real : (s : ℝ) < (B : ℝ) := lt_of_le_of_lt (hs_real ▸ Int.floor_le v) hvB
              have hsB : s < B := Nat.cast_lt.mp hs_lt_real
              have hy_hi : p.2 ≤ yW s := by
                have hle : (s : ℝ) ≤ (B : ℝ) * (3 / 2 - p.2) / 3 := hs_real ▸ Int.floor_le v
                have hdiv : 3 * (s : ℝ) / (B : ℝ) ≤ 3 / 2 - p.2 :=
                  (div_le_iff₀ hB_pos).mpr (by linarith)
                dsimp [yW]; linarith
              have hy_lo : yW (s + 1) ≤ p.2 := by
                have hlt : (B : ℝ) * (3 / 2 - p.2) / 3 < ((s + 1 : ℕ) : ℝ) := by
                  push_cast; rw [hs_real]; exact Int.lt_floor_add_one v
                have hdiv : 3 / 2 - p.2 < 3 * ((s + 1 : ℕ) : ℝ) / (B : ℝ) :=
                  (lt_div_iff₀ hB_pos).mpr (by linarith)
                dsimp [yW]; linarith
              have hi : d_max + 1 + s < Q_mod.length := by omega
              refine ⟨⟨d_max + 1 + s, hi⟩, ?_⟩
              have h : p ∈ edgeMod (d_max + 1 + s) := by
                rw [hEdgeWest s hsB]; exact ⟨hx_neg, hy_lo, hy_hi⟩
              dsimp [edgeMod] at h; rwa [dite_cond_eq_true (eq_true hi)] at h

    have hNonAdjLt : ∀ (i j : ℕ), i < j → j < M →
        (i + 1) % M ≠ j → (j + 1) % M ≠ i → Disjoint (edgeMod i) (edgeMod j) := by
      intro i j hij hjM h12 h21
      have hij2 : i + 2 ≤ j := by
        have hm : (i + 1) % M = i + 1 := Nat.mod_eq_of_lt (by omega)
        omega
      rw [Set.disjoint_left]
      intro p hpi hpj
      by_cases hi0 : i = 0
      · subst hi0
        rw [hEdge0] at hpi
        have hj_not_last : j < M - 1 := by
          by_contra hge
          have hj_eq : j + 1 = M := by omega
          apply h21
          rw [hj_eq, Nat.mod_self]
        by_cases hjd : j < d_max
        · let r := j - 1
          have hr1 : 1 ≤ r := by dsimp [r]; omega
          have hrA : r < A := by dsimp [r, A]; omega
          rw [show j = 1 + r by dsimp [r]; omega, hEdgeEast r hrA] at hpj
          have hy01 : -(3 / 2 : ℝ) < yE r := by
            rw [← hyE_0]; exact hyE_strict hr1
          linarith [hpi.2.2, hpj.2.1]
        · by_cases hjeqd : j = d_max
          · rw [hjeqd, hEdgeNorth] at hpj
            linarith [hpi.2.2, hpj.2.2]
          · let s := j - (d_max + 1)
            have hs1 : s + 1 < B := by dsimp [s, B]; omega
            rw [show j = d_max + 1 + s by dsimp [s]; omega, hEdgeWest s (by omega)] at hpj
            have hyB : -(3 / 2 : ℝ) < yW (s + 1) := by
              rw [← hyW_B]; exact hyW_strict hs1
            linarith [hpi.2.2, hpj.2.1]
      · by_cases hid : i < d_max
        · let r₁ := i - 1
          have hr₁ : r₁ < A := by dsimp [r₁, A]; omega
          rw [show i = 1 + r₁ by dsimp [r₁]; omega, hEdgeEast r₁ hr₁] at hpi
          by_cases hjd : j < d_max
          · let r₂ := j - 1
            have hr₂ : r₂ < A := by dsimp [r₂, A]; omega
            have hr12 : r₁ + 1 < r₂ := by dsimp [r₁, r₂]; omega
            rw [show j = 1 + r₂ by dsimp [r₂]; omega, hEdgeEast r₂ hr₂] at hpj
            linarith [hpi.2.2, hpj.2.1, hyE_strict hr12]
          · by_cases hjeqd : j = d_max
            · have hr1A : r₁ + 1 < A := by dsimp [r₁, A]; omega
              rw [hjeqd, hEdgeNorth] at hpj
              have hltA : yE (r₁ + 1) < (3 / 2 : ℝ) := hyE_A ▸ hyE_strict hr1A
              linarith [hpi.2.2, hpj.2.2]
            · let s := j - (d_max + 1)
              have hs : s < B := by dsimp [s, B]; omega
              rw [show j = d_max + 1 + s by dsimp [s]; omega, hEdgeWest s hs] at hpj
              linarith [hpi.1, hpj.1]
        · by_cases hieqd : i = d_max
          · rw [hieqd, hEdgeNorth] at hpi
            let s := j - (d_max + 1)
            have hs1 : 1 ≤ s := by dsimp [s]; omega
            have hsB : s < B := by dsimp [s, B]; omega
            rw [show j = d_max + 1 + s by dsimp [s]; omega, hEdgeWest s hsB] at hpj
            have hlt0 : yW s < (3 / 2 : ℝ) := hyW_0 ▸ hyW_strict hs1
            linarith [hpi.2.2, hpj.2.2]
          · let s₁ := i - (d_max + 1)
            let s₂ := j - (d_max + 1)
            have hs₁ : s₁ < B := by dsimp [s₁, B]; omega
            have hs₂ : s₂ < B := by dsimp [s₂, B]; omega
            have hs12 : s₁ + 1 < s₂ := by dsimp [s₁, s₂]; omega
            rw [show i = d_max + 1 + s₁ by dsimp [s₁]; omega, hEdgeWest s₁ hs₁] at hpi
            rw [show j = d_max + 1 + s₂ by dsimp [s₂]; omega, hEdgeWest s₂ hs₂] at hpj
            linarith [hpi.2.1, hpj.2.2, hyW_strict hs12]

    have hSimpMod : IsSimplePoly2D Q_mod := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i
        have hiM : i.val < M := hLen ▸ i.isLt
        by_cases hi0 : i.val = 0
        · have hm1 : (i.val + 1) % Q_mod.length = 1 + 0 := by
            calc (i.val + 1) % Q_mod.length = 1 % M := by
                  rw [hi0]; exact congrArg (1 % ·) hLen
              _ = 1 + 0 := Nat.mod_eq_of_lt (by omega)
          rw [hGetIdx Q_mod hi0 _ hM0, hGet0 hM0,
              hGetIdx Q_mod hm1 _ (by omega), hGetEast 0 (by omega) (by omega)]
          intro h; have := congrArg Prod.fst h; norm_num at this
        · by_cases hid : i.val < d_max
          · let r := i.val - 1
            have hr : r < A := by dsimp [r, A]; omega
            have hi_eq : i.val = 1 + r := by dsimp [r]; omega
            have hm1 : (i.val + 1) % Q_mod.length = 1 + (r + 1) := by
              calc (i.val + 1) % Q_mod.length = (1 + (r + 1)) % M := by
                    rw [hi_eq, show 1 + r + 1 = 1 + (r + 1) by omega]
                    exact congrArg ((1 + (r + 1)) % ·) hLen
                _ = 1 + (r + 1) := Nat.mod_eq_of_lt (by omega)
            rw [hGetIdx Q_mod hi_eq _ (by omega), hGetEast r (by omega) (by omega),
                hGetIdx Q_mod hm1 _ (by omega), hGetEast (r + 1) (by omega) (by omega)]
            intro h
            linarith [congrArg Prod.snd h, hyE_strict (Nat.lt_succ_self r)]
          · by_cases hieqd : i.val = d_max
            · have hm1 : (i.val + 1) % Q_mod.length = d_max + 1 + 0 := by
                calc (i.val + 1) % Q_mod.length = (d_max + 1) % M := by
                      rw [hieqd]; exact congrArg ((d_max + 1) % ·) hLen
                  _ = d_max + 1 + 0 := Nat.mod_eq_of_lt (by omega)
              rw [hGetIdx Q_mod hieqd _ (by omega), hGetD (by omega),
                  hGetIdx Q_mod hm1 _ (by omega), hGetWest 0 hB1 (by omega)]
              intro h; have := congrArg Prod.fst h; norm_num at this
            · let s := i.val - (d_max + 1)
              have hs : s < B := by dsimp [s, B]; omega
              have hi_eq : i.val = d_max + 1 + s := by dsimp [s]; omega
              have hm1 : (i.val + 1) % Q_mod.length = (d_max + 1 + s + 1) % Q_mod.length := by
                rw [hi_eq]
              rw [hGetIdx Q_mod hi_eq _ (by omega), hGetWest s hs (by omega),
                  hGetIdx Q_mod hm1 _ (Nat.mod_lt _ hM0), hGetWestNext s hs]
              intro h
              linarith [congrArg Prod.snd h, hyW_strict (Nat.lt_succ_self s)]
      · intro i p ⟨hp1, hp2⟩
        let i1 := (i.val + 1) % Q_mod.length
        have hi1 : i1 < Q_mod.length := Nat.mod_lt _ hM0
        have hi2_eq : (i.val + 2) % Q_mod.length = (i1 + 1) % Q_mod.length := by
          dsimp [i1]; rw [Nat.mod_add_mod]
        have hp_e1 : p ∈ edgeMod i.val := by
          dsimp [edgeMod]; rw [dite_cond_eq_true (eq_true i.isLt)]; exact hp1
        have hp_e2 : p ∈ edgeMod i1 := by
          dsimp [edgeMod]; rw [dite_cond_eq_true (eq_true hi1)]
          have hEqSeg : segment ℝ (Q_mod[i1]'hi1)
              (Q_mod[(i.val + 2) % Q_mod.length]'(Nat.mod_lt _ hM0)) =
              segment ℝ (Q_mod[i1]'hi1)
                (Q_mod[(i1 + 1) % Q_mod.length]'(Nat.mod_lt _ hM0)) := by
            congr 1; exact hGetIdx Q_mod hi2_eq _ _
          exact hEqSeg ▸ hp2
        rw [Set.mem_singleton_iff]
        have hiM : i.val < M := hLen ▸ i.isLt
        by_cases hi0 : i.val = 0
        · have hi1_eq : i1 = 1 + 0 := by
            dsimp [i1]
            calc (i.val + 1) % Q_mod.length = 1 % M := by
                  rw [hi0]; exact congrArg (1 % ·) hLen
              _ = 1 + 0 := Nat.mod_eq_of_lt (by omega)
          rw [hi0, hEdge0] at hp_e1
          rw [hi1_eq, hEdgeEast 0 hA1] at hp_e2
          rw [hGetIdx Q_mod hi1_eq _ (by omega), hGetEast 0 (by omega) (by omega), hyE_0]
          exact Prod.ext hp_e2.1 hp_e1.2.2
        · by_cases hid : i.val < d_max
          · let r := i.val - 1
            have hr : r < A := by dsimp [r, A]; omega
            have hi_eq : i.val = 1 + r := by dsimp [r]; omega
            rw [hi_eq, hEdgeEast r hr] at hp_e1
            by_cases hr1 : r + 1 < A
            · have hi1_eq : i1 = 1 + (r + 1) := by
                dsimp [i1]
                calc (i.val + 1) % Q_mod.length = (1 + (r + 1)) % M := by
                      rw [hi_eq, show 1 + r + 1 = 1 + (r + 1) by omega]
                      exact congrArg ((1 + (r + 1)) % ·) hLen
                  _ = 1 + (r + 1) := Nat.mod_eq_of_lt (by omega)
              rw [hi1_eq, hEdgeEast (r + 1) hr1] at hp_e2
              rw [hGetIdx Q_mod hi1_eq _ (by omega), hGetEast (r + 1) (by omega) (by omega)]
              exact Prod.ext hp_e1.1 (le_antisymm hp_e1.2.2 hp_e2.2.1)
            · have hi1_eq : i1 = d_max := by
                dsimp [i1]
                calc (i.val + 1) % Q_mod.length = d_max % M := by
                      rw [hi_eq, show 1 + r + 1 = d_max by omega]
                      exact congrArg (d_max % ·) hLen
                  _ = d_max := Nat.mod_eq_of_lt (by omega)
              rw [hi1_eq, hEdgeNorth] at hp_e2
              rw [hGetIdx Q_mod hi1_eq _ (by omega), hGetD (by omega)]
              exact Prod.ext hp_e1.1 hp_e2.2.2
          · by_cases hieqd : i.val = d_max
            · have hi1_eq : i1 = d_max + 1 + 0 := by
                dsimp [i1]
                calc (i.val + 1) % Q_mod.length = (d_max + 1) % M := by
                      rw [hieqd]; exact congrArg ((d_max + 1) % ·) hLen
                  _ = d_max + 1 + 0 := Nat.mod_eq_of_lt (by omega)
              rw [hieqd, hEdgeNorth] at hp_e1
              rw [hi1_eq, hEdgeWest 0 hB1] at hp_e2
              rw [hGetIdx Q_mod hi1_eq _ (by omega), hGetWest 0 hB1 (by omega), hyW_0]
              exact Prod.ext hp_e2.1 hp_e1.2.2
            · let s := i.val - (d_max + 1)
              have hs : s < B := by dsimp [s, B]; omega
              have hi_eq : i.val = d_max + 1 + s := by dsimp [s]; omega
              rw [hi_eq, hEdgeWest s hs] at hp_e1
              by_cases hs1 : s + 1 < B
              · have hi1_eq : i1 = d_max + 1 + (s + 1) := by
                  dsimp [i1]
                  calc (i.val + 1) % Q_mod.length = (d_max + 1 + (s + 1)) % M := by
                        rw [hi_eq, show d_max + 1 + s + 1 = d_max + 1 + (s + 1) by omega]
                        exact congrArg ((d_max + 1 + (s + 1)) % ·) hLen
                    _ = d_max + 1 + (s + 1) := Nat.mod_eq_of_lt (by omega)
                rw [hi1_eq, hEdgeWest (s + 1) hs1] at hp_e2
                rw [hGetIdx Q_mod hi1_eq _ (by omega), hGetWest (s + 1) hs1 (by omega)]
                exact Prod.ext hp_e1.1 (le_antisymm hp_e2.2.2 hp_e1.2.1)
              · have hi1_eq : i1 = 0 := by
                  dsimp [i1]
                  calc (i.val + 1) % Q_mod.length = M % M := by
                        rw [hi_eq, show d_max + 1 + s + 1 = M by omega]
                        exact congrArg (M % ·) hLen
                    _ = 0 := Nat.mod_self M
                rw [hi1_eq, hEdge0] at hp_e2
                rw [hGetIdx Q_mod hi1_eq _ hM0, hGet0 hM0]
                exact Prod.ext hp_e1.1 hp_e2.2.2
      · intro i j hne h12 h21
        have hEi : segment ℝ (Q_mod[i.val]'i.isLt)
            (Q_mod[(i.val + 1) % Q_mod.length]'(Nat.mod_lt _ (by omega))) = edgeMod i.val := by
          dsimp [edgeMod]; rw [dite_cond_eq_true (eq_true i.isLt)]
        have hEj : segment ℝ (Q_mod[j.val]'j.isLt)
            (Q_mod[(j.val + 1) % Q_mod.length]'(Nat.mod_lt _ (by omega))) = edgeMod j.val := by
          dsimp [edgeMod]; rw [dite_cond_eq_true (eq_true j.isLt)]
        rw [hEi, hEj]
        have h12' : (i.val + 1) % M ≠ j.val := by rwa [← hLen]
        have h21' : (j.val + 1) % M ≠ i.val := by rwa [← hLen]
        rcases lt_trichotomy i.val j.val with hij | heq | hji
        · exact hNonAdjLt i.val j.val hij (hLen ▸ j.isLt) h12' h21'
        · exact absurd heq hne
        · exact (hNonAdjLt j.val i.val hji (hLen ▸ i.isLt) h21' h12').symm

    have hInSqMod : ∀ p ∈ Q_mod, |p.1| < 3 ∧ |p.2| < 3 := by
      intro p hp
      rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
      have hp_edge : Q_mod[i]'hi ∈ polyEdgeSet2D Q_mod := by
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        exact ⟨⟨i, hi⟩, left_mem_segment ℝ _ _⟩
      rw [hBdryEq] at hp_edge
      exact ⟨lt_of_le_of_lt hp_edge.1.1 (by norm_num), lt_of_le_of_lt hp_edge.1.2 (by norm_num)⟩

    have hOriginNotEdge : ((0 : ℝ), (0 : ℝ)) ∉ polyEdgeSet2D Q_mod := by
      rw [hBdryEq]
      rintro ⟨_, h1 | h2⟩
      · norm_num at h1
      · norm_num at h2

    have hWRayOrigin : wRay Q_mod (0, 0) = 1 := by
      unfold wRay
      rw [← Fin.sum_univ_def]
      let f : ℕ → ℤ := fun i =>
        if hi : i < Q_mod.length then
          edgeCrossInt (Q_mod[i]'hi)
            (Q_mod[(i + 1) % Q_mod.length]'(Nat.mod_lt _ hM0)) (0, 0)
        else 0
      have hSumEq : (∑ i : Fin Q_mod.length,
          edgeCrossInt (Q_mod[i.val]'i.isLt)
            (Q_mod[(i.val + 1) % Q_mod.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (0, 0)) =
          ∑ i ∈ Finset.range M, f i := by
        have h1 : (∑ i : Fin Q_mod.length,
            edgeCrossInt (Q_mod[i.val]'i.isLt)
              (Q_mod[(i.val + 1) % Q_mod.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (0, 0)) =
            ∑ i : Fin Q_mod.length, f i.val := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [f]; rw [dite_cond_eq_true (eq_true i.isLt)]
        rw [h1, Fin.sum_univ_eq_sum_range, hLen]
      rw [hSumEq]
      have hM_split : M = (1 + A) + (1 + B) := by omega
      rw [hM_split, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
          Finset.sum_range_one, Finset.sum_range_one]
      have hf0 : f 0 = 0 := by
        dsimp [f]; rw [dite_cond_eq_true (eq_true hM0)]
        have hm1 : (0 + 1) % Q_mod.length = 1 + 0 := by
          rw [hLen]; exact Nat.mod_eq_of_lt (by omega)
        rw [hGet0 hM0, hGetIdx Q_mod hm1 _ (by omega), hGetEast 0 (by omega) (by omega), hyE_0]
        norm_num [edgeCrossInt]
      have hfd : f (1 + A + 0) = 0 := by
        have hd_eq : 1 + A + 0 = d_max := by omega
        have hd_lt : d_max < Q_mod.length := by omega
        rw [hd_eq]; dsimp [f]; rw [dite_cond_eq_true (eq_true hd_lt)]
        have hm1 : (d_max + 1) % Q_mod.length = d_max + 1 + 0 := by
          rw [hLen]; exact Nat.mod_eq_of_lt (by omega)
        rw [hGetD hd_lt, hGetIdx Q_mod hm1 _ (by omega), hGetWest 0 hB1 (by omega), hyW_0]
        norm_num [edgeCrossInt]
      have hWest0 : ∑ s ∈ Finset.range B, f (1 + A + (1 + s)) = 0 := by
        refine Finset.sum_eq_zero fun s hs_mem => ?_
        have hs : s < B := Finset.mem_range.mp hs_mem
        have hi_eq : 1 + A + (1 + s) = d_max + 1 + s := by omega
        have hi_lt : d_max + 1 + s < Q_mod.length := by omega
        rw [hi_eq]; dsimp [f]; rw [dite_cond_eq_true (eq_true hi_lt)]
        rw [hGetWest s hs hi_lt, hGetWestNext s hs]
        have hlt : yW (s + 1) < yW s := hyW_strict (Nat.lt_succ_self s)
        have hpos : 0 < ((0 : ℝ) - -(3 / 2 : ℝ)) * (yW s - yW (s + 1)) := by nlinarith
        have hnot_up : ¬ (yW s ≤ 0 ∧ 0 < yW (s + 1)) := fun hc => by linarith [hc.1, hc.2]
        have hnot_cross : ¬ (((0 : ℝ) - -(3 / 2 : ℝ)) * (yW s - yW (s + 1)) <
            (-(3 / 2 : ℝ) - -(3 / 2 : ℝ)) * (0 - yW (s + 1))) := by linarith
        dsimp only [edgeCrossInt]
        by_cases hdn : yW (s + 1) ≤ 0 ∧ 0 < yW s
        · rw [if_neg hnot_up, if_pos hdn, if_neg hnot_cross]
        · rw [if_neg hnot_up, if_neg hdn]
      let g : ℕ → ℤ := fun k => if yE k ≤ 0 then 1 else 0
      have hEastTel : ∑ r ∈ Finset.range A, f (1 + r) = 1 := by
        have hTerm : ∀ r ∈ Finset.range A, f (1 + r) = g r - g (r + 1) := by
          intro r hr_mem
          have hr : r < A := Finset.mem_range.mp hr_mem
          have hi_lt : 1 + r < Q_mod.length := by omega
          dsimp [f]; rw [dite_cond_eq_true (eq_true hi_lt)]
          have hm1 : (1 + r + 1) % Q_mod.length = 1 + (r + 1) := by
            rw [hLen, show 1 + r + 1 = 1 + (r + 1) by omega]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hGetEast r (by omega) hi_lt, hGetIdx Q_mod hm1 _ (by omega),
              hGetEast (r + 1) (by omega) (by omega)]
          have hlt : yE r < yE (r + 1) := hyE_strict (Nat.lt_succ_self r)
          have hcross : ((0 : ℝ) - (3 / 2 : ℝ)) * (yE (r + 1) - yE r) <
              ((3 / 2 : ℝ) - (3 / 2 : ℝ)) * (0 - yE r) := by nlinarith
          dsimp only [edgeCrossInt, g]
          by_cases h1 : yE r ≤ 0
          · by_cases h2 : 0 < yE (r + 1)
            · have h2' : ¬ (yE (r + 1) ≤ 0) := not_le.mpr h2
              rw [if_pos ⟨h1, h2⟩, if_pos hcross, if_pos h1, if_neg h2']
              norm_num
            · have h2' : yE (r + 1) ≤ 0 := not_lt.mp h2
              have hnot_up : ¬ (yE r ≤ 0 ∧ 0 < yE (r + 1)) := fun hc => h2 hc.2
              have hnot_dn : ¬ (yE (r + 1) ≤ 0 ∧ 0 < yE r) := fun hc => by linarith [hc.2]
              rw [if_neg hnot_up, if_neg hnot_dn, if_pos h1, if_pos h2']
              norm_num
          · have h1' : 0 < yE r := not_le.mp h1
            have h2' : ¬ (yE (r + 1) ≤ 0) := by linarith
            have hnot_up : ¬ (yE r ≤ 0 ∧ 0 < yE (r + 1)) := fun hc => h1 hc.1
            have hnot_dn : ¬ (yE (r + 1) ≤ 0 ∧ 0 < yE r) := fun hc => h2' hc.1
            rw [if_neg hnot_up, if_neg hnot_dn, if_neg h1, if_neg h2']
            norm_num
        rw [Finset.sum_congr rfl hTerm, Finset.sum_range_sub' g A]
        dsimp [g]
        rw [hyE_0, hyE_A]
        norm_num
      rw [hf0, hfd, hWest0, hEastTel]
      norm_num

    have hSpanMod : ∀ (h0 : 0 < Q_mod.length) (hd : d_max < Q_mod.length),
        (Q_mod[0]'h0).1 < (Q_mod[d_max]'hd).1 := by
      intro h0 hd
      rw [hGet0 h0, hGetD hd]
      norm_num
    have hMinMod : ∀ (h0 : 0 < Q_mod.length) (j : Fin Q_mod.length), j.val ≠ 0 →
        LexLt2D (Q_mod[0]'h0) (Q_mod[j.val]'j.isLt) := by
      intro h0 j hj0
      rw [hGet0 h0]
      have hjM : j.val < M := hLen ▸ j.isLt
      by_cases hjd : j.val ≤ d_max
      · let r := j.val - 1
        have hr : r ≤ A := by dsimp [r, A]; omega
        have hj_eq : j.val = 1 + r := by dsimp [r]; omega
        rw [hGetIdx Q_mod hj_eq _ (by omega), hGetEast r hr (by omega)]
        exact Or.inl (by norm_num)
      · let s := j.val - (d_max + 1)
        have hs : s < B := by dsimp [s, B]; omega
        have hj_eq : j.val = d_max + 1 + s := by dsimp [s]; omega
        rw [hGetIdx Q_mod hj_eq _ (by omega), hGetWest s hs (by omega)]
        refine Or.inr ⟨rfl, ?_⟩
        dsimp
        rw [← hyW_B]
        exact hyW_strict hs
    have hMaxMod : ∀ (hd : d_max < Q_mod.length) (j : Fin Q_mod.length), j.val ≠ d_max →
        LexLt2D (Q_mod[j.val]'j.isLt) (Q_mod[d_max]'hd) := by
      intro hd j hjd
      rw [hGetD hd]
      have hjM : j.val < M := hLen ▸ j.isLt
      by_cases hj0 : j.val = 0
      · rw [hGetIdx Q_mod hj0 _ hM0, hGet0 hM0]
        exact Or.inl (by norm_num)
      · by_cases hlt_d : j.val < d_max
        · let r := j.val - 1
          have hr : r < A := by dsimp [r, A]; omega
          have hj_eq : j.val = 1 + r := by dsimp [r]; omega
          rw [hGetIdx Q_mod hj_eq _ (by omega), hGetEast r (by omega) (by omega)]
          refine Or.inr ⟨rfl, ?_⟩
          dsimp
          rw [← hyE_A]
          exact hyE_strict hr
        · let s := j.val - (d_max + 1)
          have hs : s < B := by dsimp [s, B]; omega
          have hj_eq : j.val = d_max + 1 + s := by dsimp [s]; omega
          rw [hGetIdx Q_mod hj_eq _ (by omega), hGetWest s hs (by omega)]
          exact Or.inl (by norm_num)

    have hHullMod : ∀ tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        PolyTriangulationData Q_mod 1 tris →
        (⋃ t ∈ tris, triHull2D t) = closedSquare2 (3 / 2) := by
      intro tris hTri
      have hVtxInSq : ∀ v ∈ Q_mod, v ∈ closedSquare2 (3 / 2) := by
        intro v hv
        rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
        have hv_edge : Q_mod[i]'hi ∈ polyEdgeSet2D Q_mod := by
          simp only [polyEdgeSet2D, Set.mem_iUnion]
          exact ⟨⟨i, hi⟩, left_mem_segment ℝ _ _⟩
        rw [hBdryEq] at hv_edge
        exact hv_edge.1
      have hConvClosed : Convex ℝ (closedSquare2 (3 / 2)) := by
        intro p hp q hq a b ha hb hab
        refine ⟨?_, ?_⟩
        · change |a * p.1 + b * q.1| ≤ 3 / 2
          calc |a * p.1 + b * q.1|
              ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
            _ = a * |p.1| + b * |q.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
            _ ≤ a * (3 / 2) + b * (3 / 2) :=
                add_le_add (mul_le_mul_of_nonneg_left hp.1 ha) (mul_le_mul_of_nonneg_left hq.1 hb)
            _ = 3 / 2 := by nlinarith
        · change |a * p.2 + b * q.2| ≤ 3 / 2
          calc |a * p.2 + b * q.2|
              ≤ |a * p.2| + |b * q.2| := abs_add_le _ _
            _ = a * |p.2| + b * |q.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
            _ ≤ a * (3 / 2) + b * (3 / 2) :=
                add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
            _ = 3 / 2 := by nlinarith
      let openSq : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < 3 / 2 ∧ |p.2| < 3 / 2}
      have hConvOpen : Convex ℝ openSq := by
        intro p hp q hq a b ha hb hab
        refine ⟨?_, ?_⟩
        · change |a * p.1 + b * q.1| < 3 / 2
          have htri : |a * p.1 + b * q.1| ≤ a * |p.1| + b * |q.1| := by
            calc |a * p.1 + b * q.1| ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
              _ = a * |p.1| + b * |q.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith [hp.1, hq.1]
          · nlinarith [hp.1, hq.1]
        · change |a * p.2 + b * q.2| < 3 / 2
          have htri : |a * p.2 + b * q.2| ≤ a * |p.2| + b * |q.2| := by
            calc |a * p.2 + b * q.2| ≤ |a * p.2| + |b * q.2| := abs_add_le _ _
              _ = a * |p.2| + b * |q.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith [hp.2, hq.2]
          · nlinarith [hp.2, hq.2]
      refine Set.Subset.antisymm ?_ ?_
      · refine Set.iUnion₂_subset fun t ht => ?_
        obtain ⟨h1, h2, h3, _⟩ := hTri.2.1 t ht
        refine convexHull_min ?_ hConvClosed
        rintro x (rfl | rfl | rfl)
        · exact hVtxInSq t.1 h1
        · exact hVtxInSq t.2.1 h2
        · exact hVtxInSq t.2.2 h3
      · intro x hx
        by_cases hx_bdry : |x.1| = 3 / 2 ∨ |x.2| = 3 / 2
        · apply hTri.2.2.2.1
          rw [hBdryEq]
          exact ⟨hx, hx_bdry⟩
        · have hx_ne : |x.1| ≠ 3 / 2 ∧ |x.2| ≠ 3 / 2 := not_or.mp hx_bdry
          have hx_open : x ∈ openSq :=
            ⟨lt_of_le_of_ne hx.1 hx_ne.1, lt_of_le_of_ne hx.2 hx_ne.2⟩
          have hDisjOpen : Disjoint openSq (polyEdgeSet2D Q_mod) := by
            rw [Set.disjoint_left, hBdryEq]
            rintro p hp ⟨_, hb1 | hb2⟩
            · linarith [hp.1]
            · linarith [hp.2]
          have hx_not_edge : x ∉ polyEdgeSet2D Q_mod :=
            Set.disjoint_left.mp hDisjOpen hx_open
          have h00_open : ((0 : ℝ), (0 : ℝ)) ∈ openSq := by
            change |(0 : ℝ)| < 3 / 2 ∧ |(0 : ℝ)| < 3 / 2
            norm_num
          have hw_eq : wRay Q_mod (0, 0) = wRay Q_mod x :=
            hWind.2.2.1 Q_mod (by omega) openSq hConvOpen.isPreconnected hDisjOpen
              (0, 0) h00_open x hx_open
          exact (hTri.2.2.2.2.1 x hx_not_edge).1.mpr (hw_eq.symm.trans hWRayOrigin)

    exact ⟨hLen, hSimpMod, hBdryEq, hInSqMod, ⟨hOriginNotEdge, hWRayOrigin⟩,
      hSpanMod, hMinMod, hMaxMod, hHullMod⟩


theorem rel_sq_three_region_bridge_partition_and_skel (hWind : WindingEngineSpec)
    (hBallConst : ∀ (P : List (ℝ × ℝ)), 3 ≤ P.length → ∀ m ∉ polyEdgeSet2D P,
      ∃ r : ℝ, 0 < r ∧ Disjoint (Metric.ball m r) (polyEdgeSet2D P) ∧
        ∀ y ∈ Metric.ball m r, wRay P y = wRay P m)
    (hRotProps : ∀ (P : List (ℝ × ℝ)) (u : ℕ), u < P.length →
      (rotList2D P u).length = P.length ∧
      (IsSimplePoly2D P →
        IsSimplePoly2D (rotList2D P u) ∧
        polyEdgeSet2D (rotList2D P u) = polyEdgeSet2D P ∧
        ∀ x : ℝ × ℝ, wRay (rotList2D P u) x = wRay P x)) :
    (∀ (Q : List (ℝ × ℝ)) (d_max : ℕ),
      6 ≤ Q.length → 2 ≤ d_max → d_max + 2 ≤ Q.length →
      IsSimplePoly2D Q →
      (∀ p ∈ Q, |p.1| < 3 ∧ |p.2| < 3) →
      (∃ x_in ∉ polyEdgeSet2D Q, wRay Q x_in = 1) →
      (∀ (h0 : 0 < Q.length) (hd : d_max < Q.length), (Q[0]'h0).1 < (Q[d_max]'hd).1) →
      (∀ (h0 : 0 < Q.length) (j : Fin Q.length), j.val ≠ 0 →
        LexLt2D (Q[0]'h0) (Q[j.val]'j.isLt)) →
      (∀ (hd : d_max < Q.length) (j : Fin Q.length), j.val ≠ d_max →
        LexLt2D (Q[j.val]'j.isLt) (Q[d_max]'hd)) →
      (∀ f : Fin 3,
        3 ≤ (relSqRegionPoly Q d_max f).length ∧
        (∀ p ∈ relSqRegionPoly Q d_max f, p ∈ closedSquare2 3) ∧
        IsSimplePoly2D (relSqRegionPoly Q d_max f) ∧
        (∃ x_f ∉ polyEdgeSet2D (relSqRegionPoly Q d_max f),
          wRay (relSqRegionPoly Q d_max f) x_f = 1)) ∧
      (∀ x : ℝ × ℝ,
        wRay (relSqRegionPoly Q d_max 0) x +
          wRay (relSqRegionPoly Q d_max 1) x +
          wRay (relSqRegionPoly Q d_max 2) x =
          wRay (squareLoop2D 3) x) ∧
      (∀ (tris : Fin 3 → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        (∀ f : Fin 3, PolyTriangulationData (relSqRegionPoly Q d_max f) 1 (tris f)) →
        (⋃ t ∈ tris 0, triHull2D t) ⊆ {p : ℝ × ℝ | |p.1| < 3 ∧ |p.2| < 3} ∧
        (⋃ f : Fin 3, ⋃ t ∈ tris f, triHull2D t) = closedSquare2 3 ∧
        (∀ f g : Fin 3, f ≠ g →
          (⋃ t ∈ tris f, triHull2D t) ∩ (⋃ t ∈ tris g, triHull2D t) ⊆
            polyEdgeSet2D (relSqRegionPoly Q d_max f) ∩
              polyEdgeSet2D (relSqRegionPoly Q d_max g)))) ∧
    (∀ (Q₁ Q₂ : List (ℝ × ℝ)) (d_max : ℕ),
      Q₁.length = Q₂.length → 6 ≤ Q₁.length → 2 ≤ d_max → d_max + 2 ≤ Q₁.length →
      IsSimplePoly2D Q₁ → IsSimplePoly2D Q₂ →
      (∀ p ∈ Q₁, |p.1| < 3 ∧ |p.2| < 3) →
      (∀ p ∈ Q₂, |p.1| < 3 ∧ |p.2| < 3) →
      (∀ (h0 : 0 < Q₁.length) (hd : d_max < Q₁.length), (Q₁[0]'h0).1 < (Q₁[d_max]'hd).1) →
      (∀ (h0 : 0 < Q₁.length) (j : Fin Q₁.length), j.val ≠ 0 →
        LexLt2D (Q₁[0]'h0) (Q₁[j.val]'j.isLt)) →
      (∀ (hd : d_max < Q₁.length) (j : Fin Q₁.length), j.val ≠ d_max →
        LexLt2D (Q₁[j.val]'j.isLt) (Q₁[d_max]'hd)) →
      (∀ (h0 : 0 < Q₂.length) (hd : d_max < Q₂.length), (Q₂[0]'h0).1 < (Q₂[d_max]'hd).1) →
      (∀ (h0 : 0 < Q₂.length) (j : Fin Q₂.length), j.val ≠ 0 →
        LexLt2D (Q₂[0]'h0) (Q₂[j.val]'j.isLt)) →
      (∀ (hd : d_max < Q₂.length) (j : Fin Q₂.length), j.val ≠ d_max →
        LexLt2D (Q₂[j.val]'j.isLt) (Q₂[d_max]'hd)) →
      let skel := relSqSkelEdges2D Q₁ Q₂ d_max
      let R₁ := relSqRegionPoly Q₁ d_max
      let R₂ := relSqRegionPoly Q₂ d_max
      (∀ e ∈ skel, e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2) ∧
      (∀ f : Fin 3,
        ∃ hlen : (R₁ f).length = (R₂ f).length,
          ∀ i : Fin (R₁ f).length,
            let i1 := (i.val + 1) % (R₁ f).length
            let a₁ := (R₁ f)[i.val]'i.isLt
            let b₁ := (R₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
            let a₂ := (R₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
            let b₂ := (R₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
            (((a₁, b₁), (a₂, b₂)) ∈ skel ∨ ((b₁, a₁), (b₂, a₂)) ∈ skel)) ∧
      (∀ e₁ ∈ skel, ∀ e₂ ∈ skel,
        (e₁.1.1 = e₂.1.1 ↔ e₁.2.1 = e₂.2.1) ∧
        (e₁.1.1 = e₂.1.2 ↔ e₁.2.1 = e₂.2.2) ∧
        (e₁.1.2 = e₂.1.1 ↔ e₁.2.2 = e₂.2.1) ∧
        (e₁.1.2 = e₂.1.2 ↔ e₁.2.2 = e₂.2.2)) ∧
      (∀ e₁ ∈ skel, ∀ e₂ ∈ skel, ∀ p ∈ openSegment ℝ e₁.1.1 e₁.1.2,
        p ∉ ({e₂.1.1, e₂.1.2} : Set (ℝ × ℝ)) ∧
        (p ∈ openSegment ℝ e₂.1.1 e₂.1.2 →
          (e₁ = e₂ ∨ (e₁.1 = (e₂.1.2, e₂.1.1) ∧ e₁.2 = (e₂.2.2, e₂.2.1))))) ∧
      (∀ e₁ ∈ skel, ∀ e₂ ∈ skel, ∀ p ∈ openSegment ℝ e₁.2.1 e₁.2.2,
        p ∉ ({e₂.2.1, e₂.2.2} : Set (ℝ × ℝ)) ∧
        (p ∈ openSegment ℝ e₂.2.1 e₂.2.2 →
          (e₁ = e₂ ∨ (e₁.1 = (e₂.1.2, e₂.1.1) ∧ e₁.2 = (e₂.2.2, e₂.2.1))))) ∧
      (∀ p ∈ closedSquare2 3, (|p.1| = 3 ∨ |p.2| = 3) →
        ∃ e ∈ skel, ∃ α ∈ Set.Icc (0 : ℝ) 1,
          e.1 = e.2 ∧ p = (1 - α) • e.1.1 + α • e.1.2)) :=
by
  have hPart12 :
      (∀ (Q : List (ℝ × ℝ)) (d_max : ℕ),
        6 ≤ Q.length → 2 ≤ d_max → d_max + 2 ≤ Q.length →
        IsSimplePoly2D Q →
        (∀ p ∈ Q, |p.1| < 3 ∧ |p.2| < 3) →
        (∀ (h0 : 0 < Q.length) (hd : d_max < Q.length), (Q[0]'h0).1 < (Q[d_max]'hd).1) →
        (∀ (h0 : 0 < Q.length) (j : Fin Q.length), j.val ≠ 0 →
          LexLt2D (Q[0]'h0) (Q[j.val]'j.isLt)) →
        (∀ (hd : d_max < Q.length) (j : Fin Q.length), j.val ≠ d_max →
          LexLt2D (Q[j.val]'j.isLt) (Q[d_max]'hd)) →
        (∀ f : Fin 3,
          3 ≤ (relSqRegionPoly Q d_max f).length ∧
          (∀ p ∈ relSqRegionPoly Q d_max f, p ∈ closedSquare2 3) ∧
          IsSimplePoly2D (relSqRegionPoly Q d_max f)) ∧
        (∀ p ∈ closedSquare2 3, (|p.1| = 3 ∨ |p.2| = 3) →
          p ∈ polyEdgeSet2D (relSqRegionPoly Q d_max 1) ∪
              polyEdgeSet2D (relSqRegionPoly Q d_max 2))) ∧
      (∀ (Q₁ Q₂ : List (ℝ × ℝ)) (d_max : ℕ),
        Q₁.length = Q₂.length → 6 ≤ Q₁.length → 2 ≤ d_max → d_max + 2 ≤ Q₁.length →
        IsSimplePoly2D Q₁ → IsSimplePoly2D Q₂ →
        (∀ p ∈ Q₁, |p.1| < 3 ∧ |p.2| < 3) →
        (∀ p ∈ Q₂, |p.1| < 3 ∧ |p.2| < 3) →
        (∀ (h0 : 0 < Q₁.length) (hd : d_max < Q₁.length), (Q₁[0]'h0).1 < (Q₁[d_max]'hd).1) →
        (∀ (h0 : 0 < Q₁.length) (j : Fin Q₁.length), j.val ≠ 0 →
          LexLt2D (Q₁[0]'h0) (Q₁[j.val]'j.isLt)) →
        (∀ (hd : d_max < Q₁.length) (j : Fin Q₁.length), j.val ≠ d_max →
          LexLt2D (Q₁[j.val]'j.isLt) (Q₁[d_max]'hd)) →
        (∀ (h0 : 0 < Q₂.length) (hd : d_max < Q₂.length), (Q₂[0]'h0).1 < (Q₂[d_max]'hd).1) →
        (∀ (h0 : 0 < Q₂.length) (j : Fin Q₂.length), j.val ≠ 0 →
          LexLt2D (Q₂[0]'h0) (Q₂[j.val]'j.isLt)) →
        (∀ (hd : d_max < Q₂.length) (j : Fin Q₂.length), j.val ≠ d_max →
          LexLt2D (Q₂[j.val]'j.isLt) (Q₂[d_max]'hd)) →
        let skel := relSqSkelEdges2D Q₁ Q₂ d_max
        let R₁ := relSqRegionPoly Q₁ d_max
        let R₂ := relSqRegionPoly Q₂ d_max
        (∀ e ∈ skel, e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2) ∧
        (∀ f : Fin 3,
          ∃ hlen : (R₁ f).length = (R₂ f).length,
            ∀ i : Fin (R₁ f).length,
              let i1 := (i.val + 1) % (R₁ f).length
              let a₁ := (R₁ f)[i.val]'i.isLt
              let b₁ := (R₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
              let a₂ := (R₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
              let b₂ := (R₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
              (((a₁, b₁), (a₂, b₂)) ∈ skel ∨ ((b₁, a₁), (b₂, a₂)) ∈ skel)) ∧
        (∀ e₁ ∈ skel, ∀ e₂ ∈ skel,
          (e₁.1.1 = e₂.1.1 ↔ e₁.2.1 = e₂.2.1) ∧
          (e₁.1.1 = e₂.1.2 ↔ e₁.2.1 = e₂.2.2) ∧
          (e₁.1.2 = e₂.1.1 ↔ e₁.2.2 = e₂.2.1) ∧
          (e₁.1.2 = e₂.1.2 ↔ e₁.2.2 = e₂.2.2)) ∧
        (∀ e₁ ∈ skel, ∀ e₂ ∈ skel, ∀ p ∈ openSegment ℝ e₁.1.1 e₁.1.2,
          p ∉ ({e₂.1.1, e₂.1.2} : Set (ℝ × ℝ)) ∧
          (p ∈ openSegment ℝ e₂.1.1 e₂.1.2 →
            (e₁ = e₂ ∨ (e₁.1 = (e₂.1.2, e₂.1.1) ∧ e₁.2 = (e₂.2.2, e₂.2.1))))) ∧
        (∀ e₁ ∈ skel, ∀ e₂ ∈ skel, ∀ p ∈ openSegment ℝ e₁.2.1 e₁.2.2,
          p ∉ ({e₂.2.1, e₂.2.2} : Set (ℝ × ℝ)) ∧
          (p ∈ openSegment ℝ e₂.2.1 e₂.2.2 →
            (e₁ = e₂ ∨ (e₁.1 = (e₂.1.2, e₂.1.1) ∧ e₁.2 = (e₂.2.2, e₂.2.1))))) ∧
        (∀ p ∈ closedSquare2 3, (|p.1| = 3 ∨ |p.2| = 3) →
          ∃ e ∈ skel, ∃ α ∈ Set.Icc (0 : ℝ) 1,
            e.1 = e.2 ∧ p = (1 - α) • e.1.1 + α • e.1.2)) := by
    classical
    let evalOuter : Fin 6 → ℝ × ℝ := fun k =>
      match k.val with
      | 0 => ((-3 : ℝ), (0 : ℝ))
      | 1 => ((-3 : ℝ), (-3 : ℝ))
      | 2 => ((3 : ℝ), (-3 : ℝ))
      | 3 => ((3 : ℝ), (0 : ℝ))
      | 4 => ((3 : ℝ), (3 : ℝ))
      | _ => ((-3 : ℝ), (3 : ℝ))
    let evalVert : List (ℝ × ℝ) → Fin 6 ⊕ ℕ → ℝ × ℝ := fun Q v =>
      match v with
      | Sum.inl k => evalOuter k
      | Sum.inr j => if h : j < Q.length then Q[j]'h else ((0 : ℝ), (0 : ℝ))
    let validVert : ℕ → Fin 6 ⊕ ℕ → Prop := fun M v =>
      match v with
      | Sum.inl _ => True
      | Sum.inr j => j < M
    let edgeEndpts : ℕ → ℕ → (Fin 6 ⊕ Bool ⊕ ℕ) → (Fin 6 ⊕ ℕ) × (Fin 6 ⊕ ℕ) :=
      fun M d_max c =>
        match c with
        | Sum.inl k => (Sum.inl k, Sum.inl ⟨(k.val + 1) % 6, Nat.mod_lt _ (by decide)⟩)
        | Sum.inr (Sum.inl false) => (Sum.inl ⟨3, by decide⟩, Sum.inr d_max)
        | Sum.inr (Sum.inl true) => (Sum.inr 0, Sum.inl ⟨0, by decide⟩)
        | Sum.inr (Sum.inr i) => (Sum.inr i, Sum.inr ((i + 1) % M))
    let validEdge : ℕ → (Fin 6 ⊕ Bool ⊕ ℕ) → Prop := fun M c =>
      match c with
      | Sum.inl _ => True
      | Sum.inr (Sum.inl _) => True
      | Sum.inr (Sum.inr i) => i < M
    let regVertIDs : ℕ → ℕ → Fin 3 → List (Fin 6 ⊕ ℕ) := fun M d_max f =>
      match f.val with
      | 0 => (List.range M).map Sum.inr
      | 1 => [Sum.inl ⟨0, by decide⟩, Sum.inl ⟨1, by decide⟩,
              Sum.inl ⟨2, by decide⟩, Sum.inl ⟨3, by decide⟩] ++
             (List.range (d_max + 1)).map (fun r => Sum.inr (d_max - r))
      | _ => [Sum.inl ⟨3, by decide⟩, Sum.inl ⟨4, by decide⟩,
              Sum.inl ⟨5, by decide⟩, Sum.inl ⟨0, by decide⟩] ++
             (List.range (M - d_max + 1)).map (fun r => Sum.inr ((M - r) % M))

    have hGetIdx : ∀ {α : Type} (L : List α) {i j : ℕ} (_hij : i = j)
        (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj := by
      rintro _ L i _ rfl _ _
      rfl

    have hModSuccNe : ∀ {n i : ℕ}, 2 ≤ n → i < n → (i + 1) % n ≠ i := by
      intro n i hn2 hi
      by_cases h : i + 1 < n
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [show i + 1 = n by omega, Nat.mod_self]; omega

    have hModSucc2Ne : ∀ {n i : ℕ}, 3 ≤ n → i < n → (i + 2) % n ≠ i := by
      intro n i hn3 hi
      by_cases h : i + 2 < n
      · rw [Nat.mod_eq_of_lt h]; omega
      · have hc : i + 2 = n ∨ i + 2 = n + 1 := by omega
        rcases hc with he | he
        · rw [he, Nat.mod_self]; omega
        · rw [he, show n + 1 = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega

    have hModSuccInj : ∀ {n i j : ℕ}, i < n → j < n → (i + 1) % n = (j + 1) % n → i = j := by
      intro n i j hi hj heq
      by_cases hi1 : i + 1 < n <;> by_cases hj1 : j + 1 < n
      · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at heq; omega
      · rw [Nat.mod_eq_of_lt hi1, show j + 1 = n by omega, Nat.mod_self] at heq; omega
      · rw [show i + 1 = n by omega, Nat.mod_self, Nat.mod_eq_of_lt hj1] at heq; omega
      · omega

    have hModTwoCycle : ∀ {n i j : ℕ}, 3 ≤ n → i < n → j < n →
        i = (j + 1) % n → (i + 1) % n = j → False := by
      intro n i j hn3 hi hj h1 h2
      by_cases hj1 : j + 1 < n <;> by_cases hi1 : i + 1 < n
      · rw [Nat.mod_eq_of_lt hj1] at h1; rw [Nat.mod_eq_of_lt hi1] at h2; omega
      · rw [Nat.mod_eq_of_lt hj1] at h1; rw [show i + 1 = n by omega, Nat.mod_self] at h2; omega
      · rw [show j + 1 = n by omega, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt hi1] at h2; omega
      · rw [show j + 1 = n by omega, Nat.mod_self] at h1; omega

    have hNorthEq : ∀ (L : List (ℝ × ℝ)) (d : ℕ) (h0 : 0 < L.length),
        relSqNorthPoly2D L d =
          [((3 : ℝ), (0 : ℝ)), ((3 : ℝ), (3 : ℝ)), ((-3 : ℝ), (3 : ℝ)), ((-3 : ℝ), (0 : ℝ))] ++
            (L.drop d ++ [L[0]'h0]).reverse := by
      intro L d h0
      cases L with
      | nil => exact absurd h0 (by simp)
      | cons _ _ => rfl

    have hRegMap : ∀ (Q : List (ℝ × ℝ)) (d_max : ℕ),
        6 ≤ Q.length → 2 ≤ d_max → d_max + 2 ≤ Q.length →
        ∀ f : Fin 3, relSqRegionPoly Q d_max f = (regVertIDs Q.length d_max f).map (evalVert Q) := by
      intro Q d_max hM6 hd2 hdM f
      have h0Q : 0 < Q.length := by omega
      have hf_c : f = 0 ∨ f = 1 ∨ f = 2 := by fin_cases f <;> simp
      rcases hf_c with rfl | rfl | rfl
      · change Q = ((List.range Q.length).map Sum.inr).map (evalVert Q)
        refine List.ext_getElem (by simp) (fun i hi1 hi2 => ?_)
        simp only [List.getElem_map, List.getElem_range, evalVert, dif_pos hi1]
      · change relSqSouthPoly2D Q d_max =
          (([Sum.inl ⟨0, by decide⟩, Sum.inl ⟨1, by decide⟩,
             Sum.inl ⟨2, by decide⟩, Sum.inl ⟨3, by decide⟩] : List (Fin 6 ⊕ ℕ)) ++
           (List.range (d_max + 1)).map (fun r => Sum.inr (d_max - r))).map (evalVert Q)
        dsimp only [relSqSouthPoly2D]
        rw [List.map_append]
        congr 1
        refine List.ext_getElem ?_ (fun r hr1 hr2 => ?_)
        · simp only [List.length_reverse, List.length_take, List.length_map, List.length_range]
          omega
        · simp only [List.getElem_reverse, List.length_take, List.getElem_take,
            List.getElem_map, List.getElem_range, evalVert]
          have hr_lt : d_max - r < Q.length := by omega
          rw [dif_pos hr_lt]
          exact hGetIdx Q (by omega) _ hr_lt
      · change relSqNorthPoly2D Q d_max =
          (([Sum.inl ⟨3, by decide⟩, Sum.inl ⟨4, by decide⟩,
             Sum.inl ⟨5, by decide⟩, Sum.inl ⟨0, by decide⟩] : List (Fin 6 ⊕ ℕ)) ++
           (List.range (Q.length - d_max + 1)).map
             (fun r => Sum.inr ((Q.length - r) % Q.length))).map (evalVert Q)
        rw [hNorthEq Q d_max h0Q, List.map_append]
        congr 1
        refine List.ext_getElem ?_ (fun r hr1 hr2 => ?_)
        · simp only [List.length_reverse, List.length_append, List.length_drop,
            List.length_singleton, List.length_map, List.length_range]
        · simp only [List.length_map, List.length_range] at hr2
          simp only [List.getElem_reverse, List.length_append, List.length_drop,
            List.length_singleton, List.getElem_map, List.getElem_range, evalVert]
          have hmod_lt : (Q.length - r) % Q.length < Q.length := Nat.mod_lt _ h0Q
          rw [dif_pos hmod_lt]
          by_cases hr0 : r = 0
          · subst hr0
            have hge : (Q.drop d_max).length ≤ Q.length - d_max + 1 - 1 - 0 := by
              simp only [List.length_drop]; omega
            rw [List.getElem_append_right hge]
            simp only [List.length_drop, Nat.sub_zero, Nat.add_sub_cancel, Nat.sub_self,
              List.getElem_singleton, Nat.mod_self]
          · have hlt : Q.length - d_max + 1 - 1 - r < (Q.drop d_max).length := by
              simp only [List.length_drop]; omega
            rw [List.getElem_append_left hlt, List.getElem_drop]
            have hmod_eq : (Q.length - r) % Q.length = Q.length - r :=
              Nat.mod_eq_of_lt (by omega)
            exact hGetIdx Q (by omega) _ hmod_lt

    have hRegComb : ∀ (M d_max : ℕ), 6 ≤ M → 2 ≤ d_max → d_max + 2 ≤ M →
        ∀ f : Fin 3,
          let L := regVertIDs M d_max f
          3 ≤ L.length ∧
          L.Nodup ∧
          (∀ v ∈ L, validVert M v) ∧
          ∀ i : Fin L.length,
            let u := L[i.val]'i.isLt
            let v := L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
            ∃ c, validEdge M c ∧ (edgeEndpts M d_max c = (u, v) ∨ edgeEndpts M d_max c = (v, u)) := by
      intro M d_max hM6 hd2 hdM f
      have hf_c : f = 0 ∨ f = 1 ∨ f = 2 := by fin_cases f <;> simp
      rcases hf_c with rfl | rfl | rfl
      · 
        let L₀ : List (Fin 6 ⊕ ℕ) := (List.range M).map Sum.inr
        change 3 ≤ L₀.length ∧ L₀.Nodup ∧ (∀ v ∈ L₀, validVert M v) ∧
          ∀ i : Fin L₀.length,
            ∃ c, validEdge M c ∧
              (edgeEndpts M d_max c = (L₀[i.val]'i.isLt, L₀[(i.val + 1) % L₀.length]'_) ∨
               edgeEndpts M d_max c = (L₀[(i.val + 1) % L₀.length]'_, L₀[i.val]'i.isLt))
        refine ⟨by simp [L₀]; omega, ?_, ?_, ?_⟩
        · rw [List.nodup_iff_injective_get]
          intro a b hab
          simp only [L₀, List.get_eq_getElem, List.getElem_map, List.getElem_range, Sum.inr.injEq] at hab
          exact Fin.ext hab
        · intro v hv
          rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
          exact List.mem_range.mp hj
        · intro i
          have hiM : i.val < M := by simpa [L₀] using i.isLt
          refine ⟨Sum.inr (Sum.inr i.val), hiM, Or.inl ?_⟩
          simp only [L₀, edgeEndpts, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      · 
        let A : List (Fin 6 ⊕ ℕ) :=
          [Sum.inl ⟨0, by decide⟩, Sum.inl ⟨1, by decide⟩,
           Sum.inl ⟨2, by decide⟩, Sum.inl ⟨3, by decide⟩]
        let B : List (Fin 6 ⊕ ℕ) := (List.range (d_max + 1)).map (fun r => Sum.inr (d_max - r))
        change 3 ≤ (A ++ B).length ∧ (A ++ B).Nodup ∧ (∀ v ∈ A ++ B, validVert M v) ∧
          ∀ i : Fin (A ++ B).length,
            ∃ c, validEdge M c ∧
              (edgeEndpts M d_max c = ((A ++ B)[i.val]'i.isLt, (A ++ B)[(i.val + 1) % (A ++ B).length]'_) ∨
               edgeEndpts M d_max c = ((A ++ B)[(i.val + 1) % (A ++ B).length]'_, (A ++ B)[i.val]'i.isLt))
        have hAlen : A.length = 4 := rfl
        have hBlen : B.length = d_max + 1 := by simp [B]
        have hABlen : (A ++ B).length = d_max + 5 := by rw [List.length_append, hAlen, hBlen]; omega
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [List.nodup_iff_injective_get]
          intro a b hab
          simp only [List.get_eq_getElem] at hab
          by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hab
            have ha_c : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
            have hb_c : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by omega
            rcases ha_c with h1 | h1 | h1 | h1 <;> rcases hb_c with h2 | h2 | h2 | h2
            all_goals
              rw [hGetIdx A h1 _ (by omega), hGetIdx A h2 _ (by omega)] at hab
              first | exact Fin.ext (by omega) | simp [A] at hab
          · exfalso
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at hab
            have ha_c : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
            rcases ha_c with h1 | h1 | h1 | h1
            all_goals
              rw [hGetIdx A h1 _ (by omega)] at hab
              simp [A, B] at hab
          · exfalso
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at hab
            have hb_c : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by omega
            rcases hb_c with h2 | h2 | h2 | h2
            all_goals
              rw [hGetIdx A h2 _ (by omega)] at hab
              simp [A, B] at hab
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hab
            simp only [hAlen, B, List.getElem_map, List.getElem_range, Sum.inr.injEq] at hab
            exact Fin.ext (by omega)
        · intro v hv
          rcases List.mem_append.mp hv with hvA | hvB
          · simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hvA
            rcases hvA with rfl | rfl | rfl | rfl <;> trivial
          · rcases List.mem_map.mp hvB with ⟨r, hr, rfl⟩
            have hr' := List.mem_range.mp hr
            dsimp only [validVert]; omega
        · rintro ⟨iv, hiv⟩
          dsimp only
          have hi_lt : iv < d_max + 5 := by omega
          by_cases h0 : iv = 0
          · refine ⟨Sum.inl ⟨0, by decide⟩, trivial, Or.inl ?_⟩
            have h1 : (iv + 1) % (A ++ B).length = 1 := by rw [hABlen, h0]; exact Nat.mod_eq_of_lt (by omega)
            rw [hGetIdx (A ++ B) h0 hiv (by omega), hGetIdx (A ++ B) h1 _ (by omega)]
            rfl
          · by_cases h1 : iv = 1
            · refine ⟨Sum.inl ⟨1, by decide⟩, trivial, Or.inl ?_⟩
              have h2 : (iv + 1) % (A ++ B).length = 2 := by rw [hABlen, h1]; exact Nat.mod_eq_of_lt (by omega)
              rw [hGetIdx (A ++ B) h1 hiv (by omega), hGetIdx (A ++ B) h2 _ (by omega)]
              rfl
            · by_cases h2 : iv = 2
              · refine ⟨Sum.inl ⟨2, by decide⟩, trivial, Or.inl ?_⟩
                have h3 : (iv + 1) % (A ++ B).length = 3 := by rw [hABlen, h2]; exact Nat.mod_eq_of_lt (by omega)
                rw [hGetIdx (A ++ B) h2 hiv (by omega), hGetIdx (A ++ B) h3 _ (by omega)]
                rfl
              · by_cases h3 : iv = 3
                · refine ⟨Sum.inr (Sum.inl false), trivial, Or.inl ?_⟩
                  have h4 : (iv + 1) % (A ++ B).length = 4 := by rw [hABlen, h3]; exact Nat.mod_eq_of_lt (by omega)
                  rw [hGetIdx (A ++ B) h3 hiv (by omega), hGetIdx (A ++ B) h4 _ (by omega)]
                  rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                  simp [A, B, edgeEndpts]
                · by_cases hlast : iv = d_max + 4
                  · refine ⟨Sum.inr (Sum.inl true), trivial, Or.inl ?_⟩
                    have hnext : (iv + 1) % (A ++ B).length = 0 := by rw [hABlen, hlast, Nat.mod_self]
                    rw [hGetIdx (A ++ B) hlast hiv (by omega), hGetIdx (A ++ B) hnext _ (by omega)]
                    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
                    simp [A, B, edgeEndpts]
                  · 
                    let r := iv - 4
                    let k := d_max - 1 - r
                    have hkM : k < M := by omega
                    refine ⟨Sum.inr (Sum.inr k), hkM, Or.inr ?_⟩
                    have hnext : (iv + 1) % (A ++ B).length = iv + 1 := by
                      rw [hABlen]; exact Nat.mod_eq_of_lt (by omega)
                    rw [hGetIdx (A ++ B) hnext _ (by omega)]
                    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                    simp only [hAlen, B, List.getElem_map, List.getElem_range, edgeEndpts,
                      Prod.mk.injEq, Sum.inr.injEq]
                    have hk1 : (k + 1) % M = d_max - r := by
                      rw [Nat.mod_eq_of_lt (by omega)]; omega
                    exact ⟨by omega, hk1⟩
      · 
        let A : List (Fin 6 ⊕ ℕ) :=
          [Sum.inl ⟨3, by decide⟩, Sum.inl ⟨4, by decide⟩,
           Sum.inl ⟨5, by decide⟩, Sum.inl ⟨0, by decide⟩]
        let B : List (Fin 6 ⊕ ℕ) := (List.range (M - d_max + 1)).map (fun r => Sum.inr ((M - r) % M))
        change 3 ≤ (A ++ B).length ∧ (A ++ B).Nodup ∧ (∀ v ∈ A ++ B, validVert M v) ∧
          ∀ i : Fin (A ++ B).length,
            ∃ c, validEdge M c ∧
              (edgeEndpts M d_max c = ((A ++ B)[i.val]'i.isLt, (A ++ B)[(i.val + 1) % (A ++ B).length]'_) ∨
               edgeEndpts M d_max c = ((A ++ B)[(i.val + 1) % (A ++ B).length]'_, (A ++ B)[i.val]'i.isLt))
        have hAlen : A.length = 4 := rfl
        have hBlen : B.length = M - d_max + 1 := by simp [B]
        have hABlen : (A ++ B).length = M - d_max + 5 := by rw [List.length_append, hAlen, hBlen]; omega
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [List.nodup_iff_injective_get]
          intro a b hab
          simp only [List.get_eq_getElem] at hab
          by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hab
            have ha_c : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
            have hb_c : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by omega
            rcases ha_c with h1 | h1 | h1 | h1 <;> rcases hb_c with h2 | h2 | h2 | h2
            all_goals
              rw [hGetIdx A h1 _ (by omega), hGetIdx A h2 _ (by omega)] at hab
              first | exact Fin.ext (by omega) | simp [A] at hab
          · exfalso
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at hab
            have ha_c : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
            rcases ha_c with h1 | h1 | h1 | h1
            all_goals
              rw [hGetIdx A h1 _ (by omega)] at hab
              simp [A, B] at hab
          · exfalso
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at hab
            have hb_c : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by omega
            rcases hb_c with h2 | h2 | h2 | h2
            all_goals
              rw [hGetIdx A h2 _ (by omega)] at hab
              simp [A, B] at hab
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hab
            simp only [hAlen, B, List.getElem_map, List.getElem_range, Sum.inr.injEq] at hab
            by_cases ha4 : a.val = 4 <;> by_cases hb4 : b.val = 4
            · exact Fin.ext (by omega)
            · rw [ha4, Nat.sub_self, Nat.sub_zero, Nat.mod_self,
                  Nat.mod_eq_of_lt (by omega)] at hab
              omega
            · rw [hb4, Nat.sub_self, Nat.sub_zero, Nat.mod_self,
                  Nat.mod_eq_of_lt (by omega)] at hab
              omega
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab
              exact Fin.ext (by omega)
        · intro v hv
          rcases List.mem_append.mp hv with hvA | hvB
          · simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hvA
            rcases hvA with rfl | rfl | rfl | rfl <;> trivial
          · rcases List.mem_map.mp hvB with ⟨r, _, rfl⟩
            exact Nat.mod_lt _ (by omega)
        · rintro ⟨iv, hiv⟩
          dsimp only
          have hi_lt : iv < M - d_max + 5 := by omega
          by_cases h0 : iv = 0
          · refine ⟨Sum.inl ⟨3, by decide⟩, trivial, Or.inl ?_⟩
            have h1 : (iv + 1) % (A ++ B).length = 1 := by rw [hABlen, h0]; exact Nat.mod_eq_of_lt (by omega)
            rw [hGetIdx (A ++ B) h0 hiv (by omega), hGetIdx (A ++ B) h1 _ (by omega)]
            rfl
          · by_cases h1 : iv = 1
            · refine ⟨Sum.inl ⟨4, by decide⟩, trivial, Or.inl ?_⟩
              have h2 : (iv + 1) % (A ++ B).length = 2 := by rw [hABlen, h1]; exact Nat.mod_eq_of_lt (by omega)
              rw [hGetIdx (A ++ B) h1 hiv (by omega), hGetIdx (A ++ B) h2 _ (by omega)]
              rfl
            · by_cases h2 : iv = 2
              · refine ⟨Sum.inl ⟨5, by decide⟩, trivial, Or.inl ?_⟩
                have h3 : (iv + 1) % (A ++ B).length = 3 := by rw [hABlen, h2]; exact Nat.mod_eq_of_lt (by omega)
                rw [hGetIdx (A ++ B) h2 hiv (by omega), hGetIdx (A ++ B) h3 _ (by omega)]
                rfl
              · by_cases h3 : iv = 3
                · refine ⟨Sum.inr (Sum.inl true), trivial, Or.inr ?_⟩
                  have h4 : (iv + 1) % (A ++ B).length = 4 := by rw [hABlen, h3]; exact Nat.mod_eq_of_lt (by omega)
                  rw [hGetIdx (A ++ B) h4 _ (by omega), hGetIdx (A ++ B) h3 hiv (by omega)]
                  rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
                  simp [A, B, edgeEndpts]
                · by_cases hlast : iv = M - d_max + 4
                  · refine ⟨Sum.inr (Sum.inl false), trivial, Or.inr ?_⟩
                    have hnext : (iv + 1) % (A ++ B).length = 0 := by rw [hABlen, hlast, Nat.mod_self]
                    rw [hGetIdx (A ++ B) hnext _ (by omega), hGetIdx (A ++ B) hlast hiv (by omega)]
                    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                    simp only [hAlen, A, B, List.getElem_map, List.getElem_range, edgeEndpts, Prod.mk.injEq]
                    refine ⟨rfl, congrArg Sum.inr ?_⟩
                    have hsub : M - (M - d_max + 4 - 4) = d_max := by omega
                    rw [hsub, Nat.mod_eq_of_lt (by omega)]
                  · 
                    let r := iv - 4
                    let k := M - 1 - r
                    have hkM : k < M := by omega
                    refine ⟨Sum.inr (Sum.inr k), hkM, Or.inr ?_⟩
                    have hnext : (iv + 1) % (A ++ B).length = iv + 1 := by
                      rw [hABlen]; exact Nat.mod_eq_of_lt (by omega)
                    rw [hGetIdx (A ++ B) hnext _ (by omega)]
                    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                    simp only [hAlen, B, List.getElem_map, List.getElem_range, edgeEndpts,
                      Prod.mk.injEq, Sum.inr.injEq]
                    have h1_eq : k = (M - (iv + 1 - 4)) % M := by
                      rw [Nat.mod_eq_of_lt (by omega)]; omega
                    have h2_eq : (k + 1) % M = (M - (iv - 4)) % M := by
                      congr 1; omega
                    exact ⟨h1_eq, h2_eq⟩

    have hSkelIff : ∀ (Q₁ Q₂ : List (ℝ × ℝ)) (d_max : ℕ),
        Q₁.length = Q₂.length → 6 ≤ Q₁.length → 2 ≤ d_max → d_max + 2 ≤ Q₁.length →
        ∀ e, e ∈ relSqSkelEdges2D Q₁ Q₂ d_max ↔
          ∃ c : Fin 6 ⊕ Bool ⊕ ℕ, validEdge Q₁.length c ∧
            let uv := edgeEndpts Q₁.length d_max c
            e = ((evalVert Q₁ uv.1, evalVert Q₁ uv.2),
                 (evalVert Q₂ uv.1, evalVert Q₂ uv.2)) := by
      intro Q₁ Q₂ d_max hlen hM6 hd2 hdM e
      have hcond : 0 < Q₁.length ∧ 0 < Q₂.length ∧ d_max < Q₁.length ∧ d_max < Q₂.length := by omega
      dsimp only [relSqSkelEdges2D]
      rw [dif_pos hcond, dif_pos hlen]
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_finRange, true_and]
      constructor
      · rintro ((hOut | hBr) | ⟨i, rfl⟩)
        · rcases hOut with ⟨pair, hpair, rfl⟩
          rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨Sum.inl ⟨0, by decide⟩, trivial, rfl⟩
          · exact ⟨Sum.inl ⟨1, by decide⟩, trivial, rfl⟩
          · exact ⟨Sum.inl ⟨2, by decide⟩, trivial, rfl⟩
          · exact ⟨Sum.inl ⟨3, by decide⟩, trivial, rfl⟩
          · exact ⟨Sum.inl ⟨4, by decide⟩, trivial, rfl⟩
          · exact ⟨Sum.inl ⟨5, by decide⟩, trivial, rfl⟩
        · rcases hBr with rfl | rfl
          · refine ⟨Sum.inr (Sum.inl false), trivial, ?_⟩
            simp only [edgeEndpts, evalVert, evalOuter, dif_pos hcond.2.2.1, dif_pos hcond.2.2.2]
          · refine ⟨Sum.inr (Sum.inl true), trivial, ?_⟩
            simp only [edgeEndpts, evalVert, evalOuter, dif_pos hcond.1, dif_pos hcond.2.1]
        · refine ⟨Sum.inr (Sum.inr i.val), i.isLt, ?_⟩
          have hi2 : i.val < Q₂.length := by omega
          have hi1_1 : (i.val + 1) % Q₁.length < Q₁.length := Nat.mod_lt _ hcond.1
          have hi1_2 : (i.val + 1) % Q₁.length < Q₂.length := by omega
          simp only [edgeEndpts, evalVert, dif_pos i.isLt, dif_pos hi2, dif_pos hi1_1, dif_pos hi1_2]
      · rintro ⟨c, hc, rfl⟩
        rcases c with k | (b | i)
        · left; left
          fin_cases k <;> simp [edgeEndpts, evalVert, evalOuter]
        · left; right
          cases b
          · left
            simp only [edgeEndpts, evalVert, evalOuter, dif_pos hcond.2.2.1, dif_pos hcond.2.2.2]
          · right
            simp only [edgeEndpts, evalVert, evalOuter, dif_pos hcond.1, dif_pos hcond.2.1]
        · right
          have hi1 : i < Q₁.length := hc
          refine ⟨⟨i, hi1⟩, ?_⟩
          have hi2 : i < Q₂.length := by omega
          have hm1 : (i + 1) % Q₁.length < Q₁.length := Nat.mod_lt _ hcond.1
          have hm2 : (i + 1) % Q₁.length < Q₂.length := by omega
          simp only [edgeEndpts, evalVert, dif_pos hi1, dif_pos hi2, dif_pos hm1, dif_pos hm2]

    have hSingleGraph : ∀ (Q : List (ℝ × ℝ)) (d_max : ℕ),
        6 ≤ Q.length → 2 ≤ d_max → d_max + 2 ≤ Q.length →
        IsSimplePoly2D Q →
        (∀ p ∈ Q, |p.1| < 3 ∧ |p.2| < 3) →
        (∀ (h0 : 0 < Q.length) (hd : d_max < Q.length), (Q[0]'h0).1 < (Q[d_max]'hd).1) →
        (∀ (h0 : 0 < Q.length) (j : Fin Q.length), j.val ≠ 0 →
          LexLt2D (Q[0]'h0) (Q[j.val]'j.isLt)) →
        (∀ (hd : d_max < Q.length) (j : Fin Q.length), j.val ≠ d_max →
          LexLt2D (Q[j.val]'j.isLt) (Q[d_max]'hd)) →
        Set.InjOn (evalVert Q) {v | validVert Q.length v} ∧
        (∀ c : Fin 6 ⊕ Bool ⊕ ℕ, validEdge Q.length c →
          let uv := edgeEndpts Q.length d_max c
          validVert Q.length uv.1 ∧ validVert Q.length uv.2 ∧ uv.1 ≠ uv.2 ∧
          ∀ p ∈ openSegment ℝ (evalVert Q uv.1) (evalVert Q uv.2),
            (∀ w : Fin 6 ⊕ ℕ, validVert Q.length w → p ≠ evalVert Q w) ∧
            (∀ c₂ : Fin 6 ⊕ Bool ⊕ ℕ, validEdge Q.length c₂ →
              let uv₂ := edgeEndpts Q.length d_max c₂
              p ∈ openSegment ℝ (evalVert Q uv₂.1) (evalVert Q uv₂.2) → c = c₂)) ∧
        (∀ f : Fin 3,
          3 ≤ (relSqRegionPoly Q d_max f).length ∧
          (∀ p ∈ relSqRegionPoly Q d_max f, p ∈ closedSquare2 3) ∧
          IsSimplePoly2D (relSqRegionPoly Q d_max f)) := by
      intro Q d_max hM6 hd2 hdM hSimp hInSq hSpan hMin hMax
      let M := Q.length
      have h0 : 0 < Q.length := by omega
      have hd : d_max < Q.length := by omega
      let q_min := Q[0]'h0
      let q_max := Q[d_max]'hd
      have hq_span : q_min.1 < q_max.1 := hSpan h0 hd
      have hq_min_sq : |q_min.1| < 3 ∧ |q_min.2| < 3 := hInSq _ (List.getElem_mem _)
      have hq_max_sq : |q_max.1| < 3 ∧ |q_max.2| < 3 := hInSq _ (List.getElem_mem _)

      have hQ_inj : ∀ i j : Fin M, Q[i.val]'i.isLt = Q[j.val]'j.isLt → i = j := by
        intro i j hij
        by_contra hne
        have hne_val : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
        by_cases h1 : (i.val + 1) % M = j.val
        · apply hSimp.2.1 i
          rw [hij]; exact hGetIdx Q h1.symm j.isLt _
        · by_cases h2 : (j.val + 1) % M = i.val
          · apply hSimp.2.1 j
            rw [← hij]; exact hGetIdx Q h2.symm i.isLt _
          · have hDisj := hSimp.2.2.2 i j hne_val h1 h2
            exact Set.disjoint_left.mp hDisj (left_mem_segment ℝ _ _)
              (hij ▸ left_mem_segment ℝ _ _)

      have hOuterBdry : ∀ k : Fin 6, |(evalOuter k).1| = 3 ∨ |(evalOuter k).2| = 3 := by
        intro k; fin_cases k <;> simp [evalOuter]

      have hInj : Set.InjOn (evalVert Q) {v | validVert M v} := by
        intro u hu v hv heq
        rcases u with k₁ | j₁ <;> rcases v with k₂ | j₂
        · congr 1
          fin_cases k₁ <;> fin_cases k₂ <;> simp [evalVert, evalOuter] at heq ⊢ <;> norm_num at heq
        · exfalso
          have hj₂ : j₂ < Q.length := hv
          simp only [evalVert, dif_pos hj₂] at heq
          have hsq := hInSq _ (List.getElem_mem hj₂)
          rcases hOuterBdry k₁ with h1 | h1 <;> rw [heq] at h1 <;> linarith
        · exfalso
          have hj₁ : j₁ < Q.length := hu
          simp only [evalVert, dif_pos hj₁] at heq
          have hsq := hInSq _ (List.getElem_mem hj₁)
          rcases hOuterBdry k₂ with h1 | h1 <;> rw [← heq] at h1 <;> linarith
        · have hj₁ : j₁ < Q.length := hu
          have hj₂ : j₂ < Q.length := hv
          simp only [evalVert, dif_pos hj₁, dif_pos hj₂] at heq
          have hfin := hQ_inj ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
          exact congrArg (fun x : Fin M => Sum.inr x.val) hfin

      have hQ_xbounds : ∀ j : Fin M, q_min.1 ≤ (Q[j.val]'j.isLt).1 ∧ (Q[j.val]'j.isLt).1 ≤ q_max.1 := by
        intro j
        constructor
        · by_cases hj0 : j.val = 0
          · exact le_of_eq (congrArg Prod.fst (hGetIdx Q hj0.symm h0 j.isLt))
          · rcases hMin h0 j hj0 with hlt | ⟨heq, _⟩
            · exact le_of_lt hlt
            · exact le_of_eq heq
        · by_cases hjd : j.val = d_max
          · exact le_of_eq (congrArg Prod.fst (hGetIdx Q hjd j.isLt hd))
          · rcases hMax hd j hjd with hlt | ⟨heq, _⟩
            · exact le_of_lt hlt
            · exact le_of_eq heq

      let outerZone : Fin 6 → ℝ × ℝ → Prop := fun k p =>
        match k.val with
        | 0 => p.1 = -3 ∧ -3 < p.2 ∧ p.2 < 0
        | 1 => -3 < p.1 ∧ p.1 < 3 ∧ p.2 = -3
        | 2 => p.1 = 3 ∧ -3 < p.2 ∧ p.2 < 0
        | 3 => p.1 = 3 ∧ 0 < p.2 ∧ p.2 < 3
        | 4 => -3 < p.1 ∧ p.1 < 3 ∧ p.2 = 3
        | _ => p.1 = -3 ∧ 0 < p.2 ∧ p.2 < 3

      have hOuterZone_mem : ∀ (k : Fin 6) {p : ℝ × ℝ},
          p ∈ openSegment ℝ (evalOuter k) (evalOuter ⟨(k.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) →
          outerZone k p := by
        intro k p hp
        rcases hp with ⟨α, β, hα, hβ, hαβ, rfl⟩
        fin_cases k <;> simp only [evalOuter, outerZone, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;>
          refine ⟨by linarith, by linarith, by linarith⟩

      have hOuterZone_bdry : ∀ (k : Fin 6) {p : ℝ × ℝ}, outerZone k p → |p.1| = 3 ∨ |p.2| = 3 := by
        intro k p hz
        fin_cases k <;> dsimp only [outerZone] at hz
        · left; rw [hz.1]; norm_num
        · right; rw [hz.2.2]; norm_num
        · left; rw [hz.1]; norm_num
        · left; rw [hz.1]; norm_num
        · right; rw [hz.2.2]; norm_num
        · left; rw [hz.1]; norm_num

      have hOuterZone_avoid : ∀ (k m : Fin 6) (p : ℝ × ℝ), outerZone k p → p ≠ evalOuter m := by
        intro k m p hz heq
        rw [heq] at hz
        fin_cases k <;> fin_cases m <;> (dsimp [outerZone, evalOuter] at hz; norm_num at hz)

      have hOuterZone_uniq : ∀ (k₁ k₂ : Fin 6) (p : ℝ × ℝ),
          outerZone k₁ p → outerZone k₂ p → k₁ = k₂ := by
        intro k₁ k₂ p hz1 hz2
        fin_cases k₁ <;> fin_cases k₂ <;> dsimp only [outerZone] at hz1 hz2 <;>
          try rfl
        all_goals exfalso; linarith [hz1.1, hz1.2.1, hz1.2.2, hz2.1, hz2.2.1, hz2.2.2]

      have hEast_zone : ∀ {p : ℝ × ℝ}, p ∈ openSegment ℝ ((3 : ℝ), (0 : ℝ)) q_max →
          q_max.1 < p.1 ∧ |p.1| < 3 ∧ |p.2| < 3 := by
        intro p hp
        rcases hp with ⟨α, β, hα, hβ, hαβ, rfl⟩
        change q_max.1 < α * 3 + β * q_max.1 ∧
          |α * 3 + β * q_max.1| < 3 ∧ |α * 0 + β * q_max.2| < 3
        rcases abs_lt.mp hq_max_sq.1 with ⟨hx_lo, hx_hi⟩
        rcases abs_lt.mp hq_max_sq.2 with ⟨hy_lo, hy_hi⟩
        exact ⟨by nlinarith, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩

      have hWest_zone : ∀ {p : ℝ × ℝ}, p ∈ openSegment ℝ q_min ((-3 : ℝ), (0 : ℝ)) →
          p.1 < q_min.1 ∧ |p.1| < 3 ∧ |p.2| < 3 := by
        intro p hp
        rcases hp with ⟨α, β, hα, hβ, hαβ, rfl⟩
        change α * q_min.1 + β * (-3) < q_min.1 ∧
          |α * q_min.1 + β * (-3)| < 3 ∧ |α * q_min.2 + β * 0| < 3
        rcases abs_lt.mp hq_min_sq.1 with ⟨hx_lo, hx_hi⟩
        rcases abs_lt.mp hq_min_sq.2 with ⟨hy_lo, hy_hi⟩
        exact ⟨by nlinarith, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩

      have hPoly_zone : ∀ (i : ℕ) (hi : i < M) {p : ℝ × ℝ},
          p ∈ openSegment ℝ (Q[i]'hi) (Q[(i + 1) % M]'(Nat.mod_lt _ h0)) →
          q_min.1 ≤ p.1 ∧ p.1 ≤ q_max.1 ∧ |p.1| < 3 ∧ |p.2| < 3 := by
        intro i hi p hp
        rcases hp with ⟨α, β, hα, hβ, hαβ, rfl⟩
        let qa := Q[i]'hi
        let qb := Q[(i + 1) % M]'(Nat.mod_lt _ h0)
        change q_min.1 ≤ α * qa.1 + β * qb.1 ∧ α * qa.1 + β * qb.1 ≤ q_max.1 ∧
          |α * qa.1 + β * qb.1| < 3 ∧ |α * qa.2 + β * qb.2| < 3
        have hxb1 : q_min.1 ≤ qa.1 ∧ qa.1 ≤ q_max.1 := hQ_xbounds ⟨i, hi⟩
        have hxb2 : q_min.1 ≤ qb.1 ∧ qb.1 ≤ q_max.1 := hQ_xbounds ⟨(i + 1) % M, Nat.mod_lt _ h0⟩
        rcases abs_lt.mp (hInSq qa (List.getElem_mem hi)).1 with ⟨hx1_lo, hx1_hi⟩
        rcases abs_lt.mp (hInSq qa (List.getElem_mem hi)).2 with ⟨hy1_lo, hy1_hi⟩
        rcases abs_lt.mp (hInSq qb (List.getElem_mem (Nat.mod_lt (i + 1) h0))).1 with ⟨hx2_lo, hx2_hi⟩
        rcases abs_lt.mp (hInSq qb (List.getElem_mem (Nat.mod_lt (i + 1) h0))).2 with ⟨hy2_lo, hy2_hi⟩
        exact ⟨by nlinarith, by nlinarith,
          abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩

      have hPoly_avoid_vert : ∀ (i : ℕ) (hi : i < M) (j : ℕ) (hj : j < M) {p : ℝ × ℝ},
          p ∈ openSegment ℝ (Q[i]'hi) (Q[(i + 1) % M]'(Nat.mod_lt _ h0)) →
          p ≠ Q[j]'hj := by
        intro i hi j hj p hp heq
        have hne_end := hSimp.2.1 ⟨i, hi⟩
        have hp_ne_a : p ≠ Q[i]'hi := fun h => hne_end (left_mem_openSegment_iff.mp (h ▸ hp))
        have hp_ne_b : p ≠ Q[(i + 1) % M]'(Nat.mod_lt _ h0) :=
          fun h => hne_end (right_mem_openSegment_iff.mp (h ▸ hp))
        have hji : i ≠ j := fun h => hp_ne_a (heq.trans (hGetIdx Q h.symm hj hi))
        have hi1j : (i + 1) % M ≠ j := fun h => hp_ne_b (heq.trans (hGetIdx Q h.symm hj _))
        have hp_seg_i : p ∈ segment ℝ (Q[i]'hi) (Q[(i + 1) % M]'(Nat.mod_lt _ h0)) :=
          openSegment_subset_segment ℝ _ _ hp
        by_cases hj1i : (j + 1) % M = i
        · have hj2 : (j + 2) % M = (i + 1) % M := by
            calc (j + 2) % M = ((j + 1) + 1) % M := by congr 1
              _ = ((j + 1) % M + 1) % M := by rw [Nat.mod_add_mod]
              _ = (i + 1) % M := by rw [hj1i]
          have hp_seg_j2 : p ∈ segment ℝ (Q[(j + 1) % M]'(Nat.mod_lt _ h0))
              (Q[(j + 2) % M]'(Nat.mod_lt _ h0)) := by
            rw [hGetIdx Q hj1i _ hi, hGetIdx Q hj2 _ (Nat.mod_lt _ h0)]
            exact hp_seg_i
          have hp_seg_j : p ∈ segment ℝ (Q[j]'hj) (Q[(j + 1) % M]'(Nat.mod_lt _ h0)) :=
            heq ▸ left_mem_segment ℝ _ _
          have hmem := hSimp.2.2.1 ⟨j, hj⟩ ⟨hp_seg_j, hp_seg_j2⟩
          rw [Set.mem_singleton_iff, hGetIdx Q hj1i _ hi] at hmem
          exact hp_ne_a hmem
        · have hDisj := hSimp.2.2.2 ⟨i, hi⟩ ⟨j, hj⟩ hji hi1j hj1i
          exact Set.disjoint_left.mp hDisj hp_seg_i (heq ▸ left_mem_segment ℝ _ _)

      have hSep : ∀ c : Fin 6 ⊕ Bool ⊕ ℕ, validEdge M c →
          let uv := edgeEndpts M d_max c
          validVert M uv.1 ∧ validVert M uv.2 ∧ uv.1 ≠ uv.2 ∧
          ∀ p ∈ openSegment ℝ (evalVert Q uv.1) (evalVert Q uv.2),
            (∀ w : Fin 6 ⊕ ℕ, validVert M w → p ≠ evalVert Q w) ∧
            (∀ c₂ : Fin 6 ⊕ Bool ⊕ ℕ, validEdge M c₂ →
              let uv₂ := edgeEndpts M d_max c₂
              p ∈ openSegment ℝ (evalVert Q uv₂.1) (evalVert Q uv₂.2) → c = c₂) := by
        intro c hc
        rcases c with k | (b | i)
        · 
          dsimp only [edgeEndpts]
          refine ⟨trivial, trivial, ?_, ?_⟩
          · fin_cases k <;> decide
          · intro p hp
            have hz1 : outerZone k p := hOuterZone_mem k hp
            have hbd1 := hOuterZone_bdry k hz1
            refine ⟨?_, ?_⟩
            · intro w hw
              rcases w with m | j
              · exact hOuterZone_avoid k m p hz1
              · intro heq
                have hj : j < Q.length := hw
                simp only [evalVert, dif_pos hj] at heq
                have hsq := hInSq _ (List.getElem_mem hj)
                rcases hbd1 with h1 | h1 <;> rw [heq] at h1 <;> linarith
            · intro c₂ hc₂ hp₂
              rcases c₂ with k₂ | (b₂ | i₂)
              · exact congrArg Sum.inl (hOuterZone_uniq k k₂ p hz1 (hOuterZone_mem k₂ hp₂))
              · exfalso
                cases b₂
                · simp only [edgeEndpts, evalVert, evalOuter, dif_pos hd] at hp₂
                  have hz2 := hEast_zone hp₂
                  rcases hbd1 with h1 | h1 <;> linarith [hz2.2.1, hz2.2.2]
                · simp only [edgeEndpts, evalVert, evalOuter, dif_pos h0] at hp₂
                  have hz2 := hWest_zone hp₂
                  rcases hbd1 with h1 | h1 <;> linarith [hz2.2.1, hz2.2.2]
              · exfalso
                have hi₂ : i₂ < Q.length := hc₂
                have hi₂1 : (i₂ + 1) % M < Q.length := Nat.mod_lt _ h0
                simp only [edgeEndpts, evalVert, dif_pos hi₂, dif_pos hi₂1] at hp₂
                have hz2 := hPoly_zone i₂ hi₂ hp₂
                rcases hbd1 with h1 | h1 <;> linarith [hz2.2.2.1, hz2.2.2.2]
        · cases b
          · 
            dsimp only [edgeEndpts]
            refine ⟨trivial, hd, (by intro h; nomatch h), ?_⟩
            intro p hp
            simp only [evalVert, evalOuter, dif_pos hd] at hp
            have hz1 := hEast_zone hp
            refine ⟨?_, ?_⟩
            · intro w hw heq
              rcases w with m | j
              · dsimp only [evalVert] at heq
                rcases hOuterBdry m with h1 | h1 <;> rw [← heq] at h1 <;> linarith [hz1.2.1, hz1.2.2]
              · have hj : j < Q.length := hw
                simp only [evalVert, dif_pos hj] at heq
                have hxb := (hQ_xbounds ⟨j, hj⟩).2
                rw [← heq] at hxb; linarith [hz1.1]
            · intro c₂ hc₂ hp₂
              rcases c₂ with k₂ | (b₂ | i₂)
              · exfalso
                rcases hOuterZone_bdry k₂ (hOuterZone_mem k₂ hp₂) with h1 | h1 <;> linarith [hz1.2.1, hz1.2.2]
              · cases b₂
                · rfl
                · exfalso
                  simp only [edgeEndpts, evalVert, evalOuter, dif_pos h0] at hp₂
                  linarith [hz1.1, (hWest_zone hp₂).1, hq_span]
              · exfalso
                have hi₂ : i₂ < Q.length := hc₂
                have hi₂1 : (i₂ + 1) % M < Q.length := Nat.mod_lt _ h0
                simp only [edgeEndpts, evalVert, dif_pos hi₂, dif_pos hi₂1] at hp₂
                linarith [hz1.1, (hPoly_zone i₂ hi₂ hp₂).2.1]
          · 
            dsimp only [edgeEndpts]
            refine ⟨h0, trivial, (by intro h; nomatch h), ?_⟩
            intro p hp
            simp only [evalVert, evalOuter, dif_pos h0] at hp
            have hz1 := hWest_zone hp
            refine ⟨?_, ?_⟩
            · intro w hw heq
              rcases w with m | j
              · dsimp only [evalVert] at heq
                rcases hOuterBdry m with h1 | h1 <;> rw [← heq] at h1 <;> linarith [hz1.2.1, hz1.2.2]
              · have hj : j < Q.length := hw
                simp only [evalVert, dif_pos hj] at heq
                have hxb := (hQ_xbounds ⟨j, hj⟩).1
                rw [← heq] at hxb; linarith [hz1.1]
            · intro c₂ hc₂ hp₂
              rcases c₂ with k₂ | (b₂ | i₂)
              · exfalso
                rcases hOuterZone_bdry k₂ (hOuterZone_mem k₂ hp₂) with h1 | h1 <;> linarith [hz1.2.1, hz1.2.2]
              · cases b₂
                · exfalso
                  simp only [edgeEndpts, evalVert, evalOuter, dif_pos hd] at hp₂
                  linarith [hz1.1, (hEast_zone hp₂).1, hq_span]
                · rfl
              · exfalso
                have hi₂ : i₂ < Q.length := hc₂
                have hi₂1 : (i₂ + 1) % M < Q.length := Nat.mod_lt _ h0
                simp only [edgeEndpts, evalVert, dif_pos hi₂, dif_pos hi₂1] at hp₂
                linarith [hz1.1, (hPoly_zone i₂ hi₂ hp₂).1]
        · 
          dsimp only [edgeEndpts]
          have hi : i < Q.length := hc
          have hi1 : (i + 1) % M < Q.length := Nat.mod_lt _ h0
          refine ⟨hi, hi1, ?_, ?_⟩
          · intro h
            exact hModSuccNe (by omega) hi (Sum.inr.inj h).symm
          · intro p hp
            simp only [evalVert, dif_pos hi, dif_pos hi1] at hp
            have hz1 := hPoly_zone i hi hp
            refine ⟨?_, ?_⟩
            · intro w hw
              rcases w with m | j
              · intro heq
                dsimp only [evalVert] at heq
                rcases hOuterBdry m with h1 | h1 <;> rw [← heq] at h1 <;>
                  linarith [hz1.2.2.1, hz1.2.2.2]
              · have hj : j < Q.length := hw
                simp only [evalVert, dif_pos hj]
                exact hPoly_avoid_vert i hi j hj hp
            · intro c₂ hc₂ hp₂
              rcases c₂ with k₂ | (b₂ | j)
              · exfalso
                rcases hOuterZone_bdry k₂ (hOuterZone_mem k₂ hp₂) with h1 | h1 <;>
                  linarith [hz1.2.2.1, hz1.2.2.2]
              · exfalso
                cases b₂
                · simp only [edgeEndpts, evalVert, evalOuter, dif_pos hd] at hp₂
                  linarith [hz1.2.1, (hEast_zone hp₂).1]
                · simp only [edgeEndpts, evalVert, evalOuter, dif_pos h0] at hp₂
                  linarith [hz1.1, (hWest_zone hp₂).1]
              · have hj : j < Q.length := hc₂
                have hj1 : (j + 1) % M < Q.length := Nat.mod_lt _ h0
                simp only [edgeEndpts, evalVert, dif_pos hj, dif_pos hj1] at hp₂
                by_contra hne_c
                have hij : i ≠ j := fun h => hne_c (by rw [h])
                have hp_seg_i := openSegment_subset_segment ℝ _ _ hp
                have hp_seg_j := openSegment_subset_segment ℝ _ _ hp₂
                by_cases hi1j : (i + 1) % M = j
                · have hi2 : (i + 2) % M = (j + 1) % M := by
                    calc (i + 2) % M = ((i + 1) + 1) % M := by congr 1
                      _ = ((i + 1) % M + 1) % M := by rw [Nat.mod_add_mod]
                      _ = (j + 1) % M := by rw [hi1j]
                  have hp_seg_i2 : p ∈ segment ℝ (Q[(i + 1) % M]'hi1)
                      (Q[(i + 2) % M]'(Nat.mod_lt _ h0)) := by
                    rw [hGetIdx Q hi1j hi1 hj, hGetIdx Q hi2 _ hj1]
                    exact hp_seg_j
                  have hmem := hSimp.2.2.1 ⟨i, hi⟩ ⟨hp_seg_i, hp_seg_i2⟩
                  exact hPoly_avoid_vert i hi ((i + 1) % M) hi1 hp (Set.mem_singleton_iff.mp hmem)
                · by_cases hj1i : (j + 1) % M = i
                  · have hj2 : (j + 2) % M = (i + 1) % M := by
                      calc (j + 2) % M = ((j + 1) + 1) % M := by congr 1
                        _ = ((j + 1) % M + 1) % M := by rw [Nat.mod_add_mod]
                        _ = (i + 1) % M := by rw [hj1i]
                    have hp_seg_j2 : p ∈ segment ℝ (Q[(j + 1) % M]'hj1)
                        (Q[(j + 2) % M]'(Nat.mod_lt _ h0)) := by
                      rw [hGetIdx Q hj1i hj1 hi, hGetIdx Q hj2 _ hi1]
                      exact hp_seg_i
                    have hmem := hSimp.2.2.1 ⟨j, hj⟩ ⟨hp_seg_j, hp_seg_j2⟩
                    rw [Set.mem_singleton_iff, hGetIdx Q hj1i hj1 hi] at hmem
                    exact hPoly_avoid_vert i hi i hi hp hmem
                  · exact Set.disjoint_left.mp (hSimp.2.2.2 ⟨i, hi⟩ ⟨j, hj⟩ hij hi1j hj1i)
                      hp_seg_i hp_seg_j

      
      have hCycleSimple : ∀ (L : List (Fin 6 ⊕ ℕ)),
          3 ≤ L.length →
          L.Nodup →
          (∀ v ∈ L, validVert M v) →
          (∀ i : Fin L.length,
            let u := L[i.val]'i.isLt
            let v := L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
            ∃ c, validEdge M c ∧ (edgeEndpts M d_max c = (u, v) ∨ edgeEndpts M d_max c = (v, u))) →
          let P := L.map (evalVert Q)
          3 ≤ P.length ∧ (∀ p ∈ P, p ∈ closedSquare2 3) ∧ IsSimplePoly2D P := by
        intro L hK3 hNodup hValid hEdges
        let P := L.map (evalVert Q)
        let K := L.length
        have hPlen : P.length = K := List.length_map _
        have hK0 : 0 < K := by omega
        have hL_inj : ∀ a b : Fin K, L[a.val]'a.isLt = L[b.val]'b.isLt → a = b := by
          intro a b hab
          exact List.nodup_iff_injective_get.mp hNodup hab
        have hP_inj : ∀ a b : Fin P.length, P[a.val]'a.isLt = P[b.val]'b.isLt → a = b := by
          intro a b hab
          have haL : a.val < K := by omega
          have hbL : b.val < K := by omega
          simp only [P, List.getElem_map] at hab
          have hLaLb : L[a.val]'haL = L[b.val]'hbL :=
            hInj (hValid _ (List.getElem_mem haL)) (hValid _ (List.getElem_mem hbL)) hab
          have hfin := hL_inj ⟨a.val, haL⟩ ⟨b.val, hbL⟩ hLaLb
          exact Fin.ext (Fin.mk.inj hfin)
        have hInClosed : ∀ p ∈ P, p ∈ closedSquare2 3 := by
          intro p hp
          rcases List.mem_map.mp hp with ⟨v, hvL, rfl⟩
          have hvv := hValid v hvL
          rcases v with k | j
          · fin_cases k <;> simp [evalVert, evalOuter, closedSquare2] <;> norm_num
          · have hj : j < Q.length := hvv
            simp only [evalVert, dif_pos hj]
            have hsq := hInSq _ (List.getElem_mem hj)
            exact ⟨le_of_lt hsq.1, le_of_lt hsq.2⟩
        have hSegInter : ∀ (m₁ m₂ : Fin P.length), m₁ ≠ m₂ →
            ∀ p ∈ segment ℝ (P[m₁.val]'m₁.isLt)
                    (P[(m₁.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m₁.isLt))) ∩
                  segment ℝ (P[m₂.val]'m₂.isLt)
                    (P[(m₂.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m₂.isLt))),
              p ∈ ({P[m₁.val]'m₁.isLt,
                    P[(m₁.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m₁.isLt))} : Set (ℝ × ℝ)) ∧
              p ∈ ({P[m₂.val]'m₂.isLt,
                    P[(m₂.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m₂.isLt))} : Set (ℝ × ℝ)) := by
          intro m₁ m₂ hm_ne p ⟨hp1, hp2⟩
          have hm1K : m₁.val < K := by omega
          have hm2K : m₂.val < K := by omega
          have hm1_next : (m₁.val + 1) % P.length = (m₁.val + 1) % K := congrArg ((m₁.val + 1) % ·) hPlen
          have hm2_next : (m₂.val + 1) % P.length = (m₂.val + 1) % K := congrArg ((m₂.val + 1) % ·) hPlen
          obtain ⟨c₁, hc₁, hdir₁⟩ := hEdges ⟨m₁.val, hm1K⟩
          obtain ⟨c₂, hc₂, hdir₂⟩ := hEdges ⟨m₂.val, hm2K⟩
          have hc_ne : c₁ ≠ c₂ := by
            intro hceq
            subst hceq
            rcases hdir₁ with hd1 | hd1 <;> rcases hdir₂ with hd2 | hd2
            · have hpair := hd1.symm.trans hd2
              have heq1 := Prod.mk.inj hpair
              have hfin := hL_inj ⟨m₁.val, hm1K⟩ ⟨m₂.val, hm2K⟩ heq1.1
              exact hm_ne (Fin.ext (Fin.mk.inj hfin))
            · have hpair := hd1.symm.trans hd2
              rcases Prod.mk.inj hpair with ⟨heq1, heq2⟩
              have hf1 := Fin.mk.inj (hL_inj ⟨m₁.val, hm1K⟩ ⟨(m₂.val + 1) % K, Nat.mod_lt _ hK0⟩ heq1)
              have hf2 := Fin.mk.inj (hL_inj ⟨(m₁.val + 1) % K, Nat.mod_lt _ hK0⟩ ⟨m₂.val, hm2K⟩ heq2)
              exact hModTwoCycle hK3 hm1K hm2K hf1 hf2
            · have hpair := hd1.symm.trans hd2
              rcases Prod.mk.inj hpair with ⟨heq1, heq2⟩
              have hf1 := Fin.mk.inj (hL_inj ⟨(m₁.val + 1) % K, Nat.mod_lt _ hK0⟩ ⟨m₂.val, hm2K⟩ heq1)
              have hf2 := Fin.mk.inj (hL_inj ⟨m₁.val, hm1K⟩ ⟨(m₂.val + 1) % K, Nat.mod_lt _ hK0⟩ heq2)
              exact hModTwoCycle hK3 hm1K hm2K hf2 hf1
            · have hpair := hd1.symm.trans hd2
              rcases Prod.mk.inj hpair with ⟨_, heq2⟩
              have hfin := hL_inj ⟨m₁.val, hm1K⟩ ⟨m₂.val, hm2K⟩ heq2
              exact hm_ne (Fin.ext (Fin.mk.inj hfin))
          have hOpen1 : openSegment ℝ (P[m₁.val]'m₁.isLt)
              (P[(m₁.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m₁.isLt))) =
              openSegment ℝ (evalVert Q (edgeEndpts M d_max c₁).1)
                (evalVert Q (edgeEndpts M d_max c₁).2) := by
            have hb : P[(m₁.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m₁.isLt)) =
                evalVert Q (L[(m₁.val + 1) % K]'(Nat.mod_lt _ hK0)) := by
              simp only [P, List.getElem_map]
              exact congrArg (evalVert Q) (hGetIdx L hm1_next _ _)
            have ha : P[m₁.val]'m₁.isLt = evalVert Q (L[m₁.val]'hm1K) := by simp [P]
            rw [ha, hb]
            rcases hdir₁ with hd1 | hd1
            · rw [hd1]
            · rw [hd1, openSegment_symm]
          have hOpen2 : openSegment ℝ (P[m₂.val]'m₂.isLt)
              (P[(m₂.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m₂.isLt))) =
              openSegment ℝ (evalVert Q (edgeEndpts M d_max c₂).1)
                (evalVert Q (edgeEndpts M d_max c₂).2) := by
            have hb : P[(m₂.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m₂.isLt)) =
                evalVert Q (L[(m₂.val + 1) % K]'(Nat.mod_lt _ hK0)) := by
              simp only [P, List.getElem_map]
              exact congrArg (evalVert Q) (hGetIdx L hm2_next _ _)
            have ha : P[m₂.val]'m₂.isLt = evalVert Q (L[m₂.val]'hm2K) := by simp [P]
            rw [ha, hb]
            rcases hdir₂ with hd2 | hd2
            · rw [hd2]
            · rw [hd2, openSegment_symm]
          rw [← insert_endpoints_openSegment] at hp1 hp2
          have hNotOpen1 : p ∉ openSegment ℝ (P[m₁.val]'m₁.isLt)
              (P[(m₁.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m₁.isLt))) := by
            intro ho1
            rw [hOpen1] at ho1
            have hsep1 := (hSep c₁ hc₁).2.2.2 p ho1
            rcases hp2 with rfl | rfl | ho2
            · exact hsep1.1 (L[m₂.val]'hm2K) (hValid _ (List.getElem_mem hm2K)) (by simp [P])
            · refine hsep1.1 (L[(m₂.val + 1) % K]'(Nat.mod_lt _ hK0))
                (hValid _ (List.getElem_mem _)) ?_
              simp only [P, List.getElem_map]
              exact congrArg (evalVert Q) (hGetIdx L hm2_next _ _)
            · rw [hOpen2] at ho2
              exact hc_ne (hsep1.2 c₂ hc₂ ho2)
          have hNotOpen2 : p ∉ openSegment ℝ (P[m₂.val]'m₂.isLt)
              (P[(m₂.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m₂.isLt))) := by
            intro ho2
            rw [hOpen2] at ho2
            have hsep2 := (hSep c₂ hc₂).2.2.2 p ho2
            rcases hp1 with rfl | rfl | ho1
            · exact hsep2.1 (L[m₁.val]'hm1K) (hValid _ (List.getElem_mem hm1K)) (by simp [P])
            · refine hsep2.1 (L[(m₁.val + 1) % K]'(Nat.mod_lt _ hK0))
                (hValid _ (List.getElem_mem _)) ?_
              simp only [P, List.getElem_map]
              exact congrArg (evalVert Q) (hGetIdx L hm1_next _ _)
            · exact hNotOpen1 ho1
          rcases hp1 with h1a | h1b | ho1
          · rcases hp2 with h2a | h2b | ho2
            · exact ⟨Or.inl h1a, Or.inl h2a⟩
            · exact ⟨Or.inl h1a, Or.inr h2b⟩
            · exact absurd ho2 hNotOpen2
          · rcases hp2 with h2a | h2b | ho2
            · exact ⟨Or.inr h1b, Or.inl h2a⟩
            · exact ⟨Or.inr h1b, Or.inr h2b⟩
            · exact absurd ho2 hNotOpen2
          · exact absurd ho1 hNotOpen1
        refine ⟨by rw [hPlen]; omega, hInClosed, by rw [hPlen]; omega, ?_, ?_, ?_⟩
        · intro i heq
          have hfin := hP_inj i ⟨(i.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ heq
          have hv := Fin.mk.inj hfin
          exact hModSuccNe (by rw [hPlen]; omega) i.isLt hv.symm
        · intro i p hp
          let i1 : Fin P.length := ⟨(i.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
          have hi_ne : i ≠ i1 := by
            intro h
            have hv := Fin.mk.inj h
            exact hModSuccNe (by rw [hPlen]; omega) i.isLt hv.symm
          have hi2_eq : (i1.val + 1) % P.length = (i.val + 2) % P.length := by
            dsimp [i1]
            rw [Nat.mod_add_mod]
          have hp' : p ∈ segment ℝ (P[i.val]'i.isLt) (P[i1.val]'i1.isLt) ∩
              segment ℝ (P[i1.val]'i1.isLt)
                (P[(i1.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i1.isLt))) := by
            refine ⟨hp.1, ?_⟩
            rw [hGetIdx P hi2_eq _ _]
            exact hp.2
          obtain ⟨he1, he2⟩ := hSegInter i i1 hi_ne p hp'
          rw [Set.mem_singleton_iff]
          rcases he1 with rfl | h1b
          · rcases he2 with h2a | h2b
            · exact absurd (hP_inj i i1 h2a) hi_ne
            · exfalso
              have hfin := hP_inj i ⟨(i1.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i1.isLt)⟩ h2b
              have hv := Fin.mk.inj hfin
              change i.val = (i1.val + 1) % P.length at hv
              rw [hi2_eq] at hv
              exact hModSucc2Ne (by rw [hPlen]; omega) i.isLt hv.symm
          · exact h1b
        · intro i j hij hi1j hj1i
          rw [Set.disjoint_left]
          intro p hpi hpj
          have hne : i ≠ j := fun h => hij (Fin.mk.inj h)
          obtain ⟨he1, he2⟩ := hSegInter i j hne p ⟨hpi, hpj⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he1 he2
          have hi1_lt : (i.val + 1) % P.length < P.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
          have hj1_lt : (j.val + 1) % P.length < P.length := Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)
          rcases he1 with h1a | h1b <;> rcases he2 with h2a | h2b
          · exact hij (Fin.mk.inj (hP_inj i j (h1a.symm.trans h2a)))
          · have hf := Fin.mk.inj (hP_inj i ⟨(j.val + 1) % P.length, hj1_lt⟩ (h1a.symm.trans h2b))
            exact hj1i hf.symm
          · have hf := Fin.mk.inj (hP_inj ⟨(i.val + 1) % P.length, hi1_lt⟩ j (h1b.symm.trans h2a))
            exact hi1j hf
          · have hf := Fin.mk.inj (hP_inj ⟨(i.val + 1) % P.length, hi1_lt⟩ ⟨(j.val + 1) % P.length, hj1_lt⟩
              (h1b.symm.trans h2b))
            exact hij (hModSuccInj i.isLt j.isLt hf)

      refine ⟨hInj, hSep, ?_⟩
      intro f
      obtain ⟨hL3, hLNodup, hLVal, hLEdges⟩ := hRegComb M d_max hM6 hd2 hdM f
      rw [hRegMap Q d_max hM6 hd2 hdM f]
      exact hCycleSimple _ hL3 hLNodup hLVal hLEdges

    have hOuterParam : ∀ (Q₁ Q₂ : List (ℝ × ℝ)) (d_max : ℕ),
        Q₁.length = Q₂.length → 6 ≤ Q₁.length → 2 ≤ d_max → d_max + 2 ≤ Q₁.length →
        ∀ p ∈ closedSquare2 3, (|p.1| = 3 ∨ |p.2| = 3) →
          (∃ e ∈ relSqSkelEdges2D Q₁ Q₂ d_max, ∃ α ∈ Set.Icc (0 : ℝ) 1,
            e.1 = e.2 ∧ p = (1 - α) • e.1.1 + α • e.1.2) ∧
          (p ∈ polyEdgeSet2D (relSqRegionPoly Q₁ d_max 1) ∪
               polyEdgeSet2D (relSqRegionPoly Q₁ d_max 2)) := by
      intro Q₁ Q₂ d_max hlen hM6 hd2 hdM ⟨x, y⟩ ⟨hx_abs, hy_abs⟩ hbdry
      rcases abs_le.mp hx_abs with ⟨hx_lo, hx_hi⟩
      rcases abs_le.mp hy_abs with ⟨hy_lo, hy_hi⟩
      dsimp only at hx_lo hx_hi hy_lo hy_hi hbdry
      have hR1 := hRegMap Q₁ d_max hM6 hd2 hdM 1
      have hR2 := hRegMap Q₁ d_max hM6 hd2 hdM 2
      have hLen1 : 4 < (relSqRegionPoly Q₁ d_max 1).length := by
        rw [hR1]; simp [regVertIDs]
      have hLen2 : 4 < (relSqRegionPoly Q₁ d_max 2).length := by
        rw [hR2]; simp [regVertIDs]
      have hMemSeg : ∀ {a b q : ℝ × ℝ} {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
          q = (1 - α) • a + α • b → q ∈ segment ℝ a b := by
        intro a b q α hα hq
        exact ⟨1 - α, α, by linarith [hα.2], hα.1, by ring, hq.symm⟩
      have hEdge012 : ∀ (f : Fin 3) (hf : 4 < (relSqRegionPoly Q₁ d_max f).length) (m : ℕ) (hm : m < 3)
          (a b : ℝ × ℝ),
          (relSqRegionPoly Q₁ d_max f)[m]'(by omega) = a →
          (relSqRegionPoly Q₁ d_max f)[m + 1]'(by omega) = b →
          ∀ {q : ℝ × ℝ}, q ∈ segment ℝ a b → q ∈ polyEdgeSet2D (relSqRegionPoly Q₁ d_max f) := by
        intro f hf m hm a b ha hb q hq
        have hmL : m < (relSqRegionPoly Q₁ d_max f).length := by omega
        have hnext : (m + 1) % (relSqRegionPoly Q₁ d_max f).length = m + 1 :=
          Nat.mod_eq_of_lt (by omega)
        refine Set.mem_iUnion.mpr ⟨⟨m, hmL⟩, ?_⟩
        dsimp only
        rw [hGetIdx (relSqRegionPoly Q₁ d_max f) hnext (Nat.mod_lt _ (by omega)) (by omega), ha, hb]
        exact hq
      have hOuterEdgeMem : ∀ (k : Fin 6) {q : ℝ × ℝ},
          q ∈ segment ℝ (evalOuter k) (evalOuter ⟨(k.val + 1) % 6, Nat.mod_lt _ (by decide)⟩) →
          q ∈ polyEdgeSet2D (relSqRegionPoly Q₁ d_max 1) ∪
              polyEdgeSet2D (relSqRegionPoly Q₁ d_max 2) := by
        rintro ⟨kv, hkv⟩ q hq
        dsimp only at hq
        rcases kv with _ | _ | _ | _ | _ | _ | kv
        · exact Or.inl (hEdge012 1 hLen1 0 (by decide) ((-3 : ℝ), (0 : ℝ)) ((-3 : ℝ), (-3 : ℝ))
            (by simp [hR1, regVertIDs, evalVert, evalOuter])
            (by simp [hR1, regVertIDs, evalVert, evalOuter])
            (by simpa [evalOuter] using hq))
        · exact Or.inl (hEdge012 1 hLen1 1 (by decide) ((-3 : ℝ), (-3 : ℝ)) ((3 : ℝ), (-3 : ℝ))
            (by simp [hR1, regVertIDs, evalVert, evalOuter])
            (by simp [hR1, regVertIDs, evalVert, evalOuter])
            (by simpa [evalOuter] using hq))
        · exact Or.inl (hEdge012 1 hLen1 2 (by decide) ((3 : ℝ), (-3 : ℝ)) ((3 : ℝ), (0 : ℝ))
            (by simp [hR1, regVertIDs, evalVert, evalOuter])
            (by simp [hR1, regVertIDs, evalVert, evalOuter])
            (by simpa [evalOuter] using hq))
        · exact Or.inr (hEdge012 2 hLen2 0 (by decide) ((3 : ℝ), (0 : ℝ)) ((3 : ℝ), (3 : ℝ))
            (by simp [hR2, regVertIDs, evalVert, evalOuter])
            (by simp [hR2, regVertIDs, evalVert, evalOuter])
            (by simpa [evalOuter] using hq))
        · exact Or.inr (hEdge012 2 hLen2 1 (by decide) ((3 : ℝ), (3 : ℝ)) ((-3 : ℝ), (3 : ℝ))
            (by simp [hR2, regVertIDs, evalVert, evalOuter])
            (by simp [hR2, regVertIDs, evalVert, evalOuter])
            (by simpa [evalOuter] using hq))
        · exact Or.inr (hEdge012 2 hLen2 2 (by decide) ((-3 : ℝ), (3 : ℝ)) ((-3 : ℝ), (0 : ℝ))
            (by simp [hR2, regVertIDs, evalVert, evalOuter])
            (by simp [hR2, regVertIDs, evalVert, evalOuter])
            (by simpa [evalOuter] using hq))
        · omega
      have hOuterSegWitness : ∀ (k : Fin 6) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
          (x, y) = (1 - α) • evalOuter k + α • evalOuter ⟨(k.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ →
          (∃ e ∈ relSqSkelEdges2D Q₁ Q₂ d_max, ∃ α' ∈ Set.Icc (0 : ℝ) 1,
            e.1 = e.2 ∧ (x, y) = (1 - α') • e.1.1 + α' • e.1.2) ∧
          ((x, y) ∈ polyEdgeSet2D (relSqRegionPoly Q₁ d_max 1) ∪
               polyEdgeSet2D (relSqRegionPoly Q₁ d_max 2)) := by
        intro k α hα hpt
        have hSkel : let e_k := (evalOuter k, evalOuter ⟨(k.val + 1) % 6, Nat.mod_lt _ (by decide)⟩)
            (e_k, e_k) ∈ relSqSkelEdges2D Q₁ Q₂ d_max := by
          rw [hSkelIff Q₁ Q₂ d_max hlen hM6 hd2 hdM]
          exact ⟨Sum.inl k, trivial, rfl⟩
        exact ⟨⟨_, hSkel, α, hα, rfl, hpt⟩, hOuterEdgeMem k (hMemSeg hα hpt)⟩
      rcases hbdry with hx_eq | hy_eq
      · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3)).mp hx_eq with rfl | rfl
        · rcases le_total y 0 with hy0 | hy0
          · refine hOuterSegWitness ⟨2, by decide⟩ ((y + 3) / 3) ⟨by linarith, by linarith⟩ ?_
            dsimp [evalOuter]; ext <;> simp [Prod.smul_mk] <;> ring
          · refine hOuterSegWitness ⟨3, by decide⟩ (y / 3) ⟨by linarith, by linarith⟩ ?_
            dsimp [evalOuter]; ext <;> simp [Prod.smul_mk] <;> ring
        · rcases le_total y 0 with hy0 | hy0
          · refine hOuterSegWitness ⟨0, by decide⟩ (-y / 3) ⟨by linarith, by linarith⟩ ?_
            dsimp [evalOuter]; ext <;> simp [Prod.smul_mk] <;> ring
          · refine hOuterSegWitness ⟨5, by decide⟩ ((3 - y) / 3) ⟨by linarith, by linarith⟩ ?_
            dsimp [evalOuter]; ext <;> simp [Prod.smul_mk] <;> ring
      · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3)).mp hy_eq with rfl | rfl
        · refine hOuterSegWitness ⟨4, by decide⟩ ((3 - x) / 6) ⟨by linarith, by linarith⟩ ?_
          dsimp [evalOuter]; ext <;> simp [Prod.smul_mk] <;> ring
        · refine hOuterSegWitness ⟨1, by decide⟩ ((x + 3) / 6) ⟨by linarith, by linarith⟩ ?_
          dsimp [evalOuter]; ext <;> simp [Prod.smul_mk] <;> ring

    constructor
    · intro Q d_max hM6 hd2 hdM hSimp hInSq hSpan hMin hMax
      exact ⟨(hSingleGraph Q d_max hM6 hd2 hdM hSimp hInSq hSpan hMin hMax).2.2,
        fun p hp hb => (hOuterParam Q Q d_max rfl hM6 hd2 hdM p hp hb).2⟩
    · intro Q₁ Q₂ d_max hlen hM6 hd2 hdM hSimp₁ hSimp₂ hInSq₁ hInSq₂
        hSpan₁ hMin₁ hMax₁ hSpan₂ hMin₂ hMax₂
      have hM6_2 : 6 ≤ Q₂.length := by omega
      have hdM_2 : d_max + 2 ≤ Q₂.length := by omega
      obtain ⟨hInj₁, hSep₁, _⟩ :=
        hSingleGraph Q₁ d_max hM6 hd2 hdM hSimp₁ hInSq₁ hSpan₁ hMin₁ hMax₁
      obtain ⟨hInj₂, hSep₂, _⟩ :=
        hSingleGraph Q₂ d_max hM6_2 hd2 hdM_2 hSimp₂ hInSq₂ hSpan₂ hMin₂ hMax₂
      rw [← hlen] at hInj₂ hSep₂
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · 
        intro e he
        obtain ⟨c, hc, rfl⟩ := (hSkelIff Q₁ Q₂ d_max hlen hM6 hd2 hdM e).mp he
        obtain ⟨hu, hv, huv_ne, _⟩ := hSep₁ c hc
        exact ⟨fun h => huv_ne (hInj₁ hu hv h), fun h => huv_ne (hInj₂ hu hv h)⟩
      · 
        intro f
        have hMap₁ := hRegMap Q₁ d_max hM6 hd2 hdM f
        have hMap₂ := hRegMap Q₂ d_max hM6_2 hd2 hdM_2 f
        rw [← hlen] at hMap₂
        have hlen_f : (relSqRegionPoly Q₁ d_max f).length = (relSqRegionPoly Q₂ d_max f).length := by
          rw [hMap₁, hMap₂, List.length_map, List.length_map]
        refine ⟨hlen_f, ?_⟩
        rintro ⟨iv, hiv⟩
        dsimp only
        let L := regVertIDs Q₁.length d_max f
        have hLenEq : (relSqRegionPoly Q₁ d_max f).length = L.length := by
          rw [hMap₁, List.length_map]
        have hiL : iv < L.length := by omega
        obtain ⟨_, _, _, hLEdges⟩ := hRegComb Q₁.length d_max hM6 hd2 hdM f
        obtain ⟨c, hc, hdir⟩ := hLEdges ⟨iv, hiL⟩
        have hi1_eq : (iv + 1) % (relSqRegionPoly Q₁ d_max f).length = (iv + 1) % L.length :=
          congrArg ((iv + 1) % ·) hLenEq
        let hb1_lt := Nat.mod_lt (iv + 1) (Nat.zero_lt_of_lt hiv)
        let ha2_lt := Nat.lt_of_lt_of_eq hiv hlen_f
        let hb2_lt := Nat.lt_of_lt_of_eq hb1_lt hlen_f
        have ha₁ : (relSqRegionPoly Q₁ d_max f)[iv]'hiv = evalVert Q₁ (L[iv]'hiL) := by
          simp [hMap₁, L]
        have hb₁ : (relSqRegionPoly Q₁ d_max f)[(iv + 1) % (relSqRegionPoly Q₁ d_max f).length]'hb1_lt =
            evalVert Q₁ (L[(iv + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiL))) := by
          have hlt1 : (iv + 1) % L.length < (relSqRegionPoly Q₁ d_max f).length := by
            rw [hLenEq]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hiL)
          rw [hGetIdx (relSqRegionPoly Q₁ d_max f) hi1_eq hb1_lt hlt1]
          simp [hMap₁, L]
        have ha₂ : (relSqRegionPoly Q₂ d_max f)[iv]'ha2_lt = evalVert Q₂ (L[iv]'hiL) := by
          simp [hMap₂, L]
        have hb₂ : (relSqRegionPoly Q₂ d_max f)[(iv + 1) % (relSqRegionPoly Q₁ d_max f).length]'hb2_lt =
            evalVert Q₂ (L[(iv + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiL))) := by
          have hlt2 : (iv + 1) % L.length < (relSqRegionPoly Q₂ d_max f).length := by
            rw [← hlen_f, hLenEq]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hiL)
          rw [hGetIdx (relSqRegionPoly Q₂ d_max f) hi1_eq hb2_lt hlt2]
          simp [hMap₂, L]
        rw [ha₁, hb₁, ha₂, hb₂]
        rcases hdir with hd_fwd | hd_rev
        · left
          rw [hSkelIff Q₁ Q₂ d_max hlen hM6 hd2 hdM]
          exact ⟨c, hc, by rw [hd_fwd]⟩
        · right
          rw [hSkelIff Q₁ Q₂ d_max hlen hM6 hd2 hdM]
          exact ⟨c, hc, by rw [hd_rev]⟩
      · 
        intro e₁ he₁ e₂ he₂
        obtain ⟨c₁, hc₁, rfl⟩ := (hSkelIff Q₁ Q₂ d_max hlen hM6 hd2 hdM e₁).mp he₁
        obtain ⟨c₂, hc₂, rfl⟩ := (hSkelIff Q₁ Q₂ d_max hlen hM6 hd2 hdM e₂).mp he₂
        obtain ⟨hu₁, hv₁, _, _⟩ := hSep₁ c₁ hc₁
        obtain ⟨hu₂, hv₂, _, _⟩ := hSep₁ c₂ hc₂
        exact ⟨(hInj₁.eq_iff hu₁ hu₂).trans (hInj₂.eq_iff hu₁ hu₂).symm,
               (hInj₁.eq_iff hu₁ hv₂).trans (hInj₂.eq_iff hu₁ hv₂).symm,
               (hInj₁.eq_iff hv₁ hu₂).trans (hInj₂.eq_iff hv₁ hu₂).symm,
               (hInj₁.eq_iff hv₁ hv₂).trans (hInj₂.eq_iff hv₁ hv₂).symm⟩
      · 
        intro e₁ he₁ e₂ he₂ p hp
        obtain ⟨c₁, hc₁, rfl⟩ := (hSkelIff Q₁ Q₂ d_max hlen hM6 hd2 hdM e₁).mp he₁
        obtain ⟨c₂, hc₂, rfl⟩ := (hSkelIff Q₁ Q₂ d_max hlen hM6 hd2 hdM e₂).mp he₂
        obtain ⟨hu₂, hv₂, _, _⟩ := hSep₁ c₂ hc₂
        have hsep := (hSep₁ c₁ hc₁).2.2.2 p hp
        refine ⟨?_, fun hp₂ => ?_⟩
        · rintro (rfl | rfl)
          · exact hsep.1 _ hu₂ rfl
          · exact hsep.1 _ hv₂ rfl
        · have hceq := hsep.2 c₂ hc₂ hp₂
          subst hceq
          exact Or.inl rfl
      · 
        intro e₁ he₁ e₂ he₂ p hp
        obtain ⟨c₁, hc₁, rfl⟩ := (hSkelIff Q₁ Q₂ d_max hlen hM6 hd2 hdM e₁).mp he₁
        obtain ⟨c₂, hc₂, rfl⟩ := (hSkelIff Q₁ Q₂ d_max hlen hM6 hd2 hdM e₂).mp he₂
        obtain ⟨hu₂, hv₂, _, _⟩ := hSep₂ c₂ hc₂
        have hsep := (hSep₂ c₁ hc₁).2.2.2 p hp
        refine ⟨?_, fun hp₂ => ?_⟩
        · rintro (rfl | rfl)
          · exact hsep.1 _ hu₂ rfl
          · exact hsep.1 _ hv₂ rfl
        · have hceq := hsep.2 c₂ hc₂ hp₂
          subst hceq
          exact Or.inl rfl
      · 
        intro p hp hbdry
        exact (hOuterParam Q₁ Q₂ d_max hlen hM6 hd2 hdM p hp hbdry).1

  have hPart34 :
      (∀ (Q : List (ℝ × ℝ)) (d_max : ℕ),
        6 ≤ Q.length → 2 ≤ d_max → d_max + 2 ≤ Q.length →
        (∀ p ∈ Q, |p.1| < 3 ∧ |p.2| < 3) →
        (∃ x_in ∉ polyEdgeSet2D Q, wRay Q x_in = 1) →
        (∀ x : ℝ × ℝ,
          wRay (relSqRegionPoly Q d_max 0) x +
            wRay (relSqRegionPoly Q d_max 1) x +
            wRay (relSqRegionPoly Q d_max 2) x =
            wRay (squareLoop2D 3) x) ∧
        (∀ f : Fin 3,
          ∃ x_f ∉ polyEdgeSet2D (relSqRegionPoly Q d_max f),
            wRay (relSqRegionPoly Q d_max f) x_f = 1)) ∧
      (∀ (R : Fin 3 → List (ℝ × ℝ)) (tris : Fin 3 → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        (∀ f : Fin 3, 3 ≤ (R f).length) →
        (∀ p ∈ R 0, |p.1| < 3 ∧ |p.2| < 3) →
        (∀ f : Fin 3, ∀ p ∈ R f, p ∈ closedSquare2 3) →
        (∀ p ∈ closedSquare2 3, (|p.1| = 3 ∨ |p.2| = 3) →
          p ∈ polyEdgeSet2D (R 1) ∪ polyEdgeSet2D (R 2)) →
        (∀ x : ℝ × ℝ, wRay (R 0) x + wRay (R 1) x + wRay (R 2) x = wRay (squareLoop2D 3) x) →
        (∀ f : Fin 3, PolyTriangulationData (R f) 1 (tris f)) →
        (⋃ t ∈ tris 0, triHull2D t) ⊆ {p : ℝ × ℝ | |p.1| < 3 ∧ |p.2| < 3} ∧
        (⋃ f : Fin 3, ⋃ t ∈ tris f, triHull2D t) = closedSquare2 3 ∧
        (∀ f g : Fin 3, f ≠ g →
          (⋃ t ∈ tris f, triHull2D t) ∩ (⋃ t ∈ tris g, triHull2D t) ⊆
            polyEdgeSet2D (R f) ∩ polyEdgeSet2D (R g))) := by
    classical
    have hGetIdx : ∀ {α : Type} (L : List α) {i j : ℕ} (_hij : i = j)
        (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj := by
      rintro _ L i _ rfl _ _
      rfl

    have hNorthEq : ∀ (L : List (ℝ × ℝ)) (d : ℕ) (h0 : 0 < L.length),
        relSqNorthPoly2D L d =
          [((3 : ℝ), (0 : ℝ)), ((3 : ℝ), (3 : ℝ)), ((-3 : ℝ), (3 : ℝ)), ((-3 : ℝ), (0 : ℝ))] ++
            (L.drop d ++ [L[0]'h0]).reverse := by
      intro L d h0
      cases L with
      | nil => exact absurd h0 (by simp)
      | cons _ _ => rfl

    let wTerm : List (ℝ × ℝ) → ℝ × ℝ → ℕ → ℤ := fun P x i =>
      if h : i < P.length then
        edgeCrossInt (P[i]'h) (P[(i + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h))) x
      else 0

    have hwRay_sum : ∀ (P : List (ℝ × ℝ)) (x : ℝ × ℝ),
        wRay P x = ∑ i ∈ Finset.range P.length, wTerm P x i := by
      intro P x
      have hMapEq : (List.finRange P.length).map (fun i =>
          edgeCrossInt (P[i.val]'i.isLt)
            (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x) =
          (List.range P.length).map (wTerm P x) := by
        refine List.ext_getElem (by simp) (fun k hk1 hk2 => ?_)
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
        have hkP : k < P.length := by simpa using hk1
        simp only [wTerm, dif_pos hkP]
        rfl
      have hRangeSum : ∀ (n : ℕ) (g : ℕ → ℤ),
          ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
        intro n g
        induction n with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
          simp
      dsimp only [wRay]
      rw [hMapEq, hRangeSum]

    have hEdgeZeroAbove : ∀ (a b x : ℝ × ℝ), x.2 < a.2 → x.2 < b.2 → edgeCrossInt a b x = 0 := by
      intro a b x ha hb
      dsimp only [edgeCrossInt]
      have h1 : ¬ (a.2 ≤ x.2 ∧ x.2 < b.2) := fun h => by linarith [h.1]
      have h2 : ¬ (b.2 ≤ x.2 ∧ x.2 < a.2) := fun h => by linarith [h.1]
      rw [if_neg h1, if_neg h2]

    have hEdgeZeroBelow : ∀ (a b x : ℝ × ℝ), a.2 < x.2 → b.2 < x.2 → edgeCrossInt a b x = 0 := by
      intro a b x ha hb
      dsimp only [edgeCrossInt]
      have h1 : ¬ (a.2 ≤ x.2 ∧ x.2 < b.2) := fun h => by linarith [h.2]
      have h2 : ¬ (b.2 ≤ x.2 ∧ x.2 < a.2) := fun h => by linarith [h.2]
      rw [if_neg h1, if_neg h2]

    have hwRayZeroAbove : ∀ (P : List (ℝ × ℝ)) (x : ℝ × ℝ),
        (∀ p ∈ P, x.2 < p.2) → wRay P x = 0 := by
      intro P x hAll
      rw [hwRay_sum]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hiP : i < P.length := Finset.mem_range.mp hi
      simp only [wTerm, dif_pos hiP]
      exact hEdgeZeroAbove _ _ _ (hAll _ (List.getElem_mem hiP))
        (hAll _ (List.getElem_mem (Nat.mod_lt (i + 1) (Nat.zero_lt_of_lt hiP))))

    have hwRayZeroBelow : ∀ (P : List (ℝ × ℝ)) (x : ℝ × ℝ),
        (∀ p ∈ P, p.2 < x.2) → wRay P x = 0 := by
      intro P x hAll
      rw [hwRay_sum]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hiP : i < P.length := Finset.mem_range.mp hi
      simp only [wTerm, dif_pos hiP]
      exact hEdgeZeroBelow _ _ _ (hAll _ (List.getElem_mem hiP))
        (hAll _ (List.getElem_mem (Nat.mod_lt (i + 1) (Nat.zero_lt_of_lt hiP))))

    constructor
    · 
      intro Q d_max hM6 hd2 hdM hInSq hWit
      let M := Q.length
      have h0 : 0 < M := by omega
      have hd : d_max < M := by omega
      let outerS : List (ℝ × ℝ) := [(-3, 0), (-3, -3), (3, -3), (3, 0)]
      let outerN : List (ℝ × ℝ) := [(3, 0), (3, 3), (-3, 3), (-3, 0)]
      let tailS : List (ℝ × ℝ) := (Q.take (d_max + 1)).reverse
      let tailN : List (ℝ × ℝ) := (Q.drop d_max ++ [Q[0]'h0]).reverse
      have hR0_eq : relSqRegionPoly Q d_max 0 = Q := rfl
      have hR1_eq : relSqRegionPoly Q d_max 1 = outerS ++ tailS := rfl
      have hR2_eq : relSqRegionPoly Q d_max 2 = outerN ++ tailN :=
        hNorthEq Q d_max h0
      have hTailS_len : tailS.length = d_max + 1 := by
        simp only [tailS, List.length_reverse, List.length_take]; omega
      have hTailN_len : tailN.length = M - d_max + 1 := by
        simp only [tailN, List.length_reverse, List.length_append, List.length_drop, List.length_singleton]
        omega
      have hLenS : (outerS ++ tailS).length = (4 + d_max) + 1 := by
        rw [List.length_append, hTailS_len]; simp [outerS]; omega
      have hLenN : (outerN ++ tailN).length = (4 + (M - d_max)) + 1 := by
        rw [List.length_append, hTailN_len]; simp [outerN]; omega
      have hTailS_get : ∀ (r : ℕ) (hr : r < d_max + 1) (hrT : r < tailS.length),
          tailS[r]'hrT = Q[d_max - r]'(by omega) := by
        intro r hr hrT
        dsimp only [tailS]
        rw [List.getElem_reverse]
        simp only [List.length_take, List.getElem_take]
        have hmin : min (d_max + 1) Q.length = d_max + 1 := Nat.min_eq_left (by omega)
        exact hGetIdx Q (by omega) _ (by omega)
      have hTailN_get : ∀ (r : ℕ) (hr : r < M - d_max + 1) (hrT : r < tailN.length),
          tailN[r]'hrT = Q[(M - r) % M]'(Nat.mod_lt _ h0) := by
        intro r hr hrT
        dsimp only [tailN]
        rw [List.getElem_reverse]
        simp only [List.length_append, List.length_drop, List.length_singleton]
        by_cases hr0 : r = 0
        · subst hr0
          have hge : (Q.drop d_max).length ≤ Q.length - d_max + 1 - 1 - 0 := by
            simp only [List.length_drop]; omega
          rw [List.getElem_append_right hge]
          simp only [List.length_drop]
          have hsub0 : Q.length - d_max + 1 - 1 - 0 - (Q.length - d_max) = 0 := by omega
          have hmod0 : (M - 0) % M = 0 := by simp [M]
          rw [hGetIdx [Q[0]'h0] hsub0 _ (by simp), List.getElem_singleton]
          exact hGetIdx Q hmod0.symm h0 _
        · have hlt : Q.length - d_max + 1 - 1 - r < (Q.drop d_max).length := by
            simp only [List.length_drop]; omega
          rw [List.getElem_append_left hlt, List.getElem_drop]
          have hmod : (M - r) % M = M - r := Nat.mod_eq_of_lt (by omega)
          exact hGetIdx Q (by omega) _ _

      have hTele : ∀ x : ℝ × ℝ,
          wRay (relSqRegionPoly Q d_max 0) x +
            wRay (relSqRegionPoly Q d_max 1) x +
            wRay (relSqRegionPoly Q d_max 2) x =
            wRay (squareLoop2D 3) x := by
        intro x
        rw [hR0_eq, hR1_eq, hR2_eq, hwRay_sum Q x, hwRay_sum (outerS ++ tailS) x,
          hwRay_sum (outerN ++ tailN) x, hwRay_sum (squareLoop2D 3) x]
        have hM_split : Q.length = d_max + (M - d_max) := by omega
        have hSumQ : ∑ i ∈ Finset.range Q.length, wTerm Q x i =
            (∑ k ∈ Finset.range d_max, wTerm Q x k) +
            (∑ s ∈ Finset.range (M - d_max), wTerm Q x (d_max + s)) := by
          rw [hM_split, Finset.sum_range_add]
        have hSumS : ∑ i ∈ Finset.range (outerS ++ tailS).length, wTerm (outerS ++ tailS) x i =
            edgeCrossInt (-3, 0) (-3, -3) x +
            edgeCrossInt (-3, -3) (3, -3) x +
            edgeCrossInt (3, -3) (3, 0) x +
            edgeCrossInt (3, 0) (Q[d_max]'hd) x +
            (-(∑ k ∈ Finset.range d_max, wTerm Q x k)) +
            edgeCrossInt (Q[0]'h0) (-3, 0) x := by
          rw [hLenS, Finset.sum_range_succ, Finset.sum_range_add]
          have hFirst4 : ∑ i ∈ Finset.range 4, wTerm (outerS ++ tailS) x i =
              edgeCrossInt (-3, 0) (-3, -3) x +
              edgeCrossInt (-3, -3) (3, -3) x +
              edgeCrossInt (3, -3) (3, 0) x +
              edgeCrossInt (3, 0) (Q[d_max]'hd) x := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
            have h0_lt : 0 < (outerS ++ tailS).length := by omega
            have h1_lt : 1 < (outerS ++ tailS).length := by omega
            have h2_lt : 2 < (outerS ++ tailS).length := by omega
            have h3_lt : 3 < (outerS ++ tailS).length := by omega
            have h4_lt : 4 < (outerS ++ tailS).length := by omega
            have hm1 : (0 + 1) % (outerS ++ tailS).length = 1 := by rw [hLenS]; exact Nat.mod_eq_of_lt (by omega)
            have hm2 : (1 + 1) % (outerS ++ tailS).length = 2 := by rw [hLenS]; exact Nat.mod_eq_of_lt (by omega)
            have hm3 : (2 + 1) % (outerS ++ tailS).length = 3 := by rw [hLenS]; exact Nat.mod_eq_of_lt (by omega)
            have hm4 : (3 + 1) % (outerS ++ tailS).length = 4 := by rw [hLenS]; exact Nat.mod_eq_of_lt (by omega)
            have hg0 : (outerS ++ tailS)[0]'h0_lt = (-3, 0) := rfl
            have hg1 : (outerS ++ tailS)[1]'h1_lt = (-3, -3) := rfl
            have hg2 : (outerS ++ tailS)[2]'h2_lt = (3, -3) := rfl
            have hg3 : (outerS ++ tailS)[3]'h3_lt = (3, 0) := rfl
            have hg4 : (outerS ++ tailS)[4]'h4_lt = Q[d_max]'hd := by
              rw [List.getElem_append_right (by simp [outerS])]
              have h0_tailS : 0 < tailS.length := by simp [tailS]; omega
              rw [hGetIdx tailS (show 4 - outerS.length = 0 from rfl) _ h0_tailS,
                hTailS_get 0 (by omega) h0_tailS]
              rfl
            simp only [wTerm, dif_pos h0_lt, dif_pos h1_lt, dif_pos h2_lt, dif_pos h3_lt]
            rw [hGetIdx (outerS ++ tailS) hm1 _ h1_lt,
              hGetIdx (outerS ++ tailS) hm2 _ h2_lt,
              hGetIdx (outerS ++ tailS) hm3 _ h3_lt,
              hGetIdx (outerS ++ tailS) hm4 _ h4_lt, hg0, hg1, hg2, hg3, hg4]
          have hMid : ∑ r ∈ Finset.range d_max, wTerm (outerS ++ tailS) x (4 + r) =
              -(∑ k ∈ Finset.range d_max, wTerm Q x k) := by
            have hEach : ∀ r ∈ Finset.range d_max,
                wTerm (outerS ++ tailS) x (4 + r) = -wTerm Q x (d_max - 1 - r) := by
              intro r hr
              have hr_lt : r < d_max := Finset.mem_range.mp hr
              have h4r_lt : 4 + r < (outerS ++ tailS).length := by omega
              have h4r1_lt : 4 + r + 1 < (outerS ++ tailS).length := by omega
              have hm : (4 + r + 1) % (outerS ++ tailS).length = 4 + r + 1 :=
                Nat.mod_eq_of_lt h4r1_lt
              have hk_lt : d_max - 1 - r < Q.length := by omega
              simp only [wTerm, dif_pos h4r_lt, dif_pos hk_lt]
              rw [hGetIdx _ hm _ h4r1_lt]
              have hga : (outerS ++ tailS)[4 + r]'h4r_lt = Q[d_max - r]'(by omega) := by
                rw [List.getElem_append_right (by simp [outerS])]
                have hidx : 4 + r - outerS.length = r := by simp [outerS]
                rw [hGetIdx tailS hidx _ (by rw [← hidx]; omega)]
                exact hTailS_get r (by omega) _
              have hgb : (outerS ++ tailS)[4 + r + 1]'h4r1_lt = Q[d_max - 1 - r]'hk_lt := by
                rw [List.getElem_append_right (by simp [outerS]; omega)]
                have hidx : 4 + r + 1 - outerS.length = r + 1 := by simp [outerS]; omega
                rw [hGetIdx tailS hidx _ (by rw [← hidx]; omega), hTailS_get (r + 1) (by omega)]
                exact hGetIdx Q (by omega) _ hk_lt
              have hk1_mod : (d_max - 1 - r + 1) % Q.length = d_max - r := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [hga, hgb, hGetIdx Q hk1_mod _ (by omega)]
              exact hWind.1 _ _ x
            rw [Finset.sum_congr rfl hEach, Finset.sum_neg_distrib,
              Finset.sum_range_reflect (fun k => wTerm Q x k) d_max]
          have hLast : wTerm (outerS ++ tailS) x (4 + d_max) = edgeCrossInt (Q[0]'h0) (-3, 0) x := by
            have hL_lt : 4 + d_max < (outerS ++ tailS).length := by omega
            have h0_lt : 0 < (outerS ++ tailS).length := by omega
            have hm0 : (4 + d_max + 1) % (outerS ++ tailS).length = 0 := by rw [hLenS, Nat.mod_self]
            simp only [wTerm, dif_pos hL_lt]
            rw [hGetIdx _ hm0 _ h0_lt]
            have hga : (outerS ++ tailS)[4 + d_max]'hL_lt = Q[0]'h0 := by
              rw [List.getElem_append_right (by simp [outerS])]
              have hidx : 4 + d_max - outerS.length = d_max := by simp [outerS]
              rw [hGetIdx tailS hidx _ (by rw [← hidx]; omega), hTailS_get d_max (by omega)]
              exact hGetIdx Q (by omega) _ h0
            have hgb : (outerS ++ tailS)[0]'h0_lt = (-3, 0) := rfl
            rw [hga, hgb]
          rw [hFirst4, hMid, hLast]
        have hSumN : ∑ i ∈ Finset.range (outerN ++ tailN).length, wTerm (outerN ++ tailN) x i =
            edgeCrossInt (3, 0) (3, 3) x +
            edgeCrossInt (3, 3) (-3, 3) x +
            edgeCrossInt (-3, 3) (-3, 0) x +
            (-edgeCrossInt (Q[0]'h0) (-3, 0) x) +
            (-(∑ s ∈ Finset.range (M - d_max), wTerm Q x (d_max + s))) +
            (-edgeCrossInt (3, 0) (Q[d_max]'hd) x) := by
          rw [hLenN, Finset.sum_range_succ, Finset.sum_range_add]
          have hFirst4 : ∑ i ∈ Finset.range 4, wTerm (outerN ++ tailN) x i =
              edgeCrossInt (3, 0) (3, 3) x +
              edgeCrossInt (3, 3) (-3, 3) x +
              edgeCrossInt (-3, 3) (-3, 0) x +
              (-edgeCrossInt (Q[0]'h0) (-3, 0) x) := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
            have h0_lt : 0 < (outerN ++ tailN).length := by omega
            have h1_lt : 1 < (outerN ++ tailN).length := by omega
            have h2_lt : 2 < (outerN ++ tailN).length := by omega
            have h3_lt : 3 < (outerN ++ tailN).length := by omega
            have h4_lt : 4 < (outerN ++ tailN).length := by omega
            have hm1 : (0 + 1) % (outerN ++ tailN).length = 1 := by rw [hLenN]; exact Nat.mod_eq_of_lt (by omega)
            have hm2 : (1 + 1) % (outerN ++ tailN).length = 2 := by rw [hLenN]; exact Nat.mod_eq_of_lt (by omega)
            have hm3 : (2 + 1) % (outerN ++ tailN).length = 3 := by rw [hLenN]; exact Nat.mod_eq_of_lt (by omega)
            have hm4 : (3 + 1) % (outerN ++ tailN).length = 4 := by rw [hLenN]; exact Nat.mod_eq_of_lt (by omega)
            have hg0 : (outerN ++ tailN)[0]'h0_lt = (3, 0) := rfl
            have hg1 : (outerN ++ tailN)[1]'h1_lt = (3, 3) := rfl
            have hg2 : (outerN ++ tailN)[2]'h2_lt = (-3, 3) := rfl
            have hg3 : (outerN ++ tailN)[3]'h3_lt = (-3, 0) := rfl
            have hg4 : (outerN ++ tailN)[4]'h4_lt = Q[0]'h0 := by
              rw [List.getElem_append_right (by simp [outerN])]
              have h0_tailN : 0 < tailN.length := by omega
              rw [hGetIdx tailN (show 4 - outerN.length = 0 from rfl) _ h0_tailN,
                hTailN_get 0 (by omega) h0_tailN]
              exact hGetIdx Q (by simp [M]) _ h0
            simp only [wTerm, dif_pos h0_lt, dif_pos h1_lt, dif_pos h2_lt, dif_pos h3_lt]
            rw [hGetIdx (outerN ++ tailN) hm1 _ h1_lt,
              hGetIdx (outerN ++ tailN) hm2 _ h2_lt,
              hGetIdx (outerN ++ tailN) hm3 _ h3_lt,
              hGetIdx (outerN ++ tailN) hm4 _ h4_lt,
              hg0, hg1, hg2, hg3, hg4, hWind.1 (Q[0]'h0) (-3, 0) x]
          have hMid : ∑ r ∈ Finset.range (M - d_max), wTerm (outerN ++ tailN) x (4 + r) =
              -(∑ s ∈ Finset.range (M - d_max), wTerm Q x (d_max + s)) := by
            have hEach : ∀ r ∈ Finset.range (M - d_max),
                wTerm (outerN ++ tailN) x (4 + r) = -wTerm Q x (d_max + (M - d_max - 1 - r)) := by
              intro r hr
              have hr_lt : r < M - d_max := Finset.mem_range.mp hr
              have h4r_lt : 4 + r < (outerN ++ tailN).length := by omega
              have h4r1_lt : 4 + r + 1 < (outerN ++ tailN).length := by omega
              have hm : (4 + r + 1) % (outerN ++ tailN).length = 4 + r + 1 :=
                Nat.mod_eq_of_lt h4r1_lt
              have hk_lt : d_max + (M - d_max - 1 - r) < Q.length := by omega
              simp only [wTerm, dif_pos h4r_lt, dif_pos hk_lt]
              rw [hGetIdx _ hm _ h4r1_lt]
              have hga : (outerN ++ tailN)[4 + r]'h4r_lt =
                  Q[(d_max + (M - d_max - 1 - r) + 1) % Q.length]'(Nat.mod_lt _ h0) := by
                rw [List.getElem_append_right (by simp [outerN])]
                have hidx : 4 + r - outerN.length = r := by simp [outerN]
                rw [hGetIdx tailN hidx _ (by rw [← hidx]; omega), hTailN_get r (by omega)]
                exact hGetIdx Q (by congr 1; omega) _ _
              have hgb : (outerN ++ tailN)[4 + r + 1]'h4r1_lt =
                  Q[d_max + (M - d_max - 1 - r)]'hk_lt := by
                rw [List.getElem_append_right (by simp [outerN]; omega)]
                have hidx : 4 + r + 1 - outerN.length = r + 1 := by simp [outerN]; omega
                rw [hGetIdx tailN hidx _ (by rw [← hidx]; omega), hTailN_get (r + 1) (by omega)]
                have hmod : (M - (r + 1)) % M = d_max + (M - d_max - 1 - r) := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                exact hGetIdx Q hmod _ hk_lt
              rw [hga, hgb]
              exact hWind.1 _ _ x
            rw [Finset.sum_congr rfl hEach, Finset.sum_neg_distrib,
              Finset.sum_range_reflect (fun s => wTerm Q x (d_max + s)) (M - d_max)]
          have hLast : wTerm (outerN ++ tailN) x (4 + (M - d_max)) =
              -edgeCrossInt (3, 0) (Q[d_max]'hd) x := by
            have hL_lt : 4 + (M - d_max) < (outerN ++ tailN).length := by omega
            have h0_lt : 0 < (outerN ++ tailN).length := by omega
            have hm0 : (4 + (M - d_max) + 1) % (outerN ++ tailN).length = 0 := by
              rw [hLenN, Nat.mod_self]
            simp only [wTerm, dif_pos hL_lt]
            rw [hGetIdx _ hm0 _ h0_lt]
            have hga : (outerN ++ tailN)[4 + (M - d_max)]'hL_lt = Q[d_max]'hd := by
              rw [List.getElem_append_right (by simp [outerN])]
              have hidx : 4 + (M - d_max) - outerN.length = M - d_max := by simp [outerN]
              rw [hGetIdx tailN hidx _ (by rw [← hidx]; omega), hTailN_get (M - d_max) (by omega)]
              have hmod : (M - (M - d_max)) % M = d_max := by
                rw [show M - (M - d_max) = d_max by omega, Nat.mod_eq_of_lt hd]
              exact hGetIdx Q hmod _ hd
            have hgb : (outerN ++ tailN)[0]'h0_lt = (3, 0) := rfl
            rw [hga, hgb, hWind.1 (3, 0) (Q[d_max]'hd) x]
          rw [hFirst4, hMid, hLast]
        have hSumSq : ∑ i ∈ Finset.range (squareLoop2D 3).length, wTerm (squareLoop2D 3) x i =
            edgeCrossInt (3, -3) (3, 3) x +
            edgeCrossInt (3, 3) (-3, 3) x +
            edgeCrossInt (-3, 3) (-3, -3) x +
            edgeCrossInt (-3, -3) (3, -3) x := by
          change ∑ i ∈ Finset.range 4, wTerm (squareLoop2D 3) x i = _
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          rfl
        have hMidE : ((3 : ℝ), (0 : ℝ)) ∈ segment ℝ ((3 : ℝ), (-3 : ℝ)) ((3 : ℝ), (3 : ℝ)) :=
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
        have hMidW : ((-3 : ℝ), (0 : ℝ)) ∈ segment ℝ ((-3 : ℝ), (3 : ℝ)) ((-3 : ℝ), (-3 : ℝ)) :=
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
        have hMergeE := hWind.2.1 (3, -3) (3, 3) (3, 0) x hMidE
        have hMergeW := hWind.2.1 (-3, 3) (-3, -3) (-3, 0) x hMidW
        rw [hSumQ, hSumS, hSumN, hSumSq]
        linarith

      refine ⟨hTele, ?_⟩
      let maxAbsY : List (ℝ × ℝ) → ℝ := fun L => L.foldr (fun p acc => max |p.2| acc) 0
      have hMaxAbsY : ∀ (L : List (ℝ × ℝ)), (∀ p ∈ L, |p.1| < 3 ∧ |p.2| < 3) →
          0 ≤ maxAbsY L ∧ maxAbsY L < 3 ∧ ∀ p ∈ L, |p.2| ≤ maxAbsY L := by
        intro L hL
        induction L with
        | nil =>
          dsimp only [maxAbsY, List.foldr_nil]
          exact ⟨le_rfl, by norm_num, by simp⟩
        | cons p ps ih =>
          obtain ⟨h0_ps, hlt_ps, hle_ps⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
          have hp3 := (hL p List.mem_cons_self).2
          refine ⟨le_max_of_le_right h0_ps, max_lt hp3 hlt_ps, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq_ps
          · exact le_max_left _ _
          · exact le_trans (hle_ps q hq_ps) (le_max_right _ _)
      obtain ⟨hMy0, hMy3, hMy_le⟩ := hMaxAbsY Q hInSq
      let y_star : ℝ := (maxAbsY Q + 3) / 2
      have hy_lo : (3 / 2 : ℝ) ≤ y_star := by dsimp [y_star]; linarith
      have hy_hi : y_star < 3 := by dsimp [y_star]; linarith
      have hQ_ystar : ∀ p ∈ Q, -y_star < p.2 ∧ p.2 < y_star := by
        intro p hp
        have hle := hMy_le p hp
        have hlt : |p.2| < y_star := by dsimp [y_star]; linarith
        exact abs_lt.mp hlt
      have hTailS_memQ : ∀ p ∈ tailS, p ∈ Q := by
        intro p hp
        exact List.mem_of_mem_take (List.mem_reverse.mp hp)
      have hTailN_memQ : ∀ p ∈ tailN, p ∈ Q := by
        intro p hp
        rcases List.mem_append.mp (List.mem_reverse.mp hp) with hd_mem | hs_mem
        · exact List.mem_of_mem_drop hd_mem
        · rw [List.mem_singleton.mp hs_mem]; exact List.getElem_mem h0

      intro f
      have hf_cases : f = 0 ∨ f = 1 ∨ f = 2 := by fin_cases f <;> simp
      rcases hf_cases with rfl | rfl | rfl
      · exact hWit
      · 
        let x_S : ℝ × ℝ := (0, -y_star)
        refine ⟨x_S, ?_, ?_⟩
        · rw [hR1_eq]
          intro hmem
          rcases Set.mem_iUnion.mp hmem with ⟨⟨iv, hiv⟩, hi_seg⟩
          rcases hi_seg with ⟨α, β, hα, hβ, hαβ, hEq⟩
          have hEq1 : α * ((outerS ++ tailS)[iv]'hiv).1 +
              β * ((outerS ++ tailS)[(iv + 1) % (outerS ++ tailS).length]'_).1 = 0 :=
            congrArg Prod.fst hEq
          have hEq2 : α * ((outerS ++ tailS)[iv]'hiv).2 +
              β * ((outerS ++ tailS)[(iv + 1) % (outerS ++ tailS).length]'_).2 = -y_star :=
            congrArg Prod.snd hEq
          by_cases hi0 : iv = 0
          · have hn : (iv + 1) % (outerS ++ tailS).length = 1 := by
              rw [hLenS, hi0]; exact Nat.mod_eq_of_lt (by omega)
            rw [hGetIdx _ hi0 hiv (by omega), hGetIdx _ hn _ (by omega)] at hEq1
            change α * (-3) + β * (-3) = 0 at hEq1
            linarith
          · by_cases hi1 : iv = 1
            · have hn : (iv + 1) % (outerS ++ tailS).length = 2 := by
                rw [hLenS, hi1]; exact Nat.mod_eq_of_lt (by omega)
              rw [hGetIdx _ hi1 hiv (by omega), hGetIdx _ hn _ (by omega)] at hEq2
              change α * (-3) + β * (-3) = -y_star at hEq2
              linarith
            · by_cases hi2 : iv = 2
              · have hn : (iv + 1) % (outerS ++ tailS).length = 3 := by
                  rw [hLenS, hi2]; exact Nat.mod_eq_of_lt (by omega)
                rw [hGetIdx _ hi2 hiv (by omega), hGetIdx _ hn _ (by omega)] at hEq1
                change α * 3 + β * 3 = 0 at hEq1
                linarith
              · have hVertAbove : ∀ (m : ℕ) (hm : m < (outerS ++ tailS).length),
                    m ≠ 1 → m ≠ 2 → -y_star < ((outerS ++ tailS)[m]'hm).2 := by
                  intro m hm hm1 hm2
                  by_cases hm4 : m < 4
                  · rcases m with _ | _ | _ | _ | _ <;> try omega
                    · change -y_star < (0 : ℝ); linarith
                    · change -y_star < (0 : ℝ); linarith
                  · rw [List.getElem_append_right (by simp [outerS]; omega)]
                    exact (hQ_ystar _ (hTailS_memQ _ (List.getElem_mem _))).1
                have ha_gt := hVertAbove iv hiv hi1 hi2
                have hnext_ne1 : (iv + 1) % (outerS ++ tailS).length ≠ 1 := by
                  by_cases hlt : iv + 1 < (outerS ++ tailS).length
                  · rw [Nat.mod_eq_of_lt hlt]; omega
                  · rw [show iv + 1 = (outerS ++ tailS).length by omega, Nat.mod_self]; omega
                have hnext_ne2 : (iv + 1) % (outerS ++ tailS).length ≠ 2 := by
                  by_cases hlt : iv + 1 < (outerS ++ tailS).length
                  · rw [Nat.mod_eq_of_lt hlt]; omega
                  · rw [show iv + 1 = (outerS ++ tailS).length by omega, Nat.mod_self]; omega
                have hb_gt := hVertAbove _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hiv))
                  hnext_ne1 hnext_ne2
                rcases eq_or_lt_of_le hα with rfl | hα_pos
                · simp only [zero_mul, zero_add] at hαβ hEq2
                  rw [hαβ, one_mul] at hEq2; linarith
                · nlinarith
        · have hw0 : wRay (relSqRegionPoly Q d_max 0) x_S = 0 :=
            hwRayZeroAbove Q x_S (fun p hp => (hQ_ystar p hp).1)
          have hw2 : wRay (relSqRegionPoly Q d_max 2) x_S = 0 := by
            rw [hR2_eq]
            refine hwRayZeroAbove _ x_S (fun p hp => ?_)
            rcases List.mem_append.mp hp with hpO | hpT
            · simp only [outerN, List.mem_cons, List.not_mem_nil, or_false] at hpO
              rcases hpO with rfl | rfl | rfl | rfl <;> dsimp [x_S] <;> linarith
            · exact (hQ_ystar p (hTailN_memQ p hpT)).1
          have hwSq : wRay (squareLoop2D 3) x_S = 1 :=
            hWind.2.2.2.2.2 3 (by norm_num) x_S (by dsimp [x_S]; norm_num)
              (by dsimp [x_S]; rw [abs_neg, abs_of_pos (by linarith)]; exact hy_hi)
          have hT := hTele x_S
          omega
      · 
        let x_N : ℝ × ℝ := (0, y_star)
        refine ⟨x_N, ?_, ?_⟩
        · rw [hR2_eq]
          intro hmem
          rcases Set.mem_iUnion.mp hmem with ⟨⟨iv, hiv⟩, hi_seg⟩
          rcases hi_seg with ⟨α, β, hα, hβ, hαβ, hEq⟩
          have hEq1 : α * ((outerN ++ tailN)[iv]'hiv).1 +
              β * ((outerN ++ tailN)[(iv + 1) % (outerN ++ tailN).length]'_).1 = 0 :=
            congrArg Prod.fst hEq
          have hEq2 : α * ((outerN ++ tailN)[iv]'hiv).2 +
              β * ((outerN ++ tailN)[(iv + 1) % (outerN ++ tailN).length]'_).2 = y_star :=
            congrArg Prod.snd hEq
          by_cases hi0 : iv = 0
          · have hn : (iv + 1) % (outerN ++ tailN).length = 1 := by
              rw [hLenN, hi0]; exact Nat.mod_eq_of_lt (by omega)
            rw [hGetIdx _ hi0 hiv (by omega), hGetIdx _ hn _ (by omega)] at hEq1
            change α * 3 + β * 3 = 0 at hEq1
            linarith
          · by_cases hi1 : iv = 1
            · have hn : (iv + 1) % (outerN ++ tailN).length = 2 := by
                rw [hLenN, hi1]; exact Nat.mod_eq_of_lt (by omega)
              rw [hGetIdx _ hi1 hiv (by omega), hGetIdx _ hn _ (by omega)] at hEq2
              change α * 3 + β * 3 = y_star at hEq2
              linarith
            · by_cases hi2 : iv = 2
              · have hn : (iv + 1) % (outerN ++ tailN).length = 3 := by
                  rw [hLenN, hi2]; exact Nat.mod_eq_of_lt (by omega)
                rw [hGetIdx _ hi2 hiv (by omega), hGetIdx _ hn _ (by omega)] at hEq1
                change α * (-3) + β * (-3) = 0 at hEq1
                linarith
              · have hVertBelow : ∀ (m : ℕ) (hm : m < (outerN ++ tailN).length),
                    m ≠ 1 → m ≠ 2 → ((outerN ++ tailN)[m]'hm).2 < y_star := by
                  intro m hm hm1 hm2
                  by_cases hm4 : m < 4
                  · rcases m with _ | _ | _ | _ | _ <;> try omega
                    · change (0 : ℝ) < y_star; linarith
                    · change (0 : ℝ) < y_star; linarith
                  · rw [List.getElem_append_right (by simp [outerN]; omega)]
                    exact (hQ_ystar _ (hTailN_memQ _ (List.getElem_mem _))).2
                have ha_lt := hVertBelow iv hiv hi1 hi2
                have hnext_ne1 : (iv + 1) % (outerN ++ tailN).length ≠ 1 := by
                  by_cases hlt : iv + 1 < (outerN ++ tailN).length
                  · rw [Nat.mod_eq_of_lt hlt]; omega
                  · rw [show iv + 1 = (outerN ++ tailN).length by omega, Nat.mod_self]; omega
                have hnext_ne2 : (iv + 1) % (outerN ++ tailN).length ≠ 2 := by
                  by_cases hlt : iv + 1 < (outerN ++ tailN).length
                  · rw [Nat.mod_eq_of_lt hlt]; omega
                  · rw [show iv + 1 = (outerN ++ tailN).length by omega, Nat.mod_self]; omega
                have hb_lt := hVertBelow _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hiv))
                  hnext_ne1 hnext_ne2
                rcases eq_or_lt_of_le hα with rfl | hα_pos
                · simp only [zero_mul, zero_add] at hαβ hEq2
                  rw [hαβ, one_mul] at hEq2; linarith
                · nlinarith
        · have hw0 : wRay (relSqRegionPoly Q d_max 0) x_N = 0 :=
            hwRayZeroBelow Q x_N (fun p hp => (hQ_ystar p hp).2)
          have hw1 : wRay (relSqRegionPoly Q d_max 1) x_N = 0 := by
            rw [hR1_eq]
            refine hwRayZeroBelow _ x_N (fun p hp => ?_)
            rcases List.mem_append.mp hp with hpO | hpT
            · simp only [outerS, List.mem_cons, List.not_mem_nil, or_false] at hpO
              rcases hpO with rfl | rfl | rfl | rfl <;> dsimp [x_N] <;> linarith
            · exact (hQ_ystar p (hTailS_memQ p hpT)).2
          have hwSq : wRay (squareLoop2D 3) x_N = 1 :=
            hWind.2.2.2.2.2 3 (by norm_num) x_N (by dsimp [x_N]; norm_num)
              (by dsimp [x_N]; rw [abs_of_pos (by linarith)]; exact hy_hi)
          have hT := hTele x_N
          omega

    · 
      intro R tris hLen3 hInOpen0 hInClosed hOuterCov hTele hTri
      let D : Fin 3 → Set (ℝ × ℝ) := fun f => ⋃ t ∈ tris f, triHull2D t
      have hConvOpen : Convex ℝ {p : ℝ × ℝ | |p.1| < 3 ∧ |p.2| < 3} := by
        intro x hx y hy α β hα hβ hαβ
        rcases abs_lt.mp hx.1 with ⟨hx1a, hx1b⟩
        rcases abs_lt.mp hx.2 with ⟨hx2a, hx2b⟩
        rcases abs_lt.mp hy.1 with ⟨hy1a, hy1b⟩
        rcases abs_lt.mp hy.2 with ⟨hy2a, hy2b⟩
        change |α * x.1 + β * y.1| < 3 ∧ |α * x.2 + β * y.2| < 3
        rcases eq_or_lt_of_le hα with rfl | hα_pos
        · simp only [zero_add] at hαβ
          rw [hαβ]
          exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        · exact ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
            abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩
      have hConvClosed : Convex ℝ (closedSquare2 3) := by
        intro x hx y hy α β hα hβ hαβ
        rcases abs_le.mp hx.1 with ⟨hx1a, hx1b⟩
        rcases abs_le.mp hx.2 with ⟨hx2a, hx2b⟩
        rcases abs_le.mp hy.1 with ⟨hy1a, hy1b⟩
        rcases abs_le.mp hy.2 with ⟨hy2a, hy2b⟩
        change |α * x.1 + β * y.1| ≤ 3 ∧ |α * x.2 + β * y.2| ≤ 3
        exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

      have hSegClosedEmpty : ∀ u v : ℝ × ℝ,
          IsClosed (segment ℝ u v) ∧ interior (segment ℝ u v) = ∅ := by
        intro u v
        refine ⟨by rw [← closure_openSegment]; exact isClosed_closure, ?_⟩
        rw [Set.eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
        have hSub : Metric.ball z ε ⊆ segment ℝ u v := Set.Subset.trans hBall interior_subset
        by_cases huv : u = v
        · subst huv
          rw [segment_same] at hSub
          have hz_eq : z = u := hSub (Metric.mem_ball_self hε)
          let z' : ℝ × ℝ := (z.1 + ε / 2, z.2)
          have hz'_ball : z' ∈ Metric.ball z ε := by
            rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            simp only [z', add_sub_cancel_left, sub_self, abs_zero, abs_of_pos (half_pos hε)]
            exact max_lt (by linarith) hε
          have hz'_eq : z' = u := hSub hz'_ball
          have h1 : z'.1 = z.1 := by rw [hz'_eq, hz_eq]
          dsimp [z'] at h1
          linarith
        · let dx : ℝ := v.1 - u.1
          let dy : ℝ := v.2 - u.2
          have hsq_pos : 0 < dx ^ 2 + dy ^ 2 := by
            by_contra hle
            have hdx0 : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
            have hdy0 : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
            exact huv (Prod.ext (by dsimp [dx] at hdx0; linarith) (by dsimp [dy] at hdy0; linarith))
          have hLine : ∀ w ∈ segment ℝ u v, dy * (w.1 - u.1) - dx * (w.2 - u.2) = 0 := by
            rintro w ⟨α, β, _, _, hαβ, rfl⟩
            have hβ : β = 1 - α := by linarith
            subst hβ
            dsimp [dx, dy]
            ring
          have hz_line := hLine z (hSub (Metric.mem_ball_self hε))
          let denom : ℝ := 2 * (|dy| + |dx| + 1)
          have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
          let δ : ℝ := ε / denom
          have hδ_pos : 0 < δ := div_pos hε hdenom_pos
          let z' : ℝ × ℝ := (z.1 + δ * dy, z.2 - δ * dx)
          have hz'_ball : z' ∈ Metric.ball z ε := by
            rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            have h1 : |z'.1 - z.1| < ε := by
              rw [show z'.1 - z.1 = δ * dy by dsimp [z']; ring, abs_mul, abs_of_pos hδ_pos]
              dsimp [δ, denom]
              rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom_pos]
              nlinarith [abs_nonneg dy, abs_nonneg dx]
            have h2 : |z'.2 - z.2| < ε := by
              rw [show z'.2 - z.2 = -(δ * dx) by dsimp [z']; ring, abs_neg, abs_mul, abs_of_pos hδ_pos]
              dsimp [δ, denom]
              rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom_pos]
              nlinarith [abs_nonneg dy, abs_nonneg dx]
            exact max_lt h1 h2
          have hz'_line := hLine z' (hSub hz'_ball)
          have hDiff : dy * (z'.1 - u.1) - dx * (z'.2 - u.2) =
              (dy * (z.1 - u.1) - dx * (z.2 - u.2)) + δ * (dx ^ 2 + dy ^ 2) := by
            dsimp [z']; ring
          rw [hz_line, zero_add] at hDiff
          nlinarith

      have hAvoidSegs : ∀ (segs : List (Set (ℝ × ℝ))),
          (∀ S ∈ segs, IsClosed S ∧ interior S = ∅) →
          ∀ (V : Set (ℝ × ℝ)), IsOpen V → V.Nonempty →
          ∃ y ∈ V, ∀ S ∈ segs, y ∉ S := by
        intro segs hSegs
        induction segs with
        | nil =>
          intro V _ ⟨y, hy⟩
          exact ⟨y, hy, by simp⟩
        | cons S₀ rest ih =>
          intro V hV_open hV_ne
          obtain ⟨hCl₀, hInt₀⟩ := hSegs S₀ List.mem_cons_self
          have hNotSub : ¬ (V ⊆ S₀) := by
            intro hSub
            obtain ⟨x₀, hx₀⟩ := hV_ne
            have hx_int : x₀ ∈ interior S₀ := interior_maximal hSub hV_open hx₀
            rw [hInt₀] at hx_int
            exact hx_int
          obtain ⟨x₁, hx₁V, hx₁S₀⟩ := Set.not_subset.mp hNotSub
          obtain ⟨y, ⟨hyV, hyNotS₀⟩, hyRest⟩ :=
            ih (fun S hS => hSegs S (List.mem_cons_of_mem S₀ hS))
              (V \ S₀) (hV_open.sdiff hCl₀) ⟨x₁, hx₁V, hx₁S₀⟩
          exact ⟨y, hyV, fun S hS => by
            rcases List.mem_cons.mp hS with rfl | hS_rest
            · exact hyNotS₀
            · exact hyRest S hS_rest⟩

      refine ⟨?_, ?_, ?_⟩
      · refine Set.iUnion₂_subset (fun t ht => ?_)
        obtain ⟨h1, h2, h3, _⟩ := (hTri 0).2.1 t ht
        refine convexHull_min ?_ hConvOpen
        rintro p (rfl | rfl | rfl)
        · exact hInOpen0 _ h1
        · exact hInOpen0 _ h2
        · exact hInOpen0 _ h3
      · refine Set.Subset.antisymm ?_ ?_
        · refine Set.iUnion_subset (fun f => Set.iUnion₂_subset (fun t ht => ?_))
          obtain ⟨h1, h2, h3, _⟩ := (hTri f).2.1 t ht
          refine convexHull_min ?_ hConvClosed
          rintro p (rfl | rfl | rfl)
          · exact hInClosed f _ h1
          · exact hInClosed f _ h2
          · exact hInClosed f _ h3
        · intro x hx
          by_cases hbdry : |x.1| = 3 ∨ |x.2| = 3
          · rcases hOuterCov x hx hbdry with hx1 | hx2
            · exact Set.mem_iUnion.mpr ⟨1, (hTri 1).2.2.2.1 hx1⟩
            · exact Set.mem_iUnion.mpr ⟨2, (hTri 2).2.2.2.1 hx2⟩
          · push_neg at hbdry
            have hx1_lt : |x.1| < 3 := lt_of_le_of_ne hx.1 hbdry.1
            have hx2_lt : |x.2| < 3 := lt_of_le_of_ne hx.2 hbdry.2
            by_cases hOnEdge : ∃ f : Fin 3, x ∈ polyEdgeSet2D (R f)
            · rcases hOnEdge with ⟨f, hxf⟩
              exact Set.mem_iUnion.mpr ⟨f, (hTri f).2.2.2.1 hxf⟩
            · push_neg at hOnEdge
              have hwSq : wRay (squareLoop2D 3) x = 1 :=
                hWind.2.2.2.2.2 3 (by norm_num) x hx1_lt hx2_lt
              have hSum := (hTele x).trans hwSq
              have hw0 := (hTri 0).2.2.2.2.2 rfl x
              have hw1 := (hTri 1).2.2.2.2.2 rfl x
              have hw2 := (hTri 2).2.2.2.2.2 rfl x
              have hEx1 : ∃ f : Fin 3, wRay (R f) x = 1 := by
                rcases hw0 with h0 | h0 <;> rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
                · omega
                · exact ⟨2, h2⟩
                · exact ⟨1, h1⟩
                · exact ⟨1, h1⟩
                · exact ⟨0, h0⟩
                · exact ⟨0, h0⟩
                · exact ⟨0, h0⟩
                · exact ⟨0, h0⟩
              rcases hEx1 with ⟨f, hwf⟩
              exact Set.mem_iUnion.mpr ⟨f, ((hTri f).2.2.2.2.1 x (hOnEdge f)).1.mpr hwf⟩
      · have hHalf : ∀ f g : Fin 3, f ≠ g → ∀ p, p ∈ D f → p ∈ D g → p ∈ polyEdgeSet2D (R f) := by
          intro f g hfg p hpf hpg
          by_contra hp_nf
          have hwf_p : wRay (R f) p = 1 := ((hTri f).2.2.2.2.1 p hp_nf).1.mp hpf
          obtain ⟨r_f, hr_f, _, hConst_f⟩ := hBallConst (R f) (hLen3 f) p hp_nf
          rcases Set.mem_iUnion₂.mp hpg with ⟨⟨a, b, c⟩, ht_g, hp_tri⟩
          obtain ⟨ha_mem, hb_mem, hc_mem, hΔ_raw⟩ := (hTri g).2.1 (a, b, c) ht_g
          have ha_sq := hInClosed g a ha_mem
          have hb_sq := hInClosed g b hb_mem
          have hc_sq := hInClosed g c hc_mem
          let Δ : ℝ := det2D (b - a) (c - a)
          have hΔ : 0 < Δ := by dsimp [Δ]; simpa using hΔ_raw
          let N₀ : ℝ × ℝ → ℝ := fun q => det2D (c - b) (q - b)
          let N₁ : ℝ × ℝ → ℝ := fun q => det2D (a - c) (q - c)
          let N₂ : ℝ × ℝ → ℝ := fun q => det2D (b - a) (q - a)
          let S_open : Set (ℝ × ℝ) := {q | 0 < N₀ q ∧ 0 < N₁ q ∧ 0 < N₂ q}
          have hCont0 : Continuous N₀ := by
            unfold N₀ det2D
            exact (continuous_const.mul (continuous_snd.sub continuous_const)).sub
              (continuous_const.mul (continuous_fst.sub continuous_const))
          have hCont1 : Continuous N₁ := by
            unfold N₁ det2D
            exact (continuous_const.mul (continuous_snd.sub continuous_const)).sub
              (continuous_const.mul (continuous_fst.sub continuous_const))
          have hCont2 : Continuous N₂ := by
            unfold N₂ det2D
            exact (continuous_const.mul (continuous_snd.sub continuous_const)).sub
              (continuous_const.mul (continuous_fst.sub continuous_const))
          have hOpen_S : IsOpen S_open :=
            (isOpen_lt continuous_const hCont0).inter
              ((isOpen_lt continuous_const hCont1).inter (isOpen_lt continuous_const hCont2))
          have hNSum : ∀ q : ℝ × ℝ, N₀ q + N₁ q + N₂ q = Δ := by
            intro q; dsimp [N₀, N₁, N₂, Δ, det2D]; ring
          have hNBary : ∀ q : ℝ × ℝ,
              (N₀ q / Δ) • a + (N₁ q / Δ) • b + (N₂ q / Δ) • c = q := by
            intro q
            have hne : Δ ≠ 0 := ne_of_gt hΔ
            have h1 : N₀ q * a.1 + N₁ q * b.1 + N₂ q * c.1 = q.1 * Δ := by
              dsimp [N₀, N₁, N₂, Δ, det2D]; ring
            have h2 : N₀ q * a.2 + N₁ q * b.2 + N₂ q * c.2 = q.2 * Δ := by
              dsimp [N₀, N₁, N₂, Δ, det2D]; ring
            refine Prod.ext ?_ ?_
            · change (N₀ q / Δ) * a.1 + (N₁ q / Δ) * b.1 + (N₂ q / Δ) * c.1 = q.1
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
                ← add_div, ← add_div, h1, mul_div_cancel_right₀ _ hne]
            · change (N₀ q / Δ) * a.2 + (N₁ q / Δ) * b.2 + (N₂ q / Δ) * c.2 = q.2
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
                ← add_div, ← add_div, h2, mul_div_cancel_right₀ _ hne]
          have hS_props : ∀ q ∈ S_open, q ∈ triHull2D (a, b, c) ∧ |q.1| < 3 ∧ |q.2| < 3 := by
            rintro q ⟨h0q, h1q, h2q⟩
            let w₀ := N₀ q / Δ
            let w₁ := N₁ q / Δ
            let w₂ := N₂ q / Δ
            have hw₀ : 0 < w₀ := div_pos h0q hΔ
            have hw₁ : 0 < w₁ := div_pos h1q hΔ
            have hw₂ : 0 < w₂ := div_pos h2q hΔ
            have hw_sum : w₀ + w₁ + w₂ = 1 := by
              dsimp [w₀, w₁, w₂]
              rw [← add_div, ← add_div, hNSum q, div_self (ne_of_gt hΔ)]
            have hw_eq : w₀ • a + w₁ • b + w₂ • c = q := hNBary q
            have hq_hull : q ∈ triHull2D (a, b, c) := by
              let s := w₁ + w₂
              have hs_pos : 0 < s := by dsimp [s]; linarith
              have ha_in : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
              have hb_in : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
              have hc_in : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
              let m_bc := (w₁ / s) • b + (w₂ / s) • c
              have hm_in : m_bc ∈ triHull2D (a, b, c) :=
                (convex_convexHull ℝ _ ) hb_in hc_in (le_of_lt (div_pos hw₁ hs_pos))
                  (le_of_lt (div_pos hw₂ hs_pos))
                  (by rw [← add_div, div_self (ne_of_gt hs_pos)])
              have hq_comb : q = w₀ • a + s • m_bc := by
                rw [← hw_eq]
                have hs_ne : s ≠ 0 := ne_of_gt hs_pos
                ext <;> dsimp [m_bc] <;> field_simp [hs_ne] <;> ring
              rw [hq_comb]
              exact (convex_convexHull ℝ _) ha_in hm_in (le_of_lt hw₀) (le_of_lt hs_pos)
                (by dsimp [s]; linarith)
            rcases abs_le.mp ha_sq.1 with ⟨ha1_lo, ha1_hi⟩
            rcases abs_le.mp hb_sq.1 with ⟨hb1_lo, hb1_hi⟩
            rcases abs_le.mp hc_sq.1 with ⟨hc1_lo, hc1_hi⟩
            rcases abs_le.mp ha_sq.2 with ⟨ha2_lo, ha2_hi⟩
            rcases abs_le.mp hb_sq.2 with ⟨hb2_lo, hb2_hi⟩
            rcases abs_le.mp hc_sq.2 with ⟨hc2_lo, hc2_hi⟩
            have hq1_eq : q.1 = w₀ * a.1 + w₁ * b.1 + w₂ * c.1 :=
              (congrArg Prod.fst hw_eq).symm
            have hq2_eq : q.2 = w₀ * a.2 + w₁ * b.2 + w₂ * c.2 :=
              (congrArg Prod.snd hw_eq).symm
            have hq1_lt : |q.1| < 3 := by
              rw [abs_lt]
              constructor
              · by_contra hle
                have ha_eq : a.1 = -3 := by nlinarith
                have hb_eq : b.1 = -3 := by nlinarith
                have hc_eq : c.1 = -3 := by nlinarith
                have hΔ0 : Δ = 0 := by dsimp [Δ, det2D]; rw [ha_eq, hb_eq, hc_eq]; ring
                linarith
              · by_contra hge
                have ha_eq : a.1 = 3 := by nlinarith
                have hb_eq : b.1 = 3 := by nlinarith
                have hc_eq : c.1 = 3 := by nlinarith
                have hΔ0 : Δ = 0 := by dsimp [Δ, det2D]; rw [ha_eq, hb_eq, hc_eq]; ring
                linarith
            have hq2_lt : |q.2| < 3 := by
              rw [abs_lt]
              constructor
              · by_contra hle
                have ha_eq : a.2 = -3 := by nlinarith
                have hb_eq : b.2 = -3 := by nlinarith
                have hc_eq : c.2 = -3 := by nlinarith
                have hΔ0 : Δ = 0 := by dsimp [Δ, det2D]; rw [ha_eq, hb_eq, hc_eq]; ring
                linarith
              · by_contra hge
                have ha_eq : a.2 = 3 := by nlinarith
                have hb_eq : b.2 = 3 := by nlinarith
                have hc_eq : c.2 = 3 := by nlinarith
                have hΔ0 : Δ = 0 := by dsimp [Δ, det2D]; rw [ha_eq, hb_eq, hc_eq]; ring
                linarith
            exact ⟨hq_hull, hq1_lt, hq2_lt⟩

          have hNp : 0 ≤ N₀ p ∧ 0 ≤ N₁ p ∧ 0 ≤ N₂ p := by
            have h0_sub : triHull2D (a, b, c) ⊆ {q | 0 ≤ N₀ q} := by
              refine convexHull_min ?_ ?_
              · intro q hq
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
                rcases hq with hqa | hqb | hqc
                · rw [hqa]; change 0 ≤ N₀ a; have : N₀ a = Δ := by dsimp [N₀, Δ, det2D]; ring
                  linarith
                · rw [hqb]; change 0 ≤ N₀ b; have : N₀ b = 0 := by dsimp [N₀, det2D]; ring
                  linarith
                · rw [hqc]; change 0 ≤ N₀ c; have : N₀ c = 0 := by dsimp [N₀, det2D]; ring
                  linarith
              · intro x hx y hy α β hα hβ hαβ
                change 0 ≤ N₀ x at hx; change 0 ≤ N₀ y at hy
                have haff : N₀ (α • x + β • y) = α * N₀ x + β * N₀ y := by
                  have hβ' : β = 1 - α := by linarith
                  subst hβ'; dsimp [N₀, det2D]; ring
                change 0 ≤ N₀ (α • x + β • y)
                rw [haff]; nlinarith
            have h1_sub : triHull2D (a, b, c) ⊆ {q | 0 ≤ N₁ q} := by
              refine convexHull_min ?_ ?_
              · intro q hq
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
                rcases hq with hqa | hqb | hqc
                · rw [hqa]; change 0 ≤ N₁ a; have : N₁ a = 0 := by dsimp [N₁, det2D]; ring
                  linarith
                · rw [hqb]; change 0 ≤ N₁ b; have : N₁ b = Δ := by dsimp [N₁, Δ, det2D]; ring
                  linarith
                · rw [hqc]; change 0 ≤ N₁ c; have : N₁ c = 0 := by dsimp [N₁, det2D]; ring
                  linarith
              · intro x hx y hy α β hα hβ hαβ
                change 0 ≤ N₁ x at hx; change 0 ≤ N₁ y at hy
                have haff : N₁ (α • x + β • y) = α * N₁ x + β * N₁ y := by
                  have hβ' : β = 1 - α := by linarith
                  subst hβ'; dsimp [N₁, det2D]; ring
                change 0 ≤ N₁ (α • x + β • y)
                rw [haff]; nlinarith
            have h2_sub : triHull2D (a, b, c) ⊆ {q | 0 ≤ N₂ q} := by
              refine convexHull_min ?_ ?_
              · intro q hq
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
                rcases hq with hqa | hqb | hqc
                · rw [hqa]; change 0 ≤ N₂ a; have : N₂ a = 0 := by dsimp [N₂, det2D]; ring
                  linarith
                · rw [hqb]; change 0 ≤ N₂ b; have : N₂ b = 0 := by dsimp [N₂, det2D]; ring
                  linarith
                · rw [hqc]; change 0 ≤ N₂ c; have : N₂ c = Δ := rfl
                  linarith
              · intro x hx y hy α β hα hβ hαβ
                change 0 ≤ N₂ x at hx; change 0 ≤ N₂ y at hy
                have haff : N₂ (α • x + β • y) = α * N₂ x + β * N₂ y := by
                  have hβ' : β = 1 - α := by linarith
                  subst hβ'; dsimp [N₂, det2D]; ring
                change 0 ≤ N₂ (α • x + β • y)
                rw [haff]; nlinarith
            exact ⟨h0_sub hp_tri, h1_sub hp_tri, h2_sub hp_tri⟩

          let b_g : ℝ × ℝ := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
          let denom_b : ℝ := 4 * (|b_g.1 - p.1| + |b_g.2 - p.2| + 1)
          have hdenom_b : 0 < denom_b := by dsimp [denom_b]; positivity
          let θ : ℝ := min (1 / 2) (r_f / denom_b)
          have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hr_f hdenom_b)
          have hθ_le1 : θ ≤ 1 / 2 := min_le_left _ _
          have hθ_le2 : θ ≤ r_f / denom_b := min_le_right _ _
          let y₀ : ℝ × ℝ := (1 - θ) • p + θ • b_g
          have hy₀_ball : y₀ ∈ Metric.ball p r_f := by
            rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            have hθ_mul : θ * denom_b ≤ r_f := (le_div_iff₀ hdenom_b).mp hθ_le2
            have h1 : |y₀.1 - p.1| < r_f := by
              rw [show y₀.1 - p.1 = θ * (b_g.1 - p.1) by dsimp [y₀]; ring,
                abs_mul, abs_of_pos hθ_pos]
              dsimp [denom_b] at hθ_mul
              nlinarith [abs_nonneg (b_g.1 - p.1), abs_nonneg (b_g.2 - p.2)]
            have h2 : |y₀.2 - p.2| < r_f := by
              rw [show y₀.2 - p.2 = θ * (b_g.2 - p.2) by dsimp [y₀]; ring,
                abs_mul, abs_of_pos hθ_pos]
              dsimp [denom_b] at hθ_mul
              nlinarith [abs_nonneg (b_g.1 - p.1), abs_nonneg (b_g.2 - p.2)]
            exact max_lt h1 h2
          have hy₀_S : y₀ ∈ S_open := by
            have hN0_y : N₀ y₀ = (1 - θ) * N₀ p + θ * (Δ / 3) := by
              dsimp [y₀, b_g, N₀, Δ, det2D]; ring
            have hN1_y : N₁ y₀ = (1 - θ) * N₁ p + θ * (Δ / 3) := by
              dsimp [y₀, b_g, N₁, Δ, det2D]; ring
            have hN2_y : N₂ y₀ = (1 - θ) * N₂ p + θ * (Δ / 3) := by
              dsimp [y₀, b_g, N₂, Δ, det2D]; ring
            refine ⟨by rw [hN0_y]; nlinarith [hNp.1],
                    by rw [hN1_y]; nlinarith [hNp.2.1],
                    by rw [hN2_y]; nlinarith [hNp.2.2]⟩

          let allSegs : List (Set (ℝ × ℝ)) :=
            ([0, 1, 2] : List (Fin 3)).flatMap (fun m =>
              (List.finRange (R m).length).map (fun i =>
                segment ℝ ((R m)[i.val]'i.isLt)
                  ((R m)[(i.val + 1) % (R m).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))))
          have hAllSegsProps : ∀ S ∈ allSegs, IsClosed S ∧ interior S = ∅ := by
            intro S hS
            rcases List.mem_flatMap.mp hS with ⟨m, _, hSm⟩
            rcases List.mem_map.mp hSm with ⟨i, _, rfl⟩
            exact hSegClosedEmpty _ _
          obtain ⟨y, ⟨hy_ball, hy_S⟩, hy_avoid⟩ :=
            hAvoidSegs allSegs hAllSegsProps (Metric.ball p r_f ∩ S_open)
              (Metric.isOpen_ball.inter hOpen_S) ⟨y₀, hy₀_ball, hy₀_S⟩
          have hy_off : ∀ m : Fin 3, y ∉ polyEdgeSet2D (R m) := by
            intro m hym
            rcases Set.mem_iUnion.mp hym with ⟨i, hi_seg⟩
            apply hy_avoid (segment ℝ ((R m)[i.val]'i.isLt)
              ((R m)[(i.val + 1) % (R m).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))
            · refine List.mem_flatMap.mpr ⟨m, ?_, ?_⟩
              · fin_cases m <;> simp
              · exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
            · exact hi_seg
          obtain ⟨hy_hull, hy1_lt, hy2_lt⟩ := hS_props y hy_S
          have hy_Dg : y ∈ D g := Set.mem_iUnion₂.mpr ⟨(a, b, c), ht_g, hy_hull⟩
          have hwf_y : wRay (R f) y = 1 := (hConst_f y hy_ball).trans hwf_p
          have hwg_y : wRay (R g) y = 1 := ((hTri g).2.2.2.2.1 y (hy_off g)).1.mp hy_Dg
          have hwSq_y : wRay (squareLoop2D 3) y = 1 :=
            hWind.2.2.2.2.2 3 (by norm_num) y hy1_lt hy2_lt
          have hSum_y := (hTele y).trans hwSq_y
          have hw0_y := (hTri 0).2.2.2.2.2 rfl y
          have hw1_y := (hTri 1).2.2.2.2.2 rfl y
          have hw2_y := (hTri 2).2.2.2.2.2 rfl y
          have hf_c : f = 0 ∨ f = 1 ∨ f = 2 := by fin_cases f <;> simp
          have hg_c : g = 0 ∨ g = 1 ∨ g = 2 := by fin_cases g <;> simp
          rcases hf_c with rfl | rfl | rfl <;> rcases hg_c with rfl | rfl | rfl <;>
            try exact hfg rfl
          all_goals
            rcases hw0_y with h0 | h0 <;> rcases hw1_y with h1 | h1 <;> rcases hw2_y with h2 | h2 <;>
              omega
        intro f g hfg p ⟨hpf, hpg⟩
        exact ⟨hHalf f g hfg p hpf hpg, hHalf g f hfg.symm p hpg hpf⟩

  refine ⟨?_, hPart12.2⟩
  intro Q d_max hM6 hd2 hdM hSimp hInSq hWit hSpan hMin hMax
  obtain ⟨hRegSimp, hOuterCov⟩ := hPart12.1 Q d_max hM6 hd2 hdM hSimp hInSq hSpan hMin hMax
  obtain ⟨hTele, hWitReg⟩ := hPart34.1 Q d_max hM6 hd2 hdM hInSq hWit
  refine ⟨fun f => ⟨(hRegSimp f).1, (hRegSimp f).2.1, (hRegSimp f).2.2, hWitReg f⟩, hTele, ?_⟩
  intro tris hTri
  exact hPart34.2 (relSqRegionPoly Q d_max) tris
    (fun f => (hRegSimp f).1) hInSq (fun f => (hRegSimp f).2.1) hOuterCov hTele hTri


theorem parabola_homeo_punctured_preconnected_and_tri_int (Q : List (ℝ × ℝ))
    (tris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ : ℝ × ℝ → ℝ × ℝ)
    (hLen : 3 ≤ Q.length)
    (hParab : ParabolaHomeoData Q tris uTris Φ) :
    ContinuousOn Φ (convexHull ℝ {p | p ∈ parabolaPoly Q.length}) ∧
    (∀ A : Set (ℝ × ℝ),
      (⋃ t ∈ tris, triHull2D t) ∩ A ⊆ polyEdgeSet2D Q →
      IsPreconnected ((⋃ t ∈ tris, triHull2D t) \ A) ∧
      ((⋃ t ∈ tris, triHull2D t) \ A).Nonempty) ∧
    (∀ k : Fin tris.length, ∀ hk : k.val < uTris.length,
      Φ '' triInt2D (uTris[k.val]'hk) = triInt2D (tris[k.val]'k.isLt) ∧
      Disjoint (triInt2D (tris[k.val]'k.isLt)) (polyEdgeSet2D Q)) :=
by
  rcases hParab with ⟨hLenU, hCovU, hTris, hUTris, hBij, hEdgeImg, hCellAff, _⟩
  let M : ℕ := Q.length
  let C : List (ℝ × ℝ) := parabolaPoly M
  let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
  let D : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
  change (⋃ u ∈ uTris, triHull2D u) = convC at hCovU

  
  have hAffSub : ∀ (a x y : ℝ × ℝ) {α β : ℝ}, α + β = 1 →
      (α • x + β • y) - a = α • (x - a) + β • (y - a) := by
    intro a x y α β hab
    ext
    · change α * x.1 + β * y.1 - a.1 = α * (x.1 - a.1) + β * (y.1 - a.1)
      calc α * x.1 + β * y.1 - a.1
          = α * x.1 + β * y.1 - (α + β) * a.1 := by rw [hab, one_mul]
        _ = α * (x.1 - a.1) + β * (y.1 - a.1) := by ring
    · change α * x.2 + β * y.2 - a.2 = α * (x.2 - a.2) + β * (y.2 - a.2)
      calc α * x.2 + β * y.2 - a.2
          = α * x.2 + β * y.2 - (α + β) * a.2 := by rw [hab, one_mul]
        _ = α * (x.2 - a.2) + β * (y.2 - a.2) := by ring

  have hDetAff : ∀ (u a x y : ℝ × ℝ) {α β : ℝ}, α + β = 1 →
      det2D u ((α • x + β • y) - a) = α * det2D u (x - a) + β * det2D u (y - a) := by
    intro u a x y α β hab
    rw [hAffSub a x y hab]
    dsimp [det2D]
    ring

  have hRadialPush : ∀ (r v : ℝ × ℝ) (ε : ℝ), 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ (1 + δ) • r + (-δ) • v ∈ Metric.ball r ε := by
    intro r v ε hε
    have hden_pos : 0 < ‖v - r‖ + 1 := by linarith [norm_nonneg (v - r)]
    let δ : ℝ := ε / (2 * (‖v - r‖ + 1))
    have hδ_pos : 0 < δ := div_pos hε (by linarith)
    refine ⟨δ, hδ_pos, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : ((1 + δ) • r + (-δ) • v) - r = -(δ • (v - r)) := by
      ext <;> dsimp <;> ring
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
    have hlt : δ * ‖v - r‖ < δ * (‖v - r‖ + 1) :=
      mul_lt_mul_of_pos_left (by linarith) hδ_pos
    have heq : δ * (‖v - r‖ + 1) = ε / 2 := by
      dsimp only [δ]
      field_simp [ne_of_gt hden_pos]
    linarith

  
  have hTriClosedAndInt : ∀ w : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (w.2.1 - w.1) (w.2.2 - w.1) →
      IsClosed (triHull2D w) ∧ triInt2D w = interior (triHull2D w) := by
    rintro ⟨a, b, c⟩ hΔ
    dsimp only at hΔ
    let Δ : ℝ := det2D (b - a) (c - a)
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
    let w₁ : ℝ × ℝ → ℝ := fun p => det2D (p - a) (c - a) / Δ
    let w₂ : ℝ × ℝ → ℝ := fun p => det2D (b - a) (p - a) / Δ
    let w₀ : ℝ × ℝ → ℝ := fun p => 1 - w₁ p - w₂ p
    have hCont₁ : Continuous w₁ := by
      dsimp only [w₁, det2D]
      exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const Δ
    have hCont₂ : Continuous w₂ := by
      dsimp only [w₂, det2D]
      exact ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))).div_const Δ
    have hCont₀ : Continuous w₀ := (continuous_const.sub hCont₁).sub hCont₂
    have hReconstruct : ∀ p : ℝ × ℝ, w₀ p • a + w₁ p • b + w₂ p • c = p := by
      intro p
      have hc1 : Δ * a.1 + det2D (p - a) (c - a) * (b.1 - a.1) +
          det2D (b - a) (p - a) * (c.1 - a.1) = Δ * p.1 := by
        dsimp [Δ, det2D]; ring
      have hc2 : Δ * a.2 + det2D (p - a) (c - a) * (b.2 - a.2) +
          det2D (b - a) (p - a) * (c.2 - a.2) = Δ * p.2 := by
        dsimp [Δ, det2D]; ring
      ext
      · change (1 - det2D (p - a) (c - a) / Δ - det2D (b - a) (p - a) / Δ) * a.1 +
          (det2D (p - a) (c - a) / Δ) * b.1 + (det2D (b - a) (p - a) / Δ) * c.1 = p.1
        apply mul_left_cancel₀ hΔ_ne
        calc Δ * ((1 - det2D (p - a) (c - a) / Δ - det2D (b - a) (p - a) / Δ) * a.1 +
              (det2D (p - a) (c - a) / Δ) * b.1 + (det2D (b - a) (p - a) / Δ) * c.1)
            = Δ * a.1 + (Δ * (det2D (p - a) (c - a) / Δ)) * (b.1 - a.1) +
              (Δ * (det2D (b - a) (p - a) / Δ)) * (c.1 - a.1) := by ring
          _ = Δ * a.1 + det2D (p - a) (c - a) * (b.1 - a.1) +
              det2D (b - a) (p - a) * (c.1 - a.1) := by
                rw [mul_div_cancel₀ _ hΔ_ne, mul_div_cancel₀ _ hΔ_ne]
          _ = Δ * p.1 := hc1
      · change (1 - det2D (p - a) (c - a) / Δ - det2D (b - a) (p - a) / Δ) * a.2 +
          (det2D (p - a) (c - a) / Δ) * b.2 + (det2D (b - a) (p - a) / Δ) * c.2 = p.2
        apply mul_left_cancel₀ hΔ_ne
        calc Δ * ((1 - det2D (p - a) (c - a) / Δ - det2D (b - a) (p - a) / Δ) * a.2 +
              (det2D (p - a) (c - a) / Δ) * b.2 + (det2D (b - a) (p - a) / Δ) * c.2)
            = Δ * a.2 + (Δ * (det2D (p - a) (c - a) / Δ)) * (b.2 - a.2) +
              (Δ * (det2D (b - a) (p - a) / Δ)) * (c.2 - a.2) := by ring
          _ = Δ * a.2 + det2D (p - a) (c - a) * (b.2 - a.2) +
              det2D (b - a) (p - a) * (c.2 - a.2) := by
                rw [mul_div_cancel₀ _ hΔ_ne, mul_div_cancel₀ _ hΔ_ne]
          _ = Δ * p.2 := hc2
    have hw₁_a : w₁ a = 0 := by dsimp [w₁, det2D]; ring
    have hw₂_a : w₂ a = 0 := by dsimp [w₂, det2D]; ring
    have hw₀_a : w₀ a = 1 := by dsimp [w₀]; rw [hw₁_a, hw₂_a]; ring
    have hw₁_b : w₁ b = 1 := by dsimp only [w₁]; exact div_self hΔ_ne
    have hw₂_b : w₂ b = 0 := by dsimp [w₂, det2D]; ring
    have hw₀_b : w₀ b = 0 := by dsimp [w₀]; rw [hw₁_b, hw₂_b]; ring
    have hw₁_c : w₁ c = 0 := by dsimp [w₁, det2D]; ring
    have hw₂_c : w₂ c = 1 := by dsimp only [w₂]; exact div_self hΔ_ne
    have hw₀_c : w₀ c = 0 := by dsimp [w₀]; rw [hw₁_c, hw₂_c]; ring
    have hw₁_aff : ∀ (x y : ℝ × ℝ) {α β : ℝ}, α + β = 1 →
        w₁ (α • x + β • y) = α * w₁ x + β * w₁ y := by
      intro x y α β hab
      dsimp only [w₁]; rw [hAffSub a x y hab]; dsimp [det2D]; ring
    have hw₂_aff : ∀ (x y : ℝ × ℝ) {α β : ℝ}, α + β = 1 →
        w₂ (α • x + β • y) = α * w₂ x + β * w₂ y := by
      intro x y α β hab
      dsimp only [w₂]; rw [hDetAff (b - a) a x y hab]; ring
    have hw₀_aff : ∀ (x y : ℝ × ℝ) {α β : ℝ}, α + β = 1 →
        w₀ (α • x + β • y) = α * w₀ x + β * w₀ y := by
      intro x y α β hab
      dsimp only [w₀]; rw [hw₁_aff x y hab, hw₂_aff x y hab]
      calc 1 - (α * w₁ x + β * w₁ y) - (α * w₂ x + β * w₂ y)
          = (α + β) - (α * w₁ x + β * w₁ y) - (α * w₂ x + β * w₂ y) := by rw [hab]
        _ = α * (1 - w₁ x - w₂ x) + β * (1 - w₁ y - w₂ y) := by ring
    have hHullChar : triHull2D (a, b, c) = {p | 0 ≤ w₀ p ∧ 0 ≤ w₁ p ∧ 0 ≤ w₂ p} := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · rintro p (rfl | rfl | rfl)
          · simp [hw₀_a, hw₁_a, hw₂_a]
          · simp [hw₀_b, hw₁_b, hw₂_b]
          · simp [hw₀_c, hw₁_c, hw₂_c]
        · intro x hx y hy α β hα hβ hab
          change 0 ≤ w₀ (α • x + β • y) ∧ 0 ≤ w₁ (α • x + β • y) ∧ 0 ≤ w₂ (α • x + β • y)
          rw [hw₀_aff x y hab, hw₁_aff x y hab, hw₂_aff x y hab]
          exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
            by nlinarith [hx.2.2, hy.2.2]⟩
      · rintro p ⟨h0, h1, h2⟩
        have ha_mem : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hb_mem : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hc_mem : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hConv : Convex ℝ (triHull2D (a, b, c)) := convex_convexHull ℝ _
        let s : ℝ := w₁ p + w₂ p
        have hs_nonneg : 0 ≤ s := by linarith
        have hw₀_s : w₀ p + s = 1 := by dsimp [w₀, s]; ring
        rcases eq_or_lt_of_le hs_nonneg with hs_zero | hs_pos
        · have hw1_z : w₁ p = 0 := by linarith
          have hw2_z : w₂ p = 0 := by linarith
          have hw0_o : w₀ p = 1 := by linarith
          have hp_eq : p = a := by
            have := (hReconstruct p).symm
            rw [hw0_o, hw1_z, hw2_z, one_smul, zero_smul, zero_smul, add_zero, add_zero] at this
            exact this
          rwa [hp_eq]
        · let q : ℝ × ℝ := (w₁ p / s) • b + (w₂ p / s) • c
          have hsum_q : w₁ p / s + w₂ p / s = 1 := by
            rw [← add_div]
            exact div_self (ne_of_gt hs_pos)
          have hq_mem : q ∈ triHull2D (a, b, c) :=
            hConv hb_mem hc_mem (div_nonneg h1 (le_of_lt hs_pos))
              (div_nonneg h2 (le_of_lt hs_pos)) hsum_q
          have hp_eq : w₀ p • a + s • q = p := by
            calc w₀ p • a + s • q
                = w₀ p • a + w₁ p • b + w₂ p • c := by
                    ext <;> dsimp only [q, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
                      Prod.snd_add, smul_eq_mul] <;> field_simp [ne_of_gt hs_pos] <;> ring
              _ = p := hReconstruct p
          rw [← hp_eq]
          exact hConv ha_mem hq_mem h0 (le_of_lt hs_pos) hw₀_s
    have hClosed : IsClosed (triHull2D (a, b, c)) := by
      rw [hHullChar]
      exact (isClosed_le continuous_const hCont₀).inter
        ((isClosed_le continuous_const hCont₁).inter (isClosed_le continuous_const hCont₂))
    have hIntChar : triInt2D (a, b, c) = {p | 0 < w₀ p ∧ 0 < w₁ p ∧ 0 ≤ w₂ p ∧ 0 < w₂ p} := by
      ext p
      simp only [triInt2D, triEdges2D, Set.mem_sdiff, hHullChar, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨⟨h0, h1, h2⟩, hnot⟩
        refine ⟨?_, ?_, h2, ?_⟩
        · rcases eq_or_lt_of_le h0 with h0_eq | h0_pos
          · exfalso
            refine hnot (Or.inl (Or.inr ⟨w₁ p, w₂ p, h1, h2, ?_, ?_⟩))
            · dsimp [w₀] at h0_eq; linarith
            · have := hReconstruct p
              rw [← h0_eq, zero_smul, zero_add] at this
              exact this
          · exact h0_pos
        · rcases eq_or_lt_of_le h1 with h1_eq | h1_pos
          · exfalso
            refine hnot (Or.inr ⟨w₂ p, w₀ p, h2, h0, ?_, ?_⟩)
            · dsimp [w₀] at h1_eq ⊢; linarith
            · have := hReconstruct p
              rw [← h1_eq, zero_smul, add_zero, add_comm] at this
              exact this
          · exact h1_pos
        · rcases eq_or_lt_of_le h2 with h2_eq | h2_pos
          · exfalso
            refine hnot (Or.inl (Or.inl ⟨w₀ p, w₁ p, h0, h1, ?_, ?_⟩))
            · dsimp [w₀] at h2_eq ⊢; linarith
            · have := hReconstruct p
              rw [← h2_eq, zero_smul, add_zero] at this
              exact this
          · exact h2_pos
      · rintro ⟨h0, h1, _, h2⟩
        refine ⟨⟨le_of_lt h0, le_of_lt h1, le_of_lt h2⟩, ?_⟩
        rintro ((⟨α, β, _, _, hab, rfl⟩ | ⟨α, β, _, _, hab, rfl⟩) | ⟨α, β, _, _, hab, rfl⟩)
        · have := hw₂_aff a b hab; rw [hw₂_a, hw₂_b] at this; linarith
        · have := hw₀_aff b c hab; rw [hw₀_b, hw₀_c] at this; linarith
        · have := hw₁_aff c a hab; rw [hw₁_c, hw₁_a] at this; linarith
    have hIntChar' : triInt2D (a, b, c) = {p | 0 < w₀ p ∧ 0 < w₁ p ∧ 0 < w₂ p} := by
      rw [hIntChar]
      ext p
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨h0, h1, _, h2⟩ => ⟨h0, h1, h2⟩,
        fun ⟨h0, h1, h2⟩ => ⟨h0, h1, le_of_lt h2, h2⟩⟩
    refine ⟨hClosed, Set.Subset.antisymm ?_ ?_⟩
    · have hOpen : IsOpen (triInt2D (a, b, c)) := by
        rw [hIntChar']
        exact (isOpen_lt continuous_const hCont₀).inter
          ((isOpen_lt continuous_const hCont₁).inter (isOpen_lt continuous_const hCont₂))
      exact interior_maximal Set.sdiff_subset hOpen
    · intro p hp
      have hp_hull : p ∈ triHull2D (a, b, c) := interior_subset hp
      rw [hHullChar] at hp_hull
      rcases hp_hull with ⟨h0, h1, h2⟩
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
      rw [hIntChar']
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨δ, hδ, hpδ⟩ := hRadialPush p a ε hε
        have hmem := hBall hpδ; rw [hHullChar] at hmem
        have hlin := hw₀_aff p a (by ring : (1 + δ) + (-δ) = 1)
        rw [hw₀_a] at hlin
        nlinarith [hmem.1]
      · obtain ⟨δ, hδ, hpδ⟩ := hRadialPush p b ε hε
        have hmem := hBall hpδ; rw [hHullChar] at hmem
        have hlin := hw₁_aff p b (by ring : (1 + δ) + (-δ) = 1)
        rw [hw₁_b] at hlin
        nlinarith [hmem.2.1]
      · obtain ⟨δ, hδ, hpδ⟩ := hRadialPush p c ε hε
        have hmem := hBall hpδ; rw [hHullChar] at hmem
        have hlin := hw₂_aff p c (by ring : (1 + δ) + (-δ) = 1)
        rw [hw₂_c] at hlin
        nlinarith [hmem.2.2]

  
  have hCovFin : convC = ⋃ k : Fin tris.length,
      triHull2D (uTris[k.val]'(by rw [hLenU]; exact k.isLt)) := by
    rw [← hCovU]
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, hp⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      exact ⟨⟨i, by rw [← hLenU]; exact hi⟩, hp⟩
    · rintro ⟨k, hp⟩
      exact ⟨_, List.getElem_mem _, hp⟩

  have hContΦ : ContinuousOn Φ convC := by
    rw [continuousOn_iff_isClosed]
    intro F hF
    refine ⟨Φ ⁻¹' F ∩ convC, ?_, by rw [Set.inter_assoc, Set.inter_self]⟩
    have hEqUnion : Φ ⁻¹' F ∩ convC =
        ⋃ k : Fin tris.length,
          (Φ ⁻¹' F ∩ triHull2D (uTris[k.val]'(by rw [hLenU]; exact k.isLt))) := by
      rw [hCovFin, Set.inter_iUnion]
    rw [hEqUnion]
    refine isClosed_iUnion_of_finite fun k => ?_
    have hk : k.val < uTris.length := by rw [hLenU]; exact k.isLt
    let u := uTris[k.val]'hk
    obtain ⟨_, m00, m01, m10, m11, b0, b1, _, hEqAff⟩ := hCellAff k hk
    let β : ℝ × ℝ → ℝ × ℝ := fun p => (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)
    have hContβ : Continuous β := by
      dsimp only [β]
      exact (((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd)).add continuous_const).prodMk
        (((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).add continuous_const)
    have hInterEq : Φ ⁻¹' F ∩ triHull2D u = β ⁻¹' F ∩ triHull2D u := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      exact and_congr_left fun hp => by rw [hEqAff p hp]
    rw [hInterEq]
    exact (hF.preimage hContβ).inter (hTriClosedAndInt u (hUTris u (List.getElem_mem _))).1

  
  let c_bar : ℝ × ℝ := (1, 5 / 3)
  have hCLen : C.length = M := by simp [C, parabolaPoly]
  have hc_bar_conv : c_bar ∈ convC := by
    have h0 : 0 < C.length := by omega
    have h1 : 1 < C.length := by omega
    have h2 : 2 < C.length := by omega
    have hv0 : ((0 : ℝ), (0 : ℝ)) ∈ convC := by
      have hmem : C[0]'h0 ∈ ({p : ℝ × ℝ | p ∈ C} : Set (ℝ × ℝ)) := List.getElem_mem _
      have heq : C[0]'h0 = (0, 0) := by simp [C, parabolaPoly]
      exact subset_convexHull ℝ _ (heq ▸ hmem)
    have hv1 : ((1 : ℝ), (1 : ℝ)) ∈ convC := by
      have hmem : C[1]'h1 ∈ ({p : ℝ × ℝ | p ∈ C} : Set (ℝ × ℝ)) := List.getElem_mem _
      have heq : C[1]'h1 = (1, 1) := by simp [C, parabolaPoly]
      exact subset_convexHull ℝ _ (heq ▸ hmem)
    have hv2 : ((2 : ℝ), (4 : ℝ)) ∈ convC := by
      have hmem : C[2]'h2 ∈ ({p : ℝ × ℝ | p ∈ C} : Set (ℝ × ℝ)) := List.getElem_mem _
      have heq : C[2]'h2 = (2, 4) := by simp [C, parabolaPoly]; norm_num
      exact subset_convexHull ℝ _ (heq ▸ hmem)
    have hConvC : Convex ℝ convC := convex_convexHull ℝ _
    let m12 : ℝ × ℝ := (3 / 2, 5 / 2)
    have hm12 : m12 ∈ convC := by
      have heq : (1 / 2 : ℝ) • ((1 : ℝ), (1 : ℝ)) + (1 / 2 : ℝ) • ((2 : ℝ), (4 : ℝ)) = m12 := by
        ext <;> dsimp [m12] <;> norm_num
      rw [← heq]
      exact hConvC hv1 hv2 (by norm_num) (by norm_num) (by norm_num)
    have heq_bar : (1 / 3 : ℝ) • ((0 : ℝ), (0 : ℝ)) + (2 / 3 : ℝ) • m12 = c_bar := by
      ext <;> dsimp [c_bar, m12] <;> norm_num
    rw [← heq_bar]
    exact hConvC hv0 hm12 (by norm_num) (by norm_num) (by norm_num)

  have hEdgeSubConvC : polyEdgeSet2D C ⊆ convC := by
    intro p hp
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hp
    obtain ⟨i, hpi⟩ := hp
    have ha_mem : C[i.val]'i.isLt ∈ ({q : ℝ × ℝ | q ∈ C} : Set (ℝ × ℝ)) := List.getElem_mem _
    have hb_mem : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) ∈
        ({q : ℝ × ℝ | q ∈ C} : Set (ℝ × ℝ)) := List.getElem_mem _
    exact segment_subset_convexHull ha_mem hb_mem hpi

  have hGetC : ∀ (m : ℕ) (hm : m < C.length), C[m]'hm = ((m : ℝ), (m : ℝ) ^ 2) := by
    intro m hm
    simp [C, parabolaPoly]

  have hEdgePos : ∀ i : Fin C.length,
      let a_i := C[i.val]'i.isLt
      let b_i := C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      (∀ z ∈ convC, 0 ≤ det2D (b_i - a_i) (z - a_i)) ∧
      0 < det2D (b_i - a_i) (c_bar - a_i) := by
    intro i a_i b_i
    have ha_eq : a_i = ((i.val : ℝ), (i.val : ℝ) ^ 2) := hGetC i.val i.isLt
    have hi_M : i.val < M := by omega
    have hHalfConv : Convex ℝ {z : ℝ × ℝ | 0 ≤ det2D (b_i - a_i) (z - a_i)} := by
      intro x hx y hy α β hα hβ hab
      change 0 ≤ det2D (b_i - a_i) ((α • x + β • y) - a_i)
      rw [hDetAff (b_i - a_i) a_i x y hab]
      have hx' : 0 ≤ det2D (b_i - a_i) (x - a_i) := hx
      have hy' : 0 ≤ det2D (b_i - a_i) (y - a_i) := hy
      nlinarith
    by_cases hi_lt : i.val + 1 < M
    · have hi_lt' : i.val + 1 < C.length := by omega
      have hmod : (i.val + 1) % C.length = i.val + 1 := Nat.mod_eq_of_lt hi_lt'
      have hb_eq : b_i = (((i.val : ℝ) + 1), ((i.val : ℝ) + 1) ^ 2) := by
        calc b_i
            = ((((i.val + 1) % C.length : ℕ) : ℝ),
               (((i.val + 1) % C.length : ℕ) : ℝ) ^ 2) := hGetC _ _
          _ = (((i.val : ℝ) + 1), ((i.val : ℝ) + 1) ^ 2) := by simp [hmod]
      constructor
      · refine convexHull_min ?_ hHalfConv
        intro p hp
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hp
        have hm_eq : C[m]'hm = ((m : ℝ), (m : ℝ) ^ 2) := hGetC m hm
        change 0 ≤ det2D (b_i - a_i) (C[m]'hm - a_i)
        rw [hm_eq, ha_eq, hb_eq]
        have hpoly : det2D (((i.val : ℝ) + 1, ((i.val : ℝ) + 1) ^ 2) - ((i.val : ℝ), (i.val : ℝ) ^ 2))
            (((m : ℝ), (m : ℝ) ^ 2) - ((i.val : ℝ), (i.val : ℝ) ^ 2)) =
            ((m : ℝ) - (i.val : ℝ)) * ((m : ℝ) - ((i.val : ℝ) + 1)) := by
          dsimp [det2D]; ring
        rw [hpoly]
        by_cases hmi : m ≤ i.val
        · have hle : (m : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr hmi
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · have hge : (i.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : i.val + 1 ≤ m)
          exact mul_nonneg (by linarith) (by linarith)
      · rw [ha_eq, hb_eq]
        have hpoly : det2D (((i.val : ℝ) + 1, ((i.val : ℝ) + 1) ^ 2) - ((i.val : ℝ), (i.val : ℝ) ^ 2))
            (c_bar - ((i.val : ℝ), (i.val : ℝ) ^ 2)) =
            ((i.val : ℝ) - 1 / 2) ^ 2 + 5 / 12 := by
          dsimp [c_bar, det2D]; ring
        rw [hpoly]
        nlinarith [sq_nonneg ((i.val : ℝ) - 1 / 2)]
    · have hi_eq' : i.val + 1 = C.length := by omega
      have hmod : (i.val + 1) % C.length = 0 := by rw [hi_eq', Nat.mod_self]
      have hb_eq : b_i = (0, 0) := by
        calc b_i
            = ((((i.val + 1) % C.length : ℕ) : ℝ),
               (((i.val + 1) % C.length : ℕ) : ℝ) ^ 2) := hGetC _ _
          _ = (0, 0) := by simp [hmod]
      have hi_ge2 : (2 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast (by omega : 2 ≤ i.val)
      constructor
      · refine convexHull_min ?_ hHalfConv
        intro p hp
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hp
        have hm_le : (m : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr (by omega)
        have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hm_eq : C[m]'hm = ((m : ℝ), (m : ℝ) ^ 2) := hGetC m hm
        change 0 ≤ det2D (b_i - a_i) (C[m]'hm - a_i)
        rw [hm_eq, ha_eq, hb_eq]
        have hpoly : det2D (((0 : ℝ), (0 : ℝ)) - ((i.val : ℝ), (i.val : ℝ) ^ 2))
            (((m : ℝ), (m : ℝ) ^ 2) - ((i.val : ℝ), (i.val : ℝ) ^ 2)) =
            (i.val : ℝ) * (m : ℝ) * ((i.val : ℝ) - (m : ℝ)) := by
          dsimp [det2D]; ring
        rw [hpoly]
        exact mul_nonneg (mul_nonneg (by linarith) hm_nonneg) (by linarith)
      · rw [ha_eq, hb_eq]
        have hpoly : det2D (((0 : ℝ), (0 : ℝ)) - ((i.val : ℝ), (i.val : ℝ) ^ 2))
            (c_bar - ((i.val : ℝ), (i.val : ℝ) ^ 2)) =
            (i.val : ℝ) * ((i.val : ℝ) - 5 / 3) := by
          dsimp [c_bar, det2D]; ring
        rw [hpoly]
        nlinarith

  have hEdgeZero : ∀ (i : Fin C.length),
      let a_i := C[i.val]'i.isLt
      let b_i := C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      ∀ p ∈ segment ℝ a_i b_i, det2D (b_i - a_i) (p - a_i) = 0 := by
    intro i a_i b_i p hp
    rcases hp with ⟨α, β, _, _, hab, rfl⟩
    rw [hDetAff (b_i - a_i) a_i a_i b_i hab]
    dsimp [det2D]; ring

  have hRayAvoid : ∀ z ∈ convC, ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
      (1 - θ) • c_bar + θ • z ∈ convC ∧ (1 - θ) • c_bar + θ • z ∉ polyEdgeSet2D C := by
    intro z hz θ hθ0 hθ1
    refine ⟨convex_convexHull ℝ _ hc_bar_conv hz (by linarith) hθ0 (by ring), ?_⟩
    intro hmem
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hmem
    obtain ⟨i, hseg⟩ := hmem
    have hzero := hEdgeZero i _ hseg
    have hpos_i := hEdgePos i
    dsimp only at hzero hpos_i
    rw [hDetAff _ _ c_bar z (by ring : (1 - θ) + θ = 1)] at hzero
    have h1 : 0 ≤ det2D _ (z - _) := hpos_i.1 z hz
    have h2 : 0 < det2D _ (c_bar - _) := hpos_i.2
    nlinarith

  have hDisjIntC : Disjoint (interior convC) (polyEdgeSet2D C) := by
    rw [Set.disjoint_left]
    intro r hr_int hr_edge
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hr_edge
    obtain ⟨i, hseg⟩ := hr_edge
    have hzero := hEdgeZero i r hseg
    have hpos_i := hEdgePos i
    dsimp only at hzero hpos_i
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hr_int)
    obtain ⟨δ, hδ, hrδ⟩ := hRadialPush r c_bar ε hε
    have hge : 0 ≤ det2D _ (((1 + δ) • r + (-δ) • c_bar) - _) := hpos_i.1 _ (hBall hrδ)
    rw [hDetAff _ _ r c_bar (by ring : (1 + δ) + (-δ) = 1), hzero] at hge
    have h2 : 0 < det2D _ (c_bar - _) := hpos_i.2
    nlinarith

  
  have hPuncPreconn : ∀ A : Set (ℝ × ℝ),
      D ∩ A ⊆ polyEdgeSet2D Q →
      IsPreconnected (D \ A) ∧ (D \ A).Nonempty := by
    intro A hA
    let S : Set (ℝ × ℝ) := {c ∈ convC | Φ c ∈ A}
    have hS_sub : S ⊆ polyEdgeSet2D C := by
      rintro c ⟨hc_conv, hc_A⟩
      have hΦc_edge : Φ c ∈ Φ '' polyEdgeSet2D C := by
        rw [hEdgeImg]
        exact hA ⟨hBij.mapsTo hc_conv, hc_A⟩
      obtain ⟨e, he_edge, he_eq⟩ := hΦc_edge
      have he_conv : e ∈ convC := hEdgeSubConvC he_edge
      have hec : e = c := hBij.injOn he_conv hc_conv he_eq
      rwa [← hec]
    have hc_bar_diff : c_bar ∈ convC \ S := by
      refine ⟨hc_bar_conv, fun hcS => ?_⟩
      have h0 := (hRayAvoid c_bar hc_bar_conv 0 le_rfl zero_lt_one).2
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
      exact h0 (hS_sub hcS)
    have hSegSub : ∀ z ∈ convC \ S, segment ℝ c_bar z ⊆ convC \ S := by
      rintro z ⟨hz_conv, hz_notS⟩ p ⟨α, β, hα, hβ, hab, rfl⟩
      have hα_eq : α = 1 - β := by linarith
      rw [hα_eq]
      rcases lt_or_eq_of_le (by linarith : β ≤ 1) with hβ_lt | rfl
      · obtain ⟨hp_conv, hp_notEdge⟩ := hRayAvoid z hz_conv β hβ hβ_lt
        exact ⟨hp_conv, fun hpS => hp_notEdge (hS_sub hpS)⟩
      · simp only [sub_self, zero_smul, one_smul, zero_add]
        exact ⟨hz_conv, hz_notS⟩
    have hPreconnCS : IsPreconnected (convC \ S) := by
      refine isPreconnected_of_forall_pair fun x hx y hy => ?_
      refine ⟨segment ℝ c_bar x ∪ segment ℝ c_bar y,
        Set.union_subset (hSegSub x hx) (hSegSub y hy),
        Or.inl (right_mem_segment ℝ c_bar x),
        Or.inr (right_mem_segment ℝ c_bar y), ?_⟩
      exact (convex_segment c_bar x).isPreconnected.union c_bar
        (left_mem_segment ℝ c_bar x) (left_mem_segment ℝ c_bar y)
        (convex_segment c_bar y).isPreconnected
    have hImgDiff : Φ '' (convC \ S) = D \ A := by
      ext y
      constructor
      · rintro ⟨c, ⟨hc_conv, hc_notS⟩, rfl⟩
        exact ⟨hBij.mapsTo hc_conv, fun hA_mem => hc_notS ⟨hc_conv, hA_mem⟩⟩
      · rintro ⟨hyD, hy_notA⟩
        obtain ⟨c, hc_conv, rfl⟩ := hBij.surjOn hyD
        exact ⟨c, ⟨hc_conv, fun hcS => hy_notA hcS.2⟩, rfl⟩
    rw [← hImgDiff]
    exact ⟨hPreconnCS.image Φ (hContΦ.mono Set.sdiff_subset),
      ⟨Φ c_bar, Set.mem_image_of_mem Φ hc_bar_diff⟩⟩

  
  have hTriIntProps : ∀ k : Fin tris.length, ∀ hk : k.val < uTris.length,
      Φ '' triInt2D (uTris[k.val]'hk) = triInt2D (tris[k.val]'k.isLt) ∧
      Disjoint (triInt2D (tris[k.val]'k.isLt)) (polyEdgeSet2D Q) := by
    intro k hk
    let u := uTris[k.val]'hk
    let t := tris[k.val]'k.isLt
    have hu_mem : u ∈ uTris := List.getElem_mem _
    have ht_mem : t ∈ tris := List.getElem_mem _
    have hu_int : triInt2D u = interior (triHull2D u) :=
      (hTriClosedAndInt u (hUTris u hu_mem)).2
    have ht_int : triInt2D t = interior (triHull2D t) :=
      (hTriClosedAndInt t (hTris t ht_mem).2.2.2).2
    obtain ⟨hImgHull, m00, m01, m10, m11, b0, b1, hDetPos, hEqAff⟩ := hCellAff k hk
    let detM : ℝ := m00 * m11 - m01 * m10
    have hDetNe : detM ≠ 0 := ne_of_gt hDetPos
    let β : ℝ × ℝ → ℝ × ℝ := fun p =>
      (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)
    let β_inv : ℝ × ℝ → ℝ × ℝ := fun y =>
      ((m11 * (y.1 - b0) - m01 * (y.2 - b1)) / detM,
       (-m10 * (y.1 - b0) + m00 * (y.2 - b1)) / detM)
    have hContβ : Continuous β := by
      dsimp only [β]
      exact (((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd)).add continuous_const).prodMk
        (((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).add continuous_const)
    have hContβ_inv : Continuous β_inv := by
      dsimp only [β_inv]
      exact (((continuous_const.mul (continuous_fst.sub continuous_const)).sub
        (continuous_const.mul (continuous_snd.sub continuous_const))).div_const detM).prodMk
        (((continuous_const.mul (continuous_fst.sub continuous_const)).add
          (continuous_const.mul (continuous_snd.sub continuous_const))).div_const detM)
    let β_homeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := {
      toFun := β
      invFun := β_inv
      left_inv := fun p => by
        ext <;> dsimp only [β_inv, β] <;> field_simp [hDetNe] <;> dsimp only [detM] <;> ring
      right_inv := fun y => by
        ext <;> dsimp only [β_inv, β] <;> field_simp [hDetNe] <;> dsimp only [detM] <;> ring
      continuous_toFun := hContβ
      continuous_invFun := hContβ_inv
    }
    have hEqOnHull : Set.EqOn Φ β_homeo (triHull2D u) := fun p hp => hEqAff p hp
    have hβ_hull : β_homeo '' triHull2D u = triHull2D t := by
      rw [← hEqOnHull.image_eq, hImgHull]
    have hImgInt : Φ '' triInt2D u = triInt2D t := by
      calc Φ '' triInt2D u
          = Φ '' interior (triHull2D u) := by rw [hu_int]
        _ = β_homeo '' interior (triHull2D u) := (hEqOnHull.mono interior_subset).image_eq
        _ = interior (β_homeo '' triHull2D u) := β_homeo.image_interior (triHull2D u)
        _ = interior (triHull2D t) := by rw [hβ_hull]
        _ = triInt2D t := ht_int.symm
    refine ⟨hImgInt, ?_⟩
    have hu_sub_conv : triHull2D u ⊆ convC := by
      rw [← hCovU]
      exact Set.subset_biUnion_of_mem hu_mem
    have hu_int_sub : triInt2D u ⊆ interior convC := by
      rw [hu_int]
      exact interior_mono hu_sub_conv
    rw [Set.disjoint_left]
    intro y hy_int hy_edge
    rw [← hImgInt] at hy_int
    rw [← hEdgeImg] at hy_edge
    obtain ⟨p, hp_u, rfl⟩ := hy_int
    obtain ⟨q, hq_edge, hq_eq⟩ := hy_edge
    have hp_intC : p ∈ interior convC := hu_int_sub hp_u
    have hp_conv : p ∈ convC := interior_subset hp_intC
    have hq_conv : q ∈ convC := hEdgeSubConvC hq_edge
    have hqp : q = p := hBij.injOn hq_conv hp_conv hq_eq
    rw [hqp] at hq_edge
    exact Set.disjoint_left.mp hDisjIntC hp_intC hq_edge

  exact ⟨hContΦ, hPuncPreconn, hTriIntProps⟩


theorem paste_three_parabola_regions_to_good_cells (Q₁ Q₂ : Fin 3 → List (ℝ × ℝ))
    (tris₁ uTris₁ tris₂ uTris₂ : Fin 3 → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ₁ Φ₂ : Fin 3 → (ℝ × ℝ → ℝ × ℝ))
    (skel : List (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))))
    (hSkelNe : ∀ e ∈ skel, e.1.1 ≠ e.1.2 ∧ e.2.1 ≠ e.2.2)
    (hSkelEnd : ∀ e₁ ∈ skel, ∀ e₂ ∈ skel,
      (e₁.1.1 = e₂.1.1 ↔ e₁.2.1 = e₂.2.1) ∧
      (e₁.1.1 = e₂.1.2 ↔ e₁.2.1 = e₂.2.2) ∧
      (e₁.1.2 = e₂.1.1 ↔ e₁.2.2 = e₂.2.1) ∧
      (e₁.1.2 = e₂.1.2 ↔ e₁.2.2 = e₂.2.2))
    (hSkelOpen₁ : ∀ e₁ ∈ skel, ∀ e₂ ∈ skel, ∀ p ∈ openSegment ℝ e₁.1.1 e₁.1.2,
      p ∉ ({e₂.1.1, e₂.1.2} : Set (ℝ × ℝ)) ∧
      (p ∈ openSegment ℝ e₂.1.1 e₂.1.2 →
        (e₁ = e₂ ∨ (e₁.1 = (e₂.1.2, e₂.1.1) ∧ e₁.2 = (e₂.2.2, e₂.2.1)))))
    (hSkelOpen₂ : ∀ e₁ ∈ skel, ∀ e₂ ∈ skel, ∀ p ∈ openSegment ℝ e₁.2.1 e₁.2.2,
      p ∉ ({e₂.2.1, e₂.2.2} : Set (ℝ × ℝ)) ∧
      (p ∈ openSegment ℝ e₂.2.1 e₂.2.2 →
        (e₁ = e₂ ∨ (e₁.1 = (e₂.1.2, e₂.1.1) ∧ e₁.2 = (e₂.2.2, e₂.2.1)))))
    (hRegs : ∀ f : Fin 3,
      ∃ hlen : (Q₁ f).length = (Q₂ f).length,
        PolyTriangulationData (Q₁ f) 1 (tris₁ f) ∧
        PolyTriangulationData (Q₂ f) 1 (tris₂ f) ∧
        ParabolaHomeoData (Q₁ f) (tris₁ f) (uTris₁ f) (Φ₁ f) ∧
        ParabolaHomeoData (Q₂ f) (tris₂ f) (uTris₂ f) (Φ₂ f) ∧
        (∀ t ∈ tris₁ f, Disjoint (triInt2D t) (polyEdgeSet2D (Q₁ f))) ∧
        (∀ k : Fin (tris₂ f).length, ∀ hk : k.val < (uTris₂ f).length,
          Φ₂ f '' triInt2D ((uTris₂ f)[k.val]'hk) = triInt2D ((tris₂ f)[k.val]'k.isLt)) ∧
        ∀ i : Fin (Q₁ f).length,
          let i1 := (i.val + 1) % (Q₁ f).length
          let a₁ := (Q₁ f)[i.val]'i.isLt
          let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
          let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
          (((a₁, b₁), (a₂, b₂)) ∈ skel ∨ ((b₁, a₁), (b₂, a₂)) ∈ skel))
    (hCov₁ : (⋃ f : Fin 3, ⋃ t ∈ tris₁ f, triHull2D t) = closedSquare2 3)
    (hCov₂ : (⋃ f : Fin 3, ⋃ t ∈ tris₂ f, triHull2D t) = closedSquare2 3)
    (hDisj₁ : ∀ f g : Fin 3, f ≠ g →
      (⋃ t ∈ tris₁ f, triHull2D t) ∩ (⋃ t ∈ tris₁ g, triHull2D t) ⊆
        polyEdgeSet2D (Q₁ f) ∩ polyEdgeSet2D (Q₁ g))
    (hDisj₂ : ∀ f g : Fin 3, f ≠ g →
      (⋃ t ∈ tris₂ f, triHull2D t) ∩ (⋃ t ∈ tris₂ g, triHull2D t) ⊆
        polyEdgeSet2D (Q₂ f) ∩ polyEdgeSet2D (Q₂ g)) :
    ∃ (Ψ_2D : ℝ × ℝ → ℝ × ℝ) (goodCells : List BdryChartCell2D),
      ContinuousOn Ψ_2D (closedSquare2 3) ∧
      Set.BijOn Ψ_2D (closedSquare2 3) (closedSquare2 3) ∧
      Ψ_2D '' (⋃ t ∈ tris₁ 0, triHull2D t) = (⋃ t ∈ tris₂ 0, triHull2D t) ∧
      (∀ f : Fin 3, ∀ i : Fin (Q₁ f).length, ∀ hlen : (Q₁ f).length = (Q₂ f).length,
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let i1 := (i.val + 1) % (Q₁ f).length
        Ψ_2D ((1 - α) • (Q₁ f)[i.val]'i.isLt +
            α • (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          (1 - α) • (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen) +
            α • (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)) ∧
      (∀ c ∈ goodCells,
        (interior (bdryChartHalfPlaneSet c.halfPlanes)).Nonempty ∧
        0 < bdryChartCellDet c ∧
        ∀ p ∈ bdryChartHalfPlaneSet c.halfPlanes, Ψ_2D p = bdryChartCellEval c p) ∧
      (∀ i j : Fin goodCells.length, i ≠ j →
        Disjoint (interior (bdryChartHalfPlaneSet goodCells[i].halfPlanes))
          (interior (bdryChartHalfPlaneSet goodCells[j].halfPlanes))) ∧
      (⋃ c ∈ goodCells, bdryChartHalfPlaneSet c.halfPlanes) = closedSquare2 3 :=
by
  classical
  
  
  
  let triHP : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → List ((ℝ × ℝ) × ℝ) := fun t =>
    let a := t.1
    let b := t.2.1
    let c := t.2.2
    [((b.2 - a.2, -(b.1 - a.1)), (b.2 - a.2) * a.1 - (b.1 - a.1) * a.2),
     ((c.2 - b.2, -(c.1 - b.1)), (c.2 - b.2) * b.1 - (c.1 - b.1) * b.2),
     ((a.2 - c.2, -(a.1 - c.1)), (a.2 - c.2) * c.1 - (a.1 - c.1) * c.2)]

  have hClosedHP : ∀ H : List ((ℝ × ℝ) × ℝ), IsClosed (bdryChartHalfPlaneSet H) := by
    intro H
    have hEq : bdryChartHalfPlaneSet H =
        ⋂ h ∈ H, {p : ℝ × ℝ | h.1.1 * p.1 + h.1.2 * p.2 ≤ h.2} := by
      ext p
      simp [bdryChartHalfPlaneSet]
    rw [hEq]
    exact isClosed_biInter fun h _ =>
      isClosed_le
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
        continuous_const

  have hAppendHP : ∀ H₁ H₂ : List ((ℝ × ℝ) × ℝ),
      bdryChartHalfPlaneSet (H₁ ++ H₂) =
        bdryChartHalfPlaneSet H₁ ∩ bdryChartHalfPlaneSet H₂ := by
    intro H₁ H₂
    ext p
    simp [bdryChartHalfPlaneSet, or_imp, forall_and]

  have hPairwiseFin : ∀ {α : Type} {F : α → Set (ℝ × ℝ)} {L : List α},
      List.Pairwise (fun x y => Disjoint (F x) (F y)) L →
      ∀ i j : Fin L.length, i ≠ j → Disjoint (F (L[i.val]'i.isLt)) (F (L[j.val]'j.isLt)) := by
    intro α F L hPair i j hij
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact List.pairwise_iff_getElem.mp hPair i.val j.val i.isLt j.isLt hlt
    · exact absurd (Fin.ext heq) hij
    · exact (List.pairwise_iff_getElem.mp hPair j.val i.val j.isLt i.isLt hgt).symm

  have hTriHPIff : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      p ∈ bdryChartHalfPlaneSet (triHP t) ↔
        0 ≤ det2D (t.2.1 - t.1) (p - t.1) ∧
        0 ≤ det2D (t.2.2 - t.2.1) (p - t.2.1) ∧
        0 ≤ det2D (t.1 - t.2.2) (p - t.2.2) := by
    intro t p
    change (∀ h ∈ triHP t, h.1.1 * p.1 + h.1.2 * p.2 ≤ h.2) ↔ _
    dsimp only [triHP, det2D]
    simp only [List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Prod.fst_sub, Prod.snd_sub]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linarith, by linarith, by linarith⟩

  have hTriHullEqHP : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      triHull2D t = bdryChartHalfPlaneSet (triHP t) := by
    intro t hD
    refine Set.Subset.antisymm ?_ ?_
    · refine convexHull_min ?_ ?_
      · intro p hp
        rw [hTriHPIff]
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at hD ⊢
        rcases hp with rfl | rfl | rfl
        · exact ⟨by linarith, by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith, by linarith⟩
      · intro x hx y hy u v hu hv huv h hh
        have hx' := hx h hh
        have hy' := hy h hh
        calc h.1.1 * (u • x + v • y).1 + h.1.2 * (u • x + v • y).2
            = u * (h.1.1 * x.1 + h.1.2 * x.2) + v * (h.1.1 * y.1 + h.1.2 * y.2) := by
              simp; ring
          _ ≤ u * h.2 + v * h.2 :=
              add_le_add (mul_le_mul_of_nonneg_left hx' hu) (mul_le_mul_of_nonneg_left hy' hv)
          _ = (u + v) * h.2 := by ring
          _ = h.2 := by rw [huv, one_mul]
    · intro p hp
      obtain ⟨hN2, hN0, hN1⟩ := (hTriHPIff t p).mp hp
      let a := t.1
      let b := t.2.1
      let c := t.2.2
      let D := det2D (b - a) (c - a)
      have hD_pos : 0 < D := hD
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      let w0 : ℝ := det2D (c - b) (p - b) / D
      let w1 : ℝ := det2D (a - c) (p - c) / D
      let w2 : ℝ := det2D (b - a) (p - a) / D
      have hw0 : 0 ≤ w0 := div_nonneg hN0 (le_of_lt hD_pos)
      have hw1 : 0 ≤ w1 := div_nonneg hN1 (le_of_lt hD_pos)
      have hw2 : 0 ≤ w2 := div_nonneg hN2 (le_of_lt hD_pos)
      have hw_sum : w0 + w1 + w2 = 1 := by
        dsimp only [w0, w1, w2]
        rw [← add_div, ← add_div, div_eq_one_iff_eq hD_ne]
        dsimp only [D, det2D, Prod.fst_sub, Prod.snd_sub]
        ring
      have hp_comb : w0 • a + w1 • b + w2 • c = p := by
        ext <;> dsimp only [w0, w1, w2,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
            ← add_div, ← add_div, div_eq_iff hD_ne] <;>
          dsimp only [D, det2D, Prod.fst_sub, Prod.snd_sub] <;> ring
      have ha_mem : a ∈ triHull2D t := subset_convexHull ℝ _ (by simp [a])
      have hb_mem : b ∈ triHull2D t := subset_convexHull ℝ _ (by simp [b])
      have hc_mem : c ∈ triHull2D t := subset_convexHull ℝ _ (by simp [c])
      have hConv : Convex ℝ (triHull2D t) := convex_convexHull ℝ _
      rcases eq_or_lt_of_le (add_nonneg hw1 hw2) with h12_zero | h12_pos
      · have hw1_0 : w1 = 0 := by linarith
        have hw2_0 : w2 = 0 := by linarith
        have hw0_1 : w0 = 1 := by linarith
        rw [← hp_comb, hw0_1, hw1_0, hw2_0]
        simpa using ha_mem
      · let q : ℝ × ℝ := (w1 / (w1 + w2)) • b + (w2 / (w1 + w2)) • c
        have hq_mem : q ∈ triHull2D t :=
          hConv hb_mem hc_mem
            (div_nonneg hw1 (le_of_lt h12_pos))
            (div_nonneg hw2 (le_of_lt h12_pos))
            (by field_simp [ne_of_gt h12_pos])
        have hp_q : w0 • a + (w1 + w2) • q = p := by
          rw [← hp_comb]
          dsimp only [q]
          ext <;> simp <;> field_simp [ne_of_gt h12_pos] <;> ring
        rw [← hp_q]
        exact hConv ha_mem hq_mem hw0 (le_of_lt h12_pos) (by linarith)

  have hTriIntIff : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      ∀ p : ℝ × ℝ,
        p ∈ triInt2D t ↔
          0 < det2D (t.2.1 - t.1) (p - t.1) ∧
          0 < det2D (t.2.2 - t.2.1) (p - t.2.1) ∧
          0 < det2D (t.1 - t.2.2) (p - t.2.2) := by
    intro t hD p
    constructor
    · rintro ⟨hp_hull, hp_not_edge⟩
      rw [hTriHullEqHP t hD, hTriHPIff] at hp_hull
      rcases hp_hull with ⟨hN2, hN0, hN1⟩
      let a := t.1
      let b := t.2.1
      let c := t.2.2
      let D := det2D (b - a) (c - a)
      have hD_ne : D ≠ 0 := ne_of_gt hD
      let w0 : ℝ := det2D (c - b) (p - b) / D
      let w1 : ℝ := det2D (a - c) (p - c) / D
      let w2 : ℝ := det2D (b - a) (p - a) / D
      have hw0 : 0 ≤ w0 := div_nonneg hN0 (le_of_lt hD)
      have hw1 : 0 ≤ w1 := div_nonneg hN1 (le_of_lt hD)
      have hw2 : 0 ≤ w2 := div_nonneg hN2 (le_of_lt hD)
      have hw_sum : w0 + w1 + w2 = 1 := by
        dsimp only [w0, w1, w2]
        rw [← add_div, ← add_div, div_eq_one_iff_eq hD_ne]
        dsimp only [D, det2D, Prod.fst_sub, Prod.snd_sub]
        ring
      have hp_comb : w0 • a + w1 • b + w2 • c = p := by
        ext <;> dsimp only [w0, w1, w2,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
            ← add_div, ← add_div, div_eq_iff hD_ne] <;>
          dsimp only [D, det2D, Prod.fst_sub, Prod.snd_sub] <;> ring
      refine ⟨?_, ?_, ?_⟩
      · rcases eq_or_lt_of_le hN2 with h0 | hpos
        · exfalso
          have hw2_0 : w2 = 0 := by dsimp [w2]; rw [← h0, zero_div]
          have hseg : p ∈ segment ℝ a b :=
            ⟨w0, w1, hw0, hw1, by linarith, by rw [← hp_comb, hw2_0]; simp⟩
          exact hp_not_edge (Or.inl (Or.inl hseg))
        · exact hpos
      · rcases eq_or_lt_of_le hN0 with h0 | hpos
        · exfalso
          have hw0_0 : w0 = 0 := by dsimp [w0]; rw [← h0, zero_div]
          have hseg : p ∈ segment ℝ b c :=
            ⟨w1, w2, hw1, hw2, by linarith, by rw [← hp_comb, hw0_0]; simp⟩
          exact hp_not_edge (Or.inl (Or.inr hseg))
        · exact hpos
      · rcases eq_or_lt_of_le hN1 with h0 | hpos
        · exfalso
          have hw1_0 : w1 = 0 := by dsimp [w1]; rw [← h0, zero_div]
          have hseg : p ∈ segment ℝ c a :=
            ⟨w2, w0, hw2, hw0, by linarith,
              by rw [← hp_comb, hw1_0]; ext <;> simp <;> ring⟩
          exact hp_not_edge (Or.inr hseg)
        · exact hpos
    · rintro ⟨hN2, hN0, hN1⟩
      refine ⟨?_, ?_⟩
      · rw [hTriHullEqHP t hD, hTriHPIff]
        exact ⟨le_of_lt hN2, le_of_lt hN0, le_of_lt hN1⟩
      · rintro ((⟨u, v, _, _, huv, rfl⟩ | ⟨u, v, _, _, huv, rfl⟩) | ⟨u, v, _, _, huv, rfl⟩)
        · have hu : u = 1 - v := by linarith
          have h0 : det2D (t.2.1 - t.1) ((u • t.1 + v • t.2.1) - t.1) = 0 := by
            rw [hu]; dsimp [det2D]; ring
          linarith
        · have hu : u = 1 - v := by linarith
          have h0 : det2D (t.2.2 - t.2.1) ((u • t.2.1 + v • t.2.2) - t.2.1) = 0 := by
            rw [hu]; dsimp [det2D]; ring
          linarith
        · have hu : u = 1 - v := by linarith
          have h0 : det2D (t.1 - t.2.2) ((u • t.2.2 + v • t.1) - t.2.2) = 0 := by
            rw [hu]; dsimp [det2D]; ring
          linarith

  have hBallStrictDet : ∀ (x y p : ℝ × ℝ) (ε : ℝ),
      x ≠ y → 0 < ε →
      (∀ q ∈ Metric.ball p ε, 0 ≤ det2D (y - x) (q - x)) →
      0 < det2D (y - x) (p - x) := by
    intro x y p ε hxy hε hBall
    let ν : ℝ × ℝ := (y.2 - x.2, -(y.1 - x.1))
    have hS_pos : 0 < (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 := by
      by_contra hnot
      have hle : (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 ≤ 0 := not_lt.mp hnot
      have h1 : y.1 - x.1 = 0 := by nlinarith [sq_nonneg (y.1 - x.1), sq_nonneg (y.2 - x.2)]
      have h2 : y.2 - x.2 = 0 := by nlinarith [sq_nonneg (y.1 - x.1), sq_nonneg (y.2 - x.2)]
      exact hxy (Prod.ext (by linarith) (by linarith))
    let Mν : ℝ := |ν.1| + |ν.2| + 1
    have hMν_pos : 0 < Mν := by dsimp [Mν]; linarith [abs_nonneg ν.1, abs_nonneg ν.2]
    let δ : ℝ := ε / (2 * Mν)
    have hδ_pos : 0 < δ := div_pos hε (by linarith)
    have hδM : δ * Mν = ε / 2 := by
      dsimp [δ]
      field_simp [ne_of_gt hMν_pos]
    have hInBall : p + δ • ν ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq]
        dsimp
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ_pos]
        nlinarith [abs_nonneg ν.1, abs_nonneg ν.2]
      · rw [Real.dist_eq]
        dsimp
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ_pos]
        nlinarith [abs_nonneg ν.1, abs_nonneg ν.2]
    have hge := hBall (p + δ • ν) hInBall
    have hid : det2D (y - x) ((p + δ • ν) - x) =
        det2D (y - x) (p - x) - δ * ((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) := by
      dsimp [det2D, ν]
      ring
    have hδS : 0 < δ * ((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) := mul_pos hδ_pos hS_pos
    linarith

  have hIntEqTriInt : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      interior (triHull2D t) = triInt2D t := by
    intro t hD
    refine Set.Subset.antisymm ?_ ?_
    · intro p hp
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
      have hBallHP : ∀ q ∈ Metric.ball p ε,
          0 ≤ det2D (t.2.1 - t.1) (q - t.1) ∧
          0 ≤ det2D (t.2.2 - t.2.1) (q - t.2.1) ∧
          0 ≤ det2D (t.1 - t.2.2) (q - t.2.2) := by
        intro q hq
        exact (hTriHPIff t q).mp (hTriHullEqHP t hD ▸ interior_subset (hBall hq))
      have hab : t.1 ≠ t.2.1 := by
        intro h; rw [h] at hD; dsimp [det2D] at hD; linarith
      have hbc : t.2.1 ≠ t.2.2 := by
        intro h; rw [h] at hD; dsimp [det2D] at hD; linarith
      have hca : t.2.2 ≠ t.1 := by
        intro h; rw [h] at hD; dsimp [det2D] at hD; linarith
      exact (hTriIntIff t hD p).mpr
        ⟨hBallStrictDet t.1 t.2.1 p ε hab hε (fun q hq => (hBallHP q hq).1),
         hBallStrictDet t.2.1 t.2.2 p ε hbc hε (fun q hq => (hBallHP q hq).2.1),
         hBallStrictDet t.2.2 t.1 p ε hca hε (fun q hq => (hBallHP q hq).2.2)⟩
    · refine interior_maximal (fun p hp => hp.1) ?_
      have hEq : triInt2D t =
          {p : ℝ × ℝ | 0 < det2D (t.2.1 - t.1) (p - t.1)} ∩
          ({p : ℝ × ℝ | 0 < det2D (t.2.2 - t.2.1) (p - t.2.1)} ∩
           {p : ℝ × ℝ | 0 < det2D (t.1 - t.2.2) (p - t.2.2)}) := by
        ext p
        exact hTriIntIff t hD p
      rw [hEq]
      exact (isOpen_lt continuous_const (by dsimp [det2D]; fun_prop)).inter
        ((isOpen_lt continuous_const (by dsimp [det2D]; fun_prop)).inter
          (isOpen_lt continuous_const (by dsimp [det2D]; fun_prop)))

  have hClosIntTri : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      closure (interior (triHull2D t)) = triHull2D t := by
    intro t hD
    let m : ℝ × ℝ := (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2
    have hm_int : m ∈ interior (triHull2D t) := by
      rw [hIntEqTriInt t hD, hTriIntIff t hD]
      dsimp only [m, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hD ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
    have hClosed_t : IsClosed (triHull2D t) := by
      rw [hTriHullEqHP t hD]
      exact hClosedHP (triHP t)
    have hConv_t : Convex ℝ (triHull2D t) := convex_convexHull ℝ _
    rw [hConv_t.closure_interior_eq_closure_of_nonempty_interior ⟨m, hm_int⟩,
        hClosed_t.closure_eq]

  
  
  
  let D₁ : Fin 3 → Set (ℝ × ℝ) := fun f => ⋃ t ∈ tris₁ f, triHull2D t
  let D₂ : Fin 3 → Set (ℝ × ℝ) := fun f => ⋃ t ∈ tris₂ f, triHull2D t

  have hPerReg : ∀ f : Fin 3,
      ∃ (Ψ : ℝ × ℝ → ℝ × ℝ) (cells : List BdryChartCell2D)
        (hlen : (Q₁ f).length = (Q₂ f).length),
        (∀ t ∈ tris₁ f, closure (interior (triHull2D t)) = triHull2D t) ∧
        Set.BijOn Ψ (D₁ f) (D₂ f) ∧
        polyEdgeSet2D (Q₁ f) ⊆ D₁ f ∧
        (∀ p ∈ D₁ f, Ψ p ∈ polyEdgeSet2D (Q₂ f) → p ∈ polyEdgeSet2D (Q₁ f)) ∧
        (∀ i : Fin (Q₁ f).length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let i1 := (i.val + 1) % (Q₁ f).length
          let a₁ := (Q₁ f)[i.val]'i.isLt
          let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
          let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
          Ψ ((1 - α) • a₁ + α • b₁) = (1 - α) • a₂ + α • b₂) ∧
        (∀ i : Fin (Q₁ f).length,
          let i1 := (i.val + 1) % (Q₁ f).length
          let a₁ := (Q₁ f)[i.val]'i.isLt
          let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
          let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
          (((a₁, b₁), (a₂, b₂)) ∈ skel ∨ ((b₁, a₁), (b₂, a₂)) ∈ skel)) ∧
        (⋃ c ∈ cells, bdryChartHalfPlaneSet c.halfPlanes) = D₁ f ∧
        (∀ c ∈ cells, 0 < bdryChartCellDet c ∧
          (∀ p ∈ bdryChartHalfPlaneSet c.halfPlanes, Ψ p = bdryChartCellEval c p) ∧
          (∀ p ∈ interior (bdryChartHalfPlaneSet c.halfPlanes),
            ∃ t ∈ tris₁ f, p ∈ triInt2D t)) ∧
        List.Pairwise (fun c₁ c₂ =>
          Disjoint (interior (bdryChartHalfPlaneSet c₁.halfPlanes))
                   (interior (bdryChartHalfPlaneSet c₂.halfPlanes))) cells := by
    intro f
    obtain ⟨hlen, hTri₁, hTri₂, hParab₁, hParab₂, _, hTriInt₂, hInSkel⟩ := hRegs f
    let M := (Q₁ f).length
    let C := parabolaPoly M
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}
    have hC_eq : parabolaPoly (Q₂ f).length = C := by dsimp [C, M]; rw [hlen]
    obtain ⟨huLen₁, huCov₁, hDetTris₁, hDetU₁, hBij₁, hBdry₁, hAff₁, hEdgeAff₁⟩ := hParab₁
    obtain ⟨huLen₂, huCov₂, _, hDetU₂, hBij₂, hBdry₂, hAff₂, hEdgeAff₂⟩ := hParab₂
    rw [hC_eq] at huCov₂ hBij₂ hBdry₂
    let inv₁ : ℝ × ℝ → ℝ × ℝ := Function.invFunOn (Φ₁ f) convC
    let Ψ : ℝ × ℝ → ℝ × ℝ := fun p => Φ₂ f (inv₁ p)
    have hInv₁ : Set.InvOn inv₁ (Φ₁ f) convC (D₁ f) := hBij₁.invOn_invFunOn
    have hMaps_inv₁ : Set.MapsTo inv₁ (D₁ f) convC := by
      intro p hp
      rcases hBij₁.surjOn hp with ⟨c, hc, rfl⟩
      rw [hInv₁.1 hc]
      exact hc
    have hBij_inv₁ : Set.BijOn inv₁ (D₁ f) convC :=
      Set.InvOn.bijOn ⟨hInv₁.2, hInv₁.1⟩ hMaps_inv₁ hBij₁.mapsTo
    have hBij_Ψ : Set.BijOn Ψ (D₁ f) (D₂ f) := hBij₂.comp hBij_inv₁
    have hEdgeC_sub : polyEdgeSet2D C ⊆ convC := by
      intro p hp
      rcases Set.mem_iUnion.mp hp with ⟨i, hp_seg⟩
      have hConvC : Convex ℝ convC := convex_convexHull ℝ {q : ℝ × ℝ | q ∈ C}
      exact hConvC.segment_subset
        (subset_convexHull ℝ {q : ℝ × ℝ | q ∈ C} (List.getElem_mem _))
        (subset_convexHull ℝ {q : ℝ × ℝ | q ∈ C} (List.getElem_mem _)) hp_seg
    have hPullBdry : ∀ p ∈ D₁ f, Ψ p ∈ polyEdgeSet2D (Q₂ f) → p ∈ polyEdgeSet2D (Q₁ f) := by
      intro p hp hΨp
      rw [← hBdry₂] at hΨp
      rcases hΨp with ⟨c', hc'_edge, hc'_eq⟩
      have hc_eq : c' = inv₁ p :=
        hBij₂.injOn (hEdgeC_sub hc'_edge) (hMaps_inv₁ hp) hc'_eq
      rw [← hBdry₁, ← hInv₁.2 hp, ← hc_eq]
      exact Set.mem_image_of_mem _ hc'_edge
    have hΨ_edge : ∀ i : Fin (Q₁ f).length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let i1 := (i.val + 1) % (Q₁ f).length
        let a₁ := (Q₁ f)[i.val]'i.isLt
        let b₁ := (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let a₂ := (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
        let b₂ := (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
        Ψ ((1 - α) • a₁ + α • b₁) = (1 - α) • a₂ + α • b₂ := by
      intro i α hα
      dsimp only [Ψ]
      let j : ℕ := (i.val + 1) % M
      have hj : j < M := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      let ci : ℝ × ℝ := ((i.val : ℝ), (i.val : ℝ) ^ 2)
      let ci1 : ℝ × ℝ := ((j : ℝ), (j : ℝ) ^ 2)
      have hci_mem : ci ∈ convC :=
        subset_convexHull ℝ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have hci1_mem : ci1 ∈ convC :=
        subset_convexHull ℝ _ (List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩)
      have hcα_mem : (1 - α) • ci + α • ci1 ∈ convC :=
        (convex_convexHull ℝ _) hci_mem hci1_mem (by linarith [hα.2]) hα.1 (by ring)
      have h1 := hEdgeAff₁ i α hα
      rw [← h1, hInv₁.1 hcα_mem]
      let i₂ : Fin (Q₂ f).length := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩
      have h2 := hEdgeAff₂ i₂ α hα
      have hj_eq : (i₂.val + 1) % (Q₂ f).length = (i.val + 1) % (Q₁ f).length := by
        dsimp [i₂]; rw [← hlen]
      simpa only [i₂, hj_eq] using h2

    
    have hAff₁' : ∀ k₁ : Fin (tris₁ f).length,
        ∃ m00 m01 m10 m11 b0 b1 : ℝ,
          let hk₁ : k₁.val < (uTris₁ f).length := huLen₁.symm ▸ k₁.isLt
          let u₁ := (uTris₁ f)[k₁.val]'hk₁
          let t₁ := (tris₁ f)[k₁.val]'k₁.isLt
          Φ₁ f '' triHull2D u₁ = triHull2D t₁ ∧
          0 < m00 * m11 - m01 * m10 ∧
          ∀ r ∈ triHull2D u₁,
            Φ₁ f r = (m00 * r.1 + m01 * r.2 + b0, m10 * r.1 + m11 * r.2 + b1) := by
      intro k₁
      have hk₁ : k₁.val < (uTris₁ f).length := huLen₁.symm ▸ k₁.isLt
      obtain ⟨hImg, m00, m01, m10, m11, b0, b1, hDet, hEq⟩ := hAff₁ k₁ hk₁
      exact ⟨m00, m01, m10, m11, b0, b1, hImg, hDet, hEq⟩
    have hAff₂' : ∀ k₂ : Fin (tris₂ f).length,
        ∃ r00 r01 r10 r11 d0 d1 : ℝ,
          let hk₂ : k₂.val < (uTris₂ f).length := huLen₂.symm ▸ k₂.isLt
          let u₂ := (uTris₂ f)[k₂.val]'hk₂
          0 < r00 * r11 - r01 * r10 ∧
          ∀ r ∈ triHull2D u₂,
            Φ₂ f r = (r00 * r.1 + r01 * r.2 + d0, r10 * r.1 + r11 * r.2 + d1) := by
      intro k₂
      have hk₂ : k₂.val < (uTris₂ f).length := huLen₂.symm ▸ k₂.isLt
      obtain ⟨_, r00, r01, r10, r11, d0, d1, hDet, hEq⟩ := hAff₂ k₂ hk₂
      exact ⟨r00, r01, r10, r11, d0, d1, hDet, hEq⟩
    choose m00 m01 m10 m11 b0 b1 hm₁ using hAff₁'
    choose r00 r01 r10 r11 d0 d1 hr₂ using hAff₂'

    let cellFn : Fin (tris₁ f).length → Fin (tris₂ f).length → BdryChartCell2D :=
      fun k₁ k₂ =>
        let hk₂ : k₂.val < (uTris₂ f).length := huLen₂.symm ▸ k₂.isLt
        let t₁ := (tris₁ f)[k₁.val]'k₁.isLt
        let u₂ := (uTris₂ f)[k₂.val]'hk₂
        let Δ₁ := m00 k₁ * m11 k₁ - m01 k₁ * m10 k₁
        let n00 := m11 k₁ / Δ₁
        let n01 := -m01 k₁ / Δ₁
        let n10 := -m10 k₁ / Δ₁
        let n11 := m00 k₁ / Δ₁
        let c0 := -(n00 * b0 k₁ + n01 * b1 k₁)
        let c1 := -(n10 * b0 k₁ + n11 * b1 k₁)
        let pb := (triHP u₂).map fun h =>
          ((h.1.1 * n00 + h.1.2 * n10, h.1.1 * n01 + h.1.2 * n11),
           h.2 - h.1.1 * c0 - h.1.2 * c1)
        { halfPlanes := triHP t₁ ++ pb
          m00 := r00 k₂ * n00 + r01 k₂ * n10
          m01 := r00 k₂ * n01 + r01 k₂ * n11
          m10 := r10 k₂ * n00 + r11 k₂ * n10
          m11 := r10 k₂ * n01 + r11 k₂ * n11
          b0 := r00 k₂ * c0 + r01 k₂ * c1 + d0 k₂
          b1 := r10 k₂ * c0 + r11 k₂ * c1 + d1 k₂ }

    have hCellProps : ∀ (k₁ : Fin (tris₁ f).length) (k₂ : Fin (tris₂ f).length),
        let hk₂ : k₂.val < (uTris₂ f).length := huLen₂.symm ▸ k₂.isLt
        let t₁ := (tris₁ f)[k₁.val]'k₁.isLt
        let t₂ := (tris₂ f)[k₂.val]'k₂.isLt
        let u₂ := (uTris₂ f)[k₂.val]'hk₂
        let c := cellFn k₁ k₂
        bdryChartHalfPlaneSet c.halfPlanes =
          {p : ℝ × ℝ | p ∈ triHull2D t₁ ∧ inv₁ p ∈ triHull2D u₂} ∧
        0 < bdryChartCellDet c ∧
        (∀ p ∈ bdryChartHalfPlaneSet c.halfPlanes, Ψ p = bdryChartCellEval c p) ∧
        (∀ p ∈ interior (bdryChartHalfPlaneSet c.halfPlanes),
          p ∈ triInt2D t₁ ∧ Ψ p ∈ triInt2D t₂) := by
      intro k₁ k₂
      let hk₁ : k₁.val < (uTris₁ f).length := huLen₁.symm ▸ k₁.isLt
      let hk₂ : k₂.val < (uTris₂ f).length := huLen₂.symm ▸ k₂.isLt
      let t₁ := (tris₁ f)[k₁.val]'k₁.isLt
      let u₁ := (uTris₁ f)[k₁.val]'hk₁
      let t₂ := (tris₂ f)[k₂.val]'k₂.isLt
      let u₂ := (uTris₂ f)[k₂.val]'hk₂
      obtain ⟨hImg₁, hΔ₁, hEq₁⟩ := hm₁ k₁
      obtain ⟨hΔ₂, hEq₂⟩ := hr₂ k₂
      let Δ₁ := m00 k₁ * m11 k₁ - m01 k₁ * m10 k₁
      have hΔ₁_pos : 0 < Δ₁ := hΔ₁
      have hΔ₁_ne : Δ₁ ≠ 0 := ne_of_gt hΔ₁_pos
      let n00 := m11 k₁ / Δ₁
      let n01 := -m01 k₁ / Δ₁
      let n10 := -m10 k₁ / Δ₁
      let n11 := m00 k₁ / Δ₁
      let c0 := -(n00 * b0 k₁ + n01 * b1 k₁)
      let c1 := -(n10 * b0 k₁ + n11 * b1 k₁)
      let α₁ : ℝ × ℝ → ℝ × ℝ := fun r =>
        (m00 k₁ * r.1 + m01 k₁ * r.2 + b0 k₁, m10 k₁ * r.1 + m11 k₁ * r.2 + b1 k₁)
      let α₁_inv : ℝ × ℝ → ℝ × ℝ := fun q =>
        (n00 * q.1 + n01 * q.2 + c0, n10 * q.1 + n11 * q.2 + c1)
      have hΔ₁_inv : Δ₁ * Δ₁⁻¹ = 1 := mul_inv_cancel₀ hΔ₁_ne
      have hLeft_α₁ : ∀ r : ℝ × ℝ, α₁_inv (α₁ r) = r := by
        intro r
        ext
        · calc (α₁_inv (α₁ r)).1
              = r.1 * (Δ₁ * Δ₁⁻¹) := by
                dsimp only [α₁, α₁_inv, n00, n01, c0, Δ₁]
                simp only [div_eq_mul_inv]
                ring
            _ = r.1 := by rw [hΔ₁_inv, mul_one]
        · calc (α₁_inv (α₁ r)).2
              = r.2 * (Δ₁ * Δ₁⁻¹) := by
                dsimp only [α₁, α₁_inv, n10, n11, c1, Δ₁]
                simp only [div_eq_mul_inv]
                ring
            _ = r.2 := by rw [hΔ₁_inv, mul_one]
      have hRight_α₁ : ∀ q : ℝ × ℝ, α₁ (α₁_inv q) = q := by
        intro q
        ext
        · calc (α₁ (α₁_inv q)).1
              = (q.1 - b0 k₁) * (Δ₁ * Δ₁⁻¹) + b0 k₁ := by
                dsimp only [α₁, α₁_inv, n00, n01, n10, n11, c0, c1, Δ₁]
                simp only [div_eq_mul_inv]
                ring
            _ = q.1 := by rw [hΔ₁_inv]; ring
        · calc (α₁ (α₁_inv q)).2
              = (q.2 - b1 k₁) * (Δ₁ * Δ₁⁻¹) + b1 k₁ := by
                dsimp only [α₁, α₁_inv, n00, n01, n10, n11, c0, c1, Δ₁]
                simp only [div_eq_mul_inv]
                ring
            _ = q.2 := by rw [hΔ₁_inv]; ring
      have hInv_on_t₁ : ∀ p ∈ triHull2D t₁, inv₁ p = α₁_inv p := by
        intro p hp
        rw [← hImg₁] at hp
        rcases hp with ⟨r, hr, rfl⟩
        have hr_conv : r ∈ convC := by
          change r ∈ convexHull ℝ {p | p ∈ parabolaPoly (Q₁ f).length}
          rw [← huCov₁]
          exact Set.mem_biUnion (List.getElem_mem _) hr
        rw [hInv₁.1 hr_conv, hEq₁ r hr]
        exact (hLeft_α₁ r).symm
      have hDt₁ : 0 < det2D (t₁.2.1 - t₁.1) (t₁.2.2 - t₁.1) :=
        (hDetTris₁ t₁ (List.getElem_mem _)).2.2.2
      have hDu₂ : 0 < det2D (u₂.2.1 - u₂.1) (u₂.2.2 - u₂.1) :=
        hDetU₂ u₂ (List.getElem_mem _)
      have hSetEq_α : bdryChartHalfPlaneSet (cellFn k₁ k₂).halfPlanes =
          {p : ℝ × ℝ | p ∈ triHull2D t₁ ∧ α₁_inv p ∈ triHull2D u₂} := by
        dsimp only [cellFn]
        rw [hAppendHP, ← hTriHullEqHP t₁ hDt₁]
        ext p
        simp only [Set.mem_inter_iff]
        change (p ∈ triHull2D t₁ ∧ _) ↔ (p ∈ triHull2D t₁ ∧ _)
        refine and_congr_right fun _ => ?_
        rw [hTriHullEqHP u₂ hDu₂]
        change (∀ h' ∈ List.map _ (triHP u₂), _) ↔ (∀ h ∈ triHP u₂, _)
        simp only [List.mem_map]
        constructor
        · intro hpb h hh
          have h1 := hpb _ ⟨h, hh, rfl⟩
          dsimp only [α₁_inv] at h1 ⊢
          linarith
        · rintro hu _ ⟨h, hh, rfl⟩
          have h1 := hu h hh
          dsimp only [α₁_inv] at h1 ⊢
          linarith
      have hSetEq : bdryChartHalfPlaneSet (cellFn k₁ k₂).halfPlanes =
          {p : ℝ × ℝ | p ∈ triHull2D t₁ ∧ inv₁ p ∈ triHull2D u₂} := by
        rw [hSetEq_α]
        ext p
        exact and_congr_right fun hp => by rw [hInv_on_t₁ p hp]
      refine ⟨hSetEq, ?_, ?_, ?_⟩
      · have hDetEq : bdryChartCellDet (cellFn k₁ k₂) =
            (r00 k₂ * r11 k₂ - r01 k₂ * r10 k₂) / Δ₁ := by
          calc bdryChartCellDet (cellFn k₁ k₂)
              = ((r00 k₂ * r11 k₂ - r01 k₂ * r10 k₂) * Δ₁⁻¹) * (Δ₁ * Δ₁⁻¹) := by
                dsimp only [bdryChartCellDet, cellFn, n00, n01, n10, n11, Δ₁]
                simp only [div_eq_mul_inv]
                ring
            _ = (r00 k₂ * r11 k₂ - r01 k₂ * r10 k₂) / Δ₁ := by
                rw [hΔ₁_inv, mul_one, ← div_eq_mul_inv]
        rw [hDetEq]
        exact div_pos hΔ₂ hΔ₁_pos
      · intro p hp
        have hp' : p ∈ triHull2D t₁ ∧ inv₁ p ∈ triHull2D u₂ := by
          rwa [hSetEq] at hp
        dsimp only [Ψ]
        rw [hEq₂ (inv₁ p) hp'.2, hInv_on_t₁ p hp'.1]
        ext <;> dsimp only [bdryChartCellEval, cellFn, α₁_inv, n00, n01, n10, n11, c0, c1] <;> ring
      · intro p hp_int
        have hp_mem : p ∈ bdryChartHalfPlaneSet (cellFn k₁ k₂).halfPlanes :=
          interior_subset hp_int
        have hp_t₁ : p ∈ triHull2D t₁ := (hSetEq ▸ hp_mem).1
        have hp_int_t₁ : p ∈ triInt2D t₁ := by
          rw [← hIntEqTriInt t₁ hDt₁]
          exact interior_mono (fun q hq => (hSetEq ▸ hq).1) hp_int
        have hCont_α₁ : Continuous α₁ := by dsimp [α₁]; fun_prop
        have hOpenPre : IsOpen (α₁ ⁻¹' interior (bdryChartHalfPlaneSet (cellFn k₁ k₂).halfPlanes)) :=
          isOpen_interior.preimage hCont_α₁
        have hSubPre : α₁ ⁻¹' interior (bdryChartHalfPlaneSet (cellFn k₁ k₂).halfPlanes) ⊆
            triHull2D u₂ := by
          intro r hr
          have hαr : α₁ r ∈ bdryChartHalfPlaneSet (cellFn k₁ k₂).halfPlanes :=
            interior_subset hr
          have h1 : α₁_inv (α₁ r) ∈ triHull2D u₂ := (hSetEq_α ▸ hαr).2
          rwa [hLeft_α₁ r] at h1
        have hαp_in_pre : α₁_inv p ∈
            α₁ ⁻¹' interior (bdryChartHalfPlaneSet (cellFn k₁ k₂).halfPlanes) := by
          change α₁ (α₁_inv p) ∈ interior (bdryChartHalfPlaneSet (cellFn k₁ k₂).halfPlanes)
          rwa [hRight_α₁ p]
        have hinv_int_u₂ : inv₁ p ∈ triInt2D u₂ := by
          rw [hInv_on_t₁ p hp_t₁, ← hIntEqTriInt u₂ hDu₂]
          exact interior_maximal hSubPre hOpenPre hαp_in_pre
        have hΨp_int_t₂ : Ψ p ∈ triInt2D t₂ := by
          dsimp only [Ψ, t₂]
          rw [← hTriInt₂ k₂ hk₂]
          exact Set.mem_image_of_mem _ hinv_int_u₂
        exact ⟨hp_int_t₁, hΨp_int_t₂⟩

    let idxList : List (Fin (tris₁ f).length × Fin (tris₂ f).length) :=
      (List.finRange (tris₁ f).length).flatMap fun k₁ =>
        (List.finRange (tris₂ f).length).map fun k₂ => (k₁, k₂)
    let cells : List BdryChartCell2D := idxList.map fun idx => cellFn idx.1 idx.2

    have hIdxNodup : idxList.Nodup := by
      dsimp only [idxList]
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro k₁ _
        exact (List.nodup_finRange _).map fun a b h => (Prod.mk.inj h).2
      · refine (List.nodup_finRange _).imp ?_
        intro k₁ k₁' hne x hx₁ hx₂
        rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hx₂ with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm

    refine ⟨Ψ, cells, hlen, ?_, hBij_Ψ, hTri₁.2.2.2.1, hPullBdry, hΨ_edge, hInSkel,
      ?_, ?_, ?_⟩
    · intro t ht
      exact hClosIntTri t (hDetTris₁ t ht).2.2.2
    · refine Set.Subset.antisymm ?_ ?_
      · intro p hp
        rcases Set.mem_iUnion₂.mp hp with ⟨c, hc, hp_c⟩
        rcases List.mem_map.mp hc with ⟨⟨k₁, k₂⟩, _, rfl⟩
        have hp_t₁ : p ∈ triHull2D ((tris₁ f)[k₁.val]'k₁.isLt) :=
          ((hCellProps k₁ k₂).1 ▸ hp_c).1
        exact Set.mem_biUnion (List.getElem_mem _) hp_t₁
      · intro p hp
        rcases Set.mem_iUnion₂.mp hp with ⟨t₁, ht₁, hp_t₁⟩
        rcases List.mem_iff_getElem.mp ht₁ with ⟨i₁, hi₁, rfl⟩
        let k₁ : Fin (tris₁ f).length := ⟨i₁, hi₁⟩
        have hinv_conv : inv₁ p ∈ convexHull ℝ {q | q ∈ C} := hMaps_inv₁ hp
        rw [← huCov₂] at hinv_conv
        rcases Set.mem_iUnion₂.mp hinv_conv with ⟨u₂, hu₂, hinv_u₂⟩
        rcases List.mem_iff_getElem.mp hu₂ with ⟨i₂, hi₂, rfl⟩
        let k₂ : Fin (tris₂ f).length := ⟨i₂, huLen₂ ▸ hi₂⟩
        have hmem_idx : (k₁, k₂) ∈ idxList :=
          List.mem_flatMap.mpr ⟨k₁, List.mem_finRange k₁,
            List.mem_map.mpr ⟨k₂, List.mem_finRange k₂, rfl⟩⟩
        have hmem_cells : cellFn k₁ k₂ ∈ cells :=
          List.mem_map.mpr ⟨(k₁, k₂), hmem_idx, rfl⟩
        refine Set.mem_biUnion hmem_cells ?_
        rw [(hCellProps k₁ k₂).1]
        exact ⟨hp_t₁, hinv_u₂⟩
    · intro c hc
      rcases List.mem_map.mp hc with ⟨⟨k₁, k₂⟩, _, rfl⟩
      obtain ⟨_, hDet, hEval, hInt⟩ := hCellProps k₁ k₂
      refine ⟨hDet, hEval, ?_⟩
      intro p hp_int
      exact ⟨(tris₁ f)[k₁.val]'k₁.isLt, List.getElem_mem _, (hInt p hp_int).1⟩
    · dsimp only [cells]
      rw [List.pairwise_map]
      refine hIdxNodup.imp ?_
      rintro ⟨k₁, k₂⟩ ⟨k₁', k₂'⟩ hne
      rw [Set.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨hp_t₁, hΨ_t₂⟩ := (hCellProps k₁ k₂).2.2.2 p hp₁
      obtain ⟨hp_t₁', hΨ_t₂'⟩ := (hCellProps k₁' k₂').2.2.2 p hp₂
      by_cases hk₁_eq : k₁ = k₁'
      · subst hk₁_eq
        have hk₂_ne : k₂ ≠ k₂' := fun h => hne (congrArg (Prod.mk k₁) h)
        have hDisj := hPairwiseFin hTri₂.2.2.1 k₂ k₂' hk₂_ne
        exact Set.disjoint_left.mp hDisj hΨ_t₂ hΨ_t₂'
      · have hDisj := hPairwiseFin hTri₁.2.2.1 k₁ k₁' hk₁_eq
        exact Set.disjoint_left.mp hDisj hp_t₁ hp_t₁'

  choose Ψ cells hlenReg hPerRegProps using hPerReg

  
  
  
  have hSegParamInj : ∀ {u v : ℝ × ℝ} {α β : ℝ},
      u ≠ v → (1 - α) • u + α • v = (1 - β) • u + β • v → α = β := by
    intro u v α β huv hEq
    have h1 : (α - β) * (v.1 - u.1) = 0 := by
      have hc := congrArg Prod.fst hEq
      dsimp at hc
      linarith
    have h2 : (α - β) * (v.2 - u.2) = 0 := by
      have hc := congrArg Prod.snd hEq
      dsimp at hc
      linarith
    by_contra hne
    have hsub : α - β ≠ 0 := sub_ne_zero.mpr hne
    have hv1 : v.1 - u.1 = 0 := (mul_eq_zero.mp h1).resolve_left hsub
    have hv2 : v.2 - u.2 = 0 := (mul_eq_zero.mp h2).resolve_left hsub
    exact huv (Prod.ext (by linarith) (by linarith))

  have hSkelTransfer : ∀ (L : List (((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)))),
      (∀ e ∈ L, e.1.1 ≠ e.1.2) →
      (∀ e₁ ∈ L, ∀ e₂ ∈ L,
        (e₁.1.1 = e₂.1.1 → e₁.2.1 = e₂.2.1) ∧
        (e₁.1.1 = e₂.1.2 → e₁.2.1 = e₂.2.2) ∧
        (e₁.1.2 = e₂.1.1 → e₁.2.2 = e₂.2.1) ∧
        (e₁.1.2 = e₂.1.2 → e₁.2.2 = e₂.2.2)) →
      (∀ e₁ ∈ L, ∀ e₂ ∈ L, ∀ p ∈ openSegment ℝ e₁.1.1 e₁.1.2,
        p ∉ ({e₂.1.1, e₂.1.2} : Set (ℝ × ℝ)) ∧
        (p ∈ openSegment ℝ e₂.1.1 e₂.1.2 →
          (e₁ = e₂ ∨ (e₁.1 = (e₂.1.2, e₂.1.1) ∧ e₁.2 = (e₂.2.2, e₂.2.1))))) →
      ∀ e₁ ∈ L, ∀ e₂ ∈ L, ∀ α₁ ∈ Set.Icc (0 : ℝ) 1, ∀ α₂ ∈ Set.Icc (0 : ℝ) 1,
        (1 - α₁) • e₁.1.1 + α₁ • e₁.1.2 = (1 - α₂) • e₂.1.1 + α₂ • e₂.1.2 →
        (1 - α₁) • e₁.2.1 + α₁ • e₁.2.2 = (1 - α₂) • e₂.2.1 + α₂ • e₂.2.2 := by
    intro L hNeL hEndL hOpenL e₁ he₁ e₂ he₂ α₁ hα₁ α₂ hα₂ hEq
    have hMemOpen : ∀ {x y : ℝ × ℝ} {θ : ℝ}, 0 < θ → θ < 1 →
        (1 - θ) • x + θ • y ∈ openSegment ℝ x y :=
      fun h0 h1 => ⟨1 - _, _, by linarith, h0, by ring, rfl⟩
    rcases eq_or_lt_of_le hα₁.1 with rfl | hα₁_pos
    · simp only [sub_zero, one_smul, zero_smul, add_zero] at hEq ⊢
      rcases eq_or_lt_of_le hα₂.1 with rfl | hα₂_pos
      · simp only [sub_zero, one_smul, zero_smul, add_zero] at hEq ⊢
        exact (hEndL e₁ he₁ e₂ he₂).1 hEq
      · rcases eq_or_lt_of_le hα₂.2 with rfl | hα₂_lt
        · simp only [sub_self, zero_smul, one_smul, zero_add] at hEq ⊢
          exact (hEndL e₁ he₁ e₂ he₂).2.1 hEq
        · exfalso
          have hOpen₂ := hMemOpen (x := e₂.1.1) (y := e₂.1.2) hα₂_pos hα₂_lt
          rw [← hEq] at hOpen₂
          exact (hOpenL e₂ he₂ e₁ he₁ e₁.1.1 hOpen₂).1 (by simp)
    · rcases eq_or_lt_of_le hα₁.2 with rfl | hα₁_lt
      · simp only [sub_self, zero_smul, one_smul, zero_add] at hEq ⊢
        rcases eq_or_lt_of_le hα₂.1 with rfl | hα₂_pos
        · simp only [sub_zero, one_smul, zero_smul, add_zero] at hEq ⊢
          exact (hEndL e₁ he₁ e₂ he₂).2.2.1 hEq
        · rcases eq_or_lt_of_le hα₂.2 with rfl | hα₂_lt
          · simp only [sub_self, zero_smul, one_smul, zero_add] at hEq ⊢
            exact (hEndL e₁ he₁ e₂ he₂).2.2.2 hEq
          · exfalso
            have hOpen₂ := hMemOpen (x := e₂.1.1) (y := e₂.1.2) hα₂_pos hα₂_lt
            rw [← hEq] at hOpen₂
            exact (hOpenL e₂ he₂ e₁ he₁ e₁.1.2 hOpen₂).1 (by simp)
      · have hOpen₁ := hMemOpen (x := e₁.1.1) (y := e₁.1.2) hα₁_pos hα₁_lt
        rcases eq_or_lt_of_le hα₂.1 with rfl | hα₂_pos
        · exfalso
          simp only [sub_zero, one_smul, zero_smul, add_zero] at hEq
          rw [hEq] at hOpen₁
          exact (hOpenL e₁ he₁ e₂ he₂ e₂.1.1 hOpen₁).1 (by simp)
        · rcases eq_or_lt_of_le hα₂.2 with rfl | hα₂_lt
          · exfalso
            simp only [sub_self, zero_smul, one_smul, zero_add] at hEq
            rw [hEq] at hOpen₁
            exact (hOpenL e₁ he₁ e₂ he₂ e₂.1.2 hOpen₁).1 (by simp)
          · have hOpen₂ := hMemOpen (x := e₂.1.1) (y := e₂.1.2) hα₂_pos hα₂_lt
            rw [← hEq] at hOpen₂
            rcases (hOpenL e₁ he₁ e₂ he₂ _ hOpen₁).2 hOpen₂ with rfl | ⟨hRev₁, hRev₂⟩
            · have hα_eq : α₁ = α₂ := hSegParamInj (hNeL e₁ he₁) hEq
              rw [hα_eq]
            · have he11 : e₁.1.1 = e₂.1.2 := congrArg Prod.fst hRev₁
              have he12 : e₁.1.2 = e₂.1.1 := congrArg Prod.snd hRev₁
              have he21 : e₁.2.1 = e₂.2.2 := congrArg Prod.fst hRev₂
              have he22 : e₁.2.2 = e₂.2.1 := congrArg Prod.snd hRev₂
              rw [he11, he12] at hEq
              have hFlip : (1 - (1 - α₁)) • e₂.1.1 + (1 - α₁) • e₂.1.2 =
                  (1 - α₂) • e₂.1.1 + α₂ • e₂.1.2 := by
                rw [← hEq]
                ext <;> simp <;> ring
              have hα_rev : 1 - α₁ = α₂ := hSegParamInj (hNeL e₂ he₂) hFlip
              rw [he21, he22, ← hα_rev]
              ext <;> simp <;> ring

  have hFwdTransfer : ∀ e₁ ∈ skel, ∀ e₂ ∈ skel,
      ∀ α₁ ∈ Set.Icc (0 : ℝ) 1, ∀ α₂ ∈ Set.Icc (0 : ℝ) 1,
      (1 - α₁) • e₁.1.1 + α₁ • e₁.1.2 = (1 - α₂) • e₂.1.1 + α₂ • e₂.1.2 →
      (1 - α₁) • e₁.2.1 + α₁ • e₁.2.2 = (1 - α₂) • e₂.2.1 + α₂ • e₂.2.2 :=
    hSkelTransfer skel
      (fun e he => (hSkelNe e he).1)
      (fun e₁ he₁ e₂ he₂ =>
        ⟨(hSkelEnd e₁ he₁ e₂ he₂).1.mp, (hSkelEnd e₁ he₁ e₂ he₂).2.1.mp,
         (hSkelEnd e₁ he₁ e₂ he₂).2.2.1.mp, (hSkelEnd e₁ he₁ e₂ he₂).2.2.2.mp⟩)
      hSkelOpen₁

  have hBwdTransfer : ∀ e₁ ∈ skel, ∀ e₂ ∈ skel,
      ∀ α₁ ∈ Set.Icc (0 : ℝ) 1, ∀ α₂ ∈ Set.Icc (0 : ℝ) 1,
      (1 - α₁) • e₁.2.1 + α₁ • e₁.2.2 = (1 - α₂) • e₂.2.1 + α₂ • e₂.2.2 →
      (1 - α₁) • e₁.1.1 + α₁ • e₁.1.2 = (1 - α₂) • e₂.1.1 + α₂ • e₂.1.2 := by
    have hSwap := hSkelTransfer (skel.map Prod.swap)
      (by
        intro e' he'
        rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
        exact (hSkelNe e he).2)
      (by
        intro e₁' he₁' e₂' he₂'
        rcases List.mem_map.mp he₁' with ⟨e₁, he₁, rfl⟩
        rcases List.mem_map.mp he₂' with ⟨e₂, he₂, rfl⟩
        exact ⟨(hSkelEnd e₁ he₁ e₂ he₂).1.mpr, (hSkelEnd e₁ he₁ e₂ he₂).2.1.mpr,
               (hSkelEnd e₁ he₁ e₂ he₂).2.2.1.mpr, (hSkelEnd e₁ he₁ e₂ he₂).2.2.2.mpr⟩)
      (by
        intro e₁' he₁' e₂' he₂' p hp
        rcases List.mem_map.mp he₁' with ⟨e₁, he₁, rfl⟩
        rcases List.mem_map.mp he₂' with ⟨e₂, he₂, rfl⟩
        obtain ⟨hNotEnd, hOverlap⟩ := hSkelOpen₂ e₁ he₁ e₂ he₂ p hp
        refine ⟨hNotEnd, fun hp₂ => ?_⟩
        rcases hOverlap hp₂ with rfl | ⟨h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h2, h1⟩)
    intro e₁ he₁ e₂ he₂ α₁ hα₁ α₂ hα₂ hEq
    exact hSwap e₁.swap (List.mem_map_of_mem he₁) e₂.swap (List.mem_map_of_mem he₂)
      α₁ hα₁ α₂ hα₂ hEq

  have hEdgeToSkel : ∀ (f : Fin 3) (p : ℝ × ℝ), p ∈ polyEdgeSet2D (Q₁ f) →
      ∃ e ∈ skel, ∃ β ∈ Set.Icc (0 : ℝ) 1,
        p = (1 - β) • e.1.1 + β • e.1.2 ∧
        Ψ f p = (1 - β) • e.2.1 + β • e.2.2 := by
    intro f p hp
    rcases Set.mem_iUnion.mp hp with ⟨i, u, v, hu, hv, huv, rfl⟩
    have hu_eq : u = 1 - v := by linarith
    have hv_Icc : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv, by linarith⟩
    rw [hu_eq]
    have hΨv := (hPerRegProps f).2.2.2.2.1 i v hv_Icc
    dsimp only at hΨv
    rcases (hPerRegProps f).2.2.2.2.2.1 i with hFwd | hRev
    · exact ⟨_, hFwd, v, hv_Icc, rfl, hΨv⟩
    · refine ⟨_, hRev, 1 - v, ⟨by linarith [hv_Icc.2], by linarith [hv_Icc.1]⟩, ?_, ?_⟩
      · ext <;> simp <;> ring
      · rw [hΨv]
        ext <;> simp <;> ring

  have hAgree : ∀ (f g : Fin 3) (p : ℝ × ℝ), p ∈ D₁ f → p ∈ D₁ g → Ψ f p = Ψ g p := by
    intro f g p hpf hpg
    by_cases hfg : f = g
    · subst hfg; rfl
    · have hp_both := hDisj₁ f g hfg ⟨hpf, hpg⟩
      obtain ⟨e₁, he₁, β₁, hβ₁, hp₁, hΨ₁⟩ := hEdgeToSkel f p hp_both.1
      obtain ⟨e₂, he₂, β₂, hβ₂, hp₂, hΨ₂⟩ := hEdgeToSkel g p hp_both.2
      rw [hΨ₁, hΨ₂]
      exact hFwdTransfer e₁ he₁ e₂ he₂ β₁ hβ₁ β₂ hβ₂ (hp₁.symm.trans hp₂)

  let Ψ_2D : ℝ × ℝ → ℝ × ℝ := fun p =>
    if hp : ∃ f : Fin 3, p ∈ D₁ f then Ψ (Classical.choose hp) p else (0, 0)

  have hΨ_eq : ∀ (f : Fin 3) (p : ℝ × ℝ), p ∈ D₁ f → Ψ_2D p = Ψ f p := by
    intro f p hp
    have hex : ∃ g : Fin 3, p ∈ D₁ g := ⟨f, hp⟩
    dsimp only [Ψ_2D]
    simp only [hex, ↓reduceDIte]
    exact hAgree (Classical.choose hex) f p (Classical.choose_spec hex) hp

  have hImg0 : Ψ_2D '' D₁ 0 = D₂ 0 :=
    (Set.EqOn.image_eq (fun p hp => hΨ_eq 0 p hp)).trans (hPerRegProps 0).2.1.image_eq

  have hBij_Ψ2D : Set.BijOn Ψ_2D (closedSquare2 3) (closedSquare2 3) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [← hCov₁] at hp
      rcases Set.mem_iUnion.mp hp with ⟨f, hpf⟩
      rw [hΨ_eq f p hpf, ← hCov₂]
      exact Set.mem_iUnion.mpr ⟨f, (hPerRegProps f).2.1.mapsTo hpf⟩
    · intro u hu v hv hEq
      rw [← hCov₁] at hu hv
      rcases Set.mem_iUnion.mp hu with ⟨f, huf⟩
      rcases Set.mem_iUnion.mp hv with ⟨g, hvg⟩
      rw [hΨ_eq f u huf, hΨ_eq g v hvg] at hEq
      by_cases hfg : f = g
      · subst hfg
        exact (hPerRegProps f).2.1.injOn huf hvg hEq
      · have hq_both : Ψ f u ∈ D₂ f ∩ D₂ g :=
          ⟨(hPerRegProps f).2.1.mapsTo huf, hEq ▸ (hPerRegProps g).2.1.mapsTo hvg⟩
        have hq_edges := hDisj₂ f g hfg hq_both
        have hu_edge : u ∈ polyEdgeSet2D (Q₁ f) :=
          (hPerRegProps f).2.2.2.1 u huf hq_edges.1
        have hv_edge : v ∈ polyEdgeSet2D (Q₁ g) :=
          (hPerRegProps g).2.2.2.1 v hvg (hEq ▸ hq_edges.2)
        obtain ⟨e₁, he₁, β₁, hβ₁, hu₁, hΨ₁⟩ := hEdgeToSkel f u hu_edge
        obtain ⟨e₂, he₂, β₂, hβ₂, hv₂, hΨ₂⟩ := hEdgeToSkel g v hv_edge
        rw [hu₁, hv₂]
        refine hBwdTransfer e₁ he₁ e₂ he₂ β₁ hβ₁ β₂ hβ₂ ?_
        rw [← hΨ₁, ← hΨ₂, hEq]
    · intro q hq
      rw [← hCov₂] at hq
      rcases Set.mem_iUnion.mp hq with ⟨f, hqf⟩
      rcases (hPerRegProps f).2.1.surjOn hqf with ⟨p, hpf, hΨp⟩
      refine ⟨p, ?_, ?_⟩
      · rw [← hCov₁]
        exact Set.mem_iUnion.mpr ⟨f, hpf⟩
      · rw [hΨ_eq f p hpf, hΨp]

  have hEdgeAff_Ψ2D : ∀ f : Fin 3, ∀ i : Fin (Q₁ f).length,
      ∀ hlen : (Q₁ f).length = (Q₂ f).length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let i1 := (i.val + 1) % (Q₁ f).length
      Ψ_2D ((1 - α) • (Q₁ f)[i.val]'i.isLt +
          α • (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        (1 - α) • (Q₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen) +
          α • (Q₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen) := by
    intro f i hlen α hα
    let i1 := (i.val + 1) % (Q₁ f).length
    let p := (1 - α) • (Q₁ f)[i.val]'i.isLt +
      α • (Q₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    have hp_edge : p ∈ polyEdgeSet2D (Q₁ f) :=
      Set.mem_iUnion.mpr ⟨i, 1 - α, α, by linarith [hα.2], hα.1, by ring, rfl⟩
    have hp_D₁ : p ∈ D₁ f := (hPerRegProps f).2.2.1 hp_edge
    change Ψ_2D p = _
    rw [hΨ_eq f p hp_D₁]
    exact (hPerRegProps f).2.2.2.2.1 i α hα

  
  
  
  let allCells : List BdryChartCell2D := (cells 0 ++ cells 1) ++ cells 2
  let R_disj : BdryChartCell2D → BdryChartCell2D → Prop := fun c₁ c₂ =>
    Disjoint (interior (bdryChartHalfPlaneSet c₁.halfPlanes))
             (interior (bdryChartHalfPlaneSet c₂.halfPlanes))

  have hCrossDisj : ∀ (f g : Fin 3), f ≠ g →
      ∀ c₁ ∈ cells f, ∀ c₂ ∈ cells g, R_disj c₁ c₂ := by
    intro f g hfg c₁ hc₁ c₂ hc₂
    dsimp only [R_disj]
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨t₁, ht₁, hp_t₁⟩ := ((hPerRegProps f).2.2.2.2.2.2.2.1 c₁ hc₁).2.2 p hp₁
    obtain ⟨t₂, ht₂, hp_t₂⟩ := ((hPerRegProps g).2.2.2.2.2.2.2.1 c₂ hc₂).2.2 p hp₂
    have hp_both : p ∈ D₁ f ∩ D₁ g :=
      ⟨Set.mem_biUnion ht₁ hp_t₁.1, Set.mem_biUnion ht₂ hp_t₂.1⟩
    have hp_edge : p ∈ polyEdgeSet2D (Q₁ f) := (hDisj₁ f g hfg hp_both).1
    obtain ⟨_, _, _, _, _, hDisjIntEdge, _, _⟩ := hRegs f
    exact Set.disjoint_left.mp (hDisjIntEdge t₁ ht₁) hp_t₁ hp_edge

  have hPair01 : List.Pairwise R_disj (cells 0 ++ cells 1) :=
    List.pairwise_append.mpr
      ⟨(hPerRegProps 0).2.2.2.2.2.2.2.2,
       (hPerRegProps 1).2.2.2.2.2.2.2.2,
       fun c₁ hc₁ c₂ hc₂ => hCrossDisj 0 1 (by decide) c₁ hc₁ c₂ hc₂⟩

  have hPairAll : List.Pairwise R_disj allCells :=
    List.pairwise_append.mpr
      ⟨hPair01,
       (hPerRegProps 2).2.2.2.2.2.2.2.2,
       fun c₁ hc₁ c₂ hc₂ => by
         rcases List.mem_append.mp hc₁ with hc₀ | hc₁'
         · exact hCrossDisj 0 2 (by decide) c₁ hc₀ c₂ hc₂
         · exact hCrossDisj 1 2 (by decide) c₁ hc₁' c₂ hc₂⟩

  have hMemAllIff : ∀ c : BdryChartCell2D, c ∈ allCells ↔ ∃ f : Fin 3, c ∈ cells f := by
    intro c
    dsimp only [allCells]
    simp only [List.mem_append]
    constructor
    · rintro ((hc | hc) | hc)
      · exact ⟨0, hc⟩
      · exact ⟨1, hc⟩
      · exact ⟨2, hc⟩
    · rintro ⟨f, hc⟩
      fin_cases f
      · exact Or.inl (Or.inl hc)
      · exact Or.inl (Or.inr hc)
      · exact Or.inr hc

  have hAllCov : (⋃ c ∈ allCells, bdryChartHalfPlaneSet c.halfPlanes) = closedSquare2 3 := by
    rw [← hCov₁]
    ext p
    simp only [Set.mem_iUnion, hMemAllIff]
    constructor
    · rintro ⟨c, ⟨f, hc⟩, hp⟩
      refine ⟨f, ?_⟩
      have hp' : p ∈ ⋃ c' ∈ cells f, bdryChartHalfPlaneSet c'.halfPlanes :=
        Set.mem_biUnion hc hp
      rw [(hPerRegProps f).2.2.2.2.2.2.1] at hp'
      exact Set.mem_iUnion₂.mp hp'
    · rintro ⟨f, t, ht, hp⟩
      have hp' : p ∈ D₁ f := Set.mem_biUnion ht hp
      rw [← (hPerRegProps f).2.2.2.2.2.2.1] at hp'
      rcases Set.mem_iUnion₂.mp hp' with ⟨c, hc, hpc⟩
      exact ⟨c, ⟨f, hc⟩, hpc⟩

  have hAllEval : ∀ c ∈ allCells,
      0 < bdryChartCellDet c ∧
      ∀ p ∈ bdryChartHalfPlaneSet c.halfPlanes, Ψ_2D p = bdryChartCellEval c p := by
    intro c hc
    obtain ⟨f, hcf⟩ := (hMemAllIff c).mp hc
    obtain ⟨hDet, hEval, _⟩ := (hPerRegProps f).2.2.2.2.2.2.2.1 c hcf
    refine ⟨hDet, fun p hp => ?_⟩
    have hp_D₁ : p ∈ D₁ f := by
      rw [← (hPerRegProps f).2.2.2.2.2.2.1]
      exact Set.mem_biUnion hcf hp
    rw [hΨ_eq f p hp_D₁, hEval p hp]

  let isGood : BdryChartCell2D → Bool := fun c =>
    @decide (interior (bdryChartHalfPlaneSet c.halfPlanes)).Nonempty
      (Classical.propDecidable _)
  let goodCells : List BdryChartCell2D := allCells.filter isGood
  let badCells : List BdryChartCell2D := allCells.filter (fun c => !isGood c)

  have hClosedListUnion : ∀ (L : List BdryChartCell2D) (F : BdryChartCell2D → Set (ℝ × ℝ)),
      (∀ c ∈ L, IsClosed (F c)) → IsClosed (⋃ c ∈ L, F c) := by
    intro L F hF
    induction L with
    | nil => simp
    | cons c₀ rest ih =>
      simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left]
      exact (hF c₀ List.mem_cons_self).union
        (ih fun c hc => hF c (List.mem_cons_of_mem _ hc))

  have hNoOpenCover : ∀ (L : List BdryChartCell2D),
      (∀ c ∈ L, interior (bdryChartHalfPlaneSet c.halfPlanes) = ∅) →
      ∀ (V : Set (ℝ × ℝ)), IsOpen V → V.Nonempty →
        ¬ (V ⊆ ⋃ c ∈ L, bdryChartHalfPlaneSet c.halfPlanes) := by
    intro L
    induction L with
    | nil =>
      intro _ V _ ⟨x, hx⟩ hSub
      simp at hSub
      rw [hSub] at hx
      exact hx
    | cons c₀ rest ih =>
      intro hEmpty V hOpenV hNeV hSub
      simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left] at hSub
      let S₀ := bdryChartHalfPlaneSet c₀.halfPlanes
      have hInt₀ : interior S₀ = ∅ := hEmpty c₀ List.mem_cons_self
      by_cases hV₀ : V ⊆ S₀
      · have hSubInt : V ⊆ interior S₀ := interior_maximal hV₀ hOpenV
        rw [hInt₀] at hSubInt
        rcases hNeV with ⟨x, hx⟩
        exact hSubInt hx
      · obtain ⟨y, hyV, hyNotS₀⟩ := Set.not_subset.mp hV₀
        have hOpenV' : IsOpen (V \ S₀) := hOpenV.sdiff (hClosedHP c₀.halfPlanes)
        have hNeV' : (V \ S₀).Nonempty := ⟨y, hyV, hyNotS₀⟩
        have hSub' : V \ S₀ ⊆ ⋃ c ∈ rest, bdryChartHalfPlaneSet c.halfPlanes := by
          intro z hz
          rcases hSub hz.1 with hz₀ | hz_rest
          · exact absurd hz₀ hz.2
          · exact hz_rest
        exact ih (fun c hc => hEmpty c (List.mem_cons_of_mem _ hc))
          (V \ S₀) hOpenV' hNeV' hSub'

  let U_good : Set (ℝ × ℝ) := ⋃ c ∈ goodCells, bdryChartHalfPlaneSet c.halfPlanes
  have hClosed_Ugood : IsClosed U_good :=
    hClosedListUnion goodCells (fun c => bdryChartHalfPlaneSet c.halfPlanes)
      (fun c _ => hClosedHP c.halfPlanes)

  have hBadEmpty : ∀ c ∈ badCells, interior (bdryChartHalfPlaneSet c.halfPlanes) = ∅ := by
    intro c hc
    obtain ⟨_, hbad⟩ := List.mem_filter.mp hc
    have hfalse : isGood c = false := by simpa using hbad
    have hnot : ¬ (interior (bdryChartHalfPlaneSet c.halfPlanes)).Nonempty :=
      of_decide_eq_false hfalse
    exact Set.not_nonempty_iff_eq_empty.mp hnot

  have hGoodCov : U_good = closedSquare2 3 := by
    refine Set.Subset.antisymm ?_ ?_
    · intro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨c, hc, hp_c⟩
      rw [← hAllCov]
      exact Set.mem_biUnion (List.mem_filter.mp hc).1 hp_c
    · rw [← hCov₁]
      intro p hp
      rcases Set.mem_iUnion.mp hp with ⟨f, hpf⟩
      rcases Set.mem_iUnion₂.mp hpf with ⟨t, ht, hpt⟩
      have hIntSub : interior (triHull2D t) ⊆ U_good := by
        by_contra hNot
        obtain ⟨x₀, hx₀_int, hx₀_not⟩ := Set.not_subset.mp hNot
        let V := interior (triHull2D t) \ U_good
        have hOpenV : IsOpen V := isOpen_interior.sdiff hClosed_Ugood
        have hNeV : V.Nonempty := ⟨x₀, hx₀_int, hx₀_not⟩
        have hSubBad : V ⊆ ⋃ c ∈ badCells, bdryChartHalfPlaneSet c.halfPlanes := by
          intro z hz
          have hz_sq : z ∈ closedSquare2 3 := by
            rw [← hCov₁]
            exact Set.mem_iUnion.mpr ⟨f, Set.mem_biUnion ht (interior_subset hz.1)⟩
          rw [← hAllCov] at hz_sq
          rcases Set.mem_iUnion₂.mp hz_sq with ⟨c, hc_all, hzc⟩
          cases hgood : isGood c with
          | false =>
            have hc_bad : c ∈ badCells := List.mem_filter.mpr ⟨hc_all, by simp [hgood]⟩
            exact Set.mem_biUnion hc_bad hzc
          | true =>
            exfalso
            have hc_good : c ∈ goodCells := List.mem_filter.mpr ⟨hc_all, hgood⟩
            exact hz.2 (Set.mem_biUnion hc_good hzc)
        exact hNoOpenCover badCells hBadEmpty V hOpenV hNeV hSubBad
      have hClosSub : closure (interior (triHull2D t)) ⊆ U_good :=
        closure_minimal hIntSub hClosed_Ugood
      rw [(hPerRegProps f).1 t ht] at hClosSub
      exact hClosSub hpt

  have hGoodProps : ∀ c ∈ goodCells,
      (interior (bdryChartHalfPlaneSet c.halfPlanes)).Nonempty ∧
      0 < bdryChartCellDet c ∧
      ∀ p ∈ bdryChartHalfPlaneSet c.halfPlanes, Ψ_2D p = bdryChartCellEval c p := by
    intro c hc
    obtain ⟨hc_all, hgood⟩ := List.mem_filter.mp hc
    exact ⟨of_decide_eq_true hgood, (hAllEval c hc_all).1, (hAllEval c hc_all).2⟩

  have hGoodDisj : ∀ i j : Fin goodCells.length, i ≠ j →
      Disjoint (interior (bdryChartHalfPlaneSet goodCells[i].halfPlanes))
        (interior (bdryChartHalfPlaneSet goodCells[j].halfPlanes)) := by
    intro i j hij
    exact hPairwiseFin (F := fun c => interior (bdryChartHalfPlaneSet c.halfPlanes))
      (hPairAll.filter isGood) i j hij

  have hCont_Ψ2D : ContinuousOn Ψ_2D (closedSquare2 3) := by
    rw [continuousOn_iff_isClosed]
    intro T hClosedT
    let U_T : Set (ℝ × ℝ) :=
      ⋃ c ∈ goodCells,
        (bdryChartCellEval c ⁻¹' T) ∩ bdryChartHalfPlaneSet c.halfPlanes
    refine ⟨U_T, ?_, ?_⟩
    · refine hClosedListUnion goodCells _ ?_
      intro c _
      have hContEval : Continuous (bdryChartCellEval c) := by
        unfold bdryChartCellEval
        fun_prop
      exact (hClosedT.preimage hContEval).inter (hClosedHP c.halfPlanes)
    · ext p
      constructor
      · rintro ⟨hpT, hpSq⟩
        refine ⟨?_, hpSq⟩
        rw [← hGoodCov] at hpSq
        rcases Set.mem_iUnion₂.mp hpSq with ⟨c, hc, hpc⟩
        refine Set.mem_biUnion hc ⟨?_, hpc⟩
        change bdryChartCellEval c p ∈ T
        rwa [← (hGoodProps c hc).2.2 p hpc]
      · rintro ⟨hpU, hpSq⟩
        rcases Set.mem_iUnion₂.mp hpU with ⟨c, hc, hpEvalT, hpc⟩
        refine ⟨?_, hpSq⟩
        change Ψ_2D p ∈ T
        rw [(hGoodProps c hc).2.2 p hpc]
        exact hpEvalT

  exact ⟨Ψ_2D, goodCells, hCont_Ψ2D, hBij_Ψ2D, hImg0, hEdgeAff_Ψ2D,
    hGoodProps, hGoodDisj, hGoodCov⟩

