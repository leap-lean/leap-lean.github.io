import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem star_sector_subdiv_polygon_pos_oriented_simple : ∀ (O_B : Set R3) (K K₁ : CombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (dStarVerts : Fin K₁.n → List (Fin K₁.n))
      (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ),
      IsConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      CoherentTwoSidedLinkData K₁ DVerts qPos dTris sideOfTet dStarVerts puncData →
      ∀ u ∈ DVerts,
        (∀ τ ∈ dTris, u ∈ dTriFinset τ → ∀ v ∈ dTriFinset τ \ {u},
          let m_e := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
          let c_τ := dTriCentroid2D qPos τ
          det2D (m_e - qPos u) (c_τ - qPos u) ≠ 0 ∧
          (∀ p ∈ segment ℝ m_e c_τ,
            max (|p.1|) (|p.2|) = 1 ↔
              (p = m_e ∧ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
                ({u, v} : Finset (Fin K₁.n)) ⊆ f))) ∧
        (∀ τ₁ ∈ dTris, u ∈ dTriFinset τ₁ → ∀ v₁ ∈ dTriFinset τ₁ \ {u},
         ∀ τ₂ ∈ dTris, u ∈ dTriFinset τ₂ → ∀ v₂ ∈ dTriFinset τ₂ \ {u},
          (v₁ ≠ v₂ ∨ dTriFinset τ₁ ≠ dTriFinset τ₂) →
          let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁
          let c₁ := dTriCentroid2D qPos τ₁
          let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₂
          let c₂ := dTriCentroid2D qPos τ₂
          Disjoint (triInt2D (qPos u, m₁, c₁)) (triInt2D (qPos u, m₂, c₂)) ∧
          (∀ p ∈ segment ℝ m₁ c₁ ∩ segment ℝ m₂ c₂,
            (dTriFinset τ₁ = dTriFinset τ₂ ∧ p = c₁) ∨ (v₁ = v₂ ∧ p = m₁))) ∧
        (∀ (nSub : Fin K₁.n → Finset (Fin K₁.n) → ℕ),
          (∀ v τ_s, 1 ≤ nSub v τ_s) →
          let zs := dStarVerts u
          let num_sec := if max (|(qPos u).1|) (|(qPos u).2|) < 1 then zs.length else zs.length - 1
          let segs2D : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
            (List.range num_sec).flatMap (fun r =>
              if hr : r < zs.length ∧ (r + 1) % zs.length < zs.length then
                let w₁ := zs[r]'hr.1
                let w₂ := zs[(r + 1) % zs.length]'hr.2
                let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
                let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁
                let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂
                let c_τ := (1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂
                let N₁ := nSub w₁ τ_s
                let N₂ := nSub w₂ τ_s
                ((List.range N₁).map (fun k =>
                  (wallFanPt2D m₁ c_τ N₁ k, wallFanPt2D m₁ c_τ N₁ (k + 1)))) ++
                ((List.range N₂).reverse.map (fun k =>
                  (wallFanPt2D m₂ c_τ N₂ (k + 1), wallFanPt2D m₂ c_τ N₂ k)))
              else [])
          segs2D ≠ [] ∧
          dualGammaInt2D qPos dTris u = (⋃ seg ∈ segs2D, segment ℝ seg.1 seg.2) ∧
          dualStar2D qPos dTris u = (⋃ seg ∈ segs2D, triHull2D (qPos u, seg.1, seg.2)) ∧
          (∀ seg ∈ segs2D, seg.1 ≠ seg.2 ∧ 0 < det2D (seg.1 - qPos u) (seg.2 - qPos u)) ∧
          (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
            3 ≤ segs2D.length ∧
            IsPosOrientedSimplePoly2D (segs2D.map Prod.fst)) ∧
          (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
            ∀ hne : 0 < segs2D.length,
              IsPosOrientedSimplePoly2D
                ([qPos u] ++ segs2D.map Prod.fst ++
                  [(segs2D[segs2D.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2]))) :=
by
  have hFlatIdx : ∀ {α : Type} (num_sec : ℕ) (secBlk : ℕ → List α),
      1 ≤ num_sec → (∀ r < num_sec, 2 ≤ (secBlk r).length) →
      let L := (List.range num_sec).flatMap secBlk
      2 * num_sec ≤ L.length ∧
      ∃ (blkR : Fin L.length → ℕ) (blkK : Fin L.length → ℕ),
        (∀ idx : Fin L.length, blkR idx < num_sec ∧
          ∃ hk : blkK idx < (secBlk (blkR idx)).length,
            L[idx.val]'idx.isLt = (secBlk (blkR idx))[blkK idx]'hk) ∧
        (∀ idx : Fin L.length, idx.val = 0 ↔ blkR idx = 0 ∧ blkK idx = 0) ∧
        (∀ idx : Fin L.length, idx.val + 1 = L.length ↔
          blkR idx + 1 = num_sec ∧ blkK idx + 1 = (secBlk (blkR idx)).length) ∧
        (∀ i j : Fin L.length, i.val < j.val ↔
          blkR i < blkR j ∨ (blkR i = blkR j ∧ blkK i < blkK j)) ∧
        (∀ i j : Fin L.length, i.val + 1 = j.val ↔
          (blkR i = blkR j ∧ blkK i + 1 = blkK j) ∨
          (blkR i + 1 = blkR j ∧ blkK i + 1 = (secBlk (blkR i)).length ∧ blkK j = 0)) := by
    intro α num_sec secBlk hPos hBlk2
    classical
    let pref : ℕ → List α := fun r => (List.range r).flatMap secBlk
    let off : ℕ → ℕ := fun r => (pref r).length
    have hPrefSucc : ∀ r : ℕ, pref (r + 1) = pref r ++ secBlk r := by
      intro r
      simp only [pref, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    have hOff0 : off 0 = 0 := rfl
    have hOffSucc : ∀ r : ℕ, off (r + 1) = off r + (secBlk r).length := by
      intro r
      dsimp only [off]
      rw [hPrefSucc r, List.length_append]
    have hOffGe2 : ∀ r : ℕ, r ≤ num_sec → 2 * r ≤ off r := by
      intro r hr
      induction r with
      | zero => omega
      | succ m ih =>
        have hm := hBlk2 m (by omega)
        have ihm := ih (by omega)
        rw [hOffSucc m]
        omega
    have hOffMono : ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ ≤ num_sec →
        off (r₁ + 1) ≤ off r₂ ∧ (off (r₁ + 1) = off r₂ → r₁ + 1 = r₂) := by
      intro r₁ r₂ hlt hle
      induction r₂ with
      | zero => omega
      | succ m ih =>
        by_cases hrm : r₁ < m
        · obtain ⟨ih1, _⟩ := ih hrm (by omega)
          have hm2 := hBlk2 m (by omega)
          rw [hOffSucc m]
          exact ⟨by omega, fun heq => by omega⟩
        · have hEq : r₁ = m := by omega
          subst hEq
          exact ⟨le_rfl, fun _ => rfl⟩
    have hDecompAux : ∀ n : ℕ, n ≤ num_sec → ∀ (m : ℕ) (hm : m < (pref n).length),
        ∃ r < n, ∃ hk : m - off r < (secBlk r).length,
          off r ≤ m ∧ (pref n)[m]'hm = (secBlk r)[m - off r]'hk := by
      intro n hn
      induction n with
      | zero =>
        intro m hm
        simp [pref] at hm
      | succ n ih =>
        intro m hm
        have hm' : m < off n + (secBlk n).length := by
          have := hOffSucc n
          dsimp only [off] at this ⊢
          omega
        by_cases hlt : m < off n
        · obtain ⟨r, hr, hk, hle, hget⟩ := ih (by omega) m hlt
          refine ⟨r, by omega, hk, hle, ?_⟩
          have hlen_n : m < (pref n).length := hlt
          have hEqGet : (pref (n + 1))[m]'hm =
              (pref n ++ secBlk n)[m]'(by rw [List.length_append]; exact hm') := by
            congr 1
            exact hPrefSucc n
          rw [hEqGet, List.getElem_append_left hlen_n]
          exact hget
        · have hge : off n ≤ m := by omega
          have hk : m - off n < (secBlk n).length := by omega
          refine ⟨n, by omega, hk, hge, ?_⟩
          have hEqGet : (pref (n + 1))[m]'hm =
              (pref n ++ secBlk n)[m]'(by rw [List.length_append]; exact hm') := by
            congr 1
            exact hPrefSucc n
          rw [hEqGet, List.getElem_append_right hge]
    dsimp only
    refine ⟨hOffGe2 num_sec le_rfl, ?_⟩
    let L := (List.range num_sec).flatMap secBlk
    have hEx : ∀ idx : Fin L.length, ∃ r < num_sec,
        ∃ hk : idx.val - off r < (secBlk r).length,
          off r ≤ idx.val ∧ L[idx.val]'idx.isLt = (secBlk r)[idx.val - off r]'hk :=
      fun idx => hDecompAux num_sec le_rfl idx.val idx.isLt
    let blkR : Fin L.length → ℕ := fun idx => Classical.choose (hEx idx)
    let blkK : Fin L.length → ℕ := fun idx => idx.val - off (blkR idx)
    have hSpec : ∀ idx : Fin L.length,
        blkR idx < num_sec ∧
        blkK idx < (secBlk (blkR idx)).length ∧
        idx.val = off (blkR idx) + blkK idx ∧
        ∃ hk : blkK idx < (secBlk (blkR idx)).length,
          L[idx.val]'idx.isLt = (secBlk (blkR idx))[blkK idx]'hk := by
      intro idx
      rcases Classical.choose_spec (hEx idx) with ⟨hr, hk, hle, hget⟩
      exact ⟨hr, hk, by dsimp only [blkK, blkR] at *; omega, hk, hget⟩
    refine ⟨blkR, blkK, fun idx => ⟨(hSpec idx).1, (hSpec idx).2.2.2⟩, ?_, ?_, ?_, ?_⟩
    · intro idx
      obtain ⟨hr, hk, hval, _⟩ := hSpec idx
      constructor
      · intro h0
        by_cases hr0 : blkR idx = 0
        · rw [hr0, hOff0] at hval
          exact ⟨hr0, by omega⟩
        · have hge := (hOffMono 0 (blkR idx) (by omega) (by omega)).1
          rw [hOffSucc 0, hOff0] at hge
          have h2 := hBlk2 0 (by omega)
          omega
      · rintro ⟨hr0, hk0⟩
        rw [hval, hr0, hk0, hOff0]
    · intro idx
      obtain ⟨hr, hk, hval, _⟩ := hSpec idx
      change idx.val + 1 = off num_sec ↔
        blkR idx + 1 = num_sec ∧ blkK idx + 1 = (secBlk (blkR idx)).length
      constructor
      · intro hlast
        by_cases hr_last : blkR idx + 1 = num_sec
        · have hoff_eq : off num_sec = off (blkR idx) + (secBlk (blkR idx)).length := by
            rw [← hr_last, hOffSucc]
          exact ⟨hr_last, by omega⟩
        · have hlt_s : blkR idx + 1 < num_sec := by omega
          have hge := (hOffMono (blkR idx + 1) num_sec hlt_s le_rfl).1
          rw [hOffSucc (blkR idx + 1), hOffSucc (blkR idx)] at hge
          have h2 := hBlk2 (blkR idx + 1) hlt_s
          omega
      · rintro ⟨hr_last, hk_last⟩
        have hoff_eq : off num_sec = off (blkR idx) + (secBlk (blkR idx)).length := by
          rw [← hr_last, hOffSucc]
        omega
    · intro i j
      obtain ⟨hri, hki, hvi, _⟩ := hSpec i
      obtain ⟨hrj, hkj, hvj, _⟩ := hSpec j
      constructor
      · intro hij
        rcases lt_trichotomy (blkR i) (blkR j) with hlt | heq | hgt
        · exact Or.inl hlt
        · right
          refine ⟨heq, ?_⟩
          rw [hvi, hvj, heq] at hij
          omega
        · exfalso
          have hge := (hOffMono (blkR j) (blkR i) hgt (by omega)).1
          rw [hOffSucc] at hge
          omega
      · rintro (hlt | ⟨heq, hklt⟩)
        · have hge := (hOffMono (blkR i) (blkR j) hlt (by omega)).1
          rw [hOffSucc] at hge
          omega
        · rw [hvi, hvj, heq]
          omega
    · intro i j
      obtain ⟨hri, hki, hvi, _⟩ := hSpec i
      obtain ⟨hrj, hkj, hvj, _⟩ := hSpec j
      constructor
      · intro hij
        rcases lt_trichotomy (blkR i) (blkR j) with hlt | heq | hgt
        · right
          have ⟨hge, heq_imp⟩ := hOffMono (blkR i) (blkR j) hlt (by omega)
          have hsucc := hOffSucc (blkR i)
          have hoff_eq : off (blkR i + 1) = off (blkR j) := by omega
          exact ⟨heq_imp hoff_eq, by omega, by omega⟩
        · left
          rw [hvi, hvj, heq] at hij
          exact ⟨heq, by omega⟩
        · exfalso
          have hge := (hOffMono (blkR j) (blkR i) hgt (by omega)).1
          rw [hOffSucc] at hge
          omega
      · rintro (⟨heq, hkeq⟩ | ⟨hreq, hklast, hkj0⟩)
        · rw [hvi, hvj, heq]
          omega
        · rw [hvi, hvj, ← hreq, hOffSucc, hkj0]
          omega
  have hSecSubdiv : ∀ (q_u q_w1 q_w2 : ℝ × ℝ) (N₁ N₂ : ℕ),
      0 < det2D (q_w1 - q_u) (q_w2 - q_u) → 1 ≤ N₁ → 1 ≤ N₂ →
      let m₁ := (1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q_w1
      let m₂ := (1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q_w2
      let c_τ := (1 / 3 : ℝ) • q_u + (1 / 3 : ℝ) • q_w1 + (1 / 3 : ℝ) • q_w2
      let secSegs : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
        ((List.range N₁).map (fun k =>
          (wallFanPt2D m₁ c_τ N₁ k, wallFanPt2D m₁ c_τ N₁ (k + 1)))) ++
        ((List.range N₂).reverse.map (fun k =>
          (wallFanPt2D m₂ c_τ N₂ (k + 1), wallFanPt2D m₂ c_τ N₂ k)))
      secSegs.length = N₁ + N₂ ∧
      (∀ h0 : 0 < secSegs.length, (secSegs[0]'h0).1 = m₁) ∧
      (∀ hL : 0 < secSegs.length,
        (secSegs[secSegs.length - 1]'(Nat.sub_lt hL Nat.zero_lt_one)).2 = m₂) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < secSegs.length,
        (secSegs[k]'(Nat.lt_of_succ_lt hk)).2 = (secSegs[k + 1]'hk).1) ∧
      segment ℝ m₁ c_τ ∪ segment ℝ m₂ c_τ = (⋃ seg ∈ secSegs, segment ℝ seg.1 seg.2) ∧
      triHull2D (q_u, m₁, c_τ) ∪ triHull2D (q_u, m₂, c_τ) =
        (⋃ seg ∈ secSegs, triHull2D (q_u, seg.1, seg.2)) ∧
      (∀ seg ∈ secSegs, seg.1 ≠ seg.2 ∧ 0 < det2D (seg.1 - q_u) (seg.2 - q_u)) ∧
      (∀ k : Fin secSegs.length,
        (k.val < N₁ →
          segment ℝ (secSegs[k.val]'k.isLt).1 (secSegs[k.val]'k.isLt).2 ⊆ segment ℝ m₁ c_τ ∧
          (m₁ ∈ segment ℝ (secSegs[k.val]'k.isLt).1 (secSegs[k.val]'k.isLt).2 → k.val = 0)) ∧
        (N₁ ≤ k.val →
          segment ℝ (secSegs[k.val]'k.isLt).1 (secSegs[k.val]'k.isLt).2 ⊆ segment ℝ m₂ c_τ ∧
          (m₂ ∈ segment ℝ (secSegs[k.val]'k.isLt).1 (secSegs[k.val]'k.isLt).2 →
            k.val + 1 = secSegs.length))) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < secSegs.length,
        segment ℝ (secSegs[k]'(Nat.lt_of_succ_lt hk)).1 (secSegs[k]'(Nat.lt_of_succ_lt hk)).2 ∩
          segment ℝ (secSegs[k + 1]'hk).1 (secSegs[k + 1]'hk).2 ⊆
          {(secSegs[k]'(Nat.lt_of_succ_lt hk)).2}) ∧
      (∀ a b : Fin secSegs.length, a.val + 1 < b.val →
        Disjoint (segment ℝ (secSegs[a.val]'a.isLt).1 (secSegs[a.val]'a.isLt).2)
                 (segment ℝ (secSegs[b.val]'b.isLt).1 (secSegs[b.val]'b.isLt).2)) := by
    intro q_u q_w1 q_w2 N₁ N₂ hD hN₁ hN₂
    let m₁ := (1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q_w1
    let m₂ := (1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q_w2
    let c_τ := (1 / 3 : ℝ) • q_u + (1 / 3 : ℝ) • q_w1 + (1 / 3 : ℝ) • q_w2
    let L₁ : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (List.range N₁).map (fun k => (wallFanPt2D m₁ c_τ N₁ k, wallFanPt2D m₁ c_τ N₁ (k + 1)))
    let L₂ : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (List.range N₂).reverse.map (fun k => (wallFanPt2D m₂ c_τ N₂ (k + 1), wallFanPt2D m₂ c_τ N₂ k))
    let secSegs := L₁ ++ L₂
    have hTriHullIff : ∀ (a b c p : ℝ × ℝ), p ∈ triHull2D (a, b, c) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          p = α • a + β • b + γ • c := by
      intro a b c p
      constructor
      · intro hp
        let S : Set (ℝ × ℝ) := {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
          α + β + γ = 1 ∧ q = α • a + β • b + γ • c}
        have hSub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ S := by
          rintro q (rfl | rfl | rfl)
          · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
          · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
          · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
        have hConv : Convex ℝ S := by
          rintro q₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
                 q₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ r₁ r₂ hr₁ hr₂ hrsum
          refine ⟨r₁ * α₁ + r₂ * α₂, r₁ * β₁ + r₂ * β₂, r₁ * γ₁ + r₂ * γ₂,
            add_nonneg (mul_nonneg hr₁ hα₁) (mul_nonneg hr₂ hα₂),
            add_nonneg (mul_nonneg hr₁ hβ₁) (mul_nonneg hr₂ hβ₂),
            add_nonneg (mul_nonneg hr₁ hγ₁) (mul_nonneg hr₂ hγ₂),
            by calc (r₁ * α₁ + r₂ * α₂) + (r₁ * β₁ + r₂ * β₂) + (r₁ * γ₁ + r₂ * γ₂)
                = r₁ * (α₁ + β₁ + γ₁) + r₂ * (α₂ + β₂ + γ₂) := by ring
              _ = 1 := by rw [hsum₁, hsum₂, mul_one, mul_one, hrsum], ?_⟩
          exact Prod.ext
            (by simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring)
            (by simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring)
        exact convexHull_min hSub hConv hp
      · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
        have ha_in : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hb_in : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hc_in : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hC := convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))
        rcases eq_or_lt_of_le (add_nonneg hβ hγ) with h0 | hpos
        · have hb0 : β = 0 := by linarith
          have hc0 : γ = 0 := by linarith
          have ha1 : α = 1 := by linarith
          rw [ha1, hb0, hc0]; simpa using ha_in
        · have hne : β + γ ≠ 0 := ne_of_gt hpos
          have hq : (β / (β + γ)) • b + (γ / (β + γ)) • c ∈ triHull2D (a, b, c) :=
            hC hb_in hc_in (div_nonneg hβ (le_of_lt hpos)) (div_nonneg hγ (le_of_lt hpos))
              (by rw [← add_div, div_self hne])
          have hp_in := hC ha_in hq hα (le_of_lt hpos) (by linarith)
          have hEq : α • a + β • b + γ • c =
              α • a + (β + γ) • ((β / (β + γ)) • b + (γ / (β + γ)) • c) := by
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne,
                mul_div_cancel₀ _ hne, ← add_assoc]
          rwa [hEq]
    have hPt0 : ∀ (A B : ℝ × ℝ) (N : ℕ), wallFanPt2D A B N 0 = A := by
      intro A B N; simp [wallFanPt2D]
    have hPtN : ∀ (A B : ℝ × ℝ) (N : ℕ), 1 ≤ N → wallFanPt2D A B N N = B := by
      intro A B N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      unfold wallFanPt2D
      rw [div_self hN0, sub_self, zero_smul, one_smul, zero_add]
    have hDetMC : det2D (m₁ - c_τ) (m₂ - c_τ) ≠ 0 := by
      have hEq : det2D (m₁ - c_τ) (m₂ - c_τ) * (-12) = det2D (q_w1 - q_u) (q_w2 - q_u) := by
        simp only [m₁, m₂, c_τ, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      intro h0
      rw [h0, zero_mul] at hEq
      linarith
    have hm₁_ne_c : m₁ ≠ c_τ := by
      intro h; apply hDetMC; rw [h]; simp [det2D]
    have hm₂_ne_c : m₂ ≠ c_τ := by
      intro h; apply hDetMC; rw [h]; simp [det2D]
    have hOneSeg : ∀ (A B : ℝ × ℝ) (N : ℕ), A ≠ B → 1 ≤ N →
        (∀ k < N, ∀ p ∈ segment ℝ (wallFanPt2D A B N k) (wallFanPt2D A B N (k + 1)),
          ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
            (k : ℝ) ≤ (N : ℝ) * lam ∧ (N : ℝ) * lam ≤ (k : ℝ) + 1 ∧
            p = (1 - lam) • A + lam • B) ∧
        (∀ lam₁ lam₂ : ℝ, (1 - lam₁) • A + lam₁ • B = (1 - lam₂) • A + lam₂ • B → lam₁ = lam₂) ∧
        segment ℝ A B = (⋃ k ∈ List.range N,
          segment ℝ (wallFanPt2D A B N k) (wallFanPt2D A B N (k + 1))) ∧
        triHull2D (q_u, A, B) = (⋃ k ∈ List.range N,
          triHull2D (q_u, wallFanPt2D A B N k, wallFanPt2D A B N (k + 1))) := by
      intro A B N hAB hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
      have hSubParam : ∀ k < N, ∀ p ∈ segment ℝ (wallFanPt2D A B N k) (wallFanPt2D A B N (k + 1)),
          ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
            (k : ℝ) ≤ (N : ℝ) * lam ∧ (N : ℝ) * lam ≤ (k : ℝ) + 1 ∧
            p = (1 - lam) • A + lam • B := by
        intro k hk p ⟨a, b, ha, hb, hab, hp_eq⟩
        let lam : ℝ := ((k : ℝ) + b) / (N : ℝ)
        have hk_le : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
        have hNlam : (N : ℝ) * lam = (k : ℝ) + b := mul_div_cancel₀ _ hN_ne
        have ha_eq : a = 1 - b := by linarith
        refine ⟨lam, div_nonneg (by positivity) (le_of_lt hN_pos),
          (div_le_one hN_pos).mpr (by linarith), by linarith, by linarith, ?_⟩
        rw [← hp_eq, ha_eq]
        exact Prod.ext
          (by
            simp only [wallFanPt2D, lam, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
            push_cast; ring)
          (by
            simp only [wallFanPt2D, lam, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
            push_cast; ring)
      have hUniq : ∀ lam₁ lam₂ : ℝ,
          (1 - lam₁) • A + lam₁ • B = (1 - lam₂) • A + lam₂ • B → lam₁ = lam₂ := by
        intro lam₁ lam₂ hEq
        have h0 : (lam₁ - lam₂) • (B - A) = 0 :=
          Prod.ext
            (by
              have := congrArg Prod.fst hEq
              simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul, Prod.fst_zero] at this ⊢
              linarith)
            (by
              have := congrArg Prod.snd hEq
              simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_sub, smul_eq_mul, Prod.snd_zero] at this ⊢
              linarith)
        rcases smul_eq_zero.mp h0 with h1 | h2
        · linarith
        · exact absurd (sub_eq_zero.mp h2).symm hAB
      have hSegCover : segment ℝ A B = (⋃ k ∈ List.range N,
          segment ℝ (wallFanPt2D A B N k) (wallFanPt2D A B N (k + 1))) := by
        refine Set.Subset.antisymm ?_ ?_
        · rintro p ⟨a, lam, ha, hlam, hsum, rfl⟩
          have ha_eq : a = 1 - lam := by linarith
          let s : ℝ := (N : ℝ) * lam
          have hs0 : 0 ≤ s := mul_nonneg (le_of_lt hN_pos) hlam
          have hsN : s ≤ (N : ℝ) := by
            calc s = (N : ℝ) * lam := rfl
              _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hN_pos)
              _ = (N : ℝ) := mul_one _
          let k : ℕ := min (N - 1) (Int.floor s).toNat
          have hk_lt : k < N := by dsimp [k]; omega
          let α : ℝ := s - (k : ℝ)
          have hfl0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
          have htoNat : ((Int.floor s).toNat : ℝ) = (Int.floor s : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hfl0
          have hα0 : 0 ≤ α := by
            have hkle : (k : ℝ) ≤ ((Int.floor s).toNat : ℝ) := by
              exact_mod_cast min_le_right (N - 1) (Int.floor s).toNat
            dsimp [α]
            linarith [Int.floor_le s]
          have hα1 : α ≤ 1 := by
            by_cases hcase : (Int.floor s).toNat ≤ N - 1
            · have hk_eq : k = (Int.floor s).toNat := min_eq_right hcase
              have hk_r : (k : ℝ) = (Int.floor s : ℝ) := by rw [hk_eq, htoNat]
              dsimp [α]
              linarith [Int.lt_floor_add_one s]
            · have hk_eq : k = N - 1 := min_eq_left (by omega)
              have hgeN : N ≤ (Int.floor s).toNat := by omega
              have hgeN_r : (N : ℝ) ≤ (Int.floor s : ℝ) := by
                rw [← htoNat]; exact_mod_cast hgeN
              have hs_eq : s = (N : ℝ) := le_antisymm hsN (le_trans hgeN_r (Int.floor_le s))
              have hk_r : (k : ℝ) = (N : ℝ) - 1 := by
                rw [hk_eq, Nat.cast_sub hN, Nat.cast_one]
              dsimp [α]
              linarith
          refine Set.mem_iUnion₂.mpr ⟨k, List.mem_range.mpr hk_lt,
            1 - α, α, by linarith, hα0, by ring, ?_⟩
          rw [ha_eq]
          have hs_div : ((k : ℝ) + α) / (N : ℝ) = lam := by
            dsimp [α, s]
            have : (k : ℝ) + ((N : ℝ) * lam - (k : ℝ)) = (N : ℝ) * lam := by ring
            rw [this, mul_div_cancel_left₀ _ hN_ne]
          exact Prod.ext
            (by
              calc ((1 - α) • wallFanPt2D A B N k + α • wallFanPt2D A B N (k + 1)).1
                  = (1 - ((k : ℝ) + α) / (N : ℝ)) * A.1 + (((k : ℝ) + α) / (N : ℝ)) * B.1 := by
                    simp only [wallFanPt2D, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
                    push_cast; ring
                _ = ((1 - lam) • A + lam • B).1 := by rw [hs_div]; rfl)
            (by
              calc ((1 - α) • wallFanPt2D A B N k + α • wallFanPt2D A B N (k + 1)).2
                  = (1 - ((k : ℝ) + α) / (N : ℝ)) * A.2 + (((k : ℝ) + α) / (N : ℝ)) * B.2 := by
                    simp only [wallFanPt2D, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
                    push_cast; ring
                _ = ((1 - lam) • A + lam • B).2 := by rw [hs_div]; rfl)
        · intro p hp
          obtain ⟨k, hk_mem, hp_k⟩ := Set.mem_iUnion₂.mp hp
          obtain ⟨lam, h0, h1, _, _, rfl⟩ := hSubParam k (List.mem_range.mp hk_mem) p hp_k
          exact ⟨1 - lam, lam, by linarith, h0, by ring, rfl⟩
      refine ⟨hSubParam, hUniq, hSegCover, ?_⟩
      refine Set.Subset.antisymm ?_ ?_
      · intro p hp
        obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hsum, rfl⟩ := (hTriHullIff q_u A B p).mp hp
        rcases eq_or_lt_of_le (add_nonneg hμ₁ hμ₂) with h0 | hpos
        · have h1 : μ₁ = 0 := by linarith
          have h2 : μ₂ = 0 := by linarith
          have h0' : μ₀ = 1 := by linarith
          refine Set.mem_iUnion₂.mpr ⟨0, List.mem_range.mpr (by omega), ?_⟩
          rw [hTriHullIff]
          exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by rw [h0', h1, h2]; simp⟩
        · have hne : μ₁ + μ₂ ≠ 0 := ne_of_gt hpos
          let q := (μ₁ / (μ₁ + μ₂)) • A + (μ₂ / (μ₁ + μ₂)) • B
          have hq_seg : q ∈ segment ℝ A B :=
            ⟨μ₁ / (μ₁ + μ₂), μ₂ / (μ₁ + μ₂), div_nonneg hμ₁ (le_of_lt hpos),
             div_nonneg hμ₂ (le_of_lt hpos), by rw [← add_div, div_self hne], rfl⟩
          rw [hSegCover] at hq_seg
          obtain ⟨k, hk_mem, a, b, ha, hb, hab, hq_k⟩ := Set.mem_iUnion₂.mp hq_seg
          refine Set.mem_iUnion₂.mpr ⟨k, hk_mem, ?_⟩
          rw [hTriHullIff]
          refine ⟨μ₀, (μ₁ + μ₂) * a, (μ₁ + μ₂) * b, hμ₀,
            mul_nonneg (le_of_lt hpos) ha, mul_nonneg (le_of_lt hpos) hb,
            by calc μ₀ + (μ₁ + μ₂) * a + (μ₁ + μ₂) * b
                = μ₀ + (μ₁ + μ₂) * (a + b) := by ring
              _ = 1 := by rw [hab, mul_one, ← add_assoc, hsum], ?_⟩
          have hScale : μ₁ • A + μ₂ • B = (μ₁ + μ₂) • q := by
            dsimp only [q]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]
          rw [add_assoc, hScale, ← hq_k, smul_add, smul_smul, smul_smul, ← add_assoc]
      · intro p hp
        obtain ⟨k, hk_mem, hp_k⟩ := Set.mem_iUnion₂.mp hp
        have hk := List.mem_range.mp hk_mem
        obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hTriHullIff _ _ _ p).mp hp_k
        obtain ⟨lam₁, hl10, _, _, _, hP1⟩ :=
          hSubParam k hk _ (left_mem_segment ℝ (wallFanPt2D A B N k) (wallFanPt2D A B N (k + 1)))
        obtain ⟨lam₂, hl20, _, _, _, hP2⟩ :=
          hSubParam k hk _ (right_mem_segment ℝ (wallFanPt2D A B N k) (wallFanPt2D A B N (k + 1)))
        rw [hTriHullIff]
        refine ⟨α, β * (1 - lam₁) + γ * (1 - lam₂), β * lam₁ + γ * lam₂, hα,
          add_nonneg (mul_nonneg hβ (by linarith)) (mul_nonneg hγ (by linarith)),
          add_nonneg (mul_nonneg hβ hl10) (mul_nonneg hγ hl20),
          by calc α + (β * (1 - lam₁) + γ * (1 - lam₂)) + (β * lam₁ + γ * lam₂)
              = α + β + γ := by ring
            _ = 1 := hsum, ?_⟩
        rw [hP1, hP2]
        exact Prod.ext
          (by simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring)
          (by simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring)
    obtain ⟨hParam1, hUniq1, hSegCov1, hTriCov1⟩ := hOneSeg m₁ c_τ N₁ hm₁_ne_c hN₁
    obtain ⟨hParam2, hUniq2, hSegCov2, hTriCov2⟩ := hOneSeg m₂ c_τ N₂ hm₂_ne_c hN₂
    have hCrossMC : ∀ p ∈ segment ℝ m₁ c_τ ∩ segment ℝ m₂ c_τ, p = c_τ := by
      rintro p ⟨⟨a₁, b₁, ha₁, hb₁, hsum₁, hp₁⟩, ⟨a₂, b₂, ha₂, hb₂, hsum₂, hp₂⟩⟩
      have hb1' : b₁ = 1 - a₁ := by linarith
      have hb2' : b₂ = 1 - a₂ := by linarith
      have hVec : a₁ • (m₁ - c_τ) = a₂ • (m₂ - c_τ) :=
        Prod.ext
          (by
            have h := congrArg Prod.fst (hp₁.trans hp₂.symm)
            simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul] at h ⊢
            rw [hb1', hb2'] at h
            linarith)
          (by
            have h := congrArg Prod.snd (hp₁.trans hp₂.symm)
            simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_sub, smul_eq_mul] at h ⊢
            rw [hb1', hb2'] at h
            linarith)
      have hDet0 : a₁ * det2D (m₁ - c_τ) (m₂ - c_τ) = 0 := by
        calc a₁ * det2D (m₁ - c_τ) (m₂ - c_τ)
            = det2D (a₁ • (m₁ - c_τ)) (m₂ - c_τ) := by
              simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          _ = det2D (a₂ • (m₂ - c_τ)) (m₂ - c_τ) := by rw [hVec]
          _ = 0 := by
              simp only [det2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have ha1_0 : a₁ = 0 := (mul_eq_zero.mp hDet0).resolve_right hDetMC
      have hb1_1 : b₁ = 1 := by linarith
      rw [← hp₁, ha1_0, hb1_1, zero_smul, one_smul, zero_add]
    have hL₁_len : L₁.length = N₁ := by simp [L₁]
    have hL₂_len : L₂.length = N₂ := by simp [L₂]
    have hSecLen : secSegs.length = N₁ + N₂ := by
      dsimp only [secSegs]; rw [List.length_append, hL₁_len, hL₂_len]
    have hGet1 : ∀ (k : ℕ) (hk : k < secSegs.length), k < N₁ →
        secSegs[k]'hk =
          (wallFanPt2D m₁ c_τ N₁ k, wallFanPt2D m₁ c_τ N₁ (k + 1)) := by
      intro k hk hk1
      dsimp only [secSegs]
      rw [List.getElem_append_left (by rw [hL₁_len]; exact hk1)]
      dsimp only [L₁]
      simp [List.getElem_map, List.getElem_range]
    have hGet2 : ∀ (k : ℕ) (hk : k < secSegs.length), N₁ ≤ k →
        let r := N₂ - 1 - (k - N₁)
        secSegs[k]'hk =
          (wallFanPt2D m₂ c_τ N₂ (r + 1), wallFanPt2D m₂ c_τ N₂ r) := by
      intro k hk hk1
      dsimp only [secSegs]
      rw [List.getElem_append_right (by rw [hL₁_len]; exact hk1)]
      dsimp only [L₂]
      rw [List.getElem_map, List.getElem_reverse]
      simp only [hL₁_len, List.length_range, List.getElem_range]
    have hGetIdx : ∀ {α : Type} (M : List α) {i₁ i₂ : ℕ}
        (hi : i₁ = i₂) (h1 : i₁ < M.length) (h2 : i₂ < M.length),
        M[i₁]'h1 = M[i₂]'h2 := by
      rintro α M i₁ _ rfl _ _; rfl
    change secSegs.length = N₁ + N₂ ∧
      (∀ h0 : 0 < secSegs.length, (secSegs[0]'h0).1 = m₁) ∧
      (∀ hL : 0 < secSegs.length,
        (secSegs[secSegs.length - 1]'(Nat.sub_lt hL Nat.zero_lt_one)).2 = m₂) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < secSegs.length,
        (secSegs[k]'(Nat.lt_of_succ_lt hk)).2 = (secSegs[k + 1]'hk).1) ∧
      segment ℝ m₁ c_τ ∪ segment ℝ m₂ c_τ = (⋃ seg ∈ secSegs, segment ℝ seg.1 seg.2) ∧
      triHull2D (q_u, m₁, c_τ) ∪ triHull2D (q_u, m₂, c_τ) =
        (⋃ seg ∈ secSegs, triHull2D (q_u, seg.1, seg.2)) ∧
      (∀ seg ∈ secSegs, seg.1 ≠ seg.2 ∧ 0 < det2D (seg.1 - q_u) (seg.2 - q_u)) ∧
      (∀ k : Fin secSegs.length,
        (k.val < N₁ →
          segment ℝ (secSegs[k.val]'k.isLt).1 (secSegs[k.val]'k.isLt).2 ⊆ segment ℝ m₁ c_τ ∧
          (m₁ ∈ segment ℝ (secSegs[k.val]'k.isLt).1 (secSegs[k.val]'k.isLt).2 → k.val = 0)) ∧
        (N₁ ≤ k.val →
          segment ℝ (secSegs[k.val]'k.isLt).1 (secSegs[k.val]'k.isLt).2 ⊆ segment ℝ m₂ c_τ ∧
          (m₂ ∈ segment ℝ (secSegs[k.val]'k.isLt).1 (secSegs[k.val]'k.isLt).2 →
            k.val + 1 = secSegs.length))) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < secSegs.length,
        segment ℝ (secSegs[k]'(Nat.lt_of_succ_lt hk)).1 (secSegs[k]'(Nat.lt_of_succ_lt hk)).2 ∩
          segment ℝ (secSegs[k + 1]'hk).1 (secSegs[k + 1]'hk).2 ⊆
          {(secSegs[k]'(Nat.lt_of_succ_lt hk)).2}) ∧
      (∀ a b : Fin secSegs.length, a.val + 1 < b.val →
        Disjoint (segment ℝ (secSegs[a.val]'a.isLt).1 (secSegs[a.val]'a.isLt).2)
                 (segment ℝ (secSegs[b.val]'b.isLt).1 (secSegs[b.val]'b.isLt).2))
    refine ⟨hSecLen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      rw [hGet1 0 h0 (by omega), hPt0]
    · intro hL
      have hIdx : secSegs.length - 1 = N₁ + N₂ - 1 := by rw [hSecLen]
      rw [hGetIdx secSegs hIdx _ (by omega), hGet2 (N₁ + N₂ - 1) (by omega) (by omega)]
      dsimp only
      rw [show N₂ - 1 - (N₁ + N₂ - 1 - N₁) = 0 by omega, hPt0]
    · intro k hk
      by_cases h1 : k + 1 < N₁
      · rw [hGet1 k (Nat.lt_of_succ_lt hk) (by omega), hGet1 (k + 1) hk h1]
      · by_cases h2 : k < N₁
        · have hk_eq : k = N₁ - 1 := by omega
          have hk1_eq : k + 1 = N₁ := by omega
          rw [hGetIdx secSegs hk_eq (Nat.lt_of_succ_lt hk) (by omega),
              hGetIdx secSegs hk1_eq hk (by omega),
              hGet1 (N₁ - 1) (by omega) (by omega), hGet2 N₁ (by omega) le_rfl]
          dsimp only
          rw [show N₁ - 1 + 1 = N₁ by omega,
              show N₂ - 1 - (N₁ - N₁) + 1 = N₂ by omega,
              hPtN m₁ c_τ N₁ hN₁, hPtN m₂ c_τ N₂ hN₂]
        · rw [hGet2 k (Nat.lt_of_succ_lt hk) (by omega), hGet2 (k + 1) hk (by omega)]
          dsimp only
          rw [show N₂ - 1 - (k + 1 - N₁) + 1 = N₂ - 1 - (k - N₁) by omega]
    · rw [hSegCov1, hSegCov2]
      dsimp only [secSegs, L₁, L₂]
      ext p
      simp only [Set.mem_union, Set.mem_iUnion, List.mem_append, List.mem_map,
        List.mem_reverse, List.mem_range]
      constructor
      · rintro (⟨k, hk, hp⟩ | ⟨k, hk, hp⟩)
        · exact ⟨_, Or.inl ⟨k, hk, rfl⟩, hp⟩
        · exact ⟨_, Or.inr ⟨k, hk, rfl⟩, by rwa [segment_symm]⟩
      · rintro ⟨seg, (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩), hp⟩
        · exact Or.inl ⟨k, hk, hp⟩
        · exact Or.inr ⟨k, hk, by rwa [segment_symm] at hp⟩
    · rw [hTriCov1, hTriCov2]
      have hSwapTri : ∀ A B : ℝ × ℝ, triHull2D (q_u, B, A) = triHull2D (q_u, A, B) := by
        intro A B
        unfold triHull2D
        congr 1
        ext x; simp [or_left_comm, or_comm]
      dsimp only [secSegs, L₁, L₂]
      ext p
      simp only [Set.mem_union, Set.mem_iUnion, List.mem_append, List.mem_map,
        List.mem_reverse, List.mem_range]
      constructor
      · rintro (⟨k, hk, hp⟩ | ⟨k, hk, hp⟩)
        · exact ⟨_, Or.inl ⟨k, hk, rfl⟩, hp⟩
        · exact ⟨_, Or.inr ⟨k, hk, rfl⟩, by dsimp only; rwa [hSwapTri]⟩
      · rintro ⟨seg, (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩), hp⟩
        · exact Or.inl ⟨k, hk, hp⟩
        · exact Or.inr ⟨k, hk, by dsimp only at hp; rwa [hSwapTri] at hp⟩
    · intro seg hseg
      dsimp only [secSegs, L₁, L₂] at hseg
      simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_range] at hseg
      have hPosDet : 0 < det2D (seg.1 - q_u) (seg.2 - q_u) := by
        rcases hseg with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
        · have hN1_pos : (0 : ℝ) < 6 * (N₁ : ℝ) := by
            have : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (by omega)
            linarith
          have hN1_ne : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hEq : det2D (wallFanPt2D m₁ c_τ N₁ k - q_u)
              (wallFanPt2D m₁ c_τ N₁ (k + 1) - q_u) * (6 * (N₁ : ℝ)) =
              det2D (q_w1 - q_u) (q_w2 - q_u) := by
            simp only [wallFanPt2D, m₁, c_τ, det2D, Prod.smul_fst, Prod.smul_snd,
              Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
            field_simp [hN1_ne]
            push_cast
            ring
          by_contra hle
          have hnp : det2D (wallFanPt2D m₁ c_τ N₁ k - q_u)
              (wallFanPt2D m₁ c_τ N₁ (k + 1) - q_u) * (6 * (N₁ : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (le_of_lt hN1_pos)
          linarith
        · have hN2_pos : (0 : ℝ) < 6 * (N₂ : ℝ) := by
            have : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr (by omega)
            linarith
          have hN2_ne : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hEq : det2D (wallFanPt2D m₂ c_τ N₂ (k + 1) - q_u)
              (wallFanPt2D m₂ c_τ N₂ k - q_u) * (6 * (N₂ : ℝ)) =
              det2D (q_w1 - q_u) (q_w2 - q_u) := by
            simp only [wallFanPt2D, m₂, c_τ, det2D, Prod.smul_fst, Prod.smul_snd,
              Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
            field_simp [hN2_ne]
            push_cast
            ring
          by_contra hle
          have hnp : det2D (wallFanPt2D m₂ c_τ N₂ (k + 1) - q_u)
              (wallFanPt2D m₂ c_τ N₂ k - q_u) * (6 * (N₂ : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (le_of_lt hN2_pos)
          linarith
      refine ⟨?_, hPosDet⟩
      intro heq
      rw [heq] at hPosDet
      dsimp [det2D] at hPosDet
      linarith
    · intro k
      refine ⟨?_, ?_⟩
      · intro hk1
        rw [hGet1 k.val k.isLt hk1]
        dsimp only
        refine ⟨?_, ?_⟩
        · intro p hp
          obtain ⟨lam, h0, _, _, _, rfl⟩ := hParam1 k.val hk1 p hp
          exact ⟨1 - lam, lam, by linarith, h0, by ring, rfl⟩
        · intro hm_in
          obtain ⟨lam, _, _, hlo, _, hEq⟩ := hParam1 k.val hk1 m₁ hm_in
          have hlam0 : lam = 0 := hUniq1 lam 0 (by simpa using hEq.symm)
          rw [hlam0, mul_zero] at hlo
          have hk0 : (k.val : ℝ) ≤ 0 := hlo
          exact_mod_cast le_antisymm hk0 (Nat.cast_nonneg _)
      · intro hk2
        have hr_lt : N₂ - 1 - (k.val - N₁) < N₂ := by omega
        rw [hGet2 k.val k.isLt hk2]
        dsimp only
        rw [segment_symm]
        refine ⟨?_, ?_⟩
        · intro p hp
          obtain ⟨lam, h0, _, _, _, rfl⟩ := hParam2 (N₂ - 1 - (k.val - N₁)) hr_lt p hp
          exact ⟨1 - lam, lam, by linarith, h0, by ring, rfl⟩
        · intro hm_in
          obtain ⟨lam, _, _, hlo, _, hEq⟩ := hParam2 (N₂ - 1 - (k.val - N₁)) hr_lt m₂ hm_in
          have hlam0 : lam = 0 := hUniq2 lam 0 (by simpa using hEq.symm)
          rw [hlam0, mul_zero] at hlo
          have hr0 : N₂ - 1 - (k.val - N₁) = 0 := by
            exact_mod_cast le_antisymm hlo (Nat.cast_nonneg _)
          omega
    · intro k hk
      intro p ⟨hp0, hp1⟩
      rw [Set.mem_singleton_iff]
      by_cases h1 : k + 1 < N₁
      · rw [hGet1 k (Nat.lt_of_succ_lt hk) (by omega)] at hp0 ⊢
        rw [hGet1 (k + 1) hk h1] at hp1
        obtain ⟨lam₁, _, _, _, hhi₁, hEq₁⟩ := hParam1 k (by omega) p hp0
        obtain ⟨lam₂, _, _, hlo₂, _, hEq₂⟩ := hParam1 (k + 1) h1 p hp1
        have hlam_eq : lam₁ = lam₂ := hUniq1 lam₁ lam₂ (hEq₁.symm.trans hEq₂)
        subst hlam_eq
        have hlo2' : (k : ℝ) + 1 ≤ (N₁ : ℝ) * lam₁ := by push_cast at hlo₂; linarith
        have hNlam : (N₁ : ℝ) * lam₁ = ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hN1_ne : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hlam_val : lam₁ = ((k + 1 : ℕ) : ℝ) / (N₁ : ℝ) := by
          rw [← hNlam, mul_div_cancel_left₀ _ hN1_ne]
        rw [hEq₁, hlam_val]
        rfl
      · by_cases h2 : k < N₁
        · have hk_eq : k = N₁ - 1 := by omega
          have hk1_eq : k + 1 = N₁ := by omega
          rw [hGetIdx secSegs hk_eq (Nat.lt_of_succ_lt hk) (by omega),
              hGet1 (N₁ - 1) (by omega) (by omega)] at hp0 ⊢
          rw [hGetIdx secSegs hk1_eq hk (by omega), hGet2 N₁ (by omega) le_rfl] at hp1
          dsimp only at hp0 hp1 ⊢
          rw [segment_symm] at hp1
          obtain ⟨lam₁, h0₁, _, _, _, hEq₁⟩ := hParam1 (N₁ - 1) (by omega) p hp0
          obtain ⟨lam₂, h0₂, _, _, _, hEq₂⟩ :=
            hParam2 (N₂ - 1 - (N₁ - N₁)) (by omega) p hp1
          have hp_c : p = c_τ := hCrossMC p
            ⟨by rw [hEq₁]; exact ⟨1 - lam₁, lam₁, by linarith, h0₁, by ring, rfl⟩,
             by rw [hEq₂]; exact ⟨1 - lam₂, lam₂, by linarith, h0₂, by ring, rfl⟩⟩
          rw [hp_c, show N₁ - 1 + 1 = N₁ by omega, hPtN m₁ c_τ N₁ hN₁]
        · let r := N₂ - 1 - (k + 1 - N₁)
          have hr1 : N₂ - 1 - (k - N₁) = r + 1 := by omega
          have hr_lt : r + 1 < N₂ := by omega
          rw [hGet2 k (Nat.lt_of_succ_lt hk) (by omega)] at hp0 ⊢
          rw [hGet2 (k + 1) hk (by omega)] at hp1
          dsimp only at hp0 hp1 ⊢
          rw [hr1] at hp0 ⊢
          rw [segment_symm] at hp0 hp1
          obtain ⟨lam₁, _, _, hlo₁, _, hEq₁⟩ := hParam2 (r + 1) hr_lt p hp0
          obtain ⟨lam₂, _, _, _, hhi₂, hEq₂⟩ := hParam2 r (by omega) p hp1
          have hlam_eq : lam₁ = lam₂ := hUniq2 lam₁ lam₂ (hEq₁.symm.trans hEq₂)
          subst hlam_eq
          have hlo1' : (r : ℝ) + 1 ≤ (N₂ : ℝ) * lam₁ := by push_cast at hlo₁; linarith
          have hNlam : (N₂ : ℝ) * lam₁ = ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hN2_ne : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hlam_val : lam₁ = ((r + 1 : ℕ) : ℝ) / (N₂ : ℝ) := by
            rw [← hNlam, mul_div_cancel_left₀ _ hN2_ne]
          rw [hEq₁, hlam_val]
          rfl
    · intro a b hab
      rw [Set.disjoint_left]
      intro p hpa hpb
      by_cases ha1 : a.val < N₁ <;> by_cases hb1 : b.val < N₁
      · rw [hGet1 a.val a.isLt ha1] at hpa
        rw [hGet1 b.val b.isLt hb1] at hpb
        obtain ⟨lam₁, _, _, _, hhi₁, hEq₁⟩ := hParam1 a.val ha1 p hpa
        obtain ⟨lam₂, _, _, hlo₂, _, hEq₂⟩ := hParam1 b.val hb1 p hpb
        have hlam : lam₁ = lam₂ := hUniq1 lam₁ lam₂ (hEq₁.symm.trans hEq₂)
        subst hlam
        have hlt_r : (a.val : ℝ) + 1 < (b.val : ℝ) := by exact_mod_cast hab
        linarith
      · rw [hGet1 a.val a.isLt ha1] at hpa
        rw [hGet2 b.val b.isLt (by omega)] at hpb
        dsimp only at hpa hpb
        rw [segment_symm] at hpb
        obtain ⟨lam₁, h0₁, _, _, hhi₁, hEq₁⟩ := hParam1 a.val ha1 p hpa
        obtain ⟨lam₂, h0₂, _, _, hhi₂, hEq₂⟩ := hParam2 (N₂ - 1 - (b.val - N₁)) (by omega) p hpb
        have hp_c : p = c_τ := hCrossMC p
          ⟨by rw [hEq₁]; exact ⟨1 - lam₁, lam₁, by linarith, h0₁, by ring, rfl⟩,
           by rw [hEq₂]; exact ⟨1 - lam₂, lam₂, by linarith, h0₂, by ring, rfl⟩⟩
        have hlam1_1 : lam₁ = 1 := hUniq1 lam₁ 1 (by rw [← hEq₁, hp_c]; simp)
        have hlam2_1 : lam₂ = 1 := hUniq2 lam₂ 1 (by rw [← hEq₂, hp_c]; simp)
        rw [hlam1_1, mul_one] at hhi₁
        rw [hlam2_1, mul_one] at hhi₂
        have ha_ge : N₁ ≤ a.val + 1 := by exact_mod_cast hhi₁
        have hrb_ge : N₂ ≤ N₂ - 1 - (b.val - N₁) + 1 := by exact_mod_cast hhi₂
        omega
      · omega
      · rw [hGet2 a.val a.isLt (by omega)] at hpa
        rw [hGet2 b.val b.isLt (by omega)] at hpb
        dsimp only at hpa hpb
        rw [segment_symm] at hpa hpb
        have hr_lt : (N₂ - 1 - (b.val - N₁)) + 1 < N₂ - 1 - (a.val - N₁) := by omega
        obtain ⟨lam₁, _, _, hlo₁, _, hEq₁⟩ :=
          hParam2 (N₂ - 1 - (a.val - N₁)) (by omega) p hpa
        obtain ⟨lam₂, _, _, _, hhi₂, hEq₂⟩ :=
          hParam2 (N₂ - 1 - (b.val - N₁)) (by omega) p hpb
        have hlam : lam₁ = lam₂ := hUniq2 lam₁ lam₂ (hEq₁.symm.trans hEq₂)
        subst hlam
        have hlt_r : ((N₂ - 1 - (b.val - N₁) : ℕ) : ℝ) + 1 <
            ((N₂ - 1 - (a.val - N₁) : ℕ) : ℝ) := by exact_mod_cast hr_lt
        linarith
  have hStarPoly : ∀ (q_u : ℝ × ℝ) (segs : List ((ℝ × ℝ) × (ℝ × ℝ))),
      (∀ seg ∈ segs, 0 < det2D (seg.1 - q_u) (seg.2 - q_u)) →
      (∀ k : ℕ, ∀ hk : k + 1 < segs.length,
        (segs[k]'(Nat.lt_of_succ_lt hk)).2 = (segs[k + 1]'hk).1) →
      (∀ k : ℕ, ∀ hk : k + 1 < segs.length,
        segment ℝ (segs[k]'(Nat.lt_of_succ_lt hk)).1 (segs[k]'(Nat.lt_of_succ_lt hk)).2 ∩
          segment ℝ (segs[k + 1]'hk).1 (segs[k + 1]'hk).2 ⊆
          {(segs[k]'(Nat.lt_of_succ_lt hk)).2}) →
      (3 ≤ segs.length →
        (∀ hne : 0 < segs.length,
          (segs[segs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 = (segs[0]'hne).1 ∧
          segment ℝ (segs[segs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).1
              (segs[segs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 ∩
            segment ℝ (segs[0]'hne).1 (segs[0]'hne).2 ⊆ {(segs[0]'hne).1}) →
        (∀ a b : Fin segs.length, a.val + 1 < b.val →
          ¬ (a.val = 0 ∧ b.val + 1 = segs.length) →
          Disjoint (segment ℝ (segs[a.val]'a.isLt).1 (segs[a.val]'a.isLt).2)
                   (segment ℝ (segs[b.val]'b.isLt).1 (segs[b.val]'b.isLt).2)) →
        IsPosOrientedSimplePoly2D (segs.map Prod.fst)) ∧
      (∀ hne : 0 < segs.length,
        let p_first := (segs[0]'hne).1
        let p_last := (segs[segs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2
        (∀ a b : Fin segs.length, a.val + 1 < b.val →
          Disjoint (segment ℝ (segs[a.val]'a.isLt).1 (segs[a.val]'a.isLt).2)
                   (segment ℝ (segs[b.val]'b.isLt).1 (segs[b.val]'b.isLt).2)) →
        segment ℝ q_u p_first ∩ segment ℝ p_last q_u ⊆ {q_u} →
        (∀ a : Fin segs.length,
          (a.val = 0 → segment ℝ q_u p_first ∩
            segment ℝ (segs[a.val]'a.isLt).1 (segs[a.val]'a.isLt).2 ⊆ {p_first}) ∧
          (0 < a.val → Disjoint (segment ℝ q_u p_first)
            (segment ℝ (segs[a.val]'a.isLt).1 (segs[a.val]'a.isLt).2))) →
        (∀ a : Fin segs.length,
          (a.val + 1 = segs.length →
            segment ℝ (segs[a.val]'a.isLt).1 (segs[a.val]'a.isLt).2 ∩
              segment ℝ p_last q_u ⊆ {p_last}) ∧
          (a.val + 1 < segs.length →
            Disjoint (segment ℝ (segs[a.val]'a.isLt).1 (segs[a.val]'a.isLt).2)
              (segment ℝ p_last q_u))) →
        IsPosOrientedSimplePoly2D ([q_u] ++ segs.map Prod.fst ++ [p_last])) := by
    intro q_u segs hDet hChain hAdj
    let inNegHalf : ℝ × ℝ → Prop := fun v => v.1 < 0 ∨ (v.1 = 0 ∧ v.2 < 0)
    have hLexIff : ∀ p q : ℝ × ℝ, LexLt2D p q ↔ inNegHalf (p - q) := by
      intro p q
      dsimp only [LexLt2D, inNegHalf, Prod.fst_sub, Prod.snd_sub]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith, by linarith⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith, by linarith⟩
    have hLexTrans : ∀ p q r : ℝ × ℝ, LexLt2D p q → LexLt2D q r → LexLt2D p r := by
      intro p q r hpq hqr
      rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, by linarith⟩
    have hLexTotal : ∀ p q : ℝ × ℝ, p ≠ q → LexLt2D p q ∨ LexLt2D q p := by
      intro p q hpq
      rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact absurd (Prod.ext h1 h2) hpq
        · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
      · exact Or.inr (Or.inl h1)
    have hNegFstLt : ∀ u v : ℝ × ℝ, inNegHalf u → inNegHalf v → 0 < det2D u v → u.1 < 0 := by
      intro u v hu hv hdet
      rcases hu with hu1 | ⟨hu0, hu2⟩
      · exact hu1
      · exfalso
        have hv_le : v.1 ≤ 0 := by rcases hv with h | ⟨h, _⟩ <;> linarith
        have hd : det2D u v = (-u.2) * v.1 := by dsimp [det2D]; rw [hu0]; ring
        have hle0 : (-u.2) * v.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hv_le
        linarith
    have hPlucker : ∀ u v w : ℝ × ℝ,
        inNegHalf u → inNegHalf v → inNegHalf w →
        0 < det2D u v → 0 < det2D v w → 0 < det2D u w := by
      intro u v w hu hv hw huv hvw
      have hu1 : 0 < -u.1 := neg_pos.mpr (hNegFstLt u v hu hv huv)
      have hv1 : 0 < -v.1 := neg_pos.mpr (hNegFstLt v w hv hw hvw)
      have hw1 : 0 ≤ -w.1 := by rcases hw with h | ⟨h, _⟩ <;> linarith
      have hId : (-v.1) * det2D u w = (-u.1) * det2D v w + (-w.1) * det2D u v := by
        dsimp only [det2D]; ring
      have hPosR : 0 < (-u.1) * det2D v w + (-w.1) * det2D u v :=
        add_pos_of_pos_of_nonneg (mul_pos hu1 hvw) (mul_nonneg hw1 (le_of_lt huv))
      by_contra hle
      have hnp : (-v.1) * det2D u w ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hv1) (not_lt.mp hle)
      linarith
    have hChainDet : ∀ (m : ℕ) (f : ℕ → ℝ × ℝ),
        (∀ k ≤ m + 1, inNegHalf (f k)) →
        (∀ k ≤ m, 0 < det2D (f k) (f (k + 1))) →
        0 < det2D (f 0) (f (m + 1)) := by
      intro m
      induction m with
      | zero =>
        intro f _ hStep
        exact hStep 0 le_rfl
      | succ m ih =>
        intro f hNeg hStep
        have h1 := ih f (fun k hk => hNeg k (by omega)) (fun k hk => hStep k (by omega))
        exact hPlucker (f 0) (f (m + 1)) (f (m + 2))
          (hNeg 0 (by omega)) (hNeg (m + 1) (by omega)) (hNeg (m + 2) le_rfl)
          h1 (hStep (m + 1) le_rfl)
    have hSegNe : ∀ seg ∈ segs, seg.1 ≠ seg.2 ∧ seg.1 ≠ q_u ∧ seg.2 ≠ q_u := by
      intro seg hseg
      have hd := hDet seg hseg
      refine ⟨?_, ?_, ?_⟩
      · intro h; rw [h] at hd; dsimp [det2D] at hd; linarith
      · intro h; rw [h] at hd; dsimp [det2D] at hd; linarith
      · intro h; rw [h] at hd; dsimp [det2D] at hd; linarith
    have hSimpleMax : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q →
        ∃ i₀ : Fin Q.length, ∀ j : Fin Q.length, j ≠ i₀ →
          LexLt2D (Q[j.val]'j.isLt) (Q[i₀.val]'i₀.isLt) := by
      intro Q hS
      have hM3 : 3 ≤ Q.length := hS.1
      have hInj : ∀ i j : Fin Q.length, i ≠ j → Q[i.val]'i.isLt ≠ Q[j.val]'j.isLt := by
        intro i j hij hEq
        by_cases h1 : (i.val + 1) % Q.length = j.val
        · apply hS.2.1 i
          exact hEq.trans (by congr 1; exact h1.symm)
        · by_cases h2 : (j.val + 1) % Q.length = i.val
          · apply hS.2.1 j
            exact hEq.symm.trans (by congr 1; exact h2.symm)
          · have hDisj := hS.2.2.2 i j (Fin.val_ne_of_ne hij) h1 h2
            exact Set.disjoint_left.mp hDisj (left_mem_segment ℝ _ _)
              (hEq ▸ left_mem_segment ℝ _ _)
      have hScan : ∀ k : ℕ, 1 ≤ k → ∀ (hkle : k ≤ Q.length),
          ∃ (m : ℕ) (hm : m < k), ∀ (j : ℕ) (hj : j < k), j ≠ m →
            LexLt2D (Q[j]'(Nat.lt_of_lt_of_le hj hkle))
                    (Q[m]'(Nat.lt_of_lt_of_le hm hkle)) := by
        intro k
        induction k with
        | zero =>
          intro hk1
          omega
        | succ k ih =>
          intro hk1 hkle
          by_cases hk0 : k = 0
          · subst hk0
            exact ⟨0, Nat.zero_lt_one, fun j hj hne => absurd (by omega) hne⟩
          · obtain ⟨m, hm, hmax⟩ := ih (by omega) (by omega)
            have hmk : m ≠ k := by omega
            have hmQ : m < Q.length := by omega
            have hkQ : k < Q.length := by omega
            have hne_pt : Q[m]'hmQ ≠ Q[k]'hkQ :=
              hInj ⟨m, hmQ⟩ ⟨k, hkQ⟩ (fun h => hmk (Fin.mk.inj h))
            rcases hLexTotal _ _ hne_pt with hmk_lt | hkm_lt
            · refine ⟨k, Nat.lt_succ_self k, fun j hj hjk => ?_⟩
              have hjk' : j < k := by omega
              by_cases hjm : j = m
              · subst hjm; exact hmk_lt
              · exact hLexTrans _ _ _ (hmax j hjk' hjm) hmk_lt
            · refine ⟨m, by omega, fun j hj hjm => ?_⟩
              by_cases hjk : j = k
              · subst hjk; exact hkm_lt
              · exact hmax j (by omega) hjm
      obtain ⟨m, hm, hmax⟩ := hScan Q.length (by omega) le_rfl
      exact ⟨⟨m, hm⟩, fun j hj => hmax j.val j.isLt (Fin.val_ne_of_ne hj)⟩
    have hGetIdx : ∀ {α : Type} (L : List α) {i₁ i₂ : ℕ}
        (hi : i₁ = i₂) (h1 : i₁ < L.length) (h2 : i₂ < L.length),
        L[i₁]'h1 = L[i₂]'h2 := by
      rintro α L i₁ _ rfl _ _
      rfl
    refine ⟨?_, ?_⟩
    · 
      intro hLen3 hWrap hNonAdj
      let Q := segs.map Prod.fst
      have hQLen : Q.length = segs.length := List.length_map _
      have hQPos : 0 < Q.length := by omega
      have hSegPos : 0 < segs.length := by omega
      have hEdgeQ : ∀ (k : ℕ) (hk : k < Q.length) (hks : k < segs.length),
          Q[k]'hk = (segs[k]'hks).1 ∧
          Q[(k + 1) % Q.length]'(Nat.mod_lt _ hQPos) = (segs[k]'hks).2 := by
        intro k hk hks
        refine ⟨List.getElem_map _, ?_⟩
        by_cases hk1 : k + 1 < Q.length
        · have hmod : (k + 1) % Q.length = k + 1 := Nat.mod_eq_of_lt hk1
          have hks1 : k + 1 < segs.length := by omega
          have h2 : Q[(k + 1) % Q.length]'(Nat.mod_lt _ hQPos) = (segs[k + 1]'hks1).1 :=
            (hGetIdx Q hmod _ hk1).trans (List.getElem_map _)
          exact h2.trans (hChain k hks1).symm
        · have hklast : k = segs.length - 1 := by omega
          have hmod : (k + 1) % Q.length = 0 := by
            rw [show k + 1 = Q.length by omega, Nat.mod_self]
          have h2 : Q[(k + 1) % Q.length]'(Nat.mod_lt _ hQPos) = (segs[0]'hSegPos).1 :=
            (hGetIdx Q hmod _ hQPos).trans (List.getElem_map _)
          have hlast_eq : (segs[k]'hks).2 = (segs[0]'hSegPos).1 := by
            rw [hGetIdx segs hklast hks (Nat.sub_lt hSegPos Nat.zero_lt_one)]
            exact (hWrap hSegPos).1
          exact h2.trans hlast_eq.symm
      have hSimple : IsSimplePoly2D Q := by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro i
          have his : i.val < segs.length := by omega
          obtain ⟨h1, h2⟩ := hEdgeQ i.val i.isLt his
          rw [h1, h2]
          exact (hSegNe _ (List.getElem_mem _)).1
        · intro i
          have his : i.val < segs.length := by omega
          let k1 := (i.val + 1) % Q.length
          have hk1Q : k1 < Q.length := Nat.mod_lt _ hQPos
          have hk1S : k1 < segs.length := by omega
          have hmod2 : (i.val + 2) % Q.length = (k1 + 1) % Q.length := by
            rw [show i.val + 2 = (i.val + 1) + 1 by omega]
            exact (Nat.mod_add_mod (i.val + 1) Q.length 1).symm
          obtain ⟨hq0, hq1a⟩ := hEdgeQ i.val i.isLt his
          obtain ⟨hq1b, hq2'⟩ := hEdgeQ k1 hk1Q hk1S
          have hq2 : Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ hQPos) = (segs[k1]'hk1S).2 :=
            (hGetIdx Q hmod2 _ _).trans hq2'
          intro p ⟨hp0, hp1⟩
          rw [hq0, hq1a] at hp0
          rw [show Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                (segs[k1]'hk1S).1 from hq1b, hq2] at hp1
          by_cases hlt1 : i.val + 1 < segs.length
          · have hk1_eq : k1 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hGetIdx segs hk1_eq hk1S hlt1] at hp1
            rw [hq1a]
            exact hAdj i.val hlt1 ⟨hp0, hp1⟩
          · have hi_last : i.val = segs.length - 1 := by omega
            have hk1_0 : k1 = 0 := by
              dsimp [k1]; rw [show i.val + 1 = Q.length by omega, Nat.mod_self]
            rw [hGetIdx segs hi_last his (Nat.sub_lt hSegPos Nat.zero_lt_one)] at hp0
            rw [hGetIdx segs hk1_0 hk1S hSegPos] at hp1 hq1b
            rw [hq1b]
            exact (hWrap hSegPos).2 ⟨hp0, hp1⟩
        · have hDisjOrdered : ∀ (a b : ℕ) (ha : a < Q.length) (hb : b < Q.length),
              a < b → (a + 1) % Q.length ≠ b → (b + 1) % Q.length ≠ a →
              Disjoint
                (segment ℝ (Q[a]'ha) (Q[(a + 1) % Q.length]'(Nat.mod_lt _ hQPos)))
                (segment ℝ (Q[b]'hb) (Q[(b + 1) % Q.length]'(Nat.mod_lt _ hQPos))) := by
            intro a b ha hb hab hn1 hn2
            have ha1 : (a + 1) % Q.length = a + 1 := Nat.mod_eq_of_lt (by omega)
            have hab2 : a + 1 < b := by omega
            have hnot_wrap : ¬ (a = 0 ∧ b + 1 = segs.length) := by
              rintro ⟨rfl, hbm⟩
              apply hn2
              rw [show b + 1 = Q.length by omega, Nat.mod_self]
            obtain ⟨ha_fst, ha_snd⟩ := hEdgeQ a ha (by omega)
            obtain ⟨hb_fst, hb_snd⟩ := hEdgeQ b hb (by omega)
            rw [ha_fst, ha_snd, hb_fst, hb_snd]
            exact hNonAdj ⟨a, by omega⟩ ⟨b, by omega⟩ hab2 hnot_wrap
          intro i j hij hn1 hn2
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hDisjOrdered i.val j.val i.isLt j.isLt hlt hn1 hn2
          · exact (hDisjOrdered j.val i.val j.isLt i.isLt hgt hn2 hn1).symm
      obtain ⟨i₀, hi₀_max⟩ := hSimpleMax Q hSimple
      refine ⟨hSimple, i₀, hi₀_max, ?_⟩
      dsimp only
      let ip := (i₀.val + Q.length - 1) % Q.length
      let inext := (i₀.val + 1) % Q.length
      have hipQ : ip < Q.length := Nat.mod_lt _ hQPos
      have hinQ : inext < Q.length := Nat.mod_lt _ hQPos
      have hipS : ip < segs.length := by omega
      have hi₀S : i₀.val < segs.length := by omega
      have hip_ne : ip ≠ i₀.val := by
        by_cases h0 : i₀.val = 0
        · dsimp [ip]; rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · dsimp [ip]
          rw [show i₀.val + Q.length - 1 = (i₀.val - 1) + Q.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      have hin_ne : inext ≠ i₀.val := by
        by_cases hlast : i₀.val + 1 < Q.length
        · dsimp [inext]; rw [Nat.mod_eq_of_lt hlast]; omega
        · dsimp [inext]; rw [show i₀.val + 1 = Q.length by omega, Nat.mod_self]; omega
      have hip_succ : (ip + 1) % Q.length = i₀.val := by
        dsimp [ip]
        rw [Nat.mod_add_mod, show i₀.val + Q.length - 1 + 1 = i₀.val + Q.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
      let a := Q[ip]'hipQ
      let b := Q[i₀.val]'i₀.isLt
      let c := Q[inext]'hinQ
      have hab_neg : inNegHalf (a - b) :=
        (hLexIff a b).mp (hi₀_max ⟨ip, hipQ⟩ (fun h => hip_ne (congrArg Fin.val h)))
      have hcb_neg : inNegHalf (c - b) :=
        (hLexIff c b).mp (hi₀_max ⟨inext, hinQ⟩ (fun h => hin_ne (congrArg Fin.val h)))
      have hqu_neg : inNegHalf (q_u - b) := by
        rw [← hLexIff]
        by_contra hnot
        have hb_ne_qu : b ≠ q_u := by
          change Q[i₀.val]'i₀.isLt ≠ q_u
          rw [(hEdgeQ i₀.val i₀.isLt hi₀S).1]
          exact (hSegNe _ (List.getElem_mem _)).2.1
        have hb_lt_qu : LexLt2D b q_u := (hLexTotal q_u b hb_ne_qu.symm).resolve_left hnot
        let f : ℕ → ℝ × ℝ := fun k => Q[k % Q.length]'(Nat.mod_lt _ hQPos) - q_u
        have hf_neg : ∀ k ≤ Q.length, inNegHalf (f k) := by
          intro k _
          dsimp only [f]
          rw [← hLexIff]
          let j : Fin Q.length := ⟨k % Q.length, Nat.mod_lt _ hQPos⟩
          by_cases hj : j = i₀
          · have hEqPt : Q[k % Q.length]'(Nat.mod_lt _ hQPos) = b :=
              hGetIdx Q (congrArg Fin.val hj) _ _
            rwa [hEqPt]
          · exact hLexTrans _ _ _ (hi₀_max j hj) hb_lt_qu
        have hf_step : ∀ k ≤ Q.length - 1, 0 < det2D (f k) (f (k + 1)) := by
          intro k hk
          have hkQ : k < Q.length := by omega
          have hkS : k < segs.length := by omega
          dsimp only [f]
          have hmodk : k % Q.length = k := Nat.mod_eq_of_lt hkQ
          obtain ⟨h1, h2⟩ := hEdgeQ k hkQ hkS
          have hfk : Q[k % Q.length]'(Nat.mod_lt _ hQPos) = (segs[k]'hkS).1 :=
            (hGetIdx Q hmodk _ _).trans h1
          rw [hfk, h2]
          exact hDet _ (List.getElem_mem _)
        have hPos0 : 0 < det2D (f 0) (f (Q.length - 1 + 1)) :=
          hChainDet (Q.length - 1) f (fun k hk => hf_neg k (by omega)) hf_step
        have hfM_eq : f (Q.length - 1 + 1) = f 0 := by
          dsimp only [f]
          rw [hGetIdx Q (show (Q.length - 1 + 1) % Q.length = 0 % Q.length by
            rw [show Q.length - 1 + 1 = Q.length by omega, Nat.mod_self, Nat.zero_mod]) _ _]
        rw [hfM_eq] at hPos0
        dsimp [det2D] at hPos0
        linarith
      obtain ⟨ha_eq, hb_prev⟩ := hEdgeQ ip hipQ hipS
      obtain ⟨hb_eq2, hc_eq⟩ := hEdgeQ i₀.val i₀.isLt hi₀S
      have hb_eq1 : b = (segs[ip]'hipS).2 := (hGetIdx Q hip_succ.symm _ _).trans hb_prev
      have hdet1 : 0 < det2D (c - b) (q_u - b) := by
        have hd := hDet _ (List.getElem_mem (l := segs) hi₀S)
        have hEq : det2D (c - b) (q_u - b) = det2D ((segs[i₀.val]'hi₀S).1 - q_u)
            ((segs[i₀.val]'hi₀S).2 - q_u) := by
          change det2D (c - b) (q_u - b) = _
          rw [← hb_eq2, ← hc_eq]
          simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
      have hdet2 : 0 < det2D (q_u - b) (a - b) := by
        have hd := hDet _ (List.getElem_mem (l := segs) hipS)
        have hEq : det2D (q_u - b) (a - b) = det2D ((segs[ip]'hipS).1 - q_u)
            ((segs[ip]'hipS).2 - q_u) := by
          change det2D (q_u - b) (a - b) = _
          rw [← ha_eq, ← hb_eq1]
          simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
      have hPl := hPlucker (c - b) (q_u - b) (a - b) hcb_neg hqu_neg hab_neg hdet1 hdet2
      have hGoalEq : det2D (b - a) (c - a) = det2D (c - b) (a - b) := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      change 0 < det2D (b - a) (c - a)
      linarith
    · 
      intro hne
      dsimp only
      intro hNonAdj hSpoke0Last hSpokeFirst hSpokeLast
      let S := segs.length
      have hS_pos : 0 < S := hne
      let p_first := (segs[0]'hS_pos).1
      let p_last := (segs[S - 1]'(Nat.sub_lt hS_pos Nat.zero_lt_one)).2
      let Q := [q_u] ++ segs.map Prod.fst ++ [p_last]
      have hQLen : Q.length = S + 2 := by
        dsimp only [Q]
        simp only [List.length_append, List.length_singleton, List.length_map]
        omega
      have hQPos : 0 < Q.length := by omega
      have hQ0 : ∀ h0 : 0 < Q.length, Q[0]'h0 = q_u := fun _ => rfl
      have hQMid : ∀ (r : ℕ) (hr : r < S) (hrQ : r + 1 < Q.length),
          Q[r + 1]'hrQ = (segs[r]'hr).1 := by
        intro r hr hrQ
        dsimp only [Q]
        have h1 : r + 1 < ([q_u] ++ segs.map Prod.fst).length := by simp; omega
        rw [List.getElem_append_left h1, List.getElem_append_right (by simp), List.getElem_map]
        congr 1
      have hQLast : ∀ hL : S + 1 < Q.length, Q[S + 1]'hL = p_last := by
        intro hL
        dsimp only [Q]
        have hge : ([q_u] ++ segs.map Prod.fst).length ≤ S + 1 := by simp; omega
        rw [List.getElem_append_right hge]
        have hsub : S + 1 - ([q_u] ++ segs.map Prod.fst).length = 0 := by
          simp only [List.length_append, List.length_singleton, List.length_map]
          omega
        rw [hGetIdx [p_last] hsub _ (by simp)]
        rfl
      have hEdgeB : ∀ (k : ℕ) (hk : k < Q.length),
          let p0 := Q[k]'hk
          let p1 := Q[(k + 1) % Q.length]'(Nat.mod_lt _ hQPos)
          (k = 0 → p0 = q_u ∧ p1 = p_first) ∧
          (∀ hk1 : 1 ≤ k ∧ k ≤ S,
            p0 = (segs[k - 1]'(by omega)).1 ∧ p1 = (segs[k - 1]'(by omega)).2) ∧
          (k = S + 1 → p0 = p_last ∧ p1 = q_u) := by
        intro k hk
        refine ⟨?_, ?_, ?_⟩
        · intro hk0
          subst hk0
          have hm : (0 + 1) % Q.length = 0 + 1 := Nat.mod_eq_of_lt (by omega)
          exact ⟨hQ0 hk, (hGetIdx Q hm _ (by omega)).trans (hQMid 0 hS_pos (by omega))⟩
        · rintro ⟨hk_lo, hk_hi⟩
          have hm : (k + 1) % Q.length = k + 1 := Nat.mod_eq_of_lt (by omega)
          have hp0 : Q[k]'hk = (segs[k - 1]'(by omega)).1 :=
            (hGetIdx Q (show k = (k - 1) + 1 by omega) _ (by omega)).trans
              (hQMid (k - 1) (by omega) (by omega))
          refine ⟨hp0, ?_⟩
          by_cases hkS : k < S
          · have hp1 : Q[(k + 1) % Q.length]'(Nat.mod_lt _ hQPos) = (segs[k]'hkS).1 :=
              (hGetIdx Q hm _ (by omega)).trans (hQMid k hkS (by omega))
            have hch := hChain (k - 1) (by omega)
            have hch' : (segs[k - 1]'(by omega)).2 = (segs[k]'hkS).1 :=
              hch.trans (congrArg Prod.fst (hGetIdx segs (by omega) _ _))
            exact hp1.trans hch'.symm
          · have hk_eq : k = S := by omega
            subst hk_eq
            exact (hGetIdx Q hm _ (by omega)).trans (hQLast (by omega))
        · intro hkS1
          subst hkS1
          have hm : (S + 1 + 1) % Q.length = 0 := by
            rw [show S + 1 + 1 = Q.length by omega, Nat.mod_self]
          exact ⟨hQLast hk, (hGetIdx Q hm _ hQPos).trans (hQ0 hQPos)⟩
      have hSimple : IsSimplePoly2D Q := by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro i
          have hEB := hEdgeB i.val i.isLt
          by_cases hi0 : i.val = 0
          · obtain ⟨h1, h2⟩ := hEB.1 hi0
            rw [h1, h2]
            exact (hSegNe _ (List.getElem_mem (l := segs) hS_pos)).2.1.symm
          · by_cases hiS : i.val ≤ S
            · obtain ⟨h1, h2⟩ := hEB.2.1 ⟨by omega, hiS⟩
              rw [h1, h2]
              exact (hSegNe _ (List.getElem_mem _)).1
            · obtain ⟨h1, h2⟩ := hEB.2.2 (by omega)
              rw [h1, h2]
              exact (hSegNe _ (List.getElem_mem _)).2.2
        · intro i
          let k1 := (i.val + 1) % Q.length
          have hk1 : k1 < Q.length := Nat.mod_lt _ hQPos
          have hmod2 : (i.val + 2) % Q.length = (k1 + 1) % Q.length := by
            rw [show i.val + 2 = (i.val + 1) + 1 by omega]
            exact (Nat.mod_add_mod (i.val + 1) Q.length 1).symm
          intro p ⟨hp0, hp1⟩
          have hRew2 : Q[(i.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              Q[(k1 + 1) % Q.length]'(Nat.mod_lt _ hQPos) := hGetIdx Q hmod2 _ _
          rw [hRew2] at hp1
          by_cases hi0 : i.val = 0
          · have hk1_1 : k1 = 1 := by dsimp [k1]; rw [hi0, Nat.mod_eq_of_lt (by omega)]
            obtain ⟨ha0, hb0⟩ := (hEdgeB i.val i.isLt).1 hi0
            obtain ⟨ha1, hb1⟩ := (hEdgeB k1 hk1).2.1 ⟨by omega, by omega⟩
            rw [ha0, hb0] at hp0
            change p ∈ segment ℝ (Q[k1]'hk1) (Q[(k1 + 1) % Q.length]'(Nat.mod_lt _ hQPos)) at hp1
            rw [ha1, hb1] at hp1
            have hsub : k1 - 1 = 0 := by omega
            rw [hGetIdx segs hsub _ hS_pos] at hp1
            rw [hb0]
            exact (hSpokeFirst ⟨0, hS_pos⟩).1 rfl ⟨hp0, hp1⟩
          · by_cases hi_ltS : i.val < S
            · have hk1_eq : k1 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              obtain ⟨ha0, hb0⟩ := (hEdgeB i.val i.isLt).2.1 ⟨by omega, by omega⟩
              obtain ⟨ha1, hb1⟩ := (hEdgeB k1 hk1).2.1 ⟨by omega, by omega⟩
              rw [ha0, hb0] at hp0
              change p ∈ segment ℝ (Q[k1]'hk1) (Q[(k1 + 1) % Q.length]'(Nat.mod_lt _ hQPos)) at hp1
              rw [ha1, hb1] at hp1
              have hsub : k1 - 1 = (i.val - 1) + 1 := by omega
              have hlt_sub : (i.val - 1) + 1 < S := by omega
              rw [hGetIdx segs hsub _ hlt_sub] at hp1
              rw [hb0]
              exact hAdj (i.val - 1) hlt_sub ⟨hp0, hp1⟩
            · by_cases hi_eqS : i.val = S
              · have hk1_S1 : k1 = S + 1 := by dsimp [k1]; rw [hi_eqS, Nat.mod_eq_of_lt (by omega)]
                obtain ⟨ha0, hb0⟩ := (hEdgeB i.val i.isLt).2.1 ⟨by omega, by omega⟩
                obtain ⟨ha1, hb1⟩ := (hEdgeB k1 hk1).2.2 hk1_S1
                rw [ha0, hb0] at hp0
                change p ∈ segment ℝ (Q[k1]'hk1) (Q[(k1 + 1) % Q.length]'(Nat.mod_lt _ hQPos)) at hp1
                rw [ha1, hb1] at hp1
                have hsub : i.val - 1 = S - 1 := by omega
                rw [hGetIdx segs hsub _ (Nat.sub_lt hS_pos Nat.zero_lt_one)] at hp0
                change p ∈ {Q[k1]'hk1}
                rw [ha1]
                exact (hSpokeLast ⟨S - 1, Nat.sub_lt hS_pos Nat.zero_lt_one⟩).1 (by dsimp; omega) ⟨hp0, hp1⟩
              · have hi_S1 : i.val = S + 1 := by omega
                have hk1_0 : k1 = 0 := by
                  dsimp [k1]; rw [hi_S1, show S + 1 + 1 = Q.length by omega, Nat.mod_self]
                obtain ⟨ha0, hb0⟩ := (hEdgeB i.val i.isLt).2.2 hi_S1
                obtain ⟨ha1, hb1⟩ := (hEdgeB k1 hk1).1 hk1_0
                rw [ha0, hb0] at hp0
                change p ∈ segment ℝ (Q[k1]'hk1) (Q[(k1 + 1) % Q.length]'(Nat.mod_lt _ hQPos)) at hp1
                rw [ha1, hb1] at hp1
                rw [hb0]
                exact hSpoke0Last ⟨hp1, hp0⟩
        · have hDisjOrd : ∀ (a b : ℕ) (ha : a < Q.length) (hb : b < Q.length),
              a < b → (a + 1) % Q.length ≠ b → (b + 1) % Q.length ≠ a →
              Disjoint
                (segment ℝ (Q[a]'ha) (Q[(a + 1) % Q.length]'(Nat.mod_lt _ hQPos)))
                (segment ℝ (Q[b]'hb) (Q[(b + 1) % Q.length]'(Nat.mod_lt _ hQPos))) := by
            intro a b ha hb hab hn1 hn2
            have ha_mod : (a + 1) % Q.length = a + 1 := Nat.mod_eq_of_lt (by omega)
            have hab2 : a + 1 < b := by omega
            by_cases ha0 : a = 0
            · have hb_not : b ≠ S + 1 := by
                intro hbS1
                apply hn2
                rw [hbS1, ha0, show S + 1 + 1 = Q.length by omega, Nat.mod_self]
              obtain ⟨ha1, ha2⟩ := (hEdgeB a ha).1 ha0
              obtain ⟨hb1, hb2⟩ := (hEdgeB b hb).2.1 ⟨by omega, by omega⟩
              rw [ha1, ha2, hb1, hb2]
              exact (hSpokeFirst ⟨b - 1, by omega⟩).2 (by dsimp; omega)
            · by_cases hbS : b ≤ S
              · obtain ⟨ha1, ha2⟩ := (hEdgeB a ha).2.1 ⟨by omega, by omega⟩
                obtain ⟨hb1, hb2⟩ := (hEdgeB b hb).2.1 ⟨by omega, hbS⟩
                rw [ha1, ha2, hb1, hb2]
                exact hNonAdj ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ (by dsimp; omega)
              · have hbS1 : b = S + 1 := by omega
                obtain ⟨ha1, ha2⟩ := (hEdgeB a ha).2.1 ⟨by omega, by omega⟩
                obtain ⟨hb1, hb2⟩ := (hEdgeB b hb).2.2 hbS1
                rw [ha1, ha2, hb1, hb2]
                exact (hSpokeLast ⟨a - 1, by omega⟩).2 (by dsimp; omega)
          intro i j hij hn1 hn2
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hDisjOrd i.val j.val i.isLt j.isLt hlt hn1 hn2
          · exact (hDisjOrd j.val i.val j.isLt i.isLt hgt hn2 hn1).symm
      obtain ⟨i₀, hi₀_max⟩ := hSimpleMax Q hSimple
      refine ⟨hSimple, i₀, hi₀_max, ?_⟩
      dsimp only
      let ip := (i₀.val + Q.length - 1) % Q.length
      let inext := (i₀.val + 1) % Q.length
      have hipQ : ip < Q.length := Nat.mod_lt _ hQPos
      have hinQ : inext < Q.length := Nat.mod_lt _ hQPos
      let a := Q[ip]'hipQ
      let b := Q[i₀.val]'i₀.isLt
      let c := Q[inext]'hinQ
      change 0 < det2D (b - a) (c - a)
      by_cases hi0 : i₀.val = 0
      · have hip_eq : ip = S + 1 := by
          change (i₀.val + Q.length - 1) % Q.length = S + 1
          rw [show i₀.val + Q.length - 1 = S + 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have hin_eq : inext = 1 := by
          change (i₀.val + 1) % Q.length = 1
          rw [hi0, Nat.mod_eq_of_lt (by omega)]
        have hb_eq : b = q_u := (hGetIdx Q hi0 _ hQPos).trans (hQ0 hQPos)
        have ha_eq : a = p_last := (hGetIdx Q hip_eq _ (by omega)).trans (hQLast (by omega))
        have hc_eq : c = p_first := (hGetIdx Q hin_eq _ (by omega)).trans (hQMid 0 hS_pos (by omega))
        let f : ℕ → ℝ × ℝ := fun k =>
          if hk : k ≤ S then Q[k + 1]'(by omega) - q_u else 0
        have hf_neg : ∀ k ≤ S, inNegHalf (f k) := by
          intro k hk
          dsimp only [f]
          split_ifs
          rw [← hLexIff, ← hb_eq]
          exact hi₀_max ⟨k + 1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        have hf_step : ∀ k ≤ S - 1, 0 < det2D (f k) (f (k + 1)) := by
          intro k hk
          have hkS : k < S := by omega
          have h1_le : k ≤ S := by omega
          have h2_le : k + 1 ≤ S := by omega
          have hf1 : f k = Q[k + 1]'(by omega) - q_u := by dsimp only [f]; split_ifs; rfl
          have hf2 : f (k + 1) = Q[k + 1 + 1]'(by omega) - q_u := by dsimp only [f]; split_ifs; rfl
          rw [hf1, hf2]
          obtain ⟨h1, h2'⟩ := (hEdgeB (k + 1) (by omega)).2.1 ⟨by omega, by omega⟩
          have hm1 : (k + 1 + 1) % Q.length = k + 2 := Nat.mod_eq_of_lt (by omega)
          have h2 : Q[k + 1 + 1]'(by omega) = (segs[k]'hkS).2 :=
            (hGetIdx Q hm1.symm _ _).trans h2'
          rw [h1, h2]
          exact hDet _ (List.getElem_mem _)
        have hPos0 : 0 < det2D (f 0) (f (S - 1 + 1)) :=
          hChainDet (S - 1) f (fun k hk => hf_neg k (by omega)) hf_step
        have hf0 : f 0 = p_first - q_u := by
          have : 0 ≤ S := by omega
          dsimp only [f]; split_ifs; rw [hQMid 0 hS_pos (by omega)]
        have hfS : f (S - 1 + 1) = p_last - q_u := by
          have : S - 1 + 1 ≤ S := by omega
          dsimp only [f]; split_ifs
          rw [hGetIdx Q (show S - 1 + 1 + 1 = S + 1 by omega) _ (by omega), hQLast (by omega)]
        rw [hf0, hfS] at hPos0
        have hEqDet : det2D (b - a) (c - a) = det2D (p_first - q_u) (p_last - q_u) := by
          rw [hb_eq, ha_eq, hc_eq]
          simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
      · by_cases hi1 : i₀.val = 1
        · have hip_eq : ip = 0 := by
            change (i₀.val + Q.length - 1) % Q.length = 0
            rw [show i₀.val + Q.length - 1 = Q.length by omega, Nat.mod_self]
          have ha_eq : a = q_u := (hGetIdx Q hip_eq _ hQPos).trans (hQ0 hQPos)
          obtain ⟨hb1, hc1⟩ := (hEdgeB 1 (by omega)).2.1 ⟨le_rfl, by omega⟩
          have hb_eq : b = (segs[0]'hS_pos).1 := (hGetIdx Q hi1 _ (by omega)).trans hb1
          have hc_eq : c = (segs[0]'hS_pos).2 :=
            (hGetIdx Q (show inext = (1 + 1) % Q.length by dsimp [inext]; rw [hi1]) _ _).trans hc1
          rw [ha_eq, hb_eq, hc_eq]
          exact hDet _ (List.getElem_mem _)
        · by_cases hiS : i₀.val ≤ S
          · have hip_eq : ip = i₀.val - 1 := by
              change (i₀.val + Q.length - 1) % Q.length = i₀.val - 1
              rw [show i₀.val + Q.length - 1 = (i₀.val - 1) + Q.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hin_eq : inext = i₀.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hip_ne : ip ≠ i₀.val := by omega
            have hin_ne : inext ≠ i₀.val := by omega
            have hab_neg : inNegHalf (a - b) :=
              (hLexIff a b).mp (hi₀_max ⟨ip, hipQ⟩ (fun h => hip_ne (congrArg Fin.val h)))
            have hcb_neg : inNegHalf (c - b) :=
              (hLexIff c b).mp (hi₀_max ⟨inext, hinQ⟩ (fun h => hin_ne (congrArg Fin.val h)))
            have hqu_neg : inNegHalf (q_u - b) := by
              rw [← hQ0 hQPos, ← hLexIff]
              exact hi₀_max ⟨0, hQPos⟩ (fun h => hi0 (congrArg Fin.val h).symm)
            obtain ⟨ha_eq, hb_prev⟩ := (hEdgeB ip hipQ).2.1 ⟨by omega, by omega⟩
            obtain ⟨hb_eq2, hc_eq⟩ := (hEdgeB i₀.val i₀.isLt).2.1 ⟨by omega, hiS⟩
            have hip_succ : (ip + 1) % Q.length = i₀.val := by
              rw [hip_eq, show i₀.val - 1 + 1 = i₀.val by omega, Nat.mod_eq_of_lt i₀.isLt]
            have hb_eq1 : b = (segs[ip - 1]'(by omega)).2 :=
              (hGetIdx Q hip_succ.symm _ _).trans hb_prev
            have hdet1 : 0 < det2D (c - b) (q_u - b) := by
              have hd := hDet _ (List.getElem_mem (l := segs) (show i₀.val - 1 < S by omega))
              have hEq : det2D (c - b) (q_u - b) =
                  det2D ((segs[i₀.val - 1]'(by omega)).1 - q_u)
                        ((segs[i₀.val - 1]'(by omega)).2 - q_u) := by
                rw [← hb_eq2, ← hc_eq]
                simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
              linarith
            have hdet2 : 0 < det2D (q_u - b) (a - b) := by
              have hd := hDet _ (List.getElem_mem (l := segs) (show ip - 1 < S by omega))
              have hEq : det2D (q_u - b) (a - b) =
                  det2D ((segs[ip - 1]'(by omega)).1 - q_u)
                        ((segs[ip - 1]'(by omega)).2 - q_u) := by
                rw [← ha_eq, ← hb_eq1]
                simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
              linarith
            have hPl := hPlucker (c - b) (q_u - b) (a - b) hcb_neg hqu_neg hab_neg hdet1 hdet2
            have hEq : det2D (b - a) (c - a) = det2D (c - b) (a - b) := by
              simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
            linarith
          · have hiS1 : i₀.val = S + 1 := by omega
            have hip_eq : ip = S := by
              change (i₀.val + Q.length - 1) % Q.length = S
              rw [show i₀.val + Q.length - 1 = S + Q.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hin_eq : inext = 0 := by
              change (i₀.val + 1) % Q.length = 0
              rw [show i₀.val + 1 = Q.length by omega, Nat.mod_self]
            obtain ⟨haS, hbS⟩ := (hEdgeB S (by omega)).2.1 ⟨by omega, le_rfl⟩
            have ha_eq : a = (segs[S - 1]'(Nat.sub_lt hS_pos Nat.zero_lt_one)).1 :=
              (hGetIdx Q hip_eq _ (by omega)).trans haS
            have hb_eq : b = (segs[S - 1]'(Nat.sub_lt hS_pos Nat.zero_lt_one)).2 :=
              (hGetIdx Q (show i₀.val = (S + 1) % Q.length by
                rw [hiS1, Nat.mod_eq_of_lt (by omega)]) _ _).trans hbS
            have hc_eq : c = q_u := (hGetIdx Q hin_eq _ hQPos).trans (hQ0 hQPos)
            have hd := hDet _ (List.getElem_mem (l := segs) (Nat.sub_lt hS_pos Nat.zero_lt_one))
            have hEq : det2D (b - a) (c - a) =
                det2D ((segs[S - 1]'(Nat.sub_lt hS_pos Nat.zero_lt_one)).1 - q_u)
                      ((segs[S - 1]'(Nat.sub_lt hS_pos Nat.zero_lt_one)).2 - q_u) := by
              rw [ha_eq, hb_eq, hc_eq]
              simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
            linarith
  have hTriIntPos : ∀ (a b c p : ℝ × ℝ), p ∈ triInt2D (a, b, c) →
      ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
        p = μ₀ • a + μ₁ • b + μ₂ • c := by
    intro a b c p ⟨hp_hull, hp_not_edge⟩
    let S : Set (ℝ × ℝ) := {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
      α + β + γ = 1 ∧ q = α • a + β • b + γ • c}
    have hSub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ S := by
      rintro q (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
    have hConv : Convex ℝ S := by
      rintro q₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
             q₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ r₁ r₂ hr₁ hr₂ hrsum
      refine ⟨r₁ * α₁ + r₂ * α₂, r₁ * β₁ + r₂ * β₂, r₁ * γ₁ + r₂ * γ₂,
        add_nonneg (mul_nonneg hr₁ hα₁) (mul_nonneg hr₂ hα₂),
        add_nonneg (mul_nonneg hr₁ hβ₁) (mul_nonneg hr₂ hβ₂),
        add_nonneg (mul_nonneg hr₁ hγ₁) (mul_nonneg hr₂ hγ₂),
        by calc (r₁ * α₁ + r₂ * α₂) + (r₁ * β₁ + r₂ * β₂) + (r₁ * γ₁ + r₂ * γ₂)
            = r₁ * (α₁ + β₁ + γ₁) + r₂ * (α₂ + β₂ + γ₂) := by ring
          _ = 1 := by rw [hsum₁, hsum₂, mul_one, mul_one, hrsum], ?_⟩
      exact Prod.ext
        (by simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring)
        (by simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring)
    obtain ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, rfl⟩ := convexHull_min hSub hConv hp_hull
    have h0_pos : 0 < μ₀ := by
      rcases eq_or_lt_of_le h0 with rfl | hp0
      · exfalso
        apply hp_not_edge
        exact Or.inl (Or.inr ⟨μ₁, μ₂, h1, h2, by linarith, by simp⟩)
      · exact hp0
    have h1_pos : 0 < μ₁ := by
      rcases eq_or_lt_of_le h1 with rfl | hp1
      · exfalso
        apply hp_not_edge
        refine Or.inr ⟨μ₂, μ₀, h2, h0, by linarith, ?_⟩
        simp only [zero_smul, add_zero, add_comm]
      · exact hp1
    have h2_pos : 0 < μ₂ := by
      rcases eq_or_lt_of_le h2 with rfl | hp2
      · exfalso
        apply hp_not_edge
        exact Or.inl (Or.inl ⟨μ₀, μ₁, h0, h1, by linarith, by simp⟩)
      · exact hp2
    exact ⟨μ₀, μ₁, μ₂, h0_pos, h1_pos, h2_pos, hsum, rfl⟩
  have hGetIdx : ∀ {α : Type} (M : List α) {i₁ i₂ : ℕ}
      (hi : i₁ = i₂) (h1 : i₁ < M.length) (h2 : i₂ < M.length),
      M[i₁]'h1 = M[i₂]'h2 := by
    rintro α M i₁ _ rfl _ _; rfl
  have hGetIdx2 : ∀ {α : Type} {M₁ M₂ : List α} (hM : M₁ = M₂) {i₁ i₂ : ℕ}
      (hi : i₁ = i₂) (h1 : i₁ < M₁.length) (h2 : i₂ < M₂.length),
      M₁[i₁]'h1 = M₂[i₂]'h2 := by
    rintro α M₁ _ rfl i₁ _ rfl _ _; rfl
  have hFinsetPerm3 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α) = {a, c, b} ∧
      ({a, b, c} : Finset α) = {b, a, c} ∧
      ({a, b, c} : Finset α) = {b, c, a} ∧
      ({a, b, c} : Finset α) = {c, a, b} ∧
      ({a, b, c} : Finset α) = {c, b, a} := by
    intro α _ a b c
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
        (rintro (rfl | rfl | rfl) <;> simp))
  intro O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData hConf hSide u hu
  have hSqTri := hConf.2.2.2.2.2.2.2.2.2.2.2.1
  have hDVertsIff := hConf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdTriFull := hConf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEdgeBdryIff := hConf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hzs_nd, hu_not_zs, hzs_in_D, hzs_int, hzs_bdry⟩ := hSide.2.1 u hu
  clear hConf hSide
  have hVertInSq : ∀ x ∈ DVerts, |(qPos x).1| ≤ 1 ∧ |(qPos x).2| ≤ 1 := by
    intro x hx
    obtain ⟨τ, hτ, hxτ⟩ := (hDVertsIff x).mp hx
    have hmem_map : (qPos τ.1, qPos τ.2.1, qPos τ.2.2) ∈
        dTris.map (fun t => (qPos t.1, qPos t.2.1, qPos t.2.2)) :=
      List.mem_map.mpr ⟨τ, hτ, rfl⟩
    have hx_hull : qPos x ∈ triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) := by
      unfold triHull2D
      apply subset_convexHull ℝ
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hxτ
      rcases hxτ with rfl | rfl | rfl <;> simp
    have hx_sq : qPos x ∈ closedSquare2 1 := by
      rw [hSqTri.2.2]
      exact ⟨_, hmem_map, hx_hull⟩
    exact hx_sq
  have hCentInt : ∀ τ ∈ dTris,
      |(dTriCentroid2D qPos τ).1| < 1 ∧ |(dTriCentroid2D qPos τ).2| < 1 := by
    intro τ hτ
    have hdet : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) :=
      hSqTri.1 _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
    have h1 := hVertInSq τ.1 ((hDVertsIff _).mpr ⟨τ, hτ, by simp [dTriFinset]⟩)
    have h2 := hVertInSq τ.2.1 ((hDVertsIff _).mpr ⟨τ, hτ, by simp [dTriFinset]⟩)
    have h3 := hVertInSq τ.2.2 ((hDVertsIff _).mpr ⟨τ, hτ, by simp [dTriFinset]⟩)
    rcases abs_le.mp h1.1 with ⟨h1x_lo, h1x_hi⟩
    rcases abs_le.mp h2.1 with ⟨h2x_lo, h2x_hi⟩
    rcases abs_le.mp h3.1 with ⟨h3x_lo, h3x_hi⟩
    rcases abs_le.mp h1.2 with ⟨h1y_lo, h1y_hi⟩
    rcases abs_le.mp h2.2 with ⟨h2y_lo, h2y_hi⟩
    rcases abs_le.mp h3.2 with ⟨h3y_lo, h3y_hi⟩
    have hcx_eq : (dTriCentroid2D qPos τ).1 =
        ((qPos τ.1).1 + (qPos τ.2.1).1 + (qPos τ.2.2).1) / 3 := by
      simp only [dTriCentroid2D, Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring
    have hcy_eq : (dTriCentroid2D qPos τ).2 =
        ((qPos τ.1).2 + (qPos τ.2.1).2 + (qPos τ.2.2).2) / 3 := by
      simp only [dTriCentroid2D, Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
    refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
    · by_contra hle
      have h_eq1 : (qPos τ.1).1 = -1 := by linarith
      have h_eq2 : (qPos τ.2.1).1 = -1 := by linarith
      have h_eq3 : (qPos τ.2.2).1 = -1 := by linarith
      simp only [det2D, Prod.fst_sub, Prod.snd_sub, h_eq1, h_eq2, h_eq3] at hdet
      linarith
    · by_contra hge
      have h_eq1 : (qPos τ.1).1 = 1 := by linarith
      have h_eq2 : (qPos τ.2.1).1 = 1 := by linarith
      have h_eq3 : (qPos τ.2.2).1 = 1 := by linarith
      simp only [det2D, Prod.fst_sub, Prod.snd_sub, h_eq1, h_eq2, h_eq3] at hdet
      linarith
    · by_contra hle
      have h_eq1 : (qPos τ.1).2 = -1 := by linarith
      have h_eq2 : (qPos τ.2.1).2 = -1 := by linarith
      have h_eq3 : (qPos τ.2.2).2 = -1 := by linarith
      simp only [det2D, Prod.fst_sub, Prod.snd_sub, h_eq1, h_eq2, h_eq3] at hdet
      linarith
    · by_contra hge
      have h_eq1 : (qPos τ.1).2 = 1 := by linarith
      have h_eq2 : (qPos τ.2.1).2 = 1 := by linarith
      have h_eq3 : (qPos τ.2.2).2 = 1 := by linarith
      simp only [det2D, Prod.fst_sub, Prod.snd_sub, h_eq1, h_eq2, h_eq3] at hdet
      linarith
  have hDecompTri : ∀ τ ∈ dTris, ∀ x ∈ dTriFinset τ, ∀ v ∈ dTriFinset τ \ {x},
      x ∈ DVerts ∧ v ∈ DVerts ∧ x ≠ v ∧
      ∃ z ∈ DVerts, x ≠ z ∧ v ≠ z ∧
        dTriFinset τ = {x, v, z} ∧
        dTriCentroid2D qPos τ =
          (1 / 3 : ℝ) • qPos x + (1 / 3 : ℝ) • qPos v + (1 / 3 : ℝ) • qPos z ∧
        det2D (qPos v - qPos x) (qPos z - qPos x) ≠ 0 ∧
        (∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          ∀ i : Fin K₁.n,
            g₁ (α • qPos x + β • qPos v + γ • qPos z) i =
              (if i = x then α else 0) + (if i = v then β else 0) +
              (if i = z then γ else 0)) := by
    intro τ hτ x hxτ v hv_sd
    have hdet : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) :=
      hSqTri.1 _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
    have h12 : τ.1 ≠ τ.2.1 := by intro h; rw [h] at hdet; dsimp [det2D] at hdet; linarith
    have h13 : τ.1 ≠ τ.2.2 := by intro h; rw [h] at hdet; dsimp [det2D] at hdet; linarith
    have h23 : τ.2.1 ≠ τ.2.2 := by intro h; rw [h] at hdet; dsimp [det2D] at hdet; linarith
    have hv_mem : v ∈ dTriFinset τ := (Finset.mem_sdiff.mp hv_sd).1
    have hxv : x ≠ v := fun h => (Finset.mem_sdiff.mp hv_sd).2 (Finset.mem_singleton.mpr h.symm)
    have hxD : x ∈ DVerts := (hDVertsIff x).mpr ⟨τ, hτ, hxτ⟩
    have hvD : v ∈ DVerts := (hDVertsIff v).mpr ⟨τ, hτ, hv_mem⟩
    have h1D : τ.1 ∈ DVerts := (hDVertsIff _).mpr ⟨τ, hτ, by simp [dTriFinset]⟩
    have h2D : τ.2.1 ∈ DVerts := (hDVertsIff _).mpr ⟨τ, hτ, by simp [dTriFinset]⟩
    have h3D : τ.2.2 ∈ DVerts := (hDVertsIff _).mpr ⟨τ, hτ, by simp [dTriFinset]⟩
    have hgτ := (hdTriFull τ hτ).2.2
    refine ⟨hxD, hvD, hxv, ?_⟩
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hxτ hv_mem
    rcases hxτ with rfl | rfl | rfl <;> rcases hv_mem with rfl | rfl | rfl
    · exact absurd rfl hxv
    · refine ⟨τ.2.2, h3D, h13, h23, rfl, rfl, ne_of_gt hdet, ?_⟩
      intro α β γ hα hβ hγ hsum i
      rw [hgτ α β γ hα hβ hγ hsum]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, Finset.mem_singleton,
        Finset.card_singleton, Nat.cast_one, div_one, mul_ite, mul_one, mul_zero]
    · refine ⟨τ.2.1, h2D, h12, h23.symm, (hFinsetPerm3 τ.1 τ.2.1 τ.2.2).1,
        Prod.ext (by simp only [dTriCentroid2D, Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring)
                 (by simp only [dTriCentroid2D, Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring),
        by intro h0; have : det2D (qPos τ.2.2 - qPos τ.1) (qPos τ.2.1 - qPos τ.1) =
            -det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by
              simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
           linarith, ?_⟩
      intro α β γ hα hβ hγ hsum i
      have hp : α • qPos τ.1 + β • qPos τ.2.2 + γ • qPos τ.2.1 =
          α • qPos τ.1 + γ • qPos τ.2.1 + β • qPos τ.2.2 := by abel
      rw [hp, hgτ α γ β hα hγ hβ (by linarith)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, Finset.mem_singleton,
        Finset.card_singleton, Nat.cast_one, div_one, mul_ite, mul_one, mul_zero]
      ring
    · refine ⟨τ.2.2, h3D, h23, h13, (hFinsetPerm3 τ.1 τ.2.1 τ.2.2).2.1,
        Prod.ext (by simp only [dTriCentroid2D, Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring)
                 (by simp only [dTriCentroid2D, Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring),
        by intro h0; have : det2D (qPos τ.1 - qPos τ.2.1) (qPos τ.2.2 - qPos τ.2.1) =
            -det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by
              simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
           linarith, ?_⟩
      intro α β γ hα hβ hγ hsum i
      have hp : α • qPos τ.2.1 + β • qPos τ.1 + γ • qPos τ.2.2 =
          β • qPos τ.1 + α • qPos τ.2.1 + γ • qPos τ.2.2 := by abel
      rw [hp, hgτ β α γ hβ hα hγ (by linarith)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, Finset.mem_singleton,
        Finset.card_singleton, Nat.cast_one, div_one, mul_ite, mul_one, mul_zero]
      ring
    · exact absurd rfl hxv
    · refine ⟨τ.1, h1D, h12.symm, h13.symm, (hFinsetPerm3 τ.1 τ.2.1 τ.2.2).2.2.1,
        Prod.ext (by simp only [dTriCentroid2D, Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring)
                 (by simp only [dTriCentroid2D, Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring),
        by intro h0; have : det2D (qPos τ.2.2 - qPos τ.2.1) (qPos τ.1 - qPos τ.2.1) =
            det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by
              simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
           linarith, ?_⟩
      intro α β γ hα hβ hγ hsum i
      have hp : α • qPos τ.2.1 + β • qPos τ.2.2 + γ • qPos τ.1 =
          γ • qPos τ.1 + α • qPos τ.2.1 + β • qPos τ.2.2 := by abel
      rw [hp, hgτ γ α β hγ hα hβ (by linarith)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, Finset.mem_singleton,
        Finset.card_singleton, Nat.cast_one, div_one, mul_ite, mul_one, mul_zero]
      ring
    · refine ⟨τ.2.1, h2D, h23.symm, h12, (hFinsetPerm3 τ.1 τ.2.1 τ.2.2).2.2.2.1,
        Prod.ext (by simp only [dTriCentroid2D, Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring)
                 (by simp only [dTriCentroid2D, Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring),
        by intro h0; have : det2D (qPos τ.1 - qPos τ.2.2) (qPos τ.2.1 - qPos τ.2.2) =
            det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by
              simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
           linarith, ?_⟩
      intro α β γ hα hβ hγ hsum i
      have hp : α • qPos τ.2.2 + β • qPos τ.1 + γ • qPos τ.2.1 =
          β • qPos τ.1 + γ • qPos τ.2.1 + α • qPos τ.2.2 := by abel
      rw [hp, hgτ β γ α hβ hγ hα (by linarith)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, Finset.mem_singleton,
        Finset.card_singleton, Nat.cast_one, div_one, mul_ite, mul_one, mul_zero]
      ring
    · refine ⟨τ.1, h1D, h13.symm, h12.symm, (hFinsetPerm3 τ.1 τ.2.1 τ.2.2).2.2.2.2,
        Prod.ext (by simp only [dTriCentroid2D, Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring)
                 (by simp only [dTriCentroid2D, Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring),
        by intro h0; have : det2D (qPos τ.2.1 - qPos τ.2.2) (qPos τ.1 - qPos τ.2.2) =
            -det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by
              simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
           linarith, ?_⟩
      intro α β γ hα hβ hγ hsum i
      have hp : α • qPos τ.2.2 + β • qPos τ.2.1 + γ • qPos τ.1 =
          γ • qPos τ.1 + β • qPos τ.2.1 + α • qPos τ.2.2 := by abel
      rw [hp, hgτ γ β α hγ hβ hα (by linarith)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter, Finset.mem_singleton,
        Finset.card_singleton, Nat.cast_one, div_one, mul_ite, mul_one, mul_zero]
      ring
    · exact absurd rfl hxv
  have hTriBySet : ∀ τ ∈ dTris, ∀ a b c : Fin K₁.n,
      a ≠ b → a ≠ c → b ≠ c → dTriFinset τ = {a, b, c} →
      dTriCentroid2D qPos τ = (1 / 3 : ℝ) • qPos a + (1 / 3 : ℝ) • qPos b + (1 / 3 : ℝ) • qPos c ∧
      det2D (qPos b - qPos a) (qPos c - qPos a) ≠ 0 ∧
      (∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        ∀ i : Fin K₁.n,
          g₁ (α • qPos a + β • qPos b + γ • qPos c) i =
            (if i = a then α else 0) + (if i = b then β else 0) +
            (if i = c then γ else 0)) := by
    intro τ hτ a b c hab hac hbc hSet
    have ha_in : a ∈ dTriFinset τ := by rw [hSet]; simp
    have hb_sd : b ∈ dTriFinset τ \ {a} := by rw [hSet]; simp [hab.symm]
    obtain ⟨_, _, _, z, _, _, _, hSet_z, hcent, hdet, hg_z⟩ := hDecompTri τ hτ a ha_in b hb_sd
    have hc_in : c ∈ ({a, b, z} : Finset (Fin K₁.n)) := by rw [← hSet_z, hSet]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
    rcases hc_in with rfl | rfl | rfl
    · exact absurd rfl hac
    · exact absurd rfl hbc
    · exact ⟨hcent, hdet, hg_z⟩
  have hHalfG1 : ∀ τ ∈ dTris, u ∈ dTriFinset τ → ∀ v ∈ dTriFinset τ \ {u},
      ∃ z ∈ DVerts, v ∈ DVerts ∧ u ≠ v ∧ u ≠ z ∧ v ≠ z ∧
        dTriFinset τ = {u, v, z} ∧
        det2D (((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) - qPos u)
              (dTriCentroid2D qPos τ - qPos u) ≠ 0 ∧
        (∀ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
          ∀ i : Fin K₁.n,
            g₁ (μ₀ • qPos u + μ₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
                μ₂ • dTriCentroid2D qPos τ) i =
              (if i = u then μ₀ + μ₁ / 2 + μ₂ / 3 else 0) +
              (if i = v then μ₁ / 2 + μ₂ / 3 else 0) +
              (if i = z then μ₂ / 3 else 0)) := by
    intro τ hτ huτ v hv_sd
    obtain ⟨_, hvD, huv, z, hzD, huz, hvz, hSet, hcent, hdet, hg⟩ :=
      hDecompTri τ hτ u huτ v hv_sd
    have hdet_mc : det2D (((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) - qPos u)
        (dTriCentroid2D qPos τ - qPos u) ≠ 0 := by
      intro h0
      apply hdet
      have hEq : det2D (((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) - qPos u)
          (dTriCentroid2D qPos τ - qPos u) * 6 =
          det2D (qPos v - qPos u) (qPos z - qPos u) := by
        rw [hcent]
        simp only [det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      rw [h0, zero_mul] at hEq
      exact hEq.symm
    refine ⟨z, hzD, hvD, huv, huz, hvz, hSet, hdet_mc, ?_⟩
    intro μ₀ μ₁ μ₂ h0 h1 h2 hsum i
    have hp_eq : μ₀ • qPos u + μ₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
        μ₂ • dTriCentroid2D qPos τ =
        (μ₀ + μ₁ / 2 + μ₂ / 3) • qPos u + (μ₁ / 2 + μ₂ / 3) • qPos v +
          (μ₂ / 3) • qPos z := by
      rw [hcent]
      exact Prod.ext
        (by simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring)
        (by simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring)
    rw [hp_eq]
    exact hg (μ₀ + μ₁ / 2 + μ₂ / 3) (μ₁ / 2 + μ₂ / 3) (μ₂ / 3)
      (by linarith) (by linarith) (by linarith) (by linarith) i
  have hConj1 : ∀ τ ∈ dTris, u ∈ dTriFinset τ → ∀ v ∈ dTriFinset τ \ {u},
      let m_e := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
      let c_τ := dTriCentroid2D qPos τ
      det2D (m_e - qPos u) (c_τ - qPos u) ≠ 0 ∧
      (∀ p ∈ segment ℝ m_e c_τ,
        max (|p.1|) (|p.2|) = 1 ↔
          (p = m_e ∧ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
            ({u, v} : Finset (Fin K₁.n)) ⊆ f)) := by
    intro τ hτ huτ v hv_sd
    obtain ⟨z, _, hvD, huv, _, _, hSet, hdet_mc, _⟩ := hHalfG1 τ hτ huτ v hv_sd
    have he_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
      rw [hSet]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp
    let m_e := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
    let c_τ := dTriCentroid2D qPos τ
    refine ⟨hdet_mc, ?_⟩
    intro p ⟨a, b, ha, hb, hab, hp_eq⟩
    constructor
    · intro hmax
      have hqu := hVertInSq u hu
      have hqv := hVertInSq v hvD
      rcases abs_le.mp hqu.1 with ⟨hux_lo, hux_hi⟩
      rcases abs_le.mp hqu.2 with ⟨huy_lo, huy_hi⟩
      rcases abs_le.mp hqv.1 with ⟨hvx_lo, hvx_hi⟩
      rcases abs_le.mp hqv.2 with ⟨hvy_lo, hvy_hi⟩
      have hmx_eq : m_e.1 = ((qPos u).1 + (qPos v).1) / 2 := by
        simp only [m_e, Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring
      have hmy_eq : m_e.2 = ((qPos u).2 + (qPos v).2) / 2 := by
        simp only [m_e, Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
      obtain ⟨hcx_abs, hcy_abs⟩ := hCentInt τ hτ
      rcases abs_lt.mp hcx_abs with ⟨hcx_lo, hcx_hi⟩
      rcases abs_lt.mp hcy_abs with ⟨hcy_lo, hcy_hi⟩
      have hb0 : b = 0 := by
        rcases eq_or_lt_of_le hb with h0 | hb_pos
        · exact h0.symm
        · exfalso
          have hpx : p.1 = a * m_e.1 + b * c_τ.1 := by
            rw [← hp_eq]; dsimp only [m_e, c_τ]; simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          have hpy : p.2 = a * m_e.2 + b * c_τ.2 := by
            rw [← hp_eq]; dsimp only [m_e, c_τ]; simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          have ha_mx_lo : -a ≤ a * m_e.1 := by
            have : -1 ≤ m_e.1 := by linarith
            linarith [mul_le_mul_of_nonneg_left this ha]
          have ha_mx_hi : a * m_e.1 ≤ a := by
            have : m_e.1 ≤ 1 := by linarith
            linarith [mul_le_mul_of_nonneg_left this ha]
          have hb_cx_lo : -b < b * c_τ.1 := by
            linarith [mul_lt_mul_of_pos_left hcx_lo hb_pos]
          have hb_cx_hi : b * c_τ.1 < b := by
            linarith [mul_lt_mul_of_pos_left hcx_hi hb_pos]
          have ha_my_lo : -a ≤ a * m_e.2 := by
            have : -1 ≤ m_e.2 := by linarith
            linarith [mul_le_mul_of_nonneg_left this ha]
          have ha_my_hi : a * m_e.2 ≤ a := by
            have : m_e.2 ≤ 1 := by linarith
            linarith [mul_le_mul_of_nonneg_left this ha]
          have hb_cy_lo : -b < b * c_τ.2 := by
            linarith [mul_lt_mul_of_pos_left hcy_lo hb_pos]
          have hb_cy_hi : b * c_τ.2 < b := by
            linarith [mul_lt_mul_of_pos_left hcy_hi hb_pos]
          have hp1_lt : |p.1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
          have hp2_lt : |p.2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
          have hmax_lt : max (|p.1|) (|p.2|) < 1 := max_lt hp1_lt hp2_lt
          linarith
      have ha1 : a = 1 := by linarith
      have hp_me : p = m_e := by rw [← hp_eq, ha1, hb0, one_smul, zero_smul, add_zero]
      refine ⟨hp_me, (hEdgeBdryIff u hu v hvD huv ⟨τ, hτ, he_sub⟩).mpr ?_⟩
      rw [hp_me] at hmax
      rintro q ⟨θ₀, θ₁, hθ₀, hθ₁, hθsum, rfl⟩
      have hqx : (θ₀ • qPos u + θ₁ • qPos v).1 = θ₀ * (qPos u).1 + θ₁ * (qPos v).1 := by
        simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      have hqy : (θ₀ • qPos u + θ₁ • qPos v).2 = θ₀ * (qPos u).2 + θ₁ * (qPos v).2 := by
        simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      have hq1_le : |(θ₀ • qPos u + θ₁ • qPos v).1| ≤ 1 := by
        rw [hqx]
        exact abs_le.mpr
          ⟨by linarith [mul_le_mul_of_nonneg_left hux_lo hθ₀, mul_le_mul_of_nonneg_left hvx_lo hθ₁],
           by linarith [mul_le_mul_of_nonneg_left hux_hi hθ₀, mul_le_mul_of_nonneg_left hvx_hi hθ₁]⟩
      have hq2_le : |(θ₀ • qPos u + θ₁ • qPos v).2| ≤ 1 := by
        rw [hqy]
        exact abs_le.mpr
          ⟨by linarith [mul_le_mul_of_nonneg_left huy_lo hθ₀, mul_le_mul_of_nonneg_left hvy_lo hθ₁],
           by linarith [mul_le_mul_of_nonneg_left huy_hi hθ₀, mul_le_mul_of_nonneg_left hvy_hi hθ₁]⟩
      refine ⟨⟨hq1_le, hq2_le⟩, le_antisymm (max_le hq1_le hq2_le) ?_⟩
      have hm_or : |m_e.1| = 1 ∨ |m_e.2| = 1 := by
        rcases max_cases (|m_e.1|) (|m_e.2|) with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rcases hm_or with hm1 | hm2
      · rcases eq_or_eq_neg_of_abs_eq hm1 with hm_pos | hm_neg
        · have hu1 : (qPos u).1 = 1 := by linarith
          have hv1 : (qPos v).1 = 1 := by linarith
          have hq1 : (θ₀ • qPos u + θ₁ • qPos v).1 = 1 := by rw [hqx, hu1, hv1]; linarith
          exact le_trans (by rw [hq1]; norm_num) (le_max_left _ _)
        · have hu1 : (qPos u).1 = -1 := by linarith
          have hv1 : (qPos v).1 = -1 := by linarith
          have hq1 : (θ₀ • qPos u + θ₁ • qPos v).1 = -1 := by rw [hqx, hu1, hv1]; linarith
          exact le_trans (by rw [hq1]; norm_num) (le_max_left _ _)
      · rcases eq_or_eq_neg_of_abs_eq hm2 with hm_pos | hm_neg
        · have hu2 : (qPos u).2 = 1 := by linarith
          have hv2 : (qPos v).2 = 1 := by linarith
          have hq2 : (θ₀ • qPos u + θ₁ • qPos v).2 = 1 := by rw [hqy, hu2, hv2]; linarith
          exact le_trans (by rw [hq2]; norm_num) (le_max_right _ _)
        · have hu2 : (qPos u).2 = -1 := by linarith
          have hv2 : (qPos v).2 = -1 := by linarith
          have hq2 : (θ₀ • qPos u + θ₁ • qPos v).2 = -1 := by rw [hqy, hu2, hv2]; linarith
          exact le_trans (by rw [hq2]; norm_num) (le_max_right _ _)
    · rintro ⟨rfl, hB⟩
      have hm_seg : m_e ∈ segment ℝ (qPos u) (qPos v) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      exact ((hEdgeBdryIff u hu v hvD huv ⟨τ, hτ, he_sub⟩).mp hB hm_seg).2
  have hConj2 : ∀ τ₁ ∈ dTris, u ∈ dTriFinset τ₁ → ∀ v₁ ∈ dTriFinset τ₁ \ {u},
      ∀ τ₂ ∈ dTris, u ∈ dTriFinset τ₂ → ∀ v₂ ∈ dTriFinset τ₂ \ {u},
        (v₁ ≠ v₂ ∨ dTriFinset τ₁ ≠ dTriFinset τ₂) →
        let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁
        let c₁ := dTriCentroid2D qPos τ₁
        let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₂
        let c₂ := dTriCentroid2D qPos τ₂
        Disjoint (triInt2D (qPos u, m₁, c₁)) (triInt2D (qPos u, m₂, c₂)) ∧
        (∀ p ∈ segment ℝ m₁ c₁ ∩ segment ℝ m₂ c₂,
          (dTriFinset τ₁ = dTriFinset τ₂ ∧ p = c₁) ∨ (v₁ = v₂ ∧ p = m₁)) := by
    intro τ₁ hτ₁ huτ₁ v₁ hv₁_sd τ₂ hτ₂ huτ₂ v₂ hv₂_sd hDiff
    obtain ⟨z₁, _, _, huv₁, huz₁, hvz₁, hSet₁, _, hg₁⟩ := hHalfG1 τ₁ hτ₁ huτ₁ v₁ hv₁_sd
    obtain ⟨z₂, _, _, huv₂, huz₂, hvz₂, hSet₂, _, hg₂⟩ := hHalfG1 τ₂ hτ₂ huτ₂ v₂ hv₂_sd
    have hSupportAndOrder : ∀ (p : ℝ × ℝ) (μ₀ μ₁ μ₂ ν₀ ν₁ ν₂ : ℝ),
        0 ≤ μ₀ → 0 < μ₁ → 0 < μ₂ → μ₀ + μ₁ + μ₂ = 1 →
        0 ≤ ν₀ → 0 < ν₁ → 0 < ν₂ → ν₀ + ν₁ + ν₂ = 1 →
        p = μ₀ • qPos u + μ₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁) +
          μ₂ • dTriCentroid2D qPos τ₁ →
        p = ν₀ • qPos u + ν₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₂) +
          ν₂ • dTriCentroid2D qPos τ₂ →
        False := by
      intro p μ₀ μ₁ μ₂ ν₀ ν₁ ν₂ hμ₀ hμ₁ hμ₂ hμsum hν₀ hν₁ hν₂ hνsum hp₁ hp₂
      have hSupp1 : ∀ i : Fin K₁.n, 0 < g₁ p i ↔ i ∈ dTriFinset τ₁ := by
        intro i
        rw [hp₁, hg₁ μ₀ μ₁ μ₂ hμ₀ (le_of_lt hμ₁) (le_of_lt hμ₂) hμsum i, hSet₁]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hiu : i = u
        · subst hiu; simp [huv₁, huz₁]; linarith
        · by_cases hiv : i = v₁
          · subst hiv; simp [hiu, hvz₁]; linarith
          · by_cases hiz : i = z₁
            · subst hiz; simp [hiu, hiv]; linarith
            · simp [hiu, hiv, hiz]
      have hSupp2 : ∀ i : Fin K₁.n, 0 < g₁ p i ↔ i ∈ dTriFinset τ₂ := by
        intro i
        rw [hp₂, hg₂ ν₀ ν₁ ν₂ hν₀ (le_of_lt hν₁) (le_of_lt hν₂) hνsum i, hSet₂]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hiu : i = u
        · subst hiu; simp [huv₂, huz₂]; linarith
        · by_cases hiv : i = v₂
          · subst hiv; simp [hiu, hvz₂]; linarith
          · by_cases hiz : i = z₂
            · subst hiz; simp [hiu, hiv]; linarith
            · simp [hiu, hiv, hiz]
      have hSetEq : dTriFinset τ₁ = dTriFinset τ₂ := by
        ext i; exact (hSupp1 i).symm.trans (hSupp2 i)
      have hv_ne : v₁ ≠ v₂ := hDiff.resolve_right (not_not.mpr hSetEq)
      have hv₂_in1 : v₂ ∈ ({u, v₁, z₁} : Finset (Fin K₁.n)) := by
        rw [← hSet₁, hSetEq, hSet₂]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂_in1
      have hv₂_eq_z₁ : v₂ = z₁ := by
        rcases hv₂_in1 with rfl | rfl | rfl
        · exact absurd rfl huv₂
        · exact absurd rfl hv_ne
        · rfl
      have hz₂_in1 : z₂ ∈ ({u, v₁, z₁} : Finset (Fin K₁.n)) := by
        rw [← hSet₁, hSetEq, hSet₂]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz₂_in1
      have hz₂_eq_v₁ : z₂ = v₁ := by
        rcases hz₂_in1 with rfl | rfl | h_eq
        · exact absurd rfl huz₂
        · rfl
        · exact absurd (hv₂_eq_z₁.trans h_eq.symm) hvz₂
      have hgv1_a : g₁ p v₁ = μ₁ / 2 + μ₂ / 3 := by
        rw [hp₁, hg₁ μ₀ μ₁ μ₂ hμ₀ (le_of_lt hμ₁) (le_of_lt hμ₂) hμsum v₁]
        simp [huv₁.symm, hvz₁]
      have hgz1_a : g₁ p z₁ = μ₂ / 3 := by
        rw [hp₁, hg₁ μ₀ μ₁ μ₂ hμ₀ (le_of_lt hμ₁) (le_of_lt hμ₂) hμsum z₁]
        simp [huz₁.symm, hvz₁.symm]
      have hgv1_b : g₁ p v₁ = ν₂ / 3 := by
        rw [← hz₂_eq_v₁, hp₂, hg₂ ν₀ ν₁ ν₂ hν₀ (le_of_lt hν₁) (le_of_lt hν₂) hνsum z₂]
        simp [huz₂.symm, hvz₂.symm]
      have hgz1_b : g₁ p z₁ = ν₁ / 2 + ν₂ / 3 := by
        rw [← hv₂_eq_z₁, hp₂, hg₂ ν₀ ν₁ ν₂ hν₀ (le_of_lt hν₁) (le_of_lt hν₂) hνsum v₂]
        simp [huv₂.symm, hvz₂]
      linarith
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · intro p hp1 hp2
      obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, hEq1⟩ := hTriIntPos _ _ _ p hp1
      obtain ⟨ν₀, ν₁, ν₂, hν₀, hν₁, hν₂, hνsum, hEq2⟩ := hTriIntPos _ _ _ p hp2
      exact hSupportAndOrder p μ₀ μ₁ μ₂ ν₀ ν₁ ν₂
        (le_of_lt hμ₀) hμ₁ hμ₂ hμsum (le_of_lt hν₀) hν₁ hν₂ hνsum hEq1 hEq2
    · rintro p ⟨⟨a₁, b₁, ha₁, hb₁, hsum₁, hp₁⟩, ⟨a₂, b₂, ha₂, hb₂, hsum₂, hp₂⟩⟩
      have hp1' : p = (0 : ℝ) • qPos u + a₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁) +
          b₁ • dTriCentroid2D qPos τ₁ := by rw [zero_smul, zero_add, hp₁]
      have hp2' : p = (0 : ℝ) • qPos u + a₂ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₂) +
          b₂ • dTriCentroid2D qPos τ₂ := by rw [zero_smul, zero_add, hp₂]
      have hgu1 : g₁ p u = a₁ / 2 + b₁ / 3 := by
        rw [hp1', hg₁ 0 a₁ b₁ le_rfl ha₁ hb₁ (by linarith) u]
        simp [huv₁, huz₁]
      have hgu2 : g₁ p u = a₂ / 2 + b₂ / 3 := by
        rw [hp2', hg₂ 0 a₂ b₂ le_rfl ha₂ hb₂ (by linarith) u]
        simp [huv₂, huz₂]
      have hb_eq : b₁ = b₂ := by linarith
      have ha_eq : a₁ = a₂ := by linarith
      rcases eq_or_lt_of_le hb₁ with hb1_0 | hb1_pos
      · right
        have ha1_1 : a₁ = 1 := by linarith
        have hb2_0 : b₂ = 0 := by linarith
        have ha2_1 : a₂ = 1 := by linarith
        have hp_m1 : p = (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁ := by
          rw [← hp₁, ha1_1, ← hb1_0, one_smul, zero_smul, add_zero]
        refine ⟨?_, hp_m1⟩
        have hgv1_a : g₁ p v₁ = 1 / 2 := by
          rw [hp1', hg₁ 0 a₁ b₁ le_rfl ha₁ hb₁ (by linarith) v₁]
          simp [huv₁.symm, hvz₁, ha1_1, ← hb1_0]
        have hgv1_b := hg₂ 0 a₂ b₂ le_rfl ha₂ hb₂ (by linarith) v₁
        rw [← hp2', hgv1_a, ha2_1, hb2_0] at hgv1_b
        by_contra hne
        simp [huv₁.symm, hne] at hgv1_b
      · rcases eq_or_lt_of_le ha₁ with ha1_0 | ha1_pos
        · left
          have hb1_1 : b₁ = 1 := by linarith
          have ha2_0 : a₂ = 0 := by linarith
          have hb2_1 : b₂ = 1 := by linarith
          have hp_c1 : p = dTriCentroid2D qPos τ₁ := by
            rw [← hp₁, ← ha1_0, hb1_1, zero_smul, one_smul, zero_add]
          refine ⟨?_, hp_c1⟩
          ext i
          have h1 : 0 < g₁ p i ↔ i ∈ dTriFinset τ₁ := by
            rw [hp1', hg₁ 0 a₁ b₁ le_rfl ha₁ hb₁ (by linarith) i, hSet₁, ← ha1_0, hb1_1]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hiu : i = u
            · subst hiu; simp [huv₁, huz₁]
            · by_cases hiv : i = v₁
              · subst hiv; simp [hiu, hvz₁]
              · by_cases hiz : i = z₁
                · subst hiz; simp [hiu, hiv]
                · simp [hiu, hiv, hiz]
          have h2 : 0 < g₁ p i ↔ i ∈ dTriFinset τ₂ := by
            rw [hp2', hg₂ 0 a₂ b₂ le_rfl ha₂ hb₂ (by linarith) i, hSet₂, ha2_0, hb2_1]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hiu : i = u
            · subst hiu; simp [huv₂, huz₂]
            · by_cases hiv : i = v₂
              · subst hiv; simp [hiu, hvz₂]
              · by_cases hiz : i = z₂
                · subst hiz; simp [hiu, hiv]
                · simp [hiu, hiv, hiz]
          exact h1.symm.trans h2
        · exfalso
          exact hSupportAndOrder p 0 a₁ b₁ 0 a₂ b₂ le_rfl ha1_pos hb1_pos (by linarith)
            le_rfl (by linarith) (by linarith) (by linarith) hp1' hp2'
  have hRadSpokes : ∀ τ₁ ∈ dTris, u ∈ dTriFinset τ₁ → ∀ v₁ ∈ dTriFinset τ₁ \ {u},
      ∀ τ₂ ∈ dTris, u ∈ dTriFinset τ₂ → ∀ v₂ ∈ dTriFinset τ₂ \ {u},
        let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁
        let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₂
        let c₂ := dTriCentroid2D qPos τ₂
        (v₁ ≠ v₂ → segment ℝ (qPos u) m₁ ∩ segment ℝ (qPos u) m₂ ⊆ {qPos u}) ∧
        (∀ p ∈ segment ℝ (qPos u) m₁ ∩ segment ℝ m₂ c₂, v₁ = v₂ ∧ p = m₁) := by
    intro τ₁ hτ₁ huτ₁ v₁ hv₁_sd τ₂ hτ₂ huτ₂ v₂ hv₂_sd
    obtain ⟨z₁, _, _, huv₁, huz₁, hvz₁, _, _, hg₁⟩ := hHalfG1 τ₁ hτ₁ huτ₁ v₁ hv₁_sd
    obtain ⟨z₂, _, _, huv₂, huz₂, hvz₂, _, _, hg₂⟩ := hHalfG1 τ₂ hτ₂ huτ₂ v₂ hv₂_sd
    refine ⟨?_, ?_⟩
    · intro hv_ne p ⟨⟨a₁, b₁, ha₁, hb₁, hsum₁, hp₁⟩, ⟨a₂, b₂, ha₂, hb₂, hsum₂, hp₂⟩⟩
      have hp1' : p = a₁ • qPos u + b₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁) +
          (0 : ℝ) • dTriCentroid2D qPos τ₁ := by rw [zero_smul, add_zero, hp₁]
      have hp2' : p = a₂ • qPos u + b₂ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₂) +
          (0 : ℝ) • dTriCentroid2D qPos τ₂ := by rw [zero_smul, add_zero, hp₂]
      have hv1_a : g₁ p v₁ = b₁ / 2 := by
        rw [hp1', hg₁ a₁ b₁ 0 ha₁ hb₁ le_rfl (by linarith) v₁]
        simp [huv₁.symm, hvz₁]
      have hv1_b : g₁ p v₁ = 0 := by
        rw [hp2', hg₂ a₂ b₂ 0 ha₂ hb₂ le_rfl (by linarith) v₁]
        simp [huv₁.symm, hv_ne]
      have hb1_0 : b₁ = 0 := by linarith
      have ha1_1 : a₁ = 1 := by linarith
      rw [Set.mem_singleton_iff, ← hp₁, ha1_1, hb1_0, one_smul, zero_smul, add_zero]
    · rintro p ⟨⟨a₁, b₁, ha₁, hb₁, hsum₁, hp₁⟩, ⟨a₂, b₂, ha₂, hb₂, hsum₂, hp₂⟩⟩
      have hp1' : p = a₁ • qPos u + b₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁) +
          (0 : ℝ) • dTriCentroid2D qPos τ₁ := by rw [zero_smul, add_zero, hp₁]
      have hp2' : p = (0 : ℝ) • qPos u + a₂ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₂) +
          b₂ • dTriCentroid2D qPos τ₂ := by rw [zero_smul, zero_add, hp₂]
      have hu_a : g₁ p u = a₁ + b₁ / 2 := by
        rw [hp1', hg₁ a₁ b₁ 0 ha₁ hb₁ le_rfl (by linarith) u]
        simp [huv₁, huz₁]
      have hu_b : g₁ p u = a₂ / 2 + b₂ / 3 := by
        rw [hp2', hg₂ 0 a₂ b₂ le_rfl ha₂ hb₂ (by linarith) u]
        simp [huv₂, huz₂]
      have ha1_0 : a₁ = 0 := by linarith
      have hb1_1 : b₁ = 1 := by linarith
      have hb2_0 : b₂ = 0 := by linarith
      have ha2_1 : a₂ = 1 := by linarith
      have hp_m1 : p = (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v₁ := by
        rw [← hp₁, ha1_0, hb1_1, zero_smul, one_smul, zero_add]
      refine ⟨?_, hp_m1⟩
      have hgv1_a : g₁ p v₁ = 1 / 2 := by
        rw [hp1', hg₁ a₁ b₁ 0 ha₁ hb₁ le_rfl (by linarith) v₁]
        simp [huv₁.symm, hvz₁, hb1_1]
      have hgv1_b := hg₂ 0 a₂ b₂ le_rfl ha₂ hb₂ (by linarith) v₁
      rw [← hp2', hgv1_a, ha2_1, hb2_0] at hgv1_b
      by_contra hne
      simp [huv₁.symm, hne] at hgv1_b
  have hHalfPlaneUniq : ∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris, ∀ v x₁ x₂ : Fin K₁.n,
      u ≠ v → u ≠ x₁ → v ≠ x₁ → u ≠ x₂ → v ≠ x₂ →
      dTriFinset τ₁ = {u, v, x₁} → dTriFinset τ₂ = {u, v, x₂} →
      0 < det2D (qPos v - qPos u) (qPos x₁ - qPos u) *
          det2D (qPos v - qPos u) (qPos x₂ - qPos u) →
      x₁ = x₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ v x₁ x₂ huv hux₁ hvx₁ hux₂ hvx₂ hSet₁ hSet₂ hProd
    obtain ⟨_, _, hg₁⟩ := hTriBySet τ₁ hτ₁ u v x₁ huv hux₁ hvx₁ hSet₁
    obtain ⟨_, hD2_ne, hg₂⟩ := hTriBySet τ₂ hτ₂ u v x₂ huv hux₂ hvx₂ hSet₂
    let D₁ := det2D (qPos v - qPos u) (qPos x₁ - qPos u)
    let D₂ := det2D (qPos v - qPos u) (qPos x₂ - qPos u)
    have hD2_sq : 0 < D₂ * D₂ := mul_self_pos.mpr hD2_ne
    let γ : ℝ := D₁ / D₂
    have hγ : 0 < γ := by
      have hEq : γ * (D₂ * D₂) =
          det2D (qPos v - qPos u) (qPos x₁ - qPos u) *
            det2D (qPos v - qPos u) (qPos x₂ - qPos u) := by
        dsimp only [γ, D₁, D₂]
        rw [← mul_assoc, div_mul_cancel₀ _ hD2_ne]
      by_contra hle
      have hnp : γ * (D₂ * D₂) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (le_of_lt hD2_sq)
      linarith
    let α : ℝ := det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) / D₂
    have hCramer : qPos x₁ = (1 - α - γ) • qPos u + α • qPos v + γ • qPos x₂ := by
      have h1 : (qPos x₁).1 * D₂ =
          (D₂ - det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) - D₁) * (qPos u).1 +
          det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) * (qPos v).1 +
          D₁ * (qPos x₂).1 := by
        dsimp only [D₁, D₂, det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      have h2 : (qPos x₁).2 * D₂ =
          (D₂ - det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) - D₁) * (qPos u).2 +
          det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) * (qPos v).2 +
          D₁ * (qPos x₂).2 := by
        dsimp only [D₁, D₂, det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        dsimp only [α, γ]
        apply mul_right_cancel₀ hD2_ne
        rw [h1]
        symm
        calc ((1 - det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) / D₂ - D₁ / D₂) * (qPos u).1 +
              det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) / D₂ * (qPos v).1 +
              D₁ / D₂ * (qPos x₂).1) * D₂
            = (D₂ - (det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) / D₂ * D₂) - (D₁ / D₂ * D₂)) * (qPos u).1 +
              (det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) / D₂ * D₂) * (qPos v).1 +
              (D₁ / D₂ * D₂) * (qPos x₂).1 := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hD2_ne, div_mul_cancel₀ _ hD2_ne]
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        dsimp only [α, γ]
        apply mul_right_cancel₀ hD2_ne
        rw [h2]
        symm
        calc ((1 - det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) / D₂ - D₁ / D₂) * (qPos u).2 +
              det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) / D₂ * (qPos v).2 +
              D₁ / D₂ * (qPos x₂).2) * D₂
            = (D₂ - (det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) / D₂ * D₂) - (D₁ / D₂ * D₂)) * (qPos u).2 +
              (det2D (qPos x₁ - qPos u) (qPos x₂ - qPos u) / D₂ * D₂) * (qPos v).2 +
              (D₁ / D₂ * D₂) * (qPos x₂).2 := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hD2_ne, div_mul_cancel₀ _ hD2_ne]
    let denom : ℝ := 4 * (1 + |α| + γ)
    have hdenom : 0 < denom := by dsimp [denom]; linarith [abs_nonneg α]
    let δ : ℝ := 1 / denom
    have hδ : 0 < δ := one_div_pos.mpr hdenom
    have hδ_mul : δ * denom = 1 := one_div_mul_cancel (ne_of_gt hdenom)
    have h4 : 4 * (δ + δ * |α| + δ * γ) = 1 := by
      calc 4 * (δ + δ * |α| + δ * γ) = δ * denom := by dsimp [denom]; ring
        _ = 1 := hδ_mul
    have hd_abs_nonneg : 0 ≤ δ * |α| := mul_nonneg (le_of_lt hδ) (abs_nonneg α)
    have hd_γ_pos : 0 < δ * γ := mul_pos hδ hγ
    have hd_lo : -(δ * |α|) ≤ δ * α := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le α) (le_of_lt hδ)
      linarith
    have hd_hi : δ * α ≤ δ * |α| := mul_le_mul_of_nonneg_left (le_abs_self α) (le_of_lt hδ)
    let p_δ := (1 / 2 - δ) • qPos u + (1 / 2 : ℝ) • qPos v + δ • qPos x₁
    have hp_alt : p_δ = (1 / 2 - δ * α - δ * γ) • qPos u +
        (1 / 2 + δ * α) • qPos v + (δ * γ) • qPos x₂ := by
      dsimp only [p_δ]
      rw [hCramer]
      exact Prod.ext
        (by simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring)
        (by simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring)
    have hg_x1_a : g₁ p_δ x₁ = δ := by
      dsimp only [p_δ]
      rw [hg₁ (1 / 2 - δ) (1 / 2) δ (by linarith) (by norm_num) (le_of_lt hδ) (by ring) x₁]
      simp [hux₁.symm, hvx₁.symm]
    have hg_x1_b := hg₂ (1 / 2 - δ * α - δ * γ) (1 / 2 + δ * α) (δ * γ)
      (by linarith) (by linarith) (le_of_lt hd_γ_pos) (by ring) x₁
    rw [← hp_alt, hg_x1_a] at hg_x1_b
    by_contra hne
    simp [hux₁.symm, hvx₁.symm, hne] at hg_x1_b
    linarith
  refine ⟨hConj1, hConj2, ?_⟩
  intro nSub hnSub
  let zs := dStarVerts u
  have hMaxDich : max (|(qPos u).1|) (|(qPos u).2|) < 1 ∨
      max (|(qPos u).1|) (|(qPos u).2|) = 1 :=
    lt_or_eq_of_le (max_le (hVertInSq u hu).1 (hVertInSq u hu).2)
  let num_sec : ℕ := if max (|(qPos u).1|) (|(qPos u).2|) < 1 then zs.length else zs.length - 1
  have hNumSecBounds : 1 ≤ num_sec ∧ 2 ≤ zs.length ∧ num_sec ≤ zs.length ∧
      (max (|(qPos u).1|) (|(qPos u).2|) < 1 → 3 ≤ num_sec) := by
    dsimp only [num_sec]
    rcases hMaxDich with hlt | heq
    · split_ifs
      have h3 : 3 ≤ zs.length := (hzs_int hlt).1
      exact ⟨by omega, by omega, le_rfl, fun _ => h3⟩
    · split_ifs with hlt
      · exact absurd heq (ne_of_lt hlt)
      · have h2 : 2 ≤ zs.length := (hzs_bdry heq).1
        exact ⟨by omega, h2, Nat.sub_le _ _, fun hlt' => absurd heq (ne_of_lt hlt')⟩
  have hNumSecEq :
      (max (|(qPos u).1|) (|(qPos u).2|) < 1 → num_sec = zs.length) ∧
      (max (|(qPos u).1|) (|(qPos u).2|) = 1 → num_sec = zs.length - 1) := by
    dsimp only [num_sec]
    refine ⟨fun _ => by split_ifs; rfl, fun heq => ?_⟩
    split_ifs with hlt
    · exact absurd heq (ne_of_lt hlt)
    · rfl
  have hSecData : ∀ r < num_sec,
      ∃ (hr : r < zs.length ∧ (r + 1) % zs.length < zs.length),
        let w₁ := zs[r]'hr.1
        let w₂ := zs[(r + 1) % zs.length]'hr.2
        w₁ ∈ DVerts ∧ w₂ ∈ DVerts ∧ u ≠ w₁ ∧ u ≠ w₂ ∧ w₁ ≠ w₂ ∧
        0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
        ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂} ∧
          dTriCentroid2D qPos τ =
            (1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂ := by
    intro r hr_lt
    have hr1 : r < zs.length := Nat.lt_of_lt_of_le hr_lt hNumSecBounds.2.2.1
    have hr2 : (r + 1) % zs.length < zs.length := Nat.mod_lt _ (by omega)
    refine ⟨⟨hr1, hr2⟩, ?_⟩
    set w₁ := zs[r]'hr1
    set w₂ := zs[(r + 1) % zs.length]'hr2
    have hw₁_mem : w₁ ∈ zs := List.getElem_mem _
    have hw₂_mem : w₂ ∈ zs := List.getElem_mem _
    have hw₁D : w₁ ∈ DVerts := hzs_in_D w₁ hw₁_mem
    have hw₂D : w₂ ∈ DVerts := hzs_in_D w₂ hw₂_mem
    have huw₁ : u ≠ w₁ := by
      intro h; have hm : w₁ ∈ dStarVerts u := hw₁_mem
      rw [← h] at hm; exact hu_not_zs hm
    have huw₂ : u ≠ w₂ := by
      intro h; have hm : w₂ ∈ dStarVerts u := hw₂_mem
      rw [← h] at hm; exact hu_not_zs hm
    have hidx_ne : r ≠ (r + 1) % zs.length := by
      have hL2 := hNumSecBounds.2.1
      by_cases hlast : r + 1 < zs.length
      · rw [Nat.mod_eq_of_lt hlast]; omega
      · rw [show r + 1 = zs.length by omega, Nat.mod_self]; omega
    have hw₁₂ : w₁ ≠ w₂ := fun heq => hidx_ne ((hzs_nd.getElem_inj_iff).mp heq)
    have hdet_τ : 0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
        ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂} := by
      rcases hMaxDich with hlt | heq
      · exact (hzs_int hlt).2.2 ⟨r, hr1⟩
      · have hr_next : r + 1 < zs.length := by
          have := hNumSecEq.2 heq; omega
        have hw₂_eq : w₂ = zs[r + 1]'hr_next :=
          hGetIdx zs (Nat.mod_eq_of_lt hr_next) hr2 hr_next
        rw [hw₂_eq]
        exact (hzs_bdry heq).2.2.1 r hr_next
    obtain ⟨hdet_pos, τ, hτ, hSet⟩ := hdet_τ
    have hcent := (hTriBySet τ hτ u w₁ w₂ huw₁ huw₂ hw₁₂ hSet).1
    exact ⟨hw₁D, hw₂D, huw₁, huw₂, hw₁₂, hdet_pos, τ, hτ, hSet, hcent⟩
  have hSecSetNe : ∀ r₁ r₂ : ℕ, r₁ < num_sec → r₂ < num_sec → r₁ ≠ r₂ →
      ∀ (hr₁ : r₁ < zs.length ∧ (r₁ + 1) % zs.length < zs.length)
        (hr₂ : r₂ < zs.length ∧ (r₂ + 1) % zs.length < zs.length),
        ({u, zs[r₁]'hr₁.1, zs[(r₁ + 1) % zs.length]'hr₁.2} : Finset (Fin K₁.n)) ≠
          {u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} := by
    intro r₁ r₂ hr₁_sec hr₂_sec hne hr₁ hr₂ hEqSet
    have h1_in : zs[r₁]'hr₁.1 ∈
        ({u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} : Finset (Fin K₁.n)) := by
      rw [← hEqSet]; simp
    have h2_in : zs[(r₁ + 1) % zs.length]'hr₁.2 ∈
        ({u, zs[r₂]'hr₂.1, zs[(r₂ + 1) % zs.length]'hr₂.2} : Finset (Fin K₁.n)) := by
      rw [← hEqSet]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in h2_in
    have h1_ne_u : zs[r₁]'hr₁.1 ≠ u := by
      intro h; have hm : zs[r₁]'hr₁.1 ∈ zs := List.getElem_mem _
      rw [h] at hm; exact hu_not_zs hm
    have h2_ne_u : zs[(r₁ + 1) % zs.length]'hr₁.2 ≠ u := by
      intro h; have hm : zs[(r₁ + 1) % zs.length]'hr₁.2 ∈ zs := List.getElem_mem _
      rw [h] at hm; exact hu_not_zs hm
    rcases h1_in with h_u | hA | hB
    · exact absurd h_u h1_ne_u
    · exact hne ((hzs_nd.getElem_inj_iff).mp hA)
    · have hr₁_mod : r₁ = (r₂ + 1) % zs.length := (hzs_nd.getElem_inj_iff).mp hB
      rcases h2_in with h_u2 | hC | hD
      · exact absurd h_u2 h2_ne_u
      · have hr₂_mod : (r₁ + 1) % zs.length = r₂ := (hzs_nd.getElem_inj_iff).mp hC
        rcases hMaxDich with hlt | heq
        · have h3 : 3 ≤ zs.length := (hzs_int hlt).1
          by_cases h1_lt : r₁ + 1 < zs.length <;> by_cases h2_lt : r₂ + 1 < zs.length
          · rw [Nat.mod_eq_of_lt h1_lt] at hr₂_mod
            rw [Nat.mod_eq_of_lt h2_lt] at hr₁_mod
            omega
          · rw [show r₂ + 1 = zs.length by omega, Nat.mod_self] at hr₁_mod
            rw [Nat.mod_eq_of_lt h1_lt] at hr₂_mod
            omega
          · rw [show r₁ + 1 = zs.length by omega, Nat.mod_self] at hr₂_mod
            rw [Nat.mod_eq_of_lt h2_lt] at hr₁_mod
            omega
          · omega
        · have := hNumSecEq.2 heq
          rw [Nat.mod_eq_of_lt (by omega)] at hr₁_mod hr₂_mod
          omega
      · have h_eq_mod : (r₁ + 1) % zs.length = (r₂ + 1) % zs.length :=
          (hzs_nd.getElem_inj_iff).mp hD
        rw [← hr₁_mod] at h_eq_mod
        have hL2 := hNumSecBounds.2.1
        by_cases h1_lt : r₁ + 1 < zs.length
        · rw [Nat.mod_eq_of_lt h1_lt] at h_eq_mod; omega
        · rw [show r₁ + 1 = zs.length by omega, Nat.mod_self] at h_eq_mod; omega
  have hExhaust : ∀ τ ∈ dTris, u ∈ dTriFinset τ →
      ∃ r < num_sec, ∃ hr : r < zs.length ∧ (r + 1) % zs.length < zs.length,
        dTriFinset τ = {u, zs[r]'hr.1, zs[(r + 1) % zs.length]'hr.2} := by
    clear hHalfG1 hConj1 hConj2 hRadSpokes
    intro τ hτ huτ
    have hdet_τ : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) :=
      hSqTri.1 _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
    have hExV : ∃ v ∈ dTriFinset τ \ {u}, True := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at huτ
      rcases huτ with rfl | rfl | rfl
      · refine ⟨τ.2.1, ?_, trivial⟩
        rw [Finset.mem_sdiff]; refine ⟨by simp [dTriFinset], ?_⟩
        simp only [Finset.mem_singleton]
        intro h; rw [h] at hdet_τ; dsimp [det2D] at hdet_τ; linarith
      · refine ⟨τ.1, ?_, trivial⟩
        rw [Finset.mem_sdiff]; refine ⟨by simp [dTriFinset], ?_⟩
        simp only [Finset.mem_singleton]
        intro h; rw [h] at hdet_τ; dsimp [det2D] at hdet_τ; linarith
      · refine ⟨τ.1, ?_, trivial⟩
        rw [Finset.mem_sdiff]; refine ⟨by simp [dTriFinset], ?_⟩
        simp only [Finset.mem_singleton]
        intro h; rw [h] at hdet_τ; dsimp [det2D] at hdet_τ; linarith
    obtain ⟨v, hv_sd, _⟩ := hExV
    obtain ⟨_, hvD, huv, z, hzD, huz, hvz, hSet_τ, _, hDz_ne, _⟩ :=
      hDecompTri τ hτ u huτ v hv_sd
    have he_sub : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
      rw [hSet_τ]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp
    have hv_in_zs : v ∈ zs := by
      rcases hMaxDich with hlt | heq
      · exact ((hzs_int hlt).2.1 v hvD huv.symm).mpr ⟨τ, hτ, he_sub⟩
      · exact ((hzs_bdry heq).2.1 v hvD huv.symm).mpr ⟨τ, hτ, he_sub⟩
    obtain ⟨k, hk_lt, hvk⟩ := List.getElem_of_mem hv_in_zs
    let D_z := det2D (qPos v - qPos u) (qPos z - qPos u)
    have hSwap3 : ∀ a b c : Fin K₁.n, ({a, b, c} : Finset (Fin K₁.n)) = {a, c, b} :=
      fun a b c => (hFinsetPerm3 a b c).1
    rcases hMaxDich with hlt | heq
    · have hk_sec : k < num_sec := by rw [hNumSecEq.1 hlt]; exact hk_lt
      have h3 : 3 ≤ zs.length := (hzs_int hlt).1
      rcases lt_or_gt_of_ne hDz_ne with hDz_neg | hDz_pos
      · let r_prev := (k + zs.length - 1) % zs.length
        have hr_prev_sec : r_prev < num_sec := by
          rw [hNumSecEq.1 hlt]; exact Nat.mod_lt _ (by omega)
        obtain ⟨hr_p, _, _, huw1_p, _, hw12_p, hdet_p, τ_p, hτ_p, hSet_p, _⟩ :=
          hSecData r_prev hr_prev_sec
        have hsucc_p : (r_prev + 1) % zs.length = k := by
          dsimp [r_prev]
          rw [Nat.mod_add_mod, show k + zs.length - 1 + 1 = k + zs.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hk_lt]
        have hw2_eq_v : zs[(r_prev + 1) % zs.length]'hr_p.2 = v :=
          (hGetIdx zs hsucc_p _ hk_lt).trans hvk
        have hSet_p' : dTriFinset τ_p = {u, v, zs[r_prev]'hr_p.1} := by
          rw [hSet_p, hw2_eq_v, hSwap3]
        have hDp_neg : det2D (qPos v - qPos u) (qPos (zs[r_prev]'hr_p.1) - qPos u) < 0 := by
          rw [hw2_eq_v] at hdet_p
          have : det2D (qPos v - qPos u) (qPos (zs[r_prev]'hr_p.1) - qPos u) =
              -det2D (qPos (zs[r_prev]'hr_p.1) - qPos u) (qPos v - qPos u) := by
            simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
          linarith
        have hz_eq := hHalfPlaneUniq τ hτ τ_p hτ_p v z (zs[r_prev]'hr_p.1)
          huv huz hvz huw1_p (by rw [← hw2_eq_v]; exact hw12_p.symm) hSet_τ hSet_p'
          (mul_pos_of_neg_of_neg hDz_neg hDp_neg)
        exact ⟨r_prev, hr_prev_sec, hr_p, by rw [hSet_τ, hz_eq, ← hw2_eq_v, hSwap3]⟩
      · obtain ⟨hr_n, _, _, _, huw2_n, hw12_n, hdet_n, τ_n, hτ_n, hSet_n, _⟩ :=
          hSecData k hk_sec
        have hw1_eq_v : zs[k]'hr_n.1 = v := hvk
        have hSet_n' : dTriFinset τ_n = {u, v, zs[(k + 1) % zs.length]'hr_n.2} := by
          rw [hSet_n, hw1_eq_v]
        rw [hw1_eq_v] at hdet_n hw12_n
        have hz_eq := hHalfPlaneUniq τ hτ τ_n hτ_n v z (zs[(k + 1) % zs.length]'hr_n.2)
          huv huz hvz huw2_n hw12_n hSet_τ hSet_n' (mul_pos hDz_pos hdet_n)
        exact ⟨k, hk_sec, hr_n, by rw [hSet_τ, hz_eq, hw1_eq_v]⟩
    · have hnum_eq : num_sec = zs.length - 1 := hNumSecEq.2 heq
      have h2 : 2 ≤ zs.length := (hzs_bdry heq).1
      by_cases hk_int : 0 < k ∧ k + 1 < zs.length
      · rcases lt_or_gt_of_ne hDz_ne with hDz_neg | hDz_pos
        · have hk_p : k - 1 < num_sec := by omega
          obtain ⟨hr_p, _, _, huw1_p, _, hw12_p, hdet_p, τ_p, hτ_p, hSet_p, _⟩ :=
            hSecData (k - 1) hk_p
          have hsucc_p : (k - 1 + 1) % zs.length = k := by
            rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk_lt]
          have hw2_eq_v : zs[(k - 1 + 1) % zs.length]'hr_p.2 = v :=
            (hGetIdx zs hsucc_p _ hk_lt).trans hvk
          have hSet_p' : dTriFinset τ_p = {u, v, zs[k - 1]'hr_p.1} := by
            rw [hSet_p, hw2_eq_v, hSwap3]
          have hDp_neg : det2D (qPos v - qPos u) (qPos (zs[k - 1]'hr_p.1) - qPos u) < 0 := by
            rw [hw2_eq_v] at hdet_p
            have : det2D (qPos v - qPos u) (qPos (zs[k - 1]'hr_p.1) - qPos u) =
                -det2D (qPos (zs[k - 1]'hr_p.1) - qPos u) (qPos v - qPos u) := by
              simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
            linarith
          have hz_eq := hHalfPlaneUniq τ hτ τ_p hτ_p v z (zs[k - 1]'hr_p.1)
            huv huz hvz huw1_p (by rw [← hw2_eq_v]; exact hw12_p.symm) hSet_τ hSet_p'
            (mul_pos_of_neg_of_neg hDz_neg hDp_neg)
          exact ⟨k - 1, hk_p, hr_p, by rw [hSet_τ, hz_eq, ← hw2_eq_v, hSwap3]⟩
        · have hk_n : k < num_sec := by omega
          obtain ⟨hr_n, _, _, _, huw2_n, hw12_n, hdet_n, τ_n, hτ_n, hSet_n, _⟩ :=
            hSecData k hk_n
          have hw1_eq_v : zs[k]'hr_n.1 = v := hvk
          have hSet_n' : dTriFinset τ_n = {u, v, zs[(k + 1) % zs.length]'hr_n.2} := by
            rw [hSet_n, hw1_eq_v]
          rw [hw1_eq_v] at hdet_n hw12_n
          have hz_eq := hHalfPlaneUniq τ hτ τ_n hτ_n v z (zs[(k + 1) % zs.length]'hr_n.2)
            huv huz hvz huw2_n hw12_n hSet_τ hSet_n' (mul_pos hDz_pos hdet_n)
          exact ⟨k, hk_n, hr_n, by rw [hSet_τ, hz_eq, hw1_eq_v]⟩
      · have hk_end : k = 0 ∨ k + 1 = zs.length := by omega
        have hBdryE : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
            ({u, v} : Finset (Fin K₁.n)) ⊆ f := by
          rw [← hvk]
          exact ((hzs_bdry heq).2.2.2 ⟨k, hk_lt⟩).mpr hk_end
        have hMidSeg : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v ∈ segment ℝ (qPos u) (qPos v) :=
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
        have hMidBdry : max (|((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v).1|)
            (|((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v).2|) = 1 :=
          ((hEdgeBdryIff u hu v hvD huv ⟨τ, hτ, he_sub⟩).mp hBdryE hMidSeg).2
        have hWallProd : ∀ x₀ ∈ DVerts,
            det2D (qPos v - qPos u) (qPos x₀ - qPos u) ≠ 0 →
            0 < D_z * det2D (qPos v - qPos u) (qPos x₀ - qPos u) := by
          intro x₀ hx₀D hDx0_ne
          let D₀ := det2D (qPos v - qPos u) (qPos x₀ - qPos u)
          have hProdNe : D_z * D₀ ≠ 0 := mul_ne_zero hDz_ne hDx0_ne
          have hqu := hVertInSq u hu
          have hqv := hVertInSq v hvD
          have hqz := hVertInSq z hzD
          have hqx₀ := hVertInSq x₀ hx₀D
          rcases abs_le.mp hqu.1 with ⟨hux1, hux2⟩
          rcases abs_le.mp hqu.2 with ⟨huy1, huy2⟩
          rcases abs_le.mp hqv.1 with ⟨hvx1, hvx2⟩
          rcases abs_le.mp hqv.2 with ⟨hvy1, hvy2⟩
          rcases abs_le.mp hqz.1 with ⟨hzx1, hzx2⟩
          rcases abs_le.mp hqz.2 with ⟨hzy1, hzy2⟩
          rcases abs_le.mp hqx₀.1 with ⟨hx0x1, hx0x2⟩
          rcases abs_le.mp hqx₀.2 with ⟨hx0y1, hx0y2⟩
          have hm1_eq : ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v).1 =
              ((qPos u).1 + (qPos v).1) / 2 := by
            simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring
          have hm2_eq : ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v).2 =
              ((qPos u).2 + (qPos v).2) / 2 := by
            simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
          have hm_or : |((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v).1| = 1 ∨
              |((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v).2| = 1 := by
            rcases max_cases (|((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v).1|)
              (|((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v).2|) with ⟨h, _⟩ | ⟨h, _⟩
            · exact Or.inl (by linarith)
            · exact Or.inr (by linarith)
          have hNonneg : 0 ≤ D_z * D₀ := by
            rcases hm_or with hm1 | hm2
            · rcases eq_or_eq_neg_of_abs_eq hm1 with hp | hn
              · have hu1 : (qPos u).1 = 1 := by linarith
                have hv1 : (qPos v).1 = 1 := by linarith
                have hId : D_z * D₀ =
                    ((qPos v).2 - (qPos u).2) * ((qPos v).2 - (qPos u).2) *
                      ((1 - (qPos z).1) * (1 - (qPos x₀).1)) := by
                  dsimp only [D_z, D₀, det2D]
                  simp only [Prod.fst_sub, Prod.snd_sub, hu1, hv1]; ring
                rw [hId]
                exact mul_nonneg (mul_self_nonneg _)
                  (mul_nonneg (by linarith) (by linarith))
              · have hu1 : (qPos u).1 = -1 := by linarith
                have hv1 : (qPos v).1 = -1 := by linarith
                have hId : D_z * D₀ =
                    ((qPos v).2 - (qPos u).2) * ((qPos v).2 - (qPos u).2) *
                      (((qPos z).1 + 1) * ((qPos x₀).1 + 1)) := by
                  dsimp only [D_z, D₀, det2D]
                  simp only [Prod.fst_sub, Prod.snd_sub, hu1, hv1]; ring
                rw [hId]
                exact mul_nonneg (mul_self_nonneg _)
                  (mul_nonneg (by linarith) (by linarith))
            · rcases eq_or_eq_neg_of_abs_eq hm2 with hp | hn
              · have hu2 : (qPos u).2 = 1 := by linarith
                have hv2 : (qPos v).2 = 1 := by linarith
                have hId : D_z * D₀ =
                    ((qPos v).1 - (qPos u).1) * ((qPos v).1 - (qPos u).1) *
                      ((1 - (qPos z).2) * (1 - (qPos x₀).2)) := by
                  dsimp only [D_z, D₀, det2D]
                  simp only [Prod.fst_sub, Prod.snd_sub, hu2, hv2]; ring
                rw [hId]
                exact mul_nonneg (mul_self_nonneg _)
                  (mul_nonneg (by linarith) (by linarith))
              · have hu2 : (qPos u).2 = -1 := by linarith
                have hv2 : (qPos v).2 = -1 := by linarith
                have hId : D_z * D₀ =
                    ((qPos v).1 - (qPos u).1) * ((qPos v).1 - (qPos u).1) *
                      (((qPos z).2 + 1) * ((qPos x₀).2 + 1)) := by
                  dsimp only [D_z, D₀, det2D]
                  simp only [Prod.fst_sub, Prod.snd_sub, hu2, hv2]; ring
                rw [hId]
                exact mul_nonneg (mul_self_nonneg _)
                  (mul_nonneg (by linarith) (by linarith))
          exact lt_of_le_of_ne hNonneg hProdNe.symm
        rcases hk_end with hk0 | hklast
        · subst hk0
          have h0_sec : 0 < num_sec := by omega
          obtain ⟨hr0, _, hw2D, _, huw2, hw12, hdet0, τ₀, hτ₀, hSet₀, _⟩ := hSecData 0 h0_sec
          have hw1_eq_v : zs[0]'hr0.1 = v := hvk
          rw [hw1_eq_v] at hSet₀ hdet0 hw12
          have hz_eq := hHalfPlaneUniq τ hτ τ₀ hτ₀ v z (zs[(0 + 1) % zs.length]'hr0.2)
            huv huz hvz huw2 hw12 hSet_τ hSet₀ (hWallProd _ hw2D (ne_of_gt hdet0))
          exact ⟨0, h0_sec, hr0, by rw [hSet_τ, hz_eq, hw1_eq_v]⟩
        · let r₀ := zs.length - 2
          have hr₀_sec : r₀ < num_sec := by omega
          obtain ⟨hr0, hw1D, _, huw1, _, hw12, hdet0, τ₀, hτ₀, hSet₀, _⟩ :=
            hSecData r₀ hr₀_sec
          have hsucc0 : (r₀ + 1) % zs.length = k := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hw2_eq_v : zs[(r₀ + 1) % zs.length]'hr0.2 = v :=
            (hGetIdx zs hsucc0 _ hk_lt).trans hvk
          have hSet₀' : dTriFinset τ₀ = {u, v, zs[r₀]'hr0.1} := by
            rw [hSet₀, hw2_eq_v, hSwap3]
          have hdet0' : det2D (qPos v - qPos u) (qPos (zs[r₀]'hr0.1) - qPos u) ≠ 0 := by
            rw [hw2_eq_v] at hdet0
            intro h0
            have : det2D (qPos v - qPos u) (qPos (zs[r₀]'hr0.1) - qPos u) =
                -det2D (qPos (zs[r₀]'hr0.1) - qPos u) (qPos v - qPos u) := by
              simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
            linarith
          have hz_eq := hHalfPlaneUniq τ hτ τ₀ hτ₀ v z (zs[r₀]'hr0.1)
            huv huz hvz huw1 (by rw [← hw2_eq_v]; exact hw12.symm) hSet_τ hSet₀'
            (hWallProd _ hw1D hdet0')
          exact ⟨r₀, hr₀_sec, hr0, by rw [hSet_τ, hz_eq, ← hw2_eq_v, hSwap3]⟩
  let secBlkRaw : ℕ → List ((ℝ × ℝ) × (ℝ × ℝ)) := fun r =>
    if hr : r < zs.length ∧ (r + 1) % zs.length < zs.length then
      let w₁ := zs[r]'hr.1
      let w₂ := zs[(r + 1) % zs.length]'hr.2
      let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
      let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁
      let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂
      let c_τ := (1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂
      let N₁ := nSub w₁ τ_s
      let N₂ := nSub w₂ τ_s
      ((List.range N₁).map (fun k =>
        (wallFanPt2D m₁ c_τ N₁ k, wallFanPt2D m₁ c_τ N₁ (k + 1)))) ++
      ((List.range N₂).reverse.map (fun k =>
        (wallFanPt2D m₂ c_τ N₂ (k + 1), wallFanPt2D m₂ c_τ N₂ k)))
    else []
  have hSecBlkProps : ∀ r < num_sec,
      ∃ (hr : r < zs.length ∧ (r + 1) % zs.length < zs.length)
        (τ : Fin K₁.n × Fin K₁.n × Fin K₁.n),
        let w₁ := zs[r]'hr.1
        let w₂ := zs[(r + 1) % zs.length]'hr.2
        let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
        let m₁ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁
        let m₂ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂
        let c_τ := dTriCentroid2D qPos τ
        let N₁ := nSub w₁ τ_s
        let N₂ := nSub w₂ τ_s
        τ ∈ dTris ∧ dTriFinset τ = τ_s ∧ u ≠ w₁ ∧ u ≠ w₂ ∧ w₁ ≠ w₂ ∧
        (secBlkRaw r).length = N₁ + N₂ ∧
        2 ≤ (secBlkRaw r).length ∧
        (∀ h0 : 0 < (secBlkRaw r).length, ((secBlkRaw r)[0]'h0).1 = m₁) ∧
        (∀ hL : 0 < (secBlkRaw r).length,
          ((secBlkRaw r)[(secBlkRaw r).length - 1]'(Nat.sub_lt hL Nat.zero_lt_one)).2 = m₂) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < (secBlkRaw r).length,
          ((secBlkRaw r)[k]'(Nat.lt_of_succ_lt hk)).2 = ((secBlkRaw r)[k + 1]'hk).1) ∧
        segment ℝ m₁ c_τ ∪ segment ℝ m₂ c_τ = (⋃ seg ∈ secBlkRaw r, segment ℝ seg.1 seg.2) ∧
        triHull2D (qPos u, m₁, c_τ) ∪ triHull2D (qPos u, m₂, c_τ) =
          (⋃ seg ∈ secBlkRaw r, triHull2D (qPos u, seg.1, seg.2)) ∧
        (∀ seg ∈ secBlkRaw r, seg.1 ≠ seg.2 ∧ 0 < det2D (seg.1 - qPos u) (seg.2 - qPos u)) ∧
        (∀ k : Fin (secBlkRaw r).length,
          (k.val < N₁ →
            segment ℝ ((secBlkRaw r)[k.val]'k.isLt).1 ((secBlkRaw r)[k.val]'k.isLt).2 ⊆
              segment ℝ m₁ c_τ ∧
            (m₁ ∈ segment ℝ ((secBlkRaw r)[k.val]'k.isLt).1 ((secBlkRaw r)[k.val]'k.isLt).2 →
              k.val = 0)) ∧
          (N₁ ≤ k.val →
            segment ℝ ((secBlkRaw r)[k.val]'k.isLt).1 ((secBlkRaw r)[k.val]'k.isLt).2 ⊆
              segment ℝ m₂ c_τ ∧
            (m₂ ∈ segment ℝ ((secBlkRaw r)[k.val]'k.isLt).1 ((secBlkRaw r)[k.val]'k.isLt).2 →
              k.val + 1 = (secBlkRaw r).length))) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < (secBlkRaw r).length,
          segment ℝ ((secBlkRaw r)[k]'(Nat.lt_of_succ_lt hk)).1
              ((secBlkRaw r)[k]'(Nat.lt_of_succ_lt hk)).2 ∩
            segment ℝ ((secBlkRaw r)[k + 1]'hk).1 ((secBlkRaw r)[k + 1]'hk).2 ⊆
            {((secBlkRaw r)[k]'(Nat.lt_of_succ_lt hk)).2}) ∧
        (∀ a b : Fin (secBlkRaw r).length, a.val + 1 < b.val →
          Disjoint (segment ℝ ((secBlkRaw r)[a.val]'a.isLt).1 ((secBlkRaw r)[a.val]'a.isLt).2)
                   (segment ℝ ((secBlkRaw r)[b.val]'b.isLt).1 ((secBlkRaw r)[b.val]'b.isLt).2)) := by
    intro r hr_lt
    obtain ⟨hr, _, _, huw₁, huw₂, hw₁₂, hdet, τ, hτ, hSet, hcent⟩ := hSecData r hr_lt
    set w₁ := zs[r]'hr.1
    set w₂ := zs[(r + 1) % zs.length]'hr.2
    let τ_s : Finset (Fin K₁.n) := {u, w₁, w₂}
    have hN₁ : 1 ≤ nSub w₁ τ_s := hnSub w₁ τ_s
    have hN₂ : 1 ≤ nSub w₂ τ_s := hnSub w₂ τ_s
    have hBlkEq : secBlkRaw r =
        ((List.range (nSub w₁ τ_s)).map (fun k =>
          (wallFanPt2D ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁)
            ((1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂)
            (nSub w₁ τ_s) k,
           wallFanPt2D ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₁)
            ((1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂)
            (nSub w₁ τ_s) (k + 1)))) ++
        ((List.range (nSub w₂ τ_s)).reverse.map (fun k =>
          (wallFanPt2D ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂)
            ((1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂)
            (nSub w₂ τ_s) (k + 1),
           wallFanPt2D ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w₂)
            ((1 / 3 : ℝ) • qPos u + (1 / 3 : ℝ) • qPos w₁ + (1 / 3 : ℝ) • qPos w₂)
            (nSub w₂ τ_s) k))) := by
      dsimp only [secBlkRaw]
      split_ifs
      rfl
    have hS2 := hSecSubdiv (qPos u) (qPos w₁) (qPos w₂) (nSub w₁ τ_s) (nSub w₂ τ_s)
      hdet hN₁ hN₂
    dsimp only at hS2
    rw [← hBlkEq, ← hcent] at hS2
    refine ⟨hr, τ, hτ, hSet, huw₁, huw₂, hw₁₂, hS2.1, by omega,
      hS2.2.1, hS2.2.2.1, hS2.2.2.2.1, hS2.2.2.2.2.1, hS2.2.2.2.2.2.1,
      hS2.2.2.2.2.2.2.1, hS2.2.2.2.2.2.2.2.1, hS2.2.2.2.2.2.2.2.2.1,
      hS2.2.2.2.2.2.2.2.2.2⟩
  clear hSqTri hDVertsIff hdTriFull hEdgeBdryIff hzs_int hzs_bdry hVertInSq hCentInt
    hDecompTri hHalfG1 hConj1 hHalfPlaneUniq hSecData
  change (let segs2D := (List.range num_sec).flatMap secBlkRaw
    segs2D ≠ [] ∧
    dualGammaInt2D qPos dTris u = (⋃ seg ∈ segs2D, segment ℝ seg.1 seg.2) ∧
    dualStar2D qPos dTris u = (⋃ seg ∈ segs2D, triHull2D (qPos u, seg.1, seg.2)) ∧
    (∀ seg ∈ segs2D, seg.1 ≠ seg.2 ∧ 0 < det2D (seg.1 - qPos u) (seg.2 - qPos u)) ∧
    (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
      3 ≤ segs2D.length ∧
      IsPosOrientedSimplePoly2D (segs2D.map Prod.fst)) ∧
    (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
      ∀ hne : 0 < segs2D.length,
        IsPosOrientedSimplePoly2D
          ([qPos u] ++ segs2D.map Prod.fst ++
            [(segs2D[segs2D.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2])))
  revert hNumSecBounds hNumSecEq hSecSetNe hExhaust hSecBlkProps
  generalize secBlkRaw = secBlk
  generalize num_sec = numSecV
  clear secBlkRaw num_sec
  intro hNumSecBounds hNumSecEq hSecSetNe hExhaust hSecBlkProps
  let num_sec := numSecV
  let segs2D := (List.range num_sec).flatMap secBlk
  obtain ⟨hSegsLen2, blkR, blkK, hBlkGet, hBlkZero, hBlkLast, hBlkLt, hBlkSucc⟩ :=
    hFlatIdx num_sec secBlk hNumSecBounds.1
      (by intro r hr; obtain ⟨_, _, _, _, _, _, _, _, h2, _⟩ := hSecBlkProps r hr; exact h2)
  change segs2D ≠ [] ∧
    dualGammaInt2D qPos dTris u = (⋃ seg ∈ segs2D, segment ℝ seg.1 seg.2) ∧
    dualStar2D qPos dTris u = (⋃ seg ∈ segs2D, triHull2D (qPos u, seg.1, seg.2)) ∧
    (∀ seg ∈ segs2D, seg.1 ≠ seg.2 ∧ 0 < det2D (seg.1 - qPos u) (seg.2 - qPos u)) ∧
    (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
      3 ≤ segs2D.length ∧
      IsPosOrientedSimplePoly2D (segs2D.map Prod.fst)) ∧
    (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
      ∀ hne : 0 < segs2D.length,
        IsPosOrientedSimplePoly2D
          ([qPos u] ++ segs2D.map Prod.fst ++
            [(segs2D[segs2D.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2]))
  have hSegsPos : 0 < segs2D.length := by
    have := hNumSecBounds.1
    dsimp only [segs2D] at *; omega
  have hSegsNeNil : segs2D ≠ [] := List.ne_nil_of_length_pos hSegsPos
  have hSegsDet : ∀ seg ∈ segs2D,
      seg.1 ≠ seg.2 ∧ 0 < det2D (seg.1 - qPos u) (seg.2 - qPos u) := by
    intro seg hseg
    dsimp only [segs2D] at hseg
    rw [List.mem_flatMap] at hseg
    rcases hseg with ⟨r, hr_mem, hseg_r⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hDet, _⟩ :=
      hSecBlkProps r (List.mem_range.mp hr_mem)
    exact hDet seg hseg_r
  have hSegsChain : ∀ k : ℕ, ∀ hk : k + 1 < segs2D.length,
      (segs2D[k]'(Nat.lt_of_succ_lt hk)).2 = (segs2D[k + 1]'hk).1 := by
    intro k hk
    let i1 : Fin segs2D.length := ⟨k, Nat.lt_of_succ_lt hk⟩
    let i2 : Fin segs2D.length := ⟨k + 1, hk⟩
    obtain ⟨hr1, hk1_lt, hget1⟩ := hBlkGet i1
    obtain ⟨hr2, hk2_lt, hget2⟩ := hBlkGet i2
    change (segs2D[i1.val]'i1.isLt).2 = (segs2D[i2.val]'i2.isLt).1
    rw [hget1, hget2]
    rcases (hBlkSucc i1 i2).mp rfl with ⟨hreq, hkeq⟩ | ⟨hreq, hklast, hk2_0⟩
    · have hk1_succ : blkK i1 + 1 < (secBlk (blkR i1)).length := by
        rw [hreq]; exact hkeq ▸ hk2_lt
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hCh, _⟩ := hSecBlkProps (blkR i1) hr1
      exact (hCh (blkK i1) hk1_succ).trans
        (congrArg Prod.fst (hGetIdx2 (congrArg secBlk hreq) hkeq hk1_succ hk2_lt))
    · obtain ⟨hr_z1, _, _, _, _, _, _, _, h2_1, _, hLast1, _⟩ := hSecBlkProps (blkR i1) hr1
      obtain ⟨hr_z2, _, _, _, _, _, _, _, h2_2, hFirst2, _⟩ := hSecBlkProps (blkR i2) hr2
      have hpos1 : 0 < (secBlk (blkR i1)).length := by omega
      have hpos2 : 0 < (secBlk (blkR i2)).length := by omega
      have hend1 : ((secBlk (blkR i1))[blkK i1]'hk1_lt).2 =
          (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[(blkR i1 + 1) % zs.length]'hr_z1.2) := by
        rw [hGetIdx (secBlk (blkR i1)) (show blkK i1 = (secBlk (blkR i1)).length - 1 by omega)
          hk1_lt (Nat.sub_lt hpos1 Nat.zero_lt_one)]
        exact hLast1 hpos1
      have hstart2 : ((secBlk (blkR i2))[blkK i2]'hk2_lt).1 =
          (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[blkR i2]'hr_z2.1) := by
        rw [hGetIdx (secBlk (blkR i2)) hk2_0 hk2_lt hpos2]
        exact hFirst2 hpos2
      have hmod : (blkR i1 + 1) % zs.length = blkR i2 := by
        rw [hreq, Nat.mod_eq_of_lt hr_z2.1]
      rw [hend1, hstart2, hGetIdx zs hmod hr_z1.2 hr_z2.1]
  have hCrossBlock : ∀ (i1 i2 : Fin segs2D.length) (p : ℝ × ℝ),
      blkR i1 < blkR i2 →
      p ∈ segment ℝ (segs2D[i1.val]'i1.isLt).1 (segs2D[i1.val]'i1.isLt).2 ∩
          segment ℝ (segs2D[i2.val]'i2.isLt).1 (segs2D[i2.val]'i2.isLt).2 →
      (i1.val + 1 = i2.val ∧ p = (segs2D[i1.val]'i1.isLt).2) ∨
      (max (|(qPos u).1|) (|(qPos u).2|) < 1 ∧
        i1.val = 0 ∧ i2.val + 1 = segs2D.length ∧ p = (segs2D[0]'hSegsPos).1) := by
    intro i1 i2 p hr_lt ⟨hp1, hp2⟩
    obtain ⟨hr1, hk1_lt, hget1⟩ := hBlkGet i1
    obtain ⟨hr2, hk2_lt, hget2⟩ := hBlkGet i2
    rw [hget1] at hp1
    rw [hget2] at hp2
    obtain ⟨hr_z1, τ₁, hτ₁, hSet₁, huw1_1, huw2_1, _, _, _, _, hLast1, _, _, _, _, hSub1, _⟩ :=
      hSecBlkProps (blkR i1) hr1
    obtain ⟨hr_z2, τ₂, hτ₂, hSet₂, huw1_2, huw2_2, _, _, _, _, _, _, _, _, _, hSub2, _⟩ :=
      hSecBlkProps (blkR i2) hr2
    have hSetNe12 : dTriFinset τ₁ ≠ dTriFinset τ₂ := by
      rw [hSet₁, hSet₂]
      exact hSecSetNe (blkR i1) (blkR i2) hr1 hr2 (ne_of_lt hr_lt) hr_z1 hr_z2
    have huτ₁ : u ∈ dTriFinset τ₁ := by rw [hSet₁]; simp
    have huτ₂ : u ∈ dTriFinset τ₂ := by rw [hSet₂]; simp
    have hSide1 : ∃ idx1 : Fin zs.length,
        ((idx1.val = blkR i1 ∧
          (p = (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[idx1.val]'idx1.isLt) → blkK i1 = 0)) ∨
         (idx1.val = (blkR i1 + 1) % zs.length ∧
          (p = (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[idx1.val]'idx1.isLt) →
            blkK i1 + 1 = (secBlk (blkR i1)).length))) ∧
        zs[idx1.val]'idx1.isLt ∈ dTriFinset τ₁ \ {u} ∧
        p ∈ segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[idx1.val]'idx1.isLt))
          (dTriCentroid2D qPos τ₁) := by
      let N1_a := nSub (zs[blkR i1]'hr_z1.1) {u, zs[blkR i1]'hr_z1.1, zs[(blkR i1 + 1) % zs.length]'hr_z1.2}
      by_cases hlt_k1 : blkK i1 < N1_a
      · obtain ⟨hsub, hlock⟩ := (hSub1 ⟨blkK i1, hk1_lt⟩).1 hlt_k1
        exact ⟨⟨blkR i1, hr_z1.1⟩, Or.inl ⟨rfl, fun hp_eq => hlock (hp_eq ▸ hp1)⟩,
          by rw [hSet₁]; simp [huw1_1.symm], hsub hp1⟩
      · obtain ⟨hsub, hlock⟩ := (hSub1 ⟨blkK i1, hk1_lt⟩).2 (Nat.le_of_not_lt hlt_k1)
        exact ⟨⟨(blkR i1 + 1) % zs.length, hr_z1.2⟩, Or.inr ⟨rfl, fun hp_eq => hlock (hp_eq ▸ hp1)⟩,
          by rw [hSet₁]; simp [huw2_1.symm], hsub hp1⟩
    have hSide2 : ∃ idx2 : Fin zs.length,
        ((idx2.val = blkR i2 ∧
          (p = (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[idx2.val]'idx2.isLt) → blkK i2 = 0)) ∨
         (idx2.val = (blkR i2 + 1) % zs.length ∧
          (p = (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[idx2.val]'idx2.isLt) →
            blkK i2 + 1 = (secBlk (blkR i2)).length))) ∧
        zs[idx2.val]'idx2.isLt ∈ dTriFinset τ₂ \ {u} ∧
        p ∈ segment ℝ ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[idx2.val]'idx2.isLt))
          (dTriCentroid2D qPos τ₂) := by
      let N1_b := nSub (zs[blkR i2]'hr_z2.1) {u, zs[blkR i2]'hr_z2.1, zs[(blkR i2 + 1) % zs.length]'hr_z2.2}
      by_cases hlt_k2 : blkK i2 < N1_b
      · obtain ⟨hsub, hlock⟩ := (hSub2 ⟨blkK i2, hk2_lt⟩).1 hlt_k2
        exact ⟨⟨blkR i2, hr_z2.1⟩, Or.inl ⟨rfl, fun hp_eq => hlock (hp_eq ▸ hp2)⟩,
          by rw [hSet₂]; simp [huw1_2.symm], hsub hp2⟩
      · obtain ⟨hsub, hlock⟩ := (hSub2 ⟨blkK i2, hk2_lt⟩).2 (Nat.le_of_not_lt hlt_k2)
        exact ⟨⟨(blkR i2 + 1) % zs.length, hr_z2.2⟩, Or.inr ⟨rfl, fun hp_eq => hlock (hp_eq ▸ hp2)⟩,
          by rw [hSet₂]; simp [huw2_2.symm], hsub hp2⟩
    clear hSet₁ hSet₂ huw1_1 huw2_1 huw1_2 huw2_2 hSub1 hSub2 hp1 hp2
    obtain ⟨idx1, hChoice1, hv1_sd, hp_seg1⟩ := hSide1
    obtain ⟨idx2, hChoice2, hv2_sd, hp_seg2⟩ := hSide2
    have hInter := (hConj2 τ₁ hτ₁ huτ₁ _ hv1_sd τ₂ hτ₂ huτ₂ _ hv2_sd (Or.inr hSetNe12)).2
      p ⟨hp_seg1, hp_seg2⟩
    clear hτ₁ hτ₂ huτ₁ huτ₂ hv1_sd hv2_sd hp_seg1 hp_seg2
    rcases hInter with ⟨hEqSet, _⟩ | ⟨hv_eq, hp_m⟩
    · exact absurd hEqSet hSetNe12
    · clear hSetNe12
      have hIdxEq : idx1.val = idx2.val := (hzs_nd.getElem_inj_iff).mp hv_eq
      have hp_m2 : p = (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[idx2.val]'idx2.isLt) :=
        hv_eq ▸ hp_m
      clear hv_eq
      have hr1_z : blkR i1 < zs.length := hr_z1.1
      have hr2_z : blkR i2 < zs.length := hr_z2.1
      rcases hChoice1 with ⟨hi1_eq, hLock1⟩ | ⟨hi1_eq, hLock1⟩ <;>
        rcases hChoice2 with ⟨hi2_eq, hLock2⟩ | ⟨hi2_eq, hLock2⟩
      · omega
      · right
        have hmod2 : (blkR i2 + 1) % zs.length = blkR i1 := by omega
        have hr2_end : blkR i2 + 1 = zs.length := by
          by_cases hlt2 : blkR i2 + 1 < zs.length
          · rw [Nat.mod_eq_of_lt hlt2] at hmod2; omega
          · omega
        have hr1_0 : blkR i1 = 0 := by
          rw [hr2_end, Nat.mod_self] at hmod2; exact hmod2.symm
        have hMaxLt : max (|(qPos u).1|) (|(qPos u).2|) < 1 := by
          rcases hMaxDich with hlt | heq
          · exact hlt
          · exfalso
            have := hNumSecEq.2 heq
            omega
        have hr2_sec_end : blkR i2 + 1 = num_sec := by
          dsimp only [num_sec]; rw [hNumSecEq.1 hMaxLt]; exact hr2_end
        have hk1_0 : blkK i1 = 0 := hLock1 hp_m
        have hk2_last : blkK i2 + 1 = (secBlk (blkR i2)).length := hLock2 hp_m2
        have hi1_0 : i1.val = 0 := (hBlkZero i1).mpr ⟨hr1_0, hk1_0⟩
        have hi2_last : i2.val + 1 = segs2D.length := (hBlkLast i2).mpr ⟨hr2_sec_end, hk2_last⟩
        refine ⟨hMaxLt, hi1_0, hi2_last, ?_⟩
        obtain ⟨hr0, hk0_lt, hget0⟩ := hBlkGet ⟨0, hSegsPos⟩
        obtain ⟨hr0_0, hk0_0⟩ := (hBlkZero ⟨0, hSegsPos⟩).mp rfl
        have hpos0 : 0 < (secBlk 0).length := by rw [← hr1_0]; omega
        obtain ⟨_, _, _, _, _, _, _, _, _, hFirst0_fn, _⟩ := hSecBlkProps 0 (by omega)
        have hFirst0 := hFirst0_fn hpos0
        change p = (segs2D[(⟨0, hSegsPos⟩ : Fin segs2D.length).val]'hSegsPos).1
        rw [hget0]
        have hEqStart : ((secBlk (blkR ⟨0, hSegsPos⟩))[blkK ⟨0, hSegsPos⟩]'hk0_lt).1 =
            ((secBlk 0)[0]'hpos0).1 :=
          congrArg Prod.fst (hGetIdx2 (congrArg secBlk hr0_0) hk0_0 hk0_lt hpos0)
        rw [hEqStart, hFirst0, hp_m, hGetIdx zs (hi1_eq.trans hr1_0) idx1.isLt (by omega)]
      · left
        have hr1_succ_lt : blkR i1 + 1 < zs.length := by omega
        have hreq : blkR i1 + 1 = blkR i2 := by
          rw [Nat.mod_eq_of_lt hr1_succ_lt] at hi1_eq
          omega
        have hk1_last : blkK i1 + 1 = (secBlk (blkR i1)).length := hLock1 hp_m
        have hk2_0 : blkK i2 = 0 := hLock2 hp_m2
        refine ⟨(hBlkSucc i1 i2).mpr (Or.inr ⟨hreq, hk1_last, hk2_0⟩), ?_⟩
        rw [hget1]
        have hpos1 : 0 < (secBlk (blkR i1)).length := by omega
        rw [hGetIdx (secBlk (blkR i1)) (show blkK i1 = (secBlk (blkR i1)).length - 1 by omega)
          hk1_lt (Nat.sub_lt hpos1 Nat.zero_lt_one), hLast1 hpos1, hp_m,
          hGetIdx zs hi1_eq idx1.isLt hr_z1.2]
      · exfalso
        have hr1_succ_lt : blkR i1 + 1 < zs.length := by omega
        rw [Nat.mod_eq_of_lt hr1_succ_lt] at hi1_eq
        by_cases hlt2 : blkR i2 + 1 < zs.length
        · rw [Nat.mod_eq_of_lt hlt2] at hi2_eq; omega
        · rw [show blkR i2 + 1 = zs.length by omega, Nat.mod_self] at hi2_eq; omega
  have hSegsAdj : ∀ k : ℕ, ∀ hk : k + 1 < segs2D.length,
      segment ℝ (segs2D[k]'(Nat.lt_of_succ_lt hk)).1 (segs2D[k]'(Nat.lt_of_succ_lt hk)).2 ∩
        segment ℝ (segs2D[k + 1]'hk).1 (segs2D[k + 1]'hk).2 ⊆
        {(segs2D[k]'(Nat.lt_of_succ_lt hk)).2} := by
    intro k hk p hp
    let i1 : Fin segs2D.length := ⟨k, Nat.lt_of_succ_lt hk⟩
    let i2 : Fin segs2D.length := ⟨k + 1, hk⟩
    obtain ⟨hr1, hk1_lt, hget1⟩ := hBlkGet i1
    obtain ⟨hr2, hk2_lt, hget2⟩ := hBlkGet i2
    rcases (hBlkSucc i1 i2).mp rfl with ⟨hreq, hkeq⟩ | ⟨hreq, _, _⟩
    · change p ∈ segment ℝ (segs2D[i1.val]'i1.isLt).1 (segs2D[i1.val]'i1.isLt).2 ∩
          segment ℝ (segs2D[i2.val]'i2.isLt).1 (segs2D[i2.val]'i2.isLt).2 at hp
      change p ∈ {(segs2D[i1.val]'i1.isLt).2}
      rw [hget1] at hp ⊢
      rw [hget2] at hp
      have hk1_succ : blkK i1 + 1 < (secBlk (blkR i1)).length := by
        rw [hreq]; exact hkeq ▸ hk2_lt
      have hp2' : p ∈ segment ℝ ((secBlk (blkR i1))[blkK i1 + 1]'hk1_succ).1
          ((secBlk (blkR i1))[blkK i1 + 1]'hk1_succ).2 := by
        have hEqSeg : ((secBlk (blkR i2))[blkK i2]'hk2_lt) =
            ((secBlk (blkR i1))[blkK i1 + 1]'hk1_succ) :=
          hGetIdx2 (congrArg secBlk hreq.symm) hkeq.symm hk2_lt hk1_succ
        rw [← hEqSeg]
        exact hp.2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAdj1, _⟩ := hSecBlkProps (blkR i1) hr1
      exact hAdj1 (blkK i1) hk1_succ ⟨hp.1, hp2'⟩
    · rcases hCrossBlock i1 i2 p (by omega) hp with ⟨_, hp_eq⟩ | ⟨_, hi1_0, hi2_last, _⟩
      · exact Set.mem_singleton_iff.mpr hp_eq
      · exfalso
        have h3 := hNumSecBounds.2.2.2 (by
          rcases hMaxDich with hlt | heq
          · exact hlt
          · exfalso
            dsimp [i1, i2] at hi1_0 hi2_last
            have := hSegsLen2; have := hNumSecBounds.1
            dsimp only [segs2D] at *; omega)
        dsimp [i1, i2] at hi1_0 hi2_last
        dsimp only [segs2D] at *; omega
  have hSegsNonAdj : ∀ a b : Fin segs2D.length, a.val + 1 < b.val →
      (max (|(qPos u).1|) (|(qPos u).2|) < 1 → ¬ (a.val = 0 ∧ b.val + 1 = segs2D.length)) →
      Disjoint (segment ℝ (segs2D[a.val]'a.isLt).1 (segs2D[a.val]'a.isLt).2)
               (segment ℝ (segs2D[b.val]'b.isLt).1 (segs2D[b.val]'b.isLt).2) := by
    intro a b hab hNoWrap
    rw [Set.disjoint_left]
    intro p hpa hpb
    have hab_lt : a.val < b.val := by omega
    rcases (hBlkLt a b).mp hab_lt with hr_lt | ⟨hr_eq, hk_lt⟩
    · rcases hCrossBlock a b p hr_lt ⟨hpa, hpb⟩ with ⟨hsucc, _⟩ | ⟨hMaxLt, ha0, hblast, _⟩
      · omega
      · exact hNoWrap hMaxLt ⟨ha0, hblast⟩
    · have hk_not_succ : blkK a + 1 ≠ blkK b := by
        intro hkeq
        have := (hBlkSucc a b).mpr (Or.inl ⟨hr_eq, hkeq⟩)
        omega
      have hk_gt1 : blkK a + 1 < blkK b := by omega
      obtain ⟨hra, hka_lt, hgeta⟩ := hBlkGet a
      obtain ⟨_, hkb_lt, hgetb⟩ := hBlkGet b
      rw [hgeta] at hpa
      rw [hgetb] at hpb
      have hkb_lt' : blkK b < (secBlk (blkR a)).length := hr_eq ▸ hkb_lt
      have hpb' : p ∈ segment ℝ ((secBlk (blkR a))[blkK b]'hkb_lt').1
          ((secBlk (blkR a))[blkK b]'hkb_lt').2 := by
        have hEqSeg : ((secBlk (blkR b))[blkK b]'hkb_lt) =
            ((secBlk (blkR a))[blkK b]'hkb_lt') :=
          hGetIdx2 (congrArg secBlk hr_eq.symm) rfl hkb_lt hkb_lt'
        rwa [← hEqSeg]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDisj_fn⟩ := hSecBlkProps (blkR a) hra
      exact Set.disjoint_left.mp (hDisj_fn ⟨blkK a, hka_lt⟩ ⟨blkK b, hkb_lt'⟩ hk_gt1) hpa hpb'
  have hStarMain := hStarPoly (qPos u) segs2D (fun seg hseg => (hSegsDet seg hseg).2)
    hSegsChain hSegsAdj
  refine ⟨hSegsNeNil, ?_, ?_, hSegsDet, ?_, ?_⟩
  · ext p
    simp only [dualGammaInt2D, Set.mem_iUnion]
    change (∃ τ ∈ dTris, u ∈ dTriFinset τ ∧ ∃ v ∈ dTriFinset τ \ {u}, _) ↔ _
    constructor
    · rintro ⟨τ, hτ, huτ, v, hv_sd, hp_seg⟩
      obtain ⟨r, hr_lt, _, hSet_r⟩ := hExhaust τ hτ huτ
      obtain ⟨hr_zr, τ_r, hτ_r, hSet_tr, huw1, huw2, hw12, _, _, _, _, _, hSegCov_r, _⟩ :=
        hSecBlkProps r hr_lt
      have hcent_eq : dTriCentroid2D qPos τ = dTriCentroid2D qPos τ_r := by
        rw [(hTriBySet τ hτ u _ _ huw1 huw2 hw12 hSet_r).1,
            (hTriBySet τ_r hτ_r u _ _ huw1 huw2 hw12 hSet_tr).1]
      have hv_or : v = zs[r]'hr_zr.1 ∨ v = zs[(r + 1) % zs.length]'hr_zr.2 := by
        have hv_in : v ∈ dTriFinset τ := (Finset.mem_sdiff.mp hv_sd).1
        have hv_ne : v ≠ u := fun h => (Finset.mem_sdiff.mp hv_sd).2 (Finset.mem_singleton.mpr h)
        rw [hSet_r] at hv_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with rfl | h1 | h2
        · exact absurd rfl hv_ne
        · exact Or.inl h1
        · exact Or.inr h2
      have hp_in_r : p ∈ ⋃ seg ∈ secBlk r, segment ℝ seg.1 seg.2 := by
        rw [← hSegCov_r]
        rcases hv_or with rfl | rfl
        · exact Or.inl (hcent_eq ▸ hp_seg)
        · exact Or.inr (hcent_eq ▸ hp_seg)
      obtain ⟨seg, hseg_r, hp_s⟩ := Set.mem_iUnion₂.mp hp_in_r
      exact ⟨seg, List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr_lt, hseg_r⟩, hp_s⟩
    · rintro ⟨seg, hseg_mem, hp_s⟩
      dsimp only [segs2D] at hseg_mem
      rcases List.mem_flatMap.mp hseg_mem with ⟨r, hr_mem, hseg_r⟩
      obtain ⟨_, τ_r, hτ_r, hSet_r, huw1, huw2, _, _, _, _, _, _, hSegCov_r, _⟩ :=
        hSecBlkProps r (List.mem_range.mp hr_mem)
      have hp_u : p ∈ ⋃ s ∈ secBlk r, segment ℝ s.1 s.2 :=
        Set.mem_iUnion₂.mpr ⟨seg, hseg_r, hp_s⟩
      rw [← hSegCov_r] at hp_u
      have huτ_r : u ∈ dTriFinset τ_r := by rw [hSet_r]; simp
      rcases hp_u with hp1 | hp2
      · exact ⟨τ_r, hτ_r, huτ_r, _, by rw [hSet_r]; simp [huw1.symm], hp1⟩
      · exact ⟨τ_r, hτ_r, huτ_r, _, by rw [hSet_r]; simp [huw2.symm], hp2⟩
  · ext p
    simp only [dualStar2D, Set.mem_iUnion]
    change (∃ τ ∈ dTris, u ∈ dTriFinset τ ∧ ∃ v ∈ dTriFinset τ \ {u}, _) ↔ _
    constructor
    · rintro ⟨τ, hτ, huτ, v, hv_sd, hp_tri⟩
      obtain ⟨r, hr_lt, _, hSet_r⟩ := hExhaust τ hτ huτ
      obtain ⟨hr_zr, τ_r, hτ_r, hSet_tr, huw1, huw2, hw12, _, _, _, _, _, _, hTriCov_r, _⟩ :=
        hSecBlkProps r hr_lt
      have hcent_eq : dTriCentroid2D qPos τ = dTriCentroid2D qPos τ_r := by
        rw [(hTriBySet τ hτ u _ _ huw1 huw2 hw12 hSet_r).1,
            (hTriBySet τ_r hτ_r u _ _ huw1 huw2 hw12 hSet_tr).1]
      have hv_or : v = zs[r]'hr_zr.1 ∨ v = zs[(r + 1) % zs.length]'hr_zr.2 := by
        have hv_in : v ∈ dTriFinset τ := (Finset.mem_sdiff.mp hv_sd).1
        have hv_ne : v ≠ u := fun h => (Finset.mem_sdiff.mp hv_sd).2 (Finset.mem_singleton.mpr h)
        rw [hSet_r] at hv_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with rfl | h1 | h2
        · exact absurd rfl hv_ne
        · exact Or.inl h1
        · exact Or.inr h2
      have hp_in_r : p ∈ ⋃ seg ∈ secBlk r, triHull2D (qPos u, seg.1, seg.2) := by
        rw [← hTriCov_r]
        rcases hv_or with rfl | rfl
        · exact Or.inl (hcent_eq ▸ hp_tri)
        · exact Or.inr (hcent_eq ▸ hp_tri)
      obtain ⟨seg, hseg_r, hp_s⟩ := Set.mem_iUnion₂.mp hp_in_r
      exact ⟨seg, List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr_lt, hseg_r⟩, hp_s⟩
    · rintro ⟨seg, hseg_mem, hp_s⟩
      dsimp only [segs2D] at hseg_mem
      rcases List.mem_flatMap.mp hseg_mem with ⟨r, hr_mem, hseg_r⟩
      obtain ⟨_, τ_r, hτ_r, hSet_r, huw1, huw2, _, _, _, _, _, _, _, hTriCov_r, _⟩ :=
        hSecBlkProps r (List.mem_range.mp hr_mem)
      have hp_u : p ∈ ⋃ s ∈ secBlk r, triHull2D (qPos u, s.1, s.2) :=
        Set.mem_iUnion₂.mpr ⟨seg, hseg_r, hp_s⟩
      rw [← hTriCov_r] at hp_u
      have huτ_r : u ∈ dTriFinset τ_r := by rw [hSet_r]; simp
      rcases hp_u with hp1 | hp2
      · exact ⟨τ_r, hτ_r, huτ_r, _, by rw [hSet_r]; simp [huw1.symm], hp1⟩
      · exact ⟨τ_r, hτ_r, huτ_r, _, by rw [hSet_r]; simp [huw2.symm], hp2⟩
  · intro hMaxLt
    have h3_sec : 3 ≤ num_sec := hNumSecBounds.2.2.2 hMaxLt
    have hLen6 : 6 ≤ segs2D.length := by dsimp only [segs2D] at *; omega
    refine ⟨by omega, hStarMain.1 (by omega) ?_ (fun a b hab hnw => hSegsNonAdj a b hab (fun _ => hnw))⟩
    intro hne
    let i0 : Fin segs2D.length := ⟨0, hne⟩
    let iL : Fin segs2D.length := ⟨segs2D.length - 1, Nat.sub_lt hne Nat.zero_lt_one⟩
    obtain ⟨hr0, hk0_lt, hget0⟩ := hBlkGet i0
    obtain ⟨hrL, hkL_lt, hgetL⟩ := hBlkGet iL
    obtain ⟨hr0_0, hk0_0⟩ := (hBlkZero i0).mp rfl
    obtain ⟨hrL_end, hkL_end⟩ := (hBlkLast iL).mp (by dsimp only [iL, segs2D] at *; omega)
    have hr0_lt_L : blkR i0 < blkR iL := by omega
    refine ⟨?_, ?_⟩
    · have hpos0 : 0 < (secBlk 0).length := by rw [← hr0_0]; omega
      have hposL : 0 < (secBlk (blkR iL)).length := by omega
      obtain ⟨_, _, _, _, _, _, _, _, _, hFirst0_fn, _⟩ := hSecBlkProps 0 (by omega)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hLastL_fn, _⟩ := hSecBlkProps (blkR iL) hrL
      have hFirst0 := hFirst0_fn hpos0
      have hLastL := hLastL_fn hposL
      change (segs2D[iL.val]'iL.isLt).2 = (segs2D[i0.val]'i0.isLt).1
      rw [hgetL, hget0]
      have hEq0 : ((secBlk (blkR i0))[blkK i0]'hk0_lt).1 = ((secBlk 0)[0]'hpos0).1 :=
        congrArg Prod.fst (hGetIdx2 (congrArg secBlk hr0_0) hk0_0 hk0_lt hpos0)
      have hEqL : ((secBlk (blkR iL))[blkK iL]'hkL_lt).2 =
          ((secBlk (blkR iL))[(secBlk (blkR iL)).length - 1]'(Nat.sub_lt hposL Nat.zero_lt_one)).2 :=
        congrArg Prod.snd (hGetIdx (secBlk (blkR iL)) (by omega) hkL_lt
          (Nat.sub_lt hposL Nat.zero_lt_one))
      have hnum_z : num_sec = zs.length := hNumSecEq.1 hMaxLt
      have hmodL : (blkR iL + 1) % zs.length = 0 := by
        rw [hrL_end, hnum_z, Nat.mod_self]
      rw [hEq0, hEqL, hFirst0, hLastL, hGetIdx zs hmodL _ (by omega)]
    · intro p ⟨hpL, hp0⟩
      rcases hCrossBlock i0 iL p hr0_lt_L ⟨hp0, hpL⟩ with ⟨hsucc, _⟩ | ⟨_, _, _, hp_eq⟩
      · exfalso; dsimp [i0, iL] at hsucc; omega
      · exact Set.mem_singleton_iff.mpr hp_eq
  · intro hMaxEq hne
    have hnum_eq : num_sec = zs.length - 1 := hNumSecEq.2 hMaxEq
    have hL2 : 2 ≤ zs.length := hNumSecBounds.2.1
    let i0 : Fin segs2D.length := ⟨0, hne⟩
    let iL : Fin segs2D.length := ⟨segs2D.length - 1, Nat.sub_lt hne Nat.zero_lt_one⟩
    obtain ⟨hr0, hk0_lt, hget0⟩ := hBlkGet i0
    obtain ⟨hrL, hkL_lt, hgetL⟩ := hBlkGet iL
    obtain ⟨hr0_0, hk0_0⟩ := (hBlkZero i0).mp rfl
    obtain ⟨hrL_end, hkL_end⟩ := (hBlkLast iL).mp (by dsimp only [iL, segs2D] at *; omega)
    obtain ⟨_, τ_first, hτ_first, hSet_first, huw1_0, _, _, _, _, hFirst0, _⟩ :=
      hSecBlkProps 0 (by omega)
    obtain ⟨hr_zL, τ_last, hτ_last, hSet_last, _, huw2_L, _, _, _, _, hLastL, _⟩ :=
      hSecBlkProps (blkR iL) hrL
    have hpos0 : 0 < (secBlk 0).length := by rw [← hr0_0]; omega
    have hposL : 0 < (secBlk (blkR iL)).length := by omega
    have hp_first_eq : (segs2D[0]'hne).1 =
        (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[0]'(by omega)) := by
      change (segs2D[i0.val]'i0.isLt).1 = _
      rw [hget0]
      have hEq : ((secBlk (blkR i0))[blkK i0]'hk0_lt).1 = ((secBlk 0)[0]'hpos0).1 :=
        congrArg Prod.fst (hGetIdx2 (congrArg secBlk hr0_0) hk0_0 hk0_lt hpos0)
      exact hEq.trans (hFirst0 hpos0)
    have hmod_last : (blkR iL + 1) % zs.length = zs.length - 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hp_last_eq : (segs2D[segs2D.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 =
        (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos (zs[zs.length - 1]'(by omega)) := by
      change (segs2D[iL.val]'iL.isLt).2 = _
      rw [hgetL, hGetIdx (secBlk (blkR iL)) (by omega) hkL_lt
        (Nat.sub_lt hposL Nat.zero_lt_one), hLastL hposL,
        hGetIdx zs hmod_last _ (by omega)]
    have huτ_first : u ∈ dTriFinset τ_first := by rw [hSet_first]; simp
    have huτ_last : u ∈ dTriFinset τ_last := by rw [hSet_last]; simp
    have hw0_sd : zs[0]'(by omega) ∈ dTriFinset τ_first \ {u} := by
      rw [hSet_first]; simp [huw1_0.symm]
    have hwL_sd : zs[zs.length - 1]'(by omega) ∈ dTriFinset τ_last \ {u} := by
      rw [hSet_last]
      have hEqW : zs[(blkR iL + 1) % zs.length]'hr_zL.2 = zs[zs.length - 1]'(by omega) :=
        hGetIdx zs hmod_last _ _
      rw [hEqW] at huw2_L ⊢
      simp [huw2_L.symm]
    clear hSet_first hSet_last huw1_0 huw2_L hFirst0 hLastL
    refine hStarMain.2 hne
      (fun a b hab => hSegsNonAdj a b hab (fun hlt => absurd hMaxEq (ne_of_lt hlt)))
      ?_ ?_ ?_
    · rw [hp_first_eq, hp_last_eq, segment_symm ℝ (_ + _) (qPos u)]
      have hw0_ne_wL : zs[0]'(by omega) ≠ zs[zs.length - 1]'(by omega) :=
        fun h => (by omega : (0 : ℕ) ≠ zs.length - 1) ((hzs_nd.getElem_inj_iff).mp h)
      exact (hRadSpokes τ_first hτ_first huτ_first _ hw0_sd
        τ_last hτ_last huτ_last _ hwL_sd).1 hw0_ne_wL
    · intro a
      have hHit0 : ∀ p ∈ segment ℝ (qPos u) (segs2D[0]'hne).1 ∩
          segment ℝ (segs2D[a.val]'a.isLt).1 (segs2D[a.val]'a.isLt).2,
          a.val = 0 ∧ p = (segs2D[0]'hne).1 := by
        rintro p ⟨hp_sp, hp_seg⟩
        obtain ⟨hra, hka_lt, hgeta⟩ := hBlkGet a
        obtain ⟨hr_za, τ_a, hτ_a, hSet_a, huw1_a, huw2_a, _, _, _, _, _, _, _, _, _, hSub_a, _⟩ :=
          hSecBlkProps (blkR a) hra
        have huτ_a : u ∈ dTriFinset τ_a := by rw [hSet_a]; simp
        rw [hp_first_eq] at hp_sp
        rw [hgeta] at hp_seg
        let N1_a := nSub (zs[blkR a]'hr_za.1)
          {u, zs[blkR a]'hr_za.1, zs[(blkR a + 1) % zs.length]'hr_za.2}
        by_cases hlt_k : blkK a < N1_a
        · obtain ⟨hsub, hlock⟩ := (hSub_a ⟨blkK a, hka_lt⟩).1 hlt_k
          have hw_sd : zs[blkR a]'hr_za.1 ∈ dTriFinset τ_a \ {u} := by
            rw [hSet_a]; simp [huw1_a.symm]
          obtain ⟨hw_eq, hp_eq⟩ := (hRadSpokes τ_first hτ_first huτ_first _ hw0_sd
            τ_a hτ_a huτ_a _ hw_sd).2 p ⟨hp_sp, hsub hp_seg⟩
          have hr_0 : blkR a = 0 := ((hzs_nd.getElem_inj_iff).mp hw_eq).symm
          have hk_0 : blkK a = 0 := hlock (by rw [← hw_eq, ← hp_eq]; exact hp_seg)
          exact ⟨(hBlkZero a).mpr ⟨hr_0, hk_0⟩, hp_first_eq ▸ hp_eq⟩
        · exfalso
          obtain ⟨hsub, _⟩ := (hSub_a ⟨blkK a, hka_lt⟩).2 (Nat.le_of_not_lt hlt_k)
          have hw_sd : zs[(blkR a + 1) % zs.length]'hr_za.2 ∈ dTriFinset τ_a \ {u} := by
            rw [hSet_a]; simp [huw2_a.symm]
          obtain ⟨hw_eq, _⟩ := (hRadSpokes τ_first hτ_first huτ_first _ hw0_sd
            τ_a hτ_a huτ_a _ hw_sd).2 p ⟨hp_sp, hsub hp_seg⟩
          have hidx_eq : 0 = (blkR a + 1) % zs.length := (hzs_nd.getElem_inj_iff).mp hw_eq
          clear hSet_a huw1_a huw2_a hSub_a hw_sd hw_eq hlt_k N1_a
          rw [Nat.mod_eq_of_lt (by omega)] at hidx_eq
          omega
      refine ⟨fun _ p hp => Set.mem_singleton_iff.mpr (hHit0 p hp).2, ?_⟩
      intro ha_pos
      rw [Set.disjoint_left]
      intro p hp_sp hp_seg
      have ha0 := (hHit0 p ⟨hp_sp, hp_seg⟩).1
      omega
    · intro a
      have hHitL : ∀ p ∈ segment ℝ (segs2D[a.val]'a.isLt).1 (segs2D[a.val]'a.isLt).2 ∩
          segment ℝ (segs2D[segs2D.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 (qPos u),
          a.val + 1 = segs2D.length ∧
          p = (segs2D[segs2D.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 := by
        rintro p ⟨hp_seg, hp_sp⟩
        obtain ⟨hra, hka_lt, hgeta⟩ := hBlkGet a
        obtain ⟨hr_za, τ_a, hτ_a, hSet_a, huw1_a, huw2_a, _, _, _, _, _, _, _, _, _, hSub_a, _⟩ :=
          hSecBlkProps (blkR a) hra
        have huτ_a : u ∈ dTriFinset τ_a := by rw [hSet_a]; simp
        rw [hp_last_eq, segment_symm ℝ _ (qPos u)] at hp_sp
        rw [hgeta] at hp_seg
        let N1_a := nSub (zs[blkR a]'hr_za.1)
          {u, zs[blkR a]'hr_za.1, zs[(blkR a + 1) % zs.length]'hr_za.2}
        by_cases hlt_k : blkK a < N1_a
        · exfalso
          obtain ⟨hsub, _⟩ := (hSub_a ⟨blkK a, hka_lt⟩).1 hlt_k
          have hw_sd : zs[blkR a]'hr_za.1 ∈ dTriFinset τ_a \ {u} := by
            rw [hSet_a]; simp [huw1_a.symm]
          obtain ⟨hw_eq, _⟩ := (hRadSpokes τ_last hτ_last huτ_last _ hwL_sd
            τ_a hτ_a huτ_a _ hw_sd).2 p ⟨hp_sp, hsub hp_seg⟩
          have hidx_eq : zs.length - 1 = blkR a := (hzs_nd.getElem_inj_iff).mp hw_eq
          clear hSet_a huw1_a huw2_a hSub_a hw_sd hw_eq hlt_k N1_a
          omega
        · obtain ⟨hsub, hlock⟩ := (hSub_a ⟨blkK a, hka_lt⟩).2 (Nat.le_of_not_lt hlt_k)
          have hw_sd : zs[(blkR a + 1) % zs.length]'hr_za.2 ∈ dTriFinset τ_a \ {u} := by
            rw [hSet_a]; simp [huw2_a.symm]
          obtain ⟨hw_eq, hp_eq⟩ := (hRadSpokes τ_last hτ_last huτ_last _ hwL_sd
            τ_a hτ_a huτ_a _ hw_sd).2 p ⟨hp_sp, hsub hp_seg⟩
          have hidx_eq : zs.length - 1 = (blkR a + 1) % zs.length :=
            (hzs_nd.getElem_inj_iff).mp hw_eq
          have hk_end : blkK a + 1 = (secBlk (blkR a)).length :=
            hlock (by rw [← hw_eq, ← hp_eq]; exact hp_seg)
          clear hSet_a huw1_a huw2_a hSub_a hw_sd hw_eq hlt_k hlock N1_a
          rw [Nat.mod_eq_of_lt (by omega)] at hidx_eq
          have hr_end : blkR a + 1 = num_sec := by omega
          exact ⟨(hBlkLast a).mpr ⟨hr_end, hk_end⟩, hp_last_eq ▸ hp_eq⟩
      refine ⟨fun _ p hp => Set.mem_singleton_iff.mpr (hHitL p hp).2, ?_⟩
      intro ha_lt
      rw [Set.disjoint_left]
      intro p hp_seg hp_sp
      have ha_end := (hHitL p ⟨hp_seg, hp_sp⟩).1
      omega


theorem barycentric_flag_level_set_uniqueness_and_support : ∀ (n : ℕ) (u v : Fin n) (s₂ s₃ : Finset (Fin n)) (α₁ α₂ α₃ : ℝ),
      u ≠ v →
      s₂.card = 3 →
      s₃.card = 4 →
      ({u, v} : Finset (Fin n)) ⊂ s₂ →
      s₂ ⊂ s₃ →
      0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ →
      α₁ + α₂ + α₃ = 1 →
      let z : Fin n → ℝ :=
        α₁ • simpBarycenter n {u, v} + α₂ • simpBarycenter n s₂ + α₃ • simpBarycenter n s₃
      z ∈ simplexCarrier n s₃ ∧
      (∀ i : Fin n,
        0 < z i ↔ (i ∈ ({u, v} : Finset (Fin n)) ∨ (0 < α₂ ∧ i ∈ s₂) ∨ (0 < α₃ ∧ i ∈ s₃))) ∧
      (∀ i : Fin n, z i ≤ z u) ∧
      (∀ v₀ : Fin n, v₀ ≠ u →
        ((∀ i : Fin n, z i ≤ z v₀) ↔
          (v₀ = v ∨ (α₁ = 0 ∧ (0 < α₂ → v₀ ∈ s₂) ∧ (0 < α₃ → v₀ ∈ s₃))))) ∧
      (∀ f : Finset (Fin n), f.card = 3 →
        (z ∈ simplexCarrier n f ↔
          (α₃ = 0 ∧ ({u, v} : Finset (Fin n)) ⊆ f ∧ (0 < α₂ → s₂ = f)))) ∧
      (∀ (v' : Fin n) (s'₂ s'₃ : Finset (Fin n)) (β₁ β₂ β₃ : ℝ),
        u ≠ v' →
        s'₂.card = 3 →
        s'₃.card = 4 →
        ({u, v'} : Finset (Fin n)) ⊂ s'₂ →
        s'₂ ⊂ s'₃ →
        0 ≤ β₁ → 0 ≤ β₂ → 0 ≤ β₃ →
        β₁ + β₂ + β₃ = 1 →
        α₁ • simpBarycenter n {u, v} + α₂ • simpBarycenter n s₂ + α₃ • simpBarycenter n s₃ =
          β₁ • simpBarycenter n {u, v'} + β₂ • simpBarycenter n s'₂ + β₃ • simpBarycenter n s'₃ →
        α₁ = β₁ ∧ α₂ = β₂ ∧ α₃ = β₃ ∧
        (0 < α₁ → v = v') ∧ (0 < α₂ → s₂ = s'₂) ∧ (0 < α₃ → s₃ = s'₃)) :=
by
  intro n u
  have hSingleFlag :
      ∀ (v : Fin n) (s₂ s₃ : Finset (Fin n)) (α₁ α₂ α₃ : ℝ),
        u ≠ v →
        s₂.card = 3 →
        s₃.card = 4 →
        ({u, v} : Finset (Fin n)) ⊂ s₂ →
        s₂ ⊂ s₃ →
        0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ →
        let z : Fin n → ℝ :=
          α₁ • simpBarycenter n {u, v} + α₂ • simpBarycenter n s₂ + α₃ • simpBarycenter n s₃
        ∃ x₃ x₄ : Fin n,
          x₃ ∈ s₂ ∧ x₃ ∉ ({u, v} : Finset (Fin n)) ∧ insert x₃ {u, v} = s₂ ∧
          x₄ ∈ s₃ ∧ x₄ ∉ s₂ ∧ x₄ ∉ ({u, v} : Finset (Fin n)) ∧ insert x₄ s₂ = s₃ ∧
          (∀ i ∈ ({u, v} : Finset (Fin n)), z i = α₁ / 2 + α₂ / 3 + α₃ / 4) ∧
          z x₃ = α₂ / 3 + α₃ / 4 ∧
          z x₄ = α₃ / 4 ∧
          (∀ i : Fin n, i ∉ s₃ → z i = 0) ∧
          (∀ i : Fin n, i ∈ ({u, v} : Finset (Fin n)) ∨ i = x₃ ∨ i = x₄ ∨ i ∉ s₃) ∧
          (∀ i : Fin n, i ∉ ({u, v} : Finset (Fin n)) → z i ≤ α₂ / 3 + α₃ / 4) ∧
          (∀ i ∈ s₂, α₂ / 3 + α₃ / 4 ≤ z i) ∧
          (∀ i : Fin n, i ∉ s₂ → z i ≤ α₃ / 4) ∧
          (∀ i ∈ s₃, α₃ / 4 ≤ z i) := by
    intro v s₂ s₃ α₁ α₂ α₃ huv hc2 hc3 hss1 hss2 hα1 hα2 hα3
    dsimp only
    let z : Fin n → ℝ :=
      α₁ • simpBarycenter n {u, v} + α₂ • simpBarycenter n s₂ + α₃ • simpBarycenter n s₃
    obtain ⟨x₃, hx₃_s2, hx₃_not1⟩ := Finset.exists_of_ssubset hss1
    have hc1 : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
    have hs₂_eq : insert x₃ {u, v} = s₂ := by
      refine Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hx₃_s2, hss1.1⟩) ?_
      rw [Finset.card_insert_of_notMem hx₃_not1, hc1, hc2]
    obtain ⟨x₄, hx₄_s3, hx₄_not2⟩ := Finset.exists_of_ssubset hss2
    have hx₄_not1 : x₄ ∉ ({u, v} : Finset (Fin n)) := fun h => hx₄_not2 (hss1.1 h)
    have hs₃_eq : insert x₄ s₂ = s₃ := by
      refine Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hx₄_s3, hss2.1⟩) ?_
      rw [Finset.card_insert_of_notMem hx₄_not2, hc2, hc3]
    have hz_eval : ∀ i : Fin n,
        z i = α₁ * (if i ∈ ({u, v} : Finset (Fin n)) then (1 : ℝ) / 2 else 0) +
              α₂ * (if i ∈ s₂ then (1 : ℝ) / 3 else 0) +
              α₃ * (if i ∈ s₃ then (1 : ℝ) / 4 else 0) := by
      intro i
      change α₁ * simpBarycenter n {u, v} i + α₂ * simpBarycenter n s₂ i +
          α₃ * simpBarycenter n s₃ i = _
      dsimp only [simpBarycenter]
      rw [hc1, hc2, hc3]
      norm_num
    have hV1 : ∀ i ∈ ({u, v} : Finset (Fin n)), z i = α₁ / 2 + α₂ / 3 + α₃ / 4 := by
      intro i hi1
      have hi2 : i ∈ s₂ := hss1.1 hi1
      have hi3 : i ∈ s₃ := hss2.1 hi2
      rw [hz_eval i]
      simp only [hi1, hi2, hi3, ↓reduceIte]
      ring
    have hV2 : z x₃ = α₂ / 3 + α₃ / 4 := by
      have hx₃_s3 : x₃ ∈ s₃ := hss2.1 hx₃_s2
      rw [hz_eval x₃]
      simp only [hx₃_not1, hx₃_s2, hx₃_s3, ↓reduceIte]
      ring
    have hV3 : z x₄ = α₃ / 4 := by
      rw [hz_eval x₄]
      simp only [hx₄_not1, hx₄_not2, hx₄_s3, ↓reduceIte]
      ring
    have hV4 : ∀ i : Fin n, i ∉ s₃ → z i = 0 := by
      intro i hi3
      have hi2 : i ∉ s₂ := fun h => hi3 (hss2.1 h)
      have hi1 : i ∉ ({u, v} : Finset (Fin n)) := fun h => hi2 (hss1.1 h)
      rw [hz_eval i]
      simp only [hi1, hi2, hi3, ↓reduceIte]
      ring
    have hStrata : ∀ i : Fin n, i ∈ ({u, v} : Finset (Fin n)) ∨ i = x₃ ∨ i = x₄ ∨ i ∉ s₃ := by
      intro i
      by_cases hi3 : i ∈ s₃
      · rw [← hs₃_eq, Finset.mem_insert, ← hs₂_eq, Finset.mem_insert] at hi3
        rcases hi3 with rfl | rfl | hi1
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hi1
      · exact Or.inr (Or.inr (Or.inr hi3))
    have hB1 : ∀ i : Fin n, i ∉ ({u, v} : Finset (Fin n)) → z i ≤ α₂ / 3 + α₃ / 4 := by
      intro i hi_not1
      rcases hStrata i with hi1 | rfl | rfl | hi_not3
      · exact absurd hi1 hi_not1
      · linarith [hV2]
      · linarith [hV3, hα2]
      · linarith [hV4 i hi_not3, hα2, hα3]
    have hB2a : ∀ i ∈ s₂, α₂ / 3 + α₃ / 4 ≤ z i := by
      intro i hi2
      rw [← hs₂_eq, Finset.mem_insert] at hi2
      rcases hi2 with rfl | hi1
      · linarith [hV2]
      · linarith [hV1 i hi1, hα1]
    have hB2b : ∀ i : Fin n, i ∉ s₂ → z i ≤ α₃ / 4 := by
      intro i hi_not2
      rcases hStrata i with hi1 | rfl | rfl | hi_not3
      · exact absurd (hss1.1 hi1) hi_not2
      · exact absurd hx₃_s2 hi_not2
      · linarith [hV3]
      · linarith [hV4 i hi_not3, hα3]
    have hB3 : ∀ i ∈ s₃, α₃ / 4 ≤ z i := by
      intro i hi3
      rcases hStrata i with hi1 | rfl | rfl | hi_not3
      · linarith [hV1 i hi1, hα1, hα2]
      · linarith [hV2, hα2]
      · linarith [hV3]
      · exact absurd hi3 hi_not3
    exact ⟨x₃, x₄, hx₃_s2, hx₃_not1, hs₂_eq, hx₄_s3, hx₄_not2, hx₄_not1, hs₃_eq,
      hV1, hV2, hV3, hV4, hStrata, hB1, hB2a, hB2b, hB3⟩
  intro v s₂ s₃ α₁ α₂ α₃ huv hc2 hc3 hss1 hss2 hα1 hα2 hα3 hsum z
  obtain ⟨x₃, x₄, hx₃_s2, hx₃_not1, hs₂_eq, hx₄_s3, hx₄_not2, hx₄_not1, hs₃_eq,
    hV1, hV2, hV3, hV4, hStrata, hB1, hB2a, hB2b, hB3⟩ :=
    hSingleFlag v s₂ s₃ α₁ α₂ α₃ huv hc2 hc3 hss1 hss2 hα1 hα2 hα3
  change ∀ i ∈ ({u, v} : Finset (Fin n)), z i = α₁ / 2 + α₂ / 3 + α₃ / 4 at hV1
  change z x₃ = α₂ / 3 + α₃ / 4 at hV2
  change z x₄ = α₃ / 4 at hV3
  change ∀ i : Fin n, i ∉ s₃ → z i = 0 at hV4
  change ∀ i : Fin n, i ∉ ({u, v} : Finset (Fin n)) → z i ≤ α₂ / 3 + α₃ / 4 at hB1
  change ∀ i ∈ s₂, α₂ / 3 + α₃ / 4 ≤ z i at hB2a
  change ∀ i : Fin n, i ∉ s₂ → z i ≤ α₃ / 4 at hB2b
  change ∀ i ∈ s₃, α₃ / 4 ≤ z i at hB3
  have hu_mem1 : u ∈ ({u, v} : Finset (Fin n)) := Finset.mem_insert_self u {v}
  have hv_mem1 : v ∈ ({u, v} : Finset (Fin n)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have hzu : z u = α₁ / 2 + α₂ / 3 + α₃ / 4 := hV1 u hu_mem1
  have hzv : z v = α₁ / 2 + α₂ / 3 + α₃ / 4 := hV1 v hv_mem1
  have hzu_ge : (1 : ℝ) / 4 ≤ z u := by linarith [hzu, hsum, hα1, hα2, hα3]
  have hConj1 : z ∈ simplexCarrier n s₃ := by
    refine ⟨?_, ?_, hV4⟩
    · intro i
      by_cases hi3 : i ∈ s₃
      · linarith [hB3 i hi3, hα3]
      · linarith [hV4 i hi3]
    · rw [← Finset.sum_subset (Finset.subset_univ s₃) (fun i _ hi => hV4 i hi)]
      have hsum_s3 : ∑ i ∈ s₃, z i = ∑ i ∈ insert x₄ s₂, z i := by rw [hs₃_eq]
      have hsum_s2 : ∑ i ∈ s₂, z i = ∑ i ∈ insert x₃ {u, v}, z i := by rw [hs₂_eq]
      rw [hsum_s3, Finset.sum_insert hx₄_not2, hsum_s2, Finset.sum_insert hx₃_not1,
        Finset.sum_pair huv, hV3, hV2, hzu, hzv]
      linarith [hsum]
  have hConj2 : ∀ i : Fin n,
      0 < z i ↔ (i ∈ ({u, v} : Finset (Fin n)) ∨ (0 < α₂ ∧ i ∈ s₂) ∨ (0 < α₃ ∧ i ∈ s₃)) := by
    intro i
    rcases hStrata i with hi1 | hi_x3 | hi_x4 | hi_not3
    · have hzi : z i = z u := (hV1 i hi1).trans hzu.symm
      exact ⟨fun _ => Or.inl hi1, fun _ => by linarith [hzi, hzu_ge]⟩
    · rw [hi_x3]
      have hx₃_s3 : x₃ ∈ s₃ := hss2.1 hx₃_s2
      constructor
      · intro hpos
        rcases eq_or_lt_of_le hα2 with hα2_0 | hα2_pos
        · exact Or.inr (Or.inr ⟨by linarith [hV2, hpos, hα2_0], hx₃_s3⟩)
        · exact Or.inr (Or.inl ⟨hα2_pos, hx₃_s2⟩)
      · rintro (hi1 | ⟨hα2_pos, _⟩ | ⟨hα3_pos, _⟩)
        · exact absurd hi1 hx₃_not1
        · linarith [hV2, hα2_pos, hα3]
        · linarith [hV2, hα2, hα3_pos]
    · rw [hi_x4]
      constructor
      · intro hpos
        exact Or.inr (Or.inr ⟨by linarith [hV3, hpos], hx₄_s3⟩)
      · rintro (hi1 | ⟨_, hi2⟩ | ⟨hα3_pos, _⟩)
        · exact absurd hi1 hx₄_not1
        · exact absurd hi2 hx₄_not2
        · linarith [hV3, hα3_pos]
    · have hi_not2 : i ∉ s₂ := fun h => hi_not3 (hss2.1 h)
      have hi_not1 : i ∉ ({u, v} : Finset (Fin n)) := fun h => hi_not2 (hss1.1 h)
      constructor
      · intro hpos
        linarith [hV4 i hi_not3, hpos]
      · rintro (hi1 | ⟨_, hi2⟩ | ⟨_, hi3⟩)
        · exact absurd hi1 hi_not1
        · exact absurd hi2 hi_not2
        · exact absurd hi3 hi_not3
  have hConj3 : ∀ i : Fin n, z i ≤ z u := by
    intro i
    by_cases hi1 : i ∈ ({u, v} : Finset (Fin n))
    · linarith [hV1 i hi1, hzu]
    · linarith [hB1 i hi1, hzu, hα1]
  have hConj4 : ∀ v₀ : Fin n, v₀ ≠ u →
      ((∀ i : Fin n, z i ≤ z v₀) ↔
        (v₀ = v ∨ (α₁ = 0 ∧ (0 < α₂ → v₀ ∈ s₂) ∧ (0 < α₃ → v₀ ∈ s₃)))) := by
    intro v₀ hv₀_ne_u
    have hMaxIff : (∀ i : Fin n, z i ≤ z v₀) ↔ z u ≤ z v₀ :=
      ⟨fun h => h u, fun h i => le_trans (hConj3 i) h⟩
    rw [hMaxIff]
    rcases hStrata v₀ with hv₀_1 | hv₀_x3 | hv₀_x4 | hv₀_not3
    · rw [Finset.mem_insert, Finset.mem_singleton] at hv₀_1
      have hv₀_eq : v₀ = v := hv₀_1.resolve_left hv₀_ne_u
      subst hv₀_eq
      exact ⟨fun _ => Or.inl rfl, fun _ => by linarith [hzu, hzv]⟩
    · rw [hv₀_x3]
      have hx₃_s3 : x₃ ∈ s₃ := hss2.1 hx₃_s2
      constructor
      · intro hle
        exact Or.inr ⟨by linarith [hzu, hV2, hle, hα1], fun _ => hx₃_s2, fun _ => hx₃_s3⟩
      · rintro (heq_v | ⟨hα1_0, _, _⟩)
        · rw [heq_v] at hx₃_not1
          exact absurd hv_mem1 hx₃_not1
        · linarith [hzu, hV2, hα1_0]
    · rw [hv₀_x4]
      constructor
      · intro hle
        have hα1_0 : α₁ = 0 := by linarith [hzu, hV3, hle, hα1, hα2]
        have hα2_0 : α₂ = 0 := by linarith [hzu, hV3, hle, hα1, hα2]
        exact Or.inr ⟨hα1_0, fun hpos => by exfalso; linarith [hα2_0, hpos], fun _ => hx₄_s3⟩
      · rintro (heq_v | ⟨hα1_0, h2, _⟩)
        · rw [heq_v] at hx₄_not1
          exact absurd hv_mem1 hx₄_not1
        · have hα2_0 : α₂ = 0 := by
            rcases eq_or_lt_of_le hα2 with h0 | hpos
            · exact h0.symm
            · exact absurd (h2 hpos) hx₄_not2
          linarith [hzu, hV3, hα1_0, hα2_0]
    · have hv₀_not2 : v₀ ∉ s₂ := fun h => hv₀_not3 (hss2.1 h)
      have hv₀_not1 : v₀ ∉ ({u, v} : Finset (Fin n)) := fun h => hv₀_not2 (hss1.1 h)
      constructor
      · intro hle
        exfalso
        linarith [hV4 v₀ hv₀_not3, hzu_ge, hle]
      · rintro (rfl | ⟨hα1_0, h2, h3⟩)
        · exact absurd hv_mem1 hv₀_not1
        · exfalso
          have hα2_0 : α₂ = 0 := by
            rcases eq_or_lt_of_le hα2 with h0 | hpos
            · exact h0.symm
            · exact absurd (h2 hpos) hv₀_not2
          have hα3_0 : α₃ = 0 := by
            rcases eq_or_lt_of_le hα3 with h0 | hpos
            · exact h0.symm
            · exact absurd (h3 hpos) hv₀_not3
          linarith [hsum, hα1_0, hα2_0, hα3_0]
  have hConj5 : ∀ f : Finset (Fin n), f.card = 3 →
      (z ∈ simplexCarrier n f ↔
        (α₃ = 0 ∧ ({u, v} : Finset (Fin n)) ⊆ f ∧ (0 < α₂ → s₂ = f))) := by
    intro f hf_card
    constructor
    · intro hz_f
      have hpos_mem : ∀ i : Fin n, 0 < z i → i ∈ f := by
        intro i hpos
        by_contra hi_not
        linarith [hz_f.2.2 i hi_not, hpos]
      have hα3_0 : α₃ = 0 := by
        rcases eq_or_lt_of_le hα3 with h0 | hpos
        · exact h0.symm
        · exfalso
          have hs3_sub : s₃ ⊆ f := fun i hi =>
            hpos_mem i ((hConj2 i).mpr (Or.inr (Or.inr ⟨hpos, hi⟩)))
          have hcard_le : s₃.card ≤ f.card := Finset.card_le_card hs3_sub
          omega
      have huv_sub : ({u, v} : Finset (Fin n)) ⊆ f := fun i hi =>
        hpos_mem i ((hConj2 i).mpr (Or.inl hi))
      have hs2_eq_f : 0 < α₂ → s₂ = f := by
        intro hα2_pos
        have hs2_sub : s₂ ⊆ f := fun i hi =>
          hpos_mem i ((hConj2 i).mpr (Or.inr (Or.inl ⟨hα2_pos, hi⟩)))
        refine Finset.eq_of_subset_of_card_le hs2_sub ?_
        omega
      exact ⟨hα3_0, huv_sub, hs2_eq_f⟩
    · rintro ⟨hα3_0, huv_sub, hs2_eq_f⟩
      refine ⟨hConj1.1, hConj1.2.1, ?_⟩
      intro i hi_not_f
      rcases eq_or_lt_of_le (hConj1.1 i) with h0 | hpos
      · exact h0.symm
      · exfalso
        rcases (hConj2 i).mp hpos with hi1 | ⟨hα2_pos, hi2⟩ | ⟨hα3_pos, _⟩
        · exact hi_not_f (huv_sub hi1)
        · rw [hs2_eq_f hα2_pos] at hi2
          exact hi_not_f hi2
        · linarith [hα3_0, hα3_pos]
  refine ⟨hConj1, hConj2, hConj3, hConj4, hConj5, ?_⟩
  intro v' s'₂ s'₃ β₁ β₂ β₃ huv' hc'2 hc'3 hss'1 hss'2 hβ1 hβ2 hβ3 hsum' hEq
  let z' : Fin n → ℝ :=
    β₁ • simpBarycenter n {u, v'} + β₂ • simpBarycenter n s'₂ + β₃ • simpBarycenter n s'₃
  have hEq_i : ∀ i : Fin n, z i = z' i := congrFun hEq
  obtain ⟨x'₃, x'₄, _, _, _, hx'₄_s3', _, _, _,
    hV'1, _, hV'3, hV'4, _, _, _, hB'2b, hB'3⟩ :=
    hSingleFlag v' s'₂ s'₃ β₁ β₂ β₃ huv' hc'2 hc'3 hss'1 hss'2 hβ1 hβ2 hβ3
  have hSub3_fwd : 0 < α₃ → s₃ = s'₃ := by
    intro hα3_pos
    have hsub : s₃ ⊆ s'₃ := by
      intro i hi
      by_contra hi_not
      linarith [hB3 i hi, hEq_i i, hV'4 i hi_not, hα3_pos]
    refine Finset.eq_of_subset_of_card_le hsub ?_
    omega
  have hSub3_bwd : 0 < β₃ → s'₃ = s₃ := by
    intro hβ3_pos
    have hsub : s'₃ ⊆ s₃ := by
      intro i hi
      by_contra hi_not
      linarith [hB'3 i hi, hEq_i i, hV4 i hi_not, hβ3_pos]
    refine Finset.eq_of_subset_of_card_le hsub ?_
    omega
  have hle3 : α₃ ≤ β₃ := by
    rcases eq_or_lt_of_le hα3 with h0 | hpos
    · linarith [h0, hβ3]
    · have hx'4_in_s3 : x'₄ ∈ s₃ := (hSub3_fwd hpos).symm ▸ hx'₄_s3'
      linarith [hB3 x'₄ hx'4_in_s3, hEq_i x'₄, hV'3]
  have hge3 : β₃ ≤ α₃ := by
    rcases eq_or_lt_of_le hβ3 with h0 | hpos
    · linarith [h0, hα3]
    · have hx4_in_s'3 : x₄ ∈ s'₃ := (hSub3_bwd hpos).symm ▸ hx₄_s3
      linarith [hB'3 x₄ hx4_in_s'3, hEq_i x₄, hV3]
  have hEq3 : α₃ = β₃ := le_antisymm hle3 hge3
  have hz'u : z' u = β₁ / 2 + β₂ / 3 + β₃ / 4 :=
    hV'1 u (Finset.mem_insert_self u {v'})
  have hzu_eq : α₁ / 2 + α₂ / 3 + α₃ / 4 = β₁ / 2 + β₂ / 3 + β₃ / 4 := by
    linarith [hzu, hz'u, hEq_i u]
  have hEq1 : α₁ = β₁ := by linarith [hsum, hsum', hEq3, hzu_eq]
  have hEq2 : α₂ = β₂ := by linarith [hsum, hsum', hEq3, hzu_eq]
  have hSub1 : 0 < α₁ → v = v' := by
    intro hα1_pos
    have hv'_mem1' : v' ∈ ({u, v'} : Finset (Fin n)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self v')
    have hzv' : z v' = α₁ / 2 + α₂ / 3 + α₃ / 4 := by
      linarith [hEq_i v', hV'1 v' hv'_mem1', hEq1, hEq2, hEq3]
    have hv'_mem1 : v' ∈ ({u, v} : Finset (Fin n)) := by
      by_contra hv'_not1
      linarith [hB1 v' hv'_not1, hzv', hα1_pos]
    rw [Finset.mem_insert, Finset.mem_singleton] at hv'_mem1
    exact (hv'_mem1.resolve_left huv'.symm).symm
  have hSub2 : 0 < α₂ → s₂ = s'₂ := by
    intro hα2_pos
    have hsub : s₂ ⊆ s'₂ := by
      intro i hi
      by_contra hi_not
      linarith [hB2a i hi, hEq_i i, hB'2b i hi_not, hEq3, hα2_pos]
    refine Finset.eq_of_subset_of_card_le hsub ?_
    omega
  exact ⟨hEq1, hEq2, hEq3, hSub1, hSub2, hSub3_fwd⟩

