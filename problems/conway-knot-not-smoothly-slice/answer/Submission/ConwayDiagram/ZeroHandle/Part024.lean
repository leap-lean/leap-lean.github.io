import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part30
import Submission.ConwayDiagram.SharedPL.Part31
import Submission.ConwayDiagram.ZeroHandle.Part023

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zhrc_flags_edge_mult_and_bdry_cycle_assembly : ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (dStarVerts : Fin K₁.n → List (Fin K₁.n))
      (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ)
      (wallTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
      (Ψ_wall : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ))
      (rimSegs : Fin K₁.n → Bool →
        List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)))
      (u : Fin K₁.n) (b : Bool) (vs : List (Fin K₁.n)),
      IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ZHCoherentTwoSidedLinkData K₁ DVerts qPos dTris sideOfTet dStarVerts puncData →
      ZHValidWallFanFamily K₁ DVerts qPos dTris g₁ sideOfTet dStarVerts
        wallTris Ψ_wall rimSegs →
      u ∈ DVerts →
      (max (|(qPos u).1|) (|(qPos u).2|) = 1 → ∀ hne : 0 < (rimSegs u b).length,
        ZHRC_ValidBdryArcWalk K₁ DVerts sideOfTet
          ((rimSegs u b)[0]'hne).2.2.1
          ((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2.2.2
          u b vs) →
      let items := zhrc_buildResFlags K₁ DVerts sideOfTet u b
      let bdryChain :=
        @ite _ (max (|(qPos u).1|) (|(qPos u).2|) = 1) (Classical.propDecidable _)
          (zhrc_buildBdryChain u vs) []
      let rimPairs := (rimSegs u b).map (fun s => (s.2.2.1, s.2.2.2))
      let fullBdry := rimPairs ++ bdryChain
      let R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ items, zhFlagTriHull r.2.2.2
      3 ≤ fullBdry.length ∧
      ((fullBdry.map (fun e => simpBarycenter K₁.n e.1)).Nodup) ∧
      (∀ k : Fin fullBdry.length,
        (fullBdry[k.val]'k.isLt).1 ≠ (fullBdry[k.val]'k.isLt).2 ∧
        (fullBdry[k.val]'k.isLt).2 =
          (fullBdry[(k.val + 1) % fullBdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))).1) ∧
      (max (|(qPos u).1|) (|(qPos u).2|) < 1 → bdryChain = []) ∧
      (max (|(qPos u).1|) (|(qPos u).2|) = 1 → 2 ≤ bdryChain.length) ∧
      (∀ k : Fin fullBdry.length,
        let e := fullBdry[k.val]'k.isLt
        ∃! idx : Fin items.length,
          zhFlagHasUndirEdge ((items[idx.val]'idx.isLt).2.2.2)
            (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2)) ∧
      (∀ idx : Fin items.length, ∀ x y : Fin K₁.n → ℝ,
        x ≠ y →
        zhFlagHasUndirEdge ((items[idx.val]'idx.isLt).2.2.2) x y →
        (¬ ∃ k : Fin fullBdry.length,
          let e := fullBdry[k.val]'k.isLt
          ({x, y} : Set (Fin K₁.n → ℝ)) = {simpBarycenter K₁.n e.1, simpBarycenter K₁.n e.2}) →
        ∃! idx₂ : Fin items.length,
          idx₂ ≠ idx ∧ zhFlagHasUndirEdge ((items[idx₂.val]'idx₂.isLt).2.2.2) x y) ∧
      (∀ z ∈ R_car,
        z ∈ K₁.bdryCarrier ↔
          ∃ e ∈ bdryChain, z ∈ segment ℝ (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2)) :=
by
  have hs3_lem :
      ∀ (n : ℕ) (DVerts : Finset (Fin n)) (u : Fin n)
        (rimPairs : List (Finset (Fin n) × Finset (Fin n)))
        (vs : List (Fin n)) (P_bdry : Prop),
        (∀ e ∈ rimPairs,
          ((e.1.card = 3 ∧ e.2.card = 4) ∨ (e.1.card = 4 ∧ e.2.card = 3)) ∧
          ∃ v ∈ e.1 ∩ e.2, v ∈ DVerts ∧ v ≠ u) →
        (∀ k : ℕ, ∀ hk : k + 1 < rimPairs.length,
          (rimPairs[k]'(Nat.lt_of_succ_lt hk)).2 = (rimPairs[k + 1]'hk).1) →
        (¬ P_bdry →
          3 ≤ rimPairs.length ∧
          (rimPairs.map Prod.fst).Nodup ∧
          ∀ hne : 0 < rimPairs.length,
            (rimPairs[rimPairs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 =
              (rimPairs[0]'hne).1) →
        (P_bdry →
          rimPairs ≠ [] ∧
          (∀ hne : 0 < rimPairs.length,
            ((rimPairs.map Prod.fst) ++
              [(rimPairs[rimPairs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2]).Nodup) ∧
          3 ≤ vs.length ∧
          vs.Nodup ∧
          (∀ v ∈ vs, v ≠ u) ∧
          (∀ m : ℕ, ∀ hm : m + 1 < vs.length, 0 < m →
            vs[m]'(Nat.lt_of_succ_lt hm) ∉ DVerts) ∧
          (∀ hne : 0 < rimPairs.length, ∀ h1 : 1 < vs.length,
            ({u, vs[0]'(Nat.lt_trans Nat.zero_lt_one h1), vs[1]'h1} : Finset (Fin n)) =
              (rimPairs[rimPairs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 ∧
            ({u, vs[vs.length - 2]'(Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one h1) (Nat.succ_pos 1)),
              vs[vs.length - 1]'(Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one h1) Nat.zero_lt_one)} :
                Finset (Fin n)) = (rimPairs[0]'hne).1)) →
        let bdryChain :=
          @ite _ P_bdry (Classical.propDecidable _) (zhrc_buildBdryChain u vs) []
        let fullBdry := rimPairs ++ bdryChain
        3 ≤ fullBdry.length ∧
        ((fullBdry.map (fun e => simpBarycenter n e.1)).Nodup) ∧
        (∀ k : Fin fullBdry.length,
          (fullBdry[k.val]'k.isLt).1 ≠ (fullBdry[k.val]'k.isLt).2 ∧
          (fullBdry[k.val]'k.isLt).2 =
            (fullBdry[(k.val + 1) % fullBdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))).1) ∧
        (¬ P_bdry → bdryChain = []) ∧
        (P_bdry → 2 ≤ bdryChain.length) := by
    intro n DVerts u rimPairs vs P_bdry hRimProps hRimChain hInt hBdry bdryChain fullBdry
    have hBaryInj : ∀ {s₁ s₂ : Finset (Fin n)}, s₁.Nonempty → s₂.Nonempty →
        simpBarycenter n s₁ = simpBarycenter n s₂ → s₁ = s₂ := by
      intro s₁ s₂ hs₁ hs₂ hEq
      apply Finset.Subset.antisymm
      · intro i hi
        have hpos : (0 : ℝ) < (s₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs₁)
        have h1 : simpBarycenter n s₁ i = 1 / (s₁.card : ℝ) := by simp [simpBarycenter, hi]
        have h1_pos : 0 < simpBarycenter n s₁ i := by rw [h1]; exact div_pos zero_lt_one hpos
        rw [hEq] at h1_pos
        by_contra hni
        have h2 : simpBarycenter n s₂ i = 0 := by simp [simpBarycenter, hni]
        linarith
      · intro i hi
        have hpos : (0 : ℝ) < (s₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs₂)
        have h2 : simpBarycenter n s₂ i = 1 / (s₂.card : ℝ) := by simp [simpBarycenter, hi]
        have h2_pos : 0 < simpBarycenter n s₂ i := by rw [h2]; exact div_pos zero_lt_one hpos
        rw [← hEq] at h2_pos
        by_contra hni
        have h1 : simpBarycenter n s₁ i = 0 := by simp [simpBarycenter, hni]
        linarith
    have hFlatLen : ∀ {α β : Type} (f g : α → β) (L : List α),
        (L.flatMap (fun a => [f a, g a])).length = 2 * L.length := by
      intro α β f g L
      induction L with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, ih]; omega
    have hFlatGet : ∀ {α β : Type} (f g : α → β) (L : List α) (k : ℕ) (hk : k < L.length),
        (L.flatMap (fun a => [f a, g a]))[2 * k]'(by rw [hFlatLen]; omega) = f (L[k]'hk) ∧
        (L.flatMap (fun a => [f a, g a]))[2 * k + 1]'(by rw [hFlatLen]; omega) = g (L[k]'hk) := by
      intro α β f g L
      induction L with
      | nil => intro k hk; simp at hk
      | cons a as ih =>
        intro k hk
        cases k with
        | zero => simp [List.flatMap_cons]
        | succ k' =>
          have hk' : k' < as.length := by simp at hk; omega
          obtain ⟨ih0, ih1⟩ := ih k' hk'
          constructor
          · have hidx : 2 * (k' + 1) = (2 * k') + 1 + 1 := by omega
            simp only [List.flatMap_cons, List.cons_append, List.nil_append]
            rw [show (f a :: g a :: as.flatMap fun a => [f a, g a])[2 * (k' + 1)]'(by rw [List.length_cons, List.length_cons, hFlatLen]; omega) =
                (as.flatMap fun a => [f a, g a])[2 * k']'(by rw [hFlatLen]; omega) from by
              simp only [hidx, List.getElem_cons_succ]]
            exact ih0
          · have hidx : 2 * (k' + 1) + 1 = (2 * k' + 1) + 1 + 1 := by omega
            simp only [List.flatMap_cons, List.cons_append, List.nil_append]
            rw [show (f a :: g a :: as.flatMap fun a => [f a, g a])[2 * (k' + 1) + 1]'(by rw [List.length_cons, List.length_cons, hFlatLen]; omega) =
                (as.flatMap fun a => [f a, g a])[2 * k' + 1]'(by rw [hFlatLen]; omega) from by
              simp only [hidx, List.getElem_cons_succ]]
            exact ih1
    have hBCLen : (zhrc_buildBdryChain u vs).length = 2 * (vs.length - 2) := by
      unfold zhrc_buildBdryChain
      dsimp only
      rw [hFlatLen, List.length_finRange]
    have hBCGet : ∀ (m : ℕ) (hm : m < vs.length - 2),
        (zhrc_buildBdryChain u vs)[2 * m]'(by rw [hBCLen]; omega) =
          ({u, vs[m]'(by omega), vs[m + 1]'(by omega)}, {u, vs[m + 1]'(by omega)}) ∧
        (zhrc_buildBdryChain u vs)[2 * m + 1]'(by rw [hBCLen]; omega) =
          ({u, vs[m + 1]'(by omega)}, {u, vs[m + 1]'(by omega), vs[m + 2]'(by omega)}) := by
      intro m hm
      unfold zhrc_buildBdryChain
      dsimp only
      have hm_fr : m < (List.finRange (vs.length - 2)).length := by
        rw [List.length_finRange]; exact hm
      obtain ⟨h0, h1⟩ := hFlatGet
        (fun (x : Fin (vs.length - 2)) =>
          (({u, vs[x.val]'(by omega), vs[x.val + 1]'(by omega)} : Finset (Fin n)),
           ({u, vs[x.val + 1]'(by omega)} : Finset (Fin n))))
        (fun (x : Fin (vs.length - 2)) =>
          (({u, vs[x.val + 1]'(by omega)} : Finset (Fin n)),
           ({u, vs[x.val + 1]'(by omega), vs[x.val + 2]'(by omega)} : Finset (Fin n))))
        (List.finRange (vs.length - 2)) m hm_fr
      simp only [List.getElem_finRange] at h0 h1
      exact ⟨h0, h1⟩
    have hRimNe : ∀ e ∈ rimPairs, e.1 ≠ e.2 ∧ e.1.Nonempty := by
      intro e he
      rcases (hRimProps e he).1 with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
      · refine ⟨fun hEq => by rw [hEq] at hc1; omega, Finset.card_pos.mp (by omega)⟩
      · refine ⟨fun hEq => by rw [hEq] at hc1; omega, Finset.card_pos.mp (by omega)⟩
    by_cases hP : P_bdry
    · obtain ⟨hRimNeNil, hNodupLeft0, hvs3, hvsNodup, hvsNeU, hvsNotD, hEnds⟩ := hBdry hP
      have hBC_eq : bdryChain = zhrc_buildBdryChain u vs := if_pos hP
      have hR_pos : 0 < rimPairs.length := List.length_pos_of_ne_nil hRimNeNil
      have h1_vs : 1 < vs.length := by omega
      have hBC_len2 : 2 ≤ bdryChain.length := by rw [hBC_eq, hBCLen]; omega
      have hFullLen : fullBdry.length = rimPairs.length + 2 * (vs.length - 2) := by
        dsimp only [fullBdry]; rw [List.length_append, hBC_eq, hBCLen]
      refine ⟨by omega, ?_, ?_, fun hnP => absurd hP hnP, fun _ => hBC_len2⟩
      · have hAllNe : ∀ A ∈ fullBdry.map Prod.fst, A.Nonempty := by
          intro A hA
          rcases List.mem_map.mp hA with ⟨e, he, rfl⟩
          dsimp only [fullBdry] at he
          rcases List.mem_append.mp he with he_rim | he_bc
          · exact (hRimNe e he_rim).2
          · rw [hBC_eq] at he_bc
            rcases List.mem_iff_getElem.mp he_bc with ⟨j, hj, hjeq⟩
            rw [hBCLen] at hj
            let m := j / 2
            have hm : m < vs.length - 2 := by omega
            rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
            · have hj_eq : j = 2 * m := by omega
              have hjeq' : ((zhrc_buildBdryChain u vs)[2 * m]'(by rw [hBCLen]; omega)) = e := by
                rw [← hjeq]; congr 1; exact hj_eq.symm
              rw [(hBCGet m hm).1] at hjeq'
              rw [← hjeq']; exact ⟨u, by simp⟩
            · have hj_eq : j = 2 * m + 1 := by omega
              have hjeq' : ((zhrc_buildBdryChain u vs)[2 * m + 1]'(by rw [hBCLen]; omega)) = e := by
                rw [← hjeq]; congr 1; exact hj_eq.symm
              rw [(hBCGet m hm).2] at hjeq'
              rw [← hjeq']; exact ⟨u, by simp⟩
        have hMapEq : fullBdry.map (fun e => simpBarycenter n e.1) =
            (fullBdry.map Prod.fst).map (simpBarycenter n) := by
          rw [List.map_map]; rfl
        rw [hMapEq]
        suffices hFstNodup : (fullBdry.map Prod.fst).Nodup by
          exact (List.nodup_map_iff_inj_on hFstNodup).mpr (fun A hA B hB hEq =>
            hBaryInj (hAllNe A hA) (hAllNe B hB) hEq)
        let M := (zhrc_buildBdryChain u vs).map Prod.fst
        have hMLen : M.length = 2 * (vs.length - 2) := by
          dsimp only [M]; rw [List.length_map, hBCLen]
        have hM_pos : 0 < M.length := by omega
        have hM0 : M[0]'hM_pos =
            (rimPairs[rimPairs.length - 1]'(Nat.sub_lt hR_pos Nat.zero_lt_one)).2 := by
          dsimp only [M]
          rw [List.getElem_map]
          have h0 := (hBCGet 0 (by omega)).1
          have hidx : (zhrc_buildBdryChain u vs)[0]'(by rw [hBCLen]; omega) =
              (zhrc_buildBdryChain u vs)[2 * 0]'(by rw [hBCLen]; omega) := rfl
          rw [hidx, h0]
          exact (hEnds hR_pos h1_vs).1
        have hHeadDrop : ∀ (L : List (Finset (Fin n))) (hL : 0 < L.length),
            L = [L[0]'hL] ++ L.drop 1 := by
          intro L hL
          cases L with
          | nil => simp at hL
          | cons x xs => rfl
        have hMSplit : M = [M[0]'hM_pos] ++ M.drop 1 := hHeadDrop M hM_pos
        have hReassoc : fullBdry.map Prod.fst =
            ((rimPairs.map Prod.fst) ++
              [(rimPairs[rimPairs.length - 1]'(Nat.sub_lt hR_pos Nat.zero_lt_one)).2]) ++
            M.drop 1 := by
          dsimp only [fullBdry]
          rw [List.map_append, hBC_eq]
          change rimPairs.map Prod.fst ++ M = _
          conv_lhs => rw [hMSplit]
          rw [hM0, ← List.append_assoc]
        rw [hReassoc]
        have hDropLen : (M.drop 1).length = 2 * (vs.length - 2) - 1 := by
          rw [List.length_drop, hMLen]
        refine List.Nodup.append (hNodupLeft0 hR_pos) ?_ ?_
        · rw [List.nodup_iff_injective_getElem]
          intro i₁ i₂ hEq_el
          dsimp only at hEq_el
          ext
          have hi₁_lt : i₁.val + 1 < 2 * (vs.length - 2) := by
            have := i₁.isLt; omega
          have hi₂_lt : i₂.val + 1 < 2 * (vs.length - 2) := by
            have := i₂.isLt; omega
          have hget₁ : (M.drop 1)[i₁.val]'i₁.isLt =
              ((zhrc_buildBdryChain u vs)[i₁.val + 1]'(by rw [hBCLen]; omega)).1 := by
            rw [List.getElem_drop]
            dsimp only [M]
            rw [List.getElem_map]
            congr 2; exact Nat.add_comm 1 _
          have hget₂ : (M.drop 1)[i₂.val]'i₂.isLt =
              ((zhrc_buildBdryChain u vs)[i₂.val + 1]'(by rw [hBCLen]; omega)).1 := by
            rw [List.getElem_drop]
            dsimp only [M]
            rw [List.getElem_map]
            congr 2; exact Nat.add_comm 1 _
          rw [hget₁, hget₂] at hEq_el
          let q₁ := i₁.val + 1
          let q₂ := i₂.val + 1
          have hCardQ : ∀ (q : ℕ) (hq1 : 1 ≤ q) (hq2 : q < 2 * (vs.length - 2)),
              ((zhrc_buildBdryChain u vs)[q]'(by rw [hBCLen]; omega)).1.card =
                if q % 2 = 1 then 2 else 3 := by
            intro q hq1 hq2
            let m := q / 2
            have hm : m < vs.length - 2 := by omega
            rcases Nat.mod_two_eq_zero_or_one q with hq0 | hqo
            · have hq_eq : q = 2 * m := by omega
              simp only [hq0, show ¬((0 : ℕ) = 1) by decide, ↓reduceIte]
              have hget_q : ((zhrc_buildBdryChain u vs)[q]'(by rw [hBCLen]; omega)) =
                  ((zhrc_buildBdryChain u vs)[2 * m]'(by rw [hBCLen]; omega)) := by
                congr 1
              rw [hget_q, (hBCGet m hm).1]
              dsimp only
              apply Finset.card_eq_three.mpr
              refine ⟨u, vs[m]'(by omega), vs[m + 1]'(by omega), ?_, ?_, ?_, rfl⟩
              · exact (hvsNeU _ (List.getElem_mem _)).symm
              · exact (hvsNeU _ (List.getElem_mem _)).symm
              · intro hveq
                have := (List.Nodup.getElem_inj_iff hvsNodup).mp hveq
                omega
            · have hq_eq : q = 2 * m + 1 := by omega
              simp only [hqo, ↓reduceIte]
              have hget_q : ((zhrc_buildBdryChain u vs)[q]'(by rw [hBCLen]; omega)) =
                  ((zhrc_buildBdryChain u vs)[2 * m + 1]'(by rw [hBCLen]; omega)) := by
                congr 1
              rw [hget_q, (hBCGet m hm).2]
              dsimp only
              apply Finset.card_eq_two.mpr
              refine ⟨u, vs[m + 1]'(by omega), (hvsNeU _ (List.getElem_mem _)).symm, rfl⟩
          have hc₁ := hCardQ q₁ (by omega) hi₁_lt
          have hc₂ := hCardQ q₂ (by omega) hi₂_lt
          change ((zhrc_buildBdryChain u vs)[q₁]'(by rw [hBCLen]; omega)).1 =
            ((zhrc_buildBdryChain u vs)[q₂]'(by rw [hBCLen]; omega)).1 at hEq_el
          have hCardEq : (if q₁ % 2 = 1 then 2 else 3) = (if q₂ % 2 = 1 then 2 else 3) := by
            rw [← hc₁, ← hc₂, hEq_el]
          rcases Nat.mod_two_eq_zero_or_one q₁ with hq₁0 | hq₁1 <;>
            rcases Nat.mod_two_eq_zero_or_one q₂ with hq₂0 | hq₂1
          · let m₁ := q₁ / 2
            let m₂ := q₂ / 2
            have hm₁ : m₁ < vs.length - 2 := by omega
            have hm₂ : m₂ < vs.length - 2 := by omega
            have hq₁_eq : q₁ = 2 * m₁ := by omega
            have hq₂_eq : q₂ = 2 * m₂ := by omega
            have hSetEq : ({u, vs[m₁]'(by omega), vs[m₁ + 1]'(by omega)} : Finset (Fin n)) =
                {u, vs[m₂]'(by omega), vs[m₂ + 1]'(by omega)} := by
              have e₁ := (hBCGet m₁ hm₁).1
              have e₂ := (hBCGet m₂ hm₂).1
              have h₁' : ((zhrc_buildBdryChain u vs)[q₁]'(by rw [hBCLen]; omega)).1 =
                  {u, vs[m₁]'(by omega), vs[m₁ + 1]'(by omega)} := by
                conv_lhs => simp only [hq₁_eq]
                rw [e₁]
              have h₂' : ((zhrc_buildBdryChain u vs)[q₂]'(by rw [hBCLen]; omega)).1 =
                  {u, vs[m₂]'(by omega), vs[m₂ + 1]'(by omega)} := by
                conv_lhs => simp only [hq₂_eq]
                rw [e₂]
              rw [← h₁', ← h₂', hEq_el]
            rcases lt_trichotomy m₁ m₂ with hlt | heqm | hgt
            · exfalso
              have hmem : vs[m₁]'(by omega) ∈
                  ({u, vs[m₂]'(by omega), vs[m₂ + 1]'(by omega)} : Finset (Fin n)) := by
                rw [← hSetEq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h_u | h_m2 | h_m21
              · exact hvsNeU _ (List.getElem_mem _) h_u
              · have := (List.Nodup.getElem_inj_iff hvsNodup).mp h_m2; omega
              · have := (List.Nodup.getElem_inj_iff hvsNodup).mp h_m21; omega
            · omega
            · exfalso
              have hmem : vs[m₂]'(by omega) ∈
                  ({u, vs[m₁]'(by omega), vs[m₁ + 1]'(by omega)} : Finset (Fin n)) := by
                rw [hSetEq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h_u | h_m1 | h_m11
              · exact hvsNeU _ (List.getElem_mem _) h_u
              · have := (List.Nodup.getElem_inj_iff hvsNodup).mp h_m1; omega
              · have := (List.Nodup.getElem_inj_iff hvsNodup).mp h_m11; omega
          · simp [hq₁0, hq₂1] at hCardEq
          · simp [hq₁1, hq₂0] at hCardEq
          · let m₁ := q₁ / 2
            let m₂ := q₂ / 2
            have hm₁ : m₁ < vs.length - 2 := by omega
            have hm₂ : m₂ < vs.length - 2 := by omega
            have hq₁_eq : q₁ = 2 * m₁ + 1 := by omega
            have hq₂_eq : q₂ = 2 * m₂ + 1 := by omega
            have hSetEq : ({u, vs[m₁ + 1]'(by omega)} : Finset (Fin n)) =
                {u, vs[m₂ + 1]'(by omega)} := by
              have e₁ := (hBCGet m₁ hm₁).2
              have e₂ := (hBCGet m₂ hm₂).2
              have h₁' : ((zhrc_buildBdryChain u vs)[q₁]'(by rw [hBCLen]; omega)).1 =
                  {u, vs[m₁ + 1]'(by omega)} := by
                conv_lhs => simp only [hq₁_eq]
                rw [e₁]
              have h₂' : ((zhrc_buildBdryChain u vs)[q₂]'(by rw [hBCLen]; omega)).1 =
                  {u, vs[m₂ + 1]'(by omega)} := by
                conv_lhs => simp only [hq₂_eq]
                rw [e₂]
              rw [← h₁', ← h₂', hEq_el]
            have hmem : vs[m₁ + 1]'(by omega) ∈ ({u, vs[m₂ + 1]'(by omega)} : Finset (Fin n)) := by
              rw [← hSetEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h_u | h_m2
            · exact absurd h_u (hvsNeU _ (List.getElem_mem _))
            · have := (List.Nodup.getElem_inj_iff hvsNodup).mp h_m2; omega
        · intro A hA_left hA_right
          have hv_ex : ∃ v ∈ A, v ∈ DVerts ∧ v ≠ u := by
            rcases List.mem_append.mp hA_left with hA_map | hA_last
            · rcases List.mem_map.mp hA_map with ⟨e, he, rfl⟩
              obtain ⟨v, hv_int, hvD, hvu⟩ := (hRimProps e he).2
              exact ⟨v, (Finset.mem_inter.mp hv_int).1, hvD, hvu⟩
            · simp only [List.mem_singleton] at hA_last
              subst hA_last
              let e_last := rimPairs[rimPairs.length - 1]'(Nat.sub_lt hR_pos Nat.zero_lt_one)
              obtain ⟨v, hv_int, hvD, hvu⟩ := (hRimProps e_last (List.getElem_mem _)).2
              exact ⟨v, (Finset.mem_inter.mp hv_int).2, hvD, hvu⟩
          obtain ⟨v, hvA, hvD, hvu⟩ := hv_ex
          rcases List.mem_iff_getElem.mp hA_right with ⟨i, hi, hieq⟩
          have hi_lt : i + 1 < 2 * (vs.length - 2) := by omega
          have hget : (M.drop 1)[i]'hi =
              ((zhrc_buildBdryChain u vs)[i + 1]'(by rw [hBCLen]; omega)).1 := by
            rw [List.getElem_drop]
            dsimp only [M]
            rw [List.getElem_map]
            congr 2; exact Nat.add_comm 1 _
          rw [hget] at hieq
          let q := i + 1
          let m := q / 2
          have hm : m < vs.length - 2 := by omega
          rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
          · have hq_eq : q = 2 * m := by omega
            have hm_pos : 0 < m := by omega
            have hA_eq : A = {u, vs[m]'(by omega), vs[m + 1]'(by omega)} := by
              rw [← hieq]
              change ((zhrc_buildBdryChain u vs)[q]'(by rw [hBCLen]; omega)).1 = _
              conv_lhs => simp only [hq_eq]
              rw [(hBCGet m hm).1]
            rw [hA_eq] at hvA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
            rcases hvA with h1 | h2 | h3
            · exact hvu h1
            · rw [h2] at hvD; exact hvsNotD m (by omega) hm_pos hvD
            · rw [h3] at hvD; exact hvsNotD (m + 1) (by omega) (by omega) hvD
          · have hq_eq : q = 2 * m + 1 := by omega
            have hA_eq : A = {u, vs[m + 1]'(by omega)} := by
              rw [← hieq]
              change ((zhrc_buildBdryChain u vs)[q]'(by rw [hBCLen]; omega)).1 = _
              conv_lhs => simp only [hq_eq]
              rw [(hBCGet m hm).2]
            rw [hA_eq] at hvA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
            rcases hvA with h1 | h2
            · exact hvu h1
            · rw [h2] at hvD; exact hvsNotD (m + 1) (by omega) (by omega) hvD
      · intro k
        have hk_lt : k.val < rimPairs.length + 2 * (vs.length - 2) := by
          rw [← hFullLen]; exact k.isLt
        constructor
        · by_cases hk_rim : k.val < rimPairs.length
          · have hget : fullBdry[k.val]'k.isLt = rimPairs[k.val]'hk_rim := by
              dsimp only [fullBdry]; exact List.getElem_append_left hk_rim
            rw [hget]
            exact (hRimNe _ (List.getElem_mem hk_rim)).1
          · have hk_ge : rimPairs.length ≤ k.val := Nat.le_of_not_lt hk_rim
            have hget : fullBdry[k.val]'k.isLt =
                (zhrc_buildBdryChain u vs)[k.val - rimPairs.length]'(by rw [hBCLen]; omega) := by
              dsimp only [fullBdry]
              rw [List.getElem_append_right hk_ge]
              congr 1
            rw [hget]
            let j := k.val - rimPairs.length
            let m := j / 2
            have hm : m < vs.length - 2 := by omega
            rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
            · have hj_eq : j = 2 * m := by omega
              conv_lhs => simp only [show k.val - rimPairs.length = 2 * m from hj_eq]
              conv_rhs => simp only [show k.val - rimPairs.length = 2 * m from hj_eq]
              rw [(hBCGet m hm).1]
              dsimp only
              intro hSetEq
              have hmem : vs[m]'(by omega) ∈ ({u, vs[m + 1]'(by omega)} : Finset (Fin n)) := by
                rw [← hSetEq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h_u | h_m1
              · exact hvsNeU _ (List.getElem_mem _) h_u
              · have := (List.Nodup.getElem_inj_iff hvsNodup).mp h_m1; omega
            · have hj_eq : j = 2 * m + 1 := by omega
              conv_lhs => simp only [show k.val - rimPairs.length = 2 * m + 1 from hj_eq]
              conv_rhs => simp only [show k.val - rimPairs.length = 2 * m + 1 from hj_eq]
              rw [(hBCGet m hm).2]
              dsimp only
              intro hSetEq
              have hmem : vs[m + 2]'(by omega) ∈ ({u, vs[m + 1]'(by omega)} : Finset (Fin n)) := by
                rw [hSetEq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h_u | h_m1
              · exact hvsNeU _ (List.getElem_mem _) h_u
              · have := (List.Nodup.getElem_inj_iff hvsNodup).mp h_m1; omega
        · by_cases hk1_rim : k.val + 1 < rimPairs.length
          · have hk_rim : k.val < rimPairs.length := by omega
            have hmod : (k.val + 1) % fullBdry.length = k.val + 1 :=
              Nat.mod_eq_of_lt (by omega)
            have hL : fullBdry[k.val]'k.isLt = rimPairs[k.val]'hk_rim := by
              dsimp only [fullBdry]; exact List.getElem_append_left hk_rim
            have hR : fullBdry[(k.val + 1) % fullBdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
                rimPairs[k.val + 1]'hk1_rim := by
              conv_lhs => simp only [hmod]
              dsimp only [fullBdry]; exact List.getElem_append_left hk1_rim
            rw [hL, hR]
            exact hRimChain k.val hk1_rim
          · by_cases hk_rim : k.val < rimPairs.length
            · have hk_eq : k.val = rimPairs.length - 1 := by omega
              have hk1_eq : k.val + 1 = rimPairs.length := by omega
              have hmod : (k.val + 1) % fullBdry.length = rimPairs.length := by
                rw [hk1_eq]; exact Nat.mod_eq_of_lt (by omega)
              have hL : fullBdry[k.val]'k.isLt =
                  rimPairs[rimPairs.length - 1]'(Nat.sub_lt hR_pos Nat.zero_lt_one) := by
                conv_lhs => simp only [hk_eq]
                dsimp only [fullBdry]; exact List.getElem_append_left _
              have hR : fullBdry[(k.val + 1) % fullBdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
                  (zhrc_buildBdryChain u vs)[0]'(by rw [hBCLen]; omega) := by
                conv_lhs => simp only [hmod]
                dsimp only [fullBdry]
                rw [List.getElem_append_right le_rfl]
                simp only [Nat.sub_self, hBC_eq]
              rw [hL, hR]
              have h0 := (hBCGet 0 (by omega)).1
              have hidx : (zhrc_buildBdryChain u vs)[0]'(by rw [hBCLen]; omega) =
                  (zhrc_buildBdryChain u vs)[2 * 0]'(by rw [hBCLen]; omega) := rfl
              rw [hidx, h0]
              exact (hEnds hR_pos h1_vs).1.symm
            · have hk_ge : rimPairs.length ≤ k.val := Nat.le_of_not_lt hk_rim
              by_cases hk1_full : k.val + 1 < fullBdry.length
              · have hmod : (k.val + 1) % fullBdry.length = k.val + 1 := Nat.mod_eq_of_lt hk1_full
                have hL : fullBdry[k.val]'k.isLt =
                    (zhrc_buildBdryChain u vs)[k.val - rimPairs.length]'(by rw [hBCLen]; omega) := by
                  dsimp only [fullBdry]
                  rw [List.getElem_append_right hk_ge]
                  simp only [hBC_eq]
                have hR : fullBdry[(k.val + 1) % fullBdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
                    (zhrc_buildBdryChain u vs)[k.val - rimPairs.length + 1]'(by rw [hBCLen]; omega) := by
                  conv_lhs => simp only [hmod]
                  dsimp only [fullBdry]
                  rw [List.getElem_append_right (by omega : rimPairs.length ≤ k.val + 1)]
                  simp only [hBC_eq]
                  congr 1; omega
                rw [hL, hR]
                let j := k.val - rimPairs.length
                let m := j / 2
                have hm : m < vs.length - 2 := by omega
                rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
                · have hj_eq : j = 2 * m := by omega
                  conv_lhs => simp only [show k.val - rimPairs.length = 2 * m from hj_eq]
                  conv_rhs => simp only [show k.val - rimPairs.length + 1 = 2 * m + 1 from by omega]
                  rw [(hBCGet m hm).1, (hBCGet m hm).2]
                · have hj_eq : j = 2 * m + 1 := by omega
                  have hm1 : m + 1 < vs.length - 2 := by omega
                  conv_lhs => simp only [show k.val - rimPairs.length = 2 * m + 1 from hj_eq]
                  conv_rhs => simp only [show k.val - rimPairs.length + 1 = 2 * (m + 1) from by omega]
                  rw [(hBCGet m hm).2, (hBCGet (m + 1) hm1).1]
              · have hk1_eq : k.val + 1 = fullBdry.length := by omega
                have hmod : (k.val + 1) % fullBdry.length = 0 := by rw [hk1_eq, Nat.mod_self]
                have hL : fullBdry[k.val]'k.isLt =
                    (zhrc_buildBdryChain u vs)[2 * (vs.length - 3) + 1]'(by rw [hBCLen]; omega) := by
                  dsimp only [fullBdry]
                  rw [List.getElem_append_right hk_ge]
                  simp only [hBC_eq]
                  congr 1; omega
                have hR : fullBdry[(k.val + 1) % fullBdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
                    rimPairs[0]'hR_pos := by
                  conv_lhs => simp only [hmod]
                  dsimp only [fullBdry]; exact List.getElem_append_left hR_pos
                rw [hL, hR]
                rw [(hBCGet (vs.length - 3) (by omega)).2]
                dsimp only
                have hidx1 : vs.length - 3 + 1 = vs.length - 2 := by omega
                have hidx2 : vs.length - 3 + 2 = vs.length - 1 := by omega
                have hFinEq : ({u, vs[vs.length - 3 + 1]'(by omega), vs[vs.length - 3 + 2]'(by omega)} : Finset (Fin n)) =
                    {u, vs[vs.length - 2]'(by omega), vs[vs.length - 1]'(by omega)} := by
                  simp only [hidx1, hidx2]
                rw [hFinEq]
                exact (hEnds hR_pos h1_vs).2
    · obtain ⟨hR3, hRimNodup, hRimWrap⟩ := hInt hP
      have hBC_eq : bdryChain = [] := if_neg hP
      have hFullEq : fullBdry = rimPairs := by
        dsimp only [fullBdry]; rw [hBC_eq, List.append_nil]
      have hFullLenEq : fullBdry.length = rimPairs.length := congrArg List.length hFullEq
      have hR_pos : 0 < rimPairs.length := by omega
      refine ⟨by omega, ?_, ?_, fun _ => hBC_eq, fun hP' => absurd hP' hP⟩
      · rw [hFullEq]
        have hMapEq : rimPairs.map (fun e => simpBarycenter n e.1) =
            (rimPairs.map Prod.fst).map (simpBarycenter n) := by
          rw [List.map_map]; rfl
        rw [hMapEq]
        refine (List.nodup_map_iff_inj_on hRimNodup).mpr ?_
        intro A hA B hB hEq
        rcases List.mem_map.mp hA with ⟨eA, heA, rfl⟩
        rcases List.mem_map.mp hB with ⟨eB, heB, rfl⟩
        exact hBaryInj (hRimNe eA heA).2 (hRimNe eB heB).2 hEq
      · intro k
        have hk_rim : k.val < rimPairs.length := by have := k.isLt; omega
        have hL : fullBdry[k.val]'k.isLt = rimPairs[k.val]'hk_rim := by
          simp only [hFullEq]
        constructor
        · rw [hL]; exact (hRimNe _ (List.getElem_mem hk_rim)).1
        · by_cases hk1 : k.val + 1 < rimPairs.length
          · have hmod : (k.val + 1) % fullBdry.length = k.val + 1 :=
              Nat.mod_eq_of_lt (by omega)
            have hR : fullBdry[(k.val + 1) % fullBdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
                rimPairs[k.val + 1]'hk1 := by
              conv_lhs => simp only [hmod]
              simp only [hFullEq]
            rw [hL, hR]
            exact hRimChain k.val hk1
          · have hk_eq : k.val = rimPairs.length - 1 := by omega
            have hk1_eq : k.val + 1 = fullBdry.length := by omega
            have hmod : (k.val + 1) % fullBdry.length = 0 := by rw [hk1_eq, Nat.mod_self]
            have hL' : fullBdry[k.val]'k.isLt =
                rimPairs[rimPairs.length - 1]'(Nat.sub_lt hR_pos Nat.zero_lt_one) := by
              rw [hL]; congr 1
            have hR : fullBdry[(k.val + 1) % fullBdry.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
                rimPairs[0]'hR_pos := by
              conv_lhs => simp only [hmod]
              simp only [hFullEq]
            rw [hL', hR]
            exact hRimWrap hR_pos
  have hs4_lem :
      ∀ (N_base : ℕ) (K₁ : ZHLoopMan3 N_base) (DVerts : Finset (Fin K₁.n))
        (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
        (u : Fin K₁.n) (b : Bool)
        (rimPairs : List (Finset (Fin K₁.n) × Finset (Fin K₁.n)))
        (vs : List (Fin K₁.n)) (P_bdry : Prop),
        u ∈ DVerts →
        (K₁.tets.map tetFinset).Nodup →
        (∀ t₁ ∈ K₁.tets, (tetFinset t₁).card = 4) →
        (∀ f : Finset (Fin K₁.n), f.card = 3 → K₁.isSimplexOf f →
          (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
          (K₁.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) →
        (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
          u ∈ tetFinset t₁ → u ∈ tetFinset t₂ →
          ∀ w : Fin K₁.n, w ∉ DVerts → w ∈ tetFinset t₁ → w ∈ tetFinset t₂ →
            sideOfTet t₁ = sideOfTet t₂) →
        (∀ e ∈ rimPairs,
          ∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ u ∈ tetFinset t₁ ∧
            ∃ v ∈ tetFinset t₁, v ∈ DVerts ∧ v ≠ u ∧
              ∃ w ∈ tetFinset t₁, w ∉ DVerts ∧
                ({e.1, e.2} : Set (Finset (Fin K₁.n))) =
                  ({({u, v, w} : Finset (Fin K₁.n)), tetFinset t₁} : Set (Finset (Fin K₁.n)))) →
        (∀ t₁ ∈ K₁.tets, sideOfTet t₁ = b → u ∈ tetFinset t₁ →
          ∀ v ∈ tetFinset t₁, v ∈ DVerts → v ≠ u →
          ∀ w ∈ tetFinset t₁, w ∉ DVerts →
            ∃ e ∈ rimPairs,
              ({e.1, e.2} : Set (Finset (Fin K₁.n))) =
                ({({u, v, w} : Finset (Fin K₁.n)), tetFinset t₁} : Set (Finset (Fin K₁.n)))) →
        (¬ P_bdry → ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f) →
        (P_bdry → ∃ s_first s_last : Finset (Fin K₁.n),
          ZHRC_ValidBdryArcWalk K₁ DVerts sideOfTet s_first s_last u b vs) →
        let items := zhrc_buildResFlags K₁ DVerts sideOfTet u b
        let bdryChain :=
          @ite _ P_bdry (Classical.propDecidable _) (zhrc_buildBdryChain u vs) []
        let fullBdry := rimPairs ++ bdryChain
        (∀ k : Fin fullBdry.length,
          let e := fullBdry[k.val]'k.isLt
          ∃! idx : Fin items.length,
            zhFlagHasUndirEdge ((items[idx.val]'idx.isLt).2.2.2)
              (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2)) ∧
        (∀ idx : Fin items.length, ∀ x y : Fin K₁.n → ℝ,
          x ≠ y →
          zhFlagHasUndirEdge ((items[idx.val]'idx.isLt).2.2.2) x y →
          (¬ ∃ k : Fin fullBdry.length,
            let e := fullBdry[k.val]'k.isLt
            ({x, y} : Set (Fin K₁.n → ℝ)) = {simpBarycenter K₁.n e.1, simpBarycenter K₁.n e.2}) →
          ∃! idx₂ : Fin items.length,
            idx₂ ≠ idx ∧ zhFlagHasUndirEdge ((items[idx₂.val]'idx₂.isLt).2.2.2) x y) := by
    intro N_base K₁ DVerts sideOfTet u b rimPairs vs P_bdry
      hu hTetNodup hCard4 hFaceMult hSideCoh hCollarFwd hCollarBwd hNoBdry hWalkEx
      items bdryChain fullBdry
    have hBaryInj : ∀ {s₁ s₂ : Finset (Fin K₁.n)}, s₁.Nonempty → s₂.Nonempty →
        simpBarycenter K₁.n s₁ = simpBarycenter K₁.n s₂ → s₁ = s₂ := by
      intro s₁ s₂ hs₁ hs₂ hEq
      apply Finset.Subset.antisymm
      · intro i hi
        have hpos : (0 : ℝ) < (s₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs₁)
        have h1 : simpBarycenter K₁.n s₁ i = 1 / (s₁.card : ℝ) := by simp [simpBarycenter, hi]
        have h1_pos : 0 < simpBarycenter K₁.n s₁ i := by rw [h1]; exact div_pos zero_lt_one hpos
        rw [hEq] at h1_pos
        by_contra hni
        have h2 : simpBarycenter K₁.n s₂ i = 0 := by simp [simpBarycenter, hni]
        linarith
      · intro i hi
        have hpos : (0 : ℝ) < (s₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs₂)
        have h2 : simpBarycenter K₁.n s₂ i = 1 / (s₂.card : ℝ) := by simp [simpBarycenter, hi]
        have h2_pos : 0 < simpBarycenter K₁.n s₂ i := by rw [h2]; exact div_pos zero_lt_one hpos
        rw [← hEq] at h2_pos
        by_contra hni
        have h1 : simpBarycenter K₁.n s₁ i = 0 := by simp [simpBarycenter, hni]
        linarith
    have hBaryPairEq : ∀ {A B C D : Finset (Fin K₁.n)},
        A.Nonempty → B.Nonempty → C.Nonempty → D.Nonempty →
        (({simpBarycenter K₁.n A, simpBarycenter K₁.n B} : Set (Fin K₁.n → ℝ)) =
          {simpBarycenter K₁.n C, simpBarycenter K₁.n D} ↔
         ({A, B} : Set (Finset (Fin K₁.n))) = {C, D}) := by
      intro A B C D hA hB hC hD
      simp only [Set.pair_eq_pair_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨hBaryInj hA hC h1, hBaryInj hB hD h2⟩
        · exact Or.inr ⟨hBaryInj hA hD h1, hBaryInj hB hC h2⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    have hOrientEdge : ∀ (b₁ b₂ b₃ p q : Fin K₁.n → ℝ),
        zhFlagHasUndirEdge (zhrc_orientFlagTri K₁ u b₁ b₂ b₃) p q ↔
          ({p, q} : Set (Fin K₁.n → ℝ)) = {b₁, b₂} ∨
          ({p, q} : Set (Fin K₁.n → ℝ)) = {b₂, b₃} ∨
          ({p, q} : Set (Fin K₁.n → ℝ)) = {b₁, b₃} := by
      intro b₁ b₂ b₃ p q
      unfold zhrc_orientFlagTri zhFlagHasUndirEdge
      split_ifs
      · dsimp only; rw [Set.pair_comm b₃ b₁]
      · dsimp only; rw [Set.pair_comm b₃ b₂, Set.pair_comm b₂ b₁]; tauto
    have hTetsNodup : K₁.tets.Nodup := List.Nodup.of_map tetFinset hTetNodup
    have hTetInj : ∀ {t₁ t₂}, t₁ ∈ K₁.tets → t₂ ∈ K₁.tets →
        tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
      fun ht₁ ht₂ hEq => (List.nodup_map_iff_inj_on hTetsNodup).mp hTetNodup _ ht₁ _ ht₂ hEq
    let mkItem : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Fin K₁.n → Fin K₁.n → ZHResFlagItem K₁ :=
      fun t₁ w x =>
        (w, {u, w, x}, t₁,
         zhrc_orientFlagTri K₁ u (simpBarycenter K₁.n {u, w})
           (simpBarycenter K₁.n {u, w, x}) (simpBarycenter K₁.n (tetFinset t₁)))
    have hMemItems : ∀ r : ZHResFlagItem K₁, r ∈ items ↔
        ∃ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ ∧ sideOfTet t₁ = b ∧
          ∃ w ∈ tetFinset t₁, w ≠ u ∧ w ∉ DVerts ∧
            ∃ x ∈ tetFinset t₁, x ≠ u ∧ x ≠ w ∧ r = mkItem t₁ w x := by
      intro r
      dsimp only [items]
      unfold zhrc_buildResFlags
      rw [if_pos hu]
      constructor
      · intro hr
        rcases List.mem_flatMap.mp hr with ⟨t₁, ht₁_lk, hr_w⟩
        rcases List.mem_filter.mp ht₁_lk with ⟨ht₁, ht₁_c⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht₁_c
        rcases List.mem_flatMap.mp hr_w with ⟨w, hw_m, hr_x⟩
        rcases List.mem_filter.mp hw_m with ⟨_, hw_c⟩
        simp only [decide_eq_true_eq] at hw_c
        rcases List.mem_map.mp hr_x with ⟨x, hx_m, hr_eq⟩
        rcases List.mem_filter.mp hx_m with ⟨_, hx_c⟩
        simp only [decide_eq_true_eq] at hx_c
        exact ⟨t₁, ht₁, ht₁_c.1, ht₁_c.2, w, hw_c.1, hw_c.2.1, hw_c.2.2,
          x, hx_c.1, hx_c.2.1, hx_c.2.2, hr_eq.symm⟩
      · rintro ⟨t₁, ht₁, hu_t1, hside, w, hw_t1, hw_ne_u, hw_notD, x, hx_t1, hx_ne_u, hx_ne_w, rfl⟩
        refine List.mem_flatMap.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, ?_⟩, ?_⟩
        · simp [hu_t1, hside]
        · refine List.mem_flatMap.mpr ⟨w, List.mem_filter.mpr ⟨List.mem_finRange w, ?_⟩, ?_⟩
          · simp [hw_t1, hw_ne_u, hw_notD]
          · exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.mem_finRange x,
              by simp [hx_t1, hx_ne_u, hx_ne_w]⟩, rfl⟩
    have hItemsNodup : items.Nodup := by
      dsimp only [items]
      unfold zhrc_buildResFlags
      rw [if_pos hu]
      have hlkNodup : (K₁.tets.filter (fun t => decide (u ∈ tetFinset t) && (sideOfTet t == b))).Nodup :=
        List.Nodup.filter _ hTetsNodup
      refine List.nodup_flatMap.mpr ⟨?_, hlkNodup.pairwise_of_forall_ne ?_⟩
      · intro t₁ _
        have hwNodup : ((List.finRange K₁.n).filter
            (fun w => decide (w ∈ tetFinset t₁ ∧ w ≠ u ∧ w ∉ DVerts))).Nodup :=
          List.Nodup.filter _ (List.nodup_finRange K₁.n)
        refine List.nodup_flatMap.mpr ⟨?_, hwNodup.pairwise_of_forall_ne ?_⟩
        · intro w _
          have hxNodup : ((List.finRange K₁.n).filter
              (fun x => decide (x ∈ tetFinset t₁ ∧ x ≠ u ∧ x ≠ w))).Nodup :=
            List.Nodup.filter _ (List.nodup_finRange K₁.n)
          refine (List.nodup_map_iff_inj_on hxNodup).mpr ?_
          intro x₁ hx₁ x₂ _ hEq
          rcases List.mem_filter.mp hx₁ with ⟨_, hx₁_c⟩
          simp only [decide_eq_true_eq] at hx₁_c
          have hSet : ({u, w, x₁} : Finset (Fin K₁.n)) = {u, w, x₂} :=
            congrArg (fun q => q.2.1) hEq
          have hmem : x₁ ∈ ({u, w, x₂} : Finset (Fin K₁.n)) := by rw [← hSet]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact absurd rfl hx₁_c.2.1
          · exact absurd rfl hx₁_c.2.2
          · rfl
        · intro w₁ _ w₂ _ hw_ne r hr₁ hr₂
          rcases List.mem_map.mp hr₁ with ⟨x₁, _, rfl⟩
          rcases List.mem_map.mp hr₂ with ⟨x₂, _, hEq⟩
          exact hw_ne (congrArg Prod.fst hEq).symm
      · intro t₁ _ t₂ _ ht_ne r hr₁ hr₂
        rcases List.mem_flatMap.mp hr₁ with ⟨w₁, _, hr₁'⟩
        rcases List.mem_map.mp hr₁' with ⟨x₁, _, rfl⟩
        rcases List.mem_flatMap.mp hr₂ with ⟨w₂, _, hr₂'⟩
        rcases List.mem_map.mp hr₂' with ⟨x₂, _, hEq⟩
        exact ht_ne (congrArg (fun q => q.2.2.1) hEq).symm
    have hUniqIdx₁ : ∀ (Q : ZHResFlagItem K₁ → Prop),
        (∃! r, r ∈ items ∧ Q r) →
        ∃! idx : Fin items.length, Q (items[idx.val]'idx.isLt) := by
      rintro Q ⟨r₀, ⟨hr₀_mem, hQr₀⟩, hUniq⟩
      rcases List.mem_iff_getElem.mp hr₀_mem with ⟨i₀, hi₀, hi₀_eq⟩
      refine ⟨⟨i₀, hi₀⟩, ?_, ?_⟩
      · dsimp only; rw [hi₀_eq]; exact hQr₀
      · intro idx hQidx
        ext; dsimp only
        have hEq : items[idx.val]'idx.isLt = items[i₀]'hi₀ := by
          rw [hi₀_eq]; exact hUniq _ ⟨List.getElem_mem idx.isLt, hQidx⟩
        exact (List.Nodup.getElem_inj_iff hItemsNodup).mp hEq
    have hUniqIdx₂ : ∀ (idx : Fin items.length) (Q : ZHResFlagItem K₁ → Prop),
        (∃! r, r ∈ items ∧ r ≠ items[idx.val]'idx.isLt ∧ Q r) →
        ∃! idx₂ : Fin items.length, idx₂ ≠ idx ∧ Q (items[idx₂.val]'idx₂.isLt) := by
      rintro idx Q ⟨r₀, ⟨hr₀_mem, hr₀_ne, hQr₀⟩, hUniq⟩
      rcases List.mem_iff_getElem.mp hr₀_mem with ⟨i₀, hi₀, hi₀_eq⟩
      refine ⟨⟨i₀, hi₀⟩, ⟨?_, ?_⟩, ?_⟩
      · intro hEqIdx
        apply hr₀_ne
        rw [← hi₀_eq]
        congr 1
        exact congrArg Fin.val hEqIdx
      · dsimp only; rw [hi₀_eq]; exact hQr₀
      · rintro idx₂ ⟨hidx₂_ne, hQidx₂⟩
        ext; dsimp only
        have hne_r : items[idx₂.val]'idx₂.isLt ≠ items[idx.val]'idx.isLt :=
          fun hEq => hidx₂_ne (Fin.ext ((List.Nodup.getElem_inj_iff hItemsNodup).mp hEq))
        have hEq : items[idx₂.val]'idx₂.isLt = items[i₀]'hi₀ := by
          rw [hi₀_eq]; exact hUniq _ ⟨List.getElem_mem idx₂.isLt, hne_r, hQidx₂⟩
        exact (List.Nodup.getElem_inj_iff hItemsNodup).mp hEq
    have hItemEdgeIff : ∀ {t₁ w x} (ht₁ : t₁ ∈ K₁.tets) (hw_ne_u : w ≠ u)
        (hx_ne_u : x ≠ u) (hx_ne_w : x ≠ w) {A B : Finset (Fin K₁.n)},
        A.Nonempty → B.Nonempty →
        (zhFlagHasUndirEdge (mkItem t₁ w x).2.2.2 (simpBarycenter K₁.n A) (simpBarycenter K₁.n B) ↔
          ({A, B} : Set (Finset (Fin K₁.n))) = {{u, w}, {u, w, x}} ∨
          ({A, B} : Set (Finset (Fin K₁.n))) = {{u, w, x}, tetFinset t₁} ∨
          ({A, B} : Set (Finset (Fin K₁.n))) = {{u, w}, tetFinset t₁}) := by
      intro t₁ w x ht₁ hw_ne_u hx_ne_u hx_ne_w A B hA hB
      dsimp only [mkItem]
      rw [hOrientEdge]
      have hNe2 : ({u, w} : Finset (Fin K₁.n)).Nonempty := ⟨u, by simp⟩
      have hNe3 : ({u, w, x} : Finset (Fin K₁.n)).Nonempty := ⟨u, by simp⟩
      have hNe4 : (tetFinset t₁).Nonempty := Finset.card_pos.mp (by rw [hCard4 t₁ ht₁]; omega)
      rw [hBaryPairEq hA hB hNe2 hNe3, hBaryPairEq hA hB hNe3 hNe4, hBaryPairEq hA hB hNe2 hNe4]
    have hEmitMem : ∀ (m : ℕ) (hm : m < vs.length - 2),
        (({u, vs[m]'(by omega), vs[m + 1]'(by omega)} : Finset (Fin K₁.n)),
         ({u, vs[m + 1]'(by omega)} : Finset (Fin K₁.n))) ∈ zhrc_buildBdryChain u vs ∧
        (({u, vs[m + 1]'(by omega)} : Finset (Fin K₁.n)),
         ({u, vs[m + 1]'(by omega), vs[m + 2]'(by omega)} : Finset (Fin K₁.n))) ∈
          zhrc_buildBdryChain u vs := by
      intro m hm
      unfold zhrc_buildBdryChain
      constructor
      · exact List.mem_flatMap.mpr ⟨⟨m, hm⟩, List.mem_finRange _, by simp⟩
      · exact List.mem_flatMap.mpr ⟨⟨m, hm⟩, List.mem_finRange _, by simp⟩
    constructor
    · intro k
      let e := fullBdry[k.val]'k.isLt
      change ∃! idx : Fin items.length,
        zhFlagHasUndirEdge ((items[idx.val]'idx.isLt).2.2.2)
          (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2)
      apply hUniqIdx₁ (fun r => zhFlagHasUndirEdge r.2.2.2 (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2))
      by_cases hk_rim : k.val < rimPairs.length
      · have he_eq : e = rimPairs[k.val]'hk_rim := by
          dsimp only [e, fullBdry]; exact List.getElem_append_left hk_rim
        have he_mem : e ∈ rimPairs := by rw [he_eq]; exact List.getElem_mem hk_rim
        obtain ⟨t₁, ht₁, hside, hu_t1, v, hv_t1, hv_D, hv_ne_u, w, hw_t1, hw_notD, hPairE⟩ :=
          hCollarFwd e he_mem
        have hw_ne_u : w ≠ u := fun h => hw_notD (h ▸ hu)
        have hv_ne_w : v ≠ w := fun h => hw_notD (h ▸ hv_D)
        have hc_uvw : ({u, v, w} : Finset (Fin K₁.n)).card = 3 :=
          Finset.card_eq_three.mpr ⟨u, v, w, hv_ne_u.symm, hw_ne_u.symm, hv_ne_w, rfl⟩
        have hc_t1 : (tetFinset t₁).card = 4 := hCard4 t₁ ht₁
        have huwv_eq : ({u, w, v} : Finset (Fin K₁.n)) = {u, v, w} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have he_ne : e.1.Nonempty ∧ e.2.Nonempty := by
          rcases Set.pair_eq_pair_iff.mp hPairE with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨Finset.card_pos.mp (by rw [h1, hc_uvw]; omega),
              Finset.card_pos.mp (by rw [h2, hc_t1]; omega)⟩
          · exact ⟨Finset.card_pos.mp (by rw [h1, hc_t1]; omega),
              Finset.card_pos.mp (by rw [h2, hc_uvw]; omega)⟩
        refine ⟨mkItem t₁ w v, ⟨?_, ?_⟩, ?_⟩
        · rw [hMemItems]
          exact ⟨t₁, ht₁, hu_t1, hside, w, hw_t1, hw_ne_u, hw_notD, v, hv_t1, hv_ne_u, hv_ne_w, rfl⟩
        · rw [hItemEdgeIff ht₁ hw_ne_u hv_ne_u hv_ne_w he_ne.1 he_ne.2]
          right; left
          rw [huwv_eq, hPairE]
        · rintro r' ⟨hr'_mem, hr'_edge⟩
          rw [hMemItems] at hr'_mem
          rcases hr'_mem with ⟨t'₁, ht'₁, hu_t'1, hside', w', hw'_t'1, hw'_ne_u, hw'_notD,
            x', hx'_t'1, hx'_ne_u, hx'_ne_w', rfl⟩
          rw [hItemEdgeIff ht'₁ hw'_ne_u hx'_ne_u hx'_ne_w' he_ne.1 he_ne.2, hPairE] at hr'_edge
          have hc2' : ({u, w'} : Finset (Fin K₁.n)).card = 2 :=
            Finset.card_eq_two.mpr ⟨u, w', hw'_ne_u.symm, rfl⟩
          have hc3' : ({u, w', x'} : Finset (Fin K₁.n)).card = 3 :=
            Finset.card_eq_three.mpr ⟨u, w', x', hw'_ne_u.symm, hx'_ne_u.symm, hx'_ne_w'.symm, rfl⟩
          have hc4' : (tetFinset t'₁).card = 4 := hCard4 t'₁ ht'₁
          rcases hr'_edge with h23 | h34 | h24
          · rcases Set.pair_eq_pair_iff.mp h23 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have := congrArg Finset.card h2; omega
            · have := congrArg Finset.card h2; omega
          · rcases Set.pair_eq_pair_iff.mp h34 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have ht_eq : t'₁ = t₁ := hTetInj ht'₁ ht₁ h2.symm
              have hw'_mem : w' ∈ ({u, v, w} : Finset (Fin K₁.n)) := by rw [h1]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw'_mem
              have hw'_eq : w' = w := by
                rcases hw'_mem with hw1 | hw2 | hw3
                · exact absurd hw1 hw'_ne_u
                · exact absurd (hw2 ▸ hv_D) hw'_notD
                · exact hw3
              have hx'_mem : x' ∈ ({u, v, w} : Finset (Fin K₁.n)) := by rw [h1]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx'_mem
              have hx'_eq : x' = v := by
                rcases hx'_mem with hx1 | hx2 | hx3
                · exact absurd hx1 hx'_ne_u
                · exact hx2
                · exact absurd (hx3.trans hw'_eq.symm) hx'_ne_w'
              show mkItem t'₁ w' x' = mkItem t₁ w v
              rw [ht_eq, hw'_eq, hx'_eq]
            · have := congrArg Finset.card h1; omega
          · rcases Set.pair_eq_pair_iff.mp h24 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have := congrArg Finset.card h1; omega
            · have := congrArg Finset.card h1; omega
      · have hk_ge : rimPairs.length ≤ k.val := Nat.le_of_not_lt hk_rim
        have hFullLen_eq : fullBdry.length = rimPairs.length + bdryChain.length := List.length_append
        have he_mem : e ∈ bdryChain := by
          have he_eq : e = bdryChain[k.val - rimPairs.length]'(by have := k.isLt; omega) := by
            dsimp only [e, fullBdry]; exact List.getElem_append_right hk_ge
          rw [he_eq]; exact List.getElem_mem _
        have hP : P_bdry := by
          by_contra hnP
          have hBC_nil : bdryChain = [] := if_neg hnP
          rw [hBC_nil] at he_mem; simp at he_mem
        have hBC_eq : bdryChain = zhrc_buildBdryChain u vs := if_pos hP
        rw [hBC_eq] at he_mem
        obtain ⟨s_first, s_last, hWalk⟩ := hWalkEx hP
        rcases hWalk with ⟨hvs3, hvsNodup, hvsNeU, _, _, hvsNotD, _, hWalkBdry, _⟩
        unfold zhrc_buildBdryChain at he_mem
        rcases List.mem_flatMap.mp he_mem with ⟨m, _, he_pair⟩
        have hm := m.isLt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_pair
        have hSubgoal : ∀ (r_idx : ℕ) (hr_idx : r_idx + 1 < vs.length)
            (w₀ x₀ : Fin K₁.n),
            w₀ ≠ u → w₀ ∉ DVerts → x₀ ≠ u → x₀ ≠ w₀ →
            ({u, vs[r_idx]'(by omega), vs[r_idx + 1]'hr_idx} : Finset (Fin K₁.n)) = {u, w₀, x₀} →
            ({e.1, e.2} : Set (Finset (Fin K₁.n))) = {{u, w₀}, {u, w₀, x₀}} →
            e.1.Nonempty → e.2.Nonempty →
            ∃! r, r ∈ items ∧
              zhFlagHasUndirEdge r.2.2.2 (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2) := by
          intro r_idx hr_idx w₀ x₀ hw₀_ne_u hw₀_notD hx₀_ne_u hx₀_ne_w₀ hFr_eq hPairE he1_ne he2_ne
          obtain ⟨hBdry_Fr, t₁, ht₁, hside, hFr_sub⟩ := hWalkBdry r_idx hr_idx
          rw [hFr_eq] at hBdry_Fr hFr_sub
          have hu_t1 : u ∈ tetFinset t₁ := hFr_sub (by simp)
          have hw₀_t1 : w₀ ∈ tetFinset t₁ := hFr_sub (by simp)
          have hx₀_t1 : x₀ ∈ tetFinset t₁ := hFr_sub (by simp)
          have hc2 : ({u, w₀} : Finset (Fin K₁.n)).card = 2 :=
            Finset.card_eq_two.mpr ⟨u, w₀, hw₀_ne_u.symm, rfl⟩
          have hc3 : ({u, w₀, x₀} : Finset (Fin K₁.n)).card = 3 :=
            Finset.card_eq_three.mpr ⟨u, w₀, x₀, hw₀_ne_u.symm, hx₀_ne_u.symm, hx₀_ne_w₀.symm, rfl⟩
          refine ⟨mkItem t₁ w₀ x₀, ⟨?_, ?_⟩, ?_⟩
          · rw [hMemItems]
            exact ⟨t₁, ht₁, hu_t1, hside, w₀, hw₀_t1, hw₀_ne_u, hw₀_notD,
              x₀, hx₀_t1, hx₀_ne_u, hx₀_ne_w₀, rfl⟩
          · rw [hItemEdgeIff ht₁ hw₀_ne_u hx₀_ne_u hx₀_ne_w₀ he1_ne he2_ne]
            left; exact hPairE
          · rintro r' ⟨hr'_mem, hr'_edge⟩
            rw [hMemItems] at hr'_mem
            rcases hr'_mem with ⟨t'₁, ht'₁, hu_t'1, hside', w', hw'_t'1, hw'_ne_u, hw'_notD,
              x', hx'_t'1, hx'_ne_u, hx'_ne_w', rfl⟩
            rw [hItemEdgeIff ht'₁ hw'_ne_u hx'_ne_u hx'_ne_w' he1_ne he2_ne, hPairE] at hr'_edge
            have hc2' : ({u, w'} : Finset (Fin K₁.n)).card = 2 :=
              Finset.card_eq_two.mpr ⟨u, w', hw'_ne_u.symm, rfl⟩
            have hc3' : ({u, w', x'} : Finset (Fin K₁.n)).card = 3 :=
              Finset.card_eq_three.mpr ⟨u, w', x', hw'_ne_u.symm, hx'_ne_u.symm, hx'_ne_w'.symm, rfl⟩
            have hc4' : (tetFinset t'₁).card = 4 := hCard4 t'₁ ht'₁
            rcases hr'_edge with h23 | h34 | h24
            · rcases Set.pair_eq_pair_iff.mp h23 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hw'_mem : w' ∈ ({u, w₀} : Finset (Fin K₁.n)) := by rw [h1]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw'_mem
                have hw'_eq : w' = w₀ := by
                  rcases hw'_mem with hw1 | hw2
                  · exact absurd hw1 hw'_ne_u
                  · exact hw2
                have hx'_mem : x' ∈ ({u, w₀, x₀} : Finset (Fin K₁.n)) := by rw [h2]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx'_mem
                have hx'_eq : x' = x₀ := by
                  rcases hx'_mem with hx1 | hx2 | hx3
                  · exact absurd hx1 hx'_ne_u
                  · exact absurd (hx2.trans hw'_eq.symm) hx'_ne_w'
                  · exact hx3
                have hSub' : ({u, w₀, x₀} : Finset (Fin K₁.n)) ⊆ tetFinset t'₁ := by
                  rw [h2]
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl <;> assumption
                rcases List.length_eq_one_iff.mp hBdry_Fr.2 with ⟨t_u, ht_u⟩
                have ht1_u : t₁ ∈ ([t_u] : List _) := by
                  rw [← ht_u]; exact List.mem_filter.mpr ⟨ht₁, decide_eq_true hFr_sub⟩
                have ht'1_u : t'₁ ∈ ([t_u] : List _) := by
                  rw [← ht_u]; exact List.mem_filter.mpr ⟨ht'₁, decide_eq_true hSub'⟩
                simp only [List.mem_singleton] at ht1_u ht'1_u
                show mkItem t'₁ w' x' = mkItem t₁ w₀ x₀
                rw [ht'1_u, ← ht1_u, hw'_eq, hx'_eq]
              · have := congrArg Finset.card h1; omega
            · rcases Set.pair_eq_pair_iff.mp h34 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := congrArg Finset.card h1; omega
              · have := congrArg Finset.card h1; omega
            · rcases Set.pair_eq_pair_iff.mp h24 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := congrArg Finset.card h2; omega
              · have := congrArg Finset.card h1; omega
        rcases he_pair with he_lo | he_hi
        · let w₀ := vs[m.val + 1]'(by omega)
          let x₀ := vs[m.val]'(by omega)
          have hSetLo : ({u, x₀, w₀} : Finset (Fin K₁.n)) = {u, w₀, x₀} := by
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          refine hSubgoal m.val (by omega) w₀ x₀
            (hvsNeU _ (List.getElem_mem _))
            (hvsNotD (m.val + 1) (by omega) (by omega))
            (hvsNeU _ (List.getElem_mem _))
            (fun hEq => by have := (List.Nodup.getElem_inj_iff hvsNodup).mp hEq; omega)
            hSetLo
            ?_
            (by rw [he_lo]; exact ⟨u, by simp⟩)
            (by rw [he_lo]; exact ⟨u, by simp⟩)
          rw [he_lo]
          dsimp only
          rw [Set.pair_comm]
          change ({{u, w₀}, {u, x₀, w₀}} : Set (Finset (Fin K₁.n))) = {{u, w₀}, {u, w₀, x₀}}
          rw [hSetLo]
        · let w₀ := vs[m.val + 1]'(by omega)
          let x₀ := vs[m.val + 2]'(by omega)
          refine hSubgoal (m.val + 1) (by omega) w₀ x₀
            (hvsNeU _ (List.getElem_mem _))
            (hvsNotD (m.val + 1) (by omega) (by omega))
            (hvsNeU _ (List.getElem_mem _))
            (fun hEq => by have := (List.Nodup.getElem_inj_iff hvsNodup).mp hEq; omega)
            rfl
            (by rw [he_hi])
            (by rw [he_hi]; exact ⟨u, by simp⟩)
            (by rw [he_hi]; exact ⟨u, by simp⟩)
    · intro idx x y hxy_ne hEdge hNotBdry
      apply hUniqIdx₂ idx (fun r => zhFlagHasUndirEdge r.2.2.2 x y)
      have hr₁_mem : items[idx.val]'idx.isLt ∈ items := List.getElem_mem idx.isLt
      rw [hMemItems] at hr₁_mem
      rcases hr₁_mem with ⟨t₁, ht₁, hu_t1, hside, w, hw_t1, hw_ne_u, hw_notD,
        x₀, hx₀_t1, hx₀_ne_u, hx₀_ne_w, hr₁_eq⟩
      rw [hr₁_eq] at hEdge ⊢
      let s₂ : Finset (Fin K₁.n) := {u, w, x₀}
      let b₁ := simpBarycenter K₁.n {u, w}
      let b₂ := simpBarycenter K₁.n s₂
      let b₃ := simpBarycenter K₁.n (tetFinset t₁)
      have hc2 : ({u, w} : Finset (Fin K₁.n)).card = 2 :=
        Finset.card_eq_two.mpr ⟨u, w, hw_ne_u.symm, rfl⟩
      have hc3 : s₂.card = 3 :=
        Finset.card_eq_three.mpr ⟨u, w, x₀, hw_ne_u.symm, hx₀_ne_u.symm, hx₀_ne_w.symm, rfl⟩
      have hc3_raw : ({u, w, x₀} : Finset (Fin K₁.n)).card = 3 := hc3
      have hc4 : (tetFinset t₁).card = 4 := hCard4 t₁ ht₁
      have hs₂_sub : s₂ ⊆ tetFinset t₁ := by
        intro z hz
        simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hNotSub : ¬ (tetFinset t₁ ⊆ s₂) := by
        intro hSub; have := Finset.card_le_card hSub; omega
      obtain ⟨y₀, hy₀_t1, hy₀_not_s₂⟩ := Finset.not_subset.mp hNotSub
      simp only [s₂, Finset.mem_insert, Finset.mem_singleton, not_or] at hy₀_not_s₂
      rcases hy₀_not_s₂ with ⟨hy₀_ne_u, hy₀_ne_w, hy₀_ne_x₀⟩
      have hTetEq4 : tetFinset t₁ = {u, w, x₀, y₀} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        · rw [hc4]
          have hc_4 : ({u, w, x₀, y₀} : Finset (Fin K₁.n)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hw_ne_u.symm, hx₀_ne_u.symm, Ne.symm hy₀_ne_u]),
                Finset.card_insert_of_notMem (by simp [hx₀_ne_w.symm, Ne.symm hy₀_ne_w]),
                Finset.card_insert_of_notMem (by simp [Ne.symm hy₀_ne_x₀]),
                Finset.card_singleton]
          omega
      have hEdgeSetCongr : ∀ (T : (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ))
          {p₁ q₁ p₂ q₂ : Fin K₁.n → ℝ},
          ({p₁, q₁} : Set (Fin K₁.n → ℝ)) = {p₂, q₂} →
          (zhFlagHasUndirEdge T p₁ q₁ ↔ zhFlagHasUndirEdge T p₂ q₂) := by
        intro T p₁ q₁ p₂ q₂ hPair
        unfold zhFlagHasUndirEdge
        rw [hPair]
      dsimp only [mkItem] at hEdge
      rw [hOrientEdge] at hEdge
      rcases hEdge with h_b1b2 | h_b2b3 | h_b1b3
      · have hNotBdryFace : ¬ K₁.isBdryFace s₂ := by
          intro hBdry_s₂
          have hP : P_bdry := by
            by_contra hnP
            exact hNoBdry hnP ⟨s₂, hBdry_s₂, by simp [s₂]⟩
          have hBC_eq : bdryChain = zhrc_buildBdryChain u vs := if_pos hP
          obtain ⟨s_first, s_last, hWalk⟩ := hWalkEx hP
          rcases hWalk with ⟨hvs3, _, _, hvs0D, hvsLD, _, _, _, hWalkExh⟩
          obtain ⟨r_idx, hr_idx, hs₂_eq⟩ :=
            hWalkExh s₂ t₁ ht₁ hBdry_s₂ (by simp [s₂]) hs₂_sub hside
          have hw_mem_vs : w ∈ ({u, vs[r_idx]'(by omega), vs[r_idx + 1]'hr_idx} : Finset (Fin K₁.n)) := by
            rw [← hs₂_eq]; simp [s₂]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem_vs
          rcases hw_mem_vs with hwu | hwr | hwr1
          · exact hw_ne_u hwu
          · have hr_ne0 : r_idx ≠ 0 := by
              intro hr0; subst hr0; rw [hwr] at hw_notD; exact hw_notD (hvs0D (by omega))
            let m := r_idx - 1
            have hm : m < vs.length - 2 := by omega
            let e₀ : Finset (Fin K₁.n) × Finset (Fin K₁.n) :=
              ({u, vs[m + 1]'(by omega)}, {u, vs[m + 1]'(by omega), vs[m + 2]'(by omega)})
            have he₀_full : e₀ ∈ fullBdry := by
              dsimp only [fullBdry]
              refine List.mem_append_right _ ?_
              rw [hBC_eq]; exact (hEmitMem m hm).2
            rcases List.mem_iff_getElem.mp he₀_full with ⟨k₀, hk₀, hk₀_eq⟩
            have hm1 : vs[m + 1]'(by omega) = vs[r_idx]'(by omega) := by congr 1; omega
            have hm2 : vs[m + 2]'(by omega) = vs[r_idx + 1]'hr_idx := by congr 1; omega
            have he₀_1 : e₀.1 = {u, w} := by dsimp only [e₀]; rw [hm1, ← hwr]
            have he₀_2 : e₀.2 = s₂ := by dsimp only [e₀]; rw [hm1, hm2, ← hs₂_eq]
            apply hNotBdry
            refine ⟨⟨k₀, hk₀⟩, ?_⟩
            dsimp only
            rw [hk₀_eq, he₀_1, he₀_2, h_b1b2]
          · have hr1_neL : r_idx + 1 ≠ vs.length - 1 := by
              intro hrL
              have hD := hvsLD (by omega)
              have heq_v : vs[r_idx + 1]'hr_idx = vs[vs.length - 1]'(by omega) := by congr 1
              rw [hwr1, heq_v] at hw_notD
              exact hw_notD hD
            let m := r_idx
            have hm : m < vs.length - 2 := by omega
            let e₀ : Finset (Fin K₁.n) × Finset (Fin K₁.n) :=
              ({u, vs[m]'(by omega), vs[m + 1]'(by omega)}, {u, vs[m + 1]'(by omega)})
            have he₀_full : e₀ ∈ fullBdry := by
              dsimp only [fullBdry]
              refine List.mem_append_right _ ?_
              rw [hBC_eq]; exact (hEmitMem m hm).1
            rcases List.mem_iff_getElem.mp he₀_full with ⟨k₀, hk₀, hk₀_eq⟩
            have he₀_1 : e₀.1 = s₂ := by dsimp only [e₀]; exact hs₂_eq.symm
            have he₀_2 : e₀.2 = {u, w} := by dsimp only [e₀]; rw [← hwr1]
            apply hNotBdry
            refine ⟨⟨k₀, hk₀⟩, ?_⟩
            dsimp only
            rw [hk₀_eq, he₀_1, he₀_2, h_b1b2, Set.pair_comm]
        have hs₂_simp : K₁.isSimplexOf s₂ := ⟨⟨u, by simp [s₂]⟩, t₁, ht₁, hs₂_sub⟩
        have hLen2 : (K₁.tets.filter (fun t => decide (s₂ ⊆ tetFinset t))).length = 2 := by
          rcases hFaceMult s₂ hc3 hs₂_simp with h1 | h2
          · exfalso; exact hNotBdryFace ⟨hc3, h1⟩
          · exact h2
        have hFiltNodup : (K₁.tets.filter (fun t => decide (s₂ ⊆ tetFinset t))).Nodup :=
          List.Nodup.filter _ hTetsNodup
        obtain ⟨t_a, t_b, hFiltEq⟩ := List.length_eq_two.mp hLen2
        rw [hFiltEq] at hFiltNodup
        have hta_ne_tb : t_a ≠ t_b := by simpa using hFiltNodup
        have ht₁_in_ab : t₁ = t_a ∨ t₁ = t_b := by
          have hmem : t₁ ∈ ([t_a, t_b] : List _) := by
            rw [← hFiltEq]; exact List.mem_filter.mpr ⟨ht₁, decide_eq_true hs₂_sub⟩
          simpa using hmem
        let t₂ := if t₁ = t_a then t_b else t_a
        have ht₂_in_ab : t₂ ∈ ([t_a, t_b] : List _) := by
          dsimp only [t₂]; split_ifs <;> simp
        have ht₂_filt : t₂ ∈ K₁.tets.filter (fun t => decide (s₂ ⊆ tetFinset t)) := by
          rwa [hFiltEq]
        rcases List.mem_filter.mp ht₂_filt with ⟨ht₂, hs₂_sub_t2⟩
        simp only [decide_eq_true_eq] at hs₂_sub_t2
        have ht₂_ne_t1 : t₂ ≠ t₁ := by
          dsimp only [t₂]
          rcases ht₁_in_ab with rfl | rfl
          · simp [hta_ne_tb.symm]
          · simp [if_neg hta_ne_tb.symm, hta_ne_tb]
        have hu_t2 : u ∈ tetFinset t₂ := hs₂_sub_t2 (by simp [s₂])
        have hw_t2 : w ∈ tetFinset t₂ := hs₂_sub_t2 (by simp [s₂])
        have hx₀_t2 : x₀ ∈ tetFinset t₂ := hs₂_sub_t2 (by simp [s₂])
        have hside_t2 : sideOfTet t₂ = b := by
          rw [← hside]
          exact (hSideCoh t₁ ht₁ t₂ ht₂ hu_t1 hu_t2 w hw_notD hw_t1 hw_t2).symm
        refine ⟨mkItem t₂ w x₀, ⟨?_, ?_, ?_⟩, ?_⟩
        · rw [hMemItems]
          exact ⟨t₂, ht₂, hu_t2, hside_t2, w, hw_t2, hw_ne_u, hw_notD,
            x₀, hx₀_t2, hx₀_ne_u, hx₀_ne_w, rfl⟩
        · intro hEq; exact ht₂_ne_t1 (congrArg (fun q => q.2.2.1) hEq)
        · rw [hEdgeSetCongr _ h_b1b2,
            hItemEdgeIff ht₂ hw_ne_u hx₀_ne_u hx₀_ne_w ⟨u, by simp⟩ ⟨u, by simp [s₂]⟩]
          left; rfl
        · rintro r' ⟨hr'_mem, hr'_ne, hr'_edge⟩
          rw [hMemItems] at hr'_mem
          rcases hr'_mem with ⟨t'₁, ht'₁, hu_t'1, hside', w', hw'_t'1, hw'_ne_u, hw'_notD,
            x', hx'_t'1, hx'_ne_u, hx'_ne_w', rfl⟩
          rw [hEdgeSetCongr _ h_b1b2,
            hItemEdgeIff ht'₁ hw'_ne_u hx'_ne_u hx'_ne_w' ⟨u, by simp⟩ ⟨u, by simp [s₂]⟩] at hr'_edge
          have hc2' : ({u, w'} : Finset (Fin K₁.n)).card = 2 :=
            Finset.card_eq_two.mpr ⟨u, w', hw'_ne_u.symm, rfl⟩
          have hc3' : ({u, w', x'} : Finset (Fin K₁.n)).card = 3 :=
            Finset.card_eq_three.mpr ⟨u, w', x', hw'_ne_u.symm, hx'_ne_u.symm, hx'_ne_w'.symm, rfl⟩
          have hc4' : (tetFinset t'₁).card = 4 := hCard4 t'₁ ht'₁
          rcases hr'_edge with h23 | h34 | h24
          · rcases Set.pair_eq_pair_iff.mp h23 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hw'_mem : w' ∈ ({u, w} : Finset (Fin K₁.n)) := by rw [h1]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw'_mem
              have hw'_eq : w' = w := by
                rcases hw'_mem with hw1 | hw2
                · exact absurd hw1 hw'_ne_u
                · exact hw2
              have hx'_mem : x' ∈ s₂ := by change x' ∈ {u, w, x₀}; rw [h2]; simp
              simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hx'_mem
              have hx'_eq : x' = x₀ := by
                rcases hx'_mem with hx1 | hx2 | hx3
                · exact absurd hx1 hx'_ne_u
                · exact absurd (hx2.trans hw'_eq.symm) hx'_ne_w'
                · exact hx3
              have hs₂_sub' : s₂ ⊆ tetFinset t'₁ := by
                change {u, w, x₀} ⊆ tetFinset t'₁
                rw [h2]
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;> assumption
              have ht'1_ab : t'₁ ∈ ([t_a, t_b] : List _) := by
                rw [← hFiltEq]; exact List.mem_filter.mpr ⟨ht'₁, decide_eq_true hs₂_sub'⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'1_ab
              have ht'1_ne_t1 : t'₁ ≠ t₁ := fun h => hr'_ne (by
                show mkItem t'₁ w' x' = mkItem t₁ w x₀
                rw [h, hw'_eq, hx'_eq])
              have ht'1_eq_t2 : t'₁ = t₂ := by
                dsimp only [t₂]
                rcases ht₁_in_ab with ht1a | ht1b <;> rcases ht'1_ab with ht'a | ht'b
                · exact absurd (ht'a.trans ht1a.symm) ht'1_ne_t1
                · simp [ht1a, ht'b]
                · rw [ht1b, if_neg hta_ne_tb.symm, ht'a]
                · exact absurd (ht'b.trans ht1b.symm) ht'1_ne_t1
              show mkItem t'₁ w' x' = mkItem t₂ w x₀
              rw [ht'1_eq_t2, hw'_eq, hx'_eq]
            · have := congrArg Finset.card h1; omega
          · rcases Set.pair_eq_pair_iff.mp h34 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have := congrArg Finset.card h1; omega
            · have := congrArg Finset.card h1; omega
          · rcases Set.pair_eq_pair_iff.mp h24 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have := congrArg Finset.card h2; omega
            · have := congrArg Finset.card h1; omega
      · have hx₀_notD : x₀ ∉ DVerts := by
          intro hx₀_D
          obtain ⟨e₀, he₀_rim, hPairE⟩ :=
            hCollarBwd t₁ ht₁ hside hu_t1 x₀ hx₀_t1 hx₀_D hx₀_ne_u w hw_t1 hw_notD
          have he₀_full : e₀ ∈ fullBdry := List.mem_append_left _ he₀_rim
          rcases List.mem_iff_getElem.mp he₀_full with ⟨k₀, hk₀, hk₀_eq⟩
          have huxw : ({u, x₀, w} : Finset (Fin K₁.n)) = s₂ := by
            ext z; simp only [s₂, Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [huxw] at hPairE
          have he₀_ne : e₀.1.Nonempty ∧ e₀.2.Nonempty := by
            rcases Set.pair_eq_pair_iff.mp hPairE with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨Finset.card_pos.mp (by rw [h1, hc3]; omega),
                Finset.card_pos.mp (by rw [h2, hc4]; omega)⟩
            · exact ⟨Finset.card_pos.mp (by rw [h1, hc4]; omega),
                Finset.card_pos.mp (by rw [h2, hc3]; omega)⟩
          apply hNotBdry
          refine ⟨⟨k₀, hk₀⟩, ?_⟩
          dsimp only
          rw [hk₀_eq, h_b2b3]
          symm
          exact (hBaryPairEq he₀_ne.1 he₀_ne.2 ⟨u, by simp [s₂]⟩
            (Finset.card_pos.mp (by rw [hc4]; omega))).mpr hPairE
        have huxw : ({u, x₀, w} : Finset (Fin K₁.n)) = s₂ := by
          ext z; simp only [s₂, Finset.mem_insert, Finset.mem_singleton]; tauto
        refine ⟨mkItem t₁ x₀ w, ⟨?_, ?_, ?_⟩, ?_⟩
        · rw [hMemItems]
          exact ⟨t₁, ht₁, hu_t1, hside, x₀, hx₀_t1, hx₀_ne_u, hx₀_notD,
            w, hw_t1, hw_ne_u, hx₀_ne_w.symm, rfl⟩
        · intro hEq; exact hx₀_ne_w (congrArg Prod.fst hEq)
        · rw [hEdgeSetCongr _ h_b2b3,
            hItemEdgeIff ht₁ hx₀_ne_u hw_ne_u hx₀_ne_w.symm ⟨u, by simp [s₂]⟩
              (Finset.card_pos.mp (by rw [hc4]; omega))]
          right; left; rw [huxw]
        · rintro r' ⟨hr'_mem, hr'_ne, hr'_edge⟩
          rw [hMemItems] at hr'_mem
          rcases hr'_mem with ⟨t'₁, ht'₁, hu_t'1, hside', w', hw'_t'1, hw'_ne_u, hw'_notD,
            x', hx'_t'1, hx'_ne_u, hx'_ne_w', rfl⟩
          rw [hEdgeSetCongr _ h_b2b3,
            hItemEdgeIff ht'₁ hw'_ne_u hx'_ne_u hx'_ne_w' ⟨u, by simp [s₂]⟩
              (Finset.card_pos.mp (by rw [hc4]; omega))] at hr'_edge
          have hc2' : ({u, w'} : Finset (Fin K₁.n)).card = 2 :=
            Finset.card_eq_two.mpr ⟨u, w', hw'_ne_u.symm, rfl⟩
          have hc3' : ({u, w', x'} : Finset (Fin K₁.n)).card = 3 :=
            Finset.card_eq_three.mpr ⟨u, w', x', hw'_ne_u.symm, hx'_ne_u.symm, hx'_ne_w'.symm, rfl⟩
          have hc4' : (tetFinset t'₁).card = 4 := hCard4 t'₁ ht'₁
          rcases hr'_edge with h23 | h34 | h24
          · rcases Set.pair_eq_pair_iff.mp h23 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have := congrArg Finset.card h2; omega
            · have := congrArg Finset.card h2; omega
          · rcases Set.pair_eq_pair_iff.mp h34 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have ht_eq : t'₁ = t₁ := hTetInj ht'₁ ht₁ h2.symm
              have hw'_mem : w' ∈ s₂ := by change w' ∈ {u, w, x₀}; rw [h1]; simp
              simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hw'_mem
              have hx'_mem : x' ∈ s₂ := by change x' ∈ {u, w, x₀}; rw [h1]; simp
              simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hx'_mem
              rcases hw'_mem with hw1 | hw2 | hw3
              · exact absurd hw1 hw'_ne_u
              · rcases hx'_mem with hx1 | hx2 | hx3
                · exact absurd hx1 hx'_ne_u
                · exact absurd (hx2.trans hw2.symm) hx'_ne_w'
                · exfalso; apply hr'_ne
                  show mkItem t'₁ w' x' = mkItem t₁ w x₀
                  rw [ht_eq, hw2, hx3]
              · rcases hx'_mem with hx1 | hx2 | hx3
                · exact absurd hx1 hx'_ne_u
                · show mkItem t'₁ w' x' = mkItem t₁ x₀ w
                  rw [ht_eq, hw3, hx2]
                · exact absurd (hx3.trans hw3.symm) hx'_ne_w'
            · have := congrArg Finset.card h1; omega
          · rcases Set.pair_eq_pair_iff.mp h24 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have := congrArg Finset.card h1; omega
            · have := congrArg Finset.card h2; omega
      · refine ⟨mkItem t₁ w y₀, ⟨?_, ?_, ?_⟩, ?_⟩
        · rw [hMemItems]
          exact ⟨t₁, ht₁, hu_t1, hside, w, hw_t1, hw_ne_u, hw_notD,
            y₀, hy₀_t1, hy₀_ne_u, hy₀_ne_w, rfl⟩
        · intro hEq
          have hSet : ({u, w, y₀} : Finset (Fin K₁.n)) = s₂ := congrArg (fun q => q.2.1) hEq
          have hmem : y₀ ∈ s₂ := by rw [← hSet]; simp
          simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact hy₀_ne_u rfl
          · exact hy₀_ne_w rfl
          · exact hy₀_ne_x₀ rfl
        · rw [hEdgeSetCongr _ h_b1b3,
            hItemEdgeIff ht₁ hw_ne_u hy₀_ne_u hy₀_ne_w ⟨u, by simp⟩
              (Finset.card_pos.mp (by rw [hc4]; omega))]
          right; right; rfl
        · rintro r' ⟨hr'_mem, hr'_ne, hr'_edge⟩
          rw [hMemItems] at hr'_mem
          rcases hr'_mem with ⟨t'₁, ht'₁, hu_t'1, hside', w', hw'_t'1, hw'_ne_u, hw'_notD,
            x', hx'_t'1, hx'_ne_u, hx'_ne_w', rfl⟩
          rw [hEdgeSetCongr _ h_b1b3,
            hItemEdgeIff ht'₁ hw'_ne_u hx'_ne_u hx'_ne_w' ⟨u, by simp⟩
              (Finset.card_pos.mp (by rw [hc4]; omega))] at hr'_edge
          have hc2' : ({u, w'} : Finset (Fin K₁.n)).card = 2 :=
            Finset.card_eq_two.mpr ⟨u, w', hw'_ne_u.symm, rfl⟩
          have hc3' : ({u, w', x'} : Finset (Fin K₁.n)).card = 3 :=
            Finset.card_eq_three.mpr ⟨u, w', x', hw'_ne_u.symm, hx'_ne_u.symm, hx'_ne_w'.symm, rfl⟩
          have hc4' : (tetFinset t'₁).card = 4 := hCard4 t'₁ ht'₁
          rcases hr'_edge with h23 | h34 | h24
          · rcases Set.pair_eq_pair_iff.mp h23 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have := congrArg Finset.card h2; omega
            · have := congrArg Finset.card h1; omega
          · rcases Set.pair_eq_pair_iff.mp h34 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have := congrArg Finset.card h1; omega
            · have := congrArg Finset.card h2; omega
          · rcases Set.pair_eq_pair_iff.mp h24 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have ht_eq : t'₁ = t₁ := hTetInj ht'₁ ht₁ h2.symm
              have hw'_mem : w' ∈ ({u, w} : Finset (Fin K₁.n)) := by rw [h1]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw'_mem
              have hw'_eq : w' = w := by
                rcases hw'_mem with hw1 | hw2
                · exact absurd hw1 hw'_ne_u
                · exact hw2
              rw [ht_eq, hTetEq4] at hx'_t'1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx'_t'1
              rcases hx'_t'1 with hx1 | hx2 | hx3 | hx4
              · exact absurd hx1 hx'_ne_u
              · exact absurd (hx2.trans hw'_eq.symm) hx'_ne_w'
              · exfalso; apply hr'_ne
                show mkItem t'₁ w' x' = mkItem t₁ w x₀
                rw [ht_eq, hw'_eq, hx3]
              · show mkItem t'₁ w' x' = mkItem t₁ w y₀
                rw [ht_eq, hw'_eq, hx4]
            · have := congrArg Finset.card h1; omega
  have hs5_lem :
      ∀ (N_base : ℕ) (K₁ : ZHLoopMan3 N_base) (DVerts : Finset (Fin K₁.n))
        (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
        (u : Fin K₁.n) (b : Bool) (vs : List (Fin K₁.n)) (P_bdry : Prop),
        u ∈ DVerts →
        (∀ t₁ ∈ K₁.tets, (tetFinset t₁).card = 4) →
        (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
          u ∈ tetFinset t₁ → u ∈ tetFinset t₂ →
          ∀ w : Fin K₁.n, w ∉ DVerts → w ∈ tetFinset t₁ → w ∈ tetFinset t₂ →
            sideOfTet t₁ = sideOfTet t₂) →
        (¬ P_bdry → ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f) →
        (P_bdry → ∃ s_first s_last : Finset (Fin K₁.n),
          ZHRC_ValidBdryArcWalk K₁ DVerts sideOfTet s_first s_last u b vs) →
        let items := zhrc_buildResFlags K₁ DVerts sideOfTet u b
        let bdryChain :=
          @ite _ P_bdry (Classical.propDecidable _) (zhrc_buildBdryChain u vs) []
        let R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ items, zhFlagTriHull r.2.2.2
        ∀ z ∈ R_car,
          z ∈ K₁.bdryCarrier ↔
            ∃ e ∈ bdryChain, z ∈ segment ℝ (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2) := by
    intro N_base K₁ DVerts sideOfTet u b vs P_bdry hu hCard4 hSideCoh hNoBdry hWalkEx
      items bdryChain R_car z hz_R
    have hBaryMemSimplex : ∀ {s' S : Finset (Fin K₁.n)}, s'.Nonempty → s' ⊆ S →
        simpBarycenter K₁.n s' ∈ simplexCarrier K₁.n S := by
      intro s' S hs' hs'_sub
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [simpBarycenter]
        split_ifs
        · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
        · exact le_rfl
      · have hcard_pos : (0 : ℝ) < (s'.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr hs')
        simp only [simpBarycenter, Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
        exact mul_one_div_cancel (ne_of_gt hcard_pos)
      · intro i hiS
        have hnis : i ∉ s' := fun his => hiS (hs'_sub his)
        simp [simpBarycenter, hnis]
    have hConvSimplex : ∀ S : Finset (Fin K₁.n), Convex ℝ (simplexCarrier K₁.n S) := by
      intro S x hx y hy a c ha hc hac
      rcases hx with ⟨hx0, hx1, hxs⟩
      rcases hy with ⟨hy0, hy1, hys⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hc (hy0 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx1, hy1, mul_one, hac]
      · intro i hiS
        simp [hxs i hiS, hys i hiS]
    have hEmitMem : ∀ (m : ℕ) (hm : m < vs.length - 2),
        (({u, vs[m]'(by omega), vs[m + 1]'(by omega)} : Finset (Fin K₁.n)),
         ({u, vs[m + 1]'(by omega)} : Finset (Fin K₁.n))) ∈ zhrc_buildBdryChain u vs ∧
        (({u, vs[m + 1]'(by omega)} : Finset (Fin K₁.n)),
         ({u, vs[m + 1]'(by omega), vs[m + 2]'(by omega)} : Finset (Fin K₁.n))) ∈
          zhrc_buildBdryChain u vs := by
      intro m hm
      unfold zhrc_buildBdryChain
      constructor
      · exact List.mem_flatMap.mpr ⟨⟨m, hm⟩, List.mem_finRange _, by simp⟩
      · exact List.mem_flatMap.mpr ⟨⟨m, hm⟩, List.mem_finRange _, by simp⟩
    constructor
    · intro hz_bdry
      rcases Set.mem_iUnion₂.mp hz_R with ⟨r₀, hr₀_mem, hz_hull⟩
      dsimp only [items] at hr₀_mem
      unfold zhrc_buildResFlags at hr₀_mem
      rw [if_pos hu] at hr₀_mem
      rcases List.mem_flatMap.mp hr₀_mem with ⟨t₁, ht₁_lk, hr₀_w⟩
      rcases List.mem_filter.mp ht₁_lk with ⟨ht₁_tets, ht₁_cond⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht₁_cond
      rcases ht₁_cond with ⟨hu_t1, hside_t1⟩
      rcases List.mem_flatMap.mp hr₀_w with ⟨w, hw_mem, hr₀_x⟩
      rcases List.mem_filter.mp hw_mem with ⟨_, hw_cond⟩
      simp only [decide_eq_true_eq] at hw_cond
      rcases hw_cond with ⟨hw_t1, hw_ne_u, hw_notD⟩
      rcases List.mem_map.mp hr₀_x with ⟨x₀, hx₀_mem, hr₀_eq⟩
      rcases List.mem_filter.mp hx₀_mem with ⟨_, hx₀_cond⟩
      simp only [decide_eq_true_eq] at hx₀_cond
      rcases hx₀_cond with ⟨hx₀_t1, hx₀_ne_u, hx₀_ne_w⟩
      let s₂ : Finset (Fin K₁.n) := {u, w, x₀}
      let b₁ := simpBarycenter K₁.n {u, w}
      let b₂ := simpBarycenter K₁.n s₂
      let b₃ := simpBarycenter K₁.n (tetFinset t₁)
      have hr₀_tri : r₀.2.2.2 = zhrc_orientFlagTri K₁ u b₁ b₂ b₃ := by
        rw [← hr₀_eq]
      have hVertsEq : zhFlagTriVerts r₀.2.2.2 = ({b₁, b₂, b₃} : Set (Fin K₁.n → ℝ)) := by
        rw [hr₀_tri]
        unfold zhrc_orientFlagTri zhFlagTriVerts
        split_ifs
        · rfl
        · ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hTriBary : z ∈ {q : Fin K₁.n → ℝ | ∃ lam1 lam2 lam3 : ℝ,
          0 ≤ lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ lam3 ∧ lam1 + lam2 + lam3 = 1 ∧
          q = lam1 • b₁ + lam2 • b₂ + lam3 • b₃} := by
        unfold zhFlagTriHull at hz_hull
        rw [hVertsEq] at hz_hull
        refine convexHull_min ?_ ?_ hz_hull
        · intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl
          · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
          · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
          · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
        · rintro q₁ ⟨μ₁, μ₂, μ₃, hμ₁, hμ₂, hμ₃, hμs, rfl⟩
            q₂ ⟨ν₁, ν₂, ν₃, hν₁, hν₂, hν₃, hνs, rfl⟩ a c ha hc hac
          refine ⟨a * μ₁ + c * ν₁, a * μ₂ + c * ν₂, a * μ₃ + c * ν₃,
            by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      rcases hTriBary with ⟨lam1, lam2, lam3, hlam1, hlam2, hlam3, hlam_sum, hz_eq⟩
      rcases hz_bdry with ⟨f_b, hBdry_fb, ⟨hz_nonneg, hz_sum1, hz_supp⟩⟩
      have hc_uw : ({u, w} : Finset (Fin K₁.n)).card = 2 :=
        Finset.card_eq_two.mpr ⟨u, w, hw_ne_u.symm, rfl⟩
      have hc_s₂ : s₂.card = 3 :=
        Finset.card_eq_three.mpr ⟨u, w, x₀, hw_ne_u.symm, hx₀_ne_u.symm, hx₀_ne_w.symm, rfl⟩
      have hc_t1 : (tetFinset t₁).card = 4 := hCard4 t₁ ht₁_tets
      have hb₁_nonneg : ∀ i : Fin K₁.n, 0 ≤ b₁ i :=
        (hBaryMemSimplex ⟨u, by simp⟩ (Finset.Subset.refl _)).1
      have hb₂_nonneg : ∀ i : Fin K₁.n, 0 ≤ b₂ i :=
        (hBaryMemSimplex ⟨u, by simp [s₂]⟩ (Finset.Subset.refl _)).1
      have hzu_pos : 0 < z u := by
        have h1 : b₁ u = 1 / 2 := by simp [b₁, simpBarycenter, hc_uw]
        have h2 : b₂ u = 1 / 3 := by simp [b₂, s₂, simpBarycenter, hc_s₂]
        have h3 : b₃ u = 1 / 4 := by simp [b₃, simpBarycenter, hu_t1, hc_t1]
        have hzu : z u = lam1 * (1 / 2) + lam2 * (1 / 3) + lam3 * (1 / 4) := by
          rw [hz_eq]; simp [h1, h2, h3]
        linarith
      have hzw_pos : 0 < z w := by
        have h1 : b₁ w = 1 / 2 := by simp [b₁, simpBarycenter, hc_uw]
        have h2 : b₂ w = 1 / 3 := by simp [b₂, s₂, simpBarycenter, hc_s₂]
        have h3 : b₃ w = 1 / 4 := by simp [b₃, simpBarycenter, hw_t1, hc_t1]
        have hzw : z w = lam1 * (1 / 2) + lam2 * (1 / 3) + lam3 * (1 / 4) := by
          rw [hz_eq]; simp [h1, h2, h3]
        linarith
      have hu_fb : u ∈ f_b := by
        by_contra hni; linarith [hz_supp u hni]
      have hw_fb : w ∈ f_b := by
        by_contra hni; linarith [hz_supp w hni]
      have hP : P_bdry := by
        by_contra hnP
        exact hNoBdry hnP ⟨f_b, hBdry_fb, hu_fb⟩
      have hBC_eq : bdryChain = zhrc_buildBdryChain u vs := if_pos hP
      obtain ⟨s_first, s_last, hWalk⟩ := hWalkEx hP
      rcases hWalk with ⟨hvs3, hvsNodup, hvsNeU, hvs0D, hvsLD, hvsNotD, _, hWalkBdry, hWalkExh⟩
      have hlam3_zero : lam3 = 0 := by
        rcases eq_or_lt_of_le hlam3 with h0 | hpos
        · exact h0.symm
        · exfalso
          have hSub : tetFinset t₁ ⊆ f_b := by
            intro i hi
            have h3 : b₃ i = 1 / 4 := by simp [b₃, simpBarycenter, hi, hc_t1]
            have hzi : z i = lam1 * b₁ i + lam2 * b₂ i + lam3 * (1 / 4) := by
              rw [hz_eq]; simp [h3]
            have h10 := hb₁_nonneg i
            have h20 := hb₂_nonneg i
            have hzi_pos : 0 < z i := by nlinarith
            by_contra hni; linarith [hz_supp i hni]
          have hle := Finset.card_le_card hSub
          have hfb3 := hBdry_fb.1
          omega
      have hlam12 : lam1 + lam2 = 1 := by linarith
      have hz_eq2 : z = lam1 • b₁ + lam2 • b₂ := by
        rw [hz_eq, hlam3_zero, zero_smul, add_zero]
      rcases eq_or_lt_of_le hlam2 with hlam2_zero | hlam2_pos
      · have hlam20 : lam2 = 0 := hlam2_zero.symm
        have hlam11 : lam1 = 1 := by linarith
        have hz_b1 : z = b₁ := by rw [hz_eq2, hlam11, hlam20, one_smul, zero_smul, add_zero]
        rcases List.length_eq_one_iff.mp hBdry_fb.2 with ⟨t_b, ht_b_filt⟩
        have ht_b_mem_filt : t_b ∈ K₁.tets.filter (fun t => decide (f_b ⊆ tetFinset t)) := by
          rw [ht_b_filt]; simp
        rcases List.mem_filter.mp ht_b_mem_filt with ⟨ht_b_tets, hfb_sub_tb⟩
        simp only [decide_eq_true_eq] at hfb_sub_tb
        have hside_tb : sideOfTet t_b = b := by
          rw [← hside_t1]
          exact (hSideCoh t₁ ht₁_tets t_b ht_b_tets hu_t1 (hfb_sub_tb hu_fb)
            w hw_notD hw_t1 (hfb_sub_tb hw_fb)).symm
        obtain ⟨r_idx, hr_idx, hfb_eq⟩ :=
          hWalkExh f_b t_b ht_b_tets hBdry_fb hu_fb hfb_sub_tb hside_tb
        have hw_mem_vs : w ∈ ({u, vs[r_idx]'(by omega), vs[r_idx + 1]'hr_idx} : Finset (Fin K₁.n)) := by
          rwa [← hfb_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem_vs
        have hq_ex : ∃ (q : ℕ) (hq : q + 1 < vs.length), 0 < q ∧ w = vs[q]'(by omega) := by
          rcases hw_mem_vs with hwu | hwr | hwr1
          · exact absurd hwu hw_ne_u
          · have hr_ne0 : r_idx ≠ 0 := by
              intro hr0
              subst hr0
              rw [hwr] at hw_notD
              exact hw_notD (hvs0D (by omega))
            exact ⟨r_idx, hr_idx, by omega, hwr⟩
          · have hr1_neL : r_idx + 1 ≠ vs.length - 1 := by
              intro hrL
              have hD := hvsLD (by omega)
              have heq_v : vs[r_idx + 1]'hr_idx = vs[vs.length - 1]'(by omega) := by
                congr 1
              rw [hwr1, heq_v] at hw_notD
              exact hw_notD hD
            exact ⟨r_idx + 1, by omega, by omega, hwr1⟩
        obtain ⟨q, hq_lt, hq_pos, hw_eq_q⟩ := hq_ex
        let m := q - 1
        have hm : m < vs.length - 2 := by omega
        let e₀ : Finset (Fin K₁.n) × Finset (Fin K₁.n) :=
          ({u, vs[m]'(by omega), vs[m + 1]'(by omega)}, {u, vs[m + 1]'(by omega)})
        have he₀_mem : e₀ ∈ bdryChain := by
          rw [hBC_eq]; exact (hEmitMem m hm).1
        have he₀_2 : e₀.2 = {u, w} := by
          dsimp only [e₀]
          have hvq : vs[m + 1]'(by omega) = w := by
            rw [hw_eq_q]; congr 1; omega
          rw [hvq]
        refine ⟨e₀, he₀_mem, ?_⟩
        rw [hz_b1, show b₁ = simpBarycenter K₁.n {u, w} from rfl, ← he₀_2]
        exact right_mem_segment ℝ _ _
      · have hs₂_sub_fb : s₂ ⊆ f_b := by
          intro i hi
          have h2 : b₂ i = 1 / 3 := by simp [b₂, simpBarycenter, hi, hc_s₂]
          have hzi : z i = lam1 * b₁ i + lam2 * (1 / 3) := by
            rw [hz_eq2]; simp [h2]
          have h10 := hb₁_nonneg i
          have hzi_pos : 0 < z i := by nlinarith
          by_contra hni; linarith [hz_supp i hni]
        have hs₂_eq_fb : s₂ = f_b :=
          Finset.eq_of_subset_of_card_le hs₂_sub_fb (by rw [hBdry_fb.1, hc_s₂])
        have hBdry_s₂ : K₁.isBdryFace s₂ := by rwa [hs₂_eq_fb]
        have hs₂_sub_t1 : s₂ ⊆ tetFinset t₁ := by
          intro i hi
          simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> assumption
        obtain ⟨r_idx, hr_idx, hs₂_eq⟩ :=
          hWalkExh s₂ t₁ ht₁_tets hBdry_s₂ (by simp [s₂]) hs₂_sub_t1 hside_t1
        have hw_mem_vs : w ∈ ({u, vs[r_idx]'(by omega), vs[r_idx + 1]'hr_idx} : Finset (Fin K₁.n)) := by
          rw [← hs₂_eq]; simp [s₂]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem_vs
        rcases hw_mem_vs with hwu | hwr | hwr1
        · exact absurd hwu hw_ne_u
        · have hr_ne0 : r_idx ≠ 0 := by
            intro hr0; subst hr0; rw [hwr] at hw_notD; exact hw_notD (hvs0D (by omega))
          let m := r_idx - 1
          have hm : m < vs.length - 2 := by omega
          let e₀ : Finset (Fin K₁.n) × Finset (Fin K₁.n) :=
            ({u, vs[m + 1]'(by omega)}, {u, vs[m + 1]'(by omega), vs[m + 2]'(by omega)})
          have he₀_mem : e₀ ∈ bdryChain := by
            rw [hBC_eq]; exact (hEmitMem m hm).2
          have hm1 : vs[m + 1]'(by omega) = vs[r_idx]'(by omega) := by congr 1; omega
          have hm2 : vs[m + 2]'(by omega) = vs[r_idx + 1]'hr_idx := by congr 1; omega
          have he₀_1 : e₀.1 = {u, w} := by
            dsimp only [e₀]; rw [hm1, ← hwr]
          have he₀_2 : e₀.2 = s₂ := by
            dsimp only [e₀]; rw [hm1, hm2, ← hs₂_eq]
          refine ⟨e₀, he₀_mem, ?_⟩
          rw [he₀_1, he₀_2, segment_eq_image]
          refine ⟨lam2, ⟨le_of_lt hlam2_pos, by linarith⟩, ?_⟩
          dsimp only
          rw [hz_eq2, show 1 - lam2 = lam1 by linarith]
        · have hr1_neL : r_idx + 1 ≠ vs.length - 1 := by
            intro hrL
            have hD := hvsLD (by omega)
            have heq_v : vs[r_idx + 1]'hr_idx = vs[vs.length - 1]'(by omega) := by congr 1
            rw [hwr1, heq_v] at hw_notD
            exact hw_notD hD
          let m := r_idx
          have hm : m < vs.length - 2 := by omega
          let e₀ : Finset (Fin K₁.n) × Finset (Fin K₁.n) :=
            ({u, vs[m]'(by omega), vs[m + 1]'(by omega)}, {u, vs[m + 1]'(by omega)})
          have he₀_mem : e₀ ∈ bdryChain := by
            rw [hBC_eq]; exact (hEmitMem m hm).1
          have he₀_1 : e₀.1 = s₂ := by
            dsimp only [e₀]; exact hs₂_eq.symm
          have he₀_2 : e₀.2 = {u, w} := by
            dsimp only [e₀]; rw [← hwr1]
          refine ⟨e₀, he₀_mem, ?_⟩
          rw [he₀_1, he₀_2, segment_eq_image]
          refine ⟨lam1, ⟨hlam1, by linarith⟩, ?_⟩
          dsimp only
          rw [hz_eq2, show 1 - lam1 = lam2 by linarith, add_comm]
    · rintro ⟨e, he_mem, hz_seg⟩
      by_cases hP : P_bdry
      · have hBC_eq : bdryChain = zhrc_buildBdryChain u vs := if_pos hP
        rw [hBC_eq] at he_mem
        obtain ⟨s_first, s_last, hWalk⟩ := hWalkEx hP
        have hWalkBdry := hWalk.2.2.2.2.2.2.2.1
        unfold zhrc_buildBdryChain at he_mem
        rcases List.mem_flatMap.mp he_mem with ⟨m, _, he_pair⟩
        have hm := m.isLt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_pair
        rcases he_pair with rfl | rfl
        · let F_lo : Finset (Fin K₁.n) := {u, vs[m.val]'(by omega), vs[m.val + 1]'(by omega)}
          have hBdry_Flo : K₁.isBdryFace F_lo := (hWalkBdry m.val (by omega)).1
          have hSub2 : ({u, vs[m.val + 1]'(by omega)} : Finset (Fin K₁.n)) ⊆ F_lo := by
            intro i hi
            simp only [F_lo, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
            tauto
          exact ⟨F_lo, hBdry_Flo,
            (hConvSimplex F_lo).segment_subset
              (hBaryMemSimplex ⟨u, by simp [F_lo]⟩ (Finset.Subset.refl _))
              (hBaryMemSimplex ⟨u, by simp⟩ hSub2) hz_seg⟩
        · let F_hi : Finset (Fin K₁.n) := {u, vs[m.val + 1]'(by omega), vs[m.val + 2]'(by omega)}
          have hBdry_Fhi : K₁.isBdryFace F_hi := (hWalkBdry (m.val + 1) (by omega)).1
          have hSub1 : ({u, vs[m.val + 1]'(by omega)} : Finset (Fin K₁.n)) ⊆ F_hi := by
            intro i hi
            simp only [F_hi, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
            tauto
          exact ⟨F_hi, hBdry_Fhi,
            (hConvSimplex F_hi).segment_subset
              (hBaryMemSimplex ⟨u, by simp⟩ hSub1)
              (hBaryMemSimplex ⟨u, by simp [F_hi]⟩ (Finset.Subset.refl _)) hz_seg⟩
      · have hBC_eq : bdryChain = [] := if_neg hP
        rw [hBC_eq] at he_mem
        simp at he_mem
  
  intro N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData
    wallTris Ψ_wall rimSegs u b vs hConf hSide hWall hu hWalk_cond
    items bdryChain rimPairs fullBdry R_car
  rcases hConf with ⟨_, _, _, _, _, _, hTetNodup, hCard4, _, _, hFaceMult, _,
    hSqTri, _, hDVerts_iff, _, _, _, _, _, hBdryVert_iff, _, _, _⟩
  have hq_sq : qPos u ∈ closedSquare2 1 := by
    obtain ⟨τ, hτ_mem, hu_τ⟩ := (hDVerts_iff u).mp hu
    have hu_cases : u = τ.1 ∨ u = τ.2.1 ∨ u = τ.2.2 := by
      simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hu_τ
    rw [hSqTri.2.2]
    refine ⟨(qPos τ.1, qPos τ.2.1, qPos τ.2.2), List.mem_map.mpr ⟨τ, hτ_mem, rfl⟩, ?_⟩
    exact subset_convexHull ℝ _ (by rcases hu_cases with rfl | rfl | rfl <;> simp)
  have hmax_le : max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 := max_le hq_sq.1 hq_sq.2
  rcases hSide with ⟨_, hStarFans, hSideLink⟩
  have hSideCoh : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
      u ∈ tetFinset t₁ → u ∈ tetFinset t₂ →
      ∀ w : Fin K₁.n, w ∉ DVerts → w ∈ tetFinset t₁ → w ∈ tetFinset t₂ →
        sideOfTet t₁ = sideOfTet t₂ := (hSideLink u hu b).2.2.1
  have hzs_of_bdry : max (|(qPos u).1|) (|(qPos u).2|) = 1 → 2 ≤ (dStarVerts u).length :=
    fun hmax => ((hStarFans u hu).2.2.2.2 hmax).1
  rcases hWall u hu b with ⟨hWall_carr, _, _, _, _, hWall_aff, _, _, _, _,
    hrs_ne, hGamma_eq, _, _, _, hrs_chain, hrs_int, hrs_bdry, hrs_bij, hrs_seg⟩
  let z_b : ℝ := if b then 1 else -1
  have hConvCu : Convex ℝ {z : Fin K₁.n → ℝ | 0 < z u} := by
    intro z₁ hz₁ z₂ hz₂ a c ha hc hac
    change 0 < a * z₁ u + c * z₂ u
    change 0 < z₁ u at hz₁
    change 0 < z₂ u at hz₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hc1 : c = 1 := by linarith
      rw [zero_mul, zero_add, hc1, one_mul]; exact hz₂
    · have h1 : 0 < a * z₁ u := mul_pos ha_pos hz₁
      have h2 : 0 ≤ c * z₂ u := mul_nonneg hc (le_of_lt hz₂)
      linarith
  have hBaryPosU : ∀ {S : Finset (Fin K₁.n)}, u ∈ S → 0 < simpBarycenter K₁.n S u := by
    intro S huS
    have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, huS⟩)
    simp only [simpBarycenter, huS, ↓reduceIte]
    exact div_pos zero_lt_one hpos
  have hWallPosU : ∀ seg ∈ rimSegs u b, ∀ p ∈ segment ℝ seg.1 seg.2.1,
      0 < Ψ_wall u b (BraidClosure.mkR3 p.1 p.2 z_b) u := by
    intro seg hseg p hp
    let y₀ : R3 := BraidClosure.mkR3 p.1 p.2 z_b
    have hy₀_xy : (y₀ 0, y₀ 1) = p := by
      ext <;> simp [y₀, BraidClosure.mkR3]
    have hy₀_z : if b then 0 ≤ y₀ 2 ∧ y₀ 2 ≤ 1 else -1 ≤ y₀ 2 ∧ y₀ 2 ≤ 0 := by
      cases b <;> simp [y₀, z_b, BraidClosure.mkR3]
    have hy₀_wall : y₀ ∈ dualWall3D qPos dTris u b := by
      refine ⟨?_, hy₀_z⟩
      rw [hy₀_xy, hGamma_eq]
      exact Set.mem_iUnion₂.mpr ⟨seg, hseg, hp⟩
    rw [hWall_carr] at hy₀_wall
    rcases Set.mem_iUnion₂.mp hy₀_wall with ⟨F, hF, hy₀F⟩
    obtain ⟨v', s'₂, t'₁, _, _, _, _, huv'_s2, hs2'_t1, hImgSub⟩ := (hWall_aff F hF).2
    have hy₀_conv := hImgSub (Set.mem_image_of_mem (Ψ_wall u b) hy₀F)
    refine convexHull_min ?_ hConvCu hy₀_conv
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact hBaryPosU (by simp)
    · exact hBaryPosU (huv'_s2.1 (by simp))
    · exact hBaryPosU (hs2'_t1.1 (huv'_s2.1 (by simp)))
  have hCollarFwd : ∀ e ∈ rimPairs,
      ∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ u ∈ tetFinset t₁ ∧
        ∃ v ∈ tetFinset t₁, v ∈ DVerts ∧ v ≠ u ∧
          ∃ w ∈ tetFinset t₁, w ∉ DVerts ∧
            ({e.1, e.2} : Set (Finset (Fin K₁.n))) =
              ({({u, v, w} : Finset (Fin K₁.n)), tetFinset t₁} : Set (Finset (Fin K₁.n))) := by
    intro e he
    dsimp only [rimPairs] at he
    rcases List.mem_map.mp he with ⟨seg, hseg, rfl⟩
    obtain ⟨_, hCards, ⟨t₁, ht₁, hside, hu_t1, hTet_or, ⟨w, hw_int, hw_notD⟩,
      ⟨v, hv_int, hv_D, hv_ne_u⟩⟩, hEval⟩ := hrs_seg seg hseg
    have hw_ne_u : w ≠ u := fun h => hw_notD (h ▸ hu)
    have hv_ne_w : v ≠ w := fun h => hw_notD (h ▸ hv_D)
    have hc_uvw : ({u, v, w} : Finset (Fin K₁.n)).card = 3 :=
      Finset.card_eq_three.mpr ⟨u, v, w, hv_ne_u.symm, hw_ne_u.symm, hv_ne_w, rfl⟩
    have hc_t1 : (tetFinset t₁).card = 4 := hCard4 t₁ ht₁
    have hw_ab := Finset.mem_inter.mp hw_int
    have hv_ab := Finset.mem_inter.mp hv_int
    rcases hCards with ⟨hca3, hcb4, _⟩ | ⟨hca4, hcb3, _⟩
    · have hEval0 := hEval 0 ⟨le_rfl, zero_le_one⟩
      simp only [sub_zero, one_smul, zero_smul, add_zero] at hEval0
      have hPosA : 0 < simpBarycenter K₁.n seg.2.2.1 u := by
        rw [← hEval0]
        exact hWallPosU seg hseg seg.1 (left_mem_segment ℝ seg.1 seg.2.1)
      have hu_a : u ∈ seg.2.2.1 := by
        by_contra hni
        have hz : simpBarycenter K₁.n seg.2.2.1 u = 0 := by simp [simpBarycenter, hni]
        linarith
      have huvw_eq_a : ({u, v, w} : Finset (Fin K₁.n)) = seg.2.2.1 := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hu_a
          · exact hv_ab.1
          · exact hw_ab.1
        · rw [hca3, hc_uvw]
      have hb_eq_t1 : seg.2.2.2 = tetFinset t₁ := by
        rcases hTet_or with ha_t1 | hb_t1
        · exfalso; have := congrArg Finset.card ha_t1; omega
        · exact hb_t1
      have hv_t1 : v ∈ tetFinset t₁ := by rw [← hb_eq_t1]; exact hv_ab.2
      have hw_t1 : w ∈ tetFinset t₁ := by rw [← hb_eq_t1]; exact hw_ab.2
      exact ⟨t₁, ht₁, hside, hu_t1, v, hv_t1, hv_D, hv_ne_u, w, hw_t1, hw_notD,
        by dsimp only; rw [huvw_eq_a, hb_eq_t1]⟩
    · have hEval1 := hEval 1 ⟨zero_le_one, le_rfl⟩
      simp only [sub_self, zero_smul, zero_add, one_smul] at hEval1
      have hPosB : 0 < simpBarycenter K₁.n seg.2.2.2 u := by
        rw [← hEval1]
        exact hWallPosU seg hseg seg.2.1 (right_mem_segment ℝ seg.1 seg.2.1)
      have hu_b : u ∈ seg.2.2.2 := by
        by_contra hni
        have hz : simpBarycenter K₁.n seg.2.2.2 u = 0 := by simp [simpBarycenter, hni]
        linarith
      have huvw_eq_b : ({u, v, w} : Finset (Fin K₁.n)) = seg.2.2.2 := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hu_b
          · exact hv_ab.2
          · exact hw_ab.2
        · rw [hcb3, hc_uvw]
      have ha_eq_t1 : seg.2.2.1 = tetFinset t₁ := by
        rcases hTet_or with ha_t1 | hb_t1
        · exact ha_t1
        · exfalso; have := congrArg Finset.card hb_t1; omega
      have hv_t1 : v ∈ tetFinset t₁ := by rw [← ha_eq_t1]; exact hv_ab.1
      have hw_t1 : w ∈ tetFinset t₁ := by rw [← ha_eq_t1]; exact hw_ab.1
      exact ⟨t₁, ht₁, hside, hu_t1, v, hv_t1, hv_D, hv_ne_u, w, hw_t1, hw_notD,
        by dsimp only; rw [huvw_eq_b, ha_eq_t1, Set.pair_comm]⟩
  let P_bdry : Prop := max (|(qPos u).1|) (|(qPos u).2|) = 1
  have hRimLen : rimPairs.length = (rimSegs u b).length := List.length_map _
  have hRimGetLast : ∀ (hne : 0 < rimPairs.length) (hne_rs : 0 < (rimSegs u b).length),
      rimPairs[rimPairs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) =
        (((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne_rs Nat.zero_lt_one)).2.2.1,
         ((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne_rs Nat.zero_lt_one)).2.2.2) := by
    intro hne hne_rs
    have hSegEq :
        (rimSegs u b)[(List.map (fun s => (s.2.2.1, s.2.2.2)) (rimSegs u b)).length - 1]'(by
          rw [List.length_map]; exact Nat.sub_lt hne_rs Nat.zero_lt_one) =
        (rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne_rs Nat.zero_lt_one) := by
      congr 1; rw [List.length_map]
    dsimp only [rimPairs]
    rw [List.getElem_map, hSegEq]
  have hRimFst : rimPairs.map Prod.fst = (rimSegs u b).map (fun seg => seg.2.2.1) := by
    dsimp only [rimPairs]; rw [List.map_map]; rfl
  have hNoBdry : ¬ P_bdry → ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f :=
    fun hnP hEx => hnP ((hBdryVert_iff u hu).mp hEx)
  have hWalkEx : P_bdry → ∃ s_first s_last : Finset (Fin K₁.n),
      ZHRC_ValidBdryArcWalk K₁ DVerts sideOfTet s_first s_last u b vs :=
    fun hP => ⟨_, _, hWalk_cond hP (List.length_pos_of_ne_nil hrs_ne)⟩
  have hCollarBwd : ∀ t₁ ∈ K₁.tets, sideOfTet t₁ = b → u ∈ tetFinset t₁ →
      ∀ v ∈ tetFinset t₁, v ∈ DVerts → v ≠ u →
      ∀ w ∈ tetFinset t₁, w ∉ DVerts →
        ∃ e ∈ rimPairs,
          ({e.1, e.2} : Set (Finset (Fin K₁.n))) =
            ({({u, v, w} : Finset (Fin K₁.n)), tetFinset t₁} : Set (Finset (Fin K₁.n))) := by
    intro t₁ ht₁ hside hu_t1 v hv_t1 hv_D hv_ne_u w hw_t1 hw_notD
    obtain ⟨k_rs, hk_eq, _⟩ := hrs_bij t₁ ht₁ hside hu_t1 v hv_t1 hv_D hv_ne_u w hw_t1 hw_notD
    refine ⟨(((rimSegs u b)[k_rs.val]'k_rs.isLt).2.2.1, ((rimSegs u b)[k_rs.val]'k_rs.isLt).2.2.2),
      List.mem_map.mpr ⟨(rimSegs u b)[k_rs.val]'k_rs.isLt, List.getElem_mem k_rs.isLt, rfl⟩,
      hk_eq⟩
  obtain ⟨hc1, hc2, hc3, hc4_not, hc5⟩ := hs3_lem K₁.n DVerts u rimPairs vs P_bdry
    (by
      intro e he
      dsimp only [rimPairs] at he
      rcases List.mem_map.mp he with ⟨seg, hseg, rfl⟩
      obtain ⟨_, hCards, ⟨_, _, _, _, _, _, v, hv_int, hv_D, hv_ne_u⟩, _⟩ := hrs_seg seg hseg
      refine ⟨?_, v, hv_int, hv_D, hv_ne_u⟩
      rcases hCards with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩)
    (by
      intro k hk
      have hk_rs : k + 1 < (rimSegs u b).length := by omega
      dsimp only [rimPairs]
      rw [List.getElem_map, List.getElem_map]
      exact (hrs_chain k hk_rs).2)
    (by
      intro hnP
      have hlt : max (|(qPos u).1|) (|(qPos u).2|) < 1 := lt_of_le_of_ne hmax_le hnP
      obtain ⟨hLen3, hMapNodup, _, hWrap⟩ := hrs_int hlt
      refine ⟨by omega, by rwa [hRimFst], ?_⟩
      intro hne
      have hne_rs : 0 < (rimSegs u b).length := by omega
      have hgetL := hRimGetLast hne hne_rs
      have hget0 : rimPairs[0]'hne =
          (((rimSegs u b)[0]'hne_rs).2.2.1, ((rimSegs u b)[0]'hne_rs).2.2.2) := by
        dsimp only [rimPairs]; rw [List.getElem_map]
      rw [hgetL, hget0]
      exact (hWrap hne_rs).2)
    (by
      intro hP
      have hrs_pos : 0 < (rimSegs u b).length := List.length_pos_of_ne_nil hrs_ne
      have hWalk := hWalk_cond hP hrs_pos
      rcases hWalk with ⟨hvs3, hvsNodup, hvsNeU, _, _, hvsNotD, hEnds, _, _⟩
      have hzs := hzs_of_bdry hP
      refine ⟨?_, ?_, hvs3, hvsNodup, hvsNeU, hvsNotD, ?_⟩
      · intro hNil
        exact hrs_ne (List.map_eq_nil_iff.mp hNil)
      · intro hne
        have hgetL : (rimPairs[rimPairs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 =
            ((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hrs_pos Nat.zero_lt_one)).2.2.2 :=
          congrArg Prod.snd (hRimGetLast hne hrs_pos)
        rw [hRimFst, hgetL]
        exact (hrs_bdry hP hrs_pos hzs).2.2.1
      · intro hne h1
        have hgetL : (rimPairs[rimPairs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2 =
            ((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hrs_pos Nat.zero_lt_one)).2.2.2 :=
          congrArg Prod.snd (hRimGetLast hne hrs_pos)
        have hget0 : (rimPairs[0]'hne).1 = ((rimSegs u b)[0]'hrs_pos).2.2.1 := by
          dsimp only [rimPairs]; rw [List.getElem_map]
        rw [hgetL, hget0]
        exact hEnds h1)
  obtain ⟨hc6, hc7⟩ := hs4_lem N_base K₁ DVerts sideOfTet u b rimPairs vs P_bdry
    hu hTetNodup hCard4 hFaceMult hSideCoh hCollarFwd hCollarBwd hNoBdry hWalkEx
  have hc8 := hs5_lem N_base K₁ DVerts sideOfTet u b vs P_bdry
    hu hCard4 hSideCoh hNoBdry hWalkEx
  exact ⟨hc1, hc2, hc3, fun hlt => hc4_not (ne_of_lt hlt), hc5, hc6, hc7, hc8⟩


theorem zh_residual_cap_flags_and_bdry_cycle : ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (dStarVerts : Fin K₁.n → List (Fin K₁.n))
      (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ)
      (wallTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
      (Ψ_wall : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ))
      (rimSegs : Fin K₁.n → Bool →
        List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n))),
      IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ZHCoherentTwoSidedLinkData K₁ DVerts qPos dTris sideOfTet dStarVerts puncData →
      ZHValidWallFanFamily K₁ DVerts qPos dTris g₁ sideOfTet dStarVerts
        wallTris Ψ_wall rimSegs →
      ∃ (resFlags : Fin K₁.n → Bool → List (ZHResFlagItem K₁))
        (bdryChain : Fin K₁.n → Bool → List (Finset (Fin K₁.n) × Finset (Fin K₁.n))),
        ∀ u ∈ DVerts, ∀ b : Bool,
          ZHResidualCapComplexData K₁ DVerts qPos sideOfTet puncData rimSegs
            u b (resFlags u b) (bdryChain u b) :=
by
  intro N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData
    wallTris Ψ_wall rimSegs hConf hSide hWall
  have hs1 := zhrc_flags_det_conformity_and_sphere_inj N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁
    sideOfTet dStarVerts puncData hConf hSide
  have hs2 := zhrc_bdry_hemisphere_arc_walk_and_exhaustion N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁
    sideOfTet dStarVerts puncData wallTris Ψ_wall rimSegs hConf hSide hWall
  let resFlags : Fin K₁.n → Bool → List (ZHResFlagItem K₁) :=
    zhrc_buildResFlags K₁ DVerts sideOfTet
  let vsOf : Fin K₁.n → Bool → List (Fin K₁.n) := fun u b =>
    @dite _ (u ∈ DVerts ∧ max (|(qPos u).1|) (|(qPos u).2|) = 1) (Classical.propDecidable _)
      (fun h => Classical.choose (hs2 u h.1 b h.2)) (fun _ => [])
  let bdryChain : Fin K₁.n → Bool → List (Finset (Fin K₁.n) × Finset (Fin K₁.n)) := fun u b =>
    @ite _ (max (|(qPos u).1|) (|(qPos u).2|) = 1) (Classical.propDecidable _)
      (zhrc_buildBdryChain u (vsOf u b)) []
  refine ⟨resFlags, bdryChain, ?_⟩
  intro u hu b
  rcases hs1 u hu b with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hWalk : max (|(qPos u).1|) (|(qPos u).2|) = 1 → ∀ hne : 0 < (rimSegs u b).length,
      ZHRC_ValidBdryArcWalk K₁ DVerts sideOfTet
        ((rimSegs u b)[0]'hne).2.2.1
        ((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2.2.2
        u b (vsOf u b) := by
    intro hmax hne
    have hvs : vsOf u b = Classical.choose (hs2 u hu b hmax) := by
      simp only [vsOf, hu, hmax, and_self, ↓reduceDIte]
    rw [hvs]
    exact Classical.choose_spec (hs2 u hu b hmax) hne
  have hs3 := zhrc_flags_edge_mult_and_bdry_cycle_assembly N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁
    sideOfTet dStarVerts puncData wallTris Ψ_wall rimSegs u b (vsOf u b) hConf hSide hWall hu hWalk
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hs3⟩


theorem zh_cone_plane_slicing_and_2d_chart_projection : PuncturedCubeChartSpec →
    ∀ (N_base : ℕ) (K₁ : ZHLoopMan3 N_base)
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ)
      (rimSegs : Fin K₁.n → Bool →
        List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)))
      (resFlags : Fin K₁.n → Bool → List (ZHResFlagItem K₁))
      (bdryChain : Fin K₁.n → Bool → List (Finset (Fin K₁.n) × Finset (Fin K₁.n))),
      (∀ u ∈ DVerts, ∀ b : Bool,
        ZHResidualCapComplexData K₁ DVerts qPos sideOfTet puncData rimSegs
          u b (resFlags u b) (bdryChain u b)) →
      ∃ (alphas : Fin K₁.n → Bool → List (List ℝ))
        (Q_hat : Fin K₁.n → Bool → List (ℝ × ℝ))
        (P_list : Fin K₁.n → Bool → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Θ_inv : Fin K₁.n → Bool → (ℝ × ℝ) → (Fin K₁.n → ℝ)),
        ∀ u ∈ DVerts, ∀ b : Bool,
          ZHConeSlicedChartData K₁ rimSegs u b (resFlags u b) (bdryChain u b)
            (alphas u b) (Q_hat u b) (P_list u b) (Θ_inv u b) :=
by
  classical
  have hFlatMapSing : ∀ {α β : Type} (l : List α) (f : α → β),
      l.flatMap (fun x => [f x]) = l.map f := by
    intro α β l f
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  intro hChart N_base K₁ DVerts qPos sideOfTet puncData rimSegs resFlags bdryChain hRes
  have hSingle : ∀ u ∈ DVerts, ∀ b : Bool,
      ∃ (alphas_ub : List (List ℝ))
        (Q_ub : List (ℝ × ℝ))
        (P_ub : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Θ_ub : ℝ × ℝ → (Fin K₁.n → ℝ)),
        ZHConeSlicedChartData K₁ rimSegs u b (resFlags u b) (bdryChain u b)
          alphas_ub Q_ub P_ub Θ_ub := by
    intro u hu b
    let q_c := (puncData u b).1
    let i₀ := (puncData u b).2.1
    let σ₀ := (puncData u b).2.2.1
    let ρ := (puncData u b).2.2.2.1
    let η := (puncData u b).2.2.2.2
    let S_dom := plCubeBdry ρ \ cubeFacePatchOpen ρ i₀ σ₀ q_c η
    let rimPairs := (rimSegs u b).map (fun s => (s.2.2.1, s.2.2.2))
    let fullBdry := rimPairs ++ bdryChain u b
    let items := resFlags u b
    let R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ items, zhFlagTriHull r.2.2.2
    obtain ⟨hρ, hσ₀, hqc_bdry, hqc_i₀, hη, hqc_eta, hItems_ne, hItems_props,
      hInjProj, hItems_conf, hFull_ge3, hV0_nodup, hFull_chain, _, _,
      hBdry_edge1, hInt_edge2, _⟩ := hRes u hu b
    obtain ⟨piChart, piInv, conePlanes, _, _, _, _, hChartLeft, _, hChartCone⟩ :=
      hChart ρ i₀ σ₀ q_c η hρ hσ₀ hqc_bdry hqc_i₀ hη hqc_eta
    let Φ : (Fin K₁.n → ℝ) →ᵃ[ℝ] R3 := zhcpsStarAff K₁ u
    have hΦ_eval : ∀ z : Fin K₁.n → ℝ, Φ z = K₁.starGeom u z - K₁.starPos u u := by
      intro z
      simp [Φ, zhcpsStarAff, zhcpsStarLin, sub_eq_add_neg]
      rfl
    let T_orig : List ((Fin K₁.n → ℝ) × (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ)) :=
      items.map (fun r => r.2.2.2)
    let V₀ : List (Fin K₁.n → ℝ) :=
      fullBdry.map (fun e => simpBarycenter K₁.n e.1)
    let alphas₀ : List (List ℝ) :=
      List.replicate V₀.length ([0] : List ℝ)
    have hV₀_len : V₀.length = fullBdry.length := List.length_map _
    have hV₀_ge3 : 3 ≤ V₀.length := by rw [hV₀_len]; exact hFull_ge3
    have hV₀_pos : 0 < V₀.length := by omega
    have hTorig_len : T_orig.length = items.length := List.length_map _
    have hV₀_next : ∀ k : Fin fullBdry.length,
        V₀[(k.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos) =
          simpBarycenter K₁.n (fullBdry[k.val]'k.isLt).2 := by
      intro k
      have hk_mod : (k.val + 1) % (List.map (fun e => simpBarycenter K₁.n e.1) fullBdry).length =
          (k.val + 1) % fullBdry.length := by
        rw [List.length_map]
      dsimp only [V₀]
      rw [List.getElem_map]
      simp only [hk_mod]
      exact congrArg (simpBarycenter K₁.n) ((hFull_chain k).2).symm
    have hB₀_eq : zhcpsFlatBdryPairs V₀ alphas₀ =
        (List.finRange V₀.length).map (fun j =>
          (V₀[j.val]'j.isLt,
           V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
      dsimp only [zhcpsFlatBdryPairs]
      have hCong : (List.finRange V₀.length).flatMap (fun j =>
          zhcpsSegPairs (V₀[j.val]'j.isLt)
            (V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
            (alphas₀.getD j.val [0])) =
          (List.finRange V₀.length).flatMap (fun j =>
            [(V₀[j.val]'j.isLt,
              V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))]) := by
        refine List.flatMap_congr (fun j _ => ?_)
        have hj_a : j.val < alphas₀.length := by simp [alphas₀, j.isLt]
        rw [List.getD_eq_getElem _ _ hj_a]
        simp [alphas₀, zhcpsSegPairs]
      rw [hCong]
      exact hFlatMapSing (List.finRange V₀.length) (fun j =>
        (V₀[j.val]'j.isLt,
         V₀[(j.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))
    have hInit : ZHCPSMeshState Φ T_orig V₀ [] T_orig alphas₀ := by
      refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro hnil
        exact hItems_ne (List.map_eq_nil_iff.mp hnil)
      · exact List.length_replicate
      · intro ts hts
        rw [List.eq_of_mem_replicate hts]
        refine ⟨by simp, fun _ => rfl, fun m hm => by simp at hm, ?_⟩
        intro t ht
        rw [List.mem_singleton.mp ht]
        exact ⟨le_rfl, zero_lt_one⟩
      · intro S hS
        rcases List.mem_map.mp hS with ⟨r, hr, rfl⟩
        refine ⟨⟨r.2.2.2, List.mem_map_of_mem hr, Set.Subset.rfl⟩, ?_, fun _ hmem => False.elim (List.not_mem_nil hmem)⟩
        rw [hΦ_eval, hΦ_eval, hΦ_eval]
        exact (hItems_props r hr).2.2.2.2.2.2.2.1
      · intro i j
        let i' : Fin items.length := ⟨i.val, by rw [← hTorig_len]; exact i.isLt⟩
        let j' : Fin items.length := ⟨j.val, by rw [← hTorig_len]; exact j.isLt⟩
        have hTi : T_orig[i.val]'i.isLt = (items[i'.val]'i'.isLt).2.2.2 := List.getElem_map _
        have hTj : T_orig[j.val]'j.isLt = (items[j'.val]'j'.isLt).2.2.2 := List.getElem_map _
        simp only [hTi, hTj]
        refine ⟨(hItems_conf i' j').2.1, fun hij => (hItems_conf i' j').2.2 ?_⟩
        intro hEq
        have hval := congrArg Fin.val hEq
        dsimp only [i', j'] at hval
        exact hij (Fin.ext hval)
      · intro k₁ k₂ hk_ne hSetEq
        have hB₀_len : (zhcpsFlatBdryPairs V₀ alphas₀).length = V₀.length := by
          rw [hB₀_eq]; simp
        have hk₁_lt : k₁.val < V₀.length := by rw [← hB₀_len]; exact k₁.isLt
        have hk₂_lt : k₂.val < V₀.length := by rw [← hB₀_len]; exact k₂.isLt
        have hElem₁ : (zhcpsFlatBdryPairs V₀ alphas₀)[k₁.val]'k₁.isLt =
            (V₀[k₁.val]'hk₁_lt, V₀[(k₁.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos)) := by
          simp [hB₀_eq]
        have hElem₂ : (zhcpsFlatBdryPairs V₀ alphas₀)[k₂.val]'k₂.isLt =
            (V₀[k₂.val]'hk₂_lt, V₀[(k₂.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos)) := by
          simp [hB₀_eq]
        rw [hElem₁, hElem₂] at hSetEq
        dsimp only at hSetEq
        have hmem₁ : V₀[k₁.val]'hk₁_lt ∈
            ({V₀[k₂.val]'hk₂_lt, V₀[(k₂.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos)} :
              Set (Fin K₁.n → ℝ)) := by
          rw [← hSetEq]; simp
        have hmem₂ : V₀[(k₁.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos) ∈
            ({V₀[k₂.val]'hk₂_lt, V₀[(k₂.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos)} :
              Set (Fin K₁.n → ℝ)) := by
          rw [← hSetEq]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem₁ hmem₂
        rcases hmem₁ with h11 | h12
        · have heq := (List.Nodup.getElem_inj_iff hV0_nodup).mp h11
          exact hk_ne (Fin.ext heq)
        · have heq1 := (List.Nodup.getElem_inj_iff hV0_nodup).mp h12
          rcases hmem₂ with h21 | h22
          · have heq2 := (List.Nodup.getElem_inj_iff hV0_nodup).mp h21
            by_cases hc1 : k₁.val + 1 < V₀.length <;> by_cases hc2 : k₂.val + 1 < V₀.length
            · rw [Nat.mod_eq_of_lt hc1] at heq2
              rw [Nat.mod_eq_of_lt hc2] at heq1
              omega
            · have hk2_last : k₂.val + 1 = V₀.length := by omega
              rw [Nat.mod_eq_of_lt hc1] at heq2
              rw [hk2_last, Nat.mod_self] at heq1
              omega
            · have hk1_last : k₁.val + 1 = V₀.length := by omega
              rw [hk1_last, Nat.mod_self] at heq2
              rw [Nat.mod_eq_of_lt hc2] at heq1
              omega
            · have hk1_last : k₁.val + 1 = V₀.length := by omega
              rw [hk1_last, Nat.mod_self] at heq2
              omega
          · have heq2 := (List.Nodup.getElem_inj_iff hV0_nodup).mp h22
            rw [← heq1] at heq2
            by_cases hc1 : k₁.val + 1 < V₀.length
            · rw [Nat.mod_eq_of_lt hc1] at heq2; omega
            · have hk1_last : k₁.val + 1 = V₀.length := by omega
              rw [hk1_last, Nat.mod_self] at heq2; omega
      · intro k
        have hB₀_len : (zhcpsFlatBdryPairs V₀ alphas₀).length = V₀.length := by
          rw [hB₀_eq]; simp
        have hk_v : k.val < V₀.length := by rw [← hB₀_len]; exact k.isLt
        have hk_f : k.val < fullBdry.length := by rwa [← hV₀_len]
        let kf : Fin fullBdry.length := ⟨k.val, hk_f⟩
        have hElem : (zhcpsFlatBdryPairs V₀ alphas₀)[k.val]'k.isLt =
            (simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).1,
             simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).2) := by
          have h1 : (zhcpsFlatBdryPairs V₀ alphas₀)[k.val]'k.isLt =
              (V₀[k.val]'hk_v, V₀[(k.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos)) := by
            simp [hB₀_eq]
          rw [h1, hV₀_next kf]
          exact Prod.ext (List.getElem_map _) rfl
        dsimp only
        rw [hElem]
        refine ⟨?_, ?_⟩
        · intro hEqV
          have hV_eq : V₀[k.val]'hk_v = V₀[(k.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos) := by
            calc V₀[k.val]'hk_v
                = simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).1 := List.getElem_map _
              _ = simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).2 := hEqV
              _ = V₀[(k.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos) := (hV₀_next kf).symm
          have hEqIdx : k.val = (k.val + 1) % V₀.length :=
            (List.Nodup.getElem_inj_iff hV0_nodup).mp hV_eq
          by_cases hc : k.val + 1 < V₀.length
          · rw [Nat.mod_eq_of_lt hc] at hEqIdx; omega
          · have hlast : k.val + 1 = V₀.length := by omega
            rw [hlast, Nat.mod_self] at hEqIdx; omega
        · obtain ⟨idx₀, hidx₀, huniq₀⟩ := hBdry_edge1 kf
          refine ⟨⟨idx₀.val, by rw [hTorig_len]; exact idx₀.isLt⟩, ?_, ?_⟩
          · dsimp only [T_orig]
            rw [List.getElem_map]
            exact hidx₀
          · intro idx₁ hidx₁
            dsimp only [T_orig] at hidx₁
            rw [List.getElem_map] at hidx₁
            have hEqFin := huniq₀ ⟨idx₁.val, by rw [← hTorig_len]; exact idx₁.isLt⟩ hidx₁
            have hval : idx₁.val = idx₀.val := congrArg Fin.val hEqFin
            exact Fin.ext hval
      · intro idx x y hxy hEdge hNotB
        let idx' : Fin items.length := ⟨idx.val, by rw [← hTorig_len]; exact idx.isLt⟩
        have hEdge' : zhFlagHasUndirEdge ((items[idx'.val]'idx'.isLt).2.2.2) x y := by
          dsimp only [T_orig] at hEdge
          rwa [List.getElem_map] at hEdge
        have hNotFull : ¬ ∃ k : Fin fullBdry.length,
            let e := fullBdry[k.val]'k.isLt
            ({x, y} : Set (Fin K₁.n → ℝ)) = {simpBarycenter K₁.n e.1, simpBarycenter K₁.n e.2} := by
          rintro ⟨kf, hkf⟩
          apply hNotB
          have hB₀_len : (zhcpsFlatBdryPairs V₀ alphas₀).length = fullBdry.length := by
            rw [hB₀_eq, List.length_map, List.length_finRange, hV₀_len]
          let kb : Fin (zhcpsFlatBdryPairs V₀ alphas₀).length :=
            ⟨kf.val, by rw [hB₀_len]; exact kf.isLt⟩
          refine ⟨kb, ?_⟩
          have hElem : (zhcpsFlatBdryPairs V₀ alphas₀)[kb.val]'kb.isLt =
              (simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).1,
               simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).2) := by
            have hk_v : kb.val < V₀.length := by rw [hV₀_len]; exact kf.isLt
            have h1 : (zhcpsFlatBdryPairs V₀ alphas₀)[kb.val]'kb.isLt =
                (V₀[kb.val]'hk_v, V₀[(kb.val + 1) % V₀.length]'(Nat.mod_lt _ hV₀_pos)) := by
              simp [hB₀_eq]
            rw [h1, hV₀_next kf]
            exact Prod.ext (List.getElem_map _) rfl
          rw [hElem]
          exact hkf
        obtain ⟨idx₂', ⟨hne₂, hEdge₂⟩, huniq₂⟩ := hInt_edge2 idx' x y hxy hEdge' hNotFull
        refine ⟨⟨idx₂'.val, by rw [hTorig_len]; exact idx₂'.isLt⟩, ⟨?_, ?_⟩, ?_⟩
        · intro hEq
          have hval : idx₂'.val = idx.val := congrArg Fin.val hEq
          exact hne₂ (Fin.ext hval)
        · dsimp only [T_orig]
          rw [List.getElem_map]
          exact hEdge₂
        · rintro idx₃ ⟨hne₃, hEdge₃⟩
          have hne₃' : (⟨idx₃.val, by rw [← hTorig_len]; exact idx₃.isLt⟩ : Fin items.length) ≠ idx' := by
            intro hEq
            have hval := congrArg Fin.val hEq
            dsimp only [idx'] at hval
            exact hne₃ (Fin.ext hval)
          have hEdge₃' : zhFlagHasUndirEdge
              ((items[idx₃.val]'(by rw [← hTorig_len]; exact idx₃.isLt)).2.2.2) x y := by
            dsimp only [T_orig] at hEdge₃
            rwa [List.getElem_map] at hEdge₃
          have hEqFin := huniq₂ ⟨idx₃.val, by rw [← hTorig_len]; exact idx₃.isLt⟩ ⟨hne₃', hEdge₃'⟩
          have hval : idx₃.val = idx₂'.val := congrArg Fin.val hEqFin
          exact Fin.ext hval
    have hSliceInd : ∀ planes : List R3,
        let st := zhcpsSliceAllPlanes Φ V₀ T_orig alphas₀ planes
        ZHCPSMeshState Φ T_orig V₀ planes st.1 st.2 := by
      intro planes
      induction planes with
      | nil => exact hInit
      | cons n_pl rest ih =>
          exact zhcps_single_plane_flag_mesh_split K₁.n Φ T_orig V₀ rest n_pl
            (zhcpsSliceAllPlanes Φ V₀ T_orig alphas₀ rest).1
            (zhcpsSliceAllPlanes Φ V₀ T_orig alphas₀ rest).2 ih
    let st := zhcpsSliceAllPlanes Φ V₀ T_orig alphas₀ conePlanes
    let S_list := st.1
    let alphas_ub := st.2
    have hSliced : ZHCPSMeshState Φ T_orig V₀ conePlanes S_list alphas_ub := hSliceInd conePlanes
    have hWitV₀ : ∃ (Φ' : (Fin K₁.n → ℝ) →ᵃ[ℝ] R3)
        (L₀ : List ((Fin K₁.n → ℝ) × (Fin K₁.n → ℝ) × (Fin K₁.n → ℝ))),
        (∀ T ∈ L₀, 0 < det3Vec (Φ' T.1) (Φ' T.2.1) (Φ' T.2.2)) ∧
        (∀ T₁ ∈ L₀, ∀ T₂ ∈ L₀,
          zhFlagTriHull T₁ ∩ zhFlagTriHull T₂ =
            convexHull ℝ (zhFlagTriVerts T₁ ∩ zhFlagTriVerts T₂)) ∧
        (∀ k : Fin V₀.length,
          ∃ T ∈ L₀,
            zhFlagHasUndirEdge T (V₀[k.val]'k.isLt)
              (V₀[(k.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) := by
      refine ⟨Φ, T_orig, ?_, ?_, ?_⟩
      · intro T hT
        rcases List.mem_map.mp hT with ⟨r, hr, rfl⟩
        rw [hΦ_eval, hΦ_eval, hΦ_eval]
        exact (hItems_props r hr).2.2.2.2.2.2.2.1
      · intro T₁ hT₁ T₂ hT₂
        rcases List.mem_iff_getElem.mp hT₁ with ⟨i₁, hi₁, rfl⟩
        rcases List.mem_iff_getElem.mp hT₂ with ⟨i₂, hi₂, rfl⟩
        exact (hInit.2.2.2.2.2.1 ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩).1
      · intro k
        let kf : Fin fullBdry.length := ⟨k.val, by rw [← hV₀_len]; exact k.isLt⟩
        obtain ⟨idx₀, hidx₀, _⟩ := hBdry_edge1 kf
        refine ⟨(items[idx₀.val]'idx₀.isLt).2.2.2, List.mem_map_of_mem (List.getElem_mem _), ?_⟩
        have h1 : V₀[k.val]'k.isLt = simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).1 :=
          List.getElem_map _
        have h2 : V₀[(k.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            simpBarycenter K₁.n (fullBdry[kf.val]'kf.isLt).2 :=
          hV₀_next kf
        rw [h1, h2]
        exact hidx₀
    obtain ⟨hVsub_len, hVsub_ge3, hB_len, hB_pair, hPrefixLookup, hSimpleTransfer⟩ :=
      zhcps_prefix_sum_subdiv_poly_simple K₁.n V₀ alphas_ub
        hV₀_ge3 hV0_nodup hWitV₀ hSliced.2.1 hSliced.2.2.1
    let V_sub := zhcpsFlatBdryVerts V₀ alphas_ub
    let Ψ_rad : (Fin K₁.n → ℝ) → (ℝ × ℝ) := fun z => piChart (cubeSphereProj ρ (Φ z))
    let Q_ub := V_sub.map Ψ_rad
    let P_ub := S_list.map (fun S => (Ψ_rad S.1, Ψ_rad S.2.1, Ψ_rad S.2.2))
    let Θ_ub := zhcpsEvalChartInv (P_ub.zip S_list)
    have hRcar_eq : (⋃ T₀ ∈ T_orig, zhFlagTriHull T₀) = R_car := by
      ext z
      simp only [T_orig, R_car, Set.mem_iUnion, List.mem_map]
      constructor
      · rintro ⟨T₀, ⟨r, hr, rfl⟩, hz⟩
        exact ⟨r, hr, hz⟩
      · rintro ⟨r, hr, hz⟩
        exact ⟨r.2.2.2, ⟨r, hr, rfl⟩, hz⟩
    have hChartCone' : ∀ v₁ v₂ v₃ : R3,
        let H := convexHull ℝ ({v₁, v₂, v₃} : Set R3)
        (∀ v ∈ H, 0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∈ S_dom) →
        (∀ n_pl ∈ conePlanes, (∀ v ∈ H, inner ℝ n_pl v ≤ 0) ∨ (∀ v ∈ H, 0 ≤ inner ℝ n_pl v)) →
        let p₁ := piChart (cubeSphereProj ρ v₁)
        let p₂ := piChart (cubeSphereProj ρ v₂)
        let p₃ := piChart (cubeSphereProj ρ v₃)
        piChart '' (cubeSphereProj ρ '' H) = triHull2D (p₁, p₂, p₃) ∧
        (0 < det3Vec v₁ v₂ v₃ → 0 < det2D (p₂ - p₁) (p₃ - p₁)) := by
      intro v₁ v₂ v₃
      dsimp only
      intro hH hSigns
      have hc := hChartCone v₁ v₂ v₃ hH hSigns
      exact ⟨hc.1, hc.2.2.1⟩
    have hOrigDom : ∀ T₀ ∈ T_orig, ∀ z ∈ zhFlagTriHull T₀,
        0 < cubeNorm3 (Φ z) ∧ cubeSphereProj ρ (Φ z) ∈ S_dom := by
      intro T₀ hT₀ z hz
      rcases List.mem_map.mp hT₀ with ⟨r, hr, rfl⟩
      rw [hΦ_eval]
      have hz_p := (hItems_props r hr).2.2.2.2.2.2.2.2 z hz
      exact ⟨hz_p.2.1, hz_p.2.2⟩
    have hInjProj' : Set.InjOn (fun z => cubeSphereProj ρ (Φ z))
        (⋃ T₀ ∈ T_orig, zhFlagTriHull T₀) := by
      rw [hRcar_eq]
      intro z₁ hz₁ z₂ hz₂ hEq
      dsimp only at hEq
      rw [hΦ_eval, hΦ_eval] at hEq
      exact hInjProj hz₁ hz₂ hEq
    obtain ⟨hInjPsi, hBdrySegs, hPub_ne, hPub_det, hPub_disj, hEdge1_2D, hEdge2_2D,
      hContTheta, hBijTheta, hTriProps⟩ :=
      zhcps_sign_definite_chart_pushforward_and_inv K₁.n Φ ρ i₀ σ₀ q_c η piChart piInv
        conePlanes T_orig V₀ S_list alphas_ub hChartLeft hChartCone' hOrigDom hInjProj'
        hSliced ⟨hVsub_ge3, hB_len, hB_pair⟩
    have hSimpleQ : IsSimplePoly2D Q_ub := by
      refine hSimpleTransfer Ψ_rad ?_ (fun i => (hBdrySegs i).2.1)
      refine hInjPsi.mono ?_
      intro z hz
      rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
      exact (hBdrySegs i).1 hi
    refine ⟨alphas_ub, Q_ub, P_ub, Θ_ub, ?_⟩
    refine ⟨?_, hSliced.2.2.1, hSimpleQ, ?_, hPub_ne, hPub_det, hPub_disj,
      hEdge1_2D, hEdge2_2D, hContTheta, ?_, ?_, ?_⟩
    · rw [hSliced.2.1, hV₀_len]
    · dsimp only [Q_ub]
      rw [List.length_map, hVsub_len]
    · rwa [hRcar_eq] at hBijTheta
    · intro P hP
      obtain ⟨hAffP, ⟨T₀, hT₀, hSubP⟩⟩ := hTriProps P hP
      rcases List.mem_map.mp hT₀ with ⟨r, hr, rfl⟩
      exact ⟨hAffP, ⟨r, hr, hSubP⟩⟩
    · intro j hj
      dsimp only
      intro m h_idx β hβ
      let j₀ : Fin V₀.length := ⟨j.val, by rw [hV₀_len]; exact j.isLt⟩
      obtain ⟨h_idx_V, hV_lo, hV_hi⟩ := hPrefixLookup j₀ hj m
      have hQ_len : Q_ub.length = V_sub.length := List.length_map _
      have hq₀ : Q_ub[(List.map List.length (List.take j.val alphas_ub)).sum + m.val]'h_idx =
          Ψ_rad (V_sub[(List.map List.length (List.take j.val alphas_ub)).sum + m.val]'h_idx_V) :=
        List.getElem_map _
      have hmod_eq : ((List.map List.length (List.take j.val alphas_ub)).sum + m.val + 1) % Q_ub.length =
          ((List.map List.length (List.take j.val alphas_ub)).sum + m.val + 1) % V_sub.length := by
        rw [hQ_len]
      have hq₁ : Q_ub[((List.map List.length (List.take j.val alphas_ub)).sum + m.val + 1) % Q_ub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx)) =
          Ψ_rad (V_sub[((List.map List.length (List.take j.val alphas_ub)).sum + m.val + 1) % V_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx_V))) := by
        have hmod_map : ((List.map List.length (List.take j.val alphas_ub)).sum + m.val + 1) %
            (List.map Ψ_rad V_sub).length =
            ((List.map List.length (List.take j.val alphas_ub)).sum + m.val + 1) % V_sub.length := by
          rw [List.length_map]
        dsimp only [Q_ub]
        rw [List.getElem_map]
        simp only [hmod_map]
      rw [hq₀, hq₁]
      let idx_sub : Fin V_sub.length :=
        ⟨(List.map List.length (List.take j.val alphas_ub)).sum + m.val, h_idx_V⟩
      have hEval := (hBdrySegs idx_sub).2.2 β hβ
      dsimp only [idx_sub] at hEval
      dsimp only [Θ_ub, P_ub, Ψ_rad, V_sub]
      dsimp only [j₀] at hV_lo hV_hi
      rw [hEval, hV_lo, hV_hi]
      have ha_eq : V₀[j₀.val]'j₀.isLt = simpBarycenter K₁.n (fullBdry[j.val]'j.isLt).1 :=
        List.getElem_map _
      have hb_eq : V₀[(j₀.val + 1) % V₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₀.isLt)) =
          simpBarycenter K₁.n (fullBdry[j.val]'j.isLt).2 :=
        hV₀_next j
      rw [ha_eq, hb_eq]
      ext coord
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  let alphas : Fin K₁.n → Bool → List (List ℝ) :=
    fun u b => if hu : u ∈ DVerts then (hSingle u hu b).choose else []
  let Q_hat : Fin K₁.n → Bool → List (ℝ × ℝ) :=
    fun u b => if hu : u ∈ DVerts then (hSingle u hu b).choose_spec.choose else []
  let P_list : Fin K₁.n → Bool → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun u b => if hu : u ∈ DVerts then (hSingle u hu b).choose_spec.choose_spec.choose else []
  let Θ_inv : Fin K₁.n → Bool → (ℝ × ℝ) → (Fin K₁.n → ℝ) :=
    fun u b => if hu : u ∈ DVerts then (hSingle u hu b).choose_spec.choose_spec.choose_spec.choose else fun _ => 0
  refine ⟨alphas, Q_hat, P_list, Θ_inv, ?_⟩
  intro u hu b
  dsimp only [alphas, Q_hat, P_list, Θ_inv]
  simp only [hu, ↓reduceDIte]
  exact (hSingle u hu b).choose_spec.choose_spec.choose_spec.choose_spec


theorem zh_planar_eulerian_winding_and_parabola_overlay : PlanarSubdivPolyHomeoProp → ZHPlanarOverlayEngineProp :=
by
  rintro ⟨hWind, hParaProp⟩
  obtain ⟨hSubdiv, hRot⟩ := zhpew_collinear_subdiv_and_rot_pos_simple_poly2d hWind
  obtain ⟨hCarrierMatch, hEulerRefl⟩ := zhpew_eulerian_mesh_winding_and_refly_orient hWind
  refine ⟨hWind, hSubdiv, hRot, ?_⟩
  intro Q_dom Q_hat domFan P_list hPosDom hSimpHat hLenEq hDomFanNe hDomFanDet hDomFanDisj
    hDomBdry hDomWind hPNe hPDet hPDisj hPBdryMult hPIntMult
  obtain ⟨hPBdrySub, useRefl, hPosOri, hPWind⟩ :=
    hEulerRefl Q_hat P_list hSimpHat hPNe hPDet hPDisj hPBdryMult hPIntMult
  obtain ⟨tris_dom, uTris_dom, Φ₁, hPT_dom, hPara_dom⟩ := hParaProp Q_dom hPosDom
  obtain ⟨tris_tar, uTris_tar, Φ₂, hPT_tar, hPara_tar⟩ :=
    hParaProp (Q_hat.map (zhpewApplyOri useRefl)) hPosOri
  have hOriFalse : zhpewApplyOri false = id := by
    funext p
    rfl
  have hDomWindFalse :
      ∀ x : ℝ × ℝ,
        ((domFan.map (fun T => wRay [T.1, T.2.1, T.2.2] x)).sum) =
          (if false then (-1 : ℤ) else 1) * wRay Q_dom x := by
    intro x
    simpa using hDomWind x
  have hPT_dom' : PolyTriangulationData (Q_dom.map (zhpewApplyOri false)) 1 tris_dom := by
    rwa [hOriFalse, List.map_id]
  have hDomEq : (⋃ T ∈ domFan, triHull2D T) = (⋃ t ∈ tris_dom, triHull2D t) := by
    have hEq := hCarrierMatch Q_dom false domFan tris_dom hPosDom.1 hDomFanDet hDomBdry
      hDomWindFalse hPT_dom'
    simpa [hOriFalse] using hEq
  have hTarEq :
      (⋃ P ∈ P_list, triHull2D P) =
        (zhpewApplyOri useRefl) '' (⋃ t ∈ tris_tar, triHull2D t) :=
    hCarrierMatch Q_hat useRefl P_list tris_tar hSimpHat hPDet hPBdrySub hPWind hPT_tar
  have hDomNe : (⋃ T ∈ domFan, triHull2D T).Nonempty := by
    cases domFan with
    | nil => exact absurd rfl hDomFanNe
    | cons T₀ rest =>
      refine ⟨T₀.1, Set.mem_iUnion₂.mpr ⟨T₀, by simp, ?_⟩⟩
      exact subset_convexHull ℝ {T₀.1, T₀.2.1, T₀.2.2} (by simp)
  exact zhpew_parabola_homeo_overlay_pullback zhpew_common_tri_refinement_2d
    Q_dom Q_hat useRefl (⋃ T ∈ domFan, triHull2D T) P_list
    tris_dom uTris_dom tris_tar uTris_tar Φ₁ Φ₂
    hPosDom.1 hSimpHat hLenEq hDomNe hPNe hPDet hPDisj
    hPT_dom hPara_dom hPT_tar hPara_tar hDomEq hTarEq


theorem zh_dual_star_subdiv_and_lid_cone_assembly : ZHPlanarOverlayEngineProp →
    ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (dStarVerts : Fin K₁.n → List (Fin K₁.n))
      (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ)
      (wallTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
      (Ψ_wall : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ))
      (rimSegs : Fin K₁.n → Bool →
        List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n)))
      (resFlags : Fin K₁.n → Bool → List (ZHResFlagItem K₁))
      (bdryChain : Fin K₁.n → Bool → List (Finset (Fin K₁.n) × Finset (Fin K₁.n)))
      (alphas : Fin K₁.n → Bool → List (List ℝ))
      (Q_hat : Fin K₁.n → Bool → List (ℝ × ℝ))
      (P_list : Fin K₁.n → Bool → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Θ_inv : Fin K₁.n → Bool → (ℝ × ℝ) → (Fin K₁.n → ℝ)),
      IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ZHCoherentTwoSidedLinkData K₁ DVerts qPos dTris sideOfTet dStarVerts puncData →
      ZHValidWallFanFamily K₁ DVerts qPos dTris g₁ sideOfTet dStarVerts
        wallTris Ψ_wall rimSegs →
      (∀ u ∈ DVerts, ∀ b : Bool,
        ZHResidualCapComplexData K₁ DVerts qPos sideOfTet puncData rimSegs
          u b (resFlags u b) (bdryChain u b)) →
      (∀ u ∈ DVerts, ∀ b : Bool,
        ZHConeSlicedChartData K₁ rimSegs u b (resFlags u b) (bdryChain u b)
          (alphas u b) (Q_hat u b) (P_list u b) (Θ_inv u b)) →
      ∃ (lidTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
        (Ψ_lid : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ)),
        ZHValidLidCapFamily K₁ DVerts qPos dTris sideOfTet Ψ_wall lidTris Ψ_lid :=
by
  classical
  intro hOverlay N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData
    wallTris Ψ_wall rimSegs resFlags bdryChain alphas Q_hat P_list Θ_inv
    hConf hSide hWall hRes hSlice

  
  have hHull3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (A B C x : E),
      x ∈ convexHull ℝ ({A, B, C} : Set E) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          x = α • A + β • B + γ • C := by
    intro E _ _ A B C x
    constructor
    · intro hx
      let S : Set E := {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        q = α • A + β • B + γ • C}
      have hSub : ({A, B, C} : Set E) ⊆ S := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      have hConv : Convex ℝ S := by
        rintro q₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, rfl⟩
          q₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, rfl⟩ s t hs ht hst
        refine ⟨s * a₀ + t * b₀, s * a₁ + t * b₁, s * a₂ + t * b₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        simp only [smul_add, add_smul, mul_smul]
        abel
      exact convexHull_min hSub hConv hx
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hA : A ∈ convexHull ℝ ({A, B, C} : Set E) := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ convexHull ℝ ({A, B, C} : Set E) := subset_convexHull ℝ _ (by simp)
      have hC : C ∈ convexHull ℝ ({A, B, C} : Set E) := subset_convexHull ℝ _ (by simp)
      have hConv : Convex ℝ (convexHull ℝ ({A, B, C} : Set E)) := convex_convexHull ℝ _
      rcases eq_or_lt_of_le (add_nonneg hβ hγ) with hbc0 | hbc_pos
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        rw [hα1, hβ0, hγ0]
        simpa using hA
      · have hne : β + γ ≠ 0 := ne_of_gt hbc_pos
        let q : E := (β / (β + γ)) • B + (γ / (β + γ)) • C
        have hq : q ∈ convexHull ℝ ({A, B, C} : Set E) :=
          hConv hB hC (div_nonneg hβ (le_of_lt hbc_pos))
            (div_nonneg hγ (le_of_lt hbc_pos)) (by field_simp [hne])
        have hcomb : α • A + (β + γ) • q ∈ convexHull ℝ ({A, B, C} : Set E) :=
          hConv hA hq hα (le_of_lt hbc_pos) (by linarith)
        have hq_exp : α • A + (β + γ) • q = α • A + β • B + γ • C := by
          dsimp [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne,
            mul_div_cancel₀ _ hne, add_assoc]
        rwa [hq_exp] at hcomb

  
  have hCramer2D : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      (∀ x : ℝ × ℝ, pcr_bary0 T x • T.1 + pcr_bary1 T x • T.2.1 + pcr_bary2 T x • T.2.2 = x) ∧
      (∀ α β γ : ℝ, α + β + γ = 1 →
        let x := α • T.1 + β • T.2.1 + γ • T.2.2
        pcr_bary0 T x = α ∧ pcr_bary1 T x = β ∧ pcr_bary2 T x = γ) ∧
      triInt2D T = {y : ℝ × ℝ | 0 < pcr_bary0 T y ∧ 0 < pcr_bary1 T y ∧ 0 < pcr_bary2 T y} ∧
      triInt2D T ⊆ interior (triHull2D T) := by
    intro T hDet
    set D := det2D (T.2.1 - T.1) (T.2.2 - T.1)
    have hD_ne : D ≠ 0 := ne_of_gt hDet
    have hRecon : ∀ x : ℝ × ℝ,
        pcr_bary0 T x • T.1 + pcr_bary1 T x • T.2.1 + pcr_bary2 T x • T.2.2 = x := by
      intro x
      ext
      · apply mul_right_cancel₀ hD_ne
        change ((1 - det2D (x - T.1) (T.2.2 - T.1) / D - det2D (T.2.1 - T.1) (x - T.1) / D) * T.1.1 +
          (det2D (x - T.1) (T.2.2 - T.1) / D) * T.2.1.1 +
          (det2D (T.2.1 - T.1) (x - T.1) / D) * T.2.2.1) * D = x.1 * D
        have hlin : ((1 - det2D (x - T.1) (T.2.2 - T.1) / D - det2D (T.2.1 - T.1) (x - T.1) / D) * T.1.1 +
            (det2D (x - T.1) (T.2.2 - T.1) / D) * T.2.1.1 +
            (det2D (T.2.1 - T.1) (x - T.1) / D) * T.2.2.1) * D =
            T.1.1 * D + (det2D (x - T.1) (T.2.2 - T.1) / D * D) * (T.2.1.1 - T.1.1) +
            (det2D (T.2.1 - T.1) (x - T.1) / D * D) * (T.2.2.1 - T.1.1) := by ring
        rw [hlin, div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne]
        dsimp [D, det2D]; ring
      · apply mul_right_cancel₀ hD_ne
        change ((1 - det2D (x - T.1) (T.2.2 - T.1) / D - det2D (T.2.1 - T.1) (x - T.1) / D) * T.1.2 +
          (det2D (x - T.1) (T.2.2 - T.1) / D) * T.2.1.2 +
          (det2D (T.2.1 - T.1) (x - T.1) / D) * T.2.2.2) * D = x.2 * D
        have hlin : ((1 - det2D (x - T.1) (T.2.2 - T.1) / D - det2D (T.2.1 - T.1) (x - T.1) / D) * T.1.2 +
            (det2D (x - T.1) (T.2.2 - T.1) / D) * T.2.1.2 +
            (det2D (T.2.1 - T.1) (x - T.1) / D) * T.2.2.2) * D =
            T.1.2 * D + (det2D (x - T.1) (T.2.2 - T.1) / D * D) * (T.2.1.2 - T.1.2) +
            (det2D (T.2.1 - T.1) (x - T.1) / D * D) * (T.2.2.2 - T.1.2) := by ring
        rw [hlin, div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne]
        dsimp [D, det2D]; ring
    have hUniq : ∀ α β γ : ℝ, α + β + γ = 1 →
        let x := α • T.1 + β • T.2.1 + γ • T.2.2
        pcr_bary0 T x = α ∧ pcr_bary1 T x = β ∧ pcr_bary2 T x = γ := by
      intro α β γ hsum
      have hα_eq : α = 1 - β - γ := by linarith
      have hb1 : pcr_bary1 T (α • T.1 + β • T.2.1 + γ • T.2.2) = β := by
        apply mul_right_cancel₀ hD_ne
        change (det2D ((α • T.1 + β • T.2.1 + γ • T.2.2) - T.1) (T.2.2 - T.1) / D) * D = β * D
        rw [div_mul_cancel₀ _ hD_ne, hα_eq]
        dsimp [D, det2D]; ring
      have hb2 : pcr_bary2 T (α • T.1 + β • T.2.1 + γ • T.2.2) = γ := by
        apply mul_right_cancel₀ hD_ne
        change (det2D (T.2.1 - T.1) ((α • T.1 + β • T.2.1 + γ • T.2.2) - T.1) / D) * D = γ * D
        rw [div_mul_cancel₀ _ hD_ne, hα_eq]
        dsimp [D, det2D]; ring
      refine ⟨?_, hb1, hb2⟩
      unfold pcr_bary0
      rw [hb1, hb2, hα_eq]
    let U_T : Set (ℝ × ℝ) := {y | 0 < pcr_bary0 T y ∧ 0 < pcr_bary1 T y ∧ 0 < pcr_bary2 T y}
    have hEqInt : triInt2D T = U_T := by
      ext y
      constructor
      · rintro ⟨hy_hull, hy_not_edge⟩
        obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hHull3 T.1 T.2.1 T.2.2 y).mp hy_hull
        obtain ⟨hb0, hb1, hb2⟩ := hUniq α β γ hsum
        have hα_pos : 0 < α := by
          rcases eq_or_lt_of_le hα with rfl | hpos
          · exfalso; apply hy_not_edge; left; right
            rw [segment_eq_image]
            refine ⟨γ, ⟨hγ, by linarith⟩, ?_⟩
            have hβ1 : β = 1 - γ := by linarith
            rw [hβ1]; ext <;> simp
          · exact hpos
        have hβ_pos : 0 < β := by
          rcases eq_or_lt_of_le hβ with rfl | hpos
          · exfalso; apply hy_not_edge; right
            rw [segment_eq_image]
            refine ⟨α, ⟨hα, by linarith⟩, ?_⟩
            have hγ1 : γ = 1 - α := by linarith
            rw [hγ1]; ext <;> simp <;> ring
          · exact hpos
        have hγ_pos : 0 < γ := by
          rcases eq_or_lt_of_le hγ with rfl | hpos
          · exfalso; apply hy_not_edge; left; left
            rw [segment_eq_image]
            refine ⟨β, ⟨hβ, by linarith⟩, ?_⟩
            have hα1 : α = 1 - β := by linarith
            rw [hα1]; ext <;> simp
          · exact hpos
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨hb0, hb1, hb2⟩
        refine ⟨?_, ?_⟩
        · rw [triHull2D, hHull3]
          exact ⟨pcr_bary0 T y, pcr_bary1 T y, pcr_bary2 T y,
            le_of_lt hb0, le_of_lt hb1, le_of_lt hb2,
            by unfold pcr_bary0; ring, (hRecon y).symm⟩
        · rintro ((h_ab | h_bc) | h_ca)
          · rw [segment_eq_image] at h_ab
            rcases h_ab with ⟨θ, _, rfl⟩
            have h := (hUniq (1 - θ) θ 0 (by ring)).2.2
            have hy_eq : (1 - θ) • T.1 + θ • T.2.1 + (0 : ℝ) • T.2.2 = (1 - θ) • T.1 + θ • T.2.1 := by simp
            rw [hy_eq] at h; linarith
          · rw [segment_eq_image] at h_bc
            rcases h_bc with ⟨θ, _, rfl⟩
            have h := (hUniq 0 (1 - θ) θ (by ring)).1
            have hy_eq : (0 : ℝ) • T.1 + (1 - θ) • T.2.1 + θ • T.2.2 = (1 - θ) • T.2.1 + θ • T.2.2 := by simp
            rw [hy_eq] at h; linarith
          · rw [segment_eq_image] at h_ca
            rcases h_ca with ⟨θ, _, rfl⟩
            have h := (hUniq θ 0 (1 - θ) (by ring)).2.1
            have hy_eq : θ • T.1 + (0 : ℝ) • T.2.1 + (1 - θ) • T.2.2 = (1 - θ) • T.2.2 + θ • T.1 := by
              ext <;> simp <;> ring
            rw [hy_eq] at h; linarith
    have hCont1 : Continuous (pcr_bary1 T) := by unfold pcr_bary1 det2D; continuity
    have hCont2 : Continuous (pcr_bary2 T) := by unfold pcr_bary2 det2D; continuity
    have hCont0 : Continuous (pcr_bary0 T) := by
      unfold pcr_bary0; exact (continuous_const.sub hCont1).sub hCont2
    have hOpenU : IsOpen U_T :=
      (isOpen_lt continuous_const hCont0).inter
        ((isOpen_lt continuous_const hCont1).inter (isOpen_lt continuous_const hCont2))
    have hSubHull : U_T ⊆ triHull2D T := by
      rw [← hEqInt]; exact fun _ hy => hy.1
    exact ⟨hRecon, hUniq, hEqInt, hEqInt ▸ interior_maximal hSubHull hOpenU⟩

  
  have hUnitSubdiv : ∀ (ts : List ℝ),
      ts ≠ [] →
      (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) →
      (∀ m : ℕ, ∀ hm : m + 1 < ts.length, ts[m]'(Nat.lt_of_succ_lt hm) < ts[m + 1]'hm) →
      (∀ t ∈ ts, 0 ≤ t ∧ t < 1) →
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ∃ m : Fin ts.length, ∃ β ∈ Set.Icc (0 : ℝ) 1,
          let t_lo := ts[m.val]'m.isLt
          let t_hi := if hm : m.val + 1 < ts.length then ts[m.val + 1]'hm else 1
          (1 - β) * t_lo + β * t_hi = α := by
    intro ts hne h0_eq hmono hbounds α hα
    have hpos : 0 < ts.length := List.length_pos_of_ne_nil hne
    let S : Finset (Fin ts.length) := Finset.univ.filter (fun k => ts[k.val]'k.isLt ≤ α)
    have h0_mem : (⟨0, hpos⟩ : Fin ts.length) ∈ S := by
      simp [S, h0_eq hpos, hα.1]
    let m : Fin ts.length := S.max' ⟨⟨0, hpos⟩, h0_mem⟩
    have hm_S : m ∈ S := Finset.max'_mem S ⟨⟨0, hpos⟩, h0_mem⟩
    have ht_lo_le : ts[m.val]'m.isLt ≤ α := (Finset.mem_filter.mp hm_S).2
    set t_lo := ts[m.val]'m.isLt
    set t_hi : ℝ := if hm : m.val + 1 < ts.length then ts[m.val + 1]'hm else 1
    have hlo_lt_hi : t_lo < t_hi := by
      dsimp [t_hi]
      split_ifs with hm
      · exact hmono m.val hm
      · exact (hbounds t_lo (List.getElem_mem _)).2
    have hα_le_hi : α ≤ t_hi := by
      dsimp [t_hi]
      split_ifs with hm
      · by_contra hgt
        have hgt' : ts[m.val + 1]'hm < α := not_le.mp hgt
        have hm1_S : (⟨m.val + 1, hm⟩ : Fin ts.length) ∈ S := by
          simp [S, le_of_lt hgt']
        have hle : (⟨m.val + 1, hm⟩ : Fin ts.length) ≤ m := Finset.le_max' S _ hm1_S
        have hle_val : m.val + 1 ≤ m.val := hle
        omega
      · exact hα.2
    let β : ℝ := (α - t_lo) / (t_hi - t_lo)
    have hdiff_pos : 0 < t_hi - t_lo := by linarith
    have hdiff_ne : t_hi - t_lo ≠ 0 := ne_of_gt hdiff_pos
    refine ⟨m, β, ⟨div_nonneg (by linarith) (le_of_lt hdiff_pos),
      (div_le_one hdiff_pos).mpr (by linarith)⟩, ?_⟩
    dsimp [β]
    field_simp [hdiff_ne]
    ring

  
  obtain ⟨_, _, _, _, _, _, _, hCard4, _, _, _, _, hSq, hInjQ, hDVerts, hDiskTris,
    _, _, _, _, _, hBdrySegIff, _, _⟩ := hConf
  have hVertSq_all : ∀ τ ∈ dTris, ∀ x ∈ dTriFinset τ, qPos x ∈ closedSquare2 1 := by
    intro τ hτ x hx
    rw [hSq.2.2]
    refine ⟨(qPos τ.1, qPos τ.2.1, qPos τ.2.2), List.mem_map.mpr ⟨τ, hτ, rfl⟩, subset_convexHull ℝ _ ?_⟩
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  have hCent_lt_all : ∀ τ ∈ dTris, |(dTriCentroid2D qPos τ).1| < 1 ∧ |(dTriCentroid2D qPos τ).2| < 1 := by
    intro τ hτ
    have hdet_τ : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) :=
      hSq.1 _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
    have hq1_sq : qPos τ.1 ∈ closedSquare2 1 := hVertSq_all τ hτ τ.1 (by simp [dTriFinset])
    have hq2_sq : qPos τ.2.1 ∈ closedSquare2 1 := hVertSq_all τ hτ τ.2.1 (by simp [dTriFinset])
    have hq3_sq : qPos τ.2.2 ∈ closedSquare2 1 := hVertSq_all τ hτ τ.2.2 (by simp [dTriFinset])
    rcases abs_le.mp hq1_sq.1 with ⟨hq1x_lo, hq1x_hi⟩
    rcases abs_le.mp hq1_sq.2 with ⟨hq1y_lo, hq1y_hi⟩
    rcases abs_le.mp hq2_sq.1 with ⟨hq2x_lo, hq2x_hi⟩
    rcases abs_le.mp hq2_sq.2 with ⟨hq2y_lo, hq2y_hi⟩
    rcases abs_le.mp hq3_sq.1 with ⟨hq3x_lo, hq3x_hi⟩
    rcases abs_le.mp hq3_sq.2 with ⟨hq3y_lo, hq3y_hi⟩
    unfold dTriCentroid2D
    dsimp
    constructor
    · rw [abs_lt]; constructor
      · by_contra hle
        have he1 : (qPos τ.1).1 = -1 := by linarith
        have he2 : (qPos τ.2.1).1 = -1 := by linarith
        have he3 : (qPos τ.2.2).1 = -1 := by linarith
        unfold det2D at hdet_τ; dsimp at hdet_τ
        rw [he1, he2, he3] at hdet_τ; linarith
      · by_contra hge
        have he1 : (qPos τ.1).1 = 1 := by linarith
        have he2 : (qPos τ.2.1).1 = 1 := by linarith
        have he3 : (qPos τ.2.2).1 = 1 := by linarith
        unfold det2D at hdet_τ; dsimp at hdet_τ
        rw [he1, he2, he3] at hdet_τ; linarith
    · rw [abs_lt]; constructor
      · by_contra hle
        have he1 : (qPos τ.1).2 = -1 := by linarith
        have he2 : (qPos τ.2.1).2 = -1 := by linarith
        have he3 : (qPos τ.2.2).2 = -1 := by linarith
        unfold det2D at hdet_τ; dsimp at hdet_τ
        rw [he1, he2, he3] at hdet_τ; linarith
      · by_contra hge
        have he1 : (qPos τ.1).2 = 1 := by linarith
        have he2 : (qPos τ.2.1).2 = 1 := by linarith
        have he3 : (qPos τ.2.2).2 = 1 := by linarith
        unfold det2D at hdet_τ; dsimp at hdet_τ
        rw [he1, he2, he3] at hdet_τ; linarith
  have hStar_qu_sq : ∀ u ∈ DVerts, qPos u ∈ closedSquare2 1 := by
    intro u hu
    obtain ⟨τ, hτ, hu_τ⟩ := (hDVerts u).mp hu
    exact hVertSq_all τ hτ u hu_τ
  have hStar_gam_sub : ∀ u : Fin K₁.n, dualGammaInt2D qPos dTris u ⊆ dualStar2D qPos dTris u := by
    rintro u p ⟨τ, hτ, hu_τ, v, hv_diff, hp_seg⟩
    refine ⟨τ, hτ, hu_τ, v, hv_diff, ?_⟩
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hp_seg
  have hStar_lt1_perim : ∀ u ∈ DVerts, max (|(qPos u).1|) (|(qPos u).2|) < 1 →
      ∀ p ∈ dualStar2D qPos dTris u, max (|p.1|) (|p.2|) < 1 := by
    intro u _ hLt1 p ⟨τ, hτ, _, v, hv_diff, hp_tri⟩
    obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμ_sum, hp_eq⟩ := (hHull3 _ _ _ p).mp hp_tri
    have hux_lt : |(qPos u).1| < 1 := (max_lt_iff.mp hLt1).1
    have huy_lt : |(qPos u).2| < 1 := (max_lt_iff.mp hLt1).2
    have hqv_sq : qPos v ∈ closedSquare2 1 := hVertSq_all τ hτ v (Finset.mem_sdiff.mp hv_diff).1
    have hCent := hCent_lt_all τ hτ
    set mid := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
    have hmidx_lt : |mid.1| < 1 := by
      dsimp [mid]; rw [abs_lt]
      rcases abs_lt.mp hux_lt with ⟨h1, h2⟩
      rcases abs_le.mp hqv_sq.1 with ⟨h3, h4⟩
      exact ⟨by linarith, by linarith⟩
    have hmidy_lt : |mid.2| < 1 := by
      dsimp [mid]; rw [abs_lt]
      rcases abs_lt.mp huy_lt with ⟨h1, h2⟩
      rcases abs_le.mp hqv_sq.2 with ⟨h3, h4⟩
      exact ⟨by linarith, by linarith⟩
    let rx : ℝ := max (max (|(qPos u).1|) (|mid.1|)) (|(dTriCentroid2D qPos τ).1|)
    have hrx_lt : rx < 1 := max_lt (max_lt hux_lt hmidx_lt) hCent.1
    have hux_rx : |(qPos u).1| ≤ rx := le_trans (le_max_left _ _) (le_max_left _ _)
    have hmx_rx : |mid.1| ≤ rx := le_trans (le_max_right _ _) (le_max_left _ _)
    have hcx_rx : |(dTriCentroid2D qPos τ).1| ≤ rx := le_max_right _ _
    let ry : ℝ := max (max (|(qPos u).2|) (|mid.2|)) (|(dTriCentroid2D qPos τ).2|)
    have hry_lt : ry < 1 := max_lt (max_lt huy_lt hmidy_lt) hCent.2
    have huy_ry : |(qPos u).2| ≤ ry := le_trans (le_max_left _ _) (le_max_left _ _)
    have hmy_ry : |mid.2| ≤ ry := le_trans (le_max_right _ _) (le_max_left _ _)
    have hcy_ry : |(dTriCentroid2D qPos τ).2| ≤ ry := le_max_right _ _
    have hpx_lt : |p.1| < 1 := by
      have hp1 : p.1 = μ₀ * (qPos u).1 + μ₁ * mid.1 + μ₂ * (dTriCentroid2D qPos τ).1 := by
        rw [hp_eq]; rfl
      rw [hp1]
      calc |μ₀ * (qPos u).1 + μ₁ * mid.1 + μ₂ * (dTriCentroid2D qPos τ).1|
          ≤ |μ₀ * (qPos u).1 + μ₁ * mid.1| + |μ₂ * (dTriCentroid2D qPos τ).1| := abs_add_le _ _
        _ ≤ |μ₀ * (qPos u).1| + |μ₁ * mid.1| + |μ₂ * (dTriCentroid2D qPos τ).1| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = μ₀ * |(qPos u).1| + μ₁ * |mid.1| + μ₂ * |(dTriCentroid2D qPos τ).1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ₀, abs_of_nonneg hμ₁, abs_of_nonneg hμ₂]
        _ ≤ (μ₀ + μ₁ + μ₂) * rx := by nlinarith
        _ < 1 := by rw [hμ_sum, one_mul]; exact hrx_lt
    have hpy_lt : |p.2| < 1 := by
      have hp2 : p.2 = μ₀ * (qPos u).2 + μ₁ * mid.2 + μ₂ * (dTriCentroid2D qPos τ).2 := by
        rw [hp_eq]; rfl
      rw [hp2]
      calc |μ₀ * (qPos u).2 + μ₁ * mid.2 + μ₂ * (dTriCentroid2D qPos τ).2|
          ≤ |μ₀ * (qPos u).2 + μ₁ * mid.2| + |μ₂ * (dTriCentroid2D qPos τ).2| := abs_add_le _ _
        _ ≤ |μ₀ * (qPos u).2| + |μ₁ * mid.2| + |μ₂ * (dTriCentroid2D qPos τ).2| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = μ₀ * |(qPos u).2| + μ₁ * |mid.2| + μ₂ * |(dTriCentroid2D qPos τ).2| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ₀, abs_of_nonneg hμ₁, abs_of_nonneg hμ₂]
        _ ≤ (μ₀ + μ₁ + μ₂) * ry := by nlinarith
        _ < 1 := by rw [hμ_sum, one_mul]; exact hry_lt
    exact max_lt hpx_lt hpy_lt

  
  have hSeam : ∀ u ∈ DVerts, ∀ b : Bool,
      let z_b : ℝ := if b then 1 else -1
      ∀ (w : Fin K₁.n) (s₂ : Finset (Fin K₁.n))
        (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (z : Fin K₁.n → ℝ),
        w ∉ DVerts → w ≠ u → t₁ ∈ K₁.tets → sideOfTet t₁ = b →
        ({u, w} : Finset (Fin K₁.n)) ⊂ s₂ → s₂ ⊂ tetFinset t₁ →
        z ∈ convexHull ℝ ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
          simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) →
        ((∃ y_w ∈ dualWall3D qPos dTris u b, z = Ψ_wall u b y_w) →
          ∃ p₀ ∈ dualGammaInt2D qPos dTris u, Ψ_wall u b (BraidClosure.mkR3 p₀.1 p₀.2 z_b) = z) ∧
        (∀ v ∈ DVerts, v ≠ u → z ∈ zhDualStarCarrier3D K₁ v →
          ∃ p₀ ∈ dualGammaInt2D qPos dTris u, Ψ_wall u b (BraidClosure.mkR3 p₀.1 p₀.2 z_b) = z) := by
    intro u hu b z_b w s₂ t₁ z hw_notD hwu ht₁ hside₁ huw_s2 hs2_t1 hz_hull
    have hChainCard : ∀ (x₀ : Fin K₁.n) (s : Finset (Fin K₁.n))
        (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        x₀ ≠ u → ({u, x₀} : Finset (Fin K₁.n)) ⊂ s → s ⊂ tetFinset t →
        ({u, x₀} : Finset (Fin K₁.n)).card = 2 ∧ s.card = 3 ∧ (tetFinset t).card = 4 := by
      intro x₀ s t hx₀ hs₁ hs₂
      have hc2 : ({u, x₀} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hx₀.symm
      have hlt1 : 2 < s.card := hc2 ▸ Finset.card_lt_card hs₁
      have hlt2 : s.card < (tetFinset t).card := Finset.card_lt_card hs₂
      have hle4 : (tetFinset t).card ≤ 4 := by
        unfold tetFinset
        calc ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₁.n)).card
            ≤ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({t.2.2.1, t.2.2.2} : Finset (Fin K₁.n)).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ ({t.2.2.2} : Finset (Fin K₁.n)).card + 1 + 1 + 1 :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
          _ = 4 := by simp
      exact ⟨hc2, by omega, by omega⟩
    obtain ⟨hc_uw, hc_s2, hc_t1⟩ := hChainCard w s₂ t₁ hwu huw_s2 hs2_t1
    obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, ha_sum, hz_eq⟩ := (hHull3 _ _ _ z).mp hz_hull
    have hu_uw : u ∈ ({u, w} : Finset (Fin K₁.n)) := by simp
    have hw_uw : w ∈ ({u, w} : Finset (Fin K₁.n)) := by simp
    have hu_s2 : u ∈ s₂ := huw_s2.1 hu_uw
    have hw_s2 : w ∈ s₂ := huw_s2.1 hw_uw
    have hu_t1 : u ∈ tetFinset t₁ := hs2_t1.1 hu_s2
    have hw_t1 : w ∈ tetFinset t₁ := hs2_t1.1 hw_s2
    have hzu : z u = a₁ / 2 + a₂ / 3 + a₃ / 4 := by
      rw [hz_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
        hu_uw, hu_s2, hu_t1, ↓reduceIte, hc_uw, hc_s2, hc_t1]
      norm_num; ring
    have hzw : z w = a₁ / 2 + a₂ / 3 + a₃ / 4 := by
      rw [hz_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
        hw_uw, hw_s2, hw_t1, ↓reduceIte, hc_uw, hc_s2, hc_t1]
      norm_num; ring
    have hzw_pos : 0 < z w := by linarith
    have hzu_eq_zw : z u = z w := hzu.trans hzw.symm
    
    have hCollarHit : ∀ (t_star : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
        (v_star w_star : Fin K₁.n) (μ₂ μ₃ : ℝ),
        t_star ∈ K₁.tets → sideOfTet t_star = b → (tetFinset t_star).card = 4 →
        u ∈ tetFinset t_star → v_star ∈ tetFinset t_star → v_star ∈ DVerts → v_star ≠ u →
        w_star ∈ tetFinset t_star → w_star ∉ DVerts →
        0 ≤ μ₂ → 0 ≤ μ₃ → μ₂ + μ₃ = 1 →
        z = μ₂ • simpBarycenter K₁.n {u, v_star, w_star} +
            μ₃ • simpBarycenter K₁.n (tetFinset t_star) →
        ∃ p₀ ∈ dualGammaInt2D qPos dTris u,
          Ψ_wall u b (BraidClosure.mkR3 p₀.1 p₀.2 z_b) = z := by
      intro t_star v_star w_star μ₂ μ₃ ht_s hside_s hcard_t hu_ts hv_ts hv_D hv_ne_u
        hw_ts hw_nD hμ₂ hμ₃ hμ23 hz_comb
      have hw_ne_u : w_star ≠ u := fun h => hw_nD (h ▸ hu)
      have hw_ne_v : w_star ≠ v_star := fun h => hw_nD (h ▸ hv_D)
      have hc_uvw : ({u, v_star, w_star} : Finset (Fin K₁.n)).card = 3 := by
        have h1 : u ∉ ({v_star, w_star} : Finset (Fin K₁.n)) := by simp [hv_ne_u.symm, hw_ne_u.symm]
        rw [Finset.card_insert_of_notMem h1, Finset.card_pair hw_ne_v.symm]
      have hne_sets : ({u, v_star, w_star} : Finset (Fin K₁.n)) ≠ tetFinset t_star := by
        intro hEq
        have := congrArg Finset.card hEq
        omega
      have hRim := (hWall u hu b).2.2.2.2.2.2.2.2.2.2
      obtain ⟨k, hk_pair, _⟩ := hRim.2.2.2.2.2.2.2.2.1 t_star ht_s hside_s hu_ts
        v_star hv_ts hv_D hv_ne_u w_star hw_ts hw_nD
      set seg := (rimSegs u b)[k.val]'k.isLt
      have hseg_mem : seg ∈ rimSegs u b := List.getElem_mem _
      have hGamEq := hRim.2.1
      have hEval := (hRim.2.2.2.2.2.2.2.2.2 seg hseg_mem).2.2.2
      have hPairCases : (seg.2.2.1 = {u, v_star, w_star} ∧ seg.2.2.2 = tetFinset t_star) ∨
          (seg.2.2.1 = tetFinset t_star ∧ seg.2.2.2 = {u, v_star, w_star}) := by
        have h1 : seg.2.2.1 ∈ ({seg.2.2.1, seg.2.2.2} : Set (Finset (Fin K₁.n))) := by simp
        rw [hk_pair] at h1
        rcases h1 with h1a | h1b
        · left
          refine ⟨h1a, ?_⟩
          have h2 : tetFinset t_star ∈ ({({u, v_star, w_star} : Finset (Fin K₁.n)), tetFinset t_star} :
              Set (Finset (Fin K₁.n))) := by simp
          rw [← hk_pair] at h2
          rcases h2 with h2a | h2b
          · exfalso; exact hne_sets (h1a.symm.trans h2a.symm)
          · exact h2b.symm
        · right
          have h1b' : seg.2.2.1 = tetFinset t_star := h1b
          refine ⟨h1b', ?_⟩
          have h2 : ({u, v_star, w_star} : Finset (Fin K₁.n)) ∈
              ({({u, v_star, w_star} : Finset (Fin K₁.n)), tetFinset t_star} :
                Set (Finset (Fin K₁.n))) := by simp
          rw [← hk_pair] at h2
          rcases h2 with h2a | h2b
          · exfalso; exact hne_sets (h2a.trans h1b')
          · exact h2b.symm
      rcases hPairCases with ⟨hsa, hsb⟩ | ⟨hsa, hsb⟩
      · let p₀ : ℝ × ℝ := (1 - μ₃) • seg.1 + μ₃ • seg.2.1
        have hp₀_seg : p₀ ∈ segment ℝ seg.1 seg.2.1 := by
          rw [segment_eq_image]; exact ⟨μ₃, ⟨hμ₃, by linarith⟩, rfl⟩
        have hp₀_gam : p₀ ∈ dualGammaInt2D qPos dTris u := by
          rw [hGamEq]; exact Set.mem_iUnion₂.mpr ⟨seg, hseg_mem, hp₀_seg⟩
        refine ⟨p₀, hp₀_gam, ?_⟩
        have hΨ := hEval μ₃ ⟨hμ₃, by linarith⟩
        dsimp only at hΨ
        rw [hΨ, hsa, hsb, hz_comb]
        have h1m : 1 - μ₃ = μ₂ := by linarith
        rw [h1m]
      · let p₀ : ℝ × ℝ := (1 - μ₂) • seg.1 + μ₂ • seg.2.1
        have hp₀_seg : p₀ ∈ segment ℝ seg.1 seg.2.1 := by
          rw [segment_eq_image]; exact ⟨μ₂, ⟨hμ₂, by linarith⟩, rfl⟩
        have hp₀_gam : p₀ ∈ dualGammaInt2D qPos dTris u := by
          rw [hGamEq]; exact Set.mem_iUnion₂.mpr ⟨seg, hseg_mem, hp₀_seg⟩
        refine ⟨p₀, hp₀_gam, ?_⟩
        have hΨ := hEval μ₂ ⟨hμ₂, by linarith⟩
        dsimp only at hΨ
        rw [hΨ, hsa, hsb, hz_comb]
        have h1m : 1 - μ₂ = μ₃ := by linarith
        rw [h1m, add_comm]
    refine ⟨?_, ?_⟩
    · rintro ⟨y_w, hy_w, hz_w⟩
      have hy_un : y_w ∈ ⋃ F ∈ wallTris u b, surfTriHull F := by
        rw [← (hWall u hu b).1]; exact hy_w
      obtain ⟨F_w, hF_w, hy_Fw⟩ := Set.mem_iUnion₂.mp hy_un
      obtain ⟨_, v', s'₂, t'₁, hv'_D, hv'_ne_u, ht'₁, hside'₁, huv'_s2, hs'2_t1, hSub_w⟩ :=
        (hWall u hu b).2.2.2.2.2.1 F_w hF_w
      have hz_whull : z ∈ convexHull ℝ ({simpBarycenter K₁.n {u, v'}, simpBarycenter K₁.n s'₂,
          simpBarycenter K₁.n (tetFinset t'₁)} : Set (Fin K₁.n → ℝ)) := by
        rw [hz_w]; exact hSub_w ⟨y_w, hy_Fw, rfl⟩
      obtain ⟨hc_uv', hc_s'2, hc_t'1⟩ := hChainCard v' s'₂ t'₁ hv'_ne_u huv'_s2 hs'2_t1
      obtain ⟨μ₁, μ₂, μ₃, hμ₁, hμ₂, hμ₃, hμ_sum, hz_weq⟩ := (hHull3 _ _ _ z).mp hz_whull
      have hu_uv' : u ∈ ({u, v'} : Finset (Fin K₁.n)) := by simp
      have hu_s'2 : u ∈ s'₂ := huv'_s2.1 hu_uv'
      have hu_t'1 : u ∈ tetFinset t'₁ := hs'2_t1.1 hu_s'2
      have hv'_t'1 : v' ∈ tetFinset t'₁ := hs'2_t1.1 (huv'_s2.1 (by simp))
      have hw_not_uv' : w ∉ ({u, v'} : Finset (Fin K₁.n)) := by
        simp [hwu, show w ≠ v' from fun h => hw_notD (h ▸ hv'_D)]
      have hw_in_t'1 : w ∈ tetFinset t'₁ := by
        by_contra hnot
        have hw_not_s'2 : w ∉ s'₂ := fun hs => hnot (hs'2_t1.1 hs)
        have hzw0 : z w = 0 := by
          rw [hz_weq]
          simp [simpBarycenter, hw_not_uv', hw_not_s'2, hnot]
        linarith
      have hzu_w : z u = μ₁ / 2 + μ₂ / 3 + μ₃ / 4 := by
        rw [hz_weq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
          hu_uv', hu_s'2, hu_t'1, ↓reduceIte, hc_uv', hc_s'2, hc_t'1]
        norm_num; ring
      have hzw_w : z w = μ₂ * simpBarycenter K₁.n s'₂ w + μ₃ / 4 := by
        rw [hz_weq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
          hw_not_uv', hw_in_t'1, ↓reduceIte, hc_t'1, hc_s'2]
        norm_num; ring
      have hbs2_le : simpBarycenter K₁.n s'₂ w ≤ 1 / 3 := by
        unfold simpBarycenter
        rw [hc_s'2]; split_ifs <;> norm_num
      have hdiff0 : μ₁ / 2 + μ₂ * (1 / 3 - simpBarycenter K₁.n s'₂ w) = 0 := by linarith
      have hterm2_nn : 0 ≤ μ₂ * (1 / 3 - simpBarycenter K₁.n s'₂ w) :=
        mul_nonneg hμ₂ (by linarith)
      have hμ₁_zero : μ₁ = 0 := by linarith
      have hz_red : z = μ₂ • simpBarycenter K₁.n {u, v', w} +
          μ₃ • simpBarycenter K₁.n (tetFinset t'₁) := by
        rcases eq_or_lt_of_le hμ₂ with rfl | hμ₂_pos
        · rw [hz_weq, hμ₁_zero]; simp
        · have hbs2_eq : simpBarycenter K₁.n s'₂ w = 1 / 3 := by nlinarith
          have hw_in_s'2 : w ∈ s'₂ := by
            by_contra hni
            simp [simpBarycenter, hni] at hbs2_eq
          have hsub3 : ({u, v', w} : Finset (Fin K₁.n)) ⊆ s'₂ := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hu_s'2
            · exact huv'_s2.1 (by simp)
            · exact hw_in_s'2
          have hcard3 : ({u, v', w} : Finset (Fin K₁.n)).card = 3 := by
            have h1 : u ∉ ({v', w} : Finset (Fin K₁.n)) := by simp [hv'_ne_u.symm, hwu.symm]
            have h2 : v' ≠ w := fun h => hw_notD (h ▸ hv'_D)
            rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]
          have hs'2_eq : ({u, v', w} : Finset (Fin K₁.n)) = s'₂ :=
            Finset.eq_of_subset_of_card_le hsub3 (by omega)
          rw [hz_weq, hμ₁_zero, zero_smul, zero_add, hs'2_eq]
      exact hCollarHit t'₁ v' w μ₂ μ₃ ht'₁ hside'₁ hc_t'1 hu_t'1 hv'_t'1 hv'_D hv'_ne_u
        hw_in_t'1 hw_notD hμ₂ hμ₃ (by linarith) hz_red
    · intro v hv_D hvu hz_star
      have hzu_le_zv : z u ≤ z v := hz_star.2 u
      have hv_pos : 0 < z v := by linarith
      have hv_not_uw : v ∉ ({u, w} : Finset (Fin K₁.n)) := by
        simp [hvu, show v ≠ w from fun h => hw_notD (h ▸ hv_D)]
      have hv_in_t1 : v ∈ tetFinset t₁ := by
        by_contra hnot
        have hv_not_s2 : v ∉ s₂ := fun hs => hnot (hs2_t1.1 hs)
        have hzv0 : z v = 0 := by
          rw [hz_eq]
          simp [simpBarycenter, hv_not_uw, hv_not_s2, hnot]
        linarith
      have hzv_eq : z v = a₂ * simpBarycenter K₁.n s₂ v + a₃ / 4 := by
        rw [hz_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
          hv_not_uw, hv_in_t1, ↓reduceIte, hc_t1, hc_s2]
        norm_num; ring
      have hbs2_le : simpBarycenter K₁.n s₂ v ≤ 1 / 3 := by
        unfold simpBarycenter
        rw [hc_s2]; split_ifs <;> norm_num
      have hterm2_nn : 0 ≤ a₂ * (1 / 3 - simpBarycenter K₁.n s₂ v) :=
        mul_nonneg ha₂ (by linarith)
      have ha₁_zero : a₁ = 0 := by linarith
      have hz_red : z = a₂ • simpBarycenter K₁.n {u, v, w} +
          a₃ • simpBarycenter K₁.n (tetFinset t₁) := by
        rcases eq_or_lt_of_le ha₂ with rfl | ha₂_pos
        · rw [hz_eq, ha₁_zero]; simp
        · have hbs2_eq : simpBarycenter K₁.n s₂ v = 1 / 3 := by nlinarith
          have hv_in_s2 : v ∈ s₂ := by
            by_contra hni
            simp [simpBarycenter, hni] at hbs2_eq
          have hsub3 : ({u, v, w} : Finset (Fin K₁.n)) ⊆ s₂ := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hu_s2
            · exact hv_in_s2
            · exact hw_s2
          have hcard3 : ({u, v, w} : Finset (Fin K₁.n)).card = 3 := by
            have h1 : u ∉ ({v, w} : Finset (Fin K₁.n)) := by simp [hvu.symm, hwu.symm]
            have h2 : v ≠ w := fun h => hw_notD (h ▸ hv_D)
            rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]
          have hs2_eq : ({u, v, w} : Finset (Fin K₁.n)) = s₂ :=
            Finset.eq_of_subset_of_card_le hsub3 (by omega)
          rw [hz_eq, ha₁_zero, zero_smul, zero_add, hs2_eq]
      exact hCollarHit t₁ v w a₂ a₃ ht₁ hside₁ hc_t1 hu_t1 hv_in_t1 hv_D hvu
        hw_t1 hw_notD ha₂ ha₃ (by linarith) hz_red

  
  let lidLiftTri : Bool → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → R3 × R3 × R3 :=
    fun b d =>
      if b then
        (BraidClosure.mkR3 d.1.1 d.1.2 1,
         BraidClosure.mkR3 d.2.1.1 d.2.1.2 1,
         BraidClosure.mkR3 d.2.2.1 d.2.2.2 1)
      else
        (BraidClosure.mkR3 d.1.1 d.1.2 (-1),
         BraidClosure.mkR3 d.2.2.1 d.2.2.2 (-1),
         BraidClosure.mkR3 d.2.1.1 d.2.1.2 (-1))

  have hStarEval : ∀ (u : Fin K₁.n), u ∈ DVerts →
      ∀ τ ∈ dTris, u ∈ dTriFinset τ → ∀ w ∈ dTriFinset τ \ {u},
      ∀ ν₀ ν₁ ν₂ : ℝ, 0 ≤ ν₀ → 0 ≤ ν₁ → 0 ≤ ν₂ → ν₀ + ν₁ + ν₂ = 1 →
      let q := ν₀ • qPos u + ν₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w) +
        ν₂ • dTriCentroid2D qPos τ
      g₁ q u = ν₀ + ν₁ / 2 + ν₂ / 3 ∧
      g₁ q w = ν₁ / 2 + ν₂ / 3 ∧
      (∀ i : Fin K₁.n, i ≠ u → g₁ q i ≤ ν₁ / 2 + ν₂ / 3) := by
    intro u _ τ hτ hu_τ w hw_diff ν₀ ν₁ ν₂ hν₀ hν₁ hν₂ hν_sum
    set a := τ.1; set b₀ := τ.2.1; set c := τ.2.2
    have hdet : 0 < det2D (qPos b₀ - qPos a) (qPos c - qPos a) :=
      hSq.1 (qPos a, qPos b₀, qPos c) (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
    have hab : a ≠ b₀ := fun h => by rw [h] at hdet; simp [det2D] at hdet
    have hac : a ≠ c := fun h => by rw [h] at hdet; simp [det2D] at hdet
    have hbc : b₀ ≠ c := fun h => by rw [h] at hdet; unfold det2D at hdet; linarith
    have hw_τ : w ∈ dTriFinset τ := (Finset.mem_sdiff.mp hw_diff).1
    have hw_ne_u : w ≠ u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hw_diff).2
    have hu_cases : u = a ∨ u = b₀ ∨ u = c := by
      simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hu_τ
    have hw_cases : w = a ∨ w = b₀ ∨ w = c := by
      simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hw_τ
    let du : Fin K₁.n → ℝ := fun x => if x = u then 1 else 0
    let dw : Fin K₁.n → ℝ := fun x => if x = w then 1 else 0
    have hdu_nn : ∀ x, 0 ≤ du x := fun x => by dsimp [du]; split_ifs <;> norm_num
    have hdw_nn : ∀ x, 0 ≤ dw x := fun x => by dsimp [dw]; split_ifs <;> norm_num
    have hdu_sum : du a + du b₀ + du c = 1 := by
      rcases hu_cases with rfl | rfl | rfl <;>
        simp [du, hab, hac, hab.symm, hbc, hac.symm, hbc.symm]
    have hdw_sum : dw a + dw b₀ + dw c = 1 := by
      rcases hw_cases with rfl | rfl | rfl <;>
        simp [dw, hab, hac, hab.symm, hbc, hac.symm, hbc.symm]
    have hdu_q : du a • qPos a + du b₀ • qPos b₀ + du c • qPos c = qPos u := by
      rcases hu_cases with rfl | rfl | rfl <;>
        simp [du, hab, hac, hab.symm, hbc, hac.symm, hbc.symm]
    have hdw_q : dw a • qPos a + dw b₀ • qPos b₀ + dw c • qPos c = qPos w := by
      rcases hw_cases with rfl | rfl | rfl <;>
        simp [dw, hab, hac, hab.symm, hbc, hac.symm, hbc.symm]
    let α := ν₀ * du a + (ν₁ / 2) * (du a + dw a) + ν₂ / 3
    let β := ν₀ * du b₀ + (ν₁ / 2) * (du b₀ + dw b₀) + ν₂ / 3
    let γ := ν₀ * du c + (ν₁ / 2) * (du c + dw c) + ν₂ / 3
    have hα : 0 ≤ α := by dsimp [α]; nlinarith [hdu_nn a, hdw_nn a]
    have hβ : 0 ≤ β := by dsimp [β]; nlinarith [hdu_nn b₀, hdw_nn b₀]
    have hγ : 0 ≤ γ := by dsimp [γ]; nlinarith [hdu_nn c, hdw_nn c]
    have hαβγ : α + β + γ = 1 := by
      have hlin : α + β + γ = ν₀ * (du a + du b₀ + du c) +
          (ν₁ / 2) * ((du a + du b₀ + du c) + (dw a + dw b₀ + dw c)) + ν₂ := by
        dsimp [α, β, γ]; ring
      rw [hlin, hdu_sum, hdw_sum]; linarith
    set q := ν₀ • qPos u + ν₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w) +
      ν₂ • dTriCentroid2D qPos τ
    have hq_comb : α • qPos a + β • qPos b₀ + γ • qPos c = q := by
      have h1 : (α • qPos a + β • qPos b₀ + γ • qPos c).1 =
          ν₀ * (du a • qPos a + du b₀ • qPos b₀ + du c • qPos c).1 +
          (ν₁ / 2) * (du a • qPos a + du b₀ • qPos b₀ + du c • qPos c).1 +
          (ν₁ / 2) * (dw a • qPos a + dw b₀ • qPos b₀ + dw c • qPos c).1 +
          ν₂ * (dTriCentroid2D qPos τ).1 := by
        dsimp [α, β, γ, dTriCentroid2D]; simp; ring
      have h2 : (α • qPos a + β • qPos b₀ + γ • qPos c).2 =
          ν₀ * (du a • qPos a + du b₀ • qPos b₀ + du c • qPos c).2 +
          (ν₁ / 2) * (du a • qPos a + du b₀ • qPos b₀ + du c • qPos c).2 +
          (ν₁ / 2) * (dw a • qPos a + dw b₀ • qPos b₀ + dw c • qPos c).2 +
          ν₂ * (dTriCentroid2D qPos τ).2 := by
        dsimp [α, β, γ, dTriCentroid2D]; simp; ring
      rw [hdu_q, hdw_q] at h1 h2
      ext
      · rw [h1]; dsimp [q]; simp; ring
      · rw [h2]; dsimp [q]; simp; ring
    have hg_eq : g₁ q = α • simpBarycenter K₁.n {a} + β • simpBarycenter K₁.n {b₀} +
        γ • simpBarycenter K₁.n {c} := by
      rw [← hq_comb]; exact (hDiskTris τ hτ).2.2 α β γ hα hβ hγ hαβγ
    let dτ : Fin K₁.n → ℝ := fun i =>
      (if i = a then 1 else 0) + (if i = b₀ then 1 else 0) + (if i = c then 1 else 0)
    have hdu_dot : ∀ i : Fin K₁.n,
        du a * (if i = a then 1 else 0) + du b₀ * (if i = b₀ then 1 else 0) +
          du c * (if i = c then 1 else 0) = du i := by
      intro i
      rcases hu_cases with rfl | rfl | rfl <;>
        simp [du, hab, hac, hab.symm, hbc, hac.symm, hbc.symm]
    have hdw_dot : ∀ i : Fin K₁.n,
        dw a * (if i = a then 1 else 0) + dw b₀ * (if i = b₀ then 1 else 0) +
          dw c * (if i = c then 1 else 0) = dw i := by
      intro i
      rcases hw_cases with rfl | rfl | rfl <;>
        simp [dw, hab, hac, hab.symm, hbc, hac.symm, hbc.symm]
    have hg_eval : ∀ i : Fin K₁.n,
        g₁ q i = ν₀ * du i + (ν₁ / 2) * (du i + dw i) + (ν₂ / 3) * dτ i := by
      intro i
      rw [hg_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
        Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one]
      have hlin : α * (if i = a then 1 else 0) + β * (if i = b₀ then 1 else 0) +
          γ * (if i = c then 1 else 0) =
          ν₀ * (du a * (if i = a then 1 else 0) + du b₀ * (if i = b₀ then 1 else 0) +
            du c * (if i = c then 1 else 0)) +
          (ν₁ / 2) * ((du a * (if i = a then 1 else 0) + du b₀ * (if i = b₀ then 1 else 0) +
            du c * (if i = c then 1 else 0)) +
            (dw a * (if i = a then 1 else 0) + dw b₀ * (if i = b₀ then 1 else 0) +
              dw c * (if i = c then 1 else 0))) +
          (ν₂ / 3) * dτ i := by
        dsimp [α, β, γ, dτ]; ring
      rw [hlin, hdu_dot i, hdw_dot i]
    have hdτ_u : dτ u = 1 := by
      rcases hu_cases with rfl | rfl | rfl <;>
        simp [dτ, hab, hac, hab.symm, hbc, hac.symm, hbc.symm]
    have hdτ_w : dτ w = 1 := by
      rcases hw_cases with rfl | rfl | rfl <;>
        simp [dτ, hab, hac, hab.symm, hbc, hac.symm, hbc.symm]
    refine ⟨?_, ?_, ?_⟩
    · rw [hg_eval u, hdτ_u]; simp [du, dw, hw_ne_u.symm]
    · rw [hg_eval w, hdτ_w]; simp [du, dw, hw_ne_u]
    · intro i hiu
      have hdτ_le1 : dτ i ≤ 1 := by
        dsimp [dτ]
        by_cases hia : i = a
        · subst hia; simp [hab, hac]
        · by_cases hib : i = b₀
          · subst hib; simp [hia, hbc]
          · by_cases hic : i = c
            · subst hic; simp [hia, hib]
            · simp [hia, hib, hic]
      have hdw_le1 : dw i ≤ 1 := by dsimp [dw]; split_ifs <;> norm_num
      have hdu_i : du i = 0 := by simp [du, hiu]
      rw [hg_eval i, hdu_i]
      nlinarith

  have hCone : ∀ u ∈ DVerts,
      let O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
      (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
        ∀ hzs : 2 ≤ (dStarVerts u).length,
          let w_first := (dStarVerts u)[0]'(by omega)
          let w_last := (dStarVerts u)[(dStarVerts u).length - 1]'(by omega)
          let p_first := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w_first
          let p_last := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w_last
          ∀ p ∈ dualStar2D qPos dTris u,
            max (|p.1|) (|p.2|) = 1 ↔ p ∈ segment ℝ p_last (qPos u) ∪ segment ℝ (qPos u) p_first) ∧
      (∀ (b : Bool) (d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        let z_b : ℝ := if b then 1 else -1
        surfTriHull (lidLiftTri b d) = {y : R3 | (y 0, y 1) ∈ triHull2D d ∧ y 2 = z_b}) ∧
      (∀ (b : Bool) (d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) →
        triHull2D d ⊆ dualStar2D qPos dTris u →
        let F := lidLiftTri b d
        0 < tetDet (O_u, F.1, F.2.1, F.2.2) ∧
        ∀ x ∈ interior (polyCellSet (tetCell (O_u, F.1, F.2.1, F.2.2))),
          0 < |x 2| ∧ |x 2| < 1 ∧
          (let y := O_u + |x 2|⁻¹ • (x - O_u); (y 0, y 1) ∈ triInt2D d) ∧
          ∀ τ ∈ dTris, u ∈ dTriFinset τ → ∀ v ∈ dTriFinset τ \ {u},
            ∀ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
              (x 0, x 1) = μ₀ • qPos u + μ₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) +
                μ₂ • dTriCentroid2D qPos τ →
              μ₁ + μ₂ < |x 2|) := by
    intro u hu O_u
    refine ⟨?_, ?_, ?_⟩
    · 
      intro hMax1 hzs w_first w_last p_first p_last p hp_star
      obtain ⟨hNodup_zs, hu_not_zs, hzs_D, _, hEq1_zs⟩ := hSide.2.1 u hu
      obtain ⟨_, hMem_zs_iff, _, hBdry_zs_iff⟩ := hEq1_zs hMax1
      constructor
      · intro hp_max
        rcases hp_star with ⟨τ, hτ, hu_τ, v, hv_diff, hp_tri⟩
        obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμ_sum, hp_eq⟩ := (hHull3 _ _ _ p).mp hp_tri
        have hT_mem : (qPos τ.1, qPos τ.2.1, qPos τ.2.2) ∈
            dTris.map (fun σ => (qPos σ.1, qPos σ.2.1, qPos σ.2.2)) :=
          List.mem_map.mpr ⟨τ, hτ, rfl⟩
        have hdet_τ : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) :=
          hSq.1 _ hT_mem
        have hVertSq : ∀ x ∈ dTriFinset τ, qPos x ∈ closedSquare2 1 := by
          intro x hx
          rw [hSq.2.2]
          refine ⟨(qPos τ.1, qPos τ.2.1, qPos τ.2.2), hT_mem, subset_convexHull ℝ _ ?_⟩
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp
        have hq1_sq : qPos τ.1 ∈ closedSquare2 1 := hVertSq τ.1 (by simp [dTriFinset])
        have hq2_sq : qPos τ.2.1 ∈ closedSquare2 1 := hVertSq τ.2.1 (by simp [dTriFinset])
        have hq3_sq : qPos τ.2.2 ∈ closedSquare2 1 := hVertSq τ.2.2 (by simp [dTriFinset])
        have hqu_sq : qPos u ∈ closedSquare2 1 := hVertSq u hu_τ
        have hv_τ : v ∈ dTriFinset τ := (Finset.mem_sdiff.mp hv_diff).1
        have hv_ne_u : v ≠ u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hv_diff).2
        have hqv_sq : qPos v ∈ closedSquare2 1 := hVertSq v hv_τ
        rcases abs_le.mp hq1_sq.1 with ⟨hq1x_lo, hq1x_hi⟩
        rcases abs_le.mp hq1_sq.2 with ⟨hq1y_lo, hq1y_hi⟩
        rcases abs_le.mp hq2_sq.1 with ⟨hq2x_lo, hq2x_hi⟩
        rcases abs_le.mp hq2_sq.2 with ⟨hq2y_lo, hq2y_hi⟩
        rcases abs_le.mp hq3_sq.1 with ⟨hq3x_lo, hq3x_hi⟩
        rcases abs_le.mp hq3_sq.2 with ⟨hq3y_lo, hq3y_hi⟩
        have hCent_lt : |(dTriCentroid2D qPos τ).1| < 1 ∧ |(dTriCentroid2D qPos τ).2| < 1 := by
          unfold dTriCentroid2D at *
          dsimp at *
          constructor
          · rw [abs_lt]; constructor
            · by_contra hle
              have he1 : (qPos τ.1).1 = -1 := by linarith
              have he2 : (qPos τ.2.1).1 = -1 := by linarith
              have he3 : (qPos τ.2.2).1 = -1 := by linarith
              unfold det2D at hdet_τ; dsimp at hdet_τ
              rw [he1, he2, he3] at hdet_τ; linarith
            · by_contra hge
              have he1 : (qPos τ.1).1 = 1 := by linarith
              have he2 : (qPos τ.2.1).1 = 1 := by linarith
              have he3 : (qPos τ.2.2).1 = 1 := by linarith
              unfold det2D at hdet_τ; dsimp at hdet_τ
              rw [he1, he2, he3] at hdet_τ; linarith
          · rw [abs_lt]; constructor
            · by_contra hle
              have he1 : (qPos τ.1).2 = -1 := by linarith
              have he2 : (qPos τ.2.1).2 = -1 := by linarith
              have he3 : (qPos τ.2.2).2 = -1 := by linarith
              unfold det2D at hdet_τ; dsimp at hdet_τ
              rw [he1, he2, he3] at hdet_τ; linarith
            · by_contra hge
              have he1 : (qPos τ.1).2 = 1 := by linarith
              have he2 : (qPos τ.2.1).2 = 1 := by linarith
              have he3 : (qPos τ.2.2).2 = 1 := by linarith
              unfold det2D at hdet_τ; dsimp at hdet_τ
              rw [he1, he2, he3] at hdet_τ; linarith
        have hμ₂_zero : μ₂ = 0 := by
          by_contra hne2
          have hμ₂_pos : 0 < μ₂ := lt_of_le_of_ne hμ₂ (Ne.symm hne2)
          have hmid_x : |((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v).1| ≤ 1 := by
            dsimp; rw [abs_le]
            rcases abs_le.mp hqu_sq.1 with ⟨h1, h2⟩
            rcases abs_le.mp hqv_sq.1 with ⟨h3, h4⟩
            exact ⟨by linarith, by linarith⟩
          have hmid_y : |((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v).2| ≤ 1 := by
            dsimp; rw [abs_le]
            rcases abs_le.mp hqu_sq.2 with ⟨h1, h2⟩
            rcases abs_le.mp hqv_sq.2 with ⟨h3, h4⟩
            exact ⟨by linarith, by linarith⟩
          have hpx_lt : |p.1| < 1 := by
            rw [hp_eq]; dsimp
            calc |μ₀ * (qPos u).1 + μ₁ * ((1 / 2) * (qPos u).1 + (1 / 2) * (qPos v).1) +
                    μ₂ * (dTriCentroid2D qPos τ).1|
                ≤ |μ₀ * (qPos u).1 + μ₁ * ((1 / 2) * (qPos u).1 + (1 / 2) * (qPos v).1)| +
                    |μ₂ * (dTriCentroid2D qPos τ).1| := abs_add_le _ _
              _ ≤ |μ₀ * (qPos u).1| + |μ₁ * ((1 / 2) * (qPos u).1 + (1 / 2) * (qPos v).1)| +
                    |μ₂ * (dTriCentroid2D qPos τ).1| := add_le_add (abs_add_le _ _) le_rfl
              _ = μ₀ * |(qPos u).1| + μ₁ * |((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v).1| +
                    μ₂ * |(dTriCentroid2D qPos τ).1| := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ₀, abs_of_nonneg hμ₁,
                    abs_of_nonneg hμ₂]; rfl
              _ < μ₀ * 1 + μ₁ * 1 + μ₂ * 1 := by nlinarith [hqu_sq.1, hCent_lt.1]
              _ = 1 := by linarith
          have hpy_lt : |p.2| < 1 := by
            rw [hp_eq]; dsimp
            calc |μ₀ * (qPos u).2 + μ₁ * ((1 / 2) * (qPos u).2 + (1 / 2) * (qPos v).2) +
                    μ₂ * (dTriCentroid2D qPos τ).2|
                ≤ |μ₀ * (qPos u).2 + μ₁ * ((1 / 2) * (qPos u).2 + (1 / 2) * (qPos v).2)| +
                    |μ₂ * (dTriCentroid2D qPos τ).2| := abs_add_le _ _
              _ ≤ |μ₀ * (qPos u).2| + |μ₁ * ((1 / 2) * (qPos u).2 + (1 / 2) * (qPos v).2)| +
                    |μ₂ * (dTriCentroid2D qPos τ).2| := add_le_add (abs_add_le _ _) le_rfl
              _ = μ₀ * |(qPos u).2| + μ₁ * |((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v).2| +
                    μ₂ * |(dTriCentroid2D qPos τ).2| := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ₀, abs_of_nonneg hμ₁,
                    abs_of_nonneg hμ₂]; rfl
              _ < μ₀ * 1 + μ₁ * 1 + μ₂ * 1 := by nlinarith [hqu_sq.2, hCent_lt.2]
              _ = 1 := by linarith
          have : max (|p.1|) (|p.2|) < 1 := max_lt hpx_lt hpy_lt
          linarith
        rcases eq_or_lt_of_le hμ₁ with hμ₁_0 | hμ₁_pos
        · have hμ₀_1 : μ₀ = 1 := by linarith
          have hp_qu : p = qPos u := by
            rw [hp_eq, hμ₀_1, ← hμ₁_0, hμ₂_zero]; simp
          right; rw [hp_qu]; exact left_mem_segment ℝ (qPos u) p_first
        · have hμ₀_eq : μ₀ = 1 - μ₁ := by linarith
          have hp_seg_uv : p = (1 - μ₁ / 2) • qPos u + (μ₁ / 2) • qPos v := by
            rw [hp_eq, hμ₂_zero, hμ₀_eq]; ext <;> simp <;> ring
          have ht_pos : 0 < μ₁ / 2 := by linarith
          have ht_lt1 : μ₁ / 2 < 1 := by linarith
          rcases abs_le.mp hqu_sq.1 with ⟨hux_lo, hux_hi⟩
          rcases abs_le.mp hqu_sq.2 with ⟨huy_lo, huy_hi⟩
          rcases abs_le.mp hqv_sq.1 with ⟨hvx_lo, hvx_hi⟩
          rcases abs_le.mp hqv_sq.2 with ⟨hvy_lo, hvy_hi⟩
          have hSegPerim : segment ℝ (qPos u) (qPos v) ⊆
              {q : ℝ × ℝ | q ∈ closedSquare2 1 ∧ max (|q.1|) (|q.2|) = 1} := by
            intro q hq
            rw [segment_eq_image] at hq
            rcases hq with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
            have hq_sq : (1 - θ) • qPos u + θ • qPos v ∈ closedSquare2 1 :=
              ⟨by dsimp; rw [abs_le]; exact ⟨by nlinarith, by nlinarith⟩,
               by dsimp; rw [abs_le]; exact ⟨by nlinarith, by nlinarith⟩⟩
            refine ⟨hq_sq, le_antisymm (max_le hq_sq.1 hq_sq.2) ?_⟩
            rcases max_eq_iff.mp hp_max with ⟨hp1, _⟩ | ⟨hp2, _⟩
            · rw [hp_seg_uv] at hp1; dsimp at hp1
              rcases eq_or_eq_neg_of_abs_eq hp1 with hp1_pos | hp1_neg
              · have hu1 : (qPos u).1 = 1 := by nlinarith
                have hv1 : (qPos v).1 = 1 := by nlinarith
                refine le_trans ?_ (le_max_left _ _)
                dsimp; rw [hu1, hv1, show (1 - θ) * 1 + θ * 1 = (1 : ℝ) by ring]; norm_num
              · have hu1 : (qPos u).1 = -1 := by nlinarith
                have hv1 : (qPos v).1 = -1 := by nlinarith
                refine le_trans ?_ (le_max_left _ _)
                dsimp; rw [hu1, hv1, show (1 - θ) * (-1) + θ * (-1) = (-1 : ℝ) by ring]; norm_num
            · rw [hp_seg_uv] at hp2; dsimp at hp2
              rcases eq_or_eq_neg_of_abs_eq hp2 with hp2_pos | hp2_neg
              · have hu2 : (qPos u).2 = 1 := by nlinarith
                have hv2 : (qPos v).2 = 1 := by nlinarith
                refine le_trans ?_ (le_max_right _ _)
                dsimp; rw [hu2, hv2, show (1 - θ) * 1 + θ * 1 = (1 : ℝ) by ring]; norm_num
              · have hu2 : (qPos u).2 = -1 := by nlinarith
                have hv2 : (qPos v).2 = -1 := by nlinarith
                refine le_trans ?_ (le_max_right _ _)
                dsimp; rw [hu2, hv2, show (1 - θ) * (-1) + θ * (-1) = (-1 : ℝ) by ring]; norm_num
          have hv_D : v ∈ DVerts := (hDVerts v).mpr ⟨τ, hτ, hv_τ⟩
          have huv_sub_τ : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hBdry_uv : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ f :=
            (hBdrySegIff u hu v hv_D hv_ne_u.symm ⟨τ, hτ, huv_sub_τ⟩).mpr hSegPerim
          have hv_in_zs : v ∈ dStarVerts u :=
            (hMem_zs_iff v hv_D hv_ne_u).mpr ⟨τ, hτ, huv_sub_τ⟩
          obtain ⟨k_val, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hv_in_zs
          have hk_or : k_val = 0 ∨ k_val + 1 = (dStarVerts u).length :=
            (hBdry_zs_iff ⟨k_val, hk_lt⟩).mp (by simpa only [hk_eq] using hBdry_uv)
          have hp_mid : p = (1 - μ₁) • qPos u + μ₁ • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v) := by
            rw [hp_eq, hμ₂_zero, hμ₀_eq]; simp
          rcases hk_or with rfl | hk_last
          · right
            have hv_first : v = w_first := hk_eq.symm
            rw [hp_mid, hv_first, segment_eq_image]
            exact ⟨μ₁, ⟨hμ₁, by linarith⟩, rfl⟩
          · left
            have hk_idx : k_val = (dStarVerts u).length - 1 := by omega
            have hv_last : v = w_last := by
              dsimp [w_last]; rw [← hk_eq]; congr 1
            rw [segment_symm, hp_mid, hv_last, segment_eq_image]
            exact ⟨μ₁, ⟨hμ₁, by linarith⟩, rfl⟩
      · intro hp_union
        have hEndSeg : ∀ (k : Fin (dStarVerts u).length),
            (k.val = 0 ∨ k.val + 1 = (dStarVerts u).length) →
            segment ℝ (qPos u) ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos ((dStarVerts u)[k.val]'k.isLt)) ⊆
              {q : ℝ × ℝ | q ∈ closedSquare2 1 ∧ max (|q.1|) (|q.2|) = 1} := by
          intro k hk_end
          set wk := (dStarVerts u)[k.val]'k.isLt
          have hwk_mem : wk ∈ dStarVerts u := List.getElem_mem _
          have hwk_D : wk ∈ DVerts := hzs_D wk hwk_mem
          have hwk_ne_u : wk ≠ u := fun h => hu_not_zs (h ▸ hwk_mem)
          have hEx_τ : ∃ τ ∈ dTris, ({u, wk} : Finset (Fin K₁.n)) ⊆ dTriFinset τ :=
            (hMem_zs_iff wk hwk_D hwk_ne_u).mp hwk_mem
          have hBdry_wk : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, wk} : Finset (Fin K₁.n)) ⊆ f :=
            (hBdry_zs_iff k).mpr hk_end
          have hFullSeg := (hBdrySegIff u hu wk hwk_D hwk_ne_u.symm hEx_τ).mp hBdry_wk
          have hmid_in : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos wk ∈ segment ℝ (qPos u) (qPos wk) := by
            rw [segment_eq_image]; exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
          exact ((convex_segment (qPos u) (qPos wk)).segment_subset
            (left_mem_segment ℝ _ _) hmid_in).trans hFullSeg
        rcases hp_union with hp_l | hp_r
        · rw [segment_symm] at hp_l
          exact (hEndSeg ⟨(dStarVerts u).length - 1, by omega⟩ (Or.inr (by dsimp; omega)) hp_l).2
        · exact (hEndSeg ⟨0, by omega⟩ (Or.inl rfl) hp_r).2
    · 
      intro b d z_b
      let L_xy : (ℝ × ℝ) →ₗ[ℝ] R3 :=
        { toFun := fun p => BraidClosure.mkR3 p.1 p.2 0
          map_add' := fun p q => by ext k; fin_cases k <;> simp [BraidClosure.mkR3]
          map_smul' := fun r p => by ext k; fin_cases k <;> simp [BraidClosure.mkR3] }
      let ι_zb : (ℝ × ℝ) →ᵃ[ℝ] R3 :=
        L_xy.toAffineMap + AffineMap.const ℝ (ℝ × ℝ) (BraidClosure.mkR3 0 0 z_b)
      have hι_eval : ∀ p : ℝ × ℝ, ι_zb p = BraidClosure.mkR3 p.1 p.2 z_b := by
        intro p; ext k; fin_cases k <;> simp [ι_zb, L_xy, BraidClosure.mkR3]
      have hVertsEq : surfTriVerts (lidLiftTri b d) = ι_zb '' ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)) := by
        ext y
        cases b <;> simp only [lidLiftTri, surfTriVerts, z_b, ↓reduceIte, Bool.false_eq_true,
          Set.image_insert_eq, Set.image_singleton, hι_eval, Set.mem_insert_iff, Set.mem_singleton_iff]
        · exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)],
                 fun h => by rcases h with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)]⟩
      unfold surfTriHull triHull2D
      rw [hVertsEq, ← AffineMap.image_convexHull]
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [hι_eval p]
        exact ⟨by simpa [BraidClosure.mkR3] using hp, by simp [BraidClosure.mkR3]⟩
      · rintro ⟨hy01, hy2⟩
        refine ⟨(y 0, y 1), hy01, ?_⟩
        rw [hι_eval]; ext k; fin_cases k <;> simp [BraidClosure.mkR3, hy2]
    · 
      intro b d hDet2D hSubStar F
      have hTetDetEq : tetDet (O_u, F.1, F.2.1, F.2.2) = det2D (d.2.1 - d.1) (d.2.2 - d.1) := by
        dsimp [F, lidLiftTri, O_u]
        cases b <;> simp [tetDet, det3Vec, det2D, BraidClosure.mkR3] <;> ring
      have hTetDetPos : 0 < tetDet (O_u, F.1, F.2.1, F.2.2) := by linarith
      refine ⟨hTetDetPos, ?_⟩
      set T : Tet3 := (O_u, F.1, F.2.1, F.2.2)
      intro x hx_int
      have hCellBary : ∀ z ∈ polyCellSet (tetCell T),
          0 ≤ tetBary0 T z ∧ 0 ≤ tetBary1 T z ∧ 0 ≤ tetBary2 T z ∧ 0 ≤ tetBary3 T z := by
        intro z hz
        have h1 : inner ℝ (-tetNormal1 T) z ≤ inner ℝ (-tetNormal1 T) T.1 :=
          hz (-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1) (by simp [tetCell])
        have h2 : inner ℝ (-tetNormal2 T) z ≤ inner ℝ (-tetNormal2 T) T.1 :=
          hz (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1) (by simp [tetCell])
        have h3 : inner ℝ (-tetNormal3 T) z ≤ inner ℝ (-tetNormal3 T) T.1 :=
          hz (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1) (by simp [tetCell])
        have h0 : inner ℝ (tetNormal0 T) z ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T :=
          hz (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T) (by simp [tetCell])
        rw [inner_neg_left, inner_neg_left] at h1 h2 h3
        have hi1 : 0 ≤ inner ℝ (tetNormal1 T) (z - T.1) := by rw [inner_sub_right]; linarith
        have hi2 : 0 ≤ inner ℝ (tetNormal2 T) (z - T.1) := by rw [inner_sub_right]; linarith
        have hi3 : 0 ≤ inner ℝ (tetNormal3 T) (z - T.1) := by rw [inner_sub_right]; linarith
        have hi0 : inner ℝ (tetNormal1 T) (z - T.1) + inner ℝ (tetNormal2 T) (z - T.1) +
            inner ℝ (tetNormal3 T) (z - T.1) ≤ tetDet T := by
          have : inner ℝ (tetNormal0 T) (z - T.1) ≤ tetDet T := by rw [inner_sub_right]; linarith
          unfold tetNormal0 at this
          rwa [inner_add_left, inner_add_left] at this
        have hb1 : 0 ≤ tetBary1 T z := div_nonneg hi1 (le_of_lt hTetDetPos)
        have hb2 : 0 ≤ tetBary2 T z := div_nonneg hi2 (le_of_lt hTetDetPos)
        have hb3 : 0 ≤ tetBary3 T z := div_nonneg hi3 (le_of_lt hTetDetPos)
        have hb123_le : tetBary1 T z + tetBary2 T z + tetBary3 T z ≤ 1 := by
          unfold tetBary1 tetBary2 tetBary3
          rw [← add_div, ← add_div]
          exact (div_le_one hTetDetPos).mpr hi0
        exact ⟨by unfold tetBary0; linarith, hb1, hb2, hb3⟩
      set u₁ := T.2.1 - T.1
      set u₂ := T.2.2.1 - T.1
      set u₃ := T.2.2.2 - T.1
      have hDot11 : inner ℝ (tetNormal1 T) u₁ = tetDet T := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [tetNormal1, tetDet, crossR3, det3Vec, BraidClosure.mkR3, u₁]; ring
      have hDot21 : inner ℝ (tetNormal2 T) u₁ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [tetNormal2, crossR3, BraidClosure.mkR3, u₁]; ring
      have hDot31 : inner ℝ (tetNormal3 T) u₁ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [tetNormal3, crossR3, BraidClosure.mkR3, u₁]; ring
      have hDot22 : inner ℝ (tetNormal2 T) u₂ = tetDet T := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [tetNormal2, tetDet, crossR3, det3Vec, BraidClosure.mkR3, u₂]; ring
      have hDot33 : inner ℝ (tetNormal3 T) u₃ = tetDet T := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [tetNormal3, tetDet, crossR3, det3Vec, BraidClosure.mkR3, u₃]; ring
      obtain ⟨r_ball, hr_pos, hBallSub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
      have hBallStep : ∀ v : R3, ∃ δ : ℝ, 0 < δ ∧
          x + δ • v ∈ polyCellSet (tetCell T) ∧ x - δ • v ∈ polyCellSet (tetCell T) := by
        intro v
        let δ : ℝ := r_ball / (2 * (‖v‖ + 1))
        have hden : 0 < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
        have hδ_pos : 0 < δ := div_pos hr_pos hden
        have hnorm_lt : ‖δ • v‖ < r_ball := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
          have hle : δ * ‖v‖ < δ * (2 * (‖v‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg v]) hδ_pos
          have heq : δ * (2 * (‖v‖ + 1)) = r_ball := div_mul_cancel₀ r_ball (ne_of_gt hden)
          linarith
        refine ⟨δ, hδ_pos, hBallSub ?_, hBallSub ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hnorm_lt
        · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hnorm_lt
      have hDetNe : tetDet T ≠ 0 := ne_of_gt hTetDetPos
      obtain ⟨δ₁, hδ₁, hx_p1, hx_m1⟩ := hBallStep u₁
      obtain ⟨δ₂, hδ₂, _, hx_m2⟩ := hBallStep u₂
      obtain ⟨δ₃, hδ₃, _, hx_m3⟩ := hBallStep u₃
      have hb1_pos : 0 < tetBary1 T x := by
        have hnn := (hCellBary _ hx_m1).2.1
        unfold tetBary1 at hnn ⊢
        have hsub : x - δ₁ • u₁ - T.1 = (x - T.1) - δ₁ • u₁ := by abel
        rw [hsub, inner_sub_right, inner_smul_right, hDot11, sub_div,
            mul_div_cancel_right₀ δ₁ hDetNe] at hnn
        linarith
      have hb0_pos : 0 < tetBary0 T x := by
        have hnn := (hCellBary _ hx_p1).1
        unfold tetBary0 tetBary1 tetBary2 tetBary3 at hnn ⊢
        have hadd : x + δ₁ • u₁ - T.1 = (x - T.1) + δ₁ • u₁ := by abel
        simp only [hadd, inner_add_right, inner_smul_right, hDot11, hDot21, hDot31,
          mul_zero, add_zero, add_div, mul_div_cancel_right₀ δ₁ hDetNe] at hnn
        linarith
      have hb2_pos : 0 < tetBary2 T x := by
        have hnn := (hCellBary _ hx_m2).2.2.1
        unfold tetBary2 at hnn ⊢
        have hsub : x - δ₂ • u₂ - T.1 = (x - T.1) - δ₂ • u₂ := by abel
        rw [hsub, inner_sub_right, inner_smul_right, hDot22, sub_div,
            mul_div_cancel_right₀ δ₂ hDetNe] at hnn
        linarith
      have hb3_pos : 0 < tetBary3 T x := by
        have hnn := (hCellBary _ hx_m3).2.2.2
        unfold tetBary3 at hnn ⊢
        have hsub : x - δ₃ • u₃ - T.1 = (x - T.1) - δ₃ • u₃ := by abel
        rw [hsub, inner_sub_right, inner_smul_right, hDot33, sub_div,
            mul_div_cancel_right₀ δ₃ hDetNe] at hnn
        linarith
      set b₀ := tetBary0 T x
      set b₁ := tetBary1 T x
      set b₂ := tetBary2 T x
      set b₃ := tetBary3 T x
      have hb_sum : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp [b₀, b₁, b₂, b₃]; unfold tetBary0; ring
      have hx_bary : b₀ • O_u + b₁ • F.1 + b₂ • F.2.1 + b₃ • F.2.2 = x := by
        have hlin_vec : b₀ • O_u + b₁ • F.1 + b₂ • F.2.1 + b₃ • F.2.2 =
            T.1 + b₁ • u₁ + b₂ • u₂ + b₃ • u₃ := by
          have hb0_eq : b₀ = 1 - b₁ - b₂ - b₃ := rfl
          change b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2 = _
          rw [hb0_eq]; dsimp [u₁, u₂, u₃]; ext i; simp; ring
        rw [hlin_vec]
        ext i
        apply mul_right_cancel₀ hDetNe
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hexp : (T.1 i + b₁ * u₁ i + b₂ * u₂ i + b₃ * u₃ i) * tetDet T =
            T.1 i * tetDet T + (b₁ * tetDet T) * u₁ i +
              (b₂ * tetDet T) * u₂ i + (b₃ * tetDet T) * u₃ i := by ring
        rw [hexp]
        have hb1_d : b₁ * tetDet T = inner ℝ (tetNormal1 T) (x - T.1) :=
          div_mul_cancel₀ _ hDetNe
        have hb2_d : b₂ * tetDet T = inner ℝ (tetNormal2 T) (x - T.1) :=
          div_mul_cancel₀ _ hDetNe
        have hb3_d : b₃ * tetDet T = inner ℝ (tetNormal3 T) (x - T.1) :=
          div_mul_cancel₀ _ hDetNe
        rw [hb1_d, hb2_d, hb3_d, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
            Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
        fin_cases i <;>
          (simp [tetNormal1, tetNormal2, tetNormal3, tetDet, crossR3, det3Vec,
            BraidClosure.mkR3, u₁, u₂, u₃]; ring)
      set s := b₁ + b₂ + b₃
      have hs_pos : 0 < s := by dsimp [s]; linarith
      have hs_lt1 : s < 1 := by dsimp [s]; linarith
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hx2_abs : |x 2| = s := by
        have hx2_eq : x 2 = s * (if b then (1 : ℝ) else -1) := by
          rw [← hx_bary]
          dsimp [F, lidLiftTri, O_u, s]
          (cases b <;> simp [BraidClosure.mkR3]); ring
        rw [hx2_eq, abs_mul, abs_of_pos hs_pos]
        cases b <;> simp
      set y := O_u + |x 2|⁻¹ • (x - O_u)
      have hy_comb : y = (b₁ / s) • F.1 + (b₂ / s) • F.2.1 + (b₃ / s) • F.2.2 := by
        dsimp [y]
        rw [hx2_abs, ← hx_bary]
        have hb0_s : b₀ = 1 - s := by linarith
        rw [hb0_s]
        ext k
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
        field_simp [hs_ne]; ring
      set p : ℝ × ℝ := (y 0, y 1)
      have hp_in_int : p ∈ triInt2D d := by
        obtain ⟨_, hUniq_d, hIntEq_d, _⟩ := hCramer2D d hDet2D
        rw [hIntEq_d]
        cases b
        · have hp_d : p = (b₁ / s) • d.1 + (b₃ / s) • d.2.1 + (b₂ / s) • d.2.2 := by
            dsimp [p]; rw [hy_comb]
            dsimp [F, lidLiftTri]
            ext <;> simp [BraidClosure.mkR3] <;> ring
          obtain ⟨h0, h1, h2⟩ := hUniq_d (b₁ / s) (b₃ / s) (b₂ / s)
            (by field_simp [hs_ne]; dsimp [s]; ring)
          rw [← hp_d] at h0 h1 h2
          exact ⟨h0 ▸ div_pos hb1_pos hs_pos, h1 ▸ div_pos hb3_pos hs_pos,
            h2 ▸ div_pos hb2_pos hs_pos⟩
        · have hp_d : p = (b₁ / s) • d.1 + (b₂ / s) • d.2.1 + (b₃ / s) • d.2.2 := by
            dsimp [p]; rw [hy_comb]
            dsimp [F, lidLiftTri]
            ext <;> simp [BraidClosure.mkR3]
          obtain ⟨h0, h1, h2⟩ := hUniq_d (b₁ / s) (b₂ / s) (b₃ / s)
            (by rw [← add_div, ← add_div]; exact div_self hs_ne)
          rw [← hp_d] at h0 h1 h2
          exact ⟨h0 ▸ div_pos hb1_pos hs_pos, h1 ▸ div_pos hb2_pos hs_pos,
            h2 ▸ div_pos hb3_pos hs_pos⟩
      have hp_int_star : p ∈ interior (dualStar2D qPos dTris u) :=
        interior_mono hSubStar ((hCramer2D d hDet2D).2.2.2 hp_in_int)
      have hp_not_gam : p ∉ dualGammaInt2D qPos dTris u := by
        rintro ⟨τ', hτ', hu_τ', v', hv'_diff, hp_seg⟩
        rw [segment_eq_image] at hp_seg
        rcases hp_seg with ⟨lam, ⟨hlam0, hlam1⟩, hp_lam⟩
        obtain ⟨r₀, hr₀_pos, hBall_p⟩ :=
          Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int_star)
        let δ_p : ℝ := min (1 / 6) (r₀ / (2 * (‖qPos v' - qPos u‖ + 1)))
        have hden_p : 0 < 2 * (‖qPos v' - qPos u‖ + 1) := by linarith [norm_nonneg (qPos v' - qPos u)]
        have hδp_pos : 0 < δ_p := lt_min (by norm_num) (div_pos hr₀_pos hden_p)
        have hδp_le6 : δ_p ≤ 1 / 6 := min_le_left _ _
        have hδp_le_r : δ_p ≤ r₀ / (2 * (‖qPos v' - qPos u‖ + 1)) := min_le_right _ _
        let p_δ : ℝ × ℝ := p + δ_p • (qPos v' - qPos u)
        have hpδ_star : p_δ ∈ dualStar2D qPos dTris u := by
          apply hBall_p
          rw [Metric.mem_ball, dist_eq_norm, show p_δ - p = δ_p • (qPos v' - qPos u) by dsimp [p_δ]; abel,
              norm_smul, Real.norm_of_nonneg (le_of_lt hδp_pos)]
          have h1 : δ_p * ‖qPos v' - qPos u‖ ≤
              (r₀ / (2 * (‖qPos v' - qPos u‖ + 1))) * ‖qPos v' - qPos u‖ :=
            mul_le_mul_of_nonneg_right hδp_le_r (norm_nonneg _)
          have h2 : (r₀ / (2 * (‖qPos v' - qPos u‖ + 1))) * ‖qPos v' - qPos u‖ <
              (r₀ / (2 * (‖qPos v' - qPos u‖ + 1))) * (2 * (‖qPos v' - qPos u‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg (qPos v' - qPos u)]) (div_pos hr₀_pos hden_p)
          rw [div_mul_cancel₀ _ (ne_of_gt hden_p)] at h2
          linarith
        
        set a' := τ'.1; set b' := τ'.2.1; set c' := τ'.2.2
        have hdet' : 0 < det2D (qPos b' - qPos a') (qPos c' - qPos a') :=
          hSq.1 (qPos a', qPos b', qPos c') (List.mem_map.mpr ⟨τ', hτ', rfl⟩)
        have hab' : a' ≠ b' := fun h => by rw [h] at hdet'; simp [det2D] at hdet'
        have hac' : a' ≠ c' := fun h => by rw [h] at hdet'; simp [det2D] at hdet'
        have hbc' : b' ≠ c' := fun h => by rw [h] at hdet'; unfold det2D at hdet'; linarith
        have hv'_τ' : v' ∈ dTriFinset τ' := (Finset.mem_sdiff.mp hv'_diff).1
        have hv'_ne_u : v' ≠ u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hv'_diff).2
        have hu'_cases : u = a' ∨ u = b' ∨ u = c' := by
          simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hu_τ'
        have hv'_cases : v' = a' ∨ v' = b' ∨ v' = c' := by
          simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hv'_τ'
        let du' : Fin K₁.n → ℝ := fun i => if i = u then 1 else 0
        let dv' : Fin K₁.n → ℝ := fun i => if i = v' then 1 else 0
        have hdu'_nn : ∀ i, 0 ≤ du' i ∧ du' i ≤ 1 := fun i => by dsimp [du']; split_ifs <;> norm_num
        have hdv'_nn : ∀ i, 0 ≤ dv' i := fun i => by dsimp [dv']; split_ifs <;> norm_num
        have hdu'_sum : du' a' + du' b' + du' c' = 1 := by
          rcases hu'_cases with rfl | rfl | rfl <;>
            simp [du', hab', hac', hab'.symm, hbc', hac'.symm, hbc'.symm]
        have hdv'_sum : dv' a' + dv' b' + dv' c' = 1 := by
          rcases hv'_cases with rfl | rfl | rfl <;>
            simp [dv', hab', hac', hab'.symm, hbc', hac'.symm, hbc'.symm]
        have hdu'_q : du' a' • qPos a' + du' b' • qPos b' + du' c' • qPos c' = qPos u := by
          rcases hu'_cases with rfl | rfl | rfl <;>
            simp [du', hab', hac', hab'.symm, hbc', hac'.symm, hbc'.symm]
        have hdv'_q : dv' a' • qPos a' + dv' b' • qPos b' + dv' c' • qPos c' = qPos v' := by
          rcases hv'_cases with rfl | rfl | rfl <;>
            simp [dv', hab', hac', hab'.symm, hbc', hac'.symm, hbc'.symm]
        let α' := ((1 - lam) / 2 - δ_p) * du' a' + ((1 - lam) / 2 + δ_p) * dv' a' + lam / 3
        let β' := ((1 - lam) / 2 - δ_p) * du' b' + ((1 - lam) / 2 + δ_p) * dv' b' + lam / 3
        let γ' := ((1 - lam) / 2 - δ_p) * du' c' + ((1 - lam) / 2 + δ_p) * dv' c' + lam / 3
        have hα'_nn : 0 ≤ α' := by
          dsimp [α']
          have h1 : ((1 - lam) / 2 - δ_p) * du' a' + lam / 3 ≥ 0 := by
            rcases eq_or_ne a' u with rfl | hne
            · simp [du']; linarith
            · simp [du', hne]; linarith
          nlinarith [hdv'_nn a']
        have hβ'_nn : 0 ≤ β' := by
          dsimp [β']
          have h1 : ((1 - lam) / 2 - δ_p) * du' b' + lam / 3 ≥ 0 := by
            rcases eq_or_ne b' u with rfl | hne
            · simp [du']; linarith
            · simp [du', hne]; linarith
          nlinarith [hdv'_nn b']
        have hγ'_nn : 0 ≤ γ' := by
          dsimp [γ']
          have h1 : ((1 - lam) / 2 - δ_p) * du' c' + lam / 3 ≥ 0 := by
            rcases eq_or_ne c' u with rfl | hne
            · simp [du']; linarith
            · simp [du', hne]; linarith
          nlinarith [hdv'_nn c']
        have hαβγ' : α' + β' + γ' = 1 := by
          have hlin : α' + β' + γ' =
              ((1 - lam) / 2 - δ_p) * (du' a' + du' b' + du' c') +
              ((1 - lam) / 2 + δ_p) * (dv' a' + dv' b' + dv' c') + lam := by
            dsimp [α', β', γ']; ring
          rw [hlin, hdu'_sum, hdv'_sum]; ring
        have hpδ_comb : α' • qPos a' + β' • qPos b' + γ' • qPos c' = p_δ := by
          have h1 : (α' • qPos a' + β' • qPos b' + γ' • qPos c').1 =
              ((1 - lam) / 2 - δ_p) * (du' a' • qPos a' + du' b' • qPos b' + du' c' • qPos c').1 +
              ((1 - lam) / 2 + δ_p) * (dv' a' • qPos a' + dv' b' • qPos b' + dv' c' • qPos c').1 +
              lam * (dTriCentroid2D qPos τ').1 := by
            dsimp [α', β', γ', dTriCentroid2D]; simp; ring
          have h2 : (α' • qPos a' + β' • qPos b' + γ' • qPos c').2 =
              ((1 - lam) / 2 - δ_p) * (du' a' • qPos a' + du' b' • qPos b' + du' c' • qPos c').2 +
              ((1 - lam) / 2 + δ_p) * (dv' a' • qPos a' + dv' b' • qPos b' + dv' c' • qPos c').2 +
              lam * (dTriCentroid2D qPos τ').2 := by
            dsimp [α', β', γ', dTriCentroid2D]; simp; ring
          rw [hdu'_q, hdv'_q] at h1 h2
          ext
          · rw [h1]; dsimp [p_δ]; rw [← hp_lam]; simp; ring
          · rw [h2]; dsimp [p_δ]; rw [← hp_lam]; simp; ring
        have hg_pδ : g₁ p_δ = α' • simpBarycenter K₁.n {a'} + β' • simpBarycenter K₁.n {b'} +
            γ' • simpBarycenter K₁.n {c'} := by
          rw [← hpδ_comb]; exact (hDiskTris τ' hτ').2.2 α' β' γ' hα'_nn hβ'_nn hγ'_nn hαβγ'
        have hgu_pδ : g₁ p_δ u = (1 - lam) / 2 - δ_p + lam / 3 := by
          rw [hg_pδ]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
            Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one]
          dsimp only [α', β', γ']
          rcases hu'_cases with hu_eq | hu_eq | hu_eq
          · have hdu_a : du' a' = 1 := by rw [← hu_eq]; simp [du']
            have hdv_a : dv' a' = 0 := by rw [← hu_eq]; simp [dv', hv'_ne_u.symm]
            simp only [hu_eq, hab', hac', ↓reduceIte, hdu_a, hdv_a]; ring
          · have hdu_b : du' b' = 1 := by rw [← hu_eq]; simp [du']
            have hdv_b : dv' b' = 0 := by rw [← hu_eq]; simp [dv', hv'_ne_u.symm]
            simp only [hu_eq, hab'.symm, hbc', ↓reduceIte, hdu_b, hdv_b]; ring
          · have hdu_c : du' c' = 1 := by rw [← hu_eq]; simp [du']
            have hdv_c : dv' c' = 0 := by rw [← hu_eq]; simp [dv', hv'_ne_u.symm]
            simp only [hu_eq, hac'.symm, hbc'.symm, ↓reduceIte, hdu_c, hdv_c]; ring
        have hgv_pδ : g₁ p_δ v' = (1 - lam) / 2 + δ_p + lam / 3 := by
          rw [hg_pδ]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
            Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one]
          dsimp only [α', β', γ']
          rcases hv'_cases with hv_eq | hv_eq | hv_eq
          · have hdu_a : du' a' = 0 := by rw [← hv_eq]; simp [du', hv'_ne_u]
            have hdv_a : dv' a' = 1 := by rw [← hv_eq]; simp [dv']
            simp only [hv_eq, hab', hac', ↓reduceIte, hdu_a, hdv_a]; ring
          · have hdu_b : du' b' = 0 := by rw [← hv_eq]; simp [du', hv'_ne_u]
            have hdv_b : dv' b' = 1 := by rw [← hv_eq]; simp [dv']
            simp only [hv_eq, hab'.symm, hbc', ↓reduceIte, hdu_b, hdv_b]; ring
          · have hdu_c : du' c' = 0 := by rw [← hv_eq]; simp [du', hv'_ne_u]
            have hdv_c : dv' c' = 1 := by rw [← hv_eq]; simp [dv']
            simp only [hv_eq, hac'.symm, hbc'.symm, ↓reduceIte, hdu_c, hdv_c]; ring
        
        rcases hpδ_star with ⟨τ₂, hτ₂, hu_τ₂, w₂, hw₂_diff, hpδ_tri₂⟩
        obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hc_sum, hpδ_eq₂⟩ := (hHull3 _ _ _ p_δ).mp hpδ_tri₂
        obtain ⟨hgu₂, _, hgi₂⟩ := hStarEval u hu τ₂ hτ₂ hu_τ₂ w₂ hw₂_diff c₀ c₁ c₂ hc₀ hc₁ hc₂ hc_sum
        have hgv_le_gu : g₁ p_δ v' ≤ g₁ p_δ u := by
          rw [← hpδ_eq₂] at hgu₂ hgi₂
          linarith [hgi₂ v' hv'_ne_u]
        linarith
      
      refine ⟨by rwa [hx2_abs], by rwa [hx2_abs], hp_in_int, ?_⟩
      intro τ hτ hu_τ v hv_diff μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hμ_sum hx_xy
      have hv_ne_u : v ≠ u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hv_diff).2
      have hp_star : p ∈ dualStar2D qPos dTris u := hSubStar hp_in_int.1
      rcases hp_star with ⟨τ_p, hτ_p, hu_τp, w_p, hwp_diff, hp_trip⟩
      obtain ⟨ν₀, ν₁, ν₂, hν₀, hν₁, hν₂, hν_sum, hp_eqp⟩ := (hHull3 _ _ _ p).mp hp_trip
      have hν₀_pos : 0 < ν₀ := by
        rcases eq_or_lt_of_le hν₀ with rfl | hpos
        · exfalso; apply hp_not_gam
          refine ⟨τ_p, hτ_p, hu_τp, w_p, hwp_diff, ?_⟩
          rw [segment_eq_image]
          refine ⟨ν₂, ⟨hν₂, by linarith⟩, ?_⟩
          have hν₁_eq : ν₁ = 1 - ν₂ := by linarith
          rw [hp_eqp, hν₁_eq]; simp
        · exact hpos
      have hx_from_p : (x 0, x 1) =
          ((1 - s) + s * ν₀) • qPos u + (s * ν₁) • ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w_p) +
            (s * ν₂) • dTriCentroid2D qPos τ_p := by
        have hxp : (x 0, x 1) = (1 - s) • qPos u + s • p := by
          dsimp [p, y]
          rw [hx2_abs]
          ext
          · dsimp [O_u]; simp [BraidClosure.mkR3]; field_simp [hs_ne]; ring
          · dsimp [O_u]; simp [BraidClosure.mkR3]; field_simp [hs_ne]; ring
        rw [hxp, hp_eqp]
        ext <;> simp <;> ring
      obtain ⟨hgu_x1, _, hgi_x1⟩ := hStarEval u hu τ_p hτ_p hu_τp w_p hwp_diff
        ((1 - s) + s * ν₀) (s * ν₁) (s * ν₂)
        (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
      obtain ⟨hgu_x2, hgv_x2, _⟩ := hStarEval u hu τ hτ hu_τ v hv_diff
        μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hμ_sum
      rw [← hx_from_p] at hgu_x1 hgi_x1
      rw [← hx_xy] at hgu_x2 hgv_x2
      have hgv_le : g₁ (x 0, x 1) v ≤ (s * ν₁) / 2 + (s * ν₂) / 3 := hgi_x1 v hv_ne_u
      have hdiff_ge : (1 - s) + s * ν₀ ≤ g₁ (x 0, x 1) u - g₁ (x 0, x 1) v := by linarith
      have hμ₀_eq : g₁ (x 0, x 1) u - g₁ (x 0, x 1) v = μ₀ := by linarith
      have hsν₀_pos : 0 < s * ν₀ := mul_pos hs_pos hν₀_pos
      rw [hx2_abs]
      linarith

  
  have hWRay3 : ∀ (a p₁ p₂ x : ℝ × ℝ),
      wRay [a, p₁, p₂] x = edgeCrossInt a p₁ x + edgeCrossInt p₁ p₂ x - edgeCrossInt a p₂ x := by
    intro a p₁ p₂ x
    have hFin3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
    change ((List.finRange 3).map (fun i =>
      edgeCrossInt ([a, p₁, p₂][i.val]'i.isLt)
        ([a, p₁, p₂][(i.val + 1) % 3]'(Nat.mod_lt _ (by decide))) x)).sum = _
    rw [hFin3]
    simp only [List.map, List.sum_cons, List.sum_nil]
    change edgeCrossInt a p₁ x + (edgeCrossInt p₁ p₂ x + (edgeCrossInt p₂ a x + 0)) = _
    rw [hOverlay.1.1 p₂ a x]
    ring

  have hLenLeSum : ∀ (L : List (List ℝ)), (∀ ts ∈ L, ts ≠ []) →
      L.length ≤ (L.map List.length).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons hd tl ih =>
      intro hne
      have h1 : 0 < hd.length := List.length_pos_of_ne_nil (hne hd (by simp))
      have h2 : tl.length ≤ (tl.map List.length).sum :=
        ih (fun ts hts => hne ts (List.mem_cons_of_mem hd hts))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

  have hFindBlock : ∀ (L : List (List ℝ)) (k : ℕ),
      k < (L.map List.length).sum →
      ∃ (r : ℕ) (hr : r < L.length) (mb : Fin (L[r]'hr).length),
        ((L.take r).map List.length).sum + mb.val = k := by
    intro L
    induction L with
    | nil =>
      intro k hk; simp at hk
    | cons hd tl ih =>
      intro k hk
      simp only [List.map_cons, List.sum_cons] at hk
      by_cases h0 : k < hd.length
      · exact ⟨0, by simp, ⟨k, h0⟩, by simp⟩
      · obtain ⟨r, hr, mb, heq⟩ := ih (k - hd.length) (by omega)
        refine ⟨r + 1, Nat.succ_lt_succ hr, mb, ?_⟩
        rw [show (hd :: tl).take (r + 1) = hd :: tl.take r from rfl, List.map_cons, List.sum_cons]
        omega

  have hParam2D : ∀ u ∈ DVerts, ∀ b : Bool,
      ∃ (domTris2D_ub : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Φ_lid2D_ub : ℝ × ℝ → (Fin K₁.n → ℝ)),
        let D_dom : Set (ℝ × ℝ) := dualStar2D qPos dTris u
        let z_b : ℝ := if b then 1 else -1
        domTris2D_ub ≠ [] ∧
        (⋃ d ∈ domTris2D_ub, triHull2D d) = D_dom ∧
        (∀ d ∈ domTris2D_ub, 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1)) ∧
        List.Pairwise (fun d₁ d₂ => Disjoint (triInt2D d₁) (triInt2D d₂)) domTris2D_ub ∧
        ContinuousOn Φ_lid2D_ub D_dom ∧
        Set.InjOn Φ_lid2D_ub D_dom ∧
        (∀ d ∈ domTris2D_ub,
          (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin K₁.n → ℝ), Set.EqOn Φ_lid2D_ub A (triHull2D d)) ∧
          (∃ (w : Fin K₁.n) (s₂ : Finset (Fin K₁.n))
              (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
            w ∉ DVerts ∧ w ≠ u ∧ t₁ ∈ K₁.tets ∧ sideOfTet t₁ = b ∧
            ({u, w} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ tetFinset t₁ ∧
            Φ_lid2D_ub '' (triHull2D d) ⊆
              convexHull ℝ ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
                simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)))) ∧
        (∀ p ∈ dualGammaInt2D qPos dTris u,
          Φ_lid2D_ub p = Ψ_wall u b (BraidClosure.mkR3 p.1 p.2 z_b)) ∧
        (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
          ∀ p ∈ D_dom, Φ_lid2D_ub p ∉ K₁.bdryCarrier) ∧
        (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
          ∀ hne : 0 < (rimSegs u b).length,
            let p_first := ((rimSegs u b)[0]'hne).1
            let p_last := ((rimSegs u b)[(rimSegs u b).length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).2.1
            ∀ p ∈ D_dom,
              Φ_lid2D_ub p ∈ K₁.bdryCarrier ↔
                p ∈ segment ℝ p_last (qPos u) ∪ segment ℝ (qPos u) p_first) := by
    intro u hu b
    set D_dom : Set (ℝ × ℝ) := dualStar2D qPos dTris u
    set z_b : ℝ := if b then 1 else -1
    set rs := rimSegs u b
    set R := rs.length
    have hqu_sq : qPos u ∈ closedSquare2 1 := hStar_qu_sq u hu
    have hMaxLe1 : max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 := max_le hqu_sq.1 hqu_sq.2
    have hRim := (hWall u hu b).2.2.2.2.2.2.2.2.2.2
    obtain ⟨hRs_ne, hGamUnion, hStarUnion, hSegDet, hSegDisj, hSegChain,
      hRimLt1, hRimEq1, _, hSegEvalAll⟩ := hRim
    change rs ≠ [] at hRs_ne
    change dualGammaInt2D qPos dTris u = ⋃ seg ∈ rs, segment ℝ seg.1 seg.2.1 at hGamUnion
    change D_dom = ⋃ seg ∈ rs, triHull2D (qPos u, seg.1, seg.2.1) at hStarUnion
    change ∀ seg ∈ rs, 0 < det2D (seg.1 - qPos u) (seg.2.1 - qPos u) at hSegDet
    change ∀ i j : Fin R, i ≠ j →
      Disjoint (interior (triHull2D (qPos u, (rs[i.val]'i.isLt).1, (rs[i.val]'i.isLt).2.1)))
               (interior (triHull2D (qPos u, (rs[j.val]'j.isLt).1, (rs[j.val]'j.isLt).2.1))) at hSegDisj
    change ∀ k : ℕ, ∀ hk : k + 1 < R,
      (rs[k]'(Nat.lt_of_succ_lt hk)).2.1 = (rs[k + 1]'hk).1 ∧
      (rs[k]'(Nat.lt_of_succ_lt hk)).2.2.2 = (rs[k + 1]'hk).2.2.1 at hSegChain
    have hR_pos : 0 < R := List.length_pos_of_ne_nil hRs_ne
    let domFan : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
      rs.map (fun seg => (qPos u, seg.1, seg.2.1))
    have hDomFan_ne : domFan ≠ [] := by
      cases h : rs with
      | nil => exact absurd h hRs_ne
      | cons _ _ => simp [domFan, h]
    have hDomFan_union : (⋃ T ∈ domFan, triHull2D T) = D_dom := by
      rw [hStarUnion]
      ext p
      simp only [Set.mem_iUnion, domFan, List.mem_map]
      exact ⟨fun ⟨_, ⟨seg, hseg, rfl⟩, hp⟩ => ⟨seg, hseg, hp⟩,
             fun ⟨seg, hseg, hp⟩ => ⟨_, ⟨seg, hseg, rfl⟩, hp⟩⟩
    have hDomFan_det : ∀ T ∈ domFan, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
      intro T hT
      rcases List.mem_map.mp hT with ⟨seg, hseg, rfl⟩
      exact hSegDet seg hseg
    have hDomFan_pw : List.Pairwise (fun T₁ T₂ => Disjoint (triInt2D T₁) (triInt2D T₂)) domFan := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hiR : i < R := by simpa [domFan, R] using hi
      have hjR : j < R := by simpa [domFan, R] using hj
      have hTi : domFan[i]'hi = (qPos u, (rs[i]'hiR).1, (rs[i]'hiR).2.1) := by simp [domFan]
      have hTj : domFan[j]'hj = (qPos u, (rs[j]'hjR).1, (rs[j]'hjR).2.1) := by simp [domFan]
      have hSub_i : triInt2D (domFan[i]'hi) ⊆ interior (triHull2D (domFan[i]'hi)) :=
        (hCramer2D _ (hDomFan_det _ (List.getElem_mem _))).2.2.2
      have hSub_j : triInt2D (domFan[j]'hj) ⊆ interior (triHull2D (domFan[j]'hj)) :=
        (hCramer2D _ (hDomFan_det _ (List.getElem_mem _))).2.2.2
      refine Disjoint.mono hSub_i hSub_j ?_
      rw [hTi, hTj]
      exact hSegDisj ⟨i, hiR⟩ ⟨j, hjR⟩ (fun h => Nat.ne_of_lt hij (congrArg Fin.val h))

    
    have hDomFanWinding : ∀ x : ℝ × ℝ,
        (domFan.map (fun T => wRay [T.1, T.2.1, T.2.2] x)).sum =
          (rs.map (fun seg => edgeCrossInt seg.1 seg.2.1 x)).sum +
            edgeCrossInt (qPos u) (rs[0]'hR_pos).1 x -
            edgeCrossInt (qPos u) (rs[R - 1]'(by omega)).2.1 x := by
      intro x
      have hTel : ∀ n : ℕ, 1 ≤ n → ∀ hn : n ≤ R,
          ((rs.take n).map (fun seg => wRay [qPos u, seg.1, seg.2.1] x)).sum =
            ((rs.take n).map (fun seg => edgeCrossInt seg.1 seg.2.1 x)).sum +
              edgeCrossInt (qPos u) (rs[0]'hR_pos).1 x -
              edgeCrossInt (qPos u) (rs[n - 1]'(by omega)).2.1 x := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ m ihm =>
          intro _ hm1
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · have htake1 : rs.take 1 = [rs[0]'hR_pos] := by
              rw [show (1 : ℕ) = 0 + 1 from rfl, List.take_add_one, List.getElem?_eq_getElem hR_pos]
              rfl
            simp only [htake1, List.map_singleton, List.sum_singleton, Nat.sub_self, hWRay3]
            ring
          · have htake_m : rs.take (m + 1) = rs.take m ++ [rs[m]'(by omega)] := by
              rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
              rfl
            have hlink : (rs[m - 1]'(by omega)).2.1 = (rs[m]'(by omega)).1 := by
              have h := (hSegChain (m - 1) (by omega)).1
              have hm_eq : m - 1 + 1 = m := by omega
              simpa only [hm_eq] using h
            rw [htake_m, List.map_append, List.sum_append, ihm hm_pos (by omega),
                List.map_singleton, List.sum_singleton, hWRay3,
                List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hlink]
            simp only [Nat.add_sub_cancel]
            ring
      have hMapEq : domFan.map (fun T => wRay [T.1, T.2.1, T.2.2] x) =
          rs.map (fun seg => wRay [qPos u, seg.1, seg.2.1] x) := by
        simp [domFan, List.map_map]
      rw [hMapEq]
      have hTakeAll : rs.take R = rs := List.take_length
      simpa only [hTakeAll] using hTel R hR_pos le_rfl

    
    have hSlice_ub := hSlice u hu b
    set fullBdry := rs.map (fun s => (s.2.2.1, s.2.2.2)) ++ bdryChain u b
    set R_car : Set (Fin K₁.n → ℝ) := ⋃ r ∈ resFlags u b, zhFlagTriHull r.2.2.2
    set P_car : Set (ℝ × ℝ) := ⋃ P ∈ P_list u b, triHull2D P
    rcases hRes u hu b with ⟨_, _, _, _, _, _, _, hRes_items_raw, _, _, _, _, _,
      hRes_lt1, hRes_eq1, _, _, hRes_bdry⟩
    have hRes_items : ∀ r ∈ resFlags u b,
        let w := r.1; let s₂ := r.2.1; let t₁ := r.2.2.1; let fTri := r.2.2.2
        w ∉ DVerts ∧ w ≠ u ∧ t₁ ∈ K₁.tets ∧ sideOfTet t₁ = b ∧
        ({u, w} : Finset (Fin K₁.n)) ⊂ s₂ ∧ s₂ ⊂ tetFinset t₁ ∧
        zhFlagTriVerts fTri =
          ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) := by
      intro r hr
      have h := hRes_items_raw r hr
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
    obtain ⟨hAlpha_len, hAlpha_wf, hQhat_simp, hQhat_len, hPlist_ne, hPlist_det, hPlist_pw,
      hPlist_bdryE, hPlist_intE, hΘ_cont, hΘ_bij, hΘ_tri, hΘ_edge⟩ := hSlice_ub
    change (alphas u b).length = fullBdry.length at hAlpha_len
    have hR_le_alpha : R ≤ (alphas u b).length := by
      rw [hAlpha_len]; simp [fullBdry, R]

    
    have hBaseData : ∃ (Q_base : List (ℝ × ℝ)) (domAlphas : List (List ℝ)),
        IsPosOrientedSimplePoly2D Q_base ∧
        domAlphas.length = Q_base.length ∧
        (∀ ts ∈ domAlphas,
          ts ≠ [] ∧
          (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
          (∀ m : ℕ, ∀ hm : m + 1 < ts.length, ts[m]'(Nat.lt_of_succ_lt hm) < ts[m + 1]'hm) ∧
          (∀ t ∈ ts, 0 ≤ t ∧ t < 1)) ∧
        (domAlphas.map List.length).sum = (Q_hat u b).length ∧
        polyEdgeSet2D Q_base ⊆ (⋃ T ∈ domFan, triHull2D T) ∧
        (∀ x : ℝ × ℝ, (domFan.map (fun T => wRay [T.1, T.2.1, T.2.2] x)).sum = wRay Q_base x) ∧
        R ≤ Q_base.length ∧
        domAlphas.take R = (alphas u b).take R ∧
        (∀ j : Fin R, ∀ hjb : j.val < Q_base.length, ∀ hja : j.val < domAlphas.length,
          Q_base[j.val]'hjb = (rs[j.val]'j.isLt).1 ∧
          Q_base[(j.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjb)) =
            (rs[j.val]'j.isLt).2.1 ∧
          domAlphas[j.val]'hja = (alphas u b)[j.val]'(Nat.lt_of_lt_of_le j.isLt hR_le_alpha)) ∧
        (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
          ∃ N_rem : ℕ, 1 ≤ N_rem ∧
            Q_base = rs.map (fun seg => seg.1) ++ [(rs[R - 1]'(by omega)).2.1, qPos u] ∧
            domAlphas = (alphas u b).take R ++
              [[(0 : ℝ)], (List.range N_rem).map (fun m : ℕ => (m : ℝ) / (N_rem : ℝ))]) := by
      rcases lt_or_eq_of_le hMaxLe1 with hLt1 | hEq1
      · 
        let Q_base : List (ℝ × ℝ) := rs.map (fun seg => seg.1)
        let domAlphas : List (List ℝ) := alphas u b
        have hBdryNil : bdryChain u b = [] := hRes_lt1 hLt1
        obtain ⟨_, _, hPos_Q, hClose_Q⟩ := hRimLt1 hLt1
        have hClose1 : (rs[R - 1]'(by omega)).2.1 = (rs[0]'hR_pos).1 := (hClose_Q hR_pos).1
        have hLen_Qb : Q_base.length = rs.length := List.length_map _
        have hLen_da : domAlphas.length = Q_base.length := by
          dsimp [domAlphas]; rw [hAlpha_len, hLen_Qb]; simp [fullBdry, hBdryNil]
        have hEdge_i : ∀ (i : ℕ) (hi : i < Q_base.length),
            Q_base[i]'hi = (rs[i]'(hLen_Qb ▸ hi)).1 ∧
            Q_base[(i + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) =
              (rs[i]'(hLen_Qb ▸ hi)).2.1 := by
          intro i hi
          have hiR : i < R := by dsimp [R]; rwa [← hLen_Qb]
          refine ⟨by simp [Q_base], ?_⟩
          by_cases hi1 : i + 1 < R
          · have hmod : (i + 1) % Q_base.length = i + 1 := by rw [hLen_Qb]; exact Nat.mod_eq_of_lt hi1
            simp only [hmod, Q_base, List.getElem_map]
            exact (hSegChain i hi1).1.symm
          · have hi_last : i = R - 1 := by omega
            have hmod : (i + 1) % Q_base.length = 0 := by
              rw [hLen_Qb, show i + 1 = rs.length by omega, Nat.mod_self]
            simp only [hmod, Q_base, List.getElem_map]
            rw [← hClose1]; simp only [hi_last]
        refine ⟨Q_base, domAlphas, hPos_Q, hLen_da, hAlpha_wf, hQhat_len.symm, ?_, ?_,
          by rw [hLen_Qb], rfl, ?_, fun hEq => by linarith⟩
        · intro p hp
          unfold polyEdgeSet2D at hp
          obtain ⟨i, hp_seg⟩ := Set.mem_iUnion.mp hp
          obtain ⟨ha_eq, hb_eq⟩ := hEdge_i i.val i.isLt
          rw [ha_eq, hb_eq] at hp_seg
          have hiR : i.val < R := by dsimp [R]; rw [← hLen_Qb]; exact i.isLt
          have hT_mem : (qPos u, (rs[i.val]'hiR).1, (rs[i.val]'hiR).2.1) ∈ domFan :=
            List.mem_map.mpr ⟨rs[i.val]'hiR, List.getElem_mem _, rfl⟩
          refine Set.mem_iUnion₂.mpr ⟨_, hT_mem, ?_⟩
          exact (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hp_seg
        · intro x
          rw [hDomFanWinding x, hClose1, add_sub_cancel_right]
          unfold wRay
          congr 1
          symm
          apply List.ext_getElem
          · simp [hLen_Qb]
          · intro i hi1 hi2
            have hcast_val : ∀ {n m : ℕ} (h : n = m) (z : Fin n), (Fin.cast h z).val = z.val :=
              fun _ _ => rfl
            simp only [List.getElem_map, List.getElem_finRange, hcast_val]
            obtain ⟨ha_eq, hb_eq⟩ := hEdge_i i (by simpa using hi1)
            rw [ha_eq, hb_eq]
        · intro j hjb _
          obtain ⟨ha_eq, hb_eq⟩ := hEdge_i j.val hjb
          exact ⟨ha_eq, hb_eq, rfl⟩
      · 
        have hzs : 2 ≤ (dStarVerts u).length := ((hSide.2.1 u hu).2.2.2.2 hEq1).1
        have hBdry2 : 2 ≤ (bdryChain u b).length := hRes_eq1 hEq1
        set p_first := (rs[0]'hR_pos).1
        set p_last := (rs[R - 1]'(by omega)).2.1
        obtain ⟨_, _, _, hPos_raw, _, _⟩ := hRimEq1 hEq1 hR_pos hzs
        let Q_raw : List (ℝ × ℝ) := [qPos u] ++ rs.map (fun seg => seg.1) ++ [p_last]
        let Q_base : List (ℝ × ℝ) := rs.map (fun seg => seg.1) ++ [p_last, qPos u]
        have hRot_eq : rotList2D Q_raw 1 = Q_base := by
          simp [rotList2D, Q_raw, Q_base, List.append_assoc]
        have hPos_Q : IsPosOrientedSimplePoly2D Q_base := by
          rw [← hRot_eq]
          exact hOverlay.2.2.1 Q_raw 1 (by simp [Q_raw]) hPos_raw
        have hLen_Qb : Q_base.length = R + 2 := by simp [Q_base, R]
        let K_bdry : ℕ := (((alphas u b).drop R).map List.length).sum
        have hDrop_len : ((alphas u b).drop R).length = (bdryChain u b).length := by
          simp [List.length_drop, hAlpha_len, fullBdry, R]
        have hK_bdry_ge2 : 2 ≤ K_bdry := by
          have hle := hLenLeSum ((alphas u b).drop R)
            (fun ts hts => (hAlpha_wf ts (List.mem_of_mem_drop hts)).1)
          omega
        let N_rem : ℕ := K_bdry - 1
        have hN_rem_pos : 1 ≤ N_rem := by omega
        let ts_last : List ℝ := (List.range N_rem).map (fun m : ℕ => (m : ℝ) / (N_rem : ℝ))
        let domAlphas : List (List ℝ) := (alphas u b).take R ++ [[(0 : ℝ)], ts_last]
        have hLen_takeR : ((alphas u b).take R).length = R :=
          List.length_take_of_le hR_le_alpha
        have hLen_da : domAlphas.length = Q_base.length := by
          simp [domAlphas, hLen_takeR, hLen_Qb, ts_last]
        have hWf_da : ∀ ts ∈ domAlphas,
            ts ≠ [] ∧
            (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
            (∀ m : ℕ, ∀ hm : m + 1 < ts.length, ts[m]'(Nat.lt_of_succ_lt hm) < ts[m + 1]'hm) ∧
            (∀ t ∈ ts, 0 ≤ t ∧ t < 1) := by
          intro ts hts
          simp only [domAlphas, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hts
          rcases hts with h_take | rfl | rfl
          · exact hAlpha_wf ts (List.mem_of_mem_take h_take)
          · refine ⟨by simp, fun _ => rfl, fun m hm => by simp at hm, fun t ht => ?_⟩
            rw [List.mem_singleton.mp ht]; exact ⟨le_rfl, zero_lt_one⟩
          · have hN_rpos : (0 : ℝ) < (N_rem : ℝ) := Nat.cast_pos.mpr hN_rem_pos
            refine ⟨by simp [ts_last]; omega,
              fun _ => by simp [ts_last],
              fun m hm => ?_, fun t ht => ?_⟩
            · simp only [ts_last, List.length_map, List.length_range] at hm
              simp only [ts_last, List.getElem_map, List.getElem_range]
              exact div_lt_div_of_pos_right (by push_cast; linarith) hN_rpos
            · rcases List.mem_map.mp ht with ⟨m, hm_r, rfl⟩
              have hm_lt : m < N_rem := List.mem_range.mp hm_r
              exact ⟨div_nonneg (Nat.cast_nonneg m) (le_of_lt hN_rpos),
                (div_lt_one hN_rpos).mpr (Nat.cast_lt.mpr hm_lt)⟩
        have hSum_da : (domAlphas.map List.length).sum = (Q_hat u b).length := by
          have hSplitSum : (((alphas u b).take R).map List.length).sum + K_bdry =
              ((alphas u b).map List.length).sum := by
            dsimp [K_bdry]
            rw [← List.sum_append, ← List.map_append, List.take_append_drop]
          rw [hQhat_len, ← hSplitSum]
          simp only [domAlphas, ts_last, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.length_singleton, List.length_map, List.length_range]
          omega
        have hEdge_ltR : ∀ (i : ℕ) (hiR : i < R) (hiQ : i < Q_base.length),
            Q_base[i]'hiQ = (rs[i]'hiR).1 ∧
            Q_base[(i + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiQ)) =
              (rs[i]'hiR).2.1 := by
          intro i hiR hiQ
          have hi_map : i < (rs.map (fun seg => seg.1)).length := by rw [List.length_map]; exact hiR
          have ha_eq : Q_base[i]'hiQ = (rs[i]'hiR).1 := by
            dsimp [Q_base]; rw [List.getElem_append_left hi_map]; simp
          refine ⟨ha_eq, ?_⟩
          have hmod : (i + 1) % Q_base.length = i + 1 := by
            rw [hLen_Qb]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          by_cases hi1 : i + 1 < R
          · have hi1_map : i + 1 < (rs.map (fun seg => seg.1)).length := by rw [List.length_map]; exact hi1
            dsimp [Q_base]; rw [List.getElem_append_left hi1_map, List.getElem_map]
            exact (hSegChain i hi1).1.symm
          · have hi_last : i = R - 1 := by omega
            have hi1_ge : (rs.map (fun seg => seg.1)).length ≤ i + 1 := by simp; omega
            dsimp [Q_base]
            rw [List.getElem_append_right hi1_ge]
            have hidx0 : i + 1 - (rs.map (fun seg => seg.1)).length = 0 := by rw [List.length_map]; omega
            simp only [hidx0, List.getElem_cons_zero]
            dsimp [p_last]; simp only [hi_last]
        have hEdge_R : Q_base[R]'(by omega) = p_last ∧
            Q_base[(R + 1) % Q_base.length]'(Nat.mod_lt _ (by omega)) = qPos u := by
          have hge1 : (rs.map (fun seg => seg.1)).length ≤ R := by simp [R]
          have hge2 : (rs.map (fun seg => seg.1)).length ≤ R + 1 := by simp [R]
          have hmod : (R + 1) % Q_base.length = R + 1 := by
            rw [hLen_Qb]; exact Nat.mod_eq_of_lt (by omega)
          refine ⟨?_, ?_⟩
          · dsimp [Q_base]; rw [List.getElem_append_right hge1]; simp [R]
          · simp only [hmod]; dsimp [Q_base]; rw [List.getElem_append_right hge2]; simp [R]
        have hEdge_R1 : Q_base[R + 1]'(by omega) = qPos u ∧
            Q_base[(R + 2) % Q_base.length]'(Nat.mod_lt _ (by omega)) = p_first := by
          have hge2 : (rs.map (fun seg => seg.1)).length ≤ R + 1 := by simp [R]
          have hlt0 : 0 < (rs.map (fun seg => seg.1)).length := by rw [List.length_map]; exact hR_pos
          have hmod : (R + 2) % Q_base.length = 0 := by rw [hLen_Qb, Nat.mod_self]
          refine ⟨?_, ?_⟩
          · dsimp [Q_base]; rw [List.getElem_append_right hge2]; simp [R]
          · simp only [hmod]; dsimp [Q_base]; rw [List.getElem_append_left hlt0]; simp [p_first]
        refine ⟨Q_base, domAlphas, hPos_Q, hLen_da, hWf_da, hSum_da, ?_, ?_,
          by omega, ?_, ?_, ?_⟩
        · intro p hp
          unfold polyEdgeSet2D at hp
          obtain ⟨i, hp_seg⟩ := Set.mem_iUnion.mp hp
          by_cases hiR : i.val < R
          · obtain ⟨ha_eq, hb_eq⟩ := hEdge_ltR i.val hiR i.isLt
            rw [ha_eq, hb_eq] at hp_seg
            have hT_mem : (qPos u, (rs[i.val]'hiR).1, (rs[i.val]'hiR).2.1) ∈ domFan :=
              List.mem_map.mpr ⟨rs[i.val]'hiR, List.getElem_mem _, rfl⟩
            exact Set.mem_iUnion₂.mpr ⟨_, hT_mem,
              (convex_convexHull ℝ _).segment_subset
                (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hp_seg⟩
          · by_cases hi_eqR : i.val = R
            · have hp_seg' : p ∈ segment ℝ p_last (qPos u) := by
                have ha : Q_base[i.val]'i.isLt = p_last := by
                  simpa only [hi_eqR] using hEdge_R.1
                have hb : Q_base[(i.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = qPos u := by
                  simpa only [hi_eqR] using hEdge_R.2
                rwa [ha, hb] at hp_seg
              have hT_mem : (qPos u, (rs[R - 1]'(by omega)).1, p_last) ∈ domFan :=
                List.mem_map.mpr ⟨rs[R - 1]'(by omega), List.getElem_mem _, rfl⟩
              exact Set.mem_iUnion₂.mpr ⟨_, hT_mem,
                (convex_convexHull ℝ _).segment_subset
                  (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hp_seg'⟩
            · have hi_eqR1 : i.val = R + 1 := by omega
              have hp_seg' : p ∈ segment ℝ (qPos u) p_first := by
                have ha : Q_base[i.val]'i.isLt = qPos u := by
                  simpa only [hi_eqR1] using hEdge_R1.1
                have hb : Q_base[(i.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = p_first := by
                  simpa only [hi_eqR1] using hEdge_R1.2
                rwa [ha, hb] at hp_seg
              have hT_mem : (qPos u, p_first, (rs[0]'hR_pos).2.1) ∈ domFan :=
                List.mem_map.mpr ⟨rs[0]'hR_pos, List.getElem_mem _, rfl⟩
              exact Set.mem_iUnion₂.mpr ⟨_, hT_mem,
                (convex_convexHull ℝ _).segment_subset
                  (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hp_seg'⟩
        · intro x
          rw [hDomFanWinding x]
          have hListEq : (List.finRange Q_base.length).map (fun i =>
              edgeCrossInt (Q_base[i.val]'i.isLt)
                (Q_base[(i.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x) =
              rs.map (fun seg => edgeCrossInt seg.1 seg.2.1 x) ++
                [edgeCrossInt p_last (qPos u) x, edgeCrossInt (qPos u) p_first x] := by
            apply List.ext_getElem
            · simp [hLen_Qb, R]
            · intro i hi1 hi2
              have hi_lt : i < R + 2 := by simpa [hLen_Qb] using hi1
              have hcast_val : ∀ {n m : ℕ} (h : n = m) (z : Fin n), (Fin.cast h z).val = z.val :=
                fun _ _ => rfl
              simp only [List.getElem_map, List.getElem_finRange, hcast_val]
              by_cases hiR : i < R
              · obtain ⟨ha_eq, hb_eq⟩ := hEdge_ltR i hiR (by simpa using hi1)
                have hiR_map : i < (rs.map (fun seg => edgeCrossInt seg.1 seg.2.1 x)).length := by
                  rw [List.length_map]; exact hiR
                rw [ha_eq, hb_eq, List.getElem_append_left hiR_map, List.getElem_map]
              · have hge : (rs.map (fun seg => edgeCrossInt seg.1 seg.2.1 x)).length ≤ i := by
                  rw [List.length_map]; omega
                rw [List.getElem_append_right hge]
                by_cases hi_eqR : i = R
                · subst hi_eqR
                  have hsub0 : R - (rs.map (fun seg => edgeCrossInt seg.1 seg.2.1 x)).length = 0 := by
                    simp [R]
                  simp only [hsub0, List.getElem_cons_zero]
                  rw [hEdge_R.1, hEdge_R.2]
                · have hi_eqR1 : i = R + 1 := by omega
                  subst hi_eqR1
                  have hsub1 : R + 1 - (rs.map (fun seg => edgeCrossInt seg.1 seg.2.1 x)).length = 1 := by
                    simp [R]
                  simp only [hsub1, List.getElem_cons_succ, List.getElem_cons_zero]
                  rw [hEdge_R1.1, hEdge_R1.2]
          unfold wRay
          rw [hListEq, List.sum_append, List.sum_cons, List.sum_cons, List.sum_nil,
              hOverlay.1.1 p_last (qPos u) x]
          dsimp [p_first, p_last]
          ring
        · dsimp [domAlphas]
          rw [List.take_append_of_le_length (by simp [hLen_takeR]), List.take_take, Nat.min_self]
        · intro j hjb hja
          obtain ⟨ha_eq, hb_eq⟩ := hEdge_ltR j.val j.isLt hjb
          refine ⟨ha_eq, hb_eq, ?_⟩
          dsimp [domAlphas]
          rw [List.getElem_append_left (by simp [hLen_takeR, j.isLt]), List.getElem_take]
        · exact fun _ => ⟨N_rem, hN_rem_pos, rfl, rfl⟩

    obtain ⟨Q_base, domAlphas, hPos_Qb, hLen_da, hWf_da, hSum_da, hSubEdge_Qb,
      hWind_Qb, hR_le_Qb, hTakeR_da, hRimMatch_da, hCaseB_da⟩ := hBaseData

    
    have hSubProp := hOverlay.2.1 Q_base domAlphas hPos_Qb hLen_da hWf_da
    set Q_dom := (List.finRange Q_base.length).flatMap (fun j =>
      let a := Q_base[j.val]'j.isLt
      let b_pt := Q_base[(j.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      zhSubdivSegPts a b_pt (domAlphas.getD j.val [0]))
    obtain ⟨hPos_Qdom, hLen_Qdom_sum, hEdgeEq_Qdom, hWRayEq_Qdom⟩ := hSubProp
    have hLen_Qdom : Q_dom.length = (Q_hat u b).length := hLen_Qdom_sum.trans hSum_da
    have hQb_pos : 0 < Q_base.length := Nat.lt_of_lt_of_le hR_pos hR_le_Qb

    
    let blocks : Fin Q_base.length → List (ℝ × ℝ) := fun j =>
      let a := Q_base[j.val]'j.isLt
      let b_pt := Q_base[(j.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      zhSubdivSegPts a b_pt (domAlphas.getD j.val [0])
    have hBlocks_eq : ∀ (j : Fin Q_base.length) (hj : j.val < domAlphas.length),
        blocks j = zhSubdivSegPts (Q_base[j.val]'j.isLt)
          (Q_base[(j.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
          (domAlphas[j.val]'hj) := by
      intro j hj
      dsimp [blocks]
      rw [List.getD_eq_getElem domAlphas [0] hj]
    have hFlatIdx0 : ∀ (j : Fin Q_base.length) (hj : j.val < domAlphas.length),
        let ts := domAlphas[j.val]'hj
        let off := ((domAlphas.take j.val).map List.length).sum
        let a := Q_base[j.val]'j.isLt
        let b_pt := Q_base[(j.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        ∀ m : Fin ts.length,
          ∃ h_idx : off + m.val < Q_dom.length,
            Q_dom[off + m.val]'h_idx = (1 - ts[m.val]'m.isLt) • a + (ts[m.val]'m.isLt) • b_pt := by
      intro j hj ts off a b_pt m
      have hj_fr : j.val < (List.finRange Q_base.length).length := by simp [j.isLt]
      have hSplit_fr : List.finRange Q_base.length =
          (List.finRange Q_base.length).take j.val ++
            j :: (List.finRange Q_base.length).drop (j.val + 1) := by
        conv_lhs => rw [← List.take_append_drop j.val (List.finRange Q_base.length),
          List.drop_eq_getElem_cons hj_fr]
        simp [List.getElem_finRange]
      have hQdom_split : Q_dom =
          ((List.finRange Q_base.length).take j.val).flatMap blocks ++
            (blocks j ++ ((List.finRange Q_base.length).drop (j.val + 1)).flatMap blocks) := by
        change (List.finRange Q_base.length).flatMap blocks = _
        conv_lhs => rw [hSplit_fr]
        rw [List.flatMap_append, List.flatMap_cons]
      set pre := ((List.finRange Q_base.length).take j.val).flatMap blocks
      set suf := ((List.finRange Q_base.length).drop (j.val + 1)).flatMap blocks
      have hPre_len : pre.length = off := by
        dsimp [pre, off]
        rw [List.length_flatMap]
        congr 1
        apply List.ext_getElem
        · simp [Nat.le_of_lt j.isLt, Nat.le_of_lt hj]
        · intro k hk1 hk2
          simp only [List.getElem_map, List.getElem_take, List.getElem_finRange]
          have hk_da : k < domAlphas.length := Nat.lt_trans (by simp at hk2; exact hk2.1) hj
          rw [hBlocks_eq _ hk_da]
          simp [zhSubdivSegPts]
      have hBj_len : (blocks j).length = ts.length := by
        rw [hBlocks_eq j hj]; simp [zhSubdivSegPts, ts]
      have h_idx : off + m.val < Q_dom.length := by
        rw [hQdom_split, List.length_append, List.length_append, hPre_len, hBj_len]
        omega
      refine ⟨h_idx, ?_⟩
      have h1 : Q_dom[off + m.val]'h_idx =
          (pre ++ (blocks j ++ suf))[off + m.val]'(hQdom_split ▸ h_idx) := by
        congr 1
      rw [h1, List.getElem_append_right (by rw [hPre_len]; omega),
          List.getElem_append_left (by rw [hPre_len, hBj_len]; have := m.isLt; omega)]
      have hsub : off + m.val - pre.length = m.val := by rw [hPre_len]; omega
      simp only [hsub, hBlocks_eq j hj, zhSubdivSegPts, List.getElem_map]
      rfl
    have hFlatStart : ∀ (j : Fin Q_base.length) (hj : j.val < domAlphas.length),
        let off := ((domAlphas.take j.val).map List.length).sum
        ∃ h_off : off < Q_dom.length, Q_dom[off]'h_off = Q_base[j.val]'j.isLt := by
      intro j hj off
      have hts_wf := hWf_da (domAlphas[j.val]'hj) (List.getElem_mem _)
      have h0 : 0 < (domAlphas[j.val]'hj).length := List.length_pos_of_ne_nil hts_wf.1
      obtain ⟨h_idx, h_eq⟩ := hFlatIdx0 j hj ⟨0, h0⟩
      dsimp only at h_idx h_eq
      simp only [Nat.add_zero] at h_idx h_eq
      refine ⟨h_idx, ?_⟩
      have hzero : (domAlphas[j.val]'hj)[0]'h0 = 0 := hts_wf.2.1 h0
      simpa only [hzero, sub_zero, one_smul, zero_smul, add_zero] using h_eq
    have hFlatSeg : ∀ (j : Fin Q_base.length) (hj : j.val < domAlphas.length),
        let ts := domAlphas[j.val]'hj
        let off := ((domAlphas.take j.val).map List.length).sum
        let a := Q_base[j.val]'j.isLt
        let b_pt := Q_base[(j.val + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        ∀ m : Fin ts.length,
          let t_lo := ts[m.val]'m.isLt
          let t_hi := if hm : m.val + 1 < ts.length then ts[m.val + 1]'hm else 1
          ∃ h_idx : off + m.val < Q_dom.length,
            Q_dom[off + m.val]'h_idx = (1 - t_lo) • a + t_lo • b_pt ∧
            Q_dom[(off + m.val + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx)) =
              (1 - t_hi) • a + t_hi • b_pt := by
      intro j hj ts off a b_pt m t_lo t_hi
      obtain ⟨h_idx, h_lo⟩ := hFlatIdx0 j hj m
      refine ⟨h_idx, h_lo, ?_⟩
      dsimp [t_hi]
      split_ifs with hm
      · obtain ⟨h_idx1, h_hi1⟩ := hFlatIdx0 j hj ⟨m.val + 1, hm⟩
        have hmod : (off + m.val + 1) % Q_dom.length = off + (m.val + 1) := by
          rw [Nat.add_assoc]; exact Nat.mod_eq_of_lt h_idx1
        simpa only [hmod] using h_hi1
      · have hts_len : ts.length = (domAlphas[j.val]'hj).length := rfl
        have hm_lt : m.val < ts.length := m.isLt
        have hm_last : m.val + 1 = (domAlphas[j.val]'hj).length := by omega
        have hOffNext : ((domAlphas.take (j.val + 1)).map List.length).sum = off + m.val + 1 := by
          rw [List.take_add_one, List.getElem?_eq_getElem hj]
          simp only [Option.toList_some, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]
          dsimp [off]; omega
        simp only [sub_self, zero_smul, one_smul, zero_add]
        by_cases hj1 : j.val + 1 < Q_base.length
        · obtain ⟨h_off', h_start'⟩ := hFlatStart ⟨j.val + 1, hj1⟩ (by omega)
          dsimp at h_off' h_start'
          have hmod1 : (off + m.val + 1) % Q_dom.length =
              ((domAlphas.take (j.val + 1)).map List.length).sum := by
            rw [hOffNext]; exact Nat.mod_eq_of_lt (hOffNext ▸ h_off')
          have hmod2 : (j.val + 1) % Q_base.length = j.val + 1 := Nat.mod_eq_of_lt hj1
          simpa only [hmod1, hmod2, b_pt] using h_start'
        · have hj_end : j.val + 1 = Q_base.length := by omega
          have hTakeAll : domAlphas.take (j.val + 1) = domAlphas :=
            List.take_of_length_le (by omega)
          have hSumM : off + m.val + 1 = Q_dom.length := by
            rw [← hOffNext, hTakeAll, hLen_Qdom_sum]
          obtain ⟨h_off0, h_start0⟩ := hFlatStart ⟨0, hQb_pos⟩ (by omega)
          dsimp only at h_off0 h_start0
          simp only [List.take_zero, List.map_nil, List.sum_nil] at h_off0 h_start0
          have hmod1 : (off + m.val + 1) % Q_dom.length = 0 := by
            rw [hSumM, Nat.mod_self]
          have hmod2 : (j.val + 1) % Q_base.length = 0 := by
            rw [hj_end, Nat.mod_self]
          simpa only [hmod1, hmod2, b_pt] using h_start0

    
    have hEdgeSub_Qdom : polyEdgeSet2D Q_dom ⊆ ⋃ T ∈ domFan, triHull2D T := by
      rw [hEdgeEq_Qdom]; exact hSubEdge_Qb
    have hWind_Qdom : ∀ x : ℝ × ℝ,
        (domFan.map (fun T => wRay [T.1, T.2.1, T.2.2] x)).sum = wRay Q_dom x := by
      intro x; rw [hWRayEq_Qdom x, hWind_Qb x]
    obtain ⟨domTris2D_ub, ψ_2d, hDT_ne, hDT_union, hDT_det, hDT_pw,
      hψ_cont, hψ_bij, hψ_tri, hψ_edge⟩ :=
      hOverlay.2.2.2 Q_dom (Q_hat u b) domFan (P_list u b)
        hPos_Qdom hQhat_simp hLen_Qdom hDomFan_ne hDomFan_det hDomFan_pw
        hEdgeSub_Qdom hWind_Qdom hPlist_ne hPlist_det hPlist_pw hPlist_bdryE hPlist_intE
    rw [hDomFan_union] at hDT_union hψ_cont hψ_bij

    let Φ_lid2D_ub : ℝ × ℝ → (Fin K₁.n → ℝ) := fun p => Θ_inv u b (ψ_2d p)
    have hBij_Φ : Set.BijOn Φ_lid2D_ub D_dom R_car := hΘ_bij.comp hψ_bij
    have hCont_Φ : ContinuousOn Φ_lid2D_ub D_dom := hΘ_cont.comp hψ_cont hψ_bij.mapsTo
    have hInj_Φ : Set.InjOn Φ_lid2D_ub D_dom := hBij_Φ.injOn

    refine ⟨domTris2D_ub, Φ_lid2D_ub, hDT_ne, hDT_union, hDT_det, hDT_pw,
      hCont_Φ, hInj_Φ, ?_, ?_, ?_, ?_⟩
    · 
      intro d hd
      obtain ⟨⟨A_2d, hEq_2d⟩, ⟨P, hP_mem, hSub_P⟩⟩ := hψ_tri d hd
      obtain ⟨⟨A_Θ, hEq_Θ⟩, ⟨r, hr_mem, hSub_r⟩⟩ := hΘ_tri P hP_mem
      obtain ⟨hw_nD, hw_u, ht₁, hside₁, huw_s2, hs2_t1, hVerts_r⟩ := hRes_items r hr_mem
      refine ⟨⟨A_Θ.comp A_2d, fun p hp => ?_⟩,
        ⟨r.1, r.2.1, r.2.2.1, hw_nD, hw_u, ht₁, hside₁, huw_s2, hs2_t1, ?_⟩⟩
      · dsimp [Φ_lid2D_ub]
        rw [hEq_Θ (hSub_P ⟨p, hp, rfl⟩), hEq_2d hp]
      · rintro z ⟨p, hp, rfl⟩
        have hz_r : Θ_inv u b (ψ_2d p) ∈ zhFlagTriHull r.2.2.2 :=
          hSub_r ⟨ψ_2d p, hSub_P ⟨p, hp, rfl⟩, rfl⟩
        unfold zhFlagTriHull at hz_r
        rwa [hVerts_r] at hz_r
    · 
      intro p hp_gam
      rw [hGamUnion] at hp_gam
      obtain ⟨seg, hseg_mem, hp_seg⟩ := Set.mem_iUnion₂.mp hp_gam
      obtain ⟨j_val, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hseg_mem
      rw [segment_eq_image] at hp_seg
      rcases hp_seg with ⟨α, hα, rfl⟩
      let j : Fin R := ⟨j_val, hj_lt⟩
      have hjb : j.val < Q_base.length := Nat.lt_of_lt_of_le j.isLt hR_le_Qb
      have hja : j.val < domAlphas.length := hLen_da.symm ▸ hjb
      have hj_alpha : j.val < (alphas u b).length := Nat.lt_of_lt_of_le j.isLt hR_le_alpha
      have hj_fb : j.val < fullBdry.length := hAlpha_len ▸ hj_alpha
      obtain ⟨hQb_a, hQb_b, hDa_j⟩ := hRimMatch_da j hjb hja
      set ts := (alphas u b)[j.val]'hj_alpha
      have hts_wf := hAlpha_wf ts (List.getElem_mem _)
      obtain ⟨m, β, hβ, hβ_eq⟩ := hUnitSubdiv ts hts_wf.1 hts_wf.2.1 hts_wf.2.2.1 hts_wf.2.2.2 α hα
      set t_lo := ts[m.val]'m.isLt
      set t_hi : ℝ := if hm : m.val + 1 < ts.length then ts[m.val + 1]'hm else 1
      have hOff_eq : ((domAlphas.take j.val).map List.length).sum =
          (((alphas u b).take j.val).map List.length).sum := by
        have htake_j : domAlphas.take j.val = (alphas u b).take j.val := by
          calc domAlphas.take j.val = (domAlphas.take R).take j.val := by
                rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt j.isLt)]
            _ = ((alphas u b).take R).take j.val := by rw [hTakeR_da]
            _ = (alphas u b).take j.val := by
                rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt j.isLt)]
        rw [htake_j]
      set off := (((alphas u b).take j.val).map List.length).sum
      have hDa_ts : domAlphas[j.val]'hja = ts := hDa_j
      have hm_da : m.val < (domAlphas[j.val]'hja).length := by rw [hDa_ts]; exact m.isLt
      obtain ⟨h_idx_dom, hQdom_0, hQdom_1⟩ := hFlatSeg ⟨j.val, hjb⟩ hja ⟨m.val, hm_da⟩
      simp only [hOff_eq, hQb_a, hQb_b] at h_idx_dom hQdom_0 hQdom_1
      have ht_lo_eq : (domAlphas[j.val]'hja)[m.val]'hm_da = t_lo := by
        dsimp [t_lo]; simp only [hDa_ts]
      have ht_hi_eq : (if hm : m.val + 1 < (domAlphas[j.val]'hja).length then
          (domAlphas[j.val]'hja)[m.val + 1]'hm else 1) = t_hi := by
        dsimp [t_hi]
        by_cases hm : m.val + 1 < ts.length <;> simp only [hDa_ts, hm, ↓reduceDIte]
      rw [ht_lo_eq] at hQdom_0
      rw [ht_hi_eq] at hQdom_1
      have hComb_pt : (1 - α) • (rs[j_val]'hj_lt).1 + α • (rs[j_val]'hj_lt).2.1 =
          (1 - β) • (Q_dom[off + m.val]'h_idx_dom) +
            β • (Q_dom[(off + m.val + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx_dom))) := by
        rw [hQdom_0, hQdom_1, ← hβ_eq]
        ext <;> simp <;> ring
      have h_idx_hat : off + m.val < (Q_hat u b).length := hLen_Qdom ▸ h_idx_dom
      have h_mod_hat : (off + m.val + 1) % Q_dom.length < (Q_hat u b).length := by
        rw [hLen_Qdom]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx_hat)
      have hψ_pt := hψ_edge ⟨off + m.val, h_idx_dom⟩ h_idx_hat h_mod_hat β hβ
      have hΘ_pt := hΘ_edge ⟨j.val, hj_fb⟩ hj_alpha m h_idx_hat β hβ
      have hfb_j : fullBdry[j.val]'hj_fb = ((rs[j_val]'hj_lt).2.2.1, (rs[j_val]'hj_lt).2.2.2) := by
        dsimp [fullBdry]
        rw [List.getElem_append_left (by simp [R, j.isLt]), List.getElem_map]
      dsimp only at hψ_pt hΘ_pt
      have hmod_eq : (off + m.val + 1) % Q_dom.length = (off + m.val + 1) % (Q_hat u b).length := by
        rw [hLen_Qdom]
      dsimp [Φ_lid2D_ub]
      rw [hComb_pt, hψ_pt]
      have hΘ_pt' : Θ_inv u b ((1 - β) • (Q_hat u b)[off + m.val]'h_idx_hat +
            β • (Q_hat u b)[(off + m.val + 1) % Q_dom.length]'h_mod_hat) =
          (1 - α) • simpBarycenter K₁.n (rs[j_val]'hj_lt).2.2.1 +
            α • simpBarycenter K₁.n (rs[j_val]'hj_lt).2.2.2 := by
        have hq1_eq : (Q_hat u b)[(off + m.val + 1) % Q_dom.length]'h_mod_hat =
            (Q_hat u b)[(off + m.val + 1) % (Q_hat u b).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx_hat)) := by
          congr 1
        rw [hq1_eq, hΘ_pt, hfb_j, hβ_eq]
      rw [hΘ_pt']
      exact ((hSegEvalAll (rs[j_val]'hj_lt) (List.getElem_mem _)).2.2.2 α hα).symm
    · 
      intro hLt1 p hp
      have hΦp : Φ_lid2D_ub p ∈ R_car := hBij_Φ.mapsTo hp
      rw [hRes_bdry (Φ_lid2D_ub p) hΦp, hRes_lt1 hLt1]
      simp
    · 
      intro hEq1 hne p_first p_last p hp
      obtain ⟨N_rem, hN_rem_pos, hQb_eq, hDa_eq⟩ := hCaseB_da hEq1
      set ts_last : List ℝ := (List.range N_rem).map (fun m : ℕ => (m : ℝ) / (N_rem : ℝ))
      set R_off : ℕ := (((alphas u b).take R).map List.length).sum
      let S_dom : Set (ℝ × ℝ) := segment ℝ p_last (qPos u) ∪ segment ℝ (qPos u) p_first
      let S_tar : Set (Fin K₁.n → ℝ) :=
        ⋃ e ∈ bdryChain u b, segment ℝ (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2)
      have hSdom_sub : S_dom ⊆ D_dom := by
        intro q hq
        rw [← hDomFan_union]
        rcases hq with hq_l | hq_r
        · have hT_mem : (qPos u, (rs[R - 1]'(by omega)).1, p_last) ∈ domFan :=
            List.mem_map.mpr ⟨rs[R - 1]'(by omega), List.getElem_mem _, rfl⟩
          exact Set.mem_iUnion₂.mpr ⟨_, hT_mem,
            (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hq_l⟩
        · have hT_mem : (qPos u, p_first, (rs[0]'hne).2.1) ∈ domFan :=
            List.mem_map.mpr ⟨rs[0]'hne, List.getElem_mem _, rfl⟩
          exact Set.mem_iUnion₂.mpr ⟨_, hT_mem,
            (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hq_r⟩
      have hLen_Qb : Q_base.length = R + 2 := by simp [hQb_eq, R]
      have hLen_takeR : ((alphas u b).take R).length = R := List.length_take_of_le hR_le_alpha
      
      have hEdgeDom_R : ∃ h_idx : R_off < Q_dom.length,
          Q_dom[R_off]'h_idx = p_last ∧
          Q_dom[(R_off + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx)) = qPos u := by
        have hjR : R < Q_base.length := by omega
        have hjR_da : R < domAlphas.length := hLen_da.symm ▸ hjR
        have hDa_R : domAlphas[R]'hjR_da = [(0 : ℝ)] := by
          have hge : ((alphas u b).take R).length ≤ R := by rw [hLen_takeR]
          simp only [hDa_eq, List.getElem_append_right hge, hLen_takeR,
            Nat.sub_self, List.getElem_cons_zero]
        have hOff_R : ((domAlphas.take R).map List.length).sum = R_off := by rw [hTakeR_da]
        have hm0 : 0 < (domAlphas[R]'hjR_da).length := by rw [hDa_R]; simp
        obtain ⟨h_idx, h0, h1⟩ := hFlatSeg ⟨R, hjR⟩ hjR_da ⟨0, hm0⟩
        have ha_R : Q_base[R]'hjR = p_last := by
          have hge : (rs.map (fun seg => seg.1)).length ≤ R := by simp [R]
          simp only [hQb_eq, List.getElem_append_right hge, List.length_map, R,
            Nat.sub_self, List.getElem_cons_zero]
          rfl
        have hb_R : Q_base[(R + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjR)) = qPos u := by
          have hmod : (R + 1) % Q_base.length = R + 1 := by rw [hLen_Qb]; exact Nat.mod_eq_of_lt (by omega)
          have hge : (rs.map (fun seg => seg.1)).length ≤ R + 1 := by simp [R]
          have hsub : R + 1 - (rs.map (fun seg => seg.1)).length = 1 := by simp [R]
          simp only [hmod]
          simp only [hQb_eq, List.getElem_append_right hge, hsub,
            List.getElem_cons_succ, List.getElem_cons_zero]
        have ht0 : (domAlphas[R]'hjR_da)[0]'hm0 = 0 := by simp [hDa_R]
        have ht1 : (if hm : 0 + 1 < (domAlphas[R]'hjR_da).length then
            (domAlphas[R]'hjR_da)[0 + 1]'hm else 1) = 1 := by simp [hDa_R]
        dsimp only at h_idx h0 h1
        simp only [hOff_R, Nat.add_zero] at h_idx
        refine ⟨h_idx, ?_, ?_⟩
        · simpa only [hOff_R, Nat.add_zero, ha_R, hb_R, ht0, sub_zero, one_smul, zero_smul, add_zero] using h0
        · simpa only [hOff_R, Nat.add_zero, ha_R, hb_R, ht1, sub_self, zero_smul, one_smul, zero_add] using h1
      have hEdgeDom_R1 : ∀ (m : Fin N_rem),
          let t_lo := ts_last[m.val]'(by simp [ts_last])
          let t_hi : ℝ := if hm : m.val + 1 < N_rem then ts_last[m.val + 1]'(by simp [ts_last, hm]) else 1
          ∃ h_idx : R_off + 1 + m.val < Q_dom.length,
            Q_dom[R_off + 1 + m.val]'h_idx = (1 - t_lo) • qPos u + t_lo • p_first ∧
            Q_dom[(R_off + 1 + m.val + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx)) =
              (1 - t_hi) • qPos u + t_hi • p_first := by
        intro m t_lo t_hi
        have hjR1 : R + 1 < Q_base.length := by omega
        have hjR1_da : R + 1 < domAlphas.length := hLen_da.symm ▸ hjR1
        have hDa_R1 : domAlphas[R + 1]'hjR1_da = ts_last := by
          have hge : ((alphas u b).take R).length ≤ R + 1 := by simp [hLen_takeR]
          have hsub : R + 1 - ((alphas u b).take R).length = 1 := by simp [hLen_takeR]
          simp only [hDa_eq, List.getElem_append_right hge, hsub,
            List.getElem_cons_succ, List.getElem_cons_zero]
        have hOff_R1 : ((domAlphas.take (R + 1)).map List.length).sum = R_off + 1 := by
          have hjR_da : R < domAlphas.length := by omega
          have hge : ((alphas u b).take R).length ≤ R := by rw [hLen_takeR]
          have hDa_R : domAlphas[R]'hjR_da = [(0 : ℝ)] := by
            simp only [hDa_eq, List.getElem_append_right hge, hLen_takeR,
              Nat.sub_self, List.getElem_cons_zero]
          rw [List.take_add_one, List.getElem?_eq_getElem hjR_da, hTakeR_da, hDa_R]
          simp [R_off]
        have hm_da : m.val < (domAlphas[R + 1]'hjR1_da).length := by simp [hDa_R1, ts_last]
        obtain ⟨h_idx, h0, h1⟩ := hFlatSeg ⟨R + 1, hjR1⟩ hjR1_da ⟨m.val, hm_da⟩
        have ha_R1 : Q_base[R + 1]'hjR1 = qPos u := by
          have hge : (rs.map (fun seg => seg.1)).length ≤ R + 1 := by simp [R]
          have hsub : R + 1 - (rs.map (fun seg => seg.1)).length = 1 := by simp [R]
          simp only [hQb_eq, List.getElem_append_right hge, hsub,
            List.getElem_cons_succ, List.getElem_cons_zero]
        have hb_R1 : Q_base[(R + 1 + 1) % Q_base.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjR1)) = p_first := by
          have hmod : (R + 1 + 1) % Q_base.length = 0 := by
            rw [hLen_Qb, show R + 1 + 1 = R + 2 by omega, Nat.mod_self]
          have hlt0 : 0 < (rs.map (fun seg => seg.1)).length := by rw [List.length_map]; exact hR_pos
          simp only [hmod]
          simp only [hQb_eq, List.getElem_append_left hlt0, List.getElem_map]
          rfl
        have ht_lo_eq : (domAlphas[R + 1]'hjR1_da)[m.val]'hm_da = t_lo := by
          dsimp [t_lo]; simp only [hDa_R1]
        have hLen_tsl : ts_last.length = N_rem := by simp [ts_last]
        have ht_hi_eq : (if hm : m.val + 1 < (domAlphas[R + 1]'hjR1_da).length then
            (domAlphas[R + 1]'hjR1_da)[m.val + 1]'hm else 1) = t_hi := by
          dsimp [t_hi]
          by_cases hm : m.val + 1 < N_rem <;> simp only [hDa_R1, hLen_tsl, hm, ↓reduceDIte]
        dsimp only at h_idx h0 h1
        simp only [hOff_R1] at h_idx
        refine ⟨h_idx, ?_, ?_⟩
        · simpa only [hOff_R1, ha_R1, hb_R1, ht_lo_eq] using h0
        · simpa only [hOff_R1, ha_R1, hb_R1, ht_hi_eq] using h1

      
      have hFwd_bdry : ∀ q ∈ S_dom, Φ_lid2D_ub q ∈ S_tar := by
        intro q hq
        have hExIdx : ∃ (idx : ℕ) (h_idx : idx < Q_dom.length) (β : ℝ),
            R_off ≤ idx ∧ β ∈ Set.Icc (0 : ℝ) 1 ∧
            q = (1 - β) • (Q_dom[idx]'h_idx) +
              β • (Q_dom[(idx + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx))) := by
          rcases hq with hq_l | hq_r
          · rw [segment_eq_image] at hq_l
            rcases hq_l with ⟨β, hβ, rfl⟩
            obtain ⟨h_idx, h0, h1⟩ := hEdgeDom_R
            exact ⟨R_off, h_idx, β, le_rfl, hβ, by rw [h0, h1]⟩
          · rw [segment_eq_image] at hq_r
            rcases hq_r with ⟨α, hα, rfl⟩
            have hts_wf := hWf_da ts_last (by simp [hDa_eq, ts_last])
            obtain ⟨m, β, hβ, hβ_eq⟩ :=
              hUnitSubdiv ts_last hts_wf.1 hts_wf.2.1 hts_wf.2.2.1 hts_wf.2.2.2 α hα
            have hm_lt : m.val < N_rem := by simpa [ts_last] using m.isLt
            obtain ⟨h_idx, h0, h1⟩ := hEdgeDom_R1 ⟨m.val, hm_lt⟩
            refine ⟨R_off + 1 + m.val, h_idx, β, by omega, hβ, ?_⟩
            dsimp only at h0 h1 hβ_eq
            have hLen_tsl : ts_last.length = N_rem := by simp [ts_last]
            have ht_hi_eq : (if hm : m.val + 1 < ts_last.length then ts_last[m.val + 1]'hm else 1) =
                (if hm : m.val + 1 < N_rem then ts_last[m.val + 1]'(by simp [ts_last, hm]) else 1) := by
              by_cases hm : m.val + 1 < N_rem <;> simp only [hLen_tsl, hm, ↓reduceDIte]
            rw [ht_hi_eq] at hβ_eq
            set t_lo_m : ℝ := ts_last[m.val]'(by simp [ts_last, hm_lt])
            set t_hi_m : ℝ := if hm : m.val + 1 < N_rem then ts_last[m.val + 1]'(by simp [ts_last, hm]) else 1
            have h0' : Q_dom[R_off + 1 + m.val]'h_idx = (1 - t_lo_m) • qPos u + t_lo_m • p_first := h0
            have h1' : Q_dom[(R_off + 1 + m.val + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx)) =
                (1 - t_hi_m) • qPos u + t_hi_m • p_first := h1
            have hβ_eq' : (1 - β) * t_lo_m + β * t_hi_m = α := hβ_eq
            rw [h0', h1', ← hβ_eq']
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        obtain ⟨idx, h_idx, β, h_ge_Roff, hβ, rfl⟩ := hExIdx
        have h_lt_K : idx - R_off < (((alphas u b).drop R).map List.length).sum := by
          have hSumSplit : R_off + (((alphas u b).drop R).map List.length).sum = (Q_hat u b).length := by
            dsimp [R_off]
            rw [hQhat_len, ← List.sum_append, ← List.map_append, List.take_append_drop]
          rw [hLen_Qdom] at h_idx
          omega
        obtain ⟨r, hr_drop, mb, hmb_eq⟩ := hFindBlock ((alphas u b).drop R) (idx - R_off) h_lt_K
        have hr_bc : r < (bdryChain u b).length := by
          have : ((alphas u b).drop R).length = (bdryChain u b).length := by
            simp [List.length_drop, hAlpha_len, fullBdry, R]
          omega
        have hj_fb : R + r < fullBdry.length := by simp [fullBdry, R, hr_bc]
        have hj_al : R + r < (alphas u b).length := hAlpha_len.symm ▸ hj_fb
        have hOff_Rr : (((alphas u b).take (R + r)).map List.length).sum + mb.val = idx := by
          rw [List.take_add, List.map_append, List.sum_append]
          change R_off + ((((alphas u b).drop R).take r).map List.length).sum + mb.val = idx
          omega
        have hts_Rr : ((alphas u b).drop R)[r]'hr_drop = (alphas u b)[R + r]'hj_al := by
          simp [List.getElem_drop]
        let mb' : Fin ((alphas u b)[R + r]'hj_al).length := ⟨mb.val, hts_Rr ▸ mb.isLt⟩
        have h_idx_hat : (((alphas u b).take (R + r)).map List.length).sum + mb'.val < (Q_hat u b).length := by
          dsimp [mb']; rw [hOff_Rr]; exact hLen_Qdom ▸ h_idx
        have h_idx_hat0 : idx < (Q_hat u b).length := hLen_Qdom ▸ h_idx
        have h_mod_hat0 : (idx + 1) % Q_dom.length < (Q_hat u b).length := by
          rw [hLen_Qdom]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx_hat0)
        have hψ_pt := hψ_edge ⟨idx, h_idx⟩ h_idx_hat0 h_mod_hat0 β hβ
        have hΘ_pt := hΘ_edge ⟨R + r, hj_fb⟩ hj_al mb' h_idx_hat β hβ
        dsimp only at hψ_pt hΘ_pt
        have hfb_Rr : fullBdry[R + r]'hj_fb = (bdryChain u b)[r]'hr_bc := by
          dsimp [fullBdry]
          rw [List.getElem_append_right (by simp [R])]
          simp [R]
        set t_lo := ((alphas u b)[R + r]'hj_al)[mb'.val]'mb'.isLt
        set t_hi : ℝ := if hm : mb'.val + 1 < ((alphas u b)[R + r]'hj_al).length then
          ((alphas u b)[R + r]'hj_al)[mb'.val + 1]'hm else 1
        have hts_wf := hAlpha_wf ((alphas u b)[R + r]'hj_al) (List.getElem_mem _)
        have ht_lo_bd : 0 ≤ t_lo ∧ t_lo < 1 := hts_wf.2.2.2 t_lo (List.getElem_mem _)
        have ht_hi_bd : 0 ≤ t_hi ∧ t_hi ≤ 1 := by
          dsimp [t_hi]
          split_ifs with hm
          · have h := hts_wf.2.2.2 _ (List.getElem_mem (l := (alphas u b)[R + r]'hj_al) (n := mb'.val + 1) hm)
            exact ⟨h.1, le_of_lt h.2⟩
          · exact ⟨zero_le_one, le_rfl⟩
        have hα_mem : (1 - β) * t_lo + β * t_hi ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by nlinarith [hβ.1, hβ.2, ht_lo_bd.1, ht_hi_bd.1],
           by nlinarith [hβ.1, hβ.2, ht_lo_bd.2, ht_hi_bd.2]⟩
        dsimp [Φ_lid2D_ub]
        rw [hψ_pt]
        have hq_eq : (1 - β) • (Q_hat u b)[idx]'h_idx_hat0 +
              β • (Q_hat u b)[(idx + 1) % Q_dom.length]'h_mod_hat0 =
            (1 - β) • (Q_hat u b)[(((alphas u b).take (R + r)).map List.length).sum + mb'.val]'h_idx_hat +
              β • (Q_hat u b)[((((alphas u b).take (R + r)).map List.length).sum + mb'.val + 1) %
                (Q_hat u b).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx_hat)) := by
          congr 2
          · congr 1; exact hOff_Rr.symm
          · congr 1; rw [hLen_Qdom, hOff_Rr]
        rw [hq_eq, hΘ_pt, hfb_Rr]
        refine Set.mem_iUnion₂.mpr ⟨(bdryChain u b)[r]'hr_bc, List.getElem_mem _, ?_⟩
        rw [segment_eq_image]
        exact ⟨(1 - β) * t_lo + β * t_hi, hα_mem, rfl⟩

      
      have hBwd_bdry : ∀ z ∈ S_tar, ∃ q ∈ S_dom, Φ_lid2D_ub q = z := by
        intro z hz
        obtain ⟨e, he_mem, hz_seg⟩ := Set.mem_iUnion₂.mp hz
        obtain ⟨r, hr_bc, rfl⟩ := List.mem_iff_getElem.mp he_mem
        rw [segment_eq_image] at hz_seg
        rcases hz_seg with ⟨α, hα, rfl⟩
        have hj_fb : R + r < fullBdry.length := by simp [fullBdry, R, hr_bc]
        have hj_al : R + r < (alphas u b).length := hAlpha_len.symm ▸ hj_fb
        set ts_b := (alphas u b)[R + r]'hj_al
        have hts_wf := hAlpha_wf ts_b (List.getElem_mem _)
        obtain ⟨mb, β, hβ, hβ_eq⟩ :=
          hUnitSubdiv ts_b hts_wf.1 hts_wf.2.1 hts_wf.2.2.1 hts_wf.2.2.2 α hα
        set off_b := (((alphas u b).take (R + r)).map List.length).sum
        set idx := off_b + mb.val
        have h_ge_Roff : R_off ≤ idx := by
          dsimp [idx, off_b]
          rw [List.take_add, List.map_append, List.sum_append]
          change R_off ≤ R_off + ((((alphas u b).drop R).take r).map List.length).sum + mb.val
          omega
        have h_idx_hat : idx < (Q_hat u b).length := by
          rw [hQhat_len]
          have hSplitAl : (alphas u b).take (R + r) ++ ts_b :: (alphas u b).drop (R + r + 1) =
              alphas u b := by
            rw [← List.drop_eq_getElem_cons hj_al, List.take_append_drop]
          conv_rhs => rw [← hSplitAl]
          simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          dsimp [idx, off_b]
          have := mb.isLt
          omega
        have h_idx_dom : idx < Q_dom.length := hLen_Qdom.symm ▸ h_idx_hat
        have h_mod_hat : (idx + 1) % Q_dom.length < (Q_hat u b).length := by
          rw [hLen_Qdom]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx_hat)
        let q : ℝ × ℝ := (1 - β) • (Q_dom[idx]'h_idx_dom) +
          β • (Q_dom[(idx + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx_dom)))
        have hq_Sdom : q ∈ S_dom := by
          rcases eq_or_lt_of_le h_ge_Roff with h_eqR | h_gtR
          · left
            obtain ⟨_, h0, h1⟩ := hEdgeDom_R
            have hq0 : Q_dom[idx]'h_idx_dom = p_last := by
              rw [← h0]; congr 1; exact h_eqR.symm
            have hq1 : Q_dom[(idx + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx_dom)) =
                qPos u := by
              rw [← h1]; congr 1; rw [← h_eqR]
            dsimp [q]; rw [hq0, hq1, segment_eq_image]
            exact ⟨β, hβ, rfl⟩
          · right
            have hm_rem : idx - (R_off + 1) < N_rem := by
              have hSumM : R_off + 1 + N_rem = Q_dom.length := by
                rw [hLen_Qdom_sum, hDa_eq]
                simp [ts_last, R_off]
                omega
              omega
            obtain ⟨_, h0, h1⟩ := hEdgeDom_R1 ⟨idx - (R_off + 1), hm_rem⟩
            dsimp at h0 h1
            have hidx_eq : R_off + 1 + (idx - (R_off + 1)) = idx := by omega
            have hts_last_wf := hWf_da ts_last (by simp [hDa_eq, ts_last])
            set t0 := ts_last[idx - (R_off + 1)]'(by simp [ts_last, hm_rem])
            set t1 : ℝ := if hm : idx - (R_off + 1) + 1 < N_rem then
              ts_last[idx - (R_off + 1) + 1]'(by simp [ts_last, hm]) else 1
            have ht0_bd : t0 ∈ Set.Icc (0 : ℝ) 1 := by
              have h := hts_last_wf.2.2.2 t0 (List.getElem_mem _)
              exact ⟨h.1, le_of_lt h.2⟩
            have ht1_bd : t1 ∈ Set.Icc (0 : ℝ) 1 := by
              dsimp [t1]
              split_ifs with hm
              · have h := hts_last_wf.2.2.2 _
                  (List.getElem_mem (l := ts_last) (n := idx - (R_off + 1) + 1) (by simp [ts_last, hm]))
                exact ⟨h.1, le_of_lt h.2⟩
              · exact ⟨zero_le_one, le_rfl⟩
            have hq0_in : Q_dom[idx]'h_idx_dom ∈ segment ℝ (qPos u) p_first := by
              have hq0_eq : Q_dom[idx]'h_idx_dom = (1 - t0) • qPos u + t0 • p_first := by
                rw [← h0]; congr 1; exact hidx_eq.symm
              rw [hq0_eq, segment_eq_image]; exact ⟨t0, ht0_bd, rfl⟩
            have hq1_in : Q_dom[(idx + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx_dom)) ∈
                segment ℝ (qPos u) p_first := by
              have hq1_eq : Q_dom[(idx + 1) % Q_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx_dom)) =
                  (1 - t1) • qPos u + t1 • p_first := by
                rw [← h1]; congr 1; rw [hidx_eq]
              rw [hq1_eq, segment_eq_image]; exact ⟨t1, ht1_bd, rfl⟩
            exact convex_segment (qPos u) p_first hq0_in hq1_in (by linarith [hβ.2]) hβ.1 (by ring)
        refine ⟨q, hq_Sdom, ?_⟩
        have hψ_pt := hψ_edge ⟨idx, h_idx_dom⟩ h_idx_hat h_mod_hat β hβ
        have hΘ_pt := hΘ_edge ⟨R + r, hj_fb⟩ hj_al mb h_idx_hat β hβ
        dsimp only at hψ_pt hΘ_pt
        have hfb_Rr : fullBdry[R + r]'hj_fb = (bdryChain u b)[r]'hr_bc := by
          dsimp [fullBdry]
          rw [List.getElem_append_right (by simp [R])]; simp [R]
        dsimp [Φ_lid2D_ub, q]
        rw [hψ_pt]
        have hq1_eq : (Q_hat u b)[(idx + 1) % Q_dom.length]'h_mod_hat =
            (Q_hat u b)[(off_b + mb.val + 1) % (Q_hat u b).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx_hat)) := by
          congr 1; rw [hLen_Qdom]
        rw [hq1_eq, hΘ_pt, hfb_Rr, hβ_eq]

      
      rw [hRes_bdry (Φ_lid2D_ub p) (hBij_Φ.mapsTo hp)]
      have hStar_iff : (∃ e ∈ bdryChain u b,
          Φ_lid2D_ub p ∈ segment ℝ (simpBarycenter K₁.n e.1) (simpBarycenter K₁.n e.2)) ↔
          Φ_lid2D_ub p ∈ S_tar := by
        simp [S_tar]
      rw [hStar_iff]
      constructor
      · intro h_in_tar
        obtain ⟨q, hq_Sdom, hq_eq⟩ := hBwd_bdry (Φ_lid2D_ub p) h_in_tar
        have hqp : q = p := hInj_Φ (hSdom_sub hq_Sdom) hp hq_eq
        rwa [← hqp]
      · exact hFwd_bdry p

  
  let domTris2D : Fin K₁.n → Bool → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun u b => if hu : u ∈ DVerts then Classical.choose (hParam2D u hu b) else []
  let Φ_lid2D : Fin K₁.n → Bool → ℝ × ℝ → (Fin K₁.n → ℝ) :=
    fun u b => if hu : u ∈ DVerts then Classical.choose (Classical.choose_spec (hParam2D u hu b)) else 0
  let lidTris : Fin K₁.n → Bool → List (R3 × R3 × R3) :=
    fun u b => if u ∈ DVerts then (domTris2D u b).map (lidLiftTri b) else []
  let Ψ_lid : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ) :=
    fun u b y => if u ∈ DVerts then Φ_lid2D u b (y 0, y 1) else 0

  let π_xy : R3 →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun y => (y 0, y 1)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun r x => by ext <;> simp }
  have hCont_πxy : Continuous π_xy :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)

  refine ⟨lidTris, Ψ_lid, ?_⟩
  intro u hu b
  dsimp only
  set O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
  set z_b : ℝ := if b then 1 else -1
  have hDomTris_eq : domTris2D u b = Classical.choose (hParam2D u hu b) := by
    simp only [domTris2D, hu, ↓reduceDIte]
  have hΦ_eq : Φ_lid2D u b = Classical.choose (Classical.choose_spec (hParam2D u hu b)) := by
    simp only [Φ_lid2D, hu, ↓reduceDIte]
  have hLidTris_eq : lidTris u b = (domTris2D u b).map (lidLiftTri b) := by
    simp only [lidTris, hu, ↓reduceIte]
  have hΨ_eq : ∀ y : R3, Ψ_lid u b y = Φ_lid2D u b (y 0, y 1) := fun y => by
    simp only [Ψ_lid, hu, ↓reduceIte]
  have hP := Classical.choose_spec (Classical.choose_spec (hParam2D u hu b))
  rw [← hΦ_eq] at hP
  rw [← hDomTris_eq] at hP
  obtain ⟨hDT_ne, hDT_union, hDT_det, hDT_pw, hΦ_cont, hΦ_inj, hΦ_tri,
    hΦ_seam, hΦ_lt1, hΦ_eq1⟩ := hP
  obtain ⟨hBdryArc_u, hLiftHull_u, hConeDetGauge_u⟩ := hCone u hu

  
  have hLidCarr : dualLid3D qPos dTris u b = ⋃ F ∈ lidTris u b, surfTriHull F := by
    rw [hLidTris_eq]
    ext y
    simp only [dualLid3D, Set.mem_iUnion, List.mem_map]
    constructor
    · rintro ⟨hy01, hy2⟩
      rw [← hDT_union] at hy01
      obtain ⟨d, hd, hyd⟩ := Set.mem_iUnion₂.mp hy01
      refine ⟨lidLiftTri b d, ⟨d, hd, rfl⟩, ?_⟩
      rw [hLiftHull_u b d]
      exact ⟨hyd, hy2⟩
    · rintro ⟨_, ⟨d, hd, rfl⟩, hy_hull⟩
      rw [hLiftHull_u b d] at hy_hull
      rcases hy_hull with ⟨hyd, hy2⟩
      exact ⟨hDT_union ▸ Set.mem_iUnion₂.mpr ⟨d, hd, hyd⟩, hy2⟩

  have hLidInj : Set.InjOn (Ψ_lid u b) (dualLid3D qPos dTris u b) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    rw [hΨ_eq y₁, hΨ_eq y₂] at hEq
    have hxy := hΦ_inj hy₁.1 hy₂.1 hEq
    have h0 : y₁ 0 = y₂ 0 := congrArg Prod.fst hxy
    have h1 : y₁ 1 = y₂ 1 := congrArg Prod.snd hxy
    have h2 : y₁ 2 = y₂ 2 := hy₁.2.trans hy₂.2.symm
    ext k; fin_cases k <;> assumption

  have hLidRimSeam : ∀ p ∈ dualGammaInt2D qPos dTris u,
      Ψ_lid u b (BraidClosure.mkR3 p.1 p.2 z_b) = Ψ_wall u b (BraidClosure.mkR3 p.1 p.2 z_b) := by
    intro p hp
    rw [hΨ_eq]
    have h01 : ((BraidClosure.mkR3 p.1 p.2 z_b) 0, (BraidClosure.mkR3 p.1 p.2 z_b) 1) = p := by
      ext <;> simp [BraidClosure.mkR3]
    rw [h01]
    exact hΦ_seam p hp

  refine ⟨hLidCarr, ?_, ?_, ?_, hLidInj, ?_, hLidRimSeam, ?_, ?_, ?_⟩
  · 
    intro F hF
    rw [hLidTris_eq, List.mem_map] at hF
    rcases hF with ⟨d, hd, rfl⟩
    have hd_sub : triHull2D d ⊆ dualStar2D qPos dTris u := by
      rw [← hDT_union]; exact fun p hp => Set.mem_iUnion₂.mpr ⟨d, hd, hp⟩
    obtain ⟨hDetF, hIntF⟩ := hConeDetGauge_u b d (hDT_det d hd) hd_sub
    exact ⟨hDetF, fun x hx => (hIntF x hx).2.2.2⟩
  · 
    intro i j hij
    have hi_len : i.val < (domTris2D u b).length := by
      simpa [hLidTris_eq] using i.isLt
    have hj_len : j.val < (domTris2D u b).length := by
      simpa [hLidTris_eq] using j.isLt
    have hFi : (lidTris u b)[i.val]'i.isLt = lidLiftTri b ((domTris2D u b)[i.val]'hi_len) := by
      have hi_map : i.val < ((domTris2D u b).map (lidLiftTri b)).length := by simpa using hi_len
      have h1 : (lidTris u b)[i.val]'i.isLt = ((domTris2D u b).map (lidLiftTri b))[i.val]'hi_map := by
        congr 1
      rw [h1, List.getElem_map]
    have hFj : (lidTris u b)[j.val]'j.isLt = lidLiftTri b ((domTris2D u b)[j.val]'hj_len) := by
      have hj_map : j.val < ((domTris2D u b).map (lidLiftTri b)).length := by simpa using hj_len
      have h1 : (lidTris u b)[j.val]'j.isLt = ((domTris2D u b).map (lidLiftTri b))[j.val]'hj_map := by
        congr 1
      rw [h1, List.getElem_map]
    rw [hFi, hFj, Set.disjoint_left]
    intro x hx_i hx_j
    set d_i := (domTris2D u b)[i.val]'hi_len
    set d_j := (domTris2D u b)[j.val]'hj_len
    have hdi_mem : d_i ∈ domTris2D u b := List.getElem_mem _
    have hdj_mem : d_j ∈ domTris2D u b := List.getElem_mem _
    have hdi_sub : triHull2D d_i ⊆ dualStar2D qPos dTris u := by
      rw [← hDT_union]; exact fun p hp => Set.mem_iUnion₂.mpr ⟨d_i, hdi_mem, hp⟩
    have hdj_sub : triHull2D d_j ⊆ dualStar2D qPos dTris u := by
      rw [← hDT_union]; exact fun p hp => Set.mem_iUnion₂.mpr ⟨d_j, hdj_mem, hp⟩
    have hy_i : ((O_u + |x 2|⁻¹ • (x - O_u)) 0, (O_u + |x 2|⁻¹ • (x - O_u)) 1) ∈ triInt2D d_i :=
      ((hConeDetGauge_u b d_i (hDT_det d_i hdi_mem) hdi_sub).2 x hx_i).2.2.1
    have hy_j : ((O_u + |x 2|⁻¹ • (x - O_u)) 0, (O_u + |x 2|⁻¹ • (x - O_u)) 1) ∈ triInt2D d_j :=
      ((hConeDetGauge_u b d_j (hDT_det d_j hdj_mem) hdj_sub).2 x hx_j).2.2.1
    have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hDisj_ij : Disjoint (triInt2D d_i) (triInt2D d_j) := by
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hDT_pw i.val j.val hi_len hj_len hlt
      · exact (List.pairwise_iff_getElem.mp hDT_pw j.val i.val hj_len hi_len hgt).symm
    exact Set.disjoint_left.mp hDisj_ij hy_i hy_j
  · 
    have hMaps_π : Set.MapsTo π_xy (dualLid3D qPos dTris u b) (dualStar2D qPos dTris u) :=
      fun _ hy => hy.1
    refine (hΦ_cont.comp hCont_πxy.continuousOn hMaps_π).congr ?_
    intro y _; exact hΨ_eq y
  · 
    intro F hF
    rw [hLidTris_eq, List.mem_map] at hF
    rcases hF with ⟨d, hd, rfl⟩
    obtain ⟨⟨A_2d, hEq_2d⟩, ⟨w, s₂, t₁, hw_nD, hw_u, ht₁, hside₁, huw_s2, hs2_t1, hSub_d⟩⟩ :=
      hΦ_tri d hd
    refine ⟨⟨A_2d.comp π_xy.toAffineMap, fun y hy => ?_⟩,
      ⟨w, s₂, t₁, hw_nD, hw_u, ht₁, hside₁, huw_s2, hs2_t1, ?_⟩⟩
    · rw [hLiftHull_u b d] at hy
      rw [hΨ_eq y]
      exact hEq_2d hy.1
    · rintro z ⟨y, hy, rfl⟩
      rw [hLiftHull_u b d] at hy
      rw [hΨ_eq y]
      exact hSub_d ⟨(y 0, y 1), hy.1, rfl⟩
  · 
    intro y hy_lid y_w hy_wall hEq_lw
    have hy_un : y ∈ ⋃ F ∈ lidTris u b, surfTriHull F := hLidCarr ▸ hy_lid
    obtain ⟨F, hF_mem, hy_F⟩ := Set.mem_iUnion₂.mp hy_un
    rw [hLidTris_eq, List.mem_map] at hF_mem
    rcases hF_mem with ⟨d, hd, rfl⟩
    obtain ⟨_, ⟨w, s₂, t₁, hw_nD, hw_u, ht₁, hside₁, huw_s2, hs2_t1, hSub_d⟩⟩ := hΦ_tri d hd
    rw [hLiftHull_u b d] at hy_F
    have hz_hull : Ψ_lid u b y ∈ convexHull ℝ ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
        simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) := by
      rw [hΨ_eq y]; exact hSub_d ⟨(y 0, y 1), hy_F.1, rfl⟩
    obtain ⟨p₀, hp₀_gam, hp₀_eval⟩ :=
      (hSeam u hu b w s₂ t₁ (Ψ_lid u b y) hw_nD hw_u ht₁ hside₁ huw_s2 hs2_t1 hz_hull).1
        ⟨y_w, hy_wall, hEq_lw⟩
    let y₀ : R3 := BraidClosure.mkR3 p₀.1 p₀.2 z_b
    have hy₀_wall : y₀ ∈ dualWall3D qPos dTris u b := by
      refine ⟨by simpa [y₀, BraidClosure.mkR3] using hp₀_gam, ?_⟩
      dsimp [y₀, z_b]; cases b <;> simp [BraidClosure.mkR3]
    have hy₀_lid : y₀ ∈ dualLid3D qPos dTris u b := by
      refine ⟨hStar_gam_sub u (by simpa [y₀, BraidClosure.mkR3] using hp₀_gam), ?_⟩
      simp [y₀, z_b, BraidClosure.mkR3]
    have hyw_eq_y0 : y_w = y₀ :=
      (hWall u hu b).2.2.2.2.1 hy_wall hy₀_wall (hEq_lw.symm.trans hp₀_eval.symm)
    have hy_eq_y0 : y = y₀ :=
      hLidInj hy_lid hy₀_lid ((hp₀_eval.symm.trans (hLidRimSeam p₀ hp₀_gam).symm))
    refine ⟨?_, hyw_eq_y0.trans hy_eq_y0.symm⟩
    rw [hy_eq_y0]; simpa [y₀, BraidClosure.mkR3] using hp₀_gam
  · 
    intro v hv_D hvu y hy_lid hz_v
    have hy_un : y ∈ ⋃ F ∈ lidTris u b, surfTriHull F := hLidCarr ▸ hy_lid
    obtain ⟨F, hF_mem, hy_F⟩ := Set.mem_iUnion₂.mp hy_un
    rw [hLidTris_eq, List.mem_map] at hF_mem
    rcases hF_mem with ⟨d, hd, rfl⟩
    obtain ⟨_, ⟨w, s₂, t₁, hw_nD, hw_u, ht₁, hside₁, huw_s2, hs2_t1, hSub_d⟩⟩ := hΦ_tri d hd
    rw [hLiftHull_u b d] at hy_F
    have hz_hull : Ψ_lid u b y ∈ convexHull ℝ ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
        simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) := by
      rw [hΨ_eq y]; exact hSub_d ⟨(y 0, y 1), hy_F.1, rfl⟩
    obtain ⟨p₀, hp₀_gam, hp₀_eval⟩ :=
      (hSeam u hu b w s₂ t₁ (Ψ_lid u b y) hw_nD hw_u ht₁ hside₁ huw_s2 hs2_t1 hz_hull).2
        v hv_D hvu hz_v
    let y₀ : R3 := BraidClosure.mkR3 p₀.1 p₀.2 z_b
    have hy₀_wall : y₀ ∈ dualWall3D qPos dTris u b := by
      refine ⟨by simpa [y₀, BraidClosure.mkR3] using hp₀_gam, ?_⟩
      dsimp [y₀, z_b]; cases b <;> simp [BraidClosure.mkR3]
    have hy₀_lid : y₀ ∈ dualLid3D qPos dTris u b := by
      refine ⟨hStar_gam_sub u (by simpa [y₀, BraidClosure.mkR3] using hp₀_gam), ?_⟩
      simp [y₀, z_b, BraidClosure.mkR3]
    have hy_eq_y0 : y = y₀ :=
      hLidInj hy_lid hy₀_lid (hp₀_eval.symm.trans (hLidRimSeam p₀ hp₀_gam).symm)
    have hy_wall : y ∈ dualWall3D qPos dTris u b := hy_eq_y0.symm ▸ hy₀_wall
    have hΨw_in_v : Ψ_wall u b y ∈ zhDualStarCarrier3D K₁ v := by
      rw [hy_eq_y0]; dsimp [y₀]; rwa [hp₀_eval]
    exact ((hWall u hu b).2.2.2.2.2.2.2.2.1 v hv_D hvu).1 y hy_wall hΨw_in_v
  · 
    intro y hy_lid
    rw [hΨ_eq y]
    have hqu_sq : qPos u ∈ closedSquare2 1 := hStar_qu_sq u hu
    have hMaxLe1 : max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 := max_le hqu_sq.1 hqu_sq.2
    rcases lt_or_eq_of_le hMaxLe1 with hLt1 | hEq1
    · constructor
      · intro hB; exact False.elim (hΦ_lt1 hLt1 (y 0, y 1) hy_lid.1 hB)
      · intro hMaxY
        have hLtY : max (|(y 0, y 1).1|) (|(y 0, y 1).2|) < 1 :=
          hStar_lt1_perim u hu hLt1 (y 0, y 1) hy_lid.1
        dsimp only at hLtY
        linarith
    · have hRs_ne : rimSegs u b ≠ [] := (hWall u hu b).2.2.2.2.2.2.2.2.2.2.1
      have hne : 0 < (rimSegs u b).length := List.length_pos_of_ne_nil hRs_ne
      have hzs : 2 ≤ (dStarVerts u).length := ((hSide.2.1 u hu).2.2.2.2 hEq1).1
      have hMidEq := (hWall u hu b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hEq1 hne hzs
      rw [hΦ_eq1 hEq1 hne (y 0, y 1) hy_lid.1, hMidEq.1, hMidEq.2.1,
          ← hBdryArc_u hEq1 hzs (y 0, y 1) hy_lid.1]


theorem zh_residual_link_cap_lid_homeo : PlanarSubdivPolyHomeoProp →
    PuncturedCubeChartSpec →
    ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (dStarVerts : Fin K₁.n → List (Fin K₁.n))
      (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ)
      (wallTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
      (Ψ_wall : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ))
      (rimSegs : Fin K₁.n → Bool →
        List ((ℝ × ℝ) × (ℝ × ℝ) × Finset (Fin K₁.n) × Finset (Fin K₁.n))),
      IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ZHCoherentTwoSidedLinkData K₁ DVerts qPos dTris sideOfTet dStarVerts puncData →
      ZHValidWallFanFamily K₁ DVerts qPos dTris g₁ sideOfTet dStarVerts
        wallTris Ψ_wall rimSegs →
      ∃ (lidTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
        (Ψ_lid : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ)),
        ZHValidLidCapFamily K₁ DVerts qPos dTris sideOfTet Ψ_wall lidTris Ψ_lid :=
by
  intro hPolyHomeo hChart N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts
    puncData wallTris Ψ_wall rimSegs hConf hSide hWall
  have hOverlay : ZHPlanarOverlayEngineProp :=
    zh_planar_eulerian_winding_and_parabola_overlay hPolyHomeo
  obtain ⟨resFlags, bdryChain, hRes⟩ :=
    zh_residual_cap_flags_and_bdry_cycle N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁
      sideOfTet dStarVerts puncData wallTris Ψ_wall rimSegs hConf hSide hWall
  obtain ⟨alphas, Q_hat, P_list, Θ_inv, hSlice⟩ :=
    zh_cone_plane_slicing_and_2d_chart_projection hChart N_base K₁ DVerts qPos
      sideOfTet puncData rimSegs resFlags bdryChain hRes
  exact zh_dual_star_subdiv_and_lid_cone_assembly hOverlay N_base O_B K K₁ ι₁ g DVerts
    qPos dTris g₁ sideOfTet dStarVerts puncData wallTris Ψ_wall rimSegs
    resFlags bdryChain alphas Q_hat P_list Θ_inv hConf hSide hWall hRes hSlice


theorem zh_conformed_disk_link_collar_and_residual_caps : PlanarSubdivPolyHomeoProp →
    ∀ (N_base : ℕ) (O_B : Set (Fin N_base → ℝ)) (K K₁ : ZHLoopMan3 N_base)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ)),
      IsZHConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ∃ (cupTris : Fin K₁.n → Bool → List (R3 × R3 × R3))
        (Ψ_cup : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ)),
        ValidZHDualCupFamily K₁ DVerts qPos dTris g₁ cupTris Ψ_cup :=
by
  classical
  intro hPolyHomeo N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  have hChart : PuncturedCubeChartSpec := punctured_cube_bdry_18tri_frustum_chart
  obtain ⟨sideOfTet, dStarVerts, puncData, hSide⟩ :=
    zh_conformed_disk_two_sided_link_hemispheres hPolyHomeo.1 hChart
      N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  obtain ⟨wallTris, Ψ_wall, rimSegs, hWall⟩ :=
    zh_unordered_edge_wall_fan_strips hPolyHomeo.1
      N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData hConf hSide
  obtain ⟨lidTris, Ψ_lid, hLid⟩ :=
    zh_residual_link_cap_lid_homeo hPolyHomeo hChart
      N_base O_B K K₁ ι₁ g DVerts qPos dTris g₁
      sideOfTet dStarVerts puncData wallTris Ψ_wall rimSegs hConf hSide hWall
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hSqTri, _, _, hDiskTris, _⟩ := hConf

  
  have hClosed_tri : ∀ F : R3 × R3 × R3, IsClosed (surfTriHull F) := by
    intro F
    let K_simp : Set (ℝ × (ℝ × ℝ)) :=
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ∩
        {p | p.1 + p.2.1 + p.2.2 = 1}
    have hComp_K : IsCompact K_simp :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
        (isClosed_eq
          (((continuous_fst.add (continuous_fst.comp continuous_snd)).add
            (continuous_snd.comp continuous_snd)))
          continuous_const)
    let φ_F : ℝ × (ℝ × ℝ) → R3 := fun p => p.1 • F.1 + p.2.1 • F.2.1 + p.2.2 • F.2.2
    have hCont_φ : Continuous φ_F :=
      ((continuous_fst.smul continuous_const).add
        ((continuous_fst.comp continuous_snd).smul continuous_const)).add
        ((continuous_snd.comp continuous_snd).smul continuous_const)
    have hEq_hull : surfTriHull F = φ_F '' K_simp := by
      apply Set.Subset.antisymm
      · unfold surfTriHull surfTriVerts
        have hSub : ({F.1, F.2.1, F.2.2} : Set R3) ⊆ φ_F '' K_simp := by
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨(1, (0, 0)), ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, by norm_num⟩, by simp [φ_F]⟩
          · exact ⟨(0, (1, 0)), ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, by norm_num⟩, by simp [φ_F]⟩
          · exact ⟨(0, (0, 1)), ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩, by norm_num⟩, by simp [φ_F]⟩
        have hConv : Convex ℝ (φ_F '' K_simp) := by
          rintro _ ⟨⟨a₀, a₁, a₂⟩, ⟨⟨⟨ha₀, ha₀_1⟩, ⟨ha₁, ha₁_1⟩, ⟨ha₂, ha₂_1⟩⟩, hsuma⟩, rfl⟩
            _ ⟨⟨b₀, b₁, b₂⟩, ⟨⟨⟨hb₀, hb₀_1⟩, ⟨hb₁, hb₁_1⟩, ⟨hb₂, hb₂_1⟩⟩, hsumb⟩, rfl⟩ s t hs ht hst
          change a₀ + a₁ + a₂ = 1 at hsuma
          change b₀ + b₁ + b₂ = 1 at hsumb
          refine ⟨(s * a₀ + t * b₀, (s * a₁ + t * b₁, s * a₂ + t * b₂)),
            ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩,
              by change (s * a₀ + t * b₀) + (s * a₁ + t * b₁) + (s * a₂ + t * b₂) = 1; nlinarith⟩, ?_⟩
          dsimp [φ_F]
          ext k
          simp
          ring
        exact convexHull_min hSub hConv
      · rintro _ ⟨⟨a₀, a₁, a₂⟩, ⟨⟨⟨ha₀, _⟩, ⟨ha₁, _⟩, ⟨ha₂, _⟩⟩, hsum⟩, rfl⟩
        change a₀ + a₁ + a₂ = 1 at hsum
        dsimp [φ_F]
        have hV1 : F.1 ∈ surfTriHull F := subset_convexHull ℝ _ (by simp [surfTriVerts])
        have hV2 : F.2.1 ∈ surfTriHull F := subset_convexHull ℝ _ (by simp [surfTriVerts])
        have hV3 : F.2.2 ∈ surfTriHull F := subset_convexHull ℝ _ (by simp [surfTriVerts])
        have hConvH : Convex ℝ (surfTriHull F) := convex_convexHull ℝ _
        rcases eq_or_lt_of_le (add_nonneg ha₁ ha₂) with hbc0 | hbc_pos
        · have ha1_0 : a₁ = 0 := by linarith
          have ha2_0 : a₂ = 0 := by linarith
          have ha0_1 : a₀ = 1 := by linarith
          rw [ha0_1, ha1_0, ha2_0]
          simpa using hV1
        · have hne : a₁ + a₂ ≠ 0 := ne_of_gt hbc_pos
          let q : R3 := (a₁ / (a₁ + a₂)) • F.2.1 + (a₂ / (a₁ + a₂)) • F.2.2
          have hq : q ∈ surfTriHull F :=
            hConvH hV2 hV3 (div_nonneg ha₁ (le_of_lt hbc_pos))
              (div_nonneg ha₂ (le_of_lt hbc_pos)) (by field_simp [hne])
          have hcomb : a₀ • F.1 + (a₁ + a₂) • q ∈ surfTriHull F :=
            hConvH hV1 hq ha₀ (le_of_lt hbc_pos) (by linarith)
          have hq_exp : a₀ • F.1 + (a₁ + a₂) • q = a₀ • F.1 + a₁ • F.2.1 + a₂ • F.2.2 := by
            dsimp [q]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne,
              mul_div_cancel₀ _ hne, add_assoc]
          rwa [hq_exp] at hcomb
    rw [hEq_hull]
    exact (hComp_K.image hCont_φ).isClosed
  have hClosed_list : ∀ L : List (R3 × R3 × R3), IsClosed (⋃ F ∈ L, surfTriHull F) := by
    intro L
    induction L with
    | nil => simp
    | cons F Fs ih =>
      have hEq : (⋃ G ∈ F :: Fs, surfTriHull G) = surfTriHull F ∪ (⋃ G ∈ Fs, surfTriHull G) := by
        ext x; simp
      rw [hEq]
      exact (hClosed_tri F).union ih

  
  have hTriHull3 : ∀ (A B C p : ℝ × ℝ),
      p ∈ triHull2D (A, B, C) →
      ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
        p = μ₀ • A + μ₁ • B + μ₂ • C := by
    intro A B C p hp
    let S : Set (ℝ × ℝ) := {q | ∃ μ₀ μ₁ μ₂ : ℝ,
      0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
      q = μ₀ • A + μ₁ • B + μ₂ • C}
    have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
    have hConv : Convex ℝ S := by
      rintro q₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, rfl⟩
        q₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, rfl⟩ s t hs ht hst
      refine ⟨s * a₀ + t * b₀, s * a₁ + t * b₁, s * a₂ + t * b₂,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
      ext <;> simp <;> ring
    exact convexHull_min hSub hConv hp

  have hStarMax : ∀ u ∈ DVerts, ∀ p ∈ dualStar2D qPos dTris u,
      ∀ v : Fin K₁.n, v ≠ u →
        g₁ p v ≤ g₁ p u ∧ (g₁ p u ≤ g₁ p v → p ∈ dualGammaInt2D qPos dTris u) := by
    rintro u _ p ⟨τ, hτ, hu_τ, w, hw_diff, hp_tri⟩ v hvu
    set a := τ.1
    set b₀ := τ.2.1
    set c := τ.2.2
    have hdet : 0 < det2D (qPos b₀ - qPos a) (qPos c - qPos a) :=
      hSqTri.1 (qPos a, qPos b₀, qPos c) (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
    have hab : a ≠ b₀ := by
      intro h; rw [h] at hdet; simp [det2D] at hdet
    have hac : a ≠ c := by
      intro h; rw [h] at hdet; simp [det2D] at hdet
    have hbc : b₀ ≠ c := by
      intro h; rw [h] at hdet; unfold det2D at hdet; linarith
    have hw_τ : w ∈ dTriFinset τ := (Finset.mem_sdiff.mp hw_diff).1
    have hw_ne_u : w ≠ u := by
      have hnot := (Finset.mem_sdiff.mp hw_diff).2
      exact Finset.notMem_singleton.mp hnot
    have hu_cases : u = a ∨ u = b₀ ∨ u = c := by
      simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hu_τ
    have hw_cases : w = a ∨ w = b₀ ∨ w = c := by
      simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hw_τ
    obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμ_sum, hp_eq⟩ := hTriHull3 _ _ _ p hp_tri
    let du : Fin K₁.n → ℝ := fun x => if x = u then 1 else 0
    let dw : Fin K₁.n → ℝ := fun x => if x = w then 1 else 0
    have hdu_nn : ∀ x, 0 ≤ du x := fun x => by dsimp [du]; split_ifs <;> norm_num
    have hdw_nn : ∀ x, 0 ≤ dw x := fun x => by dsimp [dw]; split_ifs <;> norm_num
    have hdu_sum : du a + du b₀ + du c = 1 := by
      rcases hu_cases with rfl | rfl | rfl <;>
        simp [du, hab, hac, hab.symm, hbc, hac.symm, hbc.symm]
    have hdw_sum : dw a + dw b₀ + dw c = 1 := by
      rcases hw_cases with rfl | rfl | rfl <;>
        simp [dw, hab, hac, hab.symm, hbc, hac.symm, hbc.symm]
    have hdu_q : du a • qPos a + du b₀ • qPos b₀ + du c • qPos c = qPos u := by
      rcases hu_cases with rfl | rfl | rfl <;>
        simp [du, hab, hac, hab.symm, hbc, hac.symm, hbc.symm]
    have hdw_q : dw a • qPos a + dw b₀ • qPos b₀ + dw c • qPos c = qPos w := by
      rcases hw_cases with rfl | rfl | rfl <;>
        simp [dw, hab, hac, hab.symm, hbc, hac.symm, hbc.symm]
    let α := μ₀ * du a + (μ₁ / 2) * (du a + dw a) + μ₂ / 3
    let β := μ₀ * du b₀ + (μ₁ / 2) * (du b₀ + dw b₀) + μ₂ / 3
    let γ := μ₀ * du c + (μ₁ / 2) * (du c + dw c) + μ₂ / 3
    have hα : 0 ≤ α := by dsimp [α]; nlinarith [hdu_nn a, hdw_nn a]
    have hβ : 0 ≤ β := by dsimp [β]; nlinarith [hdu_nn b₀, hdw_nn b₀]
    have hγ : 0 ≤ γ := by dsimp [γ]; nlinarith [hdu_nn c, hdw_nn c]
    have hαβγ : α + β + γ = 1 := by
      have hlin : α + β + γ =
          μ₀ * (du a + du b₀ + du c) +
          (μ₁ / 2) * ((du a + du b₀ + du c) + (dw a + dw b₀ + dw c)) + μ₂ := by
        dsimp [α, β, γ]; ring
      rw [hlin, hdu_sum, hdw_sum]
      linarith
    have hp_comb : α • qPos a + β • qPos b₀ + γ • qPos c = p := by
      have h1 : (α • qPos a + β • qPos b₀ + γ • qPos c).1 =
          μ₀ * (du a • qPos a + du b₀ • qPos b₀ + du c • qPos c).1 +
          (μ₁ / 2) * (du a • qPos a + du b₀ • qPos b₀ + du c • qPos c).1 +
          (μ₁ / 2) * (dw a • qPos a + dw b₀ • qPos b₀ + dw c • qPos c).1 +
          μ₂ * (dTriCentroid2D qPos τ).1 := by
        dsimp [α, β, γ, dTriCentroid2D]; simp; ring
      have h2 : (α • qPos a + β • qPos b₀ + γ • qPos c).2 =
          μ₀ * (du a • qPos a + du b₀ • qPos b₀ + du c • qPos c).2 +
          (μ₁ / 2) * (du a • qPos a + du b₀ • qPos b₀ + du c • qPos c).2 +
          (μ₁ / 2) * (dw a • qPos a + dw b₀ • qPos b₀ + dw c • qPos c).2 +
          μ₂ * (dTriCentroid2D qPos τ).2 := by
        dsimp [α, β, γ, dTriCentroid2D]; simp; ring
      rw [hdu_q, hdw_q] at h1 h2
      ext
      · rw [h1, hp_eq]; simp; ring
      · rw [h2, hp_eq]; simp; ring
    have hg_eq : g₁ p = α • simpBarycenter K₁.n {a} + β • simpBarycenter K₁.n {b₀} +
        γ • simpBarycenter K₁.n {c} := by
      rw [← hp_comb]
      exact (hDiskTris τ hτ).2.2 α β γ hα hβ hγ hαβγ
    let dτ : Fin K₁.n → ℝ := fun i =>
      (if i = a then 1 else 0) + (if i = b₀ then 1 else 0) + (if i = c then 1 else 0)
    have hdu_dot : ∀ i : Fin K₁.n,
        du a * (if i = a then 1 else 0) + du b₀ * (if i = b₀ then 1 else 0) +
          du c * (if i = c then 1 else 0) = du i := by
      intro i
      rcases hu_cases with rfl | rfl | rfl <;>
        simp [du, hab, hac, hab.symm, hbc, hac.symm, hbc.symm]
    have hdw_dot : ∀ i : Fin K₁.n,
        dw a * (if i = a then 1 else 0) + dw b₀ * (if i = b₀ then 1 else 0) +
          dw c * (if i = c then 1 else 0) = dw i := by
      intro i
      rcases hw_cases with rfl | rfl | rfl <;>
        simp [dw, hab, hac, hab.symm, hbc, hac.symm, hbc.symm]
    have hg_eval : ∀ i : Fin K₁.n,
        g₁ p i = μ₀ * du i + (μ₁ / 2) * (du i + dw i) + (μ₂ / 3) * dτ i := by
      intro i
      rw [hg_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
        Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one]
      have hlin : α * (if i = a then 1 else 0) + β * (if i = b₀ then 1 else 0) +
          γ * (if i = c then 1 else 0) =
          μ₀ * (du a * (if i = a then 1 else 0) + du b₀ * (if i = b₀ then 1 else 0) +
            du c * (if i = c then 1 else 0)) +
          (μ₁ / 2) * ((du a * (if i = a then 1 else 0) + du b₀ * (if i = b₀ then 1 else 0) +
            du c * (if i = c then 1 else 0)) +
            (dw a * (if i = a then 1 else 0) + dw b₀ * (if i = b₀ then 1 else 0) +
              dw c * (if i = c then 1 else 0))) +
          (μ₂ / 3) * dτ i := by
        dsimp [α, β, γ, dτ]; ring
      rw [hlin, hdu_dot i, hdw_dot i]
    have hdτ_u : dτ u = 1 := by
      rcases hu_cases with rfl | rfl | rfl <;>
        simp [dτ, hab, hac, hab.symm, hbc, hac.symm, hbc.symm]
    have hdτ_le1 : dτ v ≤ 1 := by
      dsimp [dτ]
      by_cases hva : v = a
      · subst hva; simp [hab, hac]
      · by_cases hvb : v = b₀
        · subst hvb; simp [hva, hbc]
        · by_cases hvc : v = c
          · subst hvc; simp [hva, hvb]
          · simp [hva, hvb, hvc]
    have hdw_le1 : dw v ≤ 1 := by
      dsimp [dw]; split_ifs <;> norm_num
    have hdu_u : du u = 1 := by simp [du]
    have hdw_u : dw u = 0 := by simp [dw, hw_ne_u.symm]
    have hdu_v : du v = 0 := by simp [du, hvu]
    have hgu : g₁ p u = μ₀ + μ₁ / 2 + μ₂ / 3 := by
      rw [hg_eval u, hdu_u, hdw_u, hdτ_u]; ring
    have hgv_le : g₁ p v ≤ μ₁ / 2 + μ₂ / 3 := by
      rw [hg_eval v, hdu_v]
      nlinarith
    refine ⟨by linarith, fun huv => ?_⟩
    have hμ₀_zero : μ₀ = 0 := by linarith
    refine ⟨τ, hτ, hu_τ, w, hw_diff, ?_⟩
    exact ⟨μ₁, μ₂, hμ₁, hμ₂, by linarith, by rw [hp_eq, hμ₀_zero, zero_smul, zero_add]⟩

  have hStarInter : ∀ u ∈ DVerts, ∀ v ∈ DVerts, v ≠ u →
      dualStar2D qPos dTris u ∩ dualStar2D qPos dTris v ⊆
        dualGammaInt2D qPos dTris u ∩ dualGammaInt2D qPos dTris v := by
    intro u hu v hv hvu p ⟨hpu, hpv⟩
    have h1 := hStarMax u hu p hpu v hvu
    have h2 := hStarMax v hv p hpv u hvu.symm
    exact ⟨h1.2 h2.1, h2.2 h1.1⟩

  have hGamSubStar : ∀ u : Fin K₁.n, dualGammaInt2D qPos dTris u ⊆ dualStar2D qPos dTris u := by
    rintro u p ⟨τ, hτ, hu_τ, v, hv_diff, hp_seg⟩
    refine ⟨τ, hτ, hu_τ, v, hv_diff, ?_⟩
    have hB : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v ∈
        triHull2D (qPos u, (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v, dTriCentroid2D qPos τ) :=
      subset_convexHull ℝ _ (by simp)
    have hC : dTriCentroid2D qPos τ ∈
        triHull2D (qPos u, (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v, dTriCentroid2D qPos τ) :=
      subset_convexHull ℝ _ (by simp)
    exact (convex_convexHull ℝ _).segment_subset hB hC hp_seg

  
  let cupTris : Fin K₁.n → Bool → List (R3 × R3 × R3) :=
    fun u b => if u ∈ DVerts then wallTris u b ++ lidTris u b else []
  let Ψ_cup : Fin K₁.n → Bool → R3 → (Fin K₁.n → ℝ) :=
    fun u b y =>
      if u ∈ DVerts then
        if y ∈ dualLid3D qPos dTris u b then Ψ_lid u b y else Ψ_wall u b y
      else 0

  have hCupUnion : ∀ u : Fin K₁.n, ∀ b : Bool,
      dualCup3D qPos dTris u b = dualLid3D qPos dTris u b ∪ dualWall3D qPos dTris u b := by
    intro u b; rfl

  have hCupEq_lid : ∀ u ∈ DVerts, ∀ b : Bool,
      Set.EqOn (Ψ_cup u b) (Ψ_lid u b) (dualLid3D qPos dTris u b) := by
    intro u hu b y hy
    dsimp [Ψ_cup]
    rw [if_pos hu, if_pos hy]

  have hCupEq_wall : ∀ u ∈ DVerts, ∀ b : Bool,
      Set.EqOn (Ψ_cup u b) (Ψ_wall u b) (dualWall3D qPos dTris u b) := by
    intro u hu b y hy
    dsimp [Ψ_cup]
    rw [if_pos hu]
    by_cases hyl : y ∈ dualLid3D qPos dTris u b
    · rw [if_pos hyl]
      have hy_eq : BraidClosure.mkR3 (y 0) (y 1) (if b then (1 : ℝ) else -1) = y := by
        ext k
        fin_cases k
        · simp [BraidClosure.mkR3]
        · simp [BraidClosure.mkR3]
        · simp [BraidClosure.mkR3, hyl.2]
      have hseam := (hLid u hu b).2.2.2.2.2.2.1 (y 0, y 1) hy.1
      simpa only [hy_eq] using hseam
    · rw [if_neg hyl]

  
  have hSuppSide : ∀ u ∈ DVerts, ∀ b : Bool, ∀ y ∈ dualCup3D qPos dTris u b,
      ∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ u ∈ tetFinset t₁ ∧
        (∀ i : Fin K₁.n, i ∉ tetFinset t₁ → Ψ_cup u b y i = 0) ∧
        (y 2 ≠ 0 → ∃ w ∉ DVerts, 0 < Ψ_cup u b y w) := by
    intro u hu b y hy
    rcases hy with hyl | hyw
    · have hy_lid : y ∈ dualLid3D qPos dTris u b := hyl
      have hEq := hCupEq_lid u hu b hy_lid
      have hy_un : y ∈ ⋃ F ∈ lidTris u b, surfTriHull F := by
        rw [← (hLid u hu b).1]; exact hy_lid
      obtain ⟨F, hF, hyF⟩ := Set.mem_iUnion₂.mp hy_un
      obtain ⟨_, w, s₂, t₁, hw_notD, _, ht₁, hside, huw_s2, hs2_t1, hSub_conv⟩ :=
        (hLid u hu b).2.2.2.2.2.1 F hF
      have hy_conv : Ψ_lid u b y ∈ convexHull ℝ
          ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) :=
        hSub_conv ⟨y, hyF, rfl⟩
      have huw_sub_t1 : ({u, w} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ :=
        huw_s2.1.trans hs2_t1.1
      have hu_t1 : u ∈ tetFinset t₁ := huw_sub_t1 (by simp)
      have hZero : ∀ i : Fin K₁.n, i ∉ tetFinset t₁ → Ψ_lid u b y i = 0 := by
        let C₀ : Set (Fin K₁.n → ℝ) := {z | ∀ i : Fin K₁.n, i ∉ tetFinset t₁ → z i = 0}
        have hSub₀ : ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ⊆ C₀ := by
          intro z hz i hi
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · have hni : i ∉ ({u, w} : Finset (Fin K₁.n)) := fun h => hi (huw_sub_t1 h)
            simp [simpBarycenter, hni]
          · have hni : i ∉ s₂ := fun h => hi (hs2_t1.1 h)
            simp [simpBarycenter, hni]
          · simp [simpBarycenter, hi]
        have hConv₀ : Convex ℝ C₀ := by
          intro z₁ hz₁ z₂ hz₂ s t _ _ _ i hi
          simp [hz₁ i hi, hz₂ i hi]
        exact convexHull_min hSub₀ hConv₀ hy_conv
      have hPosW : 0 < Ψ_lid u b y w := by
        let C_w : Set (Fin K₁.n → ℝ) := {z | 0 < z w}
        have hBaryPos : ∀ s : Finset (Fin K₁.n), w ∈ s → 0 < simpBarycenter K₁.n s w := by
          intro s hws
          have hc : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w, hws⟩)
          simp [simpBarycenter, hws, hc]
        have hSub_w : ({simpBarycenter K₁.n {u, w}, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ⊆ C_w := by
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact hBaryPos _ (by simp)
          · exact hBaryPos _ (huw_s2.1 (by simp))
          · exact hBaryPos _ (huw_sub_t1 (by simp))
        have hConv_w : Convex ℝ C_w := by
          intro z₁ hz₁ z₂ hz₂ s t hs ht hst
          change 0 < z₁ w at hz₁
          change 0 < z₂ w at hz₂
          change 0 < s * z₁ w + t * z₂ w
          rcases eq_or_lt_of_le hs with rfl | hs_pos
          · have ht1 : t = 1 := by linarith
            rw [ht1]; linarith
          · have h1 : 0 < s * z₁ w := mul_pos hs_pos hz₁
            have h2 : 0 ≤ t * z₂ w := mul_nonneg ht (le_of_lt hz₂)
            linarith
        exact convexHull_min hSub_w hConv_w hy_conv
      refine ⟨t₁, ht₁, hside, hu_t1, ?_, ?_⟩
      · intro i hi; rw [hEq]; exact hZero i hi
      · intro _; exact ⟨w, hw_notD, by rwa [hEq]⟩
    · have hy_wall : y ∈ dualWall3D qPos dTris u b := hyw
      have hEq := hCupEq_wall u hu b hy_wall
      have hy_un : y ∈ ⋃ F ∈ wallTris u b, surfTriHull F := by
        rw [← (hWall u hu b).1]; exact hy_wall
      obtain ⟨F, hF, hyF⟩ := Set.mem_iUnion₂.mp hy_un
      obtain ⟨_, v, s₂, t₁, _, _, ht₁, hside, huv_s2, hs2_t1, hSub_conv⟩ :=
        (hWall u hu b).2.2.2.2.2.1 F hF
      have hy_conv : Ψ_wall u b y ∈ convexHull ℝ
          ({simpBarycenter K₁.n {u, v}, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) :=
        hSub_conv ⟨y, hyF, rfl⟩
      have huv_sub_t1 : ({u, v} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ :=
        huv_s2.1.trans hs2_t1.1
      have hu_t1 : u ∈ tetFinset t₁ := huv_sub_t1 (by simp)
      have hZero : ∀ i : Fin K₁.n, i ∉ tetFinset t₁ → Ψ_wall u b y i = 0 := by
        let C₀ : Set (Fin K₁.n → ℝ) := {z | ∀ i : Fin K₁.n, i ∉ tetFinset t₁ → z i = 0}
        have hSub₀ : ({simpBarycenter K₁.n {u, v}, simpBarycenter K₁.n s₂,
            simpBarycenter K₁.n (tetFinset t₁)} : Set (Fin K₁.n → ℝ)) ⊆ C₀ := by
          intro z hz i hi
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · have hni : i ∉ ({u, v} : Finset (Fin K₁.n)) := fun h => hi (huv_sub_t1 h)
            simp [simpBarycenter, hni]
          · have hni : i ∉ s₂ := fun h => hi (hs2_t1.1 h)
            simp [simpBarycenter, hni]
          · simp [simpBarycenter, hi]
        have hConv₀ : Convex ℝ C₀ := by
          intro z₁ hz₁ z₂ hz₂ s t _ _ _ i hi
          simp [hz₁ i hi, hz₂ i hi]
        exact convexHull_min hSub₀ hConv₀ hy_conv
      refine ⟨t₁, ht₁, hside, hu_t1, ?_, ?_⟩
      · intro i hi; rw [hEq]; exact hZero i hi
      · intro hy2
        obtain ⟨w, hw_notD, hw_pos⟩ := (hWall u hu b).2.2.2.2.2.2.2.1 y hy_wall hy2
        exact ⟨w, hw_notD, by rwa [hEq]⟩

  
  refine ⟨cupTris, Ψ_cup, ?_⟩
  intro u hu b
  dsimp only
  set O_u : R3 := BraidClosure.mkR3 (qPos u).1 (qPos u).2 0
  have hCupTris_eq : cupTris u b = wallTris u b ++ lidTris u b := by
    dsimp [cupTris]; rw [if_pos hu]
  obtain ⟨hWall_carr, hWall_det, hWall_disj, hWall_cont, hWall_inj, hWall_aff,
    hWall_eq0, hWall_pos, hWall_conf, hWall_bdry, _⟩ := hWall u hu b
  obtain ⟨hLid_carr, hLid_det, hLid_disj, hLid_cont, hLid_inj, hLid_aff,
    hLid_seam, hLid_sep, hLid_conf, hLid_bdry⟩ := hLid u hu b

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    rw [hCupUnion, hCupTris_eq, hLid_carr, hWall_carr]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, List.mem_append]
    constructor
    · rintro (⟨F, hFl, hx⟩ | ⟨F, hFw, hx⟩)
      · exact ⟨F, Or.inr hFl, hx⟩
      · exact ⟨F, Or.inl hFw, hx⟩
    · rintro ⟨F, hFw | hFl, hx⟩
      · exact Or.inr ⟨F, hFw, hx⟩
      · exact Or.inl ⟨F, hFl, hx⟩
  · 
    intro F hF
    rw [hCupTris_eq, List.mem_append] at hF
    rcases hF with hFw | hFl
    · exact (hWall_det F hFw).1
    · exact (hLid_det F hFl).1
  · 
    intro i j hij
    have hi_len : i.val < (wallTris u b).length + (lidTris u b).length := by
      simpa [hCupTris_eq] using i.isLt
    have hj_len : j.val < (wallTris u b).length + (lidTris u b).length := by
      simpa [hCupTris_eq] using j.isLt
    have hi_app : i.val < (wallTris u b ++ lidTris u b).length := by
      rw [← hCupTris_eq]; exact i.isLt
    have hj_app : j.val < (wallTris u b ++ lidTris u b).length := by
      rw [← hCupTris_eq]; exact j.isLt
    have hFi_eq : (cupTris u b)[i.val]'i.isLt =
        (wallTris u b ++ lidTris u b)[i.val]'hi_app := by
      congr 1
    have hFj_eq : (cupTris u b)[j.val]'j.isLt =
        (wallTris u b ++ lidTris u b)[j.val]'hj_app := by
      congr 1
    simp only [hFi_eq, hFj_eq]
    by_cases hi_w : i.val < (wallTris u b).length
    · rw [List.getElem_append_left hi_w]
      by_cases hj_w : j.val < (wallTris u b).length
      · rw [List.getElem_append_left hj_w]
        refine hWall_disj ⟨i.val, hi_w⟩ ⟨j.val, hj_w⟩ (fun h => ?_)
        have hval := congrArg Fin.val h
        exact hij (Fin.ext hval)
      · have hj_ge : (wallTris u b).length ≤ j.val := Nat.le_of_not_lt hj_w
        rw [List.getElem_append_right hj_ge]
        rw [Set.disjoint_left]
        intro x hx_w hx_l
        have hFw_mem : (wallTris u b)[i.val]'hi_w ∈ wallTris u b := List.getElem_mem _
        have hFl_mem : (lidTris u b)[j.val - (wallTris u b).length]'(by omega) ∈ lidTris u b :=
          List.getElem_mem _
        obtain ⟨τ, hτ, hu_τ, v, hv, μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hsum, hxy, hlt_w⟩ :=
          (hWall_det _ hFw_mem).2 x hx_w
        have hlt_l :=
          (hLid_det _ hFl_mem).2 x hx_l τ hτ hu_τ v hv μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hsum hxy
        linarith
    · have hi_ge : (wallTris u b).length ≤ i.val := Nat.le_of_not_lt hi_w
      rw [List.getElem_append_right hi_ge]
      by_cases hj_w : j.val < (wallTris u b).length
      · rw [List.getElem_append_left hj_w]
        rw [Set.disjoint_left]
        intro x hx_l hx_w
        have hFl_mem : (lidTris u b)[i.val - (wallTris u b).length]'(by omega) ∈ lidTris u b :=
          List.getElem_mem _
        have hFw_mem : (wallTris u b)[j.val]'hj_w ∈ wallTris u b := List.getElem_mem _
        obtain ⟨τ, hτ, hu_τ, v, hv, μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hsum, hxy, hlt_w⟩ :=
          (hWall_det _ hFw_mem).2 x hx_w
        have hlt_l :=
          (hLid_det _ hFl_mem).2 x hx_l τ hτ hu_τ v hv μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hsum hxy
        linarith
      · have hj_ge : (wallTris u b).length ≤ j.val := Nat.le_of_not_lt hj_w
        rw [List.getElem_append_right hj_ge]
        refine hLid_disj ⟨i.val - (wallTris u b).length, by omega⟩
          ⟨j.val - (wallTris u b).length, by omega⟩ (fun h => ?_)
        have hval := congrArg Fin.val h
        dsimp at hval
        exact hij (Fin.ext (by omega))
  · 
    rw [hCupUnion]
    have hClosedL : IsClosed (dualLid3D qPos dTris u b) := by
      rw [hLid_carr]; exact hClosed_list (lidTris u b)
    have hClosedW : IsClosed (dualWall3D qPos dTris u b) := by
      rw [hWall_carr]; exact hClosed_list (wallTris u b)
    exact (hLid_cont.congr (hCupEq_lid u hu b)).union_of_isClosed
      (hWall_cont.congr (hCupEq_wall u hu b)) hClosedL hClosedW
  · 
    intro y₁ hy₁ y₂ hy₂ hEq
    rcases hy₁ with hyl₁ | hyw₁ <;> rcases hy₂ with hyl₂ | hyw₂
    · rw [hCupEq_lid u hu b hyl₁, hCupEq_lid u hu b hyl₂] at hEq
      exact hLid_inj hyl₁ hyl₂ hEq
    · rw [hCupEq_lid u hu b hyl₁, hCupEq_wall u hu b hyw₂] at hEq
      exact (hLid_sep y₁ hyl₁ y₂ hyw₂ hEq).2.symm
    · rw [hCupEq_wall u hu b hyw₁, hCupEq_lid u hu b hyl₂] at hEq
      exact (hLid_sep y₂ hyl₂ y₁ hyw₁ hEq.symm).2
    · rw [hCupEq_wall u hu b hyw₁, hCupEq_wall u hu b hyw₂] at hEq
      exact hWall_inj hyw₁ hyw₂ hEq
  · 
    intro F hF
    rw [hCupTris_eq, List.mem_append] at hF
    rcases hF with hFw | hFl
    · have hSubW : surfTriHull F ⊆ dualWall3D qPos dTris u b := by
        rw [hWall_carr]; exact fun x hx => Set.mem_iUnion₂.mpr ⟨F, hFw, hx⟩
      have hEqF : Set.EqOn (Ψ_cup u b) (Ψ_wall u b) (surfTriHull F) :=
        (hCupEq_wall u hu b).mono hSubW
      obtain ⟨⟨A, hAF⟩, ⟨v, s₂, t₁, _, hvu, ht₁, _, huv_s2, hs2_t1, hImg⟩⟩ := hWall_aff F hFw
      have hu_ssub : ({u} : Finset (Fin K₁.n)) ⊂ {u, v} := by
        rw [Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {v}))]
        exact ⟨v, by simp, by simp [hvu]⟩
      refine ⟨⟨A, hEqF.trans hAF⟩, ⟨{u, v}, s₂, t₁, ht₁, hu_ssub, huv_s2, hs2_t1, ?_⟩⟩
      rw [hEqF.image_eq]
      exact hImg
    · have hSubL : surfTriHull F ⊆ dualLid3D qPos dTris u b := by
        rw [hLid_carr]; exact fun x hx => Set.mem_iUnion₂.mpr ⟨F, hFl, hx⟩
      have hEqF : Set.EqOn (Ψ_cup u b) (Ψ_lid u b) (surfTriHull F) :=
        (hCupEq_lid u hu b).mono hSubL
      obtain ⟨⟨A, hAF⟩, ⟨w, s₂, t₁, _, hwu, ht₁, _, huw_s2, hs2_t1, hImg⟩⟩ := hLid_aff F hFl
      have hu_ssub : ({u} : Finset (Fin K₁.n)) ⊂ {u, w} := by
        rw [Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {w}))]
        exact ⟨w, by simp, by simp [hwu]⟩
      refine ⟨⟨A, hEqF.trans hAF⟩, ⟨{u, w}, s₂, t₁, ht₁, hu_ssub, huw_s2, hs2_t1, ?_⟩⟩
      rw [hEqF.image_eq]
      exact hImg
  · 
    intro p hp
    let x : R3 := BraidClosure.mkR3 p.1 p.2 0
    have hx_wall : x ∈ dualWall3D qPos dTris u b := by
      refine ⟨?_, ?_⟩
      · change (x 0, x 1) ∈ dualGammaInt2D qPos dTris u
        have hx01 : (x 0, x 1) = p := by
          ext <;> simp [x, BraidClosure.mkR3]
        rwa [hx01]
      · have hx2 : x 2 = 0 := by simp [x, BraidClosure.mkR3]
        rw [hx2]
        cases b <;> simp
    rw [hCupEq_wall u hu b hx_wall]
    exact hWall_eq0 p hp
  · 
    intro y₁ hy₁ y₂ hy₂ hEq
    obtain ⟨t_pos, ht_pos, hside_pos, hu_pos, hzero_pos, hpos_pos⟩ :=
      hSuppSide u hu true y₁ hy₁
    obtain ⟨t_neg, ht_neg, hside_neg, hu_neg, hzero_neg, hpos_neg⟩ :=
      hSuppSide u hu false y₂ hy₂
    have hSameNonDisk : ∀ w : Fin K₁.n, w ∉ DVerts →
        0 < Ψ_cup u true y₁ w → False := by
      intro w hw_notD hw_pos
      have hw_in_pos : w ∈ tetFinset t_pos := by
        by_contra hni
        linarith [hzero_pos w hni]
      have hw_in_neg : w ∈ tetFinset t_neg := by
        by_contra hni
        have hzw : Ψ_cup u false y₂ w = 0 := hzero_neg w hni
        rw [← hEq] at hzw
        linarith
      have hSideEq : sideOfTet t_pos = sideOfTet t_neg :=
        (hSide.2.2 u hu true).2.2.1 t_pos ht_pos t_neg ht_neg hu_pos hu_neg
          w hw_notD hw_in_pos hw_in_neg
      rw [hside_pos, hside_neg] at hSideEq
      exact Bool.noConfusion hSideEq
    have hy1_z : y₁ 2 = 0 := by
      by_contra hne
      obtain ⟨w, hw_notD, hw_pos⟩ := hpos_pos hne
      exact hSameNonDisk w hw_notD hw_pos
    have hy2_z : y₂ 2 = 0 := by
      by_contra hne
      obtain ⟨w, hw_notD, hw_pos⟩ := hpos_neg hne
      rw [← hEq] at hw_pos
      exact hSameNonDisk w hw_notD hw_pos
    exact ⟨hy1_z, hy2_z⟩
  · 
    intro v hv hvu
    refine ⟨?_, ?_⟩
    · intro y hy hInStar
      rcases hy with hyl | hyw
      · rw [hCupEq_lid u hu b hyl] at hInStar
        exact hLid_conf v hv hvu y hyl hInStar
      · rw [hCupEq_wall u hu b hyw] at hInStar
        exact (hWall_conf v hv hvu).1 y hyw hInStar
    · rintro y ⟨hy_u, hy_v⟩
      have hy_su : (y 0, y 1) ∈ dualStar2D qPos dTris u := by
        rcases hy_u with hyl | hyw
        · exact hyl.1
        · exact hGamSubStar u hyw.1
      have hy_sv : (y 0, y 1) ∈ dualStar2D qPos dTris v := by
        rcases hy_v with hyl | hyw
        · exact hyl.1
        · exact hGamSubStar v hyw.1
      obtain ⟨hy_gu, hy_gv⟩ := hStarInter u hu v hv hvu ⟨hy_su, hy_sv⟩
      have hy_z : if b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0 := by
        rcases hy_u with ⟨_, hz⟩ | ⟨_, hz⟩
        · rw [hz]; cases b <;> simp
        · exact hz
      have hy_wu : y ∈ dualWall3D qPos dTris u b := ⟨hy_gu, hy_z⟩
      have hy_wv : y ∈ dualWall3D qPos dTris v b := ⟨hy_gv, hy_z⟩
      rw [hCupEq_wall u hu b hy_wu, hCupEq_wall v hv b hy_wv]
      exact (hWall_conf v hv hvu).2 y ⟨hy_wu, hy_wv⟩
  · 
    intro y hy
    rcases hy with hyl | hyw
    · rw [hCupEq_lid u hu b hyl]
      exact hLid_bdry y hyl
    · rw [hCupEq_wall u hu b hyw]
      exact hWall_bdry y hyw

