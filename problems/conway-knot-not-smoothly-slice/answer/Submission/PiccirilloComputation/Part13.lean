import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cupk_matching_cycles_and_pair_block : TrieAndFracSpec → UfForestSpec → BipartiteCobordismSpec →
    ∀ (B : List ℕ) (col : ℕ → Bool),
      IsBipartiteFrontier B col →
      CupkMatchingCycleAndBlockSpec B col :=
by
  have h_stage2 :
      ∀ (B : List ℕ) (col : ℕ → Bool)
        (IsBipartiteMatching : KhMatching → Prop)
        (khCyclesOfMatchings : KhMatching → KhMatching → List (List ℕ))
        (khCycleIdxOfPt : List (List ℕ) → ℕ → ℕ)
        (khClosedPairBlock : KhMatching → ℕ → KhMatching → KhMatching → List (ℕ × ℕ × ℕ))
        (closedPairMap : KhMatching → KhMatching → KhMatching → (ℕ → ℚ) → ℕ → ℕ → ℚ)
        (evalTr : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℚ)
        (h_strict_eq : ∀ (l₁ l₂ : List ℕ),
          List.Pairwise (· < ·) l₁ → List.Pairwise (· < ·) l₂ →
          (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂)
        (hC1 : ∀ (M : KhMatching) (a : ℕ), IsBipartiteMatching M → a ∈ B →
          let b := khPartner M a
          b ∈ B ∧ b ≠ a ∧ col b ≠ col a ∧ khPartner M b = a ∧ (min a b, max a b) ∈ M)
        (hPartner_inv : ∀ M : KhMatching, IsBipartiteMatching M → ∀ u : ℕ, khPartner M (khPartner M u) = u)
        (hPartner_mem : ∀ M : KhMatching, IsBipartiteMatching M → ∀ u : ℕ, (khPartner M u ∈ B ↔ u ∈ B))
        (hPartner_col : ∀ M : KhMatching, IsBipartiteMatching M → ∀ a ∈ B, col (khPartner M a) = !col a)
        (_hEqv_mem : ∀ {R : ℕ → ℕ → Prop},
          (∀ u v, R u v → (u ∈ B ↔ v ∈ B)) →
          ∀ u v, Relation.EqvGen R u v → (u ∈ B ↔ v ∈ B))
        (hC2 : ∀ M0 M1 : KhMatching, IsBipartiteMatching M0 → IsBipartiteMatching M1 →
          let cycs := khCyclesOfMatchings M0 M1
          (∀ k < cycs.length,
            1 ≤ (cycs.getD k []).length ∧
            List.Pairwise (· < ·) (cycs.getD k []) ∧
            ∀ x ∈ cycs.getD k [], x ∈ B) ∧
          (∀ a ∈ B,
            khCycleIdxOfPt cycs a < cycs.length ∧
            a ∈ cycs.getD (khCycleIdxOfPt cycs a) [] ∧
            ∀ k < cycs.length, (a ∈ cycs.getD k [] ↔ k = khCycleIdxOfPt cycs a)) ∧
          (∀ a ∈ B, ∀ b ∈ B,
            (khCycleIdxOfPt cycs a = khCycleIdxOfPt cycs b ↔
              Relation.EqvGen (fun x y => khPartner M0 x = y ∨ khPartner M1 x = y) a b)))
        (h_shift_pow : ∀ i : ℕ, 1 <<< i = 2 ^ i)
        (h_closedPair_single : ∀ (mA0 mA1 mFixed : KhMatching) (m0 b0 b1 : ℕ),
          m0 < 1 <<< (khCyclesOfMatchings mA0 mA1).length →
          closedPairMap mA0 mA1 mFixed (fun m => if m = m0 then 1 else 0) b0 b1 =
            evalTr (khClosedPairBlock mA0 m0 mA1 mFixed) b0 b1)
        (h_block_g0 : ∀ (mA0 mA1 mFixed : KhMatching) (maskA b0 b1 : ℕ),
          B ≠ [] →
          IsBipartiteMatching mA0 →
          IsBipartiteMatching mA1 →
          IsBipartiteMatching mFixed →
          b0 < (1 <<< (khCyclesOfMatchings mA0 mFixed).length) →
          b1 < (1 <<< (khCyclesOfMatchings mA1 mFixed).length) →
          let cBot := khCyclesOfMatchings mA0 mFixed
          let cTop := khCyclesOfMatchings mA1 mFixed
          let cA := khCyclesOfMatchings mA0 mA1
          let R_cp (u v : ℕ) : Prop :=
            khPartner mA0 u = v ∨ khPartner mA1 u = v ∨ khPartner mFixed u = v
          ∃ (roots : List ℕ) (find : ℕ → ℕ) (repV : ℕ → ℕ),
            roots.Nodup ∧
            (∀ r ∈ roots, repV r ∈ B ∧ find (khCycleIdxOfPt cA (repV r)) = r) ∧
            (∀ x ∈ B, find (khCycleIdxOfPt cA x) ∈ roots) ∧
            (∀ x ∈ B, ∀ y ∈ B, find (khCycleIdxOfPt cA x) = find (khCycleIdxOfPt cA y) ↔
              Relation.EqvGen R_cp x y) ∧
            (∀ i < cA.length, ∀ x ∈ cA.getD i [], find i = find (khCycleIdxOfPt cA x)) ∧
            (∀ i < cBot.length, ∀ x ∈ cBot.getD i [],
              find (cA.length + mFixed.length + i) = find (khCycleIdxOfPt cA x)) ∧
            (∀ j < cTop.length, ∀ x ∈ cTop.getD j [],
              find (cA.length + mFixed.length + cBot.length + j) = find (khCycleIdxOfPt cA x)) ∧
            (let CapA (r : ℕ) := (Finset.range cA.length).filter (fun i => find i = r)
             let CapBot (r : ℕ) := (Finset.range cBot.length).filter
               (fun i => find (cA.length + mFixed.length + i) = r)
             let CupTop (r : ℕ) := (Finset.range cTop.length).filter
               (fun j => find (cA.length + mFixed.length + cBot.length + j) = r)
             let B_pos (r : ℕ) := B.toFinset.filter
               (fun x => col x = true ∧ find (khCycleIdxOfPt cA x) = r)
             (∀ r ∈ roots,
               (CapA r).card + (CapBot r).card + (CupTop r).card = (B_pos r).card + 2) →
             evalTr (khClosedPairBlock mA0 maskA mA1 mFixed) b0 b1 =
               if ∀ r ∈ roots,
                  ((CapA r).filter (fun i => khTestBit maskA i = true)).card +
                  ((CapBot r).filter (fun i => khTestBit b0 i = false)).card +
                  ((CupTop r).filter (fun j => khTestBit b1 j = true)).card = 1
               then 1 else 0)),
        ∀ (M0 M1 MFix : KhMatching) (a0 a2 b0 b1 : ℕ),
          IsBipartiteMatching M0 → IsBipartiteMatching M1 →
          IsBipartiteMatching MFix →
          a0 ∈ B → a2 ∈ B →
          let b0_arc := khPartner M0 a0
          let b2_arc := khPartner M0 a2
          a2 ≠ a0 → a2 ≠ b0_arc →
          khPartner M1 a0 = a2 →
          khPartner M1 b0_arc = b2_arc →
          (∀ x ∈ B, x ∉ [a0, b0_arc, a2, b2_arc] → khPartner M1 x = khPartner M0 x) →
          b0 < (1 <<< (khCyclesOfMatchings M0 MFix).length) →
          b1 < (1 <<< (khCyclesOfMatchings M1 MFix).length) →
          let cBot := khCyclesOfMatchings M0 MFix
          let cTop := khCyclesOfMatchings M1 MFix
          let i0 := khCycleIdxOfPt cBot a0
          let i2 := khCycleIdxOfPt cBot a2
          let j0 := khCycleIdxOfPt cTop a0
          let j1 := khCycleIdxOfPt cTop b0_arc
          let passiveOk : Bool := (List.range cBot.length).all (fun i =>
            Nat.beq i i0 || Nat.beq i i2 ||
              Bool.beq (khTestBit b1 (khCycleIdxOfPt cTop ((cBot.getD i []).headD 0)))
                       (khTestBit b0 i))
          (∀ x ∈ B, khCycleIdxOfPt cBot x ≠ i0 → khCycleIdxOfPt cBot x ≠ i2 →
            cTop.getD (khCycleIdxOfPt cTop x) [] = cBot.getD (khCycleIdxOfPt cBot x) []) ∧
          (i0 ≠ i2 →
            j0 = j1 ∧
            (∀ x : ℕ, x ∈ cTop.getD j0 [] ↔ x ∈ cBot.getD i0 [] ∨ x ∈ cBot.getD i2 []) ∧
            closedPairMap M0 M1 MFix cobIdQ b0 b1 =
              if passiveOk && (khTestBit b0 i0 || khTestBit b0 i2) &&
                 Bool.beq (khTestBit b1 j0) (khTestBit b0 i0 && khTestBit b0 i2)
              then 1 else 0) ∧
          (i0 = i2 →
            j0 ≠ j1 ∧
            (∀ x : ℕ, x ∈ cBot.getD i0 [] ↔ x ∈ cTop.getD j0 [] ∨ x ∈ cTop.getD j1 []) ∧
            closedPairMap M0 M1 MFix cobIdQ b0 b1 =
              if passiveOk &&
                 (if khTestBit b0 i0 then !Bool.beq (khTestBit b1 j0) (khTestBit b1 j1)
                  else !khTestBit b1 j0 && !khTestBit b1 j1)
              then 1 else 0) := by
    intro B col IsBipartiteMatching khCyclesOfMatchings khCycleIdxOfPt
      khClosedPairBlock closedPairMap evalTr h_strict_eq hC1 hPartner_inv
      hPartner_mem hPartner_col _hEqv_mem hC2 h_shift_pow h_closedPair_single h_block_g0
    intro M0 M1 MFix a0 a2 b0 b1 hM0 hM1 hMFix ha0 ha2 b0_arc b2_arc
      ha2_ne_a0 ha2_ne_b0 hM1_a0 hM1_b0 hM1_out hb0 hb1
      cBot cTop i0 i2 j0 j1 passiveOk
    have hB_ne : B ≠ [] := List.ne_nil_of_mem ha0
    let cA := khCyclesOfMatchings M0 M1
    have hCA_all := hC2 M0 M1 hM0 hM1
    change (∀ k < cA.length, 1 ≤ (cA.getD k []).length ∧ List.Pairwise (· < ·) (cA.getD k []) ∧
        ∀ x ∈ cA.getD k [], x ∈ B) ∧
      (∀ a ∈ B, khCycleIdxOfPt cA a < cA.length ∧ a ∈ cA.getD (khCycleIdxOfPt cA a) [] ∧
        ∀ k < cA.length, a ∈ cA.getD k [] ↔ k = khCycleIdxOfPt cA a) ∧
      (∀ a ∈ B, ∀ b ∈ B, khCycleIdxOfPt cA a = khCycleIdxOfPt cA b ↔
        Relation.EqvGen (fun x y => khPartner M0 x = y ∨ khPartner M1 x = y) a b) at hCA_all
    obtain ⟨hCA_k, hCA_idx, hCA_eqv⟩ := hCA_all
    have hCBot_all := hC2 M0 MFix hM0 hMFix
    change (∀ k < cBot.length, 1 ≤ (cBot.getD k []).length ∧ List.Pairwise (· < ·) (cBot.getD k []) ∧
        ∀ x ∈ cBot.getD k [], x ∈ B) ∧
      (∀ a ∈ B, khCycleIdxOfPt cBot a < cBot.length ∧ a ∈ cBot.getD (khCycleIdxOfPt cBot a) [] ∧
        ∀ k < cBot.length, a ∈ cBot.getD k [] ↔ k = khCycleIdxOfPt cBot a) ∧
      (∀ a ∈ B, ∀ b ∈ B, khCycleIdxOfPt cBot a = khCycleIdxOfPt cBot b ↔
        Relation.EqvGen (fun x y => khPartner M0 x = y ∨ khPartner MFix x = y) a b) at hCBot_all
    obtain ⟨hCBot_k, hCBot_idx, hCBot_eqv⟩ := hCBot_all
    have hCTop_all := hC2 M1 MFix hM1 hMFix
    change (∀ k < cTop.length, 1 ≤ (cTop.getD k []).length ∧ List.Pairwise (· < ·) (cTop.getD k []) ∧
        ∀ x ∈ cTop.getD k [], x ∈ B) ∧
      (∀ a ∈ B, khCycleIdxOfPt cTop a < cTop.length ∧ a ∈ cTop.getD (khCycleIdxOfPt cTop a) [] ∧
        ∀ k < cTop.length, a ∈ cTop.getD k [] ↔ k = khCycleIdxOfPt cTop a) ∧
      (∀ a ∈ B, ∀ b ∈ B, khCycleIdxOfPt cTop a = khCycleIdxOfPt cTop b ↔
        Relation.EqvGen (fun x y => khPartner M1 x = y ∨ khPartner MFix x = y) a b) at hCTop_all
    obtain ⟨hCTop_k, hCTop_idx, hCTop_eqv⟩ := hCTop_all
    have h_bflip : ∀ b₁ b₂ : Bool, b₁ ≠ b₂ → (!b₁) = b₂ := by
      intro b₁ b₂; cases b₁ <;> cases b₂ <;> decide
    have h_bnot_ne : ∀ b : Bool, (!b) ≠ b := by
      intro b; cases b <;> decide

    have hb0_in : b0_arc ∈ B := (hC1 M0 a0 hM0 ha0).1
    have hb2_in : b2_arc ∈ B := (hC1 M0 a2 hM0 ha2).1
    have hcol_b0 : col b0_arc = !col a0 := hPartner_col M0 hM0 a0 ha0
    have hcol_a2 : col a2 = !col a0 := by rw [← hM1_a0]; exact hPartner_col M1 hM1 a0 ha0
    have hcol_b2 : col b2_arc = col a0 := by
      rw [hPartner_col M0 hM0 a2 ha2, hcol_a2, Bool.not_not]
    have hM0_b0 : khPartner M0 b0_arc = a0 := hPartner_inv M0 hM0 a0
    have hM0_b2 : khPartner M0 b2_arc = a2 := hPartner_inv M0 hM0 a2
    have hM1_a2 : khPartner M1 a2 = a0 := by rw [← hM1_a0, hPartner_inv M1 hM1]
    have hM1_b2 : khPartner M1 b2_arc = b0_arc := by rw [← hM1_b0, hPartner_inv M1 hM1]

    have ha0_ne_b0 : a0 ≠ b0_arc := (hC1 M0 a0 hM0 ha0).2.1.symm
    have ha2_ne_b2 : a2 ≠ b2_arc := (hC1 M0 a2 hM0 ha2).2.1.symm
    have ha0_ne_b2 : a0 ≠ b2_arc := by
      intro heq
      have := congrArg (khPartner M0) heq
      dsimp only [b0_arc] at ha2_ne_b0
      rw [hM0_b2] at this
      exact ha2_ne_b0 this.symm
    have hb0_ne_b2 : b0_arc ≠ b2_arc := by
      intro heq
      have hc := congrArg col heq
      rw [hcol_b0, hcol_b2] at hc
      cases col a0 <;> simp at hc

    let actL : List ℕ := [a0, b0_arc, a2, b2_arc]
    have h_act_M0 : ∀ u : ℕ, u ∈ actL ↔ khPartner M0 u ∈ actL := by
      have h_fwd : ∀ u ∈ actL, khPartner M0 u ∈ actL := by
        simp only [actL, List.mem_cons, List.not_mem_nil, or_false]
        rintro u (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · rw [hM0_b0]; exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hM0_b2]; exact Or.inr (Or.inr (Or.inl rfl))
      intro u
      exact ⟨h_fwd u, fun h => by simpa only [hPartner_inv M0 hM0] using h_fwd (khPartner M0 u) h⟩

    have h_act_M1 : ∀ u : ℕ, u ∈ actL ↔ khPartner M1 u ∈ actL := by
      have h_fwd : ∀ u ∈ actL, khPartner M1 u ∈ actL := by
        simp only [actL, List.mem_cons, List.not_mem_nil, or_false]
        rintro u (rfl | rfl | rfl | rfl)
        · rw [hM1_a0]; exact Or.inr (Or.inr (Or.inl rfl))
        · rw [hM1_b0]; exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hM1_a2]; exact Or.inl rfl
        · rw [hM1_b2]; exact Or.inr (Or.inl rfl)
      intro u
      exact ⟨h_fwd u, fun h => by simpa only [hPartner_inv M1 hM1] using h_fwd (khPartner M1 u) h⟩

    let kAct := khCycleIdxOfPt cA a0
    have h_cA_act : ∀ x ∈ B, khCycleIdxOfPt cA x = kAct ↔ x ∈ actL := by
      intro x hx
      dsimp only [kAct]
      rw [eq_comm, hCA_eqv a0 ha0 x hx]
      constructor
      · intro heqv
        have h_cl : ∀ u v : ℕ, Relation.EqvGen (fun a b => khPartner M0 a = b ∨ khPartner M1 a = b) u v →
            (u ∈ actL ↔ v ∈ actL) := by
          intro u v huv
          induction huv with
          | rel a b hab =>
              rcases hab with rfl | rfl
              · exact h_act_M0 a
              · exact h_act_M1 a
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact (h_cl a0 x heqv).mp (by simp [actL])
      · simp only [actL, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl | rfl)
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · exact Relation.EqvGen.rel _ _ (Or.inr hM1_a0)
        · exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ (Or.inl rfl))
            (Relation.EqvGen.rel _ _ (Or.inr hM1_b0))

    have h_cA_pass : ∀ x ∈ B, x ∉ actL → ∀ y ∈ B,
        khCycleIdxOfPt cA x = khCycleIdxOfPt cA y ↔ (y = x ∨ y = khPartner M0 x) := by
      intro x hx hx_out y hy
      rw [hCA_eqv x hx y hy]
      have hx_pt_out : khPartner M0 x ∉ actL := mt (h_act_M0 x).mpr hx_out
      constructor
      · intro heqv
        have h_cl : ∀ u v : ℕ, Relation.EqvGen (fun a b => khPartner M0 a = b ∨ khPartner M1 a = b) u v →
            ((u = x ∨ u = khPartner M0 x) ↔ (v = x ∨ v = khPartner M0 x)) := by
          intro u v huv
          induction huv with
          | rel a b hab =>
              have hstep : ∀ c : ℕ, (c = x ∨ c = khPartner M0 x) →
                  (khPartner M0 c = x ∨ khPartner M0 c = khPartner M0 x) ∧
                  (khPartner M1 c = x ∨ khPartner M1 c = khPartner M0 x) := by
                intro c hcx
                rcases hcx with hcx | hcx <;> rw [hcx]
                · refine ⟨Or.inr rfl, ?_⟩
                  rw [hM1_out x hx hx_out]; exact Or.inr rfl
                · refine ⟨by rw [hPartner_inv M0 hM0]; exact Or.inl rfl, ?_⟩
                  rw [hM1_out _ ((hPartner_mem M0 hM0 x).mpr hx) hx_pt_out, hPartner_inv M0 hM0]
                  exact Or.inl rfl
              rcases hab with rfl | rfl
              · exact ⟨fun h => (hstep a h).1,
                       fun h => by simpa only [hPartner_inv M0 hM0] using (hstep (khPartner M0 a) h).1⟩
              · exact ⟨fun h => (hstep a h).2,
                       fun h => by simpa only [hPartner_inv M1 hM1] using (hstep (khPartner M1 a) h).2⟩
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact (h_cl x y heqv).mp (Or.inl rfl)
      · rintro (rfl | rfl)
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)

    let col0 := col a0
    let S0 : Finset ℕ := B.toFinset.filter (fun u => col u = col0)
    have hu0_mem : a0 ∈ S0 := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha0, rfl⟩
    have hu2_mem : b2_arc ∈ S0 := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb2_in, hcol_b2⟩
    let u0 : ↥S0 := ⟨a0, hu0_mem⟩
    let u2 : ↥S0 := ⟨b2_arc, hu2_mem⟩
    have hu0_ne_u2 : u0 ≠ u2 := fun h => ha0_ne_b2 (congrArg Subtype.val h)

    have h_psi_mem : ∀ (M : KhMatching), IsBipartiteMatching M → ∀ u : ↥S0,
        khPartner M (khPartner MFix u.val) ∈ S0 ∧
        khPartner MFix (khPartner M u.val) ∈ S0 := by
      intro M hM u
      obtain ⟨huB, hucol⟩ := Finset.mem_filter.mp u.property
      have hu_in : u.val ∈ B := List.mem_toFinset.mp huB
      have h1_in : khPartner MFix u.val ∈ B := (hPartner_mem MFix hMFix u.val).mpr hu_in
      have h2_in : khPartner M (khPartner MFix u.val) ∈ B := (hPartner_mem M hM _).mpr h1_in
      have h2_col : col (khPartner M (khPartner MFix u.val)) = col0 := by
        rw [hPartner_col M hM _ h1_in, hPartner_col MFix hMFix _ hu_in, Bool.not_not, hucol]
      have h3_in : khPartner M u.val ∈ B := (hPartner_mem M hM u.val).mpr hu_in
      have h4_in : khPartner MFix (khPartner M u.val) ∈ B := (hPartner_mem MFix hMFix _).mpr h3_in
      have h4_col : col (khPartner MFix (khPartner M u.val)) = col0 := by
        rw [hPartner_col MFix hMFix _ h3_in, hPartner_col M hM _ hu_in, Bool.not_not, hucol]
      exact ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h2_in, h2_col⟩,
             Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h4_in, h4_col⟩⟩

    let mkPsi (M : KhMatching) (hM : IsBipartiteMatching M) : Equiv.Perm ↥S0 :=
      { toFun := fun u => ⟨khPartner M (khPartner MFix u.val), (h_psi_mem M hM u).1⟩
        invFun := fun u => ⟨khPartner MFix (khPartner M u.val), (h_psi_mem M hM u).2⟩
        left_inv := fun u => Subtype.ext (by simp [hPartner_inv M hM, hPartner_inv MFix hMFix])
        right_inv := fun u => Subtype.ext (by simp [hPartner_inv M hM, hPartner_inv MFix hMFix]) }

    have h_proj_mem : ∀ (M : KhMatching), IsBipartiteMatching M → ∀ x ∈ B,
        col x ≠ col0 → khPartner M x ∈ S0 := by
      intro M hM x hx hne
      have hpB := (hPartner_mem M hM x).mpr hx
      have hpcol : col (khPartner M x) = col0 := by
        rw [hPartner_col M hM x hx]
        exact h_bflip (col x) col0 hne
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hpB, hpcol⟩

    let projS0 (M : KhMatching) (hM : IsBipartiteMatching M) (x : ℕ) (hx : x ∈ B) : ↥S0 :=
      if hcx : col x = col0 then
        ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hcx⟩⟩
      else
        ⟨khPartner M x, h_proj_mem M hM x hx hcx⟩

    have h_sc_pow : ∀ (σ : Equiv.Perm ↥S0) (u : ↥S0) (n : ℕ), σ.SameCycle u ((σ ^ n) u) := by
      intro σ u n
      induction n with
      | zero => simp [Equiv.Perm.SameCycle.refl]
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact Equiv.Perm.sameCycle_apply_right.mpr ih

    have h_cyc_iff_sc : ∀ (M : KhMatching) (hM : IsBipartiteMatching M) (x y : ℕ) (hx : x ∈ B) (hy : y ∈ B),
        khCycleIdxOfPt (khCyclesOfMatchings M MFix) x = khCycleIdxOfPt (khCyclesOfMatchings M MFix) y ↔
          (mkPsi M hM).SameCycle (projS0 M hM x hx) (projS0 M hM y hy) := by
      intro M hM x y hx hy
      let RM (a b : ℕ) : Prop := khPartner M a = b ∨ khPartner MFix a = b
      have hRM_mem : ∀ u v, RM u v → (u ∈ B ↔ v ∈ B) := by
        rintro u v (rfl | rfl)
        · exact (hPartner_mem M hM u).symm
        · exact (hPartner_mem MFix hMFix u).symm
      rw [(hC2 M MFix hM hMFix).2.2 x hx y hy]
      let ψ := mkPsi M hM
      constructor
      · intro heqv
        have h_ind : ∀ a b : ℕ, Relation.EqvGen RM a b →
            (a ∈ B ↔ b ∈ B) ∧
            (∀ (ha : a ∈ B) (hb : b ∈ B), ψ.SameCycle (projS0 M hM a ha) (projS0 M hM b hb)) := by
          intro a b hab
          induction hab with
          | rel c d hcd =>
              refine ⟨hRM_mem c d hcd, ?_⟩
              intro hc hd
              rcases hcd with rfl | rfl
              · have h_eq : projS0 M hM c hc = projS0 M hM (khPartner M c) hd := by
                  apply Subtype.ext
                  dsimp only [projS0]
                  by_cases hcc : col c = col0
                  · have hne : col (khPartner M c) ≠ col0 := by
                      rw [hPartner_col M hM c hc, hcc]; exact h_bnot_ne col0
                    rw [dif_pos hcc, dif_neg hne]
                    exact (hPartner_inv M hM c).symm
                  · have heq : col (khPartner M c) = col0 := by
                      rw [hPartner_col M hM c hc]; exact h_bflip (col c) col0 hcc
                    rw [dif_neg hcc, dif_pos heq]
                rw [h_eq]
              · by_cases hcc : col c = col0
                · have hne : col (khPartner MFix c) ≠ col0 := by
                    rw [hPartner_col MFix hMFix c hc, hcc]; exact h_bnot_ne col0
                  have h_rhs : projS0 M hM (khPartner MFix c) hd = ψ (projS0 M hM c hc) := by
                    apply Subtype.ext; dsimp only [projS0, ψ, mkPsi]
                    rw [dif_neg hne, dif_pos hcc]; rfl
                  rw [h_rhs]
                  exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
                · have heq : col (khPartner MFix c) = col0 := by
                    rw [hPartner_col MFix hMFix c hc]; exact h_bflip (col c) col0 hcc
                  have h_lhs : projS0 M hM c hc = ψ (projS0 M hM (khPartner MFix c) hd) := by
                    apply Subtype.ext; dsimp only [projS0, ψ, mkPsi]
                    rw [dif_neg hcc, dif_pos heq]
                    change khPartner M c = khPartner M (khPartner MFix (khPartner MFix c))
                    rw [hPartner_inv MFix hMFix]
                  rw [h_lhs]
                  exact (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)).symm
          | refl _ => exact ⟨Iff.rfl, fun _ _ => Equiv.Perm.SameCycle.refl _ _⟩
          | symm _ _ _ ih => exact ⟨ih.1.symm, fun ha hb => (ih.2 hb ha).symm⟩
          | trans _ _ _ _ _ ih1 ih2 =>
              exact ⟨ih1.1.trans ih2.1, fun ha hc =>
                let hb := ih1.1.mp ha
                (ih1.2 ha hb).trans (ih2.2 hb hc)⟩
        exact (h_ind x y heqv).2 hx hy
      · intro hsc
        have h_proj_rel : ∀ (z : ℕ) (hz : z ∈ B), Relation.EqvGen RM z (projS0 M hM z hz).val := by
          intro z hz
          dsimp only [projS0]
          split_ifs
          · exact Relation.EqvGen.refl z
          · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        have h_pow_rel : ∀ (u : ↥S0) (n : ℕ), Relation.EqvGen RM u.val ((ψ ^ n) u).val := by
          intro u n
          induction n with
          | zero => simp [Relation.EqvGen.refl]
          | succ n ih =>
              rw [pow_succ', Equiv.Perm.mul_apply]
              exact Relation.EqvGen.trans _ _ _ ih
                (Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.rel _ _ (Or.inr rfl))
                  (Relation.EqvGen.rel _ _ (Or.inl rfl)))
        obtain ⟨n, _, _, hn_eq⟩ := Equiv.Perm.SameCycle.exists_pow_eq ψ hsc
        have h_mid : Relation.EqvGen RM (projS0 M hM x hx).val (projS0 M hM y hy).val := by
          rw [← hn_eq]; exact h_pow_rel _ n
        exact Relation.EqvGen.trans _ _ _ (h_proj_rel x hx)
          (Relation.EqvGen.trans _ _ _ h_mid (Relation.EqvGen.symm _ _ (h_proj_rel y hy)))

    let ψ0 := mkPsi M0 hM0
    let ψ1 := mkPsi M1 hM1
    let π0 := projS0 M0 hM0
    let π1 := projS0 M1 hM1
    let τ : Equiv.Perm ↥S0 := Equiv.swap u0 u2

    have h_psi1_eq : ψ1 = τ * ψ0 := by
      ext u
      rw [Equiv.Perm.mul_apply]
      obtain ⟨huB, hucol⟩ := Finset.mem_filter.mp u.property
      have hu_in : u.val ∈ B := List.mem_toFinset.mp huB
      let w := khPartner MFix u.val
      have hw_in : w ∈ B := (hPartner_mem MFix hMFix u.val).mpr hu_in
      have hw_col : col w = !col0 := by rw [hPartner_col MFix hMFix u.val hu_in, hucol]
      change khPartner M1 w = (τ (ψ0 u)).val
      by_cases hwb0 : w = b0_arc
      · have hpsi0_u0 : ψ0 u = u0 := by
          apply Subtype.ext; change khPartner M0 w = a0; rw [hwb0, hM0_b0]
        rw [hpsi0_u0, Equiv.swap_apply_left, hwb0, hM1_b0]
      · by_cases hwa2 : w = a2
        · have hpsi0_u2 : ψ0 u = u2 := by
            apply Subtype.ext; change khPartner M0 w = b2_arc; rw [hwa2]
          rw [hpsi0_u2, Equiv.swap_apply_right, hwa2, hM1_a2]
        · have hw_out : w ∉ actL := by
            simp only [actL, List.mem_cons, List.not_mem_nil, or_false]
            rintro (hw_eq | h | h | hw_eq)
            · have hc : col w = col0 := hw_eq ▸ rfl
              exact h_bnot_ne col0 (hw_col.symm.trans hc)
            · exact hwb0 h
            · exact hwa2 h
            · have hc : col w = col0 := (congrArg col hw_eq).trans hcol_b2
              exact h_bnot_ne col0 (hw_col.symm.trans hc)
          have hne0 : ψ0 u ≠ u0 := by
            intro h; apply hwb0
            have hv : khPartner M0 w = a0 := congrArg Subtype.val h
            have := congrArg (khPartner M0) hv
            simpa only [hPartner_inv M0 hM0] using this
          have hne2 : ψ0 u ≠ u2 := by
            intro h; apply hwa2
            have hv : khPartner M0 w = b2_arc := congrArg Subtype.val h
            have := congrArg (khPartner M0) hv
            simpa only [hPartner_inv M0 hM0, hM0_b2] using this
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne2, hM1_out w hw_in hw_out]; rfl

    have h_psi0_eq : ψ0 = τ * ψ1 := by
      rw [h_psi1_eq, ← mul_assoc, Equiv.swap_mul_self, one_mul]

    have h_pi1_eq : ∀ (x : ℕ) (hx : x ∈ B),
        π1 x hx = if col x = col0 then π0 x hx else τ (π0 x hx) := by
      intro x hx
      by_cases hcx : col x = col0
      · simp only [hcx, ↓reduceIte]; apply Subtype.ext
        dsimp only [π1, π0, projS0]; rw [dif_pos hcx, dif_pos hcx]
      · simp only [hcx, ↓reduceIte]
        have hπ0_val : (π0 x hx).val = khPartner M0 x := by
          dsimp only [π0, projS0]; rw [dif_neg hcx]
        have hπ1_val : (π1 x hx).val = khPartner M1 x := by
          dsimp only [π1, projS0]; rw [dif_neg hcx]
        by_cases hxb0 : x = b0_arc
        · have hπ0_u0 : π0 x hx = u0 := Subtype.ext (by rw [hπ0_val, hxb0, hM0_b0])
          rw [hπ0_u0, Equiv.swap_apply_left]; apply Subtype.ext; rw [hπ1_val, hxb0, hM1_b0]
        · by_cases hxa2 : x = a2
          · have hπ0_u2 : π0 x hx = u2 := Subtype.ext (by rw [hπ0_val, hxa2])
            rw [hπ0_u2, Equiv.swap_apply_right]; apply Subtype.ext; rw [hπ1_val, hxa2, hM1_a2]
          · have hx_out : x ∉ actL := by
              simp only [actL, List.mem_cons, List.not_mem_nil, or_false]
              rintro (rfl | h | h | rfl)
              · exact hcx rfl
              · exact hxb0 h
              · exact hxa2 h
              · exact hcx hcol_b2
            have hne0 : π0 x hx ≠ u0 := by
              intro h; apply hxb0
              have hv : khPartner M0 x = a0 := hπ0_val.symm.trans (congrArg Subtype.val h)
              have := congrArg (khPartner M0) hv
              simpa only [hPartner_inv M0 hM0] using this
            have hne2 : π0 x hx ≠ u2 := by
              intro h; apply hxa2
              have hv : khPartner M0 x = b2_arc := hπ0_val.symm.trans (congrArg Subtype.val h)
              have := congrArg (khPartner M0) hv
              simpa only [hPartner_inv M0 hM0, hM0_b2] using this
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne2]
            apply Subtype.ext; rw [hπ1_val, hπ0_val, hM1_out x hx hx_out]

    have hπ0_a0 : π0 a0 ha0 = u0 := by
      apply Subtype.ext; dsimp only [π0, projS0]; rw [dif_pos rfl]
    have hπ0_a2 : π0 a2 ha2 = u2 := by
      apply Subtype.ext; dsimp only [π0, projS0]
      rw [dif_neg (by rw [hcol_a2]; exact h_bnot_ne col0)]
    have hπ1_a0 : π1 a0 ha0 = u0 := by
      apply Subtype.ext; dsimp only [π1, projS0]; rw [dif_pos rfl]
    have hπ1_b0 : π1 b0_arc hb0_in = u2 := by
      apply Subtype.ext; dsimp only [π1, projS0]
      rw [dif_neg (by rw [hcol_b0]; exact h_bnot_ne col0)]
      exact hM1_b0

    have h_sc0_iff : ∀ (x y : ℕ) (hx : x ∈ B) (hy : y ∈ B),
        khCycleIdxOfPt cBot x = khCycleIdxOfPt cBot y ↔ ψ0.SameCycle (π0 x hx) (π0 y hy) :=
      h_cyc_iff_sc M0 hM0
    have h_sc1_iff : ∀ (x y : ℕ) (hx : x ∈ B) (hy : y ∈ B),
        khCycleIdxOfPt cTop x = khCycleIdxOfPt cTop y ↔ ψ1.SameCycle (π1 x hx) (π1 y hy) :=
      h_cyc_iff_sc M1 hM1

    have h_passive_cycs : ∀ x ∈ B, khCycleIdxOfPt cBot x ≠ i0 → khCycleIdxOfPt cBot x ≠ i2 →
        cTop.getD (khCycleIdxOfPt cTop x) [] = cBot.getD (khCycleIdxOfPt cBot x) [] := by
      intro x hx hne_i0 hne_i2
      let w := π0 x hx
      have hw_ne_sc0 : ¬ ψ0.SameCycle u0 w := by
        intro hsc
        apply hne_i0
        symm; dsimp only [i0]
        rw [h_sc0_iff a0 x ha0 hx, hπ0_a0]
        exact hsc
      have hw_ne_sc2 : ¬ ψ0.SameCycle u2 w := by
        intro hsc
        apply hne_i2
        symm; dsimp only [i2]
        rw [h_sc0_iff a2 x ha2 hx, hπ0_a2]
        exact hsc
      have h_pow_eq : ∀ n : ℕ, (ψ1 ^ n) w = (ψ0 ^ n) w := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, h_psi1_eq, Equiv.Perm.mul_apply]
            have h_sc_n1 : ψ0.SameCycle w (ψ0 ((ψ0 ^ n) w)) := by
              have : ψ0 ((ψ0 ^ n) w) = (ψ0 ^ (n + 1)) w := by rw [pow_succ', Equiv.Perm.mul_apply]
              rw [this]; exact h_sc_pow ψ0 w (n + 1)
            have hne0 : ψ0 ((ψ0 ^ n) w) ≠ u0 := fun heq => hw_ne_sc0 (heq ▸ h_sc_n1).symm
            have hne2 : ψ0 ((ψ0 ^ n) w) ≠ u2 := fun heq => hw_ne_sc2 (heq ▸ h_sc_n1).symm
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne2, pow_succ', Equiv.Perm.mul_apply]
      have h_sc_iff : ∀ z : ↥S0, ψ1.SameCycle w z ↔ ψ0.SameCycle w z := by
        intro z
        constructor
        · intro hsc1
          obtain ⟨n, _, _, hn⟩ := Equiv.Perm.SameCycle.exists_pow_eq ψ1 hsc1
          rw [h_pow_eq n] at hn; rw [← hn]; exact h_sc_pow ψ0 w n
        · intro hsc0
          obtain ⟨n, _, _, hn⟩ := Equiv.Perm.SameCycle.exists_pow_eq ψ0 hsc0
          rw [← h_pow_eq n] at hn; rw [← hn]; exact h_sc_pow ψ1 w n
      have hw_π1 : π1 x hx = w := by
        rw [h_pi1_eq x hx]
        split_ifs
        · rfl
        · have h0 : w ≠ u0 := fun h => hw_ne_sc0 (h ▸ Equiv.Perm.SameCycle.refl _ _)
          have h2 : w ≠ u2 := fun h => hw_ne_sc2 (h ▸ Equiv.Perm.SameCycle.refl _ _)
          exact Equiv.swap_apply_of_ne_of_ne h0 h2
      have hk_top_lt := (hCTop_idx x hx).1
      have hk_bot_lt := (hCBot_idx x hx).1
      apply h_strict_eq _ _ (hCTop_k _ hk_top_lt).2.1 (hCBot_k _ hk_bot_lt).2.1
      intro y
      constructor
      · intro hy_in
        have hy_B := (hCTop_k _ hk_top_lt).2.2 y hy_in
        have hj_eq : khCycleIdxOfPt cTop x = khCycleIdxOfPt cTop y :=
          ((hCTop_idx y hy_B).2.2 _ hk_top_lt).mp hy_in
        rw [h_sc1_iff x y hx hy_B, hw_π1, h_sc_iff] at hj_eq
        have hπ_eq : π0 y hy_B = π1 y hy_B := by
          rw [h_pi1_eq y hy_B]
          split_ifs
          · rfl
          · symm
            have hne0 : π0 y hy_B ≠ u0 := by
              intro h0
              have h1 : π1 y hy_B = u2 := by rw [h_pi1_eq y hy_B, if_neg ‹_›, h0, Equiv.swap_apply_left]
              exact hw_ne_sc2 (h1 ▸ hj_eq).symm
            have hne2 : π0 y hy_B ≠ u2 := by
              intro h2
              have h1 : π1 y hy_B = u0 := by rw [h_pi1_eq y hy_B, if_neg ‹_›, h2, Equiv.swap_apply_right]
              exact hw_ne_sc0 (h1 ▸ hj_eq).symm
            exact Equiv.swap_apply_of_ne_of_ne hne0 hne2
        rw [← hπ_eq, ← h_sc0_iff x y hx hy_B] at hj_eq
        rw [hj_eq]; exact (hCBot_idx y hy_B).2.1
      · intro hy_in
        have hy_B := (hCBot_k _ hk_bot_lt).2.2 y hy_in
        have hi_eq : khCycleIdxOfPt cBot x = khCycleIdxOfPt cBot y :=
          ((hCBot_idx y hy_B).2.2 _ hk_bot_lt).mp hy_in
        rw [h_sc0_iff x y hx hy_B] at hi_eq
        have hπ_eq : π1 y hy_B = π0 y hy_B := by
          rw [h_pi1_eq y hy_B]
          split_ifs
          · rfl
          · have hne0 : π0 y hy_B ≠ u0 := fun h0 => hw_ne_sc0 (h0 ▸ hi_eq).symm
            have hne2 : π0 y hy_B ≠ u2 := fun h2 => hw_ne_sc2 (h2 ▸ hi_eq).symm
            exact Equiv.swap_apply_of_ne_of_ne hne0 hne2
        rw [← hπ_eq, ← h_sc_iff, ← hw_π1, ← h_sc1_iff x y hx hy_B] at hi_eq
        rw [hi_eq]; exact (hCTop_idx y hy_B).2.1

    have h_union_orbits : ∀ z : ↥S0,
        (ψ0.SameCycle u0 z ∨ ψ0.SameCycle u2 z) ↔
        (ψ1.SameCycle u0 z ∨ ψ1.SameCycle u2 z) := by
      have h_tau_pres : ∀ (σ : Equiv.Perm ↥S0) (w : ↥S0),
          (σ.SameCycle u0 w ∨ σ.SameCycle u2 w) →
          (σ.SameCycle u0 (τ w) ∨ σ.SameCycle u2 (τ w)) := by
        intro σ w hw
        by_cases hw0 : w = u0
        · rw [hw0, Equiv.swap_apply_left]; exact Or.inr (Equiv.Perm.SameCycle.refl _ _)
        · by_cases hw2 : w = u2
          · rw [hw2, Equiv.swap_apply_right]; exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
          · rw [Equiv.swap_apply_of_ne_of_ne hw0 hw2]; exact hw
      have h_step01 : ∀ n : ℕ,
          (ψ1.SameCycle u0 ((ψ0 ^ n) u0) ∨ ψ1.SameCycle u2 ((ψ0 ^ n) u0)) ∧
          (ψ1.SameCycle u0 ((ψ0 ^ n) u2) ∨ ψ1.SameCycle u2 ((ψ0 ^ n) u2)) := by
        intro n
        induction n with
        | zero => simp [Equiv.Perm.SameCycle.refl]
        | succ n ih =>
            have h_app : ∀ w : ↥S0, (ψ1.SameCycle u0 w ∨ ψ1.SameCycle u2 w) →
                (ψ1.SameCycle u0 (ψ0 w) ∨ ψ1.SameCycle u2 (ψ0 w)) := by
              intro w hw
              rw [h_psi0_eq, Equiv.Perm.mul_apply]
              apply h_tau_pres ψ1
              exact hw.imp (fun h => Equiv.Perm.sameCycle_apply_right.mpr h)
                           (fun h => Equiv.Perm.sameCycle_apply_right.mpr h)
            rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
            exact ⟨h_app _ ih.1, h_app _ ih.2⟩
      have h_step10 : ∀ n : ℕ,
          (ψ0.SameCycle u0 ((ψ1 ^ n) u0) ∨ ψ0.SameCycle u2 ((ψ1 ^ n) u0)) ∧
          (ψ0.SameCycle u0 ((ψ1 ^ n) u2) ∨ ψ0.SameCycle u2 ((ψ1 ^ n) u2)) := by
        intro n
        induction n with
        | zero => simp [Equiv.Perm.SameCycle.refl]
        | succ n ih =>
            have h_app : ∀ w : ↥S0, (ψ0.SameCycle u0 w ∨ ψ0.SameCycle u2 w) →
                (ψ0.SameCycle u0 (ψ1 w) ∨ ψ0.SameCycle u2 (ψ1 w)) := by
              intro w hw
              rw [h_psi1_eq, Equiv.Perm.mul_apply]
              apply h_tau_pres ψ0
              exact hw.imp (fun h => Equiv.Perm.sameCycle_apply_right.mpr h)
                           (fun h => Equiv.Perm.sameCycle_apply_right.mpr h)
            rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
            exact ⟨h_app _ ih.1, h_app _ ih.2⟩
      intro z
      constructor
      · rintro (h0 | h2)
        · obtain ⟨n, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq ψ0 h0
          exact (h_step01 n).1
        · obtain ⟨n, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq ψ0 h2
          exact (h_step01 n).2
      · rintro (h0 | h2)
        · obtain ⟨n, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq ψ1 h0
          exact (h_step10 n).1
        · obtain ⟨n, _, _, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq ψ1 h2
          exact (h_step10 n).2

    have h_pi_union : ∀ (x : ℕ) (hx : x ∈ B),
        (ψ0.SameCycle u0 (π0 x hx) ∨ ψ0.SameCycle u2 (π0 x hx)) ↔
        (ψ1.SameCycle u0 (π1 x hx) ∨ ψ1.SameCycle u2 (π1 x hx)) := by
      intro x hx
      rw [← h_union_orbits (π1 x hx), h_pi1_eq x hx]
      split_ifs
      · exact Iff.rfl
      · by_cases h0 : π0 x hx = u0
        · rw [h0, Equiv.swap_apply_left]
          exact ⟨fun _ => Or.inr (Equiv.Perm.SameCycle.refl _ _),
                 fun _ => Or.inl (Equiv.Perm.SameCycle.refl _ _)⟩
        · by_cases h2 : π0 x hx = u2
          · rw [h2, Equiv.swap_apply_right]
            exact ⟨fun _ => Or.inl (Equiv.Perm.SameCycle.refl _ _),
                   fun _ => Or.inr (Equiv.Perm.SameCycle.refl _ _)⟩
          · rw [Equiv.swap_apply_of_ne_of_ne h0 h2]

    have h_merge_cyc : i0 ≠ i2 →
        j0 = j1 ∧ (∀ x : ℕ, x ∈ cTop.getD j0 [] ↔ x ∈ cBot.getD i0 [] ∨ x ∈ cBot.getD i2 []) := by
      intro hi_ne
      have hn_sc0 : ¬ ψ0.SameCycle u0 u2 := by
        intro hsc; apply hi_ne; dsimp only [i0, i2]
        rw [h_sc0_iff a0 a2 ha0 ha2, hπ0_a0, hπ0_a2]; exact hsc
      have hex_ret : ∃ n : ℕ, 0 < n ∧ (ψ0 ^ n) u0 = u0 := by
        obtain ⟨n, hn, _, heq⟩ := Equiv.Perm.SameCycle.exists_pow_eq ψ0 (Equiv.Perm.SameCycle.refl ψ0 u0)
        exact ⟨n, hn, heq⟩
      let L := Nat.find hex_ret
      obtain ⟨hL_pos, hL_eq⟩ := Nat.find_spec hex_ret
      have h_agree : ∀ t < L, (ψ1 ^ t) u0 = (ψ0 ^ t) u0 := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
            intro ht1
            rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), h_psi1_eq, Equiv.Perm.mul_apply]
            have h_p1 : ψ0 ((ψ0 ^ t) u0) = (ψ0 ^ (t + 1)) u0 := by rw [pow_succ', Equiv.Perm.mul_apply]
            rw [h_p1]
            have hne0 : (ψ0 ^ (t + 1)) u0 ≠ u0 := fun heq =>
              Nat.find_min hex_ret ht1 ⟨Nat.succ_pos t, heq⟩
            have hne2 : (ψ0 ^ (t + 1)) u0 ≠ u2 := fun heq =>
              hn_sc0 (heq ▸ h_sc_pow ψ0 u0 (t + 1))
            exact Equiv.swap_apply_of_ne_of_ne hne0 hne2
      have h_psi1_L : (ψ1 ^ L) u0 = u2 := by
        have hLm1 : L - 1 + 1 = L := Nat.sub_add_cancel hL_pos
        rw [← hLm1, pow_succ', Equiv.Perm.mul_apply, h_agree (L - 1) (by omega),
            h_psi1_eq, Equiv.Perm.mul_apply]
        have h_pL : ψ0 ((ψ0 ^ (L - 1)) u0) = (ψ0 ^ L) u0 := by
          conv_rhs => rw [← hLm1]; rw [pow_succ', Equiv.Perm.mul_apply]
        rw [h_pL, hL_eq, Equiv.swap_apply_left]
      have hsc1 : ψ1.SameCycle u0 u2 := h_psi1_L ▸ h_sc_pow ψ1 u0 L
      have hj_eq : j0 = j1 := by
        dsimp only [j0, j1]
        rw [h_sc1_iff a0 b0_arc ha0 hb0_in, hπ1_a0, hπ1_b0]; exact hsc1
      refine ⟨hj_eq, ?_⟩
      intro x
      have hj0_lt := (hCTop_idx a0 ha0).1
      have hi0_lt := (hCBot_idx a0 ha0).1
      have hi2_lt := (hCBot_idx a2 ha2).1
      by_cases hx : x ∈ B
      · rw [(hCTop_idx x hx).2.2 j0 hj0_lt, (hCBot_idx x hx).2.2 i0 hi0_lt,
            (hCBot_idx x hx).2.2 i2 hi2_lt]
        dsimp only [j0, i0, i2]
        rw [h_sc1_iff a0 x ha0 hx, hπ1_a0,
            h_sc0_iff a0 x ha0 hx, hπ0_a0,
            h_sc0_iff a2 x ha2 hx, hπ0_a2,
            h_pi_union x hx]
        exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h2 => hsc1.trans h2)⟩
      · exact ⟨fun h => False.elim (hx ((hCTop_k j0 hj0_lt).2.2 x h)),
               fun h => h.elim (fun h1 => False.elim (hx ((hCBot_k i0 hi0_lt).2.2 x h1)))
                               (fun h2 => False.elim (hx ((hCBot_k i2 hi2_lt).2.2 x h2)))⟩

    have h_split_cyc : i0 = i2 →
        j0 ≠ j1 ∧ (∀ x : ℕ, x ∈ cBot.getD i0 [] ↔ x ∈ cTop.getD j0 [] ∨ x ∈ cTop.getD j1 []) := by
      intro hi_eq
      have hsc0 : ψ0.SameCycle u0 u2 := by
        have h := hi_eq; dsimp only [i0, i2] at h
        rwa [h_sc0_iff a0 a2 ha0 ha2, hπ0_a0, hπ0_a2] at h
      have hex_u2 : ∃ n : ℕ, 0 < n ∧ (ψ0 ^ n) u0 = u2 := by
        obtain ⟨n, hn, _, heq⟩ := Equiv.Perm.SameCycle.exists_pow_eq ψ0 hsc0
        exact ⟨n, hn, heq⟩
      let K := Nat.find hex_u2
      obtain ⟨hK_pos, hK_eq⟩ := Nat.find_spec hex_u2
      let P0 (z : ↥S0) : Prop := ∃ t < K, z = (ψ0 ^ t) u0
      have hP0_u0 : P0 u0 := ⟨0, hK_pos, by simp⟩
      have hnP0_u2 : ¬ P0 u2 := by
        rintro ⟨t, htK, htu2⟩
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · simp at htu2; exact hu0_ne_u2 htu2.symm
        · exact Nat.find_min hex_u2 htK ⟨ht_pos, htu2.symm⟩
      have hP0_step : ∀ z : ↥S0, P0 z → P0 (ψ1 z) := by
        rintro z ⟨t, htK, rfl⟩
        rw [h_psi1_eq, Equiv.Perm.mul_apply]
        have h_pt1 : ψ0 ((ψ0 ^ t) u0) = (ψ0 ^ (t + 1)) u0 := by rw [pow_succ', Equiv.Perm.mul_apply]
        rw [h_pt1]
        by_cases ht1 : t + 1 < K
        · have hne2 : (ψ0 ^ (t + 1)) u0 ≠ u2 := fun heq =>
            Nat.find_min hex_u2 ht1 ⟨Nat.succ_pos t, heq⟩
          have hne0 : (ψ0 ^ (t + 1)) u0 ≠ u0 := by
            intro heq0
            have hrem_eq : (ψ0 ^ (K - (t + 1))) u0 = u2 := by
              have hadd : K - (t + 1) + (t + 1) = K := by omega
              have happ : (ψ0 ^ K) u0 = (ψ0 ^ (K - (t + 1))) ((ψ0 ^ (t + 1)) u0) := by
                conv_lhs => rw [← hadd, pow_add, Equiv.Perm.mul_apply]
              rw [heq0, hK_eq] at happ; exact happ.symm
            exact Nat.find_min hex_u2 (m := K - (t + 1)) (by omega) ⟨by omega, hrem_eq⟩
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne2]
          exact ⟨t + 1, ht1, rfl⟩
        · have htK_eq : t + 1 = K := by omega
          rw [htK_eq, hK_eq, Equiv.swap_apply_right]
          exact hP0_u0
      have hP0_pow : ∀ n : ℕ, P0 ((ψ1 ^ n) u0) := by
        intro n; induction n with
        | zero => simpa using hP0_u0
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hP0_step _ ih
      have hn_sc1 : ¬ ψ1.SameCycle u0 u2 := by
        intro hsc1
        obtain ⟨n, _, _, hn⟩ := Equiv.Perm.SameCycle.exists_pow_eq ψ1 hsc1
        exact hnP0_u2 (hn ▸ hP0_pow n)
      have hj_ne : j0 ≠ j1 := by
        intro hj; apply hn_sc1; dsimp only [j0, j1] at hj
        rwa [h_sc1_iff a0 b0_arc ha0 hb0_in, hπ1_a0, hπ1_b0] at hj
      refine ⟨hj_ne, ?_⟩
      intro x
      have hi0_lt := (hCBot_idx a0 ha0).1
      have hj0_lt := (hCTop_idx a0 ha0).1
      have hj1_lt := (hCTop_idx b0_arc hb0_in).1
      by_cases hx : x ∈ B
      · rw [(hCBot_idx x hx).2.2 i0 hi0_lt, (hCTop_idx x hx).2.2 j0 hj0_lt,
            (hCTop_idx x hx).2.2 j1 hj1_lt]
        dsimp only [i0, j0, j1]
        rw [h_sc0_iff a0 x ha0 hx, hπ0_a0,
            h_sc1_iff a0 x ha0 hx, hπ1_a0,
            h_sc1_iff b0_arc x hb0_in hx, hπ1_b0,
            ← h_pi_union x hx]
        exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h2 => hsc0.trans h2)⟩
      · exact ⟨fun h => False.elim (hx ((hCBot_k i0 hi0_lt).2.2 x h)),
               fun h => h.elim (fun h1 => False.elim (hx ((hCTop_k j0 hj0_lt).2.2 x h1)))
                               (fun h2 => False.elim (hx ((hCTop_k j1 hj1_lt).2.2 x h2)))⟩

    have h0_lt_cA : 0 < 1 <<< cA.length := by rw [h_shift_pow]; exact Nat.two_pow_pos _
    have h_map_eq : closedPairMap M0 M1 MFix cobIdQ b0 b1 =
        evalTr (khClosedPairBlock M0 0 M1 MFix) b0 b1 :=
      h_closedPair_single M0 M1 MFix 0 b0 b1 h0_lt_cA
    have h_block_inst := h_block_g0 M0 M1 MFix 0 b0 b1 hB_ne hM0 hM1 hMFix hb0 hb1
    change (let R_cp (u v : ℕ) : Prop :=
        khPartner M0 u = v ∨ khPartner M1 u = v ∨ khPartner MFix u = v
      ∃ (roots : List ℕ) (find : ℕ → ℕ) (repV : ℕ → ℕ),
        roots.Nodup ∧
        (∀ r ∈ roots, repV r ∈ B ∧ find (khCycleIdxOfPt cA (repV r)) = r) ∧
        (∀ x ∈ B, find (khCycleIdxOfPt cA x) ∈ roots) ∧
        (∀ x ∈ B, ∀ y ∈ B, find (khCycleIdxOfPt cA x) = find (khCycleIdxOfPt cA y) ↔
          Relation.EqvGen R_cp x y) ∧
        (∀ i < cA.length, ∀ x ∈ cA.getD i [], find i = find (khCycleIdxOfPt cA x)) ∧
        (∀ i < cBot.length, ∀ x ∈ cBot.getD i [],
          find (cA.length + MFix.length + i) = find (khCycleIdxOfPt cA x)) ∧
        (∀ j < cTop.length, ∀ x ∈ cTop.getD j [],
          find (cA.length + MFix.length + cBot.length + j) = find (khCycleIdxOfPt cA x)) ∧
        (let CapA (r : ℕ) := (Finset.range cA.length).filter (fun i => find i = r)
         let CapBot (r : ℕ) := (Finset.range cBot.length).filter
           (fun i => find (cA.length + MFix.length + i) = r)
         let CupTop (r : ℕ) := (Finset.range cTop.length).filter
           (fun j => find (cA.length + MFix.length + cBot.length + j) = r)
         let B_pos (r : ℕ) := B.toFinset.filter
           (fun x => col x = true ∧ find (khCycleIdxOfPt cA x) = r)
         (∀ r ∈ roots,
           (CapA r).card + (CapBot r).card + (CupTop r).card = (B_pos r).card + 2) →
         evalTr (khClosedPairBlock M0 0 M1 MFix) b0 b1 =
           if ∀ r ∈ roots,
              ((CapA r).filter (fun i => khTestBit 0 i = true)).card +
              ((CapBot r).filter (fun i => khTestBit b0 i = false)).card +
              ((CupTop r).filter (fun j => khTestBit b1 j = true)).card = 1
           then 1 else 0)) at h_block_inst
    obtain ⟨roots, find, repV, h_roots_nd, h_repV, h_find_in, h_find_iff,
      h_find_cA, h_find_cBot, h_find_cTop, h_eval_g0⟩ := h_block_inst

    let fA (x : ℕ) := khCycleIdxOfPt cA x
    let r_star := find (fA a0)
    have hr_star_in : r_star ∈ roots := h_find_in a0 ha0

    have h_headD_mem : ∀ cs : List ℕ, 1 ≤ cs.length → cs.headD 0 ∈ cs := by
      intro cs hlen; cases cs with | nil => simp at hlen | cons _ _ => exact List.mem_cons_self

    have h_lift_bot : ∀ u v : ℕ,
        Relation.EqvGen (fun a b => khPartner M0 a = b ∨ khPartner MFix a = b) u v →
        Relation.EqvGen (fun a b => khPartner M0 a = b ∨ khPartner M1 a = b ∨ khPartner MFix a = b) u v := by
      intro u v h
      induction h with
      | rel c d hcd =>
          rcases hcd with h1 | h2
          · exact Relation.EqvGen.rel _ _ (Or.inl h1)
          · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr h2))
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

    have h_rstar_iff : ∀ x ∈ B,
        find (fA x) = r_star ↔ (khCycleIdxOfPt cBot x = i0 ∨ khCycleIdxOfPt cBot x = i2) := by
      let C_star (u : ℕ) : Prop := khCycleIdxOfPt cBot u = i0 ∨ khCycleIdxOfPt cBot u = i2
      have h_act_in_C : ∀ u ∈ actL, C_star u := by
        simp only [actL, List.mem_cons, List.not_mem_nil, or_false]
        rintro u (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inl ((hCBot_eqv b0_arc hb0_in a0 ha0).mpr (Relation.EqvGen.rel _ _ (Or.inl hM0_b0)))
        · exact Or.inr rfl
        · exact Or.inr ((hCBot_eqv b2_arc hb2_in a2 ha2).mpr (Relation.EqvGen.rel _ _ (Or.inl hM0_b2)))
      have h_C_step : ∀ u ∈ B, ∀ v : ℕ,
          (khPartner M0 u = v ∨ khPartner M1 u = v ∨ khPartner MFix u = v) →
          C_star u → C_star v := by
        intro u hu v huv hCu
        rcases huv with rfl | rfl | rfl
        · have hv := (hPartner_mem M0 hM0 u).mpr hu
          have heq : khCycleIdxOfPt cBot (khPartner M0 u) = khCycleIdxOfPt cBot u :=
            ((hCBot_eqv u hu _ hv).mpr (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm
          dsimp only [C_star] at hCu ⊢; rwa [heq]
        · by_cases hu_act : u ∈ actL
          · exact h_act_in_C _ ((h_act_M1 u).mp hu_act)
          · rw [hM1_out u hu hu_act]
            have hv := (hPartner_mem M0 hM0 u).mpr hu
            have heq : khCycleIdxOfPt cBot (khPartner M0 u) = khCycleIdxOfPt cBot u :=
              ((hCBot_eqv u hu _ hv).mpr (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm
            dsimp only [C_star] at hCu ⊢; rwa [heq]
        · have hv := (hPartner_mem MFix hMFix u).mpr hu
          have heq : khCycleIdxOfPt cBot (khPartner MFix u) = khCycleIdxOfPt cBot u :=
            ((hCBot_eqv u hu _ hv).mpr (Relation.EqvGen.rel _ _ (Or.inr rfl))).symm
          dsimp only [C_star] at hCu ⊢; rwa [heq]
      intro x hx
      dsimp only [r_star]
      rw [eq_comm, h_find_iff a0 ha0 x hx]
      constructor
      · intro heqv
        have h_ind : ∀ u v : ℕ,
            Relation.EqvGen (fun a b => khPartner M0 a = b ∨ khPartner M1 a = b ∨ khPartner MFix a = b) u v →
            (u ∈ B ↔ v ∈ B) ∧ ((u ∈ B ∧ C_star u) ↔ (v ∈ B ∧ C_star v)) := by
          intro u v huv
          induction huv with
          | rel c d hcd =>
              have hmem : c ∈ B ↔ d ∈ B := by
                rcases hcd with rfl | rfl | rfl
                · exact (hPartner_mem M0 hM0 c).symm
                · exact (hPartner_mem M1 hM1 c).symm
                · exact (hPartner_mem MFix hMFix c).symm
              have hsym : khPartner M0 d = c ∨ khPartner M1 d = c ∨ khPartner MFix d = c := by
                rcases hcd with rfl | rfl | rfl
                · exact Or.inl (hPartner_inv M0 hM0 c)
                · exact Or.inr (Or.inl (hPartner_inv M1 hM1 c))
                · exact Or.inr (Or.inr (hPartner_inv MFix hMFix c))
              exact ⟨hmem, ⟨fun ⟨hc, hCc⟩ => ⟨hmem.mp hc, h_C_step c hc d hcd hCc⟩,
                            fun ⟨hd, hCd⟩ => ⟨hmem.mpr hd, h_C_step d hd c hsym hCd⟩⟩⟩
          | refl _ => exact ⟨Iff.rfl, Iff.rfl⟩
          | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
          | trans _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩
        exact ((h_ind a0 x heqv).2.mp ⟨ha0, Or.inl rfl⟩).2
      · rintro (hx0 | hx2)
        · exact h_lift_bot a0 x ((hCBot_eqv a0 ha0 x hx).mp hx0.symm)
        · exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ (Or.inr (Or.inl hM1_a0)))
            (h_lift_bot a2 x ((hCBot_eqv a2 ha2 x hx).mp hx2.symm))

    have h_pass_iff : ∀ x ∈ B, find (fA x) ≠ r_star → ∀ y ∈ B,
        find (fA x) = find (fA y) ↔ khCycleIdxOfPt cBot x = khCycleIdxOfPt cBot y := by
      intro x hx hne_r y hy
      rw [h_find_iff x hx y hy, hCBot_eqv x hx y hy]
      constructor
      · intro heqv
        have h_ind : ∀ u v : ℕ,
            Relation.EqvGen (fun a b => khPartner M0 a = b ∨ khPartner M1 a = b ∨ khPartner MFix a = b) u v →
            (u ∈ B ↔ v ∈ B) ∧
            ((u ∈ B ∧ find (fA u) ≠ r_star ∧ Relation.EqvGen (fun a b => khPartner M0 a = b ∨ khPartner MFix a = b) x u) ↔
             (v ∈ B ∧ find (fA v) ≠ r_star ∧ Relation.EqvGen (fun a b => khPartner M0 a = b ∨ khPartner MFix a = b) x v)) := by
          intro u v huv
          induction huv with
          | rel c d hcd =>
              have hmem : c ∈ B ↔ d ∈ B := by
                rcases hcd with rfl | rfl | rfl
                · exact (hPartner_mem M0 hM0 c).symm
                · exact (hPartner_mem M1 hM1 c).symm
                · exact (hPartner_mem MFix hMFix c).symm
              have hf_eq : c ∈ B → find (fA c) = find (fA d) := fun hc =>
                (h_find_iff c hc d (hmem.mp hc)).mpr (Relation.EqvGen.rel _ _ hcd)
              have h_step_cd : ∀ p q : ℕ,
                  (khPartner M0 p = q ∨ khPartner M1 p = q ∨ khPartner MFix p = q) →
                  p ∈ B → find (fA p) ≠ r_star →
                  Relation.EqvGen (fun a b => khPartner M0 a = b ∨ khPartner MFix a = b) p q := by
                intro p q hpq hp hfp
                rcases hpq with rfl | rfl | rfl
                · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                · have hp_out : p ∉ actL := by
                    intro hp_in
                    apply hfp
                    have hk_eq := (h_cA_act p hp).mpr hp_in
                    dsimp only [fA, r_star]
                    rw [hk_eq]
                  rw [hM1_out p hp hp_out]
                  exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
              have hsym : khPartner M0 d = c ∨ khPartner M1 d = c ∨ khPartner MFix d = c := by
                rcases hcd with rfl | rfl | rfl
                · exact Or.inl (hPartner_inv M0 hM0 c)
                · exact Or.inr (Or.inl (hPartner_inv M1 hM1 c))
                · exact Or.inr (Or.inr (hPartner_inv MFix hMFix c))
              exact ⟨hmem,
                ⟨fun ⟨hc, hfc, hxc⟩ => ⟨hmem.mp hc, hf_eq hc ▸ hfc,
                   Relation.EqvGen.trans _ _ _ hxc (h_step_cd c d hcd hc hfc)⟩,
                 fun ⟨hd, hfd, hxd⟩ => ⟨hmem.mpr hd, (hf_eq (hmem.mpr hd)).symm ▸ hfd,
                   Relation.EqvGen.trans _ _ _ hxd (h_step_cd d c hsym hd hfd)⟩⟩⟩
          | refl _ => exact ⟨Iff.rfl, Iff.rfl⟩
          | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
          | trans _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩
        exact ((h_ind x y heqv).2.mp ⟨hx, hne_r, Relation.EqvGen.refl x⟩).2.2
      · exact h_lift_bot x y

    let CapA (r : ℕ) := (Finset.range cA.length).filter (fun i => find i = r)
    let CapBot (r : ℕ) := (Finset.range cBot.length).filter (fun i => find (cA.length + MFix.length + i) = r)
    let CupTop (r : ℕ) := (Finset.range cTop.length).filter
      (fun j => find (cA.length + MFix.length + cBot.length + j) = r)
    let B_pos (r : ℕ) := B.toFinset.filter (fun x => col x = true ∧ find (fA x) = r)

    have h_pass_caps : ∀ r ∈ roots, r ≠ r_star →
        let i := khCycleIdxOfPt cBot (repV r)
        let j := khCycleIdxOfPt cTop ((cBot.getD i []).headD 0)
        i ≠ i0 ∧ i ≠ i2 ∧ CapBot r = {i} ∧ CupTop r = {j} ∧ (CapA r).card = (B_pos r).card := by
      intro r hr hr_ne i j
      obtain ⟨hr_B, hrf⟩ := h_repV r hr
      have hrf_ne : find (fA (repV r)) ≠ r_star := by rw [hrf]; exact hr_ne
      have hi_ne_or : ¬ (i = i0 ∨ i = i2) := mt (h_rstar_iff _ hr_B).mpr hrf_ne
      have hi_ne0 : i ≠ i0 := fun h => hi_ne_or (Or.inl h)
      have hi_ne2 : i ≠ i2 := fun h => hi_ne_or (Or.inr h)
      have hi_lt : i < cBot.length := (hCBot_idx _ hr_B).1
      have h_hi_mem : (cBot.getD i []).headD 0 ∈ cBot.getD i [] := h_headD_mem _ (hCBot_k i hi_lt).1
      have h_hi_B : (cBot.getD i []).headD 0 ∈ B := (hCBot_k i hi_lt).2.2 _ h_hi_mem
      have h_hi_cBot : khCycleIdxOfPt cBot ((cBot.getD i []).headD 0) = i :=
        (((hCBot_idx _ h_hi_B).2.2 i hi_lt).mp h_hi_mem).symm
      have h_bot_eq : CapBot r = {i} := by
        ext i'
        simp only [CapBot, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hi', hfi'⟩
          have hm := h_headD_mem _ (hCBot_k i' hi').1
          have hm_B := (hCBot_k i' hi').2.2 _ hm
          have hf_eq : find (fA (repV r)) = find (fA ((cBot.getD i' []).headD 0)) :=
            hrf.trans (hfi'.symm.trans (h_find_cBot i' hi' _ hm))
          have hi_eq := (h_pass_iff _ hr_B hrf_ne _ hm_B).mp hf_eq
          have hi'_idx := ((hCBot_idx _ hm_B).2.2 i' hi').mp hm
          omega
        · rintro rfl
          exact ⟨hi_lt, (h_find_cBot i hi_lt _ (hCBot_idx _ hr_B).2.1).trans hrf⟩
      have h_top_eq : CupTop r = {j} := by
        ext j'
        simp only [CupTop, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hj', hfj'⟩
          have hm := h_headD_mem _ (hCTop_k j' hj').1
          have hm_B := (hCTop_k j' hj').2.2 _ hm
          have hf_eq : find (fA (repV r)) = find (fA ((cTop.getD j' []).headD 0)) :=
            hrf.trans (hfj'.symm.trans (h_find_cTop j' hj' _ hm))
          have hcBot_y : khCycleIdxOfPt cBot ((cTop.getD j' []).headD 0) = i :=
            ((h_pass_iff _ hr_B hrf_ne _ hm_B).mp hf_eq).symm
          have hj'_idx : khCycleIdxOfPt cTop ((cTop.getD j' []).headD 0) = j' :=
            (((hCTop_idx _ hm_B).2.2 j' hj').mp hm).symm
          have h_cyc_eq := h_passive_cycs _ hm_B (hcBot_y ▸ hi_ne0) (hcBot_y ▸ hi_ne2)
          rw [hj'_idx, hcBot_y] at h_cyc_eq
          have h_hi_in_j' : (cBot.getD i []).headD 0 ∈ cTop.getD j' [] := h_cyc_eq.symm ▸ h_hi_mem
          exact ((hCTop_idx _ h_hi_B).2.2 j' hj').mp h_hi_in_j'
        · rintro rfl
          have hj_lt : j < cTop.length := (hCTop_idx _ h_hi_B).1
          have hm_j := (hCTop_idx _ h_hi_B).2.1
          have hf_hi : find (fA ((cBot.getD i []).headD 0)) = r := by
            rw [← hrf]; symm
            exact (h_pass_iff _ hr_B hrf_ne _ h_hi_B).mpr h_hi_cBot.symm
          exact ⟨hj_lt, (h_find_cTop j hj_lt _ hm_j).trans hf_hi⟩
      have h_capA : (CapA r).card = (B_pos r).card := by
        symm
        apply Finset.card_bij (fun x _ => fA x)
        · intro x hx
          obtain ⟨hxB, _, hxf⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hCA_idx x (List.mem_toFinset.mp hxB)).1, hxf⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          obtain ⟨hx₁B, hc₁, hxf₁⟩ := Finset.mem_filter.mp hx₁
          obtain ⟨hx₂B, hc₂, _⟩ := Finset.mem_filter.mp hx₂
          have hx₁_in := List.mem_toFinset.mp hx₁B
          have hx₂_in := List.mem_toFinset.mp hx₂B
          have hx₁_out : x₁ ∉ actL := by
            intro hin
            have hk_eq := (h_cA_act x₁ hx₁_in).mpr hin
            apply hr_ne; rw [← hxf₁]; dsimp only [fA, r_star]; rw [hk_eq]
          rcases (h_cA_pass x₁ hx₁_in hx₁_out x₂ hx₂_in).mp heq with h | h
          · exact h.symm
          · exfalso
            have hcol := hPartner_col M0 hM0 x₁ hx₁_in
            rw [← h, hc₁, hc₂] at hcol; simp at hcol
        · intro t ht
          obtain ⟨ht_r, htf⟩ := Finset.mem_filter.mp ht
          have ht_lt := Finset.mem_range.mp ht_r
          have hm := h_headD_mem _ (hCA_k t ht_lt).1
          have hm_B := (hCA_k t ht_lt).2.2 _ hm
          have ht_eq := ((hCA_idx _ hm_B).2.2 t ht_lt).mp hm
          let z := (cA.getD t []).headD 0
          let x := if col z then z else khPartner M0 z
          have hx_B : x ∈ B := by
            dsimp [x]; split_ifs; exact hm_B; exact (hPartner_mem M0 hM0 z).mpr hm_B
          have hx_col : col x = true := by
            dsimp [x]; cases hcz : col z
            · simp [hcz, hPartner_col M0 hM0 z hm_B]
            · simp [hcz]
          have hx_idx : fA x = t := by
            rw [ht_eq]; symm
            apply (hCA_eqv z hm_B x hx_B).mpr
            dsimp [x]; split_ifs
            · exact Relation.EqvGen.refl z
            · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
          refine ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx_B, hx_col, ?_⟩, hx_idx⟩
          rw [hx_idx, htf]
      exact ⟨hi_ne0, hi_ne2, h_bot_eq, h_top_eq, h_capA⟩

    have h_act_capA : (CapA r_star).card + 1 = (B_pos r_star).card := by
      let p1 : ℕ := if col a0 then a0 else b0_arc
      let p2 : ℕ := if col a0 then b2_arc else a2
      have hp1_B : p1 ∈ B := by dsimp [p1]; split_ifs; exact ha0; exact hb0_in
      have hp2_B : p2 ∈ B := by dsimp [p2]; split_ifs; exact hb2_in; exact ha2
      have hp1_col : col p1 = true := by
        dsimp [p1]; cases hc : col a0 <;> simp [hc, hcol_b0]
      have hp2_col : col p2 = true := by
        dsimp [p2]; cases hc : col a0 <;> simp [hc, hcol_a2, hcol_b2]
      have hp1_act : p1 ∈ actL := by dsimp [p1, actL]; split_ifs <;> simp
      have hp2_act : p2 ∈ actL := by dsimp [p2, actL]; split_ifs <;> simp
      have hp1_ne_p2 : p1 ≠ p2 := by
        dsimp [p1, p2]
        cases col a0
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ha2_ne_b0.symm
        · simp only [↓reduceIte]; exact ha0_ne_b2
      have hp1_fA : fA p1 = kAct := (h_cA_act p1 hp1_B).mpr hp1_act
      have hp2_fA : fA p2 = kAct := (h_cA_act p2 hp2_B).mpr hp2_act
      have hp1_pos : p1 ∈ B_pos r_star :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp1_B, hp1_col, by rw [hp1_fA]⟩
      have hp2_pos : p2 ∈ B_pos r_star :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp2_B, hp2_col, by rw [hp2_fA]⟩
      have h_bij : ((B_pos r_star).erase p2).card = (CapA r_star).card := by
        apply Finset.card_bij (fun x _ => fA x)
        · intro x hx
          obtain ⟨_, hx_pos⟩ := Finset.mem_erase.mp hx
          obtain ⟨hxB, _, hxf⟩ := Finset.mem_filter.mp hx_pos
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hCA_idx x (List.mem_toFinset.mp hxB)).1, hxf⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          obtain ⟨hne₁, hx₁_pos⟩ := Finset.mem_erase.mp hx₁
          obtain ⟨hne₂, hx₂_pos⟩ := Finset.mem_erase.mp hx₂
          obtain ⟨hx₁B, hc₁, _⟩ := Finset.mem_filter.mp hx₁_pos
          obtain ⟨hx₂B, hc₂, _⟩ := Finset.mem_filter.mp hx₂_pos
          have hx₁_in := List.mem_toFinset.mp hx₁B
          have hx₂_in := List.mem_toFinset.mp hx₂B
          by_cases hx₁_act : x₁ ∈ actL
          · have hk1 : fA x₁ = kAct := (h_cA_act x₁ hx₁_in).mpr hx₁_act
            have hx₂_act : x₂ ∈ actL := (h_cA_act x₂ hx₂_in).mp (heq.symm.trans hk1)
            have h_act_pos : ∀ u ∈ actL, col u = true → u ≠ p2 → u = p1 := by
              simp only [actL, List.mem_cons, List.not_mem_nil, or_false]
              rintro u (rfl | rfl | rfl | rfl) hcu hne
              · dsimp [p1]; simp [hcu]
              · have hca0 : col a0 = false := by
                  rw [hcol_b0] at hcu; revert hcu; cases col a0 <;> decide
                dsimp [p1]; simp [hca0]
              · have hca0 : col a0 = false := by
                  rw [hcol_a2] at hcu; revert hcu; cases col a0 <;> decide
                exfalso; apply hne; dsimp [p2]; simp [hca0]
              · have hca0 : col a0 = true := by rw [hcol_b2] at hcu; exact hcu
                exfalso; apply hne; dsimp [p2]; simp [hca0]
            rw [h_act_pos x₁ hx₁_act hc₁ hne₁, h_act_pos x₂ hx₂_act hc₂ hne₂]
          · rcases (h_cA_pass x₁ hx₁_in hx₁_act x₂ hx₂_in).mp heq with h | h
            · exact h.symm
            · exfalso
              have hcol := hPartner_col M0 hM0 x₁ hx₁_in
              rw [← h, hc₁, hc₂] at hcol; simp at hcol
        · intro t ht
          obtain ⟨ht_r, htf⟩ := Finset.mem_filter.mp ht
          have ht_lt := Finset.mem_range.mp ht_r
          by_cases ht_act : t = kAct
          · exact ⟨p1, Finset.mem_erase.mpr ⟨hp1_ne_p2, hp1_pos⟩, hp1_fA.trans ht_act.symm⟩
          · have hm := h_headD_mem _ (hCA_k t ht_lt).1
            have hm_B := (hCA_k t ht_lt).2.2 _ hm
            have ht_eq := ((hCA_idx _ hm_B).2.2 t ht_lt).mp hm
            let z := (cA.getD t []).headD 0
            let x := if col z then z else khPartner M0 z
            have hx_B : x ∈ B := by
              dsimp [x]; split_ifs; exact hm_B; exact (hPartner_mem M0 hM0 z).mpr hm_B
            have hx_col : col x = true := by
              dsimp [x]; cases hcz : col z
              · simp [hcz, hPartner_col M0 hM0 z hm_B]
              · simp [hcz]
            have hx_idx : fA x = t := by
              rw [ht_eq]; symm
              apply (hCA_eqv z hm_B x hx_B).mpr
              dsimp [x]; split_ifs
              · exact Relation.EqvGen.refl z
              · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
            have hx_ne_p2 : x ≠ p2 := fun heq => ht_act (hx_idx.symm.trans (heq ▸ hp2_fA))
            refine ⟨x, Finset.mem_erase.mpr ⟨hx_ne_p2,
              Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx_B, hx_col, ?_⟩⟩, hx_idx⟩
            rw [hx_idx, htf]
      rw [← h_bij, Finset.card_erase_add_one hp2_pos]

    have h_beq_f : ∀ a b : ℕ, a ≠ b → Nat.beq a b = false :=
      fun a b h => Bool.eq_false_iff.mpr (fun hb => h (Nat.eq_of_beq_eq_true hb))

    have h_dots_zero : ∀ r : ℕ, ((CapA r).filter (fun i => khTestBit 0 i = true)).card = 0 := by
      intro r
      have htb0 : ∀ i : ℕ, khTestBit 0 i = false := by
        intro i; unfold khTestBit; rw [Nat.zero_shiftRight]; rfl
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; simp [htb0]

    have h_passiveOk_iff :
        (∀ r ∈ roots, r ≠ r_star →
          ((CapA r).filter (fun i => khTestBit 0 i = true)).card +
          ((CapBot r).filter (fun i => khTestBit b0 i = false)).card +
          ((CupTop r).filter (fun j => khTestBit b1 j = true)).card = 1) ↔
        passiveOk = true := by
      dsimp only [passiveOk]
      rw [List.all_eq_true]
      constructor
      · intro h_pass i hi_r
        have hi_lt := List.mem_range.mp hi_r
        by_cases hi0 : i = i0
        · subst hi0; simp
        · by_cases hi2 : i = i2
          · subst hi2; simp
          · have hm := h_headD_mem _ (hCBot_k i hi_lt).1
            have hm_B := (hCBot_k i hi_lt).2.2 _ hm
            have hi_idx : khCycleIdxOfPt cBot ((cBot.getD i []).headD 0) = i :=
              (((hCBot_idx _ hm_B).2.2 i hi_lt).mp hm).symm
            let r := find (fA ((cBot.getD i []).headD 0))
            have hr_in : r ∈ roots := h_find_in _ hm_B
            have hr_ne : r ≠ r_star := by
              intro heq
              rcases (h_rstar_iff _ hm_B).mp heq with h0 | h2
              · exact hi0 (hi_idx.symm.trans h0)
              · exact hi2 (hi_idx.symm.trans h2)
            obtain ⟨hr_B, hrf⟩ := h_repV r hr_in
            have hi_rep : khCycleIdxOfPt cBot (repV r) = i := by
              have := (h_pass_iff _ hm_B hr_ne _ hr_B).mp hrf.symm
              exact this.symm.trans hi_idx
            obtain ⟨_, _, hbot_r, htop_r, _⟩ := h_pass_caps r hr_in hr_ne
            rw [hi_rep] at hbot_r htop_r
            have h1 := h_pass r hr_in hr_ne
            rw [h_dots_zero, zero_add, hbot_r, htop_r] at h1
            let j := khCycleIdxOfPt cTop ((cBot.getD i []).headD 0)
            have hb_iff : (((({i} : Finset ℕ).filter (fun idx => khTestBit b0 idx = false)).card +
                (({j} : Finset ℕ).filter (fun idx => khTestBit b1 idx = true)).card) = 1) ↔
                Bool.beq (khTestBit b1 j) (khTestBit b0 i) = true := by
              cases htb0 : khTestBit b0 i <;> cases htb1 : khTestBit b1 j <;>
                simp [Finset.filter_singleton, htb0, htb1] <;> decide
            have hbeq : Bool.beq (khTestBit b1 j) (khTestBit b0 i) = true := hb_iff.mp h1
            rw [h_beq_f i i0 hi0, h_beq_f i i2 hi2, Bool.false_or, Bool.false_or]
            exact hbeq
      · intro hall r hr hr_ne
        obtain ⟨hi_ne0, hi_ne2, hbot_r, htop_r, _⟩ := h_pass_caps r hr hr_ne
        let i := khCycleIdxOfPt cBot (repV r)
        let j := khCycleIdxOfPt cTop ((cBot.getD i []).headD 0)
        have hi_lt : i < cBot.length := (hCBot_idx _ (h_repV r hr).1).1
        have hi_all := hall i (List.mem_range.mpr hi_lt)
        have hb0_f : Nat.beq i i0 = false := h_beq_f i i0 hi_ne0
        have hb2_f : Nat.beq i i2 = false := h_beq_f i i2 hi_ne2
        rw [hb0_f, hb2_f, Bool.false_or, Bool.false_or] at hi_all
        rw [h_dots_zero, zero_add, hbot_r, htop_r]
        have hb_iff : (((({i} : Finset ℕ).filter (fun idx => khTestBit b0 idx = false)).card +
            (({j} : Finset ℕ).filter (fun idx => khTestBit b1 idx = true)).card) = 1) ↔
            Bool.beq (khTestBit b1 j) (khTestBit b0 i) = true := by
          cases htb0 : khTestBit b0 i <;> cases htb1 : khTestBit b1 j <;>
            simp [Finset.filter_singleton, htb0, htb1] <;> decide
        exact hb_iff.mpr hi_all

    refine ⟨h_passive_cycs, ?_, ?_⟩
    · intro hi_ne
      obtain ⟨hj_eq, h_union_mem⟩ := h_merge_cyc hi_ne
      refine ⟨hj_eq, h_union_mem, ?_⟩
      have hbot_star : CapBot r_star = {i0, i2} := by
        ext i
        simp only [CapBot, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hfi⟩
          have hm := h_headD_mem _ (hCBot_k i hi).1
          have hm_B := (hCBot_k i hi).2.2 _ hm
          have hf_y : find (fA ((cBot.getD i []).headD 0)) = r_star :=
            (h_find_cBot i hi _ hm).symm.trans hfi
          have hi_idx : khCycleIdxOfPt cBot ((cBot.getD i []).headD 0) = i :=
            (((hCBot_idx _ hm_B).2.2 i hi).mp hm).symm
          rcases (h_rstar_iff _ hm_B).mp hf_y with h0 | h2
          · exact Or.inl (hi_idx.symm.trans h0)
          · exact Or.inr (hi_idx.symm.trans h2)
        · rintro (rfl | rfl)
          · exact ⟨(hCBot_idx a0 ha0).1, h_find_cBot _ (hCBot_idx a0 ha0).1 a0 (hCBot_idx a0 ha0).2.1⟩
          · have hf_a2 : find (fA a2) = r_star := (h_rstar_iff a2 ha2).mpr (Or.inr rfl)
            exact ⟨(hCBot_idx a2 ha2).1,
              (h_find_cBot _ (hCBot_idx a2 ha2).1 a2 (hCBot_idx a2 ha2).2.1).trans hf_a2⟩
      have htop_star : CupTop r_star = {j0} := by
        ext j
        simp only [CupTop, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, hfj⟩
          have hm := h_headD_mem _ (hCTop_k j hj).1
          have hm_B := (hCTop_k j hj).2.2 _ hm
          have hf_y : find (fA ((cTop.getD j []).headD 0)) = r_star :=
            (h_find_cTop j hj _ hm).symm.trans hfj
          have hy_bot : (cTop.getD j []).headD 0 ∈ cBot.getD i0 [] ∨
              (cTop.getD j []).headD 0 ∈ cBot.getD i2 [] := by
            rcases (h_rstar_iff _ hm_B).mp hf_y with h0 | h2
            · exact Or.inl (h0 ▸ (hCBot_idx _ hm_B).2.1)
            · exact Or.inr (h2 ▸ (hCBot_idx _ hm_B).2.1)
          have hy_j0 := (h_union_mem _).mpr hy_bot
          have hj_idx := ((hCTop_idx _ hm_B).2.2 j hj).mp hm
          have hj0_idx := ((hCTop_idx _ hm_B).2.2 j0 (hCTop_idx a0 ha0).1).mp hy_j0
          omega
        · rintro rfl
          exact ⟨(hCTop_idx a0 ha0).1, h_find_cTop _ (hCTop_idx a0 ha0).1 a0 (hCTop_idx a0 ha0).2.1⟩
      have h_euler : ∀ r ∈ roots, (CapA r).card + (CapBot r).card + (CupTop r).card = (B_pos r).card + 2 := by
        intro r hr
        by_cases hrr : r = r_star
        · subst hrr
          rw [hbot_star, htop_star, Finset.card_pair hi_ne, Finset.card_singleton]
          omega
        · obtain ⟨_, _, hb, ht, ha⟩ := h_pass_caps r hr hrr
          rw [ha, hb, ht, Finset.card_singleton, Finset.card_singleton]
      rw [h_map_eq, h_eval_g0 h_euler]
      have h_star_cond :
          (((CapA r_star).filter (fun i => khTestBit 0 i = true)).card +
           ((CapBot r_star).filter (fun i => khTestBit b0 i = false)).card +
           ((CupTop r_star).filter (fun j => khTestBit b1 j = true)).card = 1) ↔
          ((khTestBit b0 i0 || khTestBit b0 i2) &&
           Bool.beq (khTestBit b1 j0) (khTestBit b0 i0 && khTestBit b0 i2)) = true := by
        rw [h_dots_zero, zero_add, hbot_star, htop_star]
        have h_pair_card : (({i0, i2} : Finset ℕ).filter (fun i => khTestBit b0 i = false)).card =
            (if khTestBit b0 i0 then 0 else 1) + (if khTestBit b0 i2 then 0 else 1) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          cases h0 : khTestBit b0 i0 <;> cases h2 : khTestBit b0 i2 <;>
            simp [h0, h2, Finset.card_pair hi_ne]
        have h_sing_card : (({j0} : Finset ℕ).filter (fun j => khTestBit b1 j = true)).card =
            if khTestBit b1 j0 then 1 else 0 := by
          cases h1 : khTestBit b1 j0 <;> simp [Finset.filter_singleton, h1]
        rw [h_pair_card, h_sing_card]
        cases khTestBit b0 i0 <;> cases khTestBit b0 i2 <;> cases khTestBit b1 j0 <;> decide
      have h_tot_iff :
          (∀ r ∈ roots,
            ((CapA r).filter (fun i => khTestBit 0 i = true)).card +
            ((CapBot r).filter (fun i => khTestBit b0 i = false)).card +
            ((CupTop r).filter (fun j => khTestBit b1 j = true)).card = 1) ↔
          (passiveOk && (khTestBit b0 i0 || khTestBit b0 i2) &&
           Bool.beq (khTestBit b1 j0) (khTestBit b0 i0 && khTestBit b0 i2)) = true := by
        have h_split : (∀ r ∈ roots,
            ((CapA r).filter (fun i => khTestBit 0 i = true)).card +
            ((CapBot r).filter (fun i => khTestBit b0 i = false)).card +
            ((CupTop r).filter (fun j => khTestBit b1 j = true)).card = 1) ↔
          (∀ r ∈ roots, r ≠ r_star →
            ((CapA r).filter (fun i => khTestBit 0 i = true)).card +
            ((CapBot r).filter (fun i => khTestBit b0 i = false)).card +
            ((CupTop r).filter (fun j => khTestBit b1 j = true)).card = 1) ∧
          (((CapA r_star).filter (fun i => khTestBit 0 i = true)).card +
           ((CapBot r_star).filter (fun i => khTestBit b0 i = false)).card +
           ((CupTop r_star).filter (fun j => khTestBit b1 j = true)).card = 1) :=
          ⟨fun h => ⟨fun r hr _ => h r hr, h r_star hr_star_in⟩,
           fun ⟨hp, hs⟩ r hr => if hrr : r = r_star then hrr ▸ hs else hp r hr hrr⟩
        rw [h_split, h_passiveOk_iff, h_star_cond]
        simp only [Bool.and_eq_true, and_assoc]
      by_cases hR : (passiveOk && (khTestBit b0 i0 || khTestBit b0 i2) &&
           Bool.beq (khTestBit b1 j0) (khTestBit b0 i0 && khTestBit b0 i2)) = true
      · rw [if_pos (h_tot_iff.mpr hR), if_pos hR]
      · rw [if_neg (mt h_tot_iff.mp hR), if_neg hR]

    · intro hi_eq
      obtain ⟨hj_ne, h_union_mem⟩ := h_split_cyc hi_eq
      refine ⟨hj_ne, h_union_mem, ?_⟩
      have hbot_star : CapBot r_star = {i0} := by
        ext i
        simp only [CapBot, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hfi⟩
          have hm := h_headD_mem _ (hCBot_k i hi).1
          have hm_B := (hCBot_k i hi).2.2 _ hm
          have hf_y : find (fA ((cBot.getD i []).headD 0)) = r_star :=
            (h_find_cBot i hi _ hm).symm.trans hfi
          have hi_idx : khCycleIdxOfPt cBot ((cBot.getD i []).headD 0) = i :=
            (((hCBot_idx _ hm_B).2.2 i hi).mp hm).symm
          rcases (h_rstar_iff _ hm_B).mp hf_y with h0 | h2
          · exact hi_idx.symm.trans h0
          · exact hi_idx.symm.trans (h2.trans hi_eq.symm)
        · rintro rfl
          exact ⟨(hCBot_idx a0 ha0).1, h_find_cBot _ (hCBot_idx a0 ha0).1 a0 (hCBot_idx a0 ha0).2.1⟩
      have htop_star : CupTop r_star = {j0, j1} := by
        ext j
        simp only [CupTop, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, hfj⟩
          have hm := h_headD_mem _ (hCTop_k j hj).1
          have hm_B := (hCTop_k j hj).2.2 _ hm
          have hf_y : find (fA ((cTop.getD j []).headD 0)) = r_star :=
            (h_find_cTop j hj _ hm).symm.trans hfj
          have hy_i0 : (cTop.getD j []).headD 0 ∈ cBot.getD i0 [] := by
            rcases (h_rstar_iff _ hm_B).mp hf_y with h0 | h2
            · exact h0 ▸ (hCBot_idx _ hm_B).2.1
            · exact (h2.trans hi_eq.symm) ▸ (hCBot_idx _ hm_B).2.1
          have hj_idx := ((hCTop_idx _ hm_B).2.2 j hj).mp hm
          rcases (h_union_mem _).mp hy_i0 with hy0 | hy1
          · have h := ((hCTop_idx _ hm_B).2.2 j0 (hCTop_idx a0 ha0).1).mp hy0
            exact Or.inl (by omega)
          · have h := ((hCTop_idx _ hm_B).2.2 j1 (hCTop_idx b0_arc hb0_in).1).mp hy1
            exact Or.inr (by omega)
        · rintro (rfl | rfl)
          · exact ⟨(hCTop_idx a0 ha0).1, h_find_cTop _ (hCTop_idx a0 ha0).1 a0 (hCTop_idx a0 ha0).2.1⟩
          · have hf_b0 : find (fA b0_arc) = r_star :=
              (h_rstar_iff b0_arc hb0_in).mpr (Or.inl
                ((hCBot_eqv b0_arc hb0_in a0 ha0).mpr (Relation.EqvGen.rel _ _ (Or.inl hM0_b0))))
            exact ⟨(hCTop_idx b0_arc hb0_in).1,
              (h_find_cTop _ (hCTop_idx b0_arc hb0_in).1 b0_arc (hCTop_idx b0_arc hb0_in).2.1).trans hf_b0⟩
      have h_euler : ∀ r ∈ roots, (CapA r).card + (CapBot r).card + (CupTop r).card = (B_pos r).card + 2 := by
        intro r hr
        by_cases hrr : r = r_star
        · subst hrr
          rw [hbot_star, htop_star, Finset.card_singleton, Finset.card_pair hj_ne]
          omega
        · obtain ⟨_, _, hb, ht, ha⟩ := h_pass_caps r hr hrr
          rw [ha, hb, ht, Finset.card_singleton, Finset.card_singleton]
      rw [h_map_eq, h_eval_g0 h_euler]
      have h_star_cond :
          (((CapA r_star).filter (fun i => khTestBit 0 i = true)).card +
           ((CapBot r_star).filter (fun i => khTestBit b0 i = false)).card +
           ((CupTop r_star).filter (fun j => khTestBit b1 j = true)).card = 1) ↔
          (if khTestBit b0 i0 then !Bool.beq (khTestBit b1 j0) (khTestBit b1 j1)
           else !khTestBit b1 j0 && !khTestBit b1 j1) = true := by
        rw [h_dots_zero, zero_add, hbot_star, htop_star]
        have h_sing_card : (({i0} : Finset ℕ).filter (fun i => khTestBit b0 i = false)).card =
            if khTestBit b0 i0 then 0 else 1 := by
          cases h0 : khTestBit b0 i0 <;> simp [Finset.filter_singleton, h0]
        have h_pair_card : (({j0, j1} : Finset ℕ).filter (fun j => khTestBit b1 j = true)).card =
            (if khTestBit b1 j0 then 1 else 0) + (if khTestBit b1 j1 then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          cases h0 : khTestBit b1 j0 <;> cases h1 : khTestBit b1 j1 <;>
            simp [h0, h1, Finset.card_pair hj_ne]
        rw [h_sing_card, h_pair_card]
        cases khTestBit b0 i0 <;> cases khTestBit b1 j0 <;> cases khTestBit b1 j1 <;> decide
      have h_tot_iff :
          (∀ r ∈ roots,
            ((CapA r).filter (fun i => khTestBit 0 i = true)).card +
            ((CapBot r).filter (fun i => khTestBit b0 i = false)).card +
            ((CupTop r).filter (fun j => khTestBit b1 j = true)).card = 1) ↔
          (passiveOk &&
           (if khTestBit b0 i0 then !Bool.beq (khTestBit b1 j0) (khTestBit b1 j1)
            else !khTestBit b1 j0 && !khTestBit b1 j1)) = true := by
        have h_split : (∀ r ∈ roots,
            ((CapA r).filter (fun i => khTestBit 0 i = true)).card +
            ((CapBot r).filter (fun i => khTestBit b0 i = false)).card +
            ((CupTop r).filter (fun j => khTestBit b1 j = true)).card = 1) ↔
          (∀ r ∈ roots, r ≠ r_star →
            ((CapA r).filter (fun i => khTestBit 0 i = true)).card +
            ((CapBot r).filter (fun i => khTestBit b0 i = false)).card +
            ((CupTop r).filter (fun j => khTestBit b1 j = true)).card = 1) ∧
          (((CapA r_star).filter (fun i => khTestBit 0 i = true)).card +
           ((CapBot r_star).filter (fun i => khTestBit b0 i = false)).card +
           ((CupTop r_star).filter (fun j => khTestBit b1 j = true)).card = 1) :=
          ⟨fun h => ⟨fun r hr _ => h r hr, h r_star hr_star_in⟩,
           fun ⟨hp, hs⟩ r hr => if hrr : r = r_star then hrr ▸ hs else hp r hr hrr⟩
        rw [h_split, h_passiveOk_iff, h_star_cond, Bool.and_eq_true]
      by_cases hR : (passiveOk &&
           (if khTestBit b0 i0 then !Bool.beq (khTestBit b1 j0) (khTestBit b1 j1)
            else !khTestBit b1 j0 && !khTestBit b1 j1)) = true
      · rw [if_pos (h_tot_iff.mpr hR), if_pos hR]
      · rw [if_neg (mt h_tot_iff.mp hR), if_neg hR]

  intro _hTF hUF hCob B col hFront
  have hC3 : ∀ (M MFix : KhMatching) (b0 b1 : ℕ),
      IsBipartiteMatching B col M → IsBipartiteMatching B col MFix →
      b0 < (1 <<< (khCyclesOfMatchings M MFix).length) →
      b1 < (1 <<< (khCyclesOfMatchings M MFix).length) →
      closedPairMap B M M MFix cobIdQ b0 b1 = if b0 = b1 then 1 else 0 :=
    (hCob.2.2.1 B col hFront).2.2.2.2.2.2.2.2.1

  have hPwB : List.Pairwise (· < ·) B := hFront.1
  have hNodupB : B.Nodup := hPwB.nodup

  have h_ble_t : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
  have h_ble_f : ∀ a b : ℕ, Nat.ble a b = false ↔ b < a := by
    intro a b; rw [Bool.eq_false_iff, Ne, h_ble_t]; omega
  have h_beq_f : ∀ a b : ℕ, a ≠ b → Nat.beq a b = false :=
    fun a b h => Bool.eq_false_iff.mpr (fun hb => h (Nat.eq_of_beq_eq_true hb))

  have h_ins_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        unfold insertSortedNat
        cases Nat.ble x y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (ih.cons y).trans (List.Perm.swap x y ys)
        · simp only [↓reduceIte]
          exact List.Perm.refl _

  have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl _
    | cons x xs ih =>
        unfold sortNatList
        exact (h_ins_perm x (sortNatList xs)).trans (ih.cons x)

  have h_ins_sorted : ∀ (x : ℕ) (ys : List ℕ),
      List.Pairwise (· ≤ ·) ys → List.Pairwise (· ≤ ·) (insertSortedNat x ys) := by
    intro x ys hpw
    induction ys with
    | nil => simp [insertSortedNat]
    | cons y ys ih =>
        rw [List.pairwise_cons] at hpw
        unfold insertSortedNat
        cases hxy : Nat.ble x y
        · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
          refine ⟨fun z hz => ?_, ih hpw.2⟩
          rcases List.mem_cons.mp ((h_ins_perm x ys).subset hz) with hzx | hzy
          · have := (h_ble_f x y).mp hxy; omega
          · exact hpw.1 z hzy
        · simp only [↓reduceIte]
          rw [List.pairwise_cons]
          have hle : x ≤ y := (h_ble_t x y).mp hxy
          refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hpw⟩
          rcases List.mem_cons.mp hz with rfl | hzy
          · exact hle
          · exact le_trans hle (hpw.1 z hzy)

  have h_sort_sorted : ∀ xs : List ℕ, List.Pairwise (· ≤ ·) (sortNatList xs) := by
    intro xs
    induction xs with
    | nil => simp [sortNatList]
    | cons x xs ih => exact h_ins_sorted x (sortNatList xs) ih

  have h_pw_lt_of_le_nodup : ∀ xs : List ℕ,
      List.Pairwise (· ≤ ·) xs → xs.Nodup → List.Pairwise (· < ·) xs := by
    intro xs hle hnd
    induction xs with
    | nil => simp
    | cons x xs ih =>
        rw [List.pairwise_cons] at hle ⊢
        rw [List.nodup_cons] at hnd
        refine ⟨fun y hy => ?_, ih hle.2 hnd.2⟩
        have hxy_le := hle.1 y hy
        have hxy_ne : x ≠ y := fun heq => hnd.1 (heq ▸ hy)
        omega

  have h_sort_strict : ∀ xs : List ℕ, xs.Nodup → List.Pairwise (· < ·) (sortNatList xs) :=
    fun xs hnd => h_pw_lt_of_le_nodup _ (h_sort_sorted xs) ((h_sort_perm xs).nodup_iff.mpr hnd)

  have h_strict_eq : ∀ (l₁ l₂ : List ℕ),
      List.Pairwise (· < ·) l₁ → List.Pairwise (· < ·) l₂ →
      (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ _ _ hmem
        cases l₂ with
        | nil => rfl
        | cons b bs => cases (hmem b).mpr List.mem_cons_self
    | cons a as ih =>
        intro l₂ hpw1 hpw2 hmem
        cases l₂ with
        | nil => cases (hmem a).mp List.mem_cons_self
        | cons b bs =>
            rw [List.pairwise_cons] at hpw1 hpw2
            have hab : a = b := by
              have ha := (hmem a).mp List.mem_cons_self
              have hb := (hmem b).mpr List.mem_cons_self
              rcases List.mem_cons.mp ha with rfl | habs
              · rfl
              · rcases List.mem_cons.mp hb with rfl | hbas
                · rfl
                · have := hpw2.1 a habs; have := hpw1.1 b hbas; omega
            subst hab
            congr 1
            apply ih bs hpw1.2 hpw2.2
            intro x
            constructor
            · intro hx
              have hxa := hpw1.1 x hx
              rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hxbs
              · omega
              · exact hxbs
            · intro hx
              have hxa := hpw2.1 x hx
              rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hxas
              · omega
              · exact hxas

  have h_natMem_iff : ∀ (x : ℕ) (ys : List ℕ), khNatMem x ys = true ↔ x ∈ ys := by
    intro x ys
    induction ys with
    | nil => simp [khNatMem]
    | cons y ys ih =>
        unfold khNatMem
        cases hxy : Nat.beq x y
        · have hne : x ≠ y := fun h => by subst h; simp at hxy
          simp [ih, hne]
        · have heq : x = y := Nat.eq_of_beq_eq_true hxy
          subst heq
          simp

  have h_flat_props : ∀ ms : KhMatching, (ms.flatMap (fun p => [p.1, p.2])).Nodup →
      ms.Nodup ∧
      (ms.flatMap (fun p => [p.1, p.2])).length = 2 * ms.length ∧
      (∀ p ∈ ms, ∀ q ∈ ms, ∀ x : ℕ, (p.1 = x ∨ p.2 = x) → (q.1 = x ∨ q.2 = x) → p = q) := by
    intro ms
    induction ms with
    | nil => simp
    | cons r rs ih =>
        intro hnd
        simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hnd
        obtain ⟨hr1, hnd1⟩ := List.nodup_cons.mp hnd
        obtain ⟨hr2, hnd2⟩ := List.nodup_cons.mp hnd1
        obtain ⟨hrs_nd, hrs_len, hrs_uniq⟩ := ih hnd2
        refine ⟨List.nodup_cons.mpr ⟨?_, hrs_nd⟩, ?_, ?_⟩
        · intro hr_in
          exact hr2 (List.mem_flatMap.mpr ⟨r, hr_in, by simp⟩)
        · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
          rw [hrs_len]; omega
        · intro p hp q hq x hpx hqx
          rcases List.mem_cons.mp hp with rfl | hp_rs <;>
            rcases List.mem_cons.mp hq with rfl | hq_rs
          · rfl
          · exfalso
            have hx_rs : x ∈ rs.flatMap (fun u => [u.1, u.2]) :=
              List.mem_flatMap.mpr ⟨q, hq_rs, by rcases hqx with rfl | rfl <;> simp⟩
            rcases hpx with rfl | rfl
            · exact hr1 (List.mem_cons_of_mem _ hx_rs)
            · exact hr2 hx_rs
          · exfalso
            have hx_rs : x ∈ rs.flatMap (fun u => [u.1, u.2]) :=
              List.mem_flatMap.mpr ⟨p, hp_rs, by rcases hpx with rfl | rfl <;> simp⟩
            rcases hqx with rfl | rfl
            · exact hr1 (List.mem_cons_of_mem _ hx_rs)
            · exact hr2 hx_rs
          · exact hrs_uniq p hp_rs q hq_rs x hpx hqx

  have h_match_props : ∀ M : KhMatching, IsBipartiteMatching B col M →
      M.Nodup ∧
      B.length = 2 * M.length ∧
      (∀ p ∈ M, p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 < p.2 ∧ col p.1 ≠ col p.2 ∧
        khPartner M p.1 = p.2 ∧ khPartner M p.2 = p.1) ∧
      (∀ u : ℕ, u ∉ B → khPartner M u = u) ∧
      (∀ a ∈ B, ∃ p ∈ M, p.1 = a ∨ p.2 = a) := by
    intro M ⟨_, hSortM, hColM⟩
    let flatM := M.flatMap (fun p => [p.1, p.2])
    have hPermM : flatM.Perm B := by
      have hp := (h_sort_perm flatM).symm
      rw [hSortM] at hp
      exact hp
    have hnd_flat : flatM.Nodup := hPermM.nodup_iff.mpr hNodupB
    obtain ⟨hM_nd, hlen_flat, hM_uniq⟩ := h_flat_props M hnd_flat
    have hB_len : B.length = 2 * M.length := hPermM.length_eq.symm.trans hlen_flat
    have h_mem_B : ∀ x : ℕ, x ∈ flatM ↔ x ∈ B := fun x => hPermM.mem_iff
    refine ⟨hM_nd, hB_len, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hlt, hcol⟩ := hColM p hp
      have hp1 : p.1 ∈ B := (h_mem_B p.1).mp (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
      have hp2 : p.2 ∈ B := (h_mem_B p.2).mp (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
      have hfind1 : M.find? (fun q => Nat.beq q.1 p.1 || Nat.beq q.2 p.1) = some p := by
        cases hf : M.find? (fun q => Nat.beq q.1 p.1 || Nat.beq q.2 p.1) with
        | none =>
            exfalso
            exact (List.find?_eq_none.mp hf p hp) (by simp)
        | some q =>
            have hq_mem : q ∈ M := List.mem_of_find?_eq_some hf
            have hq_sat := List.find?_some hf
            have hq_or : q.1 = p.1 ∨ q.2 = p.1 := by
              rcases Bool.or_eq_true_iff.mp hq_sat with h1 | h2
              · exact Or.inl (Nat.eq_of_beq_eq_true h1)
              · exact Or.inr (Nat.eq_of_beq_eq_true h2)
            exact congrArg some (hM_uniq q hq_mem p hp p.1 hq_or (Or.inl rfl))
      have hfind2 : M.find? (fun q => Nat.beq q.1 p.2 || Nat.beq q.2 p.2) = some p := by
        cases hf : M.find? (fun q => Nat.beq q.1 p.2 || Nat.beq q.2 p.2) with
        | none =>
            exfalso
            exact (List.find?_eq_none.mp hf p hp) (by simp)
        | some q =>
            have hq_mem : q ∈ M := List.mem_of_find?_eq_some hf
            have hq_sat := List.find?_some hf
            have hq_or : q.1 = p.2 ∨ q.2 = p.2 := by
              rcases Bool.or_eq_true_iff.mp hq_sat with h1 | h2
              · exact Or.inl (Nat.eq_of_beq_eq_true h1)
              · exact Or.inr (Nat.eq_of_beq_eq_true h2)
            exact congrArg some (hM_uniq q hq_mem p hp p.2 hq_or (Or.inr rfl))
      have hpt1 : khPartner M p.1 = p.2 := by
        unfold khPartner
        rw [hfind1]
        simp
      have hpt2 : khPartner M p.2 = p.1 := by
        unfold khPartner
        rw [hfind2]
        have hne : Nat.beq p.1 p.2 = false := h_beq_f p.1 p.2 (by omega)
        simp [hne]
      exact ⟨hp1, hp2, hlt, hcol, hpt1, hpt2⟩
    · intro u hu
      unfold khPartner
      cases hf : M.find? (fun q => Nat.beq q.1 u || Nat.beq q.2 u) with
      | none => rfl
      | some q =>
          exfalso
          have hq_mem : q ∈ M := List.mem_of_find?_eq_some hf
          have hq_sat := List.find?_some hf
          rcases Bool.or_eq_true_iff.mp hq_sat with h1 | h2
          · have hqu := Nat.eq_of_beq_eq_true h1
            exact hu ((h_mem_B u).mp (List.mem_flatMap.mpr ⟨q, hq_mem, by simp [hqu]⟩))
          · have hqu := Nat.eq_of_beq_eq_true h2
            exact hu ((h_mem_B u).mp (List.mem_flatMap.mpr ⟨q, hq_mem, by simp [hqu]⟩))
    · intro a ha
      obtain ⟨p, hp, hpa⟩ := List.mem_flatMap.mp ((h_mem_B a).mpr ha)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpa
      exact ⟨p, hp, hpa.imp Eq.symm Eq.symm⟩

  have hC1 : ∀ (M : KhMatching) (a : ℕ), IsBipartiteMatching B col M → a ∈ B →
      let b := khPartner M a
      b ∈ B ∧ b ≠ a ∧ col b ≠ col a ∧ khPartner M b = a ∧
      (min a b, max a b) ∈ M := by
    intro M a hM ha
    obtain ⟨_, _, hPairs, _, hExP⟩ := h_match_props M hM
    obtain ⟨p, hp, hpa⟩ := hExP a ha
    obtain ⟨hp1, hp2, hlt, hcol, hpt1, hpt2⟩ := hPairs p hp
    rcases hpa with rfl | rfl
    · dsimp only
      rw [hpt1]
      refine ⟨hp2, by omega, hcol.symm, hpt2, ?_⟩
      have hmin : min p.1 p.2 = p.1 := Nat.min_eq_left (by omega)
      have hmax : max p.1 p.2 = p.2 := Nat.max_eq_right (by omega)
      rw [hmin, hmax]
      exact hp
    · dsimp only
      rw [hpt2]
      refine ⟨hp1, by omega, hcol, hpt1, ?_⟩
      have hmin : min p.2 p.1 = p.1 := Nat.min_eq_right (by omega)
      have hmax : max p.2 p.1 = p.2 := Nat.max_eq_left (by omega)
      rw [hmin, hmax]
      exact hp

  have hPartner_inv : ∀ M : KhMatching, IsBipartiteMatching B col M →
      ∀ u : ℕ, khPartner M (khPartner M u) = u := by
    intro M hM u
    by_cases hu : u ∈ B
    · exact (hC1 M u hM hu).2.2.2.1
    · have h0 := (h_match_props M hM).2.2.2.1 u hu
      rw [h0, h0]

  have hPartner_mem : ∀ M : KhMatching, IsBipartiteMatching B col M →
      ∀ u : ℕ, (khPartner M u ∈ B ↔ u ∈ B) := by
    intro M hM u
    constructor
    · intro hpu
      by_contra hu
      rw [(h_match_props M hM).2.2.2.1 u hu] at hpu
      exact hu hpu
    · intro hu
      exact (hC1 M u hM hu).1

  have hPartner_col : ∀ M : KhMatching, IsBipartiteMatching B col M →
      ∀ a ∈ B, col (khPartner M a) = !col a := by
    intro M hM a ha
    have hne := (hC1 M a hM ha).2.2.1
    revert hne
    cases col (khPartner M a) <;> cases col a <;> decide

  have hEqv_mem : ∀ {R : ℕ → ℕ → Prop},
      (∀ u v, R u v → (u ∈ B ↔ v ∈ B)) →
      ∀ u v, Relation.EqvGen R u v → (u ∈ B ↔ v ∈ B) := by
    intro R hR u v heqv
    induction heqv with
    | rel a b hab => exact hR a b hab
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

  have hC2 : ∀ M0 M1 : KhMatching, IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      let cycs := khCyclesOfMatchings M0 M1
      (∀ k < cycs.length,
        1 ≤ (cycs.getD k []).length ∧
        List.Pairwise (· < ·) (cycs.getD k []) ∧
        ∀ x ∈ cycs.getD k [], x ∈ B) ∧
      (∀ a ∈ B,
        khCycleIdxOfPt cycs a < cycs.length ∧
        a ∈ cycs.getD (khCycleIdxOfPt cycs a) [] ∧
        ∀ k < cycs.length, (a ∈ cycs.getD k [] ↔ k = khCycleIdxOfPt cycs a)) ∧
      (∀ a ∈ B, ∀ b ∈ B,
        (khCycleIdxOfPt cycs a = khCycleIdxOfPt cycs b ↔
          Relation.EqvGen (fun x y => khPartner M0 x = y ∨ khPartner M1 x = y) a b)) := by
    intro M0 M1 hM0 hM1
    let R01 (x y : ℕ) : Prop := khPartner M0 x = y ∨ khPartner M1 x = y
    have hR01_mem : ∀ u v, R01 u v → (u ∈ B ↔ v ∈ B) := by
      rintro u v (rfl | rfl)
      · exact (hPartner_mem M0 hM0 u).symm
      · exact (hPartner_mem M1 hM1 u).symm
    let σ (x : ℕ) : ℕ := khPartner M1 (khPartner M0 x)
    have hσ_inj : Function.Injective σ := by
      intro x y hxy
      have h1 : khPartner M0 (khPartner M1 (σ x)) = khPartner M0 (khPartner M1 (σ y)) :=
        congrArg (fun z => khPartner M0 (khPartner M1 z)) hxy
      simpa only [σ, hPartner_inv M1 hM1, hPartner_inv M0 hM0] using h1
    have hσ_iter_inj : ∀ n : ℕ, Function.Injective (σ^[n]) :=
      fun n => hσ_inj.iterate n
    have hσ_mem_col : ∀ (p : ℕ), p ∈ B → ∀ t : ℕ, (σ^[t]) p ∈ B ∧ col ((σ^[t]) p) = col p := by
      intro p hp t
      induction t with
      | zero => exact ⟨hp, rfl⟩
      | succ t ih =>
          rw [Function.iterate_succ_apply']
          have hm0 : khPartner M0 ((σ^[t]) p) ∈ B := (hPartner_mem M0 hM0 _).mpr ih.1
          have hm1 : σ ((σ^[t]) p) ∈ B := (hPartner_mem M1 hM1 _).mpr hm0
          have hc0 : col (khPartner M0 ((σ^[t]) p)) = !col ((σ^[t]) p) :=
            hPartner_col M0 hM0 _ ih.1
          have hc1 : col (σ ((σ^[t]) p)) = !col (khPartner M0 ((σ^[t]) p)) :=
            hPartner_col M1 hM1 _ hm0
          rw [hc1, hc0, Bool.not_not, ih.2]
          exact ⟨hm1, rfl⟩

    let cycOf (p : ℕ) : List ℕ := sortNatList (khTraceCycleAux M0 M1 (B.length + 1) p [])
    have h_cycOf_spec : ∀ p ∈ B,
        1 ≤ (cycOf p).length ∧
        List.Pairwise (· < ·) (cycOf p) ∧
        (∀ x, x ∈ cycOf p ↔ Relation.EqvGen R01 p x) := by
      intro p hp
      have hex_ret : ∃ k : ℕ, 0 < k ∧ k ≤ B.length ∧ (σ^[k]) p = p := by
        let f : Fin (B.length + 1) → { x : ℕ // x ∈ B.toFinset } :=
          fun i => ⟨(σ^[i.val]) p, List.mem_toFinset.mpr (hσ_mem_col p hp i.val).1⟩
        have hcard_lt : Fintype.card { x : ℕ // x ∈ B.toFinset } < Fintype.card (Fin (B.length + 1)) := by
          rw [Fintype.card_coe, List.toFinset_card_of_nodup hNodupB, Fintype.card_fin]
          omega
        obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
        have hij_val : (σ^[i.val]) p = (σ^[j.val]) p := congrArg Subtype.val hij_eq
        wlog hlt : i.val < j.val generalizing i j
        · exact this j i hij_ne.symm hij_eq.symm hij_val.symm (by omega)
        refine ⟨j.val - i.val, by omega, by omega, ?_⟩
        apply hσ_iter_inj i.val
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega)]
        exact hij_val.symm
      let L := Nat.find hex_ret
      have hL_spec : 0 < L ∧ L ≤ B.length ∧ (σ^[L]) p = p := Nat.find_spec hex_ret
      obtain ⟨hL_pos, hL_le, hL_eq⟩ := hL_spec
      let accSeq : ℕ → List ℕ :=
        Nat.rec [] (fun t acc => (σ^[t]) p :: khPartner M0 ((σ^[t]) p) :: acc)
      have h_acc_mem : ∀ (t : ℕ) (x : ℕ),
          x ∈ accSeq t ↔ ∃ r < t, x = (σ^[r]) p ∨ x = khPartner M0 ((σ^[r]) p) := by
        intro t x
        induction t with
        | zero => simp [accSeq]
        | succ t ih =>
            change x ∈ (σ^[t]) p :: khPartner M0 ((σ^[t]) p) :: accSeq t ↔ _
            simp only [List.mem_cons, ih]
            constructor
            · rintro (rfl | rfl | ⟨r, hrt, hrx⟩)
              · exact ⟨t, Nat.lt_succ_self t, Or.inl rfl⟩
              · exact ⟨t, Nat.lt_succ_self t, Or.inr rfl⟩
              · exact ⟨r, Nat.lt_succ_of_lt hrt, hrx⟩
            · rintro ⟨r, hrt1, hrx⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hrt1 with hrt | rfl
              · exact Or.inr (Or.inr ⟨r, hrt, hrx⟩)
              · rcases hrx with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
      have h_no_early : ∀ r t : ℕ, r < t → t < L → (σ^[r]) p ≠ (σ^[t]) p := by
        intro r t hrt htL heq
        have hdiff : (σ^[t - r]) p = p := by
          apply hσ_iter_inj r
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega)]
          exact heq.symm
        exact Nat.find_min hex_ret (m := t - r) (by omega) ⟨by omega, by omega, hdiff⟩
      have h_col_ne : ∀ r t : ℕ, (σ^[t]) p ≠ khPartner M0 ((σ^[r]) p) := by
        intro r t heq
        have hc1 := (hσ_mem_col p hp t).2
        have hc2 := hPartner_col M0 hM0 ((σ^[r]) p) (hσ_mem_col p hp r).1
        rw [← heq, hc1, (hσ_mem_col p hp r).2] at hc2
        cases col p <;> simp at hc2
      have h_not_in_acc : ∀ t < L, (σ^[t]) p ∉ accSeq t := by
        intro t htL hin
        obtain ⟨r, hrt, hrx⟩ := (h_acc_mem t _).mp hin
        rcases hrx with heq | heq
        · exact h_no_early r t hrt htL heq.symm
        · exact h_col_ne r t heq
      have h_acc_nodup : ∀ t ≤ L, (accSeq t).Nodup := by
        intro t htL
        induction t with
        | zero => simp [accSeq]
        | succ t ih =>
            change ((σ^[t]) p :: khPartner M0 ((σ^[t]) p) :: accSeq t).Nodup
            rw [List.nodup_cons, List.nodup_cons]
            refine ⟨?_, ?_, ih (by omega)⟩
            · simp only [List.mem_cons]
              rintro (heq | hin)
              · exact h_col_ne t t heq
              · exact h_not_in_acc t (by omega) hin
            · intro hin
              obtain ⟨r, hrt, hrx⟩ := (h_acc_mem t _).mp hin
              rcases hrx with heq | heq
              · exact h_col_ne t r heq.symm
              · have heq' : (σ^[t]) p = (σ^[r]) p := by
                  have := congrArg (khPartner M0) heq
                  simpa only [hPartner_inv M0 hM0] using this
                exact h_no_early r t hrt (by omega) heq'.symm
      have h_trace_step : ∀ s ≤ L,
          khTraceCycleAux M0 M1 ((B.length + 1) - (L - s)) ((σ^[L - s]) p) (accSeq (L - s)) =
            accSeq L := by
        intro s hs
        induction s with
        | zero =>
            simp only [Nat.sub_zero]
            have hrem : (B.length + 1) - L = (B.length - L) + 1 := by omega
            rw [hrem]
            unfold khTraceCycleAux
            have hp_in : (σ^[L]) p ∈ accSeq L := by
              rw [hL_eq, h_acc_mem]
              exact ⟨0, hL_pos, Or.inl rfl⟩
            rw [if_pos ((h_natMem_iff _ _).mpr hp_in)]
        | succ s ih =>
            have ht_lt : L - (s + 1) < L := by omega
            let t := L - (s + 1)
            have hrem : (B.length + 1) - t = ((B.length + 1) - (L - s)) + 1 := by omega
            have ht1 : t + 1 = L - s := by omega
            change khTraceCycleAux M0 M1 ((B.length + 1) - t) ((σ^[t]) p) (accSeq t) = accSeq L
            rw [hrem]
            unfold khTraceCycleAux
            have hnmem : khNatMem ((σ^[t]) p) (accSeq t) = false :=
              Bool.eq_false_iff.mpr (mt (h_natMem_iff _ _).mp (h_not_in_acc t ht_lt))
            rw [hnmem, if_neg Bool.false_ne_true]
            change khTraceCycleAux M0 M1 ((B.length + 1) - (L - s)) (σ ((σ^[t]) p)) (accSeq (t + 1)) = accSeq L
            have h_it : σ ((σ^[t]) p) = (σ^[t + 1]) p := (Function.iterate_succ_apply' σ t p).symm
            rw [h_it, ht1]
            exact ih (by omega)
      have h_trace_eq : khTraceCycleAux M0 M1 (B.length + 1) p [] = accSeq L := by
        have h0 := h_trace_step L (le_refl L)
        simpa [accSeq] using h0
      have h_cyc_perm : (cycOf p).Perm (accSeq L) := by
        dsimp only [cycOf]
        rw [h_trace_eq]
        exact h_sort_perm (accSeq L)
      have hp_mem_acc : p ∈ accSeq L := by
        rw [h_acc_mem]
        exact ⟨0, hL_pos, Or.inl rfl⟩
      have hp_mem_cyc : p ∈ cycOf p := h_cyc_perm.mem_iff.mpr hp_mem_acc
      have h_len_pos : 1 ≤ (cycOf p).length :=
        Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr (List.ne_nil_of_mem hp_mem_cyc)).ne'
      have h_pw_cyc : List.Pairwise (· < ·) (cycOf p) := by
        dsimp only [cycOf]
        rw [h_trace_eq]
        exact h_sort_strict (accSeq L) (h_acc_nodup L (le_refl L))
      refine ⟨h_len_pos, h_pw_cyc, ?_⟩
      intro x
      rw [h_cyc_perm.mem_iff]
      constructor
      · intro hx
        obtain ⟨r, _, hrx⟩ := (h_acc_mem L x).mp hx
        have h_iter_eqv : ∀ m : ℕ, Relation.EqvGen R01 p ((σ^[m]) p) := by
          intro m
          induction m with
          | zero => exact Relation.EqvGen.refl p
          | succ m ihm =>
              rw [Function.iterate_succ_apply']
              exact Relation.EqvGen.trans _ _ _ ihm
                (Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.rel _ _ (Or.inl rfl))
                  (Relation.EqvGen.rel _ _ (Or.inr rfl)))
        rcases hrx with rfl | rfl
        · exact h_iter_eqv r
        · exact Relation.EqvGen.trans _ _ _ (h_iter_eqv r) (Relation.EqvGen.rel _ _ (Or.inl rfl))
      · intro heqv
        have h_closed : ∀ u v : ℕ, R01 u v → (u ∈ accSeq L ↔ v ∈ accSeq L) := by
          have h_step : ∀ u v : ℕ, R01 u v → u ∈ accSeq L → v ∈ accSeq L := by
            intro u v huv hu
            obtain ⟨r, hrL, hru⟩ := (h_acc_mem L u).mp hu
            rcases huv with rfl | rfl
            · rcases hru with rfl | rfl
              · exact (h_acc_mem L _).mpr ⟨r, hrL, Or.inr rfl⟩
              · rw [hPartner_inv M0 hM0]
                exact (h_acc_mem L _).mpr ⟨r, hrL, Or.inl rfl⟩
            · rcases hru with rfl | rfl
              · by_cases hr0 : r = 0
                · subst hr0
                  have h1 : khPartner M1 ((σ^[0]) p) = khPartner M0 ((σ^[L - 1]) p) := by
                    change khPartner M1 p = _
                    have hLm1 : (L - 1).succ = L := by omega
                    have hp_eq : p = σ ((σ^[L - 1]) p) := by
                      rw [← Function.iterate_succ_apply' σ (L - 1) p, hLm1, hL_eq]
                    conv_lhs => rw [hp_eq]
                    dsimp only [σ]
                    exact hPartner_inv M1 hM1 _
                  rw [h1]
                  exact (h_acc_mem L _).mpr ⟨L - 1, by omega, Or.inr rfl⟩
                · have h1 : khPartner M1 ((σ^[r]) p) = khPartner M0 ((σ^[r - 1]) p) := by
                    have hrm1 : (r - 1).succ = r := by omega
                    have hr_eq : (σ^[r]) p = σ ((σ^[r - 1]) p) := by
                      rw [← Function.iterate_succ_apply' σ (r - 1) p, hrm1]
                    rw [hr_eq]
                    dsimp only [σ]
                    exact hPartner_inv M1 hM1 _
                  rw [h1]
                  exact (h_acc_mem L _).mpr ⟨r - 1, by omega, Or.inr rfl⟩
              · change σ ((σ^[r]) p) ∈ accSeq L
                rw [← Function.iterate_succ_apply' σ r p]
                by_cases hr1 : r + 1 < L
                · exact (h_acc_mem L _).mpr ⟨r + 1, hr1, Or.inl rfl⟩
                · have hrL_eq : r.succ = L := by omega
                  rw [hrL_eq, hL_eq]
                  exact hp_mem_acc
          intro u v huv
          have hsym : R01 v u := by
            rcases huv with rfl | rfl
            · exact Or.inl (hPartner_inv M0 hM0 u)
            · exact Or.inr (hPartner_inv M1 hM1 u)
          exact ⟨h_step u v huv, h_step v u hsym⟩
        have h_eqv_acc : ∀ a b : ℕ, Relation.EqvGen R01 a b → (a ∈ accSeq L ↔ b ∈ accSeq L) := by
          intro a b hab
          induction hab with
          | rel a b h => exact h_closed a b h
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact (h_eqv_acc p x heqv).mp hp_mem_acc

    let foldStep (st : List ℕ × List (List ℕ)) (p : ℕ) : List ℕ × List (List ℕ) :=
      if khNatMem p st.1 then st else (st.1 ++ cycOf p, st.2 ++ [cycOf p])
    have h_pts_eq_B : sortNatList (M0.flatMap (fun p => [p.1, p.2])) = B := hM0.2.1
    have h_cycs_eq_fold : khCyclesOfMatchings M0 M1 = (B.foldl foldStep ([], [])).2 := by
      unfold khCyclesOfMatchings
      simp only [h_pts_eq_B]
      rfl

    have h_fold_inv : ∀ pref : List ℕ, (∀ p ∈ pref, p ∈ B) →
        let st := pref.foldl foldStep ([], [])
        let vis := st.1
        let cycs := st.2
        (∀ k < cycs.length, ∃ p ∈ B, cycs.getD k [] = cycOf p) ∧
        (∀ x : ℕ, x ∈ vis ↔ ∃ k < cycs.length, x ∈ cycs.getD k []) ∧
        (∀ k₁ < cycs.length, ∀ k₂ < cycs.length, ∀ x : ℕ,
          x ∈ cycs.getD k₁ [] → x ∈ cycs.getD k₂ [] → k₁ = k₂) ∧
        (∀ p ∈ pref, p ∈ vis) := by
      intro pref
      induction pref using List.reverseRecOn with
      | nil => simp
      | append_singleton ps p ih =>
          intro hsub
          have hps_B : ∀ q ∈ ps, q ∈ B := fun q hq => hsub q (List.mem_append_left [p] hq)
          have hp_B : p ∈ B := hsub p (List.mem_append_right ps (by simp))
          let st0 := ps.foldl foldStep ([], [])
          have ih_ps :
              (∀ k < st0.2.length, ∃ p ∈ B, st0.2.getD k [] = cycOf p) ∧
              (∀ x : ℕ, x ∈ st0.1 ↔ ∃ k < st0.2.length, x ∈ st0.2.getD k []) ∧
              (∀ k₁ < st0.2.length, ∀ k₂ < st0.2.length, ∀ x : ℕ,
                x ∈ st0.2.getD k₁ [] → x ∈ st0.2.getD k₂ [] → k₁ = k₂) ∧
              (∀ p ∈ ps, p ∈ st0.1) := ih hps_B
          obtain ⟨h_k, h_vis, h_disj, h_cov⟩ := ih_ps
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (let st := foldStep st0 p; _)
          dsimp only [foldStep]
          by_cases hmem : khNatMem p st0.1 = true
          · rw [if_pos hmem]
            refine ⟨h_k, h_vis, h_disj, ?_⟩
            intro q hq
            rcases List.mem_append.mp hq with hq_ps | hq_p
            · exact h_cov q hq_ps
            · rw [List.mem_singleton.mp hq_p]
              exact (h_natMem_iff p st0.1).mp hmem
          · rw [if_neg hmem]
            have hp_not_vis : p ∉ st0.1 := mt (h_natMem_iff p st0.1).mpr hmem
            have h_getD_app : ∀ (cs : List (List ℕ)) (c : List ℕ) (k : ℕ),
                k < (cs ++ [c]).length →
                (cs ++ [c]).getD k [] = if k < cs.length then cs.getD k [] else c := by
              intro cs c k hk
              rw [List.length_append, List.length_singleton] at hk
              by_cases hlt : k < cs.length
              · rw [if_pos hlt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left hlt]
              · have heq : k = cs.length := by omega
                subst heq
                rw [if_neg (lt_irrefl _), List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (le_refl _), Nat.sub_self]
                rfl
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro k hk
              rw [h_getD_app st0.2 (cycOf p) k hk]
              split_ifs with hlt
              · exact h_k k hlt
              · exact ⟨p, hp_B, rfl⟩
            · intro x
              rw [List.mem_append, h_vis x]
              constructor
              · rintro (⟨k, hk, hxk⟩ | hxp)
                · have hk_app : k < (st0.2 ++ [cycOf p]).length := by
                    rw [List.length_append, List.length_singleton]; omega
                  refine ⟨k, hk_app, ?_⟩
                  rw [h_getD_app _ _ _ hk_app, if_pos hk]
                  exact hxk
                · have hk_app : st0.2.length < (st0.2 ++ [cycOf p]).length := by
                    rw [List.length_append, List.length_singleton]; omega
                  refine ⟨st0.2.length, hk_app, ?_⟩
                  rw [h_getD_app _ _ _ hk_app, if_neg (lt_irrefl _)]
                  exact hxp
              · rintro ⟨k, hk, hxk⟩
                rw [h_getD_app _ _ _ hk] at hxk
                by_cases hlt : k < st0.2.length
                · rw [if_pos hlt] at hxk
                  exact Or.inl ⟨k, hlt, hxk⟩
                · rw [if_neg hlt] at hxk
                  exact Or.inr hxk
            · intro k₁ hk₁ k₂ hk₂ x hx1 hx2
              rw [h_getD_app _ _ _ hk₁] at hx1
              rw [h_getD_app _ _ _ hk₂] at hx2
              have h_no_overlap : ∀ k < st0.2.length, x ∈ st0.2.getD k [] → x ∈ cycOf p → False := by
                intro k hk hxk hxp
                obtain ⟨q, hq_B, hkq⟩ := h_k k hk
                rw [hkq] at hxk
                have hqx : Relation.EqvGen R01 q x := ((h_cycOf_spec q hq_B).2.2 x).mp hxk
                have hpx : Relation.EqvGen R01 p x := ((h_cycOf_spec p hp_B).2.2 x).mp hxp
                have hqp : Relation.EqvGen R01 q p :=
                  Relation.EqvGen.trans _ _ _ hqx (Relation.EqvGen.symm _ _ hpx)
                have hp_in_q : p ∈ st0.2.getD k [] := by
                  rw [hkq]; exact ((h_cycOf_spec q hq_B).2.2 p).mpr hqp
                exact hp_not_vis ((h_vis p).mpr ⟨k, hk, hp_in_q⟩)
              rw [List.length_append, List.length_singleton] at hk₁ hk₂
              have hk₁' : k₁ < st0.2.length + 1 := hk₁
              have hk₂' : k₂ < st0.2.length + 1 := hk₂
              by_cases h1 : k₁ < st0.2.length <;> by_cases h2 : k₂ < st0.2.length
              · rw [if_pos h1] at hx1; rw [if_pos h2] at hx2
                exact h_disj k₁ h1 k₂ h2 x hx1 hx2
              · rw [if_pos h1] at hx1; rw [if_neg h2] at hx2
                exact False.elim (h_no_overlap k₁ h1 hx1 hx2)
              · rw [if_neg h1] at hx1; rw [if_pos h2] at hx2
                exact False.elim (h_no_overlap k₂ h2 hx2 hx1)
              · omega
            · intro q hq
              rw [List.mem_append]
              rcases List.mem_append.mp hq with hq_ps | hq_p
              · exact Or.inl (h_cov q hq_ps)
              · rw [List.mem_singleton.mp hq_p]
                exact Or.inr (((h_cycOf_spec p hp_B).2.2 p).mpr (Relation.EqvGen.refl p))

    obtain ⟨h_k, h_vis, h_disj, h_cov⟩ := h_fold_inv B (fun _ h => h)
    let cycs := khCyclesOfMatchings M0 M1
    have h_cycs_def : (B.foldl foldStep ([], [])).2 = cycs := h_cycs_eq_fold.symm
    rw [h_cycs_def] at h_k h_vis h_disj

    have h_idx_spec : ∀ a ∈ B,
        khCycleIdxOfPt cycs a < cycs.length ∧
        a ∈ cycs.getD (khCycleIdxOfPt cycs a) [] ∧
        ∀ k < cycs.length, (a ∈ cycs.getD k [] ↔ k = khCycleIdxOfPt cycs a) := by
      intro a ha
      obtain ⟨k₀, hk₀_lt, ha_k₀⟩ := (h_vis a).mp (h_cov a ha)
      unfold khCycleIdxOfPt
      cases hf : (List.range cycs.length).find? (fun i => khNatMem a (cycs.getD i [])) with
      | none =>
          exfalso
          exact List.find?_eq_none.mp hf k₀ (List.mem_range.mpr hk₀_lt)
            ((h_natMem_iff _ _).mpr ha_k₀)
      | some idx =>
          have hidx_lt : idx < cycs.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          have ha_idx_b : khNatMem a (cycs.getD idx []) = true :=
            @List.find?_some _ (fun i => khNatMem a (cycs.getD i [])) idx _ hf
          have ha_idx : a ∈ cycs.getD idx [] := (h_natMem_iff _ _).mp ha_idx_b
          simp only [Option.getD_some]
          refine ⟨hidx_lt, ha_idx, ?_⟩
          intro k hk
          exact ⟨fun hak => h_disj k hk idx hidx_lt a hak ha_idx,
                 fun hkeq => hkeq ▸ ha_idx⟩

    dsimp only
    change (∀ k < cycs.length, _) ∧ (∀ a ∈ B, _) ∧ (∀ a ∈ B, ∀ b ∈ B,
      khCycleIdxOfPt cycs a = khCycleIdxOfPt cycs b ↔ _)
    refine ⟨?_, h_idx_spec, ?_⟩
    · intro k hk
      obtain ⟨p, hp_B, hkp⟩ := h_k k hk
      rw [hkp]
      refine ⟨(h_cycOf_spec p hp_B).1, (h_cycOf_spec p hp_B).2.1, ?_⟩
      intro x hx
      exact (hEqv_mem hR01_mem p x (((h_cycOf_spec p hp_B).2.2 x).mp hx)).mp hp_B
    · intro a ha b hb
      obtain ⟨hka_lt, ha_ka, _⟩ := h_idx_spec a ha
      obtain ⟨_, hb_kb, hkb_uniq⟩ := h_idx_spec b hb
      obtain ⟨p, hp_B, hkap⟩ := h_k (khCycleIdxOfPt cycs a) hka_lt
      have hpa : Relation.EqvGen R01 p a :=
        ((h_cycOf_spec p hp_B).2.2 a).mp (hkap ▸ ha_ka)
      constructor
      · intro heq_idx
        have hb_in_ka : b ∈ cycs.getD (khCycleIdxOfPt cycs a) [] := heq_idx ▸ hb_kb
        have hpb : Relation.EqvGen R01 p b :=
          ((h_cycOf_spec p hp_B).2.2 b).mp (hkap ▸ hb_in_ka)
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hpa) hpb
      · intro hab
        have hpb : Relation.EqvGen R01 p b := Relation.EqvGen.trans _ _ _ hpa hab
        have hb_in_ka : b ∈ cycs.getD (khCycleIdxOfPt cycs a) [] := by
          rw [hkap]; exact ((h_cycOf_spec p hp_B).2.2 b).mpr hpb
        exact (hkb_uniq (khCycleIdxOfPt cycs a) hka_lt).mp hb_in_ka

  let bitMask (s : Finset ℕ) : ℕ := ∑ i ∈ s, 2 ^ i
  have h_shift_pow : ∀ i : ℕ, 1 <<< i = 2 ^ i := fun i => by rw [Nat.shiftLeft_eq, one_mul]
  have h_sumNat_eq : ∀ xs : List ℕ, khSumNatList xs = xs.sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [khSumNatList, ih]
  have h_sumNat_mask : ∀ xs : List ℕ, xs.Nodup →
      khSumNatList (xs.map (fun i => 1 <<< i)) = bitMask xs.toFinset := by
    intro xs hnd
    rw [h_sumNat_eq]
    induction xs with
    | nil => simp [bitMask]
    | cons x xs ih =>
        obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons, bitMask] at ih ⊢
        rw [Finset.sum_insert (mt List.mem_toFinset.mp hx), h_shift_pow, ih hnd']
  have h_geom_sum : ∀ K : ℕ, (∑ i ∈ Finset.range K, 2 ^ i) + 1 = 2 ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have h_mask_lt : ∀ (K : ℕ) (s : Finset ℕ),
      (∀ i ∈ s, i < K) → bitMask s < 1 <<< K := by
    intro K s hs
    have hsub : s ⊆ Finset.range K := fun i hi => Finset.mem_range.mpr (hs i hi)
    have hle : bitMask s ≤ ∑ i ∈ Finset.range K, 2 ^ i :=
      Finset.sum_le_sum_of_subset hsub
    have hg := h_geom_sum K
    rw [h_shift_pow]
    omega
  have h_mask_testBit : ∀ (s : Finset ℕ) (k : ℕ),
      khTestBit (bitMask s) k = decide (k ∈ s) := by
    intro s k
    let s_lt := s.filter (· < k)
    let s_ge := s.filter (fun i => ¬ i < k)
    have h_split1 : bitMask s = bitMask s_lt + bitMask s_ge :=
      (Finset.sum_filter_add_sum_filter_not s (· < k) (fun i => 2 ^ i)).symm
    let s_eq := s_ge.filter (· = k)
    let s_gt := s_ge.filter (fun i => ¬ i = k)
    have h_split2 : bitMask s_ge = bitMask s_eq + bitMask s_gt :=
      (Finset.sum_filter_add_sum_filter_not s_ge (· = k) (fun i => 2 ^ i)).symm
    have hR_lt : bitMask s_lt < 2 ^ k := by
      have := h_mask_lt k s_lt (fun i hi => (Finset.mem_filter.mp hi).2)
      rwa [h_shift_pow] at this
    have h_eq_val : bitMask s_eq = if k ∈ s then 2 ^ k else 0 := by
      by_cases hks : k ∈ s
      · have hs_eq : s_eq = {k} := by
          ext i
          simp only [s_eq, s_ge, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => by subst h; exact ⟨⟨hks, lt_irrefl _⟩, rfl⟩⟩
        simp [bitMask, hs_eq, hks]
      · have hs_eq : s_eq = ∅ := by
          ext i
          simp only [s_eq, s_ge, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hi_s, _⟩, rfl⟩; exact False.elim (hks hi_s)
          · intro h; simp at h
        simp [bitMask, hs_eq, hks]
    let Q : ℕ := ∑ i ∈ s_gt, 2 ^ (i - (k + 1))
    have h_gt_val : bitMask s_gt = 2 ^ k * (2 * Q) := by
      dsimp only [bitMask, Q]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      obtain ⟨hi_ge, h_ne⟩ := Finset.mem_filter.mp hi
      obtain ⟨_, h_nlt⟩ := Finset.mem_filter.mp hi_ge
      have h_ge1 : i = k + 1 + (i - (k + 1)) := by omega
      conv_lhs => rw [h_ge1]
      rw [pow_add, pow_succ]
      ring
    have h_tot : bitMask s = bitMask s_lt + 2 ^ k * ((if k ∈ s then 1 else 0) + 2 * Q) := by
      rw [h_split1, h_split2, h_eq_val, h_gt_val]
      split_ifs <;> ring
    unfold khTestBit
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, h_tot,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hR_lt, zero_add]
    by_cases hks : k ∈ s
    · have hm : ((1 + 2 * Q) % 2) = 1 := by omega
      simp [hks, hm]
    · have hm : ((0 + 2 * Q) % 2) = 0 := by omega
      simp [hks, hm]; rfl
  have h_mask_inj : ∀ s₁ s₂ : Finset ℕ, bitMask s₁ = bitMask s₂ ↔ s₁ = s₂ := by
    intro s₁ s₂
    refine ⟨fun heq => ?_, fun h => h ▸ rfl⟩
    ext k
    have ht : khTestBit (bitMask s₁) k = khTestBit (bitMask s₂) k := by rw [heq]
    rw [h_mask_testBit, h_mask_testBit] at ht
    by_cases h1 : k ∈ s₁ <;> by_cases h2 : k ∈ s₂
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · simp [h1, h2] at ht
    · simp [h1, h2] at ht
    · exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
  have h_mask_union : ∀ s₁ s₂ : Finset ℕ, Disjoint s₁ s₂ →
      bitMask s₁ + bitMask s₂ = bitMask (s₁ ∪ s₂) :=
    fun s₁ s₂ hd => (Finset.sum_union hd).symm
  have h_mask_erase : ∀ (s : Finset ℕ) (i : ℕ), i ∈ s →
      bitMask s - (1 <<< i) = bitMask (s.erase i) := by
    intro s i hi
    have hadd := Finset.add_sum_erase s (fun k => 2 ^ k) hi
    dsimp only [bitMask]
    rw [h_shift_pow]
    omega
  have h_tb_zero : ∀ m : ℕ, khTestBit m 0 = Nat.beq (m % 2) 1 := by
    intro m; unfold khTestBit; rw [Nat.shiftRight_zero, Nat.and_one_is_mod]
  have h_tb_succ : ∀ m i : ℕ, khTestBit m (i + 1) = khTestBit (m / 2) i := by
    intro m i; unfold khTestBit
    rw [Nat.add_comm i 1, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow m 1, pow_one]
  have h_tb_ext : ∀ K a b : ℕ, a < 2 ^ K → b < 2 ^ K →
      (∀ i < K, khTestBit a i = khTestBit b i) → a = b := by
    intro K
    induction K with
    | zero => intro a b ha hb _; simp at ha hb; omega
    | succ K ih =>
        intro a b ha hb htb
        rw [pow_succ] at ha hb
        have hdiv_eq : a / 2 = b / 2 := by
          apply ih (a / 2) (b / 2) (by omega) (by omega)
          intro i hi
          rw [← h_tb_succ, ← h_tb_succ]
          exact htb (i + 1) (by omega)
        have h0 := htb 0 (by omega)
        rw [h_tb_zero, h_tb_zero] at h0
        have hmod_eq : a % 2 = b % 2 := by
          rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;>
            rw [ha2, hb2] at h0 ⊢ <;> simp at h0 <;> rfl
        omega
  have h_mask_of_lt : ∀ K b : ℕ, b < 1 <<< K →
      bitMask ((Finset.range K).filter (fun i => khTestBit b i = true)) = b := by
    intro K b hb
    let T := (Finset.range K).filter (fun i => khTestBit b i = true)
    have hT_lt : bitMask T < 2 ^ K := by
      have := h_mask_lt K T (fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      rwa [h_shift_pow] at this
    rw [h_shift_pow] at hb
    apply h_tb_ext K (bitMask T) b hT_lt hb
    intro i hi
    rw [h_mask_testBit]
    simp only [T, Finset.mem_filter, Finset.mem_range, hi, true_and, decide_eq_true_eq]
    cases khTestBit b i <;> rfl

  let evalTr (L : List (ℕ × ℕ × ℕ)) (x0 x1 : ℕ) : ℚ :=
    ((L.filter (fun tr => Nat.beq tr.1 x0 && Nat.beq tr.2.1 x1)).map
      (fun tr => (tr.2.2 : ℚ))).sum
  have h_evalTr_append : ∀ L₁ L₂ x0 x1,
      evalTr (L₁ ++ L₂) x0 x1 = evalTr L₁ x0 x1 + evalTr L₂ x0 x1 := by
    intro L₁ L₂ x0 x1
    simp [evalTr, List.filter_append, List.map_append, List.sum_append]
  have h_sumNat_filterMap1 : ∀ {α : Type} (xs : List α) (P : α → Bool),
      khSumNatList (xs.filterMap (fun x => if P x then some 1 else none)) =
        (xs.filter P).length := by
    intro α xs P
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        cases hP : P x
        · simp [List.filterMap_cons, List.filter_cons, hP, ih]
        · simp [List.filterMap_cons, List.filter_cons, hP, khSumNatList, ih, Nat.add_comm]

  have h_block_g0 : ∀ (mA0 mA1 mFixed : KhMatching) (maskA b0 b1 : ℕ),
      B ≠ [] →
      IsBipartiteMatching B col mA0 →
      IsBipartiteMatching B col mA1 →
      IsBipartiteMatching B col mFixed →
      b0 < (1 <<< (khCyclesOfMatchings mA0 mFixed).length) →
      b1 < (1 <<< (khCyclesOfMatchings mA1 mFixed).length) →
      let cBot := khCyclesOfMatchings mA0 mFixed
      let cTop := khCyclesOfMatchings mA1 mFixed
      let cA := khCyclesOfMatchings mA0 mA1
      let R_cp (u v : ℕ) : Prop :=
        khPartner mA0 u = v ∨ khPartner mA1 u = v ∨ khPartner mFixed u = v
      ∃ (roots : List ℕ) (find : ℕ → ℕ) (repV : ℕ → ℕ),
        roots.Nodup ∧
        (∀ r ∈ roots, repV r ∈ B ∧ find (khCycleIdxOfPt cA (repV r)) = r) ∧
        (∀ x ∈ B, find (khCycleIdxOfPt cA x) ∈ roots) ∧
        (∀ x ∈ B, ∀ y ∈ B, find (khCycleIdxOfPt cA x) = find (khCycleIdxOfPt cA y) ↔
          Relation.EqvGen R_cp x y) ∧
        (∀ i < cA.length, ∀ x ∈ cA.getD i [], find i = find (khCycleIdxOfPt cA x)) ∧
        (∀ i < cBot.length, ∀ x ∈ cBot.getD i [],
          find (cA.length + mFixed.length + i) = find (khCycleIdxOfPt cA x)) ∧
        (∀ j < cTop.length, ∀ x ∈ cTop.getD j [],
          find (cA.length + mFixed.length + cBot.length + j) = find (khCycleIdxOfPt cA x)) ∧
        (let CapA (r : ℕ) := (Finset.range cA.length).filter (fun i => find i = r)
         let CapBot (r : ℕ) := (Finset.range cBot.length).filter
           (fun i => find (cA.length + mFixed.length + i) = r)
         let CupTop (r : ℕ) := (Finset.range cTop.length).filter
           (fun j => find (cA.length + mFixed.length + cBot.length + j) = r)
         let B_pos (r : ℕ) := B.toFinset.filter
           (fun x => col x = true ∧ find (khCycleIdxOfPt cA x) = r)
         (∀ r ∈ roots,
           (CapA r).card + (CapBot r).card + (CupTop r).card = (B_pos r).card + 2) →
         evalTr (khClosedPairBlock B mA0 maskA mA1 mFixed) b0 b1 =
           if ∀ r ∈ roots,
              ((CapA r).filter (fun i => khTestBit maskA i = true)).card +
              ((CapBot r).filter (fun i => khTestBit b0 i = false)).card +
              ((CupTop r).filter (fun j => khTestBit b1 j = true)).card = 1
           then 1 else 0) := by
    intro mA0 mA1 mFixed maskA b0 b1 hB_ne hmA0 hmA1 hmFix hb0 hb1
    let cBot := khCyclesOfMatchings mA0 mFixed
    let cTop := khCyclesOfMatchings mA1 mFixed
    let cA := khCyclesOfMatchings mA0 mA1
    let nA := cA.length
    let nF := mFixed.length
    let nBot := cBot.length
    let nTop := cTop.length
    let nVerts := nA + nF + nBot + nTop
    let fA (x : ℕ) : ℕ := khCycleIdxOfPt cA x
    let fixIdxOf (b : ℕ) : ℕ :=
      nA + (((List.range nF).find? (fun i =>
        let p := mFixed.getD i (0, 0)
        Nat.beq p.1 b || Nat.beq p.2 b)).getD 0)
    have hCA_all := hC2 mA0 mA1 hmA0 hmA1
    change (∀ k < nA, 1 ≤ (cA.getD k []).length ∧ List.Pairwise (· < ·) (cA.getD k []) ∧ ∀ x ∈ cA.getD k [], x ∈ B) ∧
      (∀ a ∈ B, fA a < nA ∧ a ∈ cA.getD (fA a) [] ∧ ∀ k < nA, a ∈ cA.getD k [] ↔ k = fA a) ∧
      (∀ a ∈ B, ∀ b ∈ B, fA a = fA b ↔ Relation.EqvGen (fun x y => khPartner mA0 x = y ∨ khPartner mA1 x = y) a b) at hCA_all
    obtain ⟨hCA_k, hCA_idx, hCA_eqv⟩ := hCA_all

    have hCBot_all := hC2 mA0 mFixed hmA0 hmFix
    change (∀ k < nBot, 1 ≤ (cBot.getD k []).length ∧ List.Pairwise (· < ·) (cBot.getD k []) ∧ ∀ x ∈ cBot.getD k [], x ∈ B) ∧
      (∀ a ∈ B, khCycleIdxOfPt cBot a < nBot ∧ a ∈ cBot.getD (khCycleIdxOfPt cBot a) [] ∧
        ∀ k < nBot, a ∈ cBot.getD k [] ↔ k = khCycleIdxOfPt cBot a) ∧
      (∀ a ∈ B, ∀ b ∈ B, khCycleIdxOfPt cBot a = khCycleIdxOfPt cBot b ↔
        Relation.EqvGen (fun x y => khPartner mA0 x = y ∨ khPartner mFixed x = y) a b) at hCBot_all
    obtain ⟨hCBot_k, hCBot_idx, hCBot_eqv⟩ := hCBot_all

    have hCTop_all := hC2 mA1 mFixed hmA1 hmFix
    change (∀ k < nTop, 1 ≤ (cTop.getD k []).length ∧ List.Pairwise (· < ·) (cTop.getD k []) ∧ ∀ x ∈ cTop.getD k [], x ∈ B) ∧
      (∀ a ∈ B, khCycleIdxOfPt cTop a < nTop ∧ a ∈ cTop.getD (khCycleIdxOfPt cTop a) [] ∧
        ∀ k < nTop, a ∈ cTop.getD k [] ↔ k = khCycleIdxOfPt cTop a) ∧
      (∀ a ∈ B, ∀ b ∈ B, khCycleIdxOfPt cTop a = khCycleIdxOfPt cTop b ↔
        Relation.EqvGen (fun x y => khPartner mA1 x = y ∨ khPartner mFixed x = y) a b) at hCTop_all
    obtain ⟨hCTop_k, hCTop_idx, hCTop_eqv⟩ := hCTop_all
    obtain ⟨hmF_nd, hB_len_mF, hmF_pairs, _, hmF_ex⟩ := h_match_props mFixed hmFix
    have hnF_pos : 0 < nF := by
      have hB_pos_len : 0 < B.length := List.length_pos_iff.mpr hB_ne
      omega

    have h_fixIdx_pair : ∀ (k : ℕ) (hk : k < nF),
        let p := mFixed[k]'hk
        fixIdxOf p.1 = nA + k ∧ fixIdxOf p.2 = nA + k := by
      intro k hk p
      have h_find_at : ∀ b : ℕ, (p.1 = b ∨ p.2 = b) →
          (List.range nF).find? (fun i =>
            let q := mFixed.getD i (0, 0)
            Nat.beq q.1 b || Nat.beq q.2 b) = some k := by
        intro b hb_end
        have hgetD_k : mFixed.getD k (0, 0) = p := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
        cases hf : (List.range nF).find? (fun i =>
            let q := mFixed.getD i (0, 0)
            Nat.beq q.1 b || Nat.beq q.2 b) with
        | none =>
            exfalso
            apply List.find?_eq_none.mp hf k (List.mem_range.mpr hk)
            rw [hgetD_k]
            rcases hb_end with rfl | rfl <;> simp
        | some i =>
            have hi_lt : i < nF := List.mem_range.mp (List.mem_of_find?_eq_some hf)
            have hi_sat := List.find?_some hf
            have hgetD_i : mFixed.getD i (0, 0) = mFixed[i]'hi_lt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; rfl
            rw [hgetD_i] at hi_sat
            have hi_or : (mFixed[i]'hi_lt).1 = b ∨ (mFixed[i]'hi_lt).2 = b := by
              rcases Bool.or_eq_true_iff.mp hi_sat with h1 | h2
              · exact Or.inl (Nat.eq_of_beq_eq_true h1)
              · exact Or.inr (Nat.eq_of_beq_eq_true h2)
            obtain ⟨_, _, hmF_uniq⟩ := h_flat_props mFixed
              ((h_sort_perm _).nodup_iff.mp (hmFix.2.1.symm ▸ hNodupB))
            have h_eq_p : mFixed[i]'hi_lt = mFixed[k]'hk :=
              hmF_uniq _ (List.getElem_mem hi_lt) _ (List.getElem_mem hk) b hi_or hb_end
            have hik : i = k := (hmF_nd.getElem_inj_iff).mp h_eq_p
            exact congrArg some hik
      refine ⟨?_, ?_⟩
      · dsimp only [fixIdxOf]; rw [h_find_at p.1 (Or.inl rfl)]; rfl
      · dsimp only [fixIdxOf]; rw [h_find_at p.2 (Or.inr rfl)]; rfl

    have h_fixIdx_lt : ∀ b : ℕ, fixIdxOf b < nA + nF := by
      intro b
      dsimp only [fixIdxOf]
      cases hf : (List.range nF).find? (fun i =>
          let p := mFixed.getD i (0, 0); Nat.beq p.1 b || Nat.beq p.2 b) with
      | none => simp only [Option.getD_none]; omega
      | some i =>
          have hi : i < nF := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          simp only [Option.getD_some]; omega

    have h_fixIdx_partner : ∀ b ∈ B, fixIdxOf (khPartner mFixed b) = fixIdxOf b := by
      intro b hb
      obtain ⟨p, hp, hpb⟩ := hmF_ex b hb
      obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem hp
      obtain ⟨hf1, hf2⟩ := h_fixIdx_pair k hk
      obtain ⟨_, _, _, _, hpt1, hpt2⟩ := hmF_pairs p hp
      rw [← hpk] at hpb hpt1 hpt2
      rcases hpb with rfl | rfl
      · rw [hpt1, hf1, hf2]
      · rw [hpt2, hf1, hf2]

    let ufStep (p : List ℕ) (e : ℕ × ℕ) : List ℕ := khUfUnion p e.1 e.2
    have h_fold_map : ∀ {α : Type} (xs : List α) (g1 g2 : α → ℕ) (init : List ℕ),
        xs.foldl (fun p x => khUfUnion p (g1 x) (g2 x)) init =
          (xs.map (fun x => (g1 x, g2 x))).foldl ufStep init := by
      intro α xs g1 g2
      induction xs with
      | nil => intro _; rfl
      | cons x xs ih => intro init; exact ih (khUfUnion init (g1 x) (g2 x))
    have h_fold_flat : ∀ {α : Type} (xs : List α) (F : α → List (ℕ × ℕ)) (init : List ℕ),
        xs.foldl (fun p x => (F x).foldl ufStep p) init =
          (xs.flatMap F).foldl ufStep init := by
      intro α xs F
      induction xs with
      | nil => intro _; rfl
      | cons x xs ih =>
          intro init
          simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append, ih]

    let pairs1 := B.map (fun b => (fA b, fixIdxOf b))
    let pairs2 := (List.range nBot).flatMap (fun i =>
      (cBot.getD i []).map (fun b => (nA + nF + i, fA b)))
    let pairs3 := (List.range nTop).flatMap (fun j =>
      (cTop.getD j []).map (fun b => (nA + nF + nBot + j, fA b)))
    let pairsCP := pairs1 ++ pairs2 ++ pairs3

    let par0 := List.range nVerts
    let par1 := B.foldl (fun p b => khUfUnion p (khCycleIdxOfPt cA b) (fixIdxOf b)) par0
    let par2 := (List.range nBot).foldl (fun p i =>
      (cBot.getD i []).foldl (fun p' b => khUfUnion p' (nA + nF + i) (khCycleIdxOfPt cA b)) p) par1
    let par3 := (List.range nTop).foldl (fun p j =>
      (cTop.getD j []).foldl (fun p' b => khUfUnion p' (nA + nF + nBot + j) (khCycleIdxOfPt cA b)) p) par2

    have h_par3_eq : par3 = pairsCP.foldl ufStep (List.range nVerts) := by
      have hp1 : par1 = pairs1.foldl ufStep par0 :=
        h_fold_map B fA fixIdxOf par0
      have hp2 : par2 = (pairs1 ++ pairs2).foldl ufStep par0 := by
        dsimp only [par2]
        have h_cong : (List.range nBot).foldl (fun p i =>
            (cBot.getD i []).foldl (fun p' b => khUfUnion p' (nA + nF + i) (fA b)) p) par1 =
          (List.range nBot).foldl (fun p i =>
            ((cBot.getD i []).map (fun b => (nA + nF + i, fA b))).foldl ufStep p) par1 := by
          congr 1; funext p i; exact h_fold_map (cBot.getD i []) (fun _ => nA + nF + i) fA p
        rw [h_cong, h_fold_flat, hp1, ← List.foldl_append]
      dsimp only [par3]
      have h_cong3 : (List.range nTop).foldl (fun p j =>
          (cTop.getD j []).foldl (fun p' b => khUfUnion p' (nA + nF + nBot + j) (fA b)) p) par2 =
        (List.range nTop).foldl (fun p j =>
          ((cTop.getD j []).map (fun b => (nA + nF + nBot + j, fA b))).foldl ufStep p) par2 := by
        congr 1; funext p j; exact h_fold_map (cTop.getD j []) (fun _ => nA + nF + nBot + j) fA p
      rw [h_cong3, h_fold_flat, hp2, ← List.foldl_append]

    have h_pairs_lt : ∀ e ∈ pairsCP, e.1 < nVerts ∧ e.2 < nVerts := by
      intro e he
      rcases List.mem_append.mp he with he12 | he3
      · rcases List.mem_append.mp he12 with he1 | he2
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he1
          have h1 := (hCA_idx b hb).1
          have h2 := h_fixIdx_lt b
          exact ⟨by omega, by omega⟩
        · obtain ⟨i, hi_r, he_m⟩ := List.mem_flatMap.mp he2
          have hi : i < nBot := List.mem_range.mp hi_r
          obtain ⟨b, hb_i, rfl⟩ := List.mem_map.mp he_m
          have hb_B : b ∈ B := (hCBot_k i hi).2.2 b hb_i
          have h2 := (hCA_idx b hb_B).1
          exact ⟨by omega, by omega⟩
      · obtain ⟨j, hj_r, he_m⟩ := List.mem_flatMap.mp he3
        have hj : j < nTop := List.mem_range.mp hj_r
        obtain ⟨b, hb_j, rfl⟩ := List.mem_map.mp he_m
        have hb_B : b ∈ B := (hCTop_k j hj).2.2 b hb_j
        have h2 := (hCA_idx b hb_B).1
        exact ⟨by omega, by omega⟩

    let find (v : ℕ) : ℕ := khUfFindAux par3 nVerts v
    have h_uf : ∀ x < nVerts,
        find x < nVerts ∧ find (find x) = find x ∧
        ∀ y < nVerts, (find x = find y ↔ Relation.EqvGen (fun a b => (a, b) ∈ pairsCP) x y) := by
      intro x hx
      have := hUF nVerts pairsCP h_pairs_lt x hx
      simpa only [find, h_par3_eq] using this

    let vRoot : List ℕ := (List.range nVerts).map find
    let roots : List ℕ := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
    have h_vRoot_getD : ∀ v < nVerts, ∀ d : ℕ, vRoot.getD v d = find v := by
      intro v hv d
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [vRoot, hv])]
      simp [vRoot]
    have h_roots_nd : roots.Nodup := List.Nodup.filter _ List.nodup_range
    have h_mem_roots : ∀ r : ℕ, r ∈ roots ↔ r < nVerts ∧ find r = r := by
      intro r
      simp only [roots, List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨hr, hbeq⟩
        rw [h_vRoot_getD r hr r] at hbeq
        exact ⟨hr, Nat.eq_of_beq_eq_true hbeq⟩
      · rintro ⟨hr, hfr⟩
        rw [h_vRoot_getD r hr r, hfr]
        exact ⟨hr, by simp⟩
    have h_find_in_roots : ∀ v < nVerts, find v ∈ roots := by
      intro v hv
      obtain ⟨hf_lt, hf_idem, _⟩ := h_uf v hv
      exact (h_mem_roots (find v)).mpr ⟨hf_lt, hf_idem⟩

    have h_headD_mem : ∀ cs : List ℕ, 1 ≤ cs.length → cs.headD 0 ∈ cs := by
      intro cs hlen
      cases cs with
      | nil => simp at hlen
      | cons c tl => exact List.mem_cons_self

    have h_find_pair : ∀ (a b : ℕ), (a, b) ∈ pairsCP → find a = find b := by
      intro a b hab
      obtain ⟨ha, hb⟩ := h_pairs_lt (a, b) hab
      exact ((h_uf a ha).2.2 b hb).mpr (Relation.EqvGen.rel a b hab)

    have h_find_cA : ∀ i < nA, ∀ x ∈ cA.getD i [], find i = find (fA x) := by
      intro i hi x hx
      have hx_B : x ∈ B := (hCA_k i hi).2.2 x hx
      have h_idx_eq : i = fA x := ((hCA_idx x hx_B).2.2 i hi).mp hx
      rw [h_idx_eq]
    have h_find_cBot : ∀ i < nBot, ∀ x ∈ cBot.getD i [], find (nA + nF + i) = find (fA x) := by
      intro i hi x hx
      apply h_find_pair
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨x, hx, rfl⟩⟩))
    have h_find_cTop : ∀ j < nTop, ∀ x ∈ cTop.getD j [], find (nA + nF + nBot + j) = find (fA x) := by
      intro j hj x hx
      apply h_find_pair
      exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨x, hx, rfl⟩⟩)

    let R_cp (u v : ℕ) : Prop :=
      khPartner mA0 u = v ∨ khPartner mA1 u = v ∨ khPartner mFixed u = v
    have hRcp_mem : ∀ u v, R_cp u v → (u ∈ B ↔ v ∈ B) := by
      rintro u v (rfl | rfl | rfl)
      · exact (hPartner_mem mA0 hmA0 u).symm
      · exact (hPartner_mem mA1 hmA1 u).symm
      · exact (hPartner_mem mFixed hmFix u).symm

    have h_eqv_to_find : ∀ x ∈ B, ∀ y ∈ B, Relation.EqvGen R_cp x y → find (fA x) = find (fA y) := by
      have h_step : ∀ u ∈ B, ∀ v : ℕ, R_cp u v → find (fA u) = find (fA v) := by
        intro u hu v huv
        rcases huv with rfl | rfl | rfl
        · have hv : khPartner mA0 u ∈ B := (hPartner_mem mA0 hmA0 u).mpr hu
          have heq : fA u = fA (khPartner mA0 u) :=
            (hCA_eqv u hu _ hv).mpr (Relation.EqvGen.rel _ _ (Or.inl rfl))
          rw [heq]
        · have hv : khPartner mA1 u ∈ B := (hPartner_mem mA1 hmA1 u).mpr hu
          have heq : fA u = fA (khPartner mA1 u) :=
            (hCA_eqv u hu _ hv).mpr (Relation.EqvGen.rel _ _ (Or.inr rfl))
          rw [heq]
        · have hv : khPartner mFixed u ∈ B := (hPartner_mem mFixed hmFix u).mpr hu
          have hp_u : (fA u, fixIdxOf u) ∈ pairsCP :=
            List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩))
          have hp_v : (fA (khPartner mFixed u), fixIdxOf (khPartner mFixed u)) ∈ pairsCP :=
            List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hv, rfl⟩))
          rw [h_find_pair _ _ hp_u, h_find_pair _ _ hp_v, h_fixIdx_partner u hu]
      have h_ind : ∀ x y : ℕ, Relation.EqvGen R_cp x y →
          (x ∈ B ↔ y ∈ B) ∧ (x ∈ B → find (fA x) = find (fA y)) := by
        intro x y hxy
        induction hxy with
        | rel a b hab => exact ⟨hRcp_mem a b hab, fun ha => h_step a ha b hab⟩
        | refl _ => exact ⟨Iff.rfl, fun _ => rfl⟩
        | symm _ _ _ ih => exact ⟨ih.1.symm, fun hb => (ih.2 (ih.1.mpr hb)).symm⟩
        | trans _ _ _ _ _ ih1 ih2 =>
            exact ⟨ih1.1.trans ih2.1, fun ha => (ih1.2 ha).trans (ih2.2 (ih1.1.mp ha))⟩
      intro x hx y _ hxy
      exact (h_ind x y hxy).2 hx

    let repV (v : ℕ) : ℕ :=
      if v < nA then (cA.getD v []).headD 0
      else if v < nA + nF then (mFixed.getD (v - nA) (0, 0)).1
      else if v < nA + nF + nBot then (cBot.getD (v - nA - nF) []).headD 0
      else (cTop.getD (v - nA - nF - nBot) []).headD 0

    have h_repV_spec : ∀ v < nVerts, repV v ∈ B ∧ find v = find (fA (repV v)) := by
      intro v hv
      dsimp only [repV]
      split_ifs with h1 h2 h3
      · have hm := h_headD_mem _ (hCA_k v h1).1
        exact ⟨(hCA_k v h1).2.2 _ hm, h_find_cA v h1 _ hm⟩
      · have hk : v - nA < nF := by omega
        have hget : mFixed.getD (v - nA) (0, 0) = mFixed[v - nA]'hk := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
        rw [hget]
        have hp_B : (mFixed[v - nA]'hk).1 ∈ B := (hmF_pairs _ (List.getElem_mem hk)).1
        have hfix_eq : fixIdxOf (mFixed[v - nA]'hk).1 = v := by
          have := (h_fixIdx_pair (v - nA) hk).1
          omega
        have hp1 : (fA (mFixed[v - nA]'hk).1, fixIdxOf (mFixed[v - nA]'hk).1) ∈ pairsCP :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hp_B, rfl⟩))
        have hfv : find v = find (fA (mFixed[v - nA]'hk).1) :=
          (congrArg find hfix_eq.symm).trans (h_find_pair _ _ hp1).symm
        exact ⟨hp_B, hfv⟩
      · have hi : v - nA - nF < nBot := by omega
        have hm := h_headD_mem _ (hCBot_k _ hi).1
        have hv_eq : v = nA + nF + (v - nA - nF) := by omega
        refine ⟨(hCBot_k _ hi).2.2 _ hm, ?_⟩
        conv_lhs => rw [hv_eq]
        exact h_find_cBot _ hi _ hm
      · have hj : v - nA - nF - nBot < nTop := by omega
        have hm := h_headD_mem _ (hCTop_k _ hj).1
        have hv_eq : v = nA + nF + nBot + (v - nA - nF - nBot) := by omega
        refine ⟨(hCTop_k _ hj).2.2 _ hm, ?_⟩
        conv_lhs => rw [hv_eq]
        exact h_find_cTop _ hj _ hm

    have h_lift01 : ∀ u w : ℕ,
        Relation.EqvGen (fun x y => khPartner mA0 x = y ∨ khPartner mA1 x = y) u w →
        Relation.EqvGen R_cp u w := by
      intro u w h
      induction h with
      | rel a b hab =>
          rcases hab with rfl | rfl
          · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
          · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

    have h_lift_bot : ∀ u w : ℕ,
        Relation.EqvGen (fun x y => khPartner mA0 x = y ∨ khPartner mFixed x = y) u w →
        Relation.EqvGen R_cp u w := by
      intro u w h
      induction h with
      | rel a b hab =>
          rcases hab with rfl | rfl
          · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
          · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

    have h_lift_top : ∀ u w : ℕ,
        Relation.EqvGen (fun x y => khPartner mA1 x = y ∨ khPartner mFixed x = y) u w →
        Relation.EqvGen R_cp u w := by
      intro u w h
      induction h with
      | rel a b hab =>
          rcases hab with rfl | rfl
          · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
          · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

    have h_fA_rep : ∀ x ∈ B, Relation.EqvGen R_cp x (repV (fA x)) := by
      intro x hx
      have hlt := (hCA_idx x hx).1
      have hrep_eq : repV (fA x) = (cA.getD (fA x) []).headD 0 := by
        dsimp only [repV]; rw [if_pos hlt]
      have hm := h_headD_mem _ (hCA_k (fA x) hlt).1
      have hm_B := (hCA_k (fA x) hlt).2.2 _ hm
      have hfA_eq : fA x = fA ((cA.getD (fA x) []).headD 0) :=
        ((hCA_idx _ hm_B).2.2 (fA x) hlt).mp hm
      rw [hrep_eq]
      exact h_lift01 x _ ((hCA_eqv x hx _ hm_B).mp hfA_eq)

    have h_pairs_to_eqv : ∀ a b : ℕ, (a, b) ∈ pairsCP → Relation.EqvGen R_cp (repV a) (repV b) := by
      intro a b hab
      rcases List.mem_append.mp hab with hab12 | hab3
      · rcases List.mem_append.mp hab12 with hab1 | hab2
        · obtain ⟨x, hx, heq⟩ := List.mem_map.mp hab1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          obtain ⟨p, hp, hpx⟩ := hmF_ex x hx
          obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem hp
          obtain ⟨hf1, hf2⟩ := h_fixIdx_pair k hk
          have hfix_x : fixIdxOf x = nA + k := by
            rw [← hpk] at hpx
            rcases hpx with rfl | rfl
            · exact hf1
            · exact hf2
          have hrep_fix : repV (fixIdxOf x) = p.1 := by
            rw [hfix_x]
            dsimp only [repV]
            rw [if_neg (by omega), if_pos (by omega)]
            simp only [Nat.add_sub_cancel_left]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hpk]
          rw [hrep_fix]
          have hxp1 : Relation.EqvGen R_cp x p.1 := by
            rcases hpx with rfl | rfl
            · exact Relation.EqvGen.refl _
            · have hpt2 := (hmF_pairs p hp).2.2.2.2.2
              rw [← hpt2]
              exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h_fA_rep x hx)) hxp1
        · obtain ⟨i, hi_r, hm_e⟩ := List.mem_flatMap.mp hab2
          have hi : i < nBot := List.mem_range.mp hi_r
          obtain ⟨x, hx_i, heq⟩ := List.mem_map.mp hm_e
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hx_B := (hCBot_k i hi).2.2 x hx_i
          have hrep_bot : repV (nA + nF + i) = (cBot.getD i []).headD 0 := by
            dsimp only [repV]
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            have hsub : nA + nF + i - nA - nF = i := by omega
            rw [hsub]
          rw [hrep_bot]
          have hm := h_headD_mem _ (hCBot_k i hi).1
          have hm_B := (hCBot_k i hi).2.2 _ hm
          have hidx_eq : khCycleIdxOfPt cBot ((cBot.getD i []).headD 0) = khCycleIdxOfPt cBot x := by
            have h1 := ((hCBot_idx _ hm_B).2.2 i hi).mp hm
            have h2 := ((hCBot_idx x hx_B).2.2 i hi).mp hx_i
            omega
          exact Relation.EqvGen.trans _ _ _
            (h_lift_bot _ x ((hCBot_eqv _ hm_B x hx_B).mp hidx_eq)) (h_fA_rep x hx_B)
      · obtain ⟨j, hj_r, hm_e⟩ := List.mem_flatMap.mp hab3
        have hj : j < nTop := List.mem_range.mp hj_r
        obtain ⟨x, hx_j, heq⟩ := List.mem_map.mp hm_e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hx_B := (hCTop_k j hj).2.2 x hx_j
        have hrep_top : repV (nA + nF + nBot + j) = (cTop.getD j []).headD 0 := by
          dsimp only [repV]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have hsub : nA + nF + nBot + j - nA - nF - nBot = j := by omega
          rw [hsub]
        rw [hrep_top]
        have hm := h_headD_mem _ (hCTop_k j hj).1
        have hm_B := (hCTop_k j hj).2.2 _ hm
        have hidx_eq : khCycleIdxOfPt cTop ((cTop.getD j []).headD 0) = khCycleIdxOfPt cTop x := by
          have h1 := ((hCTop_idx _ hm_B).2.2 j hj).mp hm
          have h2 := ((hCTop_idx x hx_B).2.2 j hj).mp hx_j
          omega
        exact Relation.EqvGen.trans _ _ _
          (h_lift_top _ x ((hCTop_eqv _ hm_B x hx_B).mp hidx_eq)) (h_fA_rep x hx_B)

    have h_find_iff_eqv : ∀ x ∈ B, ∀ y ∈ B,
        find (fA x) = find (fA y) ↔ Relation.EqvGen R_cp x y := by
      intro x hx y hy
      refine ⟨?_, h_eqv_to_find x hx y hy⟩
      intro hf_eq
      have hfx_lt : fA x < nVerts := by have := (hCA_idx x hx).1; omega
      have hfy_lt : fA y < nVerts := by have := (hCA_idx y hy).1; omega
      have heqv_uf := ((h_uf (fA x) hfx_lt).2.2 (fA y) hfy_lt).mp hf_eq
      have h_uf_ind : ∀ u v : ℕ, Relation.EqvGen (fun a b => (a, b) ∈ pairsCP) u v →
          Relation.EqvGen R_cp (repV u) (repV v) := by
        intro u v huv
        induction huv with
        | rel a b hab => exact h_pairs_to_eqv a b hab
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      exact Relation.EqvGen.trans _ _ _ (h_fA_rep x hx)
        (Relation.EqvGen.trans _ _ _ (h_uf_ind _ _ heqv_uf) (Relation.EqvGen.symm _ _ (h_fA_rep y hy)))

    refine ⟨roots, find, repV, h_roots_nd, ?_, ?_, h_find_iff_eqv, h_find_cA, h_find_cBot, h_find_cTop, ?_⟩
    · intro r hr
      obtain ⟨hr_lt, hfr⟩ := (h_mem_roots r).mp hr
      obtain ⟨hrep_B, hrep_f⟩ := h_repV_spec r hr_lt
      exact ⟨hrep_B, hrep_f.symm.trans hfr⟩
    · intro x hx
      exact h_find_in_roots (fA x) (by have := (hCA_idx x hx).1; omega)
    · change (let CapA (r : ℕ) := (Finset.range nA).filter (fun i => find i = r)
              let CapBot (r : ℕ) := (Finset.range nBot).filter (fun i => find (nA + nF + i) = r)
              let CupTop (r : ℕ) := (Finset.range nTop).filter (fun j => find (nA + nF + nBot + j) = r)
              let B_pos (r : ℕ) := B.toFinset.filter (fun x => col x = true ∧ find (fA x) = r)
              (∀ r ∈ roots, (CapA r).card + (CapBot r).card + (CupTop r).card = (B_pos r).card + 2) →
              evalTr (khClosedPairBlock B mA0 maskA mA1 mFixed) b0 b1 =
                if ∀ r ∈ roots,
                   ((CapA r).filter (fun i => khTestBit maskA i = true)).card +
                   ((CapBot r).filter (fun i => khTestBit b0 i = false)).card +
                   ((CupTop r).filter (fun j => khTestBit b1 j = true)).card = 1
                then 1 else 0)
      intro CapA CapBot CupTop B_pos h_euler
      have h_nodup_filter_card : ∀ (xs : List ℕ) (P : ℕ → Bool), xs.Nodup →
          (xs.filter P).length = (xs.toFinset.filter (fun x => P x = true)).card := by
        intro xs P hnd
        rw [← List.toFinset_card_of_nodup (hnd.filter P)]
        congr 1
        ext x
        simp [List.mem_toFinset, List.mem_filter]

      have h_eCnt_eq : ∀ r ∈ roots,
          ((B.map (fun b => vRoot.getD (fA b) 0)).filter (Nat.beq r)).length =
            2 * (B_pos r).card := by
        intro r _
        rw [List.filter_map, List.length_map, Function.comp_def]
        have hf_eq : B.filter (fun b => Nat.beq r (vRoot.getD (fA b) 0)) =
            B.filter (fun b => decide (find (fA b) = r)) := by
          apply List.filter_congr
          intro b hb
          have hlt : fA b < nVerts := by have := (hCA_idx b hb).1; omega
          rw [h_vRoot_getD (fA b) hlt 0]
          by_cases h : find (fA b) = r
          · subst h; simp
          · rw [h_beq_f r _ (Ne.symm h)]; simp [h]
        rw [hf_eq, h_nodup_filter_card B _ hNodupB]
        let Br := B.toFinset.filter (fun x => find (fA x) = r)
        have h_card_Br : (B.toFinset.filter (fun x => decide (find (fA x) = r) = true)).card =
            Br.card := by
          congr 1
        rw [h_card_Br]
        have h_split_col : (Br.filter (fun x => col x = true)).card +
            (Br.filter (fun x => ¬ col x = true)).card = Br.card :=
          Finset.card_filter_add_card_filter_not _
        have h_pos_eq : Br.filter (fun x => col x = true) = B_pos r := by
          ext x; simp only [Br, B_pos, Finset.mem_filter]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        have h_neg_card : (Br.filter (fun x => ¬ col x = true)).card = (B_pos r).card := by
          apply Finset.card_bij (fun x _ => khPartner mFixed x)
          · intro x hx
            obtain ⟨hxBr, hxcol⟩ := Finset.mem_filter.mp hx
            obtain ⟨hxB, hxf⟩ := Finset.mem_filter.mp hxBr
            have hx_inB : x ∈ B := List.mem_toFinset.mp hxB
            have hp_inB : khPartner mFixed x ∈ B := (hPartner_mem mFixed hmFix x).mpr hx_inB
            have hp_col : col (khPartner mFixed x) = true := by
              rw [hPartner_col mFixed hmFix x hx_inB]
              cases hcx : col x
              · rfl
              · exact False.elim (hxcol hcx)
            have hp_f : find (fA (khPartner mFixed x)) = r := by
              rw [← hxf]; symm
              exact h_eqv_to_find x hx_inB _ hp_inB (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl)))
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp_inB, hp_col, hp_f⟩
          · intro x₁ _ x₂ _ heq
            have h1 := congrArg (khPartner mFixed) heq
            simpa only [hPartner_inv mFixed hmFix] using h1
          · intro y hy
            obtain ⟨hyB, hycol, hyf⟩ := Finset.mem_filter.mp hy
            have hy_inB : y ∈ B := List.mem_toFinset.mp hyB
            have hp_inB : khPartner mFixed y ∈ B := (hPartner_mem mFixed hmFix y).mpr hy_inB
            refine ⟨khPartner mFixed y, ?_, hPartner_inv mFixed hmFix y⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp_inB, ?_⟩, ?_⟩
            · rw [← hyf]; symm
              exact h_eqv_to_find y hy_inB _ hp_inB (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl)))
            · rw [hPartner_col mFixed hmFix y hy_inB, hycol]; simp
        rw [← h_split_col, h_pos_eq, h_neg_card]; omega

      have h_vCnt_eq : ∀ r ∈ roots,
          ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length =
            (CapA r).card + (B_pos r).card + (CapBot r).card + (CupTop r).card := by
        intro r _
        have hf_eq : (List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r) =
            (List.range nVerts).filter (fun v => decide (find v = r)) := by
          apply List.filter_congr
          intro v hv
          rw [h_vRoot_getD v (List.mem_range.mp hv) 0]
          by_cases h : find v = r
          · subst h; simp
          · rw [h_beq_f _ _ h]; simp [h]
        rw [hf_eq, h_nodup_filter_card _ _ List.nodup_range, List.toFinset_range]
        let Vr := (Finset.range nVerts).filter (fun v => find v = r)
        have hVr_eq : ((Finset.range nVerts).filter (fun v => decide (find v = r) = true)) = Vr := by
          ext v; simp [Vr]
        rw [hVr_eq]
        let V1 := Vr.filter (· < nA)
        let V234 := Vr.filter (fun v => ¬ v < nA)
        let V2 := V234.filter (· < nA + nF)
        let V34 := V234.filter (fun v => ¬ v < nA + nF)
        let V3 := V34.filter (· < nA + nF + nBot)
        let V4 := V34.filter (fun v => ¬ v < nA + nF + nBot)
        have hc1 : Vr.card = V1.card + V234.card :=
          (Finset.card_filter_add_card_filter_not _).symm
        have hc2 : V234.card = V2.card + V34.card :=
          (Finset.card_filter_add_card_filter_not _).symm
        have hc3 : V34.card = V3.card + V4.card :=
          (Finset.card_filter_add_card_filter_not _).symm
        have hV1 : V1 = CapA r := by
          ext v; simp only [V1, Vr, CapA, Finset.mem_filter, Finset.mem_range]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by omega, h.2⟩, h.1⟩⟩
        have hV3 : V3.card = (CapBot r).card := by
          symm
          apply Finset.card_bij (fun i _ => nA + nF + i)
          · intro i hi
            obtain ⟨hi_lt, hif⟩ := Finset.mem_filter.mp hi
            have hi' := Finset.mem_range.mp hi_lt
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hif⟩, by omega⟩, by omega⟩, by omega⟩
          · intro i₁ _ i₂ _ h; omega
          · intro v hv
            obtain ⟨⟨⟨⟨hv_lt, hvf⟩, hge1⟩, hge2⟩, hlt3⟩ :=
              (Finset.mem_filter.mp hv).imp_left (fun h =>
                (Finset.mem_filter.mp h).imp_left (fun h' =>
                  (Finset.mem_filter.mp h').imp_left (fun h'' =>
                    (Finset.mem_filter.mp h'').imp_left Finset.mem_range.mp)))
            refine ⟨v - nA - nF, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
            have heq : nA + nF + (v - nA - nF) = v := by omega
            rw [heq, hvf]
        have hV4 : V4.card = (CupTop r).card := by
          symm
          apply Finset.card_bij (fun j _ => nA + nF + nBot + j)
          · intro j hj
            obtain ⟨hj_lt, hjf⟩ := Finset.mem_filter.mp hj
            have hj' := Finset.mem_range.mp hj_lt
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjf⟩, by omega⟩, by omega⟩, by omega⟩
          · intro j₁ _ j₂ _ h; omega
          · intro v hv
            obtain ⟨⟨⟨⟨hv_lt, hvf⟩, hge1⟩, hge2⟩, hge3⟩ :=
              (Finset.mem_filter.mp hv).imp_left (fun h =>
                (Finset.mem_filter.mp h).imp_left (fun h' =>
                  (Finset.mem_filter.mp h').imp_left (fun h'' =>
                    (Finset.mem_filter.mp h'').imp_left Finset.mem_range.mp)))
            refine ⟨v - nA - nF - nBot, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
            have heq : nA + nF + nBot + (v - nA - nF - nBot) = v := by omega
            rw [heq, hvf]
        have hV2 : V2.card = (B_pos r).card := by
          apply Finset.card_bij (fun v hv =>
            let p := mFixed.getD (v - nA) (0, 0)
            if col p.1 then p.1 else p.2)
          · intro v hv
            obtain ⟨⟨⟨_, hvf⟩, hge1⟩, hlt2⟩ :=
              (Finset.mem_filter.mp hv).imp_left (fun h =>
                (Finset.mem_filter.mp h).imp_left Finset.mem_filter.mp)
            have hk : v - nA < nF := by omega
            have hget : mFixed.getD (v - nA) (0, 0) = mFixed[v - nA]'hk := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
            dsimp only; rw [hget]
            let p := mFixed[v - nA]'hk
            obtain ⟨hp1B, hp2B, _, hpcol, hpt1, _⟩ := hmF_pairs p (List.getElem_mem hk)
            have hv_eq : v = nA + (v - nA) := by omega
            have hrep_v : repV v = p.1 := by
              dsimp only [repV]; rw [if_neg hge1, if_pos hlt2, hget]
            have hf_p1 : find (fA p.1) = r := by
              have := (h_repV_spec v (by omega)).2
              rw [hrep_v] at this; exact this.symm.trans hvf
            cases hcp1 : col p.1
            · have hcp2 : col p.2 = true := by
                cases h2 : col p.2
                · exact False.elim (hpcol (hcp1.trans h2.symm))
                · rfl
              have hf_p2 : find (fA p.2) = r :=
                (h_eqv_to_find p.1 hp1B p.2 hp2B (Relation.EqvGen.rel _ _ (Or.inr (Or.inr hpt1)))).symm.trans hf_p1
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp2B, hcp2, hf_p2⟩
            · simp only [↓reduceIte]
              exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp1B, hcp1, hf_p1⟩
          · intro v₁ hv₁ v₂ hv₂ heq
            obtain ⟨⟨_, hge1_1⟩, hlt2_1⟩ :=
              (Finset.mem_filter.mp hv₁).imp_left Finset.mem_filter.mp
            obtain ⟨⟨_, hge1_2⟩, hlt2_2⟩ :=
              (Finset.mem_filter.mp hv₂).imp_left Finset.mem_filter.mp
            have hk1 : v₁ - nA < nF := by omega
            have hk2 : v₂ - nA < nF := by omega
            have hg1 : mFixed.getD (v₁ - nA) (0, 0) = mFixed[v₁ - nA]'hk1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1]; rfl
            have hg2 : mFixed.getD (v₂ - nA) (0, 0) = mFixed[v₂ - nA]'hk2 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]; rfl
            dsimp only at heq; rw [hg1, hg2] at heq
            let p1 := mFixed[v₁ - nA]'hk1
            let p2 := mFixed[v₂ - nA]'hk2
            let x := if col p1.1 then p1.1 else p1.2
            have hp1_end : p1.1 = x ∨ p1.2 = x := by dsimp only [p1, x]; split_ifs <;> simp
            have hp2_end : p2.1 = x ∨ p2.2 = x := by dsimp only [p1, p2, x]; rw [heq]; split_ifs <;> simp
            obtain ⟨_, _, hmF_uniq⟩ := h_flat_props mFixed
              ((h_sort_perm _).nodup_iff.mp (hmFix.2.1.symm ▸ hNodupB))
            have hp_eq := hmF_uniq p1 (List.getElem_mem hk1) p2 (List.getElem_mem hk2) x hp1_end hp2_end
            have hk_eq : v₁ - nA = v₂ - nA := (hmF_nd.getElem_inj_iff).mp hp_eq
            omega
          · intro y hy
            obtain ⟨hyB, hycol, hyf⟩ := Finset.mem_filter.mp hy
            have hy_inB : y ∈ B := List.mem_toFinset.mp hyB
            obtain ⟨p, hp, hpy⟩ := hmF_ex y hy_inB
            obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem hp
            obtain ⟨hp1B, hp2B, _, hpcol, hpt1, _⟩ := hmF_pairs p hp
            have hf_p1 : find (fA p.1) = r := by
              rcases hpy with rfl | rfl
              · exact hyf
              · rw [← hyf]; exact h_eqv_to_find p.1 hp1B p.2 hp2B
                  (hpt1 ▸ Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl)))
            have hfind_v : find (nA + k) = r := by
              have hrep_k : repV (nA + k) = p.1 := by
                dsimp only [repV]; rw [if_neg (by omega), if_pos (by omega)]
                simp only [Nat.add_sub_cancel_left]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hpk]
              have := (h_repV_spec (nA + k) (by omega)).2
              rw [hrep_k] at this; exact this.trans hf_p1
            refine ⟨nA + k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hfind_v⟩, by omega⟩, by omega⟩, ?_⟩
            dsimp only
            simp only [Nat.add_sub_cancel_left]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hpk]
            rcases hpy with rfl | rfl
            · simp [hycol]
            · have hcp1 : col p.1 = false := by
                cases h1 : col p.1
                · rfl
                · exact False.elim (hpcol (h1.trans hycol.symm))
              simp [hcp1]
        rw [hc1, hc2, hc3, hV1, hV2, hV3, hV4]; omega

      let stepFn (entries : List (ℕ × ℕ × ℕ)) (r : ℕ) : List (ℕ × ℕ × ℕ) :=
        if entries.isEmpty then []
        else
          let vCnt := ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
          let eCnt := ((B.map (fun b => vRoot.getD (fA b) 0)).filter (Nat.beq r)).length
          if Nat.blt (2 + eCnt) vCnt then []
          else
            let twoG := (2 + eCnt) - vCnt
            if !Nat.beq (twoG &&& 1) 0 then []
            else
              let g := twoG >>> 1
              let aDots := khSumNatList ((List.range nA).filterMap (fun i =>
                if Nat.beq (vRoot.getD i 0) r && khTestBit maskA i then some 1 else none))
              let baseD := aDots + g
              if Nat.ble 2 baseD then []
              else
                let wt := 1 <<< g
                let caps := (List.range nBot).filter (fun i => Nat.beq (vRoot.getD (nA + nF + i) 0) r)
                let cups := (List.range nTop).filter (fun j => Nat.beq (vRoot.getD (nA + nF + nBot + j) 0) r)
                let allCaps1 := khSumNatList (caps.map (fun i => 1 <<< i))
                let choices : List (ℕ × ℕ × ℕ) :=
                  if Nat.beq baseD 1 then [(allCaps1, 0, wt)]
                  else
                    caps.map (fun i => (allCaps1 - (1 <<< i), 0, wt)) ++
                    cups.map (fun j => (allCaps1, 1 <<< j, wt))
                if choices.isEmpty then []
                else
                  entries.flatMap (fun (b0, b1, w0) =>
                    choices.map (fun (c0, c1, wc) => (b0 + c0, b1 + c1, w0 * wc)))

      have h_block_fold : khClosedPairBlock B mA0 maskA mA1 mFixed =
          roots.foldl stepFn [(0, 0, 1)] := rfl

      let aDotsOf (r : ℕ) : ℕ := ((CapA r).filter (fun i => khTestBit maskA i = true)).card
      let choicesOf (r : ℕ) : List (ℕ × ℕ × ℕ) :=
        let caps := (List.range nBot).filter (fun i => Nat.beq (vRoot.getD (nA + nF + i) 0) r)
        let cups := (List.range nTop).filter (fun j => Nat.beq (vRoot.getD (nA + nF + nBot + j) 0) r)
        let allCaps1 := khSumNatList (caps.map (fun i => 1 <<< i))
        if Nat.ble 2 (aDotsOf r) then []
        else if Nat.beq (aDotsOf r) 1 then [(allCaps1, 0, 1)]
        else
          caps.map (fun i => (allCaps1 - (1 <<< i), 0, 1)) ++
          cups.map (fun j => (allCaps1, 1 <<< j, 1))

      have h_step_simp : ∀ (entries : List (ℕ × ℕ × ℕ)) (r : ℕ), r ∈ roots →
          stepFn entries r =
            entries.flatMap (fun (b0, b1, w0) =>
              (choicesOf r).map (fun (c0, c1, wc) => (b0 + c0, b1 + c1, w0 * wc))) := by
        intro entries r hr
        have hv_eq := h_vCnt_eq r hr
        have he_eq := h_eCnt_eq r hr
        have heul := h_euler r hr
        have h_ve : ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length =
            2 + ((B.map (fun b => vRoot.getD (fA b) 0)).filter (Nat.beq r)).length := by omega
        have h_aDots_eq : khSumNatList ((List.range nA).filterMap (fun i =>
            if Nat.beq (vRoot.getD i 0) r && khTestBit maskA i then some 1 else none)) = aDotsOf r := by
          rw [h_sumNat_filterMap1]
          have hf : (List.range nA).filter (fun i => Nat.beq (vRoot.getD i 0) r && khTestBit maskA i) =
              (List.range nA).filter (fun i => decide (find i = r ∧ khTestBit maskA i = true)) := by
            apply List.filter_congr
            intro i hi
            rw [h_vRoot_getD i (by have := List.mem_range.mp hi; omega) 0]
            by_cases h1 : find i = r
            · subst h1; cases h2 : khTestBit maskA i <;> simp
            · rw [h_beq_f _ _ h1]; simp [h1]
          rw [hf, h_nodup_filter_card _ _ List.nodup_range, List.toFinset_range]
          dsimp only [aDotsOf, CapA]
          congr 1; ext i; simp [and_assoc]
        dsimp only [stepFn, choicesOf]
        cases entries with
        | nil => simp
        | cons hd tl =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            rw [h_ve]
            have hblt : ∀ n : ℕ, Nat.blt n n = false := by
              intro n; unfold Nat.blt; exact (h_ble_f _ _).mpr (by omega)
            rw [hblt]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self, h_aDots_eq]
            have h0_even : (!(Nat.beq (0 &&& 1) 0)) = false := rfl
            have h0_shr : (0 >>> 1) = 0 := rfl
            have h1shift : (1 <<< 0) = 1 := rfl
            rw [h0_even, if_neg (by decide), h0_shr, Nat.add_zero, h1shift]
            cases hble : Nat.ble 2 (aDotsOf r)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hch : (if Nat.beq (aDotsOf r) 1 then _ else _) with
              | nil => simp
              | cons _ _ => simp
            · simp

      have h_choices_spec : ∀ r ∈ roots,
          (∀ tr ∈ choicesOf r,
            ∃ s0 s1 : Finset ℕ, s0 ⊆ CapBot r ∧ s1 ⊆ CupTop r ∧
              tr = (bitMask s0, bitMask s1, 1)) ∧
          (∀ (C0 C1 : Finset ℕ), C0 ⊆ CapBot r → C1 ⊆ CupTop r →
            evalTr (choicesOf r) (bitMask C0) (bitMask C1) =
              if aDotsOf r + (CapBot r \ C0).card + C1.card = 1 then 1 else 0) := by
        intro r hr
        let caps := (List.range nBot).filter (fun i => Nat.beq (vRoot.getD (nA + nF + i) 0) r)
        let cups := (List.range nTop).filter (fun j => Nat.beq (vRoot.getD (nA + nF + nBot + j) 0) r)
        have hcaps_nd : caps.Nodup := List.nodup_range.filter _
        have hcups_nd : cups.Nodup := List.nodup_range.filter _
        have hcaps_fin : caps.toFinset = CapBot r := by
          ext i; simp only [caps, CapBot, List.mem_toFinset, List.mem_filter, List.mem_range,
            Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hi, hbeq⟩
            rw [h_vRoot_getD _ (by omega) 0] at hbeq
            exact ⟨hi, Nat.eq_of_beq_eq_true hbeq⟩
          · rintro ⟨hi, hfi⟩
            rw [h_vRoot_getD _ (by omega) 0, hfi]
            exact ⟨hi, by simp⟩
        have hcups_fin : cups.toFinset = CupTop r := by
          ext j; simp only [cups, CupTop, List.mem_toFinset, List.mem_filter, List.mem_range,
            Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hj, hbeq⟩
            rw [h_vRoot_getD _ (by omega) 0] at hbeq
            exact ⟨hj, Nat.eq_of_beq_eq_true hbeq⟩
          · rintro ⟨hj, hfj⟩
            rw [h_vRoot_getD _ (by omega) 0, hfj]
            exact ⟨hj, by simp⟩
        have hallCaps : khSumNatList (caps.map (fun i => 1 <<< i)) = bitMask (CapBot r) := by
          rw [h_sumNat_mask caps hcaps_nd, hcaps_fin]
        have h0_mask : (0 : ℕ) = bitMask ∅ := by simp [bitMask]
        refine ⟨?_, ?_⟩
        · intro tr htr
          dsimp only [choicesOf] at htr
          change tr ∈ (if Nat.ble 2 (aDotsOf r) then [] else if Nat.beq (aDotsOf r) 1 then
            [(khSumNatList (caps.map (fun i => 1 <<< i)), 0, 1)] else _) at htr
          rw [hallCaps] at htr
          split_ifs at htr with h2 h1
          · cases htr
          · simp only [List.mem_singleton] at htr
            exact ⟨CapBot r, ∅, Finset.Subset.refl _, Finset.empty_subset _, by rw [htr, h0_mask]⟩
          · rcases List.mem_append.mp htr with hcap | hcup
            · obtain ⟨i, hi_c, rfl⟩ := List.mem_map.mp hcap
              have hi_in : i ∈ CapBot r := hcaps_fin ▸ List.mem_toFinset.mpr hi_c
              exact ⟨(CapBot r).erase i, ∅, Finset.erase_subset i _, Finset.empty_subset _,
                by rw [h_mask_erase _ i hi_in, h0_mask]⟩
            · obtain ⟨j, hj_c, rfl⟩ := List.mem_map.mp hcup
              have hj_in : j ∈ CupTop r := hcups_fin ▸ List.mem_toFinset.mpr hj_c
              have h1j : (1 <<< j) = bitMask {j} := by simp [bitMask, h_shift_pow]
              exact ⟨CapBot r, {j}, Finset.Subset.refl _, Finset.singleton_subset_iff.mpr hj_in,
                by rw [h1j]⟩
        · intro C0 C1 hC0 hC1
          dsimp only [choicesOf]
          change evalTr (if Nat.ble 2 (aDotsOf r) then [] else if Nat.beq (aDotsOf r) 1 then
            [(khSumNatList (caps.map (fun i => 1 <<< i)), 0, 1)] else _) (bitMask C0) (bitMask C1) = _
          rw [hallCaps]
          by_cases h2 : 2 ≤ aDotsOf r
          · have hble : Nat.ble 2 (aDotsOf r) = true := (h_ble_t _ _).mpr h2
            rw [if_pos hble, if_neg (by omega)]; rfl
          · have hble : Nat.ble 2 (aDotsOf r) = false := (h_ble_f _ _).mpr (by omega)
            rw [if_neg (by simp [hble])]
            by_cases h1 : aDotsOf r = 1
            · have h11 : Nat.beq 1 1 = true := rfl
              rw [h1, if_pos h11]
              have hcond : (Nat.beq (bitMask (CapBot r)) (bitMask C0) &&
                  Nat.beq 0 (bitMask C1)) = true ↔
                  1 + (CapBot r \ C0).card + C1.card = 1 := by
                rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, h0_mask, h_mask_inj, h_mask_inj]
                have hsdiff : CapBot r = C0 ↔ (CapBot r \ C0).card = 0 := by
                  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
                  exact ⟨fun h => h ▸ Finset.Subset.refl _, fun h => Finset.Subset.antisymm h hC0⟩
                have hcard1 : (∅ : Finset ℕ) = C1 ↔ C1.card = 0 := by
                  rw [Finset.card_eq_zero]; exact eq_comm
                rw [hsdiff, hcard1]; omega
              cases hmatch : (Nat.beq (bitMask (CapBot r)) (bitMask C0) &&
                  Nat.beq 0 (bitMask C1))
              · have hc_f : ¬ (1 + (CapBot r \ C0).card + C1.card = 1) :=
                  fun hc => by rw [hcond.mpr hc] at hmatch; cases hmatch
                rw [if_neg hc_f]; simp [evalTr, hmatch]
              · have hc_t : 1 + (CapBot r \ C0).card + C1.card = 1 := hcond.mp hmatch
                rw [if_pos hc_t]; simp [evalTr, hmatch]
            · have ha0 : aDotsOf r = 0 := by omega
              rw [ha0, if_neg (by decide : ¬ Nat.beq 0 1 = true), h_evalTr_append]
              have h_nodup_sum_ind : ∀ (xs : List ℕ) (P : ℕ → Prop) [DecidablePred P],
                  xs.Nodup → (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, P x₁ → P x₂ → x₁ = x₂) →
                  (((xs.filter (fun x => decide (P x))).map (fun _ => (1 : ℚ))).sum) =
                    if ∃ x ∈ xs.toFinset, P x then 1 else 0 := by
                intro xs P _ hnd huniq
                induction xs with
                | nil => simp
                | cons x xs ih =>
                    obtain ⟨hx_not, hnd'⟩ := List.nodup_cons.mp hnd
                    by_cases hPx : P x
                    · have h_rest_empty : xs.filter (fun y => decide (P y)) = [] := by
                        rw [List.filter_eq_nil_iff]
                        intro y hy
                        simp only [decide_eq_true_eq]
                        intro hPy
                        exact hx_not (huniq x List.mem_cons_self y (List.mem_cons_of_mem x hy) hPx hPy ▸ hy)
                      have hex : ∃ y ∈ (x :: xs).toFinset, P y := ⟨x, by simp, hPx⟩
                      simp [hPx, h_rest_empty, hex]
                    · have h_iff : (∃ y ∈ (x :: xs).toFinset, P y) ↔ (∃ y ∈ xs.toFinset, P y) := by
                        simp only [List.toFinset_cons, Finset.mem_insert]
                        exact ⟨fun ⟨y, hy, hPy⟩ => hy.elim (fun h => False.elim (hPx (h ▸ hPy))) (fun h => ⟨y, h, hPy⟩),
                               fun ⟨y, hy, hPy⟩ => ⟨y, Or.inr hy, hPy⟩⟩
                      simp only [List.filter_cons, decide_eq_true_eq, hPx, ↓reduceIte, h_iff]
                      exact ih hnd' (fun x₁ h₁ x₂ h₂ => huniq x₁ (List.mem_cons_of_mem x h₁) x₂ (List.mem_cons_of_mem x h₂))
              have h_cap_eval : evalTr (caps.map (fun i => (bitMask (CapBot r) - (1 <<< i), 0, 1)))
                  (bitMask C0) (bitMask C1) =
                  if (CapBot r \ C0).card = 1 ∧ C1.card = 0 then 1 else 0 := by
                dsimp only [evalTr]
                rw [List.filter_map, List.map_map]
                have hf_cap : caps.filter ((fun tr : ℕ × ℕ × ℕ =>
                    Nat.beq tr.1 (bitMask C0) && Nat.beq tr.2.1 (bitMask C1)) ∘
                    (fun i => (bitMask (CapBot r) - (1 <<< i), 0, 1))) =
                    caps.filter (fun i => decide ((CapBot r).erase i = C0 ∧ C1 = ∅)) := by
                  apply List.filter_congr
                  intro i hi
                  have hi_in : i ∈ CapBot r := hcaps_fin ▸ List.mem_toFinset.mpr hi
                  simp only [Function.comp_apply, h_mask_erase _ i hi_in, h0_mask]
                  by_cases hcond : (CapBot r).erase i = C0 ∧ C1 = ∅
                  · obtain ⟨he, hc1⟩ := hcond
                    simp [he, hc1]
                  · simp only [hcond, decide_false, Bool.eq_false_iff, Ne, Bool.and_eq_true,
                      Nat.beq_eq, h_mask_inj]
                    rintro ⟨h1, h2⟩
                    exact hcond ⟨h1, h2.symm⟩
                have hmap_const : ∀ l : List ℕ,
                    (l.map ((fun tr : ℕ × ℕ × ℕ => (tr.2.2 : ℚ)) ∘
                      (fun i => (bitMask (CapBot r) - (1 <<< i), 0, 1)))).sum =
                    (l.map (fun _ => (1 : ℚ))).sum := fun _ => rfl
                rw [hf_cap, hmap_const, h_nodup_sum_ind caps _ hcaps_nd]
                · rw [hcaps_fin]
                  have h_iff : (∃ i ∈ CapBot r, (CapBot r).erase i = C0 ∧ C1 = ∅) ↔
                      (CapBot r \ C0).card = 1 ∧ C1.card = 0 := by
                    rw [Finset.card_eq_one, Finset.card_eq_zero]
                    constructor
                    · rintro ⟨i, hi, rfl, hC1_0⟩
                      refine ⟨⟨i, ?_⟩, hC1_0⟩
                      ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
                      exact ⟨fun ⟨hx, hne⟩ => by by_contra hxi; exact hne ⟨hxi, hx⟩,
                             fun hxi => by subst hxi; exact ⟨hi, by simp⟩⟩
                    · rintro ⟨⟨i, hsdiff⟩, hC1_0⟩
                      have hi_sd : i ∈ CapBot r \ C0 := hsdiff ▸ Finset.mem_singleton_self i
                      obtain ⟨hi_in, hi_not⟩ := Finset.mem_sdiff.mp hi_sd
                      refine ⟨i, hi_in, ?_, hC1_0⟩
                      ext x; simp only [Finset.mem_erase]
                      constructor
                      · rintro ⟨hne, hx⟩
                        by_contra hxC0
                        have hx_sd : x ∈ CapBot r \ C0 := Finset.mem_sdiff.mpr ⟨hx, hxC0⟩
                        rw [hsdiff, Finset.mem_singleton] at hx_sd
                        exact hne hx_sd
                      · intro hxC0
                        exact ⟨fun hxi => hi_not (hxi ▸ hxC0), hC0 hxC0⟩
                  simp only [h_iff]
                · intro i₁ _ i₂ h₂ ⟨he1, _⟩ ⟨he2, _⟩
                  have hi₂ : i₂ ∈ CapBot r := hcaps_fin ▸ List.mem_toFinset.mpr h₂
                  by_contra hne
                  have h_in1 : i₂ ∈ (CapBot r).erase i₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hi₂⟩
                  rw [he1, ← he2] at h_in1
                  exact (Finset.mem_erase.mp h_in1).1 rfl
              have h_cup_eval : evalTr (cups.map (fun j => (bitMask (CapBot r), 1 <<< j, 1)))
                  (bitMask C0) (bitMask C1) =
                  if (CapBot r \ C0).card = 0 ∧ C1.card = 1 then 1 else 0 := by
                dsimp only [evalTr]
                rw [List.filter_map, List.map_map]
                have hf_cup : cups.filter ((fun tr : ℕ × ℕ × ℕ =>
                    Nat.beq tr.1 (bitMask C0) && Nat.beq tr.2.1 (bitMask C1)) ∘
                    (fun j => (bitMask (CapBot r), 1 <<< j, 1))) =
                    cups.filter (fun j => decide (CapBot r = C0 ∧ C1 = {j})) := by
                  apply List.filter_congr
                  intro j _
                  have h1j : (1 <<< j) = bitMask {j} := by simp [bitMask, h_shift_pow]
                  simp only [Function.comp_apply, h1j]
                  by_cases hcond : CapBot r = C0 ∧ C1 = {j}
                  · obtain ⟨hc0, hc1⟩ := hcond
                    simp [hc0, hc1]
                  · simp only [hcond, decide_false, Bool.eq_false_iff, Ne, Bool.and_eq_true,
                      Nat.beq_eq, h_mask_inj]
                    rintro ⟨h1, h2⟩
                    exact hcond ⟨h1, h2.symm⟩
                have hmap_const : ∀ l : List ℕ,
                    (l.map ((fun tr : ℕ × ℕ × ℕ => (tr.2.2 : ℚ)) ∘
                      (fun j => (bitMask (CapBot r), 1 <<< j, 1)))).sum =
                    (l.map (fun _ => (1 : ℚ))).sum := fun _ => rfl
                rw [hf_cup, hmap_const, h_nodup_sum_ind cups _ hcups_nd]
                · rw [hcups_fin]
                  have h_iff : (∃ j ∈ CupTop r, CapBot r = C0 ∧ C1 = {j}) ↔
                      (CapBot r \ C0).card = 0 ∧ C1.card = 1 := by
                    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Finset.card_eq_one]
                    constructor
                    · rintro ⟨j, _, rfl, rfl⟩
                      exact ⟨Finset.Subset.refl _, ⟨j, rfl⟩⟩
                    · rintro ⟨hsub, ⟨j, rfl⟩⟩
                      exact ⟨j, hC1 (Finset.mem_singleton_self j),
                        Finset.Subset.antisymm hsub hC0, rfl⟩
                  simp only [h_iff]
                · intro j₁ _ j₂ _ ⟨_, hc1⟩ ⟨_, hc2⟩
                  exact Finset.singleton_injective (hc1.symm.trans hc2)
              rw [h_cap_eval, h_cup_eval]
              by_cases hz : 0 + (CapBot r \ C0).card + C1.card = 1
              · rcases (by omega : ((CapBot r \ C0).card = 1 ∧ C1.card = 0) ∨
                    ((CapBot r \ C0).card = 0 ∧ C1.card = 1)) with hA | hB
                · rw [if_pos hA, if_neg (by omega), if_pos hz]; ring
                · rw [if_neg (by omega), if_pos hB, if_pos hz]; ring
              · rw [if_neg (by omega), if_neg (by omega), if_neg hz]; ring

      let UBot (rs : List ℕ) : Finset ℕ := rs.toFinset.biUnion CapBot
      let UTop (rs : List ℕ) : Finset ℕ := rs.toFinset.biUnion CupTop
      have h_disj_bot : ∀ r₁ r₂ : ℕ, r₁ ≠ r₂ → Disjoint (CapBot r₁) (CapBot r₂) := by
        intro r₁ r₂ hne
        rw [Finset.disjoint_filter]
        intro _ _ h1 h2; exact hne (h1.symm.trans h2)
      have h_disj_top : ∀ r₁ r₂ : ℕ, r₁ ≠ r₂ → Disjoint (CupTop r₁) (CupTop r₂) := by
        intro r₁ r₂ hne
        rw [Finset.disjoint_filter]
        intro _ _ h1 h2; exact hne (h1.symm.trans h2)

      have h_fold_eval : ∀ rs : List ℕ, rs.Nodup → (∀ r ∈ rs, r ∈ roots) →
          (∀ tr ∈ rs.foldl stepFn [(0, 0, 1)],
            ∃ s0 s1 : Finset ℕ, s0 ⊆ UBot rs ∧ s1 ⊆ UTop rs ∧
              tr = (bitMask s0, bitMask s1, 1)) ∧
          (∀ (T0 T1 : Finset ℕ),
            evalTr (rs.foldl stepFn [(0, 0, 1)])
              (bitMask (T0 ∩ UBot rs)) (bitMask (T1 ∩ UTop rs)) =
              if ∀ r ∈ rs, aDotsOf r + (CapBot r \ (T0 ∩ CapBot r)).card +
                  (T1 ∩ CupTop r).card = 1
              then 1 else 0) := by
        intro rs
        induction rs using List.reverseRecOn with
        | nil =>
            intro _ _
            have hub : UBot [] = ∅ := by simp [UBot]
            have hut : UTop [] = ∅ := by simp [UTop]
            refine ⟨?_, ?_⟩
            · intro tr htr
              simp only [List.foldl_nil, List.mem_singleton] at htr
              exact ⟨∅, ∅, by simp [hub], by simp [hut], by simp [htr, bitMask]⟩
            · intro T0 T1
              simp [hub, hut, evalTr, bitMask]
        | append_singleton rs r ih =>
            intro hnd hsub
            have hrs_nd : rs.Nodup := (List.nodup_append.mp hnd).1
            have hr_not_rs : r ∉ rs := fun hm =>
              (List.nodup_append.mp hnd).2.2 r hm r (by simp) rfl
            have hrs_sub : ∀ u ∈ rs, u ∈ roots := fun u hu => hsub u (List.mem_append_left [r] hu)
            have hr_in : r ∈ roots := hsub r (List.mem_append_right rs (by simp))
            obtain ⟨ih_mem, ih_eval⟩ := ih hrs_nd hrs_sub
            obtain ⟨hch_mem, hch_eval⟩ := h_choices_spec r hr_in
            let acc := rs.foldl stepFn [(0, 0, 1)]
            have h_ub_eq : UBot (rs ++ [r]) = UBot rs ∪ CapBot r := by
              ext x; simp only [UBot, Finset.mem_biUnion, Finset.mem_union, List.mem_toFinset,
                List.mem_append, List.mem_singleton]
              exact ⟨fun ⟨u, hu, hx⟩ => hu.elim (fun h => Or.inl ⟨u, h, hx⟩) (fun h => Or.inr (h ▸ hx)),
                     fun h => h.elim (fun ⟨u, hu, hx⟩ => ⟨u, Or.inl hu, hx⟩) (fun hx => ⟨r, Or.inr rfl, hx⟩)⟩
            have h_ut_eq : UTop (rs ++ [r]) = UTop rs ∪ CupTop r := by
              ext x; simp only [UTop, Finset.mem_biUnion, Finset.mem_union, List.mem_toFinset,
                List.mem_append, List.mem_singleton]
              exact ⟨fun ⟨u, hu, hx⟩ => hu.elim (fun h => Or.inl ⟨u, h, hx⟩) (fun h => Or.inr (h ▸ hx)),
                     fun h => h.elim (fun ⟨u, hu, hx⟩ => ⟨u, Or.inl hu, hx⟩) (fun hx => ⟨r, Or.inr rfl, hx⟩)⟩
            have h_disj_ub : Disjoint (UBot rs) (CapBot r) := by
              rw [Finset.disjoint_biUnion_left]
              intro u hu
              exact h_disj_bot u r (fun heq => hr_not_rs (heq ▸ List.mem_toFinset.mp hu))
            have h_disj_ut : Disjoint (UTop rs) (CupTop r) := by
              rw [Finset.disjoint_biUnion_left]
              intro u hu
              exact h_disj_top u r (fun heq => hr_not_rs (heq ▸ List.mem_toFinset.mp hu))
            simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [h_step_simp acc r hr_in]
            refine ⟨?_, ?_⟩
            · intro tr htr
              obtain ⟨e, he, hc_map⟩ := List.mem_flatMap.mp htr
              obtain ⟨c, hc, htr_eq⟩ := List.mem_map.mp hc_map
              obtain ⟨s0, s1, hs0, hs1, rfl⟩ := ih_mem e he
              obtain ⟨c0, c1, hc0, hc1, rfl⟩ := hch_mem c hc
              have hd0 : Disjoint s0 c0 := Disjoint.mono hs0 hc0 h_disj_ub
              have hd1 : Disjoint s1 c1 := Disjoint.mono hs1 hc1 h_disj_ut
              refine ⟨s0 ∪ c0, s1 ∪ c1, ?_, ?_, ?_⟩
              · rw [h_ub_eq]; exact Finset.union_subset_union hs0 hc0
              · rw [h_ut_eq]; exact Finset.union_subset_union hs1 hc1
              · rw [← htr_eq]; dsimp only
                rw [h_mask_union s0 c0 hd0, h_mask_union s1 c1 hd1, mul_one]
            · intro T0 T1
              let t0_rs := T0 ∩ UBot rs
              let t0_r := T0 ∩ CapBot r
              let t1_rs := T1 ∩ UTop rs
              let t1_r := T1 ∩ CupTop r
              have h_t0_eq : T0 ∩ UBot (rs ++ [r]) = t0_rs ∪ t0_r := by
                rw [h_ub_eq, Finset.inter_union_distrib_left]
              have h_t1_eq : T1 ∩ UTop (rs ++ [r]) = t1_rs ∪ t1_r := by
                rw [h_ut_eq, Finset.inter_union_distrib_left]
              rw [h_t0_eq, h_t1_eq]
              have h_prod_flat : ∀ (L : List (ℕ × ℕ × ℕ)),
                  (∀ e ∈ L, ∃ s0 s1 : Finset ℕ, s0 ⊆ UBot rs ∧ s1 ⊆ UTop rs ∧
                    e = (bitMask s0, bitMask s1, 1)) →
                  evalTr (L.flatMap (fun (b0, b1, w0) =>
                    (choicesOf r).map (fun (c0, c1, wc) => (b0 + c0, b1 + c1, w0 * wc))))
                    (bitMask (t0_rs ∪ t0_r)) (bitMask (t1_rs ∪ t1_r)) =
                  evalTr L (bitMask t0_rs) (bitMask t1_rs) *
                    evalTr (choicesOf r) (bitMask t0_r) (bitMask t1_r) := by
                intro L hL
                induction L with
                | nil => simp [evalTr]
                | cons e es ihl =>
                    rw [List.flatMap_cons, h_evalTr_append]
                    have he_in := hL e List.mem_cons_self
                    obtain ⟨s0, s1, hs0, hs1, rfl⟩ := he_in
                    have hes := ihl (fun x hx => hL x (List.mem_cons_of_mem _ hx))
                    have h_head : evalTr ((choicesOf r).map (fun (c0, c1, wc) =>
                        (bitMask s0 + c0, bitMask s1 + c1, 1 * wc)))
                        (bitMask (t0_rs ∪ t0_r)) (bitMask (t1_rs ∪ t1_r)) =
                        evalTr [(bitMask s0, bitMask s1, 1)] (bitMask t0_rs) (bitMask t1_rs) *
                          evalTr (choicesOf r) (bitMask t0_r) (bitMask t1_r) := by
                      have h_split_disj : ∀ {A B : Finset ℕ}, Disjoint A B →
                          ∀ {x1 y1 : Finset ℕ}, x1 ⊆ A → y1 ⊆ A →
                          ∀ {x2 y2 : Finset ℕ}, x2 ⊆ B → y2 ⊆ B →
                          (x1 ∪ x2 = y1 ∪ y2 ↔ x1 = y1 ∧ x2 = y2) := by
                        intro A B hAB x1 y1 hx1 hy1 x2 y2 hx2 hy2
                        refine ⟨fun hu => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
                        · ext z; constructor
                          · intro hz
                            have hz' : z ∈ y1 ∪ y2 := hu ▸ Finset.mem_union_left _ hz
                            rcases Finset.mem_union.mp hz' with h | h
                            · exact h
                            · exact False.elim (Finset.disjoint_left.mp hAB (hx1 hz) (hy2 h))
                          · intro hz
                            have hz' : z ∈ x1 ∪ x2 := hu.symm ▸ Finset.mem_union_left _ hz
                            rcases Finset.mem_union.mp hz' with h | h
                            · exact h
                            · exact False.elim (Finset.disjoint_left.mp hAB (hy1 hz) (hx2 h))
                        · ext z; constructor
                          · intro hz
                            have hz' : z ∈ y1 ∪ y2 := hu ▸ Finset.mem_union_right _ hz
                            rcases Finset.mem_union.mp hz' with h | h
                            · exact False.elim (Finset.disjoint_left.mp hAB (hy1 h) (hx2 hz))
                            · exact h
                          · intro hz
                            have hz' : z ∈ x1 ∪ x2 := hu.symm ▸ Finset.mem_union_right _ hz
                            rcases Finset.mem_union.mp hz' with h | h
                            · exact False.elim (Finset.disjoint_left.mp hAB (hx1 h) (hy2 hz))
                            · exact h
                      by_cases hs_match : s0 = t0_rs ∧ s1 = t1_rs
                      · obtain ⟨rfl, rfl⟩ := hs_match
                        have he1 : evalTr [(bitMask t0_rs, bitMask t1_rs, 1)]
                            (bitMask t0_rs) (bitMask t1_rs) = 1 := by simp [evalTr]
                        rw [he1, one_mul]
                        dsimp only [evalTr]
                        rw [List.filter_map, List.map_map]
                        have hf_eq : (choicesOf r).filter ((fun tr : ℕ × ℕ × ℕ =>
                            Nat.beq tr.1 (bitMask (t0_rs ∪ t0_r)) &&
                            Nat.beq tr.2.1 (bitMask (t1_rs ∪ t1_r))) ∘
                            (fun (c0, c1, wc) => (bitMask t0_rs + c0, bitMask t1_rs + c1, 1 * wc))) =
                          (choicesOf r).filter (fun tr =>
                            Nat.beq tr.1 (bitMask t0_r) && Nat.beq tr.2.1 (bitMask t1_r)) := by
                          apply List.filter_congr
                          intro c hc
                          obtain ⟨c0, c1, hc0, hc1, rfl⟩ := hch_mem c hc
                          have hd0 : Disjoint t0_rs c0 :=
                            Disjoint.mono Finset.inter_subset_right hc0 h_disj_ub
                          have hd1 : Disjoint t1_rs c1 :=
                            Disjoint.mono Finset.inter_subset_right hc1 h_disj_ut
                          dsimp only [Function.comp_apply]
                          rw [h_mask_union _ _ hd0, h_mask_union _ _ hd1]
                          have hiff0 : (t0_rs ∪ c0 = t0_rs ∪ t0_r) ↔ (t0_rs = t0_rs ∧ c0 = t0_r) :=
                            h_split_disj h_disj_ub hs0 hs0 hc0 Finset.inter_subset_right
                          have hiff1 : (t1_rs ∪ c1 = t1_rs ∪ t1_r) ↔ (t1_rs = t1_rs ∧ c1 = t1_r) :=
                            h_split_disj h_disj_ut hs1 hs1 hc1 Finset.inter_subset_right
                          by_cases hc_eq : c0 = t0_r ∧ c1 = t1_r
                          · simp [hc_eq.1, hc_eq.2]
                          · rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true,
                              Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq,
                              h_mask_inj, h_mask_inj, h_mask_inj, h_mask_inj, hiff0, hiff1]
                            exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨h1, h2⟩,
                                   fun ⟨h1, h2⟩ => ⟨⟨rfl, h1⟩, ⟨rfl, h2⟩⟩⟩
                        rw [hf_eq]
                        congr 1; apply List.map_congr_left
                        intro c hc
                        obtain ⟨_, _, _, _, rfl⟩ := hch_mem c (List.mem_of_mem_filter hc)
                        simp
                      · have he0 : evalTr [(bitMask s0, bitMask s1, 1)]
                            (bitMask t0_rs) (bitMask t1_rs) = 0 := by
                          dsimp only [evalTr]
                          have hcond_f : (Nat.beq (bitMask s0) (bitMask t0_rs) &&
                              Nat.beq (bitMask s1) (bitMask t1_rs)) = false := by
                            rw [Bool.eq_false_iff, Ne, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq,
                                h_mask_inj, h_mask_inj]
                            exact hs_match
                          simp [hcond_f]
                        rw [he0, zero_mul]
                        dsimp only [evalTr]
                        have hnil : ((choicesOf r).map (fun (c0, c1, wc) =>
                            (bitMask s0 + c0, bitMask s1 + c1, 1 * wc))).filter
                            (fun tr => Nat.beq tr.1 (bitMask (t0_rs ∪ t0_r)) &&
                              Nat.beq tr.2.1 (bitMask (t1_rs ∪ t1_r))) = [] := by
                          rw [List.filter_eq_nil_iff]
                          intro tr htr
                          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp htr
                          obtain ⟨c0, c1, hc0, hc1, rfl⟩ := hch_mem c hc
                          have hd0 : Disjoint s0 c0 := Disjoint.mono hs0 hc0 h_disj_ub
                          have hd1 : Disjoint s1 c1 := Disjoint.mono hs1 hc1 h_disj_ut
                          dsimp only
                          rw [h_mask_union _ _ hd0, h_mask_union _ _ hd1]
                          rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, h_mask_inj, h_mask_inj]
                          rintro ⟨hu0, hu1⟩
                          have hs0_eq := (h_split_disj h_disj_ub hs0 Finset.inter_subset_right
                            hc0 Finset.inter_subset_right).mp hu0
                          have hs1_eq := (h_split_disj h_disj_ut hs1 Finset.inter_subset_right
                            hc1 Finset.inter_subset_right).mp hu1
                          exact hs_match ⟨hs0_eq.1, hs1_eq.1⟩
                        rw [hnil]; rfl
                    have h_cons_eq : evalTr ((bitMask s0, bitMask s1, 1) :: es)
                        (bitMask t0_rs) (bitMask t1_rs) =
                      evalTr [(bitMask s0, bitMask s1, 1)] (bitMask t0_rs) (bitMask t1_rs) +
                        evalTr es (bitMask t0_rs) (bitMask t1_rs) :=
                      h_evalTr_append [(bitMask s0, bitMask s1, 1)] es _ _
                    rw [h_head, hes, h_cons_eq, add_mul]
              rw [h_prod_flat acc ih_mem, ih_eval T0 T1,
                  hch_eval t0_r t1_r Finset.inter_subset_right Finset.inter_subset_right]
              have h_all_iff : (∀ u ∈ rs ++ [r],
                  aDotsOf u + (CapBot u \ (T0 ∩ CapBot u)).card + (T1 ∩ CupTop u).card = 1) ↔
                (∀ u ∈ rs, aDotsOf u + (CapBot u \ (T0 ∩ CapBot u)).card + (T1 ∩ CupTop u).card = 1) ∧
                (aDotsOf r + (CapBot r \ t0_r).card + t1_r.card = 1) := by
                simp only [List.mem_append, List.mem_singleton]
                exact ⟨fun h => ⟨fun u hu => h u (Or.inl hu), h r (Or.inr rfl)⟩,
                       fun ⟨h1, h2⟩ u hu => hu.elim (h1 u) (fun hr_eq => hr_eq ▸ h2)⟩
              by_cases hA : ∀ u ∈ rs, aDotsOf u + (CapBot u \ (T0 ∩ CapBot u)).card + (T1 ∩ CupTop u).card = 1 <;>
                by_cases hB : aDotsOf r + (CapBot r \ t0_r).card + t1_r.card = 1
              · rw [if_pos hA, if_pos hB, if_pos (h_all_iff.mpr ⟨hA, hB⟩)]; ring
              · rw [if_pos hA, if_neg hB, if_neg (fun h => hB (h_all_iff.mp h).2)]; ring
              · rw [if_neg hA, if_pos hB, if_neg (fun h => hA (h_all_iff.mp h).1)]; ring
              · rw [if_neg hA, if_neg hB, if_neg (fun h => hA (h_all_iff.mp h).1)]; ring

      let T0 := (Finset.range nBot).filter (fun i => khTestBit b0 i = true)
      let T1 := (Finset.range nTop).filter (fun j => khTestBit b1 j = true)
      have h_ub_all : UBot roots = Finset.range nBot := by
        ext i; simp only [UBot, CapBot, Finset.mem_biUnion, List.mem_toFinset,
          Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨_, _, hi, _⟩ => hi,
               fun hi => ⟨find (nA + nF + i), h_find_in_roots _ (by omega), hi, rfl⟩⟩
      have h_ut_all : UTop roots = Finset.range nTop := by
        ext j; simp only [UTop, CupTop, Finset.mem_biUnion, List.mem_toFinset,
          Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨_, _, hj, _⟩ => hj,
               fun hj => ⟨find (nA + nF + nBot + j), h_find_in_roots _ (by omega), hj, rfl⟩⟩
      have h_T0_inter : T0 ∩ UBot roots = T0 := by
        rw [h_ub_all]; exact Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
      have h_T1_inter : T1 ∩ UTop roots = T1 := by
        rw [h_ut_all]; exact Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
      have h_eval_full := (h_fold_eval roots h_roots_nd (fun _ h => h)).2 T0 T1
      rw [h_T0_inter, h_T1_inter, h_mask_of_lt nBot b0 hb0, h_mask_of_lt nTop b1 hb1,
          ← h_block_fold] at h_eval_full
      rw [h_eval_full]
      have h_cond_eq : (∀ r ∈ roots,
          aDotsOf r + (CapBot r \ (T0 ∩ CapBot r)).card + (T1 ∩ CupTop r).card = 1) ↔
        (∀ r ∈ roots,
          ((CapA r).filter (fun i => khTestBit maskA i = true)).card +
          ((CapBot r).filter (fun i => khTestBit b0 i = false)).card +
          ((CupTop r).filter (fun j => khTestBit b1 j = true)).card = 1) := by
        refine forall₂_congr (fun r _ => ?_)
        have hs1 : CapBot r \ (T0 ∩ CapBot r) = (CapBot r).filter (fun i => khTestBit b0 i = false) := by
          ext i; simp only [T0, CapBot, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter,
            Finset.mem_range]
          cases khTestBit b0 i <;> simp
        have hs2 : T1 ∩ CupTop r = (CupTop r).filter (fun j => khTestBit b1 j = true) := by
          ext j; simp only [T1, CupTop, Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
          exact ⟨fun ⟨⟨hj, hb⟩, _, hf⟩ => ⟨⟨hj, hf⟩, hb⟩,
                 fun ⟨⟨hj, hf⟩, hb⟩ => ⟨⟨hj, hb⟩, hj, hf⟩⟩
        rw [hs1, hs2]
      by_cases hc : ∀ r ∈ roots,
          ((CapA r).filter (fun i => khTestBit maskA i = true)).card +
          ((CapBot r).filter (fun i => khTestBit b0 i = false)).card +
          ((CupTop r).filter (fun j => khTestBit b1 j = true)).card = 1
      · rw [if_pos (h_cond_eq.mpr hc), if_pos hc]
      · rw [if_neg (mt h_cond_eq.mp hc), if_neg hc]

  have h_closedPair_single : ∀ (mA0 mA1 mFixed : KhMatching) (m0 b0 b1 : ℕ),
      m0 < 1 <<< (khCyclesOfMatchings mA0 mA1).length →
      closedPairMap B mA0 mA1 mFixed (fun m => if m = m0 then 1 else 0) b0 b1 =
        evalTr (khClosedPairBlock B mA0 m0 mA1 mFixed) b0 b1 := by
    intro mA0 mA1 mFixed m0 b0 b1 hm0
    unfold closedPairMap
    have h_range_single : ∀ (N m : ℕ) (g : ℕ → ℚ), m < N →
        ((List.range N).map (fun k => (if k = m then (1 : ℚ) else 0) * g k)).sum = g m := by
      intro N m g hm
      induction N with
      | zero => omega
      | succ N ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
          · rw [ih hlt, if_neg (by omega), zero_mul, add_zero]
          · have h0 : ((List.range N).map (fun k => (if k = m then (1 : ℚ) else 0) * g k)).sum = 0 := by
              apply List.sum_eq_zero
              intro v hv
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
              have hne : k ≠ m := by have := List.mem_range.mp hk; omega
              rw [if_neg hne, zero_mul]
            rw [h0, if_pos heq.symm, one_mul, zero_add, heq]
    exact h_range_single _ m0 (fun mA => evalTr (khClosedPairBlock B mA0 mA mA1 mFixed) b0 b1) hm0

  have hC4 : ∀ (M MFix : KhMatching) (a b0 b1 : ℕ),
      IsBipartiteMatching B col M → IsBipartiteMatching B col MFix → a ∈ B →
      b0 < (1 <<< (khCyclesOfMatchings M MFix).length) →
      b1 < (1 <<< (khCyclesOfMatchings M MFix).length) →
      let k := khCycleIdxOfPt (khCyclesOfMatchings M M) a
      let cycs := khCyclesOfMatchings M MFix
      let iAct := khCycleIdxOfPt cycs a
      closedPairMap B M M MFix (fun m => if m = (1 <<< k) then 1 else 0) b0 b1 =
        if khTestBit b0 iAct && !khTestBit b1 iAct &&
           (List.range cycs.length).all (fun i =>
             Nat.beq i iAct || Bool.beq (khTestBit b1 i) (khTestBit b0 i))
        then 1 else 0 := by
    intro M MFix a b0 b1 hM hMFix ha hb0 hb1 k cycs iAct
    have hB_ne : B ≠ [] := List.ne_nil_of_mem ha
    let cMM := khCyclesOfMatchings M M
    have hCMM_all := hC2 M M hM hM
    change (∀ t < cMM.length, 1 ≤ (cMM.getD t []).length ∧ List.Pairwise (· < ·) (cMM.getD t []) ∧ ∀ x ∈ cMM.getD t [], x ∈ B) ∧
      (∀ x ∈ B, khCycleIdxOfPt cMM x < cMM.length ∧ x ∈ cMM.getD (khCycleIdxOfPt cMM x) [] ∧
        ∀ t < cMM.length, x ∈ cMM.getD t [] ↔ t = khCycleIdxOfPt cMM x) ∧
      (∀ x ∈ B, ∀ y ∈ B, khCycleIdxOfPt cMM x = khCycleIdxOfPt cMM y ↔
        Relation.EqvGen (fun u v => khPartner M u = v ∨ khPartner M u = v) x y) at hCMM_all
    obtain ⟨hCMM_k, hCMM_idx, hCMM_eqv⟩ := hCMM_all

    have hCycs_all := hC2 M MFix hM hMFix
    change (∀ t < cycs.length, 1 ≤ (cycs.getD t []).length ∧ List.Pairwise (· < ·) (cycs.getD t []) ∧ ∀ x ∈ cycs.getD t [], x ∈ B) ∧
      (∀ x ∈ B, khCycleIdxOfPt cycs x < cycs.length ∧ x ∈ cycs.getD (khCycleIdxOfPt cycs x) [] ∧
        ∀ t < cycs.length, x ∈ cycs.getD t [] ↔ t = khCycleIdxOfPt cycs x) ∧
      (∀ x ∈ B, ∀ y ∈ B, khCycleIdxOfPt cycs x = khCycleIdxOfPt cycs y ↔
        Relation.EqvGen (fun u v => khPartner M u = v ∨ khPartner MFix u = v) x y) at hCycs_all
    obtain ⟨hCycs_k, hCycs_idx, hCycs_eqv⟩ := hCycs_all

    have hk_lt : k < cMM.length := (hCMM_idx a ha).1
    have hiAct_lt : iAct < cycs.length := (hCycs_idx a ha).1
    have h1k_lt : 1 <<< k < 1 <<< cMM.length := by
      rw [h_shift_pow, h_shift_pow]
      exact Nat.pow_lt_pow_right (by omega) hk_lt
    rw [h_closedPair_single M M MFix (1 <<< k) b0 b1 h1k_lt]
    obtain ⟨roots, find, repV, h_roots_nd, h_repV, h_find_in, h_find_iff,
      h_find_cA, h_find_cBot, h_find_cTop, h_eval_g0⟩ :=
      h_block_g0 M M MFix (1 <<< k) b0 b1 hB_ne hM hM hMFix hb0 hb1
    change ∀ x ∈ B, find (khCycleIdxOfPt cMM x) ∈ roots at h_find_in
    change ∀ x ∈ B, ∀ y ∈ B,
      find (khCycleIdxOfPt cMM x) = find (khCycleIdxOfPt cMM y) ↔
        Relation.EqvGen (fun u v => khPartner M u = v ∨ khPartner M u = v ∨ khPartner MFix u = v) x y at h_find_iff
    change ∀ t < cMM.length, ∀ x ∈ cMM.getD t [], find t = find (khCycleIdxOfPt cMM x) at h_find_cA
    change ∀ i < cycs.length, ∀ x ∈ cycs.getD i [], find (cMM.length + MFix.length + i) = find (khCycleIdxOfPt cMM x) at h_find_cBot
    change ∀ j < cycs.length, ∀ x ∈ cycs.getD j [], find (cMM.length + MFix.length + cycs.length + j) = find (khCycleIdxOfPt cMM x) at h_find_cTop
    have h_Rcp_iff : ∀ x ∈ B, ∀ y ∈ B,
        find (khCycleIdxOfPt cMM x) = find (khCycleIdxOfPt cMM y) ↔
          khCycleIdxOfPt cycs x = khCycleIdxOfPt cycs y := by
      intro x hx y hy
      rw [h_find_iff x hx y hy, hCycs_eqv x hx y hy]
      clear hx hy
      constructor <;> intro heqv <;> induction heqv with
      | rel u v huv =>
          first
          | (rcases huv with h | h | h; exact Relation.EqvGen.rel _ _ (Or.inl h);
             exact Relation.EqvGen.rel _ _ (Or.inl h); exact Relation.EqvGen.rel _ _ (Or.inr h))
          | (rcases huv with h | h; exact Relation.EqvGen.rel _ _ (Or.inl h);
             exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr h)))
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have h_cMM_pair : ∀ x ∈ B, ∀ y ∈ B,
        khCycleIdxOfPt cMM x = khCycleIdxOfPt cMM y ↔ (y = x ∨ y = khPartner M x) := by
      intro x hx y hy
      rw [hCMM_eqv x hx y hy]
      constructor
      · intro heqv
        have h_iff : ∀ u v : ℕ, Relation.EqvGen (fun a b => khPartner M a = b ∨ khPartner M a = b) u v →
            ((u = x ∨ u = khPartner M x) ↔ (v = x ∨ v = khPartner M x)) := by
          intro u v huv
          induction huv with
          | rel a b hab =>
              have hstep : ∀ c : ℕ, (c = x ∨ c = khPartner M x) →
                  (khPartner M c = x ∨ khPartner M c = khPartner M x) := by
                rintro c (rfl | rfl)
                · exact Or.inr rfl
                · rw [hPartner_inv M hM]; exact Or.inl rfl
              rcases hab with rfl | rfl
              · exact ⟨hstep a, fun h => by simpa only [hPartner_inv M hM] using hstep (khPartner M a) h⟩
              · exact ⟨hstep a, fun h => by simpa only [hPartner_inv M hM] using hstep (khPartner M a) h⟩
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        exact (h_iff x y heqv).mp (Or.inl rfl)
      · rintro (rfl | rfl)
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)

    let CapA (r : ℕ) := (Finset.range cMM.length).filter (fun i => find i = r)
    let CapBot (r : ℕ) := (Finset.range cycs.length).filter (fun i => find (cMM.length + MFix.length + i) = r)
    let CupTop (r : ℕ) := (Finset.range cycs.length).filter
      (fun j => find (cMM.length + MFix.length + cycs.length + j) = r)
    let B_pos (r : ℕ) := B.toFinset.filter (fun x => col x = true ∧ find (khCycleIdxOfPt cMM x) = r)

    have h_headD_mem : ∀ cs : List ℕ, 1 ≤ cs.length → cs.headD 0 ∈ cs := by
      intro cs hlen; cases cs with | nil => simp at hlen | cons _ _ => exact List.mem_cons_self

    have h_bot_eq_single : ∀ r ∈ roots, CapBot r = {khCycleIdxOfPt cycs (repV r)} := by
      intro r hr
      obtain ⟨hr_B, hrf⟩ := h_repV r hr
      ext i
      simp only [CapBot, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hfi⟩
        have hm := h_headD_mem _ (hCycs_k i hi).1
        have hm_B := (hCycs_k i hi).2.2 _ hm
        have hf_eq : find (khCycleIdxOfPt cMM ((cycs.getD i []).headD 0)) =
            find (khCycleIdxOfPt cMM (repV r)) := by
          rw [← h_find_cBot i hi _ hm, hfi, hrf]
        have hi_eq := (h_Rcp_iff _ hm_B _ hr_B).mp hf_eq
        have hi_idx := ((hCycs_idx _ hm_B).2.2 i hi).mp hm
        omega
      · rintro rfl
        have hi := (hCycs_idx _ hr_B).1
        have hm := (hCycs_idx _ hr_B).2.1
        exact ⟨hi, (h_find_cBot _ hi _ hm).trans hrf⟩

    have h_top_eq_single : ∀ r ∈ roots, CupTop r = {khCycleIdxOfPt cycs (repV r)} := by
      intro r hr
      obtain ⟨hr_B, hrf⟩ := h_repV r hr
      ext j
      simp only [CupTop, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hfj⟩
        have hm := h_headD_mem _ (hCycs_k j hj).1
        have hm_B := (hCycs_k j hj).2.2 _ hm
        have hf_eq : find (khCycleIdxOfPt cMM ((cycs.getD j []).headD 0)) =
            find (khCycleIdxOfPt cMM (repV r)) := by
          rw [← h_find_cTop j hj _ hm, hfj, hrf]
        have hj_eq := (h_Rcp_iff _ hm_B _ hr_B).mp hf_eq
        have hj_idx := ((hCycs_idx _ hm_B).2.2 j hj).mp hm
        omega
      · rintro rfl
        have hj := (hCycs_idx _ hr_B).1
        have hm := (hCycs_idx _ hr_B).2.1
        exact ⟨hj, (h_find_cTop _ hj _ hm).trans hrf⟩

    have h_capA_card : ∀ r ∈ roots, (CapA r).card = (B_pos r).card := by
      intro r _
      symm
      apply Finset.card_bij (fun x _ => khCycleIdxOfPt cMM x)
      · intro x hx
        obtain ⟨hxB, _, hxf⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hCMM_idx x (List.mem_toFinset.mp hxB)).1, hxf⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        obtain ⟨hx₁B, hc₁, _⟩ := Finset.mem_filter.mp hx₁
        obtain ⟨hx₂B, hc₂, _⟩ := Finset.mem_filter.mp hx₂
        rcases (h_cMM_pair x₁ (List.mem_toFinset.mp hx₁B) x₂ (List.mem_toFinset.mp hx₂B)).mp heq with h | h
        · exact h.symm
        · exfalso
          have hcol := hPartner_col M hM x₁ (List.mem_toFinset.mp hx₁B)
          rw [← h, hc₁, hc₂] at hcol
          simp at hcol
      · intro t ht
        obtain ⟨ht_r, htf⟩ := Finset.mem_filter.mp ht
        have ht_lt := Finset.mem_range.mp ht_r
        have hm := h_headD_mem _ (hCMM_k t ht_lt).1
        have hm_B := (hCMM_k t ht_lt).2.2 _ hm
        have ht_eq := ((hCMM_idx _ hm_B).2.2 t ht_lt).mp hm
        let z := (cMM.getD t []).headD 0
        let x := if col z then z else khPartner M z
        have hx_B : x ∈ B := by
          dsimp [x]; split_ifs; exact hm_B; exact (hPartner_mem M hM z).mpr hm_B
        have hx_col : col x = true := by
          dsimp [x]; cases hcz : col z
          · simp [hcz, hPartner_col M hM z hm_B]
          · simp [hcz]
        have hx_idx : khCycleIdxOfPt cMM x = t := by
          rw [ht_eq]; symm
          apply (h_cMM_pair z hm_B x hx_B).mpr
          dsimp [x]; split_ifs <;> simp
        refine ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx_B, hx_col, ?_⟩, hx_idx⟩
        rw [hx_idx, htf]

    have h_euler : ∀ r ∈ roots, (CapA r).card + (CapBot r).card + (CupTop r).card = (B_pos r).card + 2 := by
      intro r hr
      rw [h_capA_card r hr, h_bot_eq_single r hr, h_top_eq_single r hr, Finset.card_singleton]

    rw [h_eval_g0 h_euler]
    have h_tb_1k : ∀ t : ℕ, khTestBit (1 <<< k) t = decide (t = k) := by
      intro t
      have h1k : (1 <<< k) = bitMask {k} := by simp [bitMask, h_shift_pow]
      rw [h1k, h_mask_testBit]; simp [Finset.mem_singleton]

    have h_all_roots_iff : (∀ r ∈ roots,
        ((CapA r).filter (fun t => khTestBit (1 <<< k) t = true)).card +
        ((CapBot r).filter (fun idx => khTestBit b0 idx = false)).card +
        ((CupTop r).filter (fun idx => khTestBit b1 idx = true)).card = 1) ↔
        (khTestBit b0 iAct && !khTestBit b1 iAct &&
         (List.range cycs.length).all (fun i =>
           Nat.beq i iAct || Bool.beq (khTestBit b1 i) (khTestBit b0 i))) = true := by
      have h_per_root : ∀ r ∈ roots,
          (((CapA r).filter (fun t => khTestBit (1 <<< k) t = true)).card +
           ((CapBot r).filter (fun idx => khTestBit b0 idx = false)).card +
           ((CupTop r).filter (fun idx => khTestBit b1 idx = true)).card = 1) ↔
          (if khCycleIdxOfPt cycs (repV r) = iAct
           then khTestBit b0 iAct = true ∧ khTestBit b1 iAct = false
           else khTestBit b1 (khCycleIdxOfPt cycs (repV r)) =
             khTestBit b0 (khCycleIdxOfPt cycs (repV r))) := by
        intro r hr
        let i := khCycleIdxOfPt cycs (repV r)
        change _ ↔ (if i = iAct then khTestBit b0 iAct = true ∧ khTestBit b1 iAct = false
          else khTestBit b1 i = khTestBit b0 i)
        obtain ⟨hr_B, hrf⟩ := h_repV r hr
        have h_dots_r : ((CapA r).filter (fun t => khTestBit (1 <<< k) t = true)).card =
            if i = iAct then 1 else 0 := by
          have hk_r_iff : find k = r ↔ i = iAct := by
            have hfk : find k = find (khCycleIdxOfPt cMM a) := rfl
            rw [hfk, ← hrf, h_Rcp_iff a ha (repV r) hr_B]
            exact eq_comm
          by_cases hii : i = iAct
          · have hfk : find k = r := hk_r_iff.mpr hii
            have hf_eq : (CapA r).filter (fun t => khTestBit (1 <<< k) t = true) = {k} := by
              ext t
              simp only [CapA, Finset.mem_filter, Finset.mem_range, h_tb_1k, decide_eq_true_eq,
                Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => by subst h; exact ⟨⟨hk_lt, hfk⟩, rfl⟩⟩
            rw [hf_eq, if_pos hii, Finset.card_singleton]
          · have hfk : find k ≠ r := mt hk_r_iff.mp hii
            have hf_eq : (CapA r).filter (fun t => khTestBit (1 <<< k) t = true) = ∅ := by
              ext t
              simp only [CapA, Finset.mem_filter, Finset.mem_range, h_tb_1k, decide_eq_true_eq]
              constructor
              · rintro ⟨⟨_, hft⟩, rfl⟩; exact False.elim (hfk hft)
              · intro h; simp at h
            rw [hf_eq, if_neg hii, Finset.card_empty]
        have h_bot_r : ((CapBot r).filter (fun idx => khTestBit b0 idx = false)).card =
            if khTestBit b0 i then 0 else 1 := by
          rw [h_bot_eq_single r hr]
          change (({i} : Finset ℕ).filter (fun idx => khTestBit b0 idx = false)).card = _
          cases htb : khTestBit b0 i <;> simp [Finset.filter_singleton, htb]
        have h_top_r : ((CupTop r).filter (fun idx => khTestBit b1 idx = true)).card =
            if khTestBit b1 i then 1 else 0 := by
          rw [h_top_eq_single r hr]
          change (({i} : Finset ℕ).filter (fun idx => khTestBit b1 idx = true)).card = _
          cases htb : khTestBit b1 i <;> simp [Finset.filter_singleton, htb]
        rw [h_dots_r, h_bot_r, h_top_r]
        by_cases hii : i = iAct
        · rw [if_pos hii, if_pos hii, hii]
          cases khTestBit b0 iAct <;> cases khTestBit b1 iAct <;> decide
        · rw [if_neg hii, if_neg hii]
          cases khTestBit b0 i <;> cases khTestBit b1 i <;> decide

      rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true]
      constructor
      · intro hall
        have h_for_i : ∀ i < cycs.length,
            if i = iAct then khTestBit b0 iAct = true ∧ khTestBit b1 iAct = false
            else khTestBit b1 i = khTestBit b0 i := by
          intro i hi
          have hm := h_headD_mem _ (hCycs_k i hi).1
          have hm_B := (hCycs_k i hi).2.2 _ hm
          let r := find (khCycleIdxOfPt cMM ((cycs.getD i []).headD 0))
          have hr_in : r ∈ roots := h_find_in _ hm_B
          obtain ⟨hr_B, hrf⟩ := h_repV r hr_in
          have hi_rep : khCycleIdxOfPt cycs (repV r) = i := by
            have h1 := (h_Rcp_iff _ hr_B _ hm_B).mp hrf
            have h2 := ((hCycs_idx _ hm_B).2.2 i hi).mp hm
            omega
          have hp := (h_per_root r hr_in).mp (hall r hr_in)
          rwa [hi_rep] at hp
        have hAct := h_for_i iAct hiAct_lt
        simp only [↓reduceIte] at hAct
        refine ⟨⟨hAct.1, by simp [hAct.2]⟩, ?_⟩
        intro i hi_r
        have hi := List.mem_range.mp hi_r
        by_cases hii : i = iAct
        · rw [hii]; simp
        · have hne := h_for_i i hi
          simp only [hii, ↓reduceIte] at hne
          rw [h_beq_f i iAct hii, hne]; cases khTestBit b0 i <;> rfl
      · rintro ⟨⟨hb0_act, hb1_act⟩, hall_i⟩ r hr
        rw [h_per_root r hr]
        let i := khCycleIdxOfPt cycs (repV r)
        change if i = iAct then khTestBit b0 iAct = true ∧ khTestBit b1 iAct = false
          else khTestBit b1 i = khTestBit b0 i
        have hi_lt : i < cycs.length := (hCycs_idx _ (h_repV r hr).1).1
        by_cases hii : i = iAct
        · rw [if_pos hii]
          exact ⟨hb0_act, by revert hb1_act; cases khTestBit b1 iAct <;> decide⟩
        · rw [if_neg hii]
          have hi_spec := hall_i i (List.mem_range.mpr hi_lt)
          have hbeq_f : Nat.beq i iAct = false := h_beq_f i iAct hii
          rw [hbeq_f, Bool.false_or] at hi_spec
          revert hi_spec
          cases khTestBit b1 i <;> cases khTestBit b0 i <;> decide

    by_cases hR : (khTestBit b0 iAct && !khTestBit b1 iAct &&
         (List.range cycs.length).all (fun i =>
           Nat.beq i iAct || Bool.beq (khTestBit b1 i) (khTestBit b0 i))) = true
    · rw [if_pos (h_all_roots_iff.mpr hR), if_pos hR]
    · rw [if_neg (mt h_all_roots_iff.mp hR), if_neg hR]

  have hC5 := h_stage2 B col (IsBipartiteMatching B col) khCyclesOfMatchings khCycleIdxOfPt
    (khClosedPairBlock B) (closedPairMap B) evalTr h_strict_eq hC1 hPartner_inv hPartner_mem
    hPartner_col (fun {R} => @hEqv_mem R) hC2 h_shift_pow h_closedPair_single h_block_g0

  exact ⟨hC1, hC2, hC3, hC4, hC5⟩

