import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem compose_and_closed_pair_cobordism_laws : TrieAndFracSpec → UfForestSpec → MatchingGenusSpec → PolarSurfaceSpec →
      ComposePolarSpec ∧ ClosedPairCobSpec :=
by
  intro _hTF hUF hMG hPS
  let ClosedPairPolarSpec : Prop :=
    ∀ (B : List ℕ) (col : ℕ → Bool), IsBipartiteFrontier B col →
      ∀ (mA0 mA1 mFixed : KhMatching),
        IsBipartiteMatching B col mA0 →
        IsBipartiteMatching B col mA1 →
        IsBipartiteMatching B col mFixed →
        let cA := khCyclesOfMatchings mA0 mA1
        let cBot := khCyclesOfMatchings mA0 mFixed
        let cTop := khCyclesOfMatchings mA1 mFixed
        (∀ (mA : ℕ) (tr : ℕ × ℕ × ℕ),
          tr ∈ khClosedPairBlock B mA0 mA mA1 mFixed →
          tr.1 < (1 <<< cBot.length) ∧
          tr.2.1 < (1 <<< cTop.length) ∧
          0 < tr.2.2) ∧
        ∃ (S : PolarSurface (Fin cA.length ⊕ (Fin cBot.length ⊕ Fin cTop.length)))
          (ptComp : B.toFinset → Fin S.nComps),
          Function.Surjective ptComp ∧
          S.pol = Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (fun _ => false)) ∧
          (∀ r : Fin S.nComps, S.d r = 0) ∧
          (∀ x y : B.toFinset,
            ptComp x = ptComp y ↔
              Relation.EqvGen
                (fun u v => khPartner mA0 u = v ∨ khPartner mA1 u = v ∨ khPartner mFixed u = v)
                x.val y.val) ∧
          (∀ (i : Fin cA.length) (x : B.toFinset),
            x.val ∈ cA.getD i.val [] → S.compOf (Sum.inl i) = ptComp x) ∧
          (∀ (j : Fin cBot.length) (x : B.toFinset),
            x.val ∈ cBot.getD j.val [] → S.compOf (Sum.inr (Sum.inl j)) = ptComp x) ∧
          (∀ (k : Fin cTop.length) (x : B.toFinset),
            x.val ∈ cTop.getD k.val [] → S.compOf (Sum.inr (Sum.inr k)) = ptComp x) ∧
          (∀ r : Fin S.nComps,
            polarChiPunc S r =
              - ((Finset.univ.filter (fun x : B.toFinset =>
                  col x.val = true ∧ ptComp x = r)).card : ℤ)) ∧
          (∀ mA b0 b1 : ℕ,
            b0 < (1 <<< cBot.length) → b1 < (1 <<< cTop.length) →
            (((khClosedPairBlock B mA0 mA mA1 mFixed).filter (fun tr =>
              Nat.beq tr.1 b0 && Nat.beq tr.2.1 b1)).map
              (fun tr => (tr.2.2 : ℚ))).sum =
              evalPolarSurface S (Sum.elim (maskBits mA) (Sum.elim (maskBits b0) (maskBits b1))))

  have hStage4 : ComposePolarSpec → ClosedPairPolarSpec → ClosedPairCobSpec := by
    intro hCP hCPP
    clear _hTF hUF
    intro B col hBip
    obtain ⟨hB_pw, _, hB_ftrue, _, hM_spec, h_cMM_len, hCyc_spec⟩ := hMG.2 B col hBip
    obtain ⟨hPS_reidx_raw, hPS_iso, hPS_du_raw, hPS_glue, hPS_bits, hPS_pop, hPS_deg⟩ := hPS
    have hPS_reidx : ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
        (e : J ≃ I) (S : PolarSurface I),
        (∀ assign : I → Bool,
          evalPolarSurface (polarReindex e S) (fun j => assign (e j)) = evalPolarSurface S assign) ∧
        (∀ r : Fin S.nComps, polarChiPunc (polarReindex e S) r = polarChiPunc S r) :=
      fun {I J} _ _ _ _ e S => hPS_reidx_raw I J e S
    have hPS_du : ∀ {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
        (S₁ : PolarSurface I₁) (S₂ : PolarSurface I₂),
        (∀ (a₁ : I₁ → Bool) (a₂ : I₂ → Bool),
          evalPolarSurface (polarDisjointUnion S₁ S₂) (Sum.elim a₁ a₂) =
            evalPolarSurface S₁ a₁ * evalPolarSurface S₂ a₂) ∧
        (∀ r₁ : Fin S₁.nComps,
          polarChiPunc (polarDisjointUnion S₁ S₂) (Fin.castAdd S₂.nComps r₁) = polarChiPunc S₁ r₁) ∧
        (∀ r₂ : Fin S₂.nComps,
          polarChiPunc (polarDisjointUnion S₁ S₂) (Fin.natAdd S₁.nComps r₂) = polarChiPunc S₂ r₂) :=
      fun {I₁ I₂} _ _ _ _ S₁ S₂ => hPS_du_raw I₁ I₂ S₁ S₂
    have h_eqv_map : ∀ {α : Type} {P Q : α → α → Prop},
        (∀ a b, P a b ↔ Q a b) → ∀ x y : α, Relation.EqvGen P x y ↔ Relation.EqvGen Q x y := by
      intro α P Q hpq x y
      constructor
      · intro h; induction h with
        | rel a b hr => exact Relation.EqvGen.rel _ _ ((hpq a b).mp hr)
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      · intro h; induction h with
        | rel a b hr => exact Relation.EqvGen.rel _ _ ((hpq a b).mpr hr)
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

    have h_headD_mem : ∀ (l : List ℕ) (d : ℕ), l ≠ [] → l.headD d ∈ l := by
      intro l d hl
      cases l with
      | nil => exact absurd rfl hl
      | cons a _ => exact List.mem_cons_self

    have h_sum_range : ∀ (N : ℕ) (F : ℕ → ℚ),
        ((List.range N).map F).sum = ∑ k ∈ Finset.range N, F k := by
      intro N F
      induction N with
      | zero => simp
      | succ N ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih,
              List.map_singleton, List.sum_singleton, Finset.sum_range_succ]

    have h_partner_mem_iff : ∀ (M : KhMatching), IsBipartiteMatching B col M →
        ∀ u : ℕ, khPartner M u ∈ B ↔ u ∈ B := by
      intro M hM u
      obtain ⟨_, _, _, hPairs, hPts⟩ := hM_spec M hM
      by_cases hu : u ∈ B
      · exact ⟨fun _ => hu, fun _ => (hPts u hu).1⟩
      · have hfix : khPartner M u = u := by
          unfold khPartner
          cases hfind : M.find? (fun p => Nat.beq p.1 u || Nat.beq p.2 u) with
          | none => rfl
          | some pv =>
              exfalso
              have hp_mem := List.mem_of_find?_eq_some hfind
              have hp_pred := List.find?_some hfind
              obtain ⟨hp1B, hp2B, _⟩ := hPairs pv hp_mem
              rcases Bool.or_eq_true_iff.mp hp_pred with h1 | h2
              · exact hu ((Nat.eq_of_beq_eq_true h1) ▸ hp1B)
              · exact hu ((Nat.eq_of_beq_eq_true h2) ▸ hp2B)
        rw [hfix]

    have h_card_filter_sum : ∀ {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
        (P : I₁ ⊕ I₂ → Prop) [DecidablePred P],
        (Finset.univ.filter P).card =
          (Finset.univ.filter (fun x : I₁ => P (Sum.inl x))).card +
          (Finset.univ.filter (fun y : I₂ => P (Sum.inr y))).card := by
      intro I₁ I₂ _ _ _ _ P _
      rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]

    have h_bpos_card : (Finset.univ.filter (fun x : B.toFinset => col x.val = true)).card = B.length / 2 := by
      rw [← hB_ftrue, ← List.toFinset_card_of_nodup (hB_pw.nodup.filter _)]
      apply Finset.card_bij (fun (x : B.toFinset) _ => x.val)
      · intro x hx
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨List.mem_toFinset.mp x.2, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ heq; exact Subtype.ext heq
      · intro a ha
        rw [List.mem_toFinset, List.mem_filter] at ha
        exact ⟨⟨a, List.mem_toFinset.mpr ha.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩, rfl⟩

    have h_chi_total : ∀ {I : Type} [Fintype I] [DecidableEq I]
        (S : PolarSurface I) (ptComp : B.toFinset → Fin S.nComps),
        (∀ r : Fin S.nComps,
          polarChiPunc S r =
            - ((Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ ptComp x = r)).card : ℤ)) →
        - ∑ r : Fin S.nComps, polarChiPunc S r = ((B.length / 2 : ℕ) : ℤ) := by
      intro I _ _ S ptComp hchi
      have h_eq_sum : ∑ r : Fin S.nComps, polarChiPunc S r =
          - ((∑ r : Fin S.nComps, (Finset.univ.filter (fun x : B.toFinset =>
              col x.val = true ∧ ptComp x = r)).card : ℕ) : ℤ) := by
        rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun r _ => hchi r)
      rw [h_eq_sum, neg_neg]
      congr 1
      rw [← h_bpos_card]
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_eq_single (ptComp x)]
      · simp
      · intro r _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot

    let BposSub := { x : B.toFinset // col x.val = true }
    have h_cMM_equiv : ∀ (M : KhMatching), IsBipartiteMatching B col M →
        ∃ eB : BposSub ≃ Fin (khCyclesOfMatchings M M).length,
          ∀ u : BposSub, u.val.val ∈ (khCyclesOfMatchings M M).getD (eB u).val [] := by
      intro M hM
      let cMM := khCyclesOfMatchings M M
      have hcMM := hCyc_spec M M hM hM
      have hPts := (hM_spec M hM).2.2.2.2
      let toCyc (u : BposSub) : Fin cMM.length :=
        ⟨khCycleIdxOfPt cMM u.1.1, (hcMM.2.2.2.1 u.1.1 (List.mem_toFinset.mp u.1.2)).1⟩
      have h_toCyc_mem : ∀ u : BposSub, u.1.1 ∈ cMM.getD (toCyc u).val [] :=
        fun u => (hcMM.2.2.2.1 u.1.1 (List.mem_toFinset.mp u.1.2)).2.1
      have h_inj : Function.Injective toCyc := by
        intro u₁ u₂ heq
        have hidx_eq : khCycleIdxOfPt cMM u₁.1.1 = khCycleIdxOfPt cMM u₂.1.1 := congrArg Fin.val heq
        have hu1B : u₁.1.1 ∈ B := List.mem_toFinset.mp u₁.1.2
        have hu2B : u₂.1.1 ∈ B := List.mem_toFinset.mp u₂.1.2
        have hEqv := (hcMM.2.2.2.2 u₁.1.1 hu1B u₂.1.1 hu2B).mp hidx_eq
        have h_pair_only : ∀ a b : ℕ,
            Relation.EqvGen (fun x y => khPartner M x = y ∨ khPartner M x = y) a b →
            (a ∈ B ↔ b ∈ B) ∧ (a ∈ B → b = a ∨ b = khPartner M a) := by
          intro a b hab
          induction hab with
          | rel x y hr =>
              have hy : khPartner M x = y := hr.elim id id
              subst hy
              exact ⟨(h_partner_mem_iff M hM x).symm, fun _ => Or.inr rfl⟩
          | refl x => exact ⟨Iff.rfl, fun _ => Or.inl rfl⟩
          | symm x y _ ih =>
              refine ⟨ih.1.symm, fun hyB => ?_⟩
              have hxB : x ∈ B := ih.1.mpr hyB
              rcases ih.2 hxB with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr ((hPts x hxB).2.2.1).symm
          | trans x y z _ _ ih1 ih2 =>
              refine ⟨ih1.1.trans ih2.1, fun hxB => ?_⟩
              have hyB : y ∈ B := ih1.1.mp hxB
              rcases ih1.2 hxB with rfl | rfl
              · exact ih2.2 hxB
              · rcases ih2.2 hyB with rfl | rfl
                · exact Or.inr rfl
                · exact Or.inl ((hPts x hxB).2.2.1)
        rcases (h_pair_only u₁.1.1 u₂.1.1 hEqv).2 hu1B with h_same | h_part
        · ext; exact h_same.symm
        · exfalso
          have hc2 := u₂.2
          rw [h_part, (hPts u₁.1.1 hu1B).2.2.2.1, u₁.2] at hc2
          cases hc2
      have h_surj : Function.Surjective toCyc := by
        intro i
        have hne := (hcMM.2.2.1 i.val i.isLt).1
        let hd := (cMM.getD i.val []).headD 0
        have hhd_mem : hd ∈ cMM.getD i.val [] := h_headD_mem _ 0 hne
        obtain ⟨hhd_B, hhd_part_mem, _⟩ := (hcMM.2.2.1 i.val i.isLt).2.2 hd hhd_mem
        by_cases hchd : col hd = true
        · let u : BposSub := ⟨⟨hd, List.mem_toFinset.mpr hhd_B⟩, hchd⟩
          refine ⟨u, Fin.ext ?_⟩
          exact (((hcMM.2.2.2.1 hd hhd_B).2.2 i.val i.isLt).mp hhd_mem).symm
        · have hpart_B : khPartner M hd ∈ B := (hPts hd hhd_B).1
          have hc_part : col (khPartner M hd) = true := by
            rw [(hPts hd hhd_B).2.2.2.1]; cases h0 : col hd <;> simp [h0] at hchd ⊢
          let u : BposSub := ⟨⟨khPartner M hd, List.mem_toFinset.mpr hpart_B⟩, hc_part⟩
          refine ⟨u, Fin.ext ?_⟩
          exact (((hcMM.2.2.2.1 _ hpart_B).2.2 i.val i.isLt).mp hhd_part_mem).symm
      let eB := Equiv.ofBijective toCyc ⟨h_inj, h_surj⟩
      exact ⟨eB, fun u => h_toCyc_mem u⟩

    have h_testBit_zero : ∀ k : ℕ, khTestBit 0 k = false := by
      intro k
      unfold khTestBit
      rw [Nat.zero_shiftRight]
      rfl

    have h_kronecker_polar : ∀ (nId K : ℕ)
        (S_id : PolarSurface (Fin nId ⊕ (Fin K ⊕ Fin K)))
        (ptComp : B.toFinset → Fin S_id.nComps)
        (eB : BposSub ≃ Fin nId)
        (φ : Fin K ≃ Fin S_id.nComps),
        S_id.pol = Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true)) →
        (∀ r : Fin S_id.nComps, S_id.d r = 0) →
        (∀ u : BposSub, S_id.compOf (Sum.inl (eB u)) = ptComp u.val) →
        (∀ k : Fin K, S_id.compOf (Sum.inr (Sum.inl k)) = φ k ∧ S_id.compOf (Sum.inr (Sum.inr k)) = φ k) →
        (∀ r : Fin S_id.nComps,
          polarChiPunc S_id r =
            - ((Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ ptComp x = r)).card : ℤ)) →
        ∀ a b : ℕ, a < (1 <<< K) → b < (1 <<< K) →
          evalPolarSurface S_id (Sum.elim (maskBits 0) (Sum.elim (maskBits a) (maskBits b))) =
            if a = b then 1 else 0 := by
      intro nId K S_id ptComp eB φ hpol hd heB hφ hchi a b ha hb
      let assign : Fin nId ⊕ (Fin K ⊕ Fin K) → Bool :=
        Sum.elim (maskBits 0) (Sum.elim (maskBits a) (maskBits b))
      have h_g_zero : ∀ k : Fin K, S_id.g (φ k) = 0 := by
        intro k
        let r := φ k
        have hchi_r := hchi r
        unfold polarChiPunc at hchi_r
        rw [h_card_filter_sum, h_card_filter_sum] at hchi_r
        have hc1 : (Finset.univ.filter (fun i : Fin nId => S_id.compOf (Sum.inl i) = r)).card =
            (Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ ptComp x = r)).card := by
          symm
          apply Finset.card_bij (fun (x : B.toFinset) hx => eB ⟨x, (Finset.mem_filter.mp hx).2.1⟩)
          · intro x hx
            obtain ⟨hcx, hpx⟩ := (Finset.mem_filter.mp hx).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heB ⟨x, hcx⟩).trans hpx⟩
          · intro x₁ hx₁ x₂ hx₂ heq
            have hsub := eB.injective heq
            exact congrArg Subtype.val hsub
          · intro i hi
            let u := eB.symm i
            have hcomp_i : S_id.compOf (Sum.inl i) = r := (Finset.mem_filter.mp hi).2
            have hpu : ptComp u.val = r := by
              rw [← heB u, eB.apply_symm_apply]
              exact hcomp_i
            exact ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hpu⟩, eB.apply_symm_apply i⟩
        have hc2 : (Finset.univ.filter (fun k' : Fin K => S_id.compOf (Sum.inr (Sum.inl k')) = r)).card = 1 := by
          have h_eq_sing : Finset.univ.filter (fun k' : Fin K => S_id.compOf (Sum.inr (Sum.inl k')) = r) = {k} := by
            ext k'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, (hφ k').1, r]
            exact φ.injective.eq_iff
          rw [h_eq_sing, Finset.card_singleton]
        have hc3 : (Finset.univ.filter (fun k' : Fin K => S_id.compOf (Sum.inr (Sum.inr k')) = r)).card = 1 := by
          have h_eq_sing : Finset.univ.filter (fun k' : Fin K => S_id.compOf (Sum.inr (Sum.inr k')) = r) = {k} := by
            ext k'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, (hφ k').2, r]
            exact φ.injective.eq_iff
          rw [h_eq_sing, Finset.card_singleton]
        rw [hc1, hc2, hc3] at hchi_r
        dsimp only [r] at hchi_r
        push_cast at hchi_r
        omega
      have h_wt_k : ∀ k : Fin K, polarCompWeight S_id (φ k) assign =
          if maskBits a k = maskBits b k then 1 else 0 := by
        intro k
        unfold polarCompWeight polarCompZeros
        rw [hd (φ k), h_g_zero k, zero_add, zero_add, pow_zero, h_card_filter_sum, h_card_filter_sum]
        have hz1 : (Finset.univ.filter (fun i : Fin nId =>
            S_id.compOf (Sum.inl i) = φ k ∧ assign (Sum.inl i) ≠ S_id.pol (Sum.inl i))).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ ⟨_, hne⟩
          rw [hpol] at hne
          dsimp only [assign, maskBits, Sum.elim_inl] at hne
          rw [h_testBit_zero] at hne
          exact hne rfl
        have hz2 : (Finset.univ.filter (fun k' : Fin K =>
            S_id.compOf (Sum.inr (Sum.inl k')) = φ k ∧
              assign (Sum.inr (Sum.inl k')) ≠ S_id.pol (Sum.inr (Sum.inl k')))).card =
            if maskBits a k = true then 1 else 0 := by
          by_cases hma : maskBits a k = true
          · have hs : Finset.univ.filter (fun k' : Fin K =>
                S_id.compOf (Sum.inr (Sum.inl k')) = φ k ∧
                  assign (Sum.inr (Sum.inl k')) ≠ S_id.pol (Sum.inr (Sum.inl k'))) = {k} := by
              ext k'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                (hφ k').1, φ.injective.eq_iff, hpol, assign, Sum.elim_inr, Sum.elim_inl]
              constructor
              · exact And.left
              · rintro rfl; simp [hma]
            rw [hs, Finset.card_singleton, if_pos hma]
          · rw [if_neg hma, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro k' _ ⟨h1, h2⟩
            have hk' : k' = k := φ.injective ((hφ k').1.symm.trans h1)
            rw [hk', hpol] at h2
            dsimp only [assign, Sum.elim_inr, Sum.elim_inl] at h2
            cases h0 : maskBits a k
            · exact h2 h0
            · exact hma h0
        have hz3 : (Finset.univ.filter (fun k' : Fin K =>
            S_id.compOf (Sum.inr (Sum.inr k')) = φ k ∧
              assign (Sum.inr (Sum.inr k')) ≠ S_id.pol (Sum.inr (Sum.inr k')))).card =
            if maskBits b k = false then 1 else 0 := by
          by_cases hmb : maskBits b k = false
          · have hs : Finset.univ.filter (fun k' : Fin K =>
                S_id.compOf (Sum.inr (Sum.inr k')) = φ k ∧
                  assign (Sum.inr (Sum.inr k')) ≠ S_id.pol (Sum.inr (Sum.inr k'))) = {k} := by
              ext k'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                (hφ k').2, φ.injective.eq_iff, hpol, assign, Sum.elim_inr]
              constructor
              · exact And.left
              · rintro rfl; simp [hmb]
            rw [hs, Finset.card_singleton, if_pos hmb]
          · rw [if_neg hmb, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro k' _ ⟨h1, h2⟩
            have hk' : k' = k := φ.injective ((hφ k').2.symm.trans h1)
            rw [hk', hpol] at h2
            dsimp only [assign, Sum.elim_inr] at h2
            cases h0 : maskBits b k
            · exact hmb h0
            · exact h2 h0
        rw [hz1, hz2, hz3, zero_add]
        cases maskBits a k <;> cases maskBits b k <;> simp
      unfold evalPolarSurface
      rw [← Fintype.prod_equiv φ _ (fun r => polarCompWeight S_id r assign) (fun _ => rfl)]
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl]
        apply Finset.prod_eq_one
        intro k _
        rw [h_wt_k k, if_pos rfl]
      · rw [if_neg hab]
        obtain ⟨e_bits, he_bits⟩ := hPS_bits K
        have hne_fn : (maskBits a : Fin K → Bool) ≠ maskBits b := by
          intro hfn
          have hsub : (⟨a, ha⟩ : { bits : ℕ // bits < 1 <<< K }) = ⟨b, hb⟩ := by
            apply e_bits.injective
            rw [he_bits, he_bits, hfn]
          exact hab (congrArg Subtype.val hsub)
        have hex_k : ∃ k : Fin K, maskBits a k ≠ maskBits b k := by
          by_contra hall
          push_neg at hall
          exact hne_fn (funext hall)
        obtain ⟨k0, hk0⟩ := hex_k
        exact Finset.prod_eq_zero (Finset.mem_univ k0) (by rw [h_wt_k k0, if_neg hk0])

    have h_cyc_comp_equiv : ∀ (Ma Mb : KhMatching),
        IsBipartiteMatching B col Ma → IsBipartiteMatching B col Mb →
        let cycs := khCyclesOfMatchings Ma Mb
        ∀ {nC : ℕ} (ptComp : B.toFinset → Fin nC) (fComp : Fin cycs.length → Fin nC),
          Function.Surjective ptComp →
          (∀ x y : B.toFinset, ptComp x = ptComp y ↔
            Relation.EqvGen (fun u v => khPartner Ma u = v ∨ khPartner Mb u = v) x.val y.val) →
          (∀ (k : Fin cycs.length) (x : B.toFinset), x.val ∈ cycs.getD k.val [] → fComp k = ptComp x) →
          Function.Bijective fComp := by
      intro Ma Mb hMa hMb cycs nC ptComp fComp hsurj hiff hfC
      have hc := hCyc_spec Ma Mb hMa hMb
      constructor
      · intro k₁ k₂ heq
        let hd₁ := (cycs.getD k₁.val []).headD 0
        let hd₂ := (cycs.getD k₂.val []).headD 0
        have hm₁ := h_headD_mem _ 0 (hc.2.2.1 k₁.val k₁.isLt).1
        have hm₂ := h_headD_mem _ 0 (hc.2.2.1 k₂.val k₂.isLt).1
        have hB₁ := ((hc.2.2.1 k₁.val k₁.isLt).2.2 hd₁ hm₁).1
        have hB₂ := ((hc.2.2.1 k₂.val k₂.isLt).2.2 hd₂ hm₂).1
        have hp_eq : ptComp ⟨hd₁, List.mem_toFinset.mpr hB₁⟩ = ptComp ⟨hd₂, List.mem_toFinset.mpr hB₂⟩ := by
          rw [← hfC k₁ _ hm₁, ← hfC k₂ _ hm₂, heq]
        have heqv := (hiff _ _).mp hp_eq
        have hidx_eq : khCycleIdxOfPt cycs hd₁ = khCycleIdxOfPt cycs hd₂ := (hc.2.2.2.2 hd₁ hB₁ hd₂ hB₂).mpr heqv
        have hk1 : k₁.val = khCycleIdxOfPt cycs hd₁ := ((hc.2.2.2.1 hd₁ hB₁).2.2 k₁.val k₁.isLt).mp hm₁
        have hk2 : k₂.val = khCycleIdxOfPt cycs hd₂ := ((hc.2.2.2.1 hd₂ hB₂).2.2 k₂.val k₂.isLt).mp hm₂
        exact Fin.ext (hk1.trans (hidx_eq.trans hk2.symm))
      · intro r
        obtain ⟨x, rfl⟩ := hsurj r
        have hxB : x.val ∈ B := List.mem_toFinset.mp x.2
        let k : Fin cycs.length := ⟨khCycleIdxOfPt cycs x.val, (hc.2.2.2.1 x.val hxB).1⟩
        exact ⟨k, hfC k x (hc.2.2.2.1 x.val hxB).2.1⟩

    have h_master_glue : ∀ (Ma Mb : KhMatching),
        IsBipartiteMatching B col Ma → IsBipartiteMatching B col Mb →
        let cmid := khCyclesOfMatchings Ma Mb
        let m := cmid.length
        ∀ {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
          (S₁ : PolarSurface (I₁ ⊕ Fin m)) (p₁ : B.toFinset → Fin S₁.nComps)
          (S₂ : PolarSurface (I₂ ⊕ Fin m)) (p₂ : B.toFinset → Fin S₂.nComps),
          Function.Surjective p₁ → Function.Surjective p₂ →
          (∀ k : Fin m, S₁.pol (Sum.inr k) = true) →
          (∀ k : Fin m, S₂.pol (Sum.inr k) = false) →
          (∀ r₁, S₁.d r₁ = 0) → (∀ r₂, S₂.d r₂ = 0) →
          (∀ k : Fin m, ∀ x : B.toFinset, x.val ∈ cmid.getD k.val [] → S₁.compOf (Sum.inr k) = p₁ x) →
          (∀ k : Fin m, ∀ x : B.toFinset, x.val ∈ cmid.getD k.val [] → S₂.compOf (Sum.inr k) = p₂ x) →
          (∀ r₁, polarChiPunc S₁ r₁ =
            - ((Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ p₁ x = r₁)).card : ℤ)) →
          (∀ r₂, polarChiPunc S₂ r₂ =
            - ((Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ p₂ x = r₂)).card : ℤ)) →
          ∃ (S_glued : PolarSurface (I₁ ⊕ I₂)) (p_glued : B.toFinset → Fin S_glued.nComps),
            Function.Surjective p_glued ∧
            S_glued.pol = Sum.elim (fun i₁ => S₁.pol (Sum.inl i₁)) (fun i₂ => S₂.pol (Sum.inl i₂)) ∧
            (∀ c, S_glued.d c = 0) ∧
            (∀ x y : B.toFinset, p_glued x = p_glued y ↔
              Relation.EqvGen (fun a b : B.toFinset => p₁ a = p₁ b ∨ p₂ a = p₂ b) x y) ∧
            (∀ (i₁ : I₁) (x : B.toFinset), S₁.compOf (Sum.inl i₁) = p₁ x →
              S_glued.compOf (Sum.inl i₁) = p_glued x) ∧
            (∀ (i₂ : I₂) (x : B.toFinset), S₂.compOf (Sum.inl i₂) = p₂ x →
              S_glued.compOf (Sum.inr i₂) = p_glued x) ∧
            (∀ c : Fin S_glued.nComps,
              polarChiPunc S_glued c =
                - 2 * ((Finset.univ.filter (fun x : B.toFinset =>
                  col x.val = true ∧ p_glued x = c)).card : ℤ)) ∧
            (∀ (a₁ : I₁ → Bool) (a₂ : I₂ → Bool),
              ((List.range (1 <<< m)).map (fun bits =>
                evalPolarSurface S₁ (Sum.elim a₁ (maskBits bits)) *
                  evalPolarSurface S₂ (Sum.elim a₂ (maskBits bits)))).sum =
                evalPolarSurface S_glued (Sum.elim a₁ a₂)) := by
      intro Ma Mb hMa hMb cmid m I₁ I₂ _ _ _ _ S₁ p₁ S₂ p₂ hp₁ hp₂ hpol₁ hpol₂ hd₁ hd₂ hc₁ hc₂ hchi₁ hchi₂
      have hcm := hCyc_spec Ma Mb hMa hMb
      let S_du := polarDisjointUnion S₁ S₂
      let shufFwd : (I₁ ⊕ I₂) ⊕ (Fin m ⊕ Fin m) → (I₁ ⊕ Fin m) ⊕ (I₂ ⊕ Fin m)
        | Sum.inl (Sum.inl i₁) => Sum.inl (Sum.inl i₁)
        | Sum.inl (Sum.inr i₂) => Sum.inr (Sum.inl i₂)
        | Sum.inr (Sum.inl k) => Sum.inl (Sum.inr k)
        | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr k)
      let shufInv : (I₁ ⊕ Fin m) ⊕ (I₂ ⊕ Fin m) → (I₁ ⊕ I₂) ⊕ (Fin m ⊕ Fin m)
        | Sum.inl (Sum.inl i₁) => Sum.inl (Sum.inl i₁)
        | Sum.inl (Sum.inr k) => Sum.inr (Sum.inl k)
        | Sum.inr (Sum.inl i₂) => Sum.inl (Sum.inr i₂)
        | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr k)
      let e_shuf : ((I₁ ⊕ I₂) ⊕ (Fin m ⊕ Fin m)) ≃ ((I₁ ⊕ Fin m) ⊕ (I₂ ⊕ Fin m)) :=
        { toFun := shufFwd
          invFun := shufInv
          left_inv := by rintro ((i₁ | i₂) | (k | k)) <;> rfl
          right_inv := by rintro ((i₁ | k) | (i₂ | k)) <;> rfl }
      let S_comb := polarReindex e_shuf S_du
      have h_neck_pol : ∀ k : Fin m,
          S_comb.pol (Sum.inr (Sum.inl k)) = true ∧ S_comb.pol (Sum.inr (Sum.inr k)) = false :=
        fun k => ⟨hpol₁ k, hpol₂ k⟩
      obtain ⟨S_glued, π, hπ_surj, hpol_g, hcomp_g, hπ_iff, hd_g, hchi_g, heval_g⟩ :=
        hPS_glue (I₁ ⊕ I₂) m S_comb h_neck_pol
      let inl₁ : Fin S₁.nComps → Fin S_comb.nComps := Fin.castAdd S₂.nComps
      let inr₂ : Fin S₂.nComps → Fin S_comb.nComps := Fin.natAdd S₁.nComps
      have h_agree : ∀ x : B.toFinset, π (inl₁ (p₁ x)) = π (inr₂ (p₂ x)) := by
        intro x
        have hxB : x.val ∈ B := List.mem_toFinset.mp x.2
        let k : Fin m := ⟨khCycleIdxOfPt cmid x.val, (hcm.2.2.2.1 x.val hxB).1⟩
        have hxk : x.val ∈ cmid.getD k.val [] := (hcm.2.2.2.1 x.val hxB).2.1
        rw [hπ_iff]
        exact Relation.EqvGen.rel _ _ ⟨k, congrArg inl₁ (hc₁ k x hxk), congrArg inr₂ (hc₂ k x hxk)⟩
      let p_glued (x : B.toFinset) : Fin S_glued.nComps := π (inl₁ (p₁ x))
      refine ⟨S_glued, p_glued, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c
        obtain ⟨w, rfl⟩ := hπ_surj c
        refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) w
        · obtain ⟨x, rfl⟩ := hp₁ r₁
          exact ⟨x, rfl⟩
        · obtain ⟨x, rfl⟩ := hp₂ r₂
          exact ⟨x, h_agree x⟩
      · ext (i₁ | i₂) <;> rw [hpol_g] <;> rfl
      · intro c
        rw [hd_g c]
        apply Finset.sum_eq_zero
        intro w _
        dsimp only [S_comb, polarReindex, S_du, polarDisjointUnion]
        exact Fin.addCases (fun r₁ => (Fin.addCases_left r₁).trans (hd₁ r₁))
          (fun r₂ => (Fin.addCases_right r₂).trans (hd₂ r₂)) w
      · intro x y
        constructor
        · intro hpeq
          have hneck := (hπ_iff _ _).mp hpeq
          let rep₁ (r₁ : Fin S₁.nComps) : B.toFinset := Classical.choose (hp₁ r₁)
          let rep₂ (r₂ : Fin S₂.nComps) : B.toFinset := Classical.choose (hp₂ r₂)
          have hrep₁ : ∀ r₁, p₁ (rep₁ r₁) = r₁ := fun r₁ => Classical.choose_spec (hp₁ r₁)
          have hrep₂ : ∀ r₂, p₂ (rep₂ r₂) = r₂ := fun r₂ => Classical.choose_spec (hp₂ r₂)
          let repW : Fin (S₁.nComps + S₂.nComps) → B.toFinset := Fin.addCases rep₁ rep₂
          let E12 := fun a b : B.toFinset => p₁ a = p₁ b ∨ p₂ a = p₂ b
          have h_neck_to_E : ∀ u v,
              Relation.EqvGen (fun r₁ r₂ => ∃ k : Fin m,
                S_comb.compOf (Sum.inr (Sum.inl k)) = r₁ ∧ S_comb.compOf (Sum.inr (Sum.inr k)) = r₂) u v →
              Relation.EqvGen E12 (repW u) (repW v) := by
            intro u v huv
            induction huv with
            | rel a b hab =>
                obtain ⟨k, rfl, rfl⟩ := hab
                have hne := (hcm.2.2.1 k.val k.isLt).1
                let hd := (cmid.getD k.val []).headD 0
                have hhd_mem := h_headD_mem _ 0 hne
                have hhd_B := ((hcm.2.2.1 k.val k.isLt).2.2 hd hhd_mem).1
                let z : B.toFinset := ⟨hd, List.mem_toFinset.mpr hhd_B⟩
                have ha_eq : S_comb.compOf (Sum.inr (Sum.inl k)) = inl₁ (p₁ z) :=
                  congrArg inl₁ (hc₁ k z hhd_mem)
                have hb_eq : S_comb.compOf (Sum.inr (Sum.inr k)) = inr₂ (p₂ z) :=
                  congrArg inr₂ (hc₂ k z hhd_mem)
                rw [ha_eq, hb_eq]
                dsimp only [repW, inl₁, inr₂]
                rw [Fin.addCases_left, Fin.addCases_right]
                exact Relation.EqvGen.trans _ z _
                  (Relation.EqvGen.rel _ _ (Or.inl (hrep₁ (p₁ z))))
                  (Relation.EqvGen.rel _ _ (Or.inr (hrep₂ (p₂ z)).symm))
            | refl _ => exact Relation.EqvGen.refl _
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
          have hmid := h_neck_to_E (inl₁ (p₁ x)) (inl₁ (p₁ y)) hneck
          dsimp only [repW, inl₁] at hmid
          rw [Fin.addCases_left, Fin.addCases_left] at hmid
          exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ (Or.inl (hrep₁ (p₁ x)).symm))
            (Relation.EqvGen.trans _ _ _ hmid (Relation.EqvGen.rel _ _ (Or.inl (hrep₁ (p₁ y)))))
        · intro hE
          induction hE with
          | rel a b hr =>
              rcases hr with hp1_ab | hp2_ab
              · dsimp only [p_glued]; rw [hp1_ab]
              · dsimp only [p_glued]; rw [h_agree a, h_agree b, hp2_ab]
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      · intro i₁ x hx
        have h1 : S_comb.compOf (Sum.inl (Sum.inl i₁)) = inl₁ (p₁ x) := congrArg inl₁ hx
        rw [hcomp_g, h1]
      · intro i₂ x hx
        have h2 : S_comb.compOf (Sum.inl (Sum.inr i₂)) = inr₂ (p₂ x) := congrArg inr₂ hx
        rw [hcomp_g, h2, ← h_agree x]
      · intro c
        rw [hchi_g c, Finset.sum_filter]
        have h_re : ∀ r : Fin S_comb.nComps, (if π r = c then polarChiPunc S_comb r else 0) =
            if π r = c then polarChiPunc S_du r else 0 := by
          intro r
          rw [(hPS_reidx e_shuf S_du).2 r]
        simp_rw [h_re]
        have h_split_sum : (∑ r : Fin S_comb.nComps, if π r = c then polarChiPunc S_du r else 0) =
            (∑ r₁ : Fin S₁.nComps, if π (inl₁ r₁) = c then polarChiPunc S_du (inl₁ r₁) else 0) +
            (∑ r₂ : Fin S₂.nComps, if π (inr₂ r₂) = c then polarChiPunc S_du (inr₂ r₂) else 0) :=
          Fin.sum_univ_add (fun r : Fin (S₁.nComps + S₂.nComps) => if π r = c then polarChiPunc S_du r else 0)
        rw [h_split_sum]
        have hs1 : (∑ r₁ : Fin S₁.nComps, if π (inl₁ r₁) = c then polarChiPunc S_du (inl₁ r₁) else 0) =
            - ((Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ p_glued x = c)).card : ℤ) := by
          have h_term1 : ∀ r₁ : Fin S₁.nComps,
              (if π (inl₁ r₁) = c then polarChiPunc S_du (inl₁ r₁) else 0) =
                - ((Finset.univ.filter (fun x : B.toFinset =>
                    (col x.val = true ∧ p_glued x = c) ∧ p₁ x = r₁)).card : ℤ) := by
            intro r₁
            have hdu1 : polarChiPunc S_du (inl₁ r₁) = polarChiPunc S₁ r₁ := (hPS_du S₁ S₂).2.1 r₁
            rw [hdu1, hchi₁ r₁]
            by_cases hπ1 : π (inl₁ r₁) = c
            · rw [if_pos hπ1]
              congr 3; ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, p_glued]
              exact ⟨fun ⟨hc, hp⟩ => ⟨⟨hc, hp.symm ▸ hπ1⟩, hp⟩, fun ⟨⟨hc, _⟩, hp⟩ => ⟨hc, hp⟩⟩
            · rw [if_neg hπ1]
              have hemp : Finset.univ.filter (fun x : B.toFinset =>
                  (col x.val = true ∧ p_glued x = c) ∧ p₁ x = r₁) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro x _ ⟨⟨_, hpg⟩, hp⟩
                exact hπ1 (hp ▸ hpg)
              rw [hemp]; simp
          simp_rw [h_term1]
          rw [Finset.sum_neg_distrib, ← Nat.cast_sum]
          congr 2
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_eq_single (p₁ x)]
          · simp
          · intro r₁ _ hne; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hs2 : (∑ r₂ : Fin S₂.nComps, if π (inr₂ r₂) = c then polarChiPunc S_du (inr₂ r₂) else 0) =
            - ((Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ p_glued x = c)).card : ℤ) := by
          have h_term2 : ∀ r₂ : Fin S₂.nComps,
              (if π (inr₂ r₂) = c then polarChiPunc S_du (inr₂ r₂) else 0) =
                - ((Finset.univ.filter (fun x : B.toFinset =>
                    (col x.val = true ∧ p_glued x = c) ∧ p₂ x = r₂)).card : ℤ) := by
            intro r₂
            have hdu2 : polarChiPunc S_du (inr₂ r₂) = polarChiPunc S₂ r₂ := (hPS_du S₁ S₂).2.2 r₂
            rw [hdu2, hchi₂ r₂]
            by_cases hπ2 : π (inr₂ r₂) = c
            · rw [if_pos hπ2]
              congr 3; ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hc, hp⟩
                exact ⟨⟨hc, (h_agree x).trans (hp.symm ▸ hπ2)⟩, hp⟩
              · rintro ⟨⟨hc, _⟩, hp⟩
                exact ⟨hc, hp⟩
            · rw [if_neg hπ2]
              have hemp : Finset.univ.filter (fun x : B.toFinset =>
                  (col x.val = true ∧ p_glued x = c) ∧ p₂ x = r₂) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro x _ ⟨⟨_, hpg⟩, hp⟩
                exact hπ2 (hp ▸ (h_agree x).symm.trans hpg)
              rw [hemp]; simp
          simp_rw [h_term2]
          rw [Finset.sum_neg_distrib, ← Nat.cast_sum]
          congr 2
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_eq_single (p₂ x)]
          · simp
          · intro r₂ _ hne; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hs1, hs2]
        ring
      · intro a₁ a₂
        rw [← heval_g (Sum.elim a₁ a₂)]
        congr 1
        apply List.map_congr_left
        intro bits _
        have h_ass_eq : Sum.elim (Sum.elim a₁ a₂) (Sum.elim (maskBits bits) (maskBits bits)) =
            (fun j => Sum.elim (Sum.elim a₁ (maskBits bits)) (Sum.elim a₂ (maskBits bits)) (e_shuf j)) := by
          ext ((i₁ | i₂) | (k | k)) <;> rfl
        rw [h_ass_eq, (hPS_reidx e_shuf S_du).1 _, (hPS_du S₁ S₂).1]

    have h_kernel_iso : ∀ {I : Type} [Fintype I] [DecidableEq I]
        (SL SR : PolarSurface I)
        (pL : B.toFinset → Fin SL.nComps) (pR : B.toFinset → Fin SR.nComps),
        Function.Surjective pL → Function.Surjective pR →
        SL.pol = SR.pol →
        (∀ r, SL.d r = 0) → (∀ r', SR.d r' = 0) →
        (∀ x y : B.toFinset, pL x = pL y ↔ pR x = pR y) →
        (∀ i : I, ∃ x : B.toFinset, SL.compOf i = pL x ∧ SR.compOf i = pR x) →
        (∀ r, polarChiPunc SL r =
          - 2 * ((Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ pL x = r)).card : ℤ)) →
        (∀ r', polarChiPunc SR r' =
          - 2 * ((Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ pR x = r')).card : ℤ)) →
        evalPolarSurface SL = evalPolarSurface SR := by
      intro I _ _ SL SR pL pR hpL hpR hpol hdL hdR hker hcomp hchiL hchiR
      apply hPS_iso I SL SR
      let φ_fn (r : Fin SL.nComps) : Fin SR.nComps := pR (Classical.choose (hpL r))
      let ψ_fn (r' : Fin SR.nComps) : Fin SL.nComps := pL (Classical.choose (hpR r'))
      have hφ_pL : ∀ x : B.toFinset, φ_fn (pL x) = pR x := fun x =>
        (hker _ x).mp (Classical.choose_spec (hpL (pL x)))
      have hψ_pR : ∀ x : B.toFinset, ψ_fn (pR x) = pL x := fun x =>
        (hker _ x).mpr (Classical.choose_spec (hpR (pR x)))
      let φ : Fin SL.nComps ≃ Fin SR.nComps :=
        { toFun := φ_fn
          invFun := ψ_fn
          left_inv := fun r => by obtain ⟨x, rfl⟩ := hpL r; rw [hφ_pL x, hψ_pR x]
          right_inv := fun r' => by obtain ⟨x, rfl⟩ := hpR r'; rw [hψ_pR x, hφ_pL x] }
      refine ⟨hpol, φ, ?_, ?_, ?_⟩
      · intro i
        obtain ⟨x, hxL, hxR⟩ := hcomp i
        rw [hxL, hxR]
        exact hφ_pL x
      · intro r; rw [hdR, hdL]
      · intro r
        rw [hchiR (φ r), hchiL r]
        have hcard_eq : (Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ pR x = φ r)).card =
            (Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ pL x = r)).card := by
          congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine and_congr_right' ?_
          rw [← hφ_pL x]
          exact φ.injective.eq_iff
        rw [hcard_eq]

    have h_eqv3_toFinset : ∀ (M1 M2 M3 : KhMatching),
        IsBipartiteMatching B col M1 → IsBipartiteMatching B col M2 → IsBipartiteMatching B col M3 →
        ∀ x y : B.toFinset,
          Relation.EqvGen (fun u v : ℕ => khPartner M1 u = v ∨ khPartner M2 u = v ∨ khPartner M3 u = v) x.val y.val ↔
          Relation.EqvGen (fun a b : B.toFinset =>
            khPartner M1 a.val = b.val ∨ khPartner M2 a.val = b.val ∨ khPartner M3 a.val = b.val) x y := by
      intro M1 M2 M3 hM1 hM2 hM3 x y
      let RN := fun u v : ℕ => khPartner M1 u = v ∨ khPartner M2 u = v ∨ khPartner M3 u = v
      let RB := fun a b : B.toFinset => khPartner M1 a.val = b.val ∨ khPartner M2 a.val = b.val ∨ khPartner M3 a.val = b.val
      constructor
      · intro hN
        have h_ind : ∀ u v : ℕ, Relation.EqvGen RN u v →
            (u ∈ B ↔ v ∈ B) ∧
            (∀ (hu : u ∈ B) (hv : v ∈ B),
              Relation.EqvGen RB ⟨u, List.mem_toFinset.mpr hu⟩ ⟨v, List.mem_toFinset.mpr hv⟩) := by
          intro u v huv
          induction huv with
          | rel a b hr =>
              rcases hr with rfl | rfl | rfl
              · exact ⟨(h_partner_mem_iff M1 hM1 a).symm, fun _ _ => Relation.EqvGen.rel _ _ (Or.inl rfl)⟩
              · exact ⟨(h_partner_mem_iff M2 hM2 a).symm, fun _ _ => Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))⟩
              · exact ⟨(h_partner_mem_iff M3 hM3 a).symm, fun _ _ => Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))⟩
          | refl _ => exact ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _⟩
          | symm _ _ _ ih => exact ⟨ih.1.symm, fun hv hu => Relation.EqvGen.symm _ _ (ih.2 hu hv)⟩
          | trans a b c _ _ ih1 ih2 =>
              refine ⟨ih1.1.trans ih2.1, fun ha hc => ?_⟩
              have hb : b ∈ B := ih1.1.mp ha
              exact Relation.EqvGen.trans _ _ _ (ih1.2 ha hb) (ih2.2 hb hc)
        exact (h_ind x.val y.val hN).2 (List.mem_toFinset.mp x.2) (List.mem_toFinset.mp y.2)
      · intro hB
        induction hB with
        | rel a b hr => exact Relation.EqvGen.rel _ _ hr
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

    have h_eqvGen_or : ∀ {α : Type} (P Q : α → α → Prop) (x y : α),
        Relation.EqvGen (fun a b => Relation.EqvGen P a b ∨ Relation.EqvGen Q a b) x y ↔
        Relation.EqvGen (fun a b => P a b ∨ Q a b) x y := by
      intro α P Q x y
      constructor
      · intro h
        induction h with
        | rel a b hr =>
            rcases hr with hP | hQ
            · induction hP with
              | rel u v hp => exact Relation.EqvGen.rel _ _ (Or.inl hp)
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
            · induction hQ with
              | rel u v hq => exact Relation.EqvGen.rel _ _ (Or.inr hq)
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      · intro h
        induction h with
        | rel a b hr =>
            exact Relation.EqvGen.rel _ _
              (hr.elim (fun hp => Or.inl (Relation.EqvGen.rel _ _ hp))
                       (fun hq => Or.inr (Relation.EqvGen.rel _ _ hq)))
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

    let e_slot1 (A B_t C : Type) : (B_t ⊕ C) ⊕ A ≃ A ⊕ (B_t ⊕ C) :=
      { toFun := fun | Sum.inl (Sum.inl b) => Sum.inr (Sum.inl b)
                     | Sum.inl (Sum.inr c) => Sum.inr (Sum.inr c)
                     | Sum.inr a => Sum.inl a
        invFun := fun | Sum.inl a => Sum.inr a
                      | Sum.inr (Sum.inl b) => Sum.inl (Sum.inl b)
                      | Sum.inr (Sum.inr c) => Sum.inl (Sum.inr c)
        left_inv := by rintro ((b | c) | a) <;> rfl
        right_inv := by rintro (a | (b | c)) <;> rfl }
    let e_slot2 (A B_t C : Type) : (A ⊕ C) ⊕ B_t ≃ A ⊕ (B_t ⊕ C) :=
      { toFun := fun | Sum.inl (Sum.inl a) => Sum.inl a
                     | Sum.inl (Sum.inr c) => Sum.inr (Sum.inr c)
                     | Sum.inr b => Sum.inr (Sum.inl b)
        invFun := fun | Sum.inl a => Sum.inl (Sum.inl a)
                      | Sum.inr (Sum.inl b) => Sum.inr b
                      | Sum.inr (Sum.inr c) => Sum.inl (Sum.inr c)
        left_inv := by rintro ((a | c) | b) <;> rfl
        right_inv := by rintro (a | (b | c)) <;> rfl }
    let e_slot3 (A B_t C : Type) : (A ⊕ B_t) ⊕ C ≃ A ⊕ (B_t ⊕ C) :=
      { toFun := fun | Sum.inl (Sum.inl a) => Sum.inl a
                     | Sum.inl (Sum.inr b) => Sum.inr (Sum.inl b)
                     | Sum.inr c => Sum.inr (Sum.inr c)
        invFun := fun | Sum.inl a => Sum.inl (Sum.inl a)
                      | Sum.inr (Sum.inl b) => Sum.inl (Sum.inr b)
                      | Sum.inr (Sum.inr c) => Sum.inr c
        left_inv := by rintro ((a | b) | c) <;> rfl
        right_inv := by rintro (a | (b | c)) <;> rfl }

    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

    · intro M0 M1 f hM0 hM1 hsupp
      let c01 := khCyclesOfMatchings M0 M1
      constructor
      · ext m01
        by_cases hm01 : m01 < (1 <<< c01.length)
        · let c00 := khCyclesOfMatchings M0 M0
          obtain ⟨_, S, ptComp, hsurj, hpol, hd, hiff, hc_inl, hc_mid, hc_out, hchi, hev⟩ :=
            hCP B col hBip M0 M0 M1 hM0 hM0 hM1
          obtain ⟨eB, heB_mem⟩ := h_cMM_equiv M0 hM0
          have h_iff01 : ∀ x y : B.toFinset, ptComp x = ptComp y ↔
              Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v) x.val y.val :=
            fun x y => (hiff x y).trans (h_eqv_map (fun _ _ => by tauto) x.val y.val)
          have hbij := h_cyc_comp_equiv M0 M1 hM0 hM1 ptComp (fun k => S.compOf (Sum.inr (Sum.inl k)))
            hsurj h_iff01 hc_mid
          let φ := Equiv.ofBijective _ hbij
          have hφ_both : ∀ k : Fin c01.length,
              S.compOf (Sum.inr (Sum.inl k)) = φ k ∧ S.compOf (Sum.inr (Sum.inr k)) = φ k := by
            intro k
            refine ⟨rfl, ?_⟩
            have hne := ((hCyc_spec M0 M1 hM0 hM1).2.2.1 k.val k.isLt).1
            have hm := h_headD_mem _ 0 hne
            have hB := (((hCyc_spec M0 M1 hM0 hM1).2.2.1 k.val k.isLt).2.2 _ hm).1
            rw [hc_out k ⟨_, List.mem_toFinset.mpr hB⟩ hm, ← hc_mid k ⟨_, List.mem_toFinset.mpr hB⟩ hm]
            rfl
          have hkron := h_kronecker_polar c00.length c01.length S ptComp eB φ hpol hd
            (fun u => hc_inl (eB u) u.val (heB_mem u)) hφ_both hchi
          unfold cobCompQ
          rw [h_sum_range]
          have h0_mem : 0 ∈ Finset.range (1 <<< c00.length) := by
            rw [Finset.mem_range, Nat.shiftLeft_eq, one_mul]
            exact Nat.two_pow_pos _
          rw [Finset.sum_eq_single 0]
          · rw [h_sum_range, Finset.sum_eq_single m01]
            · dsimp only [cobIdQ]
              rw [if_pos rfl, one_mul, hev 0 m01 m01 hm01, hkron m01 m01 hm01 hm01, if_pos rfl, mul_one]
            · intro m' hm'_in hne
              rw [hev 0 m' m01 hm01, hkron m' m01 (Finset.mem_range.mp hm'_in) hm01, if_neg hne, mul_zero]
            · intro hnot; exact absurd (Finset.mem_range.mpr hm01) hnot
          · intro m00 _ hne0
            rw [h_sum_range]
            apply Finset.sum_eq_zero
            intro m' _
            simp [cobIdQ, hne0]
          · intro hnot; exact absurd h0_mem hnot
        · have hf0 : f m01 = 0 := by
            by_contra hnz; exact hm01 (hsupp m01 hnz)
          rw [hf0]
          unfold cobCompQ
          rw [h_sum_range]
          apply Finset.sum_eq_zero
          intro m00 _
          rw [h_sum_range]
          apply Finset.sum_eq_zero
          intro m' _
          have hemp : (khComposeBasis M0 m00 M0 m' M1).filter (fun p => Nat.beq p.1 m01) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp hbeq
            have heq := Nat.eq_of_beq_eq_true hbeq
            have hlt := (hCP B col hBip M0 M0 M1 hM0 hM0 hM1).1 m00 m' p hp
            exact hm01 (heq ▸ hlt)
          rw [hemp]; simp
      · ext m01
        by_cases hm01 : m01 < (1 <<< c01.length)
        · let c11 := khCyclesOfMatchings M1 M1
          obtain ⟨_, S_raw, ptComp, hsurj, hpol, hd, hiff, hc_inl, hc_mid, hc_out, hchi, hev⟩ :=
            hCP B col hBip M0 M1 M1 hM0 hM1 hM1
          obtain ⟨eB, heB_mem⟩ := h_cMM_equiv M1 hM1
          let e_sw : Fin c11.length ⊕ (Fin c01.length ⊕ Fin c01.length) ≃
              Fin c01.length ⊕ (Fin c11.length ⊕ Fin c01.length) :=
            { toFun := fun | Sum.inl i => Sum.inr (Sum.inl i)
                           | Sum.inr (Sum.inl k) => Sum.inl k
                           | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr k)
              invFun := fun | Sum.inl k => Sum.inr (Sum.inl k)
                            | Sum.inr (Sum.inl i) => Sum.inl i
                            | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr k)
              left_inv := by rintro (i | (k | k)) <;> rfl
              right_inv := by rintro (k | (i | k)) <;> rfl }
          let S := polarReindex e_sw S_raw
          have h_iff01 : ∀ x y : B.toFinset, ptComp x = ptComp y ↔
              Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v) x.val y.val :=
            fun x y => (hiff x y).trans (h_eqv_map (fun _ _ => by tauto) x.val y.val)
          have hbij := h_cyc_comp_equiv M0 M1 hM0 hM1 ptComp (fun k => S.compOf (Sum.inr (Sum.inl k)))
            hsurj h_iff01 (fun k x hx => hc_inl k x hx)
          let φ := Equiv.ofBijective _ hbij
          have hφ_both : ∀ k : Fin c01.length,
              S.compOf (Sum.inr (Sum.inl k)) = φ k ∧ S.compOf (Sum.inr (Sum.inr k)) = φ k := by
            intro k
            refine ⟨rfl, ?_⟩
            have hne := ((hCyc_spec M0 M1 hM0 hM1).2.2.1 k.val k.isLt).1
            have hm := h_headD_mem _ 0 hne
            have hB := (((hCyc_spec M0 M1 hM0 hM1).2.2.1 k.val k.isLt).2.2 _ hm).1
            dsimp only [S, polarReindex, e_sw, Equiv.coe_fn_mk]
            rw [hc_out k ⟨_, List.mem_toFinset.mpr hB⟩ hm, ← hc_inl k ⟨_, List.mem_toFinset.mpr hB⟩ hm]
            rfl
          have hpol_S : S.pol = Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true)) := by
            ext (i | (k | k)) <;> dsimp only [S, polarReindex, e_sw] <;> rw [hpol] <;> rfl
          have hchi_S : ∀ r : Fin S_raw.nComps, polarChiPunc S r =
              - ((Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ ptComp x = r)).card : ℤ) :=
            fun r => ((hPS_reidx e_sw S_raw).2 r).trans (hchi r)
          have hkron := h_kronecker_polar c11.length c01.length S ptComp eB φ hpol_S hd
            (fun u => hc_mid (eB u) u.val (heB_mem u)) hφ_both hchi_S
          unfold cobCompQ
          rw [h_sum_range, Finset.sum_eq_single m01]
          · rw [h_sum_range]
            have h0_mem : 0 ∈ Finset.range (1 <<< c11.length) := by
              rw [Finset.mem_range, Nat.shiftLeft_eq, one_mul]
              exact Nat.two_pow_pos _
            rw [Finset.sum_eq_single 0]
            · dsimp only [cobIdQ]
              rw [if_pos rfl, mul_one, hev m01 0 m01 hm01]
              have hev_re : evalPolarSurface S_raw (Sum.elim (maskBits m01) (Sum.elim (maskBits 0) (maskBits m01))) =
                  evalPolarSurface S (Sum.elim (maskBits 0) (Sum.elim (maskBits m01) (maskBits m01))) := by
                rw [← (hPS_reidx e_sw S_raw).1]
                congr 1; ext (i | (k | k)) <;> rfl
              rw [hev_re, hkron m01 m01 hm01 hm01, if_pos rfl, mul_one]
            · intro m11 _ hne0
              simp [cobIdQ, hne0]
            · intro hnot; exact absurd h0_mem hnot
          · intro m' hm'_in hne
            rw [h_sum_range]
            apply Finset.sum_eq_zero
            intro m11 _
            by_cases hm11 : m11 = 0
            · subst hm11
              rw [hev m' 0 m01 hm01]
              have hev_re : evalPolarSurface S_raw (Sum.elim (maskBits m') (Sum.elim (maskBits 0) (maskBits m01))) =
                  evalPolarSurface S (Sum.elim (maskBits 0) (Sum.elim (maskBits m') (maskBits m01))) := by
                rw [← (hPS_reidx e_sw S_raw).1]
                congr 1; ext (i | (k | k)) <;> rfl
              rw [hev_re, hkron m' m01 (Finset.mem_range.mp hm'_in) hm01, if_neg hne, mul_zero]
            · simp [cobIdQ, hm11]
          · intro hnot; exact absurd (Finset.mem_range.mpr hm01) hnot
        · have hf0 : f m01 = 0 := by
            by_contra hnz; exact hm01 (hsupp m01 hnz)
          rw [hf0]
          unfold cobCompQ
          rw [h_sum_range]
          apply Finset.sum_eq_zero
          intro m' _
          rw [h_sum_range]
          apply Finset.sum_eq_zero
          intro m11 _
          have hemp : (khComposeBasis M0 m' M1 m11 M1).filter (fun p => Nat.beq p.1 m01) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp hbeq
            have heq := Nat.eq_of_beq_eq_true hbeq
            have hlt := (hCP B col hBip M0 M1 M1 hM0 hM1 hM1).1 m' m11 p hp
            exact hm01 (heq ▸ hlt)
          rw [hemp]; simp

    · intro M0 M1 M2 m01 m12 p hM0 hM1 hM2 hp
      exact (hCP B col hBip M0 M1 M2 hM0 hM1 hM2).1 m01 m12 p hp

    · intro M0 M1 M2 q0 q1 q2 f g hM0 hM1 hM2 hf hg m02 hcomp_nz
      obtain ⟨h_range, S, ptComp, _, hpol, hd, _, _, _, _, hchi, hev⟩ :=
        hCP B col hBip M0 M1 M2 hM0 hM1 hM2
      let c01 := khCyclesOfMatchings M0 M1
      let c12 := khCyclesOfMatchings M1 M2
      let c02 := khCyclesOfMatchings M0 M2
      have hm02_lt : m02 < (1 <<< c02.length) := by
        by_contra hge
        apply hcomp_nz
        unfold cobCompQ
        rw [h_sum_range]
        apply Finset.sum_eq_zero
        intro m01 _
        rw [h_sum_range]
        apply Finset.sum_eq_zero
        intro m12 _
        have hemp : (khComposeBasis M0 m01 M1 m12 M2).filter (fun p => Nat.beq p.1 m02) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp hbeq
          exact hge ((Nat.eq_of_beq_eq_true hbeq) ▸ h_range m01 m12 p hp)
        rw [hemp]; simp
      refine ⟨hm02_lt, ?_⟩
      have hex_nz : ∃ m01 ∈ Finset.range (1 <<< c01.length), ∃ m12 ∈ Finset.range (1 <<< c12.length),
          f m01 ≠ 0 ∧ g m12 ≠ 0 ∧
          evalPolarSurface S (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02))) ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply hcomp_nz
        unfold cobCompQ
        rw [h_sum_range]
        apply Finset.sum_eq_zero
        intro m01 hm01_in
        rw [h_sum_range]
        apply Finset.sum_eq_zero
        intro m12 hm12_in
        rw [hev m01 m12 m02 hm02_lt]
        by_cases hfm : f m01 = 0
        · simp [hfm]
        · by_cases hgm : g m12 = 0
          · simp [hgm]
          · rw [hall m01 hm01_in m12 hm12_in hfm hgm, mul_zero]
      obtain ⟨m01, hm01_in, m12, hm12_in, hfm, hgm, hev_nz⟩ := hex_nz
      obtain ⟨hm01_lt, hdeg01⟩ := hf m01 hfm
      obtain ⟨hm12_lt, hdeg12⟩ := hg m12 hgm
      let assign : Fin c01.length ⊕ (Fin c12.length ⊕ Fin c02.length) → Bool :=
        Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02))
      have hdegS := hPS_deg _ S assign hd hev_nz
      rw [h_chi_total S ptComp hchi] at hdegS
      have h_pos_sum : (∑ i ∈ Finset.univ.filter (fun i => S.pol i = true),
          (if assign i then (1 : ℤ) else -1)) = 2 * (khPopcount m02 : ℤ) - (c02.length : ℤ) := by
        rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [hpol, assign, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte,
          Finset.sum_const_zero, zero_add]
        exact (hPS_pop c02.length m02 hm02_lt).symm
      have h_neg_sum : (∑ i ∈ Finset.univ.filter (fun i => S.pol i = false),
          (if assign i then (1 : ℤ) else -1)) =
          (2 * (khPopcount m01 : ℤ) - (c01.length : ℤ)) +
          (2 * (khPopcount m12 : ℤ) - (c12.length : ℤ)) := by
        rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [hpol, assign, Sum.elim_inl, Sum.elim_inr, Bool.true_eq_false, ↓reduceIte,
          Finset.sum_const_zero, add_zero]
        exact congrArg₂ (· + ·) (hPS_pop c01.length m01 hm01_lt).symm (hPS_pop c12.length m12 hm12_lt).symm
      rw [h_pos_sum, h_neg_sum] at hdegS
      dsimp only [c01, c12, c02] at hdeg01 hdeg12 hdegS ⊢
      omega

    · intro M0 M1 M2 M3 f g h hM0 hM1 hM2 hM3
      ext m03
      let c01 := khCyclesOfMatchings M0 M1
      let c12 := khCyclesOfMatchings M1 M2
      let c23 := khCyclesOfMatchings M2 M3
      let c02 := khCyclesOfMatchings M0 M2
      let c13 := khCyclesOfMatchings M1 M3
      let c03 := khCyclesOfMatchings M0 M3
      by_cases hm03 : m03 < (1 <<< c03.length)
      · obtain ⟨_, S012, p012, hs012, hp012, hd012, hk012, hc012_1, hc012_2, hc012_3, hchi012, hev012⟩ :=
          hCP B col hBip M0 M1 M2 hM0 hM1 hM2
        obtain ⟨_, S023, p023, hs023, hp023, hd023, hk023, hc023_1, hc023_2, hc023_3, hchi023, hev023⟩ :=
          hCP B col hBip M0 M2 M3 hM0 hM2 hM3
        obtain ⟨_, S123, p123, hs123, hp123, hd123, hk123, hc123_1, hc123_2, hc123_3, hchi123, hev123⟩ :=
          hCP B col hBip M1 M2 M3 hM1 hM2 hM3
        obtain ⟨_, S013, p013, hs013, hp013, hd013, hk013, hc013_1, hc013_2, hc013_3, hchi013, hev013⟩ :=
          hCP B col hBip M0 M1 M3 hM0 hM1 hM3
        let eL1 := e_slot3 (Fin c01.length) (Fin c12.length) (Fin c02.length)
        let eL2 := e_slot1 (Fin c02.length) (Fin c23.length) (Fin c03.length)
        let S1_L := polarReindex eL1 S012
        let S2_L := polarReindex eL2 S023
        obtain ⟨SL_raw, pL, hpL_surj, hpolL_raw, hdL_raw, hkerL, hcL_1, hcL_2, hchiL_raw, hevalL⟩ :=
          h_master_glue M0 M2 hM0 hM2 S1_L p012 S2_L p023 hs012 hs023
            (fun k => by dsimp [S1_L, polarReindex, eL1, e_slot3]; rw [hp012]; rfl)
            (fun k => by dsimp [S2_L, polarReindex, eL2, e_slot1]; rw [hp023]; rfl)
            hd012 hd023
            (fun k x hx => hc012_3 k x hx)
            (fun k x hx => hc023_1 k x hx)
            (fun r => ((hPS_reidx eL1 S012).2 r).trans (hchi012 r))
            (fun r => ((hPS_reidx eL2 S023).2 r).trans (hchi023 r))
        let eR1 := e_slot3 (Fin c12.length) (Fin c23.length) (Fin c13.length)
        let eR2 := e_slot2 (Fin c01.length) (Fin c13.length) (Fin c03.length)
        let S1_R := polarReindex eR1 S123
        let S2_R := polarReindex eR2 S013
        obtain ⟨SR_raw, pR, hpR_surj, hpolR_raw, hdR_raw, hkerR, hcR_1, hcR_2, hchiR_raw, hevalR⟩ :=
          h_master_glue M1 M3 hM1 hM3 S1_R p123 S2_R p013 hs123 hs013
            (fun k => by dsimp [S1_R, polarReindex, eR1, e_slot3]; rw [hp123]; rfl)
            (fun k => by dsimp [S2_R, polarReindex, eR2, e_slot2]; rw [hp013]; rfl)
            hd123 hd013
            (fun k x hx => hc123_3 k x hx)
            (fun k x hx => hc013_2 k x hx)
            (fun r => ((hPS_reidx eR1 S123).2 r).trans (hchi123 r))
            (fun r => ((hPS_reidx eR2 S013).2 r).trans (hchi013 r))
        let e_align4 : (Fin c01.length ⊕ Fin c12.length) ⊕ (Fin c23.length ⊕ Fin c03.length) ≃
            (Fin c12.length ⊕ Fin c23.length) ⊕ (Fin c01.length ⊕ Fin c03.length) :=
          { toFun := fun | Sum.inl (Sum.inl i01) => Sum.inr (Sum.inl i01)
                         | Sum.inl (Sum.inr i12) => Sum.inl (Sum.inl i12)
                         | Sum.inr (Sum.inl i23) => Sum.inl (Sum.inr i23)
                         | Sum.inr (Sum.inr i03) => Sum.inr (Sum.inr i03)
            invFun := fun | Sum.inl (Sum.inl i12) => Sum.inl (Sum.inr i12)
                          | Sum.inl (Sum.inr i23) => Sum.inr (Sum.inl i23)
                          | Sum.inr (Sum.inl i01) => Sum.inl (Sum.inl i01)
                          | Sum.inr (Sum.inr i03) => Sum.inr (Sum.inr i03)
            left_inv := by rintro ((i01 | i12) | (i23 | i03)) <;> rfl
            right_inv := by rintro ((i12 | i23) | (i01 | i03)) <;> rfl }
        let SR := polarReindex e_align4 SR_raw
        have h_iso_eq : evalPolarSurface SL_raw = evalPolarSurface SR := by
          apply h_kernel_iso SL_raw SR pL pR hpL_surj hpR_surj
          · ext ((i01 | i12) | (i23 | i03))
            · dsimp only [SR, polarReindex, e_align4]; rw [hpolL_raw, hpolR_raw]; dsimp [S1_L, S2_R, polarReindex, eL1, eR2, e_slot3, e_slot2]; rw [hp012, hp013]; rfl
            · dsimp only [SR, polarReindex, e_align4]; rw [hpolL_raw, hpolR_raw]; dsimp [S1_L, S1_R, polarReindex, eL1, eR1, e_slot3]; rw [hp012, hp123]; rfl
            · dsimp only [SR, polarReindex, e_align4]; rw [hpolL_raw, hpolR_raw]; dsimp [S2_L, S1_R, polarReindex, eL2, eR1, e_slot1, e_slot3]; rw [hp023, hp123]; rfl
            · dsimp only [SR, polarReindex, e_align4]; rw [hpolL_raw, hpolR_raw]; dsimp [S2_L, S2_R, polarReindex, eL2, eR2, e_slot1, e_slot2]; rw [hp023, hp013]; rfl
          · exact hdL_raw
          · exact hdR_raw
          · intro x y
            dsimp only [SR, S1_L, S2_L, S1_R, S2_R, polarReindex] at hkerL hkerR ⊢
            rw [hkerL, hkerR]
            have h1 : ∀ a b : B.toFinset, (p012 a = p012 b ∨ p023 a = p023 b) ↔
                (Relation.EqvGen (fun u v : B.toFinset => khPartner M0 u.val = v.val ∨ khPartner M1 u.val = v.val ∨ khPartner M2 u.val = v.val) a b ∨
                 Relation.EqvGen (fun u v : B.toFinset => khPartner M0 u.val = v.val ∨ khPartner M2 u.val = v.val ∨ khPartner M3 u.val = v.val) a b) :=
              fun a b => or_congr ((hk012 a b).trans (h_eqv3_toFinset M0 M1 M2 hM0 hM1 hM2 a b))
                                  ((hk023 a b).trans (h_eqv3_toFinset M0 M2 M3 hM0 hM2 hM3 a b))
            have h2 : ∀ a b : B.toFinset, (p123 a = p123 b ∨ p013 a = p013 b) ↔
                (Relation.EqvGen (fun u v : B.toFinset => khPartner M1 u.val = v.val ∨ khPartner M2 u.val = v.val ∨ khPartner M3 u.val = v.val) a b ∨
                 Relation.EqvGen (fun u v : B.toFinset => khPartner M0 u.val = v.val ∨ khPartner M1 u.val = v.val ∨ khPartner M3 u.val = v.val) a b) :=
              fun a b => or_congr ((hk123 a b).trans (h_eqv3_toFinset M1 M2 M3 hM1 hM2 hM3 a b))
                                  ((hk013 a b).trans (h_eqv3_toFinset M0 M1 M3 hM0 hM1 hM3 a b))
            have h_eqv_congr : ∀ {P Q : B.toFinset → B.toFinset → Prop},
                (∀ a b, P a b ↔ Q a b) → (Relation.EqvGen P x y ↔ Relation.EqvGen Q x y) := by
              intro P Q hpq
              constructor
              · intro h; induction h with
                | rel a b hr => exact Relation.EqvGen.rel _ _ ((hpq a b).mp hr)
                | refl _ => exact Relation.EqvGen.refl _
                | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
              · intro h; induction h with
                | rel a b hr => exact Relation.EqvGen.rel _ _ ((hpq a b).mpr hr)
                | refl _ => exact Relation.EqvGen.refl _
                | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
            exact (h_eqv_congr h1).trans ((h_eqvGen_or _ _ x y).trans
              ((h_eqv_congr (fun _ _ => by tauto)).trans
                ((h_eqvGen_or _ _ x y).symm.trans (h_eqv_congr h2).symm)))
          · rintro ((i01 | i12) | (i23 | i03))
            · have hm := h_headD_mem _ 0 ((hCyc_spec M0 M1 hM0 hM1).2.2.1 i01.val i01.isLt).1
              have hB := (((hCyc_spec M0 M1 hM0 hM1).2.2.1 i01.val i01.isLt).2.2 _ hm).1
              exact ⟨⟨_, List.mem_toFinset.mpr hB⟩, hcL_1 _ _ (hc012_1 i01 _ hm), hcR_2 _ _ (hc013_1 i01 _ hm)⟩
            · have hm := h_headD_mem _ 0 ((hCyc_spec M1 M2 hM1 hM2).2.2.1 i12.val i12.isLt).1
              have hB := (((hCyc_spec M1 M2 hM1 hM2).2.2.1 i12.val i12.isLt).2.2 _ hm).1
              exact ⟨⟨_, List.mem_toFinset.mpr hB⟩, hcL_1 _ _ (hc012_2 i12 _ hm), hcR_1 _ _ (hc123_1 i12 _ hm)⟩
            · have hm := h_headD_mem _ 0 ((hCyc_spec M2 M3 hM2 hM3).2.2.1 i23.val i23.isLt).1
              have hB := (((hCyc_spec M2 M3 hM2 hM3).2.2.1 i23.val i23.isLt).2.2 _ hm).1
              exact ⟨⟨_, List.mem_toFinset.mpr hB⟩, hcL_2 _ _ (hc023_2 i23 _ hm), hcR_1 _ _ (hc123_2 i23 _ hm)⟩
            · have hm := h_headD_mem _ 0 ((hCyc_spec M0 M3 hM0 hM3).2.2.1 i03.val i03.isLt).1
              have hB := (((hCyc_spec M0 M3 hM0 hM3).2.2.1 i03.val i03.isLt).2.2 _ hm).1
              exact ⟨⟨_, List.mem_toFinset.mpr hB⟩, hcL_2 _ _ (hc023_3 i03 _ hm), hcR_2 _ _ (hc013_3 i03 _ hm)⟩
          · exact hchiL_raw
          · exact fun r => ((hPS_reidx e_align4 SR_raw).2 r).trans (hchiR_raw r)

        have h_inner : ∀ m01 m12 m23 : ℕ,
            (∑ m02 ∈ Finset.range (1 <<< c02.length),
              evalPolarSurface S012 (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02))) *
                evalPolarSurface S023 (Sum.elim (maskBits m02) (Sum.elim (maskBits m23) (maskBits m03)))) =
            (∑ m13 ∈ Finset.range (1 <<< c13.length),
              evalPolarSurface S013 (Sum.elim (maskBits m01) (Sum.elim (maskBits m13) (maskBits m03))) *
                evalPolarSurface S123 (Sum.elim (maskBits m12) (Sum.elim (maskBits m23) (maskBits m13)))) := by
          intro m01 m12 m23
          rw [← h_sum_range, ← h_sum_range]
          let a1L : Fin c01.length ⊕ Fin c12.length → Bool := Sum.elim (maskBits m01) (maskBits m12)
          let a2L : Fin c23.length ⊕ Fin c03.length → Bool := Sum.elim (maskBits m23) (maskBits m03)
          let a1R : Fin c12.length ⊕ Fin c23.length → Bool := Sum.elim (maskBits m12) (maskBits m23)
          let a2R : Fin c01.length ⊕ Fin c03.length → Bool := Sum.elim (maskBits m01) (maskBits m03)
          have hL_step : ((List.range (1 <<< c02.length)).map (fun m02 =>
              evalPolarSurface S012 (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02))) *
                evalPolarSurface S023 (Sum.elim (maskBits m02) (Sum.elim (maskBits m23) (maskBits m03))))).sum =
              evalPolarSurface SL_raw (Sum.elim a1L a2L) := by
            rw [← hevalL a1L a2L]
            congr 1; apply List.map_congr_left; intro m02 _
            have he1 : evalPolarSurface S1_L (Sum.elim a1L (maskBits m02)) =
                evalPolarSurface S012 (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02))) := by
              rw [← (hPS_reidx eL1 S012).1]; congr 1; ext ((i | j) | k) <;> rfl
            have he2 : evalPolarSurface S2_L (Sum.elim a2L (maskBits m02)) =
                evalPolarSurface S023 (Sum.elim (maskBits m02) (Sum.elim (maskBits m23) (maskBits m03))) := by
              rw [← (hPS_reidx eL2 S023).1]; congr 1; ext ((j | k) | i) <;> rfl
            rw [he1, he2]
          have hR_step : ((List.range (1 <<< c13.length)).map (fun m13 =>
              evalPolarSurface S013 (Sum.elim (maskBits m01) (Sum.elim (maskBits m13) (maskBits m03))) *
                evalPolarSurface S123 (Sum.elim (maskBits m12) (Sum.elim (maskBits m23) (maskBits m13))))).sum =
              evalPolarSurface SR (Sum.elim a1L a2L) := by
            have hre_SR : evalPolarSurface SR (Sum.elim a1L a2L) = evalPolarSurface SR_raw (Sum.elim a1R a2R) := by
              have := (hPS_reidx e_align4 SR_raw).1 (Sum.elim a1R a2R)
              convert this using 2
              ext ((i01 | i12) | (i23 | i03)) <;> rfl
            rw [hre_SR, ← hevalR a1R a2R]
            congr 1; apply List.map_congr_left; intro m13 _
            have he1 : evalPolarSurface S1_R (Sum.elim a1R (maskBits m13)) =
                evalPolarSurface S123 (Sum.elim (maskBits m12) (Sum.elim (maskBits m23) (maskBits m13))) := by
              rw [← (hPS_reidx eR1 S123).1]; congr 1; ext ((i | j) | k) <;> rfl
            have he2 : evalPolarSurface S2_R (Sum.elim a2R (maskBits m13)) =
                evalPolarSurface S013 (Sum.elim (maskBits m01) (Sum.elim (maskBits m13) (maskBits m03))) := by
              rw [← (hPS_reidx eR2 S013).1]; congr 1; ext ((i | k) | j) <;> rfl
            rw [he1, he2, mul_comm]
          rw [hL_step, hR_step, h_iso_eq]

        unfold cobCompQ
        simp_rw [h_sum_range]
        have hLHS : (∑ m02 ∈ Finset.range (1 <<< c02.length),
            ∑ m23 ∈ Finset.range (1 <<< c23.length),
              (∑ m01 ∈ Finset.range (1 <<< c01.length),
                ∑ m12 ∈ Finset.range (1 <<< c12.length),
                  f m01 * g m12 * (((khComposeBasis M0 m01 M1 m12 M2).filter (fun p => Nat.beq p.1 m02)).map (fun p => (p.2 : ℚ))).sum) *
                h m23 * (((khComposeBasis M0 m02 M2 m23 M3).filter (fun p => Nat.beq p.1 m03)).map (fun p => (p.2 : ℚ))).sum) =
            ∑ m01 ∈ Finset.range (1 <<< c01.length),
              ∑ m12 ∈ Finset.range (1 <<< c12.length),
                ∑ m23 ∈ Finset.range (1 <<< c23.length),
                  f m01 * g m12 * h m23 *
                    (∑ m02 ∈ Finset.range (1 <<< c02.length),
                      evalPolarSurface S012 (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02))) *
                        evalPolarSurface S023 (Sum.elim (maskBits m02) (Sum.elim (maskBits m23) (maskBits m03)))) := by
          calc
            _ = ∑ m02 ∈ Finset.range (1 <<< c02.length),
                  ∑ m23 ∈ Finset.range (1 <<< c23.length),
                    ∑ m01 ∈ Finset.range (1 <<< c01.length),
                      ∑ m12 ∈ Finset.range (1 <<< c12.length),
                        f m01 * g m12 * h m23 *
                          (evalPolarSurface S012 (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02))) *
                            evalPolarSurface S023 (Sum.elim (maskBits m02) (Sum.elim (maskBits m23) (maskBits m03)))) := by
                refine Finset.sum_congr rfl (fun m02 hm02 => Finset.sum_congr rfl (fun m23 _ => ?_))
                rw [hev023 m02 m23 m03 hm03, Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun m01 _ => ?_)
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun m12 _ => ?_)
                rw [hev012 m01 m12 m02 (Finset.mem_range.mp hm02)]
                ring
            _ = ∑ m01 ∈ Finset.range (1 <<< c01.length),
                  ∑ m12 ∈ Finset.range (1 <<< c12.length),
                    ∑ m23 ∈ Finset.range (1 <<< c23.length),
                      ∑ m02 ∈ Finset.range (1 <<< c02.length),
                        f m01 * g m12 * h m23 *
                          (evalPolarSurface S012 (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02))) *
                            evalPolarSurface S023 (Sum.elim (maskBits m02) (Sum.elim (maskBits m23) (maskBits m03)))) := by
                rw [Finset.sum_comm]
                conv_lhs => arg 2; ext m23; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun m01 _ => ?_)
                conv_lhs => arg 2; ext m23; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
            _ = _ := by
                refine Finset.sum_congr rfl (fun m01 _ => Finset.sum_congr rfl (fun m12 _ =>
                  Finset.sum_congr rfl (fun m23 _ => (Finset.mul_sum _ _ _).symm)))
        have hRHS : (∑ m01 ∈ Finset.range (1 <<< c01.length),
            ∑ m13 ∈ Finset.range (1 <<< c13.length),
              f m01 *
                (∑ m12 ∈ Finset.range (1 <<< c12.length),
                  ∑ m23 ∈ Finset.range (1 <<< c23.length),
                    g m12 * h m23 * (((khComposeBasis M1 m12 M2 m23 M3).filter (fun p => Nat.beq p.1 m13)).map (fun p => (p.2 : ℚ))).sum) *
                (((khComposeBasis M0 m01 M1 m13 M3).filter (fun p => Nat.beq p.1 m03)).map (fun p => (p.2 : ℚ))).sum) =
            ∑ m01 ∈ Finset.range (1 <<< c01.length),
              ∑ m12 ∈ Finset.range (1 <<< c12.length),
                ∑ m23 ∈ Finset.range (1 <<< c23.length),
                  f m01 * g m12 * h m23 *
                    (∑ m13 ∈ Finset.range (1 <<< c13.length),
                      evalPolarSurface S013 (Sum.elim (maskBits m01) (Sum.elim (maskBits m13) (maskBits m03))) *
                        evalPolarSurface S123 (Sum.elim (maskBits m12) (Sum.elim (maskBits m23) (maskBits m13)))) := by
          refine Finset.sum_congr rfl (fun m01 _ => ?_)
          calc
            _ = ∑ m13 ∈ Finset.range (1 <<< c13.length),
                  ∑ m12 ∈ Finset.range (1 <<< c12.length),
                    ∑ m23 ∈ Finset.range (1 <<< c23.length),
                      f m01 * g m12 * h m23 *
                        (evalPolarSurface S013 (Sum.elim (maskBits m01) (Sum.elim (maskBits m13) (maskBits m03))) *
                          evalPolarSurface S123 (Sum.elim (maskBits m12) (Sum.elim (maskBits m23) (maskBits m13)))) := by
                refine Finset.sum_congr rfl (fun m13 hm13 => ?_)
                rw [hev013 m01 m13 m03 hm03, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun m12 _ => ?_)
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun m23 _ => ?_)
                rw [hev123 m12 m23 m13 (Finset.mem_range.mp hm13)]
                ring
            _ = ∑ m12 ∈ Finset.range (1 <<< c12.length),
                  ∑ m23 ∈ Finset.range (1 <<< c23.length),
                    ∑ m13 ∈ Finset.range (1 <<< c13.length),
                      f m01 * g m12 * h m23 *
                        (evalPolarSurface S013 (Sum.elim (maskBits m01) (Sum.elim (maskBits m13) (maskBits m03))) *
                          evalPolarSurface S123 (Sum.elim (maskBits m12) (Sum.elim (maskBits m23) (maskBits m13)))) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun m12 _ => Finset.sum_comm)
            _ = _ := by
                refine Finset.sum_congr rfl (fun m12 _ => Finset.sum_congr rfl (fun m23 _ => (Finset.mul_sum _ _ _).symm))
        dsimp only [c01, c12, c23, c02, c13] at hLHS hRHS
        rw [hLHS, hRHS]
        refine Finset.sum_congr rfl (fun m01 _ => Finset.sum_congr rfl (fun m12 _ =>
          Finset.sum_congr rfl (fun m23 _ => by rw [h_inner m01 m12 m23])))
      · unfold cobCompQ
        simp_rw [h_sum_range]
        have hL0 : (∑ m02 ∈ Finset.range (1 <<< (khCyclesOfMatchings M0 M2).length),
            ∑ m23 ∈ Finset.range (1 <<< (khCyclesOfMatchings M2 M3).length),
              (∑ m01 ∈ Finset.range (1 <<< (khCyclesOfMatchings M0 M1).length),
                ∑ m12 ∈ Finset.range (1 <<< (khCyclesOfMatchings M1 M2).length),
                  f m01 * g m12 * (((khComposeBasis M0 m01 M1 m12 M2).filter (fun p => Nat.beq p.1 m02)).map (fun p => (p.2 : ℚ))).sum) *
                h m23 * (((khComposeBasis M0 m02 M2 m23 M3).filter (fun p => Nat.beq p.1 m03)).map (fun p => (p.2 : ℚ))).sum) = 0 := by
          apply Finset.sum_eq_zero; intro m02 _; apply Finset.sum_eq_zero; intro m23 _
          have hemp : (khComposeBasis M0 m02 M2 m23 M3).filter (fun p => Nat.beq p.1 m03) = [] := by
            rw [List.filter_eq_nil_iff]; intro p hp hbeq
            exact hm03 ((Nat.eq_of_beq_eq_true hbeq) ▸ (hCP B col hBip M0 M2 M3 hM0 hM2 hM3).1 m02 m23 p hp)
          rw [hemp]; simp
        have hR0 : (∑ m01 ∈ Finset.range (1 <<< (khCyclesOfMatchings M0 M1).length),
            ∑ m13 ∈ Finset.range (1 <<< (khCyclesOfMatchings M1 M3).length),
              f m01 *
                (∑ m12 ∈ Finset.range (1 <<< (khCyclesOfMatchings M1 M2).length),
                  ∑ m23 ∈ Finset.range (1 <<< (khCyclesOfMatchings M2 M3).length),
                    g m12 * h m23 * (((khComposeBasis M1 m12 M2 m23 M3).filter (fun p => Nat.beq p.1 m13)).map (fun p => (p.2 : ℚ))).sum) *
                (((khComposeBasis M0 m01 M1 m13 M3).filter (fun p => Nat.beq p.1 m03)).map (fun p => (p.2 : ℚ))).sum) = 0 := by
          apply Finset.sum_eq_zero; intro m01 _; apply Finset.sum_eq_zero; intro m13 _
          have hemp : (khComposeBasis M0 m01 M1 m13 M3).filter (fun p => Nat.beq p.1 m03) = [] := by
            rw [List.filter_eq_nil_iff]; intro p hp hbeq
            exact hm03 ((Nat.eq_of_beq_eq_true hbeq) ▸ (hCP B col hBip M0 M1 M3 hM0 hM1 hM3).1 m01 m13 p hp)
          rw [hemp]; simp
        rw [hL0, hR0]

    · intro mA0 mA1 mFixed mA tr hmA0 hmA1 hmFix hmA_lt htr
      obtain ⟨h_range, S_cp, ptComp, _, hpol, hd, _, _, _, _, hchi, hev⟩ :=
        hCPP B col hBip mA0 mA1 mFixed hmA0 hmA1 hmFix
      obtain ⟨htr1_lt, htr2_lt, htr_pos⟩ := h_range mA tr htr
      refine ⟨htr1_lt, htr2_lt, ?_⟩
      have h_pos_list : ∀ (xs : List ℚ) (y : ℚ), (∀ x ∈ xs, 0 ≤ x) → y ∈ xs → y ≤ xs.sum := by
        intro xs y hnn hy
        induction xs with
        | nil => cases hy
        | cons a as ih =>
            simp only [List.sum_cons]
            rcases List.mem_cons.mp hy with rfl | hmem
            · have h_as_nn : 0 ≤ as.sum := List.sum_nonneg (fun z hz => hnn z (List.mem_cons_of_mem y hz))
              linarith
            · have ha_nn : 0 ≤ a := hnn a List.mem_cons_self
              have h_ih := ih (fun z hz => hnn z (List.mem_cons_of_mem a hz)) hmem
              linarith
      let assign : Fin (khCyclesOfMatchings mA0 mA1).length ⊕
          (Fin (khCyclesOfMatchings mA0 mFixed).length ⊕ Fin (khCyclesOfMatchings mA1 mFixed).length) → Bool :=
        Sum.elim (maskBits mA) (Sum.elim (maskBits tr.1) (maskBits tr.2.1))
      have hev_nz : evalPolarSurface S_cp assign ≠ 0 := by
        rw [← hev mA tr.1 tr.2.1 htr1_lt htr2_lt]
        have htr_in_filt : tr ∈ (khClosedPairBlock B mA0 mA mA1 mFixed).filter
            (fun t => Nat.beq t.1 tr.1 && Nat.beq t.2.1 tr.2.1) := by
          rw [List.mem_filter]
          exact ⟨htr, by simp⟩
        have h_le := h_pos_list
          (((khClosedPairBlock B mA0 mA mA1 mFixed).filter
            (fun t => Nat.beq t.1 tr.1 && Nat.beq t.2.1 tr.2.1)).map (fun t => (t.2.2 : ℚ)))
          (tr.2.2 : ℚ)
          (fun x hx => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact Nat.cast_nonneg t.2.2)
          (List.mem_map_of_mem htr_in_filt)
        have h_pos_q : (0 : ℚ) < (tr.2.2 : ℚ) := Nat.cast_pos.mpr htr_pos
        linarith
      have hdegS := hPS_deg _ S_cp assign hd hev_nz
      rw [h_chi_total S_cp ptComp hchi] at hdegS
      let cA := khCyclesOfMatchings mA0 mA1
      let cBot := khCyclesOfMatchings mA0 mFixed
      let cTop := khCyclesOfMatchings mA1 mFixed
      have h_pos_sum : (∑ i ∈ Finset.univ.filter (fun i => S_cp.pol i = true),
          (if assign i then (1 : ℤ) else -1)) = 2 * (khPopcount tr.1 : ℤ) - (cBot.length : ℤ) := by
        rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [hpol, assign, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte,
          Finset.sum_const_zero, zero_add, add_zero]
        exact (hPS_pop cBot.length tr.1 htr1_lt).symm
      have h_neg_sum : (∑ i ∈ Finset.univ.filter (fun i => S_cp.pol i = false),
          (if assign i then (1 : ℤ) else -1)) =
          (2 * (khPopcount mA : ℤ) - (cA.length : ℤ)) +
          (2 * (khPopcount tr.2.1 : ℤ) - (cTop.length : ℤ)) := by
        rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [hpol, assign, Sum.elim_inl, Sum.elim_inr, Bool.true_eq_false, ↓reduceIte,
          Finset.sum_const_zero, zero_add]
        exact congrArg₂ (· + ·) (hPS_pop cA.length mA hmA_lt).symm (hPS_pop cTop.length tr.2.1 htr2_lt).symm
      rw [h_pos_sum, h_neg_sum] at hdegS
      dsimp only [cA, cBot, cTop] at hdegS
      omega

    · intro M MFix b0 b1 hM hMFix hb0 hb1
      let cMM := khCyclesOfMatchings M M
      let cMF := khCyclesOfMatchings M MFix
      obtain ⟨_, S_raw, ptComp, hsurj, hpol, hd, hiff, hc_inl, hc_bot, hc_top, hchi, hev⟩ :=
        hCPP B col hBip M M MFix hM hM hMFix
      obtain ⟨eB, heB_mem⟩ := h_cMM_equiv M hM
      let e_sw23 : Fin cMM.length ⊕ (Fin cMF.length ⊕ Fin cMF.length) ≃
          Fin cMM.length ⊕ (Fin cMF.length ⊕ Fin cMF.length) :=
        { toFun := fun | Sum.inl i => Sum.inl i
                       | Sum.inr (Sum.inl j) => Sum.inr (Sum.inr j)
                       | Sum.inr (Sum.inr k) => Sum.inr (Sum.inl k)
          invFun := fun | Sum.inl i => Sum.inl i
                        | Sum.inr (Sum.inl k) => Sum.inr (Sum.inr k)
                        | Sum.inr (Sum.inr j) => Sum.inr (Sum.inl j)
          left_inv := by rintro (i | (j | k)) <;> rfl
          right_inv := by rintro (i | (k | j)) <;> rfl }
      let S := polarReindex e_sw23 S_raw
      have h_iff_MF : ∀ x y : B.toFinset, ptComp x = ptComp y ↔
          Relation.EqvGen (fun u v => khPartner M u = v ∨ khPartner MFix u = v) x.val y.val :=
        fun x y => (hiff x y).trans (h_eqv_map (fun _ _ => by tauto) x.val y.val)
      have hbij := h_cyc_comp_equiv M MFix hM hMFix ptComp (fun k => S.compOf (Sum.inr (Sum.inl k)))
        hsurj h_iff_MF (fun k x hx => hc_top k x hx)
      let φ := Equiv.ofBijective _ hbij
      have hφ_both : ∀ k : Fin cMF.length,
          S.compOf (Sum.inr (Sum.inl k)) = φ k ∧ S.compOf (Sum.inr (Sum.inr k)) = φ k := by
        intro k
        refine ⟨rfl, ?_⟩
        have hne := ((hCyc_spec M MFix hM hMFix).2.2.1 k.val k.isLt).1
        have hm := h_headD_mem _ 0 hne
        have hB := (((hCyc_spec M MFix hM hMFix).2.2.1 k.val k.isLt).2.2 _ hm).1
        dsimp only [S, polarReindex, e_sw23, Equiv.coe_fn_mk]
        rw [hc_bot k ⟨_, List.mem_toFinset.mpr hB⟩ hm, ← hc_top k ⟨_, List.mem_toFinset.mpr hB⟩ hm]
        rfl
      have hpol_S : S.pol = Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true)) := by
        ext (i | (j | k)) <;> dsimp only [S, polarReindex, e_sw23] <;> rw [hpol] <;> rfl
      have hchi_S : ∀ r : Fin S_raw.nComps, polarChiPunc S r =
          - ((Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ ptComp x = r)).card : ℤ) :=
        fun r => ((hPS_reidx e_sw23 S_raw).2 r).trans (hchi r)
      have hkron := h_kronecker_polar cMM.length cMF.length S ptComp eB φ hpol_S hd
        (fun u => hc_inl (eB u) u.val (heB_mem u)) hφ_both hchi_S
      unfold closedPairMap
      rw [h_sum_range]
      have h0_mem : 0 ∈ Finset.range (1 <<< cMM.length) := by
        rw [Finset.mem_range, Nat.shiftLeft_eq, one_mul]
        exact Nat.two_pow_pos _
      rw [Finset.sum_eq_single 0]
      · dsimp only [cobIdQ]
        rw [if_pos rfl, one_mul, hev 0 b0 b1 hb0 hb1]
        have hev_re : evalPolarSurface S_raw (Sum.elim (maskBits 0) (Sum.elim (maskBits b0) (maskBits b1))) =
            evalPolarSurface S (Sum.elim (maskBits 0) (Sum.elim (maskBits b1) (maskBits b0))) := by
          rw [← (hPS_reidx e_sw23 S_raw).1]
          congr 1; ext (i | (j | k)) <;> rfl
        rw [hev_re, hkron b1 b0 hb1 hb0]
        by_cases hbeq : b0 = b1
        · subst hbeq; simp
        · rw [if_neg hbeq, if_neg (Ne.symm hbeq)]
      · intro mA _ hne0
        simp [cobIdQ, hne0]
      · intro hnot; exact absurd h0_mem hnot

    · intro M0 M1 M2 MFix f g b0 b2 hM0 hM1 hM2 hMFix
      let c01 := khCyclesOfMatchings M0 M1
      let c12 := khCyclesOfMatchings M1 M2
      let c02 := khCyclesOfMatchings M0 M2
      let c0F := khCyclesOfMatchings M0 MFix
      let c1F := khCyclesOfMatchings M1 MFix
      let c2F := khCyclesOfMatchings M2 MFix
      by_cases hb : b0 < (1 <<< c0F.length) ∧ b2 < (1 <<< c2F.length)
      · obtain ⟨hb0, hb2⟩ := hb
        obtain ⟨_, S_comp, p_comp, hs_comp, hp_comp, hd_comp, hk_comp, hc_c1, hc_c2, hc_c3, hchi_comp, hev_comp⟩ :=
          hCP B col hBip M0 M1 M2 hM0 hM1 hM2
        obtain ⟨_, S_cp02, p_cp02, hs_cp02, hp_cp02, hd_cp02, hk_cp02, hc_02_1, hc_02_2, hc_02_3, hchi_cp02, hev_cp02⟩ :=
          hCPP B col hBip M0 M2 MFix hM0 hM2 hMFix
        obtain ⟨_, S_cp12, p_cp12, hs_cp12, hp_cp12, hd_cp12, hk_cp12, hc_12_1, hc_12_2, hc_12_3, hchi_cp12, hev_cp12⟩ :=
          hCPP B col hBip M1 M2 MFix hM1 hM2 hMFix
        obtain ⟨_, S_cp01, p_cp01, hs_cp01, hp_cp01, hd_cp01, hk_cp01, hc_01_1, hc_01_2, hc_01_3, hchi_cp01, hev_cp01⟩ :=
          hCPP B col hBip M0 M1 MFix hM0 hM1 hMFix
        let eL1 := e_slot3 (Fin c01.length) (Fin c12.length) (Fin c02.length)
        let eL2 := e_slot1 (Fin c02.length) (Fin c0F.length) (Fin c2F.length)
        let S1_L := polarReindex eL1 S_comp
        let S2_L := polarReindex eL2 S_cp02
        obtain ⟨SL_raw, pL, hpL_surj, hpolL_raw, hdL_raw, hkerL, hcL_1, hcL_2, hchiL_raw, hevalL⟩ :=
          h_master_glue M0 M2 hM0 hM2 S1_L p_comp S2_L p_cp02 hs_comp hs_cp02
            (fun k => by dsimp [S1_L, polarReindex, eL1, e_slot3]; rw [hp_comp]; rfl)
            (fun k => by dsimp [S2_L, polarReindex, eL2, e_slot1]; rw [hp_cp02]; rfl)
            hd_comp hd_cp02
            (fun k x hx => hc_c3 k x hx)
            (fun k x hx => hc_02_1 k x hx)
            (fun r => ((hPS_reidx eL1 S_comp).2 r).trans (hchi_comp r))
            (fun r => ((hPS_reidx eL2 S_cp02).2 r).trans (hchi_cp02 r))
        let eR1 := e_slot2 (Fin c12.length) (Fin c1F.length) (Fin c2F.length)
        let eR2 := e_slot3 (Fin c01.length) (Fin c0F.length) (Fin c1F.length)
        let S1_R := polarReindex eR1 S_cp12
        let S2_R := polarReindex eR2 S_cp01
        obtain ⟨SR_raw, pR, hpR_surj, hpolR_raw, hdR_raw, hkerR, hcR_1, hcR_2, hchiR_raw, hevalR⟩ :=
          h_master_glue M1 MFix hM1 hMFix S1_R p_cp12 S2_R p_cp01 hs_cp12 hs_cp01
            (fun k => by dsimp [S1_R, polarReindex, eR1, e_slot2]; rw [hp_cp12]; rfl)
            (fun k => by dsimp [S2_R, polarReindex, eR2, e_slot3]; rw [hp_cp01]; rfl)
            hd_cp12 hd_cp01
            (fun k x hx => hc_12_2 k x hx)
            (fun k x hx => hc_01_3 k x hx)
            (fun r => ((hPS_reidx eR1 S_cp12).2 r).trans (hchi_cp12 r))
            (fun r => ((hPS_reidx eR2 S_cp01).2 r).trans (hchi_cp01 r))
        let e_align7 : (Fin c01.length ⊕ Fin c12.length) ⊕ (Fin c0F.length ⊕ Fin c2F.length) ≃
            (Fin c12.length ⊕ Fin c2F.length) ⊕ (Fin c01.length ⊕ Fin c0F.length) :=
          { toFun := fun | Sum.inl (Sum.inl i01) => Sum.inr (Sum.inl i01)
                         | Sum.inl (Sum.inr i12) => Sum.inl (Sum.inl i12)
                         | Sum.inr (Sum.inl i0F) => Sum.inr (Sum.inr i0F)
                         | Sum.inr (Sum.inr i2F) => Sum.inl (Sum.inr i2F)
            invFun := fun | Sum.inl (Sum.inl i12) => Sum.inl (Sum.inr i12)
                          | Sum.inl (Sum.inr i2F) => Sum.inr (Sum.inr i2F)
                          | Sum.inr (Sum.inl i01) => Sum.inl (Sum.inl i01)
                          | Sum.inr (Sum.inr i0F) => Sum.inr (Sum.inl i0F)
            left_inv := by rintro ((i01 | i12) | (i0F | i2F)) <;> rfl
            right_inv := by rintro ((i12 | i2F) | (i01 | i0F)) <;> rfl }
        let SR := polarReindex e_align7 SR_raw
        have h_iso_eq : evalPolarSurface SL_raw = evalPolarSurface SR := by
          apply h_kernel_iso SL_raw SR pL pR hpL_surj hpR_surj
          · ext ((i01 | i12) | (i0F | i2F))
            · dsimp only [SR, polarReindex, e_align7]; rw [hpolL_raw, hpolR_raw]; dsimp [S1_L, S2_R, polarReindex, eL1, eR2, e_slot3]; rw [hp_comp, hp_cp01]; rfl
            · dsimp only [SR, polarReindex, e_align7]; rw [hpolL_raw, hpolR_raw]; dsimp [S1_L, S1_R, polarReindex, eL1, eR1, e_slot3, e_slot2]; rw [hp_comp, hp_cp12]; rfl
            · dsimp only [SR, polarReindex, e_align7]; rw [hpolL_raw, hpolR_raw]; dsimp [S2_L, S2_R, polarReindex, eL2, eR2, e_slot1, e_slot3]; rw [hp_cp02, hp_cp01]; rfl
            · dsimp only [SR, polarReindex, e_align7]; rw [hpolL_raw, hpolR_raw]; dsimp [S2_L, S1_R, polarReindex, eL2, eR1, e_slot1, e_slot2]; rw [hp_cp02, hp_cp12]; rfl
          · exact hdL_raw
          · exact hdR_raw
          · intro x y
            dsimp only [SR, S1_L, S2_L, S1_R, S2_R, polarReindex] at hkerL hkerR ⊢
            rw [hkerL, hkerR]
            have h1 : ∀ a b : B.toFinset, (p_comp a = p_comp b ∨ p_cp02 a = p_cp02 b) ↔
                (Relation.EqvGen (fun u v : B.toFinset => khPartner M0 u.val = v.val ∨ khPartner M1 u.val = v.val ∨ khPartner M2 u.val = v.val) a b ∨
                 Relation.EqvGen (fun u v : B.toFinset => khPartner M0 u.val = v.val ∨ khPartner M2 u.val = v.val ∨ khPartner MFix u.val = v.val) a b) :=
              fun a b => or_congr ((hk_comp a b).trans (h_eqv3_toFinset M0 M1 M2 hM0 hM1 hM2 a b))
                                  ((hk_cp02 a b).trans (h_eqv3_toFinset M0 M2 MFix hM0 hM2 hMFix a b))
            have h2 : ∀ a b : B.toFinset, (p_cp12 a = p_cp12 b ∨ p_cp01 a = p_cp01 b) ↔
                (Relation.EqvGen (fun u v : B.toFinset => khPartner M1 u.val = v.val ∨ khPartner M2 u.val = v.val ∨ khPartner MFix u.val = v.val) a b ∨
                 Relation.EqvGen (fun u v : B.toFinset => khPartner M0 u.val = v.val ∨ khPartner M1 u.val = v.val ∨ khPartner MFix u.val = v.val) a b) :=
              fun a b => or_congr ((hk_cp12 a b).trans (h_eqv3_toFinset M1 M2 MFix hM1 hM2 hMFix a b))
                                  ((hk_cp01 a b).trans (h_eqv3_toFinset M0 M1 MFix hM0 hM1 hMFix a b))
            have h_eqv_congr : ∀ {P Q : B.toFinset → B.toFinset → Prop},
                (∀ a b, P a b ↔ Q a b) → (Relation.EqvGen P x y ↔ Relation.EqvGen Q x y) := by
              intro P Q hpq
              constructor
              · intro h; induction h with
                | rel a b hr => exact Relation.EqvGen.rel _ _ ((hpq a b).mp hr)
                | refl _ => exact Relation.EqvGen.refl _
                | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
              · intro h; induction h with
                | rel a b hr => exact Relation.EqvGen.rel _ _ ((hpq a b).mpr hr)
                | refl _ => exact Relation.EqvGen.refl _
                | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
            exact (h_eqv_congr h1).trans ((h_eqvGen_or _ _ x y).trans
              ((h_eqv_congr (fun _ _ => by tauto)).trans
                ((h_eqvGen_or _ _ x y).symm.trans (h_eqv_congr h2).symm)))
          · rintro ((i01 | i12) | (i0F | i2F))
            · have hm := h_headD_mem _ 0 ((hCyc_spec M0 M1 hM0 hM1).2.2.1 i01.val i01.isLt).1
              have hB := (((hCyc_spec M0 M1 hM0 hM1).2.2.1 i01.val i01.isLt).2.2 _ hm).1
              exact ⟨⟨_, List.mem_toFinset.mpr hB⟩, hcL_1 _ _ (hc_c1 i01 _ hm), hcR_2 _ _ (hc_01_1 i01 _ hm)⟩
            · have hm := h_headD_mem _ 0 ((hCyc_spec M1 M2 hM1 hM2).2.2.1 i12.val i12.isLt).1
              have hB := (((hCyc_spec M1 M2 hM1 hM2).2.2.1 i12.val i12.isLt).2.2 _ hm).1
              exact ⟨⟨_, List.mem_toFinset.mpr hB⟩, hcL_1 _ _ (hc_c2 i12 _ hm), hcR_1 _ _ (hc_12_1 i12 _ hm)⟩
            · have hm := h_headD_mem _ 0 ((hCyc_spec M0 MFix hM0 hMFix).2.2.1 i0F.val i0F.isLt).1
              have hB := (((hCyc_spec M0 MFix hM0 hMFix).2.2.1 i0F.val i0F.isLt).2.2 _ hm).1
              exact ⟨⟨_, List.mem_toFinset.mpr hB⟩, hcL_2 _ _ (hc_02_2 i0F _ hm), hcR_2 _ _ (hc_01_2 i0F _ hm)⟩
            · have hm := h_headD_mem _ 0 ((hCyc_spec M2 MFix hM2 hMFix).2.2.1 i2F.val i2F.isLt).1
              have hB := (((hCyc_spec M2 MFix hM2 hMFix).2.2.1 i2F.val i2F.isLt).2.2 _ hm).1
              exact ⟨⟨_, List.mem_toFinset.mpr hB⟩, hcL_2 _ _ (hc_02_3 i2F _ hm), hcR_1 _ _ (hc_12_3 i2F _ hm)⟩
          · exact hchiL_raw
          · exact fun r => ((hPS_reidx e_align7 SR_raw).2 r).trans (hchiR_raw r)

        have h_inner : ∀ m01 m12 : ℕ,
            (∑ m02 ∈ Finset.range (1 <<< c02.length),
              evalPolarSurface S_comp (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02))) *
                evalPolarSurface S_cp02 (Sum.elim (maskBits m02) (Sum.elim (maskBits b0) (maskBits b2)))) =
            (∑ b1 ∈ Finset.range (1 <<< c1F.length),
              evalPolarSurface S_cp01 (Sum.elim (maskBits m01) (Sum.elim (maskBits b0) (maskBits b1))) *
                evalPolarSurface S_cp12 (Sum.elim (maskBits m12) (Sum.elim (maskBits b1) (maskBits b2)))) := by
          intro m01 m12
          rw [← h_sum_range, ← h_sum_range]
          let a1L : Fin c01.length ⊕ Fin c12.length → Bool := Sum.elim (maskBits m01) (maskBits m12)
          let a2L : Fin c0F.length ⊕ Fin c2F.length → Bool := Sum.elim (maskBits b0) (maskBits b2)
          let a1R : Fin c12.length ⊕ Fin c2F.length → Bool := Sum.elim (maskBits m12) (maskBits b2)
          let a2R : Fin c01.length ⊕ Fin c0F.length → Bool := Sum.elim (maskBits m01) (maskBits b0)
          have hL_step : ((List.range (1 <<< c02.length)).map (fun m02 =>
              evalPolarSurface S_comp (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02))) *
                evalPolarSurface S_cp02 (Sum.elim (maskBits m02) (Sum.elim (maskBits b0) (maskBits b2))))).sum =
              evalPolarSurface SL_raw (Sum.elim a1L a2L) := by
            rw [← hevalL a1L a2L]
            congr 1; apply List.map_congr_left; intro m02 _
            have he1 : evalPolarSurface S1_L (Sum.elim a1L (maskBits m02)) =
                evalPolarSurface S_comp (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02))) := by
              rw [← (hPS_reidx eL1 S_comp).1]; congr 1; ext ((i | j) | k) <;> rfl
            have he2 : evalPolarSurface S2_L (Sum.elim a2L (maskBits m02)) =
                evalPolarSurface S_cp02 (Sum.elim (maskBits m02) (Sum.elim (maskBits b0) (maskBits b2))) := by
              rw [← (hPS_reidx eL2 S_cp02).1]; congr 1; ext ((j | k) | i) <;> rfl
            rw [he1, he2]
          have hR_step : ((List.range (1 <<< c1F.length)).map (fun b1 =>
              evalPolarSurface S_cp01 (Sum.elim (maskBits m01) (Sum.elim (maskBits b0) (maskBits b1))) *
                evalPolarSurface S_cp12 (Sum.elim (maskBits m12) (Sum.elim (maskBits b1) (maskBits b2))))).sum =
              evalPolarSurface SR (Sum.elim a1L a2L) := by
            have hre_SR : evalPolarSurface SR (Sum.elim a1L a2L) = evalPolarSurface SR_raw (Sum.elim a1R a2R) := by
              have := (hPS_reidx e_align7 SR_raw).1 (Sum.elim a1R a2R)
              convert this using 2
              ext ((i01 | i12) | (i0F | i2F)) <;> rfl
            rw [hre_SR, ← hevalR a1R a2R]
            congr 1; apply List.map_congr_left; intro b1 _
            have he1 : evalPolarSurface S1_R (Sum.elim a1R (maskBits b1)) =
                evalPolarSurface S_cp12 (Sum.elim (maskBits m12) (Sum.elim (maskBits b1) (maskBits b2))) := by
              rw [← (hPS_reidx eR1 S_cp12).1]; congr 1; ext ((i | k) | j) <;> rfl
            have he2 : evalPolarSurface S2_R (Sum.elim a2R (maskBits b1)) =
                evalPolarSurface S_cp01 (Sum.elim (maskBits m01) (Sum.elim (maskBits b0) (maskBits b1))) := by
              rw [← (hPS_reidx eR2 S_cp01).1]; congr 1; ext ((i | j) | k) <;> rfl
            rw [he1, he2, mul_comm]
          rw [hL_step, hR_step, h_iso_eq]

        unfold closedPairMap cobCompQ
        simp_rw [h_sum_range]
        have hLHS : (∑ m02 ∈ Finset.range (1 <<< c02.length),
            (∑ m01 ∈ Finset.range (1 <<< c01.length),
              ∑ m12 ∈ Finset.range (1 <<< c12.length),
                f m01 * g m12 * (((khComposeBasis M0 m01 M1 m12 M2).filter (fun p => Nat.beq p.1 m02)).map (fun p => (p.2 : ℚ))).sum) *
              (((khClosedPairBlock B M0 m02 M2 MFix).filter (fun tr => Nat.beq tr.1 b0 && Nat.beq tr.2.1 b2)).map (fun tr => (tr.2.2 : ℚ))).sum) =
            ∑ m01 ∈ Finset.range (1 <<< c01.length),
              ∑ m12 ∈ Finset.range (1 <<< c12.length),
                f m01 * g m12 *
                  (∑ m02 ∈ Finset.range (1 <<< c02.length),
                    evalPolarSurface S_comp (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02))) *
                      evalPolarSurface S_cp02 (Sum.elim (maskBits m02) (Sum.elim (maskBits b0) (maskBits b2)))) := by
          calc
            _ = ∑ m02 ∈ Finset.range (1 <<< c02.length),
                  ∑ m01 ∈ Finset.range (1 <<< c01.length),
                    ∑ m12 ∈ Finset.range (1 <<< c12.length),
                      f m01 * g m12 *
                        (evalPolarSurface S_comp (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02))) *
                          evalPolarSurface S_cp02 (Sum.elim (maskBits m02) (Sum.elim (maskBits b0) (maskBits b2)))) := by
                refine Finset.sum_congr rfl (fun m02 hm02 => ?_)
                rw [hev_cp02 m02 b0 b2 hb0 hb2, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun m01 _ => ?_)
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun m12 _ => ?_)
                rw [hev_comp m01 m12 m02 (Finset.mem_range.mp hm02), mul_assoc]
            _ = ∑ m01 ∈ Finset.range (1 <<< c01.length),
                  ∑ m12 ∈ Finset.range (1 <<< c12.length),
                    ∑ m02 ∈ Finset.range (1 <<< c02.length),
                      f m01 * g m12 *
                        (evalPolarSurface S_comp (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02))) *
                          evalPolarSurface S_cp02 (Sum.elim (maskBits m02) (Sum.elim (maskBits b0) (maskBits b2)))) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun m01 _ => Finset.sum_comm)
            _ = _ := by
                refine Finset.sum_congr rfl (fun m01 _ => Finset.sum_congr rfl (fun m12 _ => (Finset.mul_sum _ _ _).symm))
        have hRHS : (∑ b1 ∈ Finset.range (1 <<< c1F.length),
            (∑ m01 ∈ Finset.range (1 <<< c01.length),
              f m01 * (((khClosedPairBlock B M0 m01 M1 MFix).filter (fun tr => Nat.beq tr.1 b0 && Nat.beq tr.2.1 b1)).map (fun tr => (tr.2.2 : ℚ))).sum) *
            (∑ m12 ∈ Finset.range (1 <<< c12.length),
              g m12 * (((khClosedPairBlock B M1 m12 M2 MFix).filter (fun tr => Nat.beq tr.1 b1 && Nat.beq tr.2.1 b2)).map (fun tr => (tr.2.2 : ℚ))).sum)) =
            ∑ m01 ∈ Finset.range (1 <<< c01.length),
              ∑ m12 ∈ Finset.range (1 <<< c12.length),
                f m01 * g m12 *
                  (∑ b1 ∈ Finset.range (1 <<< c1F.length),
                    evalPolarSurface S_cp01 (Sum.elim (maskBits m01) (Sum.elim (maskBits b0) (maskBits b1))) *
                      evalPolarSurface S_cp12 (Sum.elim (maskBits m12) (Sum.elim (maskBits b1) (maskBits b2)))) := by
          calc
            _ = ∑ b1 ∈ Finset.range (1 <<< c1F.length),
                  ∑ m01 ∈ Finset.range (1 <<< c01.length),
                    ∑ m12 ∈ Finset.range (1 <<< c12.length),
                      f m01 * g m12 *
                        (evalPolarSurface S_cp01 (Sum.elim (maskBits m01) (Sum.elim (maskBits b0) (maskBits b1))) *
                          evalPolarSurface S_cp12 (Sum.elim (maskBits m12) (Sum.elim (maskBits b1) (maskBits b2)))) := by
                refine Finset.sum_congr rfl (fun b1 hb1_in => ?_)
                have hb1 := Finset.mem_range.mp hb1_in
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun m01 _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun m12 _ => ?_)
                rw [hev_cp01 m01 b0 b1 hb0 hb1, hev_cp12 m12 b1 b2 hb1 hb2]
                ring
            _ = ∑ m01 ∈ Finset.range (1 <<< c01.length),
                  ∑ m12 ∈ Finset.range (1 <<< c12.length),
                    ∑ b1 ∈ Finset.range (1 <<< c1F.length),
                      f m01 * g m12 *
                        (evalPolarSurface S_cp01 (Sum.elim (maskBits m01) (Sum.elim (maskBits b0) (maskBits b1))) *
                          evalPolarSurface S_cp12 (Sum.elim (maskBits m12) (Sum.elim (maskBits b1) (maskBits b2)))) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun m01 _ => Finset.sum_comm)
            _ = _ := by
                refine Finset.sum_congr rfl (fun m01 _ => Finset.sum_congr rfl (fun m12 _ => (Finset.mul_sum _ _ _).symm))
        dsimp only [c01, c12, c02, c1F] at hLHS hRHS
        rw [hLHS, hRHS]
        refine Finset.sum_congr rfl (fun m01 _ => Finset.sum_congr rfl (fun m12 _ => by rw [h_inner m01 m12]))
      · unfold closedPairMap
        simp_rw [h_sum_range]
        have hL0 : (∑ m02 ∈ Finset.range (1 <<< (khCyclesOfMatchings M0 M2).length),
            cobCompQ M0 M1 M2 f g m02 *
              (((khClosedPairBlock B M0 m02 M2 MFix).filter (fun tr => Nat.beq tr.1 b0 && Nat.beq tr.2.1 b2)).map (fun tr => (tr.2.2 : ℚ))).sum) = 0 := by
          apply Finset.sum_eq_zero; intro m02 _
          have hemp : (khClosedPairBlock B M0 m02 M2 MFix).filter (fun tr => Nat.beq tr.1 b0 && Nat.beq tr.2.1 b2) = [] := by
            rw [List.filter_eq_nil_iff]; intro tr htr hbeq
            obtain ⟨hb0_eq, hb2_eq⟩ := Bool.and_eq_true_iff.mp hbeq
            obtain ⟨ht1, ht2, _⟩ := (hCPP B col hBip M0 M2 MFix hM0 hM2 hMFix).1 m02 tr htr
            exact hb ⟨(Nat.eq_of_beq_eq_true hb0_eq) ▸ ht1, (Nat.eq_of_beq_eq_true hb2_eq) ▸ ht2⟩
          rw [hemp]; simp
        have hR0 : (∑ b1 ∈ Finset.range (1 <<< (khCyclesOfMatchings M1 MFix).length),
            (∑ m01 ∈ Finset.range (1 <<< (khCyclesOfMatchings M0 M1).length),
              f m01 * (((khClosedPairBlock B M0 m01 M1 MFix).filter (fun tr => Nat.beq tr.1 b0 && Nat.beq tr.2.1 b1)).map (fun tr => (tr.2.2 : ℚ))).sum) *
            (∑ m12 ∈ Finset.range (1 <<< (khCyclesOfMatchings M1 M2).length),
              g m12 * (((khClosedPairBlock B M1 m12 M2 MFix).filter (fun tr => Nat.beq tr.1 b1 && Nat.beq tr.2.1 b2)).map (fun tr => (tr.2.2 : ℚ))).sum)) = 0 := by
          apply Finset.sum_eq_zero; intro b1 _
          by_cases hb0 : b0 < (1 <<< c0F.length)
          · have hb2 : ¬ (b2 < (1 <<< c2F.length)) := fun h => hb ⟨hb0, h⟩
            have hs20 : (∑ m12 ∈ Finset.range (1 <<< (khCyclesOfMatchings M1 M2).length),
                g m12 * (((khClosedPairBlock B M1 m12 M2 MFix).filter (fun tr => Nat.beq tr.1 b1 && Nat.beq tr.2.1 b2)).map (fun tr => (tr.2.2 : ℚ))).sum) = 0 := by
              apply Finset.sum_eq_zero; intro m12 _
              have hemp : (khClosedPairBlock B M1 m12 M2 MFix).filter (fun tr => Nat.beq tr.1 b1 && Nat.beq tr.2.1 b2) = [] := by
                rw [List.filter_eq_nil_iff]; intro tr htr hbeq
                obtain ⟨_, hb2_eq⟩ := Bool.and_eq_true_iff.mp hbeq
                obtain ⟨_, ht2, _⟩ := (hCPP B col hBip M1 M2 MFix hM1 hM2 hMFix).1 m12 tr htr
                exact hb2 ((Nat.eq_of_beq_eq_true hb2_eq) ▸ ht2)
              rw [hemp]; simp
            rw [hs20, mul_zero]
          · have hs10 : (∑ m01 ∈ Finset.range (1 <<< (khCyclesOfMatchings M0 M1).length),
                f m01 * (((khClosedPairBlock B M0 m01 M1 MFix).filter (fun tr => Nat.beq tr.1 b0 && Nat.beq tr.2.1 b1)).map (fun tr => (tr.2.2 : ℚ))).sum) = 0 := by
              apply Finset.sum_eq_zero; intro m01 _
              have hemp : (khClosedPairBlock B M0 m01 M1 MFix).filter (fun tr => Nat.beq tr.1 b0 && Nat.beq tr.2.1 b1) = [] := by
                rw [List.filter_eq_nil_iff]; intro tr htr hbeq
                obtain ⟨hb0_eq, _⟩ := Bool.and_eq_true_iff.mp hbeq
                obtain ⟨ht1, _, _⟩ := (hCPP B col hBip M0 M1 MFix hM0 hM1 hMFix).1 m01 tr htr
                exact hb0 ((Nat.eq_of_beq_eq_true hb0_eq) ▸ ht1)
              rw [hemp]; simp
            rw [hs10, zero_mul]
        rw [hL0, hR0]

    · intro ML0 ML1 MR0 MR1 f g b00 b11 hML0 hML1 hMR0 hMR1
      let cL := khCyclesOfMatchings ML0 ML1
      let cR := khCyclesOfMatchings MR0 MR1
      let c00 := khCyclesOfMatchings ML0 MR0
      let c11 := khCyclesOfMatchings MR1 ML1
      let c10 := khCyclesOfMatchings ML1 MR0
      let c01 := khCyclesOfMatchings ML0 MR1
      have h_sym00 : khCyclesOfMatchings MR0 ML0 = c00 := (hCyc_spec MR0 ML0 hMR0 hML0).1
      have h_sym11 : khCyclesOfMatchings ML1 MR1 = c11 := (hCyc_spec ML1 MR1 hML1 hMR1).1
      have h_sym10 : khCyclesOfMatchings MR0 ML1 = c10 := (hCyc_spec MR0 ML1 hMR0 hML1).1
      have h_sym01 : khCyclesOfMatchings MR1 ML0 = c01 := (hCyc_spec MR1 ML0 hMR1 hML0).1
      by_cases hb : b00 < (1 <<< c00.length) ∧ b11 < (1 <<< c11.length)
      · obtain ⟨hb00, hb11⟩ := hb
        have hb00_sym : b00 < (1 <<< (khCyclesOfMatchings MR0 ML0).length) := by rw [h_sym00]; exact hb00
        have hb11_sym : b11 < (1 <<< (khCyclesOfMatchings ML1 MR1).length) := by rw [h_sym11]; exact hb11
        obtain ⟨_, SL1, pL1, hsL1, hpL1, hdL1, hkL1, hcL1_1, hcL1_2, hcL1_3, hchiL1, hevL1⟩ :=
          hCPP B col hBip ML0 ML1 MR0 hML0 hML1 hMR0
        obtain ⟨_, SL2, pL2, hsL2, hpL2, hdL2, hkL2, hcL2_1, hcL2_2, hcL2_3, hchiL2, hevL2⟩ :=
          hCPP B col hBip MR0 MR1 ML1 hMR0 hMR1 hML1
        obtain ⟨_, SR1, pR1, hsR1, hpR1, hdR1, hkR1, hcR1_1, hcR1_2, hcR1_3, hchiR1, hevR1⟩ :=
          hCPP B col hBip MR0 MR1 ML0 hMR0 hMR1 hML0
        obtain ⟨_, SR2, pR2, hsR2, hpR2, hdR2, hkR2, hcR2_1, hcR2_2, hcR2_3, hchiR2, hevR2⟩ :=
          hCPP B col hBip ML0 ML1 MR1 hML0 hML1 hMR1
        let e_cast_L2 : (Fin cR.length ⊕ Fin c11.length) ⊕ Fin c10.length ≃
            Fin cR.length ⊕ (Fin (khCyclesOfMatchings MR0 ML1).length ⊕ Fin c11.length) :=
          { toFun := fun | Sum.inl (Sum.inl ir) => Sum.inl ir
                         | Sum.inl (Sum.inr i11) => Sum.inr (Sum.inr i11)
                         | Sum.inr k => Sum.inr (Sum.inl (Fin.cast (congrArg List.length h_sym10.symm) k))
            invFun := fun | Sum.inl ir => Sum.inl (Sum.inl ir)
                          | Sum.inr (Sum.inl k) => Sum.inr (Fin.cast (congrArg List.length h_sym10) k)
                          | Sum.inr (Sum.inr i11) => Sum.inl (Sum.inr i11)
            left_inv := by rintro ((ir | i11) | k) <;> simp
            right_inv := by rintro (ir | (k | i11)) <;> simp }
        let eL2_8 := e_slot3 (Fin cL.length) (Fin c00.length) (Fin c10.length)
        let S1_L := polarReindex e_cast_L2 SL2
        let S2_L := polarReindex eL2_8 SL1
        obtain ⟨SL_raw, pL, hpL_surj, hpolL_raw, hdL_raw, hkerL, hcL_1, hcL_2, hchiL_raw, hevalL⟩ :=
          h_master_glue ML1 MR0 hML1 hMR0 S1_L pL2 S2_L pL1 hsL2 hsL1
            (fun k => by dsimp [S1_L, polarReindex, e_cast_L2]; rw [hpL2]; rfl)
            (fun k => by dsimp [S2_L, polarReindex, eL2_8, e_slot3]; rw [hpL1]; rfl)
            hdL2 hdL1
            (fun k x hx => hcL2_2 (Fin.cast (congrArg List.length h_sym10.symm) k) x (by rw [Fin.val_cast, h_sym10]; exact hx))
            (fun k x hx => hcL1_3 k x hx)
            (fun r => ((hPS_reidx e_cast_L2 SL2).2 r).trans (hchiL2 r))
            (fun r => ((hPS_reidx eL2_8 SL1).2 r).trans (hchiL1 r))
        let e_cast_R2 : (Fin cL.length ⊕ Fin c11.length) ⊕ Fin c01.length ≃
            Fin cL.length ⊕ (Fin c01.length ⊕ Fin (khCyclesOfMatchings ML1 MR1).length) :=
          { toFun := fun | Sum.inl (Sum.inl il) => Sum.inl il
                         | Sum.inl (Sum.inr i11) => Sum.inr (Sum.inr (Fin.cast (congrArg List.length h_sym11.symm) i11))
                         | Sum.inr k => Sum.inr (Sum.inl k)
            invFun := fun | Sum.inl il => Sum.inl (Sum.inl il)
                          | Sum.inr (Sum.inl k) => Sum.inr k
                          | Sum.inr (Sum.inr i11) => Sum.inl (Sum.inr (Fin.cast (congrArg List.length h_sym11) i11))
            left_inv := by rintro ((il | i11) | k) <;> simp
            right_inv := by rintro (il | (k | i11)) <;> simp }
        let e_cast_R1 : (Fin cR.length ⊕ Fin c00.length) ⊕ Fin c01.length ≃
            Fin cR.length ⊕ (Fin (khCyclesOfMatchings MR0 ML0).length ⊕ Fin (khCyclesOfMatchings MR1 ML0).length) :=
          { toFun := fun | Sum.inl (Sum.inl ir) => Sum.inl ir
                         | Sum.inl (Sum.inr i00) => Sum.inr (Sum.inl (Fin.cast (congrArg List.length h_sym00.symm) i00))
                         | Sum.inr k => Sum.inr (Sum.inr (Fin.cast (congrArg List.length h_sym01.symm) k))
            invFun := fun | Sum.inl ir => Sum.inl (Sum.inl ir)
                          | Sum.inr (Sum.inl i00) => Sum.inl (Sum.inr (Fin.cast (congrArg List.length h_sym00) i00))
                          | Sum.inr (Sum.inr k) => Sum.inr (Fin.cast (congrArg List.length h_sym01) k)
            left_inv := by rintro ((ir | i00) | k) <;> simp
            right_inv := by rintro (ir | (i00 | k)) <;> simp }
        let S1_R := polarReindex e_cast_R2 SR2
        let S2_R := polarReindex e_cast_R1 SR1
        obtain ⟨SR_raw, pR, hpR_surj, hpolR_raw, hdR_raw, hkerR, hcR_1, hcR_2, hchiR_raw, hevalR⟩ :=
          h_master_glue ML0 MR1 hML0 hMR1 S1_R pR2 S2_R pR1 hsR2 hsR1
            (fun k => by dsimp [S1_R, polarReindex, e_cast_R2]; rw [hpR2]; rfl)
            (fun k => by dsimp [S2_R, polarReindex, e_cast_R1]; rw [hpR1]; rfl)
            hdR2 hdR1
            (fun k x hx => hcR2_2 k x hx)
            (fun k x hx => hcR1_3 (Fin.cast (congrArg List.length h_sym01.symm) k) x (by rw [Fin.val_cast, h_sym01]; exact hx))
            (fun r => ((hPS_reidx e_cast_R2 SR2).2 r).trans (hchiR2 r))
            (fun r => ((hPS_reidx e_cast_R1 SR1).2 r).trans (hchiR1 r))
        let e_align8 : (Fin cR.length ⊕ Fin c11.length) ⊕ (Fin cL.length ⊕ Fin c00.length) ≃
            (Fin cL.length ⊕ Fin c11.length) ⊕ (Fin cR.length ⊕ Fin c00.length) :=
          { toFun := fun | Sum.inl (Sum.inl ir) => Sum.inr (Sum.inl ir)
                         | Sum.inl (Sum.inr i11) => Sum.inl (Sum.inr i11)
                         | Sum.inr (Sum.inl il) => Sum.inl (Sum.inl il)
                         | Sum.inr (Sum.inr i00) => Sum.inr (Sum.inr i00)
            invFun := fun | Sum.inl (Sum.inl il) => Sum.inr (Sum.inl il)
                          | Sum.inl (Sum.inr i11) => Sum.inl (Sum.inr i11)
                          | Sum.inr (Sum.inl ir) => Sum.inl (Sum.inl ir)
                          | Sum.inr (Sum.inr i00) => Sum.inr (Sum.inr i00)
            left_inv := by rintro ((ir | i11) | (il | i00)) <;> rfl
            right_inv := by rintro ((il | i11) | (ir | i00)) <;> rfl }
        let SR := polarReindex e_align8 SR_raw
        have h_iso_eq : evalPolarSurface SL_raw = evalPolarSurface SR := by
          apply h_kernel_iso SL_raw SR pL pR hpL_surj hpR_surj
          · ext ((ir | i11) | (il | i00))
            · dsimp only [SR, polarReindex, e_align8]; rw [hpolL_raw, hpolR_raw]; dsimp [S1_L, S2_R, polarReindex, e_cast_L2, e_cast_R1]; rw [hpL2, hpR1]; rfl
            · dsimp only [SR, polarReindex, e_align8]; rw [hpolL_raw, hpolR_raw]; dsimp [S1_L, S1_R, polarReindex, e_cast_L2, e_cast_R2]; rw [hpL2, hpR2]; rfl
            · dsimp only [SR, polarReindex, e_align8]; rw [hpolL_raw, hpolR_raw]; dsimp [S2_L, S1_R, polarReindex, eL2_8, e_slot3, e_cast_R2]; rw [hpL1, hpR2]; rfl
            · dsimp only [SR, polarReindex, e_align8]; rw [hpolL_raw, hpolR_raw]; dsimp [S2_L, S2_R, polarReindex, eL2_8, e_slot3, e_cast_R1]; rw [hpL1, hpR1]; rfl
          · exact hdL_raw
          · exact hdR_raw
          · intro x y
            dsimp only [SR, S1_L, S2_L, S1_R, S2_R, polarReindex] at hkerL hkerR ⊢
            rw [hkerL, hkerR]
            have h1 : ∀ a b : B.toFinset, (pL2 a = pL2 b ∨ pL1 a = pL1 b) ↔
                (Relation.EqvGen (fun u v : B.toFinset => khPartner MR0 u.val = v.val ∨ khPartner MR1 u.val = v.val ∨ khPartner ML1 u.val = v.val) a b ∨
                 Relation.EqvGen (fun u v : B.toFinset => khPartner ML0 u.val = v.val ∨ khPartner ML1 u.val = v.val ∨ khPartner MR0 u.val = v.val) a b) :=
              fun a b => or_congr ((hkL2 a b).trans (h_eqv3_toFinset MR0 MR1 ML1 hMR0 hMR1 hML1 a b))
                                  ((hkL1 a b).trans (h_eqv3_toFinset ML0 ML1 MR0 hML0 hML1 hMR0 a b))
            have h2 : ∀ a b : B.toFinset, (pR2 a = pR2 b ∨ pR1 a = pR1 b) ↔
                (Relation.EqvGen (fun u v : B.toFinset => khPartner ML0 u.val = v.val ∨ khPartner ML1 u.val = v.val ∨ khPartner MR1 u.val = v.val) a b ∨
                 Relation.EqvGen (fun u v : B.toFinset => khPartner MR0 u.val = v.val ∨ khPartner MR1 u.val = v.val ∨ khPartner ML0 u.val = v.val) a b) :=
              fun a b => or_congr ((hkR2 a b).trans (h_eqv3_toFinset ML0 ML1 MR1 hML0 hML1 hMR1 a b))
                                  ((hkR1 a b).trans (h_eqv3_toFinset MR0 MR1 ML0 hMR0 hMR1 hML0 a b))
            have h_eqv_congr : ∀ {P Q : B.toFinset → B.toFinset → Prop},
                (∀ a b, P a b ↔ Q a b) → (Relation.EqvGen P x y ↔ Relation.EqvGen Q x y) := by
              intro P Q hpq
              constructor
              · intro h; induction h with
                | rel a b hr => exact Relation.EqvGen.rel _ _ ((hpq a b).mp hr)
                | refl _ => exact Relation.EqvGen.refl _
                | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
              · intro h; induction h with
                | rel a b hr => exact Relation.EqvGen.rel _ _ ((hpq a b).mpr hr)
                | refl _ => exact Relation.EqvGen.refl _
                | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
            exact (h_eqv_congr h1).trans ((h_eqvGen_or _ _ x y).trans
              ((h_eqv_congr (fun _ _ => by tauto)).trans
                ((h_eqvGen_or _ _ x y).symm.trans (h_eqv_congr h2).symm)))
          · rintro ((ir | i11) | (il | i00))
            · have hm := h_headD_mem _ 0 ((hCyc_spec MR0 MR1 hMR0 hMR1).2.2.1 ir.val ir.isLt).1
              have hB := (((hCyc_spec MR0 MR1 hMR0 hMR1).2.2.1 ir.val ir.isLt).2.2 _ hm).1
              exact ⟨⟨_, List.mem_toFinset.mpr hB⟩, hcL_1 _ _ (hcL2_1 ir _ hm), hcR_2 _ _ (hcR1_1 ir _ hm)⟩
            · have hm := h_headD_mem _ 0 ((hCyc_spec MR1 ML1 hMR1 hML1).2.2.1 i11.val i11.isLt).1
              have hB := (((hCyc_spec MR1 ML1 hMR1 hML1).2.2.1 i11.val i11.isLt).2.2 _ hm).1
              exact ⟨⟨_, List.mem_toFinset.mpr hB⟩, hcL_1 _ _ (hcL2_3 i11 _ hm),
                hcR_1 _ _ (hcR2_3 (Fin.cast (congrArg List.length h_sym11.symm) i11) _ (by rw [Fin.val_cast, h_sym11]; exact hm))⟩
            · have hm := h_headD_mem _ 0 ((hCyc_spec ML0 ML1 hML0 hML1).2.2.1 il.val il.isLt).1
              have hB := (((hCyc_spec ML0 ML1 hML0 hML1).2.2.1 il.val il.isLt).2.2 _ hm).1
              exact ⟨⟨_, List.mem_toFinset.mpr hB⟩, hcL_2 _ _ (hcL1_1 il _ hm), hcR_1 _ _ (hcR2_1 il _ hm)⟩
            · have hm := h_headD_mem _ 0 ((hCyc_spec ML0 MR0 hML0 hMR0).2.2.1 i00.val i00.isLt).1
              have hB := (((hCyc_spec ML0 MR0 hML0 hMR0).2.2.1 i00.val i00.isLt).2.2 _ hm).1
              exact ⟨⟨_, List.mem_toFinset.mpr hB⟩, hcL_2 _ _ (hcL1_2 i00 _ hm),
                hcR_2 _ _ (hcR1_2 (Fin.cast (congrArg List.length h_sym00.symm) i00) _ (by rw [Fin.val_cast, h_sym00]; exact hm))⟩
          · exact hchiL_raw
          · exact fun r => ((hPS_reidx e_align8 SR_raw).2 r).trans (hchiR_raw r)

        have h_inner : ∀ mL mR : ℕ,
            (∑ b10 ∈ Finset.range (1 <<< c10.length),
              evalPolarSurface SL1 (Sum.elim (maskBits mL) (Sum.elim (maskBits b00) (maskBits b10))) *
                evalPolarSurface SL2 (Sum.elim (maskBits mR) (Sum.elim (maskBits b10) (maskBits b11)))) =
            (∑ b01 ∈ Finset.range (1 <<< c01.length),
              evalPolarSurface SR1 (Sum.elim (maskBits mR) (Sum.elim (maskBits b00) (maskBits b01))) *
                evalPolarSurface SR2 (Sum.elim (maskBits mL) (Sum.elim (maskBits b01) (maskBits b11)))) := by
          intro mL mR
          rw [← h_sum_range, ← h_sum_range]
          let a1L : Fin cR.length ⊕ Fin c11.length → Bool := Sum.elim (maskBits mR) (maskBits b11)
          let a2L : Fin cL.length ⊕ Fin c00.length → Bool := Sum.elim (maskBits mL) (maskBits b00)
          let a1R : Fin cL.length ⊕ Fin c11.length → Bool := Sum.elim (maskBits mL) (maskBits b11)
          let a2R : Fin cR.length ⊕ Fin c00.length → Bool := Sum.elim (maskBits mR) (maskBits b00)
          have hL_step : ((List.range (1 <<< c10.length)).map (fun b10 =>
              evalPolarSurface SL1 (Sum.elim (maskBits mL) (Sum.elim (maskBits b00) (maskBits b10))) *
                evalPolarSurface SL2 (Sum.elim (maskBits mR) (Sum.elim (maskBits b10) (maskBits b11))))).sum =
              evalPolarSurface SL_raw (Sum.elim a1L a2L) := by
            rw [← hevalL a1L a2L]
            congr 1; apply List.map_congr_left; intro b10 _
            have he1 : evalPolarSurface S1_L (Sum.elim a1L (maskBits b10)) =
                evalPolarSurface SL2 (Sum.elim (maskBits mR) (Sum.elim (maskBits b10) (maskBits b11))) := by
              rw [← (hPS_reidx e_cast_L2 SL2).1]
              congr 1; ext ((ir | i11) | k) <;> rfl
            have he2 : evalPolarSurface S2_L (Sum.elim a2L (maskBits b10)) =
                evalPolarSurface SL1 (Sum.elim (maskBits mL) (Sum.elim (maskBits b00) (maskBits b10))) := by
              rw [← (hPS_reidx eL2_8 SL1).1]
              congr 1; ext ((il | i00) | k) <;> rfl
            rw [he1, he2, mul_comm]
          have hR_step : ((List.range (1 <<< c01.length)).map (fun b01 =>
              evalPolarSurface SR1 (Sum.elim (maskBits mR) (Sum.elim (maskBits b00) (maskBits b01))) *
                evalPolarSurface SR2 (Sum.elim (maskBits mL) (Sum.elim (maskBits b01) (maskBits b11))))).sum =
              evalPolarSurface SR (Sum.elim a1L a2L) := by
            have hre_SR : evalPolarSurface SR (Sum.elim a1L a2L) = evalPolarSurface SR_raw (Sum.elim a1R a2R) := by
              have := (hPS_reidx e_align8 SR_raw).1 (Sum.elim a1R a2R)
              convert this using 2
              ext ((ir | i11) | (il | i00)) <;> rfl
            rw [hre_SR, ← hevalR a1R a2R]
            congr 1; apply List.map_congr_left; intro b01 _
            have he1 : evalPolarSurface S1_R (Sum.elim a1R (maskBits b01)) =
                evalPolarSurface SR2 (Sum.elim (maskBits mL) (Sum.elim (maskBits b01) (maskBits b11))) := by
              rw [← (hPS_reidx e_cast_R2 SR2).1]
              congr 1; ext ((il | i11) | k) <;> rfl
            have he2 : evalPolarSurface S2_R (Sum.elim a2R (maskBits b01)) =
                evalPolarSurface SR1 (Sum.elim (maskBits mR) (Sum.elim (maskBits b00) (maskBits b01))) := by
              rw [← (hPS_reidx e_cast_R1 SR1).1]
              congr 1; ext ((ir | i00) | k) <;> rfl
            rw [he1, he2, mul_comm]
          rw [hL_step, hR_step, h_iso_eq]

        unfold closedPairMap
        simp_rw [h_sum_range]
        have hLHS : (∑ b10 ∈ Finset.range (1 <<< c10.length),
            (∑ mL ∈ Finset.range (1 <<< cL.length),
              f mL * (((khClosedPairBlock B ML0 mL ML1 MR0).filter (fun tr => Nat.beq tr.1 b00 && Nat.beq tr.2.1 b10)).map (fun tr => (tr.2.2 : ℚ))).sum) *
            (∑ mR ∈ Finset.range (1 <<< cR.length),
              g mR * (((khClosedPairBlock B MR0 mR MR1 ML1).filter (fun tr => Nat.beq tr.1 b10 && Nat.beq tr.2.1 b11)).map (fun tr => (tr.2.2 : ℚ))).sum)) =
            ∑ mL ∈ Finset.range (1 <<< cL.length),
              ∑ mR ∈ Finset.range (1 <<< cR.length),
                f mL * g mR *
                  (∑ b10 ∈ Finset.range (1 <<< c10.length),
                    evalPolarSurface SL1 (Sum.elim (maskBits mL) (Sum.elim (maskBits b00) (maskBits b10))) *
                      evalPolarSurface SL2 (Sum.elim (maskBits mR) (Sum.elim (maskBits b10) (maskBits b11)))) := by
          calc
            _ = ∑ b10 ∈ Finset.range (1 <<< c10.length),
                  ∑ mL ∈ Finset.range (1 <<< cL.length),
                    ∑ mR ∈ Finset.range (1 <<< cR.length),
                      f mL * g mR *
                        (evalPolarSurface SL1 (Sum.elim (maskBits mL) (Sum.elim (maskBits b00) (maskBits b10))) *
                          evalPolarSurface SL2 (Sum.elim (maskBits mR) (Sum.elim (maskBits b10) (maskBits b11)))) := by
                refine Finset.sum_congr rfl (fun b10 hb10_in => ?_)
                have hb10 := Finset.mem_range.mp hb10_in
                have hb10_sym : b10 < (1 <<< (khCyclesOfMatchings MR0 ML1).length) := by rw [h_sym10]; exact hb10
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun mL _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun mR _ => ?_)
                rw [hevL1 mL b00 b10 hb00 hb10, hevL2 mR b10 b11 hb10_sym hb11]
                ring
            _ = ∑ mL ∈ Finset.range (1 <<< cL.length),
                  ∑ mR ∈ Finset.range (1 <<< cR.length),
                    ∑ b10 ∈ Finset.range (1 <<< c10.length),
                      f mL * g mR *
                        (evalPolarSurface SL1 (Sum.elim (maskBits mL) (Sum.elim (maskBits b00) (maskBits b10))) *
                          evalPolarSurface SL2 (Sum.elim (maskBits mR) (Sum.elim (maskBits b10) (maskBits b11)))) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun mL _ => Finset.sum_comm)
            _ = _ := by
                refine Finset.sum_congr rfl (fun mL _ => Finset.sum_congr rfl (fun mR _ => (Finset.mul_sum _ _ _).symm))
        have hRHS : (∑ b01 ∈ Finset.range (1 <<< c01.length),
            (∑ mR ∈ Finset.range (1 <<< cR.length),
              g mR * (((khClosedPairBlock B MR0 mR MR1 ML0).filter (fun tr => Nat.beq tr.1 b00 && Nat.beq tr.2.1 b01)).map (fun tr => (tr.2.2 : ℚ))).sum) *
            (∑ mL ∈ Finset.range (1 <<< cL.length),
              f mL * (((khClosedPairBlock B ML0 mL ML1 MR1).filter (fun tr => Nat.beq tr.1 b01 && Nat.beq tr.2.1 b11)).map (fun tr => (tr.2.2 : ℚ))).sum)) =
            ∑ mL ∈ Finset.range (1 <<< cL.length),
              ∑ mR ∈ Finset.range (1 <<< cR.length),
                f mL * g mR *
                  (∑ b01 ∈ Finset.range (1 <<< c01.length),
                    evalPolarSurface SR1 (Sum.elim (maskBits mR) (Sum.elim (maskBits b00) (maskBits b01))) *
                      evalPolarSurface SR2 (Sum.elim (maskBits mL) (Sum.elim (maskBits b01) (maskBits b11)))) := by
          calc
            _ = ∑ b01 ∈ Finset.range (1 <<< c01.length),
                  ∑ mR ∈ Finset.range (1 <<< cR.length),
                    ∑ mL ∈ Finset.range (1 <<< cL.length),
                      f mL * g mR *
                        (evalPolarSurface SR1 (Sum.elim (maskBits mR) (Sum.elim (maskBits b00) (maskBits b01))) *
                          evalPolarSurface SR2 (Sum.elim (maskBits mL) (Sum.elim (maskBits b01) (maskBits b11)))) := by
                refine Finset.sum_congr rfl (fun b01 hb01_in => ?_)
                have hb01 := Finset.mem_range.mp hb01_in
                have hb01_sym : b01 < (1 <<< (khCyclesOfMatchings MR1 ML0).length) := by rw [h_sym01]; exact hb01
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun mR _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun mL _ => ?_)
                rw [hevR1 mR b00 b01 hb00_sym hb01_sym, hevR2 mL b01 b11 hb01 hb11_sym]
                ring
            _ = ∑ mL ∈ Finset.range (1 <<< cL.length),
                  ∑ mR ∈ Finset.range (1 <<< cR.length),
                    ∑ b01 ∈ Finset.range (1 <<< c01.length),
                      f mL * g mR *
                        (evalPolarSurface SR1 (Sum.elim (maskBits mR) (Sum.elim (maskBits b00) (maskBits b01))) *
                          evalPolarSurface SR2 (Sum.elim (maskBits mL) (Sum.elim (maskBits b01) (maskBits b11)))) := by
                conv_lhs => arg 2; ext b01; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun mL _ => Finset.sum_comm)
            _ = _ := by
                refine Finset.sum_congr rfl (fun mL _ => Finset.sum_congr rfl (fun mR _ => (Finset.mul_sum _ _ _).symm))
        dsimp only [cL, cR, c10, c01] at hLHS hRHS
        rw [hLHS, hRHS]
        refine Finset.sum_congr rfl (fun mL _ => Finset.sum_congr rfl (fun mR _ => by rw [h_inner mL mR]))
      · unfold closedPairMap
        simp_rw [h_sum_range]
        have hL0 : (∑ b10 ∈ Finset.range (1 <<< (khCyclesOfMatchings ML1 MR0).length),
            (∑ mL ∈ Finset.range (1 <<< (khCyclesOfMatchings ML0 ML1).length),
              f mL * (((khClosedPairBlock B ML0 mL ML1 MR0).filter (fun tr => Nat.beq tr.1 b00 && Nat.beq tr.2.1 b10)).map (fun tr => (tr.2.2 : ℚ))).sum) *
            (∑ mR ∈ Finset.range (1 <<< (khCyclesOfMatchings MR0 MR1).length),
              g mR * (((khClosedPairBlock B MR0 mR MR1 ML1).filter (fun tr => Nat.beq tr.1 b10 && Nat.beq tr.2.1 b11)).map (fun tr => (tr.2.2 : ℚ))).sum)) = 0 := by
          apply Finset.sum_eq_zero; intro b10 _
          by_cases hb00 : b00 < (1 <<< c00.length)
          · have hb11 : ¬ (b11 < (1 <<< c11.length)) := fun h => hb ⟨hb00, h⟩
            have hs20 : (∑ mR ∈ Finset.range (1 <<< (khCyclesOfMatchings MR0 MR1).length),
                g mR * (((khClosedPairBlock B MR0 mR MR1 ML1).filter (fun tr => Nat.beq tr.1 b10 && Nat.beq tr.2.1 b11)).map (fun tr => (tr.2.2 : ℚ))).sum) = 0 := by
              apply Finset.sum_eq_zero; intro mR _
              have hemp : (khClosedPairBlock B MR0 mR MR1 ML1).filter (fun tr => Nat.beq tr.1 b10 && Nat.beq tr.2.1 b11) = [] := by
                rw [List.filter_eq_nil_iff]; intro tr htr hbeq
                obtain ⟨_, hb11_eq⟩ := Bool.and_eq_true_iff.mp hbeq
                obtain ⟨_, ht2, _⟩ := (hCPP B col hBip MR0 MR1 ML1 hMR0 hMR1 hML1).1 mR tr htr
                exact hb11 ((Nat.eq_of_beq_eq_true hb11_eq) ▸ ht2)
              rw [hemp]; simp
            rw [hs20, mul_zero]
          · have hs10 : (∑ mL ∈ Finset.range (1 <<< (khCyclesOfMatchings ML0 ML1).length),
                f mL * (((khClosedPairBlock B ML0 mL ML1 MR0).filter (fun tr => Nat.beq tr.1 b00 && Nat.beq tr.2.1 b10)).map (fun tr => (tr.2.2 : ℚ))).sum) = 0 := by
              apply Finset.sum_eq_zero; intro mL _
              have hemp : (khClosedPairBlock B ML0 mL ML1 MR0).filter (fun tr => Nat.beq tr.1 b00 && Nat.beq tr.2.1 b10) = [] := by
                rw [List.filter_eq_nil_iff]; intro tr htr hbeq
                obtain ⟨hb00_eq, _⟩ := Bool.and_eq_true_iff.mp hbeq
                obtain ⟨ht1, _, _⟩ := (hCPP B col hBip ML0 ML1 MR0 hML0 hML1 hMR0).1 mL tr htr
                exact hb00 ((Nat.eq_of_beq_eq_true hb00_eq) ▸ ht1)
              rw [hemp]; simp
            rw [hs10, zero_mul]
        have hR0 : (∑ b01 ∈ Finset.range (1 <<< (khCyclesOfMatchings ML0 MR1).length),
            (∑ mR ∈ Finset.range (1 <<< (khCyclesOfMatchings MR0 MR1).length),
              g mR * (((khClosedPairBlock B MR0 mR MR1 ML0).filter (fun tr => Nat.beq tr.1 b00 && Nat.beq tr.2.1 b01)).map (fun tr => (tr.2.2 : ℚ))).sum) *
            (∑ mL ∈ Finset.range (1 <<< (khCyclesOfMatchings ML0 ML1).length),
              f mL * (((khClosedPairBlock B ML0 mL ML1 MR1).filter (fun tr => Nat.beq tr.1 b01 && Nat.beq tr.2.1 b11)).map (fun tr => (tr.2.2 : ℚ))).sum)) = 0 := by
          apply Finset.sum_eq_zero; intro b01 _
          by_cases hb00 : b00 < (1 <<< c00.length)
          · have hb11 : ¬ (b11 < (1 <<< c11.length)) := fun h => hb ⟨hb00, h⟩
            have hs20 : (∑ mL ∈ Finset.range (1 <<< (khCyclesOfMatchings ML0 ML1).length),
                f mL * (((khClosedPairBlock B ML0 mL ML1 MR1).filter (fun tr => Nat.beq tr.1 b01 && Nat.beq tr.2.1 b11)).map (fun tr => (tr.2.2 : ℚ))).sum) = 0 := by
              apply Finset.sum_eq_zero; intro mL _
              have hemp : (khClosedPairBlock B ML0 mL ML1 MR1).filter (fun tr => Nat.beq tr.1 b01 && Nat.beq tr.2.1 b11) = [] := by
                rw [List.filter_eq_nil_iff]; intro tr htr hbeq
                obtain ⟨_, hb11_eq⟩ := Bool.and_eq_true_iff.mp hbeq
                obtain ⟨_, ht2, _⟩ := (hCPP B col hBip ML0 ML1 MR1 hML0 hML1 hMR1).1 mL tr htr
                rw [h_sym11] at ht2
                exact hb11 ((Nat.eq_of_beq_eq_true hb11_eq) ▸ ht2)
              rw [hemp]; simp
            rw [hs20, mul_zero]
          · have hs10 : (∑ mR ∈ Finset.range (1 <<< (khCyclesOfMatchings MR0 MR1).length),
                g mR * (((khClosedPairBlock B MR0 mR MR1 ML0).filter (fun tr => Nat.beq tr.1 b00 && Nat.beq tr.2.1 b01)).map (fun tr => (tr.2.2 : ℚ))).sum) = 0 := by
              apply Finset.sum_eq_zero; intro mR _
              have hemp : (khClosedPairBlock B MR0 mR MR1 ML0).filter (fun tr => Nat.beq tr.1 b00 && Nat.beq tr.2.1 b01) = [] := by
                rw [List.filter_eq_nil_iff]; intro tr htr hbeq
                obtain ⟨hb00_eq, _⟩ := Bool.and_eq_true_iff.mp hbeq
                obtain ⟨ht1, _, _⟩ := (hCPP B col hBip MR0 MR1 ML0 hMR0 hMR1 hML0).1 mR tr htr
                rw [h_sym00] at ht1
                exact hb00 ((Nat.eq_of_beq_eq_true hb00_eq) ▸ ht1)
              rw [hemp]; simp
            rw [hs10, zero_mul]
        rw [hL0, hR0]

  
  let bitMask (s : Finset ℕ) : ℕ := ∑ i ∈ s, 2 ^ i
  have h_sum_nat : ∀ xs : List ℕ, khSumNatList xs = xs.sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [khSumNatList, ih]
  have h_shift_one : ∀ k : ℕ, (1 <<< k) = 2 ^ k := by
    intro k
    rw [Nat.shiftLeft_eq, one_mul]
  have h_geom_sum : ∀ k : ℕ, (∑ i ∈ Finset.range k, 2 ^ i) + 1 = 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ]
        omega
  have h_mask_lt : ∀ (s : Finset ℕ) (k : ℕ), (∀ i ∈ s, i < k) → bitMask s < 2 ^ k := by
    intro s k hlt
    have hsub : s ⊆ Finset.range k := fun i hi => Finset.mem_range.mpr (hlt i hi)
    have hle : ∑ i ∈ s, 2 ^ i ≤ ∑ i ∈ Finset.range k, 2 ^ i := Finset.sum_le_sum_of_subset hsub
    have hg := h_geom_sum k
    dsimp only [bitMask]
    omega
  have h_testBit_mask : ∀ (s : Finset ℕ) (k : ℕ), khTestBit (bitMask s) k = decide (k ∈ s) := by
    intro s k
    let s_lt := s.filter (· < k)
    let s_ge := s.filter (fun i => ¬ (i < k))
    have h_split : bitMask s = bitMask s_lt + bitMask s_ge := by
      dsimp only [bitMask, s_lt, s_ge]
      rw [← Finset.sum_union (Finset.disjoint_filter_filter_not s s (· < k)),
          Finset.filter_union_filter_not_eq]
    have h_lt_bound : bitMask s_lt < 2 ^ k := by
      apply h_mask_lt
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    have h_ge_factor : bitMask s_ge = 2 ^ k * (∑ i ∈ s_ge, 2 ^ (i - k)) := by
      dsimp only [bitMask]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hki : k ≤ i := Nat.not_lt.mp (Finset.mem_filter.mp hi).2
      rw [← pow_add, Nat.add_sub_of_le hki]
    have h_div : bitMask s / 2 ^ k = ∑ i ∈ s_ge, 2 ^ (i - k) := by
      rw [h_split, h_ge_factor, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
          Nat.div_eq_of_lt h_lt_bound, zero_add]
    unfold khTestBit
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, h_div]
    have h_even_rest : ∀ t : Finset ℕ, (∀ i ∈ t, k < i) → (∑ i ∈ t, 2 ^ (i - k)) % 2 = 0 := by
      intro t ht
      have h_two : ∑ i ∈ t, 2 ^ (i - k) = 2 * ∑ i ∈ t, 2 ^ (i - k - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hlt_i : k < i := ht i hi
        have heq_exp : i - k = (i - k - 1) + 1 := by omega
        conv_lhs => rw [heq_exp, pow_succ']
      rw [h_two, Nat.mul_mod_right]
    by_cases hks : k ∈ s
    · have hk_ge : k ∈ s_ge := Finset.mem_filter.mpr ⟨hks, Nat.lt_irrefl k⟩
      rw [← Finset.add_sum_erase s_ge (fun i => 2 ^ (i - k)) hk_ge]
      simp only [Nat.sub_self, pow_zero, hks, decide_true]
      have h_rest0 : (∑ i ∈ s_ge.erase k, 2 ^ (i - k)) % 2 = 0 := by
        apply h_even_rest
        intro i hi
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
        have hle : k ≤ i := Nat.not_lt.mp (Finset.mem_filter.mp hmem).2
        omega
      have hmod : (1 + ∑ i ∈ s_ge.erase k, 2 ^ (i - k)) % 2 = 1 := by omega
      rw [hmod]
      rfl
    · simp only [hks, decide_false]
      have h_all0 : (∑ i ∈ s_ge, 2 ^ (i - k)) % 2 = 0 := by
        apply h_even_rest
        intro i hi
        obtain ⟨his, hnlt⟩ := Finset.mem_filter.mp hi
        have hne : i ≠ k := fun heq => hks (heq ▸ his)
        omega
      rw [h_all0]
      rfl
  have h_mask_inj : ∀ s₁ s₂ : Finset ℕ, bitMask s₁ = bitMask s₂ ↔ s₁ = s₂ := by
    intro s₁ s₂
    constructor
    · intro heq
      ext k
      have hk := congrArg (fun m => khTestBit m k) heq
      rw [h_testBit_mask, h_testBit_mask] at hk
      simpa only [decide_eq_decide] using hk
    · rintro rfl; rfl
  have h_mask_union : ∀ s₁ s₂ : Finset ℕ, Disjoint s₁ s₂ → bitMask (s₁ ∪ s₂) = bitMask s₁ + bitMask s₂ :=
    fun s₁ s₂ hdisj => Finset.sum_union hdisj
  have h_mask_erase : ∀ (s : Finset ℕ) (idx : ℕ), idx ∈ s → bitMask s - (1 <<< idx) = bitMask (s.erase idx) := by
    intro s idx hidx
    rw [h_shift_one]
    have h_add := Finset.add_sum_erase s (fun i => 2 ^ i) hidx
    dsimp only [bitMask] at h_add ⊢
    omega
  have h_mask_reconstruct : ∀ (K m : ℕ), m < (1 <<< K) →
      bitMask ((Finset.range K).filter (fun i => khTestBit m i = true)) = m := by
    intro K m hm
    obtain ⟨e, he⟩ := hPS.2.2.2.2.1 K
    let s := (Finset.range K).filter (fun i => khTestBit m i = true)
    have hs_lt : bitMask s < (1 <<< K) := by
      rw [h_shift_one]
      exact h_mask_lt s K (fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have heq_sub : (⟨bitMask s, hs_lt⟩ : { bits : ℕ // bits < 1 <<< K }) = ⟨m, hm⟩ := by
      apply e.injective
      rw [he, he]
      ext ⟨i, hi⟩
      unfold maskBits
      rw [h_testBit_mask]
      simp [s, hi]
    exact congrArg Subtype.val heq_sub

  have h_partner_global : ∀ (B : List ℕ) (col : ℕ → Bool) (M : KhMatching),
      IsBipartiteFrontier B col → IsBipartiteMatching B col M →
      (∀ u : ℕ, (u ∉ B → khPartner M u = u) ∧
        (khPartner M u ∈ B ↔ u ∈ B) ∧
        khPartner M (khPartner M u) = u) := by
    intro B col M hBip hM u
    obtain ⟨_, _, _, _, hM_spec, _, _⟩ := hMG.2 B col hBip
    obtain ⟨_, _, _, hPairs, hPts⟩ := hM_spec M hM
    have h_not_mem : u ∉ B → khPartner M u = u := by
      intro hu
      unfold khPartner
      cases hfind : M.find? (fun p => Nat.beq p.1 u || Nat.beq p.2 u) with
      | none => rfl
      | some pv =>
          exfalso
          have hp_mem := List.mem_of_find?_eq_some hfind
          have hp_pred := List.find?_some hfind
          obtain ⟨hp1B, hp2B, _⟩ := hPairs pv hp_mem
          rcases Bool.or_eq_true_iff.mp hp_pred with h1 | h2
          · exact hu ((Nat.eq_of_beq_eq_true h1) ▸ hp1B)
          · exact hu ((Nat.eq_of_beq_eq_true h2) ▸ hp2B)
    refine ⟨h_not_mem, ?_, ?_⟩
    · by_cases hu : u ∈ B
      · exact ⟨fun _ => hu, fun _ => (hPts u hu).1⟩
      · rw [h_not_mem hu]
    · by_cases hu : u ∈ B
      · exact (hPts u hu).2.2.1
      · rw [h_not_mem hu, h_not_mem hu]

  have h_headD_mem : ∀ (l : List ℕ) (d : ℕ), l ≠ [] → l.headD d ∈ l := by
    intro l d hl
    cases l with
    | nil => exact absurd rfl hl
    | cons a as => exact List.mem_cons_self

  have h_three_genus : ∀ (B : List ℕ) (col : ℕ → Bool),
      IsBipartiteFrontier B col →
      ∀ (ML MM MR : KhMatching),
        IsBipartiteMatching B col ML →
        IsBipartiteMatching B col MM →
        IsBipartiteMatching B col MR →
        let cLM := khCyclesOfMatchings ML MM
        let cMR := khCyclesOfMatchings MM MR
        let cLR := khCyclesOfMatchings ML MR
        let Bpos : Finset B.toFinset := Finset.univ.filter (fun x : B.toFinset => col x.val = true)
        ∀ {R_lbl : Type} [DecidableEq R_lbl] (cls : ℕ → R_lbl) (r : R_lbl),
          (∃ x0 ∈ B, cls x0 = r) →
          (∀ x ∈ B, ∀ y ∈ B, cls x = cls y ↔
            Relation.EqvGen (fun u v => khPartner ML u = v ∨ khPartner MM u = v ∨ khPartner MR u = v)
              x y) →
          let tagLM (i : Fin cLM.length) : R_lbl := cls ((cLM.getD i.val []).headD 0)
          let tagMR (j : Fin cMR.length) : R_lbl := cls ((cMR.getD j.val []).headD 0)
          let tagLR (k : Fin cLR.length) : R_lbl := cls ((cLR.getD k.val []).headD 0)
          ∃ g : ℕ,
            Fintype.card { i : Fin cLM.length // tagLM i = r } +
            Fintype.card { j : Fin cMR.length // tagMR j = r } +
            Fintype.card { k : Fin cLR.length // tagLR k = r } + 2 * g =
            (Bpos.filter (fun x => cls x.val = r)).card + 2 := by
    intro B col hBip ML MM MR hML hMM hMR cLM cMR cLR Bpos R_lbl _ cls r ⟨x0, hx0B, hx0⟩ h_cls tagLM tagMR tagLR
    obtain ⟨_, _, _, _, hM_spec, _, hCyc_spec⟩ := hMG.2 B col hBip
    let S := ↥Bpos
    let mkStep (Ma Mb : KhMatching) (hMa : IsBipartiteMatching B col Ma) (hMb : IsBipartiteMatching B col Mb)
        (u : S) : S := by
      have huB : u.1.1 ∈ B := List.mem_toFinset.mp u.1.2
      have hcol_u : col u.1.1 = true := (Finset.mem_filter.mp u.2).2
      have hy := (hM_spec Ma hMa).2.2.2.2 u.1.1 huB
      have hz := (hM_spec Mb hMb).2.2.2.2 (khPartner Ma u.1.1) hy.1
      refine ⟨⟨khPartner Mb (khPartner Ma u.1.1), List.mem_toFinset.mpr hz.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hz.2.2.2.1, hy.2.2.2.1, hcol_u]
      rfl
    let mkPerm (Ma Mb : KhMatching) (hMa : IsBipartiteMatching B col Ma) (hMb : IsBipartiteMatching B col Mb) :
        Equiv.Perm S :=
      { toFun := mkStep Ma Mb hMa hMb
        invFun := mkStep Mb Ma hMb hMa
        left_inv := fun u => by
          ext
          dsimp only [mkStep]
          have huB : u.1.1 ∈ B := List.mem_toFinset.mp u.1.2
          have hyB : khPartner Ma u.1.1 ∈ B := ((hM_spec Ma hMa).2.2.2.2 u.1.1 huB).1
          rw [((hM_spec Mb hMb).2.2.2.2 _ hyB).2.2.1, ((hM_spec Ma hMa).2.2.2.2 _ huB).2.2.1]
        right_inv := fun u => by
          ext
          dsimp only [mkStep]
          have huB : u.1.1 ∈ B := List.mem_toFinset.mp u.1.2
          have hyB : khPartner Mb u.1.1 ∈ B := ((hM_spec Mb hMb).2.2.2.2 u.1.1 huB).1
          rw [((hM_spec Ma hMa).2.2.2.2 _ hyB).2.2.1, ((hM_spec Mb hMb).2.2.2.2 _ huB).2.2.1] }
    let projPosVal (Ma : KhMatching) (x : ℕ) : ℕ :=
      if col x then x else khPartner Ma x
    let projPos (Ma : KhMatching) (hMa : IsBipartiteMatching B col Ma) (x : ℕ) (hx : x ∈ B) : S := by
      have hB_pv : projPosVal Ma x ∈ B := by
        dsimp only [projPosVal]
        cases col x
        · exact ((hM_spec Ma hMa).2.2.2.2 x hx).1
        · exact hx
      have hcol_pv : col (projPosVal Ma x) = true := by
        dsimp only [projPosVal]
        cases hcx : col x
        · simp [((hM_spec Ma hMa).2.2.2.2 x hx).2.2.2.1, hcx]
        · exact hcx
      exact ⟨⟨projPosVal Ma x, List.mem_toFinset.mpr hB_pv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_pv⟩⟩

    have h_sameCycle_iff : ∀ (Ma Mb : KhMatching) (hMa : IsBipartiteMatching B col Ma)
        (hMb : IsBipartiteMatching B col Mb) (u v : S),
        (mkPerm Ma Mb hMa hMb).SameCycle u v ↔
          khCycleIdxOfPt (khCyclesOfMatchings Ma Mb) u.1.1 =
          khCycleIdxOfPt (khCyclesOfMatchings Ma Mb) v.1.1 := by
      intro Ma Mb hMa hMb u v
      let σ := mkPerm Ma Mb hMa hMb
      let R2 := fun a b : ℕ => khPartner Ma a = b ∨ khPartner Mb a = b
      rw [((hCyc_spec Ma Mb hMa hMb).2.2.2.2 u.1.1 (List.mem_toFinset.mp u.1.2)
            v.1.1 (List.mem_toFinset.mp v.1.2))]
      constructor
      · rintro ⟨k, hk⟩
        have h_one : ∀ w : S, Relation.EqvGen R2 w.1.1 (σ w).1.1 := fun w =>
          Relation.EqvGen.trans _ (khPartner Ma w.1.1) _
            (Relation.EqvGen.rel _ _ (Or.inl rfl))
            (Relation.EqvGen.rel _ _ (Or.inr rfl))
        have h_nat : ∀ (n : ℕ) (w : S), Relation.EqvGen R2 w.1.1 ((σ ^ n) w).1.1 := by
          intro n
          induction n with
          | zero => intro w; exact Relation.EqvGen.refl _
          | succ n ih =>
              intro w
              rw [pow_succ', Equiv.Perm.mul_apply]
              exact Relation.EqvGen.trans _ _ _ (ih w) (h_one _)
        subst hk
        cases k with
        | ofNat n => exact h_nat n u
        | negSucc n =>
            let w := (σ ^ Int.negSucc n) u
            have hw : (σ ^ (n + 1)) w = u := by
              change ((σ ^ (n + 1)) * (σ ^ (n + 1))⁻¹) u = u
              simp
            have hrel := h_nat (n + 1) w
            rw [hw] at hrel
            exact Relation.EqvGen.symm _ _ hrel
      · intro hEqv
        have h_proj_self : ∀ w : S, projPos Ma hMa w.1.1 (List.mem_toFinset.mp w.1.2) = w := by
          intro w
          have hcw : col w.1.1 = true := (Finset.mem_filter.mp w.2).2
          ext
          simp [projPos, projPosVal, hcw]
        have h_ind : ∀ a b : ℕ, Relation.EqvGen R2 a b →
            (a ∈ B ↔ b ∈ B) ∧
            (∀ (ha : a ∈ B) (hb : b ∈ B), σ.SameCycle (projPos Ma hMa a ha) (projPos Ma hMa b hb)) := by
          intro a b hab
          induction hab with
          | rel a b hr =>
              rcases hr with rfl | rfl
              · have hgb := (h_partner_global B col Ma hBip hMa a).2.1
                refine ⟨hgb.symm, fun ha hb => ?_⟩
                have heq : projPos Ma hMa a ha = projPos Ma hMa (khPartner Ma a) hb := by
                  ext
                  have hpa := (hM_spec Ma hMa).2.2.2.2 a ha
                  dsimp only [projPos, projPosVal]
                  rw [hpa.2.2.2.1]
                  cases col a <;> simp [hpa.2.2.1]
                rw [heq]
              · have hgb := (h_partner_global B col Mb hBip hMb a).2.1
                refine ⟨hgb.symm, fun ha hb => ?_⟩
                have hpb := (hM_spec Mb hMb).2.2.2.2 a ha
                cases hca : col a
                · have hstep : σ (projPos Ma hMa a ha) = projPos Ma hMa (khPartner Mb a) hb := by
                    ext
                    dsimp only [σ, mkPerm, Equiv.coe_fn_mk, mkStep, projPos, projPosVal]
                    rw [hpb.2.2.2.1, hca]
                    simp [((hM_spec Ma hMa).2.2.2.2 a ha).2.2.1]
                  exact ⟨1, by simpa using hstep⟩
                · have hstep : σ (projPos Ma hMa (khPartner Mb a) hb) = projPos Ma hMa a ha := by
                    ext
                    dsimp only [σ, mkPerm, Equiv.coe_fn_mk, mkStep, projPos, projPosVal]
                    rw [hpb.2.2.2.1, hca]
                    simp [((hM_spec Ma hMa).2.2.2.2 _ hb).2.2.1, hpb.2.2.1]
                  exact (Equiv.Perm.SameCycle.symm ⟨1, by simpa using hstep⟩)
          | refl a => exact ⟨Iff.rfl, fun ha _ => Equiv.Perm.SameCycle.refl _ _⟩
          | symm a b _ ih => exact ⟨ih.1.symm, fun hb ha => (ih.2 ha hb).symm⟩
          | trans a b c _ _ ih1 ih2 =>
              refine ⟨ih1.1.trans ih2.1, fun ha hc => ?_⟩
              have hb : b ∈ B := ih1.1.mp ha
              exact (ih1.2 ha hb).trans (ih2.2 hb hc)
        have := (h_ind u.1.1 v.1.1 hEqv).2 (List.mem_toFinset.mp u.1.2) (List.mem_toFinset.mp v.1.2)
        rw [h_proj_self u, h_proj_self v] at this
        exact this

    let α := mkPerm ML MM hML hMM
    let β := mkPerm MM MR hMM hMR
    have h_ba_eq : β * α = mkPerm ML MR hML hMR := by
      ext u
      simp only [Equiv.Perm.mul_apply, α, β, mkPerm, Equiv.coe_fn_mk, mkStep]
      have huB : u.1.1 ∈ B := List.mem_toFinset.mp u.1.2
      have hyB : khPartner ML u.1.1 ∈ B := ((hM_spec ML hML).2.2.2.2 u.1.1 huB).1
      rw [((hM_spec MM hMM).2.2.2.2 _ hyB).2.2.1]

    let R3 := fun u v : ℕ => khPartner ML u = v ∨ khPartner MM u = v ∨ khPartner MR u = v
    have h_cls_proj : ∀ (Ma : KhMatching) (hMa : IsBipartiteMatching B col Ma)
        (h_in : ∀ z : ℕ, R3 z (khPartner Ma z)) (x : ℕ) (hx : x ∈ B),
        cls (projPos Ma hMa x hx).1.1 = cls x := by
      intro Ma hMa h_in x hx
      dsimp only [projPos, projPosVal]
      cases col x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hpB : khPartner Ma x ∈ B := ((hM_spec Ma hMa).2.2.2.2 x hx).1
        rw [h_cls _ hpB x hx]
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (h_in x))
      · rfl

    let orb : Finset S := Finset.univ.filter (fun u : S => cls u.1.1 = r)
    have h_orb_card : orb.card = (Bpos.filter (fun x => cls x.val = r)).card := by
      apply Finset.card_bij (fun (u : S) (_ : u ∈ orb) => u.1)
      · intro u hu
        exact Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩
      · intro u₁ _ u₂ _ heq
        exact Subtype.ext heq
      · intro x hx
        obtain ⟨hxBpos, hxcls⟩ := Finset.mem_filter.mp hx
        exact ⟨⟨x, hxBpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxcls⟩, rfl⟩

    have h_orb_nonempty : orb.Nonempty := by
      let u0 := projPos MM hMM x0 hx0B
      refine ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [h_cls_proj MM hMM (fun _ => Or.inr (Or.inl rfl)) x0 hx0B]
      exact hx0

    have h_orb_α : ∀ u : S, u ∈ orb ↔ α u ∈ orb := by
      intro u
      simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
      have hrel : Relation.EqvGen R3 u.1.1 (α u).1.1 :=
        Relation.EqvGen.trans _ (khPartner ML u.1.1) _
          (Relation.EqvGen.rel _ _ (Or.inl rfl))
          (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
      have heq : cls u.1.1 = cls (α u).1.1 :=
        (h_cls u.1.1 (List.mem_toFinset.mp u.1.2) (α u).1.1 (List.mem_toFinset.mp (α u).1.2)).mpr hrel
      rw [heq]

    have h_orb_β : ∀ u : S, u ∈ orb ↔ β u ∈ orb := by
      intro u
      simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
      have hrel : Relation.EqvGen R3 u.1.1 (β u).1.1 :=
        Relation.EqvGen.trans _ (khPartner MM u.1.1) _
          (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
          (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl)))
      have heq : cls u.1.1 = cls (β u).1.1 :=
        (h_cls u.1.1 (List.mem_toFinset.mp u.1.2) (β u).1.1 (List.mem_toFinset.mp (β u).1.2)).mpr hrel
      rw [heq]

    have h_orb_conn : ∀ u ∈ orb, ∀ v ∈ orb,
        Relation.EqvGen (fun a b : S => α a = b ∨ β a = b) u v := by
      intro u hu v hv
      have hcls_uv : cls u.1.1 = cls v.1.1 :=
        ((Finset.mem_filter.mp hu).2).trans ((Finset.mem_filter.mp hv).2).symm
      have hR3 : Relation.EqvGen R3 u.1.1 v.1.1 :=
        (h_cls u.1.1 (List.mem_toFinset.mp u.1.2) v.1.1 (List.mem_toFinset.mp v.1.2)).mp hcls_uv
      let R_ab := fun a b : S => α a = b ∨ β a = b
      have h_projM_self : ∀ w : S, projPos MM hMM w.1.1 (List.mem_toFinset.mp w.1.2) = w := by
        intro w
        have hcw : col w.1.1 = true := (Finset.mem_filter.mp w.2).2
        ext
        simp [projPos, projPosVal, hcw]
      have h_ind3 : ∀ a b : ℕ, Relation.EqvGen R3 a b →
          (a ∈ B ↔ b ∈ B) ∧
          (∀ (ha : a ∈ B) (hb : b ∈ B),
            Relation.EqvGen R_ab (projPos MM hMM a ha) (projPos MM hMM b hb)) := by
        intro a b hab
        induction hab with
        | rel a b hr =>
            rcases hr with rfl | rfl | rfl
            · have hgb := (h_partner_global B col ML hBip hML a).2.1
              refine ⟨hgb.symm, fun ha hb => ?_⟩
              have hpa := (hM_spec ML hML).2.2.2.2 a ha
              cases hca : col a
              · have hstep : α (projPos MM hMM (khPartner ML a) hb) = projPos MM hMM a ha := by
                  ext
                  dsimp only [α, mkPerm, Equiv.coe_fn_mk, mkStep, projPos, projPosVal]
                  rw [hpa.2.2.2.1, hca]
                  simp [hpa.2.2.1]
                exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl hstep))
              · have hstep : α (projPos MM hMM a ha) = projPos MM hMM (khPartner ML a) hb := by
                  ext
                  dsimp only [α, mkPerm, Equiv.coe_fn_mk, mkStep, projPos, projPosVal]
                  rw [hpa.2.2.2.1, hca]
                  simp
                exact Relation.EqvGen.rel _ _ (Or.inl hstep)
            · have hgb := (h_partner_global B col MM hBip hMM a).2.1
              refine ⟨hgb.symm, fun ha hb => ?_⟩
              have hpa := (hM_spec MM hMM).2.2.2.2 a ha
              have heq : projPos MM hMM a ha = projPos MM hMM (khPartner MM a) hb := by
                ext
                dsimp only [projPos, projPosVal]
                rw [hpa.2.2.2.1]
                cases col a <;> simp [hpa.2.2.1]
              rw [heq]
              exact Relation.EqvGen.refl _
            · have hgb := (h_partner_global B col MR hBip hMR a).2.1
              refine ⟨hgb.symm, fun ha hb => ?_⟩
              have hpa := (hM_spec MR hMR).2.2.2.2 a ha
              cases hca : col a
              · have hstep : β (projPos MM hMM a ha) = projPos MM hMM (khPartner MR a) hb := by
                  ext
                  dsimp only [β, mkPerm, Equiv.coe_fn_mk, mkStep, projPos, projPosVal]
                  rw [hpa.2.2.2.1, hca]
                  simp [((hM_spec MM hMM).2.2.2.2 a ha).2.2.1]
                exact Relation.EqvGen.rel _ _ (Or.inr hstep)
              · have hstep : β (projPos MM hMM (khPartner MR a) hb) = projPos MM hMM a ha := by
                  ext
                  dsimp only [β, mkPerm, Equiv.coe_fn_mk, mkStep, projPos, projPosVal]
                  rw [hpa.2.2.2.1, hca]
                  simp [((hM_spec MM hMM).2.2.2.2 _ hb).2.2.1, hpa.2.2.1]
                exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr hstep))
        | refl a => exact ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _⟩
        | symm a b _ ih => exact ⟨ih.1.symm, fun hb ha => Relation.EqvGen.symm _ _ (ih.2 ha hb)⟩
        | trans a b c _ _ ih1 ih2 =>
            refine ⟨ih1.1.trans ih2.1, fun ha hc => ?_⟩
            have hb : b ∈ B := ih1.1.mp ha
            exact Relation.EqvGen.trans _ _ _ (ih1.2 ha hb) (ih2.2 hb hc)
      have := (h_ind3 u.1.1 v.1.1 hR3).2 (List.mem_toFinset.mp u.1.2) (List.mem_toFinset.mp v.1.2)
      rw [h_projM_self u, h_projM_self v] at this
      exact this

    have h_mk_q : ∀ (Ma Mb : KhMatching) (hMa : IsBipartiteMatching B col Ma)
        (hMb : IsBipartiteMatching B col Mb)
        (h_sub : ∀ a b : ℕ, (khPartner Ma a = b ∨ khPartner Mb a = b) → R3 a b),
        let cycs := khCyclesOfMatchings Ma Mb
        let tag (idx : Fin cycs.length) : R_lbl := cls ((cycs.getD idx.val []).headD 0)
        ∃ q : orb → { idx : Fin cycs.length // tag idx = r },
          Function.Surjective q ∧
          (∀ x y : orb, q x = q y ↔ (mkPerm Ma Mb hMa hMb).SameCycle x.val y.val) := by
      intro Ma Mb hMa hMb h_sub cycs tag
      have hc := hCyc_spec Ma Mb hMa hMb
      have h_lift_eqv : ∀ a b : ℕ,
          Relation.EqvGen (fun u v => khPartner Ma u = v ∨ khPartner Mb u = v) a b →
          Relation.EqvGen R3 a b := by
        intro a b h
        induction h with
        | rel u v hr => exact Relation.EqvGen.rel _ _ (h_sub u v hr)
        | refl u => exact Relation.EqvGen.refl _
        | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      have h_tag_pt : ∀ (x : ℕ) (hx : x ∈ B),
          tag ⟨khCycleIdxOfPt cycs x, (hc.2.2.2.1 x hx).1⟩ = cls x := by
        intro x hx
        let idx : Fin cycs.length := ⟨khCycleIdxOfPt cycs x, (hc.2.2.2.1 x hx).1⟩
        have hne := (hc.2.2.1 idx.val idx.isLt).1
        have hh_mem := h_headD_mem (cycs.getD idx.val []) 0 hne
        have hh_B := ((hc.2.2.1 idx.val idx.isLt).2.2 _ hh_mem).1
        have hh_idx : idx.val = khCycleIdxOfPt cycs ((cycs.getD idx.val []).headD 0) :=
          ((hc.2.2.2.1 _ hh_B).2.2 idx.val idx.isLt).mp hh_mem
        have heq2 : Relation.EqvGen (fun u v => khPartner Ma u = v ∨ khPartner Mb u = v)
            ((cycs.getD idx.val []).headD 0) x :=
          (hc.2.2.2.2 _ hh_B x hx).mp hh_idx.symm
        exact (h_cls _ hh_B x hx).mpr (h_lift_eqv _ _ heq2)
      let q : orb → { idx : Fin cycs.length // tag idx = r } := fun u =>
        have huB : u.1.1.1 ∈ B := List.mem_toFinset.mp u.1.1.2
        ⟨⟨khCycleIdxOfPt cycs u.1.1.1, (hc.2.2.2.1 u.1.1.1 huB).1⟩, by
          rw [h_tag_pt u.1.1.1 huB]
          exact (Finset.mem_filter.mp u.2).2⟩
      refine ⟨q, ?_, ?_⟩
      · rintro ⟨idx, hidx_r⟩
        have hne := (hc.2.2.1 idx.val idx.isLt).1
        let hd := (cycs.getD idx.val []).headD 0
        have hhd_mem : hd ∈ cycs.getD idx.val [] := h_headD_mem _ 0 hne
        have hhd_B : hd ∈ B := ((hc.2.2.1 idx.val idx.isLt).2.2 hd hhd_mem).1
        let u := projPos Ma hMa hd hhd_B
        have hu_cls : cls u.1.1 = r := by
          rw [h_cls_proj Ma hMa (fun z => h_sub z _ (Or.inl rfl)) hd hhd_B]
          exact hidx_r
        have hu_orb : u ∈ orb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_cls⟩
        refine ⟨⟨u, hu_orb⟩, ?_⟩
        ext
        dsimp only [q]
        have hu_in_cyc : u.1.1 ∈ cycs.getD idx.val [] := by
          dsimp only [u, projPos, projPosVal]
          cases col hd
          · exact ((hc.2.2.1 idx.val idx.isLt).2.2 hd hhd_mem).2.1
          · exact hhd_mem
        exact (((hc.2.2.2.1 u.1.1 (List.mem_toFinset.mp u.1.2)).2.2 idx.val idx.isLt).mp hu_in_cyc).symm
      · intro x y
        rw [h_sameCycle_iff Ma Mb hMa hMb x.val y.val]
        constructor
        · intro hq
          exact congrArg (fun z => z.1.1) hq
        · intro hval
          ext
          exact hval

    obtain ⟨qα, hqα_surj, hqα_iff⟩ :=
      h_mk_q ML MM hML hMM (fun _ _ h => h.elim Or.inl (fun h2 => Or.inr (Or.inl h2)))
    obtain ⟨qβ, hqβ_surj, hqβ_iff⟩ :=
      h_mk_q MM MR hMM hMR (fun _ _ h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => Or.inr (Or.inr h2)))
    obtain ⟨qβα, hqβα_surj, hqβα_iff⟩ :=
      h_mk_q ML MR hML hMR (fun _ _ h => h.elim Or.inl (fun h2 => Or.inr (Or.inr h2)))
    have hqβα_iff' : ∀ x y : orb, qβα x = qβα y ↔ (β * α).SameCycle x.val y.val := by
      intro x y
      rw [h_ba_eq]
      exact hqβα_iff x y
    obtain ⟨g, hg⟩ := hMG.1 S
      { i : Fin cLM.length // tagLM i = r }
      { j : Fin cMR.length // tagMR j = r }
      { k : Fin cLR.length // tagLR k = r }
      α β orb qα qβ qβα h_orb_nonempty h_orb_α h_orb_β h_orb_conn
      hqα_surj hqα_iff hqβ_surj hqβ_iff hqβα_surj hqβα_iff'
    rw [h_orb_card] at hg
    exact ⟨g, hg⟩

  have h_card_filter_sum : ∀ {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
      (P : I₁ ⊕ I₂ → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        (Finset.univ.filter (fun x : I₁ => P (Sum.inl x))).card +
        (Finset.univ.filter (fun y : I₂ => P (Sum.inr y))).card := by
    intro I₁ I₂ _ _ _ _ P _
    rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]

  have h_card_fin_filter_range : ∀ (N : ℕ) (P : ℕ → Bool),
      (Finset.univ.filter (fun i : Fin N => P i.val = true)).card =
        ((List.range N).filter P).length := by
    intro N P
    have hnd : ((List.range N).filter P).Nodup := List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnd]
    apply Finset.card_bij (fun (i : Fin N) _ => i.val)
    · intro i hi
      rw [List.mem_toFinset, List.mem_filter, List.mem_range]
      exact ⟨i.isLt, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ heq
      exact Fin.ext heq
    · intro v hv
      rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hv
      exact ⟨⟨v, hv.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩, rfl⟩

  have h_sum_ite_one : ∀ {α : Type} (xs : List α) (P : α → Bool),
      (xs.map (fun x => if P x then 1 else 0)).sum = (xs.filter P).length := by
    intro α xs P
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases P x <;> simp [ih, Nat.add_comm]

  have h_filterMap_one : ∀ (xs : List ℕ) (P : ℕ → Bool),
      (xs.filterMap (fun i => if P i then some 1 else none)).sum = (xs.filter P).length := by
    intro xs P
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases P x <;> simp [ih, Nat.add_comm]

  have h_idxOf_getElem : ∀ (l : List ℕ) (hl : l.Nodup) (k : Fin l.length),
      l.idxOf (l[k.val]'k.isLt) = k.val := by
    intro l
    induction l with
    | nil => intro _ k; exact Fin.elim0 k
    | cons a as ih =>
        intro hl ⟨k, hk⟩
        rw [List.nodup_cons] at hl
        cases k with
        | zero => simp
        | succ k' =>
            have hk' : k' < as.length := Nat.lt_of_succ_lt_succ hk
            have hne : as[k'] ≠ a := fun heq => hl.1 (heq ▸ List.getElem_mem hk')
            simp only [List.getElem_cons_succ, List.idxOf_cons]
            have hbeq : (a == as[k']) = false := beq_false_of_ne hne.symm
            rw [hbeq]
            simp [ih hl.2 ⟨k', hk'⟩]

  have h_allOnes_eq_mask : ∀ (L : List ℕ), L.Nodup →
      khSumNatList (L.map (fun idx => 1 <<< idx)) = bitMask L.toFinset := by
    intro L hnd
    rw [h_sum_nat]
    have hmap : L.map (fun idx => 1 <<< idx) = L.map (fun idx => 2 ^ idx) :=
      List.map_congr_left (fun idx _ => h_shift_one idx)
    rw [hmap, ← List.sum_toFinset _ hnd]

  have hCP : ComposePolarSpec := by
    clear _hTF hStage4 ClosedPairPolarSpec
    intro B col hBip M0 M1 M2 hM0 hM1 hM2
    let c01 := khCyclesOfMatchings M0 M1
    let c12 := khCyclesOfMatchings M1 M2
    let c02 := khCyclesOfMatchings M0 M2
    obtain ⟨hB_pw, _, _, _, hM_spec, _, hCyc_spec⟩ := hMG.2 B col hBip
    by_cases hB_emp : B = []
    · subst hB_emp
      have hc01_len : c01.length = 0 := by
        have h := (hCyc_spec M0 M1 hM0 hM1).2.1
        dsimp only [c01]
        simp at h
        simp [h]
      have hc12_len : c12.length = 0 := by
        have h := (hCyc_spec M1 M2 hM1 hM2).2.1
        dsimp only [c12]
        simp at h
        simp [h]
      have hc02_len : c02.length = 0 := by
        have h := (hCyc_spec M0 M2 hM0 hM2).2.1
        dsimp only [c02]
        simp at h
        simp [h]
      have h_basis_nil : ∀ m01 m12 : ℕ, khComposeBasis M0 m01 M1 m12 M2 = [(0, 1)] := by
        intro m01 m12
        unfold khComposeBasis khEvalSurfaceComps
        dsimp only
        change (let nVerts := c01.length + c12.length; _) = [(0, 1)]
        rw [hc01_len, hc12_len]
        rfl
      refine ⟨?_, ?_⟩
      · intro m01 m12 p hp
        rw [h_basis_nil] at hp
        rcases List.mem_singleton.mp hp with rfl
        rw [hc02_len]
        decide
      · let S_emp : PolarSurface (Fin c01.length ⊕ (Fin c12.length ⊕ Fin c02.length)) :=
          { nComps := 0
            g := Fin.elim0
            d := Fin.elim0
            compOf := Sum.elim (fun i => Fin.elim0 (Fin.cast hc01_len i))
              (Sum.elim (fun j => Fin.elim0 (Fin.cast hc12_len j))
                (fun k => Fin.elim0 (Fin.cast hc02_len k)))
            pol := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true)) }
        let ptComp_emp : ([] : List ℕ).toFinset → Fin S_emp.nComps :=
          fun x => False.elim (by have hx := x.2; simp at hx)
        refine ⟨S_emp, ptComp_emp, fun r => Fin.elim0 r, rfl, fun r => Fin.elim0 r,
          fun x => False.elim (by have hx := x.2; simp at hx),
          fun i => Fin.elim0 (Fin.cast hc01_len i),
          fun j => Fin.elim0 (Fin.cast hc12_len j),
          fun k => Fin.elim0 (Fin.cast hc02_len k),
          fun r => Fin.elim0 r, ?_⟩
        intro m01 m12 m02 hm02
        rw [hc02_len] at hm02
        have hm02_0 : m02 = 0 := by change m02 < 1 at hm02; omega
        subst hm02_0
        rw [h_basis_nil]
        unfold evalPolarSurface
        have huniv : (Finset.univ : Finset (Fin S_emp.nComps)) = ∅ := rfl
        rw [huniv, Finset.prod_empty]
        norm_num
    · have hb_ex : ∃ b0, b0 ∈ B := by
        cases B with
        | nil => exact absurd rfl hB_emp
        | cons b0 _ => exact ⟨b0, List.mem_cons_self⟩
      obtain ⟨b_init, hb_init⟩ := hb_ex
      have hc01 := hCyc_spec M0 M1 hM0 hM1
      have hc12 := hCyc_spec M1 M2 hM1 hM2
      have hc02 := hCyc_spec M0 M2 hM0 hM2
      let n01 := c01.length
      let n12 := c12.length
      let n02 := c02.length
      let nVerts := n01 + n12
      let f01 := khCycleIdxOfPt c01
      let f12 := khCycleIdxOfPt c12
      let f02 := khCycleIdxOfPt c02
      let pairs1 : List (ℕ × ℕ) := M1.map (fun p => (f01 p.1, n01 + f12 p.1))
      let parent := M1.foldl (fun par (u, _) => khUfUnion par (f01 u) (n01 + f12 u)) (List.range nVerts)
      have h_par_eq : parent = pairs1.foldl (fun par e => khUfUnion par e.1 e.2) (List.range nVerts) := by
        dsimp only [parent, pairs1]
        rw [List.foldl_map]
      have h_pairs1_lt : ∀ e ∈ pairs1, e.1 < nVerts ∧ e.2 < nVerts := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        have hp1B : p.1 ∈ B := ((hM_spec M1 hM1).2.2.2.1 p hp).1
        have h1 : f01 p.1 < n01 := (hc01.2.2.2.1 p.1 hp1B).1
        have h2 : f12 p.1 < n12 := (hc12.2.2.2.1 p.1 hp1B).1
        exact ⟨by omega, by omega⟩
      have h_uf1 := hUF nVerts pairs1 h_pairs1_lt
      rw [← h_par_eq] at h_uf1
      let find (v : ℕ) : ℕ := khUfFindAux parent nVerts v
      let vRoot : List ℕ := (List.range nVerts).map find
      let roots : List ℕ := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
      have h_vRoot_getD : ∀ v < nVerts, ∀ d, vRoot.getD v d = find v := by
        intro v hv d
        rw [List.getD_eq_getElem?_getD]
        simp [vRoot, hv]
      have h_roots_nodup : roots.Nodup := List.Nodup.filter _ List.nodup_range
      have h_roots_mem : ∀ r, r ∈ roots ↔ r < nVerts ∧ find r = r := by
        intro r
        rw [List.mem_filter, List.mem_range]
        constructor
        · rintro ⟨hr, hbeq⟩
          rw [h_vRoot_getD r hr r] at hbeq
          exact ⟨hr, Nat.eq_of_beq_eq_true hbeq⟩
        · rintro ⟨hr, hfr⟩
          rw [h_vRoot_getD r hr r, hfr]
          exact ⟨hr, Nat.beq_refl r⟩
      have h_find_mem_roots : ∀ v < nVerts, find v ∈ roots := by
        intro v hv
        rw [h_roots_mem]
        exact ⟨(h_uf1 v hv).1, (h_uf1 v hv).2.1⟩

      have h_x_in_pairs1 : ∀ x ∈ B, (f01 x, n01 + f12 x) ∈ pairs1 := by
        intro x hx
        obtain ⟨idx, hidx, _⟩ := ((hM_spec M1 hM1).2.2.2.2 x hx).2.2.2.2
        let p := M1[idx.val]'idx.isLt
        have hp_mem : p ∈ M1 := List.getElem_mem idx.isLt
        have hp_spec := (hM_spec M1 hM1).2.2.2.1 p hp_mem
        rcases hidx with hp1 | hp2
        · exact List.mem_map.mpr ⟨p, hp_mem, by simp [p, hp1]⟩
        · have hx_part : khPartner M1 p.1 = x := hp2 ▸ hp_spec.2.2.2.2.1
          have hf01_eq : f01 p.1 = f01 x :=
            (hc01.2.2.2.2 p.1 hp_spec.1 x hx).mpr (Relation.EqvGen.rel _ _ (Or.inr hx_part))
          have hf12_eq : f12 p.1 = f12 x :=
            (hc12.2.2.2.2 p.1 hp_spec.1 x hx).mpr (Relation.EqvGen.rel _ _ (Or.inl hx_part))
          exact List.mem_map.mpr ⟨p, hp_mem, by rw [hf01_eq, hf12_eq]⟩

      have h_find_bridge : ∀ x ∈ B, find (f01 x) = find (n01 + f12 x) := by
        intro x hx
        have h1 : f01 x < nVerts := Nat.lt_of_lt_of_le (hc01.2.2.2.1 x hx).1 (Nat.le_add_right _ _)
        have h2 : n01 + f12 x < nVerts := Nat.add_lt_add_left (hc12.2.2.2.1 x hx).1 n01
        exact ((h_uf1 (f01 x) h1).2.2 (n01 + f12 x) h2).mpr
          (Relation.EqvGen.rel _ _ (h_x_in_pairs1 x hx))

      let R012 := fun u v : ℕ => khPartner M0 u = v ∨ khPartner M1 u = v ∨ khPartner M2 u = v
      let repPt1 (v : ℕ) : ℕ :=
        if v < n01 then (c01.getD v []).headD 0 else (c12.getD (v - n01) []).headD 0
      have h_repPt1_spec : ∀ v < nVerts, repPt1 v ∈ B ∧ find (f01 (repPt1 v)) = find v := by
        intro v hv
        dsimp only [repPt1]
        split_ifs with hv01
        · have hne := (hc01.2.2.1 v hv01).1
          have hmem := h_headD_mem _ 0 hne
          have hB := ((hc01.2.2.1 v hv01).2.2 _ hmem).1
          have hidx : v = f01 ((c01.getD v []).headD 0) := ((hc01.2.2.2.1 _ hB).2.2 v hv01).mp hmem
          exact ⟨hB, by rw [← hidx]⟩
        · have hj : v - n01 < n12 := by omega
          have hne := (hc12.2.2.1 (v - n01) hj).1
          have hmem := h_headD_mem _ 0 hne
          have hB := ((hc12.2.2.1 (v - n01) hj).2.2 _ hmem).1
          have hidx : v - n01 = f12 ((c12.getD (v - n01) []).headD 0) :=
            ((hc12.2.2.2.1 _ hB).2.2 (v - n01) hj).mp hmem
          refine ⟨hB, ?_⟩
          rw [h_find_bridge _ hB, ← hidx]
          congr 1
          omega

      have h_cls_iff : ∀ x ∈ B, ∀ y ∈ B, find (f01 x) = find (f01 y) ↔ Relation.EqvGen R012 x y := by
        intro x hx y hy
        constructor
        · intro hfeq
          have hx_lt : f01 x < nVerts := Nat.lt_of_lt_of_le (hc01.2.2.2.1 x hx).1 (Nat.le_add_right _ _)
          have hy_lt : f01 y < nVerts := Nat.lt_of_lt_of_le (hc01.2.2.2.1 y hy).1 (Nat.le_add_right _ _)
          have heqv_p := ((h_uf1 (f01 x) hx_lt).2.2 (f01 y) hy_lt).mp hfeq
          have h_lift01 : ∀ a b, Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v) a b →
              Relation.EqvGen R012 a b := by
            intro a b h
            induction h with
            | rel u v hr => exact Relation.EqvGen.rel _ _ (hr.elim Or.inl (fun h1 => Or.inr (Or.inl h1)))
            | refl _ => exact Relation.EqvGen.refl _
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
          have h_lift12 : ∀ a b, Relation.EqvGen (fun u v => khPartner M1 u = v ∨ khPartner M2 u = v) a b →
              Relation.EqvGen R012 a b := by
            intro a b h
            induction h with
            | rel u v hr => exact Relation.EqvGen.rel _ _ (hr.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => Or.inr (Or.inr h2)))
            | refl _ => exact Relation.EqvGen.refl _
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
          have h_pairs_to_R012 : ∀ u v : ℕ, Relation.EqvGen (fun a b => (a, b) ∈ pairs1) u v →
              Relation.EqvGen R012 (repPt1 u) (repPt1 v) := by
            intro u v huv
            induction huv with
            | rel a b hab =>
                obtain ⟨p, hp, heq_ab⟩ := List.mem_map.mp hab
                rcases Prod.mk.inj heq_ab with ⟨rfl, rfl⟩
                have hp1B : p.1 ∈ B := ((hM_spec M1 hM1).2.2.2.1 p hp).1
                have ha_lt : f01 p.1 < n01 := (hc01.2.2.2.1 p.1 hp1B).1
                have hb_lt : f12 p.1 < n12 := (hc12.2.2.2.1 p.1 hp1B).1
                have hrep_a : repPt1 (f01 p.1) = (c01.getD (f01 p.1) []).headD 0 := if_pos ha_lt
                have hrep_b : repPt1 (n01 + f12 p.1) = (c12.getD (f12 p.1) []).headD 0 := by
                  dsimp only [repPt1]
                  rw [if_neg (by omega), Nat.add_sub_cancel_left]
                have hmem_a := h_headD_mem _ 0 (hc01.2.2.1 (f01 p.1) ha_lt).1
                have hB_a := ((hc01.2.2.1 (f01 p.1) ha_lt).2.2 _ hmem_a).1
                have hf01_a : f01 (repPt1 (f01 p.1)) = f01 p.1 := by
                  rw [hrep_a]
                  exact (((hc01.2.2.2.1 _ hB_a).2.2 (f01 p.1) ha_lt).mp hmem_a).symm
                have hmem_b := h_headD_mem _ 0 (hc12.2.2.1 (f12 p.1) hb_lt).1
                have hB_b := ((hc12.2.2.1 (f12 p.1) hb_lt).2.2 _ hmem_b).1
                have hf12_b : f12 (repPt1 (n01 + f12 p.1)) = f12 p.1 := by
                  rw [hrep_b]
                  exact (((hc12.2.2.2.1 _ hB_b).2.2 (f12 p.1) hb_lt).mp hmem_b).symm
                have hr1 : Relation.EqvGen R012 (repPt1 (f01 p.1)) p.1 :=
                  h_lift01 _ _ ((hc01.2.2.2.2 _ (hrep_a ▸ hB_a) p.1 hp1B).mp hf01_a)
                have hr2 : Relation.EqvGen R012 p.1 (repPt1 (n01 + f12 p.1)) :=
                  h_lift12 _ _ ((hc12.2.2.2.2 p.1 hp1B _ (hrep_b ▸ hB_b)).mp hf12_b.symm)
                exact Relation.EqvGen.trans _ _ _ hr1 hr2
            | refl _ => exact Relation.EqvGen.refl _
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
          have hmid := h_pairs_to_R012 (f01 x) (f01 y) heqv_p
          have h_end : ∀ z ∈ B, Relation.EqvGen R012 z (repPt1 (f01 z)) := by
            intro z hz
            have hz_lt : f01 z < n01 := (hc01.2.2.2.1 z hz).1
            have hrep_z : repPt1 (f01 z) = (c01.getD (f01 z) []).headD 0 := if_pos hz_lt
            have hmem_z := h_headD_mem _ 0 (hc01.2.2.1 (f01 z) hz_lt).1
            have hB_z := ((hc01.2.2.1 (f01 z) hz_lt).2.2 _ hmem_z).1
            have hf01_z : f01 z = f01 (repPt1 (f01 z)) := by
              rw [hrep_z]
              exact ((hc01.2.2.2.1 _ hB_z).2.2 (f01 z) hz_lt).mp hmem_z
            exact h_lift01 _ _ ((hc01.2.2.2.2 z hz _ (hrep_z ▸ hB_z)).mp hf01_z)
          exact Relation.EqvGen.trans _ _ _ (h_end x hx)
            (Relation.EqvGen.trans _ _ _ hmid (Relation.EqvGen.symm _ _ (h_end y hy)))
        · intro hR
          have h_fwd : ∀ a b : ℕ, Relation.EqvGen R012 a b →
              (a ∈ B ↔ b ∈ B) ∧ (a ∈ B → find (f01 a) = find (f01 b)) := by
            intro a b hab
            induction hab with
            | rel u v hr =>
                rcases hr with rfl | rfl | rfl
                · refine ⟨(h_partner_global B col M0 hBip hM0 u).2.1.symm, fun hu => ?_⟩
                  have hv : khPartner M0 u ∈ B := ((hM_spec M0 hM0).2.2.2.2 u hu).1
                  have heq : f01 u = f01 (khPartner M0 u) :=
                    (hc01.2.2.2.2 u hu _ hv).mpr (Relation.EqvGen.rel _ _ (Or.inl rfl))
                  rw [heq]
                · refine ⟨(h_partner_global B col M1 hBip hM1 u).2.1.symm, fun hu => ?_⟩
                  have hv : khPartner M1 u ∈ B := ((hM_spec M1 hM1).2.2.2.2 u hu).1
                  have heq : f01 u = f01 (khPartner M1 u) :=
                    (hc01.2.2.2.2 u hu _ hv).mpr (Relation.EqvGen.rel _ _ (Or.inr rfl))
                  rw [heq]
                · refine ⟨(h_partner_global B col M2 hBip hM2 u).2.1.symm, fun hu => ?_⟩
                  have hv : khPartner M2 u ∈ B := ((hM_spec M2 hM2).2.2.2.2 u hu).1
                  have heq : f12 u = f12 (khPartner M2 u) :=
                    (hc12.2.2.2.2 u hu _ hv).mpr (Relation.EqvGen.rel _ _ (Or.inr rfl))
                  rw [h_find_bridge u hu, h_find_bridge _ hv, heq]
            | refl _ => exact ⟨Iff.rfl, fun _ => rfl⟩
            | symm _ _ _ ih => exact ⟨ih.1.symm, fun hb => (ih.2 (ih.1.mpr hb)).symm⟩
            | trans _ _ _ _ _ ih1 ih2 =>
                exact ⟨ih1.1.trans ih2.1, fun ha => (ih1.2 ha).trans (ih2.2 (ih1.1.mp ha))⟩
          exact (h_fwd x y hR).2 hx

      let edges := M1.map (fun (u, _) => f01 u)
      let outRoots := c02.map (fun cyc => f01 (cyc.headD 0))
      have h_outRoots_len : outRoots.length = n02 := List.length_map _
      have h_outRoots_getD : ∀ k < n02, outRoots.getD k 0 = f01 ((c02.getD k []).headD 0) ∧
          outRoots.getD k 0 < nVerts := by
        intro k hk
        have hne := (hc02.2.2.1 k hk).1
        have hmem := h_headD_mem _ 0 hne
        have hB := ((hc02.2.2.1 k hk).2.2 _ hmem).1
        have hlt : f01 ((c02.getD k []).headD 0) < nVerts :=
          Nat.lt_of_lt_of_le (hc01.2.2.2.1 _ hB).1 (Nat.le_add_right _ _)
        have hgd : outRoots.getD k 0 = f01 ((c02.getD k []).headD 0) := by
          have hk' : k < c02.length := hk
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          dsimp only [outRoots]
          rw [List.getElem?_map, List.getElem?_eq_getElem hk']
          rfl
        exact ⟨hgd, hgd ▸ hlt⟩

      let Bpos : Finset B.toFinset := Finset.univ.filter (fun x : B.toFinset => col x.val = true)
      have h_eCnt_eq : ∀ r : ℕ,
          (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length =
            (Bpos.filter (fun x => find (f01 x.val) = r)).card := by
        intro r
        dsimp only [edges]
        have hM1_nd : M1.Nodup := (hM_spec M1 hM1).1
        have h_filt_nd : (M1.filter (fun p => Nat.beq (vRoot.getD (f01 p.1) 0) r)).Nodup :=
          hM1_nd.filter _
        rw [List.filter_map, List.length_map]
        change (M1.filter (fun p => Nat.beq (vRoot.getD (f01 p.1) 0) r)).length = _
        rw [← List.toFinset_card_of_nodup h_filt_nd]
        let endPos (p : ℕ × ℕ) : ℕ := if col p.1 then p.1 else p.2
        have h_endPos_spec : ∀ p ∈ M1, endPos p ∈ B ∧ col (endPos p) = true ∧
            find (f01 (endPos p)) = find (f01 p.1) := by
          intro p hp
          obtain ⟨hp1B, hp2B, _, hcol_ne, hp_part, _⟩ := (hM_spec M1 hM1).2.2.2.1 p hp
          dsimp only [endPos]
          cases hcp1 : col p.1
          · have hcp2 : col p.2 = true := by
              cases h2 : col p.2
              · rw [hcp1, h2] at hcol_ne; exact absurd rfl hcol_ne
              · rfl
            have hf_eq : f01 p.2 = f01 p.1 :=
              (hc01.2.2.2.2 p.2 hp2B p.1 hp1B).mpr (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr hp_part)))
            simp [hp2B, hcp2, hf_eq]
          · simp [hp1B, hcp1]
        apply Finset.card_bij (fun p hp =>
          have hpM1 : p ∈ M1 := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
          ⟨endPos p, List.mem_toFinset.mpr (h_endPos_spec p hpM1).1⟩)
        · intro p hp
          obtain ⟨hpM1, hbeq⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
          have hp1B : p.1 ∈ B := ((hM_spec M1 hM1).2.2.2.1 p hpM1).1
          have hlt : f01 p.1 < nVerts := Nat.lt_of_lt_of_le (hc01.2.2.2.1 p.1 hp1B).1 (Nat.le_add_right _ _)
          rw [h_vRoot_getD _ hlt 0] at hbeq
          have hfr : find (f01 p.1) = r := Nat.eq_of_beq_eq_true hbeq
          obtain ⟨_, hcol_t, hf_end⟩ := h_endPos_spec p hpM1
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_t⟩, hf_end.trans hfr⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have hp1_in : p₁ ∈ M1 := (List.mem_filter.mp (List.mem_toFinset.mp hp₁)).1
          have hp2_in : p₂ ∈ M1 := (List.mem_filter.mp (List.mem_toFinset.mp hp₂)).1
          obtain ⟨i₁, hi₁_lt, rfl⟩ := List.getElem_of_mem hp1_in
          obtain ⟨i₂, hi₂_lt, rfl⟩ := List.getElem_of_mem hp2_in
          have hval_eq : endPos M1[i₁] = endPos M1[i₂] := congrArg Subtype.val heq
          let x := endPos M1[i₁]
          have hxB : x ∈ B := (h_endPos_spec M1[i₁] hp1_in).1
          obtain ⟨idx, _, huniq⟩ := ((hM_spec M1 hM1).2.2.2.2 x hxB).2.2.2.2
          have h1_end : M1[i₁].1 = x ∨ M1[i₁].2 = x := by
            dsimp only [x, endPos]; cases col M1[i₁].1 <;> simp
          have h2_end : M1[i₂].1 = x ∨ M1[i₂].2 = x := by
            dsimp only [x]; rw [hval_eq]; dsimp only [endPos]; cases col M1[i₂].1 <;> simp
          have eq1 : (⟨i₁, hi₁_lt⟩ : Fin M1.length) = idx := huniq ⟨i₁, hi₁_lt⟩ h1_end
          have eq2 : (⟨i₂, hi₂_lt⟩ : Fin M1.length) = idx := huniq ⟨i₂, hi₂_lt⟩ h2_end
          have hi_eq : i₁ = i₂ := congrArg Fin.val (eq1.trans eq2.symm)
          subst hi_eq
          rfl
        · intro x hx
          obtain ⟨hxBpos, hfr⟩ := Finset.mem_filter.mp hx
          have hxB : x.val ∈ B := List.mem_toFinset.mp x.property
          have hcx : col x.val = true := (Finset.mem_filter.mp hxBpos).2
          obtain ⟨idx, hidx, _⟩ := ((hM_spec M1 hM1).2.2.2.2 x.val hxB).2.2.2.2
          let p := M1[idx.val]'idx.isLt
          have hp_mem : p ∈ M1 := List.getElem_mem idx.isLt
          obtain ⟨hp1B, _, _, hcol_ne, _⟩ := (hM_spec M1 hM1).2.2.2.1 p hp_mem
          have hend_x : endPos p = x.val := by
            rcases hidx with hp1 | hp2
            · dsimp only [endPos]; rw [hp1, hcx]; simp
            · have hcp1 : col p.1 = false := by
                cases h0 : col p.1
                · rfl
                · rw [hp2, hcx, h0] at hcol_ne; exact absurd rfl hcol_ne
              dsimp only [endPos]; rw [hcp1]; exact hp2
          have hlt : f01 p.1 < nVerts := Nat.lt_of_lt_of_le (hc01.2.2.2.1 p.1 hp1B).1 (Nat.le_add_right _ _)
          have hfr_p : find (f01 p.1) = r := by
            have := (h_endPos_spec p hp_mem).2.2
            rw [hend_x] at this
            exact this.symm.trans hfr
          have hp_filt : p ∈ (M1.filter (fun q => Nat.beq (vRoot.getD (f01 q.1) 0) r)).toFinset := by
            rw [List.mem_toFinset, List.mem_filter]
            refine ⟨hp_mem, ?_⟩
            rw [h_vRoot_getD _ hlt 0, hfr_p]
            exact Nat.beq_refl r
          exact ⟨p, hp_filt, Subtype.ext hend_x⟩

      let vCntOf (r : ℕ) : ℕ := ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
      let eCntOf (r : ℕ) : ℕ := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
      let outIdxsOf (r : ℕ) : List ℕ :=
        (List.range outRoots.length).filter (fun idx => Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)
      let kOutOf (r : ℕ) : ℕ := (outIdxsOf r).length

      have h_vCnt_split : ∀ r : ℕ,
          vCntOf r =
            (Finset.univ.filter (fun i : Fin n01 => find i.val = r)).card +
            (Finset.univ.filter (fun j : Fin n12 => find (n01 + j.val) = r)).card := by
        intro r
        dsimp only [vCntOf, nVerts]
        rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
        have h1 : (Finset.univ.filter (fun i : Fin n01 => find i.val = r)).card =
            ((List.range n01).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length := by
          rw [← h_card_fin_filter_range]
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [h_vRoot_getD i.val (by omega) 0, Nat.beq_eq]
        have h2 : (Finset.univ.filter (fun j : Fin n12 => find (n01 + j.val) = r)).card =
            ((List.range n12).filter ((fun v => Nat.beq (vRoot.getD v 0) r) ∘ fun x => n01 + x)).length := by
          rw [← h_card_fin_filter_range]
          congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
          rw [h_vRoot_getD (n01 + j.val) (by omega) 0, Nat.beq_eq]
        rw [h1, h2]

      have h_kOut_card : ∀ r : ℕ,
          kOutOf r = (Finset.univ.filter (fun k : Fin n02 => find (outRoots.getD k.val 0) = r)).card := by
        intro r
        dsimp only [kOutOf, outIdxsOf]
        rw [h_outRoots_len, ← h_card_fin_filter_range]
        congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [h_vRoot_getD _ (h_outRoots_getD k.val k.isLt).2 0, Nat.beq_eq]

      have h_comp_genus : ∀ r ∈ roots,
          ∃ g : ℕ, vCntOf r + kOutOf r + 2 * g = eCntOf r + 2 := by
        intro r hr
        obtain ⟨hr_lt, hfr⟩ := (h_roots_mem r).mp hr
        obtain ⟨hrepB, hrep_f⟩ := h_repPt1_spec r hr_lt
        have hex_B : ∃ x0 ∈ B, find (f01 x0) = r := ⟨repPt1 r, hrepB, hrep_f.trans hfr⟩
        obtain ⟨g, hg⟩ := h_three_genus B col hBip M0 M1 M2 hM0 hM1 hM2 (fun x => find (f01 x)) r hex_B h_cls_iff
        have hc_α : Fintype.card { i : Fin n01 // find (f01 ((c01.getD i.val []).headD 0)) = r } =
            (Finset.univ.filter (fun i : Fin n01 => find i.val = r)).card := by
          rw [Fintype.card_subtype]
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hmem := h_headD_mem _ 0 (hc01.2.2.1 i.val i.isLt).1
          have hB := ((hc01.2.2.1 i.val i.isLt).2.2 _ hmem).1
          have hidx : i.val = f01 ((c01.getD i.val []).headD 0) := ((hc01.2.2.2.1 _ hB).2.2 i.val i.isLt).mp hmem
          rw [← hidx]
        have hc_β : Fintype.card { j : Fin n12 // find (f01 ((c12.getD j.val []).headD 0)) = r } =
            (Finset.univ.filter (fun j : Fin n12 => find (n01 + j.val) = r)).card := by
          rw [Fintype.card_subtype]
          congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hmem := h_headD_mem _ 0 (hc12.2.2.1 j.val j.isLt).1
          have hB := ((hc12.2.2.1 j.val j.isLt).2.2 _ hmem).1
          have hidx : j.val = f12 ((c12.getD j.val []).headD 0) := ((hc12.2.2.2.1 _ hB).2.2 j.val j.isLt).mp hmem
          rw [h_find_bridge _ hB, ← hidx]
        have hc_βα : Fintype.card { k : Fin n02 // find (f01 ((c02.getD k.val []).headD 0)) = r } =
            (Finset.univ.filter (fun k : Fin n02 => find (outRoots.getD k.val 0) = r)).card := by
          rw [Fintype.card_subtype]
          congr 1; ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(h_outRoots_getD k.val k.isLt).1]
        rw [hc_α, hc_β, hc_βα, ← h_vCnt_split r, ← h_kOut_card r, ← h_eCnt_eq r] at hg
        exact ⟨g, hg⟩

      let compIdx (v : ℕ) (hv : v < nVerts) : Fin roots.length :=
        ⟨roots.idxOf (find v), List.idxOf_lt_length_of_mem (h_find_mem_roots v hv)⟩
      have h_roots_compIdx : ∀ (v : ℕ) (hv : v < nVerts),
          roots[(compIdx v hv).val]'(compIdx v hv).isLt = find v :=
        fun v hv => List.getElem_idxOf (compIdx v hv).isLt
      have h_compIdx_eq_iff : ∀ (u : ℕ) (hu : u < nVerts) (v : ℕ) (hv : v < nVerts),
          compIdx u hu = compIdx v hv ↔ find u = find v := by
        intro u hu v hv
        constructor
        · intro heq
          have h1 := h_roots_compIdx u hu
          have h2 := h_roots_compIdx v hv
          rw [heq] at h1
          exact h1.symm.trans h2
        · intro hfeq
          ext
          dsimp only [compIdx]
          rw [hfeq]

      let gOfRoot (r : ℕ) : ℕ := ((2 + eCntOf r) - (kOutOf r + vCntOf r)) >>> 1
      let S_comp : PolarSurface (Fin n01 ⊕ (Fin n12 ⊕ Fin n02)) :=
        { nComps := roots.length
          g := fun idx => gOfRoot (roots[idx.val]'idx.isLt)
          d := fun _ => 0
          compOf := Sum.elim
            (fun i => compIdx i.val (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)))
            (Sum.elim
              (fun j => compIdx (n01 + j.val) (Nat.add_lt_add_left j.isLt n01))
              (fun k => compIdx (outRoots.getD k.val 0) (h_outRoots_getD k.val k.isLt).2))
          pol := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true)) }
      let ptComp : B.toFinset → Fin S_comp.nComps := fun x =>
        compIdx (f01 x.val) (Nat.lt_of_lt_of_le (hc01.2.2.2.1 x.val (List.mem_toFinset.mp x.2)).1 (Nat.le_add_right _ _))

      have h_ptComp_surj : Function.Surjective ptComp := by
        intro idx
        let r := roots[idx.val]'idx.isLt
        have hr_mem : r ∈ roots := List.getElem_mem idx.isLt
        obtain ⟨hr_lt, hfr⟩ := (h_roots_mem r).mp hr_mem
        obtain ⟨hrepB, hrep_f⟩ := h_repPt1_spec r hr_lt
        refine ⟨⟨repPt1 r, List.mem_toFinset.mpr hrepB⟩, ?_⟩
        ext
        dsimp only [ptComp, compIdx]
        rw [hrep_f, hfr]
        exact h_idxOf_getElem roots h_roots_nodup idx

      have h_ptComp_iff : ∀ x y : B.toFinset, ptComp x = ptComp y ↔ Relation.EqvGen R012 x.val y.val := by
        intro x y
        have hxu : f01 x.val < nVerts :=
          Nat.lt_of_lt_of_le (hc01.2.2.2.1 x.val (List.mem_toFinset.mp x.2)).1 (Nat.le_add_right _ _)
        have hyv : f01 y.val < nVerts :=
          Nat.lt_of_lt_of_le (hc01.2.2.2.1 y.val (List.mem_toFinset.mp y.2)).1 (Nat.le_add_right _ _)
        exact (h_compIdx_eq_iff (f01 x.val) hxu (f01 y.val) hyv).trans
          (h_cls_iff x.val (List.mem_toFinset.mp x.2) y.val (List.mem_toFinset.mp y.2))

      have h_comp_c01 : ∀ (i : Fin n01) (x : B.toFinset),
          x.val ∈ c01.getD i.val [] → S_comp.compOf (Sum.inl i) = ptComp x := by
        intro i x hx_mem
        have hxB : x.val ∈ B := List.mem_toFinset.mp x.2
        have hi_eq : i.val = f01 x.val := ((hc01.2.2.2.1 x.val hxB).2.2 i.val i.isLt).mp hx_mem
        ext
        simp only [S_comp, ptComp, compIdx, Sum.elim_inl, hi_eq]

      have h_comp_c12 : ∀ (j : Fin n12) (x : B.toFinset),
          x.val ∈ c12.getD j.val [] → S_comp.compOf (Sum.inr (Sum.inl j)) = ptComp x := by
        intro j x hx_mem
        have hxB : x.val ∈ B := List.mem_toFinset.mp x.2
        have hj_eq : j.val = f12 x.val := ((hc12.2.2.2.1 x.val hxB).2.2 j.val j.isLt).mp hx_mem
        ext
        simp only [S_comp, ptComp, compIdx, Sum.elim_inr, Sum.elim_inl]
        rw [hj_eq, ← h_find_bridge x.val hxB]

      have h_comp_c02 : ∀ (k : Fin n02) (x : B.toFinset),
          x.val ∈ c02.getD k.val [] → S_comp.compOf (Sum.inr (Sum.inr k)) = ptComp x := by
        intro k x hx_mem
        have hxB : x.val ∈ B := List.mem_toFinset.mp x.2
        have hk_eq : k.val = f02 x.val := ((hc02.2.2.2.1 x.val hxB).2.2 k.val k.isLt).mp hx_mem
        have hhd_mem := h_headD_mem _ 0 (hc02.2.2.1 k.val k.isLt).1
        have hhd_B := ((hc02.2.2.1 k.val k.isLt).2.2 _ hhd_mem).1
        have hk_hd : k.val = f02 ((c02.getD k.val []).headD 0) :=
          ((hc02.2.2.2.1 _ hhd_B).2.2 k.val k.isLt).mp hhd_mem
        have heq02 : Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M2 u = v)
            ((c02.getD k.val []).headD 0) x.val :=
          (hc02.2.2.2.2 _ hhd_B x.val hxB).mp (hk_hd.symm.trans hk_eq)
        have h_lift02 : ∀ a b, Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M2 u = v) a b →
            Relation.EqvGen R012 a b := by
          intro a b h
          induction h with
          | rel u v hr => exact Relation.EqvGen.rel _ _ (hr.elim Or.inl (fun h2 => Or.inr (Or.inr h2)))
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        ext
        simp only [S_comp, ptComp, compIdx, Sum.elim_inr]
        rw [(h_outRoots_getD k.val k.isLt).1, (h_cls_iff _ hhd_B x.val hxB).mpr (h_lift02 _ _ heq02)]

      have h_chi_S : ∀ idx : Fin S_comp.nComps,
          polarChiPunc S_comp idx =
            - ((Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ ptComp x = idx)).card : ℤ) := by
        intro idx
        let r := roots[idx.val]'idx.isLt
        have hr_mem : r ∈ roots := List.getElem_mem idx.isLt
        obtain ⟨hr_lt, hfr⟩ := (h_roots_mem r).mp hr_mem
        obtain ⟨g, hg⟩ := h_comp_genus r hr_mem
        have h_twoG_eq : (2 + eCntOf r) - (kOutOf r + vCntOf r) = 2 * g := by omega
        have h_g_eq : S_comp.g idx = g := by
          dsimp only [S_comp, gOfRoot]
          change ((2 + eCntOf r) - (kOutOf r + vCntOf r)) >>> 1 = g
          rw [h_twoG_eq, Nat.shiftRight_eq_div_pow]
          omega
        have h_comp_iff_r : ∀ (v : ℕ) (hv : v < nVerts), compIdx v hv = idx ↔ find v = r := by
          intro v hv
          constructor
          · intro heq
            have := h_roots_compIdx v hv
            rw [heq] at this
            exact this.symm
          · intro hfv
            ext
            dsimp only [compIdx]
            rw [hfv]
            exact h_idxOf_getElem roots h_roots_nodup idx
        unfold polarChiPunc
        rw [h_card_filter_sum, h_card_filter_sum, h_g_eq]
        have hc1 : (Finset.univ.filter (fun x : Fin n01 => S_comp.compOf (Sum.inl x) = idx)).card =
            (Finset.univ.filter (fun x : Fin n01 => find x.val = r)).card := by
          congr 1; ext x; simp [S_comp, h_comp_iff_r _ _]
        have hc2 : (Finset.univ.filter (fun x : Fin n12 => S_comp.compOf (Sum.inr (Sum.inl x)) = idx)).card =
            (Finset.univ.filter (fun x : Fin n12 => find (n01 + x.val) = r)).card := by
          congr 1; ext x; simp [S_comp, h_comp_iff_r _ _]
        have hc3 : (Finset.univ.filter (fun x : Fin n02 => S_comp.compOf (Sum.inr (Sum.inr x)) = idx)).card =
            (Finset.univ.filter (fun x : Fin n02 => find (outRoots.getD x.val 0) = r)).card := by
          congr 1; ext x; simp [S_comp, h_comp_iff_r _ _]
        rw [hc1, hc2, hc3, ← add_assoc, ← h_vCnt_split r, ← h_kOut_card r]
        have h_bpos_eq : (Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ ptComp x = idx)).card =
            eCntOf r := by
          dsimp only [eCntOf]
          rw [h_eCnt_eq r]
          congr 1; ext x
          simp only [Bpos, Finset.mem_filter, Finset.mem_univ, true_and, ptComp]
          exact and_congr_right' (h_comp_iff_r _
            (Nat.lt_of_lt_of_le (hc01.2.2.2.1 x.val (List.mem_toFinset.mp x.2)).1 (Nat.le_add_right _ _)))
        rw [h_bpos_eq]
        omega

      let evalNatLc (L : List (ℕ × ℕ)) (m : ℕ) : ℚ :=
        ((L.filter (fun p => Nat.beq p.1 m)).map (fun p => (p.2 : ℚ))).sum
      have h_eval_append : ∀ L₁ L₂ m, evalNatLc (L₁ ++ L₂) m = evalNatLc L₁ m + evalNatLc L₂ m := by
        intro L₁ L₂ m
        simp [evalNatLc, List.filter_append, List.map_append, List.sum_append]
      have h_eval_flatMap : ∀ {α : Type} (xs : List α) (F : α → List (ℕ × ℕ)) (m : ℕ),
          evalNatLc (xs.flatMap F) m = (xs.map (fun x => evalNatLc (F x) m)).sum := by
        intro α xs F m
        induction xs with
        | nil => simp [evalNatLc]
        | cons x xs ih => simp [List.flatMap_cons, h_eval_append, ih]

      have h_shift_eval : ∀ (res : List (ℕ × ℕ)) (U_prev O_r s_r T_prev T_r : Finset ℕ) (wt : ℕ),
          Disjoint U_prev O_r →
          (∀ p ∈ res, ∃ s ⊆ U_prev, p.1 = bitMask s) →
          s_r ⊆ O_r → T_prev ⊆ U_prev → T_r ⊆ O_r →
          evalNatLc (res.map (fun (m, c) => (m + bitMask s_r, c * wt))) (bitMask (T_prev ∪ T_r)) =
            if s_r = T_r then evalNatLc res (bitMask T_prev) * (wt : ℚ) else 0 := by
        intro res U_prev O_r s_r T_prev T_r wt hdisj hres hsr hTp hTr
        have h_union_eq_iff : ∀ s ⊆ U_prev,
            s ∪ s_r = T_prev ∪ T_r ↔ s = T_prev ∧ s_r = T_r := by
          intro s hs
          constructor
          · intro heq
            constructor
            · ext x
              constructor
              · intro hxs
                have hxU : x ∈ U_prev := hs hxs
                have hx_rhs : x ∈ T_prev ∪ T_r := heq ▸ Finset.mem_union_left _ hxs
                rcases Finset.mem_union.mp hx_rhs with hxTp | hxTr
                · exact hxTp
                · exact absurd (hTr hxTr) (Finset.disjoint_left.mp hdisj hxU)
              · intro hxTp
                have hxU : x ∈ U_prev := hTp hxTp
                have hx_lhs : x ∈ s ∪ s_r := heq.symm ▸ Finset.mem_union_left _ hxTp
                rcases Finset.mem_union.mp hx_lhs with hxs | hxsr
                · exact hxs
                · exact absurd (hsr hxsr) (Finset.disjoint_left.mp hdisj hxU)
            · ext x
              constructor
              · intro hxsr
                have hxO : x ∈ O_r := hsr hxsr
                have hx_rhs : x ∈ T_prev ∪ T_r := heq ▸ Finset.mem_union_right _ hxsr
                rcases Finset.mem_union.mp hx_rhs with hxTp | hxTr
                · exact absurd hxO (Finset.disjoint_left.mp hdisj (hTp hxTp))
                · exact hxTr
              · intro hxTr
                have hxO : x ∈ O_r := hTr hxTr
                have hx_lhs : x ∈ s ∪ s_r := heq.symm ▸ Finset.mem_union_right _ hxTr
                rcases Finset.mem_union.mp hx_lhs with hxs | hxsr
                · exact absurd hxO (Finset.disjoint_left.mp hdisj (hs hxs))
                · exact hxsr
          · rintro ⟨rfl, rfl⟩; rfl
        have h_pred_iff : ∀ p ∈ res,
            Nat.beq (p.1 + bitMask s_r) (bitMask (T_prev ∪ T_r)) =
              (Nat.beq p.1 (bitMask T_prev) && decide (s_r = T_r)) := by
          intro p hp
          obtain ⟨s, hs, hp1⟩ := hres p hp
          have hdisj_s : Disjoint s s_r := Finset.disjoint_of_subset_left hs (Finset.disjoint_of_subset_right hsr hdisj)
          rw [hp1, ← h_mask_union s s_r hdisj_s]
          by_cases heq1 : bitMask (s ∪ s_r) = bitMask (T_prev ∪ T_r)
          · have ⟨hs_eq, hsr_eq⟩ := (h_union_eq_iff s hs).mp ((h_mask_inj _ _).mp heq1)
            subst hs_eq; subst hsr_eq
            simp
          · have hne_union : s ∪ s_r ≠ T_prev ∪ T_r := fun h => heq1 (congrArg bitMask h)
            have hbeq_f : Nat.beq (bitMask (s ∪ s_r)) (bitMask (T_prev ∪ T_r)) = false :=
              Bool.eq_false_iff.mpr (fun h => heq1 (Nat.eq_of_beq_eq_true h))
            rw [hbeq_f]
            symm
            rw [Bool.and_eq_false_iff]
            by_cases hsr_eq : s_r = T_r
            · left
              apply Bool.eq_false_iff.mpr
              intro hs_m
              exact hne_union ((h_union_eq_iff s hs).mpr ⟨(h_mask_inj _ _).mp (Nat.eq_of_beq_eq_true hs_m), hsr_eq⟩)
            · right; simp [hsr_eq]
        dsimp only [evalNatLc]
        rw [List.filter_map]
        have h_fcongr : res.filter ((fun p => Nat.beq p.1 (bitMask (T_prev ∪ T_r))) ∘ fun (m, c) => (m + bitMask s_r, c * wt)) =
            res.filter (fun p => Nat.beq p.1 (bitMask T_prev) && decide (s_r = T_r)) :=
          List.filter_congr (fun p hp => h_pred_iff p hp)
        rw [h_fcongr]
        split_ifs with hsr_eq
        · simp only [hsr_eq, decide_true, Bool.and_true, List.map_map]
          have h_mcongr : List.map ((fun p : ℕ × ℕ => (p.2 : ℚ)) ∘ fun (m, c) => (m + bitMask T_r, c * wt))
              (res.filter (fun p => Nat.beq p.1 (bitMask T_prev))) =
              (res.filter (fun p => Nat.beq p.1 (bitMask T_prev))).map (fun p => (p.2 : ℚ) * (wt : ℚ)) := by
            apply List.map_congr_left
            rintro ⟨m, c⟩ _
            simp [Nat.cast_mul]
          rw [h_mcongr, List.sum_map_mul_right]
        · simp [hsr_eq]

      let O_set (r : ℕ) : Finset ℕ := (outIdxsOf r).toFinset
      have h_O_sub : ∀ r, O_set r ⊆ Finset.range n02 := by
        intro r idx hidx
        rw [List.mem_toFinset, List.mem_filter, List.mem_range, h_outRoots_len] at hidx
        exact Finset.mem_range.mpr hidx.1
      have h_O_disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (O_set r₁) (O_set r₂) := by
        intro r₁ r₂ hne
        rw [Finset.disjoint_left]
        intro idx h1 h2
        rw [List.mem_toFinset, List.mem_filter] at h1 h2
        exact hne ((Nat.eq_of_beq_eq_true h1.2).symm.trans (Nat.eq_of_beq_eq_true h2.2))

      have h_fold_main : ∀ (m01 m12 : ℕ),
          let dotsInit :=
            (List.range n01).map (fun i => if khTestBit m01 i then 1 else 0) ++
            (List.range n12).map (fun j => if khTestBit m12 j then 1 else 0)
          let stepFn := fun (res : List (ℕ × ℕ)) (r : ℕ) =>
            if res.isEmpty then []
            else
              let vVerts := (List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)
              let vCnt : ℕ := vVerts.length
              let dSum : ℕ := khSumNatList (vVerts.map (fun v => dotsInit.getD v 0))
              let eCnt : ℕ := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
              let outIdxs := (List.range outRoots.length).filter (fun idx =>
                Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)
              let kOut : ℕ := outIdxs.length
              if Nat.blt (2 + eCnt) (kOut + vCnt) then []
              else
                let twoG : ℕ := (2 + eCnt) - (kOut + vCnt)
                if !Nat.beq (twoG &&& 1) 0 then []
                else
                  let g : ℕ := twoG >>> 1
                  let totD : ℕ := dSum + g
                  let wt : ℕ := 1 <<< g
                  if Nat.beq kOut 0 then
                    if !Nat.beq totD 1 then []
                    else res.map (fun (m, c) => (m, c * wt))
                  else if Nat.ble 2 totD then []
                  else
                    let allOnes : ℕ := khSumNatList (outIdxs.map (fun idx => 1 <<< idx))
                    if Nat.beq totD 1 then
                      res.map (fun (m, c) => (m + allOnes, c * wt))
                    else
                      outIdxs.flatMap (fun idx =>
                        let subMask := allOnes - (1 <<< idx)
                        res.map (fun (m, c) => (m + subMask, c * wt)))
          ∀ (rs : List ℕ), rs.Nodup → (∀ r ∈ rs, r ∈ roots) →
            let U_rs := rs.toFinset.biUnion O_set
            (∀ p ∈ rs.foldl stepFn [(0, 1)], ∃ s ⊆ U_rs, p.1 = bitMask s) ∧
            (∀ T ⊆ Finset.range n02,
              evalNatLc (rs.foldl stepFn [(0, 1)]) (bitMask (T ∩ U_rs)) =
                (rs.map (fun r =>
                  if hr : r ∈ roots then
                    polarCompWeight S_comp ⟨roots.idxOf r, List.idxOf_lt_length_of_mem hr⟩
                      (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits (bitMask T))))
                  else 1)).prod) := by
        intro m01 m12 dotsInit stepFn rs
        induction rs using List.reverseRecOn with
        | nil =>
            intro _ _
            refine ⟨?_, ?_⟩
            · intro p hp
              rcases List.mem_singleton.mp hp with rfl
              exact ⟨∅, Finset.empty_subset _, rfl⟩
            · intro T _
              have h_empty : T ∩ (([] : List ℕ).toFinset.biUnion O_set) = ∅ := by simp
              rw [h_empty]
              simp [evalNatLc, bitMask]
        | append_singleton rs r ih =>
            intro hrs_nd hrs_sub
            rw [List.nodup_append] at hrs_nd
            have hr_not_in : r ∉ rs := fun hm => hrs_nd.2.2 r hm r List.mem_cons_self rfl
            have hr_in_roots : r ∈ roots := hrs_sub r (List.mem_append_right _ List.mem_cons_self)
            have hrs_only : ∀ x ∈ rs, x ∈ roots := fun x hx => hrs_sub x (List.mem_append_left _ hx)
            obtain ⟨ih_supp, ih_eval⟩ := ih hrs_nd.1 hrs_only
            let U_prev := rs.toFinset.biUnion O_set
            let res := rs.foldl stepFn [(0, 1)]
            have h_U_eq : (rs ++ [r]).toFinset.biUnion O_set = U_prev ∪ O_set r := by
              ext x; simp [U_prev, or_comm]
            have h_U_disj : Disjoint U_prev (O_set r) := by
              rw [Finset.disjoint_left]
              intro x hxU hxO
              dsimp only [U_prev] at hxU
              rw [Finset.mem_biUnion] at hxU
              obtain ⟨r', hr'tf, hxO'⟩ := hxU
              have hr'rs : r' ∈ rs := List.mem_toFinset.mp hr'tf
              have hne : r' ≠ r := fun heq => hr_not_in (heq ▸ hr'rs)
              exact Finset.disjoint_left.mp (h_O_disj r' r hne) hxO' hxO
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            obtain ⟨g, hg⟩ := h_comp_genus r hr_in_roots
            have h_not_blt : Nat.blt (2 + eCntOf r) (kOutOf r + vCntOf r) = false := by
              rw [Bool.eq_false_iff, Ne, Nat.blt_eq]
              omega
            have h_twoG_eq : (2 + eCntOf r) - (kOutOf r + vCntOf r) = 2 * g := by omega
            have h_even_ok : (!Nat.beq (((2 + eCntOf r) - (kOutOf r + vCntOf r)) &&& 1) 0) = false := by
              rw [h_twoG_eq, Nat.and_one_is_mod, Nat.mul_mod_right]
              rfl
            have h_g_shift : ((2 + eCntOf r) - (kOutOf r + vCntOf r)) >>> 1 = g := by
              rw [h_twoG_eq, Nat.shiftRight_eq_div_pow]
              omega
            let idx_r : Fin S_comp.nComps := ⟨roots.idxOf r, List.idxOf_lt_length_of_mem hr_in_roots⟩
            have h_roots_idx_r : roots[idx_r.val]'idx_r.isLt = r := List.getElem_idxOf idx_r.isLt
            have h_Sg : S_comp.g idx_r = g := by
              dsimp only [S_comp, gOfRoot]
              rw [h_roots_idx_r, h_g_shift]
            have h_comp_iff_r : ∀ (v : ℕ) (hv : v < nVerts), compIdx v hv = idx_r ↔ find v = r := by
              intro v hv
              constructor
              · intro heq
                have := h_roots_compIdx v hv
                rw [heq, h_roots_idx_r] at this
                exact this.symm
              · intro hfv
                ext; dsimp only [compIdx, idx_r]; rw [hfv]
            let vVerts := (List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)
            let dSum := khSumNatList (vVerts.map (fun v => dotsInit.getD v 0))
            have h_dSum_cards : dSum =
                (Finset.univ.filter (fun i : Fin n01 => find i.val = r ∧ khTestBit m01 i.val = true)).card +
                (Finset.univ.filter (fun j : Fin n12 => find (n01 + j.val) = r ∧ khTestBit m12 j.val = true)).card := by
              dsimp only [dSum, vVerts, nVerts]
              rw [h_sum_nat, List.range_add, List.filter_append, List.map_append, List.sum_append]
              have hd1 : (((List.range n01).filter (fun v => Nat.beq (vRoot.getD v 0) r)).map
                  (fun v => dotsInit.getD v 0)).sum =
                  (Finset.univ.filter (fun i : Fin n01 => find i.val = r ∧ khTestBit m01 i.val = true)).card := by
                have hm : ((List.range n01).filter (fun v => Nat.beq (vRoot.getD v 0) r)).map
                    (fun v => dotsInit.getD v 0) =
                    ((List.range n01).filter (fun v => Nat.beq (vRoot.getD v 0) r)).map
                    (fun v => if khTestBit m01 v then 1 else 0) := by
                  apply List.map_congr_left
                  intro v hv
                  have hv01 : v < n01 := List.mem_range.mp (List.mem_filter.mp hv).1
                  rw [List.getD_eq_getElem?_getD]
                  dsimp only [dotsInit]
                  rw [List.getElem?_append_left (by simp; omega)]
                  simp [hv01]
                rw [hm, h_sum_ite_one, List.filter_filter, ← h_card_fin_filter_range]
                congr 1; ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
                rw [h_vRoot_getD i.val (by omega) 0, Nat.beq_eq, and_comm]
              have hd2 : ((((List.range n12).map (fun x => n01 + x)).filter
                  (fun v => Nat.beq (vRoot.getD v 0) r)).map (fun v => dotsInit.getD v 0)).sum =
                  (Finset.univ.filter (fun j : Fin n12 => find (n01 + j.val) = r ∧ khTestBit m12 j.val = true)).card := by
                rw [List.filter_map, List.map_map]
                have hm : ((List.range n12).filter ((fun v => Nat.beq (vRoot.getD v 0) r) ∘ fun x => n01 + x)).map
                    ((fun v => dotsInit.getD v 0) ∘ fun x => n01 + x) =
                    ((List.range n12).filter ((fun v => Nat.beq (vRoot.getD v 0) r) ∘ fun x => n01 + x)).map
                    (fun j => if khTestBit m12 j then 1 else 0) := by
                  apply List.map_congr_left
                  intro j hj
                  have hj12 : j < n12 := List.mem_range.mp (List.mem_filter.mp hj).1
                  simp only [Function.comp_apply, List.getD_eq_getElem?_getD]
                  dsimp only [dotsInit]
                  rw [List.getElem?_append_right (by simp)]
                  simp [hj12]
                rw [hm, h_sum_ite_one, List.filter_filter, ← h_card_fin_filter_range]
                congr 1; ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Function.comp_apply]
                rw [h_vRoot_getD (n01 + j.val) (by omega) 0, Nat.beq_eq, and_comm]
              rw [hd1, hd2]

            have h_outIdxs_nd : (outIdxsOf r).Nodup := List.Nodup.filter _ List.nodup_range
            have h_allOnes_r : khSumNatList ((outIdxsOf r).map (fun idx => 1 <<< idx)) = bitMask (O_set r) :=
              h_allOnes_eq_mask (outIdxsOf r) h_outIdxs_nd

            refine ⟨?_, ?_⟩
            · rw [h_U_eq]
              intro p hp
              dsimp only [stepFn] at hp
              by_cases h_emp : res.isEmpty = true
              · rw [if_pos h_emp] at hp; simp at hp
              · rw [if_neg h_emp] at hp
                change p ∈ (if Nat.blt (2 + eCntOf r) (kOutOf r + vCntOf r) then [] else _) at hp
                rw [h_not_blt, if_neg Bool.false_ne_true] at hp
                rw [h_even_ok, if_neg Bool.false_ne_true] at hp
                rw [h_g_shift] at hp
                by_cases hk0 : Nat.beq (kOutOf r) 0 = true
                · rw [if_pos hk0] at hp
                  by_cases htd1 : (!Nat.beq (dSum + g) 1) = true
                  · rw [if_pos htd1] at hp; simp at hp
                  · rw [if_neg htd1] at hp
                    obtain ⟨⟨m, c⟩, hmc, rfl⟩ := List.mem_map.mp hp
                    obtain ⟨s, hs, hm_eq⟩ := ih_supp (m, c) hmc
                    exact ⟨s, Finset.Subset.trans hs Finset.subset_union_left, hm_eq⟩
                · rw [if_neg hk0] at hp
                  by_cases hble2 : Nat.ble 2 (dSum + g) = true
                  · rw [if_pos hble2] at hp; simp at hp
                  · rw [if_neg hble2] at hp
                    by_cases htd1' : Nat.beq (dSum + g) 1 = true
                    · rw [if_pos htd1'] at hp
                      obtain ⟨⟨m, c⟩, hmc, rfl⟩ := List.mem_map.mp hp
                      obtain ⟨s, hs, hm_eq⟩ := ih_supp (m, c) hmc
                      have hdisj_s : Disjoint s (O_set r) := Finset.disjoint_of_subset_left hs h_U_disj
                      refine ⟨s ∪ O_set r, Finset.union_subset_union hs (Finset.Subset.refl _), ?_⟩
                      dsimp only at hm_eq ⊢
                      rw [hm_eq, h_allOnes_r, h_mask_union s (O_set r) hdisj_s]
                    · rw [if_neg htd1'] at hp
                      rw [List.mem_flatMap] at hp
                      obtain ⟨idx, hidx_in, hp_map⟩ := hp
                      obtain ⟨⟨m, c⟩, hmc, rfl⟩ := List.mem_map.mp hp_map
                      obtain ⟨s, hs, hm_eq⟩ := ih_supp (m, c) hmc
                      have hidx_O : idx ∈ O_set r := List.mem_toFinset.mpr hidx_in
                      have hsub_er : (O_set r).erase idx ⊆ O_set r := Finset.erase_subset idx (O_set r)
                      have hdisj_s : Disjoint s ((O_set r).erase idx) :=
                        Finset.disjoint_of_subset_left hs (Finset.disjoint_of_subset_right hsub_er h_U_disj)
                      refine ⟨s ∪ (O_set r).erase idx, Finset.union_subset_union hs hsub_er, ?_⟩
                      dsimp only at hm_eq ⊢
                      rw [hm_eq, h_allOnes_r, h_mask_erase (O_set r) idx hidx_O,
                          h_mask_union s ((O_set r).erase idx) hdisj_s]
            · intro T hT_sub
              rw [h_U_eq, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
                  dif_pos hr_in_roots]
              have h_inter_union : T ∩ (U_prev ∪ O_set r) = (T ∩ U_prev) ∪ (T ∩ O_set r) :=
                Finset.inter_union_distrib_left T U_prev (O_set r)
              rw [h_inter_union]
              let assign : Fin n01 ⊕ (Fin n12 ⊕ Fin n02) → Bool :=
                Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits (bitMask T)))
              have h_zeros_r : polarCompZeros S_comp idx_r assign = dSum + (O_set r \ (T ∩ O_set r)).card := by
                unfold polarCompZeros
                rw [h_card_filter_sum, h_card_filter_sum, h_dSum_cards, add_assoc]
                have hz1 : (Finset.univ.filter (fun x : Fin n01 =>
                    S_comp.compOf (Sum.inl x) = idx_r ∧ assign (Sum.inl x) ≠ S_comp.pol (Sum.inl x))).card =
                    (Finset.univ.filter (fun i : Fin n01 => find i.val = r ∧ khTestBit m01 i.val = true)).card := by
                  congr 1; ext i
                  simp [S_comp, assign, maskBits, h_comp_iff_r _ _]
                have hz2 : (Finset.univ.filter (fun x : Fin n12 =>
                    S_comp.compOf (Sum.inr (Sum.inl x)) = idx_r ∧
                      assign (Sum.inr (Sum.inl x)) ≠ S_comp.pol (Sum.inr (Sum.inl x)))).card =
                    (Finset.univ.filter (fun j : Fin n12 =>
                      find (n01 + j.val) = r ∧ khTestBit m12 j.val = true)).card := by
                  congr 1; ext j
                  simp [S_comp, assign, maskBits, h_comp_iff_r _ _]
                have hz3 : (Finset.univ.filter (fun k : Fin n02 =>
                    S_comp.compOf (Sum.inr (Sum.inr k)) = idx_r ∧
                      assign (Sum.inr (Sum.inr k)) ≠ S_comp.pol (Sum.inr (Sum.inr k)))).card =
                    (O_set r \ (T ∩ O_set r)).card := by
                  apply Finset.card_bij (fun (k : Fin n02) _ => k.val)
                  · intro k hk
                    obtain ⟨hcomp, hpol⟩ := (Finset.mem_filter.mp hk).2
                    simp only [S_comp, assign, maskBits, Sum.elim_inl, Sum.elim_inr] at hcomp hpol
                    rw [h_comp_iff_r _ (h_outRoots_getD k.val k.isLt).2] at hcomp
                    rw [h_testBit_mask] at hpol
                    have hk_not_T : k.val ∉ T := by simpa using hpol
                    have hk_O : k.val ∈ O_set r := by
                      rw [List.mem_toFinset, List.mem_filter, List.mem_range, h_outRoots_len]
                      refine ⟨k.isLt, ?_⟩
                      rw [h_vRoot_getD _ (h_outRoots_getD k.val k.isLt).2 0, hcomp]
                      exact Nat.beq_refl r
                    exact Finset.mem_sdiff.mpr ⟨hk_O, fun h => hk_not_T (Finset.mem_inter.mp h).1⟩
                  · intro k₁ _ k₂ _ heq; exact Fin.ext heq
                  · intro v hv
                    obtain ⟨hvO, hv_not⟩ := Finset.mem_sdiff.mp hv
                    have hv_lt : v < n02 := Finset.mem_range.mp (h_O_sub r hvO)
                    have hv_not_T : v ∉ T := fun hvT => hv_not (Finset.mem_inter.mpr ⟨hvT, hvO⟩)
                    rw [List.mem_toFinset, List.mem_filter] at hvO
                    have hfv : find (outRoots.getD v 0) = r := by
                      have := hvO.2
                      rw [h_vRoot_getD _ (h_outRoots_getD v hv_lt).2 0] at this
                      exact Nat.eq_of_beq_eq_true this
                    refine ⟨⟨v, hv_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
                    · simp only [S_comp, Sum.elim_inl, Sum.elim_inr]
                      exact (h_comp_iff_r _ (h_outRoots_getD v hv_lt).2).mpr hfv
                    · simp only [S_comp, assign, maskBits, Sum.elim_inl, Sum.elim_inr]
                      rw [h_testBit_mask]
                      simpa using hv_not_T
                rw [hz1, hz2, hz3]

              have h_wt_cast : ((1 <<< g : ℕ) : ℚ) = (2 : ℚ) ^ g := by
                rw [h_shift_one, Nat.cast_pow, Nat.cast_ofNat]
              have h_weight_eq : polarCompWeight S_comp idx_r assign =
                  if dSum + g + (O_set r \ (T ∩ O_set r)).card = 1 then ((1 <<< g : ℕ) : ℚ) else 0 := by
                unfold polarCompWeight
                have hd0 : S_comp.d idx_r = 0 := rfl
                rw [hd0, zero_add, h_Sg, h_zeros_r, h_wt_cast]
                have h_comm : g + (dSum + (O_set r \ (T ∩ O_set r)).card) =
                    dSum + g + (O_set r \ (T ∩ O_set r)).card := by omega
                rw [h_comm]

              have h_ih_ev : evalNatLc res (bitMask (T ∩ U_prev)) =
                  (rs.map (fun r =>
                    if hr : r ∈ roots then
                      polarCompWeight S_comp ⟨roots.idxOf r, List.idxOf_lt_length_of_mem hr⟩
                        (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits (bitMask T))))
                    else 1)).prod := ih_eval T hT_sub
              rw [← h_ih_ev, h_weight_eq]
              change evalNatLc (stepFn res r) (bitMask ((T ∩ U_prev) ∪ (T ∩ O_set r))) = _
              dsimp only [stepFn]
              by_cases h_emp : res.isEmpty = true
              · rw [if_pos h_emp, List.isEmpty_iff.mp h_emp]; simp [evalNatLc]
              · rw [if_neg h_emp]
                change evalNatLc (if Nat.blt (2 + eCntOf r) (kOutOf r + vCntOf r) then [] else _) _ = _
                rw [h_not_blt, if_neg Bool.false_ne_true, h_even_ok, if_neg Bool.false_ne_true, h_g_shift]
                have hTp_sub : T ∩ U_prev ⊆ U_prev := Finset.inter_subset_right
                have hTr_sub : T ∩ O_set r ⊆ O_set r := Finset.inter_subset_right
                change evalNatLc (if Nat.beq (kOutOf r) 0 then _ else _) _ = _
                by_cases hk0 : Nat.beq (kOutOf r) 0 = true
                · rw [if_pos hk0]
                  have hO_emp : O_set r = ∅ := by
                    have hlen0 : (outIdxsOf r).length = 0 := Nat.eq_of_beq_eq_true hk0
                    have hnil : outIdxsOf r = [] := List.eq_nil_of_length_eq_zero hlen0
                    simp [O_set, hnil]
                  have hTr_emp : T ∩ O_set r = ∅ := by simp [hO_emp]
                  have hcard0 : (O_set r \ (T ∩ O_set r)).card = 0 := by simp [hO_emp]
                  by_cases htd1 : (!Nat.beq (dSum + g) 1) = true
                  · rw [if_pos htd1]
                    have hne1 : dSum + g ≠ 1 := by intro he1; rw [he1] at htd1; simp at htd1
                    rw [hcard0, add_zero, if_neg hne1, mul_zero]; simp [evalNatLc]
                  · rw [if_neg htd1]
                    have he1 : dSum + g = 1 := by simpa using htd1
                    rw [hcard0, add_zero, if_pos he1]
                    have hmap_add0 : res.map (fun (m, c) => (m, c * (1 <<< g))) =
                        res.map (fun (m, c) => (m + bitMask ∅, c * (1 <<< g))) := by simp [bitMask]
                    rw [hmap_add0, h_shift_eval res U_prev (O_set r) ∅ (T ∩ U_prev) (T ∩ O_set r)
                        (1 <<< g) h_U_disj ih_supp (Finset.empty_subset _) hTp_sub hTr_sub,
                        if_pos hTr_emp.symm]
                · rw [if_neg hk0]
                  by_cases hble2 : Nat.ble 2 (dSum + g) = true
                  · rw [if_pos hble2, if_neg (by have := Nat.le_of_ble_eq_true hble2; omega), mul_zero]
                    simp [evalNatLc]
                  · rw [if_neg hble2]
                    by_cases htd1' : Nat.beq (dSum + g) 1 = true
                    · have he1 : dSum + g = 1 := Nat.eq_of_beq_eq_true htd1'
                      rw [if_pos htd1', h_allOnes_r,
                          h_shift_eval res U_prev (O_set r) (O_set r) (T ∩ U_prev) (T ∩ O_set r)
                            (1 <<< g) h_U_disj ih_supp (Finset.Subset.refl _) hTp_sub hTr_sub]
                      by_cases hfull : O_set r = T ∩ O_set r
                      · have hcard0 : (O_set r \ (T ∩ O_set r)).card = 0 := by rw [← hfull]; simp
                        rw [if_pos hfull, he1, hcard0, if_pos rfl]
                      · have hne0 : (O_set r \ (T ∩ O_set r)).card ≠ 0 := by
                          rw [Ne, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
                          exact fun hsub => hfull (Finset.Subset.antisymm hsub hTr_sub)
                        rw [if_neg hfull, he1, if_neg (by omega), mul_zero]
                    · rw [if_neg htd1']
                      have hlt2 : ¬ (2 ≤ dSum + g) := fun h => hble2 (Nat.ble_eq.mpr h)
                      have hne1 : dSum + g ≠ 1 := fun h => htd1' (by rw [h]; rfl)
                      have he0 : dSum + g = 0 := by omega
                      rw [he0, zero_add, h_eval_flatMap]
                      have h_each : ∀ idx ∈ outIdxsOf r,
                          evalNatLc (res.map (fun (m, c) =>
                            (m + (khSumNatList ((outIdxsOf r).map (fun i => 1 <<< i)) - (1 <<< idx)),
                              c * (1 <<< g)))) (bitMask ((T ∩ U_prev) ∪ (T ∩ O_set r))) =
                          if (O_set r).erase idx = T ∩ O_set r then
                            evalNatLc res (bitMask (T ∩ U_prev)) * ((1 <<< g : ℕ) : ℚ)
                          else 0 := by
                        intro idx hidx_in
                        have hidx_O : idx ∈ O_set r := List.mem_toFinset.mpr hidx_in
                        rw [h_allOnes_r, h_mask_erase (O_set r) idx hidx_O]
                        exact h_shift_eval res U_prev (O_set r) ((O_set r).erase idx)
                          (T ∩ U_prev) (T ∩ O_set r) (1 <<< g) h_U_disj ih_supp
                          (Finset.erase_subset idx (O_set r)) hTp_sub hTr_sub
                      rw [List.map_congr_left h_each, ← List.sum_toFinset _ h_outIdxs_nd]
                      change ∑ idx ∈ O_set r, _ = _
                      by_cases hcard1 : (O_set r \ (T ∩ O_set r)).card = 1
                      · rw [if_pos hcard1]
                        obtain ⟨idx₀, hidx₀_eq⟩ := Finset.card_eq_one.mp hcard1
                        have hidx₀_mem : idx₀ ∈ O_set r \ (T ∩ O_set r) := by rw [hidx₀_eq]; simp
                        have hidx₀_O : idx₀ ∈ O_set r := (Finset.mem_sdiff.mp hidx₀_mem).1
                        have h_er_eq : (O_set r).erase idx₀ = T ∩ O_set r := by
                          ext x
                          constructor
                          · intro hx
                            obtain ⟨hne_x, hxO⟩ := Finset.mem_erase.mp hx
                            by_contra hx_not
                            have hxs : x ∈ O_set r \ (T ∩ O_set r) := Finset.mem_sdiff.mpr ⟨hxO, hx_not⟩
                            rw [hidx₀_eq, Finset.mem_singleton] at hxs
                            exact hne_x hxs
                          · intro hx
                            have hxO : x ∈ O_set r := hTr_sub hx
                            have hne_x : x ≠ idx₀ := by
                              rintro rfl
                              exact (Finset.mem_sdiff.mp hidx₀_mem).2 hx
                            exact Finset.mem_erase.mpr ⟨hne_x, hxO⟩
                        rw [Finset.sum_eq_single idx₀]
                        · rw [if_pos h_er_eq]
                        · intro idx hidx_O hne_idx
                          rw [if_neg]
                          intro heq_er
                          have h_in_er : idx₀ ∈ (O_set r).erase idx := Finset.mem_erase.mpr ⟨hne_idx.symm, hidx₀_O⟩
                          rw [heq_er] at h_in_er
                          exact (Finset.mem_sdiff.mp hidx₀_mem).2 h_in_er
                        · intro hnot; exact absurd hidx₀_O hnot
                      · rw [if_neg hcard1, mul_zero]
                        apply Finset.sum_eq_zero
                        intro idx hidx_O
                        rw [if_neg]
                        intro heq_er
                        apply hcard1
                        rw [← heq_er]
                        have h_sdiff_er : O_set r \ (O_set r).erase idx = {idx} := by
                          ext x
                          by_cases hx : x = idx
                          · subst hx; simp [hidx_O]
                          · simp [hx]
                        rw [h_sdiff_er, Finset.card_singleton]

      have h_U_full : roots.toFinset.biUnion O_set = Finset.range n02 := by
        ext k
        rw [Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro ⟨r, _, hkO⟩
          exact Finset.mem_range.mp (h_O_sub r hkO)
        · intro hk
          let r := find (outRoots.getD k 0)
          have hout_lt : outRoots.getD k 0 < nVerts := (h_outRoots_getD k hk).2
          have hr_mem : r ∈ roots := h_find_mem_roots _ hout_lt
          refine ⟨r, List.mem_toFinset.mpr hr_mem, ?_⟩
          rw [List.mem_toFinset, List.mem_filter, List.mem_range, h_outRoots_len]
          refine ⟨hk, ?_⟩
          rw [h_vRoot_getD _ hout_lt 0]
          exact Nat.beq_refl r

      refine ⟨?_, S_comp, ptComp, h_ptComp_surj, rfl, fun _ => rfl,
        h_ptComp_iff, h_comp_c01, h_comp_c12, h_comp_c02, h_chi_S, ?_⟩
      · intro m01 m12 p hp
        obtain ⟨h_supp, _⟩ := h_fold_main m01 m12 roots h_roots_nodup (fun _ h => h)
        obtain ⟨s, hs, hp1⟩ := h_supp p hp
        rw [h_U_full] at hs
        rw [hp1, h_shift_one]
        exact h_mask_lt s n02 (fun i hi => Finset.mem_range.mp (hs hi))
      · intro m01 m12 m02 hm02
        obtain ⟨_, h_ev⟩ := h_fold_main m01 m12 roots h_roots_nodup (fun _ h => h)
        let T := (Finset.range n02).filter (fun i => khTestBit m02 i = true)
        have hT_sub : T ⊆ Finset.range n02 := Finset.filter_subset _ _
        have hT_mask : bitMask T = m02 := h_mask_reconstruct n02 m02 hm02
        have h_inter : T ∩ (roots.toFinset.biUnion O_set) = T := by
          rw [h_U_full]
          exact Finset.inter_eq_left.mpr hT_sub
        have hevT := h_ev T hT_sub
        rw [h_inter, hT_mask] at hevT
        change evalNatLc (khComposeBasis M0 m01 M1 m12 M2) m02 = _
        unfold khComposeBasis khEvalSurfaceComps
        dsimp only at hevT ⊢
        rw [hevT]
        unfold evalPolarSurface
        let f_wt (r : ℕ) : ℚ :=
          if hr : r ∈ roots then
            polarCompWeight S_comp ⟨roots.idxOf r, List.idxOf_lt_length_of_mem hr⟩
              (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02)))
          else 1
        change (roots.map f_wt).prod = _
        rw [← List.prod_toFinset _ h_roots_nodup]
        symm
        apply Finset.prod_bij (fun (idx : Fin S_comp.nComps) _ => roots[idx.val]'idx.isLt)
        · intro idx _
          exact List.mem_toFinset.mpr (List.getElem_mem idx.isLt)
        · intro idx₁ _ idx₂ _ heq
          have h1 := h_idxOf_getElem roots h_roots_nodup idx₁
          have h2 := h_idxOf_getElem roots h_roots_nodup idx₂
          rw [heq] at h1
          exact Fin.ext (h1.symm.trans h2)
        · intro r hr_tf
          have hr_in : r ∈ roots := List.mem_toFinset.mp hr_tf
          let idx : Fin S_comp.nComps := ⟨roots.idxOf r, List.idxOf_lt_length_of_mem hr_in⟩
          exact ⟨idx, Finset.mem_univ _, List.getElem_idxOf idx.isLt⟩
        · intro idx _
          have hr_in : roots[idx.val]'idx.isLt ∈ roots := List.getElem_mem idx.isLt
          rw [dif_pos hr_in]
          congr 1
          ext
          exact (h_idxOf_getElem roots h_roots_nodup idx).symm

  have hCPP : ClosedPairPolarSpec := by
    clear _hTF hStage4 hCP h_sum_ite_one
    intro B col hBip mA0 mA1 mFixed hmA0 hmA1 hmFix
    let cA := khCyclesOfMatchings mA0 mA1
    let cBot := khCyclesOfMatchings mA0 mFixed
    let cTop := khCyclesOfMatchings mA1 mFixed
    obtain ⟨hB_pw, _, _, _, hM_spec, _, hCyc_spec⟩ := hMG.2 B col hBip
    by_cases hB_emp : B = []
    · subst hB_emp
      have hcA_len : cA.length = 0 := by have h := (hCyc_spec mA0 mA1 hmA0 hmA1).2.1; dsimp only [cA]; simp at h; simp [h]
      have hcBot_len : cBot.length = 0 := by have h := (hCyc_spec mA0 mFixed hmA0 hmFix).2.1; dsimp only [cBot]; simp at h; simp [h]
      have hcTop_len : cTop.length = 0 := by have h := (hCyc_spec mA1 mFixed hmA1 hmFix).2.1; dsimp only [cTop]; simp at h; simp [h]
      have hmFix_len : mFixed.length = 0 := by have h := (hM_spec mFixed hmFix).2.1; simp at h; simp [h]
      have h_block_nil : ∀ mA : ℕ, khClosedPairBlock [] mA0 mA mA1 mFixed = [(0, 0, 1)] := by
        intro mA
        unfold khClosedPairBlock
        dsimp only
        change (let nVerts := cA.length + mFixed.length + cBot.length + cTop.length; _) = [(0, 0, 1)]
        rw [hcA_len, hmFix_len, hcBot_len, hcTop_len]
        rfl
      refine ⟨?_, ?_⟩
      · intro mA tr htr
        rw [h_block_nil] at htr
        rcases List.mem_singleton.mp htr with rfl
        rw [hcBot_len, hcTop_len]
        decide
      · let S_emp : PolarSurface (Fin cA.length ⊕ (Fin cBot.length ⊕ Fin cTop.length)) :=
          { nComps := 0
            g := Fin.elim0
            d := Fin.elim0
            compOf := Sum.elim (fun i => Fin.elim0 (Fin.cast hcA_len i))
              (Sum.elim (fun j => Fin.elim0 (Fin.cast hcBot_len j))
                (fun k => Fin.elim0 (Fin.cast hcTop_len k)))
            pol := Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (fun _ => false)) }
        let ptComp_emp : ([] : List ℕ).toFinset → Fin S_emp.nComps :=
          fun x => False.elim (by have hx := x.2; simp at hx)
        refine ⟨S_emp, ptComp_emp, fun r => Fin.elim0 r, rfl, fun r => Fin.elim0 r,
          fun x => False.elim (by have hx := x.2; simp at hx),
          fun i => Fin.elim0 (Fin.cast hcA_len i),
          fun j => Fin.elim0 (Fin.cast hcBot_len j),
          fun k => Fin.elim0 (Fin.cast hcTop_len k),
          fun r => Fin.elim0 r, ?_⟩
        intro mA b0 b1 hb0 hb1
        rw [hcBot_len] at hb0; rw [hcTop_len] at hb1
        have hb0_0 : b0 = 0 := by change b0 < 1 at hb0; omega
        have hb1_0 : b1 = 0 := by change b1 < 1 at hb1; omega
        subst hb0_0; subst hb1_0
        rw [h_block_nil]
        unfold evalPolarSurface
        have huniv : (Finset.univ : Finset (Fin S_emp.nComps)) = ∅ := rfl
        rw [huniv, Finset.prod_empty]
        norm_num
    · have hb_ex : ∃ b0, b0 ∈ B := by
        cases B with | nil => exact absurd rfl hB_emp | cons b0 _ => exact ⟨b0, List.mem_cons_self⟩
      obtain ⟨b_init, hb_init⟩ := hb_ex
      have hcA := hCyc_spec mA0 mA1 hmA0 hmA1
      have hcBot := hCyc_spec mA0 mFixed hmA0 hmFix
      have hcTop := hCyc_spec mA1 mFixed hmA1 hmFix
      have hmF_sp := hM_spec mFixed hmFix
      let nA := cA.length
      let nF := mFixed.length
      let nBot := cBot.length
      let nTop := cTop.length
      let nVerts := nA + nF + nBot + nTop
      let fA := khCycleIdxOfPt cA
      let fBot := khCycleIdxOfPt cBot
      let fTop := khCycleIdxOfPt cTop
      have h_fA_lt : ∀ x ∈ B, fA x < nA ∧ fA x < nVerts := by
        intro x hx
        have h1 : fA x < nA := (hcA.2.2.2.1 x hx).1
        exact ⟨h1, by dsimp only [nVerts]; omega⟩
      let fixIdxOf (b : ℕ) : ℕ :=
        nA + (((List.range nF).find? (fun i =>
          let p := mFixed.getD i (0, 0)
          Nat.beq p.1 b || Nat.beq p.2 b)).getD 0)

      have h_fixIdx_spec : ∀ b ∈ B, ∃ k : Fin nF,
          ((mFixed[k.val]'k.isLt).1 = b ∨ (mFixed[k.val]'k.isLt).2 = b) ∧
          fixIdxOf b = nA + k.val := by
        intro b hb
        obtain ⟨k, hk_end, hk_uniq⟩ := (hmF_sp.2.2.2.2 b hb).2.2.2.2
        refine ⟨k, hk_end, ?_⟩
        dsimp only [fixIdxOf]
        congr 1
        have hk_pred : (let p := mFixed.getD k.val (0, 0); Nat.beq p.1 b || Nat.beq p.2 b) = true := by
          have hgd : mFixed.getD k.val (0, 0) = mFixed[k.val]'k.isLt := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt]; rfl
          rw [hgd]
          rcases hk_end with h1 | h2
          · simp [h1]
          · simp [h2]
        cases hfind : (List.range nF).find? (fun i =>
            let p := mFixed.getD i (0, 0); Nat.beq p.1 b || Nat.beq p.2 b) with
        | none =>
            exfalso
            exact (List.find?_eq_none.mp hfind k.val (List.mem_range.mpr k.isLt)) hk_pred
        | some i =>
            have hi_lt : i < nF := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
            have hi_pred := List.find?_some hfind
            have hgd : mFixed.getD i (0, 0) = mFixed[i]'hi_lt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; rfl
            rw [hgd] at hi_pred
            have hi_end : (mFixed[i]'hi_lt).1 = b ∨ (mFixed[i]'hi_lt).2 = b := by
              rcases Bool.or_eq_true_iff.mp hi_pred with h1 | h2
              · exact Or.inl (Nat.eq_of_beq_eq_true h1)
              · exact Or.inr (Nat.eq_of_beq_eq_true h2)
            have heq_k : (⟨i, hi_lt⟩ : Fin nF) = k := hk_uniq ⟨i, hi_lt⟩ hi_end
            exact congrArg Fin.val heq_k

      have h_fixIdx_of_edge : ∀ k : Fin nF,
          fixIdxOf (mFixed[k.val]'k.isLt).1 = nA + k.val ∧
          fixIdxOf (mFixed[k.val]'k.isLt).2 = nA + k.val := by
        intro k
        let p := mFixed[k.val]'k.isLt
        have hp_mem : p ∈ mFixed := List.getElem_mem k.isLt
        obtain ⟨hp1B, hp2B, _⟩ := hmF_sp.2.2.2.1 p hp_mem
        obtain ⟨k₁, hk₁_end, hk₁_eq⟩ := h_fixIdx_spec p.1 hp1B
        obtain ⟨k₂, hk₂_end, hk₂_eq⟩ := h_fixIdx_spec p.2 hp2B
        obtain ⟨_, _, hu₁⟩ := (hmF_sp.2.2.2.2 p.1 hp1B).2.2.2.2
        obtain ⟨_, _, hu₂⟩ := (hmF_sp.2.2.2.2 p.2 hp2B).2.2.2.2
        have eq1 : k₁ = k := (hu₁ k₁ hk₁_end).trans (hu₁ k (Or.inl rfl)).symm
        have eq2 : k₂ = k := (hu₂ k₂ hk₂_end).trans (hu₂ k (Or.inr rfl)).symm
        subst eq1; subst eq2
        exact ⟨hk₁_eq, hk₂_eq⟩

      let pairs1 := B.map (fun b => (fA b, fixIdxOf b))
      let pairs2 := (List.range nBot).flatMap (fun i => (cBot.getD i []).map (fun b => (nA + nF + i, fA b)))
      let pairs3 := (List.range nTop).flatMap (fun j => (cTop.getD j []).map (fun b => (nA + nF + nBot + j, fA b)))
      let pairsCP := pairs1 ++ pairs2 ++ pairs3
      let par0 := List.range nVerts
      let par1 := B.foldl (fun p b => khUfUnion p (fA b) (fixIdxOf b)) par0
      let par2 := (List.range nBot).foldl (fun p i =>
        (cBot.getD i []).foldl (fun p' b => khUfUnion p' (nA + nF + i) (fA b)) p) par1
      let par3 := (List.range nTop).foldl (fun p j =>
        (cTop.getD j []).foldl (fun p' b => khUfUnion p' (nA + nF + nBot + j) (fA b)) p) par2

      have h_par3_eq : par3 = pairsCP.foldl (fun p e => khUfUnion p e.1 e.2) (List.range nVerts) := by
        have hp1 : par1 = pairs1.foldl (fun p e => khUfUnion p e.1 e.2) par0 := by
          dsimp only [par1, pairs1]; rw [List.foldl_map]
        have hp2 : par2 = (pairs1 ++ pairs2).foldl (fun p e => khUfUnion p e.1 e.2) par0 := by
          dsimp only [par2, pairs2]; rw [List.foldl_append, ← hp1, List.foldl_flatMap]
          have hfn : (fun p i => (cBot.getD i []).foldl (fun p' b => khUfUnion p' (nA + nF + i) (fA b)) p) =
              (fun p i => ((cBot.getD i []).map (fun b => (nA + nF + i, fA b))).foldl (fun p' e => khUfUnion p' e.1 e.2) p) := by
            funext p i; rw [List.foldl_map]
          rw [hfn]
        dsimp only [par3, pairsCP, pairs3, par0]
        rw [List.foldl_append, ← hp2, List.foldl_flatMap]
        have hfn : (fun p j => (cTop.getD j []).foldl (fun p' b => khUfUnion p' (nA + nF + nBot + j) (fA b)) p) =
            (fun p j => ((cTop.getD j []).map (fun b => (nA + nF + nBot + j, fA b))).foldl (fun p' e => khUfUnion p' e.1 e.2) p) := by
          funext p j; rw [List.foldl_map]
        rw [hfn]

      have h_pairsCP_lt : ∀ e ∈ pairsCP, e.1 < nVerts ∧ e.2 < nVerts := by
        intro e he
        rcases List.mem_append.mp he with he12 | he3
        · rcases List.mem_append.mp he12 with he1 | he2
          · obtain ⟨b, hbB, rfl⟩ := List.mem_map.mp he1
            obtain ⟨k, _, hk_eq⟩ := h_fixIdx_spec b hbB
            have hf_lt : fA b < nA := (hcA.2.2.2.1 b hbB).1
            exact ⟨by omega, by rw [hk_eq]; have := k.isLt; omega⟩
          · rw [List.mem_flatMap] at he2
            obtain ⟨i, hi_r, he_m⟩ := he2
            have hi_lt : i < nBot := List.mem_range.mp hi_r
            obtain ⟨b, hb_c, rfl⟩ := List.mem_map.mp he_m
            have hbB : b ∈ B := ((hcBot.2.2.1 i hi_lt).2.2 b hb_c).1
            have hf_lt : fA b < nA := (hcA.2.2.2.1 b hbB).1
            exact ⟨by omega, by omega⟩
        · rw [List.mem_flatMap] at he3
          obtain ⟨j, hj_r, he_m⟩ := he3
          have hj_lt : j < nTop := List.mem_range.mp hj_r
          obtain ⟨b, hb_c, rfl⟩ := List.mem_map.mp he_m
          have hbB : b ∈ B := ((hcTop.2.2.1 j hj_lt).2.2 b hb_c).1
          have hf_lt : fA b < nA := (hcA.2.2.2.1 b hbB).1
          exact ⟨by omega, by omega⟩

      have h_ufCP := hUF nVerts pairsCP h_pairsCP_lt
      rw [← h_par3_eq] at h_ufCP
      let find (v : ℕ) : ℕ := khUfFindAux par3 nVerts v
      let vRoot : List ℕ := (List.range nVerts).map find
      let roots : List ℕ := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
      have h_vRoot_getD : ∀ v < nVerts, ∀ d, vRoot.getD v d = find v := by
        intro v hv d; rw [List.getD_eq_getElem?_getD]; simp [vRoot, hv]
      have h_roots_nodup : roots.Nodup := List.Nodup.filter _ List.nodup_range
      have h_roots_mem : ∀ r, r ∈ roots ↔ r < nVerts ∧ find r = r := by
        intro r; rw [List.mem_filter, List.mem_range]; constructor
        · rintro ⟨hr, hbeq⟩; rw [h_vRoot_getD r hr r] at hbeq; exact ⟨hr, Nat.eq_of_beq_eq_true hbeq⟩
        · rintro ⟨hr, hfr⟩; rw [h_vRoot_getD r hr r, hfr]; exact ⟨hr, Nat.beq_refl r⟩
      have h_find_mem_roots : ∀ v < nVerts, find v ∈ roots :=
        fun v hv => (h_roots_mem _).mpr ⟨(h_ufCP v hv).1, (h_ufCP v hv).2.1⟩

      have h_find_fix : ∀ b ∈ B, find (fA b) = find (fixIdxOf b) := by
        intro b hb
        have h_in : (fA b, fixIdxOf b) ∈ pairsCP :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
        obtain ⟨h1, h2⟩ := h_pairsCP_lt _ h_in
        exact ((h_ufCP _ h1).2.2 _ h2).mpr (Relation.EqvGen.rel _ _ h_in)

      have h_find_bot : ∀ (i : ℕ) (hi : i < nBot) (b : ℕ), b ∈ cBot.getD i [] →
          find (nA + nF + i) = find (fA b) := by
        intro i hi b hb
        have h_in2 : (nA + nF + i, fA b) ∈ pairs2 :=
          List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
        have h_in : (nA + nF + i, fA b) ∈ pairsCP :=
          List.mem_append_left _ (List.mem_append_right _ h_in2)
        obtain ⟨h1, h2⟩ := h_pairsCP_lt _ h_in
        exact ((h_ufCP _ h1).2.2 _ h2).mpr (Relation.EqvGen.rel _ _ h_in)

      have h_find_top : ∀ (j : ℕ) (hj : j < nTop) (b : ℕ), b ∈ cTop.getD j [] →
          find (nA + nF + nBot + j) = find (fA b) := by
        intro j hj b hb
        have h_in3 : (nA + nF + nBot + j, fA b) ∈ pairs3 :=
          List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
        have h_in : (nA + nF + nBot + j, fA b) ∈ pairsCP := List.mem_append_right _ h_in3
        obtain ⟨h1, h2⟩ := h_pairsCP_lt _ h_in
        exact ((h_ufCP _ h1).2.2 _ h2).mpr (Relation.EqvGen.rel _ _ h_in)

      let Rcp := fun u v : ℕ => khPartner mA0 u = v ∨ khPartner mA1 u = v ∨ khPartner mFixed u = v
      let repPtCP (v : ℕ) : ℕ :=
        if v < nA then (cA.getD v []).headD 0
        else if v < nA + nF then (mFixed.getD (v - nA) (0, 0)).1
        else if v < nA + nF + nBot then (cBot.getD (v - (nA + nF)) []).headD 0
        else (cTop.getD (v - (nA + nF + nBot)) []).headD 0

      have h_repPtCP_spec : ∀ v < nVerts, repPtCP v ∈ B ∧ find (fA (repPtCP v)) = find v := by
        intro v hv
        dsimp only [repPtCP]
        split_ifs with hv1 hv2 hv3
        · have hm := h_headD_mem _ 0 (hcA.2.2.1 v hv1).1
          have hB := ((hcA.2.2.1 v hv1).2.2 _ hm).1
          have hidx : v = fA ((cA.getD v []).headD 0) := ((hcA.2.2.2.1 _ hB).2.2 v hv1).mp hm
          exact ⟨hB, by rw [← hidx]⟩
        · let k : Fin nF := ⟨v - nA, by omega⟩
          have hgd : mFixed.getD (v - nA) (0, 0) = mFixed[k.val]'k.isLt := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt]; rfl
          rw [hgd]
          have hp_mem : mFixed[k.val]'k.isLt ∈ mFixed := List.getElem_mem k.isLt
          have hB : (mFixed[k.val]'k.isLt).1 ∈ B := (hmF_sp.2.2.2.1 _ hp_mem).1
          refine ⟨hB, ?_⟩
          rw [h_find_fix _ hB, (h_fixIdx_of_edge k).1]
          have hk_val : nA + k.val = v := by dsimp only [k]; omega
          rw [hk_val]
        · have hi : v - (nA + nF) < nBot := by omega
          have hm := h_headD_mem _ 0 (hcBot.2.2.1 _ hi).1
          have hB := ((hcBot.2.2.1 _ hi).2.2 _ hm).1
          refine ⟨hB, ?_⟩
          rw [← h_find_bot _ hi _ hm]
          congr 1; omega
        · have hj : v - (nA + nF + nBot) < nTop := by dsimp only [nVerts] at hv; omega
          have hm := h_headD_mem _ 0 (hcTop.2.2.1 _ hj).1
          have hB := ((hcTop.2.2.1 _ hj).2.2 _ hm).1
          refine ⟨hB, ?_⟩
          rw [← h_find_top _ hj _ hm]
          congr 1; omega

      have h_cls_iff : ∀ x ∈ B, ∀ y ∈ B, find (fA x) = find (fA y) ↔ Relation.EqvGen Rcp x y := by
        intro x hx y hy
        have h_liftA : ∀ a b, Relation.EqvGen (fun u v => khPartner mA0 u = v ∨ khPartner mA1 u = v) a b →
            Relation.EqvGen Rcp a b := by
          intro a b h; induction h with
          | rel u v hr => exact Relation.EqvGen.rel _ _ (hr.elim Or.inl (fun h1 => Or.inr (Or.inl h1)))
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        have h_liftBot : ∀ a b, Relation.EqvGen (fun u v => khPartner mA0 u = v ∨ khPartner mFixed u = v) a b →
            Relation.EqvGen Rcp a b := by
          intro a b h; induction h with
          | rel u v hr => exact Relation.EqvGen.rel _ _ (hr.elim Or.inl (fun h2 => Or.inr (Or.inr h2)))
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        have h_liftTop : ∀ a b, Relation.EqvGen (fun u v => khPartner mA1 u = v ∨ khPartner mFixed u = v) a b →
            Relation.EqvGen Rcp a b := by
          intro a b h; induction h with
          | rel u v hr => exact Relation.EqvGen.rel _ _ (hr.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => Or.inr (Or.inr h2)))
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        constructor
        · intro hfeq
          have hx_lt : fA x < nVerts := (h_fA_lt x hx).2
          have hy_lt : fA y < nVerts := (h_fA_lt y hy).2
          have heqv_p := ((h_ufCP (fA x) hx_lt).2.2 (fA y) hy_lt).mp hfeq
          have h_endA : ∀ z ∈ B, Relation.EqvGen Rcp z (repPtCP (fA z)) := by
            intro z hz
            have hz_lt : fA z < nA := (h_fA_lt z hz).1
            have hrep : repPtCP (fA z) = (cA.getD (fA z) []).headD 0 := if_pos hz_lt
            have hm := h_headD_mem _ 0 (hcA.2.2.1 (fA z) hz_lt).1
            have hB := ((hcA.2.2.1 (fA z) hz_lt).2.2 _ hm).1
            have hf_eq : fA z = fA (repPtCP (fA z)) := by
              rw [hrep]; exact ((hcA.2.2.2.1 _ hB).2.2 (fA z) hz_lt).mp hm
            exact h_liftA _ _ ((hcA.2.2.2.2 z hz _ (hrep ▸ hB)).mp hf_eq)
          have h_pairs_to_Rcp : ∀ u v : ℕ, Relation.EqvGen (fun a b => (a, b) ∈ pairsCP) u v →
              Relation.EqvGen Rcp (repPtCP u) (repPtCP v) := by
            intro u v huv; induction huv with
            | rel a b hab =>
                rcases List.mem_append.mp hab with hab12 | hab3
                · rcases List.mem_append.mp hab12 with hab1 | hab2
                  · obtain ⟨b0, hb0B, heq_ab⟩ := List.mem_map.mp hab1
                    rcases Prod.mk.inj heq_ab with ⟨rfl, rfl⟩
                    obtain ⟨k, hk_end, hk_eq⟩ := h_fixIdx_spec b0 hb0B
                    have hrep2 : repPtCP (fixIdxOf b0) = (mFixed[k.val]'k.isLt).1 := by
                      dsimp only [repPtCP]; rw [hk_eq]
                      rw [if_neg (by omega), if_pos (by have := k.isLt; omega), Nat.add_sub_cancel_left]
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt]; rfl
                    have hr_b0 : Relation.EqvGen Rcp b0 (repPtCP (fixIdxOf b0)) := by
                      rw [hrep2]
                      rcases hk_end with h1 | h2
                      · rw [h1]; exact Relation.EqvGen.refl _
                      · have hp_mem : mFixed[k.val]'k.isLt ∈ mFixed := List.getElem_mem k.isLt
                        have hp_part := (hmF_sp.2.2.2.1 _ hp_mem).2.2.2.2.2
                        rw [h2] at hp_part
                        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr hp_part))
                    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h_endA b0 hb0B)) hr_b0
                  · rw [List.mem_flatMap] at hab2
                    obtain ⟨i, hi_r, he_m⟩ := hab2
                    have hi_lt : i < nBot := List.mem_range.mp hi_r
                    obtain ⟨b0, hb0_c, heq_ab⟩ := List.mem_map.mp he_m
                    rcases Prod.mk.inj heq_ab with ⟨rfl, rfl⟩
                    have hb0B : b0 ∈ B := ((hcBot.2.2.1 i hi_lt).2.2 b0 hb0_c).1
                    have hrep_i : repPtCP (nA + nF + i) = (cBot.getD i []).headD 0 := by
                      dsimp only [repPtCP]
                      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
                    have hm := h_headD_mem _ 0 (hcBot.2.2.1 i hi_lt).1
                    have hB_hd := ((hcBot.2.2.1 i hi_lt).2.2 _ hm).1
                    have hf_hd : fBot (repPtCP (nA + nF + i)) = fBot b0 := by
                      rw [hrep_i]
                      have h1 := (((hcBot.2.2.2.1 _ hB_hd).2.2 i hi_lt).mp hm).symm
                      have h2 := ((hcBot.2.2.2.1 b0 hb0B).2.2 i hi_lt).mp hb0_c
                      exact h1.trans h2
                    exact Relation.EqvGen.trans _ _ _
                      (h_liftBot _ _ ((hcBot.2.2.2.2 _ (hrep_i ▸ hB_hd) b0 hb0B).mp hf_hd))
                      (h_endA b0 hb0B)
                · rw [List.mem_flatMap] at hab3
                  obtain ⟨j, hj_r, he_m⟩ := hab3
                  have hj_lt : j < nTop := List.mem_range.mp hj_r
                  obtain ⟨b0, hb0_c, heq_ab⟩ := List.mem_map.mp he_m
                  rcases Prod.mk.inj heq_ab with ⟨rfl, rfl⟩
                  have hb0B : b0 ∈ B := ((hcTop.2.2.1 j hj_lt).2.2 b0 hb0_c).1
                  have hrep_j : repPtCP (nA + nF + nBot + j) = (cTop.getD j []).headD 0 := by
                    dsimp only [repPtCP]
                    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
                  have hm := h_headD_mem _ 0 (hcTop.2.2.1 j hj_lt).1
                  have hB_hd := ((hcTop.2.2.1 j hj_lt).2.2 _ hm).1
                  have hf_hd : fTop (repPtCP (nA + nF + nBot + j)) = fTop b0 := by
                    rw [hrep_j]
                    have h1 := (((hcTop.2.2.2.1 _ hB_hd).2.2 j hj_lt).mp hm).symm
                    have h2 := ((hcTop.2.2.2.1 b0 hb0B).2.2 j hj_lt).mp hb0_c
                    exact h1.trans h2
                  exact Relation.EqvGen.trans _ _ _
                    (h_liftTop _ _ ((hcTop.2.2.2.2 _ (hrep_j ▸ hB_hd) b0 hb0B).mp hf_hd))
                    (h_endA b0 hb0B)
            | refl _ => exact Relation.EqvGen.refl _
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
          exact Relation.EqvGen.trans _ _ _ (h_endA x hx)
            (Relation.EqvGen.trans _ _ _ (h_pairs_to_Rcp (fA x) (fA y) heqv_p)
              (Relation.EqvGen.symm _ _ (h_endA y hy)))
        · intro hR
          have h_fwd : ∀ a b : ℕ, Relation.EqvGen Rcp a b →
              (a ∈ B ↔ b ∈ B) ∧ (a ∈ B → find (fA a) = find (fA b)) := by
            intro a b hab; induction hab with
            | rel u v hr =>
                rcases hr with rfl | rfl | rfl
                · refine ⟨(h_partner_global B col mA0 hBip hmA0 u).2.1.symm, fun hu => ?_⟩
                  have hv : khPartner mA0 u ∈ B := ((hM_spec mA0 hmA0).2.2.2.2 u hu).1
                  dsimp only [fA, cA]
                  rw [(hcA.2.2.2.2 u hu _ hv).mpr (Relation.EqvGen.rel _ _ (Or.inl rfl))]
                · refine ⟨(h_partner_global B col mA1 hBip hmA1 u).2.1.symm, fun hu => ?_⟩
                  have hv : khPartner mA1 u ∈ B := ((hM_spec mA1 hmA1).2.2.2.2 u hu).1
                  dsimp only [fA, cA]
                  rw [(hcA.2.2.2.2 u hu _ hv).mpr (Relation.EqvGen.rel _ _ (Or.inr rfl))]
                · refine ⟨(h_partner_global B col mFixed hBip hmFix u).2.1.symm, fun hu => ?_⟩
                  have hv : khPartner mFixed u ∈ B := (hmF_sp.2.2.2.2 u hu).1
                  obtain ⟨k, hk_end, hk_eq⟩ := h_fixIdx_spec u hu
                  have hp_mem : mFixed[k.val]'k.isLt ∈ mFixed := List.getElem_mem k.isLt
                  have hp_sp := hmF_sp.2.2.2.1 _ hp_mem
                  have hfix_eq : fixIdxOf u = fixIdxOf (khPartner mFixed u) := by
                    rcases hk_end with h1 | h2
                    · rw [← h1, hp_sp.2.2.2.2.1, (h_fixIdx_of_edge k).1, (h_fixIdx_of_edge k).2]
                    · rw [← h2, hp_sp.2.2.2.2.2, (h_fixIdx_of_edge k).1, (h_fixIdx_of_edge k).2]
                  rw [h_find_fix u hu, h_find_fix _ hv, hfix_eq]
            | refl _ => exact ⟨Iff.rfl, fun _ => rfl⟩
            | symm _ _ _ ih => exact ⟨ih.1.symm, fun hb => (ih.2 (ih.1.mpr hb)).symm⟩
            | trans _ _ _ _ _ ih1 ih2 =>
                exact ⟨ih1.1.trans ih2.1, fun ha => (ih1.2 ha).trans (ih2.2 (ih1.1.mp ha))⟩
          exact (h_fwd x y hR).2 hx

      let Bpos : Finset B.toFinset := Finset.univ.filter (fun x : B.toFinset => col x.val = true)
      have h_block2_card : ∀ r : ℕ,
          (Finset.univ.filter (fun k : Fin nF => find (nA + k.val) = r)).card =
            (Bpos.filter (fun x => find (fA x.val) = r)).card := by
        intro r
        let endPosF (k : Fin nF) : ℕ :=
          let p := mFixed[k.val]'k.isLt
          if col p.1 then p.1 else p.2
        have h_endF_spec : ∀ k : Fin nF,
            endPosF k ∈ B ∧ col (endPosF k) = true ∧ find (fA (endPosF k)) = find (nA + k.val) := by
          intro k
          let p := mFixed[k.val]'k.isLt
          have hp_mem : p ∈ mFixed := List.getElem_mem k.isLt
          obtain ⟨hp1B, hp2B, _, hcol_ne, hp_part, _⟩ := hmF_sp.2.2.2.1 p hp_mem
          change (if col p.1 then p.1 else p.2) ∈ B ∧ col (if col p.1 then p.1 else p.2) = true ∧
            find (fA (if col p.1 then p.1 else p.2)) = find (nA + k.val)
          cases hcp1 : col p.1
          · have hcp2 : col p.2 = true := by
              cases h2 : col p.2
              · rw [hcp1, h2] at hcol_ne; exact absurd rfl hcol_ne
              · rfl
            have hf2 : find (fA p.2) = find (nA + k.val) := by
              rw [h_find_fix p.2 hp2B, (h_fixIdx_of_edge k).2]
            rw [if_neg Bool.false_ne_true]
            exact ⟨hp2B, hcp2, hf2⟩
          · have hf1 : find (fA p.1) = find (nA + k.val) := by
              rw [h_find_fix p.1 hp1B, (h_fixIdx_of_edge k).1]
            rw [if_pos rfl]
            exact ⟨hp1B, hcp1, hf1⟩
        apply Finset.card_bij (fun (k : Fin nF) _ => ⟨endPosF k, List.mem_toFinset.mpr (h_endF_spec k).1⟩)
        · intro k hk
          obtain ⟨_, hct, hf_eq⟩ := h_endF_spec k
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hct⟩,
            hf_eq.trans (Finset.mem_filter.mp hk).2⟩
        · intro k₁ _ k₂ _ heq
          have hval_eq : endPosF k₁ = endPosF k₂ := congrArg Subtype.val heq
          let x := endPosF k₁
          have hxB : x ∈ B := (h_endF_spec k₁).1
          obtain ⟨idx, _, huniq⟩ := (hmF_sp.2.2.2.2 x hxB).2.2.2.2
          have h1_end : (mFixed[k₁.val]'k₁.isLt).1 = x ∨ (mFixed[k₁.val]'k₁.isLt).2 = x := by
            dsimp only [x, endPosF]; cases col (mFixed[k₁.val]'k₁.isLt).1 <;> simp
          have h2_end : (mFixed[k₂.val]'k₂.isLt).1 = x ∨ (mFixed[k₂.val]'k₂.isLt).2 = x := by
            dsimp only [x]; rw [hval_eq]; dsimp only [endPosF]; cases col (mFixed[k₂.val]'k₂.isLt).1 <;> simp
          exact (huniq k₁ h1_end).trans (huniq k₂ h2_end).symm
        · intro x hx
          obtain ⟨hxBpos, hfr⟩ := Finset.mem_filter.mp hx
          have hxB : x.val ∈ B := List.mem_toFinset.mp x.2
          have hcx : col x.val = true := (Finset.mem_filter.mp hxBpos).2
          obtain ⟨k, hk_end, _⟩ := h_fixIdx_spec x.val hxB
          let p := mFixed[k.val]'k.isLt
          have hp_mem : p ∈ mFixed := List.getElem_mem k.isLt
          obtain ⟨_, _, _, hcol_ne, _⟩ := hmF_sp.2.2.2.1 p hp_mem
          have hend_x : endPosF k = x.val := by
            rcases hk_end with hp1 | hp2
            · dsimp only [endPosF]; change (if col p.1 then p.1 else p.2) = x.val; rw [hp1, hcx]; simp
            · have hcp1 : col p.1 = false := by
                cases h0 : col p.1
                · rfl
                · rw [hp2, hcx, h0] at hcol_ne; exact absurd rfl hcol_ne
              dsimp only [endPosF]; change (if col p.1 then p.1 else p.2) = x.val; rw [hcp1]; exact hp2
          have hfk : find (nA + k.val) = r := by
            have := (h_endF_spec k).2.2; rw [hend_x] at this; exact this.symm.trans hfr
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfk⟩, Subtype.ext hend_x⟩

      let edgeRoots := B.map (fun b => vRoot.getD (fA b) 0)
      have h_eCnt_eq : ∀ r : ℕ,
          (edgeRoots.filter (Nat.beq r)).length =
            2 * (Bpos.filter (fun x => find (fA x.val) = r)).card := by
        intro r
        dsimp only [edgeRoots]
        have hB_nd : B.Nodup := hB_pw.nodup
        have h_filt_nd : (B.filter (fun b => Nat.beq r (vRoot.getD (fA b) 0))).Nodup := hB_nd.filter _
        rw [List.filter_map, List.length_map]
        change (B.filter (fun b => Nat.beq r (vRoot.getD (fA b) 0))).length = _
        rw [← List.toFinset_card_of_nodup h_filt_nd]
        let S_all : Finset B.toFinset := Finset.univ.filter (fun x : B.toFinset => find (fA x.val) = r)
        have h_card_S_all : (B.filter (fun b => Nat.beq r (vRoot.getD (fA b) 0))).toFinset.card = S_all.card := by
          apply Finset.card_bij (fun b hb => ⟨b, List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hb)).1⟩)
          · intro b hb
            obtain ⟨hbB, hbeq⟩ := List.mem_filter.mp (List.mem_toFinset.mp hb)
            have hlt : fA b < nVerts := (h_fA_lt b hbB).2
            rw [h_vRoot_getD _ hlt 0] at hbeq
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Nat.eq_of_beq_eq_true hbeq).symm⟩
          · intro _ _ _ _ heq; exact congrArg Subtype.val heq
          · intro x hx
            have hxB : x.val ∈ B := List.mem_toFinset.mp x.2
            have hlt : fA x.val < nVerts := (h_fA_lt x.val hxB).2
            have hfr : find (fA x.val) = r := (Finset.mem_filter.mp hx).2
            refine ⟨x.val, ?_, rfl⟩
            rw [List.mem_toFinset, List.mem_filter, h_vRoot_getD _ hlt 0, hfr]
            exact ⟨hxB, Nat.beq_refl r⟩
        rw [h_card_S_all]
        let S_t := S_all.filter (fun x => col x.val = true)
        let S_f := S_all.filter (fun x => ¬ (col x.val = true))
        have h_split_S : S_all.card = S_t.card + S_f.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not S_all S_all _),
              Finset.filter_union_filter_not_eq]
        have h_St_eq : S_t = Bpos.filter (fun x => find (fA x.val) = r) := by
          ext x; simp [S_t, S_all, Bpos, and_comm]
        have h_Sf_eq : S_f.card = S_t.card := by
          symm
          apply Finset.card_bij (fun (x : B.toFinset) _ =>
            ⟨khPartner mFixed x.val, List.mem_toFinset.mpr ((hmF_sp.2.2.2.2 x.val (List.mem_toFinset.mp x.2)).1)⟩)
          · intro x hx
            obtain ⟨hxS, hcx⟩ := Finset.mem_filter.mp hx
            have hfr : find (fA x.val) = r := (Finset.mem_filter.mp hxS).2
            have hxB : x.val ∈ B := List.mem_toFinset.mp x.2
            have hp_sp := hmF_sp.2.2.2.2 x.val hxB
            have hfp : find (fA (khPartner mFixed x.val)) = r := by
              have := (h_cls_iff x.val hxB _ hp_sp.1).mpr (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl)))
              exact this.symm.trans hfr
            have hcp : ¬ (col (khPartner mFixed x.val) = true) := by rw [hp_sp.2.2.2.1, hcx]; simp
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfp⟩, hcp⟩
          · intro x₁ _ x₂ _ heq
            have hv_eq : khPartner mFixed x₁.val = khPartner mFixed x₂.val := congrArg Subtype.val heq
            have h1 := (hmF_sp.2.2.2.2 x₁.val (List.mem_toFinset.mp x₁.2)).2.2.1
            have h2 := (hmF_sp.2.2.2.2 x₂.val (List.mem_toFinset.mp x₂.2)).2.2.1
            ext; rw [← h1, hv_eq, h2]
          · intro y hy
            obtain ⟨hyS, hcy⟩ := Finset.mem_filter.mp hy
            have hfr : find (fA y.val) = r := (Finset.mem_filter.mp hyS).2
            have hyB : y.val ∈ B := List.mem_toFinset.mp y.2
            have hp_sp := hmF_sp.2.2.2.2 y.val hyB
            let x : B.toFinset := ⟨khPartner mFixed y.val, List.mem_toFinset.mpr hp_sp.1⟩
            have hcx : col x.val = true := by
              dsimp only [x]; rw [hp_sp.2.2.2.1]; cases h0 : col y.val <;> simp [h0] at hcy ⊢
            have hfx : find (fA x.val) = r := by
              have := (h_cls_iff y.val hyB x.val hp_sp.1).mpr (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl)))
              exact this.symm.trans hfr
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩, hcx⟩,
              Subtype.ext hp_sp.2.2.1⟩
        rw [h_split_S, h_Sf_eq, h_St_eq]
        omega

      let vCntOf (r : ℕ) : ℕ := ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
      let eCntOf (r : ℕ) : ℕ := (edgeRoots.filter (Nat.beq r)).length
      have h_vCnt_4 : ∀ r : ℕ,
          vCntOf r =
            (Finset.univ.filter (fun i : Fin nA => find i.val = r)).card +
            (Bpos.filter (fun x => find (fA x.val) = r)).card +
            (Finset.univ.filter (fun i : Fin nBot => find (nA + nF + i.val) = r)).card +
            (Finset.univ.filter (fun j : Fin nTop => find (nA + nF + nBot + j.val) = r)).card := by
        intro r
        dsimp only [vCntOf, nVerts]
        rw [List.range_add, List.range_add, List.range_add]
        simp only [List.filter_append, List.length_append, List.filter_map, List.length_map]
        have h1 : (Finset.univ.filter (fun i : Fin nA => find i.val = r)).card =
            ((List.range nA).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length := by
          rw [← h_card_fin_filter_range]; congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [h_vRoot_getD i.val (by omega) 0, Nat.beq_eq]
        have h2 : (Bpos.filter (fun x => find (fA x.val) = r)).card =
            ((List.range nF).filter ((fun v => Nat.beq (vRoot.getD v 0) r) ∘ fun x => nA + x)).length := by
          rw [← h_block2_card r, ← h_card_fin_filter_range]; congr 1; ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
          rw [h_vRoot_getD (nA + k.val) (by omega) 0, Nat.beq_eq]
        have h3 : (Finset.univ.filter (fun i : Fin nBot => find (nA + nF + i.val) = r)).card =
            ((List.range nBot).filter ((fun v => Nat.beq (vRoot.getD v 0) r) ∘ fun x => nA + nF + x)).length := by
          rw [← h_card_fin_filter_range]; congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
          rw [h_vRoot_getD (nA + nF + i.val) (by omega) 0, Nat.beq_eq]
        have h4 : (Finset.univ.filter (fun j : Fin nTop => find (nA + nF + nBot + j.val) = r)).card =
            ((List.range nTop).filter ((fun v => Nat.beq (vRoot.getD v 0) r) ∘ fun x => nA + nF + nBot + x)).length := by
          rw [← h_card_fin_filter_range]; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
          rw [h_vRoot_getD (nA + nF + nBot + j.val) (by omega) 0, Nat.beq_eq]
        rw [h1, h2, h3, h4]

      have h_comp_genus : ∀ r ∈ roots, ∃ g : ℕ, vCntOf r + 2 * g = eCntOf r + 2 := by
        intro r hr
        obtain ⟨hr_lt, hfr⟩ := (h_roots_mem r).mp hr
        obtain ⟨hrepB, hrep_f⟩ := h_repPtCP_spec r hr_lt
        have hex_B : ∃ x0 ∈ B, find (fA x0) = r := ⟨repPtCP r, hrepB, hrep_f.trans hfr⟩
        obtain ⟨g, hg⟩ := h_three_genus B col hBip mA0 mA1 mFixed hmA0 hmA1 hmFix (fun x => find (fA x)) r hex_B h_cls_iff
        have hc_α : Fintype.card { i : Fin nA // find (fA ((cA.getD i.val []).headD 0)) = r } =
            (Finset.univ.filter (fun i : Fin nA => find i.val = r)).card := by
          rw [Fintype.card_subtype]; congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hm := h_headD_mem _ 0 (hcA.2.2.1 i.val i.isLt).1
          have hB := ((hcA.2.2.1 i.val i.isLt).2.2 _ hm).1
          have hidx : i.val = fA ((cA.getD i.val []).headD 0) := ((hcA.2.2.2.1 _ hB).2.2 i.val i.isLt).mp hm
          rw [← hidx]
        have hc_β : Fintype.card { j : Fin nTop // find (fA ((cTop.getD j.val []).headD 0)) = r } =
            (Finset.univ.filter (fun j : Fin nTop => find (nA + nF + nBot + j.val) = r)).card := by
          rw [Fintype.card_subtype]; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hm := h_headD_mem _ 0 (hcTop.2.2.1 j.val j.isLt).1
          rw [← h_find_top j.val j.isLt _ hm]
        have hc_βα : Fintype.card { k : Fin nBot // find (fA ((cBot.getD k.val []).headD 0)) = r } =
            (Finset.univ.filter (fun k : Fin nBot => find (nA + nF + k.val) = r)).card := by
          rw [Fintype.card_subtype]; congr 1; ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hm := h_headD_mem _ 0 (hcBot.2.2.1 k.val k.isLt).1
          rw [← h_find_bot k.val k.isLt _ hm]
        have hv := h_vCnt_4 r
        have he : eCntOf r = 2 * (Bpos.filter (fun x => find (fA x.val) = r)).card := h_eCnt_eq r
        dsimp only [nA, nBot, nTop, cA, cBot, cTop, Bpos] at hc_α hc_β hc_βα hg hv he
        rw [hc_α, hc_β, hc_βα] at hg
        refine ⟨g, ?_⟩
        rw [hv, he]
        omega

      let compIdx (v : ℕ) (hv : v < nVerts) : Fin roots.length :=
        ⟨roots.idxOf (find v), List.idxOf_lt_length_of_mem (h_find_mem_roots v hv)⟩
      have h_roots_compIdx : ∀ (v : ℕ) (hv : v < nVerts),
          roots[(compIdx v hv).val]'(compIdx v hv).isLt = find v :=
        fun v hv => List.getElem_idxOf (compIdx v hv).isLt
      have h_compIdx_eq_iff : ∀ (u : ℕ) (hu : u < nVerts) (v : ℕ) (hv : v < nVerts),
          compIdx u hu = compIdx v hv ↔ find u = find v := by
        intro u hu v hv; constructor
        · intro heq; have h1 := h_roots_compIdx u hu; have h2 := h_roots_compIdx v hv; rw [heq] at h1; exact h1.symm.trans h2
        · intro hfeq; ext; dsimp only [compIdx]; rw [hfeq]

      let gOfRoot (r : ℕ) : ℕ := ((2 + eCntOf r) - vCntOf r) >>> 1
      let S_cp : PolarSurface (Fin nA ⊕ (Fin nBot ⊕ Fin nTop)) :=
        { nComps := roots.length
          g := fun idx => gOfRoot (roots[idx.val]'idx.isLt)
          d := fun _ => 0
          compOf := Sum.elim
            (fun i => compIdx i.val (by have := i.isLt; omega))
            (Sum.elim
              (fun i => compIdx (nA + nF + i.val) (by have := i.isLt; omega))
              (fun j => compIdx (nA + nF + nBot + j.val) (by have := j.isLt; omega)))
          pol := Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (fun _ => false)) }
      let ptComp : B.toFinset → Fin S_cp.nComps := fun x =>
        compIdx (fA x.val) (h_fA_lt x.val (List.mem_toFinset.mp x.2)).2

      have h_ptComp_surj : Function.Surjective ptComp := by
        intro idx
        let r := roots[idx.val]'idx.isLt
        obtain ⟨hr_lt, hfr⟩ := (h_roots_mem r).mp (List.getElem_mem idx.isLt)
        obtain ⟨hrepB, hrep_f⟩ := h_repPtCP_spec r hr_lt
        refine ⟨⟨repPtCP r, List.mem_toFinset.mpr hrepB⟩, ?_⟩
        ext; dsimp only [ptComp, compIdx]; rw [hrep_f, hfr]
        exact h_idxOf_getElem roots h_roots_nodup idx

      have h_ptComp_iff : ∀ x y : B.toFinset, ptComp x = ptComp y ↔ Relation.EqvGen Rcp x.val y.val := by
        intro x y
        exact (h_compIdx_eq_iff (fA x.val) (h_fA_lt x.val (List.mem_toFinset.mp x.2)).2
          (fA y.val) (h_fA_lt y.val (List.mem_toFinset.mp y.2)).2).trans
          (h_cls_iff x.val (List.mem_toFinset.mp x.2) y.val (List.mem_toFinset.mp y.2))

      have h_comp_cA : ∀ (i : Fin nA) (x : B.toFinset),
          x.val ∈ cA.getD i.val [] → S_cp.compOf (Sum.inl i) = ptComp x := by
        intro i x hx_mem
        have hxB : x.val ∈ B := List.mem_toFinset.mp x.2
        have hi_eq : i.val = fA x.val := ((hcA.2.2.2.1 x.val hxB).2.2 i.val i.isLt).mp hx_mem
        ext
        simp only [S_cp, ptComp, compIdx, Sum.elim_inl, hi_eq]

      have h_comp_cBot : ∀ (i : Fin nBot) (x : B.toFinset),
          x.val ∈ cBot.getD i.val [] → S_cp.compOf (Sum.inr (Sum.inl i)) = ptComp x := by
        intro i x hx_mem
        ext
        simp only [S_cp, ptComp, compIdx, Sum.elim_inr, Sum.elim_inl]
        rw [h_find_bot i.val i.isLt x.val hx_mem]

      have h_comp_cTop : ∀ (j : Fin nTop) (x : B.toFinset),
          x.val ∈ cTop.getD j.val [] → S_cp.compOf (Sum.inr (Sum.inr j)) = ptComp x := by
        intro j x hx_mem
        ext
        simp only [S_cp, ptComp, compIdx, Sum.elim_inr]
        rw [h_find_top j.val j.isLt x.val hx_mem]

      have h_chi_S : ∀ idx : Fin S_cp.nComps,
          polarChiPunc S_cp idx =
            - ((Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ ptComp x = idx)).card : ℤ) := by
        intro idx
        let r := roots[idx.val]'idx.isLt
        have hr_mem : r ∈ roots := List.getElem_mem idx.isLt
        obtain ⟨g, hg⟩ := h_comp_genus r hr_mem
        have h_twoG_eq : (2 + eCntOf r) - vCntOf r = 2 * g := by omega
        have h_g_eq : S_cp.g idx = g := by
          dsimp only [S_cp, gOfRoot]
          change ((2 + eCntOf r) - vCntOf r) >>> 1 = g
          rw [h_twoG_eq, Nat.shiftRight_eq_div_pow]; omega
        have h_comp_iff_r : ∀ (v : ℕ) (hv : v < nVerts), compIdx v hv = idx ↔ find v = r := by
          intro v hv; constructor
          · intro heq; have := h_roots_compIdx v hv; rw [heq] at this; exact this.symm
          · intro hfv; ext; dsimp only [compIdx]; rw [hfv]; exact h_idxOf_getElem roots h_roots_nodup idx
        unfold polarChiPunc
        rw [h_card_filter_sum, h_card_filter_sum, h_g_eq]
        have hc1 : (Finset.univ.filter (fun x : Fin nA => S_cp.compOf (Sum.inl x) = idx)).card =
            (Finset.univ.filter (fun x : Fin nA => find x.val = r)).card := by
          congr 1; ext x; simp [S_cp, h_comp_iff_r _ _]
        have hc2 : (Finset.univ.filter (fun x : Fin nBot => S_cp.compOf (Sum.inr (Sum.inl x)) = idx)).card =
            (Finset.univ.filter (fun x : Fin nBot => find (nA + nF + x.val) = r)).card := by
          congr 1; ext x; simp [S_cp, h_comp_iff_r _ _]
        have hc3 : (Finset.univ.filter (fun x : Fin nTop => S_cp.compOf (Sum.inr (Sum.inr x)) = idx)).card =
            (Finset.univ.filter (fun x : Fin nTop => find (nA + nF + nBot + x.val) = r)).card := by
          congr 1; ext x; simp [S_cp, h_comp_iff_r _ _]
        have h_bpos_eq : (Finset.univ.filter (fun x : B.toFinset => col x.val = true ∧ ptComp x = idx)).card =
            (Bpos.filter (fun x => find (fA x.val) = r)).card := by
          congr 1; ext x
          simp only [Bpos, Finset.mem_filter, Finset.mem_univ, true_and, ptComp]
          exact and_congr_right' (h_comp_iff_r _ (h_fA_lt x.val (List.mem_toFinset.mp x.2)).2)
        have hv := h_vCnt_4 r
        have he : eCntOf r = 2 * (Bpos.filter (fun x => find (fA x.val) = r)).card := h_eCnt_eq r
        rw [hc1, hc2, hc3, h_bpos_eq]
        omega

      let evalPairLc (L : List (ℕ × ℕ × ℕ)) (b0 b1 : ℕ) : ℚ :=
        ((L.filter (fun tr => Nat.beq tr.1 b0 && Nat.beq tr.2.1 b1)).map (fun tr => (tr.2.2 : ℚ))).sum
      have h_eval2_append : ∀ L₁ L₂ b0 b1,
          evalPairLc (L₁ ++ L₂) b0 b1 = evalPairLc L₁ b0 b1 + evalPairLc L₂ b0 b1 := by
        intro L₁ L₂ b0 b1; simp [evalPairLc, List.filter_append, List.map_append, List.sum_append]
      have h_eval2_flatMap : ∀ {α : Type} (xs : List α) (F : α → List (ℕ × ℕ × ℕ)) (b0 b1 : ℕ),
          evalPairLc (xs.flatMap F) b0 b1 = (xs.map (fun x => evalPairLc (F x) b0 b1)).sum := by
        intro α xs F b0 b1; induction xs with
        | nil => simp [evalPairLc]
        | cons x xs ih => simp [List.flatMap_cons, h_eval2_append, ih]

      have h_shift_eval2 : ∀ (entries : List (ℕ × ℕ × ℕ))
          (U0_prev Cap_r s0 T0_prev T0_r U1_prev Cup_r s1 T1_prev T1_r : Finset ℕ) (wt : ℕ),
          Disjoint U0_prev Cap_r → Disjoint U1_prev Cup_r →
          (∀ tr ∈ entries, (∃ a0 ⊆ U0_prev, tr.1 = bitMask a0) ∧ (∃ a1 ⊆ U1_prev, tr.2.1 = bitMask a1)) →
          s0 ⊆ Cap_r → T0_prev ⊆ U0_prev → T0_r ⊆ Cap_r →
          s1 ⊆ Cup_r → T1_prev ⊆ U1_prev → T1_r ⊆ Cup_r →
          evalPairLc (entries.map (fun (b0, b1, w0) => (b0 + bitMask s0, b1 + bitMask s1, w0 * wt)))
            (bitMask (T0_prev ∪ T0_r)) (bitMask (T1_prev ∪ T1_r)) =
          if s0 = T0_r ∧ s1 = T1_r then evalPairLc entries (bitMask T0_prev) (bitMask T1_prev) * (wt : ℚ) else 0 := by
        intro entries U0_prev Cap_r s0 T0_prev T0_r U1_prev Cup_r s1 T1_prev T1_r wt
          hdisj0 hdisj1 hent hs0 hT0p hT0r hs1 hT1p hT1r
        have h_split_iff : ∀ {U O s Tp Tr : Finset ℕ}, Disjoint U O → s ⊆ O → Tp ⊆ U → Tr ⊆ O →
            ∀ a ⊆ U, bitMask a + bitMask s = bitMask (Tp ∪ Tr) ↔ a = Tp ∧ s = Tr := by
          intro U O s Tp Tr hd hs hTp hTr a ha
          have hda : Disjoint a s := Finset.disjoint_of_subset_left ha (Finset.disjoint_of_subset_right hs hd)
          rw [← h_mask_union a s hda, h_mask_inj]
          constructor
          · intro heq; refine ⟨?_, ?_⟩ <;> ext x <;> constructor
            · intro hxa; have hx_r : x ∈ Tp ∪ Tr := heq ▸ Finset.mem_union_left _ hxa
              rcases Finset.mem_union.mp hx_r with h | h
              · exact h
              · exact absurd (hTr h) (Finset.disjoint_left.mp hd (ha hxa))
            · intro hxTp; have hx_l : x ∈ a ∪ s := heq.symm ▸ Finset.mem_union_left _ hxTp
              rcases Finset.mem_union.mp hx_l with h | h
              · exact h
              · exact absurd (hs h) (Finset.disjoint_left.mp hd (hTp hxTp))
            · intro hxs; have hx_r : x ∈ Tp ∪ Tr := heq ▸ Finset.mem_union_right _ hxs
              rcases Finset.mem_union.mp hx_r with h | h
              · exact absurd (hs hxs) (Finset.disjoint_left.mp hd (hTp h))
              · exact h
            · intro hxTr; have hx_l : x ∈ a ∪ s := heq.symm ▸ Finset.mem_union_right _ hxTr
              rcases Finset.mem_union.mp hx_l with h | h
              · exact absurd (hTr hxTr) (Finset.disjoint_left.mp hd (ha h))
              · exact h
          · rintro ⟨rfl, rfl⟩; rfl
        have h_pred : ∀ tr ∈ entries,
            (Nat.beq (tr.1 + bitMask s0) (bitMask (T0_prev ∪ T0_r)) &&
             Nat.beq (tr.2.1 + bitMask s1) (bitMask (T1_prev ∪ T1_r))) =
            ((Nat.beq tr.1 (bitMask T0_prev) && Nat.beq tr.2.1 (bitMask T1_prev)) &&
             decide (s0 = T0_r ∧ s1 = T1_r)) := by
          intro tr htr
          obtain ⟨⟨a0, ha0, htr1⟩, ⟨a1, ha1, htr2⟩⟩ := hent tr htr
          have hi0 := h_split_iff hdisj0 hs0 hT0p hT0r a0 ha0
          have hi1 := h_split_iff hdisj1 hs1 hT1p hT1r a1 ha1
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq]
          rw [htr1, htr2, hi0, hi1, h_mask_inj, h_mask_inj]
          tauto
        dsimp only [evalPairLc]
        rw [List.filter_map]
        have h_fcongr : entries.filter
            ((fun tr : ℕ × ℕ × ℕ => Nat.beq tr.1 (bitMask (T0_prev ∪ T0_r)) &&
              Nat.beq tr.2.1 (bitMask (T1_prev ∪ T1_r))) ∘
              fun (b0, b1, w0) => (b0 + bitMask s0, b1 + bitMask s1, w0 * wt)) =
            entries.filter (fun tr => (Nat.beq tr.1 (bitMask T0_prev) && Nat.beq tr.2.1 (bitMask T1_prev)) &&
              decide (s0 = T0_r ∧ s1 = T1_r)) :=
          List.filter_congr (fun tr htr => h_pred tr htr)
        rw [h_fcongr]
        split_ifs with h_both
        · rcases h_both with ⟨rfl, rfl⟩
          simp only [and_self, decide_true, Bool.and_true, List.map_map,
            Function.comp_def, Nat.cast_mul, List.sum_map_mul_right]
        · simp [h_both]

      let capsOf (r : ℕ) : List ℕ := (List.range nBot).filter (fun i => Nat.beq (vRoot.getD (nA + nF + i) 0) r)
      let cupsOf (r : ℕ) : List ℕ := (List.range nTop).filter (fun j => Nat.beq (vRoot.getD (nA + nF + nBot + j) 0) r)
      let Cap_set (r : ℕ) : Finset ℕ := (capsOf r).toFinset
      let Cup_set (r : ℕ) : Finset ℕ := (cupsOf r).toFinset
      have h_Cap_sub : ∀ r, Cap_set r ⊆ Finset.range nBot := by
        intro r i hi; rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hi; exact Finset.mem_range.mpr hi.1
      have h_Cup_sub : ∀ r, Cup_set r ⊆ Finset.range nTop := by
        intro r j hj; rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hj; exact Finset.mem_range.mpr hj.1
      have h_Cap_disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (Cap_set r₁) (Cap_set r₂) := by
        intro r₁ r₂ hne; rw [Finset.disjoint_left]; intro i h1 h2
        rw [List.mem_toFinset, List.mem_filter] at h1 h2
        exact hne ((Nat.eq_of_beq_eq_true h1.2).symm.trans (Nat.eq_of_beq_eq_true h2.2))
      have h_Cup_disj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (Cup_set r₁) (Cup_set r₂) := by
        intro r₁ r₂ hne; rw [Finset.disjoint_left]; intro j h1 h2
        rw [List.mem_toFinset, List.mem_filter] at h1 h2
        exact hne ((Nat.eq_of_beq_eq_true h1.2).symm.trans (Nat.eq_of_beq_eq_true h2.2))

      have h_fold_cp : ∀ (mA : ℕ),
          let stepCP := fun (entries : List (ℕ × ℕ × ℕ)) (r : ℕ) =>
            if entries.isEmpty then []
            else
              let vCnt := ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
              let eCnt := (edgeRoots.filter (Nat.beq r)).length
              if Nat.blt (2 + eCnt) vCnt then []
              else
                let twoG := (2 + eCnt) - vCnt
                if !Nat.beq (twoG &&& 1) 0 then []
                else
                  let g := twoG >>> 1
                  let aDots := khSumNatList ((List.range nA).filterMap (fun i =>
                    if Nat.beq (vRoot.getD i 0) r && khTestBit mA i then some 1 else none))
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
          ∀ (rs : List ℕ), rs.Nodup → (∀ r ∈ rs, r ∈ roots) →
            let U0_rs := rs.toFinset.biUnion Cap_set
            let U1_rs := rs.toFinset.biUnion Cup_set
            (∀ tr ∈ rs.foldl stepCP [(0, 0, 1)],
              (∃ s0 ⊆ U0_rs, tr.1 = bitMask s0) ∧
              (∃ s1 ⊆ U1_rs, tr.2.1 = bitMask s1) ∧
              0 < tr.2.2) ∧
            (∀ T0 ⊆ Finset.range nBot, ∀ T1 ⊆ Finset.range nTop,
              evalPairLc (rs.foldl stepCP [(0, 0, 1)]) (bitMask (T0 ∩ U0_rs)) (bitMask (T1 ∩ U1_rs)) =
                (rs.map (fun r =>
                  if hr : r ∈ roots then
                    polarCompWeight S_cp ⟨roots.idxOf r, List.idxOf_lt_length_of_mem hr⟩
                      (Sum.elim (maskBits mA) (Sum.elim (maskBits (bitMask T0)) (maskBits (bitMask T1))))
                  else 1)).prod) := by
        intro mA stepCP rs
        induction rs using List.reverseRecOn with
        | nil =>
            intro _ _
            refine ⟨?_, ?_⟩
            · intro tr htr; rcases List.mem_singleton.mp htr with rfl
              exact ⟨⟨∅, Finset.empty_subset _, rfl⟩, ⟨∅, Finset.empty_subset _, rfl⟩, Nat.zero_lt_one⟩
            · intro T0 _ T1 _
              have h0 : T0 ∩ (([] : List ℕ).toFinset.biUnion Cap_set) = ∅ := by simp
              have h1 : T1 ∩ (([] : List ℕ).toFinset.biUnion Cup_set) = ∅ := by simp
              rw [h0, h1]; simp [evalPairLc, bitMask]
        | append_singleton rs r ih =>
            intro hrs_nd hrs_sub
            rw [List.nodup_append] at hrs_nd
            have hr_not_in : r ∉ rs := fun hm => hrs_nd.2.2 r hm r List.mem_cons_self rfl
            have hr_in_roots : r ∈ roots := hrs_sub r (List.mem_append_right _ List.mem_cons_self)
            have hrs_only : ∀ x ∈ rs, x ∈ roots := fun x hx => hrs_sub x (List.mem_append_left _ hx)
            obtain ⟨ih_supp, ih_eval⟩ := ih hrs_nd.1 hrs_only
            let U0_prev := rs.toFinset.biUnion Cap_set
            let U1_prev := rs.toFinset.biUnion Cup_set
            let entries := rs.foldl stepCP [(0, 0, 1)]
            have h_U0_eq : (rs ++ [r]).toFinset.biUnion Cap_set = U0_prev ∪ Cap_set r := by ext x; simp [U0_prev, or_comm]
            have h_U1_eq : (rs ++ [r]).toFinset.biUnion Cup_set = U1_prev ∪ Cup_set r := by ext x; simp [U1_prev, or_comm]
            have h_U0_disj : Disjoint U0_prev (Cap_set r) := by
              rw [Finset.disjoint_left]; intro x hxU hxO; dsimp only [U0_prev] at hxU; rw [Finset.mem_biUnion] at hxU
              obtain ⟨r', hr'tf, hxO'⟩ := hxU
              exact Finset.disjoint_left.mp (h_Cap_disj r' r (fun heq => hr_not_in (heq ▸ List.mem_toFinset.mp hr'tf))) hxO' hxO
            have h_U1_disj : Disjoint U1_prev (Cup_set r) := by
              rw [Finset.disjoint_left]; intro x hxU hxO; dsimp only [U1_prev] at hxU; rw [Finset.mem_biUnion] at hxU
              obtain ⟨r', hr'tf, hxO'⟩ := hxU
              exact Finset.disjoint_left.mp (h_Cup_disj r' r (fun heq => hr_not_in (heq ▸ List.mem_toFinset.mp hr'tf))) hxO' hxO
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

            obtain ⟨g, hg⟩ := h_comp_genus r hr_in_roots
            have h_not_blt : Nat.blt (2 + eCntOf r) (vCntOf r) = false := by
              rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; omega
            have h_twoG_eq : (2 + eCntOf r) - vCntOf r = 2 * g := by omega
            have h_even_ok : (!Nat.beq (((2 + eCntOf r) - vCntOf r) &&& 1) 0) = false := by
              rw [h_twoG_eq, Nat.and_one_is_mod, Nat.mul_mod_right]; rfl
            have h_g_shift : ((2 + eCntOf r) - vCntOf r) >>> 1 = g := by
              rw [h_twoG_eq, Nat.shiftRight_eq_div_pow]; omega
            let idx_r : Fin S_cp.nComps := ⟨roots.idxOf r, List.idxOf_lt_length_of_mem hr_in_roots⟩
            have h_roots_idx_r : roots[idx_r.val]'idx_r.isLt = r := List.getElem_idxOf idx_r.isLt
            have h_Sg : S_cp.g idx_r = g := by dsimp only [S_cp, gOfRoot]; rw [h_roots_idx_r, h_g_shift]
            have h_comp_iff_r : ∀ (v : ℕ) (hv : v < nVerts), compIdx v hv = idx_r ↔ find v = r := by
              intro v hv; constructor
              · intro heq; have := h_roots_compIdx v hv; rw [heq, h_roots_idx_r] at this; exact this.symm
              · intro hfv; ext; dsimp only [compIdx, idx_r]; rw [hfv]

            let aDots := khSumNatList ((List.range nA).filterMap (fun i =>
              if Nat.beq (vRoot.getD i 0) r && khTestBit mA i then some 1 else none))
            have h_aDots_card : aDots =
                (Finset.univ.filter (fun i : Fin nA => find i.val = r ∧ khTestBit mA i.val = true)).card := by
              dsimp only [aDots]
              rw [h_sum_nat, h_filterMap_one, ← h_card_fin_filter_range]
              congr 1; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
              rw [h_vRoot_getD i.val (by have := i.isLt; omega) 0, Nat.beq_eq]

            have h_caps_nd : (capsOf r).Nodup := List.Nodup.filter _ List.nodup_range
            have h_cups_nd : (cupsOf r).Nodup := List.Nodup.filter _ List.nodup_range
            have h_allCaps_r : khSumNatList ((capsOf r).map (fun i => 1 <<< i)) = bitMask (Cap_set r) :=
              h_allOnes_eq_mask (capsOf r) h_caps_nd
            have h_wt_pos : 0 < (1 <<< g) := by rw [h_shift_one]; exact Nat.two_pow_pos g

            have h_prod_choices : ∀ (choices : List (ℕ × ℕ × ℕ)) (b0 b1 : ℕ),
                evalPairLc (if choices.isEmpty then [] else
                  entries.flatMap (fun (b0_0, b1_0, w0) =>
                    choices.map (fun (c0, c1, wc) => (b0_0 + c0, b1_0 + c1, w0 * wc)))) b0 b1 =
                (choices.map (fun ch =>
                  evalPairLc (entries.map (fun (b0_0, b1_0, w0) => (b0_0 + ch.1, b1_0 + ch.2.1, w0 * ch.2.2))) b0 b1)).sum := by
              intro choices b0 b1
              have h_rm_if : (if choices.isEmpty then [] else
                  entries.flatMap (fun (b0_0, b1_0, w0) =>
                    choices.map (fun (c0, c1, wc) => (b0_0 + c0, b1_0 + c1, w0 * wc)))) =
                  entries.flatMap (fun (b0_0, b1_0, w0) =>
                    choices.map (fun (c0, c1, wc) => (b0_0 + c0, b1_0 + c1, w0 * wc))) := by
                by_cases hc : choices.isEmpty = true
                · rw [if_pos hc, List.isEmpty_iff.mp hc]; simp
                · rw [if_neg hc]
              rw [h_rm_if, h_eval2_flatMap]
              have h_swap_sum : ∀ (es : List (ℕ × ℕ × ℕ)),
                  (es.map (fun e => evalPairLc (choices.map (fun ch => (e.1 + ch.1, e.2.1 + ch.2.1, e.2.2 * ch.2.2))) b0 b1)).sum =
                  (choices.map (fun ch => evalPairLc (es.map (fun e => (e.1 + ch.1, e.2.1 + ch.2.1, e.2.2 * ch.2.2))) b0 b1)).sum := by
                intro es; induction es with
                | nil => simp [evalPairLc]
                | cons e es ihe =>
                    rw [List.map_cons, List.sum_cons, ihe]
                    have h_cons_ch : ∀ cs : List (ℕ × ℕ × ℕ),
                        evalPairLc (cs.map (fun ch => (e.1 + ch.1, e.2.1 + ch.2.1, e.2.2 * ch.2.2))) b0 b1 +
                          (cs.map (fun ch => evalPairLc (es.map (fun e' => (e'.1 + ch.1, e'.2.1 + ch.2.1, e'.2.2 * ch.2.2))) b0 b1)).sum =
                        (cs.map (fun ch => evalPairLc ((e :: es).map (fun e' => (e'.1 + ch.1, e'.2.1 + ch.2.1, e'.2.2 * ch.2.2))) b0 b1)).sum := by
                      intro cs; induction cs with
                      | nil => simp [evalPairLc]
                      | cons ch cs ihc =>
                          have h1 : (ch :: cs).map (fun c => (e.1 + c.1, e.2.1 + c.2.1, e.2.2 * c.2.2)) =
                              [(e.1 + ch.1, e.2.1 + ch.2.1, e.2.2 * ch.2.2)] ++ cs.map (fun c => (e.1 + c.1, e.2.1 + c.2.1, e.2.2 * c.2.2)) := rfl
                          have h2 : ((e :: es).map (fun e' => (e'.1 + ch.1, e'.2.1 + ch.2.1, e'.2.2 * ch.2.2))) =
                              [(e.1 + ch.1, e.2.1 + ch.2.1, e.2.2 * ch.2.2)] ++ es.map (fun e' => (e'.1 + ch.1, e'.2.1 + ch.2.1, e'.2.2 * ch.2.2)) := rfl
                          rw [h1, h_eval2_append, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, h2, h_eval2_append, ← ihc]
                          ring
                    exact h_cons_ch choices
              exact h_swap_sum entries

            refine ⟨?_, ?_⟩
            · rw [h_U0_eq, h_U1_eq]
              intro tr htr
              dsimp only [stepCP] at htr
              by_cases h_emp : entries.isEmpty = true
              · rw [if_pos h_emp] at htr; simp at htr
              · rw [if_neg h_emp] at htr
                change tr ∈ (if Nat.blt (2 + eCntOf r) (vCntOf r) then [] else _) at htr
                rw [h_not_blt, if_neg Bool.false_ne_true] at htr
                rw [h_even_ok, if_neg Bool.false_ne_true] at htr
                rw [h_g_shift] at htr
                change tr ∈ (if Nat.ble 2 (aDots + g) then [] else _) at htr
                by_cases hble2 : Nat.ble 2 (aDots + g) = true
                · rw [if_pos hble2] at htr; simp at htr
                · rw [if_neg hble2] at htr
                  let choices : List (ℕ × ℕ × ℕ) :=
                    if Nat.beq (aDots + g) 1 then [(khSumNatList ((capsOf r).map (fun i => 1 <<< i)), 0, 1 <<< g)]
                    else
                      (capsOf r).map (fun i => (khSumNatList ((capsOf r).map (fun k => 1 <<< k)) - (1 <<< i), 0, 1 <<< g)) ++
                      (cupsOf r).map (fun j => (khSumNatList ((capsOf r).map (fun k => 1 <<< k)), 1 <<< j, 1 <<< g))
                  have h_ch_spec : ∀ ch ∈ choices,
                      (∃ c0_s ⊆ Cap_set r, ch.1 = bitMask c0_s) ∧
                      (∃ c1_s ⊆ Cup_set r, ch.2.1 = bitMask c1_s) ∧
                      0 < ch.2.2 := by
                    intro ch hch
                    dsimp only [choices] at hch
                    split_ifs at hch with hbd1
                    · rcases List.mem_singleton.mp hch with rfl
                      exact ⟨⟨Cap_set r, Finset.Subset.refl _, h_allCaps_r⟩, ⟨∅, Finset.empty_subset _, rfl⟩, h_wt_pos⟩
                    · rcases List.mem_append.mp hch with hcap | hcup
                      · obtain ⟨i, hi_in, rfl⟩ := List.mem_map.mp hcap
                        have hi_C : i ∈ Cap_set r := List.mem_toFinset.mpr hi_in
                        refine ⟨⟨(Cap_set r).erase i, Finset.erase_subset _ _, ?_⟩, ⟨∅, Finset.empty_subset _, rfl⟩, h_wt_pos⟩
                        rw [h_allCaps_r, h_mask_erase (Cap_set r) i hi_C]
                      · obtain ⟨j, hj_in, rfl⟩ := List.mem_map.mp hcup
                        have hj_C : j ∈ Cup_set r := List.mem_toFinset.mpr hj_in
                        refine ⟨⟨Cap_set r, Finset.Subset.refl _, h_allCaps_r⟩, ⟨{j}, Finset.singleton_subset_iff.mpr hj_C, ?_⟩, h_wt_pos⟩
                        dsimp only [bitMask]; rw [Finset.sum_singleton, h_shift_one]
                  change tr ∈ (if choices.isEmpty then [] else _) at htr
                  by_cases hch_emp : choices.isEmpty = true
                  · rw [if_pos hch_emp] at htr; simp at htr
                  · rw [if_neg hch_emp, List.mem_flatMap] at htr
                    obtain ⟨⟨b0_0, b1_0, w0⟩, he_in, htr_m⟩ := htr
                    obtain ⟨⟨c0, c1, wc⟩, hch_in, rfl⟩ := List.mem_map.mp htr_m
                    obtain ⟨⟨a0, ha0, hb0_eq⟩, ⟨a1, ha1, hb1_eq⟩, hw0_pos⟩ := ih_supp (b0_0, b1_0, w0) he_in
                    obtain ⟨⟨s0, hs0, hc0_eq⟩, ⟨s1, hs1, hc1_eq⟩, hwc_pos⟩ := h_ch_spec (c0, c1, wc) hch_in
                    have hd0 : Disjoint a0 s0 := Finset.disjoint_of_subset_left ha0 (Finset.disjoint_of_subset_right hs0 h_U0_disj)
                    have hd1 : Disjoint a1 s1 := Finset.disjoint_of_subset_left ha1 (Finset.disjoint_of_subset_right hs1 h_U1_disj)
                    refine ⟨⟨a0 ∪ s0, Finset.union_subset_union ha0 hs0, ?_⟩,
                            ⟨a1 ∪ s1, Finset.union_subset_union ha1 hs1, ?_⟩,
                            Nat.mul_pos hw0_pos hwc_pos⟩
                    · dsimp only at hb0_eq hc0_eq ⊢; rw [hb0_eq, hc0_eq, h_mask_union a0 s0 hd0]
                    · dsimp only at hb1_eq hc1_eq ⊢; rw [hb1_eq, hc1_eq, h_mask_union a1 s1 hd1]
            · intro T0 hT0_sub T1 hT1_sub
              rw [h_U0_eq, h_U1_eq, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
                  dif_pos hr_in_roots]
              rw [Finset.inter_union_distrib_left T0 U0_prev (Cap_set r),
                  Finset.inter_union_distrib_left T1 U1_prev (Cup_set r)]
              let assign : Fin nA ⊕ (Fin nBot ⊕ Fin nTop) → Bool :=
                Sum.elim (maskBits mA) (Sum.elim (maskBits (bitMask T0)) (maskBits (bitMask T1)))
              have h_zeros_r : polarCompZeros S_cp idx_r assign =
                  aDots + (Cap_set r \ (T0 ∩ Cap_set r)).card + (T1 ∩ Cup_set r).card := by
                unfold polarCompZeros
                rw [h_card_filter_sum, h_card_filter_sum, h_aDots_card, add_assoc]
                have hz1 : (Finset.univ.filter (fun i : Fin nA =>
                    S_cp.compOf (Sum.inl i) = idx_r ∧ assign (Sum.inl i) ≠ S_cp.pol (Sum.inl i))).card =
                    (Finset.univ.filter (fun i : Fin nA => find i.val = r ∧ khTestBit mA i.val = true)).card := by
                  congr 1; ext i; simp [S_cp, assign, maskBits, h_comp_iff_r _ _]
                have hz2 : (Finset.univ.filter (fun i : Fin nBot =>
                    S_cp.compOf (Sum.inr (Sum.inl i)) = idx_r ∧
                      assign (Sum.inr (Sum.inl i)) ≠ S_cp.pol (Sum.inr (Sum.inl i)))).card =
                    (Cap_set r \ (T0 ∩ Cap_set r)).card := by
                  apply Finset.card_bij (fun (i : Fin nBot) _ => i.val)
                  · intro i hi
                    obtain ⟨hcomp, hpol⟩ := (Finset.mem_filter.mp hi).2
                    simp only [S_cp, assign, maskBits, Sum.elim_inl, Sum.elim_inr] at hcomp hpol
                    rw [h_comp_iff_r _ (by have := i.isLt; dsimp only [nVerts]; omega)] at hcomp
                    rw [h_testBit_mask] at hpol
                    have hi_not : i.val ∉ T0 := by simpa using hpol
                    have hi_C : i.val ∈ Cap_set r := by
                      rw [List.mem_toFinset, List.mem_filter, List.mem_range]
                      refine ⟨i.isLt, ?_⟩
                      rw [h_vRoot_getD _ (by have := i.isLt; dsimp only [nVerts]; omega) 0, hcomp]; exact Nat.beq_refl r
                    exact Finset.mem_sdiff.mpr ⟨hi_C, fun h => hi_not (Finset.mem_inter.mp h).1⟩
                  · intro _ _ _ _ heq; exact Fin.ext heq
                  · intro v hv
                    obtain ⟨hvC, hv_not⟩ := Finset.mem_sdiff.mp hv
                    have hv_lt : v < nBot := Finset.mem_range.mp (h_Cap_sub r hvC)
                    have hv_not_T0 : v ∉ T0 := fun h => hv_not (Finset.mem_inter.mpr ⟨h, hvC⟩)
                    rw [List.mem_toFinset, List.mem_filter] at hvC
                    have hfv : find (nA + nF + v) = r := by
                      have := hvC.2; rw [h_vRoot_getD _ (by dsimp only [nVerts]; omega) 0] at this; exact Nat.eq_of_beq_eq_true this
                    refine ⟨⟨v, hv_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
                    · simp only [S_cp, Sum.elim_inl, Sum.elim_inr]; exact (h_comp_iff_r _ (by dsimp only [nVerts]; omega)).mpr hfv
                    · simp only [S_cp, assign, maskBits, Sum.elim_inl, Sum.elim_inr]; rw [h_testBit_mask]; simpa using hv_not_T0
                have hz3 : (Finset.univ.filter (fun j : Fin nTop =>
                    S_cp.compOf (Sum.inr (Sum.inr j)) = idx_r ∧
                      assign (Sum.inr (Sum.inr j)) ≠ S_cp.pol (Sum.inr (Sum.inr j)))).card =
                    (T1 ∩ Cup_set r).card := by
                  apply Finset.card_bij (fun (j : Fin nTop) _ => j.val)
                  · intro j hj
                    obtain ⟨hcomp, hpol⟩ := (Finset.mem_filter.mp hj).2
                    simp only [S_cp, assign, maskBits, Sum.elim_inl, Sum.elim_inr] at hcomp hpol
                    rw [h_comp_iff_r _ (by have := j.isLt; dsimp only [nVerts]; omega)] at hcomp
                    rw [h_testBit_mask] at hpol
                    have hj_in : j.val ∈ T1 := by simpa using hpol
                    have hj_C : j.val ∈ Cup_set r := by
                      rw [List.mem_toFinset, List.mem_filter, List.mem_range]
                      refine ⟨j.isLt, ?_⟩
                      rw [h_vRoot_getD _ (by have := j.isLt; dsimp only [nVerts]; omega) 0, hcomp]; exact Nat.beq_refl r
                    exact Finset.mem_inter.mpr ⟨hj_in, hj_C⟩
                  · intro _ _ _ _ heq; exact Fin.ext heq
                  · intro v hv
                    obtain ⟨hvT1, hvC⟩ := Finset.mem_inter.mp hv
                    have hv_lt : v < nTop := Finset.mem_range.mp (h_Cup_sub r hvC)
                    rw [List.mem_toFinset, List.mem_filter] at hvC
                    have hfv : find (nA + nF + nBot + v) = r := by
                      have := hvC.2; rw [h_vRoot_getD _ (by dsimp only [nVerts]; omega) 0] at this; exact Nat.eq_of_beq_eq_true this
                    refine ⟨⟨v, hv_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
                    · simp only [S_cp, Sum.elim_inl, Sum.elim_inr]; exact (h_comp_iff_r _ (by dsimp only [nVerts]; omega)).mpr hfv
                    · simp only [S_cp, assign, maskBits, Sum.elim_inl, Sum.elim_inr]; rw [h_testBit_mask]; simpa using hvT1
                rw [hz1, hz2, hz3]

              have h_wt_cast : ((1 <<< g : ℕ) : ℚ) = (2 : ℚ) ^ g := by rw [h_shift_one, Nat.cast_pow, Nat.cast_ofNat]
              have h_weight_eq : polarCompWeight S_cp idx_r assign =
                  if (aDots + g) + (Cap_set r \ (T0 ∩ Cap_set r)).card + (T1 ∩ Cup_set r).card = 1 then
                    ((1 <<< g : ℕ) : ℚ) else 0 := by
                unfold polarCompWeight
                have hd0 : S_cp.d idx_r = 0 := rfl
                rw [hd0, zero_add, h_Sg, h_zeros_r, h_wt_cast]
                have hc' : g + (aDots + (Cap_set r \ (T0 ∩ Cap_set r)).card + (T1 ∩ Cup_set r).card) =
                    (aDots + g) + (Cap_set r \ (T0 ∩ Cap_set r)).card + (T1 ∩ Cup_set r).card := by omega
                rw [hc']

              have h_ih_ev : evalPairLc entries (bitMask (T0 ∩ U0_prev)) (bitMask (T1 ∩ U1_prev)) =
                  (rs.map (fun r =>
                    if hr : r ∈ roots then
                      polarCompWeight S_cp ⟨roots.idxOf r, List.idxOf_lt_length_of_mem hr⟩
                        (Sum.elim (maskBits mA) (Sum.elim (maskBits (bitMask T0)) (maskBits (bitMask T1))))
                    else 1)).prod := ih_eval T0 hT0_sub T1 hT1_sub
              rw [← h_ih_ev, h_weight_eq]
              change evalPairLc (stepCP entries r)
                (bitMask ((T0 ∩ U0_prev) ∪ (T0 ∩ Cap_set r)))
                (bitMask ((T1 ∩ U1_prev) ∪ (T1 ∩ Cup_set r))) = _
              have ih_supp_2 : ∀ tr ∈ entries, (∃ a0 ⊆ U0_prev, tr.1 = bitMask a0) ∧ (∃ a1 ⊆ U1_prev, tr.2.1 = bitMask a1) :=
                fun tr htr => ⟨(ih_supp tr htr).1, (ih_supp tr htr).2.1⟩
              dsimp only [stepCP]
              by_cases h_emp : entries.isEmpty = true
              · rw [if_pos h_emp, List.isEmpty_iff.mp h_emp]; simp [evalPairLc]
              · rw [if_neg h_emp]
                change evalPairLc (if Nat.blt (2 + eCntOf r) (vCntOf r) then [] else _) _ _ = _
                rw [h_not_blt, if_neg Bool.false_ne_true, h_even_ok, if_neg Bool.false_ne_true, h_g_shift]
                change evalPairLc (if Nat.ble 2 (aDots + g) then [] else _) _ _ = _
                have hT0p_sub : T0 ∩ U0_prev ⊆ U0_prev := Finset.inter_subset_right
                have hT0r_sub : T0 ∩ Cap_set r ⊆ Cap_set r := Finset.inter_subset_right
                have hT1p_sub : T1 ∩ U1_prev ⊆ U1_prev := Finset.inter_subset_right
                have hT1r_sub : T1 ∩ Cup_set r ⊆ Cup_set r := Finset.inter_subset_right
                by_cases hble2 : Nat.ble 2 (aDots + g) = true
                · rw [if_pos hble2, if_neg (by have := Nat.le_of_ble_eq_true hble2; omega)]
                  simp [evalPairLc]
                · rw [if_neg hble2, h_prod_choices]
                  by_cases hbd1 : Nat.beq (aDots + g) 1 = true
                  · have he1 : aDots + g = 1 := Nat.eq_of_beq_eq_true hbd1
                    rw [if_pos hbd1, List.map_singleton, List.sum_singleton, h_allCaps_r]
                    change evalPairLc (entries.map (fun (b0, b1, w0) =>
                      (b0 + bitMask (Cap_set r), b1 + bitMask ∅, w0 * (1 <<< g)))) _ _ = _
                    rw [h_shift_eval2 entries U0_prev (Cap_set r) (Cap_set r) (T0 ∩ U0_prev) (T0 ∩ Cap_set r)
                        U1_prev (Cup_set r) ∅ (T1 ∩ U1_prev) (T1 ∩ Cup_set r) (1 <<< g)
                        h_U0_disj h_U1_disj ih_supp_2 (Finset.Subset.refl _) hT0p_sub hT0r_sub
                        (Finset.empty_subset _) hT1p_sub hT1r_sub]
                    by_cases hcond : Cap_set r = T0 ∩ Cap_set r ∧ (∅ : Finset ℕ) = T1 ∩ Cup_set r
                    · have hsum1 : (aDots + g) + (Cap_set r \ (T0 ∩ Cap_set r)).card + (T1 ∩ Cup_set r).card = 1 := by
                        rw [he1, ← hcond.1, ← hcond.2]; simp
                      rw [if_pos hcond, if_pos hsum1]
                    · have hnsum1 : ¬ ((aDots + g) + (Cap_set r \ (T0 ∩ Cap_set r)).card + (T1 ∩ Cup_set r).card = 1) := by
                        intro hsum1
                        have hc0 : (Cap_set r \ (T0 ∩ Cap_set r)).card = 0 := by omega
                        have hc1 : (T1 ∩ Cup_set r).card = 0 := by omega
                        have heq0 : Cap_set r = T0 ∩ Cap_set r :=
                          Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc0)) hT0r_sub
                        have heq1 : (∅ : Finset ℕ) = T1 ∩ Cup_set r := (Finset.card_eq_zero.mp hc1).symm
                        exact hcond ⟨heq0, heq1⟩
                      rw [if_neg hcond, if_neg hnsum1, mul_zero]
                  · have hlt2 : ¬ (2 ≤ aDots + g) := fun h => hble2 (Nat.ble_eq.mpr h)
                    have hne1 : aDots + g ≠ 1 := fun h => hbd1 (by rw [h]; rfl)
                    have he0 : aDots + g = 0 := by omega
                    rw [if_neg hbd1, List.map_append, List.sum_append, he0, zero_add]
                    rw [List.map_map, List.map_map]
                    simp only [Function.comp_def]
                    have h_caps_each : ∀ i ∈ capsOf r,
                        evalPairLc (entries.map (fun (b0, b1, w0) =>
                          (b0 + (khSumNatList ((capsOf r).map (fun k => 1 <<< k)) - (1 <<< i)),
                           b1 + 0, w0 * (1 <<< g))))
                          (bitMask ((T0 ∩ U0_prev) ∪ (T0 ∩ Cap_set r)))
                          (bitMask ((T1 ∩ U1_prev) ∪ (T1 ∩ Cup_set r))) =
                        if (Cap_set r).erase i = T0 ∩ Cap_set r ∧ (∅ : Finset ℕ) = T1 ∩ Cup_set r then
                          evalPairLc entries (bitMask (T0 ∩ U0_prev)) (bitMask (T1 ∩ U1_prev)) * ((1 <<< g : ℕ) : ℚ)
                        else 0 := by
                      intro i hi_in
                      have hi_C : i ∈ Cap_set r := List.mem_toFinset.mpr hi_in
                      rw [h_allCaps_r, h_mask_erase (Cap_set r) i hi_C]
                      exact h_shift_eval2 entries U0_prev (Cap_set r) ((Cap_set r).erase i)
                        (T0 ∩ U0_prev) (T0 ∩ Cap_set r) U1_prev (Cup_set r) ∅ (T1 ∩ U1_prev) (T1 ∩ Cup_set r)
                        (1 <<< g) h_U0_disj h_U1_disj ih_supp_2 (Finset.erase_subset i _) hT0p_sub hT0r_sub
                        (Finset.empty_subset _) hT1p_sub hT1r_sub
                    have h_cups_each : ∀ j ∈ cupsOf r,
                        evalPairLc (entries.map (fun (b0, b1, w0) =>
                          (b0 + khSumNatList ((capsOf r).map (fun k => 1 <<< k)),
                           b1 + (1 <<< j), w0 * (1 <<< g))))
                          (bitMask ((T0 ∩ U0_prev) ∪ (T0 ∩ Cap_set r)))
                          (bitMask ((T1 ∩ U1_prev) ∪ (T1 ∩ Cup_set r))) =
                        if Cap_set r = T0 ∩ Cap_set r ∧ ({j} : Finset ℕ) = T1 ∩ Cup_set r then
                          evalPairLc entries (bitMask (T0 ∩ U0_prev)) (bitMask (T1 ∩ U1_prev)) * ((1 <<< g : ℕ) : ℚ)
                        else 0 := by
                      intro j hj_in
                      have hj_C : j ∈ Cup_set r := List.mem_toFinset.mpr hj_in
                      have h_mask_sing : (1 <<< j) = bitMask ({j} : Finset ℕ) := by
                        dsimp only [bitMask]; rw [Finset.sum_singleton, h_shift_one]
                      rw [h_allCaps_r, h_mask_sing]
                      exact h_shift_eval2 entries U0_prev (Cap_set r) (Cap_set r)
                        (T0 ∩ U0_prev) (T0 ∩ Cap_set r) U1_prev (Cup_set r) {j} (T1 ∩ U1_prev) (T1 ∩ Cup_set r)
                        (1 <<< g) h_U0_disj h_U1_disj ih_supp_2 (Finset.Subset.refl _) hT0p_sub hT0r_sub
                        (Finset.singleton_subset_iff.mpr hj_C) hT1p_sub hT1r_sub
                    rw [List.map_congr_left h_caps_each, ← List.sum_toFinset _ h_caps_nd,
                        List.map_congr_left h_cups_each, ← List.sum_toFinset _ h_cups_nd]
                    change (∑ i ∈ Cap_set r, _) + (∑ j ∈ Cup_set r, _) = _
                    by_cases hsum1 : (Cap_set r \ (T0 ∩ Cap_set r)).card + (T1 ∩ Cup_set r).card = 1
                    · rw [if_pos hsum1]
                      have hsplit1 : ((Cap_set r \ (T0 ∩ Cap_set r)).card = 1 ∧ (T1 ∩ Cup_set r).card = 0) ∨
                          ((Cap_set r \ (T0 ∩ Cap_set r)).card = 0 ∧ (T1 ∩ Cup_set r).card = 1) := by omega
                      rcases hsplit1 with ⟨hc0_1, hc1_0⟩ | ⟨hc0_0, hc1_1⟩
                      · obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hc0_1
                        have hi₀_mem : i₀ ∈ Cap_set r \ (T0 ∩ Cap_set r) := by rw [hi₀_eq]; simp
                        have hi₀_C : i₀ ∈ Cap_set r := (Finset.mem_sdiff.mp hi₀_mem).1
                        have hT1_emp : (∅ : Finset ℕ) = T1 ∩ Cup_set r := (Finset.card_eq_zero.mp hc1_0).symm
                        have h_er_eq : (Cap_set r).erase i₀ = T0 ∩ Cap_set r := by
                          ext x; constructor
                          · intro hx; obtain ⟨hne_x, hxC⟩ := Finset.mem_erase.mp hx
                            by_contra hxn
                            have hxs : x ∈ Cap_set r \ (T0 ∩ Cap_set r) := Finset.mem_sdiff.mpr ⟨hxC, hxn⟩
                            rw [hi₀_eq, Finset.mem_singleton] at hxs; exact hne_x hxs
                          · intro hx
                            exact Finset.mem_erase.mpr ⟨fun he => (Finset.mem_sdiff.mp hi₀_mem).2 (he ▸ hx), hT0r_sub hx⟩
                        have h_sum2_0 : (∑ j ∈ Cup_set r, if Cap_set r = T0 ∩ Cap_set r ∧ ({j} : Finset ℕ) = T1 ∩ Cup_set r then
                            evalPairLc entries (bitMask (T0 ∩ U0_prev)) (bitMask (T1 ∩ U1_prev)) * ((1 <<< g : ℕ) : ℚ) else 0) = 0 := by
                          apply Finset.sum_eq_zero; intro j _
                          rw [if_neg]; rintro ⟨_, hsing⟩
                          rw [← hT1_emp] at hsing; exact Finset.singleton_ne_empty j hsing
                        rw [h_sum2_0, add_zero, Finset.sum_eq_single i₀]
                        · rw [if_pos ⟨h_er_eq, hT1_emp⟩]
                        · intro i _ hne_i; rw [if_neg]; rintro ⟨her, _⟩
                          have hin : i₀ ∈ (Cap_set r).erase i := Finset.mem_erase.mpr ⟨hne_i.symm, hi₀_C⟩
                          rw [her] at hin; exact (Finset.mem_sdiff.mp hi₀_mem).2 hin
                        · intro hnot; exact absurd hi₀_C hnot
                      · obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hc1_1
                        have hj₀_mem : j₀ ∈ T1 ∩ Cup_set r := by rw [hj₀_eq]; simp
                        have hj₀_C : j₀ ∈ Cup_set r := (Finset.mem_inter.mp hj₀_mem).2
                        have hT0_full : Cap_set r = T0 ∩ Cap_set r :=
                          Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc0_0)) hT0r_sub
                        have h_sum1_0 : (∑ i ∈ Cap_set r, if (Cap_set r).erase i = T0 ∩ Cap_set r ∧ (∅ : Finset ℕ) = T1 ∩ Cup_set r then
                            evalPairLc entries (bitMask (T0 ∩ U0_prev)) (bitMask (T1 ∩ U1_prev)) * ((1 <<< g : ℕ) : ℚ) else 0) = 0 := by
                          apply Finset.sum_eq_zero; intro i _
                          rw [if_neg]; rintro ⟨_, hemp⟩
                          rw [hj₀_eq] at hemp; exact Finset.singleton_ne_empty j₀ hemp.symm
                        rw [h_sum1_0, zero_add, Finset.sum_eq_single j₀]
                        · rw [if_pos ⟨hT0_full, hj₀_eq.symm⟩]
                        · intro j _ hne_j; rw [if_neg]; rintro ⟨_, hsing⟩
                          rw [hj₀_eq] at hsing; exact hne_j (Finset.singleton_injective hsing)
                        · intro hnot; exact absurd hj₀_C hnot
                    · rw [if_neg hsum1, mul_zero]
                      have hs1 : (∑ i ∈ Cap_set r, if (Cap_set r).erase i = T0 ∩ Cap_set r ∧ (∅ : Finset ℕ) = T1 ∩ Cup_set r then
                          evalPairLc entries (bitMask (T0 ∩ U0_prev)) (bitMask (T1 ∩ U1_prev)) * ((1 <<< g : ℕ) : ℚ) else 0) = 0 := by
                        apply Finset.sum_eq_zero; intro i hi_C; rw [if_neg]; rintro ⟨her, hemp⟩
                        apply hsum1
                        have hsdiff : Cap_set r \ (Cap_set r).erase i = {i} := by
                          ext x; by_cases hx : x = i
                          · subst hx; simp [hi_C]
                          · simp [hx]
                        rw [← her, ← hemp, hsdiff, Finset.card_singleton, Finset.card_empty]
                      have hs2 : (∑ j ∈ Cup_set r, if Cap_set r = T0 ∩ Cap_set r ∧ ({j} : Finset ℕ) = T1 ∩ Cup_set r then
                          evalPairLc entries (bitMask (T0 ∩ U0_prev)) (bitMask (T1 ∩ U1_prev)) * ((1 <<< g : ℕ) : ℚ) else 0) = 0 := by
                        apply Finset.sum_eq_zero; intro j _; rw [if_neg]; rintro ⟨hfull, hsing⟩
                        apply hsum1
                        rw [← hfull, ← hsing]; simp
                      rw [hs1, hs2, add_zero]

      have h_U0_full : roots.toFinset.biUnion Cap_set = Finset.range nBot := by
        ext i; rw [Finset.mem_biUnion, Finset.mem_range]; constructor
        · rintro ⟨r, _, hiC⟩; exact Finset.mem_range.mp (h_Cap_sub r hiC)
        · intro hi
          let r := find (nA + nF + i)
          have hlt : nA + nF + i < nVerts := by omega
          refine ⟨r, List.mem_toFinset.mpr (h_find_mem_roots _ hlt), ?_⟩
          rw [List.mem_toFinset, List.mem_filter, List.mem_range, h_vRoot_getD _ hlt 0]
          exact ⟨hi, Nat.beq_refl r⟩

      have h_U1_full : roots.toFinset.biUnion Cup_set = Finset.range nTop := by
        ext j; rw [Finset.mem_biUnion, Finset.mem_range]; constructor
        · rintro ⟨r, _, hjC⟩; exact Finset.mem_range.mp (h_Cup_sub r hjC)
        · intro hj
          let r := find (nA + nF + nBot + j)
          have hlt : nA + nF + nBot + j < nVerts := by omega
          refine ⟨r, List.mem_toFinset.mpr (h_find_mem_roots _ hlt), ?_⟩
          rw [List.mem_toFinset, List.mem_filter, List.mem_range, h_vRoot_getD _ hlt 0]
          exact ⟨hj, Nat.beq_refl r⟩

      refine ⟨?_, S_cp, ptComp, h_ptComp_surj, rfl, fun _ => rfl,
        h_ptComp_iff, h_comp_cA, h_comp_cBot, h_comp_cTop, h_chi_S, ?_⟩
      · intro mA tr htr
        obtain ⟨h_supp, _⟩ := h_fold_cp mA roots h_roots_nodup (fun _ h => h)
        obtain ⟨⟨s0, hs0, htr1⟩, ⟨s1, hs1, htr2⟩, hw_pos⟩ := h_supp tr htr
        rw [h_U0_full] at hs0; rw [h_U1_full] at hs1
        refine ⟨?_, ?_, hw_pos⟩
        · rw [htr1, h_shift_one]; exact h_mask_lt s0 nBot (fun i hi => Finset.mem_range.mp (hs0 hi))
        · rw [htr2, h_shift_one]; exact h_mask_lt s1 nTop (fun j hj => Finset.mem_range.mp (hs1 hj))
      · intro mA b0 b1 hb0 hb1
        obtain ⟨_, h_ev⟩ := h_fold_cp mA roots h_roots_nodup (fun _ h => h)
        let T0 := (Finset.range nBot).filter (fun i => khTestBit b0 i = true)
        let T1 := (Finset.range nTop).filter (fun j => khTestBit b1 j = true)
        have hT0_sub : T0 ⊆ Finset.range nBot := Finset.filter_subset _ _
        have hT1_sub : T1 ⊆ Finset.range nTop := Finset.filter_subset _ _
        have hT0_mask : bitMask T0 = b0 := h_mask_reconstruct nBot b0 hb0
        have hT1_mask : bitMask T1 = b1 := h_mask_reconstruct nTop b1 hb1
        have hi0 : T0 ∩ (roots.toFinset.biUnion Cap_set) = T0 := by rw [h_U0_full]; exact Finset.inter_eq_left.mpr hT0_sub
        have hi1 : T1 ∩ (roots.toFinset.biUnion Cup_set) = T1 := by rw [h_U1_full]; exact Finset.inter_eq_left.mpr hT1_sub
        have hev := h_ev T0 hT0_sub T1 hT1_sub
        rw [hi0, hi1, hT0_mask, hT1_mask] at hev
        change evalPairLc (khClosedPairBlock B mA0 mA mA1 mFixed) b0 b1 = _
        unfold khClosedPairBlock
        dsimp only at hev ⊢
        rw [hev]
        unfold evalPolarSurface
        let f_wt (r : ℕ) : ℚ :=
          if hr : r ∈ roots then
            polarCompWeight S_cp ⟨roots.idxOf r, List.idxOf_lt_length_of_mem hr⟩
              (Sum.elim (maskBits mA) (Sum.elim (maskBits b0) (maskBits b1)))
          else 1
        change (roots.map f_wt).prod = _
        rw [← List.prod_toFinset _ h_roots_nodup]
        symm
        apply Finset.prod_bij (fun (idx : Fin S_cp.nComps) _ => roots[idx.val]'idx.isLt)
        · intro idx _; exact List.mem_toFinset.mpr (List.getElem_mem idx.isLt)
        · intro idx₁ _ idx₂ _ heq
          have h1 := h_idxOf_getElem roots h_roots_nodup idx₁
          have h2 := h_idxOf_getElem roots h_roots_nodup idx₂
          rw [heq] at h1; exact Fin.ext (h1.symm.trans h2)
        · intro r hr_tf
          have hr_in : r ∈ roots := List.mem_toFinset.mp hr_tf
          let idx : Fin S_cp.nComps := ⟨roots.idxOf r, List.idxOf_lt_length_of_mem hr_in⟩
          exact ⟨idx, Finset.mem_univ _, List.getElem_idxOf idx.isLt⟩
        · intro idx _
          have hr_in : roots[idx.val]'idx.isLt ∈ roots := List.getElem_mem idx.isLt
          rw [dif_pos hr_in]
          congr 1; ext
          exact (h_idxOf_getElem roots h_roots_nodup idx).symm

  exact ⟨hCP, hStage4 hCP hCPP⟩

