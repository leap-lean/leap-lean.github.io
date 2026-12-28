import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_f2_half_lives_bdry_h1_trivial : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (V : ZHLoopMan3 N_base),
      IsValidZHLoopMan3 M_carr M_bdry V →
      HasTrivialZHZMod2H1 V →
      (∃ f : Finset (Fin V.n), V.isBdryFace f) →
      ∃ tris_bdry : List (Finset (Fin V.n)),
        (∀ f : Finset (Fin V.n), f ∈ tris_bdry ↔ V.isBdryFace f) ∧
        IsClosedCombSurf2 V.n tris_bdry ∧
        HasTrivialSurf2ZMod2H1 V.n tris_bdry :=
by
  intro N_base M_carr M_bdry V hValid hTrivH1 hBdryEx
  rcases hValid with ⟨_hTetsNe, hTetsNodup, hCard4, hAllVerts, _hCohOri, _hStarEmb,
    hFaceDeg, hEdgeLk, hVertLk, _hPreconn, _hMaps, _hOld⟩
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

  
  
  
  let incLin : ∀ {α β : Type} [Fintype α] (P : α → β → Prop) [∀ i j, Decidable (P i j)],
      (α → ZMod 2) →ₗ[ZMod 2] (β → ZMod 2) :=
    fun {α β} _ P _ => {
      toFun := fun x j => ∑ i : α, if P i j then x i else 0
      map_add' := fun x₁ x₂ => by
        funext j
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      map_smul' := fun r x => by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
    }

  have hTransposeRank : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (P : α → β → Prop) [∀ i j, Decidable (P i j)],
      Module.finrank (ZMod 2) (LinearMap.range (incLin P)) +
      Module.finrank (ZMod 2) (LinearMap.ker (incLin (fun j i => P i j))) =
      Fintype.card β := by
    intro α β _ _ _ _ P _
    let A := incLin P
    let AT := incLin (fun j i => P i j)
    let dotMap : (β → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (β → ZMod 2) := {
      toFun := fun y => {
        toFun := fun z => ∑ j : β, z j * y j
        map_add' := fun z₁ z₂ => by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r z => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
      }
      map_add' := fun y₁ y₂ => by
        apply LinearMap.ext
        intro z
        change (∑ j : β, z j * (y₁ j + y₂ j)) = (∑ j : β, z j * y₁ j) + (∑ j : β, z j * y₂ j)
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        apply LinearMap.ext
        intro z
        change (∑ j : β, z j * (r * y j)) = r * (∑ j : β, z j * y j)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    }
    have hDotInj : Function.Injective dotMap := by
      intro y₁ y₂ hEq
      funext j₀
      have hEval := LinearMap.congr_fun hEq (Pi.single j₀ (1 : ZMod 2))
      change (∑ j : β, (Pi.single j₀ (1 : ZMod 2) : β → ZMod 2) j * y₁ j) =
        (∑ j : β, (Pi.single j₀ (1 : ZMod 2) : β → ZMod 2) j * y₂ j) at hEval
      simpa only [Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hEval
    have hDotSurj : Function.Surjective dotMap := by
      intro f
      refine ⟨fun j => f (Pi.single j 1), ?_⟩
      apply LinearMap.ext
      intro z
      have hz : z = ∑ j : β, z j • (Pi.single j (1 : ZMod 2) : β → ZMod 2) := by
        funext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hz]
      rw [map_sum]
      change (∑ j : β, z j * f (Pi.single j 1)) = ∑ j : β, f (z j • Pi.single j 1)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
    have hPair : ∀ (x : α → ZMod 2) (y : β → ZMod 2),
        dotMap y (A x) = ∑ i : α, x i * AT y i := by
      intro x y
      change (∑ j : β, (∑ i : α, if P i j then x i else 0) * y j) =
        ∑ i : α, x i * (∑ j : β, if P i j then y j else 0)
      have hL : (∑ j : β, (∑ i : α, if P i j then x i else 0) * y j) =
          ∑ j : β, ∑ i : α, (if P i j then x i * y j else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hMemAnn : ∀ y : β → ZMod 2,
        y ∈ LinearMap.ker AT ↔ dotMap y ∈ (LinearMap.range A).dualAnnihilator := by
      intro y
      rw [LinearMap.mem_ker, Submodule.mem_dualAnnihilator]
      constructor
      · intro hAT w hw
        rcases hw with ⟨x, rfl⟩
        rw [hPair x y, hAT]
        simp
      · intro hAnn
        funext i₀
        have h0 := hAnn (A (Pi.single i₀ 1)) ⟨Pi.single i₀ 1, rfl⟩
        rw [hPair (Pi.single i₀ 1) y] at h0
        rw [Pi.zero_apply]
        simpa only [Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h0
    let eAnn : LinearMap.ker AT →ₗ[ZMod 2] (LinearMap.range A).dualAnnihilator := {
      toFun := fun y => ⟨dotMap y.1, (hMemAnn y.1).mp y.2⟩
      map_add' := fun y₁ y₂ => Subtype.ext (map_add dotMap y₁.1 y₂.1)
      map_smul' := fun r y => Subtype.ext (map_smul dotMap r y.1)
    }
    have hBijAnn : Function.Bijective eAnn := by
      refine ⟨fun y₁ y₂ h => Subtype.ext (hDotInj (congrArg Subtype.val h)), ?_⟩
      intro ⟨f, hf⟩
      obtain ⟨y, rfl⟩ := hDotSurj f
      exact ⟨⟨y, (hMemAnn y).mpr hf⟩, rfl⟩
    have hEqRank : Module.finrank (ZMod 2) (LinearMap.ker AT) =
        Module.finrank (ZMod 2) (LinearMap.range A).dualAnnihilator :=
      (LinearEquiv.ofBijective eAnn hBijAnn).finrank_eq
    rw [hEqRank, Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_pi]

  have hZMod2AddEqZero : ∀ a b : ZMod 2, a + b = 0 ↔ a = b :=
    fun _ _ => CharTwo.add_eq_zero

  have hZMod2SubEqAdd : ∀ a b : ZMod 2, a - b = b + a :=
    fun a b => by rw [CharTwo.sub_eq_add, add_comm]

  have hSumCardTwoEqZero : ∀ {α : Type} [DecidableEq α] (S : Finset α) (hS : S.card = 2)
      (g : α → ZMod 2),
      (∑ x ∈ S, g x = 0) ↔ (∀ x ∈ S, ∀ y ∈ S, g x = g y) := by
    intro α _ S hS g
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
    rw [Finset.sum_pair hab, hZMod2AddEqZero]
    constructor
    · intro hEq x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · rfl
        · rw [Finset.mem_singleton.mp hy']; exact hEq
      · rw [Finset.mem_singleton.mp hx']
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hEq.symm
        · rw [Finset.mem_singleton.mp hy']
    · intro hAll
      exact hAll a (Finset.mem_insert_self a {b}) b
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))

  have hInsertSdiff : ∀ {α : Type} [DecidableEq α] {s : Finset α} {v : α},
      v ∈ s → insert v (s \ {v}) = s := by
    intro α _ s v hv
    ext z
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨hz, _⟩)
      · exact hv
      · exact hz
    · intro hz
      by_cases hzv : z = v
      · exact Or.inl hzv
      · exact Or.inr ⟨hz, hzv⟩

  have hFilterCard : ∀ {α : Type} [DecidableEq α] (L : List α) (hL : L.Nodup)
      (p : α → Prop) [DecidablePred p],
      (L.toFinset.filter p).card = (L.filter (fun x => decide (p x))).length := by
    intro α _ L hL p _
    have hToFin : (L.filter (fun x => decide (p x))).toFinset = L.toFinset.filter p := by
      ext x
      simp
    rw [← hToFin, List.toFinset_card_of_nodup (hL.filter _)]

  have hSubtypeFilterCard : ∀ {γ : Type} [DecidableEq γ] (U : Finset γ)
      (Q : γ → Prop) [DecidablePred Q],
      ((Finset.univ : Finset ↥U).filter (fun i => Q i.1)).card = (U.filter Q).card := by
    intro γ _ U Q _
    refine Finset.card_bij (fun (i : ↥U) _ => i.1) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ hEq
      exact Subtype.ext hEq
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxU, hxQ⟩
      exact ⟨⟨x, hxU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxQ⟩, rfl⟩

  have hSumSubtypeCardOne : ∀ {γ : Type} [DecidableEq γ] (U : Finset γ)
      (Q : γ → Prop) [DecidablePred Q] (h1 : (U.filter Q).card = 1)
      (x₀ : ↥U) (hQx₀ : Q x₀.1) (g : ↥U → ZMod 2),
      (∑ i : ↥U, if Q i.1 then g i else 0) = g x₀ := by
    intro γ _ U Q _ h1 x₀ hQx₀ g
    rw [← Finset.sum_filter]
    have hCard1 : ((Finset.univ : Finset ↥U).filter (fun i => Q i.1)).card = 1 := by
      rw [hSubtypeFilterCard]; exact h1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hCard1
    have hx₀ : x₀ ∈ (Finset.univ : Finset ↥U).filter (fun i => Q i.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQx₀⟩
    rw [hy] at hx₀ ⊢
    rw [Finset.mem_singleton.mp hx₀, Finset.sum_singleton]

  have hSumConstSubtypeCardTwoZero : ∀ {γ : Type} [DecidableEq γ] (U : Finset γ)
      (Q : γ → Prop) [DecidablePred Q] (h2 : (U.filter Q).card = 2) (c : ZMod 2),
      (∑ i : ↥U, if Q i.1 then c else 0) = 0 := by
    intro γ _ U Q _ h2 c
    rw [← Finset.sum_filter]
    have hCard2 : ((Finset.univ : Finset ↥U).filter (fun i => Q i.1)).card = 2 := by
      rw [hSubtypeFilterCard]; exact h2
    exact (hSumCardTwoEqZero _ hCard2 (fun _ => c)).mpr (fun _ _ _ _ => rfl)

  have hIntervalCardTwo : ∀ {n : ℕ} (U : Finset (Finset (Fin n))) (A B : Finset (Fin n)),
      A ⊆ B → B.card = A.card + 2 →
      (∀ C : Finset (Fin n), C ∈ U → A ⊆ C → C ⊆ B → C.card = A.card + 1) →
      (∀ C : Finset (Fin n), C.card = A.card + 1 → A ⊆ C → C ⊆ B → C ∈ U) →
      (U.filter (fun C => A ⊆ C ∧ C ⊆ B)).card = 2 := by
    intro n U A B hAB hBcard hUcard hUmem
    have hSdiffCard : (B \ A).card = 2 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hAB
      omega
    rw [← hSdiffCard]
    refine Eq.symm (Finset.card_bij (fun w _ => insert w A) ?_ ?_ ?_)
    · intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwB, hwA⟩
      have hSubA : A ⊆ insert w A := Finset.subset_insert w A
      have hSubB : insert w A ⊆ B := Finset.insert_subset hwB hAB
      have hCard : (insert w A).card = A.card + 1 := Finset.card_insert_of_notMem hwA
      exact Finset.mem_filter.mpr ⟨hUmem _ hCard hSubA hSubB, hSubA, hSubB⟩
    · intro w₁ hw₁ w₂ _ hEq
      have hw₁A : w₁ ∉ A := (Finset.mem_sdiff.mp hw₁).2
      have hMem : w₁ ∈ insert w₂ A := hEq ▸ Finset.mem_insert_self w₁ A
      rcases Finset.mem_insert.mp hMem with rfl | hContra
      · rfl
      · exact False.elim (hw₁A hContra)
    · intro C hC
      rcases Finset.mem_filter.mp hC with ⟨hCU, hAC, hCB⟩
      have hCcard : C.card = A.card + 1 := hUcard C hCU hAC hCB
      have hDiff1 : (C \ A).card = 1 := by
        have h1 := Finset.card_sdiff_add_card_eq_card hAC
        omega
      obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp hDiff1
      have hwMem : w ∈ C \ A := hwEq ▸ Finset.mem_singleton_self w
      rcases Finset.mem_sdiff.mp hwMem with ⟨hwC, hwA⟩
      refine ⟨w, Finset.mem_sdiff.mpr ⟨hCB hwC, hwA⟩, ?_⟩
      ext z
      constructor
      · intro hz
        rcases Finset.mem_insert.mp hz with rfl | hzA
        · exact hwC
        · exact hAC hzA
      · intro hzC
        by_cases hzA : z ∈ A
        · exact Finset.mem_insert_of_mem hzA
        · have hzDiff : z ∈ C \ A := Finset.mem_sdiff.mpr ⟨hzC, hzA⟩
          rw [hwEq, Finset.mem_singleton] at hzDiff
          rw [hzDiff]
          exact Finset.mem_insert_self w A

  have hReflTransSymm : ∀ {α : Type} {R : α → α → Prop}
      (hSymm : ∀ a b, R a b → R b a) {x y : α},
      Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro α R hSymm x y h
    induction h with
    | refl => exact .refl
    | tail _ hab ih => exact Relation.ReflTransGen.trans (.single (hSymm _ _ hab)) ih

  have hCellWalkRel : ∀ {n : ℕ} (cells : List (Finset (Fin n)))
      (Eqv : Finset (Fin n) → Finset (Fin n) → Prop)
      (hTrans : ∀ a b c, Eqv a b → Eqv b c → Eqv a c)
      (hShare : ∀ c₁ ∈ cells, ∀ c₂ ∈ cells, ∀ w, w ∈ c₁ → w ∈ c₂ → Eqv c₁ c₂)
      {u₁ u₂ : Fin n},
      Relation.ReflTransGen (fun x y => ∃ c ∈ cells, x ∈ c ∧ y ∈ c) u₁ u₂ →
      ∀ c₁ ∈ cells, u₁ ∈ c₁ → ∀ c₂ ∈ cells, u₂ ∈ c₂ → Eqv c₁ c₂ := by
    intro n cells Eqv hTrans hShare u₁ u₂ hWalk c₁ hc₁ hu₁
    induction hWalk with
    | refl =>
        intro c₂ hc₂ hu₂
        exact hShare c₁ hc₁ c₂ hc₂ u₁ hu₁ hu₂
    | tail _ hStep ih =>
        rcases hStep with ⟨c_m, hc_m, hy_m, hz_m⟩
        intro c₂ hc₂ hz₂
        exact hTrans _ _ _ (ih c_m hc_m hy_m) (hShare c_m hc_m c₂ hc₂ _ hz_m hz₂)

  have hTriEdgesSum : ∀ {n : ℕ} (E : Finset (Finset (Fin n)))
      (hE2 : ∀ e ∈ E, e.card = 2)
      {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (habE : ({a, b} : Finset (Fin n)) ∈ E)
      (hbcE : ({b, c} : Finset (Fin n)) ∈ E)
      (hacE : ({a, c} : Finset (Fin n)) ∈ E)
      (α : ↥E → ZMod 2),
      (∑ e : ↥E, if e.1 ⊆ ({a, b, c} : Finset (Fin n)) then α e else 0) =
        α ⟨{a, b}, habE⟩ + α ⟨{b, c}, hbcE⟩ + α ⟨{a, c}, hacE⟩ := by
    intro n E hE2 a b c hab hac hbc habE hbcE hacE α
    rw [← Finset.sum_filter]
    let e₁ : ↥E := ⟨{a, b}, habE⟩
    let e₂ : ↥E := ⟨{b, c}, hbcE⟩
    let e₃ : ↥E := ⟨{a, c}, hacE⟩
    have hSetEq : ((Finset.univ : Finset ↥E).filter
        (fun e => e.1 ⊆ ({a, b, c} : Finset (Fin n)))) = {e₁, e₂, e₃} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hSub
        have hCardE : e.1.card = 2 := hE2 e.1 e.2
        by_cases hc : c ∈ e.1
        · by_cases ha : a ∈ e.1
          · have hb : b ∉ e.1 := by
              intro hb
              have h3Sub : ({a, b, c} : Finset (Fin n)) ⊆ e.1 := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact ha
                · rcases Finset.mem_insert.mp hx' with rfl | hx''
                  · exact hb
                  · rw [Finset.mem_singleton.mp hx'']; exact hc
              have hCard3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
                simp [hab, hac]
              have hLe := Finset.card_le_card h3Sub
              omega
            right; right
            apply Subtype.ext
            refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
            · rcases Finset.mem_insert.mp (hSub hx) with hxa | hbc'
              · rw [hxa]; exact Finset.mem_insert_self a {c}
              · rcases Finset.mem_insert.mp hbc' with hxb | hxc
                · exact False.elim (hb (hxb ▸ hx))
                · exact Finset.mem_insert_of_mem hxc
            · rw [hCardE, Finset.card_pair hac]
          · right; left
            apply Subtype.ext
            refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
            · rcases Finset.mem_insert.mp (hSub hx) with hxa | hbc'
              · exact False.elim (ha (hxa ▸ hx))
              · exact hbc'
            · rw [hCardE, Finset.card_pair hbc]
        · left
          apply Subtype.ext
          refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
          · rcases Finset.mem_insert.mp (hSub hx) with hxa | hbc'
            · rw [hxa]; exact Finset.mem_insert_self a {b}
            · rcases Finset.mem_insert.mp hbc' with hxb | hxc
              · rw [hxb]
                exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
              · exact False.elim (hc (Finset.mem_singleton.mp hxc ▸ hx))
          · rw [hCardE, Finset.card_pair hab]
      · rintro (rfl | rfl | rfl) <;>
        · intro x hx
          simp only [e₁, e₂, e₃, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          tauto
    have he12 : e₁ ≠ e₂ := by
      intro h
      have hv : ({a, b} : Finset (Fin n)) = {b, c} := congrArg Subtype.val h
      have haMem : a ∈ ({b, c} : Finset (Fin n)) := hv ▸ Finset.mem_insert_self a {b}
      simp [hab, hac] at haMem
    have he13 : e₁ ≠ e₃ := by
      intro h
      have hv : ({a, b} : Finset (Fin n)) = {a, c} := congrArg Subtype.val h
      have hbMem : b ∈ ({a, c} : Finset (Fin n)) :=
        hv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp [hab.symm, hbc] at hbMem
    have he23 : e₂ ≠ e₃ := by
      intro h
      have hv : ({b, c} : Finset (Fin n)) = {a, c} := congrArg Subtype.val h
      have hbMem : b ∈ ({a, c} : Finset (Fin n)) := hv ▸ Finset.mem_insert_self b {c}
      simp [hab.symm, hbc] at hbMem
    rw [hSetEq, Finset.sum_insert (by simp [he12, he13]),
      Finset.sum_insert (by simp [he23]), Finset.sum_singleton, add_assoc]

  
  
  
  let F_bdry : Finset (Finset (Fin V.n)) :=
    (Finset.univ : Finset (Finset (Fin V.n))).filter
      (fun f => f.card = 3 ∧ (V.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1)
  let tris_bdry : List (Finset (Fin V.n)) := F_bdry.toList

  have hMem_Fbdry : ∀ f : Finset (Fin V.n), f ∈ F_bdry ↔ V.isBdryFace f := by
    intro f
    simp [F_bdry, ZHLoopMan3.isBdryFace]

  have hMem_bdry : ∀ f : Finset (Fin V.n), f ∈ tris_bdry ↔ V.isBdryFace f := by
    intro f
    rw [Finset.mem_toList, hMem_Fbdry]

  have hNodup_bdry : tris_bdry.Nodup := Finset.nodup_toList F_bdry
  have hToFin_bdry : tris_bdry.toFinset = F_bdry := Finset.toList_toFinset F_bdry
  have hLen_bdry : tris_bdry.length = F_bdry.card := Finset.length_toList F_bdry

  have hNe_bdry : tris_bdry ≠ [] := by
    obtain ⟨f₀, hf₀⟩ := hBdryEx
    have hf₀_mem : f₀ ∈ tris_bdry := (hMem_bdry f₀).mpr hf₀
    intro hNil
    rw [hNil] at hf₀_mem
    exact List.not_mem_nil hf₀_mem

  have hCard3_bdry : ∀ f ∈ tris_bdry, f.card = 3 :=
    fun f hf => ((hMem_bdry f).mp hf).1

  have hBdryHasTet : ∀ f : Finset (Fin V.n), V.isBdryFace f → ∃ t ∈ V.tets, f ⊆ tetFinset t := by
    intro f hf
    have hLen1 : (V.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 := hf.2
    have hNe : V.tets.filter (fun t => decide (f ⊆ tetFinset t)) ≠ [] := by
      intro hNil
      rw [hNil] at hLen1
      exact Nat.zero_ne_one hLen1
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hNe
    rcases List.mem_filter.mp ht with ⟨ht_mem, ht_sub⟩
    exact ⟨t, ht_mem, of_decide_eq_true ht_sub⟩

  let T_list : List (Finset (Fin V.n)) := V.tets.map tetFinset
  let T_V : Finset (Finset (Fin V.n)) := T_list.toFinset

  have hTV_card : T_V.card = V.tets.length := by
    rw [List.toFinset_card_of_nodup hTetsNodup, List.length_map]

  have hTV_mem : ∀ T : Finset (Fin V.n), T ∈ T_V ↔ ∃ t ∈ V.tets, tetFinset t = T := by
    intro T
    simp [T_V, T_list]

  have hTV_card4 : ∀ T ∈ T_V, T.card = 4 := by
    intro T hT
    obtain ⟨t, ht, rfl⟩ := (hTV_mem T).mp hT
    exact hCard4 t ht

  have hTetMultEq : ∀ s : Finset (Fin V.n),
      (V.tets.filter (fun t => decide (s ⊆ tetFinset t))).length =
      (T_V.filter (fun T => s ⊆ T)).card := by
    intro s
    rw [hFilterCard T_list hTetsNodup (fun T => s ⊆ T)]
    have hMap : T_list.filter (fun T => decide (s ⊆ T)) =
        (V.tets.filter (fun t => decide (s ⊆ tetFinset t))).map tetFinset := by
      dsimp only [T_list]
      rw [List.filter_map]
      rfl
    rw [hMap, List.length_map]

  let E_V : Finset (Finset (Fin V.n)) :=
    (Finset.univ : Finset (Finset (Fin V.n))).filter
      (fun e => e.card = 2 ∧ ∃ t ∈ V.tets, e ⊆ tetFinset t)
  let F_V : Finset (Finset (Fin V.n)) :=
    (Finset.univ : Finset (Finset (Fin V.n))).filter
      (fun f => f.card = 3 ∧ ∃ t ∈ V.tets, f ⊆ tetFinset t)
  let F_int : Finset (Finset (Fin V.n)) := F_V \ F_bdry
  let V_B : Finset (Fin V.n) := surf2Verts V.n tris_bdry
  let E_B : Finset (Finset (Fin V.n)) := surf2Edges V.n tris_bdry

  have hSub_Fbdry : F_bdry ⊆ F_V := by
    intro f hf
    have hfB := (hMem_Fbdry f).mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfB.1, hBdryHasTet f hfB⟩

  have hSub_EB : E_B ⊆ E_V := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨he2, f, hf_mem, hef⟩
    obtain ⟨t, ht, hft⟩ := hBdryHasTet f ((hMem_bdry f).mp hf_mem)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, t, ht, Finset.Subset.trans hef hft⟩

  have hFint_deg2 : ∀ f ∈ F_int, (T_V.filter (fun T => f ⊆ T)).card = 2 := by
    intro f hf
    rcases Finset.mem_sdiff.mp hf with ⟨hfV, hfNotB⟩
    rcases (Finset.mem_filter.mp hfV).2 with ⟨hf3, t, ht, hft⟩
    have hfNe : f.Nonempty := Finset.card_pos.mp (by omega)
    have h12 := hFaceDeg f hf3 ⟨hfNe, t, ht, hft⟩
    rcases h12 with h1 | h2
    · exfalso
      exact hfNotB ((hMem_Fbdry f).mpr ⟨hf3, h1⟩)
    · rw [← hTetMultEq f]
      exact h2

  
  
  
  have hBdryEdgeDeg2 : ∀ e ∈ E_B,
      (tris_bdry.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨he2, f₀, hf₀_mem, hef₀⟩
    have hf₀_bdry : V.isBdryFace f₀ := (hMem_bdry f₀).mp hf₀_mem
    obtain ⟨t₀, ht₀, hf₀t₀⟩ := hBdryHasTet f₀ hf₀_bdry
    have he_simp : V.isSimplexOf e :=
      ⟨Finset.card_pos.mp (by omega), t₀, ht₀, Finset.Subset.trans hef₀ hf₀t₀⟩
    let lkEdges_e := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
    let lkVerts_e := Finset.univ.filter (fun u : Fin V.n => ∃ s ∈ lkEdges_e, u ∈ s)
    have hEL := hEdgeLk e he2 he_simp
    have hDeg1Card2 : (lkVerts_e.filter
        (fun u => (lkEdges_e.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 :=
      (hEL.2.1 ⟨f₀, hf₀_bdry, hef₀⟩).1
    have hLkDegEq : ∀ u : Fin V.n, u ∉ e →
        (lkEdges_e.filter (fun s => decide (u ∈ s))).length =
        (V.tets.filter (fun t => decide (insert u e ⊆ tetFinset t))).length := by
      intro u hu
      dsimp only [lkEdges_e]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun t _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨hut, het⟩
        exact Finset.insert_subset (Finset.mem_sdiff.mp hut).1 het
      · intro hsub
        exact ⟨Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_self u e), hu⟩,
          Finset.Subset.trans (Finset.subset_insert u e) hsub⟩
    rw [← hFilterCard tris_bdry hNodup_bdry (fun f => e ⊆ f), hToFin_bdry, ← hDeg1Card2]
    refine Eq.symm (Finset.card_bij (fun u _ => insert u e) ?_ ?_ ?_)
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huV, hu1⟩
      rcases (Finset.mem_filter.mp huV).2 with ⟨s, hs, hus⟩
      rcases List.mem_map.mp hs with ⟨t, _, rfl⟩
      have hu_not_e : u ∉ e := (Finset.mem_sdiff.mp hus).2
      rw [hLkDegEq u hu_not_e] at hu1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_insert_of_notMem hu_not_e ▸ by omega, hu1⟩,
         Finset.subset_insert u e⟩
    · intro u₁ hu₁ u₂ _ hEq
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2 with ⟨s, hs, hus⟩
      rcases List.mem_map.mp hs with ⟨t, _, rfl⟩
      have hu₁_not_e : u₁ ∉ e := (Finset.mem_sdiff.mp hus).2
      have hMem : u₁ ∈ insert u₂ e := hEq ▸ Finset.mem_insert_self u₁ e
      rcases Finset.mem_insert.mp hMem with rfl | hContra
      · rfl
      · exact False.elim (hu₁_not_e hContra)
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfB, hef⟩
      have hf_bdry : V.isBdryFace f := (hMem_Fbdry f).mp hfB
      have hDiff1 : (f \ e).card = 1 := by
        have h1 := Finset.card_sdiff_add_card_eq_card hef
        have hf3 : f.card = 3 := hf_bdry.1
        omega
      obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hDiff1
      have huMem : u ∈ f \ e := huEq ▸ Finset.mem_singleton_self u
      rcases Finset.mem_sdiff.mp huMem with ⟨huf, hu_not_e⟩
      have hfEq : insert u e = f := by
        ext z
        constructor
        · intro hz
          rcases Finset.mem_insert.mp hz with rfl | hze
          · exact huf
          · exact hef hze
        · intro hzf
          by_cases hze : z ∈ e
          · exact Finset.mem_insert_of_mem hze
          · have hzDiff : z ∈ f \ e := Finset.mem_sdiff.mpr ⟨hzf, hze⟩
            rw [huEq, Finset.mem_singleton] at hzDiff
            rw [hzDiff]
            exact Finset.mem_insert_self u e
      obtain ⟨t, ht, hft⟩ := hBdryHasTet f hf_bdry
      have het : e ⊆ tetFinset t := Finset.Subset.trans hef hft
      have hu_lk : u ∈ lkVerts_e := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t \ e, ?_,
          Finset.mem_sdiff.mpr ⟨hft huf, hu_not_e⟩⟩
        exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true het⟩, rfl⟩
      have hu_deg1 : (lkEdges_e.filter (fun s => decide (u ∈ s))).length = 1 := by
        rw [hLkDegEq u hu_not_e, hfEq]
        exact hf_bdry.2
      exact ⟨u, Finset.mem_filter.mpr ⟨hu_lk, hu_deg1⟩, hfEq⟩

  have hBdryVertNodupAndReg2 : ∀ v ∈ V_B,
      let lkEdges := (tris_bdry.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u : Fin V.n => ∃ s ∈ lkEdges, u ∈ s)
      lkEdges.Nodup ∧
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro v _hv lkEdges lkVerts
    have hNodupLk : lkEdges.Nodup := by
      dsimp only [lkEdges]
      refine (List.nodup_map_iff_inj_on (hNodup_bdry.filter _)).mpr ?_
      intro f₁ hf₁ f₂ hf₂ hEq
      have hv₁ : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
      have hv₂ : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
      have hIns₁ : insert v (f₁ \ {v}) = f₁ := hInsertSdiff hv₁
      have hIns₂ : insert v (f₂ \ {v}) = f₂ := hInsertSdiff hv₂
      rw [← hIns₁, hEq, hIns₂]
    refine ⟨hNodupLk, fun u hu => ?_⟩
    rcases (Finset.mem_filter.mp hu).2 with ⟨s₀, hs₀, hus₀⟩
    rcases List.mem_map.mp hs₀ with ⟨f₀, hf₀_filt, rfl⟩
    rcases List.mem_filter.mp hf₀_filt with ⟨hf₀_mem, hvf₀_dec⟩
    have hvf₀ : v ∈ f₀ := of_decide_eq_true hvf₀_dec
    rcases Finset.mem_sdiff.mp hus₀ with ⟨huf₀, huv_sng⟩
    have huv : u ≠ v := fun h => huv_sng (Finset.mem_singleton.mpr h)
    have he_vu : ({v, u} : Finset (Fin V.n)) ∈ E_B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm, f₀, hf₀_mem, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with hzv | hzu
      · rw [hzv]; exact hvf₀
      · rw [Finset.mem_singleton.mp hzu]; exact huf₀
    have hEqLen : (lkEdges.filter (fun s => decide (u ∈ s))).length =
        (tris_bdry.filter (fun f => decide (({v, u} : Finset (Fin V.n)) ⊆ f))).length := by
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun f _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨huf_diff, hvf⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with hzv | hzu
        · rw [hzv]; exact hvf
        · rw [Finset.mem_singleton.mp hzu]
          exact (Finset.mem_sdiff.mp huf_diff).1
      · intro hsub
        exact ⟨Finset.mem_sdiff.mpr
            ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)),
             fun h => huv (Finset.mem_singleton.mp h)⟩,
          hsub (Finset.mem_insert_self v {u})⟩
    rw [hEqLen]
    exact hBdryEdgeDeg2 _ he_vu

  
  
  
  let lkTrisOf : Fin V.n → List (Finset (Fin V.n)) :=
    fun v => (V.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})

  have hLkTrisEqTlist : ∀ v : Fin V.n,
      lkTrisOf v = (T_list.filter (fun T => decide (v ∈ T))).map (fun T => T \ {v}) := by
    intro v
    dsimp only [lkTrisOf, T_list]
    rw [List.filter_map, List.map_map]
    rfl

  have hLkTrisNodup : ∀ v : Fin V.n, (lkTrisOf v).Nodup := by
    intro v
    rw [hLkTrisEqTlist v]
    refine (List.nodup_map_iff_inj_on (hTetsNodup.filter _)).mpr ?_
    intro T₁ hT₁ T₂ hT₂ hEq
    have hv₁ : v ∈ T₁ := of_decide_eq_true (List.mem_filter.mp hT₁).2
    have hv₂ : v ∈ T₂ := of_decide_eq_true (List.mem_filter.mp hT₂).2
    rw [← hInsertSdiff hv₁, hEq, hInsertSdiff hv₂]

  have hLkTrisMem : ∀ (v : Fin V.n) (τ : Finset (Fin V.n)),
      τ ∈ lkTrisOf v ↔ v ∉ τ ∧ insert v τ ∈ T_V := by
    intro v τ
    rw [hLkTrisEqTlist v, List.mem_map]
    constructor
    · rintro ⟨T, hT_filt, rfl⟩
      rcases List.mem_filter.mp hT_filt with ⟨hT_mem, hvT_dec⟩
      have hvT : v ∈ T := of_decide_eq_true hvT_dec
      refine ⟨fun hc => (Finset.mem_sdiff.mp hc).2 (Finset.mem_singleton_self v), ?_⟩
      rw [hInsertSdiff hvT]
      exact List.mem_toFinset.mpr hT_mem
    · rintro ⟨hv_not, hIns⟩
      refine ⟨insert v τ, List.mem_filter.mpr ⟨List.mem_toFinset.mp hIns,
        decide_eq_true (Finset.mem_insert_self v τ)⟩, ?_⟩
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hz, hzv⟩
        · exact False.elim (hzv rfl)
        · exact hz
      · intro hz
        exact ⟨Or.inr hz, fun hzv => hv_not (hzv ▸ hz)⟩

  have hLkTrisCard3 : ∀ (v : Fin V.n) (τ : Finset (Fin V.n)), τ ∈ lkTrisOf v → τ.card = 3 := by
    intro v τ hτ
    rcases (hLkTrisMem v τ).mp hτ with ⟨hv_not, hIns⟩
    have h4 : (insert v τ).card = 4 := hTV_card4 _ hIns
    have hInsCard : (insert v τ).card = τ.card + 1 := Finset.card_insert_of_notMem hv_not
    omega

  let AdjLk : Fin V.n → Finset (Fin V.n) → Finset (Fin V.n) → Prop :=
    fun v a b => a ∈ lkTrisOf v ∧ b ∈ lkTrisOf v ∧ (a ∩ b).card = 2

  have hLkDualConn : ∀ (v : Fin V.n) (τ₁ : Finset (Fin V.n)), τ₁ ∈ lkTrisOf v →
      ∀ τ₂ ∈ lkTrisOf v, Relation.ReflTransGen (AdjLk v) τ₁ τ₂ := by
    intro v
    have hSharedVert : ∀ τ_a ∈ lkTrisOf v, ∀ τ_b ∈ lkTrisOf v, ∀ u,
        u ∈ τ_a → u ∈ τ_b → Relation.ReflTransGen (AdjLk v) τ_a τ_b := by
      intro τ_a hτ_a τ_b hτ_b u hu_a hu_b
      rcases (hLkTrisMem v τ_a).mp hτ_a with ⟨hv_not_a, hIns_a⟩
      rcases (hLkTrisMem v τ_b).mp hτ_b with ⟨hv_not_b, hIns_b⟩
      have huv : u ≠ v := fun h => hv_not_a (h ▸ hu_a)
      let e : Finset (Fin V.n) := {v, u}
      have he2 : e.card = 2 := Finset.card_pair huv.symm
      obtain ⟨t_a, ht_a, hTa_eq⟩ := (hTV_mem (insert v τ_a)).mp hIns_a
      obtain ⟨t_b, ht_b, hTb_eq⟩ := (hTV_mem (insert v τ_b)).mp hIns_b
      have he_sub_a : e ⊆ tetFinset t_a := by
        rw [hTa_eq]
        intro z hz
        rcases Finset.mem_insert.mp hz with hzv | hzu
        · rw [hzv]; exact Finset.mem_insert_self v τ_a
        · rw [Finset.mem_singleton.mp hzu]
          exact Finset.mem_insert_of_mem hu_a
      have he_sub_b : e ⊆ tetFinset t_b := by
        rw [hTb_eq]
        intro z hz
        rcases Finset.mem_insert.mp hz with hzv | hzu
        · rw [hzv]; exact Finset.mem_insert_self v τ_b
        · rw [Finset.mem_singleton.mp hzu]
          exact Finset.mem_insert_of_mem hu_b
      have he_pos : 0 < e.card := by omega
      have he_simp : V.isSimplexOf e := ⟨Finset.card_pos.mp he_pos, t_a, ht_a, he_sub_a⟩
      let lkEdges_e := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
      let lkVerts_e := Finset.univ.filter (fun w : Fin V.n => ∃ s ∈ lkEdges_e, w ∈ s)
      have hConn_e : IsSimpleGraphConn lkVerts_e lkEdges_e := (hEdgeLk e he2 he_simp).1
      have hEdgeMemProps : ∀ s ∈ lkEdges_e,
          u ∉ s ∧ v ∉ s ∧ s.card = 2 ∧ insert u s ∈ lkTrisOf v := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨t, ht_filt, rfl⟩
        rcases List.mem_filter.mp ht_filt with ⟨ht_mem, het_dec⟩
        have het : e ⊆ tetFinset t := of_decide_eq_true het_dec
        have hu_not : u ∉ tetFinset t \ e :=
          fun hc => (Finset.mem_sdiff.mp hc).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
        have hv_not : v ∉ tetFinset t \ e :=
          fun hc => (Finset.mem_sdiff.mp hc).2 (Finset.mem_insert_self v {u})
        have hs_card : (tetFinset t \ e).card = 2 := by
          have h1 := Finset.card_sdiff_add_card_eq_card het
          have h4 := hCard4 t ht_mem
          omega
        have hv_not_ins : v ∉ insert u (tetFinset t \ e) := by
          intro hc
          rcases Finset.mem_insert.mp hc with hvu | hvs
          · exact huv hvu.symm
          · exact hv_not hvs
        have hInsEq : insert v (insert u (tetFinset t \ e)) = tetFinset t := by
          ext z
          constructor
          · intro hz
            rcases Finset.mem_insert.mp hz with hzv | hz'
            · rw [hzv]; exact het (Finset.mem_insert_self v {u})
            · rcases Finset.mem_insert.mp hz' with hzu | hzs
              · rw [hzu]; exact het (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
              · exact (Finset.mem_sdiff.mp hzs).1
          · intro hzt
            by_cases hzv : z = v
            · rw [hzv]; exact Finset.mem_insert_self v _
            · by_cases hzu : z = u
              · rw [hzu]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self u _)
              · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hzt, ?_⟩))
                intro hze
                rcases Finset.mem_insert.mp hze with rfl | hzu'
                · exact hzv rfl
                · exact hzu (Finset.mem_singleton.mp hzu')
        refine ⟨hu_not, hv_not, hs_card, (hLkTrisMem v _).mpr ⟨hv_not_ins, ?_⟩⟩
        rw [hInsEq]
        exact (hTV_mem _).mpr ⟨t, ht_mem, rfl⟩
      let s_a := tetFinset t_a \ e
      let s_b := tetFinset t_b \ e
      have hs_a : s_a ∈ lkEdges_e :=
        List.mem_map.mpr ⟨t_a, List.mem_filter.mpr ⟨ht_a, decide_eq_true he_sub_a⟩, rfl⟩
      have hs_b : s_b ∈ lkEdges_e :=
        List.mem_map.mpr ⟨t_b, List.mem_filter.mpr ⟨ht_b, decide_eq_true he_sub_b⟩, rfl⟩
      have hIns_sa : insert u s_a = τ_a := by
        dsimp only [s_a, e]
        rw [hTa_eq]
        ext z
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨rfl | hz, hnot⟩)
          · exact hu_a
          · exact False.elim (hnot (Or.inl rfl))
          · exact hz
        · intro hz
          by_cases hzu : z = u
          · exact Or.inl hzu
          · exact Or.inr ⟨Or.inr hz, fun hc => hc.elim (fun hzv => hv_not_a (hzv ▸ hz)) hzu⟩
      have hIns_sb : insert u s_b = τ_b := by
        dsimp only [s_b, e]
        rw [hTb_eq]
        ext z
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨rfl | hz, hnot⟩)
          · exact hu_b
          · exact False.elim (hnot (Or.inl rfl))
          · exact hz
        · intro hz
          by_cases hzu : z = u
          · exact Or.inl hzu
          · exact Or.inr ⟨Or.inr hz, fun hc => hc.elim (fun hzv => hv_not_b (hzv ▸ hz)) hzu⟩
      have hsa_pos : 0 < s_a.card := by have h := (hEdgeMemProps s_a hs_a).2.2.1; omega
      have hsb_pos : 0 < s_b.card := by have h := (hEdgeMemProps s_b hs_b).2.2.1; omega
      obtain ⟨w_a, hw_a⟩ := Finset.card_pos.mp hsa_pos
      obtain ⟨w_b, hw_b⟩ := Finset.card_pos.mp hsb_pos
      have hw_a_lk : w_a ∈ lkVerts_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s_a, hs_a, hw_a⟩
      have hw_b_lk : w_b ∈ lkVerts_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s_b, hs_b, hw_b⟩
      have hWalk_w := hConn_e.2 w_a hw_a_lk w_b hw_b_lk
      rw [← hIns_sa, ← hIns_sb]
      refine hCellWalkRel lkEdges_e
        (fun s₁ s₂ => Relation.ReflTransGen (AdjLk v) (insert u s₁) (insert u s₂))
        (fun _ _ _ => Relation.ReflTransGen.trans) ?_ hWalk_w s_a hs_a hw_a s_b hs_b hw_b
      intro s₁ hs₁ s₂ hs₂ w hw₁ hw₂
      by_cases hEq_s : s₁ = s₂
      · rw [hEq_s]
      · obtain ⟨hu₁, _, hCard₁, hMem₁⟩ := hEdgeMemProps s₁ hs₁
        obtain ⟨hu₂, _, hCard₂, hMem₂⟩ := hEdgeMemProps s₂ hs₂
        have hInter1 : s₁ ∩ s₂ = {w} := by
          have hSub_w : ({w} : Finset (Fin V.n)) ⊆ s₁ ∩ s₂ :=
            Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hw₁, hw₂⟩)
          have hLe2 : (s₁ ∩ s₂).card ≤ 2 := hCard₁ ▸ Finset.card_le_card Finset.inter_subset_left
          have hNe2 : (s₁ ∩ s₂).card ≠ 2 := by
            intro h2
            have heq₁ : s₁ ∩ s₂ = s₁ :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            have heq₂ : s₁ ∩ s₂ = s₂ :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            exact hEq_s (heq₁.symm.trans heq₂)
          have hCardLe1 : (s₁ ∩ s₂).card ≤ 1 := by omega
          exact (Finset.eq_of_subset_of_card_le hSub_w (by simpa using hCardLe1)).symm
        have huw : u ≠ w := fun h => hu₁ (h ▸ hw₁)
        refine Relation.ReflTransGen.single ⟨hMem₁, hMem₂, ?_⟩
        rw [← Finset.insert_inter_distrib, hInter1]
        exact Finset.card_pair huw
    intro τ₁ hτ₁ τ₂ hτ₂
    have hτ₁_pos : 0 < τ₁.card := by have h := hLkTrisCard3 v τ₁ hτ₁; omega
    have hτ₂_pos : 0 < τ₂.card := by have h := hLkTrisCard3 v τ₂ hτ₂; omega
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hτ₁_pos
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hτ₂_pos
    let lkVerts_v := Finset.univ.filter (fun u : Fin V.n => ∃ f ∈ lkTrisOf v, u ∈ f)
    have hConn_v : IsSimpleGraphConn lkVerts_v (lkTrisOf v) := (hVertLk v).1
    have hu₁_lk : u₁ ∈ lkVerts_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ₁, hτ₁, hu₁⟩
    have hu₂_lk : u₂ ∈ lkVerts_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ₂, hτ₂, hu₂⟩
    exact hCellWalkRel (lkTrisOf v) (Relation.ReflTransGen (AdjLk v))
      (fun _ _ _ => Relation.ReflTransGen.trans) hSharedVert
      (hConn_v.2 u₁ hu₁_lk u₂ hu₂_lk) τ₁ hτ₁ hu₁ τ₂ hτ₂ hu₂

  have hClosed : IsClosedCombSurf2 V.n tris_bdry := by
    refine ⟨hNe_bdry, hNodup_bdry, hCard3_bdry, hBdryEdgeDeg2, ?_⟩
    intro v hv
    let bdryLkEdges := (tris_bdry.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let bdryLkVerts := Finset.univ.filter (fun u : Fin V.n => ∃ s ∈ bdryLkEdges, u ∈ s)
    obtain ⟨hNodup_bdryLk, hReg2_bdryLk⟩ := hBdryVertNodupAndReg2 v hv
    refine ⟨?_, hReg2_bdryLk⟩
    rcases (Finset.mem_filter.mp hv).2 with ⟨f₀_b, hf₀_mem, hvf₀⟩
    have hf₀_bdry : V.isBdryFace f₀_b := (hMem_bdry f₀_b).mp hf₀_mem
    let s₀ : Finset (Fin V.n) := f₀_b \ {v}
    have hs₀_mem : s₀ ∈ bdryLkEdges :=
      List.mem_map.mpr ⟨f₀_b, List.mem_filter.mpr ⟨hf₀_mem, decide_eq_true hvf₀⟩, rfl⟩
    have hs₀_card2 : s₀.card = 2 := by
      dsimp only [s₀]
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hvf₀)
      rw [Finset.card_singleton] at h1
      have hf3 : f₀_b.card = 3 := hf₀_bdry.1
      omega
    have hs₀_pos : 0 < s₀.card := by omega
    obtain ⟨u₀, hu₀_s₀⟩ := Finset.card_pos.mp hs₀_pos
    have hu₀_bdryLk : u₀ ∈ bdryLkVerts :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₀, hs₀_mem, hu₀_s₀⟩
    let lkTris := lkTrisOf v
    let T_Lv : Finset (Finset (Fin V.n)) := lkTris.toFinset
    let lkEdgesSet := (Finset.univ : Finset (Finset (Fin V.n))).filter
      (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
    let lkVerts := Finset.univ.filter (fun u : Fin V.n => ∃ f ∈ lkTris, u ∈ f)
    have hVL := hVertLk v
    have hConn_Lv : IsSimpleGraphConn lkVerts lkTris := hVL.1
    have hChi1 : (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1 :=
      hVL.2.1 ⟨f₀_b, hf₀_bdry, hvf₀⟩
    have hTLv_card : T_Lv.card = lkTris.length := List.toFinset_card_of_nodup (hLkTrisNodup v)
    have hBdryLkMem : ∀ s : Finset (Fin V.n),
        s ∈ bdryLkEdges ↔ v ∉ s ∧ insert v s ∈ F_bdry := by
      intro s
      dsimp only [bdryLkEdges]
      rw [List.mem_map]
      constructor
      · rintro ⟨f, hf_filt, rfl⟩
        rcases List.mem_filter.mp hf_filt with ⟨hf_mem, hvf_dec⟩
        have hvf : v ∈ f := of_decide_eq_true hvf_dec
        refine ⟨fun hc => (Finset.mem_sdiff.mp hc).2 (Finset.mem_singleton_self v), ?_⟩
        rw [hInsertSdiff hvf, ← hToFin_bdry]
        exact List.mem_toFinset.mpr hf_mem
      · rintro ⟨hv_not, hInsB⟩
        have hInsMem : insert v s ∈ tris_bdry := Finset.mem_toList.mpr hInsB
        refine ⟨insert v s, List.mem_filter.mpr ⟨hInsMem, decide_eq_true (Finset.mem_insert_self v s)⟩, ?_⟩
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hz, hzv⟩
          · exact False.elim (hzv rfl)
          · exact hz
        · intro hz
          exact ⟨Or.inr hz, fun hzv => hv_not (hzv ▸ hz)⟩
    have hBdrySubLkEdges : ∀ s ∈ bdryLkEdges, s ∈ lkEdgesSet := by
      intro s hs
      rcases (hBdryLkMem s).mp hs with ⟨hv_not, hInsB⟩
      have hIns_bdry : V.isBdryFace (insert v s) := (hMem_Fbdry _).mp hInsB
      obtain ⟨t, ht, hst⟩ := hBdryHasTet (insert v s) hIns_bdry
      have hs2 : s.card = 2 := by
        have h3 := hIns_bdry.1
        have hIns := Finset.card_insert_of_notMem hv_not
        omega
      have hv_tet : v ∈ tetFinset t := hst (Finset.mem_insert_self v s)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2, tetFinset t \ {v}, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hv_tet⟩, rfl⟩
      · intro z hz
        exact Finset.mem_sdiff.mpr
          ⟨hst (Finset.mem_insert_of_mem hz),
           fun h => hv_not ((Finset.mem_singleton.mp h) ▸ hz)⟩
    have hLkEdgeDeg : ∀ s ∈ lkEdgesSet,
        (T_Lv.filter (fun τ => s ⊆ τ)).card =
        (T_V.filter (fun T => insert v s ⊆ T)).card := by
      intro s hs
      rcases (Finset.mem_filter.mp hs).2 with ⟨_, τ₀, hτ₀, hsτ₀⟩
      have hv_not_s : v ∉ s := fun hvs => ((hLkTrisMem v τ₀).mp hτ₀).1 (hsτ₀ hvs)
      refine Finset.card_bij (fun τ _ => insert v τ) ?_ ?_ ?_
      · intro τ hτ
        rcases Finset.mem_filter.mp hτ with ⟨hτ_mem, hsτ⟩
        have hInsT : insert v τ ∈ T_V := ((hLkTrisMem v τ).mp (List.mem_toFinset.mp hτ_mem)).2
        exact Finset.mem_filter.mpr ⟨hInsT, Finset.insert_subset_insert v hsτ⟩
      · intro τ₁ hτ₁ τ₂ hτ₂ hEq
        have hv₁ : v ∉ τ₁ := ((hLkTrisMem v τ₁).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hτ₁).1)).1
        have hv₂ : v ∉ τ₂ := ((hLkTrisMem v τ₂).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hτ₂).1)).1
        ext z
        constructor
        · intro hz
          have hzIns : z ∈ insert v τ₂ := hEq ▸ Finset.mem_insert_of_mem hz
          rcases Finset.mem_insert.mp hzIns with rfl | hz₂
          · exact False.elim (hv₁ hz)
          · exact hz₂
        · intro hz
          have hzIns : z ∈ insert v τ₁ := hEq.symm ▸ Finset.mem_insert_of_mem hz
          rcases Finset.mem_insert.mp hzIns with rfl | hz₁
          · exact False.elim (hv₂ hz)
          · exact hz₁
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTV, hInsSub⟩
        have hvT : v ∈ T := hInsSub (Finset.mem_insert_self v s)
        have hτ_mem : T \ {v} ∈ T_Lv := by
          refine List.mem_toFinset.mpr ((hLkTrisMem v (T \ {v})).mpr ⟨?_, ?_⟩)
          · exact fun hc => (Finset.mem_sdiff.mp hc).2 (Finset.mem_singleton_self v)
          · rw [hInsertSdiff hvT]; exact hTV
        have hsSub : s ⊆ T \ {v} := by
          intro z hz
          exact Finset.mem_sdiff.mpr
            ⟨hInsSub (Finset.mem_insert_of_mem hz),
             fun h => hv_not_s ((Finset.mem_singleton.mp h) ▸ hz)⟩
        exact ⟨T \ {v}, Finset.mem_filter.mpr ⟨hτ_mem, hsSub⟩, hInsertSdiff hvT⟩
    have hLkEdgeDichot : ∀ s ∈ lkEdgesSet,
        (s ∈ bdryLkEdges → (T_Lv.filter (fun τ => s ⊆ τ)).card = 1) ∧
        (s ∉ bdryLkEdges → (T_Lv.filter (fun τ => s ⊆ τ)).card = 2) := by
      intro s hs
      rcases (Finset.mem_filter.mp hs).2 with ⟨hs2, τ₀, hτ₀, hsτ₀⟩
      rcases (hLkTrisMem v τ₀).mp hτ₀ with ⟨hv_not_τ₀, hIns_τ₀⟩
      have hv_not_s : v ∉ s := fun hc => hv_not_τ₀ (hsτ₀ hc)
      have hCard3 : (insert v s).card = 3 := by
        rw [Finset.card_insert_of_notMem hv_not_s, hs2]
      obtain ⟨t₀, ht₀, hTt₀⟩ := (hTV_mem _).mp hIns_τ₀
      have hSimp : V.isSimplexOf (insert v s) := by
        refine ⟨Finset.card_pos.mp (by omega), t₀, ht₀, ?_⟩
        rw [hTt₀]
        exact Finset.insert_subset_insert v hsτ₀
      rw [hLkEdgeDeg s hs, ← hTetMultEq (insert v s)]
      constructor
      · intro hs_b
        exact ((hMem_Fbdry _).mp ((hBdryLkMem s).mp hs_b).2).2
      · intro hs_nb
        rcases hFaceDeg (insert v s) hCard3 hSimp with h1 | h2
        · exfalso
          exact hs_nb ((hBdryLkMem s).mpr ⟨hv_not_s, (hMem_Fbdry _).mpr ⟨hCard3, h1⟩⟩)
        · exact h2
    let d0_Lv := incLin (fun (u : ↥lkVerts) (s : ↥lkEdgesSet) => u.1 ∈ s.1)
    let p1_Lv := incLin (fun (s : ↥lkEdgesSet) (u : ↥lkVerts) => u.1 ∈ s.1)
    let p2_Lv := incLin (fun (τ : ↥T_Lv) (s : ↥lkEdgesSet) => s.1 ⊆ τ.1)
    have hRangeP2_le_KerP1 : LinearMap.range p2_Lv ≤ LinearMap.ker p1_Lv := by
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      funext u
      change (∑ s : ↥lkEdgesSet, if u.1 ∈ s.1 then (∑ τ : ↥T_Lv, if s.1 ⊆ τ.1 then c τ else 0) else 0) = 0
      have hSwap : (∑ s : ↥lkEdgesSet, if u.1 ∈ s.1 then (∑ τ : ↥T_Lv, if s.1 ⊆ τ.1 then c τ else 0) else 0) =
          ∑ τ : ↥T_Lv, ∑ s : ↥lkEdgesSet, if (u.1 ∈ s.1 ∧ s.1 ⊆ τ.1) then c τ else 0 := by
        have h1 : ∀ s : ↥lkEdgesSet,
            (if u.1 ∈ s.1 then (∑ τ : ↥T_Lv, if s.1 ⊆ τ.1 then c τ else 0) else 0) =
            ∑ τ : ↥T_Lv, if (u.1 ∈ s.1 ∧ s.1 ⊆ τ.1) then c τ else 0 := by
          intro s
          by_cases hus : u.1 ∈ s.1
          · simp [hus]
          · simp [hus]
        simp_rw [h1]
        exact Finset.sum_comm
      rw [hSwap]
      refine Finset.sum_eq_zero fun τ _ => ?_
      by_cases huτ : u.1 ∈ τ.1
      · have h2 : (lkEdgesSet.filter (fun s => ({u.1} : Finset (Fin V.n)) ⊆ s ∧ s ⊆ τ.1)).card = 2 := by
          refine hIntervalCardTwo lkEdgesSet {u.1} τ.1 (Finset.singleton_subset_iff.mpr huτ) ?_ ?_ ?_
          · rw [hLkTrisCard3 v τ.1 (List.mem_toFinset.mp τ.2), Finset.card_singleton]
          · intro s hs _ _; exact (Finset.mem_filter.mp hs).2.1
          · intro s hsCard _ hsτ
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hsCard,
              τ.1, List.mem_toFinset.mp τ.2, hsτ⟩
        have hEqQ : (fun s : ↥lkEdgesSet => if (u.1 ∈ s.1 ∧ s.1 ⊆ τ.1) then c τ else 0) =
            (fun s : ↥lkEdgesSet => if (({u.1} : Finset (Fin V.n)) ⊆ s.1 ∧ s.1 ⊆ τ.1) then c τ else 0) := by
          funext s
          simp only [Finset.singleton_subset_iff]
        rw [hEqQ]
        exact hSumConstSubtypeCardTwoZero lkEdgesSet _ h2 (c τ)
      · refine Finset.sum_eq_zero fun s _ => ?_
        have hFalse : ¬ (u.1 ∈ s.1 ∧ s.1 ⊆ τ.1) := fun h => huτ (h.2 h.1)
        simp [hFalse]
    have hu₀_lkVerts : u₀ ∈ lkVerts := by
      have hs₀_lk : s₀ ∈ lkEdgesSet := hBdrySubLkEdges s₀ hs₀_mem
      rcases (Finset.mem_filter.mp hs₀_lk).2 with ⟨_, τ₀, hτ₀, hs₀τ₀⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ₀, hτ₀, hs₀τ₀ hu₀_s₀⟩
    have hKerD0Lv_rank1 : Module.finrank (ZMod 2) (LinearMap.ker d0_Lv) = 1 := by
      let u_base : ↥lkVerts := ⟨u₀, hu₀_lkVerts⟩
      let evBase : LinearMap.ker d0_Lv →ₗ[ZMod 2] ZMod 2 := {
        toFun := fun ψ => ψ.1 u_base
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
      }
      have hBijEv : Function.Bijective evBase := by
        refine ⟨?_, ?_⟩
        · intro ψ₁ ψ₂ hEq
          change ψ₁.1 u_base = ψ₂.1 u_base at hEq
          suffices ∀ ψ : LinearMap.ker d0_Lv, ∀ u : ↥lkVerts, ψ.1 u = ψ.1 u_base by
            apply Subtype.ext; funext u
            rw [this ψ₁ u, this ψ₂ u, hEq]
          intro ψ u
          have hStep : ∀ a b : Fin V.n, (∃ τ ∈ lkTris, a ∈ τ ∧ b ∈ τ) →
              ∀ (ha : a ∈ lkVerts) (hb : b ∈ lkVerts), ψ.1 ⟨a, ha⟩ = ψ.1 ⟨b, hb⟩ := by
            rintro a b ⟨τ, hτ, haτ, hbτ⟩ ha hb
            by_cases hab : a = b
            · subst hab; rfl
            · have hs_ab : ({a, b} : Finset (Fin V.n)) ∈ lkEdgesSet := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab, τ, hτ, ?_⟩
                intro z hz
                rcases Finset.mem_insert.mp hz with hza | hzb
                · rw [hza]; exact haτ
                · rw [Finset.mem_singleton.mp hzb]; exact hbτ
              have h0 : (d0_Lv ψ.1) ⟨{a, b}, hs_ab⟩ = 0 :=
                congrFun (LinearMap.mem_ker.mp ψ.2) ⟨{a, b}, hs_ab⟩
              change (∑ w : ↥lkVerts, if w.1 ∈ ({a, b} : Finset (Fin V.n)) then ψ.1 w else 0) = 0 at h0
              rw [← Finset.sum_filter] at h0
              have hCard2 : ((Finset.univ : Finset ↥lkVerts).filter
                  (fun w => w.1 ∈ ({a, b} : Finset (Fin V.n)))).card = 2 := by
                rw [hSubtypeFilterCard lkVerts (fun w => w ∈ ({a, b} : Finset (Fin V.n)))]
                have hSubEq : lkVerts.filter (fun w => w ∈ ({a, b} : Finset (Fin V.n))) = {a, b} := by
                  ext z
                  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun h => h.2, fun h => ⟨h.elim (fun hza => hza ▸ ha) (fun hzb => hzb ▸ hb), h⟩⟩
                rw [hSubEq, Finset.card_pair hab]
              exact (hSumCardTwoEqZero _ hCard2 ψ.1).mp h0
                ⟨a, ha⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self a {b}⟩)
                ⟨b, hb⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩)
          have hWalk := hConn_Lv.2 u_base.1 u_base.2 u.1 u.2
          have hGen : ∀ x : Fin V.n,
              Relation.ReflTransGen (fun a b => ∃ τ ∈ lkTris, a ∈ τ ∧ b ∈ τ) u_base.1 x →
              ∀ hx : x ∈ lkVerts, ψ.1 ⟨x, hx⟩ = ψ.1 u_base := by
            intro x hW
            induction hW with
            | refl => intro _; rfl
            | tail _ hxy ih =>
                intro hx
                rcases hxy with ⟨τ, hτ, hyτ, hxτ⟩
                have hy_lk : _ ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ, hτ, hyτ⟩
                exact (hStep _ _ ⟨τ, hτ, hyτ, hxτ⟩ hy_lk hx).symm.trans (ih hy_lk)
          exact hGen u.1 hWalk u.2
        · intro val
          refine ⟨⟨fun _ => val, LinearMap.mem_ker.mpr ?_⟩, rfl⟩
          funext s
          change (∑ w : ↥lkVerts, if w.1 ∈ s.1 then val else 0) = 0
          have h2 : (lkVerts.filter (fun w => w ∈ s.1)).card = 2 := by
            rcases (Finset.mem_filter.mp s.2).2 with ⟨hs2, τ, hτ, hsτ⟩
            have hEqS : lkVerts.filter (fun w => w ∈ s.1) = s.1 := by
              ext z
              simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun hzs =>
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ, hτ, hsτ hzs⟩, hzs⟩⟩
            rw [hEqS, hs2]
          exact hSumConstSubtypeCardTwoZero lkVerts _ h2 val
      rw [(LinearEquiv.ofBijective evBase hBijEv).finrank_eq, Module.finrank_self]
    have hLvConst : ∀ c : ↥T_Lv → ZMod 2,
        (∀ s : ↥lkEdgesSet, s.1 ∉ bdryLkEdges → (p2_Lv c) s = 0) →
        ∀ τ₁ τ₂ : ↥T_Lv, c τ₁ = c τ₂ := by
      intro c hZeroInt τ₁ τ₂
      have hAdjEq : ∀ a b : Finset (Fin V.n), AdjLk v a b →
          ∀ (ha : a ∈ T_Lv) (hb : b ∈ T_Lv), c ⟨a, ha⟩ = c ⟨b, hb⟩ := by
        rintro a b ⟨ha_lk, hb_lk, hInter2⟩ ha hb
        have hab_ne : a ≠ b := by
          intro hEq
          have h3 := hLkTrisCard3 v a ha_lk
          rw [← hEq, Finset.inter_self] at hInter2
          omega
        let s_ab := a ∩ b
        have hs_ab : s_ab ∈ lkEdgesSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInter2, a, ha_lk, Finset.inter_subset_left⟩
        have hGe2 : 2 ≤ (T_Lv.filter (fun τ => s_ab ⊆ τ)).card := by
          have hPairSub : ({a, b} : Finset (Finset (Fin V.n))) ⊆ T_Lv.filter (fun τ => s_ab ⊆ τ) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxb
            · exact Finset.mem_filter.mpr ⟨ha, Finset.inter_subset_left⟩
            · rw [Finset.mem_singleton.mp hxb]
              exact Finset.mem_filter.mpr ⟨hb, Finset.inter_subset_right⟩
          simpa [Finset.card_pair hab_ne] using Finset.card_le_card hPairSub
        have hs_not_b : s_ab ∉ bdryLkEdges := by
          intro hsb
          have h1 := (hLkEdgeDichot s_ab hs_ab).1 hsb
          omega
        have hCard2 := (hLkEdgeDichot s_ab hs_ab).2 hs_not_b
        have h0 := hZeroInt ⟨s_ab, hs_ab⟩ hs_not_b
        change (∑ τ : ↥T_Lv, if s_ab ⊆ τ.1 then c τ else 0) = 0 at h0
        rw [← Finset.sum_filter] at h0
        have hSubCard2 : ((Finset.univ : Finset ↥T_Lv).filter (fun τ => s_ab ⊆ τ.1)).card = 2 := by
          rw [hSubtypeFilterCard]; exact hCard2
        exact (hSumCardTwoEqZero _ hSubCard2 c).mp h0
          ⟨a, ha⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_left⟩)
          ⟨b, hb⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_right⟩)
      have hWalk := hLkDualConn v τ₁.1 (List.mem_toFinset.mp τ₁.2) τ₂.1 (List.mem_toFinset.mp τ₂.2)
      have hGen : ∀ x : Finset (Fin V.n), Relation.ReflTransGen (AdjLk v) τ₁.1 x →
          ∀ hx : x ∈ T_Lv, c τ₁ = c ⟨x, hx⟩ := by
        intro x hW
        induction hW with
        | refl => intro _; rfl
        | tail _ hxy ih =>
            intro hx
            have hy : _ ∈ T_Lv := List.mem_toFinset.mpr hxy.1
            exact (ih hy).trans (hAdjEq _ _ hxy hy hx)
      exact hGen τ₂.1 hWalk τ₂.2
    have hInjP2 : Function.Injective p2_Lv := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      have hc0 := LinearMap.mem_ker.mp hc
      have hConst := hLvConst c (fun s _ => congrFun hc0 s)
      have hs₀_lk : s₀ ∈ lkEdgesSet := hBdrySubLkEdges s₀ hs₀_mem
      have hCard1 : (T_Lv.filter (fun τ => s₀ ⊆ τ)).card = 1 :=
        (hLkEdgeDichot s₀ hs₀_lk).1 hs₀_mem
      obtain ⟨τ₀, hτ₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < (T_Lv.filter (fun τ => s₀ ⊆ τ)).card)
      rcases Finset.mem_filter.mp hτ₀_mem with ⟨hτ₀_TLv, hs₀_sub⟩
      have hEval0 : (p2_Lv c) ⟨s₀, hs₀_lk⟩ = 0 := congrFun hc0 ⟨s₀, hs₀_lk⟩
      change (∑ τ : ↥T_Lv, if s₀ ⊆ τ.1 then c τ else 0) = 0 at hEval0
      rw [hSumSubtypeCardOne T_Lv (fun τ => s₀ ⊆ τ) hCard1 ⟨τ₀, hτ₀_TLv⟩ hs₀_sub c] at hEval0
      funext τ
      exact (hConst τ ⟨τ₀, hτ₀_TLv⟩).trans hEval0
    have hRankD0 := LinearMap.finrank_range_add_finrank_ker d0_Lv
    rw [Module.finrank_pi, Fintype.card_coe, hKerD0Lv_rank1] at hRankD0
    have hRankTransLv : Module.finrank (ZMod 2) (LinearMap.range d0_Lv) +
        Module.finrank (ZMod 2) (LinearMap.ker p1_Lv) = lkEdgesSet.card := by
      simpa only [Fintype.card_coe] using
        hTransposeRank (fun (u : ↥lkVerts) (s : ↥lkEdgesSet) => u.1 ∈ s.1)
    have hRankP2 : Module.finrank (ZMod 2) (LinearMap.range p2_Lv) = lkTris.length := by
      rw [LinearMap.finrank_range_of_inj hInjP2, Module.finrank_pi, Fintype.card_coe, hTLv_card]
    have hRankEqLv : Module.finrank (ZMod 2) (LinearMap.range p2_Lv) =
        Module.finrank (ZMod 2) (LinearMap.ker p1_Lv) := by omega
    have hRangeEqKerLv : LinearMap.range p2_Lv = LinearMap.ker p1_Lv :=
      Submodule.eq_of_le_of_finrank_eq hRangeP2_le_KerP1 hRankEqLv
    let RelBdry : Fin V.n → Fin V.n → Prop := fun a b => ∃ s ∈ bdryLkEdges, a ∈ s ∧ b ∈ s
    let C₀ : Finset (Fin V.n) := bdryLkVerts.filter
      (fun u => @decide (Relation.ReflTransGen RelBdry u₀ u) (Classical.propDecidable _))
    let E₀ : Finset (Finset (Fin V.n)) := bdryLkEdges.toFinset.filter (fun s => s ⊆ C₀)
    have hUnionClosed : ∀ s ∈ bdryLkEdges, ∀ x ∈ s, x ∈ C₀ → s ⊆ C₀ := by
      intro s hs x hxs hxC y hys
      have hxWalk : Relation.ReflTransGen RelBdry u₀ x :=
        @of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.mp hxC).2
      have hy_lk : y ∈ bdryLkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hys⟩
      exact Finset.mem_filter.mpr ⟨hy_lk, @decide_eq_true _ (Classical.propDecidable _)
        (Relation.ReflTransGen.tail hxWalk ⟨s, hs, hxs, hys⟩)⟩
    have hs₀_E0 : s₀ ∈ E₀ := by
      have hu₀_C0 : u₀ ∈ C₀ := Finset.mem_filter.mpr
        ⟨hu₀_bdryLk, @decide_eq_true _ (Classical.propDecidable _) Relation.ReflTransGen.refl⟩
      exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hs₀_mem, hUnionClosed s₀ hs₀_mem u₀ hu₀_s₀ hu₀_C0⟩
    let ind_E0 : ↥lkEdgesSet → ZMod 2 := fun s => if s.1 ∈ E₀ then 1 else 0
    have hIndKer : ind_E0 ∈ LinearMap.ker p1_Lv := by
      rw [LinearMap.mem_ker]
      funext u
      change (∑ s : ↥lkEdgesSet, if u.1 ∈ s.1 then (if s.1 ∈ E₀ then (1 : ZMod 2) else 0) else 0) = 0
      have hSimpSum : (∑ s : ↥lkEdgesSet, if u.1 ∈ s.1 then (if s.1 ∈ E₀ then (1 : ZMod 2) else 0) else 0) =
          ∑ s : ↥lkEdgesSet, if (u.1 ∈ s.1 ∧ s.1 ∈ E₀) then (1 : ZMod 2) else 0 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h1 : u.1 ∈ s.1 <;> by_cases h2 : s.1 ∈ E₀ <;> simp [h1, h2]
      rw [hSimpSum]
      by_cases huC : u.1 ∈ C₀
      · have hu_bdry : u.1 ∈ bdryLkVerts := (Finset.mem_filter.mp huC).1
        have hCard2 : (lkEdgesSet.filter (fun s => u.1 ∈ s ∧ s ∈ E₀)).card = 2 := by
          have hSetEq : lkEdgesSet.filter (fun s => u.1 ∈ s ∧ s ∈ E₀) =
              bdryLkEdges.toFinset.filter (fun s => u.1 ∈ s) := by
            ext s
            simp only [Finset.mem_filter, List.mem_toFinset]
            constructor
            · rintro ⟨_, hus, hsE0⟩
              exact ⟨List.mem_toFinset.mp (Finset.mem_filter.mp hsE0).1, hus⟩
            · rintro ⟨hs_b, hus⟩
              exact ⟨hBdrySubLkEdges s hs_b, hus,
                Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs_b, hUnionClosed s hs_b u.1 hus huC⟩⟩
          rw [hSetEq, hFilterCard bdryLkEdges hNodup_bdryLk (fun s => u.1 ∈ s)]
          exact hReg2_bdryLk u.1 hu_bdry
        exact hSumConstSubtypeCardTwoZero lkEdgesSet _ hCard2 1
      · refine Finset.sum_eq_zero fun s _ => ?_
        have hFalse : ¬ (u.1 ∈ s.1 ∧ s.1 ∈ E₀) :=
          fun h => huC ((Finset.mem_filter.mp h.2).2 h.1)
        simp [hFalse]
    rw [← hRangeEqKerLv] at hIndKer
    rcases hIndKer with ⟨c₀, hc₀⟩
    have hc₀_const : ∀ τ₁ τ₂ : ↥T_Lv, c₀ τ₁ = c₀ τ₂ := by
      refine hLvConst c₀ fun s hs_nb => ?_
      rw [congrFun hc₀ s]
      have hs_not_E0 : s.1 ∉ E₀ :=
        fun h => hs_nb (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
      simp [ind_E0, hs_not_E0]
    have hs₀_lk : s₀ ∈ lkEdgesSet := hBdrySubLkEdges s₀ hs₀_mem
    have hCard1_s0 : (T_Lv.filter (fun τ => s₀ ⊆ τ)).card = 1 :=
      (hLkEdgeDichot s₀ hs₀_lk).1 hs₀_mem
    obtain ⟨τ₀, hτ₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < (T_Lv.filter (fun τ => s₀ ⊆ τ)).card)
    rcases Finset.mem_filter.mp hτ₀_mem with ⟨hτ₀_TLv, hs₀_sub⟩
    have hEval_s0 : (p2_Lv c₀) ⟨s₀, hs₀_lk⟩ = 1 := by
      rw [congrFun hc₀ ⟨s₀, hs₀_lk⟩]
      simp [ind_E0, hs₀_E0]
    change (∑ τ : ↥T_Lv, if s₀ ⊆ τ.1 then c₀ τ else 0) = 1 at hEval_s0
    rw [hSumSubtypeCardOne T_Lv (fun τ => s₀ ⊆ τ) hCard1_s0 ⟨τ₀, hτ₀_TLv⟩ hs₀_sub c₀] at hEval_s0
    have hAllReach : ∀ u ∈ bdryLkVerts, Relation.ReflTransGen RelBdry u₀ u := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨s_u, hs_u, hus_u⟩
      have hs_u_lk : s_u ∈ lkEdgesSet := hBdrySubLkEdges s_u hs_u
      have hCard1_su : (T_Lv.filter (fun τ => s_u ⊆ τ)).card = 1 :=
        (hLkEdgeDichot s_u hs_u_lk).1 hs_u
      obtain ⟨τ_u, hτ_u_mem⟩ := Finset.card_pos.mp (by omega : 0 < (T_Lv.filter (fun τ => s_u ⊆ τ)).card)
      rcases Finset.mem_filter.mp hτ_u_mem with ⟨hτ_u_TLv, hs_u_sub⟩
      have hVal_su : ind_E0 ⟨s_u, hs_u_lk⟩ = 1 := by
        rw [← congrFun hc₀ ⟨s_u, hs_u_lk⟩]
        change (∑ τ : ↥T_Lv, if s_u ⊆ τ.1 then c₀ τ else 0) = 1
        rw [hSumSubtypeCardOne T_Lv (fun τ => s_u ⊆ τ) hCard1_su ⟨τ_u, hτ_u_TLv⟩ hs_u_sub c₀]
        exact (hc₀_const ⟨τ_u, hτ_u_TLv⟩ ⟨τ₀, hτ₀_TLv⟩).trans hEval_s0
      have hs_u_E0 : s_u ∈ E₀ := by
        by_contra hNot
        simp [ind_E0, hNot] at hVal_su
      have hu_C0 : u ∈ C₀ := (Finset.mem_filter.mp hs_u_E0).2 hus_u
      exact @of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.mp hu_C0).2
    refine ⟨⟨u₀, hu₀_bdryLk⟩, fun u₁ hu₁ u₂ hu₂ => ?_⟩
    have hSymmRel : ∀ a b, RelBdry a b → RelBdry b a := by
      rintro a b ⟨s, hs, ha, hb⟩
      exact ⟨s, hs, hb, ha⟩
    exact Relation.ReflTransGen.trans
      (hReflTransSymm hSymmRel (hAllReach u₁ hu₁)) (hAllReach u₂ hu₂)

  
  
  
  have hFaceSplitCard : F_int.card + F_bdry.card = F_V.card :=
    Finset.card_sdiff_add_card_eq_card hSub_Fbdry

  have hBdryEdgeFaceInc : 2 * E_B.card = 3 * F_bdry.card := by
    have hL : (∑ e ∈ E_B, ∑ f ∈ F_bdry, if e ⊆ f then (1 : ℕ) else 0) = 2 * E_B.card := by
      have hEach : ∀ e ∈ E_B, (∑ f ∈ F_bdry, if e ⊆ f then (1 : ℕ) else 0) = 2 := by
        intro e he
        rw [← Finset.card_filter, ← hToFin_bdry, hFilterCard tris_bdry hNodup_bdry (fun f => e ⊆ f)]
        exact hBdryEdgeDeg2 e he
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
    have hR : (∑ f ∈ F_bdry, ∑ e ∈ E_B, if e ⊆ f then (1 : ℕ) else 0) = 3 * F_bdry.card := by
      have hEach : ∀ f ∈ F_bdry, (∑ e ∈ E_B, if e ⊆ f then (1 : ℕ) else 0) = 3 := by
        intro f hf
        rw [← Finset.card_filter]
        have hf_mem : f ∈ tris_bdry := Finset.mem_toList.mpr hf
        have hSetEq : E_B.filter (fun e => e ⊆ f) = f.powersetCard 2 := by
          ext e
          simp only [E_B, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powersetCard]
          exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, f, hf_mem, h.1⟩, h.1⟩⟩
        rw [hSetEq, Finset.card_powersetCard, hCard3_bdry f hf_mem]
        rfl
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hL, Finset.sum_comm, hR]

  have hFaceTetInc : F_bdry.card + 2 * F_int.card = 4 * T_V.card := by
    have hDisj : Disjoint F_int F_bdry := Finset.sdiff_disjoint
    have hUnion : F_int ∪ F_bdry = F_V := Finset.sdiff_union_of_subset hSub_Fbdry
    have hL : (∑ f ∈ F_V, ∑ T ∈ T_V, if f ⊆ T then (1 : ℕ) else 0) =
        2 * F_int.card + F_bdry.card := by
      rw [← hUnion, Finset.sum_union hDisj]
      have hIntSum : (∑ f ∈ F_int, ∑ T ∈ T_V, if f ⊆ T then (1 : ℕ) else 0) = 2 * F_int.card := by
        have hEach : ∀ f ∈ F_int, (∑ T ∈ T_V, if f ⊆ T then (1 : ℕ) else 0) = 2 := by
          intro f hf
          rw [← Finset.card_filter]
          exact hFint_deg2 f hf
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
      have hBdrySum : (∑ f ∈ F_bdry, ∑ T ∈ T_V, if f ⊆ T then (1 : ℕ) else 0) = F_bdry.card := by
        have hEach : ∀ f ∈ F_bdry, (∑ T ∈ T_V, if f ⊆ T then (1 : ℕ) else 0) = 1 := by
          intro f hf
          rw [← Finset.card_filter, ← hTetMultEq f]
          exact ((hMem_Fbdry f).mp hf).2
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hIntSum, hBdrySum]
    have hR : (∑ T ∈ T_V, ∑ f ∈ F_V, if f ⊆ T then (1 : ℕ) else 0) = 4 * T_V.card := by
      have hEach : ∀ T ∈ T_V, (∑ f ∈ F_V, if f ⊆ T then (1 : ℕ) else 0) = 4 := by
        intro T hT
        rw [← Finset.card_filter]
        obtain ⟨t, ht, hTt⟩ := (hTV_mem T).mp hT
        have hSetEq : F_V.filter (fun f => f ⊆ T) = T.powersetCard 3 := by
          ext f
          simp only [F_V, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
          exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, t, ht, hTt ▸ h.1⟩, h.1⟩⟩
        rw [hSetEq, Finset.card_powersetCard, hTV_card4 T hT]
        rfl
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
    have hEq := hL.symm.trans (Finset.sum_comm.trans hR)
    omega

  have hSumLkTris : (∑ v : Fin V.n, (lkTrisOf v).length) = 4 * T_V.card := by
    have hEach : ∀ v : Fin V.n, (lkTrisOf v).length = (T_V.filter (fun T => v ∈ T)).card := by
      intro v
      dsimp only [lkTrisOf]
      rw [List.length_map]
      have hSub : (V.tets.filter (fun t => decide (v ∈ tetFinset t))).length =
          (V.tets.filter (fun t => decide (({v} : Finset (Fin V.n)) ⊆ tetFinset t))).length := by
        congr 1
        refine List.filter_congr fun t _ => ?_
        simp [Finset.singleton_subset_iff]
      rw [hSub, hTetMultEq {v}]
      congr 1
      ext T
      simp [Finset.singleton_subset_iff]
    simp_rw [hEach, Finset.card_filter]
    rw [Finset.sum_comm]
    have hEachT : ∀ T ∈ T_V, (∑ v : Fin V.n, if v ∈ T then (1 : ℕ) else 0) = 4 := by
      intro T hT
      rw [← Finset.card_filter]
      have hEqT : (Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ T) = T := by
        ext v; simp
      rw [hEqT, hTV_card4 T hT]
    rw [Finset.sum_congr rfl hEachT, Finset.sum_const, smul_eq_mul, mul_comm]

  have hSumLkEdges : (∑ v : Fin V.n,
      ((Finset.univ : Finset (Finset (Fin V.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTrisOf v, s ⊆ f)).card) = 3 * F_V.card := by
    have hEach : ∀ v : Fin V.n,
        ((Finset.univ : Finset (Finset (Fin V.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTrisOf v, s ⊆ f)).card =
        (F_V.filter (fun f => v ∈ f)).card := by
      intro v
      refine Finset.card_bij (fun s _ => insert v s) ?_ ?_ ?_
      · intro s hs
        rcases (Finset.mem_filter.mp hs).2 with ⟨hs2, τ, hτ, hsτ⟩
        rcases (hLkTrisMem v τ).mp hτ with ⟨hv_not_τ, hIns_τ⟩
        have hv_not_s : v ∉ s := fun hc => hv_not_τ (hsτ hc)
        obtain ⟨t, ht, hTt⟩ := (hTV_mem _).mp hIns_τ
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [Finset.card_insert_of_notMem hv_not_s, hs2], t, ht, ?_⟩, Finset.mem_insert_self v s⟩
        rw [hTt]
        exact Finset.insert_subset_insert v hsτ
      · intro s₁ hs₁ s₂ hs₂ hEq
        rcases (Finset.mem_filter.mp hs₁).2 with ⟨_, τ₁, hτ₁, hsτ₁⟩
        rcases (Finset.mem_filter.mp hs₂).2 with ⟨_, τ₂, hτ₂, hsτ₂⟩
        have hv₁ : v ∉ s₁ := fun hc => ((hLkTrisMem v τ₁).mp hτ₁).1 (hsτ₁ hc)
        have hv₂ : v ∉ s₂ := fun hc => ((hLkTrisMem v τ₂).mp hτ₂).1 (hsτ₂ hc)
        ext z
        constructor
        · intro hz
          have hzIns : z ∈ insert v s₂ := hEq ▸ Finset.mem_insert_of_mem hz
          rcases Finset.mem_insert.mp hzIns with rfl | hz₂
          · exact False.elim (hv₁ hz)
          · exact hz₂
        · intro hz
          have hzIns : z ∈ insert v s₁ := hEq.symm ▸ Finset.mem_insert_of_mem hz
          rcases Finset.mem_insert.mp hzIns with rfl | hz₁
          · exact False.elim (hv₂ hz)
          · exact hz₁
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfV, hvf⟩
        rcases (Finset.mem_filter.mp hfV).2 with ⟨hf3, t, ht, hft⟩
        have hvt : v ∈ tetFinset t := hft hvf
        have hs2 : (f \ {v}).card = 2 := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hvf)
          rw [Finset.card_singleton] at h1
          omega
        refine ⟨f \ {v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2, tetFinset t \ {v}, ?_,
          Finset.sdiff_subset_sdiff hft Finset.Subset.rfl⟩, hInsertSdiff hvf⟩
        exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hvt⟩, rfl⟩
    simp_rw [hEach, Finset.card_filter]
    rw [Finset.sum_comm]
    have hEachF : ∀ f ∈ F_V, (∑ v : Fin V.n, if v ∈ f then (1 : ℕ) else 0) = 3 := by
      intro f hf
      rw [← Finset.card_filter]
      have hEqF : (Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ f) = f := by
        ext v; simp
      rw [hEqF, (Finset.mem_filter.mp hf).2.1]
    rw [Finset.sum_congr rfl hEachF, Finset.sum_const, smul_eq_mul, mul_comm]

  have hSumLkVerts : (∑ v : Fin V.n,
      (Finset.univ.filter (fun u : Fin V.n => ∃ f ∈ lkTrisOf v, u ∈ f)).card) = 2 * E_V.card := by
    have hEach : ∀ v : Fin V.n,
        (Finset.univ.filter (fun u : Fin V.n => ∃ f ∈ lkTrisOf v, u ∈ f)).card =
        (E_V.filter (fun e => v ∈ e)).card := by
      intro v
      refine Finset.card_bij (fun u _ => ({v, u} : Finset (Fin V.n))) ?_ ?_ ?_
      · intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨τ, hτ, huτ⟩
        rcases (hLkTrisMem v τ).mp hτ with ⟨hv_not_τ, hIns_τ⟩
        have huv : v ≠ u := fun h => hv_not_τ (h ▸ huτ)
        obtain ⟨t, ht, hTt⟩ := (hTV_mem _).mp hIns_τ
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pair huv, t, ht, ?_⟩, Finset.mem_insert_self v {u}⟩
        rw [hTt]
        intro z hz
        rcases Finset.mem_insert.mp hz with hzv | hzu
        · rw [hzv]; exact Finset.mem_insert_self v τ
        · rw [Finset.mem_singleton.mp hzu]
          exact Finset.mem_insert_of_mem huτ
      · intro u₁ hu₁ u₂ _ hEq
        rcases (Finset.mem_filter.mp hu₁).2 with ⟨τ₁, hτ₁, hu₁τ⟩
        have huv₁ : u₁ ≠ v := fun h => ((hLkTrisMem v τ₁).mp hτ₁).1 (h ▸ hu₁τ)
        have hMem : u₁ ∈ ({v, u₂} : Finset (Fin V.n)) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
        rcases Finset.mem_insert.mp hMem with rfl | hu₁₂
        · exact False.elim (huv₁ rfl)
        · exact Finset.mem_singleton.mp hu₁₂
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heV, hve⟩
        rcases (Finset.mem_filter.mp heV).2 with ⟨he2, t, ht, het⟩
        have hDiff1 : (e \ {v}).card = 1 := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hve)
          rw [Finset.card_singleton] at h1
          omega
        obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hDiff1
        have huMem : u ∈ e \ {v} := huEq ▸ Finset.mem_singleton_self u
        rcases Finset.mem_sdiff.mp huMem with ⟨hue, huv_s⟩
        have hvt : v ∈ tetFinset t := het hve
        have hu_lk : u ∈ Finset.univ.filter (fun w : Fin V.n => ∃ f ∈ lkTrisOf v, w ∈ f) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t \ {v}, ?_,
            Finset.mem_sdiff.mpr ⟨het hue, huv_s⟩⟩
          exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hvt⟩, rfl⟩
        refine ⟨u, hu_lk, ?_⟩
        rw [← hInsertSdiff hve, huEq]
    simp_rw [hEach, Finset.card_filter]
    rw [Finset.sum_comm]
    have hEachE : ∀ e ∈ E_V, (∑ v : Fin V.n, if v ∈ e then (1 : ℕ) else 0) = 2 := by
      intro e he
      rw [← Finset.card_filter]
      have hEqE : (Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ e) = e := by
        ext v; simp
      rw [hEqE, (Finset.mem_filter.mp he).2.1]
    rw [Finset.sum_congr rfl hEachE, Finset.sum_const, smul_eq_mul, mul_comm]

  have hEulerTwice :
      V_B.card + F_bdry.card + 2 * E_V.card + 2 * T_V.card =
      E_B.card + 2 * V.n + 2 * F_V.card := by
    have hChiPointwise : ∀ v : Fin V.n,
        ((Finset.univ.filter (fun u : Fin V.n => ∃ f ∈ lkTrisOf v, u ∈ f)).card : ℤ) -
        (((Finset.univ : Finset (Finset (Fin V.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTrisOf v, s ⊆ f)).card : ℤ) +
        ((lkTrisOf v).length : ℤ) =
        (2 : ℤ) - (if v ∈ V_B then 1 else 0) := by
      intro v
      have hVL := hVertLk v
      by_cases hvB : v ∈ V_B
      · rcases (Finset.mem_filter.mp hvB).2 with ⟨f, hf_mem, hvf⟩
        have h1 := hVL.2.1 ⟨f, (hMem_bdry f).mp hf_mem, hvf⟩
        simp [hvB]; exact h1
      · have hNot : ¬ ∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v ∈ f := by
          rintro ⟨f, hf_b, hvf⟩
          exact hvB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, (hMem_bdry f).mpr hf_b, hvf⟩)
        have h2 := hVL.2.2 hNot
        simp [hvB]; exact h2
    have hSumChi :
        (∑ v : Fin V.n,
          (((Finset.univ.filter (fun u : Fin V.n => ∃ f ∈ lkTrisOf v, u ∈ f)).card : ℤ) -
          (((Finset.univ : Finset (Finset (Fin V.n))).filter
            (fun s => s.card = 2 ∧ ∃ f ∈ lkTrisOf v, s ⊆ f)).card : ℤ) +
          ((lkTrisOf v).length : ℤ))) =
        ∑ v : Fin V.n, ((2 : ℤ) - (if v ∈ V_B then 1 else 0)) :=
      Finset.sum_congr rfl (fun v _ => hChiPointwise v)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum,
      hSumLkVerts, hSumLkEdges, hSumLkTris,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hSumChi
    have hVB_sum : (∑ v : Fin V.n, if v ∈ V_B then (1 : ℤ) else 0) = (V_B.card : ℤ) := by
      have hNat : (∑ v : Fin V.n, if v ∈ V_B then (1 : ℕ) else 0) = V_B.card := by
        rw [← Finset.card_filter]
        congr 1; ext v; simp
      exact_mod_cast hNat
    rw [hVB_sum] at hSumChi
    push_cast at hSumChi
    omega

  
  
  
  let d0_B := incLin (fun (v : ↥V_B) (e : ↥E_B) => v.1 ∈ e.1)
  let d1_B := incLin (fun (e : ↥E_B) (f : ↥F_bdry) => e.1 ⊆ f.1)
  let p2_B := incLin (fun (f : ↥F_bdry) (e : ↥E_B) => e.1 ⊆ f.1)

  have hRange_le_Ker_B : LinearMap.range d0_B ≤ LinearMap.ker d1_B := by
    rintro _ ⟨ψ, rfl⟩
    rw [LinearMap.mem_ker]
    funext f
    change (∑ e : ↥E_B, if e.1 ⊆ f.1 then (∑ v : ↥V_B, if v.1 ∈ e.1 then ψ v else 0) else 0) = 0
    have hSwap : (∑ e : ↥E_B, if e.1 ⊆ f.1 then (∑ v : ↥V_B, if v.1 ∈ e.1 then ψ v else 0) else 0) =
        ∑ v : ↥V_B, ∑ e : ↥E_B, if (v.1 ∈ e.1 ∧ e.1 ⊆ f.1) then ψ v else 0 := by
      have h1 : ∀ e : ↥E_B,
          (if e.1 ⊆ f.1 then (∑ v : ↥V_B, if v.1 ∈ e.1 then ψ v else 0) else 0) =
          ∑ v : ↥V_B, if (v.1 ∈ e.1 ∧ e.1 ⊆ f.1) then ψ v else 0 := by
        intro e; by_cases hef : e.1 ⊆ f.1 <;> simp [hef]
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hSwap]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hvf : v.1 ∈ f.1
    · have hf_mem : f.1 ∈ tris_bdry := Finset.mem_toList.mpr f.2
      have h2 : (E_B.filter (fun e => ({v.1} : Finset (Fin V.n)) ⊆ e ∧ e ⊆ f.1)).card = 2 := by
        refine hIntervalCardTwo E_B {v.1} f.1 (Finset.singleton_subset_iff.mpr hvf) ?_ ?_ ?_
        · rw [hCard3_bdry f.1 hf_mem, Finset.card_singleton]
        · intro e he _ _; exact (Finset.mem_filter.mp he).2.1
        · intro e heCard _ hef
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using heCard, f.1, hf_mem, hef⟩
      have hEqQ : (fun e : ↥E_B => if (v.1 ∈ e.1 ∧ e.1 ⊆ f.1) then ψ v else 0) =
          (fun e : ↥E_B => if (({v.1} : Finset (Fin V.n)) ⊆ e.1 ∧ e.1 ⊆ f.1) then ψ v else 0) := by
        funext e; simp only [Finset.singleton_subset_iff]
      rw [hEqQ]
      exact hSumConstSubtypeCardTwoZero E_B _ h2 (ψ v)
    · refine Finset.sum_eq_zero fun e _ => ?_
      have hFalse : ¬ (v.1 ∈ e.1 ∧ e.1 ⊆ f.1) := fun h => hvf (h.2 h.1)
      simp [hFalse]

  have hThetaB_finrank :
      Module.finrank (ZMod 2) (LinearMap.ker d0_B) =
      Module.finrank (ZMod 2) (LinearMap.ker p2_B) := by
    have hf_ne : ∀ f : ↥F_bdry, f.1.Nonempty := by
      intro f
      have hf_pos : 0 < f.1.card := by have h := ((hMem_Fbdry f.1).mp f.2).1; omega
      exact Finset.card_pos.mp hf_pos
    let v_minB : ↥F_bdry → ↥V_B := fun f =>
      ⟨f.1.min' (hf_ne f), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        f.1, Finset.mem_toList.mpr f.2, Finset.min'_mem f.1 (hf_ne f)⟩⟩
    have hKerD0B_eq : ∀ (ψ : LinearMap.ker d0_B) (f : ↥F_bdry) (u : ↥V_B),
        u.1 ∈ f.1 → ψ.1 u = ψ.1 (v_minB f) := by
      intro ψ f u huf
      by_cases huv : u.1 = (v_minB f).1
      · exact congrArg ψ.1 (Subtype.ext huv)
      · have he : ({u.1, (v_minB f).1} : Finset (Fin V.n)) ∈ E_B := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv,
            f.1, Finset.mem_toList.mpr f.2, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with hzu | hzm
          · rw [hzu]; exact huf
          · rw [Finset.mem_singleton.mp hzm]
            exact Finset.min'_mem f.1 (hf_ne f)
        have h0 : (d0_B ψ.1) ⟨{u.1, (v_minB f).1}, he⟩ = 0 :=
          congrFun (LinearMap.mem_ker.mp ψ.2) ⟨{u.1, (v_minB f).1}, he⟩
        change (∑ w : ↥V_B, if w.1 ∈ ({u.1, (v_minB f).1} : Finset (Fin V.n)) then ψ.1 w else 0) = 0 at h0
        rw [← Finset.sum_filter] at h0
        have hCard2 : ((Finset.univ : Finset ↥V_B).filter
            (fun w => w.1 ∈ ({u.1, (v_minB f).1} : Finset (Fin V.n)))).card = 2 := by
          rw [hSubtypeFilterCard V_B (fun w => w ∈ ({u.1, (v_minB f).1} : Finset (Fin V.n)))]
          have hSubEq : V_B.filter (fun w => w ∈ ({u.1, (v_minB f).1} : Finset (Fin V.n))) =
              {u.1, (v_minB f).1} := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h =>
              ⟨h.elim (fun hzu => hzu ▸ u.2) (fun hzm => hzm ▸ (v_minB f).2), h⟩⟩
          rw [hSubEq, Finset.card_pair huv]
        exact (hSumCardTwoEqZero _ hCard2 ψ.1).mp h0
          u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
          (v_minB f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
    let thetaB : LinearMap.ker d0_B →ₗ[ZMod 2] LinearMap.ker p2_B := {
      toFun := fun ψ => ⟨fun f => ψ.1 (v_minB f), LinearMap.mem_ker.mpr (by
        funext e
        change (∑ f : ↥F_bdry, if e.1 ⊆ f.1 then ψ.1 (v_minB f) else 0) = 0
        rcases (Finset.mem_filter.mp e.2).2 with ⟨he2, f₀, hf₀_mem, hef₀⟩
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < e.1.card)
        have hu₀_VB : u₀ ∈ V_B :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀_mem, hef₀ hu₀⟩
        have hCongr : (∑ f : ↥F_bdry, if e.1 ⊆ f.1 then ψ.1 (v_minB f) else 0) =
            ∑ f : ↥F_bdry, if e.1 ⊆ f.1 then ψ.1 ⟨u₀, hu₀_VB⟩ else 0 := by
          refine Finset.sum_congr rfl fun f _ => ?_
          by_cases hef : e.1 ⊆ f.1
          · simp only [hef, ↓reduceIte]
            exact (hKerD0B_eq ψ f ⟨u₀, hu₀_VB⟩ (hef hu₀)).symm
          · simp [hef]
        rw [hCongr]
        have hCard2 : (F_bdry.filter (fun f => e.1 ⊆ f)).card = 2 := by
          rw [← hToFin_bdry, hFilterCard tris_bdry hNodup_bdry (fun f => e.1 ⊆ f)]
          exact hBdryEdgeDeg2 e.1 e.2
        exact hSumConstSubtypeCardTwoZero F_bdry _ hCard2 (ψ.1 ⟨u₀, hu₀_VB⟩))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    have hBijThetaB : Function.Bijective thetaB := by
      refine ⟨?_, ?_⟩
      · intro ψ₁ ψ₂ hEq
        apply Subtype.ext; funext v
        rcases (Finset.mem_filter.mp v.2).2 with ⟨f, hf_mem, hvf⟩
        have hfB : f ∈ F_bdry := Finset.mem_toList.mp hf_mem
        rw [hKerD0B_eq ψ₁ ⟨f, hfB⟩ v hvf, hKerD0B_eq ψ₂ ⟨f, hfB⟩ v hvf]
        exact congrFun (congrArg Subtype.val hEq) ⟨f, hfB⟩
      · intro z
        have hConstStarB : ∀ (v : ↥V_B) (f₁ f₂ : ↥F_bdry),
            v.1 ∈ f₁.1 → v.1 ∈ f₂.1 → z.1 f₁ = z.1 f₂ := by
          intro v f₁ f₂ hvf₁ hvf₂
          let bdryLkEdges := (tris_bdry.filter (fun f => decide (v.1 ∈ f))).map (fun f => f \ {v.1})
          let bdryLkVerts := Finset.univ.filter (fun u : Fin V.n => ∃ s ∈ bdryLkEdges, u ∈ s)
          have hConnB : IsSimpleGraphConn bdryLkVerts bdryLkEdges :=
            (hClosed.2.2.2.2 v.1 v.2).1
          have hEdgeProps : ∀ s ∈ bdryLkEdges,
              v.1 ∉ s ∧ s.card = 2 ∧ insert v.1 s ∈ F_bdry := by
            intro s hs
            rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
            rcases List.mem_filter.mp hf_filt with ⟨hf_mem, hvf_dec⟩
            have hvf : v.1 ∈ f := of_decide_eq_true hvf_dec
            have hs2 : (f \ {v.1}).card = 2 := by
              have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hvf)
              rw [Finset.card_singleton] at h1
              have hf3 := hCard3_bdry f hf_mem
              omega
            refine ⟨fun hc => (Finset.mem_sdiff.mp hc).2 (Finset.mem_singleton_self v.1), hs2, ?_⟩
            rw [hInsertSdiff hvf]
            exact Finset.mem_toList.mp hf_mem
          let s₁ := f₁.1 \ {v.1}
          let s₂ := f₂.1 \ {v.1}
          have hs₁ : s₁ ∈ bdryLkEdges := List.mem_map.mpr
            ⟨f₁.1, List.mem_filter.mpr ⟨Finset.mem_toList.mpr f₁.2, decide_eq_true hvf₁⟩, rfl⟩
          have hs₂ : s₂ ∈ bdryLkEdges := List.mem_map.mpr
            ⟨f₂.1, List.mem_filter.mpr ⟨Finset.mem_toList.mpr f₂.2, decide_eq_true hvf₂⟩, rfl⟩
          have hs₁_pos : 0 < s₁.card := by have h := (hEdgeProps s₁ hs₁).2.1; omega
          have hs₂_pos : 0 < s₂.card := by have h := (hEdgeProps s₂ hs₂).2.1; omega
          obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hs₁_pos
          obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp hs₂_pos
          have hw₁_lk : w₁ ∈ bdryLkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₁, hs₁, hw₁⟩
          have hw₂_lk : w₂ ∈ bdryLkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₂, hs₂, hw₂⟩
          have hIns₁ : (⟨insert v.1 s₁, (hEdgeProps s₁ hs₁).2.2⟩ : ↥F_bdry) = f₁ :=
            Subtype.ext (hInsertSdiff hvf₁)
          have hIns₂ : (⟨insert v.1 s₂, (hEdgeProps s₂ hs₂).2.2⟩ : ↥F_bdry) = f₂ :=
            Subtype.ext (hInsertSdiff hvf₂)
          rw [← hIns₁, ← hIns₂]
          have hShareBdry : ∀ sa ∈ bdryLkEdges, ∀ sb ∈ bdryLkEdges, ∀ w,
              w ∈ sa → w ∈ sb →
              (sa ∈ bdryLkEdges ∧ sb ∈ bdryLkEdges ∧
                ∀ (ha : insert v.1 sa ∈ F_bdry) (hb : insert v.1 sb ∈ F_bdry),
                  z.1 ⟨insert v.1 sa, ha⟩ = z.1 ⟨insert v.1 sb, hb⟩) := by
            intro sa hsa sb hsb w hwa hwb
            refine ⟨hsa, hsb, fun ha hb => ?_⟩
            by_cases hEq_s : sa = sb
            · subst hEq_s; rfl
            · obtain ⟨hv_sa, _, _⟩ := hEdgeProps sa hsa
              have hvw : v.1 ≠ w := fun h => hv_sa (h ▸ hwa)
              have he_vw : ({v.1, w} : Finset (Fin V.n)) ∈ E_B := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hvw,
                  insert v.1 sa, Finset.mem_toList.mpr ha, ?_⟩
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxw
                · exact Finset.mem_insert_self v.1 sa
                · rw [Finset.mem_singleton.mp hxw]
                  exact Finset.mem_insert_of_mem hwa
              have h0 : (p2_B z.1) ⟨{v.1, w}, he_vw⟩ = 0 :=
                congrFun (LinearMap.mem_ker.mp z.2) ⟨{v.1, w}, he_vw⟩
              change (∑ f : ↥F_bdry, if ({v.1, w} : Finset (Fin V.n)) ⊆ f.1 then z.1 f else 0) = 0 at h0
              rw [← Finset.sum_filter] at h0
              have hCard2 : ((Finset.univ : Finset ↥F_bdry).filter
                  (fun f => ({v.1, w} : Finset (Fin V.n)) ⊆ f.1)).card = 2 := by
                rw [hSubtypeFilterCard, ← hToFin_bdry,
                  hFilterCard tris_bdry hNodup_bdry (fun f => ({v.1, w} : Finset (Fin V.n)) ⊆ f)]
                exact hBdryEdgeDeg2 _ he_vw
              exact (hSumCardTwoEqZero _ hCard2 z.1).mp h0
                ⟨insert v.1 sa, ha⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by
                  rcases Finset.mem_insert.mp hx with rfl | hxw
                  · exact Finset.mem_insert_self v.1 sa
                  · rw [Finset.mem_singleton.mp hxw]; exact Finset.mem_insert_of_mem hwa⟩)
                ⟨insert v.1 sb, hb⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by
                  rcases Finset.mem_insert.mp hx with rfl | hxw
                  · exact Finset.mem_insert_self v.1 sb
                  · rw [Finset.mem_singleton.mp hxw]; exact Finset.mem_insert_of_mem hwb⟩)
          have hRelRes := hCellWalkRel bdryLkEdges
            (fun sa sb => sa ∈ bdryLkEdges ∧ sb ∈ bdryLkEdges ∧
              ∀ (ha : insert v.1 sa ∈ F_bdry) (hb : insert v.1 sb ∈ F_bdry),
                z.1 ⟨insert v.1 sa, ha⟩ = z.1 ⟨insert v.1 sb, hb⟩)
            (fun a b c hab hbc => ⟨hab.1, hbc.2.1, fun ha hc =>
              (hab.2.2 ha (hEdgeProps b hab.2.1).2.2).trans
                (hbc.2.2 (hEdgeProps b hab.2.1).2.2 hc)⟩)
            hShareBdry (hConnB.2 w₁ hw₁_lk w₂ hw₂_lk) s₁ hs₁ hw₁ s₂ hs₂ hw₂
          exact hRelRes.2.2 (hEdgeProps s₁ hs₁).2.2 (hEdgeProps s₂ hs₂).2.2
        have hv_ex : ∀ v : ↥V_B, ∃ f : ↥F_bdry, v.1 ∈ f.1 := by
          intro v
          rcases (Finset.mem_filter.mp v.2).2 with ⟨f, hf_mem, hvf⟩
          exact ⟨⟨f, Finset.mem_toList.mp hf_mem⟩, hvf⟩
        let ψ₀ : ↥V_B → ZMod 2 := fun v => z.1 (Classical.choose (hv_ex v))
        have hψ₀_eq : ∀ (f : ↥F_bdry) (v : ↥V_B), v.1 ∈ f.1 → ψ₀ v = z.1 f :=
          fun f v hvf => hConstStarB v (Classical.choose (hv_ex v)) f
            (Classical.choose_spec (hv_ex v)) hvf
        have hψ₀_ker : ψ₀ ∈ LinearMap.ker d0_B := by
          rw [LinearMap.mem_ker]
          funext e
          change (∑ v : ↥V_B, if v.1 ∈ e.1 then ψ₀ v else 0) = 0
          rcases (Finset.mem_filter.mp e.2).2 with ⟨he2, f₀, hf₀_mem, hef₀⟩
          let f₀B : ↥F_bdry := ⟨f₀, Finset.mem_toList.mp hf₀_mem⟩
          have hCongr : (∑ v : ↥V_B, if v.1 ∈ e.1 then ψ₀ v else 0) =
              ∑ v : ↥V_B, if v.1 ∈ e.1 then z.1 f₀B else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hve : v.1 ∈ e.1
            · simp only [hve, ↓reduceIte]
              exact hψ₀_eq f₀B v (hef₀ hve)
            · simp [hve]
          rw [hCongr]
          have hCard2 : (V_B.filter (fun v => v ∈ e.1)).card = 2 := by
            have hEqE : V_B.filter (fun v => v ∈ e.1) = e.1 := by
              ext w
              simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun hwe =>
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀_mem, hef₀ hwe⟩, hwe⟩⟩
            rw [hEqE, he2]
          exact hSumConstSubtypeCardTwoZero V_B _ hCard2 (z.1 f₀B)
        refine ⟨⟨ψ₀, hψ₀_ker⟩, Subtype.ext (funext fun f => ?_)⟩
        exact hψ₀_eq f (v_minB f) (Finset.min'_mem f.1 (hf_ne f))
    exact (LinearEquiv.ofBijective thetaB hBijThetaB).finrank_eq

  
  let d0_V := incLin (fun (v : Fin V.n) (e : ↥E_V) => v ∈ e.1)
  let d1_V := incLin (fun (e : ↥E_V) (f : ↥F_V) => e.1 ⊆ f.1)
  let d2_rel := incLin (fun (f : ↥F_int) (T : ↥T_V) => f.1 ⊆ T.1)
  let p3_int := incLin (fun (T : ↥T_V) (f : ↥F_int) => f.1 ⊆ T.1)

  have hKerD1V_eq_RangeD0V : LinearMap.ker d1_V = LinearMap.range d0_V := by
    apply le_antisymm
    · intro α hα
      have hα0 := LinearMap.mem_ker.mp hα
      let ε : Fin V.n → Fin V.n → ZMod 2 :=
        fun u v => ∑ e : ↥E_V, if e.1 = ({u, v} : Finset (Fin V.n)) then α e else 0
      have hε_diag : ∀ u : Fin V.n, ε u u = 0 := by
        intro u
        refine Finset.sum_eq_zero fun e _ => ?_
        have hNe : e.1 ≠ ({u, u} : Finset (Fin V.n)) := by
          intro hEq
          have h2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
          rw [hEq, Finset.pair_eq_singleton, Finset.card_singleton] at h2
          omega
        exact if_neg hNe
      have hε_symm : ∀ u v : Fin V.n, ε u v = ε v u := by
        intro u v
        dsimp only [ε]
        simp_rw [Finset.pair_comm u v]
      have hε_edge : ∀ (u v : Fin V.n) (he : ({u, v} : Finset (Fin V.n)) ∈ E_V),
          ε u v = α ⟨{u, v}, he⟩ := by
        intro u v he
        dsimp only [ε]
        have hEq : (fun e : ↥E_V => if e.1 = ({u, v} : Finset (Fin V.n)) then α e else 0) =
            (fun e : ↥E_V => if e = ⟨{u, v}, he⟩ then α e else 0) := by
          funext e
          by_cases h : e = ⟨{u, v}, he⟩
          · subst h; simp
          · have hv : e.1 ≠ ({u, v} : Finset (Fin V.n)) := fun hc => h (Subtype.ext hc)
            simp [h, hv]
        rw [hEq, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      have hCocycle : IsZHZMod2Cocycle1 V ε := by
        refine ⟨hε_diag, hε_symm, fun t ht u hu v hv w hw => ?_⟩
        by_cases huv : u = v
        · subst huv
          rw [hε_diag, zero_add, CharTwo.add_self_eq_zero]
        · by_cases hvw : v = w
          · subst hvw
            rw [hε_diag, add_zero, CharTwo.add_self_eq_zero]
          · by_cases huw : u = w
            · subst huw
              rw [hε_diag, add_zero, hε_symm u v, CharTwo.add_self_eq_zero]
            · have hf_mem : ({u, v, w} : Finset (Fin V.n)) ∈ F_V := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, t, ht, ?_⟩
                · rw [Finset.card_insert_of_notMem, Finset.card_pair hvw]
                  simp [huv, huw]
                · intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact hu
                  · rcases Finset.mem_insert.mp hz' with rfl | hz''
                    · exact hv
                    · rw [Finset.mem_singleton.mp hz'']; exact hw
              have he_uv : ({u, v} : Finset (Fin V.n)) ∈ E_V :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv, t, ht,
                  fun z hz => by
                    rcases Finset.mem_insert.mp hz with rfl | hzv
                    · exact hu
                    · rw [Finset.mem_singleton.mp hzv]; exact hv⟩
              have he_vw : ({v, w} : Finset (Fin V.n)) ∈ E_V :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hvw, t, ht,
                  fun z hz => by
                    rcases Finset.mem_insert.mp hz with rfl | hzw
                    · exact hv
                    · rw [Finset.mem_singleton.mp hzw]; exact hw⟩
              have he_uw : ({u, w} : Finset (Fin V.n)) ∈ E_V :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huw, t, ht,
                  fun z hz => by
                    rcases Finset.mem_insert.mp hz with rfl | hzw
                    · exact hu
                    · rw [Finset.mem_singleton.mp hzw]; exact hw⟩
              rw [hε_edge u v he_uv, hε_edge v w he_vw, hε_edge u w he_uw]
              have h0 : (d1_V α) ⟨{u, v, w}, hf_mem⟩ = 0 :=
                congrFun hα0 ⟨{u, v, w}, hf_mem⟩
              change (∑ e : ↥E_V, if e.1 ⊆ ({u, v, w} : Finset (Fin V.n)) then α e else 0) = 0 at h0
              rwa [hTriEdgesSum E_V (fun e he => (Finset.mem_filter.mp he).2.1)
                huv huw hvw he_uv he_vw he_uw α] at h0
      obtain ⟨φ, hφ⟩ := hTrivH1 ε hCocycle
      refine ⟨φ, ?_⟩
      funext e
      rcases (Finset.mem_filter.mp e.2).2 with ⟨he2, t, ht, het⟩
      obtain ⟨u, v, huv, he_eq⟩ := Finset.card_eq_two.mp he2
      have hu_t : u ∈ tetFinset t := het (he_eq ▸ Finset.mem_insert_self u {v})
      have hv_t : v ∈ tetFinset t :=
        het (he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      have he_uv : ({u, v} : Finset (Fin V.n)) ∈ E_V := he_eq ▸ e.2
      have hSub_e : e = ⟨{u, v}, he_uv⟩ := Subtype.ext he_eq
      rw [hSub_e, ← hε_edge u v he_uv, hφ t ht u hu_t v hv_t, hZMod2SubEqAdd]
      change (∑ w : Fin V.n, if w ∈ ({u, v} : Finset (Fin V.n)) then φ w else 0) = φ u + φ v
      rw [← Finset.sum_filter]
      have hFiltEq : (Finset.univ : Finset (Fin V.n)).filter
          (fun w => w ∈ ({u, v} : Finset (Fin V.n))) = {u, v} := by
        ext w; simp
      rw [hFiltEq, Finset.sum_pair huv]
    · rintro _ ⟨φ, rfl⟩
      rw [LinearMap.mem_ker]
      funext f
      change (∑ e : ↥E_V, if e.1 ⊆ f.1 then (∑ v : Fin V.n, if v ∈ e.1 then φ v else 0) else 0) = 0
      have hSwap : (∑ e : ↥E_V, if e.1 ⊆ f.1 then (∑ v : Fin V.n, if v ∈ e.1 then φ v else 0) else 0) =
          ∑ v : Fin V.n, ∑ e : ↥E_V, if (v ∈ e.1 ∧ e.1 ⊆ f.1) then φ v else 0 := by
        have h1 : ∀ e : ↥E_V,
            (if e.1 ⊆ f.1 then (∑ v : Fin V.n, if v ∈ e.1 then φ v else 0) else 0) =
            ∑ v : Fin V.n, if (v ∈ e.1 ∧ e.1 ⊆ f.1) then φ v else 0 := by
          intro e; by_cases hef : e.1 ⊆ f.1 <;> simp [hef]
        simp_rw [h1]
        exact Finset.sum_comm
      rw [hSwap]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hvf : v ∈ f.1
      · rcases (Finset.mem_filter.mp f.2).2 with ⟨hf3, t, ht, hft⟩
        have h2 : (E_V.filter (fun e => ({v} : Finset (Fin V.n)) ⊆ e ∧ e ⊆ f.1)).card = 2 := by
          refine hIntervalCardTwo E_V {v} f.1 (Finset.singleton_subset_iff.mpr hvf) ?_ ?_ ?_
          · rw [hf3, Finset.card_singleton]
          · intro e he _ _; exact (Finset.mem_filter.mp he).2.1
          · intro e heCard _ hef
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa using heCard, t, ht, Finset.Subset.trans hef hft⟩
        have hEqQ : (fun e : ↥E_V => if (v ∈ e.1 ∧ e.1 ⊆ f.1) then φ v else 0) =
            (fun e : ↥E_V => if (({v} : Finset (Fin V.n)) ⊆ e.1 ∧ e.1 ⊆ f.1) then φ v else 0) := by
          funext e; simp only [Finset.singleton_subset_iff]
        rw [hEqQ]
        exact hSumConstSubtypeCardTwoZero E_V _ h2 (φ v)
      · refine Finset.sum_eq_zero fun e _ => ?_
        have hFalse : ¬ (v ∈ e.1 ∧ e.1 ⊆ f.1) := fun h => hvf (h.2 h.1)
        simp [hFalse]

  have hThetaV_finrank :
      Module.finrank (ZMod 2) (LinearMap.ker d0_V) =
      Module.finrank (ZMod 2) (LinearMap.ker p3_int) := by
    have hT_ne : ∀ T : ↥T_V, T.1.Nonempty := by
      intro T
      have hT_pos : 0 < T.1.card := by have h := hTV_card4 T.1 T.2; omega
      exact Finset.card_pos.mp hT_pos
    let v_minT : ↥T_V → Fin V.n := fun T => T.1.min' (hT_ne T)
    have hKerD0V_eq : ∀ (φ : LinearMap.ker d0_V) (T : ↥T_V) (u : Fin V.n),
        u ∈ T.1 → φ.1 u = φ.1 (v_minT T) := by
      intro φ T u huT
      by_cases huv : u = v_minT T
      · rw [huv]
      · obtain ⟨t, ht, hTt⟩ := (hTV_mem T.1).mp T.2
        have he : ({u, v_minT T} : Finset (Fin V.n)) ∈ E_V := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv, t, ht, ?_⟩
          rw [hTt]
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzm
          · exact huT
          · rw [Finset.mem_singleton.mp hzm]
            exact Finset.min'_mem T.1 (hT_ne T)
        have h0 : (d0_V φ.1) ⟨{u, v_minT T}, he⟩ = 0 :=
          congrFun (LinearMap.mem_ker.mp φ.2) ⟨{u, v_minT T}, he⟩
        change (∑ w : Fin V.n, if w ∈ ({u, v_minT T} : Finset (Fin V.n)) then φ.1 w else 0) = 0 at h0
        rw [← Finset.sum_filter] at h0
        have hFiltEq : (Finset.univ : Finset (Fin V.n)).filter
            (fun w => w ∈ ({u, v_minT T} : Finset (Fin V.n))) = {u, v_minT T} := by
          ext w; simp
        rw [hFiltEq] at h0
        exact (hSumCardTwoEqZero _ (Finset.card_pair huv) φ.1).mp h0
          u (Finset.mem_insert_self _ _)
          (v_minT T) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    let thetaV : LinearMap.ker d0_V →ₗ[ZMod 2] LinearMap.ker p3_int := {
      toFun := fun φ => ⟨fun T => φ.1 (v_minT T), LinearMap.mem_ker.mpr (by
        funext f
        change (∑ T : ↥T_V, if f.1 ⊆ T.1 then φ.1 (v_minT T) else 0) = 0
        have hf3 : f.1.card = 3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp f.2).1).2.1
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < f.1.card)
        have hCongr : (∑ T : ↥T_V, if f.1 ⊆ T.1 then φ.1 (v_minT T) else 0) =
            ∑ T : ↥T_V, if f.1 ⊆ T.1 then φ.1 u₀ else 0 := by
          refine Finset.sum_congr rfl fun T _ => ?_
          by_cases hfT : f.1 ⊆ T.1
          · simp only [hfT, ↓reduceIte]
            exact (hKerD0V_eq φ T u₀ (hfT hu₀)).symm
          · simp [hfT]
        rw [hCongr]
        exact hSumConstSubtypeCardTwoZero T_V _ (hFint_deg2 f.1 f.2) (φ.1 u₀))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    have hBijThetaV : Function.Bijective thetaV := by
      refine ⟨?_, ?_⟩
      · intro φ₁ φ₂ hEq
        apply Subtype.ext; funext v
        obtain ⟨t, ht, hvt⟩ := hAllVerts v
        let T : ↥T_V := ⟨tetFinset t, (hTV_mem _).mpr ⟨t, ht, rfl⟩⟩
        rw [hKerD0V_eq φ₁ T v hvt, hKerD0V_eq φ₂ T v hvt]
        exact congrFun (congrArg Subtype.val hEq) T
      · intro x
        have hConstStarV : ∀ (v : Fin V.n) (T₁ T₂ : ↥T_V),
            v ∈ T₁.1 → v ∈ T₂.1 → x.1 T₁ = x.1 T₂ := by
          intro v T₁ T₂ hvT₁ hvT₂
          have hτ₁ : T₁.1 \ {v} ∈ lkTrisOf v :=
            (hLkTrisMem v _).mpr ⟨fun hc => (Finset.mem_sdiff.mp hc).2 (Finset.mem_singleton_self v),
              by rw [hInsertSdiff hvT₁]; exact T₁.2⟩
          have hτ₂ : T₂.1 \ {v} ∈ lkTrisOf v :=
            (hLkTrisMem v _).mpr ⟨fun hc => (Finset.mem_sdiff.mp hc).2 (Finset.mem_singleton_self v),
              by rw [hInsertSdiff hvT₂]; exact T₂.2⟩
          have hAdjStep : ∀ a b : Finset (Fin V.n), AdjLk v a b →
              ∀ (ha : insert v a ∈ T_V) (hb : insert v b ∈ T_V),
              x.1 ⟨insert v a, ha⟩ = x.1 ⟨insert v b, hb⟩ := by
            rintro a b ⟨ha_lk, hb_lk, hInter2⟩ ha hb
            have hab_ne : a ≠ b := by
              intro hEq
              have h3 := hLkTrisCard3 v a ha_lk
              rw [← hEq, Finset.inter_self] at hInter2
              omega
            have hv_not_a : v ∉ a := ((hLkTrisMem v a).mp ha_lk).1
            have hv_not_b : v ∉ b := ((hLkTrisMem v b).mp hb_lk).1
            have hInsNe : insert v a ≠ insert v b := by
              intro hEq
              apply hab_ne
              ext z
              constructor
              · intro hz
                have hzIns : z ∈ insert v b := hEq ▸ Finset.mem_insert_of_mem hz
                rcases Finset.mem_insert.mp hzIns with rfl | hzb
                · exact False.elim (hv_not_a hz)
                · exact hzb
              · intro hz
                have hzIns : z ∈ insert v a := hEq.symm ▸ Finset.mem_insert_of_mem hz
                rcases Finset.mem_insert.mp hzIns with rfl | hza
                · exact False.elim (hv_not_b hz)
                · exact hza
            let f_ab := insert v (a ∩ b)
            have hv_not_inter : v ∉ a ∩ b := fun hc => hv_not_a (Finset.mem_inter.mp hc).1
            have hf3 : f_ab.card = 3 := by
              dsimp only [f_ab]
              rw [Finset.card_insert_of_notMem hv_not_inter, hInter2]
            obtain ⟨t_a, ht_a, hTa⟩ := (hTV_mem _).mp ha
            have hf_FV : f_ab ∈ F_V := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf3, t_a, ht_a, ?_⟩
              rw [hTa]
              exact Finset.insert_subset_insert v Finset.inter_subset_left
            have hGe2 : 2 ≤ (T_V.filter (fun T => f_ab ⊆ T)).card := by
              have hPairSub : ({insert v a, insert v b} : Finset (Finset (Fin V.n))) ⊆
                  T_V.filter (fun T => f_ab ⊆ T) := by
                intro T hT
                rcases Finset.mem_insert.mp hT with rfl | hTb
                · exact Finset.mem_filter.mpr ⟨ha, Finset.insert_subset_insert v Finset.inter_subset_left⟩
                · rw [Finset.mem_singleton.mp hTb]
                  exact Finset.mem_filter.mpr ⟨hb, Finset.insert_subset_insert v Finset.inter_subset_right⟩
              simpa [Finset.card_pair hInsNe] using Finset.card_le_card hPairSub
            have hf_not_bdry : f_ab ∉ F_bdry := by
              intro hfB
              have h1 : (T_V.filter (fun T => f_ab ⊆ T)).card = 1 := by
                rw [← hTetMultEq f_ab]
                exact ((hMem_Fbdry f_ab).mp hfB).2
              omega
            have hf_int : f_ab ∈ F_int := Finset.mem_sdiff.mpr ⟨hf_FV, hf_not_bdry⟩
            have h0 : (p3_int x.1) ⟨f_ab, hf_int⟩ = 0 :=
              congrFun (LinearMap.mem_ker.mp x.2) ⟨f_ab, hf_int⟩
            change (∑ T : ↥T_V, if f_ab ⊆ T.1 then x.1 T else 0) = 0 at h0
            rw [← Finset.sum_filter] at h0
            have hCard2 : ((Finset.univ : Finset ↥T_V).filter (fun T => f_ab ⊆ T.1)).card = 2 := by
              rw [hSubtypeFilterCard]; exact hFint_deg2 f_ab hf_int
            exact (hSumCardTwoEqZero _ hCard2 x.1).mp h0
              ⟨insert v a, ha⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.insert_subset_insert v Finset.inter_subset_left⟩)
              ⟨insert v b, hb⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.insert_subset_insert v Finset.inter_subset_right⟩)
          have hWalk := hLkDualConn v (T₁.1 \ {v}) hτ₁ (T₂.1 \ {v}) hτ₂
          have hGen : ∀ τ : Finset (Fin V.n), Relation.ReflTransGen (AdjLk v) (T₁.1 \ {v}) τ →
              ∀ hτ : insert v τ ∈ T_V, x.1 T₁ = x.1 ⟨insert v τ, hτ⟩ := by
            intro τ hW
            induction hW with
            | refl =>
                intro hτ
                exact congrArg x.1 (Subtype.ext (hInsertSdiff hvT₁).symm)
            | tail _ hxy ih =>
                intro hτ
                have hy : insert v _ ∈ T_V := ((hLkTrisMem v _).mp hxy.1).2
                exact (ih hy).trans (hAdjStep _ _ hxy hy hτ)
          have hEnd := hGen (T₂.1 \ {v}) hWalk (by rw [hInsertSdiff hvT₂]; exact T₂.2)
          exact hEnd.trans (congrArg x.1 (Subtype.ext (hInsertSdiff hvT₂)))
        have hv_TV : ∀ v : Fin V.n, ∃ T : ↥T_V, v ∈ T.1 := by
          intro v
          obtain ⟨t, ht, hvt⟩ := hAllVerts v
          exact ⟨⟨tetFinset t, (hTV_mem _).mpr ⟨t, ht, rfl⟩⟩, hvt⟩
        let φ₀ : Fin V.n → ZMod 2 := fun v => x.1 (Classical.choose (hv_TV v))
        have hφ₀_eq : ∀ (T : ↥T_V) (v : Fin V.n), v ∈ T.1 → φ₀ v = x.1 T :=
          fun T v hvT => hConstStarV v (Classical.choose (hv_TV v)) T
            (Classical.choose_spec (hv_TV v)) hvT
        have hφ₀_ker : φ₀ ∈ LinearMap.ker d0_V := by
          rw [LinearMap.mem_ker]
          funext e
          change (∑ v : Fin V.n, if v ∈ e.1 then φ₀ v else 0) = 0
          rcases (Finset.mem_filter.mp e.2).2 with ⟨he2, t, ht, het⟩
          let T₀ : ↥T_V := ⟨tetFinset t, (hTV_mem _).mpr ⟨t, ht, rfl⟩⟩
          have hCongr : (∑ v : Fin V.n, if v ∈ e.1 then φ₀ v else 0) =
              ∑ v : Fin V.n, if v ∈ e.1 then x.1 T₀ else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hve : v ∈ e.1
            · simp only [hve, ↓reduceIte]
              exact hφ₀_eq T₀ v (het hve)
            · simp [hve]
          rw [hCongr, ← Finset.sum_filter]
          have hFiltEq : (Finset.univ : Finset (Fin V.n)).filter (fun v => v ∈ e.1) = e.1 := by
            ext v; simp
          rw [hFiltEq]
          exact (hSumCardTwoEqZero _ he2 (fun _ => x.1 T₀)).mpr (fun _ _ _ _ => rfl)
        refine ⟨⟨φ₀, hφ₀_ker⟩, Subtype.ext (funext fun T => ?_)⟩
        exact hφ₀_eq T (v_minT T) (Finset.min'_mem T.1 (hT_ne T))
    exact (LinearEquiv.ofBijective thetaV hBijThetaV).finrank_eq

  
  let res2_A : LinearMap.range d1_V →ₗ[ZMod 2] (↥F_bdry → ZMod 2) := {
    toFun := fun β f => β.1 ⟨f.1, hSub_Fbdry f.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

  have hRange_res2A : LinearMap.range res2_A = LinearMap.range d1_B := by
    apply le_antisymm
    · rintro _ ⟨⟨_, ⟨α, rfl⟩⟩, rfl⟩
      refine ⟨fun e => α ⟨e.1, hSub_EB e.2⟩, ?_⟩
      funext f
      change (∑ e : ↥E_B, if e.1 ⊆ f.1 then α ⟨e.1, hSub_EB e.2⟩ else 0) =
        ∑ e : ↥E_V, if e.1 ⊆ f.1 then α e else 0
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun (e : ↥E_B) _ => (⟨e.1, hSub_EB e.2⟩ : ↥E_V)) ?_ ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      · intro e₁ _ e₂ _ hEq
        exact Subtype.ext (congrArg (Subtype.val : ↥E_V → _) hEq)
      · intro e he
        have hef : e.1 ⊆ f.1 := (Finset.mem_filter.mp he).2
        have he2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
        have heB : e.1 ∈ E_B :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, f.1, Finset.mem_toList.mpr f.2, hef⟩
        exact ⟨⟨e.1, heB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hef⟩, Subtype.ext rfl⟩
      · intro _ _; rfl
    · rintro _ ⟨α_B, rfl⟩
      let α_ext : ↥E_V → ZMod 2 :=
        fun e => ∑ eb : ↥E_B, if eb.1 = e.1 then α_B eb else 0
      have hExt : ∀ eb : ↥E_B, α_ext ⟨eb.1, hSub_EB eb.2⟩ = α_B eb := by
        intro eb
        dsimp only [α_ext]
        have hEq : (fun x : ↥E_B => if x.1 = eb.1 then α_B x else 0) =
            (fun x : ↥E_B => if x = eb then α_B x else 0) := by
          funext x
          by_cases h : x = eb
          · subst h; simp
          · have hv : x.1 ≠ eb.1 := fun hc => h (Subtype.ext hc)
            simp [h, hv]
        rw [hEq, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      refine ⟨⟨d1_V α_ext, ⟨α_ext, rfl⟩⟩, ?_⟩
      funext f
      change (∑ e : ↥E_V, if e.1 ⊆ f.1 then α_ext e else 0) =
        ∑ eb : ↥E_B, if eb.1 ⊆ f.1 then α_B eb else 0
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Eq.symm (Finset.sum_bij (fun (eb : ↥E_B) _ => (⟨eb.1, hSub_EB eb.2⟩ : ↥E_V)) ?_ ?_ ?_ ?_)
      · intro eb heb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp heb).2⟩
      · intro e₁ _ e₂ _ hEq
        exact Subtype.ext (congrArg (Subtype.val : ↥E_V → _) hEq)
      · intro e he
        have hef : e.1 ⊆ f.1 := (Finset.mem_filter.mp he).2
        have he2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
        have heB : e.1 ∈ E_B :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, f.1, Finset.mem_toList.mpr f.2, hef⟩
        exact ⟨⟨e.1, heB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hef⟩, Subtype.ext rfl⟩
      · intro eb _; exact (hExt eb).symm

  have hKer_res2A_le :
      Module.finrank (ZMod 2) (LinearMap.ker res2_A) ≤
      Module.finrank (ZMod 2) (LinearMap.ker d2_rel) := by
    have hD2FullZero : ∀ (α : ↥E_V → ZMod 2) (T : ↥T_V),
        (∑ f : ↥F_V, if f.1 ⊆ T.1 then (d1_V α) f else 0) = 0 := by
      intro α T
      change (∑ f : ↥F_V, if f.1 ⊆ T.1 then (∑ e : ↥E_V, if e.1 ⊆ f.1 then α e else 0) else 0) = 0
      have hSwap : (∑ f : ↥F_V, if f.1 ⊆ T.1 then (∑ e : ↥E_V, if e.1 ⊆ f.1 then α e else 0) else 0) =
          ∑ e : ↥E_V, ∑ f : ↥F_V, if (e.1 ⊆ f.1 ∧ f.1 ⊆ T.1) then α e else 0 := by
        have h1 : ∀ f : ↥F_V,
            (if f.1 ⊆ T.1 then (∑ e : ↥E_V, if e.1 ⊆ f.1 then α e else 0) else 0) =
            ∑ e : ↥E_V, if (e.1 ⊆ f.1 ∧ f.1 ⊆ T.1) then α e else 0 := by
          intro f; by_cases hfT : f.1 ⊆ T.1 <;> simp [hfT]
        simp_rw [h1]
        exact Finset.sum_comm
      rw [hSwap]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases heT : e.1 ⊆ T.1
      · obtain ⟨t, ht, hTt⟩ := (hTV_mem T.1).mp T.2
        have he2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
        have h2 : (F_V.filter (fun f => e.1 ⊆ f ∧ f ⊆ T.1)).card = 2 := by
          refine hIntervalCardTwo F_V e.1 T.1 heT ?_ ?_ ?_
          · rw [hTV_card4 T.1 T.2, he2]
          · intro f hf _ _
            rw [(Finset.mem_filter.mp hf).2.1, he2]
          · intro f hfCard _ hfT
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by rw [he2] at hfCard; exact hfCard, t, ht, hTt ▸ hfT⟩
        exact hSumConstSubtypeCardTwoZero F_V _ h2 (α e)
      · refine Finset.sum_eq_zero fun f _ => ?_
        have hFalse : ¬ (e.1 ⊆ f.1 ∧ f.1 ⊆ T.1) := fun h => heT (Finset.Subset.trans h.1 h.2)
        simp [hFalse]
    let toRel : LinearMap.ker res2_A →ₗ[ZMod 2] LinearMap.ker d2_rel := {
      toFun := fun x => ⟨fun f => x.1.1 ⟨f.1, Finset.sdiff_subset f.2⟩,
        LinearMap.mem_ker.mpr (by
          funext T
          change (∑ f : ↥F_int, if f.1 ⊆ T.1 then x.1.1 ⟨f.1, Finset.sdiff_subset f.2⟩ else 0) = 0
          rcases x.1.2 with ⟨α, hα_eq⟩
          have hFull0 : (∑ f : ↥F_V, if f.1 ⊆ T.1 then x.1.1 f else 0) = 0 := by
            rw [← hα_eq]; exact hD2FullZero α T
          have hZeroBdry : ∀ (f : ↥F_V), f.1 ∈ F_bdry → x.1.1 f = 0 := by
            intro f hfB
            have h0 : (res2_A x.1) ⟨f.1, hfB⟩ = 0 :=
              congrFun (LinearMap.mem_ker.mp x.2) ⟨f.1, hfB⟩
            change x.1.1 ⟨f.1, hSub_Fbdry hfB⟩ = 0 at h0
            have hSubEq : (⟨f.1, hSub_Fbdry hfB⟩ : ↥F_V) = f := Subtype.ext rfl
            rwa [hSubEq] at h0
          have hSplitSum : (∑ f : ↥F_V, if f.1 ⊆ T.1 then x.1.1 f else 0) =
              ∑ f ∈ (Finset.univ : Finset ↥F_V).filter (fun f => f.1 ⊆ T.1 ∧ f.1 ∉ F_bdry), x.1.1 f := by
            rw [← Finset.sum_filter]
            refine Eq.symm (Finset.sum_subset ?_ ?_)
            · intro f hf
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.1⟩
            · intro f hf_filt hfNot
              by_cases hfB : f.1 ∈ F_bdry
              · exact hZeroBdry f hfB
              · exfalso
                exact hfNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp hf_filt).2, hfB⟩)
          have hEqInt : (∑ f : ↥F_int, if f.1 ⊆ T.1 then x.1.1 ⟨f.1, Finset.sdiff_subset f.2⟩ else 0) =
              ∑ f ∈ (Finset.univ : Finset ↥F_V).filter (fun f => f.1 ⊆ T.1 ∧ f.1 ∉ F_bdry), x.1.1 f := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun (f : ↥F_int) _ => (⟨f.1, Finset.sdiff_subset f.2⟩ : ↥F_V))
              ?_ ?_ ?_ ?_
            · intro f hf
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2, (Finset.mem_sdiff.mp f.2).2⟩
            · intro f₁ _ f₂ _ hEq
              exact Subtype.ext (congrArg (Subtype.val : ↥F_V → _) hEq)
            · intro f hf
              rcases (Finset.mem_filter.mp hf).2 with ⟨hfT, hfNotB⟩
              exact ⟨⟨f.1, Finset.mem_sdiff.mpr ⟨f.2, hfNotB⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfT⟩, Subtype.ext rfl⟩
            · intro _ _; rfl
          rw [hEqInt, ← hSplitSum, hFull0])⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    have hInjToRel : Function.Injective toRel := by
      intro x₁ x₂ hEq
      apply Subtype.ext; apply Subtype.ext; funext f
      by_cases hfB : f.1 ∈ F_bdry
      · have h1 := congrFun (LinearMap.mem_ker.mp x₁.2) ⟨f.1, hfB⟩
        have h2 := congrFun (LinearMap.mem_ker.mp x₂.2) ⟨f.1, hfB⟩
        exact h1.trans h2.symm
      · have hfInt : f.1 ∈ F_int := Finset.mem_sdiff.mpr ⟨f.2, hfB⟩
        exact congrFun (congrArg (Subtype.val : LinearMap.ker d2_rel → _) hEq) ⟨f.1, hfInt⟩
    exact LinearMap.finrank_le_finrank_of_injective hInjToRel

  
  have hRN_d0B := LinearMap.finrank_range_add_finrank_ker d0_B
  rw [Module.finrank_pi, Fintype.card_coe] at hRN_d0B

  have hRN_d1B := LinearMap.finrank_range_add_finrank_ker d1_B
  rw [Module.finrank_pi, Fintype.card_coe] at hRN_d1B

  have hRN_p2B : Module.finrank (ZMod 2) (LinearMap.range d1_B) +
      Module.finrank (ZMod 2) (LinearMap.ker d0_B) = F_bdry.card := by
    rw [hThetaB_finrank]
    simpa only [Fintype.card_coe] using
      hTransposeRank (fun (e : ↥E_B) (f : ↥F_bdry) => e.1 ⊆ f.1)

  have hMono_B : Module.finrank (ZMod 2) (LinearMap.range d0_B) ≤
      Module.finrank (ZMod 2) (LinearMap.ker d1_B) :=
    Submodule.finrank_mono hRange_le_Ker_B

  have hRN_d0V := LinearMap.finrank_range_add_finrank_ker d0_V
  rw [Module.finrank_pi, Fintype.card_fin] at hRN_d0V

  have hRN_d1V := LinearMap.finrank_range_add_finrank_ker d1_V
  rw [Module.finrank_pi, Fintype.card_coe, hKerD1V_eq_RangeD0V] at hRN_d1V

  have hRN_d2rel := LinearMap.finrank_range_add_finrank_ker d2_rel
  rw [Module.finrank_pi, Fintype.card_coe] at hRN_d2rel

  have hRN_p3int : Module.finrank (ZMod 2) (LinearMap.range d2_rel) +
      Module.finrank (ZMod 2) (LinearMap.ker d0_V) = T_V.card := by
    rw [hThetaV_finrank]
    simpa only [Fintype.card_coe] using
      hTransposeRank (fun (f : ↥F_int) (T : ↥T_V) => f.1 ⊆ T.1)

  have hRN_res2A := LinearMap.finrank_range_add_finrank_ker res2_A
  rw [hRange_res2A] at hRN_res2A

  have hRankEq_B : Module.finrank (ZMod 2) (LinearMap.range d0_B) =
      Module.finrank (ZMod 2) (LinearMap.ker d1_B) := by omega

  have hRangeEqKer_B : LinearMap.range d0_B = LinearMap.ker d1_B :=
    Submodule.eq_of_le_of_finrank_eq hRange_le_Ker_B hRankEq_B

  
  
  
  have hTrivBdry : HasTrivialSurf2ZMod2H1 V.n tris_bdry := by
    intro ε hDiag hSymm hTri
    have heB_ne : ∀ e : ↥E_B, e.1.Nonempty := by
      intro e
      have he_pos : 0 < e.1.card := by have h := (Finset.mem_filter.mp e.2).2.1; omega
      exact Finset.card_pos.mp he_pos
    have heB_erase_ne : ∀ e : ↥E_B, (e.1.erase (e.1.min' (heB_ne e))).Nonempty := by
      intro e
      have he2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
      have hErase1 : (e.1.erase (e.1.min' (heB_ne e))).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.min'_mem e.1 (heB_ne e)), he2]
      have hPos : 0 < (e.1.erase (e.1.min' (heB_ne e))).card := by omega
      exact Finset.card_pos.mp hPos
    let α_B : ↥E_B → ZMod 2 := fun e =>
      let u := e.1.min' (heB_ne e)
      let v := (e.1.erase u).min' (heB_erase_ne e)
      ε u v
    have hαB_pair : ∀ (a b : Fin V.n) (hab : a ≠ b)
        (he : ({a, b} : Finset (Fin V.n)) ∈ E_B),
        α_B ⟨{a, b}, he⟩ = ε a b := by
      intro a b hab he
      let u := ({a, b} : Finset (Fin V.n)).min' (heB_ne ⟨{a, b}, he⟩)
      let v := (({a, b} : Finset (Fin V.n)).erase u).min' (heB_erase_ne ⟨{a, b}, he⟩)
      change ε u v = ε a b
      have hu_mem : u ∈ ({a, b} : Finset (Fin V.n)) := Finset.min'_mem _ _
      have hv_mem : v ∈ ({a, b} : Finset (Fin V.n)).erase u := Finset.min'_mem _ _
      rcases Finset.mem_erase.mp hv_mem with ⟨hvu, hv_ab⟩
      rcases Finset.mem_insert.mp hu_mem with hua | hub
      · rcases Finset.mem_insert.mp hv_ab with hva | hvb
        · exact False.elim (hvu (hva.trans hua.symm))
        · rw [hua, Finset.mem_singleton.mp hvb]
      · have hub' := Finset.mem_singleton.mp hub
        rcases Finset.mem_insert.mp hv_ab with hva | hvb
        · rw [hub', hva, hSymm b a]
        · exact False.elim (hvu ((Finset.mem_singleton.mp hvb).trans hub'.symm))
    have hαB_ker : α_B ∈ LinearMap.ker d1_B := by
      rw [LinearMap.mem_ker]
      funext f
      have hf_mem : f.1 ∈ tris_bdry := Finset.mem_toList.mpr f.2
      obtain ⟨a, b, c, hab, hac, hbc, hf_eq⟩ := Finset.card_eq_three.mp (hCard3_bdry f.1 hf_mem)
      have habE : ({a, b} : Finset (Fin V.n)) ∈ E_B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab, f.1, hf_mem,
          hf_eq ▸ fun z hz => by
            rcases Finset.mem_insert.mp hz with hza | hzb
            · rw [hza]; exact Finset.mem_insert_self a _
            · rw [Finset.mem_singleton.mp hzb]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩
      have hbcE : ({b, c} : Finset (Fin V.n)) ∈ E_B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hbc, f.1, hf_mem,
          hf_eq ▸ fun z hz => Finset.mem_insert_of_mem hz⟩
      have hacE : ({a, c} : Finset (Fin V.n)) ∈ E_B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hac, f.1, hf_mem,
          hf_eq ▸ fun z hz => by
            rcases Finset.mem_insert.mp hz with hza | hzc
            · rw [hza]; exact Finset.mem_insert_self a _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzc)⟩
      change (∑ e : ↥E_B, if e.1 ⊆ f.1 then α_B e else 0) = 0
      simp_rw [hf_eq]
      rw [hTriEdgesSum E_B (fun e he => (Finset.mem_filter.mp he).2.1)
            hab hac hbc habE hbcE hacE α_B,
          hαB_pair a b hab habE, hαB_pair b c hbc hbcE, hαB_pair a c hac hacE]
      exact hTri f.1 hf_mem a (hf_eq ▸ Finset.mem_insert_self a _)
        b (hf_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        c (hf_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
    rw [← hRangeEqKer_B] at hαB_ker
    rcases hαB_ker with ⟨ψ₀, hψ₀⟩
    let φ : Fin V.n → ZMod 2 := fun v => ∑ vb : ↥V_B, if vb.1 = v then ψ₀ vb else 0
    have hφ_VB : ∀ vb : ↥V_B, φ vb.1 = ψ₀ vb := by
      intro vb
      dsimp only [φ]
      have hEq : (fun x : ↥V_B => if x.1 = vb.1 then ψ₀ x else 0) =
          (fun x : ↥V_B => if x = vb then ψ₀ x else 0) := by
        funext x
        by_cases h : x = vb
        · subst h; simp
        · have hv : x.1 ≠ vb.1 := fun hc => h (Subtype.ext hc)
          simp [h, hv]
      rw [hEq, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    refine ⟨φ, fun f hf u hu v hv => ?_⟩
    by_cases huv : u = v
    · subst huv
      rw [hDiag, sub_self]
    · have hu_VB : u ∈ V_B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hu⟩
      have hv_VB : v ∈ V_B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hv⟩
      have he_uv : ({u, v} : Finset (Fin V.n)) ∈ E_B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv, f, hf,
          fun z hz => by
            rcases Finset.mem_insert.mp hz with hzu | hzv
            · rw [hzu]; exact hu
            · rw [Finset.mem_singleton.mp hzv]; exact hv⟩
      rw [← hαB_pair u v huv he_uv, ← congrFun hψ₀ ⟨{u, v}, he_uv⟩,
          hZMod2SubEqAdd, hφ_VB ⟨u, hu_VB⟩, hφ_VB ⟨v, hv_VB⟩]
      change (∑ w : ↥V_B, if w.1 ∈ ({u, v} : Finset (Fin V.n)) then ψ₀ w else 0) =
        ψ₀ ⟨u, hu_VB⟩ + ψ₀ ⟨v, hv_VB⟩
      rw [← Finset.sum_filter]
      have hSetEq : ((Finset.univ : Finset ↥V_B).filter
          (fun w => w.1 ∈ ({u, v} : Finset (Fin V.n)))) = {⟨u, hu_VB⟩, ⟨v, hv_VB⟩} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (hwu | hwv)
          · exact Or.inl (Subtype.ext hwu)
          · exact Or.inr (Subtype.ext hwv)
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
      have hSubNe : (⟨u, hu_VB⟩ : ↥V_B) ≠ ⟨v, hv_VB⟩ := fun h => huv (congrArg Subtype.val h)
      rw [hSetEq, Finset.sum_pair hSubNe]

  exact ⟨tris_bdry, hMem_bdry, hClosed, hTrivBdry⟩


theorem zh_rim_subdiv_tets_orient_and_det : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (W : ZHLoopMan3 N_base) (σ : Finset (Fin W.n)),
      IsValidZHLoopMan3 M_carr M_bdry W →
      (σ.card = 2 ∨ σ.card = 3) →
      (∃ f₀ : Finset (Fin W.n), W.isBdryFace f₀ ∧ σ ⊆ f₀) →
      let W' := zhRimSubdivMan W σ
      W'.tets ≠ [] ∧
      (W'.tets.map tetFinset).Nodup ∧
      (∀ t' ∈ W'.tets, (tetFinset t').card = 4) ∧
      (∀ v' : Fin W'.n, ∃ t' ∈ W'.tets, v' ∈ tetFinset t') ∧
      (∀ t₁' ∈ W'.tets, ∀ t₂' ∈ W'.tets, t₁' ≠ t₂' → ∀ a' b' c' : Fin W'.n,
        ¬ (zhTetHasOrientedFace t₁' a' b' c' = true ∧
           zhTetHasOrientedFace t₂' a' b' c' = true)) ∧
      (∀ v' : Fin W'.n, ∀ t' ∈ W'.tets, v' ∈ tetFinset t' →
        0 < det3Vec (W'.starPos v' t'.2.1 - W'.starPos v' t'.1)
          (W'.starPos v' t'.2.2.1 - W'.starPos v' t'.1)
          (W'.starPos v' t'.2.2.2 - W'.starPos v' t'.1)) :=
by
  let subst5 : Fin 4 → Fin 4 → Fin 5 :=
    fun k j => if j.val = k.val then ⟨4, by decide⟩ else ⟨j.val, by omega⟩
  let stdTet5 : Fin 4 → Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
    fun k => (subst5 k ⟨0, by decide⟩, subst5 k ⟨1, by decide⟩,
              subst5 k ⟨2, by decide⟩, subst5 k ⟨3, by decide⟩)
  have hFin5Cancel : ∀ (i₁ i₂ : Fin 4), i₁ ≠ i₂ → ∀ (a₅ b₅ c₅ : Fin 5),
      ¬ (zhTetHasOrientedFace (stdTet5 i₁) a₅ b₅ c₅ = true ∧
         zhTetHasOrientedFace (stdTet5 i₂) a₅ b₅ c₅ = true) := by
    decide
  intro N_base M_carr M_bdry W σ hValid hCard hBdryEx
  dsimp only
  obtain ⟨_, hNodup, hCard4, hNoIso, hOrient, hStar, _⟩ := hValid
  have hCardPos : 0 < σ.card := by
    rcases hCard with h2 | h3 <;> omega
  have hne : σ.Nonempty := Finset.card_pos.mp hCardPos
  obtain ⟨c₀, hc₀⟩ := id hne
  obtain ⟨t₀, ht₀_mem, hσ_t₀⟩ : ∃ t₀ ∈ W.tets, σ ⊆ tetFinset t₀ := by
    rcases hBdryEx with ⟨f₀, ⟨_, hlen1⟩, hσ_f₀⟩
    cases hL : W.tets.filter (fun t => decide (f₀ ⊆ tetFinset t)) with
    | nil =>
        rw [hL] at hlen1
        simp at hlen1
    | cons t₀ rest =>
        have hmem : t₀ ∈ W.tets.filter (fun t => decide (f₀ ⊆ tetFinset t)) := by
          simp [hL]
        rcases List.mem_filter.mp hmem with ⟨ht₀, hdec⟩
        exact ⟨t₀, ht₀, hσ_f₀.trans (of_decide_eq_true hdec)⟩
  have hSubstInj : ∀ c : Fin W.n, Function.Injective (rimSubst W.n c) := by
    intro c u v huv
    unfold rimSubst at huv
    by_cases hu : u = c <;> by_cases hv : v = c
    · exact hu.trans hv.symm
    · simp only [hu, hv, ↓reduceIte] at huv
      exact absurd huv.symm (Fin.castSucc_ne_last v)
    · simp only [hu, hv, ↓reduceIte] at huv
      exact absurd huv (Fin.castSucc_ne_last u)
    · simp only [hu, hv, ↓reduceIte] at huv
      exact Fin.castSucc_injective W.n huv
  have hTetMap : ∀ {m₁ m₂ : ℕ} (φ : Fin m₁ → Fin m₂)
      (q : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      tetFinset (rimMapTet φ q) = (tetFinset q).image φ := by
    intro m₁ m₂ φ q
    simp only [tetFinset, rimMapTet, Finset.image_insert, Finset.image_singleton]
  have hLastNotCast : ∀ s : Finset (Fin W.n), Fin.last W.n ∉ s.image Fin.castSucc := by
    intro s hmem
    rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
    exact Fin.castSucc_ne_last u hu
  have hCastMemCast : ∀ (s : Finset (Fin W.n)) (u : Fin W.n),
      Fin.castSucc u ∈ s.image Fin.castSucc ↔ u ∈ s := by
    intro s u
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
      exact Fin.castSucc_injective W.n hvu ▸ hv
    · intro hu
      exact Finset.mem_image_of_mem _ hu
  have hLastMemSubst : ∀ (s : Finset (Fin W.n)) (c : Fin W.n),
      Fin.last W.n ∈ s.image (rimSubst W.n c) ↔ c ∈ s := by
    intro s c
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, hu_s, hu_eq⟩
      unfold rimSubst at hu_eq
      by_cases huc : u = c
      · exact huc ▸ hu_s
      · simp only [huc, ↓reduceIte] at hu_eq
        exact absurd hu_eq (Fin.castSucc_ne_last u)
    · intro hc_s
      refine Finset.mem_image.mpr ⟨c, hc_s, ?_⟩
      simp [rimSubst]
  have hCastMemSubst : ∀ (s : Finset (Fin W.n)) (c u : Fin W.n),
      Fin.castSucc u ∈ s.image (rimSubst W.n c) ↔ u ≠ c ∧ u ∈ s := by
    intro s c u
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨v, hv_s, hv_eq⟩
      unfold rimSubst at hv_eq
      by_cases hvc : v = c
      · simp only [hvc, ↓reduceIte] at hv_eq
        exact absurd hv_eq.symm (Fin.castSucc_ne_last u)
      · simp only [hvc, ↓reduceIte] at hv_eq
        have hvu : v = u := Fin.castSucc_injective W.n hv_eq
        exact ⟨hvu ▸ hvc, hvu ▸ hv_s⟩
    · rintro ⟨huc, hu_s⟩
      refine Finset.mem_image.mpr ⟨u, hu_s, ?_⟩
      simp [rimSubst, huc]
  have hSdiffUnion : ∀ (s : Finset (Fin W.n)) (c : Fin W.n),
      c ∈ σ → σ ⊆ s → (s \ {c}) ∪ σ = s := by
    intro s c hc_σ hσ_s
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (⟨hx_s, _⟩ | hx_σ)
      · exact hx_s
      · exact hσ_s hx_σ
    · intro hx_s
      by_cases hxc : x = c
      · exact Or.inr (hxc ▸ hc_σ)
      · exact Or.inl ⟨hx_s, hxc⟩
  let emitTet : Fin W.n × Fin W.n × Fin W.n × Fin W.n →
      List (Fin (W.n + 1) × Fin (W.n + 1) × Fin (W.n + 1) × Fin (W.n + 1)) :=
    fun t =>
      if σ ⊆ tetFinset t then
        (σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)
      else
        [rimMapTet Fin.castSucc t]
  have hMemEmit : ∀ (t : Fin W.n × Fin W.n × Fin W.n × Fin W.n)
      (t' : Fin (W.n + 1) × Fin (W.n + 1) × Fin (W.n + 1) × Fin (W.n + 1)),
      t' ∈ emitTet t →
      (¬ (σ ⊆ tetFinset t) ∧ t' = rimMapTet Fin.castSucc t) ∨
      (σ ⊆ tetFinset t ∧ ∃ c ∈ σ, t' = rimMapTet (rimSubst W.n c) t) := by
    intro t t' ht'
    dsimp only [emitTet] at ht'
    by_cases hσ : σ ⊆ tetFinset t
    · simp only [hσ, ↓reduceIte, List.mem_map] at ht'
      rcases ht' with ⟨c, hc_sort, rfl⟩
      exact Or.inr ⟨hσ, c, (Finset.mem_sort (· ≤ ·)).mp hc_sort, rfl⟩
    · simp only [hσ, ↓reduceIte, List.mem_singleton] at ht'
      exact Or.inl ⟨hσ, ht'⟩
  have hTetsEq : (zhRimSubdivMan W σ).tets = W.tets.flatMap emitTet := rfl

  
  have hL1 : (zhRimSubdivMan W σ).tets ≠ [] := by
    rw [hTetsEq]
    intro hNil
    have hMem : rimMapTet (rimSubst W.n c₀) t₀ ∈ W.tets.flatMap emitTet := by
      rw [List.mem_flatMap]
      refine ⟨t₀, ht₀_mem, ?_⟩
      dsimp only [emitTet]
      simp only [hσ_t₀, ↓reduceIte, List.mem_map]
      exact ⟨c₀, (Finset.mem_sort (· ≤ ·)).mpr hc₀, rfl⟩
    rw [hNil] at hMem
    exact List.not_mem_nil hMem

  
  have hL3 : ∀ t' ∈ (zhRimSubdivMan W σ).tets, (tetFinset t').card = 4 := by
    intro t' ht'
    rw [hTetsEq, List.mem_flatMap] at ht'
    rcases ht' with ⟨t, ht_mem, ht'_emit⟩
    rcases hMemEmit t t' ht'_emit with ⟨_, rfl⟩ | ⟨_, c, _, rfl⟩
    · rw [hTetMap, Finset.card_image_of_injective _ (Fin.castSucc_injective W.n)]
      exact hCard4 t ht_mem
    · rw [hTetMap, Finset.card_image_of_injective _ (hSubstInj c)]
      exact hCard4 t ht_mem

  
  have hL2 : ((zhRimSubdivMan W σ).tets.map tetFinset).Nodup := by
    rw [hTetsEq]
    let recParent : Finset (Fin (W.n + 1)) → Finset (Fin W.n) :=
      fun S =>
        if Fin.last W.n ∈ S then
          (Finset.univ.filter (fun u => Fin.castSucc u ∈ S)) ∪ σ
        else
          Finset.univ.filter (fun u => Fin.castSucc u ∈ S)
    have hRec : ∀ (t : Fin W.n × Fin W.n × Fin W.n × Fin W.n)
        (S : Finset (Fin (W.n + 1))),
        S ∈ (emitTet t).map tetFinset → recParent S = tetFinset t := by
      intro t S hS
      rcases List.mem_map.mp hS with ⟨t', ht'_emit, rfl⟩
      rcases hMemEmit t t' ht'_emit with ⟨_, rfl⟩ | ⟨hσ, c, hc_σ, rfl⟩
      · rw [hTetMap]
        have hNotLast : Fin.last W.n ∉ (tetFinset t).image Fin.castSucc :=
          hLastNotCast (tetFinset t)
        dsimp only [recParent]
        simp only [hNotLast, ↓reduceIte]
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hCastMemCast]
      · rw [hTetMap]
        have hHasLast : Fin.last W.n ∈ (tetFinset t).image (rimSubst W.n c) :=
          (hLastMemSubst (tetFinset t) c).mpr (hσ hc_σ)
        dsimp only [recParent]
        simp only [hHasLast, ↓reduceIte]
        have hFilt : Finset.univ.filter
            (fun u => Fin.castSucc u ∈ (tetFinset t).image (rimSubst W.n c)) =
            tetFinset t \ {c} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hCastMemSubst,
            Finset.mem_sdiff, Finset.mem_singleton, and_comm]
        rw [hFilt]
        exact hSdiffUnion (tetFinset t) c hc_σ hσ
    have hEmitNodup : ∀ t : Fin W.n × Fin W.n × Fin W.n × Fin W.n,
        ((emitTet t).map tetFinset).Nodup := by
      intro t
      dsimp only [emitTet]
      by_cases hσ : σ ⊆ tetFinset t
      · simp only [hσ, ↓reduceIte, List.map_map]
        refine List.Nodup.map_on ?_ (Finset.sort_nodup σ (· ≤ ·))
        intro c₁ hc₁_sort c₂ _ hEq
        dsimp only [Function.comp_apply] at hEq
        rw [hTetMap, hTetMap] at hEq
        have hc₁_σ : c₁ ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc₁_sort
        have hc₁_t : c₁ ∈ tetFinset t := hσ hc₁_σ
        by_contra hne_c
        have hMem2 : Fin.castSucc c₁ ∈ (tetFinset t).image (rimSubst W.n c₂) :=
          (hCastMemSubst (tetFinset t) c₂ c₁).mpr ⟨hne_c, hc₁_t⟩
        rw [← hEq] at hMem2
        exact ((hCastMemSubst (tetFinset t) c₁ c₁).mp hMem2).1 rfl
      · simp only [hσ, ↓reduceIte, List.map_singleton]
        exact List.nodup_singleton _
    have hNodupFlat : ∀ L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n),
        (L.map tetFinset).Nodup → ((L.flatMap emitTet).map tetFinset).Nodup := by
      intro L hLNodup
      induction L with
      | nil => simp
      | cons t ts ih =>
          rw [List.map_cons, List.nodup_cons] at hLNodup
          rcases hLNodup with ⟨ht_not_mem, hts_nodup⟩
          rw [List.flatMap_cons, List.map_append, List.nodup_append]
          refine ⟨hEmitNodup t, ih hts_nodup, ?_⟩
          intro S hS₁ S' hS₂ hSS'
          subst hSS'
          have hRec₁ : recParent S = tetFinset t := hRec t S hS₁
          rcases List.mem_map.mp hS₂ with ⟨t₂', ht₂'_flat, rfl⟩
          rcases List.mem_flatMap.mp ht₂'_flat with ⟨t₂, ht₂_ts, ht₂'_emit⟩
          have hRec₂ : recParent (tetFinset t₂') = tetFinset t₂ :=
            hRec t₂ (tetFinset t₂') (List.mem_map_of_mem ht₂'_emit)
          have hEqTets : tetFinset t = tetFinset t₂ := hRec₁.symm.trans hRec₂
          exact ht_not_mem (hEqTets ▸ List.mem_map_of_mem ht₂_ts)
    exact hNodupFlat W.tets hNodup

  
  have hL4 : ∀ v' : Fin (zhRimSubdivMan W σ).n,
      ∃ t' ∈ (zhRimSubdivMan W σ).tets, v' ∈ tetFinset t' := by
    intro v'
    rw [hTetsEq]
    refine Fin.lastCases ?_ ?_ v'
    · refine ⟨rimMapTet (rimSubst W.n c₀) t₀, ?_, ?_⟩
      · rw [List.mem_flatMap]
        refine ⟨t₀, ht₀_mem, ?_⟩
        dsimp only [emitTet]
        simp only [hσ_t₀, ↓reduceIte, List.mem_map]
        exact ⟨c₀, (Finset.mem_sort (· ≤ ·)).mpr hc₀, rfl⟩
      · rw [hTetMap]
        exact (hLastMemSubst (tetFinset t₀) c₀).mpr (hσ_t₀ hc₀)
    · intro v
      obtain ⟨t, ht_mem, hv_t⟩ := hNoIso v
      by_cases hσ : σ ⊆ tetFinset t
      · have hNotSub : ¬ (σ ⊆ ({v} : Finset (Fin W.n))) := by
          intro hSub
          have hle := Finset.card_le_card hSub
          rw [Finset.card_singleton] at hle
          rcases hCard with h2 | h3 <;> omega
        obtain ⟨c, hc_σ, hc_ne⟩ := Finset.not_subset.mp hNotSub
        have hvc : v ≠ c := fun hEq => hc_ne (Finset.mem_singleton.mpr hEq.symm)
        refine ⟨rimMapTet (rimSubst W.n c) t, ?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨t, ht_mem, ?_⟩
          dsimp only [emitTet]
          simp only [hσ, ↓reduceIte, List.mem_map]
          exact ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc_σ, rfl⟩
        · rw [hTetMap]
          exact (hCastMemSubst (tetFinset t) c v).mpr ⟨hvc, hv_t⟩
      · refine ⟨rimMapTet Fin.castSucc t, ?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨t, ht_mem, ?_⟩
          dsimp only [emitTet]
          simp [hσ]
        · rw [hTetMap]
          exact (hCastMemCast (tetFinset t) v).mpr hv_t

  
  have hTupleDistOfCard4 : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m),
      (tetFinset q).card = 4 →
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
    intro m q hq4
    have hCard3Le : ∀ x y z : Fin m, ({x, y, z} : Finset (Fin m)).card ≤ 3 := by
      intro x y z
      have h1 := Finset.card_insert_le x ({y, z} : Finset (Fin m))
      have h2 := Finset.card_insert_le y ({z} : Finset (Fin m))
      have h3 : ({z} : Finset (Fin m)).card = 1 := Finset.card_singleton z
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have hEq : tetFinset q = {q.2.1, q.2.2.1, q.2.2.2} := by ext u; simp [tetFinset, h]
      have hle := hCard3Le q.2.1 q.2.2.1 q.2.2.2
      rw [← hEq] at hle; omega
    · intro h
      have hEq : tetFinset q = {q.2.1, q.2.2.1, q.2.2.2} := by ext u; simp [tetFinset, h]
      have hle := hCard3Le q.2.1 q.2.2.1 q.2.2.2
      rw [← hEq] at hle; omega
    · intro h
      have hEq : tetFinset q = {q.2.1, q.2.2.1, q.2.2.2} := by ext u; simp [tetFinset, h]
      have hle := hCard3Le q.2.1 q.2.2.1 q.2.2.2
      rw [← hEq] at hle; omega
    · intro h
      have hEq : tetFinset q = {q.1, q.2.2.1, q.2.2.2} := by ext u; simp [tetFinset, h]
      have hle := hCard3Le q.1 q.2.2.1 q.2.2.2
      rw [← hEq] at hle; omega
    · intro h
      have hEq : tetFinset q = {q.1, q.2.2.1, q.2.2.2} := by ext u; simp [tetFinset, h]
      have hle := hCard3Le q.1 q.2.2.1 q.2.2.2
      rw [← hEq] at hle; omega
    · intro h
      have hEq : tetFinset q = {q.1, q.2.1, q.2.2.2} := by ext u; simp [tetFinset, h]
      have hle := hCard3Le q.1 q.2.1 q.2.2.2
      rw [← hEq] at hle; omega

  
  have hL5 : ∀ t₁' ∈ (zhRimSubdivMan W σ).tets, ∀ t₂' ∈ (zhRimSubdivMan W σ).tets,
      t₁' ≠ t₂' → ∀ a' b' c' : Fin (zhRimSubdivMan W σ).n,
      ¬ (zhTetHasOrientedFace t₁' a' b' c' = true ∧
         zhTetHasOrientedFace t₂' a' b' c' = true) := by
    have hFaceEquiv : ∀ {m₁ m₂ : ℕ} (φ : Fin m₁ → Fin m₂),
        Function.Injective φ →
        ∀ (q : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁) (a b c : Fin m₁),
          zhTetHasOrientedFace (rimMapTet φ q) (φ a) (φ b) (φ c) =
            zhTetHasOrientedFace q a b c := by
      intro m₁ m₂ φ hφ q a b c
      have hCyc : ∀ x y z : Fin m₁,
          zhEvenCycle3 (φ x) (φ y) (φ z) (φ a) (φ b) (φ c) = zhEvenCycle3 x y z a b c := by
        intro x y z
        rw [Bool.eq_iff_iff]
        simp only [zhEvenCycle3, decide_eq_true_eq, hφ.eq_iff]
      simp only [zhTetHasOrientedFace, rimMapTet, hCyc]
    have hFaceMemAndCard3 : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m)
        (a b c : Fin m),
        (tetFinset q).card = 4 →
        zhTetHasOrientedFace q a b c = true →
        ({a, b, c} : Finset (Fin m)) ⊆ tetFinset q ∧
        ({a, b, c} : Finset (Fin m)).card = 3 := by
      intro m q a b c hq4 hFace
      have hEvenCard3 : ∀ (x y z : Fin m),
          x ≠ y → y ≠ z → x ≠ z →
          x ∈ tetFinset q → y ∈ tetFinset q → z ∈ tetFinset q →
          zhEvenCycle3 x y z a b c = true →
          ({a, b, c} : Finset (Fin m)) ⊆ tetFinset q ∧
          ({a, b, c} : Finset (Fin m)).card = 3 := by
        intro x y z hxy hyz hxz hx hy hz hCyc
        have hSubTriple : ∀ u v w : Fin m,
            u ≠ v → v ≠ w → u ≠ w →
            u ∈ tetFinset q → v ∈ tetFinset q → w ∈ tetFinset q →
            ({u, v, w} : Finset (Fin m)) ⊆ tetFinset q ∧
            ({u, v, w} : Finset (Fin m)).card = 3 := by
          intro u v w huv hvw huw hu hv hw
          refine ⟨?_, ?_⟩
          · exact Finset.insert_subset_iff.mpr
              ⟨hu, Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hw⟩⟩
          · have hnu : u ∉ ({v, w} : Finset (Fin m)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨huv, huw⟩
            have hnv : v ∉ ({w} : Finset (Fin m)) := Finset.notMem_singleton.mpr hvw
            rw [Finset.card_insert_of_notMem hnu, Finset.card_insert_of_notMem hnv,
              Finset.card_singleton]
        rcases of_decide_eq_true hCyc with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact hSubTriple a b c hxy hyz hxz hx hy hz
        · exact hSubTriple a b c hyz hxz.symm hxy.symm hy hz hx
        · exact hSubTriple a b c hxz.symm hxy hyz.symm hz hx hy
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hTupleDistOfCard4 q hq4
      have hq0 : q.1 ∈ tetFinset q := by simp [tetFinset]
      have hq1 : q.2.1 ∈ tetFinset q := by simp [tetFinset]
      have hq2 : q.2.2.1 ∈ tetFinset q := by simp [tetFinset]
      have hq3 : q.2.2.2 ∈ tetFinset q := by simp [tetFinset]
      unfold zhTetHasOrientedFace at hFace
      simp only [Bool.or_eq_true] at hFace
      rcases hFace with ((hF0 | hF1) | hF2) | hF3
      · exact hEvenCard3 q.2.1 q.2.2.1 q.2.2.2 h12 h23 h13 hq1 hq2 hq3 hF0
      · exact hEvenCard3 q.1 q.2.2.2 q.2.2.1 h03 h23.symm h02 hq0 hq3 hq2 hF1
      · exact hEvenCard3 q.1 q.2.1 q.2.2.2 h01 h13 h03 hq0 hq1 hq3 hF2
      · exact hEvenCard3 q.1 q.2.2.1 q.2.1 h02 h12.symm h01 hq0 hq2 hq1 hF3
    intro t₁' ht₁'_mem t₂' ht₂'_mem ht₁₂'_ne a' b' c' ⟨hFace₁, hFace₂⟩
    have ht₁'_card4 : (tetFinset t₁').card = 4 := hL3 t₁' ht₁'_mem
    have ht₂'_card4 : (tetFinset t₂').card = 4 := hL3 t₂' ht₂'_mem
    obtain ⟨hf'_sub₁, hf'_card3⟩ := hFaceMemAndCard3 t₁' a' b' c' ht₁'_card4 hFace₁
    obtain ⟨hf'_sub₂, _⟩ := hFaceMemAndCard3 t₂' a' b' c' ht₂'_card4 hFace₂
    let f' : Finset (Fin (W.n + 1)) := {a', b', c'}
    have ha'_f' : a' ∈ f' := by simp [f']
    have hb'_f' : b' ∈ f' := by simp [f']
    have hc'_f' : c' ∈ f' := by simp [f']
    rw [hTetsEq, List.mem_flatMap] at ht₁'_mem ht₂'_mem
    rcases ht₁'_mem with ⟨t₁, ht₁_mem, ht₁'_emit⟩
    rcases ht₂'_mem with ⟨t₂, ht₂_mem, ht₂'_emit⟩
    by_cases ht₁₂_ne : t₁ = t₂
    · 
      subst ht₁₂_ne
      rcases hMemEmit t₁ t₁' ht₁'_emit with ⟨hnotσ, rfl⟩ | ⟨hσ, c₁, hc₁_σ, rfl⟩
      · rcases hMemEmit t₁ t₂' ht₂'_emit with ⟨_, rfl⟩ | ⟨hσ, _, _, _⟩
        · exact ht₁₂'_ne rfl
        · exact hnotσ hσ
      · rcases hMemEmit t₁ t₂' ht₂'_emit with ⟨hnotσ, _⟩ | ⟨_, c₂, hc₂_σ, rfl⟩
        · exact hnotσ hσ
        · have hc₁₂_ne : c₁ ≠ c₂ := fun hEq => ht₁₂'_ne (by rw [hEq])
          obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hTupleDistOfCard4 t₁ (hCard4 t₁ ht₁_mem)
          let vertAt : Fin 4 → Fin W.n := fun j =>
            if j.val = 0 then t₁.1
            else if j.val = 1 then t₁.2.1
            else if j.val = 2 then t₁.2.2.1
            else t₁.2.2.2
          let g : Fin 5 → Fin (W.n + 1) := fun z =>
            if z.val = 0 then Fin.castSucc t₁.1
            else if z.val = 1 then Fin.castSucc t₁.2.1
            else if z.val = 2 then Fin.castSucc t₁.2.2.1
            else if z.val = 3 then Fin.castSucc t₁.2.2.2
            else Fin.last W.n
          have hg_inj : Function.Injective g := by
            intro z₁ z₂ hgz
            fin_cases z₁ <;> fin_cases z₂ <;> dsimp only [g] at hgz
            all_goals
              first
              | rfl
              | exact absurd (Fin.castSucc_injective W.n hgz) h01
              | exact absurd (Fin.castSucc_injective W.n hgz) h02
              | exact absurd (Fin.castSucc_injective W.n hgz) h03
              | exact absurd (Fin.castSucc_injective W.n hgz).symm h01
              | exact absurd (Fin.castSucc_injective W.n hgz) h12
              | exact absurd (Fin.castSucc_injective W.n hgz) h13
              | exact absurd (Fin.castSucc_injective W.n hgz).symm h02
              | exact absurd (Fin.castSucc_injective W.n hgz).symm h12
              | exact absurd (Fin.castSucc_injective W.n hgz) h23
              | exact absurd (Fin.castSucc_injective W.n hgz).symm h03
              | exact absurd (Fin.castSucc_injective W.n hgz).symm h13
              | exact absurd (Fin.castSucc_injective W.n hgz).symm h23
              | exact absurd hgz (Fin.castSucc_ne_last _)
              | exact absurd hgz.symm (Fin.castSucc_ne_last _)
          have hg_tet : ∀ k : Fin 4,
              rimMapTet (rimSubst W.n (vertAt k)) t₁ = rimMapTet g (stdTet5 k) := by
            intro k
            fin_cases k
            · simp [vertAt, stdTet5, subst5, rimMapTet, rimSubst, g,
                h01.symm, h02.symm, h03.symm]
            · simp [vertAt, stdTet5, subst5, rimMapTet, rimSubst, g,
                h01, h12.symm, h13.symm]
            · simp [vertAt, stdTet5, subst5, rimMapTet, rimSubst, g,
                h02, h12, h23.symm]
            · simp [vertAt, stdTet5, subst5, rimMapTet, rimSubst, g,
                h03, h13, h23]
          have hExIdx : ∀ c ∈ tetFinset t₁, ∃ k : Fin 4, c = vertAt k := by
            intro c hc_t
            simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hc_t
            rcases hc_t with rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
          obtain ⟨i₁, hi₁⟩ := hExIdx c₁ (hσ hc₁_σ)
          obtain ⟨i₂, hi₂⟩ := hExIdx c₂ (hσ hc₂_σ)
          have hi₁₂ : i₁ ≠ i₂ := fun hEq => hc₁₂_ne (by rw [hi₁, hi₂, hEq])
          have hInRangeG : ∀ y' ∈ tetFinset (rimMapTet (rimSubst W.n c₁) t₁),
              ∃ z : Fin 5, g z = y' := by
            intro y' hy'
            rw [hTetMap] at hy'
            rcases Finset.mem_image.mp hy' with ⟨u, hu_t, rfl⟩
            by_cases huc : u = c₁
            · refine ⟨4, ?_⟩
              simp [g, rimSubst, huc]
            · simp only [rimSubst, huc, ↓reduceIte]
              simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_t
              rcases hu_t with rfl | rfl | rfl | rfl
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩
          obtain ⟨a₅, ha₅⟩ := hInRangeG a' (hf'_sub₁ ha'_f')
          obtain ⟨b₅, hb₅⟩ := hInRangeG b' (hf'_sub₁ hb'_f')
          obtain ⟨c₅, hc₅⟩ := hInRangeG c' (hf'_sub₁ hc'_f')
          rw [hi₁, hg_tet i₁, ← ha₅, ← hb₅, ← hc₅, hFaceEquiv g hg_inj] at hFace₁
          rw [hi₂, hg_tet i₂, ← ha₅, ← hb₅, ← hc₅, hFaceEquiv g hg_inj] at hFace₂
          exact hFin5Cancel i₁ i₂ hi₁₂ a₅ b₅ c₅ ⟨hFace₁, hFace₂⟩
    · 
      have hTetNe : tetFinset t₁ ≠ tetFinset t₂ := fun hEq =>
        ht₁₂_ne (List.inj_on_of_nodup_map hNodup ht₁_mem ht₂_mem hEq)
      by_cases hLastInF : Fin.last W.n ∈ f'
      · 
        rcases hMemEmit t₁ t₁' ht₁'_emit with ⟨_, rfl⟩ | ⟨hσ₁, c₁, hc₁_σ, rfl⟩
        · rw [hTetMap] at hf'_sub₁
          exact hLastNotCast (tetFinset t₁) (hf'_sub₁ hLastInF)
        · rcases hMemEmit t₂ t₂' ht₂'_emit with ⟨_, rfl⟩ | ⟨hσ₂, c₂, hc₂_σ, rfl⟩
          · rw [hTetMap] at hf'_sub₂
            exact hLastNotCast (tetFinset t₂) (hf'_sub₂ hLastInF)
          · by_cases hc₁₂ : c₁ = c₂
            · subst hc₁₂
              rw [hTetMap] at hf'_sub₁
              rcases Finset.mem_image.mp (hf'_sub₁ ha'_f') with ⟨a, _, ha⟩
              rcases Finset.mem_image.mp (hf'_sub₁ hb'_f') with ⟨b, _, hb⟩
              rcases Finset.mem_image.mp (hf'_sub₁ hc'_f') with ⟨c, _, hc⟩
              rw [← ha, ← hb, ← hc, hFaceEquiv (rimSubst W.n c₁) (hSubstInj c₁)] at hFace₁ hFace₂
              exact hOrient t₁ ht₁_mem t₂ ht₂_mem ht₁₂_ne a b c ⟨hFace₁, hFace₂⟩
            · let g_set : Finset (Fin W.n) :=
                Finset.univ.filter (fun u => Fin.castSucc u ∈ f')
              have hEraseEq : f'.erase (Fin.last W.n) = g_set.image Fin.castSucc := by
                ext y'
                refine Fin.lastCases ?_ ?_ y'
                · simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, false_iff]
                  exact hLastNotCast g_set
                · intro u
                  simp only [Finset.mem_erase, ne_eq, Fin.castSucc_ne_last, not_false_eq_true,
                    true_and, hCastMemCast, g_set, Finset.mem_filter, Finset.mem_univ]
              have hg_card : g_set.card = 2 := by
                have h1 : (f'.erase (Fin.last W.n)).card = 2 := by
                  rw [Finset.card_erase_of_mem hLastInF, hf'_card3]
                rw [hEraseEq, Finset.card_image_of_injective _ (Fin.castSucc_injective W.n)] at h1
                exact h1
              rw [hTetMap] at hf'_sub₁ hf'_sub₂
              have hg_props : ∀ u ∈ g_set,
                  u ≠ c₁ ∧ u ∈ tetFinset t₁ ∧ u ≠ c₂ ∧ u ∈ tetFinset t₂ := by
                intro u hu_g
                have hu_f' : Fin.castSucc u ∈ f' := (Finset.mem_filter.mp hu_g).2
                obtain ⟨huc₁, hu_t₁⟩ := (hCastMemSubst (tetFinset t₁) c₁ u).mp (hf'_sub₁ hu_f')
                obtain ⟨huc₂, hu_t₂⟩ := (hCastMemSubst (tetFinset t₂) c₂ u).mp (hf'_sub₂ hu_f')
                exact ⟨huc₁, hu_t₁, huc₂, hu_t₂⟩
              have hc₁_not_g : c₁ ∉ g_set := fun h => (hg_props c₁ h).1 rfl
              have hc₂_not_g : c₂ ∉ g_set := fun h => (hg_props c₂ h).2.2.1 rfl
              let Q : Finset (Fin W.n) := insert c₁ (insert c₂ g_set)
              have hc₁_not_ins : c₁ ∉ insert c₂ g_set := by
                simp only [Finset.mem_insert, not_or]
                exact ⟨hc₁₂, hc₁_not_g⟩
              have hQ_card : Q.card = 4 := by
                dsimp only [Q]
                rw [Finset.card_insert_of_notMem hc₁_not_ins,
                  Finset.card_insert_of_notMem hc₂_not_g, hg_card]
              have hQ_sub₁ : Q ⊆ tetFinset t₁ := by
                refine Finset.insert_subset_iff.mpr ⟨hσ₁ hc₁_σ, Finset.insert_subset_iff.mpr
                  ⟨hσ₁ hc₂_σ, fun u hu => (hg_props u hu).2.1⟩⟩
              have hQ_sub₂ : Q ⊆ tetFinset t₂ := by
                refine Finset.insert_subset_iff.mpr ⟨hσ₂ hc₁_σ, Finset.insert_subset_iff.mpr
                  ⟨hσ₂ hc₂_σ, fun u hu => (hg_props u hu).2.2.2⟩⟩
              have hEq₁ : Q = tetFinset t₁ :=
                Finset.eq_of_subset_of_card_le hQ_sub₁ (by rw [hCard4 t₁ ht₁_mem, hQ_card])
              have hEq₂ : Q = tetFinset t₂ :=
                Finset.eq_of_subset_of_card_le hQ_sub₂ (by rw [hCard4 t₂ ht₂_mem, hQ_card])
              exact hTetNe (hEq₁.symm.trans hEq₂)
      · 
        have hExCast : ∀ y' ∈ f', ∃ y : Fin W.n, Fin.castSucc y = y' := by
          intro y' hy'
          refine Fin.lastCases ?_ (fun y _ => ⟨y, rfl⟩) y' hy'
          intro hLast
          exact absurd hLast hLastInF
        obtain ⟨a, ha⟩ := hExCast a' ha'_f'
        obtain ⟨b, hb⟩ := hExCast b' hb'_f'
        obtain ⟨c, hc⟩ := hExCast c' hc'_f'
        have hPullCast : ∀ (t : Fin W.n × Fin W.n × Fin W.n × Fin W.n)
            (t' : Fin (W.n + 1) × Fin (W.n + 1) × Fin (W.n + 1) × Fin (W.n + 1)),
            t' ∈ emitTet t →
            f' ⊆ tetFinset t' →
            zhTetHasOrientedFace t' a' b' c' = true →
            zhTetHasOrientedFace t a b c = true := by
          intro t t' ht'_emit hf'_sub hFace'
          rcases hMemEmit t t' ht'_emit with ⟨_, rfl⟩ | ⟨_, ck, _, rfl⟩
          · rw [← ha, ← hb, ← hc,
              hFaceEquiv Fin.castSucc (Fin.castSucc_injective W.n)] at hFace'
            exact hFace'
          · rw [hTetMap] at hf'_sub
            have ha_ne : a ≠ ck :=
              ((hCastMemSubst (tetFinset t) ck a).mp (hf'_sub (ha ▸ ha'_f'))).1
            have hb_ne : b ≠ ck :=
              ((hCastMemSubst (tetFinset t) ck b).mp (hf'_sub (hb ▸ hb'_f'))).1
            have hc_ne : c ≠ ck :=
              ((hCastMemSubst (tetFinset t) ck c).mp (hf'_sub (hc ▸ hc'_f'))).1
            have ha_sub : rimSubst W.n ck a = a' := by simp [rimSubst, ha_ne, ha]
            have hb_sub : rimSubst W.n ck b = b' := by simp [rimSubst, hb_ne, hb]
            have hc_sub : rimSubst W.n ck c = c' := by simp [rimSubst, hc_ne, hc]
            rw [← ha_sub, ← hb_sub, ← hc_sub,
              hFaceEquiv (rimSubst W.n ck) (hSubstInj ck)] at hFace'
            exact hFace'
        have hOld₁ := hPullCast t₁ t₁' ht₁'_emit hf'_sub₁ hFace₁
        have hOld₂ := hPullCast t₂ t₂' ht₂'_emit hf'_sub₂ hFace₂
        exact hOrient t₁ ht₁_mem t₂ ht₂_mem ht₁₂_ne a b c ⟨hOld₁, hOld₂⟩

  
  have hL6_1 : ∀ v' : Fin (zhRimSubdivMan W σ).n, ∀ t' ∈ (zhRimSubdivMan W σ).tets,
      v' ∈ tetFinset t' →
      0 < det3Vec ((zhRimSubdivMan W σ).starPos v' t'.2.1 -
            (zhRimSubdivMan W σ).starPos v' t'.1)
          ((zhRimSubdivMan W σ).starPos v' t'.2.2.1 -
            (zhRimSubdivMan W σ).starPos v' t'.1)
          ((zhRimSubdivMan W σ).starPos v' t'.2.2.2 -
            (zhRimSubdivMan W σ).starPos v' t'.1) := by
    let vol4 : R3 → R3 → R3 → R3 → ℝ :=
      fun q₀ q₁ q₂ q₃ => det3Vec (q₁ - q₀) (q₂ - q₀) (q₃ - q₀)
    have hVolZero : ∀ q₀ q₁ q₂ q₃ : R3,
        (q₁ = q₀ ∨ q₁ = q₂ ∨ q₁ = q₃) → vol4 q₀ q₁ q₂ q₃ = 0 := by
      intro q₀ q₁ q₂ q₃ hEq
      rcases hEq with rfl | rfl | rfl <;>
        simp only [vol4, det3Vec, PiLp.sub_apply] <;> ring
    have hVolPerm0123 : ∀ a b c d : R3, vol4 a b c d = vol4 b a d c := by
      intro a b c d; simp only [vol4, det3Vec, PiLp.sub_apply]; ring
    have hVolPerm123 : ∀ a b c d : R3, vol4 a b c d = vol4 a c d b := by
      intro a b c d; simp only [vol4, det3Vec, PiLp.sub_apply]; ring
    have hVolPerm132 : ∀ a b c d : R3, vol4 a b c d = vol4 a d b c := by
      intro a b c d; simp only [vol4, det3Vec, PiLp.sub_apply]; ring
    let r_σ : ℝ := (1 : ℝ) / (σ.card : ℝ)
    have hCardRPos : (0 : ℝ) < (σ.card : ℝ) := Nat.cast_pos.mpr hCardPos
    have hCardRNe : (σ.card : ℝ) ≠ 0 := ne_of_gt hCardRPos
    have hr_pos : 0 < r_σ := one_div_pos.mpr hCardRPos
    have hr_sum : ∑ _u ∈ σ, r_σ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_one_div_cancel hCardRNe
    have hDetSum1 : ∀ (S : Finset (Fin W.n)) (f : Fin W.n → R3) (v w : R3),
        det3Vec (∑ u ∈ S, r_σ • f u) v w = ∑ u ∈ S, r_σ * det3Vec (f u) v w := by
      intro S f v w
      induction S using Finset.induction_on with
      | empty =>
          simp [det3Vec, PiLp.zero_apply]
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
    intro v' t' ht'_mem hv'_t'
    let v₀ : Fin W.n := Fin.lastCases (σ.min' hne) id v'
    let P : Fin W.n → R3 := W.starPos v₀
    let P' : Fin (W.n + 1) → R3 := (zhRimSubdivMan W σ).starPos v'
    let p_new : R3 := P' (Fin.last W.n)
    have hP'_eq : ∀ w' : Fin (W.n + 1),
        P' w' = Fin.lastCases (W.starGeom v₀ (simpBarycenter W.n σ)) P w' := by
      intro w'
      dsimp only [P', zhRimSubdivMan]
      simp only [hne, ↓reduceDIte]
      rfl
    have hP'_cast : ∀ u : Fin W.n, P' (Fin.castSucc u) = P u := by
      intro u
      rw [hP'_eq, Fin.lastCases_castSucc]
    have hp_new_eq : p_new = ∑ u ∈ σ, r_σ • P u := by
      dsimp only [p_new]
      rw [hP'_eq, Fin.lastCases_last]
      dsimp only [ZHLoopMan3.starGeom, simpBarycenter, P, r_σ]
      simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    have hP'_subst : ∀ (c u : Fin W.n),
        P' (rimSubst W.n c u) = if u = c then p_new else P u := by
      intro c u
      unfold rimSubst
      by_cases huc : u = c
      · simp only [huc, ↓reduceIte]; rfl
      · simp only [huc, ↓reduceIte, hP'_cast]
    have hVolSlot1 : ∀ q₀ q₂ q₃ : R3,
        vol4 q₀ p_new q₂ q₃ = ∑ u ∈ σ, r_σ * vol4 q₀ (P u) q₂ q₃ := by
      intro q₀ q₂ q₃
      have hSub : p_new - q₀ = ∑ u ∈ σ, r_σ • (P u - q₀) := by
        calc p_new - q₀
            = (∑ u ∈ σ, r_σ • P u) - (1 : ℝ) • q₀ := by rw [hp_new_eq, one_smul]
          _ = (∑ u ∈ σ, r_σ • P u) - (∑ _u ∈ σ, r_σ) • q₀ := by rw [hr_sum]
          _ = (∑ u ∈ σ, r_σ • P u) - ∑ _u ∈ σ, r_σ • q₀ := by rw [Finset.sum_smul]
          _ = ∑ u ∈ σ, (r_σ • P u - r_σ • q₀) := (Finset.sum_sub_distrib _ _).symm
          _ = ∑ u ∈ σ, r_σ • (P u - q₀) := by
              refine Finset.sum_congr rfl fun u _ => (smul_sub r_σ (P u) q₀).symm
      dsimp only [vol4]
      rw [hSub, hDetSum1]
    have hBarySlot1 : ∀ (a b d c : Fin W.n),
        c ∈ σ →
        (∀ u ∈ σ, u = c ∨ u = a ∨ u = b ∨ u = d) →
        0 < vol4 (P a) (P c) (P b) (P d) →
        0 < vol4 (P a) p_new (P b) (P d) := by
      intro a b d c hc_σ hσ_cases hPos
      rw [hVolSlot1]
      have hSingle : ∑ u ∈ σ, r_σ * vol4 (P a) (P u) (P b) (P d) =
          r_σ * vol4 (P a) (P c) (P b) (P d) := by
        refine Finset.sum_eq_single_of_mem c hc_σ fun u hu_σ huc => ?_
        rcases hσ_cases u hu_σ with rfl | rfl | rfl | rfl
        · exact absurd rfl huc
        · rw [hVolZero _ _ _ _ (Or.inl rfl), mul_zero]
        · rw [hVolZero _ _ _ _ (Or.inr (Or.inl rfl)), mul_zero]
        · rw [hVolZero _ _ _ _ (Or.inr (Or.inr rfl)), mul_zero]
      rw [hSingle]
      exact mul_pos hr_pos hPos
    have hv'_cases : v' = Fin.last W.n ∨ ∃ u : Fin W.n, v' = Fin.castSucc u :=
      Fin.lastCases (Or.inl rfl) (fun u => Or.inr ⟨u, rfl⟩) v'
    change 0 < vol4 (P' t'.1) (P' t'.2.1) (P' t'.2.2.1) (P' t'.2.2.2)
    rw [hTetsEq, List.mem_flatMap] at ht'_mem
    rcases ht'_mem with ⟨t, ht_mem, ht'_emit⟩
    rcases hMemEmit t t' ht'_emit with ⟨_, rfl⟩ | ⟨hσ, c, hc_σ, rfl⟩
    · 
      rw [hTetMap] at hv'_t'
      have hv₀_t : v₀ ∈ tetFinset t := by
        rcases hv'_cases with hv'_eq | ⟨u, hv'_eq⟩
        · rw [hv'_eq] at hv'_t'
          exact absurd hv'_t' (hLastNotCast (tetFinset t))
        · have hv₀_eq : v₀ = u := by
            dsimp only [v₀]
            rw [hv'_eq, Fin.lastCases_castSucc]
            rfl
          rw [hv₀_eq]
          rw [hv'_eq] at hv'_t'
          exact (hCastMemCast (tetFinset t) u).mp hv'_t'
      simp only [rimMapTet, hP'_cast]
      exact (hStar v₀).1 t ht_mem hv₀_t
    · 
      rw [hTetMap] at hv'_t'
      have hv₀_t : v₀ ∈ tetFinset t := by
        rcases hv'_cases with hv'_eq | ⟨u, hv'_eq⟩
        · have hv₀_eq : v₀ = σ.min' hne := by
            dsimp only [v₀]
            rw [hv'_eq, Fin.lastCases_last]
          rw [hv₀_eq]
          exact hσ (Finset.min'_mem σ hne)
        · have hv₀_eq : v₀ = u := by
            dsimp only [v₀]
            rw [hv'_eq, Fin.lastCases_castSucc]
            rfl
          rw [hv₀_eq]
          rw [hv'_eq] at hv'_t'
          exact ((hCastMemSubst (tetFinset t) c u).mp hv'_t').2
      have hOldPos : 0 < vol4 (P t.1) (P t.2.1) (P t.2.2.1) (P t.2.2.2) :=
        (hStar v₀).1 t ht_mem hv₀_t
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hTupleDistOfCard4 t (hCard4 t ht_mem)
      have hσ_mem : ∀ u ∈ σ, u = t.1 ∨ u = t.2.1 ∨ u = t.2.2.1 ∨ u = t.2.2.2 := by
        intro u hu_σ
        have hu_t := hσ hu_σ
        simpa only [tetFinset, Finset.mem_insert, Finset.mem_singleton] using hu_t
      simp only [rimMapTet, hP'_subst]
      rcases hσ_mem c hc_σ with hc_eq | hc_eq | hc_eq | hc_eq
      · 
        rw [hc_eq]
        simp only [↓reduceIte, h01.symm, h02.symm, h03.symm]
        rw [hVolPerm0123]
        refine hBarySlot1 t.2.1 t.2.2.2 t.2.2.1 t.1 (hc_eq ▸ hc_σ) ?_ ?_
        · intro u hu_σ
          rcases hσ_mem u hu_σ with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))
        · rw [← hVolPerm0123]
          exact hOldPos
      · 
        rw [hc_eq]
        simp only [↓reduceIte, h01, h12.symm, h13.symm]
        refine hBarySlot1 t.1 t.2.2.1 t.2.2.2 t.2.1 (hc_eq ▸ hc_σ) ?_ hOldPos
        intro u hu_σ
        rcases hσ_mem u hu_σ with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · 
        rw [hc_eq]
        simp only [↓reduceIte, h02, h12, h23.symm]
        rw [hVolPerm123]
        refine hBarySlot1 t.1 t.2.2.2 t.2.1 t.2.2.1 (hc_eq ▸ hc_σ) ?_ ?_
        · intro u hu_σ
          rcases hσ_mem u hu_σ with h | h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
        · rw [← hVolPerm123]
          exact hOldPos
      · 
        rw [hc_eq]
        simp only [↓reduceIte, h03, h13, h23]
        rw [hVolPerm132]
        refine hBarySlot1 t.1 t.2.1 t.2.2.1 t.2.2.2 (hc_eq ▸ hc_σ) ?_ ?_
        · intro u hu_σ
          rcases hσ_mem u hu_σ with h | h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl h
        · rw [← hVolPerm132]
          exact hOldPos

  exact ⟨hL1, hL2, hL3, hL4, hL5, hL6_1⟩


theorem zh_rim_subdiv_carrier_bdry_and_inclusion : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (W : ZHLoopMan3 N_base) (tris_W : List (Finset (Fin W.n))) (σ : Finset (Fin W.n)),
      IsValidZHLoopMan3 M_carr M_bdry W →
      (∀ f : Finset (Fin W.n), f ∈ tris_W ↔ W.isBdryFace f) →
      (σ.card = 2 ∨ σ.card = 3) →
      (∃ f₀ ∈ tris_W, σ ⊆ f₀) →
      let W' := zhRimSubdivMan W σ
      let ι := rimSubdivIncl W.n σ
      let tris_W' := rimSubdivTris W.n tris_W σ
      (∀ v' : Fin W'.n, Set.InjOn (W'.starGeom v') (W'.closedStar v')) ∧
      (∀ f' : Finset (Fin W'.n), f'.card = 3 → W'.isSimplexOf f' →
        (W'.tets.filter (fun t => decide (f' ⊆ tetFinset t))).length = 1 ∨
        (W'.tets.filter (fun t => decide (f' ⊆ tetFinset t))).length = 2) ∧
      IsPreconnected W'.carrier ∧
      Set.MapsTo W'.baseMap W'.carrier M_carr ∧
      (∀ f' ∈ W'.oldBdry, W'.isBdryFace f' ∧ W'.baseMap '' (simplexCarrier W'.n f') ⊆ M_bdry) ∧
      IsZHSubmanifoldInclusion W' W ι ∧
      (∀ v : Fin W.n, ι (Pi.single (Fin.castSucc v) (1 : ℝ)) = Pi.single v (1 : ℝ)) ∧
      (∀ f' : Finset (Fin W'.n), f' ∈ tris_W' ↔ W'.isBdryFace f') ∧
      (∀ f' ∈ tris_W',
        (∃ f ∈ tris_W, ¬ (σ ⊆ f) ∧ f' = f.image Fin.castSucc ∧
          W'.baseMap '' (simplexCarrier W'.n f') ⊆ W.baseMap '' (simplexCarrier W.n f)) ∨
        (∃ f ∈ tris_W, ∃ c ∈ σ, σ ⊆ f ∧ f' = f.image (rimSubst W.n c) ∧
          W'.baseMap '' (simplexCarrier W'.n f') ⊆ W.baseMap '' (simplexCarrier W.n f))) :=
by
  intro N_base M_carr M_bdry W tris_W σ hValid hMem hCard _hInTri W' ι tris_W'
  rcases hValid with ⟨_, hNodupMap, hTetCard4, _, _, hStarW, hFaceCntW, _, _, hPreconnW, hMapsW, hOldBdryW⟩
  have hCardPos : 0 < σ.card := by omega
  have hne : σ.Nonempty := Finset.card_pos.mp hCardPos
  have hCardRPos : (0 : ℝ) < (σ.card : ℝ) := Nat.cast_pos.mpr hCardPos
  have hCardRNe : (σ.card : ℝ) ≠ 0 := ne_of_gt hCardRPos

  
  
  
  have hSubstInj : ∀ c : Fin W.n, Function.Injective (rimSubst W.n c) := by
    intro c u v huv
    by_cases hu : u = c <;> by_cases hv : v = c
    · exact hu.trans hv.symm
    · simp only [rimSubst, hu, hv, ↓reduceIte] at huv
      exact absurd huv.symm (Fin.castSucc_ne_last v)
    · simp only [rimSubst, hu, hv, ↓reduceIte] at huv
      exact absurd huv (Fin.castSucc_ne_last u)
    · simp only [rimSubst, hu, hv, ↓reduceIte] at huv
      exact Fin.castSucc_injective W.n huv

  have hTetMap : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
      (t : Fin n₁ × Fin n₁ × Fin n₁ × Fin n₁),
      tetFinset (rimMapTet φ t) = (tetFinset t).image φ := by
    intro n₁ n₂ φ t
    simp only [tetFinset, rimMapTet, Finset.image_insert, Finset.image_singleton]

  have hLastNotCast : ∀ s : Finset (Fin W.n), Fin.last W.n ∉ s.image Fin.castSucc := by
    intro s hmem
    rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
    exact Fin.castSucc_ne_last u hu

  have hCastMemCast : ∀ (s : Finset (Fin W.n)) (u : Fin W.n),
      Fin.castSucc u ∈ s.image Fin.castSucc ↔ u ∈ s := by
    intro s u
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
      exact (Fin.castSucc_injective W.n hvu) ▸ hv
    · exact Finset.mem_image_of_mem Fin.castSucc

  have hLastMemSubst : ∀ (s : Finset (Fin W.n)) (c : Fin W.n),
      Fin.last W.n ∈ s.image (rimSubst W.n c) ↔ c ∈ s := by
    intro s c
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, hu, h_eq⟩
      by_cases huc : u = c
      · exact huc ▸ hu
      · simp only [rimSubst, huc, ↓reduceIte] at h_eq
        exact absurd h_eq (Fin.castSucc_ne_last u)
    · intro hc
      exact Finset.mem_image.mpr ⟨c, hc, by simp [rimSubst]⟩

  have hCastMemSubst : ∀ (s : Finset (Fin W.n)) (c u : Fin W.n),
      Fin.castSucc u ∈ s.image (rimSubst W.n c) ↔ u ≠ c ∧ u ∈ s := by
    intro s c u
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨v, hv, h_eq⟩
      by_cases hvc : v = c
      · simp only [rimSubst, hvc, ↓reduceIte] at h_eq
        exact absurd h_eq.symm (Fin.castSucc_ne_last u)
      · simp only [rimSubst, hvc, ↓reduceIte] at h_eq
        have hvu : v = u := Fin.castSucc_injective W.n h_eq
        exact ⟨hvu ▸ hvc, hvu ▸ hv⟩
    · rintro ⟨huc, hu⟩
      exact Finset.mem_image.mpr ⟨u, hu, by simp [rimSubst, huc]⟩

  have hSubstEqInsert : ∀ (s : Finset (Fin W.n)) (c : Fin W.n), c ∈ s →
      s.image (rimSubst W.n c) = insert (Fin.last W.n) ((s \ {c}).image Fin.castSucc) := by
    intro s c hc
    ext x
    refine Fin.lastCases ?_ ?_ x
    · simp only [Finset.mem_insert_self, iff_true]
      exact (hLastMemSubst s c).mpr hc
    · intro u
      rw [hCastMemSubst, Finset.mem_insert]
      simp only [Fin.castSucc_ne_last u, false_or, hCastMemCast, Finset.mem_sdiff,
        Finset.mem_singleton]
      exact and_comm

  have hSdiffUnion : ∀ (s : Finset (Fin W.n)) (c : Fin W.n), c ∈ σ → σ ⊆ s →
      (s \ {c}) ∪ σ = s := by
    intro s c hc hσs
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (⟨hxs, _⟩ | hxσ)
      · exact hxs
      · exact hσs hxσ
    · intro hxs
      by_cases hxc : x = c
      · exact Or.inr (hxc ▸ hc)
      · exact Or.inl ⟨hxs, hxc⟩

  have hSortFilterLen : ∀ q : Fin W.n → Bool,
      ((σ.sort (· ≤ ·)).filter q).length = (σ.filter (fun c => q c = true)).card := by
    intro q
    have hnodup : ((σ.sort (· ≤ ·)).filter q).Nodup := (σ.sort_nodup (· ≤ ·)).filter q
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext c
    simp

  have hCastSubSubstIff : ∀ (s A : Finset (Fin W.n)) (c : Fin W.n),
      s.image Fin.castSucc ⊆ A.image (rimSubst W.n c) ↔ s ⊆ A ∧ c ∉ s := by
    intro s A c
    constructor
    · intro hsub
      refine ⟨fun u hu => ?_, fun hc_in => ?_⟩
      · exact ((hCastMemSubst A c u).mp (hsub (Finset.mem_image_of_mem Fin.castSucc hu))).2
      · exact ((hCastMemSubst A c c).mp (hsub (Finset.mem_image_of_mem Fin.castSucc hc_in))).1 rfl
    · rintro ⟨hsA, hc_not⟩ x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      exact (hCastMemSubst A c u).mpr ⟨fun huc => hc_not (huc ▸ hu), hsA hu⟩

  
  
  
  
  have hFormulaT1 : ∀ (f : Finset (Fin W.n)), f.card = 3 →
      ∀ (L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n)),
      (∀ t ∈ L, (tetFinset t).card = 4) →
      ((rimSubdivTets W.n L σ).filter
        (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length =
      if σ ⊆ f then 0 else (L.filter (fun t => decide (f ⊆ tetFinset t))).length := by
    intro f hf3 L
    induction L with
    | nil =>
      intro _
      simp only [rimSubdivTets, List.flatMap_nil, List.filter_nil, List.length_nil]
      split_ifs <;> rfl
    | cons t ts ih =>
      intro hL4
      have ht4 : (tetFinset t).card = 4 := hL4 t List.mem_cons_self
      have hts4 : ∀ t₁ ∈ ts, (tetFinset t₁).card = 4 :=
        fun t₁ ht₁ => hL4 t₁ (List.mem_cons_of_mem _ ht₁)
      have hrec := ih hts4
      simp only [rimSubdivTets, List.flatMap_cons, List.filter_append, List.length_append]
      by_cases hσt : σ ⊆ tetFinset t
      · simp only [hσt, ↓reduceIte, List.filter_map, List.length_map]
        have hHeadEq :
            ((σ.sort (· ≤ ·)).filter
              ((fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t')) ∘
                fun c => rimMapTet (rimSubst W.n c) t)).length =
            (σ.filter (fun c => f ⊆ tetFinset t ∧ c ∉ f)).card := by
          rw [hSortFilterLen]
          congr 1
          ext c
          simp only [Finset.mem_filter, Function.comp_apply, hTetMap, decide_eq_true_eq,
            hCastSubSubstIff]
        rw [hHeadEq]
        change _ + ((rimSubdivTets W.n ts σ).filter
          (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length = _
        rw [hrec]
        by_cases hft : f ⊆ tetFinset t
        · have hFiltSdiff : σ.filter (fun c => f ⊆ tetFinset t ∧ c ∉ f) = σ \ f := by
            ext c
            simp [Finset.mem_filter, Finset.mem_sdiff, hft]
          rw [hFiltSdiff]
          by_cases hσf : σ ⊆ f
          · simp only [hσf, ↓reduceIte, Finset.sdiff_eq_empty_iff_subset.mpr hσf,
              Finset.card_empty]
          · simp only [hσf, ↓reduceIte, List.filter_cons, decide_eq_true hft, List.length_cons]
            obtain ⟨x, hxσ, hxf⟩ := Finset.not_subset.mp hσf
            have hpos : 0 < (σ \ f).card :=
              Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxσ, hxf⟩⟩
            have hsub_sdiff : σ \ f ⊆ tetFinset t \ f :=
              Finset.sdiff_subset_sdiff hσt Finset.Subset.rfl
            have hcard_tf : (tetFinset t \ f).card + f.card = (tetFinset t).card :=
              Finset.card_sdiff_add_card_eq_card hft
            have hle : (σ \ f).card ≤ (tetFinset t \ f).card := Finset.card_le_card hsub_sdiff
            omega
        · have hFiltEmpty : σ.filter (fun c => f ⊆ tetFinset t ∧ c ∉ f) = ∅ := by
            ext c
            simp [hft]
          rw [hFiltEmpty, Finset.card_empty, Nat.zero_add]
          by_cases hσf : σ ⊆ f
          · simp [hσf]
          · simp [hσf, hft]
      · simp only [hσt, ↓reduceIte, List.filter_cons, List.filter_nil]
        have hSubIff : f.image Fin.castSucc ⊆ tetFinset (rimMapTet Fin.castSucc t) ↔
            f ⊆ tetFinset t := by
          rw [hTetMap]
          exact Finset.image_subset_image_iff (Fin.castSucc_injective W.n)
        change (if decide (f.image Fin.castSucc ⊆ tetFinset (rimMapTet Fin.castSucc t))
          then [rimMapTet Fin.castSucc t] else []).length +
          ((rimSubdivTets W.n ts σ).filter
            (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length = _
        rw [hrec]
        by_cases hσf : σ ⊆ f
        · have hnot_ft : ¬ (f ⊆ tetFinset t) := fun hft => hσt (hσf.trans hft)
          have hnot_img : ¬ (f.image Fin.castSucc ⊆ tetFinset (rimMapTet Fin.castSucc t)) :=
            fun himg => hnot_ft (hSubIff.mp himg)
          simp [hσf, hnot_img]
        · by_cases hft : f ⊆ tetFinset t
          · have himg : f.image Fin.castSucc ⊆ tetFinset (rimMapTet Fin.castSucc t) :=
              hSubIff.mpr hft
            simp [hσf, himg, hft]
            omega
          · have himg : ¬ (f.image Fin.castSucc ⊆ tetFinset (rimMapTet Fin.castSucc t)) :=
              fun h => hft (hSubIff.mp h)
            simp [hσf, hft, himg]

  have hFormulaT2 : ∀ (g : Finset (Fin W.n))
      (L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n)),
      ((rimSubdivTets W.n L σ).filter
        (fun t' => decide (insert (Fin.last W.n) (g.image Fin.castSucc) ⊆ tetFinset t'))).length =
      (σ \ g).card * (L.filter (fun t => decide (σ ∪ g ⊆ tetFinset t))).length := by
    intro g L
    induction L with
    | nil =>
      simp [rimSubdivTets]
    | cons t ts ih =>
      simp only [rimSubdivTets, List.flatMap_cons, List.filter_append, List.length_append]
      change _ + ((rimSubdivTets W.n ts σ).filter
        (fun t' => decide (insert (Fin.last W.n) (g.image Fin.castSucc) ⊆ tetFinset t'))).length = _
      rw [ih]
      by_cases hσt : σ ⊆ tetFinset t
      · simp only [hσt, ↓reduceIte, List.filter_map, List.length_map]
        have hHeadEq :
            ((σ.sort (· ≤ ·)).filter
              ((fun t' => decide (insert (Fin.last W.n) (g.image Fin.castSucc) ⊆ tetFinset t')) ∘
                fun c => rimMapTet (rimSubst W.n c) t)).length =
            (σ.filter (fun c => g ⊆ tetFinset t ∧ c ∉ g)).card := by
          rw [hSortFilterLen]
          congr 1
          ext c
          simp only [Finset.mem_filter, Function.comp_apply, hTetMap, decide_eq_true_eq,
            Finset.insert_subset_iff, hLastMemSubst, hCastSubSubstIff]
          constructor
          · rintro ⟨hcσ, _, hgt, hcg⟩
            exact ⟨hcσ, hgt, hcg⟩
          · rintro ⟨hcσ, hgt, hcg⟩
            exact ⟨hcσ, hσt hcσ, hgt, hcg⟩
        rw [hHeadEq]
        by_cases hgt : g ⊆ tetFinset t
        · have hUnionSub : σ ∪ g ⊆ tetFinset t := Finset.union_subset hσt hgt
          have hFiltSdiff : σ.filter (fun c => g ⊆ tetFinset t ∧ c ∉ g) = σ \ g := by
            ext c
            simp [Finset.mem_filter, Finset.mem_sdiff, hgt]
          rw [hFiltSdiff]
          simp only [List.filter_cons, decide_eq_true hUnionSub, ↓reduceIte, List.length_cons]
          ring
        · have hNotUnion : ¬ (σ ∪ g ⊆ tetFinset t) :=
            fun hu => hgt (Finset.subset_union_right.trans hu)
          have hFiltEmpty : σ.filter (fun c => g ⊆ tetFinset t ∧ c ∉ g) = ∅ := by
            ext c
            simp [hgt]
          rw [hFiltEmpty, Finset.card_empty, Nat.zero_add]
          simp [hNotUnion]
      · have hNotIns :
            ¬ (insert (Fin.last W.n) (g.image Fin.castSucc) ⊆
                tetFinset (rimMapTet Fin.castSucc t)) := by
          rw [hTetMap, Finset.insert_subset_iff]
          exact fun h => hLastNotCast (tetFinset t) h.1
        have hNotUnion : ¬ (σ ∪ g ⊆ tetFinset t) :=
          fun hu => hσt (Finset.subset_union_left.trans hu)
        simp [hσt, hNotIns, hNotUnion]

  have hUnionCardEq : ∀ g : Finset (Fin W.n), (σ ∪ g).card = (σ \ g).card + g.card := by
    intro g
    rw [← Finset.sdiff_union_self_eq_union]
    exact Finset.card_union_of_disjoint Finset.sdiff_disjoint

  have hCard4UniqueCnt : ∀ (Q : Finset (Fin W.n)), Q.card = 4 →
      ∀ (L : List (Fin W.n × Fin W.n × Fin W.n × Fin W.n)),
      (L.map tetFinset).Nodup →
      (∀ t ∈ L, (tetFinset t).card = 4) →
      (∃ t₀ ∈ L, Q ⊆ tetFinset t₀) →
      (L.filter (fun t => decide (Q ⊆ tetFinset t))).length = 1 := by
    intro Q hQ4 L
    induction L with
    | nil =>
      rintro _ _ ⟨t₀, ht₀, _⟩
      nomatch ht₀
    | cons b bs ih =>
      rintro hNodup hCards ⟨t₀, ht₀, hQt₀⟩
      rcases List.nodup_cons.mp hNodup with ⟨hb_not_map, hbs_nodup⟩
      have hbs_cards : ∀ t ∈ bs, (tetFinset t).card = 4 :=
        fun t ht => hCards t (List.mem_cons_of_mem _ ht)
      by_cases hQb : Q ⊆ tetFinset b
      · have hb_eq : tetFinset b = Q :=
          (Finset.eq_of_subset_of_card_le hQb (by rw [hCards b List.mem_cons_self, hQ4])).symm
        have hTailNil : bs.filter (fun t => decide (Q ⊆ tetFinset t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro t' ht' hdec
          have hQt' : Q ⊆ tetFinset t' := of_decide_eq_true hdec
          have ht'_eq : tetFinset t' = Q :=
            (Finset.eq_of_subset_of_card_le hQt' (by rw [hbs_cards t' ht', hQ4])).symm
          exact hb_not_map (hb_eq.trans ht'_eq.symm ▸ List.mem_map_of_mem ht')
        simp [hQb, hTailNil]
      · have ht₀_bs : t₀ ∈ bs := by
          rcases List.mem_cons.mp ht₀ with rfl | hmem
          · exact absurd hQt₀ hQb
          · exact hmem
        simp only [List.filter_cons, decide_eq_false hQb]
        exact ih hbs_nodup hbs_cards ⟨t₀, ht₀_bs, hQt₀⟩

  have hFace3Split : ∀ f' : Finset (Fin (W.n + 1)), f'.card = 3 →
      (∃ f : Finset (Fin W.n), f.card = 3 ∧ f' = f.image Fin.castSucc) ∨
      (∃ g : Finset (Fin W.n), g.card = 2 ∧
        f' = insert (Fin.last W.n) (g.image Fin.castSucc)) := by
    intro f' hf'3
    let S₀ : Finset (Fin W.n) := Finset.univ.filter (fun u => Fin.castSucc u ∈ f')
    have hS₀_card_img : (S₀.image Fin.castSucc).card = S₀.card :=
      Finset.card_image_of_injective S₀ (Fin.castSucc_injective W.n)
    by_cases hlast : Fin.last W.n ∈ f'
    · right
      have hf'_eq : f' = insert (Fin.last W.n) (S₀.image Fin.castSucc) := by
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [hlast]
        · intro u
          simp only [Finset.mem_insert, Fin.castSucc_ne_last u, false_or, hCastMemCast, S₀,
            Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard_ins : f'.card = S₀.card + 1 := by
        rw [hf'_eq, Finset.card_insert_of_notMem (hLastNotCast S₀), hS₀_card_img]
      exact ⟨S₀, by omega, hf'_eq⟩
    · left
      have hf'_eq : f' = S₀.image Fin.castSucc := by
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [hlast, hLastNotCast S₀]
        · intro u
          simp only [hCastMemCast, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      have hS₀_3 : S₀.card = 3 := by
        rw [← hS₀_card_img, ← hf'_eq]
        exact hf'3
      exact ⟨S₀, hS₀_3, hf'_eq⟩

  have hPosFilterEx : ∀ {n₀ : ℕ} (L : List (Fin n₀ × Fin n₀ × Fin n₀ × Fin n₀))
      (Q : Finset (Fin n₀)),
      0 < (L.filter (fun t => decide (Q ⊆ tetFinset t))).length →
      ∃ tw ∈ L, Q ⊆ tetFinset tw := by
    intro n₀ L Q hpos
    cases hfilt : L.filter (fun t => decide (Q ⊆ tetFinset t)) with
    | nil =>
      simp [hfilt] at hpos
    | cons tw rest =>
      have hmem : tw ∈ L.filter (fun t => decide (Q ⊆ tetFinset t)) := by
        rw [hfilt]; exact List.mem_cons_self
      rcases List.mem_filter.mp hmem with ⟨htw, hdec⟩
      exact ⟨tw, htw, of_decide_eq_true hdec⟩

  
  have hL7 : ∀ f' : Finset (Fin W'.n), f'.card = 3 → W'.isSimplexOf f' →
      (W'.tets.filter (fun t => decide (f' ⊆ tetFinset t))).length = 1 ∨
      (W'.tets.filter (fun t => decide (f' ⊆ tetFinset t))).length = 2 := by
    rintro f' hf'3 ⟨_, t', ht', hf'_sub⟩
    have hPos' : 0 < (W'.tets.filter (fun t => decide (f' ⊆ tetFinset t))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨ht', decide_eq_true hf'_sub⟩)
    rcases hFace3Split f' hf'3 with ⟨f, hf3, rfl⟩ | ⟨g, hg2, rfl⟩
    · have hEqCnt := hFormulaT1 f hf3 W.tets hTetCard4
      change ((W'.tets.filter (fun t => decide (f.image Fin.castSucc ⊆ tetFinset t))).length = _)
        at hEqCnt
      by_cases hσf : σ ⊆ f
      · simp only [hσf, ↓reduceIte] at hEqCnt
        rw [hEqCnt] at hPos'
        omega
      · simp only [hσf, ↓reduceIte] at hEqCnt
        rw [hEqCnt] at hPos' ⊢
        obtain ⟨tw, htw, hf_tw⟩ := hPosFilterEx W.tets f hPos'
        have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
        exact hFaceCntW f hf3 ⟨hf_ne, tw, htw, hf_tw⟩
    · have hEqCnt := hFormulaT2 g W.tets
      change ((W'.tets.filter
        (fun t => decide (insert (Fin.last W.n) (g.image Fin.castSucc) ⊆ tetFinset t))).length = _)
        at hEqCnt
      rw [hEqCnt] at hPos' ⊢
      have hSdiffPos : 0 < (σ \ g).card := by
        by_contra h0
        have hzero : (σ \ g).card = 0 := by omega
        rw [hzero, Nat.zero_mul] at hPos'
        omega
      have hCntWPos : 0 < (W.tets.filter (fun t => decide (σ ∪ g ⊆ tetFinset t))).length := by
        by_contra h0
        have hzero : (W.tets.filter (fun t => decide (σ ∪ g ⊆ tetFinset t))).length = 0 := by omega
        rw [hzero, Nat.mul_zero] at hPos'
        omega
      obtain ⟨tw, htw, hug_tw⟩ := hPosFilterEx W.tets (σ ∪ g) hCntWPos
      have hCardUG_le : (σ ∪ g).card ≤ 4 := by
        rw [← hTetCard4 tw htw]
        exact Finset.card_le_card hug_tw
      have hCardUG_eq : (σ ∪ g).card = (σ \ g).card + 2 := by
        rw [hUnionCardEq g, hg2]
      have hSdiffCases : (σ \ g).card = 1 ∨ (σ \ g).card = 2 := by omega
      rcases hSdiffCases with hsd1 | hsd2
      · have hug3 : (σ ∪ g).card = 3 := by omega
        have hug_ne : (σ ∪ g).Nonempty := Finset.card_pos.mp (by omega)
        rw [hsd1, Nat.one_mul]
        exact hFaceCntW (σ ∪ g) hug3 ⟨hug_ne, tw, htw, hug_tw⟩
      · have hug4 : (σ ∪ g).card = 4 := by omega
        have hCnt1 : (W.tets.filter (fun t => decide (σ ∪ g ⊆ tetFinset t))).length = 1 :=
          hCard4UniqueCnt (σ ∪ g) hug4 W.tets hNodupMap hTetCard4 ⟨tw, htw, hug_tw⟩
        rw [hsd2, hCnt1]
        exact Or.inr rfl

  
  have hBdryIff : ∀ f' : Finset (Fin W'.n),
      W'.isBdryFace f' ↔
        (∃ f : Finset (Fin W.n), W.isBdryFace f ∧ ¬ (σ ⊆ f) ∧ f' = f.image Fin.castSucc) ∨
        (∃ f : Finset (Fin W.n), ∃ c ∈ σ, W.isBdryFace f ∧ σ ⊆ f ∧
          f' = f.image (rimSubst W.n c)) := by
    intro f'
    constructor
    · rintro ⟨hf'3, hcnt1⟩
      rcases hFace3Split f' hf'3 with ⟨f, hf3, rfl⟩ | ⟨g, hg2, rfl⟩
      · have hEqCnt := hFormulaT1 f hf3 W.tets hTetCard4
        change (W'.tets.filter (fun t => decide (f.image Fin.castSucc ⊆ tetFinset t))).length = _
          at hEqCnt
        by_cases hσf : σ ⊆ f
        · rw [hcnt1] at hEqCnt
          simp [hσf] at hEqCnt
        · simp only [hσf, ↓reduceIte] at hEqCnt
          exact Or.inl ⟨f, ⟨hf3, hEqCnt.symm.trans hcnt1⟩, hσf, rfl⟩
      · have hEqCnt := hFormulaT2 g W.tets
        change (W'.tets.filter
          (fun t => decide (insert (Fin.last W.n) (g.image Fin.castSucc) ⊆ tetFinset t))).length = _
          at hEqCnt
        rcases mul_eq_one.mp (hEqCnt.symm.trans hcnt1) with ⟨hsd1, hcntW1⟩
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hsd1
        have hc_mem_sd : c ∈ σ \ g := by rw [hc_eq]; exact Finset.mem_singleton_self c
        rcases Finset.mem_sdiff.mp hc_mem_sd with ⟨hc_σ, hc_not_g⟩
        let f : Finset (Fin W.n) := σ ∪ g
        have hf3 : f.card = 3 := by
          dsimp only [f]
          rw [hUnionCardEq g, hsd1, hg2]
        have hf_sdiff_c : f \ {c} = g := by
          ext x
          simp only [f, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨hx_σ | hx_g, hxc⟩
            · by_contra hx_ng
              have hx_sd : x ∈ σ \ g := Finset.mem_sdiff.mpr ⟨hx_σ, hx_ng⟩
              rw [hc_eq, Finset.mem_singleton] at hx_sd
              exact hxc hx_sd
            · exact hx_g
          · intro hx_g
            exact ⟨Or.inr hx_g, fun hxc => hc_not_g (hxc ▸ hx_g)⟩
        have hc_f : c ∈ f := Finset.mem_union_left g hc_σ
        have hImgEq : insert (Fin.last W.n) (g.image Fin.castSucc) = f.image (rimSubst W.n c) := by
          rw [hSubstEqInsert f c hc_f, hf_sdiff_c]
        exact Or.inr ⟨f, c, hc_σ, ⟨hf3, hcntW1⟩, Finset.subset_union_left, hImgEq⟩
    · rintro (⟨f, ⟨hf3, hcntW1⟩, hnot_σf, rfl⟩ | ⟨f, c, hc_σ, ⟨hf3, hcntW1⟩, hσf, rfl⟩)
      · refine ⟨?_, ?_⟩
        · rw [Finset.card_image_of_injective f (Fin.castSucc_injective W.n)]
          exact hf3
        · have hEqCnt := hFormulaT1 f hf3 W.tets hTetCard4
          simp only [hnot_σf, ↓reduceIte] at hEqCnt
          exact hEqCnt.trans hcntW1
      · refine ⟨?_, ?_⟩
        · rw [Finset.card_image_of_injective f (hSubstInj c)]
          exact hf3
        · have hc_f : c ∈ f := hσf hc_σ
          rw [hSubstEqInsert f c hc_f]
          have hEqCnt := hFormulaT2 (f \ {c}) W.tets
          have hUnionF : σ ∪ (f \ {c}) = f := by
            rw [Finset.union_comm]
            exact hSdiffUnion f c hc_σ hσf
          have hSdiffSing : σ \ (f \ {c}) = {c} := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_singleton, not_and, Classical.not_not]
            constructor
            · rintro ⟨hxσ, himp⟩
              exact himp (hσf hxσ)
            · rintro rfl
              exact ⟨hc_σ, fun _ => rfl⟩
          change ((rimSubdivTets W.n W.tets σ).filter
            (fun t => decide (insert (Fin.last W.n) ((f \ {c}).image Fin.castSucc) ⊆ tetFinset t))).length = 1
          rw [hEqCnt, hUnionF, hSdiffSing, Finset.card_singleton, Nat.one_mul]
          exact hcntW1

  
  have hMem' : ∀ f' : Finset (Fin W'.n), f' ∈ tris_W' ↔ W'.isBdryFace f' := by
    intro f'
    rw [hBdryIff]
    dsimp only [tris_W', rimSubdivTris]
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨f, hf_in, hf'_mem⟩
      have hf_bdry : W.isBdryFace f := (hMem f).mp hf_in
      by_cases hσf : σ ⊆ f
      · simp only [hσf, ↓reduceIte, List.mem_map] at hf'_mem
        rcases hf'_mem with ⟨c, hc_sort, rfl⟩
        exact Or.inr ⟨f, c, (Finset.mem_sort (· ≤ ·)).mp hc_sort, hf_bdry, hσf, rfl⟩
      · simp only [hσf, ↓reduceIte, List.mem_singleton] at hf'_mem
        exact Or.inl ⟨f, hf_bdry, hσf, hf'_mem⟩
    · rintro (⟨f, hf_bdry, hnot_σf, rfl⟩ | ⟨f, c, hc_σ, hf_bdry, hσf, rfl⟩)
      · exact ⟨f, (hMem f).mpr hf_bdry, by simp [hnot_σf]⟩
      · refine ⟨f, (hMem f).mpr hf_bdry, ?_⟩
        simp only [hσf, ↓reduceIte, List.mem_map]
        exact ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc_σ, rfl⟩

  
  have hOldInvCast : ∀ f : Finset (Fin W.n), ¬ (σ ⊆ f) →
      f.image Fin.castSucc ∈ W'.oldBdry → f ∈ W.oldBdry := by
    intro f _hnot hmem
    change f.image Fin.castSucc ∈ rimSubdivTris W.n W.oldBdry σ at hmem
    rw [rimSubdivTris, List.mem_flatMap] at hmem
    rcases hmem with ⟨g, hg_old, hg_emit⟩
    by_cases hσg : σ ⊆ g
    · simp only [hσg, ↓reduceIte, List.mem_map] at hg_emit
      rcases hg_emit with ⟨c', hc'_sort, hEq⟩
      have hc'_g : c' ∈ g := hσg ((Finset.mem_sort (· ≤ ·)).mp hc'_sort)
      have hlast_in : Fin.last W.n ∈ g.image (rimSubst W.n c') := (hLastMemSubst g c').mpr hc'_g
      rw [hEq] at hlast_in
      exact absurd hlast_in (hLastNotCast f)
    · simp only [hσg, ↓reduceIte, List.mem_singleton] at hg_emit
      have hfg : f = g := Finset.image_injective (Fin.castSucc_injective W.n) hg_emit
      exact hfg ▸ hg_old

  have hOldInvSubst : ∀ (f : Finset (Fin W.n)) (c : Fin W.n), c ∈ σ → σ ⊆ f →
      f.image (rimSubst W.n c) ∈ W'.oldBdry → f ∈ W.oldBdry := by
    intro f c hc_σ hσf hmem
    change f.image (rimSubst W.n c) ∈ rimSubdivTris W.n W.oldBdry σ at hmem
    rw [rimSubdivTris, List.mem_flatMap] at hmem
    rcases hmem with ⟨g, hg_old, hg_emit⟩
    by_cases hσg : σ ⊆ g
    · simp only [hσg, ↓reduceIte, List.mem_map] at hg_emit
      rcases hg_emit with ⟨c', hc'_sort, hEq⟩
      have hc'_σ : c' ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc'_sort
      have hSdiffEq : f \ {c} = g \ {c'} := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        rw [and_comm (a := u ∈ f), ← hCastMemSubst f c u, ← hEq, hCastMemSubst g c' u, and_comm]
      have hfg : f = g := by
        rw [← hSdiffUnion f c hc_σ hσf, hSdiffEq, hSdiffUnion g c' hc'_σ hσg]
      exact hfg ▸ hg_old
    · simp only [hσg, ↓reduceIte, List.mem_singleton] at hg_emit
      have hlast_in : Fin.last W.n ∈ f.image (rimSubst W.n c) :=
        (hLastMemSubst f c).mpr (hσf hc_σ)
      rw [hg_emit] at hlast_in
      exact absurd hlast_in (hLastNotCast g)

  
  
  
  
  
  have hSingle : ∀ v : Fin W.n, ι (Pi.single (Fin.castSucc v) (1 : ℝ)) = Pi.single v (1 : ℝ) := by
    intro v
    ext i
    dsimp only [ι, rimSubdivIncl, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last v).symm, zero_mul, add_zero]
    by_cases hiv : i = v
    · subst hiv
      simp
    · have hne_cs : Fin.castSucc i ≠ Fin.castSucc v :=
        fun h => hiv (Fin.castSucc_injective W.n h)
      rw [Pi.single_eq_of_ne hne_cs, Pi.single_eq_of_ne hiv]

  have hBaryNonneg : ∀ i : Fin W.n, 0 ≤ simpBarycenter W.n σ i := by
    intro i
    dsimp only [simpBarycenter]
    split_ifs
    · exact div_nonneg zero_le_one (le_of_lt hCardRPos)
    · exact le_rfl

  have hBarySum : ∑ i : Fin W.n, simpBarycenter W.n σ i = 1 := by
    simp only [simpBarycenter, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one_div_cancel hCardRNe]

  have hInclSum : ∀ w : Fin (W.n + 1) → ℝ,
      ∑ i : Fin W.n, ι w i = ∑ k : Fin (W.n + 1), w k := by
    intro w
    change ∑ i : Fin W.n, (w (Fin.castSucc i) + w (Fin.last W.n) * simpBarycenter W.n σ i) = _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hBarySum, mul_one, ← Fin.sum_univ_castSucc]

  have hBaseEq : ∀ w : Fin W'.n → ℝ, W.baseMap (ι w) = W'.baseMap w := by
    intro w
    dsimp only [ZHLoopMan3.baseMap]
    change ∑ i : Fin W.n, (w (Fin.castSucc i) + w (Fin.last W.n) * simpBarycenter W.n σ i) •
        W.baseVert i =
      ∑ k : Fin (W.n + 1), w k •
        (Fin.lastCases (W.baseMap (simpBarycenter W.n σ)) W.baseVert k)
    simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, ZHLoopMan3.baseMap]

  have hSimpCast : ∀ s : Finset (Fin W.n),
      ι '' (simplexCarrier W'.n (s.image Fin.castSucc)) ⊆ simplexCarrier W.n s := by
    rintro s _ ⟨w, ⟨hw_nn, hw_sum, hw_zero⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (hw_nn (Fin.castSucc i)) (mul_nonneg (hw_nn (Fin.last W.n)) (hBaryNonneg i))
    · rw [hInclSum w]
      exact hw_sum
    · intro i his
      have hw_last : w (Fin.last W.n) = 0 := hw_zero (Fin.last W.n) (hLastNotCast s)
      have hw_cs : w (Fin.castSucc i) = 0 :=
        hw_zero (Fin.castSucc i) (fun h => his ((hCastMemCast s i).mp h))
      change w (Fin.castSucc i) + w (Fin.last W.n) * simpBarycenter W.n σ i = 0
      rw [hw_cs, hw_last, zero_mul, add_zero]

  have hSimpSubst : ∀ (s : Finset (Fin W.n)) (c : Fin W.n), σ ⊆ s →
      ι '' (simplexCarrier W'.n (s.image (rimSubst W.n c))) ⊆ simplexCarrier W.n s := by
    rintro s c hσs _ ⟨w, ⟨hw_nn, hw_sum, hw_zero⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (hw_nn (Fin.castSucc i)) (mul_nonneg (hw_nn (Fin.last W.n)) (hBaryNonneg i))
    · rw [hInclSum w]
      exact hw_sum
    · intro i his
      have hi_not_σ : i ∉ σ := fun hiσ => his (hσs hiσ)
      have hw_cs : w (Fin.castSucc i) = 0 :=
        hw_zero (Fin.castSucc i) (fun h => his ((hCastMemSubst s c i).mp h).2)
      change w (Fin.castSucc i) + w (Fin.last W.n) * simpBarycenter W.n σ i = 0
      simp [hw_cs, simpBarycenter, hi_not_σ]

  have hS4 : ∀ t' ∈ W'.tets, ∃ t ∈ W.tets,
      ι '' (simplexCarrier W'.n (tetFinset t')) ⊆ simplexCarrier W.n (tetFinset t) := by
    intro t' ht'
    change t' ∈ rimSubdivTets W.n W.tets σ at ht'
    rw [rimSubdivTets, List.mem_flatMap] at ht'
    rcases ht' with ⟨t, ht_in, ht'_emit⟩
    by_cases hσt : σ ⊆ tetFinset t
    · simp only [hσt, ↓reduceIte, List.mem_map] at ht'_emit
      rcases ht'_emit with ⟨c, _, rfl⟩
      refine ⟨t, ht_in, ?_⟩
      rw [hTetMap]
      exact hSimpSubst (tetFinset t) c hσt
    · simp only [hσt, ↓reduceIte, List.mem_singleton] at ht'_emit
      subst ht'_emit
      refine ⟨t, ht_in, ?_⟩
      rw [hTetMap]
      exact hSimpCast (tetFinset t)

  have hS1 : Set.MapsTo ι W'.carrier W.carrier := by
    rintro w ⟨t', ht', hw⟩
    obtain ⟨t, ht, hsub⟩ := hS4 t' ht'
    exact ⟨t, ht, hsub (Set.mem_image_of_mem ι hw)⟩

  have hL11 : Set.MapsTo W'.baseMap W'.carrier M_carr := by
    intro w hw
    rw [← hBaseEq w]
    exact hMapsW (hS1 hw)

  
  let ψ : (Fin W.n → ℝ) → (Fin (W.n + 1) → ℝ) := fun z =>
    Fin.lastCases ((σ.card : ℝ) * σ.inf' hne z)
      (fun i => z i - if i ∈ σ then σ.inf' hne z else 0)

  have hRightInv : ∀ z : Fin W.n → ℝ, ι (ψ z) = z := by
    intro z
    ext i
    change ψ z (Fin.castSucc i) + ψ z (Fin.last W.n) * simpBarycenter W.n σ i = z i
    simp only [ψ, Fin.lastCases_castSucc, Fin.lastCases_last, simpBarycenter]
    by_cases hi : i ∈ σ
    · simp only [hi, ↓reduceIte]
      calc (z i - σ.inf' hne z) + ((σ.card : ℝ) * σ.inf' hne z) * (1 / (σ.card : ℝ))
          = (z i - σ.inf' hne z) + σ.inf' hne z * ((σ.card : ℝ) * (1 / (σ.card : ℝ))) := by ring
        _ = (z i - σ.inf' hne z) + σ.inf' hne z * 1 := by rw [mul_one_div_cancel hCardRNe]
        _ = z i := by ring
    · simp [hi]

  have hNoFullSigma : ∀ t' ∈ W'.tets, ¬ (σ.image Fin.castSucc ⊆ tetFinset t') := by
    intro t' ht' hsub
    change t' ∈ rimSubdivTets W.n W.tets σ at ht'
    rw [rimSubdivTets, List.mem_flatMap] at ht'
    rcases ht' with ⟨t, _, ht'_emit⟩
    by_cases hσt : σ ⊆ tetFinset t
    · simp only [hσt, ↓reduceIte, List.mem_map] at ht'_emit
      rcases ht'_emit with ⟨c, hc_sort, rfl⟩
      have hc_σ : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc_sort
      rw [hTetMap] at hsub
      have hcs : Fin.castSucc c ∈ (tetFinset t).image (rimSubst W.n c) :=
        hsub (Finset.mem_image_of_mem Fin.castSucc hc_σ)
      exact ((hCastMemSubst (tetFinset t) c c).mp hcs).1 rfl
    · simp only [hσt, ↓reduceIte, List.mem_singleton] at ht'_emit
      subst ht'_emit
      rw [hTetMap, Finset.image_subset_image_iff (Fin.castSucc_injective W.n)] at hsub
      exact hσt hsub

  have hLeftInv : ∀ w ∈ W'.carrier, ψ (ι w) = w := by
    rintro w ⟨t', ht', hw_nn, _, hw_zero⟩
    obtain ⟨x, hx_img, hx_not⟩ := Finset.not_subset.mp (hNoFullSigma t' ht')
    rcases Finset.mem_image.mp hx_img with ⟨c₀, hc₀_σ, rfl⟩
    have hw_c₀ : w (Fin.castSucc c₀) = 0 := hw_zero (Fin.castSucc c₀) hx_not
    have hInfEq : σ.inf' hne (ι w) = w (Fin.last W.n) * (1 / (σ.card : ℝ)) := by
      refine le_antisymm ?_ ?_
      · calc σ.inf' hne (ι w)
            ≤ ι w c₀ := Finset.inf'_le (ι w) hc₀_σ
          _ = w (Fin.castSucc c₀) + w (Fin.last W.n) * simpBarycenter W.n σ c₀ := rfl
          _ = w (Fin.last W.n) * (1 / (σ.card : ℝ)) := by
              simp [hw_c₀, simpBarycenter, hc₀_σ]
      · refine Finset.le_inf' hne (ι w) (fun u hu_σ => ?_)
        have hu_nn : 0 ≤ w (Fin.castSucc u) := hw_nn (Fin.castSucc u)
        change w (Fin.last W.n) * (1 / (σ.card : ℝ)) ≤
          w (Fin.castSucc u) + w (Fin.last W.n) * simpBarycenter W.n σ u
        simp only [simpBarycenter, hu_σ, ↓reduceIte]
        linarith
    ext k
    refine Fin.lastCases ?_ ?_ k
    · simp only [ψ, Fin.lastCases_last, hInfEq]
      calc (σ.card : ℝ) * (w (Fin.last W.n) * (1 / (σ.card : ℝ)))
          = w (Fin.last W.n) * ((σ.card : ℝ) * (1 / (σ.card : ℝ))) := by ring
        _ = w (Fin.last W.n) * 1 := by rw [mul_one_div_cancel hCardRNe]
        _ = w (Fin.last W.n) := mul_one _
    · intro i
      simp only [ψ, Fin.lastCases_castSucc, hInfEq]
      change (w (Fin.castSucc i) + w (Fin.last W.n) * simpBarycenter W.n σ i) -
        (if i ∈ σ then w (Fin.last W.n) * (1 / (σ.card : ℝ)) else 0) = w (Fin.castSucc i)
      by_cases hi : i ∈ σ <;> simp [simpBarycenter, hi]

  have hS2 : Set.InjOn ι W'.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rw [← hLeftInv w₁ hw₁, ← hLeftInv w₂ hw₂, hEq]

  have hPsiSimplex : ∀ (s : Finset (Fin W.n)) (z : Fin W.n → ℝ),
      z ∈ simplexCarrier W.n s →
      (¬ (σ ⊆ s) → ψ z ∈ simplexCarrier (W.n + 1) (s.image Fin.castSucc)) ∧
      (σ ⊆ s → ∃ c ∈ σ, ψ z ∈ simplexCarrier (W.n + 1) (s.image (rimSubst W.n c))) := by
    rintro s z ⟨hz_nn, hz_sum, hz_zero⟩
    have hm_nn : 0 ≤ σ.inf' hne z := Finset.le_inf' hne z (fun u _ => hz_nn u)
    have hψ_nn : ∀ k : Fin (W.n + 1), 0 ≤ ψ z k := by
      intro k
      refine Fin.lastCases ?_ ?_ k
      · simp only [ψ, Fin.lastCases_last]
        exact mul_nonneg (le_of_lt hCardRPos) hm_nn
      · intro i
        simp only [ψ, Fin.lastCases_castSucc]
        by_cases hi : i ∈ σ
        · simp only [hi, ↓reduceIte, sub_nonneg]
          exact Finset.inf'_le z hi
        · simp only [hi, ↓reduceIte, sub_zero]
          exact hz_nn i
    have hψ_sum : ∑ k : Fin (W.n + 1), ψ z k = 1 := by
      rw [← hInclSum (ψ z), hRightInv z]
      exact hz_sum
    refine ⟨?_, ?_⟩
    · intro hnot_σs
      obtain ⟨u₀, hu₀_σ, hu₀_not_s⟩ := Finset.not_subset.mp hnot_σs
      have hm_le0 : σ.inf' hne z ≤ 0 := by
        calc σ.inf' hne z ≤ z u₀ := Finset.inf'_le z hu₀_σ
          _ = 0 := hz_zero u₀ hu₀_not_s
      have hm0 : σ.inf' hne z = 0 := le_antisymm hm_le0 hm_nn
      refine ⟨hψ_nn, hψ_sum, ?_⟩
      intro k
      refine Fin.lastCases ?_ ?_ k
      · intro _
        simp [ψ, hm0]
      · intro i hk_not
        have hi_not_s : i ∉ s := fun his => hk_not (Finset.mem_image_of_mem Fin.castSucc his)
        simp [ψ, hm0, hz_zero i hi_not_s]
    · intro hσs
      obtain ⟨c, hc_σ, hmc⟩ := Finset.exists_mem_eq_inf' hne z
      refine ⟨c, hc_σ, hψ_nn, hψ_sum, ?_⟩
      intro k
      refine Fin.lastCases ?_ ?_ k
      · intro hk_not
        exfalso
        exact hk_not ((hLastMemSubst s c).mpr (hσs hc_σ))
      · intro i hk_not
        by_cases hic : i = c
        · subst hic
          simp [ψ, hc_σ, hmc]
        · have hi_not_s : i ∉ s :=
            fun his => hk_not ((hCastMemSubst s c i).mpr ⟨hic, his⟩)
          have hi_not_σ : i ∉ σ := fun hiσ => hi_not_s (hσs hiσ)
          simp [ψ, hi_not_σ, hz_zero i hi_not_s]

  have hPullSimp : ∀ w ∈ W'.carrier, ∀ s : Finset (Fin W.n),
      ι w ∈ simplexCarrier W.n s →
      (¬ (σ ⊆ s) → w ∈ simplexCarrier W'.n (s.image Fin.castSucc)) ∧
      (σ ⊆ s → ∃ c ∈ σ, w ∈ simplexCarrier W'.n (s.image (rimSubst W.n c))) := by
    intro w hw s hιw
    have hpsi := hPsiSimplex s (ι w) hιw
    rwa [hLeftInv w hw] at hpsi

  have hContInf : ∀ (S : Finset (Fin W.n)) (hS : S.Nonempty),
      Continuous (fun z : Fin W.n → ℝ => S.inf' hS z) := by
    intro S hS
    induction hS using Finset.Nonempty.cons_induction with
    | singleton a =>
      have hEq : (fun z : Fin W.n → ℝ => ({a} : Finset (Fin W.n)).inf' (Finset.singleton_nonempty a) z) =
          fun z => z a := by
        funext z
        exact Finset.inf'_singleton z
      rw [hEq]
      exact continuous_apply a
    | cons a s has hs ih =>
      have hEq : (fun z : Fin W.n → ℝ => (s.cons a has).inf' (Finset.cons_nonempty has) z) =
          fun z => z a ⊓ s.inf' hs z := by
        funext z
        exact Finset.inf'_cons hs z
      rw [hEq]
      exact (continuous_apply a).inf ih

  have hContPsi : Continuous ψ := by
    refine continuous_pi (fun k => Fin.lastCases ?_ ?_ k)
    · simp only [ψ, Fin.lastCases_last]
      exact continuous_const.mul (hContInf σ hne)
    · intro i
      simp only [ψ, Fin.lastCases_castSucc]
      by_cases hi : i ∈ σ
      · simp only [hi, ↓reduceIte]
        exact (continuous_apply i).sub (hContInf σ hne)
      · simp only [hi, ↓reduceIte, sub_zero]
        exact continuous_apply i

  have hCarEq : W'.carrier = ψ '' W.carrier := by
    ext w
    constructor
    · intro hw
      exact ⟨ι w, hS1 hw, hLeftInv w hw⟩
    · rintro ⟨z, ⟨t, ht, hz⟩, rfl⟩
      by_cases hσt : σ ⊆ tetFinset t
      · obtain ⟨c, hc_σ, hψz⟩ := (hPsiSimplex (tetFinset t) z hz).2 hσt
        refine ⟨rimMapTet (rimSubst W.n c) t, ?_, ?_⟩
        · change rimMapTet (rimSubst W.n c) t ∈ rimSubdivTets W.n W.tets σ
          rw [rimSubdivTets, List.mem_flatMap]
          refine ⟨t, ht, ?_⟩
          simp only [hσt, ↓reduceIte, List.mem_map]
          exact ⟨c, (Finset.mem_sort (· ≤ ·)).mpr hc_σ, rfl⟩
        · rw [hTetMap]
          exact hψz
      · have hψz := (hPsiSimplex (tetFinset t) z hz).1 hσt
        refine ⟨rimMapTet Fin.castSucc t, ?_, ?_⟩
        · change rimMapTet Fin.castSucc t ∈ rimSubdivTets W.n W.tets σ
          rw [rimSubdivTets, List.mem_flatMap]
          exact ⟨t, ht, by simp [hσt]⟩
        · rw [hTetMap]
          exact hψz

  
  have hL10 : IsPreconnected W'.carrier := by
    rw [hCarEq]
    exact hPreconnW.image ψ hContPsi.continuousOn

  
  
  
  have hL6_inj : ∀ v' : Fin W'.n, Set.InjOn (W'.starGeom v') (W'.closedStar v') := by
    intro v'
    let v₀ : Fin W.n := Fin.lastCases (σ.min' hne) id v'
    have hStarPosEq : ∀ k : Fin (W.n + 1),
        W'.starPos v' k =
          Fin.lastCases (W.starGeom v₀ (simpBarycenter W.n σ)) (W.starPos v₀) k := by
      intro k
      dsimp only [W', zhRimSubdivMan]
      simp only [hne, ↓reduceDIte]
      rfl
    have hStarGeomEq : ∀ w : Fin W'.n → ℝ, W.starGeom v₀ (ι w) = W'.starGeom v' w := by
      intro w
      dsimp only [ZHLoopMan3.starGeom]
      change ∑ i : Fin W.n,
          (w (Fin.castSucc i) + w (Fin.last W.n) * simpBarycenter W.n σ i) • W.starPos v₀ i =
        ∑ k : Fin (W.n + 1), w k • W'.starPos v' k
      simp only [hStarPosEq, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, ZHLoopMan3.starGeom]
    have hMapsStar : ∀ w ∈ W'.closedStar v', ι w ∈ W.closedStar v₀ := by
      rintro w ⟨t', ht', hv'_in, hw⟩
      change t' ∈ rimSubdivTets W.n W.tets σ at ht'
      rw [rimSubdivTets, List.mem_flatMap] at ht'
      rcases ht' with ⟨t, ht_in, ht'_emit⟩
      dsimp only [v₀]
      revert hv'_in
      refine Fin.lastCases ?_ ?_ v'
      · intro hlast_in
        simp only [Fin.lastCases_last]
        by_cases hσt : σ ⊆ tetFinset t
        · simp only [hσt, ↓reduceIte, List.mem_map] at ht'_emit
          rcases ht'_emit with ⟨c, _, rfl⟩
          rw [hTetMap] at hw
          exact ⟨t, ht_in, hσt (Finset.min'_mem σ hne),
            hSimpSubst (tetFinset t) c hσt (Set.mem_image_of_mem ι hw)⟩
        · simp only [hσt, ↓reduceIte, List.mem_singleton] at ht'_emit
          subst ht'_emit
          rw [hTetMap] at hlast_in
          exact absurd hlast_in (hLastNotCast (tetFinset t))
      · intro u hcs_in
        simp only [Fin.lastCases_castSucc, id_eq]
        by_cases hσt : σ ⊆ tetFinset t
        · simp only [hσt, ↓reduceIte, List.mem_map] at ht'_emit
          rcases ht'_emit with ⟨c, _, rfl⟩
          rw [hTetMap] at hcs_in hw
          exact ⟨t, ht_in, ((hCastMemSubst (tetFinset t) c u).mp hcs_in).2,
            hSimpSubst (tetFinset t) c hσt (Set.mem_image_of_mem ι hw)⟩
        · simp only [hσt, ↓reduceIte, List.mem_singleton] at ht'_emit
          subst ht'_emit
          rw [hTetMap] at hcs_in hw
          exact ⟨t, ht_in, (hCastMemCast (tetFinset t) u).mp hcs_in,
            hSimpCast (tetFinset t) (Set.mem_image_of_mem ι hw)⟩
    intro w₁ hw₁_star w₂ hw₂_star hEq
    have hStarEq₀ : W.starGeom v₀ (ι w₁) = W.starGeom v₀ (ι w₂) := by
      rw [hStarGeomEq w₁, hStarGeomEq w₂, hEq]
    have hιEq : ι w₁ = ι w₂ :=
      (hStarW v₀).2 (hMapsStar w₁ hw₁_star) (hMapsStar w₂ hw₂_star) hStarEq₀
    have hw₁_car : w₁ ∈ W'.carrier := by
      rcases hw₁_star with ⟨t₁', ht₁', _, hw₁⟩
      exact ⟨t₁', ht₁', hw₁⟩
    have hw₂_car : w₂ ∈ W'.carrier := by
      rcases hw₂_star with ⟨t₂', ht₂', _, hw₂⟩
      exact ⟨t₂', ht₂', hw₂⟩
    exact hS2 hw₁_car hw₂_car hιEq

  
  
  
  
  have hL12 : ∀ f' ∈ W'.oldBdry,
      W'.isBdryFace f' ∧ W'.baseMap '' (simplexCarrier W'.n f') ⊆ M_bdry := by
    intro f' hf'_old
    change f' ∈ rimSubdivTris W.n W.oldBdry σ at hf'_old
    rw [rimSubdivTris, List.mem_flatMap] at hf'_old
    rcases hf'_old with ⟨f, hf_old, hf'_emit⟩
    obtain ⟨hf_bdry, hf_base⟩ := hOldBdryW f hf_old
    by_cases hσf : σ ⊆ f
    · simp only [hσf, ↓reduceIte, List.mem_map] at hf'_emit
      rcases hf'_emit with ⟨c, hc_sort, rfl⟩
      have hc_σ : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc_sort
      refine ⟨(hBdryIff _).mpr (Or.inr ⟨f, c, hc_σ, hf_bdry, hσf, rfl⟩), ?_⟩
      rintro y ⟨w, hw, rfl⟩
      rw [← hBaseEq w]
      exact hf_base ⟨ι w, hSimpSubst f c hσf (Set.mem_image_of_mem ι hw), rfl⟩
    · simp only [hσf, ↓reduceIte, List.mem_singleton] at hf'_emit
      subst hf'_emit
      refine ⟨(hBdryIff _).mpr (Or.inl ⟨f, hf_bdry, hσf, rfl⟩), ?_⟩
      rintro y ⟨w, hw, rfl⟩
      rw [← hBaseEq w]
      exact hf_base ⟨ι w, hSimpCast f (Set.mem_image_of_mem ι hw), rfl⟩

  have hS5 : ∀ w ∈ W'.carrier, ι w ∈ W.bdryCarrier → w ∈ W'.bdryCarrier := by
    rintro w hw ⟨f, hf_bdry, hιw_f⟩
    obtain ⟨hPCast, hPSubst⟩ := hPullSimp w hw f hιw_f
    by_cases hσf : σ ⊆ f
    · obtain ⟨c, hc_σ, hw_f'⟩ := hPSubst hσf
      exact ⟨f.image (rimSubst W.n c),
        (hBdryIff _).mpr (Or.inr ⟨f, c, hc_σ, hf_bdry, hσf, rfl⟩), hw_f'⟩
    · exact ⟨f.image Fin.castSucc,
        (hBdryIff _).mpr (Or.inl ⟨f, hf_bdry, hσf, rfl⟩), hPCast hσf⟩

  have hBdrySubCar : W'.bdryCarrier ⊆ W'.carrier := by
    rintro w ⟨f', ⟨_, hlen1⟩, hw_f'⟩
    obtain ⟨t', ht', hf'_sub⟩ := hPosFilterEx W'.tets f' (by omega)
    exact ⟨t', ht', hw_f'.1, hw_f'.2.1,
      fun k hk => hw_f'.2.2 k (fun hkf => hk (hf'_sub hkf))⟩

  have hS6 : ∀ w ∈ W'.bdryCarrier, w ∉ W'.newBdryCarrier →
      ι w ∈ W.bdryCarrier ∧ ι w ∉ W.newBdryCarrier := by
    intro w hw_bdry hw_not_new
    refine ⟨?_, ?_⟩
    · rcases hw_bdry with ⟨f', hf'_bdry, hw_f'⟩
      rcases (hBdryIff f').mp hf'_bdry with
        ⟨f, hf_bdry, _, rfl⟩ | ⟨f, c, _, hf_bdry, hσf, rfl⟩
      · exact ⟨f, hf_bdry, hSimpCast f (Set.mem_image_of_mem ι hw_f')⟩
      · exact ⟨f, hf_bdry, hSimpSubst f c hσf (Set.mem_image_of_mem ι hw_f')⟩
    · rintro ⟨f, hf_bdry, hf_not_old, hιw_f⟩
      have hw_car : w ∈ W'.carrier := hBdrySubCar hw_bdry
      obtain ⟨hPCast, hPSubst⟩ := hPullSimp w hw_car f hιw_f
      by_cases hσf : σ ⊆ f
      · obtain ⟨c, hc_σ, hw_f'⟩ := hPSubst hσf
        exact hw_not_new ⟨f.image (rimSubst W.n c),
          (hBdryIff _).mpr (Or.inr ⟨f, c, hc_σ, hf_bdry, hσf, rfl⟩),
          fun hOld => hf_not_old (hOldInvSubst f c hc_σ hσf hOld),
          hw_f'⟩
      · exact hw_not_new ⟨f.image Fin.castSucc,
          (hBdryIff _).mpr (Or.inl ⟨f, hf_bdry, hσf, rfl⟩),
          fun hOld => hf_not_old (hOldInvCast f hσf hOld),
          hPCast hσf⟩

  have hParent : ∀ f' ∈ tris_W',
      (∃ f ∈ tris_W, ¬ (σ ⊆ f) ∧ f' = f.image Fin.castSucc ∧
        W'.baseMap '' (simplexCarrier W'.n f') ⊆ W.baseMap '' (simplexCarrier W.n f)) ∨
      (∃ f ∈ tris_W, ∃ c ∈ σ, σ ⊆ f ∧ f' = f.image (rimSubst W.n c) ∧
        W'.baseMap '' (simplexCarrier W'.n f') ⊆ W.baseMap '' (simplexCarrier W.n f)) := by
    intro f' hf'_in
    dsimp only [tris_W', rimSubdivTris] at hf'_in
    rw [List.mem_flatMap] at hf'_in
    rcases hf'_in with ⟨f, hf_in, hf'_emit⟩
    by_cases hσf : σ ⊆ f
    · simp only [hσf, ↓reduceIte, List.mem_map] at hf'_emit
      rcases hf'_emit with ⟨c, hc_sort, rfl⟩
      have hc_σ : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc_sort
      refine Or.inr ⟨f, hf_in, c, hc_σ, hσf, rfl, ?_⟩
      rintro y ⟨w, hw, rfl⟩
      rw [← hBaseEq w]
      exact ⟨ι w, hSimpSubst f c hσf (Set.mem_image_of_mem ι hw), rfl⟩
    · simp only [hσf, ↓reduceIte, List.mem_singleton] at hf'_emit
      subst hf'_emit
      refine Or.inl ⟨f, hf_in, hσf, rfl, ?_⟩
      rintro y ⟨w, hw, rfl⟩
      rw [← hBaseEq w]
      exact ⟨ι w, hSimpCast f (Set.mem_image_of_mem ι hw), rfl⟩

  exact ⟨hL6_inj, hL7, hL10, hL11, hL12,
    ⟨hS1, hS2, hBaseEq, hS4, hS5, hS6⟩,
    hSingle, hMem', hParent⟩


theorem zh_rim_subdiv_preserves_3d_edge_links : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (W : ZHLoopMan3 N_base) (σ : Finset (Fin W.n)),
      IsValidZHLoopMan3 M_carr M_bdry W →
      (σ.card = 2 ∨ σ.card = 3) →
      (∃ f₀ : Finset (Fin W.n), W.isBdryFace f₀ ∧ σ ⊆ f₀) →
      ∀ e : Finset (Fin (zhRimSubdivMan W σ).n),
        e.card = 2 →
        (zhRimSubdivMan W σ).isSimplexOf e →
        let lkEdges := ((zhRimSubdivMan W σ).tets.filter (fun t => decide (e ⊆ tetFinset t))).map
          (fun t => tetFinset t \ e)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ f : Finset (Fin (zhRimSubdivMan W σ).n), (zhRimSubdivMan W σ).isBdryFace f ∧ e ⊆ f) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f : Finset (Fin (zhRimSubdivMan W σ).n), (zhRimSubdivMan W σ).isBdryFace f ∧ e ⊆ f) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) :=
by
  intro N_base M_carr M_bdry W σ hValid hσ_card hσ_inBdry
  obtain ⟨_, hNodupMap, hTetCard4, _, _, _, hL7, hL8, _, _, _, _⟩ := hValid
  have hTetsNodup : W.tets.Nodup := List.Nodup.of_map tetFinset hNodupMap
  have hTetInj : ∀ ⦃t₁⦄, t₁ ∈ W.tets → ∀ ⦃t₂⦄, t₂ ∈ W.tets →
      tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
    List.inj_on_of_nodup_map hNodupMap
  
  let edgeLinkSpec : ∀ {N : ℕ}, Prop → List (Finset (Fin N)) → Prop :=
    fun {N} isBdry lkEdges =>
      let lkVerts := Finset.univ.filter (fun u : Fin N => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      (isBdry →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      (¬ isBdry →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)
  have hSymmRTG : ∀ {α : Type} {R : α → α → Prop},
      (∀ x y, R x y → R y x) → ∀ u v, Relation.ReflTransGen R u v → Relation.ReflTransGen R v u := by
    intro α R hSym u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hSym _ _ hbc)).trans ih
  have hHubConn : ∀ {N : ℕ} (verts : Finset (Fin N)) (cells : List (Finset (Fin N))) (u₀ : Fin N),
      u₀ ∈ verts →
      (∀ v ∈ verts, Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) v u₀) →
      IsSimpleGraphConn verts cells := by
    intro N verts cells u₀ hu₀ hToHub
    refine ⟨⟨u₀, hu₀⟩, fun u hu v hv => (hToHub u hu).trans ?_⟩
    exact hSymmRTG (fun a b h => by rcases h with ⟨c, hc, ha, hb⟩; exact ⟨c, hc, hb, ha⟩)
      v u₀ (hToHub v hv)
  have hPermSpec : ∀ {N : ℕ} {isBdry₁ isBdry₂ : Prop} {lk₁ lk₂ : List (Finset (Fin N))},
      (isBdry₂ ↔ isBdry₁) → List.Perm lk₂ lk₁ →
      edgeLinkSpec isBdry₁ lk₁ → edgeLinkSpec isBdry₂ lk₂ := by
    intro N isBdry₁ isBdry₂ lk₁ lk₂ hB hP ⟨hConn₁, hBdry₁, hInt₁⟩
    have hVertsEq :
        (Finset.univ.filter (fun u : Fin N => ∃ s ∈ lk₂, u ∈ s)) =
        (Finset.univ.filter (fun u : Fin N => ∃ s ∈ lk₁, u ∈ s)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨s, hs, hu⟩ => ⟨s, hP.mem_iff.mp hs, hu⟩,
             fun ⟨s, hs, hu⟩ => ⟨s, hP.mem_iff.mpr hs, hu⟩⟩
    have hStepEq :
        (fun a b : Fin N => ∃ c ∈ lk₂, a ∈ c ∧ b ∈ c) =
        (fun a b : Fin N => ∃ c ∈ lk₁, a ∈ c ∧ b ∈ c) := by
      funext a b
      exact propext ⟨fun ⟨c, hc, h⟩ => ⟨c, hP.mem_iff.mp hc, h⟩,
                     fun ⟨c, hc, h⟩ => ⟨c, hP.mem_iff.mpr hc, h⟩⟩
    have hDegEq : ∀ u : Fin N,
        (lk₂.filter (fun s => decide (u ∈ s))).length =
        (lk₁.filter (fun s => decide (u ∈ s))).length :=
      fun u => (hP.filter (fun s => decide (u ∈ s))).length_eq
    dsimp only [edgeLinkSpec]
    rw [hVertsEq]
    refine ⟨⟨hConn₁.1, fun u hu v hv => by rw [hStepEq]; exact hConn₁.2 u hu v hv⟩, ?_, ?_⟩
    · intro hb₂
      obtain ⟨hCard, hDegs⟩ := hBdry₁ (hB.mp hb₂)
      refine ⟨?_, fun u hu => by rw [hDegEq u]; exact hDegs u hu⟩
      have hFiltEq :
          ((Finset.univ.filter (fun u : Fin N => ∃ s ∈ lk₁, u ∈ s)).filter
            (fun u => (lk₂.filter (fun s => decide (u ∈ s))).length = 1)) =
          ((Finset.univ.filter (fun u : Fin N => ∃ s ∈ lk₁, u ∈ s)).filter
            (fun u => (lk₁.filter (fun s => decide (u ∈ s))).length = 1)) := by
        ext u
        simp only [Finset.mem_filter, hDegEq u]
      rw [hFiltEq]
      exact hCard
    · intro hnb₂ u hu
      rw [hDegEq u]
      exact hInt₁ (fun hb₁ => hnb₂ (hB.mpr hb₁)) u hu
  have hSumIndBool : ∀ {α : Type} (L : List α) (p : α → Bool) (k : ℕ),
      (L.map (fun x => if p x then k else 0)).sum = k * (L.filter p).length := by
    intro α L p k
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases p x <;> simp [ih, Nat.mul_add, Nat.add_comm]
  have hNodupUniqueSum : ∀ {α : Type} [DecidableEq α] (L : List α) (x₀ : α) (k : ℕ),
      L.Nodup → x₀ ∈ L → (L.map (fun x => if x = x₀ then k else 0)).sum = k := by
    intro α _ L x₀ k hnd hx₀
    induction L with
    | nil => nomatch hx₀
    | cons a as ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha_not, has_nd⟩
      simp only [List.map_cons, List.sum_cons]
      by_cases hax : a = x₀
      · subst hax
        have hZero : (as.map (fun x => if x = a then k else 0)).sum = 0 := by
          refine List.sum_eq_zero ?_
          intro v hv
          rcases List.mem_map.mp hv with ⟨x, hx_as, rfl⟩
          have hne : x ≠ a := fun h => ha_not (h ▸ hx_as)
          simp [hne]
        simp [hZero]
      · have hx_as : x₀ ∈ as := (List.mem_cons.mp hx₀).resolve_left (Ne.symm hax)
        simp [hax, ih has_nd hx_as]
  have hMapSpec : ∀ {N₁ N₂ : ℕ} (φ : Fin N₁ → Fin N₂) {isBdry₁ isBdry₂ : Prop}
      {lk₁ : List (Finset (Fin N₁))} {lk₂ : List (Finset (Fin N₂))},
      Function.Injective φ → (isBdry₂ ↔ isBdry₁) →
      List.Perm lk₂ (lk₁.map (Finset.image φ)) →
      edgeLinkSpec isBdry₁ lk₁ → edgeLinkSpec isBdry₂ lk₂ := by
    intro N₁ N₂ φ isBdry₁ isBdry₂ lk₁ lk₂ hφ hB hP hSpec₁
    refine hPermSpec hB hP ?_
    rcases hSpec₁ with ⟨⟨⟨u₀, hu₀⟩, hWalk₁⟩, hBdry₁, hInt₁⟩
    let V₁ := Finset.univ.filter (fun u : Fin N₁ => ∃ s ∈ lk₁, u ∈ s)
    have hVm_eq :
        Finset.univ.filter (fun u' : Fin N₂ => ∃ s' ∈ lk₁.map (Finset.image φ), u' ∈ s') =
        V₁.image φ := by
      ext u'
      simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨s', hs', hu'⟩
        rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨s, hs, hu⟩, rfl⟩
      · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩
        exact ⟨s.image φ, List.mem_map.mpr ⟨s, hs, rfl⟩, Finset.mem_image_of_mem φ hu⟩
    have hLiftWalk : ∀ a b : Fin N₁,
        Relation.ReflTransGen (fun x y => ∃ s ∈ lk₁, x ∈ s ∧ y ∈ s) a b →
        Relation.ReflTransGen (fun x' y' => ∃ s' ∈ lk₁.map (Finset.image φ), x' ∈ s' ∧ y' ∈ s')
          (φ a) (φ b) := by
      intro a b hw
      induction hw with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨s, hs, hx, hy⟩
        exact ih.tail ⟨s.image φ, List.mem_map.mpr ⟨s, hs, rfl⟩,
          Finset.mem_image_of_mem φ hx, Finset.mem_image_of_mem φ hy⟩
    have hDegMap : ∀ u : Fin N₁,
        ((lk₁.map (Finset.image φ)).filter (fun s' => decide (φ u ∈ s'))).length =
        (lk₁.filter (fun s => decide (u ∈ s))).length := by
      intro u
      rw [List.filter_map, List.length_map]
      congr 1
      congr 1
      funext s
      simp only [Function.comp_apply, Finset.mem_image, hφ.eq_iff, exists_eq_right]
    dsimp only [edgeLinkSpec]
    rw [hVm_eq]
    refine ⟨?_, ?_, ?_⟩
    · refine hHubConn (V₁.image φ) (lk₁.map (Finset.image φ)) (φ u₀)
        (Finset.mem_image_of_mem φ hu₀) ?_
      intro v' hv'
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      exact hLiftWalk v u₀ (hWalk₁ v hv u₀ hu₀)
    · intro hb₁
      obtain ⟨hCard₁, hDegs₁⟩ := hBdry₁ hb₁
      refine ⟨?_, ?_⟩
      · have hFiltImg :
            (V₁.image φ).filter
              (fun u' => ((lk₁.map (Finset.image φ)).filter (fun s' => decide (u' ∈ s'))).length = 1) =
            (V₁.filter (fun u => (lk₁.filter (fun s => decide (u ∈ s))).length = 1)).image φ := by
          ext u'
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hd⟩
            exact ⟨u, ⟨hu, by rwa [hDegMap u] at hd⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hd⟩, rfl⟩
            exact ⟨⟨u, hu, rfl⟩, by rwa [hDegMap u]⟩
        rw [hFiltImg, Finset.card_image_of_injective _ hφ]
        exact hCard₁
      · intro u' hu'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rw [hDegMap u]
        exact hDegs₁ u hu
    · intro hnb₁ u' hu'
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rw [hDegMap u]
      exact hInt₁ hnb₁ u hu
  have hBisectSpec : ∀ {N : ℕ} {isBdry₁ isBdry₂ : Prop}
      {lk₁ : List (Finset (Fin N))} {lk₂ : List (Finset (Fin (N + 1)))} {p q : Fin N},
      p ≠ q → lk₁.Nodup → ({p, q} : Finset (Fin N)) ∈ lk₁ → (isBdry₂ ↔ isBdry₁) →
      List.Perm lk₂ (lk₁.flatMap (fun s =>
        if s = ({p, q} : Finset (Fin N)) then
          [({Fin.castSucc p, Fin.last N} : Finset (Fin (N + 1))),
           ({Fin.last N, Fin.castSucc q} : Finset (Fin (N + 1)))]
        else [s.image Fin.castSucc])) →
      edgeLinkSpec isBdry₁ lk₁ → edgeLinkSpec isBdry₂ lk₂ := by
    intro N isBdry₁ isBdry₂ lk₁ lk₂ p q hpq hNodup hpq_mem hB hP hSpec₁
    refine hPermSpec hB hP ?_
    rcases hSpec₁ with ⟨⟨_, hWalk₁⟩, hBdry₁, hInt₁⟩
    let e_L : Finset (Fin (N + 1)) := {Fin.castSucc p, Fin.last N}
    let e_R : Finset (Fin (N + 1)) := {Fin.last N, Fin.castSucc q}
    let step : Finset (Fin N) → List (Finset (Fin (N + 1))) := fun s =>
      if s = ({p, q} : Finset (Fin N)) then [e_L, e_R] else [s.image Fin.castSucc]
    let lk_b := lk₁.flatMap step
    let V₁ := Finset.univ.filter (fun u : Fin N => ∃ s ∈ lk₁, u ∈ s)
    have heL_mem : e_L ∈ lk_b := by
      refine List.mem_flatMap.mpr ⟨{p, q}, hpq_mem, ?_⟩
      simp [step]
    have heR_mem : e_R ∈ lk_b := by
      refine List.mem_flatMap.mpr ⟨{p, q}, hpq_mem, ?_⟩
      simp [step]
    have hp_V1 : p ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨{p, q}, hpq_mem, by simp⟩⟩
    have hq_V1 : q ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨{p, q}, hpq_mem, by simp⟩⟩
    have hVb_eq :
        Finset.univ.filter (fun w : Fin (N + 1) => ∃ s' ∈ lk_b, w ∈ s') =
        insert (Fin.last N) (V₁.image Fin.castSucc) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨s', hs'_mem, hw_s'⟩
        rcases List.mem_flatMap.mp hs'_mem with ⟨s, hs_lk1, hs'_step⟩
        dsimp only [step] at hs'_step
        split_ifs at hs'_step with hspq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'_step
          rcases hs'_step with rfl | rfl
          · simp only [e_L, Finset.mem_insert, Finset.mem_singleton] at hw_s'
            rcases hw_s' with rfl | rfl
            · exact Or.inr ⟨p, hp_V1, rfl⟩
            · exact Or.inl rfl
          · simp only [e_R, Finset.mem_insert, Finset.mem_singleton] at hw_s'
            rcases hw_s' with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr ⟨q, hq_V1, rfl⟩
        · simp only [List.mem_singleton] at hs'_step
          subst hs'_step
          rcases Finset.mem_image.mp hw_s' with ⟨u, hu_s, rfl⟩
          exact Or.inr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, hs_lk1, hu_s⟩⟩, rfl⟩
      · rintro (rfl | ⟨u, hu_V1, rfl⟩)
        · exact ⟨e_L, heL_mem, by simp [e_L]⟩
        · rcases (Finset.mem_filter.mp hu_V1).2 with ⟨s, hs_lk1, hu_s⟩
          by_cases hspq : s = {p, q}
          · subst hspq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
            rcases hu_s with rfl | rfl
            · exact ⟨e_L, heL_mem, by simp [e_L]⟩
            · exact ⟨e_R, heR_mem, by simp [e_R]⟩
          · refine ⟨s.image Fin.castSucc, ?_, Finset.mem_image_of_mem _ hu_s⟩
            refine List.mem_flatMap.mpr ⟨s, hs_lk1, ?_⟩
            simp [step, hspq]
    have hp_step_last : (fun a b => ∃ c ∈ lk_b, a ∈ c ∧ b ∈ c) (Fin.castSucc p) (Fin.last N) :=
      ⟨e_L, heL_mem, by simp [e_L], by simp [e_L]⟩
    have hlast_step_p : (fun a b => ∃ c ∈ lk_b, a ∈ c ∧ b ∈ c) (Fin.last N) (Fin.castSucc p) :=
      ⟨e_L, heL_mem, by simp [e_L], by simp [e_L]⟩
    have hlast_step_q : (fun a b => ∃ c ∈ lk_b, a ∈ c ∧ b ∈ c) (Fin.last N) (Fin.castSucc q) :=
      ⟨e_R, heR_mem, by simp [e_R], by simp [e_R]⟩
    have hq_step_last : (fun a b => ∃ c ∈ lk_b, a ∈ c ∧ b ∈ c) (Fin.castSucc q) (Fin.last N) :=
      ⟨e_R, heR_mem, by simp [e_R], by simp [e_R]⟩
    have hLiftStep : ∀ a b : Fin N,
        (∃ s ∈ lk₁, a ∈ s ∧ b ∈ s) →
        Relation.ReflTransGen (fun x y => ∃ c ∈ lk_b, x ∈ c ∧ y ∈ c) (Fin.castSucc a) (Fin.castSucc b) := by
      rintro a b ⟨s, hs_lk1, ha_s, hb_s⟩
      by_cases hspq : s = {p, q}
      · subst hspq
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_s hb_s
        rcases ha_s with rfl | rfl <;> rcases hb_s with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact (Relation.ReflTransGen.single hp_step_last).tail hlast_step_q
        · exact (Relation.ReflTransGen.single hq_step_last).tail hlast_step_p
        · exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.single ⟨s.image Fin.castSucc, ?_,
          Finset.mem_image_of_mem _ ha_s, Finset.mem_image_of_mem _ hb_s⟩
        refine List.mem_flatMap.mpr ⟨s, hs_lk1, ?_⟩
        simp [step, hspq]
    have hLiftWalk : ∀ a b : Fin N,
        Relation.ReflTransGen (fun x y => ∃ s ∈ lk₁, x ∈ s ∧ y ∈ s) a b →
        Relation.ReflTransGen (fun x y => ∃ c ∈ lk_b, x ∈ c ∧ y ∈ c) (Fin.castSucc a) (Fin.castSucc b) := by
      intro a b hw
      induction hw with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact ih.trans (hLiftStep _ _ hst)
    have hDegLast : (lk_b.filter (fun s' => decide (Fin.last N ∈ s'))).length = 2 := by
      dsimp only [lk_b]
      rw [List.filter_flatMap, List.length_flatMap]
      have hMapEq : lk₁.map (fun s => ((step s).filter (fun s' => decide (Fin.last N ∈ s'))).length) =
          lk₁.map (fun s => if s = ({p, q} : Finset (Fin N)) then 2 else 0) := by
        refine List.map_congr_left (fun s _ => ?_)
        dsimp only [step]
        split_ifs with hspq
        · simp [e_L, e_R]
        · have hnot : Fin.last N ∉ s.image Fin.castSucc := by
            intro hm
            rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
            exact Fin.castSucc_ne_last u hu
          simp [hnot]
      rw [hMapEq]
      exact hNodupUniqueSum lk₁ {p, q} 2 hNodup hpq_mem
    have hDegCast : ∀ u : Fin N,
        (lk_b.filter (fun s' => decide (Fin.castSucc u ∈ s'))).length =
        (lk₁.filter (fun s => decide (u ∈ s))).length := by
      intro u
      dsimp only [lk_b]
      rw [List.filter_flatMap, List.length_flatMap]
      have hMapEq : lk₁.map (fun s => ((step s).filter (fun s' => decide (Fin.castSucc u ∈ s'))).length) =
          lk₁.map (fun s => if decide (u ∈ s) then 1 else 0) := by
        refine List.map_congr_left (fun s _ => ?_)
        dsimp only [step]
        by_cases hspq : s = {p, q}
        · subst hspq
          simp only [↓reduceIte]
          have hne_last : Fin.castSucc u ≠ Fin.last N := Fin.castSucc_ne_last u
          have hmemL : (Fin.castSucc u ∈ e_L) ↔ u = p := by
            simp [e_L, hne_last, Fin.castSucc_inj]
          have hmemR : (Fin.castSucc u ∈ e_R) ↔ u = q := by
            simp [e_R, hne_last, Fin.castSucc_inj]
          by_cases hup : u = p
          · subst hup
            simp [e_L, e_R, Fin.castSucc_ne_last u, Fin.castSucc_inj, hpq]
          · by_cases huq : u = q
            · subst huq
              simp [e_L, e_R, Fin.castSucc_ne_last u, Fin.castSucc_inj, hpq.symm]
            · have hunot : u ∉ ({p, q} : Finset (Fin N)) := by
                simp [hup, huq]
              simp [hmemL, hmemR, hup, huq, hunot]
        · simp only [hspq, ↓reduceIte]
          have hmemImg : (Fin.castSucc u ∈ s.image Fin.castSucc) ↔ u ∈ s := by
            simp [Fin.castSucc_inj]
          by_cases hus : u ∈ s <;> simp [hmemImg, hus]
      rw [hMapEq, hSumIndBool lk₁ (fun s => decide (u ∈ s)) 1, Nat.one_mul]
    dsimp only [edgeLinkSpec]
    change IsSimpleGraphConn (Finset.univ.filter (fun w : Fin (N + 1) => ∃ s' ∈ lk_b, w ∈ s')) lk_b ∧
      (isBdry₁ →
        ((Finset.univ.filter (fun w : Fin (N + 1) => ∃ s' ∈ lk_b, w ∈ s')).filter
          (fun w => (lk_b.filter (fun s' => decide (w ∈ s'))).length = 1)).card = 2 ∧
        ∀ w ∈ Finset.univ.filter (fun w : Fin (N + 1) => ∃ s' ∈ lk_b, w ∈ s'),
          (lk_b.filter (fun s' => decide (w ∈ s'))).length = 1 ∨
          (lk_b.filter (fun s' => decide (w ∈ s'))).length = 2) ∧
      (¬ isBdry₁ →
        ∀ w ∈ Finset.univ.filter (fun w : Fin (N + 1) => ∃ s' ∈ lk_b, w ∈ s'),
          (lk_b.filter (fun s' => decide (w ∈ s'))).length = 2)
    rw [hVb_eq]
    refine ⟨?_, ?_, ?_⟩
    · refine hHubConn _ lk_b (Fin.last N) (Finset.mem_insert_self _ _) ?_
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw_img
      · exact Relation.ReflTransGen.refl
      · rcases Finset.mem_image.mp hw_img with ⟨u, hu_V1, rfl⟩
        exact (hLiftWalk u p (hWalk₁ u hu_V1 p hp_V1)).tail hp_step_last
    · intro hb₁
      obtain ⟨hCard₁, hDegs₁⟩ := hBdry₁ hb₁
      refine ⟨?_, ?_⟩
      · have hFiltEq :
            (insert (Fin.last N) (V₁.image Fin.castSucc)).filter
              (fun w => (lk_b.filter (fun s' => decide (w ∈ s'))).length = 1) =
            (V₁.filter (fun u => (lk₁.filter (fun s => decide (u ∈ s))).length = 1)).image Fin.castSucc := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨rfl | ⟨u, hu, rfl⟩, hd⟩
            · rw [hDegLast] at hd; omega
            · exact ⟨u, ⟨hu, by rwa [hDegCast u] at hd⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hd⟩, rfl⟩
            exact ⟨Or.inr ⟨u, hu, rfl⟩, by rwa [hDegCast u]⟩
        rw [hFiltEq, Finset.card_image_of_injective _ (Fin.castSucc_injective N)]
        exact hCard₁
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw_img
        · exact Or.inr hDegLast
        · rcases Finset.mem_image.mp hw_img with ⟨u, hu, rfl⟩
          rw [hDegCast u]
          exact hDegs₁ u hu
    · intro hnb₁ w hw
      rcases Finset.mem_insert.mp hw with rfl | hw_img
      · exact hDegLast
      · rcases Finset.mem_image.mp hw_img with ⟨u, hu, rfl⟩
        rw [hDegCast u]
        exact hInt₁ hnb₁ u hu
  have hPath2Spec : ∀ {N : ℕ} {isBdry : Prop} {lk : List (Finset (Fin N))} (a b w : Fin N),
      a ≠ b → a ≠ w → b ≠ w → isBdry →
      List.Perm lk [({a, w} : Finset (Fin N)), ({b, w} : Finset (Fin N))] →
      edgeLinkSpec isBdry lk := by
    intro N isBdry lk a b w hab haw hbw hB hP
    refine hPermSpec Iff.rfl hP ?_
    let e_aw : Finset (Fin N) := {a, w}
    let e_bw : Finset (Fin N) := {b, w}
    let L₂ : List (Finset (Fin N)) := [e_aw, e_bw]
    have hV₂ : Finset.univ.filter (fun u : Fin N => ∃ s ∈ L₂, u ∈ s) = {a, b, w} := by
      ext u
      simp only [L₂, e_aw, e_bw, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hda : (L₂.filter (fun s => decide (a ∈ s))).length = 1 := by simp [L₂, e_aw, e_bw, hab, haw]
    have hdb : (L₂.filter (fun s => decide (b ∈ s))).length = 1 := by simp [L₂, e_aw, e_bw, hab.symm, hbw]
    have hdw : (L₂.filter (fun s => decide (w ∈ s))).length = 2 := by simp [L₂, e_aw, e_bw]
    dsimp only [edgeLinkSpec]
    change IsSimpleGraphConn (Finset.univ.filter (fun u : Fin N => ∃ s ∈ L₂, u ∈ s)) L₂ ∧
      (isBdry →
        ((Finset.univ.filter (fun u : Fin N => ∃ s ∈ L₂, u ∈ s)).filter
          (fun u => (L₂.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ Finset.univ.filter (fun u : Fin N => ∃ s ∈ L₂, u ∈ s),
          (L₂.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (L₂.filter (fun s => decide (u ∈ s))).length = 2) ∧
      (¬ isBdry →
        ∀ u ∈ Finset.univ.filter (fun u : Fin N => ∃ s ∈ L₂, u ∈ s),
          (L₂.filter (fun s => decide (u ∈ s))).length = 2)
    rw [hV₂]
    refine ⟨?_, ?_, fun hnb => absurd hB hnb⟩
    · refine hHubConn {a, b, w} L₂ w (by simp) ?_
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Relation.ReflTransGen.single ⟨e_aw, by simp [L₂], by simp [e_aw], by simp [e_aw]⟩
      · exact Relation.ReflTransGen.single ⟨e_bw, by simp [L₂], by simp [e_bw], by simp [e_bw]⟩
      · exact Relation.ReflTransGen.refl
    · intro _
      refine ⟨?_, ?_⟩
      · have hFilt : ({a, b, w} : Finset (Fin N)).filter
            (fun u => (L₂.filter (fun s => decide (u ∈ s))).length = 1) = {a, b} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          rcases eq_or_ne u a with rfl | hua
          · simp [hda]
          · rcases eq_or_ne u b with rfl | hub
            · simp [hdb]
            · rcases eq_or_ne u w with rfl | huw
              · simp [hdw, hua, hub]
              · simp [hua, hub, huw]
        rw [hFilt]
        exact Finset.card_pair hab
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl hda
        · exact Or.inl hdb
        · exact Or.inr hdw
  have hCyc3Spec : ∀ {N : ℕ} {isBdry : Prop} {lk : List (Finset (Fin N))} (a b c : Fin N),
      a ≠ b → a ≠ c → b ≠ c → ¬ isBdry →
      List.Perm lk [({a, b} : Finset (Fin N)), ({b, c} : Finset (Fin N)), ({a, c} : Finset (Fin N))] →
      edgeLinkSpec isBdry lk := by
    intro N isBdry lk a b c hab hac hbc hnB hP
    refine hPermSpec Iff.rfl hP ?_
    let e_ab : Finset (Fin N) := {a, b}
    let e_bc : Finset (Fin N) := {b, c}
    let e_ac : Finset (Fin N) := {a, c}
    let L₃ : List (Finset (Fin N)) := [e_ab, e_bc, e_ac]
    have hV₃ : Finset.univ.filter (fun u : Fin N => ∃ s ∈ L₃, u ∈ s) = {a, b, c} := by
      ext u
      simp only [L₃, e_ab, e_bc, e_ac, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hda : (L₃.filter (fun s => decide (a ∈ s))).length = 2 := by simp [L₃, e_ab, e_bc, e_ac, hab, hac]
    have hdb : (L₃.filter (fun s => decide (b ∈ s))).length = 2 := by simp [L₃, e_ab, e_bc, e_ac, hab.symm, hbc]
    have hdc : (L₃.filter (fun s => decide (c ∈ s))).length = 2 := by simp [L₃, e_ab, e_bc, e_ac, hac.symm, hbc.symm]
    dsimp only [edgeLinkSpec]
    change IsSimpleGraphConn (Finset.univ.filter (fun u : Fin N => ∃ s ∈ L₃, u ∈ s)) L₃ ∧
      (isBdry →
        ((Finset.univ.filter (fun u : Fin N => ∃ s ∈ L₃, u ∈ s)).filter
          (fun u => (L₃.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ Finset.univ.filter (fun u : Fin N => ∃ s ∈ L₃, u ∈ s),
          (L₃.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (L₃.filter (fun s => decide (u ∈ s))).length = 2) ∧
      (¬ isBdry →
        ∀ u ∈ Finset.univ.filter (fun u : Fin N => ∃ s ∈ L₃, u ∈ s),
          (L₃.filter (fun s => decide (u ∈ s))).length = 2)
    rw [hV₃]
    refine ⟨?_, fun hb => absurd hb hnB, ?_⟩
    · refine hHubConn {a, b, c} L₃ a (by simp) ?_
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨e_ab, by simp [L₃], by simp [e_ab], by simp [e_ab]⟩
      · exact Relation.ReflTransGen.single ⟨e_ac, by simp [L₃], by simp [e_ac], by simp [e_ac]⟩
    · intro _ u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hda
      · exact hdb
      · exact hdc
  have hCyc4Spec : ∀ {N : ℕ} {isBdry : Prop} {lk : List (Finset (Fin N))} (a b x y : Fin N),
      a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → x ≠ y → ¬ isBdry →
      List.Perm lk [({a, x} : Finset (Fin N)), ({b, x} : Finset (Fin N)),
                    ({a, y} : Finset (Fin N)), ({b, y} : Finset (Fin N))] →
      edgeLinkSpec isBdry lk := by
    intro N isBdry lk a b x y hab hax hay hbx hby hxy hnB hP
    refine hPermSpec Iff.rfl hP ?_
    let e_ax : Finset (Fin N) := {a, x}
    let e_bx : Finset (Fin N) := {b, x}
    let e_ay : Finset (Fin N) := {a, y}
    let e_by : Finset (Fin N) := {b, y}
    let L₄ : List (Finset (Fin N)) := [e_ax, e_bx, e_ay, e_by]
    have hV₄ : Finset.univ.filter (fun u : Fin N => ∃ s ∈ L₄, u ∈ s) = {a, b, x, y} := by
      ext u
      simp only [L₄, e_ax, e_bx, e_ay, e_by, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hda : (L₄.filter (fun s => decide (a ∈ s))).length = 2 := by
      simp [L₄, e_ax, e_bx, e_ay, e_by, hab, hax, hay]
    have hdb : (L₄.filter (fun s => decide (b ∈ s))).length = 2 := by
      simp [L₄, e_ax, e_bx, e_ay, e_by, hab.symm, hbx, hby]
    have hdx : (L₄.filter (fun s => decide (x ∈ s))).length = 2 := by
      simp [L₄, e_ax, e_bx, e_ay, e_by, hax.symm, hbx.symm, hxy]
    have hdy : (L₄.filter (fun s => decide (y ∈ s))).length = 2 := by
      simp [L₄, e_ax, e_bx, e_ay, e_by, hay.symm, hby.symm, hxy.symm]
    dsimp only [edgeLinkSpec]
    change IsSimpleGraphConn (Finset.univ.filter (fun u : Fin N => ∃ s ∈ L₄, u ∈ s)) L₄ ∧
      (isBdry →
        ((Finset.univ.filter (fun u : Fin N => ∃ s ∈ L₄, u ∈ s)).filter
          (fun u => (L₄.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ Finset.univ.filter (fun u : Fin N => ∃ s ∈ L₄, u ∈ s),
          (L₄.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (L₄.filter (fun s => decide (u ∈ s))).length = 2) ∧
      (¬ isBdry →
        ∀ u ∈ Finset.univ.filter (fun u : Fin N => ∃ s ∈ L₄, u ∈ s),
          (L₄.filter (fun s => decide (u ∈ s))).length = 2)
    rw [hV₄]
    refine ⟨?_, fun hb => absurd hb hnB, ?_⟩
    · refine hHubConn {a, b, x, y} L₄ a (by simp) ?_
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact @Relation.ReflTransGen.tail _ _ u x a
          (Relation.ReflTransGen.single ⟨e_bx, by simp [L₄], by simp [e_bx], by simp [e_bx]⟩)
          ⟨e_ax, by simp [L₄], by simp [e_ax], by simp [e_ax]⟩
      · exact Relation.ReflTransGen.single ⟨e_ax, by simp [L₄], by simp [e_ax], by simp [e_ax]⟩
      · exact Relation.ReflTransGen.single ⟨e_ay, by simp [L₄], by simp [e_ay], by simp [e_ay]⟩
    · intro _ u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hda
      · exact hdb
      · exact hdx
      · exact hdy

  
  let W' := zhRimSubdivMan W σ
  have hFlatMapPerm : ∀ {α β : Type} (L : List α) (f₁ f₂ : α → List β),
      (∀ x ∈ L, List.Perm (f₁ x) (f₂ x)) → List.Perm (L.flatMap f₁) (L.flatMap f₂) := by
    intro α β L f₁ f₂ h
    induction L with
    | nil => exact List.Perm.nil
    | cons x xs ih =>
      simp only [List.flatMap_cons]
      exact (h x List.mem_cons_self).append (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
  have hFlatMapFilter : ∀ {α β : Type} (L : List α) (p : α → Bool) (f : α → List β),
      (∀ x ∈ L, p x = false → f x = []) → L.flatMap f = (L.filter p).flatMap f := by
    intro α β L p f h
    induction L with
    | nil => rfl
    | cons x xs ih =>
      have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      cases hpx : p x
      · simp [hpx, h x List.mem_cons_self hpx, ih']
      · simp [hpx, ih']
  have hFlatMapSingleton : ∀ {α β : Type} (L : List α) (f : α → β),
      L.flatMap (fun x => [f x]) = L.map f := by
    intro α β L f
    induction L with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have hRimSubstInj : ∀ c : Fin W.n, Function.Injective (rimSubst W.n c) := by
    intro c u₁ u₂ heq
    dsimp only [rimSubst] at heq
    by_cases h1 : u₁ = c <;> by_cases h2 : u₂ = c
    · exact h1.trans h2.symm
    · simp only [h1, h2, ↓reduceIte] at heq
      exact absurd heq.symm (Fin.castSucc_ne_last u₂)
    · simp only [h1, h2, ↓reduceIte] at heq
      exact absurd heq (Fin.castSucc_ne_last u₁)
    · simp only [h1, h2, ↓reduceIte] at heq
      exact Fin.castSucc_injective W.n heq
  have hTetMap : ∀ {m₁ m₂ : ℕ} (φ : Fin m₁ → Fin m₂) (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      tetFinset (rimMapTet φ t) = (tetFinset t).image φ := by
    intro m₁ m₂ φ t
    ext x
    simp [tetFinset, rimMapTet]
  have hImageSubstNotMem : ∀ (c : Fin W.n) (s : Finset (Fin W.n)),
      c ∉ s → s.image (rimSubst W.n c) = s.image Fin.castSucc := by
    intro c s hc
    refine Finset.image_congr (fun u hu => ?_)
    have hne : u ≠ c := fun h => hc (h ▸ hu)
    simp [rimSubst, hne]
  have hCastSubCast : ∀ A B : Finset (Fin W.n),
      A.image Fin.castSucc ⊆ B.image Fin.castSucc ↔ A ⊆ B :=
    fun A B => Finset.image_subset_image_iff (Fin.castSucc_injective W.n)
  have hLastNotMemCast : ∀ B : Finset (Fin W.n), Fin.last W.n ∉ B.image Fin.castSucc := by
    intro B hm
    rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
    exact Fin.castSucc_ne_last u hu
  have hLastMemSubst : ∀ (B : Finset (Fin W.n)) (c : Fin W.n),
      Fin.last W.n ∈ B.image (rimSubst W.n c) ↔ c ∈ B := by
    intro B c
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, hvB, hv⟩
      by_cases hvc : v = c
      · exact hvc ▸ hvB
      · simp only [rimSubst, hvc, ↓reduceIte] at hv
        exact absurd hv (Fin.castSucc_ne_last v)
    · intro hcB
      exact ⟨c, hcB, by simp [rimSubst]⟩
  have hCastSubSubst : ∀ (A B : Finset (Fin W.n)) (c : Fin W.n),
      A.image Fin.castSucc ⊆ B.image (rimSubst W.n c) ↔ A ⊆ B ∧ c ∉ A := by
    intro A B c
    constructor
    · intro hsub
      refine ⟨fun u huA => ?_, fun hcA => ?_⟩
      · have hu' : Fin.castSucc u ∈ B.image (rimSubst W.n c) := hsub (Finset.mem_image_of_mem _ huA)
        rcases Finset.mem_image.mp hu' with ⟨v, hvB, hv⟩
        by_cases hvc : v = c
        · simp only [rimSubst, hvc, ↓reduceIte] at hv
          exact absurd hv.symm (Fin.castSucc_ne_last u)
        · simp only [rimSubst, hvc, ↓reduceIte] at hv
          exact (Fin.castSucc_injective W.n hv) ▸ hvB
      · have hc' : Fin.castSucc c ∈ B.image (rimSubst W.n c) := hsub (Finset.mem_image_of_mem _ hcA)
        rcases Finset.mem_image.mp hc' with ⟨v, _, hv⟩
        by_cases hvc : v = c
        · simp only [rimSubst, hvc, ↓reduceIte] at hv
          exact Fin.castSucc_ne_last c hv.symm
        · simp only [rimSubst, hvc, ↓reduceIte] at hv
          exact hvc (Fin.castSucc_injective W.n hv)
    · rintro ⟨hAB, hcA⟩
      rw [← hImageSubstNotMem c A hcA]
      exact Finset.image_subset_image hAB
  have hInsertLastSubSubst : ∀ (g B : Finset (Fin W.n)) (c : Fin W.n),
      insert (Fin.last W.n) (g.image Fin.castSucc) ⊆ B.image (rimSubst W.n c) ↔
        c ∈ B ∧ g ⊆ B ∧ c ∉ g := by
    intro g B c
    rw [Finset.insert_subset_iff, hLastMemSubst, hCastSubSubst]
  let oldPart : Finset (Fin (W.n + 1)) → Finset (Fin W.n) :=
    fun s' => Finset.univ.filter (fun u => Fin.castSucc u ∈ s')
  have hOldPartNoLast : ∀ s' : Finset (Fin (W.n + 1)),
      Fin.last W.n ∉ s' →
      s' = (oldPart s').image Fin.castSucc ∧ (oldPart s').card = s'.card := by
    intro s' hno
    have hEq : s' = (oldPart s').image Fin.castSucc := by
      ext x
      refine Fin.lastCases ?_ ?_ x
      · simp [hno, hLastNotMemCast]
      · intro u
        simp [oldPart, Fin.castSucc_inj]
    refine ⟨hEq, ?_⟩
    conv_rhs => rw [hEq]
    exact (Finset.card_image_of_injective _ (Fin.castSucc_injective W.n)).symm
  have hOldPartWithLast : ∀ s' : Finset (Fin (W.n + 1)),
      Fin.last W.n ∈ s' →
      s' = insert (Fin.last W.n) ((oldPart s').image Fin.castSucc) ∧
        (oldPart s').card + 1 = s'.card := by
    intro s' hyes
    have hEq : s' = insert (Fin.last W.n) ((oldPart s').image Fin.castSucc) := by
      ext x
      refine Fin.lastCases ?_ ?_ x
      · simp [hyes]
      · intro u
        simp [oldPart, Fin.castSucc_inj, Fin.castSucc_ne_last u]
    refine ⟨hEq, ?_⟩
    conv_rhs => rw [hEq]
    rw [Finset.card_insert_of_notMem (hLastNotMemCast _),
      Finset.card_image_of_injective _ (Fin.castSucc_injective W.n)]
  have hSortDiffToFinset : ∀ g : Finset (Fin W.n),
      ((σ.sort (· ≤ ·)).filter (fun c => decide (c ∉ g))).toFinset = σ \ g := by
    intro g
    ext x
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sort (· ≤ ·),
      decide_eq_true_eq, Finset.mem_sdiff]
  have hSortDiffLen : ∀ g : Finset (Fin W.n),
      ((σ.sort (· ≤ ·)).filter (fun c => decide (c ∉ g))).length = (σ \ g).card := by
    intro g
    have hnd := (σ.sort_nodup (· ≤ ·)).filter (fun c => decide (c ∉ g))
    rw [← List.toFinset_card_of_nodup hnd, hSortDiffToFinset g]
  have hSortDiffSingleton : ∀ (g : Finset (Fin W.n)) (c₀ : Fin W.n),
      σ \ g = {c₀} → (σ.sort (· ≤ ·)).filter (fun c => decide (c ∉ g)) = [c₀] := by
    intro g c₀ hEq
    have hnd := (σ.sort_nodup (· ≤ ·)).filter (fun c => decide (c ∉ g))
    have hperm : ((σ.sort (· ≤ ·)).filter (fun c => decide (c ∉ g))).Perm [c₀] := by
      refine List.perm_of_nodup_nodup_toFinset_eq hnd (List.nodup_singleton c₀) ?_
      rw [hSortDiffToFinset g, hEq]
      ext x; simp
    exact List.perm_singleton.mp hperm
  have hSortDiffPairPerm : ∀ (g : Finset (Fin W.n)) (p q : Fin W.n),
      p ≠ q → σ \ g = {p, q} →
      ((σ.sort (· ≤ ·)).filter (fun c => decide (c ∉ g))).Perm [p, q] := by
    intro g p q hpq hEq
    have hnd := (σ.sort_nodup (· ≤ ·)).filter (fun c => decide (c ∉ g))
    have hnd2 : ([p, q] : List (Fin W.n)).Nodup := by simp [hpq]
    refine List.perm_of_nodup_nodup_toFinset_eq hnd hnd2 ?_
    rw [hSortDiffToFinset g, hEq]
    ext x; simp
  have hSortTriplePerm : ∀ (p q r : Fin W.n),
      p ≠ q → p ≠ r → q ≠ r → σ = {p, q, r} →
      (σ.sort (· ≤ ·)).Perm [p, q, r] := by
    intro p q r hpq hpr hqr hEq
    have hnd := σ.sort_nodup (· ≤ ·)
    have hnd3 : ([p, q, r] : List (Fin W.n)).Nodup := by simp [hpq, hpr, hqr]
    refine List.perm_of_nodup_nodup_toFinset_eq hnd hnd3 ?_
    ext x
    simp [hEq]
  have hFourSdiffPair : ∀ {S : Finset (Fin W.n)} {a b x y : Fin W.n},
      S = {a, b, x, y} → x ≠ a → x ≠ b → y ≠ a → y ≠ b →
      S \ {a, b} = {x, y} := by
    intro S a b x y hS hxa hxb hya hyb
    ext z
    rw [hS]
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by rintro (rfl | rfl); exact hxa rfl; exact hxb rfl⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by rintro (rfl | rfl); exact hya rfl; exact hyb rfl⟩
  have hCardSuccDiffOne : ∀ {T A : Finset (Fin W.n)} {k : ℕ},
      A ⊆ T → T.card = k + 1 → A.card = k →
      ∃ z : Fin W.n, z ∉ A ∧ T \ A = {z} ∧ T = insert z A := by
    intro T A k hAT hT hA
    have hsd_card : (T \ A).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card hAT
      omega
    rcases Finset.card_eq_one.mp hsd_card with ⟨z, hz_eq⟩
    have hz_mem : z ∈ T \ A := by rw [hz_eq]; exact Finset.mem_singleton_self z
    have hz_not : z ∉ A := (Finset.mem_sdiff.mp hz_mem).2
    refine ⟨z, hz_not, hz_eq, ?_⟩
    have hU := (Finset.sdiff_union_of_subset hAT).symm
    rw [hz_eq, Finset.singleton_union] at hU
    exact hU

  
  let perTet : (Fin W.n × Fin W.n × Fin W.n × Fin W.n) →
      List (Fin (W.n + 1) × Fin (W.n + 1) × Fin (W.n + 1) × Fin (W.n + 1)) :=
    fun t =>
      if σ ⊆ tetFinset t then
        (σ.sort (· ≤ ·)).map (fun c => rimMapTet (rimSubst W.n c) t)
      else
        [rimMapTet Fin.castSucc t]
  have hBdryType1 : ∀ f : Finset (Fin W.n), f.card = 3 →
      (W'.isBdryFace (f.image Fin.castSucc) ↔ ¬ (σ ⊆ f) ∧ W.isBdryFace f) := by
    intro f hf3
    have hf'_card : (f.image Fin.castSucc).card = 3 := by
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective W.n)]
      exact hf3
    change ((f.image Fin.castSucc).card = 3 ∧
      ((W.tets.flatMap perTet).filter
        (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length = 1) ↔
      ¬ (σ ⊆ f) ∧ (f.card = 3 ∧ (W.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1)
    rw [List.filter_flatMap, List.length_flatMap]
    by_cases hσf : σ ⊆ f
    · have hZero : (W.tets.map (fun t =>
          ((perTet t).filter (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length)).sum = 0 := by
        refine List.sum_eq_zero ?_
        intro k hk
        rcases List.mem_map.mp hk with ⟨t, _, rfl⟩
        dsimp only [perTet]
        split_ifs with hσt
        · rw [List.filter_map, List.length_map, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro c hc
          have hc_σ : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc
          have hc_f : c ∈ f := hσf hc_σ
          simp only [Function.comp_apply, hTetMap, decide_eq_true_eq]
          intro hsub
          exact (hCastSubSubst f (tetFinset t) c).mp hsub |>.2 hc_f
        · have hnot_ft : ¬ (f ⊆ tetFinset t) := fun hft => hσt (hσf.trans hft)
          simp [hTetMap, hCastSubCast, hnot_ft]
      rw [hZero]
      simp [hσf]
    · have hMapEq : W.tets.map (fun t =>
          ((perTet t).filter (fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t'))).length) =
          W.tets.map (fun t => if decide (f ⊆ tetFinset t) then 1 else 0) := by
        refine List.map_congr_left (fun t ht => ?_)
        dsimp only [perTet]
        by_cases hσt : σ ⊆ tetFinset t
        · simp only [hσt, ↓reduceIte]
          rw [List.filter_map, List.length_map]
          by_cases hft : f ⊆ tetFinset t
          · have hFiltEq :
                (σ.sort (· ≤ ·)).filter
                  ((fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t')) ∘
                    fun c => rimMapTet (rimSubst W.n c) t) =
                (σ.sort (· ≤ ·)).filter (fun c => decide (c ∉ f)) := by
              refine List.filter_congr (fun c _ => ?_)
              simp only [Function.comp_apply, hTetMap, decide_eq_decide]
              rw [hCastSubSubst]
              exact ⟨fun h => h.2, fun h => ⟨hft, h⟩⟩
            rw [hFiltEq, hSortDiffLen f]
            have hle1 : (σ \ f).card ≤ 1 := by
              have hsub_sd : σ \ f ⊆ tetFinset t \ f := Finset.sdiff_subset_sdiff hσt Finset.Subset.rfl
              have hle := Finset.card_le_card hsub_sd
              have hcard_sd := Finset.card_sdiff_add_card_eq_card hft
              have ht4 := hTetCard4 t ht
              omega
            have hge1 : 1 ≤ (σ \ f).card := Finset.one_le_card.mpr (Finset.sdiff_nonempty.mpr hσf)
            simp only [decide_eq_true hft, ↓reduceIte]
            omega
          · have hEmpty :
                (σ.sort (· ≤ ·)).filter
                  ((fun t' => decide (f.image Fin.castSucc ⊆ tetFinset t')) ∘
                    fun c => rimMapTet (rimSubst W.n c) t) = [] := by
              rw [List.filter_eq_nil_iff]
              intro c _
              simp only [Function.comp_apply, hTetMap, decide_eq_true_eq]
              intro hsub
              exact hft ((hCastSubSubst f (tetFinset t) c).mp hsub).1
            rw [hEmpty]
            simp [hft]
        · simp only [hσt, ↓reduceIte]
          by_cases hft : f ⊆ tetFinset t <;> simp [hTetMap, hCastSubCast, hft]
      rw [hMapEq, hSumIndBool W.tets (fun t => decide (f ⊆ tetFinset t)) 1, Nat.one_mul]
      simp [hf'_card, hf3, hσf]
  have hBdryType2 : ∀ g : Finset (Fin W.n), g.card = 2 →
      (W'.isBdryFace (insert (Fin.last W.n) (g.image Fin.castSucc)) ↔
        (σ \ g).card = 1 ∧ W.isBdryFace (σ ∪ g)) := by
    intro g hg2
    let f' : Finset (Fin (W.n + 1)) := insert (Fin.last W.n) (g.image Fin.castSucc)
    have hf'_card : f'.card = 3 := by
      dsimp only [f']
      rw [Finset.card_insert_of_notMem (hLastNotMemCast g),
        Finset.card_image_of_injective _ (Fin.castSucc_injective W.n), hg2]
    change (f'.card = 3 ∧
      ((W.tets.flatMap perTet).filter (fun t' => decide (f' ⊆ tetFinset t'))).length = 1) ↔
      (σ \ g).card = 1 ∧
        ((σ ∪ g).card = 3 ∧ (W.tets.filter (fun t => decide (σ ∪ g ⊆ tetFinset t))).length = 1)
    rw [List.filter_flatMap, List.length_flatMap]
    have hMapEq : W.tets.map (fun t => ((perTet t).filter (fun t' => decide (f' ⊆ tetFinset t'))).length) =
        W.tets.map (fun t => if decide (σ ∪ g ⊆ tetFinset t) then (σ \ g).card else 0) := by
      refine List.map_congr_left (fun t _ => ?_)
      dsimp only [perTet]
      by_cases hσt : σ ⊆ tetFinset t
      · simp only [hσt, ↓reduceIte]
        rw [List.filter_map, List.length_map]
        by_cases hgt : g ⊆ tetFinset t
        · have h_ug : σ ∪ g ⊆ tetFinset t := Finset.union_subset hσt hgt
          have hFiltEq :
              (σ.sort (· ≤ ·)).filter
                ((fun t' => decide (f' ⊆ tetFinset t')) ∘
                  fun c => rimMapTet (rimSubst W.n c) t) =
              (σ.sort (· ≤ ·)).filter (fun c => decide (c ∉ g)) := by
            refine List.filter_congr (fun c hc => ?_)
            have hc_t : c ∈ tetFinset t := hσt ((Finset.mem_sort (· ≤ ·)).mp hc)
            simp only [Function.comp_apply, hTetMap, f', decide_eq_decide]
            rw [hInsertLastSubSubst]
            exact ⟨fun h => h.2.2, fun h => ⟨hc_t, hgt, h⟩⟩
          rw [hFiltEq, hSortDiffLen g]
          simp [h_ug]
        · have hnot_ug : ¬ (σ ∪ g ⊆ tetFinset t) :=
            fun h => hgt ((Finset.subset_union_right : g ⊆ σ ∪ g).trans h)
          have hEmpty :
              (σ.sort (· ≤ ·)).filter
                ((fun t' => decide (f' ⊆ tetFinset t')) ∘
                  fun c => rimMapTet (rimSubst W.n c) t) = [] := by
            rw [List.filter_eq_nil_iff]
            intro c _
            simp only [Function.comp_apply, hTetMap, f', decide_eq_true_eq]
            intro hsub
            exact hgt ((hInsertLastSubSubst g (tetFinset t) c).mp hsub).2.1
          rw [hEmpty]
          simp [hnot_ug]
      · simp only [hσt, ↓reduceIte]
        have hnot_ug : ¬ (σ ∪ g ⊆ tetFinset t) :=
          fun h => hσt ((Finset.subset_union_left : σ ⊆ σ ∪ g).trans h)
        have hnot_f' : ¬ (f' ⊆ (tetFinset t).image Fin.castSucc) := by
          intro hsub
          exact hLastNotMemCast (tetFinset t) (hsub (Finset.mem_insert_self _ _))
        simp [hTetMap, hnot_f', hnot_ug]
    rw [hMapEq, hSumIndBool W.tets (fun t => decide (σ ∪ g ⊆ tetFinset t)) (σ \ g).card, mul_eq_one]
    have hCardUnion : (σ \ g).card = 1 → (σ ∪ g).card = 3 := by
      intro h1
      rw [← Finset.sdiff_union_self_eq_union, Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        h1, hg2]
    constructor
    · rintro ⟨_, h1, hlen1⟩
      exact ⟨h1, hCardUnion h1, hlen1⟩
    · rintro ⟨h1, _, hlen1⟩
      exact ⟨hf'_card, h1, hlen1⟩

  
  intro e he_card he_simp
  change edgeLinkSpec (∃ f : Finset (Fin W'.n), W'.isBdryFace f ∧ e ⊆ f)
    ((W'.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e))
  by_cases hLastInE : Fin.last W.n ∈ e
  · 
    obtain ⟨he_ins, he_old_card⟩ := hOldPartWithLast e hLastInE
    have hu_card1 : (oldPart e).card = 1 := by omega
    rcases Finset.card_eq_one.mp hu_card1 with ⟨u, hu_eq⟩
    have he_eq : e = {Fin.castSucc u, Fin.last W.n} := by
      rw [he_ins, hu_eq, Finset.image_singleton, Finset.pair_comm]
    let τ : Finset (Fin W.n) := insert u σ
    let L_τ := W.tets.filter (fun t => decide (τ ⊆ tetFinset t))
    let l_ne := (σ.sort (· ≤ ·)).filter (fun c => decide (c ≠ u))
    let lk_W' := (W'.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
    
    obtain ⟨t_wit, ht_wit_mem, hτ_twit⟩ : ∃ t_wit ∈ W.tets, τ ⊆ tetFinset t_wit := by
      rcases he_simp.2 with ⟨t', ht'_mem, he_sub_t'⟩
      rcases List.mem_flatMap.mp ht'_mem with ⟨t_wit, ht_wit_mem, ht'_per⟩
      dsimp only [perTet] at ht'_per
      by_cases hσt : σ ⊆ tetFinset t_wit
      · simp only [hσt, ↓reduceIte, List.mem_map] at ht'_per
        rcases ht'_per with ⟨c, _, rfl⟩
        rw [he_eq, Finset.pair_comm, hTetMap] at he_sub_t'
        have hu_in : u ∈ tetFinset t_wit := by
          have hsub : insert (Fin.last W.n) (({u} : Finset (Fin W.n)).image Fin.castSucc) ⊆
              (tetFinset t_wit).image (rimSubst W.n c) := by
            simpa using he_sub_t'
          exact ((hInsertLastSubSubst {u} (tetFinset t_wit) c).mp hsub).2.1
            (Finset.mem_singleton_self u)
        exact ⟨t_wit, ht_wit_mem, Finset.insert_subset_iff.mpr ⟨hu_in, hσt⟩⟩
      · simp only [hσt, ↓reduceIte, List.mem_singleton] at ht'_per
        subst ht'_per
        rw [he_eq, hTetMap] at he_sub_t'
        exact absurd (he_sub_t' (by simp)) (hLastNotMemCast _)
    
    have hLkApex : lk_W' = L_τ.flatMap (fun t =>
        l_ne.map (fun c => (tetFinset t \ {c, u}).image Fin.castSucc)) := by
      dsimp only [lk_W']
      change ((W.tets.flatMap perTet).filter (fun t' => decide (e ⊆ tetFinset t'))).map
        (fun t' => tetFinset t' \ e) = _
      rw [List.filter_flatMap, List.map_flatMap]
      let perSpoke : (Fin W.n × Fin W.n × Fin W.n × Fin W.n) → List (Finset (Fin (W.n + 1))) :=
        fun t => ((perTet t).filter (fun t' => decide (e ⊆ tetFinset t'))).map
          (fun t' => tetFinset t' \ e)
      have hPerEmpty : ∀ t ∈ W.tets, decide (τ ⊆ tetFinset t) = false → perSpoke t = [] := by
        intro t _ hfalse
        have hnot_τ : ¬ (τ ⊆ tetFinset t) := of_decide_eq_false hfalse
        dsimp only [perSpoke, perTet]
        split_ifs with hσt
        · have hu_not : u ∉ tetFinset t :=
            fun hu => hnot_τ (Finset.insert_subset_iff.mpr ⟨hu, hσt⟩)
          rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
          intro t' ht'
          rcases List.mem_map.mp ht' with ⟨c, _, rfl⟩
          simp only [decide_eq_true_eq, he_eq, hTetMap]
          intro hsub
          have hsub' : insert (Fin.last W.n) (({u} : Finset (Fin W.n)).image Fin.castSucc) ⊆
              (tetFinset t).image (rimSubst W.n c) := by
            rw [Finset.image_singleton, Finset.pair_comm]; exact hsub
          exact hu_not (((hInsertLastSubSubst {u} (tetFinset t) c).mp hsub').2.1
            (Finset.mem_singleton_self u))
        · have hnot_e : ¬ (e ⊆ (tetFinset t).image Fin.castSucc) :=
            fun hsub => hLastNotMemCast _ (hsub (by rw [he_eq]; simp))
          simp [hTetMap, hnot_e]
      rw [hFlatMapFilter W.tets (fun t => decide (τ ⊆ tetFinset t)) perSpoke hPerEmpty]
      refine List.flatMap_congr (fun t ht_L => ?_)
      have hτ_t : τ ⊆ tetFinset t := of_decide_eq_true (List.mem_filter.mp ht_L).2
      have hu_t : u ∈ tetFinset t := hτ_t (Finset.mem_insert_self u σ)
      have hσ_t : σ ⊆ tetFinset t := (Finset.subset_insert u σ).trans hτ_t
      dsimp only [perSpoke, perTet]
      simp only [hσ_t, ↓reduceIte]
      rw [List.filter_map, List.map_map]
      have hFiltEq :
          (σ.sort (· ≤ ·)).filter
            ((fun t' => decide (e ⊆ tetFinset t')) ∘ fun c => rimMapTet (rimSubst W.n c) t) =
          l_ne := by
        refine List.filter_congr (fun c hc => ?_)
        have hc_t : c ∈ tetFinset t := hσ_t ((Finset.mem_sort (· ≤ ·)).mp hc)
        simp only [Function.comp_apply, hTetMap, decide_eq_decide]
        have he_ins' : e = insert (Fin.last W.n) (({u} : Finset (Fin W.n)).image Fin.castSucc) := by
          rw [he_eq, Finset.image_singleton, Finset.pair_comm]
        rw [he_ins', hInsertLastSubSubst, Finset.singleton_subset_iff, Finset.mem_singleton]
        exact ⟨fun h => h.2.2, fun h => ⟨hc_t, hu_t, h⟩⟩
      rw [hFiltEq]
      refine List.map_congr_left (fun c hc_ne => ?_)
      have hcu : c ≠ u := of_decide_eq_true (List.mem_filter.mp hc_ne).2
      simp only [Function.comp_apply, hTetMap, he_eq]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨v, hv_t, rfl⟩, hnot⟩
        by_cases hvc : v = c
        · subst hvc
          simp [rimSubst] at hnot
        · simp only [rimSubst, hvc, ↓reduceIte, Fin.castSucc_inj, Fin.castSucc_ne_last v,
            or_false] at hnot ⊢
          exact ⟨v, ⟨hv_t, fun h => by rcases h with rfl | rfl; exact hvc rfl; exact hnot rfl⟩, rfl⟩
      · rintro ⟨v, ⟨hv_t, hv_not⟩, rfl⟩
        have hvc : v ≠ c := fun h => hv_not (Or.inl h)
        have hvu : v ≠ u := fun h => hv_not (Or.inr h)
        refine ⟨⟨v, hv_t, by simp [rimSubst, hvc]⟩, ?_⟩
        simp [Fin.castSucc_inj, hvu, Fin.castSucc_ne_last v]
    
    have hApexBdryIff :
        (∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ e ⊆ f') ↔
        (∃ g : Finset (Fin W.n), g.card = 2 ∧ u ∈ g ∧ (σ \ g).card = 1 ∧ W.isBdryFace (σ ∪ g)) := by
      constructor
      · rintro ⟨f', hf'_bdry, he_f'⟩
        have hlast_f' : Fin.last W.n ∈ f' := he_f' (by rw [he_eq]; simp)
        obtain ⟨hf'_ins, hg_card1⟩ := hOldPartWithLast f' hlast_f'
        have hf'_card3 : f'.card = 3 := hf'_bdry.1
        have hg_card2 : (oldPart f').card = 2 := by omega
        have hu_g : u ∈ oldPart f' := by
          have hu_f' : Fin.castSucc u ∈ f' := he_f' (by rw [he_eq]; simp)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_f'⟩
        rw [hf'_ins] at hf'_bdry
        obtain ⟨hsd1, hbdry_ug⟩ := (hBdryType2 (oldPart f') hg_card2).mp hf'_bdry
        exact ⟨oldPart f', hg_card2, hu_g, hsd1, hbdry_ug⟩
      · rintro ⟨g, hg2, hu_g, hsd1, hbdry_ug⟩
        refine ⟨insert (Fin.last W.n) (g.image Fin.castSucc),
          (hBdryType2 g hg2).mpr ⟨hsd1, hbdry_ug⟩, ?_⟩
        rw [he_eq]
        refine Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu_g), ?_⟩
        exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    rcases hσ_inBdry with ⟨f₀, hf₀_bdry, hσ_f₀⟩
    by_cases hu_σ : u ∈ σ
    · 
      have hτ_eq_σ : τ = σ := Finset.insert_eq_of_mem hu_σ
      have hl_ne_eq : l_ne = (σ.sort (· ≤ ·)).filter (fun c => decide (c ∉ ({u} : Finset (Fin W.n)))) := by
        refine List.filter_congr (fun c _ => ?_)
        simp
      rcases hσ_card with hσ2 | hσ3
      · 
        obtain ⟨b, hb_not_u, hbu_eq, hσ_eq_bu⟩ :=
          hCardSuccDiffOne (Finset.singleton_subset_iff.mpr hu_σ) hσ2 (Finset.card_singleton u)
        have hbu_ne : b ≠ u := Finset.notMem_singleton.mp hb_not_u
        have hl_ne_b : l_ne = [b] := by
          rw [hl_ne_eq]
          exact hSortDiffSingleton {u} b hbu_eq
        have hLkS1 : lk_W' =
            ((W.tets.filter (fun t => decide (σ ⊆ tetFinset t))).map
              (fun t => tetFinset t \ σ)).map (Finset.image Fin.castSucc) := by
          rw [hLkApex, hl_ne_b]
          have hLτ : L_τ = W.tets.filter (fun t => decide (σ ⊆ tetFinset t)) := by
            dsimp only [L_τ]; rw [hτ_eq_σ]
          rw [hLτ]
          have hbu_σ : ({b, u} : Finset (Fin W.n)) = σ := hσ_eq_bu.symm
          simp only [List.map_singleton, hbu_σ]
          rw [hFlatMapSingleton, List.map_map]
          rfl
        have hσ_simp : W.isSimplexOf σ := by
          refine ⟨⟨u, hu_σ⟩, t_wit, ht_wit_mem, ?_⟩
          rwa [← hτ_eq_σ]
        have he_bdry : ∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ e ⊆ f' := by
          obtain ⟨v, hv_not_σ, _, hf₀_eq⟩ := hCardSuccDiffOne hσ_f₀ hf₀_bdry.1 hσ2
          have huv_ne : u ≠ v := fun h => hv_not_σ (h ▸ hu_σ)
          have hbv_ne : b ≠ v := fun h => hv_not_σ (h ▸ (hσ_eq_bu ▸ Finset.mem_insert_self b {u}))
          refine hApexBdryIff.mpr ⟨{u, v}, Finset.card_pair huv_ne, by simp, ?_, ?_⟩
          · have hsd_eq : σ \ {u, v} = {b} := by
              rw [hσ_eq_bu]
              ext z
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hnot⟩
                · rfl
                · exact absurd (Or.inl rfl) hnot
              · rintro rfl
                exact ⟨Or.inl rfl, by rintro (rfl | rfl); exact hbu_ne rfl; exact hbv_ne rfl⟩
            rw [hsd_eq, Finset.card_singleton]
          · have hug_eq : σ ∪ {u, v} = f₀ := by
              rw [hf₀_eq, hσ_eq_bu]
              ext z; simp; tauto
            rwa [hug_eq]
        have hσ_bdry : ∃ f : Finset (Fin W.n), W.isBdryFace f ∧ σ ⊆ f := ⟨f₀, hf₀_bdry, hσ_f₀⟩
        exact hMapSpec (Fin.castSucc : Fin W.n → Fin (W.n + 1)) (Fin.castSucc_injective W.n)
          ⟨fun _ => hσ_bdry, fun _ => he_bdry⟩ (List.Perm.of_eq hLkS1) (hL8 σ hσ2 hσ_simp)
      · 
        have hσ_eq_f₀ : σ = f₀ := Finset.eq_of_subset_of_card_le hσ_f₀ (by rw [hf₀_bdry.1, hσ3])
        have hσ_bdryFace : W.isBdryFace σ := hσ_eq_f₀ ▸ hf₀_bdry
        have hLτ_len1 : L_τ.length = 1 := by
          dsimp only [L_τ]; rw [hτ_eq_σ]; exact hσ_bdryFace.2
        rcases List.length_eq_one_iff.mp hLτ_len1 with ⟨t₀, hLτ_eq⟩
        have ht₀_filt : t₀ ∈ L_τ := by rw [hLτ_eq]; exact List.mem_singleton_self t₀
        have ht₀_mem : t₀ ∈ W.tets := (List.mem_filter.mp ht₀_filt).1
        have hσ_t₀ : σ ⊆ tetFinset t₀ :=
          hτ_eq_σ ▸ of_decide_eq_true (List.mem_filter.mp ht₀_filt).2
        obtain ⟨d₀, hd₀_not_σ, _, ht₀_ins⟩ :=
          hCardSuccDiffOne hσ_t₀ (hTetCard4 t₀ ht₀_mem) hσ3
        have hsd_u_card2 : (σ \ {u}).card = 2 := by
          have h := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hu_σ)
          rw [hσ3, Finset.card_singleton] at h; omega
        rcases Finset.card_eq_two.mp hsd_u_card2 with ⟨p, q, hpq_ne, hpq_eq⟩
        have hp_mem : p ∈ σ \ {u} := by rw [hpq_eq]; simp
        have hq_mem : q ∈ σ \ {u} := by rw [hpq_eq]; simp
        have hp_σ : p ∈ σ := (Finset.mem_sdiff.mp hp_mem).1
        have hq_σ : q ∈ σ := (Finset.mem_sdiff.mp hq_mem).1
        have hpu_ne : p ≠ u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hp_mem).2
        have hqu_ne : q ≠ u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hq_mem).2
        have hpd₀_ne : p ≠ d₀ := fun h => hd₀_not_σ (h ▸ hp_σ)
        have hqd₀_ne : q ≠ d₀ := fun h => hd₀_not_σ (h ▸ hq_σ)
        have hud₀_ne : u ≠ d₀ := fun h => hd₀_not_σ (h ▸ hu_σ)
        have hσ_upq : σ = {p, q, u} := by
          have hU := (Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hu_σ)).symm
          rw [hpq_eq] at hU
          ext z; rw [hU]; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        have ht₀_p : tetFinset t₀ \ {p, u} = {q, d₀} := by
          refine hFourSdiffPair ?_ hpq_ne.symm hqu_ne hpd₀_ne.symm hud₀_ne.symm
          rw [ht₀_ins, hσ_upq]; ext z; simp; tauto
        have ht₀_q : tetFinset t₀ \ {q, u} = {p, d₀} := by
          refine hFourSdiffPair ?_ hpq_ne hpu_ne hqd₀_ne.symm hud₀_ne.symm
          rw [ht₀_ins, hσ_upq]; ext z; simp; tauto
        have hl_ne_perm : l_ne.Perm [p, q] := by
          rw [hl_ne_eq]
          exact hSortDiffPairPerm {u} p q hpq_ne hpq_eq
        have hLkPerm : lk_W'.Perm
            [({Fin.castSucc q, Fin.castSucc d₀} : Finset (Fin W'.n)),
             ({Fin.castSucc p, Fin.castSucc d₀} : Finset (Fin W'.n))] := by
          rw [hLkApex, hLτ_eq, List.flatMap_singleton]
          have hpm := hl_ne_perm.map (fun c => (tetFinset t₀ \ {c, u}).image Fin.castSucc)
          simpa [ht₀_p, ht₀_q] using hpm
        have he_bdry : ∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ e ⊆ f' := by
          refine hApexBdryIff.mpr ⟨{u, p}, Finset.card_pair hpu_ne.symm, by simp, ?_, ?_⟩
          · have hsd_eq : σ \ {u, p} = {q} := by
              rw [hσ_upq]
              ext z
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, hnot⟩
                · exact absurd (Or.inr rfl) hnot
                · rfl
                · exact absurd (Or.inl rfl) hnot
              · rintro rfl
                exact ⟨Or.inr (Or.inl rfl), by rintro (rfl | rfl); exact hqu_ne rfl; exact hpq_ne.symm rfl⟩
            rw [hsd_eq, Finset.card_singleton]
          · have hug_eq : σ ∪ {u, p} = σ := by
              rw [hσ_upq]; ext z; simp; tauto
            rwa [hug_eq]
        exact hPath2Spec (Fin.castSucc q) (Fin.castSucc p) (Fin.castSucc d₀)
          (Fin.castSucc_inj.not.mpr hpq_ne.symm)
          (Fin.castSucc_inj.not.mpr hqd₀_ne)
          (Fin.castSucc_inj.not.mpr hpd₀_ne)
          he_bdry hLkPerm
    · 
      have hl_ne_sort : l_ne = σ.sort (· ≤ ·) := by
        rw [List.filter_eq_self]
        intro c hc
        have hc_σ : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc
        exact decide_eq_true (fun h => hu_σ (h ▸ hc_σ))
      rcases hσ_card with hσ2 | hσ3
      · 
        have hτ_card3 : τ.card = 3 := by
          dsimp only [τ]
          rw [Finset.card_insert_of_notMem hu_σ, hσ2]
        have hτ_simp : W.isSimplexOf τ :=
          ⟨⟨u, Finset.mem_insert_self u σ⟩, t_wit, ht_wit_mem, hτ_twit⟩
        rcases Finset.card_eq_two.mp hσ2 with ⟨p, q, hpq_ne, hσ_pq⟩
        have hpu_ne : p ≠ u := fun h => hu_σ (h ▸ (hσ_pq ▸ by simp))
        have hqu_ne : q ≠ u := fun h => hu_σ (h ▸ (hσ_pq ▸ by simp))
        have hl_ne_perm : l_ne.Perm [p, q] := by
          have hl_eq : l_ne = (σ.sort (· ≤ ·)).filter (fun c => decide (c ∉ (∅ : Finset (Fin W.n)))) := by
            rw [hl_ne_sort]; symm; simp
          rw [hl_eq]
          exact hSortDiffPairPerm ∅ p q hpq_ne (by simpa using hσ_pq)
        have hPerTet_τ : ∀ (t : Fin W.n × Fin W.n × Fin W.n × Fin W.n) (y : Fin W.n),
            y ∉ τ → tetFinset t = insert y τ →
            (l_ne.map (fun c => (tetFinset t \ {c, u}).image Fin.castSucc)).Perm
              [({Fin.castSucc q, Fin.castSucc y} : Finset (Fin W'.n)),
               ({Fin.castSucc p, Fin.castSucc y} : Finset (Fin W'.n))] := by
          intro t y hy_not ht_eq
          have hyu : y ≠ u := fun h => hy_not (h ▸ Finset.mem_insert_self u σ)
          have hyp : y ≠ p := fun h => hy_not (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have hyq : y ≠ q := fun h => hy_not (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have htp : tetFinset t \ {p, u} = {q, y} := by
            refine hFourSdiffPair ?_ hpq_ne.symm hqu_ne hyp hyu
            rw [ht_eq]; dsimp only [τ]; rw [hσ_pq]; ext z; simp; tauto
          have htq : tetFinset t \ {q, u} = {p, y} := by
            refine hFourSdiffPair ?_ hpq_ne hpu_ne hyq hyu
            rw [ht_eq]; dsimp only [τ]; rw [hσ_pq]; ext z; simp; tauto
          have hpm := hl_ne_perm.map (fun c => (tetFinset t \ {c, u}).image Fin.castSucc)
          simpa [htp, htq] using hpm
        have hLτ_12 : L_τ.length = 1 ∨ L_τ.length = 2 := hL7 τ hτ_card3 hτ_simp
        rcases hLτ_12 with hLτ1 | hLτ2
        · 
          rcases List.length_eq_one_iff.mp hLτ1 with ⟨t₁, hLτ_eq⟩
          have ht₁_filt : t₁ ∈ L_τ := by rw [hLτ_eq]; exact List.mem_singleton_self t₁
          have ht₁_mem : t₁ ∈ W.tets := (List.mem_filter.mp ht₁_filt).1
          have hτ_t₁ : τ ⊆ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁_filt).2
          obtain ⟨y₁, hy₁_not, _, ht₁_ins⟩ :=
            hCardSuccDiffOne hτ_t₁ (hTetCard4 t₁ ht₁_mem) hτ_card3
          have hy₁p : y₁ ≠ p := fun h => hy₁_not (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have hy₁q : y₁ ≠ q := fun h => hy₁_not (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have hLkPerm : lk_W'.Perm
              [({Fin.castSucc q, Fin.castSucc y₁} : Finset (Fin W'.n)),
               ({Fin.castSucc p, Fin.castSucc y₁} : Finset (Fin W'.n))] := by
            rw [hLkApex, hLτ_eq, List.flatMap_singleton]
            exact hPerTet_τ t₁ y₁ hy₁_not ht₁_ins
          have he_bdry : ∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ e ⊆ f' := by
            refine hApexBdryIff.mpr ⟨{u, p}, Finset.card_pair hpu_ne.symm, by simp, ?_, ?_⟩
            · have hsd_eq : σ \ {u, p} = {q} := by
                rw [hσ_pq]
                ext z
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hnot⟩
                  · exact absurd (Or.inr rfl) hnot
                  · rfl
                · rintro rfl
                  exact ⟨Or.inr rfl, by rintro (rfl | rfl); exact hqu_ne rfl; exact hpq_ne.symm rfl⟩
              rw [hsd_eq, Finset.card_singleton]
            · have hug_eq : σ ∪ {u, p} = τ := by
                dsimp only [τ]; rw [hσ_pq]; ext z; simp; tauto
              rw [hug_eq]
              exact ⟨hτ_card3, hLτ1⟩
          exact hPath2Spec (Fin.castSucc q) (Fin.castSucc p) (Fin.castSucc y₁)
            (Fin.castSucc_inj.not.mpr hpq_ne.symm)
            (Fin.castSucc_inj.not.mpr hy₁q.symm)
            (Fin.castSucc_inj.not.mpr hy₁p.symm)
            he_bdry hLkPerm
        · 
          rcases List.length_eq_two.mp hLτ2 with ⟨t₁, t₂, hLτ_eq⟩
          have hLτ_nd : L_τ.Nodup := hTetsNodup.filter _
          rw [hLτ_eq] at hLτ_nd
          have ht12_ne : t₁ ≠ t₂ := by simpa using (List.nodup_cons.mp hLτ_nd).1
          have ht₁_filt : t₁ ∈ L_τ := by rw [hLτ_eq]; simp
          have ht₂_filt : t₂ ∈ L_τ := by rw [hLτ_eq]; simp
          have ht₁_mem : t₁ ∈ W.tets := (List.mem_filter.mp ht₁_filt).1
          have ht₂_mem : t₂ ∈ W.tets := (List.mem_filter.mp ht₂_filt).1
          have hτ_t₁ : τ ⊆ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁_filt).2
          have hτ_t₂ : τ ⊆ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂_filt).2
          obtain ⟨y₁, hy₁_not, _, ht₁_ins⟩ :=
            hCardSuccDiffOne hτ_t₁ (hTetCard4 t₁ ht₁_mem) hτ_card3
          obtain ⟨y₂, hy₂_not, _, ht₂_ins⟩ :=
            hCardSuccDiffOne hτ_t₂ (hTetCard4 t₂ ht₂_mem) hτ_card3
          have hy12_ne : y₁ ≠ y₂ := by
            intro hy_eq
            apply ht12_ne
            refine hTetInj ht₁_mem ht₂_mem ?_
            rw [ht₁_ins, ht₂_ins, hy_eq]
          have hy₁p : y₁ ≠ p := fun h => hy₁_not (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have hy₁q : y₁ ≠ q := fun h => hy₁_not (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have hy₂p : y₂ ≠ p := fun h => hy₂_not (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have hy₂q : y₂ ≠ q := fun h => hy₂_not (h ▸ Finset.mem_insert_of_mem (by rw [hσ_pq]; simp))
          have hLkPerm : lk_W'.Perm
              [({Fin.castSucc q, Fin.castSucc y₁} : Finset (Fin W'.n)),
               ({Fin.castSucc p, Fin.castSucc y₁} : Finset (Fin W'.n)),
               ({Fin.castSucc q, Fin.castSucc y₂} : Finset (Fin W'.n)),
               ({Fin.castSucc p, Fin.castSucc y₂} : Finset (Fin W'.n))] := by
            rw [hLkApex, hLτ_eq]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
            exact (hPerTet_τ t₁ y₁ hy₁_not ht₁_ins).append (hPerTet_τ t₂ y₂ hy₂_not ht₂_ins)
          have he_not_bdry : ¬ ∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ e ⊆ f' := by
            intro hb
            rcases hApexBdryIff.mp hb with ⟨g, hg2, hu_g, hsd1, hbdry_ug⟩
            have hτ_sub_ug : τ ⊆ σ ∪ g :=
              Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ hu_g, Finset.subset_union_left⟩
            have hug_card3 : (σ ∪ g).card = 3 := hbdry_ug.1
            have hτ_eq_ug : τ = σ ∪ g :=
              Finset.eq_of_subset_of_card_le hτ_sub_ug (by omega)
            have hlen1 : L_τ.length = 1 := by
              dsimp only [L_τ]; rw [hτ_eq_ug]; exact hbdry_ug.2
            omega
          exact hCyc4Spec (Fin.castSucc q) (Fin.castSucc p) (Fin.castSucc y₁) (Fin.castSucc y₂)
            (Fin.castSucc_inj.not.mpr hpq_ne.symm)
            (Fin.castSucc_inj.not.mpr hy₁q.symm)
            (Fin.castSucc_inj.not.mpr hy₂q.symm)
            (Fin.castSucc_inj.not.mpr hy₁p.symm)
            (Fin.castSucc_inj.not.mpr hy₂p.symm)
            (Fin.castSucc_inj.not.mpr hy12_ne)
            he_not_bdry hLkPerm
      · 
        have hτ_card4 : τ.card = 4 := by
          dsimp only [τ]
          rw [Finset.card_insert_of_notMem hu_σ, hσ3]
        have htwit_eq_τ : tetFinset t_wit = τ :=
          (Finset.eq_of_subset_of_card_le hτ_twit
            (by rw [hTetCard4 t_wit ht_wit_mem, hτ_card4])).symm
        have hLτ_eq : L_τ = [t_wit] := by
          have hnd : L_τ.Nodup := hTetsNodup.filter _
          have hmem : t_wit ∈ L_τ := List.mem_filter.mpr ⟨ht_wit_mem, decide_eq_true hτ_twit⟩
          have hperm : L_τ.Perm [t_wit] := by
            refine List.perm_of_nodup_nodup_toFinset_eq hnd (List.nodup_singleton t_wit) ?_
            ext t
            simp only [List.mem_toFinset, List.mem_singleton]
            constructor
            · intro ht_L
              rcases List.mem_filter.mp ht_L with ⟨ht_W, hτ_t_dec⟩
              have hτ_t : τ ⊆ tetFinset t := of_decide_eq_true hτ_t_dec
              have ht_eq : tetFinset t = τ :=
                (Finset.eq_of_subset_of_card_le hτ_t (by rw [hTetCard4 t ht_W, hτ_card4])).symm
              exact hTetInj ht_W ht_wit_mem (ht_eq.trans htwit_eq_τ.symm)
            · rintro rfl
              exact hmem
          exact List.perm_singleton.mp hperm
        rcases Finset.card_eq_three.mp hσ3 with ⟨p, q, r, hpq_ne, hpr_ne, hqr_ne, hσ_pqr⟩
        have hpu_ne : p ≠ u := fun h => hu_σ (h ▸ (hσ_pqr ▸ by simp))
        have hqu_ne : q ≠ u := fun h => hu_σ (h ▸ (hσ_pqr ▸ by simp))
        have hru_ne : r ≠ u := fun h => hu_σ (h ▸ (hσ_pqr ▸ by simp))
        have htp : tetFinset t_wit \ {p, u} = {q, r} := by
          refine hFourSdiffPair ?_ hpq_ne.symm hqu_ne hpr_ne.symm hru_ne
          rw [htwit_eq_τ]; dsimp only [τ]; rw [hσ_pqr]; ext z; simp; tauto
        have htq : tetFinset t_wit \ {q, u} = {p, r} := by
          refine hFourSdiffPair ?_ hpq_ne hpu_ne hqr_ne.symm hru_ne
          rw [htwit_eq_τ]; dsimp only [τ]; rw [hσ_pqr]; ext z; simp; tauto
        have htr : tetFinset t_wit \ {r, u} = {p, q} := by
          refine hFourSdiffPair ?_ hpr_ne hpu_ne hqr_ne hqu_ne
          rw [htwit_eq_τ]; dsimp only [τ]; rw [hσ_pqr]; ext z; simp; tauto
        have hl_ne_perm : l_ne.Perm [p, q, r] := by
          rw [hl_ne_sort]
          exact hSortTriplePerm p q r hpq_ne hpr_ne hqr_ne hσ_pqr
        have hLkPerm : lk_W'.Perm
            [({Fin.castSucc p, Fin.castSucc q} : Finset (Fin W'.n)),
             ({Fin.castSucc q, Fin.castSucc r} : Finset (Fin W'.n)),
             ({Fin.castSucc p, Fin.castSucc r} : Finset (Fin W'.n))] := by
          have hpm := hl_ne_perm.map (fun c => (tetFinset t_wit \ {c, u}).image Fin.castSucc)
          have hpm' : lk_W'.Perm
              [({Fin.castSucc q, Fin.castSucc r} : Finset (Fin W'.n)),
               ({Fin.castSucc p, Fin.castSucc r} : Finset (Fin W'.n)),
               ({Fin.castSucc p, Fin.castSucc q} : Finset (Fin W'.n))] := by
            rw [hLkApex, hLτ_eq, List.flatMap_singleton]
            dsimp only [List.map] at hpm
            rw [htp, htq, htr] at hpm
            simpa using hpm
          refine hpm'.trans ?_
          refine List.perm_of_nodup_nodup_toFinset_eq ?_ ?_ ?_
          · have h12 : ({Fin.castSucc q, Fin.castSucc r} : Finset (Fin W'.n)) ≠
                {Fin.castSucc p, Fin.castSucc r} := by
              intro hEq
              have hmem : Fin.castSucc q ∈ ({Fin.castSucc p, Fin.castSucc r} : Finset (Fin W'.n)) :=
                hEq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj] at hmem
              rcases hmem with h | h
              · exact hpq_ne h.symm
              · exact hqr_ne h
            have h13 : ({Fin.castSucc q, Fin.castSucc r} : Finset (Fin W'.n)) ≠
                {Fin.castSucc p, Fin.castSucc q} := by
              intro hEq
              have hmem : Fin.castSucc r ∈ ({Fin.castSucc p, Fin.castSucc q} : Finset (Fin W'.n)) :=
                hEq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj] at hmem
              rcases hmem with h | h
              · exact hpr_ne h.symm
              · exact hqr_ne h.symm
            have h23 : ({Fin.castSucc p, Fin.castSucc r} : Finset (Fin W'.n)) ≠
                {Fin.castSucc p, Fin.castSucc q} := by
              intro hEq
              have hmem : Fin.castSucc r ∈ ({Fin.castSucc p, Fin.castSucc q} : Finset (Fin W'.n)) :=
                hEq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj] at hmem
              rcases hmem with h | h
              · exact hpr_ne h.symm
              · exact hqr_ne h.symm
            simp [h12, h13, h23]
          · have h12 : ({Fin.castSucc p, Fin.castSucc q} : Finset (Fin W'.n)) ≠
                {Fin.castSucc q, Fin.castSucc r} := by
              intro hEq
              have hmem : Fin.castSucc p ∈ ({Fin.castSucc q, Fin.castSucc r} : Finset (Fin W'.n)) :=
                hEq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj] at hmem
              rcases hmem with h | h
              · exact hpq_ne h
              · exact hpr_ne h
            have h13 : ({Fin.castSucc p, Fin.castSucc q} : Finset (Fin W'.n)) ≠
                {Fin.castSucc p, Fin.castSucc r} := by
              intro hEq
              have hmem : Fin.castSucc q ∈ ({Fin.castSucc p, Fin.castSucc r} : Finset (Fin W'.n)) :=
                hEq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj] at hmem
              rcases hmem with h | h
              · exact hpq_ne h.symm
              · exact hqr_ne h
            have h23 : ({Fin.castSucc q, Fin.castSucc r} : Finset (Fin W'.n)) ≠
                {Fin.castSucc p, Fin.castSucc r} := by
              intro hEq
              have hmem : Fin.castSucc q ∈ ({Fin.castSucc p, Fin.castSucc r} : Finset (Fin W'.n)) :=
                hEq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj] at hmem
              rcases hmem with h | h
              · exact hpq_ne h.symm
              · exact hqr_ne h
            simp [h12, h13, h23]
          · ext s; simp; tauto
        have he_not_bdry : ¬ ∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ e ⊆ f' := by
          intro hb
          rcases hApexBdryIff.mp hb with ⟨g, hg2, hu_g, hsd1, hbdry_ug⟩
          have hτ_sub_ug : τ ⊆ σ ∪ g :=
            Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ hu_g, Finset.subset_union_left⟩
          have hle := Finset.card_le_card hτ_sub_ug
          have hug3 : (σ ∪ g).card = 3 := hbdry_ug.1
          omega
        exact hCyc3Spec (Fin.castSucc p) (Fin.castSucc q) (Fin.castSucc r)
          (Fin.castSucc_inj.not.mpr hpq_ne)
          (Fin.castSucc_inj.not.mpr hpr_ne)
          (Fin.castSucc_inj.not.mpr hqr_ne)
          he_not_bdry hLkPerm
  · 
    obtain ⟨e₀, he_eq, he₀_card⟩ :
        ∃ e₀ : Finset (Fin W.n), e = e₀.image Fin.castSucc ∧ e₀.card = e.card :=
      ⟨oldPart e, hOldPartNoLast e hLastInE⟩
    have he₀_card2 : e₀.card = 2 := he₀_card.trans he_card
    have he₀_ne : e₀.Nonempty := Finset.card_pos.mp (by omega)
    
    obtain ⟨he₀_simp, hσ_not_e₀⟩ : W.isSimplexOf e₀ ∧ ¬ (σ ⊆ e₀) := by
      rcases he_simp.2 with ⟨t', ht'_mem, he_sub_t'⟩
      rcases List.mem_flatMap.mp ht'_mem with ⟨t_wit, ht_wit_mem, ht'_per⟩
      dsimp only [perTet] at ht'_per
      by_cases hσt : σ ⊆ tetFinset t_wit
      · simp only [hσt, ↓reduceIte, List.mem_map] at ht'_per
        rcases ht'_per with ⟨c, hc_sort, rfl⟩
        have hc_σ : c ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc_sort
        rw [he_eq, hTetMap] at he_sub_t'
        obtain ⟨he₀_twit, hc_not_e₀⟩ := (hCastSubSubst e₀ (tetFinset t_wit) c).mp he_sub_t'
        exact ⟨⟨he₀_ne, t_wit, ht_wit_mem, he₀_twit⟩, fun hsub => hc_not_e₀ (hsub hc_σ)⟩
      · simp only [hσt, ↓reduceIte, List.mem_singleton] at ht'_per
        subst ht'_per
        rw [he_eq, hTetMap, hCastSubCast] at he_sub_t'
        exact ⟨⟨he₀_ne, t_wit, ht_wit_mem, he_sub_t'⟩, fun hsub => hσt (hsub.trans he_sub_t')⟩
    have hsd_ge1 : 1 ≤ (σ \ e₀).card :=
      Finset.one_le_card.mpr (Finset.sdiff_nonempty.mpr hσ_not_e₀)
    let L_e0 := W.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))
    let lk_W := L_e0.map (fun t => tetFinset t \ e₀)
    let lk_W' := (W'.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
    have hLkW_nodup : lk_W.Nodup := by
      refine List.Nodup.map_on ?_ (hTetsNodup.filter _)
      intro t₁ ht₁ t₂ ht₂ hEqSdiff
      have ht₁_W : t₁ ∈ W.tets := (List.mem_filter.mp ht₁).1
      have ht₂_W : t₂ ∈ W.tets := (List.mem_filter.mp ht₂).1
      have he₀_t₁ : e₀ ⊆ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
      have he₀_t₂ : e₀ ⊆ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
      refine hTetInj ht₁_W ht₂_W ?_
      rw [← Finset.sdiff_union_of_subset he₀_t₁, ← Finset.sdiff_union_of_subset he₀_t₂, hEqSdiff]
    
    have hOldBdryIff :
        (∃ f' : Finset (Fin W'.n), W'.isBdryFace f' ∧ e ⊆ f') ↔
        (∃ f : Finset (Fin W.n), W.isBdryFace f ∧ e₀ ⊆ f) := by
      constructor
      · rintro ⟨f', hf'_bdry, he_f'⟩
        have hf'_card3 : f'.card = 3 := hf'_bdry.1
        by_cases hlast_f' : Fin.last W.n ∈ f'
        · obtain ⟨hf'_ins, hg_card1⟩ := hOldPartWithLast f' hlast_f'
          have hg_card2 : (oldPart f').card = 2 := by omega
          rw [hf'_ins] at hf'_bdry
          obtain ⟨_, hbdry_ug⟩ := (hBdryType2 (oldPart f') hg_card2).mp hf'_bdry
          have he₀_sub_g : e₀ ⊆ oldPart f' := by
            intro u hu
            have hu_f' : Fin.castSucc u ∈ f' := he_f' (by rw [he_eq]; exact Finset.mem_image_of_mem _ hu)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_f'⟩
          exact ⟨σ ∪ oldPart f', hbdry_ug, he₀_sub_g.trans Finset.subset_union_right⟩
        · obtain ⟨hf'_img, hf_card⟩ := hOldPartNoLast f' hlast_f'
          have hf_card3 : (oldPart f').card = 3 := hf_card.trans hf'_card3
          rw [hf'_img] at hf'_bdry he_f'
          have hbdry_f : W.isBdryFace (oldPart f') := ((hBdryType1 (oldPart f') hf_card3).mp hf'_bdry).2
          have he₀_f : e₀ ⊆ oldPart f' := (hCastSubCast e₀ (oldPart f')).mp (he_eq ▸ he_f')
          exact ⟨oldPart f', hbdry_f, he₀_f⟩
      · rintro ⟨f, hf_bdry, he₀_f⟩
        by_cases hσf : σ ⊆ f
        · have hsd_le1 : (σ \ e₀).card ≤ 1 := by
            have hsub : σ \ e₀ ⊆ f \ e₀ := Finset.sdiff_subset_sdiff hσf Finset.Subset.rfl
            have hle := Finset.card_le_card hsub
            have hcf := Finset.card_sdiff_add_card_eq_card he₀_f
            rw [hf_bdry.1, he₀_card2] at hcf
            omega
          have hsd_eq1 : (σ \ e₀).card = 1 := by omega
          have hug_eq_f : σ ∪ e₀ = f := by
            refine Finset.eq_of_subset_of_card_le (Finset.union_subset hσf he₀_f) ?_
            rw [hf_bdry.1, ← Finset.sdiff_union_self_eq_union,
              Finset.card_union_of_disjoint Finset.sdiff_disjoint, hsd_eq1, he₀_card2]
          refine ⟨insert (Fin.last W.n) (e₀.image Fin.castSucc), ?_, ?_⟩
          · exact (hBdryType2 e₀ he₀_card2).mpr ⟨hsd_eq1, hug_eq_f.symm ▸ hf_bdry⟩
          · rw [he_eq]; exact Finset.subset_insert _ _
        · refine ⟨f.image Fin.castSucc, (hBdryType1 f hf_bdry.1).mpr ⟨hσf, hf_bdry⟩, ?_⟩
          rw [he_eq]
          exact Finset.image_subset_image he₀_f
    
    let l_diff := (σ.sort (· ≤ ·)).filter (fun c => decide (c ∉ e₀))
    have hLkOld : lk_W' = L_e0.flatMap (fun t =>
        if σ ⊆ tetFinset t then
          l_diff.map (fun c => (tetFinset t \ e₀).image (rimSubst W.n c))
        else
          [(tetFinset t \ e₀).image Fin.castSucc]) := by
      dsimp only [lk_W']
      change ((W.tets.flatMap perTet).filter (fun t' => decide (e ⊆ tetFinset t'))).map
        (fun t' => tetFinset t' \ e) = _
      rw [List.filter_flatMap, List.map_flatMap]
      let perOld : (Fin W.n × Fin W.n × Fin W.n × Fin W.n) → List (Finset (Fin (W.n + 1))) :=
        fun t => ((perTet t).filter (fun t' => decide (e ⊆ tetFinset t'))).map
          (fun t' => tetFinset t' \ e)
      have hPerEmpty : ∀ t ∈ W.tets, decide (e₀ ⊆ tetFinset t) = false → perOld t = [] := by
        intro t _ hfalse
        have hnot_e₀ : ¬ (e₀ ⊆ tetFinset t) := of_decide_eq_false hfalse
        dsimp only [perOld, perTet]
        split_ifs with hσt
        · rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
          intro t' ht'
          rcases List.mem_map.mp ht' with ⟨c, _, rfl⟩
          simp only [decide_eq_true_eq, he_eq, hTetMap]
          intro hsub
          exact hnot_e₀ ((hCastSubSubst e₀ (tetFinset t) c).mp hsub).1
        · simp [he_eq, hTetMap, hCastSubCast, hnot_e₀]
      rw [hFlatMapFilter W.tets (fun t => decide (e₀ ⊆ tetFinset t)) perOld hPerEmpty]
      refine List.flatMap_congr (fun t ht_L => ?_)
      have he₀_t : e₀ ⊆ tetFinset t := of_decide_eq_true (List.mem_filter.mp ht_L).2
      dsimp only [perOld, perTet]
      split_ifs with hσt
      · rw [List.filter_map, List.map_map]
        have hFiltEq :
            (σ.sort (· ≤ ·)).filter
              ((fun t' => decide (e ⊆ tetFinset t')) ∘ fun c => rimMapTet (rimSubst W.n c) t) =
            l_diff := by
          refine List.filter_congr (fun c _ => ?_)
          simp only [Function.comp_apply, he_eq, hTetMap, decide_eq_decide]
          rw [hCastSubSubst]
          exact ⟨fun h => h.2, fun h => ⟨he₀_t, h⟩⟩
        rw [hFiltEq]
        refine List.map_congr_left (fun c hc_diff => ?_)
        have hc_not_e₀ : c ∉ e₀ := of_decide_eq_true (List.mem_filter.mp hc_diff).2
        simp only [Function.comp_apply, he_eq, hTetMap]
        rw [← hImageSubstNotMem c e₀ hc_not_e₀,
          ← Finset.image_sdiff (tetFinset t) e₀ (hRimSubstInj c)]
      · simp [he_eq, hTetMap, hCastSubCast, he₀_t]
        rw [← Finset.image_sdiff (tetFinset t) e₀ (Fin.castSucc_injective W.n)]
    have hSpec_W := hL8 e₀ he₀_card2 he₀_simp
    
    by_cases hsd1 : (σ \ e₀).card = 1
    · 
      rcases Finset.card_eq_one.mp hsd1 with ⟨c₀, hc₀_eq⟩
      have hl_diff_eq : l_diff = [c₀] := hSortDiffSingleton e₀ c₀ hc₀_eq
      have hσ_sub_ins : σ ⊆ insert c₀ e₀ := by
        have hU : σ \ e₀ ∪ e₀ = σ ∪ e₀ := Finset.sdiff_union_self_eq_union
        intro x hx
        have hx' : x ∈ σ \ e₀ ∪ e₀ := by rw [hU]; exact Finset.mem_union_left _ hx
        rw [hc₀_eq, Finset.singleton_union] at hx'
        exact hx'
      have hLkRim : lk_W' = lk_W.map (Finset.image (rimSubst W.n c₀)) := by
        rw [hLkOld, hl_diff_eq]
        have hCongr : L_e0.flatMap (fun t =>
            if σ ⊆ tetFinset t then
              [c₀].map (fun c => (tetFinset t \ e₀).image (rimSubst W.n c))
            else
              [(tetFinset t \ e₀).image Fin.castSucc]) =
            L_e0.flatMap (fun t => [(tetFinset t \ e₀).image (rimSubst W.n c₀)]) := by
          refine List.flatMap_congr (fun t ht_L => ?_)
          have he₀_t : e₀ ⊆ tetFinset t := of_decide_eq_true (List.mem_filter.mp ht_L).2
          split_ifs with hσt
          · simp
          · have hc₀_not : c₀ ∉ tetFinset t \ e₀ := by
              intro hm
              have hc₀_t : c₀ ∈ tetFinset t := (Finset.mem_sdiff.mp hm).1
              exact hσt (hσ_sub_ins.trans (Finset.insert_subset_iff.mpr ⟨hc₀_t, he₀_t⟩))
            rw [hImageSubstNotMem c₀ (tetFinset t \ e₀) hc₀_not]
        rw [hCongr, hFlatMapSingleton]
        dsimp only [lk_W]
        rw [List.map_map]
        rfl
      exact hMapSpec (rimSubst W.n c₀) (hRimSubstInj c₀) hOldBdryIff
        (List.Perm.of_eq hLkRim) hSpec_W
    · have hsd_ge2 : 2 ≤ (σ \ e₀).card := by omega
      by_cases hExSub : ∃ t₀ ∈ L_e0, σ ⊆ tetFinset t₀
      · 
        rcases hExSub with ⟨t₀, ht₀_L, hσ_t₀⟩
        have ht₀_W : t₀ ∈ W.tets := (List.mem_filter.mp ht₀_L).1
        have he₀_t₀ : e₀ ⊆ tetFinset t₀ := of_decide_eq_true (List.mem_filter.mp ht₀_L).2
        have hsd_t₀_card2 : (tetFinset t₀ \ e₀).card = 2 := by
          have h := Finset.card_sdiff_add_card_eq_card he₀_t₀
          rw [hTetCard4 t₀ ht₀_W, he₀_card2] at h; omega
        have hsub_t₀ : σ \ e₀ ⊆ tetFinset t₀ \ e₀ :=
          Finset.sdiff_subset_sdiff hσ_t₀ Finset.Subset.rfl
        have hsd_le2 : (σ \ e₀).card ≤ 2 := by
          have hle := Finset.card_le_card hsub_t₀; omega
        have hsd_eq2 : (σ \ e₀).card = 2 := by omega
        rcases Finset.card_eq_two.mp hsd_eq2 with ⟨p, q, hpq_ne, hpq_eq⟩
        have ht₀_sdiff_pq : tetFinset t₀ \ e₀ = {p, q} := by
          have hEq := Finset.eq_of_subset_of_card_le hsub_t₀ (by omega)
          exact hEq.symm.trans hpq_eq
        have hpq_in_lkW : ({p, q} : Finset (Fin W.n)) ∈ lk_W := by
          dsimp only [lk_W]
          exact List.mem_map.mpr ⟨t₀, ht₀_L, ht₀_sdiff_pq⟩
        have hl_diff_perm : l_diff.Perm [p, q] := hSortDiffPairPerm e₀ p q hpq_ne hpq_eq
        let stepBis : Finset (Fin W.n) → List (Finset (Fin (W.n + 1))) := fun s =>
          if s = ({p, q} : Finset (Fin W.n)) then
            [({Fin.castSucc p, Fin.last W.n} : Finset (Fin (W.n + 1))),
             ({Fin.last W.n, Fin.castSucc q} : Finset (Fin (W.n + 1)))]
          else
            [s.image Fin.castSucc]
        have hPermBis : lk_W'.Perm (lk_W.flatMap stepBis) := by
          rw [hLkOld]
          dsimp only [lk_W]
          rw [List.flatMap_map]
          refine hFlatMapPerm L_e0 _ _ (fun t ht_L => ?_)
          have ht_W : t ∈ W.tets := (List.mem_filter.mp ht_L).1
          have he₀_t : e₀ ⊆ tetFinset t := of_decide_eq_true (List.mem_filter.mp ht_L).2
          have hsd_t_card2 : (tetFinset t \ e₀).card = 2 := by
            have h := Finset.card_sdiff_add_card_eq_card he₀_t
            rw [hTetCard4 t ht_W, he₀_card2] at h; omega
          have hIff : (σ ⊆ tetFinset t) ↔ tetFinset t \ e₀ = {p, q} := by
            constructor
            · intro hσt
              have hsub : σ \ e₀ ⊆ tetFinset t \ e₀ :=
                Finset.sdiff_subset_sdiff hσt Finset.Subset.rfl
              exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm.trans hpq_eq
            · intro hEq_pq x hx_σ
              by_cases hx_e₀ : x ∈ e₀
              · exact he₀_t hx_e₀
              · have hx_sd : x ∈ σ \ e₀ := Finset.mem_sdiff.mpr ⟨hx_σ, hx_e₀⟩
                rw [hpq_eq, ← hEq_pq] at hx_sd
                exact (Finset.mem_sdiff.mp hx_sd).1
          dsimp only [stepBis]
          by_cases hσt : σ ⊆ tetFinset t
          · have hEq_pq : tetFinset t \ e₀ = {p, q} := hIff.mp hσt
            simp only [hσt, hEq_pq, ↓reduceIte]
            have hpm := hl_diff_perm.map (fun c => ({p, q} : Finset (Fin W.n)).image (rimSubst W.n c))
            have hp_img : ({p, q} : Finset (Fin W.n)).image (rimSubst W.n p) =
                {Fin.last W.n, Fin.castSucc q} := by
              ext z
              simp [rimSubst, hpq_ne.symm]
            have hq_img : ({p, q} : Finset (Fin W.n)).image (rimSubst W.n q) =
                {Fin.castSucc p, Fin.last W.n} := by
              ext z
              simp [rimSubst, hpq_ne]
            have hpm' : (l_diff.map (fun c => ({p, q} : Finset (Fin W.n)).image (rimSubst W.n c))).Perm
                [({Fin.last W.n, Fin.castSucc q} : Finset (Fin (W.n + 1))),
                 ({Fin.castSucc p, Fin.last W.n} : Finset (Fin (W.n + 1)))] := by
              dsimp only [List.map] at hpm
              rw [hp_img, hq_img] at hpm
              exact hpm
            exact hpm'.trans (List.Perm.swap _ _ [])
          · have hNe_pq : tetFinset t \ e₀ ≠ {p, q} := fun h => hσt (hIff.mpr h)
            simp only [hσt, hNe_pq, ↓reduceIte]
            exact List.Perm.refl _
        exact hBisectSpec hpq_ne hLkW_nodup hpq_in_lkW hOldBdryIff hPermBis hSpec_W
      · 
        have hLkCast : lk_W' = lk_W.map (Finset.image Fin.castSucc) := by
          rw [hLkOld]
          have hCongr : L_e0.flatMap (fun t =>
              if σ ⊆ tetFinset t then
                l_diff.map (fun c => (tetFinset t \ e₀).image (rimSubst W.n c))
              else
                [(tetFinset t \ e₀).image Fin.castSucc]) =
              L_e0.flatMap (fun t => [(tetFinset t \ e₀).image Fin.castSucc]) := by
            refine List.flatMap_congr (fun t ht_L => ?_)
            have hnot : ¬ (σ ⊆ tetFinset t) := fun h => hExSub ⟨t, ht_L, h⟩
            simp [hnot]
          rw [hCongr, hFlatMapSingleton]
          dsimp only [lk_W]
          rw [List.map_map]
          rfl
        exact hMapSpec (Fin.castSucc : Fin W.n → Fin (W.n + 1)) (Fin.castSucc_injective W.n)
          hOldBdryIff (List.Perm.of_eq hLkCast) hSpec_W

