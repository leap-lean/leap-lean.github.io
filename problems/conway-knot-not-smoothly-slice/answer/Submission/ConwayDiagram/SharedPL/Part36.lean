import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem graded_poset_combman3_links_and_bdry : Simplicial2EulerLeOneProp →
    ∀ (M₀ : Set R3) (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ)
      (chambers_in chambers_out : Finset (ArrSign planes.length)),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid →
      ArrPolytopeAndCentralEulerSpec planes R_box →
      ArrManifoldChamberSplitSpec M₀ planes R_box chambers_in chambers_out →
      let K₀ := arrBuildCombMan3 planes R_box chambers_in
      (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
        (K₀.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
        (K₀.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) ∧
      K₀.geomMap '' K₀.bdryCarrier = M₀ \ interior M₀ ∧
      (∀ e : Finset (Fin K₀.n), e.card = 2 → K₀.isSimplexOf e →
        let lkEdges := (K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
      (∀ v : Fin K₀.n,
        let lkTris := (K₀.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
        let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
        IsSimpleGraphConn lkVerts lkTris ∧
        ((∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2)) :=
by
  intro hEulerLe1 M₀ planes R_box N_grid chambers_in chambers_out hGrid hSpec2 hSpec3 hSpec4
  
  
  
  have hGraph :
      (∀ {N : ℕ} (A B : Finset (Fin N)) (lkEdges : List (Finset (Fin N))),
        Disjoint A B →
        A.card = 2 →
        lkEdges.Nodup →
        (∀ s : Finset (Fin N), s ∈ lkEdges ↔ ∃ a ∈ A, ∃ b ∈ B, s = {a, b}) →
        let lkVerts := Finset.univ.filter (fun u : Fin N => ∃ s ∈ lkEdges, u ∈ s)
        (B.card = 1 →
          IsSimpleGraphConn lkVerts lkEdges ∧
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        (B.card = 2 →
          IsSimpleGraphConn lkVerts lkEdges ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
      (∀ {α : Type} [DecidableEq α] (U W : Finset α) (pairs : Finset (α × α)),
        Disjoint U W →
        U.Nonempty →
        (∀ p ∈ pairs, p.1 ∈ U ∧ p.2 ∈ W) →
        (∀ u ∈ U, (W.filter (fun w => (u, w) ∈ pairs)).card = 2) →
        (∀ w ∈ W, (U.filter (fun u => (u, w) ∈ pairs)).card = 2) →
        (∀ u₁ ∈ U, ∀ u₂ ∈ U,
          Relation.ReflTransGen (fun a b =>
            a ∈ U ∧ b ∈ U ∧ ∃ w ∈ W, (a, w) ∈ pairs ∧ (b, w) ∈ pairs) u₁ u₂) →
        (U.card = W.card ∧
          ∀ {N : ℕ} (Φ : Fin N → α) (lkEdges : List (Finset (Fin N))),
            Function.Injective Φ →
            (∀ x ∈ U ∪ W, x ∈ Finset.univ.image Φ) →
            lkEdges.Nodup →
            (∀ s : Finset (Fin N), s ∈ lkEdges ↔
              (s.card = 2 ∧ ∃ p ∈ pairs, s.image Φ = {p.1, p.2})) →
            let lkVerts := Finset.univ.filter (fun v : Fin N => ∃ s ∈ lkEdges, v ∈ s)
            lkVerts.card = 2 * U.card ∧
            lkEdges.length = 2 * U.card ∧
            IsSimpleGraphConn lkVerts lkEdges ∧
            (∀ v ∈ lkVerts, (lkEdges.filter (fun s => decide (v ∈ s))).length = 2)) ∧
        (∀ U_in : Finset α,
          U_in ⊆ U →
          U_in.Nonempty →
          (U \ U_in).Nonempty →
          (∀ u₁ ∈ U_in, ∀ u₂ ∈ U_in,
            Relation.ReflTransGen (fun a b =>
              a ∈ U_in ∧ b ∈ U_in ∧ ∃ w ∈ W, (a, w) ∈ pairs ∧ (b, w) ∈ pairs) u₁ u₂) →
          let W_cut := W.filter (fun w => (U_in.filter (fun u => (u, w) ∈ pairs)).card = 1)
          let W_int := W.filter (fun w => (U_in.filter (fun u => (u, w) ∈ pairs)).card = 2)
          W_cut.card = 2 ∧
          W_int.card + 1 = U_in.card ∧
          ∀ {N : ℕ} (Φ : Fin N → α) (lkEdges : List (Finset (Fin N))),
            Function.Injective Φ →
            (∀ x ∈ U_in ∪ (W_int ∪ W_cut), x ∈ Finset.univ.image Φ) →
            lkEdges.Nodup →
            (∀ s : Finset (Fin N), s ∈ lkEdges ↔
              (s.card = 2 ∧ ∃ p ∈ pairs, p.1 ∈ U_in ∧ s.image Φ = {p.1, p.2})) →
            let lkVerts := Finset.univ.filter (fun v : Fin N => ∃ s ∈ lkEdges, v ∈ s)
            lkVerts.card = 2 * U_in.card + 1 ∧
            lkEdges.length = 2 * U_in.card ∧
            IsSimpleGraphConn lkVerts lkEdges ∧
            (lkVerts.filter (fun v => (lkEdges.filter (fun s => decide (v ∈ s))).length = 1)).card = 2 ∧
            (∀ v ∈ lkVerts, (lkEdges.filter (fun s => decide (v ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (v ∈ s))).length = 2))) ∧
      (∀ {N : ℕ} (A G_V : Finset (Fin N)) (G_E : Finset (Finset (Fin N)))
          (lkTris : List (Finset (Fin N))),
        Disjoint A G_V →
        A.Nonempty →
        G_E.Nonempty →
        (∀ e ∈ G_E, e.card = 2 ∧ e ⊆ G_V) →
        G_V = Finset.univ.filter (fun u : Fin N => ∃ e ∈ G_E, u ∈ e) →
        lkTris.Nodup →
        (∀ f : Finset (Fin N), f ∈ lkTris ↔ ∃ a ∈ A, ∃ e ∈ G_E, f = insert a e) →
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin N))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
        let lkVerts := Finset.univ.filter (fun u : Fin N => ∃ f ∈ lkTris, u ∈ f)
        IsSimpleGraphConn lkVerts lkTris ∧
        (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) =
          (A.card : ℤ) + (1 - (A.card : ℤ)) * ((G_V.card : ℤ) - (G_E.card : ℤ))) ∧
      (∀ {N : ℕ} (verts : Finset (Fin N)) (tris : List (Finset (Fin N))),
        tris ≠ [] →
        (∀ f ∈ tris, f.card = 3) →
        verts = Finset.univ.filter (fun u : Fin N => ∃ f ∈ tris, u ∈ f) →
        (∀ f₁ ∈ tris, ∀ f₂ ∈ tris,
          Relation.ReflTransGen (fun a b => a ∈ tris ∧ b ∈ tris ∧ (a ∩ b).card = 2) f₁ f₂) →
        IsSimpleGraphConn verts tris) := by
    clear hEulerLe1 hGrid hSpec2 hSpec3 hSpec4 chambers_in chambers_out N_grid R_box planes M₀
    have hFiltLen : ∀ {N : ℕ} (L : List (Finset (Fin N))) (hNodup : L.Nodup) (u : Fin N),
        (L.filter (fun s => decide (u ∈ s))).length =
          (L.toFinset.filter (fun s => u ∈ s)).card := by
      intro N L hNodup u
      rw [← List.toFinset_card_of_nodup (hNodup.filter _)]
      congr 1
      ext s
      simp
    have hBipPairInj : ∀ {α : Type} [DecidableEq α] {A B : Finset α} (hDisj : Disjoint A B)
        {a₁ a₂ b₁ b₂ : α}, a₁ ∈ A → a₂ ∈ A → b₁ ∈ B → b₂ ∈ B →
        ({a₁, b₁} : Finset α) = {a₂, b₂} → a₁ = a₂ ∧ b₁ = b₂ := by
      intro α _ A B hDisj a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ hEq
      have ha₁_mem : a₁ ∈ ({a₂, b₂} : Finset α) := hEq ▸ Finset.mem_insert_self a₁ {b₁}
      have hb₁_mem : b₁ ∈ ({a₂, b₂} : Finset α) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁_mem hb₁_mem
      refine ⟨?_, ?_⟩
      · rcases ha₁_mem with rfl | rfl
        · rfl
        · exact absurd hb₂ (Finset.disjoint_left.mp hDisj ha₁)
      · rcases hb₁_mem with rfl | rfl
        · exact absurd hb₁ (Finset.disjoint_left.mp hDisj ha₂)
        · rfl
    have hSymmRTG : ∀ {N : ℕ} (cells : List (Finset (Fin N))) {x y : Fin N},
        Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) x y →
        Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) y x := by
      intro N cells x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨c, hc, ha, hb⟩
        exact Relation.ReflTransGen.head ⟨c, hc, hb, ha⟩ ih
    have hCrossRTG : ∀ {α : Type} {r : α → α → Prop} (P : α → Prop) {x y : α},
        Relation.ReflTransGen r x y → P x → ¬ P y →
        ∃ a b, P a ∧ ¬ P b ∧ r a b := by
      intro α r P x y hxy hx hy
      induction hxy with
      | refl => exact absurd hx hy
      | @tail b c _ hbc ih =>
        by_cases hb : P b
        · exact ⟨b, c, hb, hy, hbc⟩
        · exact ih hb
    refine ⟨?_, ?_, ?_, ?_⟩
    · 
      intro N A B lkEdges hDisj hA hNodup hMem
      dsimp only
      let lkVerts := Finset.univ.filter (fun u : Fin N => ∃ s ∈ lkEdges, u ∈ s)
      have hG1_base : B.Nonempty →
          lkVerts = A ∪ B ∧
          IsSimpleGraphConn lkVerts lkEdges ∧
          (∀ a ∈ A, (lkEdges.filter (fun s => decide (a ∈ s))).length = B.card) ∧
          (∀ b ∈ B, (lkEdges.filter (fun s => decide (b ∈ s))).length = 2) := by
        rintro ⟨b₀, hb₀⟩
        obtain ⟨a₁, a₂, _, hA_eq⟩ := Finset.card_eq_two.mp hA
        have ha₁ : a₁ ∈ A := hA_eq ▸ Finset.mem_insert_self a₁ {a₂}
        have hVertsEq : lkVerts = A ∪ B := by
          ext u
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨s, hs, hu⟩
            obtain ⟨a, ha, b, hb, rfl⟩ := (hMem s).mp hs
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Or.inl ha
            · exact Or.inr hb
          · rintro (huA | huB)
            · exact ⟨{u, b₀}, (hMem _).mpr ⟨u, huA, b₀, hb₀, rfl⟩, Finset.mem_insert_self _ _⟩
            · exact ⟨{a₁, u}, (hMem _).mpr ⟨a₁, ha₁, u, huB, rfl⟩,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        have hToBase : ∀ u ∈ lkVerts,
            Relation.ReflTransGen (fun x y => ∃ c ∈ lkEdges, x ∈ c ∧ y ∈ c) u b₀ := by
          intro u hu
          rw [hVertsEq, Finset.mem_union] at hu
          rcases hu with huA | huB
          · exact Relation.ReflTransGen.single
              ⟨{u, b₀}, (hMem _).mpr ⟨u, huA, b₀, hb₀, rfl⟩,
                Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · exact Relation.ReflTransGen.tail
              (Relation.ReflTransGen.single
                ⟨{a₁, u}, (hMem _).mpr ⟨a₁, ha₁, u, huB, rfl⟩,
                  Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
                  Finset.mem_insert_self _ _⟩)
              ⟨{a₁, b₀}, (hMem _).mpr ⟨a₁, ha₁, b₀, hb₀, rfl⟩,
                Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        have hConn : IsSimpleGraphConn lkVerts lkEdges := by
          refine ⟨⟨b₀, hVertsEq ▸ Finset.mem_union_right A hb₀⟩, ?_⟩
          intro u hu v hv
          exact Relation.ReflTransGen.trans (hToBase u hu) (hSymmRTG lkEdges (hToBase v hv))
        have hDegA : ∀ a ∈ A, (lkEdges.filter (fun s => decide (a ∈ s))).length = B.card := by
          intro a ha
          rw [hFiltLen lkEdges hNodup a]
          have hSetEq : lkEdges.toFinset.filter (fun s => a ∈ s) =
              B.image (fun b => ({a, b} : Finset (Fin N))) := by
            ext s
            simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image]
            constructor
            · rintro ⟨hs, ha_s⟩
              obtain ⟨a', _, b, hb, rfl⟩ := (hMem s).mp hs
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_s
              rcases ha_s with rfl | rfl
              · exact ⟨b, hb, rfl⟩
              · exact absurd hb (Finset.disjoint_left.mp hDisj ha)
            · rintro ⟨b, hb, rfl⟩
              exact ⟨(hMem _).mpr ⟨a, ha, b, hb, rfl⟩, Finset.mem_insert_self _ _⟩
          rw [hSetEq, Finset.card_image_of_injOn]
          intro b₁ hb₁ b₂ hb₂ hEq
          exact (hBipPairInj hDisj ha ha hb₁ hb₂ hEq).2
        have hDegB : ∀ b ∈ B, (lkEdges.filter (fun s => decide (b ∈ s))).length = 2 := by
          intro b hb
          rw [hFiltLen lkEdges hNodup b, ← hA]
          have hSetEq : lkEdges.toFinset.filter (fun s => b ∈ s) =
              A.image (fun a => ({a, b} : Finset (Fin N))) := by
            ext s
            simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image]
            constructor
            · rintro ⟨hs, hb_s⟩
              obtain ⟨a, ha, b', _, rfl⟩ := (hMem s).mp hs
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb_s
              rcases hb_s with rfl | rfl
              · exact absurd hb (Finset.disjoint_left.mp hDisj ha)
              · exact ⟨a, ha, rfl⟩
            · rintro ⟨a, ha, rfl⟩
              exact ⟨(hMem _).mpr ⟨a, ha, b, hb, rfl⟩,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          rw [hSetEq, Finset.card_image_of_injOn]
          intro a₁' ha₁' a₂' ha₂' hEq
          exact (hBipPairInj hDisj ha₁' ha₂' hb hb hEq).1
        exact ⟨hVertsEq, hConn, hDegA, hDegB⟩
      refine ⟨?_, ?_⟩
      · intro hB1
        obtain ⟨hVertsEq, hConn, hDegA, hDegB⟩ :=
          hG1_base (Finset.card_pos.mp (by omega))
        refine ⟨hConn, ?_, ?_⟩
        · have hDeg1Eq : lkVerts.filter
              (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) = A := by
            ext u
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hu, hlen⟩
              rw [hVertsEq, Finset.mem_union] at hu
              rcases hu with huA | huB
              · exact huA
              · rw [hDegB u huB] at hlen
                omega
            · intro huA
              exact ⟨hVertsEq ▸ Finset.mem_union_left B huA, (hDegA u huA).trans hB1⟩
          rw [hDeg1Eq, hA]
        · intro u hu
          change u ∈ lkVerts at hu
          rw [hVertsEq, Finset.mem_union] at hu
          rcases hu with huA | huB
          · exact Or.inl ((hDegA u huA).trans hB1)
          · exact Or.inr (hDegB u huB)
      · intro hB2
        obtain ⟨hVertsEq, hConn, hDegA, hDegB⟩ :=
          hG1_base (Finset.card_pos.mp (by omega))
        refine ⟨hConn, ?_⟩
        intro u hu
        change u ∈ lkVerts at hu
        rw [hVertsEq, Finset.mem_union] at hu
        rcases hu with huA | huB
        · exact (hDegA u huA).trans hB2
        · exact hDegB u huB
    · 
      intro α _ U W pairs hDisj hUne hSub hDegU hDegW hConnU
      have hDoubleCount : ∀ U₀ : Finset α, U₀ ⊆ U →
          (pairs.filter (fun p => p.1 ∈ U₀)).card = 2 * U₀.card ∧
          (pairs.filter (fun p => p.1 ∈ U₀)).card =
            ∑ w ∈ W, (U₀.filter (fun u => (u, w) ∈ pairs)).card := by
        intro U₀ hU₀
        let P₀ := pairs.filter (fun p => p.1 ∈ U₀)
        have hByU : P₀ = U₀.biUnion
            (fun u => (W.filter (fun w => (u, w) ∈ pairs)).image (fun w => (u, w))) := by
          ext ⟨a, b⟩
          simp only [P₀, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨hab, ha⟩
            exact ⟨a, ha, b, ⟨(hSub _ hab).2, hab⟩, rfl, rfl⟩
          · rintro ⟨u, hu, w, ⟨_, huw⟩, rfl, rfl⟩
            exact ⟨huw, hu⟩
        have hCardByU : P₀.card = 2 * U₀.card := by
          rw [hByU, Finset.card_biUnion]
          · have hSum : ∑ u ∈ U₀,
                ((W.filter (fun w => (u, w) ∈ pairs)).image (fun w => (u, w))).card =
                ∑ _u ∈ U₀, 2 := by
              refine Finset.sum_congr rfl fun u hu => ?_
              rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
              exact hDegU u (hU₀ hu)
            rw [hSum, Finset.sum_const, smul_eq_mul, mul_comm]
          · intro u₁ _ u₂ _ hne
            refine Finset.disjoint_left.mpr ?_
            intro p hp₁ hp₂
            simp only [Finset.mem_image] at hp₁ hp₂
            rcases hp₁ with ⟨_, _, rfl⟩
            rcases hp₂ with ⟨_, _, hEq⟩
            exact hne (Prod.mk.inj hEq).1.symm
        have hByW : P₀ = W.biUnion
            (fun w => (U₀.filter (fun u => (u, w) ∈ pairs)).image (fun u => (u, w))) := by
          ext ⟨a, b⟩
          simp only [P₀, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨hab, ha⟩
            exact ⟨b, (hSub _ hab).2, a, ⟨ha, hab⟩, rfl, rfl⟩
          · rintro ⟨w, _, u, ⟨hu, huw⟩, rfl, rfl⟩
            exact ⟨huw, hu⟩
        have hCardByW : P₀.card = ∑ w ∈ W, (U₀.filter (fun u => (u, w) ∈ pairs)).card := by
          rw [hByW, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun w _ => ?_
            exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
          · intro w₁ _ w₂ _ hne
            refine Finset.disjoint_left.mpr ?_
            intro p hp₁ hp₂
            simp only [Finset.mem_image] at hp₁ hp₂
            rcases hp₁ with ⟨_, _, rfl⟩
            rcases hp₂ with ⟨_, _, hEq⟩
            exact hne (Prod.mk.inj hEq).2.symm
        exact ⟨hCardByU, hCardByW⟩
      have hUW_card : U.card = W.card := by
        obtain ⟨h1, h2⟩ := hDoubleCount U Finset.Subset.rfl
        have hSumW : ∑ w ∈ W, (U.filter (fun u => (u, w) ∈ pairs)).card = 2 * W.card := by
          have hEq2 : ∑ w ∈ W, (U.filter (fun u => (u, w) ∈ pairs)).card = ∑ _w ∈ W, 2 :=
            Finset.sum_congr rfl fun w hw => hDegW w hw
          rw [hEq2, Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      have hPhiLift : ∀ (U₀ W₀ : Finset α) (P₀ : Finset (α × α)),
          U₀ ⊆ U → W₀ ⊆ W → U₀.Nonempty →
          (∀ p ∈ P₀, p.1 ∈ U₀ ∧ p.2 ∈ W₀) →
          (∀ u ∈ U₀, 0 < (W₀.filter (fun w => (u, w) ∈ P₀)).card) →
          (∀ w ∈ W₀, 0 < (U₀.filter (fun u => (u, w) ∈ P₀)).card) →
          (∀ u₁ ∈ U₀, ∀ u₂ ∈ U₀,
            Relation.ReflTransGen (fun a b =>
              a ∈ U₀ ∧ b ∈ U₀ ∧ ∃ w ∈ W₀, (a, w) ∈ P₀ ∧ (b, w) ∈ P₀) u₁ u₂) →
          ∀ {N : ℕ} (Φ : Fin N → α) (lkEdges : List (Finset (Fin N))),
            Function.Injective Φ →
            (∀ x ∈ U₀ ∪ W₀, x ∈ Finset.univ.image Φ) →
            lkEdges.Nodup →
            (∀ s : Finset (Fin N), s ∈ lkEdges ↔
              (s.card = 2 ∧ ∃ p ∈ P₀, s.image Φ = {p.1, p.2})) →
            let lkVerts := Finset.univ.filter (fun v : Fin N => ∃ s ∈ lkEdges, v ∈ s)
            lkVerts.card = U₀.card + W₀.card ∧
            lkEdges.length = P₀.card ∧
            IsSimpleGraphConn lkVerts lkEdges ∧
            (∀ v : Fin N, v ∈ lkVerts ↔ Φ v ∈ U₀ ∪ W₀) ∧
            (∀ v ∈ lkVerts, Φ v ∈ U₀ →
              (lkEdges.filter (fun s => decide (v ∈ s))).length =
                (W₀.filter (fun w => (Φ v, w) ∈ P₀)).card) ∧
            (∀ v ∈ lkVerts, Φ v ∈ W₀ →
              (lkEdges.filter (fun s => decide (v ∈ s))).length =
                (U₀.filter (fun u => (u, Φ v) ∈ P₀)).card) := by
        intro U₀ W₀ P₀ hU₀ hW₀ hU₀_ne hP₀ hPosU₀ hPosW₀ hConnU₀ N Φ lkEdges hΦ hImg hNodup hEdges
        dsimp only
        let lkVerts := Finset.univ.filter (fun v : Fin N => ∃ s ∈ lkEdges, v ∈ s)
        have hDisj₀ : Disjoint U₀ W₀ := hDisj.mono hU₀ hW₀
        let edgeOf : α × α → Finset (Fin N) :=
          fun p => Finset.univ.filter (fun v => Φ v = p.1 ∨ Φ v = p.2)
        have hPre : ∀ x ∈ U₀ ∪ W₀, ∃ v : Fin N, Φ v = x := by
          intro x hx
          simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hImg x hx
        have hEdgeProps : ∀ p ∈ P₀,
            (edgeOf p).card = 2 ∧ (edgeOf p).image Φ = {p.1, p.2} ∧ edgeOf p ∈ lkEdges := by
          intro p hp
          obtain ⟨hp1, hp2⟩ := hP₀ p hp
          obtain ⟨v₁, hv₁⟩ := hPre p.1 (Finset.mem_union_left W₀ hp1)
          obtain ⟨v₂, hv₂⟩ := hPre p.2 (Finset.mem_union_right U₀ hp2)
          have hv₁₂ : v₁ ≠ v₂ := by
            intro hEq
            have hp_eq : p.1 = p.2 := hv₁.symm.trans ((congrArg Φ hEq).trans hv₂)
            exact Finset.disjoint_left.mp hDisj₀ hp1 (hp_eq ▸ hp2)
          have hEqPair : edgeOf p = {v₁, v₂} := by
            ext v
            simp only [edgeOf, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, ← hv₁, ← hv₂, hΦ.eq_iff]
          have hCard : (edgeOf p).card = 2 := hEqPair ▸ Finset.card_pair hv₁₂
          have hImgEq : (edgeOf p).image Φ = {p.1, p.2} := by
            rw [hEqPair, Finset.image_insert, Finset.image_singleton, hv₁, hv₂]
          exact ⟨hCard, hImgEq, (hEdges _).mpr ⟨hCard, p, hp, hImgEq⟩⟩
        have hEdgesToFinset : lkEdges.toFinset = P₀.image edgeOf := by
          ext s
          simp only [List.mem_toFinset, Finset.mem_image]
          constructor
          · intro hs
            obtain ⟨_, p, hp, hs_img⟩ := (hEdges s).mp hs
            refine ⟨p, hp, ?_⟩
            exact Finset.image_injective hΦ ((hEdgeProps p hp).2.1.trans hs_img.symm)
          · rintro ⟨p, hp, rfl⟩
            exact (hEdgeProps p hp).2.2
        have hEdgeInj : Set.InjOn edgeOf (P₀ : Set (α × α)) := by
          intro p hp q hq hEq
          have hImgP := (hEdgeProps p hp).2.1
          have hImgQ := (hEdgeProps q hq).2.1
          have hPairEq : ({p.1, p.2} : Finset α) = {q.1, q.2} := by
            rw [← hImgP, ← hImgQ, hEq]
          obtain ⟨h1, h2⟩ := hBipPairInj hDisj₀ (hP₀ p hp).1 (hP₀ q hq).1
            (hP₀ p hp).2 (hP₀ q hq).2 hPairEq
          exact Prod.ext h1 h2
        have hEdgesLen : lkEdges.length = P₀.card := by
          rw [← List.toFinset_card_of_nodup hNodup, hEdgesToFinset,
            Finset.card_image_of_injOn hEdgeInj]
        have hVertsChar : ∀ v : Fin N, v ∈ lkVerts ↔ Φ v ∈ U₀ ∪ W₀ := by
          intro v
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨s, hs, hv_s⟩
            have hs_mem : s ∈ P₀.image edgeOf := hEdgesToFinset ▸ List.mem_toFinset.mpr hs
            rcases Finset.mem_image.mp hs_mem with ⟨p, hp, rfl⟩
            simp only [edgeOf, Finset.mem_filter, Finset.mem_univ, true_and] at hv_s
            rcases hv_s with h1 | h2
            · exact Or.inl (h1 ▸ (hP₀ p hp).1)
            · exact Or.inr (h2 ▸ (hP₀ p hp).2)
          · rintro (hvU | hvW)
            · obtain ⟨w, hw⟩ := Finset.card_pos.mp (hPosU₀ (Φ v) hvU)
              rw [Finset.mem_filter] at hw
              refine ⟨edgeOf (Φ v, w), (hEdgeProps (Φ v, w) hw.2).2.2, ?_⟩
              simp [edgeOf]
            · obtain ⟨u, hu⟩ := Finset.card_pos.mp (hPosW₀ (Φ v) hvW)
              rw [Finset.mem_filter] at hu
              refine ⟨edgeOf (u, Φ v), (hEdgeProps (u, Φ v) hu.2).2.2, ?_⟩
              simp [edgeOf]
        have hVertsCard : lkVerts.card = U₀.card + W₀.card := by
          have hImgVerts : lkVerts.image Φ = U₀ ∪ W₀ := by
            ext x
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨v, hv, rfl⟩
              exact (hVertsChar v).mp hv
            · intro hx
              obtain ⟨v, rfl⟩ := hPre x hx
              exact ⟨v, (hVertsChar v).mpr hx, rfl⟩
          rw [← Finset.card_image_of_injective lkVerts hΦ, hImgVerts,
            Finset.card_union_of_disjoint hDisj₀]
        have hDegGen : ∀ v : Fin N,
            (lkEdges.filter (fun s => decide (v ∈ s))).length =
              (P₀.filter (fun p => Φ v = p.1 ∨ Φ v = p.2)).card := by
          intro v
          rw [hFiltLen lkEdges hNodup v, hEdgesToFinset]
          have hFilterImg : (P₀.image edgeOf).filter (fun s => v ∈ s) =
              (P₀.filter (fun p => Φ v = p.1 ∨ Φ v = p.2)).image edgeOf := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨p, hp, rfl⟩, hv_s⟩
              simp only [edgeOf, Finset.mem_filter, Finset.mem_univ, true_and] at hv_s
              exact ⟨p, ⟨hp, hv_s⟩, rfl⟩
            · rintro ⟨p, ⟨hp, hv_p⟩, rfl⟩
              refine ⟨⟨p, hp, rfl⟩, ?_⟩
              simp only [edgeOf, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hv_p
          rw [hFilterImg, Finset.card_image_of_injOn]
          exact hEdgeInj.mono (fun _ hp => (Finset.mem_filter.mp hp).1)
        have hDegVertU : ∀ v ∈ lkVerts, Φ v ∈ U₀ →
            (lkEdges.filter (fun s => decide (v ∈ s))).length =
              (W₀.filter (fun w => (Φ v, w) ∈ P₀)).card := by
          intro v _ hvU
          rw [hDegGen v]
          have hEqF : P₀.filter (fun p => Φ v = p.1 ∨ Φ v = p.2) =
              (W₀.filter (fun w => (Φ v, w) ∈ P₀)).image (fun w => (Φ v, w)) := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
            constructor
            · rintro ⟨hab, h1 | h2⟩
              · subst h1
                exact ⟨b, ⟨(hP₀ _ hab).2, hab⟩, rfl, rfl⟩
              · exfalso
                exact Finset.disjoint_left.mp hDisj₀ hvU (h2.symm ▸ (hP₀ _ hab).2)
            · rintro ⟨w, ⟨_, hvw⟩, rfl, rfl⟩
              exact ⟨hvw, Or.inl rfl⟩
          rw [hEqF, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        have hDegVertW : ∀ v ∈ lkVerts, Φ v ∈ W₀ →
            (lkEdges.filter (fun s => decide (v ∈ s))).length =
              (U₀.filter (fun u => (u, Φ v) ∈ P₀)).card := by
          intro v _ hvW
          rw [hDegGen v]
          have hEqF : P₀.filter (fun p => Φ v = p.1 ∨ Φ v = p.2) =
              (U₀.filter (fun u => (u, Φ v) ∈ P₀)).image (fun u => (u, Φ v)) := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
            constructor
            · rintro ⟨hab, h1 | h2⟩
              · exfalso
                exact Finset.disjoint_left.mp hDisj₀ (h1 ▸ (hP₀ _ hab).1) hvW
              · subst h2
                exact ⟨a, ⟨(hP₀ _ hab).1, hab⟩, rfl, rfl⟩
            · rintro ⟨u, ⟨_, huv⟩, rfl, rfl⟩
              exact ⟨huv, Or.inr rfl⟩
          rw [hEqF, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        have hConn : IsSimpleGraphConn lkVerts lkEdges := by
          obtain ⟨u₀, hu₀⟩ := hU₀_ne
          obtain ⟨v₀, hv₀⟩ := hPre u₀ (Finset.mem_union_left W₀ hu₀)
          have hv₀_mem : v₀ ∈ lkVerts :=
            (hVertsChar v₀).mpr (hv₀ ▸ Finset.mem_union_left W₀ hu₀)
          have hStepLift : ∀ {a b : α},
              Relation.ReflTransGen (fun x y =>
                x ∈ U₀ ∧ y ∈ U₀ ∧ ∃ w ∈ W₀, (x, w) ∈ P₀ ∧ (y, w) ∈ P₀) a b →
              ∀ v_a v_b : Fin N, Φ v_a = a → Φ v_b = b →
                Relation.ReflTransGen (fun x y => ∃ c ∈ lkEdges, x ∈ c ∧ y ∈ c) v_a v_b := by
            intro a b hab
            induction hab with
            | refl =>
              intro v_a v_b hva hvb
              have hEq : v_a = v_b := hΦ (hva.trans hvb.symm)
              subst hEq
              exact Relation.ReflTransGen.refl
            | @tail x y _ hstep ih =>
              intro v_a v_y hva hvy
              rcases hstep with ⟨hxU, _, w, hwW, hxw, hyw⟩
              obtain ⟨v_x, hvx⟩ := hPre x (Finset.mem_union_left W₀ hxU)
              obtain ⟨v_w, hvw⟩ := hPre w (Finset.mem_union_right U₀ hwW)
              have h1 := ih v_a v_x hva hvx
              have h2 : ∃ c ∈ lkEdges, v_x ∈ c ∧ v_w ∈ c := by
                refine ⟨edgeOf (x, w), (hEdgeProps (x, w) hxw).2.2, ?_, ?_⟩
                · simp [edgeOf, hvx]
                · simp [edgeOf, hvw]
              have h3 : ∃ c ∈ lkEdges, v_w ∈ c ∧ v_y ∈ c := by
                refine ⟨edgeOf (y, w), (hEdgeProps (y, w) hyw).2.2, ?_, ?_⟩
                · simp [edgeOf, hvw]
                · simp [edgeOf, hvy]
              exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail h1 h2) h3
          have hToU : ∀ v ∈ lkVerts, ∃ v_u : Fin N, Φ v_u ∈ U₀ ∧
              Relation.ReflTransGen (fun x y => ∃ c ∈ lkEdges, x ∈ c ∧ y ∈ c) v v_u := by
            intro v hv
            have hvUW := (hVertsChar v).mp hv
            rw [Finset.mem_union] at hvUW
            rcases hvUW with hvU | hvW
            · exact ⟨v, hvU, Relation.ReflTransGen.refl⟩
            · obtain ⟨u, hu⟩ := Finset.card_pos.mp (hPosW₀ (Φ v) hvW)
              rw [Finset.mem_filter] at hu
              obtain ⟨v_u, hvu⟩ := hPre u (Finset.mem_union_left W₀ hu.1)
              refine ⟨v_u, hvu ▸ hu.1, Relation.ReflTransGen.single ?_⟩
              refine ⟨edgeOf (u, Φ v), (hEdgeProps (u, Φ v) hu.2).2.2, ?_, ?_⟩
              · simp [edgeOf]
              · simp [edgeOf, hvu]
          refine ⟨⟨v₀, hv₀_mem⟩, ?_⟩
          intro v₁ hv₁ v₂ hv₂
          obtain ⟨v_u₁, hvu₁, hPath₁⟩ := hToU v₁ hv₁
          obtain ⟨v_u₂, hvu₂, hPath₂⟩ := hToU v₂ hv₂
          have hMid := hStepLift (hConnU₀ (Φ v_u₁) hvu₁ (Φ v_u₂) hvu₂) v_u₁ v_u₂ rfl rfl
          exact Relation.ReflTransGen.trans hPath₁
            (Relation.ReflTransGen.trans hMid (hSymmRTG lkEdges hPath₂))
        exact ⟨hVertsCard, hEdgesLen, hConn, hVertsChar, hDegVertU, hDegVertW⟩
      refine ⟨⟨hUW_card, ?_⟩, ?_⟩
      · 
        intro N Φ lkEdges hΦ hImg hNodup hEdges
        dsimp only
        have hPosU : ∀ u ∈ U, 0 < (W.filter (fun w => (u, w) ∈ pairs)).card := by
          intro u hu; rw [hDegU u hu]; omega
        have hPosW : ∀ w ∈ W, 0 < (U.filter (fun u => (u, w) ∈ pairs)).card := by
          intro w hw; rw [hDegW w hw]; omega
        obtain ⟨hVCard, hELen, hConn, hVChar, hDU, hDW⟩ :=
          hPhiLift U W pairs Finset.Subset.rfl Finset.Subset.rfl hUne hSub
            hPosU hPosW hConnU Φ lkEdges hΦ hImg hNodup hEdges
        obtain ⟨hPairsCard, _⟩ := hDoubleCount U Finset.Subset.rfl
        have hPairsEq : pairs.filter (fun p => p.1 ∈ U) = pairs :=
          Finset.filter_true_of_mem fun p hp => (hSub p hp).1
        rw [hPairsEq] at hPairsCard
        refine ⟨by omega, hELen.trans hPairsCard, hConn, ?_⟩
        intro v hv
        have hvUW := (hVChar v).mp hv
        rw [Finset.mem_union] at hvUW
        rcases hvUW with hvU | hvW
        · exact (hDU v hv hvU).trans (hDegU (Φ v) hvU)
        · exact (hDW v hv hvW).trans (hDegW (Φ v) hvW)
      · 
        intro U_in hUin_sub hUin_ne hUout_ne hConnIn
        dsimp only
        let F_in : α → Finset α := fun w => U_in.filter (fun u => (u, w) ∈ pairs)
        let W_cut := W.filter (fun w => (F_in w).card = 1)
        let W_int := W.filter (fun w => (F_in w).card = 2)
        have hFin_le2 : ∀ w ∈ W, (F_in w).card ≤ 2 := by
          intro w hw
          rw [← hDegW w hw]
          exact Finset.card_le_card (fun u hu => by
            simp only [F_in, Finset.mem_filter] at hu ⊢
            exact ⟨hUin_sub hu.1, hu.2⟩)
        have hSumSplit : ∑ w ∈ W, (F_in w).card = W_cut.card + 2 * W_int.card := by
          have hPointwise : ∀ w ∈ W,
              (F_in w).card =
                (if (F_in w).card = 1 then 1 else 0) +
                (if (F_in w).card = 2 then 2 else 0) := by
            intro w hw
            have hle := hFin_le2 w hw
            split_ifs <;> omega
          rw [Finset.sum_congr rfl hPointwise, Finset.sum_add_distrib]
          have h1 : (∑ w ∈ W, if (F_in w).card = 1 then 1 else 0) = W_cut.card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have h2 : (∑ w ∈ W, if (F_in w).card = 2 then 2 else 0) = 2 * W_int.card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
          rw [h1, h2]
        obtain ⟨hP0_U, hP0_W⟩ := hDoubleCount U_in hUin_sub
        have hBalance : 2 * U_in.card = W_cut.card + 2 * W_int.card := by
          calc 2 * U_in.card = (pairs.filter (fun p => p.1 ∈ U_in)).card := hP0_U.symm
            _ = ∑ w ∈ W, (F_in w).card := hP0_W
            _ = W_cut.card + 2 * W_int.card := hSumSplit
        obtain ⟨u₀, hu₀⟩ := hUin_ne
        obtain ⟨u_out, hu_out_sdiff⟩ := hUout_ne
        rw [Finset.mem_sdiff] at hu_out_sdiff
        have hCut_ge1 : 1 ≤ W_cut.card := by
          obtain ⟨a, b, ha_in, hb_notin, _, hbU, w, hwW, haw, hbw⟩ :=
            hCrossRTG (fun x => x ∈ U_in)
              (hConnU u₀ (hUin_sub hu₀) u_out hu_out_sdiff.1) hu₀ hu_out_sdiff.2
          have ha_F : a ∈ F_in w := Finset.mem_filter.mpr ⟨ha_in, haw⟩
          have hCard_ge1 : 1 ≤ (F_in w).card := Finset.card_pos.mpr ⟨a, ha_F⟩
          have hCard_lt2 : (F_in w).card < 2 := by
            rw [← hDegW w hwW]
            refine Finset.card_lt_card ⟨?_, ?_⟩
            · intro u hu
              simp only [F_in, Finset.mem_filter] at hu ⊢
              exact ⟨hUin_sub hu.1, hu.2⟩
            · intro hSubRev
              have hb_F : b ∈ F_in w := hSubRev (Finset.mem_filter.mpr ⟨hbU, hbw⟩)
              exact hb_notin (Finset.mem_filter.mp hb_F).1
          have hw_cut : w ∈ W_cut := Finset.mem_filter.mpr ⟨hwW, by omega⟩
          exact Finset.card_pos.mpr ⟨w, hw_cut⟩
        have hTreeBound : ∀ k : ℕ, ∀ (S E : Finset α),
            (U_in \ S).card = k →
            S ⊆ U_in →
            E ⊆ W_int →
            u₀ ∈ S →
            (∀ w ∈ E, ∀ u ∈ U_in, (u, w) ∈ pairs → u ∈ S) →
            S.card ≤ E.card + 1 →
            U_in.card ≤ W_int.card + 1 := by
          intro k
          refine Nat.strongRecOn k ?_
          intro k ih S E hk hS_sub hE_sub hu₀_S hClosed hCardSE
          by_cases hRem : (U_in \ S).Nonempty
          · obtain ⟨z, hz_sdiff⟩ := hRem
            rw [Finset.mem_sdiff] at hz_sdiff
            obtain ⟨a, b, ha_S, hb_notS, _, hb_in, w, hwW, haw, hbw⟩ :=
              hCrossRTG (fun x => x ∈ S)
                (hConnIn u₀ (hS_sub hu₀_S) z hz_sdiff.1) hu₀_S hz_sdiff.2
            have ha_in : a ∈ U_in := hS_sub ha_S
            have hab_ne : a ≠ b := fun hEq => hb_notS (hEq ▸ ha_S)
            have ha_F : a ∈ F_in w := Finset.mem_filter.mpr ⟨ha_in, haw⟩
            have hb_F : b ∈ F_in w := Finset.mem_filter.mpr ⟨hb_in, hbw⟩
            have hPairSub : ({a, b} : Finset α) ⊆ F_in w := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact ha_F
              · exact hb_F
            have hFw_ge2 : 2 ≤ (F_in w).card := by
              simpa only [Finset.card_pair hab_ne] using Finset.card_le_card hPairSub
            have hFw_le2 : (F_in w).card ≤ 2 := hFin_le2 w hwW
            have hFw_eq2 : (F_in w).card = 2 := by omega
            have hw_int : w ∈ W_int := Finset.mem_filter.mpr ⟨hwW, hFw_eq2⟩
            have hw_notE : w ∉ E := fun hwE => hb_notS (hClosed w hwE b hb_in hbw)
            let S' := S ∪ F_in w
            let E' := insert w E
            have hS'_sub : S' ⊆ U_in :=
              Finset.union_subset hS_sub (fun u hu => (Finset.mem_filter.mp hu).1)
            have hE'_sub : E' ⊆ W_int := Finset.insert_subset_iff.mpr ⟨hw_int, hE_sub⟩
            have hu₀_S' : u₀ ∈ S' := Finset.mem_union_left _ hu₀_S
            have hClosed' : ∀ w' ∈ E', ∀ u ∈ U_in, (u, w') ∈ pairs → u ∈ S' := by
              intro w' hw' u hu_in huw'
              rcases Finset.mem_insert.mp hw' with rfl | hw'E
              · exact Finset.mem_union_right S (Finset.mem_filter.mpr ⟨hu_in, huw'⟩)
              · exact Finset.mem_union_left _ (hClosed w' hw'E u hu_in huw')
            have hInter_ge1 : 1 ≤ (S ∩ F_in w).card :=
              Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha_S, ha_F⟩⟩
            have hUnionCard := Finset.card_union_add_card_inter S (F_in w)
            have hE'_card : E'.card = E.card + 1 := by simp [E', hw_notE]
            have hCardS'E' : S'.card ≤ E'.card + 1 := by
              change (S ∪ F_in w).card ≤ E'.card + 1
              omega
            have hSdiffLt : (U_in \ S').card < k := by
              rw [← hk]
              refine Finset.card_lt_card ⟨?_, ?_⟩
              · intro x hx
                rw [Finset.mem_sdiff] at hx ⊢
                exact ⟨hx.1, fun hxS => hx.2 (Finset.mem_union_left _ hxS)⟩
              · intro hSubRev
                have hb_sdiff' : b ∈ U_in \ S' :=
                  hSubRev (Finset.mem_sdiff.mpr ⟨hb_in, hb_notS⟩)
                exact (Finset.mem_sdiff.mp hb_sdiff').2 (Finset.mem_union_right S hb_F)
            exact ih (U_in \ S').card hSdiffLt S' E' rfl hS'_sub hE'_sub hu₀_S' hClosed' hCardS'E'
          · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hRem
            have hEqS : U_in = S := Finset.Subset.antisymm hRem hS_sub
            have hELe : E.card ≤ W_int.card := Finset.card_le_card hE_sub
            rw [hEqS]
            omega
        have hUin_le : U_in.card ≤ W_int.card + 1 := by
          refine hTreeBound (U_in \ {u₀}).card {u₀} ∅ rfl
            (Finset.singleton_subset_iff.mpr hu₀) (Finset.empty_subset _)
            (Finset.mem_singleton_self u₀) ?_ (by simp)
          intro w hw
          simp at hw
        have hCut_eq2 : W_cut.card = 2 := by omega
        have hInt_eq : W_int.card + 1 = U_in.card := by omega
        refine ⟨hCut_eq2, hInt_eq, ?_⟩
        intro N Φ lkEdges hΦ hImg hNodup hEdges
        let W₀ := W_int ∪ W_cut
        let P₀ := pairs.filter (fun p => p.1 ∈ U_in)
        have hW₀_sub : W₀ ⊆ W :=
          Finset.union_subset (fun _ hw => (Finset.mem_filter.mp hw).1)
            (fun _ hw => (Finset.mem_filter.mp hw).1)
        have hDisj_IntCut : Disjoint W_int W_cut := by
          rw [Finset.disjoint_left]
          intro w hw_int hw_cut
          have h2 := (Finset.mem_filter.mp hw_int).2
          have h1 := (Finset.mem_filter.mp hw_cut).2
          omega
        have hW₀_card : W₀.card = U_in.card + 1 := by
          have h1 := Finset.card_union_of_disjoint hDisj_IntCut
          change (W_int ∪ W_cut).card = U_in.card + 1
          omega
        have hP₀_sub : ∀ p ∈ P₀, p.1 ∈ U_in ∧ p.2 ∈ W₀ := by
          intro p hp
          obtain ⟨hp_pairs, hp1_in⟩ := Finset.mem_filter.mp hp
          have hp2_W : p.2 ∈ W := (hSub p hp_pairs).2
          have hp1_F : p.1 ∈ F_in p.2 := Finset.mem_filter.mpr ⟨hp1_in, hp_pairs⟩
          have hge1 : 1 ≤ (F_in p.2).card := Finset.card_pos.mpr ⟨p.1, hp1_F⟩
          have hle2 : (F_in p.2).card ≤ 2 := hFin_le2 p.2 hp2_W
          refine ⟨hp1_in, ?_⟩
          rw [Finset.mem_union]
          by_cases h2 : (F_in p.2).card = 2
          · exact Or.inl (Finset.mem_filter.mpr ⟨hp2_W, h2⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hp2_W, by omega⟩)
        have hDegUin_W₀ : ∀ u ∈ U_in, (W₀.filter (fun w => (u, w) ∈ P₀)).card = 2 := by
          intro u hu
          have hEqF : W₀.filter (fun w => (u, w) ∈ P₀) = W.filter (fun w => (u, w) ∈ pairs) := by
            ext w
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hw₀, hp₀⟩
              exact ⟨hW₀_sub hw₀, (Finset.mem_filter.mp hp₀).1⟩
            · rintro ⟨_, huw⟩
              have hp₀ : (u, w) ∈ P₀ := Finset.mem_filter.mpr ⟨huw, hu⟩
              exact ⟨(hP₀_sub (u, w) hp₀).2, hp₀⟩
          rw [hEqF]
          exact hDegU u (hUin_sub hu)
        have hDegW₀_Uin : ∀ w ∈ W₀, (U_in.filter (fun u => (u, w) ∈ P₀)) = F_in w := by
          intro w _
          ext u
          simp only [F_in, P₀, Finset.mem_filter]
          tauto
        have hPosU₀ : ∀ u ∈ U_in, 0 < (W₀.filter (fun w => (u, w) ∈ P₀)).card := by
          intro u hu; rw [hDegUin_W₀ u hu]; omega
        have hPosW₀ : ∀ w ∈ W₀, 0 < (U_in.filter (fun u => (u, w) ∈ P₀)).card := by
          intro w hw
          rw [hDegW₀_Uin w hw]
          rcases Finset.mem_union.mp hw with hw_int | hw_cut
          · rw [(Finset.mem_filter.mp hw_int).2]; omega
          · rw [(Finset.mem_filter.mp hw_cut).2]; omega
        have hConnU₀ : ∀ u₁ ∈ U_in, ∀ u₂ ∈ U_in,
            Relation.ReflTransGen (fun a b =>
              a ∈ U_in ∧ b ∈ U_in ∧ ∃ w ∈ W₀, (a, w) ∈ P₀ ∧ (b, w) ∈ P₀) u₁ u₂ := by
          intro u₁ hu₁ u₂ hu₂
          have hRaw := hConnIn u₁ hu₁ u₂ hu₂
          induction hRaw with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            rcases hstep with ⟨ha, hb, w, _, haw, hbw⟩
            have haP : ( _, w ) ∈ P₀ := Finset.mem_filter.mpr ⟨haw, ha⟩
            have hbP : ( _, w ) ∈ P₀ := Finset.mem_filter.mpr ⟨hbw, hb⟩
            exact Relation.ReflTransGen.tail (ih ha)
              ⟨ha, hb, w, (hP₀_sub _ haP).2, haP, hbP⟩
        have hEdgesP₀ : ∀ s : Finset (Fin N), s ∈ lkEdges ↔
            (s.card = 2 ∧ ∃ p ∈ P₀, s.image Φ = {p.1, p.2}) := by
          intro s
          rw [hEdges s]
          simp only [P₀, Finset.mem_filter]
          constructor
          · rintro ⟨hs2, p, hp, hp1, hImgS⟩
            exact ⟨hs2, p, ⟨hp, hp1⟩, hImgS⟩
          · rintro ⟨hs2, p, ⟨hp, hp1⟩, hImgS⟩
            exact ⟨hs2, p, hp, hp1, hImgS⟩
        obtain ⟨hVCard, hELen, hConn, hVChar, hDU, hDW⟩ :=
          hPhiLift U_in W₀ P₀ hUin_sub hW₀_sub ⟨u₀, hu₀⟩ hP₀_sub
            hPosU₀ hPosW₀ hConnU₀ Φ lkEdges hΦ hImg hNodup hEdgesP₀
        let lkVerts := Finset.univ.filter (fun v : Fin N => ∃ s ∈ lkEdges, v ∈ s)
        have hDeg1Set : (lkVerts.filter
            (fun v => (lkEdges.filter (fun s => decide (v ∈ s))).length = 1)).image Φ = W_cut := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨v, ⟨hv, hlen1⟩, rfl⟩
            have hvUW := (hVChar v).mp hv
            rw [Finset.mem_union] at hvUW
            rcases hvUW with hvU | hvW
            · exfalso
              have h2 := (hDU v hv hvU).trans (hDegUin_W₀ (Φ v) hvU)
              omega
            · have hFw_len : (F_in (Φ v)).card = 1 := by
                rw [← hDegW₀_Uin (Φ v) hvW, ← hDW v hv hvW]
                exact hlen1
              exact Finset.mem_filter.mpr ⟨hW₀_sub hvW, hFw_len⟩
          · intro hx_cut
            have hx_W₀ : x ∈ W₀ := Finset.mem_union_right W_int hx_cut
            have hx_img := hImg x (Finset.mem_union_right U_in hx_W₀)
            simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx_img
            obtain ⟨v, rfl⟩ := hx_img
            have hv : v ∈ lkVerts := (hVChar v).mpr (Finset.mem_union_right U_in hx_W₀)
            refine ⟨v, ⟨hv, ?_⟩, rfl⟩
            rw [hDW v hv hx_W₀, hDegW₀_Uin (Φ v) hx_W₀]
            exact (Finset.mem_filter.mp hx_cut).2
        have hDeg1Card : (lkVerts.filter
            (fun v => (lkEdges.filter (fun s => decide (v ∈ s))).length = 1)).card = 2 := by
          rw [← Finset.card_image_of_injective _ hΦ, hDeg1Set, hCut_eq2]
        refine ⟨by omega, hELen.trans hP0_U, hConn, hDeg1Card, ?_⟩
        intro v hv
        have hvUW := (hVChar v).mp hv
        rw [Finset.mem_union] at hvUW
        rcases hvUW with hvU | hvW
        · exact Or.inr ((hDU v hv hvU).trans (hDegUin_W₀ (Φ v) hvU))
        · rw [hDW v hv hvW, hDegW₀_Uin (Φ v) hvW]
          rcases Finset.mem_union.mp hvW with hw_int | hw_cut
          · exact Or.inr (Finset.mem_filter.mp hw_int).2
          · exact Or.inl (Finset.mem_filter.mp hw_cut).2
    · 
      intro N A G_V G_E lkTris hDisj hAne hGEne hGE hGV hNodup hTris
      dsimp only
      let lkEdgesSet := (Finset.univ : Finset (Finset (Fin N))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
      let lkVerts := Finset.univ.filter (fun u : Fin N => ∃ f ∈ lkTris, u ∈ f)
      obtain ⟨a₀, ha₀⟩ := hAne
      obtain ⟨e₀, he₀⟩ := hGEne
      have hGV_mem : ∀ u : Fin N, u ∈ G_V ↔ ∃ e ∈ G_E, u ∈ e := by
        intro u
        conv_lhs => rw [hGV]
        simp
      have hVertsEq : lkVerts = A ∪ G_V := by
        ext u
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨f, hf, hu_f⟩
          obtain ⟨a, ha, e, he, rfl⟩ := (hTris f).mp hf
          rcases Finset.mem_insert.mp hu_f with rfl | hu_e
          · exact Or.inl ha
          · exact Or.inr ((hGE e he).2 hu_e)
        · rintro (huA | huV)
          · exact ⟨insert u e₀, (hTris _).mpr ⟨u, huA, e₀, he₀, rfl⟩, Finset.mem_insert_self _ _⟩
          · obtain ⟨e, he, hu_e⟩ := (hGV_mem u).mp huV
            exact ⟨insert a₀ e, (hTris _).mpr ⟨a₀, ha₀, e, he, rfl⟩, Finset.mem_insert_of_mem hu_e⟩
      have hConn : IsSimpleGraphConn lkVerts lkTris := by
        obtain ⟨u₀, hu₀_e₀⟩ := Finset.card_pos.mp (by rw [(hGE e₀ he₀).1]; omega)
        have hToApex : ∀ u ∈ lkVerts,
            Relation.ReflTransGen (fun x y => ∃ c ∈ lkTris, x ∈ c ∧ y ∈ c) u a₀ := by
          intro u hu
          rw [hVertsEq, Finset.mem_union] at hu
          rcases hu with huA | huV
          · exact Relation.ReflTransGen.tail
              (Relation.ReflTransGen.single
                ⟨insert u e₀, (hTris _).mpr ⟨u, huA, e₀, he₀, rfl⟩,
                  Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu₀_e₀⟩)
              ⟨insert a₀ e₀, (hTris _).mpr ⟨a₀, ha₀, e₀, he₀, rfl⟩,
                Finset.mem_insert_of_mem hu₀_e₀, Finset.mem_insert_self _ _⟩
          · obtain ⟨e, he, hu_e⟩ := (hGV_mem u).mp huV
            exact Relation.ReflTransGen.single
              ⟨insert a₀ e, (hTris _).mpr ⟨a₀, ha₀, e, he, rfl⟩,
                Finset.mem_insert_of_mem hu_e, Finset.mem_insert_self _ _⟩
        refine ⟨⟨a₀, hVertsEq ▸ Finset.mem_union_left G_V ha₀⟩, ?_⟩
        intro u hu v hv
        exact Relation.ReflTransGen.trans (hToApex u hu) (hSymmRTG lkTris (hToApex v hv))
      have hTrisLen : lkTris.length = A.card * G_E.card := by
        rw [← List.toFinset_card_of_nodup hNodup]
        have hTrisEq : lkTris.toFinset = (A ×ˢ G_E).image (fun p => insert p.1 p.2) := by
          ext f
          simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_product, Prod.exists]
          rw [hTris f]
          constructor
          · rintro ⟨a, ha, e, he, rfl⟩
            exact ⟨a, e, ⟨ha, he⟩, rfl⟩
          · rintro ⟨a, e, ⟨ha, he⟩, rfl⟩
            exact ⟨a, ha, e, he, rfl⟩
        rw [hTrisEq, Finset.card_image_of_injOn, Finset.card_product]
        rintro ⟨a₁, e₁⟩ hp₁ ⟨a₂, e₂⟩ hp₂ hEq
        dsimp only at hEq
        rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
        have ha₁_mem : a₁ ∈ insert a₂ e₂ := hEq ▸ Finset.mem_insert_self a₁ e₁
        have ha₁₂ : a₁ = a₂ := by
          rcases Finset.mem_insert.mp ha₁_mem with rfl | ha₁_e₂
          · rfl
          · exact absurd ((hGE e₂ hp₂.2).2 ha₁_e₂) (Finset.disjoint_left.mp hDisj hp₁.1)
        subst ha₁₂
        have he₁₂ : e₁ = e₂ := by
          ext x
          constructor
          · intro hx₁
            have hx_ins : x ∈ insert a₁ e₂ := hEq ▸ Finset.mem_insert_of_mem hx₁
            rcases Finset.mem_insert.mp hx_ins with rfl | hx₂
            · exact absurd ((hGE e₁ hp₁.2).2 hx₁) (Finset.disjoint_left.mp hDisj hp₁.1)
            · exact hx₂
          · intro hx₂
            have hx_ins : x ∈ insert a₁ e₁ := hEq.symm ▸ Finset.mem_insert_of_mem hx₂
            rcases Finset.mem_insert.mp hx_ins with rfl | hx₁
            · exact absurd ((hGE e₂ hp₂.2).2 hx₂) (Finset.disjoint_left.mp hDisj hp₁.1)
            · exact hx₁
        exact Prod.ext rfl he₁₂
      let E_cone : Finset (Finset (Fin N)) :=
        (A ×ˢ G_V).image (fun p => ({p.1, p.2} : Finset (Fin N)))
      have hEconeCard : E_cone.card = A.card * G_V.card := by
        rw [Finset.card_image_of_injOn, Finset.card_product]
        rintro ⟨a₁, u₁⟩ hp₁ ⟨a₂, u₂⟩ hp₂ hEq
        dsimp only at hEq
        rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
        obtain ⟨h1, h2⟩ := hBipPairInj hDisj hp₁.1 hp₂.1 hp₁.2 hp₂.2 hEq
        exact Prod.ext h1 h2
      have hDisjEdges : Disjoint G_E E_cone := by
        rw [Finset.disjoint_left]
        intro s hs_GE hs_cone
        rcases Finset.mem_image.mp hs_cone with ⟨⟨a, u⟩, hp, rfl⟩
        have ha_A : a ∈ A := (Finset.mem_product.mp hp).1
        have ha_GV : a ∈ G_V := (hGE _ hs_GE).2 (Finset.mem_insert_self a {u})
        exact Finset.disjoint_left.mp hDisj ha_A ha_GV
      have hEdgesEq : lkEdgesSet = G_E ∪ E_cone := by
        ext s
        simp only [lkEdgesSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨hs2, f, hf, hs_sub⟩
          obtain ⟨a, ha, e, he, rfl⟩ := (hTris f).mp hf
          by_cases ha_s : a ∈ s
          · right
            obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs2
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_s
            rcases ha_s with hax | hay
            · subst hax
              have hy_ins : y ∈ insert a e :=
                hs_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
              rcases Finset.mem_insert.mp hy_ins with rfl | hy_e
              · exact absurd rfl hxy
              · exact Finset.mem_image.mpr
                  ⟨(a, y), Finset.mem_product.mpr ⟨ha, (hGE e he).2 hy_e⟩, rfl⟩
            · subst hay
              have hx_ins : x ∈ insert a e := hs_sub (Finset.mem_insert_self x {a})
              rcases Finset.mem_insert.mp hx_ins with rfl | hx_e
              · exact absurd rfl hxy
              · refine Finset.mem_image.mpr
                  ⟨(a, x), Finset.mem_product.mpr ⟨ha, (hGE e he).2 hx_e⟩, ?_⟩
                exact Finset.pair_comm a x
          · left
            have hs_sub_e : s ⊆ e := by
              intro x hx
              rcases Finset.mem_insert.mp (hs_sub hx) with rfl | hx_e
              · exact absurd hx ha_s
              · exact hx_e
            exact Finset.eq_of_subset_of_card_le hs_sub_e (by rw [(hGE e he).1, hs2]) ▸ he
        · rintro (hs_GE | hs_cone)
          · exact ⟨(hGE s hs_GE).1, insert a₀ s, (hTris _).mpr ⟨a₀, ha₀, s, hs_GE, rfl⟩,
              Finset.subset_insert a₀ s⟩
          · rcases Finset.mem_image.mp hs_cone with ⟨⟨a, u⟩, hp, rfl⟩
            obtain ⟨ha, hu⟩ := Finset.mem_product.mp hp
            have hau_ne : a ≠ u := fun hEq => Finset.disjoint_left.mp hDisj ha (hEq ▸ hu)
            obtain ⟨e, he, hu_e⟩ := (hGV_mem u).mp hu
            refine ⟨Finset.card_pair hau_ne, insert a e, (hTris _).mpr ⟨a, ha, e, he, rfl⟩, ?_⟩
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hxa | hxu
            · rw [hxa]
              exact Finset.mem_insert_self a e
            · rw [hxu]
              exact Finset.mem_insert_of_mem hu_e
      have hVertsCard : lkVerts.card = A.card + G_V.card := by
        rw [hVertsEq, Finset.card_union_of_disjoint hDisj]
      have hEdgesCard : lkEdgesSet.card = G_E.card + A.card * G_V.card := by
        rw [hEdgesEq, Finset.card_union_of_disjoint hDisjEdges, hEconeCard]
      refine ⟨hConn, ?_⟩
      rw [hVertsCard, hEdgesCard, hTrisLen]
      push_cast
      ring
    · 
      intro N verts tris hne hCard3 hVerts hDual
      have hExTri : ∃ f₀, f₀ ∈ tris := by
        cases tris with
        | nil => exact absurd rfl hne
        | cons f₀ _ => exact ⟨f₀, List.mem_cons_self⟩
      obtain ⟨f₀, hf₀⟩ := hExTri
      obtain ⟨u₀, hu₀_f₀⟩ := Finset.card_pos.mp (by rw [hCard3 f₀ hf₀]; omega)
      have hu₀_verts : u₀ ∈ verts := by
        rw [hVerts, Finset.mem_filter]
        exact ⟨Finset.mem_univ u₀, f₀, hf₀, hu₀_f₀⟩
      have hChain : ∀ {f₁ f₂ : Finset (Fin N)},
          Relation.ReflTransGen (fun a b => a ∈ tris ∧ b ∈ tris ∧ (a ∩ b).card = 2) f₁ f₂ →
          f₁ ∈ tris →
          ∀ x ∈ f₁, ∀ y ∈ f₂,
            Relation.ReflTransGen (fun a b => ∃ c ∈ tris, a ∈ c ∧ b ∈ c) x y := by
        intro f₁ f₂ hRel
        induction hRel with
        | refl =>
          intro hf₁ x hx y hy
          exact Relation.ReflTransGen.single ⟨f₁, hf₁, hx, hy⟩
        | @tail a b _ hab ih =>
          intro hf₁ x hx y hy
          rcases hab with ⟨_, hb_tris, hInter⟩
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hInter]; omega)
          obtain ⟨hw_a, hw_b⟩ := Finset.mem_inter.mp hw
          exact Relation.ReflTransGen.tail (ih hf₁ x hx w hw_a) ⟨b, hb_tris, hw_b, hy⟩
      refine ⟨⟨u₀, hu₀_verts⟩, ?_⟩
      intro u hu v hv
      rw [hVerts, Finset.mem_filter] at hu hv
      obtain ⟨_, f_u, hfu, hu_fu⟩ := hu
      obtain ⟨_, f_v, hfv, hv_fv⟩ := hv
      exact hChain (hDual f_u hfu f_v hfv) hfu u hu_fu v hv_fv
  
  
  
  have hBdrySpec :
      let K₀ := arrBuildCombMan3 planes R_box chambers_in
      let Φ := arrVertOf planes R_box chambers_in
      (∀ σ ∈ arrActiveVerts planes R_box chambers_in,
        arrBary planes R_box σ ∈ openCube3 R_box ∧ arrBary planes R_box σ ∈ M₀) ∧
      (∀ s : Finset (Fin K₀.n),
        (K₀.tets.filter (fun t => decide (s ⊆ tetFinset t))).length =
          (@Finset.filter _ (fun F => s.image Φ ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2})
            (Classical.decPred _) (arrFlags planes R_box chambers_in)).card) ∧
      (∀ s : Finset (Fin K₀.n),
        K₀.isSimplexOf s ↔
          (s.Nonempty ∧
            (∀ u ∈ s, ∀ w ∈ s, u ≠ w → arrRank planes (Φ u) ≠ arrRank planes (Φ w)) ∧
            (∀ u ∈ s, ∀ w ∈ s, arrRank planes (Φ u) < arrRank planes (Φ w) →
              arrSignLt (Φ u) (Φ w)))) ∧
      (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
        (K₀.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
        (K₀.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) ∧
      K₀.geomMap '' K₀.bdryCarrier = M₀ \ interior M₀ ∧
      (∀ v : Fin K₀.n,
        (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) ↔
          (arrRank planes (Φ v) ≤ 2 ∧ arrBary planes R_box (Φ v) ∈ M₀ \ interior M₀)) ∧
      (∀ e : Finset (Fin K₀.n), ∀ u₁ u₂ : Fin K₀.n,
        e = {u₁, u₂} → K₀.isSimplexOf e → arrRank planes (Φ u₁) < arrRank planes (Φ u₂) →
        ((∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f) ↔
          (arrRank planes (Φ u₂) ≤ 2 ∧ arrBary planes R_box (Φ u₂) ∈ M₀ \ interior M₀))) := by
    clear hEulerLe1 hGrid hSpec3 hGraph
    rcases hSpec2 with ⟨hLe_refl, hLe_trans, _hLe_anti, hPtSign, hClosedChar, hSubIff,
      hRkProps, hRankMono, _, hVerts0, _, _, _hUpCube, _, _hDown, hBetween,
      hD01, hD02, hD13, hD23, hCombBundle⟩
    let chambers_box := @Finset.filter _ (fun τ : ArrSign planes.length => arrRank planes τ = 3)
      (Classical.decPred _) (arrRealizable planes R_box)
    rcases hSpec4 with ⟨hChIn_ne, hChDisj, hChUnion, hM₀_eq, hOut_eq, hChIn_cube,
      hBoxConn, hSplitLocal⟩
    change chambers_in ∪ chambers_out = chambers_box at hChUnion
    have hBoxMem : ∀ τ : ArrSign planes.length,
        τ ∈ chambers_box ↔ (τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3) := by
      intro τ
      exact @Finset.mem_filter _ _ (Classical.decPred _) _ _
    have hChIn_rk3 : ∀ τ ∈ chambers_in, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 := by
      intro τ hτ
      exact (hBoxMem τ).mp (hChUnion ▸ Finset.mem_union_left chambers_out hτ)
    have hChOut_rk3 : ∀ τ ∈ chambers_out, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 := by
      intro τ hτ
      exact (hBoxMem τ).mp (hChUnion ▸ Finset.mem_union_right chambers_in hτ)
    let K₀ := arrBuildCombMan3 planes R_box chambers_in
    let Φ := arrVertOf planes R_box chambers_in
    obtain ⟨hActChar, hΦ_inj, hΦ_img, hPosEq, _hTetsNe, hTetsNodup, _hVertInTet, _hDetPos,
      _hInjCarrier, _hImgCarrier, _hNewBdry, _hOldBdry, hTetFlags, hFace2Tri⟩ :=
      hCombBundle chambers_in hChIn_ne hChIn_rk3
    have hOpenSubClosed : openCube3 R_box ⊆ closedCube3 R_box :=
      fun _ hx i => le_of_lt (hx i)
    have hBaryClosed : ∀ σ ∈ arrRealizable planes R_box,
        arrBary planes R_box σ ∈ arrClosedFace planes R_box σ := by
      intro σ hσ
      rcases (hVerts0 σ hσ).2.2.1 with ⟨hCube, hSign⟩
      rw [hClosedChar σ hσ _ hCube, hSign]
      exact hLe_refl σ
    have hEqOfLeEqRk : ∀ {σ τ : ArrSign planes.length},
        σ ∈ arrRealizable planes R_box → τ ∈ arrRealizable planes R_box →
        arrSignLe σ τ → arrRank planes σ = arrRank planes τ → σ = τ := by
      intro σ τ hσ hτ hLe hRk
      by_contra hne
      have hlt := hRankMono σ hσ τ hτ ⟨hLe, hne⟩
      omega
    have hCrossRTG : ∀ {α : Type} {r : α → α → Prop} (P : α → Prop) {x y : α},
        Relation.ReflTransGen r x y → P x → ¬ P y →
        ∃ a b, P a ∧ ¬ P b ∧ r a b := by
      intro α r P x y hxy hx hy
      induction hxy with
      | refl => exact absurd hx hy
      | @tail b c _ hbc ih =>
        by_cases hb : P b
        · exact ⟨b, c, hb, hy, hbc⟩
        · exact ih hb
    have hActBary : ∀ σ ∈ arrActiveVerts planes R_box chambers_in,
        arrBary planes R_box σ ∈ openCube3 R_box ∧ arrBary planes R_box σ ∈ M₀ := by
      intro σ hσ
      obtain ⟨hσ_real, τ₃, hτ₃_in, hLe⟩ := (hActChar σ).mp hσ
      have hτ₃_real := (hChIn_rk3 τ₃ hτ₃_in).1
      have hInFace : arrBary planes R_box σ ∈ arrClosedFace planes R_box τ₃ :=
        ((hSubIff σ hσ_real τ₃ hτ₃_real).mpr hLe) (hBaryClosed σ hσ_real)
      refine ⟨hChIn_cube τ₃ hτ₃_in hInFace, ?_⟩
      rw [hM₀_eq]
      exact Set.mem_iUnion₂.mpr ⟨τ₃, hτ₃_in, hInFace⟩
    have hActPre : ∀ σ ∈ arrActiveVerts planes R_box chambers_in, ∃ v : Fin K₀.n, Φ v = σ := by
      intro σ hσ
      rw [← hΦ_img, Finset.mem_image] at hσ
      rcases hσ with ⟨v, _, rfl⟩
      exact ⟨v, rfl⟩
    have hFlagMem : ∀ F, F ∈ arrFlags planes R_box chambers_in ↔
        IsArrFlag4 planes R_box chambers_in F := by
      intro F
      simp [arrFlags]
    let flagVerts : (ArrSign planes.length × ArrSign planes.length ×
        ArrSign planes.length × ArrSign planes.length) → Finset (Fin K₀.n) :=
      fun F => Finset.univ.filter (fun v => Φ v ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _))
    have hFlagAct : ∀ F ∈ arrFlags planes R_box chambers_in,
        F.1 ∈ arrActiveVerts planes R_box chambers_in ∧
        F.2.1 ∈ arrActiveVerts planes R_box chambers_in ∧
        F.2.2.1 ∈ arrActiveVerts planes R_box chambers_in ∧
        F.2.2.2 ∈ arrActiveVerts planes R_box chambers_in := by
      intro F hF
      rcases (hFlagMem F).mp hF with ⟨h0r, h1r, h2r, h3in, _, _, _, _, h01, h12, h23⟩
      exact ⟨(hActChar F.1).mpr ⟨h0r, F.2.2.2, h3in, hLe_trans _ _ _ h01 (hLe_trans _ _ _ h12 h23)⟩,
        (hActChar F.2.1).mpr ⟨h1r, F.2.2.2, h3in, hLe_trans _ _ _ h12 h23⟩,
        (hActChar F.2.2.1).mpr ⟨h2r, F.2.2.2, h3in, h23⟩,
        (hActChar F.2.2.2).mpr ⟨(hChIn_rk3 _ h3in).1, F.2.2.2, h3in, hLe_refl _⟩⟩
    have hFlagVertsImg : ∀ F ∈ arrFlags planes R_box chambers_in,
        (flagVerts F).image Φ = {F.1, F.2.1, F.2.2.1, F.2.2.2} ∧
        (flagVerts F).card = 4 ∧
        flagVerts F ∈ K₀.tets.map tetFinset := by
      intro F hF
      obtain ⟨h0a, h1a, h2a, h3a⟩ := hFlagAct F hF
      rcases (hFlagMem F).mp hF with ⟨_, _, _, _, hrk0, hrk1, hrk2, hrk3, _, _, _⟩
      have hImgEq : (flagVerts F).image Φ = {F.1, F.2.1, F.2.2.1, F.2.2.2} := by
        ext σ
        simp only [flagVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hσ
          have hσ_act : σ ∈ arrActiveVerts planes R_box chambers_in := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
            rcases hσ with rfl | rfl | rfl | rfl <;> assumption
          obtain ⟨v, rfl⟩ := hActPre σ hσ_act
          exact ⟨v, hσ, rfl⟩
      have hCard4 : (flagVerts F).card = 4 := by
        rw [← Finset.card_image_of_injective _ hΦ_inj, hImgEq]
        have h01_ne : F.1 ≠ F.2.1 := fun h => by rw [h, hrk1] at hrk0; omega
        have h02_ne : F.1 ≠ F.2.2.1 := fun h => by rw [h, hrk2] at hrk0; omega
        have h03_ne : F.1 ≠ F.2.2.2 := fun h => by rw [h, hrk3] at hrk0; omega
        have h12_ne : F.2.1 ≠ F.2.2.1 := fun h => by rw [h, hrk2] at hrk1; omega
        have h13_ne : F.2.1 ≠ F.2.2.2 := fun h => by rw [h, hrk3] at hrk1; omega
        have h23_ne : F.2.2.1 ≠ F.2.2.2 := fun h => by rw [h, hrk3] at hrk2; omega
        simp [h01_ne, h02_ne, h03_ne, h12_ne, h13_ne, h23_ne]
      exact ⟨hImgEq, hCard4, (hTetFlags (flagVerts F)).mpr ⟨hCard4, F, hF, hImgEq⟩⟩
    have hFlagSetInj : ∀ {F G}, F ∈ arrFlags planes R_box chambers_in →
        G ∈ arrFlags planes R_box chambers_in →
        ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) = {G.1, G.2.1, G.2.2.1, G.2.2.2} → F = G := by
      intro F G hF hG hSetEq
      rcases (hFlagMem F).mp hF with ⟨_, _, _, _, hrF0, hrF1, hrF2, hrF3, _, _, _⟩
      rcases (hFlagMem G).mp hG with ⟨_, _, _, _, hrG0, hrG1, hrG2, hrG3, _, _, _⟩
      have hMemG : ∀ x ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _),
          x = G.1 ∨ x = G.2.1 ∨ x = G.2.2.1 ∨ x = G.2.2.2 := by
        intro x hx
        rw [hSetEq] at hx
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
      have h0 : F.1 = G.1 := by
        rcases hMemG F.1 (by simp) with h | h | h | h
        · exact h
        · exfalso; rw [h, hrG1] at hrF0; omega
        · exfalso; rw [h, hrG2] at hrF0; omega
        · exfalso; rw [h, hrG3] at hrF0; omega
      have h1 : F.2.1 = G.2.1 := by
        rcases hMemG F.2.1 (by simp) with h | h | h | h
        · exfalso; rw [h, hrG0] at hrF1; omega
        · exact h
        · exfalso; rw [h, hrG2] at hrF1; omega
        · exfalso; rw [h, hrG3] at hrF1; omega
      have h2 : F.2.2.1 = G.2.2.1 := by
        rcases hMemG F.2.2.1 (by simp) with h | h | h | h
        · exfalso; rw [h, hrG0] at hrF2; omega
        · exfalso; rw [h, hrG1] at hrF2; omega
        · exact h
        · exfalso; rw [h, hrG3] at hrF2; omega
      have h3 : F.2.2.2 = G.2.2.2 := by
        rcases hMemG F.2.2.2 (by simp) with h | h | h | h
        · exfalso; rw [h, hrG0] at hrF3; omega
        · exfalso; rw [h, hrG1] at hrF3; omega
        · exfalso; rw [h, hrG2] at hrF3; omega
        · exact h
      exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))
    have hFlagCount : ∀ s : Finset (Fin K₀.n),
        (K₀.tets.filter (fun t => decide (s ⊆ tetFinset t))).length =
          (@Finset.filter _ (fun F => s.image Φ ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2})
            (Classical.decPred _) (arrFlags planes R_box chambers_in)).card := by
      intro s
      have hLenMap : (K₀.tets.filter (fun t => decide (s ⊆ tetFinset t))).length =
          ((K₀.tets.map tetFinset).filter (fun s' => decide (s ⊆ s'))).length := by
        rw [List.filter_map, List.length_map]
        rfl
      rw [hLenMap, ← List.toFinset_card_of_nodup (hTetsNodup.filter _)]
      have hToFinsetEq : ((K₀.tets.map tetFinset).filter (fun s' => decide (s ⊆ s'))).toFinset =
          ((arrFlags planes R_box chambers_in).filter
            (fun F => s.image Φ ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2})).image flagVerts := by
        ext s'
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
          Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨hs'_mem, hs_sub⟩
          obtain ⟨_, F, hF, hs'_img⟩ := (hTetFlags s').mp hs'_mem
          have hs'_eq : s' = flagVerts F :=
            Finset.image_injective hΦ_inj (hs'_img.trans (hFlagVertsImg F hF).1.symm)
          refine ⟨F, ⟨hF, ?_⟩, hs'_eq.symm⟩
          rw [← hs'_img]
          exact Finset.image_subset_image hs_sub
        · rintro ⟨F, ⟨hF, hImgSub⟩, rfl⟩
          refine ⟨(hFlagVertsImg F hF).2.2, ?_⟩
          intro v hv
          simp only [flagVerts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hImgSub (Finset.mem_image_of_mem Φ hv)
      rw [hToFinsetEq, Finset.card_image_of_injOn]
      · congr 1
        ext F
        simp [@Finset.mem_filter _ _ (Classical.decPred _)]
      · intro F hF G hG hEq
        rw [Finset.mem_coe, Finset.mem_filter] at hF hG
        have hImgEq : ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) = {G.1, G.2.1, G.2.2.1, G.2.2.2} := by
          rw [← (hFlagVertsImg F hF.1).1, ← (hFlagVertsImg G hG.1).1, hEq]
        exact hFlagSetInj hF.1 hG.1 hImgEq
    have hFillBetween : ∀ (α τ : ArrSign planes.length),
        α ∈ arrRealizable planes R_box → τ ∈ arrRealizable planes R_box →
        arrSignLe α τ → ∀ r : ℕ, arrRank planes α ≤ r → r ≤ arrRank planes τ →
        ∃ σ ∈ arrRealizable planes R_box,
          arrSignLe α σ ∧ arrSignLe σ τ ∧ arrRank planes σ = r := by
      intro α τ hα hτ hLe r hr_lo hr_hi
      have hτ_le3 : arrRank planes τ ≤ 3 := (hRkProps τ hτ).1
      by_cases hEqLo : r = arrRank planes α
      · exact ⟨α, hα, hLe_refl α, hLe, hEqLo.symm⟩
      · by_cases hEqHi : r = arrRank planes τ
        · exact ⟨τ, hτ, hLe, hLe_refl τ, hEqHi.symm⟩
        · have hlt_lo : arrRank planes α < r := by omega
          have hlt_hi : r < arrRank planes τ := by omega
          have hατ_lt : arrSignLt α τ := ⟨hLe, fun h => by rw [h] at hlt_lo; omega⟩
          by_cases hStep1 : r + 1 = arrRank planes τ
          · obtain ⟨σ, hσ_real, hασ, hστ, hrkσ⟩ :=
              hBetween α hα τ hτ hατ_lt (by omega)
            exact ⟨σ, hσ_real, hασ, hστ.1, by omega⟩
          · have hrkα0 : arrRank planes α = 0 := by omega
            obtain ⟨τ₂, hτ₂_real, hατ₂, hτ₂τ, hrkτ₂⟩ :=
              hBetween α hα τ hτ hατ_lt (by omega)
            have hατ₂_lt : arrSignLt α τ₂ := ⟨hατ₂, fun h => by rw [← h, hrkα0] at hrkτ₂; omega⟩
            obtain ⟨σ, hσ_real, hασ, hστ₂, hrkσ⟩ :=
              hBetween α hα τ₂ hτ₂_real hατ₂_lt (by omega)
            exact ⟨σ, hσ_real, hασ, hLe_trans _ _ _ hστ₂.1 hτ₂τ.1, by omega⟩
    have hDownTo : ∀ (τ : ArrSign planes.length),
        τ ∈ arrRealizable planes R_box → ∀ r : ℕ, r ≤ arrRank planes τ →
        ∃ σ ∈ arrRealizable planes R_box, arrSignLe σ τ ∧ arrRank planes σ = r := by
      intro τ hτ r hr
      obtain ⟨ν, hν⟩ := (hVerts0 τ hτ).1
      obtain ⟨hν_real, hrkν, hντ⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν
      obtain ⟨σ, hσ_real, _, hστ, hrkσ⟩ :=
        hFillBetween ν τ hν_real hτ hντ r (by omega) hr
      exact ⟨σ, hσ_real, hστ, hrkσ⟩
    have hSimplexChar : ∀ s : Finset (Fin K₀.n),
        K₀.isSimplexOf s ↔
          (s.Nonempty ∧
            (∀ u ∈ s, ∀ w ∈ s, u ≠ w → arrRank planes (Φ u) ≠ arrRank planes (Φ w)) ∧
            (∀ u ∈ s, ∀ w ∈ s, arrRank planes (Φ u) < arrRank planes (Φ w) →
              arrSignLt (Φ u) (Φ w))) := by
      intro s
      constructor
      · rintro ⟨hs_ne, t, ht, hs_sub⟩
        have ht_map : tetFinset t ∈ K₀.tets.map tetFinset := List.mem_map_of_mem ht
        obtain ⟨_, F, hF, hImgTet⟩ := (hTetFlags (tetFinset t)).mp ht_map
        rcases (hFlagMem F).mp hF with ⟨_, _, _, _, hr0, hr1, hr2, hr3, h01, h12, h23⟩
        have hMemF : ∀ u ∈ s, Φ u = F.1 ∨ Φ u = F.2.1 ∨ Φ u = F.2.2.1 ∨ Φ u = F.2.2.2 := by
          intro u hu
          have hmem : Φ u ∈ (tetFinset t).image Φ := Finset.mem_image_of_mem Φ (hs_sub hu)
          rw [hImgTet] at hmem
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
        refine ⟨hs_ne, ?_, ?_⟩
        · intro u hu w hw huw hRkEq
          have hΦne : Φ u ≠ Φ w := fun h => huw (hΦ_inj h)
          rcases hMemF u hu with hU | hU | hU | hU <;>
            rcases hMemF w hw with hW | hW | hW | hW <;>
            rw [hU, hW] at hRkEq hΦne <;>
            simp only [hr0, hr1, hr2, hr3] at hRkEq
          all_goals first | exact hΦne rfl | omega
        · intro u hu w hw hRkLt
          have hΦne : Φ u ≠ Φ w := fun h => by rw [h] at hRkLt; omega
          refine ⟨?_, hΦne⟩
          rcases hMemF u hu with hU | hU | hU | hU <;>
            rcases hMemF w hw with hW | hW | hW | hW <;>
            rw [hU, hW] at hRkLt ⊢ <;>
            simp only [hr0, hr1, hr2, hr3] at hRkLt
          all_goals first
            | omega
            | exact h01
            | exact h12
            | exact h23
            | exact hLe_trans _ _ _ h01 h12
            | exact hLe_trans _ _ _ h12 h23
            | exact hLe_trans _ _ _ h01 (hLe_trans _ _ _ h12 h23)
      · rintro ⟨hs_ne, hDistRk, hChainLt⟩
        have hu_real : ∀ u ∈ s, Φ u ∈ arrRealizable planes R_box ∧ arrRank planes (Φ u) ≤ 3 := by
          intro u hu
          have hact := (hPosEq u).1
          have hreal := ((hActChar (Φ u)).mp hact).1
          exact ⟨hreal, (hRkProps (Φ u) hreal).1⟩
        have hChainLe : ∀ u ∈ s, ∀ w ∈ s, arrRank planes (Φ u) ≤ arrRank planes (Φ w) →
            arrSignLe (Φ u) (Φ w) := by
          intro u hu w hw hle
          by_cases hEq : u = w
          · subst hEq; exact hLe_refl _
          · have hne_rk := hDistRk u hu w hw hEq
            exact (hChainLt u hu w hw (by omega)).1
        obtain ⟨u_max, hu_max_s, hMaxRk⟩ := s.exists_max_image (fun u => arrRank planes (Φ u)) hs_ne
        obtain ⟨_, τ₃, hτ₃_in, hMaxLeτ₃⟩ := (hActChar (Φ u_max)).mp (hPosEq u_max).1
        obtain ⟨hτ₃_real, hrkτ₃⟩ := hChIn_rk3 τ₃ hτ₃_in
        have hAllLeτ₃ : ∀ u ∈ s, arrSignLe (Φ u) τ₃ := by
          intro u hu
          exact hLe_trans _ _ _ (hChainLe u hu u_max hu_max_s (hMaxRk u hu)) hMaxLeτ₃
        have hExτ₂ : ∃ τ₂ ∈ arrRealizable planes R_box,
            arrRank planes τ₂ = 2 ∧ arrSignLe τ₂ τ₃ ∧
            (∀ u ∈ s, arrRank planes (Φ u) = 2 → Φ u = τ₂) ∧
            (∀ u ∈ s, arrRank planes (Φ u) ≤ 2 → arrSignLe (Φ u) τ₂) := by
          by_cases hHas2 : (s.filter (fun u => arrRank planes (Φ u) = 2)).Nonempty
          · obtain ⟨u₂, hu₂_f⟩ := hHas2
            obtain ⟨hu₂_s, hrk2⟩ := Finset.mem_filter.mp hu₂_f
            refine ⟨Φ u₂, (hu_real u₂ hu₂_s).1, hrk2, hAllLeτ₃ u₂ hu₂_s, ?_, ?_⟩
            · intro u hu hru
              by_contra hne
              exact hDistRk u hu u₂ hu₂_s (fun h => hne (congrArg Φ h)) (hru.trans hrk2.symm)
            · intro u hu hle2
              exact hChainLe u hu u₂ hu₂_s (by omega)
          · by_cases hHasLe1 : (s.filter (fun u => arrRank planes (Φ u) ≤ 1)).Nonempty
            · obtain ⟨u_lo, hu_lo_f, hLoMax⟩ :=
                (s.filter (fun u => arrRank planes (Φ u) ≤ 1)).exists_max_image
                  (fun u => arrRank planes (Φ u)) hHasLe1
              obtain ⟨hu_lo_s, hrk_lo⟩ := Finset.mem_filter.mp hu_lo_f
              obtain ⟨τ₂, hτ₂_real, hLoτ₂, hτ₂τ₃, hrkτ₂⟩ :=
                hFillBetween (Φ u_lo) τ₃ (hu_real u_lo hu_lo_s).1 hτ₃_real
                  (hAllLeτ₃ u_lo hu_lo_s) 2 (by omega) (by omega)
              refine ⟨τ₂, hτ₂_real, hrkτ₂, hτ₂τ₃, ?_, ?_⟩
              · intro u hu hru
                exfalso
                exact hHas2 ⟨u, Finset.mem_filter.mpr ⟨hu, hru⟩⟩
              · intro u hu hle2
                have hle1 : arrRank planes (Φ u) ≤ 1 := by
                  by_cases h2 : arrRank planes (Φ u) = 2
                  · exfalso; exact hHas2 ⟨u, Finset.mem_filter.mpr ⟨hu, h2⟩⟩
                  · omega
                have hu_f : u ∈ s.filter (fun w => arrRank planes (Φ w) ≤ 1) :=
                  Finset.mem_filter.mpr ⟨hu, hle1⟩
                exact hLe_trans _ _ _ (hChainLe u hu u_lo hu_lo_s (hLoMax u hu_f)) hLoτ₂
            · obtain ⟨τ₂, hτ₂_real, hτ₂τ₃, hrkτ₂⟩ := hDownTo τ₃ hτ₃_real 2 (by omega)
              refine ⟨τ₂, hτ₂_real, hrkτ₂, hτ₂τ₃, ?_, ?_⟩
              · intro u hu hru
                exfalso; exact hHas2 ⟨u, Finset.mem_filter.mpr ⟨hu, hru⟩⟩
              · intro u hu hle2
                exfalso
                by_cases h2 : arrRank planes (Φ u) = 2
                · exact hHas2 ⟨u, Finset.mem_filter.mpr ⟨hu, h2⟩⟩
                · exact hHasLe1 ⟨u, Finset.mem_filter.mpr ⟨hu, by omega⟩⟩
        obtain ⟨τ₂, hτ₂_real, hrkτ₂, hτ₂τ₃, hEq2, hLeτ₂⟩ := hExτ₂
        have hExτ₁ : ∃ τ₁ ∈ arrRealizable planes R_box,
            arrRank planes τ₁ = 1 ∧ arrSignLe τ₁ τ₂ ∧
            (∀ u ∈ s, arrRank planes (Φ u) = 1 → Φ u = τ₁) ∧
            (∀ u ∈ s, arrRank planes (Φ u) ≤ 1 → arrSignLe (Φ u) τ₁) := by
          by_cases hHas1 : (s.filter (fun u => arrRank planes (Φ u) = 1)).Nonempty
          · obtain ⟨u₁, hu₁_f⟩ := hHas1
            obtain ⟨hu₁_s, hrk1⟩ := Finset.mem_filter.mp hu₁_f
            refine ⟨Φ u₁, (hu_real u₁ hu₁_s).1, hrk1, hLeτ₂ u₁ hu₁_s (by omega), ?_, ?_⟩
            · intro u hu hru
              by_contra hne
              exact hDistRk u hu u₁ hu₁_s (fun h => hne (congrArg Φ h)) (hru.trans hrk1.symm)
            · intro u hu hle1
              exact hChainLe u hu u₁ hu₁_s (by omega)
          · by_cases hHas0 : (s.filter (fun u => arrRank planes (Φ u) = 0)).Nonempty
            · obtain ⟨u₀, hu₀_f⟩ := hHas0
              obtain ⟨hu₀_s, hrk0⟩ := Finset.mem_filter.mp hu₀_f
              obtain ⟨τ₁, hτ₁_real, h0τ₁, hτ₁τ₂, hrkτ₁⟩ :=
                hFillBetween (Φ u₀) τ₂ (hu_real u₀ hu₀_s).1 hτ₂_real
                  (hLeτ₂ u₀ hu₀_s (by omega)) 1 (by omega) (by omega)
              refine ⟨τ₁, hτ₁_real, hrkτ₁, hτ₁τ₂, ?_, ?_⟩
              · intro u hu hru
                exfalso; exact hHas1 ⟨u, Finset.mem_filter.mpr ⟨hu, hru⟩⟩
              · intro u hu hle1
                have hru0 : arrRank planes (Φ u) = 0 := by
                  by_cases h1 : arrRank planes (Φ u) = 1
                  · exfalso; exact hHas1 ⟨u, Finset.mem_filter.mpr ⟨hu, h1⟩⟩
                  · omega
                exact hLe_trans _ _ _ (hChainLe u hu u₀ hu₀_s (by omega)) h0τ₁
            · obtain ⟨τ₁, hτ₁_real, hτ₁τ₂, hrkτ₁⟩ := hDownTo τ₂ hτ₂_real 1 (by omega)
              refine ⟨τ₁, hτ₁_real, hrkτ₁, hτ₁τ₂, ?_, ?_⟩
              · intro u hu hru
                exfalso; exact hHas1 ⟨u, Finset.mem_filter.mpr ⟨hu, hru⟩⟩
              · intro u hu hle1
                exfalso
                by_cases h1 : arrRank planes (Φ u) = 1
                · exact hHas1 ⟨u, Finset.mem_filter.mpr ⟨hu, h1⟩⟩
                · exact hHas0 ⟨u, Finset.mem_filter.mpr ⟨hu, by omega⟩⟩
        obtain ⟨τ₁, hτ₁_real, hrkτ₁, hτ₁τ₂, hEq1, hLeτ₁⟩ := hExτ₁
        have hExτ₀ : ∃ τ₀ ∈ arrRealizable planes R_box,
            arrRank planes τ₀ = 0 ∧ arrSignLe τ₀ τ₁ ∧
            (∀ u ∈ s, arrRank planes (Φ u) = 0 → Φ u = τ₀) := by
          by_cases hHas0 : (s.filter (fun u => arrRank planes (Φ u) = 0)).Nonempty
          · obtain ⟨u₀, hu₀_f⟩ := hHas0
            obtain ⟨hu₀_s, hrk0⟩ := Finset.mem_filter.mp hu₀_f
            refine ⟨Φ u₀, (hu_real u₀ hu₀_s).1, hrk0, hLeτ₁ u₀ hu₀_s (by omega), ?_⟩
            intro u hu hru
            by_contra hne
            exact hDistRk u hu u₀ hu₀_s (fun h => hne (congrArg Φ h)) (hru.trans hrk0.symm)
          · obtain ⟨τ₀, hτ₀_real, hτ₀τ₁, hrkτ₀⟩ := hDownTo τ₁ hτ₁_real 0 (by omega)
            refine ⟨τ₀, hτ₀_real, hrkτ₀, hτ₀τ₁, ?_⟩
            intro u hu hru
            exfalso; exact hHas0 ⟨u, Finset.mem_filter.mpr ⟨hu, hru⟩⟩
        obtain ⟨τ₀, hτ₀_real, hrkτ₀, hτ₀τ₁, hEq0⟩ := hExτ₀
        have hEq3 : ∀ u ∈ s, arrRank planes (Φ u) = 3 → Φ u = τ₃ := by
          intro u hu hru
          exact hEqOfLeEqRk (hu_real u hu).1 hτ₃_real (hAllLeτ₃ u hu) (hru.trans hrkτ₃.symm)
        let F := (τ₀, τ₁, τ₂, τ₃)
        have hF_mem : F ∈ arrFlags planes R_box chambers_in :=
          (hFlagMem F).mpr ⟨hτ₀_real, hτ₁_real, hτ₂_real, hτ₃_in,
            hrkτ₀, hrkτ₁, hrkτ₂, hrkτ₃, hτ₀τ₁, hτ₁τ₂, hτ₂τ₃⟩
        obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp (hFlagVertsImg F hF_mem).2.2
        refine ⟨hs_ne, t, ht, ?_⟩
        rw [ht_eq]
        intro u hu
        simp only [flagVerts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        have hle3 := (hu_real u hu).2
        rcases (show arrRank planes (Φ u) = 0 ∨ arrRank planes (Φ u) = 1 ∨
            arrRank planes (Φ u) = 2 ∨ arrRank planes (Φ u) = 3 by omega) with h0 | h1 | h2 | h3
        · exact Or.inl (hEq0 u hu h0)
        · exact Or.inr (Or.inl (hEq1 u hu h1))
        · exact Or.inr (Or.inr (Or.inl (hEq2 u hu h2)))
        · exact Or.inr (Or.inr (Or.inr (hEq3 u hu h3)))
    have hTriCases : ∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
        ((K₀.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) ∨
        ((K₀.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∧
          ∃ τ₀ ∈ arrActiveVerts planes R_box chambers_in,
          ∃ τ₁ ∈ arrActiveVerts planes R_box chambers_in,
          ∃ τ₂ ∈ arrActiveVerts planes R_box chambers_in,
            arrRank planes τ₀ = 0 ∧ arrRank planes τ₁ = 1 ∧ arrRank planes τ₂ = 2 ∧
            arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂ ∧
            f.image Φ = {τ₀, τ₁, τ₂} ∧
            (∃ c_in ∈ chambers_in, arrSignLe τ₂ c_in) ∧
            (∃ c_out ∈ chambers_out, arrSignLe τ₂ c_out)) := by
      intro f hf3 hf_simp
      obtain ⟨_, hDistRk, hChainLt⟩ := (hSimplexChar f).mp hf_simp
      have hu_act : ∀ u ∈ f, Φ u ∈ arrActiveVerts planes R_box chambers_in :=
        fun u _ => (hPosEq u).1
      have hu_real : ∀ u ∈ f, Φ u ∈ arrRealizable planes R_box :=
        fun u hu => ((hActChar (Φ u)).mp (hu_act u hu)).1
      let R_f := f.image (fun u => arrRank planes (Φ u))
      have hRf_sub : R_f ⊆ ({0, 1, 2, 3} : Finset ℕ) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
        have hle3 := (hRkProps (Φ u) (hu_real u hu)).1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hRf_card : R_f.card = 3 := by
        rw [Finset.card_image_of_injOn, hf3]
        intro u hu w hw hEq
        by_contra hne
        exact hDistRk u hu w hw hne hEq
      have hDiffCard : (({0, 1, 2, 3} : Finset ℕ) \ R_f).card = 1 := by
        rw [Finset.card_sdiff_of_subset hRf_sub, hRf_card]
        decide
      obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hDiffCard
      have hm_mem : m ∈ ({0, 1, 2, 3} : Finset ℕ) \ R_f := hm_eq ▸ Finset.mem_singleton_self m
      have hm_in4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by
        have h := (Finset.mem_sdiff.mp hm_mem).1
        simpa only [Finset.mem_insert, Finset.mem_singleton] using h
      have hOtherInRf : ∀ r : ℕ, (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) → r ≠ m →
          ∃ u ∈ f, arrRank planes (Φ u) = r := by
        intro r hr4 hne
        have hr_in4 : r ∈ ({0, 1, 2, 3} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact hr4
        have hr_Rf : r ∈ R_f := by
          by_contra hnot
          have hr_sdiff : r ∈ ({0, 1, 2, 3} : Finset ℕ) \ R_f :=
            Finset.mem_sdiff.mpr ⟨hr_in4, hnot⟩
          rw [hm_eq, Finset.mem_singleton] at hr_sdiff
          exact hne hr_sdiff
        exact Finset.mem_image.mp hr_Rf
      have hImgPair3 : ∀ {u_a u_b u_c : Fin K₀.n},
          u_a ∈ f → u_b ∈ f → u_c ∈ f →
          arrRank planes (Φ u_a) < arrRank planes (Φ u_b) →
          arrRank planes (Φ u_b) < arrRank planes (Φ u_c) →
          f.image Φ = {Φ u_a, Φ u_b, Φ u_c} := by
        intro u_a u_b u_c ha hb hc hab hbc
        have hab_ne : Φ u_a ≠ Φ u_b := fun h => by rw [h] at hab; omega
        have hbc_ne : Φ u_b ≠ Φ u_c := fun h => by rw [h] at hbc; omega
        have hac_ne : Φ u_a ≠ Φ u_c := fun h => by rw [h] at hab; omega
        have hSub : ({Φ u_a, Φ u_b, Φ u_c} : Finset _) ⊆ f.image Φ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact Finset.mem_image_of_mem Φ ha
          · exact Finset.mem_image_of_mem Φ hb
          · exact Finset.mem_image_of_mem Φ hc
        have hCard3_lhs : ({Φ u_a, Φ u_b, Φ u_c} : Finset _).card = 3 := by
          simp [hab_ne, hbc_ne, hac_ne]
        have hCard3_rhs : (f.image Φ).card = 3 := by
          rw [Finset.card_image_of_injective f hΦ_inj, hf3]
        exact (Finset.eq_of_subset_of_card_le hSub (by omega)).symm
      have hFlagSubIff : ∀ {σ_a σ_b σ_c : ArrSign planes.length} (F),
          F ∈ arrFlags planes R_box chambers_in →
          (({σ_a, σ_b, σ_c} : Finset _) ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2} ↔
            σ_a ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ∧
            σ_b ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ∧
            σ_c ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _)) := by
        intro σ_a σ_b σ_c F _
        simp [Finset.insert_subset_iff]
      have hMemByRk : ∀ {σ : ArrSign planes.length} {F},
          F ∈ arrFlags planes R_box chambers_in →
          ((arrRank planes σ = 0 → (σ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ σ = F.1)) ∧
           (arrRank planes σ = 1 → (σ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ σ = F.2.1)) ∧
           (arrRank planes σ = 2 → (σ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ σ = F.2.2.1)) ∧
           (arrRank planes σ = 3 → (σ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ σ = F.2.2.2))) := by
        intro σ F hF
        rcases (hFlagMem F).mp hF with ⟨_, _, _, _, hr0, hr1, hr2, hr3, _, _, _⟩
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hrk <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] <;>
          (constructor;
           · rintro (rfl | rfl | rfl | rfl) <;> first | rfl | omega
           · rintro rfl; simp)
      rcases hm_in4 with rfl | rfl | rfl | rfl
      · left
        obtain ⟨u₁, hu₁, hr1⟩ := hOtherInRf 1 (by omega) (by omega)
        obtain ⟨u₂, hu₂, hr2⟩ := hOtherInRf 2 (by omega) (by omega)
        obtain ⟨u₃, hu₃, hr3⟩ := hOtherInRf 3 (by omega) (by omega)
        have hImgF := hImgPair3 hu₁ hu₂ hu₃ (by omega) (by omega)
        have hLe12 : arrSignLe (Φ u₁) (Φ u₂) := (hChainLt u₁ hu₁ u₂ hu₂ (by omega)).1
        have hLe23 : arrSignLe (Φ u₂) (Φ u₃) := (hChainLt u₂ hu₂ u₃ hu₃ (by omega)).1
        have h3in : Φ u₃ ∈ chambers_in := by
          obtain ⟨_, c₃, hc₃_in, hLe3⟩ := (hActChar (Φ u₃)).mp (hu_act u₃ hu₃)
          obtain ⟨hc₃_real, hrc₃⟩ := hChIn_rk3 c₃ hc₃_in
          exact hEqOfLeEqRk (hu_real u₃ hu₃) hc₃_real hLe3 (hr3.trans hrc₃.symm) ▸ hc₃_in
        rw [hFlagCount f, ← hD01 (Φ u₁) (hu_real u₁ hu₁) hr1]
        let flagSet := @Finset.filter _ (fun F => f.image Φ ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2})
          (Classical.decPred _) (arrFlags planes R_box chambers_in)
        have hBij : flagSet = (arrVerts0 planes R_box (Φ u₁)).image
            (fun ν₀ => (ν₀, Φ u₁, Φ u₂, Φ u₃)) := by
          ext F
          simp only [flagSet, @Finset.mem_filter _ _ (Classical.decPred _),
            Finset.mem_image, hFlagMem]
          constructor
          · rintro ⟨hF_is, hSub⟩
            have hF_mem : F ∈ arrFlags planes R_box chambers_in := (hFlagMem F).mpr hF_is
            rw [hImgF, hFlagSubIff F hF_mem] at hSub
            have heq1 := ((hMemByRk hF_mem).2.1 hr1).mp hSub.1
            have heq2 := ((hMemByRk hF_mem).2.2.1 hr2).mp hSub.2.1
            have heq3 := ((hMemByRk hF_mem).2.2.2 hr3).mp hSub.2.2
            refine ⟨F.1, ?_, Prod.ext rfl (Prod.ext heq1 (Prod.ext heq2 heq3))⟩
            exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨hF_is.1, hF_is.2.2.2.2.1, heq1 ▸ hF_is.2.2.2.2.2.2.2.2.1⟩
          · rintro ⟨ν₀, hν₀, rfl⟩
            obtain ⟨hν₀_real, hrk0, hLe01⟩ :=
              (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν₀
            refine ⟨⟨hν₀_real, hu_real u₁ hu₁, hu_real u₂ hu₂, h3in,
              hrk0, hr1, hr2, hr3, hLe01, hLe12, hLe23⟩, ?_⟩
            rw [hImgF]
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            tauto
        change flagSet.card = _
        rw [hBij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      · left
        obtain ⟨u₀, hu₀, hr0⟩ := hOtherInRf 0 (by omega) (by omega)
        obtain ⟨u₂, hu₂, hr2⟩ := hOtherInRf 2 (by omega) (by omega)
        obtain ⟨u₃, hu₃, hr3⟩ := hOtherInRf 3 (by omega) (by omega)
        have hImgF := hImgPair3 hu₀ hu₂ hu₃ (by omega) (by omega)
        have hLe02 : arrSignLe (Φ u₀) (Φ u₂) := (hChainLt u₀ hu₀ u₂ hu₂ (by omega)).1
        have hLe23 : arrSignLe (Φ u₂) (Φ u₃) := (hChainLt u₂ hu₂ u₃ hu₃ (by omega)).1
        have h3in : Φ u₃ ∈ chambers_in := by
          obtain ⟨_, c₃, hc₃_in, hLe3⟩ := (hActChar (Φ u₃)).mp (hu_act u₃ hu₃)
          obtain ⟨hc₃_real, hrc₃⟩ := hChIn_rk3 c₃ hc₃_in
          exact hEqOfLeEqRk (hu_real u₃ hu₃) hc₃_real hLe3 (hr3.trans hrc₃.symm) ▸ hc₃_in
        rw [hFlagCount f, ← hD02 (Φ u₀) (hu_real u₀ hu₀) (Φ u₂) (hu_real u₂ hu₂) hr0 hr2 hLe02]
        let midSet := @Finset.filter _ (fun τ₁ : ArrSign planes.length =>
          arrRank planes τ₁ = 1 ∧ arrSignLe (Φ u₀) τ₁ ∧ arrSignLe τ₁ (Φ u₂))
          (Classical.decPred _) (arrRealizable planes R_box)
        let flagSet := @Finset.filter _ (fun F => f.image Φ ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2})
          (Classical.decPred _) (arrFlags planes R_box chambers_in)
        have hBij : flagSet = midSet.image (fun ν₁ => (Φ u₀, ν₁, Φ u₂, Φ u₃)) := by
          ext F
          simp only [flagSet, midSet, @Finset.mem_filter _ _ (Classical.decPred _),
            Finset.mem_image, hFlagMem]
          constructor
          · rintro ⟨hF_is, hSub⟩
            have hF_mem : F ∈ arrFlags planes R_box chambers_in := (hFlagMem F).mpr hF_is
            rw [hImgF, hFlagSubIff F hF_mem] at hSub
            have heq0 := ((hMemByRk hF_mem).1 hr0).mp hSub.1
            have heq2 := ((hMemByRk hF_mem).2.2.1 hr2).mp hSub.2.1
            have heq3 := ((hMemByRk hF_mem).2.2.2 hr3).mp hSub.2.2
            refine ⟨F.2.1, ⟨hF_is.2.1, hF_is.2.2.2.2.2.1,
              heq0 ▸ hF_is.2.2.2.2.2.2.2.2.1, heq2 ▸ hF_is.2.2.2.2.2.2.2.2.2.1⟩,
              Prod.ext heq0 (Prod.ext rfl (Prod.ext heq2 heq3))⟩
          · rintro ⟨ν₁, ⟨hν₁_real, hrk1, h01, h12⟩, rfl⟩
            refine ⟨⟨hu_real u₀ hu₀, hν₁_real, hu_real u₂ hu₂, h3in,
              hr0, hrk1, hr2, hr3, h01, h12, hLe23⟩, ?_⟩
            rw [hImgF]
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            tauto
        change flagSet.card = _
        rw [hBij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1)]
      · left
        obtain ⟨u₀, hu₀, hr0⟩ := hOtherInRf 0 (by omega) (by omega)
        obtain ⟨u₁, hu₁, hr1⟩ := hOtherInRf 1 (by omega) (by omega)
        obtain ⟨u₃, hu₃, hr3⟩ := hOtherInRf 3 (by omega) (by omega)
        have hImgF := hImgPair3 hu₀ hu₁ hu₃ (by omega) (by omega)
        have hLe01 : arrSignLe (Φ u₀) (Φ u₁) := (hChainLt u₀ hu₀ u₁ hu₁ (by omega)).1
        have hLe13 : arrSignLe (Φ u₁) (Φ u₃) := (hChainLt u₁ hu₁ u₃ hu₃ (by omega)).1
        have h3in : Φ u₃ ∈ chambers_in := by
          obtain ⟨_, c₃, hc₃_in, hLe3⟩ := (hActChar (Φ u₃)).mp (hu_act u₃ hu₃)
          obtain ⟨hc₃_real, hrc₃⟩ := hChIn_rk3 c₃ hc₃_in
          exact hEqOfLeEqRk (hu_real u₃ hu₃) hc₃_real hLe3 (hr3.trans hrc₃.symm) ▸ hc₃_in
        rw [hFlagCount f, ← hD13 (Φ u₁) (hu_real u₁ hu₁) (Φ u₃) (hu_real u₃ hu₃) hr1 hr3 hLe13]
        let midSet := @Finset.filter _ (fun τ₂ : ArrSign planes.length =>
          arrRank planes τ₂ = 2 ∧ arrSignLe (Φ u₁) τ₂ ∧ arrSignLe τ₂ (Φ u₃))
          (Classical.decPred _) (arrRealizable planes R_box)
        let flagSet := @Finset.filter _ (fun F => f.image Φ ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2})
          (Classical.decPred _) (arrFlags planes R_box chambers_in)
        have hBij : flagSet = midSet.image (fun ν₂ => (Φ u₀, Φ u₁, ν₂, Φ u₃)) := by
          ext F
          simp only [flagSet, midSet, @Finset.mem_filter _ _ (Classical.decPred _),
            Finset.mem_image, hFlagMem]
          constructor
          · rintro ⟨hF_is, hSub⟩
            have hF_mem : F ∈ arrFlags planes R_box chambers_in := (hFlagMem F).mpr hF_is
            rw [hImgF, hFlagSubIff F hF_mem] at hSub
            have heq0 := ((hMemByRk hF_mem).1 hr0).mp hSub.1
            have heq1 := ((hMemByRk hF_mem).2.1 hr1).mp hSub.2.1
            have heq3 := ((hMemByRk hF_mem).2.2.2 hr3).mp hSub.2.2
            refine ⟨F.2.2.1, ⟨hF_is.2.2.1, hF_is.2.2.2.2.2.2.1,
              heq1 ▸ hF_is.2.2.2.2.2.2.2.2.2.1, heq3 ▸ hF_is.2.2.2.2.2.2.2.2.2.2⟩,
              Prod.ext heq0 (Prod.ext heq1 (Prod.ext rfl heq3))⟩
          · rintro ⟨ν₂, ⟨hν₂_real, hrk2, h12, h23⟩, rfl⟩
            refine ⟨⟨hu_real u₀ hu₀, hu_real u₁ hu₁, hν₂_real, h3in,
              hr0, hr1, hrk2, hr3, hLe01, h12, h23⟩, ?_⟩
            rw [hImgF]
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            tauto
        change flagSet.card = _
        rw [hBij, Finset.card_image_of_injective _
          (fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1)]
      · obtain ⟨u₀, hu₀, hr0⟩ := hOtherInRf 0 (by omega) (by omega)
        obtain ⟨u₁, hu₁, hr1⟩ := hOtherInRf 1 (by omega) (by omega)
        obtain ⟨u₂, hu₂, hr2⟩ := hOtherInRf 2 (by omega) (by omega)
        have hImgF := hImgPair3 hu₀ hu₁ hu₂ (by omega) (by omega)
        have hLe01 : arrSignLe (Φ u₀) (Φ u₁) := (hChainLt u₀ hu₀ u₁ hu₁ (by omega)).1
        have hLe12 : arrSignLe (Φ u₁) (Φ u₂) := (hChainLt u₁ hu₁ u₂ hu₂ (by omega)).1
        let C_all := @Finset.filter _ (fun τ₃ : ArrSign planes.length =>
          arrRank planes τ₃ = 3 ∧ arrSignLe (Φ u₂) τ₃)
          (Classical.decPred _) (arrRealizable planes R_box)
        let C_in := chambers_in.filter (fun τ₃ =>
          @decide (arrSignLe (Φ u₂) τ₃) (Classical.propDecidable _))
        let C_out := chambers_out.filter (fun τ₃ =>
          @decide (arrSignLe (Φ u₂) τ₃) (Classical.propDecidable _))
        have hCallCard : C_all.card = 2 :=
          hD23 (Φ u₂) (hu_real u₂ hu₂) hr2 (hActBary (Φ u₂) (hu_act u₂ hu₂)).1
        have hCallEq : C_all = C_in ∪ C_out := by
          ext τ₃
          simp only [C_all, C_in, C_out, @Finset.mem_filter _ _ (Classical.decPred _),
            Finset.mem_union, Finset.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)]
          constructor
          · rintro ⟨hreal, hrk3, hLe⟩
            have hbox : τ₃ ∈ chambers_box := (hBoxMem τ₃).mpr ⟨hreal, hrk3⟩
            rw [← hChUnion, Finset.mem_union] at hbox
            rcases hbox with hin | hout
            · exact Or.inl ⟨hin, hLe⟩
            · exact Or.inr ⟨hout, hLe⟩
          · rintro (⟨hin, hLe⟩ | ⟨hout, hLe⟩)
            · exact ⟨(hChIn_rk3 τ₃ hin).1, (hChIn_rk3 τ₃ hin).2, hLe⟩
            · exact ⟨(hChOut_rk3 τ₃ hout).1, (hChOut_rk3 τ₃ hout).2, hLe⟩
        have hDisjInOut : Disjoint C_in C_out :=
          hChDisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hSum2 : C_in.card + C_out.card = 2 := by
          rw [← Finset.card_union_of_disjoint hDisjInOut, ← hCallEq, hCallCard]
        obtain ⟨_, c₀_in, hc₀_in, hc₀_le⟩ := (hActChar (Φ u₂)).mp (hu_act u₂ hu₂)
        have hCin_ge1 : 1 ≤ C_in.card := by
          refine Finset.card_pos.mpr ⟨c₀_in, Finset.mem_filter.mpr ⟨hc₀_in, ?_⟩⟩
          exact @decide_eq_true _ (Classical.propDecidable _) hc₀_le
        have hLenEqCin : (K₀.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = C_in.card := by
          rw [hFlagCount f]
          let flagSet := @Finset.filter _ (fun F => f.image Φ ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2})
            (Classical.decPred _) (arrFlags planes R_box chambers_in)
          have hBij : flagSet = C_in.image (fun ν₃ => (Φ u₀, Φ u₁, Φ u₂, ν₃)) := by
            ext F
            simp only [flagSet, C_in, @Finset.mem_filter _ _ (Classical.decPred _),
              Finset.mem_image, Finset.mem_filter,
              @decide_eq_true_eq _ (Classical.propDecidable _), hFlagMem]
            constructor
            · rintro ⟨hF_is, hSub⟩
              have hF_mem : F ∈ arrFlags planes R_box chambers_in := (hFlagMem F).mpr hF_is
              rw [hImgF, hFlagSubIff F hF_mem] at hSub
              have heq0 := ((hMemByRk hF_mem).1 hr0).mp hSub.1
              have heq1 := ((hMemByRk hF_mem).2.1 hr1).mp hSub.2.1
              have heq2 := ((hMemByRk hF_mem).2.2.1 hr2).mp hSub.2.2
              exact ⟨F.2.2.2, ⟨hF_is.2.2.2.1, heq2 ▸ hF_is.2.2.2.2.2.2.2.2.2.2⟩,
                Prod.ext heq0 (Prod.ext heq1 (Prod.ext heq2 rfl))⟩
            · rintro ⟨ν₃, ⟨hν₃_in, h23⟩, rfl⟩
              refine ⟨⟨hu_real u₀ hu₀, hu_real u₁ hu₁, hu_real u₂ hu₂, hν₃_in,
                hr0, hr1, hr2, (hChIn_rk3 ν₃ hν₃_in).2, hLe01, hLe12, h23⟩, ?_⟩
              rw [hImgF]
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              tauto
          change flagSet.card = _
          rw [hBij, Finset.card_image_of_injective _
            (fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)]
        by_cases hCin2 : C_in.card = 2
        · exact Or.inl (hLenEqCin.trans hCin2)
        · right
          have hCin1 : C_in.card = 1 := by omega
          have hCout1 : C_out.card = 1 := by omega
          obtain ⟨c_out, hc_out_f⟩ := Finset.card_pos.mp (show 0 < C_out.card by omega)
          rw [Finset.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)] at hc_out_f
          exact ⟨hLenEqCin.trans hCin1, Φ u₀, hu_act u₀ hu₀, Φ u₁, hu_act u₁ hu₁,
            Φ u₂, hu_act u₂ hu₂, hr0, hr1, hr2, hLe01, hLe12, hImgF,
            ⟨c₀_in, hc₀_in, hc₀_le⟩, ⟨c_out, hc_out_f.1, hc_out_f.2⟩⟩
    have hClause6 : ∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f →
        (K₀.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
        (K₀.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2 := by
      intro f hf3 hf_simp
      rcases hTriCases f hf3 hf_simp with h2 | ⟨h1, _⟩
      · exact Or.inr h2
      · exact Or.inl h1
    have hMakeBdryFace : ∀ (τ₀ τ₁ τ₂ : ArrSign planes.length),
        τ₀ ∈ arrActiveVerts planes R_box chambers_in →
        τ₁ ∈ arrActiveVerts planes R_box chambers_in →
        τ₂ ∈ arrActiveVerts planes R_box chambers_in →
        arrRank planes τ₀ = 0 → arrRank planes τ₁ = 1 → arrRank planes τ₂ = 2 →
        arrSignLe τ₀ τ₁ → arrSignLe τ₁ τ₂ →
        (∃ c_out ∈ chambers_out, arrSignLe τ₂ c_out) →
        ∃ f : Finset (Fin K₀.n),
          K₀.isBdryFace f ∧ f.image Φ = {τ₀, τ₁, τ₂} ∧
          (∀ f' : Finset (Fin K₀.n), f'.card = 3 → f'.image Φ = {τ₀, τ₁, τ₂} →
            K₀.isBdryFace f') := by
      intro τ₀ τ₁ τ₂ h0a h1a h2a hr0 hr1 hr2 h01 h12 ⟨c_out, hc_out, h2out⟩
      obtain ⟨v₀, hv₀⟩ := hActPre τ₀ h0a
      obtain ⟨v₁, hv₁⟩ := hActPre τ₁ h1a
      obtain ⟨v₂, hv₂⟩ := hActPre τ₂ h2a
      have hv01 : v₀ ≠ v₁ := fun h => by have := congrArg (fun x => arrRank planes (Φ x)) h; rw [hv₀, hv₁, hr0, hr1] at this; omega
      have hv02 : v₀ ≠ v₂ := fun h => by have := congrArg (fun x => arrRank planes (Φ x)) h; rw [hv₀, hv₂, hr0, hr2] at this; omega
      have hv12 : v₁ ≠ v₂ := fun h => by have := congrArg (fun x => arrRank planes (Φ x)) h; rw [hv₁, hv₂, hr1, hr2] at this; omega
      let f : Finset (Fin K₀.n) := {v₀, v₁, v₂}
      have hf_card : f.card = 3 := by simp [f, hv01, hv02, hv12]
      have hf_img : f.image Φ = {τ₀, τ₁, τ₂} := by simp [f, hv₀, hv₁, hv₂]
      have hf_simp : K₀.isSimplexOf f := by
        obtain ⟨_, c_in, hc_in, h2in⟩ := (hActChar τ₂).mp h2a
        let F := (τ₀, τ₁, τ₂, c_in)
        have hF : F ∈ arrFlags planes R_box chambers_in :=
          (hFlagMem F).mpr ⟨((hActChar τ₀).mp h0a).1, ((hActChar τ₁).mp h1a).1,
            ((hActChar τ₂).mp h2a).1, hc_in, hr0, hr1, hr2, (hChIn_rk3 c_in hc_in).2,
            h01, h12, h2in⟩
        obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp (hFlagVertsImg F hF).2.2
        refine ⟨⟨v₀, by simp [f]⟩, t, ht, ?_⟩
        rw [ht_eq]
        intro u hu
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [flagVerts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, F]
        rcases hu with rfl | rfl | rfl
        · exact Or.inl hv₀
        · exact Or.inr (Or.inl hv₁)
        · exact Or.inr (Or.inr (Or.inl hv₂))
      have hLen1 : (K₀.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 := by
        rcases hTriCases f hf_card hf_simp with hLen2 | ⟨hLen1, _⟩
        · exfalso
          rw [hFlagCount f] at hLen2
          let flagSet := @Finset.filter _ (fun F => f.image Φ ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2})
            (Classical.decPred _) (arrFlags planes R_box chambers_in)
          change flagSet.card = 2 at hLen2
          obtain ⟨F₁, F₂, hF₁, hF₂, hFne⟩ : ∃ F₁ F₂, F₁ ∈ flagSet ∧ F₂ ∈ flagSet ∧ F₁ ≠ F₂ := by
            obtain ⟨F₁, F₂, hne, hEqPair⟩ := Finset.card_eq_two.mp hLen2
            exact ⟨F₁, F₂, hEqPair ▸ Finset.mem_insert_self _ _,
              hEqPair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne⟩
          obtain ⟨hF₁_fl, hSub₁⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF₁
          obtain ⟨hF₂_fl, hSub₂⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF₂
          rcases (hFlagMem F₁).mp hF₁_fl with ⟨_, _, _, hc₁_in, hr0_1, hr1_1, hr2_1, hr3_1, _, _, h23_1⟩
          rcases (hFlagMem F₂).mp hF₂_fl with ⟨_, _, _, hc₂_in, hr0_2, hr1_2, hr2_2, hr3_2, _, _, h23_2⟩
          rw [hf_img] at hSub₁ hSub₂
          have heq0_1 : τ₀ = F₁.1 := by
            have hm := hSub₁ (Finset.mem_insert_self τ₀ _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl <;> first | rfl | omega
          have heq1_1 : τ₁ = F₁.2.1 := by
            have hm := hSub₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self τ₁ _))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl <;> first | rfl | omega
          have heq2_1 : τ₂ = F₁.2.2.1 := by
            have hm := hSub₁ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self τ₂)))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl <;> first | rfl | omega
          have heq0_2 : τ₀ = F₂.1 := by
            have hm := hSub₂ (Finset.mem_insert_self τ₀ _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl <;> first | rfl | omega
          have heq1_2 : τ₁ = F₂.2.1 := by
            have hm := hSub₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self τ₁ _))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl <;> first | rfl | omega
          have heq2_2 : τ₂ = F₂.2.2.1 := by
            have hm := hSub₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self τ₂)))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl <;> first | rfl | omega
          have hc12_ne : F₁.2.2.2 ≠ F₂.2.2.2 := fun hcEq =>
            hFne (Prod.ext (heq0_1.symm.trans heq0_2)
              (Prod.ext (heq1_1.symm.trans heq1_2)
                (Prod.ext (heq2_1.symm.trans heq2_2) hcEq)))
          have hc1_ne_out : F₁.2.2.2 ≠ c_out := fun h =>
            Finset.disjoint_left.mp hChDisj hc₁_in (h ▸ hc_out)
          have hc2_ne_out : F₂.2.2.2 ≠ c_out := fun h =>
            Finset.disjoint_left.mp hChDisj hc₂_in (h ▸ hc_out)
          let C_all := @Finset.filter _ (fun τ₃ : ArrSign planes.length =>
            arrRank planes τ₃ = 3 ∧ arrSignLe τ₂ τ₃)
            (Classical.decPred _) (arrRealizable planes R_box)
          have hCallCard2 : C_all.card = 2 :=
            hD23 τ₂ ((hActChar τ₂).mp h2a).1 hr2 (hActBary τ₂ h2a).1
          have hSub3 : ({F₁.2.2.2, F₂.2.2.2, c_out} : Finset _) ⊆ C_all := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ?_
            rcases hx with rfl | rfl | rfl
            · exact ⟨(hChIn_rk3 _ hc₁_in).1, hr3_1, heq2_1 ▸ h23_1⟩
            · exact ⟨(hChIn_rk3 _ hc₂_in).1, hr3_2, heq2_2 ▸ h23_2⟩
            · exact ⟨(hChOut_rk3 _ hc_out).1, (hChOut_rk3 _ hc_out).2, h2out⟩
          have hCard3_sub : ({F₁.2.2.2, F₂.2.2.2, c_out} : Finset _).card = 3 := by
            simp [hc12_ne, hc1_ne_out, hc2_ne_out]
          have h3le2 : 3 ≤ 2 := by
            simpa only [hCard3_sub, hCallCard2] using Finset.card_le_card hSub3
          omega
        · exact hLen1
      refine ⟨f, ⟨hf_card, hLen1⟩, hf_img, ?_⟩
      intro f' hf'_card hf'_img
      have hf'_eq : f' = f := Finset.image_injective hΦ_inj (hf'_img.trans hf_img.symm)
      exact hf'_eq ▸ ⟨hf_card, hLen1⟩
    have hActBdryIff : ∀ σ ∈ arrActiveVerts planes R_box chambers_in, arrRank planes σ ≤ 2 →
        (arrBary planes R_box σ ∈ M₀ \ interior M₀ ↔ ∃ c_out ∈ chambers_out, arrSignLe σ c_out) := by
      intro σ hσ hrk
      obtain ⟨hσ_cube, hσ_M₀⟩ := hActBary σ hσ
      have hσ_real := ((hActChar σ).mp hσ).1
      constructor
      · intro hBdry
        have hInOut : arrBary planes R_box σ ∈ closedCube3 R_box \ interior M₀ :=
          ⟨hOpenSubClosed hσ_cube, hBdry.2⟩
        rw [hOut_eq] at hInOut
        rcases Set.mem_iUnion₂.mp hInOut with ⟨c_out, hc_out, hInFace⟩
        obtain ⟨hCube, hSign⟩ := (hVerts0 σ hσ_real).2.2.1
        rw [hClosedChar c_out (hChOut_rk3 c_out hc_out).1 _ hCube, hSign] at hInFace
        exact ⟨c_out, hc_out, hInFace⟩
      · rintro ⟨c_out, hc_out, hLe⟩
        refine ⟨hσ_M₀, fun hInt => ?_⟩
        have hc_box : c_out ∈ chambers_box := hChUnion ▸ Finset.mem_union_right chambers_in hc_out
        have hc_in : c_out ∈ chambers_in := (hSplitLocal σ hσ hrk).1 hInt c_out hc_box hLe
        exact Finset.disjoint_left.mp hChDisj hc_in hc_out
    have hChamberCross : ∀ σ ∈ arrActiveVerts planes R_box chambers_in, arrRank planes σ ≤ 2 →
        (∃ c_out ∈ chambers_out, arrSignLe σ c_out) →
        ∃ τ₂ ∈ arrActiveVerts planes R_box chambers_in,
          arrRank planes τ₂ = 2 ∧ arrSignLe σ τ₂ ∧ (∃ c_out ∈ chambers_out, arrSignLe τ₂ c_out) := by
      intro σ hσ hrk ⟨c_out, hc_out, hLe_out⟩
      obtain ⟨hσ_real, c_in, hc_in, hLe_in⟩ := (hActChar σ).mp hσ
      have hConnBox := (hBoxConn σ hσ_real hrk (hActBary σ hσ).1).2
      have hc_in_box : c_in ∈ chambers_box := hChUnion ▸ Finset.mem_union_left chambers_out hc_in
      have hc_out_box : c_out ∈ chambers_box := hChUnion ▸ Finset.mem_union_right chambers_in hc_out
      have hc_out_notin : c_out ∉ chambers_in := Finset.disjoint_right.mp hChDisj hc_out
      obtain ⟨a, b, ha_in, hb_notin, _, hb_box, τ₂, hτ₂_real, hrk2, hστ₂, hτ₂a, hτ₂b⟩ :=
        hCrossRTG (fun x => x ∈ chambers_in)
          (hConnBox c_in hc_in_box c_out hc_out_box hLe_in hLe_out) hc_in hc_out_notin
      change b ∈ chambers_box at hb_box
      rw [← hChUnion, Finset.mem_union] at hb_box
      have hb_out : b ∈ chambers_out := hb_box.resolve_left hb_notin
      exact ⟨τ₂, (hActChar τ₂).mpr ⟨hτ₂_real, a, ha_in, hτ₂a⟩, hrk2, hστ₂, b, hb_out, hτ₂b⟩
    have hUnpackBdryFace : ∀ f : Finset (Fin K₀.n), K₀.isBdryFace f →
        ∃ τ₀ ∈ arrActiveVerts planes R_box chambers_in,
        ∃ τ₁ ∈ arrActiveVerts planes R_box chambers_in,
        ∃ τ₂ ∈ arrActiveVerts planes R_box chambers_in,
          arrRank planes τ₀ = 0 ∧ arrRank planes τ₁ = 1 ∧ arrRank planes τ₂ = 2 ∧
          arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂ ∧
          f.image Φ = {τ₀, τ₁, τ₂} ∧
          (∃ c_in ∈ chambers_in, arrSignLe τ₂ c_in) ∧
          (∃ c_out ∈ chambers_out, arrSignLe τ₂ c_out) := by
      intro f ⟨hf3, hlen1⟩
      have hf_simp : K₀.isSimplexOf f := by
        obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
        cases hL : K₀.tets.filter (fun t => decide (f ⊆ tetFinset t)) with
        | nil => rw [hL] at hlen1; simp at hlen1
        | cons t _ =>
          have ht_mem : t ∈ K₀.tets.filter (fun t => decide (f ⊆ tetFinset t)) :=
            hL ▸ List.mem_cons_self
          rw [List.mem_filter, decide_eq_true_eq] at ht_mem
          exact ⟨⟨v₀, hv₀⟩, t, ht_mem.1, ht_mem.2⟩
      rcases hTriCases f hf3 hf_simp with hlen2 | ⟨_, hRest⟩
      · omega
      · exact hRest
    have hBdryCarrierEq : K₀.geomMap '' K₀.bdryCarrier = M₀ \ interior M₀ := by
      ext y
      constructor
      · rintro ⟨w, ⟨f, hf_bdry, hw_f⟩, rfl⟩
        obtain ⟨τ₀, h0a, τ₁, h1a, τ₂, h2a, hr0, hr1, hr2, h01, h12, hf_img,
          ⟨c_in, hc_in, h2in⟩, ⟨c_out, hc_out, h2out⟩⟩ := hUnpackBdryFace f hf_bdry
        have hy_τ₂ : K₀.geomMap w ∈ arrClosedFace planes R_box τ₂ := by
          rw [hFace2Tri τ₂ h2a hr2]
          exact ⟨f, hf_bdry.1, ⟨τ₀, h0a, τ₁, h1a, hr0, hr1, h01, h12, hf_img⟩,
            Set.mem_image_of_mem _ hw_f⟩
        have hτ₂_real := ((hActChar τ₂).mp h2a).1
        have hy_cin : K₀.geomMap w ∈ arrClosedFace planes R_box c_in :=
          ((hSubIff τ₂ hτ₂_real c_in (hChIn_rk3 c_in hc_in).1).mpr h2in) hy_τ₂
        have hy_cout : K₀.geomMap w ∈ arrClosedFace planes R_box c_out :=
          ((hSubIff τ₂ hτ₂_real c_out (hChOut_rk3 c_out hc_out).1).mpr h2out) hy_τ₂
        have hy_M₀ : K₀.geomMap w ∈ M₀ := by
          rw [hM₀_eq]; exact Set.mem_iUnion₂.mpr ⟨c_in, hc_in, hy_cin⟩
        have hy_out : K₀.geomMap w ∈ closedCube3 R_box \ interior M₀ := by
          rw [hOut_eq]; exact Set.mem_iUnion₂.mpr ⟨c_out, hc_out, hy_cout⟩
        exact ⟨hy_M₀, hy_out.2⟩
      · rintro ⟨hy_M₀, hy_notInt⟩
        rw [hM₀_eq] at hy_M₀
        rcases Set.mem_iUnion₂.mp hy_M₀ with ⟨c_in, hc_in, hy_cin⟩
        have hy_cube : y ∈ closedCube3 R_box := hOpenSubClosed (hChIn_cube c_in hc_in hy_cin)
        have hy_out : y ∈ closedCube3 R_box \ interior M₀ := ⟨hy_cube, hy_notInt⟩
        rw [hOut_eq] at hy_out
        rcases Set.mem_iUnion₂.mp hy_out with ⟨c_out, hc_out, hy_cout⟩
        let σ := arrPtSign planes y
        have hσ_real : σ ∈ arrRealizable planes R_box := (hPtSign y hy_cube).1
        have hσ_cin : arrSignLe σ c_in :=
          (hClosedChar c_in (hChIn_rk3 c_in hc_in).1 y hy_cube).mp hy_cin
        have hσ_cout : arrSignLe σ c_out :=
          (hClosedChar c_out (hChOut_rk3 c_out hc_out).1 y hy_cube).mp hy_cout
        have hσ_act : σ ∈ arrActiveVerts planes R_box chambers_in :=
          (hActChar σ).mpr ⟨hσ_real, c_in, hc_in, hσ_cin⟩
        have hrkσ_le2 : arrRank planes σ ≤ 2 := by
          have hle3 := (hRkProps σ hσ_real).1
          by_contra hgt2
          have hrk3 : arrRank planes σ = 3 := by omega
          have heq_in := hEqOfLeEqRk hσ_real (hChIn_rk3 c_in hc_in).1 hσ_cin
            (hrk3.trans (hChIn_rk3 c_in hc_in).2.symm)
          have heq_out := hEqOfLeEqRk hσ_real (hChOut_rk3 c_out hc_out).1 hσ_cout
            (hrk3.trans (hChOut_rk3 c_out hc_out).2.symm)
          exact Finset.disjoint_left.mp hChDisj (heq_in ▸ hc_in) (heq_out ▸ hc_out)
        obtain ⟨τ₂, h2a, hr2, hστ₂, h2out⟩ :=
          hChamberCross σ hσ_act hrkσ_le2 ⟨c_out, hc_out, hσ_cout⟩
        have hy_τ₂ : y ∈ arrClosedFace planes R_box τ₂ :=
          (hClosedChar τ₂ ((hActChar τ₂).mp h2a).1 y hy_cube).mpr hστ₂
        rw [hFace2Tri τ₂ h2a hr2] at hy_τ₂
        rcases hy_τ₂ with ⟨f, hf3, ⟨τ₀, h0a, τ₁, h1a, hr0, hr1, h01, h12, hf_img⟩, w, hw, rfl⟩
        obtain ⟨_, _, _, hAllBdry⟩ := hMakeBdryFace τ₀ τ₁ τ₂ h0a h1a h2a hr0 hr1 hr2 h01 h12 h2out
        exact ⟨w, ⟨f, hAllBdry f hf3 hf_img, hw⟩, rfl⟩
    have hBdryVertIff : ∀ v : Fin K₀.n,
        (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) ↔
          (arrRank planes (Φ v) ≤ 2 ∧ arrBary planes R_box (Φ v) ∈ M₀ \ interior M₀) := by
      intro v
      have hv_act : Φ v ∈ arrActiveVerts planes R_box chambers_in := (hPosEq v).1
      have hv_real : Φ v ∈ arrRealizable planes R_box := ((hActChar (Φ v)).mp hv_act).1
      constructor
      · rintro ⟨f, hf_bdry, hv_f⟩
        obtain ⟨τ₀, _, τ₁, _, τ₂, _, hr0, hr1, hr2, h01, h12, hf_img,
          _, ⟨c_out, hc_out, h2out⟩⟩ := hUnpackBdryFace f hf_bdry
        have hv_img : Φ v ∈ ({τ₀, τ₁, τ₂} : Finset _) := hf_img ▸ Finset.mem_image_of_mem Φ hv_f
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_img
        have hv_prop : arrRank planes (Φ v) ≤ 2 ∧ arrSignLe (Φ v) τ₂ := by
          rcases hv_img with h | h | h <;> rw [h]
          · exact ⟨by omega, hLe_trans _ _ _ h01 h12⟩
          · exact ⟨by omega, h12⟩
          · exact ⟨by omega, hLe_refl _⟩
        refine ⟨hv_prop.1, (hActBdryIff (Φ v) hv_act hv_prop.1).mpr
          ⟨c_out, hc_out, hLe_trans _ _ _ hv_prop.2 h2out⟩⟩
      · rintro ⟨hrk_le2, hBdry⟩
        obtain ⟨τ₂, h2a, hr2, hvτ₂, h2out⟩ :=
          hChamberCross (Φ v) hv_act hrk_le2 ((hActBdryIff (Φ v) hv_act hrk_le2).mp hBdry)
        obtain ⟨h2_real, c_in, hc_in, h2in⟩ := (hActChar τ₂).mp h2a
        rcases (show arrRank planes (Φ v) = 0 ∨ arrRank planes (Φ v) = 1 ∨
            arrRank planes (Φ v) = 2 by omega) with hr0 | hr1 | hr2_v
        · obtain ⟨τ₁, h1_real, h01, h12, hr1⟩ :=
            hFillBetween (Φ v) τ₂ hv_real h2_real hvτ₂ 1 (by omega) (by omega)
          have h1a : τ₁ ∈ arrActiveVerts planes R_box chambers_in :=
            (hActChar τ₁).mpr ⟨h1_real, c_in, hc_in, hLe_trans _ _ _ h12 h2in⟩
          obtain ⟨f, hf_bdry, hf_img, _⟩ :=
            hMakeBdryFace (Φ v) τ₁ τ₂ hv_act h1a h2a hr0 hr1 hr2 h01 h12 h2out
          have hv_in : Φ v ∈ f.image Φ := by rw [hf_img]; simp
          rcases Finset.mem_image.mp hv_in with ⟨w, hw, hw_eq⟩
          exact ⟨f, hf_bdry, hΦ_inj hw_eq ▸ hw⟩
        · obtain ⟨τ₀, h0_real, h01, hr0⟩ := hDownTo (Φ v) hv_real 0 (by omega)
          have h0a : τ₀ ∈ arrActiveVerts planes R_box chambers_in :=
            (hActChar τ₀).mpr ⟨h0_real, c_in, hc_in,
              hLe_trans _ _ _ h01 (hLe_trans _ _ _ hvτ₂ h2in)⟩
          obtain ⟨f, hf_bdry, hf_img, _⟩ :=
            hMakeBdryFace τ₀ (Φ v) τ₂ h0a hv_act h2a hr0 hr1 hr2 h01 hvτ₂ h2out
          have hv_in : Φ v ∈ f.image Φ := by rw [hf_img]; simp
          rcases Finset.mem_image.mp hv_in with ⟨w, hw, hw_eq⟩
          exact ⟨f, hf_bdry, hΦ_inj hw_eq ▸ hw⟩
        · have hv_eq_τ₂ : Φ v = τ₂ := hEqOfLeEqRk hv_real h2_real hvτ₂ (hr2_v.trans hr2.symm)
          obtain ⟨τ₁, h1_real, h12, hr1⟩ := hDownTo τ₂ h2_real 1 (by omega)
          obtain ⟨τ₀, h0_real, h01, hr0⟩ := hDownTo τ₁ h1_real 0 (by omega)
          have h1a : τ₁ ∈ arrActiveVerts planes R_box chambers_in :=
            (hActChar τ₁).mpr ⟨h1_real, c_in, hc_in, hLe_trans _ _ _ h12 h2in⟩
          have h0a : τ₀ ∈ arrActiveVerts planes R_box chambers_in :=
            (hActChar τ₀).mpr ⟨h0_real, c_in, hc_in,
              hLe_trans _ _ _ h01 (hLe_trans _ _ _ h12 h2in)⟩
          obtain ⟨f, hf_bdry, hf_img, _⟩ :=
            hMakeBdryFace τ₀ τ₁ τ₂ h0a h1a h2a hr0 hr1 hr2 h01 h12 h2out
          have hv_in : Φ v ∈ f.image Φ := by rw [hf_img, hv_eq_τ₂]; simp
          rcases Finset.mem_image.mp hv_in with ⟨w, hw, hw_eq⟩
          exact ⟨f, hf_bdry, hΦ_inj hw_eq ▸ hw⟩
    have hBdryEdgeIff : ∀ e : Finset (Fin K₀.n), ∀ u₁ u₂ : Fin K₀.n,
        e = {u₁, u₂} → K₀.isSimplexOf e → arrRank planes (Φ u₁) < arrRank planes (Φ u₂) →
        ((∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f) ↔
          (arrRank planes (Φ u₂) ≤ 2 ∧ arrBary planes R_box (Φ u₂) ∈ M₀ \ interior M₀)) := by
      intro e u₁ u₂ he_eq he_simp hRkLt
      have hu₁_e : u₁ ∈ e := he_eq ▸ Finset.mem_insert_self u₁ {u₂}
      have hu₂_e : u₂ ∈ e := he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
      constructor
      · rintro ⟨f, hf_bdry, he_sub⟩
        exact (hBdryVertIff u₂).mp ⟨f, hf_bdry, he_sub hu₂_e⟩
      · rintro ⟨hrk2_le2, hBdry2⟩
        obtain ⟨_, _, hChainLt⟩ := (hSimplexChar e).mp he_simp
        have hLe12_u : arrSignLe (Φ u₁) (Φ u₂) := (hChainLt u₁ hu₁_e u₂ hu₂_e hRkLt).1
        have hu₁_act := (hPosEq u₁).1
        have hu₂_act := (hPosEq u₂).1
        have hu₁_real := ((hActChar (Φ u₁)).mp hu₁_act).1
        have hu₂_real := ((hActChar (Φ u₂)).mp hu₂_act).1
        obtain ⟨τ₂, h2a, hr2, hu₂τ₂, h2out⟩ :=
          hChamberCross (Φ u₂) hu₂_act hrk2_le2 ((hActBdryIff (Φ u₂) hu₂_act hrk2_le2).mp hBdry2)
        obtain ⟨h2_real, c_in, hc_in, h2in⟩ := (hActChar τ₂).mp h2a
        have hCases : (arrRank planes (Φ u₁) = 0 ∧ arrRank planes (Φ u₂) = 1) ∨
            (arrRank planes (Φ u₁) = 0 ∧ arrRank planes (Φ u₂) = 2) ∨
            (arrRank planes (Φ u₁) = 1 ∧ arrRank planes (Φ u₂) = 2) := by omega
        rcases hCases with ⟨hr0, hr1⟩ | ⟨hr0, hr2_u⟩ | ⟨hr1, hr2_u⟩
        · obtain ⟨f, hf_bdry, hf_img, _⟩ :=
            hMakeBdryFace (Φ u₁) (Φ u₂) τ₂ hu₁_act hu₂_act h2a hr0 hr1 hr2 hLe12_u hu₂τ₂ h2out
          refine ⟨f, hf_bdry, ?_⟩
          rw [he_eq]
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          have hw_img : Φ w ∈ f.image Φ := by
            rw [hf_img]; rcases hw with rfl | rfl <;> simp
          rcases Finset.mem_image.mp hw_img with ⟨w', hw', hw'_eq⟩
          exact hΦ_inj hw'_eq ▸ hw'
        · have hu₂_eq : Φ u₂ = τ₂ := hEqOfLeEqRk hu₂_real h2_real hu₂τ₂ (hr2_u.trans hr2.symm)
          obtain ⟨τ₁, h1_real, h01, h12, hr1⟩ :=
            hFillBetween (Φ u₁) τ₂ hu₁_real h2_real (hu₂_eq ▸ hLe12_u) 1 (by omega) (by omega)
          have h1a : τ₁ ∈ arrActiveVerts planes R_box chambers_in :=
            (hActChar τ₁).mpr ⟨h1_real, c_in, hc_in, hLe_trans _ _ _ h12 h2in⟩
          obtain ⟨f, hf_bdry, hf_img, _⟩ :=
            hMakeBdryFace (Φ u₁) τ₁ τ₂ hu₁_act h1a h2a hr0 hr1 hr2 h01 h12 h2out
          refine ⟨f, hf_bdry, ?_⟩
          rw [he_eq]
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          have hw_img : Φ w ∈ f.image Φ := by
            rw [hf_img]; rcases hw with rfl | rfl
            · simp
            · simp [hu₂_eq]
          rcases Finset.mem_image.mp hw_img with ⟨w', hw', hw'_eq⟩
          exact hΦ_inj hw'_eq ▸ hw'
        · have hu₂_eq : Φ u₂ = τ₂ := hEqOfLeEqRk hu₂_real h2_real hu₂τ₂ (hr2_u.trans hr2.symm)
          obtain ⟨τ₀, h0_real, h01, hr0⟩ := hDownTo (Φ u₁) hu₁_real 0 (by omega)
          have h0a : τ₀ ∈ arrActiveVerts planes R_box chambers_in :=
            (hActChar τ₀).mpr ⟨h0_real, c_in, hc_in,
              hLe_trans _ _ _ h01 (hLe_trans _ _ _ (hu₂_eq ▸ hLe12_u) h2in)⟩
          obtain ⟨f, hf_bdry, hf_img, _⟩ :=
            hMakeBdryFace τ₀ (Φ u₁) τ₂ h0a hu₁_act h2a hr0 hr1 hr2 h01 (hu₂_eq ▸ hLe12_u) h2out
          refine ⟨f, hf_bdry, ?_⟩
          rw [he_eq]
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          have hw_img : Φ w ∈ f.image Φ := by
            rw [hf_img]; rcases hw with rfl | rfl
            · simp
            · simp [hu₂_eq]
          rcases Finset.mem_image.mp hw_img with ⟨w', hw', hw'_eq⟩
          exact hΦ_inj hw'_eq ▸ hw'
    exact ⟨hActBary, hFlagCount, hSimplexChar, hClause6, hBdryCarrierEq, hBdryVertIff, hBdryEdgeIff⟩
  
  
  
  have hLinksPos :
      let K₀ := arrBuildCombMan3 planes R_box chambers_in
      (∀ e : Finset (Fin K₀.n), e.card = 2 → K₀.isSimplexOf e →
        let lkEdges := (K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
      (∀ v : Fin K₀.n, 1 ≤ arrRank planes (arrVertOf planes R_box chambers_in v) →
        let lkTris := (K₀.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
        let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
        IsSimpleGraphConn lkVerts lkTris ∧
        ((∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2)) := by
    clear hEulerLe1 hGrid
    rcases hGraph with ⟨hG1, hG2, hG3, _hG4⟩
    rcases hSpec2 with ⟨hLe_refl, hLe_trans, _hLe_anti, _, _, _,
      hRkProps, hRankMono, _, hVerts0, _, _, hUpCube, _, _, hBetween,
      hD01, hD02, hD13, hD23, hCombBundle⟩
    rcases hSpec3 with ⟨hPoly3, hPoly2, _hCent0⟩
    let chambers_box := @Finset.filter _ (fun τ : ArrSign planes.length => arrRank planes τ = 3)
      (Classical.decPred _) (arrRealizable planes R_box)
    rcases hSpec4 with ⟨hChIn_ne, hChDisj, hChUnion, _, _, _, hBoxConn, hSplitLocal⟩
    change chambers_in ∪ chambers_out = chambers_box at hChUnion
    rcases hBdrySpec with ⟨hActBary, _hFlagCount, hSimplexChar, _hClause6, _hBdryCarr,
      hBdryVertIff, hBdryEdgeIff⟩
    have hBoxMem : ∀ τ : ArrSign planes.length,
        τ ∈ chambers_box ↔ (τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3) :=
      fun _ => @Finset.mem_filter _ _ (Classical.decPred _) _ _
    have hChIn_rk3 : ∀ τ ∈ chambers_in, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 :=
      fun τ hτ => (hBoxMem τ).mp (hChUnion ▸ Finset.mem_union_left chambers_out hτ)
    have hChOut_rk3 : ∀ τ ∈ chambers_out, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 :=
      fun τ hτ => (hBoxMem τ).mp (hChUnion ▸ Finset.mem_union_right chambers_in hτ)
    let K₀ := arrBuildCombMan3 planes R_box chambers_in
    let Φ := arrVertOf planes R_box chambers_in
    obtain ⟨hActChar, hΦ_inj, hΦ_img, hPosEq, _, hTetsNodup, _, _, _, _, _, _, hTetFlags, _⟩ :=
      hCombBundle chambers_in hChIn_ne hChIn_rk3
    have hEqOfLeEqRk : ∀ {σ τ : ArrSign planes.length},
        σ ∈ arrRealizable planes R_box → τ ∈ arrRealizable planes R_box →
        arrSignLe σ τ → arrRank planes σ = arrRank planes τ → σ = τ := by
      intro σ τ hσ hτ hLe hRk
      by_contra hne
      have hlt := hRankMono σ hσ τ hτ ⟨hLe, hne⟩
      omega
    have hActPre : ∀ σ ∈ arrActiveVerts planes R_box chambers_in, ∃ v : Fin K₀.n, Φ v = σ := by
      intro σ hσ
      rw [← hΦ_img, Finset.mem_image] at hσ
      rcases hσ with ⟨v, _, rfl⟩
      exact ⟨v, rfl⟩
    have hFlagMem : ∀ F, F ∈ arrFlags planes R_box chambers_in ↔
        IsArrFlag4 planes R_box chambers_in F := by
      intro F; simp [arrFlags]
    have hFillBetween : ∀ (α τ : ArrSign planes.length),
        α ∈ arrRealizable planes R_box → τ ∈ arrRealizable planes R_box →
        arrSignLe α τ → ∀ r : ℕ, arrRank planes α ≤ r → r ≤ arrRank planes τ →
        ∃ σ ∈ arrRealizable planes R_box,
          arrSignLe α σ ∧ arrSignLe σ τ ∧ arrRank planes σ = r := by
      intro α τ hα hτ hLe r hr_lo hr_hi
      have hτ_le3 : arrRank planes τ ≤ 3 := (hRkProps τ hτ).1
      by_cases hEqLo : r = arrRank planes α
      · exact ⟨α, hα, hLe_refl α, hLe, hEqLo.symm⟩
      · by_cases hEqHi : r = arrRank planes τ
        · exact ⟨τ, hτ, hLe, hLe_refl τ, hEqHi.symm⟩
        · have hlt_lo : arrRank planes α < r := by omega
          have hlt_hi : r < arrRank planes τ := by omega
          have hατ_lt : arrSignLt α τ := ⟨hLe, fun h => by rw [h] at hlt_lo; omega⟩
          by_cases hStep1 : r + 1 = arrRank planes τ
          · obtain ⟨σ, hσ_real, hασ, hστ, hrkσ⟩ := hBetween α hα τ hτ hατ_lt (by omega)
            exact ⟨σ, hσ_real, hασ, hστ.1, by omega⟩
          · have hrkα0 : arrRank planes α = 0 := by omega
            obtain ⟨τ₂, hτ₂_real, hατ₂, hτ₂τ, hrkτ₂⟩ := hBetween α hα τ hτ hατ_lt (by omega)
            have hατ₂_lt : arrSignLt α τ₂ := ⟨hατ₂, fun h => by rw [← h, hrkα0] at hrkτ₂; omega⟩
            obtain ⟨σ, hσ_real, hασ, hστ₂, hrkσ⟩ := hBetween α hα τ₂ hτ₂_real hατ₂_lt (by omega)
            exact ⟨σ, hσ_real, hασ, hLe_trans _ _ _ hστ₂.1 hτ₂τ.1, by omega⟩
    have hDownTo : ∀ (τ : ArrSign planes.length),
        τ ∈ arrRealizable planes R_box → ∀ r : ℕ, r ≤ arrRank planes τ →
        ∃ σ ∈ arrRealizable planes R_box, arrSignLe σ τ ∧ arrRank planes σ = r := by
      intro τ hτ r hr
      obtain ⟨ν, hν⟩ := (hVerts0 τ hτ).1
      obtain ⟨hν_real, hrkν, hντ⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν
      obtain ⟨σ, hσ_real, _, hστ, hrkσ⟩ := hFillBetween ν τ hν_real hτ hντ r (by omega) hr
      exact ⟨σ, hσ_real, hστ, hrkσ⟩
    have hLkNodup : ∀ s₀ : Finset (Fin K₀.n),
        ((K₀.tets.filter (fun t => decide (s₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ s₀)).Nodup := by
      intro s₀
      have hEq : (K₀.tets.filter (fun t => decide (s₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ s₀) =
          ((K₀.tets.map tetFinset).filter (fun T => decide (s₀ ⊆ T))).map (fun T => T \ s₀) := by
        rw [List.filter_map, List.map_map]
        rfl
      rw [hEq]
      refine List.Nodup.map_on ?_ (hTetsNodup.filter _)
      intro T₁ hT₁ T₂ hT₂ hSdiffEq
      rw [List.mem_filter, decide_eq_true_eq] at hT₁ hT₂
      calc T₁ = (T₁ \ s₀) ∪ s₀ := (Finset.sdiff_union_of_subset hT₁.2).symm
        _ = (T₂ \ s₀) ∪ s₀ := by rw [hSdiffEq]
        _ = T₂ := Finset.sdiff_union_of_subset hT₂.2
    have hLkMem : ∀ (s₀ q : Finset (Fin K₀.n)),
        q ∈ (K₀.tets.filter (fun t => decide (s₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ s₀) ↔
          (Disjoint q s₀ ∧ q.card + s₀.card = 4 ∧
            ∃ F ∈ arrFlags planes R_box chambers_in,
              (q ∪ s₀).image Φ = {F.1, F.2.1, F.2.2.1, F.2.2.2}) := by
      intro s₀ q
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨t, ⟨ht, hs₀_sub⟩, rfl⟩
        have hDisj : Disjoint (tetFinset t \ s₀) s₀ :=
          Finset.disjoint_left.mpr fun _ hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 hx2
        have hUnion : (tetFinset t \ s₀) ∪ s₀ = tetFinset t := Finset.sdiff_union_of_subset hs₀_sub
        obtain ⟨hCard4, F, hF, hImg⟩ := (hTetFlags (tetFinset t)).mp (List.mem_map_of_mem ht)
        refine ⟨hDisj, ?_, F, hF, ?_⟩
        · rw [← Finset.card_union_of_disjoint hDisj, hUnion, hCard4]
        · change Finset.image Φ ((tetFinset t \ s₀) ∪ s₀) = _
          rw [hUnion]
          exact hImg
      · rintro ⟨hDisj, hCardSum, F, hF, hImg⟩
        have hCard4 : (q ∪ s₀).card = 4 := (Finset.card_union_of_disjoint hDisj).trans hCardSum
        obtain ⟨t, ht, hTetEq⟩ := List.mem_map.mp ((hTetFlags (q ∪ s₀)).mpr ⟨hCard4, F, hF, hImg⟩)
        refine ⟨t, ⟨ht, hTetEq ▸ Finset.subset_union_right⟩, ?_⟩
        rw [hTetEq]
        exact Finset.union_sdiff_cancel_right hDisj
    have hMemByRk : ∀ {σ : ArrSign planes.length} {F},
        F ∈ arrFlags planes R_box chambers_in →
        ((arrRank planes σ = 0 → (σ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ σ = F.1)) ∧
         (arrRank planes σ = 1 → (σ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ σ = F.2.1)) ∧
         (arrRank planes σ = 2 → (σ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ σ = F.2.2.1)) ∧
         (arrRank planes σ = 3 → (σ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ σ = F.2.2.2))) := by
      intro σ F hF
      rcases (hFlagMem F).mp hF with ⟨_, _, _, _, hr0, hr1, hr2, hr3, _, _, _⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hrk <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] <;>
        (constructor;
         · rintro (rfl | rfl | rfl | rfl) <;> first | rfl | omega
         · rintro rfl; simp)
    have hMapRTG : ∀ {α : Type} {r₁ r₂ : α → α → Prop} {x y : α},
        Relation.ReflTransGen r₁ x y → (∀ a b, r₁ a b → r₂ a b) →
        Relation.ReflTransGen r₂ x y := by
      intro α r₁ r₂ x y h hr
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih => exact Relation.ReflTransGen.tail ih (hr _ _ hs)
    have hFourSets : ∀ {α : Type} [DecidableEq α] (a b c d : α),
        (({a, b} : Finset α) ∪ {c, d} = {a, b, c, d}) ∧
        (({a, c} : Finset α) ∪ {b, d} = {a, b, c, d}) ∧
        (({a, d} : Finset α) ∪ {b, c} = {a, b, c, d}) ∧
        (({b, c} : Finset α) ∪ {a, d} = {a, b, c, d}) ∧
        (({b, d} : Finset α) ∪ {a, c} = {a, b, c, d}) ∧
        (({c, d} : Finset α) ∪ {a, b} = {a, b, c, d}) ∧
        (insert b {a, c, d} = ({a, b, c, d} : Finset α)) ∧
        (insert c {d, a, b} = ({a, b, c, d} : Finset α)) ∧
        (insert c {a, b, d} = ({a, b, c, d} : Finset α)) ∧
        (insert d {a, b, c} = ({a, b, c, d} : Finset α)) := by
      intro α _ a b c d
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto)
    have hFourCompl : ∀ {α : Type} [DecidableEq α] {S P Q : Finset α},
        Disjoint S P → Disjoint P Q → S ∪ P = Q ∪ P → S = Q := by
      intro α _ S P Q hSP hPQ hEq
      ext x
      constructor
      · intro hxS
        have hxU : x ∈ Q ∪ P := hEq ▸ Finset.mem_union_left P hxS
        rcases Finset.mem_union.mp hxU with hxQ | hxP
        · exact hxQ
        · exact absurd hxP (Finset.disjoint_left.mp hSP hxS)
      · intro hxQ
        have hxU : x ∈ S ∪ P := hEq.symm ▸ Finset.mem_union_left P hxQ
        rcases Finset.mem_union.mp hxU with hxS | hxP
        · exact hxS
        · exact absurd hxP (Finset.disjoint_right.mp hPQ hxQ)
    have hFlagDisj : ∀ {F}, F ∈ arrFlags planes R_box chambers_in →
        Disjoint ({F.2.2.1, F.2.2.2} : Finset _) {F.1, F.2.1} ∧
        Disjoint ({F.1, F.2.1} : Finset _) {F.2.2.1, F.2.2.2} ∧
        Disjoint ({F.2.1, F.2.2.2} : Finset _) {F.1, F.2.2.1} ∧
        Disjoint ({F.2.1, F.2.2.1} : Finset _) {F.1, F.2.2.2} ∧
        Disjoint ({F.1, F.2.2.1} : Finset _) {F.2.1, F.2.2.2} ∧
        Disjoint ({F.1, F.2.2.2} : Finset _) {F.2.1, F.2.2.1} := by
      intro F hF
      rcases (hFlagMem F).mp hF with ⟨_, _, _, _, hr0, hr1, hr2, hr3, _, _, _⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [Finset.disjoint_left]; intro x hx1 hx2;
         simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2;
         rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
           (have := congrArg (arrRank planes) h; omega))
    have hSubTriple : ∀ {α : Type} [DecidableEq α] (a b c : α),
        (({a, b} : Finset α) ⊆ {a, b, c}) ∧
        (({b, c} : Finset α) ⊆ {a, b, c}) ∧
        (({a, c} : Finset α) ⊆ {a, b, c}) := by
      intro α _ a b c
      refine ⟨?_, ?_, ?_⟩ <;>
        (intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
    have hRank2Chambers : ∀ (τ₂ : ArrSign planes.length),
        τ₂ ∈ arrActiveVerts planes R_box chambers_in → arrRank planes τ₂ = 2 →
        let B := @Finset.filter _ (fun u : Fin K₀.n => Φ u ∈ chambers_in ∧ arrSignLe τ₂ (Φ u))
          (Classical.decPred _) Finset.univ
        (arrBary planes R_box τ₂ ∈ M₀ \ interior M₀ → B.card = 1) ∧
        (arrBary planes R_box τ₂ ∉ M₀ \ interior M₀ → B.card = 2) := by
      intro τ₂ h2a hr2
      dsimp only
      let B := @Finset.filter _ (fun u : Fin K₀.n => Φ u ∈ chambers_in ∧ arrSignLe τ₂ (Φ u))
        (Classical.decPred _) Finset.univ
      let C_all := @Finset.filter _ (fun τ₃ : ArrSign planes.length =>
        arrRank planes τ₃ = 3 ∧ arrSignLe τ₂ τ₃)
        (Classical.decPred _) (arrRealizable planes R_box)
      let C_in := chambers_in.filter (fun τ₃ =>
        @decide (arrSignLe τ₂ τ₃) (Classical.propDecidable _))
      let C_out := chambers_out.filter (fun τ₃ =>
        @decide (arrSignLe τ₂ τ₃) (Classical.propDecidable _))
      have h2_real := ((hActChar τ₂).mp h2a).1
      obtain ⟨h2_cube, h2_M₀⟩ := hActBary τ₂ h2a
      have hCallCard : C_all.card = 2 := hD23 τ₂ h2_real hr2 h2_cube
      have hCallEq : C_all = C_in ∪ C_out := by
        ext τ₃
        simp only [C_all, C_in, C_out, @Finset.mem_filter _ _ (Classical.decPred _),
          Finset.mem_union, Finset.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)]
        constructor
        · rintro ⟨hreal, hrk3, hLe⟩
          have hbox : τ₃ ∈ chambers_box := (hBoxMem τ₃).mpr ⟨hreal, hrk3⟩
          rw [← hChUnion, Finset.mem_union] at hbox
          rcases hbox with hin | hout
          · exact Or.inl ⟨hin, hLe⟩
          · exact Or.inr ⟨hout, hLe⟩
        · rintro (⟨hin, hLe⟩ | ⟨hout, hLe⟩)
          · exact ⟨(hChIn_rk3 τ₃ hin).1, (hChIn_rk3 τ₃ hin).2, hLe⟩
          · exact ⟨(hChOut_rk3 τ₃ hout).1, (hChOut_rk3 τ₃ hout).2, hLe⟩
      have hDisjInOut : Disjoint C_in C_out :=
        hChDisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hSum2 : C_in.card + C_out.card = 2 := by
        rw [← Finset.card_union_of_disjoint hDisjInOut, ← hCallEq, hCallCard]
      obtain ⟨_, c₀_in, hc₀_in, hc₀_le⟩ := (hActChar τ₂).mp h2a
      have hCin_ge1 : 1 ≤ C_in.card := Finset.card_pos.mpr
        ⟨c₀_in, Finset.mem_filter.mpr ⟨hc₀_in, @decide_eq_true _ (Classical.propDecidable _) hc₀_le⟩⟩
      have hB_img : B.image Φ = C_in := by
        ext c
        simp only [B, C_in, Finset.mem_image, @Finset.mem_filter _ _ (Classical.decPred _),
          Finset.mem_filter, Finset.mem_univ, true_and,
          @decide_eq_true_eq _ (Classical.propDecidable _)]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · rintro ⟨hc_in, hLe⟩
          have hc_act : c ∈ arrActiveVerts planes R_box chambers_in :=
            (hActChar c).mpr ⟨(hChIn_rk3 c hc_in).1, c, hc_in, hLe_refl c⟩
          obtain ⟨u, rfl⟩ := hActPre c hc_act
          exact ⟨u, ⟨hc_in, hLe⟩, rfl⟩
      have hB_card : B.card = C_in.card := by
        rw [← Finset.card_image_of_injective B hΦ_inj, hB_img]
      refine ⟨?_, ?_⟩
      · intro hBdry
        obtain ⟨_, ⟨c_out, hc_out, hLe_out⟩, _⟩ := (hSplitLocal τ₂ h2a (by omega)).2 hBdry
        have hCout_ge1 : 1 ≤ C_out.card := Finset.card_pos.mpr
          ⟨c_out, Finset.mem_filter.mpr ⟨hc_out, @decide_eq_true _ (Classical.propDecidable _) hLe_out⟩⟩
        change B.card = 1
        omega
      · intro hNotBdry
        have hInt : arrBary planes R_box τ₂ ∈ interior M₀ := by
          by_contra hni; exact hNotBdry ⟨h2_M₀, hni⟩
        have hCout_empty : C_out = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          rw [Finset.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)] at hc
          have hc_box : c ∈ chambers_box := hChUnion ▸ Finset.mem_union_right chambers_in hc.1
          have hc_in : c ∈ chambers_in := (hSplitLocal τ₂ h2a (by omega)).1 hInt c hc_box hc.2
          exact Finset.disjoint_left.mp hChDisj hc_in hc.1
        have hCout0 : C_out.card = 0 := by rw [hCout_empty]; simp
        change B.card = 2
        omega
    have hTwoLinkIff : ∀ {u₁ u₂ : Fin K₀.n} (hNe : u₁ ≠ u₂) (s : Finset (Fin K₀.n)),
        s ∈ (K₀.tets.filter (fun t => decide (({u₁, u₂} : Finset (Fin K₀.n)) ⊆ tetFinset t))).map
            (fun t => tetFinset t \ {u₁, u₂}) ↔
          (s.card = 2 ∧ Disjoint (s.image Φ) {Φ u₁, Φ u₂} ∧
            ∃ F ∈ arrFlags planes R_box chambers_in,
              s.image Φ ∪ {Φ u₁, Φ u₂} = {F.1, F.2.1, F.2.2.1, F.2.2.2}) := by
      intro u₁ u₂ hNe s
      rw [hLkMem {u₁, u₂} s]
      have he2 : ({u₁, u₂} : Finset (Fin K₀.n)).card = 2 := Finset.card_pair hNe
      constructor
      · rintro ⟨hDisj, hCardSum, F, hF, hImg⟩
        refine ⟨by omega, ?_, F, hF, ?_⟩
        · rw [Finset.disjoint_left]
          intro x hx_s hx_e
          rcases Finset.mem_image.mp hx_s with ⟨w, hw, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_e
          rcases hx_e with h1 | h2
          · exact Finset.disjoint_left.mp hDisj hw (hΦ_inj h1 ▸ Finset.mem_insert_self _ _)
          · exact Finset.disjoint_left.mp hDisj hw
              (hΦ_inj h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · rw [← hImg, Finset.image_union, Finset.image_insert, Finset.image_singleton]
      · rintro ⟨hs2, hDisjImg, F, hF, hImgUnion⟩
        have hDisj : Disjoint s {u₁, u₂} := by
          rw [Finset.disjoint_left]
          intro w hw_s hw_e
          apply Finset.disjoint_left.mp hDisjImg (Finset.mem_image_of_mem Φ hw_s)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_e ⊢
          rcases hw_e with rfl | rfl <;> simp
        refine ⟨hDisj, by omega, F, hF, ?_⟩
        rw [Finset.image_union, Finset.image_insert, Finset.image_singleton]
        exact hImgUnion
    have hLink23 : ∀ (u₂ u₃ : Fin K₀.n),
        arrRank planes (Φ u₂) = 2 → arrRank planes (Φ u₃) = 3 → arrSignLe (Φ u₂) (Φ u₃) →
        let e : Finset (Fin K₀.n) := {u₂, u₃}
        let lkEdges := (K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        let U := arrVerts0 planes R_box (Φ u₂)
        lkEdges.Nodup ∧
        U.Nonempty ∧
        lkVerts.card = 2 * U.card ∧
        lkEdges.length = 2 * U.card ∧
        IsSimpleGraphConn lkVerts lkEdges ∧
        (∀ v ∈ lkVerts, (lkEdges.filter (fun s => decide (v ∈ s))).length = 2) ∧
        (∀ s : Finset (Fin K₀.n), s ∈ lkEdges ↔
          (s.card = 2 ∧ ∃ τ₀ ∈ arrVerts0 planes R_box (Φ u₂),
            ∃ τ₁ ∈ arrRealizable planes R_box,
              arrRank planes τ₁ = 1 ∧ arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ (Φ u₂) ∧
              s.image Φ = {τ₀, τ₁})) := by
      intro u₂ u₃ hr2 hr3 hLe23
      dsimp only
      have hu₂_ne_u₃ : u₂ ≠ u₃ := fun h => by have := congrArg (fun x => arrRank planes (Φ x)) h; omega
      have hu₂_real := ((hActChar (Φ u₂)).mp (hPosEq u₂).1).1
      have hu₃_in : Φ u₃ ∈ chambers_in := by
        obtain ⟨_, c₃, hc₃_in, hLe⟩ := (hActChar (Φ u₃)).mp (hPosEq u₃).1
        exact hEqOfLeEqRk ((hActChar (Φ u₃)).mp (hPosEq u₃).1).1
          (hChIn_rk3 c₃ hc₃_in).1 hLe (hr3.trans (hChIn_rk3 c₃ hc₃_in).2.symm) ▸ hc₃_in
      let e : Finset (Fin K₀.n) := {u₂, u₃}
      let lkEdges := (K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
      let U := arrVerts0 planes R_box (Φ u₂)
      let W := @Finset.filter _ (fun τ₁ : ArrSign planes.length =>
        arrRank planes τ₁ = 1 ∧ arrSignLe τ₁ (Φ u₂))
        (Classical.decPred _) (arrRealizable planes R_box)
      let pairs := (U ×ˢ W).filter (fun p => @decide (arrSignLe p.1 p.2) (Classical.propDecidable _))
      have hDisjUW : Disjoint U W := by
        rw [Finset.disjoint_left]
        intro x hxU hxW
        have h0 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hxU).2.1
        have h1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hxW).2.1
        omega
      have hUne : U.Nonempty := (hVerts0 (Φ u₂) hu₂_real).1
      have hSubUW : ∀ p ∈ pairs, p.1 ∈ U ∧ p.2 ∈ W :=
        fun _ hp => Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hDegU : ∀ u ∈ U, (W.filter (fun w => (u, w) ∈ pairs)).card = 2 := by
        intro u hu
        obtain ⟨hu_real, hr0, hu_le⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu
        rw [← hD02 u hu_real (Φ u₂) hu₂_real hr0 hr2 hu_le]
        congr 1
        ext w
        simp only [W, pairs, Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _),
          Finset.mem_product, @decide_eq_true_eq _ (Classical.propDecidable _)]
        exact ⟨fun ⟨⟨hw_r, hr1, hw_le⟩, _, huw⟩ => ⟨hw_r, hr1, huw, hw_le⟩,
          fun ⟨hw_r, hr1, huw, hw_le⟩ => ⟨⟨hw_r, hr1, hw_le⟩, ⟨hu, ⟨hw_r, hr1, hw_le⟩⟩, huw⟩⟩
      have hDegW : ∀ w ∈ W, (U.filter (fun u => (u, w) ∈ pairs)).card = 2 := by
        intro w hw
        obtain ⟨hw_real, hr1, hw_le⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw
        rw [← hD01 w hw_real hr1]
        congr 1
        ext u
        constructor
        · intro hu
          obtain ⟨huU, huw_p⟩ := Finset.mem_filter.mp hu
          obtain ⟨hu_r, hr0, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp huU
          have huw := (Finset.mem_filter.mp huw_p).2
          rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at huw
          exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hu_r, hr0, huw⟩
        · intro hu
          obtain ⟨hu_r, hr0, huw⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu
          have huU : u ∈ U := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨hu_r, hr0, hLe_trans _ _ _ huw hw_le⟩
          exact Finset.mem_filter.mpr ⟨huU, Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨huU, hw⟩,
             @decide_eq_true _ (Classical.propDecidable _) huw⟩⟩
      have hConnU : ∀ a₁ ∈ U, ∀ a₂ ∈ U,
          Relation.ReflTransGen (fun a b =>
            a ∈ U ∧ b ∈ U ∧ ∃ w ∈ W, (a, w) ∈ pairs ∧ (b, w) ∈ pairs) a₁ a₂ := by
        intro a₁ ha₁ a₂ ha₂
        refine hMapRTG ((hPoly2 (Φ u₂) hu₂_real hr2).2 a₁ ha₁ a₂ ha₂) ?_
        rintro a b ⟨ha, hb, w, hwW, haw, hbw⟩
        exact ⟨ha, hb, w, hwW,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hwW⟩,
            @decide_eq_true _ (Classical.propDecidable _) haw⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, hwW⟩,
            @decide_eq_true _ (Classical.propDecidable _) hbw⟩⟩
      have hImgUW : ∀ x ∈ U ∪ W, x ∈ Finset.univ.image Φ := by
        intro x hx
        rw [ hΦ_img, hActChar ]
        rcases Finset.mem_union.mp hx with hxU | hxW
        · obtain ⟨hx_r, _, hx_le⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hxU
          exact ⟨hx_r, Φ u₃, hu₃_in, hLe_trans _ _ _ hx_le hLe23⟩
        · obtain ⟨hx_r, _, hx_le⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hxW
          exact ⟨hx_r, Φ u₃, hu₃_in, hLe_trans _ _ _ hx_le hLe23⟩
      have hEdgesChar : ∀ s : Finset (Fin K₀.n), s ∈ lkEdges ↔
          (s.card = 2 ∧ ∃ p ∈ pairs, s.image Φ = {p.1, p.2}) := by
        intro s
        rw [hTwoLinkIff hu₂_ne_u₃ s]
        constructor
        · rintro ⟨hs2, hDisjImg, F, hF, hUnionEq⟩
          have hSubF : ({Φ u₂, Φ u₃} : Finset _) ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2} :=
            hUnionEq ▸ Finset.subset_union_right
          have heq2 : Φ u₂ = F.2.2.1 :=
            ((hMemByRk hF).2.2.1 hr2).mp (hSubF (Finset.mem_insert_self _ _))
          have heq3 : Φ u₃ = F.2.2.2 :=
            ((hMemByRk hF).2.2.2 hr3).mp (hSubF (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          rcases (hFlagMem F).mp hF with ⟨h0r, h1r, _, _, hrF0, hrF1, _, _, h01, h12, _⟩
          have hF1_U : F.1 ∈ U := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨h0r, hrF0, heq2 ▸ hLe_trans _ _ _ h01 h12⟩
          have hF21_W : F.2.1 ∈ W := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨h1r, hrF1, heq2 ▸ h12⟩
          have hp_mem : (F.1, F.2.1) ∈ pairs := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hF1_U, hF21_W⟩,
             @decide_eq_true _ (Classical.propDecidable _) h01⟩
          refine ⟨hs2, (F.1, F.2.1), hp_mem, hFourCompl hDisjImg ?_ ?_⟩
          · rw [heq2, heq3]; exact (hFlagDisj hF).1
          · rw [hUnionEq, heq2, heq3]
            exact ((hFourSets F.1 F.2.1 F.2.2.1 F.2.2.2).1).symm
        · rintro ⟨hs2, ⟨τ₀, τ₁⟩, hp, hImgS⟩
          obtain ⟨hp_prod, h01⟩ := Finset.mem_filter.mp hp
          obtain ⟨h0U, h1W⟩ := Finset.mem_product.mp hp_prod
          dsimp only at h0U h1W h01
          rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at h01
          obtain ⟨h0r, hr0, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h0U
          obtain ⟨h1r, hr1, h12⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h1W
          let F := (τ₀, τ₁, Φ u₂, Φ u₃)
          have hF : F ∈ arrFlags planes R_box chambers_in := (hFlagMem F).mpr
            ⟨h0r, h1r, hu₂_real, hu₃_in, hr0, hr1, hr2, hr3, h01, h12, hLe23⟩
          refine ⟨hs2, ?_, F, hF, ?_⟩
          · rw [hImgS, Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
            · rw [h, hr2] at hr0; omega
            · rw [h, hr3] at hr0; omega
            · rw [h, hr2] at hr1; omega
            · rw [h, hr3] at hr1; omega
          · rw [hImgS]
            exact (hFourSets τ₀ τ₁ (Φ u₂) (Φ u₃)).1
      have hNodup := hLkNodup e
      obtain ⟨⟨_, hCycle⟩, _⟩ := hG2 U W pairs hDisjUW hUne hSubUW hDegU hDegW hConnU
      obtain ⟨hVC, hEL, hConn, hDeg2⟩ := hCycle Φ lkEdges hΦ_inj hImgUW hNodup hEdgesChar
      refine ⟨hNodup, hUne, hVC, hEL, hConn, hDeg2, ?_⟩
      intro s
      rw [hEdgesChar]
      simp only [pairs, W, Finset.mem_filter, Finset.mem_product, Prod.exists,
        @Finset.mem_filter _ _ (Classical.decPred _),
        @decide_eq_true_eq _ (Classical.propDecidable _)]
      constructor
      · rintro ⟨hs2, τ₀, τ₁, ⟨⟨h0U, h1r, hr1, h12⟩, h01⟩, hImg⟩
        exact ⟨hs2, τ₀, h0U, τ₁, h1r, hr1, h01, h12, hImg⟩
      · rintro ⟨hs2, τ₀, h0U, τ₁, h1r, hr1, h01, h12, hImg⟩
        exact ⟨hs2, τ₀, τ₁, ⟨⟨h0U, h1r, hr1, h12⟩, h01⟩, hImg⟩
    have hLink01 : ∀ (u₀ u₁ : Fin K₀.n),
        arrRank planes (Φ u₀) = 0 → arrRank planes (Φ u₁) = 1 → arrSignLe (Φ u₀) (Φ u₁) →
        let e : Finset (Fin K₀.n) := {u₀, u₁}
        let lkEdges := (K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        let U_in := chambers_in.filter (fun c => @decide (arrSignLe (Φ u₁) c) (Classical.propDecidable _))
        lkEdges.Nodup ∧
        U_in.Nonempty ∧
        IsSimpleGraphConn lkVerts lkEdges ∧
        (arrBary planes R_box (Φ u₁) ∈ M₀ \ interior M₀ →
          lkVerts.card = 2 * U_in.card + 1 ∧
          lkEdges.length = 2 * U_in.card ∧
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          (∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
        (arrBary planes R_box (Φ u₁) ∉ M₀ \ interior M₀ →
          lkVerts.card = 2 * U_in.card ∧
          lkEdges.length = 2 * U_in.card ∧
          (∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
        (∀ s : Finset (Fin K₀.n), s ∈ lkEdges ↔
          (s.card = 2 ∧ ∃ τ₂ ∈ arrRealizable planes R_box,
            ∃ τ₃ ∈ chambers_in,
              arrRank planes τ₂ = 2 ∧ arrSignLe (Φ u₁) τ₂ ∧ arrSignLe τ₂ τ₃ ∧
              s.image Φ = {τ₂, τ₃})) := by
      intro u₀ u₁ hr0 hr1 hLe01
      dsimp only
      have hu₀_ne_u₁ : u₀ ≠ u₁ := fun h => by have := congrArg (fun x => arrRank planes (Φ x)) h; omega
      have hu₀_real := ((hActChar (Φ u₀)).mp (hPosEq u₀).1).1
      have hu₁_act := (hPosEq u₁).1
      obtain ⟨hu₁_real, c₁_in, hc₁_in, hc₁_le⟩ := (hActChar (Φ u₁)).mp hu₁_act
      obtain ⟨hu₁_cube, hu₁_M₀⟩ := hActBary (Φ u₁) hu₁_act
      let e : Finset (Fin K₀.n) := {u₀, u₁}
      let lkEdges := (K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
      let U := chambers_box.filter (fun c => @decide (arrSignLe (Φ u₁) c) (Classical.propDecidable _))
      let W := @Finset.filter _ (fun τ₂ : ArrSign planes.length =>
        arrRank planes τ₂ = 2 ∧ arrSignLe (Φ u₁) τ₂)
        (Classical.decPred _) (arrRealizable planes R_box)
      let pairs := (U ×ˢ W).filter (fun p => @decide (arrSignLe p.2 p.1) (Classical.propDecidable _))
      let U_in := chambers_in.filter (fun c => @decide (arrSignLe (Φ u₁) c) (Classical.propDecidable _))
      have hUin_sub : U_in ⊆ U := by
        intro c hc
        rw [Finset.mem_filter] at hc ⊢
        exact ⟨hChUnion ▸ Finset.mem_union_left chambers_out hc.1, hc.2⟩
      have hUin_ne : U_in.Nonempty :=
        ⟨c₁_in, Finset.mem_filter.mpr ⟨hc₁_in, @decide_eq_true _ (Classical.propDecidable _) hc₁_le⟩⟩
      have hUne : U.Nonempty := hUin_ne.mono hUin_sub
      have hDisjUW : Disjoint U W := by
        rw [Finset.disjoint_left]
        intro x hxU hxW
        have h3 := ((hBoxMem x).mp (Finset.mem_filter.mp hxU).1).2
        have h2 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hxW).2.1
        omega
      have hSubUW : ∀ p ∈ pairs, p.1 ∈ U ∧ p.2 ∈ W :=
        fun _ hp => Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hDegU : ∀ c ∈ U, (W.filter (fun w => (c, w) ∈ pairs)).card = 2 := by
        intro c hc
        obtain ⟨hc_box, hc_le⟩ := Finset.mem_filter.mp hc
        rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hc_le
        obtain ⟨hc_real, hr3⟩ := (hBoxMem c).mp hc_box
        rw [← hD13 (Φ u₁) hu₁_real c hc_real hr1 hr3 hc_le]
        congr 1
        ext w
        simp only [W, pairs, Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _),
          Finset.mem_product, @decide_eq_true_eq _ (Classical.propDecidable _)]
        exact ⟨fun ⟨⟨hw_r, hr2, h1w⟩, _, hwc⟩ => ⟨hw_r, hr2, h1w, hwc⟩,
          fun ⟨hw_r, hr2, h1w, hwc⟩ => ⟨⟨hw_r, hr2, h1w⟩, ⟨hc, ⟨hw_r, hr2, h1w⟩⟩, hwc⟩⟩
      have hDegW : ∀ w ∈ W, (U.filter (fun c => (c, w) ∈ pairs)).card = 2 := by
        intro w hw
        obtain ⟨hw_real, hr2, h1w⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw
        have hw_cube : arrBary planes R_box w ∈ openCube3 R_box :=
          hUpCube (Φ u₁) hu₁_real w hw_real h1w hu₁_cube
        rw [← hD23 w hw_real hr2 hw_cube]
        congr 1
        ext c
        simp only [U, pairs, Finset.mem_filter, hBoxMem,
          @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_product,
          @decide_eq_true_eq _ (Classical.propDecidable _)]
        exact ⟨fun ⟨⟨⟨hc_r, hr3⟩, _⟩, _, hwc⟩ => ⟨hc_r, hr3, hwc⟩,
          fun ⟨hc_r, hr3, hwc⟩ =>
            ⟨⟨⟨hc_r, hr3⟩, hLe_trans _ _ _ h1w hwc⟩,
             ⟨⟨⟨hc_r, hr3⟩, hLe_trans _ _ _ h1w hwc⟩, hw⟩, hwc⟩⟩
      have hConnU : ∀ c₁ ∈ U, ∀ c₂ ∈ U,
          Relation.ReflTransGen (fun a b =>
            a ∈ U ∧ b ∈ U ∧ ∃ w ∈ W, (a, w) ∈ pairs ∧ (b, w) ∈ pairs) c₁ c₂ := by
        intro c₁ hc₁ c₂ hc₂
        obtain ⟨hc₁_b, hc₁_le⟩ := Finset.mem_filter.mp hc₁
        obtain ⟨hc₂_b, hc₂_le⟩ := Finset.mem_filter.mp hc₂
        rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hc₁_le hc₂_le
        refine hMapRTG ((hBoxConn (Φ u₁) hu₁_real (by omega) hu₁_cube).2
          c₁ hc₁_b c₂ hc₂_b hc₁_le hc₂_le) ?_
        rintro x y ⟨hx_b, hy_b, w, hw_r, hr2, h1w, hwx, hwy⟩
        have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hx_b,
          @decide_eq_true _ (Classical.propDecidable _) (hLe_trans _ _ _ h1w hwx)⟩
        have hyU : y ∈ U := Finset.mem_filter.mpr ⟨hy_b,
          @decide_eq_true _ (Classical.propDecidable _) (hLe_trans _ _ _ h1w hwy)⟩
        have hwW : w ∈ W := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hw_r, hr2, h1w⟩
        exact ⟨hxU, hyU, w, hwW,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxU, hwW⟩,
            @decide_eq_true _ (Classical.propDecidable _) hwx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyU, hwW⟩,
            @decide_eq_true _ (Classical.propDecidable _) hwy⟩⟩
      have hEdgesExplicit : ∀ s : Finset (Fin K₀.n), s ∈ lkEdges ↔
          (s.card = 2 ∧ ∃ τ₂ ∈ arrRealizable planes R_box,
            ∃ τ₃ ∈ chambers_in,
              arrRank planes τ₂ = 2 ∧ arrSignLe (Φ u₁) τ₂ ∧ arrSignLe τ₂ τ₃ ∧
              s.image Φ = {τ₂, τ₃}) := by
        intro s
        rw [hTwoLinkIff hu₀_ne_u₁ s]
        constructor
        · rintro ⟨hs2, hDisjImg, F, hF, hUnionEq⟩
          have hSubF : ({Φ u₀, Φ u₁} : Finset _) ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2} :=
            hUnionEq ▸ Finset.subset_union_right
          have heq0 : Φ u₀ = F.1 :=
            ((hMemByRk hF).1 hr0).mp (hSubF (Finset.mem_insert_self _ _))
          have heq1 : Φ u₁ = F.2.1 :=
            ((hMemByRk hF).2.1 hr1).mp (hSubF (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          rcases (hFlagMem F).mp hF with ⟨_, _, h2r, h3in, _, _, hrF2, hrF3, _, h12, h23⟩
          refine ⟨hs2, F.2.2.1, h2r, F.2.2.2, h3in, hrF2, heq1 ▸ h12, h23, hFourCompl hDisjImg ?_ ?_⟩
          · rw [heq0, heq1]; exact (hFlagDisj hF).2.1
          · rw [hUnionEq, heq0, heq1]
            exact ((hFourSets F.1 F.2.1 F.2.2.1 F.2.2.2).2.2.2.2.2.1).symm
        · rintro ⟨hs2, τ₂, h2r, τ₃, h3in, hr2, h12, h23, hImgS⟩
          have hr3 := (hChIn_rk3 τ₃ h3in).2
          let F := (Φ u₀, Φ u₁, τ₂, τ₃)
          have hF : F ∈ arrFlags planes R_box chambers_in := (hFlagMem F).mpr
            ⟨hu₀_real, hu₁_real, h2r, h3in, hr0, hr1, hr2, hr3, hLe01, h12, h23⟩
          refine ⟨hs2, ?_, F, hF, ?_⟩
          · rw [hImgS, Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
            · rw [h, hr0] at hr2; omega
            · rw [h, hr1] at hr2; omega
            · rw [h, hr0] at hr3; omega
            · rw [h, hr1] at hr3; omega
          · rw [hImgS]
            exact (hFourSets (Φ u₀) (Φ u₁) τ₂ τ₃).2.2.2.2.2.1
      have hEdgesPairsIn : ∀ s : Finset (Fin K₀.n), s ∈ lkEdges ↔
          (s.card = 2 ∧ ∃ p ∈ pairs, p.1 ∈ U_in ∧ s.image Φ = {p.1, p.2}) := by
        intro s
        rw [hEdgesExplicit s]
        constructor
        · rintro ⟨hs2, τ₂, h2r, τ₃, h3in, hr2, h12, h23, hImgS⟩
          have h13 := hLe_trans _ _ _ h12 h23
          have h3Uin : τ₃ ∈ U_in := Finset.mem_filter.mpr
            ⟨h3in, @decide_eq_true _ (Classical.propDecidable _) h13⟩
          have h2W : τ₂ ∈ W := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨h2r, hr2, h12⟩
          refine ⟨hs2, (τ₃, τ₂), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hUin_sub h3Uin, h2W⟩,
             @decide_eq_true _ (Classical.propDecidable _) h23⟩,
            h3Uin, hImgS.trans (Finset.pair_comm τ₂ τ₃)⟩
        · rintro ⟨hs2, ⟨τ₃, τ₂⟩, hp, h3Uin, hImgS⟩
          obtain ⟨hp_prod, h23⟩ := Finset.mem_filter.mp hp
          obtain ⟨_, h2W⟩ := Finset.mem_product.mp hp_prod
          rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at h23
          obtain ⟨h2r, hr2, h12⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h2W
          exact ⟨hs2, τ₂, h2r, τ₃, (Finset.mem_filter.mp h3Uin).1, hr2, h12, h23,
            hImgS.trans (Finset.pair_comm τ₃ τ₂)⟩
      have hNodup := hLkNodup e
      obtain ⟨⟨_, hCycle⟩, hSubArc⟩ := hG2 U W pairs hDisjUW hUne hSubUW hDegU hDegW hConnU
      by_cases hBdry : arrBary planes R_box (Φ u₁) ∈ M₀ \ interior M₀
      · obtain ⟨_, ⟨c_out, hc_out, hc_out_le⟩, hSplit1⟩ :=
          (hSplitLocal (Φ u₁) hu₁_act (by omega)).2 hBdry
        obtain ⟨hConnChIn, _⟩ := hSplit1 (by omega)
        have hOut_ne : (U \ U_in).Nonempty := by
          refine ⟨c_out, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
          · exact Finset.mem_filter.mpr ⟨hChUnion ▸ Finset.mem_union_right chambers_in hc_out,
              @decide_eq_true _ (Classical.propDecidable _) hc_out_le⟩
          · intro hIn
            exact Finset.disjoint_left.mp hChDisj (Finset.mem_filter.mp hIn).1 hc_out
        have hConnUin : ∀ c₁ ∈ U_in, ∀ c₂ ∈ U_in,
            Relation.ReflTransGen (fun a b =>
              a ∈ U_in ∧ b ∈ U_in ∧ ∃ w ∈ W, (a, w) ∈ pairs ∧ (b, w) ∈ pairs) c₁ c₂ := by
          intro c₁ hc₁ c₂ hc₂
          obtain ⟨hc₁_in, hc₁_le⟩ := Finset.mem_filter.mp hc₁
          obtain ⟨hc₂_in, hc₂_le⟩ := Finset.mem_filter.mp hc₂
          rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hc₁_le hc₂_le
          refine hMapRTG (hConnChIn c₁ hc₁_in c₂ hc₂_in hc₁_le hc₂_le) ?_
          rintro x y ⟨hx_in, hy_in, w, hw_r, hr2, h1w, hwx, hwy⟩
          have hxUin : x ∈ U_in := Finset.mem_filter.mpr ⟨hx_in,
            @decide_eq_true _ (Classical.propDecidable _) (hLe_trans _ _ _ h1w hwx)⟩
          have hyUin : y ∈ U_in := Finset.mem_filter.mpr ⟨hy_in,
            @decide_eq_true _ (Classical.propDecidable _) (hLe_trans _ _ _ h1w hwy)⟩
          have hwW : w ∈ W := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hw_r, hr2, h1w⟩
          exact ⟨hxUin, hyUin, w, hwW,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hUin_sub hxUin, hwW⟩,
              @decide_eq_true _ (Classical.propDecidable _) hwx⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hUin_sub hyUin, hwW⟩,
              @decide_eq_true _ (Classical.propDecidable _) hwy⟩⟩
        obtain ⟨_, _, hArcLift⟩ := hSubArc U_in hUin_sub hUin_ne hOut_ne hConnUin
        let W_cut := W.filter (fun w => (U_in.filter (fun u => (u, w) ∈ pairs)).card = 1)
        let W_int := W.filter (fun w => (U_in.filter (fun u => (u, w) ∈ pairs)).card = 2)
        have hImgArc : ∀ x ∈ U_in ∪ (W_int ∪ W_cut), x ∈ Finset.univ.image Φ := by
          intro x hx
          rw [hΦ_img, hActChar]
          rcases Finset.mem_union.mp hx with hxUin | hxW
          · have hc_in := (Finset.mem_filter.mp hxUin).1
            exact ⟨(hChIn_rk3 x hc_in).1, x, hc_in, hLe_refl x⟩
          · have hx_pos : 0 < (U_in.filter (fun u => (u, x) ∈ pairs)).card := by
              rcases Finset.mem_union.mp hxW with hx_int | hx_cut
              · rw [(Finset.mem_filter.mp hx_int).2]; omega
              · rw [(Finset.mem_filter.mp hx_cut).2]; omega
            obtain ⟨c, hc_f⟩ := Finset.card_pos.mp hx_pos
            obtain ⟨hc_Uin, hcx_pairs⟩ := Finset.mem_filter.mp hc_f
            obtain ⟨_, hxc⟩ := Finset.mem_filter.mp hcx_pairs
            rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hxc
            have hx_W : x ∈ W := by
              rcases Finset.mem_union.mp hxW with h | h <;> exact (Finset.mem_filter.mp h).1
            exact ⟨((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx_W).1,
              c, (Finset.mem_filter.mp hc_Uin).1, hxc⟩
        obtain ⟨hVC, hEL, hConn, hDeg1Card, hDeg12⟩ :=
          hArcLift Φ lkEdges hΦ_inj hImgArc hNodup hEdgesPairsIn
        exact ⟨hNodup, hUin_ne, hConn, fun _ => ⟨hVC, hEL, hDeg1Card, hDeg12⟩,
          fun hnb => absurd hBdry hnb, hEdgesExplicit⟩
      · have hInt : arrBary planes R_box (Φ u₁) ∈ interior M₀ := by
          by_contra hni; exact hBdry ⟨hu₁_M₀, hni⟩
        have hUin_eq_U : U_in = U := by
          refine Finset.Subset.antisymm hUin_sub ?_
          intro c hc
          obtain ⟨hc_box, hc_le⟩ := Finset.mem_filter.mp hc
          rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hc_le
          have hc_in := (hSplitLocal (Φ u₁) hu₁_act (by omega)).1 hInt c hc_box hc_le
          exact Finset.mem_filter.mpr ⟨hc_in, @decide_eq_true _ (Classical.propDecidable _) hc_le⟩
        have hImgFull : ∀ x ∈ U ∪ W, x ∈ Finset.univ.image Φ := by
          intro x hx
          rw [hΦ_img, hActChar]
          rcases Finset.mem_union.mp hx with hxU | hxW
          · rw [← hUin_eq_U] at hxU
            have hc_in := (Finset.mem_filter.mp hxU).1
            exact ⟨(hChIn_rk3 x hc_in).1, x, hc_in, hLe_refl x⟩
          · obtain ⟨c, hc_f⟩ := Finset.card_pos.mp (by rw [hDegW x hxW]; omega)
            obtain ⟨hc_U, hcx_p⟩ := Finset.mem_filter.mp hc_f
            rw [← hUin_eq_U] at hc_U
            have hxc := (Finset.mem_filter.mp hcx_p).2
            rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hxc
            exact ⟨((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hxW).1,
              c, (Finset.mem_filter.mp hc_U).1, hxc⟩
        have hEdgesFull : ∀ s : Finset (Fin K₀.n), s ∈ lkEdges ↔
            (s.card = 2 ∧ ∃ p ∈ pairs, s.image Φ = {p.1, p.2}) := by
          intro s
          rw [hEdgesPairsIn s, hUin_eq_U]
          exact ⟨fun ⟨hs2, p, hp, _, hImg⟩ => ⟨hs2, p, hp, hImg⟩,
            fun ⟨hs2, p, hp, hImg⟩ => ⟨hs2, p, hp, (hSubUW p hp).1, hImg⟩⟩
        obtain ⟨hVC, hEL, hConn, hDeg2⟩ := hCycle Φ lkEdges hΦ_inj hImgFull hNodup hEdgesFull
        rw [← hUin_eq_U] at hVC hEL
        exact ⟨hNodup, hUin_ne, hConn, fun hb => absurd hb hBdry,
          fun _ => ⟨hVC, hEL, hDeg2⟩, hEdgesExplicit⟩
    refine ⟨?_, ?_⟩
    · intro e he2 he_simp
      obtain ⟨_, hDistRk, hChainLt⟩ := (hSimplexChar e).mp he_simp
      obtain ⟨x, y, hxy_ne, he_xy⟩ := Finset.card_eq_two.mp he2
      have hx_e : x ∈ e := he_xy ▸ Finset.mem_insert_self x {y}
      have hy_e : y ∈ e := he_xy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      have hRkNe : arrRank planes (Φ x) ≠ arrRank planes (Φ y) := hDistRk x hx_e y hy_e hxy_ne
      have hOrdered : ∃ u₁ u₂ : Fin K₀.n,
          e = {u₁, u₂} ∧ arrRank planes (Φ u₁) < arrRank planes (Φ u₂) := by
        by_cases hlt : arrRank planes (Φ x) < arrRank planes (Φ y)
        · exact ⟨x, y, he_xy, hlt⟩
        · exact ⟨y, x, he_xy.trans (Finset.pair_comm x y), by omega⟩
      obtain ⟨u₁, u₂, he_eq, hRkLt⟩ := hOrdered
      have hu₁_ne_u₂ : u₁ ≠ u₂ := fun h => by rw [h] at hRkLt; omega
      have hu₁_e : u₁ ∈ e := he_eq ▸ Finset.mem_insert_self u₁ {u₂}
      have hu₂_e : u₂ ∈ e := he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
      have hLe12_e : arrSignLe (Φ u₁) (Φ u₂) := (hChainLt u₁ hu₁_e u₂ hu₂_e hRkLt).1
      have hu₁_act := (hPosEq u₁).1
      have hu₂_act := (hPosEq u₂).1
      have hu₁_real := ((hActChar (Φ u₁)).mp hu₁_act).1
      have hu₂_real := ((hActChar (Φ u₂)).mp hu₂_act).1
      have hr2_le3 := (hRkProps (Φ u₂) hu₂_real).1
      have hBdryIff : (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f) ↔
          (arrRank planes (Φ u₂) ≤ 2 ∧ arrBary planes R_box (Φ u₂) ∈ M₀ \ interior M₀) :=
        hBdryEdgeIff e u₁ u₂ he_eq he_simp hRkLt
      let lkEdges := (K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
      have hNodup : lkEdges.Nodup := hLkNodup e
      have hBipHelper : ∀ (A B : Finset (Fin K₀.n)),
          Disjoint A B → A.card = 2 →
          (∀ s : Finset (Fin K₀.n), s ∈ lkEdges ↔ ∃ a ∈ A, ∃ b ∈ B, s = {a, b}) →
          ((∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f) → B.card = 1) →
          ((¬ ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f) → B.card = 2) →
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f) →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f) →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
        intro A B hDisjAB hA2 hMemAB hB1 hB2
        obtain ⟨hCase1, hCase2⟩ := hG1 A B lkEdges hDisjAB hA2 hNodup hMemAB
        by_cases hBdryE : ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f
        · obtain ⟨hConn, hCard2, hDeg12⟩ := hCase1 (hB1 hBdryE)
          exact ⟨hConn, fun _ => ⟨hCard2, hDeg12⟩, fun hnb => absurd hBdryE hnb⟩
        · obtain ⟨hConn, hDeg2⟩ := hCase2 (hB2 hBdryE)
          exact ⟨hConn, fun hb => absurd hb hBdryE, fun _ => hDeg2⟩
      have h6Cases : (arrRank planes (Φ u₁) = 1 ∧ arrRank planes (Φ u₂) = 3) ∨
          (arrRank planes (Φ u₁) = 1 ∧ arrRank planes (Φ u₂) = 2) ∨
          (arrRank planes (Φ u₁) = 0 ∧ arrRank planes (Φ u₂) = 2) ∨
          (arrRank planes (Φ u₁) = 2 ∧ arrRank planes (Φ u₂) = 3) ∨
          (arrRank planes (Φ u₁) = 0 ∧ arrRank planes (Φ u₂) = 3) ∨
          (arrRank planes (Φ u₁) = 0 ∧ arrRank planes (Φ u₂) = 1) := by omega
      rcases h6Cases with ⟨hr1, hr3⟩ | ⟨hr1, hr2⟩ | ⟨hr0, hr2⟩ | ⟨hr2, hr3⟩ | ⟨hr0, hr3⟩ | ⟨hr0, hr1⟩
      · have h3in : Φ u₂ ∈ chambers_in := by
          obtain ⟨_, c, hc_in, hLe⟩ := (hActChar (Φ u₂)).mp hu₂_act
          exact hEqOfLeEqRk hu₂_real (hChIn_rk3 c hc_in).1 hLe
            (hr3.trans (hChIn_rk3 c hc_in).2.symm) ▸ hc_in
        let A := @Finset.filter _ (fun v : Fin K₀.n =>
          arrRank planes (Φ v) = 0 ∧ arrSignLe (Φ v) (Φ u₁))
          (Classical.decPred _) Finset.univ
        let B := @Finset.filter _ (fun v : Fin K₀.n =>
          arrRank planes (Φ v) = 2 ∧ arrSignLe (Φ u₁) (Φ v) ∧ arrSignLe (Φ v) (Φ u₂))
          (Classical.decPred _) Finset.univ
        have hDisjAB : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro v hvA hvB
          have h0 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hvA).2.1
          have h2 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hvB).2.1
          omega
        have hA2 : A.card = 2 := by
          rw [← Finset.card_image_of_injective A hΦ_inj, ← hD01 (Φ u₁) hu₁_real hr1]
          congr 1; ext ν; simp only [A, arrVerts0, Finset.mem_image,
            @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v, ⟨hr0, hLe⟩, rfl⟩
            exact ⟨((hActChar (Φ v)).mp (hPosEq v).1).1, hr0, hLe⟩
          · rintro ⟨hν_r, hr0, hLe⟩
            obtain ⟨v, rfl⟩ := hActPre ν ((hActChar ν).mpr ⟨hν_r, Φ u₂, h3in, hLe_trans _ _ _ hLe hLe12_e⟩)
            exact ⟨v, ⟨hr0, hLe⟩, rfl⟩
        have hB2 : B.card = 2 := by
          rw [← Finset.card_image_of_injective B hΦ_inj,
            ← hD13 (Φ u₁) hu₁_real (Φ u₂) hu₂_real hr1 hr3 hLe12_e]
          congr 1; ext ν; simp only [B, Finset.mem_image,
            @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v, ⟨hr2, h1, h2⟩, rfl⟩
            exact ⟨((hActChar (Φ v)).mp (hPosEq v).1).1, hr2, h1, h2⟩
          · rintro ⟨hν_r, hr2, h1, h2⟩
            obtain ⟨v, rfl⟩ := hActPre ν ((hν_r |> fun hr => (hActChar ν).mpr ⟨hr, Φ u₂, h3in, h2⟩))
            exact ⟨v, ⟨hr2, h1, h2⟩, rfl⟩
        refine hBipHelper A B hDisjAB hA2 ?_ (fun hb => by have := (hBdryIff.mp hb).1; omega) (fun _ => hB2)
        intro s
        change s ∈ (K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e) ↔ _
        rw [he_eq, hTwoLinkIff hu₁_ne_u₂ s]
        constructor
        · rintro ⟨hs2, hDisjImg, F, hF, hUnionEq⟩
          have hSubF : ({Φ u₁, Φ u₂} : Finset _) ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2} :=
            hUnionEq ▸ Finset.subset_union_right
          have heq1 : Φ u₁ = F.2.1 := ((hMemByRk hF).2.1 hr1).mp (hSubF (Finset.mem_insert_self _ _))
          have heq3 : Φ u₂ = F.2.2.2 :=
            ((hMemByRk hF).2.2.2 hr3).mp (hSubF (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          rcases (hFlagMem F).mp hF with ⟨h0r, _, h2r, _, hrF0, _, hrF2, _, h01, h12, h23⟩
          obtain ⟨a, ha_eq⟩ := hActPre F.1 ((hActChar F.1).mpr
            ⟨h0r, Φ u₂, h3in, heq3 ▸ hLe_trans _ _ _ h01 (hLe_trans _ _ _ h12 h23)⟩)
          obtain ⟨b, hb_eq⟩ := hActPre F.2.2.1 ((hActChar F.2.2.1).mpr ⟨h2r, Φ u₂, h3in, heq3 ▸ h23⟩)
          have haA : a ∈ A := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨Finset.mem_univ a, ha_eq ▸ hrF0, ha_eq.symm ▸ heq1 ▸ h01⟩
          have hbB : b ∈ B := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨Finset.mem_univ b, hb_eq ▸ hrF2, hb_eq.symm ▸ heq1 ▸ h12, hb_eq.symm ▸ heq3 ▸ h23⟩
          refine ⟨a, haA, b, hbB, Finset.image_injective hΦ_inj ?_⟩
          change s.image Φ = ({a, b} : Finset (Fin K₀.n)).image Φ
          rw [Finset.image_insert, Finset.image_singleton, ha_eq, hb_eq]
          refine hFourCompl hDisjImg ?_ ?_
          · rw [heq1, heq3]; exact (hFlagDisj hF).2.2.1
          · rw [hUnionEq, heq1, heq3]
            exact ((hFourSets F.1 F.2.1 F.2.2.1 F.2.2.2).2.1).symm
        · rintro ⟨a, haA, b, hbB, rfl⟩
          obtain ⟨_, hr0, h01⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp haA
          obtain ⟨_, hr2, h12, h23⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hbB
          have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hDisjAB haA (h ▸ hbB)
          let F := (Φ a, Φ u₁, Φ b, Φ u₂)
          have hF : F ∈ arrFlags planes R_box chambers_in := (hFlagMem F).mpr
            ⟨((hActChar (Φ a)).mp (hPosEq a).1).1, hu₁_real,
             ((hActChar (Φ b)).mp (hPosEq b).1).1, h3in,
             hr0, hr1, hr2, hr3, h01, h12, h23⟩
          refine ⟨Finset.card_pair hab_ne, ?_, F, hF, ?_⟩
          · rw [Finset.image_insert, Finset.image_singleton, Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
            · rw [h, hr1] at hr0; omega
            · rw [h, hr3] at hr0; omega
            · rw [h, hr1] at hr2; omega
            · rw [h, hr3] at hr2; omega
          · rw [Finset.image_insert, Finset.image_singleton]
            exact (hFourSets (Φ a) (Φ u₁) (Φ b) (Φ u₂)).2.1
      · obtain ⟨_, c₂_in, hc₂_in, hc₂_le⟩ := (hActChar (Φ u₂)).mp hu₂_act
        let A := @Finset.filter _ (fun v : Fin K₀.n =>
          arrRank planes (Φ v) = 0 ∧ arrSignLe (Φ v) (Φ u₁))
          (Classical.decPred _) Finset.univ
        let B := @Finset.filter _ (fun v : Fin K₀.n =>
          Φ v ∈ chambers_in ∧ arrSignLe (Φ u₂) (Φ v))
          (Classical.decPred _) Finset.univ
        have hDisjAB : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro v hvA hvB
          have h0 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hvA).2.1
          have h3 := (hChIn_rk3 (Φ v) ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hvB).2.1).2
          omega
        have hA2 : A.card = 2 := by
          rw [← Finset.card_image_of_injective A hΦ_inj, ← hD01 (Φ u₁) hu₁_real hr1]
          congr 1; ext ν; simp only [A, arrVerts0, Finset.mem_image,
            @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v, ⟨hr0, hLe⟩, rfl⟩
            exact ⟨((hActChar (Φ v)).mp (hPosEq v).1).1, hr0, hLe⟩
          · rintro ⟨hν_r, hr0, hLe⟩
            obtain ⟨v, rfl⟩ := hActPre ν ((hActChar ν).mpr
              ⟨hν_r, c₂_in, hc₂_in, hLe_trans _ _ _ hLe (hLe_trans _ _ _ hLe12_e hc₂_le)⟩)
            exact ⟨v, ⟨hr0, hLe⟩, rfl⟩
        obtain ⟨hB_bdry, hB_int⟩ := hRank2Chambers (Φ u₂) hu₂_act hr2
        refine hBipHelper A B hDisjAB hA2 ?_
          (fun hb => hB_bdry (hBdryIff.mp hb).2)
          (fun hnb => hB_int (fun hm => hnb (hBdryIff.mpr ⟨by omega, hm⟩)))
        intro s
        change s ∈ (K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e) ↔ _
        rw [he_eq, hTwoLinkIff hu₁_ne_u₂ s]
        constructor
        · rintro ⟨hs2, hDisjImg, F, hF, hUnionEq⟩
          have hSubF : ({Φ u₁, Φ u₂} : Finset _) ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2} :=
            hUnionEq ▸ Finset.subset_union_right
          have heq1 : Φ u₁ = F.2.1 := ((hMemByRk hF).2.1 hr1).mp (hSubF (Finset.mem_insert_self _ _))
          have heq2 : Φ u₂ = F.2.2.1 :=
            ((hMemByRk hF).2.2.1 hr2).mp (hSubF (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          rcases (hFlagMem F).mp hF with ⟨h0r, _, _, h3in, hrF0, _, _, hrF3, h01, h12, h23⟩
          obtain ⟨a, ha_eq⟩ := hActPre F.1 ((hActChar F.1).mpr
            ⟨h0r, F.2.2.2, h3in, hLe_trans _ _ _ h01 (hLe_trans _ _ _ h12 h23)⟩)
          obtain ⟨b, hb_eq⟩ := hActPre F.2.2.2 ((hActChar F.2.2.2).mpr
            ⟨(hChIn_rk3 _ h3in).1, F.2.2.2, h3in, hLe_refl _⟩)
          have haA : a ∈ A := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨Finset.mem_univ a, ha_eq ▸ hrF0, ha_eq.symm ▸ heq1 ▸ h01⟩
          have hbB : b ∈ B := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨Finset.mem_univ b, hb_eq ▸ h3in, hb_eq.symm ▸ heq2 ▸ h23⟩
          refine ⟨a, haA, b, hbB, Finset.image_injective hΦ_inj ?_⟩
          change s.image Φ = ({a, b} : Finset (Fin K₀.n)).image Φ
          rw [Finset.image_insert, Finset.image_singleton, ha_eq, hb_eq]
          refine hFourCompl hDisjImg ?_ ?_
          · rw [heq1, heq2]; exact (hFlagDisj hF).2.2.2.1
          · rw [hUnionEq, heq1, heq2]
            exact ((hFourSets F.1 F.2.1 F.2.2.1 F.2.2.2).2.2.1).symm
        · rintro ⟨a, haA, b, hbB, rfl⟩
          obtain ⟨_, hr0, h01⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp haA
          obtain ⟨_, hb_in, h23⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hbB
          have hr3 := (hChIn_rk3 (Φ b) hb_in).2
          have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hDisjAB haA (h ▸ hbB)
          let F := (Φ a, Φ u₁, Φ u₂, Φ b)
          have hF : F ∈ arrFlags planes R_box chambers_in := (hFlagMem F).mpr
            ⟨((hActChar (Φ a)).mp (hPosEq a).1).1, hu₁_real, hu₂_real, hb_in,
             hr0, hr1, hr2, hr3, h01, hLe12_e, h23⟩
          refine ⟨Finset.card_pair hab_ne, ?_, F, hF, ?_⟩
          · rw [Finset.image_insert, Finset.image_singleton, Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
            · rw [h, hr1] at hr0; omega
            · rw [h, hr2] at hr0; omega
            · rw [h, hr1] at hr3; omega
            · rw [h, hr2] at hr3; omega
          · rw [Finset.image_insert, Finset.image_singleton]
            exact (hFourSets (Φ a) (Φ u₁) (Φ u₂) (Φ b)).2.2.1
      · obtain ⟨_, c₂_in, hc₂_in, hc₂_le⟩ := (hActChar (Φ u₂)).mp hu₂_act
        let A := @Finset.filter _ (fun v : Fin K₀.n =>
          arrRank planes (Φ v) = 1 ∧ arrSignLe (Φ u₁) (Φ v) ∧ arrSignLe (Φ v) (Φ u₂))
          (Classical.decPred _) Finset.univ
        let B := @Finset.filter _ (fun v : Fin K₀.n =>
          Φ v ∈ chambers_in ∧ arrSignLe (Φ u₂) (Φ v))
          (Classical.decPred _) Finset.univ
        have hDisjAB : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro v hvA hvB
          have h1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hvA).2.1
          have h3 := (hChIn_rk3 (Φ v) ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hvB).2.1).2
          omega
        have hA2 : A.card = 2 := by
          rw [← Finset.card_image_of_injective A hΦ_inj,
            ← hD02 (Φ u₁) hu₁_real (Φ u₂) hu₂_real hr0 hr2 hLe12_e]
          congr 1; ext ν; simp only [A, Finset.mem_image,
            @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v, ⟨hr1, h01, h12⟩, rfl⟩
            exact ⟨((hActChar (Φ v)).mp (hPosEq v).1).1, hr1, h01, h12⟩
          · rintro ⟨hν_r, hr1, h01, h12⟩
            obtain ⟨v, rfl⟩ := hActPre ν ((hActChar ν).mpr
              ⟨hν_r, c₂_in, hc₂_in, hLe_trans _ _ _ h12 hc₂_le⟩)
            exact ⟨v, ⟨hr1, h01, h12⟩, rfl⟩
        obtain ⟨hB_bdry, hB_int⟩ := hRank2Chambers (Φ u₂) hu₂_act hr2
        refine hBipHelper A B hDisjAB hA2 ?_
          (fun hb => hB_bdry (hBdryIff.mp hb).2)
          (fun hnb => hB_int (fun hm => hnb (hBdryIff.mpr ⟨by omega, hm⟩)))
        intro s
        change s ∈ (K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e) ↔ _
        rw [he_eq, hTwoLinkIff hu₁_ne_u₂ s]
        constructor
        · rintro ⟨hs2, hDisjImg, F, hF, hUnionEq⟩
          have hSubF : ({Φ u₁, Φ u₂} : Finset _) ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2} :=
            hUnionEq ▸ Finset.subset_union_right
          have heq0 : Φ u₁ = F.1 := ((hMemByRk hF).1 hr0).mp (hSubF (Finset.mem_insert_self _ _))
          have heq2 : Φ u₂ = F.2.2.1 :=
            ((hMemByRk hF).2.2.1 hr2).mp (hSubF (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          rcases (hFlagMem F).mp hF with ⟨_, h1r, _, h3in, _, hrF1, _, hrF3, h01, h12, h23⟩
          obtain ⟨a, ha_eq⟩ := hActPre F.2.1 ((hActChar F.2.1).mpr
            ⟨h1r, F.2.2.2, h3in, hLe_trans _ _ _ h12 h23⟩)
          obtain ⟨b, hb_eq⟩ := hActPre F.2.2.2 ((hActChar F.2.2.2).mpr
            ⟨(hChIn_rk3 _ h3in).1, F.2.2.2, h3in, hLe_refl _⟩)
          have haA : a ∈ A := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨Finset.mem_univ a, ha_eq ▸ hrF1, ha_eq.symm ▸ heq0 ▸ h01, ha_eq.symm ▸ heq2 ▸ h12⟩
          have hbB : b ∈ B := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨Finset.mem_univ b, hb_eq ▸ h3in, hb_eq.symm ▸ heq2 ▸ h23⟩
          refine ⟨a, haA, b, hbB, Finset.image_injective hΦ_inj ?_⟩
          change s.image Φ = ({a, b} : Finset (Fin K₀.n)).image Φ
          rw [Finset.image_insert, Finset.image_singleton, ha_eq, hb_eq]
          refine hFourCompl hDisjImg ?_ ?_
          · rw [heq0, heq2]; exact (hFlagDisj hF).2.2.2.2.1
          · rw [hUnionEq, heq0, heq2]
            exact ((hFourSets F.1 F.2.1 F.2.2.1 F.2.2.2).2.2.2.2.1).symm
        · rintro ⟨a, haA, b, hbB, rfl⟩
          obtain ⟨_, hr1, h01, h12⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp haA
          obtain ⟨_, hb_in, h23⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hbB
          have hr3 := (hChIn_rk3 (Φ b) hb_in).2
          have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hDisjAB haA (h ▸ hbB)
          let F := (Φ u₁, Φ a, Φ u₂, Φ b)
          have hF : F ∈ arrFlags planes R_box chambers_in := (hFlagMem F).mpr
            ⟨hu₁_real, ((hActChar (Φ a)).mp (hPosEq a).1).1, hu₂_real, hb_in,
             hr0, hr1, hr2, hr3, h01, h12, h23⟩
          refine ⟨Finset.card_pair hab_ne, ?_, F, hF, ?_⟩
          · rw [Finset.image_insert, Finset.image_singleton, Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
            · rw [h, hr0] at hr1; omega
            · rw [h, hr2] at hr1; omega
            · rw [h, hr0] at hr3; omega
            · rw [h, hr2] at hr3; omega
          · rw [Finset.image_insert, Finset.image_singleton]
            exact (hFourSets (Φ u₁) (Φ a) (Φ u₂) (Φ b)).2.2.2.2.1
      · obtain ⟨_, _, _, _, hConn, hDeg2, _⟩ := hLink23 u₁ u₂ hr2 hr3 hLe12_e
        have hNotBdry : ¬ ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f := by
          intro hb; have := (hBdryIff.mp hb).1; omega
        subst he_eq
        exact ⟨hConn, fun hb => absurd hb hNotBdry, fun _ => hDeg2⟩
      · have h3in : Φ u₂ ∈ chambers_in := by
          obtain ⟨_, c, hc_in, hLe⟩ := (hActChar (Φ u₂)).mp hu₂_act
          exact hEqOfLeEqRk hu₂_real (hChIn_rk3 c hc_in).1 hLe
            (hr3.trans (hChIn_rk3 c hc_in).2.symm) ▸ hc_in
        have hNotBdry : ¬ ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e ⊆ f := by
          intro hb; have := (hBdryIff.mp hb).1; omega
        let U := @Finset.filter _ (fun τ₁ : ArrSign planes.length =>
          arrRank planes τ₁ = 1 ∧ arrSignLe (Φ u₁) τ₁ ∧ arrSignLe τ₁ (Φ u₂))
          (Classical.decPred _) (arrRealizable planes R_box)
        let W := @Finset.filter _ (fun τ₂ : ArrSign planes.length =>
          arrRank planes τ₂ = 2 ∧ arrSignLe (Φ u₁) τ₂ ∧ arrSignLe τ₂ (Φ u₂))
          (Classical.decPred _) (arrRealizable planes R_box)
        let pairs := (U ×ˢ W).filter (fun p => @decide (arrSignLe p.1 p.2) (Classical.propDecidable _))
        have hDisjUW : Disjoint U W := by
          rw [Finset.disjoint_left]
          intro x hxU hxW
          have h1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hxU).2.1
          have h2 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hxW).2.1
          omega
        have hUne : U.Nonempty := by
          obtain ⟨τ₁, h1r, h01, h13, hr1⟩ :=
            hFillBetween (Φ u₁) (Φ u₂) hu₁_real hu₂_real hLe12_e 1 (by omega) (by omega)
          exact ⟨τ₁, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨h1r, hr1, h01, h13⟩⟩
        have hSubUW : ∀ p ∈ pairs, p.1 ∈ U ∧ p.2 ∈ W :=
          fun _ hp => Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have hDegU : ∀ u ∈ U, (W.filter (fun w => (u, w) ∈ pairs)).card = 2 := by
          intro u hu
          obtain ⟨hu_r, hr1, h0u, hu3⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu
          rw [← hD13 u hu_r (Φ u₂) hu₂_real hr1 hr3 hu3]
          congr 1; ext w
          simp only [W, pairs, Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _),
            Finset.mem_product, @decide_eq_true_eq _ (Classical.propDecidable _)]
          exact ⟨fun ⟨⟨hw_r, hr2, _, hw3⟩, _, huw⟩ => ⟨hw_r, hr2, huw, hw3⟩,
            fun ⟨hw_r, hr2, huw, hw3⟩ =>
              ⟨⟨hw_r, hr2, hLe_trans _ _ _ h0u huw, hw3⟩,
               ⟨hu, ⟨hw_r, hr2, hLe_trans _ _ _ h0u huw, hw3⟩⟩, huw⟩⟩
        have hDegW : ∀ w ∈ W, (U.filter (fun u => (u, w) ∈ pairs)).card = 2 := by
          intro w hw
          obtain ⟨hw_r, hr2, h0w, hw3⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw
          rw [← hD02 (Φ u₁) hu₁_real w hw_r hr0 hr2 h0w]
          congr 1; ext u
          simp only [U, pairs, Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _),
            Finset.mem_product, @decide_eq_true_eq _ (Classical.propDecidable _)]
          exact ⟨fun ⟨⟨hu_r, hr1, h0u, _⟩, _, huw⟩ => ⟨hu_r, hr1, h0u, huw⟩,
            fun ⟨hu_r, hr1, h0u, huw⟩ =>
              ⟨⟨hu_r, hr1, h0u, hLe_trans _ _ _ huw hw3⟩,
               ⟨⟨hu_r, hr1, h0u, hLe_trans _ _ _ huw hw3⟩, hw⟩, huw⟩⟩
        have hConnU : ∀ e₁ ∈ U, ∀ e₂ ∈ U,
            Relation.ReflTransGen (fun a b =>
              a ∈ U ∧ b ∈ U ∧ ∃ w ∈ W, (a, w) ∈ pairs ∧ (b, w) ∈ pairs) e₁ e₂ := by
          intro e₁ he₁ e₂ he₂
          obtain ⟨he₁_r, hr1_1, h0e₁, he₁3⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he₁
          obtain ⟨he₂_r, hr1_2, h0e₂, he₂3⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he₂
          let V₀_c := @Finset.filter _ (fun ν : ArrSign planes.length => arrRank planes ν = 0 ∧ arrSignLe ν (Φ u₂))
            (Classical.decPred _) (arrRealizable planes R_box)
          let E₁_c := @Finset.filter _ (fun ν : ArrSign planes.length => arrRank planes ν = 1 ∧ arrSignLe ν (Φ u₂))
            (Classical.decPred _) (arrRealizable planes R_box)
          have hu₁_V0 : Φ u₁ ∈ V₀_c := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hu₁_real, hr0, hLe12_e⟩
          have he₁_E1 : e₁ ∈ E₁_c := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he₁_r, hr1_1, he₁3⟩
          have he₂_E1 : e₂ ∈ E₁_c := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨he₂_r, hr1_2, he₂3⟩
          refine hMapRTG ((hPoly3 (Φ u₂) hu₂_real hr3).2.2 (Φ u₁) hu₁_V0 e₁ he₁_E1 e₂ he₂_E1 h0e₁ h0e₂) ?_
          rintro a b ⟨haE, hbE, h0a, h0b, w, hwF, haw, hbw⟩
          obtain ⟨ha_r, hra, ha3⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp haE
          obtain ⟨hb_r, hrb, hb3⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hbE
          obtain ⟨hw_r, hrw, hw3⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hwF
          have haU : a ∈ U := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨ha_r, hra, h0a, ha3⟩
          have hbU : b ∈ U := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hb_r, hrb, h0b, hb3⟩
          have hwW : w ∈ W := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨hw_r, hrw, hLe_trans _ _ _ h0a haw, hw3⟩
          exact ⟨haU, hbU, w, hwW,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haU, hwW⟩,
              @decide_eq_true _ (Classical.propDecidable _) haw⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbU, hwW⟩,
              @decide_eq_true _ (Classical.propDecidable _) hbw⟩⟩
        have hImgUW : ∀ x ∈ U ∪ W, x ∈ Finset.univ.image Φ := by
          intro x hx
          rw [hΦ_img, hActChar]
          rcases Finset.mem_union.mp hx with hxU | hxW
          · obtain ⟨hx_r, _, _, hx3⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hxU
            exact ⟨hx_r, Φ u₂, h3in, hx3⟩
          · obtain ⟨hx_r, _, _, hx3⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hxW
            exact ⟨hx_r, Φ u₂, h3in, hx3⟩
        have hEdgesChar : ∀ s : Finset (Fin K₀.n), s ∈ lkEdges ↔
            (s.card = 2 ∧ ∃ p ∈ pairs, s.image Φ = {p.1, p.2}) := by
          intro s
          change s ∈ (K₀.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e) ↔ _
          rw [he_eq, hTwoLinkIff hu₁_ne_u₂ s]
          constructor
          · rintro ⟨hs2, hDisjImg, F, hF, hUnionEq⟩
            have hSubF : ({Φ u₁, Φ u₂} : Finset _) ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2} :=
              hUnionEq ▸ Finset.subset_union_right
            have heq0 : Φ u₁ = F.1 := ((hMemByRk hF).1 hr0).mp (hSubF (Finset.mem_insert_self _ _))
            have heq3 : Φ u₂ = F.2.2.2 :=
              ((hMemByRk hF).2.2.2 hr3).mp (hSubF (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            rcases (hFlagMem F).mp hF with ⟨_, h1r, h2r, _, _, hrF1, hrF2, _, h01, h12, h23⟩
            have hF21_U : F.2.1 ∈ U := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨h1r, hrF1, heq0 ▸ h01, heq3 ▸ hLe_trans _ _ _ h12 h23⟩
            have hF221_W : F.2.2.1 ∈ W := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨h2r, hrF2, heq0 ▸ hLe_trans _ _ _ h01 h12, heq3 ▸ h23⟩
            have hp_mem : (F.2.1, F.2.2.1) ∈ pairs := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hF21_U, hF221_W⟩,
               @decide_eq_true _ (Classical.propDecidable _) h12⟩
            refine ⟨hs2, (F.2.1, F.2.2.1), hp_mem, hFourCompl hDisjImg ?_ ?_⟩
            · rw [heq0, heq3]; exact (hFlagDisj hF).2.2.2.2.2
            · rw [hUnionEq, heq0, heq3]
              exact ((hFourSets F.1 F.2.1 F.2.2.1 F.2.2.2).2.2.2.1).symm
          · rintro ⟨hs2, ⟨τ₁, τ₂⟩, hp, hImgS⟩
            obtain ⟨hp_prod, h12⟩ := Finset.mem_filter.mp hp
            obtain ⟨h1U, h2W⟩ := Finset.mem_product.mp hp_prod
            dsimp only at h1U h2W h12
            rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at h12
            obtain ⟨h1r, hr1, h01, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h1U
            obtain ⟨h2r, hr2, _, h23⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h2W
            let F := (Φ u₁, τ₁, τ₂, Φ u₂)
            have hF : F ∈ arrFlags planes R_box chambers_in := (hFlagMem F).mpr
              ⟨hu₁_real, h1r, h2r, h3in, hr0, hr1, hr2, hr3, h01, h12, h23⟩
            refine ⟨hs2, ?_, F, hF, ?_⟩
            · rw [hImgS, Finset.disjoint_left]
              intro x hx1 hx2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
              rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
              · rw [h, hr0] at hr1; omega
              · rw [h, hr3] at hr1; omega
              · rw [h, hr0] at hr2; omega
              · rw [h, hr3] at hr2; omega
            · rw [hImgS]
              exact (hFourSets (Φ u₁) τ₁ τ₂ (Φ u₂)).2.2.2.1
        obtain ⟨⟨_, hCycle⟩, _⟩ := hG2 U W pairs hDisjUW hUne hSubUW hDegU hDegW hConnU
        obtain ⟨_, _, hConn, hDeg2⟩ := hCycle Φ lkEdges hΦ_inj hImgUW hNodup hEdgesChar
        exact ⟨hConn, fun hb => absurd hb hNotBdry, fun _ => hDeg2⟩
      · obtain ⟨_, _, hConn, hBdry01, hInt01, _⟩ := hLink01 u₁ u₂ hr0 hr1 hLe12_e
        subst he_eq
        refine ⟨hConn, ?_, ?_⟩
        · intro hb
          obtain ⟨_, _, hCard2, hDeg12⟩ := hBdry01 (hBdryIff.mp hb).2
          exact ⟨hCard2, hDeg12⟩
        · intro hnb
          obtain ⟨_, _, hDeg2⟩ := hInt01 (fun hm => hnb (hBdryIff.mpr ⟨by omega, hm⟩))
          exact hDeg2
    · intro v hv_ge1
      let σ := Φ v
      change 1 ≤ arrRank planes σ at hv_ge1
      have hBdryVertV : (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) ↔
          (arrRank planes σ ≤ 2 ∧ arrBary planes R_box σ ∈ M₀ \ interior M₀) := hBdryVertIff v
      have hσ_act : σ ∈ arrActiveVerts planes R_box chambers_in := (hPosEq v).1
      have hσ_real : σ ∈ arrRealizable planes R_box := ((hActChar σ).mp hσ_act).1
      have hσ_le3 : arrRank planes σ ≤ 3 := (hRkProps σ hσ_real).1
      let lkTris := (K₀.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
      have hTrisSubEq : K₀.tets.filter (fun t => decide (v ∈ tetFinset t)) =
          K₀.tets.filter (fun t => decide (({v} : Finset (Fin K₀.n)) ⊆ tetFinset t)) := by
        congr 1; ext t; simp
      have hTrisNodup : lkTris.Nodup := by
        change ((K₀.tets.filter (fun t => decide (v ∈ tetFinset t))).map
          (fun t => tetFinset t \ {v})).Nodup
        rw [hTrisSubEq]
        exact hLkNodup {v}
      have hTrisMem : ∀ f : Finset (Fin K₀.n), f ∈ lkTris ↔
          (v ∉ f ∧ f.card = 3 ∧ ∃ F ∈ arrFlags planes R_box chambers_in,
            (insert v f).image Φ = {F.1, F.2.1, F.2.2.1, F.2.2.2}) := by
        intro f
        change f ∈ (K₀.tets.filter (fun t => decide (v ∈ tetFinset t))).map
          (fun t => tetFinset t \ {v}) ↔ _
        rw [hTrisSubEq, hLkMem {v} f]
        simp only [Finset.disjoint_singleton_right, Finset.card_singleton, Finset.union_comm f {v},
          Finset.singleton_union]
        exact ⟨fun ⟨hnot, hc, hF⟩ => ⟨hnot, by omega, hF⟩,
          fun ⟨hnot, hc, hF⟩ => ⟨hnot, by omega, hF⟩⟩
      rcases (show arrRank planes σ = 1 ∨ arrRank planes σ = 2 ∨ arrRank planes σ = 3 by omega)
        with hrk1 | hrk2 | hrk3
      · obtain ⟨_, c_in, hc_in, hσ_cin⟩ := (hActChar σ).mp hσ_act
        let A := @Finset.filter _ (fun a : Fin K₀.n =>
          arrRank planes (Φ a) = 0 ∧ arrSignLe (Φ a) σ)
          (Classical.decPred _) Finset.univ
        have hA_card2 : A.card = 2 := by
          rw [← Finset.card_image_of_injective A hΦ_inj, ← hD01 σ hσ_real hrk1]
          congr 1; ext ν; simp only [A, arrVerts0, Finset.mem_image,
            @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, ⟨hr0, hLe⟩, rfl⟩
            exact ⟨((hActChar (Φ a)).mp (hPosEq a).1).1, hr0, hLe⟩
          · rintro ⟨hν_r, hr0, hLe⟩
            obtain ⟨a, rfl⟩ := hActPre ν ((hActChar ν).mpr
              ⟨hν_r, c_in, hc_in, hLe_trans _ _ _ hLe hσ_cin⟩)
            exact ⟨a, ⟨hr0, hLe⟩, rfl⟩
        obtain ⟨a₀, ha₀_A⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
        obtain ⟨_, hr0_a₀, ha₀_le⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp ha₀_A
        obtain ⟨hEL_nodup, hUin_ne, _, hBdry01, hInt01, hEL_mem⟩ :=
          hLink01 a₀ v hr0_a₀ hrk1 ha₀_le
        let e₀₁ : Finset (Fin K₀.n) := {a₀, v}
        let G_E_list := (K₀.tets.filter (fun t => decide (e₀₁ ⊆ tetFinset t))).map
          (fun t => tetFinset t \ e₀₁)
        let G_E := G_E_list.toFinset
        let G_V := Finset.univ.filter (fun u : Fin K₀.n => ∃ e ∈ G_E, u ∈ e)
        have hGV_eq_lk : G_V = Finset.univ.filter (fun u : Fin K₀.n => ∃ e ∈ G_E_list, u ∈ e) := by
          ext u; simp [G_V, G_E]
        have hGE_card_eq : G_E.card = G_E_list.length := List.toFinset_card_of_nodup hEL_nodup
        have hDisjAGV : Disjoint A G_V := by
          rw [Finset.disjoint_left]
          intro a haA haGV
          have hr0 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp haA).2.1
          obtain ⟨_, e, he_GE, ha_e⟩ := Finset.mem_filter.mp haGV
          rw [List.mem_toFinset, hEL_mem e] at he_GE
          rcases he_GE with ⟨_, τ₂, _, τ₃, h3in, hr2, _, _, hImgE⟩
          have ha_img : Φ a ∈ ({τ₂, τ₃} : Finset _) := hImgE ▸ Finset.mem_image_of_mem Φ ha_e
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_img
          rcases ha_img with h | h
          · rw [h, hr2] at hr0; omega
          · rw [h, (hChIn_rk3 τ₃ h3in).2] at hr0; omega
        have hGE_props : ∀ e ∈ G_E, e.card = 2 ∧ e ⊆ G_V := by
          intro e he
          have he_L : e ∈ G_E_list := List.mem_toFinset.mp he
          exact ⟨((hEL_mem e).mp he_L).1,
            fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, e, he, hu⟩⟩
        have hJoinTris : ∀ f : Finset (Fin K₀.n), f ∈ lkTris ↔ ∃ a ∈ A, ∃ e ∈ G_E, f = insert a e := by
          intro f
          rw [hTrisMem f]
          constructor
          · rintro ⟨hv_not, hf3, F, hF, hImgIns⟩
            have hF1_eq : σ = F.2.1 :=
              ((hMemByRk hF).2.1 hrk1).mp (hImgIns ▸ Finset.mem_image_of_mem Φ (Finset.mem_insert_self v f))
            rcases (hFlagMem F).mp hF with ⟨h0r, _, h2r, h3in, hrF0, _, hrF2, hrF3, h01, h12, h23⟩
            obtain ⟨a, ha_eq⟩ := hActPre F.1 ((hActChar F.1).mpr
              ⟨h0r, F.2.2.2, h3in, hLe_trans _ _ _ h01 (hLe_trans _ _ _ h12 h23)⟩)
            obtain ⟨w₂, hw₂_eq⟩ := hActPre F.2.2.1 ((hActChar F.2.2.1).mpr ⟨h2r, F.2.2.2, h3in, h23⟩)
            obtain ⟨w₃, hw₃_eq⟩ := hActPre F.2.2.2 ((hActChar F.2.2.2).mpr
              ⟨(hChIn_rk3 _ h3in).1, F.2.2.2, h3in, hLe_refl _⟩)
            have haA : a ∈ A := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨Finset.mem_univ a, ha_eq ▸ hrF0, ha_eq.symm ▸ hF1_eq ▸ h01⟩
            let e : Finset (Fin K₀.n) := {w₂, w₃}
            have hw23_ne : w₂ ≠ w₃ := fun h => by
              have := congrArg (fun x => arrRank planes (Φ x)) h
              rw [hw₂_eq, hw₃_eq, hrF2, hrF3] at this; omega
            have he_GE : e ∈ G_E := by
              rw [List.mem_toFinset, hEL_mem e]
              refine ⟨Finset.card_pair hw23_ne, F.2.2.1, h2r, F.2.2.2, h3in, hrF2,
                by change arrSignLe σ F.2.2.1; rw [hF1_eq]; exact h12, h23, ?_⟩
              simp [e, hw₂_eq, hw₃_eq]
            refine ⟨a, haA, e, he_GE, ?_⟩
            have hInsEq : insert v (insert a e) = insert v f := by
              refine Finset.image_injective (show Function.Injective Φ from hΦ_inj) ?_
              rw [hImgIns, Finset.image_insert, Finset.image_insert]
              simp only [e, Finset.image_insert, Finset.image_singleton, ha_eq, hw₂_eq, hw₃_eq]
              change insert σ {F.1, F.2.2.1, F.2.2.2} = {F.1, F.2.1, F.2.2.1, F.2.2.2}
              rw [hF1_eq]
              exact (hFourSets F.1 F.2.1 F.2.2.1 F.2.2.2).2.2.2.2.2.2.1
            have hv_not_ae : v ∉ insert a e := by
              intro hv_ae
              rcases Finset.mem_insert.mp hv_ae with h | hv_e
              · have h_rk : arrRank planes (Φ v) = arrRank planes (Φ a) :=
                  congrArg (fun x => arrRank planes (Φ x)) h
                rw [ha_eq, hrF0] at h_rk; change arrRank planes (Φ v) = 1 at hrk1; omega
              · simp only [e, Finset.mem_insert, Finset.mem_singleton] at hv_e
                rcases hv_e with h | h
                · have h_rk : arrRank planes (Φ v) = arrRank planes (Φ w₂) :=
                    congrArg (fun x => arrRank planes (Φ x)) h
                  rw [hw₂_eq, hrF2] at h_rk; change arrRank planes (Φ v) = 1 at hrk1; omega
                · have h_rk : arrRank planes (Φ v) = arrRank planes (Φ w₃) :=
                    congrArg (fun x => arrRank planes (Φ x)) h
                  rw [hw₃_eq, hrF3] at h_rk; change arrRank planes (Φ v) = 1 at hrk1; omega
            exact ((Finset.erase_insert hv_not).symm.trans
              ((congrArg (fun s => s.erase v) hInsEq.symm).trans (Finset.erase_insert hv_not_ae)))
          · rintro ⟨a, haA, e, he_GE, rfl⟩
            obtain ⟨_, hr0, h01⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp haA
            have he_L : e ∈ G_E_list := List.mem_toFinset.mp he_GE
            obtain ⟨he2, τ₂, h2r, τ₃, h3in, hr2, h12, h23, hImgE⟩ := (hEL_mem e).mp he_L
            have hr3 := (hChIn_rk3 τ₃ h3in).2
            have ha_not_e : a ∉ e := fun ha_e =>
              Finset.disjoint_left.mp hDisjAGV haA ((hGE_props e he_GE).2 ha_e)
            have hv_not_ae : v ∉ insert a e := by
              intro hv_ae
              rcases Finset.mem_insert.mp hv_ae with h | hv_e
              · have h_rk : arrRank planes σ = arrRank planes (Φ a) :=
                  congrArg (fun x => arrRank planes (Φ x)) h
                omega
              · have hv_img : σ ∈ ({τ₂, τ₃} : Finset _) := hImgE ▸ Finset.mem_image_of_mem Φ hv_e
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv_img
                rcases hv_img with h | h
                · have : arrRank planes σ = arrRank planes τ₂ := congrArg (arrRank planes) h; omega
                · have : arrRank planes σ = arrRank planes τ₃ := congrArg (arrRank planes) h; omega
            let F := (Φ a, σ, τ₂, τ₃)
            have hF : F ∈ arrFlags planes R_box chambers_in := (hFlagMem F).mpr
              ⟨((hActChar (Φ a)).mp (hPosEq a).1).1, hσ_real, h2r, h3in,
               hr0, hrk1, hr2, hr3, h01, h12, h23⟩
            refine ⟨hv_not_ae, by rw [Finset.card_insert_of_notMem ha_not_e, he2], F, hF, ?_⟩
            rw [Finset.image_insert, Finset.image_insert, hImgE]
            exact (hFourSets (Φ a) σ τ₂ τ₃).2.2.2.2.2.2.1
        obtain ⟨r_u, hr_u⟩ := hUin_ne
        have hUin_pos : 0 < (chambers_in.filter
            (fun c => @decide (arrSignLe (Φ v) c) (Classical.propDecidable _))).card :=
          Finset.card_pos.mpr ⟨r_u, hr_u⟩
        have hGE_ne : G_E.Nonempty := by
          rw [← Finset.card_pos, hGE_card_eq]
          dsimp only [G_E_list, e₀₁]
          by_cases hB : arrBary planes R_box σ ∈ M₀ \ interior M₀
          · rw [(hBdry01 hB).2.1]; omega
          · rw [(hInt01 hB).2.1]; omega
        obtain ⟨hConn, hEuler⟩ :=
          hG3 A G_V G_E lkTris hDisjAGV ⟨a₀, ha₀_A⟩ hGE_ne hGE_props rfl hTrisNodup hJoinTris
        refine ⟨hConn, ?_, ?_⟩
        · intro hBdryV
          have hBdryBary : arrBary planes R_box σ ∈ M₀ \ interior M₀ :=
            (hBdryVertV.mp hBdryV).2
          obtain ⟨hVC, hEL, _, _⟩ := hBdry01 hBdryBary
          rw [← hGV_eq_lk] at hVC
          rw [← hGE_card_eq] at hEL
          rw [hEuler, hA_card2, hVC, hEL]
          push_cast; ring
        · intro hNotBdryV
          have hNotBary : arrBary planes R_box σ ∉ M₀ \ interior M₀ :=
            fun hm => hNotBdryV (hBdryVertV.mpr ⟨by omega, hm⟩)
          obtain ⟨hVC, hEL, _⟩ := hInt01 hNotBary
          rw [← hGV_eq_lk] at hVC
          rw [← hGE_card_eq] at hEL
          rw [hEuler, hA_card2, hVC, hEL]
          push_cast; ring
      · let A := @Finset.filter _ (fun a : Fin K₀.n =>
          Φ a ∈ chambers_in ∧ arrSignLe σ (Φ a))
          (Classical.decPred _) Finset.univ
        obtain ⟨hA_bdry, hA_int⟩ := hRank2Chambers σ hσ_act hrk2
        have hA_pos : 0 < A.card := by
          by_cases hB : arrBary planes R_box σ ∈ M₀ \ interior M₀
          · rw [hA_bdry hB]; omega
          · rw [hA_int hB]; omega
        obtain ⟨a₀, ha₀_A⟩ := Finset.card_pos.mp hA_pos
        obtain ⟨_, ha₀_in, hσ_a₀⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp ha₀_A
        have hr3_a₀ := (hChIn_rk3 (Φ a₀) ha₀_in).2
        obtain ⟨hEL_nodup, hU0_ne, hVC, hEL, _, _, hEL_mem⟩ :=
          hLink23 v a₀ hrk2 hr3_a₀ hσ_a₀
        let e₂₃ : Finset (Fin K₀.n) := {v, a₀}
        let G_E_list := (K₀.tets.filter (fun t => decide (e₂₃ ⊆ tetFinset t))).map
          (fun t => tetFinset t \ e₂₃)
        let G_E := G_E_list.toFinset
        let G_V := Finset.univ.filter (fun u : Fin K₀.n => ∃ e ∈ G_E, u ∈ e)
        have hGV_eq_lk : G_V = Finset.univ.filter (fun u : Fin K₀.n => ∃ e ∈ G_E_list, u ∈ e) := by
          ext u; simp [G_V, G_E]
        have hGE_card_eq : G_E.card = G_E_list.length := List.toFinset_card_of_nodup hEL_nodup
        have hDisjAGV : Disjoint A G_V := by
          rw [Finset.disjoint_left]
          intro a haA haGV
          have hr3 := (hChIn_rk3 (Φ a) ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp haA).2.1).2
          obtain ⟨_, e, he_GE, ha_e⟩ := Finset.mem_filter.mp haGV
          rw [List.mem_toFinset, hEL_mem e] at he_GE
          rcases he_GE with ⟨_, τ₀, h0U, τ₁, _, hr1, _, _, hImgE⟩
          have hr0 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h0U).2.1
          have ha_img : Φ a ∈ ({τ₀, τ₁} : Finset _) := hImgE ▸ Finset.mem_image_of_mem Φ ha_e
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_img
          rcases ha_img with h | h
          · rw [h, hr0] at hr3; omega
          · rw [h, hr1] at hr3; omega
        have hGE_props : ∀ e ∈ G_E, e.card = 2 ∧ e ⊆ G_V := by
          intro e he
          have he_L : e ∈ G_E_list := List.mem_toFinset.mp he
          exact ⟨((hEL_mem e).mp he_L).1,
            fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, e, he, hu⟩⟩
        have hJoinTris : ∀ f : Finset (Fin K₀.n), f ∈ lkTris ↔ ∃ a ∈ A, ∃ e ∈ G_E, f = insert a e := by
          intro f
          rw [hTrisMem f]
          constructor
          · rintro ⟨hv_not, hf3, F, hF, hImgIns⟩
            have hF2_eq : σ = F.2.2.1 :=
              ((hMemByRk hF).2.2.1 hrk2).mp (hImgIns ▸ Finset.mem_image_of_mem Φ (Finset.mem_insert_self v f))
            rcases (hFlagMem F).mp hF with ⟨h0r, h1r, _, h3in, hrF0, hrF1, _, hrF3, h01, h12, h23⟩
            obtain ⟨w₀, hw₀_eq⟩ := hActPre F.1 ((hActChar F.1).mpr
              ⟨h0r, F.2.2.2, h3in, hLe_trans _ _ _ h01 (hLe_trans _ _ _ h12 h23)⟩)
            obtain ⟨w₁, hw₁_eq⟩ := hActPre F.2.1 ((hActChar F.2.1).mpr
              ⟨h1r, F.2.2.2, h3in, hLe_trans _ _ _ h12 h23⟩)
            obtain ⟨a, ha_eq⟩ := hActPre F.2.2.2 ((hActChar F.2.2.2).mpr
              ⟨(hChIn_rk3 _ h3in).1, F.2.2.2, h3in, hLe_refl _⟩)
            have haA : a ∈ A := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨Finset.mem_univ a, ha_eq ▸ h3in, ha_eq.symm ▸ hF2_eq ▸ h23⟩
            let e : Finset (Fin K₀.n) := {w₀, w₁}
            have hw01_ne : w₀ ≠ w₁ := fun h => by
              have := congrArg (fun x => arrRank planes (Φ x)) h
              rw [hw₀_eq, hw₁_eq, hrF0, hrF1] at this; omega
            have he_GE : e ∈ G_E := by
              rw [List.mem_toFinset, hEL_mem e]
              refine ⟨Finset.card_pair hw01_ne, F.1, ?_, F.2.1, h1r, hrF1, h01,
                by change arrSignLe F.2.1 σ; rw [hF2_eq]; exact h12, ?_⟩
              · exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                  ⟨h0r, hrF0, by change arrSignLe F.1 σ; rw [hF2_eq]; exact hLe_trans _ _ _ h01 h12⟩
              · simp [e, hw₀_eq, hw₁_eq]
            refine ⟨a, haA, e, he_GE, ?_⟩
            have hInsEq : insert v (insert a e) = insert v f := by
              refine Finset.image_injective (show Function.Injective Φ from hΦ_inj) ?_
              rw [hImgIns, Finset.image_insert, Finset.image_insert]
              simp only [e, Finset.image_insert, Finset.image_singleton, ha_eq, hw₀_eq, hw₁_eq]
              change insert σ {F.2.2.2, F.1, F.2.1} = {F.1, F.2.1, F.2.2.1, F.2.2.2}
              rw [hF2_eq]
              exact (hFourSets F.1 F.2.1 F.2.2.1 F.2.2.2).2.2.2.2.2.2.2.1
            have hv_not_ae : v ∉ insert a e := by
              intro hv_ae
              rcases Finset.mem_insert.mp hv_ae with h | hv_e
              · have h_rk : arrRank planes (Φ v) = arrRank planes (Φ a) :=
                  congrArg (fun x => arrRank planes (Φ x)) h
                rw [ha_eq, hrF3] at h_rk; change arrRank planes (Φ v) = 2 at hrk2; omega
              · simp only [e, Finset.mem_insert, Finset.mem_singleton] at hv_e
                rcases hv_e with h | h
                · have h_rk : arrRank planes (Φ v) = arrRank planes (Φ w₀) :=
                    congrArg (fun x => arrRank planes (Φ x)) h
                  rw [hw₀_eq, hrF0] at h_rk; change arrRank planes (Φ v) = 2 at hrk2; omega
                · have h_rk : arrRank planes (Φ v) = arrRank planes (Φ w₁) :=
                    congrArg (fun x => arrRank planes (Φ x)) h
                  rw [hw₁_eq, hrF1] at h_rk; change arrRank planes (Φ v) = 2 at hrk2; omega
            exact ((Finset.erase_insert hv_not).symm.trans
              ((congrArg (fun s => s.erase v) hInsEq.symm).trans (Finset.erase_insert hv_not_ae)))
          · rintro ⟨a, haA, e, he_GE, rfl⟩
            obtain ⟨_, ha_in, h23⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp haA
            have hr3 := (hChIn_rk3 (Φ a) ha_in).2
            have he_L : e ∈ G_E_list := List.mem_toFinset.mp he_GE
            obtain ⟨he2, τ₀, h0U, τ₁, h1r, hr1, h01, h12, hImgE⟩ := (hEL_mem e).mp he_L
            obtain ⟨h0r, hr0, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h0U
            have ha_not_e : a ∉ e := fun ha_e =>
              Finset.disjoint_left.mp hDisjAGV haA ((hGE_props e he_GE).2 ha_e)
            have hv_not_ae : v ∉ insert a e := by
              intro hv_ae
              rcases Finset.mem_insert.mp hv_ae with h | hv_e
              · have h_rk : arrRank planes σ = arrRank planes (Φ a) :=
                  congrArg (fun x => arrRank planes (Φ x)) h
                omega
              · have hv_img : σ ∈ ({τ₀, τ₁} : Finset _) := hImgE ▸ Finset.mem_image_of_mem Φ hv_e
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv_img
                rcases hv_img with h | h
                · have : arrRank planes σ = arrRank planes τ₀ := congrArg (arrRank planes) h; omega
                · have : arrRank planes σ = arrRank planes τ₁ := congrArg (arrRank planes) h; omega
            let F := (τ₀, τ₁, σ, Φ a)
            have hF : F ∈ arrFlags planes R_box chambers_in := (hFlagMem F).mpr
              ⟨h0r, h1r, hσ_real, ha_in, hr0, hr1, hrk2, hr3, h01, h12, h23⟩
            refine ⟨hv_not_ae, by rw [Finset.card_insert_of_notMem ha_not_e, he2], F, hF, ?_⟩
            rw [Finset.image_insert, Finset.image_insert, hImgE]
            exact (hFourSets τ₀ τ₁ σ (Φ a)).2.2.2.2.2.2.2.1
        obtain ⟨u₀_m, hu₀_m⟩ := hU0_ne
        have hU0_pos : 0 < (arrVerts0 planes R_box (Φ v)).card := Finset.card_pos.mpr ⟨u₀_m, hu₀_m⟩
        have hGE_ne : G_E.Nonempty := by
          rw [← Finset.card_pos, hGE_card_eq]
          dsimp only [G_E_list, e₂₃]
          rw [hEL]; omega
        obtain ⟨hConn, hEuler⟩ :=
          hG3 A G_V G_E lkTris hDisjAGV ⟨a₀, ha₀_A⟩ hGE_ne hGE_props rfl hTrisNodup hJoinTris
        rw [← hGV_eq_lk] at hVC
        rw [← hGE_card_eq] at hEL
        refine ⟨hConn, ?_, ?_⟩
        · intro hBdryV
          have hA1 := hA_bdry (hBdryVertV.mp hBdryV).2
          rw [hEuler, hVC, hEL, hA1]
          push_cast; ring
        · intro hNotBdryV
          have hA2 := hA_int (fun hm => hNotBdryV (hBdryVertV.mpr ⟨by omega, hm⟩))
          rw [hEuler, hVC, hEL, hA2]
          push_cast; ring
      · have hσ_in : σ ∈ chambers_in := by
          obtain ⟨_, c, hc_in, hLe⟩ := (hActChar σ).mp hσ_act
          exact hEqOfLeEqRk hσ_real (hChIn_rk3 c hc_in).1 hLe
            (hrk3.trans (hChIn_rk3 c hc_in).2.symm) ▸ hc_in
        have hNotBdryV : ¬ ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f := by
          intro hb; have := (hBdryVertV.mp hb).1; omega
        let V₀ := @Finset.filter _ (fun ν : ArrSign planes.length => arrRank planes ν = 0 ∧ arrSignLe ν σ)
          (Classical.decPred _) (arrRealizable planes R_box)
        let E₁ := @Finset.filter _ (fun ν : ArrSign planes.length => arrRank planes ν = 1 ∧ arrSignLe ν σ)
          (Classical.decPred _) (arrRealizable planes R_box)
        let F₂ := @Finset.filter _ (fun ν : ArrSign planes.length => arrRank planes ν = 2 ∧ arrSignLe ν σ)
          (Classical.decPred _) (arrRealizable planes R_box)
        obtain ⟨hPolyEuler, hPolySkelConn, _⟩ := hPoly3 σ hσ_real hrk3
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
        let lkVerts := Finset.univ.filter (fun u : Fin K₀.n => ∃ f ∈ lkTris, u ∈ f)
        let T₃ := ((V₀ ×ˢ E₁) ×ˢ F₂).filter (fun q =>
          @decide (arrSignLe q.1.1 q.1.2 ∧ arrSignLe q.1.2 q.2) (Classical.propDecidable _))
        have hActBelow : ∀ ν ∈ arrRealizable planes R_box, arrSignLe ν σ →
            ν ∈ arrActiveVerts planes R_box chambers_in :=
          fun ν hν hLe => (hActChar ν).mpr ⟨hν, σ, hσ_in, hLe⟩
        have hTriChar3 : ∀ f : Finset (Fin K₀.n), f ∈ lkTris ↔
            (f.card = 3 ∧ ∃ q ∈ T₃, f.image Φ = {q.1.1, q.1.2, q.2}) := by
          intro f
          rw [hTrisMem f]
          constructor
          · rintro ⟨hv_not, hf3, F, hF, hImgIns⟩
            have hF3_eq : σ = F.2.2.2 :=
              ((hMemByRk hF).2.2.2 hrk3).mp (hImgIns ▸ Finset.mem_image_of_mem Φ (Finset.mem_insert_self v f))
            rcases (hFlagMem F).mp hF with ⟨h0r, h1r, h2r, _, hr0, hr1, hr2, _, h01, h12, h23⟩
            have h0V : F.1 ∈ V₀ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨h0r, hr0, hF3_eq ▸ hLe_trans _ _ _ h01 (hLe_trans _ _ _ h12 h23)⟩
            have h1E : F.2.1 ∈ E₁ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨h1r, hr1, hF3_eq ▸ hLe_trans _ _ _ h12 h23⟩
            have h2F : F.2.2.1 ∈ F₂ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
              ⟨h2r, hr2, hF3_eq ▸ h23⟩
            have hq_mem : ((F.1, F.2.1), F.2.2.1) ∈ T₃ := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h0V, h1E⟩, h2F⟩,
               @decide_eq_true _ (Classical.propDecidable _) ⟨h01, h12⟩⟩
            refine ⟨hf3, ((F.1, F.2.1), F.2.2.1), hq_mem, ?_⟩
            rw [Finset.image_insert] at hImgIns
            have hσ_not_f : σ ∉ f.image Φ := fun hm => by
              rcases Finset.mem_image.mp hm with ⟨w, hw, hw_eq⟩
              exact hv_not (hΦ_inj hw_eq ▸ hw)
            have hF3_not_3 : F.2.2.2 ∉ ({F.1, F.2.1, F.2.2.1} : Finset _) := by
              intro hm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rw [← hF3_eq] at hm
              rcases hm with h | h | h
              · have : arrRank planes σ = arrRank planes F.1 := congrArg (arrRank planes) h; omega
              · have : arrRank planes σ = arrRank planes F.2.1 := congrArg (arrRank planes) h; omega
              · have : arrRank planes σ = arrRank planes F.2.2.1 := congrArg (arrRank planes) h; omega
            have hInsEq : insert F.2.2.2 (f.image Φ) = insert F.2.2.2 {F.1, F.2.1, F.2.2.1} := by
              calc insert F.2.2.2 (f.image Φ) = insert (Φ v) (f.image Φ) := by
                    change insert F.2.2.2 _ = insert σ _; rw [hF3_eq]
                _ = {F.1, F.2.1, F.2.2.1, F.2.2.2} := hImgIns
                _ = insert F.2.2.2 {F.1, F.2.1, F.2.2.1} :=
                    ((hFourSets F.1 F.2.1 F.2.2.1 F.2.2.2).2.2.2.2.2.2.2.2.2).symm
            exact ((Finset.erase_insert (hF3_eq ▸ hσ_not_f)).symm.trans
              ((congrArg (fun s => s.erase F.2.2.2) hInsEq).trans (Finset.erase_insert hF3_not_3)))
          · rintro ⟨hf3, ⟨⟨τ₀, τ₁⟩, τ₂⟩, hq, hImgF⟩
            obtain ⟨hq_p, h012⟩ := Finset.mem_filter.mp hq
            obtain ⟨hq01, h2F⟩ := Finset.mem_product.mp hq_p
            obtain ⟨h0V, h1E⟩ := Finset.mem_product.mp hq01
            dsimp only at h0V h1E h2F h012
            rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at h012
            obtain ⟨h0r, hr0, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h0V
            obtain ⟨h1r, hr1, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h1E
            obtain ⟨h2r, hr2, h23⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h2F
            have hv_not : v ∉ f := by
              intro hv_f
              have hv_img : σ ∈ ({τ₀, τ₁, τ₂} : Finset _) := hImgF ▸ Finset.mem_image_of_mem Φ hv_f
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv_img
              rcases hv_img with h | h | h
              · have : arrRank planes σ = arrRank planes τ₀ := congrArg (arrRank planes) h; omega
              · have : arrRank planes σ = arrRank planes τ₁ := congrArg (arrRank planes) h; omega
              · have : arrRank planes σ = arrRank planes τ₂ := congrArg (arrRank planes) h; omega
            let F := (τ₀, τ₁, τ₂, σ)
            have hF : F ∈ arrFlags planes R_box chambers_in := (hFlagMem F).mpr
              ⟨h0r, h1r, h2r, hσ_in, hr0, hr1, hr2, hrk3, h012.1, h012.2, h23⟩
            refine ⟨hv_not, hf3, F, hF, ?_⟩
            rw [Finset.image_insert, hImgF]
            exact (hFourSets τ₀ τ₁ τ₂ σ).2.2.2.2.2.2.2.2.2
        have hT₃_card : T₃.card = 4 * E₁.card := by
          have hBiU : T₃ = E₁.biUnion (fun τ₁ =>
              ((arrVerts0 planes R_box τ₁) ×ˢ
                (@Finset.filter _ (fun τ₂ : ArrSign planes.length =>
                  arrRank planes τ₂ = 2 ∧ arrSignLe τ₁ τ₂ ∧ arrSignLe τ₂ σ)
                  (Classical.decPred _) (arrRealizable planes R_box))).image
                (fun p => ((p.1, τ₁), p.2))) := by
            ext ⟨⟨a, b⟩, c⟩
            simp only [T₃, V₀, E₁, F₂, arrVerts0, Finset.mem_filter, Finset.mem_biUnion,
              Finset.mem_image, Finset.mem_product, Prod.exists, Prod.mk.injEq,
              @Finset.mem_filter _ _ (Classical.decPred _),
              @decide_eq_true_eq _ (Classical.propDecidable _)]
            constructor
            · rintro ⟨⟨⟨⟨ha_r, hr0, _⟩, ⟨hb_r, hr1, hb_s⟩⟩, ⟨hc_r, hr2, hc_s⟩⟩, hab, hbc⟩
              exact ⟨b, ⟨hb_r, hr1, hb_s⟩, a, c,
                ⟨⟨ha_r, hr0, hab⟩, ⟨hc_r, hr2, hbc, hc_s⟩⟩, ⟨rfl, rfl⟩, rfl⟩
            · rintro ⟨τ₁, ⟨h1r, hr1, h1s⟩, a', c',
                ⟨⟨ha_r, hr0, ha1⟩, ⟨hc_r, hr2, h1c, hcs⟩⟩, ⟨rfl, rfl⟩, rfl⟩
              exact ⟨⟨⟨⟨ha_r, hr0, hLe_trans _ _ _ ha1 h1s⟩, ⟨h1r, hr1, h1s⟩⟩, ⟨hc_r, hr2, hcs⟩⟩,
                ha1, h1c⟩
          rw [hBiU, Finset.card_biUnion]
          · have hSum4 : ∑ τ₁ ∈ E₁, (((arrVerts0 planes R_box τ₁) ×ˢ
                (@Finset.filter _ (fun τ₂ : ArrSign planes.length =>
                  arrRank planes τ₂ = 2 ∧ arrSignLe τ₁ τ₂ ∧ arrSignLe τ₂ σ)
                  (Classical.decPred _) (arrRealizable planes R_box))).image
                (fun p => ((p.1, τ₁), p.2))).card = ∑ _τ₁ ∈ E₁, 4 := by
              refine Finset.sum_congr rfl fun τ₁ h1E => ?_
              obtain ⟨h1r, hr1, h1s⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h1E
              rw [Finset.card_image_of_injective _ (fun _ _ h =>
                Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2),
                Finset.card_product, hD01 τ₁ h1r hr1, hD13 τ₁ h1r σ hσ_real hr1 hrk3 h1s]
            rw [hSum4, Finset.sum_const, smul_eq_mul, mul_comm]
          · intro x₁ _ x₂ _ hne
            refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => ?_
            rcases Finset.mem_image.mp hq₁ with ⟨p₁, _, rfl⟩
            rcases Finset.mem_image.mp hq₂ with ⟨p₂, _, hEq⟩
            exact hne (Prod.mk.inj (Prod.mk.inj hEq).1).2.symm
        let triVerts3 : (ArrSign planes.length × ArrSign planes.length) × ArrSign planes.length →
            Finset (Fin K₀.n) :=
          fun q => Finset.univ.filter (fun u => Φ u ∈ ({q.1.1, q.1.2, q.2} : Finset _))
        have hTriVerts3Props : ∀ q ∈ T₃,
            (triVerts3 q).image Φ = {q.1.1, q.1.2, q.2} ∧ (triVerts3 q).card = 3 ∧
            triVerts3 q ∈ lkTris := by
          intro ⟨⟨τ₀, τ₁⟩, τ₂⟩ hq
          obtain ⟨hq_p, _⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq01, h2F⟩ := Finset.mem_product.mp hq_p
          obtain ⟨h0V, h1E⟩ := Finset.mem_product.mp hq01
          dsimp only at h0V h1E h2F
          obtain ⟨h0r, hr0, h0s⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h0V
          obtain ⟨h1r, hr1, h1s⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h1E
          obtain ⟨h2r, hr2, h2s⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h2F
          have hImgEq : (triVerts3 ((τ₀, τ₁), τ₂)).image Φ = {τ₀, τ₁, τ₂} := by
            ext x
            simp only [triVerts3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact hu
            · intro hx
              have hx_act : x ∈ arrActiveVerts planes R_box chambers_in := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with h | h | h <;> rw [h]
                · exact hActBelow τ₀ h0r h0s
                · exact hActBelow τ₁ h1r h1s
                · exact hActBelow τ₂ h2r h2s
              obtain ⟨u, rfl⟩ := hActPre x hx_act
              exact ⟨u, hx, rfl⟩
          have hCard3 : (triVerts3 ((τ₀, τ₁), τ₂)).card = 3 := by
            rw [← Finset.card_image_of_injective _ hΦ_inj, hImgEq]
            have h01_ne : τ₀ ≠ τ₁ := fun h => by rw [h, hr1] at hr0; omega
            have h02_ne : τ₀ ≠ τ₂ := fun h => by rw [h, hr2] at hr0; omega
            have h12_ne : τ₁ ≠ τ₂ := fun h => by rw [h, hr2] at hr1; omega
            simp [h01_ne, h02_ne, h12_ne]
          exact ⟨hImgEq, hCard3, (hTriChar3 _).mpr ⟨hCard3, ((τ₀, τ₁), τ₂), hq, hImgEq⟩⟩
        have hTrisLen3 : lkTris.length = 4 * E₁.card := by
          rw [← List.toFinset_card_of_nodup hTrisNodup, ← hT₃_card]
          have hEqSet : lkTris.toFinset = T₃.image triVerts3 := by
            ext f
            simp only [List.mem_toFinset, Finset.mem_image]
            constructor
            · intro hf
              obtain ⟨_, q, hq, hImg⟩ := (hTriChar3 f).mp hf
              exact ⟨q, hq, Finset.image_injective hΦ_inj ((hTriVerts3Props q hq).1.trans hImg.symm)⟩
            · rintro ⟨q, hq, rfl⟩
              exact (hTriVerts3Props q hq).2.2
          rw [hEqSet, Finset.card_image_of_injOn]
          intro ⟨⟨a₁, b₁⟩, c₁⟩ hq₁ ⟨⟨a₂, b₂⟩, c₂⟩ hq₂ hEq
          rw [Finset.mem_coe] at hq₁ hq₂
          have hImgEq : ({a₁, b₁, c₁} : Finset _) = {a₂, b₂, c₂} := by
            rw [← (hTriVerts3Props _ hq₁).1, ← (hTriVerts3Props _ hq₂).1, hEq]
          have hr0_1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
            (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1).1).1).2.1
          have hr1_1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
            (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1).1).2).2.1
          have hr2_1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
            (Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1).2).2.1
          have hr0_2 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
            (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1).1).1).2.1
          have hr1_2 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
            (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1).1).2).2.1
          have hr2_2 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
            (Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1).2).2.1
          dsimp only at hr0_1 hr1_1 hr2_1 hr0_2 hr1_2 hr2_2
          have hma : a₁ ∈ ({a₂, b₂, c₂} : Finset _) := hImgEq ▸ by simp
          have hmb : b₁ ∈ ({a₂, b₂, c₂} : Finset _) := hImgEq ▸ by simp
          have hmc : c₁ ∈ ({a₂, b₂, c₂} : Finset _) := hImgEq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hma hmb hmc
          have ha : a₁ = a₂ := by rcases hma with rfl | rfl | rfl <;> first | rfl | omega
          have hb : b₁ = b₂ := by rcases hmb with rfl | rfl | rfl <;> first | rfl | omega
          have hc : c₁ = c₂ := by rcases hmc with rfl | rfl | rfl <;> first | rfl | omega
          exact Prod.ext (Prod.ext ha hb) hc
        have hInSomeT₃ : ∀ x ∈ V₀ ∪ (E₁ ∪ F₂), ∃ q ∈ T₃, x ∈ ({q.1.1, q.1.2, q.2} : Finset _) := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx0 | hx12
          · obtain ⟨h0r, hr0, h0s⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx0
            obtain ⟨τ₂, h2r, h02, h2s, hr2⟩ := hFillBetween x σ h0r hσ_real h0s 2 (by omega) (by omega)
            obtain ⟨τ₁, h1r, h01, h12, hr1⟩ := hFillBetween x τ₂ h0r h2r h02 1 (by omega) (by omega)
            refine ⟨((x, τ₁), τ₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨hx0, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨h1r, hr1, hLe_trans _ _ _ h12 h2s⟩⟩,
              (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨h2r, hr2, h2s⟩⟩,
              @decide_eq_true _ (Classical.propDecidable _) ⟨h01, h12⟩⟩, by simp⟩
          · rcases Finset.mem_union.mp hx12 with hx1 | hx2
            · obtain ⟨h1r, hr1, h1s⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx1
              obtain ⟨τ₀, h0r, h01, hr0⟩ := hDownTo x h1r 0 (by omega)
              obtain ⟨τ₂, h2r, h12, h2s, hr2⟩ := hFillBetween x σ h1r hσ_real h1s 2 (by omega) (by omega)
              refine ⟨((τ₀, x), τ₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
                ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨h0r, hr0, hLe_trans _ _ _ h01 h1s⟩, hx1⟩,
                (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨h2r, hr2, h2s⟩⟩,
                @decide_eq_true _ (Classical.propDecidable _) ⟨h01, h12⟩⟩, by simp⟩
            · obtain ⟨h2r, hr2, h2s⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx2
              obtain ⟨τ₁, h1r, h12, hr1⟩ := hDownTo x h2r 1 (by omega)
              obtain ⟨τ₀, h0r, h01, hr0⟩ := hDownTo τ₁ h1r 0 (by omega)
              refine ⟨((τ₀, τ₁), x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
                ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                  ⟨h0r, hr0, hLe_trans _ _ _ h01 (hLe_trans _ _ _ h12 h2s)⟩,
                 (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨h1r, hr1, hLe_trans _ _ _ h12 h2s⟩⟩,
                hx2⟩, @decide_eq_true _ (Classical.propDecidable _) ⟨h01, h12⟩⟩, by simp⟩
        have hVertsCard3 : lkVerts.card = V₀.card + E₁.card + F₂.card := by
          have hImgEq : lkVerts.image Φ = V₀ ∪ (E₁ ∪ F₂) := by
            ext x
            simp only [lkVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨u, ⟨f, hf, hu_f⟩, rfl⟩
              obtain ⟨_, q, hq, hImgF⟩ := (hTriChar3 f).mp hf
              have hx_q : Φ u ∈ ({q.1.1, q.1.2, q.2} : Finset _) :=
                hImgF ▸ Finset.mem_image_of_mem Φ hu_f
              obtain ⟨hq01, hq2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
              obtain ⟨hq0, hq1⟩ := Finset.mem_product.mp hq01
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx_q
              simp only [Finset.mem_union]
              rcases hx_q with h | h | h <;> rw [h]
              · exact Or.inl hq0
              · exact Or.inr (Or.inl hq1)
              · exact Or.inr (Or.inr hq2)
            · intro hx
              obtain ⟨q, hq, hx_q⟩ := hInSomeT₃ x hx
              obtain ⟨hImgQ, _, hMemQ⟩ := hTriVerts3Props q hq
              rw [← hImgQ] at hx_q
              rcases Finset.mem_image.mp hx_q with ⟨u, hu, rfl⟩
              exact ⟨u, ⟨triVerts3 q, hMemQ, hu⟩, rfl⟩
          have hDisj0_12 : Disjoint V₀ (E₁ ∪ F₂) := by
            rw [Finset.disjoint_left]
            intro x hx0 hx12
            have hr0 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx0).2.1
            rcases Finset.mem_union.mp hx12 with hx1 | hx2
            · have hr1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx1).2.1; omega
            · have hr2 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx2).2.1; omega
          have hDisj1_2 : Disjoint E₁ F₂ := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have hr1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx1).2.1
            have hr2 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx2).2.1
            omega
          rw [← Finset.card_image_of_injective lkVerts hΦ_inj, hImgEq,
            Finset.card_union_of_disjoint hDisj0_12, Finset.card_union_of_disjoint hDisj1_2,
            Nat.add_assoc]
        let P₀₁ := (V₀ ×ˢ E₁).filter (fun p => @decide (arrSignLe p.1 p.2) (Classical.propDecidable _))
        let P₁₂ := (E₁ ×ˢ F₂).filter (fun p => @decide (arrSignLe p.1 p.2) (Classical.propDecidable _))
        let P₀₂ := (V₀ ×ˢ F₂).filter (fun p => @decide (arrSignLe p.1 p.2) (Classical.propDecidable _))
        have hP01_card : P₀₁.card = 2 * E₁.card := by
          have hEq : P₀₁ = E₁.biUnion (fun e => (arrVerts0 planes R_box e).image (fun a => (a, e))) := by
            ext ⟨a, e⟩
            simp only [P₀₁, V₀, E₁, arrVerts0, Finset.mem_filter, Finset.mem_biUnion,
              Finset.mem_image, Finset.mem_product, Prod.mk.injEq,
              @Finset.mem_filter _ _ (Classical.decPred _),
              @decide_eq_true_eq _ (Classical.propDecidable _)]
            constructor
            · rintro ⟨⟨⟨ha_r, hr0, _⟩, he⟩, hae⟩
              exact ⟨e, he, a, ⟨ha_r, hr0, hae⟩, rfl, rfl⟩
            · rintro ⟨e', ⟨he_r, hr1, hes⟩, a', ⟨ha_r, hr0, hae⟩, rfl, rfl⟩
              exact ⟨⟨⟨ha_r, hr0, hLe_trans _ _ _ hae hes⟩, ⟨he_r, hr1, hes⟩⟩, hae⟩
          rw [hEq, Finset.card_biUnion]
          · have hS : ∑ e ∈ E₁, ((arrVerts0 planes R_box e).image (fun a => (a, e))).card =
                ∑ _e ∈ E₁, 2 := by
              refine Finset.sum_congr rfl fun e he => ?_
              obtain ⟨he_r, hr1, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he
              rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hD01 e he_r hr1]
            rw [hS, Finset.sum_const, smul_eq_mul, mul_comm]
          · intro x₁ _ x₂ _ hne
            refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
            rcases Finset.mem_image.mp hp₁ with ⟨a₁, _, rfl⟩
            rcases Finset.mem_image.mp hp₂ with ⟨a₂, _, hEqP⟩
            exact hne (Prod.mk.inj hEqP).2.symm
        have hP12_card : P₁₂.card = 2 * E₁.card := by
          have hEq : P₁₂ = E₁.biUnion (fun e =>
              (@Finset.filter _ (fun f₂ : ArrSign planes.length =>
                arrRank planes f₂ = 2 ∧ arrSignLe e f₂ ∧ arrSignLe f₂ σ)
                (Classical.decPred _) (arrRealizable planes R_box)).image (fun f₂ => (e, f₂))) := by
            ext ⟨e, f₂⟩
            simp only [P₁₂, E₁, F₂, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
              Finset.mem_product, Prod.mk.injEq, @Finset.mem_filter _ _ (Classical.decPred _),
              @decide_eq_true_eq _ (Classical.propDecidable _)]
            constructor
            · rintro ⟨⟨he, ⟨hf_r, hr2, hfs⟩⟩, hef⟩
              exact ⟨e, he, f₂, ⟨hf_r, hr2, hef, hfs⟩, rfl, rfl⟩
            · rintro ⟨e', he, f₂', ⟨hf_r, hr2, hef, hfs⟩, rfl, rfl⟩
              exact ⟨⟨he, ⟨hf_r, hr2, hfs⟩⟩, hef⟩
          rw [hEq, Finset.card_biUnion]
          · have hS : ∑ e ∈ E₁, ((@Finset.filter _ (fun f₂ : ArrSign planes.length =>
                arrRank planes f₂ = 2 ∧ arrSignLe e f₂ ∧ arrSignLe f₂ σ)
                (Classical.decPred _) (arrRealizable planes R_box)).image (fun f₂ => (e, f₂))).card =
                ∑ _e ∈ E₁, 2 := by
              refine Finset.sum_congr rfl fun e he => ?_
              obtain ⟨he_r, hr1, hes⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he
              rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
                hD13 e he_r σ hσ_real hr1 hrk3 hes]
            rw [hS, Finset.sum_const, smul_eq_mul, mul_comm]
          · intro x₁ _ x₂ _ hne
            refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
            rcases Finset.mem_image.mp hp₁ with ⟨f₁, _, rfl⟩
            rcases Finset.mem_image.mp hp₂ with ⟨f₂, _, hEqP⟩
            exact hne (Prod.mk.inj hEqP).1.symm
        have hP02_card : P₀₂.card = 2 * E₁.card := by
          have h2P02 : 2 * P₀₂.card = T₃.card := by
            have hEq : T₃ = P₀₂.biUnion (fun p =>
                (@Finset.filter _ (fun e : ArrSign planes.length =>
                  arrRank planes e = 1 ∧ arrSignLe p.1 e ∧ arrSignLe e p.2)
                  (Classical.decPred _) (arrRealizable planes R_box)).image
                  (fun e => ((p.1, e), p.2))) := by
              ext ⟨⟨a, e⟩, f₂⟩
              simp only [T₃, P₀₂, V₀, E₁, F₂, Finset.mem_filter, Finset.mem_biUnion,
                Finset.mem_image, Finset.mem_product, Prod.exists, Prod.mk.injEq,
                @Finset.mem_filter _ _ (Classical.decPred _),
                @decide_eq_true_eq _ (Classical.propDecidable _)]
              constructor
              · rintro ⟨⟨⟨ha, ⟨he_r, hr1, _⟩⟩, hf⟩, hae, hef⟩
                exact ⟨a, f₂, ⟨⟨ha, hf⟩, hLe_trans _ _ _ hae hef⟩, e,
                  ⟨he_r, hr1, hae, hef⟩, ⟨rfl, rfl⟩, rfl⟩
              · rintro ⟨a', f₂', ⟨⟨ha, hf_r, hr2, hfs⟩, _⟩, e',
                  ⟨he_r, hr1, hae, hef⟩, ⟨rfl, rfl⟩, rfl⟩
                exact ⟨⟨⟨ha, ⟨he_r, hr1, hLe_trans _ _ _ hef hfs⟩⟩, ⟨hf_r, hr2, hfs⟩⟩, hae, hef⟩
            rw [hEq, Finset.card_biUnion]
            · have hS : ∑ p ∈ P₀₂, ((@Finset.filter _ (fun e : ArrSign planes.length =>
                  arrRank planes e = 1 ∧ arrSignLe p.1 e ∧ arrSignLe e p.2)
                  (Classical.decPred _) (arrRealizable planes R_box)).image
                  (fun e => ((p.1, e), p.2))).card = ∑ _p ∈ P₀₂, 2 := by
                refine Finset.sum_congr rfl fun ⟨a, f₂⟩ hp => ?_
                obtain ⟨hp_pr, haf⟩ := Finset.mem_filter.mp hp
                obtain ⟨haV, hfF⟩ := Finset.mem_product.mp hp_pr
                rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at haf
                obtain ⟨ha_r, hr0, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp haV
                obtain ⟨hf_r, hr2, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hfF
                rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2),
                  hD02 a ha_r f₂ hf_r hr0 hr2 haf]
              rw [hS, Finset.sum_const, smul_eq_mul, mul_comm]
            · intro p₁ _ p₂ _ hne
              refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => ?_
              rcases Finset.mem_image.mp hq₁ with ⟨e₁, _, rfl⟩
              rcases Finset.mem_image.mp hq₂ with ⟨e₂, _, hEqQ⟩
              exact hne (Prod.ext (Prod.mk.inj (Prod.mk.inj hEqQ).1).1 (Prod.mk.inj hEqQ).2).symm
          omega
        let pairSetOf : ArrSign planes.length × ArrSign planes.length → Finset (ArrSign planes.length) :=
          fun p => {p.1, p.2}
        have hEdgesCard3 : lkEdgesSet.card = 6 * E₁.card := by
          have hImgEdges : lkEdgesSet.image (Finset.image Φ) =
              (P₀₁.image pairSetOf) ∪ ((P₁₂.image pairSetOf) ∪ (P₀₂.image pairSetOf)) := by
            ext S₂
            simp only [lkEdgesSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union]
            constructor
            · rintro ⟨s, ⟨hs2, f, hf, hs_sub⟩, rfl⟩
              obtain ⟨_, ⟨⟨τ₀, τ₁⟩, τ₂⟩, hq, hImgF⟩ := (hTriChar3 f).mp hf
              obtain ⟨hq_p, h012⟩ := Finset.mem_filter.mp hq
              obtain ⟨hq01, h2F⟩ := Finset.mem_product.mp hq_p
              obtain ⟨h0V, h1E⟩ := Finset.mem_product.mp hq01
              rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at h012
              have hs_img_sub : s.image Φ ⊆ {τ₀, τ₁, τ₂} := hImgF ▸ Finset.image_subset_image hs_sub
              have hs_img_card : (s.image Φ).card = 2 :=
                (Finset.card_image_of_injective s hΦ_inj).trans hs2
              have hDiff1 : (({τ₀, τ₁, τ₂} : Finset _) \ s.image Φ).card = 1 := by
                have h3 := (hTriVerts3Props ((τ₀, τ₁), τ₂) hq).2.1
                rw [← Finset.card_image_of_injective _ hΦ_inj, (hTriVerts3Props ((τ₀, τ₁), τ₂) hq).1] at h3
                rw [Finset.card_sdiff_of_subset hs_img_sub, h3, hs_img_card]
              obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hDiff1
              have hz_mem : z ∈ ({τ₀, τ₁, τ₂} : Finset _) \ s.image Φ :=
                hz_eq ▸ Finset.mem_singleton_self z
              obtain ⟨hz_in3, hz_not_s⟩ := Finset.mem_sdiff.mp hz_mem
              have hs_eq_erase : s.image Φ = ({τ₀, τ₁, τ₂} : Finset _).erase z := by
                ext x
                constructor
                · intro hx
                  exact Finset.mem_erase.mpr ⟨fun h => hz_not_s (h ▸ hx), hs_img_sub hx⟩
                · intro hx
                  obtain ⟨hne, hx3⟩ := Finset.mem_erase.mp hx
                  by_contra hnot
                  have hx_d : x ∈ ({τ₀, τ₁, τ₂} : Finset _) \ s.image Φ :=
                    Finset.mem_sdiff.mpr ⟨hx3, hnot⟩
                  rw [hz_eq, Finset.mem_singleton] at hx_d
                  exact hne hx_d
              have hr0 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h0V).2.1
              have hr1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h1E).2.1
              have hr2 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h2F).2.1
              have h01_ne : τ₀ ≠ τ₁ := fun h => by rw [h, hr1] at hr0; omega
              have h02_ne : τ₀ ≠ τ₂ := fun h => by rw [h, hr2] at hr0; omega
              have h12_ne : τ₁ ≠ τ₂ := fun h => by rw [h, hr2] at hr1; omega
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in3
              rcases hz_in3 with rfl | rfl | rfl
              · right; left
                refine ⟨(τ₁, τ₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1E, h2F⟩,
                  @decide_eq_true _ (Classical.propDecidable _) h012.2⟩, ?_⟩
                rw [hs_eq_erase]; ext x
                simp only [pairSetOf, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl)
                  · exact ⟨h01_ne.symm, Or.inr (Or.inl rfl)⟩
                  · exact ⟨h02_ne.symm, Or.inr (Or.inr rfl)⟩
                · rintro ⟨hne, rfl | rfl | rfl⟩
                  · exact absurd rfl hne
                  · exact Or.inl rfl
                  · exact Or.inr rfl
              · right; right
                refine ⟨(τ₀, τ₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h0V, h2F⟩,
                  @decide_eq_true _ (Classical.propDecidable _) (hLe_trans _ _ _ h012.1 h012.2)⟩, ?_⟩
                rw [hs_eq_erase]; ext x
                simp only [pairSetOf, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl)
                  · exact ⟨h01_ne, Or.inl rfl⟩
                  · exact ⟨h12_ne.symm, Or.inr (Or.inr rfl)⟩
                · rintro ⟨hne, rfl | rfl | rfl⟩
                  · exact Or.inl rfl
                  · exact absurd rfl hne
                  · exact Or.inr rfl
              · left
                refine ⟨(τ₀, τ₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h0V, h1E⟩,
                  @decide_eq_true _ (Classical.propDecidable _) h012.1⟩, ?_⟩
                rw [hs_eq_erase]; ext x
                simp only [pairSetOf, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl)
                  · exact ⟨h02_ne, Or.inl rfl⟩
                  · exact ⟨h12_ne, Or.inr (Or.inl rfl)⟩
                · rintro ⟨hne, rfl | rfl | rfl⟩
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                  · exact absurd rfl hne
            · have hLiftPair : ∀ {τ_a τ_b : ArrSign planes.length} {q},
                  q ∈ T₃ → τ_a ≠ τ_b → ({τ_a, τ_b} : Finset _) ⊆ {q.1.1, q.1.2, q.2} →
                  ∃ s : Finset (Fin K₀.n),
                    (s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f) ∧ s.image Φ = {τ_a, τ_b} := by
                intro τ_a τ_b q hq hab_ne hSubQ
                obtain ⟨hImgQ, _, hMemQ⟩ := hTriVerts3Props q hq
                have ha_in : τ_a ∈ (triVerts3 q).image Φ := hImgQ ▸ hSubQ (Finset.mem_insert_self _ _)
                have hb_in : τ_b ∈ (triVerts3 q).image Φ :=
                  hImgQ ▸ hSubQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                rcases Finset.mem_image.mp ha_in with ⟨u_a, hua, rfl⟩
                rcases Finset.mem_image.mp hb_in with ⟨u_b, hub, rfl⟩
                have huab_ne : u_a ≠ u_b := fun h => hab_ne (congrArg Φ h)
                refine ⟨{u_a, u_b}, ⟨Finset.card_pair huab_ne, triVerts3 q, hMemQ, ?_⟩,
                  by simp⟩
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> assumption
              rintro (⟨⟨a, e⟩, hp, rfl⟩ | ⟨⟨e, f₂⟩, hp, rfl⟩ | ⟨⟨a, f₂⟩, hp, rfl⟩)
              · obtain ⟨hp_pr, hae⟩ := Finset.mem_filter.mp hp
                obtain ⟨haV, heE⟩ := Finset.mem_product.mp hp_pr
                dsimp only at haV heE hae
                rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hae
                obtain ⟨ha_r, hr0, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp haV
                obtain ⟨he_r, hr1, hes⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp heE
                obtain ⟨f₂, hf_r, hef, hfs, hr2⟩ :=
                  hFillBetween e σ he_r hσ_real hes 2 (by omega) (by omega)
                have hq : ((a, e), f₂) ∈ T₃ := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨haV, heE⟩,
                    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hf_r, hr2, hfs⟩⟩,
                   @decide_eq_true _ (Classical.propDecidable _) ⟨hae, hef⟩⟩
                exact hLiftPair hq (fun h => by dsimp only at h; rw [h, hr1] at hr0; omega)
                  (hSubTriple a e f₂).1
              · obtain ⟨hp_pr, hef⟩ := Finset.mem_filter.mp hp
                obtain ⟨heE, hfF⟩ := Finset.mem_product.mp hp_pr
                dsimp only at heE hfF hef
                rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hef
                obtain ⟨he_r, hr1, hes⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp heE
                obtain ⟨hf_r, hr2, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hfF
                obtain ⟨a, ha_r, hae, hr0⟩ := hDownTo e he_r 0 (by omega)
                have hq : ((a, e), f₂) ∈ T₃ := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
                    ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                      ⟨ha_r, hr0, hLe_trans _ _ _ hae hes⟩, heE⟩, hfF⟩,
                   @decide_eq_true _ (Classical.propDecidable _) ⟨hae, hef⟩⟩
                exact hLiftPair hq (fun h => by dsimp only at h; rw [h, hr2] at hr1; omega)
                  (hSubTriple a e f₂).2.1
              · obtain ⟨hp_pr, haf⟩ := Finset.mem_filter.mp hp
                obtain ⟨haV, hfF⟩ := Finset.mem_product.mp hp_pr
                dsimp only at haV hfF haf
                rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at haf
                obtain ⟨ha_r, hr0, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp haV
                obtain ⟨hf_r, hr2, hfs⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hfF
                obtain ⟨e, he_r, hae, hef, hr1⟩ :=
                  hFillBetween a f₂ ha_r hf_r haf 1 (by omega) (by omega)
                have hq : ((a, e), f₂) ∈ T₃ := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨haV,
                    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
                      ⟨he_r, hr1, hLe_trans _ _ _ hef hfs⟩⟩, hfF⟩,
                   @decide_eq_true _ (Classical.propDecidable _) ⟨hae, hef⟩⟩
                exact hLiftPair hq (fun h => by dsimp only at h; rw [h, hr2] at hr0; omega)
                  (hSubTriple a e f₂).2.2
          have hPairInjRk : ∀ {A_s B_s : Finset (ArrSign planes.length)} {r_a r_b : ℕ},
              r_a ≠ r_b →
              (∀ x ∈ A_s, arrRank planes x = r_a) →
              (∀ y ∈ B_s, arrRank planes y = r_b) →
              ∀ P_s : Finset (ArrSign planes.length × ArrSign planes.length),
              (∀ p ∈ P_s, p.1 ∈ A_s ∧ p.2 ∈ B_s) →
              (P_s.image pairSetOf).card = P_s.card := by
            intro A_s B_s r_a r_b hr_ne hrA hrB P_s hSubP
            refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq => ?_
            rw [Finset.mem_coe] at hp₁ hp₂
            dsimp only [pairSetOf] at hEq
            obtain ⟨ha₁, hb₁⟩ := hSubP p₁ hp₁
            obtain ⟨ha₂, hb₂⟩ := hSubP p₂ hp₂
            have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset _) := hEq ▸ Finset.mem_insert_self _ _
            have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset _) :=
              hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
            have h1 : p₁.1 = p₂.1 := by
              rcases hm1 with h | h
              · exact h
              · exfalso; exact hr_ne ((hrA _ ha₁).symm.trans (h ▸ hrB _ hb₂))
            have h2 : p₁.2 = p₂.2 := by
              rcases hm2 with h | h
              · exfalso; exact hr_ne ((hrA _ ha₂).symm.trans (h.symm ▸ hrB _ hb₁))
              · exact h
            exact Prod.ext h1 h2
          have hCard01 : (P₀₁.image pairSetOf).card = 2 * E₁.card :=
            (hPairInjRk (by omega)
              (fun _ hx => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).2.1)
              (fun _ hx => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).2.1)
              P₀₁ (fun _ hp => Finset.mem_product.mp (Finset.mem_filter.mp hp).1)).trans hP01_card
          have hCard12 : (P₁₂.image pairSetOf).card = 2 * E₁.card :=
            (hPairInjRk (by omega)
              (fun _ hx => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).2.1)
              (fun _ hx => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).2.1)
              P₁₂ (fun _ hp => Finset.mem_product.mp (Finset.mem_filter.mp hp).1)).trans hP12_card
          have hCard02 : (P₀₂.image pairSetOf).card = 2 * E₁.card :=
            (hPairInjRk (by omega)
              (fun _ hx => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).2.1)
              (fun _ hx => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).2.1)
              P₀₂ (fun _ hp => Finset.mem_product.mp (Finset.mem_filter.mp hp).1)).trans hP02_card
          have hRkSet : ∀ {P_s : Finset (ArrSign planes.length × ArrSign planes.length)} {r_a r_b : ℕ},
              (∀ p ∈ P_s, arrRank planes p.1 = r_a ∧ arrRank planes p.2 = r_b) →
              ∀ S₂ ∈ P_s.image pairSetOf, S₂.image (arrRank planes) = {r_a, r_b} := by
            intro P_s r_a r_b hP S₂ hS₂
            rcases Finset.mem_image.mp hS₂ with ⟨p, hp, rfl⟩
            simp [pairSetOf, (hP p hp).1, (hP p hp).2]
          have hR01 := @hRkSet P₀₁ 0 1 (fun p hp =>
            ⟨((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
              (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2.1,
             ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
              (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2.1⟩)
          have hR12 := @hRkSet P₁₂ 1 2 (fun p hp =>
            ⟨((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
              (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2.1,
             ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
              (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2.1⟩)
          have hR02 := @hRkSet P₀₂ 0 2 (fun p hp =>
            ⟨((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
              (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2.1,
             ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
              (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2.1⟩)
          have hDisj01_1202 : Disjoint (P₀₁.image pairSetOf)
              ((P₁₂.image pairSetOf) ∪ (P₀₂.image pairSetOf)) := by
            rw [Finset.disjoint_left]
            intro S₂ h1 h2
            have hEq1 := hR01 S₂ h1
            rcases Finset.mem_union.mp h2 with h12 | h02
            · have hEq2 : ({0, 1} : Finset ℕ) = {1, 2} := hEq1.symm.trans (hR12 S₂ h12)
              have : (0 : ℕ) ∈ ({1, 2} : Finset ℕ) := hEq2 ▸ by simp
              simp at this
            · have hEq2 : ({0, 1} : Finset ℕ) = {0, 2} := hEq1.symm.trans (hR02 S₂ h02)
              have : (1 : ℕ) ∈ ({0, 2} : Finset ℕ) := hEq2 ▸ by simp
              simp at this
          have hDisj12_02 : Disjoint (P₁₂.image pairSetOf) (P₀₂.image pairSetOf) := by
            rw [Finset.disjoint_left]
            intro S₂ h12 h02
            have hEq2 : ({1, 2} : Finset ℕ) = {0, 2} := (hR12 S₂ h12).symm.trans (hR02 S₂ h02)
            have : (1 : ℕ) ∈ ({0, 2} : Finset ℕ) := hEq2 ▸ by simp
            simp at this
          rw [← Finset.card_image_of_injective lkEdgesSet (Finset.image_injective hΦ_inj),
            hImgEdges, Finset.card_union_of_disjoint hDisj01_1202,
            Finset.card_union_of_disjoint hDisj12_02, hCard01, hCard12, hCard02]
          omega
        have hConn3 : IsSimpleGraphConn lkVerts lkTris := by
          obtain ⟨τ₀_base, h0_base⟩ := (hVerts0 σ hσ_real).1
          have h0_V₀ : τ₀_base ∈ V₀ := h0_base
          obtain ⟨q_base, hq_base, h0_in_q⟩ := hInSomeT₃ τ₀_base (Finset.mem_union_left _ h0_V₀)
          obtain ⟨u_base, hu_base_eq⟩ := hActPre τ₀_base
            (hActBelow τ₀_base ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h0_V₀).1
              ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h0_V₀).2.2)
          have hu_base_lk : u_base ∈ lkVerts := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ u_base, triVerts3 q_base,
              (hTriVerts3Props q_base hq_base).2.2, ?_⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u_base, hu_base_eq.symm ▸ h0_in_q⟩
          have hSymmRTG : ∀ {x y : Fin K₀.n},
              Relation.ReflTransGen (fun a b => ∃ c ∈ lkTris, a ∈ c ∧ b ∈ c) x y →
              Relation.ReflTransGen (fun a b => ∃ c ∈ lkTris, a ∈ c ∧ b ∈ c) y x := by
            intro x y hxy
            induction hxy with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hstep ih =>
              rcases hstep with ⟨c, hc, ha, hb⟩
              exact Relation.ReflTransGen.head ⟨c, hc, hb, ha⟩ ih
          have hV0ConnLift : ∀ {a b : ArrSign planes.length},
              Relation.ReflTransGen (fun x y =>
                x ∈ V₀ ∧ y ∈ V₀ ∧ ∃ e ∈ E₁, arrSignLe x e ∧ arrSignLe y e) a b →
              ∀ u_a u_b : Fin K₀.n, Φ u_a = a → Φ u_b = b →
                Relation.ReflTransGen (fun x y => ∃ c ∈ lkTris, x ∈ c ∧ y ∈ c) u_a u_b := by
            intro a b hab
            induction hab with
            | refl =>
              intro u_a u_b hua hub
              exact hΦ_inj (hua.trans hub.symm) ▸ Relation.ReflTransGen.refl
            | @tail x y _ hstep ih =>
              intro u_a u_y hua huy
              rcases hstep with ⟨hxV, hyV, e, heE, hxe, hye⟩
              obtain ⟨hx_r, _, hxs⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hxV
              obtain ⟨he_r, hr1, hes⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp heE
              obtain ⟨u_x, hux⟩ := hActPre x (hActBelow x hx_r hxs)
              obtain ⟨u_e, hue⟩ := hActPre e (hActBelow e he_r hes)
              obtain ⟨f₂, hf_r, hef, hfs, hr2⟩ :=
                hFillBetween e σ he_r hσ_real hes 2 (by omega) (by omega)
              have hfF : f₂ ∈ F₂ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hf_r, hr2, hfs⟩
              have hq_x : ((x, e), f₂) ∈ T₃ := Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hxV, heE⟩, hfF⟩,
                 @decide_eq_true _ (Classical.propDecidable _) ⟨hxe, hef⟩⟩
              have hq_y : ((y, e), f₂) ∈ T₃ := Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hyV, heE⟩, hfF⟩,
                 @decide_eq_true _ (Classical.propDecidable _) ⟨hye, hef⟩⟩
              have hStep1 : ∃ c ∈ lkTris, u_x ∈ c ∧ u_e ∈ c :=
                ⟨triVerts3 ((x, e), f₂), (hTriVerts3Props _ hq_x).2.2,
                 by simp [triVerts3, hux], by simp [triVerts3, hue]⟩
              have hStep2 : ∃ c ∈ lkTris, u_e ∈ c ∧ u_y ∈ c :=
                ⟨triVerts3 ((y, e), f₂), (hTriVerts3Props _ hq_y).2.2,
                 by simp [triVerts3, hue], by simp [triVerts3, huy]⟩
              exact Relation.ReflTransGen.tail
                (Relation.ReflTransGen.tail (ih u_a u_x hua hux) hStep1) hStep2
          have hToV0 : ∀ u ∈ lkVerts, ∃ u₀ : Fin K₀.n, Φ u₀ ∈ V₀ ∧
              Relation.ReflTransGen (fun x y => ∃ c ∈ lkTris, x ∈ c ∧ y ∈ c) u u₀ := by
            intro u hu
            obtain ⟨_, f, hf, hu_f⟩ := Finset.mem_filter.mp hu
            obtain ⟨_, ⟨⟨τ₀, τ₁⟩, τ₂⟩, hq, hImgF⟩ := (hTriChar3 f).mp hf
            have h0V : τ₀ ∈ V₀ :=
              (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).1
            have h0_in : τ₀ ∈ f.image Φ := by rw [hImgF]; simp
            rcases Finset.mem_image.mp h0_in with ⟨u₀, hu₀_f, rfl⟩
            exact ⟨u₀, h0V, Relation.ReflTransGen.single ⟨f, hf, hu_f, hu₀_f⟩⟩
          refine ⟨⟨u_base, hu_base_lk⟩, ?_⟩
          intro u₁ hu₁ u₂ hu₂
          obtain ⟨w₁, hw₁V, hPath₁⟩ := hToV0 u₁ hu₁
          obtain ⟨w₂, hw₂V, hPath₂⟩ := hToV0 u₂ hu₂
          exact Relation.ReflTransGen.trans hPath₁
            (Relation.ReflTransGen.trans
              (hV0ConnLift (hPolySkelConn (Φ w₁) hw₁V (Φ w₂) hw₂V) w₁ w₂ rfl rfl)
              (hSymmRTG hPath₂))
        refine ⟨hConn3, fun hb => absurd hb hNotBdryV, fun _ => ?_⟩
        change (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2
        rw [hVertsCard3, hEdgesCard3, hTrisLen3]
        push_cast
        linarith [hPolyEuler]
  
  
  
  have hLinksZero :
      let K₀ := arrBuildCombMan3 planes R_box chambers_in
      ∀ v : Fin K₀.n, arrRank planes (arrVertOf planes R_box chambers_in v) = 0 →
        let lkTris := (K₀.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
        let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
        IsSimpleGraphConn lkVerts lkTris ∧
        ((∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) := by
    clear hGrid hLinksPos
    rcases hGraph with ⟨_hG1, hG2, _hG3, hG4⟩
    rcases hSpec2 with ⟨hLe_refl, hLe_trans, _hLe_anti, _, _, _,
      _hRkProps, hRankMono, _, _hVerts0, _, _, hUpCube, _, _, hBetween,
      _hD01, hD02, hD13, hD23, hCombBundle⟩
    rcases hSpec3 with ⟨hPoly3, _hPoly2, hCent0⟩
    let chambers_box := @Finset.filter _ (fun τ : ArrSign planes.length => arrRank planes τ = 3)
      (Classical.decPred _) (arrRealizable planes R_box)
    rcases hSpec4 with ⟨hChIn_ne, hChDisj, hChUnion, _, _, _, hBoxConn, hSplitLocal⟩
    change chambers_in ∪ chambers_out = chambers_box at hChUnion
    rcases hBdrySpec with ⟨hActBary, _hFlagCount, _hSimplexChar, _hClause6, _hBdryCarr,
      hBdryVertIff, _hBdryEdgeIff⟩
    have hBoxMem : ∀ τ : ArrSign planes.length,
        τ ∈ chambers_box ↔ (τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3) :=
      fun _ => @Finset.mem_filter _ _ (Classical.decPred _) _ _
    have hChIn_rk3 : ∀ τ ∈ chambers_in, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 :=
      fun τ hτ => (hBoxMem τ).mp (hChUnion ▸ Finset.mem_union_left chambers_out hτ)
    have hChOut_rk3 : ∀ τ ∈ chambers_out, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 :=
      fun τ hτ => (hBoxMem τ).mp (hChUnion ▸ Finset.mem_union_right chambers_in hτ)
    let K₀ := arrBuildCombMan3 planes R_box chambers_in
    let Φ := arrVertOf planes R_box chambers_in
    obtain ⟨hActChar, hΦ_inj, hΦ_img, hPosEq, _, hTetsNodup, _, _, _, _, _, _, hTetFlags, _⟩ :=
      hCombBundle chambers_in hChIn_ne hChIn_rk3
    have hActPre : ∀ σ ∈ arrActiveVerts planes R_box chambers_in, ∃ u : Fin K₀.n, Φ u = σ := by
      intro σ hσ
      rw [← hΦ_img, Finset.mem_image] at hσ
      rcases hσ with ⟨u, _, rfl⟩
      exact ⟨u, rfl⟩
    have hFlagMem : ∀ F, F ∈ arrFlags planes R_box chambers_in ↔
        IsArrFlag4 planes R_box chambers_in F := by
      intro F; simp [arrFlags]
    have hMapRTG : ∀ {β : Type} {r₁ r₂ : β → β → Prop} {x y : β},
        Relation.ReflTransGen r₁ x y → (∀ a b, r₁ a b → r₂ a b) →
        Relation.ReflTransGen r₂ x y := by
      intro β r₁ r₂ x y h hr
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih => exact Relation.ReflTransGen.tail ih (hr _ _ hs)
    have hCrossRTG : ∀ {β : Type} [DecidableEq β] {r : β → β → Prop} (A : Finset β) {x y : β},
        Relation.ReflTransGen r x y → x ∈ A → y ∉ A →
        ∃ a ∈ A, ∃ b, b ∉ A ∧ r a b := by
      intro β _ r A x y h hx hy
      induction h with
      | refl => exact absurd hx hy
      | @tail b c _ hbc ih =>
        by_cases hb : b ∈ A
        · exact ⟨b, hb, c, hy, hbc⟩
        · exact ih hb
    have hSubTriple : ∀ {β : Type} [DecidableEq β] (a b c : β),
        (({a, b} : Finset β) ⊆ {a, b, c}) ∧
        (({b, c} : Finset β) ⊆ {a, b, c}) ∧
        (({a, c} : Finset β) ⊆ {a, b, c}) := by
      intro β _ a b c
      refine ⟨?_, ?_, ?_⟩ <;>
        (intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
    have hSub2Of3 : ∀ {β : Type} [DecidableEq β] {e : Finset β} {a b c : β},
        e.card = 2 → e ⊆ {a, b, c} → e = {a, b} ∨ e = {b, c} ∨ e = {a, c} := by
      intro β _ e a b c he2 hSub
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he2
      have hx := hSub (Finset.mem_insert_self x {y})
      have hy := hSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Finset.pair_comm _ _)
      · exact absurd rfl hxy
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Finset.pair_comm _ _))
      · exact Or.inr (Or.inl (Finset.pair_comm _ _))
      · exact absurd rfl hxy
    have hInter2_12 : ∀ {β : Type} [DecidableEq β] {a b c c' : β},
        a ≠ b → a ≠ c' → b ≠ c' → c ≠ c' →
        (({a, b, c} : Finset β) ∩ {a, b, c'}).card = 2 := by
      intro β _ a b c c' hab hac' hbc' hcc'
      have hEq : ({a, b, c} : Finset β) ∩ {a, b, c'} = {a, b} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h2⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · rcases h2 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hcc'
        · rintro (rfl | rfl) <;> simp
      rw [hEq, Finset.card_pair hab]
    have hInter2_23 : ∀ {β : Type} [DecidableEq β] {a a' b c : β},
        b ≠ c → a' ≠ b → a' ≠ c → a ≠ a' →
        (({a, b, c} : Finset β) ∩ {a', b, c}).card = 2 := by
      intro β _ a a' b c hbc ha'b ha'c haa'
      have hEq : ({a, b, c} : Finset β) ∩ {a', b, c} = {b, c} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h2⟩
          · rcases h2 with rfl | rfl | rfl
            · exact absurd rfl haa'
            · exact Or.inl rfl
            · exact Or.inr rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl) <;> simp
      rw [hEq, Finset.card_pair hbc]
    dsimp only
    intro v hrk0
    let τ₀ := Φ v
    change arrRank planes τ₀ = 0 at hrk0
    have hτ₀_act : τ₀ ∈ arrActiveVerts planes R_box chambers_in := (hPosEq v).1
    have hτ₀_real : τ₀ ∈ arrRealizable planes R_box := ((hActChar τ₀).mp hτ₀_act).1
    have hτ₀_open : arrBary planes R_box τ₀ ∈ openCube3 R_box := (hActBary τ₀ hτ₀_act).1
    have hτ₀_M₀ : arrBary planes R_box τ₀ ∈ M₀ := (hActBary τ₀ hτ₀_act).2
    have hBdryVertV : (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f) ↔
        arrBary planes R_box τ₀ ∈ M₀ \ interior M₀ := by
      rw [hBdryVertIff v]
      change (arrRank planes τ₀ ≤ 2 ∧ arrBary planes R_box τ₀ ∈ M₀ \ interior M₀) ↔ _
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    let M_all := (arrRealizable planes R_box).card
    let eAll : ↥(arrRealizable planes R_box) ≃ Fin M_all := (arrRealizable planes R_box).equivFin
    let ι : ArrSign planes.length → Fin M_all := fun ν =>
      @dite (Fin M_all) (ν ∈ arrRealizable planes R_box) (Classical.propDecidable _)
        (fun h => eAll ⟨ν, h⟩) (fun _ => eAll ⟨τ₀, hτ₀_real⟩)
    have hι_eq : ∀ {ν : ArrSign planes.length} (h : ν ∈ arrRealizable planes R_box),
        ι ν = eAll ⟨ν, h⟩ := by
      intro ν h; dsimp only [ι]; split_ifs; rfl
    have hι_inj : ∀ {ν₁ ν₂ : ArrSign planes.length},
        ν₁ ∈ arrRealizable planes R_box → ν₂ ∈ arrRealizable planes R_box →
        ι ν₁ = ι ν₂ → ν₁ = ν₂ := by
      intro ν₁ ν₂ h₁ h₂ hEq
      rw [hι_eq h₁, hι_eq h₂] at hEq
      exact congrArg Subtype.val (eAll.injective hEq)
    let α : Fin K₀.n → Fin M_all := fun u => ι (Φ u)
    have hα_inj : Function.Injective α := by
      intro u₁ u₂ hEq
      exact hΦ_inj (hι_inj ((hActChar (Φ u₁)).mp (hPosEq u₁).1).1
        ((hActChar (Φ u₂)).mp (hPosEq u₂).1).1 hEq)
    let R := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 1 ∧ arrSignLe τ₀ σ)
      (Classical.decPred _) (arrRealizable planes R_box)
    let S := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 2 ∧ arrSignLe τ₀ σ)
      (Classical.decPred _) (arrRealizable planes R_box)
    let C := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 3 ∧ arrSignLe τ₀ σ)
      (Classical.decPred _) (arrRealizable planes R_box)
    have hEulerRSC : (R.card : ℤ) - (S.card : ℤ) + (C.card : ℤ) = 2 :=
      hCent0 τ₀ hτ₀_real hrk0 hτ₀_open
    have hMemR : ∀ σ, σ ∈ R ↔ σ ∈ arrRealizable planes R_box ∧ arrRank planes σ = 1 ∧ arrSignLe τ₀ σ :=
      fun _ => @Finset.mem_filter _ _ (Classical.decPred _) _ _
    have hMemS : ∀ σ, σ ∈ S ↔ σ ∈ arrRealizable planes R_box ∧ arrRank planes σ = 2 ∧ arrSignLe τ₀ σ :=
      fun _ => @Finset.mem_filter _ _ (Classical.decPred _) _ _
    have hMemC : ∀ σ, σ ∈ C ↔ σ ∈ arrRealizable planes R_box ∧ arrRank planes σ = 3 ∧ arrSignLe τ₀ σ :=
      fun _ => @Finset.mem_filter _ _ (Classical.decPred _) _ _
    have hC_sub_box : C ⊆ chambers_box := by
      intro c hc; exact (hBoxMem c).mpr ⟨((hMemC c).mp hc).1, ((hMemC c).mp hc).2.1⟩
    have hS_open : ∀ τ₂ ∈ S, arrBary planes R_box τ₂ ∈ openCube3 R_box :=
      fun τ₂ h2 => hUpCube τ₀ hτ₀_real τ₂ ((hMemS τ₂).mp h2).1 ((hMemS τ₂).mp h2).2.2 hτ₀_open
    have hR_open : ∀ τ₁ ∈ R, arrBary planes R_box τ₁ ∈ openCube3 R_box :=
      fun τ₁ h1 => hUpCube τ₀ hτ₀_real τ₁ ((hMemR τ₁).mp h1).1 ((hMemR τ₁).mp h1).2.2 hτ₀_open
    have hFill12 : ∀ τ₁ ∈ R, ∀ c ∈ C, arrSignLe τ₁ c → ∃ τ₂ ∈ S, arrSignLe τ₁ τ₂ ∧ arrSignLe τ₂ c := by
      intro τ₁ h1 c hc h1c
      obtain ⟨h1r, hr1, h01⟩ := (hMemR τ₁).mp h1
      obtain ⟨hcr, hr3, _⟩ := (hMemC c).mp hc
      have hlt : arrSignLt τ₁ c := ⟨h1c, fun h => by rw [h, hr3] at hr1; omega⟩
      obtain ⟨τ₂, h2r, h12, h2c, hr2⟩ := hBetween τ₁ h1r c hcr hlt (by omega)
      exact ⟨τ₂, (hMemS τ₂).mpr ⟨h2r, by omega, hLe_trans _ _ _ h01 h12⟩, h12, h2c.1⟩
    have hFill01 : ∀ τ₂ ∈ S, ∃ τ₁ ∈ R, arrSignLe τ₁ τ₂ := by
      intro τ₂ h2
      obtain ⟨h2r, hr2, h02⟩ := (hMemS τ₂).mp h2
      have hlt : arrSignLt τ₀ τ₂ := ⟨h02, fun h => by rw [← h, hrk0] at hr2; omega⟩
      obtain ⟨τ₁, h1r, h01, h12, hr1⟩ := hBetween τ₀ hτ₀_real τ₂ h2r hlt (by omega)
      exact ⟨τ₁, (hMemR τ₁).mpr ⟨h1r, by omega, h01⟩, h12.1⟩
    let R_ι := R.image ι
    let S_ι := S.image ι
    let C_ι := C.image ι
    let V_all := R_ι ∪ (S_ι ∪ C_ι)
    have hImgCardOnReal : ∀ (X : Finset (ArrSign planes.length)),
        (∀ x ∈ X, x ∈ arrRealizable planes R_box) → (X.image ι).card = X.card := by
      intro X hX
      exact Finset.card_image_of_injOn fun a ha b hb hEq =>
        hι_inj (hX a (Finset.mem_coe.mp ha)) (hX b (Finset.mem_coe.mp hb)) hEq
    have hDisjByRk : ∀ {X Y : Finset (ArrSign planes.length)} {rx ry : ℕ},
        rx ≠ ry →
        (∀ x ∈ X, x ∈ arrRealizable planes R_box ∧ arrRank planes x = rx) →
        (∀ y ∈ Y, y ∈ arrRealizable planes R_box ∧ arrRank planes y = ry) →
        Disjoint (X.image ι) (Y.image ι) := by
      intro X Y rx ry hne hX hY
      rw [Finset.disjoint_left]
      intro z hzX hzY
      rcases Finset.mem_image.mp hzX with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hzY with ⟨y, hy, hEq⟩
      have hxy := hι_inj (hX x hx).1 (hY y hy).1 hEq.symm
      exact hne ((hX x hx).2.symm.trans (hxy ▸ (hY y hy).2))
    have hDisjRS : Disjoint R_ι S_ι := hDisjByRk (by omega)
      (fun x hx => ⟨((hMemR x).mp hx).1, ((hMemR x).mp hx).2.1⟩)
      (fun y hy => ⟨((hMemS y).mp hy).1, ((hMemS y).mp hy).2.1⟩)
    have hDisjRC : Disjoint R_ι C_ι := hDisjByRk (by omega)
      (fun x hx => ⟨((hMemR x).mp hx).1, ((hMemR x).mp hx).2.1⟩)
      (fun y hy => ⟨((hMemC y).mp hy).1, ((hMemC y).mp hy).2.1⟩)
    have hDisjSC : Disjoint S_ι C_ι := hDisjByRk (by omega)
      (fun x hx => ⟨((hMemS x).mp hx).1, ((hMemS x).mp hx).2.1⟩)
      (fun y hy => ⟨((hMemC y).mp hy).1, ((hMemC y).mp hy).2.1⟩)
    have hVall_card : V_all.card = R.card + S.card + C.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hDisjRS, hDisjRC⟩),
        Finset.card_union_of_disjoint hDisjSC,
        hImgCardOnReal R (fun x hx => ((hMemR x).mp hx).1),
        hImgCardOnReal S (fun x hx => ((hMemS x).mp hx).1),
        hImgCardOnReal C (fun x hx => ((hMemC x).mp hx).1), Nat.add_assoc]
    let T_all := ((R ×ˢ S) ×ˢ C).filter (fun q =>
      @decide (arrSignLe q.1.1 q.1.2 ∧ arrSignLe q.1.2 q.2) (Classical.propDecidable _))
    let triOf : (ArrSign planes.length × ArrSign planes.length) × ArrSign planes.length →
        Finset (Fin M_all) :=
      fun q => {ι q.1.1, ι q.1.2, ι q.2}
    have hMemTall : ∀ q, q ∈ T_all ↔
        q.1.1 ∈ R ∧ q.1.2 ∈ S ∧ q.2 ∈ C ∧ arrSignLe q.1.1 q.1.2 ∧ arrSignLe q.1.2 q.2 := by
      intro ⟨⟨a, b⟩, c⟩
      simp only [T_all, Finset.mem_filter, Finset.mem_product,
        @decide_eq_true_eq _ (Classical.propDecidable _), and_assoc]
    have hTriCard3 : ∀ q ∈ T_all, (triOf q).card = 3 ∧ triOf q ⊆ V_all := by
      intro ⟨⟨a, b⟩, c⟩ hq
      obtain ⟨haR, hbS, hcC, _, _⟩ := (hMemTall _).mp hq
      have ha_ι : ι a ∈ R_ι := Finset.mem_image_of_mem ι haR
      have hb_ι : ι b ∈ S_ι := Finset.mem_image_of_mem ι hbS
      have hc_ι : ι c ∈ C_ι := Finset.mem_image_of_mem ι hcC
      have hab : ι a ≠ ι b := fun h => Finset.disjoint_left.mp hDisjRS ha_ι (h ▸ hb_ι)
      have hac : ι a ≠ ι c := fun h => Finset.disjoint_left.mp hDisjRC ha_ι (h ▸ hc_ι)
      have hbc : ι b ≠ ι c := fun h => Finset.disjoint_left.mp hDisjSC hb_ι (h ▸ hc_ι)
      refine ⟨by simp [triOf, hab, hac, hbc], ?_⟩
      intro z hz
      simp only [triOf, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_union_left _ ha_ι
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hb_ι)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hc_ι)
    have hTriMemIff : ∀ {q}, q ∈ T_all →
        (∀ {x}, x ∈ R → (ι x ∈ triOf q ↔ x = q.1.1)) ∧
        (∀ {y}, y ∈ S → (ι y ∈ triOf q ↔ y = q.1.2)) ∧
        (∀ {z}, z ∈ C → (ι z ∈ triOf q ↔ z = q.2)) := by
      intro ⟨⟨a, b⟩, c⟩ hq
      obtain ⟨haR, hbS, hcC, _, _⟩ := (hMemTall _).mp hq
      dsimp only at haR hbS hcC
      refine ⟨?_, ?_, ?_⟩
      · intro x hxR
        simp only [triOf, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h)
          · exact hι_inj ((hMemR x).mp hxR).1 ((hMemR a).mp haR).1 h
          · exfalso; exact Finset.disjoint_left.mp hDisjRS (Finset.mem_image_of_mem ι hxR) (h ▸ Finset.mem_image_of_mem ι hbS)
          · exfalso; exact Finset.disjoint_left.mp hDisjRC (Finset.mem_image_of_mem ι hxR) (h ▸ Finset.mem_image_of_mem ι hcC)
        · rintro rfl; exact Or.inl rfl
      · intro y hyS
        simp only [triOf, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h)
          · exact absurd h fun h' => Finset.disjoint_left.mp hDisjRS (Finset.mem_image_of_mem ι haR) (h' ▸ Finset.mem_image_of_mem ι hyS)
          · exact hι_inj ((hMemS y).mp hyS).1 ((hMemS b).mp hbS).1 h
          · exact absurd h fun h' => Finset.disjoint_left.mp hDisjSC (Finset.mem_image_of_mem ι hyS) (h' ▸ Finset.mem_image_of_mem ι hcC)
        · rintro rfl; exact Or.inr (Or.inl rfl)
      · intro z hzC
        simp only [triOf, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h)
          · exact absurd h fun h' => Finset.disjoint_left.mp hDisjRC (Finset.mem_image_of_mem ι haR) (h' ▸ Finset.mem_image_of_mem ι hzC)
          · exact absurd h fun h' => Finset.disjoint_left.mp hDisjSC (Finset.mem_image_of_mem ι hbS) (h' ▸ Finset.mem_image_of_mem ι hzC)
          · exact hι_inj ((hMemC z).mp hzC).1 ((hMemC c).mp hcC).1 h
        · rintro rfl; exact Or.inr (Or.inr rfl)
    have hTriInj : ∀ {q₁ q₂}, q₁ ∈ T_all → q₂ ∈ T_all → triOf q₁ = triOf q₂ → q₁ = q₂ := by
      intro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩ hq₁ hq₂ hEq
      obtain ⟨ha₁, hb₁, hc₁, _, _⟩ := (hMemTall _).mp hq₁
      have hma : ι a₁ ∈ triOf ((a₂, b₂), c₂) := hEq ▸ Finset.mem_insert_self _ _
      have hmb : ι b₁ ∈ triOf ((a₂, b₂), c₂) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hmc : ι c₁ ∈ triOf ((a₂, b₂), c₂) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact Prod.ext
        (Prod.ext (((hTriMemIff hq₂).1 ha₁).mp hma) (((hTriMemIff hq₂).2.1 hb₁).mp hmb))
        (((hTriMemIff hq₂).2.2 hc₁).mp hmc)
    have hTall_card : T_all.card = 4 * S.card := by
      have hBiU : T_all = S.biUnion (fun τ₂ =>
          ((@Finset.filter _ (fun τ₁ : ArrSign planes.length =>
              arrRank planes τ₁ = 1 ∧ arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂)
              (Classical.decPred _) (arrRealizable planes R_box)) ×ˢ
           (@Finset.filter _ (fun τ₃ : ArrSign planes.length =>
              arrRank planes τ₃ = 3 ∧ arrSignLe τ₂ τ₃)
              (Classical.decPred _) (arrRealizable planes R_box))).image
            (fun p => ((p.1, τ₂), p.2))) := by
        ext ⟨⟨a, b⟩, c⟩
        simp only [T_all, R, S, C, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_product, Prod.exists, Prod.mk.injEq,
          @Finset.mem_filter _ _ (Classical.decPred _),
          @decide_eq_true_eq _ (Classical.propDecidable _)]
        constructor
        · rintro ⟨⟨⟨⟨har, hr1, h0a⟩, ⟨hbr, hr2, h0b⟩⟩, ⟨hcr, hr3, _⟩⟩, hab, hbc⟩
          exact ⟨b, ⟨hbr, hr2, h0b⟩, a, c, ⟨⟨har, hr1, h0a, hab⟩, ⟨hcr, hr3, hbc⟩⟩,
            ⟨rfl, rfl⟩, rfl⟩
        · rintro ⟨b', ⟨hbr, hr2, h0b⟩, a', c', ⟨⟨har, hr1, h0a, hab⟩, ⟨hcr, hr3, hbc⟩⟩,
            ⟨rfl, rfl⟩, rfl⟩
          exact ⟨⟨⟨⟨har, hr1, h0a⟩, ⟨hbr, hr2, h0b⟩⟩, ⟨hcr, hr3, hLe_trans _ _ _ h0b hbc⟩⟩,
            hab, hbc⟩
      rw [hBiU, Finset.card_biUnion]
      · have hSum4 : ∑ τ₂ ∈ S, (((@Finset.filter _ (fun τ₁ : ArrSign planes.length =>
            arrRank planes τ₁ = 1 ∧ arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂)
            (Classical.decPred _) (arrRealizable planes R_box)) ×ˢ
          (@Finset.filter _ (fun τ₃ : ArrSign planes.length =>
            arrRank planes τ₃ = 3 ∧ arrSignLe τ₂ τ₃)
            (Classical.decPred _) (arrRealizable planes R_box))).image
          (fun p => ((p.1, τ₂), p.2))).card = ∑ _τ₂ ∈ S, 4 := by
          refine Finset.sum_congr rfl fun τ₂ h2S => ?_
          obtain ⟨h2r, hr2, h02⟩ := (hMemS τ₂).mp h2S
          rw [Finset.card_image_of_injective _ (fun _ _ h =>
            Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2),
            Finset.card_product, hD02 τ₀ hτ₀_real τ₂ h2r hrk0 hr2 h02,
            hD23 τ₂ h2r hr2 (hS_open τ₂ h2S)]
        rw [hSum4, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro x₁ _ x₂ _ hne
        refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => ?_
        rcases Finset.mem_image.mp hq₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hq₂ with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj (Prod.mk.inj hEq).1).2.symm
    let E_all := (Finset.univ : Finset (Finset (Fin M_all))).filter
      (fun e => e.card = 2 ∧ ∃ q ∈ T_all, e ⊆ triOf q)
    let P12_all := (R ×ˢ S).filter (fun p => @decide (arrSignLe p.1 p.2) (Classical.propDecidable _))
    let P23_all := (S ×ˢ C).filter (fun p => @decide (arrSignLe p.1 p.2) (Classical.propDecidable _))
    let P13_all := (R ×ˢ C).filter (fun p => @decide (arrSignLe p.1 p.2) (Classical.propDecidable _))
    let pairΙ : ArrSign planes.length × ArrSign planes.length → Finset (Fin M_all) :=
      fun p => {ι p.1, ι p.2}
    have hP12_card : P12_all.card = 2 * S.card := by
      have hEq : P12_all = S.biUnion (fun τ₂ =>
          (@Finset.filter _ (fun τ₁ : ArrSign planes.length =>
            arrRank planes τ₁ = 1 ∧ arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂)
            (Classical.decPred _) (arrRealizable planes R_box)).image (fun τ₁ => (τ₁, τ₂))) := by
        ext ⟨a, b⟩
        simp only [P12_all, R, S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_product, Prod.mk.injEq, @Finset.mem_filter _ _ (Classical.decPred _),
          @decide_eq_true_eq _ (Classical.propDecidable _)]
        constructor
        · rintro ⟨⟨⟨har, hr1, h0a⟩, hb⟩, hab⟩
          exact ⟨b, hb, a, ⟨har, hr1, h0a, hab⟩, rfl, rfl⟩
        · rintro ⟨b', hb, a', ⟨har, hr1, h0a, hab⟩, rfl, rfl⟩
          exact ⟨⟨⟨har, hr1, h0a⟩, hb⟩, hab⟩
      rw [hEq, Finset.card_biUnion]
      · have hS : ∑ τ₂ ∈ S, ((@Finset.filter _ (fun τ₁ : ArrSign planes.length =>
            arrRank planes τ₁ = 1 ∧ arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂)
            (Classical.decPred _) (arrRealizable planes R_box)).image (fun τ₁ => (τ₁, τ₂))).card =
            ∑ _τ₂ ∈ S, 2 := by
          refine Finset.sum_congr rfl fun τ₂ h2S => ?_
          obtain ⟨h2r, hr2, h02⟩ := (hMemS τ₂).mp h2S
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
            hD02 τ₀ hτ₀_real τ₂ h2r hrk0 hr2 h02]
        rw [hS, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro x₁ _ x₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).2.symm
    have hP23_card : P23_all.card = 2 * S.card := by
      have hEq : P23_all = S.biUnion (fun τ₂ =>
          (@Finset.filter _ (fun τ₃ : ArrSign planes.length =>
            arrRank planes τ₃ = 3 ∧ arrSignLe τ₂ τ₃)
            (Classical.decPred _) (arrRealizable planes R_box)).image (fun τ₃ => (τ₂, τ₃))) := by
        ext ⟨b, c⟩
        simp only [P23_all, S, C, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_product, Prod.mk.injEq, @Finset.mem_filter _ _ (Classical.decPred _),
          @decide_eq_true_eq _ (Classical.propDecidable _)]
        constructor
        · rintro ⟨⟨hb, ⟨hcr, hr3, _⟩⟩, hbc⟩
          exact ⟨b, hb, c, ⟨hcr, hr3, hbc⟩, rfl, rfl⟩
        · rintro ⟨b', ⟨hbr, hr2, h0b⟩, c', ⟨hcr, hr3, hbc⟩, rfl, rfl⟩
          exact ⟨⟨⟨hbr, hr2, h0b⟩, ⟨hcr, hr3, hLe_trans _ _ _ h0b hbc⟩⟩, hbc⟩
      rw [hEq, Finset.card_biUnion]
      · have hS : ∑ τ₂ ∈ S, ((@Finset.filter _ (fun τ₃ : ArrSign planes.length =>
            arrRank planes τ₃ = 3 ∧ arrSignLe τ₂ τ₃)
            (Classical.decPred _) (arrRealizable planes R_box)).image (fun τ₃ => (τ₂, τ₃))).card =
            ∑ _τ₂ ∈ S, 2 := by
          refine Finset.sum_congr rfl fun τ₂ h2S => ?_
          obtain ⟨h2r, hr2, _⟩ := (hMemS τ₂).mp h2S
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            hD23 τ₂ h2r hr2 (hS_open τ₂ h2S)]
        rw [hS, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro x₁ _ x₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
    have hP13_card : P13_all.card = 2 * S.card := by
      have h2 : 2 * P13_all.card = T_all.card := by
        have hEq : T_all = P13_all.biUnion (fun p =>
            (@Finset.filter _ (fun τ₂ : ArrSign planes.length =>
              arrRank planes τ₂ = 2 ∧ arrSignLe p.1 τ₂ ∧ arrSignLe τ₂ p.2)
              (Classical.decPred _) (arrRealizable planes R_box)).image
              (fun τ₂ => ((p.1, τ₂), p.2))) := by
          ext ⟨⟨a, b⟩, c⟩
          simp only [T_all, P13_all, R, S, C, Finset.mem_filter, Finset.mem_biUnion,
            Finset.mem_image, Finset.mem_product, Prod.exists, Prod.mk.injEq,
            @Finset.mem_filter _ _ (Classical.decPred _),
            @decide_eq_true_eq _ (Classical.propDecidable _)]
          constructor
          · rintro ⟨⟨⟨ha, ⟨hbr, hr2, _⟩⟩, hc⟩, hab, hbc⟩
            exact ⟨a, c, ⟨⟨ha, hc⟩, hLe_trans _ _ _ hab hbc⟩, b, ⟨hbr, hr2, hab, hbc⟩, ⟨rfl, rfl⟩, rfl⟩
          · rintro ⟨a', c', ⟨⟨⟨har, hr1, h0a⟩, hc⟩, _⟩, b', ⟨hbr, hr2, hab, hbc⟩, ⟨rfl, rfl⟩, rfl⟩
            exact ⟨⟨⟨⟨har, hr1, h0a⟩, ⟨hbr, hr2, hLe_trans _ _ _ h0a hab⟩⟩, hc⟩, hab, hbc⟩
        rw [hEq, Finset.card_biUnion]
        · have hS : ∑ p ∈ P13_all, ((@Finset.filter _ (fun τ₂ : ArrSign planes.length =>
              arrRank planes τ₂ = 2 ∧ arrSignLe p.1 τ₂ ∧ arrSignLe τ₂ p.2)
              (Classical.decPred _) (arrRealizable planes R_box)).image
              (fun τ₂ => ((p.1, τ₂), p.2))).card = ∑ _p ∈ P13_all, 2 := by
            refine Finset.sum_congr rfl fun ⟨a, c⟩ hp => ?_
            obtain ⟨hp_pr, hac⟩ := Finset.mem_filter.mp hp
            obtain ⟨haR, hcC⟩ := Finset.mem_product.mp hp_pr
            rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hac
            obtain ⟨har, hr1, _⟩ := (hMemR a).mp haR
            obtain ⟨hcr, hr3, _⟩ := (hMemC c).mp hcC
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2),
              hD13 a har c hcr hr1 hr3 hac]
          rw [hS, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro p₁ _ p₂ _ hne
          refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => ?_
          rcases Finset.mem_image.mp hq₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hq₂ with ⟨_, _, hEq⟩
          exact hne (Prod.ext (Prod.mk.inj (Prod.mk.inj hEq).1).1 (Prod.mk.inj hEq).2).symm
      omega
    have hPairΙInj : ∀ {X Y : Finset (ArrSign planes.length)},
        Disjoint (X.image ι) (Y.image ι) →
        (∀ x ∈ X, x ∈ arrRealizable planes R_box) →
        (∀ y ∈ Y, y ∈ arrRealizable planes R_box) →
        ∀ P_s : Finset (ArrSign planes.length × ArrSign planes.length),
        (∀ p ∈ P_s, p.1 ∈ X ∧ p.2 ∈ Y) →
        (P_s.image pairΙ).card = P_s.card := by
      intro X Y hDisj hX hY P_s hSubP
      refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq => ?_
      rw [Finset.mem_coe] at hp₁ hp₂
      dsimp only [pairΙ] at hEq
      obtain ⟨hx₁, hy₁⟩ := hSubP p₁ hp₁
      obtain ⟨hx₂, hy₂⟩ := hSubP p₂ hp₂
      have hm1 : ι p₁.1 ∈ ({ι p₂.1, ι p₂.2} : Finset _) := hEq ▸ Finset.mem_insert_self _ _
      have hm2 : ι p₁.2 ∈ ({ι p₂.1, ι p₂.2} : Finset _) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      have h1 : p₁.1 = p₂.1 := by
        rcases hm1 with h | h
        · exact hι_inj (hX _ hx₁) (hX _ hx₂) h
        · exfalso; exact Finset.disjoint_left.mp hDisj
            (Finset.mem_image_of_mem ι hx₁) (h ▸ Finset.mem_image_of_mem ι hy₂)
      have h2 : p₁.2 = p₂.2 := by
        rcases hm2 with h | h
        · exfalso; exact Finset.disjoint_left.mp hDisj
            (Finset.mem_image_of_mem ι hx₂) (h.symm ▸ Finset.mem_image_of_mem ι hy₁)
        · exact hι_inj (hY _ hy₁) (hY _ hy₂) h
      exact Prod.ext h1 h2
    have hEall_eq : E_all = (P12_all.image pairΙ) ∪ ((P23_all.image pairΙ) ∪ (P13_all.image pairΙ)) := by
      ext e
      simp only [E_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      constructor
      · rintro ⟨he2, ⟨⟨a, b⟩, c⟩, hq, hSub⟩
        obtain ⟨haR, hbS, hcC, hab, hbc⟩ := (hMemTall _).mp hq
        dsimp only at haR hbS hcC hab hbc
        rcases hSub2Of3 he2 hSub with rfl | rfl | rfl
        · exact Or.inl ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haR, hbS⟩,
            @decide_eq_true _ (Classical.propDecidable _) hab⟩, rfl⟩
        · exact Or.inr (Or.inl ⟨(b, c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbS, hcC⟩,
            @decide_eq_true _ (Classical.propDecidable _) hbc⟩, rfl⟩)
        · exact Or.inr (Or.inr ⟨(a, c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haR, hcC⟩,
            @decide_eq_true _ (Classical.propDecidable _) (hLe_trans _ _ _ hab hbc)⟩, rfl⟩)
      · rintro (⟨⟨a, b⟩, hp, rfl⟩ | ⟨⟨b, c⟩, hp, rfl⟩ | ⟨⟨a, c⟩, hp, rfl⟩)
        · obtain ⟨hp_pr, hab⟩ := Finset.mem_filter.mp hp
          obtain ⟨haR, hbS⟩ := Finset.mem_product.mp hp_pr
          dsimp only at haR hbS hab
          rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hab
          have hne : ι a ≠ ι b := fun h => Finset.disjoint_left.mp hDisjRS
            (Finset.mem_image_of_mem ι haR) (h ▸ Finset.mem_image_of_mem ι hbS)
          obtain ⟨c_box, hc_box, hbc⟩ :=
            (hBoxConn b ((hMemS b).mp hbS).1 (by have := ((hMemS b).mp hbS).2.1; omega) (hS_open b hbS)).1
          have hcC : c_box ∈ C := (hMemC c_box).mpr ⟨((hBoxMem c_box).mp hc_box).1,
            ((hBoxMem c_box).mp hc_box).2, hLe_trans _ _ _ ((hMemS b).mp hbS).2.2 hbc⟩
          exact ⟨Finset.card_pair hne, ((a, b), c_box),
            (hMemTall _).mpr ⟨haR, hbS, hcC, hab, hbc⟩, (hSubTriple (ι a) (ι b) (ι c_box)).1⟩
        · obtain ⟨hp_pr, hbc⟩ := Finset.mem_filter.mp hp
          obtain ⟨hbS, hcC⟩ := Finset.mem_product.mp hp_pr
          dsimp only at hbS hcC hbc
          rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hbc
          have hne : ι b ≠ ι c := fun h => Finset.disjoint_left.mp hDisjSC
            (Finset.mem_image_of_mem ι hbS) (h ▸ Finset.mem_image_of_mem ι hcC)
          obtain ⟨a, haR, hab⟩ := hFill01 b hbS
          exact ⟨Finset.card_pair hne, ((a, b), c),
            (hMemTall _).mpr ⟨haR, hbS, hcC, hab, hbc⟩, (hSubTriple (ι a) (ι b) (ι c)).2.1⟩
        · obtain ⟨hp_pr, hac⟩ := Finset.mem_filter.mp hp
          obtain ⟨haR, hcC⟩ := Finset.mem_product.mp hp_pr
          dsimp only at haR hcC hac
          rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hac
          have hne : ι a ≠ ι c := fun h => Finset.disjoint_left.mp hDisjRC
            (Finset.mem_image_of_mem ι haR) (h ▸ Finset.mem_image_of_mem ι hcC)
          obtain ⟨b, hbS, hab, hbc⟩ := hFill12 a haR c hcC hac
          exact ⟨Finset.card_pair hne, ((a, b), c),
            (hMemTall _).mpr ⟨haR, hbS, hcC, hab, hbc⟩, (hSubTriple (ι a) (ι b) (ι c)).2.2⟩
    have hEall_card : E_all.card = 6 * S.card := by
      have hDisj12_2313 : Disjoint (P12_all.image pairΙ) ((P23_all.image pairΙ) ∪ (P13_all.image pairΙ)) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨⟨a, b⟩, hp1, rfl⟩
        obtain ⟨haR, hbS⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
        dsimp only at haR hbS
        rcases Finset.mem_union.mp he2 with h23 | h13
        · rcases Finset.mem_image.mp h23 with ⟨⟨b', c'⟩, hp2, hEq⟩
          dsimp only [pairΙ] at hEq
          obtain ⟨hb'S, hc'C⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
          dsimp only at hb'S hc'C
          have hm : ι c' ∈ ({ι a, ι b} : Finset _) :=
            hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Finset.disjoint_left.mp hDisjRC (Finset.mem_image_of_mem ι haR) (h.symm ▸ Finset.mem_image_of_mem ι hc'C)
          · exact Finset.disjoint_left.mp hDisjSC (Finset.mem_image_of_mem ι hbS) (h.symm ▸ Finset.mem_image_of_mem ι hc'C)
        · rcases Finset.mem_image.mp h13 with ⟨⟨a', c'⟩, hp2, hEq⟩
          dsimp only [pairΙ] at hEq
          obtain ⟨ha'R, hc'C⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
          dsimp only at ha'R hc'C
          have hm : ι c' ∈ ({ι a, ι b} : Finset _) :=
            hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Finset.disjoint_left.mp hDisjRC (Finset.mem_image_of_mem ι haR) (h.symm ▸ Finset.mem_image_of_mem ι hc'C)
          · exact Finset.disjoint_left.mp hDisjSC (Finset.mem_image_of_mem ι hbS) (h.symm ▸ Finset.mem_image_of_mem ι hc'C)
      have hDisj23_13 : Disjoint (P23_all.image pairΙ) (P13_all.image pairΙ) := by
        rw [Finset.disjoint_left]
        intro e h23 h13
        rcases Finset.mem_image.mp h23 with ⟨⟨b, c⟩, hp1, rfl⟩
        obtain ⟨hbS, hcC⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
        dsimp only at hbS hcC
        rcases Finset.mem_image.mp h13 with ⟨⟨a', c'⟩, hp2, hEq⟩
        dsimp only [pairΙ] at hEq
        obtain ⟨ha'R, _⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
        dsimp only at ha'R
        have hm : ι a' ∈ ({ι b, ι c} : Finset _) := hEq ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact Finset.disjoint_left.mp hDisjRS (Finset.mem_image_of_mem ι ha'R) (h ▸ Finset.mem_image_of_mem ι hbS)
        · exact Finset.disjoint_left.mp hDisjRC (Finset.mem_image_of_mem ι ha'R) (h ▸ Finset.mem_image_of_mem ι hcC)
      rw [hEall_eq, Finset.card_union_of_disjoint hDisj12_2313,
        Finset.card_union_of_disjoint hDisj23_13,
        hPairΙInj hDisjRS (fun x hx => ((hMemR x).mp hx).1) (fun y hy => ((hMemS y).mp hy).1)
          P12_all (fun _ hp => Finset.mem_product.mp (Finset.mem_filter.mp hp).1),
        hPairΙInj hDisjSC (fun x hx => ((hMemS x).mp hx).1) (fun y hy => ((hMemC y).mp hy).1)
          P23_all (fun _ hp => Finset.mem_product.mp (Finset.mem_filter.mp hp).1),
        hPairΙInj hDisjRC (fun x hx => ((hMemR x).mp hx).1) (fun y hy => ((hMemC y).mp hy).1)
          P13_all (fun _ hp => Finset.mem_product.mp (Finset.mem_filter.mp hp).1),
        hP12_card, hP23_card, hP13_card]
      omega
    have hTallEdgeMult2 : ∀ e : Finset (Fin M_all), e.card = 2 →
        (∃ q₀ ∈ T_all, e ⊆ triOf q₀) →
        (T_all.filter (fun q => e ⊆ triOf q)).card = 2 := by
      intro e he2 ⟨⟨⟨a₀, b₀⟩, c₀⟩, hq₀, hSub₀⟩
      obtain ⟨ha₀R, hb₀S, hc₀C, hab₀, hbc₀⟩ := (hMemTall _).mp hq₀
      dsimp only at ha₀R hb₀S hc₀C hab₀ hbc₀
      rcases hSub2Of3 he2 hSub₀ with rfl | rfl | rfl
      · have hSetEq : T_all.filter (fun q => ({ι a₀, ι b₀} : Finset _) ⊆ triOf q) =
            (@Finset.filter _ (fun τ₃ : ArrSign planes.length =>
              arrRank planes τ₃ = 3 ∧ arrSignLe b₀ τ₃)
              (Classical.decPred _) (arrRealizable planes R_box)).image
              (fun c => ((a₀, b₀), c)) := by
          ext ⟨⟨a, b⟩, c⟩
          simp only [Finset.mem_filter, Finset.mem_image, @Finset.mem_filter _ _ (Classical.decPred _),
            Prod.mk.injEq]
          constructor
          · rintro ⟨hq, hSub⟩
            obtain ⟨_, _, hcC, _, hbc⟩ := (hMemTall _).mp hq
            dsimp only at hcC hbc
            have ha_eq : a₀ = a := ((hTriMemIff hq).1 ha₀R).mp (hSub (Finset.mem_insert_self _ _))
            have hb_eq : b₀ = b := ((hTriMemIff hq).2.1 hb₀S).mp (hSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            exact ⟨c, ⟨((hMemC c).mp hcC).1, ((hMemC c).mp hcC).2.1, hb_eq ▸ hbc⟩, ⟨ha_eq, hb_eq⟩, rfl⟩
          · rintro ⟨c', ⟨hcr, hr3, hb₀c'⟩, ⟨rfl, rfl⟩, rfl⟩
            have hcC : c' ∈ C := (hMemC c').mpr ⟨hcr, hr3, hLe_trans _ _ _ ((hMemS b₀).mp hb₀S).2.2 hb₀c'⟩
            exact ⟨(hMemTall _).mpr ⟨ha₀R, hb₀S, hcC, hab₀, hb₀c'⟩, (hSubTriple (ι a₀) (ι b₀) (ι c')).1⟩
        rw [hSetEq, Finset.card_image_of_injective _ (fun c₁ c₂ h => (Prod.mk.inj h).2),
          hD23 b₀ ((hMemS b₀).mp hb₀S).1 ((hMemS b₀).mp hb₀S).2.1 (hS_open b₀ hb₀S)]
      · have hSetEq : T_all.filter (fun q => ({ι b₀, ι c₀} : Finset _) ⊆ triOf q) =
            (@Finset.filter _ (fun τ₁ : ArrSign planes.length =>
              arrRank planes τ₁ = 1 ∧ arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ b₀)
              (Classical.decPred _) (arrRealizable planes R_box)).image
              (fun a => ((a, b₀), c₀)) := by
          ext ⟨⟨a, b⟩, c⟩
          simp only [Finset.mem_filter, Finset.mem_image, @Finset.mem_filter _ _ (Classical.decPred _),
            Prod.mk.injEq]
          constructor
          · rintro ⟨hq, hSub⟩
            obtain ⟨haR, _, _, hab, _⟩ := (hMemTall _).mp hq
            dsimp only at haR hab
            have hb_eq : b₀ = b := ((hTriMemIff hq).2.1 hb₀S).mp (hSub (Finset.mem_insert_self _ _))
            have hc_eq : c₀ = c := ((hTriMemIff hq).2.2 hc₀C).mp (hSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            exact ⟨a, ⟨((hMemR a).mp haR).1, ((hMemR a).mp haR).2.1, ((hMemR a).mp haR).2.2, hb_eq.symm ▸ hab⟩,
              ⟨rfl, hb_eq⟩, hc_eq⟩
          · rintro ⟨a', ⟨har, hr1, h0a', ha'b₀⟩, ⟨rfl, rfl⟩, rfl⟩
            exact ⟨(hMemTall _).mpr ⟨(hMemR a').mpr ⟨har, hr1, h0a'⟩, hb₀S, hc₀C, ha'b₀, hbc₀⟩,
              (hSubTriple (ι a') (ι b₀) (ι c₀)).2.1⟩
        rw [hSetEq, Finset.card_image_of_injective _ (fun a₁ a₂ h => (Prod.mk.inj (Prod.mk.inj h).1).1),
          hD02 τ₀ hτ₀_real b₀ ((hMemS b₀).mp hb₀S).1 hrk0 ((hMemS b₀).mp hb₀S).2.1 ((hMemS b₀).mp hb₀S).2.2]
      · have hSetEq : T_all.filter (fun q => ({ι a₀, ι c₀} : Finset _) ⊆ triOf q) =
            (@Finset.filter _ (fun τ₂ : ArrSign planes.length =>
              arrRank planes τ₂ = 2 ∧ arrSignLe a₀ τ₂ ∧ arrSignLe τ₂ c₀)
              (Classical.decPred _) (arrRealizable planes R_box)).image
              (fun b => ((a₀, b), c₀)) := by
          ext ⟨⟨a, b⟩, c⟩
          simp only [Finset.mem_filter, Finset.mem_image, @Finset.mem_filter _ _ (Classical.decPred _),
            Prod.mk.injEq]
          constructor
          · rintro ⟨hq, hSub⟩
            obtain ⟨_, hbS, _, hab, hbc⟩ := (hMemTall _).mp hq
            dsimp only at hbS hab hbc
            have ha_eq : a₀ = a := ((hTriMemIff hq).1 ha₀R).mp (hSub (Finset.mem_insert_self _ _))
            have hc_eq : c₀ = c := ((hTriMemIff hq).2.2 hc₀C).mp (hSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            exact ⟨b, ⟨((hMemS b).mp hbS).1, ((hMemS b).mp hbS).2.1, ha_eq ▸ hab, hc_eq.symm ▸ hbc⟩,
              ⟨ha_eq, rfl⟩, hc_eq⟩
          · rintro ⟨b', ⟨hbr, hr2, ha₀b', hb'c₀⟩, ⟨rfl, rfl⟩, rfl⟩
            have hbS : b' ∈ S := (hMemS b').mpr ⟨hbr, hr2, hLe_trans _ _ _ ((hMemR a₀).mp ha₀R).2.2 ha₀b'⟩
            exact ⟨(hMemTall _).mpr ⟨ha₀R, hbS, hc₀C, ha₀b', hb'c₀⟩,
              (hSubTriple (ι a₀) (ι b') (ι c₀)).2.2⟩
        rw [hSetEq, Finset.card_image_of_injective _ (fun b₁ b₂ h => (Prod.mk.inj (Prod.mk.inj h).1).2),
          hD13 a₀ ((hMemR a₀).mp ha₀R).1 c₀ ((hMemC c₀).mp hc₀C).1
            ((hMemR a₀).mp ha₀R).2.1 ((hMemC c₀).mp hc₀C).2.1 (hLe_trans _ _ _ hab₀ hbc₀)]
    have hInter2_13 : ∀ {β : Type} [DecidableEq β] {a b b' c : β},
        a ≠ c → a ≠ b' → b' ≠ c → b ≠ b' →
        (({a, b, c} : Finset β) ∩ {a, b', c}).card = 2 := by
      intro β _ a b b' c hac hab' hb'c hbb'
      have hEq : ({a, b, c} : Finset β) ∩ {a, b', c} = {a, c} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h2⟩
          · exact Or.inl rfl
          · rcases h2 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd rfl hbb'
            · exact Or.inr rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl) <;> simp
      rw [hEq, Finset.card_pair hac]
    let T_sub (chSet : Finset (ArrSign planes.length)) :=
      T_all.filter (fun q => @decide (q.2 ∈ chSet) (Classical.propDecidable _))
    let trisOf (chSet : Finset (ArrSign planes.length)) : List (Finset (Fin M_all)) :=
      (T_sub chSet).toList.map triOf
    let vertsOf (chSet : Finset (ArrSign planes.length)) : Finset (Fin M_all) :=
      Finset.univ.filter (fun w => ∃ f ∈ trisOf chSet, w ∈ f)
    let edgesOf (chSet : Finset (ArrSign planes.length)) : Finset (Finset (Fin M_all)) :=
      (Finset.univ : Finset (Finset (Fin M_all))).filter
        (fun e => e.card = 2 ∧ ∃ f ∈ trisOf chSet, e ⊆ f)
    have hMemTsub : ∀ chSet q, q ∈ T_sub chSet ↔ q ∈ T_all ∧ q.2 ∈ chSet := by
      intro chSet q
      simp only [T_sub, Finset.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)]
    have hTrisOfNodup : ∀ chSet, (trisOf chSet).Nodup := by
      intro chSet
      refine List.Nodup.map_on ?_ (Finset.nodup_toList _)
      intro q₁ hq₁ q₂ hq₂ hEq
      rw [Finset.mem_toList] at hq₁ hq₂
      exact hTriInj ((hMemTsub chSet q₁).mp hq₁).1 ((hMemTsub chSet q₂).mp hq₂).1 hEq
    have hTrisOfMem : ∀ chSet f, f ∈ trisOf chSet ↔ ∃ q ∈ T_sub chSet, f = triOf q := by
      intro chSet f
      simp only [trisOf, List.mem_map, Finset.mem_toList]
      exact ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, h.symm⟩, fun ⟨q, hq, h⟩ => ⟨q, hq, h.symm⟩⟩
    have hTrisOfLen : ∀ chSet, (trisOf chSet).length = (T_sub chSet).card := by
      intro chSet; simp [trisOf]
    have hTrisOfMult : ∀ chSet (e : Finset (Fin M_all)),
        ((trisOf chSet).filter (fun f => decide (e ⊆ f))).length =
          ((T_sub chSet).filter (fun q => e ⊆ triOf q)).card := by
      intro chSet e
      have hNod := (hTrisOfNodup chSet).filter (fun f => decide (e ⊆ f))
      rw [← List.toFinset_card_of_nodup hNod,
        ← Finset.card_image_of_injOn (s := (T_sub chSet).filter (fun q => e ⊆ triOf q))
          (f := triOf) (fun q₁ h₁ q₂ h₂ hEq =>
            hTriInj ((hMemTsub chSet q₁).mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1).1
              ((hMemTsub chSet q₂).mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1).1 hEq)]
      congr 1; ext f
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hTrisOfMem,
        Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hSub⟩; exact ⟨q, ⟨hq, hSub⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hSub⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, hSub⟩
    have hTrisOfMultLe2 : ∀ chSet (e : Finset (Fin M_all)),
        e.card = 2 → (∃ f ∈ trisOf chSet, e ⊆ f) →
        ((trisOf chSet).filter (fun f => decide (e ⊆ f))).length ≤ 2 := by
      intro chSet e he2 ⟨f, hf, hSub⟩
      obtain ⟨q₀, hq₀, rfl⟩ := (hTrisOfMem chSet f).mp hf
      rw [hTrisOfMult, ← hTallEdgeMult2 e he2 ⟨q₀, ((hMemTsub chSet q₀).mp hq₀).1, hSub⟩]
      refine Finset.card_le_card fun q hq => ?_
      obtain ⟨hq_sub, hSubQ⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨((hMemTsub chSet q).mp hq_sub).1, hSubQ⟩
    have hDualSub : ∀ chSet : Finset (ArrSign planes.length),
        chSet ⊆ chambers_box →
        IsChamberGraphConn planes R_box chSet τ₀ →
        ∀ f₁ ∈ trisOf chSet, ∀ f₂ ∈ trisOf chSet,
          Relation.ReflTransGen
            (fun A B => A ∈ trisOf chSet ∧ B ∈ trisOf chSet ∧ (A ∩ B).card = 2) f₁ f₂ := by
      intro chSet hChSub hConnCh
      let dRel := fun A B : Finset (Fin M_all) =>
        A ∈ trisOf chSet ∧ B ∈ trisOf chSet ∧ (A ∩ B).card = 2
      have hSame13 : ∀ {a b₁ b₂ c : ArrSign planes.length},
          ((a, b₁), c) ∈ T_sub chSet → ((a, b₂), c) ∈ T_sub chSet →
          Relation.ReflTransGen dRel (triOf ((a, b₁), c)) (triOf ((a, b₂), c)) := by
        intro a b₁ b₂ c hq₁ hq₂
        by_cases hb : b₁ = b₂
        · rw [hb]
        · obtain ⟨hq₁T, _⟩ := (hMemTsub chSet _).mp hq₁
          obtain ⟨haR, hb₁S, hcC, _, _⟩ := (hMemTall _).mp hq₁T
          obtain ⟨hq₂T, _⟩ := (hMemTsub chSet _).mp hq₂
          obtain ⟨_, hb₂S, _, _, _⟩ := (hMemTall _).mp hq₂T
          dsimp only at haR hb₁S hcC hb₂S
          have hac : ι a ≠ ι c := fun h => Finset.disjoint_left.mp hDisjRC
            (Finset.mem_image_of_mem ι haR) (h ▸ Finset.mem_image_of_mem ι hcC)
          have hab₂ : ι a ≠ ι b₂ := fun h => Finset.disjoint_left.mp hDisjRS
            (Finset.mem_image_of_mem ι haR) (h ▸ Finset.mem_image_of_mem ι hb₂S)
          have hb₂c : ι b₂ ≠ ι c := fun h => Finset.disjoint_left.mp hDisjSC
            (Finset.mem_image_of_mem ι hb₂S) (h ▸ Finset.mem_image_of_mem ι hcC)
          have hbb : ι b₁ ≠ ι b₂ := fun h => hb (hι_inj ((hMemS b₁).mp hb₁S).1 ((hMemS b₂).mp hb₂S).1 h)
          exact Relation.ReflTransGen.single
            ⟨(hTrisOfMem chSet _).mpr ⟨_, hq₁, rfl⟩,
             (hTrisOfMem chSet _).mpr ⟨_, hq₂, rfl⟩,
             hInter2_13 hac hab₂ hb₂c hbb⟩
      have hSameCh : ∀ {c a₁ b₁ a₂ b₂ : ArrSign planes.length},
          ((a₁, b₁), c) ∈ T_sub chSet → ((a₂, b₂), c) ∈ T_sub chSet →
          Relation.ReflTransGen dRel (triOf ((a₁, b₁), c)) (triOf ((a₂, b₂), c)) := by
        intro c a₁ b₁ a₂ b₂ hq₁ hq₂
        obtain ⟨hq₁T, hc_ch⟩ := (hMemTsub chSet _).mp hq₁
        obtain ⟨ha₁R, _, hcC, ha₁b₁, hb₁c⟩ := (hMemTall _).mp hq₁T
        obtain ⟨hq₂T, _⟩ := (hMemTsub chSet _).mp hq₂
        obtain ⟨ha₂R, _, _, ha₂b₂, hb₂c⟩ := (hMemTall _).mp hq₂T
        dsimp only at ha₁R hcC ha₁b₁ hb₁c hc_ch ha₂R ha₂b₂ hb₂c
        obtain ⟨hcr, hr3, h0c⟩ := (hMemC c).mp hcC
        let V₀_c := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 0 ∧ arrSignLe σ c)
          (Classical.decPred _) (arrRealizable planes R_box)
        let E₁_c := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 1 ∧ arrSignLe σ c)
          (Classical.decPred _) (arrRealizable planes R_box)
        let F₂_c := @Finset.filter _ (fun σ : ArrSign planes.length => arrRank planes σ = 2 ∧ arrSignLe σ c)
          (Classical.decPred _) (arrRealizable planes R_box)
        have h0V : τ₀ ∈ V₀_c := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτ₀_real, hrk0, h0c⟩
        have ha₁E : a₁ ∈ E₁_c := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨((hMemR a₁).mp ha₁R).1, ((hMemR a₁).mp ha₁R).2.1, hLe_trans _ _ _ ha₁b₁ hb₁c⟩
        have ha₂E : a₂ ∈ E₁_c := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨((hMemR a₂).mp ha₂R).1, ((hMemR a₂).mp ha₂R).2.1, hLe_trans _ _ _ ha₂b₂ hb₂c⟩
        have hPathE := (hPoly3 c hcr hr3).2.2 τ₀ h0V a₁ ha₁E a₂ ha₂E
          ((hMemR a₁).mp ha₁R).2.2 ((hMemR a₂).mp ha₂R).2.2
        have hWalkE : ∀ {e₁ e₂ : ArrSign planes.length},
            Relation.ReflTransGen (fun x y =>
              x ∈ E₁_c ∧ y ∈ E₁_c ∧ arrSignLe τ₀ x ∧ arrSignLe τ₀ y ∧
              ∃ f ∈ F₂_c, arrSignLe x f ∧ arrSignLe y f) e₁ e₂ →
            ∀ d₁ d₂ : ArrSign planes.length,
              ((e₁, d₁), c) ∈ T_sub chSet → ((e₂, d₂), c) ∈ T_sub chSet →
              Relation.ReflTransGen dRel (triOf ((e₁, d₁), c)) (triOf ((e₂, d₂), c)) := by
          intro e₁ e₂ hP
          induction hP with
          | refl => intro d₁ d₂ hd₁ hd₂; exact hSame13 hd₁ hd₂
          | @tail x y _ hstep ih =>
            intro d₁ d₂ hd₁ hd₂
            rcases hstep with ⟨hxE, hyE, h0x, h0y, f, hfF, hxf, hyf⟩
            obtain ⟨hxr, hrx, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hxE
            obtain ⟨hyr, hry, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hyE
            obtain ⟨hfr, hrf, hfc⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hfF
            have hxR : x ∈ R := (hMemR x).mpr ⟨hxr, hrx, h0x⟩
            have hyR : y ∈ R := (hMemR y).mpr ⟨hyr, hry, h0y⟩
            have hfS : f ∈ S := (hMemS f).mpr ⟨hfr, hrf, hLe_trans _ _ _ h0x hxf⟩
            have hq_xf : ((x, f), c) ∈ T_sub chSet :=
              (hMemTsub chSet _).mpr ⟨(hMemTall _).mpr ⟨hxR, hfS, hcC, hxf, hfc⟩, hc_ch⟩
            have hq_yf : ((y, f), c) ∈ T_sub chSet :=
              (hMemTsub chSet _).mpr ⟨(hMemTall _).mpr ⟨hyR, hfS, hcC, hyf, hfc⟩, hc_ch⟩
            have hStepXY : Relation.ReflTransGen dRel (triOf ((x, f), c)) (triOf ((y, f), c)) := by
              by_cases hxy : x = y
              · rw [hxy]
              · have hfc_ne : ι f ≠ ι c := fun h => Finset.disjoint_left.mp hDisjSC
                  (Finset.mem_image_of_mem ι hfS) (h ▸ Finset.mem_image_of_mem ι hcC)
                have hyf_ne : ι y ≠ ι f := fun h => Finset.disjoint_left.mp hDisjRS
                  (Finset.mem_image_of_mem ι hyR) (h ▸ Finset.mem_image_of_mem ι hfS)
                have hyc_ne : ι y ≠ ι c := fun h => Finset.disjoint_left.mp hDisjRC
                  (Finset.mem_image_of_mem ι hyR) (h ▸ Finset.mem_image_of_mem ι hcC)
                have hxy_ι : ι x ≠ ι y := fun h => hxy (hι_inj hxr hyr h)
                exact Relation.ReflTransGen.single
                  ⟨(hTrisOfMem chSet _).mpr ⟨_, hq_xf, rfl⟩,
                   (hTrisOfMem chSet _).mpr ⟨_, hq_yf, rfl⟩,
                   hInter2_23 hfc_ne hyf_ne hyc_ne hxy_ι⟩
            exact Relation.ReflTransGen.trans (ih d₁ f hd₁ hq_xf)
              (Relation.ReflTransGen.trans hStepXY (hSame13 hq_yf hd₂))
        exact hWalkE hPathE b₁ b₂ hq₁ hq₂
      intro f₁ hf₁ f₂ hf₂
      obtain ⟨⟨⟨a₁, b₁⟩, c₁⟩, hq₁, rfl⟩ := (hTrisOfMem chSet f₁).mp hf₁
      obtain ⟨⟨⟨a₂, b₂⟩, c₂⟩, hq₂, rfl⟩ := (hTrisOfMem chSet f₂).mp hf₂
      obtain ⟨hq₁T, hc₁_ch⟩ := (hMemTsub chSet _).mp hq₁
      obtain ⟨_, _, hc₁C, _, _⟩ := (hMemTall _).mp hq₁T
      obtain ⟨hq₂T, hc₂_ch⟩ := (hMemTsub chSet _).mp hq₂
      obtain ⟨_, _, hc₂C, _, _⟩ := (hMemTall _).mp hq₂T
      dsimp only at hc₁C hc₁_ch hc₂C hc₂_ch
      have hPathCh := hConnCh c₁ hc₁_ch c₂ hc₂_ch ((hMemC c₁).mp hc₁C).2.2 ((hMemC c₂).mp hc₂C).2.2
      have hWalkCh : ∀ {x y : ArrSign planes.length},
          Relation.ReflTransGen (fun u w =>
            u ∈ chSet ∧ w ∈ chSet ∧
            ∃ τ₂ ∈ arrRealizable planes R_box,
              arrRank planes τ₂ = 2 ∧ arrSignLe τ₀ τ₂ ∧ arrSignLe τ₂ u ∧ arrSignLe τ₂ w) x y →
          ∀ p₁ p₂ : ArrSign planes.length × ArrSign planes.length,
            (p₁, x) ∈ T_sub chSet → (p₂, y) ∈ T_sub chSet →
            Relation.ReflTransGen dRel (triOf (p₁, x)) (triOf (p₂, y)) := by
        intro x y hP
        induction hP with
        | refl =>
          intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hp₁ hp₂
          exact hSameCh hp₁ hp₂
        | @tail u w _ hstep ih =>
          intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hp₁ hp₂
          rcases hstep with ⟨hu_ch, hw_ch, τ₂, h2r, hr2, h02, h2u, h2w⟩
          have h2S : τ₂ ∈ S := (hMemS τ₂).mpr ⟨h2r, hr2, h02⟩
          obtain ⟨τ₁, h1R, h12⟩ := hFill01 τ₂ h2S
          obtain ⟨hur, hru⟩ := (hBoxMem u).mp (hChSub hu_ch)
          obtain ⟨hwr, hrw⟩ := (hBoxMem w).mp (hChSub hw_ch)
          have huC : u ∈ C := (hMemC u).mpr ⟨hur, hru, hLe_trans _ _ _ h02 h2u⟩
          have hwC : w ∈ C := (hMemC w).mpr ⟨hwr, hrw, hLe_trans _ _ _ h02 h2w⟩
          have hq_u : ((τ₁, τ₂), u) ∈ T_sub chSet :=
            (hMemTsub chSet _).mpr ⟨(hMemTall _).mpr ⟨h1R, h2S, huC, h12, h2u⟩, hu_ch⟩
          have hq_w : ((τ₁, τ₂), w) ∈ T_sub chSet :=
            (hMemTsub chSet _).mpr ⟨(hMemTall _).mpr ⟨h1R, h2S, hwC, h12, h2w⟩, hw_ch⟩
          have hStepUW : Relation.ReflTransGen dRel (triOf ((τ₁, τ₂), u)) (triOf ((τ₁, τ₂), w)) := by
            by_cases huw : u = w
            · rw [huw]
            · have h12_ne : ι τ₁ ≠ ι τ₂ := fun h => Finset.disjoint_left.mp hDisjRS
                (Finset.mem_image_of_mem ι h1R) (h ▸ Finset.mem_image_of_mem ι h2S)
              have h1w_ne : ι τ₁ ≠ ι w := fun h => Finset.disjoint_left.mp hDisjRC
                (Finset.mem_image_of_mem ι h1R) (h ▸ Finset.mem_image_of_mem ι hwC)
              have h2w_ne : ι τ₂ ≠ ι w := fun h => Finset.disjoint_left.mp hDisjSC
                (Finset.mem_image_of_mem ι h2S) (h ▸ Finset.mem_image_of_mem ι hwC)
              have huw_ι : ι u ≠ ι w := fun h => huw (hι_inj hur hwr h)
              exact Relation.ReflTransGen.single
                ⟨(hTrisOfMem chSet _).mpr ⟨_, hq_u, rfl⟩,
                 (hTrisOfMem chSet _).mpr ⟨_, hq_w, rfl⟩,
                 hInter2_12 h12_ne h1w_ne h2w_ne huw_ι⟩
          exact Relation.ReflTransGen.trans (ih (u₁, v₁) (τ₁, τ₂) hp₁ hq_u)
            (Relation.ReflTransGen.trans hStepUW (hSameCh hq_w hp₂))
      exact hWalkCh hPathCh (a₁, b₁) (a₂, b₂) hq₁ hq₂
    have hConnSub : ∀ chSet : Finset (ArrSign planes.length),
        chSet ⊆ chambers_box →
        (∃ c ∈ chSet, arrSignLe τ₀ c) →
        IsChamberGraphConn planes R_box chSet τ₀ →
        IsSimpleGraphConn (vertsOf chSet) (trisOf chSet) := by
      intro chSet hChSub ⟨c₀, hc₀_ch, h0c₀⟩ hConnCh
      obtain ⟨hc₀r, hrc₀⟩ := (hBoxMem c₀).mp (hChSub hc₀_ch)
      have hc₀C : c₀ ∈ C := (hMemC c₀).mpr ⟨hc₀r, hrc₀, h0c₀⟩
      have hlt03 : arrSignLt τ₀ c₀ := ⟨h0c₀, fun h => by rw [← h, hrk0] at hrc₀; omega⟩
      obtain ⟨τ₂, h2r, h02, h2c₀, hr2⟩ := hBetween τ₀ hτ₀_real c₀ hc₀r hlt03 (by omega)
      have h2S : τ₂ ∈ S := (hMemS τ₂).mpr ⟨h2r, by omega, h02⟩
      obtain ⟨τ₁, h1R, h12⟩ := hFill01 τ₂ h2S
      have hq₀ : ((τ₁, τ₂), c₀) ∈ T_sub chSet :=
        (hMemTsub chSet _).mpr ⟨(hMemTall _).mpr ⟨h1R, h2S, hc₀C, h12, h2c₀.1⟩, hc₀_ch⟩
      have hne : trisOf chSet ≠ [] :=
        List.ne_nil_of_mem ((hTrisOfMem chSet _).mpr ⟨_, hq₀, rfl⟩)
      refine hG4 (vertsOf chSet) (trisOf chSet) hne ?_ rfl (hDualSub chSet hChSub hConnCh)
      intro f hf
      obtain ⟨q, hq, rfl⟩ := (hTrisOfMem chSet f).mp hf
      exact (hTriCard3 q ((hMemTsub chSet q).mp hq).1).1
    let lkTris := (K₀.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
    let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
      (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
    let lkVerts := Finset.univ.filter (fun u : Fin K₀.n => ∃ f ∈ lkTris, u ∈ f)
    have hLkTrisNodup : lkTris.Nodup := by
      have hEq : (K₀.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v}) =
          ((K₀.tets.map tetFinset).filter (fun T => decide (v ∈ T))).map (fun T => T \ {v}) := by
        rw [List.filter_map, List.map_map]; rfl
      change ((K₀.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})).Nodup
      rw [hEq]
      refine List.Nodup.map_on ?_ (hTetsNodup.filter _)
      intro T₁ hT₁ T₂ hT₂ hSdiff
      rw [List.mem_filter, decide_eq_true_eq, ← Finset.singleton_subset_iff] at hT₁ hT₂
      calc T₁ = (T₁ \ {v}) ∪ {v} := (Finset.sdiff_union_of_subset hT₁.2).symm
        _ = (T₂ \ {v}) ∪ {v} := by rw [hSdiff]
        _ = T₂ := Finset.sdiff_union_of_subset hT₂.2
    have hLkTrisImgEq : lkTris.toFinset.image (Finset.image α) = (trisOf chambers_in).toFinset := by
      ext f_all
      simp only [List.mem_toFinset, Finset.mem_image, hTrisOfMem]
      constructor
      · rintro ⟨f, hf_lk, rfl⟩
        simp only [lkTris, List.mem_map, List.mem_filter, decide_eq_true_eq] at hf_lk
        rcases hf_lk with ⟨t, ⟨ht, hv_t⟩, rfl⟩
        obtain ⟨_, F, hF, hImgT⟩ := (hTetFlags (tetFinset t)).mp (List.mem_map_of_mem ht)
        rcases (hFlagMem F).mp hF with ⟨h0r, h1r, h2r, h3in, hrF0, hrF1, hrF2, hrF3, h01, h12, h23⟩
        have hv_in_F : τ₀ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) :=
          hImgT ▸ Finset.mem_image_of_mem Φ hv_t
        have hτ₀_F1 : τ₀ = F.1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in_F
          rcases hv_in_F with h | h | h | h
          · exact h
          · exfalso; have := congrArg (arrRank planes) h; omega
          · exfalso; have := congrArg (arrRank planes) h; omega
          · exfalso; have := congrArg (arrRank planes) h; omega
        have h1R : F.2.1 ∈ R := (hMemR F.2.1).mpr ⟨h1r, hrF1, hτ₀_F1 ▸ h01⟩
        have h2S : F.2.2.1 ∈ S := (hMemS F.2.2.1).mpr ⟨h2r, hrF2, hτ₀_F1 ▸ hLe_trans _ _ _ h01 h12⟩
        have h3C : F.2.2.2 ∈ C := (hMemC F.2.2.2).mpr
          ⟨(hChIn_rk3 _ h3in).1, hrF3, hτ₀_F1 ▸ hLe_trans _ _ _ h01 (hLe_trans _ _ _ h12 h23)⟩
        have hq : ((F.2.1, F.2.2.1), F.2.2.2) ∈ T_sub chambers_in :=
          (hMemTsub _ _).mpr ⟨(hMemTall _).mpr ⟨h1R, h2S, h3C, h12, h23⟩, h3in⟩
        refine ⟨((F.2.1, F.2.2.1), F.2.2.2), hq, ?_⟩
        ext w
        simp only [triOf, Finset.mem_image, Finset.mem_sdiff, Finset.mem_singleton,
          Finset.mem_insert]
        constructor
        · rintro ⟨u, ⟨hu_t, huv⟩, rfl⟩
          have hΦu_mem : Φ u ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) :=
            hImgT ▸ Finset.mem_image_of_mem Φ hu_t
          simp only [Finset.mem_insert, Finset.mem_singleton] at hΦu_mem
          rcases hΦu_mem with h | h | h | h
          · exfalso; exact huv (hΦ_inj (h.trans hτ₀_F1.symm))
          · exact Or.inl (congrArg ι h)
          · exact Or.inr (Or.inl (congrArg ι h))
          · exact Or.inr (Or.inr (congrArg ι h))
        · have hFindU : ∀ x ∈ ({F.2.1, F.2.2.1, F.2.2.2} : Finset _),
              arrRank planes x ≠ 0 → ∃ u, (u ∈ tetFinset t ∧ u ≠ v) ∧ α u = ι x := by
            intro x hx hrx
            have hxF : x ∈ (tetFinset t).image Φ := by
              rw [hImgT]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              rcases hx with rfl | rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
            rcases Finset.mem_image.mp hxF with ⟨u, hu_t, hux⟩
            have huv : u ≠ v := fun h => by
              have h_rk : arrRank planes (Φ u) = arrRank planes (Φ v) :=
                congrArg (fun z => arrRank planes (Φ z)) h
              rw [hux] at h_rk; exact hrx (h_rk.trans hrk0)
            exact ⟨u, ⟨hu_t, huv⟩, congrArg ι hux⟩
          rintro (rfl | rfl | rfl)
          · exact hFindU F.2.1 (by simp) (by omega)
          · exact hFindU F.2.2.1 (by simp) (by omega)
          · exact hFindU F.2.2.2 (by simp) (by omega)
      · rintro ⟨⟨⟨a, b⟩, c⟩, hq, rfl⟩
        obtain ⟨hqT, hc_in⟩ := (hMemTsub _ _).mp hq
        obtain ⟨haR, hbS, hcC, hab, hbc⟩ := (hMemTall _).mp hqT
        dsimp only at haR hbS hcC hab hbc hc_in
        obtain ⟨har, hr1, h0a⟩ := (hMemR a).mp haR
        obtain ⟨hbr, hr2, _⟩ := (hMemS b).mp hbS
        obtain ⟨hcr, hr3, _⟩ := (hMemC c).mp hcC
        obtain ⟨ua, hua⟩ := hActPre a ((hActChar a).mpr ⟨har, c, hc_in, hLe_trans _ _ _ hab hbc⟩)
        obtain ⟨ub, hub⟩ := hActPre b ((hActChar b).mpr ⟨hbr, c, hc_in, hbc⟩)
        obtain ⟨uc, huc⟩ := hActPre c ((hActChar c).mpr ⟨hcr, c, hc_in, hLe_refl c⟩)
        let T₄ : Finset (Fin K₀.n) := {v, ua, ub, uc}
        have hImgT₄ : T₄.image Φ = {τ₀, a, b, c} := by
          simp only [T₄, Finset.image_insert, Finset.image_singleton]
          change {τ₀, Φ ua, Φ ub, Φ uc} = {τ₀, a, b, c}
          rw [hua, hub, huc]
        have hCard4 : T₄.card = 4 := by
          rw [← Finset.card_image_of_injective T₄ (show Function.Injective Φ from hΦ_inj), hImgT₄]
          have h0a_ne : τ₀ ≠ a := fun h => by have := congrArg (arrRank planes) h; omega
          have h0b_ne : τ₀ ≠ b := fun h => by have := congrArg (arrRank planes) h; omega
          have h0c_ne : τ₀ ≠ c := fun h => by have := congrArg (arrRank planes) h; omega
          have hab_ne : a ≠ b := fun h => by have := congrArg (arrRank planes) h; omega
          have hac_ne : a ≠ c := fun h => by have := congrArg (arrRank planes) h; omega
          have hbc_ne : b ≠ c := fun h => by have := congrArg (arrRank planes) h; omega
          simp [h0a_ne, h0b_ne, h0c_ne, hab_ne, hac_ne, hbc_ne]
        let F := (τ₀, a, b, c)
        have hF : F ∈ arrFlags planes R_box chambers_in := (hFlagMem F).mpr
          ⟨hτ₀_real, har, hbr, hc_in, hrk0, hr1, hr2, hr3, h0a, hab, hbc⟩
        obtain ⟨t, ht, hTetEq⟩ := List.mem_map.mp ((hTetFlags T₄).mpr ⟨hCard4, F, hF, hImgT₄⟩)
        have hv_not : v ∉ ({ua, ub, uc} : Finset (Fin K₀.n)) := by
          intro hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · have h_rk : arrRank planes (Φ v) = arrRank planes (Φ ua) :=
              congrArg (fun z => arrRank planes (Φ z)) h
            rw [hua, hr1] at h_rk; change arrRank planes (Φ v) = 0 at hrk0; omega
          · have h_rk : arrRank planes (Φ v) = arrRank planes (Φ ub) :=
              congrArg (fun z => arrRank planes (Φ z)) h
            rw [hub, hr2] at h_rk; change arrRank planes (Φ v) = 0 at hrk0; omega
          · have h_rk : arrRank planes (Φ v) = arrRank planes (Φ uc) :=
              congrArg (fun z => arrRank planes (Φ z)) h
            rw [huc, hr3] at h_rk; change arrRank planes (Φ v) = 0 at hrk0; omega
        have hSdiff : tetFinset t \ {v} = {ua, ub, uc} := by
          rw [hTetEq]
          ext u
          simp only [T₄, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hnv⟩
            · exact absurd rfl hnv
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), fun h => hv_not (h ▸ Finset.mem_insert_self _ _)⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun h =>
                hv_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h =>
                hv_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
        refine ⟨{ua, ub, uc}, ?_, ?_⟩
        · simp only [lkTris, List.mem_map, List.mem_filter, decide_eq_true_eq]
          exact ⟨t, ⟨ht, hTetEq ▸ Finset.mem_insert_self v _⟩, hSdiff⟩
        · simp only [triOf, Finset.image_insert, Finset.image_singleton]
          change {ι (Φ ua), ι (Φ ub), ι (Φ uc)} = {ι a, ι b, ι c}
          rw [hua, hub, huc]
    have hLkTrisLenEq : lkTris.length = (trisOf chambers_in).length := by
      rw [← List.toFinset_card_of_nodup hLkTrisNodup,
        ← List.toFinset_card_of_nodup (hTrisOfNodup chambers_in),
        ← hLkTrisImgEq, Finset.card_image_of_injective _ (Finset.image_injective hα_inj)]
    have hLkVertsImgEq : lkVerts.image α = vertsOf chambers_in := by
      ext w
      simp only [lkVerts, vertsOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, ⟨f, hf, hu_f⟩, rfl⟩
        have hf_all : f.image α ∈ (trisOf chambers_in).toFinset :=
          hLkTrisImgEq ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hf)
        exact ⟨f.image α, List.mem_toFinset.mp hf_all, Finset.mem_image_of_mem α hu_f⟩
      · rintro ⟨f_all, hf_all, hw_f⟩
        have hf_img : f_all ∈ lkTris.toFinset.image (Finset.image α) :=
          hLkTrisImgEq.symm ▸ List.mem_toFinset.mpr hf_all
        rcases Finset.mem_image.mp hf_img with ⟨f, hf_tf, rfl⟩
        rcases Finset.mem_image.mp hw_f with ⟨u, hu_f, rfl⟩
        exact ⟨u, ⟨f, List.mem_toFinset.mp hf_tf, hu_f⟩, rfl⟩
    have hLkVertsCardEq : lkVerts.card = (vertsOf chambers_in).card := by
      rw [← hLkVertsImgEq, Finset.card_image_of_injective _ hα_inj]
    have hLkEdgesImgEq : lkEdgesSet.image (Finset.image α) = edgesOf chambers_in := by
      ext e_all
      simp only [lkEdgesSet, edgesOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, ⟨hs2, f, hf, hs_f⟩, rfl⟩
        have hf_all : f.image α ∈ (trisOf chambers_in).toFinset :=
          hLkTrisImgEq ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hf)
        exact ⟨(Finset.card_image_of_injective s hα_inj).trans hs2,
          f.image α, List.mem_toFinset.mp hf_all, Finset.image_subset_image hs_f⟩
      · rintro ⟨he2, f_all, hf_all, he_sub⟩
        have hf_img : f_all ∈ lkTris.toFinset.image (Finset.image α) :=
          hLkTrisImgEq.symm ▸ List.mem_toFinset.mpr hf_all
        rcases Finset.mem_image.mp hf_img with ⟨f, hf_tf, rfl⟩
        let s := f.filter (fun u => α u ∈ e_all)
        have hs_img : s.image α = e_all := by
          ext w
          simp only [s, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨u, ⟨_, hwu⟩, rfl⟩; exact hwu
          · intro hw
            rcases Finset.mem_image.mp (he_sub hw) with ⟨u, hu_f, rfl⟩
            exact ⟨u, ⟨hu_f, hw⟩, rfl⟩
        refine ⟨s, ⟨?_, f, List.mem_toFinset.mp hf_tf, Finset.filter_subset _ f⟩, hs_img⟩
        rw [← Finset.card_image_of_injective s hα_inj, hs_img, he2]
    have hLkEdgesCardEq : lkEdgesSet.card = (edgesOf chambers_in).card := by
      rw [← hLkEdgesImgEq, Finset.card_image_of_injective _ (Finset.image_injective hα_inj)]
    have hLkConnTrans : IsSimpleGraphConn (vertsOf chambers_in) (trisOf chambers_in) →
        IsSimpleGraphConn lkVerts lkTris := by
      rintro ⟨⟨w₀, hw₀⟩, hConnAll⟩
      rw [← hLkVertsImgEq] at hw₀
      rcases Finset.mem_image.mp hw₀ with ⟨u₀, hu₀, _⟩
      refine ⟨⟨u₀, hu₀⟩, ?_⟩
      intro u₁ hu₁ u₂ hu₂
      have hw₁ : α u₁ ∈ vertsOf chambers_in := hLkVertsImgEq ▸ Finset.mem_image_of_mem α hu₁
      have hw₂ : α u₂ ∈ vertsOf chambers_in := hLkVertsImgEq ▸ Finset.mem_image_of_mem α hu₂
      have hLift : ∀ {x y : Fin M_all},
          Relation.ReflTransGen (fun a b => ∃ c ∈ trisOf chambers_in, a ∈ c ∧ b ∈ c) x y →
          ∀ u_x u_y : Fin K₀.n, α u_x = x → α u_y = y →
            Relation.ReflTransGen (fun a b => ∃ c ∈ lkTris, a ∈ c ∧ b ∈ c) u_x u_y := by
        intro x y hP
        induction hP with
        | refl =>
          intro u_x u_y hux huy
          exact hα_inj (hux.trans huy.symm) ▸ Relation.ReflTransGen.refl
        | @tail z₁ z₂ _ hstep ih =>
          intro u_x u_2 hux hu2
          rcases hstep with ⟨f_all, hf_all, hz₁, hz₂⟩
          have hf_img : f_all ∈ lkTris.toFinset.image (Finset.image α) :=
            hLkTrisImgEq.symm ▸ List.mem_toFinset.mpr hf_all
          rcases Finset.mem_image.mp hf_img with ⟨f, hf_tf, rfl⟩
          rcases Finset.mem_image.mp hz₁ with ⟨u_1, hu1_f, rfl⟩
          rcases Finset.mem_image.mp hz₂ with ⟨u_2', hu2'_f, hEq2⟩
          have hu2_eq : u_2 = u_2' := hα_inj (hu2.trans hEq2.symm)
          exact Relation.ReflTransGen.tail (ih u_x u_1 hux rfl)
            ⟨f, List.mem_toFinset.mp hf_tf, hu1_f, hu2_eq ▸ hu2'_f⟩
      exact hLift (hConnAll (α u₁) hw₁ (α u₂) hw₂) u₁ u₂ rfl rfl
    have hVall_eq : Finset.univ.filter (fun w : Fin M_all => ∃ q ∈ T_all, w ∈ triOf q) = V_all := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, hq, hw⟩; exact (hTriCard3 q hq).2 hw
      · intro hw
        rcases Finset.mem_union.mp hw with hwR | hwSC
        · rcases Finset.mem_image.mp hwR with ⟨a, haR, rfl⟩
          obtain ⟨c_box, hc_box, hac⟩ :=
            (hBoxConn a ((hMemR a).mp haR).1 (by have := ((hMemR a).mp haR).2.1; omega) (hR_open a haR)).1
          have hcC : c_box ∈ C := (hMemC c_box).mpr ⟨((hBoxMem c_box).mp hc_box).1,
            ((hBoxMem c_box).mp hc_box).2, hLe_trans _ _ _ ((hMemR a).mp haR).2.2 hac⟩
          obtain ⟨b, hbS, hab, hbc⟩ := hFill12 a haR c_box hcC hac
          exact ⟨((a, b), c_box), (hMemTall _).mpr ⟨haR, hbS, hcC, hab, hbc⟩,
            Finset.mem_insert_self _ _⟩
        · rcases Finset.mem_union.mp hwSC with hwS | hwC
          · rcases Finset.mem_image.mp hwS with ⟨b, hbS, rfl⟩
            obtain ⟨a, haR, hab⟩ := hFill01 b hbS
            obtain ⟨c_box, hc_box, hbc⟩ :=
              (hBoxConn b ((hMemS b).mp hbS).1 (by have := ((hMemS b).mp hbS).2.1; omega) (hS_open b hbS)).1
            have hcC : c_box ∈ C := (hMemC c_box).mpr ⟨((hBoxMem c_box).mp hc_box).1,
              ((hBoxMem c_box).mp hc_box).2, hLe_trans _ _ _ ((hMemS b).mp hbS).2.2 hbc⟩
            exact ⟨((a, b), c_box), (hMemTall _).mpr ⟨haR, hbS, hcC, hab, hbc⟩,
              Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
          · rcases Finset.mem_image.mp hwC with ⟨c, hcC, rfl⟩
            obtain ⟨hcr, hr3, h0c⟩ := (hMemC c).mp hcC
            have hlt : arrSignLt τ₀ c := ⟨h0c, fun h => by rw [← h, hrk0] at hr3; omega⟩
            obtain ⟨b, hbr, h0b, hbc, hr2⟩ := hBetween τ₀ hτ₀_real c hcr hlt (by omega)
            have hbS : b ∈ S := (hMemS b).mpr ⟨hbr, by omega, h0b⟩
            obtain ⟨a, haR, hab⟩ := hFill01 b hbS
            exact ⟨((a, b), c), (hMemTall _).mpr ⟨haR, hbS, hcC, hab, hbc.1⟩,
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    by_cases hBdryV : ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v ∈ f
    · have hBdryBary : arrBary planes R_box τ₀ ∈ M₀ \ interior M₀ := hBdryVertV.mp hBdryV
      obtain ⟨⟨c_in₀, hc_in₀, h0_cin₀⟩, ⟨c_out₀, hc_out₀, h0_cout₀⟩, hSplit1⟩ :=
        (hSplitLocal τ₀ hτ₀_act (by omega)).2 hBdryBary
      obtain ⟨hConnChIn, hConnChOut⟩ := hSplit1 (by omega)
      have hSubInBox : chambers_in ⊆ chambers_box :=
        fun c hc => hChUnion ▸ Finset.mem_union_left chambers_out hc
      have hSubOutBox : chambers_out ⊆ chambers_box :=
        fun c hc => hChUnion ▸ Finset.mem_union_right chambers_in hc
      have hConnPlus : IsSimpleGraphConn (vertsOf chambers_in) (trisOf chambers_in) :=
        hConnSub chambers_in hSubInBox ⟨c_in₀, hc_in₀, h0_cin₀⟩ hConnChIn
      have hConnMinus : IsSimpleGraphConn (vertsOf chambers_out) (trisOf chambers_out) :=
        hConnSub chambers_out hSubOutBox ⟨c_out₀, hc_out₀, h0_cout₀⟩ hConnChOut
      let V_p := vertsOf chambers_in
      let V_m := vertsOf chambers_out
      let E_p := edgesOf chambers_in
      let E_m := edgesOf chambers_out
      let tris_p := trisOf chambers_in
      let tris_m := trisOf chambers_out
      have hTsubUnion : T_sub chambers_in ∪ T_sub chambers_out = T_all := by
        ext q
        simp only [Finset.mem_union, hMemTsub]
        constructor
        · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
        · intro hq
          have hc_box : q.2 ∈ chambers_box := hC_sub_box ((hMemTall q).mp hq).2.2.1
          rw [← hChUnion, Finset.mem_union] at hc_box
          rcases hc_box with hc_in | hc_out
          · exact Or.inl ⟨hq, hc_in⟩
          · exact Or.inr ⟨hq, hc_out⟩
      have hTsubDisj : Disjoint (T_sub chambers_in) (T_sub chambers_out) := by
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        exact Finset.disjoint_left.mp hChDisj ((hMemTsub _ _).mp hq₁).2 ((hMemTsub _ _).mp hq₂).2
      have hTrisSum : tris_p.length + tris_m.length = 4 * S.card := by
        rw [hTrisOfLen chambers_in, hTrisOfLen chambers_out,
          ← Finset.card_union_of_disjoint hTsubDisj, hTsubUnion, hTall_card]
      have hTrisUnionIff : ∀ f, (f ∈ tris_p ∨ f ∈ tris_m) ↔ ∃ q ∈ T_all, f = triOf q := by
        intro f
        simp only [tris_p, tris_m, hTrisOfMem]
        constructor
        · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
          · exact ⟨q, ((hMemTsub _ _).mp hq).1, rfl⟩
          · exact ⟨q, ((hMemTsub _ _).mp hq).1, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          have hqU : q ∈ T_sub chambers_in ∪ T_sub chambers_out := hTsubUnion.symm ▸ hq
          rcases Finset.mem_union.mp hqU with h1 | h2
          · exact Or.inl ⟨q, h1, rfl⟩
          · exact Or.inr ⟨q, h2, rfl⟩
      have hVertsUnion : V_p ∪ V_m = V_all := by
        rw [← hVall_eq]
        ext w
        simp only [V_p, V_m, vertsOf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨f, hf, hw⟩ | ⟨f, hf, hw⟩)
          · obtain ⟨q, hq, rfl⟩ := (hTrisUnionIff f).mp (Or.inl hf); exact ⟨q, hq, hw⟩
          · obtain ⟨q, hq, rfl⟩ := (hTrisUnionIff f).mp (Or.inr hf); exact ⟨q, hq, hw⟩
        · rintro ⟨q, hq, hw⟩
          rcases (hTrisUnionIff (triOf q)).mpr ⟨q, hq, rfl⟩ with h1 | h2
          · exact Or.inl ⟨triOf q, h1, hw⟩
          · exact Or.inr ⟨triOf q, h2, hw⟩
      have hEdgesUnion : E_p ∪ E_m = E_all := by
        ext e
        simp only [E_p, E_m, edgesOf, E_all, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨he2, f, hf, hSub⟩ | ⟨he2, f, hf, hSub⟩)
          · obtain ⟨q, hq, rfl⟩ := (hTrisUnionIff f).mp (Or.inl hf); exact ⟨he2, q, hq, hSub⟩
          · obtain ⟨q, hq, rfl⟩ := (hTrisUnionIff f).mp (Or.inr hf); exact ⟨he2, q, hq, hSub⟩
        · rintro ⟨he2, q, hq, hSub⟩
          rcases (hTrisUnionIff (triOf q)).mpr ⟨q, hq, rfl⟩ with h1 | h2
          · exact Or.inl ⟨he2, triOf q, h1, hSub⟩
          · exact Or.inr ⟨he2, triOf q, h2, hSub⟩
      let S_bdry := S.filter (fun τ₂ =>
        @decide ((∃ c ∈ chambers_in, arrSignLe τ₂ c) ∧ (∃ c ∈ chambers_out, arrSignLe τ₂ c))
          (Classical.propDecidable _))
      let R_bdry := R.filter (fun τ₁ =>
        @decide ((∃ c ∈ chambers_in, arrSignLe τ₁ c) ∧ (∃ c ∈ chambers_out, arrSignLe τ₁ c))
          (Classical.propDecidable _))
      have hMemVsub : ∀ chSet : Finset (ArrSign planes.length), chSet ⊆ chambers_box →
          (∀ x ∈ R, ι x ∈ vertsOf chSet ↔ ∃ c ∈ chSet, arrSignLe x c) ∧
          (∀ y ∈ S, ι y ∈ vertsOf chSet ↔ ∃ c ∈ chSet, arrSignLe y c) ∧
          (∀ z ∈ C, ι z ∈ vertsOf chSet → z ∈ chSet) := by
        intro chSet hChSub
        refine ⟨?_, ?_, ?_⟩
        · intro x hxR
          simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and, hTrisOfMem]
          constructor
          · rintro ⟨_, ⟨q, hq, rfl⟩, hmem⟩
            obtain ⟨hqT, hc_ch⟩ := (hMemTsub chSet q).mp hq
            have hx_eq := ((hTriMemIff hqT).1 hxR).mp hmem
            obtain ⟨_, _, _, hab, hbc⟩ := (hMemTall q).mp hqT
            exact ⟨q.2, hc_ch, hx_eq ▸ hLe_trans _ _ _ hab hbc⟩
          · rintro ⟨c, hc_ch, hxc⟩
            obtain ⟨hcr, hr3⟩ := (hBoxMem c).mp (hChSub hc_ch)
            have hcC : c ∈ C := (hMemC c).mpr ⟨hcr, hr3, hLe_trans _ _ _ ((hMemR x).mp hxR).2.2 hxc⟩
            obtain ⟨b, hbS, hxb, hbc⟩ := hFill12 x hxR c hcC hxc
            exact ⟨triOf ((x, b), c), ⟨((x, b), c),
              (hMemTsub chSet _).mpr ⟨(hMemTall _).mpr ⟨hxR, hbS, hcC, hxb, hbc⟩, hc_ch⟩, rfl⟩,
              Finset.mem_insert_self _ _⟩
        · intro y hyS
          simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and, hTrisOfMem]
          constructor
          · rintro ⟨_, ⟨q, hq, rfl⟩, hmem⟩
            obtain ⟨hqT, hc_ch⟩ := (hMemTsub chSet q).mp hq
            have hy_eq := ((hTriMemIff hqT).2.1 hyS).mp hmem
            exact ⟨q.2, hc_ch, hy_eq ▸ ((hMemTall q).mp hqT).2.2.2.2⟩
          · rintro ⟨c, hc_ch, hyc⟩
            obtain ⟨hcr, hr3⟩ := (hBoxMem c).mp (hChSub hc_ch)
            have hcC : c ∈ C := (hMemC c).mpr ⟨hcr, hr3, hLe_trans _ _ _ ((hMemS y).mp hyS).2.2 hyc⟩
            obtain ⟨a, haR, hay⟩ := hFill01 y hyS
            exact ⟨triOf ((a, y), c), ⟨((a, y), c),
              (hMemTsub chSet _).mpr ⟨(hMemTall _).mpr ⟨haR, hyS, hcC, hay, hyc⟩, hc_ch⟩, rfl⟩,
              Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
        · intro z hzC hmem
          simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and, hTrisOfMem] at hmem
          rcases hmem with ⟨_, ⟨q, hq, rfl⟩, hz_q⟩
          obtain ⟨hqT, hc_ch⟩ := (hMemTsub chSet q).mp hq
          exact (((hTriMemIff hqT).2.2 hzC).mp hz_q) ▸ hc_ch
      have hVertsInter : V_p ∩ V_m = (R_bdry.image ι) ∪ (S_bdry.image ι) := by
        ext w
        constructor
        · intro hw
          obtain ⟨hw_p, hw_m⟩ := Finset.mem_inter.mp hw
          have hw_all : w ∈ V_all := hVertsUnion ▸ Finset.mem_union_left V_m hw_p
          rcases Finset.mem_union.mp hw_all with hwR | hwSC
          · rcases Finset.mem_image.mp hwR with ⟨x, hxR, rfl⟩
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxR,
              @decide_eq_true _ (Classical.propDecidable _)
                ⟨((hMemVsub chambers_in hSubInBox).1 x hxR).mp hw_p,
                 ((hMemVsub chambers_out hSubOutBox).1 x hxR).mp hw_m⟩⟩, rfl⟩)
          · rcases Finset.mem_union.mp hwSC with hwS | hwC
            · rcases Finset.mem_image.mp hwS with ⟨y, hyS, rfl⟩
              refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS,
                @decide_eq_true _ (Classical.propDecidable _)
                  ⟨((hMemVsub chambers_in hSubInBox).2.1 y hyS).mp hw_p,
                   ((hMemVsub chambers_out hSubOutBox).2.1 y hyS).mp hw_m⟩⟩, rfl⟩)
            · rcases Finset.mem_image.mp hwC with ⟨z, hzC, rfl⟩
              exfalso
              exact Finset.disjoint_left.mp hChDisj
                ((hMemVsub chambers_in hSubInBox).2.2 z hzC hw_p)
                ((hMemVsub chambers_out hSubOutBox).2.2 z hzC hw_m)
        · intro hw
          rcases Finset.mem_union.mp hw with hwR | hwS
          · rcases Finset.mem_image.mp hwR with ⟨x, hxB, rfl⟩
            obtain ⟨hxR, hdec⟩ := Finset.mem_filter.mp hxB
            obtain ⟨h_in, h_out⟩ := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hdec
            exact Finset.mem_inter.mpr
              ⟨((hMemVsub chambers_in hSubInBox).1 x hxR).mpr h_in,
               ((hMemVsub chambers_out hSubOutBox).1 x hxR).mpr h_out⟩
          · rcases Finset.mem_image.mp hwS with ⟨y, hyB, rfl⟩
            obtain ⟨hyS, hdec⟩ := Finset.mem_filter.mp hyB
            obtain ⟨h_in, h_out⟩ := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hdec
            exact Finset.mem_inter.mpr
              ⟨((hMemVsub chambers_in hSubInBox).2.1 y hyS).mpr h_in,
               ((hMemVsub chambers_out hSubOutBox).2.1 y hyS).mpr h_out⟩
      have hVertsInterCard : (V_p ∩ V_m).card = R_bdry.card + S_bdry.card := by
        have hDisjSub : Disjoint (R_bdry.image ι) (S_bdry.image ι) :=
          Finset.disjoint_of_subset_left (Finset.image_subset_image (Finset.filter_subset _ R))
            (Finset.disjoint_of_subset_right (Finset.image_subset_image (Finset.filter_subset _ S)) hDisjRS)
        rw [hVertsInter, Finset.card_union_of_disjoint hDisjSub,
          hImgCardOnReal R_bdry (fun x hx => ((hMemR x).mp (Finset.mem_filter.mp hx).1).1),
          hImgCardOnReal S_bdry (fun y hy => ((hMemS y).mp (Finset.mem_filter.mp hy).1).1)]
      let P12_bdry := (R ×ˢ S_bdry).filter (fun p => @decide (arrSignLe p.1 p.2) (Classical.propDecidable _))
      have hEdgesInter : E_p ∩ E_m = P12_bdry.image pairΙ := by
        ext e
        simp only [Finset.mem_inter, Finset.mem_image, Prod.exists]
        constructor
        · rintro ⟨he_p, he_m⟩
          obtain ⟨_, he2, f_p, hf_p, hSub_p⟩ := Finset.mem_filter.mp he_p
          obtain ⟨_, _, f_m, hf_m, hSub_m⟩ := Finset.mem_filter.mp he_m
          obtain ⟨⟨⟨a_p, b_p⟩, c_p⟩, hq_p, rfl⟩ := (hTrisOfMem chambers_in f_p).mp hf_p
          obtain ⟨⟨⟨a_m, b_m⟩, c_m⟩, hq_m, rfl⟩ := (hTrisOfMem chambers_out f_m).mp hf_m
          obtain ⟨hq_pT, hc_p_in⟩ := (hMemTsub chambers_in _).mp hq_p
          obtain ⟨hq_mT, hc_m_out⟩ := (hMemTsub chambers_out _).mp hq_m
          obtain ⟨ha_pR, hb_pS, hc_pC, hab_p, hbc_p⟩ := (hMemTall _).mp hq_pT
          obtain ⟨_, _, _, _, hbc_m⟩ := (hMemTall _).mp hq_mT
          rcases hSub2Of3 he2 hSub_p with rfl | rfl | rfl
          · have hb_eq : b_p = b_m :=
              ((hTriMemIff hq_mT).2.1 hb_pS).mp (hSub_m (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            have hb_bdry : b_p ∈ S_bdry := Finset.mem_filter.mpr ⟨hb_pS,
              @decide_eq_true _ (Classical.propDecidable _)
                ⟨⟨c_p, hc_p_in, hbc_p⟩, ⟨c_m, hc_m_out, hb_eq ▸ hbc_m⟩⟩⟩
            exact ⟨a_p, b_p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_pR, hb_bdry⟩,
              @decide_eq_true _ (Classical.propDecidable _) hab_p⟩, rfl⟩
          · exfalso
            have hc_eq : c_p = c_m :=
              ((hTriMemIff hq_mT).2.2 hc_pC).mp (hSub_m (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            exact Finset.disjoint_left.mp hChDisj hc_p_in (hc_eq ▸ hc_m_out)
          · exfalso
            have hc_eq : c_p = c_m :=
              ((hTriMemIff hq_mT).2.2 hc_pC).mp (hSub_m (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            exact Finset.disjoint_left.mp hChDisj hc_p_in (hc_eq ▸ hc_m_out)
        · rintro ⟨a, b, hp, rfl⟩
          obtain ⟨hp_pr, hab⟩ := Finset.mem_filter.mp hp
          obtain ⟨haR, hbB⟩ := Finset.mem_product.mp hp_pr
          rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hab
          obtain ⟨hbS, hdec⟩ := Finset.mem_filter.mp hbB
          obtain ⟨⟨c_p, hc_p_in, hbc_p⟩, ⟨c_m, hc_m_out, hbc_m⟩⟩ :=
            (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hdec
          have hne : ι a ≠ ι b := fun h => Finset.disjoint_left.mp hDisjRS
            (Finset.mem_image_of_mem ι haR) (h ▸ Finset.mem_image_of_mem ι hbS)
          have hc_pC : c_p ∈ C := (hMemC c_p).mpr ⟨(hChIn_rk3 _ hc_p_in).1, (hChIn_rk3 _ hc_p_in).2,
            hLe_trans _ _ _ ((hMemS b).mp hbS).2.2 hbc_p⟩
          have hc_mC : c_m ∈ C := (hMemC c_m).mpr ⟨(hChOut_rk3 _ hc_m_out).1, (hChOut_rk3 _ hc_m_out).2,
            hLe_trans _ _ _ ((hMemS b).mp hbS).2.2 hbc_m⟩
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne,
              triOf ((a, b), c_p),
              (hTrisOfMem chambers_in _).mpr ⟨_, (hMemTsub chambers_in _).mpr
                ⟨(hMemTall _).mpr ⟨haR, hbS, hc_pC, hab, hbc_p⟩, hc_p_in⟩, rfl⟩,
              (hSubTriple (ι a) (ι b) (ι c_p)).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne,
              triOf ((a, b), c_m),
              (hTrisOfMem chambers_out _).mpr ⟨_, (hMemTsub chambers_out _).mpr
                ⟨(hMemTall _).mpr ⟨haR, hbS, hc_mC, hab, hbc_m⟩, hc_m_out⟩, rfl⟩,
              (hSubTriple (ι a) (ι b) (ι c_m)).1⟩⟩
      have hP12BdryCard : P12_bdry.card = 2 * S_bdry.card := by
        have hEq : P12_bdry = S_bdry.biUnion (fun τ₂ =>
            (@Finset.filter _ (fun τ₁ : ArrSign planes.length =>
              arrRank planes τ₁ = 1 ∧ arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂)
              (Classical.decPred _) (arrRealizable planes R_box)).image (fun τ₁ => (τ₁, τ₂))) := by
          ext ⟨a, b⟩
          simp only [P12_bdry, R, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
            Finset.mem_product, Prod.mk.injEq, @Finset.mem_filter _ _ (Classical.decPred _),
            @decide_eq_true_eq _ (Classical.propDecidable _)]
          constructor
          · rintro ⟨⟨⟨har, hr1, h0a⟩, hb⟩, hab⟩
            exact ⟨b, hb, a, ⟨har, hr1, h0a, hab⟩, rfl, rfl⟩
          · rintro ⟨b', hb, a', ⟨har, hr1, h0a, hab⟩, rfl, rfl⟩
            exact ⟨⟨⟨har, hr1, h0a⟩, hb⟩, hab⟩
        rw [hEq, Finset.card_biUnion]
        · have hS : ∑ τ₂ ∈ S_bdry, ((@Finset.filter _ (fun τ₁ : ArrSign planes.length =>
              arrRank planes τ₁ = 1 ∧ arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂)
              (Classical.decPred _) (arrRealizable planes R_box)).image (fun τ₁ => (τ₁, τ₂))).card =
              ∑ _τ₂ ∈ S_bdry, 2 := by
            refine Finset.sum_congr rfl fun τ₂ h2B => ?_
            obtain ⟨h2r, hr2, h02⟩ := (hMemS τ₂).mp (Finset.mem_filter.mp h2B).1
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
              hD02 τ₀ hτ₀_real τ₂ h2r hrk0 hr2 h02]
          rw [hS, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro x₁ _ x₂ _ hne
          refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
          rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
          exact hne (Prod.mk.inj hEq).2.symm
      have hEdgesInterCard : (E_p ∩ E_m).card = 2 * S_bdry.card := by
        rw [hEdgesInter,
          hPairΙInj
            (Finset.disjoint_of_subset_right
              (Finset.image_subset_image (Finset.filter_subset _ S)) hDisjRS)
            (fun x hx => ((hMemR x).mp hx).1)
            (fun y hy => ((hMemS y).mp (Finset.mem_filter.mp hy).1).1)
            P12_bdry (fun _ hp => Finset.mem_product.mp (Finset.mem_filter.mp hp).1),
          hP12BdryCard]
      have hRBdryEqSBdry : R_bdry.card = S_bdry.card := by
        have hDegRbdry : ∀ τ₁ ∈ R_bdry,
            (S_bdry.filter (fun τ₂ => @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))).card = 2 := by
          intro τ₁ h1B
          obtain ⟨h1R, hdec1⟩ := Finset.mem_filter.mp h1B
          obtain ⟨h1r, hr1, h01⟩ := (hMemR τ₁).mp h1R
          obtain ⟨⟨c_i1, hc_i1, h1_ci1⟩, ⟨c_o1, hc_o1, h1_co1⟩⟩ :=
            (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hdec1
          have h1_act : τ₁ ∈ arrActiveVerts planes R_box chambers_in :=
            (hActChar τ₁).mpr ⟨h1r, c_i1, hc_i1, h1_ci1⟩
          have h1_bdry : arrBary planes R_box τ₁ ∈ M₀ \ interior M₀ := by
            refine ⟨(hActBary τ₁ h1_act).2, fun hInt => ?_⟩
            have hc_o_in := (hSplitLocal τ₁ h1_act (by omega)).1 hInt c_o1 (hSubOutBox hc_o1) h1_co1
            exact Finset.disjoint_left.mp hChDisj hc_o_in hc_o1
          have hConnIn1 : IsChamberGraphConn planes R_box chambers_in τ₁ :=
            (((hSplitLocal τ₁ h1_act (by omega)).2 h1_bdry).2.2 (by omega)).1
          let U₁ := chambers_box.filter (fun c => @decide (arrSignLe τ₁ c) (Classical.propDecidable _))
          let W₁ := @Finset.filter _ (fun τ₂ : ArrSign planes.length =>
            arrRank planes τ₂ = 2 ∧ arrSignLe τ₁ τ₂)
            (Classical.decPred _) (arrRealizable planes R_box)
          let pairs₁ := (U₁ ×ˢ W₁).filter (fun p => @decide (arrSignLe p.2 p.1) (Classical.propDecidable _))
          let U_in₁ := chambers_in.filter (fun c => @decide (arrSignLe τ₁ c) (Classical.propDecidable _))
          have hDisj1 : Disjoint U₁ W₁ := by
            rw [Finset.disjoint_left]
            intro x hxU hxW
            have h3 := ((hBoxMem x).mp (Finset.mem_filter.mp hxU).1).2
            have h2 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hxW).2.1
            omega
          have hU1_ne : U₁.Nonempty := ⟨c_i1, Finset.mem_filter.mpr
            ⟨hSubInBox hc_i1, @decide_eq_true _ (Classical.propDecidable _) h1_ci1⟩⟩
          have hSub1 : ∀ p ∈ pairs₁, p.1 ∈ U₁ ∧ p.2 ∈ W₁ :=
            fun _ hp => Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          have hDegU1 : ∀ c ∈ U₁, (W₁.filter (fun w => (c, w) ∈ pairs₁)).card = 2 := by
            intro c hc
            obtain ⟨hc_box, hc_le⟩ := Finset.mem_filter.mp hc
            rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hc_le
            obtain ⟨hcr, hr3⟩ := (hBoxMem c).mp hc_box
            rw [← hD13 τ₁ h1r c hcr hr1 hr3 hc_le]
            congr 1; ext w
            simp only [W₁, pairs₁, Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _),
              Finset.mem_product, @decide_eq_true_eq _ (Classical.propDecidable _)]
            exact ⟨fun ⟨⟨hwr, hr2, h1w⟩, _, hwc⟩ => ⟨hwr, hr2, h1w, hwc⟩,
              fun ⟨hwr, hr2, h1w, hwc⟩ => ⟨⟨hwr, hr2, h1w⟩, ⟨hc, ⟨hwr, hr2, h1w⟩⟩, hwc⟩⟩
          have hDegW1 : ∀ w ∈ W₁, (U₁.filter (fun c => (c, w) ∈ pairs₁)).card = 2 := by
            intro w hw
            obtain ⟨hwr, hr2, h1w⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw
            have hw_open := hUpCube τ₁ h1r w hwr h1w (hR_open τ₁ h1R)
            rw [← hD23 w hwr hr2 hw_open]
            congr 1; ext c
            simp only [U₁, pairs₁, chambers_box, Finset.mem_filter,
              @Finset.mem_filter _ _ (Classical.decPred _),
              Finset.mem_product, @decide_eq_true_eq _ (Classical.propDecidable _)]
            exact ⟨fun ⟨⟨⟨hcr, hr3⟩, _⟩, _, hwc⟩ => ⟨hcr, hr3, hwc⟩,
              fun ⟨hcr, hr3, hwc⟩ =>
                ⟨⟨⟨hcr, hr3⟩, hLe_trans _ _ _ h1w hwc⟩,
                 ⟨⟨⟨hcr, hr3⟩, hLe_trans _ _ _ h1w hwc⟩, hw⟩, hwc⟩⟩
          have hConnU1 : ∀ c₁ ∈ U₁, ∀ c₂ ∈ U₁,
              Relation.ReflTransGen (fun a b =>
                a ∈ U₁ ∧ b ∈ U₁ ∧ ∃ w ∈ W₁, (a, w) ∈ pairs₁ ∧ (b, w) ∈ pairs₁) c₁ c₂ := by
            intro c₁ hc₁ c₂ hc₂
            obtain ⟨hc₁_b, hc₁_le⟩ := Finset.mem_filter.mp hc₁
            obtain ⟨hc₂_b, hc₂_le⟩ := Finset.mem_filter.mp hc₂
            rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hc₁_le hc₂_le
            refine hMapRTG ((hBoxConn τ₁ h1r (by omega) (hR_open τ₁ h1R)).2 c₁ hc₁_b c₂ hc₂_b hc₁_le hc₂_le) ?_
            rintro x y ⟨hx_b, hy_b, w, hwr, hr2, h1w, hwx, hwy⟩
            have hxU : x ∈ U₁ := Finset.mem_filter.mpr ⟨hx_b,
              @decide_eq_true _ (Classical.propDecidable _) (hLe_trans _ _ _ h1w hwx)⟩
            have hyU : y ∈ U₁ := Finset.mem_filter.mpr ⟨hy_b,
              @decide_eq_true _ (Classical.propDecidable _) (hLe_trans _ _ _ h1w hwy)⟩
            have hwW : w ∈ W₁ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hwr, hr2, h1w⟩
            exact ⟨hxU, hyU, w, hwW,
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxU, hwW⟩,
                @decide_eq_true _ (Classical.propDecidable _) hwx⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyU, hwW⟩,
                @decide_eq_true _ (Classical.propDecidable _) hwy⟩⟩
          have hUin1_sub : U_in₁ ⊆ U₁ := fun c hc => Finset.mem_filter.mpr
            ⟨hSubInBox (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩
          have hUin1_ne : U_in₁.Nonempty := ⟨c_i1, Finset.mem_filter.mpr
            ⟨hc_i1, @decide_eq_true _ (Classical.propDecidable _) h1_ci1⟩⟩
          have hUout1_ne : (U₁ \ U_in₁).Nonempty := ⟨c_o1, Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨hSubOutBox hc_o1, @decide_eq_true _ (Classical.propDecidable _) h1_co1⟩,
             fun hIn => Finset.disjoint_left.mp hChDisj (Finset.mem_filter.mp hIn).1 hc_o1⟩⟩
          have hConnUin1 : ∀ c₁ ∈ U_in₁, ∀ c₂ ∈ U_in₁,
              Relation.ReflTransGen (fun a b =>
                a ∈ U_in₁ ∧ b ∈ U_in₁ ∧ ∃ w ∈ W₁, (a, w) ∈ pairs₁ ∧ (b, w) ∈ pairs₁) c₁ c₂ := by
            intro c₁ hc₁ c₂ hc₂
            obtain ⟨hc₁_i, hc₁_le⟩ := Finset.mem_filter.mp hc₁
            obtain ⟨hc₂_i, hc₂_le⟩ := Finset.mem_filter.mp hc₂
            rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hc₁_le hc₂_le
            refine hMapRTG (hConnIn1 c₁ hc₁_i c₂ hc₂_i hc₁_le hc₂_le) ?_
            rintro x y ⟨hx_i, hy_i, w, hwr, hr2, h1w, hwx, hwy⟩
            have hxUin : x ∈ U_in₁ := Finset.mem_filter.mpr ⟨hx_i,
              @decide_eq_true _ (Classical.propDecidable _) (hLe_trans _ _ _ h1w hwx)⟩
            have hyUin : y ∈ U_in₁ := Finset.mem_filter.mpr ⟨hy_i,
              @decide_eq_true _ (Classical.propDecidable _) (hLe_trans _ _ _ h1w hwy)⟩
            have hwW : w ∈ W₁ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hwr, hr2, h1w⟩
            exact ⟨hxUin, hyUin, w, hwW,
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hUin1_sub hxUin, hwW⟩,
                @decide_eq_true _ (Classical.propDecidable _) hwx⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hUin1_sub hyUin, hwW⟩,
                @decide_eq_true _ (Classical.propDecidable _) hwy⟩⟩
          obtain ⟨hWcutCard2, _, _⟩ :=
            (hG2 U₁ W₁ pairs₁ hDisj1 hU1_ne hSub1 hDegU1 hDegW1 hConnU1).2
              U_in₁ hUin1_sub hUin1_ne hUout1_ne hConnUin1
          rw [← hWcutCard2]
          congr 1; ext w
          simp only [S_bdry, W₁, Finset.mem_filter, @Finset.mem_filter _ _ (Classical.decPred _),
            @decide_eq_true_eq _ (Classical.propDecidable _)]
          constructor
          · rintro ⟨⟨hwS, ⟨c_i, hc_i, hwc_i⟩, ⟨c_o, hc_o, hwc_o⟩⟩, h1w⟩
            obtain ⟨hwr, hr2, _⟩ := (hMemS w).mp hwS
            have hwW : w ∈ W₁ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hwr, hr2, h1w⟩
            have hSum2 := hDegW1 w hwW
            let F_i := U_in₁.filter (fun u => (u, w) ∈ pairs₁)
            let F_o := (U₁ \ U_in₁).filter (fun u => (u, w) ∈ pairs₁)
            have hDisjF : Disjoint F_i F_o :=
              Finset.disjoint_left.mpr fun u hu1 hu2 =>
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).2 (Finset.mem_filter.mp hu1).1
            have hUnionF : F_i ∪ F_o = U₁.filter (fun u => (u, w) ∈ pairs₁) := by
              ext u; simp only [F_i, F_o, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
              exact ⟨fun h => by rcases h with ⟨hu, hp⟩ | ⟨⟨hu, _⟩, hp⟩; exact ⟨hUin1_sub hu, hp⟩; exact ⟨hu, hp⟩,
                fun ⟨hu, hp⟩ => if hIn : u ∈ U_in₁ then Or.inl ⟨hIn, hp⟩ else Or.inr ⟨⟨hu, hIn⟩, hp⟩⟩
            have hPos_i : 0 < F_i.card := Finset.card_pos.mpr ⟨c_i, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hc_i, @decide_eq_true _ (Classical.propDecidable _) (hLe_trans _ _ _ h1w hwc_i)⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
                 ⟨hSubInBox hc_i, @decide_eq_true _ (Classical.propDecidable _) (hLe_trans _ _ _ h1w hwc_i)⟩, hwW⟩,
                @decide_eq_true _ (Classical.propDecidable _) hwc_i⟩⟩⟩
            have hPos_o : 0 < F_o.card := Finset.card_pos.mpr ⟨c_o, Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hSubOutBox hc_o,
                 @decide_eq_true _ (Classical.propDecidable _) (hLe_trans _ _ _ h1w hwc_o)⟩,
                fun hIn => Finset.disjoint_left.mp hChDisj (Finset.mem_filter.mp hIn).1 hc_o⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
                 ⟨hSubOutBox hc_o, @decide_eq_true _ (Classical.propDecidable _) (hLe_trans _ _ _ h1w hwc_o)⟩, hwW⟩,
                @decide_eq_true _ (Classical.propDecidable _) hwc_o⟩⟩⟩
            have hCardSum : F_i.card + F_o.card = 2 := by
              rw [← Finset.card_union_of_disjoint hDisjF, hUnionF, hSum2]
            exact ⟨⟨hwr, hr2, h1w⟩, by change F_i.card = 1; omega⟩
          · rintro ⟨⟨hwr, hr2, h1w⟩, hCard1⟩
            have hwW : w ∈ W₁ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hwr, hr2, h1w⟩
            have hwS : w ∈ S := (hMemS w).mpr ⟨hwr, hr2, hLe_trans _ _ _ h01 h1w⟩
            obtain ⟨c_i, hc_i_f⟩ := Finset.card_pos.mp (show 0 < (U_in₁.filter (fun u => (u, w) ∈ pairs₁)).card by omega)
            obtain ⟨hc_i_Uin, hci_p⟩ := Finset.mem_filter.mp hc_i_f
            have hwc_i := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp (Finset.mem_filter.mp hci_p).2
            have hLt : (U_in₁.filter (fun u => (u, w) ∈ pairs₁)).card <
                (U₁.filter (fun u => (u, w) ∈ pairs₁)).card := by
              rw [hCard1, hDegW1 w hwW]; omega
            have hNotSub : ¬ U₁.filter (fun u => (u, w) ∈ pairs₁) ⊆
                U_in₁.filter (fun u => (u, w) ∈ pairs₁) :=
              fun hSub => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hLt (Finset.card_le_card hSub))
            obtain ⟨c_o, hc_o_U1, hc_o_not⟩ := Finset.not_subset.mp hNotSub
            obtain ⟨hc_o_U, hco_p⟩ := Finset.mem_filter.mp hc_o_U1
            have hwc_o := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp (Finset.mem_filter.mp hco_p).2
            have hc_o_box := (Finset.mem_filter.mp hc_o_U).1
            rw [← hChUnion, Finset.mem_union] at hc_o_box
            rcases hc_o_box with hc_o_in | hc_o_out
            · exfalso; exact hc_o_not (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨hc_o_in, (Finset.mem_filter.mp hc_o_U).2⟩, hco_p⟩)
            · exact ⟨⟨hwS, ⟨c_i, (Finset.mem_filter.mp hc_i_Uin).1, hwc_i⟩, ⟨c_o, hc_o_out, hwc_o⟩⟩, h1w⟩
        have hP12Bdry_byR : P12_bdry.card = 2 * R_bdry.card := by
          have hEq : P12_bdry = R_bdry.biUnion (fun τ₁ =>
              (S_bdry.filter (fun τ₂ => @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))).image
                (fun τ₂ => (τ₁, τ₂))) := by
            ext ⟨a, b⟩
            simp only [P12_bdry, R_bdry, S_bdry, Finset.mem_filter, Finset.mem_biUnion,
              Finset.mem_image, Finset.mem_product, Prod.mk.injEq,
              @decide_eq_true_eq _ (Classical.propDecidable _)]
            constructor
            · rintro ⟨⟨haR, hbS, ⟨c_i, hc_i, hbc_i⟩, ⟨c_o, hc_o, hbc_o⟩⟩, hab⟩
              exact ⟨a, ⟨haR, ⟨c_i, hc_i, hLe_trans _ _ _ hab hbc_i⟩, ⟨c_o, hc_o, hLe_trans _ _ _ hab hbc_o⟩⟩,
                b, ⟨⟨hbS, ⟨c_i, hc_i, hbc_i⟩, ⟨c_o, hc_o, hbc_o⟩⟩, hab⟩, rfl, rfl⟩
            · rintro ⟨a', ⟨haR, _⟩, b', ⟨hbB, hab⟩, rfl, rfl⟩
              exact ⟨⟨haR, hbB⟩, hab⟩
          rw [hEq, Finset.card_biUnion]
          · have hS : ∑ τ₁ ∈ R_bdry,
                ((S_bdry.filter (fun τ₂ => @decide (arrSignLe τ₁ τ₂) (Classical.propDecidable _))).image
                  (fun τ₂ => (τ₁, τ₂))).card = ∑ _τ₁ ∈ R_bdry, 2 := by
              refine Finset.sum_congr rfl fun τ₁ h1B => ?_
              rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hDegRbdry τ₁ h1B]
            rw [hS, Finset.sum_const, smul_eq_mul, mul_comm]
          · intro x₁ _ x₂ _ hne
            refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
            rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩
            exact hne (Prod.mk.inj hEq).1.symm
        omega
      have hVpmSum : V_p.card + V_m.card = (R.card + S.card + C.card) + 2 * S_bdry.card := by
        have hIU := Finset.card_union_add_card_inter V_p V_m
        rw [hVertsUnion, hVall_card, hVertsInterCard, hRBdryEqSBdry] at hIU
        omega
      have hEpmSum : E_p.card + E_m.card = 6 * S.card + 2 * S_bdry.card := by
        have hIU := Finset.card_union_add_card_inter E_p E_m
        rw [hEdgesUnion, hEall_card, hEdgesInterCard] at hIU
        omega
      have hCout_not_in : c_out₀ ∉ chambers_in :=
        fun hIn => Finset.disjoint_left.mp hChDisj hIn hc_out₀
      obtain ⟨c_p, hc_p_in, c_m, hc_m_notin, hc_p_box, hc_m_box, b₀, hb₀r, hrb₀, h0b₀, hb₀_cp, hb₀_cm⟩ :=
        hCrossRTG chambers_in
          ((hBoxConn τ₀ hτ₀_real (by omega) hτ₀_open).2 c_in₀ (hSubInBox hc_in₀) c_out₀ (hSubOutBox hc_out₀)
            h0_cin₀ h0_cout₀)
          hc_in₀ hCout_not_in
      have hc_m_out : c_m ∈ chambers_out := by
        change c_m ∈ chambers_box at hc_m_box
        rw [← hChUnion, Finset.mem_union] at hc_m_box
        exact hc_m_box.resolve_left hc_m_notin
      have hb₀S : b₀ ∈ S := (hMemS b₀).mpr ⟨hb₀r, hrb₀, h0b₀⟩
      obtain ⟨a₀, ha₀R, ha₀b₀⟩ := hFill01 b₀ hb₀S
      let e₀ : Finset (Fin M_all) := {ι a₀, ι b₀}
      have he₀_card2 : e₀.card = 2 := Finset.card_pair fun h =>
        Finset.disjoint_left.mp hDisjRS (Finset.mem_image_of_mem ι ha₀R)
          (h ▸ Finset.mem_image_of_mem ι hb₀S)
      have hqp₀ : ((a₀, b₀), c_p) ∈ T_sub chambers_in :=
        (hMemTsub chambers_in _).mpr
          ⟨(hMemTall _).mpr ⟨ha₀R, hb₀S,
             (hMemC c_p).mpr ⟨((hBoxMem c_p).mp hc_p_box).1, ((hBoxMem c_p).mp hc_p_box).2,
               hLe_trans _ _ _ h0b₀ hb₀_cp⟩, ha₀b₀, hb₀_cp⟩, hc_p_in⟩
      have hqm₀ : ((a₀, b₀), c_m) ∈ T_sub chambers_out :=
        (hMemTsub chambers_out _).mpr
          ⟨(hMemTall _).mpr ⟨ha₀R, hb₀S,
             (hMemC c_m).mpr ⟨((hBoxMem c_m).mp hc_m_box).1, ((hBoxMem c_m).mp hc_m_box).2,
               hLe_trans _ _ _ h0b₀ hb₀_cm⟩, ha₀b₀, hb₀_cm⟩, hc_m_out⟩
      have he₀_mult_sum :
          ((T_sub chambers_in).filter (fun q => e₀ ⊆ triOf q)).card +
          ((T_sub chambers_out).filter (fun q => e₀ ⊆ triOf q)).card = 2 := by
        have hDisjF : Disjoint ((T_sub chambers_in).filter (fun q => e₀ ⊆ triOf q))
            ((T_sub chambers_out).filter (fun q => e₀ ⊆ triOf q)) :=
          Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hTsubDisj)
        have hUnionF : ((T_sub chambers_in).filter (fun q => e₀ ⊆ triOf q)) ∪
            ((T_sub chambers_out).filter (fun q => e₀ ⊆ triOf q)) =
            T_all.filter (fun q => e₀ ⊆ triOf q) := by
          rw [← Finset.filter_union, hTsubUnion]
        rw [← Finset.card_union_of_disjoint hDisjF, hUnionF]
        exact hTallEdgeMult2 e₀ he₀_card2
          ⟨((a₀, b₀), c_p), ((hMemTsub chambers_in _).mp hqp₀).1, (hSubTriple (ι a₀) (ι b₀) (ι c_p)).1⟩
      have he₀_pos_p : 0 < ((T_sub chambers_in).filter (fun q => e₀ ⊆ triOf q)).card :=
        Finset.card_pos.mpr ⟨((a₀, b₀), c_p), Finset.mem_filter.mpr
          ⟨hqp₀, (hSubTriple (ι a₀) (ι b₀) (ι c_p)).1⟩⟩
      have he₀_pos_m : 0 < ((T_sub chambers_out).filter (fun q => e₀ ⊆ triOf q)).card :=
        Finset.card_pos.mpr ⟨((a₀, b₀), c_m), Finset.mem_filter.mpr
          ⟨hqm₀, (hSubTriple (ι a₀) (ι b₀) (ι c_m)).1⟩⟩
      have he₀_mult_p : (tris_p.filter (fun f => decide (e₀ ⊆ f))).length = 1 := by
        rw [hTrisOfMult chambers_in e₀]; omega
      have he₀_mult_m : (tris_m.filter (fun f => decide (e₀ ⊆ f))).length = 1 := by
        rw [hTrisOfMult chambers_out e₀]; omega
      have hTrisSubVerts : ∀ chSet f, f ∈ trisOf chSet → f.card = 3 ∧ f ⊆ vertsOf chSet := by
        intro chSet f hf
        obtain ⟨q, hq, rfl⟩ := (hTrisOfMem chSet f).mp hf
        exact ⟨(hTriCard3 q ((hMemTsub chSet q).mp hq).1).1,
          fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, triOf q, hf, hw⟩⟩
      have hChiLe1_p : (V_p.card : ℤ) - (E_p.card : ℤ) + (tris_p.length : ℤ) ≤ 1 :=
        hEulerLe1 V_p tris_p (hTrisOfNodup chambers_in) (hTrisSubVerts chambers_in)
          hConnPlus (hDualSub chambers_in hSubInBox hConnChIn)
          (hTrisOfMultLe2 chambers_in) ⟨e₀, he₀_card2, he₀_mult_p⟩
      have hChiLe1_m : (V_m.card : ℤ) - (E_m.card : ℤ) + (tris_m.length : ℤ) ≤ 1 :=
        hEulerLe1 V_m tris_m (hTrisOfNodup chambers_out) (hTrisSubVerts chambers_out)
          hConnMinus (hDualSub chambers_out hSubOutBox hConnChOut)
          (hTrisOfMultLe2 chambers_out) ⟨e₀, he₀_card2, he₀_mult_m⟩
      refine ⟨hLkConnTrans hConnPlus, fun _ => ?_, fun hnb => absurd hBdryV hnb⟩
      change (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1
      rw [hLkVertsCardEq, hLkEdgesCardEq, hLkTrisLenEq]
      change (V_p.card : ℤ) - (E_p.card : ℤ) + (tris_p.length : ℤ) = 1
      have hVsumZ : (V_p.card : ℤ) + (V_m.card : ℤ) =
          (R.card : ℤ) + (S.card : ℤ) + (C.card : ℤ) + 2 * (S_bdry.card : ℤ) := by exact_mod_cast hVpmSum
      have hEsumZ : (E_p.card : ℤ) + (E_m.card : ℤ) =
          6 * (S.card : ℤ) + 2 * (S_bdry.card : ℤ) := by exact_mod_cast hEpmSum
      have hTsumZ : (tris_p.length : ℤ) + (tris_m.length : ℤ) = 4 * (S.card : ℤ) := by exact_mod_cast hTrisSum
      linarith
    · have hInt : arrBary planes R_box τ₀ ∈ interior M₀ := by
        by_contra hni; exact hBdryV (hBdryVertV.mpr ⟨hτ₀_M₀, hni⟩)
      have hC_sub_in : C ⊆ chambers_in := fun c hc =>
        (hSplitLocal τ₀ hτ₀_act (by omega)).1 hInt c (hC_sub_box hc) ((hMemC c).mp hc).2.2
      have hSubInBox : chambers_in ⊆ chambers_box :=
        fun c hc => hChUnion ▸ Finset.mem_union_left chambers_out hc
      have hTsubEqAll : T_sub chambers_in = T_all := by
        ext q
        simp only [hMemTsub, and_iff_left_iff_imp]
        exact fun hq => hC_sub_in ((hMemTall q).mp hq).2.2.1
      have hTrisIffAll : ∀ f, f ∈ trisOf chambers_in ↔ ∃ q ∈ T_all, f = triOf q := by
        intro f; rw [hTrisOfMem, hTsubEqAll]
      have hVpEqAll : vertsOf chambers_in = V_all := by
        rw [← hVall_eq]; ext w
        simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and, hTrisIffAll]
        exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hw⟩ => ⟨q, hq, hw⟩, fun ⟨q, hq, hw⟩ => ⟨_, ⟨q, hq, rfl⟩, hw⟩⟩
      have hEpEqAll : edgesOf chambers_in = E_all := by
        ext e
        simp only [edgesOf, E_all, Finset.mem_filter, Finset.mem_univ, true_and, hTrisIffAll]
        exact ⟨fun ⟨he2, _, ⟨q, hq, rfl⟩, hSub⟩ => ⟨he2, q, hq, hSub⟩,
          fun ⟨he2, q, hq, hSub⟩ => ⟨he2, _, ⟨q, hq, rfl⟩, hSub⟩⟩
      obtain ⟨_, c_in₀, hc_in₀, h0_cin₀⟩ := (hActChar τ₀).mp hτ₀_act
      have hConnInInt : IsChamberGraphConn planes R_box chambers_in τ₀ := by
        intro a ha b hb h0a h0b
        refine hMapRTG ((hBoxConn τ₀ hτ₀_real (by omega) hτ₀_open).2 a (hSubInBox ha) b (hSubInBox hb) h0a h0b) ?_
        rintro x y ⟨hx_b, hy_b, w, hwr, hr2, h0w, hwx, hwy⟩
        have hxC : x ∈ C := (hMemC x).mpr ⟨((hBoxMem x).mp hx_b).1, ((hBoxMem x).mp hx_b).2, hLe_trans _ _ _ h0w hwx⟩
        have hyC : y ∈ C := (hMemC y).mpr ⟨((hBoxMem y).mp hy_b).1, ((hBoxMem y).mp hy_b).2, hLe_trans _ _ _ h0w hwy⟩
        exact ⟨hC_sub_in hxC, hC_sub_in hyC, w, hwr, hr2, h0w, hwx, hwy⟩
      have hConnPlus : IsSimpleGraphConn (vertsOf chambers_in) (trisOf chambers_in) :=
        hConnSub chambers_in hSubInBox ⟨c_in₀, hc_in₀, h0_cin₀⟩ hConnInInt
      refine ⟨hLkConnTrans hConnPlus, fun hb => absurd hb hBdryV, fun _ => ?_⟩
      change (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2
      rw [hLkVertsCardEq, hLkEdgesCardEq, hLkTrisLenEq, hVpEqAll, hEpEqAll,
        hTrisOfLen chambers_in, hTsubEqAll, hVall_card, hEall_card, hTall_card]
      push_cast
      linarith [hEulerRSC]
  
  
  
  refine ⟨hBdrySpec.2.2.2.1, hBdrySpec.2.2.2.2.1, hLinksPos.1, ?_⟩
  intro v
  by_cases hrk0 : arrRank planes (arrVertOf planes R_box chambers_in v) = 0
  · exact hLinksZero v hrk0
  · exact hLinksPos.2 v (Nat.one_le_iff_ne_zero.mpr hrk0)

