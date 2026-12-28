import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part27
import Submission.ConwayDiagram.SharedPL.Part50
import Submission.ConwayDiagram.SharedPL.Part51

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem sd_vertex_link_conn_and_euler : ∀ (M : Set R3) (K₀ : CombMan3),
      IsValidCombMan3 M K₀ →
      let K₁ := sdCombMan K₀
      ∀ u : Fin K₁.n,
        let lkTris := (K₁.tets.filter (fun q => decide (u ∈ tetFinset q))).map (fun q => tetFinset q \ {u})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K₁.n))).filter
          (fun s => s.card = 2 ∧ ∃ F ∈ lkTris, s ⊆ F)
        let lkVerts := Finset.univ.filter (fun w => ∃ F ∈ lkTris, w ∈ F)
        IsSimpleGraphConn lkVerts lkTris ∧
        ((∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) :=
by
  
  
  
  let ToolkitProp : Prop :=
    (∀ {N : ℕ} (B V_A : Finset (Fin N)) (E_A : Finset (Finset (Fin N)))
        (lkTris : List (Finset (Fin N))),
      Disjoint B V_A →
      B.Nonempty →
      E_A.Nonempty →
      (∀ e ∈ E_A, e.card = 2 ∧ e ⊆ V_A) →
      (∀ a ∈ V_A, ∃ e ∈ E_A, a ∈ e) →
      lkTris.Nodup →
      (∀ F : Finset (Fin N), F ∈ lkTris ↔ ∃ b ∈ B, ∃ e ∈ E_A, F = insert b e) →
      let lkEdgesSet := (Finset.univ : Finset (Finset (Fin N))).filter
        (fun s => s.card = 2 ∧ ∃ F ∈ lkTris, s ⊆ F)
      let lkVerts := Finset.univ.filter (fun w : Fin N => ∃ F ∈ lkTris, w ∈ F)
      IsSimpleGraphConn lkVerts lkTris ∧
      (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) =
        (B.card : ℤ) + (1 - (B.card : ℤ)) * ((V_A.card : ℤ) - (E_A.card : ℤ))) ∧
    (∀ {n₀ : ℕ} (lkEdges : List (Finset (Fin n₀))),
      lkEdges.Nodup →
      (∀ s ∈ lkEdges, s.card = 2) →
      let lkVerts := Finset.univ.filter (fun u : Fin n₀ => ∃ s ∈ lkEdges, u ∈ s)
      (((lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) →
        lkVerts.card = lkEdges.length + 1) ∧
      ((∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) →
        lkVerts.card = lkEdges.length)) ∧
    (∀ {n₀ N : ℕ} (Φ : Fin N → Finset (Fin n₀))
        (tris₀ : List (Finset (Fin n₀))) (sdTris : List (Finset (Fin N))),
      Function.Injective Φ →
      tris₀ ≠ [] →
      tris₀.Nodup →
      (∀ f' ∈ tris₀, f'.card = 3) →
      (∀ f' ∈ tris₀, ∀ d : Finset (Fin n₀), d.Nonempty → d ⊆ f' → ∃ w : Fin N, Φ w = d) →
      sdTris.Nodup →
      (∀ F : Finset (Fin N), F ∈ sdTris ↔
        ∃ w₁ w₂ w₃ : Fin N, F = {w₁, w₂, w₃} ∧
          (Φ w₁).card = 1 ∧ (Φ w₂).card = 2 ∧ Φ w₃ ∈ tris₀ ∧
          Φ w₁ ⊆ Φ w₂ ∧ Φ w₂ ⊆ Φ w₃) →
      let edgesSet₀ := (Finset.univ : Finset (Finset (Fin n₀))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ tris₀, s ⊆ f)
      let verts₀ := Finset.univ.filter (fun u : Fin n₀ => ∃ f ∈ tris₀, u ∈ f)
      let sdEdgesSet := (Finset.univ : Finset (Finset (Fin N))).filter
        (fun s => s.card = 2 ∧ ∃ F ∈ sdTris, s ⊆ F)
      let sdVerts := Finset.univ.filter (fun w : Fin N => ∃ F ∈ sdTris, w ∈ F)
      (IsSimpleGraphConn verts₀ tris₀ → IsSimpleGraphConn sdVerts sdTris) ∧
      (sdVerts.card : ℤ) - (sdEdgesSet.card : ℤ) + (sdTris.length : ℤ) =
        (verts₀.card : ℤ) - (edgesSet₀.card : ℤ) + (tris₀.length : ℤ))

  have hTool : ToolkitProp := by
    refine ⟨?_, ?_, ?_⟩
    · intro N B V_A E_A lkTris hDisj hB_ne hEA_ne hEA hVA hNodup hTris
      dsimp only
      let lkEdgesSet := (Finset.univ : Finset (Finset (Fin N))).filter
        (fun s => s.card = 2 ∧ ∃ F ∈ lkTris, s ⊆ F)
      let lkVerts := Finset.univ.filter (fun w : Fin N => ∃ F ∈ lkTris, w ∈ F)
      obtain ⟨b₀, hb₀⟩ := hB_ne
      obtain ⟨e₀, he₀⟩ := hEA_ne
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by rw [(hEA e₀ he₀).1]; omega)
      have hNotB : ∀ e ∈ E_A, ∀ x ∈ e, x ∉ B :=
        fun e he x hxe hxB => Finset.disjoint_left.mp hDisj hxB ((hEA e he).2 hxe)
      have hTrisCard : lkTris.length = B.card * E_A.card := by
        have hToFin : lkTris.toFinset = (B ×ˢ E_A).image (fun p => insert p.1 p.2) := by
          ext F
          simp only [List.mem_toFinset, hTris, Finset.mem_image, Finset.mem_product, Prod.exists]
          constructor
          · rintro ⟨b, hb, e, he, rfl⟩; exact ⟨b, e, ⟨hb, he⟩, rfl⟩
          · rintro ⟨b, e, ⟨hb, he⟩, rfl⟩; exact ⟨b, hb, e, he, rfl⟩
        have hInj : Set.InjOn (fun p : Fin N × Finset (Fin N) => insert p.1 p.2)
            ((B ×ˢ E_A : Finset _) : Set _) := by
          rintro ⟨b₁, e₁⟩ hp₁ ⟨b₂, e₂⟩ hp₂ hEq
          obtain ⟨hb₁, he₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
          obtain ⟨hb₂, he₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
          dsimp only at hEq
          have hb₁_in : b₁ ∈ insert b₂ e₂ := by rw [← hEq]; simp
          have hb_eq : b₁ = b₂ := by
            rcases Finset.mem_insert.mp hb₁_in with h | h
            · exact h
            · exact absurd hb₁ (hNotB e₂ he₂ b₁ h)
          have hb₁_not : b₁ ∉ e₁ := fun h => hNotB e₁ he₁ b₁ h hb₁
          have hb₂_not : b₂ ∉ e₂ := fun h => hNotB e₂ he₂ b₂ h hb₂
          have he_eq : e₁ = e₂ := by
            calc e₁ = (insert b₁ e₁).erase b₁ := (Finset.erase_insert hb₁_not).symm
              _ = (insert b₂ e₂).erase b₂ := by rw [hEq, hb_eq]
              _ = e₂ := Finset.erase_insert hb₂_not
          exact Prod.ext hb_eq he_eq
        calc lkTris.length = lkTris.toFinset.card := (List.toFinset_card_of_nodup hNodup).symm
          _ = ((B ×ˢ E_A).image (fun p => insert p.1 p.2)).card := by rw [hToFin]
          _ = (B ×ˢ E_A).card := Finset.card_image_of_injOn hInj
          _ = B.card * E_A.card := Finset.card_product B E_A
      have hVertsEq : lkVerts = B ∪ V_A := by
        ext w
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨F, hF, hwF⟩
          obtain ⟨b, hb, e, he, rfl⟩ := (hTris F).mp hF
          rcases Finset.mem_insert.mp hwF with rfl | hwe
          · exact Or.inl hb
          · exact Or.inr ((hEA e he).2 hwe)
        · rintro (hwB | hwA)
          · exact ⟨insert w e₀, (hTris _).mpr ⟨w, hwB, e₀, he₀, rfl⟩, Finset.mem_insert_self _ _⟩
          · obtain ⟨e, he, hwe⟩ := hVA w hwA
            exact ⟨insert b₀ e, (hTris _).mpr ⟨b₀, hb₀, e, he, rfl⟩, Finset.mem_insert_of_mem hwe⟩
      have hVertsCard : lkVerts.card = B.card + V_A.card := by
        rw [hVertsEq, Finset.card_union_of_disjoint hDisj]
      have hConn : IsSimpleGraphConn lkVerts lkTris := by
        refine ⟨⟨b₀, by rw [hVertsEq]; exact Finset.mem_union_left _ hb₀⟩, ?_⟩
        let R : Fin N → Fin N → Prop := fun x y => ∃ F ∈ lkTris, x ∈ F ∧ y ∈ F
        have hSym : ∀ {x y : Fin N}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
          intro x y h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            rcases hstep with ⟨F, hF, hc, hd⟩
            exact (Relation.ReflTransGen.single ⟨F, hF, hd, hc⟩).trans ih
        have hToB0 : ∀ w ∈ lkVerts, Relation.ReflTransGen R b₀ w := by
          intro w hw
          rw [hVertsEq, Finset.mem_union] at hw
          rcases hw with hwB | hwA
          · refine Relation.ReflTransGen.trans
              (Relation.ReflTransGen.single
                ⟨insert b₀ e₀, (hTris _).mpr ⟨b₀, hb₀, e₀, he₀, rfl⟩,
                 Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ha₀⟩)
              (Relation.ReflTransGen.single
                ⟨insert w e₀, (hTris _).mpr ⟨w, hwB, e₀, he₀, rfl⟩,
                 Finset.mem_insert_of_mem ha₀, Finset.mem_insert_self _ _⟩)
          · obtain ⟨e, he, hwe⟩ := hVA w hwA
            exact Relation.ReflTransGen.single
              ⟨insert b₀ e, (hTris _).mpr ⟨b₀, hb₀, e, he, rfl⟩,
               Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hwe⟩
        intro w₁ hw₁ w₂ hw₂
        exact (hSym (hToB0 w₁ hw₁)).trans (hToB0 w₂ hw₂)
      let E_join : Finset (Finset (Fin N)) :=
        (B ×ˢ V_A).image (fun p => ({p.1, p.2} : Finset (Fin N)))
      have hEdgesEq : lkEdgesSet = E_A ∪ E_join := by
        ext s
        simp only [lkEdgesSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨hs_card, F, hF, hsF⟩
          obtain ⟨b, hb, e, he, rfl⟩ := (hTris F).mp hF
          by_cases hbs : b ∈ s
          · have hs_er : (s.erase b).card = 1 := by
              rw [Finset.card_erase_of_mem hbs, hs_card]
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs_er
            have ha_er : a ∈ s.erase b := by rw [ha]; simp
            have ha_ne_b : a ≠ b := Finset.ne_of_mem_erase ha_er
            have ha_in_F : a ∈ insert b e := hsF (Finset.mem_of_mem_erase ha_er)
            have ha_e : a ∈ e := by
              rcases Finset.mem_insert.mp ha_in_F with rfl | h
              · exact absurd rfl ha_ne_b
              · exact h
            have hs_pair : s = {b, a} := by rw [← Finset.insert_erase hbs, ha]
            right
            rw [Finset.mem_image]
            exact ⟨(b, a), Finset.mem_product.mpr ⟨hb, (hEA e he).2 ha_e⟩, hs_pair.symm⟩
          · have hse : s ⊆ e := by
              intro x hx
              rcases Finset.mem_insert.mp (hsF hx) with rfl | h
              · exact absurd hx hbs
              · exact h
            left
            rw [Finset.eq_of_subset_of_card_le hse (by rw [(hEA e he).1, hs_card])]
            exact he
        · rintro (hsEA | hsEJ)
          · exact ⟨(hEA s hsEA).1, insert b₀ s, (hTris _).mpr ⟨b₀, hb₀, s, hsEA, rfl⟩,
              Finset.subset_insert _ _⟩
          · rcases Finset.mem_image.mp hsEJ with ⟨⟨b, a⟩, hba, rfl⟩
            obtain ⟨hb, ha⟩ := Finset.mem_product.mp hba
            obtain ⟨e, he, hae⟩ := hVA a ha
            have hba_ne : b ≠ a := fun h => Finset.disjoint_left.mp hDisj hb (h ▸ ha)
            refine ⟨Finset.card_pair hba_ne, insert b e, (hTris _).mpr ⟨b, hb, e, he, rfl⟩, ?_⟩
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr hae
      have hEdgesDisj : Disjoint E_A E_join := by
        rw [Finset.disjoint_left]
        intro s hsEA hsEJ
        rcases Finset.mem_image.mp hsEJ with ⟨⟨b, a⟩, hba, rfl⟩
        exact hNotB _ hsEA b (by simp) (Finset.mem_product.mp hba).1
      have hEJoinCard : E_join.card = B.card * V_A.card := by
        dsimp only [E_join]
        rw [Finset.card_image_of_injOn]
        · exact Finset.card_product B V_A
        · rintro ⟨b₁, a₁⟩ hp₁ ⟨b₂, a₂⟩ hp₂ hEq
          obtain ⟨hb₁, ha₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
          obtain ⟨hb₂, ha₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
          dsimp only at hEq
          have hb₁_in : b₁ ∈ ({b₂, a₂} : Finset (Fin N)) := by rw [← hEq]; simp
          have hb_eq : b₁ = b₂ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb₁_in
            rcases hb₁_in with h | h
            · exact h
            · exact absurd (h ▸ hb₁) (Finset.disjoint_right.mp hDisj ha₂)
          have ha₁_in : a₁ ∈ ({b₂, a₂} : Finset (Fin N)) := by rw [← hEq]; simp
          have ha_eq : a₁ = a₂ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁_in
            rcases ha₁_in with h | h
            · exact absurd (h ▸ ha₁) (Finset.disjoint_left.mp hDisj hb₂)
            · exact h
          exact Prod.ext hb_eq ha_eq
      have hEdgesCard : lkEdgesSet.card = E_A.card + B.card * V_A.card := by
        rw [hEdgesEq, Finset.card_union_of_disjoint hEdgesDisj, hEJoinCard]
      refine ⟨hConn, ?_⟩
      change (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = _
      rw [hVertsCard, hEdgesCard, hTrisCard]
      push_cast
      ring

    · intro n₀ lkEdges hNodup hCard2
      dsimp only
      let lkVerts := Finset.univ.filter (fun u : Fin n₀ => ∃ s ∈ lkEdges, u ∈ s)
      let deg : Fin n₀ → ℕ := fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length
      let S : Finset (Finset (Fin n₀)) := lkEdges.toFinset
      have hScard : S.card = lkEdges.length := List.toFinset_card_of_nodup hNodup
      have hDegEq : ∀ u : Fin n₀, deg u = ∑ s ∈ S, if u ∈ s then 1 else 0 := by
        intro u
        have hFN : (lkEdges.filter (fun s => decide (u ∈ s))).Nodup := hNodup.filter _
        have hSetEq : (lkEdges.filter (fun s => decide (u ∈ s))).toFinset =
            S.filter (fun s => u ∈ s) := by
          ext s
          simp [S]
        calc deg u
            = (lkEdges.filter (fun s => decide (u ∈ s))).toFinset.card :=
                (List.toFinset_card_of_nodup hFN).symm
          _ = (S.filter (fun s => u ∈ s)).card := by rw [hSetEq]
          _ = ∑ s ∈ S, if u ∈ s then 1 else 0 := Finset.card_filter (fun s => u ∈ s) S
      have hHandshake : ∑ u ∈ lkVerts, deg u = 2 * lkEdges.length := by
        calc ∑ u ∈ lkVerts, deg u
            = ∑ u ∈ lkVerts, ∑ s ∈ S, (if u ∈ s then 1 else 0) :=
                Finset.sum_congr rfl fun u _ => hDegEq u
          _ = ∑ s ∈ S, ∑ u ∈ lkVerts, (if u ∈ s then 1 else 0) := Finset.sum_comm
          _ = ∑ s ∈ S, 2 := by
                refine Finset.sum_congr rfl fun s hs => ?_
                have hs_mem : s ∈ lkEdges := List.mem_toFinset.mp hs
                have hFiltEq : lkVerts.filter (fun u => u ∈ s) = s := by
                  ext u
                  simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun h => h.2, fun hu => ⟨⟨s, hs_mem, hu⟩, hu⟩⟩
                rw [← Finset.card_filter, hFiltEq, hCard2 s hs_mem]
          _ = S.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ = 2 * lkEdges.length := by rw [hScard]; ring
      refine ⟨?_, ?_⟩
      · rintro ⟨hV1_card, hDeg12⟩
        change (lkVerts.filter (fun u => deg u = 1)).card = 2 at hV1_card
        change lkVerts.card = lkEdges.length + 1
        have hPartCard : (lkVerts.filter (fun u => deg u = 1)).card +
            (lkVerts.filter (fun u => ¬ deg u = 1)).card = lkVerts.card := by
          have hUn : lkVerts.filter (fun u => deg u = 1) ∪
              lkVerts.filter (fun u => ¬ deg u = 1) = lkVerts := by
            ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          have hDj : Disjoint (lkVerts.filter (fun u => deg u = 1))
              (lkVerts.filter (fun u => ¬ deg u = 1)) := by
            rw [Finset.disjoint_left]; intro u h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          rw [← Finset.card_union_of_disjoint hDj, hUn]
        have hPartSum : (∑ u ∈ lkVerts.filter (fun u => deg u = 1), deg u) +
            (∑ u ∈ lkVerts.filter (fun u => ¬ deg u = 1), deg u) = ∑ u ∈ lkVerts, deg u :=
          Finset.sum_filter_add_sum_filter_not lkVerts (fun u => deg u = 1) deg
        have hSum1 : ∑ u ∈ lkVerts.filter (fun u => deg u = 1), deg u = 2 := by
          calc ∑ u ∈ lkVerts.filter (fun u => deg u = 1), deg u
              = ∑ _u ∈ lkVerts.filter (fun u => deg u = 1), 1 :=
                  Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
            _ = (lkVerts.filter (fun u => deg u = 1)).card * 1 := by rw [Finset.sum_const, smul_eq_mul]
            _ = 2 := by rw [hV1_card, mul_one]
        have hSum2 : ∑ u ∈ lkVerts.filter (fun u => ¬ deg u = 1), deg u =
            (lkVerts.filter (fun u => ¬ deg u = 1)).card * 2 := by
          calc ∑ u ∈ lkVerts.filter (fun u => ¬ deg u = 1), deg u
              = ∑ _u ∈ lkVerts.filter (fun u => ¬ deg u = 1), 2 := by
                  refine Finset.sum_congr rfl fun u hu => ?_
                  obtain ⟨hu_v, hu_ne1⟩ := Finset.mem_filter.mp hu
                  rcases hDeg12 u hu_v with h1 | h2
                  · exact absurd h1 hu_ne1
                  · exact h2
            _ = (lkVerts.filter (fun u => ¬ deg u = 1)).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        rw [hSum1, hSum2, hHandshake] at hPartSum
        rw [hV1_card] at hPartCard
        omega
      · intro hDeg2
        change lkVerts.card = lkEdges.length
        have hSum2 : ∑ u ∈ lkVerts, deg u = lkVerts.card * 2 := by
          calc ∑ u ∈ lkVerts, deg u
              = ∑ _u ∈ lkVerts, 2 := Finset.sum_congr rfl fun u hu => hDeg2 u hu
            _ = lkVerts.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        rw [hHandshake] at hSum2
        omega

    · intro n₀ N Φ tris₀ sdTris hΦ_inj hTris_ne hTris_nodup hCard3 hLift hSd_nodup hSdTris
      dsimp only
      let edgesSet₀ := (Finset.univ : Finset (Finset (Fin n₀))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ tris₀, s ⊆ f)
      let verts₀ := Finset.univ.filter (fun u : Fin n₀ => ∃ f ∈ tris₀, u ∈ f)
      let sdEdgesSet := (Finset.univ : Finset (Finset (Fin N))).filter
        (fun s => s.card = 2 ∧ ∃ F ∈ sdTris, s ⊆ F)
      let sdVerts := Finset.univ.filter (fun w : Fin N => ∃ F ∈ sdTris, w ∈ F)
      let F₀ : Finset (Finset (Fin n₀)) := tris₀.toFinset
      have hF₀_card : F₀.card = tris₀.length := List.toFinset_card_of_nodup hTris_nodup
      have hPairInj : ∀ {a₁ b₁ a₂ b₂ : Finset (Fin n₀)},
          a₁.card < b₁.card → a₂.card = a₁.card → b₂.card = b₁.card →
          ({a₁, b₁} : Finset (Finset (Fin n₀))) = {a₂, b₂} → a₁ = a₂ ∧ b₁ = b₂ := by
        intro a₁ b₁ a₂ b₂ hlt ha hb hEq
        have ha₁_in : a₁ ∈ ({a₂, b₂} : Finset (Finset (Fin n₀))) := by rw [← hEq]; simp
        have hb₁_in : b₁ ∈ ({a₂, b₂} : Finset (Finset (Fin n₀))) := by rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁_in hb₁_in
        refine ⟨?_, ?_⟩
        · rcases ha₁_in with h | h
          · exact h
          · exfalso; have := congrArg Finset.card h; omega
        · rcases hb₁_in with h | h
          · exfalso; have := congrArg Finset.card h; omega
          · exact h
      have hSdTrisLen : sdTris.length = 6 * tris₀.length := by
        let Sig3 := F₀.sigma (fun f' => f'.sigma (fun y₁ => f'.erase y₁))
        let mkFlag3 : (Σ f' : Finset (Fin n₀), Σ _ : Fin n₀, Fin n₀) → Finset (Finset (Fin n₀)) :=
          fun p => {{p.2.1}, {p.2.1, p.2.2}, p.1}
        have hImgEq : sdTris.toFinset.image (Finset.image Φ) = Sig3.image mkFlag3 := by
          ext S
          simp only [Finset.mem_image, List.mem_toFinset]
          constructor
          · rintro ⟨F, hF, rfl⟩
            obtain ⟨w₁, w₂, w₃, rfl, hc1, hc2, hw3_mem, h12, h23⟩ := (hSdTris F).mp hF
            obtain ⟨y₁, hy₁⟩ := Finset.card_eq_one.mp hc1
            have hd12 : (Φ w₂ \ Φ w₁).card = 1 := by
              rw [Finset.card_sdiff_of_subset h12, hc2, hc1]
            obtain ⟨y₂, hy₂⟩ := Finset.card_eq_one.mp hd12
            have hy₂_in : y₂ ∈ Φ w₂ \ Φ w₁ := by rw [hy₂]; simp
            have hy₁_ne_y₂ : y₂ ≠ y₁ := by
              intro h; exact (Finset.mem_sdiff.mp hy₂_in).2 (by rw [hy₁, h]; simp)
            have hw2_eq : Φ w₂ = {y₁, y₂} := by
              calc Φ w₂ = Φ w₂ \ Φ w₁ ∪ Φ w₁ := (Finset.sdiff_union_of_subset h12).symm
                _ = {y₂} ∪ {y₁} := by rw [hy₂, hy₁]
                _ = {y₁, y₂} := by ext z; simp [or_comm]
            have hy₁_f : y₁ ∈ Φ w₃ := h23 (h12 (by rw [hy₁]; simp))
            have hy₂_er : y₂ ∈ (Φ w₃).erase y₁ :=
              Finset.mem_erase.mpr ⟨hy₁_ne_y₂, h23 (Finset.mem_sdiff.mp hy₂_in).1⟩
            refine ⟨⟨Φ w₃, ⟨y₁, y₂⟩⟩,
              Finset.mem_sigma.mpr ⟨List.mem_toFinset.mpr hw3_mem,
                Finset.mem_sigma.mpr ⟨hy₁_f, hy₂_er⟩⟩, ?_⟩
            simp [mkFlag3, hy₁, hw2_eq]
          · rintro ⟨⟨f', ⟨y₁, y₂⟩⟩, hp, rfl⟩
            obtain ⟨hf'F₀, hp2⟩ := Finset.mem_sigma.mp hp
            obtain ⟨hy₁_f, hy₂_er⟩ := Finset.mem_sigma.mp hp2
            have hf'_mem : f' ∈ tris₀ := List.mem_toFinset.mp hf'F₀
            have hy₂_ne : y₂ ≠ y₁ := Finset.ne_of_mem_erase hy₂_er
            have hy₂_f : y₂ ∈ f' := Finset.mem_of_mem_erase hy₂_er
            have hsub1 : ({y₁} : Finset (Fin n₀)) ⊆ f' := Finset.singleton_subset_iff.mpr hy₁_f
            have hsub2 : ({y₁, y₂} : Finset (Fin n₀)) ⊆ f' := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            obtain ⟨w₁, hw₁⟩ := hLift f' hf'_mem {y₁} (Finset.singleton_nonempty _) hsub1
            obtain ⟨w₂, hw₂⟩ := hLift f' hf'_mem {y₁, y₂} (Finset.insert_nonempty _ _) hsub2
            obtain ⟨w₃, hw₃⟩ := hLift f' hf'_mem f'
              (Finset.card_pos.mp (by rw [hCard3 f' hf'_mem]; omega)) Finset.Subset.rfl
            refine ⟨{w₁, w₂, w₃}, ?_, ?_⟩
            · rw [hSdTris]
              exact ⟨w₁, w₂, w₃, rfl,
                by rw [hw₁, Finset.card_singleton],
                by rw [hw₂, Finset.card_pair hy₂_ne.symm],
                by rw [hw₃]; exact hf'_mem,
                by rw [hw₁, hw₂]; intro z hz; simp only [Finset.mem_singleton] at hz; simp [hz],
                by rw [hw₂, hw₃]; exact hsub2⟩
            · simp [mkFlag3, hw₁, hw₂, hw₃]
        have hInjFlag3 : Set.InjOn mkFlag3 (Sig3 : Set _) := by
          rintro ⟨f₁, ⟨x₁, x₂⟩⟩ hp₁ ⟨f₂, ⟨y₁, y₂⟩⟩ hp₂ hEq
          obtain ⟨hf₁F, hp1'⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁)
          obtain ⟨_, hx₂_er⟩ := Finset.mem_sigma.mp hp1'
          obtain ⟨hf₂F, hp2'⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂)
          obtain ⟨_, hy₂_er⟩ := Finset.mem_sigma.mp hp2'
          have hx12 : x₁ ≠ x₂ := (Finset.ne_of_mem_erase hx₂_er).symm
          have hy12 : y₁ ≠ y₂ := (Finset.ne_of_mem_erase hy₂_er).symm
          have hcf1 : f₁.card = 3 := hCard3 f₁ (List.mem_toFinset.mp hf₁F)
          have hcf2 : f₂.card = 3 := hCard3 f₂ (List.mem_toFinset.mp hf₂F)
          have hc_x2 : ({x₁, x₂} : Finset (Fin n₀)).card = 2 := Finset.card_pair hx12
          have hc_y2 : ({y₁, y₂} : Finset (Fin n₀)).card = 2 := Finset.card_pair hy12
          dsimp only [mkFlag3] at hEq
          have hf_in : f₁ ∈ ({{y₁}, {y₁, y₂}, f₂} : Finset (Finset (Fin n₀))) := by
            rw [← hEq]; simp
          have hx1_in : ({x₁} : Finset (Fin n₀)) ∈ ({{y₁}, {y₁, y₂}, f₂} : Finset (Finset (Fin n₀))) := by
            rw [← hEq]; simp
          have hx2_in : ({x₁, x₂} : Finset (Fin n₀)) ∈ ({{y₁}, {y₁, y₂}, f₂} : Finset (Finset (Fin n₀))) := by
            rw [← hEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf_in hx1_in hx2_in
          have hf_eq : f₁ = f₂ := by
            rcases hf_in with h | h | h
            · exfalso; have := congrArg Finset.card h; simp [hcf1] at this
            · exfalso; have := congrArg Finset.card h; rw [hcf1, hc_y2] at this; omega
            · exact h
          have hs1_eq : ({x₁} : Finset (Fin n₀)) = {y₁} := by
            rcases hx1_in with h | h | h
            · exact h
            · exfalso; have := congrArg Finset.card h; rw [Finset.card_singleton, hc_y2] at this; omega
            · exfalso; have := congrArg Finset.card h; rw [Finset.card_singleton, hcf2] at this; omega
          have hx1_eq : x₁ = y₁ := Finset.singleton_inj.mp hs1_eq
          have hs2_eq : ({x₁, x₂} : Finset (Fin n₀)) = {y₁, y₂} := by
            rcases hx2_in with h | h | h
            · exfalso; have := congrArg Finset.card h; rw [hc_x2, Finset.card_singleton] at this; omega
            · exact h
            · exfalso; have := congrArg Finset.card h; rw [hc_x2, hcf2] at this; omega
          have hx2_eq : x₂ = y₂ := by
            have : x₂ ∈ ({y₁, y₂} : Finset (Fin n₀)) := by rw [← hs2_eq]; simp
            rw [← hx1_eq] at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h
            · exact absurd h.symm hx12
            · exact h
          subst hf_eq hx1_eq hx2_eq
          rfl
        have hSig3_card : Sig3.card = 6 * tris₀.length := by
          dsimp only [Sig3]
          rw [Finset.card_sigma]
          have hInner : ∀ f' ∈ F₀, (f'.sigma (fun y₁ => f'.erase y₁)).card = 6 := by
            intro f' hf'
            have hcf : f'.card = 3 := hCard3 f' (List.mem_toFinset.mp hf')
            rw [Finset.card_sigma]
            calc ∑ y₁ ∈ f', (f'.erase y₁).card
                = ∑ _y₁ ∈ f', 2 := by
                    refine Finset.sum_congr rfl fun y₁ hy₁ => ?_
                    rw [Finset.card_erase_of_mem hy₁, hcf]
              _ = f'.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
              _ = 6 := by rw [hcf]
          calc ∑ f' ∈ F₀, (f'.sigma (fun y₁ => f'.erase y₁)).card
              = ∑ _f' ∈ F₀, 6 := Finset.sum_congr rfl hInner
            _ = F₀.card * 6 := by rw [Finset.sum_const, smul_eq_mul]
            _ = 6 * tris₀.length := by rw [hF₀_card]; ring
        calc sdTris.length
            = sdTris.toFinset.card := (List.toFinset_card_of_nodup hSd_nodup).symm
          _ = (sdTris.toFinset.image (Finset.image Φ)).card :=
              (Finset.card_image_of_injective _ (Finset.image_injective hΦ_inj)).symm
          _ = (Sig3.image mkFlag3).card := by rw [hImgEq]
          _ = Sig3.card := Finset.card_image_of_injOn hInjFlag3
          _ = 6 * tris₀.length := hSig3_card
      have hMakeTri : ∀ {d₁ d₂ f' : Finset (Fin n₀)},
          d₁.card = 1 → d₂.card = 2 → f' ∈ tris₀ → d₁ ⊆ d₂ → d₂ ⊆ f' →
          ∃ w₁ w₂ w₃ : Fin N,
            Φ w₁ = d₁ ∧ Φ w₂ = d₂ ∧ Φ w₃ = f' ∧ ({w₁, w₂, w₃} : Finset (Fin N)) ∈ sdTris := by
        intro d₁ d₂ f' hc1 hc2 hf' h12 h23
        obtain ⟨w₁, hw₁⟩ := hLift f' hf' d₁ (Finset.card_pos.mp (by omega)) (h12.trans h23)
        obtain ⟨w₂, hw₂⟩ := hLift f' hf' d₂ (Finset.card_pos.mp (by omega)) h23
        obtain ⟨w₃, hw₃⟩ := hLift f' hf' f'
          (Finset.card_pos.mp (by rw [hCard3 f' hf']; omega)) Finset.Subset.rfl
        refine ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, ?_⟩
        rw [hSdTris]
        exact ⟨w₁, w₂, w₃, rfl, by rw [hw₁, hc1], by rw [hw₂, hc2], by rw [hw₃]; exact hf',
          by rw [hw₁, hw₂]; exact h12, by rw [hw₂, hw₃]; exact h23⟩
      have hSdVertsCard : sdVerts.card = verts₀.card + edgesSet₀.card + tris₀.length := by
        let V₁ := sdVerts.filter (fun w => (Φ w).card = 1)
        let V₂ := sdVerts.filter (fun w => (Φ w).card = 2)
        let V₃ := sdVerts.filter (fun w => (Φ w).card = 3)
        have hVertPart : sdVerts = (V₁ ∪ V₂) ∪ V₃ := by
          ext w
          simp only [V₁, V₂, V₃, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hw
            obtain ⟨F, hF, hwF⟩ := (Finset.mem_filter.mp hw).2
            obtain ⟨w₁, w₂, w₃, rfl, hc1, hc2, hw3_mem, _⟩ := (hSdTris F).mp hF
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwF
            rcases hwF with rfl | rfl | rfl
            · exact Or.inl (Or.inl ⟨hw, hc1⟩)
            · exact Or.inl (Or.inr ⟨hw, hc2⟩)
            · exact Or.inr ⟨hw, hCard3 (Φ w) hw3_mem⟩
          · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
        have hDisj12 : Disjoint V₁ V₂ := by
          rw [Finset.disjoint_left]; intro w h1 h2
          have c1 := (Finset.mem_filter.mp h1).2
          have c2 := (Finset.mem_filter.mp h2).2
          omega
        have hDisj12_3 : Disjoint (V₁ ∪ V₂) V₃ := by
          rw [Finset.disjoint_left]; rintro w h12 h3
          have c3 := (Finset.mem_filter.mp h3).2
          rcases Finset.mem_union.mp h12 with h1 | h2
          · have c1 := (Finset.mem_filter.mp h1).2; omega
          · have c2 := (Finset.mem_filter.mp h2).2; omega
        have hV1_img : V₁.image Φ = verts₀.image (fun y => ({y} : Finset (Fin n₀))) := by
          ext d
          simp only [Finset.mem_image, V₁, Finset.mem_filter]
          constructor
          · rintro ⟨w, ⟨hw, hc1⟩, rfl⟩
            obtain ⟨F, hF, hwF⟩ := (Finset.mem_filter.mp hw).2
            obtain ⟨w₁, w₂, w₃, rfl, hcw1, hcw2, hw3_mem, h12, h23⟩ := (hSdTris F).mp hF
            have hcw3 : (Φ w₃).card = 3 := hCard3 _ hw3_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwF
            have hw_eq : w = w₁ := by rcases hwF with rfl | rfl | rfl <;> omega
            subst hw_eq
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
            have hy_f : y ∈ Φ w₃ := h23 (h12 (by rw [hy]; simp))
            exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, Φ w₃, hw3_mem, hy_f⟩, hy.symm⟩
          · rintro ⟨y, hy, rfl⟩
            obtain ⟨f', hf', hy_f⟩ := (Finset.mem_filter.mp hy).2
            have hEr : (f'.erase y).card = 2 := by rw [Finset.card_erase_of_mem hy_f, hCard3 f' hf']
            obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp (by omega : 0 < (f'.erase y).card)
            have hy₂_ne : y₂ ≠ y := Finset.ne_of_mem_erase hy₂
            have hy₂_f : y₂ ∈ f' := Finset.mem_of_mem_erase hy₂
            obtain ⟨w₁, w₂, w₃, hw₁, _, _, hTri⟩ := hMakeTri (Finset.card_singleton y)
              (Finset.card_pair hy₂_ne.symm) hf'
              (by intro z hz; simp only [Finset.mem_singleton] at hz; simp [hz])
              (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption)
            refine ⟨w₁, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, {w₁, w₂, w₃}, hTri, by simp⟩,
              by rw [hw₁, Finset.card_singleton]⟩, hw₁⟩
        have hV2_img : V₂.image Φ = edgesSet₀ := by
          ext d
          simp only [Finset.mem_image, V₂, Finset.mem_filter]
          constructor
          · rintro ⟨w, ⟨hw, hc2⟩, rfl⟩
            obtain ⟨F, hF, hwF⟩ := (Finset.mem_filter.mp hw).2
            obtain ⟨w₁, w₂, w₃, rfl, hcw1, hcw2, hw3_mem, _, h23⟩ := (hSdTris F).mp hF
            have hcw3 : (Φ w₃).card = 3 := hCard3 _ hw3_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwF
            have hw_eq : w = w₂ := by rcases hwF with rfl | rfl | rfl <;> omega
            subst hw_eq
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, Φ w₃, hw3_mem, h23⟩
          · intro hd
            obtain ⟨_, hdc2, f', hf', hdf⟩ := Finset.mem_filter.mp hd
            obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < d.card)
            obtain ⟨w₁, w₂, w₃, _, hw₂, _, hTri⟩ := hMakeTri (Finset.card_singleton y₁)
              hdc2 hf' (Finset.singleton_subset_iff.mpr hy₁) hdf
            exact ⟨w₂, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, {w₁, w₂, w₃}, hTri, by simp⟩,
              by rw [hw₂, hdc2]⟩, hw₂⟩
        have hV3_img : V₃.image Φ = F₀ := by
          ext d
          simp only [Finset.mem_image, V₃, Finset.mem_filter, F₀, List.mem_toFinset]
          constructor
          · rintro ⟨w, ⟨hw, hc3⟩, rfl⟩
            obtain ⟨F, hF, hwF⟩ := (Finset.mem_filter.mp hw).2
            obtain ⟨w₁, w₂, w₃, rfl, hcw1, hcw2, hw3_mem, _⟩ := (hSdTris F).mp hF
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwF
            have hw_eq : w = w₃ := by rcases hwF with rfl | rfl | rfl <;> omega
            subst hw_eq
            exact hw3_mem
          · intro hdf
            have hc3 : d.card = 3 := hCard3 d hdf
            obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < d.card)
            have hEr : (d.erase y₁).card = 2 := by rw [Finset.card_erase_of_mem hy₁, hc3]
            obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp (by omega : 0 < (d.erase y₁).card)
            have hy₂_ne : y₂ ≠ y₁ := Finset.ne_of_mem_erase hy₂
            have hy₂_d : y₂ ∈ d := Finset.mem_of_mem_erase hy₂
            obtain ⟨w₁, w₂, w₃, _, _, hw₃, hTri⟩ := hMakeTri (Finset.card_singleton y₁)
              (Finset.card_pair hy₂_ne.symm) hdf
              (by intro z hz; simp only [Finset.mem_singleton] at hz; simp [hz])
              (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption)
            exact ⟨w₃, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, {w₁, w₂, w₃}, hTri, by simp⟩,
              by rw [hw₃, hc3]⟩, hw₃⟩
        have hV1_card : V₁.card = verts₀.card := by
          calc V₁.card = (V₁.image Φ).card := (Finset.card_image_of_injective V₁ hΦ_inj).symm
            _ = (verts₀.image (fun y => ({y} : Finset (Fin n₀)))).card := by rw [hV1_img]
            _ = verts₀.card := Finset.card_image_of_injective _ (fun _ _ => Finset.singleton_inj.mp)
        have hV2_card : V₂.card = edgesSet₀.card := by
          rw [← Finset.card_image_of_injective V₂ hΦ_inj, hV2_img]
        have hV3_card : V₃.card = tris₀.length := by
          rw [← Finset.card_image_of_injective V₃ hΦ_inj, hV3_img, hF₀_card]
        rw [hVertPart, Finset.card_union_of_disjoint hDisj12_3,
            Finset.card_union_of_disjoint hDisj12, hV1_card, hV2_card, hV3_card]
      have hSdEdgesCard : sdEdgesSet.card = 2 * edgesSet₀.card + 6 * tris₀.length := by
        let P₁₂ := (edgesSet₀.sigma (fun e' => e')).image
          (fun p => ({{p.2}, p.1} : Finset (Finset (Fin n₀))))
        let P₁₃ := (F₀.sigma (fun f' => f')).image
          (fun p => ({{p.2}, p.1} : Finset (Finset (Fin n₀))))
        let P₂₃ := (F₀.sigma (fun f' => f')).image
          (fun p => ({p.1.erase p.2, p.1} : Finset (Finset (Fin n₀))))
        have hEdgesImg : sdEdgesSet.image (Finset.image Φ) = (P₁₂ ∪ P₁₃) ∪ P₂₃ := by
          ext S
          simp only [Finset.mem_image, Finset.mem_union]
          constructor
          · rintro ⟨E, hE, rfl⟩
            obtain ⟨_, hEc2, F, hF, hEF⟩ := Finset.mem_filter.mp hE
            obtain ⟨w₁, w₂, w₃, rfl, hc1, hc2, hw3_mem, h12, h23⟩ := (hSdTris F).mp hF
            have hc3 : (Φ w₃).card = 3 := hCard3 _ hw3_mem
            have hne12 : w₁ ≠ w₂ := fun h => by have := congrArg (fun x => (Φ x).card) h; omega
            have hne13 : w₁ ≠ w₃ := fun h => by have := congrArg (fun x => (Φ x).card) h; omega
            have hne23 : w₂ ≠ w₃ := fun h => by have := congrArg (fun x => (Φ x).card) h; omega
            have hTriCard : ({w₁, w₂, w₃} : Finset (Fin N)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
            have hDiff1 : (({w₁, w₂, w₃} : Finset (Fin N)) \ E).card = 1 := by
              rw [Finset.card_sdiff_of_subset hEF, hTriCard, hEc2]
            obtain ⟨w_om, hw_om⟩ := Finset.card_eq_one.mp hDiff1
            have hw_in : w_om ∈ ({w₁, w₂, w₃} : Finset (Fin N)) \ E := by rw [hw_om]; simp
            obtain ⟨hw_mem3, hw_notE⟩ := Finset.mem_sdiff.mp hw_in
            have hInsE : insert w_om E = {w₁, w₂, w₃} := by
              calc insert w_om E = {w_om} ∪ E := by ext z; simp
                _ = ({w₁, w₂, w₃} \ E) ∪ E := by rw [hw_om]
                _ = {w₁, w₂, w₃} := Finset.sdiff_union_of_subset hEF
            have hE_eq_er : E = ({w₁, w₂, w₃} : Finset (Fin N)).erase w_om := by
              rw [← hInsE, Finset.erase_insert hw_notE]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem3
            rcases hw_mem3 with rfl | rfl | rfl
            · have hE23 : E = {w₂, w₃} := by
                rw [hE_eq_er, Finset.erase_insert (by simp [hne12, hne13])]
              right
              rw [Finset.mem_image]
              have hd23 : (Φ w₃ \ Φ w₂).card = 1 := by
                rw [Finset.card_sdiff_of_subset h23, hc3, hc2]
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hd23
              have hz_in : z ∈ Φ w₃ \ Φ w₂ := by rw [hz]; simp
              obtain ⟨hz3, hz2⟩ := Finset.mem_sdiff.mp hz_in
              have hw2_er : Φ w₂ = (Φ w₃).erase z := by
                ext x
                simp only [Finset.mem_erase]
                constructor
                · intro hx2; exact ⟨fun hxz => hz2 (hxz ▸ hx2), h23 hx2⟩
                · rintro ⟨hxz, hx3⟩
                  by_contra hx2
                  have hx_diff : x ∈ Φ w₃ \ Φ w₂ := Finset.mem_sdiff.mpr ⟨hx3, hx2⟩
                  rw [hz, Finset.mem_singleton] at hx_diff
                  exact hxz hx_diff
              exact ⟨⟨Φ w₃, z⟩, Finset.mem_sigma.mpr ⟨List.mem_toFinset.mpr hw3_mem, hz3⟩,
                by simp [hE23, hw2_er]⟩
            · have hE13 : E = {w₁, w₃} := by
                rw [hE_eq_er]
                ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hz, rfl | rfl | rfl⟩
                  · exact Or.inl rfl
                  · exact absurd rfl hz
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨hne12, Or.inl rfl⟩
                  · exact ⟨hne23.symm, Or.inr (Or.inr rfl)⟩
              left; right
              rw [Finset.mem_image]
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
              have hy3 : y ∈ Φ w₃ := h23 (h12 (by rw [hy]; simp))
              exact ⟨⟨Φ w₃, y⟩, Finset.mem_sigma.mpr ⟨List.mem_toFinset.mpr hw3_mem, hy3⟩,
                by simp [hE13, hy]⟩
            · have hE12 : E = {w₁, w₂} := by
                rw [hE_eq_er]
                ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hz, rfl | rfl | rfl⟩
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                  · exact absurd rfl hz
                · rintro (rfl | rfl)
                  · exact ⟨hne13, Or.inl rfl⟩
                  · exact ⟨hne23, Or.inr (Or.inl rfl)⟩
              left; left
              rw [Finset.mem_image]
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
              have hy2 : y ∈ Φ w₂ := h12 (by rw [hy]; simp)
              have hw2_ed : Φ w₂ ∈ edgesSet₀ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, Φ w_om, hw3_mem, h23⟩
              exact ⟨⟨Φ w₂, y⟩, Finset.mem_sigma.mpr ⟨hw2_ed, hy2⟩, by simp [hE12, hy]⟩
          · rintro ((h12_in | h13_in) | h23_in)
            · rcases Finset.mem_image.mp h12_in with ⟨⟨e', y⟩, hp, rfl⟩
              obtain ⟨he'_ed, hy_e⟩ := Finset.mem_sigma.mp hp
              obtain ⟨_, he'c2, f', hf', he'f⟩ := Finset.mem_filter.mp he'_ed
              obtain ⟨w₁, w₂, w₃, hw₁, hw₂, _, hTri⟩ := hMakeTri (Finset.card_singleton y)
                he'c2 hf' (Finset.singleton_subset_iff.mpr hy_e) he'f
              have hne12 : w₁ ≠ w₂ := fun h => by
                have := congrArg (fun x => (Φ x).card) h
                rw [hw₁, hw₂, Finset.card_singleton, he'c2] at this; omega
              refine ⟨{w₁, w₂}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne12,
                {w₁, w₂, w₃}, hTri, by intro z hz; simp at hz ⊢; tauto⟩, ?_⟩
              simp [hw₁, hw₂]
            · rcases Finset.mem_image.mp h13_in with ⟨⟨f', y⟩, hp, rfl⟩
              obtain ⟨hf'F₀, hy_f⟩ := Finset.mem_sigma.mp hp
              have hf' : f' ∈ tris₀ := List.mem_toFinset.mp hf'F₀
              have hcf : f'.card = 3 := hCard3 f' hf'
              have hEr : (f'.erase y).card = 2 := by rw [Finset.card_erase_of_mem hy_f, hcf]
              obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp (by omega : 0 < (f'.erase y).card)
              have hy₂_ne : y₂ ≠ y := Finset.ne_of_mem_erase hy₂
              have hy₂_f : y₂ ∈ f' := Finset.mem_of_mem_erase hy₂
              obtain ⟨w₁, w₂, w₃, hw₁, _, hw₃, hTri⟩ := hMakeTri (Finset.card_singleton y)
                (Finset.card_pair hy₂_ne.symm) hf'
                (by intro z hz; simp only [Finset.mem_singleton] at hz; simp [hz])
                (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;> assumption)
              have hne13 : w₁ ≠ w₃ := fun h => by
                have := congrArg (fun x => (Φ x).card) h
                rw [hw₁, hw₃, Finset.card_singleton, hcf] at this; omega
              refine ⟨{w₁, w₃}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne13,
                {w₁, w₂, w₃}, hTri, by intro z hz; simp at hz ⊢; tauto⟩, ?_⟩
              simp [hw₁, hw₃]
            · rcases Finset.mem_image.mp h23_in with ⟨⟨f', z⟩, hp, rfl⟩
              obtain ⟨hf'F₀, hz_f⟩ := Finset.mem_sigma.mp hp
              have hf' : f' ∈ tris₀ := List.mem_toFinset.mp hf'F₀
              have hcf : f'.card = 3 := hCard3 f' hf'
              have hEr : (f'.erase z).card = 2 := by rw [Finset.card_erase_of_mem hz_f, hcf]
              obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < (f'.erase z).card)
              obtain ⟨w₁, w₂, w₃, _, hw₂, hw₃, hTri⟩ := hMakeTri (Finset.card_singleton y₁)
                hEr hf' (Finset.singleton_subset_iff.mpr hy₁) (Finset.erase_subset z f')
              have hne23 : w₂ ≠ w₃ := fun h => by
                have := congrArg (fun x => (Φ x).card) h
                rw [hw₂, hw₃, hEr, hcf] at this; omega
              refine ⟨{w₂, w₃}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne23,
                {w₁, w₂, w₃}, hTri, by intro x hx; simp at hx ⊢; tauto⟩, ?_⟩
              simp [hw₂, hw₃]
        have hDisjP12_13 : Disjoint P₁₂ P₁₃ := by
          rw [Finset.disjoint_left]
          intro S h12 h13
          rcases Finset.mem_image.mp h12 with ⟨⟨e', y⟩, hp12, rfl⟩
          rcases Finset.mem_image.mp h13 with ⟨⟨f', x⟩, hp13, hEq⟩
          dsimp only at hEq
          have he'c2 : e'.card = 2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp12).1).2.1
          have hf'c3 : f'.card = 3 := hCard3 f' (List.mem_toFinset.mp (Finset.mem_sigma.mp hp13).1)
          have hf_in : f' ∈ ({{y}, e'} : Finset (Finset (Fin n₀))) := by rw [← hEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf_in
          rcases hf_in with h | h <;> (have := congrArg Finset.card h; simp [hf'c3, he'c2] at this)
        have hDisjP1213_23 : Disjoint (P₁₂ ∪ P₁₃) P₂₃ := by
          rw [Finset.disjoint_left]
          intro S h1213 h23
          rcases Finset.mem_image.mp h23 with ⟨⟨f₂, z⟩, hp23, rfl⟩
          obtain ⟨hf₂F, hz_f₂⟩ := Finset.mem_sigma.mp hp23
          have hf₂c3 : f₂.card = 3 := hCard3 f₂ (List.mem_toFinset.mp hf₂F)
          have hErc2 : (f₂.erase z).card = 2 := by rw [Finset.card_erase_of_mem hz_f₂, hf₂c3]
          rcases Finset.mem_union.mp h1213 with h12 | h13
          · rcases Finset.mem_image.mp h12 with ⟨⟨e', y⟩, _, hEq⟩
            have hy_in : ({y} : Finset (Fin n₀)) ∈ ({f₂.erase z, f₂} : Finset (Finset (Fin n₀))) := by
              rw [← hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
            rcases hy_in with h | h <;>
              (have := congrArg Finset.card h; simp [hErc2, hf₂c3] at this)
          · rcases Finset.mem_image.mp h13 with ⟨⟨f₁, y⟩, _, hEq⟩
            have hy_in : ({y} : Finset (Fin n₀)) ∈ ({f₂.erase z, f₂} : Finset (Finset (Fin n₀))) := by
              rw [← hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
            rcases hy_in with h | h <;>
              (have := congrArg Finset.card h; simp [hErc2, hf₂c3] at this)
        have hP12_card : P₁₂.card = 2 * edgesSet₀.card := by
          dsimp only [P₁₂]
          rw [Finset.card_image_of_injOn]
          · rw [Finset.card_sigma]
            calc ∑ e' ∈ edgesSet₀, e'.card
                = ∑ _e' ∈ edgesSet₀, 2 :=
                    Finset.sum_congr rfl fun e' he' => (Finset.mem_filter.mp he').2.1
              _ = edgesSet₀.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
              _ = 2 * edgesSet₀.card := by ring
          · rintro ⟨e₁, y₁⟩ hp₁ ⟨e₂, y₂⟩ hp₂ hEq
            have hc1 : e₁.card = 2 :=
              (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁)).1).2.1
            have hc2 : e₂.card = 2 :=
              (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂)).1).2.1
            obtain ⟨hs_eq, he_eq⟩ := hPairInj (by simp [hc1]) (by simp) (by rw [hc2, hc1]) hEq
            have hy_eq : y₁ = y₂ := Finset.singleton_inj.mp hs_eq
            subst he_eq hy_eq; rfl
        have hP13_card : P₁₃.card = 3 * tris₀.length := by
          dsimp only [P₁₃]
          rw [Finset.card_image_of_injOn]
          · rw [Finset.card_sigma]
            calc ∑ f' ∈ F₀, f'.card
                = ∑ _f' ∈ F₀, 3 :=
                    Finset.sum_congr rfl fun f' hf' => hCard3 f' (List.mem_toFinset.mp hf')
              _ = F₀.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
              _ = 3 * tris₀.length := by rw [hF₀_card]; ring
          · rintro ⟨f₁, y₁⟩ hp₁ ⟨f₂, y₂⟩ hp₂ hEq
            have hc1 : f₁.card = 3 :=
              hCard3 f₁ (List.mem_toFinset.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁)).1)
            have hc2 : f₂.card = 3 :=
              hCard3 f₂ (List.mem_toFinset.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂)).1)
            obtain ⟨hs_eq, hf_eq⟩ := hPairInj (by simp [hc1]) (by simp) (by rw [hc2, hc1]) hEq
            have hy_eq : y₁ = y₂ := Finset.singleton_inj.mp hs_eq
            subst hf_eq hy_eq; rfl
        have hP23_card : P₂₃.card = 3 * tris₀.length := by
          dsimp only [P₂₃]
          rw [Finset.card_image_of_injOn]
          · rw [Finset.card_sigma]
            calc ∑ f' ∈ F₀, f'.card
                = ∑ _f' ∈ F₀, 3 :=
                    Finset.sum_congr rfl fun f' hf' => hCard3 f' (List.mem_toFinset.mp hf')
              _ = F₀.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
              _ = 3 * tris₀.length := by rw [hF₀_card]; ring
          · rintro ⟨f₁, z₁⟩ hp₁ ⟨f₂, z₂⟩ hp₂ hEq
            obtain ⟨hf₁F, hz₁⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁)
            obtain ⟨hf₂F, hz₂⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂)
            have hc1 : f₁.card = 3 := hCard3 f₁ (List.mem_toFinset.mp hf₁F)
            have hc2 : f₂.card = 3 := hCard3 f₂ (List.mem_toFinset.mp hf₂F)
            have her1 : (f₁.erase z₁).card = 2 := by rw [Finset.card_erase_of_mem hz₁, hc1]
            have her2 : (f₂.erase z₂).card = 2 := by rw [Finset.card_erase_of_mem hz₂, hc2]
            dsimp only at hEq
            obtain ⟨her_eq, hf_eq⟩ :=
              hPairInj (by omega) (by rw [her2, her1]) (by rw [hc2, hc1]) hEq
            subst hf_eq
            have hz_eq : z₁ = z₂ := by
              by_contra hne
              have : z₁ ∈ f₁.erase z₂ := Finset.mem_erase.mpr ⟨hne, hz₁⟩
              rw [← her_eq] at this
              exact (Finset.notMem_erase z₁ f₁) this
            subst hz_eq; rfl
        calc sdEdgesSet.card
            = (sdEdgesSet.image (Finset.image Φ)).card :=
                (Finset.card_image_of_injective _ (Finset.image_injective hΦ_inj)).symm
          _ = ((P₁₂ ∪ P₁₃) ∪ P₂₃).card := by rw [hEdgesImg]
          _ = P₁₂.card + P₁₃.card + P₂₃.card := by
                rw [Finset.card_union_of_disjoint hDisjP1213_23,
                    Finset.card_union_of_disjoint hDisjP12_13]
          _ = 2 * edgesSet₀.card + 6 * tris₀.length := by
                rw [hP12_card, hP13_card, hP23_card]; ring
      refine ⟨?_, ?_⟩
      · intro ⟨hV0_ne, hV0_conn⟩
        obtain ⟨y₀, hy₀⟩ := hV0_ne
        obtain ⟨f₀', hf₀', hy₀_f⟩ := (Finset.mem_filter.mp hy₀).2
        have hEr0 : (f₀'.erase y₀).card = 2 := by
          rw [Finset.card_erase_of_mem hy₀_f, hCard3 f₀' hf₀']
        obtain ⟨y₀₂, hy₀₂⟩ := Finset.card_pos.mp (by omega : 0 < (f₀'.erase y₀).card)
        have hy₀₂_ne : y₀₂ ≠ y₀ := Finset.ne_of_mem_erase hy₀₂
        have hy₀₂_f : y₀₂ ∈ f₀' := Finset.mem_of_mem_erase hy₀₂
        obtain ⟨w₀, w₀₂, w₀₃, _, _, _, hTri0⟩ := hMakeTri (Finset.card_singleton y₀)
          (Finset.card_pair hy₀₂_ne.symm) hf₀'
          (by intro z hz; simp only [Finset.mem_singleton] at hz; simp [hz])
          (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption)
        refine ⟨⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, {w₀, w₀₂, w₀₃}, hTri0, by simp⟩⟩, ?_⟩
        let R₀ : Fin n₀ → Fin n₀ → Prop := fun a b => ∃ f ∈ tris₀, a ∈ f ∧ b ∈ f
        let R₁ : Fin N → Fin N → Prop := fun a b => ∃ F ∈ sdTris, a ∈ F ∧ b ∈ F
        have hStepLift : ∀ {a b : Fin n₀}, R₀ a b →
            ∀ (wa wb : Fin N), Φ wa = {a} → Φ wb = {b} → Relation.ReflTransGen R₁ wa wb := by
          rintro a b ⟨f', hf', haf, hbf⟩ wa wb hwa hwb
          by_cases hab : a = b
          · have : wa = wb := hΦ_inj (by rw [hwa, hwb, hab])
            subst this; exact Relation.ReflTransGen.refl
          · obtain ⟨w₁₂, hw₁₂⟩ := hLift f' hf' {a, b} (Finset.insert_nonempty _ _)
              (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption)
            obtain ⟨wf, hwf⟩ := hLift f' hf' f'
              (Finset.card_pos.mp (by rw [hCard3 f' hf']; omega)) Finset.Subset.rfl
            have hT1 : ({wa, w₁₂, wf} : Finset (Fin N)) ∈ sdTris := by
              rw [hSdTris]
              exact ⟨wa, w₁₂, wf, rfl,
                by rw [hwa, Finset.card_singleton],
                by rw [hw₁₂, Finset.card_pair hab],
                by rw [hwf]; exact hf',
                by rw [hwa, hw₁₂]; intro z hz; simp only [Finset.mem_singleton] at hz; simp [hz],
                by rw [hw₁₂, hwf]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                   rcases hz with rfl | rfl <;> assumption⟩
            have hT2 : ({wb, w₁₂, wf} : Finset (Fin N)) ∈ sdTris := by
              rw [hSdTris]
              exact ⟨wb, w₁₂, wf, rfl,
                by rw [hwb, Finset.card_singleton],
                by rw [hw₁₂, Finset.card_pair hab],
                by rw [hwf]; exact hf',
                by rw [hwb, hw₁₂]; intro z hz; simp only [Finset.mem_singleton] at hz; simp [hz],
                by rw [hw₁₂, hwf]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                   rcases hz with rfl | rfl <;> assumption⟩
            have hStep1 : R₁ wa wf := ⟨{wa, w₁₂, wf}, hT1, by simp, by simp⟩
            have hStep2 : R₁ wf wb := ⟨{wb, w₁₂, wf}, hT2, by simp, by simp⟩
            exact (Relation.ReflTransGen.single hStep1).trans (Relation.ReflTransGen.single hStep2)
        have hPathLift : ∀ {a b : Fin n₀}, Relation.ReflTransGen R₀ a b →
            ∀ (wa wb : Fin N), Φ wa = {a} → Φ wb = {b} → Relation.ReflTransGen R₁ wa wb := by
          intro a b hpath
          induction hpath using Relation.ReflTransGen.head_induction_on with
          | refl =>
            intro wa wb hwa hwb
            have : wa = wb := hΦ_inj (hwa.trans hwb.symm)
            subst this; exact Relation.ReflTransGen.refl
          | head hstep _ ih =>
            intro wa wb hwa hwb
            rcases hstep with ⟨f', hf', haf, hcf⟩
            obtain ⟨wc, hwc⟩ := hLift f' hf' { _ } (Finset.singleton_nonempty _)
              (Finset.singleton_subset_iff.mpr hcf)
            exact (hStepLift ⟨f', hf', haf, hcf⟩ wa wc hwa hwc).trans (ih wc wb hwc hwb)
        intro u hu v hv
        obtain ⟨Fu, hFu, huFu⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨Fv, hFv, hvFv⟩ := (Finset.mem_filter.mp hv).2
        obtain ⟨u₁, u₂, u₃, rfl, huc1, _, hu3_mem, hu12, hu23⟩ := (hSdTris Fu).mp hFu
        obtain ⟨v₁, v₂, v₃, rfl, hvc1, _, hv3_mem, hv12, hv23⟩ := (hSdTris Fv).mp hFv
        obtain ⟨ya, hya⟩ := Finset.card_eq_one.mp huc1
        obtain ⟨yb, hyb⟩ := Finset.card_eq_one.mp hvc1
        have hya_v0 : ya ∈ verts₀ := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Φ u₃, hu3_mem, hu23 (hu12 (by rw [hya]; simp))⟩
        have hyb_v0 : yb ∈ verts₀ := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Φ v₃, hv3_mem, hv23 (hv12 (by rw [hyb]; simp))⟩
        have hu_to_u1 : Relation.ReflTransGen R₁ u u₁ :=
          Relation.ReflTransGen.single ⟨{u₁, u₂, u₃}, hFu, huFu, by simp⟩
        have hv1_to_v : Relation.ReflTransGen R₁ v₁ v :=
          Relation.ReflTransGen.single ⟨{v₁, v₂, v₃}, hFv, by simp, hvFv⟩
        exact hu_to_u1.trans ((hPathLift (hV0_conn ya hya_v0 yb hyb_v0) u₁ v₁ hya hyb).trans hv1_to_v)
      · change (sdVerts.card : ℤ) - (sdEdgesSet.card : ℤ) + (sdTris.length : ℤ) =
          (verts₀.card : ℤ) - (edgesSet₀.card : ℤ) + (tris₀.length : ℤ)
        rw [hSdVertsCard, hSdEdgesCard, hSdTrisLen]
        push_cast
        ring

  
  
  
  intro M K₀ hValid₀
  let ChainSpec : Prop :=
    let K₁ := sdCombMan K₀
    let Φ := sdSimplexDef K₀
    Function.Injective Φ ∧
    (∀ t ∈ K₀.tets, (tetFinset t).card = 4) ∧
    (∀ u : Fin K₁.n, (Φ u).Nonempty ∧ ∃ t ∈ K₀.tets, Φ u ⊆ tetFinset t) ∧
    (∀ s : Finset (Fin K₀.n), s.Nonempty → (∃ t ∈ K₀.tets, s ⊆ tetFinset t) →
      ∃ u : Fin K₁.n, Φ u = s) ∧
    (K₁.tets.map tetFinset).Nodup ∧
    (∀ Q : Finset (Fin K₁.n),
      Q ∈ K₁.tets.map tetFinset ↔
        ∃ u₁ u₂ u₃ u₄ : Fin K₁.n,
          Q = {u₁, u₂, u₃, u₄} ∧
          (Φ u₁).card = 1 ∧ (Φ u₂).card = 2 ∧ (Φ u₃).card = 3 ∧
          Φ u₄ ∈ K₀.tets.map tetFinset ∧
          Φ u₁ ⊆ Φ u₂ ∧ Φ u₂ ⊆ Φ u₃ ∧ Φ u₃ ⊆ Φ u₄) ∧
    (∀ u : Fin K₁.n,
      let lkTris := (K₁.tets.filter (fun q => decide (u ∈ tetFinset q))).map
        (fun q => tetFinset q \ {u})
      lkTris.Nodup ∧
      ∀ F : Finset (Fin K₁.n), F ∈ lkTris ↔ (u ∉ F ∧ insert u F ∈ K₁.tets.map tetFinset)) ∧
    (∀ u : Fin K₁.n,
      (∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F) ↔
        (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ Φ u ⊆ f))

  have hSpec : ChainSpec := by
    let K₁ := sdCombMan K₀
    let Φ := sdSimplexDef K₀
    have hNodup₀ : (K₀.tets.map tetFinset).Nodup := hValid₀.2.1
    have hDet₀ := hValid₀.2.2.2.1
    have hΦ_inj : Function.Injective Φ := by
      dsimp only [Φ, sdSimplexDef]
      exact Subtype.val_injective.comp (sdVertEquiv K₀).symm.injective
    have hTetDist : ∀ t ∈ K₀.tets,
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
      intro t ht
      have hD := hDet₀ t ht
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; rw [← h, sub_self] at hD; unfold det3Vec at hD; simp at hD
      · intro h; rw [← h, sub_self] at hD; unfold det3Vec at hD; simp at hD
      · intro h; rw [← h, sub_self] at hD; unfold det3Vec at hD; simp at hD
      · intro h; rw [← h] at hD
        have h0 : det3Vec (K₀.pos t.2.1 - K₀.pos t.1) (K₀.pos t.2.1 - K₀.pos t.1)
            (K₀.pos t.2.2.2 - K₀.pos t.1) = 0 := by unfold det3Vec; ring
        linarith
      · intro h; rw [← h] at hD
        have h0 : det3Vec (K₀.pos t.2.1 - K₀.pos t.1) (K₀.pos t.2.2.1 - K₀.pos t.1)
            (K₀.pos t.2.1 - K₀.pos t.1) = 0 := by unfold det3Vec; ring
        linarith
      · intro h; rw [← h] at hD
        have h0 : det3Vec (K₀.pos t.2.1 - K₀.pos t.1) (K₀.pos t.2.2.1 - K₀.pos t.1)
            (K₀.pos t.2.2.1 - K₀.pos t.1) = 0 := by unfold det3Vec; ring
        linarith
    have hCard4 : ∀ t ∈ K₀.tets, (tetFinset t).card = 4 := by
      intro t ht
      obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hTetDist t ht
      unfold tetFinset
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_insert_of_notMem (by simp [hcd]),
          Finset.card_singleton]
    have hCard4_map : ∀ S ∈ K₀.tets.map tetFinset, S.card = 4 := by
      intro S hS
      rcases List.mem_map.mp hS with ⟨t, ht, rfl⟩
      exact hCard4 t ht
    have hΦ_mem : ∀ u : Fin K₁.n, (Φ u).Nonempty ∧ ∃ t ∈ K₀.tets, Φ u ⊆ tetFinset t :=
      fun u => (Finset.mem_filter.mp ((sdVertEquiv K₀).symm u).2).2
    have hΦ_surj : ∀ s : Finset (Fin K₀.n), s.Nonempty → (∃ t ∈ K₀.tets, s ⊆ tetFinset t) →
        ∃ u : Fin K₁.n, Φ u = s := by
      intro s hs_ne ht
      let hs : s ∈ sdVertFinset K₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ne, ht⟩
      exact ⟨sdVertEquiv K₀ ⟨s, hs⟩, by simp [Φ, sdSimplexDef]⟩
    have hMk : ∀ t (ht : t ∈ K₀.tets) (s : Finset (Fin K₀.n)),
        s.Nonempty → s ⊆ tetFinset t → Φ (sdMkInTet K₀ t ht s) = s := by
      intro t ht s hs_ne hs_sub
      have hs : s ∈ sdVertFinset K₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ne, t, ht, hs_sub⟩
      simp [Φ, sdSimplexDef, sdMkInTet, hs]
    let perms4 : ∀ (a b c d : Fin K₀.n),
        List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) := fun a b c d =>
      [(a, b, c, d), (a, c, d, b), (a, d, b, c),
       (b, a, d, c), (b, c, a, d), (b, d, c, a),
       (c, a, b, d), (c, b, d, a), (c, d, a, b),
       (d, a, c, b), (d, b, a, c), (d, c, b, a),
       (a, b, d, c), (a, d, c, b), (a, c, b, d),
       (b, a, c, d), (b, d, a, c), (b, c, d, a),
       (c, a, d, b), (c, d, b, a), (c, b, a, d),
       (d, a, b, c), (d, c, a, b), (d, b, c, a)]
    let mkChain : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
        (p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n), Finset (Fin (sdVertCard K₀)) :=
      fun t ht p =>
        {sdMkInTet K₀ t ht {p.1},
         sdMkInTet K₀ t ht {p.1, p.2.1},
         sdMkInTet K₀ t ht {p.1, p.2.1, p.2.2.1},
         sdMkInTet K₀ t ht {p.1, p.2.1, p.2.2.1, p.2.2.2}}
    have hEmitMap : ∀ t (ht : t ∈ K₀.tets),
        (sdTetEmit K₀ t ht).map tetFinset =
          (perms4 t.1 t.2.1 t.2.2.1 t.2.2.2).map (mkChain t ht) := by
      intro t ht
      have hEv : ∀ x₀ x₁ x₂ x₃ : Fin K₀.n,
          tetFinset (sdMkInTet K₀ t ht {x₀}, sdMkInTet K₀ t ht {x₀, x₁},
            sdMkInTet K₀ t ht {x₀, x₁, x₂}, sdMkInTet K₀ t ht {x₀, x₁, x₂, x₃}) =
          mkChain t ht (x₀, x₁, x₂, x₃) := fun _ _ _ _ => rfl
      have hOd : ∀ x₀ x₁ x₂ x₃ : Fin K₀.n,
          tetFinset (sdMkInTet K₀ t ht {x₀}, sdMkInTet K₀ t ht {x₀, x₁},
            sdMkInTet K₀ t ht {x₀, x₁, x₂, x₃}, sdMkInTet K₀ t ht {x₀, x₁, x₂}) =
          mkChain t ht (x₀, x₁, x₂, x₃) := by
        intro x₀ x₁ x₂ x₃
        dsimp only [tetFinset, mkChain]
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      simp only [sdTetEmit, perms4, List.map_cons, List.map_nil, hEv, hOd]
    have hPermsNodup : ∀ {a b c d : Fin K₀.n},
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (perms4 a b c d).Nodup := by
      intro a b c d hab hac had hbc hbd hcd
      simp [perms4, hab, hac, had, hbc, hbd, hcd,
        hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
    have hPermsMem : ∀ {a b c d : Fin K₀.n},
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ∀ p : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
          p ∈ perms4 a b c d ↔
            ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin K₀.n)) = {a, b, c, d} ∧
            p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
            p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2 := by
      intro a b c d hab hac had hbc hbd hcd ⟨x₀, x₁, x₂, x₃⟩
      constructor
      · intro hp
        simp only [perms4, List.mem_cons, List.not_mem_nil, or_false] at hp
        have hSub : ∀ {p₀ p₁ p₂ p₃ : Fin K₀.n},
            (x₀, x₁, x₂, x₃) = (p₀, p₁, p₂, p₃) →
            p₀ ≠ p₁ → p₀ ≠ p₂ → p₀ ≠ p₃ → p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
            ({p₀, p₁, p₂, p₃} : Finset (Fin K₀.n)) = {a, b, c, d} →
            ({(x₀, x₁, x₂, x₃).1, (x₀, x₁, x₂, x₃).2.1,
              (x₀, x₁, x₂, x₃).2.2.1, (x₀, x₁, x₂, x₃).2.2.2} : Finset (Fin K₀.n)) = {a, b, c, d} ∧
            (x₀, x₁, x₂, x₃).1 ≠ (x₀, x₁, x₂, x₃).2.1 ∧
            (x₀, x₁, x₂, x₃).1 ≠ (x₀, x₁, x₂, x₃).2.2.1 ∧
            (x₀, x₁, x₂, x₃).1 ≠ (x₀, x₁, x₂, x₃).2.2.2 ∧
            (x₀, x₁, x₂, x₃).2.1 ≠ (x₀, x₁, x₂, x₃).2.2.1 ∧
            (x₀, x₁, x₂, x₃).2.1 ≠ (x₀, x₁, x₂, x₃).2.2.2 ∧
            (x₀, x₁, x₂, x₃).2.2.1 ≠ (x₀, x₁, x₂, x₃).2.2.2 := by
          intro p₀ p₁ p₂ p₃ hEq h01 h02 h03 h12 h13 h23 hSet
          rcases Prod.mk.inj hEq with ⟨rfl, h'⟩
          rcases Prod.mk.inj h' with ⟨rfl, h''⟩
          rcases Prod.mk.inj h'' with ⟨rfl, rfl⟩
          exact ⟨hSet, h01, h02, h03, h12, h13, h23⟩
        rcases hp with h | h | h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h | h | h | h | h <;>
        focus (
          (refine hSub h ?_ ?_ ?_ ?_ ?_ ?_
            (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; try tauto)) <;>
          first | exact hab | exact hac | exact had | exact hbc | exact hbd | exact hcd |
            exact hab.symm | exact hac.symm | exact had.symm |
            exact hbc.symm | exact hbd.symm | exact hcd.symm)
      · rintro ⟨hSet, h01, h02, h03, h12, h13, h23⟩
        dsimp only at hSet h01 h02 h03 h12 h13 h23
        have hx₀ : x₀ = a ∨ x₀ = b ∨ x₀ = c ∨ x₀ = d := by
          have : x₀ ∈ ({a, b, c, d} : Finset (Fin K₀.n)) := by rw [← hSet]; simp
          simpa only [Finset.mem_insert, Finset.mem_singleton] using this
        have hx₁ : x₁ = a ∨ x₁ = b ∨ x₁ = c ∨ x₁ = d := by
          have : x₁ ∈ ({a, b, c, d} : Finset (Fin K₀.n)) := by rw [← hSet]; simp
          simpa only [Finset.mem_insert, Finset.mem_singleton] using this
        have hx₂ : x₂ = a ∨ x₂ = b ∨ x₂ = c ∨ x₂ = d := by
          have : x₂ ∈ ({a, b, c, d} : Finset (Fin K₀.n)) := by rw [← hSet]; simp
          simpa only [Finset.mem_insert, Finset.mem_singleton] using this
        have hx₃ : x₃ = a ∨ x₃ = b ∨ x₃ = c ∨ x₃ = d := by
          have : x₃ ∈ ({a, b, c, d} : Finset (Fin K₀.n)) := by rw [← hSet]; simp
          simpa only [Finset.mem_insert, Finset.mem_singleton] using this
        rcases hx₀ with rfl | rfl | rfl | rfl <;>
          (rcases hx₁ with rfl | rfl | rfl | rfl <;> try contradiction) <;>
          (rcases hx₂ with rfl | rfl | rfl | rfl <;> try contradiction) <;>
          (rcases hx₃ with rfl | rfl | rfl | rfl <;> try contradiction) <;>
          simp [perms4]
    have hChainUniq : ∀ {u₁ u₂ u₃ u₄ w : Fin K₁.n},
        w ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) →
        (Φ u₁).card = 1 → (Φ u₂).card = 2 → (Φ u₃).card = 3 → (Φ u₄).card = 4 →
        ((Φ w).card = 1 → w = u₁) ∧ ((Φ w).card = 2 → w = u₂) ∧
        ((Φ w).card = 3 → w = u₃) ∧ ((Φ w).card = 4 → w = u₄) := by
      intro u₁ u₂ u₃ u₄ w hw h1 h2 h3 h4
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hc <;> rcases hw with rfl | rfl | rfl | rfl <;> omega
    have hMkChainCard : ∀ t (ht : t ∈ K₀.tets) p,
        p ∈ perms4 t.1 t.2.1 t.2.2.1 t.2.2.2 →
        Φ (sdMkInTet K₀ t ht {p.1}) = {p.1} ∧
        Φ (sdMkInTet K₀ t ht {p.1, p.2.1}) = {p.1, p.2.1} ∧
        Φ (sdMkInTet K₀ t ht {p.1, p.2.1, p.2.2.1}) = {p.1, p.2.1, p.2.2.1} ∧
        Φ (sdMkInTet K₀ t ht {p.1, p.2.1, p.2.2.1, p.2.2.2}) = tetFinset t ∧
        (Φ (sdMkInTet K₀ t ht {p.1})).card = 1 ∧
        (Φ (sdMkInTet K₀ t ht {p.1, p.2.1})).card = 2 ∧
        (Φ (sdMkInTet K₀ t ht {p.1, p.2.1, p.2.2.1})).card = 3 ∧
        (Φ (sdMkInTet K₀ t ht {p.1, p.2.1, p.2.2.1, p.2.2.2})).card = 4 := by
      intro t ht p hp
      obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hTetDist t ht
      obtain ⟨hSet, h01, h02, _h03, h12, _h13, _h23⟩ :=
        (hPermsMem hab hac had hbc hbd hcd p).mp hp
      have hSet' : ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin K₀.n)) = tetFinset t := hSet
      have hsub1 : ({p.1} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
        rw [← hSet']; intro z hz; simp only [Finset.mem_singleton] at hz; simp [hz]
      have hsub2 : ({p.1, p.2.1} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
        rw [← hSet']; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp
      have hsub3 : ({p.1, p.2.1, p.2.2.1} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
        rw [← hSet']; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> simp
      have hm1 := hMk t ht {p.1} (Finset.singleton_nonempty _) hsub1
      have hm2 := hMk t ht {p.1, p.2.1} (Finset.insert_nonempty _ _) hsub2
      have hm3 := hMk t ht {p.1, p.2.1, p.2.2.1} (Finset.insert_nonempty _ _) hsub3
      have hm4 : Φ (sdMkInTet K₀ t ht {p.1, p.2.1, p.2.2.1, p.2.2.2}) = tetFinset t := by
        rw [hSet']
        exact hMk t ht (tetFinset t) (Finset.card_pos.mp (by rw [hCard4 t ht]; omega))
          Finset.Subset.rfl
      refine ⟨hm1, hm2, hm3, hm4, ?_, ?_, ?_, ?_⟩
      · rw [hm1, Finset.card_singleton]
      · rw [hm2, Finset.card_pair h01]
      · rw [hm3, Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
      · rw [hm4, hCard4 t ht]
    have hNodup₁ : (K₁.tets.map tetFinset).Nodup := by
      change ((sdTets K₀).map tetFinset).Nodup
      unfold sdTets
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, ht⟩ _
        rw [hEmitMap t ht]
        obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hTetDist t ht
        refine (hPermsNodup hab hac had hbc hbd hcd).map_on ?_
        intro p₁ hp₁ p₂ hp₂ hEq
        obtain ⟨hp1_1, hp1_2, hp1_3, hp1_4, hc1_1, hc1_2, hc1_3, hc1_4⟩ := hMkChainCard t ht p₁ hp₁
        obtain ⟨hp2_1, hp2_2, hp2_3, _, hc2_1, hc2_2, hc2_3, _⟩ := hMkChainCard t ht p₂ hp₂
        obtain ⟨_, h01_1, h02_1, h03_1, h12_1, h13_1, h23_1⟩ :=
          (hPermsMem hab hac had hbc hbd hcd p₁).mp hp₁
        obtain ⟨hSet2, _⟩ := (hPermsMem hab hac had hbc hbd hcd p₂).mp hp₂
        obtain ⟨hSet1, _⟩ := (hPermsMem hab hac had hbc hbd hcd p₁).mp hp₁
        have hm1_in : sdMkInTet K₀ t ht {p₂.1} ∈ mkChain t ht p₁ := by
          rw [hEq]; simp [mkChain]
        have hm2_in : sdMkInTet K₀ t ht {p₂.1, p₂.2.1} ∈ mkChain t ht p₁ := by
          rw [hEq]; simp [mkChain]
        have hm3_in : sdMkInTet K₀ t ht {p₂.1, p₂.2.1, p₂.2.2.1} ∈ mkChain t ht p₁ := by
          rw [hEq]; simp [mkChain]
        have heq_u1 := (hChainUniq hm1_in hc1_1 hc1_2 hc1_3 hc1_4).1 hc2_1
        have heq_u2 := (hChainUniq hm2_in hc1_1 hc1_2 hc1_3 hc1_4).2.1 hc2_2
        have heq_u3 := (hChainUniq hm3_in hc1_1 hc1_2 hc1_3 hc1_4).2.2.1 hc2_3
        have hs1 : ({p₂.1} : Finset (Fin K₀.n)) = {p₁.1} := by
          rw [← hp2_1, ← hp1_1, heq_u1]
        have hx0 : p₂.1 = p₁.1 := Finset.singleton_inj.mp hs1
        have hs2 : ({p₂.1, p₂.2.1} : Finset (Fin K₀.n)) = {p₁.1, p₁.2.1} := by
          rw [← hp2_2, ← hp1_2, heq_u2]
        have hx1 : p₂.2.1 = p₁.2.1 := by
          have : p₁.2.1 ∈ ({p₂.1, p₂.2.1} : Finset (Fin K₀.n)) := by rw [hs2]; simp
          rw [hx0] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · exact absurd h.symm h01_1
          · exact h.symm
        have hs3 : ({p₂.1, p₂.2.1, p₂.2.2.1} : Finset (Fin K₀.n)) = {p₁.1, p₁.2.1, p₁.2.2.1} := by
          rw [← hp2_3, ← hp1_3, heq_u3]
        have hx2 : p₂.2.2.1 = p₁.2.2.1 := by
          have : p₁.2.2.1 ∈ ({p₂.1, p₂.2.1, p₂.2.2.1} : Finset (Fin K₀.n)) := by rw [hs3]; simp
          rw [hx0, hx1] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h
          · exact absurd h.symm h02_1
          · exact absurd h.symm h12_1
          · exact h.symm
        have hx3 : p₂.2.2.2 = p₁.2.2.2 := by
          have hSetEq : ({p₂.1, p₂.2.1, p₂.2.2.1, p₂.2.2.2} : Finset (Fin K₀.n)) =
              {p₁.1, p₁.2.1, p₁.2.2.1, p₁.2.2.2} := hSet2.trans hSet1.symm
          have : p₁.2.2.2 ∈ ({p₂.1, p₂.2.1, p₂.2.2.1, p₂.2.2.2} : Finset (Fin K₀.n)) := by
            rw [hSetEq]; simp
          rw [hx0, hx1, hx2] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h | h | h
          · exact absurd h.symm h03_1
          · exact absurd h.symm h13_1
          · exact absurd h.symm h23_1
          · exact h.symm
        rcases p₁ with ⟨a₁, b₁, c₁, d₁⟩
        rcases p₂ with ⟨a₂, b₂, c₂, d₂⟩
        dsimp only at hx0 hx1 hx2 hx3
        rw [hx0, hx1, hx2, hx3]
      · have hMapInj : ∀ {L : List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)},
            (L.map tetFinset).Nodup →
            ∀ x ∈ L, ∀ y ∈ L, x ≠ y → tetFinset x ≠ tetFinset y := by
          intro L hNL
          induction L with
          | nil => rintro _ ⟨⟩
          | cons a rest ih =>
            rw [List.map_cons, List.nodup_cons] at hNL
            intro x hx y hy hxy
            rcases List.mem_cons.mp hx with rfl | hx' <;>
              rcases List.mem_cons.mp hy with rfl | hy'
            · exact absurd rfl hxy
            · intro hEq; exact hNL.1 (List.mem_map.mpr ⟨y, hy', hEq.symm⟩)
            · intro hEq; exact hNL.1 (List.mem_map.mpr ⟨x, hx', hEq⟩)
            · exact ih hNL.2 x hx' y hy' hxy
        have hAttachNodup : K₀.tets.attach.Nodup := (List.Nodup.of_map tetFinset hNodup₀).attach
        refine hAttachNodup.pairwise_of_forall_ne ?_
        rintro ⟨t₁, ht₁⟩ _ ⟨t₂, ht₂⟩ _ hne Q hQ₁ hQ₂
        have ht_ne : t₁ ≠ t₂ := fun h => hne (Subtype.ext h)
        have hTetNe : tetFinset t₁ ≠ tetFinset t₂ := hMapInj hNodup₀ t₁ ht₁ t₂ ht₂ ht_ne
        dsimp only at hQ₁ hQ₂
        rw [hEmitMap t₁ ht₁, List.mem_map] at hQ₁
        rw [hEmitMap t₂ ht₂, List.mem_map] at hQ₂
        rcases hQ₁ with ⟨p₁, hp₁, rfl⟩
        rcases hQ₂ with ⟨p₂, hp₂, hEqQ⟩
        obtain ⟨_, _, _, hp1_4, hc1_1, hc1_2, hc1_3, hc1_4⟩ := hMkChainCard t₁ ht₁ p₁ hp₁
        obtain ⟨_, _, _, hp2_4, _, _, _, hc2_4⟩ := hMkChainCard t₂ ht₂ p₂ hp₂
        have hm4_in : sdMkInTet K₀ t₂ ht₂ {p₂.1, p₂.2.1, p₂.2.2.1, p₂.2.2.2} ∈
            mkChain t₁ ht₁ p₁ := by
          rw [← hEqQ]; simp [mkChain]
        have heq_u4 := (hChainUniq hm4_in hc1_1 hc1_2 hc1_3 hc1_4).2.2.2 hc2_4
        apply hTetNe
        rw [← hp1_4, ← hp2_4, heq_u4]
    have hChainChar : ∀ Q : Finset (Fin K₁.n),
        Q ∈ K₁.tets.map tetFinset ↔
          ∃ u₁ u₂ u₃ u₄ : Fin K₁.n,
            Q = {u₁, u₂, u₃, u₄} ∧
            (Φ u₁).card = 1 ∧ (Φ u₂).card = 2 ∧ (Φ u₃).card = 3 ∧
            Φ u₄ ∈ K₀.tets.map tetFinset ∧
            Φ u₁ ⊆ Φ u₂ ∧ Φ u₂ ⊆ Φ u₃ ∧ Φ u₃ ⊆ Φ u₄ := by
      intro Q
      constructor
      · intro hQ
        let Q' : Finset (Fin (sdVertCard K₀)) := Q
        have hQ' : Q' ∈ (sdTets K₀).map tetFinset := hQ
        unfold sdTets at hQ'
        rw [List.map_flatMap, List.mem_flatMap] at hQ'
        rcases hQ' with ⟨⟨t, ht⟩, _, hQt⟩
        rw [hEmitMap t ht, List.mem_map] at hQt
        rcases hQt with ⟨p, hp, hQ'_eq⟩
        obtain ⟨hp1, hp2, hp3, hp4, hc1, hc2, hc3, _⟩ := hMkChainCard t ht p hp
        obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hTetDist t ht
        obtain ⟨hSet, _⟩ := (hPermsMem hab hac had hbc hbd hcd p).mp hp
        refine ⟨sdMkInTet K₀ t ht {p.1},
                sdMkInTet K₀ t ht {p.1, p.2.1},
                sdMkInTet K₀ t ht {p.1, p.2.1, p.2.2.1},
                sdMkInTet K₀ t ht {p.1, p.2.1, p.2.2.1, p.2.2.2},
                hQ'_eq.symm, hc1, hc2, hc3, ?_, ?_, ?_, ?_⟩
        · rw [hp4]; exact List.mem_map_of_mem ht
        · rw [hp1, hp2]; intro z hz; simp only [Finset.mem_singleton] at hz; simp [hz]
        · rw [hp2, hp3]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp
        · rw [hp3, hp4, show tetFinset t = {p.1, p.2.1, p.2.2.1, p.2.2.2} from hSet.symm]
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> simp
      · rintro ⟨u₁, u₂, u₃, u₄, rfl, hc1, hc2, hc3, hu4_map, h12, h23, h34⟩
        rcases List.mem_map.mp hu4_map with ⟨t, ht, hΦ4⟩
        have hc4 : (Φ u₄).card = 4 := by rw [← hΦ4, hCard4 t ht]
        obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hc1
        have hd12 : (Φ u₂ \ Φ u₁).card = 1 := by
          rw [Finset.card_sdiff_of_subset h12, hc2, hc1]
        obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp hd12
        have hd23 : (Φ u₃ \ Φ u₂).card = 1 := by
          rw [Finset.card_sdiff_of_subset h23, hc3, hc2]
        obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.mp hd23
        have hd34 : (Φ u₄ \ Φ u₃).card = 1 := by
          rw [Finset.card_sdiff_of_subset h34, hc4, hc3]
        obtain ⟨x₃, hx₃⟩ := Finset.card_eq_one.mp hd34
        have hx₁_mem : x₁ ∈ Φ u₂ \ Φ u₁ := by rw [hx₁]; simp
        have hx₂_mem : x₂ ∈ Φ u₃ \ Φ u₂ := by rw [hx₂]; simp
        have hx₃_mem : x₃ ∈ Φ u₄ \ Φ u₃ := by rw [hx₃]; simp
        have hs2 : Φ u₂ = {x₀, x₁} := by
          calc Φ u₂ = Φ u₂ \ Φ u₁ ∪ Φ u₁ := (Finset.sdiff_union_of_subset h12).symm
            _ = {x₁} ∪ {x₀} := by rw [hx₁, hx₀]
            _ = {x₀, x₁} := by ext z; simp [or_comm]
        have hs3 : Φ u₃ = {x₀, x₁, x₂} := by
          calc Φ u₃ = Φ u₃ \ Φ u₂ ∪ Φ u₂ := (Finset.sdiff_union_of_subset h23).symm
            _ = {x₂} ∪ {x₀, x₁} := by rw [hx₂, hs2]
            _ = {x₀, x₁, x₂} := by ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hs4 : Φ u₄ = {x₀, x₁, x₂, x₃} := by
          calc Φ u₄ = Φ u₄ \ Φ u₃ ∪ Φ u₃ := (Finset.sdiff_union_of_subset h34).symm
            _ = {x₃} ∪ {x₀, x₁, x₂} := by rw [hx₃, hs3]
            _ = {x₀, x₁, x₂, x₃} := by ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        have h01 : x₀ ≠ x₁ := by
          intro h; exact (Finset.mem_sdiff.mp hx₁_mem).2 (by rw [hx₀, ← h]; simp)
        have h02 : x₀ ≠ x₂ := by
          intro h; exact (Finset.mem_sdiff.mp hx₂_mem).2 (by rw [hs2, ← h]; simp)
        have h12' : x₁ ≠ x₂ := by
          intro h; exact (Finset.mem_sdiff.mp hx₂_mem).2 (by rw [hs2, ← h]; simp)
        have h03 : x₀ ≠ x₃ := by
          intro h; exact (Finset.mem_sdiff.mp hx₃_mem).2 (by rw [hs3, ← h]; simp)
        have h13 : x₁ ≠ x₃ := by
          intro h; exact (Finset.mem_sdiff.mp hx₃_mem).2 (by rw [hs3, ← h]; simp)
        have h23' : x₂ ≠ x₃ := by
          intro h; exact (Finset.mem_sdiff.mp hx₃_mem).2 (by rw [hs3, ← h]; simp)
        obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hTetDist t ht
        have hp_mem : (x₀, x₁, x₂, x₃) ∈ perms4 t.1 t.2.1 t.2.2.1 t.2.2.2 := by
          rw [hPermsMem hab hac had hbc hbd hcd]
          exact ⟨hs4.symm.trans hΦ4.symm, h01, h02, h03, h12', h13, h23'⟩
        obtain ⟨hp1, hp2, hp3, hp4, _⟩ := hMkChainCard t ht (x₀, x₁, x₂, x₃) hp_mem
        have hu1_eq : sdMkInTet K₀ t ht {x₀} = u₁ := hΦ_inj (hp1.trans hx₀.symm)
        have hu2_eq : sdMkInTet K₀ t ht {x₀, x₁} = u₂ := hΦ_inj (hp2.trans hs2.symm)
        have hu3_eq : sdMkInTet K₀ t ht {x₀, x₁, x₂} = u₃ := hΦ_inj (hp3.trans hs3.symm)
        have hu4_eq : sdMkInTet K₀ t ht {x₀, x₁, x₂, x₃} = u₄ := hΦ_inj (hp4.trans hΦ4)
        change {u₁, u₂, u₃, u₄} ∈ (sdTets K₀).map tetFinset
        unfold sdTets
        rw [List.map_flatMap, List.mem_flatMap]
        refine ⟨⟨t, ht⟩, List.mem_attach _ _, ?_⟩
        rw [hEmitMap t ht, List.mem_map]
        refine ⟨(x₀, x₁, x₂, x₃), hp_mem, ?_⟩
        dsimp only [mkChain]
        rw [hu1_eq, hu2_eq, hu3_eq, hu4_eq]
        rfl
    have hLkSpec : ∀ u : Fin K₁.n,
        let lkTris := (K₁.tets.filter (fun q => decide (u ∈ tetFinset q))).map
          (fun q => tetFinset q \ {u})
        lkTris.Nodup ∧
        ∀ F : Finset (Fin K₁.n), F ∈ lkTris ↔ (u ∉ F ∧ insert u F ∈ K₁.tets.map tetFinset) := by
      intro u
      dsimp only
      have hEqList :
          (K₁.tets.filter (fun q => decide (u ∈ tetFinset q))).map (fun q => tetFinset q \ {u}) =
          ((K₁.tets.map tetFinset).filter (fun Q => decide (u ∈ Q))).map (fun Q => Q \ {u}) := by
        rw [List.filter_map, List.map_map]
        rfl
      rw [hEqList]
      refine ⟨?_, ?_⟩
      · refine (hNodup₁.filter _).map_on ?_
        intro Q₁ hQ₁ Q₂ hQ₂ hEq
        have hu₁ : u ∈ Q₁ := of_decide_eq_true (List.mem_filter.mp hQ₁).2
        have hu₂ : u ∈ Q₂ := of_decide_eq_true (List.mem_filter.mp hQ₂).2
        calc Q₁ = insert u (Q₁ \ {u}) := (Finset.insert_sdiff_self_of_mem hu₁).symm
          _ = insert u (Q₂ \ {u}) := by rw [hEq]
          _ = Q₂ := Finset.insert_sdiff_self_of_mem hu₂
      · intro F
        rw [List.mem_map]
        constructor
        · rintro ⟨Q, hQ, rfl⟩
          rw [List.mem_filter] at hQ
          have hu : u ∈ Q := of_decide_eq_true hQ.2
          refine ⟨by simp, ?_⟩
          rw [Finset.insert_sdiff_self_of_mem hu]
          exact hQ.1
        · rintro ⟨hu_not, hIns⟩
          refine ⟨insert u F, List.mem_filter.mpr ⟨hIns, decide_eq_true (Finset.mem_insert_self u F)⟩, ?_⟩
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hu_not]
    have hNodupLen1 : ∀ {α : Type} [DecidableEq α] {L : List α} {p : α → Bool},
        L.Nodup →
        ((L.filter p).length = 1 ↔ ∃ x ∈ L, p x = true ∧ ∀ y ∈ L, p y = true → y = x) := by
      intro α _ L p hL
      constructor
      · intro hlen
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
        have hx_mem : x ∈ L.filter p := by rw [hx]; simp
        obtain ⟨hxL, hpx⟩ := List.mem_filter.mp hx_mem
        refine ⟨x, hxL, hpx, fun y hyL hpy => ?_⟩
        have hy_mem : y ∈ L.filter p := List.mem_filter.mpr ⟨hyL, hpy⟩
        rw [hx, List.mem_singleton] at hy_mem
        exact hy_mem
      · rintro ⟨x, hxL, hpx, huniq⟩
        have hFN : (L.filter p).Nodup := hL.filter p
        have hx_mem : x ∈ L.filter p := List.mem_filter.mpr ⟨hxL, hpx⟩
        cases hEq : L.filter p with
        | nil => rw [hEq] at hx_mem; cases hx_mem
        | cons a rest =>
          cases rest with
          | nil => rfl
          | cons b rest' =>
            exfalso
            rw [hEq] at hFN
            have ha_mem : a ∈ L.filter p := by rw [hEq]; simp
            have hb_mem : b ∈ L.filter p := by rw [hEq]; simp
            obtain ⟨haL, hpa⟩ := List.mem_filter.mp ha_mem
            obtain ⟨hbL, hpb⟩ := List.mem_filter.mp hb_mem
            have hab : a = b := (huniq a haL hpa).trans (huniq b hbL hpb).symm
            exact (List.nodup_cons.mp hFN).1 (by simp [hab])
    have hBdryChar : ∀ (K : CombMan3) (f : Finset (Fin K.n)),
        (K.tets.map tetFinset).Nodup →
        (K.isBdryFace f ↔
          f.card = 3 ∧ ∃ Q₀ ∈ K.tets.map tetFinset, f ⊆ Q₀ ∧
            ∀ Q ∈ K.tets.map tetFinset, f ⊆ Q → Q = Q₀) := by
      intro K f hN
      unfold CombMan3.isBdryFace
      have hLenEq : (K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length =
          ((K.tets.map tetFinset).filter (fun Q => decide (f ⊆ Q))).length := by
        rw [← List.length_map (f := tetFinset), List.filter_map]
        rfl
      rw [hLenEq, hNodupLen1 hN]
      simp only [decide_eq_true_eq]
    have hBdryIff : ∀ u : Fin K₁.n,
        (∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F) ↔
          (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ Φ u ⊆ f) := by
      intro u
      constructor
      · rintro ⟨F, hBdryF, huF⟩
        rw [hBdryChar K₁ F hNodup₁] at hBdryF
        rcases hBdryF with ⟨hF_card, Q₀, hQ₀_mem, hF_sub, hQ₀_uniq⟩
        obtain ⟨u₁, u₂, u₃, u₄, rfl, hc1, hc2, hc3, hu4_map, h12, h23, h34⟩ :=
          (hChainChar Q₀).mp hQ₀_mem
        have hc4 : (Φ u₄).card = 4 := hCard4_map (Φ u₄) hu4_map
        rcases List.mem_map.mp hu4_map with ⟨t₀, ht₀, hΦ4⟩
        have hQ₀_card : ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)).card = 4 := by
          have hne12 : u₁ ≠ u₂ := fun h => by have := congrArg (fun x => (Φ x).card) h; omega
          have hne13 : u₁ ≠ u₃ := fun h => by have := congrArg (fun x => (Φ x).card) h; omega
          have hne14 : u₁ ≠ u₄ := fun h => by have := congrArg (fun x => (Φ x).card) h; omega
          have hne23 : u₂ ≠ u₃ := fun h => by have := congrArg (fun x => (Φ x).card) h; omega
          have hne24 : u₂ ≠ u₄ := fun h => by have := congrArg (fun x => (Φ x).card) h; omega
          have hne34 : u₃ ≠ u₄ := fun h => by have := congrArg (fun x => (Φ x).card) h; omega
          rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14]),
              Finset.card_insert_of_notMem (by simp [hne23, hne24]),
              Finset.card_insert_of_notMem (by simp [hne34]),
              Finset.card_singleton]
        have hDiff1 : (({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) \ F).card = 1 := by
          rw [Finset.card_sdiff_of_subset hF_sub, hQ₀_card, hF_card]
        obtain ⟨w_om, hw_om⟩ := Finset.card_eq_one.mp hDiff1
        have hw_mem_diff : w_om ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) \ F := by
          rw [hw_om]; simp
        obtain ⟨hw_in_Q, hw_not_F⟩ := Finset.mem_sdiff.mp hw_mem_diff
        have hF_union : insert w_om F = {u₁, u₂, u₃, u₄} := by
          calc insert w_om F = {w_om} ∪ F := by ext z; simp
            _ = ({u₁, u₂, u₃, u₄} \ F) ∪ F := by rw [hw_om]
            _ = {u₁, u₂, u₃, u₄} := Finset.sdiff_union_of_subset hF_sub
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in_Q
        rcases hw_in_Q with rfl | rfl | rfl | rfl
        · exfalso
          obtain ⟨x, y, hxy, hΦ2⟩ := Finset.card_eq_two.mp hc2
          have hx_sub : ({x} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := by
            intro z hz; simp only [Finset.mem_singleton] at hz
            exact hΦ4 ▸ h34 (h23 (by rw [hΦ2, hz]; simp))
          have hy_sub : ({y} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ := by
            intro z hz; simp only [Finset.mem_singleton] at hz
            exact hΦ4 ▸ h34 (h23 (by rw [hΦ2, hz]; simp))
          obtain ⟨vx, hvx⟩ := hΦ_surj {x} (Finset.singleton_nonempty x) ⟨t₀, ht₀, hx_sub⟩
          obtain ⟨vy, hvy⟩ := hΦ_surj {y} (Finset.singleton_nonempty y) ⟨t₀, ht₀, hy_sub⟩
          have hQx : ({vx, u₂, u₃, u₄} : Finset (Fin K₁.n)) ∈ K₁.tets.map tetFinset := by
            rw [hChainChar]
            refine ⟨vx, u₂, u₃, u₄, rfl, by rw [hvx, Finset.card_singleton], hc2, hc3, hu4_map,
              ?_, h23, h34⟩
            rw [hvx, hΦ2]; intro z hz; simp only [Finset.mem_singleton] at hz; simp [hz]
          have hQy : ({vy, u₂, u₃, u₄} : Finset (Fin K₁.n)) ∈ K₁.tets.map tetFinset := by
            rw [hChainChar]
            refine ⟨vy, u₂, u₃, u₄, rfl, by rw [hvy, Finset.card_singleton], hc2, hc3, hu4_map,
              ?_, h23, h34⟩
            rw [hvy, hΦ2]; intro z hz; simp only [Finset.mem_singleton] at hz; simp [hz]
          have hF_sub_x : F ⊆ {vx, u₂, u₃, u₄} := by
            intro z hz
            have hzQ : z ∈ ({w_om, u₂, u₃, u₄} : Finset (Fin K₁.n)) := by
              rw [← hF_union]; exact Finset.mem_insert_of_mem hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ ⊢
            rcases hzQ with rfl | rfl | rfl | rfl
            · exact absurd hz hw_not_F
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          have hF_sub_y : F ⊆ {vy, u₂, u₃, u₄} := by
            intro z hz
            have hzQ : z ∈ ({w_om, u₂, u₃, u₄} : Finset (Fin K₁.n)) := by
              rw [← hF_union]; exact Finset.mem_insert_of_mem hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ ⊢
            rcases hzQ with rfl | rfl | rfl | rfl
            · exact absurd hz hw_not_F
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          have hEqXY : ({vx, u₂, u₃, u₄} : Finset (Fin K₁.n)) = {vy, u₂, u₃, u₄} :=
            (hQ₀_uniq _ hQx hF_sub_x).trans (hQ₀_uniq _ hQy hF_sub_y).symm
          have hvy_in : vy ∈ ({vx, u₂, u₃, u₄} : Finset (Fin K₁.n)) := by rw [hEqXY]; simp
          have hvy_eq_vx : vy = vx :=
            (hChainUniq hvy_in (by rw [hvx, Finset.card_singleton]) hc2 hc3 hc4).1
              (by rw [hvy, Finset.card_singleton])
          have hSetEq : ({y} : Finset (Fin K₀.n)) = {x} := by rw [← hvy, ← hvx, hvy_eq_vx]
          exact hxy (Finset.singleton_inj.mp hSetEq).symm
        · exfalso
          have hd13 : (Φ u₃ \ Φ u₁).card = 2 := by
            rw [Finset.card_sdiff_of_subset (h12.trans h23), hc3, hc1]
          obtain ⟨x, y, hxy, hDiff⟩ := Finset.card_eq_two.mp hd13
          have hx_in : x ∈ Φ u₃ \ Φ u₁ := by rw [hDiff]; simp
          have hy_in : y ∈ Φ u₃ \ Φ u₁ := by rw [hDiff]; simp
          obtain ⟨hx3, hx1⟩ := Finset.mem_sdiff.mp hx_in
          obtain ⟨hy3, hy1⟩ := Finset.mem_sdiff.mp hy_in
          have hsx_sub3 : insert x (Φ u₁) ⊆ Φ u₃ := Finset.insert_subset hx3 (h12.trans h23)
          have hsy_sub3 : insert y (Φ u₁) ⊆ Φ u₃ := Finset.insert_subset hy3 (h12.trans h23)
          obtain ⟨vx, hvx⟩ := hΦ_surj (insert x (Φ u₁)) (Finset.insert_nonempty _ _)
            ⟨t₀, ht₀, hsx_sub3.trans (h34.trans (le_of_eq hΦ4.symm))⟩
          obtain ⟨vy, hvy⟩ := hΦ_surj (insert y (Φ u₁)) (Finset.insert_nonempty _ _)
            ⟨t₀, ht₀, hsy_sub3.trans (h34.trans (le_of_eq hΦ4.symm))⟩
          have hcx : (Φ vx).card = 2 := by rw [hvx, Finset.card_insert_of_notMem hx1, hc1]
          have hcy : (Φ vy).card = 2 := by rw [hvy, Finset.card_insert_of_notMem hy1, hc1]
          have hQx : ({u₁, vx, u₃, u₄} : Finset (Fin K₁.n)) ∈ K₁.tets.map tetFinset := by
            rw [hChainChar]
            exact ⟨u₁, vx, u₃, u₄, rfl, hc1, hcx, hc3, hu4_map,
              by rw [hvx]; exact Finset.subset_insert _ _, by rw [hvx]; exact hsx_sub3, h34⟩
          have hQy : ({u₁, vy, u₃, u₄} : Finset (Fin K₁.n)) ∈ K₁.tets.map tetFinset := by
            rw [hChainChar]
            exact ⟨u₁, vy, u₃, u₄, rfl, hc1, hcy, hc3, hu4_map,
              by rw [hvy]; exact Finset.subset_insert _ _, by rw [hvy]; exact hsy_sub3, h34⟩
          have hF_sub_x : F ⊆ {u₁, vx, u₃, u₄} := by
            intro z hz
            have hzQ : z ∈ ({u₁, w_om, u₃, u₄} : Finset (Fin K₁.n)) := by
              rw [← hF_union]; exact Finset.mem_insert_of_mem hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ ⊢
            rcases hzQ with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hz hw_not_F
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          have hF_sub_y : F ⊆ {u₁, vy, u₃, u₄} := by
            intro z hz
            have hzQ : z ∈ ({u₁, w_om, u₃, u₄} : Finset (Fin K₁.n)) := by
              rw [← hF_union]; exact Finset.mem_insert_of_mem hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ ⊢
            rcases hzQ with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hz hw_not_F
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          have hEqXY : ({u₁, vx, u₃, u₄} : Finset (Fin K₁.n)) = {u₁, vy, u₃, u₄} :=
            (hQ₀_uniq _ hQx hF_sub_x).trans (hQ₀_uniq _ hQy hF_sub_y).symm
          have hvy_in : vy ∈ ({u₁, vx, u₃, u₄} : Finset (Fin K₁.n)) := by rw [hEqXY]; simp
          have hvy_eq_vx : vy = vx :=
            (hChainUniq hvy_in hc1 hcx hc3 hc4).2.1 hcy
          have hSetEq : insert y (Φ u₁) = insert x (Φ u₁) := by rw [← hvy, ← hvx, hvy_eq_vx]
          have hy_mem_x : y ∈ insert x (Φ u₁) := by rw [← hSetEq]; simp
          rcases Finset.mem_insert.mp hy_mem_x with rfl | hy1'
          · exact hxy rfl
          · exact hy1 hy1'
        · exfalso
          have hd24 : (Φ u₄ \ Φ u₂).card = 2 := by
            rw [Finset.card_sdiff_of_subset (h23.trans h34), hc4, hc2]
          obtain ⟨x, y, hxy, hDiff⟩ := Finset.card_eq_two.mp hd24
          have hx_in : x ∈ Φ u₄ \ Φ u₂ := by rw [hDiff]; simp
          have hy_in : y ∈ Φ u₄ \ Φ u₂ := by rw [hDiff]; simp
          obtain ⟨hx4, hx2⟩ := Finset.mem_sdiff.mp hx_in
          obtain ⟨hy4, hy2⟩ := Finset.mem_sdiff.mp hy_in
          have hsx_sub4 : insert x (Φ u₂) ⊆ Φ u₄ := Finset.insert_subset hx4 (h23.trans h34)
          have hsy_sub4 : insert y (Φ u₂) ⊆ Φ u₄ := Finset.insert_subset hy4 (h23.trans h34)
          obtain ⟨vx, hvx⟩ := hΦ_surj (insert x (Φ u₂)) (Finset.insert_nonempty _ _)
            ⟨t₀, ht₀, hsx_sub4.trans (le_of_eq hΦ4.symm)⟩
          obtain ⟨vy, hvy⟩ := hΦ_surj (insert y (Φ u₂)) (Finset.insert_nonempty _ _)
            ⟨t₀, ht₀, hsy_sub4.trans (le_of_eq hΦ4.symm)⟩
          have hcx : (Φ vx).card = 3 := by rw [hvx, Finset.card_insert_of_notMem hx2, hc2]
          have hcy : (Φ vy).card = 3 := by rw [hvy, Finset.card_insert_of_notMem hy2, hc2]
          have hQx : ({u₁, u₂, vx, u₄} : Finset (Fin K₁.n)) ∈ K₁.tets.map tetFinset := by
            rw [hChainChar]
            exact ⟨u₁, u₂, vx, u₄, rfl, hc1, hc2, hcx, hu4_map, h12,
              by rw [hvx]; exact Finset.subset_insert _ _, by rw [hvx]; exact hsx_sub4⟩
          have hQy : ({u₁, u₂, vy, u₄} : Finset (Fin K₁.n)) ∈ K₁.tets.map tetFinset := by
            rw [hChainChar]
            exact ⟨u₁, u₂, vy, u₄, rfl, hc1, hc2, hcy, hu4_map, h12,
              by rw [hvy]; exact Finset.subset_insert _ _, by rw [hvy]; exact hsy_sub4⟩
          have hF_sub_x : F ⊆ {u₁, u₂, vx, u₄} := by
            intro z hz
            have hzQ : z ∈ ({u₁, u₂, w_om, u₄} : Finset (Fin K₁.n)) := by
              rw [← hF_union]; exact Finset.mem_insert_of_mem hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ ⊢
            rcases hzQ with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd hz hw_not_F
            · exact Or.inr (Or.inr (Or.inr rfl))
          have hF_sub_y : F ⊆ {u₁, u₂, vy, u₄} := by
            intro z hz
            have hzQ : z ∈ ({u₁, u₂, w_om, u₄} : Finset (Fin K₁.n)) := by
              rw [← hF_union]; exact Finset.mem_insert_of_mem hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ ⊢
            rcases hzQ with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd hz hw_not_F
            · exact Or.inr (Or.inr (Or.inr rfl))
          have hEqXY : ({u₁, u₂, vx, u₄} : Finset (Fin K₁.n)) = {u₁, u₂, vy, u₄} :=
            (hQ₀_uniq _ hQx hF_sub_x).trans (hQ₀_uniq _ hQy hF_sub_y).symm
          have hvy_in : vy ∈ ({u₁, u₂, vx, u₄} : Finset (Fin K₁.n)) := by rw [hEqXY]; simp
          have hvy_eq_vx : vy = vx :=
            (hChainUniq hvy_in hc1 hc2 hcx hc4).2.2.1 hcy
          have hSetEq : insert y (Φ u₂) = insert x (Φ u₂) := by rw [← hvy, ← hvx, hvy_eq_vx]
          have hy_mem_x : y ∈ insert x (Φ u₂) := by rw [← hSetEq]; simp
          rcases Finset.mem_insert.mp hy_mem_x with rfl | hy2'
          · exact hxy rfl
          · exact hy2 hy2'
        · have hu_in123 : u = u₁ ∨ u = u₂ ∨ u = u₃ := by
            have huQ : u ∈ ({u₁, u₂, u₃, w_om} : Finset (Fin K₁.n)) := hF_sub huF
            simp only [Finset.mem_insert, Finset.mem_singleton] at huQ
            rcases huQ with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd huF hw_not_F
          have hΦu_sub : Φ u ⊆ Φ u₃ := by
            rcases hu_in123 with rfl | rfl | rfl
            · exact h12.trans h23
            · exact h23
            · exact Finset.Subset.rfl
          refine ⟨Φ u₃, ?_, hΦu_sub⟩
          rw [hBdryChar K₀ (Φ u₃) hNodup₀]
          refine ⟨hc3, Φ w_om, hu4_map, h34, fun S hS_map hS_sub => ?_⟩
          rcases List.mem_map.mp hS_map with ⟨tS, htS, rfl⟩
          obtain ⟨w₄, hw₄⟩ := hΦ_surj (tetFinset tS)
            (Finset.card_pos.mp (by rw [hCard4 tS htS]; omega)) ⟨tS, htS, Finset.Subset.rfl⟩
          have hQS : ({u₁, u₂, u₃, w₄} : Finset (Fin K₁.n)) ∈ K₁.tets.map tetFinset := by
            rw [hChainChar]
            exact ⟨u₁, u₂, u₃, w₄, rfl, hc1, hc2, hc3, by rw [hw₄]; exact hS_map,
              h12, h23, by rw [hw₄]; exact hS_sub⟩
          have hF_sub_S : F ⊆ {u₁, u₂, u₃, w₄} := by
            intro z hz
            have hzQ : z ∈ ({u₁, u₂, u₃, w_om} : Finset (Fin K₁.n)) := hF_sub hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ ⊢
            rcases hzQ with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact absurd hz hw_not_F
          have hEqQ : ({u₁, u₂, u₃, w₄} : Finset (Fin K₁.n)) = {u₁, u₂, u₃, w_om} :=
            hQ₀_uniq _ hQS hF_sub_S
          have hw₄_in : w₄ ∈ ({u₁, u₂, u₃, w_om} : Finset (Fin K₁.n)) := by rw [← hEqQ]; simp
          have hw₄_eq : w₄ = w_om :=
            (hChainUniq hw₄_in hc1 hc2 hc3 hc4).2.2.2 (by rw [hw₄, hCard4 tS htS])
          rw [← hw₄, hw₄_eq]
      · rintro ⟨f, hBdry_f, hΦu_sub⟩
        rw [hBdryChar K₀ f hNodup₀] at hBdry_f
        rcases hBdry_f with ⟨hf_card, S₀, hS₀_map, hf_sub_S₀, hS₀_uniq⟩
        rcases List.mem_map.mp hS₀_map with ⟨t₀, ht₀, rfl⟩
        have hu_ne : (Φ u).Nonempty := (hΦ_mem u).1
        have hu_pos : 0 < (Φ u).card := Finset.card_pos.mpr hu_ne
        have hu_le3 : (Φ u).card ≤ 3 := hf_card ▸ Finset.card_le_card hΦu_sub
        have hExtChain : ∃ s₁ s₂ : Finset (Fin K₀.n),
            s₁.card = 1 ∧ s₂.card = 2 ∧ s₁ ⊆ s₂ ∧ s₂ ⊆ f ∧
            (Φ u = s₁ ∨ Φ u = s₂ ∨ Φ u = f) := by
          have hCases : (Φ u).card = 1 ∨ (Φ u).card = 2 ∨ (Φ u).card = 3 := by omega
          rcases hCases with hc1 | hc2 | hc3
          · have hd : (f \ Φ u).card = 2 := by
              rw [Finset.card_sdiff_of_subset hΦu_sub, hf_card, hc1]
            obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (f \ Φ u).card by omega)
            obtain ⟨hy_f, hy_not⟩ := Finset.mem_sdiff.mp hy
            refine ⟨Φ u, insert y (Φ u), hc1,
              by rw [Finset.card_insert_of_notMem hy_not, hc1],
              Finset.subset_insert _ _, Finset.insert_subset hy_f hΦu_sub, Or.inl rfl⟩
          · obtain ⟨x, hx⟩ := hu_ne
            refine ⟨{x}, Φ u, Finset.card_singleton x, hc2,
              Finset.singleton_subset_iff.mpr hx, hΦu_sub, Or.inr (Or.inl rfl)⟩
          · have hEq_f : Φ u = f := Finset.eq_of_subset_of_card_le hΦu_sub (by omega)
            obtain ⟨x, hx⟩ := hu_ne
            have hx_f : x ∈ f := hEq_f ▸ hx
            have hEr_card : (f.erase x).card = 2 := by
              rw [Finset.card_erase_of_mem hx_f, hf_card]
            obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (f.erase x).card by omega)
            have hy_ne : y ≠ x := Finset.ne_of_mem_erase hy
            have hy_f : y ∈ f := Finset.mem_of_mem_erase hy
            refine ⟨{x}, {x, y}, Finset.card_singleton x, Finset.card_pair hy_ne.symm,
              by intro z hz; simp only [Finset.mem_singleton] at hz; simp [hz],
              by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                 rcases hz with rfl | rfl <;> assumption,
              Or.inr (Or.inr hEq_f)⟩
        obtain ⟨s₁, s₂, hs1_c, hs2_c, hs12, hs2f, hu_or⟩ := hExtChain
        obtain ⟨u₁, hu₁⟩ := hΦ_surj s₁ (Finset.card_pos.mp (by omega))
          ⟨t₀, ht₀, (hs12.trans hs2f).trans hf_sub_S₀⟩
        obtain ⟨u₂, hu₂⟩ := hΦ_surj s₂ (Finset.card_pos.mp (by omega))
          ⟨t₀, ht₀, hs2f.trans hf_sub_S₀⟩
        obtain ⟨u₃, hu₃⟩ := hΦ_surj f (Finset.card_pos.mp (by omega))
          ⟨t₀, ht₀, hf_sub_S₀⟩
        obtain ⟨u₄, hu₄⟩ := hΦ_surj (tetFinset t₀)
          (Finset.card_pos.mp (by rw [hCard4 t₀ ht₀]; omega)) ⟨t₀, ht₀, Finset.Subset.rfl⟩
        let F : Finset (Fin K₁.n) := {u₁, u₂, u₃}
        have hu_in_F : u ∈ F := by
          dsimp only [F]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hu_or with h | h | h
          · exact Or.inl (hΦ_inj (h.trans hu₁.symm))
          · exact Or.inr (Or.inl (hΦ_inj (h.trans hu₂.symm)))
          · exact Or.inr (Or.inr (hΦ_inj (h.trans hu₃.symm)))
        have hne12 : u₁ ≠ u₂ := fun h => by
          have := congrArg (fun x => (Φ x).card) h; rw [hu₁, hu₂, hs1_c, hs2_c] at this; omega
        have hne13 : u₁ ≠ u₃ := fun h => by
          have := congrArg (fun x => (Φ x).card) h; rw [hu₁, hu₃, hs1_c, hf_card] at this; omega
        have hne23 : u₂ ≠ u₃ := fun h => by
          have := congrArg (fun x => (Φ x).card) h; rw [hu₂, hu₃, hs2_c, hf_card] at this; omega
        have hF_card : F.card = 3 := by
          dsimp only [F]
          rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
        refine ⟨F, ?_, hu_in_F⟩
        rw [hBdryChar K₁ F hNodup₁]
        refine ⟨hF_card, {u₁, u₂, u₃, u₄}, ?_, ?_, ?_⟩
        · rw [hChainChar]
          exact ⟨u₁, u₂, u₃, u₄, rfl, by rw [hu₁, hs1_c], by rw [hu₂, hs2_c], by rw [hu₃, hf_card],
            by rw [hu₄]; exact hS₀_map,
            by rw [hu₁, hu₂]; exact hs12,
            by rw [hu₂, hu₃]; exact hs2f,
            by rw [hu₃, hu₄]; exact hf_sub_S₀⟩
        · intro z hz
          dsimp only [F] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · intro Q hQ_mem hF_sub_Q
          obtain ⟨w₁, w₂, w₃, w₄, rfl, hwc1, hwc2, hwc3, hw4_map, _, _, hw34⟩ :=
            (hChainChar Q).mp hQ_mem
          have hwc4 : (Φ w₄).card = 4 := hCard4_map (Φ w₄) hw4_map
          have hu1_in : u₁ ∈ ({w₁, w₂, w₃, w₄} : Finset (Fin K₁.n)) :=
            hF_sub_Q (by simp [F])
          have hu2_in : u₂ ∈ ({w₁, w₂, w₃, w₄} : Finset (Fin K₁.n)) :=
            hF_sub_Q (by simp [F])
          have hu3_in : u₃ ∈ ({w₁, w₂, w₃, w₄} : Finset (Fin K₁.n)) :=
            hF_sub_Q (by simp [F])
          have heq1 : u₁ = w₁ :=
            (hChainUniq hu1_in hwc1 hwc2 hwc3 hwc4).1 (by rw [hu₁, hs1_c])
          have heq2 : u₂ = w₂ :=
            (hChainUniq hu2_in hwc1 hwc2 hwc3 hwc4).2.1 (by rw [hu₂, hs2_c])
          have heq3 : u₃ = w₃ :=
            (hChainUniq hu3_in hwc1 hwc2 hwc3 hwc4).2.2.1 (by rw [hu₃, hf_card])
          have hf_sub_w4 : f ⊆ Φ w₄ := by
            rw [← hu₃, heq3]; exact hw34
          have hΦw4_eq : Φ w₄ = tetFinset t₀ := hS₀_uniq (Φ w₄) hw4_map hf_sub_w4
          have heq4 : w₄ = u₄ := hΦ_inj (hΦw4_eq.trans hu₄.symm)
          rw [heq1, heq2, heq3, heq4]
    exact ⟨hΦ_inj, hCard4, hΦ_mem, hΦ_surj, hNodup₁, hChainChar, hLkSpec, hBdryIff⟩

  
  
  
  obtain ⟨hΦ_inj, hCard4, hΦ_mem, hΦ_surj, _, hChainChar, hLkSpec, hBdryIff⟩ := hSpec
  have hNodup₀ : (K₀.tets.map tetFinset).Nodup := hValid₀.2.1
  have hVertCov₀ := hValid₀.2.2.1
  have hFaceDeg₀ := hValid₀.2.2.2.2.2.1
  have hEdgeLk₀ := hValid₀.2.2.2.2.2.2.1
  have hVertLk₀ := hValid₀.2.2.2.2.2.2.2.1
  have hCard4_map : ∀ S ∈ K₀.tets.map tetFinset, S.card = 4 := by
    intro S hS; rcases List.mem_map.mp hS with ⟨t, ht, rfl⟩; exact hCard4 t ht

  intro K₁ u lkTris lkEdgesSet lkVerts
  let Φ : Fin K₁.n → Finset (Fin K₀.n) := sdSimplexDef K₀
  let s : Finset (Fin K₀.n) := Φ u
  obtain ⟨hLkNodup, hLkMem⟩ := hLkSpec u
  have hs_simp : K₀.isSimplexOf s := hΦ_mem u
  have hs_pos : 0 < (sdSimplexDef K₀ u).card := Finset.card_pos.mpr hs_simp.1
  have hs_le4 : (sdSimplexDef K₀ u).card ≤ 4 := by
    obtain ⟨t_u, ht_u, hs_sub_u⟩ := hs_simp.2
    exact hCard4 t_u ht_u ▸ Finset.card_le_card hs_sub_u
  have hSplit :
      ((sdSimplexDef K₀ u).card = 2 ∨ (sdSimplexDef K₀ u).card = 3) ∨
      ((sdSimplexDef K₀ u).card = 1 ∨ (sdSimplexDef K₀ u).card = 4) := by omega

  rcases hSplit with hRank | hRank
  · 
    obtain ⟨hJ1, hJ2, _⟩ := hTool
    rcases hRank with hs2 | hs3
    · let e₀ := s
      let T_e := K₀.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))
      let lkEdges₀ := T_e.map (fun t => tetFinset t \ e₀)
      let lkVerts₀ := Finset.univ.filter (fun y : Fin K₀.n => ∃ s₀ ∈ lkEdges₀, y ∈ s₀)
      obtain ⟨t₀, ht₀, he₀_sub₀⟩ := hs_simp.2
      have ht₀_Te : t₀ ∈ T_e := List.mem_filter.mpr ⟨ht₀, decide_eq_true he₀_sub₀⟩
      have hTe_map_eq : T_e.map tetFinset =
          (K₀.tets.map tetFinset).filter (fun S => decide (e₀ ⊆ S)) := by
        dsimp only [T_e]; rw [List.filter_map]; rfl
      have hTe_map_nodup : (T_e.map tetFinset).Nodup := by
        rw [hTe_map_eq]; exact hNodup₀.filter _
      have hLkE0_nodup : lkEdges₀.Nodup := by
        have hEq : lkEdges₀ = (T_e.map tetFinset).map (fun S => S \ e₀) := by
          dsimp only [lkEdges₀]; rw [List.map_map]; rfl
        rw [hEq]
        refine hTe_map_nodup.map_on ?_
        intro S₁ hS₁ S₂ hS₂ hDiffEq
        rw [hTe_map_eq, List.mem_filter] at hS₁ hS₂
        have he₁ : e₀ ⊆ S₁ := of_decide_eq_true hS₁.2
        have he₂ : e₀ ⊆ S₂ := of_decide_eq_true hS₂.2
        calc S₁ = S₁ \ e₀ ∪ e₀ := (Finset.sdiff_union_of_subset he₁).symm
          _ = S₂ \ e₀ ∪ e₀ := by rw [hDiffEq]
          _ = S₂ := Finset.sdiff_union_of_subset he₂
      have hLkE0_card2 : ∀ s₀ ∈ lkEdges₀, s₀.card = 2 := by
        intro s₀ hs₀
        rcases List.mem_map.mp hs₀ with ⟨t, ht, rfl⟩
        obtain ⟨ht_mem, hsub_dec⟩ := List.mem_filter.mp ht
        rw [Finset.card_sdiff_of_subset (of_decide_eq_true hsub_dec), hCard4 t ht_mem, hs2]
      have hLkE0_len : lkEdges₀.length = T_e.length := List.length_map _
      have hTe_pos : 0 < T_e.length := List.length_pos_of_mem ht₀_Te
      obtain ⟨_, hDegBdry, hDegInt⟩ := hEdgeLk₀ e₀ hs2 hs_simp
      obtain ⟨hJ2_bdry, hJ2_int⟩ := hJ2 lkEdges₀ hLkE0_nodup hLkE0_card2
      let B : Finset (Fin K₁.n) := Finset.univ.filter (fun b => Φ b ⊂ e₀)
      let V₃ : Finset (Fin K₁.n) := Finset.univ.filter (fun w => ∃ y ∈ lkVerts₀, Φ w = insert y e₀)
      let V₄ : Finset (Fin K₁.n) := Finset.univ.filter (fun w => Φ w ∈ T_e.map tetFinset)
      let V_A : Finset (Fin K₁.n) := V₃ ∪ V₄
      let E_A : Finset (Finset (Fin K₁.n)) := Finset.univ.filter
        (fun e => ∃ w₃ ∈ V₃, ∃ w₄ ∈ V₄, e = {w₃, w₄} ∧ Φ w₃ ⊆ Φ w₄)
      have hCardB1 : ∀ b ∈ B, (Φ b).card = 1 := by
        intro b hb
        have hss : Φ b ⊂ e₀ := (Finset.mem_filter.mp hb).2
        have hpos : 0 < (Φ b).card := Finset.card_pos.mpr (hΦ_mem b).1
        have hlt : (Φ b).card < 2 := hs2 ▸ Finset.card_lt_card hss
        dsimp only [Φ] at *; omega
      have hy_not_e0 : ∀ y ∈ lkVerts₀, y ∉ e₀ := by
        intro y hy
        obtain ⟨s₀, hs₀, hys₀⟩ := (Finset.mem_filter.mp hy).2
        rcases List.mem_map.mp hs₀ with ⟨t, _, rfl⟩
        exact (Finset.mem_sdiff.mp hys₀).2
      have hCardV3 : ∀ w ∈ V₃, (Φ w).card = 3 := by
        intro w hw
        obtain ⟨y, hy, hΦw⟩ := (Finset.mem_filter.mp hw).2
        rw [hΦw, Finset.card_insert_of_notMem (hy_not_e0 y hy), hs2]
      have hCardV4 : ∀ w ∈ V₄, (Φ w).card = 4 := by
        intro w hw
        have hmem : Φ w ∈ T_e.map tetFinset := (Finset.mem_filter.mp hw).2
        rw [hTe_map_eq, List.mem_filter] at hmem
        exact hCard4_map (Φ w) hmem.1
      have hDisjV34 : Disjoint V₃ V₄ := by
        rw [Finset.disjoint_left]; intro w h3 h4
        have c3 := hCardV3 w h3; have c4 := hCardV4 w h4; omega
      have hDisjBVA : Disjoint B V_A := by
        rw [Finset.disjoint_left]; intro b hb hva
        have cb := hCardB1 b hb
        rcases Finset.mem_union.mp hva with h3 | h4
        · have c3 := hCardV3 b h3; omega
        · have c4 := hCardV4 b h4; omega
      have hB_card : B.card = 2 := by
        have hImg : B.image Φ = e₀.powersetCard 1 := by
          ext d
          simp only [Finset.mem_image, B, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powersetCard]
          constructor
          · rintro ⟨b, hss, rfl⟩
            have hc1 : (Φ b).card = 1 := by
              have hpos := Finset.card_pos.mpr (hΦ_mem b).1
              have hlt := hs2 ▸ Finset.card_lt_card hss
              dsimp only [Φ] at *; omega
            exact ⟨hss.1, hc1⟩
          · rintro ⟨hsub, hc1⟩
            obtain ⟨b, hb⟩ := hΦ_surj d (Finset.card_pos.mp (by omega))
              ⟨t₀, ht₀, hsub.trans he₀_sub₀⟩
            have hb' : Φ b = d := hb
            refine ⟨b, ?_, hb'⟩
            rw [hb']
            exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => by rw [h, hs2] at hc1; omega⟩
        calc B.card = (B.image Φ).card := (Finset.card_image_of_injective B hΦ_inj).symm
          _ = (e₀.powersetCard 1).card := by rw [hImg]
          _ = Nat.choose 2 1 := by rw [Finset.card_powersetCard, hs2]
          _ = 2 := by decide
      have hV3_card : V₃.card = lkVerts₀.card := by
        have hImg : V₃.image Φ = lkVerts₀.image (fun y => insert y e₀) := by
          ext d
          simp only [Finset.mem_image, V₃, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨w, ⟨y, hy, hEq⟩, rfl⟩
            exact ⟨y, hy, hEq.symm⟩
          · rintro ⟨y, hy, rfl⟩
            obtain ⟨s₀, hs₀, hys₀⟩ := (Finset.mem_filter.mp hy).2
            rcases List.mem_map.mp hs₀ with ⟨t, ht, rfl⟩
            obtain ⟨ht_mem, hsub_dec⟩ := List.mem_filter.mp ht
            have hsub_t : insert y e₀ ⊆ tetFinset t :=
              Finset.insert_subset (Finset.mem_sdiff.mp hys₀).1 (of_decide_eq_true hsub_dec)
            obtain ⟨w, hw⟩ := hΦ_surj (insert y e₀) (Finset.insert_nonempty _ _) ⟨t, ht_mem, hsub_t⟩
            exact ⟨w, ⟨y, hy, hw⟩, hw⟩
        have hInj : Set.InjOn (fun y : Fin K₀.n => insert y e₀) (lkVerts₀ : Set _) := by
          intro y₁ hy₁ y₂ hy₂ hEq
          dsimp only at hEq
          have h1 : (insert y₁ e₀) \ e₀ = {y₁} :=
            Finset.insert_sdiff_cancel (hy_not_e0 y₁ (Finset.mem_coe.mp hy₁))
          have h2 : (insert y₂ e₀) \ e₀ = {y₂} :=
            Finset.insert_sdiff_cancel (hy_not_e0 y₂ (Finset.mem_coe.mp hy₂))
          have hSing : ({y₁} : Finset (Fin K₀.n)) = {y₂} := by rw [← h1, ← h2, hEq]
          exact Finset.singleton_inj.mp hSing
        calc V₃.card = (V₃.image Φ).card := (Finset.card_image_of_injective V₃ hΦ_inj).symm
          _ = (lkVerts₀.image (fun y => insert y e₀)).card := by rw [hImg]
          _ = lkVerts₀.card := Finset.card_image_of_injOn hInj
      have hV4_card : V₄.card = lkEdges₀.length := by
        have hImg : V₄.image Φ = (T_e.map tetFinset).toFinset := by
          ext S
          simp only [Finset.mem_image, V₄, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_toFinset]
          constructor
          · rintro ⟨w, hw, rfl⟩; exact hw
          · intro hS
            rcases List.mem_map.mp hS with ⟨t, ht, rfl⟩
            have ht_mem : t ∈ K₀.tets := (List.mem_filter.mp ht).1
            obtain ⟨w, hw⟩ := hΦ_surj (tetFinset t)
              (Finset.card_pos.mp (by rw [hCard4 t ht_mem]; omega)) ⟨t, ht_mem, Finset.Subset.rfl⟩
            have hw' : Φ w = tetFinset t := hw
            exact ⟨w, by rw [hw']; exact hS, hw'⟩
        calc V₄.card = (V₄.image Φ).card := (Finset.card_image_of_injective V₄ hΦ_inj).symm
          _ = (T_e.map tetFinset).toFinset.card := by rw [hImg]
          _ = (T_e.map tetFinset).length := List.toFinset_card_of_nodup hTe_map_nodup
          _ = lkEdges₀.length := by rw [List.length_map, hLkE0_len]
      have hVA_card : V_A.card = lkVerts₀.card + lkEdges₀.length := by
        rw [Finset.card_union_of_disjoint hDisjV34, hV3_card, hV4_card]
      have hEA_props : ∀ e ∈ E_A, e.card = 2 ∧ e ⊆ V_A := by
        intro e he
        obtain ⟨w₃, hw₃, w₄, hw₄, rfl, _⟩ := (Finset.mem_filter.mp he).2
        have hne : w₃ ≠ w₄ := fun h => by
          have c3 := hCardV3 w₃ hw₃; have c4 := hCardV4 w₄ hw₄; subst h; omega
        refine ⟨Finset.card_pair hne, ?_⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_union_left _ hw₃
        · exact Finset.mem_union_right _ hw₄
      have hVA_inc : ∀ a ∈ V_A, ∃ e ∈ E_A, a ∈ e := by
        intro a ha
        rcases Finset.mem_union.mp ha with ha3 | ha4
        · obtain ⟨y, hy, hΦa⟩ := (Finset.mem_filter.mp ha3).2
          obtain ⟨s₀, hs₀, hys₀⟩ := (Finset.mem_filter.mp hy).2
          rcases List.mem_map.mp hs₀ with ⟨t, ht, rfl⟩
          obtain ⟨ht_mem, hsub_dec⟩ := List.mem_filter.mp ht
          obtain ⟨w₄, hw₄⟩ := hΦ_surj (tetFinset t)
            (Finset.card_pos.mp (by rw [hCard4 t ht_mem]; omega)) ⟨t, ht_mem, Finset.Subset.rfl⟩
          have hw₄' : Φ w₄ = tetFinset t := hw₄
          have hw₄_V4 : w₄ ∈ V₄ := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [hw₄']; exact List.mem_map_of_mem ht⟩
          have hsub34 : Φ a ⊆ Φ w₄ := by
            rw [hΦa, hw₄']
            exact Finset.insert_subset (Finset.mem_sdiff.mp hys₀).1 (of_decide_eq_true hsub_dec)
          refine ⟨{a, w₄}, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, a, ha3, w₄, hw₄_V4, rfl, hsub34⟩, by simp⟩
        · have hmem : Φ a ∈ T_e.map tetFinset := (Finset.mem_filter.mp ha4).2
          rcases List.mem_map.mp hmem with ⟨t, ht, hΦa⟩
          obtain ⟨ht_mem, hsub_dec⟩ := List.mem_filter.mp ht
          have he0_sub : e₀ ⊆ tetFinset t := of_decide_eq_true hsub_dec
          have hd_card : (tetFinset t \ e₀).card = 2 := by
            rw [Finset.card_sdiff_of_subset he0_sub, hCard4 t ht_mem, hs2]
          obtain ⟨y, hy_diff⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t \ e₀).card)
          have hy_v0 : y ∈ lkVerts₀ := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, tetFinset t \ e₀, List.mem_map_of_mem ht, hy_diff⟩
          have hsub34 : insert y e₀ ⊆ tetFinset t :=
            Finset.insert_subset (Finset.mem_sdiff.mp hy_diff).1 he0_sub
          obtain ⟨w₃, hw₃⟩ := hΦ_surj (insert y e₀) (Finset.insert_nonempty _ _) ⟨t, ht_mem, hsub34⟩
          have hw₃' : Φ w₃ = insert y e₀ := hw₃
          have hw₃_V3 : w₃ ∈ V₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy_v0, hw₃'⟩
          refine ⟨{w₃, a}, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, w₃, hw₃_V3, a, ha4, rfl, by rw [hw₃', ← hΦa]; exact hsub34⟩, by simp⟩
      have hEA_card : E_A.card = 2 * lkEdges₀.length := by
        let S_fin := (T_e.map tetFinset).toFinset
        let SigE := S_fin.sigma (fun S => S \ e₀)
        let mkPair : (Σ _ : Finset (Fin K₀.n), Fin K₀.n) → Finset (Finset (Fin K₀.n)) :=
          fun p => {insert p.2 e₀, p.1}
        have hImg : E_A.image (Finset.image Φ) = SigE.image mkPair := by
          ext P
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨e, he, rfl⟩
            obtain ⟨w₃, hw₃, w₄, hw₄, rfl, hsub34⟩ := (Finset.mem_filter.mp he).2
            obtain ⟨y, hy, hΦ3⟩ := (Finset.mem_filter.mp hw₃).2
            have hΦ4_mem : Φ w₄ ∈ T_e.map tetFinset := (Finset.mem_filter.mp hw₄).2
            have hy_in_4 : y ∈ Φ w₄ := hsub34 (by rw [hΦ3]; simp)
            have hy_diff : y ∈ Φ w₄ \ e₀ := Finset.mem_sdiff.mpr ⟨hy_in_4, hy_not_e0 y hy⟩
            exact ⟨⟨Φ w₄, y⟩, Finset.mem_sigma.mpr ⟨List.mem_toFinset.mpr hΦ4_mem, hy_diff⟩,
              by simp [mkPair, hΦ3]⟩
          · rintro ⟨⟨S, y⟩, hp, rfl⟩
            obtain ⟨hS_fin, hy_diff⟩ := Finset.mem_sigma.mp hp
            have hS_mem : S ∈ T_e.map tetFinset := List.mem_toFinset.mp hS_fin
            rcases List.mem_map.mp hS_mem with ⟨t, ht, rfl⟩
            obtain ⟨ht_mem, hsub_dec⟩ := List.mem_filter.mp ht
            have he0_sub : e₀ ⊆ tetFinset t := of_decide_eq_true hsub_dec
            have hy_v0 : y ∈ lkVerts₀ := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, tetFinset t \ e₀, List.mem_map_of_mem ht, hy_diff⟩
            have hsub34 : insert y e₀ ⊆ tetFinset t :=
              Finset.insert_subset (Finset.mem_sdiff.mp hy_diff).1 he0_sub
            obtain ⟨w₃, hw₃⟩ := hΦ_surj (insert y e₀) (Finset.insert_nonempty _ _) ⟨t, ht_mem, hsub34⟩
            obtain ⟨w₄, hw₄⟩ := hΦ_surj (tetFinset t)
              (Finset.card_pos.mp (by rw [hCard4 t ht_mem]; omega)) ⟨t, ht_mem, Finset.Subset.rfl⟩
            have hw₃' : Φ w₃ = insert y e₀ := hw₃
            have hw₄' : Φ w₄ = tetFinset t := hw₄
            have hw₃_V3 : w₃ ∈ V₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy_v0, hw₃'⟩
            have hw₄_V4 : w₄ ∈ V₄ := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by rw [hw₄']; exact hS_mem⟩
            refine ⟨{w₃, w₄}, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, w₃, hw₃_V3, w₄, hw₄_V4, rfl, by rw [hw₃', hw₄']; exact hsub34⟩, ?_⟩
            simp [mkPair, hw₃', hw₄']
        have hInj : Set.InjOn mkPair (SigE : Set _) := by
          rintro ⟨S₁, y₁⟩ hp₁ ⟨S₂, y₂⟩ hp₂ hEq
          obtain ⟨hS₁, hy₁⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁)
          obtain ⟨hS₂, hy₂⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂)
          have hS₁_map : S₁ ∈ K₀.tets.map tetFinset := by
            have := List.mem_toFinset.mp hS₁; rw [hTe_map_eq, List.mem_filter] at this; exact this.1
          have hS₂_map : S₂ ∈ K₀.tets.map tetFinset := by
            have := List.mem_toFinset.mp hS₂; rw [hTe_map_eq, List.mem_filter] at this; exact this.1
          have hcS₁ : S₁.card = 4 := hCard4_map S₁ hS₁_map
          have hcS₂ : S₂.card = 4 := hCard4_map S₂ hS₂_map
          have hy₁_not : y₁ ∉ e₀ := (Finset.mem_sdiff.mp hy₁).2
          have hy₂_not : y₂ ∉ e₀ := (Finset.mem_sdiff.mp hy₂).2
          have hcI₁ : (insert y₁ e₀).card = 3 := by rw [Finset.card_insert_of_notMem hy₁_not, hs2]
          have hcI₂ : (insert y₂ e₀).card = 3 := by rw [Finset.card_insert_of_notMem hy₂_not, hs2]
          dsimp only [mkPair] at hEq
          have hS₁_in : S₁ ∈ ({insert y₂ e₀, S₂} : Finset (Finset (Fin K₀.n))) := by rw [← hEq]; simp
          have hI₁_in : insert y₁ e₀ ∈ ({insert y₂ e₀, S₂} : Finset (Finset (Fin K₀.n))) := by
            rw [← hEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hS₁_in hI₁_in
          have hS_eq : S₁ = S₂ := by
            rcases hS₁_in with h | h
            · exfalso; have := congrArg Finset.card h; omega
            · exact h
          have hI_eq : insert y₁ e₀ = insert y₂ e₀ := by
            rcases hI₁_in with h | h
            · exact h
            · exfalso; have := congrArg Finset.card h; omega
          have hy_eq : y₁ = y₂ := by
            have hSing : ({y₁} : Finset (Fin K₀.n)) = {y₂} := by
              rw [← Finset.insert_sdiff_cancel hy₁_not, ← Finset.insert_sdiff_cancel hy₂_not, hI_eq]
            exact Finset.singleton_inj.mp hSing
          subst hS_eq hy_eq; rfl
        calc E_A.card
            = (E_A.image (Finset.image Φ)).card :=
                (Finset.card_image_of_injective _ (Finset.image_injective hΦ_inj)).symm
          _ = (SigE.image mkPair).card := by rw [hImg]
          _ = SigE.card := Finset.card_image_of_injOn hInj
          _ = ∑ S ∈ S_fin, (S \ e₀).card := Finset.card_sigma _ _
          _ = ∑ _S ∈ S_fin, 2 := by
                refine Finset.sum_congr rfl fun S hS => ?_
                have hSm := List.mem_toFinset.mp hS
                rw [hTe_map_eq, List.mem_filter] at hSm
                rw [Finset.card_sdiff_of_subset (of_decide_eq_true hSm.2), hCard4_map S hSm.1, hs2]
          _ = S_fin.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ = 2 * lkEdges₀.length := by
                rw [List.toFinset_card_of_nodup hTe_map_nodup, List.length_map, hLkE0_len]; ring
      have hLkJoin : ∀ F : Finset (Fin K₁.n), F ∈ lkTris ↔ ∃ b ∈ B, ∃ e ∈ E_A, F = insert b e := by
        intro F
        rw [hLkMem]
        constructor
        · rintro ⟨hu_not, hIns⟩
          obtain ⟨u₁, u₂, u₃, u₄, hEqQ, hc1, hc2, hc3, hu4_map, h12, h23, h34⟩ :=
            (hChainChar (insert u F)).mp hIns
          have hc4 : (sdSimplexDef K₀ u₄).card = 4 := hCard4_map (sdSimplexDef K₀ u₄) hu4_map
          have hu_in : u ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := by rw [← hEqQ]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
          have hu_eq : u = u₂ := by
            rcases hu_in with rfl | rfl | rfl | rfl <;> omega
          subst hu_eq
          have hne12 : u₁ ≠ u := fun h => by subst h; omega
          have hne32 : u₃ ≠ u := fun h => by subst h; omega
          have hne42 : u₄ ≠ u := fun h => by subst h; omega
          have hF_eq : F = insert u₁ {u₃, u₄} := by
            have hEr : F = (insert u F).erase u := (Finset.erase_insert hu_not).symm
            rw [hEr, hEqQ]
            ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hzu, rfl | rfl | rfl | rfl⟩
              · exact Or.inl rfl
              · exact absurd rfl hzu
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            · rintro (rfl | rfl | rfl)
              · exact ⟨hne12, Or.inl rfl⟩
              · exact ⟨hne32, Or.inr (Or.inr (Or.inl rfl))⟩
              · exact ⟨hne42, Or.inr (Or.inr (Or.inr rfl))⟩
          have hb_B : u₁ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.ssubset_iff_subset_ne.mpr ⟨h12, fun h => by
              change Φ u₁ = e₀ at h; dsimp only [Φ, e₀, s] at h; rw [h] at hc1; omega⟩⟩
          have hu4_Te : Φ u₄ ∈ T_e.map tetFinset := by
            rw [hTe_map_eq, List.mem_filter]
            exact ⟨hu4_map, decide_eq_true (h23.trans h34)⟩
          have hu4_V4 : u₄ ∈ V₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu4_Te⟩
          have hd23 : (Φ u₃ \ e₀).card = 1 := by
            rw [Finset.card_sdiff_of_subset h23, hc3, hs2]
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hd23
          have hy_in : y ∈ Φ u₃ \ e₀ := by rw [hy]; simp
          obtain ⟨hy3, hy_not⟩ := Finset.mem_sdiff.mp hy_in
          have hu3_eq : Φ u₃ = insert y e₀ := by
            calc Φ u₃ = Φ u₃ \ e₀ ∪ e₀ := (Finset.sdiff_union_of_subset h23).symm
              _ = {y} ∪ e₀ := by rw [hy]
              _ = insert y e₀ := by ext z; simp
          rcases List.mem_map.mp hu4_Te with ⟨t₄, ht₄, hΦ4⟩
          have hy_v0 : y ∈ lkVerts₀ := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, tetFinset t₄ \ e₀, List.mem_map_of_mem ht₄,
              Finset.mem_sdiff.mpr ⟨hΦ4.symm ▸ h34 hy3, hy_not⟩⟩
          have hu3_V3 : u₃ ∈ V₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy_v0, hu3_eq⟩
          exact ⟨u₁, hb_B, {u₃, u₄}, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, u₃, hu3_V3, u₄, hu4_V4, rfl, h34⟩, hF_eq⟩
        · rintro ⟨b, hb, e, he, rfl⟩
          obtain ⟨w₃, hw₃, w₄, hw₄, rfl, hsub34⟩ := (Finset.mem_filter.mp he).2
          have hcb : (Φ b).card = 1 := hCardB1 b hb
          have hc3 : (Φ w₃).card = 3 := hCardV3 w₃ hw₃
          have hc4 : (Φ w₄).card = 4 := hCardV4 w₄ hw₄
          have hsub12 : Φ b ⊆ e₀ := ((Finset.mem_filter.mp hb).2).1
          obtain ⟨y, _, hΦ3⟩ := (Finset.mem_filter.mp hw₃).2
          have hsub23 : e₀ ⊆ Φ w₃ := by rw [hΦ3]; exact Finset.subset_insert _ _
          have hw4_map : Φ w₄ ∈ K₀.tets.map tetFinset := by
            have := (Finset.mem_filter.mp hw₄).2
            rw [hTe_map_eq, List.mem_filter] at this; exact this.1
          have hu_not : u ∉ insert b ({w₃, w₄} : Finset (Fin K₁.n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl | rfl) <;> (dsimp only [Φ] at hcb hc3 hc4; omega)
          refine ⟨hu_not, ?_⟩
          rw [hChainChar]
          refine ⟨b, u, w₃, w₄, Finset.insert_comm u b {w₃, w₄},
            hcb, hs2, hc3, hw4_map, hsub12, hsub23, hsub34⟩
      have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; omega)
      have hEA_ne : E_A.Nonempty := Finset.card_pos.mp (by rw [hEA_card, hLkE0_len]; omega)
      obtain ⟨hConn, hEuler⟩ := hJ1 B V_A E_A lkTris hDisjBVA hB_ne hEA_ne hEA_props hVA_inc
        hLkNodup hLkJoin
      refine ⟨hConn, ?_, ?_⟩
      · intro hBdry1
        have hBdry0 : ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e₀ ⊆ f :=
          (hBdryIff u).mp hBdry1
        have hV0_eq : lkVerts₀.card = lkEdges₀.length + 1 := hJ2_bdry (hDegBdry hBdry0)
        rw [hEuler, hB_card, hVA_card, hEA_card, hV0_eq]
        push_cast; ring
      · intro hNotBdry1
        have hNotBdry0 : ¬ ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e₀ ⊆ f :=
          fun h => hNotBdry1 ((hBdryIff u).mpr h)
        have hV0_eq : lkVerts₀.card = lkEdges₀.length := hJ2_int (hDegInt hNotBdry0)
        rw [hEuler, hB_card, hVA_card, hEA_card, hV0_eq]
        push_cast; ring

    · have hs3' : s.card = 3 := hs3
      let T_s := K₀.tets.filter (fun t => decide (s ⊆ tetFinset t))
      have hTs_12 : T_s.length = 1 ∨ T_s.length = 2 := hFaceDeg₀ s hs3' hs_simp
      have hTs_map_eq : T_s.map tetFinset =
          (K₀.tets.map tetFinset).filter (fun S => decide (s ⊆ S)) := by
        dsimp only [T_s]; rw [List.filter_map]; rfl
      have hTs_map_nodup : (T_s.map tetFinset).Nodup := by
        rw [hTs_map_eq]; exact hNodup₀.filter _
      have hBdry3_iff : (∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F) ↔ T_s.length = 1 := by
        rw [hBdryIff u]
        constructor
        · rintro ⟨f, ⟨hf_card, hlen1⟩, hsf⟩
          have hfeq : s = f := Finset.eq_of_subset_of_card_le hsf (by omega)
          subst hfeq; exact hlen1
        · intro hlen1
          exact ⟨s, ⟨hs3', hlen1⟩, Finset.Subset.rfl⟩
      let B : Finset (Fin K₁.n) := Finset.univ.filter (fun b => Φ b ∈ T_s.map tetFinset)
      let V_A : Finset (Fin K₁.n) := Finset.univ.filter (fun a => Φ a ⊂ s)
      let E_A : Finset (Finset (Fin K₁.n)) := Finset.univ.filter
        (fun e => ∃ w₁ w₂ : Fin K₁.n,
          e = {w₁, w₂} ∧ (Φ w₁).card = 1 ∧ (Φ w₂).card = 2 ∧ Φ w₁ ⊆ Φ w₂ ∧ Φ w₂ ⊆ s)
      have hCardB4 : ∀ b ∈ B, (Φ b).card = 4 := by
        intro b hb
        have hmem := (Finset.mem_filter.mp hb).2
        rw [hTs_map_eq, List.mem_filter] at hmem
        exact hCard4_map (Φ b) hmem.1
      have hCardVA : ∀ a ∈ V_A, (Φ a).card = 1 ∨ (Φ a).card = 2 := by
        intro a ha
        have hss : Φ a ⊂ s := (Finset.mem_filter.mp ha).2
        have hpos : 0 < (Φ a).card := Finset.card_pos.mpr (hΦ_mem a).1
        have hlt : (Φ a).card < 3 := hs3 ▸ Finset.card_lt_card hss
        dsimp only [Φ] at *; omega
      have hDisjBVA : Disjoint B V_A := by
        rw [Finset.disjoint_left]; intro b hb ha
        have cb := hCardB4 b hb
        rcases hCardVA b ha with c1 | c2 <;> omega
      have hB_card : B.card = T_s.length := by
        have hImg : B.image Φ = (T_s.map tetFinset).toFinset := by
          ext S
          simp only [Finset.mem_image, B, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_toFinset]
          constructor
          · rintro ⟨b, hb, rfl⟩; exact hb
          · intro hS
            rcases List.mem_map.mp hS with ⟨t, ht, rfl⟩
            have ht_mem : t ∈ K₀.tets := (List.mem_filter.mp ht).1
            obtain ⟨b, hb⟩ := hΦ_surj (tetFinset t)
              (Finset.card_pos.mp (by rw [hCard4 t ht_mem]; omega)) ⟨t, ht_mem, Finset.Subset.rfl⟩
            have hb' : Φ b = tetFinset t := hb
            exact ⟨b, by rw [hb']; exact hS, hb'⟩
        calc B.card = (B.image Φ).card := (Finset.card_image_of_injective B hΦ_inj).symm
          _ = (T_s.map tetFinset).toFinset.card := by rw [hImg]
          _ = (T_s.map tetFinset).length := List.toFinset_card_of_nodup hTs_map_nodup
          _ = T_s.length := List.length_map _
      obtain ⟨t₀, ht₀, hs_sub₀⟩ := hs_simp.2
      have hVA_card : V_A.card = 6 := by
        have hImg : V_A.image Φ = (s.powerset.erase s).erase ∅ := by
          ext d
          simp only [Finset.mem_image, V_A, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, Finset.mem_powerset]
          constructor
          · rintro ⟨a, hss, rfl⟩
            exact ⟨Finset.nonempty_iff_ne_empty.mp (hΦ_mem a).1, hss.ne, hss.1⟩
          · rintro ⟨hne_emp, hne_s, hsub⟩
            obtain ⟨a, ha⟩ := hΦ_surj d (Finset.nonempty_iff_ne_empty.mpr hne_emp)
              ⟨t₀, ht₀, hsub.trans hs_sub₀⟩
            have ha' : Φ a = d := ha
            exact ⟨a, by rw [ha']; exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_s⟩, ha'⟩
        have hs_ne_emp : s ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hs_simp.1
        have hemp_in : (∅ : Finset (Fin K₀.n)) ∈ s.powerset.erase s :=
          Finset.mem_erase.mpr ⟨hs_ne_emp.symm, Finset.empty_mem_powerset s⟩
        have hs_in : s ∈ s.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
        calc V_A.card = (V_A.image Φ).card := (Finset.card_image_of_injective V_A hΦ_inj).symm
          _ = ((s.powerset.erase s).erase ∅).card := by rw [hImg]
          _ = (s.powerset.erase s).card - 1 := Finset.card_erase_of_mem hemp_in
          _ = s.powerset.card - 1 - 1 := by rw [Finset.card_erase_of_mem hs_in]
          _ = 6 := by rw [Finset.card_powerset, hs3']; norm_num
      have hEA_props : ∀ e ∈ E_A, e.card = 2 ∧ e ⊆ V_A := by
        intro e he
        obtain ⟨w₁, w₂, rfl, hc1, hc2, h12, h2s⟩ := (Finset.mem_filter.mp he).2
        have hne : w₁ ≠ w₂ := fun h => by subst h; omega
        refine ⟨Finset.card_pair hne, ?_⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.ssubset_iff_subset_ne.mpr ⟨h12.trans h2s, fun h => by rw [h] at hc1; omega⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.ssubset_iff_subset_ne.mpr ⟨h2s, fun h => by rw [h] at hc2; omega⟩⟩
      have hVA_inc : ∀ a ∈ V_A, ∃ e ∈ E_A, a ∈ e := by
        intro a ha
        have hsub_a : Φ a ⊆ s := ((Finset.mem_filter.mp ha).2).1
        rcases hCardVA a ha with hc1 | hc2
        · have hd : (s \ Φ a).card = 2 := by rw [Finset.card_sdiff_of_subset hsub_a, hs3', hc1]
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (s \ Φ a).card)
          obtain ⟨hys, hy_not⟩ := Finset.mem_sdiff.mp hy
          have hsub2 : insert y (Φ a) ⊆ s := Finset.insert_subset hys hsub_a
          obtain ⟨w₂, hw₂⟩ := hΦ_surj (insert y (Φ a)) (Finset.insert_nonempty _ _)
            ⟨t₀, ht₀, hsub2.trans hs_sub₀⟩
          have hw₂' : Φ w₂ = insert y (Φ a) := hw₂
          refine ⟨{a, w₂}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, w₂, rfl, hc1,
            by rw [hw₂', Finset.card_insert_of_notMem hy_not, hc1],
            by rw [hw₂']; exact Finset.subset_insert _ _,
            by rw [hw₂']; exact hsub2⟩, by simp⟩
        · obtain ⟨x, hx⟩ := (hΦ_mem a).1
          have hsub1 : ({x} : Finset (Fin K₀.n)) ⊆ Φ a := Finset.singleton_subset_iff.mpr hx
          obtain ⟨w₁, hw₁⟩ := hΦ_surj {x} (Finset.singleton_nonempty _)
            ⟨t₀, ht₀, (hsub1.trans hsub_a).trans hs_sub₀⟩
          have hw₁' : Φ w₁ = {x} := hw₁
          refine ⟨{w₁, a}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁, a, rfl,
            by rw [hw₁', Finset.card_singleton], hc2,
            by rw [hw₁']; exact hsub1, hsub_a⟩, by simp⟩
      have hEA_card : E_A.card = 6 := by
        let SigS := s.sigma (fun x => s.erase x)
        let mkPair : (Σ _ : Fin K₀.n, Fin K₀.n) → Finset (Finset (Fin K₀.n)) :=
          fun p => {{p.1}, {p.1, p.2}}
        have hImg : E_A.image (Finset.image Φ) = SigS.image mkPair := by
          ext P
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨e, he, rfl⟩
            obtain ⟨w₁, w₂, rfl, hc1, hc2, h12, h2s⟩ := (Finset.mem_filter.mp he).2
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
            have hd12 : (Φ w₂ \ Φ w₁).card = 1 := by
              rw [Finset.card_sdiff_of_subset h12, hc2, hc1]
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hd12
            have hy_in : y ∈ Φ w₂ \ Φ w₁ := by rw [hy]; simp
            have hyx_ne : y ≠ x := fun h => (Finset.mem_sdiff.mp hy_in).2 (by rw [hx, h]; simp)
            have hw2_eq : Φ w₂ = {x, y} := by
              calc Φ w₂ = Φ w₂ \ Φ w₁ ∪ Φ w₁ := (Finset.sdiff_union_of_subset h12).symm
                _ = {y} ∪ {x} := by rw [hy, hx]
                _ = {x, y} := by ext z; simp [or_comm]
            have hxs : x ∈ s := h2s (h12 (by rw [hx]; simp))
            have hy_er : y ∈ s.erase x :=
              Finset.mem_erase.mpr ⟨hyx_ne, h2s (Finset.mem_sdiff.mp hy_in).1⟩
            exact ⟨⟨x, y⟩, Finset.mem_sigma.mpr ⟨hxs, hy_er⟩, by simp [mkPair, hx, hw2_eq]⟩
          · rintro ⟨⟨x, y⟩, hp, rfl⟩
            obtain ⟨hxs, hy_er⟩ := Finset.mem_sigma.mp hp
            have hyx_ne : y ≠ x := Finset.ne_of_mem_erase hy_er
            have hys : y ∈ s := Finset.mem_of_mem_erase hy_er
            have hsub1 : ({x} : Finset (Fin K₀.n)) ⊆ s := Finset.singleton_subset_iff.mpr hxs
            have hsub2 : ({x, y} : Finset (Fin K₀.n)) ⊆ s := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            obtain ⟨w₁, hw₁⟩ := hΦ_surj {x} (Finset.singleton_nonempty _)
              ⟨t₀, ht₀, hsub1.trans hs_sub₀⟩
            obtain ⟨w₂, hw₂⟩ := hΦ_surj {x, y} (Finset.insert_nonempty _ _)
              ⟨t₀, ht₀, hsub2.trans hs_sub₀⟩
            have hw₁' : Φ w₁ = {x} := hw₁
            have hw₂' : Φ w₂ = {x, y} := hw₂
            refine ⟨{w₁, w₂}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁, w₂, rfl,
              by rw [hw₁', Finset.card_singleton],
              by rw [hw₂', Finset.card_pair hyx_ne.symm],
              by rw [hw₁', hw₂']; intro z hz; simp only [Finset.mem_singleton] at hz; simp [hz],
              by rw [hw₂']; exact hsub2⟩, ?_⟩
            simp [mkPair, hw₁', hw₂']
        have hInj : Set.InjOn mkPair (SigS : Set _) := by
          rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
          obtain ⟨_, hy₁_er⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hp₁)
          obtain ⟨_, hy₂_er⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hp₂)
          have hne1 : x₁ ≠ y₁ := (Finset.ne_of_mem_erase hy₁_er).symm
          have hne2 : x₂ ≠ y₂ := (Finset.ne_of_mem_erase hy₂_er).symm
          have hc2_1 : ({x₁, y₁} : Finset (Fin K₀.n)).card = 2 := Finset.card_pair hne1
          have hc2_2 : ({x₂, y₂} : Finset (Fin K₀.n)).card = 2 := Finset.card_pair hne2
          dsimp only [mkPair] at hEq
          have hx1_in : ({x₁} : Finset (Fin K₀.n)) ∈ ({{x₂}, {x₂, y₂}} : Finset (Finset (Fin K₀.n))) := by
            rw [← hEq]; simp
          have hp1_in : ({x₁, y₁} : Finset (Fin K₀.n)) ∈ ({{x₂}, {x₂, y₂}} : Finset (Finset (Fin K₀.n))) := by
            rw [← hEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1_in hp1_in
          have hx_eq : x₁ = x₂ := by
            rcases hx1_in with h | h
            · exact Finset.singleton_inj.mp h
            · exfalso; have := congrArg Finset.card h; rw [Finset.card_singleton, hc2_2] at this; omega
          have hp_eq : ({x₁, y₁} : Finset (Fin K₀.n)) = {x₂, y₂} := by
            rcases hp1_in with h | h
            · exfalso; have := congrArg Finset.card h; rw [hc2_1, Finset.card_singleton] at this; omega
            · exact h
          have hy_eq : y₁ = y₂ := by
            have : y₁ ∈ ({x₂, y₂} : Finset (Fin K₀.n)) := by rw [← hp_eq]; simp
            rw [← hx_eq] at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h
            · exact absurd h.symm hne1
            · exact h
          subst hx_eq hy_eq; rfl
        calc E_A.card
            = (E_A.image (Finset.image Φ)).card :=
                (Finset.card_image_of_injective _ (Finset.image_injective hΦ_inj)).symm
          _ = (SigS.image mkPair).card := by rw [hImg]
          _ = SigS.card := Finset.card_image_of_injOn hInj
          _ = ∑ x ∈ s, (s.erase x).card := Finset.card_sigma _ _
          _ = ∑ _x ∈ s, 2 := by
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [Finset.card_erase_of_mem hx, hs3']
          _ = s.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ = 6 := by rw [hs3']
      have hLkJoin : ∀ F : Finset (Fin K₁.n), F ∈ lkTris ↔ ∃ b ∈ B, ∃ e ∈ E_A, F = insert b e := by
        intro F
        rw [hLkMem]
        constructor
        · rintro ⟨hu_not, hIns⟩
          obtain ⟨u₁, u₂, u₃, u₄, hEqQ, hc1, hc2, hc3, hu4_map, h12, h23, h34⟩ :=
            (hChainChar (insert u F)).mp hIns
          have hc4 : (sdSimplexDef K₀ u₄).card = 4 := hCard4_map (sdSimplexDef K₀ u₄) hu4_map
          have hu_in : u ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := by rw [← hEqQ]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
          have hu_eq : u = u₃ := by
            rcases hu_in with rfl | rfl | rfl | rfl <;> omega
          subst hu_eq
          have hne13 : u₁ ≠ u := fun h => by subst h; omega
          have hne23 : u₂ ≠ u := fun h => by subst h; omega
          have hne43 : u₄ ≠ u := fun h => by subst h; omega
          have hF_eq : F = insert u₄ {u₁, u₂} := by
            have hEr : F = (insert u F).erase u := (Finset.erase_insert hu_not).symm
            rw [hEr, hEqQ]
            ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hzu, rfl | rfl | rfl | rfl⟩
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact absurd rfl hzu
              · exact Or.inl rfl
            · rintro (rfl | rfl | rfl)
              · exact ⟨hne43, Or.inr (Or.inr (Or.inr rfl))⟩
              · exact ⟨hne13, Or.inl rfl⟩
              · exact ⟨hne23, Or.inr (Or.inl rfl)⟩
          have hb_B : u₄ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hTs_map_eq, List.mem_filter]
            exact ⟨hu4_map, decide_eq_true h34⟩⟩
          exact ⟨u₄, hb_B, {u₁, u₂}, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, u₁, u₂, rfl, hc1, hc2, h12, h23⟩, hF_eq⟩
        · rintro ⟨b, hb, e, he, rfl⟩
          obtain ⟨w₁, w₂, rfl, hc1, hc2, h12, h2s⟩ := (Finset.mem_filter.mp he).2
          have hcb : (Φ b).card = 4 := hCardB4 b hb
          have hb_mem := (Finset.mem_filter.mp hb).2
          rw [hTs_map_eq, List.mem_filter] at hb_mem
          have hs_sub_b : s ⊆ Φ b := of_decide_eq_true hb_mem.2
          have hu_not : u ∉ insert b ({w₁, w₂} : Finset (Fin K₁.n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl | rfl) <;> (dsimp only [Φ] at hcb hc1 hc2; omega)
          refine ⟨hu_not, ?_⟩
          rw [hChainChar]
          refine ⟨w₁, w₂, u, b, ?_, hc1, hc2, hs3, hb_mem.1, h12, h2s, hs_sub_b⟩
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | rfl) <;> simp
      have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; rcases hTs_12 with h | h <;> omega)
      have hEA_ne : E_A.Nonempty := Finset.card_pos.mp (by rw [hEA_card]; omega)
      obtain ⟨hConn, hEuler⟩ := hJ1 B V_A E_A lkTris hDisjBVA hB_ne hEA_ne hEA_props hVA_inc
        hLkNodup hLkJoin
      refine ⟨hConn, ?_, ?_⟩
      · intro hBdry1
        have hLen1 : T_s.length = 1 := hBdry3_iff.mp hBdry1
        rw [hEuler, hB_card, hVA_card, hEA_card, hLen1]
        norm_num
      · intro hNotBdry1
        have hNot1 : T_s.length ≠ 1 := fun h => hNotBdry1 (hBdry3_iff.mpr h)
        have hLen2 : T_s.length = 2 := hTs_12.resolve_left hNot1
        rw [hEuler, hB_card, hVA_card, hEA_card, hLen2]
        norm_num

  · 
    obtain ⟨_, _, hJ3⟩ := hTool
    rcases hRank with hs1 | hs4
    · obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hs1
      let lkTris₀ := (K₀.tets.filter (fun t => decide (v₀ ∈ tetFinset t))).map
        (fun t => tetFinset t \ {v₀})
      obtain ⟨hConn₀, hEulerBdry₀, hEulerInt₀⟩ := hVertLk₀ v₀
      let tog : Finset (Fin K₀.n) → Finset (Fin K₀.n) :=
        fun A => if v₀ ∈ A then A.erase v₀ else insert v₀ A
      let Φ₁ : Fin K₁.n → Finset (Fin K₀.n) := fun w => tog (Φ w)
      have hTogInv : Function.Involutive tog := by
        intro A; dsimp only [tog]
        by_cases h : v₀ ∈ A
        · have hn : v₀ ∉ A.erase v₀ := Finset.notMem_erase v₀ A
          simp only [h, ↓reduceIte, hn, Finset.insert_erase h]
        · have hm : v₀ ∈ insert v₀ A := Finset.mem_insert_self v₀ A
          simp only [h, ↓reduceIte, hm, Finset.erase_insert h]
      have hΦ₁_inj : Function.Injective Φ₁ := hTogInv.injective.comp hΦ_inj
      have hNotV0_tog : ∀ A : Finset (Fin K₀.n), v₀ ∉ tog A ↔ v₀ ∈ A := by
        intro A; dsimp only [tog]
        by_cases h : v₀ ∈ A <;> simp [h]
      have hTris₀_ne : lkTris₀ ≠ [] := by
        obtain ⟨t₀, ht₀, hv₀_t₀⟩ := hVertCov₀ v₀
        have ht₀_f : t₀ ∈ K₀.tets.filter (fun t => decide (v₀ ∈ tetFinset t)) :=
          List.mem_filter.mpr ⟨ht₀, decide_eq_true hv₀_t₀⟩
        exact List.ne_nil_of_mem (List.mem_map_of_mem ht₀_f)
      have hTris₀_spec : lkTris₀.Nodup ∧
          ∀ f' : Finset (Fin K₀.n), f' ∈ lkTris₀ ↔
            (v₀ ∉ f' ∧ insert v₀ f' ∈ K₀.tets.map tetFinset) := by
        have hEqList : lkTris₀ =
            ((K₀.tets.map tetFinset).filter (fun S => decide (v₀ ∈ S))).map (fun S => S \ {v₀}) := by
          dsimp only [lkTris₀]; rw [List.filter_map, List.map_map]; rfl
        rw [hEqList]
        refine ⟨?_, ?_⟩
        · refine (hNodup₀.filter _).map_on ?_
          intro S₁ hS₁ S₂ hS₂ hEq
          have hv₁ : v₀ ∈ S₁ := of_decide_eq_true (List.mem_filter.mp hS₁).2
          have hv₂ : v₀ ∈ S₂ := of_decide_eq_true (List.mem_filter.mp hS₂).2
          calc S₁ = insert v₀ (S₁ \ {v₀}) := (Finset.insert_sdiff_self_of_mem hv₁).symm
            _ = insert v₀ (S₂ \ {v₀}) := by rw [hEq]
            _ = S₂ := Finset.insert_sdiff_self_of_mem hv₂
        · intro f'
          rw [List.mem_map]
          constructor
          · rintro ⟨S, hS, rfl⟩
            rw [List.mem_filter] at hS
            have hv : v₀ ∈ S := of_decide_eq_true hS.2
            refine ⟨by simp, ?_⟩
            rw [Finset.insert_sdiff_self_of_mem hv]
            exact hS.1
          · rintro ⟨hv_not, hIns⟩
            refine ⟨insert v₀ f',
              List.mem_filter.mpr ⟨hIns, decide_eq_true (Finset.mem_insert_self v₀ f')⟩, ?_⟩
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hv_not]
      obtain ⟨hTris₀_nodup, hTris₀_mem⟩ := hTris₀_spec
      have hTris₀_card3 : ∀ f' ∈ lkTris₀, f'.card = 3 := by
        intro f' hf'
        obtain ⟨hv_not, hIns⟩ := (hTris₀_mem f').mp hf'
        have hc4 : (insert v₀ f').card = 4 := hCard4_map _ hIns
        rw [Finset.card_insert_of_notMem hv_not] at hc4
        omega
      have hLift₁ : ∀ f' ∈ lkTris₀, ∀ d : Finset (Fin K₀.n),
          d.Nonempty → d ⊆ f' → ∃ w : Fin K₁.n, Φ₁ w = d := by
        intro f' hf' d hd_ne hd_sub
        obtain ⟨hv_not_f, hIns⟩ := (hTris₀_mem f').mp hf'
        rcases List.mem_map.mp hIns with ⟨t, ht, hTet⟩
        have hv_not_d : v₀ ∉ d := fun h => hv_not_f (hd_sub h)
        have hsub_t : insert v₀ d ⊆ tetFinset t :=
          hTet ▸ Finset.insert_subset_insert v₀ hd_sub
        obtain ⟨w, hw⟩ := hΦ_surj (insert v₀ d) (Finset.insert_nonempty _ _) ⟨t, ht, hsub_t⟩
        have hw' : Φ w = insert v₀ d := hw
        refine ⟨w, ?_⟩
        dsimp only [Φ₁, tog]
        simp only [hw', Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert hv_not_d]
      have hSdTris₁ : ∀ F : Finset (Fin K₁.n),
          F ∈ lkTris ↔
            ∃ w₁ w₂ w₃ : Fin K₁.n, F = {w₁, w₂, w₃} ∧
              (Φ₁ w₁).card = 1 ∧ (Φ₁ w₂).card = 2 ∧ Φ₁ w₃ ∈ lkTris₀ ∧
              Φ₁ w₁ ⊆ Φ₁ w₂ ∧ Φ₁ w₂ ⊆ Φ₁ w₃ := by
        intro F
        rw [hLkMem]
        constructor
        · rintro ⟨hu_not, hIns⟩
          obtain ⟨u₁, u₂, u₃, u₄, hEqQ, hc1, hc2, hc3, hu4_map, h12, h23, h34⟩ :=
            (hChainChar (insert u F)).mp hIns
          have hc4 : (sdSimplexDef K₀ u₄).card = 4 := hCard4_map (sdSimplexDef K₀ u₄) hu4_map
          have hu_in : u ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := by rw [← hEqQ]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
          have hu_eq : u = u₁ := by
            rcases hu_in with rfl | rfl | rfl | rfl <;> omega
          subst hu_eq
          have hne21 : u₂ ≠ u := fun h => by subst h; omega
          have hne31 : u₃ ≠ u := fun h => by subst h; omega
          have hne41 : u₄ ≠ u := fun h => by subst h; omega
          have hF_eq : F = {u₂, u₃, u₄} := by
            have hEr : F = (insert u F).erase u := (Finset.erase_insert hu_not).symm
            rw [hEr, hEqQ, Finset.erase_insert (by simp [hne21.symm, hne31.symm, hne41.symm])]
          have hv0_in_u : v₀ ∈ Φ u := by change v₀ ∈ sdSimplexDef K₀ u; rw [hv₀]; simp
          have hv0_2 : v₀ ∈ Φ u₂ := h12 hv0_in_u
          have hv0_3 : v₀ ∈ Φ u₃ := h23 hv0_2
          have hv0_4 : v₀ ∈ Φ u₄ := h34 hv0_3
          have hΦ₁_2 : Φ₁ u₂ = (Φ u₂).erase v₀ := by dsimp only [Φ₁, tog]; simp only [hv0_2, ↓reduceIte]
          have hΦ₁_3 : Φ₁ u₃ = (Φ u₃).erase v₀ := by dsimp only [Φ₁, tog]; simp only [hv0_3, ↓reduceIte]
          have hΦ₁_4 : Φ₁ u₄ = (Φ u₄).erase v₀ := by dsimp only [Φ₁, tog]; simp only [hv0_4, ↓reduceIte]
          refine ⟨u₂, u₃, u₄, hF_eq, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hΦ₁_2, Finset.card_erase_of_mem hv0_2, hc2]
          · rw [hΦ₁_3, Finset.card_erase_of_mem hv0_3, hc3]
          · rw [hTris₀_mem, hΦ₁_4]
            exact ⟨Finset.notMem_erase v₀ _, by rw [Finset.insert_erase hv0_4]; exact hu4_map⟩
          · rw [hΦ₁_2, hΦ₁_3]; exact Finset.erase_subset_erase v₀ h23
          · rw [hΦ₁_3, hΦ₁_4]; exact Finset.erase_subset_erase v₀ h34
        · rintro ⟨w₁, w₂, w₃, rfl, hc1, hc2, hw3_lk0, h12, h23⟩
          obtain ⟨hv_not3, hIns3⟩ := (hTris₀_mem (Φ₁ w₃)).mp hw3_lk0
          have hv_not2 : v₀ ∉ Φ₁ w₂ := fun h => hv_not3 (h23 h)
          have hv_not1 : v₀ ∉ Φ₁ w₁ := fun h => hv_not2 (h12 h)
          have hv_in1 : v₀ ∈ Φ w₁ := (hNotV0_tog (Φ w₁)).mp hv_not1
          have hv_in2 : v₀ ∈ Φ w₂ := (hNotV0_tog (Φ w₂)).mp hv_not2
          have hv_in3 : v₀ ∈ Φ w₃ := (hNotV0_tog (Φ w₃)).mp hv_not3
          have hΦw1 : Φ w₁ = insert v₀ (Φ₁ w₁) := by
            dsimp only [Φ₁, tog] at *; simp only [hv_in1, ↓reduceIte, Finset.insert_erase hv_in1]
          have hΦw2 : Φ w₂ = insert v₀ (Φ₁ w₂) := by
            dsimp only [Φ₁, tog] at *; simp only [hv_in2, ↓reduceIte, Finset.insert_erase hv_in2]
          have hΦw3 : Φ w₃ = insert v₀ (Φ₁ w₃) := by
            dsimp only [Φ₁, tog] at *; simp only [hv_in3, ↓reduceIte, Finset.insert_erase hv_in3]
          have hcw1 : (Φ w₁).card = 2 := by rw [hΦw1, Finset.card_insert_of_notMem hv_not1, hc1]
          have hcw2 : (Φ w₂).card = 3 := by rw [hΦw2, Finset.card_insert_of_notMem hv_not2, hc2]
          have hcw3 : (Φ w₃).card = 4 := by rw [hΦw3]; exact hCard4_map _ hIns3
          have hu_not : u ∉ ({w₁, w₂, w₃} : Finset (Fin K₁.n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl | rfl) <;> (dsimp only [Φ] at hcw1 hcw2 hcw3; omega)
          refine ⟨hu_not, ?_⟩
          rw [hChainChar]
          refine ⟨u, w₁, w₂, w₃, rfl, hs1, hcw1, hcw2,
            by change Φ w₃ ∈ _; rw [hΦw3]; exact hIns3, ?_, ?_, ?_⟩
          · change sdSimplexDef K₀ u ⊆ Φ w₁
            rw [hv₀, hΦw1]
            exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v₀ _)
          · change Φ w₁ ⊆ Φ w₂; rw [hΦw1, hΦw2]; exact Finset.insert_subset_insert v₀ h12
          · change Φ w₂ ⊆ Φ w₃; rw [hΦw2, hΦw3]; exact Finset.insert_subset_insert v₀ h23
      obtain ⟨hConnLift, hEulerEq⟩ := hJ3 Φ₁ lkTris₀ lkTris hΦ₁_inj hTris₀_ne hTris₀_nodup
        hTris₀_card3 hLift₁ hLkNodup hSdTris₁
      have hBdry1_iff : (∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F) ↔
          (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v₀ ∈ f) := by
        rw [hBdryIff u, hv₀]
        simp only [Finset.singleton_subset_iff]
      refine ⟨hConnLift hConn₀, ?_, ?_⟩
      · intro hBdry1
        rw [hEulerEq]
        exact hEulerBdry₀ (hBdry1_iff.mp hBdry1)
      · intro hNotBdry1
        rw [hEulerEq]
        exact hEulerInt₀ (fun h => hNotBdry1 (hBdry1_iff.mpr h))

    · have hs4' : s.card = 4 := hs4
      have hNotBdry4 : ¬ ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F := by
        intro hBdry
        obtain ⟨f, ⟨hf_card, _⟩, hsf⟩ := (hBdryIff u).mp hBdry
        have hle : (sdSimplexDef K₀ u).card ≤ f.card := Finset.card_le_card hsf
        omega
      obtain ⟨t₀, ht₀, hs_sub₀⟩ := hs_simp.2
      have hs_eq_tet : s = tetFinset t₀ :=
        Finset.eq_of_subset_of_card_le hs_sub₀ (by rw [hCard4 t₀ ht₀, hs4])
      have hs_map : s ∈ K₀.tets.map tetFinset := by
        rw [hs_eq_tet]; exact List.mem_map_of_mem ht₀
      let tris₀ : List (Finset (Fin K₀.n)) := (s.powersetCard 3).toList
      have hTris₀_nodup : tris₀.Nodup := Finset.nodup_toList _
      have hTris₀_len : tris₀.length = 4 := by
        dsimp only [tris₀]
        rw [Finset.length_toList, Finset.card_powersetCard, hs4]
        decide
      have hTris₀_ne : tris₀ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hTris₀_mem : ∀ f' : Finset (Fin K₀.n), f' ∈ tris₀ ↔ (f' ⊆ s ∧ f'.card = 3) := by
        intro f'
        dsimp only [tris₀]
        rw [Finset.mem_toList, Finset.mem_powersetCard]
      have hTris₀_card3 : ∀ f' ∈ tris₀, f'.card = 3 :=
        fun f' hf' => ((hTris₀_mem f').mp hf').2
      have hLift₄ : ∀ f' ∈ tris₀, ∀ d : Finset (Fin K₀.n),
          d.Nonempty → d ⊆ f' → ∃ w : Fin K₁.n, Φ w = d := by
        intro f' hf' d hd_ne hd_sub
        have hf'_sub : f' ⊆ s := ((hTris₀_mem f').mp hf').1
        exact hΦ_surj d hd_ne ⟨t₀, ht₀, (hd_sub.trans hf'_sub).trans hs_sub₀⟩
      have hSdTris₄ : ∀ F : Finset (Fin K₁.n),
          F ∈ lkTris ↔
            ∃ w₁ w₂ w₃ : Fin K₁.n, F = {w₁, w₂, w₃} ∧
              (Φ w₁).card = 1 ∧ (Φ w₂).card = 2 ∧ Φ w₃ ∈ tris₀ ∧
              Φ w₁ ⊆ Φ w₂ ∧ Φ w₂ ⊆ Φ w₃ := by
        intro F
        rw [hLkMem]
        constructor
        · rintro ⟨hu_not, hIns⟩
          obtain ⟨u₁, u₂, u₃, u₄, hEqQ, hc1, hc2, hc3, _, h12, h23, h34⟩ :=
            (hChainChar (insert u F)).mp hIns
          have hu_in : u ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) := by rw [← hEqQ]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
          have hu_eq : u = u₄ := by
            rcases hu_in with rfl | rfl | rfl | rfl <;> omega
          subst hu_eq
          have hne14 : u₁ ≠ u := fun h => by subst h; omega
          have hne24 : u₂ ≠ u := fun h => by subst h; omega
          have hne34 : u₃ ≠ u := fun h => by subst h; omega
          have hF_eq : F = {u₁, u₂, u₃} := by
            have hEr : F = (insert u F).erase u := (Finset.erase_insert hu_not).symm
            rw [hEr, hEqQ]
            ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hzu, rfl | rfl | rfl | rfl⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact absurd rfl hzu
            · rintro (rfl | rfl | rfl)
              · exact ⟨hne14, Or.inl rfl⟩
              · exact ⟨hne24, Or.inr (Or.inl rfl)⟩
              · exact ⟨hne34, Or.inr (Or.inr (Or.inl rfl))⟩
          exact ⟨u₁, u₂, u₃, hF_eq, hc1, hc2, (hTris₀_mem (Φ u₃)).mpr ⟨h34, hc3⟩, h12, h23⟩
        · rintro ⟨w₁, w₂, w₃, rfl, hc1, hc2, hw3_mem, h12, h23⟩
          obtain ⟨h34, hc3⟩ := (hTris₀_mem (Φ w₃)).mp hw3_mem
          have hu_not : u ∉ ({w₁, w₂, w₃} : Finset (Fin K₁.n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl | rfl) <;> (dsimp only [Φ] at hc1 hc2 hc3; omega)
          refine ⟨hu_not, ?_⟩
          rw [hChainChar]
          refine ⟨w₁, w₂, w₃, u, ?_, hc1, hc2, hc3, hs_map, h12, h23, h34⟩
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hPairInTri : ∀ {d : Finset (Fin K₀.n)}, d ⊆ s → d.card ≤ 2 →
          ∃ f' ∈ tris₀, d ⊆ f' := by
        intro d hd_sub hd_le2
        have hDiffPos : 0 < (s \ d).card := by
          rw [Finset.card_sdiff_of_subset hd_sub, hs4]
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hDiffPos
        obtain ⟨hz_s, hz_not_d⟩ := Finset.mem_sdiff.mp hz
        refine ⟨s.erase z, (hTris₀_mem _).mpr ⟨Finset.erase_subset z s, ?_⟩, ?_⟩
        · rw [Finset.card_erase_of_mem hz_s, hs4]
        · intro x hx
          exact Finset.mem_erase.mpr ⟨fun hxz => hz_not_d (hxz ▸ hx), hd_sub hx⟩
      let edgesSet₀ := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
        (fun e' => e'.card = 2 ∧ ∃ f ∈ tris₀, e' ⊆ f)
      let verts₀ := Finset.univ.filter (fun y : Fin K₀.n => ∃ f ∈ tris₀, y ∈ f)
      have hVerts₀_eq : verts₀ = s := by
        ext y
        simp only [verts₀, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨f', hf', hyf⟩
          exact ((hTris₀_mem f').mp hf').1 hyf
        · intro hys
          obtain ⟨f', hf', hsub⟩ := hPairInTri (Finset.singleton_subset_iff.mpr hys)
            (by rw [Finset.card_singleton]; omega)
          exact ⟨f', hf', hsub (Finset.mem_singleton_self y)⟩
      have hEdges₀_eq : edgesSet₀ = s.powersetCard 2 := by
        ext e'
        simp only [edgesSet₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hc2, f', hf', he'f⟩
          exact ⟨he'f.trans ((hTris₀_mem f').mp hf').1, hc2⟩
        · rintro ⟨he's, hc2⟩
          obtain ⟨f', hf', he'f⟩ := hPairInTri he's (by omega)
          exact ⟨hc2, f', hf', he'f⟩
      have hEdges₀_card : edgesSet₀.card = 6 := by
        rw [hEdges₀_eq, Finset.card_powersetCard, hs4]
        decide
      have hConn₀ : IsSimpleGraphConn verts₀ tris₀ := by
        refine ⟨by rw [hVerts₀_eq]; exact Finset.card_pos.mp (by omega), ?_⟩
        intro x hx y hy
        rw [hVerts₀_eq] at hx hy
        have hxy_sub : ({x, y} : Finset (Fin K₀.n)) ⊆ s := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hxy_le2 : ({x, y} : Finset (Fin K₀.n)).card ≤ 2 :=
          le_trans (Finset.card_insert_le x {y}) (by rw [Finset.card_singleton])
        obtain ⟨f', hf', hsub⟩ := hPairInTri hxy_sub hxy_le2
        exact Relation.ReflTransGen.single
          ⟨f', hf', hsub (by simp), hsub (by simp)⟩
      obtain ⟨hConnLift, hEulerEq⟩ := hJ3 Φ tris₀ lkTris hΦ_inj hTris₀_ne hTris₀_nodup
        hTris₀_card3 hLift₄ hLkNodup hSdTris₄
      refine ⟨hConnLift hConn₀, ?_, ?_⟩
      · intro hBdry1; exact absurd hBdry1 hNotBdry4
      · intro _
        rw [hEulerEq]
        change (verts₀.card : ℤ) - (edgesSet₀.card : ℤ) + (tris₀.length : ℤ) = 2
        rw [hVerts₀_eq, hs4, hEdges₀_card, hTris₀_len]
        norm_num


theorem barycentric_subdivision_refinement : ∀ (M : Set R3) (K₀ : CombMan3),
      IsValidCombMan3 M K₀ →
      ∃ (K₁ : CombMan3)
        (sdSimplex : Fin K₁.n → Finset (Fin K₀.n))
        (ι_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ))
        (Ψ_sd : (Fin K₀.n → ℝ) → (Fin K₁.n → ℝ)),
        IsCarrierManifoldRefinement M K₀ K₁ ι_sd Ψ_sd ∧
        IsBarycentricFlagSubdiv K₀ K₁ sdSimplex ι_sd :=
by
  intro M K₀ hValid₀
  let K₁ : CombMan3 := sdCombMan K₀
  let sdSimplex : Fin K₁.n → Finset (Fin K₀.n) := sdSimplexDef K₀
  let ι_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ) := sdInclusion K₀
  let Ψ_sd : (Fin K₀.n → ℝ) → (Fin K₁.n → ℝ) := sdPsi K₀
  obtain ⟨hTets_ne, hTets_nodup, hVert_cov, hDet_pos, hFlag⟩ :=
    sd_order_complex_flag_and_orientation M K₀ hValid₀
  obtain ⟨hCont_Ψ, hMaps_ι, hMaps_Ψ, hLeft, hRight, hGeom, hSimp_sub, hStar⟩ :=
    sd_tiefree_carrier_bijection M K₀ hValid₀
  obtain ⟨hFace_deg, hBdry_iff, hEdge_lk⟩ :=
    sd_face_degrees_bdry_and_edge_links M K₀ hValid₀
  have hVert_lk := sd_vertex_link_conn_and_euler M K₀ hValid₀
  obtain ⟨_, _, _, _, hInj_star₀, _, _, _, hPreconn₀, hMaps_geom₀, _⟩ := hValid₀
  have hStarSubCarrier : ∀ u : Fin K₁.n, K₁.closedStar u ⊆ K₁.carrier := by
    rintro u w ⟨q, hq, _, hw⟩
    exact ⟨q, hq, hw⟩
  have hInj_star₁ : ∀ u : Fin K₁.n, Set.InjOn K₁.geomMap (K₁.closedStar u) := by
    intro u w₁ hw₁ w₂ hw₂ hEq
    obtain ⟨v₀, hStar_u⟩ := hStar u
    have hGeomEq : K₀.geomMap (ι_sd w₁) = K₀.geomMap (ι_sd w₂) := by
      rw [hGeom w₁, hGeom w₂, hEq]
    have hIotaEq : ι_sd w₁ = ι_sd w₂ :=
      hInj_star₀ v₀ (hStar_u hw₁) (hStar_u hw₂) hGeomEq
    calc w₁ = Ψ_sd (ι_sd w₁) := (hLeft w₁ (hStarSubCarrier u hw₁)).symm
      _ = Ψ_sd (ι_sd w₂) := by rw [hIotaEq]
      _ = w₂ := hLeft w₂ (hStarSubCarrier u hw₂)
  have hCarrierEq : K₁.carrier = Ψ_sd '' K₀.carrier := by
    refine Set.Subset.antisymm ?_ ?_
    · intro w hw
      exact ⟨ι_sd w, hMaps_ι hw, hLeft w hw⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hMaps_Ψ hz
  have hPreconn₁ : IsPreconnected K₁.carrier := by
    rw [hCarrierEq]
    exact hPreconn₀.image Ψ_sd hCont_Ψ.continuousOn
  have hMaps_geom₁ : Set.MapsTo K₁.geomMap K₁.carrier M := by
    intro w hw
    rw [← hGeom w]
    exact hMaps_geom₀ (hMaps_ι hw)
  have hOldBdry₁ : ∀ f ∈ K₁.oldBdry,
      K₁.isBdryFace f ∧ K₁.geomMap '' (simplexCarrier K₁.n f) ⊆ M \ interior M := by
    rintro _ ⟨⟩
  have hValid₁ : IsValidCombMan3 M K₁ :=
    ⟨hTets_ne, hTets_nodup, hVert_cov, hDet_pos, hInj_star₁,
     hFace_deg, hEdge_lk, hVert_lk, hPreconn₁, hMaps_geom₁, hOldBdry₁⟩
  have hRef : IsCarrierManifoldRefinement M K₀ K₁ ι_sd Ψ_sd :=
    ⟨hValid₁, hMaps_ι, hMaps_Ψ, hLeft, hRight, hGeom, hSimp_sub, hBdry_iff⟩
  exact ⟨K₁, sdSimplex, ι_sd, Ψ_sd, hRef, hFlag⟩


theorem disk_planes_cut_simplex_characterization : ∀ (M : Set R3) (K : CombMan3),
      IsValidCombMan3 M K →
      ∀ (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (g : ℝ × ℝ → (Fin K.n → ℝ)),
        IsSquareTri2 tris →
        Set.InjOn g (closedSquare2 1) →
        Set.MapsTo g (closedSquare2 1) K.carrier →
        (∀ T ∈ tris,
          (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn g A (triHull2D T)) ∧
          (∃ t ∈ K.tets, g '' (triHull2D T) ⊆ simplexCarrier K.n (tetFinset t))) →
        ∃ diskPlanes : List (Fin K.n → ℝ),
          ∀ (M_grid : ℕ), 1 ≤ M_grid →
          ∀ (K_cut : CombMan3)
            (ι_cut : (Fin K_cut.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
            (Ψ_cut : (Fin K.n → ℝ) → (Fin K_cut.n → ℝ)),
            IsCarrierManifoldRefinement M K K_cut ι_cut Ψ_cut →
            IsSignDefiniteOnPlanes K K_cut ι_cut (diskPlanes ++ gridPlanes K.n M_grid) →
            (∀ t_cut ∈ K_cut.tets,
              ∀ w ∈ simplexCarrier K_cut.n (tetFinset t_cut),
              ∀ T ∈ tris,
                ι_cut w ∈ g '' (triHull2D T) →
                ∀ x ∈ tetFinset t_cut, 0 < w x →
                  ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T)) ∧
            (∀ s : Finset (Fin K_cut.n),
              ∀ T ∈ tris,
                (∀ x ∈ s, ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T)) →
                ι_cut '' (simplexCarrier K_cut.n s) ⊆ g '' (triHull2D T)) ∧
            (∀ t_cut ∈ K_cut.tets,
              ∀ w₁ ∈ simplexCarrier K_cut.n (tetFinset t_cut),
              ∀ w₂ ∈ simplexCarrier K_cut.n (tetFinset t_cut),
              ∀ i : Fin K.n,
                |ι_cut w₁ i - ι_cut w₂ i| ≤ 1 / (M_grid : ℝ)) :=
by
  classical
  intro M K hValid tris g hTri hInj_g _hMaps_g hAff_g
  have hInjStar : ∀ v : Fin K.n, Set.InjOn K.geomMap (K.closedStar v) := hValid.2.2.2.2.1
  let dot3 : R3 → R3 → ℝ := fun u v => u 0 * v 0 + u 1 * v 1 + u 2 * v 2
  let dot3Lin : R3 → (R3 →ₗ[ℝ] ℝ) := fun n_vec =>
    { toFun := fun y => dot3 n_vec y
      map_add' := fun x y => by
        dsimp only [dot3]
        simp only [PiLp.add_apply]
        ring
      map_smul' := fun r x => by
        dsimp only [dot3, RingHom.id_apply]
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring }
  let geomLin : (Fin K.n → ℝ) →ₗ[ℝ] R3 :=
    { toFun := K.geomMap
      map_add' := fun x y => by
        simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, Finset.smul_sum] }
  let mkPlane : R3 → ℝ → (Fin K.n → ℝ) := fun n_vec c i => dot3 n_vec (K.pos i) - c
  let triPlanes : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → List (Fin K.n → ℝ) := fun T =>
    let Y₀ := K.geomMap (g T.1)
    let Y₁ := K.geomMap (g T.2.1)
    let Y₂ := K.geomMap (g T.2.2)
    let N := crossR3 (Y₁ - Y₀) (Y₂ - Y₀)
    let n₁ := crossR3 N (Y₁ - Y₀)
    let n₂ := crossR3 N (Y₂ - Y₁)
    let n₃ := crossR3 N (Y₀ - Y₂)
    [mkPlane N (dot3 N Y₀),
     mkPlane n₁ (dot3 n₁ Y₀),
     mkPlane n₂ (dot3 n₂ Y₁),
     mkPlane n₃ (dot3 n₃ Y₂)]
  let diskPlanes : List (Fin K.n → ℝ) := tris.flatMap triPlanes
  refine ⟨diskPlanes, ?_⟩

  have hEvalPlane : ∀ (n_vec : R3) (c : ℝ) (z : Fin K.n → ℝ),
      ∑ i : Fin K.n, z i = 1 →
      ∑ i : Fin K.n, (mkPlane n_vec c i) * z i = dot3 n_vec (K.geomMap z) - c := by
    intro n_vec c z hz1
    have hlin : dot3 n_vec (K.geomMap z) = ∑ i : Fin K.n, z i * dot3 n_vec (K.pos i) := by
      change dot3Lin n_vec (∑ i : Fin K.n, (z i) • K.pos i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      rfl
    calc ∑ i : Fin K.n, (mkPlane n_vec c i) * z i
        = ∑ i : Fin K.n, (dot3 n_vec (K.pos i) * z i - c * z i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [mkPlane]
            ring
      _ = (∑ i : Fin K.n, z i * dot3 n_vec (K.pos i)) - c * (∑ i : Fin K.n, z i) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = dot3 n_vec (K.geomMap z) - c := by
            rw [← hlin, hz1, mul_one]

  have hAff3 : ∀ (F : (ℝ × ℝ) →ᵃ[ℝ] R3) (q₀ q₁ q₂ : ℝ × ℝ) (α β γ : ℝ),
      α + β + γ = 1 →
      F (α • q₀ + β • q₁ + γ • q₂) = α • F q₀ + β • F q₁ + γ • F q₂ := by
    intro F q₀ q₁ q₂ α β γ hsum
    let p := α • q₀ + β • q₁ + γ • q₂
    have hα_eq : α = 1 - β - γ := by linarith
    have hp_sub : p -ᵥ q₀ = β • (q₁ -ᵥ q₀) + γ • (q₂ -ᵥ q₀) := by
      change p - q₀ = β • (q₁ - q₀) + γ • (q₂ - q₀)
      ext <;> dsimp [p] <;> rw [hα_eq] <;> ring
    have hF_vsub : F p - F q₀ = β • (F q₁ - F q₀) + γ • (F q₂ - F q₀) := by
      change F p -ᵥ F q₀ = β • (F q₁ -ᵥ F q₀) + γ • (F q₂ -ᵥ F q₀)
      rw [← AffineMap.linear_apply_vsub, hp_sub, map_add, map_smul, map_smul,
        AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub]
    ext k
    change (F p) k = α * (F q₀) k + β * (F q₁) k + γ * (F q₂) k
    have hk := congr_arg (fun v : R3 => v k) hF_vsub
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk
    linear_combination hk - (F q₀) k * hα_eq

  have hDotAff2 : ∀ (n_vec U₁ U₂ : R3) (c a b : ℝ),
      a + b = 1 →
      dot3 n_vec (a • U₁ + b • U₂) - c =
        a * (dot3 n_vec U₁ - c) + b * (dot3 n_vec U₂ - c) := by
    intro n_vec U₁ U₂ c a b hab
    have ha : a = 1 - b := by linarith
    dsimp only [dot3]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [ha]
    ring

  have hLagrange : ∀ d₁ d₂ : R3,
      dot3 (crossR3 d₁ d₂) (crossR3 d₁ d₂) =
        dot3 d₁ d₁ * dot3 d₂ d₂ - (dot3 d₁ d₂) ^ 2 := by
    intro d₁ d₂
    dsimp only [dot3, crossR3, BraidClosure.mkR3]
    dsimp
    ring

  have hVertIdentities : ∀ Y₀ Y₁ Y₂ : R3,
      let N := crossR3 (Y₁ - Y₀) (Y₂ - Y₀)
      let D_N := dot3 N N
      let n₁ := crossR3 N (Y₁ - Y₀)
      let n₂ := crossR3 N (Y₂ - Y₁)
      let n₃ := crossR3 N (Y₀ - Y₂)
      (dot3 N Y₀ - dot3 N Y₀ = 0 ∧
       dot3 n₁ Y₀ - dot3 n₁ Y₀ = 0 ∧
       dot3 n₂ Y₀ - dot3 n₂ Y₁ = D_N ∧
       dot3 n₃ Y₀ - dot3 n₃ Y₂ = 0) ∧
      (dot3 N Y₁ - dot3 N Y₀ = 0 ∧
       dot3 n₁ Y₁ - dot3 n₁ Y₀ = 0 ∧
       dot3 n₂ Y₁ - dot3 n₂ Y₁ = 0 ∧
       dot3 n₃ Y₁ - dot3 n₃ Y₂ = D_N) ∧
      (dot3 N Y₂ - dot3 N Y₀ = 0 ∧
       dot3 n₁ Y₂ - dot3 n₁ Y₀ = D_N ∧
       dot3 n₂ Y₂ - dot3 n₂ Y₁ = 0 ∧
       dot3 n₃ Y₂ - dot3 n₃ Y₂ = 0) := by
    intro Y₀ Y₁ Y₂ N D_N n₁ n₂ n₃
    refine ⟨⟨sub_self _, sub_self _, ?_, ?_⟩,
            ⟨?_, ?_, sub_self _, ?_⟩,
            ⟨?_, ?_, ?_, sub_self _⟩⟩ <;>
      · dsimp only [D_N, n₁, n₂, n₃, N, dot3, crossR3, BraidClosure.mkR3]
        simp only [PiLp.sub_apply]
        dsimp
        ring

  have hCramerIdentities : ∀ Y₀ Y₁ Y₂ Y : R3,
      let N := crossR3 (Y₁ - Y₀) (Y₂ - Y₀)
      let D_N := dot3 N N
      let n₁ := crossR3 N (Y₁ - Y₀)
      let n₂ := crossR3 N (Y₂ - Y₁)
      let n₃ := crossR3 N (Y₀ - Y₂)
      let L₀ := dot3 N Y - dot3 N Y₀
      let L₁ := dot3 n₁ Y - dot3 n₁ Y₀
      let L₂ := dot3 n₂ Y - dot3 n₂ Y₁
      let L₃ := dot3 n₃ Y - dot3 n₃ Y₂
      L₂ + L₃ + L₁ = D_N ∧
      L₂ • Y₀ + L₃ • Y₁ + L₁ • Y₂ + L₀ • N = D_N • Y := by
    intro Y₀ Y₁ Y₂ Y N D_N n₁ n₂ n₃ L₀ L₁ L₂ L₃
    refine ⟨?_, ?_⟩
    · dsimp only [L₁, L₂, L₃, D_N, n₁, n₂, n₃, N, dot3, crossR3, BraidClosure.mkR3]
      simp only [PiLp.sub_apply]
      dsimp
      ring
    · ext k
      fin_cases k <;>
        dsimp [L₀, L₁, L₂, L₃, D_N, n₁, n₂, n₃, N, dot3, crossR3, BraidClosure.mkR3] <;>
        ring

  have hMemHull3 : ∀ (p₀ p₁ p₂ : ℝ × ℝ) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • p₀ + β • p₁ + γ • p₂ ∈ triHull2D (p₀, p₁, p₂) := by
    intro p₀ p₁ p₂ α β γ hα hβ hγ hsum
    have hp₀ : p₀ ∈ triHull2D (p₀, p₁, p₂) :=
      subset_convexHull ℝ ({p₀, p₁, p₂} : Set (ℝ × ℝ)) (by simp)
    have hp₁ : p₁ ∈ triHull2D (p₀, p₁, p₂) :=
      subset_convexHull ℝ ({p₀, p₁, p₂} : Set (ℝ × ℝ)) (by simp)
    have hp₂ : p₂ ∈ triHull2D (p₀, p₁, p₂) :=
      subset_convexHull ℝ ({p₀, p₁, p₂} : Set (ℝ × ℝ)) (by simp)
    have hConv : Convex ℝ (triHull2D (p₀, p₁, p₂)) :=
      convex_convexHull ℝ ({p₀, p₁, p₂} : Set (ℝ × ℝ))
    by_cases hβγ : β + γ = 0
    · have hβ0 : β = 0 := by linarith
      have hγ0 : γ = 0 := by linarith
      have hα1 : α = 1 := by linarith
      rw [hα1, hβ0, hγ0]
      simpa using hp₀
    · have hβγ_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hβγ)
      have hq_bc : (β / (β + γ)) • p₁ + (γ / (β + γ)) • p₂ ∈ triHull2D (p₀, p₁, p₂) := by
        refine hConv hp₁ hp₂ (div_nonneg hβ (le_of_lt hβγ_pos))
          (div_nonneg hγ (le_of_lt hβγ_pos)) ?_
        rw [← add_div, div_self hβγ]
      have hcomb : α • p₀ + (β + γ) • ((β / (β + γ)) • p₁ + (γ / (β + γ)) • p₂) ∈
          triHull2D (p₀, p₁, p₂) :=
        hConv hp₀ hq_bc hα (le_of_lt hβγ_pos) (by linarith)
      have hEq : α • p₀ + (β + γ) • ((β / (β + γ)) • p₁ + (γ / (β + γ)) • p₂) =
          α • p₀ + β • p₁ + γ • p₂ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hβγ, mul_div_cancel₀ _ hβγ,
          add_assoc]
      rwa [hEq] at hcomb

  have hTriChar : ∀ T ∈ tris,
      let Y₀ := K.geomMap (g T.1)
      let Y₁ := K.geomMap (g T.2.1)
      let Y₂ := K.geomMap (g T.2.2)
      let N := crossR3 (Y₁ - Y₀) (Y₂ - Y₀)
      let n₁ := crossR3 N (Y₁ - Y₀)
      let n₂ := crossR3 N (Y₂ - Y₁)
      let n₃ := crossR3 N (Y₀ - Y₂)
      (∀ p ∈ triHull2D T,
        dot3 N (K.geomMap (g p)) - dot3 N Y₀ = 0 ∧
        0 ≤ dot3 n₁ (K.geomMap (g p)) - dot3 n₁ Y₀ ∧
        0 ≤ dot3 n₂ (K.geomMap (g p)) - dot3 n₂ Y₁ ∧
        0 ≤ dot3 n₃ (K.geomMap (g p)) - dot3 n₃ Y₂) ∧
      (∀ Y : R3,
        dot3 N Y - dot3 N Y₀ = 0 →
        0 ≤ dot3 n₁ Y - dot3 n₁ Y₀ →
        0 ≤ dot3 n₂ Y - dot3 n₂ Y₁ →
        0 ≤ dot3 n₃ Y - dot3 n₃ Y₂ →
        ∃ p ∈ triHull2D T, K.geomMap (g p) = Y) := by
    intro T hT
    rcases T with ⟨p₀, p₁, p₂⟩
    dsimp only
    let Y₀ := K.geomMap (g p₀)
    let Y₁ := K.geomMap (g p₁)
    let Y₂ := K.geomMap (g p₂)
    let N := crossR3 (Y₁ - Y₀) (Y₂ - Y₀)
    let D_N := dot3 N N
    let n₁ := crossR3 N (Y₁ - Y₀)
    let n₂ := crossR3 N (Y₂ - Y₁)
    let n₃ := crossR3 N (Y₀ - Y₂)
    obtain ⟨⟨A_T, hEq_A⟩, ⟨t_T, ht_T, hSub_tT⟩⟩ := hAff_g (p₀, p₁, p₂) hT
    let F_T : (ℝ × ℝ) →ᵃ[ℝ] R3 := geomLin.toAffineMap.comp A_T
    have hFT_eq : ∀ q ∈ triHull2D (p₀, p₁, p₂), F_T q = K.geomMap (g q) := by
      intro q hq
      change K.geomMap (A_T q) = K.geomMap (g q)
      rw [hEq_A hq]
    have hp₀_mem : p₀ ∈ triHull2D (p₀, p₁, p₂) :=
      subset_convexHull ℝ ({p₀, p₁, p₂} : Set (ℝ × ℝ)) (by simp)
    have hp₁_mem : p₁ ∈ triHull2D (p₀, p₁, p₂) :=
      subset_convexHull ℝ ({p₀, p₁, p₂} : Set (ℝ × ℝ)) (by simp)
    have hp₂_mem : p₂ ∈ triHull2D (p₀, p₁, p₂) :=
      subset_convexHull ℝ ({p₀, p₁, p₂} : Set (ℝ × ℝ)) (by simp)
    have hFT_p₀ : F_T p₀ = Y₀ := hFT_eq p₀ hp₀_mem
    have hFT_p₁ : F_T p₁ = Y₁ := hFT_eq p₁ hp₁_mem
    have hFT_p₂ : F_T p₂ = Y₂ := hFT_eq p₂ hp₂_mem
    have hInj_FT : Set.InjOn F_T (triHull2D (p₀, p₁, p₂)) := by
      intro q₁ hq₁ q₂ hq₂ hFeq
      have hq₁_sq : q₁ ∈ closedSquare2 1 := by
        rw [hTri.2.2]
        exact ⟨(p₀, p₁, p₂), hT, hq₁⟩
      have hq₂_sq : q₂ ∈ closedSquare2 1 := by
        rw [hTri.2.2]
        exact ⟨(p₀, p₁, p₂), hT, hq₂⟩
      have hg₁_star : g q₁ ∈ K.closedStar t_T.1 :=
        ⟨t_T, ht_T, by simp [tetFinset], hSub_tT (Set.mem_image_of_mem g hq₁)⟩
      have hg₂_star : g q₂ ∈ K.closedStar t_T.1 :=
        ⟨t_T, ht_T, by simp [tetFinset], hSub_tT (Set.mem_image_of_mem g hq₂)⟩
      have hgeom_eq : K.geomMap (g q₁) = K.geomMap (g q₂) := by
        rw [← hFT_eq q₁ hq₁, hFeq, hFT_eq q₂ hq₂]
      exact hInj_g hq₁_sq hq₂_sq (hInjStar t_T.1 hg₁_star hg₂_star hgeom_eq)
    have hDN_nonneg : 0 ≤ D_N := by
      dsimp only [D_N, dot3]
      nlinarith
    have hDN_pos : 0 < D_N := by
      by_contra hnot
      have hDN_zero : D_N = 0 := le_antisymm (not_lt.mp hnot) hDN_nonneg
      let d₁ : R3 := Y₁ - Y₀
      let d₂ : R3 := Y₂ - Y₀
      have hLag0 : dot3 d₁ d₁ * dot3 d₂ d₂ - (dot3 d₁ d₂) ^ 2 = 0 := by
        rw [← hLagrange d₁ d₂]
        exact hDN_zero
      by_cases hd₁0 : dot3 d₁ d₁ = 0
      · have hd₁_expand : d₁ 0 * d₁ 0 + d₁ 1 * d₁ 1 + d₁ 2 * d₁ 2 = 0 := hd₁0
        have hd₁_0 : d₁ 0 = 0 := by nlinarith
        have hd₁_1 : d₁ 1 = 0 := by nlinarith
        have hd₁_2 : d₁ 2 = 0 := by nlinarith
        have hY10 : Y₁ = Y₀ := by
          ext k
          fin_cases k
          · change Y₁ 0 = Y₀ 0
            have h := hd₁_0; simp only [d₁, PiLp.sub_apply] at h; linarith
          · change Y₁ 1 = Y₀ 1
            have h := hd₁_1; simp only [d₁, PiLp.sub_apply] at h; linarith
          · change Y₁ 2 = Y₀ 2
            have h := hd₁_2; simp only [d₁, PiLp.sub_apply] at h; linarith
        have hp10 : p₁ = p₀ := by
          apply hInj_FT hp₁_mem hp₀_mem
          rw [hFT_p₁, hFT_p₀, hY10]
        have hdet_pos := hTri.1 (p₀, p₁, p₂) hT
        dsimp only at hdet_pos
        rw [hp10, sub_self] at hdet_pos
        simp [det2D] at hdet_pos
      · have hc₂_nonneg : 0 ≤ dot3 d₁ d₁ := by
          dsimp only [dot3]
          nlinarith
        have hc₂_pos : 0 < dot3 d₁ d₁ := lt_of_le_of_ne hc₂_nonneg (Ne.symm hd₁0)
        let c₂ : ℝ := dot3 d₁ d₁
        let c₁ : ℝ := dot3 d₁ d₂
        let w_col : R3 := c₂ • d₂ - c₁ • d₁
        have hw_dot : dot3 w_col w_col = 0 := by
          calc dot3 w_col w_col
              = c₂ * (dot3 d₁ d₁ * dot3 d₂ d₂ - (dot3 d₁ d₂) ^ 2) := by
                  dsimp only [w_col, c₁, c₂, dot3]
                  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                  ring
            _ = 0 := by rw [hLag0, mul_zero]
        have hw_expand : w_col 0 * w_col 0 + w_col 1 * w_col 1 + w_col 2 * w_col 2 = 0 := hw_dot
        have hw_0 : w_col 0 = 0 := by nlinarith
        have hw_1 : w_col 1 = 0 := by nlinarith
        have hw_2 : w_col 2 = 0 := by nlinarith
        have hw_coord : ∀ k : Fin 3, c₂ * (Y₂ k - Y₀ k) - c₁ * (Y₁ k - Y₀ k) = 0 := by
          intro k
          fin_cases k
          · change c₂ * (Y₂ 0 - Y₀ 0) - c₁ * (Y₁ 0 - Y₀ 0) = 0
            simpa only [w_col, d₁, d₂, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hw_0
          · change c₂ * (Y₂ 1 - Y₀ 1) - c₁ * (Y₁ 1 - Y₀ 1) = 0
            simpa only [w_col, d₁, d₂, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hw_1
          · change c₂ * (Y₂ 2 - Y₀ 2) - c₁ * (Y₁ 2 - Y₀ 2) = 0
            simpa only [w_col, d₁, d₂, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hw_2
        let M_c : ℝ := |c₁| + c₂ + 1
        have hMc_pos : 0 < M_c := by
          dsimp only [M_c]
          linarith [abs_nonneg c₁]
        have hMc_ne : M_c ≠ 0 := ne_of_gt hMc_pos
        let δ : ℝ := 1 / (6 * M_c)
        have hδ_pos : 0 < δ := div_pos zero_lt_one (by linarith)
        have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
        have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
        have hδMc : δ * M_c = 1 / 6 := by
          dsimp only [δ]
          field_simp [hMc_ne]
        let α₁ : ℝ := 1 / 3 + δ * (c₁ - c₂)
        let β₁ : ℝ := 1 / 3 - δ * c₁
        let γ₁ : ℝ := 1 / 3 + δ * c₂
        have hα₁_nonneg : 0 ≤ α₁ := by
          have hlo : -M_c ≤ c₁ - c₂ := by
            dsimp only [M_c]
            linarith [neg_abs_le c₁]
          have hmul : δ * (-M_c) ≤ δ * (c₁ - c₂) := mul_le_mul_of_nonneg_left hlo hδ_nonneg
          dsimp only [α₁]
          linarith
        have hβ₁_nonneg : 0 ≤ β₁ := by
          have hhi : c₁ ≤ M_c := by
            dsimp only [M_c]
            linarith [le_abs_self c₁]
          have hmul : δ * c₁ ≤ δ * M_c := mul_le_mul_of_nonneg_left hhi hδ_nonneg
          dsimp only [β₁]
          linarith
        have hγ₁_nonneg : 0 ≤ γ₁ := by
          dsimp only [γ₁]
          nlinarith
        have hsum₁ : α₁ + β₁ + γ₁ = 1 := by
          dsimp only [α₁, β₁, γ₁]
          ring
        let q₁ : ℝ × ℝ := α₁ • p₀ + β₁ • p₁ + γ₁ • p₂
        let q₂ : ℝ × ℝ := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂
        have hq₁_mem : q₁ ∈ triHull2D (p₀, p₁, p₂) :=
          hMemHull3 p₀ p₁ p₂ α₁ β₁ γ₁ hα₁_nonneg hβ₁_nonneg hγ₁_nonneg hsum₁
        have hq₂_mem : q₂ ∈ triHull2D (p₀, p₁, p₂) :=
          hMemHull3 p₀ p₁ p₂ (1 / 3) (1 / 3) (1 / 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hFT_q₁₂ : F_T q₁ = F_T q₂ := by
          rw [hAff3 F_T p₀ p₁ p₂ α₁ β₁ γ₁ hsum₁,
              hAff3 F_T p₀ p₁ p₂ (1 / 3) (1 / 3) (1 / 3) (by norm_num),
              hFT_p₀, hFT_p₁, hFT_p₂]
          ext k
          have hwk := hw_coord k
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp only [α₁, β₁, γ₁]
          linear_combination δ * hwk
        have hq_eq : q₁ = q₂ := hInj_FT hq₁_mem hq₂_mem hFT_q₁₂
        have hq_fst : δ * (c₂ * (p₂.1 - p₀.1) - c₁ * (p₁.1 - p₀.1)) = 0 := by
          have h1 := congr_arg Prod.fst hq_eq
          dsimp only [q₁, q₂, α₁, β₁, γ₁] at h1
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
          linarith
        have hq_snd : δ * (c₂ * (p₂.2 - p₀.2) - c₁ * (p₁.2 - p₀.2)) = 0 := by
          have h2 := congr_arg Prod.snd hq_eq
          dsimp only [q₁, q₂, α₁, β₁, γ₁] at h2
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
          linarith
        have hp1_rel : c₂ * (p₂.1 - p₀.1) = c₁ * (p₁.1 - p₀.1) := by
          rcases mul_eq_zero.mp hq_fst with hδ0 | hrel
          · exact absurd hδ0 hδ_ne
          · linarith
        have hp2_rel : c₂ * (p₂.2 - p₀.2) = c₁ * (p₁.2 - p₀.2) := by
          rcases mul_eq_zero.mp hq_snd with hδ0 | hrel
          · exact absurd hδ0 hδ_ne
          · linarith
        have hdet0 : c₂ * det2D (p₁ - p₀) (p₂ - p₀) = 0 := by
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
          linear_combination (p₁.1 - p₀.1) * hp2_rel - (p₁.2 - p₀.2) * hp1_rel
        have hdet_pos : 0 < c₂ * det2D (p₁ - p₀) (p₂ - p₀) :=
          mul_pos hc₂_pos (hTri.1 (p₀, p₁, p₂) hT)
        linarith
    have hDN_ne : D_N ≠ 0 := ne_of_gt hDN_pos
    obtain ⟨hV₀, hV₁, hV₂⟩ := hVertIdentities Y₀ Y₁ Y₂
    refine ⟨?_, ?_⟩
    · let C_T : Set (ℝ × ℝ) :=
        {q : ℝ × ℝ |
          dot3 N (F_T q) - dot3 N Y₀ = 0 ∧
          0 ≤ dot3 n₁ (F_T q) - dot3 n₁ Y₀ ∧
          0 ≤ dot3 n₂ (F_T q) - dot3 n₂ Y₁ ∧
          0 ≤ dot3 n₃ (F_T q) - dot3 n₃ Y₂}
      have hSub3 : ({p₀, p₁, p₂} : Set (ℝ × ℝ)) ⊆ C_T := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · simp only [C_T, Set.mem_ofPred_eq]
          rw [hFT_p₀]
          exact ⟨hV₀.1, le_of_eq hV₀.2.1.symm, hV₀.2.2.1.symm ▸ hDN_nonneg, le_of_eq hV₀.2.2.2.symm⟩
        · simp only [C_T, Set.mem_ofPred_eq]
          rw [hFT_p₁]
          exact ⟨hV₁.1, le_of_eq hV₁.2.1.symm, le_of_eq hV₁.2.2.1.symm, hV₁.2.2.2.symm ▸ hDN_nonneg⟩
        · simp only [C_T, Set.mem_ofPred_eq]
          rw [hFT_p₂]
          exact ⟨hV₂.1, hV₂.2.1.symm ▸ hDN_nonneg, le_of_eq hV₂.2.2.1.symm, le_of_eq hV₂.2.2.2.symm⟩
      have hConv_CT : Convex ℝ C_T := by
        intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        have hFT_ab : F_T (a • q₁ + b • q₂) = a • F_T q₁ + b • F_T q₂ := by
          have h3 := hAff3 F_T q₁ q₂ q₂ a b 0 (by linarith)
          simpa only [zero_smul, add_zero] using h3
        simp only [C_T, Set.mem_ofPred_eq] at hq₁ hq₂ ⊢
        rw [hFT_ab,
            hDotAff2 N (F_T q₁) (F_T q₂) (dot3 N Y₀) a b hab,
            hDotAff2 n₁ (F_T q₁) (F_T q₂) (dot3 n₁ Y₀) a b hab,
            hDotAff2 n₂ (F_T q₁) (F_T q₂) (dot3 n₂ Y₁) a b hab,
            hDotAff2 n₃ (F_T q₁) (F_T q₂) (dot3 n₃ Y₂) a b hab]
        exact ⟨by rw [hq₁.1, hq₂.1]; ring,
               add_nonneg (mul_nonneg ha hq₁.2.1) (mul_nonneg hb hq₂.2.1),
               add_nonneg (mul_nonneg ha hq₁.2.2.1) (mul_nonneg hb hq₂.2.2.1),
               add_nonneg (mul_nonneg ha hq₁.2.2.2) (mul_nonneg hb hq₂.2.2.2)⟩
      have hHullSub : triHull2D (p₀, p₁, p₂) ⊆ C_T := convexHull_min hSub3 hConv_CT
      intro p hp
      have hpC := hHullSub hp
      simp only [C_T, Set.mem_ofPred_eq] at hpC
      rwa [hFT_eq p hp] at hpC
    · intro Y hL₀ hL₁ hL₂ hL₃
      obtain ⟨hSumL, hRecY⟩ := hCramerIdentities Y₀ Y₁ Y₂ Y
      let α : ℝ := (dot3 n₂ Y - dot3 n₂ Y₁) / D_N
      let β : ℝ := (dot3 n₃ Y - dot3 n₃ Y₂) / D_N
      let γ : ℝ := (dot3 n₁ Y - dot3 n₁ Y₀) / D_N
      have hα0 : 0 ≤ α := div_nonneg hL₂ hDN_nonneg
      have hβ0 : 0 ≤ β := div_nonneg hL₃ hDN_nonneg
      have hγ0 : 0 ≤ γ := div_nonneg hL₁ hDN_nonneg
      have hsum_αβγ : α + β + γ = 1 := by
        dsimp only [α, β, γ]
        rw [← add_div, ← add_div, hSumL, div_self hDN_ne]
      let p_Y : ℝ × ℝ := α • p₀ + β • p₁ + γ • p₂
      have hpY_mem : p_Y ∈ triHull2D (p₀, p₁, p₂) :=
        hMemHull3 p₀ p₁ p₂ α β γ hα0 hβ0 hγ0 hsum_αβγ
      refine ⟨p_Y, hpY_mem, ?_⟩
      rw [← hFT_eq p_Y hpY_mem]
      dsimp only [p_Y]
      rw [hAff3 F_T p₀ p₁ p₂ α β γ hsum_αβγ, hFT_p₀, hFT_p₁, hFT_p₂]
      ext k
      have hk := congr_arg (fun v : R3 => v k) hRecY
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
      rw [hL₀, zero_mul, add_zero] at hk
      dsimp only [α, β, γ]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
          ← add_div, ← add_div, hk, mul_div_cancel_left₀ _ hDN_ne]

  intro M_grid hM_grid K_cut ι_cut Ψ_cut hRef_cut hSign_cut
  have hMaps_ιcut : Set.MapsTo ι_cut K_cut.carrier K.carrier := hRef_cut.2.1
  have hSimp_cut : ∀ t' ∈ K_cut.tets, ∃ t ∈ K.tets,
      ι_cut '' (simplexCarrier K_cut.n (tetFinset t')) ⊆ simplexCarrier K.n (tetFinset t) :=
    hRef_cut.2.2.2.2.2.2.1

  have hVertEval : ∀ (n : ℕ) (x u : Fin n),
      simpBarycenter n {x} u = if u = x then 1 else 0 := by
    intro n x u
    simp [simpBarycenter]

  have hSingletonMem : ∀ {n : ℕ} {s : Finset (Fin n)} {x : Fin n},
      x ∈ s → simpBarycenter n {x} ∈ simplexCarrier n s := by
    intro n s x hx
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hVertEval]
      split_ifs <;> norm_num
    · simp [hVertEval]
    · intro i hi
      have hix : i ≠ x := fun h => hi (h ▸ hx)
      simp [hVertEval, hix]

  have hExpandSimp : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ},
      w ∈ simplexCarrier n s →
      (∑ x ∈ s, w x = 1) ∧ w = ∑ x ∈ s, w x • simpBarycenter n {x} := by
    intro n s w hw
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hw.2.2 i hi), hw.2.1]
    · ext u
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, hVertEval]
      by_cases hu : u ∈ s
      · rw [Finset.sum_eq_single u]
        · simp
        · intro x _ hxu
          simp [Ne.symm hxu]
        · intro hu_not
          exact absurd hu hu_not
      · rw [hw.2.2 u hu, eq_comm]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hux : u ≠ x := fun h => hu (h ▸ hx)
        simp [hux]

  let evalCut : (Fin K.n → ℝ) → ((Fin K_cut.n → ℝ) →ₗ[ℝ] ℝ) := fun α =>
    { toFun := fun w' => ∑ i : Fin K.n, α i * (ι_cut w' i)
      map_add' := fun u v => by
        simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }

  have hSignProp : ∀ {t_cut : Fin K_cut.n × Fin K_cut.n × Fin K_cut.n × Fin K_cut.n}
      (ht_cut : t_cut ∈ K_cut.tets)
      {w : Fin K_cut.n → ℝ} (hw : w ∈ simplexCarrier K_cut.n (tetFinset t_cut))
      {x : Fin K_cut.n} (hx : x ∈ tetFinset t_cut) (hwx_pos : 0 < w x)
      {α : Fin K.n → ℝ} (hα : α ∈ diskPlanes),
      (evalCut α w = 0 → evalCut α (simpBarycenter K_cut.n {x}) = 0) ∧
      (0 ≤ evalCut α w → 0 ≤ evalCut α (simpBarycenter K_cut.n {x})) := by
    intro t_cut ht_cut w hw x hx hwx_pos α hα
    have hα_all : α ∈ diskPlanes ++ gridPlanes K.n M_grid := List.mem_append_left _ hα
    obtain ⟨_, hw_exp⟩ := hExpandSimp hw
    have hEvalExp : evalCut α w =
        ∑ y ∈ tetFinset t_cut, w y * evalCut α (simpBarycenter K_cut.n {y}) := by
      conv_lhs => rw [hw_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul, smul_eq_mul]
    have hZeroImp : evalCut α w = 0 → evalCut α (simpBarycenter K_cut.n {x}) = 0 := by
      intro hw0
      rcases hSign_cut α hα_all t_cut ht_cut with hLe0 | hGe0
      · have hNegSum : ∑ y ∈ tetFinset t_cut,
            w y * (-evalCut α (simpBarycenter K_cut.n {y})) = 0 := by
          have h1 : ∑ y ∈ tetFinset t_cut,
              w y * (-evalCut α (simpBarycenter K_cut.n {y})) = -evalCut α w := by
            rw [hEvalExp, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun y _ => by ring
          rw [h1, hw0, neg_zero]
        have hNonneg : ∀ y ∈ tetFinset t_cut,
            0 ≤ w y * (-evalCut α (simpBarycenter K_cut.n {y})) := by
          intro y hy
          have hey := hLe0 (simpBarycenter K_cut.n {y}) (hSingletonMem hy)
          exact mul_nonneg (hw.1 y) (neg_nonneg.mpr hey)
        have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hNegSum x hx
        rcases mul_eq_zero.mp hx0 with hwx0 | hex0
        · linarith
        · linarith
      · have hPosSum : ∑ y ∈ tetFinset t_cut,
            w y * evalCut α (simpBarycenter K_cut.n {y}) = 0 := by
          rw [← hEvalExp, hw0]
        have hNonneg : ∀ y ∈ tetFinset t_cut,
            0 ≤ w y * evalCut α (simpBarycenter K_cut.n {y}) := by
          intro y hy
          exact mul_nonneg (hw.1 y) (hGe0 (simpBarycenter K_cut.n {y}) (hSingletonMem hy))
        have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hPosSum x hx
        rcases mul_eq_zero.mp hx0 with hwx0 | hex0
        · linarith
        · exact hex0
    refine ⟨hZeroImp, ?_⟩
    intro hw_nonneg
    rcases hSign_cut α hα_all t_cut ht_cut with hLe0 | hGe0
    · have hw_le0 : evalCut α w ≤ 0 := hLe0 w hw
      have hw0 : evalCut α w = 0 := le_antisymm hw_le0 hw_nonneg
      exact le_of_eq (hZeroImp hw0).symm
    · exact hGe0 (simpBarycenter K_cut.n {x}) (hSingletonMem hx)

  refine ⟨?_, ?_, ?_⟩
  · 
    intro t_cut ht_cut w hw T hT hιw_in x hx hwx_pos
    rcases hιw_in with ⟨p, hp_T, hgp⟩
    obtain ⟨t', ht', hSub_t'⟩ := hSimp_cut t_cut ht_cut
    obtain ⟨_, ⟨t_T, ht_T, hSub_tT⟩⟩ := hAff_g T hT
    let z : Fin K.n → ℝ := ι_cut w
    let z_x : Fin K.n → ℝ := ι_cut (simpBarycenter K_cut.n {x})
    have hz_t' : z ∈ simplexCarrier K.n (tetFinset t') :=
      hSub_t' (Set.mem_image_of_mem _ hw)
    have hzx_t' : z_x ∈ simplexCarrier K.n (tetFinset t') :=
      hSub_t' (Set.mem_image_of_mem _ (hSingletonMem hx))
    have hz_tT : z ∈ simplexCarrier K.n (tetFinset t_T) := by
      change ι_cut w ∈ simplexCarrier K.n (tetFinset t_T)
      rw [← hgp]
      exact hSub_tT (Set.mem_image_of_mem g hp_T)
    have hex_v0 : ∃ v₀ : Fin K.n, 0 < z v₀ := by
      by_contra hno
      have hz0 : ∀ i : Fin K.n, z i = 0 :=
        fun i => le_antisymm (not_lt.mp fun hpos => hno ⟨i, hpos⟩) (hz_t'.1 i)
      have hsum1 : ∑ i : Fin K.n, z i = 1 := hz_t'.2.1
      simp only [hz0, Finset.sum_const_zero] at hsum1
      norm_num at hsum1
    obtain ⟨v₀, hv₀_pos⟩ := hex_v0
    have hv₀_t' : v₀ ∈ tetFinset t' := by
      by_contra hv₀_not
      linarith [hz_t'.2.2 v₀ hv₀_not]
    have hv₀_tT : v₀ ∈ tetFinset t_T := by
      by_contra hv₀_not
      linarith [hz_tT.2.2 v₀ hv₀_not]
    let Y₀ := K.geomMap (g T.1)
    let Y₁ := K.geomMap (g T.2.1)
    let Y₂ := K.geomMap (g T.2.2)
    let N := crossR3 (Y₁ - Y₀) (Y₂ - Y₀)
    let n₁ := crossR3 N (Y₁ - Y₀)
    let n₂ := crossR3 N (Y₂ - Y₁)
    let n₃ := crossR3 N (Y₀ - Y₂)
    let α₀ := mkPlane N (dot3 N Y₀)
    let α₁ := mkPlane n₁ (dot3 n₁ Y₀)
    let α₂ := mkPlane n₂ (dot3 n₂ Y₁)
    let α₃ := mkPlane n₃ (dot3 n₃ Y₂)
    have hα₀_mem : α₀ ∈ diskPlanes :=
      List.mem_flatMap.mpr ⟨T, hT, by simp [triPlanes, Y₀, Y₁, Y₂, N, α₀]⟩
    have hα₁_mem : α₁ ∈ diskPlanes :=
      List.mem_flatMap.mpr ⟨T, hT, by simp [triPlanes, Y₀, Y₁, Y₂, N, n₁, α₁]⟩
    have hα₂_mem : α₂ ∈ diskPlanes :=
      List.mem_flatMap.mpr ⟨T, hT, by simp [triPlanes, Y₀, Y₁, Y₂, N, n₂, α₂]⟩
    have hα₃_mem : α₃ ∈ diskPlanes :=
      List.mem_flatMap.mpr ⟨T, hT, by simp [triPlanes, Y₀, Y₁, Y₂, N, n₃, α₃]⟩
    obtain ⟨hFwd_T, hRev_T⟩ := hTriChar T hT
    obtain ⟨hp_L₀, hp_L₁, hp_L₂, hp_L₃⟩ := hFwd_T p hp_T
    have hw_L₀ : evalCut α₀ w = 0 := by
      change ∑ i : Fin K.n, α₀ i * z i = 0
      rw [hEvalPlane N (dot3 N Y₀) z hz_t'.2.1]
      change dot3 N (K.geomMap (ι_cut w)) - dot3 N Y₀ = 0
      rw [← hgp]
      exact hp_L₀
    have hw_L₁ : 0 ≤ evalCut α₁ w := by
      change 0 ≤ ∑ i : Fin K.n, α₁ i * z i
      rw [hEvalPlane n₁ (dot3 n₁ Y₀) z hz_t'.2.1]
      change 0 ≤ dot3 n₁ (K.geomMap (ι_cut w)) - dot3 n₁ Y₀
      rw [← hgp]
      exact hp_L₁
    have hw_L₂ : 0 ≤ evalCut α₂ w := by
      change 0 ≤ ∑ i : Fin K.n, α₂ i * z i
      rw [hEvalPlane n₂ (dot3 n₂ Y₁) z hz_t'.2.1]
      change 0 ≤ dot3 n₂ (K.geomMap (ι_cut w)) - dot3 n₂ Y₁
      rw [← hgp]
      exact hp_L₂
    have hw_L₃ : 0 ≤ evalCut α₃ w := by
      change 0 ≤ ∑ i : Fin K.n, α₃ i * z i
      rw [hEvalPlane n₃ (dot3 n₃ Y₂) z hz_t'.2.1]
      change 0 ≤ dot3 n₃ (K.geomMap (ι_cut w)) - dot3 n₃ Y₂
      rw [← hgp]
      exact hp_L₃
    have hx_L₀ : dot3 N (K.geomMap z_x) - dot3 N Y₀ = 0 := by
      rw [← hEvalPlane N (dot3 N Y₀) z_x hzx_t'.2.1]
      exact (hSignProp ht_cut hw hx hwx_pos hα₀_mem).1 hw_L₀
    have hx_L₁ : 0 ≤ dot3 n₁ (K.geomMap z_x) - dot3 n₁ Y₀ := by
      rw [← hEvalPlane n₁ (dot3 n₁ Y₀) z_x hzx_t'.2.1]
      exact (hSignProp ht_cut hw hx hwx_pos hα₁_mem).2 hw_L₁
    have hx_L₂ : 0 ≤ dot3 n₂ (K.geomMap z_x) - dot3 n₂ Y₁ := by
      rw [← hEvalPlane n₂ (dot3 n₂ Y₁) z_x hzx_t'.2.1]
      exact (hSignProp ht_cut hw hx hwx_pos hα₂_mem).2 hw_L₂
    have hx_L₃ : 0 ≤ dot3 n₃ (K.geomMap z_x) - dot3 n₃ Y₂ := by
      rw [← hEvalPlane n₃ (dot3 n₃ Y₂) z_x hzx_t'.2.1]
      exact (hSignProp ht_cut hw hx hwx_pos hα₃_mem).2 hw_L₃
    obtain ⟨p_x, hp_x_mem, hp_x_geom⟩ := hRev_T (K.geomMap z_x) hx_L₀ hx_L₁ hx_L₂ hx_L₃
    have hzx_star : z_x ∈ K.closedStar v₀ := ⟨t', ht', hv₀_t', hzx_t'⟩
    have hgpx_star : g p_x ∈ K.closedStar v₀ :=
      ⟨t_T, ht_T, hv₀_tT, hSub_tT (Set.mem_image_of_mem g hp_x_mem)⟩
    have hgpx_eq : g p_x = z_x := hInjStar v₀ hgpx_star hzx_star hp_x_geom
    exact ⟨p_x, hp_x_mem, hgpx_eq⟩

  · 
    intro s T hT hs_in
    obtain ⟨A_T, hEq_A⟩ := (hAff_g T hT).1
    have hConv_img : Convex ℝ (g '' (triHull2D T)) := by
      rw [hEq_A.image_eq]
      exact (convex_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))).affine_image A_T
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hsum_s, hw_exp⟩ := hExpandSimp hw
    have hι_exp : ι_cut w = ∑ x ∈ s, (w x) • ι_cut (simpBarycenter K_cut.n {x}) := by
      conv_lhs => rw [hw_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => map_smul ι_cut (w x) _
    rw [hι_exp]
    exact hConv_img.sum_mem (fun x _ => hw.1 x) hsum_s hs_in

  · 
    have hGridLe : ∀ (t_cut : Fin K_cut.n × Fin K_cut.n × Fin K_cut.n × Fin K_cut.n),
        t_cut ∈ K_cut.tets →
        ∀ u₁ ∈ simplexCarrier K_cut.n (tetFinset t_cut),
        ∀ u₂ ∈ simplexCarrier K_cut.n (tetFinset t_cut),
        ∀ i : Fin K.n,
          ι_cut u₁ i ≤ ι_cut u₂ i →
          ι_cut u₂ i - ι_cut u₁ i ≤ 1 / (M_grid : ℝ) := by
      intro t_cut ht_cut u₁ hu₁ u₂ hu₂ i hle
      let a : ℝ := ι_cut u₁ i
      let b : ℝ := ι_cut u₂ i
      by_contra hgt
      have hlt_div : 1 / (M_grid : ℝ) < b - a := not_le.mp hgt
      have hM_pos : (0 : ℝ) < (M_grid : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM_grid)
      have hdiff_gt1 : 1 < (M_grid : ℝ) * b - (M_grid : ℝ) * a := by
        have h1 := (div_lt_iff₀ hM_pos).mp hlt_div
        linarith
      obtain ⟨_, _, hz₁⟩ := hMaps_ιcut (show u₁ ∈ K_cut.carrier from ⟨t_cut, ht_cut, hu₁⟩)
      obtain ⟨_, _, hz₂⟩ := hMaps_ιcut (show u₂ ∈ K_cut.carrier from ⟨t_cut, ht_cut, hu₂⟩)
      have ha_nonneg : 0 ≤ a := hz₁.1 i
      have hb_le1 : b ≤ 1 := by
        calc b ≤ ∑ j : Fin K.n, ι_cut u₂ j :=
              Finset.single_le_sum (fun j _ => hz₂.1 j) (Finset.mem_univ i)
          _ = 1 := hz₂.2.1
      let x_a : ℝ := (M_grid : ℝ) * a
      have hxa_nonneg : 0 ≤ x_a := mul_nonneg (le_of_lt hM_pos) ha_nonneg
      have hfl_nonneg : 0 ≤ Int.floor x_a := Int.floor_nonneg.mpr hxa_nonneg
      let k : ℕ := (Int.floor x_a).toNat + 1
      have hk_real : (k : ℝ) = (Int.floor x_a : ℝ) + 1 := by
        have hk_int : ((Int.floor x_a).toNat : ℤ) = Int.floor x_a :=
          Int.toNat_of_nonneg hfl_nonneg
        have hk_cast : ((Int.floor x_a).toNat : ℝ) = (Int.floor x_a : ℝ) := by
          exact_mod_cast hk_int
        dsimp only [k]
        push_cast
        rw [hk_cast]
      have hxa_lt_k : x_a < (k : ℝ) := by
        rw [hk_real]
        exact Int.lt_floor_add_one x_a
      have hk_le_xa1 : (k : ℝ) ≤ x_a + 1 := by
        rw [hk_real]
        linarith [Int.floor_le x_a]
      have hk_lt_Mb : (k : ℝ) < (M_grid : ℝ) * b := by
        dsimp only [x_a] at hk_le_xa1
        linarith
      have hMb_le_M : (M_grid : ℝ) * b ≤ (M_grid : ℝ) := by
        nlinarith
      have hk_lt_M_real : (k : ℝ) < (M_grid : ℝ) := lt_of_lt_of_le hk_lt_Mb hMb_le_M
      have hk_lt : k < M_grid := Nat.cast_lt.mp hk_lt_M_real
      let α_ik : Fin K.n → ℝ := fun j => (if j = i then (M_grid : ℝ) else 0) - (k : ℝ)
      have hα_grid : α_ik ∈ gridPlanes K.n M_grid := by
        unfold gridPlanes
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩⟩
      have hα_all : α_ik ∈ diskPlanes ++ gridPlanes K.n M_grid :=
        List.mem_append_right _ hα_grid
      have hEvalGrid : ∀ (z : Fin K.n → ℝ), ∑ j : Fin K.n, z j = 1 →
          ∑ j : Fin K.n, α_ik j * z j = (M_grid : ℝ) * z i - (k : ℝ) := by
        intro z hz_sum
        calc ∑ j : Fin K.n, α_ik j * z j
            = (∑ j : Fin K.n, (if j = i then (M_grid : ℝ) else 0) * z j) -
                (k : ℝ) * (∑ j : Fin K.n, z j) := by
                dsimp only [α_ik]
                simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = (M_grid : ℝ) * z i - (k : ℝ) := by
                rw [hz_sum, mul_one]
                congr 1
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hji; simp [hji]
                · intro hi_not; exact absurd (Finset.mem_univ i) hi_not
      rcases hSign_cut α_ik hα_all t_cut ht_cut with hLe0 | hGe0
      · have hu₂_le := hLe0 u₂ hu₂
        rw [hEvalGrid (ι_cut u₂) hz₂.2.1] at hu₂_le
        change (M_grid : ℝ) * b - (k : ℝ) ≤ 0 at hu₂_le
        linarith
      · have hu₁_ge := hGe0 u₁ hu₁
        rw [hEvalGrid (ι_cut u₁) hz₁.2.1] at hu₁_ge
        change 0 ≤ x_a - (k : ℝ) at hu₁_ge
        linarith
    intro t_cut ht_cut w₁ hw₁ w₂ hw₂ i
    rcases le_total (ι_cut w₁ i) (ι_cut w₂ i) with h12 | h21
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
      exact hGridLe t_cut ht_cut w₁ hw₁ w₂ hw₂ i h12
    · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hGridLe t_cut ht_cut w₂ hw₂ w₁ hw₁ i h21


theorem planar_tri_hull_barycentric_and_interior_props : PlanarTriHullToolkitProp :=
by
  classical
  have hClause1 : ∀ (A B C p : ℝ × ℝ),
      p ∈ triHull2D (A, B, C) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          p = α • A + β • B + γ • C := by
    intro A B C p
    let S : Set (ℝ × ℝ) :=
      {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        q = α • A + β • B + γ • C}
    constructor
    · intro hp
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvS : Convex ℝ S := by
        rintro q₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
          q₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ a b ha hb hab
        refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
          add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hb hα₂),
          add_nonneg (mul_nonneg ha hβ₁) (mul_nonneg hb hβ₂),
          add_nonneg (mul_nonneg ha hγ₁) (mul_nonneg hb hγ₂),
          by nlinarith, ?_⟩
        ext <;> simp <;> ring
      exact convexHull_min hSub hConvS hp
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      let w : Fin 3 → ℝ := ![α, β, γ]
      let z : Fin 3 → ℝ × ℝ := ![A, B, C]
      have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
        intro i _
        fin_cases i
        · exact hα
        · exact hβ
        · exact hγ
      have hw_sum : ∑ i : Fin 3, w i = 1 := by
        rw [Fin.sum_univ_three]
        exact hsum
      have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)), z i ∈ triHull2D (A, B, C) := by
        intro i _
        apply subset_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))
        fin_cases i <;> simp [z]
      have hmem := (convex_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))).sum_mem hw hw_sum hz
      rw [Fin.sum_univ_three] at hmem
      exact hmem

  have hClause2 : ∀ (q₀ q₁ q₂ : ℝ × ℝ),
      det2D (q₁ - q₀) (q₂ - q₀) = 0 →
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        (α ≠ 1 / 3 ∨ β ≠ 1 / 3 ∨ γ ≠ 1 / 3) ∧
        α • q₀ + β • q₁ + γ • q₂ =
          (1 / 3 : ℝ) • q₀ + (1 / 3 : ℝ) • q₁ + (1 / 3 : ℝ) • q₂ := by
    intro q₀ q₁ q₂ hdet
    by_cases h10 : q₁ = q₀
    · subst h10
      refine ⟨2 / 3, 0, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
        Or.inr (Or.inl (by norm_num)), ?_⟩
      ext <;> simp <;> ring
    · let d₁ : ℝ × ℝ := q₁ - q₀
      let d₂ : ℝ × ℝ := q₂ - q₀
      let c₂ : ℝ := d₁.1 ^ 2 + d₁.2 ^ 2
      let c₁ : ℝ := d₁.1 * d₂.1 + d₁.2 * d₂.2
      have hc₂_pos : 0 < c₂ := by
        by_contra hle
        have hsq1 : 0 ≤ d₁.1 ^ 2 := sq_nonneg d₁.1
        have hsq2 : 0 ≤ d₁.2 ^ 2 := sq_nonneg d₁.2
        have hd1_0 : d₁.1 ^ 2 = 0 := by dsimp [c₂] at hle; linarith
        have hd2_0 : d₁.2 ^ 2 = 0 := by dsimp [c₂] at hle; linarith
        have hx0 : d₁.1 = 0 := sq_eq_zero_iff.mp hd1_0
        have hy0 : d₁.2 = 0 := sq_eq_zero_iff.mp hd2_0
        apply h10
        ext
        · dsimp [d₁] at hx0; linarith
        · dsimp [d₁] at hy0; linarith
      have hrel1 : c₂ * (q₂.1 - q₀.1) - c₁ * (q₁.1 - q₀.1) = 0 := by
        calc c₂ * (q₂.1 - q₀.1) - c₁ * (q₁.1 - q₀.1)
            = -(q₁.2 - q₀.2) * det2D (q₁ - q₀) (q₂ - q₀) := by
              dsimp [c₁, c₂, d₁, d₂, det2D]; ring
          _ = 0 := by rw [hdet]; ring
      have hrel2 : c₂ * (q₂.2 - q₀.2) - c₁ * (q₁.2 - q₀.2) = 0 := by
        calc c₂ * (q₂.2 - q₀.2) - c₁ * (q₁.2 - q₀.2)
            = (q₁.1 - q₀.1) * det2D (q₁ - q₀) (q₂ - q₀) := by
              dsimp [c₁, c₂, d₁, d₂, det2D]; ring
          _ = 0 := by rw [hdet]; ring
      let M : ℝ := |c₁| + c₂ + 1
      have h6M_pos : 0 < 6 * M := by
        dsimp [M]
        linarith [abs_nonneg c₁]
      let δ : ℝ := 1 / (6 * M)
      have hδ_pos : 0 < δ := div_pos one_pos h6M_pos
      have hδ6M : δ * (6 * M) = 1 := one_div_mul_cancel (ne_of_gt h6M_pos)
      let α : ℝ := 1 / 3 + δ * (c₁ - c₂)
      let β : ℝ := 1 / 3 - δ * c₁
      let γ : ℝ := 1 / 3 + δ * c₂
      have hα_mul : α * (6 * M) = 2 * |c₁| + c₁ + c₂ + 2 := by
        calc α * (6 * M)
            = 2 * M + (δ * (6 * M)) * (c₁ - c₂) := by dsimp [α]; ring
          _ = 2 * |c₁| + c₁ + c₂ + 2 := by rw [hδ6M]; dsimp [M]; ring
      have hβ_mul : β * (6 * M) = 2 * |c₁| - c₁ + 2 * c₂ + 2 := by
        calc β * (6 * M)
            = 2 * M - (δ * (6 * M)) * c₁ := by dsimp [β]; ring
          _ = 2 * |c₁| - c₁ + 2 * c₂ + 2 := by rw [hδ6M]; dsimp [M]; ring
      have hα0 : 0 ≤ α := by
        have hpos : 0 ≤ α * (6 * M) := by linarith [hα_mul, neg_abs_le c₁]
        nlinarith
      have hβ0 : 0 ≤ β := by
        have hpos : 0 ≤ β * (6 * M) := by linarith [hβ_mul, le_abs_self c₁]
        nlinarith
      have hδc₂_pos : 0 < δ * c₂ := mul_pos hδ_pos hc₂_pos
      have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
      have hγ_ne : γ ≠ 1 / 3 := by dsimp [γ]; linarith
      refine ⟨α, β, γ, hα0, hβ0, hγ0, by dsimp [α, β, γ]; ring,
        Or.inr (Or.inr hγ_ne), ?_⟩
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        calc α * q₀.1 + β * q₁.1 + γ * q₂.1
            = (1 / 3 * q₀.1 + 1 / 3 * q₁.1 + 1 / 3 * q₂.1) +
                δ * (c₂ * (q₂.1 - q₀.1) - c₁ * (q₁.1 - q₀.1)) := by
              dsimp [α, β, γ]; ring
          _ = 1 / 3 * q₀.1 + 1 / 3 * q₁.1 + 1 / 3 * q₂.1 := by
              rw [hrel1]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc α * q₀.2 + β * q₁.2 + γ * q₂.2
            = (1 / 3 * q₀.2 + 1 / 3 * q₁.2 + 1 / 3 * q₂.2) +
                δ * (c₂ * (q₂.2 - q₀.2) - c₁ * (q₁.2 - q₀.2)) := by
              dsimp [α, β, γ]; ring
          _ = 1 / 3 * q₀.2 + 1 / 3 * q₁.2 + 1 / 3 * q₂.2 := by
              rw [hrel2]; ring

  have hClause3 : ∀ (q₀ q₁ q₂ q₃ : ℝ × ℝ),
      det2D (q₁ - q₀) (q₂ - q₀) ≠ 0 →
      ∃ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧
        w₀ + w₁ + w₂ + w₃ = 1 ∧ w₃ ≠ 1 / 4 ∧
        w₀ • q₀ + w₁ • q₁ + w₂ • q₂ + w₃ • q₃ =
          (1 / 4 : ℝ) • q₀ + (1 / 4 : ℝ) • q₁ + (1 / 4 : ℝ) • q₂ + (1 / 4 : ℝ) • q₃ := by
    intro q₀ q₁ q₂ q₃ hne
    let v₁ : ℝ × ℝ := q₁ - q₀
    let v₂ : ℝ × ℝ := q₂ - q₀
    let v₃ : ℝ × ℝ := q₃ - q₀
    let c₃ : ℝ := det2D v₁ v₂
    let c₁ : ℝ := det2D v₃ v₂
    let c₂ : ℝ := det2D v₁ v₃
    let c₀ : ℝ := c₃ - c₁ - c₂
    let M : ℝ := |c₀| + |c₁| + |c₂| + |c₃| + 1
    have h8M_pos : 0 < 8 * M := by
      dsimp [M]
      linarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₃]
    let δ : ℝ := 1 / (8 * M)
    have hδ_pos : 0 < δ := div_pos one_pos h8M_pos
    have hδ8M : δ * (8 * M) = 1 := one_div_mul_cancel (ne_of_gt h8M_pos)
    let w₀ : ℝ := 1 / 4 + δ * c₀
    let w₁ : ℝ := 1 / 4 + δ * c₁
    let w₂ : ℝ := 1 / 4 + δ * c₂
    let w₃ : ℝ := 1 / 4 - δ * c₃
    have hw₀_mul : w₀ * (8 * M) = 2 * M + c₀ := by
      calc w₀ * (8 * M) = 2 * M + (δ * (8 * M)) * c₀ := by dsimp [w₀]; ring
        _ = 2 * M + c₀ := by rw [hδ8M]; ring
    have hw₁_mul : w₁ * (8 * M) = 2 * M + c₁ := by
      calc w₁ * (8 * M) = 2 * M + (δ * (8 * M)) * c₁ := by dsimp [w₁]; ring
        _ = 2 * M + c₁ := by rw [hδ8M]; ring
    have hw₂_mul : w₂ * (8 * M) = 2 * M + c₂ := by
      calc w₂ * (8 * M) = 2 * M + (δ * (8 * M)) * c₂ := by dsimp [w₂]; ring
        _ = 2 * M + c₂ := by rw [hδ8M]; ring
    have hw₃_mul : w₃ * (8 * M) = 2 * M - c₃ := by
      calc w₃ * (8 * M) = 2 * M - (δ * (8 * M)) * c₃ := by dsimp [w₃]; ring
        _ = 2 * M - c₃ := by rw [hδ8M]; ring
    have hw₀ : 0 ≤ w₀ := by
      have h : 0 ≤ w₀ * (8 * M) := by
        rw [hw₀_mul]; dsimp [M]
        linarith [neg_abs_le c₀, abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₃]
      nlinarith
    have hw₁ : 0 ≤ w₁ := by
      have h : 0 ≤ w₁ * (8 * M) := by
        rw [hw₁_mul]; dsimp [M]
        linarith [abs_nonneg c₀, neg_abs_le c₁, abs_nonneg c₂, abs_nonneg c₃]
      nlinarith
    have hw₂ : 0 ≤ w₂ := by
      have h : 0 ≤ w₂ * (8 * M) := by
        rw [hw₂_mul]; dsimp [M]
        linarith [abs_nonneg c₀, abs_nonneg c₁, neg_abs_le c₂, abs_nonneg c₃]
      nlinarith
    have hw₃ : 0 ≤ w₃ := by
      have h : 0 ≤ w₃ * (8 * M) := by
        rw [hw₃_mul]; dsimp [M]
        linarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂, le_abs_self c₃]
      nlinarith
    have hw₃_ne : w₃ ≠ 1 / 4 := by
      intro heq
      have hmul0 : δ * c₃ = 0 := by dsimp [w₃] at heq; linarith
      rcases mul_eq_zero.mp hmul0 with hδ0 | hc₃0
      · linarith
      · exact hne hc₃0
    refine ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃,
      by dsimp [w₀, w₁, w₂, w₃, c₀]; ring, hw₃_ne, ?_⟩
    ext <;> simp [w₀, w₁, w₂, w₃, c₀, c₁, c₂, c₃, v₁, v₂, v₃, det2D] <;> ring

  have hClause4 : ∀ (A B C : ℝ × ℝ),
      0 < det2D (B - A) (C - A) →
      (∀ α β γ : ℝ, α + β + γ = 1 →
        α • A + β • B + γ • C ∈ interior (triHull2D (A, B, C)) →
        0 < α ∧ 0 < β ∧ 0 < γ) ∧
      (A ∈ closedSquare2 1 → B ∈ closedSquare2 1 → C ∈ closedSquare2 1 →
        triHull2D (A, B, C) ⊆ closedSquare2 1 ∧
        let q_hat := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        q_hat ∈ triHull2D (A, B, C) ∧ max (|q_hat.1|) (|q_hat.2|) < 1) := by
    intro A B C hD
    let D : ℝ := det2D (B - A) (C - A)
    have hD_pos : 0 < D := hD
    refine ⟨?_, ?_⟩
    · intro α β γ hsum hp_int
      let L_B : ℝ × ℝ → ℝ := fun q => det2D (q - A) (C - A)
      let L_C : ℝ × ℝ → ℝ := fun q => det2D (B - A) (q - A)
      let L_A : ℝ × ℝ → ℝ := fun q => D - L_B q - L_C q
      have hL_eval : ∀ a b c : ℝ, a + b + c = 1 →
          let q := a • A + b • B + c • C
          L_A q = a * D ∧ L_B q = b * D ∧ L_C q = c * D := by
        intro a b c habc
        have ha_eq : a = 1 - b - c := by linarith
        dsimp only
        have hB_eq : L_B (a • A + b • B + c • C) = b * D := by
          dsimp [L_B, D, det2D]
          rw [ha_eq]
          ring
        have hC_eq : L_C (a • A + b • B + c • C) = c * D := by
          dsimp [L_C, D, det2D]
          rw [ha_eq]
          ring
        have hA_eq : L_A (a • A + b • B + c • C) = a * D := by
          dsimp [L_A]
          rw [hB_eq, hC_eq, ha_eq]
          ring
        exact ⟨hA_eq, hB_eq, hC_eq⟩
      have hL_hull : ∀ q ∈ triHull2D (A, B, C),
          0 ≤ L_A q ∧ 0 ≤ L_B q ∧ 0 ≤ L_C q := by
        intro q hq
        obtain ⟨a, b, c, ha, hb, hc, habc, rfl⟩ := (hClause1 A B C q).mp hq
        obtain ⟨hLA, hLB, hLC⟩ := hL_eval a b c habc
        exact ⟨by rw [hLA]; exact mul_nonneg ha (le_of_lt hD_pos),
               by rw [hLB]; exact mul_nonneg hb (le_of_lt hD_pos),
               by rw [hLC]; exact mul_nonneg hc (le_of_lt hD_pos)⟩
      let p : ℝ × ℝ := α • A + β • B + γ • C
      obtain ⟨r, hr_pos, hr_sub⟩ :=
        Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
      let N : ℝ := ‖B - A‖ + ‖C - A‖ + 1
      have h2N_pos : 0 < 2 * N := by
        dsimp [N]
        linarith [norm_nonneg (B - A), norm_nonneg (C - A)]
      let ε : ℝ := r / (2 * N)
      have hε_pos : 0 < ε := div_pos hr_pos h2N_pos
      have hε2N : ε * (2 * N) = r := div_mul_cancel₀ r (ne_of_gt h2N_pos)
      let p_A : ℝ × ℝ := (α - ε) • A + (β + ε) • B + γ • C
      let p_B : ℝ × ℝ := (α + ε) • A + (β - ε) • B + γ • C
      let p_C : ℝ × ℝ := (α + ε) • A + β • B + (γ - ε) • C
      have hpA_sub : p_A - p = ε • (B - A) := by ext <;> simp [p_A, p] <;> ring
      have hpB_sub : p_B - p = (-ε) • (B - A) := by ext <;> simp [p_B, p] <;> ring
      have hpC_sub : p_C - p = (-ε) • (C - A) := by ext <;> simp [p_C, p] <;> ring
      have hpA_ball : p_A ∈ Metric.ball p r := by
        rw [mem_ball_iff_norm, hpA_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
        have hle : ε * ‖B - A‖ ≤ ε * (N - 1) :=
          mul_le_mul_of_nonneg_left (by dsimp [N]; linarith [norm_nonneg (C - A)]) (le_of_lt hε_pos)
        have hN_nonneg : 0 ≤ ε * N := mul_nonneg (le_of_lt hε_pos)
          (by dsimp [N]; linarith [norm_nonneg (B - A), norm_nonneg (C - A)])
        linarith
      have hpB_ball : p_B ∈ Metric.ball p r := by
        rw [mem_ball_iff_norm, hpB_sub, norm_smul, norm_neg, Real.norm_of_nonneg (le_of_lt hε_pos)]
        have hle : ε * ‖B - A‖ ≤ ε * (N - 1) :=
          mul_le_mul_of_nonneg_left (by dsimp [N]; linarith [norm_nonneg (C - A)]) (le_of_lt hε_pos)
        have hN_nonneg : 0 ≤ ε * N := mul_nonneg (le_of_lt hε_pos)
          (by dsimp [N]; linarith [norm_nonneg (B - A), norm_nonneg (C - A)])
        linarith
      have hpC_ball : p_C ∈ Metric.ball p r := by
        rw [mem_ball_iff_norm, hpC_sub, norm_smul, norm_neg, Real.norm_of_nonneg (le_of_lt hε_pos)]
        have hle : ε * ‖C - A‖ ≤ ε * (N - 1) :=
          mul_le_mul_of_nonneg_left (by dsimp [N]; linarith [norm_nonneg (B - A)]) (le_of_lt hε_pos)
        have hN_nonneg : 0 ≤ ε * N := mul_nonneg (le_of_lt hε_pos)
          (by dsimp [N]; linarith [norm_nonneg (B - A), norm_nonneg (C - A)])
        linarith
      have hLA_nonneg := (hL_hull p_A (hr_sub hpA_ball)).1
      have hLB_nonneg := (hL_hull p_B (hr_sub hpB_ball)).2.1
      have hLC_nonneg := (hL_hull p_C (hr_sub hpC_ball)).2.2
      rw [(hL_eval (α - ε) (β + ε) γ (by linarith)).1] at hLA_nonneg
      rw [(hL_eval (α + ε) (β - ε) γ (by linarith)).2.1] at hLB_nonneg
      rw [(hL_eval (α + ε) β (γ - ε) (by linarith)).2.2] at hLC_nonneg
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · intro hA hB hC
      have hConvSq : Convex ℝ (closedSquare2 1) := by
        intro x hx y hy a b ha hb hab
        rcases abs_le.mp hx.1 with ⟨hx1_lo, hx1_hi⟩
        rcases abs_le.mp hx.2 with ⟨hx2_lo, hx2_hi⟩
        rcases abs_le.mp hy.1 with ⟨hy1_lo, hy1_hi⟩
        rcases abs_le.mp hy.2 with ⟨hy2_lo, hy2_hi⟩
        refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
      have hSubSq : ({A, B, C} : Set (ℝ × ℝ)) ⊆ closedSquare2 1 := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact hA
        · exact hB
        · exact hC
      let q_hat : ℝ × ℝ := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      have hq_mem : q_hat ∈ triHull2D (A, B, C) :=
        (hClause1 A B C q_hat).mpr ⟨1 / 3, 1 / 3, 1 / 3,
          by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
      rcases abs_le.mp hA.1 with ⟨hA1_lo, hA1_hi⟩
      rcases abs_le.mp hA.2 with ⟨hA2_lo, hA2_hi⟩
      rcases abs_le.mp hB.1 with ⟨hB1_lo, hB1_hi⟩
      rcases abs_le.mp hB.2 with ⟨hB2_lo, hB2_hi⟩
      rcases abs_le.mp hC.1 with ⟨hC1_lo, hC1_hi⟩
      rcases abs_le.mp hC.2 with ⟨hC2_lo, hC2_hi⟩
      refine ⟨convexHull_min hSubSq hConvSq, hq_mem,
        max_lt_iff.mpr ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩⟩
      · by_contra hle
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hle
        have hBA1 : B.1 - A.1 = 0 := by linarith
        have hCA1 : C.1 - A.1 = 0 := by linarith
        have hD0 : D = 0 := by dsimp [D, det2D]; rw [hBA1, hCA1]; ring
        linarith
      · by_contra hle
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hle
        have hBA1 : B.1 - A.1 = 0 := by linarith
        have hCA1 : C.1 - A.1 = 0 := by linarith
        have hD0 : D = 0 := by dsimp [D, det2D]; rw [hBA1, hCA1]; ring
        linarith
      · by_contra hle
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hle
        have hBA2 : B.2 - A.2 = 0 := by linarith
        have hCA2 : C.2 - A.2 = 0 := by linarith
        have hD0 : D = 0 := by dsimp [D, det2D]; rw [hBA2, hCA2]; ring
        linarith
      · by_contra hle
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hle
        have hBA2 : B.2 - A.2 = 0 := by linarith
        have hCA2 : C.2 - A.2 = 0 := by linarith
        have hD0 : D = 0 := by dsimp [D, det2D]; rw [hBA2, hCA2]; ring
        linarith

  have hClause5 : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      (∀ p₀ ∈ triHull2D T, ∀ δ : ℝ, 0 < δ →
        ∃ p₁ ∈ triHull2D T, dist p₁ p₀ < δ ∧ p₁ ≠ p₀) ∧
      (∀ q₀ ∈ triHull2D T, ∀ q₁ ∈ triHull2D T, q₀ ≠ q₁ → ∀ δ : ℝ, 0 < δ →
        let p_mid := (1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁
        ∃ p₂ ∈ triHull2D T, dist p₂ p_mid < δ ∧
          ∀ θ : ℝ, p₂ ≠ (1 - θ) • q₀ + θ • q₁) := by
    intro T hDT
    let A : ℝ × ℝ := T.1
    let B : ℝ × ℝ := T.2.1
    let C : ℝ × ℝ := T.2.2
    have hConvT : Convex ℝ (triHull2D T) :=
      convex_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))
    have hA_in : A ∈ triHull2D T :=
      subset_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) (by simp [A])
    have hB_in : B ∈ triHull2D T :=
      subset_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) (by simp [B])
    have hC_in : C ∈ triHull2D T :=
      subset_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) (by simp [C])
    have hRayStep : ∀ (x P : ℝ × ℝ) (δ : ℝ),
        x ∈ triHull2D T → P ∈ triHull2D T → 0 < δ →
        ∃ ε : ℝ, 0 < ε ∧
          let y := (1 - ε) • x + ε • P
          y ∈ triHull2D T ∧ dist y x < δ := by
      intro x P δ hx hP hδ
      let K : ℝ := 2 * (dist P x + 1)
      have hK_pos : 0 < K := by dsimp [K]; linarith [dist_nonneg (x := P) (y := x)]
      let ε : ℝ := min (1 / 2) (δ / K)
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ hK_pos)
      have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
      have hε_le_div : ε ≤ δ / K := min_le_right _ _
      have hεK : ε * K ≤ δ := (le_div_iff₀ hK_pos).mp hε_le_div
      let y : ℝ × ℝ := (1 - ε) • x + ε • P
      have hy_mem : y ∈ triHull2D T :=
        hConvT hx hP (by linarith) (le_of_lt hε_pos) (by ring)
      have hy_sub : y - x = ε • (P - x) := by ext <;> simp [y] <;> ring
      have hy_dist : dist y x = ε * dist P x := by
        rw [dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos), ← dist_eq_norm]
      have hprod_nonneg : 0 ≤ ε * dist P x :=
        mul_nonneg (le_of_lt hε_pos) dist_nonneg
      refine ⟨ε, hε_pos, hy_mem, ?_⟩
      rw [hy_dist]
      dsimp [K] at hεK
      linarith
    refine ⟨?_, ?_⟩
    · intro p₀ hp₀ δ hδ
      have hBA : B ≠ A := by
        intro hEq
        have h0 : det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by
          change det2D (B - A) (C - A) = 0
          rw [hEq, sub_self]
          simp [det2D]
        linarith
      let P : ℝ × ℝ := if p₀ = A then B else A
      have hP_in : P ∈ triHull2D T := by
        dsimp [P]; split_ifs <;> [exact hB_in; exact hA_in]
      have hP_ne : P ≠ p₀ := by
        dsimp [P]
        split_ifs with h
        · rw [h]; exact hBA
        · exact Ne.symm h
      obtain ⟨ε, hε_pos, hp₁_in, hp₁_dist⟩ := hRayStep p₀ P δ hp₀ hP_in hδ
      let p₁ : ℝ × ℝ := (1 - ε) • p₀ + ε • P
      refine ⟨p₁, hp₁_in, hp₁_dist, ?_⟩
      intro heq
      have hsub : p₁ - p₀ = ε • (P - p₀) := by ext <;> simp [p₁] <;> ring
      rw [heq, sub_self] at hsub
      rcases smul_eq_zero.mp hsub.symm with hε0 | hP0
      · linarith
      · exact hP_ne (sub_eq_zero.mp hP0)
    · intro q₀ hq₀ q₁ hq₁ hne_q δ hδ
      dsimp only
      let p_mid : ℝ × ℝ := (1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁
      have hmid_in : p_mid ∈ triHull2D T :=
        hConvT hq₀ hq₁ (by norm_num) (by norm_num) (by norm_num)
      let u : ℝ × ℝ := q₁ - q₀
      have hex_vert : det2D u (A - q₀) ≠ 0 ∨ det2D u (B - q₀) ≠ 0 ∨ det2D u (C - q₀) ≠ 0 := by
        by_contra hall
        have hA0 : det2D u (A - q₀) = 0 := by_contra fun h => hall (Or.inl h)
        have hB0 : det2D u (B - q₀) = 0 := by_contra fun h => hall (Or.inr (Or.inl h))
        have hC0 : det2D u (C - q₀) = 0 := by_contra fun h => hall (Or.inr (Or.inr h))
        let D : ℝ := det2D (B - A) (C - A)
        have hD_pos : 0 < D := hDT
        have hu1D : u.1 * D =
            (B.1 - A.1) * (det2D u (C - q₀) - det2D u (A - q₀)) -
            (C.1 - A.1) * (det2D u (B - q₀) - det2D u (A - q₀)) := by
          dsimp [u, D, det2D]; ring
        have hu2D : u.2 * D =
            (B.2 - A.2) * (det2D u (C - q₀) - det2D u (A - q₀)) -
            (C.2 - A.2) * (det2D u (B - q₀) - det2D u (A - q₀)) := by
          dsimp [u, D, det2D]; ring
        rw [hA0, hB0, hC0] at hu1D hu2D
        have hu1 : u.1 = 0 := by nlinarith
        have hu2 : u.2 = 0 := by nlinarith
        apply hne_q
        ext
        · dsimp [u] at hu1; linarith
        · dsimp [u] at hu2; linarith
      have hexP : ∃ P ∈ triHull2D T, det2D u (P - q₀) ≠ 0 := by
        rcases hex_vert with hA | hB | hC
        · exact ⟨A, hA_in, hA⟩
        · exact ⟨B, hB_in, hB⟩
        · exact ⟨C, hC_in, hC⟩
      obtain ⟨P, hP_in, hP_det⟩ := hexP
      obtain ⟨ε, hε_pos, hp₂_in, hp₂_dist⟩ := hRayStep p_mid P δ hmid_in hP_in hδ
      let p₂ : ℝ × ℝ := (1 - ε) • p_mid + ε • P
      refine ⟨p₂, hp₂_in, hp₂_dist, ?_⟩
      intro θ hθ
      have hdet1 : det2D u (p₂ - q₀) = ε * det2D u (P - q₀) := by
        dsimp [p₂, p_mid, u, det2D]
        ring
      have hdet2 : det2D u (p₂ - q₀) = 0 := by
        rw [hθ]
        dsimp [u, det2D]
        ring
      rw [hdet2] at hdet1
      rcases mul_eq_zero.mp hdet1.symm with hε0 | hP0
      · linarith
      · exact hP_det hP0

  exact ⟨hClause1, hClause2, hClause3, hClause4, hClause5⟩


theorem cut_disk_simplex_dim_bounds_and_extension : PlanarTriHullToolkitProp →
    ∀ (K K_cut : CombMan3)
      (ι_cut : (Fin K_cut.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (Ψ_cut : (Fin K.n → ℝ) → (Fin K_cut.n → ℝ)),
      Set.MapsTo ι_cut K_cut.carrier K.carrier →
      Set.MapsTo Ψ_cut K.carrier K_cut.carrier →
      (∀ w ∈ K_cut.carrier, Ψ_cut (ι_cut w) = w) →
      (∀ z ∈ K.carrier, ι_cut (Ψ_cut z) = z) →
      ∀ (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (g : ℝ × ℝ → (Fin K.n → ℝ)),
        IsSquareTri2 tris →
        ContinuousOn g (closedSquare2 1) →
        Set.InjOn g (closedSquare2 1) →
        Set.MapsTo g (closedSquare2 1) K.carrier →
        (∀ T ∈ tris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn g A (triHull2D T)) →
        (∀ t_cut ∈ K_cut.tets,
          ∀ w ∈ simplexCarrier K_cut.n (tetFinset t_cut),
          ∀ T ∈ tris,
            ι_cut w ∈ g '' (triHull2D T) →
            ∀ x ∈ tetFinset t_cut, 0 < w x →
              ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T)) →
        (∀ s : Finset (Fin K_cut.n),
          ∀ T ∈ tris,
            (∀ x ∈ s, ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T)) →
            ι_cut '' (simplexCarrier K_cut.n s) ⊆ g '' (triHull2D T)) →
        ∀ s : Finset (Fin K_cut.n),
          K_cut.isSimplexOf s →
          ι_cut (simpBarycenter K_cut.n s) ∈ g '' (closedSquare2 1) →
          s.card ≤ 3 ∧
          ∃ (s₃ : Finset (Fin K_cut.n)) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
            T ∈ tris ∧
            K_cut.isSimplexOf s₃ ∧
            s₃.card = 3 ∧
            s ⊆ s₃ ∧
            ι_cut '' (simplexCarrier K_cut.n s₃) ⊆ g '' (triHull2D T) :=
by
  classical
  intro hTK K K_cut ι_cut Ψ_cut hMaps_ι hMaps_Ψ hLeft hRight tris g
    hTri hCont_g hInj_g hMaps_g hAff_g hSuppSub hSimpConv s hs_simp hBary_img

  have hVertEval : ∀ (u i : Fin K_cut.n),
      simpBarycenter K_cut.n {u} i = if i = u then 1 else 0 := by
    intro u i
    simp [simpBarycenter]

  have hBary_mem_simp : ∀ (s₀ f : Finset (Fin K_cut.n)),
      s₀.Nonempty → s₀ ⊆ f → simpBarycenter K_cut.n s₀ ∈ simplexCarrier K_cut.n f := by
    intro s₀ f hs₀_ne hs₀_sub
    have hs₀_pos : (0 : ℝ) < (s₀.card : ℝ) := Nat.cast_pos.mpr hs₀_ne.card_pos
    refine ⟨?_, ?_, ?_⟩
    · intro i
       
      simp only [simpBarycenter]
      split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hs₀_pos)
      · exact le_rfl
    · simp only [simpBarycenter]
      rw [← Finset.sum_subset (Finset.subset_univ s₀) (fun i _ hi => by simp [hi])]
      have hcongr : ∑ x ∈ s₀, (if x ∈ s₀ then (1 : ℝ) / (s₀.card : ℝ) else 0) =
          ∑ _x ∈ s₀, (1 : ℝ) / (s₀.card : ℝ) :=
        Finset.sum_congr rfl (fun x hx => by simp [hx])
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hs₀_pos)]
    · intro i hi_not
      have hi_not_s₀ : i ∉ s₀ := fun hi_s₀ => hi_not (hs₀_sub hi_s₀)
      simp [simpBarycenter, hi_not_s₀]

  have hTriSubSq : ∀ T' ∈ tris, triHull2D T' ⊆ closedSquare2 1 := by
    intro T' hT' p hp
    rw [hTri.2.2]
    exact ⟨T', hT', hp⟩

  have hTetCard4 : ∀ t : Fin K_cut.n × Fin K_cut.n × Fin K_cut.n × Fin K_cut.n,
      (tetFinset t).card ≤ 4 := by
    intro t
    dsimp only [tetFinset]
    calc ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K_cut.n)).card
        ≤ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K_cut.n)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({t.2.2.1, t.2.2.2} : Finset (Fin K_cut.n)).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ((({t.2.2.2} : Finset (Fin K_cut.n)).card + 1) + 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp

  rcases hs_simp with ⟨hs_ne, t_cut, ht_cut, hs_sub⟩
  have hs_simp' : K_cut.isSimplexOf s := ⟨hs_ne, t_cut, ht_cut, hs_sub⟩
  have hs_ge1 : 1 ≤ s.card := hs_ne.card_pos
  have hs_le4 : s.card ≤ 4 := le_trans (Finset.card_le_card hs_sub) (hTetCard4 t_cut)

  rcases hBary_img with ⟨p_s, hp_s_sq, hgp_s⟩
  have hp_s_ex : ∃ T ∈ tris, p_s ∈ triHull2D T := by
    rw [hTri.2.2] at hp_s_sq
    exact hp_s_sq
  obtain ⟨T, hT_mem, hp_s_T⟩ := hp_s_ex
  obtain ⟨A_T, hEq_T⟩ := hAff_g T hT_mem

  have hx_in_T : ∀ x ∈ s, ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T) := by
    intro x hx
    have hb_mem : simpBarycenter K_cut.n s ∈ simplexCarrier K_cut.n (tetFinset t_cut) :=
      hBary_mem_simp s (tetFinset t_cut) hs_ne hs_sub
    have hb_img : ι_cut (simpBarycenter K_cut.n s) ∈ g '' (triHull2D T) :=
      ⟨p_s, hp_s_T, hgp_s⟩
    have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ge1
    apply hSuppSub t_cut ht_cut (simpBarycenter K_cut.n s) hb_mem T hT_mem hb_img x (hs_sub hx)
    simp only [simpBarycenter, hx, ↓reduceIte]
    exact div_pos zero_lt_one hs_pos

  
  have hPull4 : ∀ {x₀ x₁ x₂ x₃ : Fin K_cut.n} {q₀ q₁ q₂ q₃ : ℝ × ℝ}
      (hx₀ : x₀ ∈ tetFinset t_cut) (hx₁ : x₁ ∈ tetFinset t_cut)
      (hx₂ : x₂ ∈ tetFinset t_cut) (hx₃ : x₃ ∈ tetFinset t_cut)
      (hq₀ : q₀ ∈ triHull2D T) (hq₁ : q₁ ∈ triHull2D T)
      (hq₂ : q₂ ∈ triHull2D T) (hq₃ : q₃ ∈ triHull2D T)
      (hg₀ : g q₀ = ι_cut (simpBarycenter K_cut.n {x₀}))
      (hg₁ : g q₁ = ι_cut (simpBarycenter K_cut.n {x₁}))
      (hg₂ : g q₂ = ι_cut (simpBarycenter K_cut.n {x₂}))
      (hg₃ : g q₃ = ι_cut (simpBarycenter K_cut.n {x₃}))
      {c₀ c₁ c₂ c₃ : ℝ},
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
      Ψ_cut (g (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + c₃ • q₃)) =
        c₀ • simpBarycenter K_cut.n {x₀} + c₁ • simpBarycenter K_cut.n {x₁} +
          c₂ • simpBarycenter K_cut.n {x₂} + c₃ • simpBarycenter K_cut.n {x₃} := by
    intro x₀ x₁ x₂ x₃ q₀ q₁ q₂ q₃ hx₀ hx₁ hx₂ hx₃ hq₀ hq₁ hq₂ hq₃ hg₀ hg₁ hg₂ hg₃
      c₀ c₁ c₂ c₃ hc₀ hc₁ hc₂ hc₃ hsum
    let p : ℝ × ℝ := c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + c₃ • q₃
    let w_fn : Fin 4 → ℝ := fun i =>
      match i.val with
      | 0 => c₀
      | 1 => c₁
      | 2 => c₂
      | _ => c₃
    let z_fn : Fin 4 → ℝ × ℝ := fun i =>
      match i.val with
      | 0 => q₀
      | 1 => q₁
      | 2 => q₂
      | _ => q₃
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w_fn i := by
      intro i _
      fin_cases i <;> dsimp [w_fn] <;> assumption
    have hw_sum1 : ∑ i ∈ (Finset.univ : Finset (Fin 4)), w_fn i = 1 := by
      rw [Fin.sum_univ_four]
      exact hsum
    have hz_mem : ∀ i ∈ (Finset.univ : Finset (Fin 4)), z_fn i ∈ triHull2D T := by
      intro i _
      fin_cases i <;> dsimp [z_fn] <;> assumption
    have hp_T : p ∈ triHull2D T := by
      have hmem := (convex_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))).sum_mem
        hw_nonneg hw_sum1 hz_mem
      rw [Fin.sum_univ_four] at hmem
      exact hmem
    have hc₀_eq : c₀ = 1 - c₁ - c₂ - c₃ := by linarith
    have hp_sub : p -ᵥ q₀ = c₁ • (q₁ -ᵥ q₀) + c₂ • (q₂ -ᵥ q₀) + c₃ • (q₃ -ᵥ q₀) := by
      change p - q₀ = c₁ • (q₁ - q₀) + c₂ • (q₂ - q₀) + c₃ • (q₃ - q₀)
      ext
      · dsimp [p]; rw [hc₀_eq]; ring
      · dsimp [p]; rw [hc₀_eq]; ring
    have hA_vsub : A_T p - A_T q₀ =
        c₁ • (A_T q₁ - A_T q₀) + c₂ • (A_T q₂ - A_T q₀) + c₃ • (A_T q₃ - A_T q₀) := by
      change A_T p -ᵥ A_T q₀ =
        c₁ • (A_T q₁ -ᵥ A_T q₀) + c₂ • (A_T q₂ -ᵥ A_T q₀) + c₃ • (A_T q₃ -ᵥ A_T q₀)
      rw [← AffineMap.linear_apply_vsub, hp_sub, map_add, map_add, map_smul, map_smul, map_smul,
        AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub]
    have hA_eq : A_T p = c₀ • A_T q₀ + c₁ • A_T q₁ + c₂ • A_T q₂ + c₃ • A_T q₃ := by
      ext i
      have hi := congr_fun hA_vsub i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [hc₀_eq]
      linarith
    let w_c : Fin K_cut.n → ℝ :=
      c₀ • simpBarycenter K_cut.n {x₀} + c₁ • simpBarycenter K_cut.n {x₁} +
        c₂ • simpBarycenter K_cut.n {x₂} + c₃ • simpBarycenter K_cut.n {x₃}
    have hgp_eq : g p = ι_cut w_c := by
      rw [hEq_T hp_T, hA_eq, ← hEq_T hq₀, ← hEq_T hq₁, ← hEq_T hq₂, ← hEq_T hq₃,
        hg₀, hg₁, hg₂, hg₃]
      dsimp only [w_c]
      simp only [map_add, map_smul]
    have he₀ := hBary_mem_simp {x₀} (tetFinset t_cut) (Finset.singleton_nonempty x₀)
      (Finset.singleton_subset_iff.mpr hx₀)
    have he₁ := hBary_mem_simp {x₁} (tetFinset t_cut) (Finset.singleton_nonempty x₁)
      (Finset.singleton_subset_iff.mpr hx₁)
    have he₂ := hBary_mem_simp {x₂} (tetFinset t_cut) (Finset.singleton_nonempty x₂)
      (Finset.singleton_subset_iff.mpr hx₂)
    have he₃ := hBary_mem_simp {x₃} (tetFinset t_cut) (Finset.singleton_nonempty x₃)
      (Finset.singleton_subset_iff.mpr hx₃)
    have hw_c_carrier : w_c ∈ K_cut.carrier := by
      refine ⟨t_cut, ht_cut, ?_, ?_, ?_⟩
      · intro i
        dsimp only [w_c]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hc₀ (he₀.1 i))
          (mul_nonneg hc₁ (he₁.1 i))) (mul_nonneg hc₂ (he₂.1 i))) (mul_nonneg hc₃ (he₃.1 i))
      · dsimp only [w_c]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, he₀.2.1, he₁.2.1, he₂.2.1, he₃.2.1, mul_one]
        exact hsum
      · intro i hi_not
        dsimp only [w_c]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          he₀.2.2 i hi_not, he₁.2.2 i hi_not, he₂.2.2 i hi_not, he₃.2.2 i hi_not,
          mul_zero, add_zero]
    change Ψ_cut (g p) = w_c
    rw [hgp_eq]
    exact hLeft w_c hw_c_carrier

  have hs_ne4 : s.card ≠ 4 := by
    intro hs4
    obtain ⟨x₃, hx₃_s⟩ := hs_ne
    have hs_er3 : (s.erase x₃).card = 3 := by
      rw [Finset.card_erase_of_mem hx₃_s, hs4]
    obtain ⟨x₀, x₁, x₂, hx01, hx02, hx12, her_eq⟩ := Finset.card_eq_three.mp hs_er3
    have hx₀_er : x₀ ∈ s.erase x₃ := by rw [her_eq]; simp
    have hx₁_er : x₁ ∈ s.erase x₃ := by rw [her_eq]; simp
    have hx₂_er : x₂ ∈ s.erase x₃ := by rw [her_eq]; simp
    obtain ⟨hx03, hx₀_s⟩ := Finset.mem_erase.mp hx₀_er
    obtain ⟨hx13, hx₁_s⟩ := Finset.mem_erase.mp hx₁_er
    obtain ⟨hx23, hx₂_s⟩ := Finset.mem_erase.mp hx₂_er
    obtain ⟨q₀, hq₀_T, hgq₀⟩ := hx_in_T x₀ hx₀_s
    obtain ⟨q₁, hq₁_T, hgq₁⟩ := hx_in_T x₁ hx₁_s
    obtain ⟨q₂, hq₂_T, hgq₂⟩ := hx_in_T x₂ hx₂_s
    obtain ⟨q₃, hq₃_T, hgq₃⟩ := hx_in_T x₃ hx₃_s
    by_cases hdet0 : det2D (q₁ - q₀) (q₂ - q₀) = 0
    · obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hne, hq_eq3⟩ := hTK.2.1 q₀ q₁ q₂ hdet0
      have hq_eq4 :
          α • q₀ + β • q₁ + γ • q₂ + (0 : ℝ) • q₃ =
            (1 / 3 : ℝ) • q₀ + (1 / 3 : ℝ) • q₁ + (1 / 3 : ℝ) • q₂ + (0 : ℝ) • q₃ := by
        simp only [zero_smul, add_zero]
        exact hq_eq3
      have hpull_lhs := hPull4 (hs_sub hx₀_s) (hs_sub hx₁_s) (hs_sub hx₂_s) (hs_sub hx₃_s)
        hq₀_T hq₁_T hq₂_T hq₃_T hgq₀ hgq₁ hgq₂ hgq₃ hα hβ hγ le_rfl (by linarith)
      have hpull_rhs := hPull4 (hs_sub hx₀_s) (hs_sub hx₁_s) (hs_sub hx₂_s) (hs_sub hx₃_s)
        hq₀_T hq₁_T hq₂_T hq₃_T hgq₀ hgq₁ hgq₂ hgq₃
        (show (0 : ℝ) ≤ 1 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        (show (0 : ℝ) ≤ 1 / 3 by norm_num) le_rfl (by norm_num)
      have hw_eq :
          α • simpBarycenter K_cut.n {x₀} + β • simpBarycenter K_cut.n {x₁} +
            γ • simpBarycenter K_cut.n {x₂} + (0 : ℝ) • simpBarycenter K_cut.n {x₃} =
          (1 / 3 : ℝ) • simpBarycenter K_cut.n {x₀} + (1 / 3 : ℝ) • simpBarycenter K_cut.n {x₁} +
            (1 / 3 : ℝ) • simpBarycenter K_cut.n {x₂} + (0 : ℝ) • simpBarycenter K_cut.n {x₃} := by
        rw [← hpull_lhs, hq_eq4, hpull_rhs]
      have hα_eq : α = 1 / 3 := by
        have h := congr_fun hw_eq x₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
          ↓reduceIte, hx01, hx02, hx03] at h
        linarith
      have hβ_eq : β = 1 / 3 := by
        have h := congr_fun hw_eq x₁
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
          ↓reduceIte, hx01.symm, hx12, hx13] at h
        linarith
      have hγ_eq : γ = 1 / 3 := by
        have h := congr_fun hw_eq x₂
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
          ↓reduceIte, hx02.symm, hx12.symm, hx23] at h
        linarith
      rcases hne with h | h | h
      · exact h hα_eq
      · exact h hβ_eq
      · exact h hγ_eq
    · obtain ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hw_sum, hw3_ne, hq_eq4⟩ :=
        hTK.2.2.1 q₀ q₁ q₂ q₃ hdet0
      have hpull_lhs := hPull4 (hs_sub hx₀_s) (hs_sub hx₁_s) (hs_sub hx₂_s) (hs_sub hx₃_s)
        hq₀_T hq₁_T hq₂_T hq₃_T hgq₀ hgq₁ hgq₂ hgq₃ hw₀ hw₁ hw₂ hw₃ hw_sum
      have hpull_rhs := hPull4 (hs_sub hx₀_s) (hs_sub hx₁_s) (hs_sub hx₂_s) (hs_sub hx₃_s)
        hq₀_T hq₁_T hq₂_T hq₃_T hgq₀ hgq₁ hgq₂ hgq₃
        (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
      have hw_eq :
          w₀ • simpBarycenter K_cut.n {x₀} + w₁ • simpBarycenter K_cut.n {x₁} +
            w₂ • simpBarycenter K_cut.n {x₂} + w₃ • simpBarycenter K_cut.n {x₃} =
          (1 / 4 : ℝ) • simpBarycenter K_cut.n {x₀} + (1 / 4 : ℝ) • simpBarycenter K_cut.n {x₁} +
            (1 / 4 : ℝ) • simpBarycenter K_cut.n {x₂} + (1 / 4 : ℝ) • simpBarycenter K_cut.n {x₃} := by
        rw [← hpull_lhs, hq_eq4, hpull_rhs]
      have hw3_eq : w₃ = 1 / 4 := by
        have h := congr_fun hw_eq x₃
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
          ↓reduceIte, hx03.symm, hx13.symm, hx23.symm] at h
        linarith
      exact hw3_ne hw3_eq

  have hs_le3 : s.card ≤ 3 := by omega

  
  have hClosed_simp : ∀ f : Finset (Fin K_cut.n), IsClosed (simplexCarrier K_cut.n f) := by
    intro f
    have hEq : simplexCarrier K_cut.n f =
        ((⋂ i : Fin K_cut.n, {w : Fin K_cut.n → ℝ | 0 ≤ w i}) ∩
          {w : Fin K_cut.n → ℝ | ∑ i : Fin K_cut.n, w i = 1}) ∩
        (⋂ i : Fin K_cut.n, ⋂ (_ : i ∉ f), {w : Fin K_cut.n → ℝ | w i = 0}) := by
      ext w
      simp [simplexCarrier, and_assoc]
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_).inter ?_
    · exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const

  have hComp_cube : IsCompact (Set.univ.pi (fun _ : Fin K_cut.n => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)

  have hComp_simp : ∀ f : Finset (Fin K_cut.n), IsCompact (simplexCarrier K_cut.n f) := by
    intro f
    refine IsCompact.of_isClosed_subset hComp_cube (hClosed_simp f) ?_
    intro w hw i _
    have hle1 : w i ≤ 1 := by
      have hle_sum : w i ≤ ∑ j : Fin K_cut.n, w j :=
        Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      linarith [hw.2.1]
    exact ⟨hw.1 i, hle1⟩

  have hClosed_img : ∀ f : Finset (Fin K_cut.n),
      IsClosed (ι_cut '' (simplexCarrier K_cut.n f)) :=
    fun f => ((hComp_simp f).image ι_cut.continuous_of_finiteDimensional).isClosed

  let B_miss : Finset (Fin K_cut.n) → Set (Finset (Fin K_cut.n)) :=
    fun s₀ => {f | (∃ t' ∈ K_cut.tets, f ⊆ tetFinset t') ∧ ¬ (s₀ ⊆ f)}
  let F_miss : Finset (Fin K_cut.n) → Set (Fin K.n → ℝ) :=
    fun s₀ => ⋃ f ∈ B_miss s₀, ι_cut '' (simplexCarrier K_cut.n f)

  have hClosed_Fmiss : ∀ s₀ : Finset (Fin K_cut.n), IsClosed (F_miss s₀) :=
    fun s₀ => (B_miss s₀).toFinite.isClosed_biUnion (fun f _ => hClosed_img f)

  have hBary_not_Fmiss : ∀ s₀ : Finset (Fin K_cut.n),
      K_cut.isSimplexOf s₀ → ι_cut (simpBarycenter K_cut.n s₀) ∉ F_miss s₀ := by
    intro s₀ ⟨hs₀_ne, t₀, ht₀, hs₀_sub⟩ hmem
    simp only [F_miss, Set.mem_iUnion] at hmem
    rcases hmem with ⟨f, ⟨⟨t', ht', hf_sub⟩, hnot_sub⟩, w', hw'_f, hw'_eq⟩
    have hw'_carrier : w' ∈ K_cut.carrier := by
      refine ⟨t', ht', hw'_f.1, hw'_f.2.1, ?_⟩
      intro i hi_not
      exact hw'_f.2.2 i (fun hi_f => hi_not (hf_sub hi_f))
    have hb₀_carrier : simpBarycenter K_cut.n s₀ ∈ K_cut.carrier :=
      ⟨t₀, ht₀, hBary_mem_simp s₀ (tetFinset t₀) hs₀_ne hs₀_sub⟩
    have hw'_eq_b₀ : w' = simpBarycenter K_cut.n s₀ := by
      calc w' = Ψ_cut (ι_cut w') := (hLeft w' hw'_carrier).symm
        _ = Ψ_cut (ι_cut (simpBarycenter K_cut.n s₀)) := by rw [hw'_eq]
        _ = simpBarycenter K_cut.n s₀ := hLeft (simpBarycenter K_cut.n s₀) hb₀_carrier
    obtain ⟨x, hx_s₀, hx_not_f⟩ := Finset.not_subset.mp hnot_sub
    have hw'_x : w' x = 0 := hw'_f.2.2 x hx_not_f
    have hs₀_pos : (0 : ℝ) < (s₀.card : ℝ) := Nat.cast_pos.mpr hs₀_ne.card_pos
    have hb₀_x : 0 < simpBarycenter K_cut.n s₀ x := by
      simp only [simpBarycenter, hx_s₀, ↓reduceIte]
      exact div_pos zero_lt_one hs₀_pos
    rw [hw'_eq_b₀] at hw'_x
    linarith

  have hFmiss_ball : ∀ (s₀ : Finset (Fin K_cut.n)) (p₀ : ℝ × ℝ),
      K_cut.isSimplexOf s₀ →
      p₀ ∈ closedSquare2 1 →
      g p₀ = ι_cut (simpBarycenter K_cut.n s₀) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ p ∈ triHull2D T, dist p p₀ < δ →
          ∃ (t_p : Fin K_cut.n × Fin K_cut.n × Fin K_cut.n × Fin K_cut.n)
            (w_p : Fin K_cut.n → ℝ)
            (supp_p : Finset (Fin K_cut.n)),
            t_p ∈ K_cut.tets ∧
            supp_p ⊆ tetFinset t_p ∧
            s₀ ⊆ supp_p ∧
            w_p ∈ simplexCarrier K_cut.n supp_p ∧
            ι_cut w_p = g p ∧
            (∀ y ∈ supp_p, ι_cut (simpBarycenter K_cut.n {y}) ∈ g '' (triHull2D T)) := by
    intro s₀ p₀ hs₀_simp hp₀_sq hgp₀
    have hgp₀_compl : g p₀ ∈ (F_miss s₀)ᶜ := by
      rw [Set.mem_compl_iff, hgp₀]
      exact hBary_not_Fmiss s₀ hs₀_simp
    obtain ⟨ε, hε, hBall_ε⟩ :=
      Metric.isOpen_iff.mp (hClosed_Fmiss s₀).isOpen_compl (g p₀) hgp₀_compl
    obtain ⟨δ, hδ, hCont_δ⟩ :=
      Metric.continuousOn_iff.mp hCont_g p₀ hp₀_sq ε hε
    refine ⟨δ, hδ, ?_⟩
    intro p hp_T hdist
    have hp_sq : p ∈ closedSquare2 1 := hTriSubSq T hT_mem hp_T
    have hgp_not_Fmiss : g p ∉ F_miss s₀ := hBall_ε (hCont_δ p hp_sq hdist)
    have hgp_K : g p ∈ K.carrier := hMaps_g hp_sq
    let w_p : Fin K_cut.n → ℝ := Ψ_cut (g p)
    have hw_p_carrier : w_p ∈ K_cut.carrier := hMaps_Ψ hgp_K
    have hι_wp : ι_cut w_p = g p := hRight (g p) hgp_K
    rcases hw_p_carrier with ⟨t_p, ht_p, hw_p_tet⟩
    let supp_p : Finset (Fin K_cut.n) := (tetFinset t_p).filter (fun y => 0 < w_p y)
    have hsupp_sub_tet : supp_p ⊆ tetFinset t_p := Finset.filter_subset _ _
    have hw_p_supp : w_p ∈ simplexCarrier K_cut.n supp_p := by
      refine ⟨hw_p_tet.1, hw_p_tet.2.1, ?_⟩
      intro j hj_not
      by_cases hj_tet : j ∈ tetFinset t_p
      · have hnot_pos : ¬ (0 < w_p j) :=
          fun hpos => hj_not (Finset.mem_filter.mpr ⟨hj_tet, hpos⟩)
        linarith [hw_p_tet.1 j]
      · exact hw_p_tet.2.2 j hj_tet
    have hs₀_sub_supp : s₀ ⊆ supp_p := by
      by_contra hnot_sub
      have hsupp_B : supp_p ∈ B_miss s₀ := ⟨⟨t_p, ht_p, hsupp_sub_tet⟩, hnot_sub⟩
      have hgp_in : g p ∈ F_miss s₀ := by
        simp only [F_miss, Set.mem_iUnion]
        exact ⟨supp_p, hsupp_B, w_p, hw_p_supp, hι_wp⟩
      exact hgp_not_Fmiss hgp_in
    have hsupp_in_T : ∀ y ∈ supp_p,
        ι_cut (simpBarycenter K_cut.n {y}) ∈ g '' (triHull2D T) := by
      intro y hy
      obtain ⟨hy_tet, hy_pos⟩ := Finset.mem_filter.mp hy
      have hwp_img : ι_cut w_p ∈ g '' (triHull2D T) := ⟨p, hp_T, hι_wp.symm⟩
      exact hSuppSub t_p ht_p w_p hw_p_tet T hT_mem hwp_img y hy_tet hy_pos
    exact ⟨t_p, w_p, supp_p, ht_p, hsupp_sub_tet, hs₀_sub_supp, hw_p_supp, hι_wp, hsupp_in_T⟩

  
  have hdet_T : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hTri.1 T hT_mem
  obtain ⟨hRay1, hRay2⟩ := hTK.2.2.2.2 T hdet_T

  have hAff2 : ∀ (q₀ q₁ : ℝ × ℝ),
      q₀ ∈ triHull2D T → q₁ ∈ triHull2D T →
      ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        a • q₀ + b • q₁ ∈ triHull2D T ∧
        g (a • q₀ + b • q₁) = a • g q₀ + b • g q₁ := by
    intro q₀ q₁ hq₀ hq₁ a b ha hb hab
    let p := a • q₀ + b • q₁
    have hp_T : p ∈ triHull2D T :=
      (convex_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))) hq₀ hq₁ ha hb hab
    have ha_eq : a = 1 - b := by linarith
    have hp_sub : p -ᵥ q₀ = b • (q₁ -ᵥ q₀) := by
      change p - q₀ = b • (q₁ - q₀)
      ext
      · dsimp [p]; rw [ha_eq]; ring
      · dsimp [p]; rw [ha_eq]; ring
    have hA_vsub : A_T p - A_T q₀ = b • (A_T q₁ - A_T q₀) := by
      change A_T p -ᵥ A_T q₀ = b • (A_T q₁ -ᵥ A_T q₀)
      rw [← AffineMap.linear_apply_vsub, hp_sub, map_smul, AffineMap.linear_apply_vsub]
    have hA_eq : A_T p = a • A_T q₀ + b • A_T q₁ := by
      ext i
      have hi := congr_fun hA_vsub i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [ha_eq]
      linarith
    refine ⟨hp_T, ?_⟩
    rw [hEq_T hp_T, hA_eq, ← hEq_T hq₀, ← hEq_T hq₁]

  have hExt1to2 : ∀ s₁ : Finset (Fin K_cut.n),
      K_cut.isSimplexOf s₁ → s₁.card = 1 →
      (∀ x ∈ s₁, ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T)) →
      ∃ s₂ : Finset (Fin K_cut.n),
        K_cut.isSimplexOf s₂ ∧ s₂.card = 2 ∧ s₁ ⊆ s₂ ∧
        (∀ x ∈ s₂, ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T)) := by
    intro s₁ hs₁_simp hs₁_card hx₁_T
    obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.mp hs₁_card
    obtain ⟨p₀, hp₀_T, hgp₀⟩ := hx₁_T x₀ (Finset.mem_singleton_self x₀)
    obtain ⟨δ₁, hδ₁, hBall₁⟩ := hFmiss_ball {x₀} p₀ hs₁_simp (hTriSubSq T hT_mem hp₀_T) hgp₀
    obtain ⟨p₁, hp₁_T, hdist₁, hp₁_ne⟩ := hRay1 p₀ hp₀_T δ₁ hδ₁
    obtain ⟨t₁, w₁, supp₁, ht₁, hsupp₁_tet, hx₀_supp₁, hw₁_supp, hι_w₁, hsupp₁_T⟩ :=
      hBall₁ p₁ hp₁_T hdist₁
    have hnot_sub₁ : ¬ (supp₁ ⊆ {x₀}) := by
      intro hsub_cand
      have hw₁_zero : ∀ j : Fin K_cut.n, j ≠ x₀ → w₁ j = 0 := by
        intro j hj
        exact hw₁_supp.2.2 j (fun hj_s => hj (Finset.mem_singleton.mp (hsub_cand hj_s)))
      have hw₁_x₀ : w₁ x₀ = 1 := by
        have hsum1 : ∑ i : Fin K_cut.n, w₁ i = 1 := hw₁_supp.2.1
        rw [Finset.sum_eq_single x₀ (fun j _ hj => hw₁_zero j hj)
          (fun h => absurd (Finset.mem_univ x₀) h)] at hsum1
        exact hsum1
      have hw₁_eq_e : w₁ = simpBarycenter K_cut.n {x₀} := by
        ext j
        rw [hVertEval]
        split_ifs with hj
        · subst hj; exact hw₁_x₀
        · exact hw₁_zero j hj
      have hgp₁_eq : g p₁ = g p₀ := by
        rw [← hι_w₁, hw₁_eq_e, ← hgp₀]
      exact hp₁_ne (hInj_g (hTriSubSq T hT_mem hp₁_T) (hTriSubSq T hT_mem hp₀_T) hgp₁_eq)
    obtain ⟨x₁, hx₁_supp, hx₁_not⟩ := Finset.not_subset.mp hnot_sub₁
    refine ⟨insert x₁ {x₀}, ?_, ?_, Finset.subset_insert x₁ {x₀}, ?_⟩
    · refine ⟨Finset.insert_nonempty x₁ {x₀}, t₁, ht₁, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz₀
      · exact hsupp₁_tet hx₁_supp
      · exact hsupp₁_tet (hx₀_supp₁ hz₀)
    · rw [Finset.card_insert_of_notMem hx₁_not, Finset.card_singleton]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx₀
      · exact hsupp₁_T x hx₁_supp
      · exact hx₁_T x hx₀

  have hExt2to3 : ∀ s₂ : Finset (Fin K_cut.n),
      K_cut.isSimplexOf s₂ → s₂.card = 2 →
      (∀ x ∈ s₂, ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T)) →
      ∃ s₃ : Finset (Fin K_cut.n),
        K_cut.isSimplexOf s₃ ∧ s₃.card = 3 ∧ s₂ ⊆ s₃ ∧
        (∀ x ∈ s₃, ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T)) := by
    intro s₂ hs₂_simp hs₂_card hx₂_T
    obtain ⟨x₀, x₁, hx01, rfl⟩ := Finset.card_eq_two.mp hs₂_card
    obtain ⟨q₀, hq₀_T, hgq₀⟩ := hx₂_T x₀ (by simp)
    obtain ⟨q₁, hq₁_T, hgq₁⟩ := hx₂_T x₁ (by simp)
    have hq01 : q₀ ≠ q₁ := by
      intro hq_eq
      rcases hs₂_simp with ⟨_, t₂, ht₂, hs₂_sub⟩
      have he₀_car : simpBarycenter K_cut.n {x₀} ∈ K_cut.carrier :=
        ⟨t₂, ht₂, hBary_mem_simp {x₀} (tetFinset t₂) (Finset.singleton_nonempty x₀)
          (Finset.singleton_subset_iff.mpr (hs₂_sub (by simp)))⟩
      have he₁_car : simpBarycenter K_cut.n {x₁} ∈ K_cut.carrier :=
        ⟨t₂, ht₂, hBary_mem_simp {x₁} (tetFinset t₂) (Finset.singleton_nonempty x₁)
          (Finset.singleton_subset_iff.mpr (hs₂_sub (by simp)))⟩
      have hι_eq : ι_cut (simpBarycenter K_cut.n {x₀}) = ι_cut (simpBarycenter K_cut.n {x₁}) := by
        rw [← hgq₀, hq_eq, hgq₁]
      have he_eq : simpBarycenter K_cut.n {x₀} = simpBarycenter K_cut.n {x₁} := by
        calc simpBarycenter K_cut.n {x₀}
            = Ψ_cut (ι_cut (simpBarycenter K_cut.n {x₀})) := (hLeft _ he₀_car).symm
          _ = Ψ_cut (ι_cut (simpBarycenter K_cut.n {x₁})) := by rw [hι_eq]
          _ = simpBarycenter K_cut.n {x₁} := hLeft _ he₁_car
      have hval := congr_fun he_eq x₀
      simp only [hVertEval, ↓reduceIte, hx01] at hval
      norm_num at hval
    let p_mid : ℝ × ℝ := (1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁
    obtain ⟨hp_mid_T, hg_pmid_raw⟩ :=
      hAff2 q₀ q₁ hq₀_T hq₁_T (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hbary_pair :
        (1 / 2 : ℝ) • simpBarycenter K_cut.n {x₀} + (1 / 2 : ℝ) • simpBarycenter K_cut.n {x₁} =
          simpBarycenter K_cut.n {x₀, x₁} := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
        hs₂_card, Nat.cast_ofNat, Finset.mem_insert, Finset.mem_singleton]
      by_cases hj0 : j = x₀
      · subst hj0; simp [hx01]
      · by_cases hj1 : j = x₁
        · subst hj1; simp [hj0]
        · simp [hj0, hj1]
    have hgp_mid : g p_mid = ι_cut (simpBarycenter K_cut.n {x₀, x₁}) := by
      rw [hg_pmid_raw, hgq₀, hgq₁, ← map_smul, ← map_smul, ← map_add, hbary_pair]
    obtain ⟨δ₂, hδ₂, hBall₂⟩ :=
      hFmiss_ball {x₀, x₁} p_mid hs₂_simp (hTriSubSq T hT_mem hp_mid_T) hgp_mid
    obtain ⟨p₂, hp₂_T, hdist₂, hNotLine⟩ := hRay2 q₀ hq₀_T q₁ hq₁_T hq01 δ₂ hδ₂
    obtain ⟨t_p₂, w₂, supp₂, ht_p₂, hsupp₂_tet, hs₂_supp₂, hw₂_supp, hι_w₂, hsupp₂_T⟩ :=
      hBall₂ p₂ hp₂_T hdist₂
    have hnot_sub₂ : ¬ (supp₂ ⊆ {x₀, x₁}) := by
      intro hsub_cand
      have hw₂_out : ∀ j : Fin K_cut.n, j ∉ ({x₀, x₁} : Finset (Fin K_cut.n)) → w₂ j = 0 :=
        fun j hj => hw₂_supp.2.2 j (fun hj_s => hj (hsub_cand hj_s))
      have hsum_pair : w₂ x₀ + w₂ x₁ = 1 := by
        have hsum1 : ∑ i : Fin K_cut.n, w₂ i = 1 := hw₂_supp.2.1
        rw [← Finset.sum_subset (Finset.subset_univ ({x₀, x₁} : Finset (Fin K_cut.n)))
          (fun j _ hj => hw₂_out j hj), Finset.sum_pair hx01] at hsum1
        exact hsum1
      let θ : ℝ := w₂ x₁
      have hθ0 : 0 ≤ θ := hw₂_supp.1 x₁
      have h1θ_eq : w₂ x₀ = 1 - θ := by dsimp [θ]; linarith
      have h1θ0 : 0 ≤ 1 - θ := by linarith [hw₂_supp.1 x₀]
      have hw₂_eq_comb :
          w₂ = (1 - θ) • simpBarycenter K_cut.n {x₀} + θ • simpBarycenter K_cut.n {x₁} := by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval]
        by_cases hj0 : j = x₀
        · subst hj0
          simp only [↓reduceIte, hx01, mul_one, mul_zero, add_zero]
          exact h1θ_eq
        · by_cases hj1 : j = x₁
          · subst hj1
            simp only [hj0, ↓reduceIte, mul_zero, zero_add, mul_one]
            rfl
          · simp only [hj0, hj1, ↓reduceIte, mul_zero, add_zero]
            exact hw₂_out j (by simp [hj0, hj1])
      let q_θ : ℝ × ℝ := (1 - θ) • q₀ + θ • q₁
      obtain ⟨hq_θ_T, hg_qθ⟩ := hAff2 q₀ q₁ hq₀_T hq₁_T (1 - θ) θ h1θ0 hθ0 (by ring)
      have hg_eq : g p₂ = g q_θ := by
        rw [← hι_w₂, hw₂_eq_comb, map_add, map_smul, map_smul, ← hgq₀, ← hgq₁, ← hg_qθ]
      exact hNotLine θ (hInj_g (hTriSubSq T hT_mem hp₂_T) (hTriSubSq T hT_mem hq_θ_T) hg_eq)
    obtain ⟨x₂, hx₂_supp, hx₂_not⟩ := Finset.not_subset.mp hnot_sub₂
    refine ⟨insert x₂ {x₀, x₁}, ?_, ?_, Finset.subset_insert x₂ {x₀, x₁}, ?_⟩
    · refine ⟨Finset.insert_nonempty x₂ {x₀, x₁}, t_p₂, ht_p₂, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz₂
      · exact hsupp₂_tet hx₂_supp
      · exact hsupp₂_tet (hs₂_supp₂ hz₂)
    · rw [Finset.card_insert_of_notMem hx₂_not, hs₂_card]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx₂
      · exact hsupp₂_T x hx₂_supp
      · exact hx₂_T x hx₂

  refine ⟨hs_le3, ?_⟩
  interval_cases hcard : s.card
  · obtain ⟨s₂, hs₂_simp, hs₂_card, hs_sub₂, hx₂_T⟩ := hExt1to2 s hs_simp' hcard hx_in_T
    obtain ⟨s₃, hs₃_simp, hs₃_card, hs₂_sub₃, hx₃_T⟩ := hExt2to3 s₂ hs₂_simp hs₂_card hx₂_T
    exact ⟨s₃, T, hT_mem, hs₃_simp, hs₃_card, Set.Subset.trans hs_sub₂ hs₂_sub₃,
      hSimpConv s₃ T hT_mem hx₃_T⟩
  · obtain ⟨s₃, hs₃_simp, hs₃_card, hs_sub₃, hx₃_T⟩ := hExt2to3 s hs_simp' hcard hx_in_T
    exact ⟨s₃, T, hT_mem, hs₃_simp, hs₃_card, hs_sub₃, hSimpConv s₃ T hT_mem hx₃_T⟩
  · exact ⟨s, T, hT_mem, hs_simp', hcard, Set.Subset.rfl, hSimpConv s T hT_mem hx_in_T⟩


theorem barycentric_flag_three_fullness : ∀ (K₀ K₁ : CombMan3)
      (sdSimplex : Fin K₁.n → Finset (Fin K₀.n))
      (ι_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)),
      IsBarycentricFlagSubdiv K₀ K₁ sdSimplex ι_sd →
      ∀ (P : Finset (Fin K₀.n) → Prop) (DVerts : Finset (Fin K₁.n)),
        (∀ u : Fin K₁.n, u ∈ DVerts ↔ P (sdSimplex u)) →
        (∀ s s' : Finset (Fin K₀.n),
          K₀.isSimplexOf s → s'.Nonempty → s' ⊆ s → P s → P s') →
        (∀ s : Finset (Fin K₀.n), K₀.isSimplexOf s → P s → s.card ≤ 3) →
        (∀ s : Finset (Fin K₀.n),
          K₀.isSimplexOf s → P s →
          ∃ s₃ : Finset (Fin K₀.n),
            K₀.isSimplexOf s₃ ∧ s₃.card = 3 ∧ s ⊆ s₃ ∧ P s₃) →
        (∀ σ : Finset (Fin K₁.n),
          K₁.isSimplexOf σ → σ ⊆ DVerts →
          σ.card ≤ 3 ∧ ∃ u_max ∈ σ, ∀ u ∈ σ, sdSimplex u ⊆ sdSimplex u_max) ∧
        (∀ u ∈ DVerts,
          ∃ τ_set : Finset (Fin K₁.n),
            τ_set.card = 3 ∧ τ_set ⊆ DVerts ∧ K₁.isSimplexOf τ_set ∧ u ∈ τ_set) ∧
        (∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v → K₁.isSimplexOf {u, v} →
          ∃ τ_set : Finset (Fin K₁.n),
            τ_set.card = 3 ∧ τ_set ⊆ DVerts ∧ K₁.isSimplexOf τ_set ∧
              ({u, v} : Finset (Fin K₁.n)) ⊆ τ_set) :=
by
  intro K₀ K₁ sdSimplex ι_sd hFlag P DVerts hDV hP_down hP_le3 hP_ext3
  rcases hFlag with ⟨hInj, hSimp_u, hSurj, _hBary, hChain⟩
  have hSimp_down : ∀ {s s' : Finset (Fin K₀.n)},
      K₀.isSimplexOf s → s'.Nonempty → s' ⊆ s → K₀.isSimplexOf s' := by
    rintro s s' ⟨_, t, ht, hs_t⟩ hs'_ne hs'_sub
    exact ⟨hs'_ne, t, ht, Finset.Subset.trans hs'_sub hs_t⟩
  have hCard_pos : ∀ u : Fin K₁.n, 1 ≤ (sdSimplex u).card :=
    fun u => (hSimp_u u).1.card_pos
  have hCard_le3 : ∀ {u : Fin K₁.n}, u ∈ DVerts → (sdSimplex u).card ≤ 3 :=
    fun {u} hu => hP_le3 (sdSimplex u) (hSimp_u u) ((hDV u).mp hu)
  have hLiftChain3 : ∀ (c₁ c₂ c₃ : Finset (Fin K₀.n)),
      c₁.card = 1 → c₂.card = 2 → c₃.card = 3 →
      c₁ ⊆ c₂ → c₂ ⊆ c₃ → K₀.isSimplexOf c₃ → P c₃ →
      ∃ τ_set : Finset (Fin K₁.n),
        τ_set.card = 3 ∧ τ_set ⊆ DVerts ∧ K₁.isSimplexOf τ_set ∧
        (∀ z : Fin K₁.n,
          (sdSimplex z = c₁ ∨ sdSimplex z = c₂ ∨ sdSimplex z = c₃) → z ∈ τ_set) := by
    intro c₁ c₂ c₃ hc₁_card hc₂_card hc₃_card hc₁₂ hc₂₃ hc₃_simp hc₃_P
    have hc₁₃ : c₁ ⊆ c₃ := Finset.Subset.trans hc₁₂ hc₂₃
    have hc₁_ne : c₁.Nonempty := Finset.card_pos.mp (by omega)
    have hc₂_ne : c₂.Nonempty := Finset.card_pos.mp (by omega)
    have hc₁_simp : K₀.isSimplexOf c₁ := hSimp_down hc₃_simp hc₁_ne hc₁₃
    have hc₂_simp : K₀.isSimplexOf c₂ := hSimp_down hc₃_simp hc₂_ne hc₂₃
    have hc₁_P : P c₁ := hP_down c₃ c₁ hc₃_simp hc₁_ne hc₁₃ hc₃_P
    have hc₂_P : P c₂ := hP_down c₃ c₂ hc₃_simp hc₂_ne hc₂₃ hc₃_P
    obtain ⟨w₁, hw₁⟩ := hSurj c₁ hc₁_simp
    obtain ⟨w₂, hw₂⟩ := hSurj c₂ hc₂_simp
    obtain ⟨w₃, hw₃⟩ := hSurj c₃ hc₃_simp
    have hw₁₂ : w₁ ≠ w₂ := by
      intro h
      have hce : c₁.card = c₂.card := by rw [← hw₁, ← hw₂, h]
      omega
    have hw₁₃ : w₁ ≠ w₃ := by
      intro h
      have hce : c₁.card = c₃.card := by rw [← hw₁, ← hw₃, h]
      omega
    have hw₂₃ : w₂ ≠ w₃ := by
      intro h
      have hce : c₂.card = c₃.card := by rw [← hw₂, ← hw₃, h]
      omega
    refine ⟨({w₁, w₂, w₃} : Finset (Fin K₁.n)), ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hw₁₂, hw₁₃]),
          Finset.card_insert_of_notMem (by simp [hw₂₃]),
          Finset.card_singleton]
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h <;> rw [h]
      · exact (hDV w₁).mpr (by rwa [hw₁])
      · exact (hDV w₂).mpr (by rwa [hw₂])
      · exact (hDV w₃).mpr (by rwa [hw₃])
    · rw [hChain]
      refine ⟨⟨w₁, by simp⟩, ?_⟩
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact Or.inl Finset.Subset.rfl
      · rw [hw₁, hw₂]; exact Or.inl hc₁₂
      · rw [hw₁, hw₃]; exact Or.inl hc₁₃
      · rw [hw₂, hw₁]; exact Or.inr hc₁₂
      · exact Or.inl Finset.Subset.rfl
      · rw [hw₂, hw₃]; exact Or.inl hc₂₃
      · rw [hw₃, hw₁]; exact Or.inr hc₁₃
      · rw [hw₃, hw₂]; exact Or.inr hc₂₃
      · exact Or.inl Finset.Subset.rfl
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hz with h1 | h2 | h3
      · exact Or.inl (hInj (h1.trans hw₁.symm))
      · exact Or.inr (Or.inl (hInj (h2.trans hw₂.symm)))
      · exact Or.inr (Or.inr (hInj (h3.trans hw₃.symm)))
  have hOrderedEdge : ∀ (a b : Fin K₁.n),
      a ∈ DVerts → b ∈ DVerts → a ≠ b → sdSimplex a ⊆ sdSimplex b →
      ∃ τ_set : Finset (Fin K₁.n),
        τ_set.card = 3 ∧ τ_set ⊆ DVerts ∧ K₁.isSimplexOf τ_set ∧
        a ∈ τ_set ∧ b ∈ τ_set := by
    intro a b ha hb hab hab_sub
    have hsa_pos : 1 ≤ (sdSimplex a).card := hCard_pos a
    have hsb_le3 : (sdSimplex b).card ≤ 3 := hCard_le3 hb
    have hsa_le_sb : (sdSimplex a).card ≤ (sdSimplex b).card := Finset.card_le_card hab_sub
    have hsa_ne_sb : (sdSimplex a).card ≠ (sdSimplex b).card := by
      intro heq
      have hseq : sdSimplex a = sdSimplex b :=
        (Finset.subset_iff_eq_of_card_le (le_of_eq heq.symm)).mp hab_sub
      exact hab (hInj hseq)
    have hcases : ((sdSimplex a).card = 1 ∧ (sdSimplex b).card = 2) ∨
        ((sdSimplex a).card = 1 ∧ (sdSimplex b).card = 3) ∨
        ((sdSimplex a).card = 2 ∧ (sdSimplex b).card = 3) := by omega
    rcases hcases with ⟨ha1, hb2⟩ | ⟨ha1, hb3⟩ | ⟨ha2, hb3⟩
    · obtain ⟨s₃, hs₃_simp, hs₃_card, hsb_sub, hs₃_P⟩ :=
        hP_ext3 (sdSimplex b) (hSimp_u b) ((hDV b).mp hb)
      obtain ⟨τ_set, hc, hD, hS, hMem⟩ :=
        hLiftChain3 (sdSimplex a) (sdSimplex b) s₃ ha1 hb2 hs₃_card
          hab_sub hsb_sub hs₃_simp hs₃_P
      exact ⟨τ_set, hc, hD, hS, hMem a (Or.inl rfl), hMem b (Or.inr (Or.inl rfl))⟩
    · obtain ⟨x₁, hx₁_mem, hx₁_not⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card
          (show (sdSimplex a).card < (sdSimplex b).card by omega)
      let c₂ : Finset (Fin K₀.n) := insert x₁ (sdSimplex a)
      have hc₂_card : c₂.card = 2 := by
        dsimp only [c₂]
        rw [Finset.card_insert_of_notMem hx₁_not, ha1]
      have hac₂ : sdSimplex a ⊆ c₂ := Finset.subset_insert x₁ (sdSimplex a)
      have hc₂b : c₂ ⊆ sdSimplex b := Finset.insert_subset_iff.mpr ⟨hx₁_mem, hab_sub⟩
      obtain ⟨τ_set, hc, hD, hS, hMem⟩ :=
        hLiftChain3 (sdSimplex a) c₂ (sdSimplex b) ha1 hc₂_card hb3
          hac₂ hc₂b (hSimp_u b) ((hDV b).mp hb)
      exact ⟨τ_set, hc, hD, hS, hMem a (Or.inl rfl), hMem b (Or.inr (Or.inr rfl))⟩
    · obtain ⟨x₀, hx₀⟩ := (hSimp_u a).1
      let c₁ : Finset (Fin K₀.n) := {x₀}
      have hc₁_card : c₁.card = 1 := Finset.card_singleton x₀
      have hc₁a : c₁ ⊆ sdSimplex a := Finset.singleton_subset_iff.mpr hx₀
      obtain ⟨τ_set, hc, hD, hS, hMem⟩ :=
        hLiftChain3 c₁ (sdSimplex a) (sdSimplex b) hc₁_card ha2 hb3
          hc₁a hab_sub (hSimp_u b) ((hDV b).mp hb)
      exact ⟨τ_set, hc, hD, hS, hMem a (Or.inr (Or.inl rfl)), hMem b (Or.inr (Or.inr rfl))⟩
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ_simp hσ_sub
    obtain ⟨hσ_ne, hComp⟩ := (hChain σ).mp hσ_simp
    refine ⟨?_, ?_⟩
    · let rk : Fin K₁.n → ℕ := fun u => (sdSimplex u).card
      let T₃ : Finset ℕ := {1, 2, 3}
      have hT₃_card : T₃.card = 3 := by
        dsimp only [T₃]
        rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_insert_of_notMem (by simp),
            Finset.card_singleton]
      have hMaps : Set.MapsTo rk (σ : Set (Fin K₁.n)) (T₃ : Set ℕ) := by
        intro u hu
        rw [Finset.mem_coe] at hu ⊢
        have hpos : 1 ≤ rk u := hCard_pos u
        have hle3 : rk u ≤ 3 := hCard_le3 (hσ_sub hu)
        have hval : rk u = 1 ∨ rk u = 2 ∨ rk u = 3 := by omega
        dsimp only [T₃]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hval
      have hInjOn : Set.InjOn rk (σ : Set (Fin K₁.n)) := by
        intro a ha b hb hrk
        rw [Finset.mem_coe] at ha hb
        dsimp only [rk] at hrk
        rcases hComp a ha b hb with hab | hba
        · exact hInj ((Finset.subset_iff_eq_of_card_le (le_of_eq hrk.symm)).mp hab)
        · exact (hInj ((Finset.subset_iff_eq_of_card_le (le_of_eq hrk)).mp hba)).symm
      calc σ.card ≤ T₃.card := Finset.card_le_card_of_injOn rk hMaps hInjOn
        _ = 3 := hT₃_card
    · obtain ⟨u_max, hu_max, hMax⟩ :=
        Finset.exists_max_image σ (fun u => (sdSimplex u).card) hσ_ne
      refine ⟨u_max, hu_max, fun u hu => ?_⟩
      rcases hComp u hu u_max hu_max with hsub | hsup
      · exact hsub
      · have heq : sdSimplex u_max = sdSimplex u :=
          (Finset.subset_iff_eq_of_card_le (hMax u hu)).mp hsup
        rw [heq]
  · intro u hu
    have hs_pos : 1 ≤ (sdSimplex u).card := hCard_pos u
    have hs_le3 : (sdSimplex u).card ≤ 3 := hCard_le3 hu
    obtain ⟨s₃, hs₃_simp, hs₃_card, hs_sub, hs₃_P⟩ :=
      hP_ext3 (sdSimplex u) (hSimp_u u) ((hDV u).mp hu)
    have hcases : (sdSimplex u).card = 1 ∨ (sdSimplex u).card = 2 ∨ (sdSimplex u).card = 3 := by
      omega
    rcases hcases with hu1 | hu2 | hu3
    · obtain ⟨x₁, hx₁_mem, hx₁_not⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card
          (show (sdSimplex u).card < s₃.card by omega)
      let c₂ : Finset (Fin K₀.n) := insert x₁ (sdSimplex u)
      have hc₂_card : c₂.card = 2 := by
        dsimp only [c₂]
        rw [Finset.card_insert_of_notMem hx₁_not, hu1]
      have huc₂ : sdSimplex u ⊆ c₂ := Finset.subset_insert x₁ (sdSimplex u)
      have hc₂s₃ : c₂ ⊆ s₃ := Finset.insert_subset_iff.mpr ⟨hx₁_mem, hs_sub⟩
      obtain ⟨τ_set, hc, hD, hS, hMem⟩ :=
        hLiftChain3 (sdSimplex u) c₂ s₃ hu1 hc₂_card hs₃_card huc₂ hc₂s₃ hs₃_simp hs₃_P
      exact ⟨τ_set, hc, hD, hS, hMem u (Or.inl rfl)⟩
    · obtain ⟨x₀, hx₀⟩ := (hSimp_u u).1
      let c₁ : Finset (Fin K₀.n) := {x₀}
      have hc₁_card : c₁.card = 1 := Finset.card_singleton x₀
      have hc₁u : c₁ ⊆ sdSimplex u := Finset.singleton_subset_iff.mpr hx₀
      obtain ⟨τ_set, hc, hD, hS, hMem⟩ :=
        hLiftChain3 c₁ (sdSimplex u) s₃ hc₁_card hu2 hs₃_card hc₁u hs_sub hs₃_simp hs₃_P
      exact ⟨τ_set, hc, hD, hS, hMem u (Or.inr (Or.inl rfl))⟩
    · obtain ⟨x₀, x₁, x₂, hx01, _hx02, _hx12, hs_eq⟩ := Finset.card_eq_three.mp hu3
      let c₁ : Finset (Fin K₀.n) := {x₀}
      let c₂ : Finset (Fin K₀.n) := {x₀, x₁}
      have hc₁_card : c₁.card = 1 := Finset.card_singleton x₀
      have hc₂_card : c₂.card = 2 := by
        dsimp only [c₂]
        rw [Finset.card_insert_of_notMem (by simp [hx01]), Finset.card_singleton]
      have hc₁₂ : c₁ ⊆ c₂ := by
        intro y hy
        simp only [c₁, c₂, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        exact Or.inl hy
      have hc₂u : c₂ ⊆ sdSimplex u := by
        rw [hs_eq]
        intro y hy
        simp only [c₂, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      obtain ⟨τ_set, hc, hD, hS, hMem⟩ :=
        hLiftChain3 c₁ c₂ (sdSimplex u) hc₁_card hc₂_card hu3 hc₁₂ hc₂u
          (hSimp_u u) ((hDV u).mp hu)
      exact ⟨τ_set, hc, hD, hS, hMem u (Or.inr (Or.inr rfl))⟩
  · intro u hu v hv huv huv_simp
    obtain ⟨_, hComp⟩ := (hChain {u, v}).mp huv_simp
    rcases hComp u (by simp) v (by simp) with hsub | hsup
    · obtain ⟨τ_set, hc, hD, hS, hu_τ, hv_τ⟩ := hOrderedEdge u v hu hv huv hsub
      exact ⟨τ_set, hc, hD, hS,
        Finset.insert_subset_iff.mpr ⟨hu_τ, Finset.singleton_subset_iff.mpr hv_τ⟩⟩
    · obtain ⟨τ_set, hc, hD, hS, hv_τ, hu_τ⟩ := hOrderedEdge v u hv hu huv.symm hsup
      exact ⟨τ_set, hc, hD, hS,
        Finset.insert_subset_iff.mpr ⟨hu_τ, Finset.singleton_subset_iff.mpr hv_τ⟩⟩


theorem full_simplicial_disk_lift_from_sign_definite : ∀ (M : Set R3) (K : CombMan3),
      IsValidCombMan3 M K →
      ∀ (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (g : ℝ × ℝ → (Fin K.n → ℝ)),
        IsSquareTri2 tris →
        ContinuousOn g (closedSquare2 1) →
        Set.InjOn g (closedSquare2 1) →
        Set.MapsTo g (closedSquare2 1) K.carrier →
        (∀ T ∈ tris,
          (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn g A (triHull2D T)) ∧
          (∃ t ∈ K.tets, g '' (triHull2D T) ⊆ simplexCarrier K.n (tetFinset t))) →
        (∀ p ∈ closedSquare2 1, g p ∈ K.bdryCarrier ↔ max (|p.1|) (|p.2|) = 1) →
        ∃ diskPlanes : List (Fin K.n → ℝ),
          ∀ (M_grid : ℕ), 1 ≤ M_grid →
          ∀ (K_cut : CombMan3)
            (ι_cut : (Fin K_cut.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
            (Ψ_cut : (Fin K.n → ℝ) → (Fin K_cut.n → ℝ)),
            IsCarrierManifoldRefinement M K K_cut ι_cut Ψ_cut →
            IsSignDefiniteOnPlanes K K_cut ι_cut (diskPlanes ++ gridPlanes K.n M_grid) →
          ∀ (K₁ : CombMan3)
            (sdSimplex : Fin K₁.n → Finset (Fin K_cut.n))
            (ι_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K_cut.n → ℝ))
            (Ψ_sd : (Fin K_cut.n → ℝ) → (Fin K₁.n → ℝ)),
            IsCarrierManifoldRefinement M K_cut K₁ ι_sd Ψ_sd →
            IsBarycentricFlagSubdiv K_cut K₁ sdSimplex ι_sd →
            let ι₁ := ι_cut.comp ι_sd
            ∃ (DVerts : Finset (Fin K₁.n))
              (qPos : Fin K₁.n → ℝ × ℝ)
              (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
              (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ)),
              IsSquareTri2 (dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) ∧
              Set.InjOn qPos DVerts ∧
              (∀ u : Fin K₁.n, u ∈ DVerts ↔ ∃ τ ∈ dTris, u ∈ dTriFinset τ) ∧
              (∀ τ ∈ dTris, K₁.isSimplexOf (dTriFinset τ) ∧ ¬ K₁.isBdryFace (dTriFinset τ) ∧
                ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
                  g₁ (α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2) =
                    α • simpBarycenter K₁.n {τ.1} + β • simpBarycenter K₁.n {τ.2.1} +
                      γ • simpBarycenter K₁.n {τ.2.2}) ∧
              (∀ p ∈ closedSquare2 1, ι₁ (g₁ p) = g p) ∧
              (∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v → K₁.isSimplexOf {u, v} →
                ∃ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ) ∧
              (∀ s : Finset (Fin K₁.n), s.card = 3 → s ⊆ DVerts → K₁.isSimplexOf s →
                ∃ τ ∈ dTris, s = dTriFinset τ) ∧
              (∀ t₁ ∈ K₁.tets, ¬ (tetFinset t₁ ⊆ DVerts)) ∧
              (∀ u ∈ DVerts, (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f) ↔
                max (|(qPos u).1|) (|(qPos u).2|) = 1) ∧
              (∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
                (∃ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ) →
                ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ f) ↔
                  segment ℝ (qPos u) (qPos v) ⊆
                    {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1})) ∧
              (∀ u ∈ DVerts, ∀ w ∈ K₁.closedStar u, ∀ i : Fin K.n,
                |ι₁ w i - g (qPos u) i| ≤ 1 / (M_grid : ℝ)) :=
by
  classical
  intro M K hValid tris g hTri hCont_g hInj_g hMaps_g hAff_g hProp_g
  obtain ⟨diskPlanes, hCutAll⟩ :=
    disk_planes_cut_simplex_characterization M K hValid tris g hTri hInj_g hMaps_g hAff_g
  refine ⟨diskPlanes, ?_⟩
  intro M_grid hM_grid K_cut ι_cut Ψ_cut hRef_cut hSign_cut
    K₁ sdSimplex ι_sd Ψ_sd hRef_sd hFlag_sd
  dsimp only
  let ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := ι_cut.comp ι_sd
  obtain ⟨hSuppSub, hSimpConv, hGridMesh⟩ :=
    hCutAll M_grid hM_grid K_cut ι_cut Ψ_cut hRef_cut hSign_cut
  rcases hRef_cut with
    ⟨_, hMaps_ιcut, hMaps_Ψcut, hLeft_cut, hRight_cut, _, _, hBdry_cut⟩
  rcases hRef_sd with
    ⟨hValid_1, hMaps_ιsd, hMaps_Ψsd, hLeft_sd, hRight_sd, _, hSimp_sd, hBdry_sd⟩
  rcases hValid_1 with ⟨_, _, hVert_tet_1, hDet_pos_1, _⟩
  have hFlag_sd' : IsBarycentricFlagSubdiv K_cut K₁ sdSimplex ι_sd := hFlag_sd
  rcases hFlag_sd with ⟨_, hSimp_sd_u, _, hBary_sd, _⟩

  have hVertEval : ∀ (n : ℕ) (u i : Fin n),
      simpBarycenter n {u} i = if i = u then 1 else 0 := by
    intro n u i
    simp [simpBarycenter]

  have hBary_mem_simp : ∀ (n : ℕ) (s f : Finset (Fin n)),
      s.Nonempty → s ⊆ f → simpBarycenter n s ∈ simplexCarrier n f := by
    intro n s f hs_ne hs_sub
    have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [simpBarycenter]
      split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hs_pos)
      · exact le_rfl
    · simp only [simpBarycenter]
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [hi])]
      have hcongr : ∑ x ∈ s, (if x ∈ s then (1 : ℝ) / (s.card : ℝ) else 0) =
          ∑ _x ∈ s, (1 : ℝ) / (s.card : ℝ) :=
        Finset.sum_congr rfl (fun x hx => by simp [hx])
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hs_pos)]
    · intro i hi_not
      have hi_not_s : i ∉ s := fun hi_s => hi_not (hs_sub hi_s)
      simp [simpBarycenter, hi_not_s]

  have hConv3_mem_simp : ∀ (n : ℕ) (f : Finset (Fin n)) (u₀ u₁ u₂ : Fin n)
      (α β γ : ℝ),
      u₀ ∈ f → u₁ ∈ f → u₂ ∈ f →
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • simpBarycenter n {u₀} + β • simpBarycenter n {u₁} +
        γ • simpBarycenter n {u₂} ∈ simplexCarrier n f := by
    intro n f u₀ u₁ u₂ α β γ hu₀ hu₁ hu₂ hα hβ hγ hsum
    have he₀ := hBary_mem_simp n {u₀} f (Finset.singleton_nonempty u₀)
      (Finset.singleton_subset_iff.mpr hu₀)
    have he₁ := hBary_mem_simp n {u₁} f (Finset.singleton_nonempty u₁)
      (Finset.singleton_subset_iff.mpr hu₁)
    have he₂ := hBary_mem_simp n {u₂} f (Finset.singleton_nonempty u₂)
      (Finset.singleton_subset_iff.mpr hu₂)
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (mul_nonneg hα (he₀.1 i)) (mul_nonneg hβ (he₁.1 i)))
        (mul_nonneg hγ (he₂.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, he₀.2.1, he₁.2.1, he₂.2.1, mul_one]
      exact hsum
    · intro i hi_not
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        he₀.2.2 i hi_not, he₁.2.2 i hi_not, he₂.2.2 i hi_not, mul_zero, add_zero]

  have hVert_in_carrier_1 : ∀ u : Fin K₁.n, simpBarycenter K₁.n {u} ∈ K₁.carrier := by
    intro u
    obtain ⟨t₁, ht₁, hu_t₁⟩ := hVert_tet_1 u
    exact ⟨t₁, ht₁, hBary_mem_simp K₁.n {u} (tetFinset t₁)
      (Finset.singleton_nonempty u) (Finset.singleton_subset_iff.mpr hu_t₁)⟩

  have hTriSubSq : ∀ T ∈ tris, triHull2D T ⊆ closedSquare2 1 := by
    intro T hT p hp
    rw [hTri.2.2]
    exact ⟨T, hT, hp⟩

  have hInj_ι1 : Set.InjOn ι₁ K₁.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hEq_sd : ι_sd w₁ = ι_sd w₂ := by
      calc ι_sd w₁ = Ψ_cut (ι_cut (ι_sd w₁)) := (hLeft_cut (ι_sd w₁) (hMaps_ιsd hw₁)).symm
        _ = Ψ_cut (ι_cut (ι_sd w₂)) := by
            change Ψ_cut (ι₁ w₁) = Ψ_cut (ι₁ w₂)
            rw [hEq]
        _ = ι_sd w₂ := hLeft_cut (ι_sd w₂) (hMaps_ιsd hw₂)
    calc w₁ = Ψ_sd (ι_sd w₁) := (hLeft_sd w₁ hw₁).symm
      _ = Ψ_sd (ι_sd w₂) := by rw [hEq_sd]
      _ = w₂ := hLeft_sd w₂ hw₂

  let g₁ : ℝ × ℝ → (Fin K₁.n → ℝ) := fun p => Ψ_sd (Ψ_cut (g p))

  have hg1_mem : ∀ p ∈ closedSquare2 1, g₁ p ∈ K₁.carrier :=
    fun p hp => hMaps_Ψsd (hMaps_Ψcut (hMaps_g hp))

  have hLift_g : ∀ p ∈ closedSquare2 1, ι₁ (g₁ p) = g p := by
    intro p hp
    change ι_cut (ι_sd (Ψ_sd (Ψ_cut (g p)))) = g p
    rw [hRight_sd (Ψ_cut (g p)) (hMaps_Ψcut (hMaps_g hp)), hRight_cut (g p) (hMaps_g hp)]

  have hBdry_g1 : ∀ p ∈ closedSquare2 1,
      g₁ p ∈ K₁.bdryCarrier ↔ max (|p.1|) (|p.2|) = 1 := by
    intro p hp
    have h1 := (hBdry_sd (g₁ p) (hg1_mem p hp)).symm
    have h2 := (hBdry_cut (ι_sd (g₁ p)) (hMaps_ιsd (hg1_mem p hp))).symm
    change g₁ p ∈ K₁.bdryCarrier ↔ max (|p.1|) (|p.2|) = 1
    rw [h1, h2]
    change ι₁ (g₁ p) ∈ K.bdryCarrier ↔ max (|p.1|) (|p.2|) = 1
    rw [hLift_g p hp]
    exact hProp_g p hp

  let P : Finset (Fin K_cut.n) → Prop :=
    fun s => ι_cut (simpBarycenter K_cut.n s) ∈ g '' (closedSquare2 1)

  let DVerts : Finset (Fin K₁.n) :=
    Finset.univ.filter (fun u => ι₁ (simpBarycenter K₁.n {u}) ∈ g '' (closedSquare2 1))

  have hDVerts_P : ∀ u : Fin K₁.n, u ∈ DVerts ↔ P (sdSimplex u) := by
    intro u
    simp only [DVerts, P, Finset.mem_filter, Finset.mem_univ, true_and]
    change ι_cut (ι_sd (simpBarycenter K₁.n {u})) ∈ g '' (closedSquare2 1) ↔
      ι_cut (simpBarycenter K_cut.n (sdSimplex u)) ∈ g '' (closedSquare2 1)
    rw [hBary_sd u]

  let qPos : Fin K₁.n → ℝ × ℝ :=
    fun u => if hu : u ∈ DVerts then Classical.choose ((Finset.mem_filter.mp hu).2) else (0, 0)

  have hqPos_sq : ∀ u ∈ DVerts, qPos u ∈ closedSquare2 1 := by
    intro u hu
    simp only [qPos, hu, ↓reduceDIte]
    exact (Classical.choose_spec ((Finset.mem_filter.mp hu).2)).1

  have hqPos_g : ∀ u ∈ DVerts, g (qPos u) = ι₁ (simpBarycenter K₁.n {u}) := by
    intro u hu
    simp only [qPos, hu, ↓reduceDIte]
    exact (Classical.choose_spec ((Finset.mem_filter.mp hu).2)).2

  have hqPos_g1 : ∀ u ∈ DVerts, g₁ (qPos u) = simpBarycenter K₁.n {u} := by
    intro u hu
    apply hInj_ι1 (hg1_mem (qPos u) (hqPos_sq u hu)) (hVert_in_carrier_1 u)
    rw [hLift_g (qPos u) (hqPos_sq u hu), hqPos_g u hu]

  have hInj_qPos : Set.InjOn qPos DVerts := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hg_eq : simpBarycenter K₁.n {u₁} = simpBarycenter K₁.n {u₂} := by
      rw [← hqPos_g1 u₁ hu₁, hEq, hqPos_g1 u₂ hu₂]
    have hval := congr_fun hg_eq u₁
    by_contra hne
    simp only [hVertEval, ↓reduceIte, hne] at hval
    norm_num at hval

  have hBary_supp_T : ∀ (s : Finset (Fin K_cut.n)),
      K_cut.isSimplexOf s → P s →
      ∃ T ∈ tris, ∀ x ∈ s, ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T) := by
    intro s hs_simp hPs
    rcases hs_simp with ⟨hs_ne, t_cut, ht_cut, hs_sub⟩
    rcases hPs with ⟨p, hp_sq, hgp⟩
    rw [hTri.2.2] at hp_sq
    rcases hp_sq with ⟨T, hT_mem, hp_T⟩
    have hb_mem : simpBarycenter K_cut.n s ∈ simplexCarrier K_cut.n (tetFinset t_cut) :=
      hBary_mem_simp K_cut.n s (tetFinset t_cut) hs_ne hs_sub
    have hb_img : ι_cut (simpBarycenter K_cut.n s) ∈ g '' (triHull2D T) :=
      ⟨p, hp_T, hgp⟩
    have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
    refine ⟨T, hT_mem, fun x hx => ?_⟩
    apply hSuppSub t_cut ht_cut (simpBarycenter K_cut.n s) hb_mem T hT_mem hb_img
      x (hs_sub hx)
    simp only [simpBarycenter, hx, ↓reduceIte]
    exact div_pos zero_lt_one hs_pos

  have hP_down : ∀ s s' : Finset (Fin K_cut.n),
      K_cut.isSimplexOf s → s'.Nonempty → s' ⊆ s → P s → P s' := by
    intro s s' hs_simp hs'_ne hs'_sub hPs
    obtain ⟨T, hT_mem, hx_T⟩ := hBary_supp_T s hs_simp hPs
    have hSub_T : ι_cut '' (simplexCarrier K_cut.n s') ⊆ g '' (triHull2D T) :=
      hSimpConv s' T hT_mem (fun x hx => hx_T x (hs'_sub hx))
    have hb'_mem : simpBarycenter K_cut.n s' ∈ simplexCarrier K_cut.n s' :=
      hBary_mem_simp K_cut.n s' s' hs'_ne Set.Subset.rfl
    exact Set.image_mono (hTriSubSq T hT_mem) (hSub_T (Set.mem_image_of_mem _ hb'_mem))

  have hTK : PlanarTriHullToolkitProp := planar_tri_hull_barycentric_and_interior_props
  have hAff_only : ∀ T ∈ tris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn g A (triHull2D T) :=
    fun T hT => (hAff_g T hT).1
  have hCutExt := cut_disk_simplex_dim_bounds_and_extension hTK K K_cut ι_cut Ψ_cut
    hMaps_ιcut hMaps_Ψcut hLeft_cut hRight_cut tris g hTri hCont_g hInj_g hMaps_g
    hAff_only hSuppSub hSimpConv

  have hP_card3 : ∀ s : Finset (Fin K_cut.n), K_cut.isSimplexOf s → P s → s.card ≤ 3 :=
    fun s hs hPs => (hCutExt s hs hPs).1

  have hP_ext3 : ∀ s : Finset (Fin K_cut.n), K_cut.isSimplexOf s → P s →
      ∃ s₃ : Finset (Fin K_cut.n),
        K_cut.isSimplexOf s₃ ∧ s₃.card = 3 ∧ s ⊆ s₃ ∧ P s₃ := by
    intro s hs hPs
    obtain ⟨s₃, T, hT_mem, hs₃_simp, hs₃_card, hs_sub, hs₃_img⟩ := (hCutExt s hs hPs).2
    have hs₃_mem : simpBarycenter K_cut.n s₃ ∈ simplexCarrier K_cut.n s₃ :=
      hBary_mem_simp K_cut.n s₃ s₃ hs₃_simp.1 Set.Subset.rfl
    have hPs₃ : P s₃ :=
      Set.image_mono (hTriSubSq T hT_mem) (hs₃_img (Set.mem_image_of_mem _ hs₃_mem))
    exact ⟨s₃, hs₃_simp, hs₃_card, hs_sub, hPs₃⟩

  obtain ⟨hFlagDom, hFull0, hFull1⟩ :=
    barycentric_flag_three_fullness K_cut K₁ sdSimplex ι_sd hFlag_sd'
      P DVerts hDVerts_P hP_down hP_card3 hP_ext3

  have hSimpAff : ∀ (σ : Finset (Fin K₁.n)),
      K₁.isSimplexOf σ → σ ⊆ DVerts →
      (∃ T ∈ tris, ∀ u ∈ σ, qPos u ∈ triHull2D T) ∧
      (∀ u₀ ∈ σ, ∀ u₁ ∈ σ, ∀ u₂ ∈ σ,
        ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          α • qPos u₀ + β • qPos u₁ + γ • qPos u₂ ∈ closedSquare2 1 ∧
          g₁ (α • qPos u₀ + β • qPos u₁ + γ • qPos u₂) =
            α • simpBarycenter K₁.n {u₀} + β • simpBarycenter K₁.n {u₁} +
              γ • simpBarycenter K₁.n {u₂}) := by
    intro σ hσ_simp hσ_sub
    obtain ⟨_, u_max, hu_max_mem, hu_max_dom⟩ := hFlagDom σ hσ_simp hσ_sub
    have hPs_max : P (sdSimplex u_max) := (hDVerts_P u_max).mp (hσ_sub hu_max_mem)
    obtain ⟨T, hT_mem, hx_T⟩ := hBary_supp_T (sdSimplex u_max) (hSimp_sd_u u_max) hPs_max
    have hu_in_T : ∀ u ∈ σ, qPos u ∈ triHull2D T := by
      intro u hu
      have hSub_u : ι_cut '' (simplexCarrier K_cut.n (sdSimplex u)) ⊆ g '' (triHull2D T) :=
        hSimpConv (sdSimplex u) T hT_mem (fun x hx => hx_T x (hu_max_dom u hu hx))
      have hb_u : simpBarycenter K_cut.n (sdSimplex u) ∈ simplexCarrier K_cut.n (sdSimplex u) :=
        hBary_mem_simp K_cut.n (sdSimplex u) (sdSimplex u) (hSimp_sd_u u).1 Set.Subset.rfl
      have hg_in_T : g (qPos u) ∈ g '' (triHull2D T) := by
        rw [hqPos_g u (hσ_sub hu)]
        change ι_cut (ι_sd (simpBarycenter K₁.n {u})) ∈ g '' (triHull2D T)
        rw [hBary_sd u]
        exact hSub_u (Set.mem_image_of_mem _ hb_u)
      rcases hg_in_T with ⟨q', hq'_T, hgq'⟩
      have hq_eq : q' = qPos u :=
        hInj_g (hTriSubSq T hT_mem hq'_T) (hqPos_sq u (hσ_sub hu)) hgq'
      rwa [← hq_eq]
    refine ⟨⟨T, hT_mem, hu_in_T⟩, ?_⟩
    intro u₀ hu₀ u₁ hu₁ u₂ hu₂ α β γ hα hβ hγ hsum
    let q₀ := qPos u₀
    let q₁ := qPos u₁
    let q₂ := qPos u₂
    let p := α • q₀ + β • q₁ + γ • q₂
    have hp_hull3 : p ∈ triHull2D (q₀, q₁, q₂) :=
      (hTK.1 q₀ q₁ q₂ p).mpr ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    have hsub3 : ({q₀, q₁, q₂} : Set (ℝ × ℝ)) ⊆ triHull2D T := by
      intro q hq
      rcases hq with rfl | rfl | rfl
      · exact hu_in_T u₀ hu₀
      · exact hu_in_T u₁ hu₁
      · exact hu_in_T u₂ hu₂
    have hp_T : p ∈ triHull2D T :=
      convexHull_min hsub3 (convex_convexHull ℝ _) hp_hull3
    have hp_sq : p ∈ closedSquare2 1 := hTriSubSq T hT_mem hp_T
    obtain ⟨A_T, hEq_A⟩ := (hAff_g T hT_mem).1
    have hα_eq : α = 1 - β - γ := by linarith
    have hp_sub : p -ᵥ q₀ = β • (q₁ -ᵥ q₀) + γ • (q₂ -ᵥ q₀) := by
      change p - q₀ = β • (q₁ - q₀) + γ • (q₂ - q₀)
      ext
      · dsimp [p]; rw [hα_eq]; ring
      · dsimp [p]; rw [hα_eq]; ring
    have hA_vsub : A_T p - A_T q₀ = β • (A_T q₁ - A_T q₀) + γ • (A_T q₂ - A_T q₀) := by
      change A_T p -ᵥ A_T q₀ = β • (A_T q₁ -ᵥ A_T q₀) + γ • (A_T q₂ -ᵥ A_T q₀)
      rw [← AffineMap.linear_apply_vsub, hp_sub, map_add, map_smul, map_smul,
        AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub]
    have hA_eq : A_T p = α • A_T q₀ + β • A_T q₁ + γ • A_T q₂ := by
      ext i
      have hi := congr_fun hA_vsub i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [hα_eq]
      linarith
    have hg_eq : g p =
        ι₁ (α • simpBarycenter K₁.n {u₀} + β • simpBarycenter K₁.n {u₁} +
          γ • simpBarycenter K₁.n {u₂}) := by
      rw [hEq_A hp_T, hA_eq,
        ← hEq_A (hu_in_T u₀ hu₀), ← hEq_A (hu_in_T u₁ hu₁), ← hEq_A (hu_in_T u₂ hu₂),
        hqPos_g u₀ (hσ_sub hu₀), hqPos_g u₁ (hσ_sub hu₁), hqPos_g u₂ (hσ_sub hu₂)]
      simp only [map_add, map_smul]
    rcases hσ_simp with ⟨_, t₁, ht₁, hσ_sub_t₁⟩
    have hw_rhs_carrier :
        α • simpBarycenter K₁.n {u₀} + β • simpBarycenter K₁.n {u₁} +
          γ • simpBarycenter K₁.n {u₂} ∈ K₁.carrier :=
      ⟨t₁, ht₁, hConv3_mem_simp K₁.n (tetFinset t₁) u₀ u₁ u₂ α β γ
        (hσ_sub_t₁ hu₀) (hσ_sub_t₁ hu₁) (hσ_sub_t₁ hu₂) hα hβ hγ hsum⟩
    refine ⟨hp_sq, ?_⟩
    apply hInj_ι1 (hg1_mem p hp_sq) hw_rhs_carrier
    rw [hLift_g p hp_sq, hg_eq]

  let S₃ : Finset (Finset (Fin K₁.n)) :=
    Finset.univ.filter (fun s : Finset (Fin K₁.n) =>
      s.card = 3 ∧ s ⊆ DVerts ∧ K₁.isSimplexOf s)
  let L₃ : List (Finset (Fin K₁.n)) := S₃.toList

  let mkTri : {s : Finset (Fin K₁.n) // s ∈ L₃} → Fin K₁.n × Fin K₁.n × Fin K₁.n :=
    fun x =>
      let hs3 : x.1.card = 3 := (Finset.mem_filter.mp (Finset.mem_toList.mp x.2)).2.1
      let h0 := Finset.card_eq_three.mp hs3
      let u₀ := Classical.choose h0
      let h1 := Classical.choose_spec h0
      let u₁ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let u₂ := Classical.choose h2
      if 0 < det2D (qPos u₁ - qPos u₀) (qPos u₂ - qPos u₀) then
        (u₀, u₁, u₂)
      else
        (u₀, u₂, u₁)

  let dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n) := L₃.attach.map mkTri

  have hMkTri_spec : ∀ x : {s : Finset (Fin K₁.n) // s ∈ L₃},
      let τ := mkTri x
      dTriFinset τ = x.1 ∧
      x.1.card = 3 ∧
      x.1 ⊆ DVerts ∧
      K₁.isSimplexOf x.1 ∧
      τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 ∧
      0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by
    intro x
    have hs_filt := (Finset.mem_filter.mp (Finset.mem_toList.mp x.2)).2
    let hs3 : x.1.card = 3 := hs_filt.1
    let h0 := Finset.card_eq_three.mp hs3
    let u₀ := Classical.choose h0
    let h1 := Classical.choose_spec h0
    let u₁ := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let u₂ := Classical.choose h2
    obtain ⟨hu01, hu02, hu12, hs_eq⟩ := Classical.choose_spec h2
    change u₀ ≠ u₁ at hu01
    change u₀ ≠ u₂ at hu02
    change u₁ ≠ u₂ at hu12
    change x.1 = ({u₀, u₁, u₂} : Finset (Fin K₁.n)) at hs_eq
    have hu₀_mem : u₀ ∈ x.1 := by rw [hs_eq]; simp
    have hu₁_mem : u₁ ∈ x.1 := by rw [hs_eq]; simp
    have hu₂_mem : u₂ ∈ x.1 := by rw [hs_eq]; simp
    have hdet_ne : det2D (qPos u₁ - qPos u₀) (qPos u₂ - qPos u₀) ≠ 0 := by
      intro hdet0
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hne, hq_eq⟩ :=
        hTK.2.1 (qPos u₀) (qPos u₁) (qPos u₂) hdet0
      have hg_lhs := (hSimpAff x.1 hs_filt.2.2 hs_filt.2.1).2
        u₀ hu₀_mem u₁ hu₁_mem u₂ hu₂_mem α β γ hα hβ hγ hsum
      have hg_rhs := (hSimpAff x.1 hs_filt.2.2 hs_filt.2.1).2
        u₀ hu₀_mem u₁ hu₁_mem u₂ hu₂_mem (1 / 3) (1 / 3) (1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hw_eq :
          α • simpBarycenter K₁.n {u₀} + β • simpBarycenter K₁.n {u₁} +
            γ • simpBarycenter K₁.n {u₂} =
          (1 / 3 : ℝ) • simpBarycenter K₁.n {u₀} + (1 / 3 : ℝ) • simpBarycenter K₁.n {u₁} +
            (1 / 3 : ℝ) • simpBarycenter K₁.n {u₂} := by
        rw [← hg_lhs.2, hq_eq, hg_rhs.2]
      have hα3 : α = 1 / 3 := by
        have h := congr_fun hw_eq u₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
          ↓reduceIte, hu01, hu02] at h
        linarith
      have hβ3 : β = 1 / 3 := by
        have h := congr_fun hw_eq u₁
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
          ↓reduceIte, hu01.symm, hu12] at h
        linarith
      have hγ3 : γ = 1 / 3 := by
        have h := congr_fun hw_eq u₂
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
          ↓reduceIte, hu02.symm, hu12.symm] at h
        linarith
      rcases hne with h | h | h
      · exact h hα3
      · exact h hβ3
      · exact h hγ3
    have hmk_eq : mkTri x =
        if 0 < det2D (qPos u₁ - qPos u₀) (qPos u₂ - qPos u₀) then (u₀, u₁, u₂)
        else (u₀, u₂, u₁) := rfl
    dsimp only
    rw [hmk_eq]
    split_ifs with hpos
    · exact ⟨hs_eq.symm, hs_filt.1, hs_filt.2.1, hs_filt.2.2, hu01, hu02, hu12, hpos⟩
    · have hset_eq : dTriFinset (u₀, u₂, u₁) = x.1 := by
        rw [hs_eq]
        ext z
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hpos_swap : 0 < det2D (qPos u₂ - qPos u₀) (qPos u₁ - qPos u₀) := by
        have hlt : det2D (qPos u₁ - qPos u₀) (qPos u₂ - qPos u₀) < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) hdet_ne
        dsimp only [det2D] at hlt ⊢
        linarith
      exact ⟨hset_eq, hs_filt.1, hs_filt.2.1, hs_filt.2.2, hu02, hu01, hu12.symm, hpos_swap⟩

  have hDTris_props : ∀ τ ∈ dTris,
      (dTriFinset τ).card = 3 ∧
      dTriFinset τ ⊆ DVerts ∧
      K₁.isSimplexOf (dTriFinset τ) ∧
      τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 ∧
      0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨x, _, rfl⟩
    obtain ⟨hd, hc, hsub, hsimp, h12, h13, h23, hdet⟩ := hMkTri_spec x
    rw [hd]
    exact ⟨hc, hsub, hsimp, h12, h13, h23, hdet⟩

  have hFull2 : ∀ s : Finset (Fin K₁.n),
      s.card = 3 → s ⊆ DVerts → K₁.isSimplexOf s →
      ∃ τ ∈ dTris, s = dTriFinset τ := by
    intro s hs3 hs_sub hs_simp
    have hs_L3 : s ∈ L₃ := Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs3, hs_sub, hs_simp⟩)
    let x : {s' : Finset (Fin K₁.n) // s' ∈ L₃} := ⟨s, hs_L3⟩
    refine ⟨mkTri x, List.mem_map.mpr ⟨x, List.mem_attach L₃ x, rfl⟩, ?_⟩
    exact (hMkTri_spec x).1.symm

  have hDVerts_iff : ∀ u : Fin K₁.n, u ∈ DVerts ↔ ∃ τ ∈ dTris, u ∈ dTriFinset τ := by
    intro u
    constructor
    · intro hu
      obtain ⟨τ_set, hc, hsub, hsimp, hu_mem⟩ := hFull0 u hu
      obtain ⟨τ, hτ, rfl⟩ := hFull2 τ_set hc hsub hsimp
      exact ⟨τ, hτ, hu_mem⟩
    · rintro ⟨τ, hτ, hu_τ⟩
      exact (hDTris_props τ hτ).2.1 hu_τ

  have hFull1_dTris : ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v → K₁.isSimplexOf {u, v} →
      ∃ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
    intro u hu v hv huv huv_simp
    obtain ⟨τ_set, hc, hsub, hsimp, huv_sub⟩ := hFull1 u hu v hv huv huv_simp
    obtain ⟨τ, hτ, rfl⟩ := hFull2 τ_set hc hsub hsimp
    exact ⟨τ, hτ, huv_sub⟩

  have hFull3 : ∀ t₁ ∈ K₁.tets, ¬ (tetFinset t₁ ⊆ DVerts) := by
    intro t₁ ht₁ hsub
    let a := t₁.1
    let b := t₁.2.1
    let c := t₁.2.2.1
    let d := t₁.2.2.2
    have htsimp : K₁.isSimplexOf (tetFinset t₁) :=
      ⟨⟨a, by simp [tetFinset, a]⟩, t₁, ht₁, Set.Subset.rfl⟩
    have hle3 : (tetFinset t₁).card ≤ 3 := (hFlagDom (tetFinset t₁) htsimp hsub).1
    have hdet : 0 < det3Vec (K₁.pos b - K₁.pos a) (K₁.pos c - K₁.pos a)
        (K₁.pos d - K₁.pos a) := hDet_pos_1 t₁ ht₁
    have hab : a ≠ b := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have hac : a ≠ c := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have had : a ≠ d := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have hbc : b ≠ c := by
      intro h; rw [h] at hdet
      have h0 : det3Vec (K₁.pos c - K₁.pos a) (K₁.pos c - K₁.pos a)
          (K₁.pos d - K₁.pos a) = 0 := by dsimp [det3Vec]; ring
      linarith
    have hbd : b ≠ d := by
      intro h; rw [h] at hdet
      have h0 : det3Vec (K₁.pos d - K₁.pos a) (K₁.pos c - K₁.pos a)
          (K₁.pos d - K₁.pos a) = 0 := by dsimp [det3Vec]; ring
      linarith
    have hcd : c ≠ d := by
      intro h; rw [h] at hdet
      have h0 : det3Vec (K₁.pos b - K₁.pos a) (K₁.pos d - K₁.pos a)
          (K₁.pos d - K₁.pos a) = 0 := by dsimp [det3Vec]; ring
      linarith
    have hcard4 : (tetFinset t₁).card = 4 := by
      change ({a, b, c, d} : Finset (Fin K₁.n)).card = 4
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_insert_of_notMem (by simp [hcd]),
          Finset.card_singleton]
    omega

  have hSqTri₁ : IsSquareTri2 (dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) := by
    let fMap : Fin K₁.n × Fin K₁.n × Fin K₁.n → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
      fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2)
    refine ⟨?_, ?_, ?_⟩
    · intro T' hT'
      rcases List.mem_map.mp hT' with ⟨τ, hτ, rfl⟩
      exact (hDTris_props τ hτ).2.2.2.2.2.2
    · intro i j hij
      rw [Set.disjoint_left]
      intro p hp_i hp_j
      have hi_len : i.val < L₃.length := by
        simpa only [dTris, List.length_map, List.length_attach] using i.isLt
      have hj_len : j.val < L₃.length := by
        simpa only [dTris, List.length_map, List.length_attach] using j.isLt
      let x_i : {s : Finset (Fin K₁.n) // s ∈ L₃} := ⟨L₃[i.val]'hi_len, List.getElem_mem hi_len⟩
      let x_j : {s : Finset (Fin K₁.n) // s ∈ L₃} := ⟨L₃[j.val]'hj_len, List.getElem_mem hj_len⟩
      have hget_i : (dTris.map fMap)[i] = fMap (mkTri x_i) := by
        change (dTris.map fMap)[i.val]'i.isLt = fMap (mkTri x_i)
        simp only [dTris, List.getElem_map, List.getElem_attach]
        rfl
      have hget_j : (dTris.map fMap)[j] = fMap (mkTri x_j) := by
        change (dTris.map fMap)[j.val]'j.isLt = fMap (mkTri x_j)
        simp only [dTris, List.getElem_map, List.getElem_attach]
        rfl
      rw [hget_i] at hp_i
      rw [hget_j] at hp_j
      have hIntSupp : ∀ τ ∈ dTris,
          p ∈ interior (triHull2D (fMap τ)) →
          ∀ u : Fin K₁.n, 0 < g₁ p u ↔ u ∈ dTriFinset τ := by
        intro τ hτ hp_int u
        obtain ⟨_, hsub_τ, hsimp_τ, _, _, _, hdet_τ⟩ := hDTris_props τ hτ
        obtain ⟨α, β, γ, hα0, hβ0, hγ0, hsum, hp_eq⟩ :=
          (hTK.1 (qPos τ.1) (qPos τ.2.1) (qPos τ.2.2) p).mp (interior_subset hp_int)
        rw [hp_eq] at hp_int
        obtain ⟨hα_pos, hβ_pos, hγ_pos⟩ :=
          (hTK.2.2.2.1 (qPos τ.1) (qPos τ.2.1) (qPos τ.2.2) hdet_τ).1 α β γ hsum hp_int
        have hg1_eq : g₁ p =
            α • simpBarycenter K₁.n {τ.1} + β • simpBarycenter K₁.n {τ.2.1} +
              γ • simpBarycenter K₁.n {τ.2.2} := by
          rw [hp_eq]
          exact ((hSimpAff (dTriFinset τ) hsimp_τ hsub_τ).2
            τ.1 (by simp [dTriFinset]) τ.2.1 (by simp [dTriFinset]) τ.2.2 (by simp [dTriFinset])
            α β γ hα0 hβ0 hγ0 hsum).2
        have hu_eval := congr_fun hg1_eq u
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval] at hu_eval
        rw [hu_eval]
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hpos_u
          by_contra hnot
          have h1 : u ≠ τ.1 := fun h => hnot (Or.inl h)
          have h2 : u ≠ τ.2.1 := fun h => hnot (Or.inr (Or.inl h))
          have h3 : u ≠ τ.2.2 := fun h => hnot (Or.inr (Or.inr h))
          simp only [h1, h2, h3, ↓reduceIte, mul_zero, add_zero] at hpos_u
          linarith
        · rintro (rfl | rfl | rfl)
          · have h2 : 0 ≤ β * (if τ.1 = τ.2.1 then (1 : ℝ) else 0) := by
              split_ifs <;> linarith
            have h3 : 0 ≤ γ * (if τ.1 = τ.2.2 then (1 : ℝ) else 0) := by
              split_ifs <;> linarith
            simp only [↓reduceIte, mul_one]
            linarith
          · have h1 : 0 ≤ α * (if τ.2.1 = τ.1 then (1 : ℝ) else 0) := by
              split_ifs <;> linarith
            have h3 : 0 ≤ γ * (if τ.2.1 = τ.2.2 then (1 : ℝ) else 0) := by
              split_ifs <;> linarith
            simp only [↓reduceIte, mul_one]
            linarith
          · have h1 : 0 ≤ α * (if τ.2.2 = τ.1 then (1 : ℝ) else 0) := by
              split_ifs <;> linarith
            have h2 : 0 ≤ β * (if τ.2.2 = τ.2.1 then (1 : ℝ) else 0) := by
              split_ifs <;> linarith
            simp only [↓reduceIte, mul_one]
            linarith
      have hτ_i : mkTri x_i ∈ dTris := List.mem_map.mpr ⟨x_i, List.mem_attach L₃ x_i, rfl⟩
      have hτ_j : mkTri x_j ∈ dTris := List.mem_map.mpr ⟨x_j, List.mem_attach L₃ x_j, rfl⟩
      have hset_eq : dTriFinset (mkTri x_i) = dTriFinset (mkTri x_j) := by
        ext u
        rw [← hIntSupp (mkTri x_i) hτ_i hp_i u, hIntSupp (mkTri x_j) hτ_j hp_j u]
      rw [(hMkTri_spec x_i).1, (hMkTri_spec x_j).1] at hset_eq
      have hNodup_L3 : L₃.Nodup := Finset.nodup_toList S₃
      have hij_val : i.val = j.val := (hNodup_L3.getElem_inj_iff).mp hset_eq
      exact hij (Fin.ext hij_val)
    · refine Set.Subset.antisymm ?_ ?_
      · intro p hp
        let w₁ := g₁ p
        obtain ⟨t₁, ht₁, hw₁_t₁⟩ := hg1_mem p hp
        obtain ⟨t_cut, ht_cut, hSub_sd⟩ := hSimp_sd t₁ ht₁
        have hw₁_cut : ι_sd w₁ ∈ simplexCarrier K_cut.n (tetFinset t_cut) :=
          hSub_sd (Set.mem_image_of_mem _ hw₁_t₁)
        have hp_T_ex : ∃ T ∈ tris, p ∈ triHull2D T := by
          have hp' := hp
          rw [hTri.2.2] at hp'
          exact hp'
        obtain ⟨T, hT_mem, hp_T⟩ := hp_T_ex
        have hw₁_img : ι_cut (ι_sd w₁) ∈ g '' (triHull2D T) := by
          change ι₁ (g₁ p) ∈ g '' (triHull2D T)
          rw [hLift_g p hp]
          exact Set.mem_image_of_mem g hp_T
        have hw₁_exp : w₁ = ∑ v : Fin K₁.n, w₁ v • simpBarycenter K₁.n {v} := by
          ext j
          simp [Finset.sum_apply, simpBarycenter]
        have hιsd_exp : ι_sd w₁ =
            ∑ v : Fin K₁.n, w₁ v • simpBarycenter K_cut.n (sdSimplex v) := by
          conv_lhs => rw [hw₁_exp]
          rw [map_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [map_smul, hBary_sd v]
        let σ : Finset (Fin K₁.n) := (tetFinset t₁).filter (fun u => 0 < w₁ u)
        have hσ_ne : σ.Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
          have h0 : ∀ u : Fin K₁.n, w₁ u = 0 := by
            intro u
            by_cases hu_t : u ∈ tetFinset t₁
            · have hu_not_σ : u ∉ σ := by rw [hEmpty]; simp
              have hle0 : ¬ (0 < w₁ u) := fun hpos =>
                hu_not_σ (Finset.mem_filter.mpr ⟨hu_t, hpos⟩)
              linarith [hw₁_t₁.1 u]
            · exact hw₁_t₁.2.2 u hu_t
          have hsum1 : ∑ i : Fin K₁.n, w₁ i = 1 := hw₁_t₁.2.1
          simp only [h0, Finset.sum_const_zero] at hsum1
          norm_num at hsum1
        have hσ_simp : K₁.isSimplexOf σ := ⟨hσ_ne, t₁, ht₁, Finset.filter_subset _ _⟩
        have hσ_sub : σ ⊆ DVerts := by
          intro u hu_σ
          have hu_pos : 0 < w₁ u := (Finset.mem_filter.mp hu_σ).2
          have hs_ne : (sdSimplex u).Nonempty := (hSimp_sd_u u).1
          have hs_pos : (0 : ℝ) < ((sdSimplex u).card : ℝ) :=
            Nat.cast_pos.mpr hs_ne.card_pos
          have hx_in_T : ∀ x ∈ sdSimplex u,
              ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T) := by
            intro x hx
            have hpos_x : 0 < (ι_sd w₁) x := by
              rw [hιsd_exp, Finset.sum_apply]
              have hnonneg : ∀ v ∈ (Finset.univ : Finset (Fin K₁.n)),
                  0 ≤ (w₁ v • simpBarycenter K_cut.n (sdSimplex v)) x := by
                intro v _
                simp only [Pi.smul_apply, smul_eq_mul, simpBarycenter]
                split_ifs
                · exact mul_nonneg (hw₁_t₁.1 v)
                    (div_nonneg zero_le_one (Nat.cast_nonneg _))
                · simp
              have hle := Finset.single_le_sum hnonneg (Finset.mem_univ u)
              have huterm : 0 < (w₁ u • simpBarycenter K_cut.n (sdSimplex u)) x := by
                simp only [Pi.smul_apply, smul_eq_mul, simpBarycenter, hx, ↓reduceIte]
                exact mul_pos hu_pos (div_pos zero_lt_one hs_pos)
              linarith
            have hx_tcut : x ∈ tetFinset t_cut := by
              by_contra hx_not
              have h0 := hw₁_cut.2.2 x hx_not
              linarith
            exact hSuppSub t_cut ht_cut (ι_sd w₁) hw₁_cut T hT_mem hw₁_img x hx_tcut hpos_x
          have hSub_u : ι_cut '' (simplexCarrier K_cut.n (sdSimplex u)) ⊆ g '' (triHull2D T) :=
            hSimpConv (sdSimplex u) T hT_mem hx_in_T
          have hb_u : simpBarycenter K_cut.n (sdSimplex u) ∈ simplexCarrier K_cut.n (sdSimplex u) :=
            hBary_mem_simp K_cut.n (sdSimplex u) (sdSimplex u) hs_ne Set.Subset.rfl
          rw [hDVerts_P u]
          exact Set.image_mono (hTriSubSq T hT_mem) (hSub_u (Set.mem_image_of_mem _ hb_u))
        have hσ_le3 : σ.card ≤ 3 := (hFlagDom σ hσ_simp hσ_sub).1
        have hσ_ge1 : 1 ≤ σ.card := hσ_ne.card_pos
        have hex_τ : ∃ τ ∈ dTris, σ ⊆ dTriFinset τ := by
          interval_cases hcard : σ.card
          · obtain ⟨u, hσ_eq⟩ := Finset.card_eq_one.mp hcard
            rw [hσ_eq] at hσ_sub ⊢
            have hu_D : u ∈ DVerts := hσ_sub (Finset.mem_singleton_self u)
            obtain ⟨τ, hτ, hu_τ⟩ := (hDVerts_iff u).mp hu_D
            exact ⟨τ, hτ, Finset.singleton_subset_iff.mpr hu_τ⟩
          · obtain ⟨u, v, huv, hσ_eq⟩ := Finset.card_eq_two.mp hcard
            rw [hσ_eq] at hσ_sub hσ_simp ⊢
            exact hFull1_dTris u (hσ_sub (by simp)) v (hσ_sub (by simp)) huv hσ_simp
          · obtain ⟨τ, hτ, hσ_eq⟩ := hFull2 σ hcard hσ_sub hσ_simp
            rw [hσ_eq]
            exact ⟨τ, hτ, Set.Subset.rfl⟩
        obtain ⟨τ, hτ, hσ_sub_τ⟩ := hex_τ
        obtain ⟨_, hsub_τ, hsimp_τ, h12, h13, h23, _⟩ := hDTris_props τ hτ
        let α := w₁ τ.1
        let β := w₁ τ.2.1
        let γ := w₁ τ.2.2
        have hw₁_tri : w₁ =
            α • simpBarycenter K₁.n {τ.1} + β • simpBarycenter K₁.n {τ.2.1} +
              γ • simpBarycenter K₁.n {τ.2.2} := by
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval]
          by_cases hj1 : j = τ.1
          · subst hj1
            simp only [↓reduceIte, h12, h13, mul_one, mul_zero, add_zero]
            rfl
          · by_cases hj2 : j = τ.2.1
            · subst hj2
              simp only [hj1, ↓reduceIte, h23, mul_one, mul_zero, zero_add, add_zero]
              rfl
            · by_cases hj3 : j = τ.2.2
              · subst hj3
                simp only [hj1, hj2, ↓reduceIte, mul_one, mul_zero, zero_add]
                rfl
              · simp only [hj1, hj2, hj3, ↓reduceIte, mul_zero, add_zero]
                have hj_not_τ : j ∉ dTriFinset τ := by
                  simp [dTriFinset, hj1, hj2, hj3]
                have hj_not_σ : j ∉ σ := fun hj_σ => hj_not_τ (hσ_sub_τ hj_σ)
                by_cases hj_t : j ∈ tetFinset t₁
                · have hnp : ¬ (0 < w₁ j) := fun hpj =>
                    hj_not_σ (Finset.mem_filter.mpr ⟨hj_t, hpj⟩)
                  linarith [hw₁_t₁.1 j]
                · exact hw₁_t₁.2.2 j hj_t
        have hsum_αβγ : α + β + γ = 1 := by
          have hsum1 : ∑ i : Fin K₁.n, w₁ i = 1 := hw₁_t₁.2.1
          rw [hw₁_tri] at hsum1
          have he1 := (hBary_mem_simp K₁.n {τ.1} {τ.1}
            (Finset.singleton_nonempty _) Set.Subset.rfl).2.1
          have he2 := (hBary_mem_simp K₁.n {τ.2.1} {τ.2.1}
            (Finset.singleton_nonempty _) Set.Subset.rfl).2.1
          have he3 := (hBary_mem_simp K₁.n {τ.2.2} {τ.2.2}
            (Finset.singleton_nonempty _) Set.Subset.rfl).2.1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, he1, he2, he3, mul_one] at hsum1
          exact hsum1
        let q := α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2
        have hq_aff := (hSimpAff (dTriFinset τ) hsimp_τ hsub_τ).2
          τ.1 (by simp [dTriFinset]) τ.2.1 (by simp [dTriFinset]) τ.2.2 (by simp [dTriFinset])
          α β γ (hw₁_t₁.1 τ.1) (hw₁_t₁.1 τ.2.1) (hw₁_t₁.1 τ.2.2) hsum_αβγ
        have hg_qp : g q = g p := by
          rw [← hLift_g q hq_aff.1, hq_aff.2, ← hw₁_tri, hLift_g p hp]
        have hqp : q = p := hInj_g hq_aff.1 hp hg_qp
        refine ⟨fMap τ, List.mem_map.mpr ⟨τ, hτ, rfl⟩, ?_⟩
        rw [← hqp]
        exact (hTK.1 (qPos τ.1) (qPos τ.2.1) (qPos τ.2.2) q).mpr
          ⟨α, β, γ, hw₁_t₁.1 τ.1, hw₁_t₁.1 τ.2.1, hw₁_t₁.1 τ.2.2, hsum_αβγ, rfl⟩
      · rintro p ⟨T', hT', hp_T'⟩
        rcases List.mem_map.mp hT' with ⟨τ, hτ, rfl⟩
        obtain ⟨_, hsub_τ, _, _, _, _, hdet_τ⟩ := hDTris_props τ hτ
        have hsub_sq := ((hTK.2.2.2.1 (qPos τ.1) (qPos τ.2.1) (qPos τ.2.2) hdet_τ).2
          (hqPos_sq τ.1 (hsub_τ (by simp [dTriFinset])))
          (hqPos_sq τ.2.1 (hsub_τ (by simp [dTriFinset])))
          (hqPos_sq τ.2.2 (hsub_τ (by simp [dTriFinset])))).1
        exact hsub_sq hp_T'

  have hG4 : ∀ τ ∈ dTris, K₁.isSimplexOf (dTriFinset τ) ∧ ¬ K₁.isBdryFace (dTriFinset τ) ∧
      ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        g₁ (α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2) =
          α • simpBarycenter K₁.n {τ.1} + β • simpBarycenter K₁.n {τ.2.1} +
            γ • simpBarycenter K₁.n {τ.2.2} := by
    intro τ hτ
    obtain ⟨_, hsub_τ, hsimp_τ, _, _, _, hdet_τ⟩ := hDTris_props τ hτ
    refine ⟨hsimp_τ, ?_, fun α β γ hα hβ hγ hsum =>
      ((hSimpAff (dTriFinset τ) hsimp_τ hsub_τ).2
        τ.1 (by simp [dTriFinset]) τ.2.1 (by simp [dTriFinset]) τ.2.2 (by simp [dTriFinset])
        α β γ hα hβ hγ hsum).2⟩
    intro hf_bdry
    let q_hat := (1 / 3 : ℝ) • qPos τ.1 + (1 / 3 : ℝ) • qPos τ.2.1 + (1 / 3 : ℝ) • qPos τ.2.2
    obtain ⟨hsub_sq, hq_hat_T, hmax_lt⟩ :=
      (hTK.2.2.2.1 (qPos τ.1) (qPos τ.2.1) (qPos τ.2.2) hdet_τ).2
        (hqPos_sq τ.1 (hsub_τ (by simp [dTriFinset])))
        (hqPos_sq τ.2.1 (hsub_τ (by simp [dTriFinset])))
        (hqPos_sq τ.2.2 (hsub_τ (by simp [dTriFinset])))
    have hq_hat_sq : q_hat ∈ closedSquare2 1 := hsub_sq hq_hat_T
    have hg1_hat : g₁ q_hat =
        (1 / 3 : ℝ) • simpBarycenter K₁.n {τ.1} +
        (1 / 3 : ℝ) • simpBarycenter K₁.n {τ.2.1} +
        (1 / 3 : ℝ) • simpBarycenter K₁.n {τ.2.2} :=
      ((hSimpAff (dTriFinset τ) hsimp_τ hsub_τ).2
        τ.1 (by simp [dTriFinset]) τ.2.1 (by simp [dTriFinset]) τ.2.2 (by simp [dTriFinset])
        (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    have hhat_bdry : g₁ q_hat ∈ K₁.bdryCarrier := by
      refine ⟨dTriFinset τ, hf_bdry, ?_⟩
      rw [hg1_hat]
      exact hConv3_mem_simp K₁.n (dTriFinset τ) τ.1 τ.2.1 τ.2.2 (1 / 3) (1 / 3) (1 / 3)
        (by simp [dTriFinset]) (by simp [dTriFinset]) (by simp [dTriFinset])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hmax_eq : max (|q_hat.1|) (|q_hat.2|) = 1 :=
      (hBdry_g1 q_hat hq_hat_sq).mp hhat_bdry
    linarith

  have hBdryVert_iff : ∀ u ∈ DVerts,
      (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f) ↔
        max (|(qPos u).1|) (|(qPos u).2|) = 1 := by
    intro u hu
    rw [← hBdry_g1 (qPos u) (hqPos_sq u hu), hqPos_g1 u hu]
    constructor
    · rintro ⟨f, hf_bdry, hu_f⟩
      exact ⟨f, hf_bdry, hBary_mem_simp K₁.n {u} f
        (Finset.singleton_nonempty u) (Finset.singleton_subset_iff.mpr hu_f)⟩
    · rintro ⟨f, hf_bdry, he_f⟩
      refine ⟨f, hf_bdry, ?_⟩
      by_contra hu_not_f
      have h0 := he_f.2.2 u hu_not_f
      simp only [hVertEval, ↓reduceIte] at h0
      norm_num at h0

  have hBdryEdge_iff : ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
      (∃ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ) →
      ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ f) ↔
        segment ℝ (qPos u) (qPos v) ⊆
          {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1}) := by
    intro u _hu v _hv _huv ⟨τ, hτ, huv_τ⟩
    obtain ⟨_, hsub_τ, hsimp_τ, _⟩ := hDTris_props τ hτ
    have hu_in_τ : u ∈ dTriFinset τ := huv_τ (by simp)
    have hv_in_τ : v ∈ dTriFinset τ := huv_τ (by simp)
    constructor
    · rintro ⟨f, hf_bdry, huv_f⟩ p ⟨a, b, ha, hb, hab, rfl⟩
      have hu_f : u ∈ f := huv_f (by simp)
      have hv_f : v ∈ f := huv_f (by simp)
      have hp_eq : a • qPos u + b • qPos v + (0 : ℝ) • qPos u = a • qPos u + b • qPos v := by
        simp
      have haff := (hSimpAff (dTriFinset τ) hsimp_τ hsub_τ).2
        u hu_in_τ v hv_in_τ u hu_in_τ a b 0 ha hb le_rfl (by linarith)
      rw [hp_eq] at haff
      refine ⟨haff.1, ?_⟩
      rw [← hBdry_g1 (a • qPos u + b • qPos v) haff.1]
      refine ⟨f, hf_bdry, ?_⟩
      rw [haff.2]
      exact hConv3_mem_simp K₁.n f u v u a b 0 hu_f hv_f hu_f ha hb le_rfl (by linarith)
    · intro hseg
      let p_mid := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
      have hmid_seg : p_mid ∈ segment ℝ (qPos u) (qPos v) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      obtain ⟨hmid_sq, hmid_max⟩ := hseg hmid_seg
      have hmid_bdry : g₁ p_mid ∈ K₁.bdryCarrier :=
        (hBdry_g1 p_mid hmid_sq).mpr hmid_max
      rcases hmid_bdry with ⟨f, hf_bdry, hmid_f⟩
      have hmid_eq : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v + (0 : ℝ) • qPos u = p_mid := by
        simp [p_mid]
      have haff := (hSimpAff (dTriFinset τ) hsimp_τ hsub_τ).2
        u hu_in_τ v hv_in_τ u hu_in_τ (1 / 2) (1 / 2) 0
        (by norm_num) (by norm_num) le_rfl (by norm_num)
      rw [hmid_eq] at haff
      have hu_f : u ∈ f := by
        by_contra hu_not_f
        have h0 := hmid_f.2.2 u hu_not_f
        rw [haff.2] at h0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
          ↓reduceIte, zero_mul, add_zero] at h0
        have hv_nonneg : 0 ≤ (1 / 2 : ℝ) * (if u = v then 1 else 0) := by
          split_ifs <;> norm_num
        linarith
      have hv_f : v ∈ f := by
        by_contra hv_not_f
        have h0 := hmid_f.2.2 v hv_not_f
        rw [haff.2] at h0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
          ↓reduceIte, zero_mul, add_zero] at h0
        have hu_nonneg : 0 ≤ (1 / 2 : ℝ) * (if v = u then 1 else 0) := by
          split_ifs <;> norm_num
        linarith
      refine ⟨f, hf_bdry, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hu_f
      · exact hv_f

  have hMesh : ∀ u ∈ DVerts, ∀ w ∈ K₁.closedStar u, ∀ i : Fin K.n,
      |ι₁ w i - g (qPos u) i| ≤ 1 / (M_grid : ℝ) := by
    intro u hu w ⟨t₁, ht₁, hu_t₁, hw_t₁⟩ i
    obtain ⟨t_cut, ht_cut, hSub_sd⟩ := hSimp_sd t₁ ht₁
    have hw_cut : ι_sd w ∈ simplexCarrier K_cut.n (tetFinset t_cut) :=
      hSub_sd (Set.mem_image_of_mem _ hw_t₁)
    have heu_t₁ : simpBarycenter K₁.n {u} ∈ simplexCarrier K₁.n (tetFinset t₁) :=
      hBary_mem_simp K₁.n {u} (tetFinset t₁)
        (Finset.singleton_nonempty u) (Finset.singleton_subset_iff.mpr hu_t₁)
    have heu_cut : ι_sd (simpBarycenter K₁.n {u}) ∈ simplexCarrier K_cut.n (tetFinset t_cut) :=
      hSub_sd (Set.mem_image_of_mem _ heu_t₁)
    rw [hqPos_g u hu]
    exact hGridMesh t_cut ht_cut (ι_sd w) hw_cut (ι_sd (simpBarycenter K₁.n {u})) heu_cut i

  exact ⟨DVerts, qPos, dTris, g₁, hSqTri₁, hInj_qPos, hDVerts_iff, hG4, hLift_g,
    hFull1_dTris, hFull2, hFull3, hBdryVert_iff, hBdryEdge_iff, hMesh⟩


theorem conforming_full_disk_subdivision : ∀ (M O_B : Set R3) (K : CombMan3),
      IsValidCombMan3 M K →
      IsOpen O_B →
      ∀ (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (g : ℝ × ℝ → (Fin K.n → ℝ)),
        IsSquareTri2 tris →
        ContinuousOn g (closedSquare2 1) →
        Set.InjOn g (closedSquare2 1) →
        Set.MapsTo g (closedSquare2 1) K.carrier →
        (∀ T ∈ tris,
          (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn g A (triHull2D T)) ∧
          (∃ t ∈ K.tets, g '' (triHull2D T) ⊆ simplexCarrier K.n (tetFinset t))) →
        (∀ p ∈ closedSquare2 1, g p ∈ K.bdryCarrier ↔ max (|p.1|) (|p.2|) = 1) →
        (∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 →
          g p ∉ K.newBdryCarrier ∧ K.geomMap (g p) ∈ O_B) →
        ∃ (K₁ : CombMan3) (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
          (DVerts : Finset (Fin K₁.n)) (qPos : Fin K₁.n → ℝ × ℝ)
          (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
          (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ)),
          IsConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ :=
by
  intro M O_B K hValid hOpen tris g hTri hCont_g hInj_g hMaps_g hAff_g hProp_g hRim_g
  
  have hClosed_simp : ∀ f : Finset (Fin K.n), IsClosed (simplexCarrier K.n f) := by
    intro f
    have hEq : simplexCarrier K.n f =
        ((⋂ i : Fin K.n, {w : Fin K.n → ℝ | 0 ≤ w i}) ∩
          {w : Fin K.n → ℝ | ∑ i : Fin K.n, w i = 1}) ∩
        (⋂ i : Fin K.n, ⋂ (_ : i ∉ f), {w : Fin K.n → ℝ | w i = 0}) := by
      ext w
      simp [simplexCarrier, and_assoc]
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_).inter ?_
    · exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
  have hClosed_newBdry : IsClosed K.newBdryCarrier := by
    let S_new : Set (Finset (Fin K.n)) := {f | K.isBdryFace f ∧ f ∉ K.oldBdry}
    have hEq : K.newBdryCarrier = ⋃ f ∈ S_new, simplexCarrier K.n f := by
      ext w
      simp [CombMan3.newBdryCarrier, S_new, and_assoc]
    rw [hEq]
    exact S_new.toFinite.isClosed_biUnion fun f _ => hClosed_simp f
  have hCont_geom : Continuous K.geomMap := by
    unfold CombMan3.geomMap
    exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const
  let U_safe : Set (Fin K.n → ℝ) := (K.newBdryCarrier)ᶜ ∩ K.geomMap ⁻¹' O_B
  have hOpen_Usafe : IsOpen U_safe :=
    hClosed_newBdry.isOpen_compl.inter (hOpen.preimage hCont_geom)
  have hComp_sq : IsCompact (closedSquare2 1) := by
    have hEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext ⟨x, y⟩
      simp only [closedSquare2, Set.mem_prod, Set.mem_Icc, abs_le]
      rfl
    rw [hEq]
    exact isCompact_Icc.prod isCompact_Icc
  let R₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1}
  have hClosed_R₂ : IsClosed R₂ :=
    hComp_sq.isClosed.inter (isClosed_eq ((continuous_fst.abs).max (continuous_snd.abs)) continuous_const)
  have hComp_R₂ : IsCompact R₂ :=
    IsCompact.of_isClosed_subset hComp_sq hClosed_R₂ fun _ hp => hp.1
  have hComp_img : IsCompact (g '' R₂) :=
    hComp_R₂.image_of_continuousOn (hCont_g.mono fun _ hp => hp.1)
  have hSub_Usafe : g '' R₂ ⊆ U_safe := by
    rintro _ ⟨p, ⟨hp_sq, hp_max⟩, rfl⟩
    exact hRim_g p hp_sq hp_max
  
  obtain ⟨ε_rim, hε_rim, hBall_rim⟩ :=
    lebesgue_number_lemma_of_metric hComp_img (fun _ : Unit => hOpen_Usafe)
      (by simpa only [Set.iUnion_const] using hSub_Usafe)
  obtain ⟨M_raw, hM_raw⟩ := exists_nat_gt (1 / ε_rim)
  let M_grid : ℕ := max 1 M_raw
  have hM_grid_ge1 : 1 ≤ M_grid := le_max_left 1 M_raw
  have hM_grid_pos : (0 : ℝ) < (M_grid : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM_grid_ge1)
  have hMesh_lt : 1 / (M_grid : ℝ) < ε_rim := by
    have hM_lt : 1 / ε_rim < (M_grid : ℝ) :=
      lt_of_lt_of_le hM_raw (Nat.cast_le.mpr (le_max_right 1 M_raw))
    rw [div_lt_iff₀ hM_grid_pos]
    have h1 : 1 < ε_rim * (M_grid : ℝ) := by
      have h2 := (div_lt_iff₀ hε_rim).mp hM_lt
      linarith
    linarith
  have hSafe_of_mesh : ∀ p ∈ R₂, ∀ z : Fin K.n → ℝ,
      (∀ i : Fin K.n, |z i - g p i| ≤ 1 / (M_grid : ℝ)) →
      z ∉ K.newBdryCarrier ∧ K.geomMap z ∈ O_B := by
    intro p hp z hz
    obtain ⟨_, hSub_ball⟩ := hBall_rim (g p) (Set.mem_image_of_mem g hp)
    have hInBall : z ∈ Metric.ball (g p) ε_rim := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε_rim]
      intro i
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hz i) hMesh_lt
    exact hSub_ball hInBall
  
  obtain ⟨diskPlanes, hLiftDisk⟩ :=
    full_simplicial_disk_lift_from_sign_definite M K hValid tris g
      hTri hCont_g hInj_g hMaps_g hAff_g hProp_g
  obtain ⟨K_cut, ι_cut, Ψ_cut, hRef_cut, hSign_cut⟩ :=
    hyperplane_staircase_refinement M K hValid (diskPlanes ++ gridPlanes K.n M_grid)
  rcases hRef_cut with
    ⟨hValid_cut, hMaps_ιcut, hMaps_Ψcut, hLeft_cut, hRight_cut, hGeom_cut, hSimp_cut, hBdry_cut⟩
  have hRef_cut' : IsCarrierManifoldRefinement M K K_cut ι_cut Ψ_cut :=
    ⟨hValid_cut, hMaps_ιcut, hMaps_Ψcut, hLeft_cut, hRight_cut, hGeom_cut, hSimp_cut, hBdry_cut⟩
  obtain ⟨K₁, sdSimplex, ι_sd, Ψ_sd, hRef_sd, hFlag_sd⟩ :=
    barycentric_subdivision_refinement M K_cut hValid_cut
  rcases hRef_sd with
    ⟨hValid_1, hMaps_ιsd, hMaps_Ψsd, hLeft_sd, hRight_sd, hGeom_sd, hSimp_sd, hBdry_sd⟩
  have hRef_sd' : IsCarrierManifoldRefinement M K_cut K₁ ι_sd Ψ_sd :=
    ⟨hValid_1, hMaps_ιsd, hMaps_Ψsd, hLeft_sd, hRight_sd, hGeom_sd, hSimp_sd, hBdry_sd⟩
  let ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := ι_cut.comp ι_sd
  obtain ⟨DVerts, qPos, dTris, g₁, hSqTri₁, hInj_qPos, hDVerts_iff, hDTris_props, hLift_g,
      hFull1, hFull2, hFull3, hBdryVert_iff, hBdryEdge_iff, hMesh⟩ :=
    hLiftDisk M_grid hM_grid_ge1 K_cut ι_cut Ψ_cut hRef_cut' hSign_cut
      K₁ sdSimplex ι_sd Ψ_sd hRef_sd' hFlag_sd
  have hValid_1' : IsValidCombMan3 M K₁ := hValid_1
  rcases hValid_1 with
    ⟨hTets_ne, hTets_nodup, _, hDet_pos, hInj_star, hFace_deg, hEdge_lk, _, _, _, _⟩
  refine ⟨K₁, ι₁, DVerts, qPos, dTris, g₁,
    ?_, ?_, ?_, ?_, ?_,
    hTets_ne, hTets_nodup, hDet_pos, hInj_star, hFace_deg, hEdge_lk,
    hSqTri₁, hInj_qPos, hDVerts_iff, hDTris_props, hLift_g,
    hFull1, hFull2, hFull3, hBdryVert_iff, hBdryEdge_iff,
    ?_, ?_⟩
  · 
    intro w hw
    exact hMaps_ιcut (hMaps_ιsd hw)
  · 
    intro w₁ hw₁ w₂ hw₂ hEq
    have hEq_sd : ι_sd w₁ = ι_sd w₂ := by
      calc ι_sd w₁ = Ψ_cut (ι_cut (ι_sd w₁)) := (hLeft_cut (ι_sd w₁) (hMaps_ιsd hw₁)).symm
        _ = Ψ_cut (ι_cut (ι_sd w₂)) := by
            change Ψ_cut (ι₁ w₁) = Ψ_cut (ι₁ w₂)
            rw [hEq]
        _ = ι_sd w₂ := hLeft_cut (ι_sd w₂) (hMaps_ιsd hw₂)
    calc w₁ = Ψ_sd (ι_sd w₁) := (hLeft_sd w₁ hw₁).symm
      _ = Ψ_sd (ι_sd w₂) := by rw [hEq_sd]
      _ = w₂ := hLeft_sd w₂ hw₂
  · 
    intro w
    exact (hGeom_cut (ι_sd w)).trans (hGeom_sd w)
  · 
    intro t₁ ht₁
    obtain ⟨t_cut, ht_cut, hSub_sd⟩ := hSimp_sd t₁ ht₁
    obtain ⟨t, ht, hSub_cut⟩ := hSimp_cut t_cut ht_cut
    refine ⟨t, ht, ?_⟩
    rintro z ⟨w, hw, rfl⟩
    exact hSub_cut (Set.mem_image_of_mem _ (hSub_sd (Set.mem_image_of_mem _ hw)))
  · 
    intro w hw
    exact (hBdry_cut (ι_sd w) (hMaps_ιsd hw)).trans (hBdry_sd w hw)
  · 
    intro u hu hmax w hw
    obtain ⟨τ, hτ, hu_τ⟩ := (hDVerts_iff u).mp hu
    have hq_mem_hull : qPos u ∈ triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) := by
      apply subset_convexHull ℝ ({qPos τ.1, qPos τ.2.1, qPos τ.2.2} : Set (ℝ × ℝ))
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τ
      rcases hu_τ with rfl | rfl | rfl <;> simp
    have hT_mem : (qPos τ.1, qPos τ.2.1, qPos τ.2.2) ∈
        dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2)) :=
      List.mem_map.mpr ⟨τ, hτ, rfl⟩
    have hq_sq : qPos u ∈ closedSquare2 1 := by
      rw [hSqTri₁.2.2]
      exact ⟨(qPos τ.1, qPos τ.2.1, qPos τ.2.2), hT_mem, hq_mem_hull⟩
    exact hSafe_of_mesh (qPos u) ⟨hq_sq, hmax⟩ (ι₁ w) (hMesh u hu w hw)
  · 
    intro u hu
    obtain ⟨hConn_lk, ρ, hρ_pos, hDisj_opp, hInt_case, hBdry_case⟩ :=
      comb_man3_vertex_link_cube_slice_and_bdry_cycle M K₁ hValid_1' u
    refine ⟨hConn_lk, ρ, hρ_pos, hDisj_opp, ?_, ?_⟩
    · intro hlt
      exact hInt_case (fun hEx => (ne_of_lt hlt) ((hBdryVert_iff u hu).mp hEx))
    · intro heq
      exact hBdry_case ((hBdryVert_iff u hu).mpr heq)

