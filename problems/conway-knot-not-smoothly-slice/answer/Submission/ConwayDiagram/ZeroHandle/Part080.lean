import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part079

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1ed_slice_comp_ori_and_euler_genus : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (M : ZHCombMan3)
      (ι : (Fin M.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus : Finset (Fin M.n))
      (X C : Finset (Fin M.n))
      (σ : Fin M.n → ℤ)
      (W : List (Fin M.n)),
      IsFC1SliceState W₁₁ t₀ M ι f_minus X σ W →
      C ∈ fc1SurfComps M X →
      let trisC := (fc1SurfTris M X).filter (fun f => decide (f ⊆ C))
      FC1EDCoherentOriSurf2 M.n C trisC ∧
      fc1edCompChi M X C = 2 - 2 * (fc1CompGenus M X C : ℤ) :=
by
  have hS1 : ∀ (M : ZHCombMan3) (X C : Finset (Fin M.n)) (σ : Fin M.n → ℤ),
      (M.tets.map zhTetFinset).Nodup →
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      (∀ f : Finset (Fin M.n), f.card = 3 → (∃ t ∈ M.tets, f ⊆ zhTetFinset t) →
        (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) →
      (∀ t₁ ∈ M.tets, ∀ t₂ ∈ M.tets, t₁ ≠ t₂ → ∀ a b c : Fin M.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) →
      IsClosedCombSurf2 M.n (fc1SurfTris M X) →
      surf2Verts M.n (fc1SurfTris M X) = X →
      (∀ t ∈ M.tets, (zhTetFinset t ∩ X).Nonempty →
        ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
      (∀ v : Fin M.n, σ v = 0 ↔ v ∈ X) →
      (∀ t ∈ M.tets, (zhTetFinset t ∩ X).Nonempty →
        ∀ v ∈ zhTetFinset t, v ∉ X → (σ v = -1 ∨ σ v = 1)) →
      (∀ t ∈ M.tets, (zhTetFinset t ∩ X).Nonempty →
        ¬ ((∃ u ∈ zhTetFinset t, σ u = -1) ∧ (∃ w ∈ zhTetFinset t, σ w = 1))) →
      (∀ f ∈ fc1SurfTris M X,
        (∃ t_neg ∈ M.tets, f ⊆ zhTetFinset t_neg ∧ ∀ u ∈ zhTetFinset t_neg \ f, σ u = -1) ∧
        (∃ t_pos ∈ M.tets, f ⊆ zhTetFinset t_pos ∧ ∀ u ∈ zhTetFinset t_pos \ f, σ u = 1)) →
      C ∈ fc1SurfComps M X →
      FC1EDCoherentOriSurf2 M.n C ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C))) := by
    intro M X C σ hTetsMapNodup hTet4 hFaceMult hOriCancel hClosedX hVertsX
      hBdryAvoid hZeroIff hPmOne hNoMix hTwoSided hC
    let tStd : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (0, 1, 2, 3)
    have hStdP1 : ∀ i j k : Fin 4,
        zhTetHasOrientedFace tStd i j k = zhTetHasOrientedFace tStd j k i := by decide
    have hStdP2 : ∀ i j k : Fin 4, i ≠ j → j ≠ k → k ≠ i →
        zhTetHasOrientedFace tStd i k j = ! zhTetHasOrientedFace tStd i j k := by decide
    have hStdP3 : ∀ i j k₁ k₂ : Fin 4,
        i ≠ j → i ≠ k₁ → i ≠ k₂ → j ≠ k₁ → j ≠ k₂ → k₁ ≠ k₂ →
        zhTetHasOrientedFace tStd i j k₂ = ! zhTetHasOrientedFace tStd i j k₁ := by
      intro i; fin_cases i <;> decide
    classical
    let trisX := fc1SurfTris M X
    let R := fc1SurfAdj trisX
    let trisC := trisX.filter (fun f => decide (f ⊆ C))
    rcases hClosedX with ⟨_hX_ne, hX_nodup, hX_card3, hX_edge2, hX_lk⟩
    have hTets_nodup : M.tets.Nodup := List.Nodup.of_map zhTetFinset hTetsMapNodup
    have hR_symm : ∀ {a b : Fin M.n}, R a b → R b a :=
      fun ⟨f, hf, ha, hb⟩ => ⟨f, hf, hb, ha⟩
    have hRTG_symm : ∀ {a b : Fin M.n},
        Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
      intro a b h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact Relation.ReflTransGen.head (hR_symm hstep) ih
    rcases Finset.mem_image.mp hC with ⟨v₀, hv₀X, hC_eq⟩
    have hMemC : ∀ u : Fin M.n, u ∈ C ↔ u ∈ X ∧ Relation.ReflTransGen R v₀ u := by
      intro u
      rw [← hC_eq]
      simp [fc1CompVerts, R, trisX]
    have hv₀C : v₀ ∈ C := (hMemC v₀).mpr ⟨hv₀X, .refl⟩
    have hC_ne : C.Nonempty := ⟨v₀, hv₀C⟩
    have hC_sub_X : C ⊆ X := fun u hu => ((hMemC u).mp hu).1
    have hTrap : ∀ f ∈ trisX, ∀ u ∈ f, u ∈ C → f ⊆ C := by
      intro f hf u huf huC w hwf
      have hwX : w ∈ X := by
        rw [← hVertsX]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hwf⟩
      exact (hMemC w).mpr ⟨hwX,
        Relation.ReflTransGen.tail ((hMemC u).mp huC).2 ⟨f, hf, huf, hwf⟩⟩
    have hVertsC : surf2Verts M.n trisC = C := by
      ext u
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f, hfC, huf⟩
        exact (of_decide_eq_true (List.mem_filter.mp hfC).2) huf
      · intro huC
        have huX : u ∈ surf2Verts M.n trisX := hVertsX.symm ▸ hC_sub_X huC
        rcases (Finset.mem_filter.mp huX).2 with ⟨f, hfX, huf⟩
        exact ⟨f, List.mem_filter.mpr ⟨hfX, decide_eq_true (hTrap f hfX u huf huC)⟩, huf⟩
    have hConnC : IsSimpleGraphConn C trisC := by
      refine ⟨hC_ne, fun u huC w hwC => ?_⟩
      have huw : Relation.ReflTransGen R u w :=
        (hRTG_symm ((hMemC u).mp huC).2).trans ((hMemC w).mp hwC).2
      have hLift : ∀ a b : Fin M.n, Relation.ReflTransGen R a b → a ∈ C →
          b ∈ C ∧ Relation.ReflTransGen (fun x y => ∃ f ∈ trisC, x ∈ f ∧ y ∈ f) a b := by
        intro a b hab
        induction hab with
        | refl => intro ha; exact ⟨ha, .refl⟩
        | @tail m b _ hstep ih =>
          intro ha
          obtain ⟨hmC, hwk⟩ := ih ha
          rcases hstep with ⟨f, hfX, hmf, hbf⟩
          have hfC_sub : f ⊆ C := hTrap f hfX m hmf hmC
          have hfC : f ∈ trisC := List.mem_filter.mpr ⟨hfX, decide_eq_true hfC_sub⟩
          exact ⟨hfC_sub hbf, Relation.ReflTransGen.tail hwk ⟨f, hfC, hmf, hbf⟩⟩
      exact (hLift u w huw huC).2
    have hFilterImp : ∀ {α : Type} (l : List α) (p q : α → Bool),
        (∀ x ∈ l, q x = true → p x = true) → (l.filter p).filter q = l.filter q := by
      intro α l p q h
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
        by_cases hp : p x = true
        · simp [List.filter, hp, ih']
        · have hq : q x = false :=
            Bool.eq_false_iff.mpr fun hqt => hp (h x List.mem_cons_self hqt)
          simp [List.filter, hp, hq, ih']
    have hClosedC : IsClosedCombSurf2 M.n trisC := by
      refine ⟨?_, hX_nodup.filter _, fun f hf => hX_card3 f (List.mem_filter.mp hf).1, ?_, ?_⟩
      · intro hnil
        have hv₀_s : v₀ ∈ surf2Verts M.n trisC := hVertsC ▸ hv₀C
        rcases (Finset.mem_filter.mp hv₀_s).2 with ⟨f, hf, _⟩
        rw [hnil] at hf
        exact List.not_mem_nil hf
      · intro e he
        obtain ⟨he_card2, f₀, hf₀C, he_f₀⟩ := (Finset.mem_filter.mp he).2
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
        have hu₀C : u₀ ∈ C := (of_decide_eq_true (List.mem_filter.mp hf₀C).2) (he_f₀ hu₀)
        have heX : e ∈ surf2Edges M.n trisX :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card2, f₀,
            (List.mem_filter.mp hf₀C).1, he_f₀⟩
        have hFil : trisC.filter (fun f => decide (e ⊆ f)) =
            trisX.filter (fun f => decide (e ⊆ f)) := by
          refine hFilterImp trisX _ _ fun f hfX hef => ?_
          exact decide_eq_true (hTrap f hfX u₀ ((of_decide_eq_true hef) hu₀) hu₀C)
        rw [hFil]
        exact hX_edge2 e heX
      · intro v hv
        have hvC : v ∈ C := hVertsC ▸ hv
        have hvX : v ∈ surf2Verts M.n trisX := hVertsX.symm ▸ hC_sub_X hvC
        have hFil : trisC.filter (fun f => decide (v ∈ f)) =
            trisX.filter (fun f => decide (v ∈ f)) := by
          refine hFilterImp trisX _ _ fun f hfX hvf => ?_
          exact decide_eq_true (hTrap f hfX v (of_decide_eq_true hvf) hvC)
        dsimp only
        rw [hFil]
        exact hX_lk v hvX
    let slotIdx : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Fin M.n → Fin 4 :=
      fun t z => if z = t.1 then 0 else if z = t.2.1 then 1 else if z = t.2.2.1 then 2 else 3
    have hTetDist : ∀ t ∈ M.tets,
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
      intro t ht
      have hc4 : (zhTetFinset t).card = 4 := hTet4 t ht
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hEq
      · have hle : (zhTetFinset t).card ≤ 3 := by
          have : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, hEq]
          rw [this]; exact Finset.card_le_three
        omega
      · have hle : (zhTetFinset t).card ≤ 3 := by
          have : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, hEq]
          rw [this]; exact Finset.card_le_three
        omega
      · have hle : (zhTetFinset t).card ≤ 3 := by
          have : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, hEq]
          rw [this]; exact Finset.card_le_three
        omega
      · have hle : (zhTetFinset t).card ≤ 3 := by
          have : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, hEq]
          rw [this]; exact Finset.card_le_three
        omega
      · have hle : (zhTetFinset t).card ≤ 3 := by
          have : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, hEq]
          rw [this]; exact Finset.card_le_three
        omega
      · have hle : (zhTetFinset t).card ≤ 3 := by
          have : zhTetFinset t = {t.1, t.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, hEq]
          rw [this]; exact Finset.card_le_three
        omega
    have hSlotInj : ∀ t ∈ M.tets, ∀ u ∈ zhTetFinset t, ∀ v ∈ zhTetFinset t,
        (slotIdx t u = slotIdx t v ↔ u = v) := by
      intro t ht u hu v hv
      obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hTetDist t ht
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        simp [slotIdx, h12, h12.symm, h13, h13.symm, h14, h14.symm,
          h23, h23.symm, h24, h24.symm, h34, h34.symm]
    have hTetSlot : ∀ t ∈ M.tets,
        ∀ a ∈ zhTetFinset t, ∀ b ∈ zhTetFinset t, ∀ c ∈ zhTetFinset t,
          zhTetHasOrientedFace t a b c =
            zhTetHasOrientedFace tStd (slotIdx t a) (slotIdx t b) (slotIdx t c) := by
      intro t ht a ha b hb c hc
      obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hTetDist t ht
      have h0 : slotIdx t t.1 = 0 := by simp [slotIdx]
      have h1 : slotIdx t t.2.1 = 1 := by simp [slotIdx, h12.symm]
      have h2 : slotIdx t t.2.2.1 = 2 := by simp [slotIdx, h13.symm, h23.symm]
      have h3 : slotIdx t t.2.2.2 = 3 := by simp [slotIdx, h14.symm, h24.symm, h34.symm]
      have hCycEq : ∀ x ∈ zhTetFinset t, ∀ y ∈ zhTetFinset t, ∀ z ∈ zhTetFinset t,
          zhEvenCycle3 x y z a b c =
            zhEvenCycle3 (slotIdx t x) (slotIdx t y) (slotIdx t z)
              (slotIdx t a) (slotIdx t b) (slotIdx t c) := by
        intro x hx y hy z hz
        unfold zhEvenCycle3
        refine decide_eq_decide.mpr ?_
        simp only [hSlotInj t ht a ha x hx, hSlotInj t ht b hb y hy, hSlotInj t ht c hc z hz,
          hSlotInj t ht a ha y hy, hSlotInj t ht b hb z hz, hSlotInj t ht c hc x hx,
          hSlotInj t ht a ha z hz, hSlotInj t ht b hb x hx, hSlotInj t ht c hc y hy]
      have hm1 : t.1 ∈ zhTetFinset t := by simp [zhTetFinset]
      have hm2 : t.2.1 ∈ zhTetFinset t := by simp [zhTetFinset]
      have hm3 : t.2.2.1 ∈ zhTetFinset t := by simp [zhTetFinset]
      have hm4 : t.2.2.2 ∈ zhTetFinset t := by simp [zhTetFinset]
      unfold zhTetHasOrientedFace
      rw [hCycEq _ hm2 _ hm3 _ hm4, hCycEq _ hm1 _ hm4 _ hm3,
          hCycEq _ hm1 _ hm2 _ hm4, hCycEq _ hm1 _ hm3 _ hm2,
          h0, h1, h2, h3]
    have hP1 : ∀ t ∈ M.tets, ∀ a ∈ zhTetFinset t, ∀ b ∈ zhTetFinset t, ∀ c ∈ zhTetFinset t,
        zhTetHasOrientedFace t a b c = zhTetHasOrientedFace t b c a := by
      intro t ht a ha b hb c hc
      rw [hTetSlot t ht a ha b hb c hc, hTetSlot t ht b hb c hc a ha]
      exact hStdP1 _ _ _
    have hP2 : ∀ t ∈ M.tets, ∀ a ∈ zhTetFinset t, ∀ b ∈ zhTetFinset t, ∀ c ∈ zhTetFinset t,
        a ≠ b → b ≠ c → c ≠ a →
        zhTetHasOrientedFace t a c b = ! zhTetHasOrientedFace t a b c := by
      intro t ht a ha b hb c hc hab hbc hca
      rw [hTetSlot t ht a ha c hc b hb, hTetSlot t ht a ha b hb c hc]
      exact hStdP2 _ _ _
        (mt (hSlotInj t ht a ha b hb).mp hab)
        (mt (hSlotInj t ht b hb c hc).mp hbc)
        (mt (hSlotInj t ht c hc a ha).mp hca)
    have hP3 : ∀ t ∈ M.tets,
        ∀ x ∈ zhTetFinset t, ∀ y ∈ zhTetFinset t,
        ∀ w₁ ∈ zhTetFinset t, ∀ w₂ ∈ zhTetFinset t,
        x ≠ y → x ≠ w₁ → x ≠ w₂ → y ≠ w₁ → y ≠ w₂ → w₁ ≠ w₂ →
        zhTetHasOrientedFace t x y w₂ = ! zhTetHasOrientedFace t x y w₁ := by
      intro t ht x hx y hy w₁ hw₁ w₂ hw₂ hxy hxw1 hxw2 hyw1 hyw2 hw12
      rw [hTetSlot t ht x hx y hy w₂ hw₂, hTetSlot t ht x hx y hy w₁ hw₁]
      exact hStdP3 _ _ _ _
        (mt (hSlotInj t ht x hx y hy).mp hxy)
        (mt (hSlotInj t ht x hx w₁ hw₁).mp hxw1)
        (mt (hSlotInj t ht x hx w₂ hw₂).mp hxw2)
        (mt (hSlotInj t ht y hy w₁ hw₁).mp hyw1)
        (mt (hSlotInj t ht y hy w₂ hw₂).mp hyw2)
        (mt (hSlotInj t ht w₁ hw₁ w₂ hw₂).mp hw12)
    have hIntFaceLen2 : ∀ f : Finset (Fin M.n),
        f.card = 3 → (f ∩ X).Nonempty → (∃ t ∈ M.tets, f ⊆ zhTetFinset t) →
        (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
      intro f hf3 ⟨v_f, hv_inter⟩ ⟨t₀, ht₀, hf_t₀⟩
      have hvf_f : v_f ∈ f := (Finset.mem_inter.mp hv_inter).1
      have hvf_X : v_f ∈ X := (Finset.mem_inter.mp hv_inter).2
      have hNotBdry : ¬ M.isBdryFace f := fun hbdry =>
        hBdryAvoid t₀ ht₀ ⟨v_f, Finset.mem_inter.mpr ⟨hf_t₀ hvf_f, hvf_X⟩⟩
          v_f (hf_t₀ hvf_f) f hbdry hvf_f
      rcases hFaceMult f hf3 ⟨t₀, ht₀, hf_t₀⟩ with h1 | h2
      · exact absurd ⟨hf3, h1⟩ hNotBdry
      · exact h2
    have hUniquePosTet : ∀ f ∈ trisX,
        ∃ t_pos : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
          t_pos ∈ M.tets ∧ f ⊆ zhTetFinset t_pos ∧
          M.tets.toFinset.filter (fun t => f ⊆ zhTetFinset t ∧ ∀ u ∈ zhTetFinset t \ X, σ u = 1) =
            {t_pos} := by
      intro f hfX
      have hf_pow : f ∈ (X.powersetCard 3).toList := (List.mem_filter.mp hfX).1
      rcases Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow) with ⟨hf_sub_X, hf_card3⟩
      have hf_ex : ∃ t ∈ M.tets, f ⊆ zhTetFinset t :=
        of_decide_eq_true (List.mem_filter.mp hfX).2
      rcases Finset.card_pos.mp (show 0 < f.card by omega) with ⟨v_f, hvf_f⟩
      have hLen2 : (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 :=
        hIntFaceLen2 f hf_card3 ⟨v_f, Finset.mem_inter.mpr ⟨hvf_f, hf_sub_X hvf_f⟩⟩ hf_ex
      rcases hTwoSided f hfX with ⟨⟨t_neg, ht_neg, hf_neg, hσ_neg⟩, ⟨t_pos, ht_pos, hf_pos, hσ_pos⟩⟩
      have hSdCard1 : (zhTetFinset t_neg \ f).card = 1 := by
        have hU := Finset.sdiff_union_of_subset hf_neg
        have hC := Finset.card_union_of_disjoint
          (Finset.sdiff_disjoint : Disjoint (zhTetFinset t_neg \ f) f)
        rw [hU, hTet4 t_neg ht_neg, hf_card3] at hC
        omega
      rcases Finset.card_pos.mp (show 0 < (zhTetFinset t_neg \ f).card by omega) with
        ⟨u_neg, hu_neg⟩
      have hσ_uneg : σ u_neg = -1 := hσ_neg u_neg hu_neg
      have huneg_notX : u_neg ∉ X := fun hx => by
        have := (hZeroIff u_neg).mpr hx; omega
      have huneg_t : u_neg ∈ zhTetFinset t_neg := (Finset.mem_sdiff.mp hu_neg).1
      have ht_ne : t_neg ≠ t_pos := fun hEq => by
        rw [hEq] at hu_neg
        have := hσ_pos u_neg hu_neg
        omega
      have hOnlyTwo : ∀ t ∈ M.tets, f ⊆ zhTetFinset t → t = t_neg ∨ t = t_pos := by
        rcases hfl : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
          _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩
        · rw [hfl] at hLen2; simp at hLen2
        · rw [hfl] at hLen2; simp at hLen2
        · have hTwoSet : ({t_neg, t_pos} : Finset _) = {x₁, x₂} := by
            refine Finset.eq_of_subset_of_card_le ?_
              (by rw [Finset.card_pair ht_ne]; exact Finset.card_le_two)
            intro z hz
            rcases Finset.mem_insert.mp hz with hz_eq | hz'
            · rw [hz_eq]
              have hm : t_neg ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                List.mem_filter.mpr ⟨ht_neg, decide_eq_true hf_neg⟩
              rw [hfl] at hm; simpa using hm
            · rw [Finset.mem_singleton.mp hz']
              have hm : t_pos ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) :=
                List.mem_filter.mpr ⟨ht_pos, decide_eq_true hf_pos⟩
              rw [hfl] at hm; simpa using hm
          intro t ht hft
          have hm : t ∈ ({x₁, x₂} : Finset _) := by
            have hmf : t ∈ M.tets.filter (fun z => decide (f ⊆ zhTetFinset z)) :=
              List.mem_filter.mpr ⟨ht, decide_eq_true hft⟩
            rw [hfl] at hmf; simpa using hmf
          rw [← hTwoSet] at hm
          simpa using hm
        · rw [hfl] at hLen2; simp at hLen2
      refine ⟨t_pos, ht_pos, hf_pos, ?_⟩
      ext t
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hft, hpos_t⟩
        rcases hOnlyTwo t ht hft with rfl | rfl
        · exfalso
          have := hpos_t u_neg (Finset.mem_sdiff.mpr ⟨huneg_t, huneg_notX⟩)
          omega
        · rfl
      · rintro rfl
        refine ⟨ht_pos, hf_pos, fun u hu => ?_⟩
        exact hσ_pos u (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1,
          fun huf => (Finset.mem_sdiff.mp hu).2 (hf_sub_X huf)⟩)
    let tPos : (f : Finset (Fin M.n)) → f ∈ trisC → Fin M.n × Fin M.n × Fin M.n × Fin M.n :=
      fun f hfC => Classical.choose (hUniquePosTet f (List.mem_filter.mp hfC).1)
    have htPos_spec : ∀ (f : Finset (Fin M.n)) (hfC : f ∈ trisC),
        tPos f hfC ∈ M.tets ∧
        f ⊆ zhTetFinset (tPos f hfC) ∧
        M.tets.toFinset.filter (fun t => f ⊆ zhTetFinset t ∧ ∀ u ∈ zhTetFinset t \ X, σ u = 1) =
          {tPos f hfC} :=
      fun f hfC => Classical.choose_spec (hUniquePosTet f (List.mem_filter.mp hfC).1)
    have hExOriTriple : ∀ (f : Finset (Fin M.n)) (hfC : f ∈ trisC),
        ∃ q : Fin M.n × Fin M.n × Fin M.n,
          ({q.1, q.2.1, q.2.2} : Finset (Fin M.n)) = f ∧
          zhTetHasOrientedFace (tPos f hfC) q.1 q.2.1 q.2.2 = true := by
      intro f hfC
      obtain ⟨ht_mem, hf_sub, _⟩ := htPos_spec f hfC
      have hf3 : f.card = 3 := hX_card3 f (List.mem_filter.mp hfC).1
      rcases Finset.card_eq_three.mp hf3 with ⟨a, b, c, hab, hac, hbc, hf_abc⟩
      have ha : a ∈ zhTetFinset (tPos f hfC) := hf_sub (by rw [hf_abc]; simp)
      have hb : b ∈ zhTetFinset (tPos f hfC) := hf_sub (by rw [hf_abc]; simp)
      have hc : c ∈ zhTetFinset (tPos f hfC) := hf_sub (by rw [hf_abc]; simp)
      by_cases h_abc : zhTetHasOrientedFace (tPos f hfC) a b c = true
      · exact ⟨(a, b, c), hf_abc.symm, h_abc⟩
      · refine ⟨(a, c, b), ?_, ?_⟩
        · rw [hf_abc]; ext z; simp; tauto
        · rw [hP2 (tPos f hfC) ht_mem a ha b hb c hc hab hbc hac.symm,
              Bool.eq_false_iff.mpr h_abc]
          rfl
    let oriOf : (f : Finset (Fin M.n)) → f ∈ trisC → Fin M.n × Fin M.n × Fin M.n :=
      fun f hfC => Classical.choose (hExOriTriple f hfC)
    have horiOf_set : ∀ (f : Finset (Fin M.n)) (hfC : f ∈ trisC),
        ({(oriOf f hfC).1, (oriOf f hfC).2.1, (oriOf f hfC).2.2} : Finset (Fin M.n)) = f :=
      fun f hfC => (Classical.choose_spec (hExOriTriple f hfC)).1
    have horiOf_face : ∀ (f : Finset (Fin M.n)) (hfC : f ∈ trisC),
        zhTetHasOrientedFace (tPos f hfC) (oriOf f hfC).1 (oriOf f hfC).2.1 (oriOf f hfC).2.2 = true :=
      fun f hfC => (Classical.choose_spec (hExOriTriple f hfC)).2
    let oriTris : List (Fin M.n × Fin M.n × Fin M.n) :=
      trisC.attach.map (fun ⟨f, hfC⟩ => oriOf f hfC)
    have hMapEq : oriTris.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin M.n))) = trisC := by
      dsimp [oriTris]
      rw [List.map_map]
      have hcongr : ∀ x : {f // f ∈ trisC},
          ((fun q : Fin M.n × Fin M.n × Fin M.n => ({q.1, q.2.1, q.2.2} : Finset (Fin M.n))) ∘
            (fun ⟨f, hfC⟩ => oriOf f hfC)) x = x.1 :=
        fun ⟨f, hfC⟩ => horiOf_set f hfC
      calc List.map _ trisC.attach
          = List.map Subtype.val trisC.attach := List.map_congr_left fun x _ => hcongr x
        _ = trisC := List.unattach_attach
    have hUnpackDir : ∀ (f : Finset (Fin M.n)) (hfC : f ∈ trisC) (x y : Fin M.n),
        fc1edTriHasDirEdge (oriOf f hfC) x y = true →
        ∃ z : Fin M.n,
          x ≠ y ∧ z ∉ ({x, y} : Finset (Fin M.n)) ∧
          f = {x, y, z} ∧
          zhTetHasOrientedFace (tPos f hfC) x y z = true := by
      intro f hfC x y hdir
      let q := oriOf f hfC
      change fc1edTriHasDirEdge q x y = true at hdir
      have hq_set : ({q.1, q.2.1, q.2.2} : Finset (Fin M.n)) = f := horiOf_set f hfC
      have hq_face : zhTetHasOrientedFace (tPos f hfC) q.1 q.2.1 q.2.2 = true := horiOf_face f hfC
      obtain ⟨ht_mem, hf_sub, _⟩ := htPos_spec f hfC
      have hf3 : f.card = 3 := hX_card3 f (List.mem_filter.mp hfC).1
      have hq12 : q.1 ≠ q.2.1 := fun h => by
        rw [← hq_set, h, Finset.insert_eq_of_mem (by simp)] at hf3
        exact absurd hf3 (by have := @Finset.card_le_two _ _ q.2.1 q.2.2; omega)
      have hq23 : q.2.1 ≠ q.2.2 := fun h => by
        rw [← hq_set, h, Finset.pair_eq_singleton] at hf3
        exact absurd hf3 (by have := @Finset.card_le_two _ _ q.1 q.2.2; omega)
      have hq31 : q.2.2 ≠ q.1 := fun h => by
        have hsub2 : ({q.1, q.2.1, q.2.2} : Finset (Fin M.n)) = {q.1, q.2.1} := by
          rw [h]; ext w; simp; tauto
        rw [← hq_set, hsub2] at hf3
        exact absurd hf3 (by have := @Finset.card_le_two _ _ q.1 q.2.1; omega)
      have h1_t : q.1 ∈ zhTetFinset (tPos f hfC) := hf_sub (hq_set ▸ by simp)
      have h2_t : q.2.1 ∈ zhTetFinset (tPos f hfC) := hf_sub (hq_set ▸ by simp)
      have h3_t : q.2.2 ∈ zhTetFinset (tPos f hfC) := hf_sub (hq_set ▸ by simp)
      rcases of_decide_eq_true hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨q.2.2, hq12, ?_, hq_set.symm, hq_face⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hq31, hq23.symm⟩
      · refine ⟨q.1, hq23, ?_, ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hq12, hq31.symm⟩
        · rw [← hq_set]; ext w; simp; tauto
        · rw [← hP1 (tPos f hfC) ht_mem q.1 h1_t q.2.1 h2_t q.2.2 h3_t]; exact hq_face
      · refine ⟨q.2.1, hq31, ?_, ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hq23, hq12.symm⟩
        · rw [← hq_set]; ext w; simp; tauto
        · rw [← hP1 (tPos f hfC) ht_mem q.2.1 h2_t q.2.2 h3_t q.1 h1_t,
              ← hP1 (tPos f hfC) ht_mem q.1 h1_t q.2.1 h2_t q.2.2 h3_t]
          exact hq_face
    refine ⟨hC_ne, hClosedC, hVertsC, hConnC, oriTris, hMapEq, ?_⟩
    rintro q₁ hq₁ q₂ hq₂ hq12 x y ⟨hdir₁, hdir₂⟩
    rcases List.mem_map.mp hq₁ with ⟨⟨f₁, hf₁C⟩, _, rfl⟩
    rcases List.mem_map.mp hq₂ with ⟨⟨f₂, hf₂C⟩, _, rfl⟩
    have hf12 : f₁ ≠ f₂ := fun h => by subst h; exact hq12 rfl
    obtain ⟨z₁, hxy, hz₁_not, hf₁_eq, hface₁⟩ := hUnpackDir f₁ hf₁C x y hdir₁
    obtain ⟨z₂, _, hz₂_not, hf₂_eq, hface₂⟩ := hUnpackDir f₂ hf₂C x y hdir₂
    have hz12 : z₁ ≠ z₂ := fun h => hf12 (by rw [hf₁_eq, hf₂_eq, h])
    let e : Finset (Fin M.n) := {x, y}
    have he_f₁ : e ⊆ f₁ := by
      rw [hf₁_eq]; intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · simp
      · rw [Finset.mem_singleton.mp hw']; simp
    have he_f₂ : e ⊆ f₂ := by
      rw [hf₂_eq]; intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · simp
      · rw [Finset.mem_singleton.mp hw']; simp
    have hf₁_sub_C : f₁ ⊆ C := of_decide_eq_true (List.mem_filter.mp hf₁C).2
    have hxC : x ∈ C := hf₁_sub_C (he_f₁ (by simp [e]))
    have hxX : x ∈ X := hC_sub_X hxC
    have hyX : y ∈ X := hC_sub_X (hf₁_sub_C (he_f₁ (by simp [e])))
    have he_surfC : e ∈ surf2Edges M.n trisC :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hxy, f₁, hf₁C, he_f₁⟩
    have he_tris_len2 : (trisC.filter (fun f => decide (e ⊆ f))).length = 2 :=
      hClosedC.2.2.2.1 e he_surfC
    have hOnlyF12 : ∀ f ∈ trisC, e ⊆ f → f = f₁ ∨ f = f₂ := by
      rcases hfl : trisC.filter (fun f => decide (e ⊆ f)) with _ | ⟨g₁, _ | ⟨g₂, _ | _⟩⟩
      · rw [hfl] at he_tris_len2; simp at he_tris_len2
      · rw [hfl] at he_tris_len2; simp at he_tris_len2
      · have hTwoSet : ({f₁, f₂} : Finset _) = {g₁, g₂} := by
          refine Finset.eq_of_subset_of_card_le ?_
            (by rw [Finset.card_pair hf12]; exact Finset.card_le_two)
          intro f hf_pair
          rcases Finset.mem_insert.mp hf_pair with hf_eq | hf_s
          · rw [hf_eq]
            have hm : f₁ ∈ trisC.filter (fun g => decide (e ⊆ g)) :=
              List.mem_filter.mpr ⟨hf₁C, decide_eq_true he_f₁⟩
            rw [hfl] at hm; simpa using hm
          · rw [Finset.mem_singleton.mp hf_s]
            have hm : f₂ ∈ trisC.filter (fun g => decide (e ⊆ g)) :=
              List.mem_filter.mpr ⟨hf₂C, decide_eq_true he_f₂⟩
            rw [hfl] at hm; simpa using hm
        intro f hfC hef
        have hm : f ∈ ({g₁, g₂} : Finset _) := by
          have hmf : f ∈ trisC.filter (fun g => decide (e ⊆ g)) :=
            List.mem_filter.mpr ⟨hfC, decide_eq_true hef⟩
          rw [hfl] at hmf; simpa using hmf
        rw [← hTwoSet] at hm
        simpa using hm
      · rw [hfl] at he_tris_len2; simp at he_tris_len2
    let T_e : Finset (Fin M.n × Fin M.n × Fin M.n × Fin M.n) :=
      M.tets.toFinset.filter (fun t => e ⊆ zhTetFinset t ∧ ∀ u ∈ zhTetFinset t \ X, σ u = 1)
    let sgn : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Fin M.n → ℤ :=
      fun t w => if zhTetHasOrientedFace t x y w = true then 1 else -1
    have hRowZero :
        (∑ t ∈ T_e, ∑ w ∈ Finset.univ \ e, if w ∈ zhTetFinset t then sgn t w else 0) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      obtain ⟨ht_fin, he_t, _⟩ := Finset.mem_filter.mp ht
      have ht_mem : t ∈ M.tets := List.mem_toFinset.mp ht_fin
      have hFilEq : (Finset.univ \ e).filter (fun w => w ∈ zhTetFinset t) = zhTetFinset t \ e := by
        ext w; simp [Finset.mem_sdiff, and_comm]
      have hSd2 : (zhTetFinset t \ e).card = 2 := by
        have hU := Finset.sdiff_union_of_subset he_t
        have hC := Finset.card_union_of_disjoint
          (Finset.sdiff_disjoint : Disjoint (zhTetFinset t \ e) e)
        rw [hU, hTet4 t ht_mem, Finset.card_pair hxy] at hC
        omega
      rcases Finset.card_eq_two.mp hSd2 with ⟨w₁, w₂, hw12, hPair⟩
      have hw₁_sd : w₁ ∈ zhTetFinset t \ e := by rw [hPair]; simp
      have hw₂_sd : w₂ ∈ zhTetFinset t \ e := by rw [hPair]; simp
      have hw₁_t : w₁ ∈ zhTetFinset t := (Finset.mem_sdiff.mp hw₁_sd).1
      have hw₂_t : w₂ ∈ zhTetFinset t := (Finset.mem_sdiff.mp hw₂_sd).1
      have hw₁_ne_e : w₁ ∉ e := (Finset.mem_sdiff.mp hw₁_sd).2
      have hw₂_ne_e : w₂ ∉ e := (Finset.mem_sdiff.mp hw₂_sd).2
      have hx_t : x ∈ zhTetFinset t := he_t (by simp [e])
      have hy_t : y ∈ zhTetFinset t := he_t (by simp [e])
      have hxw1 : x ≠ w₁ := fun h => hw₁_ne_e (by simp [e, h])
      have hyw1 : y ≠ w₁ := fun h => hw₁_ne_e (by simp [e, h])
      have hxw2 : x ≠ w₂ := fun h => hw₂_ne_e (by simp [e, h])
      have hyw2 : y ≠ w₂ := fun h => hw₂_ne_e (by simp [e, h])
      have hAlt := hP3 t ht_mem x hx_t y hy_t w₁ hw₁_t w₂ hw₂_t hxy hxw1 hxw2 hyw1 hyw2 hw12
      rw [← Finset.sum_filter, hFilEq, hPair, Finset.sum_pair hw12]
      dsimp [sgn]
      rw [hAlt]
      cases zhTetHasOrientedFace t x y w₁ <;> simp
    let S : Fin M.n → ℤ := fun w => ∑ t ∈ T_e.filter (fun t => w ∈ zhTetFinset t), sgn t w
    have hColSumZero : (∑ w ∈ Finset.univ \ e, S w) = 0 := by
      have hEq : (∑ w ∈ Finset.univ \ e, S w) =
          ∑ t ∈ T_e, ∑ w ∈ Finset.univ \ e, if w ∈ zhTetFinset t then sgn t w else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp [S]
        rw [Finset.sum_filter]
      rw [hEq, hRowZero]
    have hColOther : ∀ w ∈ Finset.univ \ e, w ≠ z₁ → w ≠ z₂ → S w = 0 := by
      intro w hw_not_e hw_z1 hw_z2
      have hw_ne : w ∉ e := (Finset.mem_sdiff.mp hw_not_e).2
      have hwx : x ≠ w := fun h => hw_ne (by simp [e, h])
      have hwy : y ≠ w := fun h => hw_ne (by simp [e, h])
      let f_w : Finset (Fin M.n) := {x, y, w}
      have hfw_card3 : f_w.card = 3 :=
        Finset.card_eq_three.mpr ⟨x, y, w, hxy, hwx, hwy, rfl⟩
      let A_w := T_e.filter (fun t => w ∈ zhTetFinset t)
      have hMemAw : ∀ t, t ∈ A_w ↔
          t ∈ M.tets ∧ f_w ⊆ zhTetFinset t ∧ ∀ u ∈ zhTetFinset t \ X, σ u = 1 := by
        intro t
        simp only [A_w, T_e, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨⟨ht, het, hpos⟩, hwt⟩
          refine ⟨ht, ?_, hpos⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact het (by simp [e])
          · rcases Finset.mem_insert.mp hz1 with rfl | hz2
            · exact het (by simp [e])
            · rw [Finset.mem_singleton.mp hz2]; exact hwt
        · rintro ⟨ht, hfwt, hpos⟩
          refine ⟨⟨ht, ?_, hpos⟩, hfwt (by simp [f_w])⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact hfwt (by simp [f_w])
          · rw [Finset.mem_singleton.mp hz1]; exact hfwt (by simp [f_w])
      by_cases hwX : w ∈ X
      · have hAw_empty : A_w = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro t₀ ht₀
          obtain ⟨ht₀_mem, hfw_t₀, _⟩ := (hMemAw t₀).mp ht₀
          have hfw_sub_X : f_w ⊆ X := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz1
            · exact hxX
            · rcases Finset.mem_insert.mp hz1 with rfl | hz2
              · exact hyX
              · rw [Finset.mem_singleton.mp hz2]; exact hwX
          have hfw_trisX : f_w ∈ trisX := by
            refine List.mem_filter.mpr ⟨?_, decide_eq_true ⟨t₀, ht₀_mem, hfw_t₀⟩⟩
            exact Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hfw_sub_X, hfw_card3⟩)
          have hfw_sub_C : f_w ⊆ C := hTrap f_w hfw_trisX x (by simp [f_w]) hxC
          have hfw_trisC : f_w ∈ trisC :=
            List.mem_filter.mpr ⟨hfw_trisX, decide_eq_true hfw_sub_C⟩
          have he_fw : e ⊆ f_w := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz1
            · simp [f_w]
            · rw [Finset.mem_singleton.mp hz1]; simp [f_w]
          rcases hOnlyF12 f_w hfw_trisC he_fw with hEq1 | hEq2
          · have hw_in : w ∈ ({x, y, z₁} : Finset (Fin M.n)) := by
              rw [← hf₁_eq, ← hEq1]; simp [f_w]
            rcases Finset.mem_insert.mp hw_in with rfl | hw1
            · exact hwx rfl
            · rcases Finset.mem_insert.mp hw1 with rfl | hw2
              · exact hwy rfl
              · exact hw_z1 (Finset.mem_singleton.mp hw2)
          · have hw_in : w ∈ ({x, y, z₂} : Finset (Fin M.n)) := by
              rw [← hf₂_eq, ← hEq2]; simp [f_w]
            rcases Finset.mem_insert.mp hw_in with rfl | hw1
            · exact hwx rfl
            · rcases Finset.mem_insert.mp hw1 with rfl | hw2
              · exact hwy rfl
              · exact hw_z2 (Finset.mem_singleton.mp hw2)
        change (∑ t ∈ A_w, sgn t w) = 0
        rw [hAw_empty, Finset.sum_empty]
      · by_cases hAw_ne : A_w.Nonempty
        · obtain ⟨t₀, ht₀_Aw⟩ := hAw_ne
          obtain ⟨ht₀_mem, hfw_t₀, hpos_t₀⟩ := (hMemAw t₀).mp ht₀_Aw
          have hσw : σ w = 1 :=
            hpos_t₀ w (Finset.mem_sdiff.mpr ⟨hfw_t₀ (by simp [f_w]), hwX⟩)
          have hAllPos : ∀ t ∈ M.tets, f_w ⊆ zhTetFinset t → t ∈ A_w := by
            intro t ht hfwt
            refine (hMemAw t).mpr ⟨ht, hfwt, fun u hu => ?_⟩
            have hne_inter : (zhTetFinset t ∩ X).Nonempty :=
              ⟨x, Finset.mem_inter.mpr ⟨hfwt (by simp [f_w]), hxX⟩⟩
            obtain ⟨hu_t, hu_notX⟩ := Finset.mem_sdiff.mp hu
            rcases hPmOne t ht hne_inter u hu_t hu_notX with h_neg | h_pos
            · exfalso
              exact hNoMix t ht hne_inter ⟨⟨u, hu_t, h_neg⟩, ⟨w, hfwt (by simp [f_w]), hσw⟩⟩
            · exact h_pos
          have hLen2 : (M.tets.filter (fun t => decide (f_w ⊆ zhTetFinset t))).length = 2 :=
            hIntFaceLen2 f_w hfw_card3
              ⟨x, Finset.mem_inter.mpr ⟨by simp [f_w], hxX⟩⟩ ⟨t₀, ht₀_mem, hfw_t₀⟩
          rcases hfl : M.tets.filter (fun t => decide (f_w ⊆ zhTetFinset t)) with
            _ | ⟨t_a, _ | ⟨t_b, _ | _⟩⟩
          · rw [hfl] at hLen2; simp at hLen2
          · rw [hfl] at hLen2; simp at hLen2
          · have hnd_fl : (M.tets.filter (fun t => decide (f_w ⊆ zhTetFinset t))).Nodup :=
              hTets_nodup.filter _
            rw [hfl] at hnd_fl
            have hne_ab : t_a ≠ t_b := fun h => (List.nodup_cons.mp hnd_fl).1 (by simp [h])
            have hta_fl : t_a ∈ M.tets.filter (fun t => decide (f_w ⊆ zhTetFinset t)) := by
              rw [hfl]; simp
            have htb_fl : t_b ∈ M.tets.filter (fun t => decide (f_w ⊆ zhTetFinset t)) := by
              rw [hfl]; simp
            have hta_mem : t_a ∈ M.tets := (List.mem_filter.mp hta_fl).1
            have hfw_ta : f_w ⊆ zhTetFinset t_a := of_decide_eq_true (List.mem_filter.mp hta_fl).2
            have htb_mem : t_b ∈ M.tets := (List.mem_filter.mp htb_fl).1
            have hfw_tb : f_w ⊆ zhTetFinset t_b := of_decide_eq_true (List.mem_filter.mp htb_fl).2
            have hAw_eq : A_w = {t_a, t_b} := by
              ext t
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro ht_Aw
                obtain ⟨ht_mem, hfwt, _⟩ := (hMemAw t).mp ht_Aw
                have hm : t ∈ M.tets.filter (fun z => decide (f_w ⊆ zhTetFinset z)) :=
                  List.mem_filter.mpr ⟨ht_mem, decide_eq_true hfwt⟩
                rw [hfl] at hm; simpa using hm
              · rintro (ht_eq | ht_eq)
                · rw [ht_eq]; exact hAllPos t_a hta_mem hfw_ta
                · rw [ht_eq]; exact hAllPos t_b htb_mem hfw_tb
            change (∑ t ∈ A_w, sgn t w) = 0
            rw [hAw_eq, Finset.sum_pair hne_ab]
            dsimp [sgn]
            cases hba : zhTetHasOrientedFace t_a x y w <;>
              cases hbb : zhTetHasOrientedFace t_b x y w
            · exfalso
              have hflip_a : zhTetHasOrientedFace t_a x w y = true := by
                rw [hP2 t_a hta_mem x (hfw_ta (by simp [f_w])) y (hfw_ta (by simp [f_w]))
                  w (hfw_ta (by simp [f_w])) hxy hwy hwx.symm, hba]
                rfl
              have hflip_b : zhTetHasOrientedFace t_b x w y = true := by
                rw [hP2 t_b htb_mem x (hfw_tb (by simp [f_w])) y (hfw_tb (by simp [f_w]))
                  w (hfw_tb (by simp [f_w])) hxy hwy hwx.symm, hbb]
                rfl
              exact hOriCancel t_a hta_mem t_b htb_mem hne_ab x w y ⟨hflip_a, hflip_b⟩
            · simp
            · simp
            · exfalso
              exact hOriCancel t_a hta_mem t_b htb_mem hne_ab x y w ⟨hba, hbb⟩
          · rw [hfl] at hLen2; simp at hLen2
        · rw [Finset.not_nonempty_iff_eq_empty] at hAw_ne
          change (∑ t ∈ A_w, sgn t w) = 0
          rw [hAw_ne, Finset.sum_empty]
    have hColZ1 : S z₁ = 1 := by
      have hFilterEq : T_e.filter (fun t => z₁ ∈ zhTetFinset t) = {tPos f₁ hf₁C} := by
        rw [← (htPos_spec f₁ hf₁C).2.2]
        ext t
        simp only [T_e, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨⟨ht, het, hpos⟩, hzt⟩
          refine ⟨ht, ?_, hpos⟩
          rw [hf₁_eq]; intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact het (by simp [e])
          · rcases Finset.mem_insert.mp hz1 with rfl | hz2
            · exact het (by simp [e])
            · rw [Finset.mem_singleton.mp hz2]; exact hzt
        · rintro ⟨ht, hf₁t, hpos⟩
          refine ⟨⟨ht, fun z hz => hf₁t (he_f₁ hz), hpos⟩, hf₁t (by rw [hf₁_eq]; simp)⟩
      dsimp [S]
      rw [hFilterEq, Finset.sum_singleton]
      dsimp [sgn]
      rw [hface₁]; rfl
    have hColZ2 : S z₂ = 1 := by
      have hFilterEq : T_e.filter (fun t => z₂ ∈ zhTetFinset t) = {tPos f₂ hf₂C} := by
        rw [← (htPos_spec f₂ hf₂C).2.2]
        ext t
        simp only [T_e, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨⟨ht, het, hpos⟩, hzt⟩
          refine ⟨ht, ?_, hpos⟩
          rw [hf₂_eq]; intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact het (by simp [e])
          · rcases Finset.mem_insert.mp hz1 with rfl | hz2
            · exact het (by simp [e])
            · rw [Finset.mem_singleton.mp hz2]; exact hzt
        · rintro ⟨ht, hf₂t, hpos⟩
          refine ⟨⟨ht, fun z hz => hf₂t (he_f₂ hz), hpos⟩, hf₂t (by rw [hf₂_eq]; simp)⟩
      dsimp [S]
      rw [hFilterEq, Finset.sum_singleton]
      dsimp [sgn]
      rw [hface₂]; rfl
    have hz₁_mem : z₁ ∈ Finset.univ \ e := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz₁_not⟩
    have hz₂_mem_er : z₂ ∈ (Finset.univ \ e).erase z₁ :=
      Finset.mem_erase.mpr ⟨hz12.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz₂_not⟩⟩
    rw [← Finset.add_sum_erase _ _ hz₁_mem, ← Finset.add_sum_erase _ _ hz₂_mem_er] at hColSumZero
    have hRestZero : (∑ w ∈ ((Finset.univ \ e).erase z₁).erase z₂, S w) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      obtain ⟨hw_ne_z2, hw_er1⟩ := Finset.mem_erase.mp hw
      obtain ⟨hw_ne_z1, hw_sdiff⟩ := Finset.mem_erase.mp hw_er1
      exact hColOther w hw_sdiff hw_ne_z1 hw_ne_z2
    rw [hColZ1, hColZ2, hRestZero] at hColSumZero
    omega

  have hS2 : ∀ (N : ℕ) (C : Finset (Fin N)) (trisC : List (Finset (Fin N))),
      FC1EDCoherentOriSurf2 N C trisC →
      2 ∣ ((C.card : ℤ) - ((surf2Edges N trisC).card : ℤ) + (trisC.length : ℤ)) := by
    intro N C trisC hOri
    classical
    rcases hOri with ⟨_hC_ne, hClosed, hVerts, _hConn, oriTris, hMapEq, hNoDupDir⟩
    rcases hClosed with ⟨_hTris_ne, hTris_nodup, hCard3, hEdge2, hLk⟩
    let triSet : Fin N × Fin N × Fin N → Finset (Fin N) := fun q => {q.1, q.2.1, q.2.2}
    let E_C : Finset (Finset (Fin N)) := surf2Edges N trisC
    have hOri_nodup : oriTris.Nodup := List.Nodup.of_map triSet (hMapEq ▸ hTris_nodup)
    have hOri_len : oriTris.length = trisC.length := by
      rw [← hMapEq, List.length_map]
    have hOri_card : oriTris.toFinset.card = trisC.length := by
      rw [List.toFinset_card_of_nodup hOri_nodup, hOri_len]
    have hTriSet_mem : ∀ q ∈ oriTris, triSet q ∈ trisC := by
      intro q hq; rw [← hMapEq]; exact List.mem_map_of_mem hq
    have hDist : ∀ q ∈ oriTris, q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.2.2 ≠ q.1 := by
      intro q hq
      have hc3 : (triSet q).card = 3 := hCard3 (triSet q) (hTriSet_mem q hq)
      refine ⟨?_, ?_, ?_⟩
      · intro hEq
        have hle : (triSet q).card ≤ 2 := by
          dsimp [triSet]; rw [hEq, Finset.insert_eq_of_mem (by simp)]; exact Finset.card_le_two
        omega
      · intro hEq
        have hle : (triSet q).card ≤ 2 := by
          dsimp [triSet]; rw [hEq, Finset.pair_eq_singleton]; exact Finset.card_le_two
        omega
      · intro hEq
        have hle : (triSet q).card ≤ 2 := by
          dsimp [triSet]; rw [← hEq]
          have : ({q.2.2, q.2.1, q.2.2} : Finset (Fin N)) = {q.2.2, q.2.1} := by ext z; simp; tauto
          rw [this]; exact Finset.card_le_two
        omega
    let thirdOf : (Fin N × Fin N × Fin N) → Fin N → Fin N :=
      fun q u => if u = q.1 then q.2.2 else if u = q.2.1 then q.1 else q.2.1
    have hDirFlip : ∀ q ∈ oriTris, ∀ u v : Fin N,
        u ≠ v → ({u, v} : Finset (Fin N)) ⊆ triSet q →
        (fc1edTriHasDirEdge q u v = true ↔ fc1edTriHasDirEdge q v u = false) := by
      intro q hq u v huv hsub
      obtain ⟨h12, h23, h31⟩ := hDist q hq
      have hu_in : u ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin N)) := hsub (by simp)
      have hv_in : v ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin N)) := hsub (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
      rcases hu_in with rfl | rfl | rfl <;> rcases hv_in with rfl | rfl | rfl
      · exact absurd rfl huv
      · simp only [fc1edTriHasDirEdge, h12, h12.symm, h23, h31.symm,
          and_self, and_false, false_and, or_self, or_false, decide_true, decide_false]
      · simp only [fc1edTriHasDirEdge, h12, h23.symm, h31, h31.symm,
          and_self, and_false, false_and, or_self, false_or, decide_true, decide_false]
        decide
      · simp only [fc1edTriHasDirEdge, h12, h12.symm, h23, h31.symm,
          and_self, and_false, false_and, or_self, or_false, decide_true, decide_false]
        decide
      · exact absurd rfl huv
      · simp only [fc1edTriHasDirEdge, h12.symm, h23, h23.symm, h31,
          and_self, and_false, false_and, or_self, or_false, false_or, decide_true, decide_false]
      · simp only [fc1edTriHasDirEdge, h12, h23.symm, h31, h31.symm,
          and_self, and_false, false_and, or_self, false_or, decide_true, decide_false]
      · simp only [fc1edTriHasDirEdge, h12.symm, h23, h23.symm, h31,
          and_self, and_false, false_and, or_self, or_false, false_or, decide_true, decide_false]
        decide
      · exact absurd rfl huv
    have hDirStep : ∀ q ∈ oriTris, ∀ u v : Fin N,
        fc1edTriHasDirEdge q u v = true →
        let w := thirdOf q u
        u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
        triSet q = {u, v, w} ∧
        fc1edTriHasDirEdge q v w = true ∧
        fc1edTriHasDirEdge q w u = true ∧
        thirdOf q v = u ∧
        thirdOf q w = v := by
      intro q hq u v hdir
      obtain ⟨h12, h23, h31⟩ := hDist q hq
      have hth1 : thirdOf q q.1 = q.2.2 := by simp [thirdOf]
      have hth2 : thirdOf q q.2.1 = q.1 := by simp [thirdOf, h12.symm]
      have hth3 : thirdOf q q.2.2 = q.2.1 := by simp [thirdOf, h31, h23.symm]
      rcases of_decide_eq_true hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [hth1]
        refine ⟨h12, h23, h31, rfl, ?_, ?_, hth2, hth3⟩
        · simp [fc1edTriHasDirEdge]
        · simp [fc1edTriHasDirEdge]
      · dsimp only
        rw [hth2]
        refine ⟨h23, h31, h12, ?_, ?_, ?_, hth3, hth1⟩
        · ext z; simp [triSet]; tauto
        · simp [fc1edTriHasDirEdge]
        · simp [fc1edTriHasDirEdge]
      · dsimp only
        rw [hth3]
        refine ⟨h31, h12, h23, ?_, ?_, ?_, hth1, hth2⟩
        · ext z; simp [triSet]; tauto
        · simp [fc1edTriHasDirEdge]
        · simp [fc1edTriHasDirEdge]
    let D : Finset (Fin N × Fin N) :=
      Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin N)) ∈ E_C)
    have hDirInD : ∀ q ∈ oriTris, ∀ u v : Fin N,
        fc1edTriHasDirEdge q u v = true → (u, v) ∈ D := by
      intro q hq u v hdir
      obtain ⟨huv, _, _, hSetEq, _, _, _, _⟩ := hDirStep q hq u v hdir
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv, triSet q,
        hTriSet_mem q hq, ?_⟩
      rw [hSetEq]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · simp
      · rw [Finset.mem_singleton.mp hz']; simp
    have hD_card : D.card = 2 * E_C.card := by
      let fib : Finset (Fin N) → Finset (Fin N × Fin N) :=
        fun e => Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin N)) = e)
      have hBiU : D = E_C.biUnion fib := by
        ext p
        simp only [D, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun ⟨hne, he⟩ => ⟨{p.1, p.2}, he, hne, rfl⟩,
          fun ⟨e, he, hne, hEq⟩ => ⟨hne, hEq ▸ he⟩⟩
      have hDisj : (E_C : Set (Finset (Fin N))).PairwiseDisjoint fib := by
        intro e₁ _ e₂ _ hne
        change Disjoint (fib e₁) (fib e₂)
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne (((Finset.mem_filter.mp hp₁).2.2).symm.trans (Finset.mem_filter.mp hp₂).2.2)
      have hFibCard : ∀ e ∈ E_C, (fib e).card = 2 := by
        intro e he
        rcases Finset.card_eq_two.mp (Finset.mem_filter.mp he).2.1 with ⟨a, b, hab, rfl⟩
        have hPairEq : fib {a, b} = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hxy, hEq⟩
            have hx : x ∈ ({a, b} : Finset (Fin N)) := by rw [← hEq]; simp
            have hy : y ∈ ({a, b} : Finset (Fin N)) := by rw [← hEq]; simp
            rcases Finset.mem_insert.mp hx with rfl | hx' <;>
              rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact absurd rfl hxy
            · left; exact ⟨rfl, Finset.mem_singleton.mp hy'⟩
            · right; exact ⟨Finset.mem_singleton.mp hx', rfl⟩
            · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at hxy
              exact absurd rfl hxy
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hab, rfl⟩
            · exact ⟨hab.symm, Finset.pair_comm x y⟩
        rw [hPairEq]
        exact Finset.card_pair (fun h => hab (Prod.mk.inj h).1)
      rw [hBiU, Finset.card_biUnion hDisj, Finset.sum_congr rfl hFibCard, Finset.sum_const,
        smul_eq_mul, mul_comm]
    have hExTri : ∀ d : ↥D, ∃ q ∈ oriTris, fc1edTriHasDirEdge q d.1.1 d.1.2 = true := by
      intro ⟨⟨u, v⟩, hd⟩
      obtain ⟨huv, he_EC⟩ := (Finset.mem_filter.mp hd).2
      let e : Finset (Fin N) := {u, v}
      have hLen2 : (trisC.filter (fun f => decide (e ⊆ f))).length = 2 := hEdge2 e he_EC
      rcases hfl : trisC.filter (fun f => decide (e ⊆ f)) with _ | ⟨f₁, _ | ⟨f₂, _ | _⟩⟩
      · rw [hfl] at hLen2; simp at hLen2
      · rw [hfl] at hLen2; simp at hLen2
      · have hnd_fl : (trisC.filter (fun f => decide (e ⊆ f))).Nodup := hTris_nodup.filter _
        rw [hfl] at hnd_fl
        have hf12 : f₁ ≠ f₂ := fun h => (List.nodup_cons.mp hnd_fl).1 (by simp [h])
        have hf₁_fl : f₁ ∈ trisC.filter (fun f => decide (e ⊆ f)) := by rw [hfl]; simp
        have hf₂_fl : f₂ ∈ trisC.filter (fun f => decide (e ⊆ f)) := by rw [hfl]; simp
        have hf₁_mem : f₁ ∈ trisC := (List.mem_filter.mp hf₁_fl).1
        have he_f₁ : e ⊆ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁_fl).2
        have hf₂_mem : f₂ ∈ trisC := (List.mem_filter.mp hf₂_fl).1
        have he_f₂ : e ⊆ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂_fl).2
        rw [← hMapEq] at hf₁_mem hf₂_mem
        rcases List.mem_map.mp hf₁_mem with ⟨q₁, hq₁, hEq₁⟩
        rcases List.mem_map.mp hf₂_mem with ⟨q₂, hq₂, hEq₂⟩
        have hq12 : q₁ ≠ q₂ := fun h => hf12 (by rw [← hEq₁, ← hEq₂, h])
        by_cases h1 : fc1edTriHasDirEdge q₁ u v = true
        · exact ⟨q₁, hq₁, h1⟩
        · by_cases h2 : fc1edTriHasDirEdge q₂ u v = true
          · exact ⟨q₂, hq₂, h2⟩
          · exfalso
            have h1f : fc1edTriHasDirEdge q₁ u v = false := Bool.eq_false_iff.mpr h1
            have h2f : fc1edTriHasDirEdge q₂ u v = false := Bool.eq_false_iff.mpr h2
            have hsub₁ : ({v, u} : Finset (Fin N)) ⊆ triSet q₁ := by
              rw [Finset.pair_comm v u]
              change e ⊆ {q₁.1, q₁.2.1, q₁.2.2}
              rw [hEq₁]; exact he_f₁
            have hsub₂ : ({v, u} : Finset (Fin N)) ⊆ triSet q₂ := by
              rw [Finset.pair_comm v u]
              change e ⊆ {q₂.1, q₂.2.1, q₂.2.2}
              rw [hEq₂]; exact he_f₂
            have h1rev : fc1edTriHasDirEdge q₁ v u = true :=
              (hDirFlip q₁ hq₁ v u huv.symm hsub₁).mpr h1f
            have h2rev : fc1edTriHasDirEdge q₂ v u = true :=
              (hDirFlip q₂ hq₂ v u huv.symm hsub₂).mpr h2f
            exact hNoDupDir q₁ hq₁ q₂ hq₂ hq12 v u ⟨h1rev, h2rev⟩
      · rw [hfl] at hLen2; simp at hLen2
    let triOf : ↥D → Fin N × Fin N × Fin N := fun d => Classical.choose (hExTri d)
    have htriOf_mem : ∀ d : ↥D, triOf d ∈ oriTris :=
      fun d => (Classical.choose_spec (hExTri d)).1
    have htriOf_dir : ∀ d : ↥D, fc1edTriHasDirEdge (triOf d) d.1.1 d.1.2 = true :=
      fun d => (Classical.choose_spec (hExTri d)).2
    have htriOf_uniq : ∀ (d : ↥D) (q : Fin N × Fin N × Fin N),
        q ∈ oriTris → fc1edTriHasDirEdge q d.1.1 d.1.2 = true → triOf d = q := by
      intro d q hq hdir
      by_contra hne
      exact hNoDupDir (triOf d) (htriOf_mem d) q hq hne d.1.1 d.1.2 ⟨htriOf_dir d, hdir⟩
    let step1 : ↥D → ↥D := fun d =>
      ⟨(d.1.2, d.1.1), by
        obtain ⟨huv, he⟩ := (Finset.mem_filter.mp d.2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, Finset.pair_comm d.1.2 d.1.1 ▸ he⟩⟩
    let σ₁ : Equiv.Perm ↥D :=
      { toFun := step1
        invFun := step1
        left_inv := fun d => Subtype.ext (Prod.ext rfl rfl)
        right_inv := fun d => Subtype.ext (Prod.ext rfl rfl) }
    let step2 : ↥D → ↥D := fun d =>
      ⟨(d.1.2, thirdOf (triOf d) d.1.1),
       hDirInD (triOf d) (htriOf_mem d) d.1.2 (thirdOf (triOf d) d.1.1)
         (hDirStep (triOf d) (htriOf_mem d) d.1.1 d.1.2 (htriOf_dir d)).2.2.2.2.1⟩
    have htriOf_step2 : ∀ d : ↥D, triOf (step2 d) = triOf d := fun d =>
      htriOf_uniq (step2 d) (triOf d) (htriOf_mem d)
        (hDirStep (triOf d) (htriOf_mem d) d.1.1 d.1.2 (htriOf_dir d)).2.2.2.2.1
    have hstep2_cubed : ∀ d : ↥D, step2 (step2 (step2 d)) = d := by
      intro d
      obtain ⟨_, _, _, _, _, _, hth_v, hth_w⟩ :=
        hDirStep (triOf d) (htriOf_mem d) d.1.1 d.1.2 (htriOf_dir d)
      have h2 : (step2 (step2 d)).1 = (thirdOf (triOf d) d.1.1, d.1.1) := by
        change ((step2 d).1.2, thirdOf (triOf (step2 d)) (step2 d).1.1) = _
        rw [htriOf_step2 d]
        exact Prod.ext rfl hth_v
      have htri2 : triOf (step2 (step2 d)) = triOf d := by
        rw [htriOf_step2 (step2 d), htriOf_step2 d]
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change (step2 (step2 d)).1.2 = d.1.1
        rw [h2]
      · change thirdOf (triOf (step2 (step2 d))) (step2 (step2 d)).1.1 = d.1.2
        rw [htri2, h2, hth_w]
    let σ₂ : Equiv.Perm ↥D :=
      { toFun := step2
        invFun := fun d => step2 (step2 d)
        left_inv := hstep2_cubed
        right_inv := hstep2_cubed }
    let σ₀ : Equiv.Perm ↥D := σ₂ * σ₁
    have hFpf1 : ∀ d : ↥D, σ₁ d ≠ d := by
      intro d hEq
      exact (Finset.mem_filter.mp d.2).2.1 (congrArg (fun x : ↥D => x.1.1) hEq).symm
    have hFpf2 : ∀ d : ↥D, σ₂ d ≠ d := by
      intro d hEq
      exact (Finset.mem_filter.mp d.2).2.1 (congrArg (fun x : ↥D => x.1.1) hEq).symm
    have hFpf0 : ∀ d : ↥D, σ₀ d ≠ d := by
      intro d hEq
      have hEq2 : thirdOf (triOf (σ₁ d)) d.1.2 = d.1.2 :=
        congrArg (fun x : ↥D => x.1.2) hEq
      have hne := (hDirStep (triOf (σ₁ d)) (htriOf_mem (σ₁ d)) d.1.2 d.1.1 (htriOf_dir (σ₁ d))).2.2.1
      exact hne hEq2
    have hInvZpow : ∀ {ι : Type} (g : Equiv.Perm ↥D) (π : ↥D → ι),
        (∀ d : ↥D, π (g d) = π d) →
        ∀ x y : ↥D, g.SameCycle x y → π x = π y := by
      intro ι g π hInv
      have hNat : ∀ (k : ℕ) (d : ↥D), π ((g ^ k) d) = π d := by
        intro k; induction k with
        | zero => intro d; rfl
        | succ k ih =>
          intro d
          rw [pow_succ', Equiv.Perm.mul_apply, hInv, ih]
      intro x y ⟨m, hm⟩
      rw [← hm]
      rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
      · exact (hNat k x).symm
      · calc π x = π ((g ^ k) ((g ^ (-(k : ℤ))) x)) := by
              have hmul : (g ^ k) ((g ^ (-(k : ℤ))) x) = ((g ^ (k : ℤ)) * (g ^ (-(k : ℤ)))) x := rfl
              rw [hmul, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
          _ = π ((g ^ (-(k : ℤ))) x) := hNat k _
    have hFiberCycles : ∀ {ι : Type} [DecidableEq ι] (g : Equiv.Perm ↥D)
        (I : Finset ι) (π : ↥D → ι),
        (∀ d : ↥D, g d ≠ d) →
        (∀ d : ↥D, π d ∈ I) →
        (∀ i ∈ I, ∃ d : ↥D, π d = i) →
        (∀ x y : ↥D, g.SameCycle x y ↔ π x = π y) →
        g.cycleType.sum = D.card ∧ g.cycleType.card = I.card := by
      intro ι _ g I π hFpf hMaps hSurj hSame
      have hSupp : g.support = Finset.univ := by
        ext d; simp [Equiv.Perm.mem_support, hFpf d]
      have hSum : g.cycleType.sum = D.card := by
        rw [Equiv.Perm.sum_cycleType, hSupp, Finset.card_univ, Fintype.card_coe]
      have hBij : I.card = g.cycleFactorsFinset.card := by
        refine Finset.card_bij (fun i hi => g.cycleOf (Classical.choose (hSurj i hi))) ?_ ?_ ?_
        · intro i hi
          exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
            (Equiv.Perm.mem_support.mpr (hFpf _))
        · intro i₁ hi₁ i₂ hi₂ hEq
          have hsc : g.SameCycle (Classical.choose (hSurj i₁ hi₁))
              (Classical.choose (hSurj i₂ hi₂)) :=
            (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support
              (Equiv.Perm.mem_support.mpr (hFpf _))
              (Equiv.Perm.mem_support.mpr (hFpf _))).mpr hEq
          calc i₁ = π (Classical.choose (hSurj i₁ hi₁)) := (Classical.choose_spec (hSurj i₁ hi₁)).symm
            _ = π (Classical.choose (hSurj i₂ hi₂)) := (hSame _ _).mp hsc
            _ = i₂ := Classical.choose_spec (hSurj i₂ hi₂)
        · intro c hc
          have hCyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
          have hne_empty : c.support ≠ ∅ :=
            mt Equiv.Perm.support_eq_empty_iff.mp hCyc.ne_one
          obtain ⟨x, hx_c⟩ := Finset.nonempty_iff_ne_empty.mpr hne_empty
          refine ⟨π x, hMaps x, ?_⟩
          let x₀ := Classical.choose (hSurj (π x) (hMaps x))
          have hπ_eq : π x₀ = π x := Classical.choose_spec (hSurj (π x) (hMaps x))
          have hsc : g.SameCycle x₀ x := (hSame x₀ x).mpr hπ_eq
          have hc_eq : c = g.cycleOf x := Equiv.Perm.cycle_is_cycleOf hx_c hc
          rw [hc_eq]
          exact (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support
            (Equiv.Perm.mem_support.mpr (hFpf x₀))
            (Equiv.Perm.mem_support.mpr (hFpf x))).mp hsc
      have hCard : g.cycleType.card = I.card := by
        rw [Equiv.Perm.cycleType_def, Multiset.card_map, ← Finset.card_def, ← hBij]
      exact ⟨hSum, hCard⟩
    let π₁ : ↥D → Finset (Fin N) := fun d => {d.1.1, d.1.2}
    have ⟨hSum1, hCard1⟩ := hFiberCycles σ₁ E_C π₁
      hFpf1
      (fun d => (Finset.mem_filter.mp d.2).2.2)
      (fun e he => by
        rcases Finset.card_eq_two.mp (Finset.mem_filter.mp he).2.1 with ⟨a, b, hab, rfl⟩
        exact ⟨⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, he⟩⟩, rfl⟩)
      (fun x y => by
        constructor
        · exact hInvZpow σ₁ π₁ (fun d => Finset.pair_comm d.1.2 d.1.1) x y
        · intro hEq
          dsimp only [π₁] at hEq
          have hx1 : x.1.1 ∈ ({y.1.1, y.1.2} : Finset (Fin N)) := by rw [← hEq]; simp
          have hx2 : x.1.2 ∈ ({y.1.1, y.1.2} : Finset (Fin N)) := by rw [← hEq]; simp
          have hne_x : x.1.1 ≠ x.1.2 := (Finset.mem_filter.mp x.2).2.1
          rcases Finset.mem_insert.mp hx1 with h1 | h1 <;>
            rcases Finset.mem_insert.mp hx2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne_x
          · have hyEq : y = x :=
              Subtype.ext (Prod.ext h1.symm (Finset.mem_singleton.mp h2).symm)
            rw [hyEq]
          · refine ⟨(1 : ℤ), ?_⟩
            change σ₁ x = y
            exact Subtype.ext (Prod.ext h2 (Finset.mem_singleton.mp h1))
          · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne_x
            exact absurd rfl hne_x)
    have ⟨hSum2, hCard2_raw⟩ := hFiberCycles σ₂ oriTris.toFinset triOf
      hFpf2
      (fun d => List.mem_toFinset.mpr (htriOf_mem d))
      (fun q hq_fin => by
        have hq : q ∈ oriTris := List.mem_toFinset.mp hq_fin
        have hdir : fc1edTriHasDirEdge q q.1 q.2.1 = true := by simp [fc1edTriHasDirEdge]
        let d_q : ↥D := ⟨(q.1, q.2.1), hDirInD q hq q.1 q.2.1 hdir⟩
        exact ⟨d_q, htriOf_uniq d_q q hq hdir⟩)
      (fun x y => by
        constructor
        · exact hInvZpow σ₂ triOf htriOf_step2 x y
        · intro hEq
          let q := triOf x
          have hq : q ∈ oriTris := htriOf_mem x
          have hdir0 : fc1edTriHasDirEdge q q.1 q.2.1 = true := by simp [fc1edTriHasDirEdge]
          let d_q : ↥D := ⟨(q.1, q.2.1), hDirInD q hq q.1 q.2.1 hdir0⟩
          have hInOrb : ∀ z : ↥D, triOf z = q → σ₂.SameCycle d_q z := by
            intro z hzq
            have hz_dir : fc1edTriHasDirEdge q z.1.1 z.1.2 = true := hzq ▸ htriOf_dir z
            obtain ⟨h12, _, _⟩ := hDist q hq
            have htri_dq : triOf d_q = q := htriOf_uniq d_q q hq hdir0
            rcases of_decide_eq_true hz_dir with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hz_eq : z = d_q := Subtype.ext (Prod.ext h1 h2)
              rw [hz_eq]
            · refine ⟨(1 : ℤ), ?_⟩
              change step2 d_q = z
              refine Subtype.ext (Prod.ext h1.symm ?_)
              change thirdOf (triOf d_q) q.1 = z.1.2
              rw [htri_dq, h2]; simp [thirdOf]
            · refine ⟨(2 : ℤ), ?_⟩
              change step2 (step2 d_q) = z
              have hd1 : (step2 d_q).1 = (q.2.1, q.2.2) := by
                refine Prod.ext rfl ?_
                change thirdOf (triOf d_q) q.1 = q.2.2
                rw [htri_dq]; simp [thirdOf]
              have htri1 : triOf (step2 d_q) = q := by rw [htriOf_step2 d_q, htri_dq]
              refine Subtype.ext (Prod.ext ?_ ?_)
              · change (step2 d_q).1.2 = z.1.1; rw [hd1, h1]
              · change thirdOf (triOf (step2 d_q)) (step2 d_q).1.1 = z.1.2
                rw [htri1, hd1, h2]; simp [thirdOf, h12.symm]
          exact (hInOrb x rfl).symm.trans (hInOrb y hEq.symm))
    have hCard2 : σ₂.cycleType.card = trisC.length := hCard2_raw.trans hOri_card
    have hFirst0 : ∀ d : ↥D, (σ₀ d).1.1 = d.1.1 := fun _ => rfl
    have hFirstInC : ∀ d : ↥D, d.1.1 ∈ C := by
      intro d
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp d.2).2.2).2.2 with ⟨f, hf, hsub⟩
      rw [← hVerts]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hsub (by simp)⟩
    have ⟨hSum0, hCard0⟩ := hFiberCycles σ₀ C (fun d => d.1.1)
      hFpf0
      hFirstInC
      (fun u hu => by
        have hu_surf : u ∈ surf2Verts N trisC := hVerts ▸ hu
        rcases (Finset.mem_filter.mp hu_surf).2 with ⟨f, hf, hu_f⟩
        have hEr : 0 < (f.erase u).card := by
          rw [Finset.card_erase_of_mem hu_f, hCard3 f hf]; omega
        obtain ⟨v, hv_er⟩ := Finset.card_pos.mp hEr
        have huv : u ≠ v := (Finset.mem_erase.mp hv_er).1.symm
        have hv_f : v ∈ f := (Finset.mem_erase.mp hv_er).2
        have he_EC : ({u, v} : Finset (Fin N)) ∈ E_C := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv, f, hf, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hu_f
          · rw [Finset.mem_singleton.mp hz']; exact hv_f
        exact ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, he_EC⟩⟩, rfl⟩)
      (fun x y => by
        constructor
        · exact hInvZpow σ₀ (fun d => d.1.1) hFirst0 x y
        · intro hEq
          let u := x.1.1
          have hu_C : u ∈ C := hFirstInC x
          have hu_surf : u ∈ surf2Verts N trisC := hVerts ▸ hu_C
          let lkEdges := (trisC.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
          let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
          have hLkConn : IsSimpleGraphConn lkVerts lkEdges := (hLk u hu_surf).1
          have hStepLk : ∀ (a b : Fin N) (ha : (u, a) ∈ D) (hb : (u, b) ∈ D),
              (∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) →
              σ₀.SameCycle ⟨(u, a), ha⟩ ⟨(u, b), hb⟩ := by
            rintro a b ha hb ⟨s, hs_lk, ha_s, hb_s⟩
            by_cases hab : a = b
            · subst hab; exact Equiv.Perm.SameCycle.refl _ _
            · rcases List.mem_map.mp hs_lk with ⟨f, hf_fil, rfl⟩
              have hf_mem : f ∈ trisC := (List.mem_filter.mp hf_fil).1
              have hu_f : u ∈ f := of_decide_eq_true (List.mem_filter.mp hf_fil).2
              have ha_ne_u : a ≠ u := fun h => (Finset.mem_sdiff.mp ha_s).2 (by simp [h])
              have hb_ne_u : b ≠ u := fun h => (Finset.mem_sdiff.mp hb_s).2 (by simp [h])
              have ha_f : a ∈ f := (Finset.mem_sdiff.mp ha_s).1
              have hb_f : b ∈ f := (Finset.mem_sdiff.mp hb_s).1
              have hf_eq : f = {u, a, b} := by
                have h3_uab : ({u, a, b} : Finset (Fin N)).card = 3 :=
                  Finset.card_eq_three.mpr ⟨u, a, b, ha_ne_u.symm, hb_ne_u.symm, hab, rfl⟩
                refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hCard3 f hf_mem, h3_uab])).symm
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz1
                · exact hu_f
                · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                  · exact ha_f
                  · rw [Finset.mem_singleton.mp hz2]; exact hb_f
              have hf_map : f ∈ oriTris.map triSet := hMapEq.symm ▸ hf_mem
              rcases List.mem_map.mp hf_map with ⟨q, hq, hq_set⟩
              by_cases h_au : fc1edTriHasDirEdge q a u = true
              · obtain ⟨_, _, _, hSet_q, _, _, _, _⟩ := hDirStep q hq a u h_au
                have hth_eq : thirdOf q a = b := by
                  have hb_in : b ∈ ({a, u, thirdOf q a} : Finset (Fin N)) := by
                    rw [← hSet_q, hq_set, hf_eq]; simp
                  rcases Finset.mem_insert.mp hb_in with h1 | h1
                  · exact absurd h1.symm hab
                  · rcases Finset.mem_insert.mp h1 with h2 | h2
                    · exact absurd h2 hb_ne_u
                    · exact (Finset.mem_singleton.mp h2).symm
                let d_au : ↥D := σ₁ ⟨(u, a), ha⟩
                have htri_au : triOf d_au = q := htriOf_uniq d_au q hq h_au
                refine ⟨(1 : ℤ), ?_⟩
                change σ₀ ⟨(u, a), ha⟩ = ⟨(u, b), hb⟩
                refine Subtype.ext (Prod.ext rfl ?_)
                change thirdOf (triOf d_au) a = b
                rw [htri_au, hth_eq]
              · have h_au_f : fc1edTriHasDirEdge q a u = false := Bool.eq_false_iff.mpr h_au
                have h_ua : fc1edTriHasDirEdge q u a = true := by
                  refine (hDirFlip q hq u a ha_ne_u.symm ?_).mpr h_au_f
                  rw [hq_set, hf_eq]
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · simp
                  · rw [Finset.mem_singleton.mp hz']; simp
                obtain ⟨_, _, _, hSet_ua, _, h_wu, _, hth_w⟩ := hDirStep q hq u a h_ua
                have hth_u_eq : thirdOf q u = b := by
                  have hb_in : b ∈ ({u, a, thirdOf q u} : Finset (Fin N)) := by
                    rw [← hSet_ua, hq_set, hf_eq]; simp
                  rcases Finset.mem_insert.mp hb_in with h1 | h1
                  · exact absurd h1 hb_ne_u
                  · rcases Finset.mem_insert.mp h1 with h2 | h2
                    · exact absurd h2.symm hab
                    · exact (Finset.mem_singleton.mp h2).symm
                rw [hth_u_eq] at h_wu hth_w
                let d_bu : ↥D := σ₁ ⟨(u, b), hb⟩
                have htri_bu : triOf d_bu = q := htriOf_uniq d_bu q hq h_wu
                refine Equiv.Perm.SameCycle.symm ⟨(1 : ℤ), ?_⟩
                change σ₀ ⟨(u, b), hb⟩ = ⟨(u, a), ha⟩
                refine Subtype.ext (Prod.ext rfl ?_)
                change thirdOf (triOf d_bu) b = a
                rw [htri_bu, hth_w]
          have hInD_of_lk : ∀ a ∈ lkVerts, (u, a) ∈ D := by
            intro a ha_lk
            rcases (Finset.mem_filter.mp ha_lk).2 with ⟨s, hs_lk, ha_s⟩
            rcases List.mem_map.mp hs_lk with ⟨f, hf_fil, rfl⟩
            have hf_mem : f ∈ trisC := (List.mem_filter.mp hf_fil).1
            have hu_f : u ∈ f := of_decide_eq_true (List.mem_filter.mp hf_fil).2
            have hua : u ≠ a := fun h => (Finset.mem_sdiff.mp ha_s).2 (by simp [h])
            have ha_f : a ∈ f := (Finset.mem_sdiff.mp ha_s).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua, ?_⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hua, f, hf_mem, ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hu_f
            · rw [Finset.mem_singleton.mp hz']; exact ha_f
          have hWalkLk : ∀ a b : Fin N,
              Relation.ReflTransGen (fun z₁ z₂ => ∃ s ∈ lkEdges, z₁ ∈ s ∧ z₂ ∈ s) a b →
              ∀ (ha : (u, a) ∈ D) (hb : (u, b) ∈ D),
                σ₀.SameCycle ⟨(u, a), ha⟩ ⟨(u, b), hb⟩ := by
            intro a b hwk
            induction hwk with
            | refl => intro ha _; exact Equiv.Perm.SameCycle.refl _ _
            | @tail m b _ hstep ih =>
              intro ha hb
              rcases hstep with ⟨s, hs_lk, hm_s, hb_s⟩
              have hm_lk : m ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs_lk, hm_s⟩
              have hm_D : (u, m) ∈ D := hInD_of_lk m hm_lk
              exact (ih ha hm_D).trans (hStepLk m b hm_D hb ⟨s, hs_lk, hm_s, hb_s⟩)
          have hMemLk : ∀ d : ↥D, d.1.1 = u → d.1.2 ∈ lkVerts := by
            intro d hd_u
            obtain ⟨hne_d, he_d⟩ := (Finset.mem_filter.mp d.2).2
            rcases (Finset.mem_filter.mp he_d).2.2 with ⟨f, hf, hsub⟩
            have hu_f : u ∈ f := hd_u ▸ hsub (by simp)
            have hv_f : d.1.2 ∈ f := hsub (by simp)
            have hv_ne_u : d.1.2 ≠ u := hd_u ▸ hne_d.symm
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {u}, ?_, ?_⟩
            · exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hu_f⟩, rfl⟩
            · exact Finset.mem_sdiff.mpr ⟨hv_f, by simp [hv_ne_u]⟩
          have hx_lk : x.1.2 ∈ lkVerts := hMemLk x rfl
          have hy_lk : y.1.2 ∈ lkVerts := hMemLk y hEq.symm
          have hy_D : (u, y.1.2) ∈ D := by
            have : (u, y.1.2) = y.1 := Prod.ext hEq rfl
            rw [this]; exact y.2
          have hx_eq : (⟨(u, x.1.2), x.2⟩ : ↥D) = x := Subtype.ext (Prod.ext rfl rfl)
          have hy_eq : (⟨(u, y.1.2), hy_D⟩ : ↥D) = y := Subtype.ext (Prod.ext hEq rfl)
          rw [← hx_eq, ← hy_eq]
          exact hWalkLk x.1.2 y.1.2 (hLkConn.2 x.1.2 hx_lk y.1.2 hy_lk) x.2 hy_D)
    have hSignMul : Equiv.Perm.sign σ₀ = Equiv.Perm.sign σ₂ * Equiv.Perm.sign σ₁ :=
      map_mul Equiv.Perm.sign σ₂ σ₁
    rw [Equiv.Perm.sign_of_cycleType σ₀, Equiv.Perm.sign_of_cycleType σ₂,
        Equiv.Perm.sign_of_cycleType σ₁,
        hSum0, hCard0, hSum2, hCard2, hSum1, hCard1, hD_card] at hSignMul
    have hSignInt :
        ((-1 : ℤ) ^ (2 * E_C.card + C.card)) =
        ((-1 : ℤ) ^ (2 * E_C.card + trisC.length)) * ((-1 : ℤ) ^ (2 * E_C.card + E_C.card)) := by
      simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg (Units.val : ℤˣ → ℤ) hSignMul
    have hNegPow2 : ∀ (m k : ℕ), (-1 : ℤ) ^ (2 * m + k) = (-1 : ℤ) ^ k := by
      intro m k
      rw [pow_add, pow_mul]
      norm_num
    rw [hNegPow2 E_C.card C.card, hNegPow2 E_C.card trisC.length, hNegPow2 E_C.card E_C.card,
        ← pow_add] at hSignInt
    have hNegPowMod : ∀ n : ℕ, (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih]
        split_ifs with h1 h2 <;> omega
    rw [hNegPowMod C.card, hNegPowMod (trisC.length + E_C.card)] at hSignInt
    have hModEq : C.card % 2 = (trisC.length + E_C.card) % 2 := by
      split_ifs at hSignInt <;> omega
    dsimp only [E_C] at hModEq
    refine ⟨((C.card : ℤ) - ((surf2Edges N trisC).card : ℤ) + (trisC.length : ℤ)) / 2, ?_⟩
    omega

  have hS3 : ∀ (N : ℕ) (C : Finset (Fin N)) (trisC : List (Finset (Fin N))),
      IsClosedCombSurf2 N trisC →
      surf2Verts N trisC = C →
      IsSimpleGraphConn C trisC →
      (C.card : ℤ) - ((surf2Edges N trisC).card : ℤ) + (trisC.length : ℤ) ≤ 2 := by
    intro N C trisC hClosed hVerts hConn
    classical
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rcases hClosed with ⟨hTris_ne, hTris_nodup, hCard3, hEdge2, hLk⟩
    let E_C : Finset (Finset (Fin N)) := surf2Edges N trisC
    let F_C : Finset (Finset (Fin N)) := trisC.toFinset
    have hFC_card : F_C.card = trisC.length := List.toFinset_card_of_nodup hTris_nodup
    let d2 : (↥F_C → ZMod 2) →ₗ[ZMod 2] (↥E_C → ZMod 2) :=
      { toFun := fun c e => ∑ f : ↥F_C, if e.1 ⊆ f.1 then c f else 0
        map_add' := fun c₁ c₂ => by
          ext e
          change (∑ f : ↥F_C, if e.1 ⊆ f.1 then c₁ f + c₂ f else 0) =
            (∑ f : ↥F_C, if e.1 ⊆ f.1 then c₁ f else 0) +
            (∑ f : ↥F_C, if e.1 ⊆ f.1 then c₂ f else 0)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun f _ => ?_
          split_ifs <;> simp
        map_smul' := fun r c => by
          ext e
          change (∑ f : ↥F_C, if e.1 ⊆ f.1 then r * c f else 0) =
            r * (∑ f : ↥F_C, if e.1 ⊆ f.1 then c f else 0)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          split_ifs <;> simp }
    let d1 : (↥E_C → ZMod 2) →ₗ[ZMod 2] (↥C → ZMod 2) :=
      { toFun := fun w v => ∑ e : ↥E_C, if v.1 ∈ e.1 then w e else 0
        map_add' := fun w₁ w₂ => by
          ext v
          change (∑ e : ↥E_C, if v.1 ∈ e.1 then w₁ e + w₂ e else 0) =
            (∑ e : ↥E_C, if v.1 ∈ e.1 then w₁ e else 0) +
            (∑ e : ↥E_C, if v.1 ∈ e.1 then w₂ e else 0)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp
        map_smul' := fun r w => by
          ext v
          change (∑ e : ↥E_C, if v.1 ∈ e.1 then r * w e else 0) =
            r * (∑ e : ↥E_C, if v.1 ∈ e.1 then w e else 0)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp }
    let aug : (↥C → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ∑ v : ↥C, x v
        map_add' := fun x₁ x₂ => Finset.sum_add_distrib
        map_smul' := fun r x => by simp [Finset.mul_sum] }
    have hRangeD2_le_KerD1 : LinearMap.range d2 ≤ LinearMap.ker d1 := by
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      ext v
      change (∑ e : ↥E_C, if v.1 ∈ e.1 then (∑ f : ↥F_C, if e.1 ⊆ f.1 then c f else 0) else 0) = 0
      have hSwap :
          (∑ e : ↥E_C, if v.1 ∈ e.1 then (∑ f : ↥F_C, if e.1 ⊆ f.1 then c f else 0) else 0) =
          ∑ f : ↥F_C, ∑ e : ↥E_C, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then c f else 0 := by
        rw [← Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hv : v.1 ∈ e.1 <;> simp [hv]
      rw [hSwap]
      refine Finset.sum_eq_zero fun f _ => ?_
      have hf_mem : f.1 ∈ trisC := List.mem_toFinset.mp f.2
      by_cases hvf : v.1 ∈ f.1
      · have hErCard : (f.1.erase v.1).card = 2 := by
          rw [Finset.card_erase_of_mem hvf, hCard3 f.1 hf_mem]
        rcases Finset.card_eq_two.mp hErCard with ⟨u₁, u₂, hu12, hErEq⟩
        have hu₁_er : u₁ ∈ f.1.erase v.1 := by rw [hErEq]; simp
        have hu₂_er : u₂ ∈ f.1.erase v.1 := by rw [hErEq]; simp
        have hu₁_ne : u₁ ≠ v.1 := (Finset.mem_erase.mp hu₁_er).1
        have hu₁_f : u₁ ∈ f.1 := (Finset.mem_erase.mp hu₁_er).2
        have hu₂_ne : u₂ ≠ v.1 := (Finset.mem_erase.mp hu₂_er).1
        have hu₂_f : u₂ ∈ f.1 := (Finset.mem_erase.mp hu₂_er).2
        have he₁_mem : ({v.1, u₁} : Finset (Fin N)) ∈ E_C := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₁_ne.symm,
            f.1, hf_mem, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hvf
          · rw [Finset.mem_singleton.mp hz']; exact hu₁_f
        have he₂_mem : ({v.1, u₂} : Finset (Fin N)) ∈ E_C := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₂_ne.symm,
            f.1, hf_mem, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hvf
          · rw [Finset.mem_singleton.mp hz']; exact hu₂_f
        let e₁ : ↥E_C := ⟨{v.1, u₁}, he₁_mem⟩
        let e₂ : ↥E_C := ⟨{v.1, u₂}, he₂_mem⟩
        have he12 : e₁ ≠ e₂ := by
          intro hEq
          have hSetEq : ({v.1, u₁} : Finset (Fin N)) = {v.1, u₂} := congrArg Subtype.val hEq
          have hu₁_in : u₁ ∈ ({v.1, u₂} : Finset (Fin N)) := by rw [← hSetEq]; simp
          rcases Finset.mem_insert.mp hu₁_in with h1 | h2
          · exact hu₁_ne h1
          · exact hu12 (Finset.mem_singleton.mp h2)
        have hFilEq :
            (Finset.univ : Finset ↥E_C).filter (fun e => v.1 ∈ e.1 ∧ e.1 ⊆ f.1) = {e₁, e₂} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hve, hef⟩
            have he_card : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
            have h_er1 : (e.1.erase v.1).card = 1 := by
              rw [Finset.card_erase_of_mem hve, he_card]
            rcases Finset.card_eq_one.mp h_er1 with ⟨u, hu_eq⟩
            have hu_in_e : u ∈ e.1.erase v.1 := by rw [hu_eq]; simp
            have hu_in_f : u ∈ f.1.erase v.1 := Finset.erase_subset_erase v.1 hef hu_in_e
            have he_val : e.1 = {v.1, u} := by
              calc e.1 = insert v.1 (e.1.erase v.1) := (Finset.insert_erase hve).symm
                _ = {v.1, u} := by rw [hu_eq]
            rw [hErEq] at hu_in_f
            rcases Finset.mem_insert.mp hu_in_f with rfl | hu₂_s
            · left; exact Subtype.ext he_val
            · right; rw [Finset.mem_singleton.mp hu₂_s] at he_val; exact Subtype.ext he_val
          · rintro (rfl | rfl)
            · refine ⟨by simp [e₁], fun z hz => ?_⟩
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hvf
              · rw [Finset.mem_singleton.mp hz']; exact hu₁_f
            · refine ⟨by simp [e₂], fun z hz => ?_⟩
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hvf
              · rw [Finset.mem_singleton.mp hz']; exact hu₂_f
        rw [← Finset.sum_filter, hFilEq, Finset.sum_pair he12, CharTwo.add_self_eq_zero]
      · refine Finset.sum_eq_zero fun e _ => ?_
        have hnot : ¬ (v.1 ∈ e.1 ∧ e.1 ⊆ f.1) := fun h => hvf (h.2 h.1)
        simp [hnot]
    have hRk2_le_Ker1 :
        Module.finrank (ZMod 2) ↥(LinearMap.range d2) ≤
        Module.finrank (ZMod 2) ↥(LinearMap.ker d1) :=
      Submodule.finrank_mono hRangeD2_le_KerD1
    have hStepD1 : ∀ a b : ↥C, (∃ f ∈ trisC, a.1 ∈ f ∧ b.1 ∈ f) →
        Pi.single a (1 : ZMod 2) + Pi.single b (1 : ZMod 2) ∈ LinearMap.range d1 := by
      rintro a b ⟨f, hf, ha_f, hb_f⟩
      by_cases hab : a = b
      · subst hab
        convert Submodule.zero_mem (LinearMap.range d1)
        ext u
        simp [CharTwo.add_self_eq_zero]
      · have hab_val : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        have he_mem : ({a.1, b.1} : Finset (Fin N)) ∈ E_C := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab_val, f, hf, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact ha_f
          · rw [Finset.mem_singleton.mp hz']; exact hb_f
        let e : ↥E_C := ⟨{a.1, b.1}, he_mem⟩
        refine ⟨Pi.single e (1 : ZMod 2), ?_⟩
        ext u
        change (∑ e' : ↥E_C, if u.1 ∈ e'.1 then (Pi.single e 1 : ↥E_C → ZMod 2) e' else 0) =
          (Pi.single a 1 : ↥C → ZMod 2) u + (Pi.single b 1 : ↥C → ZMod 2) u
        rw [Finset.sum_eq_single e
          (fun e' _ he' => by simp [Pi.single_eq_of_ne he'])
          (fun he_not => absurd (Finset.mem_univ e) he_not)]
        simp only [Pi.single_eq_same]
        by_cases hua : u = a
        · subst hua
          simp [e, Pi.single_eq_of_ne hab]
        · by_cases hub : u = b
          · subst hub
            simp [e, Pi.single_eq_of_ne (Ne.symm hab)]
          · have hua_v : u.1 ≠ a.1 := fun h => hua (Subtype.ext h)
            have hub_v : u.1 ≠ b.1 := fun h => hub (Subtype.ext h)
            simp [e, hua_v, hub_v, Pi.single_eq_of_ne hua, Pi.single_eq_of_ne hub]
    have hWalkD1 : ∀ u w : Fin N,
        Relation.ReflTransGen (fun x y => ∃ f ∈ trisC, x ∈ f ∧ y ∈ f) u w →
        ∀ (hu : u ∈ C) (hw : w ∈ C),
          Pi.single (⟨u, hu⟩ : ↥C) (1 : ZMod 2) + Pi.single (⟨w, hw⟩ : ↥C) (1 : ZMod 2) ∈
            LinearMap.range d1 := by
      intro u w hwalk
      induction hwalk with
      | refl =>
        intro hu _
        convert Submodule.zero_mem (LinearMap.range d1)
        ext z
        simp [CharTwo.add_self_eq_zero]
      | @tail m b _ hstep ih =>
        intro hu hb
        rcases hstep with ⟨f, hf, hm_f, hb_f⟩
        have hm : m ∈ C := by
          rw [← hVerts]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hm_f⟩
        have h1 := ih hu hm
        have h2 := hStepD1 ⟨m, hm⟩ ⟨b, hb⟩ ⟨f, hf, hm_f, hb_f⟩
        convert Submodule.add_mem (LinearMap.range d1) h1 h2 using 1
        ext z
        simp only [Pi.add_apply]
        have hself : (Pi.single (⟨m, hm⟩ : ↥C) 1 : ↥C → ZMod 2) z +
            (Pi.single (⟨m, hm⟩ : ↥C) 1 : ↥C → ZMod 2) z = 0 :=
          CharTwo.add_self_eq_zero _
        calc (Pi.single (⟨u, hu⟩ : ↥C) 1 : ↥C → ZMod 2) z +
                (Pi.single (⟨b, hb⟩ : ↥C) 1 : ↥C → ZMod 2) z
            = (Pi.single (⟨u, hu⟩ : ↥C) 1 : ↥C → ZMod 2) z + 0 +
                (Pi.single (⟨b, hb⟩ : ↥C) 1 : ↥C → ZMod 2) z := by simp
          _ = (Pi.single (⟨u, hu⟩ : ↥C) 1 : ↥C → ZMod 2) z +
              ((Pi.single (⟨m, hm⟩ : ↥C) 1 : ↥C → ZMod 2) z +
                (Pi.single (⟨m, hm⟩ : ↥C) 1 : ↥C → ZMod 2) z) +
              (Pi.single (⟨b, hb⟩ : ↥C) 1 : ↥C → ZMod 2) z := by rw [hself]
          _ = ((Pi.single (⟨u, hu⟩ : ↥C) 1 : ↥C → ZMod 2) z +
                (Pi.single (⟨m, hm⟩ : ↥C) 1 : ↥C → ZMod 2) z) +
              ((Pi.single (⟨m, hm⟩ : ↥C) 1 : ↥C → ZMod 2) z +
                (Pi.single (⟨b, hb⟩ : ↥C) 1 : ↥C → ZMod 2) z) := by
              abel
    obtain ⟨v₀, hv₀⟩ := hConn.1
    let vhat₀ : ↥C := ⟨v₀, hv₀⟩
    have hKerAug_le_RangeD1 : LinearMap.ker aug ≤ LinearMap.range d1 := by
      intro x hx
      have hsum0 : ∑ v : ↥C, x v = 0 := LinearMap.mem_ker.mp hx
      have hmem :
          ∑ v : ↥C, x v • (Pi.single vhat₀ (1 : ZMod 2) + Pi.single v (1 : ZMod 2)) ∈
            LinearMap.range d1 :=
        Submodule.sum_mem _ fun v _ =>
          Submodule.smul_mem _ _ (hWalkD1 v₀ v.1 (hConn.2 v₀ hv₀ v.1 v.2) hv₀ v.2)
      convert hmem using 1
      ext u
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul, hsum0, zero_mul, zero_add]
      rw [Finset.sum_eq_single u
        (fun v _ hvu => by simp [Pi.single_eq_of_ne (Ne.symm hvu)])
        (fun hu_not => absurd (Finset.mem_univ u) hu_not)]
      simp
    have hAugRN :
        Module.finrank (ZMod 2) ↥(LinearMap.range aug) +
        Module.finrank (ZMod 2) ↥(LinearMap.ker aug) = C.card := by
      rw [LinearMap.finrank_range_add_finrank_ker aug, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe]
    have hAugRkLe1 : Module.finrank (ZMod 2) ↥(LinearMap.range aug) ≤ 1 := by
      calc Module.finrank (ZMod 2) ↥(LinearMap.range aug)
          ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
        _ = 1 := Module.finrank_self (ZMod 2)
    have hKerAug_le_Rk1 :
        Module.finrank (ZMod 2) ↥(LinearMap.ker aug) ≤
        Module.finrank (ZMod 2) ↥(LinearMap.range d1) :=
      Submodule.finrank_mono hKerAug_le_RangeD1
    obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil trisC hTris_ne
    let fhat₀ : ↥F_C := ⟨f₀, List.mem_toFinset.mpr hf₀⟩
    let ev₀ : ↥(LinearMap.ker d2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w => w.1 fhat₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hKerEv0 : LinearMap.ker ev₀ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw0
      have hw_ker : d2 w.1 = 0 := LinearMap.mem_ker.mp w.2
      have hw_f0 : w.1 fhat₀ = 0 := LinearMap.mem_ker.mp hw0
      have hConstEdge : ∀ (h₁ h₂ : ↥F_C) (e : ↥E_C),
          e.1 ⊆ h₁.1 → e.1 ⊆ h₂.1 → w.1 h₁ = w.1 h₂ := by
        intro h₁ h₂ e he₁ he₂
        by_cases h12 : h₁ = h₂
        · rw [h12]
        · have hLen2 : (trisC.filter (fun f => decide (e.1 ⊆ f))).length = 2 :=
            hEdge2 e.1 e.2
          rcases hfl : trisC.filter (fun f => decide (e.1 ⊆ f)) with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩
          · rw [hfl] at hLen2; simp at hLen2
          · rw [hfl] at hLen2; simp at hLen2
          · have hSubEq : (Finset.univ : Finset ↥F_C).filter (fun f => e.1 ⊆ f.1) = {h₁, h₂} := by
              have hIn12 : ∀ f : ↥F_C, e.1 ⊆ f.1 → f.1 = x₁ ∨ f.1 = x₂ := by
                intro f hef
                have hmem_fl : f.1 ∈ trisC.filter (fun g => decide (e.1 ⊆ g)) :=
                  List.mem_filter.mpr ⟨List.mem_toFinset.mp f.2, decide_eq_true hef⟩
                rw [hfl] at hmem_fl
                simpa using hmem_fl
              have hCardLe2 : ((Finset.univ : Finset ↥F_C).filter (fun f => e.1 ⊆ f.1)).card ≤ 2 := by
                have hImgSub :
                    ((Finset.univ : Finset ↥F_C).filter (fun f => e.1 ⊆ f.1)).image Subtype.val ⊆
                    ({x₁, x₂} : Finset (Finset (Fin N))) := by
                  intro y hy
                  rcases Finset.mem_image.mp hy with ⟨f, hf_fil, rfl⟩
                  rcases hIn12 f (Finset.mem_filter.mp hf_fil).2 with h_eq | h_eq <;> simp [h_eq]
                calc ((Finset.univ : Finset ↥F_C).filter (fun f => e.1 ⊆ f.1)).card
                    = (((Finset.univ : Finset ↥F_C).filter (fun f => e.1 ⊆ f.1)).image Subtype.val).card :=
                      (Finset.card_image_of_injective _ Subtype.val_injective).symm
                  _ ≤ ({x₁, x₂} : Finset (Finset (Fin N))).card := Finset.card_le_card hImgSub
                  _ ≤ 2 := Finset.card_le_two
              refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair h12]; exact hCardLe2)).symm
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩
              · rw [Finset.mem_singleton.mp hx']
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂⟩
            have hEval0 : (d2 w.1) e = 0 := by rw [hw_ker]; rfl
            change (∑ f : ↥F_C, if e.1 ⊆ f.1 then w.1 f else 0) = 0 at hEval0
            rw [← Finset.sum_filter, hSubEq, Finset.sum_pair h12] at hEval0
            exact CharTwo.add_eq_zero.mp hEval0
          · rw [hfl] at hLen2; simp at hLen2
      have hConstVert : ∀ (h₁ h₂ : ↥F_C) (v : Fin N),
          v ∈ h₁.1 → v ∈ h₂.1 → w.1 h₁ = w.1 h₂ := by
        intro h₁ h₂ v hv₁ hv₂
        have hf₁_mem : h₁.1 ∈ trisC := List.mem_toFinset.mp h₁.2
        have hf₂_mem : h₂.1 ∈ trisC := List.mem_toFinset.mp h₂.2
        have hv_surf : v ∈ surf2Verts N trisC :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁.1, hf₁_mem, hv₁⟩
        let lkEdges := (trisC.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        have hLkConn : IsSimpleGraphConn lkVerts lkEdges := (hLk v hv_surf).1
        have hSameRay : ∀ (u : Fin N) (g₁ g₂ : ↥F_C),
            v ∈ g₁.1 → u ∈ g₁.1 \ {v} → v ∈ g₂.1 → u ∈ g₂.1 \ {v} → w.1 g₁ = w.1 g₂ := by
          intro u g₁ g₂ hvg₁ hug₁ hvg₂ hug₂
          have huv : v ≠ u := fun h => (Finset.mem_sdiff.mp hug₁).2 (Finset.mem_singleton.mpr h.symm)
          have he_mem : ({v, u} : Finset (Fin N)) ∈ E_C := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv,
              g₁.1, List.mem_toFinset.mp g₁.2, ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hvg₁
            · rw [Finset.mem_singleton.mp hz']; exact (Finset.mem_sdiff.mp hug₁).1
          refine hConstEdge g₁ g₂ ⟨{v, u}, he_mem⟩ ?_ ?_
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hvg₁
            · rw [Finset.mem_singleton.mp hz']; exact (Finset.mem_sdiff.mp hug₁).1
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hvg₂
            · rw [Finset.mem_singleton.mp hz']; exact (Finset.mem_sdiff.mp hug₂).1
        have hLkWalk : ∀ a b : Fin N,
            Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s) a b →
            ∀ (g₁ g₂ : ↥F_C),
              v ∈ g₁.1 → a ∈ g₁.1 \ {v} → v ∈ g₂.1 → b ∈ g₂.1 \ {v} → w.1 g₁ = w.1 g₂ := by
          intro a b hwk
          induction hwk with
          | refl =>
            intro g₁ g₂ hvg₁ hag₁ hvg₂ hag₂
            exact hSameRay a g₁ g₂ hvg₁ hag₁ hvg₂ hag₂
          | @tail m b _ hstep ih =>
            intro g₁ g₂ hvg₁ hag₁ hvg₂ hbg₂
            rcases hstep with ⟨s, hs_lk, hm_s, hb_s⟩
            rcases List.mem_map.mp hs_lk with ⟨f_s, hf_fil, rfl⟩
            have hf_s_mem : f_s ∈ trisC := (List.mem_filter.mp hf_fil).1
            have hv_fs : v ∈ f_s := of_decide_eq_true (List.mem_filter.mp hf_fil).2
            let g_s : ↥F_C := ⟨f_s, List.mem_toFinset.mpr hf_s_mem⟩
            exact (ih g₁ g_s hvg₁ hag₁ hv_fs hm_s).trans
              (hSameRay b g_s g₂ hv_fs hb_s hvg₂ hbg₂)
        have hEr1_pos : 0 < (h₁.1 \ {v}).card := by
          have : (h₁.1 \ {v}).card = (h₁.1.erase v).card := by rw [Finset.sdiff_singleton_eq_erase]
          rw [this, Finset.card_erase_of_mem hv₁, hCard3 h₁.1 hf₁_mem]
          omega
        have hEr2_pos : 0 < (h₂.1 \ {v}).card := by
          have : (h₂.1 \ {v}).card = (h₂.1.erase v).card := by rw [Finset.sdiff_singleton_eq_erase]
          rw [this, Finset.card_erase_of_mem hv₂, hCard3 h₂.1 hf₂_mem]
          omega
        obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hEr1_pos
        obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hEr2_pos
        have hu₁_lk : u₁ ∈ lkVerts := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁.1 \ {v}, ?_, hu₁⟩
          exact List.mem_map.mpr ⟨h₁.1, List.mem_filter.mpr ⟨hf₁_mem, decide_eq_true hv₁⟩, rfl⟩
        have hu₂_lk : u₂ ∈ lkVerts := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂.1 \ {v}, ?_, hu₂⟩
          exact List.mem_map.mpr ⟨h₂.1, List.mem_filter.mpr ⟨hf₂_mem, decide_eq_true hv₂⟩, rfl⟩
        exact hLkWalk u₁ u₂ (hLkConn.2 u₁ hu₁_lk u₂ hu₂_lk) h₁ h₂ hv₁ hu₁ hv₂ hu₂
      have hGlobalWalk : ∀ a b : Fin N,
          Relation.ReflTransGen (fun x y => ∃ f ∈ trisC, x ∈ f ∧ y ∈ f) a b →
          ∀ (g₁ g₂ : ↥F_C), a ∈ g₁.1 → b ∈ g₂.1 → w.1 g₁ = w.1 g₂ := by
        intro a b hwk
        induction hwk with
        | refl =>
          intro g₁ g₂ hag₁ hag₂
          exact hConstVert g₁ g₂ a hag₁ hag₂
        | @tail m b _ hstep ih =>
          intro g₁ g₂ hag₁ hbg₂
          rcases hstep with ⟨f_s, hf_s, hm_fs, hb_fs⟩
          let g_s : ↥F_C := ⟨f_s, List.mem_toFinset.mpr hf_s⟩
          exact (ih g₁ g_s hag₁ hm_fs).trans (hConstVert g_s g₂ b hb_fs hbg₂)
      ext h
      change w.1 h = 0
      have hf₀_pos : 0 < f₀.card := by rw [hCard3 f₀ hf₀]; omega
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hf₀_pos
      have hh_mem : h.1 ∈ trisC := List.mem_toFinset.mp h.2
      have hh_pos : 0 < h.1.card := by rw [hCard3 h.1 hh_mem]; omega
      obtain ⟨a_h, ha_h⟩ := Finset.card_pos.mp hh_pos
      have ha₀_C : a₀ ∈ C := by
        rw [← hVerts]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, ha₀⟩
      have ha_h_C : a_h ∈ C := by
        rw [← hVerts]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, hh_mem, ha_h⟩
      rw [hGlobalWalk a_h a₀ (hConn.2 a_h ha_h_C a₀ ha₀_C) h fhat₀ ha_h ha₀, hw_f0]
    have hEvRN :
        Module.finrank (ZMod 2) ↥(LinearMap.range ev₀) +
        Module.finrank (ZMod 2) ↥(LinearMap.ker ev₀) =
        Module.finrank (ZMod 2) ↥(LinearMap.ker d2) :=
      LinearMap.finrank_range_add_finrank_ker ev₀
    rw [hKerEv0, finrank_bot, add_zero] at hEvRN
    have hKer2Le1 : Module.finrank (ZMod 2) ↥(LinearMap.ker d2) ≤ 1 := by
      rw [← hEvRN]
      calc Module.finrank (ZMod 2) ↥(LinearMap.range ev₀)
          ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
        _ = 1 := Module.finrank_self (ZMod 2)
    have hD2RN :
        Module.finrank (ZMod 2) ↥(LinearMap.range d2) +
        Module.finrank (ZMod 2) ↥(LinearMap.ker d2) = trisC.length := by
      rw [LinearMap.finrank_range_add_finrank_ker d2, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, hFC_card]
    have hD1RN :
        Module.finrank (ZMod 2) ↥(LinearMap.range d1) +
        Module.finrank (ZMod 2) ↥(LinearMap.ker d1) = (surf2Edges N trisC).card := by
      rw [LinearMap.finrank_range_add_finrank_ker d1, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe]
    omega

  intro W₁₁ t₀ M ι f_minus X C σ W hState hC trisC
  rcases hState with
    ⟨hFC1, _hPre, _hInj, _hCarr, _hBdry, _hf_bdry, _hf_sub, _hf_img, _hAm,
     hClosedX, hVertsX, _hNotSub, _hEdgesX, hDisjBdry, hZeroIff, hPmOne, hNoMix, hTwoSided,
     _hWlen, _hWstep, _hWcross⟩
  have hBdryAvoid : ∀ t ∈ M.tets, (zhTetFinset t ∩ X).Nonempty →
      ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f :=
    fun t ht hne => (hDisjBdry t ht hne).2
  have hOri : FC1EDCoherentOriSurf2 M.n C trisC :=
    hS1 M X C σ hFC1.2.1 hFC1.2.2.1 hFC1.2.2.2.2.1 hFC1.2.2.2.2.2.1
      hClosedX hVertsX hBdryAvoid hZeroIff hPmOne hNoMix hTwoSided hC
  have hEven : 2 ∣ ((C.card : ℤ) - ((surf2Edges M.n trisC).card : ℤ) + (trisC.length : ℤ)) :=
    hS2 M.n C trisC hOri
  have hLe2 : (C.card : ℤ) - ((surf2Edges M.n trisC).card : ℤ) + (trisC.length : ℤ) ≤ 2 :=
    hS3 M.n C trisC hOri.2.1 hOri.2.2.1 hOri.2.2.2.1
  refine ⟨hOri, ?_⟩
  rcases hEven with ⟨k, hk⟩
  change (C.card : ℤ) - ((surf2Edges M.n trisC).card : ℤ) + (trisC.length : ℤ) =
    2 - 2 * ((((2 - ((C.card : ℤ) - ((surf2Edges M.n trisC).card : ℤ) + (trisC.length : ℤ))) / 2).toNat) : ℤ)
  omega


theorem fc1ed_no_sphere_cap_via_two_cone_suspension : (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    ∀ (N : ℕ)
      (C : Finset (Fin N))
      (trisC tris_rem tris_D : List (Finset (Fin N)))
      (γ : ℝ → (Fin N → ℝ))
      (p₀ : Fin N → ℝ)
      (r₀ : (Fin N → ℝ) → (Fin N → ℝ)),
      FC1EDCoherentOriSurf2 N C trisC →
      (C.card : ℤ) - ((surf2Edges N trisC).card : ℤ) + (trisC.length : ℤ) = 2 →
      (∀ f ∈ tris_D, f ∈ trisC) →
      (∀ f ∈ trisC, f ∈ tris_rem ∨ f ∈ tris_D) →
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (surf2Carrier N tris_rem ∩ surf2Carrier N tris_D) →
      ¬ IsZHNullhomotopicLoopIn (surf2Carrier N tris_rem) γ →
      p₀ ∈ surf2Carrier N tris_D \ surf2Carrier N tris_rem →
      ContinuousOn r₀ (surf2Carrier N tris_D \ {p₀}) →
      Set.MapsTo r₀ (surf2Carrier N tris_D \ {p₀})
        (surf2Carrier N tris_rem ∩ surf2Carrier N tris_D) →
      (∀ w ∈ surf2Carrier N tris_rem ∩ surf2Carrier N tris_D, r₀ w = w) →
      False :=
by
  classical
  intro hEquiv N C trisC tris_rem tris_D γ p₀ r₀
    hOri hChi hSubD hCover hContγ hLoopγ hMapsγ hEssγ hp₀ hrCont hrMaps hrId

  
  
  
  have hFilterMapLen : ∀ {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool) (L : List α),
      (∀ x ∈ L, p (f x) = q x) → ((L.map f).filter p).length = (L.filter q).length := by
    intro α β f p q L hfg
    rw [List.filter_map, List.length_map]
    congr 1
    exact List.filter_congr hfg

  have hFilterEqLen : ∀ {α : Type} [DecidableEq α] (L : List α) (a : α),
      L.Nodup → a ∈ L → (L.filter (fun b => decide (a = b))).length = 1 := by
    intro α _ L a hnd ha
    induction L with
    | nil => cases ha
    | cons hd tl ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp ha with rfl | htl
      · simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons]
        have hEmpty : tl.filter (fun b => decide (a = b)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          simp only [decide_eq_true_eq]
          rintro rfl
          exact hnd.1 hb
        rw [hEmpty]; rfl
      · have hne : a ≠ hd := fun h => hnd.1 (h ▸ htl)
        simp only [List.filter_cons, decide_eq_true_eq, hne, ↓reduceIte]
        exact ih hnd.2 htl

  have hSymmRTG : ∀ {α : Type} {r : α → α → Prop},
      (∀ x y, r x y → r y x) → ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := by
    intro α r hsymm a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hstep _ ih => exact Relation.ReflTransGen.tail ih (hsymm _ _ hstep)

  have hHubConn : ∀ {k : ℕ} (verts : Finset (Fin k)) (cells : List (Finset (Fin k))) (hub : Fin k),
      hub ∈ verts →
      (∀ w ∈ verts, Relation.ReflTransGen (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c) w hub) →
      IsSimpleGraphConn verts cells := by
    intro k verts cells hub hhub hToHub
    refine ⟨⟨hub, hhub⟩, fun u hu v hv => ?_⟩
    exact (hToHub u hu).trans
      (@hSymmRTG (Fin k) (fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c)
        (fun _ _ ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩) v hub (hToHub v hv))

  have hDoubleCount2 : ∀ {k : ℕ} (V : Finset (Fin k)) (L : List (Finset (Fin k))),
      (∀ s ∈ L, s.card = 2 ∧ s ⊆ V) →
      (∑ u ∈ V, (L.filter (fun s => decide (u ∈ s))).length) = 2 * L.length := by
    intro k V L hL
    induction L with
    | nil => simp
    | cons s tl ih =>
      obtain ⟨hscard, hsV⟩ := hL s List.mem_cons_self
      have htl : ∀ s' ∈ tl, s'.card = 2 ∧ s' ⊆ V :=
        fun s' hs' => hL s' (List.mem_cons_of_mem s hs')
      have hStep : ∀ u : Fin k,
          ((s :: tl).filter (fun d => decide (u ∈ d))).length =
            (if u ∈ s then 1 else 0) + (tl.filter (fun d => decide (u ∈ d))).length := by
        intro u
        by_cases hu : u ∈ s <;> simp [hu, Nat.add_comm]
      simp_rw [hStep, Finset.sum_add_distrib]
      have hSumS : (∑ u ∈ V, if u ∈ s then (1 : ℕ) else 0) = 2 := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hFiltEq : V.filter (fun u => u ∈ s) = s := by
          ext u
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun hu => ⟨hsV hu, hu⟩⟩
        rw [hFiltEq, hscard]
      rw [hSumS, ih htl, List.length_cons]
      omega

  have hGraphConn_map_iff : ∀ {k₁ k₂ : ℕ} (φ : Fin k₁ → Fin k₂),
      Function.Injective φ →
      ∀ (V : Finset (Fin k₁)) (L : List (Finset (Fin k₁))),
        IsSimpleGraphConn (V.image φ) (L.map (fun s => s.image φ)) ↔ IsSimpleGraphConn V L := by
    intro k₁ k₂ φ hφ V L
    constructor
    · rintro ⟨hne, hreach⟩
      rcases Finset.image_nonempty.mp hne with ⟨x₀, hx₀⟩
      refine ⟨⟨x₀, hx₀⟩, fun u hu v hv => ?_⟩
      have hrt := hreach (φ u) (Finset.mem_image_of_mem φ hu) (φ v) (Finset.mem_image_of_mem φ hv)
      have hPull : ∀ (x' y' : Fin k₂),
          Relation.ReflTransGen
            (fun a' b' => ∃ c' ∈ L.map (fun s => s.image φ), a' ∈ c' ∧ b' ∈ c') x' y' →
          ∀ (x y : Fin k₁), φ x = x' → φ y = y' →
            Relation.ReflTransGen (fun a b => ∃ c ∈ L, a ∈ c ∧ b ∈ c) x y := by
        intro x' y' hxy'
        induction hxy' using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro x y hx hy
          rw [hφ (hx.trans hy.symm)]
        | head hstep _ ih =>
          intro x y hx hy
          rcases hstep with ⟨c', hc', hx_c', hz_c'⟩
          rcases List.mem_map.mp hc' with ⟨s, hs, rfl⟩
          rw [← hx] at hx_c'
          rcases Finset.mem_image.mp hx_c' with ⟨x₁, hx₁, hx_eq⟩
          have hx_mem : x ∈ s := hφ hx_eq ▸ hx₁
          rcases Finset.mem_image.mp hz_c' with ⟨z, hz_mem, rfl⟩
          exact Relation.ReflTransGen.head ⟨s, hs, hx_mem, hz_mem⟩ (ih z y rfl hy)
      exact hPull (φ u) (φ v) hrt u v rfl rfl
    · rintro ⟨⟨x₀, hx₀⟩, hreach⟩
      have hPush : ∀ (x y : Fin k₁),
          Relation.ReflTransGen (fun a b => ∃ c ∈ L, a ∈ c ∧ b ∈ c) x y →
          Relation.ReflTransGen
            (fun a' b' => ∃ c' ∈ L.map (fun s => s.image φ), a' ∈ c' ∧ b' ∈ c') (φ x) (φ y) := by
        intro x y hxy
        induction hxy using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | head hstep _ ih =>
          rcases hstep with ⟨s, hs, ha, hb⟩
          exact Relation.ReflTransGen.head
            ⟨s.image φ, List.mem_map_of_mem hs,
             Finset.mem_image_of_mem φ ha, Finset.mem_image_of_mem φ hb⟩ ih
      refine ⟨⟨φ x₀, Finset.mem_image_of_mem φ hx₀⟩, fun u' hu' v' hv' => ?_⟩
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      exact hPush u v (hreach u hu v hv)

  have hSurfMapProps : ∀ {k₁ k₂ : ℕ} (φ : Fin k₁ → Fin k₂),
      Function.Injective φ →
      ∀ (L : List (Finset (Fin k₁))),
        let L' := L.map (fun s => s.image φ)
        surf2Verts k₂ L' = (surf2Verts k₁ L).image φ ∧
        (surf2Edges k₂ L').card = (surf2Edges k₁ L).card ∧
        (IsClosedCombSurf2 k₂ L' ↔ IsClosedCombSurf2 k₁ L) := by
    intro k₁ k₂ φ hφ L L'
    have hImgInj : Function.Injective (fun s : Finset (Fin k₁) => s.image φ) :=
      Finset.image_injective hφ
    have hVerts : surf2Verts k₂ L' = (surf2Verts k₁ L).image φ := by
      ext y
      simp only [surf2Verts, L', Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨s, hs, hx⟩, rfl⟩
      · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩
        exact ⟨s.image φ, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem φ hx⟩
    have hEdgesEq : surf2Edges k₂ L' = (surf2Edges k₁ L).image (fun e => e.image φ) := by
      ext e'
      simp only [surf2Edges, L', Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨hcard, _, ⟨s, hs, rfl⟩, hsub⟩
        let e : Finset (Fin k₁) := Finset.univ.filter (fun x => φ x ∈ e')
        have he_img : e.image φ = e' := by
          ext y
          simp only [e, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy
            rcases Finset.mem_image.mp (hsub hy) with ⟨x, _, rfl⟩
            exact ⟨x, hy, rfl⟩
        have he_card : e.card = 2 := by
          rw [← Finset.card_image_of_injective e hφ, he_img, hcard]
        have he_sub : e ⊆ s :=
          (Finset.image_subset_image_iff hφ).mp (he_img.symm ▸ hsub)
        exact ⟨e, ⟨he_card, s, hs, he_sub⟩, he_img⟩
      · rintro ⟨e, ⟨he_card, s, hs, he_sub⟩, rfl⟩
        exact ⟨by rw [Finset.card_image_of_injective e hφ, he_card],
          s.image φ, ⟨s, hs, rfl⟩, Finset.image_subset_image he_sub⟩
    have hEdgesCard : (surf2Edges k₂ L').card = (surf2Edges k₁ L).card := by
      rw [hEdgesEq, Finset.card_image_of_injective _ hImgInj]
    have hFiltSub : ∀ e : Finset (Fin k₁),
        (L'.filter (fun f' => decide (e.image φ ⊆ f'))).length =
          (L.filter (fun s => decide (e ⊆ s))).length := by
      intro e
      exact hFilterMapLen (fun s : Finset (Fin k₁) => s.image φ)
        (fun f' => decide (e.image φ ⊆ f')) (fun s => decide (e ⊆ s)) L
        (fun s _ => decide_eq_decide.mpr (Finset.image_subset_image_iff hφ))
    have hLkEdgesEq : ∀ v : Fin k₁,
        (L'.filter (fun f' => decide (φ v ∈ f'))).map (fun f' => f' \ {φ v}) =
          ((L.filter (fun s => decide (v ∈ s))).map (fun s => s \ {v})).map
            (fun d => d.image φ) := by
      intro v
      dsimp only [L']
      rw [List.filter_map, List.map_map, List.map_map]
      have hFiltV : L.filter ((fun f' => decide (φ v ∈ f')) ∘ fun s => s.image φ) =
          L.filter (fun s => decide (v ∈ s)) := by
        refine List.filter_congr fun s _ => ?_
        simp only [Function.comp_apply, decide_eq_decide, Finset.mem_image]
        exact ⟨fun ⟨x, hx, hxv⟩ => hφ hxv ▸ hx, fun hv => ⟨v, hv, rfl⟩⟩
      rw [hFiltV]
      refine List.map_congr_left fun s _ => ?_
      ext y
      simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        exact ⟨x, ⟨hx, fun h => hne (congrArg φ h)⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun h => hne (hφ h)⟩
    have hLkVertsEq : ∀ (lkE : List (Finset (Fin k₁))),
        Finset.univ.filter (fun u' => ∃ d' ∈ lkE.map (fun d => d.image φ), u' ∈ d') =
          (Finset.univ.filter (fun u => ∃ d ∈ lkE, u ∈ d)).image φ := by
      intro lkE
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨d, hd, rfl⟩, hy⟩
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨d, hd, hx⟩, rfl⟩
      · rintro ⟨x, ⟨d, hd, hx⟩, rfl⟩
        exact ⟨d.image φ, ⟨d, hd, rfl⟩, Finset.mem_image_of_mem φ hx⟩
    have hLkDegEq : ∀ (lkE : List (Finset (Fin k₁))) (u : Fin k₁),
        ((lkE.map (fun d => d.image φ)).filter (fun d' => decide (φ u ∈ d'))).length =
          (lkE.filter (fun d => decide (u ∈ d))).length := by
      intro lkE u
      exact hFilterMapLen (fun d : Finset (Fin k₁) => d.image φ)
        (fun d' => decide (φ u ∈ d')) (fun d => decide (u ∈ d)) lkE
        (fun d _ => by
          simp only [decide_eq_decide, Finset.mem_image]
          exact ⟨fun ⟨x, hx, hxu⟩ => hφ hxu ▸ hx, fun hu => ⟨u, hu, rfl⟩⟩)
    refine ⟨hVerts, hEdgesCard, ?_⟩
    constructor
    · rintro ⟨hNe', hNodup', hCard3', hMult2', hLk'⟩
      refine ⟨fun h => hNe' (by simp [L', h]),
        (List.nodup_map_iff hImgInj).mp hNodup',
        fun s hs => ?_, fun e he => ?_, fun v hv => ?_⟩
      · have hc := hCard3' (s.image φ) (List.mem_map_of_mem hs)
        rwa [Finset.card_image_of_injective s hφ] at hc
      · rw [← hFiltSub e]
        exact hMult2' (e.image φ) (by rw [hEdgesEq]; exact Finset.mem_image_of_mem _ he)
      · obtain ⟨hConn', hDeg'⟩ := hLk' (φ v) (by rw [hVerts]; exact Finset.mem_image_of_mem φ hv)
        rw [hLkEdgesEq v, hLkVertsEq] at hConn' hDeg'
        refine ⟨(hGraphConn_map_iff φ hφ _ _).mp hConn', fun u hu => ?_⟩
        rw [← hLkDegEq _ u]
        exact hDeg' (φ u) (Finset.mem_image_of_mem φ hu)
    · rintro ⟨hNe, hNodup, hCard3, hMult2, hLk⟩
      refine ⟨by simp [L', hNe],
        (List.nodup_map_iff hImgInj).mpr hNodup,
        fun f' hf' => ?_, fun e' he' => ?_, fun v' hv' => ?_⟩
      · rcases List.mem_map.mp hf' with ⟨s, hs, rfl⟩
        rw [Finset.card_image_of_injective s hφ]
        exact hCard3 s hs
      · rw [hEdgesEq] at he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        rw [hFiltSub e]
        exact hMult2 e he
      · rw [hVerts] at hv'
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        obtain ⟨hConn, hDeg⟩ := hLk v hv
        dsimp only
        rw [hLkEdgesEq v, hLkVertsEq]
        refine ⟨(hGraphConn_map_iff φ hφ _ _).mpr hConn, fun u' hu' => ?_⟩
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rw [hLkDegEq _ u]
        exact hDeg u hu

  
  
  
  obtain ⟨hC_ne, hClosedC, hVertsEqC, hConnC, oriTris, hOriMap, hNoDupDir⟩ := hOri
  let m : ℕ := C.card
  let e_C : ↥C ≃ Fin m := C.equivFin
  let ι_C : Fin m → Fin N := fun i => (e_C.symm i).1
  have hι_inj : Function.Injective ι_C := Subtype.val_injective.comp e_C.symm.injective
  have hι_mem : ∀ i : Fin m, ι_C i ∈ C := fun i => (e_C.symm i).2
  have hι_apply : ∀ (x : Fin N) (hx : x ∈ C), ι_C (e_C ⟨x, hx⟩) = x :=
    fun x hx => congrArg Subtype.val (e_C.symm_apply_apply ⟨x, hx⟩)
  have heC_apply : ∀ i : Fin m, e_C ⟨ι_C i, hι_mem i⟩ = i :=
    fun i => e_C.apply_symm_apply i
  have hUnivImgC : (Finset.univ : Finset (Fin m)).image ι_C = C := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hι_mem i, fun hx => ⟨e_C ⟨x, hx⟩, hι_apply x hx⟩⟩

  have hOriMemC : ∀ q ∈ oriTris, q.1 ∈ C ∧ q.2.1 ∈ C ∧ q.2.2 ∈ C := by
    intro q hq
    have hfq : ({q.1, q.2.1, q.2.2} : Finset (Fin N)) ∈ trisC := by
      rw [← hOriMap]
      exact List.mem_map_of_mem hq
    have hSub : ({q.1, q.2.1, q.2.2} : Finset (Fin N)) ⊆ C := by
      intro z hz
      rw [← hVertsEqC, surf2Verts, Finset.mem_filter]
      exact ⟨Finset.mem_univ z, _, hfq, hz⟩
    exact ⟨hSub (by simp), hSub (by simp), hSub (by simp)⟩

  let mapOri : {q // q ∈ oriTris} → Fin m × Fin m × Fin m := fun ⟨q, hq⟩ =>
    (e_C ⟨q.1, (hOriMemC q hq).1⟩,
     e_C ⟨q.2.1, (hOriMemC q hq).2.1⟩,
     e_C ⟨q.2.2, (hOriMemC q hq).2.2⟩)
  let oriTris_m : List (Fin m × Fin m × Fin m) := oriTris.attach.map mapOri
  let triSet3 : ∀ {k : ℕ}, (Fin k × Fin k × Fin k) → Finset (Fin k) :=
    fun q => {q.1, q.2.1, q.2.2}
  let tris_m : List (Finset (Fin m)) := oriTris_m.map triSet3

  have hTrisMapEq : tris_m.map (fun s => s.image ι_C) = trisC := by
    rw [← hOriMap]
    refine List.ext_getElem ?_ fun idx h₁ h₂ => ?_
    · simp [tris_m, oriTris_m]
    · simp only [tris_m, oriTris_m, List.getElem_map, List.getElem_attach, triSet3, mapOri,
        Finset.image_insert, Finset.image_singleton, hι_apply]

  obtain ⟨hVertsMap_m, hEdgesCard_m, hClosedIff_m⟩ := hSurfMapProps ι_C hι_inj tris_m
  rw [hTrisMapEq] at hVertsMap_m hEdgesCard_m hClosedIff_m
  have hClosed_m : IsClosedCombSurf2 m tris_m := hClosedIff_m.mp hClosedC
  have hVerts_m : surf2Verts m tris_m = Finset.univ := by
    apply Finset.image_injective hι_inj
    rw [← hVertsMap_m, hVertsEqC, hUnivImgC]
  have hConn_m : IsSimpleGraphConn (Finset.univ : Finset (Fin m)) tris_m := by
    apply (hGraphConn_map_iff ι_C hι_inj Finset.univ tris_m).mp
    rwa [hUnivImgC, hTrisMapEq]
  have hLen_m : tris_m.length = trisC.length := by
    have hL := congrArg List.length hTrisMapEq
    rwa [List.length_map] at hL
  have hChi_m : (m : ℤ) - ((surf2Edges m tris_m).card : ℤ) + (tris_m.length : ℤ) = 2 := by
    dsimp only [m]
    rw [← hEdgesCard_m, hLen_m]
    exact hChi
  have hNoDupDir_m : ∀ p₁ ∈ oriTris_m, ∀ p₂ ∈ oriTris_m, p₁ ≠ p₂ →
      ∀ a b : Fin m, ¬ (fc1edTriHasDirEdge p₁ a b = true ∧ fc1edTriHasDirEdge p₂ a b = true) := by
    intro p₁ hp₁ p₂ hp₂ hp_ne a b
    rcases List.mem_map.mp hp₁ with ⟨⟨q₁, hq₁⟩, _, rfl⟩
    rcases List.mem_map.mp hp₂ with ⟨⟨q₂, hq₂⟩, _, rfl⟩
    have hq_ne : q₁ ≠ q₂ := by
      rintro rfl
      exact hp_ne rfl
    have hDirEq : ∀ (q : Fin N × Fin N × Fin N) (hq : q ∈ oriTris),
        fc1edTriHasDirEdge (mapOri ⟨q, hq⟩) a b = fc1edTriHasDirEdge q (ι_C a) (ι_C b) := by
      intro q hq
      simp only [fc1edTriHasDirEdge, mapOri, decide_eq_decide]
      have hEqIff : ∀ (z : Fin N) (hz : z ∈ C) (w : Fin m),
          w = e_C ⟨z, hz⟩ ↔ ι_C w = z := by
        intro z hz w
        constructor
        · rintro rfl; exact hι_apply z hz
        · intro hw; subst hw; exact (heC_apply w).symm
      rw [hEqIff, hEqIff, hEqIff, hEqIff, hEqIff, hEqIff]
    rw [hDirEq q₁ hq₁, hDirEq q₂ hq₂]
    exact hNoDupDir q₁ hq₁ q₂ hq₂ hq_ne (ι_C a) (ι_C b)

  
  
  
  let emb : Fin m → Fin (m + 2) := Fin.castAdd 2
  let v_neg : Fin (m + 2) := ⟨m, by omega⟩
  let v_pos : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hemb_inj : Function.Injective emb := Fin.castAdd_injective m 2
  have hemb_ne_neg : ∀ i : Fin m, emb i ≠ v_neg := by
    intro i h; have := congrArg Fin.val h; exact absurd this (by dsimp [emb, v_neg]; omega)
  have hemb_ne_pos : ∀ i : Fin m, emb i ≠ v_pos := by
    intro i h; have := congrArg Fin.val h; exact absurd this (by dsimp [emb, v_pos]; omega)
  have hpos_ne_neg : v_pos ≠ v_neg := by
    intro h; have := congrArg Fin.val h; dsimp [v_pos, v_neg] at this; omega
  have hFinCases : ∀ w : Fin (m + 2),
      (∃ i : Fin m, w = emb i) ∨ w = v_neg ∨ w = v_pos := by
    intro w
    by_cases hw : w.val < m
    · exact Or.inl ⟨⟨w.val, hw⟩, Fin.ext rfl⟩
    · by_cases hw2 : w.val = m
      · exact Or.inr (Or.inl (Fin.ext hw2))
      · exact Or.inr (Or.inr (Fin.ext (by dsimp [v_pos]; omega)))

  let tetPos : (Fin m × Fin m × Fin m) →
      Fin (m + 2) × Fin (m + 2) × Fin (m + 2) × Fin (m + 2) :=
    fun q => (v_pos, emb q.1, emb q.2.1, emb q.2.2)
  let tetNeg : (Fin m × Fin m × Fin m) →
      Fin (m + 2) × Fin (m + 2) × Fin (m + 2) × Fin (m + 2) :=
    fun q => (v_neg, emb q.1, emb q.2.2, emb q.2.1)
  let K_susp : ZHCombMan3 :=
    { n := m + 2, tets := oriTris_m.map tetPos ++ oriTris_m.map tetNeg }

  have hSetPos : ∀ q : Fin m × Fin m × Fin m,
      zhTetFinset (tetPos q) = insert v_pos ((triSet3 q).image emb) := by
    intro q
    ext w
    simp [zhTetFinset, tetPos, triSet3]
  have hSetNeg : ∀ q : Fin m × Fin m × Fin m,
      zhTetFinset (tetNeg q) = insert v_neg ((triSet3 q).image emb) := by
    intro q
    ext w
    simp only [zhTetFinset, tetNeg, triSet3, Finset.image_insert, Finset.image_singleton,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hPosNotMemImg : ∀ s : Finset (Fin m), v_pos ∉ s.image emb := by
    intro s h
    rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
    exact hemb_ne_pos i hi
  have hNegNotMemImg : ∀ s : Finset (Fin m), v_neg ∉ s.image emb := by
    intro s h
    rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
    exact hemb_ne_neg i hi
  have hNegNotPos : ∀ q : Fin m × Fin m × Fin m, v_neg ∉ zhTetFinset (tetPos q) := by
    intro q
    rw [hSetPos, Finset.mem_insert]
    rintro (h | h)
    · exact hpos_ne_neg h.symm
    · exact hNegNotMemImg _ h
  have hPosNotNeg : ∀ q : Fin m × Fin m × Fin m, v_pos ∉ zhTetFinset (tetNeg q) := by
    intro q
    rw [hSetNeg, Finset.mem_insert]
    rintro (h | h)
    · exact hpos_ne_neg h
    · exact hPosNotMemImg _ h

  obtain ⟨hTrisNe_m, hTrisNodup_m, hCard3_m, hEdgeMult2_m, hLk_m⟩ := hClosed_m
  have hOriNe_m : oriTris_m ≠ [] := by
    intro h; apply hTrisNe_m; simp [tris_m, h]
  have hOriNodup_m : oriTris_m.Nodup := List.Nodup.of_map triSet3 hTrisNodup_m

  
  have hSusp_ne : K_susp.tets ≠ [] := by
    dsimp [K_susp]
    simp [hOriNe_m]

  
  have hInsertInj : ∀ pole : Fin (m + 2), (∀ i : Fin m, emb i ≠ pole) →
      Function.Injective (fun s : Finset (Fin m) => insert pole (s.image emb)) := by
    intro pole hpole s₁ s₂ hEq
    dsimp only at hEq
    ext i
    have h₁ : emb i ∈ insert pole (s₁.image emb) ↔ emb i ∈ insert pole (s₂.image emb) := by
      rw [hEq]
    simpa [Finset.mem_insert, hpole i, Finset.mem_image, hemb_inj.eq_iff] using h₁
  have hSusp_nodup : (K_susp.tets.map zhTetFinset).Nodup := by
    dsimp only [K_susp]
    rw [List.map_append]
    have hMapPos : (oriTris_m.map tetPos).map zhTetFinset =
        tris_m.map (fun s => insert v_pos (s.image emb)) := by
      refine List.ext_getElem (by simp [tris_m]) fun idx h1 h2 => ?_
      simp only [tris_m, List.getElem_map]
      exact hSetPos _
    have hMapNeg : (oriTris_m.map tetNeg).map zhTetFinset =
        tris_m.map (fun s => insert v_neg (s.image emb)) := by
      refine List.ext_getElem (by simp [tris_m]) fun idx h1 h2 => ?_
      simp only [tris_m, List.getElem_map]
      exact hSetNeg _
    rw [hMapPos, hMapNeg, List.nodup_append]
    refine ⟨(List.nodup_map_iff (hInsertInj v_pos hemb_ne_pos)).mpr hTrisNodup_m,
            (List.nodup_map_iff (hInsertInj v_neg hemb_ne_neg)).mpr hTrisNodup_m, ?_⟩
    intro A hA B hB hAB
    rcases List.mem_map.mp hA with ⟨s₁, _, rfl⟩
    rcases List.mem_map.mp hB with ⟨s₂, _, rfl⟩
    have hv_in : v_pos ∈ insert v_neg (s₂.image emb) := hAB ▸ Finset.mem_insert_self v_pos _
    rcases Finset.mem_insert.mp hv_in with h | h
    · exact hpos_ne_neg h
    · exact hPosNotMemImg s₂ h

  
  have hSusp_card4 : ∀ t ∈ K_susp.tets, (zhTetFinset t).card = 4 := by
    intro t ht
    rcases List.mem_append.mp ht with hpos | hneg
    · rcases List.mem_map.mp hpos with ⟨q, hq, rfl⟩
      rw [hSetPos, Finset.card_insert_of_notMem (hPosNotMemImg _),
          Finset.card_image_of_injective _ hemb_inj,
          hCard3_m (triSet3 q) (List.mem_map_of_mem hq)]
    · rcases List.mem_map.mp hneg with ⟨q, hq, rfl⟩
      rw [hSetNeg, Finset.card_insert_of_notMem (hNegNotMemImg _),
          Finset.card_image_of_injective _ hemb_inj,
          hCard3_m (triSet3 q) (List.mem_map_of_mem hq)]

  
  have hSusp_cover : ∀ v : Fin K_susp.n, ∃ t ∈ K_susp.tets, v ∈ zhTetFinset t := by
    obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil oriTris_m hOriNe_m
    intro v
    rcases hFinCases v with ⟨i, rfl⟩ | rfl | rfl
    · have hi : i ∈ surf2Verts m tris_m := by rw [hVerts_m]; exact Finset.mem_univ i
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨f, hf, hif⟩
      rcases List.mem_map.mp hf with ⟨q, hq, rfl⟩
      refine ⟨tetPos q, List.mem_append_left _ (List.mem_map_of_mem hq), ?_⟩
      rw [hSetPos]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb hif)
    · refine ⟨tetNeg q₀, List.mem_append_right _ (List.mem_map_of_mem hq₀), ?_⟩
      rw [hSetNeg]; exact Finset.mem_insert_self _ _
    · refine ⟨tetPos q₀, List.mem_append_left _ (List.mem_map_of_mem hq₀), ?_⟩
      rw [hSetPos]; exact Finset.mem_insert_self _ _

  
  have hSusp_mult2 : ∀ f : Finset (Fin K_susp.n), f.card = 3 →
      (∃ t ∈ K_susp.tets, f ⊆ zhTetFinset t) →
      (K_susp.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
    intro f hf_card ⟨t₀, ht₀, hf_sub⟩
    let f₀ : Finset (Fin m) := Finset.univ.filter (fun i => emb i ∈ f)
    by_cases hp : v_pos ∈ f
    · have hn : v_neg ∉ f := by
        intro hn
        rcases List.mem_append.mp ht₀ with hpos | hneg
        · rcases List.mem_map.mp hpos with ⟨q₀, _, rfl⟩
          exact hNegNotPos q₀ (hf_sub hn)
        · rcases List.mem_map.mp hneg with ⟨q₀, _, rfl⟩
          exact hPosNotNeg q₀ (hf_sub hp)
      have hf_eq : f = insert v_pos (f₀.image emb) := by
        ext w
        simp only [f₀, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hw
          rcases hFinCases w with ⟨i, rfl⟩ | rfl | rfl
          · exact Or.inr ⟨i, hw, rfl⟩
          · exact absurd hw hn
          · exact Or.inl rfl
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact hp
          · exact hi
      have hf₀_card : f₀.card = 2 := by
        have hc := hf_card
        rw [hf_eq, Finset.card_insert_of_notMem (hPosNotMemImg f₀),
            Finset.card_image_of_injective f₀ hemb_inj] at hc
        omega
      have hf₀_edge : f₀ ∈ surf2Edges m tris_m := by
        rcases List.mem_append.mp ht₀ with hpos | hneg
        · rcases List.mem_map.mp hpos with ⟨q₀, hq₀, rfl⟩
          have hSub : f₀ ⊆ triSet3 q₀ := by
            intro i hi
            have hem : emb i ∈ zhTetFinset (tetPos q₀) :=
              hf_sub (by rw [hf_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb hi))
            rw [hSetPos, Finset.mem_insert] at hem
            rcases hem with h | h
            · exact absurd h (hemb_ne_pos i)
            · rcases Finset.mem_image.mp h with ⟨j, hj, hij⟩
              exact hemb_inj hij ▸ hj
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hf₀_card, triSet3 q₀, List.mem_map_of_mem hq₀, hSub⟩
        · rcases List.mem_map.mp hneg with ⟨q₀, _, rfl⟩
          exact absurd (hf_sub hp) (hPosNotNeg q₀)
      dsimp only [K_susp]
      rw [List.filter_append, List.length_append]
      have hLenPos : ((oriTris_m.map tetPos).filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
        rw [hFilterMapLen tetPos (fun t => decide (f ⊆ zhTetFinset t))
            (fun q => decide (f₀ ⊆ triSet3 q)) oriTris_m]
        · have h1 := hFilterMapLen triSet3 (fun s => decide (f₀ ⊆ s))
            (fun q => decide (f₀ ⊆ triSet3 q)) oriTris_m (fun _ _ => rfl)
          rw [← h1]
          exact hEdgeMult2_m f₀ hf₀_edge
        · intro q _
          simp only [decide_eq_decide, hf_eq, hSetPos]
          constructor
          · intro hsub i hi
            have hm := hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb hi))
            rcases Finset.mem_insert.mp hm with h | h
            · exact absurd h (hemb_ne_pos i)
            · rcases Finset.mem_image.mp h with ⟨j, hj, hij⟩
              exact hemb_inj hij ▸ hj
          · intro hsub w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.image_subset_image hsub hw')
      have hNegEmpty : (oriTris_m.map tetNeg).filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        rcases List.mem_map.mp ht with ⟨q, _, rfl⟩
        simp only [decide_eq_true_eq]
        intro hsub
        exact hPosNotNeg q (hsub hp)
      rw [hLenPos, hNegEmpty]; rfl
    · by_cases hn : v_neg ∈ f
      · have hf_eq : f = insert v_neg (f₀.image emb) := by
          ext w
          simp only [f₀, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · intro hw
            rcases hFinCases w with ⟨i, rfl⟩ | rfl | rfl
            · exact Or.inr ⟨i, hw, rfl⟩
            · exact Or.inl rfl
            · exact absurd hw hp
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact hn
            · exact hi
        have hf₀_card : f₀.card = 2 := by
          have hc := hf_card
          rw [hf_eq, Finset.card_insert_of_notMem (hNegNotMemImg f₀),
              Finset.card_image_of_injective f₀ hemb_inj] at hc
          omega
        have hf₀_edge : f₀ ∈ surf2Edges m tris_m := by
          rcases List.mem_append.mp ht₀ with hpos | hneg
          · rcases List.mem_map.mp hpos with ⟨q₀, _, rfl⟩
            exact absurd (hf_sub hn) (hNegNotPos q₀)
          · rcases List.mem_map.mp hneg with ⟨q₀, hq₀, rfl⟩
            have hSub : f₀ ⊆ triSet3 q₀ := by
              intro i hi
              have hem : emb i ∈ zhTetFinset (tetNeg q₀) :=
                hf_sub (by rw [hf_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb hi))
              rw [hSetNeg, Finset.mem_insert] at hem
              rcases hem with h | h
              · exact absurd h (hemb_ne_neg i)
              · rcases Finset.mem_image.mp h with ⟨j, hj, hij⟩
                exact hemb_inj hij ▸ hj
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hf₀_card, triSet3 q₀, List.mem_map_of_mem hq₀, hSub⟩
        dsimp only [K_susp]
        rw [List.filter_append, List.length_append]
        have hPosEmpty : (oriTris_m.map tetPos).filter (fun t => decide (f ⊆ zhTetFinset t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro t ht
          rcases List.mem_map.mp ht with ⟨q, _, rfl⟩
          simp only [decide_eq_true_eq]
          intro hsub
          exact hNegNotPos q (hsub hn)
        have hLenNeg : ((oriTris_m.map tetNeg).filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 := by
          rw [hFilterMapLen tetNeg (fun t => decide (f ⊆ zhTetFinset t))
              (fun q => decide (f₀ ⊆ triSet3 q)) oriTris_m]
          · have h1 := hFilterMapLen triSet3 (fun s => decide (f₀ ⊆ s))
              (fun q => decide (f₀ ⊆ triSet3 q)) oriTris_m (fun _ _ => rfl)
            rw [← h1]
            exact hEdgeMult2_m f₀ hf₀_edge
          · intro q _
            simp only [decide_eq_decide, hf_eq, hSetNeg]
            constructor
            · intro hsub i hi
              have hm := hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb hi))
              rcases Finset.mem_insert.mp hm with h | h
              · exact absurd h (hemb_ne_neg i)
              · rcases Finset.mem_image.mp h with ⟨j, hj, hij⟩
                exact hemb_inj hij ▸ hj
            · intro hsub w hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.image_subset_image hsub hw')
        rw [hPosEmpty, hLenNeg]; rfl
      · have hf_eq : f = f₀.image emb := by
          ext w
          simp only [f₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hw
            rcases hFinCases w with ⟨i, rfl⟩ | rfl | rfl
            · exact ⟨i, hw, rfl⟩
            · exact absurd hw hn
            · exact absurd hw hp
          · rintro ⟨i, hi, rfl⟩
            exact hi
        have hf₀_card : f₀.card = 3 := by
          have hc := hf_card
          rwa [hf_eq, Finset.card_image_of_injective f₀ hemb_inj] at hc
        have hf₀_mem : f₀ ∈ tris_m := by
          have hSubQ : ∃ q₀ ∈ oriTris_m, f₀ ⊆ triSet3 q₀ := by
            rcases List.mem_append.mp ht₀ with hpos | hneg
            · rcases List.mem_map.mp hpos with ⟨q₀, hq₀, rfl⟩
              refine ⟨q₀, hq₀, fun i hi => ?_⟩
              have hm := hf_sub (by rw [hf_eq]; exact Finset.mem_image_of_mem emb hi)
              rw [hSetPos, Finset.mem_insert] at hm
              rcases hm with h | h
              · exact absurd h (hemb_ne_pos i)
              · rcases Finset.mem_image.mp h with ⟨j, hj, hij⟩
                exact hemb_inj hij ▸ hj
            · rcases List.mem_map.mp hneg with ⟨q₀, hq₀, rfl⟩
              refine ⟨q₀, hq₀, fun i hi => ?_⟩
              have hm := hf_sub (by rw [hf_eq]; exact Finset.mem_image_of_mem emb hi)
              rw [hSetNeg, Finset.mem_insert] at hm
              rcases hm with h | h
              · exact absurd h (hemb_ne_neg i)
              · rcases Finset.mem_image.mp h with ⟨j, hj, hij⟩
                exact hemb_inj hij ▸ hj
          rcases hSubQ with ⟨q₀, hq₀, hsub₀⟩
          have hEqQ : f₀ = triSet3 q₀ :=
            Finset.eq_of_subset_of_card_le hsub₀
              (by rw [hCard3_m (triSet3 q₀) (List.mem_map_of_mem hq₀), hf₀_card])
          rw [hEqQ]
          exact List.mem_map_of_mem hq₀
        dsimp only [K_susp]
        rw [List.filter_append, List.length_append]
        have hSubIff : ∀ q ∈ oriTris_m, (f₀ ⊆ triSet3 q) ↔ (f₀ = triSet3 q) := by
          intro q hq
          constructor
          · intro hsub
            exact Finset.eq_of_subset_of_card_le hsub
              (by rw [hCard3_m (triSet3 q) (List.mem_map_of_mem hq), hf₀_card])
          · intro hEq; rw [hEq]
        have hLenPos : ((oriTris_m.map tetPos).filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 := by
          rw [hFilterMapLen tetPos (fun t => decide (f ⊆ zhTetFinset t))
              (fun q => decide (f₀ = triSet3 q)) oriTris_m]
          · rw [← hFilterMapLen triSet3 (fun s => decide (f₀ = s))
              (fun q => decide (f₀ = triSet3 q)) oriTris_m (fun _ _ => rfl)]
            exact hFilterEqLen tris_m f₀ hTrisNodup_m hf₀_mem
          · intro q hq
            simp only [decide_eq_decide, hf_eq, hSetPos, ← hSubIff q hq]
            constructor
            · intro hsub i hi
              have hm := hsub (Finset.mem_image_of_mem emb hi)
              rcases Finset.mem_insert.mp hm with h | h
              · exact absurd h (hemb_ne_pos i)
              · rcases Finset.mem_image.mp h with ⟨j, hj, hij⟩
                exact hemb_inj hij ▸ hj
            · intro hsub w hw
              exact Finset.mem_insert_of_mem (Finset.image_subset_image hsub hw)
        have hLenNeg : ((oriTris_m.map tetNeg).filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 := by
          rw [hFilterMapLen tetNeg (fun t => decide (f ⊆ zhTetFinset t))
              (fun q => decide (f₀ = triSet3 q)) oriTris_m]
          · rw [← hFilterMapLen triSet3 (fun s => decide (f₀ = s))
              (fun q => decide (f₀ = triSet3 q)) oriTris_m (fun _ _ => rfl)]
            exact hFilterEqLen tris_m f₀ hTrisNodup_m hf₀_mem
          · intro q hq
            simp only [decide_eq_decide, hf_eq, hSetNeg, ← hSubIff q hq]
            constructor
            · intro hsub i hi
              have hm := hsub (Finset.mem_image_of_mem emb hi)
              rcases Finset.mem_insert.mp hm with h | h
              · exact absurd h (hemb_ne_neg i)
              · rcases Finset.mem_image.mp h with ⟨j, hj, hij⟩
                exact hemb_inj hij ▸ hj
            · intro hsub w hw
              exact Finset.mem_insert_of_mem (Finset.image_subset_image hsub hw)
        rw [hLenPos, hLenNeg]

  have hNoBdry_susp : ∀ f : Finset (Fin K_susp.n), ¬ K_susp.isBdryFace f := by
    rintro f ⟨hf_card, hlen1⟩
    have hex : ∃ t ∈ K_susp.tets, f ⊆ zhTetFinset t := by
      cases hfl : K_susp.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
      | nil => rw [hfl] at hlen1; contradiction
      | cons t rest =>
        have hm : t ∈ K_susp.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
          rw [hfl]; exact List.mem_cons_self
        obtain ⟨ht_mem, hdec⟩ := List.mem_filter.mp hm
        exact ⟨t, ht_mem, of_decide_eq_true hdec⟩
    have hlen2 := hSusp_mult2 f hf_card hex
    omega

  
  have hOriCyc : ∀ (t : Fin K_susp.n × Fin K_susp.n × Fin K_susp.n × Fin K_susp.n)
      (a b c : Fin K_susp.n),
      zhTetHasOrientedFace t a b c = zhTetHasOrientedFace t b c a := by
    intro t a b c
    have hEC : ∀ (x y z : Fin K_susp.n),
        zhEvenCycle3 x y z a b c = zhEvenCycle3 x y z b c a := by
      intro x y z; simp only [zhEvenCycle3, decide_eq_decide]; tauto
    simp only [zhTetHasOrientedFace, hEC]

  have hFaceMem : ∀ (t : Fin K_susp.n × Fin K_susp.n × Fin K_susp.n × Fin K_susp.n)
      (a b c : Fin K_susp.n),
      zhTetHasOrientedFace t a b c = true →
      a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧ c ∈ zhTetFinset t := by
    intro t a b c h
    simp only [zhTetHasOrientedFace, zhEvenCycle3, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((h0 | h1) | h2) | h3
    · rcases h0 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [zhTetFinset]
    · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [zhTetFinset]
    · rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [zhTetFinset]
    · rcases h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [zhTetFinset]

  have hPosApex : ∀ (q : Fin m × Fin m × Fin m) (b c : Fin K_susp.n),
      zhTetHasOrientedFace (tetPos q) v_pos b c = true →
      ∃ u w : Fin m, b = emb u ∧ c = emb w ∧ fc1edTriHasDirEdge q w u = true := by
    intro q b c h
    simp only [zhTetHasOrientedFace, tetPos, zhEvenCycle3, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with ((h0 | h1) | h2) | h3
    · rcases h0 with ⟨ha', _, _⟩ | ⟨ha', _, _⟩ | ⟨ha', _, _⟩ <;>
        exact absurd ha'.symm (hemb_ne_pos _)
    · rcases h1 with ⟨_, hb', hc'⟩ | ⟨ha', _, _⟩ | ⟨ha', _, _⟩
      · exact ⟨q.2.2, q.2.1, hb', hc', by simp [fc1edTriHasDirEdge]⟩
      · exact absurd ha'.symm (hemb_ne_pos _)
      · exact absurd ha'.symm (hemb_ne_pos _)
    · rcases h2 with ⟨_, hb', hc'⟩ | ⟨ha', _, _⟩ | ⟨ha', _, _⟩
      · exact ⟨q.1, q.2.2, hb', hc', by simp [fc1edTriHasDirEdge]⟩
      · exact absurd ha'.symm (hemb_ne_pos _)
      · exact absurd ha'.symm (hemb_ne_pos _)
    · rcases h3 with ⟨_, hb', hc'⟩ | ⟨ha', _, _⟩ | ⟨ha', _, _⟩
      · exact ⟨q.2.1, q.1, hb', hc', by simp [fc1edTriHasDirEdge]⟩
      · exact absurd ha'.symm (hemb_ne_pos _)
      · exact absurd ha'.symm (hemb_ne_pos _)

  have hNegApex : ∀ (q : Fin m × Fin m × Fin m) (b c : Fin K_susp.n),
      zhTetHasOrientedFace (tetNeg q) v_neg b c = true →
      ∃ u w : Fin m, b = emb u ∧ c = emb w ∧ fc1edTriHasDirEdge q u w = true := by
    intro q b c h
    simp only [zhTetHasOrientedFace, tetNeg, zhEvenCycle3, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with ((h0 | h1) | h2) | h3
    · rcases h0 with ⟨ha', _, _⟩ | ⟨ha', _, _⟩ | ⟨ha', _, _⟩ <;>
        exact absurd ha'.symm (hemb_ne_neg _)
    · rcases h1 with ⟨_, hb', hc'⟩ | ⟨ha', _, _⟩ | ⟨ha', _, _⟩
      · exact ⟨q.2.1, q.2.2, hb', hc', by simp [fc1edTriHasDirEdge]⟩
      · exact absurd ha'.symm (hemb_ne_neg _)
      · exact absurd ha'.symm (hemb_ne_neg _)
    · rcases h2 with ⟨_, hb', hc'⟩ | ⟨ha', _, _⟩ | ⟨ha', _, _⟩
      · exact ⟨q.1, q.2.1, hb', hc', by simp [fc1edTriHasDirEdge]⟩
      · exact absurd ha'.symm (hemb_ne_neg _)
      · exact absurd ha'.symm (hemb_ne_neg _)
    · rcases h3 with ⟨_, hb', hc'⟩ | ⟨ha', _, _⟩ | ⟨ha', _, _⟩
      · exact ⟨q.2.2, q.1, hb', hc', by simp [fc1edTriHasDirEdge]⟩
      · exact absurd ha'.symm (hemb_ne_neg _)
      · exact absurd ha'.symm (hemb_ne_neg _)

  have hPosBase : ∀ (q : Fin m × Fin m × Fin m) (a b c : Fin K_susp.n),
      a ≠ v_pos → b ≠ v_pos → c ≠ v_pos →
      zhTetHasOrientedFace (tetPos q) a b c = true →
      ∃ i j k : Fin m, a = emb i ∧ b = emb j ∧ c = emb k ∧
        ({i, j, k} : Finset (Fin m)) = triSet3 q ∧ fc1edTriHasDirEdge q i j = true := by
    intro q a b c ha hb hc h
    simp only [zhTetHasOrientedFace, tetPos, zhEvenCycle3, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with ((h0 | h1) | h2) | h3
    · rcases h0 with ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩
      · exact ⟨q.1, q.2.1, q.2.2, ha', hb', hc', rfl, by simp [fc1edTriHasDirEdge]⟩
      · refine ⟨q.2.1, q.2.2, q.1, ha', hb', hc', ?_, by simp [fc1edTriHasDirEdge]⟩
        ext z; simp [triSet3]; tauto
      · refine ⟨q.2.2, q.1, q.2.1, ha', hb', hc', ?_, by simp [fc1edTriHasDirEdge]⟩
        ext z; simp [triSet3]; tauto
    · rcases h1 with ⟨ha', _, _⟩ | ⟨_, _, hc'⟩ | ⟨_, hb', _⟩
      · exact absurd ha' ha
      · exact absurd hc' hc
      · exact absurd hb' hb
    · rcases h2 with ⟨ha', _, _⟩ | ⟨_, _, hc'⟩ | ⟨_, hb', _⟩
      · exact absurd ha' ha
      · exact absurd hc' hc
      · exact absurd hb' hb
    · rcases h3 with ⟨ha', _, _⟩ | ⟨_, _, hc'⟩ | ⟨_, hb', _⟩
      · exact absurd ha' ha
      · exact absurd hc' hc
      · exact absurd hb' hb

  have hNegBase : ∀ (q : Fin m × Fin m × Fin m) (a b c : Fin K_susp.n),
      a ≠ v_neg → b ≠ v_neg → c ≠ v_neg →
      zhTetHasOrientedFace (tetNeg q) a b c = true →
      ∃ i j k : Fin m, a = emb i ∧ b = emb j ∧ c = emb k ∧
        ({i, j, k} : Finset (Fin m)) = triSet3 q ∧ fc1edTriHasDirEdge q j i = true := by
    intro q a b c ha hb hc h
    simp only [zhTetHasOrientedFace, tetNeg, zhEvenCycle3, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with ((h0 | h1) | h2) | h3
    · rcases h0 with ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩
      · refine ⟨q.1, q.2.2, q.2.1, ha', hb', hc', ?_, by simp [fc1edTriHasDirEdge]⟩
        ext z; simp [triSet3]; tauto
      · refine ⟨q.2.2, q.2.1, q.1, ha', hb', hc', ?_, by simp [fc1edTriHasDirEdge]⟩
        ext z; simp [triSet3]; tauto
      · refine ⟨q.2.1, q.1, q.2.2, ha', hb', hc', ?_, by simp [fc1edTriHasDirEdge]⟩
        ext z; simp [triSet3]; tauto
    · rcases h1 with ⟨ha', _, _⟩ | ⟨_, _, hc'⟩ | ⟨_, hb', _⟩
      · exact absurd ha' ha
      · exact absurd hc' hc
      · exact absurd hb' hb
    · rcases h2 with ⟨ha', _, _⟩ | ⟨_, _, hc'⟩ | ⟨_, hb', _⟩
      · exact absurd ha' ha
      · exact absurd hc' hc
      · exact absurd hb' hb
    · rcases h3 with ⟨ha', _, _⟩ | ⟨_, _, hc'⟩ | ⟨_, hb', _⟩
      · exact absurd ha' ha
      · exact absurd hc' hc
      · exact absurd hb' hb

  have hDirAntiSymm : ∀ (q : Fin m × Fin m × Fin m), q ∈ oriTris_m →
      ∀ (i j : Fin m),
        fc1edTriHasDirEdge q i j = true → fc1edTriHasDirEdge q j i = true → False := by
    intro q hq i j h₁ h₂
    have hCardQ : (triSet3 q).card = 3 := hCard3_m (triSet3 q) (List.mem_map_of_mem hq)
    have h12 : q.1 ≠ q.2.1 := by
      intro h; dsimp [triSet3] at hCardQ; rw [h, Finset.insert_eq_of_mem (by simp)] at hCardQ
      have := Finset.card_insert_le q.2.1 {q.2.2}; simp at this; omega
    have h23 : q.2.1 ≠ q.2.2 := by
      intro h; dsimp [triSet3] at hCardQ; rw [h] at hCardQ
      have hsub : ({q.1, q.2.2, q.2.2} : Finset (Fin m)) = {q.1, q.2.2} := by ext z; simp
      rw [hsub] at hCardQ
      have := Finset.card_insert_le q.1 {q.2.2}; simp at this; omega
    have h31 : q.2.2 ≠ q.1 := by
      intro h; dsimp [triSet3] at hCardQ; rw [h] at hCardQ
      have hsub : ({q.1, q.2.1, q.1} : Finset (Fin m)) = {q.1, q.2.1} := by ext z; simp; tauto
      rw [hsub] at hCardQ
      have := Finset.card_insert_le q.1 {q.2.1}; simp at this; omega
    simp only [fc1edTriHasDirEdge, decide_eq_true_eq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h₂ with ⟨hA, _⟩ | ⟨_, hB⟩ | ⟨hA, _⟩
      · exact h12 hA.symm
      · exact h31 hB.symm
      · exact h23 hA
    · rcases h₂ with ⟨hA, _⟩ | ⟨hA, _⟩ | ⟨_, hB⟩
      · exact h31 hA
      · exact h23 hA.symm
      · exact h12 hB.symm
    · rcases h₂ with ⟨_, hB⟩ | ⟨hA, _⟩ | ⟨hA, _⟩
      · exact h23 hB.symm
      · exact h12 hA
      · exact h31 hA.symm

  have hSusp_noDupFace : ∀ t₁ ∈ K_susp.tets, ∀ t₂ ∈ K_susp.tets, t₁ ≠ t₂ →
      ∀ a b c : Fin K_susp.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
    intro t₁ ht₁ t₂ ht₂ ht_ne a b c ⟨hf₁, hf₂⟩
    have hm₁ := hFaceMem t₁ a b c hf₁
    have hm₂ := hFaceMem t₂ a b c hf₂
    rcases List.mem_append.mp ht₁ with hp₁ | hn₁ <;>
      rcases List.mem_append.mp ht₂ with hp₂ | hn₂
    · 
      rcases List.mem_map.mp hp₁ with ⟨q₁, hq₁, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨q₂, hq₂, rfl⟩
      have hq_ne : q₁ ≠ q₂ := fun h => ht_ne (congrArg tetPos h)
      have hApexPair : ∀ x y : Fin K_susp.n,
           zhTetHasOrientedFace (tetPos q₁) v_pos x y = true →
           zhTetHasOrientedFace (tetPos q₂) v_pos x y = true → False := by
        intro x y hx₁ hx₂
        obtain ⟨u₁, w₁, hxu₁, hyw₁, hd₁⟩ := hPosApex q₁ x y hx₁
        obtain ⟨u₂, w₂, hxu₂, hyw₂, hd₂⟩ := hPosApex q₂ x y hx₂
        have hu : u₁ = u₂ := hemb_inj (hxu₁.symm.trans hxu₂)
        have hw : w₁ = w₂ := hemb_inj (hyw₁.symm.trans hyw₂)
        subst hu hw
        exact hNoDupDir_m q₁ hq₁ q₂ hq₂ hq_ne w₁ u₁ ⟨hd₁, hd₂⟩
      by_cases ha : a = v_pos
      · subst ha; exact hApexPair b c hf₁ hf₂
      · by_cases hb : b = v_pos
        · subst hb
          rw [hOriCyc] at hf₁ hf₂
          exact hApexPair c a hf₁ hf₂
        · by_cases hc : c = v_pos
          · subst hc
            rw [hOriCyc, hOriCyc _ b] at hf₁ hf₂
            exact hApexPair a b hf₁ hf₂
          · obtain ⟨i₁, j₁, _, hai₁, hbj₁, _, _, hd₁⟩ := hPosBase q₁ a b c ha hb hc hf₁
            obtain ⟨i₂, j₂, _, hai₂, hbj₂, _, _, hd₂⟩ := hPosBase q₂ a b c ha hb hc hf₂
            have hi : i₁ = i₂ := hemb_inj (hai₁.symm.trans hai₂)
            have hj : j₁ = j₂ := hemb_inj (hbj₁.symm.trans hbj₂)
            subst hi hj
            exact hNoDupDir_m q₁ hq₁ q₂ hq₂ hq_ne i₁ j₁ ⟨hd₁, hd₂⟩
    · 
      rcases List.mem_map.mp hp₁ with ⟨q₁, hq₁, rfl⟩
      rcases List.mem_map.mp hn₂ with ⟨q₂, hq₂, rfl⟩
      have ha_np : a ≠ v_pos := fun h => hPosNotNeg q₂ (h ▸ hm₂.1)
      have hb_np : b ≠ v_pos := fun h => hPosNotNeg q₂ (h ▸ hm₂.2.1)
      have hc_np : c ≠ v_pos := fun h => hPosNotNeg q₂ (h ▸ hm₂.2.2)
      have ha_nn : a ≠ v_neg := fun h => hNegNotPos q₁ (h ▸ hm₁.1)
      have hb_nn : b ≠ v_neg := fun h => hNegNotPos q₁ (h ▸ hm₁.2.1)
      have hc_nn : c ≠ v_neg := fun h => hNegNotPos q₁ (h ▸ hm₁.2.2)
      obtain ⟨i₁, j₁, k₁, hai₁, hbj₁, hck₁, hset₁, hd₁⟩ :=
        hPosBase q₁ a b c ha_np hb_np hc_np hf₁
      obtain ⟨i₂, j₂, k₂, hai₂, hbj₂, hck₂, hset₂, hd₂⟩ :=
        hNegBase q₂ a b c ha_nn hb_nn hc_nn hf₂
      have hi : i₁ = i₂ := hemb_inj (hai₁.symm.trans hai₂)
      have hj : j₁ = j₂ := hemb_inj (hbj₁.symm.trans hbj₂)
      have hk : k₁ = k₂ := hemb_inj (hck₁.symm.trans hck₂)
      subst hi hj hk
      have hTriEq : triSet3 q₁ = triSet3 q₂ := hset₁.symm.trans hset₂
      have hq_eq : q₁ = q₂ := by
        have hInjOn := List.nodup_map_iff_inj_on hOriNodup_m |>.mp hTrisNodup_m
        exact hInjOn q₁ hq₁ q₂ hq₂ hTriEq
      subst hq_eq
      exact hDirAntiSymm q₁ hq₁ i₁ j₁ hd₁ hd₂
    · 
      rcases List.mem_map.mp hn₁ with ⟨q₁, hq₁, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨q₂, hq₂, rfl⟩
      have ha_np : a ≠ v_pos := fun h => hPosNotNeg q₁ (h ▸ hm₁.1)
      have hb_np : b ≠ v_pos := fun h => hPosNotNeg q₁ (h ▸ hm₁.2.1)
      have hc_np : c ≠ v_pos := fun h => hPosNotNeg q₁ (h ▸ hm₁.2.2)
      have ha_nn : a ≠ v_neg := fun h => hNegNotPos q₂ (h ▸ hm₂.1)
      have hb_nn : b ≠ v_neg := fun h => hNegNotPos q₂ (h ▸ hm₂.2.1)
      have hc_nn : c ≠ v_neg := fun h => hNegNotPos q₂ (h ▸ hm₂.2.2)
      obtain ⟨i₁, j₁, k₁, hai₁, hbj₁, hck₁, hset₁, hd₁⟩ :=
        hNegBase q₁ a b c ha_nn hb_nn hc_nn hf₁
      obtain ⟨i₂, j₂, k₂, hai₂, hbj₂, hck₂, hset₂, hd₂⟩ :=
        hPosBase q₂ a b c ha_np hb_np hc_np hf₂
      have hi : i₁ = i₂ := hemb_inj (hai₁.symm.trans hai₂)
      have hj : j₁ = j₂ := hemb_inj (hbj₁.symm.trans hbj₂)
      have hk : k₁ = k₂ := hemb_inj (hck₁.symm.trans hck₂)
      subst hi hj hk
      have hTriEq : triSet3 q₁ = triSet3 q₂ := hset₁.symm.trans hset₂
      have hq_eq : q₁ = q₂ := by
        have hInjOn := List.nodup_map_iff_inj_on hOriNodup_m |>.mp hTrisNodup_m
        exact hInjOn q₁ hq₁ q₂ hq₂ hTriEq
      subst hq_eq
      exact hDirAntiSymm q₁ hq₁ i₁ j₁ hd₂ hd₁
    · 
      rcases List.mem_map.mp hn₁ with ⟨q₁, hq₁, rfl⟩
      rcases List.mem_map.mp hn₂ with ⟨q₂, hq₂, rfl⟩
      have hq_ne : q₁ ≠ q₂ := fun h => ht_ne (congrArg tetNeg h)
      have hApexPair : ∀ x y : Fin K_susp.n,
          zhTetHasOrientedFace (tetNeg q₁) v_neg x y = true →
          zhTetHasOrientedFace (tetNeg q₂) v_neg x y = true → False := by
        intro x y hx₁ hx₂
        obtain ⟨u₁, w₁, hxu₁, hyw₁, hd₁⟩ := hNegApex q₁ x y hx₁
        obtain ⟨u₂, w₂, hxu₂, hyw₂, hd₂⟩ := hNegApex q₂ x y hx₂
        have hu : u₁ = u₂ := hemb_inj (hxu₁.symm.trans hxu₂)
        have hw : w₁ = w₂ := hemb_inj (hyw₁.symm.trans hyw₂)
        subst hu hw
        exact hNoDupDir_m q₁ hq₁ q₂ hq₂ hq_ne u₁ w₁ ⟨hd₁, hd₂⟩
      by_cases ha : a = v_neg
      · subst ha; exact hApexPair b c hf₁ hf₂
      · by_cases hb : b = v_neg
        · subst hb
          rw [hOriCyc] at hf₁ hf₂
          exact hApexPair c a hf₁ hf₂
        · by_cases hc : c = v_neg
          · subst hc
            rw [hOriCyc, hOriCyc _ b] at hf₁ hf₂
            exact hApexPair a b hf₁ hf₂
          · obtain ⟨i₁, j₁, _, hai₁, hbj₁, _, _, hd₁⟩ := hNegBase q₁ a b c ha hb hc hf₁
            obtain ⟨i₂, j₂, _, hai₂, hbj₂, _, _, hd₂⟩ := hNegBase q₂ a b c ha hb hc hf₂
            have hi : i₁ = i₂ := hemb_inj (hai₁.symm.trans hai₂)
            have hj : j₁ = j₂ := hemb_inj (hbj₁.symm.trans hbj₂)
            subst hi hj
            exact hNoDupDir_m q₁ hq₁ q₂ hq₂ hq_ne j₁ i₁ ⟨hd₁, hd₂⟩

  
  obtain ⟨hVertsEmb, hEdgesEmb, hClosedEmbIff⟩ := hSurfMapProps emb hemb_inj tris_m
  have hPolarSurfProps :
      let L_emb := tris_m.map (fun s => s.image emb)
      IsClosedCombSurf2 K_susp.n L_emb ∧
      IsSimpleGraphConn (surf2Verts K_susp.n L_emb) L_emb ∧
      ((surf2Verts K_susp.n L_emb).card : ℤ) - ((surf2Edges K_susp.n L_emb).card : ℤ) +
        (L_emb.length : ℤ) = 2 := by
    intro L_emb
    refine ⟨hClosedEmbIff.mpr ⟨hTrisNe_m, hTrisNodup_m, hCard3_m, hEdgeMult2_m, hLk_m⟩, ?_, ?_⟩
    · rw [hVertsEmb, hVerts_m]
      exact (hGraphConn_map_iff emb hemb_inj Finset.univ tris_m).mpr hConn_m
    · rw [hVertsEmb, hVerts_m, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ,
          Fintype.card_fin, hEdgesEmb, List.length_map]
      exact hChi_m

  have hSusp_links : ∀ v : Fin K_susp.n,
      let lkTris := (K_susp.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {v})
      ((∀ f : Finset (Fin K_susp.n), K_susp.isBdryFace f → v ∉ f) →
        IsClosedCombSurf2 K_susp.n lkTris ∧
        IsSimpleGraphConn (surf2Verts K_susp.n lkTris) lkTris ∧
        ((surf2Verts K_susp.n lkTris).card : ℤ) - ((surf2Edges K_susp.n lkTris).card : ℤ) +
          (lkTris.length : ℤ) = 2) ∧
      ((∃ f : Finset (Fin K_susp.n), K_susp.isBdryFace f ∧ v ∈ f) →
        IsCombDisk2 K_susp.n lkTris ∧
        (∀ e : Finset (Fin K_susp.n),
          e ∈ surf2BdryEdges K_susp.n lkTris ↔
            (e.card = 2 ∧ v ∉ e ∧ K_susp.isBdryFace (insert v e))) ∧
        K_susp.closedStar v ∩ K_susp.bdryCarrier =
          {w : Fin K_susp.n → ℝ | ∃ f : Finset (Fin K_susp.n),
            K_susp.isBdryFace f ∧ v ∈ f ∧ w ∈ zhSimplexCarrier K_susp.n f}) := by
    intro v lkTris
    refine ⟨fun _ => ?_, fun ⟨f, hf, _⟩ => False.elim (hNoBdry_susp f hf)⟩
    rcases hFinCases v with ⟨x, rfl⟩ | rfl | rfl
    · 
      let lkE : List (Finset (Fin m)) :=
        (tris_m.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})
      let lkV : Finset (Fin m) := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
      have hx_mem : x ∈ surf2Verts m tris_m := by rw [hVerts_m]; exact Finset.mem_univ x
      obtain ⟨hConn_lk, hDeg2_lk⟩ := hLk_m x hx_mem
      have hlkE_props : ∀ s ∈ lkE, s.card = 2 ∧ x ∉ s ∧ s ⊆ lkV := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
        obtain ⟨hf_mem, hx_dec⟩ := List.mem_filter.mp hf_filt
        have hx_f : x ∈ f := of_decide_eq_true hx_dec
        refine ⟨?_, by simp, fun u hu => ?_⟩
        · rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hx_f, hCard3_m f hf_mem]
        · simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨f \ {x}, hs, hu⟩
      obtain ⟨u₀_lk, hu₀_lk⟩ := hConn_lk.1
      have hu₀_ex : ∃ s₀ ∈ lkE, u₀_lk ∈ s₀ := (Finset.mem_filter.mp hu₀_lk).2
      obtain ⟨s₀_lk, hs₀_lk, hu₀_in_s₀⟩ := hu₀_ex
      have hlkE_ne : lkE ≠ [] := List.ne_nil_of_mem hs₀_lk
      have hlkE_nodup : lkE.Nodup := by
        dsimp only [lkE]
        rw [List.nodup_map_iff_inj_on (hTrisNodup_m.filter _)]
        intro f₁ hf₁ f₂ hf₂ hEq
        have hx₁ : x ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
        have hx₂ : x ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
        rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at hEq
        rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, hEq]
      have hCardLkVE : lkV.card = lkE.length := by
        have hDC := hDoubleCount2 lkV lkE (fun s hs => ⟨(hlkE_props s hs).1, (hlkE_props s hs).2.2⟩)
        have hSum2 : (∑ u ∈ lkV, (lkE.filter (fun s => decide (u ∈ s))).length) = 2 * lkV.card := by
          trans (∑ _u ∈ lkV, 2)
          · exact Finset.sum_congr rfl fun u hu => hDeg2_lk u hu
          · simp [Nat.mul_comm]
        omega

      
      let northTri : Finset (Fin m) → Finset (Fin K_susp.n) := fun s => insert v_pos (s.image emb)
      let southTri : Finset (Fin m) → Finset (Fin K_susp.n) := fun s => insert v_neg (s.image emb)
      have hlkTris_eq : lkTris = lkE.map northTri ++ lkE.map southTri := by
        dsimp only [lkTris, K_susp]
        rw [List.filter_append, List.map_append]
        have hPart : ∀ (L : List (Fin m × Fin m × Fin m))
              (tetFn : (Fin m × Fin m × Fin m) →
                Fin K_susp.n × Fin K_susp.n × Fin K_susp.n × Fin K_susp.n)
              (pole : Fin K_susp.n),
            (∀ q, zhTetFinset (tetFn q) = insert pole ((triSet3 q).image emb)) →
            emb x ≠ pole →
            ((L.map tetFn).filter (fun t => decide (emb x ∈ zhTetFinset t))).map
              (fun t => zhTetFinset t \ {emb x}) =
            (((L.map triSet3).filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})).map
              (fun s => insert pole (s.image emb)) := by
          intro L tetFn pole hSet hpole
          rw [List.filter_map, List.map_map, List.filter_map, List.map_map, List.map_map]
          have hFiltEq : L.filter ((fun t => decide (emb x ∈ zhTetFinset t)) ∘ tetFn) =
              L.filter ((fun f => decide (x ∈ f)) ∘ triSet3) := by
            refine List.filter_congr fun q _ => ?_
            simp only [Function.comp_apply, hSet q, Finset.mem_insert,
              hpole, false_or, Finset.mem_image, hemb_inj.eq_iff, exists_eq_right]
          rw [hFiltEq]
          refine List.map_congr_left fun q _ => ?_
          simp only [Function.comp_apply, hSet q]
          ext w
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | ⟨i, hi, rfl⟩, hne⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨i, ⟨hi, fun h => hne (congrArg emb h)⟩, rfl⟩
          · rintro (rfl | ⟨i, ⟨hi, hne⟩, rfl⟩)
            · exact ⟨Or.inl rfl, hpole.symm⟩
            · exact ⟨Or.inr ⟨i, hi, rfl⟩, fun h => hne (hemb_inj h)⟩
        rw [hPart oriTris_m tetPos v_pos hSetPos (hemb_ne_pos x),
            hPart oriTris_m tetNeg v_neg hSetNeg (hemb_ne_neg x)]

      
      have hBipyVerts : surf2Verts K_susp.n lkTris =
          insert v_pos (insert v_neg (lkV.image emb)) := by
        rw [hlkTris_eq]
        ext w
        simp only [surf2Verts, northTri, southTri, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_append, List.mem_map, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨_, (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩), hw⟩
          · rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inl rfl
            · rcases Finset.mem_image.mp hw' with ⟨u, hu, rfl⟩
              exact Or.inr (Or.inr ⟨u, (hlkE_props s hs).2.2 hu, rfl⟩)
          · rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inl rfl)
            · rcases Finset.mem_image.mp hw' with ⟨u, hu, rfl⟩
              exact Or.inr (Or.inr ⟨u, (hlkE_props s hs).2.2 hu, rfl⟩)
        · rintro (rfl | rfl | ⟨u, hu, rfl⟩)
          · exact ⟨_, Or.inl ⟨s₀_lk, hs₀_lk, rfl⟩, Finset.mem_insert_self _ _⟩
          · exact ⟨_, Or.inr ⟨s₀_lk, hs₀_lk, rfl⟩, Finset.mem_insert_self _ _⟩
          · obtain ⟨s, hs, hus⟩ := (Finset.mem_filter.mp hu).2
            exact ⟨_, Or.inl ⟨s, hs, rfl⟩,
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb hus)⟩

      have hBipyVertsCard : (surf2Verts K_susp.n lkTris).card = lkV.card + 2 := by
        rw [hBipyVerts,
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, hpos_ne_neg, false_or]
              exact hPosNotMemImg lkV),
            Finset.card_insert_of_notMem (hNegNotMemImg lkV),
            Finset.card_image_of_injective lkV hemb_inj]

      
      let E_eq : Finset (Finset (Fin K_susp.n)) := lkE.toFinset.image (fun s => s.image emb)
      let E_pos : Finset (Finset (Fin K_susp.n)) :=
        lkV.image (fun u => ({v_pos, emb u} : Finset (Fin K_susp.n)))
      let E_neg : Finset (Finset (Fin K_susp.n)) :=
        lkV.image (fun u => ({v_neg, emb u} : Finset (Fin K_susp.n)))
      have hBipyEdges : surf2Edges K_susp.n lkTris = (E_eq ∪ E_pos) ∪ E_neg := by
        ext e
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, E_eq, E_pos, E_neg, Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨he_card, f, hf, he_sub⟩
          rw [hlkTris_eq] at hf
          by_cases hp : v_pos ∈ e
          · left; right
            rcases List.mem_append.mp hf with hpos | hneg
            · rcases List.mem_map.mp hpos with ⟨s, hs, rfl⟩
              have hEraseCard : (e.erase v_pos).card = 1 := by
                rw [Finset.card_erase_of_mem hp, he_card]
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hEraseCard
              have hz_in : z ∈ insert v_pos (s.image emb) :=
                he_sub (Finset.erase_subset v_pos e (hz ▸ Finset.mem_singleton_self z))
              have hz_ne : z ≠ v_pos := by
                have := hz ▸ Finset.mem_singleton_self z
                exact Finset.ne_of_mem_erase this
              rcases Finset.mem_insert.mp hz_in with rfl | hz'
              · exact absurd rfl hz_ne
              · rcases Finset.mem_image.mp hz' with ⟨u, hu, rfl⟩
                refine ⟨u, (hlkE_props s hs).2.2 hu, ?_⟩
                rw [← Finset.insert_erase hp, hz]
            · rcases List.mem_map.mp hneg with ⟨s, _, rfl⟩
              have hm := he_sub hp
              rcases Finset.mem_insert.mp hm with h | h
              · exact absurd h hpos_ne_neg
              · exact absurd h (hPosNotMemImg s)
          · by_cases hn : v_neg ∈ e
            · right
              rcases List.mem_append.mp hf with hpos | hneg
              · rcases List.mem_map.mp hpos with ⟨s, _, rfl⟩
                have hm := he_sub hn
                rcases Finset.mem_insert.mp hm with h | h
                · exact absurd h.symm hpos_ne_neg
                · exact absurd h (hNegNotMemImg s)
              · rcases List.mem_map.mp hneg with ⟨s, hs, rfl⟩
                have hEraseCard : (e.erase v_neg).card = 1 := by
                  rw [Finset.card_erase_of_mem hn, he_card]
                obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hEraseCard
                have hz_in : z ∈ insert v_neg (s.image emb) :=
                  he_sub (Finset.erase_subset v_neg e (hz ▸ Finset.mem_singleton_self z))
                have hz_ne : z ≠ v_neg := by
                  have := hz ▸ Finset.mem_singleton_self z
                  exact Finset.ne_of_mem_erase this
                rcases Finset.mem_insert.mp hz_in with rfl | hz'
                · exact absurd rfl hz_ne
                · rcases Finset.mem_image.mp hz' with ⟨u, hu, rfl⟩
                  refine ⟨u, (hlkE_props s hs).2.2 hu, ?_⟩
                  rw [← Finset.insert_erase hn, hz]
            · left; left
              have hInS : ∃ s ∈ lkE, e ⊆ s.image emb := by
                rcases List.mem_append.mp hf with hpos | hneg
                · rcases List.mem_map.mp hpos with ⟨s, hs, rfl⟩
                  refine ⟨s, hs, fun w hw => ?_⟩
                  rcases Finset.mem_insert.mp (he_sub hw) with rfl | hw'
                  · exact absurd hw hp
                  · exact hw'
                · rcases List.mem_map.mp hneg with ⟨s, hs, rfl⟩
                  refine ⟨s, hs, fun w hw => ?_⟩
                  rcases Finset.mem_insert.mp (he_sub hw) with rfl | hw'
                  · exact absurd hw hn
                  · exact hw'
              rcases hInS with ⟨s, hs, he_s⟩
              have hs_card : (s.image emb).card = 2 := by
                rw [Finset.card_image_of_injective s hemb_inj, (hlkE_props s hs).1]
              exact ⟨s, hs, (Finset.eq_of_subset_of_card_le he_s (by rw [hs_card, he_card])).symm⟩
        · rintro ((⟨s, hs, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
          · refine ⟨by rw [Finset.card_image_of_injective s hemb_inj, (hlkE_props s hs).1],
              northTri s, ?_, Finset.subset_insert _ _⟩
            rw [hlkTris_eq]; exact List.mem_append_left _ (List.mem_map_of_mem hs)
          · obtain ⟨s, hs, hus⟩ := (Finset.mem_filter.mp hu).2
            refine ⟨Finset.card_pair (hemb_ne_pos u).symm, northTri s, ?_, ?_⟩
            · rw [hlkTris_eq]; exact List.mem_append_left _ (List.mem_map_of_mem hs)
            · intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton.mp hw']
                exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb hus)
          · obtain ⟨s, hs, hus⟩ := (Finset.mem_filter.mp hu).2
            refine ⟨Finset.card_pair (hemb_ne_neg u).symm, southTri s, ?_, ?_⟩
            · rw [hlkTris_eq]; exact List.mem_append_right _ (List.mem_map_of_mem hs)
            · intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton.mp hw']
                exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb hus)

      have hDisj_EqPos : Disjoint E_eq E_pos := by
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        rcases Finset.mem_image.mp he₁ with ⟨s, _, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨u, _, heq⟩
        have hv : v_pos ∈ s.image emb := heq ▸ Finset.mem_insert_self _ _
        exact hPosNotMemImg s hv
      have hDisj_Neg : Disjoint (E_eq ∪ E_pos) E_neg := by
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        rcases Finset.mem_image.mp he₂ with ⟨u, _, rfl⟩
        rcases Finset.mem_union.mp he₁ with heq | hpos
        · rcases Finset.mem_image.mp heq with ⟨s, _, he_s⟩
          have hv : v_neg ∈ s.image emb := he_s.symm ▸ Finset.mem_insert_self _ _
          exact hNegNotMemImg s hv
        · rcases Finset.mem_image.mp hpos with ⟨u', _, he_p⟩
          have hv : v_pos ∈ ({v_neg, emb u} : Finset (Fin K_susp.n)) :=
            he_p ▸ Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with h | h
          · exact hpos_ne_neg h
          · exact hemb_ne_pos u h.symm
      have hSpokeInj : ∀ pole : Fin K_susp.n, (∀ i : Fin m, emb i ≠ pole) →
          Function.Injective (fun u : Fin m => ({pole, emb u} : Finset (Fin K_susp.n))) := by
        intro pole hpole u₁ u₂ hEq
        dsimp only at hEq
        have hm : emb u₁ ∈ ({pole, emb u₂} : Finset (Fin K_susp.n)) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton, hpole u₁, false_or] at hm
        exact hemb_inj hm
      have hBipyEdgesCard : (surf2Edges K_susp.n lkTris).card = lkE.length + 2 * lkV.card := by
        rw [hBipyEdges, Finset.card_union_of_disjoint hDisj_Neg,
            Finset.card_union_of_disjoint hDisj_EqPos]
        have hc1 : E_eq.card = lkE.length := by
          dsimp only [E_eq]
          rw [Finset.card_image_of_injective _ (Finset.image_injective hemb_inj),
              List.toFinset_card_of_nodup hlkE_nodup]
        have hc2 : E_pos.card = lkV.card :=
          Finset.card_image_of_injective _ (hSpokeInj v_pos hemb_ne_pos)
        have hc3 : E_neg.card = lkV.card :=
          Finset.card_image_of_injective _ (hSpokeInj v_neg hemb_ne_neg)
        rw [hc1, hc2, hc3]; omega

      have hBipyTrisLen : lkTris.length = 2 * lkE.length := by
        simp only [hlkTris_eq, List.length_append, List.length_map]; omega
      have hBipyChi :
          ((surf2Verts K_susp.n lkTris).card : ℤ) - ((surf2Edges K_susp.n lkTris).card : ℤ) +
            (lkTris.length : ℤ) = 2 := by
        rw [hBipyVertsCard, hBipyEdgesCard, hBipyTrisLen, hCardLkVE]; omega

      
      have hBipyConn : IsSimpleGraphConn (surf2Verts K_susp.n lkTris) lkTris := by
        refine hHubConn (surf2Verts K_susp.n lkTris) lkTris v_pos
          (by rw [hBipyVerts]; exact Finset.mem_insert_self _ _) fun w hw => ?_
        rw [hBipyVerts] at hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Relation.ReflTransGen.refl
        · rcases Finset.mem_insert.mp hw' with rfl | hw''
          · have h1 : northTri s₀_lk ∈ lkTris := by
              rw [hlkTris_eq]; exact List.mem_append_left _ (List.mem_map_of_mem hs₀_lk)
            have h2 : southTri s₀_lk ∈ lkTris := by
              rw [hlkTris_eq]; exact List.mem_append_right _ (List.mem_map_of_mem hs₀_lk)
            exact Relation.ReflTransGen.head
              ⟨southTri s₀_lk, h2, Finset.mem_insert_self _ _,
               Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb hu₀_in_s₀)⟩
              (Relation.ReflTransGen.single
                ⟨northTri s₀_lk, h1,
                 Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb hu₀_in_s₀),
                 Finset.mem_insert_self _ _⟩)
          · rcases Finset.mem_image.mp hw'' with ⟨u, hu, rfl⟩
            obtain ⟨s, hs, hus⟩ := (Finset.mem_filter.mp hu).2
            have h1 : northTri s ∈ lkTris := by
              rw [hlkTris_eq]; exact List.mem_append_left _ (List.mem_map_of_mem hs)
            exact Relation.ReflTransGen.single
              ⟨northTri s, h1,
               Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb hus),
               Finset.mem_insert_self _ _⟩

      
      have hBipyClosed : IsClosedCombSurf2 K_susp.n lkTris := by
        refine ⟨by rw [hlkTris_eq]; simp [hlkE_ne], ?_, ?_, ?_, ?_⟩
        · 
          rw [hlkTris_eq, List.nodup_append]
          refine ⟨(List.nodup_map_iff (hInsertInj v_pos hemb_ne_pos)).mpr hlkE_nodup,
                  (List.nodup_map_iff (hInsertInj v_neg hemb_ne_neg)).mpr hlkE_nodup, ?_⟩
          intro A hA B hB hAB
          rcases List.mem_map.mp hA with ⟨s₁, _, rfl⟩
          rcases List.mem_map.mp hB with ⟨s₂, _, rfl⟩
          have hv_in : v_pos ∈ southTri s₂ := hAB ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hv_in with h | h
          · exact hpos_ne_neg h
          · exact hPosNotMemImg s₂ h
        · 
          intro f hf
          rw [hlkTris_eq] at hf
          rcases List.mem_append.mp hf with hpos | hneg
          · rcases List.mem_map.mp hpos with ⟨s, hs, rfl⟩
            dsimp only [northTri]
            rw [Finset.card_insert_of_notMem (hPosNotMemImg s),
                Finset.card_image_of_injective s hemb_inj, (hlkE_props s hs).1]
          · rcases List.mem_map.mp hneg with ⟨s, hs, rfl⟩
            dsimp only [southTri]
            rw [Finset.card_insert_of_notMem (hNegNotMemImg s),
                Finset.card_image_of_injective s hemb_inj, (hlkE_props s hs).1]
        · 
          intro e he
          rw [hBipyEdges] at he
          rw [hlkTris_eq, List.filter_append, List.length_append]
          rcases Finset.mem_union.mp he with he₁ | he_neg
          · rcases Finset.mem_union.mp he₁ with he_eq | he_pos
            · rcases Finset.mem_image.mp he_eq with ⟨s, hs_tf, rfl⟩
              have hs : s ∈ lkE := List.mem_toFinset.mp hs_tf
              have hSubIff : ∀ s' ∈ lkE, (s ⊆ s') ↔ (s = s') := by
                intro s' hs'
                constructor
                · intro hsub
                  exact Finset.eq_of_subset_of_card_le hsub
                    (by rw [(hlkE_props s' hs').1, (hlkE_props s hs).1])
                · rintro rfl; exact Finset.Subset.rfl
              have hN : ((lkE.map northTri).filter (fun f => decide (s.image emb ⊆ f))).length = 1 := by
                rw [hFilterMapLen northTri _ (fun s' => decide (s = s')) lkE]
                · exact hFilterEqLen lkE s hlkE_nodup hs
                · intro s' hs'
                  simp only [northTri, decide_eq_decide, ← hSubIff s' hs']
                  constructor
                  · intro hsub i hi
                    rcases Finset.mem_insert.mp (hsub (Finset.mem_image_of_mem emb hi)) with h | h
                    · exact absurd h (hemb_ne_pos i)
                    · rcases Finset.mem_image.mp h with ⟨j, hj, hij⟩
                      exact hemb_inj hij ▸ hj
                  · intro hsub w hw
                    exact Finset.mem_insert_of_mem (Finset.image_subset_image hsub hw)
              have hS : ((lkE.map southTri).filter (fun f => decide (s.image emb ⊆ f))).length = 1 := by
                rw [hFilterMapLen southTri _ (fun s' => decide (s = s')) lkE]
                · exact hFilterEqLen lkE s hlkE_nodup hs
                · intro s' hs'
                  simp only [southTri, decide_eq_decide, ← hSubIff s' hs']
                  constructor
                  · intro hsub i hi
                    rcases Finset.mem_insert.mp (hsub (Finset.mem_image_of_mem emb hi)) with h | h
                    · exact absurd h (hemb_ne_neg i)
                    · rcases Finset.mem_image.mp h with ⟨j, hj, hij⟩
                      exact hemb_inj hij ▸ hj
                  · intro hsub w hw
                    exact Finset.mem_insert_of_mem (Finset.image_subset_image hsub hw)
              rw [hN, hS]
            · rcases Finset.mem_image.mp he_pos with ⟨u, hu, rfl⟩
              have hN : ((lkE.map northTri).filter
                  (fun f => decide (({v_pos, emb u} : Finset (Fin K_susp.n)) ⊆ f))).length = 2 := by
                rw [hFilterMapLen northTri _ (fun s => decide (u ∈ s)) lkE]
                · exact hDeg2_lk u hu
                · intro s _
                  simp only [northTri, decide_eq_decide]
                  constructor
                  · intro hsub
                    have hm := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                    rcases Finset.mem_insert.mp hm with h | h
                    · exact absurd h (hemb_ne_pos u)
                    · rcases Finset.mem_image.mp h with ⟨j, hj, hij⟩
                      exact hemb_inj hij ▸ hj
                  · intro hus w hw
                    rcases Finset.mem_insert.mp hw with rfl | hw'
                    · exact Finset.mem_insert_self _ _
                    · rw [Finset.mem_singleton.mp hw']
                      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb hus)
              have hS : (lkE.map southTri).filter
                  (fun f => decide (({v_pos, emb u} : Finset (Fin K_susp.n)) ⊆ f)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro f hf
                rcases List.mem_map.mp hf with ⟨s, _, rfl⟩
                simp only [southTri, decide_eq_true_eq]
                intro hsub
                have hm := hsub (Finset.mem_insert_self _ _)
                rcases Finset.mem_insert.mp hm with h | h
                · exact hpos_ne_neg h
                · exact hPosNotMemImg s h
              rw [hN, hS]; rfl
          · rcases Finset.mem_image.mp he_neg with ⟨u, hu, rfl⟩
            have hN : (lkE.map northTri).filter
                (fun f => decide (({v_neg, emb u} : Finset (Fin K_susp.n)) ⊆ f)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro f hf
              rcases List.mem_map.mp hf with ⟨s, _, rfl⟩
              simp only [northTri, decide_eq_true_eq]
              intro hsub
              have hm := hsub (Finset.mem_insert_self _ _)
              rcases Finset.mem_insert.mp hm with h | h
              · exact hpos_ne_neg h.symm
              · exact hNegNotMemImg s h
            have hS : ((lkE.map southTri).filter
                (fun f => decide (({v_neg, emb u} : Finset (Fin K_susp.n)) ⊆ f))).length = 2 := by
              rw [hFilterMapLen southTri _ (fun s => decide (u ∈ s)) lkE]
              · exact hDeg2_lk u hu
              · intro s _
                simp only [southTri, decide_eq_decide]
                constructor
                · intro hsub
                  have hm := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                  rcases Finset.mem_insert.mp hm with h | h
                  · exact absurd h (hemb_ne_neg u)
                  · rcases Finset.mem_image.mp h with ⟨j, hj, hij⟩
                    exact hemb_inj hij ▸ hj
                · intro hus w hw
                  rcases Finset.mem_insert.mp hw with rfl | hw'
                  · exact Finset.mem_insert_self _ _
                  · rw [Finset.mem_singleton.mp hw']
                    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb hus)
            rw [hN, hS]; rfl
        · 
          intro z hz
          rw [hBipyVerts] at hz
          let subLkE := (lkTris.filter (fun f => decide (z ∈ f))).map (fun f => f \ {z})
          let subLkV := Finset.univ.filter (fun y => ∃ d ∈ subLkE, y ∈ d)
          change IsSimpleGraphConn subLkV subLkE ∧
            ∀ y ∈ subLkV, (subLkE.filter (fun d => decide (y ∈ d))).length = 2
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · 
            have hSubE : subLkE = lkE.map (fun s => s.image emb) := by
              dsimp only [subLkE]
              rw [hlkTris_eq, List.filter_append]
              have hS_nil : (lkE.map southTri).filter (fun f => decide (v_pos ∈ f)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro f hf
                rcases List.mem_map.mp hf with ⟨s, _, rfl⟩
                simp only [southTri, decide_eq_true_eq, Finset.mem_insert, hpos_ne_neg, false_or]
                exact hPosNotMemImg s
              have hN_all : (lkE.map northTri).filter (fun f => decide (v_pos ∈ f)) =
                  lkE.map northTri := by
                rw [List.filter_eq_self]
                intro f hf
                rcases List.mem_map.mp hf with ⟨s, _, rfl⟩
                simp [northTri]
              rw [hS_nil, hN_all, List.append_nil, List.map_map]
              refine List.map_congr_left fun s _ => ?_
              simp only [Function.comp_apply, northTri, Finset.sdiff_singleton_eq_erase,
                Finset.erase_insert (hPosNotMemImg s)]
            have hSubV : subLkV = lkV.image emb := by
              dsimp only [subLkV]
              rw [hSubE]
              ext y
              simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and,
                List.mem_map, Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
                rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
                exact ⟨u, ⟨s, hs, hu⟩, rfl⟩
              · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩
                exact ⟨s.image emb, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem emb hu⟩
            rw [hSubV, hSubE]
            refine ⟨(hGraphConn_map_iff emb hemb_inj lkV lkE).mpr hConn_lk, fun y hy => ?_⟩
            rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
            rw [hFilterMapLen (fun s => s.image emb) (fun d => decide (emb u ∈ d))
                (fun s => decide (u ∈ s)) lkE]
            · exact hDeg2_lk u hu
            · intro s _
              simp [hemb_inj.eq_iff]
          · rcases Finset.mem_insert.mp hz' with rfl | hz''
            · 
              have hSubE : subLkE = lkE.map (fun s => s.image emb) := by
                dsimp only [subLkE]
                rw [hlkTris_eq, List.filter_append]
                have hN_nil : (lkE.map northTri).filter (fun f => decide (v_neg ∈ f)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro f hf
                  rcases List.mem_map.mp hf with ⟨s, _, rfl⟩
                  simp only [northTri, decide_eq_true_eq, Finset.mem_insert,
                    hpos_ne_neg.symm, false_or]
                  exact hNegNotMemImg s
                have hS_all : (lkE.map southTri).filter (fun f => decide (v_neg ∈ f)) =
                    lkE.map southTri := by
                  rw [List.filter_eq_self]
                  intro f hf
                  rcases List.mem_map.mp hf with ⟨s, _, rfl⟩
                  simp [southTri]
                rw [hN_nil, hS_all, List.nil_append, List.map_map]
                refine List.map_congr_left fun s _ => ?_
                simp only [Function.comp_apply, southTri, Finset.sdiff_singleton_eq_erase,
                  Finset.erase_insert (hNegNotMemImg s)]
              have hSubV : subLkV = lkV.image emb := by
                dsimp only [subLkV]
                rw [hSubE]
                ext y
                simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and,
                  List.mem_map, Finset.mem_image]
                constructor
                · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
                  rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
                  exact ⟨u, ⟨s, hs, hu⟩, rfl⟩
                · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩
                  exact ⟨s.image emb, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem emb hu⟩
              rw [hSubV, hSubE]
              refine ⟨(hGraphConn_map_iff emb hemb_inj lkV lkE).mpr hConn_lk, fun y hy => ?_⟩
              rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
              rw [hFilterMapLen (fun s => s.image emb) (fun d => decide (emb u ∈ d))
                  (fun s => decide (u ∈ s)) lkE]
              · exact hDeg2_lk u hu
              · intro s _
                simp [hemb_inj.eq_iff]
            · 
              rcases Finset.mem_image.mp hz'' with ⟨u, hu, rfl⟩
              let L_u := lkE.filter (fun s => decide (u ∈ s))
              have hLu_len : L_u.length = 2 := hDeg2_lk u hu
              have hLu_nodup : L_u.Nodup := hlkE_nodup.filter _
              obtain ⟨s₁, s₂, hLu_eq⟩ := List.length_eq_two.mp hLu_len
              rw [hLu_eq] at hLu_nodup
              have hs12_ne : s₁ ≠ s₂ := (List.nodup_cons.mp hLu_nodup).1 ∘ List.mem_singleton.mpr
              have hs₁_mem : s₁ ∈ L_u := by rw [hLu_eq]; simp
              have hs₂_mem : s₂ ∈ L_u := by rw [hLu_eq]; simp
              obtain ⟨hs₁_lk, hu₁_dec⟩ := List.mem_filter.mp hs₁_mem
              obtain ⟨hs₂_lk, hu₂_dec⟩ := List.mem_filter.mp hs₂_mem
              have hu₁ : u ∈ s₁ := of_decide_eq_true hu₁_dec
              have hu₂ : u ∈ s₂ := of_decide_eq_true hu₂_dec
              obtain ⟨y₁, hy₁_eq⟩ := Finset.card_eq_one.mp
                (by rw [Finset.card_erase_of_mem hu₁, (hlkE_props s₁ hs₁_lk).1] :
                  (s₁.erase u).card = 1)
              obtain ⟨y₂, hy₂_eq⟩ := Finset.card_eq_one.mp
                (by rw [Finset.card_erase_of_mem hu₂, (hlkE_props s₂ hs₂_lk).1] :
                  (s₂.erase u).card = 1)
              have hs₁_pair : s₁ = {u, y₁} := by
                rw [← Finset.insert_erase hu₁, hy₁_eq]
              have hs₂_pair : s₂ = {u, y₂} := by
                rw [← Finset.insert_erase hu₂, hy₂_eq]
              have hy12_ne : y₁ ≠ y₂ := fun h => hs12_ne (by rw [hs₁_pair, hs₂_pair, h])
              have hSubE : subLkE =
                  [({v_pos, emb y₁} : Finset (Fin K_susp.n)),
                   {v_pos, emb y₂},
                   {v_neg, emb y₁},
                   {v_neg, emb y₂}] := by
                dsimp only [subLkE]
                rw [hlkTris_eq, List.filter_append, List.map_append]
                have hHalf : ∀ (pole : Fin K_susp.n), emb u ≠ pole →
                    ((lkE.map (fun s => insert pole (s.image emb))).filter
                      (fun f => decide (emb u ∈ f))).map (fun f => f \ {emb u}) =
                    [({pole, emb y₁} : Finset (Fin K_susp.n)), {pole, emb y₂}] := by
                  intro pole hpole
                  rw [List.filter_map, List.map_map]
                  have hFE : lkE.filter
                      ((fun f => decide (emb u ∈ f)) ∘ fun s => insert pole (s.image emb)) = L_u := by
                    refine List.filter_congr fun s _ => ?_
                    simp [Function.comp_apply, hpole, hemb_inj.eq_iff]
                  rw [hFE, hLu_eq]
                  have hErase : ∀ (s : Finset (Fin m)) (y : Fin m),
                      s.erase u = {y} →
                      insert pole (s.image emb) \ {emb u} = {pole, emb y} := by
                    intro s y hsy
                    ext w
                    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image,
                      Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | ⟨a, ha, rfl⟩, hne⟩
                      · exact Or.inl rfl
                      · right
                        have ha_ne : a ≠ u := fun h => hne (congrArg emb h)
                        have ha_er : a ∈ s.erase u := Finset.mem_erase.mpr ⟨ha_ne, ha⟩
                        rw [hsy, Finset.mem_singleton] at ha_er
                        exact congrArg emb ha_er
                    · rintro (rfl | rfl)
                      · exact ⟨Or.inl rfl, hpole.symm⟩
                      · have hy_er : y ∈ s.erase u := by rw [hsy]; simp
                        obtain ⟨hy_ne, hy_s⟩ := Finset.mem_erase.mp hy_er
                        exact ⟨Or.inr ⟨y, hy_s, rfl⟩, fun h => hy_ne (hemb_inj h)⟩
                  simp only [List.map_cons, List.map_nil, Function.comp_apply,
                    hErase s₁ y₁ hy₁_eq, hErase s₂ y₂ hy₂_eq]
                rw [hHalf v_pos (hemb_ne_pos u), hHalf v_neg (hemb_ne_neg u)]
                rfl
              have hSubV : subLkV = {v_pos, v_neg, emb y₁, emb y₂} := by
                dsimp only [subLkV]
                rw [hSubE]
                ext w
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
                  List.not_mem_nil, or_false]
                constructor
                · rintro ⟨d, (rfl | rfl | rfl | rfl), hw⟩ <;>
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢ <;>
                    rcases hw with rfl | rfl <;> simp
                · simp only [Finset.mem_insert, Finset.mem_singleton]
                  rintro (rfl | rfl | rfl | rfl)
                  · exact ⟨{v_pos, emb y₁}, Or.inl rfl, by simp⟩
                  · exact ⟨{v_neg, emb y₁}, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
                  · exact ⟨{v_pos, emb y₁}, Or.inl rfl, by simp⟩
                  · exact ⟨{v_pos, emb y₂}, Or.inr (Or.inl rfl), by simp⟩
              rw [hSubV, hSubE]
              have hey12 : emb y₁ ≠ emb y₂ := fun h => hy12_ne (hemb_inj h)
              refine ⟨hHubConn {v_pos, v_neg, emb y₁, emb y₂} _ v_pos (by simp) ?_, ?_⟩
              · intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl | rfl
                · exact Relation.ReflTransGen.refl
                · exact @Relation.ReflTransGen.head _ _ v_neg (emb y₁) v_pos
                    ⟨{v_neg, emb y₁}, by simp, by simp, by simp⟩
                    (Relation.ReflTransGen.single
                      ⟨{v_pos, emb y₁}, by simp, by simp, by simp⟩)
                · exact Relation.ReflTransGen.single
                    ⟨{v_pos, emb y₁}, by simp, by simp, by simp⟩
                · exact Relation.ReflTransGen.single
                    ⟨{v_pos, emb y₂}, by simp, by simp, by simp⟩
              · intro y hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl | rfl | rfl
                · simp [hpos_ne_neg, (hemb_ne_pos y₁).symm, (hemb_ne_pos y₂).symm]
                · simp [hpos_ne_neg.symm, (hemb_ne_neg y₁).symm, (hemb_ne_neg y₂).symm]
                · simp [hemb_ne_pos y₁, hemb_ne_neg y₁, hey12]
                · simp [hemb_ne_pos y₂, hemb_ne_neg y₂, hey12.symm]
      exact ⟨hBipyClosed, hBipyConn, hBipyChi⟩
    · 
      have hEq : lkTris = tris_m.map (fun s => s.image emb) := by
        dsimp only [lkTris, K_susp]
        rw [List.filter_append]
        have hPosNil : (oriTris_m.map tetPos).filter
            (fun t => decide (v_neg ∈ zhTetFinset t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro t ht
          rcases List.mem_map.mp ht with ⟨q, _, rfl⟩
          simp [hNegNotPos q]
        have hNegAll : (oriTris_m.map tetNeg).filter
            (fun t => decide (v_neg ∈ zhTetFinset t)) = oriTris_m.map tetNeg := by
          rw [List.filter_eq_self]
          intro t ht
          rcases List.mem_map.mp ht with ⟨q, _, rfl⟩
          simp [hSetNeg q]
        rw [hPosNil, hNegAll, List.nil_append]
        refine List.ext_getElem (by simp [tris_m]) fun idx h1 h2 => ?_
        simp only [tris_m, List.getElem_map, hSetNeg _,
          Finset.sdiff_singleton_eq_erase, Finset.erase_insert (hNegNotMemImg _)]
      rw [hEq]
      exact hPolarSurfProps
    · 
      have hEq : lkTris = tris_m.map (fun s => s.image emb) := by
        dsimp only [lkTris, K_susp]
        rw [List.filter_append]
        have hPosAll : (oriTris_m.map tetPos).filter
            (fun t => decide (v_pos ∈ zhTetFinset t)) = oriTris_m.map tetPos := by
          rw [List.filter_eq_self]
          intro t ht
          rcases List.mem_map.mp ht with ⟨q, _, rfl⟩
          simp [hSetPos q]
        have hNegNil : (oriTris_m.map tetNeg).filter
            (fun t => decide (v_pos ∈ zhTetFinset t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro t ht
          rcases List.mem_map.mp ht with ⟨q, _, rfl⟩
          simp [hPosNotNeg q]
        rw [hPosAll, hNegNil, List.append_nil]
        refine List.ext_getElem (by simp [tris_m]) fun idx h1 h2 => ?_
        simp only [tris_m, List.getElem_map, hSetPos _,
          Finset.sdiff_singleton_eq_erase, Finset.erase_insert (hPosNotMemImg _)]
      rw [hEq]
      exact hPolarSurfProps

  have hFC1_susp : IsFC1CombMan3 K_susp :=
    ⟨hSusp_ne, hSusp_nodup, hSusp_card4, hSusp_cover,
     fun f hf hex => Or.inr (hSusp_mult2 f hf hex),
     hSusp_noDupFace, hSusp_links⟩

  
  
  
  have hMan_susp : IsZHOrientablePLMan3 K_susp := (hEquiv K_susp).mpr hFC1_susp
  obtain ⟨φ_v, ψ_v, hCont_φv, hPA_ψv, _, hMaps_φv, hMaps_ψv, hLeft_ψφ, hRight_φψ, _, hImg_lk⟩ :=
    (hMan_susp.2.2.2.2.2.2 v_pos).1 (fun f hf => False.elim (hNoBdry_susp f hf))

  let L_set : Set (Fin K_susp.n → ℝ) := {w ∈ K_susp.closedStar v_pos | w v_pos = 0}
  let cubeBdry : Set R3 := closedCube3 1 \ openCube3 1
  have hMaps_φL : Set.MapsTo φ_v L_set cubeBdry := by
    intro w hw
    change φ_v w ∈ closedCube3 1 \ openCube3 1
    rw [← hImg_lk]
    exact Set.mem_image_of_mem φ_v hw
  have hMaps_ψL : Set.MapsTo ψ_v cubeBdry L_set := by
    intro x hx
    have hx' : x ∈ φ_v '' L_set := by
      rw [hImg_lk]; exact hx
    rcases hx' with ⟨w, hw, rfl⟩
    rw [hLeft_ψφ w hw.1]
    exact hw

  let L_to : (Fin N → ℝ) → (Fin K_susp.n → ℝ) :=
    fun w k => if hk : k.val < m then w (ι_C ⟨k.val, hk⟩) else 0
  let P_from : (Fin K_susp.n → ℝ) → (Fin N → ℝ) :=
    fun u j => if hj : j ∈ C then u (emb (e_C ⟨j, hj⟩)) else 0

  have hCont_Lto : Continuous L_to := by
    refine continuous_pi fun k => ?_
    dsimp only [L_to]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  have hCont_Pfrom : Continuous P_from := by
    refine continuous_pi fun j => ?_
    dsimp only [P_from]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const

  let S₁ : Set (Fin N → ℝ) := surf2Carrier N trisC
  have hPL_id : ∀ w ∈ S₁, P_from (L_to w) = w := by
    rintro w ⟨f₀, hf₀, hwf₀⟩
    have hf₀_subC : f₀ ⊆ C := by
      intro j hj
      rw [← hVertsEqC, surf2Verts, Finset.mem_filter]
      exact ⟨Finset.mem_univ j, f₀, hf₀, hj⟩
    ext j
    dsimp only [P_from, L_to]
    split_ifs with hj hk
    · have hi_eq : (⟨(emb (e_C ⟨j, hj⟩)).val, hk⟩ : Fin m) = e_C ⟨j, hj⟩ := Fin.ext rfl
      rw [hi_eq]
      exact congrArg w (hι_apply j hj)
    · exact absurd (e_C ⟨j, hj⟩).isLt hk
    · exact (hwf₀.2.2 j (fun hjf => hj (hf₀_subC hjf))).symm

  have hLP_id : ∀ u ∈ L_set, L_to (P_from u) = u := by
    rintro u ⟨⟨t, ht, hv_t, hut⟩, huv_pos⟩
    have huv_neg : u v_neg = 0 := by
      rcases List.mem_append.mp ht with hpos | hneg
      · rcases List.mem_map.mp hpos with ⟨q, _, rfl⟩
        exact hut.2.2 v_neg (hNegNotPos q)
      · rcases List.mem_map.mp hneg with ⟨q, _, rfl⟩
        exact absurd hv_t (hPosNotNeg q)
    ext k
    dsimp only [L_to, P_from]
    rcases hFinCases k with ⟨i, rfl⟩ | rfl | rfl
    · split_ifs with hk hj
      · have hi_eq : (⟨(emb i).val, hk⟩ : Fin m) = i := Fin.ext rfl
        have hj_eq : (⟨ι_C ⟨(emb i).val, hk⟩, hj⟩ : ↥C) = ⟨ι_C i, hι_mem i⟩ :=
          Subtype.ext (congrArg ι_C hi_eq)
        rw [hj_eq, heC_apply i]
      · have hi_eq : (⟨(emb i).val, hk⟩ : Fin m) = i := Fin.ext rfl
        have hmem : ι_C ⟨(emb i).val, hk⟩ ∈ C := by rw [hi_eq]; exact hι_mem i
        exact absurd hmem hj
      · exact absurd i.isLt hk
    · split_ifs with hk _
      · exact absurd hk (by dsimp [v_neg]; omega)
      · exact absurd hk (by dsimp [v_neg]; omega)
      · exact huv_neg.symm
    · split_ifs with hk _
      · exact absurd hk (by dsimp [v_pos]; omega)
      · exact absurd hk (by dsimp [v_pos]; omega)
      · exact huv_pos.symm

  have hSum_emb : ∀ g : Fin K_susp.n → ℝ,
      (∑ k : Fin K_susp.n, g k) = (∑ i : Fin m, g (emb i)) + g v_neg + g v_pos := by
    intro g
    change (∑ k : Fin (m + 2), g k) = _
    rw [Fin.sum_univ_add]
    have h2 : (∑ i : Fin 2, g (Fin.natAdd m i)) = g v_neg + g v_pos := by
      rw [Fin.sum_univ_two]
      rfl
    rw [h2, ← add_assoc]

  have hMaps_Lto : Set.MapsTo L_to S₁ L_set := by
    rintro w ⟨f₀, hf₀, hwf₀⟩
    have hf₀_subC : f₀ ⊆ C := by
      intro j hj
      rw [← hVertsEqC, surf2Verts, Finset.mem_filter]
      exact ⟨Finset.mem_univ j, f₀, hf₀, hj⟩
    rw [← hTrisMapEq] at hf₀
    rcases List.mem_map.mp hf₀ with ⟨s, hs, hs_img⟩
    rcases List.mem_map.mp hs with ⟨q, hq, rfl⟩
    refine ⟨⟨tetPos q, List.mem_append_left _ (List.mem_map_of_mem hq), ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hSetPos]; exact Finset.mem_insert_self _ _
    · intro k; dsimp only [L_to]; split_ifs with hk
      · exact hwf₀.1 _
      · exact le_rfl
    · rw [hSum_emb]
      have hNeg0 : L_to w v_neg = 0 := by
        dsimp only [L_to]; split_ifs with hk
        · exact absurd hk (by dsimp [v_neg]; omega)
        · rfl
      have hPos0 : L_to w v_pos = 0 := by
        dsimp only [L_to]; split_ifs with hk
        · exact absurd hk (by dsimp [v_pos]; omega)
        · rfl
      rw [hNeg0, hPos0, add_zero, add_zero]
      have hSumM : (∑ i : Fin m, L_to w (emb i)) = ∑ i : Fin m, w (ι_C i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [L_to]
        split_ifs with hk
        · have hi_eq : (⟨(emb i).val, hk⟩ : Fin m) = i := Fin.ext rfl
          rw [hi_eq]
        · exact absurd i.isLt hk
      rw [hSumM, ← Finset.sum_image (fun a _ b _ h => hι_inj h), hUnivImgC]
      have hSumC : (∑ j ∈ C, w j) = ∑ j : Fin N, w j := by
        refine Finset.sum_subset (Finset.subset_univ C) fun j _ hjC => ?_
        exact hwf₀.2.2 j (fun hjf => hjC (hf₀_subC hjf))
      rw [hSumC, hwf₀.2.1]
    · intro k hk_not
      dsimp only [L_to]
      split_ifs with hk
      · let i : Fin m := ⟨k.val, hk⟩
        have hk_emb : k = emb i := Fin.ext rfl
        have hi_not : i ∉ triSet3 q := by
          intro hi_in
          apply hk_not
          rw [hk_emb, hSetPos]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb hi_in)
        have hι_not : ι_C i ∉ f₀ := by
          rw [← hs_img, Finset.mem_image]
          rintro ⟨j, hj, hij⟩
          exact hi_not (hι_inj hij ▸ hj)
        exact hwf₀.2.2 (ι_C i) hι_not
      · rfl
    · dsimp only [L_to]
      split_ifs with hk
      · exact absurd hk (by dsimp [v_pos]; omega)
      · rfl

  have hMaps_Pfrom : Set.MapsTo P_from L_set S₁ := by
    rintro u ⟨⟨t, ht, hv_t, hut⟩, huv_pos⟩
    have hPosCase : ∃ q ∈ oriTris_m, t = tetPos q := by
      rcases List.mem_append.mp ht with hpos | hneg
      · rcases List.mem_map.mp hpos with ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl⟩
      · rcases List.mem_map.mp hneg with ⟨q, _, rfl⟩
        exact absurd hv_t (hPosNotNeg q)
    rcases hPosCase with ⟨q, hq, rfl⟩
    have huv_neg : u v_neg = 0 := hut.2.2 v_neg (hNegNotPos q)
    let f₀ : Finset (Fin N) := (triSet3 q).image ι_C
    have hf₀_mem : f₀ ∈ trisC := by
      rw [← hTrisMapEq]
      exact List.mem_map_of_mem (List.mem_map_of_mem hq)
    refine ⟨f₀, hf₀_mem, ?_, ?_, ?_⟩
    · intro j; dsimp only [P_from]; split_ifs
      · exact hut.1 _
      · exact le_rfl
    · have hSumC : (∑ j : Fin N, P_from u j) = ∑ j ∈ C, P_from u j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ C) fun j _ hjC => ?_
        dsimp only [P_from]
        split_ifs; rfl
      rw [hSumC, ← hUnivImgC, Finset.sum_image (fun a _ b _ h => hι_inj h)]
      have hSumM : (∑ i : Fin m, P_from u (ι_C i)) = ∑ i : Fin m, u (emb i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [P_from]
        split_ifs with hj
        · rw [heC_apply i]
        · exact absurd (hι_mem i) hj
      rw [hSumM]
      have hTot := hut.2.1
      rw [hSum_emb, huv_neg, huv_pos, add_zero, add_zero] at hTot
      exact hTot
    · intro j hj_not
      dsimp only [P_from]
      split_ifs with hj
      · have he_not : e_C ⟨j, hj⟩ ∉ triSet3 q := by
          intro hin
          apply hj_not
          dsimp only [f₀]
          rw [← hι_apply j hj]
          exact Finset.mem_image_of_mem ι_C hin
        apply hut.2.2
        rw [hSetPos, Finset.mem_insert]
        rintro (h | h)
        · exact hemb_ne_pos _ h
        · rcases Finset.mem_image.mp h with ⟨i, hi, hij⟩
          exact he_not (hemb_inj hij ▸ hi)
      · rfl

  let Φ_S : (Fin N → ℝ) → R3 := fun w => φ_v (L_to w)
  let Ψ_S : R3 → (Fin N → ℝ) := fun x => P_from (ψ_v x)
  have hCont_ΦS : ContinuousOn Φ_S S₁ :=
    (hCont_φv.mono fun _ hw => hw.1).comp hCont_Lto.continuousOn hMaps_Lto
  have hCont_ΨS : ContinuousOn Ψ_S cubeBdry :=
    hCont_Pfrom.continuousOn.comp (hPA_ψv.1.mono fun _ hx => hx.1) (Set.mapsTo_univ _ _)
  have hMaps_ΦS : Set.MapsTo Φ_S S₁ cubeBdry := hMaps_φL.comp hMaps_Lto
  have hMaps_ΨS : Set.MapsTo Ψ_S cubeBdry S₁ := hMaps_Pfrom.comp hMaps_ψL
  have hΨΦ_S : ∀ w ∈ S₁, Ψ_S (Φ_S w) = w := by
    intro w hw
    dsimp only [Φ_S, Ψ_S]
    rw [hLeft_ψφ (L_to w) (hMaps_Lto hw).1, hPL_id w hw]
  have hΦΨ_S : ∀ x ∈ cubeBdry, Φ_S (Ψ_S x) = x := by
    intro x hx
    dsimp only [Φ_S, Ψ_S]
    rw [hLP_id (ψ_v x) (hMaps_ψL hx), hRight_φψ x hx.1]

  
  
  
  have hD_sub_S1 : surf2Carrier N tris_D ⊆ S₁ := by
    rintro w ⟨f, hf, hwf⟩
    exact ⟨f, hSubD f hf, hwf⟩

  have hp₀_S1 : p₀ ∈ S₁ := hD_sub_S1 hp₀.1
  let q_star : R3 := Φ_S p₀
  have hq_star_mem : q_star ∈ cubeBdry := hMaps_ΦS hp₀_S1
  let α : ℝ → R3 := fun t => Φ_S (γ t)

  let supNorm3 : R3 → ℝ := fun x => max (|x 0|) (max (|x 1|) (|x 2|))
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_sup : Continuous supNorm3 :=
    (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)
  have hSup_nonneg : ∀ x : R3, 0 ≤ supNorm3 x :=
    fun x => le_trans (abs_nonneg _) (le_max_left _ _)
  have hCoord_le_sup : ∀ (x : R3) (i : Fin 3), |x i| ≤ supNorm3 x := by
    intro x i
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hSup_eq_zero : ∀ x : R3, supNorm3 x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro h0
      ext i
      have hi : |x i| ≤ 0 := h0 ▸ hCoord_le_sup x i
      exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
    · rintro rfl
      simp [supNorm3]
  have hSup_smul : ∀ (c : ℝ) (x : R3), 0 ≤ c → supNorm3 (c • x) = c * supNorm3 x := by
    intro c x hc
    dsimp only [supNorm3]
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
      mul_max_of_nonneg _ _ hc]
  have hSup_neg : ∀ x : R3, supNorm3 (-x) = supNorm3 x := by
    intro x
    dsimp only [supNorm3]
    simp only [PiLp.neg_apply, abs_neg]
  have hBdry_iff : ∀ x : R3, x ∈ cubeBdry ↔ supNorm3 x = 1 := by
    intro x
    constructor
    · rintro ⟨hcl, hnop⟩
      have hle : supNorm3 x ≤ 1 := max_le (hcl 0) (max_le (hcl 1) (hcl 2))
      rcases lt_or_eq_of_le hle with hlt | heq
      · exfalso
        exact hnop fun i => lt_of_le_of_lt (hCoord_le_sup x i) hlt
      · exact heq
    · intro heq
      refine ⟨fun i => heq ▸ hCoord_le_sup x i, fun hop => ?_⟩
      have hlt : supNorm3 x < 1 := max_lt (hop 0) (max_lt (hop 1) (hop 2))
      linarith

  have hSup_qstar : supNorm3 q_star = 1 := (hBdry_iff q_star).mp hq_star_mem
  have hγ_S1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S₁ :=
    fun t ht => hD_sub_S1 (hMapsγ ht).2
  have hCont_α : ContinuousOn α (Set.Icc (0 : ℝ) 1) :=
    hCont_ΦS.comp hContγ hγ_S1
  have hα_bdry : ∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ cubeBdry ∧ α t ≠ q_star := by
    intro t ht
    refine ⟨hMaps_ΦS (hγ_S1 t ht), fun hEq => ?_⟩
    have hγp : γ t = p₀ := by
      calc γ t = Ψ_S (Φ_S (γ t)) := (hΨΦ_S (γ t) (hγ_S1 t ht)).symm
        _ = Ψ_S q_star := congrArg Ψ_S hEq
        _ = p₀ := hΨΦ_S p₀ hp₀_S1
    exact hp₀.2 (hγp ▸ (hMapsγ ht).1)

  let Q_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let V_vec : ℝ × ℝ → R3 := fun p => (1 - p.1) • α p.2 - p.1 • q_star
  let H_cube : ℝ × ℝ → R3 := fun p => (supNorm3 (V_vec p))⁻¹ • V_vec p

  have hV_pos_and_avoid : ∀ p ∈ Q_sq,
      0 < supNorm3 (V_vec p) ∧ H_cube p ∈ cubeBdry ∧ H_cube p ≠ q_star := by
    rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
    obtain ⟨hα_in, hα_ne⟩ := hα_bdry t ht
    have hSup_α : supNorm3 (α t) = 1 := (hBdry_iff (α t)).mp hα_in
    have h1s : 0 ≤ 1 - s := by linarith
    have hV_ne0 : supNorm3 (V_vec (s, t)) ≠ 0 := by
      intro h0
      have hVec0 : V_vec (s, t) = 0 := (hSup_eq_zero _).mp h0
      have hEqSmul : (1 - s) • α t = s • q_star := sub_eq_zero.mp hVec0
      have hNormEq : supNorm3 ((1 - s) • α t) = supNorm3 (s • q_star) :=
        congrArg supNorm3 hEqSmul
      rw [hSup_smul _ _ h1s, hSup_smul _ _ hs0, hSup_α, hSup_qstar, mul_one, mul_one] at hNormEq
      have hs_half : s = 1 / 2 := by linarith
      apply hα_ne
      ext i
      have hi := congrArg (fun v : R3 => v i) hEqSmul
      simp only [PiLp.smul_apply, smul_eq_mul, hs_half] at hi
      linarith
    have hV_pos : 0 < supNorm3 (V_vec (s, t)) :=
      lt_of_le_of_ne (hSup_nonneg _) (Ne.symm hV_ne0)
    have hH_bdry : H_cube (s, t) ∈ cubeBdry := by
      rw [hBdry_iff]
      dsimp only [H_cube]
      rw [hSup_smul _ _ (inv_nonneg.mpr (le_of_lt hV_pos)), inv_mul_cancel₀ hV_ne0]
    have hH_ne : H_cube (s, t) ≠ q_star := by
      intro hEq
      let d : ℝ := supNorm3 (V_vec (s, t))
      have hd_pos : 0 < d := hV_pos
      have hd_ne : d ≠ 0 := hV_ne0
      have hRearr : (1 - s) • α t = (d + s) • q_star := by
        ext i
        have hi := congrArg (fun v : R3 => v i) hEq
        change d⁻¹ * ((1 - s) * α t i - s * q_star i) = q_star i at hi
        have hi2 : d * (d⁻¹ * ((1 - s) * α t i - s * q_star i)) = d * q_star i :=
          congrArg (d * ·) hi
        rw [← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul] at hi2
        simp only [PiLp.smul_apply, smul_eq_mul]
        linarith
      have hds_pos : 0 < d + s := by linarith
      have hNormEq : supNorm3 ((1 - s) • α t) = supNorm3 ((d + s) • q_star) :=
        congrArg supNorm3 hRearr
      rw [hSup_smul _ _ h1s, hSup_smul _ _ (le_of_lt hds_pos), hSup_α, hSup_qstar,
          mul_one, mul_one] at hNormEq
      apply hα_ne
      ext i
      have hi := congrArg (fun v : R3 => v i) hRearr
      simp only [PiLp.smul_apply, smul_eq_mul, ← hNormEq] at hi
      have h1s_pos : 0 < 1 - s := by linarith
      nlinarith
    exact ⟨hV_pos, hH_bdry, hH_ne⟩

  have hCont_V : ContinuousOn V_vec Q_sq := by
    refine ContinuousOn.sub ?_ ?_
    · exact ((continuous_const.sub continuous_fst).continuousOn).smul
        (hCont_α.comp continuous_snd.continuousOn fun p hp => hp.2)
    · exact continuous_fst.continuousOn.smul continuousOn_const

  have hCont_Hcube : ContinuousOn H_cube Q_sq :=
    ((hCont_sup.comp_continuousOn hCont_V).inv₀
      fun p hp => ne_of_gt (hV_pos_and_avoid p hp).1).smul hCont_V

  have hNegQ_mem : -q_star ∈ cubeBdry ∧ -q_star ≠ q_star := by
    refine ⟨(hBdry_iff (-q_star)).mpr (by rw [hSup_neg, hSup_qstar]), fun hEq => ?_⟩
    have hq0 : q_star = 0 := by
      ext i
      have hi := congrArg (fun v : R3 => v i) hEq
      change -(q_star i) = q_star i at hi
      change q_star i = 0
      linarith
    rw [hq0, (hSup_eq_zero 0).mpr rfl] at hSup_qstar
    norm_num at hSup_qstar

  
  let X_punc : Set (Fin N → ℝ) := S₁ \ {p₀}
  let H_surf : ℝ × ℝ → (Fin N → ℝ) := fun p => Ψ_S (H_cube p)
  let w_end : Fin N → ℝ := Ψ_S (-q_star)

  have hΨ_punc : ∀ x : R3, x ∈ cubeBdry → x ≠ q_star → Ψ_S x ∈ X_punc := by
    intro x hx_b hx_ne
    refine ⟨hMaps_ΨS hx_b, fun hEq => hx_ne ?_⟩
    rw [Set.mem_singleton_iff] at hEq
    calc x = Φ_S (Ψ_S x) := (hΦΨ_S x hx_b).symm
      _ = Φ_S p₀ := congrArg Φ_S hEq
      _ = q_star := rfl

  have hw_end_mem : w_end ∈ X_punc := hΨ_punc (-q_star) hNegQ_mem.1 hNegQ_mem.2
  have hMaps_Hsurf : ∀ p ∈ Q_sq, H_surf p ∈ X_punc :=
    fun p hp => hΨ_punc (H_cube p) (hV_pos_and_avoid p hp).2.1 (hV_pos_and_avoid p hp).2.2
  have hCont_Hsurf : ContinuousOn H_surf Q_sq :=
    hCont_ΨS.comp hCont_Hcube fun p hp => (hV_pos_and_avoid p hp).2.1

  
  
  
  have hClosed_simp : ∀ f : Finset (Fin N), IsClosed (simplexCarrier N f) := by
    have hContSum : Continuous (fun w : Fin N → ℝ => ∑ i : Fin N, w i) := by
      have hSub : ∀ s : Finset (Fin N), Continuous (fun w : Fin N → ℝ => ∑ i ∈ s, w i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert a s ha ih =>
          have h1 : (fun w : Fin N → ℝ => ∑ i ∈ insert a s, w i) =
              ((fun w : Fin N → ℝ => w a) + (fun w : Fin N → ℝ => ∑ i ∈ s, w i)) := by
            ext w; exact Finset.sum_insert ha
          rw [h1]
          exact (continuous_apply a).add ih
      exact hSub Finset.univ
    intro f
    have hEq : simplexCarrier N f =
        ((⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
         {w : Fin N → ℝ | ∑ i : Fin N, w i = 1}) ∩
        (⋂ i : Fin N, {w : Fin N → ℝ | i ∉ f → w i = 0}) := by
      ext w
      simp only [simplexCarrier, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq hContSum continuous_const)).inter (isClosed_iInter fun i => ?_)
    by_cases hi : i ∈ f
    · have hSetUniv : {w : Fin N → ℝ | i ∉ f → w i = 0} = Set.univ := by
        ext w; simp [hi]
      rw [hSetUniv]; exact isClosed_univ
    · have hSetEq : {w : Fin N → ℝ | i ∉ f → w i = 0} = {w : Fin N → ℝ | w i = 0} := by
        ext w; simp [hi]
      rw [hSetEq]; exact isClosed_eq (continuous_apply i) continuous_const

  have hClosed_surf : ∀ L : List (Finset (Fin N)), IsClosed (surf2Carrier N L) := by
    intro L
    induction L with
    | nil =>
      have hEmpty : surf2Carrier N [] = ∅ := by ext w; simp [surf2Carrier]
      rw [hEmpty]; exact isClosed_empty
    | cons hd tl ih =>
      have hCons : surf2Carrier N (hd :: tl) = simplexCarrier N hd ∪ surf2Carrier N tl := by
        ext w; simp [surf2Carrier]
      rw [hCons]
      exact (hClosed_simp hd).union ih

  let R₁ : (Fin N → ℝ) → (Fin N → ℝ) :=
    fun w => if w ∈ surf2Carrier N tris_rem then w else r₀ w

  have hCont_R₁ : ContinuousOn R₁ X_punc := by
    rw [continuousOn_iff_continuous_domRestrict]
    let A_Z : Set ↥X_punc := {z | z.1 ∈ surf2Carrier N tris_rem}
    let B_Z : Set ↥X_punc := {z | z.1 ∈ surf2Carrier N tris_D}
    have hCl_A : IsClosed A_Z := (hClosed_surf tris_rem).preimage continuous_subtype_val
    have hCl_B : IsClosed B_Z := (hClosed_surf tris_D).preimage continuous_subtype_val
    have hUnion_Z : A_Z ∪ B_Z = Set.univ := by
      ext ⟨w, ⟨f, hf, hwf⟩, _⟩
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      rcases hCover f hf with hrem | hD
      · exact Or.inl ⟨f, hrem, hwf⟩
      · exact Or.inr ⟨f, hD, hwf⟩
    rw [← continuousOn_univ, ← hUnion_Z]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hCl_A hCl_B
    · refine continuous_subtype_val.continuousOn.congr fun z hz => ?_
      change R₁ z.1 = z.1
      dsimp only [R₁]
      split_ifs with hrem
      · rfl
      · exact absurd hz hrem
    · refine (hrCont.comp continuous_subtype_val.continuousOn
        fun z hz => ⟨hz, z.2.2⟩).congr fun z hz => ?_
      change R₁ z.1 = r₀ z.1
      dsimp only [R₁]
      split_ifs with hrem
      · exact (hrId z.1 ⟨hrem, hz⟩).symm
      · rfl

  have hMaps_R₁ : Set.MapsTo R₁ X_punc (surf2Carrier N tris_rem) := by
    rintro w ⟨⟨f, hf, hwf⟩, hne⟩
    dsimp only [R₁]
    split_ifs with hrem
    · exact hrem
    · rcases hCover f hf with hf_rem | hf_D
      · exact absurd ⟨f, hf_rem, hwf⟩ hrem
      · exact (hrMaps ⟨⟨f, hf_D, hwf⟩, hne⟩).1

  
  have hNull_rem : IsZHNullhomotopicLoopIn (surf2Carrier N tris_rem) γ := by
    refine ⟨fun p => R₁ (H_surf p), R₁ w_end, hMaps_R₁ hw_end_mem,
      hCont_R₁.comp hCont_Hsurf hMaps_Hsurf,
      fun s hs t ht => hMaps_R₁ (hMaps_Hsurf (s, t) ⟨hs, ht⟩),
      fun s _ => ?_, fun t ht => ⟨?_, ?_⟩⟩
    · have hα01 : α 0 = α 1 := congrArg Φ_S hLoopγ
      have hV01 : V_vec (s, 0) = V_vec (s, 1) := by dsimp [V_vec]; rw [hα01]
      dsimp only [H_surf, H_cube]
      rw [hV01]
    · have hV0 : V_vec (0, t) = α t := by
        dsimp only [V_vec]; simp
      have hSup_α : supNorm3 (α t) = 1 := (hBdry_iff (α t)).mp (hα_bdry t ht).1
      have hHc0 : H_cube (0, t) = α t := by
        dsimp only [H_cube]
        rw [hV0, hSup_α, inv_one, one_smul]
      have hHs0 : H_surf (0, t) = γ t := by
        dsimp only [H_surf]
        rw [hHc0]
        exact hΨΦ_S (γ t) (hγ_S1 t ht)
      dsimp only
      rw [hHs0]
      dsimp only [R₁]
      split_ifs with hrem
      · rfl
      · exact absurd (hMapsγ ht).1 hrem
    · have hV1 : V_vec (1, t) = -q_star := by
        dsimp only [V_vec]; simp
      have hHc1 : H_cube (1, t) = -q_star := by
        dsimp only [H_cube]
        rw [hV1, hSup_neg, hSup_qstar, inv_one, one_smul]
      dsimp only [H_surf, w_end]
      rw [hHc1]

  exact hEssγ hNull_rem


theorem fc1s_euler_parity_and_genus_sq_descent : (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ C_star : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K' : Finset (Fin K'.n))
      (X₀' : Finset (Fin K'.n))
      (σ_side' : Fin K'.n → ℤ)
      (W_loop' : List (Fin K'.n))
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      IsFC1SliceState W₁₁ t₀ K' ι_K' f_minus_K' X₀' σ_side' W_loop' →
      FC1SSurgeredSurfaceDecomp K₁ X₀₁ C_star K' X₀' ι_ref →
      fc1GenusSqSum K' X₀' < fc1GenusSqSum K₁ X₀₁ :=
by
  intro hEquiv W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ W₁
    K' ι_K' f_minus_K' X₀' σ_side' W_loop' ι_ref
    hState₁ hState' hSurg
  have hClosed₁ : IsClosedCombSurf2 K₁.n (fc1SurfTris K₁ X₀₁) :=
    hState₁.2.2.2.2.2.2.2.2.2.1
  have hVerts₁ : surf2Verts K₁.n (fc1SurfTris K₁ X₀₁) = X₀₁ :=
    hState₁.2.2.2.2.2.2.2.2.2.2.1
  have hClosed' : IsClosedCombSurf2 K'.n (fc1SurfTris K' X₀') :=
    hState'.2.2.2.2.2.2.2.2.2.1
  have hVerts' : surf2Verts K'.n (fc1SurfTris K' X₀') = X₀' :=
    hState'.2.2.2.2.2.2.2.2.2.2.1
  have hCstar : C_star ∈ fc1SurfComps K₁ X₀₁ := hSurg.1
  obtain ⟨bystanders, postComps, C'_neg, C'_pos,
      tris_rem, tris_D_neg, tris_D_pos,
      γ_neg, γ_pos, p_neg, p_pos, r_neg, r_pos,
      hDisj_bp, hCompsEq, hBystSum, hNegPost, hPosPost, hPostPair, hChiJump,
      hSub_Dneg, hSub_Dpos, hSepTris,
      hCont_neg, hLoop_neg, hMaps_neg, hEss_neg, hp_neg, hrCont_neg, hrMaps_neg, hrId_neg,
      hCont_pos, hLoop_pos, hMaps_pos, hEss_pos, hp_pos, hrCont_pos, hrMaps_pos, hrId_pos⟩ :=
    fc1ed_refinement_and_surgery_euler_jump fc1ed_contractible_patch_euler_one
      K₁ X₀₁ C_star K' X₀' ι_ref hClosed₁ hVerts₁ hClosed' hVerts' hSurg
  have hNegComp : C'_neg ∈ fc1SurfComps K' X₀' := by
    rw [hCompsEq]
    exact Finset.mem_union_right _ hNegPost
  have hPosComp : C'_pos ∈ fc1SurfComps K' X₀' := by
    rw [hCompsEq]
    exact Finset.mem_union_right _ hPosPost
  obtain ⟨_, hChi_star⟩ :=
    fc1ed_slice_comp_ori_and_euler_genus W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ W₁ hState₁ hCstar
  obtain ⟨hOri_neg, hChi_neg⟩ :=
    fc1ed_slice_comp_ori_and_euler_genus W₁₁ t₀ K' ι_K' f_minus_K' X₀' C'_neg σ_side' W_loop'
      hState' hNegComp
  obtain ⟨hOri_pos, hChi_pos⟩ :=
    fc1ed_slice_comp_ori_and_euler_genus W₁₁ t₀ K' ι_K' f_minus_K' X₀' C'_pos σ_side' W_loop'
      hState' hPosComp
  let g : ℕ := fc1CompGenus K₁ X₀₁ C_star
  let g₁ : ℕ := fc1CompGenus K' X₀' C'_neg
  let g₂ : ℕ := fc1CompGenus K' X₀' C'_pos
  have hPostLt : (∑ C' ∈ postComps, (fc1CompGenus K' X₀' C') ^ 2) < g ^ 2 := by
    by_cases hEq : C'_neg = C'_pos
    · have hSingle : postComps = {C'_neg} := by
        rw [hPostPair, hEq, Finset.pair_eq_singleton]
      rw [hSingle, Finset.sum_singleton]
      have hChiEq : fc1edCompChi K' X₀' C'_neg = fc1edCompChi K₁ X₀₁ C_star + 2 := by
        simpa [hSingle] using hChiJump
      have hg_int : 2 - 2 * (g₁ : ℤ) = (2 - 2 * (g : ℤ)) + 2 := by
        dsimp only [g, g₁]
        linarith [hChiEq, hChi_neg, hChi_star]
      have hg_eq : g = g₁ + 1 := by omega
      change g₁ ^ 2 < g ^ 2
      rw [hg_eq]
      nlinarith
    · rw [hPostPair, Finset.sum_pair hEq]
      have hChiPair :
          fc1edCompChi K' X₀' C'_neg + fc1edCompChi K' X₀' C'_pos =
            fc1edCompChi K₁ X₀₁ C_star + 2 := by
        simpa [hPostPair, Finset.sum_pair hEq] using hChiJump
      have hg_int : (2 - 2 * (g₁ : ℤ)) + (2 - 2 * (g₂ : ℤ)) = (2 - 2 * (g : ℤ)) + 2 := by
        dsimp only [g, g₁, g₂]
        linarith [hChiPair, hChi_neg, hChi_pos, hChi_star]
      have hg_eq : g = g₁ + g₂ := by omega
      obtain ⟨hRem_neg, hRem_pos⟩ := hSepTris hEq
      have hg₁_ne : g₁ ≠ 0 := by
        intro hg₁_zero
        have hChi2_neg : fc1edCompChi K' X₀' C'_neg = 2 := by
          have h0 : (g₁ : ℤ) = 0 := by exact_mod_cast hg₁_zero
          dsimp only [g₁] at h0
          linarith [hChi_neg, h0]
        exact fc1ed_no_sphere_cap_via_two_cone_suspension hEquiv K'.n C'_neg
          ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_neg)))
          tris_rem tris_D_neg γ_neg p_neg r_neg
          hOri_neg hChi2_neg hSub_Dneg hRem_neg
          hCont_neg hLoop_neg hMaps_neg hEss_neg hp_neg hrCont_neg hrMaps_neg hrId_neg
      have hg₂_ne : g₂ ≠ 0 := by
        intro hg₂_zero
        have hChi2_pos : fc1edCompChi K' X₀' C'_pos = 2 := by
          have h0 : (g₂ : ℤ) = 0 := by exact_mod_cast hg₂_zero
          dsimp only [g₂] at h0
          linarith [hChi_pos, h0]
        exact fc1ed_no_sphere_cap_via_two_cone_suspension hEquiv K'.n C'_pos
          ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_pos)))
          tris_rem tris_D_pos γ_pos p_pos r_pos
          hOri_pos hChi2_pos hSub_Dpos hRem_pos
          hCont_pos hLoop_pos hMaps_pos hEss_pos hp_pos hrCont_pos hrMaps_pos hrId_pos
      have hg₁_pos : 1 ≤ g₁ := Nat.one_le_iff_ne_zero.mpr hg₁_ne
      have hg₂_pos : 1 ≤ g₂ := Nat.one_le_iff_ne_zero.mpr hg₂_ne
      dsimp only [g₁, g₂] at *
      rw [hg_eq]
      nlinarith
  have hLhs : fc1GenusSqSum K' X₀' =
      (∑ C_r ∈ bystanders, (fc1CompGenus K' X₀' C_r) ^ 2) +
      (∑ C' ∈ postComps, (fc1CompGenus K' X₀' C') ^ 2) := by
    unfold fc1GenusSqSum
    rw [hCompsEq, Finset.sum_union hDisj_bp]
  rw [hLhs, ← hBystSum]
  dsimp only [g] at hPostLt
  omega


theorem fc1_single_compression_step : ZHCombLoopDiskProp →
    (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ M₀ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₀ : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ)),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      Set.InjOn ι₀ M₀.carrier →
      ι₀ '' M₀.carrier = W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
      (∀ γ : ℝ → (Fin M₀.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₀.carrier →
        IsZHNullhomotopicLoopIn W₁₁.carrier (ι₀ ∘ γ) →
        IsZHNullhomotopicLoopIn M₀.carrier γ) →
      ∀ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K : Finset (Fin K.n))
        (X₀ : Finset (Fin K.n))
        (σ_side : Fin K.n → ℤ)
        (W_loop : List (Fin K.n)),
        IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
        HasFC1CompressibleComp W₁₁ K ι_K X₀ →
        ∃ (K' : ZHCombMan3)
          (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
          (f_minus_K' : Finset (Fin K'.n))
          (X₀' : Finset (Fin K'.n))
          (σ_side' : Fin K'.n → ℤ)
          (W_loop' : List (Fin K'.n)),
          IsFC1SliceState W₁₁ t₀ K' ι_K' f_minus_K' X₀' σ_side' W_loop' ∧
          fc1GenusSqSum K' X₀' < fc1GenusSqSum K X₀ :=
by
  intro hLoop hEquiv hArr W₁₁ M₀ t₀ ι₀
    hMan_W11 hBdry_W11 ht0 hInj_ι0 hImg_M0 hLoopPush0
    K ι_K f_minus_K X₀ σ_side W_loop hState hComp
  have hDiskParam : CombDisk2SquareParamProp := comb_disk2_square_pl_param
  obtain ⟨K₁, ι₁, f_minus₁, X₀₁, σ₁, W₁, M_split, π_split, emb_neg, emb_pos,
      hState₁, hComp₁, hGenEq, hIso₁, hSplit⟩ :=
    fc1s_stage1_and_direct_vertex_split_man3 W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
      hMan_W11 hBdry_W11 ht0 hState hComp
  obtain ⟨C_star, ε_star, α₁, η_col, δ_sep, E_safe, cells_E, t_of_cell, hSafe⟩ :=
    fc1s_innermost_loop_and_safe_2handle_chart hDiskParam hLoop hEquiv hArr W₁₁ M₀ t₀ ι₀
      hMan_W11 hBdry_W11 ht0 hInj_ι0 hImg_M0 hLoopPush0
      K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ M_split π_split emb_neg emb_pos
      hState₁ hIso₁ hSplit hComp₁
  obtain ⟨K', ι_K', f_minus_K', X₀', σ_side', W_loop', ι_ref, hState', hSurgDecomp⟩ :=
    fc1s_arrangement_one_sided_2handle_surgery hEquiv hArr W₁₁ t₀
      K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell
      hMan_W11 hBdry_W11 ht0 hState₁ hIso₁ hSafe
  have hLt₁ : fc1GenusSqSum K' X₀' < fc1GenusSqSum K₁ X₀₁ :=
    fc1s_euler_parity_and_genus_sq_descent hEquiv W₁₁ t₀
      K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ W₁
      K' ι_K' f_minus_K' X₀' σ_side' W_loop' ι_ref
      hState₁ hState' hSurgDecomp
  rw [hGenEq] at hLt₁
  exact ⟨K', ι_K', f_minus_K', X₀', σ_side', W_loop', hState', hLt₁⟩


theorem fc1s1_select_and_orient_odd_comp : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n)),
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      ¬ HasFC1CompressibleComp W₁₁ K ι_K X₀ →
      ∃ (C₁ : Finset (Fin K.n)) (tris_ori : List (CombTri C₁.card)),
        IsFC1S1PreSelectedSurf W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori :=
by
  have hStd_cyc : ∀ a b c : Fin 4,
      zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) a b c =
        zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) b c a := by decide
  have hStd_dist : ∀ a b c : Fin 4,
      zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) a b c = true →
        a ≠ b ∧ b ≠ c ∧ a ≠ c := by decide
  have hStd_excl : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
      zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) a b c =
        !zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) a c b := by decide
  have hStd_intra_bool :
      (List.finRange 4).all (fun i =>
        (List.finRange 4).all (fun j =>
          (List.finRange 4).all (fun k =>
            (List.finRange 4).all (fun l =>
              !((i != j) && (i != k) && (i != l) && (j != k) && (j != l) && (k != l)) ||
                (zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i j l ==
                  !zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i j k))))) = true := by decide
  have hStd_intra : ∀ i j k l : Fin 4,
      i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i j l =
        !zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i j k := by
    intro i j k l hij hik hil hjk hjl hkl
    have h1 := List.all_eq_true.mp hStd_intra_bool i (List.mem_finRange i)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    have h3 := List.all_eq_true.mp h2 k (List.mem_finRange k)
    have h4 := List.all_eq_true.mp h3 l (List.mem_finRange l)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq,
      beq_iff_eq] at h4
    rcases h4 with (((((h | h) | h) | h) | h) | h) | h
    · exact absurd h hij
    · exact absurd h hik
    · exact absurd h hil
    · exact absurd h hjk
    · exact absurd h hjl
    · exact absurd h hkl
    · exact h

  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop hState hIncomp
  rcases hState with ⟨hFC1Man, _hPreK, _hInjK, _hImgK, _hBdryK, _hf_minus_bdry,
    _hf_minus_sub, _hf_minus_img, _hAmK, hClosed_all, hVerts_all, _hNoTetSub,
    hEdgeFull_all, hTetMeet, _hSigmaZero, hSigmaUnit, hNoSignMix, hTwoSides,
    _hLoopLen, _hLoopSteps, hWalkOdd_all⟩
  rcases hFC1Man with ⟨_hTetsNe, hTetsMapNodup, hTetCard4, _hAllVerts,
    hFaceMult, hNoSameOriFace, _hVertLinks⟩
  have hTetsNodup : K.tets.Nodup := List.Nodup.of_map zhTetFinset hTetsMapNodup

  
  have hFilterSub : ∀ {α : Type} (L : List α) (p q : α → Bool),
      (∀ x ∈ L, q x = true → p x = true) → (L.filter p).filter q = L.filter q := by
    intro α L p q h
    induction L with
    | nil => rfl
    | cons a as ih =>
      have ha := h a List.mem_cons_self
      have has := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      cases hp : p a <;> cases hq : q a <;> simp [List.filter, hp, hq, has] at ha ⊢
  have hNodupMapInj : ∀ {α β : Type} (L : List α) (g : α → β),
      (L.map g).Nodup → ∀ a ∈ L, ∀ b ∈ L, g a = g b → a = b := by
    intro α β L g hnd
    induction L with
    | nil => intro a ha; cases ha
    | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hx_nmem, hxs_nd⟩
      intro a ha b hb hgab
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact False.elim (hx_nmem (hgab ▸ List.mem_map_of_mem hb'))
      · exact False.elim (hx_nmem (hgab.symm ▸ List.mem_map_of_mem ha'))
      · exact ih hxs_nd a ha' b hb' hgab
  have hPairwiseOfNodup : ∀ {α : Type} (L : List α) (P : α → α → Prop),
      L.Nodup → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → P a b) → L.Pairwise P := by
    intro α L P hnd hP
    induction L with
    | nil => exact List.Pairwise.nil
    | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hx_nmem, hxs_nd⟩
      exact List.Pairwise.cons
        (fun y hy => hP x List.mem_cons_self y (List.mem_cons_of_mem x hy)
          (fun hEq => hx_nmem (hEq ▸ hy)))
        (ih hxs_nd (fun a ha b hb =>
          hP a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)))

  
  
  
  let S_all : List (Finset (Fin K.n)) := fc1SurfTris K X₀
  let adj : Fin K.n → Fin K.n → Prop := fc1SurfAdj S_all
  let R : Fin K.n → Fin K.n → Prop := Relation.ReflTransGen adj

  have hS_all_iff : ∀ f : Finset (Fin K.n),
      f ∈ S_all ↔ (f ⊆ X₀ ∧ f.card = 3) ∧ ∃ t ∈ K.tets, f ⊆ zhTetFinset t := by
    intro f
    dsimp [S_all, fc1SurfTris]
    rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq]

  have hadj_symm : ∀ {u v : Fin K.n}, adj u v → adj v u :=
    fun ⟨f, hf, hu, hv⟩ => ⟨f, hf, hv, hu⟩

  have hR_symm : ∀ {u v : Fin K.n}, R u v → R v u := by
    intro u v h
    induction h with
    | refl => exact .refl
    | tail _ hadj ih => exact Relation.ReflTransGen.head (hadj_symm hadj) ih

  have hComp_mem : ∀ v u : Fin K.n, u ∈ fc1CompVerts K X₀ v ↔ u ∈ X₀ ∧ R v u := by
    intro v u
    unfold fc1CompVerts
    exact @Finset.mem_filter _ _ (Classical.decPred _) X₀ u

  have hComps_disj : (fc1SurfComps K X₀ : Set (Finset (Fin K.n))).PairwiseDisjoint id := by
    intro Ca hCa Cb hCb hne
    unfold fc1SurfComps at hCa hCb
    rcases Finset.mem_image.mp hCa with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hCb with ⟨b, _, rfl⟩
    rw [Function.onFun, id_eq, Finset.disjoint_left]
    intro u hua hub
    obtain ⟨_, hRau⟩ := (hComp_mem a u).mp hua
    obtain ⟨_, hRbu⟩ := (hComp_mem b u).mp hub
    have hRab : R a b := hRau.trans (hR_symm hRbu)
    apply hne
    ext z
    simp only [hComp_mem]
    exact ⟨fun ⟨hz, hRaz⟩ => ⟨hz, (hR_symm hRab).trans hRaz⟩,
           fun ⟨hz, hRbz⟩ => ⟨hz, hRab.trans hRbz⟩⟩

  have hComps_biUnion : (fc1SurfComps K X₀).biUnion id = X₀ := by
    ext u
    simp only [Finset.mem_biUnion, id_eq, fc1SurfComps, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, _, rfl⟩, hu⟩
      exact ((hComp_mem a u).mp hu).1
    · intro hu
      exact ⟨fc1CompVerts K X₀ u, ⟨u, hu, rfl⟩, (hComp_mem u u).mpr ⟨hu, .refl⟩⟩

  have hSelect_C₁ : ∃ C₁ ∈ fc1SurfComps K X₀, fc1WalkCrossMod2 C₁ σ_side W_loop = 1 := by
    let L := W_loop.length
    let pCross : Finset (Fin K.n) → Fin L → Bool := fun S k =>
      let prev := W_loop[(k.val + L - 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let cur  := W_loop[k.val]'k.isLt
      let next := W_loop[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      decide (cur ∈ S ∧ σ_side prev * σ_side next = -1)
    let crossIdx : Finset (Fin K.n) → Finset (Fin L) :=
      fun S => Finset.univ.filter (fun k => pCross S k = true)
    have hCrossCard : ∀ S : Finset (Fin K.n),
        fc1WalkCrossMod2 S σ_side W_loop = ((crossIdx S).card : ZMod 2) := by
      intro S
      unfold fc1WalkCrossMod2
      have hnd : ((List.finRange L).filter (pCross S)).Nodup :=
        (List.nodup_finRange L).filter _
      have hlen : ((List.finRange L).filter (pCross S)).length =
          ((List.finRange L).filter (pCross S)).toFinset.card :=
        (List.toFinset_card_of_nodup hnd).symm
      have hfin : ((List.finRange L).filter (pCross S)).toFinset = crossIdx S := by
        ext k
        simp [crossIdx]
      change (((List.finRange L).filter (pCross S)).length : ZMod 2) = _
      rw [hlen, hfin]
    have hCrossDisj : (fc1SurfComps K X₀ : Set (Finset (Fin K.n))).PairwiseDisjoint crossIdx := by
      intro Ca hCa Cb hCb hne
      rw [Function.onFun, Finset.disjoint_left]
      intro k hkA hkB
      have hA : pCross Ca k = true := (Finset.mem_filter.mp hkA).2
      have hB : pCross Cb k = true := (Finset.mem_filter.mp hkB).2
      dsimp only [pCross] at hA hB
      rw [decide_eq_true_eq] at hA hB
      exact Finset.disjoint_left.mp (hComps_disj hCa hCb hne) hA.1 hB.1
    have hCrossUnion : (fc1SurfComps K X₀).biUnion crossIdx = crossIdx X₀ := by
      ext k
      simp only [Finset.mem_biUnion, crossIdx, Finset.mem_filter, Finset.mem_univ, true_and,
        pCross, decide_eq_true_eq]
      constructor
      · rintro ⟨C, hC, hcur, hprod⟩
        have hcurX : W_loop[k.val]'k.isLt ∈ X₀ := by
          rw [← hComps_biUnion, Finset.mem_biUnion]
          exact ⟨C, hC, hcur⟩
        exact ⟨hcurX, hprod⟩
      · rintro ⟨hcurX, hprod⟩
        rw [← hComps_biUnion, Finset.mem_biUnion] at hcurX
        rcases hcurX with ⟨C, hC, hcur⟩
        exact ⟨C, hC, hcur, hprod⟩
    have hCardSum : (crossIdx X₀).card = ∑ C ∈ fc1SurfComps K X₀, (crossIdx C).card := by
      rw [← hCrossUnion, Finset.card_biUnion hCrossDisj]
    have hSumMod2 : (∑ C ∈ fc1SurfComps K X₀, fc1WalkCrossMod2 C σ_side W_loop) = 1 := by
      calc (∑ C ∈ fc1SurfComps K X₀, fc1WalkCrossMod2 C σ_side W_loop)
          = ∑ C ∈ fc1SurfComps K X₀, ((crossIdx C).card : ZMod 2) :=
              Finset.sum_congr rfl (fun C _ => hCrossCard C)
        _ = ((∑ C ∈ fc1SurfComps K X₀, (crossIdx C).card : ℕ) : ZMod 2) :=
              (Nat.cast_sum _ _).symm
        _ = ((crossIdx X₀).card : ZMod 2) := by rw [← hCardSum]
        _ = fc1WalkCrossMod2 X₀ σ_side W_loop := (hCrossCard X₀).symm
        _ = 1 := hWalkOdd_all
    have hOneNe : (1 : ZMod 2) ≠ 0 := by decide
    rw [← hSumMod2] at hOneNe
    obtain ⟨C₁, hC₁_mem, hC₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hOneNe
    have hMod2One : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact ⟨C₁, hC₁_mem, hMod2One _ hC₁_ne⟩

  obtain ⟨C₁, hC₁_mem, hOdd⟩ := hSelect_C₁
  obtain ⟨a₀, ha₀_X₀, hC₁_def⟩ : ∃ a₀ ∈ X₀, fc1CompVerts K X₀ a₀ = C₁ := by
    simpa only [fc1SurfComps, Finset.mem_image] using hC₁_mem
  have hC₁_sub : C₁ ⊆ X₀ := by
    intro u hu
    rw [← hC₁_def] at hu
    exact ((hComp_mem a₀ u).mp hu).1
  have ha₀_C₁ : a₀ ∈ C₁ := by
    rw [← hC₁_def]
    exact (hComp_mem a₀ a₀).mpr ⟨ha₀_X₀, .refl⟩

  let F₁ : List (Finset (Fin K.n)) := S_all.filter (fun f => decide (f ⊆ C₁))

  have hTrap : ∀ f ∈ S_all, ∀ u ∈ f, u ∈ C₁ → f ⊆ C₁ := by
    intro f hf u huf huC v hvf
    have hf_sub : f ⊆ X₀ := ((hS_all_iff f).mp hf).1.1
    have hRau : R a₀ u := ((hComp_mem a₀ u).mp (hC₁_def ▸ huC)).2
    have hRav : R a₀ v := hRau.tail ⟨f, hf, huf, hvf⟩
    rw [← hC₁_def]
    exact (hComp_mem a₀ v).mpr ⟨hf_sub hvf, hRav⟩

  have hVertsF₁ : surf2Verts K.n F₁ = C₁ := by
    ext v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, F₁, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨f, ⟨_, hfC⟩, hvf⟩
      exact hfC hvf
    · intro hvC
      have hv_all : v ∈ surf2Verts K.n S_all := by
        rw [hVerts_all]
        exact hC₁_sub hvC
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv_all
      rcases hv_all with ⟨f, hfS, hvf⟩
      exact ⟨f, ⟨hfS, hTrap f hfS v hvf hvC⟩, hvf⟩

  have hClosedF₁ : IsClosedCombSurf2 K.n F₁ := by
    rcases hClosed_all with ⟨_hNe_all, hNd_all, hCard_all, hEdge_all, hLink_all⟩
    refine ⟨?_, hNd_all.filter _, ?_, ?_, ?_⟩
    · intro hEmpty
      have ha₀_v : a₀ ∈ surf2Verts K.n F₁ := hVertsF₁.symm ▸ ha₀_C₁
      simp only [surf2Verts, hEmpty, List.not_mem_nil, false_and, exists_false,
        Finset.filter_false, Finset.notMem_empty] at ha₀_v
    · intro f hf
      exact hCard_all f (List.mem_filter.mp hf).1
    · intro e he
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨he_card, f₀, hf₀, he_sub_f₀⟩
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hf₀_subC : f₀ ⊆ C₁ := of_decide_eq_true (List.mem_filter.mp hf₀).2
      have hu₀_C₁ : u₀ ∈ C₁ := hf₀_subC (he_sub_f₀ hu₀)
      have he_all : e ∈ surf2Edges K.n S_all := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨he_card, f₀, (List.mem_filter.mp hf₀).1, he_sub_f₀⟩
      have hFltEq : F₁.filter (fun f => decide (e ⊆ f)) =
          S_all.filter (fun f => decide (e ⊆ f)) := by
        refine hFilterSub S_all _ _ (fun f hfS he_f => ?_)
        rw [decide_eq_true_eq] at he_f ⊢
        exact hTrap f hfS u₀ (he_f hu₀) hu₀_C₁
      rw [hFltEq]
      exact hEdge_all e he_all
    · intro v hv
      have hvC : v ∈ C₁ := hVertsF₁ ▸ hv
      have hv_all : v ∈ surf2Verts K.n S_all := hVerts_all.symm ▸ (hC₁_sub hvC)
      have hFltV : F₁.filter (fun f => decide (v ∈ f)) =
          S_all.filter (fun f => decide (v ∈ f)) := by
        refine hFilterSub S_all _ _ (fun f hfS hvf => ?_)
        rw [decide_eq_true_eq] at hvf ⊢
        exact hTrap f hfS v hvf hvC
      dsimp only
      rw [hFltV]
      exact hLink_all v hv_all

  have hConnF₁ : IsSimpleGraphConn C₁ F₁ := by
    refine ⟨⟨a₀, ha₀_C₁⟩, fun u hu v hv => ?_⟩
    have hRau : R a₀ u := ((hComp_mem a₀ u).mp (hC₁_def ▸ hu)).2
    have hRav : R a₀ v := ((hComp_mem a₀ v).mp (hC₁_def ▸ hv)).2
    have hRuv : R u v := (hR_symm hRau).trans hRav
    suffices hWalk : ∀ z : Fin K.n, R u z →
        z ∈ C₁ ∧ Relation.ReflTransGen (fun a b => ∃ c ∈ F₁, a ∈ c ∧ b ∈ c) u z from
      (hWalk v hRuv).2
    intro z hRuz
    induction hRuz with
    | refl => exact ⟨hu, .refl⟩
    | tail _ hadj ih =>
      rcases hadj with ⟨f, hfS, hxf, hyf⟩
      have hfC : f ⊆ C₁ := hTrap f hfS _ hxf ih.1
      have hfF₁ : f ∈ F₁ := List.mem_filter.mpr ⟨hfS, decide_eq_true hfC⟩
      exact ⟨hfC hyf, ih.2.tail ⟨f, hfF₁, hxf, hyf⟩⟩

  have hIso : ∀ t ∈ K.tets, (zhTetFinset t ∩ C₁).Nonempty →
      zhTetFinset t ∩ X₀ = zhTetFinset t ∩ C₁ := by
    intro t ht ⟨u, hu⟩
    rcases Finset.mem_inter.mp hu with ⟨hu_t, hu_C₁⟩
    ext v
    simp only [Finset.mem_inter]
    refine ⟨fun ⟨hv_t, hv_X₀⟩ => ⟨hv_t, ?_⟩, fun ⟨hv_t, hv_C₁⟩ => ⟨hv_t, hC₁_sub hv_C₁⟩⟩
    by_cases hvu : v = u
    · exact hvu ▸ hu_C₁
    · let e : Finset (Fin K.n) := {u, v}
      have he_card : e.card = 2 := Finset.card_pair (Ne.symm hvu)
      have he_subX : e ⊆ X₀ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hC₁_sub hu_C₁
        · rw [Finset.mem_singleton.mp hx']; exact hv_X₀
      have he_subT : e ⊆ zhTetFinset t := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hu_t
        · rw [Finset.mem_singleton.mp hx']; exact hv_t
      have he_edge := hEdgeFull_all e he_card he_subX ⟨t, ht, he_subT⟩
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_edge
      rcases he_edge.2 with ⟨f, hfS, he_f⟩
      exact hTrap f hfS u (he_f (Finset.mem_insert_self u {v})) hu_C₁
        (he_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))

  have hEdgeFull : ∀ e : Finset (Fin K.n), e.card = 2 → e ⊆ C₁ →
      (∃ t ∈ K.tets, e ⊆ zhTetFinset t) → e ∈ surf2Edges K.n F₁ := by
    intro e he2 heC hexT
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    have he_all := hEdgeFull_all e he2 (Set.Subset.trans heC hC₁_sub) hexT
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_all ⊢
    rcases he_all.2 with ⟨f, hfS, hef⟩
    have hfC : f ⊆ C₁ := hTrap f hfS u (hef hu) (heC hu)
    exact ⟨he2, f, List.mem_filter.mpr ⟨hfS, decide_eq_true hfC⟩, hef⟩

  have hTriFull : ∀ f : Finset (Fin K.n), f.card = 3 → f ⊆ C₁ →
      (∃ t ∈ K.tets, f ⊆ zhTetFinset t) → f ∈ F₁ := by
    intro f hf3 hfC hexT
    have hfS : f ∈ S_all := (hS_all_iff f).mpr ⟨⟨Set.Subset.trans hfC hC₁_sub, hf3⟩, hexT⟩
    exact List.mem_filter.mpr ⟨hfS, decide_eq_true hfC⟩

  have hIncompF₁ : ∀ γ : ℝ → (Fin K.n → ℝ),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (surf2Carrier K.n F₁) →
      IsZHNullhomotopicLoopIn W₁₁.carrier (ι_K ∘ γ) →
      IsZHNullhomotopicLoopIn (surf2Carrier K.n F₁) γ := by
    intro γ hCont hLoop hMaps hNullW
    by_contra hNotNull
    exact hIncomp ⟨C₁, hC₁_mem, γ, hCont, hLoop, hMaps, hNotNull, hNullW⟩

  
  
  
  have hFace_mem_raw : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (a b c : Fin K.n),
      zhTetHasOrientedFace t a b c = true →
      a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧ c ∈ zhTetFinset t := by
    intro t a b c h
    unfold zhTetHasOrientedFace zhEvenCycle3 at h
    unfold zhTetFinset
    simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
                    (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                   (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                  (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp

  have hFace_cyc : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (a b c : Fin K.n),
      zhTetHasOrientedFace t a b c = zhTetHasOrientedFace t b c a := by
    intro t a b c
    have hCyc3 : ∀ x y z : Fin K.n, zhEvenCycle3 x y z a b c = zhEvenCycle3 x y z b c a := by
      intro x y z
      unfold zhEvenCycle3
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      tauto
    unfold zhTetHasOrientedFace
    rw [hCyc3, hCyc3, hCyc3, hCyc3]

  have hTetPullback : ∀ t ∈ K.tets,
      ∃ g_t : Fin 4 → Fin K.n,
        Function.Injective g_t ∧
        (∀ x : Fin K.n, x ∈ zhTetFinset t ↔ ∃ i : Fin 4, g_t i = x) ∧
        (∀ i j k : Fin 4,
          zhTetHasOrientedFace t (g_t i) (g_t j) (g_t k) =
            zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i j k) := by
    intro t ht
    let g_t : Fin 4 → Fin K.n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
    have hImg : Finset.univ.image g_t = zhTetFinset t := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, zhTetFinset,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [g_t]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    have hCardImg : (Finset.univ.image g_t).card = (Finset.univ : Finset (Fin 4)).card := by
      rw [hImg, hTetCard4 t ht]
      rfl
    have hInjOn : Set.InjOn g_t ↑(Finset.univ : Finset (Fin 4)) :=
      Finset.card_image_iff.mp hCardImg
    have hInj : Function.Injective g_t :=
      fun i j hij => hInjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
    refine ⟨g_t, hInj, ?_, ?_⟩
    · intro x
      rw [← hImg]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
    · intro i j k
      have hEv : ∀ p q r : Fin 4,
          zhEvenCycle3 (g_t p) (g_t q) (g_t r) (g_t i) (g_t j) (g_t k) =
            zhEvenCycle3 p q r i j k := by
        intro p q r
        unfold zhEvenCycle3
        simp only [hInj.eq_iff]
      change zhTetHasOrientedFace (g_t 0, g_t 1, g_t 2, g_t 3) (g_t i) (g_t j) (g_t k) = _
      unfold zhTetHasOrientedFace
      dsimp only
      rw [hEv, hEv, hEv, hEv]

  have hFace_dist : ∀ t ∈ K.tets, ∀ a b c : Fin K.n,
      zhTetHasOrientedFace t a b c = true →
      a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧ c ∈ zhTetFinset t ∧
        a ≠ b ∧ b ≠ c ∧ a ≠ c := by
    intro t ht a b c h
    obtain ⟨ha, hb, hc⟩ := hFace_mem_raw t a b c h
    obtain ⟨g_t, hInj, hMem, hPull⟩ := hTetPullback t ht
    obtain ⟨ia, rfl⟩ := (hMem a).mp ha
    obtain ⟨ib, rfl⟩ := (hMem b).mp hb
    obtain ⟨ic, rfl⟩ := (hMem c).mp hc
    rw [hPull] at h
    obtain ⟨hab, hbc, hac⟩ := hStd_dist ia ib ic h
    exact ⟨ha, hb, hc, fun e => hab (hInj e), fun e => hbc (hInj e), fun e => hac (hInj e)⟩

  have hFace_excl : ∀ t ∈ K.tets, ∀ a ∈ zhTetFinset t, ∀ b ∈ zhTetFinset t, ∀ c ∈ zhTetFinset t,
      a ≠ b → b ≠ c → a ≠ c →
      zhTetHasOrientedFace t a b c = !zhTetHasOrientedFace t a c b := by
    intro t ht a ha b hb c hc hab hbc hac
    obtain ⟨g_t, hInj, hMem, hPull⟩ := hTetPullback t ht
    obtain ⟨ia, rfl⟩ := (hMem a).mp ha
    obtain ⟨ib, rfl⟩ := (hMem b).mp hb
    obtain ⟨ic, rfl⟩ := (hMem c).mp hc
    rw [hPull, hPull]
    exact hStd_excl ia ib ic (fun e => hab (congrArg g_t e))
      (fun e => hbc (congrArg g_t e)) (fun e => hac (congrArg g_t e))

  have hFace_intra : ∀ t ∈ K.tets,
      ∀ x ∈ zhTetFinset t, ∀ y ∈ zhTetFinset t, ∀ w₁ ∈ zhTetFinset t, ∀ w₂ ∈ zhTetFinset t,
      x ≠ y → x ≠ w₁ → x ≠ w₂ → y ≠ w₁ → y ≠ w₂ → w₁ ≠ w₂ →
      zhTetHasOrientedFace t x y w₂ = !zhTetHasOrientedFace t x y w₁ := by
    intro t ht x hx y hy w₁ hw₁ w₂ hw₂ hxy hxw1 hxw2 hyw1 hyw2 hw12
    obtain ⟨g_t, _, hMem, hPull⟩ := hTetPullback t ht
    obtain ⟨ix, rfl⟩ := (hMem x).mp hx
    obtain ⟨iy, rfl⟩ := (hMem y).mp hy
    obtain ⟨iw1, rfl⟩ := (hMem w₁).mp hw₁
    obtain ⟨iw2, rfl⟩ := (hMem w₂).mp hw₂
    rw [hPull, hPull]
    exact hStd_intra ix iy iw1 iw2
      (fun e => hxy (congrArg g_t e)) (fun e => hxw1 (congrArg g_t e))
      (fun e => hxw2 (congrArg g_t e)) (fun e => hyw1 (congrArg g_t e))
      (fun e => hyw2 (congrArg g_t e)) (fun e => hw12 (congrArg g_t e))

  let sgn : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → Fin K.n → Fin K.n → Fin K.n → ℤ :=
    fun t x y w =>
      if zhTetHasOrientedFace t x y w then 1
      else if zhTetHasOrientedFace t y x w then -1
      else 0

  have hSgn_zero : ∀ t ∈ K.tets, ∀ x y w : Fin K.n,
      w ∉ zhTetFinset t \ {x, y} → sgn t x y w = 0 := by
    intro t ht x y w hw_not
    dsimp [sgn]
    cases h1 : zhTetHasOrientedFace t x y w
    · cases h2 : zhTetHasOrientedFace t y x w
      · rfl
      · exfalso
        obtain ⟨_, _, hw_t, _, hxw, hyw⟩ := hFace_dist t ht y x w h2
        apply hw_not
        simp [Finset.mem_sdiff, hw_t, Ne.symm hxw, Ne.symm hyw]
    · exfalso
      obtain ⟨_, _, hw_t, _, hyw, hxw⟩ := hFace_dist t ht x y w h1
      apply hw_not
      simp [Finset.mem_sdiff, hw_t, Ne.symm hxw, Ne.symm hyw]

  have hSgn_swap : ∀ t ∈ K.tets, ∀ x y w : Fin K.n,
      sgn t y x w = - sgn t x y w := by
    intro t ht x y w
    dsimp [sgn]
    cases h1 : zhTetHasOrientedFace t x y w
    · cases h2 : zhTetHasOrientedFace t y x w <;> rfl
    · have h2 : zhTetHasOrientedFace t y x w = false := by
        obtain ⟨hx, hy, hw, hxy, hyw, hxw⟩ := hFace_dist t ht x y w h1
        rw [hFace_cyc t y x w]
        have hex := hFace_excl t ht x hx y hy w hw hxy hyw hxw
        rw [h1] at hex
        cases h_xwy : zhTetHasOrientedFace t x w y
        · rfl
        · simp [h_xwy] at hex
      rw [h2]
      rfl

  have hSgn_nz : ∀ t ∈ K.tets, ∀ x ∈ zhTetFinset t, ∀ y ∈ zhTetFinset t, ∀ w ∈ zhTetFinset t,
      x ≠ y → x ≠ w → y ≠ w →
      (sgn t x y w = 1 ∧ zhTetHasOrientedFace t x y w = true) ∨
      (sgn t x y w = -1 ∧ zhTetHasOrientedFace t y x w = true) := by
    intro t ht x hx y hy w hw hxy hxw hyw
    dsimp [sgn]
    cases h1 : zhTetHasOrientedFace t x y w
    · right
      have hex := hFace_excl t ht x hx y hy w hw hxy hyw hxw
      rw [h1] at hex
      have h2 : zhTetHasOrientedFace t y x w = true := by
        rw [hFace_cyc t y x w]
        cases h_xwy : zhTetHasOrientedFace t x w y
        · simp [h_xwy] at hex
        · rfl
      rw [h2]
      exact ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

  have hSgn_row_sum : ∀ t ∈ K.tets, ∀ x ∈ zhTetFinset t, ∀ y ∈ zhTetFinset t,
      x ≠ y → (∑ w : Fin K.n, sgn t x y w) = 0 := by
    intro t ht x hx y hy hxy
    have hSub : ({x, y} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hx
      · rw [Finset.mem_singleton.mp hu']; exact hy
    have hSumEq : (∑ w : Fin K.n, sgn t x y w) =
        ∑ w ∈ zhTetFinset t \ {x, y}, sgn t x y w :=
      (Finset.sum_subset (Finset.subset_univ _) (fun w _ hw => hSgn_zero t ht x y w hw)).symm
    rw [hSumEq]
    have hCardRest : (zhTetFinset t \ {x, y}).card = 2 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hSub
      rw [hTetCard4 t ht, Finset.card_pair hxy] at h1
      omega
    obtain ⟨w₁, w₂, hw12, hRestEq⟩ := Finset.card_eq_two.mp hCardRest
    have hw₁_s : w₁ ∈ zhTetFinset t \ {x, y} := by rw [hRestEq]; simp
    have hw₂_s : w₂ ∈ zhTetFinset t \ {x, y} := by rw [hRestEq]; simp
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw₁_s hw₂_s
    rw [hRestEq, Finset.sum_pair hw12]
    have hIntra := hFace_intra t ht x hx y hy w₁ hw₁_s.1 w₂ hw₂_s.1
      hxy (Ne.symm hw₁_s.2.1) (Ne.symm hw₂_s.2.1) (Ne.symm hw₁_s.2.2) (Ne.symm hw₂_s.2.2) hw12
    rcases hSgn_nz t ht x hx y hy w₁ hw₁_s.1 hxy (Ne.symm hw₁_s.2.1) (Ne.symm hw₁_s.2.2) with
      ⟨hs1, hf1⟩ | ⟨hs1, hf1⟩ <;>
    rcases hSgn_nz t ht x hx y hy w₂ hw₂_s.1 hxy (Ne.symm hw₂_s.2.1) (Ne.symm hw₂_s.2.2) with
      ⟨hs2, hf2⟩ | ⟨hs2, hf2⟩
    · rw [hf1, hf2] at hIntra; cases hIntra
    · omega
    · omega
    · have hf1' : zhTetHasOrientedFace t x y w₁ = false := by
        cases h_b : zhTetHasOrientedFace t x y w₁
        · rfl
        · have := hSgn_swap t ht x y w₁
          dsimp [sgn] at this
          rw [h_b, hf1] at this
          norm_num at this
      have hf2' : zhTetHasOrientedFace t x y w₂ = false := by
        cases h_b : zhTetHasOrientedFace t x y w₂
        · rfl
        · have := hSgn_swap t ht x y w₂
          dsimp [sgn] at this
          rw [h_b, hf2] at this
          norm_num at this
      rw [hf1', hf2'] at hIntra
      cases hIntra

  
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  have hvOf_mem : ∀ i : Fin C₁.card, vOf i ∈ C₁ := fun i => (C₁.equivFin.symm i).2
  have hvOf_inj : Function.Injective vOf :=
    Subtype.val_injective.comp C₁.equivFin.symm.injective
  have hvOf_eC : ∀ (x : Fin K.n) (hx : x ∈ C₁), vOf (C₁.equivFin ⟨x, hx⟩) = x :=
    fun x hx => congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨x, hx⟩)

  have hSubF₁_props : ∀ s : {f // f ∈ F₁},
      s.1 ∈ S_all ∧ s.1 ⊆ C₁ ∧ s.1.card = 3 := by
    intro s
    have hm := List.mem_filter.mp s.2
    exact ⟨hm.1, of_decide_eq_true hm.2, ((hS_all_iff s.1).mp hm.1).1.2⟩

  have hExOriData :
      ∃ (mkOriTri : {f // f ∈ F₁} → CombTri C₁.card)
        (tPos : {f // f ∈ F₁} → Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        (∀ s : {f // f ∈ F₁},
          tPos s ∈ K.tets ∧ s.1 ⊆ zhTetFinset (tPos s) ∧
            ∀ u ∈ zhTetFinset (tPos s) \ s.1, σ_side u = 1) ∧
        (∀ s : {f // f ∈ F₁},
          let τ := mkOriTri s
          ({vOf τ.1, vOf τ.2.1, vOf τ.2.2} : Finset (Fin K.n)) = s.1 ∧
          (τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) ∧
          zhTetHasOrientedFace (tPos s) (vOf τ.1) (vOf τ.2.1) (vOf τ.2.2) = true) := by
    have hPerS : ∀ s : {f // f ∈ F₁},
        ∃ (τ : CombTri C₁.card) (t_pos : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
          (t_pos ∈ K.tets ∧ s.1 ⊆ zhTetFinset t_pos ∧
            ∀ u ∈ zhTetFinset t_pos \ s.1, σ_side u = 1) ∧
          (({vOf τ.1, vOf τ.2.1, vOf τ.2.2} : Finset (Fin K.n)) = s.1 ∧
           (τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) ∧
           zhTetHasOrientedFace t_pos (vOf τ.1) (vOf τ.2.1) (vOf τ.2.2) = true) := by
      intro s
      obtain ⟨t_pos, ht_mem, hf_sub_t, hσ_t⟩ := (hTwoSides s.1 (hSubF₁_props s).1).2
      obtain ⟨a, b, c, hab, hac, hbc, hEq⟩ := Finset.card_eq_three.mp (hSubF₁_props s).2.2
      have haC : a ∈ C₁ := (hSubF₁_props s).2.1 (by rw [hEq]; simp)
      have hbC : b ∈ C₁ := (hSubF₁_props s).2.1 (by rw [hEq]; simp)
      have hcC : c ∈ C₁ := (hSubF₁_props s).2.1 (by rw [hEq]; simp)
      let ia := C₁.equivFin ⟨a, haC⟩
      let ib := C₁.equivFin ⟨b, hbC⟩
      let ic := C₁.equivFin ⟨c, hcC⟩
      have hva : vOf ia = a := hvOf_eC a haC
      have hvb : vOf ib = b := hvOf_eC b hbC
      have hvc : vOf ic = c := hvOf_eC c hcC
      have hiab : ia ≠ ib := fun e => hab (by rw [← hva, ← hvb, e])
      have hibc : ib ≠ ic := fun e => hbc (by rw [← hvb, ← hvc, e])
      have hiac : ia ≠ ic := fun e => hac (by rw [← hva, ← hvc, e])
      have ha_t : a ∈ zhTetFinset t_pos := hf_sub_t (by rw [hEq]; simp)
      have hb_t : b ∈ zhTetFinset t_pos := hf_sub_t (by rw [hEq]; simp)
      have hc_t : c ∈ zhTetFinset t_pos := hf_sub_t (by rw [hEq]; simp)
      cases h_ori : zhTetHasOrientedFace t_pos a b c
      · have hexcl := hFace_excl t_pos ht_mem a ha_t b hb_t c hc_t hab hbc hac
        rw [h_ori] at hexcl
        have hacb : zhTetHasOrientedFace t_pos a c b = true := by
          cases hb_acb : zhTetHasOrientedFace t_pos a c b
          · simp [hb_acb] at hexcl
          · rfl
        refine ⟨(ia, ic, ib), t_pos, ⟨ht_mem, hf_sub_t, hσ_t⟩, ?_, ⟨hiac, hibc.symm, hiab.symm⟩, ?_⟩
        · dsimp only; rw [hva, hvc, hvb, hEq]; ext x; simp; tauto
        · dsimp only; rw [hva, hvc, hvb]; exact hacb
      · refine ⟨(ia, ib, ic), t_pos, ⟨ht_mem, hf_sub_t, hσ_t⟩, ?_, ⟨hiab, hibc, hiac.symm⟩, ?_⟩
        · dsimp only; rw [hva, hvb, hvc, hEq]
        · dsimp only; rw [hva, hvb, hvc]; exact h_ori
    choose mkOriTri tPos hSpec using hPerS
    exact ⟨mkOriTri, tPos, fun s => (hSpec s).1, fun s => (hSpec s).2⟩

  obtain ⟨mkOriTri, tPos, htPos_spec, hMkOri_spec⟩ := hExOriData
  let tris_ori : List (CombTri C₁.card) := F₁.attach.map mkOriTri

  have hNodupMap : (tris_ori.map dTriFinset).Nodup := by
    have hMapEq : (tris_ori.map dTriFinset).map (Finset.image vOf) = F₁ := by
      dsimp [tris_ori]
      rw [List.map_map, List.map_map]
      have hFunEq : ((Finset.image vOf ∘ dTriFinset) ∘ mkOriTri) = Subtype.val := by
        funext s
        dsimp [Function.comp, dTriFinset]
        simpa [Finset.image_insert, Finset.image_singleton] using (hMkOri_spec s).1
      rw [hFunEq]
      exact List.attach_map_subtype_val F₁
    exact List.Nodup.of_map (Finset.image vOf) (hMapEq ▸ hClosedF₁.2.1)

  have hDist : ∀ τ ∈ tris_ori, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨s, _, rfl⟩
    exact (hMkOri_spec s).2.1

  have hBij : ∀ f : Finset (Fin K.n),
      f ∈ F₁ ↔ ∃ τ ∈ tris_ori, f = {vOf τ.1, vOf τ.2.1, vOf τ.2.2} := by
    intro f
    constructor
    · intro hf
      refine ⟨mkOriTri ⟨f, hf⟩, List.mem_map_of_mem (List.mem_attach F₁ ⟨f, hf⟩), ?_⟩
      exact ((hMkOri_spec ⟨f, hf⟩).1).symm
    · rintro ⟨τ, hτ, rfl⟩
      rcases List.mem_map.mp hτ with ⟨s, _, rfl⟩
      rw [(hMkOri_spec s).1]
      exact s.2

  have hPosTet : ∀ τ ∈ tris_ori,
      ∃ t_pos ∈ K.tets,
        ({vOf τ.1, vOf τ.2.1, vOf τ.2.2} : Finset (Fin K.n)) ⊆ zhTetFinset t_pos ∧
        (∀ u ∈ zhTetFinset t_pos \ {vOf τ.1, vOf τ.2.1, vOf τ.2.2}, σ_side u = 1) ∧
        zhTetHasOrientedFace t_pos (vOf τ.1) (vOf τ.2.1) (vOf τ.2.2) = true := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨s, _, rfl⟩
    obtain ⟨hSet, _, hFace⟩ := hMkOri_spec s
    obtain ⟨ht_mem, hSub, hSig⟩ := htPos_spec s
    exact ⟨tPos s, ht_mem, hSet ▸ hSub, hSet ▸ hSig, hFace⟩

  let dirEdgesOf : CombTri C₁.card → List (Fin C₁.card × Fin C₁.card) :=
    fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]

  have hEmit_iff : ∀ (s : {f // f ∈ F₁}) (p q : Fin C₁.card),
      (p, q) ∈ dirEdgesOf (mkOriTri s) ↔
        (p ≠ q ∧ vOf p ∈ s.1 ∧ vOf q ∈ s.1 ∧
          ∀ z ∈ s.1 \ {vOf p, vOf q}, sgn (tPos s) (vOf p) (vOf q) z = 1) := by
    intro s p q
    obtain ⟨hSet, ⟨hd12, hd23, hd31⟩, hFace⟩ := hMkOri_spec s
    obtain ⟨ht_mem, _, _⟩ := htPos_spec s
    set τ := mkOriTri s
    constructor
    · intro hmem
      simp only [dirEdgesOf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨hd12, by rw [← hSet]; simp, by rw [← hSet]; simp, fun z hz => ?_⟩
        rw [← hSet] at hz
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        rcases hz with ⟨rfl | rfl | rfl, hne1, hne2⟩
        · exact absurd rfl hne1
        · exact absurd rfl hne2
        · dsimp [sgn]; rw [hFace]; rfl
      · refine ⟨hd23, by rw [← hSet]; simp, by rw [← hSet]; simp, fun z hz => ?_⟩
        rw [← hSet] at hz
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        rcases hz with ⟨rfl | rfl | rfl, hne1, hne2⟩
        · dsimp [sgn]; rw [← hFace_cyc (tPos s) (vOf τ.1), hFace]; rfl
        · exact absurd rfl hne1
        · exact absurd rfl hne2
      · refine ⟨hd31, by rw [← hSet]; simp, by rw [← hSet]; simp, fun z hz => ?_⟩
        rw [← hSet] at hz
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        rcases hz with ⟨rfl | rfl | rfl, hne1, hne2⟩
        · exact absurd rfl hne2
        · dsimp [sgn]
          have hcyc : zhTetHasOrientedFace (tPos s) (vOf τ.2.2) (vOf τ.1) (vOf τ.2.1) = true := by
            rw [← hFace_cyc (tPos s) (vOf τ.2.1), ← hFace_cyc (tPos s) (vOf τ.1)]
            exact hFace
          rw [hcyc]; rfl
        · exact absurd rfl hne1
    · rintro ⟨hpq, hp_s, hq_s, hSgn1⟩
      rw [← hSet] at hp_s hq_s
      simp only [Finset.mem_insert, Finset.mem_singleton, hvOf_inj.eq_iff] at hp_s hq_s
      have hne12 : vOf τ.1 ≠ vOf τ.2.1 := fun e => hd12 (hvOf_inj e)
      have hne23 : vOf τ.2.1 ≠ vOf τ.2.2 := fun e => hd23 (hvOf_inj e)
      have hne31 : vOf τ.2.2 ≠ vOf τ.1 := fun e => hd31 (hvOf_inj e)
      simp only [dirEdgesOf, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rcases hp_s with rfl | rfl | rfl <;> rcases hq_s with rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact Or.inl ⟨rfl, rfl⟩
      · exfalso
        have hz : vOf τ.2.1 ∈ s.1 \ {vOf τ.1, vOf τ.2.2} := by
          rw [← hSet]; simp [hne12.symm, hne23]
        have hs_pos := hSgn1 (vOf τ.2.1) hz
        have hcyc : zhTetHasOrientedFace (tPos s) (vOf τ.2.2) (vOf τ.1) (vOf τ.2.1) = true := by
          rw [← hFace_cyc (tPos s) (vOf τ.2.1), ← hFace_cyc (tPos s) (vOf τ.1)]; exact hFace
        have hs_opp : sgn (tPos s) (vOf τ.2.2) (vOf τ.1) (vOf τ.2.1) = 1 := by
          dsimp [sgn]; rw [hcyc]; rfl
        rw [hSgn_swap (tPos s) ht_mem] at hs_pos
        omega
      · exfalso
        have hz : vOf τ.2.2 ∈ s.1 \ {vOf τ.2.1, vOf τ.1} := by
          rw [← hSet]; simp [hne23.symm, hne31]
        have hs_pos := hSgn1 (vOf τ.2.2) hz
        have hs_opp : sgn (tPos s) (vOf τ.1) (vOf τ.2.1) (vOf τ.2.2) = 1 := by
          dsimp [sgn]; rw [hFace]; rfl
        rw [hSgn_swap (tPos s) ht_mem] at hs_pos
        omega
      · exact absurd rfl hpq
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exfalso
        have hz : vOf τ.1 ∈ s.1 \ {vOf τ.2.2, vOf τ.2.1} := by
          rw [← hSet]; simp [hne31.symm, hne12]
        have hs_pos := hSgn1 (vOf τ.1) hz
        have hcyc : zhTetHasOrientedFace (tPos s) (vOf τ.2.1) (vOf τ.2.2) (vOf τ.1) = true := by
          rw [← hFace_cyc (tPos s) (vOf τ.1)]; exact hFace
        have hs_opp : sgn (tPos s) (vOf τ.2.1) (vOf τ.2.2) (vOf τ.1) = 1 := by
          dsimp [sgn]; rw [hcyc]; rfl
        rw [hSgn_swap (tPos s) ht_mem] at hs_pos
        omega
      · exact absurd rfl hpq

  
  have hEdgeCancel : ∀ (x y : Fin K.n), x ≠ y →
      ({x, y} : Finset (Fin K.n)) ∈ surf2Edges K.n F₁ →
      ∃ (f₁ f₂ : Finset (Fin K.n)) (hf₁ : f₁ ∈ F₁) (hf₂ : f₂ ∈ F₁) (z₁ z₂ : Fin K.n),
        f₁ ≠ f₂ ∧ z₁ ≠ z₂ ∧
        f₁ \ {x, y} = {z₁} ∧ f₂ \ {x, y} = {z₂} ∧
        (∀ f ∈ F₁, ({x, y} : Finset (Fin K.n)) ⊆ f ↔ f = f₁ ∨ f = f₂) ∧
        sgn (tPos ⟨f₁, hf₁⟩) x y z₁ + sgn (tPos ⟨f₂, hf₂⟩) x y z₂ = 0 := by
    intro x y hxy he_mem
    let e : Finset (Fin K.n) := {x, y}
    have he_card : e.card = 2 := Finset.card_pair hxy
    have hLen2 : (F₁.filter (fun f => decide (e ⊆ f))).length = 2 :=
      hClosedF₁.2.2.2.1 e he_mem
    have hNdFlt : (F₁.filter (fun f => decide (e ⊆ f))).Nodup :=
      hClosedF₁.2.1.filter _
    rcases hFlt : F₁.filter (fun f => decide (e ⊆ f)) with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, rest⟩⟩⟩
    · rw [hFlt] at hLen2; cases hLen2
    · rw [hFlt] at hLen2; cases hLen2
    swap
    · rw [hFlt] at hLen2; simp at hLen2
    · rw [hFlt] at hNdFlt
      have hf12_ne : f₁ ≠ f₂ := by
        intro hEq; subst hEq; simp at hNdFlt
      have hf₁_in_flt : f₁ ∈ F₁.filter (fun f => decide (e ⊆ f)) := by rw [hFlt]; simp
      have hf₂_in_flt : f₂ ∈ F₁.filter (fun f => decide (e ⊆ f)) := by rw [hFlt]; simp
      have hf₁ : f₁ ∈ F₁ := (List.mem_filter.mp hf₁_in_flt).1
      have hf₂ : f₂ ∈ F₁ := (List.mem_filter.mp hf₂_in_flt).1
      have he_f₁ : e ⊆ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁_in_flt).2
      have he_f₂ : e ⊆ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂_in_flt).2
      have hTwoTris : ∀ f ∈ F₁, e ⊆ f ↔ f = f₁ ∨ f = f₂ := by
        intro f hf
        have : f ∈ F₁.filter (fun g => decide (e ⊆ g)) ↔ f = f₁ ∨ f = f₂ := by
          rw [hFlt]; simp
        rw [List.mem_filter, decide_eq_true_eq] at this
        exact ⟨fun hef => this.mp ⟨hf, hef⟩, fun hor => (this.mpr hor).2⟩
      have hxC : x ∈ C₁ := (hSubF₁_props ⟨f₁, hf₁⟩).2.1 (he_f₁ (by simp [e]))
      have hyC : y ∈ C₁ := (hSubF₁_props ⟨f₁, hf₁⟩).2.1 (he_f₁ (by simp [e]))
      have hxX : x ∈ X₀ := hC₁_sub hxC
      have hyX : y ∈ X₀ := hC₁_sub hyC
      have hCardZ1 : (f₁ \ e).card = 1 := by
        have h1 := Finset.card_sdiff_add_card_eq_card he_f₁
        rw [(hSubF₁_props ⟨f₁, hf₁⟩).2.2, he_card] at h1; omega
      have hCardZ2 : (f₂ \ e).card = 1 := by
        have h2 := Finset.card_sdiff_add_card_eq_card he_f₂
        rw [(hSubF₁_props ⟨f₂, hf₂⟩).2.2, he_card] at h2; omega
      obtain ⟨z₁, hz₁_eq⟩ := Finset.card_eq_one.mp hCardZ1
      obtain ⟨z₂, hz₂_eq⟩ := Finset.card_eq_one.mp hCardZ2
      have hf₁_decomp : f₁ = insert z₁ e := by
        ext u
        by_cases hue : u ∈ e
        · simp [hue, he_f₁ hue]
        · have : u ∈ f₁ ↔ u ∈ f₁ \ e := by simp [hue]
          rw [this, hz₁_eq]; simp [hue]
      have hf₂_decomp : f₂ = insert z₂ e := by
        ext u
        by_cases hue : u ∈ e
        · simp [hue, he_f₂ hue]
        · have : u ∈ f₂ ↔ u ∈ f₂ \ e := by simp [hue]
          rw [this, hz₂_eq]; simp [hue]
      have hz12_ne : z₁ ≠ z₂ := by
        intro hEq; apply hf12_ne; rw [hf₁_decomp, hf₂_decomp, hEq]
      let T_plus : Finset (Fin K.n × Fin K.n × Fin K.n × Fin K.n) :=
        K.tets.toFinset.filter (fun t => e ⊆ zhTetFinset t ∧ ∃ u ∈ zhTetFinset t, σ_side u = 1)
      have hDoubleSum : (∑ w : Fin K.n, ∑ t ∈ T_plus, sgn t x y w) = 0 := by
        rw [← Finset.sum_comm]
        refine Finset.sum_eq_zero (fun t ht => ?_)
        have ht_mem : t ∈ K.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht).1
        have he_t : e ⊆ zhTetFinset t := (Finset.mem_filter.mp ht).2.1
        exact hSgn_row_sum t ht_mem x (he_t (by simp [e])) y (he_t (by simp [e])) hxy
      
      have hColZero : ∀ w : Fin K.n, w ∉ ({z₁, z₂} : Finset (Fin K.n)) →
          (∑ t ∈ T_plus, sgn t x y w) = 0 := by
        intro w hw_not_z
        by_cases hwe : w ∈ e
        · refine Finset.sum_eq_zero (fun t ht => ?_)
          have ht_mem : t ∈ K.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht).1
          exact hSgn_zero t ht_mem x y w (fun hw_s => (Finset.mem_sdiff.mp hw_s).2 hwe)
        · by_cases hex_t : ∃ t₀ ∈ T_plus, w ∈ zhTetFinset t₀
          · obtain ⟨t₁, ht₁_Tp, hw_t₁⟩ := hex_t
            have ht₁_mem : t₁ ∈ K.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht₁_Tp).1
            obtain ⟨he_t₁, u_pos, hu_pos_t₁, hσ_upos⟩ := (Finset.mem_filter.mp ht₁_Tp).2
            have ht₁_meetX : (zhTetFinset t₁ ∩ X₀).Nonempty :=
              ⟨x, Finset.mem_inter.mpr ⟨he_t₁ (by simp [e]), hxX⟩⟩
            by_cases hwX : w ∈ X₀
            · 
              exfalso
              have ht₁_meetC : (zhTetFinset t₁ ∩ C₁).Nonempty :=
                ⟨x, Finset.mem_inter.mpr ⟨he_t₁ (by simp [e]), hxC⟩⟩
              have hwC : w ∈ C₁ := by
                have hMemInter : w ∈ zhTetFinset t₁ ∩ X₀ := Finset.mem_inter.mpr ⟨hw_t₁, hwX⟩
                rw [hIso t₁ ht₁_mem ht₁_meetC] at hMemInter
                exact (Finset.mem_inter.mp hMemInter).2
              let g : Finset (Fin K.n) := insert w e
              have hg_card : g.card = 3 := by
                rw [Finset.card_insert_of_notMem hwe, he_card]
              have hg_subC : g ⊆ C₁ := by
                intro v hv
                rcases Finset.mem_insert.mp hv with rfl | hve
                · exact hwC
                · exact (hSubF₁_props ⟨f₁, hf₁⟩).2.1 (he_f₁ hve)
              have hg_subT : g ⊆ zhTetFinset t₁ := by
                intro v hv
                rcases Finset.mem_insert.mp hv with rfl | hve
                · exact hw_t₁
                · exact he_t₁ hve
              have hg_F₁ : g ∈ F₁ := hTriFull g hg_card hg_subC ⟨t₁, ht₁_mem, hg_subT⟩
              have hg_sdiff : g \ e = {w} := Finset.insert_sdiff_cancel hwe
              rcases (hTwoTris g hg_F₁).mp (Finset.subset_insert w e) with hgf1 | hgf2
              · rw [hgf1, hz₁_eq] at hg_sdiff
                exact hw_not_z (by simp [Finset.singleton_inj.mp hg_sdiff.symm])
              · rw [hgf2, hz₂_eq] at hg_sdiff
                exact hw_not_z (by simp [Finset.singleton_inj.mp hg_sdiff.symm])
            · 
              have hσw_or := hSigmaUnit t₁ ht₁_mem ht₁_meetX w hw_t₁ hwX
              have hσw : σ_side w = 1 := by
                rcases hσw_or with hneg | hpos
                · exfalso
                  exact hNoSignMix t₁ ht₁_mem ht₁_meetX ⟨⟨w, hw_t₁, hneg⟩, ⟨u_pos, hu_pos_t₁, hσ_upos⟩⟩
                · exact hpos
              let g : Finset (Fin K.n) := insert w e
              have hg_card : g.card = 3 := by
                rw [Finset.card_insert_of_notMem hwe, he_card]
              have hg_subT₁ : g ⊆ zhTetFinset t₁ := by
                intro v hv
                rcases Finset.mem_insert.mp hv with rfl | hve
                · exact hw_t₁
                · exact he_t₁ hve
              have hNotBdry : ¬ K.isBdryFace g := by
                intro hBdry
                exact (hTetMeet t₁ ht₁_mem ht₁_meetX).2 x (he_t₁ (by simp [e])) g hBdry
                  (Finset.mem_insert_of_mem (by simp [e]))
              have hLenG : (K.tets.filter (fun t => decide (g ⊆ zhTetFinset t))).length = 2 := by
                rcases hFaceMult g hg_card ⟨t₁, ht₁_mem, hg_subT₁⟩ with h1 | h2
                · exact absurd ⟨hg_card, h1⟩ hNotBdry
                · exact h2
              have hNdG : (K.tets.filter (fun t => decide (g ⊆ zhTetFinset t))).Nodup :=
                hTetsNodup.filter _
              rcases hFltG : K.tets.filter (fun t => decide (g ⊆ zhTetFinset t)) with
                _ | ⟨ta, _ | ⟨tb, _ | ⟨tc, _⟩⟩⟩
              · rw [hFltG] at hLenG; cases hLenG
              · rw [hFltG] at hLenG; cases hLenG
              swap
              · rw [hFltG] at hLenG; simp at hLenG
              · rw [hFltG] at hNdG
                have htab_ne : ta ≠ tb := by intro hEq; subst hEq; simp at hNdG
                have hta_in : ta ∈ K.tets.filter (fun t => decide (g ⊆ zhTetFinset t)) := by
                  rw [hFltG]; simp
                have htb_in : tb ∈ K.tets.filter (fun t => decide (g ⊆ zhTetFinset t)) := by
                  rw [hFltG]; simp
                have hta_mem : ta ∈ K.tets := (List.mem_filter.mp hta_in).1
                have htb_mem : tb ∈ K.tets := (List.mem_filter.mp htb_in).1
                have hg_ta : g ⊆ zhTetFinset ta := of_decide_eq_true (List.mem_filter.mp hta_in).2
                have hg_tb : g ⊆ zhTetFinset tb := of_decide_eq_true (List.mem_filter.mp htb_in).2
                have hColSub : (∑ t ∈ T_plus, sgn t x y w) =
                    ∑ t ∈ T_plus.filter (fun t => w ∈ zhTetFinset t), sgn t x y w := by
                  refine (Finset.sum_subset (Finset.filter_subset _ _) (fun t ht hnot => ?_)).symm
                  rw [Finset.mem_filter, not_and] at hnot
                  have ht_m : t ∈ K.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht).1
                  exact hSgn_zero t ht_m x y w (fun hs => hnot ht (Finset.mem_sdiff.mp hs).1)
                have hFltEqPair : T_plus.filter (fun t => w ∈ zhTetFinset t) = {ta, tb} := by
                  ext t
                  simp only [Finset.mem_filter, T_plus, List.mem_toFinset, Finset.mem_insert,
                    Finset.mem_singleton]
                  constructor
                  · rintro ⟨⟨ht_m, he_t, _⟩, hw_t⟩
                    have hg_t : g ⊆ zhTetFinset t := by
                      intro v hv
                      rcases Finset.mem_insert.mp hv with rfl | hve
                      · exact hw_t
                      · exact he_t hve
                    have ht_flt : t ∈ K.tets.filter (fun s => decide (g ⊆ zhTetFinset s)) :=
                      List.mem_filter.mpr ⟨ht_m, decide_eq_true hg_t⟩
                    rw [hFltG] at ht_flt
                    simpa using ht_flt
                  · rintro (rfl | rfl)
                    · exact ⟨⟨hta_mem, Set.Subset.trans (Finset.subset_insert w e) hg_ta,
                        ⟨w, hg_ta (Finset.mem_insert_self w e), hσw⟩⟩,
                        hg_ta (Finset.mem_insert_self w e)⟩
                    · exact ⟨⟨htb_mem, Set.Subset.trans (Finset.subset_insert w e) hg_tb,
                        ⟨w, hg_tb (Finset.mem_insert_self w e), hσw⟩⟩,
                        hg_tb (Finset.mem_insert_self w e)⟩
                rw [hColSub, hFltEqPair, Finset.sum_pair htab_ne]
                have hxw_ne : x ≠ w := fun hEq => hwe (hEq ▸ by simp [e])
                have hyw_ne : y ≠ w := fun hEq => hwe (hEq ▸ by simp [e])
                rcases hSgn_nz ta hta_mem x (hg_ta (by simp [g, e])) y (hg_ta (by simp [g, e]))
                    w (hg_ta (by simp [g])) hxy hxw_ne hyw_ne with ⟨hsa, hfa⟩ | ⟨hsa, hfa⟩ <;>
                rcases hSgn_nz tb htb_mem x (hg_tb (by simp [g, e])) y (hg_tb (by simp [g, e]))
                    w (hg_tb (by simp [g])) hxy hxw_ne hyw_ne with ⟨hsb, hfb⟩ | ⟨hsb, hfb⟩
                · exact False.elim (hNoSameOriFace ta hta_mem tb htb_mem htab_ne x y w ⟨hfa, hfb⟩)
                · omega
                · omega
                · exact False.elim (hNoSameOriFace ta hta_mem tb htb_mem htab_ne y x w ⟨hfa, hfb⟩)
          · refine Finset.sum_eq_zero (fun t ht => ?_)
            have ht_mem : t ∈ K.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht).1
            exact hSgn_zero t ht_mem x y w (fun hs => hex_t ⟨t, ht, (Finset.mem_sdiff.mp hs).1⟩)
      
      have hColSurf : ∀ (f_r : Finset (Fin K.n)) (hf_r : f_r ∈ F₁) (z_r : Fin K.n),
          e ⊆ f_r → f_r \ e = {z_r} →
          (∑ t ∈ T_plus, sgn t x y z_r) = sgn (tPos ⟨f_r, hf_r⟩) x y z_r := by
        intro f_r hf_r z_r he_fr hzr_eq
        have hfr_decomp : f_r = insert z_r e := by
          ext u
          by_cases hue : u ∈ e
          · simp [hue, he_fr hue]
          · have : u ∈ f_r ↔ u ∈ f_r \ e := by simp [hue]
            rw [this, hzr_eq]; simp [hue]
        obtain ⟨htp_mem, hfr_tp, hσ_tp⟩ := htPos_spec ⟨f_r, hf_r⟩
        dsimp only at hfr_tp hσ_tp
        obtain ⟨t_neg, htn_mem, hfr_tn, hσ_tn⟩ := (hTwoSides f_r (hSubF₁_props ⟨f_r, hf_r⟩).1).1
        have hCardTpRest : (zhTetFinset (tPos ⟨f_r, hf_r⟩) \ f_r).card = 1 := by
          have h1 := Finset.card_sdiff_add_card_eq_card hfr_tp
          rw [hTetCard4 _ htp_mem, (hSubF₁_props ⟨f_r, hf_r⟩).2.2] at h1; omega
        obtain ⟨u_p, hup_mem⟩ := Finset.card_pos.mp (by omega : 0 < (zhTetFinset (tPos ⟨f_r, hf_r⟩) \ f_r).card)
        have hCardTnRest : (zhTetFinset t_neg \ f_r).card = 1 := by
          have h1 := Finset.card_sdiff_add_card_eq_card hfr_tn
          rw [hTetCard4 _ htn_mem, (hSubF₁_props ⟨f_r, hf_r⟩).2.2] at h1; omega
        obtain ⟨u_n, hun_mem⟩ := Finset.card_pos.mp (by omega : 0 < (zhTetFinset t_neg \ f_r).card)
        have htn_meetX : (zhTetFinset t_neg ∩ X₀).Nonempty :=
          ⟨x, Finset.mem_inter.mpr ⟨hfr_tn (he_fr (by simp [e])), hxX⟩⟩
        have htn_not_Tp : t_neg ∉ T_plus := by
          intro hIn
          obtain ⟨_, w_p, hwp_tn, hσ_wp⟩ := (Finset.mem_filter.mp hIn).2
          exact hNoSignMix t_neg htn_mem htn_meetX
            ⟨⟨u_n, (Finset.mem_sdiff.mp hun_mem).1, hσ_tn u_n hun_mem⟩, ⟨w_p, hwp_tn, hσ_wp⟩⟩
        have htp_in_Tp : tPos ⟨f_r, hf_r⟩ ∈ T_plus := by
          simp only [T_plus, Finset.mem_filter, List.mem_toFinset]
          exact ⟨htp_mem, Set.Subset.trans he_fr hfr_tp,
            ⟨u_p, (Finset.mem_sdiff.mp hup_mem).1, hσ_tp u_p hup_mem⟩⟩
        have htp_ne_tn : tPos ⟨f_r, hf_r⟩ ≠ t_neg := fun hEq => htn_not_Tp (hEq ▸ htp_in_Tp)
        let All_fr := K.tets.toFinset.filter (fun t => f_r ⊆ zhTetFinset t)
        have hAllCardLe : All_fr.card ≤ 2 := by
          have hEqToF : (K.tets.filter (fun t => decide (f_r ⊆ zhTetFinset t))).toFinset = All_fr := by
            ext t; simp [All_fr]
          rw [← hEqToF, List.toFinset_card_of_nodup (hTetsNodup.filter _)]
          rcases hFaceMult f_r (hSubF₁_props ⟨f_r, hf_r⟩).2.2 ⟨t_neg, htn_mem, hfr_tn⟩ with h1 | h2 <;> omega
        have hPairSubAll : ({tPos ⟨f_r, hf_r⟩, t_neg} : Finset _) ⊆ All_fr := by
          intro t ht
          simp only [All_fr, Finset.mem_filter, List.mem_toFinset]
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact ⟨htp_mem, hfr_tp⟩
          · rw [Finset.mem_singleton.mp ht']; exact ⟨htn_mem, hfr_tn⟩
        have hAllEq : All_fr = {tPos ⟨f_r, hf_r⟩, t_neg} :=
          (Finset.eq_of_subset_of_card_le hPairSubAll
            (by rw [Finset.card_pair htp_ne_tn]; exact hAllCardLe)).symm
        have hColSub : (∑ t ∈ T_plus, sgn t x y z_r) =
            ∑ t ∈ T_plus.filter (fun t => z_r ∈ zhTetFinset t), sgn t x y z_r := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) (fun t ht hnot => ?_)).symm
          rw [Finset.mem_filter, not_and] at hnot
          have ht_m : t ∈ K.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht).1
          exact hSgn_zero t ht_m x y z_r (fun hs => hnot ht (Finset.mem_sdiff.mp hs).1)
        have hFltSingle : T_plus.filter (fun t => z_r ∈ zhTetFinset t) = {tPos ⟨f_r, hf_r⟩} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨ht_Tp, hzr_t⟩
            have ht_m : t ∈ K.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht_Tp).1
            have he_t : e ⊆ zhTetFinset t := (Finset.mem_filter.mp ht_Tp).2.1
            have hfr_t : f_r ⊆ zhTetFinset t := by
              rw [hfr_decomp]
              intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hve
              · exact hzr_t
              · exact he_t hve
            have ht_all : t ∈ All_fr := by
              simp only [All_fr, Finset.mem_filter, List.mem_toFinset]
              exact ⟨ht_m, hfr_t⟩
            rw [hAllEq] at ht_all
            rcases Finset.mem_insert.mp ht_all with rfl | ht_neg
            · rfl
            · rw [Finset.mem_singleton.mp ht_neg] at ht_Tp
              exact absurd ht_Tp htn_not_Tp
          · rintro rfl
            exact ⟨htp_in_Tp, hfr_tp (by rw [hfr_decomp]; simp)⟩
        rw [hColSub, hFltSingle, Finset.sum_singleton]
      have hSumTwo : (∑ w : Fin K.n, ∑ t ∈ T_plus, sgn t x y w) =
          (∑ t ∈ T_plus, sgn t x y z₁) + (∑ t ∈ T_plus, sgn t x y z₂) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({z₁, z₂} : Finset (Fin K.n)))
          (fun w _ hw => hColZero w hw), Finset.sum_pair hz12_ne]
      rw [hSumTwo, hColSurf f₁ hf₁ z₁ he_f₁ hz₁_eq, hColSurf f₂ hf₂ z₂ he_f₂ hz₂_eq] at hDoubleSum
      exact ⟨f₁, f₂, hf₁, hf₂, z₁, z₂, hf12_ne, hz12_ne, hz₁_eq, hz₂_eq, hTwoTris, hDoubleSum⟩

  have hDirSymm : ∀ d ∈ combDirEdges tris_ori, (d.2, d.1) ∈ combDirEdges tris_ori := by
    rintro ⟨p, q⟩ hpq_mem
    unfold combDirEdges at hpq_mem ⊢
    rcases List.mem_flatMap.mp hpq_mem with ⟨τ, hτ, hpq_τ⟩
    rcases List.mem_map.mp hτ with ⟨s, _, rfl⟩
    obtain ⟨hpq_ne, hp_s, hq_s, hSgn_s⟩ := (hEmit_iff s p q).mp hpq_τ
    let x := vOf p
    let y := vOf q
    have hxy : x ≠ y := fun e => hpq_ne (hvOf_inj e)
    have he_surf : ({x, y} : Finset (Fin K.n)) ∈ surf2Edges K.n F₁ := by
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Finset.card_pair hxy, s.1, s.2, fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hp_s
      · rw [Finset.mem_singleton.mp hu']; exact hq_s
    obtain ⟨f₁, f₂, hf₁, hf₂, z₁, z₂, _, _, hz₁_eq, hz₂_eq, hTwoTris, hCancel⟩ :=
      hEdgeCancel x y hxy he_surf
    have he_sub_s : ({x, y} : Finset (Fin K.n)) ⊆ s.1 := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hp_s
      · rw [Finset.mem_singleton.mp hu']; exact hq_s
    have hPairComm : ({y, x} : Finset (Fin K.n)) = {x, y} := by ext u; simp [or_comm]
    rcases (hTwoTris s.1 s.2).mp he_sub_s with hs1 | hs2
    · have hs_eq : s = ⟨f₁, hf₁⟩ := Subtype.ext hs1
      have hs1_val : sgn (tPos ⟨f₁, hf₁⟩) x y z₁ = 1 := by
        rw [← hs_eq]
        refine hSgn_s z₁ ?_
        rw [hs1, hz₁_eq]; simp
      have hs2_val : sgn (tPos ⟨f₂, hf₂⟩) x y z₂ = -1 := by omega
      have hs2_rev : sgn (tPos ⟨f₂, hf₂⟩) y x z₂ = 1 := by
        rw [hSgn_swap (tPos ⟨f₂, hf₂⟩) (htPos_spec ⟨f₂, hf₂⟩).1]; omega
      have hqp_emit : (q, p) ∈ dirEdgesOf (mkOriTri ⟨f₂, hf₂⟩) := by
        have hef₂ : ({x, y} : Finset (Fin K.n)) ⊆ f₂ := (hTwoTris f₂ hf₂).mpr (Or.inr rfl)
        refine (hEmit_iff ⟨f₂, hf₂⟩ q p).mpr
          ⟨hpq_ne.symm, hef₂ (by simp [x, y]), hef₂ (by simp [x, y]), fun z hz => ?_⟩
        rw [hPairComm, hz₂_eq] at hz
        rw [Finset.mem_singleton.mp hz]
        exact hs2_rev
      exact List.mem_flatMap.mpr
        ⟨mkOriTri ⟨f₂, hf₂⟩, List.mem_map_of_mem (List.mem_attach F₁ ⟨f₂, hf₂⟩), hqp_emit⟩
    · have hs_eq : s = ⟨f₂, hf₂⟩ := Subtype.ext hs2
      have hs2_val : sgn (tPos ⟨f₂, hf₂⟩) x y z₂ = 1 := by
        rw [← hs_eq]
        refine hSgn_s z₂ ?_
        rw [hs2, hz₂_eq]; simp
      have hs1_val : sgn (tPos ⟨f₁, hf₁⟩) x y z₁ = -1 := by omega
      have hs1_rev : sgn (tPos ⟨f₁, hf₁⟩) y x z₁ = 1 := by
        rw [hSgn_swap (tPos ⟨f₁, hf₁⟩) (htPos_spec ⟨f₁, hf₁⟩).1]; omega
      have hqp_emit : (q, p) ∈ dirEdgesOf (mkOriTri ⟨f₁, hf₁⟩) := by
        have hef₁ : ({x, y} : Finset (Fin K.n)) ⊆ f₁ := (hTwoTris f₁ hf₁).mpr (Or.inl rfl)
        refine (hEmit_iff ⟨f₁, hf₁⟩ q p).mpr
          ⟨hpq_ne.symm, hef₁ (by simp [x, y]), hef₁ (by simp [x, y]), fun z hz => ?_⟩
        rw [hPairComm, hz₁_eq] at hz
        rw [Finset.mem_singleton.mp hz]
        exact hs1_rev
      exact List.mem_flatMap.mpr
        ⟨mkOriTri ⟨f₁, hf₁⟩, List.mem_map_of_mem (List.mem_attach F₁ ⟨f₁, hf₁⟩), hqp_emit⟩

  have hDirNodup : (combDirEdges tris_ori).Nodup := by
    have hFlatEq : combDirEdges tris_ori =
        F₁.attach.flatMap (fun s => dirEdgesOf (mkOriTri s)) := by
      unfold combDirEdges
      dsimp [tris_ori, dirEdgesOf]
      rw [List.flatMap_map]
    rw [hFlatEq, List.nodup_flatMap]
    refine ⟨fun s _ => ?_, ?_⟩
    · obtain ⟨hd12, hd23, hd31⟩ := (hMkOri_spec s).2.1
      dsimp [dirEdgesOf]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨fun ⟨h1, _⟩ => hd12 h1, fun ⟨h1, _⟩ => hd31 h1.symm⟩, fun ⟨h1, _⟩ => hd23 h1⟩
    · have hAttNd : F₁.attach.Nodup := List.nodup_attach.mpr hClosedF₁.2.1
      refine hPairwiseOfNodup F₁.attach _ hAttNd (fun sa hsa sb hsb hs_ne => ?_)
      intro d hd_a hd_b
      rcases d with ⟨p, q⟩
      obtain ⟨hpq_ne, hp_a, hq_a, hSgn_a⟩ := (hEmit_iff sa p q).mp hd_a
      obtain ⟨_, hp_b, hq_b, hSgn_b⟩ := (hEmit_iff sb p q).mp hd_b
      let x := vOf p
      let y := vOf q
      have hxy : x ≠ y := fun e => hpq_ne (hvOf_inj e)
      have he_surf : ({x, y} : Finset (Fin K.n)) ∈ surf2Edges K.n F₁ := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.card_pair hxy, sa.1, sa.2, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hp_a
        · rw [Finset.mem_singleton.mp hu']; exact hq_a
      obtain ⟨f₁, f₂, hf₁, hf₂, z₁, z₂, _, _, hz₁_eq, hz₂_eq, hTwoTris, hCancel⟩ :=
        hEdgeCancel x y hxy he_surf
      have he_sub_a : ({x, y} : Finset (Fin K.n)) ⊆ sa.1 := by
        intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hp_a
        · rw [Finset.mem_singleton.mp hu']; exact hq_a
      have he_sub_b : ({x, y} : Finset (Fin K.n)) ⊆ sb.1 := by
        intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hp_b
        · rw [Finset.mem_singleton.mp hu']; exact hq_b
      rcases (hTwoTris sa.1 sa.2).mp he_sub_a with ha1 | ha2 <;>
      rcases (hTwoTris sb.1 sb.2).mp he_sub_b with hb1 | hb2
      · exact hs_ne (Subtype.ext (ha1.trans hb1.symm))
      · have hsa_eq : sa = ⟨f₁, hf₁⟩ := Subtype.ext ha1
        have hsb_eq : sb = ⟨f₂, hf₂⟩ := Subtype.ext hb2
        have h1 : sgn (tPos ⟨f₁, hf₁⟩) x y z₁ = 1 := by
          rw [← hsa_eq]; refine hSgn_a z₁ ?_; rw [ha1, hz₁_eq]; simp
        have h2 : sgn (tPos ⟨f₂, hf₂⟩) x y z₂ = 1 := by
          rw [← hsb_eq]; refine hSgn_b z₂ ?_; rw [hb2, hz₂_eq]; simp
        omega
      · have hsa_eq : sa = ⟨f₂, hf₂⟩ := Subtype.ext ha2
        have hsb_eq : sb = ⟨f₁, hf₁⟩ := Subtype.ext hb1
        have h2 : sgn (tPos ⟨f₂, hf₂⟩) x y z₂ = 1 := by
          rw [← hsa_eq]; refine hSgn_a z₂ ?_; rw [ha2, hz₂_eq]; simp
        have h1 : sgn (tPos ⟨f₁, hf₁⟩) x y z₁ = 1 := by
          rw [← hsb_eq]; refine hSgn_b z₁ ?_; rw [hb1, hz₁_eq]; simp
        omega
      · exact hs_ne (Subtype.ext (ha2.trans hb2.symm))

  
  
  
  have hOri : IsClosedOriSurf2 C₁.card tris_ori := by
    have hnV_pos : 0 < C₁.card := Finset.card_pos.mpr ⟨a₀, ha₀_C₁⟩
    have hTrisNe : tris_ori ≠ [] := by
      rcases hF : F₁ with _ | ⟨f₀, rest⟩
      · exact absurd hF hClosedF₁.1
      · intro hEmpty
        have hmem : mkOriTri ⟨f₀, by rw [hF]; simp⟩ ∈ tris_ori :=
          List.mem_map_of_mem (List.mem_attach F₁ _)
        rw [hEmpty] at hmem
        cases hmem
    have hTrisNd : tris_ori.Nodup := List.Nodup.of_map dTriFinset hNodupMap
    refine ⟨hnV_pos, hTrisNe, hTrisNd, hDist, hDirNodup, hDirSymm, ?_, ?_⟩
    · 
      intro v
      let nV := C₁.card
      let φ_v : CombTri nV → Option (Fin nV × Fin nV) := fun t =>
        if v = t.1 then some (t.2.1, t.2.2)
        else if v = t.2.1 then some (t.2.2, t.1)
        else if v = t.2.2 then some (t.1, t.2.1)
        else none
      let A : List (Fin nV × Fin nV) := combLinkArrows tris_ori v
      have hA_def : A = tris_ori.filterMap φ_v := rfl
      have hPhi_iff : ∀ t : CombTri nV,
          (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
          ∀ x y : Fin nV,
            φ_v t = some (x, y) ↔ (t = (v, x, y) ∨ t = (y, v, x) ∨ t = (x, y, v)) := by
        rintro ⟨a, b, c⟩ ⟨hab, hbc, hca⟩ x y
        dsimp [φ_v]
        constructor
        · split_ifs with h1 h2 h3
          · simp only [Option.some.injEq, Prod.mk.injEq]
            rintro ⟨rfl, rfl⟩; rw [← h1]; exact Or.inl ⟨rfl, rfl, rfl⟩
          · simp only [Option.some.injEq, Prod.mk.injEq]
            rintro ⟨rfl, rfl⟩; rw [← h2]; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
          · simp only [Option.some.injEq, Prod.mk.injEq]
            rintro ⟨rfl, rfl⟩; rw [← h3]; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
          · intro h; cases h
        · rintro (h | h | h)
          · rcases Prod.mk.inj h with ⟨ha, h'⟩
            rcases Prod.mk.inj h' with ⟨hb, hc⟩
            rw [ha, hb, hc]; simp
          · rcases Prod.mk.inj h with ⟨ha, h'⟩
            rcases Prod.mk.inj h' with ⟨hb, hc⟩
            have hvy : v ≠ y := by rw [← hb, ← ha]; exact hab.symm
            rw [ha, hb, hc]; simp [hvy]
          · rcases Prod.mk.inj h with ⟨ha, h'⟩
            rcases Prod.mk.inj h' with ⟨hb, hc⟩
            have hvx : v ≠ x := by rw [← hc, ← ha]; exact hca
            have hvy : v ≠ y := by rw [← hc, ← hb]; exact hbc.symm
            rw [ha, hb, hc]; simp [hvx, hvy]

      have hArrow_props : ∀ x y : Fin nV, (x, y) ∈ A →
          x ≠ y ∧ x ≠ v ∧ y ≠ v ∧
          (v, x) ∈ combDirEdges tris_ori ∧ (y, v) ∈ combDirEdges tris_ori ∧
          ∃ τ ∈ tris_ori, φ_v τ = some (x, y) ∧ dTriFinset τ = {v, x, y} := by
        intro x y hxyA
        rw [hA_def, List.mem_filterMap] at hxyA
        rcases hxyA with ⟨τ, hτ, hφ⟩
        have hhd := hDist τ hτ
        have hCases := (hPhi_iff τ hhd x y).mp hφ
        rcases hCases with rfl | rfl | rfl
        · refine ⟨hhd.2.1, hhd.1.symm, hhd.2.2, ?_, ?_, (v, x, y), hτ, hφ, rfl⟩
          · exact List.mem_flatMap.mpr ⟨(v, x, y), hτ, by simp⟩
          · exact List.mem_flatMap.mpr ⟨(v, x, y), hτ, by simp⟩
        · refine ⟨hhd.2.2, hhd.2.1.symm, hhd.1, ?_, ?_, (y, v, x), hτ, hφ, ?_⟩
          · exact List.mem_flatMap.mpr ⟨(y, v, x), hτ, by simp⟩
          · exact List.mem_flatMap.mpr ⟨(y, v, x), hτ, by simp⟩
          · ext u; simp [dTriFinset]; tauto
        · refine ⟨hhd.1, hhd.2.2.symm, hhd.2.1, ?_, ?_, (x, y, v), hτ, hφ, ?_⟩
          · exact List.mem_flatMap.mpr ⟨(x, y, v), hτ, by simp⟩
          · exact List.mem_flatMap.mpr ⟨(x, y, v), hτ, by simp⟩
          · ext u; simp [dTriFinset]; tauto

      have hFstSndNodup : ∀ L : List (CombTri nV),
          (∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
          (combDirEdges L).Nodup →
          ((combLinkArrows L v).map Prod.fst).Nodup ∧
          ((combLinkArrows L v).map Prod.snd).Nodup := by
        intro L hLDist hLDirNd
        induction L with
        | nil => simp [combLinkArrows]
        | cons t ts ih =>
          have hEdgesCons : combDirEdges (t :: ts) =
              [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] ++ combDirEdges ts := rfl
          rw [hEdgesCons, List.nodup_append] at hLDirNd
          obtain ⟨_, hts_nd, hDisj_t_ts⟩ := hLDirNd
          obtain ⟨ih1, ih2⟩ := ih (fun s hs => hLDist s (List.mem_cons_of_mem t hs)) hts_nd
          have ht_dist := hLDist t List.mem_cons_self
          have hConsArrow : combLinkArrows (t :: ts) v =
              match φ_v t with
              | none => combLinkArrows ts v
              | some p => p :: combLinkArrows ts v := by
            change List.filterMap φ_v (t :: ts) = _
            rw [List.filterMap_cons]
            cases φ_v t <;> rfl
          rw [hConsArrow]
          cases hφ : φ_v t with
          | none => exact ⟨ih1, ih2⟩
          | some p =>
            rcases p with ⟨x, y⟩
            have ht_cases := (hPhi_iff t ht_dist x y).mp hφ
            have hvx_t : (v, x) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] := by
              rcases ht_cases with rfl | rfl | rfl <;> simp
            have hyv_t : (y, v) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] := by
              rcases ht_cases with rfl | rfl | rfl <;> simp
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨⟨?_, ih1⟩, ⟨?_, ih2⟩⟩
            · intro hx_in
              rcases List.mem_map.mp hx_in with ⟨⟨x', y'⟩, hmem_ts, rfl⟩
              change (x', y') ∈ ts.filterMap φ_v at hmem_ts
              rcases List.mem_filterMap.mp hmem_ts with ⟨s, hs_ts, hφ_s⟩
              have hs_cases := (hPhi_iff s (hLDist s (List.mem_cons_of_mem t hs_ts)) x' y').mp hφ_s
              have hvx_ts : (v, x') ∈ combDirEdges ts := by
                refine List.mem_flatMap.mpr ⟨s, hs_ts, ?_⟩
                rcases hs_cases with rfl | rfl | rfl <;> simp
              exact hDisj_t_ts _ hvx_t _ hvx_ts rfl
            · intro hy_in
              rcases List.mem_map.mp hy_in with ⟨⟨x', y'⟩, hmem_ts, rfl⟩
              change (x', y') ∈ ts.filterMap φ_v at hmem_ts
              rcases List.mem_filterMap.mp hmem_ts with ⟨s, hs_ts, hφ_s⟩
              have hs_cases := (hPhi_iff s (hLDist s (List.mem_cons_of_mem t hs_ts)) x' y').mp hφ_s
              have hyv_ts : (y', v) ∈ combDirEdges ts := by
                refine List.mem_flatMap.mpr ⟨s, hs_ts, ?_⟩
                rcases hs_cases with rfl | rfl | rfl <;> simp
              exact hDisj_t_ts _ hyv_t _ hyv_ts rfl

      obtain ⟨hFstNd, hSndNd⟩ := hFstSndNodup tris_ori hDist hDirNodup
      have hANd : A.Nodup := List.Nodup.of_map Prod.fst hFstNd

      let V_lk : Finset (Fin nV) :=
        Finset.univ.filter (fun x => decide ((v, x) ∈ combDirEdges tris_ori))

      have hVlk_fst : ∀ x : Fin nV, x ∈ V_lk ↔ ∃ y : Fin nV, (x, y) ∈ A := by
        intro x
        simp only [V_lk, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        constructor
        · intro hvx
          unfold combDirEdges at hvx
          rcases List.mem_flatMap.mp hvx with ⟨τ, hτ, hvx_τ⟩
          have hhd := hDist τ hτ
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hvx_τ
          rcases τ with ⟨a, b, c⟩
          rcases hvx_τ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨c, ?_⟩
            rw [hA_def, List.mem_filterMap]
            exact ⟨(v, x, c), hτ, (hPhi_iff (v, x, c) hhd x c).mpr (Or.inl rfl)⟩
          · refine ⟨a, ?_⟩
            rw [hA_def, List.mem_filterMap]
            exact ⟨(a, v, x), hτ, (hPhi_iff (a, v, x) hhd x a).mpr (Or.inr (Or.inl rfl))⟩
          · refine ⟨b, ?_⟩
            rw [hA_def, List.mem_filterMap]
            exact ⟨(x, b, v), hτ, (hPhi_iff (x, b, v) hhd x b).mpr (Or.inr (Or.inr rfl))⟩
        · rintro ⟨y, hxy⟩
          exact (hArrow_props x y hxy).2.2.2.1

      have hSnd_in_Vlk : ∀ x y : Fin nV, (x, y) ∈ A → y ∈ V_lk := by
        intro x y hxy
        have hyv := (hArrow_props x y hxy).2.2.2.2.1
        have hvy := hDirSymm (y, v) hyv
        simp only [V_lk, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact hvy

      have hExPerm : ∃ σ_v : Equiv.Perm ↥V_lk,
          ∀ x y : Fin nV, (x, y) ∈ A ↔ ∃ hx : x ∈ V_lk, (σ_v ⟨x, hx⟩).1 = y := by
        choose nextRaw hNext_raw using fun u : ↥V_lk => (hVlk_fst u.1).mp u.2
        let nextFn : ↥V_lk → ↥V_lk :=
          fun u => ⟨nextRaw u, hSnd_in_Vlk u.1 (nextRaw u) (hNext_raw u)⟩
        have hNext_mem : ∀ u : ↥V_lk, (u.1, (nextFn u).1) ∈ A := hNext_raw
        have hNext_inj : Function.Injective nextFn := by
          intro u₁ u₂ hEq
          have hpEq : (u₁.1, (nextFn u₁).1) = (u₂.1, (nextFn u₂).1) :=
            hNodupMapInj A Prod.snd hSndNd _ (hNext_mem u₁) _ (hNext_mem u₂) (congrArg Subtype.val hEq)
          exact Subtype.ext (Prod.mk.inj hpEq).1
        let σ_v : Equiv.Perm ↥V_lk :=
          Equiv.ofBijective nextFn (Finite.injective_iff_bijective.mp hNext_inj)
        refine ⟨σ_v, fun x y => ?_⟩
        constructor
        · intro hxy
          have hx : x ∈ V_lk := (hVlk_fst x).mpr ⟨y, hxy⟩
          refine ⟨hx, ?_⟩
          have hpEq : (x, (nextFn ⟨x, hx⟩).1) = (x, y) :=
            hNodupMapInj A Prod.fst hFstNd _ (hNext_mem ⟨x, hx⟩) _ hxy rfl
          exact (Prod.mk.inj hpEq).2
        · rintro ⟨hx, rfl⟩
          exact hNext_mem ⟨x, hx⟩

      obtain ⟨σ_v, hA_iff_σ⟩ := hExPerm

      
      have hVlk_ne : V_lk.Nonempty := by
        have hv'_mem : vOf v ∈ surf2Verts K.n F₁ := hVertsF₁.symm ▸ hvOf_mem v
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv'_mem
        rcases hv'_mem with ⟨f, hf, hvf⟩
        obtain ⟨τ, hτ, rfl⟩ := (hBij f).mp hf
        simp only [Finset.mem_insert, Finset.mem_singleton, hvOf_inj.eq_iff] at hvf
        rcases hvf with rfl | rfl | rfl
        · refine ⟨τ.2.1, ?_⟩
          simp only [V_lk, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          exact List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
        · refine ⟨τ.2.2, ?_⟩
          simp only [V_lk, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          exact List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
        · refine ⟨τ.1, ?_⟩
          simp only [V_lk, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          exact List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩

      obtain ⟨u₀_raw, hu₀_mem⟩ := hVlk_ne
      let x₀ : ↥V_lk := ⟨u₀_raw, hu₀_mem⟩
      let d : ℕ := V_lk.card

      have hd_ge3 : 3 ≤ d := by
        let x₁ : ↥V_lk := σ_v x₀
        have hx01_A : (x₀.1, x₁.1) ∈ A := (hA_iff_σ x₀.1 x₁.1).mpr ⟨x₀.2, rfl⟩
        have hx01_ne_val : x₀.1 ≠ x₁.1 := (hArrow_props x₀.1 x₁.1 hx01_A).1
        have hx01_ne : x₀ ≠ x₁ := fun e => hx01_ne_val (congrArg Subtype.val e)
        have hd_ge2 : 2 ≤ d := by
          have hSub2 : ({x₀.1, x₁.1} : Finset (Fin nV)) ⊆ V_lk := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact x₀.2
            · rw [Finset.mem_singleton.mp hz']; exact x₁.2
          have := Finset.card_le_card hSub2
          rwa [Finset.card_pair hx01_ne_val] at this
        by_contra hlt3
        have hd_eq2 : V_lk.card = 2 := by dsimp [d] at hd_ge2 hlt3; omega
        have hUniv2 : ({x₀, x₁} : Finset ↥V_lk) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_univ, Fintype.card_coe, hd_eq2, Finset.card_pair hx01_ne])
        have hx1_next_mem : σ_v x₁ ∈ ({x₀, x₁} : Finset ↥V_lk) := by
          rw [hUniv2]; exact Finset.mem_univ _
        have hx10_A : (x₁.1, x₀.1) ∈ A := by
          rcases Finset.mem_insert.mp hx1_next_mem with h_eq0 | h_eq1
          · exact (hA_iff_σ x₁.1 x₀.1).mpr ⟨x₁.2, congrArg Subtype.val h_eq0⟩
          · exfalso
            have h_eq1' : σ_v x₁ = x₁ := Finset.mem_singleton.mp h_eq1
            have hx11_A : (x₁.1, x₁.1) ∈ A :=
              (hA_iff_σ x₁.1 x₁.1).mpr ⟨x₁.2, congrArg Subtype.val h_eq1'⟩
            exact (hArrow_props x₁.1 x₁.1 hx11_A).1 rfl
        obtain ⟨τ₁, hτ₁, hφ₁, hSet₁⟩ := (hArrow_props x₀.1 x₁.1 hx01_A).2.2.2.2.2
        obtain ⟨τ₂, hτ₂, hφ₂, hSet₂⟩ := (hArrow_props x₁.1 x₀.1 hx10_A).2.2.2.2.2
        have hSetEq : dTriFinset τ₁ = dTriFinset τ₂ := by
          rw [hSet₁, hSet₂]; ext z; simp; tauto
        have hτEq : τ₁ = τ₂ := hNodupMapInj tris_ori dTriFinset hNodupMap τ₁ hτ₁ τ₂ hτ₂ hSetEq
        rw [hτEq, hφ₂] at hφ₁
        exact hx01_ne_val (Prod.mk.inj (Option.some.inj hφ₁)).1.symm

      
      have hCancelIter : ∀ a b : ℕ, a < b → σ_v^[a] x₀ = σ_v^[b] x₀ → σ_v^[b - a] x₀ = x₀ := by
        intro a b hab hEq
        have hb_split : b = a + (b - a) := by omega
        rw [hb_split, Function.iterate_add_apply] at hEq
        exact (σ_v.injective.iterate a hEq).symm

      have hExPer : ∃ m : ℕ, 1 ≤ m ∧ σ_v^[m] x₀ = x₀ := by
        have hCardLt : Fintype.card ↥V_lk < Fintype.card (Fin (d + 1)) := by
          rw [Fintype.card_coe, Fintype.card_fin]; omega
        obtain ⟨i, j, hij, hIterEq⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (d + 1) => σ_v^[r.val] x₀) hCardLt
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · exact ⟨j.val - i.val, by omega, hCancelIter i.val j.val hlt hIterEq⟩
        · exact absurd (Fin.ext heq) hij
        · exact ⟨i.val - j.val, by omega, hCancelIter j.val i.val hgt hIterEq.symm⟩

      have hExMinPer : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ σ_v^[m₀] x₀ = x₀ ∧
          ∀ k : ℕ, k < m₀ → ¬ (1 ≤ k ∧ σ_v^[k] x₀ = x₀) :=
        ⟨Nat.find hExPer, (Nat.find_spec hExPer).1, (Nat.find_spec hExPer).2,
          fun _ hk => Nat.find_min hExPer hk⟩
      obtain ⟨m₀, hm₀_ge1, hm₀_per, hm₀_min⟩ := hExMinPer
      let S_orb : Set ↥V_lk := {z | ∃ r < m₀, σ_v^[r] x₀ = z}
      have hx₀_orb : x₀ ∈ S_orb := ⟨0, by omega, rfl⟩
      have hOrb_fwd : ∀ z ∈ S_orb, σ_v z ∈ S_orb := by
        rintro z ⟨r, hr_lt, rfl⟩
        by_cases hr1 : r + 1 < m₀
        · exact ⟨r + 1, hr1, Function.iterate_succ_apply' σ_v r x₀⟩
        · have hr_eq : r + 1 = m₀ := by omega
          refine ⟨0, by omega, ?_⟩
          calc x₀ = σ_v^[m₀] x₀ := hm₀_per.symm
            _ = σ_v^[r + 1] x₀ := by rw [← hr_eq]
            _ = σ_v (σ_v^[r] x₀) := Function.iterate_succ_apply' σ_v r x₀
      have hOrb_bwd : ∀ z ∈ S_orb, σ_v.symm z ∈ S_orb := by
        rintro z ⟨r, hr_lt, rfl⟩
        rcases r with _ | r'
        · refine ⟨m₀ - 1, by omega, ?_⟩
          have hm_split : m₀ = (m₀ - 1) + 1 := by omega
          have hstep : σ_v (σ_v^[m₀ - 1] x₀) = x₀ := by
            rw [← Function.iterate_succ_apply' σ_v (m₀ - 1) x₀, Nat.succ_eq_add_one,
              ← hm_split, hm₀_per]
          exact σ_v.injective (by rw [σ_v.apply_symm_apply]; exact hstep)
        · refine ⟨r', by omega, ?_⟩
          rw [Function.iterate_succ_apply' σ_v r' x₀, σ_v.symm_apply_apply]

      
      have hOrb_all : ∀ z : ↥V_lk, z ∈ S_orb := by
        let v' := vOf v
        have hv'_F₁ : v' ∈ surf2Verts K.n F₁ := hVertsF₁.symm ▸ hvOf_mem v
        have hLkConn := (hClosedF₁.2.2.2.2 v' hv'_F₁).1
        let lkEdges := (F₁.filter (fun f => decide (v' ∈ f))).map (fun f => f \ {v'})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        change IsSimpleGraphConn lkVerts lkEdges at hLkConn
        have hInLkVerts : ∀ u : ↥V_lk, vOf u.1 ∈ lkVerts := by
          intro u
          have hu_A : (u.1, (σ_v u).1) ∈ A := (hA_iff_σ u.1 (σ_v u).1).mpr ⟨u.2, rfl⟩
          obtain ⟨_, hu_ne_v, _, _, _, τ, hτ, _, hτSet⟩ := hArrow_props u.1 (σ_v u).1 hu_A
          let f := ({vOf τ.1, vOf τ.2.1, vOf τ.2.2} : Finset (Fin K.n))
          have hf_F₁ : f ∈ F₁ := (hBij f).mpr ⟨τ, hτ, rfl⟩
          have hf_eq : f = {v', vOf u.1, vOf (σ_v u).1} := by
            have h1 : Finset.image vOf (dTriFinset τ) = f := by
              dsimp [dTriFinset, f]
              simp [Finset.image_insert, Finset.image_singleton]
            rw [hτSet] at h1
            simpa [Finset.image_insert, Finset.image_singleton, v'] using h1.symm
          have hv'_f : v' ∈ f := by rw [hf_eq]; simp
          have hs_lk : f \ {v'} ∈ lkEdges :=
            List.mem_map_of_mem (List.mem_filter.mpr ⟨hf_F₁, decide_eq_true hv'_f⟩)
          have hu_in_s : vOf u.1 ∈ f \ {v'} := by
            have huv' : vOf u.1 ≠ v' := fun e => hu_ne_v (hvOf_inj e)
            rw [hf_eq]
            simp [huv']
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨f \ {v'}, hs_lk, hu_in_s⟩
        have hLkEdge_shape : ∀ s ∈ lkEdges,
            ∃ u : ↥V_lk, s = {vOf u.1, vOf (σ_v u).1} := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨f, hf_flt, rfl⟩
          obtain ⟨hf_F₁, hv'_dec⟩ := List.mem_filter.mp hf_flt
          have hv'_f : v' ∈ f := of_decide_eq_true hv'_dec
          obtain ⟨τ, hτ, rfl⟩ := (hBij f).mp hf_F₁
          have hv_in_τ : v ∈ dTriFinset τ := by
            dsimp [v'] at hv'_f
            simp only [Finset.mem_insert, Finset.mem_singleton, hvOf_inj.eq_iff] at hv'_f
            simpa [dTriFinset] using hv'_f
          have hhd := hDist τ hτ
          have hex_xy : ∃ x y : Fin nV, φ_v τ = some (x, y) := by
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in_τ
            rcases hv_in_τ with rfl | rfl | rfl
            · exact ⟨τ.2.1, τ.2.2, (hPhi_iff τ hhd τ.2.1 τ.2.2).mpr (Or.inl rfl)⟩
            · exact ⟨τ.2.2, τ.1, (hPhi_iff τ hhd τ.2.2 τ.1).mpr (Or.inr (Or.inl rfl))⟩
            · exact ⟨τ.1, τ.2.1, (hPhi_iff τ hhd τ.1 τ.2.1).mpr (Or.inr (Or.inr rfl))⟩
          obtain ⟨x, y, hφ_τ⟩ := hex_xy
          have hxy_A : (x, y) ∈ A := by
            rw [hA_def, List.mem_filterMap]
            exact ⟨τ, hτ, hφ_τ⟩
          obtain ⟨hx_lk, hσ_eq⟩ := (hA_iff_σ x y).mp hxy_A
          obtain ⟨_, hx_ne_v, hy_ne_v, _, _, _, _, _, _⟩ := hArrow_props x y hxy_A
          have hτ_cases := (hPhi_iff τ hhd x y).mp hφ_τ
          refine ⟨⟨x, hx_lk⟩, ?_⟩
          rw [hσ_eq]
          have hvx' : vOf x ≠ v' := fun e => hx_ne_v (hvOf_inj e)
          have hvy' : vOf y ≠ v' := fun e => hy_ne_v (hvOf_inj e)
          ext w'
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          rcases hτ_cases with rfl | rfl | rfl
          · change (w' = v' ∨ w' = vOf x ∨ w' = vOf y) ∧ w' ≠ v' ↔ w' = vOf x ∨ w' = vOf y
            constructor
            · rintro ⟨rfl | h, hne⟩; exact absurd rfl hne; exact h
            · rintro (rfl | rfl); exact ⟨Or.inr (Or.inl rfl), hvx'⟩; exact ⟨Or.inr (Or.inr rfl), hvy'⟩
          · change (w' = vOf y ∨ w' = v' ∨ w' = vOf x) ∧ w' ≠ v' ↔ w' = vOf x ∨ w' = vOf y
            constructor
            · rintro ⟨rfl | rfl | rfl, hne⟩
              · exact Or.inr rfl
              · exact absurd rfl hne
              · exact Or.inl rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr rfl), hvx'⟩
              · exact ⟨Or.inl rfl, hvy'⟩
          · change (w' = vOf x ∨ w' = vOf y ∨ w' = v') ∧ w' ≠ v' ↔ w' = vOf x ∨ w' = vOf y
            constructor
            · rintro ⟨rfl | rfl | rfl, hne⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd rfl hne
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hvx'⟩
              · exact ⟨Or.inr (Or.inl rfl), hvy'⟩
        have hWalkOrb : ∀ w' : Fin K.n,
            Relation.ReflTransGen (fun a' b' => ∃ s ∈ lkEdges, a' ∈ s ∧ b' ∈ s) (vOf x₀.1) w' →
            ∃ u ∈ S_orb, w' = vOf u.1 := by
          intro w' hWalk
          induction hWalk with
          | refl => exact ⟨x₀, hx₀_orb, rfl⟩
          | tail _ hstep ih =>
            obtain ⟨u_cur, hu_orb, ha_eq⟩ := ih
            rcases hstep with ⟨s, hs_lk, ha_s, hb_s⟩
            obtain ⟨u_e, hs_eq⟩ := hLkEdge_shape s hs_lk
            rw [hs_eq, ha_eq] at ha_s
            rw [hs_eq] at hb_s
            simp only [Finset.mem_insert, Finset.mem_singleton, hvOf_inj.eq_iff] at ha_s
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb_s
            have hu_cases : u_cur = u_e ∨ u_cur = σ_v u_e := by
              rcases ha_s with h1 | h2
              · exact Or.inl (Subtype.ext h1)
              · exact Or.inr (Subtype.ext h2)
            rcases hu_cases with rfl | rfl <;> rcases hb_s with rfl | rfl
            · exact ⟨u_cur, hu_orb, rfl⟩
            · exact ⟨σ_v u_cur, hOrb_fwd u_cur hu_orb, rfl⟩
            · refine ⟨u_e, ?_, rfl⟩
              have := hOrb_bwd (σ_v u_e) hu_orb
              rwa [σ_v.symm_apply_apply] at this
            · exact ⟨σ_v u_e, hu_orb, rfl⟩
        intro z
        have hWalkZ := hLkConn.2 (vOf x₀.1) (hInLkVerts x₀) (vOf z.1) (hInLkVerts z)
        obtain ⟨u, hu_orb, hEqVal⟩ := hWalkOrb (vOf z.1) hWalkZ
        have hzEq : z = u := Subtype.ext (hvOf_inj hEqVal)
        exact hzEq ▸ hu_orb

      let orb : Fin m₀ → ↥V_lk := fun i => σ_v^[i.val] x₀
      have hOrb_inj : Function.Injective orb := by
        intro i j hij
        dsimp [orb] at hij
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · exfalso
          exact hm₀_min (j.val - i.val) (by omega) ⟨by omega, hCancelIter i.val j.val hlt hij⟩
        · exact Fin.ext heq
        · exfalso
          exact hm₀_min (i.val - j.val) (by omega) ⟨by omega, hCancelIter j.val i.val hgt hij.symm⟩
      have hOrb_surj : Function.Surjective orb := by
        intro z
        obtain ⟨r, hr_lt, hr_eq⟩ := hOrb_all z
        exact ⟨⟨r, hr_lt⟩, hr_eq⟩
      have hm₀_eq_d : m₀ = d := by
        have hCardEq := Fintype.card_of_bijective ⟨hOrb_inj, hOrb_surj⟩
        rwa [Fintype.card_fin, Fintype.card_coe] at hCardEq

      let us : List (Fin nV) := (List.finRange m₀).map (fun i => (orb i).1)
      have hus_len : us.length = m₀ := by simp [us]
      have hus_nodup : us.Nodup :=
        (List.nodup_finRange m₀).map (Subtype.val_injective.comp hOrb_inj)
      have hv_not_us : v ∉ us := by
        intro hv_us
        rcases List.mem_map.mp hv_us with ⟨i, _, hi_eq⟩
        have hv_lk : v ∈ V_lk := hi_eq ▸ (orb i).2
        obtain ⟨y, hvy_A⟩ := (hVlk_fst v).mp hv_lk
        exact (hArrow_props v y hvy_A).2.1 rfl
      have hus_ge3 : 3 ≤ us.length := by rw [hus_len, hm₀_eq_d]; exact hd_ge3

      let C_cyc : List (Fin nV × Fin nV) :=
        (List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
      let C_orb : List (Fin nV × Fin nV) :=
        (List.finRange m₀).map fun i => ((orb i).1, (σ_v (orb i)).1)

      have hCcyc_eq : C_cyc = C_orb := by
        refine List.ext_getElem (by simp [C_cyc, C_orb, hus_len]) (fun k hk1 hk2 => ?_)
        have hk_m0 : k < m₀ := by simpa [C_orb] using hk2
        simp only [C_cyc, C_orb, List.getElem_map, List.getElem_finRange]
        have hus_k : us[k]'(by omega) = (orb ⟨k, hk_m0⟩).1 := by
          simp [us]
        have hus_next :
            us[(k + 1) % us.length]'(Nat.mod_lt _ (by omega)) =
              (σ_v (orb ⟨k, hk_m0⟩)).1 := by
          simp only [hus_len]
          by_cases hk1_lt : k + 1 < m₀
          · have hmod : (k + 1) % m₀ = k + 1 := Nat.mod_eq_of_lt hk1_lt
            simp only [hmod, us, List.getElem_map, List.getElem_finRange]
            change (σ_v^[k + 1] x₀).1 = (σ_v (σ_v^[k] x₀)).1
            rw [Function.iterate_succ_apply' σ_v k x₀]
          · have hk1_eq : k + 1 = m₀ := by omega
            have hmod : (k + 1) % m₀ = 0 := by rw [hk1_eq, Nat.mod_self]
            simp only [hmod, us, List.getElem_map, List.getElem_finRange]
            change x₀.1 = (σ_v (σ_v^[k] x₀)).1
            rw [← Function.iterate_succ_apply' σ_v k x₀, Nat.succ_eq_add_one, hk1_eq, hm₀_per]
        exact Prod.ext hus_k hus_next

      have hCorb_nd : C_orb.Nodup := by
        refine (List.nodup_finRange m₀).map (fun i j hij => ?_)
        exact hOrb_inj (Subtype.ext (Prod.mk.inj hij).1)

      have hPerm_A : A.Perm C_cyc := by
        rw [hCcyc_eq, List.perm_ext_iff_of_nodup hANd hCorb_nd]
        rintro ⟨x, y⟩
        rw [hA_iff_σ]
        simp only [C_orb, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨hx, rfl⟩
          obtain ⟨i, hi⟩ := hOrb_surj ⟨x, hx⟩
          exact ⟨i, congrArg Subtype.val hi, congrArg (fun u : ↥V_lk => (σ_v u).1) hi⟩
        · rintro ⟨i, rfl, rfl⟩
          exact ⟨(orb i).2, rfl⟩

      exact ⟨us, hus_nodup, hv_not_us, hus_ge3, hPerm_A⟩
    · 
      intro u w
      let R_ori : Fin C₁.card → Fin C₁.card → Prop :=
        fun x y => (x, y) ∈ combDirEdges tris_ori ∨ (y, x) ∈ combDirEdges tris_ori
      have hWalk_F₁ := hConnF₁.2 (vOf u) (hvOf_mem u) (vOf w) (hvOf_mem w)
      suffices hLift : ∀ z' : Fin K.n,
          Relation.ReflTransGen (fun a' b' => ∃ c ∈ F₁, a' ∈ c ∧ b' ∈ c) (vOf u) z' →
          ∃ z : Fin C₁.card, z' = vOf z ∧ Relation.ReflTransGen R_ori u z by
        obtain ⟨z, hz_eq, hRuz⟩ := hLift (vOf w) hWalk_F₁
        exact (hvOf_inj hz_eq) ▸ hRuz
      intro z' hWalk
      induction hWalk with
      | refl => exact ⟨u, rfl, .refl⟩
      | tail _ hstep ih =>
        obtain ⟨x, rfl, hRux⟩ := ih
        rcases hstep with ⟨f, hf_F₁, hxf, hy'f⟩
        obtain ⟨τ, hτ, rfl⟩ := (hBij f).mp hf_F₁
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxf hy'f
        have hStepτ : ∀ y ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin C₁.card)),
            Relation.ReflTransGen R_ori u y := by
          intro y hy_in
          by_cases hxy : x = y
          · exact hxy ▸ hRux
          · refine hRux.tail ?_
            have hxf' := hxf
            simp only [hvOf_inj.eq_iff] at hxf'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
            dsimp [R_ori]
            rcases hxf' with rfl | rfl | rfl <;> rcases hy_in with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact Or.inl (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
            · exact Or.inr (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
            · exact Or.inr (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
            · exact absurd rfl hxy
            · exact Or.inl (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
            · exact Or.inl (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
            · exact Or.inr (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩)
            · exact absurd rfl hxy
        rcases hy'f with rfl | rfl | rfl
        · exact ⟨τ.1, rfl, hStepτ τ.1 (by simp)⟩
        · exact ⟨τ.2.1, rfl, hStepτ τ.2.1 (by simp)⟩
        · exact ⟨τ.2.2, rfl, hStepτ τ.2.2 (by simp)⟩

  exact ⟨C₁, tris_ori, hC₁_mem, hC₁_sub, hClosedF₁, hVertsF₁, hConnF₁,
    hOri, hNodupMap, hBij, hPosTet, hIso, hEdgeFull, hTriFull, hOdd, hIncompF₁⟩

