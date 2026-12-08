import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_slice_vertex_links_spec : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (K : ZHLoopMan3 N_base) (tris_D : List (Finset (Fin K.n))),
      IsValidZHLoopMan3 M_carr M_bdry K →
      (∀ f ∈ tris_D, K.isBdryFace f) →
      IsCombDisk2 K.n tris_D →
      let K_c := zhSliceMan K
      let N_S := sliceN K_c tris_D
      let tris_S := sliceTris K_c tris_D
      SliceBdryEdgesSpec K_c tris_D →
      tris_S.Nodup →
      (∀ f ∈ tris_S, f.card = 3) →
      (∀ e ∈ surf2Edges N_S tris_S,
        (tris_S.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris_S.filter (fun f => decide (e ⊆ f))).length = 2) →
      ∀ v ∈ surf2Verts N_S tris_S,
        let lkEdges := (tris_S.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N_S tris_S, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N_S tris_S, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) :=
by
  intro N_base M_carr M_bdry K tris_D hVal hFaces hDisk K_c N_S tris_S hSpec _hNodup hCard3 hEdgeDeg v hv lkEdges lkVerts
  have hTetCard4 : ∀ t ∈ K_c.tets, (tetFinset t).card = 4 := hVal.2.2.1
  have hEdgeLkConn : ∀ e : Finset (Fin K_c.n), e.card = 2 → K_c.isSimplexOf e →
      let lkE := (K_c.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
      IsSimpleGraphConn lkV lkE :=
    fun e he2 hs => (hVal.2.2.2.2.2.2.2.1 e he2 hs).1
  obtain ⟨pOf, hpOf_def⟩ : ∃ F : Fin N_S → Finset (Fin K_c.n) × Finset (Fin K_c.n),
      ∀ j, F j = ((sliceEquiv K_c tris_D).symm j).val := ⟨_, fun _ => rfl⟩
  obtain ⟨mkMid, hmkMid_def⟩ : ∃ M : ∀ a b, (a, b) ∈ sdMidpointFinset K_c tris_D → Fin N_S,
      ∀ a b h, M a b h = sliceEquiv K_c tris_D ⟨(a, b), h⟩ := ⟨_, fun _ _ _ => rfl⟩
  have hpOf_mem : ∀ j : Fin N_S, pOf j ∈ sdMidpointFinset K_c tris_D := by
    intro j; rw [hpOf_def]; exact ((sliceEquiv K_c tris_D).symm j).2
  have hpOf_mkMid : ∀ x y (h : (x, y) ∈ sdMidpointFinset K_c tris_D), pOf (mkMid x y h) = (x, y) := by
    intro x y h; rw [hpOf_def, hmkMid_def, Equiv.symm_apply_apply]
  have hpOf_inj : Function.Injective pOf := by
    intro j₁ j₂ h; rw [hpOf_def, hpOf_def] at h
    exact (sliceEquiv K_c tris_D).symm.injective (Subtype.ext h)
  have hmkMid_pOf : ∀ j : Fin N_S, mkMid (pOf j).1 (pOf j).2 (hpOf_mem j) = j := by
    intro j; apply hpOf_inj; rw [hpOf_mkMid]
  have hmkMid_congr : ∀ {x₁ y₁ x₂ y₂ : Finset (Fin K_c.n)}
      {h₁ : (x₁, y₁) ∈ sdMidpointFinset K_c tris_D}
      {h₂ : (x₂, y₂) ∈ sdMidpointFinset K_c tris_D},
      x₁ = x₂ → y₁ = y₂ → mkMid x₁ y₁ h₁ = mkMid x₂ y₂ h₂ := by
    rintro x₁ y₁ _ _ h₁ h₂ rfl rfl; rfl
  let I₀ : Finset (Finset (Fin K_c.n)) := sdIntVerts K_c.n tris_D
  let flagSet : (Finset (Fin K_c.n) × Finset (Fin K_c.n) × Finset (Fin K_c.n) × Finset (Fin K_c.n)) →
      Finset (Finset (Fin K_c.n)) :=
    fun fl => {fl.1, fl.2.1, fl.2.2.1, fl.2.2.2}
  have hFlCards : ∀ fl ∈ sliceFlagsFinset K_c,
      fl.1.Nonempty ∧ fl.1 ⊂ fl.2.1 ∧ fl.2.1 ⊂ fl.2.2.1 ∧ fl.2.2.1 ⊂ fl.2.2.2 ∧
      fl.2.2.2 ∈ K_c.tets.map tetFinset ∧
      fl.1.card = 1 ∧ fl.2.1.card = 2 ∧ fl.2.2.1.card = 3 ∧ fl.2.2.2.card = 4 := by
    rintro ⟨s₀, s₁, s₂, s₃⟩ hfl
    obtain ⟨_, h0_ne, h01, h12, h23, h3_tet⟩ := Finset.mem_filter.mp hfl
    dsimp only at h0_ne h01 h12 h23 h3_tet ⊢
    have hc0_ge : 1 ≤ s₀.card := Finset.one_le_card.mpr h0_ne
    have hc01 := Finset.card_lt_card h01
    have hc12 := Finset.card_lt_card h12
    have hc23 := Finset.card_lt_card h23
    rcases List.mem_map.mp h3_tet with ⟨t, ht, h3_eq⟩
    have hc3 : s₃.card = 4 := h3_eq ▸ hTetCard4 t ht
    exact ⟨h0_ne, h01, h12, h23, h3_tet, by omega, by omega, by omega, hc3⟩

  
  
  
  have hFlagPairConn : ∀ (τ₀ τ₁ : Finset (Fin K_c.n)),
      τ₀ ⊂ τ₁ →
      ∀ fl₁ ∈ sliceFlagsFinset K_c, ∀ fl₂ ∈ sliceFlagsFinset K_c,
      ({τ₀, τ₁} : Finset (Finset (Fin K_c.n))) ⊆ flagSet fl₁ →
      ({τ₀, τ₁} : Finset (Finset (Fin K_c.n))) ⊆ flagSet fl₂ →
      ∀ z₁ ∈ flagSet fl₁ \ {τ₀, τ₁},
      ∀ z₂ ∈ flagSet fl₂ \ {τ₀, τ₁},
      Relation.ReflTransGen (fun x y =>
        ∃ fl ∈ sliceFlagsFinset K_c,
          ({τ₀, τ₁} : Finset (Finset (Fin K_c.n))) ⊆ flagSet fl ∧
          x ∈ flagSet fl \ {τ₀, τ₁} ∧
          y ∈ flagSet fl \ {τ₀, τ₁}) z₁ z₂ := by
    intro τ₀ τ₁ hτ01 fl₁ hfl₁ fl₂ hfl₂ hsub₁ hsub₂ z₁ hz₁ z₂ hz₂
    let R_flag : Finset (Fin K_c.n) → Finset (Fin K_c.n) → Prop :=
      fun x y => ∃ fl ∈ sliceFlagsFinset K_c,
        ({τ₀, τ₁} : Finset (Finset (Fin K_c.n))) ⊆ flagSet fl ∧
        x ∈ flagSet fl \ {τ₀, τ₁} ∧ y ∈ flagSet fl \ {τ₀, τ₁}
    change Relation.ReflTransGen R_flag z₁ z₂
    have hR_symm : ∀ {x y}, R_flag x y → R_flag y x := by
      rintro x y ⟨fl, hfl, hsub, hx, hy⟩
      exact ⟨fl, hfl, hsub, hy, hx⟩
    have hRT_symm : ∀ {x y}, Relation.ReflTransGen R_flag x y → Relation.ReflTransGen R_flag y x := by
      intro x y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact Relation.ReflTransGen.head (hR_symm hst) ih
    have hMkFl : ∀ s₀ s₁ s₂ s₃ : Finset (Fin K_c.n),
        s₀.Nonempty → s₀ ⊂ s₁ → s₁ ⊂ s₂ → s₂ ⊂ s₃ → s₃ ∈ K_c.tets.map tetFinset →
        (s₀, s₁, s₂, s₃) ∈ sliceFlagsFinset K_c :=
      fun s₀ s₁ s₂ s₃ hne h01 h12 h23 h3 =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h01, h12, h23, h3⟩
    have hStepOfFl : ∀ fl ∈ sliceFlagsFinset K_c,
        τ₀ ∈ flagSet fl → τ₁ ∈ flagSet fl →
        ∀ x ∈ flagSet fl, ∀ y ∈ flagSet fl,
        x.card ≠ τ₀.card → x.card ≠ τ₁.card →
        y.card ≠ τ₀.card → y.card ≠ τ₁.card →
        Relation.ReflTransGen R_flag x y := by
      intro fl hfl hτ0_fl hτ1_fl x hx y hy hxc0 hxc1 hyc0 hyc1
      refine Relation.ReflTransGen.single ⟨fl, hfl,
        Finset.insert_subset_iff.mpr ⟨hτ0_fl, Finset.singleton_subset_iff.mpr hτ1_fl⟩,
        Finset.mem_sdiff.mpr ⟨hx, ?_⟩, Finset.mem_sdiff.mpr ⟨hy, ?_⟩⟩
      · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> [exact hxc0 rfl; exact hxc1 rfl]
      · intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> [exact hyc0 rfl; exact hyc1 rfl]
    have hSlotEq : ∀ fl ∈ sliceFlagsFinset K_c, ∀ s ∈ flagSet fl,
        (s.card = 1 → s = fl.1) ∧ (s.card = 2 → s = fl.2.1) ∧
        (s.card = 3 → s = fl.2.2.1) ∧ (s.card = 4 → s = fl.2.2.2) := by
      intro fl hfl s hs
      obtain ⟨_, _, _, _, _, hc0, hc1, hc2, hc3⟩ := hFlCards fl hfl
      dsimp only [flagSet] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        (rcases hs with rfl | rfl | rfl | rfl <;> first | rfl | omega)
    have hτ0_fl1 : τ₀ ∈ flagSet fl₁ := hsub₁ (Finset.mem_insert_self _ _)
    have hτ1_fl1 : τ₁ ∈ flagSet fl₁ := hsub₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hτ0_bounds : 1 ≤ τ₀.card ∧ τ₀.card ≤ 4 := by
      obtain ⟨_, _, _, _, _, hc0, hc1, hc2, hc3⟩ := hFlCards fl₁ hfl₁
      dsimp only [flagSet] at hτ0_fl1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ0_fl1
      rcases hτ0_fl1 with rfl | rfl | rfl | rfl <;> omega
    have hτ1_bounds : 1 ≤ τ₁.card ∧ τ₁.card ≤ 4 := by
      obtain ⟨_, _, _, _, _, hc0, hc1, hc2, hc3⟩ := hFlCards fl₁ hfl₁
      dsimp only [flagSet] at hτ1_fl1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ1_fl1
      rcases hτ1_fl1 with rfl | rfl | rfl | rfl <;> omega
    have hτ01_lt : τ₀.card < τ₁.card := Finset.card_lt_card hτ01
    have h6Cases :
        (τ₀.card = 1 ∧ τ₁.card = 4) ∨ (τ₀.card = 2 ∧ τ₁.card = 4) ∨
        (τ₀.card = 3 ∧ τ₁.card = 4) ∨ (τ₀.card = 1 ∧ τ₁.card = 3) ∨
        (τ₀.card = 2 ∧ τ₁.card = 3) ∨ (τ₀.card = 1 ∧ τ₁.card = 2) := by omega
    rcases h6Cases with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
    · 
      have hToSlot1 : ∀ fl ∈ sliceFlagsFinset K_c, ({τ₀, τ₁} : Finset _) ⊆ flagSet fl →
          ∀ z ∈ flagSet fl \ {τ₀, τ₁}, Relation.ReflTransGen R_flag z fl.2.1 := by
        intro fl hfl hsub z hz
        have hτ0_f := hsub (Finset.mem_insert_self _ _)
        have hτ1_f := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hs0 := ((hSlotEq fl hfl τ₀ hτ0_f).1 hc0).symm
        have hs3 := ((hSlotEq fl hfl τ₁ hτ1_f).2.2.2 hc1).symm
        obtain ⟨_, _, _, _, _, _, hfl1_c, hfl2_c, _⟩ := hFlCards fl hfl
        obtain ⟨hz_in, hz_ne⟩ := Finset.mem_sdiff.mp hz
        dsimp only [flagSet] at hz_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in hz_ne
        push_neg at hz_ne
        rcases hz_in with rfl | rfl | rfl | rfl
        · exact absurd hs0 hz_ne.1
        · exact Relation.ReflTransGen.refl
        · exact hStepOfFl fl hfl hτ0_f hτ1_f fl.2.2.1
            (by dsimp [flagSet]; simp) fl.2.1 (by dsimp [flagSet]; simp)
            (by omega) (by omega) (by omega) (by omega)
        · exact absurd hs3 hz_ne.2
      have h1 := hToSlot1 fl₁ hfl₁ hsub₁ z₁ hz₁
      have h2 := hToSlot1 fl₂ hfl₂ hsub₂ z₂ hz₂
      refine h1.trans (Relation.ReflTransGen.trans ?_ (hRT_symm h2))
      by_cases ha12 : fl₁.2.1 = fl₂.2.1
      · rw [ha12]
      · obtain ⟨h1_ne, h1_01, h1_12, h1_23, h1_tet, _, h1_c1, _, _⟩ := hFlCards fl₁ hfl₁
        obtain ⟨_, h2_01, h2_12, h2_23, _, _, h2_c1, _, _⟩ := hFlCards fl₂ hfl₂
        have hfl1_0 : fl₁.1 = τ₀ := ((hSlotEq fl₁ hfl₁ τ₀ hτ0_fl1).1 hc0).symm
        have hfl1_3 : fl₁.2.2.2 = τ₁ := ((hSlotEq fl₁ hfl₁ τ₁ hτ1_fl1).2.2.2 hc1).symm
        have hfl2_0 : fl₂.1 = τ₀ :=
          ((hSlotEq fl₂ hfl₂ τ₀ (hsub₂ (Finset.mem_insert_self _ _))).1 hc0).symm
        have hfl2_3 : fl₂.2.2.2 = τ₁ :=
          ((hSlotEq fl₂ hfl₂ τ₁ (hsub₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2.2.2 hc1).symm
        let a₁ := fl₁.2.1
        let a₂ := fl₂.2.1
        let g := a₁ ∪ a₂
        have ha1_c2 : a₁.card = 2 := h1_c1
        have ha2_c2 : a₂.card = 2 := h2_c1
        have hτ0_ne : τ₀.Nonempty := hfl1_0 ▸ h1_ne
        have hτ1_tet : τ₁ ∈ K_c.tets.map tetFinset := hfl1_3 ▸ h1_tet
        have hτ0_a1 : τ₀ ⊂ a₁ := hfl1_0 ▸ h1_01
        have hτ0_a2 : τ₀ ⊂ a₂ := hfl2_0 ▸ h2_01
        have ha1_τ1 : a₁ ⊂ τ₁ := hfl1_3 ▸ (h1_12.trans h1_23)
        have ha2_τ1 : a₂ ⊂ τ₁ := hfl2_3 ▸ (h2_12.trans h2_23)
        have hinter_ge1 : 1 ≤ (a₁ ∩ a₂).card :=
          hc0 ▸ Finset.card_le_card (Finset.subset_inter hτ0_a1.subset hτ0_a2.subset)
        have hinter_le1 : (a₁ ∩ a₂).card ≤ 1 := by
          have hle2 : (a₁ ∩ a₂).card ≤ 2 := h1_c1 ▸ Finset.card_le_card Finset.inter_subset_left
          by_contra hgt1
          have heq2 : (a₁ ∩ a₂).card = 2 := by omega
          have hinter_eq : a₁ ∩ a₂ = a₁ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have ha1_sub : a₁ ⊆ a₂ := Finset.inter_eq_left.mp hinter_eq
          exact ha12 (Finset.eq_of_subset_of_card_le ha1_sub (by omega))
        have hg_c3 : g.card = 3 := by
          have hu := Finset.card_union_add_card_inter a₁ a₂
          change g.card + (a₁ ∩ a₂).card = a₁.card + a₂.card at hu
          omega
        have ha1_g : a₁ ⊂ g := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_union_left, fun h => by have := congrArg Finset.card h; omega⟩
        have ha2_g : a₂ ⊂ g := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_union_right, fun h => by have := congrArg Finset.card h; omega⟩
        have hg_τ1 : g ⊂ τ₁ := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.union_subset ha1_τ1.subset ha2_τ1.subset,
           fun h => by have := congrArg Finset.card h; omega⟩
        have hfl_a := hMkFl τ₀ a₁ g τ₁ hτ0_ne hτ0_a1 ha1_g hg_τ1 hτ1_tet
        have hfl_b := hMkFl τ₀ a₂ g τ₁ hτ0_ne hτ0_a2 ha2_g hg_τ1 hτ1_tet
        exact (hStepOfFl (τ₀, a₁, g, τ₁) hfl_a (by dsimp [flagSet]; simp) (by dsimp [flagSet]; simp)
          a₁ (by dsimp [flagSet]; simp) g (by dsimp [flagSet]; simp)
          (by omega) (by omega) (by omega) (by omega)).trans
          (hStepOfFl (τ₀, a₂, g, τ₁) hfl_b (by dsimp [flagSet]; simp) (by dsimp [flagSet]; simp)
            g (by dsimp [flagSet]; simp) a₂ (by dsimp [flagSet]; simp)
            (by omega) (by omega) (by omega) (by omega))
    · 
      obtain ⟨h1_ne, h1_01, h1_12, h1_23, h1_tet, h1_c0, _, h1_c2, _⟩ := hFlCards fl₁ hfl₁
      have hfl1_1 : fl₁.2.1 = τ₀ := ((hSlotEq fl₁ hfl₁ τ₀ hτ0_fl1).2.1 hc0).symm
      have hfl1_3 : fl₁.2.2.2 = τ₁ := ((hSlotEq fl₁ hfl₁ τ₁ hτ1_fl1).2.2.2 hc1).symm
      have hBase : Relation.ReflTransGen R_flag fl₁.1 fl₁.2.2.1 :=
        hStepOfFl fl₁ hfl₁ hτ0_fl1 hτ1_fl1 fl₁.1 (by dsimp [flagSet]; simp)
          fl₁.2.2.1 (by dsimp [flagSet]; simp) (by omega) (by omega) (by omega) (by omega)
      have hToAnchor : ∀ fl ∈ sliceFlagsFinset K_c, ({τ₀, τ₁} : Finset _) ⊆ flagSet fl →
          ∀ z ∈ flagSet fl \ {τ₀, τ₁}, Relation.ReflTransGen R_flag z fl₁.2.2.1 := by
        intro fl hfl hsub z hz
        have hτ0_f := hsub (Finset.mem_insert_self _ _)
        have hτ1_f := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hs1 := ((hSlotEq fl hfl τ₀ hτ0_f).2.1 hc0).symm
        have hs3 := ((hSlotEq fl hfl τ₁ hτ1_f).2.2.2 hc1).symm
        obtain ⟨hf_ne, hf_01, hf_12, hf_23, _, hf_c0, _, hf_c2, _⟩ := hFlCards fl hfl
        obtain ⟨hz_in, hz_ne⟩ := Finset.mem_sdiff.mp hz
        dsimp only [flagSet] at hz_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in hz_ne
        push_neg at hz_ne
        rcases hz_in with rfl | rfl | rfl | rfl
        · have hfl' := hMkFl fl.1 τ₀ fl₁.2.2.1 τ₁ hf_ne (hs1 ▸ hf_01)
            (hfl1_1 ▸ h1_12) (hfl1_3 ▸ h1_23) (hfl1_3 ▸ h1_tet)
          exact hStepOfFl _ hfl' (by dsimp [flagSet]; simp) (by dsimp [flagSet]; simp)
            fl.1 (by dsimp [flagSet]; simp) fl₁.2.2.1 (by dsimp [flagSet]; simp)
            (by omega) (by omega) (by omega) (by omega)
        · exact absurd hs1 hz_ne.1
        · have hfl' := hMkFl fl₁.1 τ₀ fl.2.2.1 τ₁ h1_ne (hfl1_1 ▸ h1_01)
            (hs1 ▸ hf_12) (hs3 ▸ hf_23) (hfl1_3 ▸ h1_tet)
          exact (hStepOfFl _ hfl' (by dsimp [flagSet]; simp) (by dsimp [flagSet]; simp)
            fl.2.2.1 (by dsimp [flagSet]; simp) fl₁.1 (by dsimp [flagSet]; simp)
            (by omega) (by omega) (by omega) (by omega)).trans hBase
        · exact absurd hs3 hz_ne.2
      exact (hToAnchor fl₁ hfl₁ hsub₁ z₁ hz₁).trans (hRT_symm (hToAnchor fl₂ hfl₂ hsub₂ z₂ hz₂))
    · 
      have hToSlot0 : ∀ fl ∈ sliceFlagsFinset K_c, ({τ₀, τ₁} : Finset _) ⊆ flagSet fl →
          ∀ z ∈ flagSet fl \ {τ₀, τ₁}, Relation.ReflTransGen R_flag z fl.1 := by
        intro fl hfl hsub z hz
        have hτ0_f := hsub (Finset.mem_insert_self _ _)
        have hτ1_f := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hs2 := ((hSlotEq fl hfl τ₀ hτ0_f).2.2.1 hc0).symm
        have hs3 := ((hSlotEq fl hfl τ₁ hτ1_f).2.2.2 hc1).symm
        obtain ⟨_, _, _, _, _, hfl0_c, hfl1_c, _, _⟩ := hFlCards fl hfl
        obtain ⟨hz_in, hz_ne⟩ := Finset.mem_sdiff.mp hz
        dsimp only [flagSet] at hz_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in hz_ne
        push_neg at hz_ne
        rcases hz_in with rfl | rfl | rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact hStepOfFl fl hfl hτ0_f hτ1_f fl.2.1
            (by dsimp [flagSet]; simp) fl.1 (by dsimp [flagSet]; simp)
            (by omega) (by omega) (by omega) (by omega)
        · exact absurd hs2 hz_ne.1
        · exact absurd hs3 hz_ne.2
      have h1 := hToSlot0 fl₁ hfl₁ hsub₁ z₁ hz₁
      have h2 := hToSlot0 fl₂ hfl₂ hsub₂ z₂ hz₂
      refine h1.trans (Relation.ReflTransGen.trans ?_ (hRT_symm h2))
      by_cases ha12 : fl₁.1 = fl₂.1
      · rw [ha12]
      · obtain ⟨h1_ne, h1_01, h1_12, h1_23, h1_tet, h1_c0, _, _, _⟩ := hFlCards fl₁ hfl₁
        obtain ⟨h2_ne, h2_01, h2_12, _, _, h2_c0, _, _, _⟩ := hFlCards fl₂ hfl₂
        have hfl1_2 : fl₁.2.2.1 = τ₀ := ((hSlotEq fl₁ hfl₁ τ₀ hτ0_fl1).2.2.1 hc0).symm
        have hfl1_3 : fl₁.2.2.2 = τ₁ := ((hSlotEq fl₁ hfl₁ τ₁ hτ1_fl1).2.2.2 hc1).symm
        have hfl2_2 : fl₂.2.2.1 = τ₀ :=
          ((hSlotEq fl₂ hfl₂ τ₀ (hsub₂ (Finset.mem_insert_self _ _))).2.2.1 hc0).symm
        obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp h1_c0
        obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp h2_c0
        have hu12 : u₁ ≠ u₂ := fun h => ha12 (by rw [hu₁_eq, hu₂_eq, h])
        have hu₁_τ0 : u₁ ∈ τ₀ :=
          (hfl1_2 ▸ (h1_01.trans h1_12)).subset (hu₁_eq ▸ Finset.mem_singleton_self u₁)
        have hu₂_τ0 : u₂ ∈ τ₀ :=
          (hfl2_2 ▸ (h2_01.trans h2_12)).subset (hu₂_eq ▸ Finset.mem_singleton_self u₂)
        let e : Finset (Fin K_c.n) := {u₁, u₂}
        have he_c2 : e.card = 2 := Finset.card_pair hu12
        have ha1_e : fl₁.1 ⊂ e := Finset.ssubset_iff_subset_ne.mpr
          ⟨hu₁_eq ▸ Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
           fun h => by have := congrArg Finset.card h; omega⟩
        have ha2_e : fl₂.1 ⊂ e := Finset.ssubset_iff_subset_ne.mpr
          ⟨hu₂_eq ▸ Finset.singleton_subset_iff.mpr
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
           fun h => by have := congrArg Finset.card h; omega⟩
        have he_τ0 : e ⊂ τ₀ := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hu₁_τ0, Finset.singleton_subset_iff.mpr hu₂_τ0⟩,
           fun h => by have := congrArg Finset.card h; omega⟩
        have hτ1_tet : τ₁ ∈ K_c.tets.map tetFinset := hfl1_3 ▸ h1_tet
        have hfl_a := hMkFl fl₁.1 e τ₀ τ₁ h1_ne ha1_e he_τ0 hτ01 hτ1_tet
        have hfl_b := hMkFl fl₂.1 e τ₀ τ₁ h2_ne ha2_e he_τ0 hτ01 hτ1_tet
        exact (hStepOfFl _ hfl_a (by dsimp [flagSet]; simp) (by dsimp [flagSet]; simp)
          fl₁.1 (by dsimp [flagSet]; simp) e (by dsimp [flagSet]; simp)
          (by omega) (by omega) (by omega) (by omega)).trans
          (hStepOfFl _ hfl_b (by dsimp [flagSet]; simp) (by dsimp [flagSet]; simp)
            e (by dsimp [flagSet]; simp) fl₂.1 (by dsimp [flagSet]; simp)
            (by omega) (by omega) (by omega) (by omega))
    · 
      obtain ⟨h1_ne, h1_01, h1_12, h1_23, h1_tet, _, h1_c1, _, h1_c3⟩ := hFlCards fl₁ hfl₁
      have hfl1_0 : fl₁.1 = τ₀ := ((hSlotEq fl₁ hfl₁ τ₀ hτ0_fl1).1 hc0).symm
      have hfl1_2 : fl₁.2.2.1 = τ₁ := ((hSlotEq fl₁ hfl₁ τ₁ hτ1_fl1).2.2.1 hc1).symm
      have hBase : Relation.ReflTransGen R_flag fl₁.2.1 fl₁.2.2.2 :=
        hStepOfFl fl₁ hfl₁ hτ0_fl1 hτ1_fl1 fl₁.2.1 (by dsimp [flagSet]; simp)
          fl₁.2.2.2 (by dsimp [flagSet]; simp) (by omega) (by omega) (by omega) (by omega)
      have hToAnchor : ∀ fl ∈ sliceFlagsFinset K_c, ({τ₀, τ₁} : Finset _) ⊆ flagSet fl →
          ∀ z ∈ flagSet fl \ {τ₀, τ₁}, Relation.ReflTransGen R_flag z fl₁.2.2.2 := by
        intro fl hfl hsub z hz
        have hτ0_f := hsub (Finset.mem_insert_self _ _)
        have hτ1_f := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hs0 := ((hSlotEq fl hfl τ₀ hτ0_f).1 hc0).symm
        have hs2 := ((hSlotEq fl hfl τ₁ hτ1_f).2.2.1 hc1).symm
        obtain ⟨_, hf_01, hf_12, hf_23, hf_tet, _, hf_c1, _, hf_c3⟩ := hFlCards fl hfl
        obtain ⟨hz_in, hz_ne⟩ := Finset.mem_sdiff.mp hz
        dsimp only [flagSet] at hz_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in hz_ne
        push_neg at hz_ne
        rcases hz_in with rfl | rfl | rfl | rfl
        · exact absurd hs0 hz_ne.1
        · have hfl' := hMkFl τ₀ fl.2.1 τ₁ fl₁.2.2.2 (hfl1_0 ▸ h1_ne)
            (hs0 ▸ hf_01) (hs2 ▸ hf_12) (hfl1_2 ▸ h1_23) h1_tet
          exact hStepOfFl _ hfl' (by dsimp [flagSet]; simp) (by dsimp [flagSet]; simp)
            fl.2.1 (by dsimp [flagSet]; simp) fl₁.2.2.2 (by dsimp [flagSet]; simp)
            (by omega) (by omega) (by omega) (by omega)
        · exact absurd hs2 hz_ne.2
        · have hfl' := hMkFl τ₀ fl₁.2.1 τ₁ fl.2.2.2 (hfl1_0 ▸ h1_ne)
            (hfl1_0 ▸ h1_01) (hfl1_2 ▸ h1_12) (hs2 ▸ hf_23) hf_tet
          exact (hStepOfFl _ hfl' (by dsimp [flagSet]; simp) (by dsimp [flagSet]; simp)
            fl.2.2.2 (by dsimp [flagSet]; simp) fl₁.2.1 (by dsimp [flagSet]; simp)
            (by omega) (by omega) (by omega) (by omega)).trans hBase
      exact (hToAnchor fl₁ hfl₁ hsub₁ z₁ hz₁).trans (hRT_symm (hToAnchor fl₂ hfl₂ hsub₂ z₂ hz₂))
    · 
      obtain ⟨h1_ne, h1_01, _, h1_23, h1_tet, h1_c0, _, _, h1_c3⟩ := hFlCards fl₁ hfl₁
      have hfl1_1 : fl₁.2.1 = τ₀ := ((hSlotEq fl₁ hfl₁ τ₀ hτ0_fl1).2.1 hc0).symm
      have hfl1_2 : fl₁.2.2.1 = τ₁ := ((hSlotEq fl₁ hfl₁ τ₁ hτ1_fl1).2.2.1 hc1).symm
      have hBase : Relation.ReflTransGen R_flag fl₁.1 fl₁.2.2.2 :=
        hStepOfFl fl₁ hfl₁ hτ0_fl1 hτ1_fl1 fl₁.1 (by dsimp [flagSet]; simp)
          fl₁.2.2.2 (by dsimp [flagSet]; simp) (by omega) (by omega) (by omega) (by omega)
      have hToAnchor : ∀ fl ∈ sliceFlagsFinset K_c, ({τ₀, τ₁} : Finset _) ⊆ flagSet fl →
          ∀ z ∈ flagSet fl \ {τ₀, τ₁}, Relation.ReflTransGen R_flag z fl₁.2.2.2 := by
        intro fl hfl hsub z hz
        have hτ0_f := hsub (Finset.mem_insert_self _ _)
        have hτ1_f := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hs1 := ((hSlotEq fl hfl τ₀ hτ0_f).2.1 hc0).symm
        have hs2 := ((hSlotEq fl hfl τ₁ hτ1_f).2.2.1 hc1).symm
        obtain ⟨hf_ne, hf_01, _, hf_23, hf_tet, hf_c0, _, _, hf_c3⟩ := hFlCards fl hfl
        obtain ⟨hz_in, hz_ne⟩ := Finset.mem_sdiff.mp hz
        dsimp only [flagSet] at hz_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in hz_ne
        push_neg at hz_ne
        rcases hz_in with rfl | rfl | rfl | rfl
        · have hfl' := hMkFl fl.1 τ₀ τ₁ fl₁.2.2.2 hf_ne (hs1 ▸ hf_01)
            hτ01 (hfl1_2 ▸ h1_23) h1_tet
          exact hStepOfFl _ hfl' (by dsimp [flagSet]; simp) (by dsimp [flagSet]; simp)
            fl.1 (by dsimp [flagSet]; simp) fl₁.2.2.2 (by dsimp [flagSet]; simp)
            (by omega) (by omega) (by omega) (by omega)
        · exact absurd hs1 hz_ne.1
        · exact absurd hs2 hz_ne.2
        · have hfl' := hMkFl fl₁.1 τ₀ τ₁ fl.2.2.2 h1_ne (hfl1_1 ▸ h1_01)
            hτ01 (hs2 ▸ hf_23) hf_tet
          exact (hStepOfFl _ hfl' (by dsimp [flagSet]; simp) (by dsimp [flagSet]; simp)
            fl.2.2.2 (by dsimp [flagSet]; simp) fl₁.1 (by dsimp [flagSet]; simp)
            (by omega) (by omega) (by omega) (by omega)).trans hBase
      exact (hToAnchor fl₁ hfl₁ hsub₁ z₁ hz₁).trans (hRT_symm (hToAnchor fl₂ hfl₂ hsub₂ z₂ hz₂))
    · 
      obtain ⟨h1_ne, _, h1_12, h1_23, h1_tet, _, _, _, _⟩ := hFlCards fl₁ hfl₁
      have hfl1_0 : fl₁.1 = τ₀ := ((hSlotEq fl₁ hfl₁ τ₀ hτ0_fl1).1 hc0).symm
      have hfl1_1 : fl₁.2.1 = τ₁ := ((hSlotEq fl₁ hfl₁ τ₁ hτ1_fl1).2.1 hc1).symm
      have hτ0_ne : τ₀.Nonempty := hfl1_0 ▸ h1_ne
      have he_simp : K_c.isSimplexOf τ₁ := by
        rcases List.mem_map.mp h1_tet with ⟨t_star, ht_star, h3_eq⟩
        exact ⟨hτ0_ne.mono hτ01.subset, t_star, ht_star,
          h3_eq ▸ (hfl1_1 ▸ (h1_12.trans h1_23)).subset⟩
      let lkEdges_e := (K_c.tets.filter (fun t => decide (τ₁ ⊆ tetFinset t))).map
        (fun t => tetFinset t \ τ₁)
      let lkVerts_e := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_e, u ∈ s)
      have hConn_e : IsSimpleGraphConn lkVerts_e lkEdges_e := hEdgeLkConn τ₁ hc1 he_simp
      have hSingleTet : ∀ (w_a w_b : Fin K_c.n),
          (∃ s ∈ lkEdges_e, w_a ∈ s ∧ w_b ∈ s) →
          Relation.ReflTransGen R_flag (insert w_a τ₁) (insert w_b τ₁) := by
        rintro w_a w_b ⟨s, hs_lk, hwa_s, hwb_s⟩
        rcases List.mem_map.mp hs_lk with ⟨t, ht_filt, rfl⟩
        rw [List.mem_filter] at ht_filt
        have ht_mem : t ∈ K_c.tets := ht_filt.1
        have he_sub : τ₁ ⊆ tetFinset t := of_decide_eq_true ht_filt.2
        have ht_c4 : (tetFinset t).card = 4 := hTetCard4 t ht_mem
        have ht_map : tetFinset t ∈ K_c.tets.map tetFinset := List.mem_map.mpr ⟨t, ht_mem, rfl⟩
        obtain ⟨hwa_t, hwa_ne⟩ := Finset.mem_sdiff.mp hwa_s
        obtain ⟨hwb_t, hwb_ne⟩ := Finset.mem_sdiff.mp hwb_s
        let g_a := insert w_a τ₁
        let g_b := insert w_b τ₁
        have hga_c3 : g_a.card = 3 := by rw [Finset.card_insert_of_notMem hwa_ne, hc1]
        have hgb_c3 : g_b.card = 3 := by rw [Finset.card_insert_of_notMem hwb_ne, hc1]
        have he_ga : τ₁ ⊂ g_a := Finset.ssubset_insert hwa_ne
        have he_gb : τ₁ ⊂ g_b := Finset.ssubset_insert hwb_ne
        have hga_t : g_a ⊂ tetFinset t := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hwa_t, he_sub⟩,
           fun h => by have := congrArg Finset.card h; omega⟩
        have hgb_t : g_b ⊂ tetFinset t := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hwb_t, he_sub⟩,
           fun h => by have := congrArg Finset.card h; omega⟩
        have hfl_a := hMkFl τ₀ τ₁ g_a (tetFinset t) hτ0_ne hτ01 he_ga hga_t ht_map
        have hfl_b := hMkFl τ₀ τ₁ g_b (tetFinset t) hτ0_ne hτ01 he_gb hgb_t ht_map
        exact (hStepOfFl _ hfl_a (by dsimp [flagSet]; simp) (by dsimp [flagSet]; simp)
          g_a (by dsimp [flagSet]; simp) (tetFinset t) (by dsimp [flagSet]; simp)
          (by omega) (by omega) (by omega) (by omega)).trans
          (hStepOfFl _ hfl_b (by dsimp [flagSet]; simp) (by dsimp [flagSet]; simp)
            (tetFinset t) (by dsimp [flagSet]; simp) g_b (by dsimp [flagSet]; simp)
            (by omega) (by omega) (by omega) (by omega))
      have hWalkLift : ∀ w₁ w₂ : Fin K_c.n,
          Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges_e, a ∈ s ∧ b ∈ s) w₁ w₂ →
          Relation.ReflTransGen R_flag (insert w₁ τ₁) (insert w₂ τ₁) := by
        intro w₁ w₂ hw
        induction hw with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hst ih => exact ih.trans (hSingleTet _ _ hst)
      have hAttach : ∀ fl ∈ sliceFlagsFinset K_c, ({τ₀, τ₁} : Finset _) ⊆ flagSet fl →
          ∀ z ∈ flagSet fl \ {τ₀, τ₁},
          ∃ w ∈ lkVerts_e, Relation.ReflTransGen R_flag z (insert w τ₁) := by
        intro fl hfl hsub z hz
        have hτ0_f := hsub (Finset.mem_insert_self _ _)
        have hτ1_f := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hs0 := ((hSlotEq fl hfl τ₀ hτ0_f).1 hc0).symm
        have hs1 := ((hSlotEq fl hfl τ₁ hτ1_f).2.1 hc1).symm
        obtain ⟨_, _, hf_12, hf_23, hf_tet, _, _, hf_c2, hf_c3⟩ := hFlCards fl hfl
        have he_s2 : τ₁ ⊂ fl.2.2.1 := hs1 ▸ hf_12
        have hsdiff_c1 : (fl.2.2.1 \ τ₁).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card he_s2.subset
          omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff_c1
        have hw_sdiff : w ∈ fl.2.2.1 \ τ₁ := hw_eq ▸ Finset.mem_singleton_self w
        obtain ⟨hw_s2, hw_ne⟩ := Finset.mem_sdiff.mp hw_sdiff
        have hins_eq : insert w τ₁ = fl.2.2.1 :=
          Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hw_s2, he_s2.subset⟩)
            (by rw [hf_c2, Finset.card_insert_of_notMem hw_ne, hc1])
        have hw_lk : w ∈ lkVerts_e := by
          rcases List.mem_map.mp hf_tet with ⟨t, ht_mem, ht_eq⟩
          have he_sub_t : τ₁ ⊆ tetFinset t := ht_eq ▸ (he_s2.trans hf_23).subset
          have hs_mem : tetFinset t \ τ₁ ∈ lkEdges_e :=
            List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_mem, decide_eq_true he_sub_t⟩, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t \ τ₁, hs_mem,
            Finset.mem_sdiff.mpr ⟨ht_eq ▸ hf_23.subset hw_s2, hw_ne⟩⟩
        refine ⟨w, hw_lk, ?_⟩
        rw [hins_eq]
        obtain ⟨hz_in, hz_ne⟩ := Finset.mem_sdiff.mp hz
        dsimp only [flagSet] at hz_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in hz_ne
        push_neg at hz_ne
        rcases hz_in with rfl | rfl | rfl | rfl
        · exact absurd hs0 hz_ne.1
        · exact absurd hs1 hz_ne.2
        · exact Relation.ReflTransGen.refl
        · exact hStepOfFl fl hfl hτ0_f hτ1_f fl.2.2.2 (by dsimp [flagSet]; simp)
            fl.2.2.1 (by dsimp [flagSet]; simp) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨w₁, hw₁, hz₁_w⟩ := hAttach fl₁ hfl₁ hsub₁ z₁ hz₁
      obtain ⟨w₂, hw₂, hz₂_w⟩ := hAttach fl₂ hfl₂ hsub₂ z₂ hz₂
      exact hz₁_w.trans ((hWalkLift w₁ w₂ (hConn_e.2 w₁ hw₁ w₂ hw₂)).trans (hRT_symm hz₂_w))

  
  
  
  have hConnPart : IsSimpleGraphConn lkVerts lkEdges := by
    let a : Finset (Fin K_c.n) := (pOf v).1
    let b : Finset (Fin K_c.n) := (pOf v).2
    have hm_ab : (a, b) ∈ sdMidpointFinset K_c tris_D := hpOf_mem v
    have hv_mk : mkMid a b hm_ab = v := hmkMid_pOf v
    obtain ⟨hab_prod, hab_cmp⟩ := Finset.mem_filter.mp hm_ab
    obtain ⟨ha_I0, hb_sdiff⟩ := Finset.mem_product.mp hab_prod
    have hb_nI0 : b ∉ I₀ := (Finset.mem_sdiff.mp hb_sdiff).2
    have hFlagConnV : ∀ fl₁ ∈ sliceFlagsFinset K_c, ∀ fl₂ ∈ sliceFlagsFinset K_c,
        ({a, b} : Finset (Finset (Fin K_c.n))) ⊆ flagSet fl₁ →
        ({a, b} : Finset (Finset (Fin K_c.n))) ⊆ flagSet fl₂ →
        ∀ z₁ ∈ flagSet fl₁ \ {a, b},
        ∀ z₂ ∈ flagSet fl₂ \ {a, b},
        Relation.ReflTransGen (fun x y =>
          ∃ fl ∈ sliceFlagsFinset K_c,
            ({a, b} : Finset (Finset (Fin K_c.n))) ⊆ flagSet fl ∧
            x ∈ flagSet fl \ {a, b} ∧
            y ∈ flagSet fl \ {a, b}) z₁ z₂ := by
      rcases hab_cmp with hab | hba
      · exact hFlagPairConn a b hab
      · intro fl₁ hfl₁ fl₂ hfl₂ hs₁ hs₂ z₁ hz₁ z₂ hz₂
        rw [Finset.pair_comm a b] at hs₁ hs₂ hz₁ hz₂
        simp only [Finset.pair_comm a b]
        exact hFlagPairConn b a hba fl₁ hfl₁ fl₂ hfl₂ hs₁ hs₂ z₁ hz₁ z₂ hz₂
    let R_lk : Fin N_S → Fin N_S → Prop := fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s
    have hRlk_symm : ∀ {x y}, R_lk x y → R_lk y x := by
      rintro x y ⟨s, hs, hx, hy⟩; exact ⟨s, hs, hy, hx⟩
    have hRTlk_symm : ∀ {x y}, Relation.ReflTransGen R_lk x y → Relation.ReflTransGen R_lk y x := by
      intro x y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact Relation.ReflTransGen.head (hRlk_symm hst) ih
    have hLStep : ∀ T ∈ tris_S, v ∈ T → ∀ x ∈ T, ∀ y ∈ T, x ≠ v → y ≠ v →
        Relation.ReflTransGen R_lk x y := by
      intro T hT hvT x hxT y hyT hxv hyv
      refine Relation.ReflTransGen.single ⟨T \ {v},
        List.mem_map.mpr ⟨T, List.mem_filter.mpr ⟨hT, decide_eq_true hvT⟩, rfl⟩,
        Finset.mem_sdiff.mpr ⟨hxT, fun h => hxv (Finset.mem_singleton.mp h)⟩,
        Finset.mem_sdiff.mpr ⟨hyT, fun h => hyv (Finset.mem_singleton.mp h)⟩⟩
    have hLkNonempty : lkVerts.Nonempty := by
      obtain ⟨_, T₀, hT₀, hvT₀⟩ := Finset.mem_filter.mp hv
      have hT₀_c3 : T₀.card = 3 := hCard3 T₀ hT₀
      have hsdiff_c2 : (T₀ \ {v}).card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hvT₀)
        rw [Finset.card_singleton] at this; omega
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < (T₀ \ {v}).card)
      exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T₀ \ {v},
        List.mem_map.mpr ⟨T₀, List.mem_filter.mpr ⟨hT₀, decide_eq_true hvT₀⟩, rfl⟩, hu₀⟩⟩
    let q : Finset (Fin K_c.n) → Fin N_S := fun z =>
      if hz : z ∈ I₀ then
        if hzb : (z, b) ∈ sdMidpointFinset K_c tris_D then mkMid z b hzb else v
      else
        if haz : (a, z) ∈ sdMidpointFinset K_c tris_D then mkMid a z haz else v
    have hq_in : ∀ (z : Finset (Fin K_c.n)) (hz : z ∈ I₀)
        (hm : (z, b) ∈ sdMidpointFinset K_c tris_D), q z = mkMid z b hm := by
      intro z hz hm; dsimp only [q]; rw [dif_pos hz, dif_pos hm]
    have hq_out : ∀ (z : Finset (Fin K_c.n)) (hz : z ∉ I₀)
        (hm : (a, z) ∈ sdMidpointFinset K_c tris_D), q z = mkMid a z hm := by
      intro z hz hm; dsimp only [q]; rw [dif_neg hz, dif_pos hm]
    let emitFl : (Finset (Fin K_c.n) × Finset (Fin K_c.n) × Finset (Fin K_c.n) × Finset (Fin K_c.n)) →
        List (Finset (Fin N_S)) :=
      fun fl =>
        let L := [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2]
        let A := L.filter (fun s => decide (s ∈ I₀))
        let B := L.filter (fun s => decide (s ∉ I₀))
        match A, B with
        | [a₀], [b₀, b₁, b₂] =>
            sliceTriOpt K_c tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
        | [a₀, a₁, a₂], [b₀] =>
            sliceTriOpt K_c tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
        | [a₀, a₁], [b₀, b₁] =>
            sliceTriOpt K_c tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
            sliceTriOpt K_c tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
        | _, _ => []
    have hMemTrisS : ∀ T : Finset (Fin N_S),
        T ∈ tris_S ↔ ∃ fl ∈ sliceFlagsFinset K_c, T ∈ emitFl fl := by
      intro T
      change T ∈ ((sliceFlagsFinset K_c).toList).flatMap emitFl ↔ _
      rw [List.mem_flatMap]
      simp only [Finset.mem_toList]
    have hPairOpt : ∀ (x y : Finset (Fin K_c.n)) (hm : (x, y) ∈ sdMidpointFinset K_c tris_D),
        slicePairOpt K_c tris_D x y = some (mkMid x y hm) := by
      intro x y hm; unfold slicePairOpt; rw [dif_pos hm, ← hmkMid_def]
    have hTriOpt : ∀ (x₁ y₁ x₂ y₂ x₃ y₃ : Finset (Fin K_c.n))
        (hm₁ : (x₁, y₁) ∈ sdMidpointFinset K_c tris_D)
        (hm₂ : (x₂, y₂) ∈ sdMidpointFinset K_c tris_D)
        (hm₃ : (x₃, y₃) ∈ sdMidpointFinset K_c tris_D),
        sliceTriOpt K_c tris_D (x₁, y₁) (x₂, y₂) (x₃, y₃) =
          [{mkMid x₁ y₁ hm₁, mkMid x₂ y₂ hm₂, mkMid x₃ y₃ hm₃}] := by
      intro x₁ y₁ x₂ y₂ x₃ y₃ hm₁ hm₂ hm₃
      unfold sliceTriOpt; dsimp only
      rw [hPairOpt x₁ y₁ hm₁, hPairOpt x₂ y₂ hm₂, hPairOpt x₃ y₃ hm₃]
    have hFlMid : ∀ fl ∈ sliceFlagsFinset K_c, ∀ x ∈ flagSet fl, ∀ y ∈ flagSet fl,
        x ∈ I₀ → y ∉ I₀ → (x, y) ∈ sdMidpointFinset K_c tris_D := by
      rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl x hx y hy hxI hyNI
      obtain ⟨h0_ne, h01, h12, h23, h3_tet, _, _, _, _⟩ := hFlCards _ hfl
      dsimp only [flagSet] at hx hy h0_ne h01 h12 h23 h3_tet
      rcases List.mem_map.mp h3_tet with ⟨t, ht_mem, h3_eq⟩
      have hy_comb : y ∈ combSimplices K_c := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, t, ht_mem,
            h3_eq ▸ (h01.trans (h12.trans h23)).subset⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne.mono h01.subset, t, ht_mem,
            h3_eq ▸ (h12.trans h23).subset⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            h0_ne.mono (h01.trans h12).subset, t, ht_mem, h3_eq ▸ h23.subset⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            h0_ne.mono (h01.trans (h12.trans h23)).subset, t, ht_mem, h3_eq.symm.subset⟩
      have hxy_ne : x ≠ y := fun h => hyNI (h ▸ hxI)
      have hcmp : x ⊂ y ∨ y ⊂ x := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        · exact absurd rfl hxy_ne
        · exact Or.inl h01
        · exact Or.inl (h01.trans h12)
        · exact Or.inl (h01.trans (h12.trans h23))
        · exact Or.inr h01
        · exact absurd rfl hxy_ne
        · exact Or.inl h12
        · exact Or.inl (h12.trans h23)
        · exact Or.inr (h01.trans h12)
        · exact Or.inr h12
        · exact absurd rfl hxy_ne
        · exact Or.inl h23
        · exact Or.inr (h01.trans (h12.trans h23))
        · exact Or.inr (h12.trans h23)
        · exact Or.inr h23
        · exact absurd rfl hxy_ne
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hxI, Finset.mem_sdiff.mpr ⟨hy_comb, hyNI⟩⟩, hcmp⟩
    have hFlSplit : ∀ fl ∈ sliceFlagsFinset K_c,
        (emitFl fl = [] ∧ ∀ s ∈ flagSet fl, s ∉ I₀) ∨
        (∃ a₀ b₀ b₁ b₂, a₀ ∈ I₀ ∧ b₀ ∉ I₀ ∧ b₁ ∉ I₀ ∧ b₂ ∉ I₀ ∧
          b₀ ≠ b₁ ∧ b₀ ≠ b₂ ∧ b₁ ≠ b₂ ∧
          ({a₀, b₀, b₁, b₂} : Finset (Finset (Fin K_c.n))) = flagSet fl ∧
          ∃ hm₀ hm₁ hm₂,
            emitFl fl = [{mkMid a₀ b₀ hm₀, mkMid a₀ b₁ hm₁, mkMid a₀ b₂ hm₂}]) ∨
        (∃ a₀ a₁ a₂ b₀, a₀ ∈ I₀ ∧ a₁ ∈ I₀ ∧ a₂ ∈ I₀ ∧ b₀ ∉ I₀ ∧
          a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₁ ≠ a₂ ∧
          ({a₀, a₁, a₂, b₀} : Finset (Finset (Fin K_c.n))) = flagSet fl ∧
          ∃ hm₀ hm₁ hm₂,
            emitFl fl = [{mkMid a₀ b₀ hm₀, mkMid a₁ b₀ hm₁, mkMid a₂ b₀ hm₂}]) ∨
        (∃ a₀ a₁ b₀ b₁, a₀ ∈ I₀ ∧ a₁ ∈ I₀ ∧ b₀ ∉ I₀ ∧ b₁ ∉ I₀ ∧
          a₀ ≠ a₁ ∧ b₀ ≠ b₁ ∧
          ({a₀, a₁, b₀, b₁} : Finset (Finset (Fin K_c.n))) = flagSet fl ∧
          ∃ hm₀₀ hm₀₁ hm₁₀ hm₁₁,
            emitFl fl = [{mkMid a₀ b₀ hm₀₀, mkMid a₀ b₁ hm₀₁, mkMid a₁ b₁ hm₁₁},
                         {mkMid a₀ b₀ hm₀₀, mkMid a₁ b₀ hm₁₀, mkMid a₁ b₁ hm₁₁}]) := by
      rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl
      obtain ⟨_, _, _, _, _, hc0, hc1, hc2, hc3⟩ := hFlCards _ hfl
      dsimp only at hc0 hc1 hc2 hc3
      have h01_ne : σ₀ ≠ σ₁ := fun h => by rw [h] at hc0; omega
      have h02_ne : σ₀ ≠ σ₂ := fun h => by rw [h] at hc0; omega
      have h03_ne : σ₀ ≠ σ₃ := fun h => by rw [h] at hc0; omega
      have h12_ne : σ₁ ≠ σ₂ := fun h => by rw [h] at hc1; omega
      have h13_ne : σ₁ ≠ σ₃ := fun h => by rw [h] at hc1; omega
      have h23_ne : σ₂ ≠ σ₃ := fun h => by rw [h] at hc2; omega
      have h3_notI : σ₃ ∉ I₀ := by
        intro h3
        rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp h3).1).2.2 with ⟨f, hf, h3f⟩
        have := hDisk.2.2.1 f hf
        have := Finset.card_le_card h3f
        omega
      have hs0 : σ₀ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by dsimp [flagSet]; simp
      have hs1 : σ₁ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by dsimp [flagSet]; simp
      have hs2 : σ₂ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by dsimp [flagSet]; simp
      have hs3 : σ₃ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by dsimp [flagSet]; simp
      by_cases h0 : σ₀ ∈ I₀ <;> by_cases h1 : σ₁ ∈ I₀ <;> by_cases h2 : σ₂ ∈ I₀
      · 
        refine Or.inr (Or.inr (Or.inl ⟨σ₀, σ₁, σ₂, σ₃, h0, h1, h2, h3_notI,
          h01_ne, h02_ne, h12_ne, rfl,
          hFlMid _ hfl _ hs0 _ hs3 h0 h3_notI,
          hFlMid _ hfl _ hs1 _ hs3 h1 h3_notI,
          hFlMid _ hfl _ hs2 _ hs3 h2 h3_notI, ?_⟩))
        dsimp only [emitFl]
        simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
          not_true_eq_false, not_false_eq_true]
        exact hTriOpt _ _ _ _ _ _ _ _ _
      · 
        refine Or.inr (Or.inr (Or.inr ⟨σ₀, σ₁, σ₂, σ₃, h0, h1, h2, h3_notI,
          h01_ne, h23_ne, rfl,
          hFlMid _ hfl _ hs0 _ hs2 h0 h2,
          hFlMid _ hfl _ hs0 _ hs3 h0 h3_notI,
          hFlMid _ hfl _ hs1 _ hs2 h1 h2,
          hFlMid _ hfl _ hs1 _ hs3 h1 h3_notI, ?_⟩))
        dsimp only [emitFl]
        simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
          not_true_eq_false, not_false_eq_true]
        rw [hTriOpt, hTriOpt]; rfl
      · 
        refine Or.inr (Or.inr (Or.inr ⟨σ₀, σ₂, σ₁, σ₃, h0, h2, h1, h3_notI,
          h02_ne, h13_ne, ?_,
          hFlMid _ hfl _ hs0 _ hs1 h0 h1,
          hFlMid _ hfl _ hs0 _ hs3 h0 h3_notI,
          hFlMid _ hfl _ hs2 _ hs1 h2 h1,
          hFlMid _ hfl _ hs2 _ hs3 h2 h3_notI, ?_⟩))
        · dsimp only [flagSet]; rw [Finset.insert_comm σ₂ σ₁]
        · dsimp only [emitFl]
          simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true]
          rw [hTriOpt, hTriOpt]; rfl
      · 
        refine Or.inr (Or.inl ⟨σ₀, σ₁, σ₂, σ₃, h0, h1, h2, h3_notI,
          h12_ne, h13_ne, h23_ne, rfl,
          hFlMid _ hfl _ hs0 _ hs1 h0 h1,
          hFlMid _ hfl _ hs0 _ hs2 h0 h2,
          hFlMid _ hfl _ hs0 _ hs3 h0 h3_notI, ?_⟩)
        dsimp only [emitFl]
        simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
          not_true_eq_false, not_false_eq_true]
        exact hTriOpt _ _ _ _ _ _ _ _ _
      · 
        refine Or.inr (Or.inr (Or.inr ⟨σ₁, σ₂, σ₀, σ₃, h1, h2, h0, h3_notI,
          h12_ne, h03_ne, ?_,
          hFlMid _ hfl _ hs1 _ hs0 h1 h0,
          hFlMid _ hfl _ hs1 _ hs3 h1 h3_notI,
          hFlMid _ hfl _ hs2 _ hs0 h2 h0,
          hFlMid _ hfl _ hs2 _ hs3 h2 h3_notI, ?_⟩))
        · dsimp only [flagSet]; rw [Finset.insert_comm σ₂ σ₀, Finset.insert_comm σ₁ σ₀]
        · dsimp only [emitFl]
          simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true]
          rw [hTriOpt, hTriOpt]; rfl
      · 
        refine Or.inr (Or.inl ⟨σ₁, σ₀, σ₂, σ₃, h1, h0, h2, h3_notI,
          h02_ne, h03_ne, h23_ne, ?_,
          hFlMid _ hfl _ hs1 _ hs0 h1 h0,
          hFlMid _ hfl _ hs1 _ hs2 h1 h2,
          hFlMid _ hfl _ hs1 _ hs3 h1 h3_notI, ?_⟩)
        · dsimp only [flagSet]; rw [Finset.insert_comm σ₁ σ₀]
        · dsimp only [emitFl]
          simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true]
          exact hTriOpt _ _ _ _ _ _ _ _ _
      · 
        refine Or.inr (Or.inl ⟨σ₂, σ₀, σ₁, σ₃, h2, h0, h1, h3_notI,
          h01_ne, h03_ne, h13_ne, ?_,
          hFlMid _ hfl _ hs2 _ hs0 h2 h0,
          hFlMid _ hfl _ hs2 _ hs1 h2 h1,
          hFlMid _ hfl _ hs2 _ hs3 h2 h3_notI, ?_⟩)
        · dsimp only [flagSet]; rw [Finset.insert_comm σ₂ σ₀, Finset.insert_comm σ₂ σ₁]
        · dsimp only [emitFl]
          simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true]
          exact hTriOpt _ _ _ _ _ _ _ _ _
      · 
        refine Or.inl ⟨?_, ?_⟩
        · dsimp only [emitFl]
          simp only [List.filter, h0, h1, h2, h3_notI, decide_false, not_false_eq_true]
        · intro s hs; dsimp only [flagSet] at hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl <;> assumption

    
    have hCase22 : ∀ fl ∈ sliceFlagsFinset K_c,
        ∀ a₀ a₁ b₀ b₁ : Finset (Fin K_c.n),
        a₀ ∈ I₀ → a₁ ∈ I₀ → b₀ ∉ I₀ → b₁ ∉ I₀ →
        a₀ ≠ a₁ → b₀ ≠ b₁ →
        ({a₀, a₁, b₀, b₁} : Finset (Finset (Fin K_c.n))) = flagSet fl →
        ∀ hm₀₀ hm₀₁ hm₁₀ hm₁₁,
        emitFl fl = [{mkMid a₀ b₀ hm₀₀, mkMid a₀ b₁ hm₀₁, mkMid a₁ b₁ hm₁₁},
                     {mkMid a₀ b₀ hm₀₀, mkMid a₁ b₀ hm₁₀, mkMid a₁ b₁ hm₁₁}] →
        (a = a₀ ∨ a = a₁) → (b = b₀ ∨ b = b₁) →
        ({a, b} : Finset (Finset (Fin K_c.n))) ⊆ flagSet fl ∧
        (∀ T ∈ emitFl fl, v ∈ T → ∀ u ∈ T, u ≠ v →
          ∃ z ∈ flagSet fl \ {a, b}, Relation.ReflTransGen R_lk u (q z)) ∧
        (∀ x ∈ flagSet fl \ {a, b}, ∀ y ∈ flagSet fl \ {a, b},
          Relation.ReflTransGen R_lk (q x) (q y)) := by
      intro fl hfl a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁ ha01 hb01 hset hm₀₀ hm₀₁ hm₁₀ hm₁₁ hemit ha_or hb_or
      let T₁ : Finset (Fin N_S) := {mkMid a₀ b₀ hm₀₀, mkMid a₀ b₁ hm₀₁, mkMid a₁ b₁ hm₁₁}
      let T₂ : Finset (Fin N_S) := {mkMid a₀ b₀ hm₀₀, mkMid a₁ b₀ hm₁₀, mkMid a₁ b₁ hm₁₁}
      have hT₁_S : T₁ ∈ tris_S := (hMemTrisS T₁).mpr ⟨fl, hfl, by rw [hemit]; simp [T₁]⟩
      have hT₂_S : T₂ ∈ tris_S := (hMemTrisS T₂).mpr ⟨fl, hfl, by rw [hemit]; simp [T₂]⟩
      have hab_sub : ({a, b} : Finset _) ⊆ flagSet fl := by
        rw [← hset, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        refine ⟨?_, ?_⟩
        · rcases ha_or with h | h <;> simp [h]
        · rcases hb_or with h | h <;> simp [h]
      refine ⟨hab_sub, ?_, ?_⟩
      · 
        intro T hT_em hvT u huT huv
        rw [hemit] at hT_em
        rcases ha_or with ha_eq | ha_eq <;> rcases hb_or with hb_eq | hb_eq
        · 
          have ha'_sdiff : a₁ ∈ flagSet fl \ {a, b} := by
            rw [← hset]; refine Finset.mem_sdiff.mpr ⟨by simp, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
            exact ⟨fun h => ha01 (ha_eq.symm.trans h.symm), fun h => hb_nI0 (h ▸ ha₁)⟩
          have hb'_sdiff : b₁ ∈ flagSet fl \ {a, b} := by
            rw [← hset]; refine Finset.mem_sdiff.mpr ⟨by simp, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
            exact ⟨fun h => hb₁ (h ▸ ha_I0), fun h => hb01 (hb_eq.symm.trans h.symm)⟩
          have hm00_v : mkMid a₀ b₀ hm₀₀ = v := by
            rw [← hv_mk]; exact hmkMid_congr ha_eq.symm hb_eq.symm
          have hm01_q : mkMid a₀ b₁ hm₀₁ = q b₁ := by
            have hm' : (a, b₁) ∈ sdMidpointFinset K_c tris_D := ha_eq.symm ▸ hm₀₁
            rw [hq_out b₁ hb₁ hm']; exact hmkMid_congr ha_eq.symm rfl
          have hm10_q : mkMid a₁ b₀ hm₁₀ = q a₁ := by
            have hm' : (a₁, b) ∈ sdMidpointFinset K_c tris_D := hb_eq.symm ▸ hm₁₀
            rw [hq_in a₁ ha₁ hm']; exact hmkMid_congr rfl hb_eq.symm
          have hm11_nev : mkMid a₁ b₁ hm₁₁ ≠ v := by
            intro h; have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
            exact ha01 (ha_eq.symm.trans (Prod.mk.inj hp).1.symm)
          have hqb_nev : q b₁ ≠ v := by
            rw [← hm01_q]; intro h; have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
            exact hb01 (hb_eq.symm.trans (Prod.mk.inj hp).2.symm)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hT_em
          rcases hT_em with rfl | rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton] at huT
            rcases huT with rfl | rfl | rfl
            · exact absurd hm00_v huv
            · exact ⟨b₁, hb'_sdiff, hm01_q ▸ Relation.ReflTransGen.refl⟩
            · refine ⟨b₁, hb'_sdiff, hLStep T₁ hT₁_S ?_ _ ?_ _ ?_ hm11_nev hqb_nev⟩
              · rw [← hm00_v]; simp [T₁]
              · simp [T₁]
              · rw [← hm01_q]; simp [T₁]
          · simp only [Finset.mem_insert, Finset.mem_singleton] at huT
            rcases huT with rfl | rfl | rfl
            · exact absurd hm00_v huv
            · exact ⟨a₁, ha'_sdiff, hm10_q ▸ Relation.ReflTransGen.refl⟩
            · refine ⟨b₁, hb'_sdiff, hLStep T₁ hT₁_S ?_ _ ?_ _ ?_ hm11_nev hqb_nev⟩
              · rw [← hm00_v]; simp [T₁]
              · simp [T₁]
              · rw [← hm01_q]; simp [T₁]
        · 
          have ha'_sdiff : a₁ ∈ flagSet fl \ {a, b} := by
            rw [← hset]; refine Finset.mem_sdiff.mpr ⟨by simp, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
            exact ⟨fun h => ha01 (ha_eq.symm.trans h.symm), fun h => hb_nI0 (h ▸ ha₁)⟩
          have hb'_sdiff : b₀ ∈ flagSet fl \ {a, b} := by
            rw [← hset]; refine Finset.mem_sdiff.mpr ⟨by simp, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
            exact ⟨fun h => hb₀ (h ▸ ha_I0), fun h => hb01 (h.trans hb_eq)⟩
          have hm01_v : mkMid a₀ b₁ hm₀₁ = v := by
            rw [← hv_mk]; exact hmkMid_congr ha_eq.symm hb_eq.symm
          have hm00_q : mkMid a₀ b₀ hm₀₀ = q b₀ := by
            have hm' : (a, b₀) ∈ sdMidpointFinset K_c tris_D := ha_eq.symm ▸ hm₀₀
            rw [hq_out b₀ hb₀ hm']; exact hmkMid_congr ha_eq.symm rfl
          have hm11_q : mkMid a₁ b₁ hm₁₁ = q a₁ := by
            have hm' : (a₁, b) ∈ sdMidpointFinset K_c tris_D := hb_eq.symm ▸ hm₁₁
            rw [hq_in a₁ ha₁ hm']; exact hmkMid_congr rfl hb_eq.symm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hT_em
          rcases hT_em with rfl | rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton] at huT
            rcases huT with rfl | rfl | rfl
            · exact ⟨b₀, hb'_sdiff, hm00_q ▸ Relation.ReflTransGen.refl⟩
            · exact absurd hm01_v huv
            · exact ⟨a₁, ha'_sdiff, hm11_q ▸ Relation.ReflTransGen.refl⟩
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
            rcases hvT with h | h | h
            · have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
              exact hb01 ((Prod.mk.inj hp).2.symm.trans hb_eq)
            · have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
              exact ha01 (ha_eq.symm.trans (Prod.mk.inj hp).1)
            · have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
              exact ha01 (ha_eq.symm.trans (Prod.mk.inj hp).1)
        · 
          have ha'_sdiff : a₀ ∈ flagSet fl \ {a, b} := by
            rw [← hset]; refine Finset.mem_sdiff.mpr ⟨by simp, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
            exact ⟨fun h => ha01 (h.trans ha_eq), fun h => hb_nI0 (h ▸ ha₀)⟩
          have hb'_sdiff : b₁ ∈ flagSet fl \ {a, b} := by
            rw [← hset]; refine Finset.mem_sdiff.mpr ⟨by simp, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
            exact ⟨fun h => hb₁ (h ▸ ha_I0), fun h => hb01 (hb_eq.symm.trans h.symm)⟩
          have hm10_v : mkMid a₁ b₀ hm₁₀ = v := by
            rw [← hv_mk]; exact hmkMid_congr ha_eq.symm hb_eq.symm
          have hm00_q : mkMid a₀ b₀ hm₀₀ = q a₀ := by
            have hm' : (a₀, b) ∈ sdMidpointFinset K_c tris_D := hb_eq.symm ▸ hm₀₀
            rw [hq_in a₀ ha₀ hm']; exact hmkMid_congr rfl hb_eq.symm
          have hm11_q : mkMid a₁ b₁ hm₁₁ = q b₁ := by
            have hm' : (a, b₁) ∈ sdMidpointFinset K_c tris_D := ha_eq.symm ▸ hm₁₁
            rw [hq_out b₁ hb₁ hm']; exact hmkMid_congr ha_eq.symm rfl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hT_em
          rcases hT_em with rfl | rfl
          · exfalso
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
            rcases hvT with h | h | h
            · have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
              exact ha01 ((Prod.mk.inj hp).1.symm.trans ha_eq)
            · have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
              exact ha01 ((Prod.mk.inj hp).1.symm.trans ha_eq)
            · have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
              exact hb01 (hb_eq.symm.trans (Prod.mk.inj hp).2)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at huT
            rcases huT with rfl | rfl | rfl
            · exact ⟨a₀, ha'_sdiff, hm00_q ▸ Relation.ReflTransGen.refl⟩
            · exact absurd hm10_v huv
            · exact ⟨b₁, hb'_sdiff, hm11_q ▸ Relation.ReflTransGen.refl⟩
        · 
          have ha'_sdiff : a₀ ∈ flagSet fl \ {a, b} := by
            rw [← hset]; refine Finset.mem_sdiff.mpr ⟨by simp, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
            exact ⟨fun h => ha01 (h.trans ha_eq), fun h => hb_nI0 (h ▸ ha₀)⟩
          have hb'_sdiff : b₀ ∈ flagSet fl \ {a, b} := by
            rw [← hset]; refine Finset.mem_sdiff.mpr ⟨by simp, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
            exact ⟨fun h => hb₀ (h ▸ ha_I0), fun h => hb01 (h.trans hb_eq)⟩
          have hm11_v : mkMid a₁ b₁ hm₁₁ = v := by
            rw [← hv_mk]; exact hmkMid_congr ha_eq.symm hb_eq.symm
          have hm01_q : mkMid a₀ b₁ hm₀₁ = q a₀ := by
            have hm' : (a₀, b) ∈ sdMidpointFinset K_c tris_D := hb_eq.symm ▸ hm₀₁
            rw [hq_in a₀ ha₀ hm']; exact hmkMid_congr rfl hb_eq.symm
          have hm10_q : mkMid a₁ b₀ hm₁₀ = q b₀ := by
            have hm' : (a, b₀) ∈ sdMidpointFinset K_c tris_D := ha_eq.symm ▸ hm₁₀
            rw [hq_out b₀ hb₀ hm']; exact hmkMid_congr ha_eq.symm rfl
          have hm00_nev : mkMid a₀ b₀ hm₀₀ ≠ v := by
            intro h; have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
            exact ha01 ((Prod.mk.inj hp).1.trans ha_eq)
          have hqa_nev : q a₀ ≠ v := by
            rw [← hm01_q]; intro h; have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
            exact ha01 ((Prod.mk.inj hp).1.trans ha_eq)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hT_em
          rcases hT_em with rfl | rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton] at huT
            rcases huT with rfl | rfl | rfl
            · refine ⟨a₀, ha'_sdiff, hLStep T₁ hT₁_S ?_ _ ?_ _ ?_ hm00_nev hqa_nev⟩
              · rw [← hm11_v]; simp [T₁]
              · simp [T₁]
              · rw [← hm01_q]; simp [T₁]
            · exact ⟨a₀, ha'_sdiff, hm01_q ▸ Relation.ReflTransGen.refl⟩
            · exact absurd hm11_v huv
          · simp only [Finset.mem_insert, Finset.mem_singleton] at huT
            rcases huT with rfl | rfl | rfl
            · refine ⟨a₀, ha'_sdiff, hLStep T₁ hT₁_S ?_ _ ?_ _ ?_ hm00_nev hqa_nev⟩
              · rw [← hm11_v]; simp [T₁]
              · simp [T₁]
              · rw [← hm01_q]; simp [T₁]
            · exact ⟨b₀, hb'_sdiff, hm10_q ▸ Relation.ReflTransGen.refl⟩
            · exact absurd hm11_v huv
      · 
        intro x hx y hy
        rcases ha_or with ha_eq | ha_eq <;> rcases hb_or with hb_eq | hb_eq
        · 
          have hm00_v : mkMid a₀ b₀ hm₀₀ = v := by
            rw [← hv_mk]; exact hmkMid_congr ha_eq.symm hb_eq.symm
          have hm01_q : mkMid a₀ b₁ hm₀₁ = q b₁ := by
            have hm' : (a, b₁) ∈ sdMidpointFinset K_c tris_D := ha_eq.symm ▸ hm₀₁
            rw [hq_out b₁ hb₁ hm']; exact hmkMid_congr ha_eq.symm rfl
          have hm10_q : mkMid a₁ b₀ hm₁₀ = q a₁ := by
            have hm' : (a₁, b) ∈ sdMidpointFinset K_c tris_D := hb_eq.symm ▸ hm₁₀
            rw [hq_in a₁ ha₁ hm']; exact hmkMid_congr rfl hb_eq.symm
          have hm11_nev : mkMid a₁ b₁ hm₁₁ ≠ v := by
            intro h; have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
            exact ha01 (ha_eq.symm.trans (Prod.mk.inj hp).1.symm)
          have hqa_nev : q a₁ ≠ v := by
            rw [← hm10_q]; intro h; have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
            exact ha01 (ha_eq.symm.trans (Prod.mk.inj hp).1.symm)
          have hqb_nev : q b₁ ≠ v := by
            rw [← hm01_q]; intro h; have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
            exact hb01 (hb_eq.symm.trans (Prod.mk.inj hp).2.symm)
          have hab_step : Relation.ReflTransGen R_lk (q a₁) (q b₁) :=
            (hLStep T₂ hT₂_S (by rw [← hm00_v]; simp [T₂]) _ (by rw [← hm10_q]; simp [T₂])
              _ (by simp [T₂]) hqa_nev hm11_nev).trans
              (hLStep T₁ hT₁_S (by rw [← hm00_v]; simp [T₁]) _ (by simp [T₁])
                _ (by rw [← hm01_q]; simp [T₁]) hm11_nev hqb_nev)
          have hsdiff_two : ∀ w ∈ flagSet fl \ {a, b}, w = a₁ ∨ w = b₁ := by
            intro w hw; rw [← hset] at hw; obtain ⟨hwin, hwne⟩ := Finset.mem_sdiff.mp hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwin hwne
            rcases hwin with rfl | rfl | rfl | rfl
            · exact absurd ha_eq.symm (not_or.mp hwne).1
            · exact Or.inl rfl
            · exact absurd hb_eq.symm (not_or.mp hwne).2
            · exact Or.inr rfl
          rcases hsdiff_two x hx with rfl | rfl <;> rcases hsdiff_two y hy with rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact hab_step
          · exact hRTlk_symm hab_step
          · exact Relation.ReflTransGen.refl
        · 
          have hm01_v : mkMid a₀ b₁ hm₀₁ = v := by
            rw [← hv_mk]; exact hmkMid_congr ha_eq.symm hb_eq.symm
          have hm00_q : mkMid a₀ b₀ hm₀₀ = q b₀ := by
            have hm' : (a, b₀) ∈ sdMidpointFinset K_c tris_D := ha_eq.symm ▸ hm₀₀
            rw [hq_out b₀ hb₀ hm']; exact hmkMid_congr ha_eq.symm rfl
          have hm11_q : mkMid a₁ b₁ hm₁₁ = q a₁ := by
            have hm' : (a₁, b) ∈ sdMidpointFinset K_c tris_D := hb_eq.symm ▸ hm₁₁
            rw [hq_in a₁ ha₁ hm']; exact hmkMid_congr rfl hb_eq.symm
          have hqa_nev : q a₁ ≠ v := by
            rw [← hm11_q]; intro h; have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
            exact ha01 (ha_eq.symm.trans (Prod.mk.inj hp).1.symm)
          have hqb_nev : q b₀ ≠ v := by
            rw [← hm00_q]; intro h; have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
            exact hb01 ((Prod.mk.inj hp).2.trans hb_eq)
          have hab_step : Relation.ReflTransGen R_lk (q a₁) (q b₀) :=
            hLStep T₁ hT₁_S (by rw [← hm01_v]; simp [T₁]) _ (by rw [← hm11_q]; simp [T₁])
              _ (by rw [← hm00_q]; simp [T₁]) hqa_nev hqb_nev
          have hsdiff_two : ∀ w ∈ flagSet fl \ {a, b}, w = a₁ ∨ w = b₀ := by
            intro w hw; rw [← hset] at hw; obtain ⟨hwin, hwne⟩ := Finset.mem_sdiff.mp hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwin hwne
            rcases hwin with rfl | rfl | rfl | rfl
            · exact absurd ha_eq.symm (not_or.mp hwne).1
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hb_eq.symm (not_or.mp hwne).2
          rcases hsdiff_two x hx with rfl | rfl <;> rcases hsdiff_two y hy with rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact hab_step
          · exact hRTlk_symm hab_step
          · exact Relation.ReflTransGen.refl
        · 
          have hm10_v : mkMid a₁ b₀ hm₁₀ = v := by
            rw [← hv_mk]; exact hmkMid_congr ha_eq.symm hb_eq.symm
          have hm00_q : mkMid a₀ b₀ hm₀₀ = q a₀ := by
            have hm' : (a₀, b) ∈ sdMidpointFinset K_c tris_D := hb_eq.symm ▸ hm₀₀
            rw [hq_in a₀ ha₀ hm']; exact hmkMid_congr rfl hb_eq.symm
          have hm11_q : mkMid a₁ b₁ hm₁₁ = q b₁ := by
            have hm' : (a, b₁) ∈ sdMidpointFinset K_c tris_D := ha_eq.symm ▸ hm₁₁
            rw [hq_out b₁ hb₁ hm']; exact hmkMid_congr ha_eq.symm rfl
          have hqa_nev : q a₀ ≠ v := by
            rw [← hm00_q]; intro h; have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
            exact ha01 ((Prod.mk.inj hp).1.trans ha_eq)
          have hqb_nev : q b₁ ≠ v := by
            rw [← hm11_q]; intro h; have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
            exact hb01 (hb_eq.symm.trans (Prod.mk.inj hp).2.symm)
          have hab_step : Relation.ReflTransGen R_lk (q a₀) (q b₁) :=
            hLStep T₂ hT₂_S (by rw [← hm10_v]; simp [T₂]) _ (by rw [← hm00_q]; simp [T₂])
              _ (by rw [← hm11_q]; simp [T₂]) hqa_nev hqb_nev
          have hsdiff_two : ∀ w ∈ flagSet fl \ {a, b}, w = a₀ ∨ w = b₁ := by
            intro w hw; rw [← hset] at hw; obtain ⟨hwin, hwne⟩ := Finset.mem_sdiff.mp hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwin hwne
            rcases hwin with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd ha_eq.symm (not_or.mp hwne).1
            · exact absurd hb_eq.symm (not_or.mp hwne).2
            · exact Or.inr rfl
          rcases hsdiff_two x hx with rfl | rfl <;> rcases hsdiff_two y hy with rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact hab_step
          · exact hRTlk_symm hab_step
          · exact Relation.ReflTransGen.refl
        · 
          have hm11_v : mkMid a₁ b₁ hm₁₁ = v := by
            rw [← hv_mk]; exact hmkMid_congr ha_eq.symm hb_eq.symm
          have hm01_q : mkMid a₀ b₁ hm₀₁ = q a₀ := by
            have hm' : (a₀, b) ∈ sdMidpointFinset K_c tris_D := hb_eq.symm ▸ hm₀₁
            rw [hq_in a₀ ha₀ hm']; exact hmkMid_congr rfl hb_eq.symm
          have hm10_q : mkMid a₁ b₀ hm₁₀ = q b₀ := by
            have hm' : (a, b₀) ∈ sdMidpointFinset K_c tris_D := ha_eq.symm ▸ hm₁₀
            rw [hq_out b₀ hb₀ hm']; exact hmkMid_congr ha_eq.symm rfl
          have hm00_nev : mkMid a₀ b₀ hm₀₀ ≠ v := by
            intro h; have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
            exact ha01 ((Prod.mk.inj hp).1.trans ha_eq)
          have hqa_nev : q a₀ ≠ v := by
            rw [← hm01_q]; intro h; have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
            exact ha01 ((Prod.mk.inj hp).1.trans ha_eq)
          have hqb_nev : q b₀ ≠ v := by
            rw [← hm10_q]; intro h; have hp := congrArg pOf h; rw [hpOf_mkMid] at hp
            exact hb01 ((Prod.mk.inj hp).2.trans hb_eq)
          have hab_step : Relation.ReflTransGen R_lk (q a₀) (q b₀) :=
            (hLStep T₁ hT₁_S (by rw [← hm11_v]; simp [T₁]) _ (by rw [← hm01_q]; simp [T₁])
              _ (by simp [T₁]) hqa_nev hm00_nev).trans
              (hLStep T₂ hT₂_S (by rw [← hm11_v]; simp [T₂]) _ (by simp [T₂])
                _ (by rw [← hm10_q]; simp [T₂]) hm00_nev hqb_nev)
          have hsdiff_two : ∀ w ∈ flagSet fl \ {a, b}, w = a₀ ∨ w = b₀ := by
            intro w hw; rw [← hset] at hw; obtain ⟨hwin, hwne⟩ := Finset.mem_sdiff.mp hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwin hwne
            rcases hwin with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd ha_eq.symm (not_or.mp hwne).1
            · exact Or.inr rfl
            · exact absurd hb_eq.symm (not_or.mp hwne).2
          rcases hsdiff_two x hx with rfl | rfl <;> rcases hsdiff_two y hy with rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact hab_step
          · exact hRTlk_symm hab_step
          · exact Relation.ReflTransGen.refl

    
    have hClaim4A : ∀ u ∈ lkVerts, ∃ fl ∈ sliceFlagsFinset K_c,
        ({a, b} : Finset (Finset (Fin K_c.n))) ⊆ flagSet fl ∧
        ∃ z ∈ flagSet fl \ {a, b}, Relation.ReflTransGen R_lk u (q z) := by
      intro u hu
      obtain ⟨_, s, hs_lk, hu_s⟩ := Finset.mem_filter.mp hu
      rcases List.mem_map.mp hs_lk with ⟨T, hT_filt, rfl⟩
      rw [List.mem_filter] at hT_filt
      have hT_S : T ∈ tris_S := hT_filt.1
      have hvT : v ∈ T := of_decide_eq_true hT_filt.2
      obtain ⟨huT, huv_s⟩ := Finset.mem_sdiff.mp hu_s
      have huv : u ≠ v := fun h => huv_s (Finset.mem_singleton.mpr h)
      obtain ⟨fl, hfl, hT_em⟩ := (hMemTrisS T).mp hT_S
      rcases hFlSplit fl hfl with ⟨hemit, _⟩ |
        ⟨a₀, b₀, b₁, b₂, ha₀, hb₀, hb₁, hb₂, _, _, _, hset, hm₀, hm₁, hm₂, hemit⟩ |
        ⟨a₀, a₁, a₂, b₀, ha₀, ha₁, ha₂, hb₀, _, _, _, hset, hm₀, hm₁, hm₂, hemit⟩ |
        ⟨a₀, a₁, b₀, b₁, ha₀, ha₁, hb₀, hb₁, ha01, hb01, hset, hm₀₀, hm₀₁, hm₁₀, hm₁₁, hemit⟩
      · rw [hemit] at hT_em; simp at hT_em
      · 
        rw [hemit, List.mem_singleton] at hT_em
        subst hT_em
        have hv_pair : a = a₀ ∧ (b = b₀ ∨ b = b₁ ∨ b = b₂) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
          rcases hvT with h | h | h
          · have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf h.symm))
            exact ⟨hp.1.symm, Or.inl hp.2.symm⟩
          · have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf h.symm))
            exact ⟨hp.1.symm, Or.inr (Or.inl hp.2.symm)⟩
          · have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf h.symm))
            exact ⟨hp.1.symm, Or.inr (Or.inr hp.2.symm)⟩
        have hab_sub : ({a, b} : Finset _) ⊆ flagSet fl := by
          rw [← hset, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          refine ⟨by simp [hv_pair.1], ?_⟩
          rcases hv_pair.2 with h | h | h <;> simp [h]
        refine ⟨fl, hfl, hab_sub, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at huT
        have hOutHelper : ∀ (bi : Finset (Fin K_c.n)) (hbi_nI : bi ∉ I₀)
            (hbi_fl : bi ∈ flagSet fl) (hm_i : (a₀, bi) ∈ sdMidpointFinset K_c tris_D),
            u = mkMid a₀ bi hm_i →
            ∃ z ∈ flagSet fl \ {a, b}, Relation.ReflTransGen R_lk u (q z) := by
          intro bi hbi_nI hbi_fl hm_i hu_eq
          have hbi_neb : bi ≠ b := fun h => huv (by
            rw [hu_eq, ← hv_mk]; exact hmkMid_congr hv_pair.1.symm h)
          have hbi_nea : bi ≠ a := fun h => hbi_nI (h ▸ ha_I0)
          have hm_abi : (a, bi) ∈ sdMidpointFinset K_c tris_D := hv_pair.1.symm ▸ hm_i
          have hq_bi : u = q bi := by
            rw [hu_eq, hq_out bi hbi_nI hm_abi]; exact hmkMid_congr hv_pair.1.symm rfl
          exact ⟨bi, Finset.mem_sdiff.mpr ⟨hbi_fl, by
            simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
            exact ⟨hbi_nea, hbi_neb⟩⟩, hq_bi ▸ Relation.ReflTransGen.refl⟩
        rcases huT with hu_eq | hu_eq | hu_eq
        · exact hOutHelper b₀ hb₀ (by rw [← hset]; simp) hm₀ hu_eq
        · exact hOutHelper b₁ hb₁ (by rw [← hset]; simp) hm₁ hu_eq
        · exact hOutHelper b₂ hb₂ (by rw [← hset]; simp) hm₂ hu_eq
      · 
        rw [hemit, List.mem_singleton] at hT_em
        subst hT_em
        have hv_pair : b = b₀ ∧ (a = a₀ ∨ a = a₁ ∨ a = a₂) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
          rcases hvT with h | h | h
          · have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf h.symm))
            exact ⟨hp.2.symm, Or.inl hp.1.symm⟩
          · have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf h.symm))
            exact ⟨hp.2.symm, Or.inr (Or.inl hp.1.symm)⟩
          · have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf h.symm))
            exact ⟨hp.2.symm, Or.inr (Or.inr hp.1.symm)⟩
        have hab_sub : ({a, b} : Finset _) ⊆ flagSet fl := by
          rw [← hset, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          refine ⟨?_, by simp [hv_pair.1]⟩
          rcases hv_pair.2 with h | h | h <;> simp [h]
        refine ⟨fl, hfl, hab_sub, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at huT
        have hInHelper : ∀ (ai : Finset (Fin K_c.n)) (hai_I : ai ∈ I₀)
            (hai_fl : ai ∈ flagSet fl) (hm_i : (ai, b₀) ∈ sdMidpointFinset K_c tris_D),
            u = mkMid ai b₀ hm_i →
            ∃ z ∈ flagSet fl \ {a, b}, Relation.ReflTransGen R_lk u (q z) := by
          intro ai hai_I hai_fl hm_i hu_eq
          have hai_nea : ai ≠ a := fun h => huv (by
            rw [hu_eq, ← hv_mk]; exact hmkMid_congr h hv_pair.1.symm)
          have hai_neb : ai ≠ b := fun h => hb_nI0 (h ▸ hai_I)
          have hm_aib : (ai, b) ∈ sdMidpointFinset K_c tris_D := hv_pair.1.symm ▸ hm_i
          have hq_ai : u = q ai := by
            rw [hu_eq, hq_in ai hai_I hm_aib]; exact hmkMid_congr rfl hv_pair.1.symm
          exact ⟨ai, Finset.mem_sdiff.mpr ⟨hai_fl, by
            simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg
            exact ⟨hai_nea, hai_neb⟩⟩, hq_ai ▸ Relation.ReflTransGen.refl⟩
        rcases huT with hu_eq | hu_eq | hu_eq
        · exact hInHelper a₀ ha₀ (by rw [← hset]; simp) hm₀ hu_eq
        · exact hInHelper a₁ ha₁ (by rw [← hset]; simp) hm₁ hu_eq
        · exact hInHelper a₂ ha₂ (by rw [← hset]; simp) hm₂ hu_eq
      · 
        have hv_ab : (a = a₀ ∨ a = a₁) ∧ (b = b₀ ∨ b = b₁) := by
          have hT_em' := hT_em
          rw [hemit] at hT_em'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hT_em'
          rcases hT_em' with rfl | rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
            rcases hvT with h | h | h
            · have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf h.symm))
              exact ⟨Or.inl hp.1.symm, Or.inl hp.2.symm⟩
            · have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf h.symm))
              exact ⟨Or.inl hp.1.symm, Or.inr hp.2.symm⟩
            · have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf h.symm))
              exact ⟨Or.inr hp.1.symm, Or.inr hp.2.symm⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
            rcases hvT with h | h | h
            · have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf h.symm))
              exact ⟨Or.inl hp.1.symm, Or.inl hp.2.symm⟩
            · have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf h.symm))
              exact ⟨Or.inr hp.1.symm, Or.inl hp.2.symm⟩
            · have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf h.symm))
              exact ⟨Or.inr hp.1.symm, Or.inr hp.2.symm⟩
        obtain ⟨hab_sub, h4A_22, _⟩ := hCase22 fl hfl a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁ ha01 hb01 hset
          hm₀₀ hm₀₁ hm₁₀ hm₁₁ hemit hv_ab.1 hv_ab.2
        exact ⟨fl, hfl, hab_sub, h4A_22 T hT_em hvT u huT huv⟩

    
    have hClaim4B : ∀ x y : Finset (Fin K_c.n),
        (∃ fl ∈ sliceFlagsFinset K_c,
          ({a, b} : Finset (Finset (Fin K_c.n))) ⊆ flagSet fl ∧
          x ∈ flagSet fl \ {a, b} ∧ y ∈ flagSet fl \ {a, b}) →
        Relation.ReflTransGen R_lk (q x) (q y) := by
      rintro x y ⟨fl, hfl, hab_sub, hx_s, hy_s⟩
      have ha_fl : a ∈ flagSet fl := hab_sub (Finset.mem_insert_self _ _)
      have hb_fl : b ∈ flagSet fl :=
        hab_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases hFlSplit fl hfl with ⟨_, hnone⟩ |
        ⟨a₀, b₀, b₁, b₂, ha₀, hb₀, hb₁, hb₂, _, _, _, hset, hm₀, hm₁, hm₂, hemit⟩ |
        ⟨a₀, a₁, a₂, b₀, ha₀, ha₁, ha₂, hb₀, _, _, _, hset, hm₀, hm₁, hm₂, hemit⟩ |
        ⟨a₀, a₁, b₀, b₁, ha₀, ha₁, hb₀, hb₁, ha01, hb01, hset, hm₀₀, hm₀₁, hm₁₀, hm₁₁, hemit⟩
      · exact absurd ha_I0 (hnone a ha_fl)
      · 
        let T₀ : Finset (Fin N_S) := {mkMid a₀ b₀ hm₀, mkMid a₀ b₁ hm₁, mkMid a₀ b₂ hm₂}
        have hT₀_S : T₀ ∈ tris_S := (hMemTrisS T₀).mpr ⟨fl, hfl, by rw [hemit]; simp [T₀]⟩
        have ha_eq : a = a₀ := by
          rw [← hset] at ha_fl
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_fl
          rcases ha_fl with rfl | h | h | h
          · rfl
          · exact absurd (h ▸ ha_I0) hb₀
          · exact absurd (h ▸ ha_I0) hb₁
          · exact absurd (h ▸ ha_I0) hb₂
        have hb_or : b = b₀ ∨ b = b₁ ∨ b = b₂ := by
          rw [← hset] at hb_fl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_fl
          rcases hb_fl with h | h | h | h
          · exact absurd (h ▸ ha₀) hb_nI0
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have hvT₀ : v ∈ T₀ := by
          rcases hb_or with hb_eq | hb_eq | hb_eq
          · have hv' : mkMid a₀ b₀ hm₀ = v := by
              rw [← hv_mk]; exact hmkMid_congr ha_eq.symm hb_eq.symm
            rw [← hv']; simp [T₀]
          · have hv' : mkMid a₀ b₁ hm₁ = v := by
              rw [← hv_mk]; exact hmkMid_congr ha_eq.symm hb_eq.symm
            rw [← hv']; simp [T₀]
          · have hv' : mkMid a₀ b₂ hm₂ = v := by
              rw [← hv_mk]; exact hmkMid_congr ha_eq.symm hb_eq.symm
            rw [← hv']; simp [T₀]
        have hMemQ : ∀ w ∈ flagSet fl \ {a, b}, q w ∈ T₀ ∧ q w ≠ v := by
          intro w hw
          obtain ⟨hw_in, hw_ne⟩ := Finset.mem_sdiff.mp hw
          rw [← hset] at hw_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in hw_ne
          push_neg at hw_ne
          rcases hw_in with h | hw_eq | hw_eq | hw_eq
          · exact absurd (h.trans ha_eq.symm) hw_ne.1
          · rw [hw_eq] at hw_ne ⊢
            have hm' : (a, b₀) ∈ sdMidpointFinset K_c tris_D := ha_eq.symm ▸ hm₀
            have hq_eq : q b₀ = mkMid a₀ b₀ hm₀ := by
              rw [hq_out b₀ hb₀ hm']; exact hmkMid_congr ha_eq rfl
            refine ⟨hq_eq ▸ by simp [T₀], fun hv_eq => hw_ne.2 ?_⟩
            have hp := congrArg pOf (hq_eq.symm.trans hv_eq); rw [hpOf_mkMid] at hp
            exact (Prod.mk.inj hp).2
          · rw [hw_eq] at hw_ne ⊢
            have hm' : (a, b₁) ∈ sdMidpointFinset K_c tris_D := ha_eq.symm ▸ hm₁
            have hq_eq : q b₁ = mkMid a₀ b₁ hm₁ := by
              rw [hq_out b₁ hb₁ hm']; exact hmkMid_congr ha_eq rfl
            refine ⟨hq_eq ▸ by simp [T₀], fun hv_eq => hw_ne.2 ?_⟩
            have hp := congrArg pOf (hq_eq.symm.trans hv_eq); rw [hpOf_mkMid] at hp
            exact (Prod.mk.inj hp).2
          · rw [hw_eq] at hw_ne ⊢
            have hm' : (a, b₂) ∈ sdMidpointFinset K_c tris_D := ha_eq.symm ▸ hm₂
            have hq_eq : q b₂ = mkMid a₀ b₂ hm₂ := by
              rw [hq_out b₂ hb₂ hm']; exact hmkMid_congr ha_eq rfl
            refine ⟨hq_eq ▸ by simp [T₀], fun hv_eq => hw_ne.2 ?_⟩
            have hp := congrArg pOf (hq_eq.symm.trans hv_eq); rw [hpOf_mkMid] at hp
            exact (Prod.mk.inj hp).2
        exact hLStep T₀ hT₀_S hvT₀ (q x) (hMemQ x hx_s).1 (q y) (hMemQ y hy_s).1
          (hMemQ x hx_s).2 (hMemQ y hy_s).2
      · 
        let T₀ : Finset (Fin N_S) := {mkMid a₀ b₀ hm₀, mkMid a₁ b₀ hm₁, mkMid a₂ b₀ hm₂}
        have hT₀_S : T₀ ∈ tris_S := (hMemTrisS T₀).mpr ⟨fl, hfl, by rw [hemit]; simp [T₀]⟩
        have hb_eq : b = b₀ := by
          rw [← hset] at hb_fl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_fl
          rcases hb_fl with h | h | h | rfl
          · exact absurd (h ▸ ha₀) hb_nI0
          · exact absurd (h ▸ ha₁) hb_nI0
          · exact absurd (h ▸ ha₂) hb_nI0
          · rfl
        have ha_or : a = a₀ ∨ a = a₁ ∨ a = a₂ := by
          rw [← hset] at ha_fl
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_fl
          rcases ha_fl with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact absurd (h ▸ ha_I0) hb₀
        have hvT₀ : v ∈ T₀ := by
          rcases ha_or with ha_eq | ha_eq | ha_eq
          · have hv' : mkMid a₀ b₀ hm₀ = v := by
              rw [← hv_mk]; exact hmkMid_congr ha_eq.symm hb_eq.symm
            rw [← hv']; simp [T₀]
          · have hv' : mkMid a₁ b₀ hm₁ = v := by
              rw [← hv_mk]; exact hmkMid_congr ha_eq.symm hb_eq.symm
            rw [← hv']; simp [T₀]
          · have hv' : mkMid a₂ b₀ hm₂ = v := by
              rw [← hv_mk]; exact hmkMid_congr ha_eq.symm hb_eq.symm
            rw [← hv']; simp [T₀]
        have hMemQ : ∀ w ∈ flagSet fl \ {a, b}, q w ∈ T₀ ∧ q w ≠ v := by
          intro w hw
          obtain ⟨hw_in, hw_ne⟩ := Finset.mem_sdiff.mp hw
          rw [← hset] at hw_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in hw_ne
          push_neg at hw_ne
          rcases hw_in with hw_eq | hw_eq | hw_eq | h
          · rw [hw_eq] at hw_ne ⊢
            have hm' : (a₀, b) ∈ sdMidpointFinset K_c tris_D := hb_eq.symm ▸ hm₀
            have hq_eq : q a₀ = mkMid a₀ b₀ hm₀ := by
              rw [hq_in a₀ ha₀ hm']; exact hmkMid_congr rfl hb_eq
            refine ⟨hq_eq ▸ by simp [T₀], fun hv_eq => hw_ne.1 ?_⟩
            have hp := congrArg pOf (hq_eq.symm.trans hv_eq); rw [hpOf_mkMid] at hp
            exact (Prod.mk.inj hp).1
          · rw [hw_eq] at hw_ne ⊢
            have hm' : (a₁, b) ∈ sdMidpointFinset K_c tris_D := hb_eq.symm ▸ hm₁
            have hq_eq : q a₁ = mkMid a₁ b₀ hm₁ := by
              rw [hq_in a₁ ha₁ hm']; exact hmkMid_congr rfl hb_eq
            refine ⟨hq_eq ▸ by simp [T₀], fun hv_eq => hw_ne.1 ?_⟩
            have hp := congrArg pOf (hq_eq.symm.trans hv_eq); rw [hpOf_mkMid] at hp
            exact (Prod.mk.inj hp).1
          · rw [hw_eq] at hw_ne ⊢
            have hm' : (a₂, b) ∈ sdMidpointFinset K_c tris_D := hb_eq.symm ▸ hm₂
            have hq_eq : q a₂ = mkMid a₂ b₀ hm₂ := by
              rw [hq_in a₂ ha₂ hm']; exact hmkMid_congr rfl hb_eq
            refine ⟨hq_eq ▸ by simp [T₀], fun hv_eq => hw_ne.1 ?_⟩
            have hp := congrArg pOf (hq_eq.symm.trans hv_eq); rw [hpOf_mkMid] at hp
            exact (Prod.mk.inj hp).1
          · exact absurd (h.trans hb_eq.symm) hw_ne.2
        exact hLStep T₀ hT₀_S hvT₀ (q x) (hMemQ x hx_s).1 (q y) (hMemQ y hy_s).1
          (hMemQ x hx_s).2 (hMemQ y hy_s).2
      · 
        have ha_or : a = a₀ ∨ a = a₁ := by
          rw [← hset] at ha_fl
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_fl
          rcases ha_fl with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (h ▸ ha_I0) hb₀
          · exact absurd (h ▸ ha_I0) hb₁
        have hb_or : b = b₀ ∨ b = b₁ := by
          rw [← hset] at hb_fl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_fl
          rcases hb_fl with h | h | h | h
          · exact absurd (h ▸ ha₀) hb_nI0
          · exact absurd (h ▸ ha₁) hb_nI0
          · exact Or.inl h
          · exact Or.inr h
        exact (hCase22 fl hfl a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁ ha01 hb01 hset
          hm₀₀ hm₀₁ hm₁₀ hm₁₁ hemit ha_or hb_or).2.2 x hx_s y hy_s

    have hLiftFlagWalk : ∀ x y : Finset (Fin K_c.n),
        Relation.ReflTransGen (fun x' y' =>
          ∃ fl ∈ sliceFlagsFinset K_c,
            ({a, b} : Finset (Finset (Fin K_c.n))) ⊆ flagSet fl ∧
            x' ∈ flagSet fl \ {a, b} ∧ y' ∈ flagSet fl \ {a, b}) x y →
        Relation.ReflTransGen R_lk (q x) (q y) := by
      intro x y hw
      induction hw with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih => exact ih.trans (hClaim4B _ _ hst)
    refine ⟨hLkNonempty, fun u₁ hu₁ u₂ hu₂ => ?_⟩
    change Relation.ReflTransGen R_lk u₁ u₂
    obtain ⟨fl₁, hfl₁, hsub₁, z₁, hz₁, hu₁_z₁⟩ := hClaim4A u₁ hu₁
    obtain ⟨fl₂, hfl₂, hsub₂, z₂, hz₂, hu₂_z₂⟩ := hClaim4A u₂ hu₂
    have hqWalk := hLiftFlagWalk z₁ z₂ (hFlagConnV fl₁ hfl₁ fl₂ hfl₂ hsub₁ hsub₂ z₁ hz₁ z₂ hz₂)
    exact hu₁_z₁.trans (hqWalk.trans (hRTlk_symm hu₂_z₂))

  
  
  
  have hLkVertInfo : ∀ u ∈ lkVerts,
      u ≠ v ∧
      ({v, u} : Finset (Fin N_S)) ∈ surf2Edges N_S tris_S ∧
      (lkEdges.filter (fun s => decide (u ∈ s))).length =
        (tris_S.filter (fun f => decide (({v, u} : Finset (Fin N_S)) ⊆ f))).length := by
    intro u hu
    obtain ⟨_, s, hs_lk, hu_s⟩ := Finset.mem_filter.mp hu
    rcases List.mem_map.mp hs_lk with ⟨f₀, hf₀_filt, rfl⟩
    rw [List.mem_filter] at hf₀_filt
    have hf₀_S : f₀ ∈ tris_S := hf₀_filt.1
    have hvf₀ : v ∈ f₀ := of_decide_eq_true hf₀_filt.2
    obtain ⟨huf₀, huv_s⟩ := Finset.mem_sdiff.mp hu_s
    have huv : u ≠ v := fun h => huv_s (Finset.mem_singleton.mpr h)
    have hEdgeMem : ({v, u} : Finset (Fin N_S)) ∈ surf2Edges N_S tris_S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm,
        f₀, hf₀_S, Finset.insert_subset_iff.mpr ⟨hvf₀, Finset.singleton_subset_iff.mpr huf₀⟩⟩
    refine ⟨huv, hEdgeMem, ?_⟩
    dsimp only [lkEdges]
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro f _
    dsimp only [Function.comp_apply]
    have hiff1 : u ∈ f \ {v} ↔ u ∈ f :=
      ⟨fun h => (Finset.mem_sdiff.mp h).1,
       fun h => Finset.mem_sdiff.mpr ⟨h, fun hvs => huv (Finset.mem_singleton.mp hvs)⟩⟩
    have hiff2 : ({v, u} : Finset (Fin N_S)) ⊆ f ↔ v ∈ f ∧ u ∈ f := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    by_cases hvf : v ∈ f <;> by_cases huf : u ∈ f <;> simp [hiff1, hiff2, hvf, huf]

  have hAllDeg12 : ∀ u ∈ lkVerts,
      (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
      (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro u hu
    obtain ⟨_, hEdge, hEq⟩ := hLkVertInfo u hu
    rw [hEq]
    exact hEdgeDeg _ hEdge

  have hIntDeg2 : (¬ ∃ e ∈ surf2BdryEdges N_S tris_S, v ∈ e) →
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro hNoBdry u hu
    rcases hAllDeg12 u hu with h1 | h2
    · exfalso
      obtain ⟨_, hEdge, hEq⟩ := hLkVertInfo u hu
      exact hNoBdry ⟨{v, u}, Finset.mem_filter.mpr ⟨hEdge, hEq ▸ h1⟩, Finset.mem_insert_self _ _⟩
    · exact h2

  have hBdryDegs : (∃ e ∈ surf2BdryEdges N_S tris_S, v ∈ e) →
      (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 := by
    rintro ⟨e₀, he₀, hve₀⟩
    let L₁ := lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)
    let E_bdry := (surf2BdryEdges N_S tris_S).filter (fun e => v ∈ e)
    have hBijL1 : L₁.card = E_bdry.card := by
      refine Finset.card_bij (fun u _ => ({v, u} : Finset (Fin N_S))) ?_ ?_ ?_
      · intro u hu
        obtain ⟨hu_lk, hu_d1⟩ := Finset.mem_filter.mp hu
        obtain ⟨_, hEdge, hEq⟩ := hLkVertInfo u hu_lk
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hEdge, hEq ▸ hu_d1⟩,
          Finset.mem_insert_self _ _⟩
      · intro u₁ hu₁ u₂ _ hEqPair
        have huv₁ : u₁ ≠ v := (hLkVertInfo u₁ (Finset.mem_filter.mp hu₁).1).1
        have hmem : u₁ ∈ ({v, u₂} : Finset (Fin N_S)) := by
          rw [← hEqPair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact absurd rfl huv₁
        · rfl
      · intro e he
        obtain ⟨he_bdry, hve⟩ := Finset.mem_filter.mp he
        obtain ⟨he_edge, he_len1⟩ := Finset.mem_filter.mp he_bdry
        obtain ⟨_, he_c2, f₀, hf₀_S, hef₀⟩ := Finset.mem_filter.mp he_edge
        have hsdiff_c1 : (e \ {v}).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hve)
          rw [Finset.card_singleton] at this; omega
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hsdiff_c1
        have hu_sdiff : u ∈ e \ {v} := hu_eq ▸ Finset.mem_singleton_self u
        obtain ⟨hue, huv_s⟩ := Finset.mem_sdiff.mp hu_sdiff
        have huv : u ≠ v := fun h => huv_s (Finset.mem_singleton.mpr h)
        have hpair : ({v, u} : Finset (Fin N_S)) = e :=
          Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hve, Finset.singleton_subset_iff.mpr hue⟩)
            (by rw [he_c2, Finset.card_pair huv.symm])
        have hu_lk : u ∈ lkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀ \ {v},
            List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀_S, decide_eq_true (hef₀ hve)⟩, rfl⟩,
            Finset.mem_sdiff.mpr ⟨hef₀ hue, huv_s⟩⟩
        have hu_L1 : u ∈ L₁ := by
          refine Finset.mem_filter.mpr ⟨hu_lk, ?_⟩
          rw [(hLkVertInfo u hu_lk).2.2, hpair]; exact he_len1
        exact ⟨u, hu_L1, hpair⟩
    rw [hBijL1]
    
    let a : Finset (Fin K_c.n) := (pOf v).1
    let b : Finset (Fin K_c.n) := (pOf v).2
    have hpOf_v : pOf v = (a, b) := rfl
    have hm_ab : (a, b) ∈ sdMidpointFinset K_c tris_D := hpOf_mem v
    have hv_mk : mkMid a b hm_ab = v := hmkMid_pOf v
    have hTriProps : ∀ f ∈ tris_D,
        f.card = 3 ∧ f ∈ I₀ ∧ ∃ t ∈ K_c.tets, f ⊆ tetFinset t := by
      intro f hf
      have hfc3 : f.card = 3 := hDisk.2.2.1 f hf
      have hfne : f.Nonempty := Finset.card_pos.mp (by omega)
      have hfdisk : f ∈ sdDiskVerts K_c.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfne, f, hf, Finset.Subset.refl f⟩
      have hfnbdry : f ∉ sdBdryVerts K_c.n tris_D := by
        intro hb; rcases (Finset.mem_filter.mp hb).2.2 with ⟨e_D, he_D, hfe_D⟩
        have he2 : e_D.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he_D).1).2.1
        have := Finset.card_le_card hfe_D; omega
      have hftet : ∃ t ∈ K_c.tets, f ⊆ tetFinset t := by
        have hlen := (hFaces f hf).2
        cases hL : K_c.tets.filter (fun t => decide (f ⊆ tetFinset t)) with
        | nil => rw [hL] at hlen; simp at hlen
        | cons t rest =>
          have ht : t ∈ K_c.tets.filter (fun t => decide (f ⊆ tetFinset t)) := by simp [hL]
          rw [List.mem_filter] at ht
          exact ⟨t, ht.1, of_decide_eq_true ht.2⟩
      exact ⟨hfc3, Finset.mem_sdiff.mpr ⟨hfdisk, hfnbdry⟩, hftet⟩
    have hNotI0OfBdry : ∀ s : Finset (Fin K_c.n), s ∈ sdBdryVerts K_c.n tris_D → s ∉ I₀ :=
      fun s hs hI => (Finset.mem_sdiff.mp hI).2 hs
    
    have hShape3 :
        (a ∈ tris_D ∧ b ∈ sdBdryVerts K_c.n tris_D ∧ b.card = 1 ∧ b ⊂ a) ∨
        (a ∈ tris_D ∧ b ∈ sdBdryVerts K_c.n tris_D ∧ b.card = 2 ∧ b ⊂ a) ∨
        (a ∈ I₀ ∧ a.card = 2 ∧ b ∈ sdBdryVerts K_c.n tris_D ∧ b.card = 1 ∧ b ⊂ a) := by
      obtain ⟨σ₀, σ₁, f₀, hf₀, hσ₀_b, hc0, hc1, h01, h1f, hTy⟩ := (hSpec.2 e₀).mp he₀
      rcases hTy with ⟨h₁, h₂, hσ₁_b, he₀_eq⟩ | ⟨h₁, h₂, hσ₁_I, he₀_eq⟩
      · rw [he₀_eq, ← hmkMid_def, ← hmkMid_def] at hve₀
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve₀
        rcases hve₀ with hv_eq | hv_eq
        · have hp := Prod.mk.inj (((hpOf_mkMid _ _ _).symm.trans (congrArg pOf hv_eq.symm)).trans hpOf_v)
          exact Or.inl ⟨hp.1 ▸ hf₀, hp.2 ▸ hσ₀_b, hp.2 ▸ hc0,
            hp.1 ▸ hp.2 ▸ (h01.trans h1f)⟩
        · have hp := Prod.mk.inj (((hpOf_mkMid _ _ _).symm.trans (congrArg pOf hv_eq.symm)).trans hpOf_v)
          exact Or.inr (Or.inl ⟨hp.1 ▸ hf₀, hp.2 ▸ hσ₁_b, hp.2 ▸ hc1,
            hp.1 ▸ hp.2 ▸ h1f⟩)
      · rw [he₀_eq, ← hmkMid_def, ← hmkMid_def] at hve₀
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve₀
        rcases hve₀ with hv_eq | hv_eq
        · have hp := Prod.mk.inj (((hpOf_mkMid _ _ _).symm.trans (congrArg pOf hv_eq.symm)).trans hpOf_v)
          exact Or.inr (Or.inr ⟨hp.1 ▸ hσ₁_I, hp.1 ▸ hc1, hp.2 ▸ hσ₀_b,
            hp.2 ▸ hc0, hp.1 ▸ hp.2 ▸ h01⟩)
        · have hp := Prod.mk.inj (((hpOf_mkMid _ _ _).symm.trans (congrArg pOf hv_eq.symm)).trans hpOf_v)
          exact Or.inl ⟨hp.1 ▸ hf₀, hp.2 ▸ hσ₀_b, hp.2 ▸ hc0,
            hp.1 ▸ hp.2 ▸ (h01.trans h1f)⟩
    rcases hShape3 with ⟨ha_D, hb_b, hb_c1, hba⟩ | ⟨ha_D, hb_b, hb_c2, hba⟩ |
        ⟨ha_I, ha_c2, hb_b, hb_c1, hba⟩
    · 
      obtain ⟨ha_c3, ha_I0, t_a, ht_a, ha_tet⟩ := hTriProps a ha_D
      have hb_comb : b ∈ combSimplices K_c :=
        (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hm_ab).1).2).1
      let S₁ := a \ b
      have hS₁_c2 : S₁.card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card hba.subset
        change (a \ b).card = 2; omega
      have hMidB1_bdry : ∀ y ∈ S₁, insert y b ∈ sdBdryVerts K_c.n tris_D →
          (a, insert y b) ∈ sdMidpointFinset K_c tris_D := by
        intro y hy hy_b
        obtain ⟨hya, hynb⟩ := Finset.mem_sdiff.mp hy
        have hins_sub : insert y b ⊆ a := Finset.insert_subset_iff.mpr ⟨hya, hba.subset⟩
        have hins_ssub : insert y b ⊂ a := Finset.ssubset_iff_subset_ne.mpr
          ⟨hins_sub, fun h => by
            have := congrArg Finset.card h; rw [Finset.card_insert_of_notMem hynb] at this; omega⟩
        have hins_comb : insert y b ∈ combSimplices K_c :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, Finset.mem_insert_self _ _⟩,
            t_a, ht_a, hins_sub.trans ha_tet⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨ha_I0, Finset.mem_sdiff.mpr ⟨hins_comb, hNotI0OfBdry _ hy_b⟩⟩, Or.inr hins_ssub⟩
      have hMidB1_int : ∀ y ∈ S₁, insert y b ∉ sdBdryVerts K_c.n tris_D →
          insert y b ∈ I₀ ∧ (insert y b, b) ∈ sdMidpointFinset K_c tris_D := by
        intro y hy hy_nb
        obtain ⟨hya, hynb⟩ := Finset.mem_sdiff.mp hy
        have hins_disk : insert y b ∈ sdDiskVerts K_c.n tris_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, Finset.mem_insert_self _ _⟩,
            a, ha_D, Finset.insert_subset_iff.mpr ⟨hya, hba.subset⟩⟩
        have hins_I0 : insert y b ∈ I₀ := Finset.mem_sdiff.mpr ⟨hins_disk, hy_nb⟩
        exact ⟨hins_I0, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hins_I0, Finset.mem_sdiff.mpr ⟨hb_comb, hNotI0OfBdry _ hb_b⟩⟩,
          Or.inr (Finset.ssubset_insert hynb)⟩⟩
      rw [← hS₁_c2]
      symm
      refine Finset.card_bij
        (fun y hy => ({v, (if hb_ins : insert y b ∈ sdBdryVerts K_c.n tris_D then
            mkMid a (insert y b) (hMidB1_bdry y hy hb_ins)
          else
            mkMid (insert y b) b (hMidB1_int y hy hb_ins).2)} : Finset (Fin N_S))) ?_ ?_ ?_
      · intro y hy
        obtain ⟨hya, hynb⟩ := Finset.mem_sdiff.mp hy
        have hins_c2 : (insert y b).card = 2 := by rw [Finset.card_insert_of_notMem hynb, hb_c1]
        have hb_ins_ssub : b ⊂ insert y b := Finset.ssubset_insert hynb
        have hins_a_ssub : insert y b ⊂ a := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hya, hba.subset⟩,
           fun h => by have := congrArg Finset.card h; omega⟩
        refine Finset.mem_filter.mpr ⟨(hSpec.2 _).mpr ⟨b, insert y b, a, ha_D, hb_b, hb_c1,
          hins_c2, hb_ins_ssub, hins_a_ssub, ?_⟩, Finset.mem_insert_self _ _⟩
        by_cases hb_ins : insert y b ∈ sdBdryVerts K_c.n tris_D
        · rw [dif_pos hb_ins]
          refine Or.inl ⟨hm_ab, hMidB1_bdry y hy hb_ins, hb_ins, ?_⟩
          rw [← hmkMid_def, ← hmkMid_def, hv_mk]
        · rw [dif_neg hb_ins]
          refine Or.inr ⟨(hMidB1_int y hy hb_ins).2, hm_ab, (hMidB1_int y hy hb_ins).1, ?_⟩
          rw [← hmkMid_def, ← hmkMid_def, hv_mk, Finset.pair_comm]
      · intro y₁ hy₁ y₂ hy₂ hEqEdge
        obtain ⟨_, hynb₁⟩ := Finset.mem_sdiff.mp hy₁
        obtain ⟨_, hynb₂⟩ := Finset.mem_sdiff.mp hy₂
        let w₁ := if hb_ins : insert y₁ b ∈ sdBdryVerts K_c.n tris_D then
            mkMid a (insert y₁ b) (hMidB1_bdry y₁ hy₁ hb_ins)
          else mkMid (insert y₁ b) b (hMidB1_int y₁ hy₁ hb_ins).2
        let w₂ := if hb_ins : insert y₂ b ∈ sdBdryVerts K_c.n tris_D then
            mkMid a (insert y₂ b) (hMidB1_bdry y₂ hy₂ hb_ins)
          else mkMid (insert y₂ b) b (hMidB1_int y₂ hy₂ hb_ins).2
        change ({v, w₁} : Finset (Fin N_S)) = {v, w₂} at hEqEdge
        have hw₁_nev : w₁ ≠ v := by
          dsimp only [w₁]
          by_cases hb1 : insert y₁ b ∈ sdBdryVerts K_c.n tris_D
          · rw [dif_pos hb1]; intro h
            have hp := congrArg pOf h; rw [hpOf_mkMid, hpOf_v] at hp
            have := congrArg Finset.card (Prod.mk.inj hp).2
            rw [Finset.card_insert_of_notMem hynb₁] at this; omega
          · rw [dif_neg hb1]; intro h
            have hp := congrArg pOf h; rw [hpOf_mkMid, hpOf_v] at hp
            have := congrArg Finset.card (Prod.mk.inj hp).1
            rw [Finset.card_insert_of_notMem hynb₁] at this; omega
        have hw12 : w₁ = w₂ := by
          have hm : w₁ ∈ ({v, w₂} : Finset (Fin N_S)) := by
            rw [← hEqEdge]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hw_eq | hw_eq
          · exact absurd hw_eq hw₁_nev
          · exact hw_eq
        have hp12 : pOf w₁ = pOf w₂ := congrArg pOf hw12
        have hins_eq : insert y₁ b = insert y₂ b := by
          dsimp only [w₁, w₂] at hp12
          by_cases hb1 : insert y₁ b ∈ sdBdryVerts K_c.n tris_D <;>
            by_cases hb2 : insert y₂ b ∈ sdBdryVerts K_c.n tris_D
          · rw [dif_pos hb1, dif_pos hb2, hpOf_mkMid, hpOf_mkMid] at hp12
            exact (Prod.mk.inj hp12).2
          · rw [dif_pos hb1, dif_neg hb2, hpOf_mkMid, hpOf_mkMid] at hp12
            have := congrArg Finset.card (Prod.mk.inj hp12).1
            rw [Finset.card_insert_of_notMem hynb₂] at this; omega
          · rw [dif_neg hb1, dif_pos hb2, hpOf_mkMid, hpOf_mkMid] at hp12
            have := congrArg Finset.card (Prod.mk.inj hp12).1
            rw [Finset.card_insert_of_notMem hynb₁] at this; omega
          · rw [dif_neg hb1, dif_neg hb2, hpOf_mkMid, hpOf_mkMid] at hp12
            exact (Prod.mk.inj hp12).1
        have hy₁_mem : y₁ ∈ insert y₂ b := by
          rw [← hins_eq]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert] at hy₁_mem
        rcases hy₁_mem with rfl | h_in_b
        · rfl
        · exact absurd h_in_b hynb₁
      · intro e_S he_S
        obtain ⟨he_bdry, hve_S⟩ := Finset.mem_filter.mp he_S
        obtain ⟨σ₀', σ₁', f', hf'_D, _, _, hc1', h01', h1f', hTy⟩ := (hSpec.2 e_S).mp he_bdry
        have hf'_c3 : f'.card = 3 := hDisk.2.2.1 f' hf'_D
        rcases hTy with ⟨h₁, h₂, hσ₁'_b, he_eq⟩ | ⟨h₁, h₂, hσ₁'_I, he_eq⟩
        · rw [he_eq, ← hmkMid_def, ← hmkMid_def] at hve_S ⊢
          have hv_first : v = mkMid f' σ₀' h₁ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hve_S
            rcases hve_S with h | h
            · exact h
            · exfalso; have hp := congrArg pOf h; rw [hpOf_mkMid, hpOf_v] at hp
              have := congrArg Finset.card (Prod.mk.inj hp).2; omega
          have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf hv_first.symm))
          have hf'_a : f' = a := hp.1
          have hσ₀'_b : σ₀' = b := hp.2
          obtain ⟨y, hy_σ₁', hy_nb⟩ := Finset.exists_of_ssubset (hσ₀'_b ▸ h01')
          have hy_S1 : y ∈ S₁ := Finset.mem_sdiff.mpr ⟨(hf'_a ▸ h1f').subset hy_σ₁', hy_nb⟩
          have hins_eq : insert y b = σ₁' :=
            Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨hy_σ₁', (hσ₀'_b ▸ h01').subset⟩)
              (by rw [hc1', Finset.card_insert_of_notMem hy_nb, hb_c1])
          refine ⟨y, hy_S1, ?_⟩
          rw [dif_pos (hins_eq.symm ▸ hσ₁'_b), hv_first]
          congr 2; exact hmkMid_congr hf'_a.symm hins_eq
        · rw [he_eq, ← hmkMid_def, ← hmkMid_def] at hve_S ⊢
          have hv_second : v = mkMid f' σ₀' h₂ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hve_S
            rcases hve_S with h | h
            · exfalso; have hp := congrArg pOf h; rw [hpOf_mkMid, hpOf_v] at hp
              have := congrArg Finset.card (Prod.mk.inj hp).1; omega
            · exact h
          have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf hv_second.symm))
          have hf'_a : f' = a := hp.1
          have hσ₀'_b : σ₀' = b := hp.2
          obtain ⟨y, hy_σ₁', hy_nb⟩ := Finset.exists_of_ssubset (hσ₀'_b ▸ h01')
          have hy_S1 : y ∈ S₁ := Finset.mem_sdiff.mpr ⟨(hf'_a ▸ h1f').subset hy_σ₁', hy_nb⟩
          have hins_eq : insert y b = σ₁' :=
            Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨hy_σ₁', (hσ₀'_b ▸ h01').subset⟩)
              (by rw [hc1', Finset.card_insert_of_notMem hy_nb, hb_c1])
          have hσ₁'_nb : σ₁' ∉ sdBdryVerts K_c.n tris_D := fun hb_s => hNotI0OfBdry _ hb_s hσ₁'_I
          refine ⟨y, hy_S1, ?_⟩
          rw [dif_neg (hins_eq.symm ▸ hσ₁'_nb), hv_second, Finset.pair_comm]
          congr 1; exact hmkMid_congr hins_eq hσ₀'_b.symm
    · 
      obtain ⟨ha_c3, ha_I0, t_a, ht_a, ha_tet⟩ := hTriProps a ha_D
      rcases (Finset.mem_filter.mp hb_b).2.2 with ⟨e_D, he_D, hb_eD⟩
      have hMidB2 : ∀ x ∈ b,
          ({x} : Finset (Fin K_c.n)) ∈ sdBdryVerts K_c.n tris_D ∧
          (a, ({x} : Finset (Fin K_c.n))) ∈ sdMidpointFinset K_c tris_D := by
        intro x hx
        have hx_sub_b : ({x} : Finset (Fin K_c.n)) ⊆ b := Finset.singleton_subset_iff.mpr hx
        have hx_ssub_b : ({x} : Finset (Fin K_c.n)) ⊂ b := Finset.ssubset_iff_subset_ne.mpr
          ⟨hx_sub_b, fun h => by have := congrArg Finset.card h; rw [Finset.card_singleton] at this; omega⟩
        have hx_bdry : ({x} : Finset (Fin K_c.n)) ∈ sdBdryVerts K_c.n tris_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, Finset.mem_singleton_self x⟩,
            e_D, he_D, hx_sub_b.trans hb_eD⟩
        have hx_comb : ({x} : Finset (Fin K_c.n)) ∈ combSimplices K_c :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, Finset.mem_singleton_self x⟩,
            t_a, ht_a, (hx_sub_b.trans hba.subset).trans ha_tet⟩
        exact ⟨hx_bdry, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨ha_I0, Finset.mem_sdiff.mpr ⟨hx_comb, hNotI0OfBdry _ hx_bdry⟩⟩,
          Or.inr (hx_ssub_b.trans hba)⟩⟩
      rw [← hb_c2]
      symm
      refine Finset.card_bij
        (fun x hx => ({mkMid a {x} (hMidB2 x hx).2, v} : Finset (Fin N_S))) ?_ ?_ ?_
      · intro x hx
        have hx_ssub_b : ({x} : Finset (Fin K_c.n)) ⊂ b := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.singleton_subset_iff.mpr hx,
           fun h => by have := congrArg Finset.card h; rw [Finset.card_singleton] at this; omega⟩
        refine Finset.mem_filter.mpr ⟨(hSpec.2 _).mpr ⟨{x}, b, a, ha_D, (hMidB2 x hx).1,
          Finset.card_singleton x, hb_c2, hx_ssub_b, hba,
          Or.inl ⟨(hMidB2 x hx).2, hm_ab, hb_b, ?_⟩⟩,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        rw [← hmkMid_def, ← hmkMid_def, hv_mk]
      · intro x₁ hx₁ x₂ hx₂ hEqEdge
        have hw₁_nev : mkMid a {x₁} (hMidB2 x₁ hx₁).2 ≠ v := by
          intro h; have hp := congrArg pOf h; rw [hpOf_mkMid, hpOf_v] at hp
          have := congrArg Finset.card (Prod.mk.inj hp).2
          rw [Finset.card_singleton] at this; omega
        have hm : mkMid a {x₁} (hMidB2 x₁ hx₁).2 ∈
            ({mkMid a {x₂} (hMidB2 x₂ hx₂).2, v} : Finset (Fin N_S)) := by
          rw [← hEqEdge]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hEqW | hEqV
        · have hp := congrArg pOf hEqW; rw [hpOf_mkMid, hpOf_mkMid] at hp
          exact Finset.singleton_injective (Prod.mk.inj hp).2
        · exact absurd hEqV hw₁_nev
      · intro e_S he_S
        obtain ⟨he_bdry, hve_S⟩ := Finset.mem_filter.mp he_S
        obtain ⟨σ₀', σ₁', f', _, _, hc0', _, h01', _, hTy⟩ := (hSpec.2 e_S).mp he_bdry
        rcases hTy with ⟨h₁, h₂, _, he_eq⟩ | ⟨h₁, h₂, _, he_eq⟩
        · rw [he_eq, ← hmkMid_def, ← hmkMid_def] at hve_S ⊢
          have hv_second : v = mkMid f' σ₁' h₂ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hve_S
            rcases hve_S with h | h
            · exfalso; have hp := congrArg pOf h; rw [hpOf_mkMid, hpOf_v] at hp
              have := congrArg Finset.card (Prod.mk.inj hp).2; omega
            · exact h
          have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf hv_second.symm))
          have hf'_a : f' = a := hp.1
          have hσ₁'_b : σ₁' = b := hp.2
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc0'
          have hxb : x ∈ b :=
            (hσ₁'_b ▸ h01').subset (hx_eq ▸ Finset.mem_singleton_self x)
          refine ⟨x, hxb, ?_⟩
          rw [hv_second]
          congr 1; exact hmkMid_congr hf'_a.symm hx_eq.symm
        · exfalso
          rw [he_eq, ← hmkMid_def, ← hmkMid_def] at hve_S
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve_S
          rcases hve_S with h | h <;>
            (have hp := congrArg pOf h; rw [hpOf_mkMid, hpOf_v] at hp;
             have := congrArg Finset.card (Prod.mk.inj hp).2; omega)
    · 
      have hb_comb : b ∈ combSimplices K_c :=
        (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hm_ab).1).2).1
      obtain ⟨ha_disk, ha_nbdry⟩ := Finset.mem_sdiff.mp ha_I
      rcases (Finset.mem_filter.mp ha_disk).2.2 with ⟨f_init, hf_init, ha_finit⟩
      have ha_edge : a ∈ surf2Edges K_c.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_c2, f_init, hf_init, ha_finit⟩
      have ha_not_bdryEdge : a ∉ surf2BdryEdges K_c.n tris_D := fun hb_e =>
        ha_nbdry (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pos.mp (by omega), a, hb_e, Finset.Subset.refl a⟩)
      have ha_len2 : (tris_D.filter (fun f => decide (a ⊆ f))).length = 2 := by
        rcases hDisk.2.2.2.1 a ha_edge with h1 | h2
        · exact absurd (Finset.mem_filter.mpr ⟨ha_edge, h1⟩) ha_not_bdryEdge
        · exact h2
      let D_a := (tris_D.filter (fun f => decide (a ⊆ f))).toFinset
      have hDa_c2 : D_a.card = 2 := by
        rw [List.toFinset_card_of_nodup (hDisk.2.1.filter _), ha_len2]
      have hMidB3 : ∀ f ∈ D_a, f ∈ tris_D ∧ a ⊂ f ∧
          (f, b) ∈ sdMidpointFinset K_c tris_D := by
        intro f hf
        have hf_filt := List.mem_toFinset.mp hf
        rw [List.mem_filter] at hf_filt
        have hf_D : f ∈ tris_D := hf_filt.1
        have haf : a ⊆ f := of_decide_eq_true hf_filt.2
        obtain ⟨hf_c3, hf_I0, _⟩ := hTriProps f hf_D
        have haf_ssub : a ⊂ f := Finset.ssubset_iff_subset_ne.mpr
          ⟨haf, fun h => by have := congrArg Finset.card h; omega⟩
        exact ⟨hf_D, haf_ssub, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hf_I0, Finset.mem_sdiff.mpr ⟨hb_comb, hNotI0OfBdry _ hb_b⟩⟩,
          Or.inr (hba.trans haf_ssub)⟩⟩
      rw [← hDa_c2]
      symm
      refine Finset.card_bij
        (fun f hf => ({v, mkMid f b (hMidB3 f hf).2.2} : Finset (Fin N_S))) ?_ ?_ ?_
      · intro f hf
        refine Finset.mem_filter.mpr ⟨(hSpec.2 _).mpr ⟨b, a, f, (hMidB3 f hf).1,
          hb_b, hb_c1, ha_c2, hba, (hMidB3 f hf).2.1,
          Or.inr ⟨hm_ab, (hMidB3 f hf).2.2, ha_I, ?_⟩⟩, Finset.mem_insert_self _ _⟩
        rw [← hmkMid_def, ← hmkMid_def, hv_mk]
      · intro f₁ hf₁ f₂ hf₂ hEqEdge
        have hw₁_nev : mkMid f₁ b (hMidB3 f₁ hf₁).2.2 ≠ v := by
          intro h; have hp := congrArg pOf h; rw [hpOf_mkMid, hpOf_v] at hp
          have := congrArg Finset.card (Prod.mk.inj hp).1
          have := (hTriProps f₁ (hMidB3 f₁ hf₁).1).1; omega
        have hm : mkMid f₁ b (hMidB3 f₁ hf₁).2.2 ∈
            ({v, mkMid f₂ b (hMidB3 f₂ hf₂).2.2} : Finset (Fin N_S)) := by
          rw [← hEqEdge]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hEqV | hEqW
        · exact absurd hEqV hw₁_nev
        · have hp := congrArg pOf hEqW; rw [hpOf_mkMid, hpOf_mkMid] at hp
          exact (Prod.mk.inj hp).1
      · intro e_S he_S
        obtain ⟨he_bdry, hve_S⟩ := Finset.mem_filter.mp he_S
        obtain ⟨σ₀', σ₁', f', hf'_D, _, _, _, _, h1f', hTy⟩ := (hSpec.2 e_S).mp he_bdry
        have hf'_c3 : f'.card = 3 := hDisk.2.2.1 f' hf'_D
        rcases hTy with ⟨h₁, h₂, _, he_eq⟩ | ⟨h₁, h₂, _, he_eq⟩
        · exfalso
          rw [he_eq, ← hmkMid_def, ← hmkMid_def] at hve_S
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve_S
          rcases hve_S with h | h <;>
            (have hp := congrArg pOf h; rw [hpOf_mkMid, hpOf_v] at hp;
             have := congrArg Finset.card (Prod.mk.inj hp).1; omega)
        · rw [he_eq, ← hmkMid_def, ← hmkMid_def] at hve_S ⊢
          have hv_first : v = mkMid σ₁' σ₀' h₁ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hve_S
            rcases hve_S with h | h
            · exact h
            · exfalso; have hp := congrArg pOf h; rw [hpOf_mkMid, hpOf_v] at hp
              have := congrArg Finset.card (Prod.mk.inj hp).1; omega
          have hp := Prod.mk.inj ((hpOf_mkMid _ _ _).symm.trans (congrArg pOf hv_first.symm))
          have hσ₁'_a : σ₁' = a := hp.1
          have hσ₀'_b : σ₀' = b := hp.2
          have hf'_Da : f' ∈ D_a :=
            List.mem_toFinset.mpr (List.mem_filter.mpr
              ⟨hf'_D, decide_eq_true (hσ₁'_a ▸ h1f'.subset)⟩)
          refine ⟨f', hf'_Da, ?_⟩
          rw [hv_first]
          congr 2; exact hmkMid_congr rfl hσ₀'_b.symm

  exact ⟨hConnPart, fun hBdry => ⟨hBdryDegs hBdry, hAllDeg12⟩, hIntDeg2⟩

