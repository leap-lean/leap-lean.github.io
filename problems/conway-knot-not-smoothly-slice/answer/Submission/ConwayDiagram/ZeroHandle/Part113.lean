import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part06
import Submission.ConwayDiagram.ZeroHandle.Part112

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2sh_chordless_link_lid_comb_disk2 : (∀ (N : ℕ) (E_c : Finset (Finset (Fin N))),
      let V_c : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
      E_c.Nonempty →
      (∀ e ∈ E_c, e.card = 2) →
      (∀ u ∈ V_c, ∀ v ∈ V_c,
        Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v) →
      (∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2) →
      ∃ cyc : List (Fin N),
        3 ≤ cyc.length ∧
        cyc.Nodup ∧
        (∀ v : Fin N, v ∈ cyc ↔ v ∈ V_c) ∧
        (∀ k : Fin cyc.length,
          ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin N)) ∈ E_c)) →
    (∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCombDisk2 N tris →
      Surf2DiskF2BoundingAndLinkConst N tris ∧
      ∀ cyc : List (Fin N), IsBdryCycleWalk2 N tris cyc → Surf2BdryCycleSpec N tris cyc) →
    ∀ (M : ZHCombMan3) (X_opp : Finset (Fin M.n)) (u : Fin M.n),
      (M.tets.map zhTetFinset).Nodup →
      (∀ t' ∈ M.tets, (zhTetFinset t').card = 4) →
      u ∈ X_opp →
      let L_u := fc1s1LkTris M u
      IsCombDisk2 M.n L_u →
      (∀ g ∈ L_u, ¬ (g ⊆ X_opp)) →
      (∀ e₀ ∈ surf2Edges M.n L_u, e₀ ∈ surf2BdryEdges M.n L_u ↔ e₀ ⊆ X_opp) →
      (∀ v ∈ surf2Verts M.n L_u,
        (∃ e₀ ∈ surf2BdryEdges M.n L_u, v ∈ e₀) ↔ v ∈ X_opp) →
      let Lid := cut2shLidTris M X_opp u
      IsCombDisk2 (fc1cSdCard M) Lid ∧
      (∀ e_lid : Finset (Fin (fc1cSdCard M)),
        e_lid ∈ surf2BdryEdges (fc1cSdCard M) Lid ↔
          ∃ (g : Finset (Fin M.n)) (u₁ w : Fin M.n)
            (hs2 : ({u, u₁, w} : Finset (Fin M.n)) ∈ fc1cSdFinset M)
            (hs3 : insert u g ∈ fc1cSdFinset M),
            g ∈ L_u ∧
            u₁ ∈ g ∩ X_opp ∧
            w ∈ g \ X_opp ∧
            e_lid = {fc1cSdEquiv M ⟨{u, u₁, w}, hs2⟩, fc1cSdEquiv M ⟨insert u g, hs3⟩}) ∧
      (∀ s₁ s₂ s₃ : Finset (Fin M.n),
        (s₁, s₂, s₃) ∈ cut2shLidFlagFinset M X_opp u →
          s₁ ∩ X_opp = {u} ∧
          ((2 ≤ (s₂ ∩ X_opp).card) →
            ∃ (hs2 : s₂ ∈ fc1cSdFinset M) (hs3 : s₃ ∈ fc1cSdFinset M),
              ({fc1cSdEquiv M ⟨s₂, hs2⟩, fc1cSdEquiv M ⟨s₃, hs3⟩} :
                Finset (Fin (fc1cSdCard M))) ∈
                  surf2BdryEdges (fc1cSdCard M) Lid) ∧
          ((2 ≤ (s₃ ∩ X_opp).card) →
            ∃ hs3 : s₃ ∈ fc1cSdFinset M,
              ∃ e_lid ∈ surf2BdryEdges (fc1cSdCard M) Lid,
                fc1cSdEquiv M ⟨s₃, hs3⟩ ∈ e_lid)) ∧
      (∀ t' ∈ M.tets, u ∈ zhTetFinset t' → 2 ≤ (zhTetFinset t' ∩ X_opp).card →
        ∃ hs3 : zhTetFinset t' ∈ fc1cSdFinset M,
          ∃ e_lid ∈ surf2BdryEdges (fc1cSdCard M) Lid,
            fc1cSdEquiv M ⟨zhTetFinset t', hs3⟩ ∈ e_lid) :=
by
  intro _hTwoReg _hDiskHom M X_opp u _hTetsNodup hTetCard4 hu_opp L_u hDiskL hNoAll hEdgeCh hVertCh Lid
  let Flags := cut2shLidFlagFinset M X_opp u
  let v_sd (s : Finset (Fin M.n)) (hs : s ∈ fc1cSdFinset M) : Fin (fc1cSdCard M) :=
    fc1cSdEquiv M ⟨s, hs⟩
  let simpOf (x : Fin (fc1cSdCard M)) : Finset (Fin M.n) :=
    ((fc1cSdEquiv M).symm x).1
  have hSimpVsd : ∀ (s : Finset (Fin M.n)) (hs : s ∈ fc1cSdFinset M), simpOf (v_sd s hs) = s := by
    intro s hs
    dsimp only [simpOf, v_sd]
    rw [(fc1cSdEquiv M).symm_apply_apply]
  have hSimpMem : ∀ x : Fin (fc1cSdCard M), simpOf x ∈ fc1cSdFinset M :=
    fun x => ((fc1cSdEquiv M).symm x).2
  have hVsdSimp : ∀ (x : Fin (fc1cSdCard M)) (hs : simpOf x ∈ fc1cSdFinset M),
      v_sd (simpOf x) hs = x := by
    intro x hs
    dsimp only [v_sd, simpOf]
    exact (fc1cSdEquiv M).apply_symm_apply x
  have hSimpInj : Function.Injective simpOf := by
    intro x y hxy
    exact (fc1cSdEquiv M).symm.injective (Subtype.ext hxy)
  have hVsdEqIff : ∀ (s₁ s₂ : Finset (Fin M.n)) (h₁ : s₁ ∈ fc1cSdFinset M) (h₂ : s₂ ∈ fc1cSdFinset M),
      v_sd s₁ h₁ = v_sd s₂ h₂ ↔ s₁ = s₂ := by
    intro s₁ s₂ h₁ h₂
    rw [← hSimpInj.eq_iff, hSimpVsd, hSimpVsd]

  
  have hLuUnpack : ∀ g ∈ L_u,
      u ∉ g ∧ g.card = 3 ∧ (insert u g).card = 4 ∧
      (∃ t' ∈ M.tets, u ∈ zhTetFinset t' ∧ insert u g = zhTetFinset t') ∧
      (∀ s : Finset (Fin M.n), u ∈ s → s ⊆ insert u g → s ∈ fc1cSdFinset M) := by
    intro g hg
    have hg_mem : g ∈ (M.tets.filter (fun t => decide (u ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {u}) := hg
    rcases List.mem_map.mp hg_mem with ⟨t', ht'_f, rfl⟩
    have ht' := (List.mem_filter.mp ht'_f).1
    have hu_t' : u ∈ zhTetFinset t' := of_decide_eq_true (List.mem_filter.mp ht'_f).2
    have hu_not : u ∉ zhTetFinset t' \ {u} := by simp
    have hIns : insert u (zhTetFinset t' \ {u}) = zhTetFinset t' := by
      ext z; by_cases hzu : z = u
      · subst hzu; simp [hu_t']
      · simp [hzu]
    have hCard3 : (zhTetFinset t' \ {u}).card = 3 := hDiskL.2.2.1 _ hg
    have hCard4 : (insert u (zhTetFinset t' \ {u})).card = 4 := by
      rw [hIns]; exact hTetCard4 t' ht'
    refine ⟨hu_not, hCard3, hCard4, ⟨t', ht', hu_t', hIns⟩, ?_⟩
    intro s hus hsub
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hus⟩, t', ht', ?_⟩
    rwa [← hIns]

  have hTetToLu : ∀ t' ∈ M.tets, u ∈ zhTetFinset t' →
      zhTetFinset t' \ {u} ∈ L_u ∧ insert u (zhTetFinset t' \ {u}) = zhTetFinset t' := by
    intro t' ht' hu_t'
    refine ⟨List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht', decide_eq_true hu_t'⟩, rfl⟩, ?_⟩
    ext z; by_cases hzu : z = u
    · subst hzu; simp [hu_t']
    · simp [hzu]

  
  have hFlagMemSd : ∀ fl ∈ Flags,
      fl.1 ∈ fc1cSdFinset M ∧ fl.2.1 ∈ fc1cSdFinset M ∧ fl.2.2 ∈ fc1cSdFinset M := by
    intro fl hfl
    have hmem := ((@Finset.mem_filter _ _ _ _ fl).mp hfl).1
    have hs23 := (Finset.mem_product.mp hmem).2
    exact ⟨(Finset.mem_product.mp hmem).1, (Finset.mem_product.mp hs23).1, (Finset.mem_product.mp hs23).2⟩

  have hFlagIff : ∀ s₁ s₂ s₃ : Finset (Fin M.n),
      (s₁, s₂, s₃) ∈ Flags ↔
        ∃ g ∈ L_u, ∃ e₀ : Finset (Fin M.n), ∃ w : Fin M.n,
          e₀ ⊆ g ∧ e₀.card = 2 ∧ w ∈ e₀ ∧ w ∉ X_opp ∧
          s₁ = {u, w} ∧ s₂ = insert u e₀ ∧ s₃ = insert u g := by
    intro s₁ s₂ s₃
    constructor
    · intro hfl
      rcases ((@Finset.mem_filter _ _ _ _ (s₁, s₂, s₃)).mp hfl).2 with
        ⟨hc1, hu1, hnot1, hss12, hss23, t', ht', hs3_eq⟩
      dsimp only at hc1 hu1 hnot1 hss12 hss23 hs3_eq
      have hu2 : u ∈ s₂ := hss12.1 hu1
      have hu3 : u ∈ s₃ := hss23.1 hu2
      have hu_t' : u ∈ zhTetFinset t' := hs3_eq ▸ hu3
      obtain ⟨hg_mem, hIns_g⟩ := hTetToLu t' ht' hu_t'
      set g := zhTetFinset t' \ {u}
      have hs3_ins : s₃ = insert u g := by rw [hs3_eq, ← hIns_g]
      have hc3 : s₃.card = 4 := by rw [hs3_eq]; exact hTetCard4 t' ht'
      have hlt12 : s₁.card < s₂.card := Finset.card_lt_card hss12
      have hlt23 : s₂.card < s₃.card := Finset.card_lt_card hss23
      have hc2 : s₂.card = 3 := by omega
      obtain ⟨w, hw_s1, hw_not⟩ := Finset.not_subset.mp hnot1
      have hwu : w ≠ u := fun h => hw_not (h ▸ hu_opp)
      have hs1_eq : s₁ = {u, w} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz
          rcases Finset.mem_insert.mp hz with hzu | hzw
          · rw [hzu]; exact hu1
          · rw [Finset.mem_singleton.mp hzw]; exact hw_s1
        · rw [hc1, Finset.card_pair hwu.symm]
      set e₀ := s₂.erase u
      have he0_card : e₀.card = 2 := by
        rw [Finset.card_erase_of_mem hu2, hc2]
      have hs2_eq : s₂ = insert u e₀ := (Finset.insert_erase hu2).symm
      have he0_sub : e₀ ⊆ g := by
        intro z hz
        have hz_ne : z ≠ u := (Finset.mem_erase.mp hz).1
        have hz_s3 : z ∈ s₃ := hss23.1 (Finset.erase_subset u s₂ hz)
        rw [hs3_ins] at hz_s3
        exact (Finset.mem_insert.mp hz_s3).resolve_left hz_ne
      have hw_e0 : w ∈ e₀ :=
        Finset.mem_erase.mpr ⟨hwu, hss12.1 hw_s1⟩
      exact ⟨g, hg_mem, e₀, w, he0_sub, he0_card, hw_e0, hw_not, hs1_eq, hs2_eq, hs3_ins⟩
    · rintro ⟨g, hg, e₀, w, he0_sub, he0_card, hw_e0, hw_not, rfl, rfl, rfl⟩
      obtain ⟨hu_not_g, _, hc4, ⟨t', ht', _, hIns_g⟩, hSdOf⟩ := hLuUnpack g hg
      have hu_not_e0 : u ∉ e₀ := fun h => hu_not_g (he0_sub h)
      have hwu : u ≠ w := fun h => hw_not (h ▸ hu_opp)
      have hc1 : ({u, w} : Finset (Fin M.n)).card = 2 := Finset.card_pair hwu
      have hc2 : (insert u e₀).card = 3 := by
        rw [Finset.card_insert_of_notMem hu_not_e0, he0_card]
      have hsub12 : ({u, w} : Finset (Fin M.n)) ⊆ insert u e₀ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with hzu | hzw
        · rw [hzu]; exact Finset.mem_insert_self u e₀
        · rw [Finset.mem_singleton.mp hzw]
          exact Finset.mem_insert_of_mem hw_e0
      have hsub23 : insert u e₀ ⊆ insert u g := Finset.insert_subset_insert u he0_sub
      have hs1_sd : ({u, w} : Finset (Fin M.n)) ∈ fc1cSdFinset M :=
        hSdOf {u, w} (Finset.mem_insert_self u {w}) (Finset.Subset.trans hsub12 hsub23)
      have hs2_sd : insert u e₀ ∈ fc1cSdFinset M :=
        hSdOf (insert u e₀) (Finset.mem_insert_self u e₀) hsub23
      have hs3_sd : insert u g ∈ fc1cSdFinset M :=
        hSdOf (insert u g) (Finset.mem_insert_self u g) Finset.Subset.rfl
      dsimp only [Flags, cut2shLidFlagFinset]
      rw [@Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨hs1_sd, Finset.mem_product.mpr ⟨hs2_sd, hs3_sd⟩⟩,
        hc1, Finset.mem_insert_self u {w}, ?_, ?_, ?_, ⟨t', ht', hIns_g⟩⟩
      · intro hsub_opp
        exact hw_not (hsub_opp (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub12, ?_⟩
        dsimp only; intro hEq; have := congrArg Finset.card hEq; omega
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub23, ?_⟩
        dsimp only; intro hEq; have := congrArg Finset.card hEq; omega

  have hFlagCards : ∀ fl ∈ Flags, fl.1.card = 2 ∧ fl.2.1.card = 3 ∧ fl.2.2.card = 4 := by
    intro fl hfl
    rcases fl with ⟨s₁, s₂, s₃⟩
    obtain ⟨g, hg, e₀, w, he0_sub, he0_card, _, hw_not, rfl, rfl, rfl⟩ := (hFlagIff s₁ s₂ s₃).mp hfl
    obtain ⟨hu_not_g, _, hc4, _, _⟩ := hLuUnpack g hg
    have hu_not_e0 : u ∉ e₀ := fun h => hu_not_g (he0_sub h)
    have hwu : u ≠ w := fun h => hw_not (h ▸ hu_opp)
    exact ⟨Finset.card_pair hwu,
      by rw [Finset.card_insert_of_notMem hu_not_e0, he0_card], hc4⟩

  let flagTri (x : {fl // fl ∈ Flags}) : Finset (Fin (fc1cSdCard M)) :=
    {v_sd x.1.1 (hFlagMemSd x.1 x.2).1,
     v_sd x.1.2.1 (hFlagMemSd x.1 x.2).2.1,
     v_sd x.1.2.2 (hFlagMemSd x.1 x.2).2.2}

  have hLidEq : Lid = Flags.attach.toList.map flagTri := rfl

  have hMemFlagTri : ∀ (x : {fl // fl ∈ Flags}) (z : Fin (fc1cSdCard M)),
      z ∈ flagTri x ↔ simpOf z = x.1.1 ∨ simpOf z = x.1.2.1 ∨ simpOf z = x.1.2.2 := by
    intro x z
    simp only [flagTri, Finset.mem_insert, Finset.mem_singleton,
      ← hSimpInj.eq_iff, hSimpVsd]

  have hFlagTriInj : Function.Injective flagTri := by
    rintro ⟨⟨s₁, s₂, s₃⟩, h⟩ ⟨⟨s'₁, s'₂, s'₃⟩, h'⟩ hEq
    obtain ⟨hc1, hc2, hc3⟩ := hFlagCards (s₁, s₂, s₃) h
    obtain ⟨hc'1, hc'2, hc'3⟩ := hFlagCards (s'₁, s'₂, s'₃) h'
    dsimp only at hc1 hc2 hc3 hc'1 hc'2 hc'3
    have hm1 : v_sd s₁ (hFlagMemSd _ h).1 ∈ flagTri ⟨(s'₁, s'₂, s'₃), h'⟩ := by
      rw [← hEq]; simp [flagTri]
    have hm2 : v_sd s₂ (hFlagMemSd _ h).2.1 ∈ flagTri ⟨(s'₁, s'₂, s'₃), h'⟩ := by
      rw [← hEq]; simp [flagTri]
    have hm3 : v_sd s₃ (hFlagMemSd _ h).2.2 ∈ flagTri ⟨(s'₁, s'₂, s'₃), h'⟩ := by
      rw [← hEq]; simp [flagTri]
    rw [hMemFlagTri, hSimpVsd] at hm1 hm2 hm3
    dsimp only at hm1 hm2 hm3
    have heq1 : s₁ = s'₁ := by
      rcases hm1 with h1 | h2 | h3
      · exact h1
      · exfalso; have := congrArg Finset.card h2; omega
      · exfalso; have := congrArg Finset.card h3; omega
    have heq2 : s₂ = s'₂ := by
      rcases hm2 with h1 | h2 | h3
      · exfalso; have := congrArg Finset.card h1; omega
      · exact h2
      · exfalso; have := congrArg Finset.card h3; omega
    have heq3 : s₃ = s'₃ := by
      rcases hm3 with h1 | h2 | h3
      · exfalso; have := congrArg Finset.card h1; omega
      · exfalso; have := congrArg Finset.card h2; omega
      · exact h3
    exact Subtype.ext (Prod.ext heq1 (Prod.ext heq2 heq3))

  
  have hLidNe : Lid ≠ [] := by
    obtain ⟨g₀, hg₀⟩ := List.exists_mem_of_ne_nil L_u hDiskL.1
    obtain ⟨_, hc3, _, _, _⟩ := hLuUnpack g₀ hg₀
    obtain ⟨w₀, hw₀_g, hw₀_not⟩ := Finset.not_subset.mp (hNoAll g₀ hg₀)
    have hErasePos : 0 < (g₀.erase w₀).card := by
      rw [Finset.card_erase_of_mem hw₀_g, hc3]; omega
    obtain ⟨y₀, hy₀_er⟩ := Finset.card_pos.mp hErasePos
    have hy₀_ne : y₀ ≠ w₀ := (Finset.mem_erase.mp hy₀_er).1
    have hy₀_g : y₀ ∈ g₀ := Finset.erase_subset w₀ g₀ hy₀_er
    have hfl₀ : ({u, w₀}, insert u {w₀, y₀}, insert u g₀) ∈ Flags := by
      refine (hFlagIff _ _ _).mpr ⟨g₀, hg₀, {w₀, y₀}, w₀, ?_, Finset.card_pair hy₀_ne.symm,
        Finset.mem_insert_self _ _, hw₀_not, rfl, rfl, rfl⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzy
      · exact hw₀_g
      · rw [Finset.mem_singleton.mp hzy]; exact hy₀_g
    intro hNil
    rw [hLidEq, List.map_eq_nil_iff] at hNil
    have hIn : (⟨({u, w₀}, insert u {w₀, y₀}, insert u g₀), hfl₀⟩ : {fl // fl ∈ Flags}) ∈
        Flags.attach.toList := Finset.mem_toList.mpr (Finset.mem_attach _ _)
    rw [hNil] at hIn
    exact List.not_mem_nil hIn

  
  have hLidNodup : Lid.Nodup := by
    rw [hLidEq]
    exact Flags.attach.nodup_toList.map hFlagTriInj

  
  have hLidCard3 : ∀ f ∈ Lid, f.card = 3 := by
    intro f hf
    rw [hLidEq] at hf
    rcases List.mem_map.mp hf with ⟨⟨⟨s₁, s₂, s₃⟩, hfl⟩, _, rfl⟩
    obtain ⟨hc1, hc2, hc3⟩ := hFlagCards (s₁, s₂, s₃) hfl
    dsimp only [flagTri] at hc1 hc2 hc3 ⊢
    have h12 : v_sd s₁ (hFlagMemSd _ hfl).1 ≠ v_sd s₂ (hFlagMemSd _ hfl).2.1 := by
      rw [Ne, hVsdEqIff]; intro h; have := congrArg Finset.card h; omega
    have h13 : v_sd s₁ (hFlagMemSd _ hfl).1 ≠ v_sd s₃ (hFlagMemSd _ hfl).2.2 := by
      rw [Ne, hVsdEqIff]; intro h; have := congrArg Finset.card h; omega
    have h23 : v_sd s₂ (hFlagMemSd _ hfl).2.1 ≠ v_sd s₃ (hFlagMemSd _ hfl).2.2 := by
      rw [Ne, hVsdEqIff]; intro h; have := congrArg Finset.card h; omega
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

  
  have hLidFilterCard : ∀ (P : Finset (Fin (fc1cSdCard M)) → Prop) [DecidablePred P]
      (Q : (Finset (Fin M.n) × Finset (Fin M.n) × Finset (Fin M.n)) → Prop) [DecidablePred Q],
      (∀ x : {fl // fl ∈ Flags}, P (flagTri x) ↔ Q x.1) →
      (Lid.filter (fun f => decide (P f))).length = (Flags.filter Q).card := by
    intro P _ Q _ hPQ
    rw [hLidEq, List.filter_map, List.length_map]
    have hCongr : Flags.attach.toList.filter ((fun f => decide (P f)) ∘ flagTri) =
        Flags.attach.toList.filter (fun x => decide (Q x.1)) := by
      refine List.filter_congr (fun x _ => ?_)
      simp only [Function.comp_apply, decide_eq_decide]
      exact hPQ x
    rw [hCongr]
    have hNd : (Flags.attach.toList.filter (fun x => decide (Q x.1))).Nodup :=
      Flags.attach.nodup_toList.filter _
    rw [← List.toFinset_card_of_nodup hNd]
    have hSetEq : (Flags.attach.toList.filter (fun x => decide (Q x.1))).toFinset =
        Flags.attach.filter (fun x => Q x.1) := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList,
        Finset.mem_filter, decide_eq_true_eq]
    rw [hSetEq]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ hEq
      exact Subtype.ext hEq
    · intro b hb
      exact ⟨⟨b, (Finset.mem_filter.mp hb).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩

  
  have hPairMult : ∀ (x y : Fin (fc1cSdCard M)) (fl₀ : Finset (Fin M.n) × Finset (Fin M.n) × Finset (Fin M.n))
      (hfl₀ : fl₀ ∈ Flags),
      x ∈ flagTri ⟨fl₀, hfl₀⟩ →
      y ∈ flagTri ⟨fl₀, hfl₀⟩ →
      (simpOf x).card < (simpOf y).card →
      (((simpOf x).card = 2 ∧ (simpOf y).card = 3 ∧
        (Lid.filter (fun f => decide (({x, y} : Finset _) ⊆ f))).length = 2) ∨
       ((simpOf x).card = 2 ∧ (simpOf y).card = 4 ∧
        (Lid.filter (fun f => decide (({x, y} : Finset _) ⊆ f))).length = 2) ∨
       (∃ g ∈ L_u, ∃ e₀ : Finset (Fin M.n),
        e₀ ⊆ g ∧ e₀.card = 2 ∧ (e₀ \ X_opp).Nonempty ∧
        simpOf x = insert u e₀ ∧ simpOf y = insert u g ∧
        (Lid.filter (fun f => decide (({x, y} : Finset _) ⊆ f))).length = (e₀ \ X_opp).card)) := by
    intro x y ⟨s₁, s₂, s₃⟩ hfl₀ hx_in hy_in hlt
    obtain ⟨g, hg, e₀, w, he0_sub, he0_card, hw_e0, hw_not, rfl, rfl, rfl⟩ :=
      (hFlagIff s₁ s₂ s₃).mp hfl₀
    obtain ⟨hc1, hc2, hc3⟩ := hFlagCards ({u, w}, insert u e₀, insert u g) hfl₀
    rw [hMemFlagTri] at hx_in hy_in
    dsimp only at hx_in hy_in hc1 hc2 hc3
    have hCases : (simpOf x = {u, w} ∧ simpOf y = insert u e₀) ∨
        (simpOf x = {u, w} ∧ simpOf y = insert u g) ∨
        (simpOf x = insert u e₀ ∧ simpOf y = insert u g) := by
      rcases hx_in with hx1 | hx2 | hx3 <;> rcases hy_in with hy1 | hy2 | hy3
      · exfalso; rw [hx1, hy1] at hlt; omega
      · exact Or.inl ⟨hx1, hy2⟩
      · exact Or.inr (Or.inl ⟨hx1, hy3⟩)
      · exfalso; rw [hx2, hy1] at hlt; omega
      · exfalso; rw [hx2, hy2] at hlt; omega
      · exact Or.inr (Or.inr ⟨hx2, hy3⟩)
      · exfalso; rw [hx3, hy1] at hlt; omega
      · exfalso; rw [hx3, hy2] at hlt; omega
      · exfalso; rw [hx3, hy3] at hlt; omega
    rcases hCases with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
    · 
      left
      refine ⟨by rw [hx_eq]; exact hc1, by rw [hy_eq]; exact hc2, ?_⟩
      have hMultEq := hLidFilterCard (fun f => ({x, y} : Finset _) ⊆ f)
        (fun fl => fl.1 = {u, w} ∧ fl.2.1 = insert u e₀) (by
          intro z
          obtain ⟨zc1, zc2, zc3⟩ := hFlagCards z.1 z.2
          rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, hMemFlagTri, hMemFlagTri,
            hx_eq, hy_eq]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, ?_⟩
            · rcases h1 with h | h | h
              · exact h.symm
              · exfalso; have := congrArg Finset.card h; omega
              · exfalso; have := congrArg Finset.card h; omega
            · rcases h2 with h | h | h
              · exfalso; have := congrArg Finset.card h; omega
              · exact h.symm
              · exfalso; have := congrArg Finset.card h; omega
          · rintro ⟨h1, h2⟩
            exact ⟨Or.inl h1.symm, Or.inr (Or.inl h2.symm)⟩)
      rw [hMultEq]
      have he0_edges : e₀ ∈ surf2Edges M.n L_u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0_card, g, hg, he0_sub⟩
      have he0_not_opp : ¬ (e₀ ⊆ X_opp) := fun hsub => hw_not (hsub hw_e0)
      have he0_not_bdry : e₀ ∉ surf2BdryEdges M.n L_u :=
        fun hb => he0_not_opp ((hEdgeCh e₀ he0_edges).mp hb)
      have hLen2 : (L_u.filter (fun g' => decide (e₀ ⊆ g'))).length = 2 := by
        rcases hDiskL.2.2.2.1 e₀ he0_edges with h1 | h2
        · exact False.elim (he0_not_bdry (Finset.mem_filter.mpr ⟨he0_edges, h1⟩))
        · exact h2
      have hCardLu2 : (L_u.toFinset.filter (fun g' => e₀ ⊆ g')).card = 2 := by
        have hSet : L_u.toFinset.filter (fun g' => e₀ ⊆ g') =
            (L_u.filter (fun g' => decide (e₀ ⊆ g'))).toFinset := by
          ext g'; simp [decide_eq_true_eq]
        rw [hSet, List.toFinset_card_of_nodup (hDiskL.2.1.filter _), hLen2]
      rw [← hCardLu2]
      refine (Finset.card_bij (fun g' _ => ({u, w}, insert u e₀, insert u g')) ?_ ?_ ?_).symm
      · intro g' hg'
        rcases Finset.mem_filter.mp hg' with ⟨hg'_in, he0_g'⟩
        exact Finset.mem_filter.mpr ⟨(hFlagIff _ _ _).mpr
          ⟨g', List.mem_toFinset.mp hg'_in, e₀, w, he0_g', he0_card, hw_e0, hw_not, rfl, rfl, rfl⟩,
          rfl, rfl⟩
      · intro g₁ hg₁ g₂ hg₂ hEq
        have hInsEq : insert u g₁ = insert u g₂ := congrArg (fun p => p.2.2) hEq
        have hu1 : u ∉ g₁ := (hLuUnpack g₁ (List.mem_toFinset.mp (Finset.mem_filter.mp hg₁).1)).1
        have hu2 : u ∉ g₂ := (hLuUnpack g₂ (List.mem_toFinset.mp (Finset.mem_filter.mp hg₂).1)).1
        calc g₁ = (insert u g₁).erase u := (Finset.erase_insert hu1).symm
          _ = (insert u g₂).erase u := by rw [hInsEq]
          _ = g₂ := Finset.erase_insert hu2
      · rintro ⟨s'₁, s'₂, s'₃⟩ hb
        rcases Finset.mem_filter.mp hb with ⟨hfl', rfl, rfl⟩
        obtain ⟨g', hg', e'₀, _, he'0_sub, _, _, _, _, hs2_eq, rfl⟩ := (hFlagIff _ _ _).mp hfl'
        have hu_not_e0 : u ∉ e₀ := fun h => (hLuUnpack g hg).1 (he0_sub h)
        have hu_not_e'0 : u ∉ e'₀ := fun h => (hLuUnpack g' hg').1 (he'0_sub h)
        have he0_eq : e₀ = e'₀ := by
          calc e₀ = (insert u e₀).erase u := (Finset.erase_insert hu_not_e0).symm
            _ = (insert u e'₀).erase u := by rw [hs2_eq]
            _ = e'₀ := Finset.erase_insert hu_not_e'0
        refine ⟨g', Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg', he0_eq ▸ he'0_sub⟩, rfl⟩
    · 
      right; left
      refine ⟨by rw [hx_eq]; exact hc1, by rw [hy_eq]; exact hc3, ?_⟩
      have hMultEq := hLidFilterCard (fun f => ({x, y} : Finset _) ⊆ f)
        (fun fl => fl.1 = {u, w} ∧ fl.2.2 = insert u g) (by
          intro z
          obtain ⟨zc1, zc2, zc3⟩ := hFlagCards z.1 z.2
          rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, hMemFlagTri, hMemFlagTri,
            hx_eq, hy_eq]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, ?_⟩
            · rcases h1 with h | h | h
              · exact h.symm
              · exfalso; have := congrArg Finset.card h; omega
              · exfalso; have := congrArg Finset.card h; omega
            · rcases h2 with h | h | h
              · exfalso; have := congrArg Finset.card h; omega
              · exfalso; have := congrArg Finset.card h; omega
              · exact h.symm
          · rintro ⟨h1, h2⟩
            exact ⟨Or.inl h1.symm, Or.inr (Or.inr h2.symm)⟩)
      rw [hMultEq]
      obtain ⟨hu_not_g, hg_card3, _, _, _⟩ := hLuUnpack g hg
      have hw_g : w ∈ g := he0_sub hw_e0
      have hEraseCard : (g.erase w).card = 2 := by
        rw [Finset.card_erase_of_mem hw_g, hg_card3]
      rw [← hEraseCard]
      refine (Finset.card_bij (fun z _ => ({u, w}, insert u {w, z}, insert u g)) ?_ ?_ ?_).symm
      · intro z hz
        have hzw : z ≠ w := (Finset.mem_erase.mp hz).1
        have hz_g : z ∈ g := Finset.erase_subset w g hz
        refine Finset.mem_filter.mpr ⟨(hFlagIff _ _ _).mpr
          ⟨g, hg, {w, z}, w, ?_, Finset.card_pair hzw.symm,
           Finset.mem_insert_self _ _, hw_not, rfl, rfl, rfl⟩, rfl, rfl⟩
        intro a ha
        rcases Finset.mem_insert.mp ha with haw | haz
        · rw [haw]; exact hw_g
        · rw [Finset.mem_singleton.mp haz]; exact hz_g
      · intro z₁ hz₁ z₂ hz₂ hEq
        have hs2Eq : insert u ({w, z₁} : Finset (Fin M.n)) = insert u {w, z₂} :=
          congrArg (fun p => p.2.1) hEq
        have hu_wz1 : u ∉ ({w, z₁} : Finset (Fin M.n)) := by
          intro h
          rcases Finset.mem_insert.mp h with huw | hu_z1
          · exact hu_not_g (huw ▸ hw_g)
          · exact hu_not_g (Finset.erase_subset w g (Finset.mem_singleton.mp hu_z1 ▸ hz₁))
        have hu_wz2 : u ∉ ({w, z₂} : Finset (Fin M.n)) := by
          intro h
          rcases Finset.mem_insert.mp h with huw | hu_z2
          · exact hu_not_g (huw ▸ hw_g)
          · exact hu_not_g (Finset.erase_subset w g (Finset.mem_singleton.mp hu_z2 ▸ hz₂))
        have hwzEq : ({w, z₁} : Finset (Fin M.n)) = {w, z₂} := by
          calc ({w, z₁} : Finset (Fin M.n)) = (insert u ({w, z₁} : Finset (Fin M.n))).erase u :=
              (Finset.erase_insert hu_wz1).symm
            _ = (insert u ({w, z₂} : Finset (Fin M.n))).erase u := by rw [hs2Eq]
            _ = {w, z₂} := Finset.erase_insert hu_wz2
        have hw_z1 : w ∉ ({z₁} : Finset (Fin M.n)) := by
          simp [(Finset.mem_erase.mp hz₁).1.symm]
        have hw_z2 : w ∉ ({z₂} : Finset (Fin M.n)) := by
          simp [(Finset.mem_erase.mp hz₂).1.symm]
        have hzSing : ({z₁} : Finset (Fin M.n)) = {z₂} := by
          calc ({z₁} : Finset (Fin M.n)) = ({w, z₁} : Finset (Fin M.n)).erase w :=
              (Finset.erase_insert hw_z1).symm
            _ = ({w, z₂} : Finset (Fin M.n)).erase w := by rw [hwzEq]
            _ = {z₂} := Finset.erase_insert hw_z2
        exact Finset.singleton_injective hzSing
      · rintro ⟨s'₁, s'₂, s'₃⟩ hb
        rcases Finset.mem_filter.mp hb with ⟨hfl', rfl, rfl⟩
        obtain ⟨g', hg', e'₀, w', he'0_sub, he'0_card, hw'_e0, _, hs1_eq, rfl, hs3_eq⟩ :=
          (hFlagIff _ _ _).mp hfl'
        have hu_not_g' : u ∉ g' := (hLuUnpack g' hg').1
        have hg_eq : g' = g := by
          calc g' = (insert u g').erase u := (Finset.erase_insert hu_not_g').symm
            _ = (insert u g).erase u := by rw [← hs3_eq]
            _ = g := Finset.erase_insert hu_not_g
        rw [hg_eq] at he'0_sub
        have hwu : w ≠ u := fun h => hw_not (h ▸ hu_opp)
        have hw'_u : w' ≠ u := fun h => hu_not_g (h ▸ he'0_sub hw'_e0)
        have hw_eq : w' = w := by
          have hSing : ({w'} : Finset (Fin M.n)) = {w} := by
            calc ({w'} : Finset (Fin M.n)) = ({u, w'} : Finset (Fin M.n)).erase u :=
                (Finset.erase_insert (by simp [hw'_u.symm])).symm
              _ = ({u, w} : Finset (Fin M.n)).erase u := by rw [← hs1_eq]
              _ = {w} := Finset.erase_insert (by simp [hwu.symm])
          exact Finset.singleton_injective hSing
        rw [hw_eq] at hw'_e0
        have hCard1 : (e'₀.erase w).card = 1 := by
          rw [Finset.card_erase_of_mem hw'_e0, he'0_card]
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hCard1
        have hz_mem : z ∈ e'₀.erase w := hz_eq ▸ Finset.mem_singleton_self z
        have hz_g : z ∈ g.erase w :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz_mem).1,
            he'0_sub (Finset.erase_subset w e'₀ hz_mem)⟩
        have he'0_pair : e'₀ = {w, z} := by
          rw [← Finset.insert_erase hw'_e0, hz_eq]
        exact ⟨z, hz_g, by rw [he'0_pair]⟩
    · 
      right; right
      refine ⟨g, hg, e₀, he0_sub, he0_card, ⟨w, Finset.mem_sdiff.mpr ⟨hw_e0, hw_not⟩⟩,
        hx_eq, hy_eq, ?_⟩
      have hMultEq := hLidFilterCard (fun f => ({x, y} : Finset _) ⊆ f)
        (fun fl => fl.2.1 = insert u e₀ ∧ fl.2.2 = insert u g) (by
          intro z
          obtain ⟨zc1, zc2, zc3⟩ := hFlagCards z.1 z.2
          rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, hMemFlagTri, hMemFlagTri,
            hx_eq, hy_eq]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, ?_⟩
            · rcases h1 with h | h | h
              · exfalso; have := congrArg Finset.card h; omega
              · exact h.symm
              · exfalso; have := congrArg Finset.card h; omega
            · rcases h2 with h | h | h
              · exfalso; have := congrArg Finset.card h; omega
              · exfalso; have := congrArg Finset.card h; omega
              · exact h.symm
          · rintro ⟨h1, h2⟩
            exact ⟨Or.inr (Or.inl h1.symm), Or.inr (Or.inr h2.symm)⟩)
      rw [hMultEq]
      obtain ⟨hu_not_g, _, _, _, _⟩ := hLuUnpack g hg
      have hu_not_e0 : u ∉ e₀ := fun h => hu_not_g (he0_sub h)
      refine (Finset.card_bij (fun w' _ => ({u, w'}, insert u e₀, insert u g)) ?_ ?_ ?_).symm
      · intro w' hw'
        rcases Finset.mem_sdiff.mp hw' with ⟨hw'_e0, hw'_not⟩
        exact Finset.mem_filter.mpr ⟨(hFlagIff _ _ _).mpr
          ⟨g, hg, e₀, w', he0_sub, he0_card, hw'_e0, hw'_not, rfl, rfl, rfl⟩, rfl, rfl⟩
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hs1Eq : ({u, w₁} : Finset (Fin M.n)) = {u, w₂} := congrArg Prod.fst hEq
        have hw1_u : u ≠ w₁ := fun h => hu_not_e0 (h ▸ (Finset.mem_sdiff.mp hw₁).1)
        have hw2_u : u ≠ w₂ := fun h => hu_not_e0 (h ▸ (Finset.mem_sdiff.mp hw₂).1)
        have hSing : ({w₁} : Finset (Fin M.n)) = {w₂} := by
          calc ({w₁} : Finset (Fin M.n)) = ({u, w₁} : Finset (Fin M.n)).erase u :=
              (Finset.erase_insert (by simp [hw1_u])).symm
            _ = ({u, w₂} : Finset (Fin M.n)).erase u := by rw [hs1Eq]
            _ = {w₂} := Finset.erase_insert (by simp [hw2_u])
        exact Finset.singleton_injective hSing
      · rintro ⟨s'₁, s'₂, s'₃⟩ hb
        rcases Finset.mem_filter.mp hb with ⟨hfl', rfl, rfl⟩
        obtain ⟨g', hg', e'₀, w', he'0_sub, _, hw'_e0, hw'_not, rfl, hs2_eq, _⟩ :=
          (hFlagIff _ _ _).mp hfl'
        have hu_not_e'0 : u ∉ e'₀ := fun h => (hLuUnpack g' hg').1 (he'0_sub h)
        have he0_eq : e'₀ = e₀ := by
          calc e'₀ = (insert u e'₀).erase u := (Finset.erase_insert hu_not_e'0).symm
            _ = (insert u e₀).erase u := by rw [← hs2_eq]
            _ = e₀ := Finset.erase_insert hu_not_e0
        subst he0_eq
        exact ⟨w', Finset.mem_sdiff.mpr ⟨hw'_e0, hw'_not⟩, rfl⟩

  
  have hEdgeOrdPair : ∀ e_lid ∈ surf2Edges (fc1cSdCard M) Lid,
      ∃ (x y : Fin (fc1cSdCard M)) (fl₀ : Finset (Fin M.n) × Finset (Fin M.n) × Finset (Fin M.n))
        (hfl₀ : fl₀ ∈ Flags),
        e_lid = {x, y} ∧ x ∈ flagTri ⟨fl₀, hfl₀⟩ ∧ y ∈ flagTri ⟨fl₀, hfl₀⟩ ∧
        (simpOf x).card < (simpOf y).card := by
    intro e_lid he_lid
    rcases Finset.mem_filter.mp he_lid with ⟨_, he_card2, f, hf_mem, he_sub⟩
    rw [hLidEq] at hf_mem
    rcases List.mem_map.mp hf_mem with ⟨⟨fl₀, hfl₀⟩, _, rfl⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he_card2
    have ha_in : a ∈ flagTri ⟨fl₀, hfl₀⟩ := he_sub (Finset.mem_insert_self a {b})
    have hb_in : b ∈ flagTri ⟨fl₀, hfl₀⟩ :=
      he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hNeSimp : simpOf a ≠ simpOf b := fun h => hab (hSimpInj h)
    obtain ⟨hc1, hc2, hc3⟩ := hFlagCards fl₀ hfl₀
    have hNeCard : (simpOf a).card ≠ (simpOf b).card := by
      rw [hMemFlagTri] at ha_in hb_in
      dsimp only at ha_in hb_in
      rcases ha_in with ha | ha | ha <;> rcases hb_in with hb | hb | hb
      · exact False.elim (hNeSimp (ha.trans hb.symm))
      · rw [ha, hb]; omega
      · rw [ha, hb]; omega
      · rw [ha, hb]; omega
      · exact False.elim (hNeSimp (ha.trans hb.symm))
      · rw [ha, hb]; omega
      · rw [ha, hb]; omega
      · rw [ha, hb]; omega
      · exact False.elim (hNeSimp (ha.trans hb.symm))
    rcases lt_or_gt_of_ne hNeCard with hlt | hgt
    · exact ⟨a, b, fl₀, hfl₀, rfl, ha_in, hb_in, hlt⟩
    · exact ⟨b, a, fl₀, hfl₀, Finset.pair_comm a b, hb_in, ha_in, hgt⟩

  
  have hLidMult12 : ∀ e_lid ∈ surf2Edges (fc1cSdCard M) Lid,
      (Lid.filter (fun f => decide (e_lid ⊆ f))).length = 1 ∨
      (Lid.filter (fun f => decide (e_lid ⊆ f))).length = 2 := by
    intro e_lid he_lid
    obtain ⟨x, y, fl₀, hfl₀, rfl, hx_in, hy_in, hlt⟩ := hEdgeOrdPair e_lid he_lid
    rcases hPairMult x y fl₀ hfl₀ hx_in hy_in hlt with
      ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨g, _, e₀, _, he0_card, ⟨w, hw⟩, _, _, hEq⟩
    · exact Or.inr h2
    · exact Or.inr h2
    · rw [hEq]
      have h1 : 1 ≤ (e₀ \ X_opp).card := Finset.card_pos.mpr ⟨w, hw⟩
      have h2 : (e₀ \ X_opp).card ≤ 2 :=
        le_trans (Finset.card_le_card Finset.sdiff_subset) (le_of_eq he0_card)
      omega

  
  have hBdryLidIff : ∀ e_lid : Finset (Fin (fc1cSdCard M)),
      e_lid ∈ surf2BdryEdges (fc1cSdCard M) Lid ↔
        ∃ (g : Finset (Fin M.n)) (u₁ w : Fin M.n)
          (hs2 : ({u, u₁, w} : Finset (Fin M.n)) ∈ fc1cSdFinset M)
          (hs3 : insert u g ∈ fc1cSdFinset M),
          g ∈ L_u ∧
          u₁ ∈ g ∩ X_opp ∧
          w ∈ g \ X_opp ∧
          e_lid = {fc1cSdEquiv M ⟨{u, u₁, w}, hs2⟩, fc1cSdEquiv M ⟨insert u g, hs3⟩} := by
    intro e_lid
    constructor
    · intro hb
      rcases Finset.mem_filter.mp hb with ⟨he_lid, hLen1⟩
      obtain ⟨x, y, fl₀, hfl₀, rfl, hx_in, hy_in, hlt⟩ := hEdgeOrdPair e_lid he_lid
      rcases hPairMult x y fl₀ hfl₀ hx_in hy_in hlt with
        ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨g, hg, e₀, he0_sub, he0_card, _, hx_eq, hy_eq, hEq⟩
      · omega
      · omega
      · have hSdiff1 : (e₀ \ X_opp).card = 1 := by omega
        have hSum := Finset.card_sdiff_add_card_inter e₀ X_opp
        have hInter1 : (e₀ ∩ X_opp).card = 1 := by omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hSdiff1
        obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp hInter1
        have hw_mem : w ∈ e₀ \ X_opp := hw_eq ▸ Finset.mem_singleton_self w
        have hu₁_mem : u₁ ∈ e₀ ∩ X_opp := hu₁_eq ▸ Finset.mem_singleton_self u₁
        have he0_pair : e₀ = {u₁, w} := by
          ext z
          by_cases hz : z ∈ X_opp
          · have : z ∈ e₀ ↔ z ∈ e₀ ∩ X_opp := ⟨fun h => Finset.mem_inter.mpr ⟨h, hz⟩,
              fun h => (Finset.mem_inter.mp h).1⟩
            rw [this, hu₁_eq]
            simp only [Finset.mem_singleton, Finset.mem_insert]
            exact ⟨fun h => Or.inl h, fun h => h.resolve_right
              (fun hzw => (Finset.mem_sdiff.mp hw_mem).2 (hzw ▸ hz))⟩
          · have : z ∈ e₀ ↔ z ∈ e₀ \ X_opp := ⟨fun h => Finset.mem_sdiff.mpr ⟨h, hz⟩,
              fun h => (Finset.mem_sdiff.mp h).1⟩
            rw [this, hw_eq]
            simp only [Finset.mem_singleton, Finset.mem_insert]
            exact ⟨fun h => Or.inr h, fun h => h.resolve_left
              (fun hzu => hz (hzu ▸ (Finset.mem_inter.mp hu₁_mem).2))⟩
        have hsx_eq : simpOf x = {u, u₁, w} := by rw [hx_eq, he0_pair]
        have hs2 : ({u, u₁, w} : Finset (Fin M.n)) ∈ fc1cSdFinset M := hsx_eq ▸ hSimpMem x
        have hs3 : insert u g ∈ fc1cSdFinset M := hy_eq ▸ hSimpMem y
        have hx_vsd : x = fc1cSdEquiv M ⟨{u, u₁, w}, hs2⟩ := by
          apply hSimpInj
          rw [hsx_eq, hSimpVsd]
        have hy_vsd : y = fc1cSdEquiv M ⟨insert u g, hs3⟩ := by
          apply hSimpInj
          rw [hy_eq, hSimpVsd]
        exact ⟨g, u₁, w, hs2, hs3, hg,
          Finset.mem_inter.mpr ⟨he0_sub (Finset.mem_inter.mp hu₁_mem).1,
            (Finset.mem_inter.mp hu₁_mem).2⟩,
          Finset.mem_sdiff.mpr ⟨he0_sub (Finset.mem_sdiff.mp hw_mem).1,
            (Finset.mem_sdiff.mp hw_mem).2⟩,
          by rw [← hx_vsd, ← hy_vsd]⟩
    · rintro ⟨g, u₁, w, hs2, hs3, hg, hu₁_g, hw_g, rfl⟩
      rcases Finset.mem_inter.mp hu₁_g with ⟨hu₁_in, hu₁_opp⟩
      rcases Finset.mem_sdiff.mp hw_g with ⟨hw_in, hw_not⟩
      have hu₁_ne_w : u₁ ≠ w := fun h => hw_not (h ▸ hu₁_opp)
      have he0_sub : ({u₁, w} : Finset (Fin M.n)) ⊆ g := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzw
        · exact hu₁_in
        · rw [Finset.mem_singleton.mp hzw]; exact hw_in
      have hfl₀ : ({u, w}, {u, u₁, w}, insert u g) ∈ Flags :=
        (hFlagIff _ _ _).mpr ⟨g, hg, {u₁, w}, w, he0_sub, Finset.card_pair hu₁_ne_w,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self w), hw_not, rfl, rfl, rfl⟩
      obtain ⟨_, hc2, hc3⟩ := hFlagCards ({u, w}, {u, u₁, w}, insert u g) hfl₀
      dsimp only at hc2 hc3
      set x := v_sd {u, u₁, w} hs2
      set y := v_sd (insert u g) hs3
      have hx_in : x ∈ flagTri ⟨({u, w}, {u, u₁, w}, insert u g), hfl₀⟩ := by
        rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inl rfl)
      have hy_in : y ∈ flagTri ⟨({u, w}, {u, u₁, w}, insert u g), hfl₀⟩ := by
        rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inr rfl)
      have hxy_ne : x ≠ y := by
        intro hEq
        have := congrArg (fun z => (simpOf z).card) hEq
        rw [hSimpVsd, hSimpVsd] at this
        omega
      have he_edges : ({x, y} : Finset _) ∈ surf2Edges (fc1cSdCard M) Lid := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hxy_ne,
          flagTri ⟨({u, w}, {u, u₁, w}, insert u g), hfl₀⟩, ?_, ?_⟩
        · rw [hLidEq]
          exact List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
        · exact Finset.insert_subset_iff.mpr ⟨hx_in, Finset.singleton_subset_iff.mpr hy_in⟩
      have hlt : (simpOf x).card < (simpOf y).card := by
        rw [hSimpVsd, hSimpVsd]; omega
      refine Finset.mem_filter.mpr ⟨he_edges, ?_⟩
      rcases hPairMult x y _ hfl₀ hx_in hy_in hlt with
        ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩ | ⟨g', hg', e'₀, he'0_sub, _, _, hx_eq, _, hEq⟩
      · rw [hSimpVsd] at hbad; omega
      · rw [hSimpVsd] at hbad; omega
      · rw [hEq]
        have hu_not_g : u ∉ g := (hLuUnpack g hg).1
        have hu_not_e0 : u ∉ ({u₁, w} : Finset _) := fun h => hu_not_g (he0_sub h)
        have hu_not_e'0 : u ∉ e'₀ := fun h => (hLuUnpack g' hg').1 (he'0_sub h)
        have he'0_eq : e'₀ = {u₁, w} := by
          calc e'₀ = (insert u e'₀).erase u := (Finset.erase_insert hu_not_e'0).symm
            _ = (simpOf x).erase u := by rw [← hx_eq]
            _ = (insert u ({u₁, w} : Finset _)).erase u := by rw [hSimpVsd]
            _ = {u₁, w} := Finset.erase_insert hu_not_e0
        rw [he'0_eq]
        have hSdiff : ({u₁, w} : Finset _) \ X_opp = {w} := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hz⟩
            · exact False.elim (hz hu₁_opp)
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, hw_not⟩
        rw [hSdiff, Finset.card_singleton]
  
  have hFlagProps : ∀ s₁ s₂ s₃ : Finset (Fin M.n),
      (s₁, s₂, s₃) ∈ Flags →
        s₁ ∩ X_opp = {u} ∧
        ((2 ≤ (s₂ ∩ X_opp).card) →
          ∃ (hs2 : s₂ ∈ fc1cSdFinset M) (hs3 : s₃ ∈ fc1cSdFinset M),
            ({fc1cSdEquiv M ⟨s₂, hs2⟩, fc1cSdEquiv M ⟨s₃, hs3⟩} :
              Finset (Fin (fc1cSdCard M))) ∈
                surf2BdryEdges (fc1cSdCard M) Lid) ∧
        ((2 ≤ (s₃ ∩ X_opp).card) →
          ∃ hs3 : s₃ ∈ fc1cSdFinset M,
            ∃ e_lid ∈ surf2BdryEdges (fc1cSdCard M) Lid,
              fc1cSdEquiv M ⟨s₃, hs3⟩ ∈ e_lid) := by
    intro s₁ s₂ s₃ hfl
    obtain ⟨hs1_sd, hs2_sd, hs3_sd⟩ := hFlagMemSd (s₁, s₂, s₃) hfl
    obtain ⟨g, hg, e₀, w, he0_sub, he0_card, hw_e0, hw_not, rfl, rfl, rfl⟩ :=
      (hFlagIff s₁ s₂ s₃).mp hfl
    dsimp only at hs1_sd hs2_sd hs3_sd
    obtain ⟨hu_not_g, _, _, _, hSdOf⟩ := hLuUnpack g hg
    have hu_not_e0 : u ∉ e₀ := fun h => hu_not_g (he0_sub h)
    refine ⟨?_, ?_, ?_⟩
    · ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · rfl
        · exact False.elim (hw_not hz)
      · rintro rfl
        exact ⟨Or.inl rfl, hu_opp⟩
    · intro hCard2
      have hInterEq : insert u e₀ ∩ X_opp = insert u (e₀ ∩ X_opp) := by
        ext z; by_cases hzu : z = u
        · subst hzu; simp [hu_opp]
        · simp [hzu]
      have hu_not_inter : u ∉ e₀ ∩ X_opp := fun h => hu_not_e0 (Finset.mem_inter.mp h).1
      rw [hInterEq, Finset.card_insert_of_notMem hu_not_inter] at hCard2
      obtain ⟨u₁, hu₁_e0⟩ := Finset.card_pos.mp (by omega : 0 < (e₀ ∩ X_opp).card)
      rcases Finset.mem_inter.mp hu₁_e0 with ⟨hu₁_in, hu₁_opp⟩
      have hu₁_ne_w : u₁ ≠ w := fun h => hw_not (h ▸ hu₁_opp)
      have he0_eq : e₀ = {u₁, w} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzw
          · exact hu₁_in
          · rw [Finset.mem_singleton.mp hzw]; exact hw_e0
        · rw [he0_card, Finset.card_pair hu₁_ne_w]
      subst he0_eq
      exact ⟨hs2_sd, hs3_sd, (hBdryLidIff _).mpr ⟨g, u₁, w, hs2_sd, hs3_sd, hg,
        Finset.mem_inter.mpr ⟨he0_sub (Finset.mem_insert_self u₁ {w}), hu₁_opp⟩,
        Finset.mem_sdiff.mpr ⟨he0_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)), hw_not⟩,
        rfl⟩⟩
    · intro hCard3
      have hInterEq : insert u g ∩ X_opp = insert u (g ∩ X_opp) := by
        ext z; by_cases hzu : z = u
        · subst hzu; simp [hu_opp]
        · simp [hzu]
      have hu_not_inter : u ∉ g ∩ X_opp := fun h => hu_not_g (Finset.mem_inter.mp h).1
      rw [hInterEq, Finset.card_insert_of_notMem hu_not_inter] at hCard3
      obtain ⟨u₁, hu₁_g⟩ := Finset.card_pos.mp (by omega : 0 < (g ∩ X_opp).card)
      have hw_g : w ∈ g \ X_opp := Finset.mem_sdiff.mpr ⟨he0_sub hw_e0, hw_not⟩
      have hs2' : ({u, u₁, w} : Finset (Fin M.n)) ∈ fc1cSdFinset M := by
        refine hSdOf {u, u₁, w} (Finset.mem_insert_self u _) ?_
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_insert_self z g
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hu₁_g).1
        · exact Finset.mem_insert_of_mem (he0_sub hw_e0)
      exact ⟨hs3_sd, {fc1cSdEquiv M ⟨{u, u₁, w}, hs2'⟩, fc1cSdEquiv M ⟨insert u g, hs3_sd⟩},
        (hBdryLidIff _).mpr ⟨g, u₁, w, hs2', hs3_sd, hg, hu₁_g, hw_g, rfl⟩,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

  
  have hTetBdry : ∀ t' ∈ M.tets, u ∈ zhTetFinset t' → 2 ≤ (zhTetFinset t' ∩ X_opp).card →
      ∃ hs3 : zhTetFinset t' ∈ fc1cSdFinset M,
        ∃ e_lid ∈ surf2BdryEdges (fc1cSdCard M) Lid,
          fc1cSdEquiv M ⟨zhTetFinset t', hs3⟩ ∈ e_lid := by
    intro t' ht' hu_t' hCard
    obtain ⟨hg, hIns_g⟩ := hTetToLu t' ht' hu_t'
    set g := zhTetFinset t' \ {u}
    obtain ⟨hu_not_g, _, _, _, hSdOf⟩ := hLuUnpack g hg
    obtain ⟨w, hw_in, hw_not⟩ := Finset.not_subset.mp (hNoAll g hg)
    have hInterEq : insert u g ∩ X_opp = insert u (g ∩ X_opp) := by
      ext z; by_cases hzu : z = u
      · subst hzu; simp [hu_opp]
      · simp [hzu]
    have hu_not_inter : u ∉ g ∩ X_opp := fun h => hu_not_g (Finset.mem_inter.mp h).1
    rw [← hIns_g, hInterEq, Finset.card_insert_of_notMem hu_not_inter] at hCard
    obtain ⟨u₁, hu₁_g⟩ := Finset.card_pos.mp (by omega : 0 < (g ∩ X_opp).card)
    have hs3_g : insert u g ∈ fc1cSdFinset M :=
      hSdOf (insert u g) (Finset.mem_insert_self u g) Finset.Subset.rfl
    have hs3 : zhTetFinset t' ∈ fc1cSdFinset M := hIns_g ▸ hs3_g
    have hs2 : ({u, u₁, w} : Finset (Fin M.n)) ∈ fc1cSdFinset M := by
      refine hSdOf {u, u₁, w} (Finset.mem_insert_self u _) ?_
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_insert_self z g
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hu₁_g).1
      · exact Finset.mem_insert_of_mem hw_in
    refine ⟨hs3, {fc1cSdEquiv M ⟨{u, u₁, w}, hs2⟩, fc1cSdEquiv M ⟨insert u g, hs3_g⟩},
      (hBdryLidIff _).mpr ⟨g, u₁, w, hs2, hs3_g, hg, hu₁_g,
        Finset.mem_sdiff.mpr ⟨hw_in, hw_not⟩, rfl⟩, ?_⟩
    have hEqV : fc1cSdEquiv M ⟨zhTetFinset t', hs3⟩ = fc1cSdEquiv M ⟨insert u g, hs3_g⟩ :=
      congrArg (fc1cSdEquiv M) (Subtype.ext hIns_g.symm)
    rw [hEqV]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

  
  have hSymmRTG : ∀ {α : Type} {r : α → α → Prop},
      (∀ a b, r a b → r b a) →
      ∀ {a b}, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := by
    intro α r hsym a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hsym _ _ hstep)) ih

  
  have hLkDegUniv : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (v : Fin N),
      let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun x => ∃ s ∈ lkEdges, x ∈ s)
      (∀ x : Fin N, x ∈ lkVerts ↔ x ≠ v ∧ ({v, x} : Finset (Fin N)) ∈ surf2Edges N tris) ∧
      (∀ x : Fin N, x ≠ v →
        (lkEdges.filter (fun s => decide (x ∈ s))).length =
          (tris.filter (fun f => decide (({v, x} : Finset (Fin N)) ⊆ f))).length) := by
    intro N tris v lkEdges lkVerts
    refine ⟨?_, ?_⟩
    · intro x
      constructor
      · intro hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨s, hs_lk, hx_s⟩
        rcases List.mem_map.mp hs_lk with ⟨f, hf_flt, rfl⟩
        have hf_mem := (List.mem_filter.mp hf_flt).1
        have hv_f : v ∈ f := of_decide_eq_true (List.mem_filter.mp hf_flt).2
        rcases Finset.mem_sdiff.mp hx_s with ⟨hx_f, hx_nv⟩
        have hxv : x ≠ v := fun h => hx_nv (Finset.mem_singleton.mpr h)
        refine ⟨hxv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hxv.symm,
          f, hf_mem, ?_⟩⟩
        exact Finset.insert_subset_iff.mpr ⟨hv_f, Finset.singleton_subset_iff.mpr hx_f⟩
      · rintro ⟨hxv, he⟩
        rcases Finset.mem_filter.mp he with ⟨_, _, f, hf_mem, hsub⟩
        have hv_f : v ∈ f := hsub (Finset.mem_insert_self v {x})
        have hx_f : x ∈ f := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v},
          List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_mem, decide_eq_true hv_f⟩, rfl⟩,
          Finset.mem_sdiff.mpr ⟨hx_f, fun h => hxv (Finset.mem_singleton.mp h)⟩⟩
    · intro x hxv
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      refine congrArg List.length (List.filter_congr (fun f _ => ?_))
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
        Finset.mem_sdiff, Finset.mem_singleton, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hxv⟩, h.1⟩⟩

  
  have hLkValid : ∀ v ∈ surf2Verts (fc1cSdCard M) Lid,
      let lkEdges := (Lid.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun x => ∃ s ∈ lkEdges, x ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges (fc1cSdCard M) Lid, v ∈ e) →
        (lkVerts.filter (fun x => (lkEdges.filter (fun s => decide (x ∈ s))).length = 1)).card = 2 ∧
        ∀ x ∈ lkVerts,
          (lkEdges.filter (fun s => decide (x ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (x ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges (fc1cSdCard M) Lid, v ∈ e) →
        ∀ x ∈ lkVerts, (lkEdges.filter (fun s => decide (x ∈ s))).length = 2) := by
    intro v hv_vert lkEdges lkVerts
    obtain ⟨hMemLkV, hLenLkE⟩ := hLkDegUniv (fc1cSdCard M) Lid v
    have hDeg12 : ∀ x ∈ lkVerts,
        (lkEdges.filter (fun s => decide (x ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (x ∈ s))).length = 2 := by
      intro x hx
      obtain ⟨hxv, he_vx⟩ := (hMemLkV x).mp hx
      rw [hLenLkE x hxv]
      exact hLidMult12 {v, x} he_vx

    
    have hLkConn : IsSimpleGraphConn lkVerts lkEdges := by
      let lkAdj (a b : Fin (fc1cSdCard M)) : Prop := ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s
      have hLkSym : ∀ a b, lkAdj a b → lkAdj b a := by
        rintro a b ⟨s, hs, ha, hb⟩; exact ⟨s, hs, hb, ha⟩
      have hTriToLk : ∀ (fl : Finset (Fin M.n) × Finset (Fin M.n) × Finset (Fin M.n))
          (hfl : fl ∈ Flags) (a b : Fin (fc1cSdCard M)),
          v ∈ flagTri ⟨fl, hfl⟩ → a ∈ flagTri ⟨fl, hfl⟩ → b ∈ flagTri ⟨fl, hfl⟩ →
          a ≠ v → b ≠ v → lkAdj a b := by
        intro fl hfl a b hv_f ha_f hb_f hav hbv
        have hf_lid : flagTri ⟨fl, hfl⟩ ∈ Lid := by
          rw [hLidEq]
          exact List.mem_map.mpr ⟨⟨fl, hfl⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
        exact ⟨flagTri ⟨fl, hfl⟩ \ {v},
          List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hf_lid, decide_eq_true hv_f⟩, rfl⟩,
          Finset.mem_sdiff.mpr ⟨ha_f, fun h => hav (Finset.mem_singleton.mp h)⟩,
          Finset.mem_sdiff.mpr ⟨hb_f, fun h => hbv (Finset.mem_singleton.mp h)⟩⟩
      have hUnpackLkV : ∀ x ∈ lkVerts,
          ∃ (fl : Finset (Fin M.n) × Finset (Fin M.n) × Finset (Fin M.n)) (hfl : fl ∈ Flags),
            v ∈ flagTri ⟨fl, hfl⟩ ∧ x ∈ flagTri ⟨fl, hfl⟩ ∧ x ≠ v := by
        intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨s, hs_lk, hx_s⟩
        rcases List.mem_map.mp hs_lk with ⟨f, hf_flt, rfl⟩
        have hf_mem := (List.mem_filter.mp hf_flt).1
        have hv_f : v ∈ f := of_decide_eq_true (List.mem_filter.mp hf_flt).2
        rw [hLidEq] at hf_mem
        rcases List.mem_map.mp hf_mem with ⟨⟨fl, hfl⟩, _, rfl⟩
        rcases Finset.mem_sdiff.mp hx_s with ⟨hx_f, hx_nv⟩
        exact ⟨fl, hfl, hv_f, hx_f, fun h => hx_nv (Finset.mem_singleton.mpr h)⟩

      rcases (Finset.mem_filter.mp hv_vert).2 with ⟨f₀, hf₀_mem, hv_f₀⟩
      rw [hLidEq] at hf₀_mem
      rcases List.mem_map.mp hf₀_mem with ⟨⟨⟨s₁_0, s₂_0, s₃_0⟩, hfl₀⟩, _, rfl⟩
      obtain ⟨g₀, hg₀, e₀_0, w₀, he0_0_sub, he0_0_card, hw₀_e0, hw₀_not, rfl, rfl, rfl⟩ :=
        (hFlagIff s₁_0 s₂_0 s₃_0).mp hfl₀
      have hv_cases := (hMemFlagTri ⟨({u, w₀}, insert u e₀_0, insert u g₀), hfl₀⟩ v).mp hv_f₀
      dsimp only at hv_cases
      rcases hv_cases with hv_c2 | hv_c3 | hv_c4
      · 
        have hv_card2 : (simpOf v).card = 2 := by
          rw [hv_c2]; exact (hFlagCards _ hfl₀).1
        have hw₀_V0 : w₀ ∈ surf2Verts M.n L_u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₀, hg₀, he0_0_sub hw₀_e0⟩
        let lkE_w := (L_u.filter (fun g => decide (w₀ ∈ g))).map (fun g => g \ {w₀})
        let lkV_w := Finset.univ.filter (fun z => ∃ c ∈ lkE_w, z ∈ c)
        have hConn_w : IsSimpleGraphConn lkV_w lkE_w := (hDiskL.2.2.2.2.1 w₀ hw₀_V0).1
        have hSd_uwz : ∀ z ∈ lkV_w, ({u, w₀, z} : Finset (Fin M.n)) ∈ fc1cSdFinset M := by
          intro z hz
          rcases (Finset.mem_filter.mp hz).2 with ⟨c, hc_lk, hz_c⟩
          rcases List.mem_map.mp hc_lk with ⟨g, hg_flt, rfl⟩
          have hg := (List.mem_filter.mp hg_flt).1
          have hw_g : w₀ ∈ g := of_decide_eq_true (List.mem_filter.mp hg_flt).2
          have hz_g : z ∈ g := (Finset.mem_sdiff.mp hz_c).1
          refine (hLuUnpack g hg).2.2.2.2 {u, w₀, z} (Finset.mem_insert_self u _) ?_
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ha1 | ha2 | ha3
          · rw [ha1]; exact Finset.mem_insert_self u g
          · rw [ha2]; exact Finset.mem_insert_of_mem hw_g
          · rw [ha3]; exact Finset.mem_insert_of_mem hz_g
        have hStep_x : ∀ x ∈ lkVerts, ∃ (z : Fin M.n) (hz : z ∈ lkV_w),
            Relation.ReflTransGen lkAdj x (v_sd {u, w₀, z} (hSd_uwz z hz)) := by
          intro x hx
          obtain ⟨⟨s₁, s₂, s₃⟩, hfl, hv_in, hx_in, hxv⟩ := hUnpackLkV x hx
          obtain ⟨hc1, hc2, hc3⟩ := hFlagCards (s₁, s₂, s₃) hfl
          dsimp only at hc1 hc2 hc3
          have hs1_v : simpOf v = s₁ := by
            rcases (hMemFlagTri ⟨(s₁, s₂, s₃), hfl⟩ v).mp hv_in with h | h | h
            · exact h
            · exfalso; dsimp only at h; have := congrArg Finset.card h; omega
            · exfalso; dsimp only at h; have := congrArg Finset.card h; omega
          obtain ⟨g, hg, e₀, w', he0_sub, he0_card, hw'_e0, hw'_not, rfl, rfl, rfl⟩ :=
            (hFlagIff s₁ s₂ s₃).mp hfl
          obtain ⟨hu_not_g, _, _, _, _⟩ := hLuUnpack g hg
          have hwu0 : u ≠ w₀ := fun h => hw₀_not (h ▸ hu_opp)
          have hwu' : u ≠ w' := fun h => hw'_not (h ▸ hu_opp)
          have hw'_eq : w' = w₀ := by
            have hSing : ({w₀} : Finset (Fin M.n)) = {w'} := by
              calc ({w₀} : Finset (Fin M.n)) = ({u, w₀} : Finset (Fin M.n)).erase u :=
                  (Finset.erase_insert (by simp [hwu0])).symm
                _ = (simpOf v).erase u := by rw [← hv_c2]
                _ = ({u, w'} : Finset (Fin M.n)).erase u := by rw [hs1_v]
                _ = {w'} := Finset.erase_insert (by simp [hwu'])
            exact (Finset.singleton_injective hSing).symm
          have hw0_e0 : w₀ ∈ e₀ := hw'_eq ▸ hw'_e0
          have hCard1 : (e₀.erase w₀).card = 1 := by
            rw [Finset.card_erase_of_mem hw0_e0, he0_card]
          obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hCard1
          have hz_er : z ∈ e₀.erase w₀ := hz_eq ▸ Finset.mem_singleton_self z
          have hzw0 : z ≠ w₀ := (Finset.mem_erase.mp hz_er).1
          have hz_g : z ∈ g := he0_sub (Finset.erase_subset w₀ e₀ hz_er)
          have he0_pair : e₀ = {w₀, z} := by
            rw [← Finset.insert_erase hw0_e0, hz_eq]
          have hz_lk : z ∈ lkV_w :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, g \ {w₀},
              List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true (he0_sub hw0_e0)⟩, rfl⟩,
              Finset.mem_sdiff.mpr ⟨hz_g, fun h => hzw0 (Finset.mem_singleton.mp h)⟩⟩
          refine ⟨z, hz_lk, Relation.ReflTransGen.single
            (hTriToLk _ hfl x (v_sd {u, w₀, z} (hSd_uwz z hz_lk)) hv_in hx_in ?_ hxv ?_)⟩
          · rw [hMemFlagTri, hSimpVsd]
            dsimp only
            rw [he0_pair]
            exact Or.inr (Or.inl rfl)
          · intro hEq
            have := congrArg (fun q => (simpOf q).card) hEq
            rw [hSimpVsd, hv_card2] at this
            have hu_not_wz : u ∉ ({w₀, z} : Finset (Fin M.n)) := by
              rw [← he0_pair]; exact fun h => hu_not_g (he0_sub h)
            rw [show ({u, w₀, z} : Finset (Fin M.n)) = insert u {w₀, z} from rfl,
              Finset.card_insert_of_notMem hu_not_wz, Finset.card_pair hzw0.symm] at this
            omega
        have hConn_z : ∀ (z₁ : Fin M.n) (hz₁ : z₁ ∈ lkV_w) (z₂ : Fin M.n) (hz₂ : z₂ ∈ lkV_w),
            Relation.ReflTransGen lkAdj
              (v_sd {u, w₀, z₁} (hSd_uwz z₁ hz₁))
              (v_sd {u, w₀, z₂} (hSd_uwz z₂ hz₂)) := by
          intro z₁ hz₁ z₂ hz₂
          have hWalk := hConn_w.2 z₁ hz₁ z₂ hz₂
          refine @Relation.ReflTransGen.head_induction_on _ _ z₂
            (fun a _ => ∀ (ha : a ∈ lkV_w),
              Relation.ReflTransGen lkAdj
                (v_sd {u, w₀, a} (hSd_uwz a ha))
                (v_sd {u, w₀, z₂} (hSd_uwz z₂ hz₂)))
            z₁ hWalk (fun _ => Relation.ReflTransGen.refl) ?_ hz₁
          intro a b hab _ ih ha
          rcases hab with ⟨c, hc_lk, ha_c, hb_c⟩
          rcases List.mem_map.mp hc_lk with ⟨g, hg_flt, rfl⟩
          have hg := (List.mem_filter.mp hg_flt).1
          have hw_g : w₀ ∈ g := of_decide_eq_true (List.mem_filter.mp hg_flt).2
          rcases Finset.mem_sdiff.mp ha_c with ⟨ha_g, ha_nw⟩
          rcases Finset.mem_sdiff.mp hb_c with ⟨hb_g, hb_nw⟩
          have haw : a ≠ w₀ := fun h => ha_nw (Finset.mem_singleton.mpr h)
          have hbw : b ≠ w₀ := fun h => hb_nw (Finset.mem_singleton.mpr h)
          have hb_lk : b ∈ lkV_w :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, g \ {w₀}, hc_lk, hb_c⟩
          obtain ⟨hu_not_g, _, hc4, _, hSdOf⟩ := hLuUnpack g hg
          have hs3_g : insert u g ∈ fc1cSdFinset M :=
            hSdOf (insert u g) (Finset.mem_insert_self u g) Finset.Subset.rfl
          have hfl_a : ({u, w₀}, {u, w₀, a}, insert u g) ∈ Flags := by
            refine (hFlagIff _ _ _).mpr ⟨g, hg, {w₀, a}, w₀, ?_, Finset.card_pair haw.symm,
              Finset.mem_insert_self _ _, hw₀_not, rfl, rfl, rfl⟩
            intro q hq
            rcases Finset.mem_insert.mp hq with hqw | hqa
            · rw [hqw]; exact hw_g
            · rw [Finset.mem_singleton.mp hqa]; exact ha_g
          have hfl_b : ({u, w₀}, {u, w₀, b}, insert u g) ∈ Flags := by
            refine (hFlagIff _ _ _).mpr ⟨g, hg, {w₀, b}, w₀, ?_, Finset.card_pair hbw.symm,
              Finset.mem_insert_self _ _, hw₀_not, rfl, rfl, rfl⟩
            intro q hq
            rcases Finset.mem_insert.mp hq with hqw | hqb
            · rw [hqw]; exact hw_g
            · rw [Finset.mem_singleton.mp hqb]; exact hb_g
          have hs1_a := hTriToLk _ hfl_a (v_sd {u, w₀, a} (hSd_uwz a ha)) (v_sd (insert u g) hs3_g)
            (by rw [hMemFlagTri, hv_c2]; exact Or.inl rfl)
            (by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inl rfl))
            (by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inr rfl))
            (by intro h; have := congrArg (fun q => (simpOf q).card) h
                rw [hSimpVsd, hv_card2] at this
                have c3 := (hFlagCards _ hfl_a).2.1; dsimp only at c3; omega)
            (by intro h; have := congrArg (fun q => (simpOf q).card) h
                rw [hSimpVsd, hv_card2] at this; omega)
          have hs1_b := hTriToLk _ hfl_b (v_sd (insert u g) hs3_g) (v_sd {u, w₀, b} (hSd_uwz b hb_lk))
            (by rw [hMemFlagTri, hv_c2]; exact Or.inl rfl)
            (by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inr rfl))
            (by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inl rfl))
            (by intro h; have := congrArg (fun q => (simpOf q).card) h
                rw [hSimpVsd, hv_card2] at this; omega)
            (by intro h; have := congrArg (fun q => (simpOf q).card) h
                rw [hSimpVsd, hv_card2] at this
                have c3 := (hFlagCards _ hfl_b).2.1; dsimp only at c3; omega)
          exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hs1_a)
            (Relation.ReflTransGen.trans (Relation.ReflTransGen.single hs1_b) (ih hb_lk))
        refine ⟨?_, ?_⟩
        · obtain ⟨z₀, hz₀⟩ := hConn_w.1
          have hv_ne : v_sd {u, w₀, z₀} (hSd_uwz z₀ hz₀) ≠ v := by
            intro h; have := congrArg (fun q => (simpOf q).card) h
            rw [hSimpVsd, hv_card2] at this
            rcases (Finset.mem_filter.mp hz₀).2 with ⟨c, hc_lk, hz_c⟩
            rcases List.mem_map.mp hc_lk with ⟨g, hg_flt, rfl⟩
            have hg := (List.mem_filter.mp hg_flt).1
            have hw_g : w₀ ∈ g := of_decide_eq_true (List.mem_filter.mp hg_flt).2
            rcases Finset.mem_sdiff.mp hz_c with ⟨hz_g, hz_nw⟩
            have hzw : z₀ ≠ w₀ := fun hEq => hz_nw (Finset.mem_singleton.mpr hEq)
            have hfl_z : ({u, w₀}, {u, w₀, z₀}, insert u g) ∈ Flags := by
              refine (hFlagIff _ _ _).mpr ⟨g, hg, {w₀, z₀}, w₀, ?_, Finset.card_pair hzw.symm,
                Finset.mem_insert_self _ _, hw₀_not, rfl, rfl, rfl⟩
              intro q hq
              rcases Finset.mem_insert.mp hq with hqw | hqz
              · rw [hqw]; exact hw_g
              · rw [Finset.mem_singleton.mp hqz]; exact hz_g
            have c3 := (hFlagCards _ hfl_z).2.1; dsimp only at c3; omega
          have hy₀_in : v_sd (insert u e₀_0) (hFlagMemSd _ hfl₀).2.1 ∈ lkVerts := by
            have hne : v_sd (insert u e₀_0) (hFlagMemSd _ hfl₀).2.1 ≠ v := by
              intro h; have := congrArg (fun q => (simpOf q).card) h
              rw [hSimpVsd, hv_card2] at this
              have c3 := (hFlagCards _ hfl₀).2.1; dsimp only at c3; omega
            rcases hTriToLk _ hfl₀ (v_sd (insert u e₀_0) (hFlagMemSd _ hfl₀).2.1)
              (v_sd (insert u e₀_0) (hFlagMemSd _ hfl₀).2.1) hv_f₀
              (by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inl rfl))
              (by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inl rfl)) hne hne with ⟨s, hs, hs_m, _⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hs_m⟩
          exact ⟨_, hy₀_in⟩
        · intro x hx y hy
          obtain ⟨zx, hzx, hwx⟩ := hStep_x x hx
          obtain ⟨zy, hzy, hwy⟩ := hStep_x y hy
          exact Relation.ReflTransGen.trans hwx
            (Relation.ReflTransGen.trans (hConn_z zx hzx zy hzy) (hSymmRTG hLkSym hwy))

      · 
        have hv_card3 : (simpOf v).card = 3 := by
          rw [hv_c3]; exact (hFlagCards _ hfl₀).2.1
        set h_hub := v_sd {u, w₀} (hFlagMemSd _ hfl₀).1
        have hhub_ne : h_hub ≠ v := by
          intro h; have := congrArg (fun q => (simpOf q).card) h
          rw [hSimpVsd, hv_card3] at this
          have c2 := (hFlagCards _ hfl₀).1; dsimp only at c2; omega
        have hhub_lk : h_hub ∈ lkVerts := by
          rcases hTriToLk _ hfl₀ h_hub h_hub hv_f₀
            (by rw [hMemFlagTri, hSimpVsd]; exact Or.inl rfl)
            (by rw [hMemFlagTri, hSimpVsd]; exact Or.inl rfl) hhub_ne hhub_ne with ⟨s, hs, hm, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hm⟩
        have hFromHub : ∀ x ∈ lkVerts, Relation.ReflTransGen lkAdj h_hub x := by
          intro x hx
          obtain ⟨⟨s₁, s₂, s₃⟩, hfl, hv_in, hx_in, hxv⟩ := hUnpackLkV x hx
          obtain ⟨hc1, hc2, hc3⟩ := hFlagCards (s₁, s₂, s₃) hfl
          dsimp only at hc1 hc2 hc3
          have hs2_v : simpOf v = s₂ := by
            rcases (hMemFlagTri ⟨(s₁, s₂, s₃), hfl⟩ v).mp hv_in with h | h | h
            · exfalso; dsimp only at h; have := congrArg Finset.card h; omega
            · exact h
            · exfalso; dsimp only at h; have := congrArg Finset.card h; omega
          obtain ⟨g, hg, e₀, _, he0_sub, _, _, _, rfl, rfl, rfl⟩ := (hFlagIff s₁ s₂ s₃).mp hfl
          have hu_not_e0_0 : u ∉ e₀_0 := fun h => (hLuUnpack g₀ hg₀).1 (he0_0_sub h)
          have hu_not_e0 : u ∉ e₀ := fun h => (hLuUnpack g hg).1 (he0_sub h)
          have he0_eq : e₀_0 = e₀ := by
            calc e₀_0 = (insert u e₀_0).erase u := (Finset.erase_insert hu_not_e0_0).symm
              _ = (simpOf v).erase u := by rw [← hv_c3]
              _ = (insert u e₀).erase u := by rw [hs2_v]
              _ = e₀ := Finset.erase_insert hu_not_e0
          have hfl_hub : ({u, w₀}, insert u e₀_0, insert u g) ∈ Flags :=
            (hFlagIff _ _ _).mpr ⟨g, hg, e₀_0, w₀, he0_eq.symm ▸ he0_sub, he0_0_card,
              hw₀_e0, hw₀_not, rfl, rfl, rfl⟩
          set vg := v_sd (insert u g) (hFlagMemSd _ hfl).2.2
          have hvg_ne : vg ≠ v := by
            intro h; have := congrArg (fun q => (simpOf q).card) h
            rw [hSimpVsd, hv_card3, (hLuUnpack g hg).2.2.1] at this; omega
          have hs_a := hTriToLk _ hfl_hub h_hub vg
            (by rw [hMemFlagTri, hv_c3]; exact Or.inr (Or.inl rfl))
            (by rw [hMemFlagTri, hSimpVsd]; exact Or.inl rfl)
            (by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inr rfl))
            hhub_ne hvg_ne
          have hs_b := hTriToLk _ hfl vg x hv_in
            (by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inr rfl))
            hx_in hvg_ne hxv
          exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hs_a)
            (Relation.ReflTransGen.single hs_b)
        exact ⟨⟨h_hub, hhub_lk⟩, fun x hx y hy =>
          Relation.ReflTransGen.trans (hSymmRTG hLkSym (hFromHub x hx)) (hFromHub y hy)⟩

      · 
        have hv_card4 : (simpOf v).card = 4 := by
          rw [hv_c4]; exact (hFlagCards _ hfl₀).2.2
        set h_hub := v_sd {u, w₀} (hFlagMemSd _ hfl₀).1
        have hhub_ne : h_hub ≠ v := by
          intro h; have := congrArg (fun q => (simpOf q).card) h
          rw [hSimpVsd, hv_card4] at this
          have c2 := (hFlagCards _ hfl₀).1; dsimp only at c2; omega
        have hhub_lk : h_hub ∈ lkVerts := by
          rcases hTriToLk _ hfl₀ h_hub h_hub hv_f₀
            (by rw [hMemFlagTri, hSimpVsd]; exact Or.inl rfl)
            (by rw [hMemFlagTri, hSimpVsd]; exact Or.inl rfl) hhub_ne hhub_ne with ⟨s, hs, hm, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hm⟩
        have hFromHub : ∀ x ∈ lkVerts, Relation.ReflTransGen lkAdj h_hub x := by
          intro x hx
          obtain ⟨⟨s₁, s₂, s₃⟩, hfl, hv_in, hx_in, hxv⟩ := hUnpackLkV x hx
          obtain ⟨hc1, hc2, hc3⟩ := hFlagCards (s₁, s₂, s₃) hfl
          dsimp only at hc1 hc2 hc3
          have hs3_v : simpOf v = s₃ := by
            rcases (hMemFlagTri ⟨(s₁, s₂, s₃), hfl⟩ v).mp hv_in with h | h | h
            · exfalso; dsimp only at h; have := congrArg Finset.card h; omega
            · exfalso; dsimp only at h; have := congrArg Finset.card h; omega
            · exact h
          obtain ⟨g, hg, e₀, w, he0_sub, _, hw_e0, hw_not, rfl, rfl, rfl⟩ :=
            (hFlagIff s₁ s₂ s₃).mp hfl
          have hg_eq : g₀ = g := by
            calc g₀ = (insert u g₀).erase u := (Finset.erase_insert (hLuUnpack g₀ hg₀).1).symm
              _ = (simpOf v).erase u := by rw [← hv_c4]
              _ = (insert u g).erase u := by rw [hs3_v]
              _ = g := Finset.erase_insert (hLuUnpack g hg).1
          set vw := v_sd {u, w} (hFlagMemSd _ hfl).1
          have hvw_ne : vw ≠ v := by
            intro h; have := congrArg (fun q => (simpOf q).card) h
            rw [hSimpVsd, hv_card4] at this; omega
          have hs_wx := hTriToLk _ hfl vw x hv_in
            (by rw [hMemFlagTri, hSimpVsd]; exact Or.inl rfl) hx_in hvw_ne hxv
          by_cases hww : w = w₀
          · have hEqHub : h_hub = vw := by
              apply hSimpInj
              rw [hSimpVsd, hSimpVsd, hww]
            rw [hEqHub]
            exact Relation.ReflTransGen.single hs_wx
          · have he_star_sub : ({w₀, w} : Finset (Fin M.n)) ⊆ g₀ := by
              intro q hq
              rcases Finset.mem_insert.mp hq with hq0 | hqw
              · rw [hq0]; exact he0_0_sub hw₀_e0
              · rw [Finset.mem_singleton.mp hqw, hg_eq]; exact he0_sub hw_e0
            have hfl_1 : ({u, w₀}, insert u {w₀, w}, insert u g₀) ∈ Flags :=
              (hFlagIff _ _ _).mpr ⟨g₀, hg₀, {w₀, w}, w₀, he_star_sub,
                Finset.card_pair (Ne.symm hww), Finset.mem_insert_self _ _, hw₀_not, rfl, rfl, rfl⟩
            have hfl_2 : ({u, w}, insert u {w₀, w}, insert u g₀) ∈ Flags :=
              (hFlagIff _ _ _).mpr ⟨g₀, hg₀, {w₀, w}, w, he_star_sub,
                Finset.card_pair (Ne.symm hww),
                Finset.mem_insert_of_mem (Finset.mem_singleton_self w), hw_not, rfl, rfl, rfl⟩
            set vm := v_sd (insert u {w₀, w}) (hFlagMemSd _ hfl_1).2.1
            have hvm_ne : vm ≠ v := by
              intro h; have := congrArg (fun q => (simpOf q).card) h
              rw [hSimpVsd, hv_card4] at this
              have c3 := (hFlagCards _ hfl_1).2.1; dsimp only at c3; omega
            have hs_1 := hTriToLk _ hfl_1 h_hub vm
              (by rw [hMemFlagTri, hv_c4]; exact Or.inr (Or.inr rfl))
              (by rw [hMemFlagTri, hSimpVsd]; exact Or.inl rfl)
              (by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inl rfl))
              hhub_ne hvm_ne
            have hs_2 := hTriToLk _ hfl_2 vm vw
              (by rw [hMemFlagTri, hv_c4]; exact Or.inr (Or.inr rfl))
              (by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inl rfl))
              (by rw [hMemFlagTri, hSimpVsd]; exact Or.inl rfl)
              hvm_ne hvw_ne
            exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hs_1)
              (Relation.ReflTransGen.trans (Relation.ReflTransGen.single hs_2)
                (Relation.ReflTransGen.single hs_wx))
        exact ⟨⟨h_hub, hhub_lk⟩, fun x hx y hy =>
          Relation.ReflTransGen.trans (hSymmRTG hLkSym (hFromHub x hx)) (hFromHub y hy)⟩

    refine ⟨hLkConn, ?_, ?_⟩
    · 
      rintro ⟨e₀_lid, he₀_bdry, hv_e₀⟩
      refine ⟨?_, hDeg12⟩
      let D₁ := lkVerts.filter (fun x => (lkEdges.filter (fun s => decide (x ∈ s))).length = 1)
      have hMemD1 : ∀ x : Fin (fc1cSdCard M),
          x ∈ D₁ ↔ x ≠ v ∧ ({v, x} : Finset _) ∈ surf2BdryEdges (fc1cSdCard M) Lid := by
        intro x
        rw [Finset.mem_filter, hMemLkV x]
        constructor
        · rintro ⟨⟨hxv, he_vx⟩, hlen1⟩
          rw [hLenLkE x hxv] at hlen1
          exact ⟨hxv, Finset.mem_filter.mpr ⟨he_vx, hlen1⟩⟩
        · rintro ⟨hxv, hb_vx⟩
          rcases Finset.mem_filter.mp hb_vx with ⟨he_vx, hlen1⟩
          exact ⟨⟨hxv, he_vx⟩, by rw [hLenLkE x hxv]; exact hlen1⟩
      obtain ⟨g₀, u₁_0, w_0, hs2_0, hs3_0, hg₀, hu₁_0, hw_0, rfl⟩ :=
        (hBdryLidIff e₀_lid).mp he₀_bdry
      rcases Finset.mem_inter.mp hu₁_0 with ⟨hu₁_0_in, hu₁_0_opp⟩
      rcases Finset.mem_sdiff.mp hw_0 with ⟨hw_0_in, hw_0_not⟩
      have hu₁_w_ne : u₁_0 ≠ w_0 := fun h => hw_0_not (h ▸ hu₁_0_opp)
      have hu_not_g0 : u ∉ g₀ := (hLuUnpack g₀ hg₀).1
      have hc_s2 : ({u, u₁_0, w_0} : Finset (Fin M.n)).card = 3 := by
        have hu_not_uw : u ∉ ({u₁_0, w_0} : Finset (Fin M.n)) := by
          intro h
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hu_not_g0 (h1 ▸ hu₁_0_in)
          · exact hu_not_g0 (Finset.mem_singleton.mp h2 ▸ hw_0_in)
        rw [show ({u, u₁_0, w_0} : Finset (Fin M.n)) = insert u {u₁_0, w_0} from rfl,
          Finset.card_insert_of_notMem hu_not_uw, Finset.card_pair hu₁_w_ne]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_e₀
      rcases hv_e₀ with hv_eq2 | hv_eq3
      · 
        have hv_simp : simpOf v = {u, u₁_0, w_0} := by
          rw [hv_eq2]; exact hSimpVsd _ hs2_0
        set e₀ := ({u₁_0, w_0} : Finset (Fin M.n))
        have he0_edges : e₀ ∈ surf2Edges M.n L_u := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₁_w_ne, g₀, hg₀, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with hz1 | hz2
          · rw [hz1]; exact hu₁_0_in
          · rw [Finset.mem_singleton.mp hz2]; exact hw_0_in
        have he0_not_bdry : e₀ ∉ surf2BdryEdges M.n L_u := by
          intro hb
          exact hw_0_not (((hEdgeCh e₀ he0_edges).mp hb)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self w_0)))
        have hLen2 : (L_u.filter (fun g => decide (e₀ ⊆ g))).length = 2 := by
          rcases hDiskL.2.2.2.1 e₀ he0_edges with h1 | h2
          · exact False.elim (he0_not_bdry (Finset.mem_filter.mpr ⟨he0_edges, h1⟩))
          · exact h2
        have hCardLu2 : (L_u.toFinset.filter (fun g => e₀ ⊆ g)).card = 2 := by
          have hSet : L_u.toFinset.filter (fun g => e₀ ⊆ g) =
              (L_u.filter (fun g => decide (e₀ ⊆ g))).toFinset := by
            ext g; simp [decide_eq_true_eq]
          rw [hSet, List.toFinset_card_of_nodup (hDiskL.2.1.filter _), hLen2]
        rw [← hCardLu2]
        refine (Finset.card_bij
          (fun g hg => v_sd (insert u g)
            ((hLuUnpack g (List.mem_toFinset.mp (Finset.mem_filter.mp hg).1)).2.2.2.2
              (insert u g) (Finset.mem_insert_self u g) Finset.Subset.rfl))
          ?_ ?_ ?_).symm
        · intro g hg_f
          rcases Finset.mem_filter.mp hg_f with ⟨hg_in, he0_sub_g⟩
          have hg := List.mem_toFinset.mp hg_in
          set hs3_g := (hLuUnpack g hg).2.2.2.2 (insert u g)
            (Finset.mem_insert_self u g) Finset.Subset.rfl
          rw [hMemD1]
          refine ⟨?_, ?_⟩
          · intro hEq
            have := congrArg (fun q => (simpOf q).card) hEq
            rw [hSimpVsd, hv_simp, hc_s2, (hLuUnpack g hg).2.2.1] at this; omega
          · rw [hv_eq2]
            exact (hBdryLidIff _).mpr ⟨g, u₁_0, w_0, hs2_0, hs3_g, hg,
              Finset.mem_inter.mpr ⟨he0_sub_g (Finset.mem_insert_self _ _), hu₁_0_opp⟩,
              Finset.mem_sdiff.mpr
                ⟨he0_sub_g (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hw_0_not⟩,
              rfl⟩
        · intro g₁ hg₁ g₂ hg₂ hEq
          have hInsEq : insert u g₁ = insert u g₂ := by
            have := congrArg simpOf hEq
            rwa [hSimpVsd, hSimpVsd] at this
          have hu1 := (hLuUnpack g₁ (List.mem_toFinset.mp (Finset.mem_filter.mp hg₁).1)).1
          have hu2 := (hLuUnpack g₂ (List.mem_toFinset.mp (Finset.mem_filter.mp hg₂).1)).1
          calc g₁ = (insert u g₁).erase u := (Finset.erase_insert hu1).symm
            _ = (insert u g₂).erase u := by rw [hInsEq]
            _ = g₂ := Finset.erase_insert hu2
        · intro x hx_D1
          obtain ⟨hxv, hb_vx⟩ := (hMemD1 x).mp hx_D1
          obtain ⟨g', u'₁, w', hs2', hs3', hg', hu'₁, hw', hPairEq⟩ := (hBdryLidIff _).mp hb_vx
          have hv_in_p : v ∈ ({fc1cSdEquiv M ⟨{u, u'₁, w'}, hs2'⟩,
              fc1cSdEquiv M ⟨insert u g', hs3'⟩} : Finset _) := by
            rw [← hPairEq]; exact Finset.mem_insert_self v {x}
          have hx_in_p : x ∈ ({fc1cSdEquiv M ⟨{u, u'₁, w'}, hs2'⟩,
              fc1cSdEquiv M ⟨insert u g', hs3'⟩} : Finset _) := by
            rw [← hPairEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
          have hv_eq_s2' : v = fc1cSdEquiv M ⟨{u, u'₁, w'}, hs2'⟩ := by
            rcases Finset.mem_insert.mp hv_in_p with h1 | h2
            · exact h1
            · exfalso
              have hEq4 := congrArg (fun q => (simpOf q).card) (Finset.mem_singleton.mp h2)
              rw [hv_simp, hc_s2, hSimpVsd, (hLuUnpack g' hg').2.2.1] at hEq4; omega
          have hx_eq_s3' : x = fc1cSdEquiv M ⟨insert u g', hs3'⟩ := by
            rcases Finset.mem_insert.mp hx_in_p with h1 | h2
            · exact False.elim (hxv (h1.trans hv_eq_s2'.symm))
            · exact Finset.mem_singleton.mp h2
          have hu_not_e0 : u ∉ e₀ := by
            intro h
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact hu_not_g0 (h1 ▸ hu₁_0_in)
            · exact hu_not_g0 (Finset.mem_singleton.mp h2 ▸ hw_0_in)
          have hu_not_e' : u ∉ ({u'₁, w'} : Finset (Fin M.n)) := by
            intro h
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact (hLuUnpack g' hg').1 (h1 ▸ (Finset.mem_inter.mp hu'₁).1)
            · exact (hLuUnpack g' hg').1 (Finset.mem_singleton.mp h2 ▸ (Finset.mem_sdiff.mp hw').1)
          have he0_eq' : e₀ = {u'₁, w'} := by
            have hInsEq : insert u e₀ = insert u {u'₁, w'} := by
              calc insert u e₀ = simpOf v := hv_simp.symm
                _ = simpOf (v_sd {u, u'₁, w'} hs2') := by rw [hv_eq_s2']
                _ = insert u {u'₁, w'} := hSimpVsd _ hs2'
            calc e₀ = (insert u e₀).erase u := (Finset.erase_insert hu_not_e0).symm
              _ = (insert u ({u'₁, w'} : Finset (Fin M.n))).erase u := by rw [hInsEq]
              _ = {u'₁, w'} := Finset.erase_insert hu_not_e'
          have he0_sub_g' : e₀ ⊆ g' := by
            rw [he0_eq']
            intro z hz
            rcases Finset.mem_insert.mp hz with hz1 | hz2
            · rw [hz1]; exact (Finset.mem_inter.mp hu'₁).1
            · rw [Finset.mem_singleton.mp hz2]; exact (Finset.mem_sdiff.mp hw').1
          exact ⟨g', Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg', he0_sub_g'⟩,
            by rw [hx_eq_s3']⟩
      · 
        have hv_simp : simpOf v = insert u g₀ := by
          rw [hv_eq3]; exact hSimpVsd _ hs3_0
        have hv_card4 : (simpOf v).card = 4 := by
          rw [hv_simp]; exact (hLuUnpack g₀ hg₀).2.2.1
        let A := g₀ ∩ X_opp
        let B := g₀ \ X_opp
        have hAB_sum : B.card + A.card = 3 := by
          rw [Finset.card_sdiff_add_card_inter, (hLuUnpack g₀ hg₀).2.1]
        have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u₁_0, hu₁_0⟩
        have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨w_0, hw_0⟩
        have hAB_prod : (A ×ˢ B).card = 2 := by
          rw [Finset.card_product]
          have hA12 : A.card = 1 ∨ A.card = 2 := by omega
          rcases hA12 with h1 | h2
          · rw [h1]; omega
          · rw [h2]; omega
        have hSd_p : ∀ p ∈ A ×ˢ B, ({u, p.1, p.2} : Finset (Fin M.n)) ∈ fc1cSdFinset M := by
          intro p hp
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          refine (hLuUnpack g₀ hg₀).2.2.2.2 {u, p.1, p.2} (Finset.mem_insert_self u _) ?_
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz1 | hz2 | hz3
          · rw [hz1]; exact Finset.mem_insert_self u g₀
          · rw [hz2]; exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hp1).1
          · rw [hz3]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hp2).1
        rw [← hAB_prod]
        refine (Finset.card_bij (fun p hp => v_sd {u, p.1, p.2} (hSd_p p hp)) ?_ ?_ ?_).symm
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          have hp_ne : p.1 ≠ p.2 :=
            fun h => (Finset.mem_sdiff.mp hp2).2 (h ▸ (Finset.mem_inter.mp hp1).2)
          have hu_not_p : u ∉ ({p.1, p.2} : Finset (Fin M.n)) := by
            intro h
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact hu_not_g0 (h1 ▸ (Finset.mem_inter.mp hp1).1)
            · exact hu_not_g0 (Finset.mem_singleton.mp h2 ▸ (Finset.mem_sdiff.mp hp2).1)
          rw [hMemD1]
          refine ⟨?_, ?_⟩
          · intro hEq
            have := congrArg (fun q => (simpOf q).card) hEq
            rw [hSimpVsd, hv_card4, show ({u, p.1, p.2} : Finset (Fin M.n)) = insert u {p.1, p.2} from rfl,
              Finset.card_insert_of_notMem hu_not_p, Finset.card_pair hp_ne] at this
            omega
          · rw [hv_eq3, Finset.pair_comm]
            exact (hBdryLidIff _).mpr ⟨g₀, p.1, p.2, hSd_p p hp, hs3_0, hg₀, hp1, hp2, rfl⟩
        · intro p₁ hp₁ p₂ hp₂ hEq
          rcases Finset.mem_product.mp hp₁ with ⟨hp1_a, hp1_b⟩
          rcases Finset.mem_product.mp hp₂ with ⟨hp2_a, hp2_b⟩
          have hSetEq : ({u, p₁.1, p₁.2} : Finset (Fin M.n)) = {u, p₂.1, p₂.2} := by
            have := congrArg simpOf hEq
            rwa [hSimpVsd, hSimpVsd] at this
          have hSdiffEq : ∀ (a b : Fin M.n),
              a ∈ X_opp → b ∉ X_opp → ({u, a, b} : Finset (Fin M.n)) \ X_opp = {b} := by
            intro a b ha hb
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hz1 | hz2 | hz3, hzn⟩
              · exact False.elim (hzn (hz1 ▸ hu_opp))
              · exact False.elim (hzn (hz2 ▸ ha))
              · exact hz3
            · intro hzb; rw [hzb]; exact ⟨Or.inr (Or.inr rfl), hb⟩
          have hInterEq : ∀ (a b : Fin M.n),
              a ∈ g₀ ∩ X_opp → b ∉ X_opp →
              (({u, a, b} : Finset (Fin M.n)) ∩ X_opp).erase u = {a} := by
            intro a b ha hb
            have hau : a ≠ u := fun h => hu_not_g0 (h ▸ (Finset.mem_inter.mp ha).1)
            ext z
            simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hzu, hz1 | hz2 | hz3, hzo⟩
              · exact False.elim (hzu hz1)
              · exact hz2
              · exact False.elim (hb (hz3 ▸ hzo))
            · intro hza; rw [hza]; exact ⟨hau, Or.inr (Or.inl rfl), (Finset.mem_inter.mp ha).2⟩
          have h2_eq : p₁.2 = p₂.2 := by
            have := congrArg (fun s => s \ X_opp) hSetEq
            rw [hSdiffEq p₁.1 p₁.2 (Finset.mem_inter.mp hp1_a).2 (Finset.mem_sdiff.mp hp1_b).2,
                hSdiffEq p₂.1 p₂.2 (Finset.mem_inter.mp hp2_a).2 (Finset.mem_sdiff.mp hp2_b).2] at this
            exact Finset.singleton_injective this
          have h1_eq : p₁.1 = p₂.1 := by
            have := congrArg (fun s => (s ∩ X_opp).erase u) hSetEq
            rw [hInterEq p₁.1 p₁.2 hp1_a (Finset.mem_sdiff.mp hp1_b).2,
                hInterEq p₂.1 p₂.2 hp2_a (Finset.mem_sdiff.mp hp2_b).2] at this
            exact Finset.singleton_injective this
          exact Prod.ext h1_eq h2_eq
        · intro x hx_D1
          obtain ⟨hxv, hb_vx⟩ := (hMemD1 x).mp hx_D1
          obtain ⟨g', u'₁, w', hs2', hs3', hg', hu'₁, hw', hPairEq⟩ := (hBdryLidIff _).mp hb_vx
          have hu'₁_w'_ne : u'₁ ≠ w' :=
            fun h => (Finset.mem_sdiff.mp hw').2 (h ▸ (Finset.mem_inter.mp hu'₁).2)
          have hu_not_uw' : u ∉ ({u'₁, w'} : Finset (Fin M.n)) := by
            intro h
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact (hLuUnpack g' hg').1 (h1 ▸ (Finset.mem_inter.mp hu'₁).1)
            · exact (hLuUnpack g' hg').1 (Finset.mem_singleton.mp h2 ▸ (Finset.mem_sdiff.mp hw').1)
          have hc_s2' : ({u, u'₁, w'} : Finset (Fin M.n)).card = 3 := by
            rw [show ({u, u'₁, w'} : Finset (Fin M.n)) = insert u {u'₁, w'} from rfl,
              Finset.card_insert_of_notMem hu_not_uw', Finset.card_pair hu'₁_w'_ne]
          have hv_in_p : v ∈ ({fc1cSdEquiv M ⟨{u, u'₁, w'}, hs2'⟩,
              fc1cSdEquiv M ⟨insert u g', hs3'⟩} : Finset _) := by
            rw [← hPairEq]; exact Finset.mem_insert_self v {x}
          have hx_in_p : x ∈ ({fc1cSdEquiv M ⟨{u, u'₁, w'}, hs2'⟩,
              fc1cSdEquiv M ⟨insert u g', hs3'⟩} : Finset _) := by
            rw [← hPairEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
          have hv_eq_s3' : v = v_sd (insert u g') hs3' := by
            rcases Finset.mem_insert.mp hv_in_p with h1 | h2
            · exfalso
              have hEq3 := congrArg (fun q => (simpOf q).card) h1
              rw [hv_card4, hSimpVsd, hc_s2'] at hEq3; omega
            · exact Finset.mem_singleton.mp h2
          have hx_eq_s2' : x = v_sd {u, u'₁, w'} hs2' := by
            rcases Finset.mem_insert.mp hx_in_p with h1 | h2
            · exact h1
            · exact False.elim (hxv ((Finset.mem_singleton.mp h2).trans hv_eq_s3'.symm))
          have hg'_eq : g' = g₀ := by
            have hInsEq : insert u g' = insert u g₀ := by
              calc insert u g' = simpOf (v_sd (insert u g') hs3') := (hSimpVsd _ hs3').symm
                _ = simpOf v := by rw [← hv_eq_s3']
                _ = insert u g₀ := hv_simp
            calc g' = (insert u g').erase u := (Finset.erase_insert (hLuUnpack g' hg').1).symm
              _ = (insert u g₀).erase u := by rw [hInsEq]
              _ = g₀ := Finset.erase_insert hu_not_g0
          have hp_mem : (u'₁, w') ∈ A ×ˢ B := by
            dsimp only [A, B]
            rw [← hg'_eq]
            exact Finset.mem_product.mpr ⟨hu'₁, hw'⟩
          exact ⟨(u'₁, w'), hp_mem, hx_eq_s2'.symm⟩
    · 
      intro hNoBdry x hx
      obtain ⟨hxv, he_vx⟩ := (hMemLkV x).mp hx
      rcases hDeg12 x hx with h1 | h2
      · exfalso
        rw [hLenLkE x hxv] at h1
        exact hNoBdry ⟨{v, x}, Finset.mem_filter.mpr ⟨he_vx, h1⟩, Finset.mem_insert_self v {x}⟩
      · exact h2

  
  let bdryAdj (a b : Fin (fc1cSdCard M)) : Prop :=
    ∃ e ∈ surf2BdryEdges (fc1cSdCard M) Lid, a ∈ e ∧ b ∈ e
  let lidAdj (a b : Fin (fc1cSdCard M)) : Prop :=
    ∃ f ∈ Lid, a ∈ f ∧ b ∈ f

  have hBdryAdjSym : ∀ a b, bdryAdj a b → bdryAdj b a := by
    rintro a b ⟨e, he, ha, hb⟩; exact ⟨e, he, hb, ha⟩
  have hLidAdjSym : ∀ a b, lidAdj a b → lidAdj b a := by
    rintro a b ⟨f, hf, ha, hb⟩; exact ⟨f, hf, hb, ha⟩
  have hBdryToLid : ∀ {a b}, Relation.ReflTransGen bdryAdj a b → Relation.ReflTransGen lidAdj a b := by
    intro a b h
    refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ h
    rcases hxy with ⟨e, he_b, hx, hy⟩
    rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_b).1).2.2 with ⟨f, hf, he_f⟩
    exact ⟨f, hf, he_f hx, he_f hy⟩

  
  have hBdryNe : (surf2BdryEdges (fc1cSdCard M) Lid).Nonempty := by
    obtain ⟨e₀, he₀_b⟩ := hDiskL.2.2.2.2.2.2.1
    have he₀_e := (Finset.mem_filter.mp he₀_b).1
    rcases (Finset.mem_filter.mp he₀_e).2 with ⟨he₀_c2, g₀, hg₀, he₀_sub⟩
    have he₀_opp : e₀ ⊆ X_opp := (hEdgeCh e₀ he₀_e).mp he₀_b
    obtain ⟨u₁, hu₁_e0⟩ := Finset.card_pos.mp (by omega : 0 < e₀.card)
    obtain ⟨w₀, hw₀_g, hw₀_not⟩ := Finset.not_subset.mp (hNoAll g₀ hg₀)
    obtain ⟨_, _, _, _, hSdOf⟩ := hLuUnpack g₀ hg₀
    have hs3 : insert u g₀ ∈ fc1cSdFinset M :=
      hSdOf (insert u g₀) (Finset.mem_insert_self u g₀) Finset.Subset.rfl
    have hs2 : ({u, u₁, w₀} : Finset (Fin M.n)) ∈ fc1cSdFinset M := by
      refine hSdOf {u, u₁, w₀} (Finset.mem_insert_self u _) ?_
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz1 | hz2 | hz3
      · rw [hz1]; exact Finset.mem_insert_self u g₀
      · rw [hz2]; exact Finset.mem_insert_of_mem (he₀_sub hu₁_e0)
      · rw [hz3]; exact Finset.mem_insert_of_mem hw₀_g
    exact ⟨_, (hBdryLidIff _).mpr ⟨g₀, u₁, w₀, hs2, hs3, hg₀,
      Finset.mem_inter.mpr ⟨he₀_sub hu₁_e0, he₀_opp hu₁_e0⟩,
      Finset.mem_sdiff.mpr ⟨hw₀_g, hw₀_not⟩, rfl⟩⟩

  
  have hSameBdryVert : ∀ (u₁ : Fin M.n), u₁ ∈ X_opp →
      ∀ (g_a : Finset (Fin M.n)) (hg_a : g_a ∈ L_u) (hs_a : insert u g_a ∈ fc1cSdFinset M)
        (g_b : Finset (Fin M.n)) (hg_b : g_b ∈ L_u) (hs_b : insert u g_b ∈ fc1cSdFinset M),
        u₁ ∈ g_a → u₁ ∈ g_b →
        Relation.ReflTransGen bdryAdj (v_sd (insert u g_a) hs_a) (v_sd (insert u g_b) hs_b) := by
    intro u₁ hu₁_opp g_a hg_a hs_a g_b hg_b hs_b hu₁_a hu₁_b
    have hPairStep : ∀ (h₁ : Finset (Fin M.n)) (hh₁ : h₁ ∈ L_u) (hs₁ : insert u h₁ ∈ fc1cSdFinset M)
        (h₂ : Finset (Fin M.n)) (hh₂ : h₂ ∈ L_u) (hs₂ : insert u h₂ ∈ fc1cSdFinset M)
        (z : Fin M.n),
        u₁ ∈ h₁ → u₁ ∈ h₂ → z ∈ h₁ \ {u₁} → z ∈ h₂ \ {u₁} →
        Relation.ReflTransGen bdryAdj (v_sd (insert u h₁) hs₁) (v_sd (insert u h₂) hs₂) := by
      intro h₁ hh₁ hs₁ h₂ hh₂ hs₂ z hu₁_1 hu₁_2 hz_1 hz_2
      by_cases hEq : h₁ = h₂
      · have hVEq : v_sd (insert u h₁) hs₁ = v_sd (insert u h₂) hs₂ := by
          apply hSimpInj; rw [hSimpVsd, hSimpVsd, hEq]
        rw [hVEq]
      · have hzu1 : z ≠ u₁ := fun h => (Finset.mem_sdiff.mp hz_1).2 (Finset.mem_singleton.mpr h)
        set e_z := ({u₁, z} : Finset (Fin M.n))
        have hez_sub1 : e_z ⊆ h₁ := by
          intro q hq
          rcases Finset.mem_insert.mp hq with hq1 | hq2
          · rw [hq1]; exact hu₁_1
          · rw [Finset.mem_singleton.mp hq2]; exact (Finset.mem_sdiff.mp hz_1).1
        have hez_sub2 : e_z ⊆ h₂ := by
          intro q hq
          rcases Finset.mem_insert.mp hq with hq1 | hq2
          · rw [hq1]; exact hu₁_2
          · rw [Finset.mem_singleton.mp hq2]; exact (Finset.mem_sdiff.mp hz_2).1
        have hez_edges : e_z ∈ surf2Edges M.n L_u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hzu1.symm, h₁, hh₁, hez_sub1⟩
        have hSubFlt : ({h₁, h₂} : Finset _) ⊆
            (L_u.filter (fun g => decide (e_z ⊆ g))).toFinset := by
          intro q hq
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          rcases Finset.mem_insert.mp hq with hq1 | hq2
          · rw [hq1]; exact ⟨hh₁, hez_sub1⟩
          · rw [Finset.mem_singleton.mp hq2]; exact ⟨hh₂, hez_sub2⟩
        have hLenGe2 : 2 ≤ (L_u.filter (fun g => decide (e_z ⊆ g))).length := by
          rw [← List.toFinset_card_of_nodup (hDiskL.2.1.filter _)]
          calc 2 = ({h₁, h₂} : Finset _).card := (Finset.card_pair hEq).symm
            _ ≤ ((L_u.filter (fun g => decide (e_z ⊆ g))).toFinset).card :=
                Finset.card_le_card hSubFlt
        have hez_not_b : e_z ∉ surf2BdryEdges M.n L_u := by
          intro hb; have := (Finset.mem_filter.mp hb).2; omega
        have hz_not_opp : z ∉ X_opp := by
          intro hz_opp
          have hez_opp : e_z ⊆ X_opp := by
            intro q hq
            rcases Finset.mem_insert.mp hq with hq1 | hq2
            · rw [hq1]; exact hu₁_opp
            · rw [Finset.mem_singleton.mp hq2]; exact hz_opp
          exact hez_not_b ((hEdgeCh e_z hez_edges).mpr hez_opp)
        have hsmid : ({u, u₁, z} : Finset (Fin M.n)) ∈ fc1cSdFinset M := by
          refine (hLuUnpack h₁ hh₁).2.2.2.2 {u, u₁, z} (Finset.mem_insert_self u _) ?_
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with hq1 | hq2 | hq3
          · rw [hq1]; exact Finset.mem_insert_self u h₁
          · rw [hq2]; exact Finset.mem_insert_of_mem hu₁_1
          · rw [hq3]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hz_1).1
        have hb1 : ({fc1cSdEquiv M ⟨{u, u₁, z}, hsmid⟩, fc1cSdEquiv M ⟨insert u h₁, hs₁⟩} :
            Finset _) ∈ surf2BdryEdges (fc1cSdCard M) Lid :=
          (hBdryLidIff _).mpr ⟨h₁, u₁, z, hsmid, hs₁, hh₁,
            Finset.mem_inter.mpr ⟨hu₁_1, hu₁_opp⟩,
            Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz_1).1, hz_not_opp⟩, rfl⟩
        have hb2 : ({fc1cSdEquiv M ⟨{u, u₁, z}, hsmid⟩, fc1cSdEquiv M ⟨insert u h₂, hs₂⟩} :
            Finset _) ∈ surf2BdryEdges (fc1cSdCard M) Lid :=
          (hBdryLidIff _).mpr ⟨h₂, u₁, z, hsmid, hs₂, hh₂,
            Finset.mem_inter.mpr ⟨hu₁_2, hu₁_opp⟩,
            Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz_2).1, hz_not_opp⟩, rfl⟩
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single ⟨_, hb1,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            Finset.mem_insert_self _ _⟩)
          (Relation.ReflTransGen.single ⟨_, hb2,
            Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)

    have hu₁_V0 : u₁ ∈ surf2Verts M.n L_u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, g_a, hg_a, hu₁_a⟩
    let lkE_u1 := (L_u.filter (fun h => decide (u₁ ∈ h))).map (fun h => h \ {u₁})
    let lkV_u1 := Finset.univ.filter (fun z => ∃ c ∈ lkE_u1, z ∈ c)
    have hConn_u1 : IsSimpleGraphConn lkV_u1 lkE_u1 := (hDiskL.2.2.2.2.1 u₁ hu₁_V0).1
    have hPos_a : 0 < (g_a.erase u₁).card := by
      rw [Finset.card_erase_of_mem hu₁_a, (hLuUnpack g_a hg_a).2.1]; omega
    have hPos_b : 0 < (g_b.erase u₁).card := by
      rw [Finset.card_erase_of_mem hu₁_b, (hLuUnpack g_b hg_b).2.1]; omega
    obtain ⟨z_a, hza_er⟩ := Finset.card_pos.mp hPos_a
    obtain ⟨z_b, hzb_er⟩ := Finset.card_pos.mp hPos_b
    have hza_sd : z_a ∈ g_a \ {u₁} :=
      Finset.mem_sdiff.mpr ⟨Finset.erase_subset u₁ g_a hza_er,
        fun h => (Finset.mem_erase.mp hza_er).1 (Finset.mem_singleton.mp h)⟩
    have hzb_sd : z_b ∈ g_b \ {u₁} :=
      Finset.mem_sdiff.mpr ⟨Finset.erase_subset u₁ g_b hzb_er,
        fun h => (Finset.mem_erase.mp hzb_er).1 (Finset.mem_singleton.mp h)⟩
    have hza_lk : z_a ∈ lkV_u1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, g_a \ {u₁},
        List.mem_map.mpr ⟨g_a, List.mem_filter.mpr ⟨hg_a, decide_eq_true hu₁_a⟩, rfl⟩, hza_sd⟩
    have hzb_lk : z_b ∈ lkV_u1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, g_b \ {u₁},
        List.mem_map.mpr ⟨g_b, List.mem_filter.mpr ⟨hg_b, decide_eq_true hu₁_b⟩, rfl⟩, hzb_sd⟩
    have hWalk := hConn_u1.2 z_a hza_lk z_b hzb_lk
    refine @Relation.ReflTransGen.head_induction_on _ _ z_b
      (fun a _ => ∀ (h_cur : Finset (Fin M.n)) (hh_cur : h_cur ∈ L_u)
        (hs_cur : insert u h_cur ∈ fc1cSdFinset M),
        u₁ ∈ h_cur → a ∈ h_cur \ {u₁} →
        Relation.ReflTransGen bdryAdj (v_sd (insert u h_cur) hs_cur) (v_sd (insert u g_b) hs_b))
      z_a hWalk
      (fun h_cur hh_cur hs_cur hu₁_cur hzb_cur =>
        hPairStep h_cur hh_cur hs_cur g_b hg_b hs_b z_b hu₁_cur hu₁_b hzb_cur hzb_sd)
      ?_ g_a hg_a hs_a hu₁_a hza_sd
    intro a m ham _ ih h_cur hh_cur hs_cur hu₁_cur ha_cur
    rcases ham with ⟨c, hc_lk, ha_c, hm_c⟩
    rcases List.mem_map.mp hc_lk with ⟨h_mid, hh_flt, rfl⟩
    have hh_mid := (List.mem_filter.mp hh_flt).1
    have hu₁_mid : u₁ ∈ h_mid := of_decide_eq_true (List.mem_filter.mp hh_flt).2
    have hs_mid : insert u h_mid ∈ fc1cSdFinset M :=
      (hLuUnpack h_mid hh_mid).2.2.2.2 (insert u h_mid)
        (Finset.mem_insert_self u h_mid) Finset.Subset.rfl
    exact Relation.ReflTransGen.trans
      (hPairStep h_cur hh_cur hs_cur h_mid hh_mid hs_mid a hu₁_cur hu₁_mid ha_cur ha_c)
      (ih h_mid hh_mid hs_mid hu₁_mid hm_c)

  
  have hBdryConn : ∀ x : Fin (fc1cSdCard M),
      (∃ e ∈ surf2BdryEdges (fc1cSdCard M) Lid, x ∈ e) →
      ∀ y : Fin (fc1cSdCard M),
      (∃ e ∈ surf2BdryEdges (fc1cSdCard M) Lid, y ∈ e) →
      Relation.ReflTransGen bdryAdj x y := by
    rintro x ⟨ex, hex_b, hx_ex⟩ y ⟨ey, hey_b, hy_ey⟩
    obtain ⟨g₁, u₁, w₁, hs2_1, hs3_1, hg₁, hu₁_g1, _, rfl⟩ := (hBdryLidIff ex).mp hex_b
    obtain ⟨g₂, u₂, w₂, hs2_2, hs3_2, hg₂, hu₂_g2, _, rfl⟩ := (hBdryLidIff ey).mp hey_b
    rcases Finset.mem_inter.mp hu₁_g1 with ⟨hu₁_1, hu₁_opp⟩
    rcases Finset.mem_inter.mp hu₂_g2 with ⟨hu₂_2, hu₂_opp⟩
    have hx_to_g1 : Relation.ReflTransGen bdryAdj x (v_sd (insert u g₁) hs3_1) :=
      Relation.ReflTransGen.single ⟨_, hex_b, hx_ex,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hg2_to_y : Relation.ReflTransGen bdryAdj (v_sd (insert u g₂) hs3_2) y :=
      Relation.ReflTransGen.single ⟨_, hey_b,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hy_ey⟩
    have hu₁_V0 : u₁ ∈ surf2Verts M.n L_u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₁, hg₁, hu₁_1⟩
    have hu₂_V0 : u₂ ∈ surf2Verts M.n L_u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₂, hg₂, hu₂_2⟩
    have hu₁_bL := (hVertCh u₁ hu₁_V0).mpr hu₁_opp
    have hu₂_bL := (hVertCh u₂ hu₂_V0).mpr hu₂_opp
    have hWalkB := hDiskL.2.2.2.2.2.2.2.1 u₁ hu₁_bL u₂ hu₂_bL
    have hg1_to_g2 : Relation.ReflTransGen bdryAdj
        (v_sd (insert u g₁) hs3_1) (v_sd (insert u g₂) hs3_2) := by
      refine @Relation.ReflTransGen.head_induction_on _ _ u₂
        (fun a _ => a ∈ X_opp → ∀ (h_cur : Finset (Fin M.n)) (hh_cur : h_cur ∈ L_u)
          (hs_cur : insert u h_cur ∈ fc1cSdFinset M),
          a ∈ h_cur →
          Relation.ReflTransGen bdryAdj (v_sd (insert u h_cur) hs_cur) (v_sd (insert u g₂) hs3_2))
        u₁ hWalkB
        (fun _ h_cur hh_cur hs_cur hu₂_cur =>
          hSameBdryVert u₂ hu₂_opp h_cur hh_cur hs_cur g₂ hg₂ hs3_2 hu₂_cur hu₂_2)
        ?_ hu₁_opp g₁ hg₁ hs3_1 hu₁_1
      intro a m ham _ ih ha_opp h_cur hh_cur hs_cur ha_cur
      rcases ham with ⟨e₀, he₀_b, ha_e0, hm_e0⟩
      have he₀_e := (Finset.mem_filter.mp he₀_b).1
      rcases (Finset.mem_filter.mp he₀_e).2.2 with ⟨g_e, hg_e, he₀_sub⟩
      have he₀_opp : e₀ ⊆ X_opp := (hEdgeCh e₀ he₀_e).mp he₀_b
      have hs_ge : insert u g_e ∈ fc1cSdFinset M :=
        (hLuUnpack g_e hg_e).2.2.2.2 (insert u g_e)
          (Finset.mem_insert_self u g_e) Finset.Subset.rfl
      exact Relation.ReflTransGen.trans
        (hSameBdryVert a ha_opp h_cur hh_cur hs_cur g_e hg_e hs_ge ha_cur (he₀_sub ha_e0))
        (ih (he₀_opp hm_e0) g_e hg_e hs_ge (he₀_sub hm_e0))
    exact Relation.ReflTransGen.trans hx_to_g1 (Relation.ReflTransGen.trans hg1_to_g2 hg2_to_y)

  
  have hSurfConn : IsSimpleGraphConn (surf2Verts (fc1cSdCard M) Lid) Lid := by
    have hShareVert : ∀ (h_a : Finset (Fin M.n)) (hh_a : h_a ∈ L_u) (hs_a : insert u h_a ∈ fc1cSdFinset M)
        (h_b : Finset (Fin M.n)) (hh_b : h_b ∈ L_u) (hs_b : insert u h_b ∈ fc1cSdFinset M)
        (z : Fin M.n),
        z ∈ h_a → z ∈ h_b →
        Relation.ReflTransGen lidAdj (v_sd (insert u h_a) hs_a) (v_sd (insert u h_b) hs_b) := by
      intro h_a hh_a hs_a h_b hh_b hs_b z hz_a hz_b
      by_cases hz_opp : z ∈ X_opp
      · exact hBdryToLid (hSameBdryVert z hz_opp h_a hh_a hs_a h_b hh_b hs_b hz_a hz_b)
      · have hPos_a : 0 < (h_a.erase z).card := by
          rw [Finset.card_erase_of_mem hz_a, (hLuUnpack h_a hh_a).2.1]; omega
        have hPos_b : 0 < (h_b.erase z).card := by
          rw [Finset.card_erase_of_mem hz_b, (hLuUnpack h_b hh_b).2.1]; omega
        obtain ⟨y_a, hya_er⟩ := Finset.card_pos.mp hPos_a
        obtain ⟨y_b, hyb_er⟩ := Finset.card_pos.mp hPos_b
        have hfl_a : ({u, z}, {u, z, y_a}, insert u h_a) ∈ Flags := by
          refine (hFlagIff _ _ _).mpr ⟨h_a, hh_a, {z, y_a}, z, ?_,
            Finset.card_pair (Finset.mem_erase.mp hya_er).1.symm,
            Finset.mem_insert_self _ _, hz_opp, rfl, rfl, rfl⟩
          intro q hq
          rcases Finset.mem_insert.mp hq with hq1 | hq2
          · rw [hq1]; exact hz_a
          · rw [Finset.mem_singleton.mp hq2]; exact Finset.erase_subset z h_a hya_er
        have hfl_b : ({u, z}, {u, z, y_b}, insert u h_b) ∈ Flags := by
          refine (hFlagIff _ _ _).mpr ⟨h_b, hh_b, {z, y_b}, z, ?_,
            Finset.card_pair (Finset.mem_erase.mp hyb_er).1.symm,
            Finset.mem_insert_self _ _, hz_opp, rfl, rfl, rfl⟩
          intro q hq
          rcases Finset.mem_insert.mp hq with hq1 | hq2
          · rw [hq1]; exact hz_b
          · rw [Finset.mem_singleton.mp hq2]; exact Finset.erase_subset z h_b hyb_er
        have hf_a : flagTri ⟨({u, z}, {u, z, y_a}, insert u h_a), hfl_a⟩ ∈ Lid := by
          rw [hLidEq]
          exact List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
        have hf_b : flagTri ⟨({u, z}, {u, z, y_b}, insert u h_b), hfl_b⟩ ∈ Lid := by
          rw [hLidEq]
          exact List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
        set vz := v_sd {u, z} (hFlagMemSd _ hfl_a).1
        have hs1 : lidAdj (v_sd (insert u h_a) hs_a) vz :=
          ⟨_, hf_a,
            by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inr rfl),
            by rw [hMemFlagTri, hSimpVsd]; exact Or.inl rfl⟩
        have hs2 : lidAdj vz (v_sd (insert u h_b) hs_b) :=
          ⟨_, hf_b,
            by rw [hMemFlagTri, hSimpVsd]; exact Or.inl rfl,
            by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inr rfl)⟩
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single hs1) (Relation.ReflTransGen.single hs2)

    refine ⟨?_, ?_⟩
    · obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil Lid hLidNe
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hLidCard3 f₀ hf₀]; omega)
      exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, hx₀⟩⟩
    · intro x hx y hy
      rcases (Finset.mem_filter.mp hx).2 with ⟨fx, hfx_mem, hx_fx⟩
      rcases (Finset.mem_filter.mp hy).2 with ⟨fy, hfy_mem, hy_fy⟩
      have hfx_lid := hfx_mem
      have hfy_lid := hfy_mem
      rw [hLidEq] at hfx_mem hfy_mem
      rcases List.mem_map.mp hfx_mem with ⟨⟨⟨s₁_x, s₂_x, s₃_x⟩, hfl_x⟩, _, rfl⟩
      rcases List.mem_map.mp hfy_mem with ⟨⟨⟨s₁_y, s₂_y, s₃_y⟩, hfl_y⟩, _, rfl⟩
      obtain ⟨g₁, hg₁, e₁, w₁, he₁_sub, _, hw₁_e1, _, rfl, rfl, rfl⟩ :=
        (hFlagIff s₁_x s₂_x s₃_x).mp hfl_x
      obtain ⟨g₂, hg₂, e₂, w₂, he₂_sub, _, hw₂_e2, _, rfl, rfl, rfl⟩ :=
        (hFlagIff s₁_y s₂_y s₃_y).mp hfl_y
      set hs3_1 := (hFlagMemSd _ hfl_x).2.2
      set hs3_2 := (hFlagMemSd _ hfl_y).2.2
      have hx_g1 : Relation.ReflTransGen lidAdj x (v_sd (insert u g₁) hs3_1) :=
        Relation.ReflTransGen.single ⟨_, hfx_lid, hx_fx,
          by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inr rfl)⟩
      have hg2_y : Relation.ReflTransGen lidAdj (v_sd (insert u g₂) hs3_2) y :=
        Relation.ReflTransGen.single ⟨_, hfy_lid,
          by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inr rfl), hy_fy⟩
      have hw₁_g1 : w₁ ∈ g₁ := he₁_sub hw₁_e1
      have hw₂_g2 : w₂ ∈ g₂ := he₂_sub hw₂_e2
      have hw₁_V0 : w₁ ∈ surf2Verts M.n L_u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₁, hg₁, hw₁_g1⟩
      have hw₂_V0 : w₂ ∈ surf2Verts M.n L_u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₂, hg₂, hw₂_g2⟩
      have hWalkL := hDiskL.2.2.2.2.2.1.2 w₁ hw₁_V0 w₂ hw₂_V0
      have hg1_g2 : Relation.ReflTransGen lidAdj
          (v_sd (insert u g₁) hs3_1) (v_sd (insert u g₂) hs3_2) := by
        refine @Relation.ReflTransGen.head_induction_on _ _ w₂
          (fun a _ => ∀ (h_cur : Finset (Fin M.n)) (hh_cur : h_cur ∈ L_u)
            (hs_cur : insert u h_cur ∈ fc1cSdFinset M),
            a ∈ h_cur →
            Relation.ReflTransGen lidAdj (v_sd (insert u h_cur) hs_cur) (v_sd (insert u g₂) hs3_2))
          w₁ hWalkL
          (fun h_cur hh_cur hs_cur hw₂_cur =>
            hShareVert h_cur hh_cur hs_cur g₂ hg₂ hs3_2 w₂ hw₂_cur hw₂_g2)
          ?_ g₁ hg₁ hs3_1 hw₁_g1
        intro a m ham _ ih h_cur hh_cur hs_cur ha_cur
        rcases ham with ⟨h_mid, hh_mid, ha_mid, hm_mid⟩
        have hs_mid : insert u h_mid ∈ fc1cSdFinset M :=
          (hLuUnpack h_mid hh_mid).2.2.2.2 (insert u h_mid)
            (Finset.mem_insert_self u h_mid) Finset.Subset.rfl
        exact Relation.ReflTransGen.trans
          (hShareVert h_cur hh_cur hs_cur h_mid hh_mid hs_mid a ha_cur ha_mid)
          (ih h_mid hh_mid hs_mid hm_mid)
      exact Relation.ReflTransGen.trans hx_g1 (Relation.ReflTransGen.trans hg1_g2 hg2_y)

  
  have hEuler1 : ((surf2Verts (fc1cSdCard M) Lid).card : ℤ) -
      ((surf2Edges (fc1cSdCard M) Lid).card : ℤ) + (Lid.length : ℤ) = 1 := by
    
    have hHandshake : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
        tris.Nodup →
        (∀ f ∈ tris, f.card = 3) →
        (∀ e ∈ surf2Edges N tris,
          (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
        2 * (surf2Edges N tris).card = 3 * tris.length + (surf2BdryEdges N tris).card := by
      intro N tris hNd hC3 hM12
      let E := surf2Edges N tris
      let B := surf2BdryEdges N tris
      let F := tris.toFinset
      have hFcard : F.card = tris.length := List.toFinset_card_of_nodup hNd
      let S : ℕ := ∑ e ∈ E, ∑ f ∈ F, (if e ⊆ f then (1 : ℕ) else 0)
      have hS_by_f : S = 3 * tris.length := by
        dsimp only [S]
        rw [Finset.sum_comm]
        have hEachF : ∀ f ∈ F, (∑ e ∈ E, (if e ⊆ f then (1 : ℕ) else 0)) = 3 := by
          intro f hf
          rw [Finset.sum_boole, Nat.cast_id]
          have hf_mem : f ∈ tris := List.mem_toFinset.mp hf
          have hEqPow : E.filter (fun e => e ⊆ f) = f.powersetCard 2 := by
            ext e
            simp only [E, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_powersetCard]
            exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, f, hf_mem, h.1⟩, h.1⟩⟩
          rw [hEqPow, Finset.card_powersetCard, hC3 f hf_mem]
          decide
        rw [Finset.sum_congr rfl hEachF, Finset.sum_const_nat (fun _ _ => rfl), hFcard, mul_comm]
      have hS_by_e : S + B.card = 2 * E.card := by
        have hEachE : ∀ e ∈ E,
            (∑ f ∈ F, (if e ⊆ f then (1 : ℕ) else 0)) = if e ∈ B then 1 else 2 := by
          intro e he
          rw [Finset.sum_boole, Nat.cast_id]
          have hFltEq : F.filter (fun f => e ⊆ f) =
              (tris.filter (fun f => decide (e ⊆ f))).toFinset := by
            ext f; simp [F, decide_eq_true_eq]
          rw [hFltEq, List.toFinset_card_of_nodup (hNd.filter _)]
          by_cases heb : e ∈ B
          · simp only [heb, ↓reduceIte]; exact (Finset.mem_filter.mp heb).2
          · simp only [heb, ↓reduceIte]
            rcases hM12 e he with h1 | h2
            · exact False.elim (heb (Finset.mem_filter.mpr ⟨he, h1⟩))
            · exact h2
        have hB_sum : B.card = ∑ e ∈ E, (if e ∈ B then (1 : ℕ) else 0) := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hSub : E.filter (fun e => e ∈ B) = B := by
            ext e
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
          rw [hSub]
        dsimp only [S]
        rw [Finset.sum_congr rfl hEachE, hB_sum, ← Finset.sum_add_distrib]
        have hTwo : ∀ e ∈ E, ((if e ∈ B then (1 : ℕ) else 2) + (if e ∈ B then 1 else 0)) = 2 := by
          intro e _; split_ifs <;> rfl
        rw [Finset.sum_congr rfl hTwo, Finset.sum_const_nat (fun _ _ => rfl), mul_comm]
      dsimp only [E, B] at hS_by_e
      omega

    let V₀ := surf2Verts M.n L_u
    let E₀ := surf2Edges M.n L_u
    let E_bdry := surf2BdryEdges M.n L_u
    let F₀ := L_u.toFinset
    let d := E_bdry.card
    let V_Lid := surf2Verts (fc1cSdCard M) Lid
    let E_Lid := surf2Edges (fc1cSdCard M) Lid
    let B_Lid := surf2BdryEdges (fc1cSdCard M) Lid

    have hF0_card : F₀.card = L_u.length := List.toFinset_card_of_nodup hDiskL.2.1
    have hHand_Lu : 2 * E₀.card = 3 * F₀.card + d := by
      rw [hF0_card]
      exact hHandshake M.n L_u hDiskL.2.1 hDiskL.2.2.1 hDiskL.2.2.2.1
    have hHand_Lid : 2 * E_Lid.card = 3 * Lid.length + B_Lid.card :=
      hHandshake (fc1cSdCard M) Lid hLidNodup hLidCard3 hLidMult12

    
    have hVbdry_eq_d : (V₀ ∩ X_opp).card = d := by
      let V_b := V₀ ∩ X_opp
      let T₁ : ℕ := ∑ v ∈ V_b, ∑ e₀ ∈ E_bdry, (if v ∈ e₀ then (1 : ℕ) else 0)
      have hT1_e : T₁ = 2 * d := by
        dsimp only [T₁]
        rw [Finset.sum_comm]
        have hEachE : ∀ e₀ ∈ E_bdry, (∑ v ∈ V_b, (if v ∈ e₀ then (1 : ℕ) else 0)) = 2 := by
          intro e₀ he₀
          rw [Finset.sum_boole, Nat.cast_id]
          have he₀_e := (Finset.mem_filter.mp he₀).1
          rcases (Finset.mem_filter.mp he₀_e).2 with ⟨he₀_c2, g, hg, he₀_sub⟩
          have he₀_opp : e₀ ⊆ X_opp := (hEdgeCh e₀ he₀_e).mp he₀
          have hSub : V_b.filter (fun v => v ∈ e₀) = e₀ := by
            ext v
            simp only [V_b, V₀, surf2Verts, Finset.mem_filter, Finset.mem_inter,
              Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun hv => ⟨⟨⟨g, hg, he₀_sub hv⟩, he₀_opp hv⟩, hv⟩⟩
          rw [hSub, he₀_c2]
        rw [Finset.sum_congr rfl hEachE, Finset.sum_const_nat (fun _ _ => rfl), mul_comm]
      have hT1_v : T₁ = 2 * V_b.card := by
        dsimp only [T₁]
        have hEachV : ∀ v ∈ V_b, (∑ e₀ ∈ E_bdry, (if v ∈ e₀ then (1 : ℕ) else 0)) = 2 := by
          intro v hv
          rw [Finset.sum_boole, Nat.cast_id]
          rcases Finset.mem_inter.mp hv with ⟨hv_V0, hv_opp⟩
          have hv_hasB := (hVertCh v hv_V0).mpr hv_opp
          obtain ⟨hMemLk_v, hLenLk_v⟩ := hLkDegUniv M.n L_u v
          let lkE_v := (L_u.filter (fun g => decide (v ∈ g))).map (fun g => g \ {v})
          let lkV_v := Finset.univ.filter (fun x => ∃ s ∈ lkE_v, x ∈ s)
          have hCard2 := ((hDiskL.2.2.2.2.1 v hv_V0).2.1 hv_hasB).1
          rw [← hCard2]
          refine (Finset.card_bij (fun x _ => ({v, x} : Finset (Fin M.n))) ?_ ?_ ?_).symm
          · intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hx_lk, hlen1⟩
            obtain ⟨hxv, he_vx⟩ := (hMemLk_v x).mp hx_lk
            rw [hLenLk_v x hxv] at hlen1
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he_vx, hlen1⟩,
              Finset.mem_insert_self v {x}⟩
          · intro x₁ hx₁ x₂ hx₂ hEq
            have hne1 : v ≠ x₁ := ((hMemLk_v x₁).mp (Finset.mem_filter.mp hx₁).1).1.symm
            have hne2 : v ≠ x₂ := ((hMemLk_v x₂).mp (Finset.mem_filter.mp hx₂).1).1.symm
            have hSing : ({x₁} : Finset (Fin M.n)) = {x₂} := by
              calc ({x₁} : Finset (Fin M.n)) = ({v, x₁} : Finset (Fin M.n)).erase v :=
                  (Finset.erase_insert (by simp [hne1])).symm
                _ = ({v, x₂} : Finset (Fin M.n)).erase v := by rw [hEq]
                _ = {x₂} := Finset.erase_insert (by simp [hne2])
            exact Finset.singleton_injective hSing
          · intro e₀ he₀_f
            rcases Finset.mem_filter.mp he₀_f with ⟨he₀_b, hv_e0⟩
            rcases Finset.mem_filter.mp he₀_b with ⟨he₀_e, hlen1⟩
            have he₀_c2 : e₀.card = 2 := (Finset.mem_filter.mp he₀_e).2.1
            have hCard1 : (e₀.erase v).card = 1 := by
              rw [Finset.card_erase_of_mem hv_e0, he₀_c2]
            obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hCard1
            have hx_er : x ∈ e₀.erase v := hx_eq ▸ Finset.mem_singleton_self x
            have hxv : x ≠ v := (Finset.mem_erase.mp hx_er).1
            have he₀_pair : ({v, x} : Finset (Fin M.n)) = e₀ := by
              rw [← hx_eq, Finset.insert_erase hv_e0]
            refine ⟨x, Finset.mem_filter.mpr ⟨(hMemLk_v x).mpr ⟨hxv, he₀_pair.symm ▸ he₀_e⟩, ?_⟩,
              he₀_pair⟩
            rw [hLenLk_v x hxv, he₀_pair]; exact hlen1
        rw [Finset.sum_congr rfl hEachV, Finset.sum_const_nat (fun _ _ => rfl), mul_comm]
      dsimp only [V_b] at hT1_v
      omega

    have hV0_split : (V₀ \ X_opp).card + d = V₀.card := by
      rw [← hVbdry_eq_d]; exact Finset.card_sdiff_add_card_inter V₀ X_opp
    have hE0_split : (E₀ \ E_bdry).card + d = E₀.card := by
      have hInter : E₀ ∩ E_bdry = E_bdry := by
        ext e; simp only [Finset.mem_inter, E_bdry, surf2BdryEdges, E₀, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      have := Finset.card_sdiff_add_card_inter E₀ E_bdry
      rwa [hInter] at this
    
    let F₀_2 := F₀.filter (fun g => (g ∩ X_opp).card = 2)
    have hF02_eq_d : F₀_2.card = d := by
      let T₂ : ℕ := ∑ e₀ ∈ E_bdry, ∑ g ∈ F₀, (if e₀ ⊆ g then (1 : ℕ) else 0)
      have hT2_e : T₂ = d := by
        dsimp only [T₂]
        have hEachE : ∀ e₀ ∈ E_bdry, (∑ g ∈ F₀, (if e₀ ⊆ g then (1 : ℕ) else 0)) = 1 := by
          intro e₀ he₀
          rw [Finset.sum_boole, Nat.cast_id]
          have hFlt : F₀.filter (fun g => e₀ ⊆ g) =
              (L_u.filter (fun g => decide (e₀ ⊆ g))).toFinset := by
            ext g; simp [F₀, decide_eq_true_eq]
          rw [hFlt, List.toFinset_card_of_nodup (hDiskL.2.1.filter _)]
          exact (Finset.mem_filter.mp he₀).2
        rw [Finset.sum_congr rfl hEachE, Finset.sum_const_nat (fun _ _ => rfl), mul_one]
      have hT2_g : T₂ = F₀_2.card := by
        dsimp only [T₂]
        rw [Finset.sum_comm]
        have hEachG : ∀ g ∈ F₀,
            (∑ e₀ ∈ E_bdry, (if e₀ ⊆ g then (1 : ℕ) else 0)) = if g ∈ F₀_2 then 1 else 0 := by
          intro g hg_F0
          rw [Finset.sum_boole, Nat.cast_id]
          have hg : g ∈ L_u := List.mem_toFinset.mp hg_F0
          have hg_c3 : g.card = 3 := (hLuUnpack g hg).2.1
          have hg_inter_lt : (g ∩ X_opp).card < 3 := by
            rw [← hg_c3]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩)
            intro hEq
            exact hNoAll g hg (fun z hz => (Finset.mem_inter.mp (hEq ▸ hz)).2)
          by_cases hg2 : g ∈ F₀_2
          · simp only [hg2, ↓reduceIte]
            have hc2 : (g ∩ X_opp).card = 2 := (Finset.mem_filter.mp hg2).2
            have he_star_e : g ∩ X_opp ∈ E₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, g, hg, Finset.inter_subset_left⟩
            have he_star_b : g ∩ X_opp ∈ E_bdry :=
              (hEdgeCh (g ∩ X_opp) he_star_e).mpr Finset.inter_subset_right
            have hSingEq : E_bdry.filter (fun e₀ => e₀ ⊆ g) = {g ∩ X_opp} := by
              ext e₀
              simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨he₀_b, he₀_g⟩
                have he₀_e := (Finset.mem_filter.mp he₀_b).1
                have he₀_c2 := (Finset.mem_filter.mp he₀_e).2.1
                have he₀_opp := (hEdgeCh e₀ he₀_e).mp he₀_b
                exact Finset.eq_of_subset_of_card_le (Finset.subset_inter he₀_g he₀_opp)
                  (by omega)
              · rintro rfl; exact ⟨he_star_b, Finset.inter_subset_left⟩
            rw [hSingEq, Finset.card_singleton]
          · simp only [hg2, ↓reduceIte]
            have hc_ne2 : (g ∩ X_opp).card ≠ 2 :=
              fun h => hg2 (Finset.mem_filter.mpr ⟨hg_F0, h⟩)
            have hc_le1 : (g ∩ X_opp).card ≤ 1 := by omega
            refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
            intro e₀ he₀_f
            rcases Finset.mem_filter.mp he₀_f with ⟨he₀_b, he₀_g⟩
            have he₀_e := (Finset.mem_filter.mp he₀_b).1
            have he₀_c2 := (Finset.mem_filter.mp he₀_e).2.1
            have he₀_opp := (hEdgeCh e₀ he₀_e).mp he₀_b
            have h2le1 : e₀.card ≤ (g ∩ X_opp).card :=
              Finset.card_le_card (Finset.subset_inter he₀_g he₀_opp)
            omega
        rw [Finset.sum_congr rfl hEachG, Finset.sum_boole, Nat.cast_id]
        have hSub : F₀.filter (fun g => g ∈ F₀_2) = F₀_2 := by
          ext g; simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
        rw [hSub]
      omega

    
    have hVLid_sum : V_Lid.card + 2 * d = V₀.card + E₀.card + F₀.card := by
      let V₂ := V_Lid.filter (fun x => (simpOf x).card = 2)
      let V₃ := V_Lid.filter (fun x => (simpOf x).card = 3)
      let V₄ := V_Lid.filter (fun x => (simpOf x).card = 4)
      have hDisj23 : Disjoint V₂ V₃ := by
        rw [Finset.disjoint_left]
        intro x hx2 hx3
        have c2 := (Finset.mem_filter.mp hx2).2
        have c3 := (Finset.mem_filter.mp hx3).2
        omega
      have hDisj23_4 : Disjoint (V₂ ∪ V₃) V₄ := by
        rw [Finset.disjoint_left]
        intro x hx23 hx4
        have c4 := (Finset.mem_filter.mp hx4).2
        rcases Finset.mem_union.mp hx23 with hx2 | hx3
        · have c2 := (Finset.mem_filter.mp hx2).2; omega
        · have c3 := (Finset.mem_filter.mp hx3).2; omega
      have hUnionEq : V_Lid = (V₂ ∪ V₃) ∪ V₄ := by
        ext x
        simp only [V₂, V₃, V₄, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨f, hf_mem, hx_f⟩
          rw [hLidEq] at hf_mem
          rcases List.mem_map.mp hf_mem with ⟨⟨fl, hfl⟩, _, rfl⟩
          obtain ⟨hc1, hc2, hc3⟩ := hFlagCards fl hfl
          rcases (hMemFlagTri ⟨fl, hfl⟩ x).mp hx_f with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨hx, by rw [h1]; exact hc1⟩)
          · exact Or.inl (Or.inr ⟨hx, by rw [h2]; exact hc2⟩)
          · exact Or.inr ⟨hx, by rw [h3]; exact hc3⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      have hV_part : V_Lid.card = V₂.card + V₃.card + V₄.card := by
        rw [hUnionEq, Finset.card_union_of_disjoint hDisj23_4,
          Finset.card_union_of_disjoint hDisj23]

      
      have hV2_card : V₂.card = (V₀ \ X_opp).card := by
        have hSd_w : ∀ w ∈ V₀ \ X_opp, ({u, w} : Finset (Fin M.n)) ∈ fc1cSdFinset M := by
          intro w hw
          rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2 with ⟨g, hg, hw_g⟩
          refine (hLuUnpack g hg).2.2.2.2 {u, w} (Finset.mem_insert_self u {w}) ?_
          intro z hz
          rcases Finset.mem_insert.mp hz with hzu | hzw
          · rw [hzu]; exact Finset.mem_insert_self u g
          · rw [Finset.mem_singleton.mp hzw]; exact Finset.mem_insert_of_mem hw_g
        refine (Finset.card_bij (fun w hw => v_sd {u, w} (hSd_w w hw)) ?_ ?_ ?_).symm
        · intro w hw
          rcases Finset.mem_sdiff.mp hw with ⟨hw_V0, hw_not⟩
          rcases (Finset.mem_filter.mp hw_V0).2 with ⟨g, hg, hw_g⟩
          have hPos : 0 < (g.erase w).card := by
            rw [Finset.card_erase_of_mem hw_g, (hLuUnpack g hg).2.1]; omega
          obtain ⟨y, hy_er⟩ := Finset.card_pos.mp hPos
          have hfl : ({u, w}, {u, w, y}, insert u g) ∈ Flags := by
            refine (hFlagIff _ _ _).mpr ⟨g, hg, {w, y}, w, ?_,
              Finset.card_pair (Finset.mem_erase.mp hy_er).1.symm,
              Finset.mem_insert_self _ _, hw_not, rfl, rfl, rfl⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with hzw | hzy
            · rw [hzw]; exact hw_g
            · rw [Finset.mem_singleton.mp hzy]; exact Finset.erase_subset w g hy_er
          have hf_lid : flagTri ⟨({u, w}, {u, w, y}, insert u g), hfl⟩ ∈ Lid := by
            rw [hLidEq]
            exact List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
          have hwu : u ≠ w := fun h => hw_not (h ▸ hu_opp)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hf_lid,
              by rw [hMemFlagTri, hSimpVsd]; exact Or.inl rfl⟩,
             by rw [hSimpVsd]; exact Finset.card_pair hwu⟩
        · intro w₁ hw₁ w₂ hw₂ hEq
          have hSetEq : ({u, w₁} : Finset (Fin M.n)) = {u, w₂} := by
            have := congrArg simpOf hEq; rwa [hSimpVsd, hSimpVsd] at this
          have hne1 : u ≠ w₁ := fun h => (Finset.mem_sdiff.mp hw₁).2 (h ▸ hu_opp)
          have hne2 : u ≠ w₂ := fun h => (Finset.mem_sdiff.mp hw₂).2 (h ▸ hu_opp)
          have hSing : ({w₁} : Finset (Fin M.n)) = {w₂} := by
            calc ({w₁} : Finset (Fin M.n)) = ({u, w₁} : Finset (Fin M.n)).erase u :=
                (Finset.erase_insert (by simp [hne1])).symm
              _ = ({u, w₂} : Finset (Fin M.n)).erase u := by rw [hSetEq]
              _ = {w₂} := Finset.erase_insert (by simp [hne2])
          exact Finset.singleton_injective hSing
        · intro x hx2
          rcases Finset.mem_filter.mp hx2 with ⟨hx_V, hc2⟩
          rcases (Finset.mem_filter.mp hx_V).2 with ⟨f, hf_mem, hx_f⟩
          rw [hLidEq] at hf_mem
          rcases List.mem_map.mp hf_mem with ⟨⟨⟨s₁, s₂, s₃⟩, hfl⟩, _, rfl⟩
          obtain ⟨fc1, fc2, fc3⟩ := hFlagCards (s₁, s₂, s₃) hfl
          dsimp only at fc1 fc2 fc3
          have hs1_eq : simpOf x = s₁ := by
            rcases (hMemFlagTri ⟨(s₁, s₂, s₃), hfl⟩ x).mp hx_f with h | h | h
            · exact h
            · exfalso; dsimp only at h; have := congrArg Finset.card h; omega
            · exfalso; dsimp only at h; have := congrArg Finset.card h; omega
          obtain ⟨g, hg, e₀, w, he0_sub, _, hw_e0, hw_not, rfl, rfl, rfl⟩ :=
            (hFlagIff s₁ s₂ s₃).mp hfl
          have hw_sdiff : w ∈ V₀ \ X_opp :=
            Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, he0_sub hw_e0⟩, hw_not⟩
          refine ⟨w, hw_sdiff, ?_⟩
          apply hSimpInj
          rw [hSimpVsd, hs1_eq]

      
      have hV3_card : V₃.card = (E₀ \ E_bdry).card := by
        have hSd_e0 : ∀ e₀ ∈ E₀ \ E_bdry, insert u e₀ ∈ fc1cSdFinset M := by
          intro e₀ he₀
          rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp he₀).1).2.2 with ⟨g, hg, he0_sub⟩
          exact (hLuUnpack g hg).2.2.2.2 (insert u e₀)
            (Finset.mem_insert_self u e₀) (Finset.insert_subset_insert u he0_sub)
        refine (Finset.card_bij (fun e₀ he₀ => v_sd (insert u e₀) (hSd_e0 e₀ he₀)) ?_ ?_ ?_).symm
        · intro e₀ he₀
          rcases Finset.mem_sdiff.mp he₀ with ⟨he0_E0, he0_nb⟩
          rcases (Finset.mem_filter.mp he0_E0).2 with ⟨he0_c2, g, hg, he0_sub⟩
          have he0_not_opp : ¬ (e₀ ⊆ X_opp) :=
            fun hsub => he0_nb ((hEdgeCh e₀ he0_E0).mpr hsub)
          obtain ⟨w, hw_e0, hw_not⟩ := Finset.not_subset.mp he0_not_opp
          have hfl : ({u, w}, insert u e₀, insert u g) ∈ Flags :=
            (hFlagIff _ _ _).mpr ⟨g, hg, e₀, w, he0_sub, he0_c2, hw_e0, hw_not, rfl, rfl, rfl⟩
          have hf_lid : flagTri ⟨({u, w}, insert u e₀, insert u g), hfl⟩ ∈ Lid := by
            rw [hLidEq]
            exact List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
          have hu_not_e0 : u ∉ e₀ := fun h => (hLuUnpack g hg).1 (he0_sub h)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hf_lid,
              by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inl rfl)⟩,
             by rw [hSimpVsd, Finset.card_insert_of_notMem hu_not_e0, he0_c2]⟩
        · intro e₁ he₁ e₂ he₂ hEq
          have hSetEq : insert u e₁ = insert u e₂ := by
            have := congrArg simpOf hEq; rwa [hSimpVsd, hSimpVsd] at this
          rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp he₁).1).2.2 with ⟨g₁, hg₁, hsub1⟩
          rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp he₂).1).2.2 with ⟨g₂, hg₂, hsub2⟩
          have hu1 : u ∉ e₁ := fun h => (hLuUnpack g₁ hg₁).1 (hsub1 h)
          have hu2 : u ∉ e₂ := fun h => (hLuUnpack g₂ hg₂).1 (hsub2 h)
          calc e₁ = (insert u e₁).erase u := (Finset.erase_insert hu1).symm
            _ = (insert u e₂).erase u := by rw [hSetEq]
            _ = e₂ := Finset.erase_insert hu2
        · intro x hx3
          rcases Finset.mem_filter.mp hx3 with ⟨hx_V, hc3⟩
          rcases (Finset.mem_filter.mp hx_V).2 with ⟨f, hf_mem, hx_f⟩
          rw [hLidEq] at hf_mem
          rcases List.mem_map.mp hf_mem with ⟨⟨⟨s₁, s₂, s₃⟩, hfl⟩, _, rfl⟩
          obtain ⟨fc1, fc2, fc3⟩ := hFlagCards (s₁, s₂, s₃) hfl
          dsimp only at fc1 fc2 fc3
          have hs2_eq : simpOf x = s₂ := by
            rcases (hMemFlagTri ⟨(s₁, s₂, s₃), hfl⟩ x).mp hx_f with h | h | h
            · exfalso; dsimp only at h; have := congrArg Finset.card h; omega
            · exact h
            · exfalso; dsimp only at h; have := congrArg Finset.card h; omega
          obtain ⟨g, hg, e₀, w, he0_sub, he0_c2, hw_e0, hw_not, rfl, rfl, rfl⟩ :=
            (hFlagIff s₁ s₂ s₃).mp hfl
          have he0_E0 : e₀ ∈ E₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0_c2, g, hg, he0_sub⟩
          have he0_nb : e₀ ∉ E_bdry :=
            fun hb => hw_not (((hEdgeCh e₀ he0_E0).mp hb) hw_e0)
          refine ⟨e₀, Finset.mem_sdiff.mpr ⟨he0_E0, he0_nb⟩, ?_⟩
          apply hSimpInj
          rw [hSimpVsd, hs2_eq]

      
      have hV4_card : V₄.card = F₀.card := by
        have hSd_g : ∀ g ∈ F₀, insert u g ∈ fc1cSdFinset M := by
          intro g hg_F0
          exact (hLuUnpack g (List.mem_toFinset.mp hg_F0)).2.2.2.2 (insert u g)
            (Finset.mem_insert_self u g) Finset.Subset.rfl
        refine (Finset.card_bij (fun g hg => v_sd (insert u g) (hSd_g g hg)) ?_ ?_ ?_).symm
        · intro g hg_F0
          have hg := List.mem_toFinset.mp hg_F0
          obtain ⟨w, hw_g, hw_not⟩ := Finset.not_subset.mp (hNoAll g hg)
          have hPos : 0 < (g.erase w).card := by
            rw [Finset.card_erase_of_mem hw_g, (hLuUnpack g hg).2.1]; omega
          obtain ⟨y, hy_er⟩ := Finset.card_pos.mp hPos
          have hfl : ({u, w}, {u, w, y}, insert u g) ∈ Flags := by
            refine (hFlagIff _ _ _).mpr ⟨g, hg, {w, y}, w, ?_,
              Finset.card_pair (Finset.mem_erase.mp hy_er).1.symm,
              Finset.mem_insert_self _ _, hw_not, rfl, rfl, rfl⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with hzw | hzy
            · rw [hzw]; exact hw_g
            · rw [Finset.mem_singleton.mp hzy]; exact Finset.erase_subset w g hy_er
          have hf_lid : flagTri ⟨({u, w}, {u, w, y}, insert u g), hfl⟩ ∈ Lid := by
            rw [hLidEq]
            exact List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hf_lid,
              by rw [hMemFlagTri, hSimpVsd]; exact Or.inr (Or.inr rfl)⟩,
             by rw [hSimpVsd]; exact (hLuUnpack g hg).2.2.1⟩
        · intro g₁ hg₁ g₂ hg₂ hEq
          have hSetEq : insert u g₁ = insert u g₂ := by
            have := congrArg simpOf hEq; rwa [hSimpVsd, hSimpVsd] at this
          have hu1 := (hLuUnpack g₁ (List.mem_toFinset.mp hg₁)).1
          have hu2 := (hLuUnpack g₂ (List.mem_toFinset.mp hg₂)).1
          calc g₁ = (insert u g₁).erase u := (Finset.erase_insert hu1).symm
            _ = (insert u g₂).erase u := by rw [hSetEq]
            _ = g₂ := Finset.erase_insert hu2
        · intro x hx4
          rcases Finset.mem_filter.mp hx4 with ⟨hx_V, hc4⟩
          rcases (Finset.mem_filter.mp hx_V).2 with ⟨f, hf_mem, hx_f⟩
          rw [hLidEq] at hf_mem
          rcases List.mem_map.mp hf_mem with ⟨⟨⟨s₁, s₂, s₃⟩, hfl⟩, _, rfl⟩
          obtain ⟨fc1, fc2, fc3⟩ := hFlagCards (s₁, s₂, s₃) hfl
          dsimp only at fc1 fc2 fc3
          have hs3_eq : simpOf x = s₃ := by
            rcases (hMemFlagTri ⟨(s₁, s₂, s₃), hfl⟩ x).mp hx_f with h | h | h
            · exfalso; dsimp only at h; have := congrArg Finset.card h; omega
            · exfalso; dsimp only at h; have := congrArg Finset.card h; omega
            · exact h
          obtain ⟨g, hg, _, _, _, _, _, _, rfl, rfl, rfl⟩ := (hFlagIff s₁ s₂ s₃).mp hfl
          refine ⟨g, List.mem_toFinset.mpr hg, ?_⟩
          apply hSimpInj
          rw [hSimpVsd, hs3_eq]

      omega

    
    have hLidBdry_sum : (Lid.length + B_Lid.card) + 2 * d = 6 * F₀.card := by
      have hLid_len_sum : Lid.length = ∑ g ∈ F₀, 2 * (g \ X_opp).card := by
        have hLenEqCard : Lid.length = Flags.card := by
          rw [hLidEq, List.length_map, Finset.length_toList, Finset.card_attach]
        rw [hLenEqCard]
        let Sig_F := F₀.sigma (fun g => (g \ X_opp).sigma (fun w => g.erase w))
        have hBijF : Flags.card = Sig_F.card := by
          refine (Finset.card_bij
            (fun q _ => ({u, q.2.1}, {u, q.2.1, q.2.2}, insert u q.1)) ?_ ?_ ?_).symm
          · rintro ⟨g, ⟨w, y⟩⟩ hq
            rcases Finset.mem_sigma.mp hq with ⟨hg_F0, hwy⟩
            rcases Finset.mem_sigma.mp hwy with ⟨hw_sdiff, hy_er⟩
            rcases Finset.mem_sdiff.mp hw_sdiff with ⟨hw_g, hw_not⟩
            refine (hFlagIff _ _ _).mpr ⟨g, List.mem_toFinset.mp hg_F0, {w, y}, w, ?_,
              Finset.card_pair (Finset.mem_erase.mp hy_er).1.symm,
              Finset.mem_insert_self _ _, hw_not, rfl, rfl, rfl⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with hzw | hzy
            · rw [hzw]; exact hw_g
            · rw [Finset.mem_singleton.mp hzy]; exact Finset.erase_subset w g hy_er
          · rintro ⟨g₁, ⟨w₁, y₁⟩⟩ hq₁ ⟨g₂, ⟨w₂, y₂⟩⟩ hq₂ hEq
            rcases Finset.mem_sigma.mp hq₁ with ⟨hg₁_F0, hwy₁⟩
            rcases Finset.mem_sigma.mp hwy₁ with ⟨hw₁_sd, hy₁_er⟩
            rcases Finset.mem_sigma.mp hq₂ with ⟨hg₂_F0, hwy₂⟩
            rcases Finset.mem_sigma.mp hwy₂ with ⟨hw₂_sd, hy₂_er⟩
            have hu1 := (hLuUnpack g₁ (List.mem_toFinset.mp hg₁_F0)).1
            have hu2 := (hLuUnpack g₂ (List.mem_toFinset.mp hg₂_F0)).1
            have hg_eq : g₁ = g₂ := by
              have hs3Eq : insert u g₁ = insert u g₂ := congrArg (fun p => p.2.2) hEq
              calc g₁ = (insert u g₁).erase u := (Finset.erase_insert hu1).symm
                _ = (insert u g₂).erase u := by rw [hs3Eq]
                _ = g₂ := Finset.erase_insert hu2
            subst hg_eq
            have hwu1 : u ≠ w₁ := fun h => hu1 (h ▸ (Finset.mem_sdiff.mp hw₁_sd).1)
            have hwu2 : u ≠ w₂ := fun h => hu1 (h ▸ (Finset.mem_sdiff.mp hw₂_sd).1)
            have hw_eq : w₁ = w₂ := by
              have hs1Eq : ({u, w₁} : Finset (Fin M.n)) = {u, w₂} := congrArg Prod.fst hEq
              have hSing : ({w₁} : Finset (Fin M.n)) = {w₂} := by
                calc ({w₁} : Finset (Fin M.n)) = ({u, w₁} : Finset (Fin M.n)).erase u :=
                    (Finset.erase_insert (by simp [hwu1])).symm
                  _ = ({u, w₂} : Finset (Fin M.n)).erase u := by rw [hs1Eq]
                  _ = {w₂} := Finset.erase_insert (by simp [hwu2])
              exact Finset.singleton_injective hSing
            subst hw_eq
            have hu_wy1 : u ∉ ({w₁, y₁} : Finset (Fin M.n)) := by
              intro h
              rcases Finset.mem_insert.mp h with h1 | h2
              · exact hwu1 h1
              · exact hu1 (Finset.mem_singleton.mp h2 ▸ Finset.erase_subset w₁ g₁ hy₁_er)
            have hu_wy2 : u ∉ ({w₁, y₂} : Finset (Fin M.n)) := by
              intro h
              rcases Finset.mem_insert.mp h with h1 | h2
              · exact hwu1 h1
              · exact hu1 (Finset.mem_singleton.mp h2 ▸ Finset.erase_subset w₁ g₁ hy₂_er)
            have hy_eq : y₁ = y₂ := by
              have hs2Eq : insert u ({w₁, y₁} : Finset (Fin M.n)) = insert u {w₁, y₂} :=
                congrArg (fun p => p.2.1) hEq
              have hwyEq : ({w₁, y₁} : Finset (Fin M.n)) = {w₁, y₂} := by
                calc ({w₁, y₁} : Finset (Fin M.n)) =
                    (insert u ({w₁, y₁} : Finset (Fin M.n))).erase u :=
                      (Finset.erase_insert hu_wy1).symm
                  _ = (insert u ({w₁, y₂} : Finset (Fin M.n))).erase u := by rw [hs2Eq]
                  _ = {w₁, y₂} := Finset.erase_insert hu_wy2
              have hw_y1 : w₁ ∉ ({y₁} : Finset (Fin M.n)) :=
                by simp [(Finset.mem_erase.mp hy₁_er).1.symm]
              have hw_y2 : w₁ ∉ ({y₂} : Finset (Fin M.n)) :=
                by simp [(Finset.mem_erase.mp hy₂_er).1.symm]
              have hSing : ({y₁} : Finset (Fin M.n)) = {y₂} := by
                calc ({y₁} : Finset (Fin M.n)) = ({w₁, y₁} : Finset (Fin M.n)).erase w₁ :=
                    (Finset.erase_insert hw_y1).symm
                  _ = ({w₁, y₂} : Finset (Fin M.n)).erase w₁ := by rw [hwyEq]
                  _ = {y₂} := Finset.erase_insert hw_y2
              exact Finset.singleton_injective hSing
            subst hy_eq; rfl
          · rintro ⟨s₁, s₂, s₃⟩ hfl
            obtain ⟨g, hg, e₀, w, he0_sub, he0_c2, hw_e0, hw_not, rfl, rfl, rfl⟩ :=
              (hFlagIff s₁ s₂ s₃).mp hfl
            have hCard1 : (e₀.erase w).card = 1 := by
              rw [Finset.card_erase_of_mem hw_e0, he0_c2]
            obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hCard1
            have hy_er_e0 : y ∈ e₀.erase w := hy_eq ▸ Finset.mem_singleton_self y
            have hy_er_g : y ∈ g.erase w :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy_er_e0).1,
                he0_sub (Finset.erase_subset w e₀ hy_er_e0)⟩
            have he0_pair : e₀ = {w, y} := by rw [← Finset.insert_erase hw_e0, hy_eq]
            refine ⟨⟨g, ⟨w, y⟩⟩, Finset.mem_sigma.mpr ⟨List.mem_toFinset.mpr hg,
              Finset.mem_sigma.mpr ⟨Finset.mem_sdiff.mpr ⟨he0_sub hw_e0, hw_not⟩, hy_er_g⟩⟩, ?_⟩
            rw [he0_pair]
        rw [hBijF, Finset.card_sigma]
        refine Finset.sum_congr rfl (fun g hg_F0 => ?_)
        rw [Finset.card_sigma]
        have hg := List.mem_toFinset.mp hg_F0
        have hEachW : ∀ w ∈ g \ X_opp, (g.erase w).card = 2 := by
          intro w hw
          rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hw).1, (hLuUnpack g hg).2.1]
        rw [Finset.sum_congr rfl hEachW, Finset.sum_const_nat (fun _ _ => rfl), mul_comm]

      have hBLid_sum : B_Lid.card = ∑ g ∈ F₀, (g ∩ X_opp).card * (g \ X_opp).card := by
        let Sig_B := F₀.sigma (fun g => (g ∩ X_opp) ×ˢ (g \ X_opp))
        have hSd_2 : ∀ q ∈ Sig_B, ({u, q.2.1, q.2.2} : Finset (Fin M.n)) ∈ fc1cSdFinset M := by
          rintro ⟨g, ⟨u₁, w⟩⟩ hq
          rcases Finset.mem_sigma.mp hq with ⟨hg_F0, hp⟩
          rcases Finset.mem_product.mp hp with ⟨hu₁_g, hw_g⟩
          refine (hLuUnpack g (List.mem_toFinset.mp hg_F0)).2.2.2.2
            {u, u₁, w} (Finset.mem_insert_self u _) ?_
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz1 | hz2 | hz3
          · rw [hz1]; exact Finset.mem_insert_self u g
          · rw [hz2]; exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hu₁_g).1
          · rw [hz3]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hw_g).1
        have hSd_3 : ∀ q ∈ Sig_B, insert u q.1 ∈ fc1cSdFinset M := by
          rintro ⟨g, _⟩ hq
          exact (hLuUnpack g (List.mem_toFinset.mp (Finset.mem_sigma.mp hq).1)).2.2.2.2
            (insert u g) (Finset.mem_insert_self u g) Finset.Subset.rfl
        have hBijB : B_Lid.card = Sig_B.card := by
          refine (Finset.card_bij
            (fun q hq => ({v_sd {u, q.2.1, q.2.2} (hSd_2 q hq),
                           v_sd (insert u q.1) (hSd_3 q hq)} : Finset _))
            ?_ ?_ ?_).symm
          · rintro ⟨g, ⟨u₁, w⟩⟩ hq
            rcases Finset.mem_sigma.mp hq with ⟨hg_F0, hp⟩
            rcases Finset.mem_product.mp hp with ⟨hu₁_g, hw_g⟩
            exact (hBdryLidIff _).mpr ⟨g, u₁, w, hSd_2 _ hq, hSd_3 _ hq,
              List.mem_toFinset.mp hg_F0, hu₁_g, hw_g, rfl⟩
          · rintro ⟨g₁, ⟨u₁, w₁⟩⟩ hq₁ ⟨g₂, ⟨u₂, w₂⟩⟩ hq₂ hEq
            rcases Finset.mem_sigma.mp hq₁ with ⟨hg₁_F0, hp₁⟩
            rcases Finset.mem_product.mp hp₁ with ⟨hu₁_g, hw₁_g⟩
            rcases Finset.mem_sigma.mp hq₂ with ⟨hg₂_F0, hp₂⟩
            rcases Finset.mem_product.mp hp₂ with ⟨hu₂_g, hw₂_g⟩
            have hg₁ := List.mem_toFinset.mp hg₁_F0
            have hg₂ := List.mem_toFinset.mp hg₂_F0
            have hc2_1 : ({u, u₁, w₁} : Finset (Fin M.n)).card = 3 := by
              have hne : u₁ ≠ w₁ :=
                fun h => (Finset.mem_sdiff.mp hw₁_g).2 (h ▸ (Finset.mem_inter.mp hu₁_g).2)
              have hu_not : u ∉ ({u₁, w₁} : Finset (Fin M.n)) := by
                intro h
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact (hLuUnpack g₁ hg₁).1 (h1 ▸ (Finset.mem_inter.mp hu₁_g).1)
                · exact (hLuUnpack g₁ hg₁).1
                    (Finset.mem_singleton.mp h2 ▸ (Finset.mem_sdiff.mp hw₁_g).1)
              rw [show ({u, u₁, w₁} : Finset (Fin M.n)) = insert u {u₁, w₁} from rfl,
                Finset.card_insert_of_notMem hu_not, Finset.card_pair hne]
            have hc2_2 : ({u, u₂, w₂} : Finset (Fin M.n)).card = 3 := by
              have hne : u₂ ≠ w₂ :=
                fun h => (Finset.mem_sdiff.mp hw₂_g).2 (h ▸ (Finset.mem_inter.mp hu₂_g).2)
              have hu_not : u ∉ ({u₂, w₂} : Finset (Fin M.n)) := by
                intro h
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact (hLuUnpack g₂ hg₂).1 (h1 ▸ (Finset.mem_inter.mp hu₂_g).1)
                · exact (hLuUnpack g₂ hg₂).1
                    (Finset.mem_singleton.mp h2 ▸ (Finset.mem_sdiff.mp hw₂_g).1)
              rw [show ({u, u₂, w₂} : Finset (Fin M.n)) = insert u {u₂, w₂} from rfl,
                Finset.card_insert_of_notMem hu_not, Finset.card_pair hne]
            have hIn3 : v_sd (insert u g₁) (hSd_3 _ hq₁) ∈
                ({v_sd {u, u₂, w₂} (hSd_2 _ hq₂), v_sd (insert u g₂) (hSd_3 _ hq₂)} : Finset _) := by
              rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hV3Eq : v_sd (insert u g₁) (hSd_3 _ hq₁) = v_sd (insert u g₂) (hSd_3 _ hq₂) := by
              rcases Finset.mem_insert.mp hIn3 with h1 | h2
              · exfalso
                have := congrArg (fun z => (simpOf z).card) h1
                rw [hSimpVsd, hSimpVsd, (hLuUnpack g₁ hg₁).2.2.1, hc2_2] at this; omega
              · exact Finset.mem_singleton.mp h2
            have hg_eq : g₁ = g₂ := by
              have hInsEq : insert u g₁ = insert u g₂ := by
                have := congrArg simpOf hV3Eq; rwa [hSimpVsd, hSimpVsd] at this
              calc g₁ = (insert u g₁).erase u := (Finset.erase_insert (hLuUnpack g₁ hg₁).1).symm
                _ = (insert u g₂).erase u := by rw [hInsEq]
                _ = g₂ := Finset.erase_insert (hLuUnpack g₂ hg₂).1
            subst hg_eq
            have hIn2 : v_sd {u, u₁, w₁} (hSd_2 _ hq₁) ∈
                ({v_sd {u, u₂, w₂} (hSd_2 _ hq₂), v_sd (insert u g₁) (hSd_3 _ hq₂)} : Finset _) := by
              rw [← hEq]; exact Finset.mem_insert_self _ _
            have hV2Eq : v_sd {u, u₁, w₁} (hSd_2 _ hq₁) = v_sd {u, u₂, w₂} (hSd_2 _ hq₂) := by
              rcases Finset.mem_insert.mp hIn2 with h1 | h2
              · exact h1
              · exfalso
                have := congrArg (fun z => (simpOf z).card) (Finset.mem_singleton.mp h2)
                rw [hSimpVsd, hSimpVsd, hc2_1, (hLuUnpack g₁ hg₁).2.2.1] at this; omega
            have hSet2Eq : ({u, u₁, w₁} : Finset (Fin M.n)) = {u, u₂, w₂} := by
              have := congrArg simpOf hV2Eq; rwa [hSimpVsd, hSimpVsd] at this
            have hSdiffH : ∀ (a b : Fin M.n),
                a ∈ X_opp → b ∉ X_opp → ({u, a, b} : Finset (Fin M.n)) \ X_opp = {b} := by
              intro a b ha hb
              ext z
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hz1 | hz2 | hz3, hzn⟩
                · exact False.elim (hzn (hz1 ▸ hu_opp))
                · exact False.elim (hzn (hz2 ▸ ha))
                · exact hz3
              · intro hzb; rw [hzb]; exact ⟨Or.inr (Or.inr rfl), hb⟩
            have hInterH : ∀ (a b : Fin M.n),
                a ∈ g₁ ∩ X_opp → b ∉ X_opp →
                (({u, a, b} : Finset (Fin M.n)) ∩ X_opp).erase u = {a} := by
              intro a b ha hb
              have hau : a ≠ u := fun h => (hLuUnpack g₁ hg₁).1 (h ▸ (Finset.mem_inter.mp ha).1)
              ext z
              simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hzu, hz1 | hz2 | hz3, hzo⟩
                · exact False.elim (hzu hz1)
                · exact hz2
                · exact False.elim (hb (hz3 ▸ hzo))
              · intro hza; rw [hza]; exact ⟨hau, Or.inr (Or.inl rfl), (Finset.mem_inter.mp ha).2⟩
            have hw_eq : w₁ = w₂ := by
              have := congrArg (fun s => s \ X_opp) hSet2Eq
              rw [hSdiffH u₁ w₁ (Finset.mem_inter.mp hu₁_g).2 (Finset.mem_sdiff.mp hw₁_g).2,
                  hSdiffH u₂ w₂ (Finset.mem_inter.mp hu₂_g).2 (Finset.mem_sdiff.mp hw₂_g).2] at this
              exact Finset.singleton_injective this
            have hu_eq : u₁ = u₂ := by
              have := congrArg (fun s => (s ∩ X_opp).erase u) hSet2Eq
              rw [hInterH u₁ w₁ hu₁_g (Finset.mem_sdiff.mp hw₁_g).2,
                  hInterH u₂ w₂ hu₂_g (Finset.mem_sdiff.mp hw₂_g).2] at this
              exact Finset.singleton_injective this
            subst hw_eq; subst hu_eq; rfl
          · intro e_lid hb_lid
            obtain ⟨g, u₁, w, hs2, hs3, hg, hu₁_g, hw_g, rfl⟩ := (hBdryLidIff e_lid).mp hb_lid
            exact ⟨⟨g, (u₁, w)⟩,
              Finset.mem_sigma.mpr ⟨List.mem_toFinset.mpr hg, Finset.mem_product.mpr ⟨hu₁_g, hw_g⟩⟩,
              rfl⟩
        rw [hBijB, Finset.card_sigma]
        exact Finset.sum_congr rfl (fun _ _ => Finset.card_product _ _)

      have h2d_sum : 2 * d = ∑ g ∈ F₀, (if g ∈ F₀_2 then (2 : ℕ) else 0) := by
        have hSub : F₀.filter (fun g => g ∈ F₀_2) = F₀_2 := by
          ext g; simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
        have hEqSum : (∑ g ∈ F₀, (if g ∈ F₀_2 then (2 : ℕ) else 0)) =
            2 * (∑ g ∈ F₀, (if g ∈ F₀_2 then (1 : ℕ) else 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          split_ifs <;> rfl
        rw [hEqSum, Finset.sum_boole, Nat.cast_id, hSub, hF02_eq_d]

      rw [hLid_len_sum, hBLid_sum, ← Finset.sum_add_distrib, h2d_sum, ← Finset.sum_add_distrib]
      have hPerTri : ∀ g ∈ F₀,
          (2 * (g \ X_opp).card + (g ∩ X_opp).card * (g \ X_opp).card) +
            (if g ∈ F₀_2 then 2 else 0) = 6 := by
        intro g hg_F0
        have hg := List.mem_toFinset.mp hg_F0
        have hg_c3 := (hLuUnpack g hg).2.1
        have hSum3 : (g \ X_opp).card + (g ∩ X_opp).card = 3 := by
          rw [Finset.card_sdiff_add_card_inter, hg_c3]
        have hg_lt3 : (g ∩ X_opp).card < 3 := by
          rw [← hg_c3]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩)
          intro hEq
          exact hNoAll g hg (fun z hz => (Finset.mem_inter.mp (hEq ▸ hz)).2)
        by_cases hg2 : g ∈ F₀_2
        · simp only [hg2, ↓reduceIte]
          have hk2 : (g ∩ X_opp).card = 2 := (Finset.mem_filter.mp hg2).2
          have hs1 : (g \ X_opp).card = 1 := by omega
          rw [hk2, hs1]
        · simp only [hg2, ↓reduceIte]
          have hk_ne2 : (g ∩ X_opp).card ≠ 2 :=
            fun h => hg2 (Finset.mem_filter.mpr ⟨hg_F0, h⟩)
          have hk01 : (g ∩ X_opp).card = 0 ∨ (g ∩ X_opp).card = 1 := by omega
          rcases hk01 with hk0 | hk1
          · have hs3 : (g \ X_opp).card = 3 := by omega
            rw [hk0, hs3]
          · have hs2 : (g \ X_opp).card = 2 := by omega
            rw [hk1, hs2]
      rw [Finset.sum_congr rfl hPerTri, Finset.sum_const_nat (fun _ _ => rfl), mul_comm]

    have hEuler_Lu : (V₀.card : ℤ) - (E₀.card : ℤ) + (F₀.card : ℤ) = 1 := by
      rw [hF0_card]
      exact hDiskL.2.2.2.2.2.2.2.2

    dsimp only [V_Lid, E_Lid] at hHand_Lid hVLid_sum
    omega

  exact ⟨⟨hLidNe, hLidNodup, hLidCard3, hLidMult12, hLkValid, hSurfConn,
    hBdryNe, hBdryConn, hEuler1⟩, hBdryLidIff, hFlagProps, hTetBdry⟩


theorem cut2sh_canonical_edge_rim_half : ∀ (M : ZHCombMan3)
      (X_opp : Finset (Fin M.n))
      (tris_C_opp : List (Finset (Fin M.n)))
      (V_act : Finset (Fin M.n)),
      (M.tets.map zhTetFinset).Nodup →
      (∀ t' ∈ M.tets, (zhTetFinset t').card = 4) →
      (∀ f' ∈ tris_C_opp, f'.card = 3 ∧ f' ⊆ X_opp ∧
        ∃! t₀ : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
          t₀ ∈ M.tets ∧ f' ⊆ zhTetFinset t₀) →
      (∀ u ∈ V_act,
        u ∈ X_opp ∧
        let L_u := fc1s1LkTris M u
        IsCombDisk2 M.n L_u ∧
        (∀ g ∈ L_u, ¬ (g ⊆ X_opp)) ∧
        (∀ e₀ : Finset (Fin M.n),
          e₀ ∈ surf2BdryEdges M.n L_u ↔
            (e₀.card = 2 ∧ u ∉ e₀ ∧ insert u e₀ ∈ tris_C_opp)) ∧
        (∀ e₀ ∈ surf2Edges M.n L_u,
          e₀ ∈ surf2BdryEdges M.n L_u ↔ e₀ ⊆ X_opp) ∧
        (∀ v ∈ surf2Verts M.n L_u,
          (∃ e₀ ∈ surf2BdryEdges M.n L_u, v ∈ e₀) ↔ v ∈ X_opp)) →
      ∃ rimHalfOf : Finset (Fin M.n) → Finset (Fin M.n) → List (Finset (Fin M.n)),
        (∀ u ∈ V_act, ∀ u₁ u₂ : Fin M.n,
          u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
          ({u, u₁, u₂} : Finset (Fin M.n)) ∈ tris_C_opp →
          let e : Finset (Fin M.n) := {u, u₁}
          let f' : Finset (Fin M.n) := {u, u₁, u₂}
          let rh := rimHalfOf e f'
          2 ≤ rh.length ∧
          rh.Nodup ∧
          (∀ s ∈ rh, s ∈ fc1cSdFinset M ∧ e ⊆ s ∧ (s \ X_opp).Nonempty) ∧
          (∀ (r : ℕ) (hr : r + 1 < rh.length), (rh[r]'(Nat.lt_of_succ_lt hr)) ∩ X_opp = e) ∧
          (∀ hL : rh.length - 1 < rh.length,
            ∃ t₀ ∈ M.tets, f' ⊆ zhTetFinset t₀ ∧ rh[rh.length - 1]'hL = zhTetFinset t₀) ∧
          (∀ (k : ℕ) (hk : k + 1 < rh.length),
            ∃ t_k ∈ M.tets, ∃ w_k : Fin M.n,
              w_k ∉ X_opp ∧
              insert w_k e ⊂ zhTetFinset t_k ∧
              (({rh[k]'(Nat.lt_of_succ_lt hk), rh[k + 1]'hk} : Finset (Finset (Fin M.n))) =
                {insert w_k e, zhTetFinset t_k})) ∧
          (∀ u'₂ : Fin M.n, u'₂ ≠ u → u'₂ ≠ u₁ →
            ({u, u₁, u'₂} : Finset (Fin M.n)) ∈ tris_C_opp →
            ∀ (h0 : 0 < rh.length) (h0' : 0 < (rimHalfOf e {u, u₁, u'₂}).length),
              rh[0]'h0 = (rimHalfOf e {u, u₁, u'₂})[0]'h0')) ∧
        (∀ u ∈ V_act, ∀ g ∈ fc1s1LkTris M u, ∀ u₁ ∈ g ∩ X_opp, ∀ w ∈ g \ X_opp,
          ∃ u₂ : Fin M.n,
            u₁ ≠ u ∧ u₂ ≠ u ∧ u₁ ≠ u₂ ∧
            ({u, u₁, u₂} : Finset (Fin M.n)) ∈ tris_C_opp ∧
            let rh := rimHalfOf {u, u₁} {u, u₁, u₂}
            ∃ (k : ℕ) (hk : k + 1 < rh.length),
              ({rh[k]'(Nat.lt_of_succ_lt hk), rh[k + 1]'hk} : Finset (Finset (Fin M.n))) =
                {({u, u₁, w} : Finset (Fin M.n)), insert u g}) :=
by
  intro M X_opp tris_C_opp V_act _hTetsNodup hTetCard hTrisOpp hAct
  have hIdxCongr : ∀ {α : Type} (xs : List α) {i j : ℕ} {hi : i < xs.length} {hj : j < xs.length},
      i = j → xs[i]'hi = xs[j]'hj := by
    rintro _ _ _ _ _ _ rfl
    rfl
  have hListGetEq : ∀ {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) {i j : ℕ}
      {h₁ : i < l₁.length} {h₂ : j < l₂.length}, i = j → l₁[i]'h₁ = l₂[j]'h₂ := by
    rintro _ _ _ rfl _ _ _ _ rfl
    rfl

  
  let walkStep : (Finset (Finset (Fin M.n)) → Fin M.n → List (Fin M.n)) →
      Finset (Finset (Fin M.n)) → Fin M.n → List (Fin M.n) :=
    fun recFn E_rem cur =>
      let inc := E_rem.filter (fun s => cur ∈ s)
      if h1 : inc.card = 1 then
        let s₀ := Classical.choose (Finset.card_eq_one.mp h1)
        let rem_v := s₀.erase cur
        if hv : rem_v.card = 1 then
          let nxt := Classical.choose (Finset.card_eq_one.mp hv)
          cur :: recFn (E_rem.erase s₀) nxt
        else [cur]
      else [cur]
  let walkEdgePath : ℕ → Finset (Finset (Fin M.n)) → Fin M.n → List (Fin M.n) :=
    Nat.rec (fun _ cur => [cur]) (fun _ ih => walkStep ih)
  let edgeLk : Finset (Fin M.n) → Finset (Finset (Fin M.n)) := fun e =>
    ((M.tets.filter (fun t => decide (e ⊆ zhTetFinset t))).map (fun t => zhTetFinset t \ e)).toFinset
  let fullRimElem : Finset (Fin M.n) → (vs : List (Fin M.n)) → 3 ≤ vs.length →
      Fin (2 * (vs.length - 2) + 1) → Finset (Fin M.n) :=
    fun e vs _h i =>
      if i.val % 2 = 0 then
        e ∪ {vs[i.val / 2]'(by omega), vs[i.val / 2 + 1]'(by omega)}
      else
        insert (vs[i.val / 2 + 1]'(by omega)) e
  let fullRim : Finset (Fin M.n) → List (Fin M.n) → List (Finset (Fin M.n)) :=
    fun e vs => if h : 3 ≤ vs.length then List.ofFn (fullRimElem e vs h) else []
  let rimHalfFromVerts : Finset (Fin M.n) → List (Fin M.n) → List (Finset (Fin M.n)) :=
    fun e vs => ((fullRim e vs).take (vs.length - 1)).reverse
  let rimHalfOf : Finset (Fin M.n) → Finset (Fin M.n) → List (Finset (Fin M.n)) :=
    fun e f' =>
      if h : (f' \ e).card = 1 then
        let v_start := Classical.choose (Finset.card_eq_one.mp h)
        let E_lk := edgeLk e
        rimHalfFromVerts e (walkEdgePath E_lk.card E_lk v_start)
      else []

  
  let eOfList : List (Fin M.n) → Finset (Finset (Fin M.n)) := fun ws =>
    (Finset.univ : Finset (Fin (ws.length - 1))).image (fun j =>
      {ws[j.val]'(by omega), ws[j.val + 1]'(by omega)})
  have heOfList_mem : ∀ (ws : List (Fin M.n)) (s : Finset (Fin M.n)),
      s ∈ eOfList ws ↔
        ∃ (j : ℕ) (hj : j + 1 < ws.length), s = {ws[j]'(Nat.lt_of_succ_lt hj), ws[j + 1]'hj} := by
    intro ws s
    dsimp only [eOfList]
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, _, rfl⟩
      exact ⟨j.val, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, by omega⟩, Finset.mem_univ _, rfl⟩
  have heOfList_verts : ∀ (ws : List (Fin M.n)) (s : Finset (Fin M.n)),
      s ∈ eOfList ws → ∀ z ∈ s, z ∈ ws := by
    intro ws s hs z hz
    obtain ⟨j, hj, rfl⟩ := (heOfList_mem ws s).mp hs
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact List.getElem_mem (Nat.lt_of_succ_lt hj)
    · rw [Finset.mem_singleton.mp hz']
      exact List.getElem_mem hj
  have heOfList_singleton : ∀ x : Fin M.n, eOfList [x] = ∅ := by
    intro x
    ext s
    rw [heOfList_mem]
    simp only [List.length_singleton, Finset.notMem_empty, iff_false, not_exists]
    intro j hj
    omega
  have heOfList_cons2 : ∀ (x y : Fin M.n) (rest : List (Fin M.n)),
      eOfList (x :: y :: rest) = insert ({x, y} : Finset (Fin M.n)) (eOfList (y :: rest)) := by
    intro x y rest
    ext s
    rw [Finset.mem_insert, heOfList_mem, heOfList_mem]
    constructor
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => exact Or.inl rfl
      | succ k =>
        refine Or.inr ⟨k, ?_, rfl⟩
        simp only [List.length_cons] at hj ⊢
        omega
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · refine ⟨k + 1, ?_, rfl⟩
        simp only [List.length_cons] at hk ⊢
        omega
  have heOfList_rev_sub : ∀ ws : List (Fin M.n), eOfList ws.reverse ⊆ eOfList ws := by
    intro ws s hs
    obtain ⟨j, hj, rfl⟩ := (heOfList_mem ws.reverse s).mp hs
    rw [List.length_reverse] at hj
    have hj0 : j < ws.reverse.length := by rw [List.length_reverse]; omega
    have hj1 : j + 1 < ws.reverse.length := by rw [List.length_reverse]; exact hj
    let k : ℕ := ws.length - 2 - j
    have hk : k + 1 < ws.length := by omega
    rw [heOfList_mem]
    refine ⟨k, hk, ?_⟩
    rw [List.getElem_reverse hj0, List.getElem_reverse hj1]
    have h1 : ws[ws.length - 1 - j]'(by omega) = ws[k + 1]'hk :=
      hIdxCongr ws (by omega)
    have h2 : ws[ws.length - 1 - (j + 1)]'(by omega) = ws[k]'(Nat.lt_of_succ_lt hk) :=
      hIdxCongr ws (by omega)
    rw [h1, h2, Finset.pair_comm]
  have heOfList_reverse : ∀ ws : List (Fin M.n), eOfList ws.reverse = eOfList ws := by
    intro ws
    refine Finset.Subset.antisymm (heOfList_rev_sub ws) ?_
    have h := heOfList_rev_sub ws.reverse
    rwa [List.reverse_reverse] at h

  
  have hWalkReplay : ∀ (ws : List (Fin M.n)) (hlen : 1 ≤ ws.length), ws.Nodup →
      walkEdgePath (eOfList ws).card (eOfList ws) (ws[0]'(by omega)) = ws := by
    intro ws
    induction ws with
    | nil =>
      intro hlen
      simp at hlen
    | cons x tl ih =>
      cases tl with
      | nil =>
        intro _ _
        simp only [heOfList_singleton, Finset.card_empty]
        rfl
      | cons y rest =>
        intro _ hnodup
        rcases List.nodup_cons.mp hnodup with ⟨hx_not_mem, hyr_nodup⟩
        have hxy_ne : x ≠ y := fun hEq => hx_not_mem (hEq ▸ List.mem_cons_self)
        let E' : Finset (Finset (Fin M.n)) := eOfList (y :: rest)
        have hx_not_in_E' : ∀ s ∈ E', x ∉ s :=
          fun s hs hxs => hx_not_mem (heOfList_verts (y :: rest) s hs x hxs)
        have hxy_not_E' : ({x, y} : Finset (Fin M.n)) ∉ E' :=
          fun hmem => hx_not_in_E' {x, y} hmem (Finset.mem_insert_self x {y})
        have hE_eq : eOfList (x :: y :: rest) = insert ({x, y} : Finset (Fin M.n)) E' :=
          heOfList_cons2 x y rest
        have hCard_eq : (eOfList (x :: y :: rest)).card = E'.card + 1 := by
          rw [hE_eq, Finset.card_insert_of_notMem hxy_not_E']
        let E_cur := insert ({x, y} : Finset (Fin M.n)) E'
        have hInc_eq : E_cur.filter (fun s => x ∈ s) = {({x, y} : Finset (Fin M.n))} := by
          ext s
          simp only [E_cur, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | hs', hxs⟩
            · rfl
            · exact False.elim (hx_not_in_E' s hs' hxs)
          · rintro rfl
            exact ⟨Or.inl rfl, Finset.mem_insert_self x {y}⟩
        have h1 : (E_cur.filter (fun s => x ∈ s)).card = 1 := by
          rw [hInc_eq, Finset.card_singleton]
        let s₀ := Classical.choose (Finset.card_eq_one.mp h1)
        have hs₀_spec : E_cur.filter (fun s => x ∈ s) = {s₀} :=
          Classical.choose_spec (Finset.card_eq_one.mp h1)
        have hs₀_eq : s₀ = ({x, y} : Finset (Fin M.n)) :=
          Finset.singleton_injective (hs₀_spec.symm.trans hInc_eq)
        have hErase_v : s₀.erase x = {y} := by
          rw [hs₀_eq]
          exact Finset.erase_insert (Finset.notMem_singleton.mpr hxy_ne)
        have hv : (s₀.erase x).card = 1 := by
          rw [hErase_v, Finset.card_singleton]
        let nxt := Classical.choose (Finset.card_eq_one.mp hv)
        have hnxt_spec : s₀.erase x = {nxt} :=
          Classical.choose_spec (Finset.card_eq_one.mp hv)
        have hnxt_eq : nxt = y :=
          Finset.singleton_injective (hnxt_spec.symm.trans hErase_v)
        have hErase_E : E_cur.erase s₀ = E' := by
          rw [hs₀_eq]
          exact Finset.erase_insert hxy_not_E'
        change walkEdgePath (eOfList (x :: y :: rest)).card (eOfList (x :: y :: rest)) x =
          x :: y :: rest
        rw [hCard_eq, hE_eq]
        change walkStep (walkEdgePath E'.card) E_cur x = x :: y :: rest
        dsimp only [walkStep]
        rw [dif_pos h1, dif_pos hv]
        change x :: walkEdgePath E'.card (E_cur.erase s₀) nxt = x :: y :: rest
        rw [hErase_E, hnxt_eq]
        congr 1
        exact ih (by simp) hyr_nodup

  
  let degOf : Finset (Finset (Fin M.n)) → Fin M.n → ℕ :=
    fun E x => (E.filter (fun s => x ∈ s)).card
  have hPillar1 : ∀ (E_G : Finset (Finset (Fin M.n))),
      let V_G : Finset (Fin M.n) := Finset.univ.filter (fun v => ∃ s ∈ E_G, v ∈ s)
      (∀ s ∈ E_G, s.card = 2) →
      (∀ x ∈ V_G, ∀ y ∈ V_G, Relation.ReflTransGen (fun p q => ∃ s ∈ E_G, p ∈ s ∧ q ∈ s) x y) →
      (V_G.filter (fun x => degOf E_G x = 1)).card = 2 →
      (∀ x ∈ V_G, degOf E_G x = 1 ∨ degOf E_G x = 2) →
      ∀ a ∈ V_G, degOf E_G a = 1 →
      let vs := walkEdgePath E_G.card E_G a
      2 ≤ vs.length ∧
      vs.Nodup ∧
      (∀ v : Fin M.n, v ∈ vs ↔ v ∈ V_G) ∧
      (∀ h0 : 0 < vs.length, vs[0]'h0 = a) ∧
      (∀ hL : vs.length - 1 < vs.length,
        let b := vs[vs.length - 1]'hL
        b ≠ a ∧
        b ∈ V_G ∧
        degOf E_G b = 1 ∧
        walkEdgePath E_G.card E_G b = vs.reverse ∧
        (∀ x ∈ V_G, degOf E_G x = 1 ↔ (x = a ∨ x = b))) ∧
      (∀ s : Finset (Fin M.n),
        s ∈ E_G ↔ ∃ (j : ℕ) (hj : j + 1 < vs.length), s = {vs[j]'(Nat.lt_of_succ_lt hj), vs[j + 1]'hj}) := by
    intro E_G V_G hUnif hConn hDeg1Card hDeg12 a ha_V ha_deg
    let D₁ : Finset (Fin M.n) := V_G.filter (fun x => degOf E_G x = 1)
    have ha_D₁ : a ∈ D₁ := Finset.mem_filter.mpr ⟨ha_V, ha_deg⟩
    have hEraseCard : (D₁.erase a).card = 1 := by
      rw [Finset.card_erase_of_mem ha_D₁, hDeg1Card]
    obtain ⟨b, hb_sing⟩ := Finset.card_eq_one.mp hEraseCard
    have hb_er : b ∈ D₁.erase a := by rw [hb_sing]; exact Finset.mem_singleton_self b
    rcases Finset.mem_erase.mp hb_er with ⟨hb_ne_a, hb_D₁⟩
    rcases Finset.mem_filter.mp hb_D₁ with ⟨hb_V, hb_deg⟩
    have hD₁_eq : D₁ = {a, b} := by
      rw [← Finset.insert_erase ha_D₁, hb_sing]
    have hDeg1_iff : ∀ x ∈ V_G, degOf E_G x = 1 ↔ (x = a ∨ x = b) := by
      intro x hx
      have : x ∈ D₁ ↔ (x = a ∨ x = b) := by
        rw [hD₁_eq, Finset.mem_insert, Finset.mem_singleton]
      rw [← this, Finset.mem_filter]
      exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    have hDeg2_other : ∀ x ∈ V_G, x ≠ a → x ≠ b → degOf E_G x = 2 := by
      intro x hx hxa hxb
      rcases hDeg12 x hx with h1 | h2
      · exfalso
        rcases (hDeg1_iff x hx).mp h1 with rfl | rfl
        · exact hxa rfl
        · exact hxb rfl
      · exact h2
    
    have hWalkInv : ∀ (fuel : ℕ) (E_rem : Finset (Finset (Fin M.n)))
        (Visited : Finset (Fin M.n)) (cur : Fin M.n),
        E_rem ⊆ E_G →
        Visited ⊆ V_G →
        cur ∈ V_G →
        E_rem.card ≤ fuel →
        cur ∉ Visited →
        b ∉ Visited →
        (∀ z ∈ Visited, degOf E_rem z = 0) →
        (cur = b → degOf E_rem b = 0) →
        (cur ≠ b → degOf E_rem cur = 1 ∧ degOf E_rem b = 1 ∧
          ∀ z ∈ V_G, z ∉ Visited → z ≠ cur → z ≠ b → degOf E_rem z = 2) →
        let ws := walkEdgePath fuel E_rem cur
        1 ≤ ws.length ∧
        ws.Nodup ∧
        (∀ h0 : 0 < ws.length, ws[0]'h0 = cur) ∧
        (∀ hL : ws.length - 1 < ws.length, ws[ws.length - 1]'hL = b) ∧
        (∀ v ∈ ws, v ∈ V_G ∧ v ∉ Visited) ∧
        ∃ E_end ⊆ E_rem,
          E_rem = eOfList ws ∪ E_end ∧
          (∀ z ∈ Visited, degOf E_end z = 0) ∧
          (∀ z ∈ ws, degOf E_end z = 0) := by
      intro fuel
      induction fuel with
      | zero =>
        intro E_rem Visited cur _ _ hCurV hFuel hCurNotVis _ hVisDeg0 hCaseEq hCaseNe
        have hcb : cur = b := by
          by_contra hne
          have h1 := (hCaseNe hne).1
          have hle : degOf E_rem cur ≤ E_rem.card :=
            Finset.card_le_card (Finset.filter_subset _ E_rem)
          omega
        subst hcb
        change 1 ≤ ([cur] : List (Fin M.n)).length ∧ _
        refine ⟨by simp, List.nodup_singleton cur, fun _ => rfl, fun _ => rfl, ?_, E_rem,
          Finset.Subset.rfl, ?_, hVisDeg0, ?_⟩
        · intro v hv
          rw [List.mem_singleton.mp hv]
          exact ⟨hCurV, hCurNotVis⟩
        · change E_rem = eOfList [cur] ∪ E_rem
          rw [heOfList_singleton, Finset.empty_union]
        · intro z hz
          rw [List.mem_singleton.mp hz]
          exact hCaseEq rfl
      | succ f ih =>
        intro E_rem Visited cur hSubE hSubV hCurV hFuel hCurNotVis hbNotVis
          hVisDeg0 hCaseEq hCaseNe
        by_cases hcb : cur = b
        · subst hcb
          have h0 : (E_rem.filter (fun s => cur ∈ s)).card = 0 := hCaseEq rfl
          have hne1 : (E_rem.filter (fun s => cur ∈ s)).card ≠ 1 := by omega
          have hEval : walkEdgePath (f + 1) E_rem cur = [cur] := by
            change walkStep (walkEdgePath f) E_rem cur = [cur]
            dsimp only [walkStep]
            rw [dif_neg hne1]
          dsimp only
          rw [hEval]
          refine ⟨by simp, List.nodup_singleton cur, fun _ => rfl, fun _ => rfl, ?_, E_rem,
            Finset.Subset.rfl, ?_, hVisDeg0, ?_⟩
          · intro v hv
            rw [List.mem_singleton.mp hv]
            exact ⟨hCurV, hCurNotVis⟩
          · rw [heOfList_singleton, Finset.empty_union]
          · intro z hz
            rw [List.mem_singleton.mp hz]
            exact h0
        · obtain ⟨hdeg_cur, hdeg_b, hdeg_other⟩ := hCaseNe hcb
          have h1 : (E_rem.filter (fun s => cur ∈ s)).card = 1 := hdeg_cur
          let s₀ := Classical.choose (Finset.card_eq_one.mp h1)
          have hs₀_spec : E_rem.filter (fun s => cur ∈ s) = {s₀} :=
            Classical.choose_spec (Finset.card_eq_one.mp h1)
          have hs₀_filt : s₀ ∈ E_rem.filter (fun s => cur ∈ s) := by
            rw [hs₀_spec]; exact Finset.mem_singleton_self s₀
          rcases Finset.mem_filter.mp hs₀_filt with ⟨hs₀_rem, hcur_s₀⟩
          have hs₀_G : s₀ ∈ E_G := hSubE hs₀_rem
          have hs₀_card : s₀.card = 2 := hUnif s₀ hs₀_G
          have hv : (s₀.erase cur).card = 1 := by
            rw [Finset.card_erase_of_mem hcur_s₀, hs₀_card]
          let nxt := Classical.choose (Finset.card_eq_one.mp hv)
          have hnxt_spec : s₀.erase cur = {nxt} :=
            Classical.choose_spec (Finset.card_eq_one.mp hv)
          have hnxt_er : nxt ∈ s₀.erase cur := by
            rw [hnxt_spec]; exact Finset.mem_singleton_self nxt
          rcases Finset.mem_erase.mp hnxt_er with ⟨hnxt_ne_cur, hnxt_s₀⟩
          have hs₀_pair : s₀ = {cur, nxt} := by
            rw [← Finset.insert_erase hcur_s₀, hnxt_spec]
          let E_rem' := E_rem.erase s₀
          let Visited' := insert cur Visited
          have hEval : walkEdgePath (f + 1) E_rem cur = cur :: walkEdgePath f E_rem' nxt := by
            change walkStep (walkEdgePath f) E_rem cur = cur :: walkEdgePath f E_rem' nxt
            dsimp only [walkStep]
            rw [dif_pos h1, dif_pos hv]
          have hnxt_V : nxt ∈ V_G :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₀, hs₀_G, hnxt_s₀⟩
          have hnxt_not_vis : nxt ∉ Visited := by
            intro hvis
            have h0 := hVisDeg0 nxt hvis
            have hpos : 0 < degOf E_rem nxt :=
              Finset.card_pos.mpr ⟨s₀, Finset.mem_filter.mpr ⟨hs₀_rem, hnxt_s₀⟩⟩
            omega
          have hnxt_not_vis' : nxt ∉ Visited' := by
            rw [Finset.mem_insert, not_or]
            exact ⟨hnxt_ne_cur, hnxt_not_vis⟩
          have hb_not_vis' : b ∉ Visited' := by
            rw [Finset.mem_insert, not_or]
            exact ⟨Ne.symm hcb, hbNotVis⟩
          have hFuel' : E_rem'.card ≤ f := by
            dsimp only [E_rem']
            rw [Finset.card_erase_of_mem hs₀_rem]
            have hpos : 1 ≤ E_rem.card := Finset.card_pos.mpr ⟨s₀, hs₀_rem⟩
            omega
          have hDegFilt : ∀ z : Fin M.n,
              E_rem'.filter (fun s => z ∈ s) = (E_rem.filter (fun s => z ∈ s)).erase s₀ :=
            fun z => Finset.filter_erase (fun s => z ∈ s) s₀ E_rem
          have hVisDeg0' : ∀ z ∈ Visited', degOf E_rem' z = 0 := by
            intro z hz
            dsimp only [degOf]
            rw [hDegFilt z]
            rcases Finset.mem_insert.mp hz with rfl | hz_old
            · rw [hs₀_spec, Finset.erase_singleton, Finset.card_empty]
            · have h0 : (E_rem.filter (fun s => z ∈ s)).card = 0 := hVisDeg0 z hz_old
              rw [Finset.card_eq_zero.mp h0, Finset.erase_empty, Finset.card_empty]
          have hDegUnchanged : ∀ z : Fin M.n, z ≠ cur → z ≠ nxt → degOf E_rem' z = degOf E_rem z := by
            intro z hzc hzn
            dsimp only [degOf]
            rw [hDegFilt z, Finset.erase_eq_of_notMem]
            intro hmem
            have hzs₀ : z ∈ s₀ := (Finset.mem_filter.mp hmem).2
            rw [hs₀_pair, Finset.mem_insert, Finset.mem_singleton] at hzs₀
            rcases hzs₀ with rfl | rfl
            · exact hzc rfl
            · exact hzn rfl
          have hs₀_in_nxt : s₀ ∈ E_rem.filter (fun s => nxt ∈ s) :=
            Finset.mem_filter.mpr ⟨hs₀_rem, hnxt_s₀⟩
          have hDegNxt : degOf E_rem' nxt = degOf E_rem nxt - 1 := by
            dsimp only [degOf]
            rw [hDegFilt nxt, Finset.card_erase_of_mem hs₀_in_nxt]
          have hCaseEq' : nxt = b → degOf E_rem' b = 0 := by
            intro hnb
            rw [← hnb, hDegNxt, hnb, hdeg_b]
          have hCaseNe' : nxt ≠ b → degOf E_rem' nxt = 1 ∧ degOf E_rem' b = 1 ∧
              ∀ z ∈ V_G, z ∉ Visited' → z ≠ nxt → z ≠ b → degOf E_rem' z = 2 := by
            intro hnb
            have hdn2 : degOf E_rem nxt = 2 :=
              hdeg_other nxt hnxt_V hnxt_not_vis hnxt_ne_cur hnb
            refine ⟨by omega, (hDegUnchanged b (Ne.symm hcb) (Ne.symm hnb)).trans hdeg_b, ?_⟩
            intro z hzV hzVis' hzn hzb
            rw [Finset.mem_insert, not_or] at hzVis'
            rw [hDegUnchanged z hzVis'.1 hzn]
            exact hdeg_other z hzV hzVis'.2 hzVis'.1 hzb
          obtain ⟨hlen', hnodup', h0', hL', hmem', E_end, hE_end_sub, hE_rem'_eq,
              hEndVis', hEndWs'⟩ :=
            ih E_rem' Visited' nxt ((Finset.erase_subset s₀ E_rem).trans hSubE)
              (Finset.insert_subset_iff.mpr ⟨hCurV, hSubV⟩) hnxt_V hFuel'
              hnxt_not_vis' hb_not_vis' hVisDeg0' hCaseEq' hCaseNe'
          dsimp only
          rw [hEval]
          have hcur_not_ws' : cur ∉ walkEdgePath f E_rem' nxt := fun hmem =>
            (hmem' cur hmem).2 (Finset.mem_insert_self cur Visited)
          refine ⟨by simp, List.nodup_cons.mpr ⟨hcur_not_ws', hnodup'⟩, fun _ => rfl, ?_, ?_,
            E_end, hE_end_sub.trans (Finset.erase_subset s₀ E_rem), ?_,
            fun z hz => hEndVis' z (Finset.mem_insert_of_mem hz), ?_⟩
          · intro hL
            have hIdxSucc :
                (cur :: walkEdgePath f E_rem' nxt)[(cur :: walkEdgePath f E_rem' nxt).length - 1]'hL =
                  (cur :: walkEdgePath f E_rem' nxt)[((walkEdgePath f E_rem' nxt).length - 1) + 1]'(by simp; omega) :=
              hIdxCongr (cur :: walkEdgePath f E_rem' nxt) (by simp; omega)
            rw [hIdxSucc, List.getElem_cons_succ]
            exact hL' (by omega)
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact ⟨hCurV, hCurNotVis⟩
            · obtain ⟨hvV, hvVis'⟩ := hmem' v hv'
              rw [Finset.mem_insert, not_or] at hvVis'
              exact ⟨hvV, hvVis'.2⟩
          · cases hws' : walkEdgePath f E_rem' nxt with
            | nil =>
              rw [hws'] at hlen'
              simp at hlen'
            | cons y tl =>
              have hy_eq : y = nxt := by
                have hRaw := h0' (by rw [hws']; simp)
                simpa [hws'] using hRaw
              rw [hy_eq, heOfList_cons2, ← hs₀_pair, Finset.insert_union]
              rw [hws', hy_eq] at hE_rem'_eq
              rw [← hE_rem'_eq, Finset.insert_erase hs₀_rem]
          · intro z hz
            rcases List.mem_cons.mp hz with hz_eq | hz'
            · rw [hz_eq]
              exact hEndVis' cur (Finset.mem_insert_self cur Visited)
            · exact hEndWs' z hz'
    
    let vs := walkEdgePath E_G.card E_G a
    obtain ⟨hlen1, hvs_nodup, hvs_0, hvs_L, hvs_memV, E_end, hE_end_sub, hEG_union, _, hEndZero⟩ :=
      hWalkInv E_G.card E_G ∅ a Finset.Subset.rfl (Finset.empty_subset _) ha_V le_rfl
        (Finset.notMem_empty a) (Finset.notMem_empty b)
        (fun _ hz => False.elim (Finset.notMem_empty _ hz))
        (fun hab => False.elim (hb_ne_a hab.symm))
        (fun _ => ⟨ha_deg, hb_deg, fun z hzV _ hza hzb => hDeg2_other z hzV hza hzb⟩)
    have hvs_len_eq : vs.length = (walkEdgePath E_G.card E_G a).length := rfl
    have hlen2 : 2 ≤ vs.length := by
      by_contra hlt2
      have hlen_eq1 : vs.length = 1 := by omega
      have ha_eq : vs[0]'(by omega) = a := hvs_0 (by omega)
      have hb_eq : vs[vs.length - 1]'(by omega) = b := hvs_L (by omega)
      have h0L : vs[0]'(by omega) = vs[vs.length - 1]'(by omega) :=
        hIdxCongr vs (by omega)
      exact hb_ne_a (hb_eq.symm.trans (h0L.symm.trans ha_eq))
    have ha_in_vs : a ∈ vs := by
      rw [← hvs_0 (by omega)]
      exact List.getElem_mem (by omega)
    have hStepClosed : ∀ {p q : Fin M.n},
        (∃ s ∈ E_G, p ∈ s ∧ q ∈ s) → p ∈ vs → q ∈ vs := by
      rintro p q ⟨s, hs_G, hps, hqs⟩ hp_vs
      rw [hEG_union] at hs_G
      rcases Finset.mem_union.mp hs_G with hs_path | hs_end
      · exact heOfList_verts vs s hs_path q hqs
      · exfalso
        have h0 := hEndZero p hp_vs
        have hpos : 0 < degOf E_end p :=
          Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs_end, hps⟩⟩
        omega
    have hPropagate : ∀ {y : Fin M.n},
        Relation.ReflTransGen (fun p q => ∃ s ∈ E_G, p ∈ s ∧ q ∈ s) a y → y ∈ vs := by
      intro y hPath
      induction hPath with
      | refl => exact ha_in_vs
      | @tail m q _ hstep ih => exact hStepClosed hstep ih
    have hVG_sub_vs : ∀ y ∈ V_G, y ∈ vs :=
      fun y hy => hPropagate (hConn a ha_V y hy)
    have hMemIff : ∀ v : Fin M.n, v ∈ vs ↔ v ∈ V_G :=
      fun v => ⟨fun hv => (hvs_memV v hv).1, hVG_sub_vs v⟩
    have hEndEmpty : E_end = ∅ := by
      ext s
      simp only [Finset.notMem_empty, iff_false]
      intro hs_end
      have hs_card : s.card = 2 := hUnif s (hE_end_sub hs_end)
      obtain ⟨x, hxs⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      have hx_V : x ∈ V_G :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hE_end_sub hs_end, hxs⟩
      have hx_vs : x ∈ vs := hVG_sub_vs x hx_V
      have h0 := hEndZero x hx_vs
      have hpos : 0 < degOf E_end x :=
        Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs_end, hxs⟩⟩
      omega
    have hEG_eq : E_G = eOfList vs := by
      rw [hEG_union, hEndEmpty, Finset.union_empty]
    have hRevWalk : walkEdgePath E_G.card E_G b = vs.reverse := by
      have hlen_rev : 1 ≤ vs.reverse.length := by rw [List.length_reverse]; omega
      have hnodup_rev : vs.reverse.Nodup := List.nodup_reverse.mpr hvs_nodup
      have hRep := hWalkReplay vs.reverse hlen_rev hnodup_rev
      rw [heOfList_reverse, ← hEG_eq] at hRep
      have hRev0 : vs.reverse[0]'(by rw [List.length_reverse]; omega) = b := by
        rw [List.getElem_reverse]
        have hIdx : vs[vs.length - 1 - 0]'(by omega) = vs[vs.length - 1]'(by omega) :=
          hIdxCongr vs (by omega)
        rw [hIdx]
        exact hvs_L (by omega)
      rwa [hRev0] at hRep
    refine ⟨hlen2, hvs_nodup, hMemIff, hvs_0, ?_, ?_⟩
    · intro hL
      have hb_eq : vs[vs.length - 1]'hL = b := hvs_L hL
      dsimp only
      rw [hb_eq]
      exact ⟨hb_ne_a, hb_V, hb_deg, hRevWalk, hDeg1_iff⟩
    · intro s
      have hMemEG : s ∈ E_G ↔ s ∈ eOfList vs := by rw [hEG_eq]
      exact hMemEG.trans (heOfList_mem vs s)

  
  have hPillar2 : ∀ u ∈ V_act, ∀ u₁ : Fin M.n,
      let L_u := fc1s1LkTris M u
      u₁ ∈ surf2Verts M.n L_u →
      u₁ ∈ X_opp →
      let e : Finset (Fin M.n) := {u, u₁}
      let E_G : Finset (Finset (Fin M.n)) := edgeLk e
      let V_G : Finset (Fin M.n) := Finset.univ.filter (fun v => ∃ s ∈ E_G, v ∈ s)
      u₁ ≠ u ∧
      e.card = 2 ∧
      e ⊆ X_opp ∧
      (∀ s ∈ E_G, s.card = 2 ∧ Disjoint e s ∧ ¬ (s ⊆ X_opp) ∧
        ∃ t ∈ M.tets, zhTetFinset t = e ∪ s) ∧
      (∀ g ∈ L_u, u₁ ∈ g → g \ {u₁} ∈ E_G ∧ insert u g = e ∪ (g \ {u₁})) ∧
      (∀ x ∈ V_G, ∀ y ∈ V_G, Relation.ReflTransGen (fun p q => ∃ s ∈ E_G, p ∈ s ∧ q ∈ s) x y) ∧
      (V_G.filter (fun x => degOf E_G x = 1)).card = 2 ∧
      (∀ x ∈ V_G, degOf E_G x = 1 ∨ degOf E_G x = 2) ∧
      (∀ x ∈ V_G, x ∉ e ∧ (degOf E_G x = 1 ↔ x ∈ X_opp)) ∧
      (∀ x : Fin M.n,
        (x ≠ u ∧ x ≠ u₁ ∧ ({u, u₁, x} : Finset (Fin M.n)) ∈ tris_C_opp) ↔
          (x ∈ V_G ∧ degOf E_G x = 1)) := by
    intro u hu u₁ L_u hu₁_V hu₁_opp e E_G V_G
    obtain ⟨hu_opp, hDisk, hNoAll, hBdryIff, hEdgeCh, hVertCh⟩ := hAct u hu
    rcases (Finset.mem_filter.mp hu₁_V).2 with ⟨g₀, hg₀_Lu, hu₁_g₀⟩
    rcases List.mem_map.mp hg₀_Lu with ⟨t_w, _, hgw_eq⟩
    have hu₁_ne : u₁ ≠ u := by
      rw [← hgw_eq] at hu₁_g₀
      simpa using (Finset.mem_sdiff.mp hu₁_g₀).2
    have he_card : e.card = 2 := Finset.card_pair hu₁_ne.symm
    have he_sub : e ⊆ X_opp :=
      Finset.insert_subset_iff.mpr ⟨hu_opp, Finset.singleton_subset_iff.mpr hu₁_opp⟩
    let lkList : List (Finset (Fin M.n)) :=
      (L_u.filter (fun g => decide (u₁ ∈ g))).map (fun g => g \ {u₁})
    let tetLkList : List (Finset (Fin M.n)) :=
      (M.tets.filter (fun t => decide (e ⊆ zhTetFinset t))).map (fun t => zhTetFinset t \ e)
    have hListsEq : lkList = tetLkList := by
      dsimp only [lkList, tetLkList, L_u, fc1s1LkTris]
      rw [List.filter_map, List.map_map, List.filter_filter]
      have hFiltEq :
          M.tets.filter (fun t => decide (u₁ ∈ zhTetFinset t \ {u}) && decide (u ∈ zhTetFinset t)) =
            M.tets.filter (fun t => decide (e ⊆ zhTetFinset t)) := by
        refine List.filter_congr fun t _ => ?_
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, e]
        constructor
        · rintro ⟨hu₁_diff, hu_t⟩
          exact Finset.insert_subset_iff.mpr
            ⟨hu_t, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hu₁_diff).1⟩
        · intro hsub
          have hu_t : u ∈ zhTetFinset t := hsub (Finset.mem_insert_self u {u₁})
          have hu₁_t : u₁ ∈ zhTetFinset t :=
            hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
          exact ⟨Finset.mem_sdiff.mpr ⟨hu₁_t, Finset.notMem_singleton.mpr hu₁_ne⟩, hu_t⟩
      dsimp only [Function.comp_apply]
      rw [hFiltEq]
      refine List.map_congr_left fun t _ => ?_
      ext z
      simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, e]
      tauto
    have hEG_toFinset : E_G = lkList.toFinset := by
      change tetLkList.toFinset = lkList.toFinset
      rw [hListsEq]
    have hlkList_nodup : lkList.Nodup := by
      refine List.Nodup.map_on ?_ (hDisk.2.1.filter _)
      intro g₁ hg₁ g₂ hg₂ hEq
      have hu₁_1 : u₁ ∈ g₁ := of_decide_eq_true (List.mem_filter.mp hg₁).2
      have hu₁_2 : u₁ ∈ g₂ := of_decide_eq_true (List.mem_filter.mp hg₂).2
      have hIns1 : insert u₁ (g₁ \ {u₁}) = g₁ := by
        ext z; by_cases hz : z = u₁ <;> simp [hz, hu₁_1]
      have hIns2 : insert u₁ (g₂ \ {u₁}) = g₂ := by
        ext z; by_cases hz : z = u₁ <;> simp [hz, hu₁_2]
      rw [← hIns1, hEq, hIns2]
    have hS_props : ∀ s ∈ E_G, s.card = 2 ∧ Disjoint e s ∧ ¬ (s ⊆ X_opp) ∧
        ∃ t ∈ M.tets, zhTetFinset t = e ∪ s := by
      intro s hs
      rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨t, ht_filt, rfl⟩
      rcases List.mem_filter.mp ht_filt with ⟨ht_mem, he_dec⟩
      have he_t : e ⊆ zhTetFinset t := of_decide_eq_true he_dec
      have hdisj : Disjoint e (zhTetFinset t \ e) := Finset.disjoint_sdiff
      have hunion : zhTetFinset t = e ∪ (zhTetFinset t \ e) :=
        (Finset.union_sdiff_of_subset he_t).symm
      have hcard2 : (zhTetFinset t \ e).card = 2 := by
        have hc4 := hTetCard t ht_mem
        rw [hunion, Finset.card_union_of_disjoint hdisj, he_card] at hc4
        omega
      have hnot_opp : ¬ (zhTetFinset t \ e ⊆ X_opp) := by
        intro hsub_s
        have hu_t : u ∈ zhTetFinset t := he_t (Finset.mem_insert_self u {u₁})
        have hg_mem : zhTetFinset t \ {u} ∈ L_u :=
          List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_mem, decide_eq_true hu_t⟩, rfl⟩
        refine hNoAll (zhTetFinset t \ {u}) hg_mem fun z hz => ?_
        have hz_t : z ∈ zhTetFinset t := (Finset.mem_sdiff.mp hz).1
        rw [hunion] at hz_t
        rcases Finset.mem_union.mp hz_t with hze | hzs
        · exact he_sub hze
        · exact hsub_s hzs
      exact ⟨hcard2, hdisj, hnot_opp, t, ht_mem, hunion⟩
    have hG_props : ∀ g ∈ L_u, u₁ ∈ g → g \ {u₁} ∈ E_G ∧ insert u g = e ∪ (g \ {u₁}) := by
      intro g hg hu₁_g
      have hmem_lk : g \ {u₁} ∈ lkList :=
        List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true hu₁_g⟩, rfl⟩
      rw [hEG_toFinset]
      refine ⟨List.mem_toFinset.mpr hmem_lk, ?_⟩
      ext z
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, e]
      constructor
      · rintro (rfl | hzg)
        · exact Or.inl (Or.inl rfl)
        · by_cases hzu₁ : z = u₁
          · exact Or.inl (Or.inr hzu₁)
          · exact Or.inr ⟨hzg, hzu₁⟩
      · rintro ((rfl | rfl) | ⟨hzg, _⟩)
        · exact Or.inl rfl
        · exact Or.inr hu₁_g
        · exact Or.inr hzg
    have hDegLenEq : ∀ x : Fin M.n,
        (lkList.filter (fun s => decide (x ∈ s))).length = degOf E_G x := by
      intro x
      have hToFin : (lkList.filter (fun s => decide (x ∈ s))).toFinset =
          E_G.filter (fun s => x ∈ s) := by
        ext s
        simp [hEG_toFinset]
      rw [← List.toFinset_card_of_nodup (hlkList_nodup.filter _), hToFin]
    let lkVerts := Finset.univ.filter (fun v => ∃ s ∈ lkList, v ∈ s)
    have hLkVertsEq : lkVerts = V_G := by
      ext v
      simp [lkVerts, V_G, hEG_toFinset]
    have hOnBdry : ∃ e₀ ∈ surf2BdryEdges M.n L_u, u₁ ∈ e₀ := (hVertCh u₁ hu₁_V).mpr hu₁_opp
    have hVertLink_u₁ := hDisk.2.2.2.2.1 u₁ hu₁_V
    have hLiftPath : ∀ {x y : Fin M.n},
        Relation.ReflTransGen (fun p q => ∃ s ∈ lkList, p ∈ s ∧ q ∈ s) x y →
        Relation.ReflTransGen (fun p q => ∃ s ∈ E_G, p ∈ s ∧ q ∈ s) x y := by
      intro x y hRaw
      induction hRaw with
      | refl => exact Relation.ReflTransGen.refl
      | @tail m q _ hstep ih =>
        rcases hstep with ⟨s, hs_lk, hms, hqs⟩
        refine Relation.ReflTransGen.tail ih ⟨s, ?_, hms, hqs⟩
        rw [hEG_toFinset]
        exact List.mem_toFinset.mpr hs_lk
    have hConn_VG : ∀ x ∈ V_G, ∀ y ∈ V_G,
        Relation.ReflTransGen (fun p q => ∃ s ∈ E_G, p ∈ s ∧ q ∈ s) x y := by
      intro x hx y hy
      rw [← hLkVertsEq] at hx hy
      exact hLiftPath (hVertLink_u₁.1.2 x hx y hy)
    have hBdryBranch := hVertLink_u₁.2.1 hOnBdry
    have hDeg1Card_VG : (V_G.filter (fun x => degOf E_G x = 1)).card = 2 := by
      have hFiltEq :
          lkVerts.filter (fun x => (lkList.filter (fun s => decide (x ∈ s))).length = 1) =
            V_G.filter (fun x => degOf E_G x = 1) := by
        ext x
        simp only [Finset.mem_filter, hLkVertsEq, hDegLenEq x]
      rw [← hFiltEq]
      exact hBdryBranch.1
    have hDeg12_VG : ∀ x ∈ V_G, degOf E_G x = 1 ∨ degOf E_G x = 2 := by
      intro x hx
      rw [← hDegLenEq x]
      rw [← hLkVertsEq] at hx
      exact hBdryBranch.2 x hx
    have hDegTriLen : ∀ x : Fin M.n, x ≠ u₁ →
        degOf E_G x = (L_u.filter (fun g => decide (({u₁, x} : Finset (Fin M.n)) ⊆ g))).length := by
      intro x hxu₁
      rw [← hDegLenEq x]
      dsimp only [lkList]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun g _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hxdiff, hu₁g⟩
        exact Finset.insert_subset_iff.mpr
          ⟨hu₁g, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hxdiff).1⟩
      · intro hsub
        have hu₁g : u₁ ∈ g := hsub (Finset.mem_insert_self u₁ {x})
        have hxg : x ∈ g := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
        exact ⟨Finset.mem_sdiff.mpr ⟨hxg, Finset.notMem_singleton.mpr hxu₁⟩, hu₁g⟩
    have hVG_char : ∀ x ∈ V_G, x ∉ e ∧ (degOf E_G x = 1 ↔ x ∈ X_opp) := by
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨s, hs_G, hxs⟩
      have hdisj : Disjoint e s := (hS_props s hs_G).2.1
      have hx_not_e : x ∉ e := fun hxe => Finset.disjoint_left.mp hdisj hxe hxs
      have hxu₁ : x ≠ u₁ := fun hEq =>
        hx_not_e (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
      have hs_lk : s ∈ lkList := List.mem_toFinset.mp (hEG_toFinset ▸ hs_G)
      rcases List.mem_map.mp hs_lk with ⟨g, hg_filt, hsg_eq⟩
      rcases List.mem_filter.mp hg_filt with ⟨hg_Lu, hu₁g_dec⟩
      have hu₁g : u₁ ∈ g := of_decide_eq_true hu₁g_dec
      have hxg : x ∈ g := by
        rw [← hsg_eq] at hxs
        exact (Finset.mem_sdiff.mp hxs).1
      have he₀_sub : ({u₁, x} : Finset (Fin M.n)) ⊆ g :=
        Finset.insert_subset_iff.mpr ⟨hu₁g, Finset.singleton_subset_iff.mpr hxg⟩
      have he₀_edge : ({u₁, x} : Finset (Fin M.n)) ∈ surf2Edges M.n L_u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hxu₁.symm, g, hg_Lu, he₀_sub⟩
      refine ⟨hx_not_e, ?_⟩
      rw [hDegTriLen x hxu₁]
      have hBdryEq : (L_u.filter (fun g => decide (({u₁, x} : Finset (Fin M.n)) ⊆ g))).length = 1 ↔
          ({u₁, x} : Finset (Fin M.n)) ∈ surf2BdryEdges M.n L_u := by
        simp only [surf2BdryEdges, Finset.mem_filter, he₀_edge, true_and]
      rw [hBdryEq, hEdgeCh _ he₀_edge]
      constructor
      · intro hsub_opp
        exact hsub_opp (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
      · intro hx_opp
        exact Finset.insert_subset_iff.mpr ⟨hu₁_opp, Finset.singleton_subset_iff.mpr hx_opp⟩
    have hTris_iff : ∀ x : Fin M.n,
        (x ≠ u ∧ x ≠ u₁ ∧ ({u, u₁, x} : Finset (Fin M.n)) ∈ tris_C_opp) ↔
          (x ∈ V_G ∧ degOf E_G x = 1) := by
      intro x
      constructor
      · rintro ⟨hxu, hxu₁, htri⟩
        let e₀ : Finset (Fin M.n) := {u₁, x}
        have he₀_card : e₀.card = 2 := Finset.card_pair hxu₁.symm
        have hu_not_e₀ : u ∉ e₀ := by
          simp only [e₀, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hu₁_ne.symm, hxu.symm⟩
        have he₀_bdry : e₀ ∈ surf2BdryEdges M.n L_u :=
          (hBdryIff e₀).mpr ⟨he₀_card, hu_not_e₀, htri⟩
        rcases Finset.mem_filter.mp he₀_bdry with ⟨he₀_edge, he₀_len1⟩
        rcases (Finset.mem_filter.mp he₀_edge).2 with ⟨_, g, hg_Lu, he₀_sub⟩
        have hu₁g : u₁ ∈ g := he₀_sub (Finset.mem_insert_self u₁ {x})
        have hxg : x ∈ g := he₀_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
        have hg_s : g \ {u₁} ∈ E_G := (hG_props g hg_Lu hu₁g).1
        have hx_VG : x ∈ V_G :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, g \ {u₁}, hg_s,
            Finset.mem_sdiff.mpr ⟨hxg, Finset.notMem_singleton.mpr hxu₁⟩⟩
        refine ⟨hx_VG, ?_⟩
        rw [hDegTriLen x hxu₁]
        exact he₀_len1
      · rintro ⟨hx_VG, hdeg1⟩
        have hx_not_e : x ∉ e := (hVG_char x hx_VG).1
        have hxu : x ≠ u := fun hEq => hx_not_e (hEq ▸ Finset.mem_insert_self u {u₁})
        have hxu₁ : x ≠ u₁ := fun hEq =>
          hx_not_e (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
        rcases (Finset.mem_filter.mp hx_VG).2 with ⟨s, hs_G, hxs⟩
        have hs_lk : s ∈ lkList := List.mem_toFinset.mp (hEG_toFinset ▸ hs_G)
        rcases List.mem_map.mp hs_lk with ⟨g, hg_filt, hsg_eq⟩
        rcases List.mem_filter.mp hg_filt with ⟨hg_Lu, hu₁g_dec⟩
        have hu₁g : u₁ ∈ g := of_decide_eq_true hu₁g_dec
        have hxg : x ∈ g := by
          rw [← hsg_eq] at hxs
          exact (Finset.mem_sdiff.mp hxs).1
        have he₀_sub : ({u₁, x} : Finset (Fin M.n)) ⊆ g :=
          Finset.insert_subset_iff.mpr ⟨hu₁g, Finset.singleton_subset_iff.mpr hxg⟩
        have he₀_edge : ({u₁, x} : Finset (Fin M.n)) ∈ surf2Edges M.n L_u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hxu₁.symm, g, hg_Lu, he₀_sub⟩
        rw [hDegTriLen x hxu₁] at hdeg1
        have he₀_bdry : ({u₁, x} : Finset (Fin M.n)) ∈ surf2BdryEdges M.n L_u :=
          Finset.mem_filter.mpr ⟨he₀_edge, hdeg1⟩
        exact ⟨hxu, hxu₁, ((hBdryIff {u₁, x}).mp he₀_bdry).2.2⟩
    exact ⟨hu₁_ne, he_card, he_sub, hS_props, hG_props, hConn_VG,
      hDeg1Card_VG, hDeg12_VG, hVG_char, hTris_iff⟩

  
  have hPillar3 : ∀ (e : Finset (Fin M.n)) (vs : List (Fin M.n)),
      e.card = 2 →
      e ⊆ X_opp →
      3 ≤ vs.length →
      vs.Nodup →
      (∀ v ∈ vs, v ∉ e) →
      (∀ (h0 : 0 < vs.length) (hL : vs.length - 1 < vs.length),
        vs[0]'h0 ∈ X_opp ∧ vs[vs.length - 1]'hL ∈ X_opp) →
      (∀ (r : ℕ) (hr : r + 1 < vs.length), 1 ≤ r → vs[r]'(Nat.lt_of_succ_lt hr) ∉ X_opp) →
      (∀ (j : ℕ) (hj : j + 1 < vs.length),
        ∃ t ∈ M.tets, zhTetFinset t = e ∪ {vs[j]'(Nat.lt_of_succ_lt hj), vs[j + 1]'hj}) →
      let rh := rimHalfFromVerts e vs
      let rh_rev := rimHalfFromVerts e vs.reverse
      2 ≤ rh.length ∧
      rh.Nodup ∧
      (∀ s ∈ rh, s ∈ fc1cSdFinset M ∧ e ⊆ s ∧ (s \ X_opp).Nonempty) ∧
      (∀ (r : ℕ) (hr : r + 1 < rh.length), (rh[r]'(Nat.lt_of_succ_lt hr)) ∩ X_opp = e) ∧
      (∀ (hL : rh.length - 1 < rh.length) (h0 : 0 < vs.length),
        ∃ t₀ ∈ M.tets, insert (vs[0]'h0) e ⊆ zhTetFinset t₀ ∧ rh[rh.length - 1]'hL = zhTetFinset t₀) ∧
      (∀ (k : ℕ) (hk : k + 1 < rh.length),
        ∃ t_k ∈ M.tets, ∃ w_k : Fin M.n,
          w_k ∉ X_opp ∧
          insert w_k e ⊂ zhTetFinset t_k ∧
          (({rh[k]'(Nat.lt_of_succ_lt hk), rh[k + 1]'hk} : Finset (Finset (Fin M.n))) =
            {insert w_k e, zhTetFinset t_k})) ∧
      (∀ (h0 : 0 < rh.length) (h0' : 0 < rh_rev.length), rh[0]'h0 = rh_rev[0]'h0') ∧
      (∀ (j : ℕ) (hj : j + 1 < vs.length) (w : Fin M.n),
        w ∈ ({vs[j]'(Nat.lt_of_succ_lt hj), vs[j + 1]'hj} : Finset (Fin M.n)) →
        w ∉ X_opp →
        (∃ (k : ℕ) (hk : k + 1 < rh.length),
          (({rh[k]'(Nat.lt_of_succ_lt hk), rh[k + 1]'hk} : Finset (Finset (Fin M.n))) =
            {insert w e, e ∪ {vs[j]'(Nat.lt_of_succ_lt hj), vs[j + 1]'hj}})) ∨
        (∃ (k : ℕ) (hk : k + 1 < rh_rev.length),
          (({rh_rev[k]'(Nat.lt_of_succ_lt hk), rh_rev[k + 1]'hk} : Finset (Finset (Fin M.n))) =
            {insert w e, e ∪ {vs[j]'(Nat.lt_of_succ_lt hj), vs[j + 1]'hj}}))) := by
    intro e vs he_card he_sub hvs_len hvs_nodup hvs_disj hvs_ends hvs_int hvs_tets rh rh_rev
    let m : ℕ := vs.length - 2
    have hm_pos : 1 ≤ m := by omega
    let fr := fullRim e vs
    have hfr_eq : fr = List.ofFn (fullRimElem e vs hvs_len) := dif_pos hvs_len
    have hfr_len : fr.length = 2 * m + 1 := by
      rw [hfr_eq, List.length_ofFn]
    have hfr_get : ∀ (q : ℕ) (hq : q < fr.length),
        fr[q]'hq = fullRimElem e vs hvs_len ⟨q, by omega⟩ := by
      intro q hq
      simp only [hfr_eq, List.getElem_ofFn]
    have hPairDisj : ∀ (j : ℕ) (hj : j + 1 < vs.length),
        Disjoint e {vs[j]'(Nat.lt_of_succ_lt hj), vs[j + 1]'hj} := by
      intro j hj
      rw [Finset.disjoint_left]
      intro z hze hzpair
      rcases Finset.mem_insert.mp hzpair with rfl | hz1
      · exact hvs_disj _ (List.getElem_mem _) hze
      · rw [Finset.mem_singleton.mp hz1] at hze
        exact hvs_disj _ (List.getElem_mem _) hze
    have hElemCard : ∀ i : Fin (2 * m + 1),
        (fullRimElem e vs hvs_len i).card = if i.val % 2 = 0 then 4 else 3 := by
      intro i
      dsimp only [fullRimElem]
      by_cases hev : i.val % 2 = 0
      · rw [if_pos hev, if_pos hev]
        have hj1 : i.val / 2 + 1 < vs.length := by omega
        have hne : vs[i.val / 2]'(by omega) ≠ vs[i.val / 2 + 1]'hj1 := by
          intro hEq
          have := (hvs_nodup.getElem_inj_iff).mp hEq
          omega
        rw [Finset.card_union_of_disjoint (hPairDisj (i.val / 2) hj1), he_card, Finset.card_pair hne]
      · rw [if_neg hev, if_neg hev]
        rw [Finset.card_insert_of_notMem (hvs_disj _ (List.getElem_mem _)), he_card]
    have hfr_nodup : fr.Nodup := by
      rw [hfr_eq, List.nodup_ofFn]
      intro i₁ i₂ hEq
      have hCardEq : (fullRimElem e vs hvs_len i₁).card = (fullRimElem e vs hvs_len i₂).card :=
        congrArg Finset.card hEq
      rw [hElemCard i₁, hElemCard i₂] at hCardEq
      by_cases h1 : i₁.val % 2 = 0
      · have h2 : i₂.val % 2 = 0 := by
          by_contra h2
          rw [if_pos h1, if_neg h2] at hCardEq
          omega
        dsimp only [fullRimElem] at hEq
        rw [if_pos h1, if_pos h2] at hEq
        have hSdiff := congrArg (· \ e) hEq
        have hSd1 : (e ∪ {vs[i₁.val / 2]'(by omega), vs[i₁.val / 2 + 1]'(by omega)}) \ e =
            {vs[i₁.val / 2]'(by omega), vs[i₁.val / 2 + 1]'(by omega)} := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hze | hz, hnze⟩
            · exact False.elim (hnze hze)
            · exact hz
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hvs_disj _ (List.getElem_mem _)⟩
            · exact ⟨Or.inr (Or.inr rfl), hvs_disj _ (List.getElem_mem _)⟩
        have hSd2 : (e ∪ {vs[i₂.val / 2]'(by omega), vs[i₂.val / 2 + 1]'(by omega)}) \ e =
            {vs[i₂.val / 2]'(by omega), vs[i₂.val / 2 + 1]'(by omega)} := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hze | hz, hnze⟩
            · exact False.elim (hnze hze)
            · exact hz
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hvs_disj _ (List.getElem_mem _)⟩
            · exact ⟨Or.inr (Or.inr rfl), hvs_disj _ (List.getElem_mem _)⟩
        rw [hSd1, hSd2] at hSdiff
        have hm0 : vs[i₁.val / 2]'(by omega) ∈
            ({vs[i₂.val / 2]'(by omega), vs[i₂.val / 2 + 1]'(by omega)} : Finset (Fin M.n)) := by
          rw [← hSdiff]; exact Finset.mem_insert_self _ _
        have hm1 : vs[i₁.val / 2 + 1]'(by omega) ∈
            ({vs[i₂.val / 2]'(by omega), vs[i₂.val / 2 + 1]'(by omega)} : Finset (Fin M.n)) := by
          rw [← hSdiff]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hj0 : i₁.val / 2 = i₂.val / 2 ∨ i₁.val / 2 = i₂.val / 2 + 1 := by
          rcases Finset.mem_insert.mp hm0 with hA | hB
          · exact Or.inl ((hvs_nodup.getElem_inj_iff).mp hA)
          · exact Or.inr ((hvs_nodup.getElem_inj_iff).mp (Finset.mem_singleton.mp hB))
        have hj1 : i₁.val / 2 + 1 = i₂.val / 2 ∨ i₁.val / 2 + 1 = i₂.val / 2 + 1 := by
          rcases Finset.mem_insert.mp hm1 with hA | hB
          · exact Or.inl ((hvs_nodup.getElem_inj_iff).mp hA)
          · exact Or.inr ((hvs_nodup.getElem_inj_iff).mp (Finset.mem_singleton.mp hB))
        exact Fin.ext (by omega)
      · have h2 : i₂.val % 2 ≠ 0 := by
          intro h2
          rw [if_neg h1, if_pos h2] at hCardEq
          omega
        dsimp only [fullRimElem] at hEq
        rw [if_neg h1, if_neg h2] at hEq
        have hSdiff := congrArg (· \ e) hEq
        have hSd1 : (insert (vs[i₁.val / 2 + 1]'(by omega)) e) \ e =
            {vs[i₁.val / 2 + 1]'(by omega)} := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hne⟩ => h.resolve_right hne,
            fun h => ⟨Or.inl h, h ▸ hvs_disj _ (List.getElem_mem _)⟩⟩
        have hSd2 : (insert (vs[i₂.val / 2 + 1]'(by omega)) e) \ e =
            {vs[i₂.val / 2 + 1]'(by omega)} := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hne⟩ => h.resolve_right hne,
            fun h => ⟨Or.inl h, h ▸ hvs_disj _ (List.getElem_mem _)⟩⟩
        rw [hSd1, hSd2] at hSdiff
        have hvEq := Finset.singleton_injective hSdiff
        have hjEq := (hvs_nodup.getElem_inj_iff).mp hvEq
        exact Fin.ext (by omega)
    
    have hvs_rev_len : 3 ≤ vs.reverse.length := by rw [List.length_reverse]; exact hvs_len
    have hfr_rev_eq : fullRim e vs.reverse = fr.reverse := by
      have hLenL : (fullRim e vs.reverse).length = 2 * m + 1 := by
        dsimp only [fullRim]
        rw [dif_pos hvs_rev_len, List.length_ofFn, List.length_reverse]
      have hLenR : fr.reverse.length = 2 * m + 1 := by
        rw [List.length_reverse, hfr_len]
      refine List.ext_getElem (hLenL.trans hLenR.symm) fun idx hL_idx hR_idx => ?_
      have hLHS : (fullRim e vs.reverse)[idx]'hL_idx =
          fullRimElem e vs.reverse hvs_rev_len ⟨idx, by rw [List.length_reverse]; omega⟩ := by
        dsimp only [fullRim]
        simp only [dif_pos hvs_rev_len, List.getElem_ofFn]
      rw [hLHS, List.getElem_reverse hR_idx]
      have hIdxR : fr[fr.length - 1 - idx]'(by omega) = fr[2 * m - idx]'(by omega) :=
        hIdxCongr fr (by omega)
      rw [hIdxR, hfr_get (2 * m - idx) (by omega)]
      dsimp only [fullRimElem]
      by_cases hev : idx % 2 = 0
      · have hev' : (2 * m - idx) % 2 = 0 := by omega
        rw [if_pos hev, if_pos hev']
        have hr0 : vs.reverse[idx / 2]'(by rw [List.length_reverse]; omega) =
            vs[(2 * m - idx) / 2 + 1]'(by omega) := by
          rw [List.getElem_reverse]
          exact hIdxCongr vs (by omega)
        have hr1 : vs.reverse[idx / 2 + 1]'(by rw [List.length_reverse]; omega) =
            vs[(2 * m - idx) / 2]'(by omega) := by
          rw [List.getElem_reverse]
          exact hIdxCongr vs (by omega)
        rw [hr0, hr1, Finset.pair_comm]
      · have hev' : (2 * m - idx) % 2 ≠ 0 := by omega
        rw [if_neg hev, if_neg hev']
        have hr1 : vs.reverse[idx / 2 + 1]'(by rw [List.length_reverse]; omega) =
            vs[(2 * m - idx) / 2 + 1]'(by omega) := by
          rw [List.getElem_reverse]
          exact hIdxCongr vs (by omega)
        rw [hr1]
    
    have hrh_len : rh.length = m + 1 := by
      dsimp only [rh, rimHalfFromVerts]
      rw [List.length_reverse, List.length_take]
      change min (vs.length - 1) fr.length = m + 1
      rw [hfr_len]
      omega
    have hrh_rev_def : rh_rev = ((fr.reverse).take (m + 1)).reverse := by
      dsimp only [rh_rev, rimHalfFromVerts]
      rw [hfr_rev_eq, List.length_reverse]
      have hSub : vs.length - 1 = m + 1 := by omega
      rw [hSub]
    have hrh_rev_len : rh_rev.length = m + 1 := by
      rw [hrh_rev_def, List.length_reverse, List.length_take, List.length_reverse, hfr_len]
      omega
    have hrh_nodup : rh.Nodup :=
      List.nodup_reverse.mpr (hfr_nodup.sublist (List.take_sublist _ _))
    have hrh_get : ∀ (r : ℕ) (hr : r < rh.length),
        rh[r]'hr = fr[m - r]'(by omega) := by
      intro r hr
      dsimp only [rh, rimHalfFromVerts]
      rw [List.getElem_reverse, List.getElem_take]
      refine hIdxCongr fr ?_
      rw [List.length_take, hfr_len]
      omega
    have hrh_rev_get : ∀ (r : ℕ) (hr : r < rh_rev.length),
        rh_rev[r]'hr = fr[m + r]'(by omega) := by
      intro r hr
      have hr' : r < ((fr.reverse.take (m + 1)).reverse).length := by
        rwa [← hrh_rev_def]
      rw [hListGetEq hrh_rev_def (h₂ := hr') rfl, List.getElem_reverse,
        List.getElem_take, List.getElem_reverse]
      refine hIdxCongr fr ?_
      rw [List.length_take, List.length_reverse, hfr_len]
      omega
    
    have hFrPair : ∀ (q : ℕ) (hq : q < 2 * m),
        ∃ t_q ∈ M.tets, ∃ w_q : Fin M.n,
          w_q ∉ X_opp ∧
          insert w_q e ⊂ zhTetFinset t_q ∧
          (({fr[q]'(by omega), fr[q + 1]'(by omega)} : Finset (Finset (Fin M.n))) =
            {insert w_q e, zhTetFinset t_q}) := by
      intro q hq
      rw [hfr_get q (by omega), hfr_get (q + 1) (by omega)]
      dsimp only [fullRimElem]
      by_cases hev : q % 2 = 0
      · have hev1 : (q + 1) % 2 ≠ 0 := by omega
        rw [if_pos hev, if_neg hev1]
        let j : ℕ := q / 2
        have hj_lt : j < m := by omega
        obtain ⟨t_j, ht_j, htet_j⟩ := hvs_tets j (by omega)
        let w : Fin M.n := vs[j + 1]'(by omega)
        have hw_opp : w ∉ X_opp := hvs_int (j + 1) (by omega) (by omega)
        have hq0 : vs[q / 2]'(by omega) = vs[j]'(by omega) := rfl
        have hq1 : vs[q / 2 + 1]'(by omega) = w := rfl
        have hq1' : vs[(q + 1) / 2 + 1]'(by omega) = w := hIdxCongr vs (by omega)
        rw [hq0, hq1, hq1', ← htet_j, Finset.pair_comm]
        refine ⟨t_j, ht_j, w, hw_opp, ?_, rfl⟩
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · rw [htet_j]
          exact Finset.insert_subset_iff.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)),
             Finset.subset_union_left⟩
        · intro hEq
          have hc1 : (insert w e).card = 3 := by
            rw [Finset.card_insert_of_notMem (hvs_disj w (List.getElem_mem _)), he_card]
          have hc2 := hTetCard t_j ht_j
          rw [hEq] at hc1
          omega
      · have hev1 : (q + 1) % 2 = 0 := by omega
        rw [if_neg hev, if_pos hev1]
        let j : ℕ := q / 2
        have hj_lt : j < m := by omega
        obtain ⟨t_j1, ht_j1, htet_j1⟩ := hvs_tets (j + 1) (by omega)
        let w : Fin M.n := vs[j + 1]'(by omega)
        have hw_opp : w ∉ X_opp := hvs_int (j + 1) (by omega) (by omega)
        have hq1 : vs[q / 2 + 1]'(by omega) = w := rfl
        have hq2a : vs[(q + 1) / 2]'(by omega) = w := hIdxCongr vs (by omega)
        have hq2b : vs[(q + 1) / 2 + 1]'(by omega) = vs[j + 2]'(by omega) :=
          hIdxCongr vs (by omega)
        rw [hq1, hq2a, hq2b]
        change _ = _ at htet_j1
        rw [← htet_j1]
        refine ⟨t_j1, ht_j1, w, hw_opp, ?_, rfl⟩
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · rw [htet_j1]
          exact Finset.insert_subset_iff.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_insert_self w _),
             Finset.subset_union_left⟩
        · intro hEq
          have hc1 : (insert w e).card = 3 := by
            rw [Finset.card_insert_of_notMem (hvs_disj w (List.getElem_mem _)), he_card]
          have hc2 := hTetCard t_j1 ht_j1
          rw [hEq] at hc1
          omega
    refine ⟨by omega, hrh_nodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
    
    · intro s hs
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hs
      rw [hrh_get r hr, hfr_get (m - r) (by omega)]
      let q : ℕ := m - r
      have hq_le : q ≤ m := by omega
      obtain ⟨u₀, hu₀_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      dsimp only [fullRimElem]
      by_cases hev : q % 2 = 0
      · rw [if_pos hev]
        let j : ℕ := q / 2
        have hj_lt : j < m := by omega
        obtain ⟨t_j, ht_j, htet_j⟩ := hvs_tets j (by omega)
        have hw_opp : vs[j + 1]'(by omega) ∉ X_opp := hvs_int (j + 1) (by omega) (by omega)
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u₀, Finset.mem_union_left _ hu₀_e⟩,
          t_j, ht_j, htet_j.symm.subset⟩, Finset.subset_union_left,
          ⟨vs[j + 1]'(by omega), Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
             hw_opp⟩⟩⟩
      · rw [if_neg hev]
        let j : ℕ := q / 2
        have hj_lt : j < m := by omega
        obtain ⟨t_j, ht_j, htet_j⟩ := hvs_tets j (by omega)
        have hw_opp : vs[j + 1]'(by omega) ∉ X_opp := hvs_int (j + 1) (by omega) (by omega)
        have hsub_tet : insert (vs[j + 1]'(by omega)) e ⊆ zhTetFinset t_j := by
          rw [htet_j]
          exact Finset.insert_subset_iff.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
             Finset.subset_union_left⟩
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨u₀, Finset.mem_insert_of_mem hu₀_e⟩, t_j, ht_j, hsub_tet⟩,
          Finset.subset_insert _ _,
          ⟨vs[j + 1]'(by omega), Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hw_opp⟩⟩⟩
    
    · intro r hr
      rw [hrh_get r (Nat.lt_of_succ_lt hr), hfr_get (m - r) (by omega)]
      let q : ℕ := m - r
      have hq_lo : 1 ≤ q := by omega
      have hq_hi : q ≤ m := by omega
      dsimp only [fullRimElem]
      by_cases hev : q % 2 = 0
      · rw [if_pos hev]
        let j : ℕ := q / 2
        have hj_lo : 1 ≤ j := by omega
        have hj_lt : j < m := by omega
        have hv0_out : vs[j]'(by omega) ∉ X_opp := hvs_int j (by omega) hj_lo
        have hv1_out : vs[j + 1]'(by omega) ∉ X_opp := hvs_int (j + 1) (by omega) (by omega)
        ext z
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hze | rfl | rfl, hzX⟩
          · exact hze
          · exact False.elim (hv0_out hzX)
          · exact False.elim (hv1_out hzX)
        · intro hze
          exact ⟨Or.inl hze, he_sub hze⟩
      · rw [if_neg hev]
        let j : ℕ := q / 2
        have hj_lt : j < m := by omega
        have hv1_out : vs[j + 1]'(by omega) ∉ X_opp := hvs_int (j + 1) (by omega) (by omega)
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hze, hzX⟩
          · exact False.elim (hv1_out hzX)
          · exact hze
        · intro hze
          exact ⟨Or.inr hze, he_sub hze⟩
    
    · intro hL h0
      rw [hrh_get (rh.length - 1) hL]
      have hIdx0 : fr[m - (rh.length - 1)]'(by omega) = fr[0]'(by omega) :=
        hIdxCongr fr (by omega)
      rw [hIdx0, hfr_get 0 (by omega)]
      dsimp only [fullRimElem]
      simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, zero_add]
      obtain ⟨t₀, ht₀, htet₀⟩ := hvs_tets 0 (by omega)
      refine ⟨t₀, ht₀, ?_, htet₀.symm⟩
      rw [htet₀]
      exact Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _), Finset.subset_union_left⟩
    
    · intro k hk
      rw [hrh_get k (Nat.lt_of_succ_lt hk), hrh_get (k + 1) hk]
      let q : ℕ := m - 1 - k
      have hq_lt : q < 2 * m := by omega
      have h1 : fr[m - k]'(by omega) = fr[q + 1]'(by omega) := hIdxCongr fr (by omega)
      have h2 : fr[m - (k + 1)]'(by omega) = fr[q]'(by omega) := hIdxCongr fr (by omega)
      rw [h1, h2, Finset.pair_comm]
      exact hFrPair q hq_lt
    
    · intro h0 h0'
      rw [hrh_get 0 h0, hrh_rev_get 0 h0']
      exact hIdxCongr fr (by omega)
    
    · intro j hj w hw_pair hw_out
      have hExQ : ∃ (q : ℕ) (_ : q < 2 * m),
          ({fr[q]'(by omega), fr[q + 1]'(by omega)} : Finset (Finset (Fin M.n))) =
            {insert w e, e ∪ {vs[j]'(Nat.lt_of_succ_lt hj), vs[j + 1]'hj}} := by
        rcases Finset.mem_insert.mp hw_pair with hw0 | hw1
        · have hj_pos : 1 ≤ j := by
            by_contra hj0
            have hj_eq0 : j = 0 := by omega
            subst hj_eq0
            rw [hw0] at hw_out
            exact hw_out (hvs_ends (by omega) (by omega)).1
          let q : ℕ := 2 * (j - 1) + 1
          refine ⟨q, by omega, ?_⟩
          rw [hfr_get q (by omega), hfr_get (q + 1) (by omega)]
          dsimp only [fullRimElem]
          have hev : q % 2 ≠ 0 := by omega
          have hev1 : (q + 1) % 2 = 0 := by omega
          rw [if_neg hev, if_pos hev1]
          have ha : vs[q / 2 + 1]'(by omega) = w := by
            rw [hw0]; exact hIdxCongr vs (by omega)
          have hb : vs[(q + 1) / 2]'(by omega) = vs[j]'(Nat.lt_of_succ_lt hj) :=
            hIdxCongr vs (by omega)
          have hc : vs[(q + 1) / 2 + 1]'(by omega) = vs[j + 1]'hj :=
            hIdxCongr vs (by omega)
          rw [ha, hb, hc]
        · rw [Finset.mem_singleton] at hw1
          have hj_lt : j < m := by
            by_contra hjm
            have hj1_last : j + 1 = vs.length - 1 := by omega
            have hw_last : w = vs[vs.length - 1]'(by omega) := by
              rw [hw1]; exact hIdxCongr vs hj1_last
            rw [hw_last] at hw_out
            exact hw_out (hvs_ends (by omega) (by omega)).2
          let q : ℕ := 2 * j
          refine ⟨q, by omega, ?_⟩
          rw [hfr_get q (by omega), hfr_get (q + 1) (by omega)]
          dsimp only [fullRimElem]
          have hev : q % 2 = 0 := by omega
          have hev1 : (q + 1) % 2 ≠ 0 := by omega
          rw [if_pos hev, if_neg hev1]
          have ha : vs[q / 2]'(by omega) = vs[j]'(Nat.lt_of_succ_lt hj) :=
            hIdxCongr vs (by omega)
          have hb : vs[q / 2 + 1]'(by omega) = vs[j + 1]'hj :=
            hIdxCongr vs (by omega)
          have hc : vs[(q + 1) / 2 + 1]'(by omega) = w := by
            rw [hw1]; exact hIdxCongr vs (by omega)
          rw [ha, hb, hc, Finset.pair_comm]
      obtain ⟨q, hq_lt, hq_pair⟩ := hExQ
      by_cases hqm : q < m
      · left
        let k : ℕ := m - 1 - q
        have hk : k + 1 < rh.length := by omega
        refine ⟨k, hk, ?_⟩
        rw [hrh_get k (Nat.lt_of_succ_lt hk), hrh_get (k + 1) hk]
        have h1 : fr[m - k]'(by omega) = fr[q + 1]'(by omega) := hIdxCongr fr (by omega)
        have h2 : fr[m - (k + 1)]'(by omega) = fr[q]'(by omega) := hIdxCongr fr (by omega)
        rw [h1, h2, Finset.pair_comm]
        exact hq_pair
      · right
        let k : ℕ := q - m
        have hk : k + 1 < rh_rev.length := by omega
        refine ⟨k, hk, ?_⟩
        rw [hrh_rev_get k (Nat.lt_of_succ_lt hk), hrh_rev_get (k + 1) hk]
        have h1 : fr[m + k]'(by omega) = fr[q]'(by omega) := hIdxCongr fr (by omega)
        have h2 : fr[m + (k + 1)]'(by omega) = fr[q + 1]'(by omega) := hIdxCongr fr (by omega)
        rw [h1, h2]
        exact hq_pair

  
  have hRimEval : ∀ (u u₁ x : Fin M.n), u₁ ≠ u → x ≠ u → x ≠ u₁ →
      rimHalfOf {u, u₁} {u, u₁, x} =
        rimHalfFromVerts {u, u₁}
          (walkEdgePath (edgeLk {u, u₁}).card (edgeLk {u, u₁}) x) := by
    intro u u₁ x _ hxu hxu₁
    have hDiff : (({u, u₁, x} : Finset (Fin M.n)) \ {u, u₁}) = {x} := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact False.elim (hne (Or.inl rfl))
        · exact False.elim (hne (Or.inr rfl))
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), fun h => h.elim hxu hxu₁⟩
    have hCard1 : (({u, u₁, x} : Finset (Fin M.n)) \ {u, u₁}).card = 1 := by
      rw [hDiff, Finset.card_singleton]
    have hChoose : Classical.choose (Finset.card_eq_one.mp hCard1) = x := by
      have hSpec := Classical.choose_spec (Finset.card_eq_one.mp hCard1)
      exact Finset.singleton_injective (hSpec.symm.trans hDiff)
    dsimp only [rimHalfOf]
    rw [dif_pos hCard1, hChoose]

  
  have hBridge : ∀ u ∈ V_act, ∀ u₁ a₀ : Fin M.n,
      u₁ ∈ surf2Verts M.n (fc1s1LkTris M u) →
      u₁ ∈ X_opp →
      let e : Finset (Fin M.n) := {u, u₁}
      let E_G := edgeLk e
      let V_G : Finset (Fin M.n) := Finset.univ.filter (fun v => ∃ s ∈ E_G, v ∈ s)
      a₀ ∈ V_G →
      degOf E_G a₀ = 1 →
      let vs := walkEdgePath E_G.card E_G a₀
      3 ≤ vs.length ∧
      vs.Nodup ∧
      (∀ v ∈ vs, v ∉ e) ∧
      (∀ (h0 : 0 < vs.length) (hL : vs.length - 1 < vs.length),
        vs[0]'h0 ∈ X_opp ∧ vs[vs.length - 1]'hL ∈ X_opp) ∧
      (∀ (r : ℕ) (hr : r + 1 < vs.length), 1 ≤ r → vs[r]'(Nat.lt_of_succ_lt hr) ∉ X_opp) ∧
      (∀ (j : ℕ) (hj : j + 1 < vs.length),
        ∃ t ∈ M.tets, zhTetFinset t = e ∪ {vs[j]'(Nat.lt_of_succ_lt hj), vs[j + 1]'hj}) := by
    intro u hu u₁ a₀ hu₁_V hu₁_opp e E_G V_G ha₀_VG ha₀_deg vs
    obtain ⟨_, _, _, hS_props, _, hConn_VG, hDeg1Card_VG, hDeg12_VG, hVG_char, _⟩ :=
      hPillar2 u hu u₁ hu₁_V hu₁_opp
    obtain ⟨hlen2, hvs_nodup, hMemIff, hvs_0, hvs_L, hEdgesIff⟩ :=
      hPillar1 E_G (fun s hs => (hS_props s hs).1) hConn_VG hDeg1Card_VG hDeg12_VG
        a₀ ha₀_VG ha₀_deg
    have hvs_len_eq : vs.length = (walkEdgePath E_G.card E_G a₀).length := rfl
    have hL_bound : vs.length - 1 < vs.length := by omega
    obtain ⟨_, hb₀_VG, hb₀_deg, _, hDeg1_iff⟩ := hvs_L hL_bound
    have ha₀_opp : a₀ ∈ X_opp := ((hVG_char a₀ ha₀_VG).2).mp ha₀_deg
    have hb₀_opp : vs[vs.length - 1]'hL_bound ∈ X_opp :=
      ((hVG_char _ hb₀_VG).2).mp hb₀_deg
    have hlen3 : 3 ≤ vs.length := by
      by_contra hlt3
      have hlen_eq2 : vs.length = 2 := by omega
      have hEdge01 : ({vs[0]'(by omega), vs[1]'(by omega)} : Finset (Fin M.n)) ∈ E_G :=
        (hEdgesIff _).mpr ⟨0, by omega, rfl⟩
      have hv0 : vs[0]'(by omega) = a₀ := hvs_0 (by omega)
      have hv1 : vs[1]'(by omega) = vs[vs.length - 1]'hL_bound :=
        hIdxCongr vs (by omega)
      have hSubOpp : ({vs[0]'(by omega), vs[1]'(by omega)} : Finset (Fin M.n)) ⊆ X_opp := by
        rw [hv0, hv1]
        exact Finset.insert_subset_iff.mpr ⟨ha₀_opp, Finset.singleton_subset_iff.mpr hb₀_opp⟩
      exact (hS_props _ hEdge01).2.2.1 hSubOpp
    refine ⟨hlen3, hvs_nodup, ?_, ?_, ?_, ?_⟩
    · intro v hv
      exact (hVG_char v ((hMemIff v).mp hv)).1
    · intro h0 hL
      rw [hvs_0 h0]
      exact ⟨ha₀_opp, hb₀_opp⟩
    · intro r hr hr1
      have hvr_VG : vs[r]'(Nat.lt_of_succ_lt hr) ∈ V_G :=
        (hMemIff _).mp (List.getElem_mem _)
      intro hvr_opp
      have hvr_deg1 : degOf E_G (vs[r]'(Nat.lt_of_succ_lt hr)) = 1 :=
        ((hVG_char _ hvr_VG).2).mpr hvr_opp
      rcases (hDeg1_iff _ hvr_VG).mp hvr_deg1 with hEqA | hEqB
      · rw [← hvs_0 (by omega)] at hEqA
        have := (hvs_nodup.getElem_inj_iff).mp hEqA
        omega
      · have hEqB' : vs[r]'(Nat.lt_of_succ_lt hr) = vs[vs.length - 1]'hL_bound := hEqB
        have := (hvs_nodup.getElem_inj_iff).mp hEqB'
        omega
    · intro j hj
      have hEdge_j : ({vs[j]'(Nat.lt_of_succ_lt hj), vs[j + 1]'hj} : Finset (Fin M.n)) ∈ E_G :=
        (hEdgesIff _).mpr ⟨j, hj, rfl⟩
      exact (hS_props _ hEdge_j).2.2.2

  refine ⟨rimHalfOf, ?_, ?_⟩
  
  · intro u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf' e f' rh
    obtain ⟨_, hf'_sub_opp, t_init, ⟨ht_init, hf'_sub_t⟩, _⟩ := hTrisOpp f' hf'
    have hu₁_opp : u₁ ∈ X_opp :=
      hf'_sub_opp (Finset.mem_insert_of_mem (Finset.mem_insert_self u₁ {u₂}))
    have hu_t : u ∈ zhTetFinset t_init :=
      hf'_sub_t (Finset.mem_insert_self u {u₁, u₂})
    have hu₁_t : u₁ ∈ zhTetFinset t_init :=
      hf'_sub_t (Finset.mem_insert_of_mem (Finset.mem_insert_self u₁ {u₂}))
    have hg_init : zhTetFinset t_init \ {u} ∈ fc1s1LkTris M u :=
      List.mem_map.mpr ⟨t_init, List.mem_filter.mpr ⟨ht_init, decide_eq_true hu_t⟩, rfl⟩
    have hu₁_V : u₁ ∈ surf2Verts M.n (fc1s1LkTris M u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, zhTetFinset t_init \ {u}, hg_init,
        Finset.mem_sdiff.mpr ⟨hu₁_t, Finset.notMem_singleton.mpr hu₁⟩⟩
    obtain ⟨_, he_card, he_sub, hS_props, _, hConn_VG, hDeg1Card_VG, hDeg12_VG, _, hTris_iff⟩ :=
      hPillar2 u hu u₁ hu₁_V hu₁_opp
    let E_G := edgeLk e
    obtain ⟨hu₂_VG, hu₂_deg1⟩ := (hTris_iff u₂).mp ⟨hu₂, hu₁₂.symm, hf'⟩
    let vs := walkEdgePath E_G.card E_G u₂
    obtain ⟨_, _, _, hvs_0, hvs_L, _⟩ :=
      hPillar1 E_G (fun s hs => (hS_props s hs).1) hConn_VG hDeg1Card_VG hDeg12_VG
        u₂ hu₂_VG hu₂_deg1
    obtain ⟨hlen3, hvs_nodup, hvs_disj, hvs_ends, hvs_int, hvs_tets⟩ :=
      hBridge u hu u₁ u₂ hu₁_V hu₁_opp hu₂_VG hu₂_deg1
    have hvs_len_eq1 : vs.length = (walkEdgePath E_G.card E_G u₂).length := rfl
    have hvs_len_eq2 : vs.length = (walkEdgePath (edgeLk {u, u₁}).card (edgeLk {u, u₁}) u₂).length := rfl
    obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, _⟩ :=
      hPillar3 e vs he_card he_sub hlen3 hvs_nodup hvs_disj hvs_ends hvs_int hvs_tets
    have hrh_eq : rh = rimHalfFromVerts e vs := hRimEval u u₁ u₂ hu₁ hu₂ hu₁₂.symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrh_eq]; exact hp1
    · rw [hrh_eq]; exact hp2
    · intro s hs; rw [hrh_eq] at hs; exact hp3 s hs
    · intro r hr
      have hr' : r + 1 < (rimHalfFromVerts e vs).length := by rwa [← hrh_eq]
      rw [hListGetEq hrh_eq (h₂ := Nat.lt_of_succ_lt hr') rfl]
      exact hp4 r hr'
    · intro hL
      have hL' : (rimHalfFromVerts e vs).length - 1 < (rimHalfFromVerts e vs).length := by
        rwa [← hrh_eq]
      obtain ⟨t₀, ht₀, hInsSub, hLastEq⟩ := hp5 hL' (by omega)
      rw [hvs_0 (by omega)] at hInsSub
      have hInsEq : insert u₂ e = f' := by
        ext z; simp only [e, f', Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hInsEq] at hInsSub
      refine ⟨t₀, ht₀, hInsSub, ?_⟩
      rw [hListGetEq hrh_eq (h₂ := hL') (by rw [hrh_eq])]
      exact hLastEq
    · intro k hk
      have hk' : k + 1 < (rimHalfFromVerts e vs).length := by rwa [← hrh_eq]
      obtain ⟨t_k, ht_k, w_k, hw_k, hssub_k, hpair_k⟩ := hp6 k hk'
      refine ⟨t_k, ht_k, w_k, hw_k, hssub_k, ?_⟩
      rw [hListGetEq hrh_eq (h₂ := Nat.lt_of_succ_lt hk') rfl,
          hListGetEq hrh_eq (h₂ := hk') rfl]
      exact hpair_k
    · intro u'₂ hu'₂_u hu'₂_u₁ hf'' h0 h0'
      by_cases hEq2 : u'₂ = u₂
      · subst hEq2
        rfl
      · obtain ⟨hu'₂_VG, hu'₂_deg1⟩ := (hTris_iff u'₂).mp ⟨hu'₂_u, hu'₂_u₁, hf''⟩
        have hL_vs : vs.length - 1 < vs.length := by omega
        obtain ⟨_, _, _, hRevWalk, hDeg1_iff⟩ := hvs_L hL_vs
        let b := vs[vs.length - 1]'hL_vs
        have hu'₂_eq_b : u'₂ = b := by
          rcases (hDeg1_iff u'₂ hu'₂_VG).mp hu'₂_deg1 with hA | hB
          · exact False.elim (hEq2 hA)
          · exact hB
        have hrh'_eq : rimHalfOf e {u, u₁, u'₂} = rimHalfFromVerts e vs.reverse := by
          rw [hRimEval u u₁ u'₂ hu₁ hu'₂_u hu'₂_u₁, hu'₂_eq_b]
          change rimHalfFromVerts e (walkEdgePath E_G.card E_G b) = rimHalfFromVerts e vs.reverse
          rw [hRevWalk]
        have h0_lhs : 0 < (rimHalfFromVerts e vs).length := by rwa [← hrh_eq]
        have h0_rhs : 0 < (rimHalfFromVerts e vs.reverse).length := by rwa [← hrh'_eq]
        rw [hListGetEq hrh_eq (h₂ := h0_lhs) rfl, hListGetEq hrh'_eq (h₂ := h0_rhs) rfl]
        exact hp7 h0_lhs h0_rhs

  
  · intro u hu g hg u₁ hu₁_inter w hw_sdiff
    rcases Finset.mem_inter.mp hu₁_inter with ⟨hu₁_g, hu₁_opp⟩
    rcases Finset.mem_sdiff.mp hw_sdiff with ⟨hw_g, hw_out⟩
    have hu₁_V : u₁ ∈ surf2Verts M.n (fc1s1LkTris M u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hu₁_g⟩
    obtain ⟨hu₁_ne, he_card, he_sub, hS_props, hG_props, hConn_VG,
        hDeg1Card_VG, hDeg12_VG, _, hTris_iff⟩ :=
      hPillar2 u hu u₁ hu₁_V hu₁_opp
    let e : Finset (Fin M.n) := {u, u₁}
    let E_G := edgeLk e
    let V_G : Finset (Fin M.n) := Finset.univ.filter (fun v => ∃ s ∈ E_G, v ∈ s)
    obtain ⟨a₀, ha₀_filt⟩ := Finset.card_pos.mp
      (by rw [hDeg1Card_VG]; omega : 0 < (V_G.filter (fun x => degOf E_G x = 1)).card)
    rcases Finset.mem_filter.mp ha₀_filt with ⟨ha₀_VG, ha₀_deg1⟩
    let vs := walkEdgePath E_G.card E_G a₀
    obtain ⟨_, _, _, _, hvs_L, hEdgesIff⟩ :=
      hPillar1 E_G (fun s hs => (hS_props s hs).1) hConn_VG hDeg1Card_VG hDeg12_VG
        a₀ ha₀_VG ha₀_deg1
    obtain ⟨hlen3, hvs_nodup, hvs_disj, hvs_ends, hvs_int, hvs_tets⟩ :=
      hBridge u hu u₁ a₀ hu₁_V hu₁_opp ha₀_VG ha₀_deg1
    have hvs_len_eq1 : vs.length = (walkEdgePath E_G.card E_G a₀).length := rfl
    have hvs_len_eq2 : vs.length = (walkEdgePath (edgeLk {u, u₁}).card (edgeLk {u, u₁}) a₀).length := rfl
    obtain ⟨_, _, _, _, _, _, _, hp8⟩ :=
      hPillar3 e vs he_card he_sub hlen3 hvs_nodup hvs_disj hvs_ends hvs_int hvs_tets
    obtain ⟨hg_s_mem, hIns_g⟩ := hG_props g hg hu₁_g
    obtain ⟨j, hj, hg_s_eq⟩ := (hEdgesIff (g \ {u₁})).mp hg_s_mem
    have hw_ne_u₁ : w ≠ u₁ := fun hEq => hw_out (hEq ▸ hu₁_opp)
    have hw_pair : w ∈ ({vs[j]'(Nat.lt_of_succ_lt hj), vs[j + 1]'hj} : Finset (Fin M.n)) := by
      rw [← hg_s_eq]
      exact Finset.mem_sdiff.mpr ⟨hw_g, Finset.notMem_singleton.mpr hw_ne_u₁⟩
    have hIns_w : insert w e = ({u, u₁, w} : Finset (Fin M.n)) := by
      ext z; simp only [e, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hIns_g' : e ∪ {vs[j]'(Nat.lt_of_succ_lt hj), vs[j + 1]'hj} = insert u g := by
      rw [← hg_s_eq, ← hIns_g]
    rcases hp8 j hj w hw_pair hw_out with ⟨k, hk, hpair_rh⟩ | ⟨k, hk, hpair_rev⟩
    · obtain ⟨ha₀_u, ha₀_u₁, ha₀_tri⟩ := (hTris_iff a₀).mpr ⟨ha₀_VG, ha₀_deg1⟩
      have hrh_eq : rimHalfOf e {u, u₁, a₀} = rimHalfFromVerts e vs :=
        hRimEval u u₁ a₀ hu₁_ne ha₀_u ha₀_u₁
      refine ⟨a₀, hu₁_ne, ha₀_u, ha₀_u₁.symm, ha₀_tri, k, by rwa [hrh_eq], ?_⟩
      rw [hListGetEq hrh_eq (h₂ := Nat.lt_of_succ_lt hk) rfl,
          hListGetEq hrh_eq (h₂ := hk) rfl, hpair_rh, hIns_w, hIns_g']
    · have hL_vs : vs.length - 1 < vs.length := by omega
      obtain ⟨_, hb₀_VG, hb₀_deg1, hRevWalk, _⟩ := hvs_L hL_vs
      let b₀ := vs[vs.length - 1]'hL_vs
      obtain ⟨hb₀_u, hb₀_u₁, hb₀_tri⟩ := (hTris_iff b₀).mpr ⟨hb₀_VG, hb₀_deg1⟩
      have hrh_rev_eq : rimHalfOf e {u, u₁, b₀} = rimHalfFromVerts e vs.reverse := by
        rw [hRimEval u u₁ b₀ hu₁_ne hb₀_u hb₀_u₁]
        change rimHalfFromVerts e (walkEdgePath E_G.card E_G b₀) = rimHalfFromVerts e vs.reverse
        rw [hRevWalk]
      refine ⟨b₀, hu₁_ne, hb₀_u, hb₀_u₁.symm, hb₀_tri, k, by rwa [hrh_rev_eq], ?_⟩
      rw [hListGetEq hrh_rev_eq (h₂ := Nat.lt_of_succ_lt hk) rfl,
          hListGetEq hrh_rev_eq (h₂ := hk) rfl, hpair_rev, hIns_w, hIns_g']


theorem cut2sh_disk2_rotated_cycle_and_path_embed : (∀ (N : ℕ) (E_c : Finset (Finset (Fin N))),
      let V_c : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
      E_c.Nonempty →
      (∀ e ∈ E_c, e.card = 2) →
      (∀ u ∈ V_c, ∀ v ∈ V_c,
        Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v) →
      (∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2) →
      ∃ cyc : List (Fin N),
        3 ≤ cyc.length ∧
        cyc.Nodup ∧
        (∀ v : Fin N, v ∈ cyc ↔ v ∈ V_c) ∧
        (∀ k : Fin cyc.length,
          ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin N)) ∈ E_c)) →
    (∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCombDisk2 N tris →
      Surf2DiskF2BoundingAndLinkConst N tris ∧
      ∀ cyc : List (Fin N), IsBdryCycleWalk2 N tris cyc → Surf2BdryCycleSpec N tris cyc) →
    ∀ (N : ℕ) (tris : List (Finset (Fin N))) (v_base : Fin N),
      IsCombDisk2 N tris →
      (∃ e ∈ surf2BdryEdges N tris, v_base ∈ e) →
      ∃ cyc : List (Fin N),
        IsBdryCycleWalk2 N tris cyc ∧
        (∀ h0 : 0 < cyc.length, cyc[0]'h0 = v_base) ∧
        (∀ P : List (Fin N),
          2 ≤ P.length →
          P.Nodup →
          (∀ (k : ℕ) (hk : k + 1 < P.length),
            ({P[k]'(Nat.lt_of_succ_lt hk), P[k + 1]'hk} : Finset (Fin N)) ∈
              surf2BdryEdges N tris) →
          (∀ (r : ℕ) (hr : r + 1 < P.length), P[r]'(Nat.lt_of_succ_lt hr) ≠ v_base) →
          ∀ hcyc_pos : 0 < cyc.length,
            ∃ (k_start : ℕ) (b_fwd : Bool),
              k_start + (P.length - 1) ≤ cyc.length ∧
              ∀ (r : ℕ) (hr : r < P.length),
                let idx := if b_fwd then k_start + r else k_start + (P.length - 1 - r)
                P[r]'hr = cyc[idx % cyc.length]'(Nat.mod_lt _ hcyc_pos)) :=
by
  intro hTwoReg hDiskHom N tris v_base hDisk hBase
  have hGetCongr : ∀ {l : List (Fin N)} {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i = j → l[i]'hi = l[j]'hj := by
    rintro l i _ hi _ rfl
    rfl
  let E_b : Finset (Finset (Fin N)) := surf2BdryEdges N tris
  let V_b : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E_b, v ∈ e)
  have hE_ne : E_b.Nonempty := hDisk.2.2.2.2.2.2.1
  have hE_card2 : ∀ e ∈ E_b, e.card = 2 := by
    intro e he
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
  have hE_conn : ∀ u ∈ V_b, ∀ v ∈ V_b,
      Relation.ReflTransGen (fun a b => ∃ e ∈ E_b, a ∈ e ∧ b ∈ e) u v := by
    intro u hu v hv
    exact hDisk.2.2.2.2.2.2.2.1 u (Finset.mem_filter.mp hu).2 v (Finset.mem_filter.mp hv).2
  have hE_deg2 : ∀ v ∈ V_b, (E_b.filter (fun e => v ∈ e)).card = 2 := by
    intro v hv
    have hv_bdry : ∃ e ∈ E_b, v ∈ e := (Finset.mem_filter.mp hv).2
    have ⟨e₀, he₀, hv_e₀⟩ := hv_bdry
    obtain ⟨_, f₀, hf₀, he₀_sub⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp he₀).1).2
    have hv_surf : v ∈ surf2Verts N tris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, f₀, hf₀, he₀_sub hv_e₀⟩
    let lkEdges : List (Finset (Fin N)) :=
      (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts : Finset (Fin N) := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    let D₁ : Finset (Fin N) :=
      lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)
    have hD₁_card : D₁.card = 2 := ((hDisk.2.2.2.2.1 v hv_surf).2.1 hv_bdry).1
    have hLenEq : ∀ u : Fin N, u ≠ v →
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (tris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
      intro u huv
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro f _
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
        Finset.mem_sdiff, Finset.mem_singleton, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      exact ⟨fun ⟨⟨hu_f, _⟩, hv_f⟩ => ⟨hv_f, hu_f⟩, fun ⟨hv_f, hu_f⟩ => ⟨⟨hu_f, huv⟩, hv_f⟩⟩
    have hD₁_iff : ∀ u : Fin N, u ∈ D₁ ↔ ({v, u} : Finset (Fin N)) ∈ E_b := by
      intro u
      constructor
      · intro hu_D₁
        obtain ⟨hu_lk, hu_len1⟩ := Finset.mem_filter.mp hu_D₁
        obtain ⟨_, s, hs_lk, hu_s⟩ := Finset.mem_filter.mp hu_lk
        obtain ⟨f₁, hf₁_filt, rfl⟩ := List.mem_map.mp hs_lk
        obtain ⟨hf₁_tris, hv_f₁_dec⟩ := List.mem_filter.mp hf₁_filt
        have hv_f₁ : v ∈ f₁ := of_decide_eq_true hv_f₁_dec
        obtain ⟨hu_f₁, huv_mem⟩ := Finset.mem_sdiff.mp hu_s
        have huv : u ≠ v := by simpa only [Finset.mem_singleton] using huv_mem
        have hvu_sub : ({v, u} : Finset (Fin N)) ⊆ f₁ :=
          Finset.insert_subset_iff.mpr ⟨hv_f₁, Finset.singleton_subset_iff.mpr hu_f₁⟩
        have hvu_card : ({v, u} : Finset (Fin N)).card = 2 := Finset.card_pair huv.symm
        have hvu_edge : ({v, u} : Finset (Fin N)) ∈ surf2Edges N tris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu_card, f₁, hf₁_tris, hvu_sub⟩
        rw [hLenEq u huv] at hu_len1
        exact Finset.mem_filter.mpr ⟨hvu_edge, hu_len1⟩
      · intro hvu_bdry
        have hvu_card : ({v, u} : Finset (Fin N)).card = 2 := hE_card2 _ hvu_bdry
        have huv : u ≠ v := by
          intro hEq
          subst hEq
          simp at hvu_card
        obtain ⟨hvu_edge, hvu_len1⟩ := Finset.mem_filter.mp hvu_bdry
        obtain ⟨_, _, f₁, hf₁_tris, hvu_sub⟩ := Finset.mem_filter.mp hvu_edge
        have hv_f₁ : v ∈ f₁ := hvu_sub (Finset.mem_insert_self v {u})
        have hu_f₁ : u ∈ f₁ :=
          hvu_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
        have hs_lk : f₁ \ {v} ∈ lkEdges :=
          List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hf₁_tris, decide_eq_true hv_f₁⟩, rfl⟩
        have hu_s : u ∈ f₁ \ {v} := Finset.mem_sdiff.mpr ⟨hu_f₁, by simp [huv]⟩
        have hu_lk : u ∈ lkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, f₁ \ {v}, hs_lk, hu_s⟩
        rw [← hLenEq u huv] at hvu_len1
        exact Finset.mem_filter.mpr ⟨hu_lk, hvu_len1⟩
    have hPairInj : Function.Injective (fun u : Fin N => ({v, u} : Finset (Fin N))) := by
      intro u₁ u₂ hEq
      dsimp only at hEq
      by_cases hu₁ : u₁ = v
      · subst hu₁
        have hu₂_mem : u₂ ∈ ({u₁, u₂} : Finset (Fin N)) :=
          Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
        rw [← hEq] at hu₂_mem
        rcases Finset.mem_insert.mp hu₂_mem with rfl | h
        · rfl
        · exact (Finset.mem_singleton.mp h).symm
      · have hu₁_mem : u₁ ∈ ({v, u₁} : Finset (Fin N)) :=
          Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
        rw [hEq] at hu₁_mem
        rcases Finset.mem_insert.mp hu₁_mem with h | h
        · exact False.elim (hu₁ h)
        · exact Finset.mem_singleton.mp h
    have hImgEq : D₁.image (fun u : Fin N => ({v, u} : Finset (Fin N))) =
        E_b.filter (fun e => v ∈ e) := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨u, hu_D₁, rfl⟩
        exact ⟨(hD₁_iff u).mp hu_D₁, Finset.mem_insert_self v {u}⟩
      · rintro ⟨he_bdry, hv_e⟩
        obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (hE_card2 e he_bdry)
        rcases Finset.mem_insert.mp hv_e with rfl | hvb
        · exact ⟨b, (hD₁_iff b).mpr he_bdry, rfl⟩
        · have hvb' : v = b := Finset.mem_singleton.mp hvb
          subst hvb'
          rw [Finset.pair_comm a v] at he_bdry ⊢
          exact ⟨a, (hD₁_iff a).mpr he_bdry, rfl⟩
    rw [← hImgEq, Finset.card_image_of_injective D₁ hPairInj]
    exact hD₁_card
  obtain ⟨cyc₀, hLen₀, hNodup₀, hVerts₀, hEdges₀⟩ :=
    hTwoReg N E_b hE_ne hE_card2 hE_conn hE_deg2
  let L : ℕ := cyc₀.length
  have hL_pos : 0 < L := by dsimp only [L]; omega
  have hv_base_V : v_base ∈ V_b := Finset.mem_filter.mpr ⟨Finset.mem_univ v_base, hBase⟩
  have hv_base_cyc₀ : v_base ∈ cyc₀ := (hVerts₀ v_base).mpr hv_base_V
  obtain ⟨idx₀, hidx₀_lt, hcyc₀_idx₀⟩ := List.mem_iff_getElem.mp hv_base_cyc₀
  let cyc : List (Fin N) := cyc₀.rotate idx₀
  have hLen : cyc.length = L := List.length_rotate cyc₀ idx₀
  have hCycWalk : IsBdryCycleWalk2 N tris cyc := by
    refine ⟨?_, List.nodup_rotate.mpr hNodup₀, ?_, ?_⟩
    · rw [hLen]
      exact hLen₀
    · intro v
      rw [List.mem_rotate, hVerts₀ v, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ v, h⟩⟩
    · intro k
      let k' : Fin L := ⟨(k.val + idx₀) % L, Nat.mod_lt _ hL_pos⟩
      let m₁ : ℕ := (k.val + 1) % cyc.length
      have hm₁ : m₁ < cyc.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      have h0 : cyc[k.val]'k.isLt = cyc₀[k'.val]'k'.isLt :=
        List.getElem_rotate cyc₀ idx₀ k.val k.isLt
      have h1 : cyc[m₁]'hm₁ = cyc₀[(m₁ + idx₀) % L]'(Nat.mod_lt _ hL_pos) :=
        List.getElem_rotate cyc₀ idx₀ m₁ hm₁
      have hModEq : (m₁ + idx₀) % L = (k'.val + 1) % L := by
        have hm₁_eq : m₁ = (k.val + 1) % L := congrArg (fun x => (k.val + 1) % x) hLen
        have hk'_eq : k'.val = (k.val + idx₀) % L := rfl
        rw [hm₁_eq, hk'_eq, Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1
        omega
      have h1' : cyc[m₁]'hm₁ = cyc₀[(k'.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k'.isLt)) :=
        h1.trans (hGetCongr _ _ hModEq)
      rw [h0, h1']
      exact hEdges₀ k'
  have hCyc0 : ∀ h0 : 0 < cyc.length, cyc[0]'h0 = v_base := by
    intro h0
    have hrot0 : cyc[0]'h0 = cyc₀[(0 + idx₀) % L]'(Nat.mod_lt _ hL_pos) :=
      List.getElem_rotate cyc₀ idx₀ 0 h0
    have hmod0 : (0 + idx₀) % L = idx₀ := by
      rw [Nat.zero_add]
      exact Nat.mod_eq_of_lt hidx₀_lt
    exact (hrot0.trans (hGetCongr _ _ hmod0)).trans hcyc₀_idx₀
  let M : ℕ := cyc.length
  have hM3 : 3 ≤ M := hCycWalk.1
  have hM_pos : 0 < M := by dsimp only [M]; omega
  have hCycNodup : cyc.Nodup := hCycWalk.2.1
  have hEnum := ((hDiskHom N tris hDisk).2 cyc hCycWalk).2.1
  have hCycAdj : ∀ (q : ℕ) (hq : q < M) (u : Fin N),
      ({cyc[q]'hq, u} : Finset (Fin N)) ∈ E_b →
        u = cyc[(q + 1) % M]'(Nat.mod_lt _ hM_pos) ∨
        u = cyc[(q + M - 1) % M]'(Nat.mod_lt _ hM_pos) := by
    intro q hq u he
    have hcard : ({cyc[q]'hq, u} : Finset (Fin N)).card = 2 := hE_card2 _ he
    have hu_ne : u ≠ cyc[q]'hq := by
      intro hEq
      rw [hEq] at hcard
      simp at hcard
    obtain ⟨j, hj_eq⟩ := (hEnum {cyc[q]'hq, u}).mp he
    let jn : ℕ := (j.val + 1) % M
    have hjn : jn < M := Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)
    have hq_mem : cyc[q]'hq ∈ ({cyc[j.val]'j.isLt, cyc[jn]'hjn} : Finset (Fin N)) := by
      rw [← hj_eq]
      exact Finset.mem_insert_self _ _
    have hu_mem : u ∈ ({cyc[j.val]'j.isLt, cyc[jn]'hjn} : Finset (Fin N)) := by
      rw [← hj_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
    rcases Finset.mem_insert.mp hq_mem with hqj | hqjn
    · have hq_idx : q = j.val := (List.Nodup.getElem_inj_iff hCycNodup).mp hqj
      rcases Finset.mem_insert.mp hu_mem with huj | hujn
      · exfalso
        exact hu_ne (huj.trans (hGetCongr j.isLt hq hq_idx.symm))
      · left
        have hujn' : u = cyc[jn]'hjn := Finset.mem_singleton.mp hujn
        have hidx_eq : jn = (q + 1) % M := by
          dsimp only [jn]
          rw [hq_idx]
        exact hujn'.trans (hGetCongr hjn _ hidx_eq)
    · have hqjn' : cyc[q]'hq = cyc[jn]'hjn := Finset.mem_singleton.mp hqjn
      have hq_idx : q = jn := (List.Nodup.getElem_inj_iff hCycNodup).mp hqjn'
      rcases Finset.mem_insert.mp hu_mem with huj | hujn
      · right
        have hj_prev : j.val = (q + M - 1) % M := by
          by_cases hj1 : j.val + 1 < M
          · have hjn_val : jn = j.val + 1 := Nat.mod_eq_of_lt hj1
            have hqM : q + M - 1 = j.val + M := by omega
            rw [hqM, Nat.add_mod_right]
            exact (Nat.mod_eq_of_lt j.isLt).symm
          · have hjM : j.val + 1 = M := by
              have hjlt : j.val < M := j.isLt
              omega
            have hjn_val : jn = 0 := by
              dsimp only [jn]
              rw [hjM, Nat.mod_self]
            have hqM : q + M - 1 = M - 1 := by omega
            rw [hqM, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
            omega
        exact huj.trans (hGetCongr j.isLt _ hj_prev)
      · exfalso
        have hujn' : u = cyc[jn]'hjn := Finset.mem_singleton.mp hujn
        exact hu_ne (hujn'.trans (hGetCongr hjn hq hq_idx.symm))
  refine ⟨cyc, hCycWalk, hCyc0, ?_⟩
  intro P hP_len hP_nodup hP_edges hP_avoid hcyc_pos
  have h1_lt : 0 + 1 < P.length := by omega
  have h0_lt : 0 < P.length := Nat.lt_of_succ_lt h1_lt
  have hP0_cyc : P[0]'h0_lt ∈ cyc :=
    (hCycWalk.2.2.1 (P[0]'h0_lt)).mpr ⟨_, hP_edges 0 h1_lt, Finset.mem_insert_self _ _⟩
  obtain ⟨p₀, hp₀_lt, hp₀_eq⟩ := List.mem_iff_getElem.mp hP0_cyc
  have hp₀_lt_M : p₀ < M := hp₀_lt
  have hp₀_ne0 : p₀ ≠ 0 := by
    intro hp0
    have hEq0 : cyc[p₀]'hp₀_lt = cyc[0]'hM_pos := hGetCongr hp₀_lt hM_pos hp0
    have hP0_base : P[0]'h0_lt = v_base := hp₀_eq.symm.trans (hEq0.trans (hCyc0 hM_pos))
    exact hP_avoid 0 h1_lt hP0_base
  have hp₀_ge1 : 1 ≤ p₀ := by omega
  have hEdge0 : ({cyc[p₀]'hp₀_lt_M, P[1]'h1_lt} : Finset (Fin N)) ∈ E_b := by
    have h := hP_edges 0 h1_lt
    rwa [← hp₀_eq] at h
  rcases hCycAdj p₀ hp₀_lt_M (P[1]'h1_lt) hEdge0 with hStepFwd | hStepBwd
  · have hIndFwd : ∀ (k : ℕ) (hk : k + 1 < P.length),
        p₀ + (k + 1) ≤ M ∧
        P[k]'(Nat.lt_of_succ_lt hk) = cyc[(p₀ + k) % M]'(Nat.mod_lt _ hM_pos) ∧
        P[k + 1]'hk = cyc[(p₀ + (k + 1)) % M]'(Nat.mod_lt _ hM_pos) := by
      intro k
      induction k with
      | zero =>
        intro hk
        refine ⟨by omega, ?_, hStepFwd⟩
        have hmod : p₀ = (p₀ + 0) % M := by
          rw [Nat.add_zero]
          exact (Nat.mod_eq_of_lt hp₀_lt_M).symm
        exact hp₀_eq.symm.trans (hGetCongr hp₀_lt_M _ hmod)
      | succ m ih =>
        intro hk
        obtain ⟨hBound_m1, hPm, hPm1⟩ := ih (Nat.lt_of_succ_lt hk)
        have hq_ne_M : p₀ + (m + 1) ≠ M := by
          intro hEqM
          have hmod0 : (p₀ + (m + 1)) % M = 0 := by rw [hEqM, Nat.mod_self]
          have hPm1_base : P[m + 1]'(Nat.lt_of_succ_lt hk) = v_base :=
            (hPm1.trans (hGetCongr _ hM_pos hmod0)).trans (hCyc0 hM_pos)
          exact hP_avoid (m + 1) hk hPm1_base
        have hq_lt : p₀ + (m + 1) < M := by omega
        have hBound_m2 : p₀ + (m + 1 + 1) ≤ M := by omega
        let q : ℕ := p₀ + (m + 1)
        have hPm1_q : P[m + 1]'(Nat.lt_of_succ_lt hk) = cyc[q]'hq_lt := by
          have hmod_q : (p₀ + (m + 1)) % M = q := Nat.mod_eq_of_lt hq_lt
          exact hPm1.trans (hGetCongr _ hq_lt hmod_q)
        have hEdge_m1 : ({cyc[q]'hq_lt, P[m + 2]'hk} : Finset (Fin N)) ∈ E_b := by
          have h := hP_edges (m + 1) hk
          rwa [hPm1_q] at h
        rcases hCycAdj q hq_lt (P[m + 2]'hk) hEdge_m1 with hNext | hBack
        · refine ⟨hBound_m2, hPm1, ?_⟩
          have hidx_eq : (q + 1) % M = (p₀ + (m + 1 + 1)) % M := by
            dsimp only [q]
            rw [Nat.add_assoc]
          exact hNext.trans (hGetCongr _ _ hidx_eq)
        · exfalso
          have hqM : (q + M - 1) % M = (p₀ + m) % M := by
            have h1 : q + M - 1 = (p₀ + m) + M := by dsimp only [q]; omega
            rw [h1, Nat.add_mod_right]
          have hEqPm : P[m + 2]'hk = P[m]'(Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)) :=
            (hBack.trans (hGetCongr _ _ hqM)).trans hPm.symm
          have hIdxEq : m + 2 = m := (List.Nodup.getElem_inj_iff hP_nodup).mp hEqPm
          omega
    refine ⟨p₀, true, ?_, ?_⟩
    · have hk_last : (P.length - 2) + 1 < P.length := by omega
      have hB := (hIndFwd (P.length - 2) hk_last).1
      have hSub : (P.length - 2) + 1 = P.length - 1 := by omega
      rwa [hSub] at hB
    · intro r hr
      dsimp only
      simp only [↓reduceIte]
      rcases r with _ | k
      · exact (hIndFwd 0 h1_lt).2.1
      · exact (hIndFwd k hr).2.2
  · have hP1_sub : P[1]'h1_lt = cyc[p₀ - 1]'(by omega) := by
      have hmod : (p₀ + M - 1) % M = p₀ - 1 := by
        have h1 : p₀ + M - 1 = (p₀ - 1) + M := by omega
        rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega : p₀ - 1 < M)
      exact hStepBwd.trans (hGetCongr _ (by omega) hmod)
    have hIndBwd : ∀ (k : ℕ) (hk : k + 1 < P.length),
        k + 1 ≤ p₀ ∧
        P[k]'(Nat.lt_of_succ_lt hk) = cyc[p₀ - k]'(by omega) ∧
        P[k + 1]'hk = cyc[p₀ - (k + 1)]'(by omega) := by
      intro k
      induction k with
      | zero =>
        intro hk
        exact ⟨hp₀_ge1, hp₀_eq.symm, hP1_sub⟩
      | succ m ih =>
        intro hk
        obtain ⟨hBound_m1, hPm, hPm1⟩ := ih (Nat.lt_of_succ_lt hk)
        have hq_ne0 : p₀ - (m + 1) ≠ 0 := by
          intro hEq0
          have hPm1_base : P[m + 1]'(Nat.lt_of_succ_lt hk) = v_base :=
            (hPm1.trans (hGetCongr _ hM_pos hEq0)).trans (hCyc0 hM_pos)
          exact hP_avoid (m + 1) hk hPm1_base
        have hBound_m2 : m + 1 + 1 ≤ p₀ := by omega
        let q : ℕ := p₀ - (m + 1)
        have hq_lt : q < M := by dsimp only [q]; omega
        have hEdge_m1 : ({cyc[q]'hq_lt, P[m + 2]'hk} : Finset (Fin N)) ∈ E_b := by
          have h := hP_edges (m + 1) hk
          rwa [hPm1] at h
        rcases hCycAdj q hq_lt (P[m + 2]'hk) hEdge_m1 with hBack | hNext
        · exfalso
          have hq1 : (q + 1) % M = p₀ - m := by
            have h1 : q + 1 = p₀ - m := by dsimp only [q]; omega
            rw [h1]
            exact Nat.mod_eq_of_lt (by omega : p₀ - m < M)
          have hEqPm : P[m + 2]'hk = P[m]'(Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)) :=
            (hBack.trans (hGetCongr _ _ hq1)).trans hPm.symm
          have hIdxEq : m + 2 = m := (List.Nodup.getElem_inj_iff hP_nodup).mp hEqPm
          omega
        · refine ⟨hBound_m2, hPm1, ?_⟩
          have hqM : (q + M - 1) % M = p₀ - (m + 1 + 1) := by
            have h1 : q + M - 1 = (p₀ - (m + 1 + 1)) + M := by dsimp only [q]; omega
            rw [h1, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega : p₀ - (m + 1 + 1) < M)
          exact hNext.trans (hGetCongr _ _ hqM)
    have hk_last : (P.length - 2) + 1 < P.length := by omega
    have hN_le_p0 : P.length - 1 ≤ p₀ := by
      have hB := (hIndBwd (P.length - 2) hk_last).1
      omega
    refine ⟨p₀ - (P.length - 1), false, by omega, ?_⟩
    intro r hr
    have hIdxMod : ((if false = true then p₀ - (P.length - 1) + r
        else p₀ - (P.length - 1) + (P.length - 1 - r)) % M) = p₀ - r := by
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hArith : p₀ - (P.length - 1) + (P.length - 1 - r) = p₀ - r := by omega
      rw [hArith]
      exact Nat.mod_eq_of_lt (by omega : p₀ - r < M)
    rcases r with _ | k
    · exact (hIndBwd 0 h1_lt).2.1.trans (hGetCongr _ _ hIdxMod.symm)
    · exact (hIndBwd k hr).2.2.trans (hGetCongr _ _ hIdxMod.symm)


theorem cut2sh_int_opp_link_and_lid_disk2 : (∀ (N : ℕ) (E_c : Finset (Finset (Fin N))),
      let V_c : Finset (Fin N) := Finset.univ.filter (fun v => ∃ e ∈ E_c, v ∈ e)
      E_c.Nonempty →
      (∀ e ∈ E_c, e.card = 2) →
      (∀ u ∈ V_c, ∀ v ∈ V_c,
        Relation.ReflTransGen (fun a b => ∃ e ∈ E_c, a ∈ e ∧ b ∈ e) u v) →
      (∀ v ∈ V_c, (E_c.filter (fun e => v ∈ e)).card = 2) →
      ∃ cyc : List (Fin N),
        3 ≤ cyc.length ∧
        cyc.Nodup ∧
        (∀ v : Fin N, v ∈ cyc ↔ v ∈ V_c) ∧
        (∀ k : Fin cyc.length,
          ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin N)) ∈ E_c)) →
    (∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCombDisk2 N tris →
      Surf2DiskF2BoundingAndLinkConst N tris ∧
      ∀ cyc : List (Fin N), IsBdryCycleWalk2 N tris cyc → Surf2BdryCycleSpec N tris cyc) →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (r₃ c₁ : ℝ)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₀ : Finset (Fin K.n))
      (ψ_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
      (K_sd : ZHCombMan3)
      (π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (X₀_sd : Finset (Fin K_sd.n))
      (σ_sd : Fin K_sd.n → ℤ)
      (C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n))
      (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card)))
      (C_star : Finset (Fin K.n))
      (ε_star : ℤ),
      Cut2SHSplitAndRetractSpec W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
        K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split →
      C_star ∈ fc1SurfComps K X₀ →
      (ε_star = -1 ∨ ε_star = 1) →
      ∃ (rimHalfOf : Finset (Fin (K_sd.n + X₀_sd.card)) →
          Finset (Fin (K_sd.n + X₀_sd.card)) → List (Finset (Fin (K_sd.n + X₀_sd.card))))
        (cycLidOf : Fin (K_sd.n + X₀_sd.card) →
          List (Fin (fc1cSdCard (fc1s1BuildSplitMan K_sd X₀_sd σ_sd)))),
        Cut2SHIntOppLidAndRimSpec K_sd X₀_sd σ_sd V_bdry_split (C_sd_of C_star) ε_star
          rimHalfOf cycLidOf :=
by
  classical
  intro hTwoReg hDiskHom
    W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
    K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split C_star ε_star
    hSplit hCstar hε
  let C_sd := C_sd_of C_star
  let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
  let emb_neg := fc1s1EmbNeg K_sd X₀_sd
  let emb_pos := fc1s1EmbPos K_sd X₀_sd
  let emb_side := if ε_star = 1 then emb_pos else emb_neg
  let emb_opp := if ε_star = 1 then emb_neg else emb_pos
  let X_opp := X₀_sd.image emb_opp
  let X_side := X₀_sd.image emb_side
  let C_opp := C_sd.image emb_opp
  let tris_C_opp := ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))).map
    (fun f => f.image emb_opp)
  let S_C_opp := surf2Carrier M_split.n tris_C_opp
  let V_act := (C_opp \ V_bdry_split).filter (fun u => decide (∃ f' ∈ tris_C_opp, u ∈ f'))

  obtain ⟨hCsd_sub, hEmbOpp_inj, hDisj_opp_side, hTris_nodup, hTets_nodup,
      hTet_props, hTris_props, hMax_act, hSector_sort, hLkPkg⟩ :=
    cut2sh_split_opp_surf_and_chordless_link
      W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
      K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split C_star ε_star
      hSplit hCstar hε

  have hCopp_sub : C_opp ⊆ X_opp := Finset.image_subset_image hCsd_sub

  have hTris_Xopp : ∀ f' ∈ tris_C_opp, f'.card = 3 ∧ f' ⊆ X_opp ∧
      ∃! t₀ : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n,
        t₀ ∈ M_split.tets ∧ f' ⊆ zhTetFinset t₀ := by
    intro f' hf'
    obtain ⟨hcard, hsub, hex1⟩ := hTris_props f' hf'
    exact ⟨hcard, Finset.Subset.trans hsub hCopp_sub, hex1⟩

  obtain ⟨rimHalfOf, hRimProps, hRimCover⟩ :=
    cut2sh_canonical_edge_rim_half M_split X_opp tris_C_opp V_act
      hTets_nodup (fun t' ht' => (hTet_props t' ht').1) hTris_Xopp
      (fun u hu => ⟨(hLkPkg u hu).1, (hLkPkg u hu).2.2⟩)

  have hLidPkg : ∀ u ∈ V_act,
      let L_u := fc1s1LkTris M_split u
      let Lid := cut2shLidTris M_split X_opp u
      IsCombDisk2 (fc1cSdCard M_split) Lid ∧
      (∀ e_lid : Finset (Fin (fc1cSdCard M_split)),
        e_lid ∈ surf2BdryEdges (fc1cSdCard M_split) Lid ↔
          ∃ (g : Finset (Fin M_split.n)) (u₁ w : Fin M_split.n)
            (hs2 : ({u, u₁, w} : Finset (Fin M_split.n)) ∈ fc1cSdFinset M_split)
            (hs3 : insert u g ∈ fc1cSdFinset M_split),
            g ∈ L_u ∧
            u₁ ∈ g ∩ X_opp ∧
            w ∈ g \ X_opp ∧
            e_lid = {fc1cSdEquiv M_split ⟨{u, u₁, w}, hs2⟩,
                     fc1cSdEquiv M_split ⟨insert u g, hs3⟩}) ∧
      (∀ s₁ s₂ s₃ : Finset (Fin M_split.n),
        (s₁, s₂, s₃) ∈ cut2shLidFlagFinset M_split X_opp u →
          s₁ ∩ X_opp = {u} ∧
          ((2 ≤ (s₂ ∩ X_opp).card) →
            ∃ (hs2 : s₂ ∈ fc1cSdFinset M_split) (hs3 : s₃ ∈ fc1cSdFinset M_split),
              ({fc1cSdEquiv M_split ⟨s₂, hs2⟩, fc1cSdEquiv M_split ⟨s₃, hs3⟩} :
                Finset (Fin (fc1cSdCard M_split))) ∈
                  surf2BdryEdges (fc1cSdCard M_split) Lid) ∧
          ((2 ≤ (s₃ ∩ X_opp).card) →
            ∃ hs3 : s₃ ∈ fc1cSdFinset M_split,
              ∃ e_lid ∈ surf2BdryEdges (fc1cSdCard M_split) Lid,
                fc1cSdEquiv M_split ⟨s₃, hs3⟩ ∈ e_lid)) ∧
      (∀ t' ∈ M_split.tets, u ∈ zhTetFinset t' → 2 ≤ (zhTetFinset t' ∩ X_opp).card →
        ∃ hs3 : zhTetFinset t' ∈ fc1cSdFinset M_split,
          ∃ e_lid ∈ surf2BdryEdges (fc1cSdCard M_split) Lid,
            fc1cSdEquiv M_split ⟨zhTetFinset t', hs3⟩ ∈ e_lid) := by
    intro u hu
    obtain ⟨hu_opp, _, hDisk_Lu, hNoAll, _, hEdgeCh, hVertCh⟩ := hLkPkg u hu
    exact cut2sh_chordless_link_lid_comb_disk2 hTwoReg hDiskHom M_split X_opp u
      hTets_nodup (fun t' ht' => (hTet_props t' ht').1) hu_opp
      hDisk_Lu hNoAll hEdgeCh hVertCh

  have hExCycForAll : ∀ u : Fin M_split.n, ∃ cyc : List (Fin (fc1cSdCard M_split)),
      u ∈ V_act →
        IsBdryCycleWalk2 (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u) cyc ∧
        (∀ u₁ u₂ : Fin M_split.n,
          u₁ ≠ u → u₂ ≠ u → u₁ ≠ u₂ →
          ({u, u₁, u₂} : Finset (Fin M_split.n)) ∈ tris_C_opp →
          let rh := rimHalfOf {u, u₁} {u, u₁, u₂}
          ∀ (hcyc_pos : 0 < cyc.length) (hs_mem : ∀ s ∈ rh, s ∈ fc1cSdFinset M_split),
            ∃ (k_start : ℕ) (b_fwd : Bool),
              k_start + (rh.length - 1) ≤ cyc.length ∧
              ∀ (r : ℕ) (hr : r < rh.length),
                let idx := if b_fwd then k_start + r else k_start + (rh.length - 1 - r)
                fc1cSdEquiv M_split ⟨rh[r]'hr, hs_mem (rh[r]'hr) (List.getElem_mem hr)⟩ =
                  cyc[idx % cyc.length]'(Nat.mod_lt _ hcyc_pos)) := by
    intro u
    by_cases hu : u ∈ V_act
    · obtain ⟨hDiskLid, hBdryLidIff, _, hTetBdry⟩ := hLidPkg u hu
      obtain ⟨f'_0, hf'0_mem, hu_f'0⟩ := (hLkPkg u hu).2.1
      obtain ⟨hf'0_card, hf'0_subC, t_base, ⟨ht_base_mem, hf'0_subT⟩, _⟩ :=
        hTris_props f'_0 hf'0_mem
      have hf'0_sub_inter : f'_0 ⊆ zhTetFinset t_base ∩ X_opp :=
        Finset.subset_inter hf'0_subT (Finset.Subset.trans hf'0_subC hCopp_sub)
      have hCard3_base : 3 ≤ (zhTetFinset t_base ∩ X_opp).card := by
        calc 3 = f'_0.card := hf'0_card.symm
          _ ≤ (zhTetFinset t_base ∩ X_opp).card := Finset.card_le_card hf'0_sub_inter
      obtain ⟨hs_base, hBase_bdry⟩ :=
        hTetBdry t_base ht_base_mem (hf'0_subT hu_f'0) (by omega)
      let v_base : Fin (fc1cSdCard M_split) := fc1cSdEquiv M_split ⟨zhTetFinset t_base, hs_base⟩
      obtain ⟨cyc, hCycWalk, _hCyc0, hPathEmbed⟩ :=
        cut2sh_disk2_rotated_cycle_and_path_embed hTwoReg hDiskHom
          (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u) v_base
          hDiskLid hBase_bdry
      refine ⟨cyc, fun _ => ⟨hCycWalk, ?_⟩⟩
      intro u₁ u₂ hu₁ hu₂ hu₁₂ hf' rh hcyc_pos hs_mem
      obtain ⟨hLen_rh, hNodup_rh, _, hInter_rh, _, hPairs_rh, _⟩ :=
        hRimProps u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
      let P : List (Fin (fc1cSdCard M_split)) :=
        List.ofFn (fun i : Fin rh.length =>
          fc1cSdEquiv M_split ⟨rh[i.val]'i.isLt, hs_mem (rh[i.val]'i.isLt) (List.getElem_mem i.isLt)⟩)
      have hLen_P : P.length = rh.length := List.length_ofFn
      have hNodup_P : P.Nodup := by
        rw [List.nodup_ofFn]
        intro i j hij
        have hSubEq := (fc1cSdEquiv M_split).injective hij
        have hElemEq : rh[i.val]'i.isLt = rh[j.val]'j.isLt := congrArg Subtype.val hSubEq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup_rh).mp hElemEq)
      let toSdVert : Finset (Fin M_split.n) → Fin (fc1cSdCard M_split) :=
        fun s => if hs : s ∈ fc1cSdFinset M_split then fc1cSdEquiv M_split ⟨s, hs⟩ else v_base
      have hEdges_P : ∀ (k : ℕ) (hk : k + 1 < P.length),
          ({P[k]'(Nat.lt_of_succ_lt hk), P[k + 1]'hk} : Finset (Fin (fc1cSdCard M_split))) ∈
            surf2BdryEdges (fc1cSdCard M_split) (cut2shLidTris M_split X_opp u) := by
        intro k hk
        have hk' : k + 1 < rh.length := by rwa [← hLen_P]
        have hk0' : k < rh.length := Nat.lt_of_succ_lt hk'
        obtain ⟨t_k, ht_k, w_k, hw_k, hsub_k, hpair_k⟩ := hPairs_rh k hk'
        have hu_tk : u ∈ zhTetFinset t_k :=
          hsub_k.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self u {u₁}))
        have hu₁_tk : u₁ ∈ zhTetFinset t_k :=
          hsub_k.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)))
        have hw_tk : w_k ∈ zhTetFinset t_k :=
          hsub_k.1 (Finset.mem_insert_self w_k {u, u₁})
        let g_k : Finset (Fin M_split.n) := zhTetFinset t_k \ {u}
        have hg_k_mem : g_k ∈ fc1s1LkTris M_split u := by
          unfold fc1s1LkTris
          exact List.mem_map.mpr ⟨t_k, List.mem_filter.mpr ⟨ht_k, decide_eq_true hu_tk⟩, rfl⟩
        have hIns_gk : insert u g_k = zhTetFinset t_k := by
          ext x
          by_cases hxu : x = u
          · subst hxu; simp [hu_tk]
          · simp [g_k, hxu]
        have hu₁_Xopp : u₁ ∈ X_opp :=
          (hTris_Xopp {u, u₁, u₂} hf').2.1
            (Finset.mem_insert_of_mem (Finset.mem_insert_self u₁ {u₂}))
        have hu₁_gk : u₁ ∈ g_k ∩ X_opp :=
          Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu₁_tk, by simp [hu₁]⟩, hu₁_Xopp⟩
        have hw_ne_u : w_k ≠ u := fun hEq => hw_k (hEq ▸ (hLkPkg u hu).1)
        have hw_gk : w_k ∈ g_k \ X_opp :=
          Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hw_tk, by simp [hw_ne_u]⟩, hw_k⟩
        have hSet3_eq : ({u, u₁, w_k} : Finset (Fin M_split.n)) = insert w_k {u, u₁} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hs2_k : ({u, u₁, w_k} : Finset (Fin M_split.n)) ∈ fc1cSdFinset M_split := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, by simp⟩, t_k, ht_k, ?_⟩
          rw [hSet3_eq]
          exact hsub_k.1
        have hs3_k : insert u g_k ∈ fc1cSdFinset M_split := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, by simp⟩, t_k, ht_k, ?_⟩
          rw [hIns_gk]
        have hPair_sd :
            ({P[k]'(Nat.lt_of_succ_lt hk), P[k + 1]'hk} : Finset (Fin (fc1cSdCard M_split))) =
              {fc1cSdEquiv M_split ⟨{u, u₁, w_k}, hs2_k⟩,
               fc1cSdEquiv M_split ⟨insert u g_k, hs3_k⟩} := by
          have hpair_k' :
              ({rh[k]'hk0', rh[k + 1]'hk'} : Finset (Finset (Fin M_split.n))) =
                {({u, u₁, w_k} : Finset (Fin M_split.n)), insert u g_k} := by
            rw [hSet3_eq, hIns_gk]
            exact hpair_k
          have himg := congrArg (Finset.image toSdVert) hpair_k'
          simp only [Finset.image_insert, Finset.image_singleton] at himg
          have hk_m := hs_mem (rh[k]'hk0') (List.getElem_mem hk0')
          have hk1_m := hs_mem (rh[k + 1]'hk') (List.getElem_mem hk')
          have h0_eq : toSdVert (rh[k]'hk0') = P[k]'(Nat.lt_of_succ_lt hk) := by
            dsimp only [toSdVert, P]
            rw [dif_pos hk_m, List.getElem_ofFn]
          have h1_eq : toSdVert (rh[k + 1]'hk') = P[k + 1]'hk := by
            dsimp only [toSdVert, P]
            rw [dif_pos hk1_m, List.getElem_ofFn]
          have h2_eq : toSdVert ({u, u₁, w_k} : Finset (Fin M_split.n)) =
              fc1cSdEquiv M_split ⟨{u, u₁, w_k}, hs2_k⟩ := dif_pos hs2_k
          have h3_eq : toSdVert (insert u g_k) =
              fc1cSdEquiv M_split ⟨insert u g_k, hs3_k⟩ := dif_pos hs3_k
          rwa [h0_eq, h1_eq, h2_eq, h3_eq] at himg
        exact (hBdryLidIff _).mpr ⟨g_k, u₁, w_k, hs2_k, hs3_k, hg_k_mem, hu₁_gk, hw_gk, hPair_sd⟩
      have hAvoid_P : ∀ (r : ℕ) (hr : r + 1 < P.length), P[r]'(Nat.lt_of_succ_lt hr) ≠ v_base := by
        intro r hr hEq
        have hr' : r + 1 < rh.length := by rwa [← hLen_P]
        have hr0' : r < rh.length := Nat.lt_of_succ_lt hr'
        have hP_r : P[r]'(Nat.lt_of_succ_lt hr) =
            fc1cSdEquiv M_split ⟨rh[r]'hr0', hs_mem (rh[r]'hr0') (List.getElem_mem hr0')⟩ := by
          dsimp only [P]
          rw [List.getElem_ofFn]
        rw [hP_r] at hEq
        have hSetEq : rh[r]'hr0' = zhTetFinset t_base :=
          congrArg Subtype.val ((fc1cSdEquiv M_split).injective hEq)
        have hInterEq : (rh[r]'hr0') ∩ X_opp = zhTetFinset t_base ∩ X_opp :=
          congrArg (· ∩ X_opp) hSetEq
        rw [hInter_rh r hr'] at hInterEq
        have hCard2 : ({u, u₁} : Finset (Fin M_split.n)).card = 2 :=
          Finset.card_pair hu₁.symm
        have hCardEq : ({u, u₁} : Finset (Fin M_split.n)).card =
            (zhTetFinset t_base ∩ X_opp).card := congrArg Finset.card hInterEq
        omega
      have hLen_P2 : 2 ≤ P.length := by
        rw [hLen_P]
        exact hLen_rh
      obtain ⟨k_start, b_fwd, hBound, hMatch⟩ :=
        hPathEmbed P hLen_P2 hNodup_P hEdges_P hAvoid_P hcyc_pos
      rw [hLen_P] at hBound
      refine ⟨k_start, b_fwd, hBound, ?_⟩
      intro r hr
      have hr_P : r < P.length := by rwa [hLen_P]
      have hPr : P[r]'hr_P =
          fc1cSdEquiv M_split ⟨rh[r]'hr, hs_mem (rh[r]'hr) (List.getElem_mem hr)⟩ := by
        dsimp only [P]
        rw [List.getElem_ofFn]
      have hM := hMatch r hr_P
      rw [hPr] at hM
      have hIdxEq :
          (if b_fwd then k_start + r else k_start + (P.length - 1 - r)) =
            (if b_fwd then k_start + r else k_start + (rh.length - 1 - r)) := by
        rw [hLen_P]
      simpa only [hIdxEq] using hM
    · exact ⟨[], fun hu_in => False.elim (hu hu_in)⟩

  let cycLidOf : Fin M_split.n → List (Fin (fc1cSdCard M_split)) :=
    fun u => Classical.choose (hExCycForAll u)
  have hCycSpec := fun u => Classical.choose_spec (hExCycForAll u)

  refine ⟨rimHalfOf, cycLidOf,
    hCsd_sub, hEmbOpp_inj, hDisj_opp_side, hTris_nodup, hTets_nodup,
    hTet_props, hTris_props, hMax_act, hSector_sort,
    ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact ⟨(hLidPkg u hu).1, (hCycSpec u hu).1⟩
  · intro u hu s₁ s₂ s₃ hfl
    exact (hLidPkg u hu).2.2.1 s₁ s₂ s₃ hfl
  · intro u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
    obtain ⟨hLen_rh, _hNodup_rh, hMem_rh, hInter_rh, hLast_rh, hPairs_rh, hMid_rh⟩ :=
      hRimProps u hu u₁ u₂ hu₁ hu₂ hu₁₂ hf'
    exact ⟨hLen_rh, (hCycSpec u hu).2 u₁ u₂ hu₁ hu₂ hu₁₂ hf',
      hMem_rh, hInter_rh, hLast_rh, hPairs_rh, hMid_rh⟩
  · intro u hu e_lid he_lid
    obtain ⟨_, hBdryLidIff, _, _⟩ := hLidPkg u hu
    obtain ⟨g, u₁, w, hs2, hs3, hg, hu₁, hw, rfl⟩ := (hBdryLidIff e_lid).mp he_lid
    obtain ⟨u₂, hu₁_ne, hu₂_ne, hu₁₂_ne, hf', k, hk, hpair⟩ :=
      hRimCover u hu g hg u₁ hu₁ w hw
    let rh := rimHalfOf {u, u₁} {u, u₁, u₂}
    have hMem_rh := (hRimProps u hu u₁ u₂ hu₁_ne hu₂_ne hu₁₂_ne hf').2.2.1
    have hk0 : k < rh.length := Nat.lt_of_succ_lt hk
    have hs0 : rh[k]'hk0 ∈ fc1cSdFinset M_split := (hMem_rh _ (List.getElem_mem hk0)).1
    have hs1 : rh[k + 1]'hk ∈ fc1cSdFinset M_split := (hMem_rh _ (List.getElem_mem hk)).1
    refine ⟨u₁, u₂, hu₁_ne, hu₂_ne, hu₁₂_ne, hf', k, hk, hs0, hs1, ?_⟩
    let toSdVert : Finset (Fin M_split.n) → Fin (fc1cSdCard M_split) :=
      fun s => if hs : s ∈ fc1cSdFinset M_split then fc1cSdEquiv M_split ⟨s, hs⟩ else
        fc1cSdEquiv M_split ⟨{u, u₁, w}, hs2⟩
    have himg := congrArg (Finset.image toSdVert) hpair.symm
    simp only [Finset.image_insert, Finset.image_singleton] at himg
    have h0_eq : toSdVert ({u, u₁, w} : Finset (Fin M_split.n)) =
        fc1cSdEquiv M_split ⟨{u, u₁, w}, hs2⟩ := dif_pos hs2
    have h1_eq : toSdVert (insert u g) =
        fc1cSdEquiv M_split ⟨insert u g, hs3⟩ := dif_pos hs3
    have h2_eq : toSdVert (rh[k]'hk0) =
        fc1cSdEquiv M_split ⟨rh[k]'hk0, hs0⟩ := dif_pos hs0
    have h3_eq : toSdVert (rh[k + 1]'hk) =
        fc1cSdEquiv M_split ⟨rh[k + 1]'hk, hs1⟩ := dif_pos hs1
    rwa [h0_eq, h1_eq, h2_eq, h3_eq] at himg


theorem cut2sh_disk2_perim_arc_pa_reparam : CombDisk2SquareParamProp →
    ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N)),
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      ∃ (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Φ : ℝ × ℝ → (Fin N → ℝ))
        (wArcOf : ℕ → ℕ → Bool → ℝ → ℝ × ℝ),
        IsSquareTri2 sqTris ∧
        ContinuousOn Φ (closedSquare2 1) ∧
        Set.InjOn Φ (closedSquare2 1) ∧
        Φ '' (closedSquare2 1) = surf2Carrier N tris ∧
        (∀ T ∈ sqTris,
          (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
          (∃ f ∈ tris, Φ '' (triHull2D T) ⊆ simplexCarrier N f)) ∧
        (∀ p ∈ closedSquare2 1,
          Φ p ∈ surf2BdryCarrier N tris ↔ max (|p.1|) (|p.2|) = 1) ∧
        (∀ (k_start n : ℕ) (b_fwd : Bool),
          1 ≤ n → n < cyc.length → k_start + n ≤ cyc.length →
          Cut2SHPerimArcSpec N cyc Φ k_start n b_fwd (wArcOf k_start n b_fwd)) :=
by
  classical
  intro hDiskParam N tris cyc hDisk hWalk
  obtain ⟨sqTris, Φ, θ, hSqTri, hContΦ, hInjΦ, hImgΦ, hTriAff, hBdryIff,
    hContθ, hθ0, hθ1, hθMaps, hPerimEq⟩ := hDiskParam N tris cyc hDisk hWalk

  
  
  
  let L_quarter : Fin 4 → ℝ →ᵃ[ℝ] (ℝ × ℝ) := fun q =>
    if q.val = 0 then AffineMap.lineMap ((1 : ℝ), (-1 : ℝ)) (1, 7)
    else if q.val = 1 then AffineMap.lineMap ((3 : ℝ), (1 : ℝ)) (-5, 1)
    else if q.val = 2 then AffineMap.lineMap ((-1 : ℝ), (5 : ℝ)) (-1, -3)
    else AffineMap.lineMap ((-7 : ℝ), (-1 : ℝ)) (1, -1)

  have hPerimAtOne : sqPerimParam 1 (8 * (1 : ℝ)) = (1, -1) := by
    unfold sqPerimParam
    dsimp only
    have hdiv : (8 * (1 : ℝ)) / (8 * 1) = ((1 : ℤ) : ℝ) := by norm_num
    rw [ite_eq_right (by norm_num), hdiv, Int.floor_intCast]
    norm_num

  have hPerimIco : ∀ t : ℝ, 0 ≤ t → t < 1 →
      sqPerimParam 1 (8 * t) =
        if 8 * t < 2 then (1, -1 + 8 * t)
        else if 8 * t < 4 then (3 - 8 * t, 1)
        else if 8 * t < 6 then (-1, 5 - 8 * t)
        else (-7 + 8 * t, -1) := by
    intro t ht0 ht1
    unfold sqPerimParam
    dsimp only
    have hdiv : (8 * t) / (8 * (1 : ℝ)) = t := by ring
    have hfl : Int.floor t = 0 := Int.floor_eq_iff.mpr ⟨by simpa using ht0, by simpa using ht1⟩
    rw [ite_eq_right (by norm_num), hdiv, hfl]
    simp only [Int.cast_zero, mul_zero, sub_zero, mul_one]

  have hPerimQuarters : ∀ (q : Fin 4) (t : ℝ),
      t ∈ Set.Icc ((q.val : ℝ) / 4) (((q.val + 1 : ℕ) : ℝ) / 4) →
      sqPerimParam 1 (8 * t) = L_quarter q t := by
    intro q t ht
    fin_cases q <;> dsimp only at ht ⊢
    · have ht' : 0 ≤ t ∧ t ≤ 1 / 4 := ⟨by push_cast at ht; linarith [ht.1], by push_cast at ht; linarith [ht.2]⟩
      have hL : L_quarter ⟨0, by decide⟩ t = (1, -1 + 8 * t) := by
        dsimp [L_quarter]
        rw [AffineMap.lineMap_apply_module]
        ext <;> (simp; try ring)
      rw [hL]
      rcases lt_or_eq_of_le ht'.2 with hlt | rfl
      · rw [hPerimIco t ht'.1 (by linarith), ite_eq_left (by linarith)]
      · rw [hPerimIco (1 / 4) (by norm_num) (by norm_num)]
        norm_num
    · have ht' : 1 / 4 ≤ t ∧ t ≤ 1 / 2 := ⟨by push_cast at ht; linarith [ht.1], by push_cast at ht; linarith [ht.2]⟩
      have hL : L_quarter ⟨1, by decide⟩ t = (3 - 8 * t, 1) := by
        dsimp [L_quarter]
        rw [AffineMap.lineMap_apply_module]
        ext <;> (simp; try ring)
      rw [hL]
      rcases lt_or_eq_of_le ht'.2 with hlt | rfl
      · rw [hPerimIco t (by linarith) (by linarith),
            ite_eq_right (by linarith),
            ite_eq_left (by linarith)]
      · rw [hPerimIco (1 / 2) (by norm_num) (by norm_num)]
        norm_num
    · have ht' : 1 / 2 ≤ t ∧ t ≤ 3 / 4 := ⟨by push_cast at ht; linarith [ht.1], by push_cast at ht; linarith [ht.2]⟩
      have hL : L_quarter ⟨2, by decide⟩ t = (-1, 5 - 8 * t) := by
        dsimp [L_quarter]
        rw [AffineMap.lineMap_apply_module]
        ext <;> (simp; try ring)
      rw [hL]
      rcases lt_or_eq_of_le ht'.2 with hlt | rfl
      · rw [hPerimIco t (by linarith) (by linarith),
            ite_eq_right (by linarith),
            ite_eq_right (by linarith),
            ite_eq_left (by linarith)]
      · rw [hPerimIco (3 / 4) (by norm_num) (by norm_num)]
        norm_num
    · have ht' : 3 / 4 ≤ t ∧ t ≤ 1 := ⟨by push_cast at ht; linarith [ht.1], by push_cast at ht; linarith [ht.2]⟩
      have hL : L_quarter ⟨3, by decide⟩ t = (-7 + 8 * t, -1) := by
        dsimp [L_quarter]
        rw [AffineMap.lineMap_apply_module]
        ext <;> (simp; try ring)
      rw [hL]
      rcases lt_or_eq_of_le ht'.2 with hlt | rfl
      · rw [hPerimIco t (by linarith) hlt,
            ite_eq_right (by linarith),
            ite_eq_right (by linarith),
            ite_eq_right (by linarith)]
      · rw [hPerimAtOne]
        norm_num

  have hPerimSq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      sqPerimParam 1 (8 * t) ∈ closedSquare2 1 ∧
      max (|(sqPerimParam 1 (8 * t)).1|) (|(sqPerimParam 1 (8 * t)).2|) = 1 := by
    intro t ⟨ht0, ht1⟩
    by_cases hq1 : t < 1 / 4
    · have hp : sqPerimParam 1 (8 * t) = (1, -1 + 8 * t) := by
        rw [hPerimIco t ht0 (by linarith), ite_eq_left (by linarith)]
      rw [hp]
      have habs : |-1 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨⟨by norm_num, habs⟩, ?_⟩
      dsimp only
      rw [abs_one, max_eq_left habs]
    · by_cases hq2 : t < 1 / 2
      · have hp : sqPerimParam 1 (8 * t) = (3 - 8 * t, 1) := by
          rw [hPerimIco t ht0 (by linarith),
              ite_eq_right (by linarith),
              ite_eq_left (by linarith)]
        rw [hp]
        have habs : |3 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        refine ⟨⟨habs, by norm_num⟩, ?_⟩
        dsimp only
        rw [abs_one, max_eq_right habs]
      · by_cases hq3 : t < 3 / 4
        · have hp : sqPerimParam 1 (8 * t) = (-1, 5 - 8 * t) := by
            rw [hPerimIco t ht0 (by linarith),
                ite_eq_right (by linarith),
                ite_eq_right (by linarith),
                ite_eq_left (by linarith)]
          rw [hp]
          have habs : |5 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          refine ⟨⟨by norm_num, habs⟩, ?_⟩
          dsimp only
          rw [show |(-1 : ℝ)| = 1 by norm_num, max_eq_left habs]
        · rcases lt_or_eq_of_le ht1 with hlt1 | rfl
          · have hp : sqPerimParam 1 (8 * t) = (-7 + 8 * t, -1) := by
              rw [hPerimIco t ht0 hlt1,
                  ite_eq_right (by linarith),
                  ite_eq_right (by linarith),
                  ite_eq_right (by linarith)]
            rw [hp]
            have habs : |-7 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            refine ⟨⟨habs, by norm_num⟩, ?_⟩
            dsimp only
            rw [show |(-1 : ℝ)| = 1 by norm_num, max_eq_right habs]
          · rw [hPerimAtOne]
            refine ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

  have hPerimLeftInv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (sqPerimCoord (sqPerimParam 1 (8 * t)).1 (sqPerimParam 1 (8 * t)).2).2 / 8 = t := by
    intro t ⟨ht0, ht1⟩
    have hmax := (hPerimSq t ⟨ht0, le_of_lt ht1⟩).2
    by_cases hq1 : t < 1 / 4
    · have hp : sqPerimParam 1 (8 * t) = (1, -1 + 8 * t) := by
        rw [hPerimIco t ht0 ht1, ite_eq_left (by linarith)]
      rw [hp] at hmax ⊢
      unfold sqPerimCoord
      dsimp only at hmax ⊢
      rw [hmax,
          ite_eq_right (by norm_num),
          ite_eq_left ⟨rfl, by linarith⟩]
      ring
    · by_cases hq2 : t < 1 / 2
      · have hp : sqPerimParam 1 (8 * t) = (3 - 8 * t, 1) := by
          rw [hPerimIco t ht0 ht1,
              ite_eq_right (by linarith),
              ite_eq_left (by linarith)]
        rw [hp] at hmax ⊢
        unfold sqPerimCoord
        dsimp only at hmax ⊢
        rw [hmax,
            ite_eq_right (by norm_num),
            ite_eq_right (by intro h; linarith [h.2]),
            ite_eq_left ⟨rfl, by linarith⟩]
        ring
      · by_cases hq3 : t < 3 / 4
        · have hp : sqPerimParam 1 (8 * t) = (-1, 5 - 8 * t) := by
            rw [hPerimIco t ht0 ht1,
                ite_eq_right (by linarith),
                ite_eq_right (by linarith),
                ite_eq_left (by linarith)]
          rw [hp] at hmax ⊢
          unfold sqPerimCoord
          dsimp only at hmax ⊢
          rw [hmax,
              ite_eq_right (by norm_num),
              ite_eq_right (by intro h; norm_num at h),
              ite_eq_right (by intro h; norm_num at h),
              ite_eq_left ⟨by norm_num, by linarith⟩]
          ring
        · have hp : sqPerimParam 1 (8 * t) = (-7 + 8 * t, -1) := by
            rw [hPerimIco t ht0 ht1,
                ite_eq_right (by linarith),
                ite_eq_right (by linarith),
                ite_eq_right (by linarith)]
          rw [hp] at hmax ⊢
          unfold sqPerimCoord
          dsimp only at hmax ⊢
          rw [hmax,
              ite_eq_right (by norm_num),
              ite_eq_right (by intro h; linarith [h.1]),
              ite_eq_right (by intro h; norm_num at h),
              ite_eq_right (by intro h; norm_num at h)]
          ring

  have hPerimInj : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      sqPerimParam 1 (8 * t₁) = sqPerimParam 1 (8 * t₂) →
      t₁ = t₂ ∨ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0) := by
    intro t₁ ⟨ht₁0, ht₁1⟩ t₂ ⟨ht₂0, ht₂1⟩ hEq
    have h0_eq_1 : sqPerimParam 1 (8 * (0 : ℝ)) = sqPerimParam 1 (8 * (1 : ℝ)) := by
      rw [hPerimIco 0 (by norm_num) (by norm_num), hPerimAtOne]
      norm_num
    rcases lt_or_eq_of_le ht₁1 with h1_lt | rfl
    · rcases lt_or_eq_of_le ht₂1 with h2_lt | rfl
      · left
        calc t₁ = (sqPerimCoord (sqPerimParam 1 (8 * t₁)).1 (sqPerimParam 1 (8 * t₁)).2).2 / 8 :=
              (hPerimLeftInv t₁ ⟨ht₁0, h1_lt⟩).symm
          _ = (sqPerimCoord (sqPerimParam 1 (8 * t₂)).1 (sqPerimParam 1 (8 * t₂)).2).2 / 8 := by
              rw [hEq]
          _ = t₂ := hPerimLeftInv t₂ ⟨ht₂0, h2_lt⟩
      · right; left
        refine ⟨?_, rfl⟩
        have hEq0 : sqPerimParam 1 (8 * t₁) = sqPerimParam 1 (8 * (0 : ℝ)) := hEq.trans h0_eq_1.symm
        calc t₁ = (sqPerimCoord (sqPerimParam 1 (8 * t₁)).1 (sqPerimParam 1 (8 * t₁)).2).2 / 8 :=
              (hPerimLeftInv t₁ ⟨ht₁0, h1_lt⟩).symm
          _ = (sqPerimCoord (sqPerimParam 1 (8 * (0 : ℝ))).1 (sqPerimParam 1 (8 * (0 : ℝ))).2).2 / 8 := by
              rw [hEq0]
          _ = 0 := hPerimLeftInv 0 ⟨by norm_num, by norm_num⟩
    · rcases lt_or_eq_of_le ht₂1 with h2_lt | rfl
      · right; right
        refine ⟨rfl, ?_⟩
        have hEq0 : sqPerimParam 1 (8 * (0 : ℝ)) = sqPerimParam 1 (8 * t₂) := h0_eq_1.trans hEq
        calc t₂ = (sqPerimCoord (sqPerimParam 1 (8 * t₂)).1 (sqPerimParam 1 (8 * t₂)).2).2 / 8 :=
              (hPerimLeftInv t₂ ⟨ht₂0, h2_lt⟩).symm
          _ = (sqPerimCoord (sqPerimParam 1 (8 * (0 : ℝ))).1 (sqPerimParam 1 (8 * (0 : ℝ))).2).2 / 8 := by
              rw [hEq0]
          _ = 0 := hPerimLeftInv 0 ⟨by norm_num, by norm_num⟩
      · exact Or.inl rfl

  
  
  
  let M : ℕ := cyc.length
  have hM3 : 3 ≤ M := hWalk.1
  have hNodup : cyc.Nodup := hWalk.2.1
  have hM_pos_nat : 0 < M := by omega
  have hM_ne : cyc.length ≠ 0 := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hM_r_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos

  have hGetCongr : ∀ {i j : ℕ} (hi : i < cyc.length) (hj : j < cyc.length),
      i = j → cyc[i]'hi = cyc[j]'hj := by
    rintro i _ hi _ rfl; rfl

  have hPairVec : ∀ (v₀ v₁ : Fin N) (c₀ c₁ : ℝ),
      (fun j : Fin N => (if j = v₀ then c₀ else 0) + (if j = v₁ then c₁ else 0)) =
        c₀ • (Pi.single v₀ (1 : ℝ) : Fin N → ℝ) +
        c₁ • (Pi.single v₁ (1 : ℝ) : Fin N → ℝ) := by
    intro v₀ v₁ c₀ c₁
    ext j
    simp [Pi.single_apply]

  have hCycleSeg : ∀ (m : ℕ) (hm : m < M) (u : ℝ),
      u ∈ Set.Icc ((m : ℝ) / (M : ℝ)) (((m + 1 : ℕ) : ℝ) / (M : ℝ)) →
      polyCycleLoop cyc u =
        (((m + 1 : ℕ) : ℝ) - (M : ℝ) * u) • (Pi.single (cyc[m]'hm) (1 : ℝ) : Fin N → ℝ) +
        ((M : ℝ) * u - (m : ℝ)) •
          (Pi.single (cyc[(m + 1) % M]'(Nat.mod_lt _ hM_pos_nat)) (1 : ℝ) : Fin N → ℝ) := by
    intro m hm u ⟨hu_lo, hu_hi⟩
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg m) (le_of_lt hM_pos)
    have hu0 : 0 ≤ u := le_trans hm_nonneg hu_lo
    have hm1_le_M : ((m + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 :=
      (div_le_one hM_pos).mpr (by exact_mod_cast (show m + 1 ≤ M by omega))
    rcases lt_or_eq_of_le hu_hi with hu_lt | rfl
    · have hu1 : u < 1 := lt_of_lt_of_le hu_lt hm1_le_M
      have hfl_u : Int.floor u = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hu0, by simpa using hu1⟩
      have hs_lo : (m : ℝ) ≤ (M : ℝ) * u := by
        have := (div_le_iff₀ hM_pos).mp hu_lo
        linarith
      have hs_hi : (M : ℝ) * u < (m : ℝ) + 1 := by
        have := (lt_div_iff₀ hM_pos).mp hu_lt
        push_cast at this
        linarith
      have hfl_s : Int.floor ((M : ℝ) * (u - (Int.floor u : ℝ))) = (m : ℤ) := by
        rw [hfl_u]
        simp only [Int.cast_zero, sub_zero]
        exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast hs_lo, by exact_mod_cast hs_hi⟩
      have hk_eq : min (M - 1) (Int.floor ((M : ℝ) * (u - (Int.floor u : ℝ)))).toNat = m := by
        rw [hfl_s]
        have : ((m : ℤ)).toNat = m := rfl
        rw [this]
        omega
      unfold polyCycleLoop
      rw [dite_eq_right hM_ne]
      dsimp only
      rw [hPairVec]
      have hα_eq : (M : ℝ) * (u - (Int.floor u : ℝ)) -
          ((min (cyc.length - 1) (Int.floor ((cyc.length : ℝ) * (u - (Int.floor u : ℝ)))).toNat : ℕ) : ℝ) =
          (M : ℝ) * u - (m : ℝ) := by
        change (M : ℝ) * (u - (Int.floor u : ℝ)) -
          ((min (M - 1) (Int.floor ((M : ℝ) * (u - (Int.floor u : ℝ)))).toNat : ℕ) : ℝ) =
          (M : ℝ) * u - (m : ℝ)
        rw [hk_eq, hfl_u]
        simp
      have h1α_eq : 1 - ((M : ℝ) * u - (m : ℝ)) = ((m + 1 : ℕ) : ℝ) - (M : ℝ) * u := by
        push_cast; ring
      have hv0 : cyc[min (cyc.length - 1)
          (Int.floor ((cyc.length : ℝ) * (u - (Int.floor u : ℝ)))).toNat]'(by omega) = cyc[m]'hm :=
        hGetCongr _ hm hk_eq
      have hv1 : cyc[(min (cyc.length - 1)
          (Int.floor ((cyc.length : ℝ) * (u - (Int.floor u : ℝ)))).toNat + 1) % cyc.length]'
          (Nat.mod_lt _ (Nat.pos_of_ne_zero hM_ne)) =
          cyc[(m + 1) % M]'(Nat.mod_lt _ hM_pos_nat) :=
        hGetCongr _ _ (congrArg (fun x => (x + 1) % M) hk_eq)
      rw [hv0, hv1]
      change (1 - ((M : ℝ) * (u - (Int.floor u : ℝ)) -
          ((min (cyc.length - 1) (Int.floor ((cyc.length : ℝ) * (u - (Int.floor u : ℝ)))).toNat : ℕ) : ℝ))) •
          (Pi.single (cyc[m]'hm) (1 : ℝ) : Fin N → ℝ) +
        ((M : ℝ) * (u - (Int.floor u : ℝ)) -
          ((min (cyc.length - 1) (Int.floor ((cyc.length : ℝ) * (u - (Int.floor u : ℝ)))).toNat : ℕ) : ℝ)) •
          (Pi.single (cyc[(m + 1) % M]'(Nat.mod_lt _ hM_pos_nat)) (1 : ℝ) : Fin N → ℝ) = _
      rw [hα_eq, h1α_eq]
    · by_cases hm1_lt : m + 1 < M
      · have hu1 : ((m + 1 : ℕ) : ℝ) / (M : ℝ) < 1 :=
          (div_lt_one hM_pos).mpr (by exact_mod_cast hm1_lt)
        have hfl_u : Int.floor (((m + 1 : ℕ) : ℝ) / (M : ℝ)) = 0 :=
          Int.floor_eq_iff.mpr ⟨by simpa using hu0, by simpa using hu1⟩
        have hs_eq : (M : ℝ) * ((((m + 1 : ℕ) : ℝ) / (M : ℝ)) -
            (Int.floor (((m + 1 : ℕ) : ℝ) / (M : ℝ)) : ℝ)) = ((m + 1 : ℕ) : ℝ) := by
          rw [hfl_u, Int.cast_zero, sub_zero, mul_div_cancel₀ _ hM_r_ne]
        have hk_eq : min (M - 1)
            (Int.floor ((M : ℝ) * ((((m + 1 : ℕ) : ℝ) / (M : ℝ)) -
              (Int.floor (((m + 1 : ℕ) : ℝ) / (M : ℝ)) : ℝ)))).toNat = m + 1 := by
          rw [hs_eq, Int.floor_natCast]
          have : (((m + 1 : ℕ) : ℤ)).toNat = m + 1 := rfl
          rw [this]
          omega
        unfold polyCycleLoop
        rw [dite_eq_right hM_ne]
        dsimp only
        rw [hPairVec]
        have hα_eq : (cyc.length : ℝ) * ((((m + 1 : ℕ) : ℝ) / (M : ℝ)) -
            (Int.floor (((m + 1 : ℕ) : ℝ) / (M : ℝ)) : ℝ)) -
            ((min (cyc.length - 1) (Int.floor ((cyc.length : ℝ) * ((((m + 1 : ℕ) : ℝ) / (M : ℝ)) -
              (Int.floor (((m + 1 : ℕ) : ℝ) / (M : ℝ)) : ℝ)))).toNat : ℕ) : ℝ) = 0 := by
          change (M : ℝ) * ((((m + 1 : ℕ) : ℝ) / (M : ℝ)) -
              (Int.floor (((m + 1 : ℕ) : ℝ) / (M : ℝ)) : ℝ)) -
              ((min (M - 1) (Int.floor ((M : ℝ) * ((((m + 1 : ℕ) : ℝ) / (M : ℝ)) -
                (Int.floor (((m + 1 : ℕ) : ℝ) / (M : ℝ)) : ℝ)))).toNat : ℕ) : ℝ) = 0
          rw [hk_eq, hs_eq]
          ring
        have hv0 : cyc[min (cyc.length - 1)
            (Int.floor ((cyc.length : ℝ) * ((((m + 1 : ℕ) : ℝ) / (M : ℝ)) -
              (Int.floor (((m + 1 : ℕ) : ℝ) / (M : ℝ)) : ℝ)))).toNat]'(by omega) =
            cyc[(m + 1) % M]'(Nat.mod_lt _ hM_pos_nat) :=
          hGetCongr _ _ (hk_eq.trans (Nat.mod_eq_of_lt hm1_lt).symm)
        rw [hv0, hα_eq, mul_div_cancel₀ _ hM_r_ne]
        have hsub1 : ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 0 := sub_self _
        have hsub2 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
        rw [hsub1, hsub2]
        simp
      · have hm1_eq : m + 1 = M := by omega
        have hu_eq_1 : ((m + 1 : ℕ) : ℝ) / (M : ℝ) = 1 := by
          rw [hm1_eq, div_self hM_r_ne]
        rw [hu_eq_1]
        unfold polyCycleLoop
        rw [dite_eq_right hM_ne]
        dsimp only
        rw [hPairVec]
        have hfl1 : Int.floor (1 : ℝ) = 1 := by
          exact_mod_cast Int.floor_intCast (1 : ℤ)
        have hs0 : (cyc.length : ℝ) * ((1 : ℝ) - (Int.floor (1 : ℝ) : ℝ)) = 0 := by
          rw [hfl1]; norm_num
        have hk0_eq : min (cyc.length - 1)
            (Int.floor ((cyc.length : ℝ) * ((1 : ℝ) - (Int.floor (1 : ℝ) : ℝ)))).toNat = 0 := by
          rw [hs0]; simp
        have hv0 : cyc[min (cyc.length - 1)
            (Int.floor ((cyc.length : ℝ) * ((1 : ℝ) - (Int.floor (1 : ℝ) : ℝ)))).toNat]'(by omega) =
            cyc[(m + 1) % M]'(Nat.mod_lt _ hM_pos_nat) := by
          refine hGetCongr _ _ (hk0_eq.trans ?_)
          rw [hm1_eq, Nat.mod_self]
        rw [hv0]
        have hα0 : (cyc.length : ℝ) * ((1 : ℝ) - (Int.floor (1 : ℝ) : ℝ)) -
            ((min (cyc.length - 1)
              (Int.floor ((cyc.length : ℝ) * ((1 : ℝ) - (Int.floor (1 : ℝ) : ℝ)))).toNat : ℕ) : ℝ) = 0 := by
          rw [hk0_eq, hs0]; simp
        rw [hα0]
        have h_rhs1 : ((m + 1 : ℕ) : ℝ) - (M : ℝ) * 1 = 0 := by
          rw [hm1_eq]; ring
        have h_rhs2 : (M : ℝ) * 1 - (m : ℝ) = 1 := by
          have : (M : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm1_eq.symm
          rw [this]; push_cast; ring
        rw [h_rhs1, h_rhs2]
        simp

  have hCycleCoord : ∀ (m : Fin M) (u : ℝ),
      u ∈ Set.Icc ((m.val : ℝ) / (M : ℝ)) (((m.val + 1 : ℕ) : ℝ) / (M : ℝ)) →
      polyCycleLoop cyc u (cyc[(m.val + 1) % M]'(Nat.mod_lt _ hM_pos_nat)) =
        (M : ℝ) * u - (m.val : ℝ) := by
    intro m u hu
    rw [hCycleSeg m.val m.isLt u hu]
    have h_idx_ne : (m.val + 1) % M ≠ m.val := by
      by_cases hlt : m.val + 1 < M
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hm_eq : m.val + 1 = M := by omega
        rw [hm_eq, Nat.mod_self]; omega
    have hv_ne : cyc[(m.val + 1) % M]'(Nat.mod_lt _ hM_pos_nat) ≠ cyc[m.val]'m.isLt := by
      intro hEq
      exact h_idx_ne ((List.Nodup.getElem_inj_iff hNodup).mp hEq)
    simp [Pi.single_eq_of_ne hv_ne, Pi.single_eq_same]

  have hCycleSubwalk : ∀ (k_start n : ℕ) (b_fwd : Bool),
      1 ≤ n → k_start + n ≤ M → ∀ (hcyc_pos : 0 < cyc.length), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      polyCycleLoop cyc (((k_start : ℝ) + (if b_fwd then s else 1 - s) * (n : ℝ)) / (M : ℝ)) =
        fc1cInterpChain
          (List.ofFn (fun r : Fin (n + 1) =>
            (Pi.single
              (cyc[(if b_fwd then k_start + r.val else k_start + (n - r.val)) % cyc.length]'
                (Nat.mod_lt _ hcyc_pos))
              (1 : ℝ) : Fin N → ℝ)))
          s := by
    intro k_start n b_fwd hn1 hk_le hcyc_pos s ⟨hs0, hs1⟩
    let V_fn : Fin (n + 1) → (Fin N → ℝ) := fun r =>
      Pi.single
        (cyc[(if b_fwd then k_start + r.val else k_start + (n - r.val)) % cyc.length]'
          (Nat.mod_lt _ hcyc_pos))
        (1 : ℝ)
    let V_list : List (Fin N → ℝ) := List.ofFn V_fn
    have hV_len : V_list.length = n + 1 := List.length_ofFn
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hns_lo : 0 ≤ (n : ℝ) * s := mul_nonneg hn_nonneg hs0
    have hns_hi : (n : ℝ) * s ≤ (n : ℝ) := by
      calc (n : ℝ) * s ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hs1 hn_nonneg
        _ = (n : ℝ) := mul_one _
    have hclamp : max (0 : ℝ) (min ((V_list.length - 1 : ℕ) : ℝ) (((V_list.length - 1 : ℕ) : ℝ) * s)) =
        (n : ℝ) * s := by
      rw [hV_len, Nat.add_sub_cancel, min_eq_right hns_hi, max_eq_right hns_lo]
    let k₀ : ℕ := min (n - 1) (Int.floor ((n : ℝ) * s)).toNat
    have hk₀_lt : k₀ < n := by omega
    let β : ℝ := (n : ℝ) * s - (k₀ : ℝ)
    have hβ_bounds : 0 ≤ β ∧ β ≤ 1 := by
      rcases lt_or_eq_of_le hs1 with hs_lt | rfl
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hns_lt : (n : ℝ) * s < (n : ℝ) := by
          calc (n : ℝ) * s < (n : ℝ) * 1 := mul_lt_mul_of_pos_left hs_lt hn_pos
            _ = (n : ℝ) := mul_one _
        have hfl_nonneg : 0 ≤ Int.floor ((n : ℝ) * s) := Int.floor_nonneg.mpr hns_lo
        have hfl_lt : Int.floor ((n : ℝ) * s) < (n : ℤ) := by
          by_contra hge
          have hge' : (n : ℤ) ≤ Int.floor ((n : ℝ) * s) := not_lt.mp hge
          have h1 : (n : ℝ) ≤ (Int.floor ((n : ℝ) * s) : ℝ) := by exact_mod_cast hge'
          have h2 : (Int.floor ((n : ℝ) * s) : ℝ) ≤ (n : ℝ) * s := Int.floor_le _
          linarith
        have htoNat_lt : (Int.floor ((n : ℝ) * s)).toNat < n := by omega
        have hk₀_eq : k₀ = (Int.floor ((n : ℝ) * s)).toNat := min_eq_right (by omega)
        have hk₀_cast : (k₀ : ℝ) = (Int.floor ((n : ℝ) * s) : ℝ) := by
          rw [hk₀_eq]
          exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
        refine ⟨?_, ?_⟩
        · dsimp [β]; rw [hk₀_cast]; linarith [Int.floor_le ((n : ℝ) * s)]
        · dsimp [β]; rw [hk₀_cast]; linarith [Int.lt_floor_add_one ((n : ℝ) * s)]
      · have hfl_n : Int.floor ((n : ℝ) * 1) = (n : ℤ) := by
          rw [mul_one]; exact Int.floor_natCast n
        have hk₀_eq : k₀ = n - 1 := by
          dsimp [k₀]
          rw [hfl_n]
          have : ((n : ℤ)).toNat = n := rfl
          rw [this]
          omega
        have hβ_eq : β = 1 := by
          dsimp [β]
          rw [mul_one, hk₀_eq]
          have : (n : ℝ) = ((n - 1 + 1 : ℕ) : ℝ) := by congr 1; omega
          nth_rw 1 [this]
          push_cast; ring
        rw [hβ_eq]
        exact ⟨by norm_num, by norm_num⟩
    have hInterp_eq : fc1cInterpChain V_list s =
        (1 - β) • V_fn ⟨k₀, by omega⟩ + β • V_fn ⟨k₀ + 1, by omega⟩ := by
      unfold fc1cInterpChain
      rw [dite_eq_right (by rw [hV_len]; omega)]
      dsimp only
      have hk_eq : min (V_list.length - 1 - 1)
          (Int.floor (max 0 (min ((V_list.length - 1 : ℕ) : ℝ)
            (((V_list.length - 1 : ℕ) : ℝ) * s)))).toNat = k₀ := by
        rw [hclamp, hV_len, Nat.add_sub_cancel]
      have hget0 : V_list[min (V_list.length - 1 - 1)
          (Int.floor (max 0 (min ((V_list.length - 1 : ℕ) : ℝ)
            (((V_list.length - 1 : ℕ) : ℝ) * s)))).toNat]'(by omega) =
          V_fn ⟨k₀, by omega⟩ := by
        have h1 := List.getElem_ofFn (f := V_fn) (i := min (V_list.length - 1 - 1)
          (Int.floor (max 0 (min ((V_list.length - 1 : ℕ) : ℝ)
            (((V_list.length - 1 : ℕ) : ℝ) * s)))).toNat) (by rw [List.length_ofFn]; omega)
        exact h1.trans (congrArg V_fn (Fin.ext hk_eq))
      have hget1 : V_list[min (V_list.length - 1 - 1)
          (Int.floor (max 0 (min ((V_list.length - 1 : ℕ) : ℝ)
            (((V_list.length - 1 : ℕ) : ℝ) * s)))).toNat + 1]'(by omega) =
          V_fn ⟨k₀ + 1, by omega⟩ := by
        have h1 := List.getElem_ofFn (f := V_fn) (i := min (V_list.length - 1 - 1)
          (Int.floor (max 0 (min ((V_list.length - 1 : ℕ) : ℝ)
            (((V_list.length - 1 : ℕ) : ℝ) * s)))).toNat + 1) (by rw [List.length_ofFn]; omega)
        exact h1.trans (congrArg V_fn (Fin.ext (congrArg (· + 1) hk_eq)))
      rw [hget0, hget1]
      have hα_eq : max 0 (min ((V_list.length - 1 : ℕ) : ℝ) (((V_list.length - 1 : ℕ) : ℝ) * s)) -
          ((min (V_list.length - 1 - 1)
            (Int.floor (max 0 (min ((V_list.length - 1 : ℕ) : ℝ)
              (((V_list.length - 1 : ℕ) : ℝ) * s)))).toNat : ℕ) : ℝ) = β := by
        rw [hk_eq, hclamp]
      rw [hα_eq]
    change polyCycleLoop cyc _ = fc1cInterpChain V_list s
    rw [hInterp_eq]
    have hs_n : s * (n : ℝ) = (k₀ : ℝ) + β := by dsimp [β]; ring
    cases b_fwd
    · 
      simp only [Bool.false_eq_true, ↓reduceIte]
      let m : ℕ := k_start + (n - 1 - k₀)
      have hm_lt : m < M := by omega
      have h1s_n : (1 - s) * (n : ℝ) = ((n - 1 - k₀ : ℕ) : ℝ) + (1 - β) := by
        have h_nat : (n - 1 - k₀) + k₀ + 1 = n := by omega
        have h_real : ((n - 1 - k₀ : ℕ) : ℝ) + (k₀ : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h_nat
        calc (1 - s) * (n : ℝ) = (n : ℝ) - s * (n : ℝ) := by ring
          _ = (((n - 1 - k₀ : ℕ) : ℝ) + (k₀ : ℝ) + 1) - ((k₀ : ℝ) + β) := by rw [hs_n, ← h_real]
          _ = ((n - 1 - k₀ : ℕ) : ℝ) + (1 - β) := by ring
      let u_arc : ℝ := ((k_start : ℝ) + (1 - s) * (n : ℝ)) / (M : ℝ)
      have hu_eq : u_arc = ((m : ℝ) + (1 - β)) / (M : ℝ) := by
        dsimp [u_arc, m]
        rw [h1s_n]
        push_cast; ring
      have hu_mem : u_arc ∈ Set.Icc ((m : ℝ) / (M : ℝ)) (((m + 1 : ℕ) : ℝ) / (M : ℝ)) := by
        rw [hu_eq]
        refine ⟨div_le_div_of_nonneg_right (by linarith [hβ_bounds.2]) (le_of_lt hM_pos),
                div_le_div_of_nonneg_right ?_ (le_of_lt hM_pos)⟩
        push_cast; linarith [hβ_bounds.1]
      change polyCycleLoop cyc u_arc = _
      rw [hCycleSeg m hm_lt u_arc hu_mem]
      have hMu : (M : ℝ) * u_arc = (m : ℝ) + (1 - β) := by
        rw [hu_eq, mul_div_cancel₀ _ hM_r_ne]
      have hc0 : ((m + 1 : ℕ) : ℝ) - (M : ℝ) * u_arc = β := by
        rw [hMu]; push_cast; ring
      have hc1 : (M : ℝ) * u_arc - (m : ℝ) = 1 - β := by
        rw [hMu]; ring
      rw [hc0, hc1, add_comm]
      have hv_k0 : V_fn ⟨k₀, by omega⟩ =
          Pi.single (cyc[(m + 1) % M]'(Nat.mod_lt _ hM_pos_nat)) (1 : ℝ) := by
        dsimp [V_fn]
        congr 1
        refine hGetCongr _ _ ?_
        congr 1
        dsimp [m]; omega
      have hv_k1 : V_fn ⟨k₀ + 1, by omega⟩ = Pi.single (cyc[m]'hm_lt) (1 : ℝ) := by
        dsimp [V_fn]
        congr 1
        refine hGetCongr _ _ ?_
        have h_idx : k_start + (n - (k₀ + 1)) = m := by dsimp [m]; omega
        rw [h_idx]
        exact Nat.mod_eq_of_lt hm_lt
      rw [hv_k0, hv_k1]
    · 
      simp only [↓reduceIte]
      let m : ℕ := k_start + k₀
      have hm_lt : m < M := by omega
      let u_arc : ℝ := ((k_start : ℝ) + s * (n : ℝ)) / (M : ℝ)
      have hu_eq : u_arc = ((m : ℝ) + β) / (M : ℝ) := by
        dsimp [u_arc, m]
        rw [hs_n]
        push_cast; ring
      have hu_mem : u_arc ∈ Set.Icc ((m : ℝ) / (M : ℝ)) (((m + 1 : ℕ) : ℝ) / (M : ℝ)) := by
        rw [hu_eq]
        refine ⟨div_le_div_of_nonneg_right (by linarith [hβ_bounds.1]) (le_of_lt hM_pos),
                div_le_div_of_nonneg_right ?_ (le_of_lt hM_pos)⟩
        push_cast; linarith [hβ_bounds.2]
      change polyCycleLoop cyc u_arc = _
      rw [hCycleSeg m hm_lt u_arc hu_mem]
      have hMu : (M : ℝ) * u_arc = (m : ℝ) + β := by
        rw [hu_eq, mul_div_cancel₀ _ hM_r_ne]
      have hc0 : ((m + 1 : ℕ) : ℝ) - (M : ℝ) * u_arc = 1 - β := by
        rw [hMu]; push_cast; ring
      have hc1 : (M : ℝ) * u_arc - (m : ℝ) = β := by
        rw [hMu]; ring
      rw [hc0, hc1]
      have hv_k0 : V_fn ⟨k₀, by omega⟩ = Pi.single (cyc[m]'hm_lt) (1 : ℝ) := by
        dsimp [V_fn]
        congr 1
        refine hGetCongr _ _ ?_
        exact Nat.mod_eq_of_lt hm_lt
      have hv_k1 : V_fn ⟨k₀ + 1, by omega⟩ =
          Pi.single (cyc[(m + 1) % M]'(Nat.mod_lt _ hM_pos_nat)) (1 : ℝ) :=
        congrArg (fun v => Pi.single v (1 : ℝ))
          (hGetCongr _ _ (congrArg (· % M) (by dsimp [m]; omega)))
      rw [hv_k0, hv_k1]

  
  
  
  have hInjθ : Set.InjOn θ (Set.Icc (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ hEqθ
    have hEqΦ : Φ (sqPerimParam 1 (8 * t₁)) = Φ (sqPerimParam 1 (8 * t₂)) := by
      rw [hPerimEq t₁ ht₁, hPerimEq t₂ ht₂, hEqθ]
    have hEqSq : sqPerimParam 1 (8 * t₁) = sqPerimParam 1 (8 * t₂) :=
      hInjΦ (hPerimSq t₁ ht₁).1 (hPerimSq t₂ ht₂).1 hEqΦ
    rcases hPerimInj t₁ ht₁ t₂ ht₂ hEqSq with hEq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hEq
    · exfalso; rw [hθ0, hθ1] at hEqθ; norm_num at hEqθ
    · exfalso; rw [hθ0, hθ1] at hEqθ; norm_num at hEqθ

  have hStrictθ : StrictMonoOn θ (Set.Icc (0 : ℝ) 1) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc (by norm_num) (by rw [hθ0, hθ1]; norm_num) hContθ hInjθ

  have hSurjθ : Set.Icc (0 : ℝ) 1 ⊆ θ '' Set.Icc (0 : ℝ) 1 := by
    have hIVT := intermediate_value_Icc (a := (0 : ℝ)) (b := 1) (by norm_num) hContθ
    rwa [hθ0, hθ1] at hIVT

  let θ_inv : ℝ → ℝ := fun u =>
    if hu : ∃ t ∈ Set.Icc (0 : ℝ) 1, θ t = u then Classical.choose hu else u

  have hθ_right : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      θ_inv u ∈ Set.Icc (0 : ℝ) 1 ∧ θ (θ_inv u) = u := by
    intro u hu
    rcases hSurjθ hu with ⟨t, ht, htu⟩
    have hex : ∃ t ∈ Set.Icc (0 : ℝ) 1, θ t = u := ⟨t, ht, htu⟩
    dsimp [θ_inv]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex

  have hθ_left : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ_inv (θ t) = t := by
    intro t ht
    obtain ⟨ht_inv, h_eq⟩ := hθ_right (θ t) (hθMaps t ht)
    exact hInjθ ht_inv ht h_eq

  have hMono_inv : StrictMonoOn θ_inv (Set.Icc (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    by_contra hge
    have hge' : θ_inv u₂ ≤ θ_inv u₁ := not_lt.mp hge
    have hle := hStrictθ.monotoneOn (hθ_right u₂ hu₂).1 (hθ_right u₁ hu₁).1 hge'
    rw [(hθ_right u₂ hu₂).2, (hθ_right u₁ hu₁).2] at hle
    linarith

  
  
  
  have hSortIcc : ∀ (S : Finset ℝ),
      (0 : ℝ) ∈ S → (1 : ℝ) ∈ S → (∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1) →
      let l := S.sort (· ≤ ·)
      2 ≤ l.length ∧
      (∀ h0 : 0 < l.length, l[0]'h0 = 0) ∧
      (∀ hL : l.length - 1 < l.length, l[l.length - 1]'hL = 1) ∧
      (∀ (a b : ℕ) (ha : a < l.length) (hb : b < l.length), a < b → l[a]'ha < l[b]'hb) ∧
      (∀ (i : ℕ) (hi : i + 1 < l.length) (c : ℝ), c ∈ S →
        ¬ (l[i]'(Nat.lt_of_succ_lt hi) < c ∧ c < l[i + 1]'hi)) ∧
      (∀ (i : ℕ) (hi : i + 1 < l.length) (a b : ℝ), a ∈ S → b ∈ S →
        (l[i]'(Nat.lt_of_succ_lt hi) + l[i + 1]'hi) / 2 ∈ Set.Icc a b →
        Set.Icc (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi) ⊆ Set.Icc a b) := by
    intro S h0S h1S hSub
    let l := S.sort (· ≤ ·)
    have hlen_card : l.length = S.card := Finset.length_sort (· ≤ ·)
    have hcard2 : 2 ≤ l.length := by
      rw [hlen_card]
      exact Finset.one_lt_card.mpr ⟨0, h0S, 1, h1S, by norm_num⟩
    have hpw_le : List.Pairwise (· ≤ ·) l := Finset.pairwise_sort S (· ≤ ·)
    have hnodup : l.Nodup := Finset.sort_nodup S (· ≤ ·)
    have hlt_idx : ∀ (a b : ℕ) (ha : a < l.length) (hb : b < l.length), a < b → l[a]'ha < l[b]'hb := by
      intro a b ha hb hab
      have hle : l[a]'ha ≤ l[b]'hb := List.pairwise_iff_getElem.mp hpw_le a b ha hb hab
      have hne : l[a]'ha ≠ l[b]'hb := by
        intro hEq
        exact (ne_of_lt hab) ((List.Nodup.getElem_inj_iff hnodup).mp hEq)
      exact lt_of_le_of_ne hle hne
    have h0_eq : ∀ h0 : 0 < l.length, l[0]'h0 = 0 := by
      intro h0
      have h0_mem_l : (0 : ℝ) ∈ l := (Finset.mem_sort (· ≤ ·)).mpr h0S
      rcases List.mem_iff_getElem.mp h0_mem_l with ⟨r, hr, hlr⟩
      have hl0_in : l[0]'h0 ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0)
      have hl0_ge : (0 : ℝ) ≤ l[0]'h0 := (hSub _ hl0_in).1
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · exact hlr
      · exfalso
        have := hlt_idx 0 r h0 hr hr_pos
        linarith
    have hL_eq : ∀ hL : l.length - 1 < l.length, l[l.length - 1]'hL = 1 := by
      intro hL
      have h1_mem_l : (1 : ℝ) ∈ l := (Finset.mem_sort (· ≤ ·)).mpr h1S
      rcases List.mem_iff_getElem.mp h1_mem_l with ⟨r, hr, hlr⟩
      have hlL_in : l[l.length - 1]'hL ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hL)
      have hlL_le : l[l.length - 1]'hL ≤ 1 := (hSub _ hlL_in).2
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hr) with hr_lt | rfl
      · exfalso
        have := hlt_idx r (l.length - 1) hr hL hr_lt
        linarith
      · exact hlr
    have hno_gap : ∀ (i : ℕ) (hi : i + 1 < l.length) (c : ℝ), c ∈ S →
        ¬ (l[i]'(Nat.lt_of_succ_lt hi) < c ∧ c < l[i + 1]'hi) := by
      intro i hi c hcS ⟨hc1, hc2⟩
      have hc_l : c ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hcS
      rcases List.mem_iff_getElem.mp hc_l with ⟨r, hr, hcr⟩
      by_cases hri : r ≤ i
      · rcases lt_or_eq_of_le hri with hlt | rfl
        · have := hlt_idx r i hr (Nat.lt_of_succ_lt hi) hlt
          linarith
        · linarith
      · have hir : i + 1 ≤ r := by omega
        rcases lt_or_eq_of_le hir with hlt | rfl
        · have := hlt_idx (i + 1) r hi hr hlt
          linarith
        · linarith
    have htrap : ∀ (i : ℕ) (hi : i + 1 < l.length) (a b : ℝ), a ∈ S → b ∈ S →
        (l[i]'(Nat.lt_of_succ_lt hi) + l[i + 1]'hi) / 2 ∈ Set.Icc a b →
        Set.Icc (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi) ⊆ Set.Icc a b := by
      intro i hi a b haS hbS ⟨hm_lo, hm_hi⟩
      have hli_lt : l[i]'(Nat.lt_of_succ_lt hi) < l[i + 1]'hi :=
        hlt_idx i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
      have ha_le : a ≤ l[i]'(Nat.lt_of_succ_lt hi) := by
        by_contra hlt
        exact hno_gap i hi a haS ⟨not_le.mp hlt, by linarith⟩
      have hb_ge : l[i + 1]'hi ≤ b := by
        by_contra hlt
        exact hno_gap i hi b hbS ⟨by linarith, not_le.mp hlt⟩
      intro x ⟨hx_lo, hx_hi⟩
      exact ⟨le_trans ha_le hx_lo, le_trans hx_hi hb_ge⟩
    exact ⟨hcard2, h0_eq, hL_eq, hlt_idx, hno_gap, htrap⟩

  have hCoverList : ∀ (l : List ℝ),
      2 ≤ l.length →
      (∀ h0 : 0 < l.length, l[0]'h0 = 0) →
      (∀ hL : l.length - 1 < l.length, l[l.length - 1]'hL = 1) →
      (∀ (i : ℕ) (hi : i + 1 < l.length), l[i]'(Nat.lt_of_succ_lt hi) < l[i + 1]'hi) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ∃ (i : ℕ) (hi : i + 1 < l.length),
          x ∈ Set.Icc (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi) := by
    intro l hlen2 hl0 hlL hmono
    have h_ind : ∀ (k : ℕ), 1 ≤ k → ∀ (hk : k < l.length),
        ∀ x ∈ Set.Icc (l[0]'(by omega)) (l[k]'hk),
          ∃ (i : ℕ) (hi : i + 1 < l.length),
            x ∈ Set.Icc (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi) := by
      intro k
      induction k with
      | zero => intro h1; omega
      | succ m ih =>
        intro _ hm1 x ⟨hx0, hxm1⟩
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · exact ⟨0, hm1, hx0, hxm1⟩
        · by_cases hxm : x ≤ l[m]'(Nat.lt_of_succ_lt hm1)
          · exact ih hm_pos (Nat.lt_of_succ_lt hm1) x ⟨hx0, hxm⟩
          · exact ⟨m, hm1, le_of_not_ge hxm, hxm1⟩
    intro x hx
    have hx' : x ∈ Set.Icc (l[0]'(by omega)) (l[l.length - 1]'(by omega)) := by
      rwa [hl0 (by omega), hlL (by omega)]
    exact h_ind (l.length - 1) (by omega) (by omega) x hx'

  let J_set : Fin 4 → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Set ℝ := fun q T =>
    Set.Icc ((q.val : ℝ) / 4) (((q.val + 1 : ℕ) : ℝ) / 4) ∩
      (L_quarter q) ⁻¹' (triHull2D T)

  have hJ_Icc : ∀ (q : Fin 4) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (J_set q T).Nonempty →
      sInf (J_set q T) ∈ J_set q T ∧
      sSup (J_set q T) ∈ J_set q T ∧
      J_set q T = Set.Icc (sInf (J_set q T)) (sSup (J_set q T)) := by
    intro q T hne
    have hFin : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)).Finite := Set.toFinite _
    have hCompTri : IsCompact (triHull2D T) := hFin.isCompact_convexHull ℝ
    have hContLq : Continuous (L_quarter q) := AffineMap.continuous_of_finiteDimensional _
    have hClosedPre : IsClosed ((L_quarter q) ⁻¹' (triHull2D T)) :=
      hCompTri.isClosed.preimage hContLq
    have hCompJ : IsCompact (J_set q T) := isCompact_Icc.inter_right hClosedPre
    have hConvJ : Convex ℝ (J_set q T) :=
      (convex_Icc _ _).inter ((convex_convexHull ℝ _).affine_preimage (L_quarter q))
    have hInf_mem : sInf (J_set q T) ∈ J_set q T := hCompJ.sInf_mem hne
    have hSup_mem : sSup (J_set q T) ∈ J_set q T := hCompJ.sSup_mem hne
    have hLeast := hCompJ.isLeast_sInf hne
    have hGreatest := hCompJ.isGreatest_sSup hne
    refine ⟨hInf_mem, hSup_mem, Set.Subset.antisymm ?_ ?_⟩
    · intro t ht
      exact ⟨hLeast.2 ht, hGreatest.2 ht⟩
    · exact hConvJ.ordConnected.out hInf_mem hSup_mem

  let S₁ : Finset ℝ := {(0 : ℝ), 1 / 4, 1 / 2, 3 / 4, 1}
  let S₂ : Finset ℝ :=
    Finset.biUnion Finset.univ (fun q : Fin 4 =>
      sqTris.toFinset.biUnion (fun T =>
        if (J_set q T).Nonempty then {sInf (J_set q T), sSup (J_set q T)} else ∅))
  let S₃ : Finset ℝ :=
    (Finset.range (M + 1)).image (fun m : ℕ => θ_inv ((m : ℝ) / (M : ℝ)))
  let S_cuts : Finset ℝ := S₁ ∪ S₂ ∪ S₃

  have h0_Scuts : (0 : ℝ) ∈ S_cuts := by simp [S_cuts, S₁]
  have h1_Scuts : (1 : ℝ) ∈ S_cuts := by simp [S_cuts, S₁]
  have hSub_Scuts : ∀ x ∈ S_cuts, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [S_cuts, Finset.mem_union] at hx
    rcases hx with (hx1 | hx2) | hx3
    · simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    · simp only [S₂, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx2
      rcases hx2 with ⟨q, T, _, hx_ite⟩
      split_ifs at hx_ite with hne
      · obtain ⟨hInf, hSup, _⟩ := hJ_Icc q T hne
        have hIq_sub : Set.Icc ((q.val : ℝ) / 4) (((q.val + 1 : ℕ) : ℝ) / 4) ⊆ Set.Icc (0 : ℝ) 1 := by
          intro t ⟨ht_lo, ht_hi⟩
          have h0 : (0 : ℝ) ≤ (q.val : ℝ) / 4 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
          have h1 : ((q.val + 1 : ℕ) : ℝ) / 4 ≤ 1 := by
            have hq4 : q.val + 1 ≤ 4 := by omega
            have : ((q.val + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hq4
            linarith
          exact ⟨le_trans h0 ht_lo, le_trans ht_hi h1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_ite
        rcases hx_ite with rfl | rfl
        · exact hIq_sub hInf.1
        · exact hIq_sub hSup.1
      · simp at hx_ite
    · simp only [S₃, Finset.mem_image, Finset.mem_range] at hx3
      rcases hx3 with ⟨m, hm, rfl⟩
      have hm_mem : (m : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos),
         (div_le_one hM_pos).mpr (by exact_mod_cast (show m ≤ M by omega))⟩
      exact (hθ_right _ hm_mem).1

  let ξ : List ℝ := S_cuts.sort (· ≤ ·)
  obtain ⟨hξ_len2, hξ_0, hξ_L, hξ_lt, hξ_nogap, hξ_trap⟩ :=
    hSortIcc S_cuts h0_Scuts h1_Scuts hSub_Scuts

  have hAffineLinear1D : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (f : ℝ →ᵃ[ℝ] E) (t : ℝ),
      f t = f 0 + t • f.linear 1 := by
    intro E _ _ f t
    have ht_eq : t = t • (1 : ℝ) +ᵥ (0 : ℝ) := by simp [vadd_eq_add]
    calc f t = f (t • (1 : ℝ) +ᵥ (0 : ℝ)) := congrArg f ht_eq
      _ = f.linear (t • (1 : ℝ)) +ᵥ f 0 := AffineMap.map_vadd f 0 (t • (1 : ℝ))
      _ = f 0 + t • f.linear 1 := by rw [LinearMap.map_smul, vadd_eq_add, add_comm]

  have hPieceInv : ∀ (i : ℕ) (hi : i + 1 < ξ.length),
      ∃ P_i Q_i : ℝ × ℝ,
        ∀ u ∈ Set.Icc (θ (ξ[i]'(Nat.lt_of_succ_lt hi))) (θ (ξ[i + 1]'hi)),
          sqPerimParam 1 (8 * θ_inv u) = P_i + u • Q_i := by
    intro i hi
    let a_i : ℝ := ξ[i]'(Nat.lt_of_succ_lt hi)
    let b_i : ℝ := ξ[i + 1]'hi
    have hai_S : a_i ∈ S_cuts := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (Nat.lt_of_succ_lt hi))
    have hbi_S : b_i ∈ S_cuts := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hai_Icc : a_i ∈ Set.Icc (0 : ℝ) 1 := hSub_Scuts a_i hai_S
    have hbi_Icc : b_i ∈ Set.Icc (0 : ℝ) 1 := hSub_Scuts b_i hbi_S
    have hab_lt : a_i < b_i := hξ_lt i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
    let t_mid : ℝ := (a_i + b_i) / 2
    have ht_mid_Icc : t_mid ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp [t_mid]; linarith [hai_Icc.1], by dsimp [t_mid]; linarith [hbi_Icc.2]⟩
    
    have hq_ex : ∃ q : Fin 4,
        t_mid ∈ Set.Icc ((q.val : ℝ) / 4) (((q.val + 1 : ℕ) : ℝ) / 4) := by
      by_cases h1 : t_mid ≤ 1 / 4
      · refine ⟨⟨0, by decide⟩, ?_⟩
        dsimp only [Set.mem_Icc]
        exact ⟨by push_cast; linarith [ht_mid_Icc.1], by push_cast; linarith⟩
      · by_cases h2 : t_mid ≤ 1 / 2
        · refine ⟨⟨1, by decide⟩, ?_⟩
          dsimp only [Set.mem_Icc]
          exact ⟨by push_cast; linarith, by push_cast; linarith⟩
        · by_cases h3 : t_mid ≤ 3 / 4
          · refine ⟨⟨2, by decide⟩, ?_⟩
            dsimp only [Set.mem_Icc]
            exact ⟨by push_cast; linarith, by push_cast; linarith⟩
          · refine ⟨⟨3, by decide⟩, ?_⟩
            dsimp only [Set.mem_Icc]
            exact ⟨by push_cast; linarith, by push_cast; linarith [ht_mid_Icc.2]⟩
    rcases hq_ex with ⟨q, hq_mid⟩
    have hq_lo_S : (q.val : ℝ) / 4 ∈ S_cuts := by
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      fin_cases q <;> (simp [S₁]; try norm_num)
    have hq_hi_S : ((q.val + 1 : ℕ) : ℝ) / 4 ∈ S_cuts := by
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      fin_cases q <;> (simp [S₁]; try norm_num)
    have hSub_Iq : Set.Icc a_i b_i ⊆ Set.Icc ((q.val : ℝ) / 4) (((q.val + 1 : ℕ) : ℝ) / 4) :=
      hξ_trap i hi _ _ hq_lo_S hq_hi_S hq_mid
    
    have hmid_sq : L_quarter q t_mid ∈ closedSquare2 1 := by
      rw [← hPerimQuarters q t_mid hq_mid]
      exact (hPerimSq t_mid ht_mid_Icc).1
    rw [hSqTri.2.2] at hmid_sq
    rcases hmid_sq with ⟨T, hT_mem, hmid_T⟩
    have hmid_J : t_mid ∈ J_set q T := ⟨hq_mid, hmid_T⟩
    have hne_J : (J_set q T).Nonempty := ⟨t_mid, hmid_J⟩
    obtain ⟨_, _, hJ_eq⟩ := hJ_Icc q T hne_J
    have hInf_S : sInf (J_set q T) ∈ S_cuts := by
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
        Finset.mem_biUnion.mpr ⟨T, List.mem_toFinset.mpr hT_mem, by simp [hne_J]⟩⟩
    have hSup_S : sSup (J_set q T) ∈ S_cuts := by
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
        Finset.mem_biUnion.mpr ⟨T, List.mem_toFinset.mpr hT_mem, by simp [hne_J]⟩⟩
    have hmid_InfSup : t_mid ∈ Set.Icc (sInf (J_set q T)) (sSup (J_set q T)) := by
      rwa [← hJ_eq]
    have hSub_J : Set.Icc a_i b_i ⊆ J_set q T := by
      rw [hJ_eq]
      exact hξ_trap i hi _ _ hInf_S hSup_S hmid_InfSup
    obtain ⟨A_T, hEq_AT⟩ := (hTriAff T hT_mem).1
    
    let u_mid : ℝ := θ t_mid
    have hu_mid_Icc : u_mid ∈ Set.Icc (0 : ℝ) 1 := hθMaps t_mid ht_mid_Icc
    let m_nat : ℕ := min (M - 1) (Int.floor ((M : ℝ) * u_mid)).toNat
    let m : Fin M := ⟨m_nat, by omega⟩
    have hu_mid_edge : u_mid ∈ Set.Icc ((m.val : ℝ) / (M : ℝ)) (((m.val + 1 : ℕ) : ℝ) / (M : ℝ)) := by
      rcases lt_or_eq_of_le hu_mid_Icc.2 with hu_lt1 | hu_eq1
      · have hMu_lo : 0 ≤ (M : ℝ) * u_mid := mul_nonneg (le_of_lt hM_pos) hu_mid_Icc.1
        have hMu_lt : (M : ℝ) * u_mid < (M : ℝ) := by
          calc (M : ℝ) * u_mid < (M : ℝ) * 1 := mul_lt_mul_of_pos_left hu_lt1 hM_pos
            _ = (M : ℝ) := mul_one _
        have hfl_nonneg : 0 ≤ Int.floor ((M : ℝ) * u_mid) := Int.floor_nonneg.mpr hMu_lo
        have hfl_lt : Int.floor ((M : ℝ) * u_mid) < (M : ℤ) := by
          by_contra hge
          have hge' : (M : ℤ) ≤ Int.floor ((M : ℝ) * u_mid) := not_lt.mp hge
          have h1 : (M : ℝ) ≤ (Int.floor ((M : ℝ) * u_mid) : ℝ) := by exact_mod_cast hge'
          linarith [Int.floor_le ((M : ℝ) * u_mid)]
        have hm_eq : m.val = (Int.floor ((M : ℝ) * u_mid)).toNat := min_eq_right (by omega)
        have hm_cast : (m.val : ℝ) = (Int.floor ((M : ℝ) * u_mid) : ℝ) := by
          rw [hm_eq]; exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
        refine ⟨(div_le_iff₀ hM_pos).mpr ?_, (le_div_iff₀ hM_pos).mpr ?_⟩
        · rw [hm_cast]; linarith [Int.floor_le ((M : ℝ) * u_mid)]
        · push_cast; rw [hm_cast]; linarith [Int.lt_floor_add_one ((M : ℝ) * u_mid)]
      · have hfl_M : Int.floor ((M : ℝ) * u_mid) = (M : ℤ) := by
          rw [hu_eq1, mul_one]; exact Int.floor_natCast M
        have hm_eq : m.val = M - 1 := by
          change min (M - 1) (Int.floor ((M : ℝ) * u_mid)).toNat = M - 1
          rw [hfl_M]
          have : ((M : ℤ)).toNat = M := rfl
          rw [this]; omega
        rw [hu_eq1, hm_eq]
        refine ⟨(div_le_one hM_pos).mpr (by exact_mod_cast (show M - 1 ≤ M by omega)), ?_⟩
        have : M - 1 + 1 = M := by omega
        rw [this, div_self hM_r_ne]
    let τ₀ : ℝ := θ_inv ((m.val : ℝ) / (M : ℝ))
    let τ₁ : ℝ := θ_inv (((m.val + 1 : ℕ) : ℝ) / (M : ℝ))
    have hτ₀_S : τ₀ ∈ S_cuts := by
      refine Finset.mem_union_right _ ?_
      exact Finset.mem_image.mpr ⟨m.val, Finset.mem_range.mpr (by omega), rfl⟩
    have hτ₁_S : τ₁ ∈ S_cuts := by
      refine Finset.mem_union_right _ ?_
      exact Finset.mem_image.mpr ⟨m.val + 1, Finset.mem_range.mpr (by omega), rfl⟩
    have hm_lo_Icc : (m.val : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos),
       (div_le_one hM_pos).mpr (by exact_mod_cast (show m.val ≤ M by omega))⟩
    have hm_hi_Icc : ((m.val + 1 : ℕ) : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos),
       (div_le_one hM_pos).mpr (by exact_mod_cast (show m.val + 1 ≤ M by omega))⟩
    have hmid_τ : t_mid ∈ Set.Icc τ₀ τ₁ := by
      have ht_mid_eq : θ_inv u_mid = t_mid := hθ_left t_mid ht_mid_Icc
      rw [← ht_mid_eq]
      exact ⟨hMono_inv.monotoneOn hm_lo_Icc hu_mid_Icc hu_mid_edge.1,
             hMono_inv.monotoneOn hu_mid_Icc hm_hi_Icc hu_mid_edge.2⟩
    have hSub_τ : Set.Icc a_i b_i ⊆ Set.Icc τ₀ τ₁ :=
      hξ_trap i hi _ _ hτ₀_S hτ₁_S hmid_τ
    have hθ_edge : ∀ t ∈ Set.Icc a_i b_i,
        θ t ∈ Set.Icc ((m.val : ℝ) / (M : ℝ)) (((m.val + 1 : ℕ) : ℝ) / (M : ℝ)) := by
      intro t ht
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hai_Icc.1 ht.1, le_trans ht.2 hbi_Icc.2⟩
      obtain ⟨ht_lo, ht_hi⟩ := hSub_τ ht
      obtain ⟨hτ₀_Icc, hθ_τ₀⟩ := hθ_right _ hm_lo_Icc
      obtain ⟨hτ₁_Icc, hθ_τ₁⟩ := hθ_right _ hm_hi_Icc
      refine ⟨?_, ?_⟩
      · rw [← hθ_τ₀]; exact hStrictθ.monotoneOn hτ₀_Icc ht_Icc ht_lo
      · rw [← hθ_τ₁]; exact hStrictθ.monotoneOn ht_Icc hτ₁_Icc ht_hi
    
    let G : ℝ →ᵃ[ℝ] (Fin N → ℝ) := A_T.comp (L_quarter q)
    let v₁ : Fin N := cyc[(m.val + 1) % M]'(Nat.mod_lt _ hM_pos_nat)
    let g₀ : ℝ := G 0 v₁
    let g₁ : ℝ := G.linear 1 v₁
    let c_i : ℝ := (g₀ + (m.val : ℝ)) / (M : ℝ)
    let d_i : ℝ := g₁ / (M : ℝ)
    have hθ_aff : ∀ t ∈ Set.Icc a_i b_i, θ t = c_i + d_i * t := by
      intro t ht
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hai_Icc.1 ht.1, le_trans ht.2 hbi_Icc.2⟩
      have ht_J : t ∈ J_set q T := hSub_J ht
      have h1 : Φ (sqPerimParam 1 (8 * t)) = G t := by
        rw [hPerimQuarters q t ht_J.1]
        exact hEq_AT ht_J.2
      have h2 : G t v₁ = g₀ + t * g₁ := by
        have := congrFun (hAffineLinear1D G t) v₁
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g₀, g₁] using this
      have h3 : (M : ℝ) * θ t - (m.val : ℝ) = g₀ + t * g₁ := by
        calc (M : ℝ) * θ t - (m.val : ℝ)
            = polyCycleLoop cyc (θ t) v₁ := (hCycleCoord m (θ t) (hθ_edge t ht)).symm
          _ = Φ (sqPerimParam 1 (8 * t)) v₁ := by rw [← hPerimEq t ht_Icc]
          _ = G t v₁ := by rw [h1]
          _ = g₀ + t * g₁ := h2
      dsimp [c_i, d_i]
      apply mul_left_cancel₀ hM_r_ne
      calc (M : ℝ) * θ t = (g₀ + t * g₁) + (m.val : ℝ) := by linarith
        _ = (M : ℝ) * ((g₀ + (m.val : ℝ)) / (M : ℝ) + g₁ / (M : ℝ) * t) := by
            field_simp [hM_r_ne]; ring
    have hd_pos : 0 < d_i := by
      have hlt_u : θ a_i < θ b_i := hStrictθ hai_Icc hbi_Icc hab_lt
      rw [hθ_aff a_i ⟨le_rfl, le_of_lt hab_lt⟩, hθ_aff b_i ⟨le_of_lt hab_lt, le_rfl⟩] at hlt_u
      have hd_mul : 0 < d_i * (b_i - a_i) := by linarith
      exact pos_of_mul_pos_left hd_mul (by linarith)
    have hd_ne : d_i ≠ 0 := ne_of_gt hd_pos
    let P_i : ℝ × ℝ := L_quarter q 0 + (-c_i / d_i) • (L_quarter q).linear 1
    let Q_i : ℝ × ℝ := (1 / d_i) • (L_quarter q).linear 1
    refine ⟨P_i, Q_i, fun u ⟨hu_lo, hu_hi⟩ => ?_⟩
    have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans (hθMaps a_i hai_Icc).1 hu_lo, le_trans hu_hi (hθMaps b_i hbi_Icc).2⟩
    obtain ⟨ht_Icc, hθ_t⟩ := hθ_right u hu_Icc
    have ht_ab : θ_inv u ∈ Set.Icc a_i b_i := by
      refine ⟨?_, ?_⟩
      · rw [← hθ_left a_i hai_Icc]
        exact hMono_inv.monotoneOn (hθMaps a_i hai_Icc) hu_Icc hu_lo
      · rw [← hθ_left b_i hbi_Icc]
        exact hMono_inv.monotoneOn hu_Icc (hθMaps b_i hbi_Icc) hu_hi
    have hu_aff : u = c_i + d_i * θ_inv u := hθ_t.symm.trans (hθ_aff (θ_inv u) ht_ab)
    have ht_solve : θ_inv u = (-c_i / d_i) + u * (1 / d_i) := by
      field_simp [hd_ne]
      linarith
    rw [hPerimQuarters q (θ_inv u) (hSub_Iq ht_ab), hAffineLinear1D (L_quarter q) (θ_inv u), ht_solve]
    rw [add_smul, mul_smul, ← add_assoc]

  
  
  
  let wArcOf : ℕ → ℕ → Bool → ℝ → ℝ × ℝ := fun k_start n b_fwd s =>
    sqPerimParam 1 (8 * θ_inv (((k_start : ℝ) + (if b_fwd then s else 1 - s) * (n : ℝ)) / (M : ℝ)))

  refine ⟨sqTris, Φ, wArcOf, hSqTri, hContΦ, hInjΦ, hImgΦ, hTriAff, hBdryIff, ?_⟩
  intro k_start n b_fwd hn1 hn_lt hk_le

  let u₀ : ℝ := if b_fwd then (k_start : ℝ) / (M : ℝ) else ((k_start : ℝ) + (n : ℝ)) / (M : ℝ)
  let δ : ℝ := if b_fwd then (n : ℝ) / (M : ℝ) else -(n : ℝ) / (M : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnM_pos : 0 < (n : ℝ) / (M : ℝ) := div_pos hn_pos hM_pos
  have hδ_ne : δ ≠ 0 := by
    dsimp [δ]
    split_ifs
    · linarith
    · rw [neg_div]; linarith
  have hu_arc_eq : ∀ s : ℝ,
      ((k_start : ℝ) + (if b_fwd then s else 1 - s) * (n : ℝ)) / (M : ℝ) = u₀ + δ * s := by
    intro s
    cases b_fwd <;> simp [u₀, δ] <;> ring
  have hu_arc_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, u₀ + δ * s ∈ Set.Icc (0 : ℝ) 1 := by
    intro s ⟨hs0, hs1⟩
    rw [← hu_arc_eq s]
    have hk_r : ((k_start : ℝ) + (n : ℝ)) ≤ (M : ℝ) := by exact_mod_cast hk_le
    have h_mid_lo : 0 ≤ (if b_fwd then s else 1 - s) := by cases b_fwd <;> simp <;> linarith
    have h_mid_hi : (if b_fwd then s else 1 - s) ≤ 1 := by cases b_fwd <;> simp <;> linarith
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg k_start) (mul_nonneg h_mid_lo (le_of_lt hn_pos)))
              (le_of_lt hM_pos),
            (div_le_one hM_pos).mpr ?_⟩
    have : (if b_fwd then s else 1 - s) * (n : ℝ) ≤ 1 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right h_mid_hi (le_of_lt hn_pos)
    linarith

  let υ : List ℝ := ξ.map θ
  have hυ_len : υ.length = ξ.length := List.length_map _
  have hυ_len2 : 2 ≤ υ.length := by rw [hυ_len]; exact hξ_len2
  have hυ_0 : ∀ h0 : 0 < υ.length, υ[0]'h0 = 0 := by
    intro h0
    rw [List.getElem_map, hξ_0 (by omega), hθ0]
  have hυ_L : ∀ hL : υ.length - 1 < υ.length, υ[υ.length - 1]'hL = 1 := by
    intro hL
    have h1 : υ[υ.length - 1]'hL = θ (ξ[ξ.length - 1]'(by omega)) := by
      simp [υ]
    rw [h1, hξ_L (by omega), hθ1]
  have hυ_mono : ∀ (i : ℕ) (hi : i + 1 < υ.length),
      υ[i]'(Nat.lt_of_succ_lt hi) < υ[i + 1]'hi := by
    intro i hi
    rw [List.getElem_map, List.getElem_map]
    have hi' : i + 1 < ξ.length := by rwa [← hυ_len]
    have hai_Icc : ξ[i]'(Nat.lt_of_succ_lt hi') ∈ Set.Icc (0 : ℝ) 1 :=
      hSub_Scuts _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (Nat.lt_of_succ_lt hi')))
    have hbi_Icc : ξ[i + 1]'hi' ∈ Set.Icc (0 : ℝ) 1 :=
      hSub_Scuts _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi'))
    exact hStrictθ hai_Icc hbi_Icc (hξ_lt i (i + 1) (Nat.lt_of_succ_lt hi') hi' (Nat.lt_succ_self i))

  let u_inv : ℝ → ℝ := fun u => (u - u₀) / δ
  let S_pts : Finset ℝ :=
    {(0 : ℝ), 1} ∪ ((υ.toFinset.image u_inv).filter (fun s => s ∈ Set.Icc (0 : ℝ) 1))
  have h0_Spts : (0 : ℝ) ∈ S_pts := by simp [S_pts]
  have h1_Spts : (1 : ℝ) ∈ S_pts := by simp [S_pts]
  have hSub_Spts : ∀ s ∈ S_pts, s ∈ Set.Icc (0 : ℝ) 1 := by
    intro s hs
    simp only [S_pts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter] at hs
    rcases hs with (rfl | rfl) | ⟨_, hs_mem⟩
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
    · exact hs_mem

  let pts : List ℝ := S_pts.sort (· ≤ ·)
  obtain ⟨hpts_len2, hpts_0, hpts_L, hpts_lt, hpts_nogap, _⟩ :=
    hSortIcc S_pts h0_Spts h1_Spts hSub_Spts
  have hpts_step : ∀ (j : ℕ) (hj : j + 1 < pts.length),
      pts[j]'(Nat.lt_of_succ_lt hj) < pts[j + 1]'hj :=
    fun j hj => hpts_lt j (j + 1) (Nat.lt_of_succ_lt hj) hj (Nat.lt_succ_self j)

  have hw_pa : ∀ (j : ℕ) (hj : j + 1 < pts.length),
      ∃ A_j B_j : ℝ × ℝ,
        ∀ s ∈ Set.Icc (pts[j]'(Nat.lt_of_succ_lt hj)) (pts[j + 1]'hj),
          wArcOf k_start n b_fwd s = A_j + s • B_j := by
    intro j hj
    let s_lo : ℝ := pts[j]'(Nat.lt_of_succ_lt hj)
    let s_hi : ℝ := pts[j + 1]'hj
    have hslo_Icc : s_lo ∈ Set.Icc (0 : ℝ) 1 :=
      hSub_Spts _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (Nat.lt_of_succ_lt hj)))
    have hshi_Icc : s_hi ∈ Set.Icc (0 : ℝ) 1 :=
      hSub_Spts _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj))
    have hslo_lt_shi : s_lo < s_hi := hpts_step j hj
    let s_mid : ℝ := (s_lo + s_hi) / 2
    have hsmid_Icc : s_mid ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp [s_mid]; linarith [hslo_Icc.1], by dsimp [s_mid]; linarith [hshi_Icc.2]⟩
    obtain ⟨i, hi_υ, hu_mid_in⟩ :=
      hCoverList υ hυ_len2 hυ_0 hυ_L hυ_mono (u₀ + δ * s_mid) (hu_arc_mem s_mid hsmid_Icc)
    have hi_ξ : i + 1 < ξ.length := by rwa [← hυ_len]
    obtain ⟨P_i, Q_i, hPQ_i⟩ := hPieceInv i hi_ξ
    have h_no_cross : ∀ (u_star : ℝ), u_star ∈ υ.toFinset →
        ∀ s ∈ Set.Icc s_lo s_hi,
          ¬ (u₀ + δ * s < u_star ∧ u_star ≤ u₀ + δ * s_mid) ∧
          ¬ (u₀ + δ * s_mid ≤ u_star ∧ u_star < u₀ + δ * s) := by
      intro u_star hu_star s ⟨hs_lo, hs_hi⟩
      let s_star : ℝ := u_inv u_star
      have hu_star_eq : u₀ + δ * s_star = u_star := by
        dsimp [s_star, u_inv]
        field_simp [hδ_ne]
        ring
      have h_contra : s_lo < s_star → s_star < s_hi → False := by
        intro h1 h2
        have hs_star_Icc : s_star ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith [hslo_Icc.1], by linarith [hshi_Icc.2]⟩
        have hs_star_Spts : s_star ∈ S_pts :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨u_star, hu_star, rfl⟩, hs_star_Icc⟩)
        exact hpts_nogap j hj s_star hs_star_Spts ⟨h1, h2⟩
      constructor
      · rintro ⟨hlt_u, hle_u⟩
        rw [← hu_star_eq] at hlt_u hle_u
        rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
        · have h_gt : s_star < s := by nlinarith
          have h_ge : s_mid ≤ s_star := by nlinarith
          exact h_contra (by dsimp [s_mid] at h_ge; linarith) (by linarith)
        · have h_lt : s < s_star := by nlinarith
          have h_le : s_star ≤ s_mid := by nlinarith
          exact h_contra (by linarith) (by dsimp [s_mid] at h_le; linarith)
      · rintro ⟨hle_u, hlt_u⟩
        rw [← hu_star_eq] at hle_u hlt_u
        rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
        · have h_ge : s_star ≤ s_mid := by nlinarith
          have h_gt : s < s_star := by nlinarith
          exact h_contra (by linarith) (by dsimp [s_mid] at h_ge; linarith)
        · have h_le : s_mid ≤ s_star := by nlinarith
          have h_lt : s_star < s := by nlinarith
          exact h_contra (by dsimp [s_mid] at h_le; linarith) (by linarith)
    refine ⟨P_i + u₀ • Q_i, δ • Q_i, fun s hs => ?_⟩
    have hu_s_in : u₀ + δ * s ∈
        Set.Icc (θ (ξ[i]'(Nat.lt_of_succ_lt hi_ξ))) (θ (ξ[i + 1]'hi_ξ)) := by
      have hυi : υ[i]'(Nat.lt_of_succ_lt hi_υ) = θ (ξ[i]'(Nat.lt_of_succ_lt hi_ξ)) :=
        List.getElem_map θ
      have hυi1 : υ[i + 1]'hi_υ = θ (ξ[i + 1]'hi_ξ) :=
        List.getElem_map θ
      have hmid_lo : θ (ξ[i]'(Nat.lt_of_succ_lt hi_ξ)) ≤ u₀ + δ * s_mid := by
        rw [← hυi]; exact hu_mid_in.1
      have hmid_hi : u₀ + δ * s_mid ≤ θ (ξ[i + 1]'hi_ξ) := by
        rw [← hυi1]; exact hu_mid_in.2
      have hmem_lo : θ (ξ[i]'(Nat.lt_of_succ_lt hi_ξ)) ∈ υ.toFinset := by
        rw [← hυi]; exact List.mem_toFinset.mpr (List.getElem_mem _)
      have hmem_hi : θ (ξ[i + 1]'hi_ξ) ∈ υ.toFinset := by
        rw [← hυi1]; exact List.mem_toFinset.mpr (List.getElem_mem _)
      refine ⟨?_, ?_⟩
      · by_contra hlt
        exact (h_no_cross _ hmem_lo s hs).1 ⟨not_le.mp hlt, hmid_lo⟩
      · by_contra hgt
        exact (h_no_cross _ hmem_hi s hs).2 ⟨hmid_hi, not_le.mp hgt⟩
    dsimp [wArcOf]
    rw [hu_arc_eq s, hPQ_i (u₀ + δ * s) hu_s_in, add_smul, mul_comm δ s, mul_smul, ← add_assoc]

  
  have hw_cont : ContinuousOn (wArcOf k_start n b_fwd) (Set.Icc (0 : ℝ) 1) := by
    let S_j : Fin (pts.length - 1) → Set ℝ := fun j =>
      Set.Icc (pts[j.val]'(by omega)) (pts[j.val + 1]'(by omega))
    have hUnion : (⋃ j : Fin (pts.length - 1), S_j j) = Set.Icc (0 : ℝ) 1 := by
      ext s
      simp only [Set.mem_iUnion, S_j]
      constructor
      · rintro ⟨j, hs_lo, hs_hi⟩
        have hj0 : pts[j.val]'(by omega) ∈ Set.Icc (0 : ℝ) 1 :=
          hSub_Spts _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
        have hj1 : pts[j.val + 1]'(by omega) ∈ Set.Icc (0 : ℝ) 1 :=
          hSub_Spts _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
        exact ⟨le_trans hj0.1 hs_lo, le_trans hs_hi hj1.2⟩
      · intro hs
        obtain ⟨j, hj, hs_mem⟩ := hCoverList pts hpts_len2 hpts_0 hpts_L hpts_step s hs
        exact ⟨⟨j, by omega⟩, hs_mem⟩
    rw [← hUnion]
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite S_j)
      (fun _ => isClosed_Icc) (fun j => ?_)
    obtain ⟨A_j, B_j, hAB_j⟩ := hw_pa j.val (by omega)
    have hContAff : Continuous (fun s : ℝ => A_j + s • B_j) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hContAff.continuousOn.congr (fun s hs => hAB_j s hs)

  
  have hw_inj : Set.InjOn (wArcOf k_start n b_fwd) (Set.Icc (0 : ℝ) 1) := by
    intro s₁ hs₁ s₂ hs₂ hEq
    dsimp [wArcOf] at hEq
    rw [hu_arc_eq s₁, hu_arc_eq s₂] at hEq
    let u₁ : ℝ := u₀ + δ * s₁
    let u₂ : ℝ := u₀ + δ * s₂
    have hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1 := hu_arc_mem s₁ hs₁
    have hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1 := hu_arc_mem s₂ hs₂
    obtain ⟨ht₁, hθt₁⟩ := hθ_right u₁ hu₁
    obtain ⟨ht₂, hθt₂⟩ := hθ_right u₂ hu₂
    have habs_diff_lt : |u₂ - u₁| < 1 := by
      have hdiff : u₂ - u₁ = δ * (s₂ - s₁) := by dsimp [u₁, u₂]; ring
      have habs_δ : |δ| = (n : ℝ) / (M : ℝ) := by
        dsimp [δ]
        split_ifs
        · exact abs_of_pos hnM_pos
        · rw [neg_div, abs_neg, abs_of_pos hnM_pos]
      have habs_s : |s₂ - s₁| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hs₁.2, hs₂.1], by linarith [hs₁.1, hs₂.2]⟩
      have hnM_lt : (n : ℝ) / (M : ℝ) < 1 :=
        (div_lt_one hM_pos).mpr (Nat.cast_lt.mpr hn_lt)
      calc |u₂ - u₁| = |δ| * |s₂ - s₁| := by rw [hdiff, abs_mul]
        _ = ((n : ℝ) / (M : ℝ)) * |s₂ - s₁| := by rw [habs_δ]
        _ ≤ ((n : ℝ) / (M : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left habs_s (le_of_lt hnM_pos)
        _ = (n : ℝ) / (M : ℝ) := mul_one _
        _ < 1 := hnM_lt
    rcases hPerimInj (θ_inv u₁) ht₁ (θ_inv u₂) ht₂ hEq with hEqInv | ⟨h0, h1⟩ | ⟨h1, h0⟩
    · have hu_eq : u₁ = u₂ := by rw [← hθt₁, ← hθt₂, hEqInv]
      dsimp [u₁, u₂] at hu_eq
      exact mul_left_cancel₀ hδ_ne (by linarith)
    · exfalso
      have hu₁0 : u₁ = 0 := by rw [← hθt₁, h0, hθ0]
      have hu₂1 : u₂ = 1 := by rw [← hθt₂, h1, hθ1]
      rw [hu₁0, hu₂1] at habs_diff_lt
      norm_num at habs_diff_lt
    · exfalso
      have hu₁1 : u₁ = 1 := by rw [← hθt₁, h1, hθ1]
      have hu₂0 : u₂ = 0 := by rw [← hθt₂, h0, hθ0]
      rw [hu₁1, hu₂0] at habs_diff_lt
      norm_num at habs_diff_lt

  
  refine ⟨hw_cont, hw_inj, ?_, ?_, ⟨pts, hpts_len2, hpts_0, hpts_L, hpts_step, hw_pa⟩⟩
  · intro s hs
    dsimp [wArcOf]
    rw [hu_arc_eq s]
    exact hPerimSq _ (hθ_right _ (hu_arc_mem s hs)).1
  · intro hcyc_pos s hs
    dsimp [wArcOf]
    rw [hu_arc_eq s]
    obtain ⟨ht_mem, hθ_eq⟩ := hθ_right _ (hu_arc_mem s hs)
    rw [hPerimEq _ ht_mem, hθ_eq, ← hu_arc_eq s]
    exact hCycleSubwalk k_start n b_fwd hn1 hk_le hcyc_pos s hs

