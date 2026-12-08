import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part093

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1cl_lid_comb_disk_of_hemi : ∀ {n_amb : ℕ} (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    (σ'_side : Fin K'.n → ℤ)
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (vMap : Fin N₂ → Fin K'.n),
    IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap →
    IsClosedOriSurf2 N₂ tris₂ →
    (tris₂.map dTriFinset).Nodup →
    ∀ (u : Fin N₂) (b : Bool) (us : List (Fin N₂)),
      3 ≤ us.length → us.Nodup → u ∉ us →
      (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
      ∀ (tChainOf : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
        (wChainOf : Fin N₂ → List (Fin K'.n)),
        (∀ v ∈ us, IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b (tChainOf v) (wChainOf v)) →
        IsFC1CLHemiLinkSpec K' σ'_side vMap u b us →
        ∃ cyc_lid : List (Fin (fc1cSdCard K')),
          IsCombDisk2 (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) ∧
          IsBdryCycleWalk2 (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) cyc_lid ∧
          (cyc_lid.map (fun j => ((fc1cSdEquiv K').symm j).1)) =
            (List.finRange us.length).flatMap (fun i =>
              let v := us[i.val]'i.isLt
              (fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)).dropLast) :=
by
  intro n_amb K' ι_K' σ'_side N₂ tris₂ vMap hTwoSided hOri hTriNodup u b us hk3 hus_nd hu_not
    hPerm tChainOf wChainOf hChains hHemi
  classical
  let N := fc1cSdCard K'
  let S_sd := fc1cSdFinset K'
  let Flags := fc1cLidFlagFinset K' σ'_side vMap u b
  let L_lid := fc1cLidTris K' σ'_side vMap u b
  let simpOf : Fin N → Finset (Fin K'.n) := fun j => ((fc1cSdEquiv K').symm j).1
  let v_u : Fin K'.n := vMap u
  let sgn : ℤ := if b then 1 else -1
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  let B_u : Finset (Fin K'.n) := (us.map vMap).toFinset
  let D_b : List (Finset (Fin K'.n)) := fc1clHemiTris K' σ'_side vMap u b
  let V_D : Finset (Fin K'.n) := surf2Verts K'.n D_b
  let E_D : Finset (Finset (Fin K'.n)) := surf2Edges K'.n D_b
  let B_E : Finset (Finset (Fin K'.n)) := surf2BdryEdges K'.n D_b
  let V_int : Finset (Fin K'.n) := V_D \ B_u

  have hSet3Swap : ∀ {α : Type} [DecidableEq α] (a c d : α),
      ({a, c, d} : Finset α) = {a, d, c} := by
    intro α _ a c d
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
  have hPairSub3_12 : ∀ {α : Type} [DecidableEq α] (a c d : α),
      ({a, c} : Finset α) ⊆ {a, c, d} := by
    intro α _ a c d z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · simp
    · rw [Finset.mem_singleton.mp hz']; simp
  have hPairSub3_13 : ∀ {α : Type} [DecidableEq α] (a c d : α),
      ({a, d} : Finset α) ⊆ {a, c, d} := by
    intro α _ a c d z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · simp
    · rw [Finset.mem_singleton.mp hz']; simp
  have hPairSub3_23 : ∀ {α : Type} [DecidableEq α] (a c d : α),
      ({c, d} : Finset α) ⊆ {a, c, d} := by
    intro α _ a c d z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · simp
    · rw [Finset.mem_singleton.mp hz']; simp
  have hSet4Split : ∀ {α : Type} [DecidableEq α] (a c d e z : α),
      z ∈ ({a, c, d, e} : Finset α) ↔ z ∈ ({a, c, d} : Finset α) ∨ z = e := by
    intro α _ a c d e z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> simp
    · rintro ((rfl | rfl | rfl) | rfl) <;> simp

  rcases hTwoSided with ⟨hMan, _, hvMap_inj, _, _, _,
    hTwoTets, hNoBdryTouch, hSigZeroIff, _, _⟩
  rcases hMan with ⟨_, hTetSetNodup, hTetCard4, hVertInTet, hFaceMult, _,
    hManLinks⟩
  have hDb_nd := hHemi.2.1
  have hDb_tri := hHemi.2.2.1
  have hBu_sub_VD := hHemi.2.2.2.2.1
  have hVint_iff := hHemi.2.2.2.2.2.2.1
  have hED_dich := hHemi.2.2.2.2.2.2.2.2.2.1
  have hVint_ne := hHemi.2.2.2.2.2.2.2.2.2.2.2.1
  have hVint_conn := hHemi.2.2.2.2.2.2.2.2.2.2.2.2

  have hInsSdiff : ∀ {α : Type} [DecidableEq α] (a : α) (s : Finset α),
      a ∈ s → insert a (s \ {a}) = s := by
    intro α _ a s ha
    rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase ha]
  have hSdiffIns : ∀ {α : Type} [DecidableEq α] (a : α) (s : Finset α),
      a ∉ s → (insert a s) \ {a} = s := by
    intro α _ a s ha
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert ha]
  have hCardSdiff : ∀ {α : Type} [DecidableEq α] {s t : Finset α},
      s ⊆ t → (t \ s).card = t.card - s.card := by
    intro α _ s t h
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

  have hsgn_ne_zero : sgn ≠ 0 := by
    dsimp only [sgn]; split_ifs <;> decide
  have hvu_in_C1 : v_u ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
  have hvu_sig0 : σ'_side v_u = 0 := (hSigZeroIff v_u).mpr hvu_in_C1
  have hBu_sub_C1 : B_u ⊆ C'₁ := by
    intro y hy
    rcases List.mem_map.mp (List.mem_toFinset.mp hy) with ⟨v', _, rfl⟩
    exact Finset.mem_image_of_mem vMap (Finset.mem_univ v')
  have hvu_not_Bu : v_u ∉ B_u := by
    intro hmem
    rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨v', hv', hEq⟩
    exact hu_not (hvMap_inj hEq ▸ hv')
  have hBu_ne_vu : ∀ y ∈ B_u, y ≠ v_u := fun y hy hEq => hvu_not_Bu (hEq ▸ hy)
  have hVint_not_C1 : ∀ w ∈ V_int, w ∉ C'₁ := fun w hw => ((hVint_iff w).mp hw).1
  have hVint_sig : ∀ w ∈ V_int, σ'_side w = sgn := fun w hw => ((hVint_iff w).mp hw).2.1
  have hVint_ne_vu : ∀ w ∈ V_int, w ≠ v_u := fun w hw hEq =>
    hVint_not_C1 w hw (hEq ▸ hvu_in_C1)
  have hDisj_Bu_Vint : Disjoint B_u V_int := Finset.disjoint_sdiff
  have hVD_union : B_u ∪ V_int = V_D := Finset.union_sdiff_of_subset hBu_sub_VD

  have hSimpOf_inj : Function.Injective simpOf :=
    Subtype.val_injective.comp (fc1cSdEquiv K').symm.injective
  have hSimpOf_mem : ∀ j : Fin N, simpOf j ∈ S_sd := fun j => ((fc1cSdEquiv K').symm j).2
  have hjOf_spec : ∀ (s : Finset (Fin K'.n)) (hs : s ∈ S_sd),
      simpOf (fc1cSdEquiv K' ⟨s, hs⟩) = s := by
    intro s hs; dsimp only [simpOf, N]; simp only [Equiv.symm_apply_apply]

  have hDb_from_tet : ∀ t ∈ K'.tets, v_u ∈ zhTetFinset t →
      (∃ w ∈ zhTetFinset t, σ'_side w = sgn) → zhTetFinset t \ {v_u} ∈ D_b := by
    intro t ht hvu hex
    dsimp only [D_b, fc1clHemiTris]
    exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true ⟨hvu, hex⟩⟩, rfl⟩

  have hDb_to_tet : ∀ f ∈ D_b, ∃ t ∈ K'.tets,
      v_u ∈ zhTetFinset t ∧ insert v_u f = zhTetFinset t := by
    intro f hf
    dsimp only [D_b, fc1clHemiTris] at hf
    rcases List.mem_map.mp hf with ⟨t, ht_filt, rfl⟩
    have ht_mem := (List.mem_filter.mp ht_filt).1
    have hcond : v_u ∈ zhTetFinset t ∧ ∃ w ∈ zhTetFinset t, σ'_side w = sgn :=
      of_decide_eq_true (List.mem_filter.mp ht_filt).2
    exact ⟨t, ht_mem, hcond.1, hInsSdiff v_u (zhTetFinset t) hcond.1⟩

  have hNoBdry_vu : ∀ (s : Finset (Fin K'.n)) (t₀ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
      t₀ ∈ K'.tets → s.card = 3 → v_u ∈ s → s ⊆ zhTetFinset t₀ →
      (K'.tets.filter (fun t => decide (s ⊆ zhTetFinset t))).length = 2 := by
    intro s t₀ ht₀ hcard hvu_s hsub
    have hvu_t₀ : v_u ∈ zhTetFinset t₀ := hsub hvu_s
    have hne_inter : (zhTetFinset t₀ ∩ C'₁).Nonempty :=
      ⟨v_u, Finset.mem_inter.mpr ⟨hvu_t₀, hvu_in_C1⟩⟩
    have hnot_bdry : ¬ K'.isBdryFace s := fun hbdry =>
      hNoBdryTouch t₀ ht₀ hne_inter v_u hvu_t₀ s hbdry hvu_s
    rcases hFaceMult s hcard ⟨t₀, ht₀, hsub⟩ with h1 | h2
    · exact False.elim (hnot_bdry ⟨hcard, h1⟩)
    · exact h2

  
  
  
  have hFlagCards : ∀ fl ∈ Flags,
      fl.1.card = 2 ∧ fl.2.1.card = 3 ∧ fl.2.2.card = 4 := by
    intro fl hfl
    rcases (Finset.mem_filter.mp hfl).2 with ⟨hc1, _, _, h12, h23, ⟨t, ht, h3_eq⟩⟩
    have hc3 : fl.2.2.card = 4 := h3_eq ▸ hTetCard4 t ht
    have hlt12 : fl.1.card < fl.2.1.card := Finset.card_lt_card h12
    have hlt23 : fl.2.1.card < fl.2.2.card := Finset.card_lt_card h23
    exact ⟨hc1, by omega, hc3⟩

  have hFlagUnpack : ∀ fl ∈ Flags,
      ∃ f ∈ D_b, ∃ w ∈ f ∩ V_int, ∃ x ∈ f \ {w},
        fl.1 = {v_u, w} ∧ fl.2.1 = {v_u, w, x} ∧ fl.2.2 = insert v_u f := by
    intro fl hfl
    obtain ⟨hc1, hc2, hc3⟩ := hFlagCards fl hfl
    rcases (Finset.mem_filter.mp hfl).2 with ⟨_, hvu1, ⟨w, hw1, hwsgn⟩, h12, h23, ⟨t, ht, h3_eq⟩⟩
    change v_u ∈ fl.1 at hvu1
    change σ'_side w = sgn at hwsgn
    have hw_ne_vu : w ≠ v_u := fun hEq => hsgn_ne_zero (by rw [← hwsgn, hEq, hvu_sig0])
    have hw_not_C1 : w ∉ C'₁ := fun hwC => hsgn_ne_zero (by rw [← hwsgn, (hSigZeroIff w).mpr hwC])
    have hs1_eq : fl.1 = {v_u, w} := by
      symm
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [hc1, Finset.card_pair hw_ne_vu.symm])
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hvu1
      · exact (Finset.mem_singleton.mp hz') ▸ hw1
    have hvu_t : v_u ∈ zhTetFinset t := h3_eq ▸ h23.subset (h12.subset hvu1)
    have hw_t : w ∈ zhTetFinset t := h3_eq ▸ h23.subset (h12.subset hw1)
    let f : Finset (Fin K'.n) := zhTetFinset t \ {v_u}
    have hf_in : f ∈ D_b := hDb_from_tet t ht hvu_t ⟨w, hw_t, hwsgn⟩
    have hs3_eq : fl.2.2 = insert v_u f := by
      rw [h3_eq, hInsSdiff v_u (zhTetFinset t) hvu_t]
    have hw_f : w ∈ f := Finset.mem_sdiff.mpr ⟨hw_t, Finset.notMem_singleton.mpr hw_ne_vu⟩
    have hw_Vint : w ∈ V_int := (hVint_iff w).mpr ⟨hw_not_C1, hwsgn, f, hf_in, hw_f⟩
    have hdiff_card : (fl.2.1 \ fl.1).card = 1 := by
      rw [hCardSdiff h12.subset, hc2, hc1]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hx_mem : x ∈ fl.2.1 \ fl.1 := hx_eq ▸ Finset.mem_singleton_self x
    rcases Finset.mem_sdiff.mp hx_mem with ⟨hx_2, hx_not_1⟩
    have hx_ne_vu : x ≠ v_u := fun hEq => hx_not_1 (hs1_eq ▸ (hEq ▸ Finset.mem_insert_self _ _))
    have hx_ne_w : x ≠ w := fun hEq => hx_not_1 (hs1_eq ▸ (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hx_f : x ∈ f := by
      have hx_3 : x ∈ insert v_u f := hs3_eq ▸ h23.subset hx_2
      rcases Finset.mem_insert.mp hx_3 with rfl | hxf
      · exact False.elim (hx_ne_vu rfl)
      · exact hxf
    have hs2_eq : fl.2.1 = {v_u, w, x} := by
      have hins : insert x fl.1 = fl.2.1 := by
        ext z
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hz1)
          · exact hx_2
          · exact h12.subset hz1
        · intro hz2
          by_cases hz1 : z ∈ fl.1
          · exact Or.inr hz1
          · have hzs : z ∈ fl.2.1 \ fl.1 := Finset.mem_sdiff.mpr ⟨hz2, hz1⟩
            rw [hx_eq, Finset.mem_singleton] at hzs
            exact Or.inl hzs
      rw [← hins, hs1_eq]
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact ⟨f, hf_in, w, Finset.mem_inter.mpr ⟨hw_f, hw_Vint⟩,
      x, Finset.mem_sdiff.mpr ⟨hx_f, Finset.notMem_singleton.mpr hx_ne_w⟩,
      hs1_eq, hs2_eq, hs3_eq⟩

  have hFlagPack : ∀ f ∈ D_b, ∀ w ∈ f ∩ V_int, ∀ x ∈ f \ {w},
      (({v_u, w} : Finset (Fin K'.n)), ({v_u, w, x} : Finset (Fin K'.n)), insert v_u f) ∈ Flags := by
    intro f hf w hw_inter x hx_sdiff
    rcases Finset.mem_inter.mp hw_inter with ⟨hw_f, hw_Vint⟩
    rcases Finset.mem_sdiff.mp hx_sdiff with ⟨hx_f, hx_not_w⟩
    have hx_ne_w : x ≠ w := Finset.notMem_singleton.mp hx_not_w
    have hvu_not_f : v_u ∉ f := (hDb_tri f hf).2.1
    have hw_ne_vu : w ≠ v_u := fun hEq => hvu_not_f (hEq ▸ hw_f)
    have hx_ne_vu : x ≠ v_u := fun hEq => hvu_not_f (hEq ▸ hx_f)
    obtain ⟨t, ht, _hvu_t, h_ins_eq⟩ := hDb_to_tet f hf
    let s₁ : Finset (Fin K'.n) := {v_u, w}
    let s₂ : Finset (Fin K'.n) := {v_u, w, x}
    let s₃ : Finset (Fin K'.n) := insert v_u f
    have hs1_sub_s2 : s₁ ⊆ s₂ := by
      intro z hz
      simp only [s₁, s₂, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto
    have hs2_sub_s3 : s₂ ⊆ s₃ := by
      intro z hz
      simp only [s₂, s₃, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hw_f
      · exact Or.inr hx_f
    have hc1 : s₁.card = 2 := Finset.card_pair hw_ne_vu.symm
    have hc2 : s₂.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hw_ne_vu.symm, hx_ne_vu.symm]),
          Finset.card_pair hx_ne_w.symm]
    have hc3 : s₃.card = 4 := by dsimp only [s₃]; rw [h_ins_eq]; exact hTetCard4 t ht
    have h12 : s₁ ⊂ s₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hs1_sub_s2, fun hEq => by
      have := congrArg Finset.card hEq; omega⟩
    have h23 : s₂ ⊂ s₃ := Finset.ssubset_iff_subset_ne.mpr ⟨hs2_sub_s3, fun hEq => by
      have := congrArg Finset.card hEq; omega⟩
    have hs3_sd : s₃ ∈ S_sd := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨v_u, Finset.mem_insert_self _ _⟩, t, ht, h_ins_eq.le⟩
    have hs2_sd : s₂ ∈ S_sd := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨v_u, by simp [s₂]⟩, t, ht, hs2_sub_s3.trans h_ins_eq.le⟩
    have hs1_sd : s₁ ∈ S_sd := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨v_u, by simp [s₁]⟩, t, ht,
        (hs1_sub_s2.trans hs2_sub_s3).trans h_ins_eq.le⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs1_sd,
      Finset.mem_product.mpr ⟨hs2_sd, hs3_sd⟩⟩, ?_⟩
    exact ⟨hc1, by dsimp only [s₁]; simp [v_u], ⟨w, by dsimp only [s₁]; simp, hVint_sig w hw_Vint⟩,
      h12, h23, ⟨t, ht, h_ins_eq⟩⟩

  let mkTri : {fl // fl ∈ Flags} → Finset (Fin N) := fun ⟨fl, hfl⟩ =>
    let hmem := (Finset.mem_filter.mp hfl).1
    let hs1 : fl.1 ∈ S_sd := (Finset.mem_product.mp hmem).1
    let hs23 := (Finset.mem_product.mp hmem).2
    let hs2 : fl.2.1 ∈ S_sd := (Finset.mem_product.mp hs23).1
    let hs3 : fl.2.2 ∈ S_sd := (Finset.mem_product.mp hs23).2
    {fc1cSdEquiv K' ⟨fl.1, hs1⟩, fc1cSdEquiv K' ⟨fl.2.1, hs2⟩, fc1cSdEquiv K' ⟨fl.2.2, hs3⟩}

  have hLid_eq_map : L_lid = Flags.attach.toList.map mkTri := rfl

  have hMkTri_mem_iff : ∀ (x : {fl // fl ∈ Flags}) (j : Fin N),
      j ∈ mkTri x ↔ (simpOf j = x.1.1 ∨ simpOf j = x.1.2.1 ∨ simpOf j = x.1.2.2) := by
    rintro ⟨fl, hfl⟩ j
    dsimp only [mkTri]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · left; exact hjOf_spec _ _
      · right; left; exact hjOf_spec _ _
      · right; right; exact hjOf_spec _ _
    · have hmem := (Finset.mem_filter.mp hfl).1
      have hs1 : fl.1 ∈ S_sd := (Finset.mem_product.mp hmem).1
      have hs23 := (Finset.mem_product.mp hmem).2
      have hs2 : fl.2.1 ∈ S_sd := (Finset.mem_product.mp hs23).1
      have hs3 : fl.2.2 ∈ S_sd := (Finset.mem_product.mp hs23).2
      rintro (h1 | h2 | h3)
      · left; exact hSimpOf_inj (h1.trans (hjOf_spec fl.1 hs1).symm)
      · right; left; exact hSimpOf_inj (h2.trans (hjOf_spec fl.2.1 hs2).symm)
      · right; right; exact hSimpOf_inj (h3.trans (hjOf_spec fl.2.2 hs3).symm)

  have hMkTri_card : ∀ x : {fl // fl ∈ Flags}, (mkTri x).card = 3 := by
    rintro ⟨fl, hfl⟩
    obtain ⟨hc1, hc2, hc3⟩ := hFlagCards fl hfl
    dsimp only [mkTri]
    have hmem := (Finset.mem_filter.mp hfl).1
    let j₁ := fc1cSdEquiv K' ⟨fl.1, (Finset.mem_product.mp hmem).1⟩
    let j₂ := fc1cSdEquiv K' ⟨fl.2.1, (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1⟩
    let j₃ := fc1cSdEquiv K' ⟨fl.2.2, (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2⟩
    have hj12 : j₁ ≠ j₂ := fun h => by
      have := congrArg (fun j => (simpOf j).card) h
      rw [hjOf_spec, hjOf_spec] at this; omega
    have hj23 : j₂ ≠ j₃ := fun h => by
      have := congrArg (fun j => (simpOf j).card) h
      rw [hjOf_spec, hjOf_spec] at this; omega
    have hj13 : j₁ ≠ j₃ := fun h => by
      have := congrArg (fun j => (simpOf j).card) h
      rw [hjOf_spec, hjOf_spec] at this; omega
    change ({j₁, j₂, j₃} : Finset (Fin N)).card = 3
    rw [Finset.card_insert_of_notMem (by simp [hj12, hj13]), Finset.card_pair hj23]

  have hMkTri_inj : Function.Injective mkTri := by
    rintro ⟨fl, hfl⟩ ⟨fl', hfl'⟩ hEq
    obtain ⟨hc1, hc2, hc3⟩ := hFlagCards fl hfl
    obtain ⟨hc1', hc2', hc3'⟩ := hFlagCards fl' hfl'
    have hmem := (Finset.mem_filter.mp hfl).1
    have hs1 : fl.1 ∈ S_sd := (Finset.mem_product.mp hmem).1
    have hs2 : fl.2.1 ∈ S_sd := (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1
    have hs3 : fl.2.2 ∈ S_sd := (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
    let j₁ := fc1cSdEquiv K' ⟨fl.1, hs1⟩
    let j₂ := fc1cSdEquiv K' ⟨fl.2.1, hs2⟩
    let j₃ := fc1cSdEquiv K' ⟨fl.2.2, hs3⟩
    have hj1_in : j₁ ∈ mkTri ⟨fl', hfl'⟩ := by rw [← hEq]; simp [mkTri, j₁]
    have hj2_in : j₂ ∈ mkTri ⟨fl', hfl'⟩ := by rw [← hEq]; simp [mkTri, j₂]
    have hj3_in : j₃ ∈ mkTri ⟨fl', hfl'⟩ := by rw [← hEq]; simp [mkTri, j₃]
    have heq1 : fl.1 = fl'.1 := by
      rcases (hMkTri_mem_iff ⟨fl', hfl'⟩ j₁).mp hj1_in with h | h | h <;> dsimp only at h
      · exact (hjOf_spec fl.1 hs1).symm.trans h
      · exfalso; rw [← hjOf_spec fl.1 hs1, h] at hc1; omega
      · exfalso; rw [← hjOf_spec fl.1 hs1, h] at hc1; omega
    have heq2 : fl.2.1 = fl'.2.1 := by
      rcases (hMkTri_mem_iff ⟨fl', hfl'⟩ j₂).mp hj2_in with h | h | h <;> dsimp only at h
      · exfalso; rw [← hjOf_spec fl.2.1 hs2, h] at hc2; omega
      · exact (hjOf_spec fl.2.1 hs2).symm.trans h
      · exfalso; rw [← hjOf_spec fl.2.1 hs2, h] at hc2; omega
    have heq3 : fl.2.2 = fl'.2.2 := by
      rcases (hMkTri_mem_iff ⟨fl', hfl'⟩ j₃).mp hj3_in with h | h | h <;> dsimp only at h
      · exfalso; rw [← hjOf_spec fl.2.2 hs3, h] at hc3; omega
      · exfalso; rw [← hjOf_spec fl.2.2 hs3, h] at hc3; omega
      · exact (hjOf_spec fl.2.2 hs3).symm.trans h
    exact Subtype.ext (Prod.ext heq1 (Prod.ext heq2 heq3))

  have hLidNodup : L_lid.Nodup :=
    List.Nodup.map hMkTri_inj (Finset.nodup_toList _)

  have hLidTriCard : ∀ τ ∈ L_lid, τ.card = 3 := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨x, _, rfl⟩
    exact hMkTri_card x

  have hLidNe : L_lid ≠ [] := by
    obtain ⟨w₀, hw₀⟩ := hVint_ne
    obtain ⟨_, _, f₀, hf₀, hw₀_f₀⟩ := (hVint_iff w₀).mp hw₀
    have hdiff_pos : 0 < (f₀ \ {w₀}).card := by
      rw [hCardSdiff (Finset.singleton_subset_iff.mpr hw₀_f₀), (hDb_tri f₀ hf₀).1,
          Finset.card_singleton]
      omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hdiff_pos
    have hfl₀ := hFlagPack f₀ hf₀ w₀ (Finset.mem_inter.mpr ⟨hw₀_f₀, hw₀⟩) x₀ hx₀
    intro hEmpty
    have hmem : mkTri ⟨_, hfl₀⟩ ∈ L_lid :=
      List.mem_map.mpr ⟨⟨_, hfl₀⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
    rw [hEmpty] at hmem
    exact List.not_mem_nil hmem

  have hLidTriIff : ∀ τ : Finset (Fin N),
      τ ∈ L_lid ↔
        ∃ (j₁ j₂ j₃ : Fin N) (f : Finset (Fin K'.n)) (w x : Fin K'.n),
          f ∈ D_b ∧ w ∈ f ∩ V_int ∧ x ∈ f \ {w} ∧
          simpOf j₁ = {v_u, w} ∧ simpOf j₂ = {v_u, w, x} ∧ simpOf j₃ = insert v_u f ∧
          τ = {j₁, j₂, j₃} := by
    intro τ
    constructor
    · intro hτ
      rcases List.mem_map.mp hτ with ⟨⟨fl, hfl⟩, _, rfl⟩
      obtain ⟨f, hf, w, hw, x, hx, hs1, hs2, hs3⟩ := hFlagUnpack fl hfl
      have hmem := (Finset.mem_filter.mp hfl).1
      let j₁ := fc1cSdEquiv K' ⟨fl.1, (Finset.mem_product.mp hmem).1⟩
      let j₂ := fc1cSdEquiv K' ⟨fl.2.1, (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1⟩
      let j₃ := fc1cSdEquiv K' ⟨fl.2.2, (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2⟩
      exact ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx,
        (hjOf_spec _ _).trans hs1, (hjOf_spec _ _).trans hs2, (hjOf_spec _ _).trans hs3, rfl⟩
    · rintro ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩
      have hfl := hFlagPack f hf w hw x hx
      have hmem := (Finset.mem_filter.mp hfl).1
      have hs1 : ({v_u, w} : Finset (Fin K'.n)) ∈ S_sd := (Finset.mem_product.mp hmem).1
      have hs2 : ({v_u, w, x} : Finset (Fin K'.n)) ∈ S_sd :=
        (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1
      have hs3 : insert v_u f ∈ S_sd :=
        (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
      have he1 : j₁ = fc1cSdEquiv K' ⟨{v_u, w}, hs1⟩ :=
        hSimpOf_inj (hj1.trans (hjOf_spec _ hs1).symm)
      have he2 : j₂ = fc1cSdEquiv K' ⟨{v_u, w, x}, hs2⟩ :=
        hSimpOf_inj (hj2.trans (hjOf_spec _ hs2).symm)
      have he3 : j₃ = fc1cSdEquiv K' ⟨insert v_u f, hs3⟩ :=
        hSimpOf_inj (hj3.trans (hjOf_spec _ hs3).symm)
      rw [he1, he2, he3]
      exact List.mem_map.mpr ⟨⟨_, hfl⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩

  
  have hVertBasic : ∀ j ∈ surf2Verts N L_lid,
      v_u ∈ simpOf j ∧ ((simpOf j).card = 2 ∨ (simpOf j).card = 3 ∨ (simpOf j).card = 4) := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨τ, hτ, hj_τ⟩
    rcases List.mem_map.mp hτ with ⟨⟨fl, hfl⟩, _, rfl⟩
    obtain ⟨hc1, hc2, hc3⟩ := hFlagCards fl hfl
    rcases (Finset.mem_filter.mp hfl).2 with ⟨_, hvu1, _, h12, h23, _⟩
    rcases (hMkTri_mem_iff ⟨fl, hfl⟩ j).mp hj_τ with h | h | h
    · rw [h]; exact ⟨hvu1, Or.inl hc1⟩
    · rw [h]; exact ⟨h12.subset hvu1, Or.inr (Or.inl hc2)⟩
    · rw [h]; exact ⟨h23.subset (h12.subset hvu1), Or.inr (Or.inr hc3)⟩

  have hVert2Iff : ∀ s : Finset (Fin K'.n),
      (∃ j ∈ surf2Verts N L_lid, (simpOf j).card = 2 ∧ simpOf j = s) ↔
        ∃ w ∈ V_int, s = {v_u, w} := by
    intro s
    constructor
    · rintro ⟨j, hj, hc, rfl⟩
      rcases (Finset.mem_filter.mp hj).2 with ⟨τ, hτ, hj_τ⟩
      obtain ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩ := (hLidTriIff τ).mp hτ
      have hfl := hFlagPack f hf w hw x hx
      obtain ⟨_, hc2, hc3⟩ := hFlagCards _ hfl
      dsimp at hc2 hc3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj_τ
      rcases hj_τ with rfl | rfl | rfl
      · exact ⟨w, (Finset.mem_inter.mp hw).2, hj1⟩
      · exfalso; rw [hj2] at hc; omega
      · exfalso; rw [hj3] at hc; omega
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨_, _, f, hf, hw_f⟩ := (hVint_iff w).mp hw
      have hdiff_pos : 0 < (f \ {w}).card := by
        rw [hCardSdiff (Finset.singleton_subset_iff.mpr hw_f), (hDb_tri f hf).1,
            Finset.card_singleton]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hdiff_pos
      have hfl := hFlagPack f hf w (Finset.mem_inter.mpr ⟨hw_f, hw⟩) x hx
      have hs1 : ({v_u, w} : Finset (Fin K'.n)) ∈ S_sd :=
        (Finset.mem_product.mp (Finset.mem_filter.mp hfl).1).1
      let j₁ := fc1cSdEquiv K' ⟨{v_u, w}, hs1⟩
      have hτ_in : mkTri ⟨_, hfl⟩ ∈ L_lid :=
        List.mem_map.mpr ⟨⟨_, hfl⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      have hj₁_in : j₁ ∈ surf2Verts N L_lid :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, mkTri ⟨_, hfl⟩, hτ_in, by simp [mkTri, j₁]⟩
      exact ⟨j₁, hj₁_in, by rw [hjOf_spec]; exact (hFlagCards _ hfl).1, hjOf_spec _ hs1⟩

  have hVert3Iff : ∀ s : Finset (Fin K'.n),
      (∃ j ∈ surf2Verts N L_lid, (simpOf j).card = 3 ∧ simpOf j = s) ↔
        ∃ e ∈ E_D \ B_E, s = insert v_u e := by
    intro s
    constructor
    · rintro ⟨j, hj, hc, rfl⟩
      rcases (Finset.mem_filter.mp hj).2 with ⟨τ, hτ, hj_τ⟩
      obtain ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩ := (hLidTriIff τ).mp hτ
      have hfl := hFlagPack f hf w hw x hx
      obtain ⟨hc1, _, hc3⟩ := hFlagCards _ hfl
      dsimp at hc1 hc3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj_τ
      rcases hj_τ with rfl | rfl | rfl
      · exfalso; rw [hj1] at hc; omega
      · rcases Finset.mem_inter.mp hw with ⟨hw_f, hw_Vint⟩
        rcases Finset.mem_sdiff.mp hx with ⟨hx_f, hx_not_w⟩
        have hx_ne_w : x ≠ w := Finset.notMem_singleton.mp hx_not_w
        let e : Finset (Fin K'.n) := {w, x}
        have he_ED : e ∈ E_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pair hx_ne_w.symm, f, hf, by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hw_f
            · exact (Finset.mem_singleton.mp hz') ▸ hx_f⟩
        have he_not_Bu : ¬ (e ⊆ B_u) := fun hsub =>
          (Finset.mem_sdiff.mp hw_Vint).2 (hsub (Finset.mem_insert_self w {x}))
        have he_not_BE : e ∉ B_E := fun hBE => he_not_Bu ((hED_dich e he_ED).1.mpr hBE)
        exact ⟨e, Finset.mem_sdiff.mpr ⟨he_ED, he_not_BE⟩, hj2⟩
      · exfalso; rw [hj3] at hc; omega
    · rintro ⟨e, he_sdiff, rfl⟩
      rcases Finset.mem_sdiff.mp he_sdiff with ⟨he_ED, he_not_BE⟩
      rcases (Finset.mem_filter.mp he_ED).2 with ⟨he_card, f, hf, he_sub_f⟩
      have he_not_Bu : ¬ (e ⊆ B_u) := fun hsub => he_not_BE ((hED_dich e he_ED).1.mp hsub)
      have hex_w : ∃ w ∈ e, w ∉ B_u := by
        by_contra hAll; push Not at hAll; exact he_not_Bu hAll
      rcases hex_w with ⟨w, hw_e, hw_not_Bu⟩
      have hw_f : w ∈ f := he_sub_f hw_e
      have hw_VD : w ∈ V_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hw_f⟩
      have hw_Vint : w ∈ V_int := Finset.mem_sdiff.mpr ⟨hw_VD, hw_not_Bu⟩
      have hex_x : (e \ {w}).card = 1 := by
        rw [hCardSdiff (Finset.singleton_subset_iff.mpr hw_e), he_card, Finset.card_singleton]
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hex_x
      have hx_sdiff_e : x ∈ e \ {w} := hx_eq ▸ Finset.mem_singleton_self x
      have hx_sdiff_f : x ∈ f \ {w} := Finset.mem_sdiff.mpr
        ⟨he_sub_f (Finset.mem_sdiff.mp hx_sdiff_e).1, (Finset.mem_sdiff.mp hx_sdiff_e).2⟩
      have he_eq_wx : e = {w, x} := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz
          by_cases hzw : z = w
          · exact Or.inl hzw
          · have hzs : z ∈ e \ {w} := Finset.mem_sdiff.mpr ⟨hz, Finset.notMem_singleton.mpr hzw⟩
            rw [hx_eq, Finset.mem_singleton] at hzs
            exact Or.inr hzs
        · rintro (rfl | rfl)
          · exact hw_e
          · exact (Finset.mem_sdiff.mp hx_sdiff_e).1
      have hfl := hFlagPack f hf w (Finset.mem_inter.mpr ⟨hw_f, hw_Vint⟩) x hx_sdiff_f
      have hs2 : ({v_u, w, x} : Finset (Fin K'.n)) ∈ S_sd :=
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hfl).1).2).1
      let j₂ := fc1cSdEquiv K' ⟨{v_u, w, x}, hs2⟩
      have hτ_in : mkTri ⟨_, hfl⟩ ∈ L_lid :=
        List.mem_map.mpr ⟨⟨_, hfl⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      have hj₂_in : j₂ ∈ surf2Verts N L_lid :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, mkTri ⟨_, hfl⟩, hτ_in, by simp [mkTri, j₂]⟩
      refine ⟨j₂, hj₂_in, ?_, ?_⟩
      · rw [hjOf_spec]; exact (hFlagCards _ hfl).2.1
      · rw [hjOf_spec, he_eq_wx]

  have hVert4Iff : ∀ s : Finset (Fin K'.n),
      (∃ j ∈ surf2Verts N L_lid, (simpOf j).card = 4 ∧ simpOf j = s) ↔
        ∃ f ∈ D_b, s = insert v_u f := by
    intro s
    constructor
    · rintro ⟨j, hj, hc, rfl⟩
      rcases (Finset.mem_filter.mp hj).2 with ⟨τ, hτ, hj_τ⟩
      obtain ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩ := (hLidTriIff τ).mp hτ
      have hfl := hFlagPack f hf w hw x hx
      obtain ⟨hc1, hc2, _⟩ := hFlagCards _ hfl
      dsimp at hc1 hc2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj_τ
      rcases hj_τ with rfl | rfl | rfl
      · exfalso; rw [hj1] at hc; omega
      · exfalso; rw [hj2] at hc; omega
      · exact ⟨f, hf, hj3⟩
    · rintro ⟨f, hf, rfl⟩
      have hf_not_C1 : ¬ (f ⊆ C'₁) := (hDb_tri f hf).2.2.1
      have hex_w : ∃ w ∈ f, w ∉ C'₁ := by
        by_contra hAll; push Not at hAll; exact hf_not_C1 hAll
      rcases hex_w with ⟨w, hw_f, hw_not_C1⟩
      have hw_VD : w ∈ V_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hw_f⟩
      have hw_not_Bu : w ∉ B_u := fun hwB => hw_not_C1 (hBu_sub_C1 hwB)
      have hw_Vint : w ∈ V_int := Finset.mem_sdiff.mpr ⟨hw_VD, hw_not_Bu⟩
      have hdiff_pos : 0 < (f \ {w}).card := by
        rw [hCardSdiff (Finset.singleton_subset_iff.mpr hw_f), (hDb_tri f hf).1,
            Finset.card_singleton]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hdiff_pos
      have hfl := hFlagPack f hf w (Finset.mem_inter.mpr ⟨hw_f, hw_Vint⟩) x hx
      have hs3 : insert v_u f ∈ S_sd :=
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hfl).1).2).2
      let j₃ := fc1cSdEquiv K' ⟨insert v_u f, hs3⟩
      have hτ_in : mkTri ⟨_, hfl⟩ ∈ L_lid :=
        List.mem_map.mpr ⟨⟨_, hfl⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      have hj₃_in : j₃ ∈ surf2Verts N L_lid :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, mkTri ⟨_, hfl⟩, hτ_in, by simp [mkTri, j₃]⟩
      refine ⟨j₃, hj₃_in, ?_, hjOf_spec _ hs3⟩
      rw [hjOf_spec]; exact (hFlagCards _ hfl).2.2

  
  have hMultEqFlagCard : ∀ e_lid : Finset (Fin N),
      (L_lid.filter (fun τ => decide (e_lid ⊆ τ))).length =
        (Flags.filter (fun fl => ∀ j ∈ e_lid,
          simpOf j = fl.1 ∨ simpOf j = fl.2.1 ∨ simpOf j = fl.2.2)).card := by
    intro e_lid
    rw [← List.toFinset_card_of_nodup (hLidNodup.filter _)]
    symm
    refine Finset.card_bij (fun fl hfl => mkTri ⟨fl, (Finset.mem_filter.mp hfl).1⟩) ?_ ?_ ?_
    · intro fl hfl
      rcases Finset.mem_filter.mp hfl with ⟨hfl_in, hsub⟩
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨List.mem_map.mpr ⟨⟨fl, hfl_in⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩,
        decide_eq_true (fun j hj => (hMkTri_mem_iff ⟨fl, hfl_in⟩ j).mpr (hsub j hj))⟩
    · intro fl₁ hfl₁ fl₂ hfl₂ hEq
      exact Subtype.ext_iff.mp
        (@hMkTri_inj ⟨fl₁, (Finset.mem_filter.mp hfl₁).1⟩ ⟨fl₂, (Finset.mem_filter.mp hfl₂).1⟩ hEq)
    · intro τ hτ
      rw [List.mem_toFinset, List.mem_filter] at hτ
      rcases List.mem_map.mp hτ.1 with ⟨⟨fl, hfl_in⟩, _, rfl⟩
      have hsub : e_lid ⊆ mkTri ⟨fl, hfl_in⟩ := of_decide_eq_true hτ.2
      refine ⟨fl, Finset.mem_filter.mpr ⟨hfl_in, fun j hj =>
        (hMkTri_mem_iff ⟨fl, hfl_in⟩ j).mp (hsub hj)⟩, rfl⟩

  have hEdgeStruct : ∀ e_lid ∈ surf2Edges N L_lid,
      ∃ j_a j_b : Fin N,
        j_a ≠ j_b ∧
        e_lid = {j_a, j_b} ∧
        simpOf j_a ⊂ simpOf j_b ∧
        (((simpOf j_a).card = 2 ∧ ((simpOf j_b).card = 3 ∨ (simpOf j_b).card = 4)) ∨
         ((simpOf j_a).card = 3 ∧ (simpOf j_b).card = 4)) := by
    intro e_lid he_lid
    rcases (Finset.mem_filter.mp he_lid).2 with ⟨he_card, τ, hτ, he_sub⟩
    rcases List.mem_map.mp hτ with ⟨⟨fl, hfl⟩, _, rfl⟩
    obtain ⟨hc1, hc2, hc3⟩ := hFlagCards fl hfl
    rcases (Finset.mem_filter.mp hfl).2 with ⟨_, _, _, h12, h23, _⟩
    obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.mp he_card
    have ha_in := (hMkTri_mem_iff ⟨fl, hfl⟩ a).mp (he_sub (by simp))
    have hc_in := (hMkTri_mem_iff ⟨fl, hfl⟩ c).mp (he_sub (by simp))
    rcases ha_in with ha1 | ha2 | ha3 <;> rcases hc_in with hc1' | hc2' | hc3'
    · exfalso; exact hac (hSimpOf_inj (ha1.trans hc1'.symm))
    · exact ⟨a, c, hac, rfl, by rw [ha1, hc2']; exact h12,
        Or.inl ⟨by rw [ha1]; exact hc1, Or.inl (by rw [hc2']; exact hc2)⟩⟩
    · exact ⟨a, c, hac, rfl, by rw [ha1, hc3']; exact h12.trans h23,
        Or.inl ⟨by rw [ha1]; exact hc1, Or.inr (by rw [hc3']; exact hc3)⟩⟩
    · refine ⟨c, a, hac.symm, Finset.pair_comm a c, by rw [hc1', ha2]; exact h12,
        Or.inl ⟨by rw [hc1']; exact hc1, Or.inl (by rw [ha2]; exact hc2)⟩⟩
    · exfalso; exact hac (hSimpOf_inj (ha2.trans hc2'.symm))
    · exact ⟨a, c, hac, rfl, by rw [ha2, hc3']; exact h23,
        Or.inr ⟨by rw [ha2]; exact hc2, by rw [hc3']; exact hc3⟩⟩
    · refine ⟨c, a, hac.symm, Finset.pair_comm a c, by rw [hc1', ha3]; exact h12.trans h23,
        Or.inl ⟨by rw [hc1']; exact hc1, Or.inr (by rw [ha3]; exact hc3)⟩⟩
    · refine ⟨c, a, hac.symm, Finset.pair_comm a c, by rw [hc2', ha3]; exact h23,
        Or.inr ⟨by rw [hc2']; exact hc2, by rw [ha3]; exact hc3⟩⟩
    · exfalso; exact hac (hSimpOf_inj (ha3.trans hc3'.symm))

  have hMult23 : ∀ (j_a j_b : Fin N),
      {j_a, j_b} ∈ surf2Edges N L_lid →
      (simpOf j_a).card = 2 → (simpOf j_b).card = 3 →
      (L_lid.filter (fun τ => decide (({j_a, j_b} : Finset (Fin N)) ⊆ τ))).length = 2 := by
    intro j_a j_b he hc_a hc_b
    rw [hMultEqFlagCard]
    rcases (Finset.mem_filter.mp he).2 with ⟨_, τ₀, hτ₀, hsub₀⟩
    rcases List.mem_map.mp hτ₀ with ⟨⟨fl₀, hfl₀⟩, _, rfl⟩
    obtain ⟨hc1₀, hc2₀, hc3₀⟩ := hFlagCards fl₀ hfl₀
    have ha_fl₀ : simpOf j_a = fl₀.1 := by
      rcases (hMkTri_mem_iff ⟨fl₀, hfl₀⟩ j_a).mp (hsub₀ (by simp)) with h | h | h <;> dsimp only at h
      · exact h
      · exfalso; rw [h] at hc_a; omega
      · exfalso; rw [h] at hc_a; omega
    have hb_fl₀ : simpOf j_b = fl₀.2.1 := by
      rcases (hMkTri_mem_iff ⟨fl₀, hfl₀⟩ j_b).mp (hsub₀ (by simp)) with h | h | h <;> dsimp only at h
      · exfalso; rw [h] at hc_b; omega
      · exact h
      · exfalso; rw [h] at hc_b; omega
    rcases (Finset.mem_filter.mp hfl₀).2 with ⟨h1_c, hvu1, hex_w, h12₀, h23₀, ⟨t₀, ht₀, h3₀⟩⟩
    let s₁ := simpOf j_a
    let s₂ := simpOf j_b
    have hs1_sd : s₁ ∈ S_sd := hSimpOf_mem j_a
    have hs2_sd : s₂ ∈ S_sd := hSimpOf_mem j_b
    have hs12 : s₁ ⊂ s₂ := by dsimp only [s₁, s₂]; rw [ha_fl₀, hb_fl₀]; exact h12₀
    have hvu_s2 : v_u ∈ s₂ := hs12.subset (by dsimp only [s₁]; rw [ha_fl₀]; exact hvu1)
    have hs2_sub_t₀ : s₂ ⊆ zhTetFinset t₀ := by dsimp only [s₂]; rw [hb_fl₀, ← h3₀]; exact h23₀.subset
    let T_s2 := K'.tets.filter (fun t => decide (s₂ ⊆ zhTetFinset t))
    have hTs2_len : T_s2.length = 2 := hNoBdry_vu s₂ t₀ ht₀ hc_b hvu_s2 hs2_sub_t₀
    have hTs2_map_nd : (T_s2.map zhTetFinset).Nodup :=
      hTetSetNodup.sublist ((List.filter_sublist).map zhTetFinset)
    have hTs2_fin_card : (T_s2.map zhTetFinset).toFinset.card = 2 := by
      rw [List.toFinset_card_of_nodup hTs2_map_nd, List.length_map, hTs2_len]
    rw [← hTs2_fin_card]
    refine Finset.card_bij (fun fl _ => fl.2.2) ?_ ?_ ?_
    · intro fl hfl
      rcases Finset.mem_filter.mp hfl with ⟨hfl_in, hcond⟩
      obtain ⟨fc1, fc2, fc3⟩ := hFlagCards fl hfl_in
      have hb_eq : fl.2.1 = s₂ := by
        rcases hcond j_b (by simp) with h | h | h
        · exfalso; dsimp only [s₂] at *; rw [h] at hc_b; omega
        · exact h.symm
        · exfalso; dsimp only [s₂] at *; rw [h] at hc_b; omega
      rcases (Finset.mem_filter.mp hfl_in).2 with ⟨_, _, _, _, h23_fl, ⟨t, ht, h3_fl⟩⟩
      rw [List.mem_toFinset]
      refine List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true ?_⟩, h3_fl.symm⟩
      rw [← hb_eq, ← h3_fl]; exact h23_fl.subset
    · intro fl₁ hfl₁ fl₂ hfl₂ h3_eq
      rcases Finset.mem_filter.mp hfl₁ with ⟨hfl₁_in, hcond₁⟩
      rcases Finset.mem_filter.mp hfl₂ with ⟨hfl₂_in, hcond₂⟩
      obtain ⟨fc1₁, fc2₁, fc3₁⟩ := hFlagCards fl₁ hfl₁_in
      obtain ⟨fc1₂, fc2₂, fc3₂⟩ := hFlagCards fl₂ hfl₂_in
      have h1₁ : fl₁.1 = s₁ := by
        rcases hcond₁ j_a (by simp) with h | h | h
        · exact h.symm
        · exfalso; rw [h] at hc_a; omega
        · exfalso; rw [h] at hc_a; omega
      have h1₂ : fl₂.1 = s₁ := by
        rcases hcond₂ j_a (by simp) with h | h | h
        · exact h.symm
        · exfalso; rw [h] at hc_a; omega
        · exfalso; rw [h] at hc_a; omega
      have h2₁ : fl₁.2.1 = s₂ := by
        rcases hcond₁ j_b (by simp) with h | h | h
        · exfalso; rw [h] at hc_b; omega
        · exact h.symm
        · exfalso; rw [h] at hc_b; omega
      have h2₂ : fl₂.2.1 = s₂ := by
        rcases hcond₂ j_b (by simp) with h | h | h
        · exfalso; rw [h] at hc_b; omega
        · exact h.symm
        · exfalso; rw [h] at hc_b; omega
      exact Prod.ext (h1₁.trans h1₂.symm) (Prod.ext (h2₁.trans h2₂.symm) h3_eq)
    · intro s₃ hs₃
      rw [List.mem_toFinset] at hs₃
      rcases List.mem_map.mp hs₃ with ⟨t, ht_filt, rfl⟩
      have ht : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
      have hs2_sub : s₂ ⊆ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_filt).2
      have hs3_card : (zhTetFinset t).card = 4 := hTetCard4 t ht
      have hs23 : s₂ ⊂ zhTetFinset t := Finset.ssubset_iff_subset_ne.mpr
        ⟨hs2_sub, fun hEq => by have := congrArg Finset.card hEq; dsimp only [s₂] at this; omega⟩
      have hs3_sd : zhTetFinset t ∈ S_sd := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨v_u, hs2_sub hvu_s2⟩, t, ht, Finset.Subset.rfl⟩
      have hfl_in : (s₁, s₂, zhTetFinset t) ∈ Flags := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs1_sd,
          Finset.mem_product.mpr ⟨hs2_sd, hs3_sd⟩⟩, ?_⟩
        exact ⟨hc_a, by dsimp only [s₁]; rw [ha_fl₀]; exact hvu1,
          by dsimp only [s₁]; rw [ha_fl₀]; exact hex_w, hs12, hs23, ⟨t, ht, rfl⟩⟩
      refine ⟨(s₁, s₂, zhTetFinset t), Finset.mem_filter.mpr ⟨hfl_in, ?_⟩, rfl⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Or.inl rfl
      · rw [Finset.mem_singleton.mp hj']; exact Or.inr (Or.inl rfl)

  have hMult24 : ∀ (j_a j_b : Fin N),
      {j_a, j_b} ∈ surf2Edges N L_lid →
      (simpOf j_a).card = 2 → (simpOf j_b).card = 4 →
      (L_lid.filter (fun τ => decide (({j_a, j_b} : Finset (Fin N)) ⊆ τ))).length = 2 := by
    intro j_a j_b he hc_a hc_b
    rw [hMultEqFlagCard]
    rcases (Finset.mem_filter.mp he).2 with ⟨_, τ₀, hτ₀, hsub₀⟩
    rcases List.mem_map.mp hτ₀ with ⟨⟨fl₀, hfl₀⟩, _, rfl⟩
    obtain ⟨hc1₀, hc2₀, hc3₀⟩ := hFlagCards fl₀ hfl₀
    have ha_fl₀ : simpOf j_a = fl₀.1 := by
      rcases (hMkTri_mem_iff ⟨fl₀, hfl₀⟩ j_a).mp (hsub₀ (by simp)) with h | h | h <;> dsimp only at h
      · exact h
      · exfalso; rw [h] at hc_a; omega
      · exfalso; rw [h] at hc_a; omega
    have hb_fl₀ : simpOf j_b = fl₀.2.2 := by
      rcases (hMkTri_mem_iff ⟨fl₀, hfl₀⟩ j_b).mp (hsub₀ (by simp)) with h | h | h <;> dsimp only at h
      · exfalso; rw [h] at hc_b; omega
      · exfalso; rw [h] at hc_b; omega
      · exact h
    rcases (Finset.mem_filter.mp hfl₀).2 with ⟨_, hvu1, hex_w, h12₀, h23₀, ⟨t₀, ht₀, h3₀⟩⟩
    let s₁ := simpOf j_a
    let s₃ := simpOf j_b
    have hs1_sd : s₁ ∈ S_sd := hSimpOf_mem j_a
    have hs3_sd : s₃ ∈ S_sd := hSimpOf_mem j_b
    have hs1_sub_s3 : s₁ ⊆ s₃ := by
      dsimp only [s₁, s₃]; rw [ha_fl₀, hb_fl₀]; exact h12₀.subset.trans h23₀.subset
    have hs3_eq_t₀ : s₃ = zhTetFinset t₀ := hb_fl₀.trans h3₀
    have hdiff2 : (s₃ \ s₁).card = 2 := by
      rw [hCardSdiff hs1_sub_s3, hc_b, hc_a]
    obtain ⟨x₁, x₂, hx_ne, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff2
    have hx₁_mem : x₁ ∈ s₃ \ s₁ := hdiff_eq ▸ (by simp)
    have hx₂_mem : x₂ ∈ s₃ \ s₁ := hdiff_eq ▸ (by simp)
    rcases Finset.mem_sdiff.mp hx₁_mem with ⟨hx₁_s3, hx₁_not_s1⟩
    rcases Finset.mem_sdiff.mp hx₂_mem with ⟨hx₂_s3, hx₂_not_s1⟩
    let flA := (s₁, insert x₁ s₁, s₃)
    let flB := (s₁, insert x₂ s₁, s₃)
    have hfl_ne : flA ≠ flB := by
      intro hEq
      have hins_eq : insert x₁ s₁ = insert x₂ s₁ := congrArg (fun p => p.2.1) hEq
      have hx₁_in : x₁ ∈ insert x₂ s₁ := hins_eq ▸ Finset.mem_insert_self x₁ s₁
      rcases Finset.mem_insert.mp hx₁_in with h12 | h1s
      · exact hx_ne h12
      · exact hx₁_not_s1 h1s
    have hmk_fl : ∀ x ∈ s₃ \ s₁, (s₁, insert x s₁, s₃) ∈ Flags := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hx_s3, hx_not_s1⟩
      have hins_sub : insert x s₁ ⊆ s₃ := Finset.insert_subset_iff.mpr ⟨hx_s3, hs1_sub_s3⟩
      have hins_card : (insert x s₁).card = 3 := by
        rw [Finset.card_insert_of_notMem hx_not_s1, hc_a]
      have h12 : s₁ ⊂ insert x s₁ := Finset.ssubset_insert hx_not_s1
      have h23 : insert x s₁ ⊂ s₃ := Finset.ssubset_iff_subset_ne.mpr
        ⟨hins_sub, fun hEq => by
          have := congrArg Finset.card hEq
          rw [hins_card] at this; dsimp only [s₃] at this; omega⟩
      have hs2_sd : insert x s₁ ∈ S_sd := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨v_u, Finset.mem_insert_of_mem (by dsimp only [s₁]; rw [ha_fl₀]; exact hvu1)⟩,
          t₀, ht₀, hs3_eq_t₀ ▸ hins_sub⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs1_sd,
        Finset.mem_product.mpr ⟨hs2_sd, hs3_sd⟩⟩, ?_⟩
      exact ⟨hc_a, by dsimp only [s₁]; rw [ha_fl₀]; exact hvu1,
        by dsimp only [s₁]; rw [ha_fl₀]; exact hex_w, h12, h23, ⟨t₀, ht₀, hs3_eq_t₀⟩⟩
    have hFilterEq : Flags.filter (fun fl => ∀ j ∈ ({j_a, j_b} : Finset (Fin N)),
        simpOf j = fl.1 ∨ simpOf j = fl.2.1 ∨ simpOf j = fl.2.2) = {flA, flB} := by
      ext fl
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hfl_in, hcond⟩
        obtain ⟨fc1, fc2, fc3⟩ := hFlagCards fl hfl_in
        have h1_eq : fl.1 = s₁ := by
          rcases hcond j_a (Or.inl rfl) with h | h | h
          · exact h.symm
          · exfalso; rw [h] at hc_a; omega
          · exfalso; rw [h] at hc_a; omega
        have h3_eq : fl.2.2 = s₃ := by
          rcases hcond j_b (Or.inr rfl) with h | h | h
          · exfalso; rw [h] at hc_b; omega
          · exfalso; rw [h] at hc_b; omega
          · exact h.symm
        rcases (Finset.mem_filter.mp hfl_in).2 with ⟨_, _, _, h12_fl, h23_fl, _⟩
        have hd1 : (fl.2.1 \ s₁).card = 1 := by
          rw [← h1_eq, hCardSdiff h12_fl.subset, fc2, fc1]
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hd1
        have hx_in : x ∈ fl.2.1 \ s₁ := hx_eq ▸ Finset.mem_singleton_self x
        have hx_s3s1 : x ∈ s₃ \ s₁ := Finset.mem_sdiff.mpr
          ⟨h3_eq ▸ h23_fl.subset (Finset.mem_sdiff.mp hx_in).1, (Finset.mem_sdiff.mp hx_in).2⟩
        have h2_eq : fl.2.1 = insert x s₁ := by
          ext z; simp only [Finset.mem_insert]
          constructor
          · intro hz2
            by_cases hzs1 : z ∈ s₁
            · exact Or.inr hzs1
            · have hzs : z ∈ fl.2.1 \ s₁ := Finset.mem_sdiff.mpr ⟨hz2, hzs1⟩
              rw [hx_eq, Finset.mem_singleton] at hzs
              exact Or.inl hzs
          · rintro (rfl | hzs1)
            · exact (Finset.mem_sdiff.mp hx_in).1
            · exact h12_fl.subset (h1_eq.symm ▸ hzs1)
        rw [hdiff_eq, Finset.mem_insert, Finset.mem_singleton] at hx_s3s1
        rcases hx_s3s1 with rfl | rfl
        · left; exact Prod.ext h1_eq (Prod.ext h2_eq h3_eq)
        · right; exact Prod.ext h1_eq (Prod.ext h2_eq h3_eq)
      · rintro (rfl | rfl)
        · refine ⟨hmk_fl x₁ hx₁_mem, fun j hj => ?_⟩
          rcases hj with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        · refine ⟨hmk_fl x₂ hx₂_mem, fun j hj => ?_⟩
          rcases hj with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
    rw [hFilterEq]
    exact Finset.card_pair hfl_ne

  have hCard2EdgeMult : ∀ e_lid ∈ surf2Edges N L_lid,
      (∃ j_a ∈ e_lid, (simpOf j_a).card = 2) →
      (L_lid.filter (fun τ => decide (e_lid ⊆ τ))).length = 2 := by
    intro e_lid he_lid ⟨j_x, hj_x, hc_x⟩
    obtain ⟨j_a, j_b, _, rfl, _, hcases⟩ := hEdgeStruct e_lid he_lid
    rcases hcases with ⟨hc2, hc3 | hc4⟩ | ⟨hc3, hc4⟩
    · exact hMult23 j_a j_b he_lid hc2 hc3
    · exact hMult24 j_a j_b he_lid hc2 hc4
    · exfalso
      rcases Finset.mem_insert.mp hj_x with rfl | hj'
      · omega
      · rw [Finset.mem_singleton.mp hj'] at hc_x; omega

  have hMult34Le2 : ∀ (j_a j_b : Fin N),
      {j_a, j_b} ∈ surf2Edges N L_lid →
      (simpOf j_a).card = 3 → (simpOf j_b).card = 4 →
      (L_lid.filter (fun τ => decide (({j_a, j_b} : Finset (Fin N)) ⊆ τ))).length = 1 ∨
      (L_lid.filter (fun τ => decide (({j_a, j_b} : Finset (Fin N)) ⊆ τ))).length = 2 := by
    intro j_a j_b he hc_a hc_b
    have hpos : 0 < (L_lid.filter (fun τ => decide (({j_a, j_b} : Finset (Fin N)) ⊆ τ))).length := by
      rcases (Finset.mem_filter.mp he).2 with ⟨_, τ₀, hτ₀, hsub₀⟩
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hτ₀, decide_eq_true hsub₀⟩)
    rw [hMultEqFlagCard] at hpos ⊢
    let s₂ := simpOf j_a
    let s₃ := simpOf j_b
    have hvu_s2 : v_u ∈ s₂ := (hVertBasic j_a (by
      rcases (Finset.mem_filter.mp he).2 with ⟨_, τ₀, hτ₀, hsub₀⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ₀, hτ₀, hsub₀ (by simp)⟩)).1
    have hd2 : (s₂ \ {v_u}).card = 2 := by
      rw [hCardSdiff (Finset.singleton_subset_iff.mpr hvu_s2), hc_a, Finset.card_singleton]
    obtain ⟨a, c, _hac, hsdiff_eq⟩ := Finset.card_eq_two.mp hd2
    let cand : Finset (Finset (Fin K'.n) × Finset (Fin K'.n) × Finset (Fin K'.n)) :=
      {({v_u, a}, s₂, s₃), ({v_u, c}, s₂, s₃)}
    have hSub : Flags.filter (fun fl => ∀ j ∈ ({j_a, j_b} : Finset (Fin N)),
        simpOf j = fl.1 ∨ simpOf j = fl.2.1 ∨ simpOf j = fl.2.2) ⊆ cand := by
      intro fl hfl
      rcases Finset.mem_filter.mp hfl with ⟨hfl_in, hcond⟩
      obtain ⟨fc1, fc2, fc3⟩ := hFlagCards fl hfl_in
      have h2_eq : fl.2.1 = s₂ := by
        rcases hcond j_a (by simp) with h | h | h
        · exfalso; rw [h] at hc_a; omega
        · exact h.symm
        · exfalso; rw [h] at hc_a; omega
      have h3_eq : fl.2.2 = s₃ := by
        rcases hcond j_b (by simp) with h | h | h
        · exfalso; rw [h] at hc_b; omega
        · exfalso; rw [h] at hc_b; omega
        · exact h.symm
      rcases (Finset.mem_filter.mp hfl_in).2 with ⟨_, hvu1, ⟨w, hw1, hwsgn⟩, h12_fl, _, _⟩
      change v_u ∈ fl.1 at hvu1
      change σ'_side w = sgn at hwsgn
      have hw_ne_vu : w ≠ v_u := fun hEq => hsgn_ne_zero (by rw [← hwsgn, hEq, hvu_sig0])
      have h1_eq : fl.1 = {v_u, w} := by
        symm
        refine Finset.eq_of_subset_of_card_le (fun z hz => ?_)
          (by rw [fc1, Finset.card_pair hw_ne_vu.symm])
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hvu1
        · exact (Finset.mem_singleton.mp hz') ▸ hw1
      have hw_sdiff : w ∈ s₂ \ {v_u} := Finset.mem_sdiff.mpr
        ⟨h2_eq ▸ h12_fl.subset hw1, Finset.notMem_singleton.mpr hw_ne_vu⟩
      rw [hsdiff_eq, Finset.mem_insert, Finset.mem_singleton] at hw_sdiff
      dsimp only [cand]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hw_sdiff with rfl | rfl
      · left; exact Prod.ext h1_eq (Prod.ext h2_eq h3_eq)
      · right; exact Prod.ext h1_eq (Prod.ext h2_eq h3_eq)
    have hle2 : (Flags.filter (fun fl => ∀ j ∈ ({j_a, j_b} : Finset (Fin N)),
        simpOf j = fl.1 ∨ simpOf j = fl.2.1 ∨ simpOf j = fl.2.2)).card ≤ 2 :=
      le_trans (Finset.card_le_card hSub) (Finset.card_le_two)
    omega

  have hEdgeMult12 : ∀ e_lid ∈ surf2Edges N L_lid,
      (L_lid.filter (fun τ => decide (e_lid ⊆ τ))).length = 1 ∨
      (L_lid.filter (fun τ => decide (e_lid ⊆ τ))).length = 2 := by
    intro e_lid he_lid
    obtain ⟨j_a, j_b, _, rfl, _, hcases⟩ := hEdgeStruct e_lid he_lid
    rcases hcases with ⟨hc2, hc3 | hc4⟩ | ⟨hc3, hc4⟩
    · exact Or.inr (hMult23 j_a j_b he_lid hc2 hc3)
    · exact Or.inr (hMult24 j_a j_b he_lid hc2 hc4)
    · exact hMult34Le2 j_a j_b he_lid hc3 hc4

  have hEdge34Iff : ∀ j_b j_c : Fin N,
      ({j_b, j_c} ∈ surf2Edges N L_lid ∧ (simpOf j_b).card = 3 ∧ (simpOf j_c).card = 4) ↔
        ∃ e ∈ E_D \ B_E, ∃ f ∈ D_b,
          e ⊆ f ∧ simpOf j_b = insert v_u e ∧ simpOf j_c = insert v_u f := by
    intro j_b j_c
    constructor
    · rintro ⟨he_lid, hc_b, hc_c⟩
      rcases (Finset.mem_filter.mp he_lid).2 with ⟨_, τ, hτ, hsub⟩
      obtain ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩ := (hLidTriIff τ).mp hτ
      have hfl := hFlagPack f hf w hw x hx
      obtain ⟨fc1, fc2, fc3⟩ := hFlagCards _ hfl
      dsimp at fc1 fc2 fc3
      have hjb_eq : j_b = j₂ := by
        have hjb_mem : j_b ∈ ({j₁, j₂, j₃} : Finset (Fin N)) := hsub (Finset.mem_insert_self j_b {j_c})
        rcases Finset.mem_insert.mp hjb_mem with h | h
        · exfalso; rw [h, hj1] at hc_b; omega
        · rcases Finset.mem_insert.mp h with h | h
          · exact h
          · exfalso; rw [Finset.mem_singleton.mp h, hj3] at hc_b; omega
      have hjc_eq : j_c = j₃ := by
        have hjc_mem : j_c ∈ ({j₁, j₂, j₃} : Finset (Fin N)) :=
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self j_c))
        rcases Finset.mem_insert.mp hjc_mem with h | h
        · exfalso; rw [h, hj1] at hc_c; omega
        · rcases Finset.mem_insert.mp h with h | h
          · exfalso; rw [h, hj2] at hc_c; omega
          · exact Finset.mem_singleton.mp h
      rcases Finset.mem_inter.mp hw with ⟨hw_f, hw_Vint⟩
      rcases Finset.mem_sdiff.mp hx with ⟨hx_f, hx_not_w⟩
      have hx_ne_w : x ≠ w := Finset.notMem_singleton.mp hx_not_w
      let e : Finset (Fin K'.n) := {w, x}
      have he_sub : e ⊆ f := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hw_f
        · exact (Finset.mem_singleton.mp hz') ▸ hx_f
      have he_ED : e ∈ E_D := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.card_pair hx_ne_w.symm, f, hf, he_sub⟩
      have he_not_Bu : ¬ (e ⊆ B_u) := fun hsub_B =>
        (Finset.mem_sdiff.mp hw_Vint).2 (hsub_B (Finset.mem_insert_self w {x}))
      have he_not_BE : e ∉ B_E := fun hBE => he_not_Bu ((hED_dich e he_ED).1.mpr hBE)
      exact ⟨e, Finset.mem_sdiff.mpr ⟨he_ED, he_not_BE⟩, f, hf, he_sub,
        hjb_eq ▸ hj2, hjc_eq ▸ hj3⟩
    · rintro ⟨e, he_sdiff, f, hf, he_sub_f, hjb_eq, hjc_eq⟩
      rcases Finset.mem_sdiff.mp he_sdiff with ⟨he_ED, he_not_BE⟩
      have he_card : e.card = 2 := (Finset.mem_filter.mp he_ED).2.1
      have he_not_Bu : ¬ (e ⊆ B_u) := fun hsub => he_not_BE ((hED_dich e he_ED).1.mp hsub)
      have hex_w : ∃ w ∈ e, w ∉ B_u := by
        by_contra hAll; push Not at hAll; exact he_not_Bu hAll
      rcases hex_w with ⟨w, hw_e, hw_not_Bu⟩
      have hw_f : w ∈ f := he_sub_f hw_e
      have hw_Vint : w ∈ V_int := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hw_f⟩, hw_not_Bu⟩
      have hd1 : (e \ {w}).card = 1 := by
        rw [hCardSdiff (Finset.singleton_subset_iff.mpr hw_e), he_card, Finset.card_singleton]
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hd1
      have hx_sdiff_e : x ∈ e \ {w} := hx_eq ▸ Finset.mem_singleton_self x
      have hx_sdiff_f : x ∈ f \ {w} := Finset.mem_sdiff.mpr
        ⟨he_sub_f (Finset.mem_sdiff.mp hx_sdiff_e).1, (Finset.mem_sdiff.mp hx_sdiff_e).2⟩
      have he_eq_wx : e = {w, x} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz
          by_cases hzw : z = w
          · exact Or.inl hzw
          · have hzs : z ∈ e \ {w} := Finset.mem_sdiff.mpr ⟨hz, Finset.notMem_singleton.mpr hzw⟩
            rw [hx_eq, Finset.mem_singleton] at hzs; exact Or.inr hzs
        · rintro (rfl | rfl)
          · exact hw_e
          · exact (Finset.mem_sdiff.mp hx_sdiff_e).1
      have hfl := hFlagPack f hf w (Finset.mem_inter.mpr ⟨hw_f, hw_Vint⟩) x hx_sdiff_f
      obtain ⟨_, fc2, fc3⟩ := hFlagCards _ hfl
      dsimp at fc2 fc3
      have hc_b : (simpOf j_b).card = 3 := by rw [hjb_eq, he_eq_wx]; exact fc2
      have hc_c : (simpOf j_c).card = 4 := by rw [hjc_eq]; exact fc3
      have hbc_ne : j_b ≠ j_c := fun hEq => by rw [hEq] at hc_b; omega
      have hs1 : ({v_u, w} : Finset (Fin K'.n)) ∈ S_sd :=
        (Finset.mem_product.mp (Finset.mem_filter.mp hfl).1).1
      let j₁ := fc1cSdEquiv K' ⟨{v_u, w}, hs1⟩
      have hτ_in : ({j₁, j_b, j_c} : Finset (Fin N)) ∈ L_lid :=
        (hLidTriIff _).mpr ⟨j₁, j_b, j_c, f, w, x, hf,
          Finset.mem_inter.mpr ⟨hw_f, hw_Vint⟩, hx_sdiff_f,
          hjOf_spec _ hs1, hjb_eq.trans (by rw [he_eq_wx]), hjc_eq, rfl⟩
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hbc_ne,
        {j₁, j_b, j_c}, hτ_in, hPairSub3_23 j₁ j_b j_c⟩, hc_b, hc_c⟩

  have hBdryEdgesIff : ∀ e_lid : Finset (Fin N),
      e_lid ∈ surf2BdryEdges N L_lid ↔
        ∃ (j₂ j₃ : Fin N) (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (y w : Fin K'.n),
          t ∈ K'.tets ∧ y ∈ B_u ∧ w ∈ V_int ∧
          ({v_u, y, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t ∧
          simpOf j₂ = {v_u, y, w} ∧
          simpOf j₃ = zhTetFinset t ∧
          e_lid = {j₂, j₃} := by
    intro e_lid
    constructor
    · intro hbdry
      rcases Finset.mem_filter.mp hbdry with ⟨he_lid, hlen1⟩
      obtain ⟨j₂, j₃, _, rfl, _, hcases⟩ := hEdgeStruct e_lid he_lid
      rcases hcases with ⟨hc2, _⟩ | ⟨hc3, hc4⟩
      · exfalso
        have hlen2 := hCard2EdgeMult {j₂, j₃} he_lid ⟨j₂, by simp, hc2⟩
        omega
      · obtain ⟨e, he_sdiff, f, hf, he_sub_f, hj2_eq, hj3_eq⟩ :=
          (hEdge34Iff j₂ j₃).mp ⟨he_lid, hc3, hc4⟩
        obtain ⟨t, ht, _hvu_t, hins_f⟩ := hDb_to_tet f hf
        rcases Finset.mem_sdiff.mp he_sdiff with ⟨he_ED, he_not_BE⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_ED).2.1
        have he_not_Bu : ¬ (e ⊆ B_u) := fun hsub => he_not_BE ((hED_dich e he_ED).1.mp hsub)
        have hex_w : ∃ w ∈ e, w ∉ B_u := by
          by_contra hAll; push Not at hAll; exact he_not_Bu hAll
        rcases hex_w with ⟨w, hw_e, hw_not_Bu⟩
        have hw_f : w ∈ f := he_sub_f hw_e
        have hw_Vint : w ∈ V_int := Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hw_f⟩, hw_not_Bu⟩
        have hd1 : (e \ {w}).card = 1 := by
          rw [hCardSdiff (Finset.singleton_subset_iff.mpr hw_e), he_card, Finset.card_singleton]
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hd1
        have hy_sdiff_e : y ∈ e \ {w} := hy_eq ▸ Finset.mem_singleton_self y
        have hy_e : y ∈ e := (Finset.mem_sdiff.mp hy_sdiff_e).1
        have hy_ne_w : y ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hy_sdiff_e).2
        have hy_f : y ∈ f := he_sub_f hy_e
        have he_eq_yw : e = {y, w} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz
            by_cases hzw : z = w
            · exact Or.inr hzw
            · have hzs : z ∈ e \ {w} := Finset.mem_sdiff.mpr ⟨hz, Finset.notMem_singleton.mpr hzw⟩
              rw [hy_eq, Finset.mem_singleton] at hzs; exact Or.inl hzs
          · rintro (rfl | rfl)
            · exact hy_e
            · exact hw_e
        have hy_Bu : y ∈ B_u := by
          by_contra hy_not_Bu
          have hy_Vint : y ∈ V_int := Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hy_f⟩, hy_not_Bu⟩
          have hfl_w := hFlagPack f hf w (Finset.mem_inter.mpr ⟨hw_f, hw_Vint⟩)
            y (Finset.mem_sdiff.mpr ⟨hy_f, Finset.notMem_singleton.mpr hy_ne_w⟩)
          have hfl_y := hFlagPack f hf y (Finset.mem_inter.mpr ⟨hy_f, hy_Vint⟩)
            w (Finset.mem_sdiff.mpr ⟨hw_f, Finset.notMem_singleton.mpr hy_ne_w.symm⟩)
          have hwy_eq : ({v_u, w, y} : Finset (Fin K'.n)) = {v_u, y, w} := hSet3Swap v_u w y
          rw [hMultEqFlagCard] at hlen1
          let flW := (({v_u, w} : Finset (Fin K'.n)), ({v_u, y, w} : Finset (Fin K'.n)), insert v_u f)
          let flY := (({v_u, y} : Finset (Fin K'.n)), ({v_u, y, w} : Finset (Fin K'.n)), insert v_u f)
          have hflW_in : flW ∈ Flags := by dsimp only [flW]; rwa [← hwy_eq]
          have hflY_in : flY ∈ Flags := hfl_y
          have hfl_ne : flW ≠ flY := by
            intro hEq
            have h1_eq : ({v_u, w} : Finset (Fin K'.n)) = {v_u, y} := congrArg Prod.fst hEq
            have hw_in : w ∈ ({v_u, y} : Finset (Fin K'.n)) := h1_eq ▸ (by simp)
            rcases Finset.mem_insert.mp hw_in with hw_vu | hwy
            · exact hVint_ne_vu w hw_Vint hw_vu
            · exact hy_ne_w (Finset.mem_singleton.mp hwy).symm
          have hpair_sub : ({flW, flY} : Finset _) ⊆ Flags.filter (fun fl =>
              ∀ j ∈ ({j₂, j₃} : Finset (Fin N)),
                simpOf j = fl.1 ∨ simpOf j = fl.2.1 ∨ simpOf j = fl.2.2) := by
            intro fl hfl_p
            simp only [Finset.mem_insert, Finset.mem_singleton] at hfl_p
            rcases hfl_p with rfl | rfl
            · refine Finset.mem_filter.mpr ⟨hflW_in, fun j hj => ?_⟩
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · right; left; rw [hj2_eq, he_eq_yw]
              · right; right; rw [Finset.mem_singleton.mp hj', hj3_eq]
            · refine Finset.mem_filter.mpr ⟨hflY_in, fun j hj => ?_⟩
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · right; left; rw [hj2_eq, he_eq_yw]
              · right; right; rw [Finset.mem_singleton.mp hj', hj3_eq]
          have hge2 := Finset.card_le_card hpair_sub
          rw [Finset.card_pair hfl_ne] at hge2
          omega
        refine ⟨j₂, j₃, t, y, w, ht, hy_Bu, hw_Vint, ?_, ?_, hj3_eq.trans hins_f, rfl⟩
        · rw [← hins_f]
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr hy_f
          · exact Or.inr hw_f
        · rw [hj2_eq, he_eq_yw]
    · rintro ⟨j₂, j₃, t, y, w, ht, hy_Bu, hw_Vint, hsub_t, hj2_eq, hj3_eq, rfl⟩
      have hvu_t : v_u ∈ zhTetFinset t := hsub_t (by simp)
      have hy_t : y ∈ zhTetFinset t := hsub_t (by simp)
      have hw_t : w ∈ zhTetFinset t := hsub_t (by simp)
      have hy_ne_vu : y ≠ v_u := hBu_ne_vu y hy_Bu
      have hw_ne_vu : w ≠ v_u := hVint_ne_vu w hw_Vint
      have hw_ne_y : w ≠ y := fun hEq => hVint_not_C1 w hw_Vint (hEq ▸ hBu_sub_C1 hy_Bu)
      let f := zhTetFinset t \ {v_u}
      have hf_in : f ∈ D_b := hDb_from_tet t ht hvu_t ⟨w, hw_t, hVint_sig w hw_Vint⟩
      have hins_f : insert v_u f = zhTetFinset t := hInsSdiff v_u (zhTetFinset t) hvu_t
      have hw_f : w ∈ f := Finset.mem_sdiff.mpr ⟨hw_t, Finset.notMem_singleton.mpr hw_ne_vu⟩
      have hy_f : y ∈ f := Finset.mem_sdiff.mpr ⟨hy_t, Finset.notMem_singleton.mpr hy_ne_vu⟩
      have hfl₀ := hFlagPack f hf_in w (Finset.mem_inter.mpr ⟨hw_f, hw_Vint⟩)
        y (Finset.mem_sdiff.mpr ⟨hy_f, Finset.notMem_singleton.mpr hw_ne_y.symm⟩)
      have hwy_eq : ({v_u, w, y} : Finset (Fin K'.n)) = {v_u, y, w} := hSet3Swap v_u w y
      let fl₀ := (({v_u, w} : Finset (Fin K'.n)), ({v_u, y, w} : Finset (Fin K'.n)), zhTetFinset t)
      have hfl₀_in : fl₀ ∈ Flags := by
        dsimp only [fl₀]; rwa [← hwy_eq, ← hins_f]
      obtain ⟨_, fc2, fc3⟩ := hFlagCards fl₀ hfl₀_in
      dsimp only [fl₀] at fc2 fc3
      have hc2 : (simpOf j₂).card = 3 := hj2_eq.symm ▸ fc2
      have hc3 : (simpOf j₃).card = 4 := hj3_eq.symm ▸ fc3
      have hj23_ne : j₂ ≠ j₃ := fun hEq => by rw [hEq] at hc2; omega
      have hs1 : ({v_u, w} : Finset (Fin K'.n)) ∈ S_sd :=
        (Finset.mem_product.mp (Finset.mem_filter.mp hfl₀_in).1).1
      let j₁ := fc1cSdEquiv K' ⟨{v_u, w}, hs1⟩
      have hτ_in : ({j₁, j₂, j₃} : Finset (Fin N)) ∈ L_lid :=
        (hLidTriIff _).mpr ⟨j₁, j₂, j₃, f, w, y, hf_in,
          Finset.mem_inter.mpr ⟨hw_f, hw_Vint⟩,
          Finset.mem_sdiff.mpr ⟨hy_f, Finset.notMem_singleton.mpr hw_ne_y.symm⟩,
          hjOf_spec _ hs1, hj2_eq.trans hwy_eq.symm, hj3_eq.trans hins_f.symm, rfl⟩
      have he_lid : ({j₂, j₃} : Finset (Fin N)) ∈ surf2Edges N L_lid :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hj23_ne, {j₁, j₂, j₃},
          hτ_in, hPairSub3_23 j₁ j₂ j₃⟩
      refine Finset.mem_filter.mpr ⟨he_lid, ?_⟩
      rw [hMultEqFlagCard]
      have hFilterSingle : Flags.filter (fun fl => ∀ j ∈ ({j₂, j₃} : Finset (Fin N)),
          simpOf j = fl.1 ∨ simpOf j = fl.2.1 ∨ simpOf j = fl.2.2) = {fl₀} := by
        ext fl
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hfl_in, hcond⟩
          obtain ⟨gc1, gc2, gc3⟩ := hFlagCards fl hfl_in
          have h2_eq : fl.2.1 = {v_u, y, w} := by
            rcases hcond j₂ (by simp) with h | h | h
            · exfalso; rw [h] at hc2; omega
            · exact h.symm.trans hj2_eq
            · exfalso; rw [h] at hc2; omega
          have h3_eq : fl.2.2 = zhTetFinset t := by
            rcases hcond j₃ (by simp) with h | h | h
            · exfalso; rw [h] at hc3; omega
            · exfalso; rw [h] at hc3; omega
            · exact h.symm.trans hj3_eq
          rcases (Finset.mem_filter.mp hfl_in).2 with ⟨_, hvu1, ⟨z, hz1, hzsgn⟩, h12_fl, _, _⟩
          change v_u ∈ fl.1 at hvu1
          change σ'_side z = sgn at hzsgn
          have hz_ne_vu : z ≠ v_u := fun hEq => hsgn_ne_zero (by rw [← hzsgn, hEq, hvu_sig0])
          have hz_in_2 : z ∈ ({v_u, y, w} : Finset (Fin K'.n)) := h2_eq ▸ h12_fl.subset hz1
          have hz_eq_w : z = w := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in_2
            rcases hz_in_2 with rfl | rfl | rfl
            · exact False.elim (hz_ne_vu rfl)
            · exfalso
              have hy_sig0 : σ'_side z = 0 := (hSigZeroIff z).mpr (hBu_sub_C1 hy_Bu)
              exact hsgn_ne_zero (hzsgn.symm.trans hy_sig0)
            · rfl
          have h1_eq : fl.1 = {v_u, w} := by
            rw [← hz_eq_w]; symm
            refine Finset.eq_of_subset_of_card_le (fun q hq => ?_)
              (by rw [gc1, Finset.card_pair hz_ne_vu.symm])
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact hvu1
            · exact (Finset.mem_singleton.mp hq') ▸ hz1
          exact Prod.ext h1_eq (Prod.ext h2_eq h3_eq)
        · rintro rfl
          refine ⟨hfl₀_in, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · right; left; exact hj2_eq
          · right; right; rw [Finset.mem_singleton.mp hj']; exact hj3_eq
      rw [hFilterSingle, Finset.card_singleton]

  
  
  
  have hConnOfHub : ∀ {M : ℕ} (V : Finset (Fin M)) (E : List (Finset (Fin M))) (q₀ : Fin M),
      q₀ ∈ V →
      (∀ q ∈ V, Relation.ReflTransGen (fun a c => ∃ s ∈ E, a ∈ s ∧ c ∈ s) q₀ q) →
      IsSimpleGraphConn V E := by
    intro M V E q₀ hq₀ hReach
    have hSymm : ∀ a c : Fin M,
        Relation.ReflTransGen (fun x y => ∃ s ∈ E, x ∈ s ∧ y ∈ s) a c →
        Relation.ReflTransGen (fun x y => ∃ s ∈ E, x ∈ s ∧ y ∈ s) c a := by
      intro a c h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨s, hs, hx, hy⟩
        exact Relation.ReflTransGen.head ⟨s, hs, hy, hx⟩ ih
    exact ⟨⟨q₀, hq₀⟩, fun u hu v hv => (hSymm q₀ u (hReach u hu)).trans (hReach v hv)⟩

  have hLinks : ∀ v ∈ surf2Verts N L_lid,
      let lkEdges := (L_lid.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges N L_lid, v ∈ e) →
        (lkVerts.filter (fun q => (lkEdges.filter (fun s => decide (q ∈ s))).length = 1)).card = 2 ∧
        ∀ q ∈ lkVerts,
          (lkEdges.filter (fun s => decide (q ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (q ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges N L_lid, v ∈ e) →
        ∀ q ∈ lkVerts, (lkEdges.filter (fun s => decide (q ∈ s))).length = 2) := by
    intro v hv_lid
    dsimp only
    let lkEdges := (L_lid.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
    have hAdjOfTri : ∀ τ ∈ L_lid, v ∈ τ → ∀ a ∈ τ, a ≠ v → ∀ c ∈ τ, c ≠ v →
        ∃ s ∈ lkEdges, a ∈ s ∧ c ∈ s := by
      intro τ hτ hv_τ a ha ha_ne c hc hc_ne
      refine ⟨τ \ {v}, List.mem_map.mpr ⟨τ, List.mem_filter.mpr ⟨hτ, decide_eq_true hv_τ⟩, rfl⟩,
        Finset.mem_sdiff.mpr ⟨ha, Finset.notMem_singleton.mpr ha_ne⟩,
        Finset.mem_sdiff.mpr ⟨hc, Finset.notMem_singleton.mpr hc_ne⟩⟩
    have hLkMemIff : ∀ q : Fin N, q ∈ lkVerts ↔ q ≠ v ∧ {v, q} ∈ surf2Edges N L_lid := by
      intro q
      simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
        List.mem_filter]
      constructor
      · rintro ⟨_, ⟨τ, ⟨hτ, hv_dec⟩, rfl⟩, hq_sdiff⟩
        have hv_τ : v ∈ τ := of_decide_eq_true hv_dec
        rcases Finset.mem_sdiff.mp hq_sdiff with ⟨hq_τ, hq_not_v⟩
        have hq_ne : q ≠ v := Finset.notMem_singleton.mp hq_not_v
        refine ⟨hq_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hq_ne.symm,
          τ, hτ, fun z hz => ?_⟩⟩
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hv_τ
        · exact (Finset.mem_singleton.mp hz') ▸ hq_τ
      · rintro ⟨hq_ne, he_lid⟩
        rcases (Finset.mem_filter.mp he_lid).2 with ⟨_, τ, hτ, hsub⟩
        exact ⟨τ \ {v}, ⟨τ, ⟨hτ, decide_eq_true (hsub (by simp))⟩, rfl⟩,
          Finset.mem_sdiff.mpr ⟨hsub (by simp), Finset.notMem_singleton.mpr hq_ne⟩⟩
    have hLkDegEq : ∀ q : Fin N, q ≠ v →
        (lkEdges.filter (fun s => decide (q ∈ s))).length =
          (L_lid.filter (fun τ => decide (({v, q} : Finset (Fin N)) ⊆ τ))).length := by
      intro q hq_ne
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro τ _
      simp only [Function.comp_apply]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hq_sdiff, hv_τ⟩ z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hv_τ
        · exact (Finset.mem_singleton.mp hz') ▸ (Finset.mem_sdiff.mp hq_sdiff).1
      · intro hsub
        exact ⟨Finset.mem_sdiff.mpr ⟨hsub (by simp), Finset.notMem_singleton.mpr hq_ne⟩,
          hsub (by simp)⟩

    
    have hLkConn : IsSimpleGraphConn lkVerts lkEdges := by
      rcases (hVertBasic v hv_lid).2 with hc2 | hc3 | hc4
      · 
        obtain ⟨w, hw_Vint, hv_eq⟩ := (hVert2Iff (simpOf v)).mp ⟨v, hv_lid, hc2, rfl⟩
        obtain ⟨t_vu, ht_vu, hvu_tvu⟩ := hVertInTet v_u
        have hne_inter : (zhTetFinset t_vu ∩ C'₁).Nonempty :=
          ⟨v_u, Finset.mem_inter.mpr ⟨hvu_tvu, hvu_in_C1⟩⟩
        have hNoBdry_vu_vert : ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → v_u ∉ f_b :=
          hNoBdryTouch t_vu ht_vu hne_inter v_u hvu_tvu
        let lkTris := (K'.tets.filter (fun t => decide (v_u ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v_u})
        have hClosedLk : IsClosedCombSurf2 K'.n lkTris :=
          ((hManLinks v_u).1 hNoBdry_vu_vert).1
        have hLkTriInDb : ∀ f ∈ lkTris, w ∈ f → f ∈ D_b := by
          intro f hf hw_f
          rcases List.mem_map.mp hf with ⟨t, ht_filt, rfl⟩
          have ht : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
          have hvu_t : v_u ∈ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_filt).2
          exact hDb_from_tet t ht hvu_t
            ⟨w, (Finset.mem_sdiff.mp hw_f).1, hVint_sig w hw_Vint⟩
        have hw_lkVert : w ∈ surf2Verts K'.n lkTris := by
          obtain ⟨_, _, f₀, hf₀, hw_f₀⟩ := (hVint_iff w).mp hw_Vint
          obtain ⟨t₀, ht₀, hvu_t₀, hins₀⟩ := hDb_to_tet f₀ hf₀
          have hf₀_eq : f₀ = zhTetFinset t₀ \ {v_u} := by
            rw [← hins₀, hSdiffIns v_u f₀ (hDb_tri f₀ hf₀).2.1]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, ?_, hw_f₀⟩
          rw [hf₀_eq]
          exact List.mem_map.mpr ⟨t₀, List.mem_filter.mpr ⟨ht₀, decide_eq_true hvu_t₀⟩, rfl⟩
        let E_w := (lkTris.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
        let V_w := Finset.univ.filter (fun x => ∃ s ∈ E_w, x ∈ s)
        have hConn_w : IsSimpleGraphConn V_w E_w := (hClosedLk.2.2.2.2 w hw_lkVert).1
        have hVw_gives_j : ∀ x ∈ V_w, ∃ j_x ∈ lkVerts, simpOf j_x = {v_u, w, x} := by
          intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨_, h_map, hx_sdiff⟩
          rcases List.mem_map.mp h_map with ⟨f, hf_filt, rfl⟩
          have hf_lk : f ∈ lkTris := (List.mem_filter.mp hf_filt).1
          have hw_f : w ∈ f := of_decide_eq_true (List.mem_filter.mp hf_filt).2
          have hf_Db : f ∈ D_b := hLkTriInDb f hf_lk hw_f
          have hfl := hFlagPack f hf_Db w (Finset.mem_inter.mpr ⟨hw_f, hw_Vint⟩) x hx_sdiff
          obtain ⟨fc1, fc2, _⟩ := hFlagCards _ hfl
          dsimp at fc1 fc2
          have hs2 : ({v_u, w, x} : Finset (Fin K'.n)) ∈ S_sd :=
            (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hfl).1).2).1
          let j_x := fc1cSdEquiv K' ⟨{v_u, w, x}, hs2⟩
          have hτ_in : mkTri ⟨_, hfl⟩ ∈ L_lid :=
            List.mem_map.mpr ⟨⟨_, hfl⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
          have hv_in_τ : v ∈ mkTri ⟨_, hfl⟩ :=
            (hMkTri_mem_iff ⟨_, hfl⟩ v).mpr (Or.inl hv_eq)
          have hjx_in_τ : j_x ∈ mkTri ⟨_, hfl⟩ := by simp [mkTri, j_x]
          have hjx_ne_v : j_x ≠ v := fun hEq => by
            have := congrArg (fun j => (simpOf j).card) hEq
            rw [hjOf_spec] at this; omega
          have ⟨s_lk, hs_lk, hjx_s, _⟩ := hAdjOfTri _ hτ_in hv_in_τ j_x hjx_in_τ hjx_ne_v j_x hjx_in_τ hjx_ne_v
          exact ⟨j_x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s_lk, hs_lk, hjx_s⟩,
            hjOf_spec _ hs2⟩
        obtain ⟨x₀, hx₀⟩ := hConn_w.1
        obtain ⟨q₀, hq₀_in, hq₀_simp⟩ := hVw_gives_j x₀ hx₀
        have hReachCard3 : ∀ x ∈ V_w, ∀ j_x : Fin N, simpOf j_x = {v_u, w, x} →
            Relation.ReflTransGen (fun a c => ∃ s ∈ lkEdges, a ∈ s ∧ c ∈ s) q₀ j_x := by
          intro x hx
          have hWalk := hConn_w.2 x₀ hx₀ x hx
          induction hWalk with
          | refl =>
            intro j_x hj_x
            have heq : q₀ = j_x := hSimpOf_inj (hq₀_simp.trans hj_x.symm)
            exact heq ▸ Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            rename_i y z _
            rcases hstep with ⟨_, h_map, hy_sdiff, hz_sdiff⟩
            rcases List.mem_map.mp h_map with ⟨f, hf_filt, rfl⟩
            have hf_Db : f ∈ D_b := hLkTriInDb f (List.mem_filter.mp hf_filt).1
              (of_decide_eq_true (List.mem_filter.mp hf_filt).2)
            have hw_f : w ∈ f := of_decide_eq_true (List.mem_filter.mp hf_filt).2
            have hy_Vw : y ∈ V_w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {w},
              List.mem_map.mpr ⟨f, hf_filt, rfl⟩, hy_sdiff⟩
            obtain ⟨j_y, _, hj_y_simp⟩ := hVw_gives_j y hy_Vw
            intro j_z hj_z_simp
            have hfl_y := hFlagPack f hf_Db w (Finset.mem_inter.mpr ⟨hw_f, hw_Vint⟩) y hy_sdiff
            have hfl_z := hFlagPack f hf_Db w (Finset.mem_inter.mpr ⟨hw_f, hw_Vint⟩) z hz_sdiff
            have hs3 : insert v_u f ∈ S_sd :=
              (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hfl_y).1).2).2
            let j_f := fc1cSdEquiv K' ⟨insert v_u f, hs3⟩
            have hjf_card : (simpOf j_f).card = 4 := by
              rw [hjOf_spec]; exact (hFlagCards _ hfl_y).2.2
            have hjf_ne_v : j_f ≠ v := fun hEq => by rw [hEq] at hjf_card; omega
            have hjy_ne_v : j_y ≠ v := fun hEq => by
              have := (hFlagCards _ hfl_y).2.1; dsimp at this
              rw [← hj_y_simp, hEq] at this; omega
            have hjz_ne_v : j_z ≠ v := fun hEq => by
              have := (hFlagCards _ hfl_z).2.1; dsimp at this
              rw [← hj_z_simp, hEq] at this; omega
            have hτ_y : ({v, j_y, j_f} : Finset (Fin N)) ∈ L_lid :=
              (hLidTriIff _).mpr ⟨v, j_y, j_f, f, w, y, hf_Db,
                Finset.mem_inter.mpr ⟨hw_f, hw_Vint⟩, hy_sdiff,
                hv_eq, hj_y_simp, hjOf_spec _ hs3, rfl⟩
            have hτ_z : ({v, j_z, j_f} : Finset (Fin N)) ∈ L_lid :=
              (hLidTriIff _).mpr ⟨v, j_z, j_f, f, w, z, hf_Db,
                Finset.mem_inter.mpr ⟨hw_f, hw_Vint⟩, hz_sdiff,
                hv_eq, hj_z_simp, hjOf_spec _ hs3, rfl⟩
            have hstep1 := hAdjOfTri _ hτ_y (by simp) j_y (by simp) hjy_ne_v j_f (by simp) hjf_ne_v
            have hstep2 := hAdjOfTri _ hτ_z (by simp) j_f (by simp) hjf_ne_v j_z (by simp) hjz_ne_v
            exact ((ih hy_Vw j_y hj_y_simp).tail hstep1).tail hstep2
        refine hConnOfHub lkVerts lkEdges q₀ hq₀_in (fun q hq => ?_)
        rcases (Finset.mem_filter.mp hq).2 with ⟨_, h_map, hq_sdiff⟩
        rcases List.mem_map.mp h_map with ⟨τ, hτ_filt, rfl⟩
        have hτ : τ ∈ L_lid := (List.mem_filter.mp hτ_filt).1
        have hv_τ : v ∈ τ := of_decide_eq_true (List.mem_filter.mp hτ_filt).2
        rcases Finset.mem_sdiff.mp hq_sdiff with ⟨hq_τ, hq_not_v⟩
        have hq_ne_v : q ≠ v := Finset.notMem_singleton.mp hq_not_v
        obtain ⟨j₁, j₂, j₃, f, w', x, hf, hw', hx, hj1, hj2, hj3, rfl⟩ := (hLidTriIff τ).mp hτ
        have hfl := hFlagPack f hf w' hw' x hx
        obtain ⟨_, fc2, fc3⟩ := hFlagCards _ hfl
        dsimp at fc2 fc3
        have hv_eq_j1 : v = j₁ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_τ
          rcases hv_τ with rfl | rfl | rfl
          · rfl
          · exfalso; rw [hj2] at hc2; omega
          · exfalso; rw [hj3] at hc2; omega
        have hw'_eq_w : w' = w := by
          have hpair : ({v_u, w} : Finset (Fin K'.n)) = {v_u, w'} := hv_eq.symm.trans (hv_eq_j1 ▸ hj1)
          have hw'_in : w' ∈ ({v_u, w} : Finset (Fin K'.n)) := hpair.symm ▸ (by simp)
          rcases Finset.mem_insert.mp hw'_in with hw'_vu | hw'_w
          · exact False.elim (hVint_ne_vu w' (Finset.mem_inter.mp hw').2 hw'_vu)
          · exact Finset.mem_singleton.mp hw'_w
        subst w'
        obtain ⟨t_f, ht_f, hvu_tf, hins_tf⟩ := hDb_to_tet f hf
        have hf_eq : f = zhTetFinset t_f \ {v_u} := by
          rw [← hins_tf, hSdiffIns v_u f (hDb_tri f hf).2.1]
        have hf_lk : f ∈ lkTris := by
          rw [hf_eq]
          exact List.mem_map.mpr ⟨t_f, List.mem_filter.mpr ⟨ht_f, decide_eq_true hvu_tf⟩, rfl⟩
        have hx_Vw : x ∈ V_w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {w},
          List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_lk, decide_eq_true (Finset.mem_inter.mp hw').1⟩, rfl⟩, hx⟩
        have hq0_j2 := hReachCard3 x hx_Vw j₂ hj2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_τ
        rcases hq_τ with rfl | rfl | rfl
        · exact False.elim (hq_ne_v hv_eq_j1.symm)
        · exact hq0_j2
        · have hj2_ne_v : j₂ ≠ v := fun hEq => by rw [← hEq, hj2] at hc2; omega
          exact hq0_j2.tail (hAdjOfTri _ hτ hv_τ j₂ (by simp) hj2_ne_v q (by simp) hq_ne_v)

      · 
        obtain ⟨e, he_sdiff, hv_eq⟩ := (hVert3Iff (simpOf v)).mp ⟨v, hv_lid, hc3, rfl⟩
        rcases Finset.mem_sdiff.mp he_sdiff with ⟨he_ED, he_not_BE⟩
        rcases (Finset.mem_filter.mp he_ED).2 with ⟨he_card, f₁, hf₁, he_sub_f₁⟩
        have he_not_Bu : ¬ (e ⊆ B_u) := fun hsub => he_not_BE ((hED_dich e he_ED).1.mp hsub)
        have hex_w₀ : ∃ w₀ ∈ e, w₀ ∉ B_u := by
          by_contra hAll; push Not at hAll; exact he_not_Bu hAll
        rcases hex_w₀ with ⟨w₀, hw₀_e, hw₀_not_Bu⟩
        have hw₀_f₁ : w₀ ∈ f₁ := he_sub_f₁ hw₀_e
        have hw₀_Vint : w₀ ∈ V_int := Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁, hw₀_f₁⟩, hw₀_not_Bu⟩
        have hd1 : (e \ {w₀}).card = 1 := by
          rw [hCardSdiff (Finset.singleton_subset_iff.mpr hw₀_e), he_card, Finset.card_singleton]
        obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hd1
        have hx₀_sdiff_e : x₀ ∈ e \ {w₀} := hx₀_eq ▸ Finset.mem_singleton_self x₀
        have hx₀_sdiff_f₁ : x₀ ∈ f₁ \ {w₀} := Finset.mem_sdiff.mpr
          ⟨he_sub_f₁ (Finset.mem_sdiff.mp hx₀_sdiff_e).1, (Finset.mem_sdiff.mp hx₀_sdiff_e).2⟩
        have he_eq_w₀x₀ : e = {w₀, x₀} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz
            by_cases hzw : z = w₀
            · exact Or.inl hzw
            · have hzs : z ∈ e \ {w₀} := Finset.mem_sdiff.mpr ⟨hz, Finset.notMem_singleton.mpr hzw⟩
              rw [hx₀_eq, Finset.mem_singleton] at hzs; exact Or.inr hzs
          · rintro (rfl | rfl)
            · exact hw₀_e
            · exact (Finset.mem_sdiff.mp hx₀_sdiff_e).1
        have hfl₁ := hFlagPack f₁ hf₁ w₀ (Finset.mem_inter.mpr ⟨hw₀_f₁, hw₀_Vint⟩) x₀ hx₀_sdiff_f₁
        have hs1₀ : ({v_u, w₀} : Finset (Fin K'.n)) ∈ S_sd :=
          (Finset.mem_product.mp (Finset.mem_filter.mp hfl₁).1).1
        have hs3₁ : insert v_u f₁ ∈ S_sd :=
          (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hfl₁).1).2).2
        let q₀ := fc1cSdEquiv K' ⟨{v_u, w₀}, hs1₀⟩
        let b₁ := fc1cSdEquiv K' ⟨insert v_u f₁, hs3₁⟩
        have hq₀_card : (simpOf q₀).card = 2 := by
          dsimp only [q₀]; rw [hjOf_spec]; exact (hFlagCards _ hfl₁).1
        have hq₀_ne_v : q₀ ≠ v := fun hEq => by rw [hEq] at hq₀_card; omega
        have hb₁_card : (simpOf b₁).card = 4 := by
          dsimp only [b₁]; rw [hjOf_spec]; exact (hFlagCards _ hfl₁).2.2
        have hb₁_ne_v : b₁ ≠ v := fun hEq => by rw [hEq] at hb₁_card; omega
        have hτ₁ : ({q₀, v, b₁} : Finset (Fin N)) ∈ L_lid :=
          (hLidTriIff _).mpr ⟨q₀, v, b₁, f₁, w₀, x₀, hf₁,
            Finset.mem_inter.mpr ⟨hw₀_f₁, hw₀_Vint⟩, hx₀_sdiff_f₁,
            hjOf_spec _ hs1₀, hv_eq.trans (by rw [he_eq_w₀x₀]), hjOf_spec _ hs3₁, rfl⟩
        have hadj_q0_b1 := hAdjOfTri _ hτ₁ (by simp) q₀ (by simp) hq₀_ne_v b₁ (by simp) hb₁_ne_v
        have hq₀_in : q₀ ∈ lkVerts := by
          rcases hadj_q0_b1 with ⟨s, hs, hq₀_s, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hq₀_s⟩
        refine hConnOfHub lkVerts lkEdges q₀ hq₀_in (fun q hq => ?_)
        rcases (Finset.mem_filter.mp hq).2 with ⟨_, h_map, hq_sdiff⟩
        rcases List.mem_map.mp h_map with ⟨τ, hτ_filt, rfl⟩
        have hτ : τ ∈ L_lid := (List.mem_filter.mp hτ_filt).1
        have hv_τ : v ∈ τ := of_decide_eq_true (List.mem_filter.mp hτ_filt).2
        rcases Finset.mem_sdiff.mp hq_sdiff with ⟨hq_τ, hq_not_v⟩
        have hq_ne_v : q ≠ v := Finset.notMem_singleton.mp hq_not_v
        obtain ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩ := (hLidTriIff τ).mp hτ
        have hfl := hFlagPack f hf w hw x hx
        obtain ⟨fc1, _, fc3⟩ := hFlagCards _ hfl
        dsimp at fc1 fc3
        have hv_eq_j2 : v = j₂ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_τ
          rcases hv_τ with rfl | rfl | rfl
          · exfalso; rw [hj1] at hc3; omega
          · rfl
          · exfalso; rw [hj3] at hc3; omega
        have he_eq_wx : e = {w, x} := by
          have hins_eq : insert v_u e = {v_u, w, x} := hv_eq.symm.trans (hv_eq_j2 ▸ hj2)
          have hvu_not_e : v_u ∉ e := fun hmem => (hDb_tri f₁ hf₁).2.1 (he_sub_f₁ hmem)
          have hvu_not_wx : v_u ∉ ({w, x} : Finset (Fin K'.n)) := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with rfl | hx'
            · exact (hDb_tri f hf).2.1 (Finset.mem_inter.mp hw).1
            · have hux : v_u = x := Finset.mem_singleton.mp hx'
              have hxin : x ∈ f := (Finset.mem_sdiff.mp hx).1
              rw [← hux] at hxin
              exact (hDb_tri f hf).2.1 hxin
          calc e = (insert v_u e) \ {v_u} := (hSdiffIns v_u e hvu_not_e).symm
            _ = ({v_u, w, x} : Finset (Fin K'.n)) \ {v_u} := by rw [hins_eq]
            _ = {w, x} := hSdiffIns v_u {w, x} hvu_not_wx
        have he_sub_f : e ⊆ f := by
          rw [he_eq_wx]
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact (Finset.mem_inter.mp hw).1
          · exact (Finset.mem_singleton.mp hz') ▸ (Finset.mem_sdiff.mp hx).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_τ
        rcases hq_τ with rfl | rfl | rfl
        · 
          have hw_e : w ∈ e := he_eq_wx ▸ (by simp)
          have hw_f₁ : w ∈ f₁ := he_sub_f₁ hw_e
          have hx_f₁_sdiff : x ∈ f₁ \ {w} := Finset.mem_sdiff.mpr
            ⟨he_sub_f₁ (he_eq_wx ▸ (by simp)), (Finset.mem_sdiff.mp hx).2⟩
          have hτ_b1 : ({q, v, b₁} : Finset (Fin N)) ∈ L_lid :=
            (hLidTriIff _).mpr ⟨q, v, b₁, f₁, w, x, hf₁,
              Finset.mem_inter.mpr ⟨hw_f₁, (Finset.mem_inter.mp hw).2⟩, hx_f₁_sdiff,
              hj1, hv_eq_j2 ▸ hj2, hjOf_spec _ hs3₁, rfl⟩
          exact (Relation.ReflTransGen.single hadj_q0_b1).tail
            (hAdjOfTri _ hτ_b1 (by simp) b₁ (by simp) hb₁_ne_v q (by simp) hq_ne_v)
        · exact False.elim (hq_ne_v hv_eq_j2.symm)
        · 
          have hw₀_f : w₀ ∈ f := he_sub_f hw₀_e
          have hx₀_f_sdiff : x₀ ∈ f \ {w₀} := Finset.mem_sdiff.mpr
            ⟨he_sub_f (Finset.mem_sdiff.mp hx₀_sdiff_e).1, (Finset.mem_sdiff.mp hx₀_sdiff_e).2⟩
          have hτ_q0 : ({q₀, v, q} : Finset (Fin N)) ∈ L_lid :=
            (hLidTriIff _).mpr ⟨q₀, v, q, f, w₀, x₀, hf,
              Finset.mem_inter.mpr ⟨hw₀_f, hw₀_Vint⟩, hx₀_f_sdiff,
              hjOf_spec _ hs1₀, hv_eq.trans (by rw [he_eq_w₀x₀]), hj3, rfl⟩
          exact Relation.ReflTransGen.single
            (hAdjOfTri _ hτ_q0 (by simp) q₀ (by simp) hq₀_ne_v q (by simp) hq_ne_v)

      · 
        obtain ⟨f, hf, hv_eq⟩ := (hVert4Iff (simpOf v)).mp ⟨v, hv_lid, hc4, rfl⟩
        have hf_not_C1 : ¬ (f ⊆ C'₁) := (hDb_tri f hf).2.2.1
        have hex_w₀ : ∃ w₀ ∈ f, w₀ ∉ C'₁ := by
          by_contra hAll; push Not at hAll; exact hf_not_C1 hAll
        rcases hex_w₀ with ⟨w₀, hw₀_f, hw₀_not_C1⟩
        have hw₀_Vint : w₀ ∈ V_int := Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hw₀_f⟩,
            fun hwB => hw₀_not_C1 (hBu_sub_C1 hwB)⟩
        have hdiff_pos : 0 < (f \ {w₀}).card := by
          rw [hCardSdiff (Finset.singleton_subset_iff.mpr hw₀_f), (hDb_tri f hf).1,
              Finset.card_singleton]; omega
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hdiff_pos
        have hfl₀ := hFlagPack f hf w₀ (Finset.mem_inter.mpr ⟨hw₀_f, hw₀_Vint⟩) x₀ hx₀
        have hs1₀ : ({v_u, w₀} : Finset (Fin K'.n)) ∈ S_sd :=
          (Finset.mem_product.mp (Finset.mem_filter.mp hfl₀).1).1
        have hs2₀ : ({v_u, w₀, x₀} : Finset (Fin K'.n)) ∈ S_sd :=
          (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hfl₀).1).2).1
        let q₀ := fc1cSdEquiv K' ⟨{v_u, w₀}, hs1₀⟩
        let m₀ := fc1cSdEquiv K' ⟨{v_u, w₀, x₀}, hs2₀⟩
        have hq₀_card : (simpOf q₀).card = 2 := by
          dsimp only [q₀]; rw [hjOf_spec]; exact (hFlagCards _ hfl₀).1
        have hq₀_ne_v : q₀ ≠ v := fun hEq => by rw [hEq] at hq₀_card; omega
        have hm₀_card : (simpOf m₀).card = 3 := by
          dsimp only [m₀]; rw [hjOf_spec]; exact (hFlagCards _ hfl₀).2.1
        have hm₀_ne_v : m₀ ≠ v := fun hEq => by rw [hEq] at hm₀_card; omega
        have hτ₀ : ({q₀, m₀, v} : Finset (Fin N)) ∈ L_lid :=
          (hLidTriIff _).mpr ⟨q₀, m₀, v, f, w₀, x₀, hf,
            Finset.mem_inter.mpr ⟨hw₀_f, hw₀_Vint⟩, hx₀,
            hjOf_spec _ hs1₀, hjOf_spec _ hs2₀, hv_eq, rfl⟩
        have hq₀_in : q₀ ∈ lkVerts := by
          rcases hAdjOfTri _ hτ₀ (by simp) q₀ (by simp) hq₀_ne_v m₀ (by simp) hm₀_ne_v with ⟨s, hs, hq₀_s, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hq₀_s⟩
        refine hConnOfHub lkVerts lkEdges q₀ hq₀_in (fun q hq => ?_)
        rcases (Finset.mem_filter.mp hq).2 with ⟨_, h_map, hq_sdiff⟩
        rcases List.mem_map.mp h_map with ⟨τ, hτ_filt, rfl⟩
        have hτ : τ ∈ L_lid := (List.mem_filter.mp hτ_filt).1
        have hv_τ : v ∈ τ := of_decide_eq_true (List.mem_filter.mp hτ_filt).2
        rcases Finset.mem_sdiff.mp hq_sdiff with ⟨hq_τ, hq_not_v⟩
        have hq_ne_v : q ≠ v := Finset.notMem_singleton.mp hq_not_v
        obtain ⟨j₁, j₂, j₃, f', w, x, hf', hw, hx, hj1, hj2, hj3, rfl⟩ := (hLidTriIff τ).mp hτ
        have hfl := hFlagPack f' hf' w hw x hx
        obtain ⟨fc1, fc2, _⟩ := hFlagCards _ hfl
        dsimp at fc1 fc2
        have hv_eq_j3 : v = j₃ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_τ
          rcases hv_τ with rfl | rfl | rfl
          · exfalso; rw [hj1] at hc4; omega
          · exfalso; rw [hj2] at hc4; omega
          · rfl
        have hf'_eq_f : f' = f := by
          have hins_eq : insert v_u f = insert v_u f' := hv_eq.symm.trans (hv_eq_j3 ▸ hj3)
          calc f' = (insert v_u f') \ {v_u} := (hSdiffIns v_u f' (hDb_tri f' hf').2.1).symm
            _ = (insert v_u f) \ {v_u} := by rw [← hins_eq]
            _ = f := hSdiffIns v_u f (hDb_tri f hf).2.1
        subst f'
        have hq0_j1 : Relation.ReflTransGen (fun a c => ∃ s ∈ lkEdges, a ∈ s ∧ c ∈ s) q₀ j₁ := by
          by_cases hww : w = w₀
          · have heq : q₀ = j₁ := hSimpOf_inj ((hjOf_spec _ hs1₀).trans (hww ▸ hj1.symm))
            exact heq ▸ Relation.ReflTransGen.refl
          · have hw_sdiff : w ∈ f \ {w₀} := Finset.mem_sdiff.mpr
              ⟨(Finset.mem_inter.mp hw).1, Finset.notMem_singleton.mpr hww⟩
            have hw₀_sdiff : w₀ ∈ f \ {w} := Finset.mem_sdiff.mpr
              ⟨hw₀_f, Finset.notMem_singleton.mpr (Ne.symm hww)⟩
            have hfl_a := hFlagPack f hf w₀ (Finset.mem_inter.mpr ⟨hw₀_f, hw₀_Vint⟩) w hw_sdiff
            have hs2_m : ({v_u, w₀, w} : Finset (Fin K'.n)) ∈ S_sd :=
              (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hfl_a).1).2).1
            let m := fc1cSdEquiv K' ⟨{v_u, w₀, w}, hs2_m⟩
            have hm_card : (simpOf m).card = 3 := by
              dsimp only [m]; rw [hjOf_spec]; exact (hFlagCards _ hfl_a).2.1
            have hm_ne_v : m ≠ v := fun hEq => by rw [hEq] at hm_card; omega
            have hj1_ne_v : j₁ ≠ v := fun hEq => by rw [← hEq, hj1] at hc4; omega
            have hswap : ({v_u, w₀, w} : Finset (Fin K'.n)) = {v_u, w, w₀} := hSet3Swap v_u w₀ w
            have hτ_a : ({q₀, m, v} : Finset (Fin N)) ∈ L_lid :=
              (hLidTriIff _).mpr ⟨q₀, m, v, f, w₀, w, hf,
                Finset.mem_inter.mpr ⟨hw₀_f, hw₀_Vint⟩, hw_sdiff,
                hjOf_spec _ hs1₀, hjOf_spec _ hs2_m, hv_eq, rfl⟩
            have hτ_b : ({j₁, m, v} : Finset (Fin N)) ∈ L_lid :=
              (hLidTriIff _).mpr ⟨j₁, m, v, f, w, w₀, hf, hw, hw₀_sdiff,
                hj1, (hjOf_spec _ hs2_m).trans hswap, hv_eq, rfl⟩
            exact (Relation.ReflTransGen.single
              (hAdjOfTri _ hτ_a (by simp) q₀ (by simp) hq₀_ne_v m (by simp) hm_ne_v)).tail
              (hAdjOfTri _ hτ_b (by simp) m (by simp) hm_ne_v j₁ (by simp) hj1_ne_v)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_τ
        rcases hq_τ with rfl | rfl | rfl
        · exact hq0_j1
        · have hj1_ne_v : j₁ ≠ v := fun hEq => by rw [← hEq, hj1] at hc4; omega
          exact hq0_j1.tail (hAdjOfTri _ hτ hv_τ j₁ (by simp) hj1_ne_v q (by simp) hq_ne_v)
        · exact False.elim (hq_ne_v hv_eq_j3.symm)

    refine ⟨hLkConn, ?_, ?_⟩
    · 
      rintro ⟨e₀, he₀_bdry, hv_e₀⟩
      refine ⟨?_, fun q hq => ?_⟩
      · have hSdeg1_eq : lkVerts.filter (fun q => (lkEdges.filter (fun s => decide (q ∈ s))).length = 1) =
            Finset.univ.filter (fun q => ({v, q} : Finset (Fin N)) ∈ surf2BdryEdges N L_lid) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hq_lk, hdeg1⟩
            rcases (hLkMemIff q).mp hq_lk with ⟨hq_ne, he_lid⟩
            rw [hLkDegEq q hq_ne] at hdeg1
            exact Finset.mem_filter.mpr ⟨he_lid, hdeg1⟩
          · intro hbdry
            rcases Finset.mem_filter.mp hbdry with ⟨he_lid, hlen1⟩
            have hq_ne : q ≠ v := by
              intro hqv
              rw [hqv] at he_lid
              have hc2 : ({v, v} : Finset (Fin N)).card = 2 := (Finset.mem_filter.mp he_lid).2.1
              simp at hc2
            exact ⟨(hLkMemIff q).mpr ⟨hq_ne, he_lid⟩, (hLkDegEq q hq_ne).trans hlen1⟩
        rw [hSdeg1_eq]
        obtain ⟨j₂₀, j₃₀, t₀, y₀, w₀, ht₀, hy₀_Bu, hw₀_Vint, hsub₀, hj2₀_eq, hj3₀_eq, rfl⟩ :=
          (hBdryEdgesIff e₀).mp he₀_bdry
        have hvu_t₀ : v_u ∈ zhTetFinset t₀ := hsub₀ (by simp)
        have hy₀_ne_vu : y₀ ≠ v_u := hBu_ne_vu y₀ hy₀_Bu
        have hw₀_ne_vu : w₀ ≠ v_u := hVint_ne_vu w₀ hw₀_Vint
        have hw₀_ne_y₀ : w₀ ≠ y₀ := fun hEq => hVint_not_C1 w₀ hw₀_Vint (hEq ▸ hBu_sub_C1 hy₀_Bu)
        have hc_j2₀ : (simpOf j₂₀).card = 3 := by
          rw [hj2₀_eq, Finset.card_insert_of_notMem (by simp [hy₀_ne_vu.symm, hw₀_ne_vu.symm]),
              Finset.card_pair hw₀_ne_y₀.symm]
        have hc_j3₀ : (simpOf j₃₀).card = 4 := hj3₀_eq.symm ▸ hTetCard4 t₀ ht₀
        rcases Finset.mem_insert.mp hv_e₀ with rfl | hv_j3
        · 
          let T_v := K'.tets.filter (fun t => decide (simpOf v ⊆ zhTetFinset t))
          have hTv_len : T_v.length = 2 :=
            hNoBdry_vu (simpOf v) t₀ ht₀ hc_j2₀ (hj2₀_eq ▸ (by simp)) (hj2₀_eq ▸ hsub₀)
          have hTv_map_nd : (T_v.map zhTetFinset).Nodup :=
            hTetSetNodup.sublist ((List.filter_sublist).map zhTetFinset)
          have hTv_card : (T_v.map zhTetFinset).toFinset.card = 2 := by
            rw [List.toFinset_card_of_nodup hTv_map_nd, List.length_map, hTv_len]
          rw [← hTv_card]
          refine Finset.card_bij (fun q _ => simpOf q) ?_ ?_ ?_
          · intro q hq
            have hbdry_q := (Finset.mem_filter.mp hq).2
            obtain ⟨j₂, j₃, t, y, w, ht, hy, hw, hsub_t, hj2_eq, hj3_eq, hpair⟩ :=
              (hBdryEdgesIff {v, q}).mp hbdry_q
            have hy_ne_vu : y ≠ v_u := hBu_ne_vu y hy
            have hw_ne_vu : w ≠ v_u := hVint_ne_vu w hw
            have hw_ne_y : w ≠ y := fun hEq => hVint_not_C1 w hw (hEq ▸ hBu_sub_C1 hy)
            have hc2' : (simpOf j₂).card = 3 := by
              rw [hj2_eq, Finset.card_insert_of_notMem (by simp [hy_ne_vu.symm, hw_ne_vu.symm]),
                  Finset.card_pair hw_ne_y.symm]
            have hc3' : (simpOf j₃).card = 4 := hj3_eq.symm ▸ hTetCard4 t ht
            have hv_eq_j2 : v = j₂ := by
              have hv_in : v ∈ ({j₂, j₃} : Finset (Fin N)) := hpair ▸ (by simp)
              rcases Finset.mem_insert.mp hv_in with rfl | hv'
              · rfl
              · exfalso; rw [Finset.mem_singleton.mp hv'] at hc_j2₀; omega
            have hq_eq_j3 : q = j₃ := by
              have hq_in : q ∈ ({j₂, j₃} : Finset (Fin N)) := hpair ▸ (by simp)
              rcases Finset.mem_insert.mp hq_in with hq_j2 | hq_j3
              · exfalso
                have he_card : ({v, q} : Finset (Fin N)).card = 2 :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hbdry_q).1).2.1
                rw [hv_eq_j2, hq_j2] at he_card; simp at he_card
              · exact Finset.mem_singleton.mp hq_j3
            rw [List.mem_toFinset]
            refine List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true ?_⟩,
              (hq_eq_j3 ▸ hj3_eq).symm⟩
            rw [hv_eq_j2, hj2_eq]; exact hsub_t
          · intro q₁ _ q₂ _ hEq; exact hSimpOf_inj hEq
          · intro s₃ hs₃
            rw [List.mem_toFinset] at hs₃
            rcases List.mem_map.mp hs₃ with ⟨t, ht_filt, rfl⟩
            have ht : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
            have hsub_t : simpOf v ⊆ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_filt).2
            have hs3_sd : zhTetFinset t ∈ S_sd := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨v_u, hsub_t (hj2₀_eq ▸ (by simp))⟩, t, ht, Finset.Subset.rfl⟩
            let q := fc1cSdEquiv K' ⟨zhTetFinset t, hs3_sd⟩
            refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hBdryEdgesIff _).mpr
              ⟨v, q, t, y₀, w₀, ht, hy₀_Bu, hw₀_Vint, hj2₀_eq ▸ hsub_t, hj2₀_eq,
                hjOf_spec _ hs3_sd, rfl⟩⟩, hjOf_spec _ hs3_sd⟩
        · 
          have hv_eq_j3₀ : v = j₃₀ := Finset.mem_singleton.mp hv_j3
          subst j₃₀
          let f := zhTetFinset t₀ \ {v_u}
          have hf_Db : f ∈ D_b := hDb_from_tet t₀ ht₀ hvu_t₀
            ⟨w₀, hsub₀ (by simp), hVint_sig w₀ hw₀_Vint⟩
          have hf_card : f.card = 3 := (hDb_tri f hf_Db).1
          have hvu_not_f : v_u ∉ f := (hDb_tri f hf_Db).2.1
          have hf_sub_VD : f ⊆ V_D := fun z hz =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_Db, hz⟩
          have hf_union : (f ∩ B_u) ∪ (f ∩ V_int) = f := by
            rw [← Finset.inter_union_distrib_left, hVD_union]
            exact Finset.inter_eq_left.mpr hf_sub_VD
          have hf_disj : Disjoint (f ∩ B_u) (f ∩ V_int) :=
            hDisj_Bu_Vint.mono Finset.inter_subset_right Finset.inter_subset_right
          have hsum3 : (f ∩ B_u).card + (f ∩ V_int).card = 3 := by
            rw [← Finset.card_union_of_disjoint hf_disj, hf_union, hf_card]
          have hy₀_fBu : y₀ ∈ f ∩ B_u := Finset.mem_inter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hsub₀ (by simp), Finset.notMem_singleton.mpr hy₀_ne_vu⟩, hy₀_Bu⟩
          have hw₀_fVint : w₀ ∈ f ∩ V_int := Finset.mem_inter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hsub₀ (by simp), Finset.notMem_singleton.mpr hw₀_ne_vu⟩, hw₀_Vint⟩
          have hpos_a : 1 ≤ (f ∩ B_u).card := Finset.card_pos.mpr ⟨y₀, hy₀_fBu⟩
          have hpos_c : 1 ≤ (f ∩ V_int).card := Finset.card_pos.mpr ⟨w₀, hw₀_fVint⟩
          have hprod2 : ((f ∩ B_u) ×ˢ (f ∩ V_int)).card = 2 := by
            rw [Finset.card_product]
            nlinarith
          have hSubPair : ∀ p ∈ (f ∩ B_u) ×ˢ (f ∩ V_int),
              ({v_u, p.1, p.2} : Finset (Fin K'.n)) ∈ S_sd := by
            intro p hp
            rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v_u, by simp⟩, t₀, ht₀, ?_⟩
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hvu_t₀
            · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp1).1).1
            · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp2).1).1
          rw [← hprod2]
          symm
          refine Finset.card_bij
            (fun p hp => fc1cSdEquiv K' ⟨{v_u, p.1, p.2}, hSubPair p hp⟩)
            ?_ ?_ ?_
          · intro p hp
            rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [Finset.pair_comm]
            exact (hBdryEdgesIff _).mpr ⟨_, v, t₀, p.1, p.2, ht₀,
              (Finset.mem_inter.mp hp1).2, (Finset.mem_inter.mp hp2).2,
              by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact hvu_t₀
                · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp1).1).1
                · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp2).1).1,
              hjOf_spec _ _, hj3₀_eq, rfl⟩
          · intro p₁ hp₁ p₂ hp₂ hEq
            have hset_eq : ({v_u, p₁.1, p₁.2} : Finset (Fin K'.n)) = {v_u, p₂.1, p₂.2} := by
              have := congrArg simpOf hEq
              rwa [hjOf_spec, hjOf_spec] at this
            rcases Finset.mem_product.mp hp₁ with ⟨hp1_1, hp1_2⟩
            rcases Finset.mem_product.mp hp₂ with ⟨hp2_1, hp2_2⟩
            have hy_eq : p₁.1 = p₂.1 := by
              have hmem : p₁.1 ∈ ({v_u, p₂.1, p₂.2} : Finset (Fin K'.n)) := hset_eq ▸ (by simp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h2 | h3
              · exact False.elim (hvu_not_f (h1 ▸ (Finset.mem_inter.mp hp1_1).1))
              · exact h2
              · exact False.elim ((Finset.mem_sdiff.mp (Finset.mem_inter.mp hp2_2).2).2
                  (h3 ▸ (Finset.mem_inter.mp hp1_1).2))
            have hw_eq : p₁.2 = p₂.2 := by
              have hmem : p₁.2 ∈ ({v_u, p₂.1, p₂.2} : Finset (Fin K'.n)) := hset_eq ▸ (by simp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h2 | h3
              · exact False.elim (hvu_not_f (h1 ▸ (Finset.mem_inter.mp hp1_2).1))
              · exact False.elim ((Finset.mem_sdiff.mp (Finset.mem_inter.mp hp1_2).2).2
                  (h2.symm ▸ (Finset.mem_inter.mp hp2_1).2))
              · exact h3
            exact Prod.ext hy_eq hw_eq
          · intro q hq
            have hbdry_q := (Finset.mem_filter.mp hq).2
            obtain ⟨j₂, j₃, t, y, w, ht, hy, hw, hsub_t, hj2_eq, hj3_eq, hpair⟩ :=
              (hBdryEdgesIff {v, q}).mp hbdry_q
            have hy_ne_vu : y ≠ v_u := hBu_ne_vu y hy
            have hw_ne_vu : w ≠ v_u := hVint_ne_vu w hw
            have hw_ne_y : w ≠ y := fun hEq => hVint_not_C1 w hw (hEq ▸ hBu_sub_C1 hy)
            have hc2' : (simpOf j₂).card = 3 := by
              rw [hj2_eq, Finset.card_insert_of_notMem (by simp [hy_ne_vu.symm, hw_ne_vu.symm]),
                  Finset.card_pair hw_ne_y.symm]
            have hv_eq_j3 : v = j₃ := by
              have hv_in : v ∈ ({j₂, j₃} : Finset (Fin N)) := hpair ▸ (by simp)
              rcases Finset.mem_insert.mp hv_in with hv_j2 | hv_j3'
              · exfalso; rw [hv_j2] at hc_j3₀; omega
              · exact Finset.mem_singleton.mp hv_j3'
            have hq_eq_j2 : q = j₂ := by
              have hq_in : q ∈ ({j₂, j₃} : Finset (Fin N)) := hpair ▸ (by simp)
              rcases Finset.mem_insert.mp hq_in with hq_j2 | hq_j3
              · exact hq_j2
              · exfalso
                have he_card : ({v, q} : Finset (Fin N)).card = 2 :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hbdry_q).1).2.1
                rw [hv_eq_j3, Finset.mem_singleton.mp hq_j3] at he_card; simp at he_card
            have ht_eq : zhTetFinset t = zhTetFinset t₀ :=
              hj3_eq.symm.trans (hv_eq_j3 ▸ hj3₀_eq)
            have hsub_t₀ : ({v_u, y, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t₀ := ht_eq ▸ hsub_t
            have hy_f : y ∈ f := Finset.mem_sdiff.mpr
              ⟨hsub_t₀ (by simp), Finset.notMem_singleton.mpr hy_ne_vu⟩
            have hw_f : w ∈ f := Finset.mem_sdiff.mpr
              ⟨hsub_t₀ (by simp), Finset.notMem_singleton.mpr hw_ne_vu⟩
            refine ⟨(y, w), Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hy_f, hy⟩,
              Finset.mem_inter.mpr ⟨hw_f, hw⟩⟩, ?_⟩
            exact hSimpOf_inj ((hjOf_spec _ _).trans (hq_eq_j2 ▸ hj2_eq).symm)
      · rcases (hLkMemIff q).mp hq with ⟨hq_ne, he_lid⟩
        rw [hLkDegEq q hq_ne]
        exact hEdgeMult12 {v, q} he_lid
    · 
      intro hNoBdry q hq
      rcases (hLkMemIff q).mp hq with ⟨hq_ne, he_lid⟩
      rw [hLkDegEq q hq_ne]
      rcases hEdgeMult12 {v, q} he_lid with h1 | h2
      · exfalso
        exact hNoBdry ⟨{v, q}, Finset.mem_filter.mpr ⟨he_lid, h1⟩, by simp⟩
      · exact h2

  
  have hSkelConn : IsSimpleGraphConn (surf2Verts N L_lid) L_lid := by
    obtain ⟨w₀, hw₀_Vint⟩ := hVint_ne
    obtain ⟨j₀, hj₀_vert, _, hj₀_simp⟩ := (hVert2Iff {v_u, w₀}).mpr ⟨w₀, hw₀_Vint, rfl⟩
    have hReachVint : ∀ w ∈ V_int, ∀ j_w : Fin N, simpOf j_w = {v_u, w} →
        Relation.ReflTransGen (fun a c => ∃ τ ∈ L_lid, a ∈ τ ∧ c ∈ τ) j₀ j_w := by
      intro w hw_Vint
      have hWalk := hVint_conn w₀ hw₀_Vint w hw_Vint
      induction hWalk with
      | refl =>
        intro j_w hj_w
        have heq : j₀ = j_w := hSimpOf_inj (hj₀_simp.trans hj_w.symm)
        exact heq ▸ Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rename_i a c _
        rcases hstep with ⟨ha_Vint, hc_Vint, f, hf, ha_f, hc_f⟩
        obtain ⟨j_a, _, _, hj_a_simp⟩ := (hVert2Iff {v_u, a}).mpr ⟨a, ha_Vint, rfl⟩
        intro j_c hj_c_simp
        have hda : 0 < (f \ {a}).card := by
          rw [hCardSdiff (Finset.singleton_subset_iff.mpr ha_f), (hDb_tri f hf).1,
              Finset.card_singleton]; omega
        have hdc : 0 < (f \ {c}).card := by
          rw [hCardSdiff (Finset.singleton_subset_iff.mpr hc_f), (hDb_tri f hf).1,
              Finset.card_singleton]; omega
        obtain ⟨x_a, hx_a⟩ := Finset.card_pos.mp hda
        obtain ⟨x_c, hx_c⟩ := Finset.card_pos.mp hdc
        have hfl_a := hFlagPack f hf a (Finset.mem_inter.mpr ⟨ha_f, ha_Vint⟩) x_a hx_a
        have hfl_c := hFlagPack f hf c (Finset.mem_inter.mpr ⟨hc_f, hc_Vint⟩) x_c hx_c
        have hs2_a : ({v_u, a, x_a} : Finset (Fin K'.n)) ∈ S_sd :=
          (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hfl_a).1).2).1
        have hs2_c : ({v_u, c, x_c} : Finset (Fin K'.n)) ∈ S_sd :=
          (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hfl_c).1).2).1
        have hs3_f : insert v_u f ∈ S_sd :=
          (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hfl_a).1).2).2
        let m_a := fc1cSdEquiv K' ⟨{v_u, a, x_a}, hs2_a⟩
        let m_c := fc1cSdEquiv K' ⟨{v_u, c, x_c}, hs2_c⟩
        let j_f := fc1cSdEquiv K' ⟨insert v_u f, hs3_f⟩
        have hτ_a : ({j_a, m_a, j_f} : Finset (Fin N)) ∈ L_lid :=
          (hLidTriIff _).mpr ⟨j_a, m_a, j_f, f, a, x_a, hf,
            Finset.mem_inter.mpr ⟨ha_f, ha_Vint⟩, hx_a,
            hj_a_simp, hjOf_spec _ hs2_a, hjOf_spec _ hs3_f, rfl⟩
        have hτ_c : ({j_c, m_c, j_f} : Finset (Fin N)) ∈ L_lid :=
          (hLidTriIff _).mpr ⟨j_c, m_c, j_f, f, c, x_c, hf,
            Finset.mem_inter.mpr ⟨hc_f, hc_Vint⟩, hx_c,
            hj_c_simp, hjOf_spec _ hs2_c, hjOf_spec _ hs3_f, rfl⟩
        have hstep_a : ∃ τ ∈ L_lid, j_a ∈ τ ∧ j_f ∈ τ :=
          ⟨{j_a, m_a, j_f}, hτ_a, by simp, by simp⟩
        have hstep_c : ∃ τ ∈ L_lid, j_f ∈ τ ∧ j_c ∈ τ :=
          ⟨{j_c, m_c, j_f}, hτ_c, by simp, by simp⟩
        exact ((ih ha_Vint j_a hj_a_simp).tail hstep_a).tail hstep_c
    refine hConnOfHub (surf2Verts N L_lid) L_lid j₀ hj₀_vert (fun j hj => ?_)
    rcases (Finset.mem_filter.mp hj).2 with ⟨τ, hτ, hj_τ⟩
    obtain ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩ := (hLidTriIff τ).mp hτ
    have hstep_j : ∃ τ' ∈ L_lid, j₁ ∈ τ' ∧ j ∈ τ' :=
      ⟨{j₁, j₂, j₃}, hτ, by simp, hj_τ⟩
    exact (hReachVint w (Finset.mem_inter.mp hw).2 j₁ hj1).tail hstep_j

  
  
  
  have hEuler : ((surf2Verts N L_lid).card : ℤ) - ((surf2Edges N L_lid).card : ℤ) +
      (L_lid.length : ℤ) = 1 := by
    clear hLinks hSkelConn hConnOfHub hManLinks hTwoTets hChains hPerm hOri hTriNodup
      hVint_ne hVint_conn hBdryEdgesIff hEdgeMult12 hMultEqFlagCard hMult23 hMult24 hMult34Le2
    let V_lid := surf2Verts N L_lid
    let E_lid := surf2Edges N L_lid
    let F_lid := L_lid.toFinset
    have hFlid_card : F_lid.card = L_lid.length := List.toFinset_card_of_nodup hLidNodup
    let V_2 := V_lid.filter (fun j => (simpOf j).card = 2)
    let V_3 := V_lid.filter (fun j => (simpOf j).card = 3)
    let V_4 := V_lid.filter (fun j => (simpOf j).card = 4)
    have hV_union : (V_2 ∪ V_3) ∪ V_4 = V_lid := by
      ext j
      simp only [V_2, V_3, V_4, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
      · intro hj
        rcases (hVertBasic j hj).2 with h2 | h3 | h4
        · exact Or.inl (Or.inl ⟨hj, h2⟩)
        · exact Or.inl (Or.inr ⟨hj, h3⟩)
        · exact Or.inr ⟨hj, h4⟩
    have hV23_disj : Disjoint V_2 V_3 := Finset.disjoint_left.mpr
      (fun j hj2 hj3 => by have h2 := (Finset.mem_filter.mp hj2).2; have h3 := (Finset.mem_filter.mp hj3).2; omega)
    have hV234_disj : Disjoint (V_2 ∪ V_3) V_4 := Finset.disjoint_left.mpr (by
      intro j hj23 hj4
      have h4 := (Finset.mem_filter.mp hj4).2
      rcases Finset.mem_union.mp hj23 with hj2 | hj3
      · have h2 := (Finset.mem_filter.mp hj2).2; omega
      · have h3 := (Finset.mem_filter.mp hj3).2; omega)
    have hVlid_sum : V_lid.card = V_2.card + V_3.card + V_4.card := by
      rw [← hV_union, Finset.card_union_of_disjoint hV234_disj,
          Finset.card_union_of_disjoint hV23_disj]

    let remU : Fin N → Finset (Fin K'.n) := fun j => simpOf j \ {v_u}
    have hRemU_inj : Set.InjOn remU (V_lid : Set (Fin N)) := by
      intro j₁ hj₁ j₂ hj₂ hEq
      have hvu1 : v_u ∈ simpOf j₁ := (hVertBasic j₁ hj₁).1
      have hvu2 : v_u ∈ simpOf j₂ := (hVertBasic j₂ hj₂).1
      dsimp only [remU] at hEq
      apply hSimpOf_inj
      rw [← hInsSdiff v_u (simpOf j₁) hvu1, ← hInsSdiff v_u (simpOf j₂) hvu2, hEq]

    have hV2_card : V_2.card = V_int.card := by
      have himg : V_2.image remU = V_int.image (fun w => ({w} : Finset (Fin K'.n))) := by
        ext s
        simp only [V_2, remU, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨j, ⟨hj, hc2⟩, rfl⟩
          obtain ⟨w, hw, hj_eq⟩ := (hVert2Iff (simpOf j)).mp ⟨j, hj, hc2, rfl⟩
          refine ⟨w, hw, ?_⟩
          rw [hj_eq, hSdiffIns v_u {w} (Finset.notMem_singleton.mpr (hVint_ne_vu w hw).symm)]
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨j, hj, hc2, hj_eq⟩ := (hVert2Iff {v_u, w}).mpr ⟨w, hw, rfl⟩
          refine ⟨j, ⟨hj, hc2⟩, ?_⟩
          rw [hj_eq, hSdiffIns v_u {w} (Finset.notMem_singleton.mpr (hVint_ne_vu w hw).symm)]
      have hinj2 : Set.InjOn remU (V_2 : Set (Fin N)) :=
        hRemU_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      rw [← Finset.card_image_of_injOn hinj2, himg,
          Finset.card_image_of_injective _ Finset.singleton_injective]

    have hV3_card : V_3.card = (E_D \ B_E).card := by
      have himg : V_3.image remU = E_D \ B_E := by
        ext e
        simp only [V_3, remU, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨j, ⟨hj, hc3⟩, rfl⟩
          obtain ⟨e', he', hj_eq⟩ := (hVert3Iff (simpOf j)).mp ⟨j, hj, hc3, rfl⟩
          rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp he').1).2 with ⟨_, f, hf, he'_f⟩
          have hvu_not_e' : v_u ∉ e' := fun hm => (hDb_tri f hf).2.1 (he'_f hm)
          rwa [hj_eq, hSdiffIns v_u e' hvu_not_e']
        · intro he
          rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2 with ⟨_, f, hf, he_f⟩
          have hvu_not_e : v_u ∉ e := fun hm => (hDb_tri f hf).2.1 (he_f hm)
          obtain ⟨j, hj, hc3, hj_eq⟩ := (hVert3Iff (insert v_u e)).mpr ⟨e, he, rfl⟩
          refine ⟨j, ⟨hj, hc3⟩, ?_⟩
          rw [hj_eq, hSdiffIns v_u e hvu_not_e]
      have hinj3 : Set.InjOn remU (V_3 : Set (Fin N)) :=
        hRemU_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      rw [← Finset.card_image_of_injOn hinj3, himg]

    have hV4_card : V_4.card = D_b.length := by
      have himg : V_4.image remU = D_b.toFinset := by
        ext f
        simp only [V_4, remU, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨j, ⟨hj, hc4⟩, rfl⟩
          obtain ⟨f', hf', hj_eq⟩ := (hVert4Iff (simpOf j)).mp ⟨j, hj, hc4, rfl⟩
          rwa [hj_eq, hSdiffIns v_u f' (hDb_tri f' hf').2.1]
        · intro hf
          obtain ⟨j, hj, hc4, hj_eq⟩ := (hVert4Iff (insert v_u f)).mpr ⟨f, hf, rfl⟩
          refine ⟨j, ⟨hj, hc4⟩, ?_⟩
          rw [hj_eq, hSdiffIns v_u f (hDb_tri f hf).2.1]
      have hinj4 : Set.InjOn remU (V_4 : Set (Fin N)) :=
        hRemU_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      rw [← Finset.card_image_of_injOn hinj4, himg, List.toFinset_card_of_nodup hDb_nd]

    
    let edgeCardSum : Finset (Fin N) → ℕ := fun e => ∑ j ∈ e, (simpOf j).card
    let E_23 := E_lid.filter (fun e => edgeCardSum e = 5)
    let E_24 := E_lid.filter (fun e => edgeCardSum e = 6)
    let E_34 := E_lid.filter (fun e => edgeCardSum e = 7)
    have hEdgeSumCases : ∀ e ∈ E_lid, edgeCardSum e = 5 ∨ edgeCardSum e = 6 ∨ edgeCardSum e = 7 := by
      intro e he
      obtain ⟨j_a, j_b, hne, rfl, _, hcases⟩ := hEdgeStruct e he
      dsimp only [edgeCardSum]
      rw [Finset.sum_pair hne]
      rcases hcases with ⟨h2, h3 | h4⟩ | ⟨h3, h4⟩ <;> omega
    have hE_union : (E_23 ∪ E_24) ∪ E_34 = E_lid := by
      ext e
      simp only [E_23, E_24, E_34, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
      · intro he
        rcases hEdgeSumCases e he with h5 | h6 | h7
        · exact Or.inl (Or.inl ⟨he, h5⟩)
        · exact Or.inl (Or.inr ⟨he, h6⟩)
        · exact Or.inr ⟨he, h7⟩
    have hE23_24_disj : Disjoint E_23 E_24 := Finset.disjoint_left.mpr
      (fun e h5 h6 => by have a := (Finset.mem_filter.mp h5).2; have b := (Finset.mem_filter.mp h6).2; omega)
    have hE234_disj : Disjoint (E_23 ∪ E_24) E_34 := Finset.disjoint_left.mpr (by
      intro e h56 h7
      have c := (Finset.mem_filter.mp h7).2
      rcases Finset.mem_union.mp h56 with h5 | h6
      · have a := (Finset.mem_filter.mp h5).2; omega
      · have b := (Finset.mem_filter.mp h6).2; omega)
    have hElid_sum : E_lid.card = E_23.card + E_24.card + E_34.card := by
      rw [← hE_union, Finset.card_union_of_disjoint hE234_disj,
          Finset.card_union_of_disjoint hE23_24_disj]

    have hFlid_mult : ∀ e : Finset (Fin N),
        (F_lid.filter (fun τ => e ⊆ τ)).card =
          (L_lid.filter (fun τ => decide (e ⊆ τ))).length := by
      intro e
      rw [← List.toFinset_card_of_nodup (hLidNodup.filter _)]
      congr 1
      ext τ
      simp [F_lid]

    
    have hDouble23 : 2 * E_23.card = F_lid.card := by
      have hLHS : ∑ e ∈ E_23, ∑ τ ∈ F_lid, (if e ⊆ τ then (1 : ℕ) else 0) = 2 * E_23.card := by
        have hEach : ∀ e ∈ E_23, ∑ τ ∈ F_lid, (if e ⊆ τ then (1 : ℕ) else 0) = 2 := by
          intro e he23
          rcases Finset.mem_filter.mp he23 with ⟨he_lid, hsum5⟩
          rw [Finset.sum_boole, Nat.cast_id, hFlid_mult]
          obtain ⟨j_a, j_b, hne, rfl, _, hcases⟩ := hEdgeStruct e he_lid
          dsimp only [edgeCardSum] at hsum5
          rw [Finset.sum_pair hne] at hsum5
          rcases hcases with ⟨hc2, _⟩ | ⟨hc3, hc4⟩
          · exact hCard2EdgeMult {j_a, j_b} he_lid ⟨j_a, by simp, hc2⟩
          · omega
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
      have hRHS : ∑ τ ∈ F_lid, ∑ e ∈ E_23, (if e ⊆ τ then (1 : ℕ) else 0) = F_lid.card := by
        have hEach : ∀ τ ∈ F_lid, ∑ e ∈ E_23, (if e ⊆ τ then (1 : ℕ) else 0) = 1 := by
          intro τ hτ
          rw [Finset.sum_boole, Nat.cast_id]
          have hτ_in : τ ∈ L_lid := List.mem_toFinset.mp hτ
          obtain ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩ := (hLidTriIff τ).mp hτ_in
          have hfl := hFlagPack f hf w hw x hx
          obtain ⟨fc1, fc2, fc3⟩ := hFlagCards _ hfl
          dsimp at fc1 fc2 fc3
          have hc1 : (simpOf j₁).card = 2 := hj1.symm ▸ fc1
          have hc2 : (simpOf j₂).card = 3 := hj2.symm ▸ fc2
          have hc3 : (simpOf j₃).card = 4 := hj3.symm ▸ fc3
          have hj12 : j₁ ≠ j₂ := fun h => by rw [h] at hc1; omega
          have hSingle : E_23.filter (fun e => e ⊆ {j₁, j₂, j₃}) = {{j₁, j₂}} := by
            ext e
            simp only [E_23, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨he_lid, hsum5⟩, he_sub⟩
              have he_card : e.card = 2 := (Finset.mem_filter.mp he_lid).2.1
              obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.mp he_card
              dsimp only [edgeCardSum] at hsum5
              rw [Finset.sum_pair hac] at hsum5
              have ha : a ∈ ({j₁, j₂, j₃} : Finset (Fin N)) :=
                he_sub (Finset.mem_insert_self a {c})
              have hc : c ∈ ({j₁, j₂, j₃} : Finset (Fin N)) :=
                he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
              rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
              · exact False.elim (hac rfl)
              · rfl
              · omega
              · exact Finset.pair_comm _ _
              · exact False.elim (hac rfl)
              · omega
              · omega
              · omega
              · exact False.elim (hac rfl)
            · rintro rfl
              have hj12_sub : ({j₁, j₂} : Finset (Fin N)) ⊆ {j₁, j₂, j₃} := hPairSub3_12 j₁ j₂ j₃
              have hj12_elid : ({j₁, j₂} : Finset (Fin N)) ∈ E_lid :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hj12,
                  {j₁, j₂, j₃}, hτ_in, hj12_sub⟩
              refine ⟨⟨hj12_elid, ?_⟩, hj12_sub⟩
              dsimp only [edgeCardSum]; rw [Finset.sum_pair hj12]; omega
          rw [hSingle, Finset.card_singleton]
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_one]
      rw [← hLHS, Finset.sum_comm, hRHS]

    
    have hDouble24 : 2 * E_24.card = F_lid.card := by
      have hLHS : ∑ e ∈ E_24, ∑ τ ∈ F_lid, (if e ⊆ τ then (1 : ℕ) else 0) = 2 * E_24.card := by
        have hEach : ∀ e ∈ E_24, ∑ τ ∈ F_lid, (if e ⊆ τ then (1 : ℕ) else 0) = 2 := by
          intro e he24
          rcases Finset.mem_filter.mp he24 with ⟨he_lid, hsum6⟩
          rw [Finset.sum_boole, Nat.cast_id, hFlid_mult]
          obtain ⟨j_a, j_b, hne, rfl, _, hcases⟩ := hEdgeStruct e he_lid
          dsimp only [edgeCardSum] at hsum6
          rw [Finset.sum_pair hne] at hsum6
          rcases hcases with ⟨hc2, _⟩ | ⟨hc3, hc4⟩
          · exact hCard2EdgeMult {j_a, j_b} he_lid ⟨j_a, by simp, hc2⟩
          · omega
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
      have hRHS : ∑ τ ∈ F_lid, ∑ e ∈ E_24, (if e ⊆ τ then (1 : ℕ) else 0) = F_lid.card := by
        have hEach : ∀ τ ∈ F_lid, ∑ e ∈ E_24, (if e ⊆ τ then (1 : ℕ) else 0) = 1 := by
          intro τ hτ
          rw [Finset.sum_boole, Nat.cast_id]
          have hτ_in : τ ∈ L_lid := List.mem_toFinset.mp hτ
          obtain ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩ := (hLidTriIff τ).mp hτ_in
          have hfl := hFlagPack f hf w hw x hx
          obtain ⟨fc1, fc2, fc3⟩ := hFlagCards _ hfl
          dsimp at fc1 fc2 fc3
          have hc1 : (simpOf j₁).card = 2 := hj1.symm ▸ fc1
          have hc2 : (simpOf j₂).card = 3 := hj2.symm ▸ fc2
          have hc3 : (simpOf j₃).card = 4 := hj3.symm ▸ fc3
          have hj13 : j₁ ≠ j₃ := fun h => by rw [h] at hc1; omega
          have hSingle : E_24.filter (fun e => e ⊆ {j₁, j₂, j₃}) = {{j₁, j₃}} := by
            ext e
            simp only [E_24, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨he_lid, hsum6⟩, he_sub⟩
              have he_card : e.card = 2 := (Finset.mem_filter.mp he_lid).2.1
              obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.mp he_card
              dsimp only [edgeCardSum] at hsum6
              rw [Finset.sum_pair hac] at hsum6
              have ha : a ∈ ({j₁, j₂, j₃} : Finset (Fin N)) :=
                he_sub (Finset.mem_insert_self a {c})
              have hc : c ∈ ({j₁, j₂, j₃} : Finset (Fin N)) :=
                he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
              rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
              · exact False.elim (hac rfl)
              · omega
              · rfl
              · omega
              · exact False.elim (hac rfl)
              · omega
              · exact Finset.pair_comm _ _
              · omega
              · exact False.elim (hac rfl)
            · rintro rfl
              have hj13_sub : ({j₁, j₃} : Finset (Fin N)) ⊆ {j₁, j₂, j₃} := hPairSub3_13 j₁ j₂ j₃
              have hj13_elid : ({j₁, j₃} : Finset (Fin N)) ∈ E_lid :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hj13,
                  {j₁, j₂, j₃}, hτ_in, hj13_sub⟩
              refine ⟨⟨hj13_elid, ?_⟩, hj13_sub⟩
              dsimp only [edgeCardSum]; rw [Finset.sum_pair hj13]; omega
          rw [hSingle, Finset.card_singleton]
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_one]
      rw [← hLHS, Finset.sum_comm, hRHS]

    
    have hDouble34 : E_34.card = 2 * (E_D \ B_E).card := by
      let R : Finset (Fin N) → Finset (Fin K'.n) → Prop :=
        fun e_lid e => ∃ j_b ∈ e_lid, simpOf j_b = insert v_u e
      have hLHS : ∑ e_lid ∈ E_34, ∑ e ∈ E_D \ B_E, (if R e_lid e then (1 : ℕ) else 0) =
          E_34.card := by
        have hEach : ∀ e_lid ∈ E_34,
            ∑ e ∈ E_D \ B_E, (if R e_lid e then (1 : ℕ) else 0) = 1 := by
          intro e_lid he34
          rw [Finset.sum_boole, Nat.cast_id]
          rcases Finset.mem_filter.mp he34 with ⟨he_lid, hsum7⟩
          obtain ⟨j_b, j_c, hne, rfl, _, hcases⟩ := hEdgeStruct e_lid he_lid
          dsimp only [edgeCardSum] at hsum7
          rw [Finset.sum_pair hne] at hsum7
          rcases hcases with ⟨hc2, hc3 | hc4⟩ | ⟨hc3, hc4⟩
          · omega
          · omega
          · obtain ⟨e₀, he₀, f₀, _hf₀, _he₀_f₀, hjb_eq, _⟩ :=
              (hEdge34Iff j_b j_c).mp ⟨he_lid, hc3, hc4⟩
            have hSingle : (E_D \ B_E).filter (R {j_b, j_c}) = {e₀} := by
              ext e
              simp only [R, Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨he_in, j, hj_in, hj_eq⟩
                rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp he_in).1).2 with ⟨he_c, f, hf, he_f⟩
                have hvu_not_e : v_u ∉ e := fun hm => (hDb_tri f hf).2.1 (he_f hm)
                rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp he₀).1).2 with ⟨_, f', hf', he₀_f'⟩
                have hvu_not_e₀ : v_u ∉ e₀ := fun hm => (hDb_tri f' hf').2.1 (he₀_f' hm)
                have hcard_j : (simpOf j).card = 3 := by
                  rw [hj_eq, Finset.card_insert_of_notMem hvu_not_e, he_c]
                have hj_eq_jb : j = j_b := by
                  rcases Finset.mem_insert.mp hj_in with rfl | hj'
                  · rfl
                  · exfalso; rw [Finset.mem_singleton.mp hj'] at hcard_j; omega
                have hins_eq : insert v_u e = insert v_u e₀ := hj_eq.symm.trans (hj_eq_jb ▸ hjb_eq)
                calc e = (insert v_u e) \ {v_u} := (hSdiffIns v_u e hvu_not_e).symm
                  _ = (insert v_u e₀) \ {v_u} := by rw [hins_eq]
                  _ = e₀ := hSdiffIns v_u e₀ hvu_not_e₀
              · rintro rfl
                exact ⟨he₀, j_b, by simp, hjb_eq⟩
            rw [hSingle, Finset.card_singleton]
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_one]
      have hRHS : ∑ e ∈ E_D \ B_E, ∑ e_lid ∈ E_34, (if R e_lid e then (1 : ℕ) else 0) =
          2 * (E_D \ B_E).card := by
        have hEach : ∀ e ∈ E_D \ B_E,
            ∑ e_lid ∈ E_34, (if R e_lid e then (1 : ℕ) else 0) = 2 := by
          intro e he_in
          rw [Finset.sum_boole, Nat.cast_id]
          rcases Finset.mem_sdiff.mp he_in with ⟨he_ED, he_not_BE⟩
          have he_not_Bu : ¬ (e ⊆ B_u) := fun hsub => he_not_BE ((hED_dich e he_ED).1.mp hsub)
          have hDb_mult2 : (D_b.filter (fun f => decide (e ⊆ f))).length = 2 :=
            (hED_dich e he_ED).2 he_not_Bu
          have hDb_fin2 : (D_b.toFinset.filter (fun f => e ⊆ f)).card = 2 := by
            rw [← hDb_mult2, ← List.toFinset_card_of_nodup (hDb_nd.filter _)]
            congr 1; ext f; simp [D_b]
          obtain ⟨j_b, hjb_vert, hjb_card, hjb_eq⟩ := (hVert3Iff (insert v_u e)).mpr ⟨e, he_in, rfl⟩
          have hSubFace : ∀ f ∈ D_b.toFinset.filter (fun f => e ⊆ f), insert v_u f ∈ S_sd := by
            intro f hf
            obtain ⟨t, ht, _, hins_t⟩ := hDb_to_tet f (List.mem_toFinset.mp (Finset.mem_filter.mp hf).1)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v_u, by simp⟩, t, ht, hins_t.le⟩
          rw [← hDb_fin2]
          symm
          refine Finset.card_bij
            (fun f hf => {j_b, fc1cSdEquiv K' ⟨insert v_u f, hSubFace f hf⟩})
            ?_ ?_ ?_
          · intro f hf
            rcases Finset.mem_filter.mp hf with ⟨hf_to, he_sub_f⟩
            have hf_Db : f ∈ D_b := List.mem_toFinset.mp hf_to
            let j_c := fc1cSdEquiv K' ⟨insert v_u f, hSubFace f hf⟩
            have ⟨he_lid, hc3, hc4⟩ := (hEdge34Iff j_b j_c).mpr
              ⟨e, he_in, f, hf_Db, he_sub_f, hjb_eq, hjOf_spec _ (hSubFace f hf)⟩
            have hbc_ne : j_b ≠ j_c := fun hEq => by rw [hEq] at hc3; omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he_lid, ?_⟩,
              j_b, by simp, hjb_eq⟩
            dsimp only [edgeCardSum]; rw [Finset.sum_pair hbc_ne]; omega
          · intro f₁ hf₁ f₂ hf₂ hEq
            have hf₁_Db : f₁ ∈ D_b := List.mem_toFinset.mp (Finset.mem_filter.mp hf₁).1
            have hf₂_Db : f₂ ∈ D_b := List.mem_toFinset.mp (Finset.mem_filter.mp hf₂).1
            obtain ⟨t₁, ht₁, _, hins₁⟩ := hDb_to_tet f₁ hf₁_Db
            let j_c1 := fc1cSdEquiv K' ⟨insert v_u f₁, hSubFace f₁ hf₁⟩
            let j_c2 := fc1cSdEquiv K' ⟨insert v_u f₂, hSubFace f₂ hf₂⟩
            have hc_c1 : (simpOf j_c1).card = 4 := by
              dsimp only [j_c1]; rw [hjOf_spec, hins₁]; exact hTetCard4 t₁ ht₁
            have hjc1_in : j_c1 ∈ ({j_b, j_c2} : Finset (Fin N)) := by
              rw [← hEq]; simp [j_c1]
            have hjc_eq : j_c1 = j_c2 := by
              rcases Finset.mem_insert.mp hjc1_in with h_b | h_c2
              · exfalso; rw [h_b] at hc_c1; omega
              · exact Finset.mem_singleton.mp h_c2
            have hins_eq : insert v_u f₁ = insert v_u f₂ := by
              have := congrArg simpOf hjc_eq
              dsimp only [j_c1, j_c2] at this
              rwa [hjOf_spec, hjOf_spec] at this
            calc f₁ = (insert v_u f₁) \ {v_u} := (hSdiffIns v_u f₁ (hDb_tri f₁ hf₁_Db).2.1).symm
              _ = (insert v_u f₂) \ {v_u} := by rw [hins_eq]
              _ = f₂ := hSdiffIns v_u f₂ (hDb_tri f₂ hf₂_Db).2.1
          · intro e_lid he_filt
            rcases Finset.mem_filter.mp he_filt with ⟨he34, j_x, hj_x_in, hj_x_eq⟩
            rcases Finset.mem_filter.mp he34 with ⟨he_lid, hsum7⟩
            obtain ⟨ja, jc, hne, rfl, _, hcases⟩ := hEdgeStruct e_lid he_lid
            dsimp only [edgeCardSum] at hsum7
            rw [Finset.sum_pair hne] at hsum7
            rcases hcases with ⟨hc2, hc3 | hc4⟩ | ⟨hc3, hc4⟩
            · omega
            · omega
            · have hj_x_eq_jb : j_x = j_b := hSimpOf_inj (hj_x_eq.trans hjb_eq.symm)
              subst j_x
              have hja_eq_jb : ja = j_b := by
                rcases Finset.mem_insert.mp hj_x_in with rfl | hj'
                · rfl
                · exfalso; rw [← Finset.mem_singleton.mp hj'] at hc4; omega
              subst ja
              obtain ⟨e', he', f, hf, he'_f, hjb_e', hjc_f⟩ :=
                (hEdge34Iff j_b jc).mp ⟨he_lid, hc3, hc4⟩
              rcases (Finset.mem_filter.mp he_ED).2 with ⟨_, f_e, hf_e, he_fe⟩
              have hvu_not_e : v_u ∉ e := fun hm => (hDb_tri f_e hf_e).2.1 (he_fe hm)
              rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp he').1).2 with ⟨_, f_e', hf_e', he'_fe'⟩
              have hvu_not_e' : v_u ∉ e' := fun hm => (hDb_tri f_e' hf_e').2.1 (he'_fe' hm)
              have he_eq_e' : e = e' := by
                have hins_eq : insert v_u e = insert v_u e' := hjb_eq.symm.trans hjb_e'
                calc e = (insert v_u e) \ {v_u} := (hSdiffIns v_u e hvu_not_e).symm
                  _ = (insert v_u e') \ {v_u} := by rw [hins_eq]
                  _ = e' := hSdiffIns v_u e' hvu_not_e'
              subst e'
              have hf_filt : f ∈ D_b.toFinset.filter (fun f => e ⊆ f) :=
                Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf, he'_f⟩
              refine ⟨f, hf_filt, ?_⟩
              have hjc_eq : fc1cSdEquiv K' ⟨insert v_u f, hSubFace f hf_filt⟩ = jc :=
                hSimpOf_inj ((hjOf_spec _ (hSubFace f hf_filt)).trans hjc_f.symm)
              rw [hjc_eq]
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [← hLHS, Finset.sum_comm, hRHS]

    have hBu_card := hHemi.2.2.2.2.2.1
    have hBE_card := hHemi.2.2.2.2.2.2.2.2.1
    have hEuler_Db := hHemi.2.2.2.2.2.2.2.2.2.2.1
    have hBu_sdiff : V_int.card + us.length = V_D.card := by
      rw [← hBu_card]
      exact Finset.card_sdiff_add_card_eq_card hBu_sub_VD
    have hBE_sub_ED : B_E ⊆ E_D := Finset.filter_subset _ _
    have hBE_sdiff : (E_D \ B_E).card + us.length = E_D.card := by
      rw [← hBE_card]
      exact Finset.card_sdiff_add_card_eq_card hBE_sub_ED
    have hE23_24_sum : E_23.card + E_24.card = L_lid.length := by omega
    have hElid_eq : E_lid.card = L_lid.length + 2 * (E_D \ B_E).card := by omega
    have hVlid_eq : V_lid.card = V_int.card + (E_D \ B_E).card + D_b.length := by
      rw [hVlid_sum, hV2_card, hV3_card, hV4_card]
    have hV_int_z : (V_int.card : ℤ) + (us.length : ℤ) = (V_D.card : ℤ) := by exact_mod_cast hBu_sdiff
    have hE_int_z : ((E_D \ B_E).card : ℤ) + (us.length : ℤ) = (E_D.card : ℤ) := by exact_mod_cast hBE_sdiff
    have hElid_z : (E_lid.card : ℤ) = (L_lid.length : ℤ) + 2 * ((E_D \ B_E).card : ℤ) := by exact_mod_cast hElid_eq
    have hVlid_z : (V_lid.card : ℤ) = (V_int.card : ℤ) + ((E_D \ B_E).card : ℤ) + (D_b.length : ℤ) := by exact_mod_cast hVlid_eq
    change (V_lid.card : ℤ) - (E_lid.card : ℤ) + (L_lid.length : ℤ) = 1
    linarith

  
  
  
  clear hHemi hManLinks hVint_ne hVint_conn hED_dich hBu_sub_VD hVD_union hDisj_Bu_Vint
    hFlagCards hFlagUnpack hFlagPack hLid_eq_map hMkTri_mem_iff hMkTri_card hMkTri_inj
    hLidTriIff hVertBasic hVert2Iff hVert3Iff hVert4Iff
    hMultEqFlagCard hEdgeStruct hMult23 hMult24 hCard2EdgeMult hMult34Le2 hEdge34Iff hConnOfHub
  have hListEqGet : ∀ {α : Type} {xs ys : List α} (h : xs = ys) (p : ℕ)
      (hp : p < xs.length) (hp' : p < ys.length), xs[p]'hp = ys[p]'hp' := by
    rintro α xs _ rfl p _ _; rfl
  have hIdxEq : ∀ {α : Type} (xs : List α) {i j : ℕ} (h : i = j)
      (hi : i < xs.length) (hj : j < xs.length), xs[i]'hi = xs[j]'hj := by
    rintro α xs i _ rfl _ _; rfl
  have hNodupInj : ∀ {α : Type} {xs : List α} (hnd : xs.Nodup) (i j : ℕ)
      (hi : i < xs.length) (hj : j < xs.length), xs[i]'hi = xs[j]'hj → i = j := by
    intro α xs hnd i j hi hj hEq
    induction xs generalizing i j with
    | nil => simp at hi
    | cons a tl ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha_not, htl_nd⟩
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          exfalso
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
          exact ha_not (hEq ▸ List.getElem_mem _)
      | succ i' =>
        cases j with
        | zero =>
          exfalso
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
          exact ha_not (hEq.symm ▸ List.getElem_mem _)
        | succ j' =>
          simp only [List.getElem_cons_succ] at hEq
          exact congrArg Nat.succ
            (ih htl_nd i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hEq)
  have hDropLastSnoc : ∀ {α : Type} (xs : List α) (x : α), (xs ++ [x]).dropLast = xs := by
    intro α xs x
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      cases tl with
      | nil => rfl
      | cons c tl' =>
        change a :: ((c :: tl') ++ [x]).dropLast = a :: c :: tl'
        rw [ih]
  have hGetDEq : ∀ {α : Type} (xs : List α) (r : ℕ) (d : α) (hr : r < xs.length),
      xs.getD r d = xs[r]'hr := by
    intro α xs r d hr
    induction xs generalizing r with
    | nil => simp at hr
    | cons a tl ih =>
      cases r with
      | zero => rfl
      | succ r' => exact ih r' (Nat.lt_of_succ_lt_succ hr)
  have hFlatMapMap : ∀ {α β γ : Type} (xs : List α) (g : α → β) (f : β → List γ),
      (xs.map g).flatMap f = xs.flatMap (fun a => f (g a)) := by
    intro α β γ xs g f
    induction xs with
    | nil => rfl
    | cons a tl ih => simp only [List.map_cons, List.flatMap_cons, ih]
  have hFlatMapEqFlatten : ∀ {α β : Type} (xs : List α) (f : α → List β),
      xs.flatMap f = (xs.map f).flatten := by
    intro α β xs f
    induction xs with
    | nil => rfl
    | cons a tl ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]

  
  have hus_pos : 0 < us.length := by omega
  have hPrevEq : ∀ a : ℕ, a < us.length →
      (a + us.length - 1) % us.length = if a = 0 then us.length - 1 else a - 1 := by
    intro a ha
    split_ifs with h0
    · subst a
      simp only [zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · have h1 : a + us.length - 1 = (a - 1) + us.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hPrevLt : ∀ a : ℕ, (a + us.length - 1) % us.length < us.length :=
    fun a => Nat.mod_lt _ hus_pos
  have hSuccPrev : ∀ a : ℕ, a < us.length →
      (((a + us.length - 1) % us.length) + 1) % us.length = a := by
    intro a ha
    rw [hPrevEq a ha]
    split_ifs with h0
    · subst a
      have h1 : us.length - 1 + 1 = us.length := by omega
      rw [h1, Nat.mod_self]
    · have h1 : a - 1 + 1 = a := by omega
      rw [h1, Nat.mod_eq_of_lt ha]
  have hPrevNeSelf : ∀ a : ℕ, a < us.length → (a + us.length - 1) % us.length ≠ a := by
    intro a ha
    rw [hPrevEq a ha]
    split_ifs <;> omega
  have hNoMutualPrev : ∀ a c : ℕ, a < us.length → c < us.length → a ≠ c →
      ¬ (a = (c + us.length - 1) % us.length ∧ c = (a + us.length - 1) % us.length) := by
    intro a c ha hc hne ⟨hac, hca⟩
    rw [hPrevEq c hc] at hac
    rw [hPrevEq a ha] at hca
    split_ifs at hac hca <;> omega

  have hArrowUnpack : ∀ x y : Fin N₂, (x, y) ∈ combLinkArrows tris₂ u →
      ∃ τ ∈ tris₂,
        (u, x) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
        (y, u) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
        ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) = {v_u, vMap x, vMap y} := by
    intro x y hmem
    rcases List.mem_filterMap.mp hmem with ⟨τ, hτ, hopt⟩
    refine ⟨τ, hτ, ?_⟩
    by_cases h1 : u = τ.1
    · simp only [h1, ↓reduceIte] at hopt
      injection hopt with hp
      have hx : τ.2.1 = x := congrArg Prod.fst hp
      have hy : τ.2.2 = y := congrArg Prod.snd hp
      refine ⟨by simp [h1, hx], by simp [h1, hy], ?_⟩
      dsimp only [v_u]; rw [← h1, hx, hy]
    · simp only [h1, ↓reduceIte] at hopt
      by_cases h2 : u = τ.2.1
      · simp only [h2, ↓reduceIte] at hopt
        injection hopt with hp
        have hx : τ.2.2 = x := congrArg Prod.fst hp
        have hy : τ.1 = y := congrArg Prod.snd hp
        refine ⟨by simp [h2, hx], by simp [h2, hy], ?_⟩
        dsimp only [v_u]; rw [← h2, hx, hy]
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
      · simp only [h2, ↓reduceIte] at hopt
        by_cases h3 : u = τ.2.2
        · simp only [h3, ↓reduceIte] at hopt
          injection hopt with hp
          have hx : τ.1 = x := congrArg Prod.fst hp
          have hy : τ.2.1 = y := congrArg Prod.snd hp
          refine ⟨by simp [h3, hx], by simp [h3, hy], ?_⟩
          dsimp only [v_u]; rw [← h3, hx, hy]
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
        · simp only [h3, ↓reduceIte] at hopt; cases hopt

  have hLinkStep : ∀ i : Fin us.length,
      (us[i.val]'i.isLt,
       us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
        combLinkArrows tris₂ u := by
    intro i
    exact hPerm.mem_iff.mpr (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

  have hLinkPrevStep : ∀ i : Fin us.length,
      (us[(i.val + us.length - 1) % us.length]'(hPrevLt i.val), us[i.val]'i.isLt) ∈
        combLinkArrows tris₂ u := by
    intro i
    let ip : Fin us.length := ⟨(i.val + us.length - 1) % us.length, hPrevLt i.val⟩
    have hmem := hLinkStep ip
    have heq : us[(ip.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ip.isLt)) =
        us[i.val]'i.isLt :=
      hIdxEq us (hSuccPrev i.val i.isLt) _ _
    rwa [heq] at hmem

  
  let vOf : Fin us.length → Fin N₂ := fun i => us[i.val]'i.isLt
  let mOf : Fin us.length → ℕ := fun i => (wChainOf (vOf i)).length
  have hvOf_mem : ∀ i : Fin us.length, vOf i ∈ us := fun i => List.getElem_mem i.isLt
  have hvOf_Bu : ∀ i : Fin us.length, vMap (vOf i) ∈ B_u := fun i =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨vOf i, hvOf_mem i, rfl⟩)
  have hChainAt : ∀ i : Fin us.length,
      IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u (vOf i) b
        (tChainOf (vOf i)) (wChainOf (vOf i)) :=
    fun i => hChains (vOf i) (hvOf_mem i)
  have hTcLen2 : ∀ i : Fin us.length, 2 ≤ (tChainOf (vOf i)).length :=
    fun i => (hChainAt i).2.1
  have hWcTc : ∀ i : Fin us.length, mOf i + 1 = (tChainOf (vOf i)).length :=
    fun i => (hChainAt i).2.2.1
  have hmOf_pos : ∀ i : Fin us.length, 0 < mOf i := by
    intro i; have := hTcLen2 i; have := hWcTc i; omega
  have hTcMapNd : ∀ i : Fin us.length, ((tChainOf (vOf i)).map zhTetFinset).Nodup :=
    fun i => (hChainAt i).2.2.2.1
  have hWcNd : ∀ i : Fin us.length, (wChainOf (vOf i)).Nodup :=
    fun i => (hChainAt i).2.2.2.2.1
  have hWcSpec : ∀ i : Fin us.length, ∀ w ∈ wChainOf (vOf i), w ∉ C'₁ ∧ σ'_side w = sgn :=
    fun i => (hChainAt i).2.2.2.2.2.1
  have hTcMemIff : ∀ (i : Fin us.length) (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
      (t ∈ K'.tets ∧ ({v_u, vMap (vOf i)} : Finset (Fin K'.n)) ⊆ zhTetFinset t ∧
        ∃ z ∈ zhTetFinset t \ C'₁, σ'_side z = sgn) ↔ t ∈ tChainOf (vOf i) :=
    fun i => (hChainAt i).2.2.2.2.2.2.1

  let s3At : (i : Fin us.length) → Fin (mOf i) → Finset (Fin K'.n) :=
    fun i r => zhTetFinset ((tChainOf (vOf i))[r.val]'(by have := hWcTc i; have := r.isLt; omega))
  let s2At : (i : Fin us.length) → Fin (mOf i) → Finset (Fin K'.n) :=
    fun i r => {v_u, vMap (vOf i), (wChainOf (vOf i))[r.val]'r.isLt}

  have hs3_zero : ∀ (i : Fin us.length) (h0 : 0 < mOf i),
      s3At i ⟨0, h0⟩ =
        {v_u, vMap (us[(i.val + us.length - 1) % us.length]'(hPrevLt i.val)),
         vMap (vOf i), (wChainOf (vOf i))[0]'h0} := by
    intro i h0
    obtain ⟨τ_R, hτ_R, _, h_yu, hf_eq⟩ := hArrowUnpack _ _ (hLinkPrevStep i)
    have h0_tc : 0 < (tChainOf (vOf i)).length := by have := hWcTc i; omega
    have hcl8 := (hChainAt i).2.2.2.2.2.2.2.1 τ_R hτ_R h_yu h0_tc h0
    dsimp only [s3At]
    rw [hcl8]
    ext z
    rw [hSet4Split, hf_eq, ← hSet4Split]

  have hs3_succ : ∀ (i : Fin us.length) (r₀ : ℕ) (hr : r₀ + 1 < mOf i),
      s3At i ⟨r₀ + 1, hr⟩ =
        {v_u, vMap (vOf i), (wChainOf (vOf i))[r₀]'(Nat.lt_of_succ_lt hr),
         (wChainOf (vOf i))[r₀ + 1]'hr} := by
    intro i r₀ hr
    have htr : r₀ + 1 < (tChainOf (vOf i)).length := by have := hWcTc i; omega
    exact (hChainAt i).2.2.2.2.2.2.2.2.1 r₀ hr htr

  have hs2_sub_s3 : ∀ (i : Fin us.length) (r : Fin (mOf i)), s2At i r ⊆ s3At i r := by
    intro i ⟨r_val, hr⟩
    cases r_val with
    | zero =>
      rw [hs3_zero i hr]
      intro z hz
      simp only [s2At, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp
    | succ r₀ =>
      rw [hs3_succ i r₀ hr]
      intro z hz
      simp only [s2At, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp

  have htc_in_tets : ∀ (i : Fin us.length) (r : ℕ) (hr : r < (tChainOf (vOf i)).length),
      (tChainOf (vOf i))[r]'hr ∈ K'.tets := by
    intro i r hr
    exact ((hTcMemIff i _).mpr (List.getElem_mem hr)).1

  have hwc_in_Vint : ∀ (i : Fin us.length) (r : Fin (mOf i)),
      (wChainOf (vOf i))[r.val]'r.isLt ∈ V_int := by
    intro i r
    let w := (wChainOf (vOf i))[r.val]'r.isLt
    have hw_spec := hWcSpec i w (List.getElem_mem r.isLt)
    have htr : r.val < (tChainOf (vOf i)).length := by have := hWcTc i; have := r.isLt; omega
    let t := (tChainOf (vOf i))[r.val]'htr
    have ht : t ∈ K'.tets := htc_in_tets i r.val htr
    have hvu_t : v_u ∈ zhTetFinset t := hs2_sub_s3 i r (by simp [s2At])
    have hw_t : w ∈ zhTetFinset t := hs2_sub_s3 i r (by simp [s2At, w])
    have hw_ne_vu : w ≠ v_u := fun hEq => hw_spec.1 (hEq ▸ hvu_in_C1)
    have hf_Db : zhTetFinset t \ {v_u} ∈ D_b := hDb_from_tet t ht hvu_t ⟨w, hw_t, hw_spec.2⟩
    exact (hVint_iff w).mpr ⟨hw_spec.1, hw_spec.2, zhTetFinset t \ {v_u}, hf_Db,
      Finset.mem_sdiff.mpr ⟨hw_t, Finset.notMem_singleton.mpr hw_ne_vu⟩⟩

  have hs3_sd : ∀ (i : Fin us.length) (r : Fin (mOf i)), s3At i r ∈ S_sd := by
    intro i r
    have htr : r.val < (tChainOf (vOf i)).length := by have := hWcTc i; have := r.isLt; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨v_u, hs2_sub_s3 i r (by simp [s2At])⟩,
      (tChainOf (vOf i))[r.val]'htr, htc_in_tets i r.val htr, Finset.Subset.rfl⟩

  have hs2_sd : ∀ (i : Fin us.length) (r : Fin (mOf i)), s2At i r ∈ S_sd := by
    intro i r
    have htr : r.val < (tChainOf (vOf i)).length := by have := hWcTc i; have := r.isLt; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨v_u, by simp [s2At]⟩,
      (tChainOf (vOf i))[r.val]'htr, htc_in_tets i r.val htr, hs2_sub_s3 i r⟩

  have hHandoff : ∀ (i : Fin us.length)
      (hL : (tChainOf (vOf i)).length - 1 < (tChainOf (vOf i)).length)
      (h0 : 0 < mOf ⟨(i.val + 1) % us.length, Nat.mod_lt _ hus_pos⟩),
      zhTetFinset ((tChainOf (vOf i))[(tChainOf (vOf i)).length - 1]'hL) =
        s3At ⟨(i.val + 1) % us.length, Nat.mod_lt _ hus_pos⟩ ⟨0, h0⟩ := by
    intro i hL h0
    let i_next : Fin us.length := ⟨(i.val + 1) % us.length, Nat.mod_lt _ hus_pos⟩
    obtain ⟨τ_i, hτ_i, h_ux, h_yu, hf_eq⟩ := hArrowUnpack _ _ (hLinkStep i)
    let f_i : Finset (Fin K'.n) := {vMap τ_i.1, vMap τ_i.2.1, vMap τ_i.2.2}
    rcases hOri.2.2.2.1 τ_i hτ_i with ⟨hne12, hne23, hne31⟩
    have hfi_card : f_i.card = 3 := by
      dsimp only [f_i]
      rw [Finset.card_insert_of_notMem (by simp [hvMap_inj.ne_iff, hne12, hne31.symm]),
          Finset.card_pair (hvMap_inj.ne hne23)]
    have hvu_fi : v_u ∈ f_i := by
      change v_u ∈ ({vMap τ_i.1, vMap τ_i.2.1, vMap τ_i.2.2} : Finset (Fin K'.n))
      rw [hf_eq]; simp
    have hfi_sub_C1 : f_i ⊆ C'₁ := by
      intro z hz
      dsimp only [f_i] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
    obtain ⟨⟨t_neg, ht_neg, hsub_neg, hsig_neg⟩, ⟨t_pos, ht_pos, hsub_pos, hsig_pos, _⟩⟩ :=
      hTwoTets τ_i hτ_i
    let T_fi := ((K'.tets.filter (fun t => decide (f_i ⊆ zhTetFinset t))).map zhTetFinset).toFinset
    have hTfi_card : T_fi.card = 2 := by
      have hlen2 := hNoBdry_vu f_i t_pos ht_pos hfi_card hvu_fi hsub_pos
      have hnd : ((K'.tets.filter (fun t => decide (f_i ⊆ zhTetFinset t))).map zhTetFinset).Nodup :=
        hTetSetNodup.sublist ((List.filter_sublist).map zhTetFinset)
      rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2]
    have hneg_ne_pos : zhTetFinset t_neg ≠ zhTetFinset t_pos := by
      intro hEq
      have hd1 : (zhTetFinset t_neg \ f_i).card = 1 := by
        rw [hCardSdiff hsub_neg, hTetCard4 t_neg ht_neg, hfi_card]
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (zhTetFinset t_neg \ f_i).card)
      have hz_neg : σ'_side z = -1 := hsig_neg z hz
      have hz_pos : σ'_side z = 1 := hsig_pos z (by rwa [← hEq])
      omega
    have hTfi_eq : ({zhTetFinset t_neg, zhTetFinset t_pos} : Finset _) = T_fi := by
      refine Finset.eq_of_subset_of_card_le (fun s hs => ?_)
        (by rw [hTfi_card, Finset.card_pair hneg_ne_pos])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rw [List.mem_toFinset]
      rcases hs with rfl | rfl
      · exact List.mem_map.mpr ⟨t_neg, List.mem_filter.mpr ⟨ht_neg, decide_eq_true hsub_neg⟩, rfl⟩
      · exact List.mem_map.mpr ⟨t_pos, List.mem_filter.mpr ⟨ht_pos, decide_eq_true hsub_pos⟩, rfl⟩
    have hUniqueSide : ∀ t ∈ K'.tets, f_i ⊆ zhTetFinset t →
        (∃ w ∈ zhTetFinset t, σ'_side w = sgn) →
        zhTetFinset t = (if b then zhTetFinset t_pos else zhTetFinset t_neg) := by
      intro t ht hsub ⟨w, hw_t, hw_sgn⟩
      have hw_not_fi : w ∉ f_i := fun hm =>
        hsgn_ne_zero (hw_sgn.symm.trans ((hSigZeroIff w).mpr (hfi_sub_C1 hm)))
      have ht_in : zhTetFinset t ∈ ({zhTetFinset t_neg, zhTetFinset t_pos} : Finset _) := by
        rw [hTfi_eq, List.mem_toFinset]
        exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
      by_cases hb : b = true
      · have hsgn1 : sgn = 1 := by simp [sgn, hb]
        simp only [hb, ↓reduceIte]
        rcases ht_in with h1 | h2
        · exfalso
          have hneg1 : σ'_side w = -1 := hsig_neg w (Finset.mem_sdiff.mpr ⟨h1 ▸ hw_t, hw_not_fi⟩)
          rw [hsgn1] at hw_sgn
          omega
        · exact h2
      · have hsgn1 : sgn = -1 := by simp [sgn, hb]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rcases ht_in with h1 | h2
        · exact h1
        · exfalso
          have hpos1 : σ'_side w = 1 := hsig_pos w (Finset.mem_sdiff.mpr ⟨h2 ▸ hw_t, hw_not_fi⟩)
          rw [hsgn1] at hw_sgn
          omega
    have hwL : (wChainOf (vOf i)).length - 1 < (wChainOf (vOf i)).length :=
      Nat.sub_lt (hmOf_pos i) Nat.one_pos
    have hcl10 := (hChainAt i).2.2.2.2.2.2.2.2.2 τ_i hτ_i h_ux hL hwL
    let tL := (tChainOf (vOf i))[(tChainOf (vOf i)).length - 1]'hL
    have htL_tets : tL ∈ K'.tets := htc_in_tets i _ hL
    have hsub_tL : f_i ⊆ zhTetFinset tL := by
      dsimp only [tL, f_i]; rw [hcl10]
      intro z hz; exact (hSet4Split _ _ _ _ z).mpr (Or.inl hz)
    have hex_tL : ∃ w ∈ zhTetFinset tL, σ'_side w = sgn := by
      refine ⟨(wChainOf (vOf i))[(wChainOf (vOf i)).length - 1]'hwL, ?_,
        (hWcSpec i _ (List.getElem_mem hwL)).2⟩
      dsimp only [tL]; rw [hcl10]; simp
    have h0_next_tc : 0 < (tChainOf (vOf i_next)).length := by have := hWcTc i_next; omega
    have hcl8 := (hChainAt i_next).2.2.2.2.2.2.2.1 τ_i hτ_i h_yu h0_next_tc h0
    let t0 := (tChainOf (vOf i_next))[0]'h0_next_tc
    have ht0_tets : t0 ∈ K'.tets := htc_in_tets i_next 0 h0_next_tc
    have hsub_t0 : f_i ⊆ zhTetFinset t0 := by
      dsimp only [t0, f_i]; rw [hcl8]
      intro z hz; exact (hSet4Split _ _ _ _ z).mpr (Or.inl hz)
    have hex_t0 : ∃ w ∈ zhTetFinset t0, σ'_side w = sgn := by
      refine ⟨(wChainOf (vOf i_next))[0]'h0, ?_,
        (hWcSpec i_next _ (List.getElem_mem h0)).2⟩
      dsimp only [t0]; rw [hcl8]; simp
    exact (hUniqueSide tL htL_tets hsub_tL hex_tL).trans
      (hUniqueSide t0 ht0_tets hsub_t0 hex_t0).symm

  
  let blockRaw : Fin us.length → List (Finset (Fin K'.n)) :=
    fun i => (List.finRange (mOf i)).flatMap (fun r => [s3At i r, s2At i r])
  let cyc_raw : List (Finset (Fin K'.n)) := (List.finRange us.length).flatMap blockRaw

  have hDropLastBlock : ∀ i : Fin us.length,
      (fc1cEdgeRimSimps (vMap u) (vMap (vOf i)) (tChainOf (vOf i)) (wChainOf (vOf i))).dropLast =
        blockRaw i := by
    intro i
    have htc_ne : tChainOf (vOf i) ≠ [] :=
      List.ne_nil_of_length_pos (by have := hTcLen2 i; omega)
    dsimp only [fc1cEdgeRimSimps, blockRaw]
    rw [List.getLast?_eq_some_getLast htc_ne]
    dsimp only
    rw [hDropLastSnoc]
    refine List.flatMap_congr (fun r _ => ?_)
    have hwc_tc : (wChainOf (vOf i)).length + 1 = (tChainOf (vOf i)).length := hWcTc i
    have htr : r.val < (tChainOf (vOf i)).length := by have := r.isLt; omega
    rw [hGetDEq (tChainOf (vOf i)) r.val _ htr]

  have hDropLastAll :
      (List.finRange us.length).flatMap (fun i =>
        let v := us[i.val]'i.isLt
        (fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)).dropLast) = cyc_raw :=
    List.flatMap_congr (fun i _ => hDropLastBlock i)

  
  have hs3_card4 : ∀ (i : Fin us.length) (r : Fin (mOf i)), (s3At i r).card = 4 := by
    intro i r
    have htr : r.val < (tChainOf (vOf i)).length := by have := hWcTc i; have := r.isLt; omega
    exact hTetCard4 _ (htc_in_tets i r.val htr)

  have hs2_card3 : ∀ (i : Fin us.length) (r : Fin (mOf i)), (s2At i r).card = 3 := by
    intro i r
    have hy_Bu := hvOf_Bu i
    have hw_Vint := hwc_in_Vint i r
    have hy_ne_vu : vMap (vOf i) ≠ v_u := hBu_ne_vu _ hy_Bu
    have hw_ne_vu : (wChainOf (vOf i))[r.val]'r.isLt ≠ v_u := hVint_ne_vu _ hw_Vint
    have hw_ne_y : (wChainOf (vOf i))[r.val]'r.isLt ≠ vMap (vOf i) :=
      fun hEq => hVint_not_C1 _ hw_Vint (hEq ▸ hBu_sub_C1 hy_Bu)
    dsimp only [s2At]
    rw [Finset.card_insert_of_notMem (by simp [hy_ne_vu.symm, hw_ne_vu.symm]),
        Finset.card_pair hw_ne_y.symm]

  have hs3_ne_s2 : ∀ i r i' r', s3At i r ≠ s2At i' r' := by
    intro i r i' r' hEq
    have := congrArg Finset.card hEq
    rw [hs3_card4, hs2_card3] at this; omega

  have hs2_inj : ∀ (i : Fin us.length) (r : Fin (mOf i))
      (i' : Fin us.length) (r' : Fin (mOf i')),
      s2At i r = s2At i' r' → i = i' ∧ r.val = r'.val := by
    intro i r i' r' hEq
    have hy_in : vMap (vOf i) ∈ s2At i' r' := by rw [← hEq]; simp [s2At]
    simp only [s2At, Finset.mem_insert, Finset.mem_singleton] at hy_in
    have hy_eq : vMap (vOf i) = vMap (vOf i') := by
      rcases hy_in with h1 | h2 | h3
      · exact False.elim (hBu_ne_vu _ (hvOf_Bu i) h1)
      · exact h2
      · exact False.elim ((hWcSpec i' _ (List.getElem_mem r'.isLt)).1
          (h3 ▸ hBu_sub_C1 (hvOf_Bu i)))
    have hi_eq : i = i' :=
      Fin.ext (hNodupInj hus_nd i.val i'.val i.isLt i'.isLt (hvMap_inj hy_eq))
    subst i'
    have hw_in : (wChainOf (vOf i))[r.val]'r.isLt ∈ s2At i r' := by rw [← hEq]; simp [s2At]
    simp only [s2At, Finset.mem_insert, Finset.mem_singleton] at hw_in
    have hw_not_C1 := (hWcSpec i _ (List.getElem_mem r.isLt)).1
    have hw_eq : (wChainOf (vOf i))[r.val]'r.isLt = (wChainOf (vOf i))[r'.val]'r'.isLt := by
      rcases hw_in with h1 | h2 | h3
      · exact False.elim (hw_not_C1 (h1 ▸ hvu_in_C1))
      · exact False.elim (hw_not_C1 (h2 ▸ hBu_sub_C1 (hvOf_Bu i)))
      · exact h3
    exact ⟨rfl, hNodupInj (hWcNd i) r.val r'.val r.isLt r'.isLt hw_eq⟩

  have hs3_inj : ∀ (i : Fin us.length) (r : Fin (mOf i))
      (i' : Fin us.length) (r' : Fin (mOf i')),
      s3At i r = s3At i' r' → i = i' ∧ r.val = r'.val := by
    intro i r i' r' hEq
    have hi_eq : i = i' := by
      rcases r with ⟨_ | r₀, hr⟩ <;> rcases r' with ⟨_ | r'₀, hr'⟩
      · 
        have h1 : vMap (vOf i) ∈ s3At i' ⟨0, hr'⟩ := by
          rw [← hEq, hs3_zero i hr]; simp
        rw [hs3_zero i' hr'] at h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        have hi_or : i.val = (i'.val + us.length - 1) % us.length ∨ i.val = i'.val := by
          rcases h1 with h | h | h | h
          · exact False.elim (hBu_ne_vu _ (hvOf_Bu i) h)
          · exact Or.inl (hNodupInj hus_nd _ _ i.isLt (hPrevLt i'.val) (hvMap_inj h))
          · exact Or.inr (hNodupInj hus_nd _ _ i.isLt i'.isLt (hvMap_inj h))
          · exact False.elim ((hWcSpec i' _ (List.getElem_mem hr')).1 (h ▸ hBu_sub_C1 (hvOf_Bu i)))
        have h2 : vMap (vOf i') ∈ s3At i ⟨0, hr⟩ := by
          rw [hEq, hs3_zero i' hr']; simp
        rw [hs3_zero i hr] at h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        have hi'_or : i'.val = (i.val + us.length - 1) % us.length ∨ i'.val = i.val := by
          rcases h2 with h | h | h | h
          · exact False.elim (hBu_ne_vu _ (hvOf_Bu i') h)
          · exact Or.inl (hNodupInj hus_nd _ _ i'.isLt (hPrevLt i.val) (hvMap_inj h))
          · exact Or.inr (hNodupInj hus_nd _ _ i'.isLt i.isLt (hvMap_inj h))
          · exact False.elim ((hWcSpec i _ (List.getElem_mem hr)).1 (h ▸ hBu_sub_C1 (hvOf_Bu i')))
        apply Fin.ext
        by_contra hne
        rcases hi_or with hp1 | heq1
        · rcases hi'_or with hp2 | heq2
          · exact hNoMutualPrev i.val i'.val i.isLt i'.isLt hne ⟨hp1, hp2⟩
          · exact hne heq2.symm
        · exact hne heq1
      · 
        exfalso
        let ip : Fin us.length := ⟨(i.val + us.length - 1) % us.length, hPrevLt i.val⟩
        have hyp_in : vMap (vOf ip) ∈ s3At i' ⟨r'₀ + 1, hr'⟩ := by
          rw [← hEq, hs3_zero i hr]; simp [vOf, ip]
        have hyi_in : vMap (vOf i) ∈ s3At i' ⟨r'₀ + 1, hr'⟩ := by
          rw [← hEq, hs3_zero i hr]; simp
        rw [hs3_succ i' r'₀ hr'] at hyp_in hyi_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyp_in hyi_in
        have hyp_eq : vMap (vOf ip) = vMap (vOf i') := by
          rcases hyp_in with h | h | h | h
          · exact False.elim (hBu_ne_vu _ (hvOf_Bu ip) h)
          · exact h
          · exact False.elim ((hWcSpec i' _ (List.getElem_mem _)).1 (h ▸ hBu_sub_C1 (hvOf_Bu ip)))
          · exact False.elim ((hWcSpec i' _ (List.getElem_mem _)).1 (h ▸ hBu_sub_C1 (hvOf_Bu ip)))
        have hyi_eq : vMap (vOf i) = vMap (vOf i') := by
          rcases hyi_in with h | h | h | h
          · exact False.elim (hBu_ne_vu _ (hvOf_Bu i) h)
          · exact h
          · exact False.elim ((hWcSpec i' _ (List.getElem_mem _)).1 (h ▸ hBu_sub_C1 (hvOf_Bu i)))
          · exact False.elim ((hWcSpec i' _ (List.getElem_mem _)).1 (h ▸ hBu_sub_C1 (hvOf_Bu i)))
        have hip_eq_i : ip.val = i.val :=
          hNodupInj hus_nd ip.val i.val ip.isLt i.isLt (hvMap_inj (hyp_eq.trans hyi_eq.symm))
        exact hPrevNeSelf i.val i.isLt hip_eq_i
      · 
        exfalso
        let i'p : Fin us.length := ⟨(i'.val + us.length - 1) % us.length, hPrevLt i'.val⟩
        have hyp_in : vMap (vOf i'p) ∈ s3At i ⟨r₀ + 1, hr⟩ := by
          rw [hEq, hs3_zero i' hr']; simp [vOf, i'p]
        have hyi_in : vMap (vOf i') ∈ s3At i ⟨r₀ + 1, hr⟩ := by
          rw [hEq, hs3_zero i' hr']; simp
        rw [hs3_succ i r₀ hr] at hyp_in hyi_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyp_in hyi_in
        have hyp_eq : vMap (vOf i'p) = vMap (vOf i) := by
          rcases hyp_in with h | h | h | h
          · exact False.elim (hBu_ne_vu _ (hvOf_Bu i'p) h)
          · exact h
          · exact False.elim ((hWcSpec i _ (List.getElem_mem _)).1 (h ▸ hBu_sub_C1 (hvOf_Bu i'p)))
          · exact False.elim ((hWcSpec i _ (List.getElem_mem _)).1 (h ▸ hBu_sub_C1 (hvOf_Bu i'p)))
        have hyi_eq : vMap (vOf i') = vMap (vOf i) := by
          rcases hyi_in with h | h | h | h
          · exact False.elim (hBu_ne_vu _ (hvOf_Bu i') h)
          · exact h
          · exact False.elim ((hWcSpec i _ (List.getElem_mem _)).1 (h ▸ hBu_sub_C1 (hvOf_Bu i')))
          · exact False.elim ((hWcSpec i _ (List.getElem_mem _)).1 (h ▸ hBu_sub_C1 (hvOf_Bu i')))
        have hip_eq_i : i'p.val = i'.val :=
          hNodupInj hus_nd i'p.val i'.val i'p.isLt i'.isLt (hvMap_inj (hyp_eq.trans hyi_eq.symm))
        exact hPrevNeSelf i'.val i'.isLt hip_eq_i
      · 
        have hy_in : vMap (vOf i) ∈ s3At i' ⟨r'₀ + 1, hr'⟩ := by
          rw [← hEq, hs3_succ i r₀ hr]; simp
        rw [hs3_succ i' r'₀ hr'] at hy_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
        have hy_eq : vMap (vOf i) = vMap (vOf i') := by
          rcases hy_in with h | h | h | h
          · exact False.elim (hBu_ne_vu _ (hvOf_Bu i) h)
          · exact h
          · exact False.elim ((hWcSpec i' _ (List.getElem_mem _)).1 (h ▸ hBu_sub_C1 (hvOf_Bu i)))
          · exact False.elim ((hWcSpec i' _ (List.getElem_mem _)).1 (h ▸ hBu_sub_C1 (hvOf_Bu i)))
        exact Fin.ext (hNodupInj hus_nd i.val i'.val i.isLt i'.isLt (hvMap_inj hy_eq))
    subst i'
    have htr : r.val < ((tChainOf (vOf i)).map zhTetFinset).length := by
      rw [List.length_map]; have := hWcTc i; have := r.isLt; omega
    have htr' : r'.val < ((tChainOf (vOf i)).map zhTetFinset).length := by
      rw [List.length_map]; have := hWcTc i; have := r'.isLt; omega
    have hmap_eq : ((tChainOf (vOf i)).map zhTetFinset)[r.val]'htr =
        ((tChainOf (vOf i)).map zhTetFinset)[r'.val]'htr' := by
      simp only [List.getElem_map]
      exact hEq
    exact ⟨rfl, hNodupInj (hTcMapNd i) r.val r'.val htr htr' hmap_eq⟩

  have hBlockNodup : ∀ i : Fin us.length, (blockRaw i).Nodup := by
    intro i
    dsimp only [blockRaw]
    rw [List.nodup_flatMap]
    refine ⟨fun r _ => ?_, (List.nodup_finRange _).pairwise_of_forall_ne (fun r₁ _ r₂ _ hne => ?_)⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      exact hs3_ne_s2 i r i r
    · intro s hs₁ hs₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs₁ hs₂
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with h | h
      · exact hne (Fin.ext (hs3_inj i r₁ i r₂ h).2)
      · exact hs3_ne_s2 i r₁ i r₂ h
      · exact hs3_ne_s2 i r₂ i r₁ h.symm
      · exact hne (Fin.ext (hs2_inj i r₁ i r₂ h).2)

  have hCycRawNodup : cyc_raw.Nodup := by
    dsimp only [cyc_raw]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => hBlockNodup i,
      (List.nodup_finRange _).pairwise_of_forall_ne (fun i₁ _ i₂ _ hne => ?_)⟩
    intro s hs₁ hs₂
    rcases List.mem_flatMap.mp hs₁ with ⟨r₁, _, hp₁⟩
    rcases List.mem_flatMap.mp hs₂ with ⟨r₂, _, hp₂⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h
    · exact hne (hs3_inj i₁ r₁ i₂ r₂ h).1
    · exact hs3_ne_s2 i₁ r₁ i₂ r₂ h
    · exact hs3_ne_s2 i₂ r₂ i₁ r₁ h.symm
    · exact hne (hs2_inj i₁ r₁ i₂ r₂ h).1

  
  have hCycRaw_sd : ∀ s ∈ cyc_raw, s ∈ S_sd := by
    intro s hs
    rcases List.mem_flatMap.mp hs with ⟨i, _, hs_blk⟩
    rcases List.mem_flatMap.mp hs_blk with ⟨r, _, hs_pair⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_pair
    rcases hs_pair with rfl | rfl
    · exact hs3_sd i r
    · exact hs2_sd i r

  let cyc_lid : List (Fin N) :=
    cyc_raw.attach.map (fun x => fc1cSdEquiv K' ⟨x.1, hCycRaw_sd x.1 x.2⟩)

  have hCycMap : cyc_lid.map simpOf = cyc_raw := by
    dsimp only [cyc_lid]
    rw [List.map_map]
    have hcomp : (simpOf ∘ fun x : {s // s ∈ cyc_raw} =>
        fc1cSdEquiv K' ⟨x.1, hCycRaw_sd x.1 x.2⟩) = Subtype.val := by
      funext x
      exact hjOf_spec x.1 (hCycRaw_sd x.1 x.2)
    rw [hcomp, List.attach_map_subtype_val]

  have hCycLenEq : cyc_lid.length = cyc_raw.length := by
    have h := congrArg List.length hCycMap
    simpa only [List.length_map] using h

  have hCycNodup : cyc_lid.Nodup :=
    List.Nodup.of_map simpOf (by rwa [hCycMap])

  
  have hPairLen : ∀ {α : Type} (m : ℕ) (A B : Fin m → α),
      ((List.finRange m).flatMap (fun r => [A r, B r])).length = 2 * m := by
    intro α m
    induction m with
    | zero => intro A B; rfl
    | succ m' ih =>
      intro A B
      rw [List.finRange_succ, List.flatMap_cons, hFlatMapMap, List.length_append,
          ih (fun r => A r.succ) (fun r => B r.succ)]
      simp only [List.length_cons, List.length_nil]
      omega

  have hPairGet : ∀ {α : Type} (m : ℕ) (A B : Fin m → α) (q : ℕ) (hq2 : q < 2 * m)
      (hq : q < ((List.finRange m).flatMap (fun r => [A r, B r])).length),
      ((List.finRange m).flatMap (fun r => [A r, B r]))[q]'hq =
        if q % 2 = 0 then A ⟨q / 2, by omega⟩ else B ⟨q / 2, by omega⟩ := by
    intro α m
    induction m with
    | zero => intro A B q hq2; omega
    | succ m' ih =>
      intro A B q hq2 hq
      have hstep : (List.finRange (m' + 1)).flatMap (fun r => [A r, B r]) =
          A 0 :: B 0 :: (List.finRange m').flatMap (fun r => [A r.succ, B r.succ]) := by
        rw [List.finRange_succ, List.flatMap_cons, hFlatMapMap]
        rfl
      have hlen_rhs : (A 0 :: B 0 :: (List.finRange m').flatMap (fun r => [A r.succ, B r.succ])).length =
          2 * (m' + 1) := by rw [← hstep, hPairLen]
      rcases q with _ | _ | q'
      · rw [hListEqGet hstep 0 hq (by omega)]
        simp only [List.getElem_cons_zero, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
        rfl
      · rw [hListEqGet hstep 1 hq (by omega)]
        have h12 : ¬ (1 % 2 = 0) := by decide
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, h12, ↓reduceIte]
        rfl
      · rw [hListEqGet hstep (q' + 2) hq (by omega)]
        simp only [List.getElem_cons_succ]
        rw [ih (fun r => A r.succ) (fun r => B r.succ) q' (by omega)]
        have hdiv : (q' + 2) / 2 = q' / 2 + 1 := by omega
        have hmod2 : (q' + 2) % 2 = q' % 2 := by omega
        by_cases hev : q' % 2 = 0
        · simp only [hmod2, hev, ↓reduceIte]; congr 1; ext; simp [hdiv]
        · simp only [hmod2, hev, ↓reduceIte]; congr 1; ext; simp [hdiv]

  have hGetAppendLeft : ∀ {α : Type} (xs ys : List α) (p : ℕ) (hp : p < xs.length)
      (hp' : p < (xs ++ ys).length), (xs ++ ys)[p]'hp' = xs[p]'hp := by
    intro α xs ys p hp hp'
    induction xs generalizing p with
    | nil => simp at hp
    | cons a tl ih =>
      cases p with
      | zero => rfl
      | succ p₀ => exact ih p₀ (Nat.lt_of_succ_lt_succ hp) _

  have hGetAppendRight : ∀ {α : Type} (xs ys : List α) (p : ℕ) (hle : xs.length ≤ p)
      (hp' : p < (xs ++ ys).length),
      (xs ++ ys)[p]'hp' = ys[p - xs.length]'(by rw [List.length_append] at hp'; omega) := by
    intro α xs ys p hle hp'
    induction xs generalizing p with
    | nil => simp
    | cons a tl ih =>
      cases p with
      | zero => simp at hle
      | succ p₀ =>
        simp only [List.cons_append, List.length_cons, List.getElem_cons_succ,
          Nat.succ_sub_succ_eq_sub]
        exact ih p₀ (Nat.le_of_succ_le_succ hle) _

  have hFlattenPos : ∀ {α : Type} (bs : List (List α)),
      0 < bs.length → (∀ B ∈ bs, 0 < B.length) → 0 < bs.flatten.length := by
    intro α bs hbs hB
    cases bs with
    | nil => simp at hbs
    | cons B₀ tl =>
      rw [List.flatten_cons, List.length_append]
      have h0 := hB B₀ (by simp)
      omega

  have hFlattenFirst : ∀ {α : Type} (bs : List (List α)) (hbs : 0 < bs.length)
      (hB : ∀ B ∈ bs, 0 < B.length) (h0 : 0 < bs.flatten.length),
      bs.flatten[0]'h0 = (bs[0]'hbs)[0]'(hB _ (List.getElem_mem hbs)) := by
    intro α bs hbs hB h0
    cases bs with
    | nil => simp at hbs
    | cons B₀ tl =>
      have hB0 : 0 < B₀.length := hB B₀ (by simp)
      have h1 := hListEqGet (List.flatten_cons (l := B₀) (L := tl)) 0 h0
        (by rw [List.length_append]; omega)
      rw [h1, hGetAppendLeft B₀ tl.flatten 0 hB0]
      rfl

  have hFlattenLast : ∀ {α : Type} (bs : List (List α)) (hbs : 0 < bs.length)
      (hB : ∀ B ∈ bs, 0 < B.length) (hL : bs.flatten.length - 1 < bs.flatten.length),
      bs.flatten[bs.flatten.length - 1]'hL =
        (bs[bs.length - 1]'(Nat.sub_lt hbs Nat.one_pos))[
          (bs[bs.length - 1]'(Nat.sub_lt hbs Nat.one_pos)).length - 1]'(
          Nat.sub_lt (hB _ (List.getElem_mem (Nat.sub_lt hbs Nat.one_pos))) Nat.one_pos) := by
    intro α bs hbs hB hL
    induction bs with
    | nil => simp at hbs
    | cons B₀ tl ih =>
      cases tl with
      | nil =>
        have hstep : ([B₀] : List (List α)).flatten = B₀ := by simp
        have hlen : ([B₀] : List (List α)).flatten.length - 1 = B₀.length - 1 := by simp
        have hB0 : 0 < B₀.length := hB B₀ (by simp)
        calc ([B₀] : List (List α)).flatten[([B₀] : List (List α)).flatten.length - 1]'hL
            = B₀[([B₀] : List (List α)).flatten.length - 1]'(by simpa only [hstep] using hL) :=
              hListEqGet hstep _ hL _
          _ = B₀[B₀.length - 1]'(Nat.sub_lt hB0 Nat.one_pos) := hIdxEq B₀ hlen _ _
      | cons B₁ tl' =>
        have htl_pos : 0 < (B₁ :: tl').length := by simp
        have hB_tl : ∀ B ∈ B₁ :: tl', 0 < B.length := fun B hm => hB B (by simp [hm])
        have hfl_tl_pos : 0 < (B₁ :: tl').flatten.length := hFlattenPos (B₁ :: tl') htl_pos hB_tl
        have hlen_eq : (B₀ :: B₁ :: tl').flatten.length =
            B₀.length + (B₁ :: tl').flatten.length := by simp [List.flatten_cons]
        have hle : B₀.length ≤ (B₀ :: B₁ :: tl').flatten.length - 1 := by omega
        have hsub : (B₀ :: B₁ :: tl').flatten.length - 1 - B₀.length =
            (B₁ :: tl').flatten.length - 1 := by omega
        have h1 := hListEqGet (List.flatten_cons) ((B₀ :: B₁ :: tl').flatten.length - 1) hL
          (by rw [List.length_append]; omega)
        rw [h1, hGetAppendRight B₀ (B₁ :: tl').flatten _ hle,
            hIdxEq (B₁ :: tl').flatten hsub _ (Nat.sub_lt hfl_tl_pos Nat.one_pos),
            ih htl_pos hB_tl (Nat.sub_lt hfl_tl_pos Nat.one_pos)]
        rfl

  have hFlattenLinear : ∀ {α : Type} (R : α → α → Prop) (bs : List (List α))
      (hB : ∀ B ∈ bs, 0 < B.length),
      (∀ (i : ℕ) (hi : i < bs.length) (q : ℕ) (hq : q + 1 < (bs[i]'hi).length),
        R ((bs[i]'hi)[q]'(Nat.lt_of_succ_lt hq)) ((bs[i]'hi)[q + 1]'hq)) →
      (∀ (i : ℕ) (hi1 : i + 1 < bs.length),
        R ((bs[i]'(Nat.lt_of_succ_lt hi1))[(bs[i]'(Nat.lt_of_succ_lt hi1)).length - 1]'(
            Nat.sub_lt (hB _ (List.getElem_mem (Nat.lt_of_succ_lt hi1))) Nat.one_pos))
          ((bs[i + 1]'hi1)[0]'(hB _ (List.getElem_mem hi1)))) →
      ∀ (p : ℕ) (hp1 : p + 1 < bs.flatten.length),
        R (bs.flatten[p]'(Nat.lt_of_succ_lt hp1)) (bs.flatten[p + 1]'hp1) := by
    intro α R bs hB hIntra hInterLinear
    induction bs with
    | nil => intro p hp1; simp at hp1
    | cons B₀ tl ih =>
      intro p hp1
      have hB0 : 0 < B₀.length := hB B₀ (by simp)
      have hB_tl : ∀ B ∈ tl, 0 < B.length := fun B hm => hB B (by simp [hm])
      have hlen_eq : (B₀ :: tl).flatten.length = B₀.length + tl.flatten.length := by
        simp [List.flatten_cons]
      have hp_eq := hListEqGet (List.flatten_cons) p (Nat.lt_of_succ_lt hp1)
        (by rw [List.length_append]; omega)
      have hp1_eq := hListEqGet (List.flatten_cons) (p + 1) hp1
        (by rw [List.length_append]; omega)
      rw [hp_eq, hp1_eq]
      by_cases hlt : p + 1 < B₀.length
      · rw [hGetAppendLeft B₀ tl.flatten p (Nat.lt_of_succ_lt hlt),
            hGetAppendLeft B₀ tl.flatten (p + 1) hlt]
        exact hIntra 0 (by simp) p hlt
      · by_cases heq : p + 1 = B₀.length
        · have hp_last : p = B₀.length - 1 := by omega
          have hfl_tl_pos : 0 < tl.flatten.length := by omega
          have htl_pos : 0 < tl.length := by
            cases tl with
            | nil => simp at hfl_tl_pos
            | cons _ _ => simp
          rw [hGetAppendLeft B₀ tl.flatten p (by omega),
              hIdxEq B₀ hp_last _ (Nat.sub_lt hB0 Nat.one_pos),
              hGetAppendRight B₀ tl.flatten (p + 1) (by omega),
              hIdxEq tl.flatten (by omega : p + 1 - B₀.length = 0) _ hfl_tl_pos,
              hFlattenFirst tl htl_pos hB_tl hfl_tl_pos]
          exact hInterLinear 0 (Nat.succ_lt_succ htl_pos)
        · have hle : B₀.length ≤ p := by omega
          have hsub_succ : p + 1 - B₀.length = (p - B₀.length) + 1 := by omega
          have hq1 : (p - B₀.length) + 1 < tl.flatten.length := by omega
          rw [hGetAppendRight B₀ tl.flatten p hle,
              hGetAppendRight B₀ tl.flatten (p + 1) (by omega),
              hIdxEq tl.flatten hsub_succ _ hq1]
          exact ih hB_tl
            (fun i hi q hq => hIntra (i + 1) (Nat.succ_lt_succ hi) q hq)
            (fun i hi1 => hInterLinear (i + 1) (Nat.succ_lt_succ hi1))
            (p - B₀.length) hq1

  have hFlattenCyc : ∀ {α : Type} (R : α → α → Prop) (bs : List (List α))
      (hbs : 0 < bs.length) (hB : ∀ B ∈ bs, 0 < B.length),
      (∀ (i : ℕ) (hi : i < bs.length) (q : ℕ) (hq : q + 1 < (bs[i]'hi).length),
        R ((bs[i]'hi)[q]'(Nat.lt_of_succ_lt hq)) ((bs[i]'hi)[q + 1]'hq)) →
      (∀ (i : ℕ) (hi : i < bs.length),
        R ((bs[i]'hi)[(bs[i]'hi).length - 1]'(
            Nat.sub_lt (hB _ (List.getElem_mem hi)) Nat.one_pos))
          ((bs[(i + 1) % bs.length]'(Nat.mod_lt _ hbs))[0]'(
            hB _ (List.getElem_mem (Nat.mod_lt _ hbs))))) →
      ∀ (p : ℕ) (hp : p < bs.flatten.length),
        R (bs.flatten[p]'hp)
          (bs.flatten[(p + 1) % bs.flatten.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hp))) := by
    intro α R bs hbs hB hIntra hInter p hp
    by_cases hp1 : p + 1 < bs.flatten.length
    · have hmod : (p + 1) % bs.flatten.length = p + 1 := Nat.mod_eq_of_lt hp1
      rw [hIdxEq bs.flatten hmod _ hp1]
      refine hFlattenLinear R bs hB hIntra (fun i hi1 => ?_) p hp1
      have hmod_i : (i + 1) % bs.length = i + 1 := Nat.mod_eq_of_lt hi1
      have h := hInter i (Nat.lt_of_succ_lt hi1)
      have heq0 : (bs[(i + 1) % bs.length]'(Nat.mod_lt _ hbs))[0]'(
          hB _ (List.getElem_mem (Nat.mod_lt _ hbs))) =
          (bs[i + 1]'hi1)[0]'(hB _ (List.getElem_mem hi1)) := by
        have hB_eq : bs[(i + 1) % bs.length]'(Nat.mod_lt _ hbs) = bs[i + 1]'hi1 :=
          hIdxEq bs hmod_i _ _
        exact hListEqGet hB_eq 0 _ _
      rwa [heq0] at h
    · have hp_last : p = bs.flatten.length - 1 := by omega
      have hp1_eq : p + 1 = bs.flatten.length := by omega
      have hmod0 : (p + 1) % bs.flatten.length = 0 := by rw [hp1_eq, Nat.mod_self]
      have hfl_pos : 0 < bs.flatten.length := Nat.zero_lt_of_lt hp
      rw [hIdxEq bs.flatten hp_last _ (Nat.sub_lt hfl_pos Nat.one_pos),
          hIdxEq bs.flatten hmod0 _ hfl_pos,
          hFlattenLast bs hbs hB (Nat.sub_lt hfl_pos Nat.one_pos),
          hFlattenFirst bs hbs hB hfl_pos]
      have h := hInter (bs.length - 1) (Nat.sub_lt hbs Nat.one_pos)
      have hmod_bs : (bs.length - 1 + 1) % bs.length = 0 := by
        rw [Nat.sub_add_cancel hbs, Nat.mod_self]
      have heq0 : (bs[(bs.length - 1 + 1) % bs.length]'(Nat.mod_lt _ hbs))[0]'(
          hB _ (List.getElem_mem (Nat.mod_lt _ hbs))) =
          (bs[0]'hbs)[0]'(hB _ (List.getElem_mem hbs)) := by
        have hB_eq : bs[(bs.length - 1 + 1) % bs.length]'(Nat.mod_lt _ hbs) = bs[0]'hbs :=
          hIdxEq bs hmod_bs _ _
        exact hListEqGet hB_eq 0 _ _
      rwa [heq0] at h

  
  let bs_raw : List (List (Finset (Fin K'.n))) := (List.finRange us.length).map blockRaw
  have hCycRaw_eq_flatten : cyc_raw = bs_raw.flatten :=
    hFlatMapEqFlatten (List.finRange us.length) blockRaw
  have hbs_len : bs_raw.length = us.length := by simp [bs_raw]
  have hbs_pos : 0 < bs_raw.length := by rw [hbs_len]; exact hus_pos
  have hBlockLen : ∀ i : Fin us.length, (blockRaw i).length = 2 * mOf i :=
    fun i => hPairLen (mOf i) (s3At i) (s2At i)
  have hB_pos : ∀ B ∈ bs_raw, 0 < B.length := by
    intro B hB
    rcases List.mem_map.mp hB with ⟨i, _, rfl⟩
    rw [hBlockLen i]
    have := hmOf_pos i; omega

  let RBdry : Finset (Fin K'.n) → Finset (Fin K'.n) → Prop :=
    fun s_a s_b => ∀ j_a j_b : Fin N, simpOf j_a = s_a → simpOf j_b = s_b →
      ({j_a, j_b} : Finset (Fin N)) ∈ surf2BdryEdges N L_lid

  have hRawCycSteps : ∀ (p : ℕ) (hp : p < cyc_raw.length),
      RBdry (cyc_raw[p]'hp)
        (cyc_raw[(p + 1) % cyc_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hp))) := by
    intro p hp
    have hp_fl : p < bs_raw.flatten.length := hCycRaw_eq_flatten ▸ hp
    have hmod_eq : (p + 1) % cyc_raw.length = (p + 1) % bs_raw.flatten.length := by
      rw [hCycRaw_eq_flatten]
    have h1 : cyc_raw[p]'hp = bs_raw.flatten[p]'hp_fl :=
      hListEqGet hCycRaw_eq_flatten p hp hp_fl
    have h2 : cyc_raw[(p + 1) % cyc_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hp)) =
        bs_raw.flatten[(p + 1) % bs_raw.flatten.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hp_fl)) := by
      rw [hListEqGet hCycRaw_eq_flatten ((p + 1) % cyc_raw.length) _
          (by rw [← hCycRaw_eq_flatten]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hp))]
      exact hIdxEq bs_raw.flatten hmod_eq _ _
    rw [h1, h2]
    refine hFlattenCyc RBdry bs_raw hbs_pos hB_pos ?_ ?_ p hp_fl
    · 
      intro idx hidx q hq j_a j_b hja hjb
      have hidx_us : idx < us.length := hbs_len ▸ hidx
      let i : Fin us.length := ⟨idx, hidx_us⟩
      have hbi : bs_raw[idx]'hidx = blockRaw i := by simp [bs_raw, i]
      have hq2 : q + 1 < 2 * mOf i := by rw [← hBlockLen i, ← hbi]; exact hq
      have hqa : (bs_raw[idx]'hidx)[q]'(Nat.lt_of_succ_lt hq) =
          if q % 2 = 0 then s3At i ⟨q / 2, by omega⟩ else s2At i ⟨q / 2, by omega⟩ := by
        rw [hListEqGet hbi q _ (by rw [hBlockLen i]; omega)]
        exact hPairGet (mOf i) (s3At i) (s2At i) q (by omega) _
      have hqb : (bs_raw[idx]'hidx)[q + 1]'hq =
          if (q + 1) % 2 = 0 then s3At i ⟨(q + 1) / 2, by omega⟩
          else s2At i ⟨(q + 1) / 2, by omega⟩ := by
        rw [hListEqGet hbi (q + 1) _ (by rw [hBlockLen i]; omega)]
        exact hPairGet (mOf i) (s3At i) (s2At i) (q + 1) hq2 _
      rw [hqa] at hja
      rw [hqb] at hjb
      by_cases hev : q % 2 = 0
      · 
        have hodd : ¬ ((q + 1) % 2 = 0) := by omega
        have hdiv_eq : (q + 1) / 2 = q / 2 := by omega
        simp only [hev, ↓reduceIte] at hja
        simp only [hodd, ↓reduceIte] at hjb
        let r : Fin (mOf i) := ⟨q / 2, by omega⟩
        have hjb' : simpOf j_b = s2At i r := hjb.trans (by congr 1; ext; exact hdiv_eq)
        have htr : r.val < (tChainOf (vOf i)).length := by have := hWcTc i; have := r.isLt; omega
        rw [Finset.pair_comm]
        exact (hBdryEdgesIff _).mpr ⟨j_b, j_a, (tChainOf (vOf i))[r.val]'htr,
          vMap (vOf i), (wChainOf (vOf i))[r.val]'r.isLt,
          htc_in_tets i r.val htr, hvOf_Bu i, hwc_in_Vint i r,
          hs2_sub_s3 i r, hjb', hja, rfl⟩
      · 
        have hev1 : (q + 1) % 2 = 0 := by omega
        have hdiv_succ : (q + 1) / 2 = q / 2 + 1 := by omega
        have hr1 : q / 2 + 1 < mOf i := by omega
        simp only [hev, ↓reduceIte] at hja
        simp only [hev1, ↓reduceIte] at hjb
        let r₀ : Fin (mOf i) := ⟨q / 2, by omega⟩
        have hjb' : simpOf j_b = s3At i ⟨q / 2 + 1, hr1⟩ :=
          hjb.trans (by congr 1; ext; exact hdiv_succ)
        have htr1 : q / 2 + 1 < (tChainOf (vOf i)).length := by have := hWcTc i; omega
        refine (hBdryEdgesIff _).mpr ⟨j_a, j_b, (tChainOf (vOf i))[q / 2 + 1]'htr1,
          vMap (vOf i), (wChainOf (vOf i))[q / 2]'(Nat.lt_of_succ_lt hr1),
          htc_in_tets i (q / 2 + 1) htr1, hvOf_Bu i, hwc_in_Vint i r₀, ?_, hja, hjb', rfl⟩
        change s2At i r₀ ⊆ s3At i ⟨q / 2 + 1, hr1⟩
        rw [hs3_succ i (q / 2) hr1]
        intro z hz
        simp only [s2At, r₀, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> simp
    · 
      intro idx hidx j_a j_b hja hjb
      have hidx_us : idx < us.length := hbs_len ▸ hidx
      let i : Fin us.length := ⟨idx, hidx_us⟩
      let i_next : Fin us.length := ⟨(idx + 1) % us.length, Nat.mod_lt _ hus_pos⟩
      have hbi : bs_raw[idx]'hidx = blockRaw i := by simp [bs_raw, i]
      have hmod_eq : (idx + 1) % bs_raw.length = i_next.val := by simp [hbs_len, i_next]
      have hb_next : bs_raw[(idx + 1) % bs_raw.length]'(Nat.mod_lt _ hbs_pos) = blockRaw i_next := by
        rw [hIdxEq bs_raw hmod_eq _ (by rw [hbs_len]; exact i_next.isLt)]
        simp [bs_raw, i_next]
      have hm_pos := hmOf_pos i
      have hm_next_pos := hmOf_pos i_next
      have hlast_eq : (bs_raw[idx]'hidx)[(bs_raw[idx]'hidx).length - 1]'(
          Nat.sub_lt (hB_pos _ (List.getElem_mem hidx)) Nat.one_pos) =
          s2At i ⟨mOf i - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ := by
        have hlen_i : (bs_raw[idx]'hidx).length - 1 = 2 * mOf i - 1 := by
          rw [hbi, hBlockLen i]
        have hodd_last : ¬ ((2 * mOf i - 1) % 2 = 0) := by omega
        rw [hListEqGet hbi _ _ (by rw [hBlockLen i, hlen_i]; omega),
            hIdxEq (blockRaw i) hlen_i _ (by rw [hBlockLen i]; omega),
            hPairGet (mOf i) (s3At i) (s2At i) (2 * mOf i - 1) (by omega)]
        simp only [hodd_last, ↓reduceIte]
        congr 1; ext; simp only; omega
      have hfirst_eq : (bs_raw[(idx + 1) % bs_raw.length]'(Nat.mod_lt _ hbs_pos))[0]'(
          hB_pos _ (List.getElem_mem (Nat.mod_lt _ hbs_pos))) =
          s3At i_next ⟨0, hm_next_pos⟩ := by
        rw [hListEqGet hb_next 0 _ (by rw [hBlockLen i_next]; omega),
            hPairGet (mOf i_next) (s3At i_next) (s2At i_next) 0 (by omega)]
        simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div]
      rw [hlast_eq] at hja
      rw [hfirst_eq] at hjb
      have hL : (tChainOf (vOf i)).length - 1 < (tChainOf (vOf i)).length := by
        have := hTcLen2 i; omega
      let tL := (tChainOf (vOf i))[(tChainOf (vOf i)).length - 1]'hL
      have htL_eq : zhTetFinset tL = s3At i_next ⟨0, hm_next_pos⟩ :=
        hHandoff i hL hm_next_pos
      obtain ⟨τ_i, hτ_i, h_ux, _, hf_eq⟩ := hArrowUnpack _ _ (hLinkStep i)
      have hwL : mOf i - 1 < mOf i := Nat.sub_lt hm_pos Nat.one_pos
      have hcl10 := (hChainAt i).2.2.2.2.2.2.2.2.2 τ_i hτ_i h_ux hL hwL
      refine (hBdryEdgesIff _).mpr ⟨j_a, j_b, tL,
        vMap (vOf i), (wChainOf (vOf i))[mOf i - 1]'hwL,
        htc_in_tets i _ hL, hvOf_Bu i, hwc_in_Vint i ⟨mOf i - 1, hwL⟩,
        ?_, hja, hjb.trans htL_eq.symm, rfl⟩
      dsimp only [tL]
      rw [hcl10]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [hSet4Split, hf_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hz with rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr rfl

  have hCycLen3 : 3 ≤ cyc_lid.length := by
    rw [hCycLenEq, hCycRaw_eq_flatten]
    have hge : ∀ xs : List (List (Finset (Fin K'.n))),
        (∀ B ∈ xs, 2 ≤ B.length) → 2 * xs.length ≤ xs.flatten.length := by
      intro xs h2
      induction xs with
      | nil => simp
      | cons B tl ih =>
        rw [List.flatten_cons, List.length_append, List.length_cons]
        have hB2 := h2 B (by simp)
        have htl := ih (fun B' hm => h2 B' (by simp [hm]))
        omega
    have h2 : ∀ B ∈ bs_raw, 2 ≤ B.length := by
      intro B hB
      rcases List.mem_map.mp hB with ⟨i, _, rfl⟩
      rw [hBlockLen i]; have := hmOf_pos i; omega
    have := hge bs_raw h2
    rw [hbs_len] at this
    omega

  have hCycGetSimp : ∀ (p : ℕ) (hp : p < cyc_lid.length),
      simpOf (cyc_lid[p]'hp) = cyc_raw[p]'(hCycLenEq ▸ hp) := by
    intro p hp
    have h1 : simpOf (cyc_lid[p]'hp) = (cyc_lid.map simpOf)[p]'(by simp [hp]) :=
      (List.getElem_map _).symm
    rw [h1]
    exact hListEqGet hCycMap p _ _

  have hCycSteps : ∀ p : Fin cyc_lid.length,
      ({cyc_lid[p.val]'p.isLt,
        cyc_lid[(p.val + 1) % cyc_lid.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt p.isLt))} :
          Finset (Fin N)) ∈ surf2BdryEdges N L_lid := by
    intro p
    have hp_raw : p.val < cyc_raw.length := hCycLenEq ▸ p.isLt
    have hstep := hRawCycSteps p.val hp_raw
    have hmod_eq : (p.val + 1) % cyc_lid.length = (p.val + 1) % cyc_raw.length :=
      congrArg ((p.val + 1) % ·) hCycLenEq
    refine hstep (cyc_lid[p.val]'p.isLt)
      (cyc_lid[(p.val + 1) % cyc_lid.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt p.isLt)))
      (hCycGetSimp p.val p.isLt) ?_
    rw [hCycGetSimp _ (Nat.mod_lt _ (Nat.zero_lt_of_lt p.isLt))]
    exact hIdxEq cyc_raw hmod_eq _ _

  
  have hs3_in_raw : ∀ (i : Fin us.length) (r : Fin (mOf i)), s3At i r ∈ cyc_raw := by
    intro i r
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_flatMap.mpr ⟨r, List.mem_finRange r, by simp⟩⟩

  have hs2_in_raw : ∀ (i : Fin us.length) (r : Fin (mOf i)), s2At i r ∈ cyc_raw := by
    intro i r
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_flatMap.mpr ⟨r, List.mem_finRange r, by simp⟩⟩

  have hBdryVertsIff : ∀ q : Fin N,
      q ∈ cyc_lid ↔ ∃ e ∈ surf2BdryEdges N L_lid, q ∈ e := by
    intro q
    constructor
    · intro hq
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hq
      exact ⟨_, hCycSteps ⟨p, hp⟩, by simp⟩
    · rintro ⟨e_lid, he_bdry, hq_e⟩
      have hSimpMemIff : simpOf q ∈ cyc_raw → q ∈ cyc_lid := by
        intro hraw
        rw [← hCycMap] at hraw
        rcases List.mem_map.mp hraw with ⟨q', hq', hEq⟩
        exact hSimpOf_inj hEq ▸ hq'
      apply hSimpMemIff
      obtain ⟨j₂, j₃, t, y, w, ht, hy_Bu, hw_Vint, hsub_t, hj2_eq, hj3_eq, rfl⟩ :=
        (hBdryEdgesIff e_lid).mp he_bdry
      rcases List.mem_map.mp (List.mem_toFinset.mp hy_Bu) with ⟨v', hv'_us, rfl⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv'_us
      let i : Fin us.length := ⟨idx, hidx⟩
      have hy_vOf : vMap (us[idx]'hidx) = vMap (vOf i) := rfl
      have hsub_uv : ({v_u, vMap (vOf i)} : Finset (Fin K'.n)) ⊆ zhTetFinset t := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hsub_t (by simp)
        · rw [Finset.mem_singleton.mp hz', ← hy_vOf]; exact hsub_t (by simp)
      have hw_not_C1 : w ∉ C'₁ := hVint_not_C1 w hw_Vint
      have hw_t : w ∈ zhTetFinset t := hsub_t (by simp)
      have ht_chain : t ∈ tChainOf (vOf i) :=
        (hTcMemIff i t).mp ⟨ht, hsub_uv, w, Finset.mem_sdiff.mpr ⟨hw_t, hw_not_C1⟩,
          hVint_sig w hw_Vint⟩
      obtain ⟨r_nat, hr_tc, rfl⟩ := List.getElem_of_mem ht_chain
      have hBothInRaw : ({v_u, vMap (vOf i), w} : Finset (Fin K'.n)) ∈ cyc_raw ∧
          zhTetFinset ((tChainOf (vOf i))[r_nat]'hr_tc) ∈ cyc_raw := by
        have hwc_len := hWcTc i
        by_cases hr_lt : r_nat < mOf i
        · cases r_nat with
          | zero =>
            have h0 : 0 < mOf i := hr_lt
            have hs3_mem := hs3_in_raw i ⟨0, h0⟩
            have hw_in_0 : w ∈ s3At i ⟨0, h0⟩ := hw_t
            rw [hs3_zero i h0] at hw_in_0
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in_0
            have hw_eq : w = (wChainOf (vOf i))[0]'h0 := by
              rcases hw_in_0 with h | h | h | h
              · exact False.elim (hw_not_C1 (h ▸ hvu_in_C1))
              · exact False.elim (hw_not_C1 (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)))
              · exact False.elim (hw_not_C1 (h ▸ hBu_sub_C1 (hvOf_Bu i)))
              · exact h
            rw [hw_eq]
            exact ⟨hs2_in_raw i ⟨0, h0⟩, hs3_mem⟩
          | succ r₀ =>
            have hs3_mem := hs3_in_raw i ⟨r₀ + 1, hr_lt⟩
            have hw_in_s : w ∈ s3At i ⟨r₀ + 1, hr_lt⟩ := hw_t
            rw [hs3_succ i r₀ hr_lt] at hw_in_s
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in_s
            rcases hw_in_s with h | h | h | h
            · exact False.elim (hw_not_C1 (h ▸ hvu_in_C1))
            · exact False.elim (hw_not_C1 (h ▸ hBu_sub_C1 (hvOf_Bu i)))
            · rw [h]; exact ⟨hs2_in_raw i ⟨r₀, Nat.lt_of_succ_lt hr_lt⟩, hs3_mem⟩
            · rw [h]; exact ⟨hs2_in_raw i ⟨r₀ + 1, hr_lt⟩, hs3_mem⟩
        · have hr_last : r_nat = (tChainOf (vOf i)).length - 1 := by omega
          have hL : (tChainOf (vOf i)).length - 1 < (tChainOf (vOf i)).length := by omega
          have ht_eq_last : (tChainOf (vOf i))[r_nat]'hr_tc =
              (tChainOf (vOf i))[(tChainOf (vOf i)).length - 1]'hL :=
            hIdxEq (tChainOf (vOf i)) hr_last _ _
          let i_next : Fin us.length := ⟨(i.val + 1) % us.length, Nat.mod_lt _ hus_pos⟩
          have h0_next := hmOf_pos i_next
          have hs3_mem : zhTetFinset ((tChainOf (vOf i))[r_nat]'hr_tc) ∈ cyc_raw := by
            rw [ht_eq_last, hHandoff i hL h0_next]
            exact hs3_in_raw i_next ⟨0, h0_next⟩
          obtain ⟨τ_i, hτ_i, h_ux, _, _⟩ := hArrowUnpack _ _ (hLinkStep i)
          have hwL : mOf i - 1 < mOf i := Nat.sub_lt (hmOf_pos i) Nat.one_pos
          have hcl10 := (hChainAt i).2.2.2.2.2.2.2.2.2 τ_i hτ_i h_ux hL hwL
          have hw_in_L : w ∈ zhTetFinset ((tChainOf (vOf i))[(tChainOf (vOf i)).length - 1]'hL) := by
            rwa [← ht_eq_last]
          rw [hcl10] at hw_in_L
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in_L
          have hw_eq : w = (wChainOf (vOf i))[mOf i - 1]'hwL := by
            rcases hw_in_L with h | h | h | h
            · exact False.elim (hw_not_C1 (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)))
            · exact False.elim (hw_not_C1 (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)))
            · exact False.elim (hw_not_C1 (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)))
            · exact h
          rw [hw_eq]
          exact ⟨hs2_in_raw i ⟨mOf i - 1, hwL⟩, hs3_mem⟩
      rcases Finset.mem_insert.mp hq_e with rfl | hq3
      · rw [hj2_eq, hy_vOf]; exact hBothInRaw.1
      · rw [Finset.mem_singleton.mp hq3, hj3_eq]; exact hBothInRaw.2

  have hCycPos : 0 < cyc_lid.length := by omega

  have hBdryNe : (surf2BdryEdges N L_lid).Nonempty :=
    ⟨_, hCycSteps ⟨0, hCycPos⟩⟩

  have hBdryConn : ∀ u_b : Fin N, (∃ e ∈ surf2BdryEdges N L_lid, u_b ∈ e) →
      ∀ v_b : Fin N, (∃ e ∈ surf2BdryEdges N L_lid, v_b ∈ e) →
        Relation.ReflTransGen (fun a c => ∃ e ∈ surf2BdryEdges N L_lid, a ∈ e ∧ c ∈ e) u_b v_b := by
    have hReachFrom0 : ∀ (p : ℕ) (hp : p < cyc_lid.length),
        Relation.ReflTransGen (fun a c => ∃ e ∈ surf2BdryEdges N L_lid, a ∈ e ∧ c ∈ e)
          (cyc_lid[0]'hCycPos) (cyc_lid[p]'hp) := by
      intro p
      induction p with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ p' ih =>
        intro hp
        have hp' : p' < cyc_lid.length := Nat.lt_of_succ_lt hp
        have hedge := hCycSteps ⟨p', hp'⟩
        dsimp only at hedge
        have hmod : (p' + 1) % cyc_lid.length = p' + 1 := Nat.mod_eq_of_lt hp
        have hnext_eq : cyc_lid[(p' + 1) % cyc_lid.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hp')) =
            cyc_lid[p' + 1]'hp := hIdxEq cyc_lid hmod _ _
        rw [hnext_eq] at hedge
        have hstep : ∃ e ∈ surf2BdryEdges N L_lid, (cyc_lid[p']'hp') ∈ e ∧ (cyc_lid[p' + 1]'hp) ∈ e :=
          ⟨_, hedge, by simp, by simp⟩
        exact (ih hp').tail hstep
    have hSymmBdry : ∀ a c : Fin N,
        Relation.ReflTransGen (fun x y => ∃ e ∈ surf2BdryEdges N L_lid, x ∈ e ∧ y ∈ e) a c →
        Relation.ReflTransGen (fun x y => ∃ e ∈ surf2BdryEdges N L_lid, x ∈ e ∧ y ∈ e) c a := by
      intro a c h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨e, he, hx, hy⟩
        exact Relation.ReflTransGen.head ⟨e, he, hy, hx⟩ ih
    intro u_b hu_b v_b hv_b
    obtain ⟨pu, hpu, rfl⟩ := List.getElem_of_mem ((hBdryVertsIff u_b).mpr hu_b)
    obtain ⟨pv, hpv, rfl⟩ := List.getElem_of_mem ((hBdryVertsIff v_b).mpr hv_b)
    exact (hSymmBdry _ _ (hReachFrom0 pu hpu)).trans (hReachFrom0 pv hpv)

  have hDisk : IsCombDisk2 N L_lid :=
    ⟨hLidNe, hLidNodup, hLidTriCard, hEdgeMult12, hLinks, hSkelConn, hBdryNe, hBdryConn, hEuler⟩

  have hWalk : IsBdryCycleWalk2 N L_lid cyc_lid :=
    ⟨hCycLen3, hCycNodup, hBdryVertsIff, hCycSteps⟩

  exact ⟨cyc_lid, hDisk, hWalk, hCycMap.trans hDropLastAll.symm⟩


theorem fc1c_link_chains_and_lid_comb_disk : ∀ {n_amb : ℕ} (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
      (σ'_side : Fin K'.n → ℤ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (vMap : Fin N₂ → Fin K'.n),
      IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap →
      IsClosedOriSurf2 N₂ tris₂ →
      (tris₂.map dTriFinset).Nodup →
      (∀ (F₁ F₂ : List (Finset (Fin K'.n))) (α : Finset (Fin K'.n) → ℝ)
         (β : Finset (Fin K'.n) → ℝ),
        (∀ s ∈ F₁, s.Nonempty ∧ 0 < α s) →
        (∀ s ∈ F₂, s.Nonempty ∧ 0 < β s) →
        (∀ a ∈ F₁, ∀ b ∈ F₁, a ⊆ b ∨ b ⊆ a) →
        (∀ a ∈ F₂, ∀ b ∈ F₂, a ⊆ b ∨ b ⊆ a) →
        (∑ s ∈ F₁.toFinset, α s • simpBarycenter K'.n s) =
          (∑ s ∈ F₂.toFinset, β s • simpBarycenter K'.n s) →
        F₁.toFinset = F₂.toFinset ∧ ∀ s ∈ F₁.toFinset, α s = β s) ∧
      (∀ u v : Fin N₂, (u, v) ∈ combDirEdges tris₂ → ∀ b : Bool,
        (∃ tChain wChain, IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b tChain wChain) ∧
        (∀ t₁ w₁ t₂ w₂,
          IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b t₁ w₁ →
          IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b t₂ w₂ →
          t₁ = t₂ ∧ w₁ = w₂) ∧
        (∀ tChain wChain,
          IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b tChain wChain →
          IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap v u b tChain.reverse wChain.reverse)) ∧
      (∀ (u : Fin N₂) (b : Bool) (us : List (Fin N₂)),
        3 ≤ us.length → us.Nodup → u ∉ us →
        (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
        ∀ (tChainOf : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
          (wChainOf : Fin N₂ → List (Fin K'.n)),
          (∀ v ∈ us, IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b (tChainOf v) (wChainOf v)) →
          ∃ cyc_lid : List (Fin (fc1cSdCard K')),
            IsCombDisk2 (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) ∧
            IsBdryCycleWalk2 (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) cyc_lid ∧
            (cyc_lid.map (fun j => ((fc1cSdEquiv K').symm j).1)) =
              (List.finRange us.length).flatMap (fun i =>
                let v := us[i.val]'i.isLt
                (fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)).dropLast) ∧
            fc1cSdBaryIncl K' '' surf2Carrier (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) =
              fc1cLocalLidSet K' σ'_side vMap u b ∧
            Set.InjOn (fc1cSdBaryIncl K')
              (surf2Carrier (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b))) :=
by
  intro n_amb K' ι_K' σ'_side N₂ tris₂ vMap hTwoSided hOri hNodup
  have hBaryEval : ∀ (S : Finset (Finset (Fin K'.n))) (γ : Finset (Fin K'.n) → ℝ)
      (i : Fin K'.n),
      (∑ s ∈ S, γ s • simpBarycenter K'.n s) i =
        ∑ s ∈ S, (if i ∈ s then γ s / (s.card : ℝ) else 0) := by
    intro S γ i
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl ?_
    intro s _
    simp only [Pi.smul_apply, simpBarycenter, smul_eq_mul]
    split_ifs <;> ring
  have hEmpty_iff : ∀ (S₁ S₂ : Finset (Finset (Fin K'.n)))
      (α β : Finset (Fin K'.n) → ℝ),
      (∀ s ∈ S₁, s.Nonempty ∧ 0 < α s) →
      (∀ s ∈ S₂, s.Nonempty ∧ 0 < β s) →
      (∑ s ∈ S₁, α s • simpBarycenter K'.n s) =
        (∑ s ∈ S₂, β s • simpBarycenter K'.n s) →
      (S₁ = ∅ → S₂ = ∅) := by
    intro S₁ S₂ α β _ h₂ hEq hS₁
    subst hS₁
    by_contra hS₂_ne
    obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS₂_ne
    obtain ⟨i₀, hi₀⟩ := (h₂ s₀ hs₀).1
    have hPos₀ : 0 < β s₀ / (s₀.card : ℝ) :=
      div_pos (h₂ s₀ hs₀).2 (Nat.cast_pos.mpr (h₂ s₀ hs₀).1.card_pos)
    have hNonneg : ∀ s ∈ S₂, 0 ≤ (if i₀ ∈ s then β s / (s.card : ℝ) else 0) := by
      intro s hs
      split_ifs
      · exact le_of_lt (div_pos (h₂ s hs).2 (Nat.cast_pos.mpr (h₂ s hs).1.card_pos))
      · exact le_rfl
    have hLe : (if i₀ ∈ s₀ then β s₀ / (s₀.card : ℝ) else 0) ≤
        ∑ s ∈ S₂, (if i₀ ∈ s then β s / (s.card : ℝ) else 0) :=
      Finset.single_le_sum hNonneg hs₀
    have hVal : (∑ s ∈ S₂, β s • simpBarycenter K'.n s) i₀ = 0 := by
      rw [← hEq]
      simp
    rw [hBaryEval] at hVal
    simp only [hi₀, ↓reduceIte] at hLe
    linarith
  have hMin_eq : ∀ (S₁ S₂ : Finset (Finset (Fin K'.n)))
      (α β : Finset (Fin K'.n) → ℝ) (s₁ s₂ : Finset (Fin K'.n)),
      (∀ s ∈ S₁, s.Nonempty ∧ 0 < α s) →
      (∀ s ∈ S₂, s.Nonempty ∧ 0 < β s) →
      (∀ a ∈ S₁, ∀ b ∈ S₁, a ⊆ b ∨ b ⊆ a) →
      (∀ a ∈ S₂, ∀ b ∈ S₂, a ⊆ b ∨ b ⊆ a) →
      s₁ ∈ S₁ → (∀ s ∈ S₁, s₁.card ≤ s.card) →
      s₂ ∈ S₂ → (∀ s ∈ S₂, s₂.card ≤ s.card) →
      (∑ s ∈ S₁, α s • simpBarycenter K'.n s) =
        (∑ s ∈ S₂, β s • simpBarycenter K'.n s) →
      s₁ = s₂ := by
    intro S₁ S₂ α β s₁ s₂ h₁ h₂ hOrd₁ hOrd₂ hs₁ hmin₁ hs₂ hmin₂ hEq
    have hSub₁ : ∀ s ∈ S₁, s₁ ⊆ s := by
      intro s hs
      rcases hOrd₁ s₁ hs₁ s hs with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hmin₁ s hs)).symm.subset
    have hSub₂ : ∀ s ∈ S₂, s₂ ⊆ s := by
      intro s hs
      rcases hOrd₂ s₂ hs₂ s hs with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hmin₂ s hs)).symm.subset
    let M₁ : ℝ := ∑ s ∈ S₁, α s / (s.card : ℝ)
    let M₂ : ℝ := ∑ s ∈ S₂, β s / (s.card : ℝ)
    have hUpper₁ : ∀ i : Fin K'.n,
        (∑ s ∈ S₁, α s • simpBarycenter K'.n s) i ≤ M₁ ∧
        ((∑ s ∈ S₁, α s • simpBarycenter K'.n s) i = M₁ ↔ i ∈ s₁) := by
      intro i
      rw [hBaryEval]
      have hTermLe : ∀ s ∈ S₁, (if i ∈ s then α s / (s.card : ℝ) else 0) ≤ α s / (s.card : ℝ) := by
        intro s hs
        split_ifs
        · exact le_rfl
        · exact le_of_lt (div_pos (h₁ s hs).2 (Nat.cast_pos.mpr (h₁ s hs).1.card_pos))
      refine ⟨Finset.sum_le_sum hTermLe, ⟨?_, ?_⟩⟩
      · intro hSumEq
        by_contra hi_not
        have hStrict : ∑ s ∈ S₁, (if i ∈ s then α s / (s.card : ℝ) else 0) < M₁ := by
          refine Finset.sum_lt_sum hTermLe ⟨s₁, hs₁, ?_⟩
          simp only [hi_not, ↓reduceIte]
          exact div_pos (h₁ s₁ hs₁).2 (Nat.cast_pos.mpr (h₁ s₁ hs₁).1.card_pos)
        linarith
      · intro hi_in
        refine Finset.sum_congr rfl ?_
        intro s hs
        simp only [hSub₁ s hs hi_in, ↓reduceIte]
    have hUpper₂ : ∀ i : Fin K'.n,
        (∑ s ∈ S₂, β s • simpBarycenter K'.n s) i ≤ M₂ ∧
        ((∑ s ∈ S₂, β s • simpBarycenter K'.n s) i = M₂ ↔ i ∈ s₂) := by
      intro i
      rw [hBaryEval]
      have hTermLe : ∀ s ∈ S₂, (if i ∈ s then β s / (s.card : ℝ) else 0) ≤ β s / (s.card : ℝ) := by
        intro s hs
        split_ifs
        · exact le_rfl
        · exact le_of_lt (div_pos (h₂ s hs).2 (Nat.cast_pos.mpr (h₂ s hs).1.card_pos))
      refine ⟨Finset.sum_le_sum hTermLe, ⟨?_, ?_⟩⟩
      · intro hSumEq
        by_contra hi_not
        have hStrict : ∑ s ∈ S₂, (if i ∈ s then β s / (s.card : ℝ) else 0) < M₂ := by
          refine Finset.sum_lt_sum hTermLe ⟨s₂, hs₂, ?_⟩
          simp only [hi_not, ↓reduceIte]
          exact div_pos (h₂ s₂ hs₂).2 (Nat.cast_pos.mpr (h₂ s₂ hs₂).1.card_pos)
        linarith
      · intro hi_in
        refine Finset.sum_congr rfl ?_
        intro s hs
        simp only [hSub₂ s hs hi_in, ↓reduceIte]
    obtain ⟨i₁, hi₁⟩ := (h₁ s₁ hs₁).1
    obtain ⟨i₂, hi₂⟩ := (h₂ s₂ hs₂).1
    have hM_le₁ : M₁ ≤ M₂ := by
      have h1 : (∑ s ∈ S₁, α s • simpBarycenter K'.n s) i₁ = M₁ := (hUpper₁ i₁).2.mpr hi₁
      have h2 : (∑ s ∈ S₂, β s • simpBarycenter K'.n s) i₁ ≤ M₂ := (hUpper₂ i₁).1
      rw [hEq] at h1
      linarith
    have hM_le₂ : M₂ ≤ M₁ := by
      have h2 : (∑ s ∈ S₂, β s • simpBarycenter K'.n s) i₂ = M₂ := (hUpper₂ i₂).2.mpr hi₂
      have h1 : (∑ s ∈ S₁, α s • simpBarycenter K'.n s) i₂ ≤ M₁ := (hUpper₁ i₂).1
      rw [← hEq] at h2
      linarith
    have hM_eq : M₁ = M₂ := le_antisymm hM_le₁ hM_le₂
    ext i
    rw [← (hUpper₁ i).2, ← (hUpper₂ i).2, hEq, hM_eq]
  have hFlagUniqueFinset : ∀ (m : ℕ) (S₁ S₂ : Finset (Finset (Fin K'.n)))
      (α β : Finset (Fin K'.n) → ℝ),
      S₁.card = m →
      (∀ s ∈ S₁, s.Nonempty ∧ 0 < α s) →
      (∀ s ∈ S₂, s.Nonempty ∧ 0 < β s) →
      (∀ a ∈ S₁, ∀ b ∈ S₁, a ⊆ b ∨ b ⊆ a) →
      (∀ a ∈ S₂, ∀ b ∈ S₂, a ⊆ b ∨ b ⊆ a) →
      (∑ s ∈ S₁, α s • simpBarycenter K'.n s) =
        (∑ s ∈ S₂, β s • simpBarycenter K'.n s) →
      S₁ = S₂ ∧ ∀ s ∈ S₁, α s = β s := by
    intro m
    induction m with
    | zero =>
      intro S₁ S₂ α β hCard h₁ h₂ _ _ hEq
      have hS₁ : S₁ = ∅ := Finset.card_eq_zero.mp hCard
      have hS₂ : S₂ = ∅ := hEmpty_iff S₁ S₂ α β h₁ h₂ hEq hS₁
      subst hS₁ hS₂
      exact ⟨rfl, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | succ m ih =>
      intro S₁ S₂ α β hCard h₁ h₂ hOrd₁ hOrd₂ hEq
      have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by omega)
      have hS₂_ne : S₂.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hS₂_emp
        have hS₁_emp : S₁ = ∅ := hEmpty_iff S₂ S₁ β α h₂ h₁ hEq.symm hS₂_emp
        rw [hS₁_emp] at hCard
        simp at hCard
      obtain ⟨s₁, hs₁, hmin₁⟩ := Finset.exists_min_image S₁ Finset.card hS₁_ne
      obtain ⟨s₂, hs₂, hmin₂⟩ := Finset.exists_min_image S₂ Finset.card hS₂_ne
      have hs_eq : s₁ = s₂ :=
        hMin_eq S₁ S₂ α β s₁ s₂ h₁ h₂ hOrd₁ hOrd₂ hs₁ hmin₁ hs₂ hmin₂ hEq
      subst hs_eq
      have hWeight_eq : α s₁ = β s₁ := by
        rcases lt_trichotomy (α s₁) (β s₁) with hlt | heq | hgt
        · exfalso
          let β' : Finset (Fin K'.n) → ℝ := fun s => if s = s₁ then β s₁ - α s₁ else β s
          have h₂' : ∀ s ∈ S₂, s.Nonempty ∧ 0 < β' s := by
            intro s hs
            refine ⟨(h₂ s hs).1, ?_⟩
            dsimp only [β']
            split_ifs with he
            · linarith
            · exact (h₂ s hs).2
          have hSubEq : (∑ s ∈ S₁.erase s₁, α s • simpBarycenter K'.n s) =
              (∑ s ∈ S₂, β' s • simpBarycenter K'.n s) := by
            have hL := Finset.add_sum_erase S₁ (fun s => α s • simpBarycenter K'.n s) hs₁
            have hR := Finset.add_sum_erase S₂ (fun s => β s • simpBarycenter K'.n s) hs₂
            have hR' := Finset.add_sum_erase S₂ (fun s => β' s • simpBarycenter K'.n s) hs₂
            have hEraseEq : (∑ s ∈ S₂.erase s₁, β' s • simpBarycenter K'.n s) =
                (∑ s ∈ S₂.erase s₁, β s • simpBarycenter K'.n s) := by
              refine Finset.sum_congr rfl ?_
              intro s hs
              have hne : s ≠ s₁ := (Finset.mem_erase.mp hs).1
              simp [β', hne]
            have hSplit : α s₁ • simpBarycenter K'.n s₁ +
                (β s₁ - α s₁) • simpBarycenter K'.n s₁ =
                β s₁ • simpBarycenter K'.n s₁ := by
              rw [← add_smul]
              ring_nf
            apply add_left_cancel (a := α s₁ • simpBarycenter K'.n s₁)
            rw [hL, hEq, ← hR, ← hR']
            simp only [β', ↓reduceIte, hEraseEq]
            rw [← add_assoc, hSplit]
          have hEr_ne : (S₁.erase s₁).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hEr_emp
            have hS₂_emp := hEmpty_iff (S₁.erase s₁) S₂ α β'
              (fun s hs => h₁ s (Finset.mem_of_mem_erase hs)) h₂' hSubEq hEr_emp
            exact hS₂_ne.ne_empty hS₂_emp
          obtain ⟨s'₁, hs'₁, hmin'₁⟩ := Finset.exists_min_image (S₁.erase s₁) Finset.card hEr_ne
          have hs'_eq : s'₁ = s₁ :=
            hMin_eq (S₁.erase s₁) S₂ α β' s'₁ s₁
              (fun s hs => h₁ s (Finset.mem_of_mem_erase hs)) h₂'
              (fun a ha b hb => hOrd₁ a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
              hOrd₂ hs'₁ hmin'₁ hs₂ hmin₂ hSubEq
          rw [hs'_eq] at hs'₁
          exact Finset.notMem_erase s₁ S₁ hs'₁
        · exact heq
        · exfalso
          let α' : Finset (Fin K'.n) → ℝ := fun s => if s = s₁ then α s₁ - β s₁ else α s
          have h₁' : ∀ s ∈ S₁, s.Nonempty ∧ 0 < α' s := by
            intro s hs
            refine ⟨(h₁ s hs).1, ?_⟩
            dsimp only [α']
            split_ifs with he
            · linarith
            · exact (h₁ s hs).2
          have hSubEq : (∑ s ∈ S₂.erase s₁, β s • simpBarycenter K'.n s) =
              (∑ s ∈ S₁, α' s • simpBarycenter K'.n s) := by
            have hL := Finset.add_sum_erase S₂ (fun s => β s • simpBarycenter K'.n s) hs₂
            have hR := Finset.add_sum_erase S₁ (fun s => α s • simpBarycenter K'.n s) hs₁
            have hR' := Finset.add_sum_erase S₁ (fun s => α' s • simpBarycenter K'.n s) hs₁
            have hEraseEq : (∑ s ∈ S₁.erase s₁, α' s • simpBarycenter K'.n s) =
                (∑ s ∈ S₁.erase s₁, α s • simpBarycenter K'.n s) := by
              refine Finset.sum_congr rfl ?_
              intro s hs
              have hne : s ≠ s₁ := (Finset.mem_erase.mp hs).1
              simp [α', hne]
            have hSplit : β s₁ • simpBarycenter K'.n s₁ +
                (α s₁ - β s₁) • simpBarycenter K'.n s₁ =
                α s₁ • simpBarycenter K'.n s₁ := by
              rw [← add_smul]
              ring_nf
            apply add_left_cancel (a := β s₁ • simpBarycenter K'.n s₁)
            rw [hL, ← hEq, ← hR, ← hR']
            simp only [α', ↓reduceIte, hEraseEq]
            rw [← add_assoc, hSplit]
          have hEr_ne : (S₂.erase s₁).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hEr_emp
            have hS₁_emp := hEmpty_iff (S₂.erase s₁) S₁ β α'
              (fun s hs => h₂ s (Finset.mem_of_mem_erase hs)) h₁' hSubEq hEr_emp
            exact hS₁_ne.ne_empty hS₁_emp
          obtain ⟨s'₂, hs'₂, hmin'₂⟩ := Finset.exists_min_image (S₂.erase s₁) Finset.card hEr_ne
          have hs'_eq : s'₂ = s₁ :=
            hMin_eq (S₂.erase s₁) S₁ β α' s'₂ s₁
              (fun s hs => h₂ s (Finset.mem_of_mem_erase hs)) h₁'
              (fun a ha b hb => hOrd₂ a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
              hOrd₁ hs'₂ hmin'₂ hs₁ hmin₁ hSubEq
          rw [hs'_eq] at hs'₂
          exact Finset.notMem_erase s₁ S₂ hs'₂
      have hEraseSum : (∑ s ∈ S₁.erase s₁, α s • simpBarycenter K'.n s) =
          (∑ s ∈ S₂.erase s₁, β s • simpBarycenter K'.n s) := by
        have hL := Finset.add_sum_erase S₁ (fun s => α s • simpBarycenter K'.n s) hs₁
        have hR := Finset.add_sum_erase S₂ (fun s => β s • simpBarycenter K'.n s) hs₂
        apply add_left_cancel (a := α s₁ • simpBarycenter K'.n s₁)
        rw [hL, hEq, ← hR, hWeight_eq]
      have hCardEr : (S₁.erase s₁).card = m := by
        rw [Finset.card_erase_of_mem hs₁, hCard]
        rfl
      obtain ⟨hErEq, hErW⟩ := ih (S₁.erase s₁) (S₂.erase s₁) α β hCardEr
        (fun s hs => h₁ s (Finset.mem_of_mem_erase hs))
        (fun s hs => h₂ s (Finset.mem_of_mem_erase hs))
        (fun a ha b hb => hOrd₁ a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
        (fun a ha b hb => hOrd₂ a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
        hEraseSum
      have hSetEq : S₁ = S₂ := by
        rw [← Finset.insert_erase hs₁, hErEq, Finset.insert_erase hs₂]
      refine ⟨hSetEq, ?_⟩
      intro s hs
      by_cases hss₁ : s = s₁
      · rw [hss₁, hWeight_eq]
      · exact hErW s (Finset.mem_erase.mpr ⟨hss₁, hs⟩)

  refine ⟨?_, ?_, ?_⟩
  · intro F₁ F₂ α β h₁ h₂ hOrd₁ hOrd₂ hEq
    exact hFlagUniqueFinset F₁.toFinset.card F₁.toFinset F₂.toFinset α β rfl
      (fun s hs => h₁ s (List.mem_toFinset.mp hs))
      (fun s hs => h₂ s (List.mem_toFinset.mp hs))
      (fun a ha b hb => hOrd₁ a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb))
      (fun a ha b hb => hOrd₂ a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb))
      hEq
  · intro u v huv b
    obtain ⟨hEx, hUniq⟩ :=
      fc1cl_edge_link_chain_exists_and_unique K' ι_K' σ'_side N₂ tris₂ vMap
        hTwoSided hOri hNodup u v huv b
    refine ⟨hEx, hUniq, ?_⟩
    intro tChain wChain hChain
    rcases hChain with ⟨huv_edge, ht_len2, hlen_rel, ht_map_nd, hw_nd, hw_out,
      ht_iff, h_first, h_mid, h_last⟩
    have hvu_edge : (v, u) ∈ combDirEdges tris₂ := hOri.2.2.2.2.2.1 (u, v) huv_edge
    refine ⟨hvu_edge, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [List.length_reverse] using ht_len2
    · simpa only [List.length_reverse] using hlen_rel
    · rw [List.map_reverse]
      exact List.nodup_reverse.mpr ht_map_nd
    · exact List.nodup_reverse.mpr hw_nd
    · intro w hw
      exact hw_out w (List.mem_reverse.mp hw)
    · intro t
      rw [Finset.pair_comm (vMap v) (vMap u), List.mem_reverse]
      exact ht_iff t
    · intro τ_R hτ_R h_in h0 hw0
      have ht_pos : 0 < tChain.length := by simpa only [List.length_reverse] using h0
      have hw_pos : 0 < wChain.length := by simpa only [List.length_reverse] using hw0
      rw [List.getElem_reverse, List.getElem_reverse]
      simpa only [Nat.sub_zero] using
        h_last τ_R hτ_R h_in (Nat.sub_lt ht_pos Nat.zero_lt_one) (Nat.sub_lt hw_pos Nat.zero_lt_one)
    · intro r hr htr
      have hr' : r + 1 < wChain.length := by simpa only [List.length_reverse] using hr
      let r_rev : ℕ := wChain.length - 2 - r
      have hr_rev : r_rev + 1 < wChain.length := by dsimp [r_rev]; omega
      have htr_rev : r_rev + 1 < tChain.length := by dsimp [r_rev]; omega
      have hIdx_t : tChain.length - 1 - (r + 1) = r_rev + 1 := by dsimp [r_rev]; omega
      have hIdx_w0 : wChain.length - 1 - r = r_rev + 1 := by dsimp [r_rev]; omega
      have hIdx_w1 : wChain.length - 1 - (r + 1) = r_rev := by dsimp [r_rev]; omega
      rw [List.getElem_reverse, List.getElem_reverse, List.getElem_reverse]
      have hEqT : tChain[tChain.length - 1 - (r + 1)] = tChain[r_rev + 1] := by
        simp only [hIdx_t]
      have hEqW0 : wChain[wChain.length - 1 - r] = wChain[r_rev + 1] := by
        simp only [hIdx_w0]
      have hEqW1 : wChain[wChain.length - 1 - (r + 1)] = wChain[r_rev] := by
        simp only [hIdx_w1]
      rw [hEqT, hEqW0, hEqW1, h_mid r_rev hr_rev htr_rev]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · intro τ_L hτ_L h_in hL hwL
      have ht_pos : 0 < tChain.length := by omega
      have hw_pos : 0 < wChain.length := by omega
      rw [List.getElem_reverse, List.getElem_reverse]
      have h0t : tChain.length - 1 - (tChain.reverse.length - 1) = 0 := by
        simp only [List.length_reverse, Nat.sub_self]
      have h0w : wChain.length - 1 - (wChain.reverse.length - 1) = 0 := by
        simp only [List.length_reverse, Nat.sub_self]
      have hEqT : tChain[tChain.length - 1 - (tChain.reverse.length - 1)] = tChain[0] := by
        simp only [h0t]
      have hEqW : wChain[wChain.length - 1 - (wChain.reverse.length - 1)] = wChain[0] := by
        simp only [h0w]
      rw [hEqT, hEqW]
      exact h_first τ_L hτ_L h_in ht_pos hw_pos
  · intro u b us hk3 hus_nd hu_not hPerm tChainOf wChainOf hChains
    have hHemi : IsFC1CLHemiLinkSpec K' σ'_side vMap u b us :=
      fc1cl_hemisphere_link_euler_and_int_conn K' ι_K' σ'_side N₂ tris₂ vMap
        hTwoSided hOri hNodup u b us hk3 hus_nd hu_not hPerm
    obtain ⟨cyc_lid, hDisk, hWalk, hMap⟩ :=
      fc1cl_lid_comb_disk_of_hemi K' ι_K' σ'_side N₂ tris₂ vMap
        hTwoSided hOri hNodup u b us hk3 hus_nd hu_not hPerm tChainOf wChainOf hChains hHemi
    let N : ℕ := fc1cSdCard K'
    let L_lid : List (Finset (Fin N)) := fc1cLidTris K' σ'_side vMap u b
    let sgn : ℤ := if b then 1 else -1
    have hv_zero : σ'_side (vMap u) = 0 :=
      (hTwoSided.2.2.2.2.2.2.2.2.1 (vMap u)).mpr
        (Finset.mem_image_of_mem vMap (Finset.mem_univ u))
    have hsgn_ne_zero : sgn ≠ 0 := by
      dsimp [sgn]
      cases b <;> decide
    have hConv3 : ∀ (b₁ b₂ b₃ z : Fin K'.n → ℝ),
        z ∈ convexHull ℝ ({b₁, b₂, b₃} : Set (Fin K'.n → ℝ)) ↔
          ∃ α₁ α₂ α₃ : ℝ,
            0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ α₁ + α₂ + α₃ = 1 ∧
            z = α₁ • b₁ + α₂ • b₂ + α₃ • b₃ := by
      intro b₁ b₂ b₃ z
      constructor
      · intro hz
        have hSub : ({b₁, b₂, b₃} : Set (Fin K'.n → ℝ)) ⊆
            {w | ∃ α₁ α₂ α₃ : ℝ, 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ α₁ + α₂ + α₃ = 1 ∧
              w = α₁ • b₁ + α₂ • b₂ + α₃ • b₃} := by
          intro w hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        have hConvSet : Convex ℝ
            {w | ∃ α₁ α₂ α₃ : ℝ, 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ α₁ + α₂ + α₃ = 1 ∧
              w = α₁ • b₁ + α₂ • b₂ + α₃ • b₃} := by
          intro x hx y hy a c ha hc hac
          rcases hx with ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hαs, rfl⟩
          rcases hy with ⟨β₁, β₂, β₃, hβ₁, hβ₂, hβ₃, hβs, rfl⟩
          refine ⟨a * α₁ + c * β₁, a * α₂ + c * β₂, a * α₃ + c * β₃,
            by positivity, by positivity, by positivity, ?_, ?_⟩
          · calc (a * α₁ + c * β₁) + (a * α₂ + c * β₂) + (a * α₃ + c * β₃)
                = a * (α₁ + α₂ + α₃) + c * (β₁ + β₂ + β₃) := by ring
              _ = a * 1 + c * 1 := by rw [hαs, hβs]
              _ = 1 := by linarith
          · simp only [smul_add, add_smul, mul_smul]
            abel
        exact convexHull_min hSub hConvSet hz
      · rintro ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hαs, rfl⟩
        have hb₁ : b₁ ∈ convexHull ℝ ({b₁, b₂, b₃} : Set (Fin K'.n → ℝ)) :=
          subset_convexHull ℝ _ (by simp)
        have hb₂ : b₂ ∈ convexHull ℝ ({b₁, b₂, b₃} : Set (Fin K'.n → ℝ)) :=
          subset_convexHull ℝ _ (by simp)
        have hb₃ : b₃ ∈ convexHull ℝ ({b₁, b₂, b₃} : Set (Fin K'.n → ℝ)) :=
          subset_convexHull ℝ _ (by simp)
        have hC := convex_convexHull ℝ ({b₁, b₂, b₃} : Set (Fin K'.n → ℝ))
        by_cases h12 : α₁ + α₂ = 0
        · have h1 : α₁ = 0 := by linarith
          have h2 : α₂ = 0 := by linarith
          have h3 : α₃ = 1 := by linarith
          rw [h1, h2, h3]
          simpa using hb₃
        · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
          let p : Fin K'.n → ℝ := (α₁ / (α₁ + α₂)) • b₁ + (α₂ / (α₁ + α₂)) • b₂
          have hp : p ∈ convexHull ℝ ({b₁, b₂, b₃} : Set (Fin K'.n → ℝ)) := by
            refine hC hb₁ hb₂ (div_nonneg hα₁ (le_of_lt h12_pos))
              (div_nonneg hα₂ (le_of_lt h12_pos)) ?_
            rw [← add_div, div_self h12]
          have hp3 : (α₁ + α₂) • p + α₃ • b₃ ∈ convexHull ℝ ({b₁, b₂, b₃} : Set (Fin K'.n → ℝ)) :=
            hC hp hb₃ (le_of_lt h12_pos) hα₃ (by linarith)
          have hComb : (α₁ + α₂) • p + α₃ • b₃ = α₁ • b₁ + α₂ • b₂ + α₃ • b₃ := by
            dsimp only [p]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12]
          rwa [hComb] at hp3
    have hCarrierEq : fc1cSdBaryIncl K' '' surf2Carrier N L_lid =
        fc1cLocalLidSet K' σ'_side vMap u b := by
      ext z
      constructor
      · rintro ⟨x, ⟨f, hf_mem, hx_carr⟩, rfl⟩
        dsimp only [L_lid, fc1cLidTris] at hf_mem
        rcases List.mem_map.mp hf_mem with ⟨⟨fl, hfl⟩, _, rfl⟩
        have hfl_filt := Finset.mem_filter.mp hfl
        rcases hfl_filt with ⟨hmem_prod, hcard1, hvu_in1, ⟨w, hw_in1, hw_sgn⟩,
          h12, h23, ⟨t, ht_in, h3_eq⟩⟩
        have hs1 : fl.1 ∈ fc1cSdFinset K' := (Finset.mem_product.mp hmem_prod).1
        have hs23 := (Finset.mem_product.mp hmem_prod).2
        have hs2 : fl.2.1 ∈ fc1cSdFinset K' := (Finset.mem_product.mp hs23).1
        have hs3 : fl.2.2 ∈ fc1cSdFinset K' := (Finset.mem_product.mp hs23).2
        let j₁ : Fin N := fc1cSdEquiv K' ⟨fl.1, hs1⟩
        let j₂ : Fin N := fc1cSdEquiv K' ⟨fl.2.1, hs2⟩
        let j₃ : Fin N := fc1cSdEquiv K' ⟨fl.2.2, hs3⟩
        have hvw_ne : vMap u ≠ w := by
          intro heq
          rw [heq, hw_sgn] at hv_zero
          exact hsgn_ne_zero hv_zero
        have hfl1_eq : fl.1 = ({vMap u, w} : Finset (Fin K'.n)) := by
          symm
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact hvu_in1
            · rw [Finset.mem_singleton.mp hy']; exact hw_in1
          · rw [hcard1, Finset.card_pair hvw_ne]
        have hc12 : fl.1.card < fl.2.1.card := Finset.card_lt_card h12
        have hc23 : fl.2.1.card < fl.2.2.card := Finset.card_lt_card h23
        have hj12 : j₁ ≠ j₂ := by
          intro h
          have he := Subtype.ext_iff.mp ((fc1cSdEquiv K').injective h)
          dsimp at he; rw [he] at hc12; omega
        have hj23 : j₂ ≠ j₃ := by
          intro h
          have he := Subtype.ext_iff.mp ((fc1cSdEquiv K').injective h)
          dsimp at he; rw [he] at hc23; omega
        have hj13 : j₁ ≠ j₃ := by
          intro h
          have he := Subtype.ext_iff.mp ((fc1cSdEquiv K').injective h)
          dsimp at he; rw [he] at hc12; omega
        rcases hx_carr with ⟨hx_nonneg, hx_sum1, hx_supp⟩
        have hSum3 : x j₁ + x j₂ + x j₃ = 1 := by
          have hSubSum : ∑ j ∈ ({j₁, j₂, j₃} : Finset (Fin N)), x j = ∑ j : Fin N, x j :=
            Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hx_supp j hj)
          rw [hx_sum1] at hSubSum
          rw [Finset.sum_insert (by simp [hj12, hj13]),
              Finset.sum_insert (Finset.notMem_singleton.mpr hj23),
              Finset.sum_singleton, ← add_assoc] at hSubSum
          exact hSubSum
        have hBaryExpand : fc1cSdBaryIncl K' x =
            x j₁ • simpBarycenter K'.n {vMap u, w} +
            x j₂ • simpBarycenter K'.n fl.2.1 +
            x j₃ • simpBarycenter K'.n (zhTetFinset t) := by
          change (∑ j : Fin N, x j • simpBarycenter K'.n ((fc1cSdEquiv K').symm j).1) = _
          rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂, j₃} : Finset (Fin N)))
            (fun j _ hj => by rw [hx_supp j hj, zero_smul])]
          rw [Finset.sum_insert (by simp [hj12, hj13]),
              Finset.sum_insert (Finset.notMem_singleton.mpr hj23),
              Finset.sum_singleton, ← add_assoc]
          simp only [j₁, j₂, j₃, Equiv.symm_apply_apply, hfl1_eq, h3_eq]
        refine ⟨w, fl.2.1, t, ht_in, hw_sgn, ?_, ?_, ?_⟩
        · rwa [← hfl1_eq]
        · rwa [← h3_eq]
        · rw [hConv3]
          exact ⟨x j₁, x j₂, x j₃, hx_nonneg j₁, hx_nonneg j₂, hx_nonneg j₃, hSum3, hBaryExpand⟩
      · rintro ⟨w, s₂, t, ht_in, hw_sgn, h12, h23, hz_conv⟩
        have hvw_ne : vMap u ≠ w := by
          intro heq
          rw [heq, hw_sgn] at hv_zero
          exact hsgn_ne_zero hv_zero
        let s₁ : Finset (Fin K'.n) := {vMap u, w}
        let s₃ : Finset (Fin K'.n) := zhTetFinset t
        have hs₁_sub : s₁ ⊆ s₃ := h12.subset.trans h23.subset
        have hvu_s1 : vMap u ∈ s₁ := Finset.mem_insert_self _ _
        have hw_s1 : w ∈ s₁ := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hs₁_sd : s₁ ∈ fc1cSdFinset K' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨vMap u, hvu_s1⟩, t, ht_in, hs₁_sub⟩
        have hs₂_sd : s₂ ∈ fc1cSdFinset K' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨vMap u, h12.subset hvu_s1⟩, t, ht_in, h23.subset⟩
        have hs₃_sd : s₃ ∈ fc1cSdFinset K' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨vMap u, hs₁_sub hvu_s1⟩, t, ht_in, Finset.Subset.rfl⟩
        let fl := (s₁, s₂, s₃)
        have hfl : fl ∈ fc1cLidFlagFinset K' σ'_side vMap u b := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs₁_sd,
            Finset.mem_product.mpr ⟨hs₂_sd, hs₃_sd⟩⟩, ?_⟩
          exact ⟨Finset.card_pair hvw_ne, hvu_s1, ⟨w, hw_s1, hw_sgn⟩,
            h12, h23, ⟨t, ht_in, rfl⟩⟩
        let j₁ : Fin N := fc1cSdEquiv K' ⟨s₁, hs₁_sd⟩
        let j₂ : Fin N := fc1cSdEquiv K' ⟨s₂, hs₂_sd⟩
        let j₃ : Fin N := fc1cSdEquiv K' ⟨s₃, hs₃_sd⟩
        have hc12 : s₁.card < s₂.card := Finset.card_lt_card h12
        have hc23 : s₂.card < s₃.card := Finset.card_lt_card h23
        have hj12 : j₁ ≠ j₂ := by
          intro h
          have he := Subtype.ext_iff.mp ((fc1cSdEquiv K').injective h)
          dsimp at he; rw [he] at hc12; omega
        have hj23 : j₂ ≠ j₃ := by
          intro h
          have he := Subtype.ext_iff.mp ((fc1cSdEquiv K').injective h)
          dsimp at he; rw [he] at hc23; omega
        have hj13 : j₁ ≠ j₃ := by
          intro h
          have he := Subtype.ext_iff.mp ((fc1cSdEquiv K').injective h)
          dsimp at he; rw [he] at hc12; omega
        have hf_in_lid : ({j₁, j₂, j₃} : Finset (Fin N)) ∈ L_lid := by
          dsimp only [L_lid, fc1cLidTris]
          refine List.mem_map.mpr ⟨⟨fl, hfl⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
        obtain ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hαs, hz_eq⟩ := (hConv3 _ _ _ z).mp hz_conv
        let x : Fin N → ℝ := fun j =>
          if j = j₁ then α₁ else if j = j₂ then α₂ else if j = j₃ then α₃ else 0
        have hx_j1 : x j₁ = α₁ := by simp [x]
        have hx_j2 : x j₂ = α₂ := by simp [x, hj12.symm]
        have hx_j3 : x j₃ = α₃ := by simp [x, hj13.symm, hj23.symm]
        have hx_out : ∀ j : Fin N, j ∉ ({j₁, j₂, j₃} : Finset (Fin N)) → x j = 0 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [x, hj.1, hj.2.1, hj.2.2]
        refine ⟨x, ⟨{j₁, j₂, j₃}, hf_in_lid, ?_⟩, ?_⟩
        · refine ⟨fun j => ?_, ?_, hx_out⟩
          · dsimp only [x]
            split_ifs <;> linarith
          · rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂, j₃} : Finset (Fin N)))
              (fun j _ hj => hx_out j hj)]
            rw [Finset.sum_insert (by simp [hj12, hj13]),
                Finset.sum_insert (Finset.notMem_singleton.mpr hj23),
                Finset.sum_singleton, hx_j1, hx_j2, hx_j3, ← add_assoc]
            exact hαs
        · change (∑ j : Fin N, x j • simpBarycenter K'.n ((fc1cSdEquiv K').symm j).1) = z
          rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂, j₃} : Finset (Fin N)))
            (fun j _ hj => by rw [hx_out j hj, zero_smul])]
          rw [Finset.sum_insert (by simp [hj12, hj13]),
              Finset.sum_insert (Finset.notMem_singleton.mpr hj23),
              Finset.sum_singleton, hx_j1, hx_j2, hx_j3, ← add_assoc]
          simp only [j₁, j₂, j₃, Equiv.symm_apply_apply]
          exact hz_eq.symm
    have hInjLid : Set.InjOn (fc1cSdBaryIncl K') (surf2Carrier N L_lid) := by
      rintro x₁ ⟨f₁, hf₁_mem, hx₁_carr⟩ x₂ ⟨f₂, hf₂_mem, hx₂_carr⟩ hImgEq
      let g : Fin N → Finset (Fin K'.n) := fun j => ((fc1cSdEquiv K').symm j).1
      have hg_inj : Function.Injective g :=
        Subtype.val_injective.comp (fc1cSdEquiv K').symm.injective
      have hg_ne : ∀ j : Fin N, (g j).Nonempty := fun j =>
        (Finset.mem_filter.mp ((fc1cSdEquiv K').symm j).2).2.1
      have hTriChain : ∀ f ∈ L_lid, ∀ ja ∈ f, ∀ jb ∈ f, g ja ⊆ g jb ∨ g jb ⊆ g ja := by
        intro f hf ja hja jb hjb
        dsimp only [L_lid, fc1cLidTris] at hf
        rcases List.mem_map.mp hf with ⟨⟨fl, hfl⟩, _, rfl⟩
        rcases Finset.mem_filter.mp hfl with ⟨_, _, _, _, h12, h23, _⟩
        have hja_eq : g ja = fl.1 ∨ g ja = fl.2.1 ∨ g ja = fl.2.2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hja
          rcases hja with rfl | rfl | rfl
          · left; simp [g]
          · right; left; simp [g]
          · right; right; simp [g]
        have hjb_eq : g jb = fl.1 ∨ g jb = fl.2.1 ∨ g jb = fl.2.2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjb
          rcases hjb with rfl | rfl | rfl
          · left; simp [g]
          · right; left; simp [g]
          · right; right; simp [g]
        rcases hja_eq with ha | ha | ha <;> rcases hjb_eq with hb | hb | hb <;> rw [ha, hb]
        · left; exact Finset.Subset.rfl
        · left; exact h12.subset
        · left; exact h12.subset.trans h23.subset
        · right; exact h12.subset
        · left; exact Finset.Subset.rfl
        · left; exact h23.subset
        · right; exact h12.subset.trans h23.subset
        · right; exact h23.subset
        · left; exact Finset.Subset.rfl
      let J₁ : Finset (Fin N) := Finset.univ.filter (fun j => 0 < x₁ j)
      let J₂ : Finset (Fin N) := Finset.univ.filter (fun j => 0 < x₂ j)
      let S₁ : Finset (Finset (Fin K'.n)) := J₁.image g
      let S₂ : Finset (Finset (Fin K'.n)) := J₂.image g
      let α : Finset (Fin K'.n) → ℝ := fun s =>
        if hs : s ∈ fc1cSdFinset K' then x₁ (fc1cSdEquiv K' ⟨s, hs⟩) else 0
      let β : Finset (Fin K'.n) → ℝ := fun s =>
        if hs : s ∈ fc1cSdFinset K' then x₂ (fc1cSdEquiv K' ⟨s, hs⟩) else 0
      have hα_g : ∀ j : Fin N, α (g j) = x₁ j := by
        intro j
        have hs : g j ∈ fc1cSdFinset K' := ((fc1cSdEquiv K').symm j).2
        simp only [α, hs, ↓reduceDIte]
        have hSub : (⟨g j, hs⟩ : ↥(fc1cSdFinset K')) = (fc1cSdEquiv K').symm j :=
          Subtype.ext rfl
        rw [hSub, Equiv.apply_symm_apply]
      have hβ_g : ∀ j : Fin N, β (g j) = x₂ j := by
        intro j
        have hs : g j ∈ fc1cSdFinset K' := ((fc1cSdEquiv K').symm j).2
        simp only [β, hs, ↓reduceDIte]
        have hSub : (⟨g j, hs⟩ : ↥(fc1cSdFinset K')) = (fc1cSdEquiv K').symm j :=
          Subtype.ext rfl
        rw [hSub, Equiv.apply_symm_apply]
      have hSumS₁ : (∑ s ∈ S₁, α s • simpBarycenter K'.n s) = fc1cSdBaryIncl K' x₁ := by
        dsimp only [S₁]
        rw [Finset.sum_image (fun a _ b _ hab => hg_inj hab)]
        simp only [hα_g]
        change (∑ j ∈ J₁, x₁ j • simpBarycenter K'.n (g j)) =
          (∑ j : Fin N, x₁ j • simpBarycenter K'.n (g j))
        refine Finset.sum_subset (Finset.subset_univ J₁) ?_
        intro j _ hj_not
        have hj_le : x₁ j ≤ 0 := not_lt.mp (fun hpos => hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩))
        have hj_zero : x₁ j = 0 := le_antisymm hj_le (hx₁_carr.1 j)
        rw [hj_zero, zero_smul]
      have hSumS₂ : (∑ s ∈ S₂, β s • simpBarycenter K'.n s) = fc1cSdBaryIncl K' x₂ := by
        dsimp only [S₂]
        rw [Finset.sum_image (fun a _ b _ hab => hg_inj hab)]
        simp only [hβ_g]
        change (∑ j ∈ J₂, x₂ j • simpBarycenter K'.n (g j)) =
          (∑ j : Fin N, x₂ j • simpBarycenter K'.n (g j))
        refine Finset.sum_subset (Finset.subset_univ J₂) ?_
        intro j _ hj_not
        have hj_le : x₂ j ≤ 0 := not_lt.mp (fun hpos => hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩))
        have hj_zero : x₂ j = 0 := le_antisymm hj_le (hx₂_carr.1 j)
        rw [hj_zero, zero_smul]
      have hS₁_pos : ∀ s ∈ S₁, s.Nonempty ∧ 0 < α s := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
        rw [hα_g]
        exact ⟨hg_ne j, (Finset.mem_filter.mp hj).2⟩
      have hS₂_pos : ∀ s ∈ S₂, s.Nonempty ∧ 0 < β s := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
        rw [hβ_g]
        exact ⟨hg_ne j, (Finset.mem_filter.mp hj).2⟩
      have hS₁_ord : ∀ a ∈ S₁, ∀ c ∈ S₁, a ⊆ c ∨ c ⊆ a := by
        intro a ha c hc
        rcases Finset.mem_image.mp ha with ⟨ja, hja, rfl⟩
        rcases Finset.mem_image.mp hc with ⟨jc, hjc, rfl⟩
        have hja_f : ja ∈ f₁ := by
          by_contra hnot
          have h0 := hx₁_carr.2.2 ja hnot
          have hpos := (Finset.mem_filter.mp hja).2
          linarith
        have hjc_f : jc ∈ f₁ := by
          by_contra hnot
          have h0 := hx₁_carr.2.2 jc hnot
          have hpos := (Finset.mem_filter.mp hjc).2
          linarith
        exact hTriChain f₁ hf₁_mem ja hja_f jc hjc_f
      have hS₂_ord : ∀ a ∈ S₂, ∀ c ∈ S₂, a ⊆ c ∨ c ⊆ a := by
        intro a ha c hc
        rcases Finset.mem_image.mp ha with ⟨ja, hja, rfl⟩
        rcases Finset.mem_image.mp hc with ⟨jc, hjc, rfl⟩
        have hja_f : ja ∈ f₂ := by
          by_contra hnot
          have h0 := hx₂_carr.2.2 ja hnot
          have hpos := (Finset.mem_filter.mp hja).2
          linarith
        have hjc_f : jc ∈ f₂ := by
          by_contra hnot
          have h0 := hx₂_carr.2.2 jc hnot
          have hpos := (Finset.mem_filter.mp hjc).2
          linarith
        exact hTriChain f₂ hf₂_mem ja hja_f jc hjc_f
      obtain ⟨hS_eq, hW_eq⟩ := hFlagUniqueFinset S₁.card S₁ S₂ α β rfl
        hS₁_pos hS₂_pos hS₁_ord hS₂_ord (by rw [hSumS₁, hSumS₂, hImgEq])
      funext j
      by_cases hj₁ : j ∈ J₁
      · have hg_in : g j ∈ S₁ := Finset.mem_image_of_mem g hj₁
        have h := hW_eq (g j) hg_in
        rwa [hα_g, hβ_g] at h
      · have hj₂ : j ∉ J₂ := by
          intro hj₂_in
          have hg_in₂ : g j ∈ S₂ := Finset.mem_image_of_mem g hj₂_in
          rw [← hS_eq] at hg_in₂
          rcases Finset.mem_image.mp hg_in₂ with ⟨j', hj'₁, hgj⟩
          rw [hg_inj hgj] at hj'₁
          exact hj₁ hj'₁
        have hx₁_0 : x₁ j = 0 := by
          have hj_le : x₁ j ≤ 0 := not_lt.mp (fun hpos => hj₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩))
          exact le_antisymm hj_le (hx₁_carr.1 j)
        have hx₂_0 : x₂ j = 0 := by
          have hj_le : x₂ j ≤ 0 := not_lt.mp (fun hpos => hj₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩))
          exact le_antisymm hj_le (hx₂_carr.1 j)
        rw [hx₁_0, hx₂_0]
    exact ⟨cyc_lid, hDisk, hWalk, hMap, hCarrierEq, hInjLid⟩

