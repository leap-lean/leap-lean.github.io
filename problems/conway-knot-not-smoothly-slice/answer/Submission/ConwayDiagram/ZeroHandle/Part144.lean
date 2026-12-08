import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2cl_lid_comb_disk_and_bdry_walk : ∀ (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
      (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
      (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂) (b : Bool) (us : List (Fin N₂)),
      IsCut2CLCombExcisionCore K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap →
      3 ≤ us.length → us.Nodup → u ∉ us →
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p ∧
        (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
       ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) ∧
        (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
          us[i.val]'i.isLt ∉ cyc₂_m ∧ us[i.val]'i.isLt ∉ cyc₂_p) ∧
        (∀ h0 : 0 < us.length,
          ((u, us[0]'h0) ∈
            (cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap) ∨
           (us[0]'h0, u) ∈
            (cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap))) ∧
        (∀ hL : us.length - 1 < us.length,
          ((u, us[us.length - 1]'hL) ∈
            (cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap) ∨
           (us[us.length - 1]'hL, u) ∈
            (cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap))) ∧
        (combLinkArrows tris₂ u).Perm ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
           us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))))) →
      IsCut2CLHemiLinkSpec K' h' c₁ cyc₂_m cyc₂_p vMap u b us →
      ∀ (tChainInt : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
        (wChainInt : Fin N₂ → List (Fin K'.n))
        (tChainBdry : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
        (wChainBdry : Fin N₂ → List (Fin K'.n)),
        (u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
          ∀ v ∈ us,
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
              (tChainInt v) (wChainInt v)) →
        ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
          (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u (us[i.val]'i.isLt) b
              (tChainInt (us[i.val]'i.isLt)) (wChainInt (us[i.val]'i.isLt))) ∧
          (∀ h0 : 0 < us.length,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[0]'h0) b
              (tChainBdry (us[0]'h0)) (wChainBdry (us[0]'h0))) ∧
          (∀ hL : us.length - 1 < us.length,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[us.length - 1]'hL) b
              (tChainBdry (us[us.length - 1]'hL)) (wChainBdry (us[us.length - 1]'hL)))) →
        ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
          ∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length,
            ∃! bChain : List (Fin K'.n),
              IsCut2CBdryArcChain K' h' c₁ vMap u (us[0]'h0) (us[us.length - 1]'hL) b bChain) →
        ∃ cyc_lid : List (Fin (cut2cSdCard K')),
          IsCombDisk2 (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) ∧
          IsBdryCycleWalk2 (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) cyc_lid ∧
          (u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
            (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
              (List.finRange us.length).flatMap (fun i =>
                let v := us[i.val]'i.isLt
                (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).dropLast)) ∧
          (∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length, ∀ bChain : List (Fin K'.n),
            (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
            IsCut2CBdryArcChain K' h' c₁ vMap u (us[0]'h0) (us[us.length - 1]'hL) b bChain →
            (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
              (cut2cBdryEdgeRimSimps (vMap u) (vMap (us[0]'h0))
                (tChainBdry (us[0]'h0)) (wChainBdry (us[0]'h0))).dropLast ++
              ((List.finRange (us.length - 2)).flatMap (fun i =>
                let v := us[i.val + 1]'(by omega)
                (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).dropLast)) ++
              (cut2cBdryEdgeRimSimps (vMap u) (vMap (us[us.length - 1]'hL))
                (tChainBdry (us[us.length - 1]'hL)) (wChainBdry (us[us.length - 1]'hL))).reverse ++
              cut2cBdryArcRimSimps (vMap u) bChain) :=
by
  intro K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap u b us
    hCore hus_len hus_nodup hu_not_us hFan hHemi
    tChainInt wChainInt tChainBdry wChainBdry hIntGiven hBdryGiven hArcUniq
  have hBase : IsCut2CLDLidBaseSpec K' h' c₁ cyc₂_m cyc₂_p vMap u b us := by
    clear hus_len hus_nodup hu_not_us hFan tChainInt wChainInt tChainBdry wChainBdry
      hIntGiven hBdryGiven hArcUniq
    let N := cut2cSdCard K'
    let Flags := cut2cLidFlagFinset K' h' c₁ vMap u b
    let L_lid := cut2cLidTris K' h' c₁ vMap u b
    let simpOf := cut2cldSimpOf K'
    let v_u := vMap u
    let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
    let B_u : Finset (Fin K'.n) := (us.map vMap).toFinset
    let D_b : List (Finset (Fin K'.n)) := cut2clHemiTris K' h' c₁ vMap u b
    let V_D : Finset (Fin K'.n) := surf2Verts K'.n D_b
    let V_int : Finset (Fin K'.n) := V_D \ B_u
    let E_D : Finset (Finset (Fin K'.n)) := surf2Edges K'.n D_b
    let E_α : Finset (Finset (Fin K'.n)) :=
      if u ∉ cyc₂_m ∧ u ∉ cyc₂_p then
        ((List.finRange us.length).map (fun i =>
          ({vMap (us[i.val]'i.isLt),
            vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
            Finset (Fin K'.n)))).toFinset
      else
        ((List.finRange (us.length - 1)).map (fun i =>
          ({vMap (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))),
            vMap (us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))} :
            Finset (Fin K'.n)))).toFinset
    let E_bdryK : Finset (Finset (Fin K'.n)) := by
      classical exact E_D.filter (fun e => ¬ (e ⊆ B_u) ∧ K'.isBdryFace (insert v_u e))
    have hFC1 : IsFC1CombMan3 K' := hCore.2.1
    have hTetsMapNodup : (K'.tets.map zhTetFinset).Nodup := hFC1.2.1
    have hTetCard4 : ∀ t ∈ K'.tets, (zhTetFinset t).card = 4 := hFC1.2.2.1
    have hFaceMult12 : ∀ f : Finset (Fin K'.n), f.card = 3 → (∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
        (K'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (K'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 :=
      hFC1.2.2.2.2.1
    rcases hHemi with ⟨_hDbNe, _hDbNodup, hDbProps, hTetInDb, hVD_C2, hBu_sub_VD, _hBuCard,
      hVintIff, _hEα_sub, _hIntCase, _hBdryCase, hSubBuIff, _hBdryDbEq, _hDisjαBdry,
      _hDbEdgeMult, _hEulerDb, hVintNe, _hVintConn⟩

    have hSimpOfInj : Function.Injective simpOf := by
      intro j₁ j₂ hEq
      exact (cut2cSdEquiv K').symm.injective (Subtype.ext hEq)

    have hSimpOfSurj : ∀ s ∈ cut2cSdFinset K', ∃ j : Fin N, simpOf j = s := by
      intro s hs
      refine ⟨cut2cSdEquiv K' ⟨s, hs⟩, ?_⟩
      change ((cut2cSdEquiv K').symm (cut2cSdEquiv K' ⟨s, hs⟩)).1 = s
      rw [Equiv.symm_apply_apply]

    have hSimpOfMem : ∀ j : Fin N, simpOf j ∈ cut2cSdFinset K' :=
      fun j => ((cut2cSdEquiv K').symm j).2

    have hvu_C2 : v_u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)

    have hBu_sub_C2 : B_u ⊆ C'₂ := by
      intro y hy
      rcases List.mem_map.mp (List.mem_toFinset.mp hy) with ⟨v, _, rfl⟩
      exact Finset.mem_image_of_mem vMap (Finset.mem_univ v)

    have hvu_not_VD : v_u ∉ V_D := by
      intro hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨f, hf, hvu_f⟩
      exact (hDbProps f hf).2.1 hvu_f

    have hvu_not_Bu : v_u ∉ B_u := fun h => hvu_not_VD (hBu_sub_VD h)
    have hvu_not_Vint : v_u ∉ V_int := fun h => hvu_not_VD (Finset.mem_sdiff.mp h).1

    have hSubVD_sdiff_C2 : ∀ s : Finset (Fin K'.n), s ⊆ V_D → s \ C'₂ = s ∩ V_int := by
      intro s hs
      ext z
      simp only [V_int, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨hzs, hzC⟩
        exact ⟨hzs, hs hzs, fun hzB => hzC (hBu_sub_C2 hzB)⟩
      · rintro ⟨hzs, hzVD, hzB⟩
        refine ⟨hzs, fun hzC => hzB ?_⟩
        change z ∈ (us.map vMap).toFinset
        rw [← hVD_C2]
        exact Finset.mem_inter.mpr ⟨hzVD, hzC⟩

    have hDb_sub_VD : ∀ f ∈ D_b, f ⊆ V_D := by
      intro f hf z hzf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, f, hf, hzf⟩

    have hED_sub_VD : ∀ e ∈ E_D, e ⊆ V_D := by
      intro e he
      rcases (Finset.mem_filter.mp he).2.2 with ⟨f, hf, hef⟩
      exact hef.trans (hDb_sub_VD f hf)

    have hED_not_vu : ∀ e ∈ E_D, v_u ∉ e := by
      intro e he hvu
      exact hvu_not_VD (hED_sub_VD e he hvu)

    have hFlagUnpack : ∀ fl : Finset (Fin K'.n) × Finset (Fin K'.n) × Finset (Fin K'.n),
        fl ∈ Flags ↔
          ∃ (f : Finset (Fin K'.n)) (w x : Fin K'.n),
            f ∈ D_b ∧ w ∈ f ∩ V_int ∧ x ∈ f \ {w} ∧
            fl = ({v_u, w}, {v_u, w, x}, insert v_u f) := by
      rintro ⟨s₁, s₂, s₃⟩
      have hMemFlags : (s₁, s₂, s₃) ∈ Flags ↔
          ((s₁ ∈ cut2cSdFinset K' ∧ s₂ ∈ cut2cSdFinset K' ∧ s₃ ∈ cut2cSdFinset K') ∧
            s₁.card = 2 ∧ v_u ∈ s₁ ∧ (∃ w ∈ s₁ \ C'₂, cut2cSidePred h' c₁ b w) ∧
            s₁ ⊂ s₂ ∧ s₂ ⊂ s₃ ∧ (∃ t ∈ K'.tets, s₃ = zhTetFinset t)) := by
        dsimp only [Flags, cut2cLidFlagFinset]
        classical
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
      rw [hMemFlags]
      constructor
      · rintro ⟨_, hc1, hvu_s1, ⟨w, hw_s1C, hw_side⟩, hs12, hs23, ⟨t, ht, hs3_eq⟩⟩
        have hw_s1 : w ∈ s₁ := (Finset.mem_sdiff.mp hw_s1C).1
        have hw_notC : w ∉ C'₂ := (Finset.mem_sdiff.mp hw_s1C).2
        have hvu_ne_w : v_u ≠ w := fun h => hw_notC (h ▸ hvu_C2)
        have hs1_eq : s₁ = {v_u, w} := by
          refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hc1, Finset.card_pair hvu_ne_w])).symm
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hvu_s1
          · exact (Finset.mem_singleton.mp hz') ▸ hw_s1
        have hc3 : s₃.card = 4 := hs3_eq ▸ hTetCard4 t ht
        have hc12 : s₁.card < s₂.card := Finset.card_lt_card hs12
        have hc23 : s₂.card < s₃.card := Finset.card_lt_card hs23
        have hc2 : s₂.card = 3 := by omega
        have hs1_sub_t : s₁ ⊆ zhTetFinset t := hs3_eq ▸ (hs12.subset.trans hs23.subset)
        have hvu_t : v_u ∈ zhTetFinset t := hs1_sub_t hvu_s1
        have hw_tC : w ∈ zhTetFinset t \ C'₂ := Finset.mem_sdiff.mpr ⟨hs1_sub_t hw_s1, hw_notC⟩
        let f : Finset (Fin K'.n) := zhTetFinset t \ {v_u}
        have hf_Db : f ∈ D_b := ((hTetInDb t ht).mp ⟨hvu_t, w, hw_tC, hw_side⟩).2
        have hs3_ins : s₃ = insert v_u f := by
          rw [hs3_eq]
          ext z
          simp only [f, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · intro hz; by_cases h : z = v_u; exact Or.inl h; exact Or.inr ⟨hz, h⟩
          · rintro (rfl | ⟨hz, _⟩); exact hvu_t; exact hz
        have hw_f : w ∈ f :=
          Finset.mem_sdiff.mpr ⟨hs1_sub_t hw_s1, Finset.notMem_singleton.mpr hvu_ne_w.symm⟩
        have hw_Vint : w ∈ V_int := (hVintIff w).mpr ⟨hw_notC, hw_side, f, hf_Db, hw_f⟩
        have hsdiff_card : (s₂ \ s₁).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card hs12.subset
          omega
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsdiff_card
        have hx_mem : x ∈ s₂ \ s₁ := hx_eq ▸ Finset.mem_singleton_self x
        have hx_s2 : x ∈ s₂ := (Finset.mem_sdiff.mp hx_mem).1
        have hx_not_s1 : x ∉ s₁ := (Finset.mem_sdiff.mp hx_mem).2
        have hx_s3 : x ∈ insert v_u f := hs3_ins ▸ hs23.subset hx_s2
        have hx_ne_vu : x ≠ v_u := fun h => hx_not_s1 (h ▸ hvu_s1)
        have hx_ne_w : x ≠ w := fun h => hx_not_s1 (h ▸ hw_s1)
        have hx_f : x ∈ f := by
          rcases Finset.mem_insert.mp hx_s3 with rfl | hxf
          · exact False.elim (hx_ne_vu rfl)
          · exact hxf
        have hs2_eq : s₂ = {v_u, w, x} := by
          ext z
          constructor
          · intro hz
            by_cases hzs1 : z ∈ s₁
            · rw [hs1_eq] at hzs1
              rcases Finset.mem_insert.mp hzs1 with rfl | hzw
              · simp
              · rw [Finset.mem_singleton.mp hzw]; simp
            · have hz_diff : z ∈ s₂ \ s₁ := Finset.mem_sdiff.mpr ⟨hz, hzs1⟩
              rw [hx_eq, Finset.mem_singleton] at hz_diff
              rw [hz_diff]; simp
          · intro hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hs12.subset hvu_s1
            · exact hs12.subset hw_s1
            · exact hx_s2
        refine ⟨f, w, x, hf_Db, Finset.mem_inter.mpr ⟨hw_f, hw_Vint⟩,
          Finset.mem_sdiff.mpr ⟨hx_f, Finset.notMem_singleton.mpr hx_ne_w⟩, ?_⟩
        rw [hs1_eq, hs2_eq, hs3_ins]
      · rintro ⟨f, w, x, hf_Db, hw_fV, hx_fw, hEq⟩
        rcases Prod.ext_iff.mp hEq with ⟨h1_eq, hEq23⟩
        rcases Prod.ext_iff.mp hEq23 with ⟨h2_eq, h3_eq⟩
        dsimp only at h1_eq h2_eq h3_eq
        subst h1_eq; subst h2_eq; subst h3_eq
        have hw_f : w ∈ f := (Finset.mem_inter.mp hw_fV).1
        have hw_Vint : w ∈ V_int := (Finset.mem_inter.mp hw_fV).2
        rcases (hVintIff w).mp hw_Vint with ⟨hw_notC, hw_side, _⟩
        have hx_f : x ∈ f := (Finset.mem_sdiff.mp hx_fw).1
        have hx_ne_w : x ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx_fw).2
        have hvu_not_f : v_u ∉ f := (hDbProps f hf_Db).2.1
        have hvu_ne_w : v_u ≠ w := fun h => hvu_not_f (h ▸ hw_f)
        have hvu_ne_x : v_u ≠ x := fun h => hvu_not_f (h ▸ hx_f)
        have hf_in_hemi : f ∈ cut2clHemiTris K' h' c₁ vMap u b := hf_Db
        dsimp only [cut2clHemiTris] at hf_in_hemi
        rcases List.mem_map.mp hf_in_hemi with ⟨t, ht_filt, hf_eq⟩
        have ht_mem : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
        have hvu_t : v_u ∈ zhTetFinset t := by
          have hd := (List.mem_filter.mp ht_filt).2
          classical
          exact (of_decide_eq_true hd).1
        have hins_eq : insert v_u f = zhTetFinset t := by
          rw [← hf_eq]
          ext z
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro (rfl | ⟨hz, _⟩); exact hvu_t; exact hz
          · intro hz; by_cases h : z = v_u; exact Or.inl h; exact Or.inr ⟨hz, h⟩
        have hs1_sub : ({v_u, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t := by
          rw [← hins_eq]
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzw
          · simp
          · rw [Finset.mem_singleton.mp hzw]; exact Finset.mem_insert_of_mem hw_f
        have hs2_sub : ({v_u, w, x} : Finset (Fin K'.n)) ⊆ zhTetFinset t := by
          rw [← hins_eq]
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · simp
          · exact Finset.mem_insert_of_mem hw_f
          · exact Finset.mem_insert_of_mem hx_f
        have hs1_sd : ({v_u, w} : Finset (Fin K'.n)) ∈ cut2cSdFinset K' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v_u, by simp⟩, t, ht_mem, hs1_sub⟩
        have hs2_sd : ({v_u, w, x} : Finset (Fin K'.n)) ∈ cut2cSdFinset K' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v_u, by simp⟩, t, ht_mem, hs2_sub⟩
        have hs3_sd : insert v_u f ∈ cut2cSdFinset K' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v_u, by simp⟩, t, ht_mem, by rw [hins_eq]⟩
        refine ⟨⟨hs1_sd, hs2_sd, hs3_sd⟩, Finset.card_pair hvu_ne_w, by simp,
          ⟨w, Finset.mem_sdiff.mpr ⟨by simp, hw_notC⟩, hw_side⟩, ?_, ?_, ⟨t, ht_mem, hins_eq⟩⟩
        · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzw
            · simp
            · rw [Finset.mem_singleton.mp hzw]; simp
          · intro hEq12
            have hx_in : x ∈ ({v_u, w} : Finset (Fin K'.n)) := hEq12 ▸ by simp
            simp [hvu_ne_x.symm, hx_ne_w] at hx_in
        · refine Finset.ssubset_iff_subset_ne.mpr ⟨hins_eq.symm ▸ hs2_sub, ?_⟩
          · intro hEq23
            have hc2 : ({v_u, w, x} : Finset (Fin K'.n)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hvu_ne_w, hvu_ne_x]),
                  Finset.card_pair hx_ne_w.symm]
            have hc3 : (insert v_u f).card = 4 := hins_eq.symm ▸ hTetCard4 t ht_mem
            rw [hEq23] at hc2; omega

    let mkTri : {fl // fl ∈ Flags} → Finset (Fin N) := fun ⟨fl, hfl⟩ => by
      classical
      let hmem := (Finset.mem_filter.mp hfl).1
      let hs1 : fl.1 ∈ cut2cSdFinset K' := (Finset.mem_product.mp hmem).1
      let hs23 := (Finset.mem_product.mp hmem).2
      let hs2 : fl.2.1 ∈ cut2cSdFinset K' := (Finset.mem_product.mp hs23).1
      let hs3 : fl.2.2 ∈ cut2cSdFinset K' := (Finset.mem_product.mp hs23).2
      exact {cut2cSdEquiv K' ⟨fl.1, hs1⟩, cut2cSdEquiv K' ⟨fl.2.1, hs2⟩, cut2cSdEquiv K' ⟨fl.2.2, hs3⟩}

    have hLidEqMap : L_lid = Flags.attach.toList.map mkTri := rfl

    have hFlagCards : ∀ a : {fl // fl ∈ Flags},
        a.1.1.card = 2 ∧ a.1.2.1.card = 3 ∧ a.1.2.2.card = 4 := by
      intro ⟨fl, hfl⟩
      obtain ⟨f, w, x, hf_Db, hw_fV, hx_fw, rfl⟩ := (hFlagUnpack fl).mp hfl
      have hw_f : w ∈ f := (Finset.mem_inter.mp hw_fV).1
      have hx_ne_w : x ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx_fw).2
      have hvu_not_f : v_u ∉ f := (hDbProps f hf_Db).2.1
      have hvu_ne_w : v_u ≠ w := fun h => hvu_not_f (h ▸ hw_f)
      have hvu_ne_x : v_u ≠ x := fun h => hvu_not_f (h ▸ (Finset.mem_sdiff.mp hx_fw).1)
      refine ⟨Finset.card_pair hvu_ne_w, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hvu_ne_w, hvu_ne_x]),
            Finset.card_pair hx_ne_w.symm]
      · rw [Finset.card_insert_of_notMem hvu_not_f, (hDbProps f hf_Db).1]

    have hMkTriSimps : ∀ a : {fl // fl ∈ Flags},
        ∃ j₁ j₂ j₃ : Fin N,
          mkTri a = {j₁, j₂, j₃} ∧
          simpOf j₁ = a.1.1 ∧ simpOf j₂ = a.1.2.1 ∧ simpOf j₃ = a.1.2.2 := by
      intro ⟨fl, hfl⟩
      classical
      let hmem := (Finset.mem_filter.mp hfl).1
      let hs1 : fl.1 ∈ cut2cSdFinset K' := (Finset.mem_product.mp hmem).1
      let hs23 := (Finset.mem_product.mp hmem).2
      let hs2 : fl.2.1 ∈ cut2cSdFinset K' := (Finset.mem_product.mp hs23).1
      let hs3 : fl.2.2 ∈ cut2cSdFinset K' := (Finset.mem_product.mp hs23).2
      refine ⟨cut2cSdEquiv K' ⟨fl.1, hs1⟩, cut2cSdEquiv K' ⟨fl.2.1, hs2⟩,
        cut2cSdEquiv K' ⟨fl.2.2, hs3⟩, rfl, ?_, ?_, ?_⟩ <;>
      · dsimp only [simpOf, cut2cldSimpOf]; rw [Equiv.symm_apply_apply]

    have hMkTriInj : Function.Injective mkTri := by
      intro a b hEq
      obtain ⟨ja1, ja2, ja3, hma, hsa1, hsa2, hsa3⟩ := hMkTriSimps a
      obtain ⟨jb1, jb2, jb3, hmb, hsb1, hsb2, hsb3⟩ := hMkTriSimps b
      rcases hFlagCards a with ⟨hca1, hca2, hca3⟩
      rcases hFlagCards b with ⟨hcb1, hcb2, hcb3⟩
      rw [hma, hmb] at hEq
      have h1 : a.1.1 = b.1.1 := by
        have hmem : ja1 ∈ ({jb1, jb2, jb3} : Finset (Fin N)) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact hsa1.symm.trans hsb1
        · exfalso; rw [hsa1] at hsb2; rw [hsb2] at hca1; omega
        · exfalso; rw [hsa1] at hsb3; rw [hsb3] at hca1; omega
      have h2 : a.1.2.1 = b.1.2.1 := by
        have hmem : ja2 ∈ ({jb1, jb2, jb3} : Finset (Fin N)) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exfalso; rw [hsa2] at hsb1; rw [hsb1] at hca2; omega
        · exact hsa2.symm.trans hsb2
        · exfalso; rw [hsa2] at hsb3; rw [hsb3] at hca2; omega
      have h3 : a.1.2.2 = b.1.2.2 := by
        have hmem : ja3 ∈ ({jb1, jb2, jb3} : Finset (Fin N)) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exfalso; rw [hsa3] at hsb1; rw [hsb1] at hca3; omega
        · exfalso; rw [hsa3] at hsb2; rw [hsb2] at hca3; omega
        · exact hsa3.symm.trans hsb3
      exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))

    have hLidMemIff : ∀ τ : Finset (Fin N),
        τ ∈ L_lid ↔
          ∃ (j₁ j₂ j₃ : Fin N) (f : Finset (Fin K'.n)) (w x : Fin K'.n),
            f ∈ D_b ∧ w ∈ f ∩ V_int ∧ x ∈ f \ {w} ∧
            simpOf j₁ = {v_u, w} ∧
            simpOf j₂ = {v_u, w, x} ∧
            simpOf j₃ = insert v_u f ∧
            τ = {j₁, j₂, j₃} := by
      intro τ
      rw [hLidEqMap, List.mem_map]
      constructor
      · rintro ⟨a, _, rfl⟩
        obtain ⟨j₁, j₂, j₃, hmt, hs1, hs2, hs3⟩ := hMkTriSimps a
        obtain ⟨f, w, x, hf, hw, hx, hfl_eq⟩ := (hFlagUnpack a.1).mp a.2
        rcases Prod.ext_iff.mp hfl_eq with ⟨he1, h23⟩
        rcases Prod.ext_iff.mp h23 with ⟨he2, he3⟩
        exact ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hs1.trans he1, hs2.trans he2, hs3.trans he3, hmt⟩
      · rintro ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩
        have hfl : ({v_u, w}, {v_u, w, x}, insert v_u f) ∈ Flags :=
          (hFlagUnpack _).mpr ⟨f, w, x, hf, hw, hx, rfl⟩
        let a : {fl // fl ∈ Flags} := ⟨({v_u, w}, {v_u, w, x}, insert v_u f), hfl⟩
        obtain ⟨ja1, ja2, ja3, hmt, hsa1, hsa2, hsa3⟩ := hMkTriSimps a
        refine ⟨a, Finset.mem_toList.mpr (Finset.mem_attach _ a), ?_⟩
        rw [hmt, hSimpOfInj (hsa1.trans hj1.symm), hSimpOfInj (hsa2.trans hj2.symm),
            hSimpOfInj (hsa3.trans hj3.symm)]

    have hLidNe : L_lid ≠ [] := by
      obtain ⟨w₀, hw₀⟩ := hVintNe
      rcases (hVintIff w₀).mp hw₀ with ⟨_, _, f₀, hf₀, hw₀_f⟩
      have hc_diff : (f₀ \ {w₀}).Nonempty := by
        rw [← Finset.card_pos]
        have hsub : ({w₀} : Finset (Fin K'.n)) ⊆ f₀ := Finset.singleton_subset_iff.mpr hw₀_f
        have hcs := Finset.card_sdiff_add_card_eq_card hsub
        have hcf := (hDbProps f₀ hf₀).1
        simp only [Finset.card_singleton] at hcs
        omega
      obtain ⟨x₀, hx₀⟩ := hc_diff
      have hfl : ({v_u, w₀}, {v_u, w₀, x₀}, insert v_u f₀) ∈ Flags :=
        (hFlagUnpack _).mpr ⟨f₀, w₀, x₀, hf₀, Finset.mem_inter.mpr ⟨hw₀_f, hw₀⟩, hx₀, rfl⟩
      let a₀ : {fl // fl ∈ Flags} := ⟨_, hfl⟩
      intro hNil
      have : mkTri a₀ ∈ L_lid := by
        rw [hLidEqMap]
        exact List.mem_map.mpr ⟨a₀, Finset.mem_toList.mpr (Finset.mem_attach _ a₀), rfl⟩
      rw [hNil] at this
      exact List.not_mem_nil this

    have hLidNodup : L_lid.Nodup := by
      rw [hLidEqMap]
      exact (Finset.nodup_toList _).map hMkTriInj

    have hLidTriCard : ∀ τ ∈ L_lid, τ.card = 3 := by
      intro τ hτ
      rw [hLidEqMap, List.mem_map] at hτ
      rcases hτ with ⟨a, _, rfl⟩
      obtain ⟨j₁, j₂, j₃, hmt, hs1, hs2, hs3⟩ := hMkTriSimps a
      rcases hFlagCards a with ⟨hc1, hc2, hc3⟩
      rw [hmt]
      have h12 : j₁ ≠ j₂ := fun h => by subst h; rw [hs1] at hs2; rw [hs2] at hc1; omega
      have h13 : j₁ ≠ j₃ := fun h => by subst h; rw [hs1] at hs3; rw [hs3] at hc1; omega
      have h23 : j₂ ≠ j₃ := fun h => by subst h; rw [hs2] at hs3; rw [hs3] at hc2; omega
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

    have hBuildTri : ∀ (f : Finset (Fin K'.n)) (w x : Fin K'.n),
        f ∈ D_b → w ∈ f ∩ V_int → x ∈ f \ {w} →
        ∃ j₁ j₂ j₃ : Fin N,
          simpOf j₁ = {v_u, w} ∧ (simpOf j₁).card = 2 ∧
          simpOf j₂ = {v_u, w, x} ∧ (simpOf j₂).card = 3 ∧
          simpOf j₃ = insert v_u f ∧ (simpOf j₃).card = 4 ∧
          ({j₁, j₂, j₃} : Finset (Fin N)) ∈ L_lid := by
      intro f w x hf hw hx
      have hfl : ({v_u, w}, {v_u, w, x}, insert v_u f) ∈ Flags :=
        (hFlagUnpack _).mpr ⟨f, w, x, hf, hw, hx, rfl⟩
      let a : {fl // fl ∈ Flags} := ⟨_, hfl⟩
      obtain ⟨j₁, j₂, j₃, hmt, hs1, hs2, hs3⟩ := hMkTriSimps a
      rcases hFlagCards a with ⟨hc1, hc2, hc3⟩
      have hmem : mkTri a ∈ L_lid := by
        rw [hLidEqMap]
        exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_attach _ a), rfl⟩
      rw [hmt] at hmem
      exact ⟨j₁, j₂, j₃, hs1, hs1 ▸ hc1, hs2, hs2 ▸ hc2, hs3, hs3 ▸ hc3, hmem⟩

    have hVertsGrade : ∀ j ∈ surf2Verts N L_lid,
        v_u ∈ simpOf j ∧ ((simpOf j).card = 2 ∨ (simpOf j).card = 3 ∨ (simpOf j).card = 4) := by
      intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨τ, hτ, hj_τ⟩
      obtain ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩ := (hLidMemIff τ).mp hτ
      obtain ⟨j₁', j₂', j₃', hj1', hc1, hj2', hc2, hj3', hc3, _⟩ := hBuildTri f w x hf hw hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj_τ
      rcases hj_τ with rfl | rfl | rfl
      · exact ⟨hj1 ▸ by simp, Or.inl (by rw [hj1, ← hj1']; exact hc1)⟩
      · exact ⟨hj2 ▸ by simp, Or.inr (Or.inl (by rw [hj2, ← hj2']; exact hc2))⟩
      · exact ⟨hj3 ▸ by simp, Or.inr (Or.inr (by rw [hj3, ← hj3']; exact hc3))⟩

    have hCard2Iff : ∀ s : Finset (Fin K'.n),
        (∃ j ∈ surf2Verts N L_lid, (simpOf j).card = 2 ∧ simpOf j = s) ↔
          ∃ w ∈ V_int, s = {v_u, w} := by
      intro s
      constructor
      · rintro ⟨j, hj, hc2, rfl⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨τ, hτ, hj_τ⟩
        obtain ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩ := (hLidMemIff τ).mp hτ
        obtain ⟨j₁', j₂', j₃', hj1', hc1', hj2', hc2', hj3', hc3', _⟩ := hBuildTri f w x hf hw hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj_τ
        rcases hj_τ with rfl | rfl | rfl
        · exact ⟨w, (Finset.mem_inter.mp hw).2, hj1⟩
        · exfalso; rw [hj2, ← hj2'] at hc2; omega
        · exfalso; rw [hj3, ← hj3'] at hc2; omega
      · rintro ⟨w, hw, rfl⟩
        rcases (hVintIff w).mp hw with ⟨_, _, f, hf, hw_f⟩
        have hc_diff : (f \ {w}).Nonempty := by
          rw [← Finset.card_pos]
          have hcs := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hw_f)
          have hcf := (hDbProps f hf).1
          simp only [Finset.card_singleton] at hcs; omega
        obtain ⟨x, hx⟩ := hc_diff
        obtain ⟨j₁, j₂, j₃, hj1, hc1, _, _, _, _, hmem⟩ :=
          hBuildTri f w x hf (Finset.mem_inter.mpr ⟨hw_f, hw⟩) hx
        exact ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hmem, by simp⟩, hc1, hj1⟩

    have hCard3Iff : ∀ s : Finset (Fin K'.n),
        (∃ j ∈ surf2Verts N L_lid, (simpOf j).card = 3 ∧ simpOf j = s) ↔
          ∃ e ∈ E_D \ E_α, s = insert v_u e := by
      intro s
      constructor
      · rintro ⟨j, hj, hc3, rfl⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨τ, hτ, hj_τ⟩
        obtain ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩ := (hLidMemIff τ).mp hτ
        obtain ⟨j₁', j₂', j₃', hj1', hc1', hj2', hc2', hj3', hc3', _⟩ := hBuildTri f w x hf hw hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj_τ
        rcases hj_τ with rfl | rfl | rfl
        · exfalso; rw [hj1, ← hj1'] at hc3; omega
        · have hw_f : w ∈ f := (Finset.mem_inter.mp hw).1
          have hw_Vint : w ∈ V_int := (Finset.mem_inter.mp hw).2
          have hx_f : x ∈ f := (Finset.mem_sdiff.mp hx).1
          have hx_ne_w : x ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx).2
          let e : Finset (Fin K'.n) := {w, x}
          have he_ED : e ∈ E_D := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, Finset.card_pair hx_ne_w.symm, f, hf, ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzx
            · exact hw_f
            · exact (Finset.mem_singleton.mp hzx) ▸ hx_f
          have he_not_Bu : ¬ (e ⊆ B_u) := by
            intro hsub
            exact (Finset.mem_sdiff.mp hw_Vint).2 (hsub (by simp [e]))
          have he_not_α : e ∉ E_α := fun hα => he_not_Bu ((hSubBuIff e he_ED).mpr hα)
          exact ⟨e, Finset.mem_sdiff.mpr ⟨he_ED, he_not_α⟩, hj2⟩
        · exfalso; rw [hj3, ← hj3'] at hc3; omega
      · rintro ⟨e, he_diff, rfl⟩
        have he_ED : e ∈ E_D := (Finset.mem_sdiff.mp he_diff).1
        have he_not_α : e ∉ E_α := (Finset.mem_sdiff.mp he_diff).2
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_ED).2.1
        rcases (Finset.mem_filter.mp he_ED).2.2 with ⟨f, hf, hef⟩
        have he_not_Bu : ¬ (e ⊆ B_u) := fun hsub => he_not_α ((hSubBuIff e he_ED).mp hsub)
        obtain ⟨w, hw_e, hw_not_Bu⟩ := Finset.not_subset.mp he_not_Bu
        have hw_Vint : w ∈ V_int := Finset.mem_sdiff.mpr ⟨hDb_sub_VD f hf (hef hw_e), hw_not_Bu⟩
        have hc_ew : (e \ {w}).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hw_e)
          simp only [Finset.card_singleton] at this
          omega
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc_ew
        have hx_mem : x ∈ e \ {w} := hx_eq ▸ Finset.mem_singleton_self x
        have hx_e : x ∈ e := (Finset.mem_sdiff.mp hx_mem).1
        have hx_ne_w : x ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx_mem).2
        have he_eq : e = {w, x} := by
          refine (Finset.eq_of_subset_of_card_le ?_ (by rw [he_card, Finset.card_pair hx_ne_w.symm])).symm
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzx
          · exact hw_e
          · exact (Finset.mem_singleton.mp hzx) ▸ hx_e
        obtain ⟨j₁, j₂, j₃, _, _, hj2, hc2, _, _, hmem⟩ :=
          hBuildTri f w x hf (Finset.mem_inter.mpr ⟨hef hw_e, hw_Vint⟩)
            (Finset.mem_sdiff.mpr ⟨hef hx_e, Finset.notMem_singleton.mpr hx_ne_w⟩)
        refine ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hmem, by simp⟩, hc2, ?_⟩
        rw [hj2, he_eq]

    have hCard4Iff : ∀ s : Finset (Fin K'.n),
        (∃ j ∈ surf2Verts N L_lid, (simpOf j).card = 4 ∧ simpOf j = s) ↔
          ∃ f ∈ D_b, s = insert v_u f := by
      intro s
      constructor
      · rintro ⟨j, hj, hc4, rfl⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨τ, hτ, hj_τ⟩
        obtain ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩ := (hLidMemIff τ).mp hτ
        obtain ⟨j₁', j₂', j₃', hj1', hc1', hj2', hc2', hj3', hc3', _⟩ := hBuildTri f w x hf hw hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj_τ
        rcases hj_τ with rfl | rfl | rfl
        · exfalso; rw [hj1, ← hj1'] at hc4; omega
        · exfalso; rw [hj2, ← hj2'] at hc4; omega
        · exact ⟨f, hf, hj3⟩
      · rintro ⟨f, hf, rfl⟩
        have hf_not_C2 : ¬ (f ⊆ C'₂) := (hDbProps f hf).2.2.1
        obtain ⟨w, hw_f, hw_not_C2⟩ := Finset.not_subset.mp hf_not_C2
        have hw_fV : w ∈ f ∩ V_int := by
          rw [← hSubVD_sdiff_C2 f (hDb_sub_VD f hf)]
          exact Finset.mem_sdiff.mpr ⟨hw_f, hw_not_C2⟩
        have hc_fw : (f \ {w}).Nonempty := by
          rw [← Finset.card_pos]
          have hcs := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hw_f)
          have hcf := (hDbProps f hf).1
          simp only [Finset.card_singleton] at hcs; omega
        obtain ⟨x, hx⟩ := hc_fw
        obtain ⟨j₁, j₂, j₃, _, _, _, _, hj3, hc3, hmem⟩ := hBuildTri f w x hf hw_fV hx
        exact ⟨j₃, Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hmem, by simp⟩, hc3, hj3⟩

    have hEdgeGrade : ∀ e_lid ∈ surf2Edges N L_lid,
        ∃ j_a j_b : Fin N,
          e_lid = {j_a, j_b} ∧
          simpOf j_a ⊂ simpOf j_b ∧
          (((simpOf j_a).card = 2 ∧ ((simpOf j_b).card = 3 ∨ (simpOf j_b).card = 4)) ∨
           ((simpOf j_a).card = 3 ∧ (simpOf j_b).card = 4)) := by
      intro e_lid he_lid
      have he_card : e_lid.card = 2 := (Finset.mem_filter.mp he_lid).2.1
      rcases (Finset.mem_filter.mp he_lid).2.2 with ⟨τ, hτ, he_sub⟩
      obtain ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩ := (hLidMemIff τ).mp hτ
      obtain ⟨j₁', j₂', j₃', hj1', hc1', hj2', hc2', hj3', hc3', _⟩ := hBuildTri f w x hf hw hx
      have hc1 : (simpOf j₁).card = 2 := by rw [hj1, ← hj1']; exact hc1'
      have hc2 : (simpOf j₂).card = 3 := by rw [hj2, ← hj2']; exact hc2'
      have hc3 : (simpOf j₃).card = 4 := by rw [hj3, ← hj3']; exact hc3'
      have hfl : ({v_u, w}, {v_u, w, x}, insert v_u f) ∈ Flags :=
        (hFlagUnpack _).mpr ⟨f, w, x, hf, hw, hx, rfl⟩
      have hfl_props := by classical exact (Finset.mem_filter.mp hfl).2
      have hs12 : simpOf j₁ ⊂ simpOf j₂ := by rw [hj1, hj2]; exact hfl_props.2.2.2.1
      have hs23 : simpOf j₂ ⊂ simpOf j₃ := by rw [hj2, hj3]; exact hfl_props.2.2.2.2.1
      have hs13 : simpOf j₁ ⊂ simpOf j₃ := hs12.trans hs23
      have hdiff_card : (({j₁, j₂, j₃} : Finset (Fin N)) \ e_lid).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card he_sub
        have hc_tau : ({j₁, j₂, j₃} : Finset (Fin N)).card = 3 := hLidTriCard _ hτ
        omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hz_mem : z ∈ ({j₁, j₂, j₃} : Finset (Fin N)) \ e_lid :=
        hz_eq ▸ Finset.mem_singleton_self z
      have hz_in : z ∈ ({j₁, j₂, j₃} : Finset (Fin N)) := (Finset.mem_sdiff.mp hz_mem).1
      have hz_not : z ∉ e_lid := (Finset.mem_sdiff.mp hz_mem).2
      have he_recover : ∀ a c : Fin N, ({j₁, j₂, j₃} : Finset (Fin N)) = {z, a, c} →
          a ≠ c → z ≠ a → z ≠ c → e_lid = {a, c} := by
        intro a c hτ_eq hac hza hzc
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [he_card, Finset.card_pair hac])).symm
        intro q hq
        have hq_τ : q ∈ ({j₁, j₂, j₃} : Finset (Fin N)) := by
          rw [hτ_eq]
          rcases Finset.mem_insert.mp hq with rfl | hqc
          · simp
          · rw [Finset.mem_singleton.mp hqc]; simp
        by_contra hq_not
        have hq_diff : q ∈ ({j₁, j₂, j₃} : Finset (Fin N)) \ e_lid :=
          Finset.mem_sdiff.mpr ⟨hq_τ, hq_not⟩
        rw [hz_eq, Finset.mem_singleton] at hq_diff
        subst hq_diff
        simp [hza, hzc] at hq
      have hj12 : j₁ ≠ j₂ := fun h => by subst h; omega
      have hj13 : j₁ ≠ j₃ := fun h => by subst h; omega
      have hj23 : j₂ ≠ j₃ := fun h => by subst h; omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
      rcases hz_in with rfl | rfl | rfl
      · refine ⟨j₂, j₃, he_recover j₂ j₃ rfl hj23 hj12 hj13, hs23, Or.inr ⟨hc2, hc3⟩⟩
      · refine ⟨j₁, j₃, he_recover j₁ j₃ (Finset.insert_comm j₁ z {j₃}) hj13 hj12.symm hj23, hs13,
          Or.inl ⟨hc1, Or.inr hc3⟩⟩
      · refine ⟨j₁, j₂, he_recover j₁ j₂
          (((Finset.insert_comm j₁ z {j₂}).symm.trans (congrArg (insert j₁) (Finset.pair_comm z j₂))).symm)
          hj12 hj13.symm hj23.symm, hs12, Or.inl ⟨hc1, Or.inl hc2⟩⟩
    have hLidFilterEqCard : ∀ (j_a j_b : Fin N),
        (simpOf j_a).card < (simpOf j_b).card →
        (L_lid.filter (fun τ => decide ({j_a, j_b} ⊆ τ))).length =
          (Flags.filter (fun fl =>
            ((simpOf j_a).card = 2 ∧ fl.1 = simpOf j_a ∨ (simpOf j_a).card = 3 ∧ fl.2.1 = simpOf j_a) ∧
            ((simpOf j_b).card = 3 ∧ fl.2.1 = simpOf j_b ∨ (simpOf j_b).card = 4 ∧ fl.2.2 = simpOf j_b))).card := by
      intro j_a j_b hlt
      rw [hLidEqMap, List.filter_map, List.length_map]
      let P : {fl // fl ∈ Flags} → Bool := fun a => decide ({j_a, j_b} ⊆ mkTri a)
      have hSubNodup : (Flags.attach.toList.filter P).Nodup :=
        (Finset.nodup_toList _).filter _
      change (Flags.attach.toList.filter P).length = _
      rw [← List.toFinset_card_of_nodup hSubNodup]
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha
        have haP : {j_a, j_b} ⊆ mkTri a := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
        obtain ⟨j₁, j₂, j₃, hmt, hs1, hs2, hs3⟩ := hMkTriSimps a
        rcases hFlagCards a with ⟨hc1, hc2, hc3⟩
        rw [hmt] at haP
        have hja : j_a ∈ ({j₁, j₂, j₃} : Finset (Fin N)) := haP (by simp)
        have hjb : j_b ∈ ({j₁, j₂, j₃} : Finset (Fin N)) := haP (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hja hjb
        refine Finset.mem_filter.mpr ⟨a.2, ?_, ?_⟩
        · rcases hja with rfl | rfl | rfl
          · exact Or.inl ⟨hs1 ▸ hc1, hs1.symm⟩
          · exact Or.inr ⟨hs2 ▸ hc2, hs2.symm⟩
          · exfalso
            rcases hjb with rfl | rfl | rfl <;> [rw [hs3, hs1] at hlt; rw [hs3, hs2] at hlt; skip] <;> omega
        · rcases hjb with rfl | rfl | rfl
          · exfalso
            rcases hja with rfl | rfl | rfl <;> [skip; rw [hs2, hs1] at hlt; rw [hs3, hs1] at hlt] <;> omega
          · exact Or.inl ⟨hs2 ▸ hc2, hs2.symm⟩
          · exact Or.inr ⟨hs3 ▸ hc3, hs3.symm⟩
      · intro a₁ _ a₂ _ hEq
        exact Subtype.ext hEq
      · intro fl hfl_filt
        rcases Finset.mem_filter.mp hfl_filt with ⟨hfl, hA, hB⟩
        let a : {x // x ∈ Flags} := ⟨fl, hfl⟩
        refine ⟨a, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨Finset.mem_toList.mpr (Finset.mem_attach _ a), decide_eq_true ?_⟩), rfl⟩
        obtain ⟨j₁, j₂, j₃, hmt, hs1, hs2, hs3⟩ := hMkTriSimps a
        rw [hmt]
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqb
        · rcases hA with ⟨_, h1⟩ | ⟨_, h2⟩
          · rw [hSimpOfInj (hs1.trans h1)]; simp
          · rw [hSimpOfInj (hs2.trans h2)]; simp
        · rw [Finset.mem_singleton.mp hqb]
          rcases hB with ⟨_, h2⟩ | ⟨_, h3⟩
          · rw [hSimpOfInj (hs2.trans h2)]; simp
          · rw [hSimpOfInj (hs3.trans h3)]; simp

    have hMult23 : ∀ j_a j_b : Fin N,
        {j_a, j_b} ∈ surf2Edges N L_lid → (simpOf j_a).card = 2 → (simpOf j_b).card = 3 →
        (L_lid.filter (fun τ => decide ({j_a, j_b} ⊆ τ))).length =
          (K'.tets.filter (fun t => decide (simpOf j_b ⊆ zhTetFinset t))).length := by
      intro j_a j_b he_lid hc2 hc3
      rw [hLidFilterEqCard j_a j_b (by omega)]
      rcases (Finset.mem_filter.mp he_lid).2.2 with ⟨τ₀, hτ₀, hsub₀⟩
      obtain ⟨j₁, j₂, j₃, f₀, w₀, x₀, hf₀, hw₀, hx₀, hj1, hj2, hj3, rfl⟩ := (hLidMemIff τ₀).mp hτ₀
      obtain ⟨j₁', j₂', j₃', hj1', hc1', hj2', hc2', hj3', hc3', _⟩ := hBuildTri f₀ w₀ x₀ hf₀ hw₀ hx₀
      have hja_eq : j_a = j₁ := by
        have hm : j_a ∈ ({j₁, j₂, j₃} : Finset (Fin N)) := hsub₀ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl; rfl
        · exfalso; rw [hj2, ← hj2'] at hc2; omega
        · exfalso; rw [hj3, ← hj3'] at hc2; omega
      have hjb_eq : j_b = j₂ := by
        have hm : j_b ∈ ({j₁, j₂, j₃} : Finset (Fin N)) := hsub₀ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exfalso; rw [hj1, ← hj1'] at hc3; omega
        · rfl
        · exfalso; rw [hj3, ← hj3'] at hc3; omega
      have hs1_eq : simpOf j_a = {v_u, w₀} := hja_eq ▸ hj1
      have hs2_eq : simpOf j_b = {v_u, w₀, x₀} := hjb_eq ▸ hj2
      have hTetsNodup : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hTetsMapNodup
      have hFiltNodup : (K'.tets.filter (fun t => decide (simpOf j_b ⊆ zhTetFinset t))).Nodup :=
        hTetsNodup.filter _
      rw [← List.toFinset_card_of_nodup hFiltNodup]
      symm
      refine Finset.card_bij (fun t _ => (simpOf j_a, simpOf j_b, zhTetFinset t)) ?_ ?_ ?_
      · intro t ht
        have ht_f := List.mem_filter.mp (List.mem_toFinset.mp ht)
        have ht_mem : t ∈ K'.tets := ht_f.1
        have hs2_sub_t : simpOf j_b ⊆ zhTetFinset t := of_decide_eq_true ht_f.2
        have hs1_sd : simpOf j_a ∈ cut2cSdFinset K' := hSimpOfMem j_a
        have hs2_sd : simpOf j_b ∈ cut2cSdFinset K' := hSimpOfMem j_b
        have hs3_sd : zhTetFinset t ∈ cut2cSdFinset K' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v_u, hs2_sub_t (hs2_eq ▸ by simp)⟩,
            t, ht_mem, Finset.Subset.rfl⟩
        have hw_Vint : w₀ ∈ V_int := (Finset.mem_inter.mp hw₀).2
        rcases (hVintIff w₀).mp hw_Vint with ⟨hw_notC, hw_side, _⟩
        have hs12 : simpOf j_a ⊂ simpOf j_b := by
          rw [hs1_eq, hs2_eq]
          have hx_ne_w : x₀ ≠ w₀ := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx₀).2
          have hvu_not_f0 : v_u ∉ f₀ := (hDbProps f₀ hf₀).2.1
          have hvu_ne_x : v_u ≠ x₀ := fun h => hvu_not_f0 (h ▸ (Finset.mem_sdiff.mp hx₀).1)
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzw
            · simp
            · rw [Finset.mem_singleton.mp hzw]; simp
          · intro hEq
            have : x₀ ∈ ({v_u, w₀} : Finset (Fin K'.n)) := hEq ▸ by simp
            simp [hvu_ne_x.symm, hx_ne_w] at this
        have hs23 : simpOf j_b ⊂ zhTetFinset t := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hs2_sub_t, fun hEq => ?_⟩
          have := hTetCard4 t ht_mem
          rw [← hEq] at this
          omega
        have hfl_in : (simpOf j_a, simpOf j_b, zhTetFinset t) ∈ Flags := by
          dsimp only [Flags, cut2cLidFlagFinset]
          classical
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs1_sd, Finset.mem_product.mpr ⟨hs2_sd, hs3_sd⟩⟩,
            hc2, by rw [hs1_eq]; exact Finset.mem_insert_self v_u {w₀},
            ⟨w₀, Finset.mem_sdiff.mpr ⟨by rw [hs1_eq]; simp, hw_notC⟩, hw_side⟩,
            hs12, hs23, ⟨t, ht_mem, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨hfl_in, Or.inl ⟨hc2, rfl⟩, Or.inl ⟨hc3, rfl⟩⟩
      · intro t₁ ht₁ t₂ ht₂ hEq
        have ht1_mem : t₁ ∈ K'.tets := (List.mem_filter.mp (List.mem_toFinset.mp ht₁)).1
        have ht2_mem : t₂ ∈ K'.tets := (List.mem_filter.mp (List.mem_toFinset.mp ht₂)).1
        have htet_eq : zhTetFinset t₁ = zhTetFinset t₂ := (Prod.ext_iff.mp (Prod.ext_iff.mp hEq).2).2
        obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem ht1_mem
        obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem ht2_mem
        have hmap_eq : (K'.tets.map zhTetFinset)[i₁]'(by simp [hi₁]) =
            (K'.tets.map zhTetFinset)[i₂]'(by simp [hi₂]) := by
          simpa using htet_eq
        have hi_eq : i₁ = i₂ := (hTetsMapNodup.getElem_inj_iff).mp hmap_eq
        subst hi_eq; rfl
      · intro fl hfl_filt
        rcases Finset.mem_filter.mp hfl_filt with ⟨hfl, hA, hB⟩
        have hfl1 : fl.1 = simpOf j_a := by
          rcases hA with ⟨_, h⟩ | ⟨hc, _⟩; exact h; omega
        have hfl2 : fl.2.1 = simpOf j_b := by
          rcases hB with ⟨_, h⟩ | ⟨hc, _⟩; exact h; omega
        have hfl_props := by classical exact (Finset.mem_filter.mp hfl).2
        obtain ⟨t, ht_mem, hs3_eq⟩ := hfl_props.2.2.2.2.2
        have hs2_sub : simpOf j_b ⊆ zhTetFinset t := by
          rw [← hfl2, ← hs3_eq]
          exact hfl_props.2.2.2.2.1.subset
        refine ⟨t, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_mem, decide_eq_true hs2_sub⟩), ?_⟩
        rcases fl with ⟨s₁, s₂, s₃⟩
        dsimp only at hfl1 hfl2 hs3_eq
        rw [hfl1, hfl2, hs3_eq]

    have hMult24 : ∀ e_lid ∈ surf2Edges N L_lid,
        ((∃ j_a ∈ e_lid, (simpOf j_a).card = 2) ∧ (∃ j_c ∈ e_lid, (simpOf j_c).card = 4)) →
        (L_lid.filter (fun τ => decide (e_lid ⊆ τ))).length = 2 := by
      rintro e_lid he_lid ⟨⟨j_a, hja_e, hca⟩, ⟨j_c, hjc_e, hcc⟩⟩
      have he_card : e_lid.card = 2 := (Finset.mem_filter.mp he_lid).2.1
      have hja_ne_jc : j_a ≠ j_c := fun h => by subst h; omega
      have he_eq : e_lid = {j_a, j_c} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [he_card, Finset.card_pair hja_ne_jc])).symm
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzc
        · exact hja_e
        · exact (Finset.mem_singleton.mp hzc) ▸ hjc_e
      rw [he_eq, hLidFilterEqCard j_a j_c (by omega)]
      rcases (Finset.mem_filter.mp he_lid).2.2 with ⟨τ₀, hτ₀, hsub₀⟩
      obtain ⟨j₁, j₂, j₃, f, w, x₀, hf, hw, hx₀, hj1, hj2, hj3, rfl⟩ := (hLidMemIff τ₀).mp hτ₀
      obtain ⟨j₁', j₂', j₃', hj1', hc1', hj2', hc2', hj3', hc3', _⟩ := hBuildTri f w x₀ hf hw hx₀
      have hja_eq : j_a = j₁ := by
        have hm : j_a ∈ ({j₁, j₂, j₃} : Finset (Fin N)) := hsub₀ hja_e
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl; rfl
        · exfalso; rw [hj2, ← hj2'] at hca; omega
        · exfalso; rw [hj3, ← hj3'] at hca; omega
      have hjc_eq : j_c = j₃ := by
        have hm : j_c ∈ ({j₁, j₂, j₃} : Finset (Fin N)) := hsub₀ hjc_e
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exfalso; rw [hj1, ← hj1'] at hcc; omega
        · exfalso; rw [hj2, ← hj2'] at hcc; omega
        · rfl
      have hs1_eq : simpOf j_a = {v_u, w} := hja_eq ▸ hj1
      have hs3_eq : simpOf j_c = insert v_u f := hjc_eq ▸ hj3
      have hw_f : w ∈ f := (Finset.mem_inter.mp hw).1
      have hc_fw : (f \ {w}).card = 2 := by
        have hcs := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hw_f)
        have hcf := (hDbProps f hf).1
        simp only [Finset.card_singleton] at hcs; omega
      refine Eq.trans ?_ hc_fw
      symm
      refine Finset.card_bij (fun x _ => ({v_u, w}, {v_u, w, x}, insert v_u f)) ?_ ?_ ?_
      · intro x hx
        have hfl : ({v_u, w}, {v_u, w, x}, insert v_u f) ∈ Flags :=
          (hFlagUnpack _).mpr ⟨f, w, x, hf, hw, hx, rfl⟩
        exact Finset.mem_filter.mpr ⟨hfl, Or.inl ⟨hca, hs1_eq.symm⟩, Or.inr ⟨hcc, hs3_eq.symm⟩⟩
      · intro x₁ hx₁ x₂ hx₂ hEq
        have hs2_eq : ({v_u, w, x₁} : Finset (Fin K'.n)) = {v_u, w, x₂} :=
          (Prod.ext_iff.mp (Prod.ext_iff.mp hEq).2).1
        have hx1_ne_w : x₁ ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx₁).2
        have hvu_not_f : v_u ∉ f := (hDbProps f hf).2.1
        have hx1_ne_vu : x₁ ≠ v_u := fun h => hvu_not_f (h ▸ (Finset.mem_sdiff.mp hx₁).1)
        have hx1_mem : x₁ ∈ ({v_u, w, x₂} : Finset (Fin K'.n)) := hs2_eq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1_mem
        rcases hx1_mem with h | h | h
        · exact False.elim (hx1_ne_vu h)
        · exact False.elim (hx1_ne_w h)
        · exact h
      · intro fl hfl_filt
        rcases Finset.mem_filter.mp hfl_filt with ⟨hfl, hA, hB⟩
        have hfl1 : fl.1 = {v_u, w} := by
          rcases hA with ⟨_, h⟩ | ⟨hc, _⟩; exact h.trans hs1_eq; omega
        have hfl3 : fl.2.2 = insert v_u f := by
          rcases hB with ⟨hc, _⟩ | ⟨_, h⟩; omega; exact h.trans hs3_eq
        obtain ⟨f', w', x', hf', hw', hx', hfl_eq⟩ := (hFlagUnpack fl).mp hfl
        rcases Prod.ext_iff.mp hfl_eq with ⟨he1, h23⟩
        rcases Prod.ext_iff.mp h23 with ⟨he2, he3⟩
        have hw'_eq : w' = w := by
          have hw'_notC : w' ∉ C'₂ := ((hVintIff w').mp (Finset.mem_inter.mp hw').2).1
          have hw'_ne_vu : w' ≠ v_u := fun h => hw'_notC (h ▸ hvu_C2)
          have hpair : ({v_u, w'} : Finset (Fin K'.n)) = {v_u, w} := he1.symm.trans hfl1
          have hm : w' ∈ ({v_u, w} : Finset (Fin K'.n)) := hpair ▸ by simp
          simp [hw'_ne_vu] at hm
          exact hm
        subst hw'_eq
        have hf'_eq : f' = f := by
          have hins : insert v_u f' = insert v_u f := he3.symm.trans hfl3
          have h1 : (insert v_u f').erase v_u = f' := Finset.erase_insert (hDbProps f' hf').2.1
          have h2 : (insert v_u f).erase v_u = f := Finset.erase_insert (hDbProps f hf).2.1
          rw [← h1, ← h2, hins]
        subst hf'_eq
        refine ⟨x', hx', ?_⟩
        rcases fl with ⟨s₁, s₂, s₃⟩
        dsimp only at he1 he2 he3
        rw [he1, he2, he3]

    have hEdge34Iff : ∀ j_b j_c : Fin N,
        ({j_b, j_c} ∈ surf2Edges N L_lid ∧ (simpOf j_b).card = 3 ∧ (simpOf j_c).card = 4) ↔
          ∃ e ∈ E_D \ E_α, ∃ f ∈ D_b,
            e ⊆ f ∧ simpOf j_b = insert v_u e ∧ simpOf j_c = insert v_u f := by
      intro j_b j_c
      constructor
      · rintro ⟨he_lid, hcb, hcc⟩
        rcases (Finset.mem_filter.mp he_lid).2.2 with ⟨τ, hτ, hsub⟩
        obtain ⟨j₁, j₂, j₃, f, w, x, hf, hw, hx, hj1, hj2, hj3, rfl⟩ := (hLidMemIff τ).mp hτ
        obtain ⟨j₁', j₂', j₃', hj1', hc1', hj2', hc2', hj3', hc3', _⟩ := hBuildTri f w x hf hw hx
        have hjb_eq : j_b = j₂ := by
          have hm : j_b ∈ ({j₁, j₂, j₃} : Finset (Fin N)) := hsub (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exfalso; rw [hj1, ← hj1'] at hcb; omega
          · rfl
          · exfalso; rw [hj3, ← hj3'] at hcb; omega
        have hjc_eq : j_c = j₃ := by
          have hm : j_c ∈ ({j₁, j₂, j₃} : Finset (Fin N)) := hsub (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exfalso; rw [hj1, ← hj1'] at hcc; omega
          · exfalso; rw [hj2, ← hj2'] at hcc; omega
          · rfl
        let e : Finset (Fin K'.n) := {w, x}
        have hw_f : w ∈ f := (Finset.mem_inter.mp hw).1
        have hw_Vint : w ∈ V_int := (Finset.mem_inter.mp hw).2
        have hx_f : x ∈ f := (Finset.mem_sdiff.mp hx).1
        have hx_ne_w : x ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx).2
        have hef : e ⊆ f := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzx
          · exact hw_f
          · exact (Finset.mem_singleton.mp hzx) ▸ hx_f
        have he_ED : e ∈ E_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, Finset.card_pair hx_ne_w.symm, f, hf, hef⟩
        have he_not_α : e ∉ E_α := by
          intro hα
          exact (Finset.mem_sdiff.mp hw_Vint).2 (((hSubBuIff e he_ED).mpr hα) (by simp [e]))
        exact ⟨e, Finset.mem_sdiff.mpr ⟨he_ED, he_not_α⟩, f, hf, hef, hjb_eq ▸ hj2, hjc_eq ▸ hj3⟩
      · rintro ⟨e, he_diff, f, hf, hef, hjb_s, hjc_s⟩
        have he_ED : e ∈ E_D := (Finset.mem_sdiff.mp he_diff).1
        have he_not_α : e ∉ E_α := (Finset.mem_sdiff.mp he_diff).2
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_ED).2.1
        have he_not_Bu : ¬ (e ⊆ B_u) := fun hsub => he_not_α ((hSubBuIff e he_ED).mp hsub)
        obtain ⟨w, hw_e, hw_not_Bu⟩ := Finset.not_subset.mp he_not_Bu
        have hw_Vint : w ∈ V_int := Finset.mem_sdiff.mpr ⟨hDb_sub_VD f hf (hef hw_e), hw_not_Bu⟩
        have hc_ew : (e \ {w}).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hw_e)
          simp only [Finset.card_singleton] at this; omega
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc_ew
        have hx_mem : x ∈ e \ {w} := hx_eq ▸ Finset.mem_singleton_self x
        have hx_e : x ∈ e := (Finset.mem_sdiff.mp hx_mem).1
        have hx_ne_w : x ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx_mem).2
        have he_eq : e = {w, x} := by
          refine (Finset.eq_of_subset_of_card_le ?_ (by rw [he_card, Finset.card_pair hx_ne_w.symm])).symm
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzx
          · exact hw_e
          · exact (Finset.mem_singleton.mp hzx) ▸ hx_e
        obtain ⟨j₁, j₂, j₃, _, _, hj2, hc2, hj3, hc3, hmem⟩ :=
          hBuildTri f w x hf (Finset.mem_inter.mpr ⟨hef hw_e, hw_Vint⟩)
            (Finset.mem_sdiff.mpr ⟨hef hx_e, Finset.notMem_singleton.mpr hx_ne_w⟩)
        have hjb_eq : j_b = j₂ := hSimpOfInj (hjb_s.trans (he_eq ▸ hj2.symm))
        have hjc_eq : j_c = j₃ := hSimpOfInj (hjc_s.trans hj3.symm)
        subst hjb_eq; subst hjc_eq
        have hj23 : j_b ≠ j_c := fun h => by subst h; omega
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hj23,
          {j₁, j_b, j_c}, hmem, ?_⟩, hc2, hc3⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzc
        · simp
        · rw [Finset.mem_singleton.mp hzc]; simp

    have hMult34 : ∀ (j_b j_c : Fin N) (e f : Finset (Fin K'.n)),
        e ∈ E_D \ E_α → f ∈ D_b → e ⊆ f →
        simpOf j_b = insert v_u e → simpOf j_c = insert v_u f →
        (L_lid.filter (fun τ => decide ({j_b, j_c} ⊆ τ))).length = (e ∩ V_int).card := by
      intro j_b j_c e f he_diff hf hef hjb_s hjc_s
      obtain ⟨_, hcb, hcc⟩ := (hEdge34Iff j_b j_c).mpr ⟨e, he_diff, f, hf, hef, hjb_s, hjc_s⟩
      rw [hLidFilterEqCard j_b j_c (by omega)]
      symm
      refine Finset.card_bij (fun w _ => ({v_u, w}, insert v_u e, insert v_u f)) ?_ ?_ ?_
      · intro w hw_eV
        have hw_e : w ∈ e := (Finset.mem_inter.mp hw_eV).1
        have hw_Vint : w ∈ V_int := (Finset.mem_inter.mp hw_eV).2
        have he_ED : e ∈ E_D := (Finset.mem_sdiff.mp he_diff).1
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_ED).2.1
        have hc_ew : (e \ {w}).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hw_e)
          simp only [Finset.card_singleton] at this; omega
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc_ew
        have hx_mem : x ∈ e \ {w} := hx_eq ▸ Finset.mem_singleton_self x
        have hx_e : x ∈ e := (Finset.mem_sdiff.mp hx_mem).1
        have hx_ne_w : x ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx_mem).2
        have he_eq : e = {w, x} := by
          refine (Finset.eq_of_subset_of_card_le ?_ (by rw [he_card, Finset.card_pair hx_ne_w.symm])).symm
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzx
          · exact hw_e
          · exact (Finset.mem_singleton.mp hzx) ▸ hx_e
        have hfl : ({v_u, w}, insert v_u e, insert v_u f) ∈ Flags := by
          rw [he_eq]
          exact (hFlagUnpack _).mpr ⟨f, w, x, hf, Finset.mem_inter.mpr ⟨hef hw_e, hw_Vint⟩,
            Finset.mem_sdiff.mpr ⟨hef hx_e, Finset.notMem_singleton.mpr hx_ne_w⟩, rfl⟩
        exact Finset.mem_filter.mpr ⟨hfl, Or.inr ⟨hcb, hjb_s.symm⟩, Or.inr ⟨hcc, hjc_s.symm⟩⟩
      · intro w₁ hw₁ w₂ _ hEq
        have hpair : ({v_u, w₁} : Finset (Fin K'.n)) = {v_u, w₂} := (Prod.ext_iff.mp hEq).1
        have hw1_ne_vu : w₁ ≠ v_u := fun h => hvu_not_Vint (h ▸ (Finset.mem_inter.mp hw₁).2)
        have hm : w₁ ∈ ({v_u, w₂} : Finset (Fin K'.n)) := hpair ▸ by simp
        simp [hw1_ne_vu] at hm
        exact hm
      · intro fl hfl_filt
        rcases Finset.mem_filter.mp hfl_filt with ⟨hfl, hA, hB⟩
        have hfl2 : fl.2.1 = insert v_u e := by
          rcases hA with ⟨hc, _⟩ | ⟨_, h⟩; omega; exact h.trans hjb_s
        have hfl3 : fl.2.2 = insert v_u f := by
          rcases hB with ⟨hc, _⟩ | ⟨_, h⟩; omega; exact h.trans hjc_s
        obtain ⟨f', w, x, hf', hw, _, hfl_eq⟩ := (hFlagUnpack fl).mp hfl
        rcases Prod.ext_iff.mp hfl_eq with ⟨he1, h23⟩
        rcases Prod.ext_iff.mp h23 with ⟨he2, he3⟩
        have hw_Vint : w ∈ V_int := (Finset.mem_inter.mp hw).2
        have hw_ne_vu : w ≠ v_u := fun h => hvu_not_Vint (h ▸ hw_Vint)
        have hw_ins_e : w ∈ insert v_u e := by
          rw [← hfl2, he2]; simp
        have hw_e : w ∈ e := by
          rcases Finset.mem_insert.mp hw_ins_e with rfl | hwe
          · exact False.elim (hw_ne_vu rfl)
          · exact hwe
        refine ⟨w, Finset.mem_inter.mpr ⟨hw_e, hw_Vint⟩, ?_⟩
        rcases fl with ⟨s₁, s₂, s₃⟩
        dsimp only at he1 hfl2 hfl3
        rw [he1, hfl2, hfl3]

    have hEdgeMult12 : ∀ e_lid ∈ surf2Edges N L_lid,
        (L_lid.filter (fun τ => decide (e_lid ⊆ τ))).length = 1 ∨
        (L_lid.filter (fun τ => decide (e_lid ⊆ τ))).length = 2 := by
      intro e_lid he_lid
      obtain ⟨j_a, j_b, rfl, _, hcases⟩ := hEdgeGrade e_lid he_lid
      rcases hcases with ⟨hc2, hc3 | hc4⟩ | ⟨hc3, hc4⟩
      · rw [hMult23 j_a j_b he_lid hc2 hc3]
        have hs2_sd : simpOf j_b ∈ cut2cSdFinset K' := hSimpOfMem j_b
        exact hFaceMult12 (simpOf j_b) hc3 (Finset.mem_filter.mp hs2_sd).2.2
      · exact Or.inr (hMult24 {j_a, j_b} he_lid ⟨⟨j_a, by simp, hc2⟩, ⟨j_b, by simp, hc4⟩⟩)
      · obtain ⟨e, he_diff, f, hf, hef, hjb_s, hjc_s⟩ := (hEdge34Iff j_a j_b).mp ⟨he_lid, hc3, hc4⟩
        rw [hMult34 j_a j_b e f he_diff hf hef hjb_s hjc_s]
        have he_ED : e ∈ E_D := (Finset.mem_sdiff.mp he_diff).1
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_ED).2.1
        have he_sub_VD : e ⊆ V_D := hED_sub_VD e he_ED
        have he_not_Bu : ¬ (e ⊆ B_u) :=
          fun hsub => (Finset.mem_sdiff.mp he_diff).2 ((hSubBuIff e he_ED).mp hsub)
        obtain ⟨w, hw_e, hw_not_Bu⟩ := Finset.not_subset.mp he_not_Bu
        have hw_eV : w ∈ e ∩ V_int :=
          Finset.mem_inter.mpr ⟨hw_e, Finset.mem_sdiff.mpr ⟨he_sub_VD hw_e, hw_not_Bu⟩⟩
        have hpos : 1 ≤ (e ∩ V_int).card := Finset.card_pos.mpr ⟨w, hw_eV⟩
        have hle : (e ∩ V_int).card ≤ 2 :=
          he_card ▸ Finset.card_le_card Finset.inter_subset_left
        omega

    have hBdry23Iff : ∀ j_a j_b : Fin N,
        ({j_a, j_b} ∈ surf2Edges N L_lid ∧ (simpOf j_a).card = 2 ∧ (simpOf j_b).card = 3) →
        ((L_lid.filter (fun τ => decide ({j_a, j_b} ⊆ τ))).length = 1 ↔
          ∃ e ∈ E_bdryK, ∃ w ∈ e ∩ V_int,
            simpOf j_a = {v_u, w} ∧ simpOf j_b = insert v_u e) := by
      rintro j_a j_b ⟨he_lid, hc2, hc3⟩
      rw [hMult23 j_a j_b he_lid hc2 hc3]
      rcases (Finset.mem_filter.mp he_lid).2.2 with ⟨τ, hτ, hsub⟩
      obtain ⟨j₁, j₂, j₃, f, w₀, x₀, hf, hw₀, hx₀, hj1, hj2, hj3, rfl⟩ := (hLidMemIff τ).mp hτ
      obtain ⟨j₁', j₂', j₃', hj1', hc1', hj2', hc2', hj3', hc3', _⟩ := hBuildTri f w₀ x₀ hf hw₀ hx₀
      have hja_eq : j_a = j₁ := by
        have hm : j_a ∈ ({j₁, j₂, j₃} : Finset (Fin N)) := hsub (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl; rfl
        · exfalso; rw [hj2, ← hj2'] at hc2; omega
        · exfalso; rw [hj3, ← hj3'] at hc2; omega
      have hjb_eq : j_b = j₂ := by
        have hm : j_b ∈ ({j₁, j₂, j₃} : Finset (Fin N)) := hsub (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exfalso; rw [hj1, ← hj1'] at hc3; omega
        · rfl
        · exfalso; rw [hj3, ← hj3'] at hc3; omega
      let e₀ : Finset (Fin K'.n) := {w₀, x₀}
      have hw₀_Vint : w₀ ∈ V_int := (Finset.mem_inter.mp hw₀).2
      have hx₀_ne_w₀ : x₀ ≠ w₀ := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx₀).2
      have he₀_ED : e₀ ∈ E_D := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hx₀_ne_w₀.symm, f, hf, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzx
        · exact (Finset.mem_inter.mp hw₀).1
        · exact (Finset.mem_singleton.mp hzx) ▸ (Finset.mem_sdiff.mp hx₀).1
      have he₀_not_Bu : ¬ (e₀ ⊆ B_u) :=
        fun hsub' => (Finset.mem_sdiff.mp hw₀_Vint).2 (hsub' (by simp [e₀]))
      constructor
      · intro hlen1
        have hbdry : K'.isBdryFace (insert v_u e₀) := by
          have hjb_ins : simpOf j_b = insert v_u e₀ := hjb_eq ▸ hj2
          rw [← hjb_ins]
          exact ⟨hc3, hlen1⟩
        have he₀_bdryK : e₀ ∈ E_bdryK := by
          dsimp only [E_bdryK]
          classical
          exact Finset.mem_filter.mpr ⟨he₀_ED, he₀_not_Bu, hbdry⟩
        exact ⟨e₀, he₀_bdryK, w₀, Finset.mem_inter.mpr ⟨by simp [e₀], hw₀_Vint⟩,
          hja_eq ▸ hj1, hjb_eq ▸ hj2⟩
      · rintro ⟨e, he_bdryK, w, hw_eV, _, hjb_ins⟩
        have hbdry : K'.isBdryFace (insert v_u e) := by
          dsimp only [E_bdryK] at he_bdryK
          classical
          exact (Finset.mem_filter.mp he_bdryK).2.2
        rw [hjb_ins]
        exact hbdry.2

    have hBdryEdgesIff : ∀ e_lid : Finset (Fin N),
        e_lid ∈ surf2BdryEdges N L_lid ↔
          (∃ (j₁ j₂ : Fin N) (e : Finset (Fin K'.n)) (w : Fin K'.n),
            e ∈ E_bdryK ∧ w ∈ e ∩ V_int ∧
            simpOf j₁ = {v_u, w} ∧ simpOf j₂ = insert v_u e ∧ e_lid = {j₁, j₂}) ∨
          (∃ (j₂ j₃ : Fin N) (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (y w : Fin K'.n),
            t ∈ K'.tets ∧ y ∈ B_u ∧ w ∈ V_int ∧
            ({v_u, y, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t ∧
            simpOf j₂ = {v_u, y, w} ∧ simpOf j₃ = zhTetFinset t ∧ e_lid = {j₂, j₃}) := by
      intro e_lid
      constructor
      · intro he_bdry
        rcases Finset.mem_filter.mp he_bdry with ⟨he_lid, hlen1⟩
        obtain ⟨j_a, j_b, rfl, _, hcases⟩ := hEdgeGrade e_lid he_lid
        rcases hcases with ⟨hc2, hc3 | hc4⟩ | ⟨hc3, hc4⟩
        · obtain ⟨e, he_bdryK, w, hw_eV, hja_s, hjb_s⟩ :=
            ((hBdry23Iff j_a j_b ⟨he_lid, hc2, hc3⟩).mp hlen1)
          exact Or.inl ⟨j_a, j_b, e, w, he_bdryK, hw_eV, hja_s, hjb_s, rfl⟩
        · exfalso
          have h2 := hMult24 {j_a, j_b} he_lid ⟨⟨j_a, by simp, hc2⟩, ⟨j_b, by simp, hc4⟩⟩
          omega
        · obtain ⟨e, he_diff, f, hf, hef, hjb_s, hjc_s⟩ := (hEdge34Iff j_a j_b).mp ⟨he_lid, hc3, hc4⟩
          have hc_eV : (e ∩ V_int).card = 1 := by
            rw [← hMult34 j_a j_b e f he_diff hf hef hjb_s hjc_s]
            exact hlen1
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc_eV
          have hw_eV : w ∈ e ∩ V_int := hw_eq ▸ Finset.mem_singleton_self w
          have hw_e : w ∈ e := (Finset.mem_inter.mp hw_eV).1
          have hw_Vint : w ∈ V_int := (Finset.mem_inter.mp hw_eV).2
          have he_ED : e ∈ E_D := (Finset.mem_sdiff.mp he_diff).1
          have he_card : e.card = 2 := (Finset.mem_filter.mp he_ED).2.1
          have hc_ew : (e \ {w}).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hw_e)
            simp only [Finset.card_singleton] at this; omega
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hc_ew
          have hy_mem : y ∈ e \ {w} := hy_eq ▸ Finset.mem_singleton_self y
          have hy_e : y ∈ e := (Finset.mem_sdiff.mp hy_mem).1
          have hy_ne_w : y ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hy_mem).2
          have hy_VD : y ∈ V_D := hED_sub_VD e he_ED hy_e
          have hy_Bu : y ∈ B_u := by
            by_contra hy_not_Bu
            have hy_eV : y ∈ e ∩ V_int :=
              Finset.mem_inter.mpr ⟨hy_e, Finset.mem_sdiff.mpr ⟨hy_VD, hy_not_Bu⟩⟩
            rw [hw_eq, Finset.mem_singleton] at hy_eV
            exact hy_ne_w hy_eV
          have he_eq : e = {y, w} := by
            refine (Finset.eq_of_subset_of_card_le ?_ (by rw [he_card, Finset.card_pair hy_ne_w])).symm
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzw
            · exact hy_e
            · exact (Finset.mem_singleton.mp hzw) ▸ hw_e
          have hf_in_hemi : f ∈ cut2clHemiTris K' h' c₁ vMap u b := hf
          dsimp only [cut2clHemiTris] at hf_in_hemi
          rcases List.mem_map.mp hf_in_hemi with ⟨t, ht_filt, hf_eq⟩
          have ht_mem : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
          have hvu_t : v_u ∈ zhTetFinset t := by
            have hd := (List.mem_filter.mp ht_filt).2
            classical
            exact (of_decide_eq_true hd).1
          have hins_f : insert v_u f = zhTetFinset t := by
            rw [← hf_eq]
            ext z
            simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro (rfl | ⟨hz, _⟩); exact hvu_t; exact hz
            · intro hz; by_cases h : z = v_u; exact Or.inl h; exact Or.inr ⟨hz, h⟩
          refine Or.inr ⟨j_a, j_b, t, y, w, ht_mem, hy_Bu, hw_Vint, ?_,
            hjb_s.trans (by rw [he_eq]), hjc_s.trans hins_f, rfl⟩
          rw [← hins_f, ← he_eq]
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hze
          · simp
          · exact Finset.mem_insert_of_mem (hef hze)
      · rintro (⟨j₁, j₂, e, w, he_bdryK, hw_eV, hj1_s, hj2_s, rfl⟩ |
                ⟨j₂, j₃, t, y, w, ht_mem, hy_Bu, hw_Vint, hsub_t, hj2_s, hj3_s, rfl⟩)
        · have he_filt := by
            dsimp only [E_bdryK] at he_bdryK
            classical
            exact Finset.mem_filter.mp he_bdryK
          have he_ED : e ∈ E_D := he_filt.1
          have he_not_Bu : ¬ (e ⊆ B_u) := he_filt.2.1
          have he_card : e.card = 2 := (Finset.mem_filter.mp he_ED).2.1
          rcases (Finset.mem_filter.mp he_ED).2.2 with ⟨f, hf, hef⟩
          have hw_e : w ∈ e := (Finset.mem_inter.mp hw_eV).1
          have hw_Vint : w ∈ V_int := (Finset.mem_inter.mp hw_eV).2
          have hc_ew : (e \ {w}).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hw_e)
            simp only [Finset.card_singleton] at this; omega
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc_ew
          have hx_mem : x ∈ e \ {w} := hx_eq ▸ Finset.mem_singleton_self x
          have hx_e : x ∈ e := (Finset.mem_sdiff.mp hx_mem).1
          have hx_ne_w : x ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx_mem).2
          have he_eq : e = {w, x} := by
            refine (Finset.eq_of_subset_of_card_le ?_ (by rw [he_card, Finset.card_pair hx_ne_w.symm])).symm
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzx
            · exact hw_e
            · exact (Finset.mem_singleton.mp hzx) ▸ hx_e
          obtain ⟨ja, jb, jc, hja_s, hca, hjb_s, hcb, _, _, hmem⟩ :=
            hBuildTri f w x hf (Finset.mem_inter.mpr ⟨hef hw_e, hw_Vint⟩)
              (Finset.mem_sdiff.mpr ⟨hef hx_e, Finset.notMem_singleton.mpr hx_ne_w⟩)
          have hj1_eq : j₁ = ja := hSimpOfInj (hj1_s.trans hja_s.symm)
          have hj2_eq : j₂ = jb := hSimpOfInj (hj2_s.trans (he_eq ▸ hjb_s.symm))
          subst hj1_eq; subst hj2_eq
          have hne : j₁ ≠ j₂ := fun h => by subst h; omega
          have he_lid : {j₁, j₂} ∈ surf2Edges N L_lid := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne, {j₁, j₂, jc}, hmem, ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzb
            · simp
            · rw [Finset.mem_singleton.mp hzb]; simp
          refine Finset.mem_filter.mpr ⟨he_lid, ?_⟩
          exact (hBdry23Iff j₁ j₂ ⟨he_lid, hca, hcb⟩).mpr ⟨e, he_bdryK, w, hw_eV, hj1_s, hj2_s⟩
        · rcases (hVintIff w).mp hw_Vint with ⟨hw_notC, hw_side, _⟩
          have hvu_t : v_u ∈ zhTetFinset t := hsub_t (by simp)
          have hw_tC : w ∈ zhTetFinset t \ C'₂ := Finset.mem_sdiff.mpr ⟨hsub_t (by simp), hw_notC⟩
          let f : Finset (Fin K'.n) := zhTetFinset t \ {v_u}
          have hf_Db : f ∈ D_b := ((hTetInDb t ht_mem).mp ⟨hvu_t, w, hw_tC, hw_side⟩).2
          have hins_f : insert v_u f = zhTetFinset t := by
            ext z
            simp only [f, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro (rfl | ⟨hz, _⟩); exact hvu_t; exact hz
            · intro hz; by_cases h : z = v_u; exact Or.inl h; exact Or.inr ⟨hz, h⟩
          have hy_ne_vu : y ≠ v_u := fun h => hvu_not_Bu (h ▸ hy_Bu)
          have hw_ne_vu : w ≠ v_u := fun h => hw_notC (h ▸ hvu_C2)
          have hy_ne_w : y ≠ w := fun h => hw_notC (h ▸ hBu_sub_C2 hy_Bu)
          have hy_f : y ∈ f :=
            Finset.mem_sdiff.mpr ⟨hsub_t (by simp), Finset.notMem_singleton.mpr hy_ne_vu⟩
          have hw_f : w ∈ f :=
            Finset.mem_sdiff.mpr ⟨hsub_t (by simp), Finset.notMem_singleton.mpr hw_ne_vu⟩
          let e : Finset (Fin K'.n) := {y, w}
          have hef : e ⊆ f := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzw
            · exact hy_f
            · exact (Finset.mem_singleton.mp hzw) ▸ hw_f
          have he_ED : e ∈ E_D :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ e, Finset.card_pair hy_ne_w, f, hf_Db, hef⟩
          have he_not_α : e ∉ E_α := by
            intro hα
            exact (Finset.mem_sdiff.mp hw_Vint).2 (((hSubBuIff e he_ED).mpr hα) (by simp [e]))
          have he_diff : e ∈ E_D \ E_α := Finset.mem_sdiff.mpr ⟨he_ED, he_not_α⟩
          have hj3_ins : simpOf j₃ = insert v_u f := hj3_s.trans hins_f.symm
          obtain ⟨he_lid, _, _⟩ := (hEdge34Iff j₂ j₃).mpr ⟨e, he_diff, f, hf_Db, hef, hj2_s, hj3_ins⟩
          refine Finset.mem_filter.mpr ⟨he_lid, ?_⟩
          rw [hMult34 j₂ j₃ e f he_diff hf_Db hef hj2_s hj3_ins]
          have heV_eq : e ∩ V_int = {w} := by
            ext z
            simp only [e, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hzV⟩
              · exact False.elim ((Finset.mem_sdiff.mp hzV).2 hy_Bu)
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, hw_Vint⟩
          rw [heV_eq, Finset.card_singleton]

    refine ⟨hLidNe, hLidNodup, hLidTriCard, hSimpOfInj, hSimpOfSurj, hLidMemIff,
      hVertsGrade, hCard2Iff, hCard3Iff, hCard4Iff, hEdgeMult12, hEdgeGrade,
      ?_, hMult24, hEdge34Iff, ?_⟩
    · exact hBdry23Iff
    · exact hBdryEdgesIff
  have hRim :
      let N := cut2cSdCard K'
      let L_lid := cut2cLidTris K' h' c₁ vMap u b
      ∃ cyc_lid : List (Fin N),
        IsBdryCycleWalk2 N L_lid cyc_lid ∧
        (surf2BdryEdges N L_lid).Nonempty ∧
        (∀ q₁ : Fin N, (∃ e ∈ surf2BdryEdges N L_lid, q₁ ∈ e) →
          ∀ q₂ : Fin N, (∃ e ∈ surf2BdryEdges N L_lid, q₂ ∈ e) →
            Relation.ReflTransGen (fun a c => ∃ e ∈ surf2BdryEdges N L_lid, a ∈ e ∧ c ∈ e) q₁ q₂) ∧
        (u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
          (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
            (List.finRange us.length).flatMap (fun i =>
              let v := us[i.val]'i.isLt
              (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).dropLast)) ∧
        (∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length, ∀ bChain : List (Fin K'.n),
          (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
          IsCut2CBdryArcChain K' h' c₁ vMap u (us[0]'h0) (us[us.length - 1]'hL) b bChain →
          (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
            (cut2cBdryEdgeRimSimps (vMap u) (vMap (us[0]'h0))
              (tChainBdry (us[0]'h0)) (wChainBdry (us[0]'h0))).dropLast ++
            ((List.finRange (us.length - 2)).flatMap (fun i =>
              let v := us[i.val + 1]'(by omega)
              (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).dropLast)) ++
            (cut2cBdryEdgeRimSimps (vMap u) (vMap (us[us.length - 1]'hL))
              (tChainBdry (us[us.length - 1]'hL)) (wChainBdry (us[us.length - 1]'hL))).reverse ++
            cut2cBdryArcRimSimps (vMap u) bChain) := by
    let N := cut2cSdCard K'
    let L_lid := cut2cLidTris K' h' c₁ vMap u b
    let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
    let B_u : Finset (Fin K'.n) := (us.map vMap).toFinset
    let D_b : List (Finset (Fin K'.n)) := cut2clHemiTris K' h' c₁ vMap u b
    let V_D : Finset (Fin K'.n) := surf2Verts K'.n D_b
    let V_int : Finset (Fin K'.n) := V_D \ B_u
    let E_D : Finset (Finset (Fin K'.n)) := surf2Edges K'.n D_b
    let E_bdryK : Finset (Finset (Fin K'.n)) := by
      classical exact E_D.filter (fun e => ¬ (e ⊆ B_u) ∧ K'.isBdryFace (insert (vMap u) e))
    have hEbk_mem : ∀ e : Finset (Fin K'.n),
        e ∈ E_bdryK ↔ e ∈ E_D ∧ ¬ (e ⊆ B_u) ∧ K'.isBdryFace (insert (vMap u) e) :=
      fun _ => by classical exact Finset.mem_filter
    rcases hCore with ⟨hGeom, hFC1, hvMap_inj, _, _, _, hTet_not_C2, _, _, hSurf_two_tets, _⟩
    have hTri2_distinct := hGeom.1.2.2.2.1
    rcases hHemi with ⟨_, _, hDb_mem, hTet_iff, hVD_inter_C2, hBu_sub_VD, _,
      hVint_iff, _, hIntCase, _, _, _, _, _, _, _, _⟩
    rcases hBase with ⟨_, _, _, hSimp_inj, _, _, _, _, _, _, _, _, _, _, _, hBdry_lid_iff⟩
    have hvu_mem_C2 : (vMap u) ∈ C'₂ := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
    have hvu_not_VD : (vMap u) ∉ V_D := by
      intro hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨f, hf, hvf⟩
      exact (hDb_mem f hf).2.1 hvf
    have hBu_sub_C2 : B_u ⊆ C'₂ := by
      change (us.map vMap).toFinset ⊆ Finset.univ.image vMap
      rw [← hVD_inter_C2]
      exact Finset.inter_subset_right
    have hf_sub_VD : ∀ f ∈ D_b, f ⊆ V_D := by
      intro f hf z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, f, hf, hz⟩
    have he_sub_VD : ∀ e ∈ E_D, e ⊆ V_D := by
      intro e he z hz
      rcases (Finset.mem_filter.mp he).2.2 with ⟨f, hf, hef⟩
      exact hf_sub_VD f hf (hef hz)
    have hvu_not_e : ∀ e ∈ E_D, (vMap u) ∉ e := fun e he hve => hvu_not_VD (he_sub_VD e he hve)
    let jOf : ∀ s : Finset (Fin K'.n), s ∈ cut2cSdFinset K' → Fin N :=
      fun s hs => cut2cSdEquiv K' ⟨s, hs⟩
    have hjOf_simp : ∀ (s : Finset (Fin K'.n)) (hs : s ∈ cut2cSdFinset K'),
        cut2cldSimpOf K' (jOf s hs) = s := by
      intro s hs
      show ((cut2cSdEquiv K').symm (cut2cSdEquiv K' ⟨s, hs⟩)).1 = s
      simp
    have hPairFlat_len : ∀ {α β : Type} (l : List β) (f g : β → α),
        (l.flatMap (fun r => [f r, g r])).length = 2 * l.length := by
      intro α β l f g
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
        omega
    have hPairFlat_get : ∀ {α β : Type} (l : List β) (f g : β → α) (i : ℕ) (hi : i < l.length),
        (l.flatMap (fun r => [f r, g r]))[2 * i]'(by rw [hPairFlat_len]; omega) = f (l[i]'hi) ∧
        (l.flatMap (fun r => [f r, g r]))[2 * i + 1]'(by rw [hPairFlat_len]; omega) = g (l[i]'hi) := by
      intro α β l f g
      induction l with
      | nil => intro i hi; exact absurd hi (Nat.not_lt_zero i)
      | cons hd tl ih =>
        intro i hi
        cases i with
        | zero =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append]
          exact ⟨rfl, rfl⟩
        | succ i' =>
          have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
          obtain ⟨h1, h2⟩ := ih i' hi'
          simp only [List.flatMap_cons, List.cons_append, List.nil_append]
          have he1 : 2 * (i' + 1) = (2 * i') + 1 + 1 := by omega
          have he2 : 2 * (i' + 1) + 1 = (2 * i' + 1) + 1 + 1 := by omega
          constructor
          · simp only [he1, List.getElem_cons_succ]; exact h1
          · simp only [he2, List.getElem_cons_succ]; exact h2
    have hPairFlat_nodup : ∀ {α β : Type} (l : List β) (f g : β → α),
        l.Nodup →
        (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) →
        (∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b) →
        (∀ a ∈ l, ∀ b ∈ l, f a ≠ g b) →
        (l.flatMap (fun r => [f r, g r])).Nodup := by
      intro α β l f g hl_nd hf_inj hg_inj hfg_ne
      rw [List.nodup_flatMap]
      refine ⟨fun r hr => by simp [hfg_ne r hr r hr], ?_⟩
      dsimp only [List.Nodup] at hl_nd
      rw [List.pairwise_iff_getElem] at hl_nd ⊢
      intro i j hi hj hij
      have hne : l[i] ≠ l[j] := hl_nd i j hi hj hij
      have hli : l[i] ∈ l := List.getElem_mem hi
      have hlj : l[j] ∈ l := List.getElem_mem hj
      intro x hx1 hx2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hne (hf_inj _ hli _ hlj h)
      · exact hfg_ne _ hli _ hlj h
      · exact hfg_ne _ hlj _ hli h.symm
      · exact hne (hg_inj _ hli _ hlj h)
    let AdjList : {α : Type} → (α → α → Prop) → List α → Prop :=
      fun R L => ∀ p : ℕ, ∀ hp : p + 1 < L.length, R (L[p]'(Nat.lt_of_succ_lt hp)) (L[p + 1]'hp)
    have hAdj_append : ∀ {α : Type} {R : α → α → Prop} {A B : List α}
        (hA_ne : 0 < A.length) (hB_ne : 0 < B.length),
        AdjList R A → AdjList R B →
        R (A[A.length - 1]'(Nat.sub_lt hA_ne Nat.one_pos)) (B[0]'hB_ne) →
        AdjList R (A ++ B) := by
      intro α R A B hA_ne hB_ne hA hB hSeam p hp
      rw [List.length_append] at hp
      by_cases hp1 : p + 1 < A.length
      · rw [List.getElem_append_left (Nat.lt_of_succ_lt hp1), List.getElem_append_left hp1]
        exact hA p hp1
      · by_cases hp0 : p < A.length
        · have hp_eq : p = A.length - 1 := by omega
          have hsub0 : A.length - 1 + 1 - A.length = 0 := by omega
          rw [List.getElem_append_left hp0, List.getElem_append_right (by omega)]
          simp only [hp_eq, hsub0]
          exact hSeam
        · have hq : p - A.length + 1 < B.length := by omega
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hidx : p + 1 - A.length = p - A.length + 1 := by omega
          simp only [hidx]
          exact hB (p - A.length) hq
    have hAdj_dropLast : ∀ {α : Type} {R : α → α → Prop} {L : List α},
        AdjList R L → AdjList R L.dropLast := by
      intro α R L hL p hp
      rw [List.length_dropLast] at hp
      have hp' : p + 1 < L.length := by omega
      rw [List.getElem_dropLast, List.getElem_dropLast]
      exact hL p hp'
    have hAdj_reverse : ∀ {α : Type} {R : α → α → Prop} {L : List α},
        (∀ x y, R x y → R y x) → AdjList R L → AdjList R L.reverse := by
      intro α R L hsymm hL p hp
      rw [List.length_reverse] at hp
      rw [List.getElem_reverse, List.getElem_reverse]
      have hq : L.length - 1 - (p + 1) + 1 < L.length := by omega
      have hidx : L.length - 1 - p = L.length - 1 - (p + 1) + 1 := by omega
      simp only [hidx]
      exact hsymm _ _ (hL (L.length - 1 - (p + 1)) hq)
    have hAdj_flatMap : ∀ {α β : Type} {R : α → α → Prop} (l : List β) (F : β → List α)
        (hBlocks : ∀ x ∈ l, 0 < (F x).length ∧ AdjList R (F x)),
        (∀ i : ℕ, ∀ hi : i + 1 < l.length,
          ∀ hA : 0 < (F (l[i]'(Nat.lt_of_succ_lt hi))).length,
          ∀ hB : 0 < (F (l[i + 1]'hi)).length,
          R ((F (l[i]'(Nat.lt_of_succ_lt hi)))[(F (l[i]'(Nat.lt_of_succ_lt hi))).length - 1]'(Nat.sub_lt hA Nat.one_pos))
            ((F (l[i + 1]'hi))[0]'hB)) →
        AdjList R (l.flatMap F) ∧
        (∀ hl : 0 < l.length, ∃ hpos : 0 < (l.flatMap F).length,
          (l.flatMap F)[0]'hpos =
            (F (l[0]'hl))[0]'((hBlocks (l[0]'hl) (List.getElem_mem hl)).1) ∧
          (l.flatMap F)[(l.flatMap F).length - 1]'(Nat.sub_lt hpos Nat.one_pos) =
            (F (l[l.length - 1]'(Nat.sub_lt hl Nat.one_pos)))[(F (l[l.length - 1]'(Nat.sub_lt hl Nat.one_pos))).length - 1]'(
              Nat.sub_lt ((hBlocks _ (List.getElem_mem (Nat.sub_lt hl Nat.one_pos))).1) Nat.one_pos)) := by
      intro α β R l F hBlocks hSeams
      induction l with
      | nil =>
        exact ⟨fun p hp => absurd hp (by simp), fun hl => absurd hl (Nat.lt_irrefl 0)⟩
      | cons hd tl ih =>
        obtain ⟨hhd_pos, hhd_adj⟩ := hBlocks hd (by simp)
        cases tl with
        | nil =>
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton,
            Nat.sub_self]
          exact ⟨hhd_adj, fun _ => ⟨hhd_pos, rfl, rfl⟩⟩
        | cons hd2 tl2 =>
          have hBlocks_tl : ∀ x ∈ hd2 :: tl2, 0 < (F x).length ∧ AdjList R (F x) :=
            fun x hx => hBlocks x (List.mem_cons_of_mem hd hx)
          have hSeams_tl : ∀ i : ℕ, ∀ hi : i + 1 < (hd2 :: tl2).length,
              ∀ hA : 0 < (F ((hd2 :: tl2)[i]'(Nat.lt_of_succ_lt hi))).length,
              ∀ hB : 0 < (F ((hd2 :: tl2)[i + 1]'hi)).length,
              R ((F ((hd2 :: tl2)[i]'(Nat.lt_of_succ_lt hi)))[(F ((hd2 :: tl2)[i]'(Nat.lt_of_succ_lt hi))).length - 1]'(Nat.sub_lt hA Nat.one_pos))
                ((F ((hd2 :: tl2)[i + 1]'hi))[0]'hB) := by
            intro i hi hA hB
            exact hSeams (i + 1) (Nat.succ_lt_succ hi) hA hB
          obtain ⟨htl_adj, htl_ends⟩ := ih hBlocks_tl hSeams_tl
          obtain ⟨htl_pos, htl_first, htl_last⟩ := htl_ends (by simp)
          have hhd2_pos : 0 < (F hd2).length := (hBlocks hd2 (by simp)).1
          have hseam0 : R ((F hd)[(F hd).length - 1]'(Nat.sub_lt hhd_pos Nat.one_pos))
              (((hd2 :: tl2).flatMap F)[0]'htl_pos) := by
            rw [htl_first]
            exact hSeams 0 (by simp) hhd_pos hhd2_pos
          rw [show (hd :: hd2 :: tl2).flatMap F = F hd ++ (hd2 :: tl2).flatMap F from rfl]
          refine ⟨hAdj_append hhd_pos htl_pos hhd_adj htl_adj hseam0, fun _ => ?_⟩
          have hlen_app : 0 < (F hd ++ (hd2 :: tl2).flatMap F).length := by
            rw [List.length_append]; omega
          refine ⟨hlen_app, List.getElem_append_left hhd_pos, ?_⟩
          rw [List.getElem_append_right (by rw [List.length_append]; omega)]
          have hidx : (F hd ++ (hd2 :: tl2).flatMap F).length - 1 - (F hd).length =
              ((hd2 :: tl2).flatMap F).length - 1 := by
            rw [List.length_append]; omega
          simp only [hidx, htl_last]
          rfl

    let Rel : Finset (Fin K'.n) → Finset (Fin K'.n) → Prop :=
      fun s₁ s₂ => ∃ (hs₁ : s₁ ∈ cut2cSdFinset K') (hs₂ : s₂ ∈ cut2cSdFinset K'),
        ({jOf s₁ hs₁, jOf s₂ hs₂} : Finset (Fin N)) ∈ surf2BdryEdges N L_lid
    have hRel_symm : ∀ s₁ s₂, Rel s₁ s₂ → Rel s₂ s₁ := by
      rintro s₁ s₂ ⟨hs₁, hs₂, hmem⟩
      exact ⟨hs₂, hs₁, by rwa [Finset.pair_comm]⟩
    have hRel_sd_left : ∀ {s₁ s₂}, Rel s₁ s₂ → s₁ ∈ cut2cSdFinset K' := fun ⟨hs₁, _, _⟩ => hs₁
    have hFinish_from_raw : ∀ (cyc_raw : List (Finset (Fin K'.n)))
        (hlen3 : 3 ≤ cyc_raw.length)
        (hnd : cyc_raw.Nodup)
        (hadj : AdjList Rel cyc_raw)
        (hclose : Rel (cyc_raw[cyc_raw.length - 1]'(by omega)) (cyc_raw[0]'(by omega)))
        (hcover : ∀ q : Fin N, (∃ e ∈ surf2BdryEdges N L_lid, q ∈ e) →
          cut2cldSimpOf K' q ∈ cyc_raw),
        ∃ cyc_lid : List (Fin N),
          cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1) = cyc_raw ∧
          IsBdryCycleWalk2 N L_lid cyc_lid ∧
          (surf2BdryEdges N L_lid).Nonempty ∧
          (∀ q₁ : Fin N, (∃ e ∈ surf2BdryEdges N L_lid, q₁ ∈ e) →
            ∀ q₂ : Fin N, (∃ e ∈ surf2BdryEdges N L_lid, q₂ ∈ e) →
              Relation.ReflTransGen (fun a c => ∃ e ∈ surf2BdryEdges N L_lid, a ∈ e ∧ c ∈ e) q₁ q₂) := by
      intro cyc_raw hlen3 hnd hadj hclose hcover
      have hmem_sd : ∀ s ∈ cyc_raw, s ∈ cut2cSdFinset K' := by
        intro s hs
        obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
        by_cases hp1 : p + 1 < cyc_raw.length
        · exact hRel_sd_left (hadj p hp1)
        · have hp_last : p = cyc_raw.length - 1 := by omega
          subst hp_last
          exact hRel_sd_left hclose
      let cyc_lid : List (Fin N) := cyc_raw.attach.map (fun ⟨s, hs⟩ => jOf s (hmem_sd s hs))
      have hmap_eq : cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1) = cyc_raw := by
        dsimp only [cyc_lid]
        rw [List.map_map]
        have hcomp : ((fun j => ((cut2cSdEquiv K').symm j).1) ∘
            (fun x : {s // s ∈ cyc_raw} => jOf x.1 (hmem_sd x.1 x.2))) = Subtype.val := by
          funext ⟨s, hs⟩
          exact hjOf_simp s (hmem_sd s hs)
        rw [hcomp]; simp
      have hlen_lid : cyc_lid.length = cyc_raw.length := by
        have := congrArg List.length hmap_eq
        rwa [List.length_map] at this
      have hget_lid : ∀ (k : ℕ) (hk : k < cyc_lid.length),
          cut2cldSimpOf K' (cyc_lid[k]'hk) = cyc_raw[k]'(hlen_lid ▸ hk) := by
        intro k hk
        have h1 : (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1))[k]'(by rw [List.length_map]; exact hk) =
            cyc_raw[k]'(hlen_lid ▸ hk) := by simp [hmap_eq]
        rwa [List.getElem_map] at h1
      have hcyc_nd : cyc_lid.Nodup := by
        have hmap_nd : (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)).Nodup := by
          rwa [hmap_eq]
        exact List.Nodup.of_map _ hmap_nd
      have hstep_bdry : ∀ k : Fin cyc_lid.length,
          ({cyc_lid[k.val]'k.isLt,
            cyc_lid[(k.val + 1) % cyc_lid.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
              Finset (Fin N)) ∈ surf2BdryEdges N L_lid := by
        intro k
        have hk_raw : k.val < cyc_raw.length := hlen_lid ▸ k.isLt
        by_cases hk1 : k.val + 1 < cyc_raw.length
        · have hmod : (k.val + 1) % cyc_lid.length = k.val + 1 :=
            Nat.mod_eq_of_lt (by omega)
          obtain ⟨hs1, hs2, hedge⟩ := hadj k.val hk1
          have hj1 : cyc_lid[k.val]'k.isLt = jOf (cyc_raw[k.val]'hk_raw) hs1 :=
            hSimp_inj (by rw [hget_lid k.val k.isLt, hjOf_simp])
          have hj2 : cyc_lid[(k.val + 1) % cyc_lid.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              jOf (cyc_raw[k.val + 1]'hk1) hs2 := by
            apply hSimp_inj
            rw [hget_lid, hjOf_simp]
            simp [hmod]
          rwa [hj1, hj2]
        · have hk_last : k.val = cyc_raw.length - 1 := by omega
          have hmod : (k.val + 1) % cyc_lid.length = 0 := by
            have heq : k.val + 1 = cyc_lid.length := by omega
            rw [heq, Nat.mod_self]
          obtain ⟨hs1, hs2, hedge⟩ := hclose
          have hj1 : cyc_lid[k.val]'k.isLt = jOf (cyc_raw[cyc_raw.length - 1]'(by omega)) hs1 := by
            apply hSimp_inj
            rw [hget_lid k.val k.isLt, hjOf_simp]
            simp [hk_last]
          have hj2 : cyc_lid[(k.val + 1) % cyc_lid.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              jOf (cyc_raw[0]'(by omega)) hs2 := by
            apply hSimp_inj
            rw [hget_lid, hjOf_simp]
            simp [hmod]
          rwa [hj1, hj2]
      have hmem_iff : ∀ q : Fin N, q ∈ cyc_lid ↔ ∃ e ∈ surf2BdryEdges N L_lid, q ∈ e := by
        intro q
        constructor
        · intro hq
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
          exact ⟨_, hstep_bdry ⟨k, hk⟩, Finset.mem_insert_self _ _⟩
        · intro hq_bdry
          have hs_in : cut2cldSimpOf K' q ∈ cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1) := by
            rw [hmap_eq]
            exact hcover q hq_bdry
          obtain ⟨q', hq'_mem, hq'_eq⟩ := List.mem_map.mp hs_in
          have hqq' : q' = q := hSimp_inj hq'_eq
          rwa [← hqq']
      have hbdry_ne : (surf2BdryEdges N L_lid).Nonempty :=
        ⟨_, hstep_bdry ⟨0, by omega⟩⟩
      have hbdry_conn : ∀ q₁ : Fin N, (∃ e ∈ surf2BdryEdges N L_lid, q₁ ∈ e) →
          ∀ q₂ : Fin N, (∃ e ∈ surf2BdryEdges N L_lid, q₂ ∈ e) →
            Relation.ReflTransGen (fun a c => ∃ e ∈ surf2BdryEdges N L_lid, a ∈ e ∧ c ∈ e) q₁ q₂ := by
        have h0_lt : 0 < cyc_lid.length := by omega
        have hpref : ∀ (m : ℕ) (hm : m < cyc_lid.length),
            Relation.ReflTransGen (fun a c => ∃ e ∈ surf2BdryEdges N L_lid, a ∈ e ∧ c ∈ e)
              (cyc_lid[0]'h0_lt) (cyc_lid[m]'hm) := by
          intro m
          induction m with
          | zero => intro _; exact Relation.ReflTransGen.refl
          | succ m' ih =>
            intro hm
            have hm' : m' < cyc_lid.length := Nat.lt_of_succ_lt hm
            have hedge := hstep_bdry ⟨m', hm'⟩
            have hmod : (m' + 1) % cyc_lid.length = m' + 1 := Nat.mod_eq_of_lt hm
            refine (ih hm').tail ⟨_, hedge, Finset.mem_insert_self _ _, ?_⟩
            simp only [hmod]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hsymm : ∀ {a c : Fin N},
            Relation.ReflTransGen (fun x y => ∃ e ∈ surf2BdryEdges N L_lid, x ∈ e ∧ y ∈ e) a c →
            Relation.ReflTransGen (fun x y => ∃ e ∈ surf2BdryEdges N L_lid, x ∈ e ∧ y ∈ e) c a := by
          intro a c hac
          induction hac with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            rcases hstep with ⟨e, he, h1, h2⟩
            exact Relation.ReflTransGen.head ⟨e, he, h2, h1⟩ ih
        intro q₁ hq₁ q₂ hq₂
        obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem ((hmem_iff q₁).mpr hq₁)
        obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem ((hmem_iff q₂).mpr hq₂)
        exact (hsymm (hpref i₁ hi₁)).trans (hpref i₂ hi₂)
      exact ⟨cyc_lid, hmap_eq, ⟨by omega, hcyc_nd, hmem_iff, hstep_bdry⟩, hbdry_ne, hbdry_conn⟩

    have hTriSet_rot : ∀ {α : Type} [DecidableEq α] (x y z : α),
        ({x, y, z} : Finset α) = {y, z, x} ∧ ({x, y, z} : Finset α) = {z, x, y} := by
      intro α _ x y z
      have hrot1 : ∀ a b c : α, ({a, b, c} : Finset α) = {b, c, a} := fun a b c =>
        (Finset.insert_comm a b {c}).trans (congrArg (insert b) (Finset.pair_comm a c))
      exact ⟨hrot1 x y z, (hrot1 x y z).trans (hrot1 y z x)⟩
    have hQuad_of_tri_eq : ∀ {α : Type} [DecidableEq α] {x₁ x₂ x₃ y₁ y₂ y₃ w : α},
        ({x₁, x₂, x₃} : Finset α) = {y₁, y₂, y₃} →
        ({x₁, x₂, x₃, w} : Finset α) = {y₁, y₂, y₃, w} := by
      intro α _ x₁ x₂ x₃ y₁ y₂ y₃ w htri
      have hsub : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : α}, ({a₁, a₂, a₃} : Finset α) = {b₁, b₂, b₃} →
          ({a₁, a₂, a₃, w} : Finset α) ⊆ {b₁, b₂, b₃, w} := by
        intro a₁ a₂ a₃ b₁ b₂ b₃ heq z hz
        have hmem : ∀ q ∈ ({a₁, a₂, a₃} : Finset α), q ∈ ({b₁, b₂, b₃, w} : Finset α) := by
          rw [heq]; intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq with rfl | rfl | rfl <;> simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hmem _ (by simp)
        · exact hmem _ (by simp)
        · exact hmem _ (by simp)
        · simp
      exact Finset.Subset.antisymm (hsub htri) (hsub htri.symm)

    have hArrow_unpack : ∀ {a c : Fin N₂}, (a, c) ∈ combLinkArrows tris₂ u →
        ∃ τ ∈ tris₂,
          (u, a) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
          (c, u) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
          ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) = {vMap u, vMap a, vMap c} ∧
          a ≠ u ∧ c ≠ u := by
      intro a c hmem
      dsimp only [combLinkArrows] at hmem
      rcases List.mem_filterMap.mp hmem with ⟨τ, hτ, hopt⟩
      obtain ⟨d12, d23, d31⟩ := hTri2_distinct τ hτ
      by_cases h1 : u = τ.1
      · rw [if_pos h1] at hopt
        injection hopt with hpair
        rcases Prod.ext_iff.mp hpair with ⟨ha, hc⟩
        dsimp only at ha hc
        refine ⟨τ, hτ, ?_, ?_, ?_, ?_, ?_⟩
        · rw [h1, ← ha]; simp
        · rw [h1, ← hc]; simp
        · rw [h1, ← ha, ← hc]
        · rw [← ha, h1]; exact d12.symm
        · rw [← hc, h1]; exact d31
      · rw [if_neg h1] at hopt
        by_cases h2 : u = τ.2.1
        · rw [if_pos h2] at hopt
          injection hopt with hpair
          rcases Prod.ext_iff.mp hpair with ⟨ha, hc⟩
          dsimp only at ha hc
          refine ⟨τ, hτ, ?_, ?_, ?_, ?_, ?_⟩
          · rw [h2, ← ha]; simp
          · rw [h2, ← hc]; simp
          · rw [h2, ← ha, ← hc]; exact (hTriSet_rot (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2)).1
          · rw [← ha, h2]; exact d23.symm
          · rw [← hc, h2]; exact d12
        · rw [if_neg h2] at hopt
          by_cases h3 : u = τ.2.2
          · rw [if_pos h3] at hopt
            injection hopt with hpair
            rcases Prod.ext_iff.mp hpair with ⟨ha, hc⟩
            dsimp only at ha hc
            refine ⟨τ, hτ, ?_, ?_, ?_, ?_, ?_⟩
            · rw [h3, ← ha]; simp
            · rw [h3, ← hc]; simp
            · rw [h3, ← ha, ← hc]; exact (hTriSet_rot (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2)).2
            · rw [← ha, h3]; exact d31.symm
            · rw [← hc, h3]; exact d23
          · rw [if_neg h3] at hopt
            simp at hopt

    have hSurfTri_uniq_bTet : ∀ τ ∈ tris₂,
        ∀ t₁ ∈ K'.tets, ∀ t₂ ∈ K'.tets,
          ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) ⊆ zhTetFinset t₁ →
          ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) ⊆ zhTetFinset t₂ →
          (∃ z ∈ zhTetFinset t₁ \ C'₂, cut2cSidePred h' c₁ b z) →
          (∃ z ∈ zhTetFinset t₂ \ C'₂, cut2cSidePred h' c₁ b z) →
          zhTetFinset t₁ = zhTetFinset t₂ := by
      intro τ hτ t₁ ht₁ t₂ ht₂ hsub₁ hsub₂ ⟨z₁, hz₁_C, hz₁_s⟩ ⟨z₂, hz₂_C, hz₂_s⟩
      let f_τ : Finset (Fin K'.n) := {vMap τ.1, vMap τ.2.1, vMap τ.2.2}
      have hf_sub_C2 : f_τ ⊆ C'₂ := by
        intro z hz
        simp only [f_τ, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      obtain ⟨hne12, hne23, hne31⟩ := hTri2_distinct τ hτ
      have hf_card3 : f_τ.card = 3 := by
        have hv12 : vMap τ.1 ≠ vMap τ.2.1 := fun h => hne12 (hvMap_inj h)
        have hv23 : vMap τ.2.1 ≠ vMap τ.2.2 := fun h => hne23 (hvMap_inj h)
        have hv13 : vMap τ.1 ≠ vMap τ.2.2 := fun h => hne31 (hvMap_inj h).symm
        dsimp only [f_τ]
        rw [Finset.card_insert_of_notMem (by simp [hv12, hv13]), Finset.card_pair hv23]
      obtain ⟨⟨t_neg, ht_neg, hsub_neg, hlt_neg⟩, ⟨t_pos, ht_pos, hsub_pos, hgt_pos⟩⟩ :=
        hSurf_two_tets τ hτ
      have hTets_nd : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hFC1.2.1
      let T_f := K'.tets.filter (fun t => decide (f_τ ⊆ zhTetFinset t))
      have hTf_nd : T_f.Nodup := hTets_nd.filter _
      have hTf_12 : T_f.length = 1 ∨ T_f.length = 2 :=
        hFC1.2.2.2.2.1 f_τ hf_card3 ⟨t_neg, ht_neg, hsub_neg⟩
      have hz_neg_ex : ∃ z₀ ∈ zhTetFinset t_neg, z₀ ∉ C'₂ :=
        Finset.not_subset.mp (hTet_not_C2 t_neg ht_neg)
      obtain ⟨z₀, hz₀_in, hz₀_nC⟩ := hz_neg_ex
      have ht_neg_ne_pos : t_neg ≠ t_pos := by
        intro heq
        subst heq
        have hz₀_nf : z₀ ∉ f_τ := fun h => hz₀_nC (hf_sub_C2 h)
        have h1 := hlt_neg z₀ (Finset.mem_sdiff.mpr ⟨hz₀_in, hz₀_nf⟩)
        have h2 := hgt_pos z₀ (Finset.mem_sdiff.mpr ⟨hz₀_in, hz₀_nf⟩)
        linarith
      have hTf_eq_pair : T_f.toFinset = {t_neg, t_pos} := by
        have hsub : ({t_neg, t_pos} : Finset _) ⊆ T_f.toFinset := by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_neg, decide_eq_true hsub_neg⟩)
          · rw [Finset.mem_singleton.mp ht']
            exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_pos, decide_eq_true hsub_pos⟩)
        have hcard_le : T_f.toFinset.card ≤ ({t_neg, t_pos} : Finset _).card := by
          rw [List.toFinset_card_of_nodup hTf_nd, Finset.card_pair ht_neg_ne_pos]
          omega
        exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
      have ht_pin : ∀ t ∈ K'.tets, f_τ ⊆ zhTetFinset t →
          (∃ z ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b z) →
          t = (if b then t_pos else t_neg) := by
        intro t ht hsub ⟨z, hz_C, hz_s⟩
        have ht_in : t ∈ ({t_neg, t_pos} : Finset _) := by
          rw [← hTf_eq_pair]
          exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩)
        have hz_nf : z ∉ f_τ := fun h => (Finset.mem_sdiff.mp hz_C).2 (hf_sub_C2 h)
        have hz_sdiff : z ∈ zhTetFinset t \ f_τ :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz_C).1, hz_nf⟩
        have hz_s' : (if b = true then c₁ < h' z else h' z < c₁) := hz_s
        by_cases hb : b = true
        · rw [if_pos hb] at hz_s' ⊢
          rcases Finset.mem_insert.mp ht_in with rfl | ht'
          · exfalso
            have := hlt_neg z hz_sdiff
            linarith
          · exact Finset.mem_singleton.mp ht'
        · rw [if_neg hb] at hz_s' ⊢
          rcases Finset.mem_insert.mp ht_in with rfl | ht'
          · rfl
          · exfalso
            have htp := Finset.mem_singleton.mp ht'
            subst htp
            have := hgt_pos z hz_sdiff
            linarith
      rw [ht_pin t₁ ht₁ hsub₁ ⟨z₁, hz₁_C, hz₁_s⟩, ht_pin t₂ ht₂ hsub₂ ⟨z₂, hz₂_C, hz₂_s⟩]

    have hRel_34 : ∀ (y w : Fin K'.n) (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        y ∈ B_u → w ∉ C'₂ → cut2cSidePred h' c₁ b w → t ∈ K'.tets →
        ({vMap u, y, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t →
        Rel {vMap u, y, w} (zhTetFinset t) ∧ Rel (zhTetFinset t) {vMap u, y, w} := by
      intro y w t hy_Bu hw_nC hw_side ht_mem hsub
      have hvu_t : vMap u ∈ zhTetFinset t := hsub (by simp)
      have hw_tC : w ∈ zhTetFinset t \ C'₂ := Finset.mem_sdiff.mpr ⟨hsub (by simp), hw_nC⟩
      have hf_Db : zhTetFinset t \ {vMap u} ∈ D_b :=
        ((hTet_iff t ht_mem).mp ⟨hvu_t, w, hw_tC, hw_side⟩).2
      have hw_f : w ∈ zhTetFinset t \ {vMap u} :=
        Finset.mem_sdiff.mpr ⟨hsub (by simp), Finset.notMem_singleton.mpr (fun h => hw_nC (h ▸ hvu_mem_C2))⟩
      have hw_int : w ∈ V_int := (hVint_iff w).mpr ⟨hw_nC, hw_side, _, hf_Db, hw_f⟩
      have hs1 : ({vMap u, y, w} : Finset (Fin K'.n)) ∈ cut2cSdFinset K' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨vMap u, by simp⟩, t, ht_mem, hsub⟩
      have hs2 : zhTetFinset t ∈ cut2cSdFinset K' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨vMap u, hvu_t⟩, t, ht_mem, Finset.Subset.rfl⟩
      have hbdry : ({jOf {vMap u, y, w} hs1, jOf (zhTetFinset t) hs2} : Finset (Fin N)) ∈
          surf2BdryEdges N L_lid :=
        (hBdry_lid_iff _).mpr (Or.inr ⟨_, _, t, y, w, ht_mem, hy_Bu, hw_int, hsub,
          hjOf_simp _ _, hjOf_simp _ _, rfl⟩)
      exact ⟨⟨hs1, hs2, hbdry⟩, hRel_symm _ _ ⟨hs1, hs2, hbdry⟩⟩

    let tagC2 : Finset (Fin K'.n) → Finset (Fin K'.n) := fun s => (s ∩ C'₂) \ {vMap u}
    have htag_v2 : ∀ {w : Fin K'.n}, w ∉ C'₂ → tagC2 {vMap u, w} = ∅ := by
      intro w hw
      ext z
      simp only [tagC2, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨rfl | rfl, hzC⟩ hne
      · exact hne rfl
      · exact hw hzC
    have htag_v2_pair : ∀ {w₁ w₂ : Fin K'.n}, w₁ ∉ C'₂ → w₂ ∉ C'₂ → tagC2 {vMap u, w₁, w₂} = ∅ := by
      intro w₁ w₂ hw₁ hw₂
      ext z
      simp only [tagC2, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨rfl | rfl | rfl, hzC⟩ hne
      · exact hne rfl
      · exact hw₁ hzC
      · exact hw₂ hzC
    have htag_one : ∀ {y w : Fin K'.n}, y ∈ C'₂ → y ≠ vMap u → w ∉ C'₂ →
        tagC2 {vMap u, y, w} = {y} := by
      intro y w hyC hne hw
      ext z
      simp only [tagC2, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨rfl | rfl | rfl, hzC⟩, hzne⟩
        · exact False.elim (hzne rfl)
        · rfl
        · exact False.elim (hw hzC)
      · rintro rfl
        exact ⟨⟨Or.inr (Or.inl rfl), hyC⟩, hne⟩
    have htag_tet_one : ∀ {y w₁ w₂ : Fin K'.n}, y ∈ C'₂ → y ≠ vMap u → w₁ ∉ C'₂ → w₂ ∉ C'₂ →
        tagC2 {vMap u, y, w₁, w₂} = {y} := by
      intro y w₁ w₂ hyC hne hw₁ hw₂
      ext z
      simp only [tagC2, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨rfl | rfl | rfl | rfl, hzC⟩, hzne⟩
        · exact False.elim (hzne rfl)
        · rfl
        · exact False.elim (hw₁ hzC)
        · exact False.elim (hw₂ hzC)
      · rintro rfl
        exact ⟨⟨Or.inr (Or.inl rfl), hyC⟩, hne⟩
    have htag_tet_two : ∀ {y₁ y₂ w : Fin K'.n}, y₁ ∈ C'₂ → y₂ ∈ C'₂ →
        y₁ ≠ vMap u → y₂ ≠ vMap u → w ∉ C'₂ →
        tagC2 {vMap u, y₁, y₂, w} = {y₁, y₂} := by
      intro y₁ y₂ w hy₁ hy₂ hne₁ hne₂ hw
      ext z
      simp only [tagC2, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨rfl | rfl | rfl | rfl, hzC⟩, hzne⟩
        · exact False.elim (hzne rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hw hzC)
      · rintro (rfl | rfl)
        · exact ⟨⟨Or.inr (Or.inl rfl), hy₁⟩, hne₁⟩
        · exact ⟨⟨Or.inr (Or.inr (Or.inl rfl)), hy₂⟩, hne₂⟩
    have hIntBlock_props : ∀ (v u_prev : Fin N₂),
        v ∈ us → (u_prev, v) ∈ combLinkArrows tris₂ u →
        let tc := tChainInt v
        let wc := wChainInt v
        (hCh : IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b tc wc) →
        let B := (cut2cIntEdgeRimSimps (vMap u) (vMap v) tc wc).dropLast
        B = (List.finRange wc.length).flatMap (fun r =>
          [zhTetFinset (tc[r.val]'(by have := hCh.2.2.2.2.1; have := r.isLt; omega)),
           ({vMap u, vMap v, wc[r.val]'r.isLt} : Finset (Fin K'.n))]) ∧
        2 ≤ B.length ∧
        B.Nodup ∧
        AdjList Rel B ∧
        (∀ h0 : 0 < B.length, ∀ ht0 : 0 < tc.length, B[0]'h0 = zhTetFinset (tc[0]'ht0)) ∧
        (∀ hL : B.length - 1 < B.length, ∀ hwL : wc.length - 1 < wc.length,
          B[B.length - 1]'hL = {vMap u, vMap v, wc[wc.length - 1]'hwL}) ∧
        (∀ s ∈ B, tagC2 s = {vMap u_prev, vMap v} ∨ tagC2 s = {vMap v}) := by
      intro v u_prev hv_us harrow tc wc hChain B
      rcases hChain with ⟨_, _, _, htc_len2, hwc_add1, htc_map_nd, hwc_nd, hwc_side,
        htc_iff, htc_0, htc_mid, _⟩
      have hwc_pos : 0 < wc.length := by omega
      have htc_ne : tc ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hBeq : B = (List.finRange wc.length).flatMap (fun r =>
          [zhTetFinset (tc[r.val]'(by omega)), ({vMap u, vMap v, wc[r.val]'r.isLt} : Finset (Fin K'.n))]) := by
        dsimp only [B, cut2cIntEdgeRimSimps]
        rw [List.getLast?_eq_some_getLast htc_ne,
          List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
        apply List.flatMap_congr
        intro r _
        have hr_tc : r.val < tc.length := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_tc]
      let f_B : Fin wc.length → Finset (Fin K'.n) := fun r => zhTetFinset (tc[r.val]'(by omega))
      let g_B : Fin wc.length → Finset (Fin K'.n) := fun r => {vMap u, vMap v, wc[r.val]'r.isLt}
      have hB_len : B.length = 2 * wc.length := by
        rw [hBeq]
        have := hPairFlat_len (List.finRange wc.length) f_B g_B
        simpa using this
      have hB_nd : B.Nodup := by
        rw [hBeq]
        refine hPairFlat_nodup (List.finRange wc.length) f_B g_B (List.nodup_finRange _) ?_ ?_ ?_
        · intro r₁ _ r₂ _ hfeq
          have h1 : (tc.map zhTetFinset)[r₁.val]'(by simp; omega) =
              (tc.map zhTetFinset)[r₂.val]'(by simp; omega) := by simpa [f_B] using hfeq
          exact Fin.ext ((htc_map_nd.getElem_inj_iff).mp h1)
        · intro r₁ _ r₂ _ hgeq
          have hw₁_nC : wc[r₁.val]'r₁.isLt ∉ C'₂ := (hwc_side _ (List.getElem_mem r₁.isLt)).1
          have hw₂_nC : wc[r₂.val]'r₂.isLt ∉ C'₂ := (hwc_side _ (List.getElem_mem r₂.isLt)).1
          have hvu_C : vMap v ∈ C'₂ := Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
          have hm : wc[r₁.val]'r₁.isLt ∈ ({vMap u, vMap v, wc[r₂.val]'r₂.isLt} : Finset (Fin K'.n)) := by
            change wc[r₁.val]'r₁.isLt ∈ g_B r₂
            rw [← hgeq]; simp [g_B]
          have hweq : wc[r₁.val]'r₁.isLt = wc[r₂.val]'r₂.isLt := by
            rcases Finset.mem_insert.mp hm with h1 | hm1
            · exact False.elim (hw₁_nC (h1 ▸ hvu_mem_C2))
            · rcases Finset.mem_insert.mp hm1 with h2 | hm2
              · exact False.elim (hw₁_nC (h2 ▸ hvu_C))
              · exact Finset.mem_singleton.mp hm2
          exact Fin.ext ((hwc_nd.getElem_inj_iff).mp hweq)
        · intro r₁ _ r₂ _ hfg
          have ht_in : tc[r₁.val]'(by omega) ∈ K'.tets :=
            ((htc_iff _).mpr (List.getElem_mem (by omega))).1
          have hc4 : (f_B r₁).card = 4 := hFC1.2.2.1 _ ht_in
          have hc_le : (g_B r₂).card ≤ 3 := by
            dsimp only [g_B]
            exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
          rw [hfg] at hc4; omega
      obtain ⟨τ_R, hτ_R, _, hdir_vu, hf_τ_eq, hu_prev_ne_u, _⟩ := hArrow_unpack harrow
      have hvv_Bu : vMap v ∈ B_u := List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv_us, rfl⟩)
      have hvv_ne_vu : vMap v ≠ vMap u := fun h => hu_not_us (hvMap_inj h.symm ▸ hv_us)
      have hvv_C2 : vMap v ∈ C'₂ := hBu_sub_C2 hvv_Bu
      have htc0_eq : zhTetFinset (tc[0]'(by omega)) = {vMap u, vMap u_prev, vMap v, wc[0]'hwc_pos} := by
        rw [htc_0 τ_R hτ_R hdir_vu (by omega) hwc_pos]
        exact hQuad_of_tri_eq hf_τ_eq
      have hB_get : ∀ i : ℕ, ∀ hi : i < wc.length,
          B[2 * i]'(by omega) = f_B ⟨i, hi⟩ ∧ B[2 * i + 1]'(by omega) = g_B ⟨i, hi⟩ := by
        intro i hi
        have h := hPairFlat_get (List.finRange wc.length) f_B g_B i (by simpa using hi)
        simpa [hBeq] using h
      have hB_adj : AdjList Rel B := by
        intro p hp
        by_cases hpar : p % 2 = 0
        · obtain ⟨r, rfl⟩ : ∃ r, p = 2 * r := ⟨p / 2, by omega⟩
          have hp_wc : r < wc.length := by omega
          rw [(hB_get r hp_wc).1, (hB_get r hp_wc).2]
          have ht_mem : tc[r]'(by omega) ∈ K'.tets :=
            ((htc_iff _).mpr (List.getElem_mem (by omega))).1
          rcases hwc_side _ (List.getElem_mem hp_wc) with ⟨hw_nC, hw_s⟩
          refine (hRel_34 (vMap v) (wc[r]'hp_wc) (tc[r]'(by omega)) hvv_Bu hw_nC hw_s ht_mem ?_).2
          cases r with
          | zero =>
            rw [htc0_eq]
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
          | succ r' =>
            rw [htc_mid r' hp_wc (by omega)]
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
        · obtain ⟨r, rfl⟩ : ∃ r, p = 2 * r + 1 := ⟨p / 2, by omega⟩
          have hp_wc : r < wc.length := by omega
          have hr1 : r + 1 < wc.length := by omega
          have hidx1 : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
          have hb1 : B[2 * r + 1 + 1]'hp = f_B ⟨r + 1, hr1⟩ := by
            simp only [hidx1]
            exact (hB_get (r + 1) hr1).1
          rw [(hB_get r hp_wc).2, hb1]
          have ht_mem : tc[r + 1]'(by omega) ∈ K'.tets :=
            ((htc_iff _).mpr (List.getElem_mem (by omega))).1
          rcases hwc_side _ (List.getElem_mem hp_wc) with ⟨hw_nC, hw_s⟩
          refine (hRel_34 (vMap v) (wc[r]'hp_wc) (tc[r + 1]'(by omega)) hvv_Bu hw_nC hw_s ht_mem ?_).1
          rw [htc_mid r hr1 (by omega)]
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
      have hB_first : ∀ h0 : 0 < B.length, ∀ ht0 : 0 < tc.length, B[0]'h0 = zhTetFinset (tc[0]'ht0) := by
        intro _ _
        exact (hB_get 0 hwc_pos).1
      have hB_last : ∀ hL : B.length - 1 < B.length, ∀ hwL : wc.length - 1 < wc.length,
          B[B.length - 1]'hL = {vMap u, vMap v, wc[wc.length - 1]'hwL} := by
        intro hL hwL
        have hidx : B.length - 1 = 2 * (wc.length - 1) + 1 := by omega
        have h := (hB_get (wc.length - 1) hwL).2
        simpa only [hidx] using h
      have hB_tags : ∀ s ∈ B, tagC2 s = {vMap u_prev, vMap v} ∨ tagC2 s = {vMap v} := by
        intro s hs
        rw [hBeq, List.mem_flatMap] at hs
        rcases hs with ⟨⟨r_val, hr_lt⟩, _, hsr⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsr
        rcases hsr with rfl | rfl
        · cases r_val with
          | zero =>
            left
            rw [htc0_eq]
            have hprev_C2 : vMap u_prev ∈ C'₂ := Finset.mem_image.mpr ⟨u_prev, Finset.mem_univ _, rfl⟩
            have hprev_ne_vu : vMap u_prev ≠ vMap u := fun h => hu_prev_ne_u (hvMap_inj h)
            exact htag_tet_two hprev_C2 hvv_C2 hprev_ne_vu hvv_ne_vu
              (hwc_side _ (List.getElem_mem hwc_pos)).1
          | succ r' =>
            right
            rw [htc_mid r' hr_lt (by omega)]
            exact htag_tet_one hvv_C2 hvv_ne_vu
              (hwc_side _ (List.getElem_mem (Nat.lt_of_succ_lt hr_lt))).1
              (hwc_side _ (List.getElem_mem hr_lt)).1
        · right
          exact htag_one hvv_C2 hvv_ne_vu (hwc_side _ (List.getElem_mem hr_lt)).1
      exact ⟨hBeq, by omega, hB_nd, hB_adj, hB_first, hB_last, hB_tags⟩

    have hSeam_int_int : ∀ (a c : Fin N₂),
        (a, c) ∈ combLinkArrows tris₂ u →
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u a b (tChainInt a) (wChainInt a) →
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u c b (tChainInt c) (wChainInt c) →
        ∀ hLa : (tChainInt a).length - 1 < (tChainInt a).length,
        ∀ hwLa : (wChainInt a).length - 1 < (wChainInt a).length,
        ∀ h0c : 0 < (tChainInt c).length,
          zhTetFinset ((tChainInt a)[(tChainInt a).length - 1]'hLa) =
            zhTetFinset ((tChainInt c)[0]'h0c) ∧
          ({vMap u, vMap a, (wChainInt a)[(wChainInt a).length - 1]'hwLa} : Finset (Fin K'.n)) ⊆
            zhTetFinset ((tChainInt c)[0]'h0c) ∧
          (tChainInt c)[0]'h0c ∈ K'.tets := by
      intro a c harrow hCa hCc hLa hwLa h0c
      obtain ⟨τ, hτ, hdir_ua, hdir_cu, hf_eq, _, _⟩ := hArrow_unpack harrow
      rcases hCa with ⟨_, _, _, _, hwca_add1, _, _, _, htca_iff, _, _, htca_L⟩
      rcases hCc with ⟨_, _, _, htcc_len2, hwcc_add1, _, _, _, htcc_iff, htcc_0, _, _⟩
      have hta_in := (htca_iff _).mpr (List.getElem_mem hLa)
      have htc_in := (htcc_iff _).mpr (List.getElem_mem h0c)
      have hta_eq := htca_L τ hτ hdir_ua hLa hwLa
      have hw0c : 0 < (wChainInt c).length := by omega
      have htc_eq := htcc_0 τ hτ hdir_cu h0c hw0c
      have hsub_a : ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) ⊆
          zhTetFinset ((tChainInt a)[(tChainInt a).length - 1]'hLa) := by
        rw [hta_eq]
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
      have hsub_c : ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) ⊆
          zhTetFinset ((tChainInt c)[0]'h0c) := by
        rw [htc_eq]
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
      have htet_eq : zhTetFinset ((tChainInt a)[(tChainInt a).length - 1]'hLa) =
          zhTetFinset ((tChainInt c)[0]'h0c) :=
        hSurfTri_uniq_bTet τ hτ _ hta_in.1 _ htc_in.1 hsub_a hsub_c hta_in.2.2 htc_in.2.2
      refine ⟨htet_eq, ?_, htc_in.1⟩
      rw [← htet_eq, hta_eq, hQuad_of_tri_eq hf_eq]
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl <;> simp

    have hBdryBlock_props : ∀ (v u_other : Fin N₂),
        v ∈ us →
        ((v, u_other) ∈ combLinkArrows tris₂ u ∨ (u_other, v) ∈ combLinkArrows tris₂ u) →
        let tc := tChainBdry v
        let wc := wChainBdry v
        (hCh : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b tc wc) →
        let full := cut2cBdryEdgeRimSimps (vMap u) (vMap v) tc wc
        full = (List.finRange wc.length).flatMap (fun r =>
          [({vMap u, vMap v, wc[r.val]'r.isLt} : Finset (Fin K'.n)),
           zhTetFinset (tc[r.val]'(by have := hCh.2.1; have := r.isLt; omega))]) ∧
        full.length = 2 * wc.length ∧
        2 ≤ full.length ∧
        full.Nodup ∧
        AdjList Rel full ∧
        (∀ i : ℕ, ∀ hi : i < wc.length,
          full[2 * i]'(by
            dsimp only [full, cut2cBdryEdgeRimSimps]
            rw [hPairFlat_len, List.length_finRange]; omega) = {vMap u, vMap v, wc[i]'hi} ∧
          full[2 * i + 1]'(by
            dsimp only [full, cut2cBdryEdgeRimSimps]
            rw [hPairFlat_len, List.length_finRange]; omega) =
            zhTetFinset (tc[i]'(by have := hCh.2.1; omega))) ∧
        (∀ r : ℕ, ∀ hr : r + 1 < wc.length,
          tagC2 (zhTetFinset (tc[r]'(by have := hCh.2.1; omega))) = {vMap v}) ∧
        (∀ hL : tc.length - 1 < tc.length,
          tagC2 (zhTetFinset (tc[tc.length - 1]'hL)) = {vMap u_other, vMap v}) := by
      intro v u_other hv_us harrow_or tc wc hChain full
      rcases hChain with ⟨htc_len1, hwc_eq_tc, htc_map_nd, hwc_nd, hwc_side,
        htc_iff, _, htc_mid, htc_L⟩
      have hwc_pos : 0 < wc.length := by omega
      have hfull_eq : full = (List.finRange wc.length).flatMap (fun r =>
          [({vMap u, vMap v, wc[r.val]'r.isLt} : Finset (Fin K'.n)), zhTetFinset (tc[r.val]'(by omega))]) := by
        dsimp only [full, cut2cBdryEdgeRimSimps]
        apply List.flatMap_congr
        intro r _
        have hr_tc : r.val < tc.length := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_tc]
      let g_F : Fin wc.length → Finset (Fin K'.n) := fun r => {vMap u, vMap v, wc[r.val]'r.isLt}
      let f_F : Fin wc.length → Finset (Fin K'.n) := fun r => zhTetFinset (tc[r.val]'(by omega))
      have hfull_len : full.length = 2 * wc.length := by
        rw [hfull_eq]
        simpa using hPairFlat_len (List.finRange wc.length) g_F f_F
      have hfull_get : ∀ i : ℕ, ∀ hi : i < wc.length,
          full[2 * i]'(by rw [hfull_len]; omega) = {vMap u, vMap v, wc[i]'hi} ∧
          full[2 * i + 1]'(by rw [hfull_len]; omega) = zhTetFinset (tc[i]'(by omega)) := by
        intro i hi
        have h := hPairFlat_get (List.finRange wc.length) g_F f_F i (by simpa using hi)
        simpa [hfull_eq, g_F, f_F] using h
      have hfull_nd : full.Nodup := by
        rw [hfull_eq]
        refine hPairFlat_nodup (List.finRange wc.length) g_F f_F (List.nodup_finRange _) ?_ ?_ ?_
        · intro r₁ _ r₂ _ hgeq
          have hw₁_nC : wc[r₁.val]'r₁.isLt ∉ C'₂ := (hwc_side _ (List.getElem_mem r₁.isLt)).1
          have hvv_C : vMap v ∈ C'₂ := Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
          have hm : wc[r₁.val]'r₁.isLt ∈ ({vMap u, vMap v, wc[r₂.val]'r₂.isLt} : Finset (Fin K'.n)) := by
            change wc[r₁.val]'r₁.isLt ∈ g_F r₂
            rw [← hgeq]; simp [g_F]
          have hweq : wc[r₁.val]'r₁.isLt = wc[r₂.val]'r₂.isLt := by
            rcases Finset.mem_insert.mp hm with h1 | hm1
            · exact False.elim (hw₁_nC (h1 ▸ hvu_mem_C2))
            · rcases Finset.mem_insert.mp hm1 with h2 | hm2
              · exact False.elim (hw₁_nC (h2 ▸ hvv_C))
              · exact Finset.mem_singleton.mp hm2
          exact Fin.ext ((hwc_nd.getElem_inj_iff).mp hweq)
        · intro r₁ _ r₂ _ hfeq
          have h1 : (tc.map zhTetFinset)[r₁.val]'(by simp; omega) =
              (tc.map zhTetFinset)[r₂.val]'(by simp; omega) := by simpa [f_F] using hfeq
          exact Fin.ext ((htc_map_nd.getElem_inj_iff).mp h1)
        · intro r₁ _ r₂ _ hgf
          have ht_in : tc[r₂.val]'(by omega) ∈ K'.tets :=
            ((htc_iff _).mpr (List.getElem_mem (by omega))).1
          have hc4 : (f_F r₂).card = 4 := hFC1.2.2.1 _ ht_in
          have hc_le : (g_F r₁).card ≤ 3 := by
            dsimp only [g_F]
            exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
          rw [← hgf] at hc4; omega
      have hτ_in_ex : ∃ τ_in ∈ tris₂,
          ((u, v) ∈ [(τ_in.1, τ_in.2.1), (τ_in.2.1, τ_in.2.2), (τ_in.2.2, τ_in.1)] ∨
           (v, u) ∈ [(τ_in.1, τ_in.2.1), (τ_in.2.1, τ_in.2.2), (τ_in.2.2, τ_in.1)]) ∧
          ({vMap τ_in.1, vMap τ_in.2.1, vMap τ_in.2.2} : Finset (Fin K'.n)) =
            {vMap u, vMap u_other, vMap v} ∧
          u_other ≠ u := by
        rcases harrow_or with h1 | h2
        · obtain ⟨τ, hτ, hdua, _, hfeq, _, hne⟩ := hArrow_unpack h1
          refine ⟨τ, hτ, Or.inl hdua, ?_, hne⟩
          rw [hfeq]; exact congrArg (insert _) (Finset.pair_comm _ _)
        · obtain ⟨τ, hτ, _, hdvu, hfeq, hne, _⟩ := hArrow_unpack h2
          exact ⟨τ, hτ, Or.inr hdvu, hfeq, hne⟩
      obtain ⟨τ_in, hτ_in, hdir_in, hf_in_eq, hu_other_ne_u⟩ := hτ_in_ex
      have hvv_Bu : vMap v ∈ B_u := List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv_us, rfl⟩)
      have hvv_C2 : vMap v ∈ C'₂ := hBu_sub_C2 hvv_Bu
      have hvv_ne_vu : vMap v ≠ vMap u := fun h => hu_not_us (hvMap_inj h.symm ▸ hv_us)
      have htcL_eq : ∀ hL : tc.length - 1 < tc.length, ∀ hwL : wc.length - 1 < wc.length,
          zhTetFinset (tc[tc.length - 1]'hL) =
            {vMap u, vMap u_other, vMap v, wc[wc.length - 1]'hwL} := by
        intro hL hwL
        rw [htc_L τ_in hτ_in hdir_in hL hwL]
        exact hQuad_of_tri_eq hf_in_eq
      have hfull_adj : AdjList Rel full := by
        intro p hp
        have hp_wc : p / 2 < wc.length := by omega
        by_cases hpar : p % 2 = 0
        · let r := p / 2
          have hp_eq : p = 2 * r := by omega
          have hp1_eq : p + 1 = 2 * r + 1 := by omega
          have hb0 : full[p]'(Nat.lt_of_succ_lt hp) = {vMap u, vMap v, wc[r]'hp_wc} := by
            have := (hfull_get r hp_wc).1; simpa [hp_eq] using this
          have hb1 : full[p + 1]'hp = zhTetFinset (tc[r]'(by omega)) := by
            have := (hfull_get r hp_wc).2; simpa [hp1_eq] using this
          rw [hb0, hb1]
          have ht_mem : tc[r]'(by omega) ∈ K'.tets :=
            ((htc_iff _).mpr (List.getElem_mem (by omega))).1
          rcases hwc_side _ (List.getElem_mem hp_wc) with ⟨hw_nC, hw_s⟩
          refine (hRel_34 (vMap v) (wc[r]'hp_wc) (tc[r]'(by omega)) hvv_Bu hw_nC hw_s ht_mem ?_).1
          by_cases hr1 : r + 1 < wc.length
          · rw [htc_mid r hr1 (by omega)]
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
          · have hr_last : r = tc.length - 1 := by omega
            have hr_wlast : r = wc.length - 1 := by omega
            have hteq : zhTetFinset (tc[r]'(by omega)) =
                {vMap u, vMap u_other, vMap v, wc[r]'hp_wc} := by
              have h := htcL_eq (by omega) (by omega)
              simpa [← hr_last, ← hr_wlast] using h
            rw [hteq]
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
        · let r := p / 2
          have hr1 : r + 1 < wc.length := by omega
          have hp_eq : p = 2 * r + 1 := by omega
          have hp1_eq : p + 1 = 2 * (r + 1) := by omega
          have hb0 : full[p]'(Nat.lt_of_succ_lt hp) = zhTetFinset (tc[r]'(by omega)) := by
            have := (hfull_get r hp_wc).2; simpa [hp_eq] using this
          have hb1 : full[p + 1]'hp = {vMap u, vMap v, wc[r + 1]'hr1} := by
            have := (hfull_get (r + 1) hr1).1; simpa [hp1_eq] using this
          rw [hb0, hb1]
          have ht_mem : tc[r]'(by omega) ∈ K'.tets :=
            ((htc_iff _).mpr (List.getElem_mem (by omega))).1
          rcases hwc_side _ (List.getElem_mem hr1) with ⟨hw_nC, hw_s⟩
          refine (hRel_34 (vMap v) (wc[r + 1]'hr1) (tc[r]'(by omega)) hvv_Bu hw_nC hw_s ht_mem ?_).2
          rw [htc_mid r hr1 (by omega)]
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
      refine ⟨hfull_eq, hfull_len, by omega, hfull_nd, hfull_adj, hfull_get, ?_, ?_⟩
      · intro r hr
        rw [htc_mid r hr (by omega)]
        exact htag_tet_one hvv_C2 hvv_ne_vu
          (hwc_side _ (List.getElem_mem (Nat.lt_of_succ_lt hr))).1
          (hwc_side _ (List.getElem_mem hr)).1
      · intro hL
        have hwL : wc.length - 1 < wc.length := by omega
        rw [htcL_eq hL hwL]
        exact htag_tet_two
          (Finset.mem_image.mpr ⟨u_other, Finset.mem_univ _, rfl⟩)
          hvv_C2
          (fun h => hu_other_ne_u (hvMap_inj h))
          hvv_ne_vu
          (hwc_side _ (List.getElem_mem hwL)).1

    rcases hFan with ⟨hu_nm, hu_np, hPerm_int⟩ |
      ⟨hu_bdry, hus_mid_int, _, _, hPerm_bdry⟩
    · have hu_int : u ∉ cyc₂_m ∧ u ∉ cyc₂_p := ⟨hu_nm, hu_np⟩
      obtain ⟨_, hEbk_empty⟩ := hIntCase hu_int
      let k := us.length
      have hk3 : 3 ≤ k := hus_len
      let F_int : Fin k → List (Finset (Fin K'.n)) := fun i =>
        let v := us[i.val]'i.isLt
        (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).dropLast
      let cyc_raw := (List.finRange k).flatMap F_int
      have hArrow_i : ∀ i : Fin k,
          (us[i.val]'i.isLt, us[(i.val + 1) % k]'(Nat.mod_lt _ (by omega))) ∈ combLinkArrows tris₂ u := by
        intro i
        refine hPerm_int.mem_iff.mpr ?_
        exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      have hPrev_mod : ∀ i : Fin k,
          (((i.val + k - 1) % k) + 1) % k = i.val := by
        intro i
        by_cases hi0 : i.val = 0
        · have h1 : (i.val + k - 1) % k = k - 1 := by
            rw [hi0, Nat.zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1, show k - 1 + 1 = k by omega, Nat.mod_self, hi0]
        · have h1 : (i.val + k - 1) % k = i.val - 1 := by
            rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
      have hArrow_prev : ∀ i : Fin k,
          (us[(i.val + k - 1) % k]'(Nat.mod_lt _ (by omega)), us[i.val]'i.isLt) ∈ combLinkArrows tris₂ u := by
        intro i
        let ip : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
        have h := hArrow_i ip
        have hidx : (ip.val + 1) % k = i.val := hPrev_mod i
        simpa [ip, hidx] using h
      have hBlk_i : ∀ i : Fin k,
          2 ≤ (F_int i).length ∧
          (F_int i).Nodup ∧
          AdjList Rel (F_int i) ∧
          (∀ h0 : 0 < (F_int i).length, ∀ ht0 : 0 < (tChainInt (us[i.val]'i.isLt)).length,
            (F_int i)[0]'h0 = zhTetFinset ((tChainInt (us[i.val]'i.isLt))[0]'ht0)) ∧
          (∀ hL : (F_int i).length - 1 < (F_int i).length,
            ∀ hwL : (wChainInt (us[i.val]'i.isLt)).length - 1 < (wChainInt (us[i.val]'i.isLt)).length,
            (F_int i)[(F_int i).length - 1]'hL =
              {vMap u, vMap (us[i.val]'i.isLt),
                (wChainInt (us[i.val]'i.isLt))[(wChainInt (us[i.val]'i.isLt)).length - 1]'hwL}) ∧
          (∀ s ∈ F_int i,
            tagC2 s = {vMap (us[(i.val + k - 1) % k]'(Nat.mod_lt _ (by omega))), vMap (us[i.val]'i.isLt)} ∨
            tagC2 s = {vMap (us[i.val]'i.isLt)}) := by
        intro i
        have hp := hIntBlock_props (us[i.val]'i.isLt)
          (us[(i.val + k - 1) % k]'(Nat.mod_lt _ (by omega)))
          (List.getElem_mem i.isLt) (hArrow_prev i)
          (hIntGiven hu_int _ (List.getElem_mem i.isLt))
        exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
      have hSeam_cyc : ∀ i : Fin k,
          ∀ hA : 0 < (F_int i).length,
          ∀ hB : 0 < (F_int ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).length,
          Rel ((F_int i)[(F_int i).length - 1]'(Nat.sub_lt hA Nat.one_pos))
            ((F_int ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)[0]'hB) := by
        intro i hA hB
        let inext : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
        let va := us[i.val]'i.isLt
        let vc := us[inext.val]'inext.isLt
        have hCa := hIntGiven hu_int va (List.getElem_mem i.isLt)
        have hCc := hIntGiven hu_int vc (List.getElem_mem inext.isLt)
        have hLa : (tChainInt va).length - 1 < (tChainInt va).length := by
          have := hCa.2.2.2.1; omega
        have hwLa : (wChainInt va).length - 1 < (wChainInt va).length := by
          have := hCa.2.2.2.1; have := hCa.2.2.2.2.1; omega
        have h0c : 0 < (tChainInt vc).length := by
          have := hCc.2.2.2.1; omega
        obtain ⟨_, hsub_c, htc0_mem⟩ := hSeam_int_int va vc (hArrow_i i) hCa hCc hLa hwLa h0c
        rw [(hBlk_i i).2.2.2.2.1 (Nat.sub_lt hA Nat.one_pos) hwLa,
          (hBlk_i inext).2.2.2.1 hB h0c]
        have hva_Bu : vMap va ∈ B_u :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨va, List.getElem_mem i.isLt, rfl⟩)
        rcases hCa.2.2.2.2.2.2.2.1 _ (List.getElem_mem hwLa) with ⟨hw_nC, hw_s⟩
        exact (hRel_34 (vMap va) ((wChainInt va)[(wChainInt va).length - 1]'hwLa)
          ((tChainInt vc)[0]'h0c) hva_Bu hw_nC hw_s htc0_mem hsub_c).1
      have hBlocks_fin : ∀ i ∈ List.finRange k, 0 < (F_int i).length ∧ AdjList Rel (F_int i) := by
        intro i _
        exact ⟨by have := (hBlk_i i).1; omega, (hBlk_i i).2.2.1⟩
      obtain ⟨hraw_adj, hraw_ends⟩ := hAdj_flatMap (List.finRange k) F_int hBlocks_fin (by
        intro idx hidx hA hB
        have hlen_fr : (List.finRange k).length = k := List.length_finRange
        let i_fin : Fin k := ⟨idx, Nat.lt_of_succ_lt (hlen_fr ▸ hidx)⟩
        have hmod : (idx + 1) % k = idx + 1 := Nat.mod_eq_of_lt (hlen_fr ▸ hidx)
        have h0_eq : (List.finRange k)[idx]'(Nat.lt_of_succ_lt hidx) = i_fin := by simp [i_fin]
        have h1_eq : (List.finRange k)[idx + 1]'hidx = ⟨(i_fin.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
          ext; simp [i_fin, hmod]
        have hsc := hSeam_cyc i_fin (h0_eq ▸ hA) (h1_eq ▸ hB)
        simpa [h0_eq, h1_eq] using hsc)
      obtain ⟨hraw_pos, hraw_first, hraw_last⟩ := hraw_ends (by simp; omega)
      have hraw_len3 : 3 ≤ cyc_raw.length := by
        have h0_mem : (⟨0, by omega⟩ : Fin k) ∈ List.finRange k := List.mem_finRange _
        have h1_mem : (⟨1, by omega⟩ : Fin k) ∈ List.finRange k := List.mem_finRange _
        rcases h : List.finRange k with _ | ⟨i0, _ | ⟨i1, tl⟩⟩
        · have := congrArg List.length h; simp at this; omega
        · have := congrArg List.length h; simp at this; omega
        · dsimp only [cyc_raw]
          rw [h, List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
          have := (hBlk_i i0).1
          have := (hBlk_i i1).1
          omega
      have hraw_close : Rel (cyc_raw[cyc_raw.length - 1]'(by omega)) (cyc_raw[0]'(by omega)) := by
        rw [hraw_last, hraw_first]
        have hlast_fr : (List.finRange k)[(List.finRange k).length - 1]'(by simp; omega) =
            ⟨k - 1, by omega⟩ := by ext; simp
        have hfirst_fr : (List.finRange k)[0]'(by simp; omega) = ⟨0, by omega⟩ := by ext; simp
        have hmod : ((k - 1) + 1) % k = 0 := by
          rw [show k - 1 + 1 = k by omega, Nat.mod_self]
        have hsc := hSeam_cyc ⟨k - 1, by omega⟩
          (by have := (hBlk_i ⟨k - 1, by omega⟩).1; omega)
          (by simp only [hmod]; have := (hBlk_i ⟨0, by omega⟩).1; omega)
        simpa [hlast_fr, hfirst_fr, hmod] using hsc
      have hraw_nd : cyc_raw.Nodup := by
        dsimp only [cyc_raw]
        rw [List.nodup_flatMap]
        refine ⟨fun i _ => (hBlk_i i).2.1, ?_⟩
        rw [List.pairwise_iff_getElem]
        intro a_i c_i ha hc hlt s hsa hsc
        have hfa : (List.finRange k)[a_i]'ha = ⟨a_i, by simpa using ha⟩ := by ext; simp
        have hfc : (List.finRange k)[c_i]'hc = ⟨c_i, by simpa using hc⟩ := by ext; simp
        rw [hfa] at hsa; rw [hfc] at hsc
        have ha_k : a_i < k := by simpa using ha
        have hc_k : c_i < k := by simpa using hc
        let ia : Fin k := ⟨a_i, ha_k⟩
        let ic : Fin k := ⟨c_i, hc_k⟩
        have hprev_val : ∀ m : Fin k,
            (m.val + k - 1) % k = if m.val = 0 then k - 1 else m.val - 1 := by
          intro m
          split_ifs with hm0
          · rw [hm0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          · rw [show m.val + k - 1 = (m.val - 1) + k by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
        have hus_inj : ∀ {m₁ m₂ : ℕ} {hm₁ : m₁ < us.length} {hm₂ : m₂ < us.length},
            vMap (us[m₁]'hm₁) = vMap (us[m₂]'hm₂) → m₁ = m₂ :=
          fun heq => (hus_nodup.getElem_inj_iff).mp (hvMap_inj heq)
        have hpa_ne : ((ia.val + k - 1) % k) ≠ ia.val := by rw [hprev_val ia]; split_ifs <;> omega
        have hpc_ne : ((ic.val + k - 1) % k) ≠ ic.val := by rw [hprev_val ic]; split_ifs <;> omega
        have hc2_a : ({vMap (us[(ia.val + k - 1) % k]'(Nat.mod_lt _ (by omega))),
            vMap (us[ia.val]'ia.isLt)} : Finset (Fin K'.n)).card = 2 :=
          Finset.card_pair (fun h => hpa_ne (hus_inj h))
        have hc2_c : ({vMap (us[(ic.val + k - 1) % k]'(Nat.mod_lt _ (by omega))),
            vMap (us[ic.val]'ic.isLt)} : Finset (Fin K'.n)).card = 2 :=
          Finset.card_pair (fun h => hpc_ne (hus_inj h))
        rcases (hBlk_i ia).2.2.2.2.2 s hsa with hta2 | hta1 <;>
          rcases (hBlk_i ic).2.2.2.2.2 s hsc with htc2 | htc1
        · have hpair_eq := hta2.symm.trans htc2
          have hm1 : vMap (us[ia.val]'ia.isLt) ∈
              ({vMap (us[(ic.val + k - 1) % k]'(Nat.mod_lt _ (by omega))),
                vMap (us[ic.val]'ic.isLt)} : Finset (Fin K'.n)) := by rw [← hpair_eq]; simp
          have hm2 : vMap (us[(ia.val + k - 1) % k]'(Nat.mod_lt _ (by omega))) ∈
              ({vMap (us[(ic.val + k - 1) % k]'(Nat.mod_lt _ (by omega))),
                vMap (us[ic.val]'ic.isLt)} : Finset (Fin K'.n)) := by rw [← hpair_eq]; simp
          rcases Finset.mem_insert.mp hm1 with h1 | h1
          · have he1 : ia.val = (ic.val + k - 1) % k := hus_inj h1
            rcases Finset.mem_insert.mp hm2 with h2 | h2
            · have he2 : (ia.val + k - 1) % k = (ic.val + k - 1) % k := hus_inj h2
              rw [hprev_val ia, hprev_val ic] at he2; rw [hprev_val ic] at he1
              split_ifs at he1 he2 <;> omega
            · have he2 : (ia.val + k - 1) % k = ic.val :=
                hus_inj (Finset.mem_singleton.mp h2)
              rw [hprev_val ic] at he1; rw [hprev_val ia] at he2
              split_ifs at he1 he2 <;> omega
          · have he1 : ia.val = ic.val := hus_inj (Finset.mem_singleton.mp h1)
            dsimp only [ia, ic] at he1; omega
        · have hpair_eq := hta2.symm.trans htc1
          have := congrArg Finset.card hpair_eq
          rw [hc2_a, Finset.card_singleton] at this; omega
        · have hpair_eq := hta1.symm.trans htc2
          have := congrArg Finset.card hpair_eq
          rw [Finset.card_singleton, hc2_c] at this; omega
        · have hpair_eq := hta1.symm.trans htc1
          have he1 : ia.val = ic.val :=
            hus_inj (Finset.singleton_injective hpair_eq)
          dsimp only [ia, ic] at he1; omega
      have hraw_cover : ∀ q : Fin N, (∃ e ∈ surf2BdryEdges N L_lid, q ∈ e) →
          cut2cldSimpOf K' q ∈ cyc_raw := by
        rintro q ⟨e_lid, he_bdry, hq_e⟩
        rcases (hBdry_lid_iff e_lid).mp he_bdry with
          ⟨j₁, j₂, e, w, he_bk, _, _, _, _⟩ |
          ⟨j₂, j₃, t, y, w, ht_mem, hy_Bu, hw_int, hyw_sub, hj₂_eq, hj₃_eq, rfl⟩
        · exfalso
          have he_empty : e ∈ (∅ : Finset (Finset (Fin K'.n))) := hEbk_empty ▸ he_bk
          exact Finset.notMem_empty e he_empty
        · have hy_map : y ∈ us.map vMap := List.mem_toFinset.mp hy_Bu
          obtain ⟨v_y, hvy_us, rfl⟩ := List.mem_map.mp hy_map
          obtain ⟨m, hm_lt, rfl⟩ := List.getElem_of_mem hvy_us
          let im : Fin k := ⟨m, hm_lt⟩
          have hChain := hIntGiven hu_int (us[m]'hm_lt) (List.getElem_mem hm_lt)
          rcases (hVint_iff w).mp hw_int with ⟨hw_nC, hw_side, _⟩
          have ht_in_tc : t ∈ tChainInt (us[m]'hm_lt) := by
            refine (hChain.2.2.2.2.2.2.2.2.1 t).mp ⟨ht_mem, ?_, w,
              Finset.mem_sdiff.mpr ⟨hyw_sub (by simp), hw_nC⟩, hw_side⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzy
            · exact hyw_sub (by simp)
            · rw [Finset.mem_singleton.mp hzy]; exact hyw_sub (by simp)
          obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem ht_in_tc
          have hBeq := (hIntBlock_props (us[m]'hm_lt)
            (us[(m + k - 1) % k]'(Nat.mod_lt _ (by omega)))
            (List.getElem_mem hm_lt) (hArrow_prev im) hChain).1
          rcases Finset.mem_insert.mp hq_e with rfl | hq3
          · rw [hj₂_eq]
            have hw_in_wc : w ∈ wChainInt (us[m]'hm_lt) := by
              by_cases hidx0 : idx = 0
              · obtain ⟨τ_R, hτ_R, _, hdir_vu, _⟩ := hArrow_unpack (hArrow_prev im)
                have hw0_lt : 0 < (wChainInt (us[m]'hm_lt)).length := by
                  have := hChain.2.2.2.1; have := hChain.2.2.2.2.1; omega
                have hteq := hChain.2.2.2.2.2.2.2.2.2.1 τ_R hτ_R hdir_vu (by omega) hw0_lt
                have hw_mem : w ∈ zhTetFinset ((tChainInt (us[m]'hm_lt))[0]'(by omega)) := by
                  simpa [hidx0] using hyw_sub (by simp)
                rw [hteq] at hw_mem
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
                rcases hw_mem with rfl | rfl | rfl | rfl
                · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                · exact List.getElem_mem hw0_lt
              · by_cases hidx_mid : idx < (wChainInt (us[m]'hm_lt)).length
                · have hr' : (idx - 1) + 1 < (wChainInt (us[m]'hm_lt)).length := by omega
                  have hteq := hChain.2.2.2.2.2.2.2.2.2.2.1 (idx - 1) hr' (by omega)
                  have hw_mem : w ∈ zhTetFinset ((tChainInt (us[m]'hm_lt))[(idx - 1) + 1]'(by omega)) := by
                    simpa [show idx - 1 + 1 = idx by omega] using hyw_sub (by simp)
                  rw [hteq] at hw_mem
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
                  rcases hw_mem with rfl | rfl | rfl | rfl
                  · exact False.elim (hw_nC hvu_mem_C2)
                  · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                  · exact List.getElem_mem (Nat.lt_of_succ_lt hr')
                  · exact List.getElem_mem hr'
                · have hidx_last : idx = (tChainInt (us[m]'hm_lt)).length - 1 := by
                    have := hChain.2.2.2.2.1; omega
                  obtain ⟨τ_L, hτ_L, hdir_uv, _, _⟩ := hArrow_unpack (hArrow_i im)
                  have hwL_lt : (wChainInt (us[m]'hm_lt)).length - 1 < (wChainInt (us[m]'hm_lt)).length := by
                    have := hChain.2.2.2.1; have := hChain.2.2.2.2.1; omega
                  have hteq := hChain.2.2.2.2.2.2.2.2.2.2.2 τ_L hτ_L hdir_uv (by omega) hwL_lt
                  have hw_mem : w ∈ zhTetFinset ((tChainInt (us[m]'hm_lt))[(tChainInt (us[m]'hm_lt)).length - 1]'(by omega)) := by
                    simpa [hidx_last] using hyw_sub (by simp)
                  rw [hteq] at hw_mem
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
                  rcases hw_mem with rfl | rfl | rfl | rfl
                  · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                  · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                  · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                  · exact List.getElem_mem hwL_lt
            obtain ⟨rw_idx, hrw_lt, rfl⟩ := List.getElem_of_mem hw_in_wc
            dsimp only [cyc_raw]
            refine List.mem_flatMap.mpr ⟨im, List.mem_finRange im, ?_⟩
            dsimp only [F_int, im]
            rw [hBeq]
            exact List.mem_flatMap.mpr ⟨⟨rw_idx, hrw_lt⟩, List.mem_finRange _, by simp⟩
          · rw [Finset.mem_singleton.mp hq3, hj₃_eq]
            by_cases hidx_wc : idx < (wChainInt (us[m]'hm_lt)).length
            · dsimp only [cyc_raw]
              refine List.mem_flatMap.mpr ⟨im, List.mem_finRange im, ?_⟩
              dsimp only [F_int, im]
              rw [hBeq]
              exact List.mem_flatMap.mpr ⟨⟨idx, hidx_wc⟩, List.mem_finRange _, by simp⟩
            · have hidx_last : idx = (tChainInt (us[m]'hm_lt)).length - 1 := by
                have := hChain.2.2.2.2.1; omega
              let inext : Fin k := ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩
              have hChain_next := hIntGiven hu_int (us[inext.val]'inext.isLt) (List.getElem_mem inext.isLt)
              have hwLa : (wChainInt (us[m]'hm_lt)).length - 1 < (wChainInt (us[m]'hm_lt)).length := by
                have := hChain.2.2.2.1; have := hChain.2.2.2.2.1; omega
              have h0c : 0 < (tChainInt (us[inext.val]'inext.isLt)).length := by
                have := hChain_next.2.2.2.1; omega
              obtain ⟨htet_eq, _, _⟩ := hSeam_int_int (us[m]'hm_lt) (us[inext.val]'inext.isLt)
                (hArrow_i im) hChain hChain_next (by omega) hwLa h0c
              have hcur : zhTetFinset ((tChainInt (us[m]'hm_lt))[idx]'hidx_lt) =
                  zhTetFinset ((tChainInt (us[inext.val]'inext.isLt))[0]'h0c) := by
                simpa [hidx_last] using htet_eq
              rw [hcur, ← (hBlk_i inext).2.2.2.1 (by have := (hBlk_i inext).1; omega) h0c]
              dsimp only [cyc_raw]
              exact List.mem_flatMap.mpr ⟨inext, List.mem_finRange inext, List.getElem_mem _⟩
      obtain ⟨cyc_lid, hmap_eq, hWalk, hNe, hConn⟩ :=
        hFinish_from_raw cyc_raw hraw_len3 hraw_nd hraw_adj hraw_close hraw_cover
      exact ⟨cyc_lid, hWalk, hNe, hConn, fun _ => hmap_eq,
        fun _ _ _ hub _ => False.elim (hub.elim hu_nm hu_np)⟩
    · have h0 : 0 < us.length := by omega
      have hL : us.length - 1 < us.length := by omega
      let k := us.length - 1
      have hk_def : k = us.length - 1 := rfl
      have hk2 : 2 ≤ k := by omega
      let u_0 := us[0]'h0
      let u_k := us[k]'hL
      obtain ⟨hIntMid_given, hBdry0_given, hBdryL_given⟩ := hBdryGiven hu_bdry
      have hIntMid_nat : ∀ (m : ℕ) (hm : m < us.length), m ≠ 0 → m ≠ us.length - 1 →
          IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u (us[m]'hm) b
            (tChainInt (us[m]'hm)) (wChainInt (us[m]'hm)) :=
        fun m hm h1 h2 => hIntMid_given ⟨m, hm⟩ h1 h2
      have hChain0 : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u u_0 b
          (tChainBdry u_0) (wChainBdry u_0) := hBdry0_given h0
      have hChaink : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u u_k b
          (tChainBdry u_k) (wChainBdry u_k) := by
        dsimp only [u_k, k]
        exact hBdryL_given hL
      obtain ⟨bChain₀, hbChain₀, hbChain₀_uniq⟩ := hArcUniq hu_bdry h0 hL
      rcases hbChain₀ with ⟨hb_len, hb_nd, hb_side, hb_face0, hb_faceL, hb_facer, hb_iff⟩
      have hb0 : 0 < bChain₀.length := by omega
      have hbL : bChain₀.length - 1 < bChain₀.length := by omega
      let rev := bChain₀.reverse
      let M_b := rev.length
      have hMb_eq : M_b = bChain₀.length := List.length_reverse
      have hMb_pos : 1 ≤ M_b := by omega
      have hus_inj : ∀ (m₁ m₂ : ℕ) (hm₁ : m₁ < us.length) (hm₂ : m₂ < us.length),
          vMap (us[m₁]'hm₁) = vMap (us[m₂]'hm₂) → m₁ = m₂ := by
        intro m₁ m₂ hm₁ hm₂ heq
        exact (hus_nodup.getElem_inj_iff).mp (hvMap_inj heq)
      have hArrow_bdry : ∀ (i : ℕ) (hi : i < k),
          (us[i]'(by omega), us[i + 1]'(by omega)) ∈ combLinkArrows tris₂ u := by
        intro i hi
        refine hPerm_bdry.mem_iff.mpr ?_
        exact List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
      have hRel_23 : ∀ (e : Finset (Fin K'.n)) (w : Fin K'.n),
          e ∈ E_bdryK → w ∈ e → w ∈ V_int →
          Rel {vMap u, w} (insert (vMap u) e) ∧ Rel (insert (vMap u) e) {vMap u, w} := by
        intro e w he_bk hw_e hw_int
        have he_D : e ∈ E_D := ((hEbk_mem e).mp he_bk).1
        rcases (Finset.mem_filter.mp he_D).2.2 with ⟨f, hf_Db, hef⟩
        have hf' : f ∈ cut2clHemiTris K' h' c₁ vMap u b := hf_Db
        dsimp only [cut2clHemiTris] at hf'
        rcases List.mem_map.mp hf' with ⟨t, ht_filt, rfl⟩
        have ht_mem : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
        have hvu_t : vMap u ∈ zhTetFinset t := by
          have hd := (List.mem_filter.mp ht_filt).2
          classical exact (of_decide_eq_true hd).1
        have hins_f : insert (vMap u) (zhTetFinset t \ {vMap u}) = zhTetFinset t := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hvu_t]
        have hs1 : ({vMap u, w} : Finset (Fin K'.n)) ∈ cut2cSdFinset K' := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨vMap u, by simp⟩, t, ht_mem, ?_⟩
          rw [← hins_f]
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzw
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hzw]
            exact Finset.mem_insert_of_mem (hef hw_e)
        have hs2 : insert (vMap u) e ∈ cut2cSdFinset K' := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨vMap u, by simp⟩, t, ht_mem, ?_⟩
          rw [← hins_f]
          exact Finset.insert_subset_insert (vMap u) hef
        have hbdry : ({jOf {vMap u, w} hs1, jOf (insert (vMap u) e) hs2} : Finset (Fin N)) ∈
            surf2BdryEdges N L_lid :=
          (hBdry_lid_iff _).mpr (Or.inl ⟨_, _, e, w, he_bk, Finset.mem_inter.mpr ⟨hw_e, hw_int⟩,
            hjOf_simp _ _, hjOf_simp _ _, rfl⟩)
        exact ⟨⟨hs1, hs2, hbdry⟩, hRel_symm _ _ ⟨hs1, hs2, hbdry⟩⟩
      have hBdryFace_to_Ebk : ∀ (x w : Fin K'.n),
          w ∈ bChain₀ → x ≠ vMap u → x ≠ w → K'.isBdryFace {vMap u, x, w} →
          ({x, w} : Finset (Fin K'.n)) ∈ E_bdryK ∧ w ∈ V_int := by
        intro x w hw_b hx_ne_vu hx_ne_w hbdryF
        rcases hb_side w hw_b with ⟨hw_nC, hw_s⟩
        have hne_nil : K'.tets.filter (fun t =>
            decide (({vMap u, x, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t)) ≠ [] := by
          intro hnil; have h1 := hbdryF.2; rw [hnil] at h1; simp at h1
        obtain ⟨t, ht_filt⟩ := List.exists_mem_of_ne_nil _ hne_nil
        have ht_mem : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
        have hsub_t : ({vMap u, x, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t :=
          of_decide_eq_true (List.mem_filter.mp ht_filt).2
        have hvu_t : vMap u ∈ zhTetFinset t := hsub_t (by simp)
        have hw_tC : w ∈ zhTetFinset t \ C'₂ := Finset.mem_sdiff.mpr ⟨hsub_t (by simp), hw_nC⟩
        have hf_Db : zhTetFinset t \ {vMap u} ∈ D_b :=
          ((hTet_iff t ht_mem).mp ⟨hvu_t, w, hw_tC, hw_s⟩).2
        have hw_ne_vu : w ≠ vMap u := fun h => hw_nC (h ▸ hvu_mem_C2)
        have hxw_sub_f : ({x, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t \ {vMap u} := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzw
          · exact Finset.mem_sdiff.mpr ⟨hsub_t (by simp), Finset.notMem_singleton.mpr hx_ne_vu⟩
          · rw [Finset.mem_singleton.mp hzw]
            exact Finset.mem_sdiff.mpr ⟨hsub_t (by simp), Finset.notMem_singleton.mpr hw_ne_vu⟩
        have hxw_ED : ({x, w} : Finset (Fin K'.n)) ∈ E_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hx_ne_w,
            zhTetFinset t \ {vMap u}, hf_Db, hxw_sub_f⟩
        have hw_not_Bu : w ∉ B_u := fun h => hw_nC (hBu_sub_C2 h)
        have hw_int : w ∈ V_int :=
          Finset.mem_sdiff.mpr ⟨hf_sub_VD _ hf_Db (hxw_sub_f (by simp)), hw_not_Bu⟩
        exact ⟨(hEbk_mem {x, w}).mpr ⟨hxw_ED, fun hsub => hw_not_Bu (hsub (by simp)), hbdryF⟩, hw_int⟩

      have hw0_pos : 0 < (wChainBdry u_0).length := by
        have := hChain0.1; have := hChain0.2.1; omega
      have hwk_pos : 0 < (wChainBdry u_k).length := by
        have := hChaink.1; have := hChaink.2.1; omega
      have hPin0 : (wChainBdry u_0)[0]'hw0_pos = bChain₀[0]'hb0 := by
        let w0 := (wChainBdry u_0)[0]'hw0_pos
        rcases hChain0.2.2.2.2.1 w0 (List.getElem_mem hw0_pos) with ⟨hw0_nC, hw0_s⟩
        have hbdryF := hChain0.2.2.2.2.2.2.1 hw0_pos
        have hv0_C2 : vMap u_0 ∈ C'₂ := Finset.mem_image.mpr ⟨u_0, Finset.mem_univ _, rfl⟩
        have hv0_ne_vu : vMap u_0 ≠ vMap u :=
          fun h => hu_not_us (hvMap_inj h.symm ▸ List.getElem_mem h0)
        rcases (hb_iff {vMap u, vMap u_0, w0}).mp
          ⟨hbdryF, by simp, w0, Finset.mem_sdiff.mpr ⟨by simp, hw0_nC⟩, hw0_s⟩ with
          ⟨_, heq0⟩ | ⟨_, heqL⟩ | ⟨r, hr, heqr⟩
        · have hm : w0 ∈ ({vMap u, vMap u_0, bChain₀[0]'hb0} : Finset (Fin K'.n)) := by
            rw [← heq0]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3
          · exact False.elim (hw0_nC (h1 ▸ hvu_mem_C2))
          · exact False.elim (hw0_nC (h2 ▸ hv0_C2))
          · exact h3
        · exfalso
          have hm : vMap u_0 ∈ ({vMap u, vMap u_k, bChain₀[bChain₀.length - 1]'hbL} : Finset (Fin K'.n)) := by
            rw [← heqL]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3
          · exact hv0_ne_vu h1
          · have := hus_inj 0 k h0 hL h2; omega
          · exact (hb_side _ (List.getElem_mem hbL)).1 (h3 ▸ hv0_C2)
        · exfalso
          have hm : vMap u_0 ∈ ({vMap u, bChain₀[r]'(Nat.lt_of_succ_lt hr), bChain₀[r + 1]'hr} : Finset (Fin K'.n)) := by
            rw [← heqr]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3
          · exact hv0_ne_vu h1
          · exact (hb_side _ (List.getElem_mem (Nat.lt_of_succ_lt hr))).1 (h2 ▸ hv0_C2)
          · exact (hb_side _ (List.getElem_mem hr)).1 (h3 ▸ hv0_C2)
      have hPink : (wChainBdry u_k)[0]'hwk_pos = bChain₀[bChain₀.length - 1]'hbL := by
        let wk := (wChainBdry u_k)[0]'hwk_pos
        rcases hChaink.2.2.2.2.1 wk (List.getElem_mem hwk_pos) with ⟨hwk_nC, hwk_s⟩
        have hbdryF := hChaink.2.2.2.2.2.2.1 hwk_pos
        have hvk_C2 : vMap u_k ∈ C'₂ := Finset.mem_image.mpr ⟨u_k, Finset.mem_univ _, rfl⟩
        have hvk_ne_vu : vMap u_k ≠ vMap u :=
          fun h => hu_not_us (hvMap_inj h.symm ▸ List.getElem_mem hL)
        rcases (hb_iff {vMap u, vMap u_k, wk}).mp
          ⟨hbdryF, by simp, wk, Finset.mem_sdiff.mpr ⟨by simp, hwk_nC⟩, hwk_s⟩ with
          ⟨_, heq0⟩ | ⟨_, heqL⟩ | ⟨r, hr, heqr⟩
        · exfalso
          have hm : vMap u_k ∈ ({vMap u, vMap u_0, bChain₀[0]'hb0} : Finset (Fin K'.n)) := by
            rw [← heq0]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3
          · exact hvk_ne_vu h1
          · have := hus_inj k 0 hL h0 h2; omega
          · exact (hb_side _ (List.getElem_mem hb0)).1 (h3 ▸ hvk_C2)
        · have hm : wk ∈ ({vMap u, vMap u_k, bChain₀[bChain₀.length - 1]'hbL} : Finset (Fin K'.n)) := by
            rw [← heqL]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3
          · exact False.elim (hwk_nC (h1 ▸ hvu_mem_C2))
          · exact False.elim (hwk_nC (h2 ▸ hvk_C2))
          · exact h3
        · exfalso
          have hm : vMap u_k ∈ ({vMap u, bChain₀[r]'(Nat.lt_of_succ_lt hr), bChain₀[r + 1]'hr} : Finset (Fin K'.n)) := by
            rw [← heqr]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3
          · exact hvk_ne_vu h1
          · exact (hb_side _ (List.getElem_mem (Nat.lt_of_succ_lt hr))).1 (h2 ▸ hvk_C2)
          · exact (hb_side _ (List.getElem_mem hr)).1 (h3 ▸ hvk_C2)

      let full₀ := cut2cBdryEdgeRimSimps (vMap u) (vMap u_0) (tChainBdry u_0) (wChainBdry u_0)
      let P₁ := full₀.dropLast
      let M_int := us.length - 2
      have hMint_def : M_int = us.length - 2 := rfl
      have hMint_pos : 1 ≤ M_int := by omega
      let F_mid : Fin M_int → List (Finset (Fin K'.n)) := fun i =>
        let v := us[i.val + 1]'(by omega)
        (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).dropLast
      let P₂ := (List.finRange M_int).flatMap F_mid
      let full_k := cut2cBdryEdgeRimSimps (vMap u) (vMap u_k) (tChainBdry u_k) (wChainBdry u_k)
      let P₃ := full_k.reverse
      let P₄ := cut2cBdryArcRimSimps (vMap u) bChain₀
      let cyc_raw := P₁ ++ P₂ ++ P₃ ++ P₄

      have hFull0_props := hBdryBlock_props u_0 (us[1]'(by omega))
        (List.getElem_mem h0) (Or.inl (hArrow_bdry 0 (by omega))) hChain0
      obtain ⟨hfull0_eq, hfull0_len, hfull0_len2, hfull0_nd, hfull0_adj, hfull0_get, hfull0_tag_mid, _⟩ :=
        hFull0_props
      have hfull0_len' : full₀.length = 2 * (wChainBdry u_0).length := hfull0_len
      have hP1_len : P₁.length = 2 * (wChainBdry u_0).length - 1 := by
        dsimp only [P₁]; rw [List.length_dropLast, hfull0_len]
      have hP1_pos : 1 ≤ P₁.length := by omega
      have hP1_nd : P₁.Nodup := by
        rw [List.nodup_iff_injective_get]
        intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
        have h1 : full₀[i₁]'(by dsimp only [P₁] at hi₁; rw [List.length_dropLast] at hi₁; omega) =
            full₀[i₂]'(by dsimp only [P₁] at hi₂; rw [List.length_dropLast] at hi₂; omega) := by
          simpa [P₁, List.getElem_dropLast] using heq
        exact Fin.ext ((hfull0_nd.getElem_inj_iff).mp h1)
      have hP1_adj : AdjList Rel P₁ := hAdj_dropLast hfull0_adj
      have hP1_first : P₁[0]'(by omega) = {vMap u, vMap u_0, (wChainBdry u_0)[0]'hw0_pos} := by
        dsimp only [P₁]
        rw [List.getElem_dropLast]
        exact (hfull0_get 0 hw0_pos).1
      have hw0L_lt : (wChainBdry u_0).length - 1 < (wChainBdry u_0).length := by omega
      have hP1_last : P₁[P₁.length - 1]'(by omega) =
          {vMap u, vMap u_0, (wChainBdry u_0)[(wChainBdry u_0).length - 1]'hw0L_lt} := by
        dsimp only [P₁]
        rw [List.getElem_dropLast]
        have hL_f0 : full₀[2 * ((wChainBdry u_0).length - 1)]'(by omega) =
            {vMap u, vMap u_0, (wChainBdry u_0)[(wChainBdry u_0).length - 1]'hw0L_lt} :=
          (hfull0_get ((wChainBdry u_0).length - 1) hw0L_lt).1
        have hidx : full₀.dropLast.length - 1 = 2 * ((wChainBdry u_0).length - 1) := by
          rw [List.length_dropLast]; omega
        simp only [hidx]
        exact hL_f0
      have hP1_tags : ∀ s ∈ P₁, tagC2 s = {vMap u_0} := by
        intro s hs
        obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
        have hp_f : p < full₀.length - 1 := by simpa [P₁, List.length_dropLast] using hp
        have hget_eq : P₁[p]'hp = full₀[p]'(by omega) := by
          dsimp only [P₁]; rw [List.getElem_dropLast]
        rw [hget_eq]
        by_cases hpar : p % 2 = 0
        · obtain ⟨r, rfl⟩ : ∃ r, p = 2 * r := ⟨p / 2, by omega⟩
          have hp_wc : r < (wChainBdry u_0).length := by omega
          have heq : full₀[2 * r]'(by omega) = {vMap u, vMap u_0, (wChainBdry u_0)[r]'hp_wc} :=
            (hfull0_get r hp_wc).1
          rw [heq]
          exact htag_one (Finset.mem_image.mpr ⟨u_0, Finset.mem_univ _, rfl⟩)
            (fun h => hu_not_us (hvMap_inj h.symm ▸ List.getElem_mem h0))
            (hChain0.2.2.2.2.1 _ (List.getElem_mem hp_wc)).1
        · obtain ⟨r, rfl⟩ : ∃ r, p = 2 * r + 1 := ⟨p / 2, by omega⟩
          have hp_wc : r < (wChainBdry u_0).length := by omega
          have hr1 : r + 1 < (wChainBdry u_0).length := by omega
          have heq : full₀[2 * r + 1]'(by omega) =
              zhTetFinset ((tChainBdry u_0)[r]'(by have := hChain0.2.1; omega)) :=
            (hfull0_get r hp_wc).2
          rw [heq]
          exact hfull0_tag_mid r hr1

      have hFullk_props := hBdryBlock_props u_k (us[k - 1]'(by omega))
        (List.getElem_mem hL) (Or.inr (by
          have h := hArrow_bdry (k - 1) (by omega)
          simpa [show k - 1 + 1 = k by omega] using h)) hChaink
      obtain ⟨hfullk_eq, hfullk_len, hfullk_len2, hfullk_nd, hfullk_adj, hfullk_get,
        hfullk_tag_mid, hfullk_tag_L⟩ := hFullk_props
      have hfullk_len' : full_k.length = 2 * (wChainBdry u_k).length := hfullk_len
      have hP3_len : P₃.length = 2 * (wChainBdry u_k).length := by
        dsimp only [P₃]; rw [List.length_reverse, hfullk_len]
      have hP3_len2 : 2 ≤ P₃.length := by omega
      have hP3_nd : P₃.Nodup := List.nodup_reverse.mpr hfullk_nd
      have hP3_adj : AdjList Rel P₃ := hAdj_reverse hRel_symm hfullk_adj
      have htkL_lt : (tChainBdry u_k).length - 1 < (tChainBdry u_k).length := by
        have := hChaink.1; omega
      have hwkL_lt : (wChainBdry u_k).length - 1 < (wChainBdry u_k).length := by omega
      have hP3_first : P₃[0]'(by omega) =
          zhTetFinset ((tChainBdry u_k)[(tChainBdry u_k).length - 1]'htkL_lt) := by
        dsimp only [P₃]
        rw [List.getElem_reverse]
        have hidx : full_k.length - 1 - 0 = 2 * ((wChainBdry u_k).length - 1) + 1 := by omega
        have h := (hfullk_get ((wChainBdry u_k).length - 1) hwkL_lt).2
        have htw : (wChainBdry u_k).length - 1 = (tChainBdry u_k).length - 1 := by
          have := hChaink.2.1; omega
        simpa only [hidx, htw] using h
      have hP3_last : P₃[P₃.length - 1]'(by omega) =
          {vMap u, vMap u_k, (wChainBdry u_k)[0]'hwk_pos} := by
        dsimp only [P₃]
        rw [List.getElem_reverse]
        have h0_fk : full_k[0]'(by omega) = {vMap u, vMap u_k, (wChainBdry u_k)[0]'hwk_pos} :=
          (hfullk_get 0 hwk_pos).1
        have hidx : full_k.length - 1 - (full_k.reverse.length - 1) = 0 := by
          rw [List.length_reverse]; omega
        simp only [hidx]
        exact h0_fk
      have hP3_tags : ∀ s ∈ P₃,
          tagC2 s = {vMap (us[k - 1]'(by omega)), vMap u_k} ∨ tagC2 s = {vMap u_k} := by
        intro s hs
        have hs_fk : s ∈ full_k := List.mem_reverse.mp hs
        obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs_fk
        by_cases hpar : p % 2 = 0
        · right
          obtain ⟨r, rfl⟩ : ∃ r, p = 2 * r := ⟨p / 2, by omega⟩
          have hp_wc : r < (wChainBdry u_k).length := by omega
          have heq : full_k[2 * r]'hp = {vMap u, vMap u_k, (wChainBdry u_k)[r]'hp_wc} :=
            (hfullk_get r hp_wc).1
          rw [heq]
          exact htag_one (Finset.mem_image.mpr ⟨u_k, Finset.mem_univ _, rfl⟩)
            (fun h => hu_not_us (hvMap_inj h.symm ▸ List.getElem_mem hL))
            (hChaink.2.2.2.2.1 _ (List.getElem_mem hp_wc)).1
        · obtain ⟨r, rfl⟩ : ∃ r, p = 2 * r + 1 := ⟨p / 2, by omega⟩
          have hp_wc : r < (wChainBdry u_k).length := by omega
          have heq : full_k[2 * r + 1]'hp =
              zhTetFinset ((tChainBdry u_k)[r]'(by have := hChaink.2.1; omega)) :=
            (hfullk_get r hp_wc).2
          rw [heq]
          by_cases hr1 : r + 1 < (wChainBdry u_k).length
          · right; exact hfullk_tag_mid r hr1
          · left
            have hlast : r = (tChainBdry u_k).length - 1 := by
              have := hChaink.2.1; omega
            simpa only [hlast] using hfullk_tag_L htkL_lt

      have hBlk_mid : ∀ i : Fin M_int,
          2 ≤ (F_mid i).length ∧
          (F_mid i).Nodup ∧
          AdjList Rel (F_mid i) ∧
          (∀ h0_m : 0 < (F_mid i).length, ∀ ht0 : 0 < (tChainInt (us[i.val + 1]'(by omega))).length,
            (F_mid i)[0]'h0_m = zhTetFinset ((tChainInt (us[i.val + 1]'(by omega)))[0]'ht0)) ∧
          (∀ hL_m : (F_mid i).length - 1 < (F_mid i).length,
            ∀ hwL : (wChainInt (us[i.val + 1]'(by omega))).length - 1 <
              (wChainInt (us[i.val + 1]'(by omega))).length,
            (F_mid i)[(F_mid i).length - 1]'hL_m =
              {vMap u, vMap (us[i.val + 1]'(by omega)),
                (wChainInt (us[i.val + 1]'(by omega)))[(wChainInt (us[i.val + 1]'(by omega))).length - 1]'hwL}) ∧
          (∀ s ∈ F_mid i,
            tagC2 s = {vMap (us[i.val]'(by omega)), vMap (us[i.val + 1]'(by omega))} ∨
            tagC2 s = {vMap (us[i.val + 1]'(by omega))}) := by
        intro i
        have hChain_m := hIntMid_nat (i.val + 1) (by omega) (by omega) (by omega)
        have hp := hIntBlock_props (us[i.val + 1]'(by omega)) (us[i.val]'(by omega))
          (List.getElem_mem (by omega)) (hArrow_bdry i.val (by omega)) hChain_m
        exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
      have hBlocks_mid : ∀ i ∈ List.finRange M_int, 0 < (F_mid i).length ∧ AdjList Rel (F_mid i) := by
        intro i _
        exact ⟨by have := (hBlk_mid i).1; omega, (hBlk_mid i).2.2.1⟩
      obtain ⟨hP2_adj, hP2_ends⟩ := hAdj_flatMap (List.finRange M_int) F_mid hBlocks_mid (by
        intro idx hidx hA hB
        have hlen_fr : (List.finRange M_int).length = M_int := List.length_finRange
        let ia : Fin M_int := ⟨idx, Nat.lt_of_succ_lt (hlen_fr ▸ hidx)⟩
        let ic : Fin M_int := ⟨idx + 1, hlen_fr ▸ hidx⟩
        have hfa : (List.finRange M_int)[idx]'(Nat.lt_of_succ_lt hidx) = ia := by ext; simp [ia]
        have hfc : (List.finRange M_int)[idx + 1]'hidx = ic := by ext; simp [ic]
        let va := us[idx + 1]'(by omega)
        let vc := us[idx + 2]'(by omega)
        have hCa : IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u va b
            (tChainInt va) (wChainInt va) :=
          hIntMid_nat (idx + 1) (by omega) (by omega) (by omega)
        have hCc : IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u vc b
            (tChainInt vc) (wChainInt vc) :=
          hIntMid_nat (idx + 2) (by omega) (by omega) (by omega)
        have hLa : (tChainInt va).length - 1 < (tChainInt va).length := by have := hCa.2.2.2.1; omega
        have hwLa : (wChainInt va).length - 1 < (wChainInt va).length := by
          have := hCa.2.2.2.1; have := hCa.2.2.2.2.1; omega
        have h0c : 0 < (tChainInt vc).length := by have := hCc.2.2.2.1; omega
        obtain ⟨_, hsub_c, htc0_mem⟩ := hSeam_int_int va vc (hArrow_bdry (idx + 1) (by omega)) hCa hCc hLa hwLa h0c
        have hva_Bu : vMap va ∈ B_u :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨va, List.getElem_mem (by omega), rfl⟩)
        rcases hCa.2.2.2.2.2.2.2.1 _ (List.getElem_mem hwLa) with ⟨hw_nC, hw_s⟩
        have hrel := (hRel_34 (vMap va) ((wChainInt va)[(wChainInt va).length - 1]'hwLa)
          ((tChainInt vc)[0]'h0c) hva_Bu hw_nC hw_s htc0_mem hsub_c).1
        have hlast_ia := (hBlk_mid ia).2.2.2.2.1 (Nat.sub_lt (hfa ▸ hA) Nat.one_pos) hwLa
        have hfirst_ic := (hBlk_mid ic).2.2.2.1 (hfc ▸ hB) h0c
        simpa [hfa, hfc, hlast_ia, hfirst_ic] using hrel)
      obtain ⟨hP2_pos, hP2_first_raw, hP2_last_raw⟩ := hP2_ends (by simp; omega)
      have hP2_len2 : 2 ≤ P₂.length := by
        rcases h : List.finRange M_int with _ | ⟨i0, tl⟩
        · have := congrArg List.length h; simp at this; omega
        · dsimp only [P₂]
          rw [h, List.flatMap_cons, List.length_append]
          have := (hBlk_mid i0).1
          omega
      have ht1_pos : 0 < (tChainInt (us[1]'(by omega))).length := by
        have := (hIntMid_nat 1 (by omega) (by omega) (by omega)).2.2.2.1; omega
      have hP2_first : P₂[0]'hP2_pos = zhTetFinset ((tChainInt (us[1]'(by omega)))[0]'ht1_pos) := by
        have hfr0 : (List.finRange M_int)[0]'(by simp; omega) = ⟨0, by omega⟩ := by ext; simp
        have h := (hBlk_mid ⟨0, by omega⟩).2.2.2.1 (by have := (hBlk_mid ⟨0, by omega⟩).1; omega) ht1_pos
        simpa [P₂, hfr0] using hP2_first_raw.trans (by simpa [hfr0] using h)
      have hwk1_last : (wChainInt (us[k - 1]'(by omega))).length - 1 <
          (wChainInt (us[k - 1]'(by omega))).length := by
        have hC := hIntMid_nat (k - 1) (by omega) (by omega) (by omega)
        have := hC.2.2.2.1; have := hC.2.2.2.2.1; omega
      have hP2_last : P₂[P₂.length - 1]'(Nat.sub_lt hP2_pos Nat.one_pos) =
          {vMap u, vMap (us[k - 1]'(by omega)),
            (wChainInt (us[k - 1]'(by omega)))[(wChainInt (us[k - 1]'(by omega))).length - 1]'hwk1_last} := by
        have hfrL : (List.finRange M_int)[(List.finRange M_int).length - 1]'(by simp; omega) =
            ⟨M_int - 1, by omega⟩ := by ext; simp
        have hidx_eq : M_int - 1 + 1 = k - 1 := by omega
        have h := (hBlk_mid ⟨M_int - 1, by omega⟩).2.2.2.2.1
          (by have := (hBlk_mid ⟨M_int - 1, by omega⟩).1; omega)
          (by simpa [hidx_eq] using hwk1_last)
        have h1 : P₂[P₂.length - 1]'(Nat.sub_lt hP2_pos Nat.one_pos) =
            (F_mid ⟨M_int - 1, by omega⟩)[(F_mid ⟨M_int - 1, by omega⟩).length - 1]'(by
              have := (hBlk_mid ⟨M_int - 1, by omega⟩).1; omega) := by
          simpa [P₂, hfrL] using hP2_last_raw
        rw [h1, h]
        simp [hidx_eq]
      have hP2_nd : P₂.Nodup := by
        dsimp only [P₂]
        rw [List.nodup_flatMap]
        refine ⟨fun i _ => (hBlk_mid i).2.1, ?_⟩
        rw [List.pairwise_iff_getElem]
        intro a_i c_i ha hc hlt s hsa hsc
        have hfa : (List.finRange M_int)[a_i]'ha = ⟨a_i, by simpa using ha⟩ := by ext; simp
        have hfc : (List.finRange M_int)[c_i]'hc = ⟨c_i, by simpa using hc⟩ := by ext; simp
        rw [hfa] at hsa; rw [hfc] at hsc
        let ia : Fin M_int := ⟨a_i, by simpa using ha⟩
        let ic : Fin M_int := ⟨c_i, by simpa using hc⟩
        have hc2_a : ({vMap (us[ia.val]'(by omega)), vMap (us[ia.val + 1]'(by omega))} :
            Finset (Fin K'.n)).card = 2 :=
          Finset.card_pair (fun h => by have := hus_inj ia.val (ia.val + 1) (by omega) (by omega) h; omega)
        have hc2_c : ({vMap (us[ic.val]'(by omega)), vMap (us[ic.val + 1]'(by omega))} :
            Finset (Fin K'.n)).card = 2 :=
          Finset.card_pair (fun h => by have := hus_inj ic.val (ic.val + 1) (by omega) (by omega) h; omega)
        rcases (hBlk_mid ia).2.2.2.2.2 s hsa with hta2 | hta1 <;>
          rcases (hBlk_mid ic).2.2.2.2.2 s hsc with htc2 | htc1
        · have hpair_eq := hta2.symm.trans htc2
          have hm1 : vMap (us[ia.val]'(by omega)) ∈
              ({vMap (us[ic.val]'(by omega)), vMap (us[ic.val + 1]'(by omega))} : Finset (Fin K'.n)) := by
            rw [← hpair_eq]; simp
          have hm2 : vMap (us[ia.val + 1]'(by omega)) ∈
              ({vMap (us[ic.val]'(by omega)), vMap (us[ic.val + 1]'(by omega))} : Finset (Fin K'.n)) := by
            rw [← hpair_eq]; simp
          rcases Finset.mem_insert.mp hm1 with h1 | h1 <;> rcases Finset.mem_insert.mp hm2 with h2 | h2
          · have e1 := hus_inj ia.val ic.val (by omega) (by omega) h1
            have e2 := hus_inj (ia.val + 1) ic.val (by omega) (by omega) h2; omega
          · have e1 := hus_inj ia.val ic.val (by omega) (by omega) h1
            dsimp only [ia, ic] at e1; omega
          · have e1 := hus_inj ia.val (ic.val + 1) (by omega) (by omega) (Finset.mem_singleton.mp h1)
            have e2 := hus_inj (ia.val + 1) ic.val (by omega) (by omega) h2; omega
          · have e1 := hus_inj ia.val (ic.val + 1) (by omega) (by omega) (Finset.mem_singleton.mp h1)
            have e2 := hus_inj (ia.val + 1) (ic.val + 1) (by omega) (by omega) (Finset.mem_singleton.mp h2); omega
        · have := congrArg Finset.card (hta2.symm.trans htc1)
          rw [hc2_a, Finset.card_singleton] at this; omega
        · have := congrArg Finset.card (hta1.symm.trans htc2)
          rw [Finset.card_singleton, hc2_c] at this; omega
        · have e1 := hus_inj (ia.val + 1) (ic.val + 1) (by omega) (by omega)
            (Finset.singleton_injective (hta1.symm.trans htc1))
          dsimp only [ia, ic] at e1; omega

      have hFinRange_split : List.finRange M_b =
          (List.finRange (M_b - 1)).map (fun r => ⟨r.val, by omega⟩) ++ [⟨M_b - 1, by omega⟩] := by
        refine List.ext_getElem (by simp; omega) (fun i hi1 hi2 => ?_)
        ext
        simp only [List.getElem_finRange]
        by_cases hi_lt : i < M_b - 1
        · rw [List.getElem_append_left (by simpa using hi_lt)]
          simp
        · have hi_eq : i = M_b - 1 := by simp at hi1; omega
          rw [List.getElem_append_right (by simp; omega)]
          simp [hi_eq]
      let f_P4 : Fin (M_b - 1) → Finset (Fin K'.n) := fun r => {vMap u, rev[r.val]'(by omega)}
      let g_P4 : Fin (M_b - 1) → Finset (Fin K'.n) := fun r =>
        {vMap u, rev[r.val]'(by omega), rev[r.val + 1]'(by omega)}
      let P4_init := (List.finRange (M_b - 1)).flatMap (fun r => [f_P4 r, g_P4 r])
      have hP4_decomp : P₄ = P4_init ++ [({vMap u, rev[M_b - 1]'(by omega)} : Finset (Fin K'.n))] := by
        dsimp only [P₄, cut2cBdryArcRimSimps]
        change (List.finRange M_b).flatMap (fun r : Fin M_b =>
          if hr : r.val + 1 < M_b then
            [({vMap u, rev[r.val]'r.isLt} : Finset (Fin K'.n)),
             ({vMap u, rev[r.val]'r.isLt, rev[r.val + 1]'hr} : Finset (Fin K'.n))]
          else
            [({vMap u, rev[r.val]'r.isLt} : Finset (Fin K'.n))]) = _
        rw [hFinRange_split, List.flatMap_append, List.flatMap_map]
        congr 1
        · dsimp only [P4_init]
          apply List.flatMap_congr
          intro r _
          have hr1 : r.val + 1 < M_b := by omega
          dsimp only [Function.comp_apply, f_P4, g_P4]
          rw [dif_pos hr1]
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hnot : ¬ (M_b - 1 + 1 < M_b) := by omega
          rw [dif_neg hnot]
      have hP4_init_len : P4_init.length = 2 * (M_b - 1) := by
        simpa [P4_init] using hPairFlat_len (List.finRange (M_b - 1)) f_P4 g_P4
      have hP4_len : P₄.length = 2 * M_b - 1 := by
        rw [hP4_decomp, List.length_append, hP4_init_len, List.length_singleton]; omega
      have hP4_pos : 1 ≤ P₄.length := by omega
      have hP4_even : ∀ r : ℕ, ∀ hr : r < M_b,
          P₄[2 * r]'(by omega) = {vMap u, rev[r]'hr} := by
        intro r hr
        by_cases hr_lt : r < M_b - 1
        · have h1 : P₄[2 * r]'(by omega) = P4_init[2 * r]'(by omega) := by
            simp only [hP4_decomp]
            exact List.getElem_append_left (by omega)
          rw [h1]
          have h2 := (hPairFlat_get (List.finRange (M_b - 1)) f_P4 g_P4 r (by simpa using hr_lt)).1
          simpa [P4_init, f_P4] using h2
        · have hr_last : r = M_b - 1 := by omega
          subst hr_last
          simp only [hP4_decomp]
          rw [List.getElem_append_right (by omega)]
          have hidx : 2 * (M_b - 1) - P4_init.length = 0 := by omega
          simp [hidx]
      have hP4_odd : ∀ r : ℕ, ∀ hr : r + 1 < M_b,
          P₄[2 * r + 1]'(by omega) = {vMap u, rev[r]'(Nat.lt_of_succ_lt hr), rev[r + 1]'hr} := by
        intro r hr
        have hr_lt : r < M_b - 1 := by omega
        have h1 : P₄[2 * r + 1]'(by omega) = P4_init[2 * r + 1]'(by omega) := by
          simp only [hP4_decomp]
          exact List.getElem_append_left (by omega)
        rw [h1]
        have h2 := (hPairFlat_get (List.finRange (M_b - 1)) f_P4 g_P4 r (by simpa using hr_lt)).2
        simpa [P4_init, g_P4] using h2
      have hrev_nd : rev.Nodup := List.nodup_reverse.mpr hb_nd
      have hrev_side : ∀ w ∈ rev, w ∉ C'₂ ∧ cut2cSidePred h' c₁ b w :=
        fun w hw => hb_side w (List.mem_reverse.mp hw)
      have hArc_edge_bk : ∀ r : ℕ, ∀ hr : r + 1 < M_b,
          ({rev[r]'(Nat.lt_of_succ_lt hr), rev[r + 1]'hr} : Finset (Fin K'.n)) ∈ E_bdryK ∧
          rev[r]'(Nat.lt_of_succ_lt hr) ∈ V_int ∧ rev[r + 1]'hr ∈ V_int := by
        intro r hr
        let idx_b := bChain₀.length - 2 - r
        have hidx_b : idx_b + 1 < bChain₀.length := by omega
        have hrev_r : rev[r]'(Nat.lt_of_succ_lt hr) = bChain₀[idx_b + 1]'hidx_b := by
          dsimp only [rev]
          rw [List.getElem_reverse]
          congr 1; omega
        have hrev_r1 : rev[r + 1]'hr = bChain₀[idx_b]'(Nat.lt_of_succ_lt hidx_b) := by
          dsimp only [rev]
          rw [List.getElem_reverse]
          congr 1; omega
        have hbf := hb_facer idx_b hidx_b
        have hface_r : K'.isBdryFace {vMap u, rev[r]'(Nat.lt_of_succ_lt hr), rev[r + 1]'hr} := by
          have hset : ({vMap u, rev[r]'(Nat.lt_of_succ_lt hr), rev[r + 1]'hr} : Finset (Fin K'.n)) =
              {vMap u, bChain₀[idx_b]'(Nat.lt_of_succ_lt hidx_b), bChain₀[idx_b + 1]'hidx_b} := by
            rw [hrev_r, hrev_r1]
            exact congrArg (insert _) (Finset.pair_comm _ _)
          rwa [hset]
        have hr_ne_r1 : rev[r]'(Nat.lt_of_succ_lt hr) ≠ rev[r + 1]'hr := by
          intro heq
          have := (hrev_nd.getElem_inj_iff).mp heq; omega
        have hr_nC : rev[r]'(Nat.lt_of_succ_lt hr) ∉ C'₂ :=
          (hrev_side _ (List.getElem_mem (Nat.lt_of_succ_lt hr))).1
        have hr1_nC : rev[r + 1]'hr ∉ C'₂ := (hrev_side _ (List.getElem_mem hr)).1
        obtain ⟨hbk1, hint_r1⟩ := hBdryFace_to_Ebk
          (rev[r]'(Nat.lt_of_succ_lt hr)) (rev[r + 1]'hr)
          (List.mem_reverse.mp (List.getElem_mem hr))
          (fun h => hr_nC (h ▸ hvu_mem_C2)) hr_ne_r1 hface_r
        have hface_swap : K'.isBdryFace {vMap u, rev[r + 1]'hr, rev[r]'(Nat.lt_of_succ_lt hr)} := by
          have hset : ({vMap u, rev[r + 1]'hr, rev[r]'(Nat.lt_of_succ_lt hr)} : Finset (Fin K'.n)) =
              {vMap u, rev[r]'(Nat.lt_of_succ_lt hr), rev[r + 1]'hr} := by
            exact congrArg (insert _) (Finset.pair_comm _ _)
          rwa [hset]
        obtain ⟨_, hint_r⟩ := hBdryFace_to_Ebk
          (rev[r + 1]'hr) (rev[r]'(Nat.lt_of_succ_lt hr))
          (List.mem_reverse.mp (List.getElem_mem (Nat.lt_of_succ_lt hr)))
          (fun h => hr1_nC (h ▸ hvu_mem_C2)) hr_ne_r1.symm hface_swap
        exact ⟨hbk1, hint_r, hint_r1⟩
      have hP4_adj : AdjList Rel P₄ := by
        intro p hp
        have hr_lt : p / 2 + 1 < M_b := by omega
        let r := p / 2
        obtain ⟨hbk, hint_r, hint_r1⟩ := hArc_edge_bk r hr_lt
        by_cases hpar : p % 2 = 0
        · have hp_eq : p = 2 * r := by omega
          have hp1_eq : p + 1 = 2 * r + 1 := by omega
          have h0_eq : P₄[p]'(Nat.lt_of_succ_lt hp) = {vMap u, rev[r]'(Nat.lt_of_succ_lt hr_lt)} := by
            have := hP4_even r (Nat.lt_of_succ_lt hr_lt); simpa [hp_eq] using this
          have h1_eq : P₄[p + 1]'hp = {vMap u, rev[r]'(Nat.lt_of_succ_lt hr_lt), rev[r + 1]'hr_lt} := by
            have := hP4_odd r hr_lt; simpa [hp1_eq] using this
          rw [h0_eq, h1_eq]
          exact (hRel_23 _ _ hbk (by simp) hint_r).1
        · have hp_eq : p = 2 * r + 1 := by omega
          have hp1_eq : p + 1 = 2 * (r + 1) := by omega
          have h0_eq : P₄[p]'(Nat.lt_of_succ_lt hp) =
              {vMap u, rev[r]'(Nat.lt_of_succ_lt hr_lt), rev[r + 1]'hr_lt} := by
            have := hP4_odd r hr_lt; simpa [hp_eq] using this
          have h1_eq : P₄[p + 1]'hp = {vMap u, rev[r + 1]'hr_lt} := by
            have := hP4_even (r + 1) hr_lt; simpa [hp1_eq] using this
          rw [h0_eq, h1_eq]
          exact (hRel_23 _ _ hbk (by simp) hint_r1).2
      have hP4_nd : P₄.Nodup := by
        rw [List.nodup_iff_injective_get]
        intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
        dsimp only [List.get_eq_getElem] at heq
        by_cases hev1 : p₁ % 2 = 0 <;> by_cases hev2 : p₂ % 2 = 0
        · obtain ⟨r₁, rfl⟩ : ∃ r₁, p₁ = 2 * r₁ := ⟨p₁ / 2, by omega⟩
          obtain ⟨r₂, rfl⟩ : ∃ r₂, p₂ = 2 * r₂ := ⟨p₂ / 2, by omega⟩
          have hr₁ : r₁ < M_b := by omega
          have hr₂ : r₂ < M_b := by omega
          rw [hP4_even r₁ hr₁, hP4_even r₂ hr₂] at heq
          have hm : rev[r₁]'hr₁ ∈ ({vMap u, rev[r₂]'hr₂} : Finset (Fin K'.n)) := by
            rw [← heq]; simp
          have hrev_eq : rev[r₁]'hr₁ = rev[r₂]'hr₂ := by
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact False.elim ((hrev_side _ (List.getElem_mem hr₁)).1 (h1 ▸ hvu_mem_C2))
            · exact Finset.mem_singleton.mp h2
          have hr_eq := (hrev_nd.getElem_inj_iff).mp hrev_eq
          refine Fin.ext ?_
          dsimp only
          omega
        · exfalso
          obtain ⟨r₁, rfl⟩ : ∃ r₁, p₁ = 2 * r₁ := ⟨p₁ / 2, by omega⟩
          obtain ⟨r₂, rfl⟩ : ∃ r₂, p₂ = 2 * r₂ + 1 := ⟨p₂ / 2, by omega⟩
          have hr₁ : r₁ < M_b := by omega
          have hr₂ : r₂ + 1 < M_b := by omega
          rw [hP4_even r₁ hr₁, hP4_odd r₂ hr₂] at heq
          have hc2 : ({vMap u, rev[r₁]'hr₁} : Finset (Fin K'.n)).card = 2 :=
            Finset.card_pair (fun h => (hrev_side _ (List.getElem_mem hr₁)).1 (h ▸ hvu_mem_C2))
          have hr2_ne : rev[r₂]'(Nat.lt_of_succ_lt hr₂) ≠ rev[r₂ + 1]'hr₂ :=
            fun h => by have := (hrev_nd.getElem_inj_iff).mp h; omega
          have hc3 : ({vMap u, rev[r₂]'(Nat.lt_of_succ_lt hr₂), rev[r₂ + 1]'hr₂} : Finset (Fin K'.n)).card = 3 := by
            have hne_a : vMap u ≠ rev[r₂]'(Nat.lt_of_succ_lt hr₂) :=
              fun h => (hrev_side _ (List.getElem_mem (Nat.lt_of_succ_lt hr₂))).1 (h ▸ hvu_mem_C2)
            have hne_b : vMap u ≠ rev[r₂ + 1]'hr₂ :=
              fun h => (hrev_side _ (List.getElem_mem hr₂)).1 (h ▸ hvu_mem_C2)
            rw [Finset.card_insert_of_notMem (by simp [hne_a, hne_b]), Finset.card_pair hr2_ne]
          rw [heq] at hc2; omega
        · exfalso
          obtain ⟨r₁, rfl⟩ : ∃ r₁, p₁ = 2 * r₁ + 1 := ⟨p₁ / 2, by omega⟩
          obtain ⟨r₂, rfl⟩ : ∃ r₂, p₂ = 2 * r₂ := ⟨p₂ / 2, by omega⟩
          have hr₁ : r₁ + 1 < M_b := by omega
          have hr₂ : r₂ < M_b := by omega
          rw [hP4_odd r₁ hr₁, hP4_even r₂ hr₂] at heq
          have hc2 : ({vMap u, rev[r₂]'hr₂} : Finset (Fin K'.n)).card = 2 :=
            Finset.card_pair (fun h => (hrev_side _ (List.getElem_mem hr₂)).1 (h ▸ hvu_mem_C2))
          have hr1_ne : rev[r₁]'(Nat.lt_of_succ_lt hr₁) ≠ rev[r₁ + 1]'hr₁ :=
            fun h => by have := (hrev_nd.getElem_inj_iff).mp h; omega
          have hc3 : ({vMap u, rev[r₁]'(Nat.lt_of_succ_lt hr₁), rev[r₁ + 1]'hr₁} : Finset (Fin K'.n)).card = 3 := by
            have hne_a : vMap u ≠ rev[r₁]'(Nat.lt_of_succ_lt hr₁) :=
              fun h => (hrev_side _ (List.getElem_mem (Nat.lt_of_succ_lt hr₁))).1 (h ▸ hvu_mem_C2)
            have hne_b : vMap u ≠ rev[r₁ + 1]'hr₁ :=
              fun h => (hrev_side _ (List.getElem_mem hr₁)).1 (h ▸ hvu_mem_C2)
            rw [Finset.card_insert_of_notMem (by simp [hne_a, hne_b]), Finset.card_pair hr1_ne]
          rw [heq] at hc3; omega
        · obtain ⟨r₁, rfl⟩ : ∃ r₁, p₁ = 2 * r₁ + 1 := ⟨p₁ / 2, by omega⟩
          obtain ⟨r₂, rfl⟩ : ∃ r₂, p₂ = 2 * r₂ + 1 := ⟨p₂ / 2, by omega⟩
          have hr₁ : r₁ + 1 < M_b := by omega
          have hr₂ : r₂ + 1 < M_b := by omega
          rw [hP4_odd r₁ hr₁, hP4_odd r₂ hr₂] at heq
          have hpair_w : ({rev[r₁]'(Nat.lt_of_succ_lt hr₁), rev[r₁ + 1]'hr₁} : Finset (Fin K'.n)) =
              {rev[r₂]'(Nat.lt_of_succ_lt hr₂), rev[r₂ + 1]'hr₂} := by
            have herase := congrArg (fun g => g.erase (vMap u)) heq
            have hn1 : vMap u ∉ ({rev[r₁]'(Nat.lt_of_succ_lt hr₁), rev[r₁ + 1]'hr₁} : Finset (Fin K'.n)) := by
              intro hm; rcases Finset.mem_insert.mp hm with h | h
              · exact (hrev_side _ (List.getElem_mem (Nat.lt_of_succ_lt hr₁))).1 (h ▸ hvu_mem_C2)
              · exact (hrev_side _ (List.getElem_mem hr₁)).1 (Finset.mem_singleton.mp h ▸ hvu_mem_C2)
            have hn2 : vMap u ∉ ({rev[r₂]'(Nat.lt_of_succ_lt hr₂), rev[r₂ + 1]'hr₂} : Finset (Fin K'.n)) := by
              intro hm; rcases Finset.mem_insert.mp hm with h | h
              · exact (hrev_side _ (List.getElem_mem (Nat.lt_of_succ_lt hr₂))).1 (h ▸ hvu_mem_C2)
              · exact (hrev_side _ (List.getElem_mem hr₂)).1 (Finset.mem_singleton.mp h ▸ hvu_mem_C2)
            rwa [Finset.erase_insert hn1, Finset.erase_insert hn2] at herase
          have hm1 : rev[r₁]'(Nat.lt_of_succ_lt hr₁) ∈
              ({rev[r₂]'(Nat.lt_of_succ_lt hr₂), rev[r₂ + 1]'hr₂} : Finset (Fin K'.n)) := by
            rw [← hpair_w]; simp
          have hm2 : rev[r₁ + 1]'hr₁ ∈
              ({rev[r₂]'(Nat.lt_of_succ_lt hr₂), rev[r₂ + 1]'hr₂} : Finset (Fin K'.n)) := by
            rw [← hpair_w]; simp
          rcases Finset.mem_insert.mp hm1 with h1 | h1 <;> rcases Finset.mem_insert.mp hm2 with h2 | h2
          · have e1 := (hrev_nd.getElem_inj_iff).mp h1
            have e2 := (hrev_nd.getElem_inj_iff).mp h2; omega
          · have e1 := (hrev_nd.getElem_inj_iff).mp h1
            refine Fin.ext ?_
            dsimp only
            omega
          · have e1 := (hrev_nd.getElem_inj_iff).mp (Finset.mem_singleton.mp h1)
            have e2 := (hrev_nd.getElem_inj_iff).mp h2; omega
          · have e1 := (hrev_nd.getElem_inj_iff).mp (Finset.mem_singleton.mp h1)
            have e2 := (hrev_nd.getElem_inj_iff).mp (Finset.mem_singleton.mp h2); omega
      have hP4_tags : ∀ s ∈ P₄, tagC2 s = ∅ := by
        intro s hs
        obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
        by_cases hev : p % 2 = 0
        · obtain ⟨r, rfl⟩ : ∃ r, p = 2 * r := ⟨p / 2, by omega⟩
          have hr : r < M_b := by omega
          rw [hP4_even r hr]
          exact htag_v2 (hrev_side _ (List.getElem_mem hr)).1
        · obtain ⟨r, rfl⟩ : ∃ r, p = 2 * r + 1 := ⟨p / 2, by omega⟩
          have hr : r + 1 < M_b := by omega
          rw [hP4_odd r hr]
          exact htag_v2_pair
            (hrev_side _ (List.getElem_mem (Nat.lt_of_succ_lt hr))).1
            (hrev_side _ (List.getElem_mem hr)).1
      have ht0L_lt : (tChainBdry u_0).length - 1 < (tChainBdry u_0).length := by
        have := hChain0.1; omega
      have hSeam_12_tet : zhTetFinset ((tChainBdry u_0)[(tChainBdry u_0).length - 1]'ht0L_lt) =
          zhTetFinset ((tChainInt (us[1]'(by omega)))[0]'ht1_pos) := by
        obtain ⟨τ, hτ, hdir_u0, hdir_1u, _⟩ := hArrow_unpack (hArrow_bdry 0 (by omega))
        have hChain1 := hIntMid_nat 1 (by omega) (by omega) (by omega)
        have ht0_in := (hChain0.2.2.2.2.2.1 _).mpr (List.getElem_mem ht0L_lt)
        have ht1_in := (hChain1.2.2.2.2.2.2.2.2.1 _).mpr (List.getElem_mem ht1_pos)
        have hsub0 : ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) ⊆
            zhTetFinset ((tChainBdry u_0)[(tChainBdry u_0).length - 1]'ht0L_lt) := by
          rw [hChain0.2.2.2.2.2.2.2.2 τ hτ (Or.inl hdir_u0) ht0L_lt hw0L_lt]
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
        have hw1_pos : 0 < (wChainInt (us[1]'(by omega))).length := by
          have := hChain1.2.2.2.1; have := hChain1.2.2.2.2.1; omega
        have hsub1 : ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) ⊆
            zhTetFinset ((tChainInt (us[1]'(by omega)))[0]'ht1_pos) := by
          rw [hChain1.2.2.2.2.2.2.2.2.2.1 τ hτ hdir_1u ht1_pos hw1_pos]
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
        exact hSurfTri_uniq_bTet τ hτ _ ht0_in.1 _ ht1_in.1 hsub0 hsub1 ht0_in.2.2 ht1_in.2.2
      have hSeam_12 : Rel (P₁[P₁.length - 1]'(by omega)) (P₂[0]'hP2_pos) := by
        rw [hP1_last, hP2_first, ← hSeam_12_tet]
        obtain ⟨τ, hτ, hdir_u0, _, hf_eq, _, _⟩ := hArrow_unpack (hArrow_bdry 0 (by omega))
        have ht0_in := (hChain0.2.2.2.2.2.1 _).mpr (List.getElem_mem ht0L_lt)
        have hv0_Bu : vMap u_0 ∈ B_u :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨u_0, List.getElem_mem h0, rfl⟩)
        rcases hChain0.2.2.2.2.1 _ (List.getElem_mem hw0L_lt) with ⟨hw_nC, hw_s⟩
        refine (hRel_34 (vMap u_0) ((wChainBdry u_0)[(wChainBdry u_0).length - 1]'hw0L_lt) _
          hv0_Bu hw_nC hw_s ht0_in.1 ?_).1
        rw [hChain0.2.2.2.2.2.2.2.2 τ hτ (Or.inl hdir_u0) ht0L_lt hw0L_lt, hQuad_of_tri_eq hf_eq]
        intro z hz; simp only [u_0, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl <;> simp

      have htk1L_lt : (tChainInt (us[k - 1]'(by omega))).length - 1 <
          (tChainInt (us[k - 1]'(by omega))).length := by
        have := (hIntMid_nat (k - 1) (by omega) (by omega) (by omega)).2.2.2.1; omega
      have hArrow_k1 : (us[k - 1]'(by omega), u_k) ∈ combLinkArrows tris₂ u := by
        have h := hArrow_bdry (k - 1) (by omega)
        simpa [u_k, show k - 1 + 1 = k by omega] using h
      have hSeam_23_tet : zhTetFinset ((tChainInt (us[k - 1]'(by omega)))[(tChainInt (us[k - 1]'(by omega))).length - 1]'htk1L_lt) =
          zhTetFinset ((tChainBdry u_k)[(tChainBdry u_k).length - 1]'htkL_lt) := by
        obtain ⟨τ, hτ, hdir_uk1, hdir_ku, _⟩ := hArrow_unpack hArrow_k1
        have hChain_k1 := hIntMid_nat (k - 1) (by omega) (by omega) (by omega)
        have hta_in := (hChain_k1.2.2.2.2.2.2.2.2.1 _).mpr (List.getElem_mem htk1L_lt)
        have htc_in := (hChaink.2.2.2.2.2.1 _).mpr (List.getElem_mem htkL_lt)
        have hsub_a : ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) ⊆
            zhTetFinset ((tChainInt (us[k - 1]'(by omega)))[(tChainInt (us[k - 1]'(by omega))).length - 1]'htk1L_lt) := by
          rw [hChain_k1.2.2.2.2.2.2.2.2.2.2.2 τ hτ hdir_uk1 htk1L_lt hwk1_last]
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
        have hsub_c : ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) ⊆
            zhTetFinset ((tChainBdry u_k)[(tChainBdry u_k).length - 1]'htkL_lt) := by
          rw [hChaink.2.2.2.2.2.2.2.2 τ hτ (Or.inr hdir_ku) htkL_lt hwkL_lt]
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
        exact hSurfTri_uniq_bTet τ hτ _ hta_in.1 _ htc_in.1 hsub_a hsub_c hta_in.2.2 htc_in.2.2
      have hSeam_23 : Rel (P₂[P₂.length - 1]'(Nat.sub_lt hP2_pos Nat.one_pos)) (P₃[0]'(by omega)) := by
        rw [hP2_last, hP3_first, ← hSeam_23_tet]
        obtain ⟨τ, hτ, hdir_uk1, _, hf_eq, _, _⟩ := hArrow_unpack hArrow_k1
        have hChain_k1 := hIntMid_nat (k - 1) (by omega) (by omega) (by omega)
        have hta_in := (hChain_k1.2.2.2.2.2.2.2.2.1 _).mpr (List.getElem_mem htk1L_lt)
        have hvk1_Bu : vMap (us[k - 1]'(by omega)) ∈ B_u :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
        rcases hChain_k1.2.2.2.2.2.2.2.1 _ (List.getElem_mem hwk1_last) with ⟨hw_nC, hw_s⟩
        refine (hRel_34 (vMap (us[k - 1]'(by omega)))
          ((wChainInt (us[k - 1]'(by omega)))[(wChainInt (us[k - 1]'(by omega))).length - 1]'hwk1_last) _
          hvk1_Bu hw_nC hw_s hta_in.1 ?_).1
        rw [hChain_k1.2.2.2.2.2.2.2.2.2.2.2 τ hτ hdir_uk1 htk1L_lt hwk1_last, hQuad_of_tri_eq hf_eq]
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl <;> simp

      have hrev0_eq : rev[0]'(by omega) = bChain₀[bChain₀.length - 1]'hbL := by
        dsimp only [rev]; rw [List.getElem_reverse]; simp
      have hrevL_eq : rev[M_b - 1]'(by omega) = bChain₀[0]'hb0 := by
        dsimp only [rev]; rw [List.getElem_reverse]
        congr 1; omega
      have he0_bk : ({vMap u_0, bChain₀[0]'hb0} : Finset (Fin K'.n)) ∈ E_bdryK ∧ bChain₀[0]'hb0 ∈ V_int := by
        have hv0_C2 : vMap u_0 ∈ C'₂ := Finset.mem_image.mpr ⟨u_0, Finset.mem_univ _, rfl⟩
        exact hBdryFace_to_Ebk (vMap u_0) (bChain₀[0]'hb0) (List.getElem_mem hb0)
          (fun h => hu_not_us (hvMap_inj h.symm ▸ List.getElem_mem h0))
          (fun h => (hb_side _ (List.getElem_mem hb0)).1 (h ▸ hv0_C2))
          (hb_face0 hb0)
      have heL_bk : ({vMap u_k, bChain₀[bChain₀.length - 1]'hbL} : Finset (Fin K'.n)) ∈ E_bdryK ∧
          bChain₀[bChain₀.length - 1]'hbL ∈ V_int := by
        have hvk_C2 : vMap u_k ∈ C'₂ := Finset.mem_image.mpr ⟨u_k, Finset.mem_univ _, rfl⟩
        exact hBdryFace_to_Ebk (vMap u_k) (bChain₀[bChain₀.length - 1]'hbL) (List.getElem_mem hbL)
          (fun h => hu_not_us (hvMap_inj h.symm ▸ List.getElem_mem hL))
          (fun h => (hb_side _ (List.getElem_mem hbL)).1 (h ▸ hvk_C2))
          (hb_faceL hbL)
      have hSeam_34 : Rel (P₃[P₃.length - 1]'(by omega)) (P₄[0]'(by omega)) := by
        rw [hP3_last, hP4_even 0 (by omega), hPink, hrev0_eq]
        exact (hRel_23 {vMap u_k, bChain₀[bChain₀.length - 1]'hbL} _ heL_bk.1 (by simp) heL_bk.2).2
      have hSeam_41 : Rel (P₄[P₄.length - 1]'(by omega)) (P₁[0]'(by omega)) := by
        have hP4_last_eq : P₄[P₄.length - 1]'(by omega) = {vMap u, rev[M_b - 1]'(by omega)} := by
          have h := hP4_even (M_b - 1) (by omega)
          simpa [show P₄.length - 1 = 2 * (M_b - 1) by omega] using h
        rw [hP4_last_eq, hP1_first, hPin0, hrevL_eq]
        exact (hRel_23 {vMap u_0, bChain₀[0]'hb0} _ he0_bk.1 (by simp) he0_bk.2).1

      have h12_pos : 0 < (P₁ ++ P₂).length := by rw [List.length_append]; omega
      have h123_pos : 0 < (P₁ ++ P₂ ++ P₃).length := by rw [List.length_append]; omega
      have hraw_len3 : 3 ≤ cyc_raw.length := by
        dsimp only [cyc_raw]
        rw [List.length_append, List.length_append, List.length_append]
        omega
      have h12_adj : AdjList Rel (P₁ ++ P₂) :=
        hAdj_append (by omega) hP2_pos hP1_adj hP2_adj hSeam_12
      have h12_last : (P₁ ++ P₂)[(P₁ ++ P₂).length - 1]'(Nat.sub_lt h12_pos Nat.one_pos) =
          P₂[P₂.length - 1]'(Nat.sub_lt hP2_pos Nat.one_pos) := by
        rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
        congr 1; simp only [List.length_append]; omega
      have h123_adj : AdjList Rel (P₁ ++ P₂ ++ P₃) :=
        hAdj_append h12_pos (by omega) h12_adj hP3_adj (by rwa [h12_last])
      have h123_last : (P₁ ++ P₂ ++ P₃)[(P₁ ++ P₂ ++ P₃).length - 1]'(Nat.sub_lt h123_pos Nat.one_pos) =
          P₃[P₃.length - 1]'(by omega) := by
        rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
        congr 1; simp only [List.length_append]; omega
      have hraw_adj : AdjList Rel cyc_raw :=
        hAdj_append h123_pos (by omega) h123_adj hP4_adj (by rwa [h123_last])
      have hraw_close : Rel (cyc_raw[cyc_raw.length - 1]'(by omega)) (cyc_raw[0]'(by omega)) := by
        have hlast : cyc_raw[cyc_raw.length - 1]'(by omega) = P₄[P₄.length - 1]'(by omega) := by
          dsimp only [cyc_raw]
          rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
          congr 1; simp only [List.length_append]; omega
        have hfirst : cyc_raw[0]'(by omega) = P₁[0]'(by omega) := by
          dsimp only [cyc_raw]
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_left (by omega)]
        rwa [hlast, hfirst]

      have hP2_tags : ∀ s ∈ P₂, ∃ i : Fin M_int,
          tagC2 s = {vMap (us[i.val]'(by omega)), vMap (us[i.val + 1]'(by omega))} ∨
          tagC2 s = {vMap (us[i.val + 1]'(by omega))} := by
        intro s hs
        dsimp only [P₂] at hs
        rcases List.mem_flatMap.mp hs with ⟨i, _, hsi⟩
        exact ⟨i, (hBlk_mid i).2.2.2.2.2 s hsi⟩
      have hDisj_12 : List.Disjoint P₁ P₂ := by
        intro s hs1 hs2
        have ht1 := hP1_tags s hs1
        obtain ⟨i, ht2 | ht2⟩ := hP2_tags s hs2
        · have hc2 : ({vMap (us[i.val]'(by omega)), vMap (us[i.val + 1]'(by omega))} :
              Finset (Fin K'.n)).card = 2 :=
            Finset.card_pair (fun h => by have := hus_inj i.val (i.val + 1) (by omega) (by omega) h; omega)
          have := congrArg Finset.card (ht1.symm.trans ht2)
          rw [Finset.card_singleton, hc2] at this; omega
        · have := hus_inj 0 (i.val + 1) h0 (by omega)
            (Finset.singleton_injective (ht1.symm.trans ht2))
          omega
      have hDisj_12_3 : List.Disjoint (P₁ ++ P₂) P₃ := by
        intro s hs12 hs3
        rcases List.mem_append.mp hs12 with hs1 | hs2
        · have ht1 := hP1_tags s hs1
          rcases hP3_tags s hs3 with ht3 | ht3
          · have hc2 : ({vMap (us[k - 1]'(by omega)), vMap u_k} : Finset (Fin K'.n)).card = 2 :=
              Finset.card_pair (fun h => by have := hus_inj (k - 1) k (by omega) hL h; omega)
            have := congrArg Finset.card (ht1.symm.trans ht3)
            rw [Finset.card_singleton, hc2] at this; omega
          · have := hus_inj 0 k h0 hL (Finset.singleton_injective (ht1.symm.trans ht3))
            omega
        · obtain ⟨i, ht2 | ht2⟩ := hP2_tags s hs2
          · rcases hP3_tags s hs3 with ht3 | ht3
            · have hpair_eq := ht2.symm.trans ht3
              have hm1 : vMap (us[i.val]'(by omega)) ∈
                  ({vMap (us[k - 1]'(by omega)), vMap u_k} : Finset (Fin K'.n)) := by
                rw [← hpair_eq]; simp
              have hm2 : vMap (us[i.val + 1]'(by omega)) ∈
                  ({vMap (us[k - 1]'(by omega)), vMap u_k} : Finset (Fin K'.n)) := by
                rw [← hpair_eq]; simp
              rcases Finset.mem_insert.mp hm1 with h1 | h1 <;> rcases Finset.mem_insert.mp hm2 with h2 | h2
              · have e1 := hus_inj i.val (k - 1) (by omega) (by omega) h1
                have e2 := hus_inj (i.val + 1) (k - 1) (by omega) (by omega) h2; omega
              · have e1 := hus_inj i.val (k - 1) (by omega) (by omega) h1
                have := i.isLt; omega
              · have e1 := hus_inj i.val k (by omega) hL (Finset.mem_singleton.mp h1)
                have := i.isLt; omega
              · have e1 := hus_inj i.val k (by omega) hL (Finset.mem_singleton.mp h1)
                have := i.isLt; omega
            · have hc2 : ({vMap (us[i.val]'(by omega)), vMap (us[i.val + 1]'(by omega))} :
                  Finset (Fin K'.n)).card = 2 :=
                Finset.card_pair (fun h => by have := hus_inj i.val (i.val + 1) (by omega) (by omega) h; omega)
              have := congrArg Finset.card (ht2.symm.trans ht3)
              rw [hc2, Finset.card_singleton] at this; omega
          · rcases hP3_tags s hs3 with ht3 | ht3
            · have hc2 : ({vMap (us[k - 1]'(by omega)), vMap u_k} : Finset (Fin K'.n)).card = 2 :=
                Finset.card_pair (fun h => by have := hus_inj (k - 1) k (by omega) hL h; omega)
              have := congrArg Finset.card (ht2.symm.trans ht3)
              rw [Finset.card_singleton, hc2] at this; omega
            · have e1 := hus_inj (i.val + 1) k (by omega) hL
                (Finset.singleton_injective (ht2.symm.trans ht3))
              have := i.isLt; omega
      have hDisj_123_4 : List.Disjoint (P₁ ++ P₂ ++ P₃) P₄ := by
        intro s hs123 hs4
        have ht4 : (tagC2 s).card = 0 := by rw [hP4_tags s hs4, Finset.card_empty]
        have ht_pos : 0 < (tagC2 s).card := by
          rcases List.mem_append.mp hs123 with hs12 | hs3
          · rcases List.mem_append.mp hs12 with hs1 | hs2
            · rw [hP1_tags s hs1]; simp
            · obtain ⟨i, ht2 | ht2⟩ := hP2_tags s hs2 <;> rw [ht2] <;> simp
          · rcases hP3_tags s hs3 with ht3 | ht3 <;> rw [ht3] <;> simp
        omega
      have hraw_nd : cyc_raw.Nodup :=
        List.nodup_append.mpr ⟨List.nodup_append.mpr
          ⟨List.nodup_append.mpr ⟨hP1_nd, hP2_nd, fun _ ha _ hb h => hDisj_12 ha (h ▸ hb)⟩,
            hP3_nd, fun _ ha _ hb h => hDisj_12_3 ha (h ▸ hb)⟩,
          hP4_nd, fun _ ha _ hb h => hDisj_123_4 ha (h ▸ hb)⟩

      have hraw_cover : ∀ q : Fin N, (∃ e ∈ surf2BdryEdges N L_lid, q ∈ e) →
          cut2cldSimpOf K' q ∈ cyc_raw := by
        rintro q ⟨e_lid, he_bdry, hq_e⟩
        rcases (hBdry_lid_iff e_lid).mp he_bdry with
          ⟨j₁, j₂, e, w, he_bk, hw_inter, hj₁_eq, hj₂_eq, rfl⟩ |
          ⟨j₂, j₃, t, y, w, ht_mem, hy_Bu, hw_int, hyw_sub, hj₂_eq, hj₃_eq, rfl⟩
        · have he_D : e ∈ E_D := ((hEbk_mem e).mp he_bk).1
          have hbdryF : K'.isBdryFace (insert (vMap u) e) := ((hEbk_mem e).mp he_bk).2.2
          have hw_e : w ∈ e := (Finset.mem_inter.mp hw_inter).1
          have hw_int : w ∈ V_int := (Finset.mem_inter.mp hw_inter).2
          rcases (hVint_iff w).mp hw_int with ⟨hw_nC, hw_s, _⟩
          rcases (hb_iff (insert (vMap u) e)).mp
            ⟨hbdryF, Finset.mem_insert_self _ _, w,
              Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hw_e, hw_nC⟩, hw_s⟩ with
            ⟨_, heq0⟩ | ⟨_, heqL⟩ | ⟨r_b, hr_b, heqr⟩
          · rcases Finset.mem_insert.mp hq_e with rfl | hq2
            · rw [hj₁_eq]
              have hw_in : w ∈ ({vMap u, vMap u_0, bChain₀[0]'hb0} : Finset (Fin K'.n)) := by
                rw [← heq0]; exact Finset.mem_insert_of_mem hw_e
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
              have hw_eq : w = rev[M_b - 1]'(by omega) := by
                rw [hrevL_eq]
                rcases hw_in with h1 | h2 | h3
                · exact False.elim (hw_nC (h1 ▸ hvu_mem_C2))
                · exact False.elim (hw_nC (h2 ▸ Finset.mem_image.mpr ⟨u_0, Finset.mem_univ _, rfl⟩))
                · exact h3
              rw [hw_eq, ← hP4_even (M_b - 1) (by omega)]
              exact List.mem_append_right _ (List.getElem_mem _)
            · rw [Finset.mem_singleton.mp hq2, hj₂_eq, heq0, ← hPin0, ← hP1_first]
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem _)))
          · rcases Finset.mem_insert.mp hq_e with rfl | hq2
            · rw [hj₁_eq]
              have hw_in : w ∈ ({vMap u, vMap u_k, bChain₀[bChain₀.length - 1]'hbL} : Finset (Fin K'.n)) := by
                rw [← heqL]; exact Finset.mem_insert_of_mem hw_e
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
              have hw_eq : w = rev[0]'(by omega) := by
                rw [hrev0_eq]
                rcases hw_in with h1 | h2 | h3
                · exact False.elim (hw_nC (h1 ▸ hvu_mem_C2))
                · exact False.elim (hw_nC (h2 ▸ Finset.mem_image.mpr ⟨u_k, Finset.mem_univ _, rfl⟩))
                · exact h3
              rw [hw_eq, ← hP4_even 0 (by omega)]
              exact List.mem_append_right _ (List.getElem_mem _)
            · rw [Finset.mem_singleton.mp hq2, hj₂_eq, heqL, ← hPink, ← hP3_last]
              exact List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem _))
          · let r_rev := M_b - 2 - r_b
            have hr_rev : r_rev + 1 < M_b := by omega
            have hrev_a : rev[r_rev]'(Nat.lt_of_succ_lt hr_rev) = bChain₀[r_b + 1]'hr_b := by
              dsimp only [rev]; rw [List.getElem_reverse]; congr 1; omega
            have hrev_b : rev[r_rev + 1]'hr_rev = bChain₀[r_b]'(Nat.lt_of_succ_lt hr_b) := by
              dsimp only [rev]; rw [List.getElem_reverse]; congr 1; omega
            rcases Finset.mem_insert.mp hq_e with rfl | hq2
            · rw [hj₁_eq]
              have hw_in : w ∈ ({vMap u, bChain₀[r_b]'(Nat.lt_of_succ_lt hr_b), bChain₀[r_b + 1]'hr_b} :
                  Finset (Fin K'.n)) := by
                rw [← heqr]; exact Finset.mem_insert_of_mem hw_e
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
              rcases hw_in with h1 | h2 | h3
              · exact False.elim (hw_nC (h1 ▸ hvu_mem_C2))
              · rw [h2, ← hrev_b, ← hP4_even (r_rev + 1) hr_rev]
                exact List.mem_append_right _ (List.getElem_mem _)
              · rw [h3, ← hrev_a, ← hP4_even r_rev (Nat.lt_of_succ_lt hr_rev)]
                exact List.mem_append_right _ (List.getElem_mem _)
            · rw [Finset.mem_singleton.mp hq2, hj₂_eq, heqr]
              have hset_eq : ({vMap u, bChain₀[r_b]'(Nat.lt_of_succ_lt hr_b), bChain₀[r_b + 1]'hr_b} :
                  Finset (Fin K'.n)) =
                  {vMap u, rev[r_rev]'(Nat.lt_of_succ_lt hr_rev), rev[r_rev + 1]'hr_rev} := by
                rw [hrev_a, hrev_b]
                exact congrArg (insert _) (Finset.pair_comm _ _)
              rw [hset_eq, ← hP4_odd r_rev hr_rev]
              exact List.mem_append_right _ (List.getElem_mem _)
        · have hy_map : y ∈ us.map vMap := List.mem_toFinset.mp hy_Bu
          obtain ⟨v_y, hvy_us, rfl⟩ := List.mem_map.mp hy_map
          obtain ⟨m, hm_lt, rfl⟩ := List.getElem_of_mem hvy_us
          rcases (hVint_iff w).mp hw_int with ⟨hw_nC, hw_s, _⟩
          have hsub_uv : ({vMap u, vMap (us[m]'hm_lt)} : Finset (Fin K'.n)) ⊆ zhTetFinset t := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzy
            · exact hyw_sub (by simp)
            · rw [Finset.mem_singleton.mp hzy]; exact hyw_sub (by simp)
          by_cases hm0 : m = 0
          · subst hm0
            have ht_in : t ∈ tChainBdry u_0 :=
              (hChain0.2.2.2.2.2.1 t).mp ⟨ht_mem, hsub_uv, w,
                Finset.mem_sdiff.mpr ⟨hyw_sub (by simp), hw_nC⟩, hw_s⟩
            obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem ht_in
            have hidx_wc : idx < (wChainBdry u_0).length := by have := hChain0.2.1; omega
            rcases Finset.mem_insert.mp hq_e with rfl | hq3
            · rw [hj₂_eq]
              have hw_in_wc : w ∈ wChainBdry u_0 := by
                by_cases hr1 : idx + 1 < (wChainBdry u_0).length
                · have hteq := hChain0.2.2.2.2.2.2.2.1 idx hr1 hidx_lt
                  have hw_m : w ∈ zhTetFinset ((tChainBdry u_0)[idx]'hidx_lt) := hyw_sub (by simp)
                  rw [hteq] at hw_m
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
                  rcases hw_m with rfl | rfl | rfl | rfl
                  · exact False.elim (hw_nC hvu_mem_C2)
                  · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                  · exact List.getElem_mem (Nat.lt_of_succ_lt hr1)
                  · exact List.getElem_mem hr1
                · have hidx_L : idx = (tChainBdry u_0).length - 1 := by
                    have := hChain0.2.1; omega
                  obtain ⟨τ, hτ, hdir_u0, _, _⟩ := hArrow_unpack (hArrow_bdry 0 (by omega))
                  have hteq := hChain0.2.2.2.2.2.2.2.2 τ hτ (Or.inl hdir_u0) ht0L_lt hw0L_lt
                  have hw_m : w ∈ zhTetFinset ((tChainBdry u_0)[(tChainBdry u_0).length - 1]'ht0L_lt) := by
                    simpa [hidx_L] using hyw_sub (by simp)
                  rw [hteq] at hw_m
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
                  rcases hw_m with rfl | rfl | rfl | rfl
                  · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                  · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                  · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                  · exact List.getElem_mem hw0L_lt
              obtain ⟨rw_i, hrw_lt, rfl⟩ := List.getElem_of_mem hw_in_wc
              have hp_P1 : 2 * rw_i < P₁.length := by omega
              have heq_P1 : P₁[2 * rw_i]'hp_P1 = {vMap u, vMap u_0, (wChainBdry u_0)[rw_i]'hrw_lt} := by
                dsimp only [P₁]; rw [List.getElem_dropLast]
                exact (hfull0_get rw_i hrw_lt).1
              rw [show us[0]'hm_lt = u_0 from rfl, ← heq_P1]
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem _)))
            · rw [Finset.mem_singleton.mp hq3, hj₃_eq]
              by_cases hr1 : idx + 1 < (wChainBdry u_0).length
              · have hp_P1 : 2 * idx + 1 < P₁.length := by omega
                have heq_P1 : P₁[2 * idx + 1]'hp_P1 = zhTetFinset ((tChainBdry u_0)[idx]'hidx_lt) := by
                  dsimp only [P₁]; rw [List.getElem_dropLast]
                  exact (hfull0_get idx hidx_wc).2
                rw [← heq_P1]
                exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem _)))
              · have hidx_L : idx = (tChainBdry u_0).length - 1 := by
                  have := hChain0.2.1; omega
                have hcur : zhTetFinset ((tChainBdry u_0)[idx]'hidx_lt) = P₂[0]'hP2_pos := by
                  rw [hP2_first, ← hSeam_12_tet]
                  simp [hidx_L]
                rw [hcur]
                exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem _)))
          · by_cases hmk : m = k
            · subst hmk
              have ht_in : t ∈ tChainBdry u_k :=
                (hChaink.2.2.2.2.2.1 t).mp ⟨ht_mem, hsub_uv, w,
                  Finset.mem_sdiff.mpr ⟨hyw_sub (by simp), hw_nC⟩, hw_s⟩
              obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem ht_in
              have hidx_wc : idx < (wChainBdry u_k).length := by have := hChaink.2.1; omega
              rcases Finset.mem_insert.mp hq_e with rfl | hq3
              · rw [hj₂_eq]
                have hw_in_wc : w ∈ wChainBdry u_k := by
                  by_cases hr1 : idx + 1 < (wChainBdry u_k).length
                  · have hteq := hChaink.2.2.2.2.2.2.2.1 idx hr1 hidx_lt
                    have hw_m : w ∈ zhTetFinset ((tChainBdry u_k)[idx]'hidx_lt) := hyw_sub (by simp)
                    rw [hteq] at hw_m
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
                    rcases hw_m with rfl | rfl | rfl | rfl
                    · exact False.elim (hw_nC hvu_mem_C2)
                    · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                    · exact List.getElem_mem (Nat.lt_of_succ_lt hr1)
                    · exact List.getElem_mem hr1
                  · have hidx_L : idx = (tChainBdry u_k).length - 1 := by
                      have := hChaink.2.1; omega
                    obtain ⟨τ, hτ, _, hdir_ku, _⟩ := hArrow_unpack hArrow_k1
                    have hteq := hChaink.2.2.2.2.2.2.2.2 τ hτ (Or.inr hdir_ku) htkL_lt hwkL_lt
                    have hw_m : w ∈ zhTetFinset ((tChainBdry u_k)[(tChainBdry u_k).length - 1]'htkL_lt) := by
                      simpa [hidx_L] using hyw_sub (by simp)
                    rw [hteq] at hw_m
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
                    rcases hw_m with rfl | rfl | rfl | rfl
                    · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                    · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                    · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                    · exact List.getElem_mem hwkL_lt
                obtain ⟨rw_i, hrw_lt, rfl⟩ := List.getElem_of_mem hw_in_wc
                have hmem_fk : ({vMap u, vMap u_k, (wChainBdry u_k)[rw_i]'hrw_lt} : Finset (Fin K'.n)) ∈ full_k := by
                  rw [← (hfullk_get rw_i hrw_lt).1]
                  exact List.getElem_mem _
                exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr hmem_fk))
              · rw [Finset.mem_singleton.mp hq3, hj₃_eq]
                have hmem_fk : zhTetFinset ((tChainBdry u_k)[idx]'hidx_lt) ∈ full_k := by
                  rw [← (hfullk_get idx hidx_wc).2]
                  exact List.getElem_mem _
                exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr hmem_fk))
            · let im : Fin M_int := ⟨m - 1, by omega⟩
              have hm_eq : im.val + 1 = m := by dsimp only [im]; omega
              have hChain_m := hIntMid_nat m hm_lt hm0 (by omega)
              have ht_in : t ∈ tChainInt (us[m]'hm_lt) :=
                (hChain_m.2.2.2.2.2.2.2.2.1 t).mp ⟨ht_mem, hsub_uv, w,
                  Finset.mem_sdiff.mpr ⟨hyw_sub (by simp), hw_nC⟩, hw_s⟩
              obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem ht_in
              have hBeq := (hIntBlock_props (us[m]'hm_lt) (us[m - 1]'(by omega))
                (List.getElem_mem hm_lt) (by
                  have h := hArrow_bdry (m - 1) (by omega)
                  simpa [show m - 1 + 1 = m by omega] using h) hChain_m).1
              rcases Finset.mem_insert.mp hq_e with rfl | hq3
              · rw [hj₂_eq]
                have hw_in_wc : w ∈ wChainInt (us[m]'hm_lt) := by
                  by_cases hidx0 : idx = 0
                  · have harr_p : (us[m - 1]'(by omega), us[m]'hm_lt) ∈ combLinkArrows tris₂ u := by
                      have h := hArrow_bdry (m - 1) (by omega)
                      simpa [show m - 1 + 1 = m by omega] using h
                    obtain ⟨τ_R, hτ_R, _, hdir_vu, _⟩ := hArrow_unpack harr_p
                    have hw0_m : 0 < (wChainInt (us[m]'hm_lt)).length := by
                      have := hChain_m.2.2.2.1; have := hChain_m.2.2.2.2.1; omega
                    have hteq := hChain_m.2.2.2.2.2.2.2.2.2.1 τ_R hτ_R hdir_vu (by omega) hw0_m
                    have hw_m : w ∈ zhTetFinset ((tChainInt (us[m]'hm_lt))[0]'(by omega)) := by
                      simpa [hidx0] using hyw_sub (by simp)
                    rw [hteq] at hw_m
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
                    rcases hw_m with rfl | rfl | rfl | rfl
                    · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                    · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                    · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                    · exact List.getElem_mem hw0_m
                  · by_cases hidx_mid : idx < (wChainInt (us[m]'hm_lt)).length
                    · have hr' : (idx - 1) + 1 < (wChainInt (us[m]'hm_lt)).length := by omega
                      have hteq := hChain_m.2.2.2.2.2.2.2.2.2.2.1 (idx - 1) hr' (by omega)
                      have hw_m : w ∈ zhTetFinset ((tChainInt (us[m]'hm_lt))[(idx - 1) + 1]'(by omega)) := by
                        simpa [show idx - 1 + 1 = idx by omega] using hyw_sub (by simp)
                      rw [hteq] at hw_m
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
                      rcases hw_m with rfl | rfl | rfl | rfl
                      · exact False.elim (hw_nC hvu_mem_C2)
                      · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                      · exact List.getElem_mem (Nat.lt_of_succ_lt hr')
                      · exact List.getElem_mem hr'
                    · have hidx_L : idx = (tChainInt (us[m]'hm_lt)).length - 1 := by
                        have := hChain_m.2.2.2.2.1; omega
                      obtain ⟨τ_L, hτ_L, hdir_uv, _, _⟩ := hArrow_unpack (hArrow_bdry m (by omega))
                      have hwL_m : (wChainInt (us[m]'hm_lt)).length - 1 < (wChainInt (us[m]'hm_lt)).length := by
                        have := hChain_m.2.2.2.1; have := hChain_m.2.2.2.2.1; omega
                      have hteq := hChain_m.2.2.2.2.2.2.2.2.2.2.2 τ_L hτ_L hdir_uv (by omega) hwL_m
                      have hw_m : w ∈ zhTetFinset ((tChainInt (us[m]'hm_lt))[(tChainInt (us[m]'hm_lt)).length - 1]'(by omega)) := by
                        simpa [hidx_L] using hyw_sub (by simp)
                      rw [hteq] at hw_m
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_m
                      rcases hw_m with rfl | rfl | rfl | rfl
                      · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                      · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                      · exact False.elim (hw_nC (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
                      · exact List.getElem_mem hwL_m
                obtain ⟨rw_i, hrw_lt, rfl⟩ := List.getElem_of_mem hw_in_wc
                refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
                dsimp only [P₂]
                refine List.mem_flatMap.mpr ⟨im, List.mem_finRange im, ?_⟩
                have hF_eq : F_mid im = (cut2cIntEdgeRimSimps (vMap u) (vMap (us[m]'hm_lt))
                    (tChainInt (us[m]'hm_lt)) (wChainInt (us[m]'hm_lt))).dropLast := by
                  dsimp only [F_mid]; simp [hm_eq]
                rw [hF_eq, hBeq]
                exact List.mem_flatMap.mpr ⟨⟨rw_i, hrw_lt⟩, List.mem_finRange _, by simp⟩
              · rw [Finset.mem_singleton.mp hq3, hj₃_eq]
                by_cases hidx_wc : idx < (wChainInt (us[m]'hm_lt)).length
                · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
                  dsimp only [P₂]
                  refine List.mem_flatMap.mpr ⟨im, List.mem_finRange im, ?_⟩
                  have hF_eq : F_mid im = (cut2cIntEdgeRimSimps (vMap u) (vMap (us[m]'hm_lt))
                      (tChainInt (us[m]'hm_lt)) (wChainInt (us[m]'hm_lt))).dropLast := by
                    dsimp only [F_mid]; simp [hm_eq]
                  rw [hF_eq, hBeq]
                  exact List.mem_flatMap.mpr ⟨⟨idx, hidx_wc⟩, List.mem_finRange _, by simp⟩
                · have hidx_L : idx = (tChainInt (us[m]'hm_lt)).length - 1 := by
                    have := hChain_m.2.2.2.2.1; omega
                  by_cases hmk1 : m + 1 < k
                  · let inext : Fin M_int := ⟨m, by omega⟩
                    have hChain_n := hIntMid_nat (m + 1) (by omega) (by omega) (by omega)
                    have hwLa : (wChainInt (us[m]'hm_lt)).length - 1 < (wChainInt (us[m]'hm_lt)).length := by
                      have := hChain_m.2.2.2.1; have := hChain_m.2.2.2.2.1; omega
                    have h0n : 0 < (tChainInt (us[m + 1]'(by omega))).length := by
                      have := hChain_n.2.2.2.1; omega
                    obtain ⟨htet_eq, _, _⟩ := hSeam_int_int (us[m]'hm_lt) (us[m + 1]'(by omega))
                      (hArrow_bdry m (by omega)) hChain_m hChain_n (by omega) hwLa h0n
                    have hcur : zhTetFinset ((tChainInt (us[m]'hm_lt))[idx]'hidx_lt) =
                        (F_mid inext)[0]'(by have := (hBlk_mid inext).1; omega) := by
                      rw [(hBlk_mid inext).2.2.2.1 (by have := (hBlk_mid inext).1; omega) h0n]
                      simpa [hidx_L] using htet_eq
                    rw [hcur]
                    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
                    exact List.mem_flatMap.mpr ⟨inext, List.mem_finRange inext, List.getElem_mem _⟩
                  · have hm_k1 : m = k - 1 := by omega
                    subst hm_k1
                    have hcur : zhTetFinset ((tChainInt (us[k - 1]'hm_lt))[idx]'hidx_lt) = P₃[0]'(by omega) := by
                      rw [hP3_first, ← hSeam_23_tet]
                      simp [hidx_L]
                    rw [hcur]
                    exact List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem _))

      obtain ⟨cyc_lid, hmap_eq, hWalk, hNe, hConn⟩ :=
        hFinish_from_raw cyc_raw hraw_len3 hraw_nd hraw_adj hraw_close hraw_cover
      refine ⟨cyc_lid, hWalk, hNe, hConn,
        fun hu_int => False.elim (hu_bdry.elim hu_int.1 hu_int.2), ?_⟩
      intro h0' hL' bChain _ hbChain
      have hb_eq : bChain = bChain₀ := hbChain₀_uniq bChain hbChain
      rw [hb_eq]
      exact hmap_eq
  obtain ⟨cyc_lid, hWalk, hBdryNe, hBdryConn, hIntWalkEq, hBdryWalkEq⟩ := hRim
  refine ⟨cyc_lid, ?_, hWalk, hIntWalkEq, hBdryWalkEq⟩
  clear hWalk hIntWalkEq hBdryWalkEq cyc_lid hFan
    tChainInt wChainInt tChainBdry wChainBdry hIntGiven hBdryGiven
  have hLinksConn :
      let N := cut2cSdCard K'
      let L_lid := cut2cLidTris K' h' c₁ vMap u b
      (∀ v ∈ surf2Verts N L_lid,
        let lkEdges := (L_lid.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N L_lid, v ∈ e) →
          (lkVerts.filter (fun q => (lkEdges.filter (fun s => decide (q ∈ s))).length = 1)).card = 2 ∧
          ∀ q ∈ lkVerts,
            (lkEdges.filter (fun s => decide (q ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (q ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N L_lid, v ∈ e) →
          ∀ q ∈ lkVerts, (lkEdges.filter (fun s => decide (q ∈ s))).length = 2)) ∧
      IsSimpleGraphConn (surf2Verts N L_lid) L_lid := by
    clear hus_len hus_nodup hu_not_us hArcUniq hBdryNe hBdryConn
    let N := cut2cSdCard K'
    let L_lid := cut2cLidTris K' h' c₁ vMap u b
    let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
    let B_u : Finset (Fin K'.n) := (us.map vMap).toFinset
    let D_b : List (Finset (Fin K'.n)) := cut2clHemiTris K' h' c₁ vMap u b
    let V_D : Finset (Fin K'.n) := surf2Verts K'.n D_b
    let V_int : Finset (Fin K'.n) := V_D \ B_u
    let E_D : Finset (Finset (Fin K'.n)) := surf2Edges K'.n D_b
    let E_α : Finset (Finset (Fin K'.n)) :=
      if u ∉ cyc₂_m ∧ u ∉ cyc₂_p then
        ((List.finRange us.length).map (fun i =>
          ({vMap (us[i.val]'i.isLt),
            vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
            Finset (Fin K'.n)))).toFinset
      else
        ((List.finRange (us.length - 1)).map (fun i =>
          ({vMap (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))),
            vMap (us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))} :
            Finset (Fin K'.n)))).toFinset
    let E_bdryK : Finset (Finset (Fin K'.n)) := by
      classical exact E_D.filter (fun e => ¬ (e ⊆ B_u) ∧ K'.isBdryFace (insert (vMap u) e))
    have hEbk_mem : ∀ e : Finset (Fin K'.n),
        e ∈ E_bdryK ↔ e ∈ E_D ∧ ¬ (e ⊆ B_u) ∧ K'.isBdryFace (insert (vMap u) e) :=
      fun _ => by classical exact Finset.mem_filter
    rcases hCore with ⟨_, hFC1, _⟩
    rcases hHemi with ⟨_, hDb_nodup, hDb_mem, _, hVD_inter_C2, hBu_sub_VD, _,
      hVint_iff, _, _, _, hEα_iff, hBdryD_eq, _, hMult_D, _, _, hVint_conn⟩
    rcases hBase with ⟨hL_ne, _, hL_card3, hSimp_inj, _, hL_mem, hVert_grade,
      hVert2, hVert3, hVert4, hEdge_mult12, _, hMult23_eq1, _, _, hBdry_lid_iff⟩
    change Function.Injective (cut2cldSimpOf K') at hSimp_inj
    have hvu_not_f_of : ∀ f ∈ D_b, (vMap u) ∉ f := fun f hf => (hDb_mem f hf).2.1
    have hvu_mem_C2 : (vMap u) ∈ C'₂ := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
    have hvu_not_VD : (vMap u) ∉ V_D := by
      intro hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨f, hf, hvf⟩
      exact (hDb_mem f hf).2.1 hvf
    have hvu_not_Bu : (vMap u) ∉ B_u := fun h => hvu_not_VD (hBu_sub_VD h)
    have hBu_sub_C2 : B_u ⊆ C'₂ := by
      change (us.map vMap).toFinset ⊆ Finset.univ.image vMap
      rw [← hVD_inter_C2]
      exact Finset.inter_subset_right
    have hf_sub_VD : ∀ f ∈ D_b, f ⊆ V_D := by
      intro f hf z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, f, hf, hz⟩
    have he_sub_VD : ∀ e ∈ E_D, e ⊆ V_D := by
      intro e he z hz
      rcases (Finset.mem_filter.mp he).2.2 with ⟨f, hf, hef⟩
      exact hf_sub_VD f hf (hef hz)
    have hvu_not_e : ∀ e ∈ E_D, (vMap u) ∉ e := fun e he hve => hvu_not_VD (he_sub_VD e he hve)
    let jOf : ∀ s : Finset (Fin K'.n), s ∈ cut2cSdFinset K' → Fin N :=
      fun s hs => cut2cSdEquiv K' ⟨s, hs⟩
    have hjOf_simp : ∀ (s : Finset (Fin K'.n)) (hs : s ∈ cut2cSdFinset K'),
        (cut2cldSimpOf K') (jOf s hs) = s := by
      intro s hs
      show ((cut2cSdEquiv K').symm (cut2cSdEquiv K' ⟨s, hs⟩)).1 = s
      simp
    have hDb_tet : ∀ f ∈ D_b, ∃ t ∈ K'.tets,
        (vMap u) ∈ zhTetFinset t ∧ f = zhTetFinset t \ {(vMap u)} ∧ insert (vMap u) f = zhTetFinset t := by
      intro f hf
      have hf' : f ∈ cut2clHemiTris K' h' c₁ vMap u b := hf
      dsimp only [cut2clHemiTris] at hf'
      rcases List.mem_map.mp hf' with ⟨t, ht_filt, rfl⟩
      have ht_mem : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
      have hvu_t : (vMap u) ∈ zhTetFinset t := by
        have hd := (List.mem_filter.mp ht_filt).2
        classical exact (of_decide_eq_true hd).1
      refine ⟨t, ht_mem, hvu_t, rfl, ?_⟩
      rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hvu_t]
    have hsd_of_f : ∀ f ∈ D_b, ∀ s : Finset (Fin K'.n),
        s.Nonempty → s ⊆ insert (vMap u) f → s ∈ cut2cSdFinset K' := by
      intro f hf s hs_ne hs_sub
      rcases hDb_tet f hf with ⟨t, ht_mem, _, _, hins_eq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ne, t, ht_mem, hs_sub.trans (by rw [hins_eq])⟩
    have hsd_v2 : ∀ w ∈ V_int, ({(vMap u), w} : Finset (Fin K'.n)) ∈ cut2cSdFinset K' := by
      intro w hw
      rcases ((hVint_iff w).mp hw).2.2 with ⟨f, hf, hwf⟩
      refine hsd_of_f f hf {(vMap u), w} ⟨(vMap u), by simp⟩ ?_
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_insert_self (vMap u) f
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_insert_of_mem hwf
    have hsd_v3 : ∀ e ∈ E_D, insert (vMap u) e ∈ cut2cSdFinset K' := by
      intro e he
      rcases (Finset.mem_filter.mp he).2.2 with ⟨f, hf, hef⟩
      exact hsd_of_f f hf (insert (vMap u) e) ⟨(vMap u), Finset.mem_insert_self (vMap u) e⟩
        (Finset.insert_subset_insert (vMap u) hef)
    have hsd_v4 : ∀ f ∈ D_b, insert (vMap u) f ∈ cut2cSdFinset K' := by
      intro f hf
      exact hsd_of_f f hf (insert (vMap u) f) ⟨(vMap u), Finset.mem_insert_self (vMap u) f⟩ Finset.Subset.rfl
    have hUniv_lkVerts : ∀ (M : ℕ) (tris : List (Finset (Fin M))) (v q : Fin M),
        (∃ s ∈ (tris.filter (fun τ => decide (v ∈ τ))).map (fun τ => τ \ {v}), q ∈ s) ↔
        ({v, q} : Finset (Fin M)) ∈ surf2Edges M tris := by
      intro M tris v q
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, surf2Edges,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, ⟨τ, ⟨hτ, hvτ⟩, rfl⟩, hqs⟩
        have hqτ : q ∈ τ := (Finset.mem_sdiff.mp hqs).1
        have hqv : q ≠ v := by
          have hnot := (Finset.mem_sdiff.mp hqs).2
          exact fun h => hnot (Finset.mem_singleton.mpr h)
        refine ⟨Finset.card_pair hqv.symm, τ, hτ, ?_⟩
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hvτ, hqτ⟩
      · rintro ⟨hcard2, τ, hτ, hvq_sub⟩
        have hvq_ne : v ≠ q := by
          intro h
          subst h
          simp at hcard2
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hvq_sub
        refine ⟨τ \ {v}, ⟨τ, ⟨hτ, hvq_sub.1⟩, rfl⟩, ?_⟩
        exact Finset.mem_sdiff.mpr ⟨hvq_sub.2, Finset.notMem_singleton.mpr hvq_ne.symm⟩
    have hUniv_lkDeg : ∀ (M : ℕ) (tris : List (Finset (Fin M))) (v q : Fin M),
        ({v, q} : Finset (Fin M)) ∈ surf2Edges M tris →
        (((tris.filter (fun τ => decide (v ∈ τ))).map (fun τ => τ \ {v})).filter
          (fun s => decide (q ∈ s))).length =
        (tris.filter (fun τ => decide (({v, q} : Finset (Fin M)) ⊆ τ))).length := by
      intro M tris v q hvq_edge
      have hcard2 : ({v, q} : Finset (Fin M)).card = 2 := (Finset.mem_filter.mp hvq_edge).2.1
      have hqv : q ≠ v := by
        intro h
        subst h
        simp at hcard2
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro τ _
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
        Finset.mem_sdiff, Finset.mem_singleton, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      exact ⟨fun ⟨⟨hq, _⟩, hv⟩ => ⟨hv, hq⟩, fun ⟨hv, hq⟩ => ⟨⟨hq, hqv⟩, hv⟩⟩
    have hUniv_deg1_iff : ∀ (M : ℕ) (tris : List (Finset (Fin M))) (v q : Fin M),
        ((∃ s ∈ (tris.filter (fun τ => decide (v ∈ τ))).map (fun τ => τ \ {v}), q ∈ s) ∧
          (((tris.filter (fun τ => decide (v ∈ τ))).map (fun τ => τ \ {v})).filter
            (fun s => decide (q ∈ s))).length = 1) ↔
        ({v, q} : Finset (Fin M)) ∈ surf2BdryEdges M tris := by
      intro M tris v q
      rw [hUniv_lkVerts]
      simp only [surf2BdryEdges, Finset.mem_filter]
      constructor
      · rintro ⟨hvq_edge, hlen1⟩
        exact ⟨hvq_edge, by rwa [← hUniv_lkDeg M tris v q hvq_edge]⟩
      · rintro ⟨hvq_edge, hlen1⟩
        exact ⟨hvq_edge, by rwa [hUniv_lkDeg M tris v q hvq_edge]⟩
    have hReflTrans_symm : ∀ {M : ℕ} {cells : List (Finset (Fin M))} {a b : Fin M},
        Relation.ReflTransGen (fun x y => ∃ s ∈ cells, x ∈ s ∧ y ∈ s) a b →
        Relation.ReflTransGen (fun x y => ∃ s ∈ cells, x ∈ s ∧ y ∈ s) b a := by
      intro M cells a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        rcases hbc with ⟨s, hs, hb_mem, hc_mem⟩
        exact Relation.ReflTransGen.head ⟨s, hs, hc_mem, hb_mem⟩ ih
    have hTri_mk : ∀ (f : Finset (Fin K'.n)) (hf : f ∈ D_b)
        (w : Fin K'.n) (hw_f : w ∈ f) (hw_int : w ∈ V_int)
        (x : Fin K'.n) (hx : x ∈ f \ {w}),
        ({jOf {(vMap u), w} (hsd_v2 w hw_int),
          jOf {(vMap u), w, x} (hsd_of_f f hf {(vMap u), w, x} ⟨(vMap u), by simp⟩ (by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz1
            · exact Finset.mem_insert_self (vMap u) f
            · rcases Finset.mem_insert.mp hz1 with rfl | hz2
              · exact Finset.mem_insert_of_mem hw_f
              · rw [Finset.mem_singleton.mp hz2]
                exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hx).1)),
          jOf (insert (vMap u) f) (hsd_v4 f hf)} : Finset (Fin N)) ∈ L_lid := by
      intro f hf w hw_f hw_int x hx
      refine (hL_mem _).mpr ⟨_, _, _, f, w, x, hf, Finset.mem_inter.mpr ⟨hw_f, hw_int⟩, hx,
        hjOf_simp _ _, hjOf_simp _ _, hjOf_simp _ _, rfl⟩
    constructor
    · intro v hv
      let lkEdges := (L_lid.filter (fun τ => decide (v ∈ τ))).map (fun τ => τ \ {v})
      let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
      let S_deg1 := lkVerts.filter (fun q => (lkEdges.filter (fun s => decide (q ∈ s))).length = 1)
      have hS1_iff : ∀ q : Fin N, q ∈ S_deg1 ↔ ({v, q} : Finset (Fin N)) ∈ surf2BdryEdges N L_lid := by
        intro q
        simp only [S_deg1, lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hUniv_deg1_iff N L_lid v q
      have hdeg12 : ∀ q ∈ lkVerts,
          (lkEdges.filter (fun s => decide (q ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (q ∈ s))).length = 2 := by
        intro q hq
        have hvq_edge : ({v, q} : Finset (Fin N)) ∈ surf2Edges N L_lid :=
          (hUniv_lkVerts N L_lid v q).mp (Finset.mem_filter.mp hq).2
        rw [hUniv_lkDeg N L_lid v q hvq_edge]
        exact hEdge_mult12 {v, q} hvq_edge
      have hint_deg2 : (¬ ∃ e ∈ surf2BdryEdges N L_lid, v ∈ e) →
          ∀ q ∈ lkVerts, (lkEdges.filter (fun s => decide (q ∈ s))).length = 2 := by
        intro hno_bdry q hq
        rcases hdeg12 q hq with h1 | h2
        · exfalso
          have hq_deg1 : q ∈ S_deg1 := Finset.mem_filter.mpr ⟨hq, h1⟩
          have hvq_bdry : ({v, q} : Finset (Fin N)) ∈ surf2BdryEdges N L_lid :=
            (hS1_iff q).mp hq_deg1
          exact hno_bdry ⟨{v, q}, hvq_bdry, Finset.mem_insert_self v {q}⟩
        · exact h2
      suffices hMain : IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges N L_lid, v ∈ e) → S_deg1.card = 2) by
        exact ⟨hMain.1, fun hb => ⟨hMain.2 hb, hdeg12⟩, hint_deg2⟩
      have hlkVerts_ne : lkVerts.Nonempty := by
        rcases (Finset.mem_filter.mp hv).2 with ⟨τ, hτ, hvτ⟩
        have hcard_sdiff : (τ \ {v}).card = 2 := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hvτ, hL_card3 τ hτ]
        obtain ⟨q, hq_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (τ \ {v}).card)
        refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, τ \ {v}, ?_, hq_sdiff⟩⟩
        exact List.mem_map.mpr ⟨τ, List.mem_filter.mpr ⟨hτ, decide_eq_true hvτ⟩, rfl⟩
      have hlk_adj_of_tri : ∀ {τ : Finset (Fin N)} {q₁ q₂ : Fin N},
          τ ∈ L_lid → v ∈ τ → q₁ ∈ τ → q₂ ∈ τ → q₁ ≠ v → q₂ ≠ v →
          ∃ s ∈ lkEdges, q₁ ∈ s ∧ q₂ ∈ s := by
        intro τ q₁ q₂ hτ hvτ hq₁ hq₂ hne₁ hne₂
        refine ⟨τ \ {v}, List.mem_map.mpr ⟨τ, List.mem_filter.mpr ⟨hτ, decide_eq_true hvτ⟩, rfl⟩,
          Finset.mem_sdiff.mpr ⟨hq₁, Finset.notMem_singleton.mpr hne₁⟩,
          Finset.mem_sdiff.mpr ⟨hq₂, Finset.notMem_singleton.mpr hne₂⟩⟩
      rcases (hVert_grade v hv).2 with hcard2 | hcard3 | hcard4
      · obtain ⟨w, hw_int, hv_eq⟩ := (hVert2 ((cut2cldSimpOf K') v)).mp ⟨v, hv, hcard2, rfl⟩
        rcases (hVint_iff w).mp hw_int with ⟨hw_not_C2, hw_side, _⟩
        let lkTris := (K'.tets.filter (fun t => decide ((vMap u) ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {(vMap u)})
        have hlkTris_w : lkTris.filter (fun f => decide (w ∈ f)) =
            D_b.filter (fun f => decide (w ∈ f)) := by
          dsimp only [lkTris, D_b, cut2clHemiTris]
          rw [List.filter_map, List.filter_map]
          congr 1
          rw [List.filter_filter, List.filter_filter]
          apply List.filter_congr
          intro t _
          rw [Bool.eq_iff_iff]
          classical
          simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
            Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hw_t, hw_ne⟩, hv_t⟩
            exact ⟨⟨hw_t, hw_ne⟩, hv_t, w, ⟨hw_t, hw_not_C2⟩, hw_side⟩
          · rintro ⟨⟨hw_t, hw_ne⟩, hv_t, _⟩
            exact ⟨⟨hw_t, hw_ne⟩, hv_t⟩
        let E_w := (lkTris.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
        let V_w := Finset.univ.filter (fun x => ∃ s ∈ E_w, x ∈ s)
        have hw_mem_lkV : w ∈ surf2Verts K'.n lkTris := by
          rcases ((hVint_iff w).mp hw_int).2.2 with ⟨f, hf_Db, hwf⟩
          have hf_filt : f ∈ lkTris.filter (fun g => decide (w ∈ g)) := by
            rw [hlkTris_w]
            exact List.mem_filter.mpr ⟨hf_Db, decide_eq_true hwf⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, f, (List.mem_filter.mp hf_filt).1, hwf⟩
        have hVw_conn : IsSimpleGraphConn V_w E_w := by
          have hFC1_vu := hFC1.2.2.2.2.2.2 (vMap u)
          by_cases hvu_bdry : ∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ (vMap u) ∈ f_b
          · exact ((hFC1_vu.2 hvu_bdry).1.2.2.2.2.1 w hw_mem_lkV).1
          · have hno : ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → (vMap u) ∉ f_b :=
              fun f_b hf_b hmem => hvu_bdry ⟨f_b, hf_b, hmem⟩
            exact ((hFC1_vu.1 hno).1.2.2.2.2 w hw_mem_lkV).1
        have hx_mem_sd : ∀ x ∈ V_w, ({(vMap u), w, x} : Finset (Fin K'.n)) ∈ cut2cSdFinset K' := by
          intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨s, hs_Ew, hxs⟩
          rcases List.mem_map.mp hs_Ew with ⟨f, hf_lk_filt, rfl⟩
          rw [hlkTris_w] at hf_lk_filt
          have hf_Db : f ∈ D_b := (List.mem_filter.mp hf_lk_filt).1
          have hwf : w ∈ f := of_decide_eq_true (List.mem_filter.mp hf_lk_filt).2
          refine hsd_of_f f hf_Db {(vMap u), w, x} ⟨(vMap u), by simp⟩ ?_
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact Finset.mem_insert_self (vMap u) f
          · rcases Finset.mem_insert.mp hz1 with rfl | hz2
            · exact Finset.mem_insert_of_mem hwf
            · rw [Finset.mem_singleton.mp hz2]
              exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hxs).1
        have hLift_Vw : ∀ (x₁ : Fin K'.n) (hx₁ : x₁ ∈ V_w) (x₂ : Fin K'.n) (hx₂ : x₂ ∈ V_w),
            Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s)
              (jOf {(vMap u), w, x₁} (hx_mem_sd x₁ hx₁))
              (jOf {(vMap u), w, x₂} (hx_mem_sd x₂ hx₂)) := by
          intro x₁ hx₁ x₂ hx₂
          have hpath := hVw_conn.2 x₁ hx₁ x₂ hx₂
          induction hpath with
          | refl => exact Relation.ReflTransGen.refl
          | @tail b_x c_x _ hbc ih =>
            rcases hbc with ⟨s, hs_Ew, hb_s, hc_s⟩
            rcases List.mem_map.mp hs_Ew with ⟨f, hf_lk_filt, rfl⟩
            rw [hlkTris_w] at hf_lk_filt
            have hf_Db : f ∈ D_b := (List.mem_filter.mp hf_lk_filt).1
            have hwf : w ∈ f := of_decide_eq_true (List.mem_filter.mp hf_lk_filt).2
            have hb_Vw : b_x ∈ V_w := Finset.mem_filter.mpr ⟨Finset.mem_univ b_x, f \ {w}, hs_Ew, hb_s⟩
            have hc_Vw : c_x ∈ V_w := Finset.mem_filter.mpr ⟨Finset.mem_univ c_x, f \ {w}, hs_Ew, hc_s⟩
            have hv_eq_j1 : jOf {(vMap u), w} (hsd_v2 w hw_int) = v :=
              hSimp_inj (by rw [hjOf_simp, hv_eq])
            let j_b := jOf {(vMap u), w, b_x} (hx_mem_sd b_x hb_Vw)
            let j_c := jOf {(vMap u), w, c_x} (hx_mem_sd c_x hc_Vw)
            let j_f := jOf (insert (vMap u) f) (hsd_v4 f hf_Db)
            have htri_b : ({v, j_b, j_f} : Finset (Fin N)) ∈ L_lid := by
              have h := hTri_mk f hf_Db w hwf hw_int b_x hb_s
              rwa [hv_eq_j1] at h
            have htri_c : ({v, j_c, j_f} : Finset (Fin N)) ∈ L_lid := by
              have h := hTri_mk f hf_Db w hwf hw_int c_x hc_s
              rwa [hv_eq_j1] at h
            have hcard_jf : ((cut2cldSimpOf K') j_f).card = 4 := by
              rw [hjOf_simp, Finset.card_insert_of_notMem (hvu_not_f_of f hf_Db), (hDb_mem f hf_Db).1]
            have hjb_ne_v : j_b ≠ v := by
              intro h
              have hbw : b_x ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hb_s).2
              have hb_vu : b_x ≠ (vMap u) := fun h' => hvu_not_f_of f hf_Db (h' ▸ (Finset.mem_sdiff.mp hb_s).1)
              have hvu_w : (vMap u) ≠ w := fun h' => hw_not_C2 (h' ▸ hvu_mem_C2)
              have hc3 : ((cut2cldSimpOf K') j_b).card = 3 := by
                rw [hjOf_simp, Finset.card_insert_of_notMem (by simp [hvu_w, hb_vu.symm]),
                  Finset.card_pair hbw.symm]
              rw [h] at hc3; omega
            have hjc_ne_v : j_c ≠ v := by
              intro h
              have hcw : c_x ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hc_s).2
              have hc_vu : c_x ≠ (vMap u) := fun h' => hvu_not_f_of f hf_Db (h' ▸ (Finset.mem_sdiff.mp hc_s).1)
              have hvu_w : (vMap u) ≠ w := fun h' => hw_not_C2 (h' ▸ hvu_mem_C2)
              have hc3 : ((cut2cldSimpOf K') j_c).card = 3 := by
                rw [hjOf_simp, Finset.card_insert_of_notMem (by simp [hvu_w, hc_vu.symm]),
                  Finset.card_pair hcw.symm]
              rw [h] at hc3; omega
            have hjf_ne_v : j_f ≠ v := fun h => by rw [h] at hcard_jf; omega
            have hstep1 := hlk_adj_of_tri htri_b (by simp) (by simp) (by simp) hjb_ne_v hjf_ne_v
            have hstep2 := hlk_adj_of_tri htri_c (by simp) (by simp) (by simp) hjf_ne_v hjc_ne_v
            exact (ih hb_Vw).tail hstep1 |>.tail hstep2
        have hq_to_Vw : ∀ q ∈ lkVerts, ∃ (x : Fin K'.n) (hx : x ∈ V_w),
            Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s)
              q (jOf {(vMap u), w, x} (hx_mem_sd x hx)) := by
          intro q hq
          rcases (Finset.mem_filter.mp hq).2 with ⟨s, hs_lk, hqs⟩
          rcases List.mem_map.mp hs_lk with ⟨τ, hτ_filt, rfl⟩
          have hτ : τ ∈ L_lid := (List.mem_filter.mp hτ_filt).1
          have hvτ : v ∈ τ := of_decide_eq_true (List.mem_filter.mp hτ_filt).2
          have hqv : q ≠ v := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hqs).2
          have hqτ : q ∈ τ := (Finset.mem_sdiff.mp hqs).1
          rcases (hL_mem τ).mp hτ with ⟨j₁, j₂, j₃, f, w', x, hf_Db, hw'_inter, hx_sdiff,
            hj₁_eq, hj₂_eq, hj₃_eq, rfl⟩
          have hw'_f : w' ∈ f := (Finset.mem_inter.mp hw'_inter).1
          have hw'_int : w' ∈ V_int := (Finset.mem_inter.mp hw'_inter).2
          have hw'_not_C2 : w' ∉ C'₂ := ((hVint_iff w').mp hw'_int).1
          have hvu_w' : (vMap u) ≠ w' := fun h => hw'_not_C2 (h ▸ hvu_mem_C2)
          have hxw' : x ≠ w' := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx_sdiff).2
          have hx_vu : x ≠ (vMap u) := fun h => hvu_not_f_of f hf_Db (h ▸ (Finset.mem_sdiff.mp hx_sdiff).1)
          have hc_j2 : ((cut2cldSimpOf K') j₂).card = 3 := by
            rw [hj₂_eq, Finset.card_insert_of_notMem (by simp [hvu_w', hx_vu.symm]),
              Finset.card_pair hxw'.symm]
          have hc_j3 : ((cut2cldSimpOf K') j₃).card = 4 := by
            rw [hj₃_eq, Finset.card_insert_of_notMem (hvu_not_f_of f hf_Db), (hDb_mem f hf_Db).1]
          have hv_eq_j1 : v = j₁ := by
            rcases Finset.mem_insert.mp hvτ with rfl | hv23
            · rfl
            · rcases Finset.mem_insert.mp hv23 with rfl | hv3
              · omega
              · rw [Finset.mem_singleton.mp hv3] at hcard2; omega
          subst hv_eq_j1
          have hw_eq_w' : w = w' := by
            have heq : ({(vMap u), w} : Finset (Fin K'.n)) = {(vMap u), w'} := hv_eq.symm.trans hj₁_eq
            have hw'_mem : w' ∈ ({(vMap u), w} : Finset (Fin K'.n)) := by rw [heq]; simp
            rcases Finset.mem_insert.mp hw'_mem with rfl | hw'_eq
            · exact False.elim (hw'_not_C2 hvu_mem_C2)
            · exact (Finset.mem_singleton.mp hw'_eq).symm
          subst hw_eq_w'
          have hx_Vw : x ∈ V_w := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, f \ {w}, ?_, hx_sdiff⟩
            refine List.mem_map.mpr ⟨f, ?_, rfl⟩
            rw [hlkTris_w]
            exact List.mem_filter.mpr ⟨hf_Db, decide_eq_true hw'_f⟩
          have hj₂_target : j₂ = jOf {(vMap u), w, x} (hx_mem_sd x hx_Vw) :=
            hSimp_inj (by rw [hj₂_eq, hjOf_simp])
          rcases Finset.mem_insert.mp hqτ with rfl | hq23
          · exact False.elim (hqv rfl)
          · rcases Finset.mem_insert.mp hq23 with rfl | hq3
            · exact ⟨x, hx_Vw, hj₂_target ▸ Relation.ReflTransGen.refl⟩
            · have hq_eq_j3 : q = j₃ := Finset.mem_singleton.mp hq3
              refine ⟨x, hx_Vw, ?_⟩
              rw [← hj₂_target]
              have hj2_ne_v : j₂ ≠ v := fun h => by rw [h] at hc_j2; omega
              exact Relation.ReflTransGen.single
                (hlk_adj_of_tri hτ (by simp) (by simp [hq_eq_j3]) (by simp) hqv hj2_ne_v)
        constructor
        · refine ⟨hlkVerts_ne, ?_⟩
          intro q₁ hq₁ q₂ hq₂
          obtain ⟨x₁, hx₁, hp₁⟩ := hq_to_Vw q₁ hq₁
          obtain ⟨x₂, hx₂, hp₂⟩ := hq_to_Vw q₂ hq₂
          exact hp₁.trans ((hLift_Vw x₁ hx₁ x₂ hx₂).trans (hReflTrans_symm hp₂))
        · rintro ⟨e₀, he₀_bdry, hv_e₀⟩
          have hS1_mem : ∀ q : Fin N, q ∈ S_deg1 →
              ∃ x : Fin K'.n, ({w, x} : Finset (Fin K'.n)) ∈ E_bdryK ∧
                (cut2cldSimpOf K') q = {(vMap u), w, x} := by
            intro q hq_S1
            have hvq_bdry : ({v, q} : Finset (Fin N)) ∈ surf2BdryEdges N L_lid :=
              (hS1_iff q).mp hq_S1
            rcases (hBdry_lid_iff {v, q}).mp hvq_bdry with
              ⟨j₁, j₂, e, w', he_bdryK, hw'_inter, hj₁_eq, hj₂_eq, hvq_eq⟩ |
              ⟨j₂, j₃, t, y, w', ht_mem, hy_Bu, hw'_int, _, hj₂_eq, hj₃_eq, hvq_eq⟩
            · have he_D : e ∈ E_D := ((hEbk_mem e).mp he_bdryK).1
              have hc_j2 : ((cut2cldSimpOf K') j₂).card = 3 := by
                rw [hj₂_eq, Finset.card_insert_of_notMem (hvu_not_e e he_D),
                  (Finset.mem_filter.mp he_D).2.1]
              have hv_in : v ∈ ({j₁, j₂} : Finset (Fin N)) := by rw [← hvq_eq]; simp
              have hv_eq_j1 : v = j₁ := by
                rcases Finset.mem_insert.mp hv_in with rfl | hv_j2
                · rfl
                · rw [Finset.mem_singleton.mp hv_j2] at hcard2; omega
              subst hv_eq_j1
              have hq_in : q ∈ ({v, j₂} : Finset (Fin N)) := by rw [← hvq_eq]; simp
              have hq_eq_j2 : q = j₂ := by
                rcases Finset.mem_insert.mp hq_in with hqv_eq | hq_j2
                · rw [hqv_eq] at hvq_bdry
                  have hc2 : ({v, v} : Finset (Fin N)).card = 2 := by
                    have hed := (Finset.mem_filter.mp hvq_bdry).1
                    exact (Finset.mem_filter.mp hed).2.1
                  simp at hc2
                · exact Finset.mem_singleton.mp hq_j2
              subst hq_eq_j2
              have hw'_int : w' ∈ V_int := (Finset.mem_inter.mp hw'_inter).2
              have hw'_not_C2 : w' ∉ C'₂ := ((hVint_iff w').mp hw'_int).1
              have hw_eq_w' : w = w' := by
                have heq : ({(vMap u), w} : Finset (Fin K'.n)) = {(vMap u), w'} := hv_eq.symm.trans hj₁_eq
                have hm : w' ∈ ({(vMap u), w} : Finset (Fin K'.n)) := by rw [heq]; simp
                rcases Finset.mem_insert.mp hm with rfl | hm'
                · exact False.elim (hw'_not_C2 hvu_mem_C2)
                · exact (Finset.mem_singleton.mp hm').symm
              subst hw_eq_w'
              have hw_e : w ∈ e := (Finset.mem_inter.mp hw'_inter).1
              have hcard_es : (e \ {w}).card = 1 := by
                rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hw_e,
                  (Finset.mem_filter.mp he_D).2.1]
              obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard_es
              have he_eq : e = {w, x} := by
                have h1 : insert w (e \ {w}) = e := by
                  rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hw_e]
                rw [hx_eq] at h1
                exact h1.symm
              refine ⟨x, by rwa [← he_eq], ?_⟩
              rw [hj₂_eq, he_eq]
            · exfalso
              have hy_C2 : y ∈ C'₂ := hBu_sub_C2 hy_Bu
              have hw'_not_C2 : w' ∉ C'₂ := ((hVint_iff w').mp hw'_int).1
              have hc_j2 : ((cut2cldSimpOf K') j₂).card = 3 := by
                have hvu_y : (vMap u) ≠ y := fun h => hvu_not_Bu (h ▸ hy_Bu)
                have hvu_w' : (vMap u) ≠ w' := fun h => hw'_not_C2 (h ▸ hvu_mem_C2)
                have hy_w' : y ≠ w' := fun h => hw'_not_C2 (h ▸ hy_C2)
                rw [hj₂_eq, Finset.card_insert_of_notMem (by simp [hvu_y, hvu_w']),
                  Finset.card_pair hy_w']
              have hc_j3 : ((cut2cldSimpOf K') j₃).card = 4 := by
                rw [hj₃_eq, hFC1.2.2.1 t ht_mem]
              have hv_in : v ∈ ({j₂, j₃} : Finset (Fin N)) := by rw [← hvq_eq]; simp
              rcases Finset.mem_insert.mp hv_in with rfl | hv_j3
              · omega
              · rw [Finset.mem_singleton.mp hv_j3] at hcard2; omega
          have he₀_card2 : e₀.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₀_bdry).1).2.1
          have hcard_e0s : (e₀ \ {v}).card = 1 := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_e₀, he₀_card2]
          obtain ⟨q₀, hq₀_eq⟩ := Finset.card_eq_one.mp hcard_e0s
          have he₀_pair : ({v, q₀} : Finset (Fin N)) = e₀ := by
            rw [← hq₀_eq, Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv_e₀]
          have hq₀_S1 : q₀ ∈ S_deg1 :=
            (hS1_iff q₀).mpr (by rwa [he₀_pair])
          obtain ⟨x₀, hx₀_bdryK, _⟩ := hS1_mem q₀ hq₀_S1
          have hvu_bdry : ∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ (vMap u) ∈ f_b :=
            ⟨insert (vMap u) {w, x₀}, ((hEbk_mem {w, x₀}).mp hx₀_bdryK).2.2,
              Finset.mem_insert_self (vMap u) {w, x₀}⟩
          obtain ⟨hDisk_lk, hlkBdry_iff, _⟩ := (hFC1.2.2.2.2.2.2 (vMap u)).2 hvu_bdry
          let S_w := V_w.filter (fun x => (E_w.filter (fun s => decide (x ∈ s))).length = 1)
          have hSw_iff : ∀ x : Fin K'.n, x ∈ S_w ↔ ({w, x} : Finset (Fin K'.n)) ∈ surf2BdryEdges K'.n lkTris := by
            intro x
            simp only [S_w, V_w, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hUniv_deg1_iff K'.n lkTris w x
          have hwx_bdry_iff : ∀ x : Fin K'.n,
              x ∈ S_w ↔ ({w, x} : Finset (Fin K'.n)) ∈ E_bdryK := by
            intro x
            rw [hSw_iff x]
            constructor
            · intro hwx_bdry
              have hwx_edge : ({w, x} : Finset (Fin K'.n)) ∈ surf2Edges K'.n lkTris :=
                (Finset.mem_filter.mp hwx_bdry).1
              obtain ⟨hcard_wx, hvu_not_wx, hbdryF⟩ := (hlkBdry_iff {w, x}).mp hwx_bdry
              rcases (Finset.mem_filter.mp hwx_edge).2.2 with ⟨f, hf_lk, hwx_f⟩
              have hwf : w ∈ f := hwx_f (Finset.mem_insert_self w {x})
              have hf_Db : f ∈ D_b := by
                have hfilt : f ∈ lkTris.filter (fun g => decide (w ∈ g)) :=
                  List.mem_filter.mpr ⟨hf_lk, decide_eq_true hwf⟩
                rw [hlkTris_w] at hfilt
                exact (List.mem_filter.mp hfilt).1
              have hwx_ED : ({w, x} : Finset (Fin K'.n)) ∈ E_D :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_wx, f, hf_Db, hwx_f⟩
              have hwx_not_Bu : ¬ (({w, x} : Finset (Fin K'.n)) ⊆ B_u) :=
                fun hsub => ((Finset.mem_sdiff.mp hw_int).2) (hsub (Finset.mem_insert_self w {x}))
              exact (hEbk_mem {w, x}).mpr ⟨hwx_ED, hwx_not_Bu, hbdryF⟩
            · intro hwx_bdryK
              have hwx_ED : ({w, x} : Finset (Fin K'.n)) ∈ E_D := ((hEbk_mem {w, x}).mp hwx_bdryK).1
              have hbdryF : K'.isBdryFace (insert (vMap u) {w, x}) :=
                ((hEbk_mem {w, x}).mp hwx_bdryK).2.2
              exact (hlkBdry_iff {w, x}).mpr
                ⟨(Finset.mem_filter.mp hwx_ED).2.1, hvu_not_e {w, x} hwx_ED, hbdryF⟩
          have hw_bdry_lk : ∃ e ∈ surf2BdryEdges K'.n lkTris, w ∈ e := by
            have hx₀_Sw : x₀ ∈ S_w := (hwx_bdry_iff x₀).mpr hx₀_bdryK
            exact ⟨{w, x₀}, (hSw_iff x₀).mp hx₀_Sw,
              Finset.mem_insert_self w {x₀}⟩
          have hSw_card2 : S_w.card = 2 :=
            ((hDisk_lk.2.2.2.2.1 w hw_mem_lkV).2.1 hw_bdry_lk).1
          refine Eq.trans ?_ hSw_card2
          symm
          refine Finset.card_bij (fun x hx => jOf (insert (vMap u) {w, x})
            (hsd_v3 {w, x} ((hEbk_mem {w, x}).mp ((hwx_bdry_iff x).mp hx)).1)) ?_ ?_ ?_
          · intro x hx
            have hwx_bdryK : ({w, x} : Finset (Fin K'.n)) ∈ E_bdryK := (hwx_bdry_iff x).mp hx
            have hwx_ED : ({w, x} : Finset (Fin K'.n)) ∈ E_D := ((hEbk_mem {w, x}).mp hwx_bdryK).1
            let q := jOf (insert (vMap u) {w, x}) (hsd_v3 {w, x} hwx_ED)
            refine (hS1_iff q).mpr ?_
            exact (hBdry_lid_iff {v, q}).mpr (Or.inl ⟨v, q, {w, x}, w, hwx_bdryK,
              Finset.mem_inter.mpr ⟨Finset.mem_insert_self w {x}, hw_int⟩,
              hv_eq, hjOf_simp _ _, rfl⟩)
          · intro x₁ hx₁ x₂ hx₂ hj_eq
            have hins_eq : (insert (vMap u) {w, x₁} : Finset (Fin K'.n)) = insert (vMap u) {w, x₂} := by
              have h1 := congrArg (cut2cldSimpOf K') hj_eq
              rwa [hjOf_simp, hjOf_simp] at h1
            have hx₁_bdryK := (hwx_bdry_iff x₁).mp hx₁
            have hx₁_ED : ({w, x₁} : Finset (Fin K'.n)) ∈ E_D := ((hEbk_mem {w, x₁}).mp hx₁_bdryK).1
            have hx₁_ne_w : x₁ ≠ w := by
              intro h; subst h
              have hc := (Finset.mem_filter.mp hx₁_ED).2.1
              simp at hc
            have hx₁_ne_vu : x₁ ≠ (vMap u) := fun h =>
              hvu_not_e {w, x₁} hx₁_ED (h ▸ by simp)
            have hx₁_mem : x₁ ∈ (insert (vMap u) {w, x₂} : Finset (Fin K'.n)) := by
              rw [← hins_eq]; simp
            rcases Finset.mem_insert.mp hx₁_mem with rfl | hx₁_mem'
            · exact False.elim (hx₁_ne_vu rfl)
            · rcases Finset.mem_insert.mp hx₁_mem' with rfl | hx₁_mem''
              · exact False.elim (hx₁_ne_w rfl)
              · exact Finset.mem_singleton.mp hx₁_mem''
          · intro q hq
            obtain ⟨x, hx_bdryK, hq_simp⟩ := hS1_mem q hq
            have hx_Sw : x ∈ S_w := (hwx_bdry_iff x).mpr hx_bdryK
            refine ⟨x, hx_Sw, hSimp_inj ?_⟩
            rw [hjOf_simp, hq_simp]
      · obtain ⟨e, he_sdiff, hv_eq⟩ := (hVert3 ((cut2cldSimpOf K') v)).mp ⟨v, hv, hcard3, rfl⟩
        have he_D : e ∈ E_D := (Finset.mem_sdiff.mp he_sdiff).1
        have he_not_α : e ∉ E_α := (Finset.mem_sdiff.mp he_sdiff).2
        have he_card2 : e.card = 2 := (Finset.mem_filter.mp he_D).2.1
        have he_not_Bu : ¬ (e ⊆ B_u) := fun hsub => he_not_α ((hEα_iff e he_D).mp hsub)
        let A_e : Finset (Fin K'.n) := e ∩ V_int
        let C_e : Finset (Finset (Fin K'.n)) := D_b.toFinset.filter (fun f => e ⊆ f)
        have hAe_ne : A_e.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply he_not_Bu
          intro z hz
          by_contra hz_not_Bu
          have hz_int : z ∈ V_int := Finset.mem_sdiff.mpr ⟨he_sub_VD e he_D hz, hz_not_Bu⟩
          have hz_Ae : z ∈ A_e := Finset.mem_inter.mpr ⟨hz, hz_int⟩
          rw [hempty] at hz_Ae
          exact Finset.notMem_empty z hz_Ae
        have he_part : (e ∩ B_u).card + A_e.card = 2 := by
          have hunion : (e ∩ B_u) ∪ A_e = e := by
            ext z
            simp only [A_e, V_int, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
            · intro hz
              by_cases hzb : z ∈ B_u
              · exact Or.inl ⟨hz, hzb⟩
              · exact Or.inr ⟨hz, he_sub_VD e he_D hz, hzb⟩
          have hdisj : Disjoint (e ∩ B_u) A_e := by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2 (Finset.mem_inter.mp hz1).2
          rw [← Finset.card_union_of_disjoint hdisj, hunion, he_card2]
        have hAe_12 : A_e.card = 1 ∨ A_e.card = 2 := by
          have hpos := Finset.card_pos.mpr hAe_ne
          omega
        have hCe_eq_len : C_e.card = (D_b.filter (fun f => decide (e ⊆ f))).length := by
          have hnodup_filt : (D_b.filter (fun f => decide (e ⊆ f))).Nodup :=
            hDb_nodup.filter _
          rw [← List.toFinset_card_of_nodup hnodup_filt]
          congr 1
          ext f
          simp [C_e]
        have hCe_bdry_iff : e ∈ surf2BdryEdges K'.n D_b ↔ e ∈ E_bdryK := by
          rw [hBdryD_eq, Finset.mem_union]
          exact ⟨fun h => h.resolve_left he_not_α, Or.inr⟩
        have hCe_1 : e ∈ E_bdryK → C_e.card = 1 := by
          intro he_bk
          rw [hCe_eq_len]
          exact (hMult_D e he_D).1 (hCe_bdry_iff.mpr he_bk)
        have hCe_2 : e ∉ E_bdryK → C_e.card = 2 := by
          intro he_nbk
          rw [hCe_eq_len]
          exact (hMult_D e he_D).2 (fun hb => he_nbk (hCe_bdry_iff.mp hb))
        have hCe_ne : C_e.Nonempty := by
          by_cases he_bk : e ∈ E_bdryK
          · exact Finset.card_pos.mp (by rw [hCe_1 he_bk]; omega : 0 < C_e.card)
          · exact Finset.card_pos.mp (by rw [hCe_2 he_bk]; omega : 0 < C_e.card)
        have hBip_adj : ∀ (w : Fin K'.n) (hw_Ae : w ∈ A_e) (f : Finset (Fin K'.n)) (hf_Ce : f ∈ C_e),
            ∃ s ∈ lkEdges,
              jOf {(vMap u), w} (hsd_v2 w (Finset.mem_inter.mp hw_Ae).2) ∈ s ∧
              jOf (insert (vMap u) f) (hsd_v4 f (List.mem_toFinset.mp (Finset.mem_filter.mp hf_Ce).1)) ∈ s := by
          intro w hw_Ae f hf_Ce
          have hw_e : w ∈ e := (Finset.mem_inter.mp hw_Ae).1
          have hw_int : w ∈ V_int := (Finset.mem_inter.mp hw_Ae).2
          have hf_Db : f ∈ D_b := List.mem_toFinset.mp (Finset.mem_filter.mp hf_Ce).1
          have hef : e ⊆ f := (Finset.mem_filter.mp hf_Ce).2
          have hcard_ew : (e \ {w}).card = 1 := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hw_e, he_card2]
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard_ew
          have he_wx : e = {w, x} := by
            have h1 : insert w (e \ {w}) = e := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hw_e]
            rw [hx_eq] at h1
            exact h1.symm
          have hx_ew : x ∈ e \ {w} := by rw [hx_eq]; simp
          have hx_fw : x ∈ f \ {w} := Finset.sdiff_subset_sdiff hef Finset.Subset.rfl hx_ew
          have hv_eq_j2 : jOf {(vMap u), w, x} (hsd_of_f f hf_Db {(vMap u), w, x} ⟨(vMap u), by simp⟩ (by
              rw [← show insert (vMap u) e = {(vMap u), w, x} by rw [he_wx]]
              exact Finset.insert_subset_insert (vMap u) hef)) = v :=
            hSimp_inj (by rw [hjOf_simp, hv_eq, he_wx])
          have htri : ({jOf {(vMap u), w} (hsd_v2 w hw_int), v,
              jOf (insert (vMap u) f) (hsd_v4 f hf_Db)} : Finset (Fin N)) ∈ L_lid := by
            have h := hTri_mk f hf_Db w (hef hw_e) hw_int x hx_fw
            rwa [hv_eq_j2] at h
          have hj1_ne_v : jOf {(vMap u), w} (hsd_v2 w hw_int) ≠ v := by
            intro h
            have hw_not_C2 : w ∉ C'₂ := ((hVint_iff w).mp hw_int).1
            have hvu_w : (vMap u) ≠ w := fun h' => hw_not_C2 (h' ▸ hvu_mem_C2)
            have hc2 : ((cut2cldSimpOf K') (jOf {(vMap u), w} (hsd_v2 w hw_int))).card = 2 := by
              rw [hjOf_simp, Finset.card_pair hvu_w]
            rw [h] at hc2; omega
          have hj3_ne_v : jOf (insert (vMap u) f) (hsd_v4 f hf_Db) ≠ v := by
            intro h
            have hc4 : ((cut2cldSimpOf K') (jOf (insert (vMap u) f) (hsd_v4 f hf_Db))).card = 4 := by
              rw [hjOf_simp, Finset.card_insert_of_notMem (hvu_not_f_of f hf_Db), (hDb_mem f hf_Db).1]
            rw [h] at hc4; omega
          exact hlk_adj_of_tri htri (by simp) (by simp) (by simp) hj1_ne_v hj3_ne_v
        have hlkV_class : ∀ q ∈ lkVerts,
            (∃ w : Fin K'.n, ∃ hw : w ∈ A_e,
              q = jOf {(vMap u), w} (hsd_v2 w (Finset.mem_inter.mp hw).2)) ∨
            (∃ f : Finset (Fin K'.n), ∃ hf : f ∈ C_e,
              q = jOf (insert (vMap u) f) (hsd_v4 f (List.mem_toFinset.mp (Finset.mem_filter.mp hf).1))) := by
          intro q hq
          rcases (Finset.mem_filter.mp hq).2 with ⟨s, hs_lk, hqs⟩
          rcases List.mem_map.mp hs_lk with ⟨τ, hτ_filt, rfl⟩
          have hτ : τ ∈ L_lid := (List.mem_filter.mp hτ_filt).1
          have hvτ : v ∈ τ := of_decide_eq_true (List.mem_filter.mp hτ_filt).2
          have hqv : q ≠ v := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hqs).2
          have hqτ : q ∈ τ := (Finset.mem_sdiff.mp hqs).1
          rcases (hL_mem τ).mp hτ with ⟨j₁, j₂, j₃, f, w, x, hf_Db, hw_inter, hx_sdiff,
            hj₁_eq, hj₂_eq, hj₃_eq, rfl⟩
          have hw_f : w ∈ f := (Finset.mem_inter.mp hw_inter).1
          have hw_int : w ∈ V_int := (Finset.mem_inter.mp hw_inter).2
          have hw_not_C2 : w ∉ C'₂ := ((hVint_iff w).mp hw_int).1
          have hvu_w : (vMap u) ≠ w := fun h => hw_not_C2 (h ▸ hvu_mem_C2)
          have hc_j1 : ((cut2cldSimpOf K') j₁).card = 2 := by rw [hj₁_eq, Finset.card_pair hvu_w]
          have hc_j3 : ((cut2cldSimpOf K') j₃).card = 4 := by
            rw [hj₃_eq, Finset.card_insert_of_notMem (hvu_not_f_of f hf_Db), (hDb_mem f hf_Db).1]
          have hv_eq_j2 : v = j₂ := by
            rcases Finset.mem_insert.mp hvτ with rfl | hv23
            · omega
            · rcases Finset.mem_insert.mp hv23 with rfl | hv3
              · rfl
              · rw [Finset.mem_singleton.mp hv3] at hcard3; omega
          subst hv_eq_j2
          have he_eq_wx : e = {w, x} := by
            have hins : insert (vMap u) e = insert (vMap u) ({w, x} : Finset (Fin K'.n)) := hv_eq.symm.trans hj₂_eq
            have hvu_not_wx : (vMap u) ∉ ({w, x} : Finset (Fin K'.n)) := by
              intro hm
              have hsub : ({w, x} : Finset (Fin K'.n)) ⊆ f := by
                rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
                exact ⟨hw_f, (Finset.mem_sdiff.mp hx_sdiff).1⟩
              exact hvu_not_f_of f hf_Db (hsub hm)
            have herase := congrArg (fun g => g.erase (vMap u)) hins
            rwa [Finset.erase_insert (hvu_not_e e he_D), Finset.erase_insert hvu_not_wx] at herase
          have hw_Ae : w ∈ A_e := Finset.mem_inter.mpr ⟨by rw [he_eq_wx]; simp, hw_int⟩
          have hf_Ce : f ∈ C_e := by
            refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf_Db, ?_⟩
            rw [he_eq_wx, Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨hw_f, (Finset.mem_sdiff.mp hx_sdiff).1⟩
          rcases Finset.mem_insert.mp hqτ with rfl | hq23
          · exact Or.inl ⟨w, hw_Ae, hSimp_inj (by rw [hj₁_eq, hjOf_simp])⟩
          · rcases Finset.mem_insert.mp hq23 with rfl | hq3
            · exact False.elim (hqv rfl)
            · rw [Finset.mem_singleton.mp hq3]
              exact Or.inr ⟨f, hf_Ce, hSimp_inj (by rw [hj₃_eq, hjOf_simp])⟩
        constructor
        · refine ⟨hlkVerts_ne, ?_⟩
          obtain ⟨w₀, hw₀⟩ := hAe_ne
          obtain ⟨f₀, hf₀⟩ := hCe_ne
          let j₁₀ := jOf {(vMap u), w₀} (hsd_v2 w₀ (Finset.mem_inter.mp hw₀).2)
          have hq_to_base : ∀ q ∈ lkVerts,
              Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) q j₁₀ := by
            intro q hq
            rcases hlkV_class q hq with ⟨w, hw, rfl⟩ | ⟨f, hf, rfl⟩
            · obtain ⟨s₁, hs₁, hm1, hm2⟩ := hBip_adj w hw f₀ hf₀
              obtain ⟨s₂, hs₂, hm3, hm4⟩ := hBip_adj w₀ hw₀ f₀ hf₀
              exact (Relation.ReflTransGen.single ⟨s₁, hs₁, hm1, hm2⟩).tail ⟨s₂, hs₂, hm4, hm3⟩
            · obtain ⟨s₁, hs₁, hm1, hm2⟩ := hBip_adj w₀ hw₀ f hf
              exact Relation.ReflTransGen.single ⟨s₁, hs₁, hm2, hm1⟩
          intro q₁ hq₁ q₂ hq₂
          exact (hq_to_base q₁ hq₁).trans (hReflTrans_symm (hq_to_base q₂ hq₂))
        · rintro ⟨e₀, he₀_bdry, hv_e₀⟩
          have he₀_card2 : e₀.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₀_bdry).1).2.1
          have hcard_e0s : (e₀ \ {v}).card = 1 := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_e₀, he₀_card2]
          obtain ⟨q₀, hq₀_eq⟩ := Finset.card_eq_one.mp hcard_e0s
          have he₀_pair : ({v, q₀} : Finset (Fin N)) = e₀ := by
            rw [← hq₀_eq, Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv_e₀]
          have hq₀_S1 : q₀ ∈ S_deg1 :=
            (hS1_iff q₀).mpr (by rwa [he₀_pair])
          have hS1_pos : 0 < S_deg1.card := Finset.card_pos.mpr ⟨q₀, hq₀_S1⟩
          let S_deg1_2 := S_deg1.filter (fun q => ((cut2cldSimpOf K') q).card = 2)
          let S_deg1_4 := S_deg1.filter (fun q => ¬ ((cut2cldSimpOf K') q).card = 2)
          have hS1_split : S_deg1_2.card + S_deg1_4.card = S_deg1.card :=
            Finset.card_filter_add_card_filter_not (fun q => ((cut2cldSimpOf K') q).card = 2)
          have hS1_2_card : S_deg1_2.card = if e ∈ E_bdryK then A_e.card else 0 := by
            split_ifs with he_bk
            · symm
              refine Finset.card_bij (fun w hw => jOf {(vMap u), w} (hsd_v2 w (Finset.mem_inter.mp hw).2)) ?_ ?_ ?_
              · intro w hw
                have hw_int : w ∈ V_int := (Finset.mem_inter.mp hw).2
                have hw_not_C2 : w ∉ C'₂ := ((hVint_iff w).mp hw_int).1
                have hvu_w : (vMap u) ≠ w := fun h => hw_not_C2 (h ▸ hvu_mem_C2)
                let q := jOf {(vMap u), w} (hsd_v2 w hw_int)
                have hvq_bdry : ({v, q} : Finset (Fin N)) ∈ surf2BdryEdges N L_lid :=
                  (hBdry_lid_iff {v, q}).mpr (Or.inl ⟨q, v, e, w, he_bk, hw, hjOf_simp _ _, hv_eq,
                    Finset.pair_comm v q⟩)
                refine Finset.mem_filter.mpr ⟨(hS1_iff q).mpr hvq_bdry, ?_⟩
                rw [hjOf_simp, Finset.card_pair hvu_w]
              · intro w₁ hw₁ w₂ hw₂ hj_eq
                have heq : ({(vMap u), w₁} : Finset (Fin K'.n)) = {(vMap u), w₂} := by
                  have h1 := congrArg (cut2cldSimpOf K') hj_eq
                  rwa [hjOf_simp, hjOf_simp] at h1
                have hw₁_not_C2 : w₁ ∉ C'₂ := ((hVint_iff w₁).mp (Finset.mem_inter.mp hw₁).2).1
                have hm : w₁ ∈ ({(vMap u), w₂} : Finset (Fin K'.n)) := by rw [← heq]; simp
                rcases Finset.mem_insert.mp hm with rfl | hm'
                · exact False.elim (hw₁_not_C2 hvu_mem_C2)
                · exact Finset.mem_singleton.mp hm'
              · intro q hq
                have hq_S1 : q ∈ S_deg1 := (Finset.mem_filter.mp hq).1
                have hq_c2 : ((cut2cldSimpOf K') q).card = 2 := (Finset.mem_filter.mp hq).2
                have hq_lk : q ∈ lkVerts := (Finset.mem_filter.mp hq_S1).1
                rcases hlkV_class q hq_lk with ⟨w, hw, rfl⟩ | ⟨f, hf, rfl⟩
                · exact ⟨w, hw, rfl⟩
                · have hf_Db : f ∈ D_b := List.mem_toFinset.mp (Finset.mem_filter.mp hf).1
                  rw [hjOf_simp, Finset.card_insert_of_notMem (hvu_not_f_of f hf_Db),
                    (hDb_mem f hf_Db).1] at hq_c2
                  omega
            · apply Finset.card_eq_zero.mpr
              rw [Finset.eq_empty_iff_forall_notMem]
              intro q hq
              have hq_S1 : q ∈ S_deg1 := (Finset.mem_filter.mp hq).1
              have hq_c2 : ((cut2cldSimpOf K') q).card = 2 := (Finset.mem_filter.mp hq).2
              have hvq_bdry : ({v, q} : Finset (Fin N)) ∈ surf2BdryEdges N L_lid :=
                (hS1_iff q).mp hq_S1
              have hqv_edge : ({q, v} : Finset (Fin N)) ∈ surf2Edges N L_lid := by
                rw [Finset.pair_comm]
                exact (Finset.mem_filter.mp hvq_bdry).1
              have hqv_len1 : (L_lid.filter (fun τ => decide (({q, v} : Finset (Fin N)) ⊆ τ))).length = 1 := by
                rw [Finset.pair_comm]
                exact (Finset.mem_filter.mp hvq_bdry).2
              obtain ⟨e', he'_bk, _, _, _, hv_eq'⟩ :=
                ((hMult23_eq1 q v ⟨hqv_edge, hq_c2, hcard3⟩).mp hqv_len1)
              have he'_D : e' ∈ E_D := ((hEbk_mem e').mp he'_bk).1
              have he_eq : e = e' := by
                have hins : insert (vMap u) e = insert (vMap u) e' := hv_eq.symm.trans hv_eq'
                have herase := congrArg (fun g => g.erase (vMap u)) hins
                rwa [Finset.erase_insert (hvu_not_e e he_D), Finset.erase_insert (hvu_not_e e' he'_D)] at herase
              exact he_bk (he_eq ▸ he'_bk)
          have hS1_4_card : S_deg1_4.card = if A_e.card = 1 then C_e.card else 0 := by
            split_ifs with ha1
            · have hBu_card1 : (e ∩ B_u).card = 1 := by omega
              obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hBu_card1
              obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp ha1
              have hy_mem : y ∈ e ∩ B_u := by rw [hy_eq]; simp
              have hw_mem : w ∈ A_e := by rw [hw_eq]; simp
              have hy_Bu : y ∈ B_u := (Finset.mem_inter.mp hy_mem).2
              have hw_int : w ∈ V_int := (Finset.mem_inter.mp hw_mem).2
              have he_yw : e = {y, w} := by
                ext z
                simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro hz
                  by_cases hzb : z ∈ B_u
                  · have hm : z ∈ e ∩ B_u := Finset.mem_inter.mpr ⟨hz, hzb⟩
                    rw [hy_eq] at hm
                    exact Or.inl (Finset.mem_singleton.mp hm)
                  · have hm : z ∈ A_e := Finset.mem_inter.mpr ⟨hz, Finset.mem_sdiff.mpr ⟨he_sub_VD e he_D hz, hzb⟩⟩
                    rw [hw_eq] at hm
                    exact Or.inr (Finset.mem_singleton.mp hm)
                · rintro (rfl | rfl)
                  · exact (Finset.mem_inter.mp hy_mem).1
                  · exact (Finset.mem_inter.mp hw_mem).1
              symm
              refine Finset.card_bij (fun f hf =>
                jOf (insert (vMap u) f) (hsd_v4 f (List.mem_toFinset.mp (Finset.mem_filter.mp hf).1))) ?_ ?_ ?_
              · intro f hf
                have hf_Db : f ∈ D_b := List.mem_toFinset.mp (Finset.mem_filter.mp hf).1
                have hef : e ⊆ f := (Finset.mem_filter.mp hf).2
                rcases hDb_tet f hf_Db with ⟨t, ht_mem, _, _, hins_eq⟩
                let q := jOf (insert (vMap u) f) (hsd_v4 f hf_Db)
                have hvq_bdry : ({v, q} : Finset (Fin N)) ∈ surf2BdryEdges N L_lid := by
                  refine (hBdry_lid_iff {v, q}).mpr (Or.inr ⟨v, q, t, y, w, ht_mem, hy_Bu, hw_int, ?_, ?_, ?_, rfl⟩)
                  · rw [← hins_eq, ← show insert (vMap u) e = {(vMap u), y, w} by rw [he_yw]]
                    exact Finset.insert_subset_insert (vMap u) hef
                  · rw [hv_eq, he_yw]
                  · rw [hjOf_simp, hins_eq]
                refine Finset.mem_filter.mpr ⟨(hS1_iff q).mpr hvq_bdry, ?_⟩
                rw [hjOf_simp, hins_eq, hFC1.2.2.1 t ht_mem]
                omega
              · intro f₁ hf₁ f₂ hf₂ hj_eq
                have hf₁_Db : f₁ ∈ D_b := List.mem_toFinset.mp (Finset.mem_filter.mp hf₁).1
                have hf₂_Db : f₂ ∈ D_b := List.mem_toFinset.mp (Finset.mem_filter.mp hf₂).1
                have hins : insert (vMap u) f₁ = insert (vMap u) f₂ := by
                  have h1 := congrArg (cut2cldSimpOf K') hj_eq
                  rwa [hjOf_simp, hjOf_simp] at h1
                have herase := congrArg (fun g => g.erase (vMap u)) hins
                rwa [Finset.erase_insert (hvu_not_f_of f₁ hf₁_Db),
                  Finset.erase_insert (hvu_not_f_of f₂ hf₂_Db)] at herase
              · intro q hq
                have hq_S1 : q ∈ S_deg1 := (Finset.mem_filter.mp hq).1
                have hq_nc2 : ¬ ((cut2cldSimpOf K') q).card = 2 := (Finset.mem_filter.mp hq).2
                have hq_lk : q ∈ lkVerts := (Finset.mem_filter.mp hq_S1).1
                rcases hlkV_class q hq_lk with ⟨w', hw', rfl⟩ | ⟨f, hf, rfl⟩
                · exfalso
                  have hw'_int : w' ∈ V_int := (Finset.mem_inter.mp hw').2
                  have hw'_not_C2 : w' ∉ C'₂ := ((hVint_iff w').mp hw'_int).1
                  have hvu_w' : (vMap u) ≠ w' := fun h => hw'_not_C2 (h ▸ hvu_mem_C2)
                  exact hq_nc2 (by rw [hjOf_simp, Finset.card_pair hvu_w'])
                · exact ⟨f, hf, rfl⟩
            · apply Finset.card_eq_zero.mpr
              rw [Finset.eq_empty_iff_forall_notMem]
              intro q hq
              have hq_S1 : q ∈ S_deg1 := (Finset.mem_filter.mp hq).1
              have hq_nc2 : ¬ ((cut2cldSimpOf K') q).card = 2 := (Finset.mem_filter.mp hq).2
              have hvq_bdry : ({v, q} : Finset (Fin N)) ∈ surf2BdryEdges N L_lid :=
                (hS1_iff q).mp hq_S1
              rcases (hBdry_lid_iff {v, q}).mp hvq_bdry with
                ⟨j₁, j₂, e', w', he'_bk, hw'_inter, hj₁_eq, hj₂_eq, hvq_eq⟩ |
                ⟨j₂, j₃, t, y, w', ht_mem, hy_Bu, hw'_int, _, hj₂_eq, hj₃_eq, hvq_eq⟩
              · have hw'_not_C2 : w' ∉ C'₂ := ((hVint_iff w').mp (Finset.mem_inter.mp hw'_inter).2).1
                have hvu_w' : (vMap u) ≠ w' := fun h => hw'_not_C2 (h ▸ hvu_mem_C2)
                have hc_j1 : ((cut2cldSimpOf K') j₁).card = 2 := by rw [hj₁_eq, Finset.card_pair hvu_w']
                have hv_in : v ∈ ({j₁, j₂} : Finset (Fin N)) := by rw [← hvq_eq]; simp
                have hv_eq_j2 : v = j₂ := by
                  rcases Finset.mem_insert.mp hv_in with rfl | hv_j2
                  · omega
                  · exact Finset.mem_singleton.mp hv_j2
                subst hv_eq_j2
                have hq_in : q ∈ ({j₁, v} : Finset (Fin N)) := by rw [← hvq_eq]; simp
                rcases Finset.mem_insert.mp hq_in with rfl | hq_v
                · exact hq_nc2 hc_j1
                · have hqv_eq : q = v := Finset.mem_singleton.mp hq_v
                  rw [hqv_eq] at hvq_bdry
                  have hc2 : ({v, v} : Finset (Fin N)).card = 2 :=
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hvq_bdry).1).2.1
                  simp at hc2
              · have hc_j3 : ((cut2cldSimpOf K') j₃).card = 4 := by rw [hj₃_eq, hFC1.2.2.1 t ht_mem]
                have hv_in : v ∈ ({j₂, j₃} : Finset (Fin N)) := by rw [← hvq_eq]; simp
                have hv_eq_j2 : v = j₂ := by
                  rcases Finset.mem_insert.mp hv_in with rfl | hv_j3
                  · rfl
                  · rw [Finset.mem_singleton.mp hv_j3] at hcard3; omega
                subst hv_eq_j2
                have he_yw : e = {y, w'} := by
                  have hins : insert (vMap u) e = insert (vMap u) ({y, w'} : Finset (Fin K'.n)) :=
                    hv_eq.symm.trans hj₂_eq
                  have hvu_not_yw : (vMap u) ∉ ({y, w'} : Finset (Fin K'.n)) := by
                    intro hm
                    rcases Finset.mem_insert.mp hm with rfl | hm'
                    · exact hvu_not_Bu hy_Bu
                    · exact (((hVint_iff w').mp hw'_int).1)
                        (Finset.mem_singleton.mp hm' ▸ hvu_mem_C2)
                  have herase := congrArg (fun g => g.erase (vMap u)) hins
                  rwa [Finset.erase_insert (hvu_not_e e he_D),
                    Finset.erase_insert hvu_not_yw] at herase
                have hy_mem_Bu : y ∈ e ∩ B_u := Finset.mem_inter.mpr ⟨by rw [he_yw]; simp, hy_Bu⟩
                have hpos_Bu : 0 < (e ∩ B_u).card := Finset.card_pos.mpr ⟨y, hy_mem_Bu⟩
                omega
          by_cases he_bk : e ∈ E_bdryK
          · have hc1 := hCe_1 he_bk
            rcases hAe_12 with ha1 | ha2
            · rw [← hS1_split, hS1_2_card, hS1_4_card, if_pos he_bk, if_pos ha1, ha1, hc1]
            · rw [← hS1_split, hS1_2_card, hS1_4_card, if_pos he_bk, ha2]; simp
          · have hc2 := hCe_2 he_bk
            rcases hAe_12 with ha1 | ha2
            · rw [← hS1_split, hS1_2_card, hS1_4_card, if_neg he_bk, if_pos ha1, hc2]
            · exfalso
              rw [← hS1_split, hS1_2_card, hS1_4_card, if_neg he_bk, ha2] at hS1_pos
              simp at hS1_pos
      · obtain ⟨f, hf_Db, hv_eq⟩ := (hVert4 ((cut2cldSimpOf K') v)).mp ⟨v, hv, hcard4, rfl⟩
        obtain ⟨hf_card3, hvu_not_f, hf_not_C2, _⟩ := hDb_mem f hf_Db
        have hf_int_ne : (f ∩ V_int).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hf_not_C2
          intro z hz
          by_contra hz_not_C2
          have hz_not_Bu : z ∉ B_u := fun h => hz_not_C2 (hBu_sub_C2 h)
          have hz_int : z ∈ f ∩ V_int :=
            Finset.mem_inter.mpr ⟨hz, Finset.mem_sdiff.mpr ⟨hf_sub_VD f hf_Db hz, hz_not_Bu⟩⟩
          rw [hempty] at hz_int
          exact Finset.notMem_empty z hz_int
        have hAdj4 : ∀ (w : Fin K'.n) (hw_fint : w ∈ f ∩ V_int) (x : Fin K'.n) (hx_fw : x ∈ f \ {w}),
            ∃ s ∈ lkEdges,
              jOf {(vMap u), w} (hsd_v2 w (Finset.mem_inter.mp hw_fint).2) ∈ s ∧
              jOf {(vMap u), w, x} (hsd_of_f f hf_Db {(vMap u), w, x} ⟨(vMap u), by simp⟩ (by
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz1
                · exact Finset.mem_insert_self (vMap u) f
                · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                  · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hw_fint).1
                  · rw [Finset.mem_singleton.mp hz2]
                    exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hx_fw).1)) ∈ s := by
          intro w hw_fint x hx_fw
          have hw_f : w ∈ f := (Finset.mem_inter.mp hw_fint).1
          have hw_int : w ∈ V_int := (Finset.mem_inter.mp hw_fint).2
          have hv_eq_j3 : jOf (insert (vMap u) f) (hsd_v4 f hf_Db) = v :=
            hSimp_inj (by rw [hjOf_simp, hv_eq])
          let j₁ := jOf {(vMap u), w} (hsd_v2 w hw_int)
          let j₂ := jOf {(vMap u), w, x} (hsd_of_f f hf_Db {(vMap u), w, x} ⟨(vMap u), by simp⟩ (by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz1
            · exact Finset.mem_insert_self (vMap u) f
            · rcases Finset.mem_insert.mp hz1 with rfl | hz2
              · exact Finset.mem_insert_of_mem hw_f
              · rw [Finset.mem_singleton.mp hz2]
                exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hx_fw).1))
          have htri : ({j₁, j₂, v} : Finset (Fin N)) ∈ L_lid := by
            have h := hTri_mk f hf_Db w hw_f hw_int x hx_fw
            rwa [hv_eq_j3] at h
          have hj1_ne_v : j₁ ≠ v := by
            intro h
            have hw_not_C2 : w ∉ C'₂ := ((hVint_iff w).mp hw_int).1
            have hvu_w : (vMap u) ≠ w := fun h' => hw_not_C2 (h' ▸ hvu_mem_C2)
            have hc2 : ((cut2cldSimpOf K') j₁).card = 2 := by rw [hjOf_simp, Finset.card_pair hvu_w]
            rw [h] at hc2; omega
          have hj2_ne_v : j₂ ≠ v := by
            intro h
            have hw_not_C2 : w ∉ C'₂ := ((hVint_iff w).mp hw_int).1
            have hvu_w : (vMap u) ≠ w := fun h' => hw_not_C2 (h' ▸ hvu_mem_C2)
            have hxw : x ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx_fw).2
            have hx_vu : x ≠ (vMap u) := fun h' => hvu_not_f (h' ▸ (Finset.mem_sdiff.mp hx_fw).1)
            have hc3 : ((cut2cldSimpOf K') j₂).card = 3 := by
              rw [hjOf_simp, Finset.card_insert_of_notMem (by simp [hvu_w, hx_vu.symm]),
                Finset.card_pair hxw.symm]
            rw [h] at hc3; omega
          exact hlk_adj_of_tri htri
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
            (Finset.mem_insert_self j₁ {j₂, v})
            (Finset.mem_insert_of_mem (Finset.mem_insert_self j₂ {v}))
            hj1_ne_v hj2_ne_v
        have hq_to_w : ∀ q ∈ lkVerts, ∃ w : Fin K'.n, ∃ hw : w ∈ f ∩ V_int,
            Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s)
              q (jOf {(vMap u), w} (hsd_v2 w (Finset.mem_inter.mp hw).2)) := by
          intro q hq
          rcases (Finset.mem_filter.mp hq).2 with ⟨s, hs_lk, hqs⟩
          rcases List.mem_map.mp hs_lk with ⟨τ, hτ_filt, rfl⟩
          have hτ : τ ∈ L_lid := (List.mem_filter.mp hτ_filt).1
          have hvτ : v ∈ τ := of_decide_eq_true (List.mem_filter.mp hτ_filt).2
          have hqv : q ≠ v := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hqs).2
          have hqτ : q ∈ τ := (Finset.mem_sdiff.mp hqs).1
          rcases (hL_mem τ).mp hτ with ⟨j₁, j₂, j₃, f', w, x, hf'_Db, hw_inter, hx_sdiff,
            hj₁_eq, hj₂_eq, hj₃_eq, rfl⟩
          have hw_int : w ∈ V_int := (Finset.mem_inter.mp hw_inter).2
          have hw_not_C2 : w ∉ C'₂ := ((hVint_iff w).mp hw_int).1
          have hvu_w : (vMap u) ≠ w := fun h => hw_not_C2 (h ▸ hvu_mem_C2)
          have hxw : x ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx_sdiff).2
          have hx_vu : x ≠ (vMap u) := fun h => hvu_not_f_of f' hf'_Db (h ▸ (Finset.mem_sdiff.mp hx_sdiff).1)
          have hc_j1 : ((cut2cldSimpOf K') j₁).card = 2 := by rw [hj₁_eq, Finset.card_pair hvu_w]
          have hc_j2 : ((cut2cldSimpOf K') j₂).card = 3 := by
            rw [hj₂_eq, Finset.card_insert_of_notMem (by simp [hvu_w, hx_vu.symm]),
              Finset.card_pair hxw.symm]
          have hv_eq_j3 : v = j₃ := by
            rcases Finset.mem_insert.mp hvτ with rfl | hv23
            · omega
            · rcases Finset.mem_insert.mp hv23 with rfl | hv3
              · omega
              · exact Finset.mem_singleton.mp hv3
          subst hv_eq_j3
          have hf'_eq : f' = f := by
            have hins : insert (vMap u) f = insert (vMap u) f' := hv_eq.symm.trans hj₃_eq
            have herase := congrArg (fun g => g.erase (vMap u)) hins
            exact (by rwa [Finset.erase_insert hvu_not_f,
              Finset.erase_insert (hvu_not_f_of f' hf'_Db)] at herase : f = f').symm
          subst hf'_eq
          have hj₁_target : j₁ = jOf {(vMap u), w} (hsd_v2 w hw_int) :=
            hSimp_inj (by rw [hj₁_eq, hjOf_simp])
          rcases Finset.mem_insert.mp hqτ with rfl | hq23
          · exact ⟨w, hw_inter, hj₁_target ▸ Relation.ReflTransGen.refl⟩
          · rcases Finset.mem_insert.mp hq23 with rfl | hq3
            · refine ⟨w, hw_inter, ?_⟩
              rw [← hj₁_target]
              have hj1_ne_j3 : j₁ ≠ v := fun h => by rw [h] at hc_j1; omega
              exact Relation.ReflTransGen.single
                (hlk_adj_of_tri hτ (by simp) (by simp) (by simp) hqv hj1_ne_j3)
            · exact False.elim (hqv (Finset.mem_singleton.mp hq3))
        constructor
        · refine ⟨hlkVerts_ne, ?_⟩
          obtain ⟨w₀, hw₀⟩ := hf_int_ne
          let j₁₀ := jOf {(vMap u), w₀} (hsd_v2 w₀ (Finset.mem_inter.mp hw₀).2)
          have hw_to_w0 : ∀ w : Fin K'.n, ∀ hw : w ∈ f ∩ V_int,
              Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s)
                (jOf {(vMap u), w} (hsd_v2 w (Finset.mem_inter.mp hw).2)) j₁₀ := by
            intro w hw
            by_cases hww : w = w₀
            · subst hww
              exact Relation.ReflTransGen.refl
            · have hw_fw0 : w ∈ f \ {w₀} :=
                Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).1, Finset.notMem_singleton.mpr hww⟩
              have hw0_fw : w₀ ∈ f \ {w} :=
                Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw₀).1, Finset.notMem_singleton.mpr (Ne.symm hww)⟩
              obtain ⟨s₁, hs₁, hm1, hm2⟩ := hAdj4 w hw w₀ hw0_fw
              obtain ⟨s₂, hs₂, hm3, hm4⟩ := hAdj4 w₀ hw₀ w hw_fw0
              have hmid_eq : jOf {(vMap u), w, w₀} (hsd_of_f f hf_Db {(vMap u), w, w₀} ⟨(vMap u), by simp⟩ (by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz1
                  · exact Finset.mem_insert_self (vMap u) f
                  · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).1
                    · rw [Finset.mem_singleton.mp hz2]
                      exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hw₀).1)) =
                jOf {(vMap u), w₀, w} (hsd_of_f f hf_Db {(vMap u), w₀, w} ⟨(vMap u), by simp⟩ (by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz1
                  · exact Finset.mem_insert_self (vMap u) f
                  · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hw₀).1
                    · rw [Finset.mem_singleton.mp hz2]
                      exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).1)) := by
                apply hSimp_inj
                rw [hjOf_simp, hjOf_simp]
                exact congrArg (insert _) (Finset.pair_comm _ _)
              rw [hmid_eq] at hm2
              exact (Relation.ReflTransGen.single ⟨s₁, hs₁, hm1, hm2⟩).tail ⟨s₂, hs₂, hm4, hm3⟩
          intro q₁ hq₁ q₂ hq₂
          obtain ⟨w₁, hw₁, hp₁⟩ := hq_to_w q₁ hq₁
          obtain ⟨w₂, hw₂, hp₂⟩ := hq_to_w q₂ hq₂
          exact (hp₁.trans (hw_to_w0 w₁ hw₁)).trans (hReflTrans_symm (hp₂.trans (hw_to_w0 w₂ hw₂)))
        · rintro ⟨e₀, he₀_bdry, hv_e₀⟩
          have he₀_card2 : e₀.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₀_bdry).1).2.1
          have hcard_e0s : (e₀ \ {v}).card = 1 := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_e₀, he₀_card2]
          obtain ⟨q₀, hq₀_eq⟩ := Finset.card_eq_one.mp hcard_e0s
          have he₀_pair : ({v, q₀} : Finset (Fin N)) = e₀ := by
            rw [← hq₀_eq, Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv_e₀]
          have hq₀_S1 : q₀ ∈ S_deg1 :=
            (hS1_iff q₀).mpr (by rwa [he₀_pair])
          have hS1_pos : 0 < S_deg1.card := Finset.card_pos.mpr ⟨q₀, hq₀_S1⟩
          have hS1_prod : S_deg1.card = ((f ∩ B_u) ×ˢ (f ∩ V_int)).card := by
            symm
            refine Finset.card_bij
              (fun p hp => jOf {(vMap u), p.1, p.2} (hsd_of_f f hf_Db {(vMap u), p.1, p.2} ⟨(vMap u), by simp⟩ (by
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz1
                · exact Finset.mem_insert_self (vMap u) f
                · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                  · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp (Finset.mem_product.mp hp).1).1
                  · rw [Finset.mem_singleton.mp hz2]
                    exact Finset.mem_insert_of_mem (Finset.mem_inter.mp (Finset.mem_product.mp hp).2).1)))
              ?_ ?_ ?_
            · intro p hp
              have hy_f : p.1 ∈ f := (Finset.mem_inter.mp (Finset.mem_product.mp hp).1).1
              have hy_Bu : p.1 ∈ B_u := (Finset.mem_inter.mp (Finset.mem_product.mp hp).1).2
              have hw_f : p.2 ∈ f := (Finset.mem_inter.mp (Finset.mem_product.mp hp).2).1
              have hw_int : p.2 ∈ V_int := (Finset.mem_inter.mp (Finset.mem_product.mp hp).2).2
              rcases hDb_tet f hf_Db with ⟨t, ht_mem, _, _, hins_eq⟩
              let q := jOf {(vMap u), p.1, p.2} (hsd_of_f f hf_Db {(vMap u), p.1, p.2} ⟨(vMap u), by simp⟩ (by
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz1
                · exact Finset.mem_insert_self (vMap u) f
                · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                  · exact Finset.mem_insert_of_mem hy_f
                  · rw [Finset.mem_singleton.mp hz2]
                    exact Finset.mem_insert_of_mem hw_f))
              refine (hS1_iff q).mpr ?_
              refine (hBdry_lid_iff {v, q}).mpr (Or.inr ⟨q, v, t, p.1, p.2, ht_mem, hy_Bu, hw_int, ?_,
                hjOf_simp _ _, ?_, Finset.pair_comm v q⟩)
              · rw [← hins_eq]
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz1
                · exact Finset.mem_insert_self (vMap u) f
                · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                  · exact Finset.mem_insert_of_mem hy_f
                  · rw [Finset.mem_singleton.mp hz2]
                    exact Finset.mem_insert_of_mem hw_f
              · rw [hv_eq, hins_eq]
            · intro p₁ hp₁ p₂ hp₂ hj_eq
              have heq : ({(vMap u), p₁.1, p₁.2} : Finset (Fin K'.n)) = {(vMap u), p₂.1, p₂.2} := by
                have h1 := congrArg (cut2cldSimpOf K') hj_eq
                rwa [hjOf_simp, hjOf_simp] at h1
              have hy₁_Bu : p₁.1 ∈ B_u := (Finset.mem_inter.mp (Finset.mem_product.mp hp₁).1).2
              have hy₂_Bu : p₂.1 ∈ B_u := (Finset.mem_inter.mp (Finset.mem_product.mp hp₂).1).2
              have hw₁_int : p₁.2 ∈ V_int := (Finset.mem_inter.mp (Finset.mem_product.mp hp₁).2).2
              have hw₂_int : p₂.2 ∈ V_int := (Finset.mem_inter.mp (Finset.mem_product.mp hp₂).2).2
              have hw₁_not_C2 : p₁.2 ∉ C'₂ := ((hVint_iff p₁.2).mp hw₁_int).1
              have hw₂_not_C2 : p₂.2 ∉ C'₂ := ((hVint_iff p₂.2).mp hw₂_int).1
              have hy₁_eq : p₁.1 = p₂.1 := by
                have hm : p₁.1 ∈ ({(vMap u), p₂.1, p₂.2} : Finset (Fin K'.n)) := by rw [← heq]; simp
                rcases Finset.mem_insert.mp hm with hvu | hm1
                · exact False.elim (hvu_not_Bu (hvu ▸ hy₁_Bu))
                · rcases Finset.mem_insert.mp hm1 with hp_eq | hm2
                  · exact hp_eq
                  · exact False.elim (hw₂_not_C2 ((Finset.mem_singleton.mp hm2) ▸ hBu_sub_C2 hy₁_Bu))
              have hw₁_eq : p₁.2 = p₂.2 := by
                have hm : p₁.2 ∈ ({(vMap u), p₂.1, p₂.2} : Finset (Fin K'.n)) := by rw [← heq]; simp
                rcases Finset.mem_insert.mp hm with hvu | hm1
                · exact False.elim (hw₁_not_C2 (hvu ▸ hvu_mem_C2))
                · rcases Finset.mem_insert.mp hm1 with hy2 | hm2
                  · exact False.elim (hw₁_not_C2 (hy2 ▸ hBu_sub_C2 hy₂_Bu))
                  · exact Finset.mem_singleton.mp hm2
              exact Prod.ext hy₁_eq hw₁_eq
            · intro q hq
              have hvq_bdry : ({v, q} : Finset (Fin N)) ∈ surf2BdryEdges N L_lid :=
                (hS1_iff q).mp hq
              rcases (hBdry_lid_iff {v, q}).mp hvq_bdry with
                ⟨j₁, j₂, e, w, he_bk, hw_inter, hj₁_eq, hj₂_eq, hvq_eq⟩ |
                ⟨j₂, j₃, t, y, w, ht_mem, hy_Bu, hw_int, hyw_sub, hj₂_eq, hj₃_eq, hvq_eq⟩
              · exfalso
                have hw_not_C2 : w ∉ C'₂ := ((hVint_iff w).mp (Finset.mem_inter.mp hw_inter).2).1
                have hvu_w : (vMap u) ≠ w := fun h => hw_not_C2 (h ▸ hvu_mem_C2)
                have hc_j1 : ((cut2cldSimpOf K') j₁).card = 2 := by rw [hj₁_eq, Finset.card_pair hvu_w]
                have he_D : e ∈ E_D := ((hEbk_mem e).mp he_bk).1
                have hc_j2 : ((cut2cldSimpOf K') j₂).card = 3 := by
                  rw [hj₂_eq, Finset.card_insert_of_notMem (hvu_not_e e he_D),
                    (Finset.mem_filter.mp he_D).2.1]
                have hv_in : v ∈ ({j₁, j₂} : Finset (Fin N)) := by rw [← hvq_eq]; simp
                rcases Finset.mem_insert.mp hv_in with rfl | hv_j2
                · omega
                · rw [Finset.mem_singleton.mp hv_j2] at hcard4; omega
              · have hy_C2 : y ∈ C'₂ := hBu_sub_C2 hy_Bu
                have hw_not_C2 : w ∉ C'₂ := ((hVint_iff w).mp hw_int).1
                have hc_j2 : ((cut2cldSimpOf K') j₂).card = 3 := by
                  have hvu_y : (vMap u) ≠ y := fun h => hvu_not_Bu (h ▸ hy_Bu)
                  have hvu_w : (vMap u) ≠ w := fun h => hw_not_C2 (h ▸ hvu_mem_C2)
                  have hy_w : y ≠ w := fun h => hw_not_C2 (h ▸ hy_C2)
                  rw [hj₂_eq, Finset.card_insert_of_notMem (by simp [hvu_y, hvu_w]),
                    Finset.card_pair hy_w]
                have hv_in : v ∈ ({j₂, j₃} : Finset (Fin N)) := by rw [← hvq_eq]; simp
                have hv_eq_j3 : v = j₃ := by
                  rcases Finset.mem_insert.mp hv_in with rfl | hv_j3
                  · omega
                  · exact Finset.mem_singleton.mp hv_j3
                subst hv_eq_j3
                have hq_in : q ∈ ({j₂, v} : Finset (Fin N)) := by rw [← hvq_eq]; simp
                have hq_eq_j2 : q = j₂ := by
                  rcases Finset.mem_insert.mp hq_in with rfl | hq_v
                  · rfl
                  · have hqv_eq : q = v := Finset.mem_singleton.mp hq_v
                    rw [hqv_eq] at hvq_bdry
                    have hc2 : ({v, v} : Finset (Fin N)).card = 2 :=
                      (Finset.mem_filter.mp (Finset.mem_filter.mp hvq_bdry).1).2.1
                    simp at hc2
                subst hq_eq_j2
                have hins_f_eq : insert (vMap u) f = zhTetFinset t := hv_eq.symm.trans hj₃_eq
                rw [← hins_f_eq] at hyw_sub
                have hy_f : y ∈ f := by
                  have hm := hyw_sub (by simp : y ∈ ({(vMap u), y, w} : Finset (Fin K'.n)))
                  rcases Finset.mem_insert.mp hm with rfl | hm'
                  · exact False.elim (hvu_not_Bu hy_Bu)
                  · exact hm'
                have hw_f : w ∈ f := by
                  have hm := hyw_sub (by simp : w ∈ ({(vMap u), y, w} : Finset (Fin K'.n)))
                  rcases Finset.mem_insert.mp hm with rfl | hm'
                  · exact False.elim (hw_not_C2 hvu_mem_C2)
                  · exact hm'
                refine ⟨(y, w), Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hy_f, hy_Bu⟩,
                  Finset.mem_inter.mpr ⟨hw_f, hw_int⟩⟩, hSimp_inj ?_⟩
                rw [hjOf_simp, hj₂_eq]
          have hf_part : (f ∩ B_u).card + (f ∩ V_int).card = 3 := by
            have hunion : (f ∩ B_u) ∪ (f ∩ V_int) = f := by
              ext z
              simp only [V_int, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              constructor
              · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
              · intro hz
                by_cases hzb : z ∈ B_u
                · exact Or.inl ⟨hz, hzb⟩
                · exact Or.inr ⟨hz, hf_sub_VD f hf_Db hz, hzb⟩
            have hdisj : Disjoint (f ∩ B_u) (f ∩ V_int) := by
              rw [Finset.disjoint_left]
              intro z hz1 hz2
              exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2 (Finset.mem_inter.mp hz1).2
            rw [← Finset.card_union_of_disjoint hdisj, hunion, hf_card3]
          rw [hS1_prod, Finset.card_product] at hS1_pos ⊢
          have ha_pos : 0 < (f ∩ B_u).card := Nat.pos_of_mul_pos_right hS1_pos
          have hb_pos : 0 < (f ∩ V_int).card := Nat.pos_of_mul_pos_left hS1_pos
          have hab_cases : ((f ∩ B_u).card = 1 ∧ (f ∩ V_int).card = 2) ∨
              ((f ∩ B_u).card = 2 ∧ (f ∩ V_int).card = 1) := by omega
          rcases hab_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    · have hVlid_ne : (surf2Verts N L_lid).Nonempty := by
        obtain ⟨τ₀, hτ₀⟩ := List.exists_mem_of_ne_nil L_lid hL_ne
        obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [hL_card3 τ₀ hτ₀]; omega : 0 < τ₀.card)
        exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, τ₀, hτ₀, hv₀⟩⟩
      refine ⟨hVlid_ne, ?_⟩
      have hj_to_Vint : ∀ j ∈ surf2Verts N L_lid, ∃ w : Fin K'.n, ∃ hw : w ∈ V_int,
          Relation.ReflTransGen (fun a b => ∃ τ ∈ L_lid, a ∈ τ ∧ b ∈ τ)
            j (jOf {(vMap u), w} (hsd_v2 w hw)) := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨τ, hτ, hjτ⟩
        rcases (hL_mem τ).mp hτ with ⟨j₁, j₂, j₃, f, w, x, _, hw_inter, _, hj₁_eq, _, _, rfl⟩
        have hw_int : w ∈ V_int := (Finset.mem_inter.mp hw_inter).2
        have hj₁_target : j₁ = jOf {(vMap u), w} (hsd_v2 w hw_int) :=
          hSimp_inj (by rw [hj₁_eq, hjOf_simp])
        refine ⟨w, hw_int, ?_⟩
        rw [← hj₁_target]
        exact Relation.ReflTransGen.single ⟨{j₁, j₂, j₃}, hτ, hjτ, by simp⟩
      have hLift_Vint : ∀ w₁ : Fin K'.n, ∀ hw₁ : w₁ ∈ V_int, ∀ w₂ : Fin K'.n, ∀ hw₂ : w₂ ∈ V_int,
          Relation.ReflTransGen (fun a b => ∃ τ ∈ L_lid, a ∈ τ ∧ b ∈ τ)
            (jOf {(vMap u), w₁} (hsd_v2 w₁ hw₁)) (jOf {(vMap u), w₂} (hsd_v2 w₂ hw₂)) := by
        intro w₁ hw₁ w₂ hw₂
        have hpath := hVint_conn w₁ hw₁ w₂ hw₂
        induction hpath with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b_w c_w _ hbc ih =>
          rcases hbc with ⟨hb_int, hc_int, f, hf_Db, hb_f, hc_f⟩
          have hf_c3 : f.card = 3 := (hDb_mem f hf_Db).1
          obtain ⟨x_b, hxb⟩ := Finset.card_pos.mp (by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hb_f, hf_c3]
            omega : 0 < (f \ {b_w}).card)
          obtain ⟨x_c, hxc⟩ := Finset.card_pos.mp (by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hc_f, hf_c3]
            omega : 0 < (f \ {c_w}).card)
          have htri_b := hTri_mk f hf_Db b_w hb_f hb_int x_b hxb
          have htri_c := hTri_mk f hf_Db c_w hc_f hc_int x_c hxc
          exact (ih hb_int).tail ⟨_, htri_b, Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
            |>.tail ⟨_, htri_c,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
            Finset.mem_insert_self _ _⟩
      intro j₁ hj₁ j₂ hj₂
      obtain ⟨w₁, hw₁, hp₁⟩ := hj_to_Vint j₁ hj₁
      obtain ⟨w₂, hw₂, hp₂⟩ := hj_to_Vint j₂ hj₂
      exact hp₁.trans ((hLift_Vint w₁ hw₁ w₂ hw₂).trans (hReflTrans_symm hp₂))
  have hEuler1 :
      let N := cut2cSdCard K'
      let L_lid := cut2cLidTris K' h' c₁ vMap u b
      ((surf2Verts N L_lid).card : ℤ) - ((surf2Edges N L_lid).card : ℤ) + (L_lid.length : ℤ) = 1 := by
    clear hLinksConn hBdryNe hBdryConn
    let N := cut2cSdCard K'
    let L_lid := cut2cLidTris K' h' c₁ vMap u b
    let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
    let B_u : Finset (Fin K'.n) := (us.map vMap).toFinset
    let D_b : List (Finset (Fin K'.n)) := cut2clHemiTris K' h' c₁ vMap u b
    let V_D : Finset (Fin K'.n) := surf2Verts K'.n D_b
    let V_int : Finset (Fin K'.n) := V_D \ B_u
    let E_D : Finset (Finset (Fin K'.n)) := surf2Edges K'.n D_b
    let E_α : Finset (Finset (Fin K'.n)) :=
      if u ∉ cyc₂_m ∧ u ∉ cyc₂_p then
        ((List.finRange us.length).map (fun i =>
          ({vMap (us[i.val]'i.isLt),
            vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
            Finset (Fin K'.n)))).toFinset
      else
        ((List.finRange (us.length - 1)).map (fun i =>
          ({vMap (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))),
            vMap (us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))} :
            Finset (Fin K'.n)))).toFinset
    let E_bdryK : Finset (Finset (Fin K'.n)) := by
      classical exact E_D.filter (fun e => ¬ (e ⊆ B_u) ∧ K'.isBdryFace (insert (vMap u) e))
    have hEbk_mem : ∀ e : Finset (Fin K'.n),
        e ∈ E_bdryK ↔ e ∈ E_D ∧ ¬ (e ⊆ B_u) ∧ K'.isBdryFace (insert (vMap u) e) :=
      fun _ => by classical exact Finset.mem_filter
    rcases hCore with ⟨_, _, hvMap_inj, _⟩
    rcases hHemi with ⟨_, hDb_nodup, hDb_mem, hTet_iff, hVD_inter_C2, hBu_sub_VD, hBu_card,
      hVint_iff, hEα_sub, hIntCase, hBdryCase, _, hBdryD_eq, hDisj_α_bdryK, hMult_D, hEuler_D, _, _⟩
    rcases hBase with ⟨_, hL_nodup, _, hSimp_inj, _, hL_mem, hVert_grade,
      hVert2, hVert3, hVert4, hEdge_mult12, hEdge_ssub, hMult23_eq1, hMult24_eq2, hEdge34_iff, hBdry_lid_iff⟩
    change Function.Injective (cut2cldSimpOf K') at hSimp_inj
    have hvu_not_f_of : ∀ f ∈ D_b, (vMap u) ∉ f := fun f hf => (hDb_mem f hf).2.1
    have hvu_mem_C2 : (vMap u) ∈ C'₂ := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
    have hvu_not_VD : (vMap u) ∉ V_D := by
      intro hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨f, hf, hvf⟩
      exact (hDb_mem f hf).2.1 hvf
    have hBu_sub_C2 : B_u ⊆ C'₂ := by
      change (us.map vMap).toFinset ⊆ Finset.univ.image vMap
      rw [← hVD_inter_C2]
      exact Finset.inter_subset_right
    have hf_sub_VD : ∀ f ∈ D_b, f ⊆ V_D := by
      intro f hf z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, f, hf, hz⟩
    have he_sub_VD : ∀ e ∈ E_D, e ⊆ V_D := by
      intro e he z hz
      rcases (Finset.mem_filter.mp he).2.2 with ⟨f, hf, hef⟩
      exact hf_sub_VD f hf (hef hz)
    have hvu_not_e : ∀ e ∈ E_D, (vMap u) ∉ e := fun e he hve => hvu_not_VD (he_sub_VD e he hve)
    let jOf : ∀ s : Finset (Fin K'.n), s ∈ cut2cSdFinset K' → Fin N :=
      fun s hs => cut2cSdEquiv K' ⟨s, hs⟩
    have hjOf_simp : ∀ (s : Finset (Fin K'.n)) (hs : s ∈ cut2cSdFinset K'),
        (cut2cldSimpOf K') (jOf s hs) = s := by
      intro s hs
      show ((cut2cSdEquiv K').symm (cut2cSdEquiv K' ⟨s, hs⟩)).1 = s
      simp
    have hDb_tet : ∀ f ∈ D_b, ∃ t ∈ K'.tets,
        (vMap u) ∈ zhTetFinset t ∧ f = zhTetFinset t \ {(vMap u)} ∧ insert (vMap u) f = zhTetFinset t := by
      intro f hf
      have hf' : f ∈ cut2clHemiTris K' h' c₁ vMap u b := hf
      dsimp only [cut2clHemiTris] at hf'
      rcases List.mem_map.mp hf' with ⟨t, ht_filt, rfl⟩
      have ht_mem : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
      have hvu_t : (vMap u) ∈ zhTetFinset t := by
        have hd := (List.mem_filter.mp ht_filt).2
        classical exact (of_decide_eq_true hd).1
      refine ⟨t, ht_mem, hvu_t, rfl, ?_⟩
      rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hvu_t]
    have hsd_of_f : ∀ f ∈ D_b, ∀ s : Finset (Fin K'.n),
        s.Nonempty → s ⊆ insert (vMap u) f → s ∈ cut2cSdFinset K' := by
      intro f hf s hs_ne hs_sub
      rcases hDb_tet f hf with ⟨t, ht_mem, _, _, hins_eq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ne, t, ht_mem, hs_sub.trans (by rw [hins_eq])⟩
    have hsd_v2 : ∀ w ∈ V_int, ({(vMap u), w} : Finset (Fin K'.n)) ∈ cut2cSdFinset K' := by
      intro w hw
      rcases ((hVint_iff w).mp hw).2.2 with ⟨f, hf, hwf⟩
      refine hsd_of_f f hf {(vMap u), w} ⟨(vMap u), by simp⟩ ?_
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_insert_self (vMap u) f
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_insert_of_mem hwf
    have hsd_v3 : ∀ e ∈ E_D, insert (vMap u) e ∈ cut2cSdFinset K' := by
      intro e he
      rcases (Finset.mem_filter.mp he).2.2 with ⟨f, hf, hef⟩
      exact hsd_of_f f hf (insert (vMap u) e) ⟨(vMap u), Finset.mem_insert_self (vMap u) e⟩
        (Finset.insert_subset_insert (vMap u) hef)
    have hsd_v4 : ∀ f ∈ D_b, insert (vMap u) f ∈ cut2cSdFinset K' := by
      intro f hf
      exact hsd_of_f f hf (insert (vMap u) f) ⟨(vMap u), Finset.mem_insert_self (vMap u) f⟩ Finset.Subset.rfl
    let V_lid := surf2Verts N L_lid
    let V_2 := V_lid.filter (fun j => ((cut2cldSimpOf K') j).card = 2)
    let V_3 := V_lid.filter (fun j => ((cut2cldSimpOf K') j).card = 3)
    let V_4 := V_lid.filter (fun j => ((cut2cldSimpOf K') j).card = 4)
    have hV_part : V_lid.card = V_2.card + V_3.card + V_4.card := by
      have hunion : V_lid = (V_2 ∪ V_3) ∪ V_4 := by
        ext j
        simp only [V_2, V_3, V_4, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hj
          rcases (hVert_grade j hj).2 with h2 | h3 | h4
          · exact Or.inl (Or.inl ⟨hj, h2⟩)
          · exact Or.inl (Or.inr ⟨hj, h3⟩)
          · exact Or.inr ⟨hj, h4⟩
        · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
      have hdisj23 : Disjoint V_2 V_3 := by
        rw [Finset.disjoint_left]
        intro j hj2 hj3
        have h2 := (Finset.mem_filter.mp hj2).2
        have h3 := (Finset.mem_filter.mp hj3).2
        omega
      have hdisj23_4 : Disjoint (V_2 ∪ V_3) V_4 := by
        rw [Finset.disjoint_left]
        intro j hj23 hj4
        have h4 := (Finset.mem_filter.mp hj4).2
        rcases Finset.mem_union.mp hj23 with hj2 | hj3
        · have h2 := (Finset.mem_filter.mp hj2).2; omega
        · have h3 := (Finset.mem_filter.mp hj3).2; omega
      calc V_lid.card = ((V_2 ∪ V_3) ∪ V_4).card := congrArg Finset.card hunion
        _ = (V_2 ∪ V_3).card + V_4.card := Finset.card_union_of_disjoint hdisj23_4
        _ = V_2.card + V_3.card + V_4.card := by rw [Finset.card_union_of_disjoint hdisj23]
    have hV2_card : V_2.card = V_int.card := by
      symm
      refine Finset.card_bij (fun w hw => jOf {(vMap u), w} (hsd_v2 w hw)) ?_ ?_ ?_
      · intro w hw
        obtain ⟨j, hj_V, hc2, hj_eq⟩ := (hVert2 {(vMap u), w}).mpr ⟨w, hw, rfl⟩
        have hj_id : jOf {(vMap u), w} (hsd_v2 w hw) = j := hSimp_inj (by rw [hjOf_simp, hj_eq])
        rw [hj_id]
        exact Finset.mem_filter.mpr ⟨hj_V, hc2⟩
      · intro w₁ hw₁ w₂ _ hj_eq
        have heq : ({(vMap u), w₁} : Finset (Fin K'.n)) = {(vMap u), w₂} := by
          have h1 := congrArg (cut2cldSimpOf K') hj_eq
          rwa [hjOf_simp, hjOf_simp] at h1
        have hw₁_not_C2 : w₁ ∉ C'₂ := ((hVint_iff w₁).mp hw₁).1
        have hm : w₁ ∈ ({(vMap u), w₂} : Finset (Fin K'.n)) := by rw [← heq]; simp
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact False.elim (hw₁_not_C2 hvu_mem_C2)
        · exact Finset.mem_singleton.mp hm'
      · intro j hj
        have hj_V := (Finset.mem_filter.mp hj).1
        have hc2 := (Finset.mem_filter.mp hj).2
        obtain ⟨w, hw, hj_eq⟩ := (hVert2 ((cut2cldSimpOf K') j)).mp ⟨j, hj_V, hc2, rfl⟩
        exact ⟨w, hw, hSimp_inj (by rw [hjOf_simp, hj_eq])⟩
    have hV3_card : V_3.card = (E_D \ E_α).card := by
      symm
      refine Finset.card_bij (fun e he => jOf (insert (vMap u) e) (hsd_v3 e (Finset.mem_sdiff.mp he).1)) ?_ ?_ ?_
      · intro e he
        obtain ⟨j, hj_V, hc3, hj_eq⟩ := (hVert3 (insert (vMap u) e)).mpr ⟨e, he, rfl⟩
        have hj_id : jOf (insert (vMap u) e) (hsd_v3 e (Finset.mem_sdiff.mp he).1) = j :=
          hSimp_inj (by rw [hjOf_simp, hj_eq])
        rw [hj_id]
        exact Finset.mem_filter.mpr ⟨hj_V, hc3⟩
      · intro e₁ he₁ e₂ he₂ hj_eq
        have hins : insert (vMap u) e₁ = insert (vMap u) e₂ := by
          have h1 := congrArg (cut2cldSimpOf K') hj_eq
          rwa [hjOf_simp, hjOf_simp] at h1
        have herase := congrArg (fun g => g.erase (vMap u)) hins
        rwa [Finset.erase_insert (hvu_not_e e₁ (Finset.mem_sdiff.mp he₁).1),
          Finset.erase_insert (hvu_not_e e₂ (Finset.mem_sdiff.mp he₂).1)] at herase
      · intro j hj
        have hj_V := (Finset.mem_filter.mp hj).1
        have hc3 := (Finset.mem_filter.mp hj).2
        obtain ⟨e, he, hj_eq⟩ := (hVert3 ((cut2cldSimpOf K') j)).mp ⟨j, hj_V, hc3, rfl⟩
        exact ⟨e, he, hSimp_inj (by rw [hjOf_simp, hj_eq])⟩
    have hV4_card : V_4.card = D_b.length := by
      rw [← List.toFinset_card_of_nodup hDb_nodup]
      symm
      refine Finset.card_bij (fun f hf => jOf (insert (vMap u) f) (hsd_v4 f (List.mem_toFinset.mp hf))) ?_ ?_ ?_
      · intro f hf
        obtain ⟨j, hj_V, hc4, hj_eq⟩ := (hVert4 (insert (vMap u) f)).mpr ⟨f, List.mem_toFinset.mp hf, rfl⟩
        have hj_id : jOf (insert (vMap u) f) (hsd_v4 f (List.mem_toFinset.mp hf)) = j :=
          hSimp_inj (by rw [hjOf_simp, hj_eq])
        rw [hj_id]
        exact Finset.mem_filter.mpr ⟨hj_V, hc4⟩
      · intro f₁ hf₁ f₂ hf₂ hj_eq
        have hins : insert (vMap u) f₁ = insert (vMap u) f₂ := by
          have h1 := congrArg (cut2cldSimpOf K') hj_eq
          rwa [hjOf_simp, hjOf_simp] at h1
        have herase := congrArg (fun g => g.erase (vMap u)) hins
        rwa [Finset.erase_insert (hvu_not_f_of f₁ (List.mem_toFinset.mp hf₁)),
          Finset.erase_insert (hvu_not_f_of f₂ (List.mem_toFinset.mp hf₂))] at herase
      · intro j hj
        have hj_V := (Finset.mem_filter.mp hj).1
        have hc4 := (Finset.mem_filter.mp hj).2
        obtain ⟨f, hf, hj_eq⟩ := (hVert4 ((cut2cldSimpOf K') j)).mp ⟨j, hj_V, hc4, rfl⟩
        exact ⟨f, List.mem_toFinset.mpr hf, hSimp_inj (by rw [hjOf_simp, hj_eq])⟩
    have hVint_add_us : V_int.card + us.length = V_D.card := by
      have hcs := Finset.card_sdiff_add_card_eq_card hBu_sub_VD
      have hbc : B_u.card = us.length := hBu_card
      change V_int.card + B_u.card = V_D.card at hcs
      omega
    have hED_sdiff_add : (E_D \ E_α).card + E_α.card = E_D.card :=
      Finset.card_sdiff_add_card_eq_card hEα_sub
    let E_lid := surf2Edges N L_lid
    let F_lid := L_lid.toFinset
    have hFlid_card : F_lid.card = L_lid.length := List.toFinset_card_of_nodup hL_nodup
    let sumCard : Finset (Fin N) → ℕ := fun e => ∑ j ∈ e, ((cut2cldSimpOf K') j).card
    let E_23 := E_lid.filter (fun e => sumCard e = 5)
    let E_24 := E_lid.filter (fun e => sumCard e = 6)
    let E_34 := E_lid.filter (fun e => sumCard e = 7)
    have hSumCard_567 : ∀ e ∈ E_lid, sumCard e = 5 ∨ sumCard e = 6 ∨ sumCard e = 7 := by
      intro e he
      obtain ⟨j_a, j_b, rfl, hssub, hcases⟩ := hEdge_ssub e he
      have hne : j_a ≠ j_b := fun h => by subst h; exact lt_irrefl _ (Finset.card_lt_card hssub)
      have hsp : sumCard {j_a, j_b} = ((cut2cldSimpOf K') j_a).card + ((cut2cldSimpOf K') j_b).card := Finset.sum_pair hne
      rcases hcases with ⟨hc2, hc3 | hc4⟩ | ⟨hc3, hc4⟩ <;> omega
    have hE_part : E_lid.card = E_23.card + E_24.card + E_34.card := by
      let E_not5 := E_lid.filter (fun e => ¬ sumCard e = 5)
      have h1 : E_23.card + E_not5.card = E_lid.card :=
        Finset.card_filter_add_card_filter_not (fun e => sumCard e = 5)
      have h2 : (E_not5.filter (fun e => sumCard e = 6)).card +
          (E_not5.filter (fun e => ¬ sumCard e = 6)).card = E_not5.card :=
        Finset.card_filter_add_card_filter_not (fun e => sumCard e = 6)
      have h3 : E_not5.filter (fun e => sumCard e = 6) = E_24 := by
        dsimp only [E_not5, E_24]
        rw [Finset.filter_filter]
        apply Finset.filter_congr
        intro e _; omega
      have h4 : E_not5.filter (fun e => ¬ sumCard e = 6) = E_34 := by
        dsimp only [E_not5, E_34]
        rw [Finset.filter_filter]
        apply Finset.filter_congr
        intro e he
        have := hSumCard_567 e he
        omega
      rw [h3, h4] at h2
      omega
    have hSum_Flid_eq_mult : ∀ e : Finset (Fin N),
        (∑ τ ∈ F_lid, if e ⊆ τ then (1 : ℕ) else 0) =
        (L_lid.filter (fun τ => decide (e ⊆ τ))).length := by
      intro e
      rw [← Finset.card_filter]
      have hnodup_f : (L_lid.filter (fun τ => decide (e ⊆ τ))).Nodup := hL_nodup.filter _
      rw [← List.toFinset_card_of_nodup hnodup_f]
      congr 1
      ext τ
      simp [F_lid]
    have hTri_edges : ∀ τ ∈ F_lid,
        (∑ e ∈ E_23, if e ⊆ τ then (1 : ℕ) else 0) = 1 ∧
        (∑ e ∈ E_24, if e ⊆ τ then (1 : ℕ) else 0) = 1 := by
      intro τ hτ_F
      have hτ : τ ∈ L_lid := List.mem_toFinset.mp hτ_F
      obtain ⟨j₁, j₂, j₃, f, w, x, hf_Db, hw_inter, hx_sdiff, hj₁_eq, hj₂_eq, hj₃_eq, rfl⟩ :=
        (hL_mem τ).mp hτ
      have hw_int : w ∈ V_int := (Finset.mem_inter.mp hw_inter).2
      have hw_not_C2 : w ∉ C'₂ := ((hVint_iff w).mp hw_int).1
      have hvu_w : (vMap u) ≠ w := fun h => hw_not_C2 (h ▸ hvu_mem_C2)
      have hxw : x ≠ w := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx_sdiff).2
      have hx_vu : x ≠ (vMap u) := fun h => hvu_not_f_of f hf_Db (h ▸ (Finset.mem_sdiff.mp hx_sdiff).1)
      have hc1 : ((cut2cldSimpOf K') j₁).card = 2 := by rw [hj₁_eq, Finset.card_pair hvu_w]
      have hc2 : ((cut2cldSimpOf K') j₂).card = 3 := by
        rw [hj₂_eq, Finset.card_insert_of_notMem (by simp [hvu_w, hx_vu.symm]),
          Finset.card_pair hxw.symm]
      have hc3 : ((cut2cldSimpOf K') j₃).card = 4 := by
        rw [hj₃_eq, Finset.card_insert_of_notMem (hvu_not_f_of f hf_Db), (hDb_mem f hf_Db).1]
      have h12 : j₁ ≠ j₂ := fun h => by rw [h] at hc1; omega
      have h13 : j₁ ≠ j₃ := fun h => by rw [h] at hc1; omega
      have h23 : j₂ ≠ j₃ := fun h => by rw [h] at hc2; omega
      have hSub2 : ∀ e : Finset (Fin N), e.card = 2 → e ⊆ {j₁, j₂, j₃} →
          e = {j₁, j₂} ∨ e = {j₁, j₃} ∨ e = {j₂, j₃} := by
        intro e he_c2 he_sub
        have hc_t : ({j₁, j₂, j₃} : Finset (Fin N)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
        have hc_sd : (({j₁, j₂, j₃} : Finset (Fin N)) \ e).card = 1 := by
          have hcs := Finset.card_sdiff_add_card_eq_card he_sub
          omega
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hc_sd
        have hq_mem : q ∈ ({j₁, j₂, j₃} : Finset (Fin N)) \ e := by rw [hq_eq]; simp
        have hq_t : q ∈ ({j₁, j₂, j₃} : Finset (Fin N)) := (Finset.mem_sdiff.mp hq_mem).1
        have he_compl : e = ({j₁, j₂, j₃} : Finset (Fin N)) \ {q} := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · intro hze
            refine ⟨he_sub hze, fun hzq => ?_⟩
            subst hzq
            exact (Finset.mem_sdiff.mp hq_mem).2 hze
          · rintro ⟨hzt, hznq⟩
            by_contra hnze
            have hm : z ∈ ({j₁, j₂, j₃} : Finset (Fin N)) \ e := Finset.mem_sdiff.mpr ⟨hzt, hnze⟩
            rw [hq_eq] at hm
            exact hznq (Finset.mem_singleton.mp hm)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_t
        rcases hq_t with rfl | rfl | rfl
        · right; right
          rw [he_compl]
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact False.elim (hne rfl)
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), h12.symm⟩
            · exact ⟨Or.inr (Or.inr rfl), h13.symm⟩
        · right; left
          rw [he_compl]
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact Or.inl rfl
            · exact False.elim (hne rfl)
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, h12⟩
            · exact ⟨Or.inr (Or.inr rfl), h23.symm⟩
        · left
          rw [he_compl]
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (hne rfl)
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, h13⟩
            · exact ⟨Or.inr (Or.inl rfl), h23⟩
      have hsc12 : sumCard {j₁, j₂} = 5 := by dsimp only [sumCard]; rw [Finset.sum_pair h12, hc1, hc2]
      have hsc13 : sumCard {j₁, j₃} = 6 := by dsimp only [sumCard]; rw [Finset.sum_pair h13, hc1, hc3]
      have hsc23 : sumCard {j₂, j₃} = 7 := by dsimp only [sumCard]; rw [Finset.sum_pair h23, hc2, hc3]
      have h12_sub : ({j₁, j₂} : Finset (Fin N)) ⊆ {j₁, j₂, j₃} := by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      have h13_sub : ({j₁, j₃} : Finset (Fin N)) ⊆ {j₁, j₂, j₃} := by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      have he12_E : ({j₁, j₂} : Finset (Fin N)) ∈ E_23 :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair h12,
          {j₁, j₂, j₃}, hτ, h12_sub⟩, hsc12⟩
      have he13_E : ({j₁, j₃} : Finset (Fin N)) ∈ E_24 :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair h13,
          {j₁, j₂, j₃}, hτ, h13_sub⟩, hsc13⟩
      constructor
      · rw [Finset.sum_eq_single {j₁, j₂}]
        · exact if_pos h12_sub
        · intro e he23 hne_12
          refine if_neg (fun he_sub => ?_)
          have he_c2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he23).1).2.1
          have hsc5 := (Finset.mem_filter.mp he23).2
          rcases hSub2 e he_c2 he_sub with rfl | rfl | rfl
          · exact hne_12 rfl
          · omega
          · omega
        · intro hnot; exact absurd he12_E hnot
      · rw [Finset.sum_eq_single {j₁, j₃}]
        · exact if_pos h13_sub
        · intro e he24 hne_13
          refine if_neg (fun he_sub => ?_)
          have he_c2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he24).1).2.1
          have hsc6 := (Finset.mem_filter.mp he24).2
          rcases hSub2 e he_c2 he_sub with rfl | rfl | rfl
          · omega
          · exact hne_13 rfl
          · omega
        · intro hnot; exact absurd he13_E hnot
    have hId_24 : 2 * E_24.card = F_lid.card := by
      have hLHS : ∑ e ∈ E_24, ∑ τ ∈ F_lid, (if e ⊆ τ then (1 : ℕ) else 0) = 2 * E_24.card := by
        have hcongr : ∀ e ∈ E_24, (∑ τ ∈ F_lid, if e ⊆ τ then (1 : ℕ) else 0) = 2 := by
          intro e he24
          rw [hSum_Flid_eq_mult]
          have he_lid := (Finset.mem_filter.mp he24).1
          have hsc6 := (Finset.mem_filter.mp he24).2
          obtain ⟨j_a, j_b, rfl, hssub, hcases⟩ := hEdge_ssub e he_lid
          have hne : j_a ≠ j_b := fun h => by subst h; exact lt_irrefl _ (Finset.card_lt_card hssub)
          have hsp : sumCard {j_a, j_b} = ((cut2cldSimpOf K') j_a).card + ((cut2cldSimpOf K') j_b).card := Finset.sum_pair hne
          have hc24 : ((cut2cldSimpOf K') j_a).card = 2 ∧ ((cut2cldSimpOf K') j_b).card = 4 := by
            rcases hcases with ⟨hc2, hc3 | hc4⟩ | ⟨hc3, hc4⟩ <;> omega
          exact hMult24_eq2 {j_a, j_b} he_lid ⟨⟨j_a, by simp, hc24.1⟩, ⟨j_b, by simp, hc24.2⟩⟩
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
      have hRHS : ∑ τ ∈ F_lid, ∑ e ∈ E_24, (if e ⊆ τ then (1 : ℕ) else 0) = F_lid.card := by
        rw [Finset.sum_congr rfl (fun τ hτ => (hTri_edges τ hτ).2), Finset.sum_const, smul_eq_mul, mul_one]
      rw [← hLHS, ← hRHS, Finset.sum_comm]
    let bdry23 := E_23.filter (fun e => e ∈ surf2BdryEdges N L_lid)
    have hId_23 : 2 * E_23.card = F_lid.card + bdry23.card := by
      let int23 := E_23.filter (fun e => e ∉ surf2BdryEdges N L_lid)
      have hsplit23 : bdry23.card + int23.card = E_23.card :=
        Finset.card_filter_add_card_filter_not (fun e => e ∈ surf2BdryEdges N L_lid)
      have hLHS : ∑ e ∈ E_23, ∑ τ ∈ F_lid, (if e ⊆ τ then (1 : ℕ) else 0) =
          bdry23.card + 2 * int23.card := by
        rw [← Finset.sum_filter_add_sum_filter_not E_23 (fun e => e ∈ surf2BdryEdges N L_lid)]
        have hc_b : ∀ e ∈ bdry23, (∑ τ ∈ F_lid, if e ⊆ τ then (1 : ℕ) else 0) = 1 := by
          intro e he
          rw [hSum_Flid_eq_mult]
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2
        have hc_i : ∀ e ∈ int23, (∑ τ ∈ F_lid, if e ⊆ τ then (1 : ℕ) else 0) = 2 := by
          intro e he
          rw [hSum_Flid_eq_mult]
          have he_lid : e ∈ E_lid := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
          have hnot_b : e ∉ surf2BdryEdges N L_lid := (Finset.mem_filter.mp he).2
          rcases hEdge_mult12 e he_lid with h1 | h2
          · exact False.elim (hnot_b (Finset.mem_filter.mpr ⟨he_lid, h1⟩))
          · exact h2
        rw [Finset.sum_congr rfl hc_b, Finset.sum_congr rfl hc_i,
          Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        omega
      have hRHS : ∑ τ ∈ F_lid, ∑ e ∈ E_23, (if e ⊆ τ then (1 : ℕ) else 0) = F_lid.card := by
        rw [Finset.sum_congr rfl (fun τ hτ => (hTri_edges τ hτ).1), Finset.sum_const, smul_eq_mul, mul_one]
      have hEqSum : bdry23.card + 2 * int23.card = F_lid.card := by
        rw [← hLHS, ← hRHS, Finset.sum_comm]
      omega
    have hProd_filter_card : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
        (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidablePred fun p : α × β => R p.1 p.2]
        [∀ a, DecidablePred (R a)],
        ((A ×ˢ B).filter (fun p => R p.1 p.2)).card = ∑ a ∈ A, (B.filter (fun b => R a b)).card := by
      intro α β _ _ A B R _ _
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.card_filter]
    have hId_34 : E_34.card + E_bdryK.card = 2 * (E_D \ E_α).card := by
      let P_34 := ((E_D \ E_α) ×ˢ D_b.toFinset).filter (fun p => p.1 ⊆ p.2)
      have hE34_eq_P : E_34.card = P_34.card := by
        symm
        refine Finset.card_bij
          (fun p hp =>
            let he_D := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
            let hf_Db := List.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
            {jOf (insert (vMap u) p.1) (hsd_v3 p.1 he_D), jOf (insert (vMap u) p.2) (hsd_v4 p.2 hf_Db)})
          ?_ ?_ ?_
        · intro p hp
          have he_sdiff : p.1 ∈ E_D \ E_α := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          have he_D : p.1 ∈ E_D := (Finset.mem_sdiff.mp he_sdiff).1
          have hf_Db : p.2 ∈ D_b := List.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
          have hef : p.1 ⊆ p.2 := (Finset.mem_filter.mp hp).2
          let jb := jOf (insert (vMap u) p.1) (hsd_v3 p.1 he_D)
          let jc := jOf (insert (vMap u) p.2) (hsd_v4 p.2 hf_Db)
          obtain ⟨he_lid, hcb, hcc⟩ := (hEdge34_iff jb jc).mpr
            ⟨p.1, he_sdiff, p.2, hf_Db, hef, hjOf_simp _ _, hjOf_simp _ _⟩
          have hne : jb ≠ jc := fun h => by rw [h] at hcb; omega
          refine Finset.mem_filter.mpr ⟨he_lid, ?_⟩
          dsimp only [sumCard]
          rw [Finset.sum_pair hne, hcb, hcc]
        · intro p₁ hp₁ p₂ hp₂ hpair_eq
          have he₁_D : p₁.1 ∈ E_D := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1
          have hf₁_Db : p₁.2 ∈ D_b := List.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
          have he₂_D : p₂.1 ∈ E_D := (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1).1
          have hf₂_Db : p₂.2 ∈ D_b := List.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
          let jb₁ := jOf (insert (vMap u) p₁.1) (hsd_v3 p₁.1 he₁_D)
          let jc₁ := jOf (insert (vMap u) p₁.2) (hsd_v4 p₁.2 hf₁_Db)
          let jb₂ := jOf (insert (vMap u) p₂.1) (hsd_v3 p₂.1 he₂_D)
          let jc₂ := jOf (insert (vMap u) p₂.2) (hsd_v4 p₂.2 hf₂_Db)
          have hcb₁ : ((cut2cldSimpOf K') jb₁).card = 3 := by
            rw [hjOf_simp, Finset.card_insert_of_notMem (hvu_not_e p₁.1 he₁_D),
              (Finset.mem_filter.mp he₁_D).2.1]
          have hcc₁ : ((cut2cldSimpOf K') jc₁).card = 4 := by
            rw [hjOf_simp, Finset.card_insert_of_notMem (hvu_not_f_of p₁.2 hf₁_Db), (hDb_mem p₁.2 hf₁_Db).1]
          have hcb₂ : ((cut2cldSimpOf K') jb₂).card = 3 := by
            rw [hjOf_simp, Finset.card_insert_of_notMem (hvu_not_e p₂.1 he₂_D),
              (Finset.mem_filter.mp he₂_D).2.1]
          have hcc₂ : ((cut2cldSimpOf K') jc₂).card = 4 := by
            rw [hjOf_simp, Finset.card_insert_of_notMem (hvu_not_f_of p₂.2 hf₂_Db), (hDb_mem p₂.2 hf₂_Db).1]
          have hjb_eq : jb₁ = jb₂ := by
            have hm : jb₁ ∈ ({jb₂, jc₂} : Finset (Fin N)) := by
              dsimp only [jb₁, jb₂, jc₂]
              rw [← hpair_eq]
              exact Finset.mem_insert_self _ _
            rcases Finset.mem_insert.mp hm with h_eq | hm'
            · exact h_eq
            · rw [Finset.mem_singleton.mp hm'] at hcb₁; omega
          have hjc_eq : jc₁ = jc₂ := by
            have hm : jc₁ ∈ ({jb₂, jc₂} : Finset (Fin N)) := by
              dsimp only [jc₁, jb₂, jc₂]
              rw [← hpair_eq]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            rcases Finset.mem_insert.mp hm with h_eq | hm'
            · rw [h_eq] at hcc₁; omega
            · exact Finset.mem_singleton.mp hm'
          have he_eq : p₁.1 = p₂.1 := by
            have hins : insert (vMap u) p₁.1 = insert (vMap u) p₂.1 := by
              have h1 := congrArg (cut2cldSimpOf K') hjb_eq
              rwa [hjOf_simp, hjOf_simp] at h1
            have herase := congrArg (fun g => g.erase (vMap u)) hins
            rwa [Finset.erase_insert (hvu_not_e p₁.1 he₁_D),
              Finset.erase_insert (hvu_not_e p₂.1 he₂_D)] at herase
          have hf_eq : p₁.2 = p₂.2 := by
            have hins : insert (vMap u) p₁.2 = insert (vMap u) p₂.2 := by
              have h1 := congrArg (cut2cldSimpOf K') hjc_eq
              rwa [hjOf_simp, hjOf_simp] at h1
            have herase := congrArg (fun g => g.erase (vMap u)) hins
            rwa [Finset.erase_insert (hvu_not_f_of p₁.2 hf₁_Db),
              Finset.erase_insert (hvu_not_f_of p₂.2 hf₂_Db)] at herase
          exact Prod.ext he_eq hf_eq
        · intro e_lid he34
          have he_lid := (Finset.mem_filter.mp he34).1
          have hsc7 := (Finset.mem_filter.mp he34).2
          obtain ⟨jb, jc, rfl, hssub, hcases⟩ := hEdge_ssub e_lid he_lid
          have hne : jb ≠ jc := fun h => by subst h; exact lt_irrefl _ (Finset.card_lt_card hssub)
          have hsp : sumCard {jb, jc} = ((cut2cldSimpOf K') jb).card + ((cut2cldSimpOf K') jc).card := Finset.sum_pair hne
          have hc34 : ((cut2cldSimpOf K') jb).card = 3 ∧ ((cut2cldSimpOf K') jc).card = 4 := by
            rcases hcases with ⟨hc2, hc3 | hc4⟩ | ⟨hc3, hc4⟩ <;> omega
          obtain ⟨e, he_sdiff, f, hf_Db, hef, hjb_s, hjc_s⟩ :=
            (hEdge34_iff jb jc).mp ⟨he_lid, hc34.1, hc34.2⟩
          refine ⟨(e, f), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he_sdiff, List.mem_toFinset.mpr hf_Db⟩, hef⟩, ?_⟩
          dsimp only
          have h1 : jOf (insert (vMap u) e) (hsd_v3 e (Finset.mem_sdiff.mp he_sdiff).1) = jb :=
            hSimp_inj (by rw [hjOf_simp, hjb_s])
          have h2 : jOf (insert (vMap u) f) (hsd_v4 f hf_Db) = jc :=
            hSimp_inj (by rw [hjOf_simp, hjc_s])
          rw [h1, h2]
      rw [hE34_eq_P]
      dsimp only [P_34]
      rw [hProd_filter_card (E_D \ E_α) D_b.toFinset (fun e f => e ⊆ f)]
      have hbk_sub : E_bdryK ⊆ E_D \ E_α := by
        intro e he_bk
        have he_D : e ∈ E_D := ((hEbk_mem e).mp he_bk).1
        have he_not_α : e ∉ E_α := Finset.disjoint_right.mp hDisj_α_bdryK he_bk
        exact Finset.mem_sdiff.mpr ⟨he_D, he_not_α⟩
      have hunion_bk : E_bdryK ∪ ((E_D \ E_α) \ E_bdryK) = E_D \ E_α :=
        Finset.union_sdiff_of_subset hbk_sub
      have hdisj_bk : Disjoint E_bdryK ((E_D \ E_α) \ E_bdryK) := disjoint_sdiff_self_right
      have hcard_bk : ((E_D \ E_α) \ E_bdryK).card + E_bdryK.card = (E_D \ E_α).card :=
        Finset.card_sdiff_add_card_eq_card hbk_sub
      have hsum_bk_eq : (∑ e ∈ E_D \ E_α, (D_b.toFinset.filter (fun f => e ⊆ f)).card) =
          (∑ e ∈ E_bdryK ∪ ((E_D \ E_α) \ E_bdryK), (D_b.toFinset.filter (fun f => e ⊆ f)).card) := by
        rw [hunion_bk]
      rw [hsum_bk_eq, Finset.sum_union hdisj_bk]
      have hCe_len : ∀ e : Finset (Fin K'.n),
          (D_b.toFinset.filter (fun f => e ⊆ f)).card = (D_b.filter (fun f => decide (e ⊆ f))).length := by
        intro e
        rw [← List.toFinset_card_of_nodup (hDb_nodup.filter _)]
        congr 1; ext f; simp [D_b]
      have hsum_bk1 : ∀ e ∈ E_bdryK, (D_b.toFinset.filter (fun f => e ⊆ f)).card = 1 := by
        intro e he_bk
        rw [hCe_len]
        have he_D : e ∈ E_D := ((hEbk_mem e).mp he_bk).1
        have he_bdryD : e ∈ surf2BdryEdges K'.n D_b := by
          rw [hBdryD_eq]
          exact Finset.mem_union_right _ he_bk
        exact (hMult_D e he_D).1 he_bdryD
      have hsum_bk2 : ∀ e ∈ (E_D \ E_α) \ E_bdryK, (D_b.toFinset.filter (fun f => e ⊆ f)).card = 2 := by
        intro e he_rest
        rw [hCe_len]
        have he_sdiff : e ∈ E_D \ E_α := (Finset.mem_sdiff.mp he_rest).1
        have he_nbk : e ∉ E_bdryK := (Finset.mem_sdiff.mp he_rest).2
        have he_D : e ∈ E_D := (Finset.mem_sdiff.mp he_sdiff).1
        have he_nα : e ∉ E_α := (Finset.mem_sdiff.mp he_sdiff).2
        have he_not_bdryD : e ∉ surf2BdryEdges K'.n D_b := by
          rw [hBdryD_eq, Finset.mem_union]
          rintro (h1 | h2)
          · exact he_nα h1
          · exact he_nbk h2
        exact (hMult_D e he_D).2 he_not_bdryD
      rw [Finset.sum_congr rfl hsum_bk1, Finset.sum_congr rfl hsum_bk2,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      omega
    have hBdry23_sum : bdry23.card = ∑ e ∈ E_bdryK, (e ∩ V_int).card := by
      let P_b23 := (E_bdryK ×ˢ V_int).filter (fun p => p.2 ∈ p.1)
      have hcard_eq : bdry23.card = P_b23.card := by
        symm
        refine Finset.card_bij
          (fun p hp =>
            let he_D := ((hEbk_mem p.1).mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
            let hw_int := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
            {jOf {(vMap u), p.2} (hsd_v2 p.2 hw_int), jOf (insert (vMap u) p.1) (hsd_v3 p.1 he_D)})
          ?_ ?_ ?_
        · intro p hp
          have he_bk : p.1 ∈ E_bdryK := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          have he_D : p.1 ∈ E_D := ((hEbk_mem p.1).mp he_bk).1
          have hw_int : p.2 ∈ V_int := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
          have hw_e : p.2 ∈ p.1 := (Finset.mem_filter.mp hp).2
          let j₁ := jOf {(vMap u), p.2} (hsd_v2 p.2 hw_int)
          let j₂ := jOf (insert (vMap u) p.1) (hsd_v3 p.1 he_D)
          have he_bdry : ({j₁, j₂} : Finset (Fin N)) ∈ surf2BdryEdges N L_lid :=
            (hBdry_lid_iff {j₁, j₂}).mpr (Or.inl ⟨j₁, j₂, p.1, p.2, he_bk,
              Finset.mem_inter.mpr ⟨hw_e, hw_int⟩, hjOf_simp _ _, hjOf_simp _ _, rfl⟩)
          have he_lid : ({j₁, j₂} : Finset (Fin N)) ∈ E_lid := (Finset.mem_filter.mp he_bdry).1
          have hw_not_C2 : p.2 ∉ C'₂ := ((hVint_iff p.2).mp hw_int).1
          have hvu_w : (vMap u) ≠ p.2 := fun h => hw_not_C2 (h ▸ hvu_mem_C2)
          have hc1 : ((cut2cldSimpOf K') j₁).card = 2 := by rw [hjOf_simp, Finset.card_pair hvu_w]
          have hc2 : ((cut2cldSimpOf K') j₂).card = 3 := by
            rw [hjOf_simp, Finset.card_insert_of_notMem (hvu_not_e p.1 he_D),
              (Finset.mem_filter.mp he_D).2.1]
          have hne : j₁ ≠ j₂ := fun h => by rw [h] at hc1; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he_lid, ?_⟩, he_bdry⟩
          dsimp only [sumCard]
          rw [Finset.sum_pair hne, hc1, hc2]
        · intro p₁ hp₁ p₂ hp₂ hpair_eq
          have he₁_D : p₁.1 ∈ E_D := ((hEbk_mem p₁.1).mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1
          have hw₁_int : p₁.2 ∈ V_int := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
          have he₂_D : p₂.1 ∈ E_D := ((hEbk_mem p₂.1).mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1).1
          have hw₂_int : p₂.2 ∈ V_int := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
          let j₁₁ := jOf {(vMap u), p₁.2} (hsd_v2 p₁.2 hw₁_int)
          let j₂₁ := jOf (insert (vMap u) p₁.1) (hsd_v3 p₁.1 he₁_D)
          let j₁₂ := jOf {(vMap u), p₂.2} (hsd_v2 p₂.2 hw₂_int)
          let j₂₂ := jOf (insert (vMap u) p₂.1) (hsd_v3 p₂.1 he₂_D)
          have hw₁_not_C2 : p₁.2 ∉ C'₂ := ((hVint_iff p₁.2).mp hw₁_int).1
          have hw₂_not_C2 : p₂.2 ∉ C'₂ := ((hVint_iff p₂.2).mp hw₂_int).1
          have hvu_ne_p1 : vMap u ≠ p₁.2 := fun h => hw₁_not_C2 (h ▸ hvu_mem_C2)
          have hvu_ne_p2 : vMap u ≠ p₂.2 := fun h => hw₂_not_C2 (h ▸ hvu_mem_C2)
          have hc₁₁ : ((cut2cldSimpOf K') j₁₁).card = 2 := by
            rw [hjOf_simp, Finset.card_pair hvu_ne_p1]
          have hc₂₁ : ((cut2cldSimpOf K') j₂₁).card = 3 := by
            rw [hjOf_simp, Finset.card_insert_of_notMem (hvu_not_e p₁.1 he₁_D),
              (Finset.mem_filter.mp he₁_D).2.1]
          have hc₁₂ : ((cut2cldSimpOf K') j₁₂).card = 2 := by
            rw [hjOf_simp, Finset.card_pair hvu_ne_p2]
          have hc₂₂ : ((cut2cldSimpOf K') j₂₂).card = 3 := by
            rw [hjOf_simp, Finset.card_insert_of_notMem (hvu_not_e p₂.1 he₂_D),
              (Finset.mem_filter.mp he₂_D).2.1]
          have hj1_eq : j₁₁ = j₁₂ := by
            have hm : j₁₁ ∈ ({j₁₂, j₂₂} : Finset (Fin N)) := by
              dsimp only [j₁₁, j₁₂, j₂₂]
              rw [← hpair_eq]
              exact Finset.mem_insert_self _ _
            rcases Finset.mem_insert.mp hm with h_eq | hm'
            · exact h_eq
            · rw [Finset.mem_singleton.mp hm'] at hc₁₁; omega
          have hj2_eq : j₂₁ = j₂₂ := by
            have hm : j₂₁ ∈ ({j₁₂, j₂₂} : Finset (Fin N)) := by
              dsimp only [j₂₁, j₁₂, j₂₂]
              rw [← hpair_eq]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            rcases Finset.mem_insert.mp hm with h_eq | hm'
            · rw [h_eq] at hc₂₁; omega
            · exact Finset.mem_singleton.mp hm'
          have hw_eq : p₁.2 = p₂.2 := by
            have hpair : ({(vMap u), p₁.2} : Finset (Fin K'.n)) = {(vMap u), p₂.2} := by
              have h1 := congrArg (cut2cldSimpOf K') hj1_eq
              rwa [hjOf_simp, hjOf_simp] at h1
            have hm : p₁.2 ∈ ({(vMap u), p₂.2} : Finset (Fin K'.n)) := by rw [← hpair]; simp
            rcases Finset.mem_insert.mp hm with hvu_eq | hm'
            · exact False.elim (hw₁_not_C2 (hvu_eq ▸ hvu_mem_C2))
            · exact Finset.mem_singleton.mp hm'
          have he_eq : p₁.1 = p₂.1 := by
            have hins : insert (vMap u) p₁.1 = insert (vMap u) p₂.1 := by
              have h1 := congrArg (cut2cldSimpOf K') hj2_eq
              rwa [hjOf_simp, hjOf_simp] at h1
            have herase := congrArg (fun g => g.erase (vMap u)) hins
            rwa [Finset.erase_insert (hvu_not_e p₁.1 he₁_D),
              Finset.erase_insert (hvu_not_e p₂.1 he₂_D)] at herase
          exact Prod.ext he_eq hw_eq
        · intro e_lid hb23
          have he23 := (Finset.mem_filter.mp hb23).1
          have he_bdry := (Finset.mem_filter.mp hb23).2
          have he_lid := (Finset.mem_filter.mp he23).1
          have hsc5 := (Finset.mem_filter.mp he23).2
          obtain ⟨ja, jb, rfl, hssub, hcases⟩ := hEdge_ssub e_lid he_lid
          have hne : ja ≠ jb := fun h => by subst h; exact lt_irrefl _ (Finset.card_lt_card hssub)
          have hsp : sumCard {ja, jb} = ((cut2cldSimpOf K') ja).card + ((cut2cldSimpOf K') jb).card := Finset.sum_pair hne
          have hc23 : ((cut2cldSimpOf K') ja).card = 2 ∧ ((cut2cldSimpOf K') jb).card = 3 := by
            rcases hcases with ⟨hc2, hc3 | hc4⟩ | ⟨hc3, hc4⟩ <;> omega
          obtain ⟨e, he_bk, w, hw_inter, hja_s, hjb_s⟩ :=
            ((hMult23_eq1 ja jb ⟨he_lid, hc23.1, hc23.2⟩).mp (Finset.mem_filter.mp he_bdry).2)
          refine ⟨(e, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he_bk, (Finset.mem_inter.mp hw_inter).2⟩,
            (Finset.mem_inter.mp hw_inter).1⟩, ?_⟩
          dsimp only
          have h1 : jOf {vMap u, w} (hsd_v2 w (Finset.mem_inter.mp hw_inter).2) = ja :=
            hSimp_inj (by rw [hjOf_simp, hja_s])
          have h2 : jOf (insert (vMap u) e) (hsd_v3 e ((hEbk_mem e).mp he_bk).1) = jb :=
            hSimp_inj (by rw [hjOf_simp, hjb_s])
          rw [h1, h2]
      rw [hcard_eq]
      dsimp only [P_b23]
      rw [hProd_filter_card E_bdryK V_int (fun e w => w ∈ e)]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      congr 1
      ext w
      simp [Finset.mem_inter, and_comm]
    by_cases hu_int : u ∉ cyc₂_m ∧ u ∉ cyc₂_p
    · obtain ⟨hEα_len, hEbk_empty⟩ := hIntCase hu_int
      have hEbk_eq_empty : E_bdryK = ∅ := hEbk_empty
      have hEbk_zero : E_bdryK.card = 0 := by rw [hEbk_eq_empty, Finset.card_empty]
      have hb23_zero : bdry23.card = 0 := by rw [hBdry23_sum, hEbk_eq_empty, Finset.sum_empty]
      change (V_lid.card : ℤ) - (E_lid.card : ℤ) + (L_lid.length : ℤ) = 1
      change (V_D.card : ℤ) - (E_D.card : ℤ) + (D_b.length : ℤ) = 1 at hEuler_D
      change E_α.card = us.length at hEα_len
      omega
    · have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := by
        by_cases hm : u ∈ cyc₂_m
        · exact Or.inl hm
        · exact Or.inr (by by_contra hp; exact hu_int ⟨hm, hp⟩)
      have hEα_len : E_α.card = us.length - 1 := hBdryCase hu_bdry
      have h0 : 0 < us.length := by omega
      have hL : us.length - 1 < us.length := by omega
      obtain ⟨bChain, hbChain, _⟩ := hArcUniq hu_bdry h0 hL
      rcases hbChain with ⟨hb_len, _, hb_side, hb_face0, hb_faceL, _, hb_iff⟩
      have hb0 : 0 < bChain.length := by omega
      have hbL : bChain.length - 1 < bChain.length := by omega
      have hCorner_props : ∀ (i : Fin us.length) (w : Fin K'.n),
          w ∈ bChain → K'.isBdryFace {(vMap u), vMap (us[i.val]'i.isLt), w} →
          ({vMap (us[i.val]'i.isLt), w} : Finset (Fin K'.n)) ∈ E_bdryK ∧
          (({vMap (us[i.val]'i.isLt), w} : Finset (Fin K'.n)) ∩ V_int).card = 1 := by
        intro i w hw_b hbdryF
        rcases hb_side w hw_b with ⟨hw_not_C2, hw_side⟩
        have hlen1 := hbdryF.2
        have hne_nil : K'.tets.filter (fun t =>
            decide (({(vMap u), vMap (us[i.val]'i.isLt), w} : Finset (Fin K'.n)) ⊆ zhTetFinset t)) ≠ [] := by
          intro hnil; rw [hnil] at hlen1; simp at hlen1
        obtain ⟨t, ht_filt⟩ := List.exists_mem_of_ne_nil _ hne_nil
        have ht_mem : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
        have hsub_t : ({(vMap u), vMap (us[i.val]'i.isLt), w} : Finset (Fin K'.n)) ⊆ zhTetFinset t :=
          of_decide_eq_true (List.mem_filter.mp ht_filt).2
        have hvu_t : (vMap u) ∈ zhTetFinset t := hsub_t (by simp)
        have hw_tC : w ∈ zhTetFinset t \ C'₂ := Finset.mem_sdiff.mpr ⟨hsub_t (by simp), hw_not_C2⟩
        have hf_Db : zhTetFinset t \ {(vMap u)} ∈ D_b :=
          ((hTet_iff t ht_mem).mp ⟨hvu_t, w, hw_tC, hw_side⟩).2
        have hui_ne_u : us[i.val]'i.isLt ≠ u := fun h => hu_not_us (h ▸ List.getElem_mem i.isLt)
        have hvui_ne_vu : vMap (us[i.val]'i.isLt) ≠ (vMap u) := fun h => hui_ne_u (hvMap_inj h)
        have hw_ne_vu : w ≠ (vMap u) := fun h => hw_not_C2 (h ▸ hvu_mem_C2)
        have hvui_mem_C2 : vMap (us[i.val]'i.isLt) ∈ C'₂ :=
          Finset.mem_image.mpr ⟨us[i.val]'i.isLt, Finset.mem_univ _, rfl⟩
        have hvui_ne_w : vMap (us[i.val]'i.isLt) ≠ w := fun h => hw_not_C2 (h ▸ hvui_mem_C2)
        let e_c : Finset (Fin K'.n) := {vMap (us[i.val]'i.isLt), w}
        have hec_sub_f : e_c ⊆ zhTetFinset t \ {(vMap u)} := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzw
          · exact Finset.mem_sdiff.mpr ⟨hsub_t (by simp), Finset.notMem_singleton.mpr hvui_ne_vu⟩
          · rw [Finset.mem_singleton.mp hzw]
            exact Finset.mem_sdiff.mpr ⟨hsub_t (by simp), Finset.notMem_singleton.mpr hw_ne_vu⟩
        have hec_ED : e_c ∈ E_D := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.card_pair hvui_ne_w, zhTetFinset t \ {(vMap u)}, hf_Db, hec_sub_f⟩
        have hvui_Bu : vMap (us[i.val]'i.isLt) ∈ B_u :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨us[i.val]'i.isLt, List.getElem_mem i.isLt, rfl⟩)
        have hw_not_Bu : w ∉ B_u := fun h => hw_not_C2 (hBu_sub_C2 h)
        have hw_int : w ∈ V_int :=
          Finset.mem_sdiff.mpr ⟨hf_sub_VD _ hf_Db (hec_sub_f (by simp [e_c])), hw_not_Bu⟩
        have hec_bk : e_c ∈ E_bdryK :=
          (hEbk_mem e_c).mpr ⟨hec_ED, fun hsub => hw_not_Bu (hsub (by simp [e_c])), hbdryF⟩
        have hec_inter : e_c ∩ V_int = {w} := by
          ext z
          simp only [e_c, V_int, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
          constructor
          · rintro ⟨rfl | rfl, _, hnotB⟩
            · exact False.elim (hnotB hvui_Bu)
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, Finset.mem_sdiff.mp hw_int⟩
        exact ⟨hec_bk, by rw [hec_inter, Finset.card_singleton]⟩
      let e_0 : Finset (Fin K'.n) := {vMap (us[0]'h0), bChain[0]'hb0}
      let e_L : Finset (Fin K'.n) := {vMap (us[us.length - 1]'hL), bChain[bChain.length - 1]'hbL}
      obtain ⟨he0_bk, he0_c1⟩ := hCorner_props ⟨0, h0⟩ (bChain[0]'hb0) (List.getElem_mem hb0) (hb_face0 hb0)
      obtain ⟨heL_bk, heL_c1⟩ := hCorner_props ⟨us.length - 1, hL⟩ (bChain[bChain.length - 1]'hbL)
        (List.getElem_mem hbL) (hb_faceL hbL)
      have he0_ne_eL : e_0 ≠ e_L := by
        intro heq
        have hm : vMap (us[0]'h0) ∈ e_L := by rw [← heq]; simp [e_0]
        have hv0_C2 : vMap (us[0]'h0) ∈ C'₂ := Finset.mem_image.mpr ⟨us[0]'h0, Finset.mem_univ _, rfl⟩
        have hbL_not_C2 : bChain[bChain.length - 1]'hbL ∉ C'₂ :=
          (hb_side _ (List.getElem_mem hbL)).1
        rcases Finset.mem_insert.mp hm with hv_eq | hbw_eq
        · have hu_eq : us[0]'h0 = us[us.length - 1]'hL := hvMap_inj hv_eq
          have hidx_eq : 0 = us.length - 1 := (hus_nodup.getElem_inj_iff).mp hu_eq
          omega
        · exact hbL_not_C2 (Finset.mem_singleton.mp hbw_eq ▸ hv0_C2)
      have hRest_c2 : ∀ e ∈ E_bdryK \ {e_0, e_L}, (e ∩ V_int).card = 2 := by
        intro e he_rest
        have he_bk : e ∈ E_bdryK := (Finset.mem_sdiff.mp he_rest).1
        have he_not_0L : e ∉ ({e_0, e_L} : Finset (Finset (Fin K'.n))) := (Finset.mem_sdiff.mp he_rest).2
        have he_D : e ∈ E_D := ((hEbk_mem e).mp he_bk).1
        have he_not_Bu : ¬ (e ⊆ B_u) := ((hEbk_mem e).mp he_bk).2.1
        have hbdryF : K'.isBdryFace (insert (vMap u) e) := ((hEbk_mem e).mp he_bk).2.2
        obtain ⟨w, hw_e, hw_not_Bu⟩ := Finset.not_subset.mp he_not_Bu
        have hw_int : w ∈ V_int := Finset.mem_sdiff.mpr ⟨he_sub_VD e he_D hw_e, hw_not_Bu⟩
        rcases (hVint_iff w).mp hw_int with ⟨hw_not_C2, hw_side, _⟩
        have hw_ins_C2 : w ∈ insert (vMap u) e \ C'₂ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hw_e, hw_not_C2⟩
        rcases (hb_iff (insert (vMap u) e)).mp ⟨hbdryF, Finset.mem_insert_self (vMap u) e, w, hw_ins_C2, hw_side⟩ with
          ⟨_, h0_eq⟩ | ⟨_, hL_eq⟩ | ⟨r, hr, hr_eq⟩
        · exfalso
          have hvu_not_e0 : (vMap u) ∉ e_0 := hvu_not_e e_0 ((hEbk_mem e_0).mp he0_bk).1
          have herase := congrArg (fun g => g.erase (vMap u)) h0_eq
          rw [Finset.erase_insert (hvu_not_e e he_D),
            show ({vMap u, vMap (us[0]'h0), bChain[0]'hb0} : Finset (Fin K'.n)) = insert (vMap u) e_0 from rfl,
            Finset.erase_insert hvu_not_e0] at herase
          exact he_not_0L (by rw [herase]; simp)
        · exfalso
          have hvu_not_eL : (vMap u) ∉ e_L := hvu_not_e e_L ((hEbk_mem e_L).mp heL_bk).1
          have herase := congrArg (fun g => g.erase (vMap u)) hL_eq
          rw [Finset.erase_insert (hvu_not_e e he_D),
            show ({vMap u, vMap (us[us.length - 1]'hL), bChain[bChain.length - 1]'hbL} : Finset (Fin K'.n)) =
              insert (vMap u) e_L from rfl,
            Finset.erase_insert hvu_not_eL] at herase
          exact he_not_0L (by rw [herase]; simp)
        · have hbr_not_C2 : bChain[r]'(Nat.lt_of_succ_lt hr) ∉ C'₂ :=
            (hb_side _ (List.getElem_mem (Nat.lt_of_succ_lt hr))).1
          have hbr1_not_C2 : bChain[r + 1]'hr ∉ C'₂ :=
            (hb_side _ (List.getElem_mem hr)).1
          have hvu_not_pair : (vMap u) ∉ ({bChain[r]'(Nat.lt_of_succ_lt hr), bChain[r + 1]'hr} : Finset (Fin K'.n)) := by
            intro hm
            rcases Finset.mem_insert.mp hm with h1 | h2
            · exact hbr_not_C2 (h1 ▸ hvu_mem_C2)
            · exact hbr1_not_C2 (Finset.mem_singleton.mp h2 ▸ hvu_mem_C2)
          have he_pair : e = {bChain[r]'(Nat.lt_of_succ_lt hr), bChain[r + 1]'hr} := by
            have herase := congrArg (fun g => g.erase (vMap u)) hr_eq
            rwa [Finset.erase_insert (hvu_not_e e he_D), Finset.erase_insert hvu_not_pair] at herase
          have he_inter_eq : e ∩ V_int = e := by
            refine Finset.inter_eq_left.mpr ?_
            intro z hz
            refine Finset.mem_sdiff.mpr ⟨he_sub_VD e he_D hz, fun hzB => ?_⟩
            have hzC : z ∈ C'₂ := hBu_sub_C2 hzB
            rw [he_pair] at hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hbr_not_C2 hzC
            · exact hbr1_not_C2 (Finset.mem_singleton.mp hz' ▸ hzC)
          rw [he_inter_eq]
          exact (Finset.mem_filter.mp he_D).2.1
      have h0L_sub : ({e_0, e_L} : Finset (Finset (Fin K'.n))) ⊆ E_bdryK := by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨he0_bk, heL_bk⟩
      have h0L_card : ({e_0, e_L} : Finset (Finset (Fin K'.n))).card = 2 :=
        Finset.card_pair he0_ne_eL
      have hcard_sdiff_0L : (E_bdryK \ {e_0, e_L}).card + 2 = E_bdryK.card := by
        have hcs := Finset.card_sdiff_add_card_eq_card h0L_sub
        omega
      have hb23_id : bdry23.card + 2 = 2 * E_bdryK.card := by
        have hunion_0L : ({e_0, e_L} : Finset (Finset (Fin K'.n))) ∪ (E_bdryK \ {e_0, e_L}) = E_bdryK :=
          Finset.union_sdiff_of_subset h0L_sub
        have hsum_eq : (∑ e ∈ E_bdryK, (e ∩ V_int).card) =
            (∑ e ∈ ({e_0, e_L} : Finset (Finset (Fin K'.n))) ∪ (E_bdryK \ {e_0, e_L}), (e ∩ V_int).card) := by
          rw [hunion_0L]
        rw [hBdry23_sum, hsum_eq, Finset.sum_union disjoint_sdiff_self_right,
          Finset.sum_pair he0_ne_eL, he0_c1, heL_c1,
          Finset.sum_congr rfl hRest_c2, Finset.sum_const, smul_eq_mul]
        omega
      change (V_lid.card : ℤ) - (E_lid.card : ℤ) + (L_lid.length : ℤ) = 1
      change (V_D.card : ℤ) - (E_D.card : ℤ) + (D_b.length : ℤ) = 1 at hEuler_D
      change E_α.card = us.length - 1 at hEα_len
      omega
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.2.2.2.2.2.2.2.1,
    hLinksConn.1, hLinksConn.2, hBdryNe, hBdryConn, hEuler1⟩

