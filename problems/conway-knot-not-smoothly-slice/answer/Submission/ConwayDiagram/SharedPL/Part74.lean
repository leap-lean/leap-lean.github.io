import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part73

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem poly_sphere_manifold_links_and_jordan_split : ∀ (K : List (R3 × R3 × R3)),
      IsPoly2Sphere K →
      IsGenericHeightDir K eVertical →
      0 < sphereSaddleMult K eVertical →
      (∀ v ∈ surfVertFinset K,
        ∃ lk : List R3,
          3 ≤ lk.length ∧
          lk.Nodup ∧
          (∀ u ∈ lk, u ∈ surfVertFinset K ∧ u ≠ v) ∧
          surfMidTriCount K eVertical v =
            ((List.finRange lk.length).filter (fun i =>
              @decide ((lk[i.val]'i.isLt) 2 < v 2 ↔
                v 2 < (lk[(i.val + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) 2)
                (Classical.propDecidable _))).length) ∧
      (∃ (Q : R3) (W_γ : List R3) (S₁_open S₂_open : Set R3),
        SaddleSliceSpec K Q W_γ S₁_open S₂_open) ∧
      (∀ (U_side M_other D_cap : List (R3 × R3 × R3)) (V_bdry : List R3),
        IsConformingTriList (U_side ++ D_cap) →
        SegmentSimple V_bdry →
        surfCarrier K = surfCarrier U_side ∪ surfCarrier M_other →
        surfCarrier U_side ∩ surfCarrier M_other = plEdgeUnion V_bdry →
        surfCarrier U_side ∩ surfCarrier D_cap = plEdgeUnion V_bdry →
        (surfCarrier U_side \ plEdgeUnion V_bdry).Nonempty →
        IsPreconnected (surfCarrier U_side \ plEdgeUnion V_bdry) →
        (surfCarrier M_other \ plEdgeUnion V_bdry).Nonempty →
        IsPreconnected (surfCarrier M_other \ plEdgeUnion V_bdry) →
        Has2DCapParam V_bdry D_cap →
        IsPoly2Sphere (U_side ++ D_cap)) :=
by
  classical
  intro K hSphere hGen hPos
  have hConf : IsConformingTriList K := hSphere.1
  have hMan : PolySphereManifoldSpec K := poly_sphere_connected_and_vertex_links K hSphere
  obtain ⟨_, hNodupK, _, hVertsUniq, hEdgeTwo, hLink⟩ := hMan

  have hInnerEz : ∀ x : R3, inner ℝ eVertical x = x 2 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [eVertical, BraidClosure.mkR3]

  have hMemVertFinset : ∀ u : R3, u ∈ surfVertFinset K ↔ u ∈ K.flatMap surfTriVertList := by
    intro u
    dsimp only [surfVertFinset]
    exact @List.mem_toFinset R3 (Classical.decEq R3) (K.flatMap surfTriVertList) u

  have hVertZUniq : ∀ u ∈ surfVertFinset K, ∀ w ∈ surfVertFinset K, u 2 = w 2 → u = w := by
    intro u hu w hw heq
    apply hGen.2 u ((hMemVertFinset u).mp hu) w ((hMemVertFinset w).mp hw)
    rw [hInnerEz, hInnerEz]
    exact heq

  have hMemVertListIff : ∀ (t : R3 × R3 × R3) (x : R3),
      x ∈ surfTriVertList t ↔ x ∈ surfTriVerts t := by
    intro t x
    simp [surfTriVertList, surfTriVerts]

  
  
  
  have hConj1 : ∀ v ∈ surfVertFinset K,
      ∃ lk : List R3,
        3 ≤ lk.length ∧
        lk.Nodup ∧
        (∀ u ∈ lk, u ∈ surfVertFinset K ∧ u ≠ v) ∧
        surfMidTriCount K eVertical v =
          ((List.finRange lk.length).filter (fun i =>
            @decide ((lk[i.val]'i.isLt) 2 < v 2 ↔
              v 2 < (lk[(i.val + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) 2)
              (Classical.propDecidable _))).length := by
    intro v hv
    obtain ⟨lk, hLen3, hNodupLk, hMemLk, hTriIff⟩ := hLink v hv
    refine ⟨lk, hLen3, hNodupLk, hMemLk, ?_⟩
    have hL_pos : 0 < lk.length := by omega
    let pairSet : Fin lk.length → Set R3 := fun i =>
      {v, lk[i.val]'i.isLt, lk[(i.val + 1) % lk.length]'(Nat.mod_lt _ hL_pos)}

    have hModSuccEq : ∀ i j : Fin lk.length,
        (i.val + 1) % lk.length = (j.val + 1) % lk.length → i = j := by
      intro i j hmod
      have hi : i.val < lk.length := i.isLt
      have hj : j.val < lk.length := j.isLt
      apply Fin.ext
      by_cases hi1 : i.val + 1 < lk.length <;> by_cases hj1 : j.val + 1 < lk.length
      · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod
        omega
      · have hj_eq : j.val + 1 = lk.length := by omega
        rw [Nat.mod_eq_of_lt hi1, hj_eq, Nat.mod_self] at hmod
        omega
      · have hi_eq : i.val + 1 = lk.length := by omega
        rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hmod
        omega
      · omega

    have hNoSelfNext : ∀ i : Fin lk.length, (i.val + 1) % lk.length ≠ i.val := by
      intro i hmod
      have hi : i.val < lk.length := i.isLt
      by_cases hi1 : i.val + 1 < lk.length
      · rw [Nat.mod_eq_of_lt hi1] at hmod
        omega
      · have hi_eq : i.val + 1 = lk.length := by omega
        rw [hi_eq, Nat.mod_self] at hmod
        omega

    have hNoTwoCycle : ∀ i j : Fin lk.length,
        (j.val + 1) % lk.length = i.val → (i.val + 1) % lk.length = j.val → False := by
      intro i j hji hij
      have hi : i.val < lk.length := i.isLt
      have hj : j.val < lk.length := j.isLt
      by_cases hi1 : i.val + 1 < lk.length <;> by_cases hj1 : j.val + 1 < lk.length
      · rw [Nat.mod_eq_of_lt hj1] at hji
        rw [Nat.mod_eq_of_lt hi1] at hij
        omega
      · have hj_eq : j.val + 1 = lk.length := by omega
        rw [hj_eq, Nat.mod_self] at hji
        rw [Nat.mod_eq_of_lt hi1] at hij
        omega
      · have hi_eq : i.val + 1 = lk.length := by omega
        rw [Nat.mod_eq_of_lt hj1] at hji
        rw [hi_eq, Nat.mod_self] at hij
        omega
      · have hj_eq : j.val + 1 = lk.length := by omega
        rw [hj_eq, Nat.mod_self] at hji
        omega

    have hCycStep : ∀ i : Fin lk.length,
        (∃ t ∈ K, surfTriVerts t = pairSet i) →
        ∃ t' ∈ K, surfTriVerts t' = pairSet ⟨(i.val + 1) % lk.length, Nat.mod_lt _ hL_pos⟩ := by
      rintro i ⟨t, ht_K, ht_eq⟩
      let i_next : Fin lk.length := ⟨(i.val + 1) % lk.length, Nat.mod_lt _ hL_pos⟩
      let b : R3 := lk[i_next.val]'i_next.isLt
      have hb_ne_v : b ≠ v := (hMemLk b (List.getElem_mem _)).2
      have hv_in_t : v ∈ surfTriVerts t := by
        rw [ht_eq]; exact Set.mem_insert v _
      have hb_in_t : b ∈ surfTriVerts t := by
        rw [ht_eq]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
      obtain ⟨t', ⟨ht'_K, ht'_ne, hv_t', hb_t'⟩, _⟩ :=
        hEdgeTwo t ht_K v hv_in_t b hb_in_t hb_ne_v.symm
      obtain ⟨j, hj_eq⟩ := (hTriIff t' ht'_K).mp hv_t'
      have hb_in_pair : b ∈ pairSet j := by
        dsimp only [pairSet]
        rwa [← hj_eq]
      simp only [pairSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hb_in_pair
      rcases hb_in_pair with hbv | hbj | hbj1
      · exact absurd hbv hb_ne_v
      · have hj_val : i_next.val = j.val := (List.Nodup.getElem_inj_iff hNodupLk).mp hbj
        have hj_fin : j = i_next := Fin.ext hj_val.symm
        refine ⟨t', ht'_K, ?_⟩
        change surfTriVerts t' = pairSet i_next
        rw [← hj_fin]
        exact hj_eq
      · have hmod_eq : i_next.val = (j.val + 1) % lk.length :=
          (List.Nodup.getElem_inj_iff hNodupLk).mp hbj1
        have hij : i = j := hModSuccEq i j hmod_eq
        have hEqVerts : surfTriVerts t' = surfTriVerts t := by
          rw [hj_eq, ← hij]
          exact ht_eq.symm
        exact absurd (hVertsUniq t' ht'_K t ht_K hEqVerts) ht'_ne

    obtain ⟨t₀, ht₀_K, hv_t₀_list⟩ := List.mem_flatMap.mp ((hMemVertFinset v).mp hv)
    obtain ⟨i₀, hi₀_eq⟩ := (hTriIff t₀ ht₀_K).mp ((hMemVertListIff t₀ v).mp hv_t₀_list)

    have hStepIter : ∀ d : ℕ,
        ∃ t ∈ K, surfTriVerts t = pairSet ⟨(i₀.val + d) % lk.length, Nat.mod_lt _ hL_pos⟩ := by
      intro d
      induction d with
      | zero =>
        have h0 : (⟨(i₀.val + 0) % lk.length, Nat.mod_lt _ hL_pos⟩ : Fin lk.length) = i₀ := by
          apply Fin.ext
          dsimp only
          rw [Nat.add_zero, Nat.mod_eq_of_lt i₀.isLt]
        rw [h0]
        exact ⟨t₀, ht₀_K, hi₀_eq⟩
      | succ d ih =>
        obtain ⟨t', ht'_K, ht'_eq⟩ := hCycStep ⟨(i₀.val + d) % lk.length, Nat.mod_lt _ hL_pos⟩ ih
        have hfin : (⟨((i₀.val + d) % lk.length + 1) % lk.length, Nat.mod_lt _ hL_pos⟩ : Fin lk.length) =
            ⟨(i₀.val + (d + 1)) % lk.length, Nat.mod_lt _ hL_pos⟩ := by
          apply Fin.ext
          dsimp only
          rw [Nat.mod_add_mod, Nat.add_assoc]
        refine ⟨t', ht'_K, ?_⟩
        rw [← hfin]
        exact ht'_eq

    have hAllHit : ∀ i : Fin lk.length, ∃ t ∈ K, surfTriVerts t = pairSet i := by
      intro i
      let d : ℕ := i.val + lk.length - i₀.val
      obtain ⟨t, ht_K, ht_eq⟩ := hStepIter d
      have hfin : (⟨(i₀.val + d) % lk.length, Nat.mod_lt _ hL_pos⟩ : Fin lk.length) = i := by
        apply Fin.ext
        dsimp only [d]
        have hadd : i₀.val + (i.val + lk.length - i₀.val) = i.val + lk.length := by
          have := i₀.isLt; omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      refine ⟨t, ht_K, ?_⟩
      rw [← hfin]
      exact ht_eq

    have hPairInj : ∀ i j : Fin lk.length, pairSet i = pairSet j → i = j := by
      intro i j hEq
      let a_i : R3 := lk[i.val]'i.isLt
      let b_i : R3 := lk[(i.val + 1) % lk.length]'(Nat.mod_lt _ hL_pos)
      have hai_ne_v : a_i ≠ v := (hMemLk a_i (List.getElem_mem _)).2
      have hbi_ne_v : b_i ≠ v := (hMemLk b_i (List.getElem_mem _)).2
      have hbi_ne_ai : b_i ≠ a_i := by
        intro hba
        exact hNoSelfNext i ((List.Nodup.getElem_inj_iff hNodupLk).mp hba)
      have hai_mem : a_i ∈ pairSet j := by
        rw [← hEq]; exact Set.mem_insert_of_mem _ (Set.mem_insert a_i _)
      simp only [pairSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hai_mem
      rcases hai_mem with haiv | hai_aj | hai_bj
      · exact absurd haiv hai_ne_v
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hNodupLk).mp hai_aj)
      · exfalso
        have hbi_mem : b_i ∈ pairSet j := by
          rw [← hEq]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
        simp only [pairSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hbi_mem
        rcases hbi_mem with hbiv | hbi_aj | hbi_bj
        · exact hbi_ne_v hbiv
        · exact hNoTwoCycle i j
            ((List.Nodup.getElem_inj_iff hNodupLk).mp hai_bj).symm
            ((List.Nodup.getElem_inj_iff hNodupLk).mp hbi_aj)
        · exact hbi_ne_ai (hbi_bj.trans hai_bj.symm)

    let pTriProp : R3 × R3 × R3 → Prop := fun t =>
      v ∈ surfTriVertList t ∧
      (∃ u ∈ surfTriVertList t, inner ℝ eVertical u < inner ℝ eVertical v) ∧
      (∃ w ∈ surfTriVertList t, inner ℝ eVertical v < inner ℝ eVertical w)
    let pTriBool : R3 × R3 × R3 → Bool := fun t =>
      @decide (pTriProp t) (Classical.propDecidable _)
    let pIdxProp : Fin lk.length → Prop := fun i =>
      (lk[i.val]'i.isLt) 2 < v 2 ↔
        v 2 < (lk[(i.val + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) 2
    let pIdxBool : Fin lk.length → Bool := fun i =>
      @decide (pIdxProp i) (Classical.propDecidable _)

    have hSignEquiv : ∀ (i : Fin lk.length) (t : R3 × R3 × R3),
        surfTriVerts t = pairSet i → (pTriProp t ↔ pIdxProp i) := by
      intro i t ht_eq
      let a : R3 := lk[i.val]'i.isLt
      let b : R3 := lk[(i.val + 1) % lk.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      have ha_mem := hMemLk a (List.getElem_mem _)
      have hb_mem := hMemLk b (List.getElem_mem _)
      have ha_ne_z : a 2 ≠ v 2 := fun hz => ha_mem.2 (hVertZUniq a ha_mem.1 v hv hz)
      have hb_ne_z : b 2 ≠ v 2 := fun hz => hb_mem.2 (hVertZUniq b hb_mem.1 v hv hz)
      have hMemT : ∀ x : R3, x ∈ surfTriVertList t ↔ x = v ∨ x = a ∨ x = b := by
        intro x
        rw [hMemVertListIff, ht_eq]
        simp [pairSet, a, b]
      have hv_in : v ∈ surfTriVertList t := (hMemT v).mpr (Or.inl rfl)
      have ha_in : a ∈ surfTriVertList t := (hMemT a).mpr (Or.inr (Or.inl rfl))
      have hb_in : b ∈ surfTriVertList t := (hMemT b).mpr (Or.inr (Or.inr rfl))
      dsimp only [pTriProp, pIdxProp]
      change (v ∈ surfTriVertList t ∧
        (∃ u ∈ surfTriVertList t, inner ℝ eVertical u < inner ℝ eVertical v) ∧
        (∃ w ∈ surfTriVertList t, inner ℝ eVertical v < inner ℝ eVertical w)) ↔
        (a 2 < v 2 ↔ v 2 < b 2)
      rcases lt_or_gt_of_ne ha_ne_z with ha_lt | ha_gt <;>
        rcases lt_or_gt_of_ne hb_ne_z with hb_lt | hb_gt
      · constructor
        · rintro ⟨_, _, w, hw, hw_gt⟩
          rw [hInnerEz, hInnerEz] at hw_gt
          rcases (hMemT w).mp hw with rfl | rfl | rfl <;> linarith
        · intro hiff
          linarith [hiff.mp ha_lt]
      · constructor
        · intro _
          exact ⟨fun _ => hb_gt, fun _ => ha_lt⟩
        · intro _
          refine ⟨hv_in, ⟨a, ha_in, ?_⟩, ⟨b, hb_in, ?_⟩⟩
          · rw [hInnerEz, hInnerEz]; exact ha_lt
          · rw [hInnerEz, hInnerEz]; exact hb_gt
      · constructor
        · intro _
          exact ⟨fun h => absurd h (by linarith), fun h => absurd h (by linarith)⟩
        · intro _
          refine ⟨hv_in, ⟨b, hb_in, ?_⟩, ⟨a, ha_in, ?_⟩⟩
          · rw [hInnerEz, hInnerEz]; exact hb_lt
          · rw [hInnerEz, hInnerEz]; exact ha_gt
      · constructor
        · rintro ⟨_, ⟨u, hu, hu_lt⟩, _⟩
          rw [hInnerEz, hInnerEz] at hu_lt
          rcases (hMemT u).mp hu with rfl | rfl | rfl <;> linarith
        · intro hiff
          linarith [hiff.mpr hb_gt]

    have hK_eq_map : K = (List.finRange K.length).map (fun r => K[r.val]'r.isLt) := by
      apply List.ext_getElem
      · simp
      · intro n h1 h2; simp

    have hLHS_eq : surfMidTriCount K eVertical v =
        (((List.finRange K.length).filter (fun r => pTriBool (K[r.val]'r.isLt))).toFinset).card := by
      unfold surfMidTriCount
      change (K.filter pTriBool).length = _
      conv_lhs => rw [hK_eq_map]
      rw [List.filter_map, List.length_map]
      exact (List.toFinset_card_of_nodup ((List.nodup_finRange K.length).filter _)).symm

    have hRHS_eq : ((List.finRange lk.length).filter pIdxBool).length =
        (((List.finRange lk.length).filter pIdxBool).toFinset).card :=
      (List.toFinset_card_of_nodup ((List.nodup_finRange lk.length).filter _)).symm

    rw [hLHS_eq, hRHS_eq]
    symm
    have hHitIdx : ∀ i : Fin lk.length,
        ∃ r : Fin K.length, surfTriVerts (K[r.val]'r.isLt) = pairSet i := by
      intro i
      obtain ⟨t, ht_K, ht_eq⟩ := hAllHit i
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp ht_K
      exact ⟨⟨n, hn⟩, ht_eq⟩

    refine Finset.card_bij (fun i _ => Classical.choose (hHitIdx i)) ?_ ?_ ?_
    · intro i hi
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hi ⊢
      let r := Classical.choose (hHitIdx i)
      have hr_eq : surfTriVerts (K[r.val]'r.isLt) = pairSet i := Classical.choose_spec (hHitIdx i)
      have hPi : pIdxProp i := @of_decide_eq_true _ (Classical.propDecidable _) hi
      have hPt : pTriProp (K[r.val]'r.isLt) := (hSignEquiv i _ hr_eq).mpr hPi
      exact @decide_eq_true _ (Classical.propDecidable _) hPt
    · intro i₁ _ i₂ _ hEqR
      let r₁ := Classical.choose (hHitIdx i₁)
      let r₂ := Classical.choose (hHitIdx i₂)
      have hr₁_eq : surfTriVerts (K[r₁.val]'r₁.isLt) = pairSet i₁ := Classical.choose_spec (hHitIdx i₁)
      have hr₂_eq : surfTriVerts (K[r₂.val]'r₂.isLt) = pairSet i₂ := Classical.choose_spec (hHitIdx i₂)
      have hSameR : r₁ = r₂ := hEqR
      exact hPairInj i₁ i₂ (hr₁_eq.symm.trans (hSameR ▸ hr₂_eq))
    · intro r hr
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hr
      have hPt : pTriProp (K[r.val]'r.isLt) := @of_decide_eq_true _ (Classical.propDecidable _) hr
      have ht_K : K[r.val]'r.isLt ∈ K := List.getElem_mem r.isLt
      obtain ⟨i, hi_eq⟩ := (hTriIff (K[r.val]'r.isLt) ht_K).mp
        ((hMemVertListIff _ v).mp hPt.1)
      have hPi : pIdxProp i := (hSignEquiv i _ hi_eq).mp hPt
      have hi_mem : i ∈ ((List.finRange lk.length).filter pIdxBool).toFinset := by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and]
        exact @decide_eq_true _ (Classical.propDecidable _) hPi
      refine ⟨i, hi_mem, ?_⟩
      let r' := Classical.choose (hHitIdx i)
      have hr'_eq : surfTriVerts (K[r'.val]'r'.isLt) = pairSet i := Classical.choose_spec (hHitIdx i)
      have hTriEq : K[r'.val]'r'.isLt = K[r.val]'r.isLt :=
        hVertsUniq _ (List.getElem_mem r'.isLt) _ ht_K (hr'_eq.trans hi_eq.symm)
      exact Fin.ext ((List.Nodup.getElem_inj_iff hNodupK).mp hTriEq)

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hOpenCube1 : IsOpen (openCube3 1) := by
    have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const

  have hCompactCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq0 : |x 0| ^ 2 ≤ 1 := by nlinarith [hx 0, abs_nonneg (x 0)]
    have hsq1 : |x 1| ^ 2 ≤ 1 := by nlinarith [hx 1, abs_nonneg (x 1)]
    have hsq2 : |x 2| ^ 2 ≤ 1 := by nlinarith [hx 2, abs_nonneg (x 2)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]

  have hCompactBdry1 : IsCompact (plCubeBdry 1) :=
    hCompactCube1.diff hOpenCube1

  have hCompactUpper : IsCompact plCubeUpper :=
    hCompactBdry1.inter_right (isClosed_le continuous_const (hCont_coord 2))

  have hCompactLower : IsCompact plCubeLower :=
    hCompactBdry1.inter_right (isClosed_le (hCont_coord 2) continuous_const)

  have hEquator_iff : ∀ x : R3, x ∈ plCubeEquator ↔ x ∈ plCubeBdry 1 ∧ x 2 = 0 := by
    intro x
    constructor
    · rintro ⟨hmax, hx2⟩
      refine ⟨⟨?_, ?_⟩, hx2⟩
      · intro i
        fin_cases i
        · exact le_trans (le_max_left _ _) (le_of_eq hmax)
        · exact le_trans (le_max_right _ _) (le_of_eq hmax)
        · change |x 2| ≤ 1; rw [hx2]; norm_num
      · intro hopen
        have h0 : |x 0| < 1 := hopen 0
        have h1 : |x 1| < 1 := hopen 1
        have hlt : max (|x 0|) (|x 1|) < 1 := max_lt h0 h1
        linarith
    · rintro ⟨⟨hcl, hnotopen⟩, hx2⟩
      refine ⟨?_, hx2⟩
      have hle : max (|x 0|) (|x 1|) ≤ 1 := max_le (hcl 0) (hcl 1)
      rcases lt_or_eq_of_le hle with hlt | heq
      · exfalso
        apply hnotopen
        intro i
        fin_cases i
        · exact lt_of_le_of_lt (le_max_left _ _) hlt
        · exact lt_of_le_of_lt (le_max_right _ _) hlt
        · change |x 2| < 1; rw [hx2]; norm_num
      · exact heq

  let U_pos_cube : Set R3 := {x : R3 | x ∈ plCubeBdry 1 ∧ 0 < x 2}
  let U_neg_cube : Set R3 := {x : R3 | x ∈ plCubeBdry 1 ∧ x 2 < 0}

  let reflLin : R3 →ₗ[ℝ] R3 := {
    toFun := reflectZ
    map_add' := fun x y => by ext i; fin_cases i <;> simp [reflectZ] <;> ring
    map_smul' := fun c x => by ext i; fin_cases i <;> simp [reflectZ] <;> ring
  }
  have hRefl_inv : ∀ x : R3, reflectZ (reflectZ x) = x := by
    intro x; ext i; fin_cases i <;> simp [reflectZ]
  have hRefl_inj : Function.Injective reflectZ := Function.LeftInverse.injective hRefl_inv
  have hRefl_cont : Continuous reflectZ := reflLin.continuous_of_finiteDimensional
  have hRefl_coords : ∀ x : R3,
      (reflectZ x) 0 = x 0 ∧ (reflectZ x) 1 = x 1 ∧ (reflectZ x) 2 = -x 2 := by
    intro x
    exact ⟨by simp [reflectZ], by simp [reflectZ], by simp [reflectZ]⟩

  have hRefl_bdry : ∀ x : R3, reflectZ x ∈ plCubeBdry 1 ↔ x ∈ plCubeBdry 1 := by
    intro x
    have hcl : ∀ y : R3, y ∈ closedCube3 1 → reflectZ y ∈ closedCube3 1 := by
      intro y hy i
      fin_cases i
      · simpa [(hRefl_coords y).1] using hy 0
      · simpa [(hRefl_coords y).2.1] using hy 1
      · change |(reflectZ y) 2| ≤ 1; rw [(hRefl_coords y).2.2, abs_neg]; exact hy 2
    have hop : ∀ y : R3, y ∈ openCube3 1 → reflectZ y ∈ openCube3 1 := by
      intro y hy i
      fin_cases i
      · simpa [(hRefl_coords y).1] using hy 0
      · simpa [(hRefl_coords y).2.1] using hy 1
      · change |(reflectZ y) 2| < 1; rw [(hRefl_coords y).2.2, abs_neg]; exact hy 2
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, fun ho => h2 (hop x ho)⟩
      simpa [hRefl_inv x] using hcl (reflectZ x) h1
    · rintro ⟨h1, h2⟩
      refine ⟨hcl x h1, fun ho => h2 ?_⟩
      simpa [hRefl_inv x] using hop (reflectZ x) ho

  have hRefl_img_bdry : reflectZ '' plCubeBdry 1 = plCubeBdry 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hRefl_bdry x).mpr hx
    · intro hy; exact ⟨reflectZ y, (hRefl_bdry y).mpr hy, hRefl_inv y⟩

  have hRefl_img_eq : reflectZ '' plCubeEquator = plCubeEquator := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hEquator_iff] at hx ⊢
      exact ⟨(hRefl_bdry x).mpr hx.1, by rw [(hRefl_coords x).2.2, hx.2, neg_zero]⟩
    · intro hy
      rw [hEquator_iff] at hy
      refine ⟨reflectZ y, ?_, hRefl_inv y⟩
      rw [hEquator_iff]
      exact ⟨(hRefl_bdry y).mpr hy.1, by rw [(hRefl_coords y).2.2, hy.2, neg_zero]⟩

  have hRefl_lower_eq_upper : reflectZ '' plCubeLower = plCubeUpper := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxb, hxle⟩, rfl⟩
      exact ⟨(hRefl_bdry x).mpr hxb, by rw [(hRefl_coords x).2.2]; linarith⟩
    · rintro ⟨hyb, hyge⟩
      refine ⟨reflectZ y, ⟨(hRefl_bdry y).mpr hyb, ?_⟩, hRefl_inv y⟩
      rw [(hRefl_coords y).2.2]; linarith

  have hNe_Upos : U_pos_cube.Nonempty := by
    refine ⟨BraidClosure.mkR3 0 0 1, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro i; fin_cases i <;> simp [BraidClosure.mkR3]
    · intro ho; have h2 := ho 2; simp [BraidClosure.mkR3] at h2
    · simp [BraidClosure.mkR3]

  have hPre_Upos : IsPreconnected U_pos_cube := by
    let F_top : Set R3 := {x : R3 | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ x 2 = 1}
    let F_E : Set R3 := {x : R3 | x 0 = 1 ∧ |x 1| ≤ 1 ∧ 0 < x 2 ∧ x 2 ≤ 1}
    let F_W : Set R3 := {x : R3 | x 0 = -1 ∧ |x 1| ≤ 1 ∧ 0 < x 2 ∧ x 2 ≤ 1}
    let F_N : Set R3 := {x : R3 | |x 0| ≤ 1 ∧ x 1 = 1 ∧ 0 < x 2 ∧ x 2 ≤ 1}
    let F_S : Set R3 := {x : R3 | |x 0| ≤ 1 ∧ x 1 = -1 ∧ 0 < x 2 ∧ x 2 ≤ 1}
    have hAbsConv : ∀ {a b x y : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → |x| ≤ 1 → |y| ≤ 1 →
        |a * x + b * y| ≤ 1 := by
      intro a b x y ha hb hab hx hy
      calc |a * x + b * y|
          ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = 1 := by linarith
    have hPosConv : ∀ {a b x y : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → 0 < x → 0 < y →
        0 < a * x + b * y := by
      intro a b x y ha hb hab hx hy
      rcases lt_or_eq_of_le ha with ha_pos | rfl
      · have h1 : 0 < a * x := mul_pos ha_pos hx
        have h2 : 0 ≤ b * y := mul_nonneg hb (le_of_lt hy)
        linarith
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
    have hP_top : IsPreconnected F_top := by
      refine Convex.isPreconnected (fun x hx y hy a b ha hb hab => ?_)
      exact ⟨hAbsConv ha hb hab hx.1 hy.1, hAbsConv ha hb hab hx.2.1 hy.2.1,
        by change a * x 2 + b * y 2 = 1; rw [hx.2.2, hy.2.2]; linarith⟩
    have hP_E : IsPreconnected F_E := by
      refine Convex.isPreconnected (fun x hx y hy a b ha hb hab => ?_)
      exact ⟨by change a * x 0 + b * y 0 = 1; rw [hx.1, hy.1]; linarith,
        hAbsConv ha hb hab hx.2.1 hy.2.1,
        hPosConv ha hb hab hx.2.2.1 hy.2.2.1,
        by change a * x 2 + b * y 2 ≤ 1; nlinarith [hx.2.2.2, hy.2.2.2]⟩
    have hP_W : IsPreconnected F_W := by
      refine Convex.isPreconnected (fun x hx y hy a b ha hb hab => ?_)
      exact ⟨by change a * x 0 + b * y 0 = -1; rw [hx.1, hy.1]; linarith,
        hAbsConv ha hb hab hx.2.1 hy.2.1,
        hPosConv ha hb hab hx.2.2.1 hy.2.2.1,
        by change a * x 2 + b * y 2 ≤ 1; nlinarith [hx.2.2.2, hy.2.2.2]⟩
    have hP_N : IsPreconnected F_N := by
      refine Convex.isPreconnected (fun x hx y hy a b ha hb hab => ?_)
      exact ⟨hAbsConv ha hb hab hx.1 hy.1,
        by change a * x 1 + b * y 1 = 1; rw [hx.2.1, hy.2.1]; linarith,
        hPosConv ha hb hab hx.2.2.1 hy.2.2.1,
        by change a * x 2 + b * y 2 ≤ 1; nlinarith [hx.2.2.2, hy.2.2.2]⟩
    have hP_S : IsPreconnected F_S := by
      refine Convex.isPreconnected (fun x hx y hy a b ha hb hab => ?_)
      exact ⟨hAbsConv ha hb hab hx.1 hy.1,
        by change a * x 1 + b * y 1 = -1; rw [hx.2.1, hy.2.1]; linarith,
        hPosConv ha hb hab hx.2.2.1 hy.2.2.1,
        by change a * x 2 + b * y 2 ≤ 1; nlinarith [hx.2.2.2, hy.2.2.2]⟩
    have hU1 : IsPreconnected (F_top ∪ F_E) := by
      refine hP_top.union (BraidClosure.mkR3 1 0 1) ?_ ?_ hP_E
      · simp [F_top, BraidClosure.mkR3]
      · simp [F_E, BraidClosure.mkR3]
    have hU2 : IsPreconnected ((F_top ∪ F_E) ∪ F_W) := by
      refine hU1.union (BraidClosure.mkR3 (-1) 0 1) ?_ ?_ hP_W
      · left; simp [F_top, BraidClosure.mkR3]
      · simp [F_W, BraidClosure.mkR3]
    have hU3 : IsPreconnected (((F_top ∪ F_E) ∪ F_W) ∪ F_N) := by
      refine hU2.union (BraidClosure.mkR3 0 1 1) ?_ ?_ hP_N
      · left; left; simp [F_top, BraidClosure.mkR3]
      · simp [F_N, BraidClosure.mkR3]
    have hU4 : IsPreconnected ((((F_top ∪ F_E) ∪ F_W) ∪ F_N) ∪ F_S) := by
      refine hU3.union (BraidClosure.mkR3 0 (-1) 1) ?_ ?_ hP_S
      · left; left; left; simp [F_top, BraidClosure.mkR3]
      · simp [F_S, BraidClosure.mkR3]
    have hEqSet : U_pos_cube = ((((F_top ∪ F_E) ∪ F_W) ∪ F_N) ∪ F_S) := by
      ext x
      constructor
      · rintro ⟨⟨hcl, hno⟩, hx2_pos⟩
        have hx0 : |x 0| ≤ 1 := hcl 0
        have hx1 : |x 1| ≤ 1 := hcl 1
        have hx2_abs : |x 2| ≤ 1 := hcl 2
        have hx2_le : x 2 ≤ 1 := (abs_le.mp hx2_abs).2
        by_cases h0 : |x 0| = 1
        · rcases eq_or_eq_neg_of_abs_eq h0 with h0p | h0n
          · left; left; left; right; exact ⟨h0p, hx1, hx2_pos, hx2_le⟩
          · left; left; right; exact ⟨h0n, hx1, hx2_pos, hx2_le⟩
        · by_cases h1 : |x 1| = 1
          · rcases eq_or_eq_neg_of_abs_eq h1 with h1p | h1n
            · left; right; exact ⟨hx0, h1p, hx2_pos, hx2_le⟩
            · right; exact ⟨hx0, h1n, hx2_pos, hx2_le⟩
          · have h2 : x 2 = 1 := by
              by_contra h2ne
              apply hno
              intro i
              fin_cases i
              · exact lt_of_le_of_ne hx0 h0
              · exact lt_of_le_of_ne hx1 h1
              · change |x 2| < 1
                rw [abs_of_pos hx2_pos]
                exact lt_of_le_of_ne hx2_le h2ne
            left; left; left; left; exact ⟨hx0, hx1, h2⟩
      · intro hx
        have hProps : |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ 0 < x 2 ∧ x 2 ≤ 1 ∧
            (|x 0| = 1 ∨ |x 1| = 1 ∨ |x 2| = 1) := by
          rcases hx with (((hT | hE) | hW) | hN) | hS
          · exact ⟨hT.1, hT.2.1, by linarith [hT.2.2], by linarith [hT.2.2],
              Or.inr (Or.inr (by rw [hT.2.2]; norm_num))⟩
          · exact ⟨by rw [hE.1]; norm_num, hE.2.1, hE.2.2.1, hE.2.2.2,
              Or.inl (by rw [hE.1]; norm_num)⟩
          · exact ⟨by rw [hW.1]; norm_num, hW.2.1, hW.2.2.1, hW.2.2.2,
              Or.inl (by rw [hW.1]; norm_num)⟩
          · exact ⟨hN.1, by rw [hN.2.1]; norm_num, hN.2.2.1, hN.2.2.2,
              Or.inr (Or.inl (by rw [hN.2.1]; norm_num))⟩
          · exact ⟨hS.1, by rw [hS.2.1]; norm_num, hS.2.2.1, hS.2.2.2,
              Or.inr (Or.inl (by rw [hS.2.1]; norm_num))⟩
        refine ⟨⟨?_, ?_⟩, hProps.2.2.1⟩
        · intro i
          fin_cases i
          · exact hProps.1
          · exact hProps.2.1
          · change |x 2| ≤ 1
            rw [abs_of_pos hProps.2.2.1]
            exact hProps.2.2.2.1
        · intro ho
          rcases hProps.2.2.2.2 with h0 | h1 | h2
          · exact (ne_of_lt (ho 0)) h0
          · exact (ne_of_lt (ho 1)) h1
          · exact (ne_of_lt (ho 2)) h2
    rw [hEqSet]
    exact hU4

  have hUneg_eq_img : U_neg_cube = reflectZ '' U_pos_cube := by
    ext y
    constructor
    · rintro ⟨hyb, hylt⟩
      refine ⟨reflectZ y, ⟨(hRefl_bdry y).mpr hyb, ?_⟩, hRefl_inv y⟩
      rw [(hRefl_coords y).2.2]; linarith
    · rintro ⟨x, ⟨hxb, hxgt⟩, rfl⟩
      exact ⟨(hRefl_bdry x).mpr hxb, by rw [(hRefl_coords x).2.2]; linarith⟩

  have hNe_Uneg : U_neg_cube.Nonempty := by
    rw [hUneg_eq_img]; exact hNe_Upos.image reflectZ

  have hPre_Uneg : IsPreconnected U_neg_cube := by
    rw [hUneg_eq_img]; exact hPre_Upos.image reflectZ hRefl_cont.continuousOn

  have hEquatorSplitProps : ∀ (V : List R3) (domTris_eq : List (R3 × R3 × R3)) (f_eq : R3 → R3),
      IsEquatorAlignedSphere K V domTris_eq f_eq →
      Disjoint (f_eq '' U_pos_cube) (f_eq '' U_neg_cube) ∧
      Disjoint (f_eq '' U_pos_cube) (plEdgeUnion V) ∧
      Disjoint (f_eq '' U_neg_cube) (plEdgeUnion V) ∧
      surfCarrier K \ plEdgeUnion V = (f_eq '' U_pos_cube) ∪ (f_eq '' U_neg_cube) ∧
      f_eq '' plCubeUpper = (f_eq '' U_pos_cube) ∪ plEdgeUnion V ∧
      f_eq '' plCubeLower = (f_eq '' U_neg_cube) ∪ plEdgeUnion V ∧
      IsClosed (f_eq '' plCubeUpper) ∧
      IsClosed (f_eq '' plCubeLower) := by
    intro V domTris_eq f_eq ⟨_, _, hContF, hInjF, _, hImgBdry, hImgEq⟩
    have hUpperEq : plCubeUpper = U_pos_cube ∪ plCubeEquator := by
      ext x
      constructor
      · rintro ⟨hxb, hxge⟩
        rcases lt_or_eq_of_le hxge with hgt | heq
        · exact Or.inl ⟨hxb, hgt⟩
        · exact Or.inr ((hEquator_iff x).mpr ⟨hxb, heq.symm⟩)
      · rintro (⟨hxb, hgt⟩ | heq)
        · exact ⟨hxb, le_of_lt hgt⟩
        · obtain ⟨hxb, hx0⟩ := (hEquator_iff x).mp heq
          exact ⟨hxb, le_of_eq hx0.symm⟩
    have hLowerEq : plCubeLower = U_neg_cube ∪ plCubeEquator := by
      ext x
      constructor
      · rintro ⟨hxb, hxle⟩
        rcases lt_or_eq_of_le hxle with hlt | heq
        · exact Or.inl ⟨hxb, hlt⟩
        · exact Or.inr ((hEquator_iff x).mpr ⟨hxb, heq⟩)
      · rintro (⟨hxb, hlt⟩ | heq)
        · exact ⟨hxb, le_of_lt hlt⟩
        · obtain ⟨hxb, hx0⟩ := (hEquator_iff x).mp heq
          exact ⟨hxb, le_of_eq hx0⟩
    have hDisjPN : Disjoint (f_eq '' U_pos_cube) (f_eq '' U_neg_cube) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
      have hx_eq : x₁ = x₂ := hInjF hx₁.1 hx₂.1 hEq.symm
      have h1 : 0 < x₁ 2 := hx₁.2
      have h2 : x₂ 2 < 0 := hx₂.2
      rw [hx_eq] at h1; linarith
    have hDisjPE : Disjoint (f_eq '' U_pos_cube) (plEdgeUnion V) := by
      rw [← hImgEq, Set.disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
      obtain ⟨hx₂b, hx₂0⟩ := (hEquator_iff x₂).mp hx₂
      have hx_eq : x₁ = x₂ := hInjF hx₁.1 hx₂b hEq.symm
      have h1 : 0 < x₁ 2 := hx₁.2
      rw [hx_eq, hx₂0] at h1; linarith
    have hDisjNE : Disjoint (f_eq '' U_neg_cube) (plEdgeUnion V) := by
      rw [← hImgEq, Set.disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
      obtain ⟨hx₂b, hx₂0⟩ := (hEquator_iff x₂).mp hx₂
      have hx_eq : x₁ = x₂ := hInjF hx₁.1 hx₂b hEq.symm
      have h1 : x₁ 2 < 0 := hx₁.2
      rw [hx_eq, hx₂0] at h1; linarith
    have hDiffEq : surfCarrier K \ plEdgeUnion V = (f_eq '' U_pos_cube) ∪ (f_eq '' U_neg_cube) := by
      ext y
      constructor
      · rintro ⟨hyK, hyNotV⟩
        rw [← hImgBdry] at hyK
        rcases hyK with ⟨x, hxb, rfl⟩
        rcases lt_trichotomy (x 2) 0 with hlt | heq | hgt
        · exact Or.inr (Set.mem_image_of_mem _ ⟨hxb, hlt⟩)
        · exfalso
          apply hyNotV
          rw [← hImgEq]
          exact Set.mem_image_of_mem _ ((hEquator_iff x).mpr ⟨hxb, heq⟩)
        · exact Or.inl (Set.mem_image_of_mem _ ⟨hxb, hgt⟩)
      · rintro (hyP | hyN)
        · refine ⟨?_, Set.disjoint_left.mp hDisjPE hyP⟩
          rw [← hImgBdry]
          exact Set.image_mono (fun _ hx => hx.1) hyP
        · refine ⟨?_, Set.disjoint_left.mp hDisjNE hyN⟩
          rw [← hImgBdry]
          exact Set.image_mono (fun _ hx => hx.1) hyN
    have hClUpper : IsClosed (f_eq '' plCubeUpper) :=
      (hCompactUpper.image_of_continuousOn (hContF.mono (fun _ hx => hx.1))).isClosed
    have hClLower : IsClosed (f_eq '' plCubeLower) :=
      (hCompactLower.image_of_continuousOn (hContF.mono (fun _ hx => hx.1))).isClosed
    refine ⟨hDisjPN, hDisjPE, hDisjNE, hDiffEq, ?_, ?_, hClUpper, hClLower⟩
    · rw [hUpperEq, Set.image_union, hImgEq]
    · rw [hLowerEq, Set.image_union, hImgEq]

  
  
  
  have hConj2 : ∃ (Q : R3) (W_γ : List R3) (S₁_open S₂_open : Set R3),
      SaddleSliceSpec K Q W_γ S₁_open S₂_open := by
    obtain ⟨Q, W_γ, hCurve⟩ :=
      saddle_level_cycle_decomposition_and_innermost K hConf
        (poly_sphere_connected_and_vertex_links K hSphere) hGen hPos
        w_ray_engine_and_triangle (meisters_rotated_head_chord_split w_ray_engine_and_triangle)
    rcases hCurve with ⟨hQ_sad, hQ_min, hm3, hSimpleP, hAreaPos, hInnermost,
      hQ_cases, hW_verts, hW_edges, hNonSlice_inter⟩

    let projXYLin : R3 →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := projXY
      map_add' := fun x y => by ext <;> simp [projXY]
      map_smul' := fun c x => by ext <;> simp [projXY]
    }
    have hProjSeg : ∀ a b : R3, projXY '' segment ℝ a b = segment ℝ (projXY a) (projXY b) := by
      intro a b
      rw [← convexHull_pair, ← convexHull_pair]
      simpa [projXYLin, Set.image_pair] using
        LinearMap.image_convexHull projXYLin ({a, b} : Set R3)

    have hSegZ : ∀ a b : R3, a 2 = Q 2 → b 2 = Q 2 → ∀ y ∈ segment ℝ a b, y 2 = Q 2 := by
      intro a b ha hb y hy
      rw [segment_eq_image₂] at hy
      rcases hy with ⟨⟨u, w⟩, ⟨_, _, huw⟩, rfl⟩
      dsimp only at huw ⊢
      change u * a 2 + w * b 2 = Q 2
      rw [ha, hb, ← add_mul, huw, one_mul]

    have hEdgeUnionZ : ∀ y ∈ plEdgeUnion W_γ, y 2 = Q 2 := by
      intro y hy
      simp only [plEdgeUnion, Set.mem_iUnion] at hy
      rcases hy with ⟨k, hyk⟩
      let next := (k.val + 1) % W_γ.length
      have hn : next < W_γ.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      exact hSegZ _ _ (hW_verts k).1 (hW_verts ⟨next, hn⟩).1 y hyk

    have hSimpW : SegmentSimple W_γ := by
      let P := W_γ.map projXY
      have hLenP : P.length = W_γ.length := List.length_map _
      rcases hSimpleP with ⟨_, hNeP, hAdjP, hDisjP⟩
      refine ⟨hm3, ?_, ?_, ?_⟩
      · intro i hEq
        let iP : Fin P.length := ⟨i.val, hLenP.symm ▸ i.isLt⟩
        apply hNeP iP
        simp only [P, iP, List.getElem_map, hLenP]
        exact congrArg projXY hEq
      · intro i y ⟨hy1, hy2⟩
        let iP : Fin P.length := ⟨i.val, hLenP.symm ▸ i.isLt⟩
        have hy_z : y 2 = Q 2 :=
          hSegZ _ _ (hW_verts i).1
            (hW_verts ⟨(i.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩).1 y hy1
        have hp1 : projXY y ∈ segment ℝ (P[iP.val]'iP.isLt)
            (P[(iP.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iP.isLt))) := by
          simp only [P, iP, List.getElem_map, hLenP, ← hProjSeg]
          exact Set.mem_image_of_mem projXY hy1
        have hp2 : projXY y ∈ segment ℝ
            (P[(iP.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iP.isLt)))
            (P[(iP.val + 2) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iP.isLt))) := by
          simp only [P, iP, List.getElem_map, hLenP, ← hProjSeg]
          exact Set.mem_image_of_mem projXY hy2
        have hpEq : projXY y =
            projXY (W_γ[(i.val + 1) % W_γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
          have h := Set.mem_singleton_iff.mp (hAdjP iP ⟨hp1, hp2⟩)
          simpa [P, iP, hLenP] using h
        rw [Set.mem_singleton_iff]
        ext idx
        fin_cases idx
        · change y 0 = _; exact congrArg Prod.fst hpEq
        · change y 1 = _; exact congrArg Prod.snd hpEq
        · change y 2 = (W_γ[(i.val + 1) % W_γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) 2
          exact hy_z.trans ((hW_verts ⟨(i.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩).1).symm
      · intro i j hij hij1 hji1
        rw [Set.disjoint_left]
        intro y hyi hyj
        let iP : Fin P.length := ⟨i.val, hLenP.symm ▸ i.isLt⟩
        let jP : Fin P.length := ⟨j.val, hLenP.symm ▸ j.isLt⟩
        have hDisj := hDisjP iP jP hij (by simpa [iP, jP, hLenP] using hij1)
          (by simpa [iP, jP, hLenP] using hji1)
        have hp_i : projXY y ∈ segment ℝ (P[iP.val]'iP.isLt)
            (P[(iP.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iP.isLt))) := by
          simp only [P, iP, List.getElem_map, hLenP, ← hProjSeg]
          exact Set.mem_image_of_mem projXY hyi
        have hp_j : projXY y ∈ segment ℝ (P[jP.val]'jP.isLt)
            (P[(jP.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jP.isLt))) := by
          simp only [P, jP, List.getElem_map, hLenP, ← hProjSeg]
          exact Set.mem_image_of_mem projXY hyj
        exact Set.disjoint_left.mp hDisj hp_i hp_j

    have hSubW : plEdgeUnion W_γ ⊆ surfCarrier K := by
      intro y hy
      simp only [plEdgeUnion, Set.mem_iUnion] at hy
      rcases hy with ⟨k, hyk⟩
      obtain ⟨t, ht_K, _, ht_slice, _, _⟩ := hW_edges k
      have hy_hull : y ∈ surfTriHull t := by
        have hy_in : y ∈ surfTriHull t ∩ {z : R3 | z 2 = Q 2} := by
          rw [ht_slice]; exact hyk
        exact hy_in.1
      exact Set.mem_biUnion ht_K hy_hull

    have h0_lt : 0 < W_γ.length := by omega
    let k₀ : Fin W_γ.length := ⟨0, h0_lt⟩
    have hNeCompW : (surfCarrier K \ plEdgeUnion W_γ).Nonempty := by
      obtain ⟨t₀, ht₀_K, _, _, _, ⟨w₀, hw₀_list, hw₀_gt⟩⟩ := hW_edges k₀
      have hw₀_car : w₀ ∈ surfCarrier K :=
        Set.mem_biUnion ht₀_K (subset_convexHull ℝ _ ((hMemVertListIff t₀ w₀).mp hw₀_list))
      refine ⟨w₀, hw₀_car, ?_⟩
      intro hw₀_edge
      linarith [hEdgeUnionZ w₀ hw₀_edge]

    obtain ⟨domTris_eq, f_eq, hEqW⟩ :=
      sphere_loop_pullback_and_equator_split K W_γ hSphere hSimpW hSubW hNeCompW
    obtain ⟨hDisjPN, hDisjPE, hDisjNE, hDiffW, hUpW, hLoW, hClUpW, hClLoW⟩ :=
      hEquatorSplitProps W_γ domTris_eq f_eq hEqW

    let C_A : Set R3 := f_eq '' U_pos_cube
    let C_B : Set R3 := f_eq '' U_neg_cube
    have hNe_CA : C_A.Nonempty := hNe_Upos.image f_eq
    have hNe_CB : C_B.Nonempty := hNe_Uneg.image f_eq
    have hPre_CA : IsPreconnected C_A :=
      hPre_Upos.image f_eq (hEqW.2.2.1.mono (fun _ hx => hx.1))
    have hPre_CB : IsPreconnected C_B :=
      hPre_Uneg.image f_eq (hEqW.2.2.1.mono (fun _ hx => hx.1))
    have hCl_CA_W : IsClosed (C_A ∪ plEdgeUnion W_γ) := by rwa [← hUpW]
    have hCl_CB_W : IsClosed (C_B ∪ plEdgeUnion W_γ) := by rwa [← hLoW]

    let τ_of : Fin W_γ.length → R3 × R3 × R3 := fun k => Classical.choose (hW_edges k)
    have hτ_spec : ∀ k : Fin W_γ.length,
        let next := (k.val + 1) % W_γ.length
        have hn : next < W_γ.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
        τ_of k ∈ K ∧
        (∀ t' ∈ K, segment ℝ (W_γ[k.val]'k.isLt) (W_γ[next]'hn) ⊆ surfTriHull t' → t' = τ_of k) ∧
        surfTriHull (τ_of k) ∩ {y : R3 | y 2 = Q 2} = segment ℝ (W_γ[k.val]'k.isLt) (W_γ[next]'hn) ∧
        (∃ u ∈ surfTriVertList (τ_of k), u 2 < Q 2) ∧
        (∃ w ∈ surfTriVertList (τ_of k), Q 2 < w 2) :=
      fun k => Classical.choose_spec (hW_edges k)

    let τ_pos : Fin W_γ.length → Set R3 := fun k => surfTriHull (τ_of k) ∩ {y : R3 | Q 2 < y 2}
    let τ_neg : Fin W_γ.length → Set R3 := fun k => surfTriHull (τ_of k) ∩ {y : R3 | y 2 < Q 2}

    have hPre_τpos : ∀ k : Fin W_γ.length, IsPreconnected (τ_pos k) := by
      intro k
      refine ((convex_convexHull ℝ (surfTriVerts (τ_of k))).inter ?_).isPreconnected
      intro x hx y hy a b ha hb hab
      have hx' : Q 2 < x 2 := hx
      have hy' : Q 2 < y 2 := hy
      change Q 2 < a * x 2 + b * y 2
      rcases lt_or_eq_of_le ha with ha_pos | rfl
      · have h1 : a * Q 2 < a * x 2 := mul_lt_mul_of_pos_left hx' ha_pos
        have h2 : b * Q 2 ≤ b * y 2 := mul_le_mul_of_nonneg_left (le_of_lt hy') hb
        have h3 : (a + b) * Q 2 = Q 2 := by rw [hab, one_mul]
        linarith
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith

    have hPre_τneg : ∀ k : Fin W_γ.length, IsPreconnected (τ_neg k) := by
      intro k
      refine ((convex_convexHull ℝ (surfTriVerts (τ_of k))).inter ?_).isPreconnected
      intro x hx y hy a b ha hb hab
      have hx' : x 2 < Q 2 := hx
      have hy' : y 2 < Q 2 := hy
      change a * x 2 + b * y 2 < Q 2
      rcases lt_or_eq_of_le ha with ha_pos | rfl
      · have h1 : a * x 2 < a * Q 2 := mul_lt_mul_of_pos_left hx' ha_pos
        have h2 : b * y 2 ≤ b * Q 2 := mul_le_mul_of_nonneg_left (le_of_lt hy') hb
        have h3 : (a + b) * Q 2 = Q 2 := by rw [hab, one_mul]
        linarith
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith

    have hPosPrefix : ∀ (r : ℕ) (hr : r < W_γ.length),
        IsPreconnected (⋃ (j : Fin W_γ.length) (_ : j.val ≤ r), τ_pos j) := by
      intro r
      induction r with
      | zero =>
        intro hr
        have hEq : (⋃ (j : Fin W_γ.length) (_ : j.val ≤ 0), τ_pos j) = τ_pos ⟨0, hr⟩ := by
          ext y; simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨j, hj0, hy⟩
            have hj_eq : j = ⟨0, hr⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj0)
            rwa [← hj_eq]
          · intro hy; exact ⟨⟨0, hr⟩, le_rfl, hy⟩
        rw [hEq]; exact hPre_τpos ⟨0, hr⟩
      | succ r ih =>
        intro hr1
        have hr : r < W_γ.length := Nat.lt_of_succ_lt hr1
        let kr : Fin W_γ.length := ⟨r, hr⟩
        let kr1 : Fin W_γ.length := ⟨r + 1, hr1⟩
        have hEqU : (⋃ (j : Fin W_γ.length) (_ : j.val ≤ r + 1), τ_pos j) =
            (⋃ (j : Fin W_γ.length) (_ : j.val ≤ r), τ_pos j) ∪ τ_pos kr1 := by
          ext y; simp only [Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨j, hj, hy⟩
            rcases Nat.of_le_succ hj with hjle | hjeq
            · exact Or.inl ⟨j, hjle, hy⟩
            · have hj_fin : j = kr1 := Fin.ext hjeq
              exact Or.inr (hj_fin ▸ hy)
          · rintro (⟨j, hjle, hy⟩ | hy1)
            · exact ⟨j, Nat.le_succ_of_le hjle, hy⟩
            · exact ⟨kr1, le_rfl, hy1⟩
        have hWk1_ne_Q : W_γ[kr1.val]'kr1.isLt ≠ Q := by
          rcases hQ_cases with ⟨_, hPosNe⟩ | hAllNe
          · exact hPosNe kr1 (Nat.zero_lt_succ r)
          · exact hAllNe kr1
        obtain ⟨u_lo, _, u_hi, _, _, huhi_gt, _, huhi_iff⟩ := (hW_verts kr1).2 hWk1_ne_Q
        have hMod_r : (kr.val + 1) % W_γ.length = kr1.val := Nat.mod_eq_of_lt hr1
        have hWk1_in_r : W_γ[kr1.val]'kr1.isLt ∈ surfTriHull (τ_of kr) := by
          have hslice := (hτ_spec kr).2.2.1
          have hmem : W_γ[kr1.val]'kr1.isLt ∈
              segment ℝ (W_γ[kr.val]'kr.isLt)
                (W_γ[(kr.val + 1) % W_γ.length]'(Nat.mod_lt _ h0_lt)) := by
            have hget : W_γ[(kr.val + 1) % W_γ.length]'(Nat.mod_lt _ h0_lt) =
                W_γ[kr1.val]'kr1.isLt := by simp [hMod_r]
            rw [hget]; exact right_mem_segment ℝ _ _
          rw [← hslice] at hmem; exact hmem.1
        have hWk1_in_r1 : W_γ[kr1.val]'kr1.isLt ∈ surfTriHull (τ_of kr1) := by
          have hslice := (hτ_spec kr1).2.2.1
          have hmem : W_γ[kr1.val]'kr1.isLt ∈
              segment ℝ (W_γ[kr1.val]'kr1.isLt)
                (W_γ[(kr1.val + 1) % W_γ.length]'(Nat.mod_lt _ h0_lt)) :=
            left_mem_segment ℝ _ _
          rw [← hslice] at hmem; exact hmem.1
        have huhi_r : u_hi ∈ τ_pos kr :=
          ⟨subset_convexHull ℝ _ ((huhi_iff (τ_of kr) (hτ_spec kr).1).mp hWk1_in_r).2, huhi_gt⟩
        have huhi_r1 : u_hi ∈ τ_pos kr1 :=
          ⟨subset_convexHull ℝ _ ((huhi_iff (τ_of kr1) (hτ_spec kr1).1).mp hWk1_in_r1).2, huhi_gt⟩
        rw [hEqU]
        refine (ih hr).union u_hi ?_ huhi_r1 (hPre_τpos kr1)
        simp only [Set.mem_iUnion]
        exact ⟨kr, le_rfl, huhi_r⟩

    have hNegPrefix : ∀ (r : ℕ) (hr : r < W_γ.length),
        IsPreconnected (⋃ (j : Fin W_γ.length) (_ : j.val ≤ r), τ_neg j) := by
      intro r
      induction r with
      | zero =>
        intro hr
        have hEq : (⋃ (j : Fin W_γ.length) (_ : j.val ≤ 0), τ_neg j) = τ_neg ⟨0, hr⟩ := by
          ext y; simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨j, hj0, hy⟩
            have hj_eq : j = ⟨0, hr⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj0)
            rwa [← hj_eq]
          · intro hy; exact ⟨⟨0, hr⟩, le_rfl, hy⟩
        rw [hEq]; exact hPre_τneg ⟨0, hr⟩
      | succ r ih =>
        intro hr1
        have hr : r < W_γ.length := Nat.lt_of_succ_lt hr1
        let kr : Fin W_γ.length := ⟨r, hr⟩
        let kr1 : Fin W_γ.length := ⟨r + 1, hr1⟩
        have hEqU : (⋃ (j : Fin W_γ.length) (_ : j.val ≤ r + 1), τ_neg j) =
            (⋃ (j : Fin W_γ.length) (_ : j.val ≤ r), τ_neg j) ∪ τ_neg kr1 := by
          ext y; simp only [Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨j, hj, hy⟩
            rcases Nat.of_le_succ hj with hjle | hjeq
            · exact Or.inl ⟨j, hjle, hy⟩
            · have hj_fin : j = kr1 := Fin.ext hjeq
              exact Or.inr (hj_fin ▸ hy)
          · rintro (⟨j, hjle, hy⟩ | hy1)
            · exact ⟨j, Nat.le_succ_of_le hjle, hy⟩
            · exact ⟨kr1, le_rfl, hy1⟩
        have hWk1_ne_Q : W_γ[kr1.val]'kr1.isLt ≠ Q := by
          rcases hQ_cases with ⟨_, hPosNe⟩ | hAllNe
          · exact hPosNe kr1 (Nat.zero_lt_succ r)
          · exact hAllNe kr1
        obtain ⟨u_lo, _, u_hi, _, hulo_lt, _, _, hulo_iff⟩ := (hW_verts kr1).2 hWk1_ne_Q
        have hMod_r : (kr.val + 1) % W_γ.length = kr1.val := Nat.mod_eq_of_lt hr1
        have hWk1_in_r : W_γ[kr1.val]'kr1.isLt ∈ surfTriHull (τ_of kr) := by
          have hslice := (hτ_spec kr).2.2.1
          have hmem : W_γ[kr1.val]'kr1.isLt ∈
              segment ℝ (W_γ[kr.val]'kr.isLt)
                (W_γ[(kr.val + 1) % W_γ.length]'(Nat.mod_lt _ h0_lt)) := by
            have hget : W_γ[(kr.val + 1) % W_γ.length]'(Nat.mod_lt _ h0_lt) =
                W_γ[kr1.val]'kr1.isLt := by simp [hMod_r]
            rw [hget]; exact right_mem_segment ℝ _ _
          rw [← hslice] at hmem; exact hmem.1
        have hWk1_in_r1 : W_γ[kr1.val]'kr1.isLt ∈ surfTriHull (τ_of kr1) := by
          have hslice := (hτ_spec kr1).2.2.1
          have hmem : W_γ[kr1.val]'kr1.isLt ∈
              segment ℝ (W_γ[kr1.val]'kr1.isLt)
                (W_γ[(kr1.val + 1) % W_γ.length]'(Nat.mod_lt _ h0_lt)) :=
            left_mem_segment ℝ _ _
          rw [← hslice] at hmem; exact hmem.1
        have hulo_r : u_lo ∈ τ_neg kr :=
          ⟨subset_convexHull ℝ _ ((hulo_iff (τ_of kr) (hτ_spec kr).1).mp hWk1_in_r).1, hulo_lt⟩
        have hulo_r1 : u_lo ∈ τ_neg kr1 :=
          ⟨subset_convexHull ℝ _ ((hulo_iff (τ_of kr1) (hτ_spec kr1).1).mp hWk1_in_r1).1, hulo_lt⟩
        rw [hEqU]
        refine (ih hr).union u_lo ?_ hulo_r1 (hPre_τneg kr1)
        simp only [Set.mem_iUnion]
        exact ⟨kr, le_rfl, hulo_r⟩

    let Sig_pos : Set R3 := ⋃ k : Fin W_γ.length, τ_pos k
    let Sig_neg : Set R3 := ⋃ k : Fin W_γ.length, τ_neg k
    have hPre_Sig_pos : IsPreconnected Sig_pos := by
      have hEq : Sig_pos = ⋃ (j : Fin W_γ.length) (_ : j.val ≤ W_γ.length - 1), τ_pos j := by
        ext y; simp only [Sig_pos, Set.mem_iUnion]
        exact ⟨fun ⟨j, hy⟩ => ⟨j, Nat.le_sub_one_of_lt j.isLt, hy⟩, fun ⟨j, _, hy⟩ => ⟨j, hy⟩⟩
      rw [hEq]; exact hPosPrefix (W_γ.length - 1) (by omega)
    have hPre_Sig_neg : IsPreconnected Sig_neg := by
      have hEq : Sig_neg = ⋃ (j : Fin W_γ.length) (_ : j.val ≤ W_γ.length - 1), τ_neg j := by
        ext y; simp only [Sig_neg, Set.mem_iUnion]
        exact ⟨fun ⟨j, hy⟩ => ⟨j, Nat.le_sub_one_of_lt j.isLt, hy⟩, fun ⟨j, _, hy⟩ => ⟨j, hy⟩⟩
      rw [hEq]; exact hNegPrefix (W_γ.length - 1) (by omega)

    have hSig_pos_sub : Sig_pos ⊆ C_A ∪ C_B := by
      rw [← hDiffW]
      rintro y hy
      simp only [Sig_pos, Set.mem_iUnion] at hy
      rcases hy with ⟨k, hy_hull, hy_gt⟩
      have hy' : Q 2 < y 2 := hy_gt
      exact ⟨Set.mem_biUnion (hτ_spec k).1 hy_hull, fun hE => by linarith [hEdgeUnionZ y hE]⟩

    have hSig_neg_sub : Sig_neg ⊆ C_A ∪ C_B := by
      rw [← hDiffW]
      rintro y hy
      simp only [Sig_neg, Set.mem_iUnion] at hy
      rcases hy with ⟨k, hy_hull, hy_lt⟩
      have hy' : y 2 < Q 2 := hy_lt
      exact ⟨Set.mem_biUnion (hτ_spec k).1 hy_hull, fun hE => by linarith [hEdgeUnionZ y hE]⟩

    have hClSplitHelper : ∀ {S : Set R3}, IsPreconnected S → S ⊆ C_A ∪ C_B →
        S ⊆ C_A ∨ S ⊆ C_B := by
      intro S hPreS hSubS
      have hSubCl : S ⊆ (C_A ∪ plEdgeUnion W_γ) ∪ (C_B ∪ plEdgeUnion W_γ) := by
        intro y hy
        rcases hSubS hy with hA | hB
        · exact Or.inl (Or.inl hA)
        · exact Or.inr (Or.inl hB)
      have hInterEmp : S ∩ ((C_A ∪ plEdgeUnion W_γ) ∩ (C_B ∪ plEdgeUnion W_γ)) = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hyS, (hA | hW), (hB | hW')⟩
        · exact Set.disjoint_left.mp hDisjPN hA hB
        · rcases hSubS hyS with hSA | hSB
          · exact Set.disjoint_left.mp hDisjPE hSA hW'
          · exact Set.disjoint_left.mp hDisjNE hSB hW'
        · rcases hSubS hyS with hSA | hSB
          · exact Set.disjoint_left.mp hDisjPE hSA hW
          · exact Set.disjoint_left.mp hDisjNE hSB hW
        · rcases hSubS hyS with hSA | hSB
          · exact Set.disjoint_left.mp hDisjPE hSA hW
          · exact Set.disjoint_left.mp hDisjNE hSB hW
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hPreS)
          (C_A ∪ plEdgeUnion W_γ) (C_B ∪ plEdgeUnion W_γ)
          hCl_CA_W hCl_CB_W hSubCl hInterEmp with hSub1 | hSub2
      · left
        intro y hy
        rcases hSub1 hy with hA | hW
        · exact hA
        · exfalso
          rcases hSubS hy with hSA | hSB
          · exact Set.disjoint_left.mp hDisjPE hSA hW
          · exact Set.disjoint_left.mp hDisjNE hSB hW
      · right
        intro y hy
        rcases hSub2 hy with hB | hW
        · exact hB
        · exfalso
          rcases hSubS hy with hSA | hSB
          · exact Set.disjoint_left.mp hDisjPE hSA hW
          · exact Set.disjoint_left.mp hDisjNE hSB hW

    have hSig_pos_dichot : Sig_pos ⊆ C_A ∨ Sig_pos ⊆ C_B := hClSplitHelper hPre_Sig_pos hSig_pos_sub
    have hSig_neg_dichot : Sig_neg ⊆ C_A ∨ Sig_neg ⊆ C_B := hClSplitHelper hPre_Sig_neg hSig_neg_sub

    
    have h1_lt : 1 < W_γ.length := by omega
    have hMod0 : (k₀.val + 1) % W_γ.length = 1 := Nat.mod_eq_of_lt h1_lt
    let p₀ : R3 := W_γ[0]'h0_lt
    let p₁ : R3 := W_γ[1]'h1_lt
    have hp₀_ne_p₁ : p₀ ≠ p₁ := by
      have hne := hSimpW.2.1 k₀
      simpa [p₀, p₁, k₀, hMod0] using hne
    let m₀ : R3 := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁
    have hm₀_seg0 : m₀ ∈ segment ℝ (W_γ[k₀.val]'k₀.isLt)
        (W_γ[(k₀.val + 1) % W_γ.length]'(Nat.mod_lt _ h0_lt)) := by
      have hget : W_γ[(k₀.val + 1) % W_γ.length]'(Nat.mod_lt _ h0_lt) = p₁ := by simp [p₁, hMod0]
      rw [hget, segment_eq_image₂]
      exact ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
    have hm₀_edge : m₀ ∈ plEdgeUnion W_γ := by
      simp only [plEdgeUnion, Set.mem_iUnion]; exact ⟨k₀, hm₀_seg0⟩

    have hMidNotSeg : ∀ a b c : R3,
        ¬ Collinear ℝ ({a, b, c} : Set R3) →
        a ∈ surfVertFinset K → b ∈ surfVertFinset K →
        p₀ ∈ convexHull ℝ ({a, b, c} : Set R3) →
        p₁ ∈ convexHull ℝ ({a, b, c} : Set R3) →
        m₀ ∉ segment ℝ a b := by
      intro a b c hNonCol haF hbF hp₀_h hp₁_h hm_seg
      let B3 : Set R3 := {z : R3 | ∃ α β γ : ℝ,
        0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ z = α • a + β • b + γ • c}
      have hSubB3 : ({a, b, c} : Set R3) ⊆ B3 := by
        rintro v (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvB3 : Convex ℝ B3 := by
        rintro x₁ ⟨a₀, b₀, c₀, ha₀, hb₀, hc₀, hsum₀, rfl⟩
          x₂ ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hsum₁, rfl⟩ s t hs ht hst
        refine ⟨s * a₀ + t * a₁, s * b₀ + t * b₁, s * c₀ + t * c₁,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext idx
        change (s • (a₀ • a + b₀ • b + c₀ • c) + t • (a₁ • a + b₁ • b + c₁ • c)) idx =
          ((s * a₀ + t * a₁) • a + (s * b₀ + t * b₁) • b + (s * c₀ + t * c₁) • c) idx
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      obtain ⟨α₀, β₀, γ₀, hα₀, hβ₀, hγ₀, hsum₀, hp₀_eq⟩ := convexHull_min hSubB3 hConvB3 hp₀_h
      obtain ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, hp₁_eq⟩ := convexHull_min hSubB3 hConvB3 hp₁_h
      rw [segment_eq_image₂] at hm_seg
      rcases hm_seg with ⟨⟨u, w⟩, ⟨_, _, huw⟩, hm_eq⟩
      dsimp only at huw hm_eq
      by_cases hγ_pos : 0 < γ₀ + γ₁
      · apply hNonCol
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        let D : ℝ := (γ₀ + γ₁) / 2
        have hD_ne : D ≠ 0 := by dsimp only [D]; linarith
        let r : ℝ := (w - (β₀ + β₁) / 2) / D
        refine ⟨a, b - a, ?_⟩
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hza | hzb | hzc
        · rw [hza]; exact ⟨0, by simp⟩
        · rw [hzb]; exact ⟨1, by change b = (1 : ℝ) • (b - a) + a; simp⟩
        · rw [hzc]
          refine ⟨r, ?_⟩
          change c = r • (b - a) + a
          have hcoef : (1 - r) * D = u - (α₀ + α₁) / 2 := by
            dsimp only [r, D]
            field_simp [hD_ne]
            nlinarith [huw, hsum₀, hsum₁]
          have hrD : r * D = w - (β₀ + β₁) / 2 := div_mul_cancel₀ _ hD_ne
          ext idx
          change c idx = (r • (b - a) + a) idx
          have hm_idx := congrArg (fun v : R3 => v idx) hm_eq
          dsimp only [m₀] at hm_idx
          rw [hp₀_eq, hp₁_eq] at hm_idx
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hm_idx ⊢
          have hlin : D * (c idx - (r * (b idx - a idx) + a idx)) = 0 := by
            dsimp only [D] at hcoef hrD ⊢
            linear_combination -hm_idx - a idx * hcoef - b idx * hrD
          exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hD_ne)
      · have hγ₀_eq : γ₀ = 0 := by linarith
        have hγ₁_eq : γ₁ = 0 := by linarith
        have hab_ne : a ≠ b := by
          intro hab_eq
          apply hNonCol
          rw [hab_eq, collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨b, c - b, ?_⟩
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with hzb1 | hzb2 | hzc
          · rw [hzb1]; exact ⟨0, by simp⟩
          · rw [hzb2]; exact ⟨0, by simp⟩
          · rw [hzc]; exact ⟨1, by change c = (1 : ℝ) • (c - b) + b; simp⟩
        have hab_z_ne : b 2 - a 2 ≠ 0 :=
          sub_ne_zero.mpr (fun h => hab_ne (hVertZUniq a haF b hbF h.symm))
        have hp₀_z : p₀ 2 = Q 2 := (hW_verts k₀).1
        have hp₁_z : p₁ 2 = Q 2 := (hW_verts ⟨1, h1_lt⟩).1
        have hα₀_eq : α₀ = 1 - β₀ := by linarith
        have hα₁_eq : α₁ = 1 - β₁ := by linarith
        have hz0 : (1 - β₀) * a 2 + β₀ * b 2 = Q 2 := by
          have h := hp₀_z
          rw [hp₀_eq, hγ₀_eq, hα₀_eq] at h
          simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero] using h
        have hz1 : (1 - β₁) * a 2 + β₁ * b 2 = Q 2 := by
          have h := hp₁_z
          rw [hp₁_eq, hγ₁_eq, hα₁_eq] at h
          simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero] using h
        have hβ_diff : (β₀ - β₁) * (b 2 - a 2) = 0 := by linear_combination hz0 - hz1
        have hβ_eq : β₀ = β₁ := sub_eq_zero.mp ((mul_eq_zero.mp hβ_diff).resolve_right hab_z_ne)
        have hα_eq : α₀ = α₁ := by linarith
        apply hp₀_ne_p₁
        rw [hp₀_eq, hp₁_eq, hα_eq, hβ_eq, hγ₀_eq, hγ₁_eq]

    let τ₀ : R3 × R3 × R3 := τ_of k₀
    have hτ₀_K : τ₀ ∈ K := (hτ_spec k₀).1
    have hp₀_hull : p₀ ∈ surfTriHull τ₀ := by
      have hslice := (hτ_spec k₀).2.2.1
      have hmem : p₀ ∈ segment ℝ (W_γ[k₀.val]'k₀.isLt)
          (W_γ[(k₀.val + 1) % W_γ.length]'(Nat.mod_lt _ h0_lt)) := left_mem_segment ℝ _ _
      rw [← hslice] at hmem; exact hmem.1
    have hp₁_hull : p₁ ∈ surfTriHull τ₀ := by
      have hslice := (hτ_spec k₀).2.2.1
      have hmem : p₁ ∈ segment ℝ (W_γ[k₀.val]'k₀.isLt)
          (W_γ[(k₀.val + 1) % W_γ.length]'(Nat.mod_lt _ h0_lt)) := by
        have hget : W_γ[(k₀.val + 1) % W_γ.length]'(Nat.mod_lt _ h0_lt) = p₁ := by simp [p₁, hMod0]
        rw [hget]; exact right_mem_segment ℝ _ _
      rw [← hslice] at hmem; exact hmem.1

    have hm₀_not_edges : m₀ ∉ surfTriEdges τ₀ := by
      have hv1F : τ₀.1 ∈ surfVertFinset K :=
        (hMemVertFinset _).mpr (List.mem_flatMap.mpr ⟨τ₀, hτ₀_K, by simp [surfTriVertList]⟩)
      have hv2F : τ₀.2.1 ∈ surfVertFinset K :=
        (hMemVertFinset _).mpr (List.mem_flatMap.mpr ⟨τ₀, hτ₀_K, by simp [surfTriVertList]⟩)
      have hv3F : τ₀.2.2 ∈ surfVertFinset K :=
        (hMemVertFinset _).mpr (List.mem_flatMap.mpr ⟨τ₀, hτ₀_K, by simp [surfTriVertList]⟩)
      have hNC := hConf.2.1 τ₀ hτ₀_K
      have hSet2 : ({τ₀.2.1, τ₀.2.2, τ₀.1} : Set R3) = surfTriVerts τ₀ := by
        ext z; simp [surfTriVerts]; tauto
      have hSet3 : ({τ₀.2.2, τ₀.1, τ₀.2.1} : Set R3) = surfTriVerts τ₀ := by
        ext z; simp [surfTriVerts]; tauto
      rintro ((h12 | h23) | h31)
      · exact hMidNotSeg τ₀.1 τ₀.2.1 τ₀.2.2 hNC hv1F hv2F hp₀_hull hp₁_hull h12
      · exact hMidNotSeg τ₀.2.1 τ₀.2.2 τ₀.1 (by rwa [hSet2]) hv2F hv3F
          (by simpa [surfTriHull, hSet2] using hp₀_hull)
          (by simpa [surfTriHull, hSet2] using hp₁_hull) h23
      · exact hMidNotSeg τ₀.2.2 τ₀.1 τ₀.2.1 (by rwa [hSet3]) hv3F hv1F
          (by simpa [surfTriHull, hSet3] using hp₀_hull)
          (by simpa [surfTriHull, hSet3] using hp₁_hull) h31

    let K_non0 : List (R3 × R3 × R3) := K.filter (fun t => decide (t ≠ τ₀))
    have hm₀_not_other : m₀ ∉ surfCarrier K_non0 := by
      intro hm_in
      simp only [surfCarrier, Set.mem_iUnion] at hm_in
      rcases hm_in with ⟨t, ht_non0, hm_t⟩
      obtain ⟨ht_K, ht_dec⟩ := List.mem_filter.mp ht_non0
      have ht_ne : t ≠ τ₀ := of_decide_eq_true ht_dec
      have hm_τ₀ : m₀ ∈ surfTriHull τ₀ := by
        have hslice := (hτ_spec k₀).2.2.1
        have hmem : m₀ ∈ surfTriHull τ₀ ∩ {y : R3 | y 2 = Q 2} := by
          rw [hslice]; exact hm₀_seg0
        exact hmem.1
      have hm_inter : m₀ ∈ convexHull ℝ (surfTriVerts t ∩ surfTriVerts τ₀) := by
        rw [← hConf.2.2.2 t ht_K τ₀ hτ₀_K]
        exact ⟨hm_t, hm_τ₀⟩
      have hNotSub : ¬ (surfTriVerts τ₀ ⊆ surfTriVerts t) := by
        intro hSub
        have hSubRev : surfTriVerts t ⊆ surfTriVerts τ₀ := by
          by_contra hNotRev
          obtain ⟨w_out, hw_t, hw_not⟩ := Set.not_subset.mp hNotRev
          have ht_eq_pair : ∃ u₁ u₂ : R3, surfTriVerts t = {w_out, u₁, u₂} := by
            simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw_t
            rcases hw_t with rfl | rfl | rfl
            · exact ⟨t.2.1, t.2.2, rfl⟩
            · exact ⟨t.1, t.2.2, by ext z; simp [surfTriVerts]; tauto⟩
            · exact ⟨t.1, t.2.1, by ext z; simp [surfTriVerts]; tauto⟩
          obtain ⟨u₁, u₂, ht_verts_eq⟩ := ht_eq_pair
          have hSubPair : surfTriVerts τ₀ ⊆ ({u₁, u₂} : Set R3) := by
            intro x hx
            have hxt : x ∈ surfTriVerts t := hSub hx
            rw [ht_verts_eq] at hxt
            rcases hxt with rfl | hx12
            · exact absurd hx hw_not
            · exact hx12
          have hColτ₀ : Collinear ℝ (surfTriVerts τ₀) := by
            rw [collinear_iff_exists_forall_eq_smul_vadd]
            refine ⟨u₁, u₂ - u₁, fun z hz => ?_⟩
            have hzPair : z ∈ ({u₁, u₂} : Set R3) := hSubPair hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzPair
            rcases hzPair with hz1 | hz2
            · rw [hz1]; exact ⟨0, by simp⟩
            · rw [hz2]; exact ⟨1, by change u₂ = (1 : ℝ) • (u₂ - u₁) + u₁; simp⟩
          exact hConf.2.1 τ₀ hτ₀_K hColτ₀
        exact ht_ne (hVertsUniq t ht_K τ₀ hτ₀_K (Set.Subset.antisymm hSubRev hSub))
      obtain ⟨v_miss, hv_miss_τ₀, hv_miss_not⟩ := Set.not_subset.mp hNotSub
      apply hm₀_not_edges
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv_miss_τ₀
      rcases hv_miss_τ₀ with hv1 | hv2 | hv3
      · left; right
        rw [← convexHull_pair]
        refine convexHull_mono ?_ hm_inter
        rintro x ⟨hxt, hxτ⟩
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxτ ⊢
        rcases hxτ with hx1 | h2 | h3
        · exfalso; apply hv_miss_not; rw [hv1]; rw [hx1] at hxt; exact hxt
        · exact Or.inl h2
        · exact Or.inr h3
      · right
        rw [← convexHull_pair]
        refine convexHull_mono ?_ hm_inter
        rintro x ⟨hxt, hxτ⟩
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxτ ⊢
        rcases hxτ with h1 | hx2 | h3
        · exact Or.inr h1
        · exfalso; apply hv_miss_not; rw [hv2]; rw [hx2] at hxt; exact hxt
        · exact Or.inl h3
      · left; left
        rw [← convexHull_pair]
        refine convexHull_mono ?_ hm_inter
        rintro x ⟨hxt, hxτ⟩
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxτ ⊢
        rcases hxτ with h1 | h2 | hx3
        · exact Or.inl h1
        · exact Or.inr h2
        · exfalso; apply hv_miss_not; rw [hv3]; rw [hx3] at hxt; exact hxt

    have hClosedCarrierList : ∀ L_tri : List (R3 × R3 × R3), IsClosed (surfCarrier L_tri) := by
      intro L_tri
      have hEq : surfCarrier L_tri = ⋃ t ∈ L_tri.toFinset, surfTriHull t := by
        ext x; simp [surfCarrier]
      rw [hEq]
      refine isClosed_biUnion_finset fun t _ => ?_
      have hFin : (surfTriVerts t).Finite :=
        ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
      exact Set.Finite.isClosed_convexHull ℝ hFin

    obtain ⟨r₀, hr₀_pos, hBall_r₀⟩ :=
      Metric.isOpen_iff.mp (hClosedCarrierList K_non0).isOpen_compl m₀ hm₀_not_other

    have hBall_in_Sig : ∀ y ∈ Metric.ball m₀ r₀, y ∈ C_A ∪ C_B → y ∈ Sig_pos ∪ Sig_neg := by
      intro y hy_ball hy_AB
      rw [← hDiffW] at hy_AB
      rcases hy_AB with ⟨hyK, hyNotW⟩
      have hy_not_non0 : y ∉ surfCarrier K_non0 := hBall_r₀ hy_ball
      have hy_τ₀ : y ∈ surfTriHull τ₀ := by
        simp only [surfCarrier, Set.mem_iUnion] at hyK
        rcases hyK with ⟨t, ht_K, hy_t⟩
        by_cases ht_eq : t = τ₀
        · rwa [← ht_eq]
        · exfalso
          apply hy_not_non0
          exact Set.mem_biUnion (List.mem_filter.mpr ⟨ht_K, decide_eq_true ht_eq⟩) hy_t
      have hy_z_ne : y 2 ≠ Q 2 := by
        intro hy_z
        have hy_seg : y ∈ segment ℝ (W_γ[k₀.val]'k₀.isLt)
            (W_γ[(k₀.val + 1) % W_γ.length]'(Nat.mod_lt _ h0_lt)) := by
          rw [← (hτ_spec k₀).2.2.1]
          exact ⟨hy_τ₀, hy_z⟩
        apply hyNotW
        simp only [plEdgeUnion, Set.mem_iUnion]; exact ⟨k₀, hy_seg⟩
      rcases lt_or_gt_of_ne hy_z_ne with hy_lt | hy_gt
      · exact Or.inr (Set.mem_iUnion.mpr ⟨k₀, hy_τ₀, hy_lt⟩)
      · exact Or.inl (Set.mem_iUnion.mpr ⟨k₀, hy_τ₀, hy_gt⟩)

    have hm₀_in_eqImg : m₀ ∈ f_eq '' plCubeEquator := by rwa [hEqW.2.2.2.2.2.2]
    rcases hm₀_in_eqImg with ⟨x₀, hx₀_eq, hfx₀⟩
    have hx₀_bdry : x₀ ∈ plCubeBdry 1 := ((hEquator_iff x₀).mp hx₀_eq).1
    obtain ⟨δ_c, hδ_c_pos, hContAt_x₀⟩ :=
      Metric.continuousOn_iff.mp hEqW.2.2.1 x₀ hx₀_bdry r₀ hr₀_pos
    let ε_c : ℝ := min (δ_c / 2) (1 / 2)
    have hε_c_pos : 0 < ε_c := lt_min (by linarith) (by norm_num)
    have hε_c_lt_δ : ε_c < δ_c := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε_c_lt_1 : ε_c < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)

    let x_pos : R3 := BraidClosure.mkR3 (x₀ 0) (x₀ 1) ε_c
    let x_neg : R3 := BraidClosure.mkR3 (x₀ 0) (x₀ 1) (-ε_c)

    have hx_step : ∀ s : ℝ, |s| < 1 →
        let xs := BraidClosure.mkR3 (x₀ 0) (x₀ 1) s
        xs ∈ plCubeBdry 1 ∧ dist xs x₀ = |s| := by
      intro s hs_lt
      let xs := BraidClosure.mkR3 (x₀ 0) (x₀ 1) s
      have hmax0 : max (|x₀ 0|) (|x₀ 1|) = 1 := hx₀_eq.1
      have hx₀2 : x₀ 2 = 0 := hx₀_eq.2
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i
        fin_cases i
        · change |x₀ 0| ≤ 1; exact le_trans (le_max_left _ _) (le_of_eq hmax0)
        · change |x₀ 1| ≤ 1; exact le_trans (le_max_right _ _) (le_of_eq hmax0)
        · change |s| ≤ 1; exact le_of_lt hs_lt
      · intro ho
        have hlt : max (|x₀ 0|) (|x₀ 1|) < 1 := max_lt (ho 0) (ho 1)
        linarith
      · rw [dist_eq_norm]
        have hdiff : xs - x₀ = BraidClosure.mkR3 0 0 s := by
          ext i; fin_cases i
          · change x₀ 0 - x₀ 0 = 0; ring
          · change x₀ 1 - x₀ 1 = 0; ring
          · change s - x₀ 2 = s; rw [hx₀2, sub_zero]
        rw [hdiff]
        have hsq : ‖BraidClosure.mkR3 0 0 s‖ ^ 2 = |s| ^ 2 := by
          have hns := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (BraidClosure.mkR3 0 0 s)
          rw [Fin.sum_univ_three] at hns
          simpa [BraidClosure.mkR3, Real.norm_eq_abs] using hns
        have hn0 : 0 ≤ ‖BraidClosure.mkR3 0 0 s‖ := norm_nonneg _
        have hs0 : 0 ≤ |s| := abs_nonneg s
        nlinarith

    have hx_pos_mem : x_pos ∈ U_pos_cube :=
      ⟨(hx_step ε_c (by rw [abs_of_pos hε_c_pos]; exact hε_c_lt_1)).1,
       by change 0 < ε_c; exact hε_c_pos⟩
    have hx_neg_mem : x_neg ∈ U_neg_cube :=
      ⟨(hx_step (-ε_c) (by rw [abs_neg, abs_of_pos hε_c_pos]; exact hε_c_lt_1)).1,
       by change -ε_c < 0; linarith⟩

    have hfx_pos_ball : f_eq x_pos ∈ Metric.ball m₀ r₀ := by
      rw [← hfx₀]
      apply hContAt_x₀ x_pos hx_pos_mem.1
      rw [(hx_step ε_c (by rw [abs_of_pos hε_c_pos]; exact hε_c_lt_1)).2, abs_of_pos hε_c_pos]
      exact hε_c_lt_δ

    have hfx_neg_ball : f_eq x_neg ∈ Metric.ball m₀ r₀ := by
      rw [← hfx₀]
      apply hContAt_x₀ x_neg hx_neg_mem.1
      rw [(hx_step (-ε_c) (by rw [abs_neg, abs_of_pos hε_c_pos]; exact hε_c_lt_1)).2,
          abs_neg, abs_of_pos hε_c_pos]
      exact hε_c_lt_δ

    have hyA_in_Sig : f_eq x_pos ∈ Sig_pos ∪ Sig_neg :=
      hBall_in_Sig (f_eq x_pos) hfx_pos_ball (Or.inl (Set.mem_image_of_mem _ hx_pos_mem))
    have hyB_in_Sig : f_eq x_neg ∈ Sig_pos ∪ Sig_neg :=
      hBall_in_Sig (f_eq x_neg) hfx_neg_ball (Or.inr (Set.mem_image_of_mem _ hx_neg_mem))

    have hOpposite : (Sig_pos ⊆ C_A ∧ Sig_neg ⊆ C_B) ∨ (Sig_pos ⊆ C_B ∧ Sig_neg ⊆ C_A) := by
      rcases hSig_pos_dichot with hpA | hpB <;> rcases hSig_neg_dichot with hnA | hnB
      · exfalso
        have hyB_A : f_eq x_neg ∈ C_A := by
          rcases hyB_in_Sig with h1 | h2
          · exact hpA h1
          · exact hnA h2
        exact Set.disjoint_left.mp hDisjPN hyB_A (Set.mem_image_of_mem _ hx_neg_mem)
      · exact Or.inl ⟨hpA, hnB⟩
      · exact Or.inr ⟨hpB, hnA⟩
      · exfalso
        have hyA_B : f_eq x_pos ∈ C_B := by
          rcases hyA_in_Sig with h1 | h2
          · exact hpB h1
          · exact hnB h2
        exact Set.disjoint_left.mp hDisjPN (Set.mem_image_of_mem _ hx_pos_mem) hyA_B

    rcases hOpposite with ⟨hpA, hnB⟩ | ⟨hpB, hnA⟩
    · refine ⟨Q, W_γ, C_A, C_B, hQ_sad, hQ_min, hm3, hSimpleP, hAreaPos, hInnermost,
        hQ_cases, hW_verts, ?_, hNonSlice_inter,
        hDisjPN, hDiffW, hNe_CA, hPre_CA, hNe_CB, hPre_CB, hCl_CA_W, hCl_CB_W⟩
      intro k
      obtain ⟨hτ_K, hτ_uniq, hτ_slice, hτ_lo, hτ_hi⟩ := hτ_spec k
      refine ⟨τ_of k, hτ_K, hτ_uniq, hτ_slice, hτ_lo, hτ_hi, ?_, ?_⟩
      · rintro y ⟨⟨hy_hull, _⟩, hy_gt⟩
        exact hpA (Set.mem_iUnion.mpr ⟨k, hy_hull, hy_gt⟩)
      · rintro y ⟨⟨hy_hull, _⟩, hy_lt⟩
        exact hnB (Set.mem_iUnion.mpr ⟨k, hy_hull, hy_lt⟩)
    · refine ⟨Q, W_γ, C_B, C_A, hQ_sad, hQ_min, hm3, hSimpleP, hAreaPos, hInnermost,
        hQ_cases, hW_verts, ?_, hNonSlice_inter,
        hDisjPN.symm, hDiffW.trans (Set.union_comm _ _),
        hNe_CB, hPre_CB, hNe_CA, hPre_CA, hCl_CB_W, hCl_CA_W⟩
      intro k
      obtain ⟨hτ_K, hτ_uniq, hτ_slice, hτ_lo, hτ_hi⟩ := hτ_spec k
      refine ⟨τ_of k, hτ_K, hτ_uniq, hτ_slice, hτ_lo, hτ_hi, ?_, ?_⟩
      · rintro y ⟨⟨hy_hull, _⟩, hy_gt⟩
        exact hpB (Set.mem_iUnion.mpr ⟨k, hy_hull, hy_gt⟩)
      · rintro y ⟨⟨hy_hull, _⟩, hy_lt⟩
        exact hnA (Set.mem_iUnion.mpr ⟨k, hy_hull, hy_lt⟩)

  
  
  
  refine ⟨hConj1, hConj2, ?_⟩
  intro U_side M_other D_cap V_bdry hConfUD hSimpV hUnionKM hInterUM hInterUD
    hNe_U hPre_U hNe_M hPre_M hCap

  let Γ : Set R3 := plEdgeUnion V_bdry
  let O_U : Set R3 := surfCarrier U_side \ Γ
  let O_M : Set R3 := surfCarrier M_other \ Γ

  have hSubV : Γ ⊆ surfCarrier K := by
    dsimp only [Γ]
    rw [← hInterUM, hUnionKM]
    exact Set.Subset.trans Set.inter_subset_left Set.subset_union_left

  have hNeCompV : (surfCarrier K \ Γ).Nonempty :=
    hNe_U.mono (fun _ hx => ⟨by rw [hUnionKM]; exact Or.inl hx.1, hx.2⟩)

  obtain ⟨domTris_0, f_0, hEq0⟩ :=
    sphere_loop_pullback_and_equator_split K V_bdry hSphere hSimpV hSubV hNeCompV
  obtain ⟨hDisjPN0, hDisjPE0, hDisjNE0, hDiffV0, hUpV0, hLoV0, hClUp0, hClLo0⟩ :=
    hEquatorSplitProps V_bdry domTris_0 f_0 hEq0

  let A_pos : Set R3 := f_0 '' U_pos_cube
  let A_neg : Set R3 := f_0 '' U_neg_cube
  have hNe_Apos : A_pos.Nonempty := hNe_Upos.image f_0
  have hNe_Aneg : A_neg.Nonempty := hNe_Uneg.image f_0

  have hUnion_OU_OM : O_U ∪ O_M = A_pos ∪ A_neg := by
    rw [← hDiffV0, hUnionKM]
    ext y; simp [O_U, O_M, Γ]; tauto

  have hClMatchHelper : ∀ {S : Set R3}, IsPreconnected S → S ⊆ A_pos ∪ A_neg →
      S ⊆ A_pos ∨ S ⊆ A_neg := by
    intro S hPreS hSubS
    have hCl1 : IsClosed (A_pos ∪ Γ) := by dsimp only [A_pos, Γ]; rwa [← hUpV0]
    have hCl2 : IsClosed (A_neg ∪ Γ) := by dsimp only [A_neg, Γ]; rwa [← hLoV0]
    have hSubCl : S ⊆ (A_pos ∪ Γ) ∪ (A_neg ∪ Γ) := by
      intro y hy
      rcases hSubS hy with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h2)
    have hInterEmp : S ∩ ((A_pos ∪ Γ) ∩ (A_neg ∪ Γ)) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hyS, (h1 | hW), (h2 | hW')⟩
      · exact Set.disjoint_left.mp hDisjPN0 h1 h2
      · rcases hSubS hyS with hSA | hSB
        · exact Set.disjoint_left.mp hDisjPE0 hSA hW'
        · exact Set.disjoint_left.mp hDisjNE0 hSB hW'
      · rcases hSubS hyS with hSA | hSB
        · exact Set.disjoint_left.mp hDisjPE0 hSA hW
        · exact Set.disjoint_left.mp hDisjNE0 hSB hW
      · rcases hSubS hyS with hSA | hSB
        · exact Set.disjoint_left.mp hDisjPE0 hSA hW
        · exact Set.disjoint_left.mp hDisjNE0 hSB hW
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hPreS)
        (A_pos ∪ Γ) (A_neg ∪ Γ) hCl1 hCl2 hSubCl hInterEmp with hSub1 | hSub2
    · left
      intro y hy
      rcases hSub1 hy with h1 | hW
      · exact h1
      · exfalso
        rcases hSubS hy with hSA | hSB
        · exact Set.disjoint_left.mp hDisjPE0 hSA hW
        · exact Set.disjoint_left.mp hDisjNE0 hSB hW
    · right
      intro y hy
      rcases hSub2 hy with h2 | hW
      · exact h2
      · exfalso
        rcases hSubS hy with hSA | hSB
        · exact Set.disjoint_left.mp hDisjPE0 hSA hW
        · exact Set.disjoint_left.mp hDisjNE0 hSB hW

  have hOU_dichot : O_U ⊆ A_pos ∨ O_U ⊆ A_neg :=
    hClMatchHelper hPre_U (fun _ hy => by rw [← hUnion_OU_OM]; exact Or.inl hy)
  have hOM_dichot : O_M ⊆ A_pos ∨ O_M ⊆ A_neg :=
    hClMatchHelper hPre_M (fun _ hy => by rw [← hUnion_OU_OM]; exact Or.inr hy)

  have hΓ_sub_U : Γ ⊆ surfCarrier U_side := by
    dsimp only [Γ]; rw [← hInterUM]; exact Set.inter_subset_left

  have hLower_or_Upper :
      f_0 '' plCubeLower = surfCarrier U_side ∨ f_0 '' plCubeUpper = surfCarrier U_side := by
    rcases hOU_dichot with hU_pos | hU_neg <;> rcases hOM_dichot with hM_pos | hM_neg
    · exfalso
      obtain ⟨y_neg, hy_neg⟩ := hNe_Aneg
      have hy_union : y_neg ∈ O_U ∪ O_M := by rw [hUnion_OU_OM]; exact Or.inr hy_neg
      have hy_pos : y_neg ∈ A_pos := by
        rcases hy_union with h1 | h2
        · exact hU_pos h1
        · exact hM_pos h2
      exact Set.disjoint_left.mp hDisjPN0 hy_pos hy_neg
    · right
      have hEq_OU : A_pos = O_U := by
        refine Set.Subset.antisymm ?_ hU_pos
        intro y hy_pos
        have hy_union : y ∈ O_U ∪ O_M := by rw [hUnion_OU_OM]; exact Or.inl hy_pos
        rcases hy_union with h1 | h2
        · exact h1
        · exfalso; exact Set.disjoint_left.mp hDisjPN0 hy_pos (hM_neg h2)
      rw [hUpV0]
      change A_pos ∪ Γ = surfCarrier U_side
      rw [hEq_OU]
      exact Set.diff_union_of_subset hΓ_sub_U
    · left
      have hEq_OU : A_neg = O_U := by
        refine Set.Subset.antisymm ?_ hU_neg
        intro y hy_neg
        have hy_union : y ∈ O_U ∪ O_M := by rw [hUnion_OU_OM]; exact Or.inr hy_neg
        rcases hy_union with h1 | h2
        · exact h1
        · exfalso; exact Set.disjoint_left.mp hDisjPN0 (hM_pos h2) hy_neg
      rw [hLoV0]
      change A_neg ∪ Γ = surfCarrier U_side
      rw [hEq_OU]
      exact Set.diff_union_of_subset hΓ_sub_U
    · exfalso
      obtain ⟨y_pos, hy_pos⟩ := hNe_Apos
      have hy_union : y_pos ∈ O_U ∪ O_M := by rw [hUnion_OU_OM]; exact Or.inl hy_pos
      have hy_neg : y_pos ∈ A_neg := by
        rcases hy_union with h1 | h2
        · exact hU_neg h1
        · exact hM_neg h2
      exact Set.disjoint_left.mp hDisjPN0 hy_pos hy_neg

  rcases hLower_or_Upper with hLowEq | hUpEq
  · exact equator_upper_cap_pasting_to_poly_sphere K U_side D_cap V_bdry domTris_0 f_0
      w_ray_engine_and_triangle hConfUD hSimpV hInterUD hCap hEq0 hLowEq
  · let mapRefl : R3 × R3 × R3 → R3 × R3 × R3 :=
      fun d => (reflectZ d.1, reflectZ d.2.1, reflectZ d.2.2)
    let domTris_eq : List (R3 × R3 × R3) := domTris_0.map mapRefl
    let f_eq : R3 → R3 := f_0 ∘ reflectZ

    have hVerts_refl : ∀ d : R3 × R3 × R3,
        surfTriVerts (mapRefl d) = reflectZ '' surfTriVerts d := by
      intro d
      ext y
      simp only [surfTriVerts, mapRefl, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨d.1, Or.inl rfl, rfl⟩
        · exact ⟨d.2.1, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨d.2.2, Or.inr (Or.inr rfl), rfl⟩
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)

    have hHull_refl : ∀ d : R3 × R3 × R3,
        surfTriHull (mapRefl d) = reflectZ '' surfTriHull d := by
      intro d
      unfold surfTriHull
      rw [hVerts_refl]
      simpa [reflLin] using (LinearMap.image_convexHull reflLin (surfTriVerts d)).symm

    have hSeg_refl : ∀ a b : R3,
        reflectZ '' segment ℝ a b = segment ℝ (reflectZ a) (reflectZ b) := by
      intro a b
      rw [← convexHull_pair, ← convexHull_pair]
      simpa [reflLin, Set.image_pair] using LinearMap.image_convexHull reflLin ({a, b} : Set R3)

    have hOpen_refl : ∀ d : R3 × R3 × R3,
        surfTriOpen (mapRefl d) = reflectZ '' surfTriOpen d := by
      intro d
      unfold surfTriOpen surfTriEdges
      rw [Set.image_sdiff hRefl_inj, hHull_refl, Set.image_union, Set.image_union,
          hSeg_refl, hSeg_refl, hSeg_refl]

    have hCol_fwd : ∀ S : Set R3, Collinear ℝ S → Collinear ℝ (reflectZ '' S) := by
      intro S hCol
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol ⊢
      rcases hCol with ⟨q₀, v, hq⟩
      refine ⟨reflectZ q₀, reflectZ v, ?_⟩
      rintro _ ⟨q, hqS, rfl⟩
      rcases hq q hqS with ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      change reflLin (r • v + q₀) = r • reflLin v + reflLin q₀
      rw [map_add, map_smul]

    rcases hEq0 with ⟨hConf0, hCar0, hCont0, hInj0, hAff0, hImgBdry0, hImgEq0⟩
    have hConf_eq : IsConformingTriList domTris_eq := by
      rcases hConf0 with ⟨hNe0, hNonCol0, hPair0, hInter0⟩
      refine ⟨by intro h; exact hNe0 (List.map_eq_nil_iff.mp h), ?_, ?_, ?_⟩
      · intro d' hd'
        rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
        intro hCol'
        apply hNonCol0 d hd
        have hCol1 : Collinear ℝ (reflectZ '' surfTriVerts d) := by rwa [← hVerts_refl d]
        have hCol2 := hCol_fwd _ hCol1
        have hImgInv : reflectZ '' (reflectZ '' surfTriVerts d) = surfTriVerts d := by
          rw [Set.image_image]; simp [hRefl_inv]
        rwa [hImgInv] at hCol2
      · rw [List.pairwise_map]
        refine hPair0.imp ?_
        intro d₁ d₂ hDisj
        rw [hOpen_refl, hOpen_refl, Set.disjoint_left]
        rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
        exact Set.disjoint_left.mp hDisj hx₁ (hRefl_inj hEq ▸ hx₂)
      · intro d₁' hd₁' d₂' hd₂'
        rcases List.mem_map.mp hd₁' with ⟨d₁, hd₁, rfl⟩
        rcases List.mem_map.mp hd₂' with ⟨d₂, hd₂, rfl⟩
        rw [hHull_refl, hHull_refl, ← Set.image_inter hRefl_inj, hInter0 d₁ hd₁ d₂ hd₂,
            hVerts_refl, hVerts_refl, ← Set.image_inter hRefl_inj]
        simpa [reflLin] using LinearMap.image_convexHull reflLin (surfTriVerts d₁ ∩ surfTriVerts d₂)

    have hCar_eq : surfCarrier domTris_eq = plCubeBdry 1 := by
      have h1 : surfCarrier domTris_eq = reflectZ '' surfCarrier domTris_0 := by
        ext y
        simp only [domTris_eq, surfCarrier, Set.mem_iUnion, List.mem_map, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨d, hd, rfl⟩, hy⟩
          rw [hHull_refl] at hy
          rcases hy with ⟨x, hx, rfl⟩
          exact ⟨x, ⟨d, hd, hx⟩, rfl⟩
        · rintro ⟨x, ⟨d, hd, hx⟩, rfl⟩
          refine ⟨mapRefl d, ⟨d, hd, rfl⟩, ?_⟩
          rw [hHull_refl d]
          exact Set.mem_image_of_mem _ hx
      rw [h1, hCar0, hRefl_img_bdry]

    have hEq_reflected : IsEquatorAlignedSphere K V_bdry domTris_eq f_eq := by
      refine ⟨hConf_eq, hCar_eq, ?_, ?_, ?_, ?_, ?_⟩
      · exact hCont0.comp hRefl_cont.continuousOn (fun x hx => (hRefl_bdry x).mpr hx)
      · intro x₁ hx₁ x₂ hx₂ hEqF
        exact hRefl_inj (hInj0 ((hRefl_bdry x₁).mpr hx₁) ((hRefl_bdry x₂).mpr hx₂) hEqF)
      · intro d' hd'
        rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
        obtain ⟨hSign, A, hA⟩ := hAff0 d hd
        refine ⟨?_, A.comp reflLin.toAffineMap, ?_⟩
        · rcases hSign with hle | hge
          · right
            intro x hx
            rw [hHull_refl] at hx
            rcases hx with ⟨y, hy, rfl⟩
            rw [(hRefl_coords y).2.2]; linarith [hle y hy]
          · left
            intro x hx
            rw [hHull_refl] at hx
            rcases hx with ⟨y, hy, rfl⟩
            rw [(hRefl_coords y).2.2]; linarith [hge y hy]
        · intro x hx
          rw [hHull_refl] at hx
          rcases hx with ⟨y, hy, rfl⟩
          change f_0 (reflectZ (reflectZ y)) = A (reflectZ (reflectZ y))
          rw [hRefl_inv]
          exact hA hy
      · dsimp only [f_eq]
        rw [Set.image_comp, hRefl_img_bdry, hImgBdry0]
      · dsimp only [f_eq]
        rw [Set.image_comp, hRefl_img_eq, hImgEq0]

    have hLower_reflected : f_eq '' plCubeLower = surfCarrier U_side := by
      dsimp only [f_eq]
      rw [Set.image_comp, hRefl_lower_eq_upper, hUpEq]

    exact equator_upper_cap_pasting_to_poly_sphere K U_side D_cap V_bdry domTris_eq f_eq
      w_ray_engine_and_triangle hConfUD hSimpV hInterUD hCap hEq_reflected hLower_reflected


theorem shoelace_chord_lift_and_ccw_nonroot_ear : (∀ (Q : List (ℝ × ℝ)) (h3 : Q.length = 3)
       (h0 : 0 < Q.length) (h1 : 1 < Q.length) (h2 : 2 < Q.length),
      cspe_shoelace Q = det2D (Q[1]'h1 - Q[0]'h0) (Q[2]'h2 - Q[0]'h0)) ∧
    (∀ (P : List (ℝ × ℝ)) (u : ℕ) (D : Set (ℝ × ℝ)),
      3 ≤ P.length → u < P.length →
      cspe_shoelace (rotList2D P u) = cspe_shoelace P ∧
      (4 ≤ P.length → cspe_HasTwoBoundedEars (rotList2D P u) D → cspe_HasTwoBoundedEars P D)) ∧
    (∀ (Q' : List (ℝ × ℝ)) (d : ℕ) (D₁ D₂ : Set (ℝ × ℝ)),
      2 ≤ d → d + 2 ≤ Q'.length →
      let Q₁ := chordPolyLeft Q' d
      let Q₂ := chordPolyRight Q' d
      IsSimplePoly2D Q' →
      cspe_shoelace Q₁ + cspe_shoelace Q₂ = cspe_shoelace Q' ∧
      (∀ (h0 : 0 < Q'.length) (hd : d < Q'.length),
        let q₀ := Q'[0]'h0
        let q_d := Q'[d]'hd
        Disjoint (openSegment ℝ q₀ q_d) (polyEdgeSet2D Q') →
        polyEdgeSet2D Q₁ ⊆ D₁ →
        polyEdgeSet2D Q₂ ⊆ D₂ →
        D₁ ∩ D₂ = segment ℝ q₀ q_d →
        (Q₁.length = 3 →
          ∀ (h0₁ : 0 < Q₁.length) (h1₁ : 1 < Q₁.length) (h2₁ : 2 < Q₁.length),
            det2D (Q₁[1]'h1₁ - Q₁[0]'h0₁) (Q₁[2]'h2₁ - Q₁[0]'h0₁) ≠ 0 ∧
            triHull2D (Q₁[0]'h0₁, Q₁[1]'h1₁, Q₁[2]'h2₁) ⊆ D₁) →
        (4 ≤ Q₁.length → cspe_HasTwoBoundedEars Q₁ D₁) →
        (Q₂.length = 3 →
          ∀ (h0₂ : 0 < Q₂.length) (h1₂ : 1 < Q₂.length) (h2₂ : 2 < Q₂.length),
            det2D (Q₂[1]'h1₂ - Q₂[0]'h0₂) (Q₂[2]'h2₂ - Q₂[0]'h0₂) ≠ 0 ∧
            triHull2D (Q₂[0]'h0₂, Q₂[1]'h1₂, Q₂[2]'h2₂) ⊆ D₂) →
        (4 ≤ Q₂.length → cspe_HasTwoBoundedEars Q₂ D₂) →
        cspe_HasTwoBoundedEars Q' (D₁ ∪ D₂))) ∧
    (∀ (hWind : WindingEngineSpec) (P : List (ℝ × ℝ))
       (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D P →
      4 ≤ P.length →
      PolyTriangulationData P 1 tris →
      cspe_HasTwoBoundedEars P (⋃ t ∈ tris, triHull2D t) →
      ∃ w : Fin P.length,
        0 < w.val ∧
        IsStrictEmptyEarSq4 P w ∧
        0 < det2D
          (P[w.val]'w.isLt -
            P[(w.val + P.length - 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt w.isLt)))
          (P[(w.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt w.isLt)) -
            P[(w.val + P.length - 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt w.isLt)))) :=
by
  have hGetCongr : ∀ (L : List (ℝ × ℝ)) (k₁ k₂ : ℕ) (h₁ : k₁ < L.length) (h₂ : k₂ < L.length),
      k₁ = k₂ → L[k₁]'h₁ = L[k₂]'h₂ := by
    intro L k₁ k₂ h₁ h₂ hk
    subst hk
    rfl

  have hMod2 : ∀ (M x : ℕ), 0 < M → x < 2 * M → x % M = if x < M then x else x - M := by
    intro M x _ hx2
    split_ifs with hx
    · exact Nat.mod_eq_of_lt hx
    · have hEq : x = (x - M) + M := by omega
      have hlt : x - M < M := by omega
      calc x % M = ((x - M) + M) % M := by rw [← hEq]
        _ = (x - M) % M := Nat.add_mod_right _ _
        _ = x - M := Nat.mod_eq_of_lt hlt

  let shoeTerm : List (ℝ × ℝ) → ℕ → ℝ := fun L k =>
    if hk : k < L.length then
      det2D (L[k]'hk) (L[(k + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)))
    else 0

  have hShoeRange : ∀ L : List (ℝ × ℝ),
      cspe_shoelace L = ∑ k ∈ Finset.range L.length, shoeTerm L k := by
    intro L
    rw [cspe_shoelace, ← Fin.sum_univ_def, ← Fin.sum_univ_eq_sum_range (shoeTerm L) L.length]
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp only [shoeTerm]
    rw [dite_eq_left i.isLt]

  have hHullSides : ∀ a b c : ℝ × ℝ,
      segment ℝ a b ∪ segment ℝ b c ⊆ triHull2D (a, b, c) := by
    intro a b c p hp
    dsimp only [triHull2D]
    rcases hp with hab | hbc
    · exact segment_subset_convexHull (by simp) (by simp) hab
    · exact segment_subset_convexHull (by simp) (by simp) hbc

  have hAdjEdgesInPoly : ∀ (L : List (ℝ × ℝ)) (k : Fin L.length),
      let n := L.length
      let hn : 0 < n := Nat.zero_lt_of_lt k.isLt
      let a := L[(k.val + n - 1) % n]'(Nat.mod_lt _ hn)
      let b := L[k.val]'k.isLt
      let c := L[(k.val + 1) % n]'(Nat.mod_lt _ hn)
      segment ℝ a b ∪ segment ℝ b c ⊆ polyEdgeSet2D L := by
    intro L k n hn a b c p hp
    simp only [polyEdgeSet2D, Set.mem_iUnion]
    rcases hp with hab | hbc
    · let kp : Fin L.length := ⟨(k.val + n - 1) % n, Nat.mod_lt _ hn⟩
      refine ⟨kp, ?_⟩
      have hkp_next : (kp.val + 1) % n = k.val := by
        have hr1 : kp.val = if k.val + n - 1 < n then k.val + n - 1 else k.val + n - 1 - n :=
          hMod2 n (k.val + n - 1) hn (by dsimp [n] at *; omega)
        have hlt2 : kp.val + 1 < 2 * n := by have := kp.isLt; dsimp [n] at *; omega
        rw [hMod2 n (kp.val + 1) hn hlt2, hr1]
        have hk_lt : k.val < n := k.isLt
        split_ifs <;> omega
      have hb_eq : L[(kp.val + 1) % L.length]'(Nat.mod_lt _ hn) = b :=
        hGetCongr L _ _ _ _ hkp_next
      rwa [hb_eq]
    · exact ⟨k, hbc⟩

  have hChordRightProps : ∀ (L : List (ℝ × ℝ)) (d : ℕ) (h0 : 0 < L.length),
      d < L.length →
      (chordPolyRight L d).length = (L.length - d) + 1 ∧
      (∀ h0₂ : 0 < (chordPolyRight L d).length, (chordPolyRight L d)[0]'h0₂ = L[0]'h0) ∧
      (∀ (t : ℕ), 1 ≤ t →
        ∀ (ht2 : t < (chordPolyRight L d).length) (hdt : d + t - 1 < L.length),
          (chordPolyRight L d)[t]'ht2 = L[d + t - 1]'hdt) := by
    intro L d h0 hd
    cases L with
    | nil => simp at h0
    | cons x₀ xs =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [chordPolyRight, List.length_cons, List.length_drop]
      · intro _
        rfl
      · intro t ht1 ht2 hdt
        rcases t with _ | t'
        · omega
        · simp only [chordPolyRight, List.getElem_cons_succ, List.getElem_drop]
          exact hGetCongr (x₀ :: xs) _ _ _ _ (by omega)

  refine ⟨?_, ?_, ?_, ?_⟩
  · 
    intro Q h3 _ _ _
    rcases Q with _ | ⟨q₀, _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, qs⟩⟩⟩⟩
    · simp at h3
    · simp at h3
    · simp at h3
    · simp only [cspe_shoelace, List.length_cons, List.length_nil, Nat.zero_add,
        List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      change det2D q₀ q₁ + (det2D q₁ q₂ + (det2D q₂ q₀ + 0)) = det2D (q₁ - q₀) (q₂ - q₀)
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    · simp at h3

  · 
    intro P u D h3 hu
    let M := P.length
    have hM_pos : 0 < M := by dsimp [M]; omega
    let P' := rotList2D P u
    have hLen : P'.length = M := by
      dsimp only [P', M, rotList2D]
      rw [List.length_append, List.length_drop, List.length_take]
      omega
    have hRotGet : ∀ (m : ℕ) (hm : m < P'.length),
        P'[m]'hm = P[(u + m) % M]'(Nat.mod_lt _ hM_pos) := by
      intro m hm
      have hdrop_len : (P.drop u).length = M - u := by simp [M]
      by_cases hlt : m < M - u
      · have hm_d : m < (P.drop u).length := by omega
        have hum_lt : u + m < M := by omega
        have h1 : P'[m]'hm = (P.drop u)[m]'hm_d := List.getElem_append_left hm_d
        rw [h1, List.getElem_drop]
        exact hGetCongr P _ _ _ _ (Nat.mod_eq_of_lt hum_lt).symm
      · have hm_ge : (P.drop u).length ≤ m := by omega
        have hm_t : m - (P.drop u).length < (P.take u).length := by
          simp [M] at *; omega
        have h1 : P'[m]'hm = (P.take u)[m - (P.drop u).length]'hm_t :=
          List.getElem_append_right hm_ge
        rw [h1, List.getElem_take]
        refine hGetCongr P _ _ _ _ ?_
        rw [hMod2 M (u + m) hM_pos (by omega), hdrop_len]
        split_ifs <;> omega
    have hShiftNext : ∀ m : ℕ, m < M →
        ((u + m) % M + 1) % M = (u + (m + 1) % M) % M := by
      intro m hm
      let r1 := (u + m) % M
      let r2 := (m + 1) % M
      have hr1_lt : r1 < M := Nat.mod_lt _ hM_pos
      have hr2_lt : r2 < M := Nat.mod_lt _ hM_pos
      have hr1 : r1 = if u + m < M then u + m else u + m - M :=
        hMod2 M (u + m) hM_pos (by omega)
      have hr2 : r2 = if m + 1 < M then m + 1 else m + 1 - M :=
        hMod2 M (m + 1) hM_pos (by dsimp [M] at *; omega)
      change (r1 + 1) % M = (u + r2) % M
      rw [hMod2 M (r1 + 1) hM_pos (by dsimp [M] at *; omega),
          hMod2 M (u + r2) hM_pos (by omega), hr1, hr2]
      split_ifs <;> omega
    have hShiftPrev : ∀ m : ℕ, m < M →
        ((u + m) % M + M - 1) % M = (u + (m + M - 1) % M) % M := by
      intro m hm
      let r1 := (u + m) % M
      let r2 := (m + M - 1) % M
      have hr1_lt : r1 < M := Nat.mod_lt _ hM_pos
      have hr2_lt : r2 < M := Nat.mod_lt _ hM_pos
      have hr1 : r1 = if u + m < M then u + m else u + m - M :=
        hMod2 M (u + m) hM_pos (by omega)
      have hr2 : r2 = if m + M - 1 < M then m + M - 1 else m + M - 1 - M :=
        hMod2 M (m + M - 1) hM_pos (by omega)
      change (r1 + M - 1) % M = (u + r2) % M
      rw [hMod2 M (r1 + M - 1) hM_pos (by omega),
          hMod2 M (u + r2) hM_pos (by omega), hr1, hr2]
      split_ifs <;> omega
    have hNextMod : ∀ m : Fin P'.length,
        (u + (m.val + 1) % P'.length) % M = ((u + m.val) % M + 1) % M := by
      intro m
      have hm : m.val < M := by have := m.isLt; omega
      have hmod : (m.val + 1) % P'.length = (m.val + 1) % M :=
        congrArg ((m.val + 1) % ·) hLen
      rw [hmod]
      exact (hShiftNext m.val hm).symm
    have hPrevMod : ∀ m : Fin P'.length,
        (u + (m.val + P'.length - 1) % P'.length) % M = ((u + m.val) % M + M - 1) % M := by
      intro m
      have hm : m.val < M := by have := m.isLt; omega
      have hmod : (m.val + P'.length - 1) % P'.length = (m.val + M - 1) % M :=
        congrArg (fun L => (m.val + L - 1) % L) hLen
      rw [hmod]
      exact (hShiftPrev m.val hm).symm
    let e : Fin P'.length ≃ Fin M := {
      toFun := fun m => ⟨(u + m.val) % M, Nat.mod_lt _ hM_pos⟩
      invFun := fun k => ⟨(k.val + M - u) % M, by rw [hLen]; exact Nat.mod_lt _ hM_pos⟩
      left_inv := fun m => by
        ext
        dsimp only
        have hm : m.val < M := by have := m.isLt; omega
        let r := (u + m.val) % M
        have hr_lt : r < M := Nat.mod_lt _ hM_pos
        have hr : r = if u + m.val < M then u + m.val else u + m.val - M :=
          hMod2 M (u + m.val) hM_pos (by omega)
        change (r + M - u) % M = m.val
        rw [hMod2 M (r + M - u) hM_pos (by omega), hr]
        split_ifs <;> omega
      right_inv := fun k => by
        ext
        dsimp only
        have hk : k.val < M := k.isLt
        let r := (k.val + M - u) % M
        have hr_lt : r < M := Nat.mod_lt _ hM_pos
        have hr : r = if k.val + M - u < M then k.val + M - u else k.val + M - u - M :=
          hMod2 M (k.val + M - u) hM_pos (by omega)
        change (u + r) % M = k.val
        rw [hMod2 M (u + r) hM_pos (by omega), hr]
        split_ifs <;> omega
    }
    refine ⟨?_, ?_⟩
    · 
      let fP : Fin M → ℝ := fun k =>
        det2D (P[k.val]'k.isLt) (P[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos))
      have hSumP' : cspe_shoelace P' = ∑ m : Fin P'.length, fP (e m) := by
        rw [cspe_shoelace, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl ?_
        intro m _
        have h1 : P'[m.val]'m.isLt = P[(e m).val]'(e m).isLt := hRotGet m.val m.isLt
        have h2 : P'[(m.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)) =
            P[((e m).val + 1) % M]'(Nat.mod_lt _ hM_pos) := by
          rw [hRotGet _ (Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))]
          exact hGetCongr P _ _ _ _ (hNextMod m)
        dsimp only [fP]
        rw [h1, h2]
      have hSumP : cspe_shoelace P = ∑ k : Fin M, fP k := by
        rw [cspe_shoelace, ← Fin.sum_univ_def]
      change cspe_shoelace P' = cspe_shoelace P
      rw [hSumP', hSumP]
      exact Equiv.sum_comp e fP
    · 
      intro _ hTwo
      have hEdgeRot : polyEdgeSet2D P' = polyEdgeSet2D P := by
        have hSegEq : ∀ m : Fin P'.length,
            segment ℝ (P'[m.val]'m.isLt)
              (P'[(m.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) =
            segment ℝ (P[(e m).val]'(e m).isLt)
              (P[((e m).val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
          intro m
          have h1 : P'[m.val]'m.isLt = P[(e m).val]'(e m).isLt := hRotGet m.val m.isLt
          have h2 : P'[(m.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)) =
              P[((e m).val + 1) % M]'(Nat.mod_lt _ hM_pos) := by
            rw [hRotGet _ (Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))]
            exact hGetCongr P _ _ _ _ (hNextMod m)
          rw [h1, h2]
        ext x
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        constructor
        · rintro ⟨m, hx⟩
          rw [hSegEq m] at hx
          exact ⟨e m, hx⟩
        · rintro ⟨k, hx⟩
          refine ⟨e.symm k, ?_⟩
          rw [hSegEq (e.symm k), e.apply_symm_apply]
          exact hx
      have hEarTrans : ∀ k : Fin P'.length,
          cspe_IsBoundedEar P' D k → cspe_IsBoundedEar P D (e k) := by
        intro k hkEar
        have ha_eq : P'[(k.val + P'.length - 1) % P'.length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            P[((e k).val + P.length - 1) % P.length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt (e k).isLt)) := by
          rw [hRotGet _ (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))]
          exact hGetCongr P _ _ _ _ (hPrevMod k)
        have hb_eq : P'[k.val]'k.isLt = P[(e k).val]'(e k).isLt := hRotGet k.val k.isLt
        have hc_eq : P'[(k.val + 1) % P'.length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            P[((e k).val + 1) % P.length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt (e k).isLt)) := by
          rw [hRotGet _ (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))]
          exact hGetCongr P _ _ _ _ (hNextMod k)
        obtain ⟨⟨hDet, hCap⟩, hSubD⟩ := hkEar
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rwa [ha_eq, hb_eq, hc_eq] at hDet
        · rw [← ha_eq, ← hb_eq, ← hc_eq, ← hEdgeRot]
          exact hCap
        · rwa [ha_eq, hb_eq, hc_eq] at hSubD
      change cspe_HasTwoBoundedEars P' D at hTwo
      obtain ⟨k₁, k₂, hne, hadj1, hadj2, hB₁, hB₂⟩ := hTwo
      refine ⟨e k₁, e k₂, ?_, ?_, ?_, hEarTrans k₁ hB₁, hEarTrans k₂ hB₂⟩
      · intro hEq
        exact hne (congrArg Fin.val (e.injective (Fin.ext hEq)))
      · intro hEq
        let k₁_next : Fin P'.length :=
          ⟨(k₁.val + 1) % P'.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)⟩
        have he_next : (e k₁_next).val = ((e k₁).val + 1) % P.length := hNextMod k₁
        have heq_fin : e k₁_next = e k₂ := Fin.ext (he_next.trans hEq)
        have hk_eq : k₁_next.val = k₂.val := congrArg Fin.val (e.injective heq_fin)
        exact hadj1 hk_eq
      · intro hEq
        let k₂_next : Fin P'.length :=
          ⟨(k₂.val + 1) % P'.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)⟩
        have he_next : (e k₂_next).val = ((e k₂).val + 1) % P.length := hNextMod k₂
        have heq_fin : e k₂_next = e k₁ := Fin.ext (he_next.trans hEq)
        have hk_eq : k₂_next.val = k₁.val := congrArg Fin.val (e.injective heq_fin)
        exact hadj2 hk_eq

  · 
    intro Q' d D₁ D₂ hd2 hdM Q₁ Q₂ hSimp
    have h0_M : 0 < Q'.length := by omega
    have hd_M : d < Q'.length := by omega
    have hLen1 : Q₁.length = d + 1 := by
      dsimp only [Q₁, chordPolyLeft]
      rw [List.length_take]
      omega
    have hGet1 : ∀ (k : ℕ) (hk1 : k < Q₁.length) (hk : k < Q'.length),
        Q₁[k]'hk1 = Q'[k]'hk := by
      intro k hk1 _
      dsimp only [Q₁, chordPolyLeft]
      exact List.getElem_take
    obtain ⟨hLen2_raw, hGet2_0_raw, hGet2_pos_raw⟩ := hChordRightProps Q' d h0_M hd_M
    have hLen2 : Q₂.length = (Q'.length - d) + 1 := hLen2_raw
    have hGet2_0 : ∀ h0₂ : 0 < Q₂.length, Q₂[0]'h0₂ = Q'[0]'h0_M := hGet2_0_raw
    have hGet2_pos : ∀ (t : ℕ), 1 ≤ t →
        ∀ (ht2 : t < Q₂.length) (hdt : d + t - 1 < Q'.length),
          Q₂[t]'ht2 = Q'[d + t - 1]'hdt := hGet2_pos_raw

    refine ⟨?_, ?_⟩
    · 
      let q₀ := Q'[0]'h0_M
      let q_d := Q'[d]'hd_M
      have hSplitQ' : cspe_shoelace Q' =
          (∑ i ∈ Finset.range d, shoeTerm Q' i) +
          (∑ j ∈ Finset.range (Q'.length - d), shoeTerm Q' (d + j)) := by
        calc cspe_shoelace Q'
            = ∑ k ∈ Finset.range Q'.length, shoeTerm Q' k := hShoeRange Q'
          _ = ∑ k ∈ Finset.range (d + (Q'.length - d)), shoeTerm Q' k := by
              have hEqLen : Q'.length = d + (Q'.length - d) := by omega
              exact congrArg (fun n => ∑ k ∈ Finset.range n, shoeTerm Q' k) hEqLen
          _ = (∑ i ∈ Finset.range d, shoeTerm Q' i) +
              (∑ j ∈ Finset.range (Q'.length - d), shoeTerm Q' (d + j)) :=
              Finset.sum_range_add (shoeTerm Q') d (Q'.length - d)
      have hEvalQ₁ : cspe_shoelace Q₁ =
          (∑ i ∈ Finset.range d, shoeTerm Q' i) + det2D q_d q₀ := by
        rw [hShoeRange Q₁, hLen1, Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl ?_
          intro i hi_mem
          have hi : i < d := Finset.mem_range.mp hi_mem
          have hi1 : i < Q₁.length := by omega
          have hiM : i < Q'.length := by omega
          dsimp only [shoeTerm]
          rw [dite_eq_left hi1, dite_eq_left hiM]
          have hv1 : Q₁[i]'hi1 = Q'[i]'hiM := hGet1 i hi1 hiM
          have hv2 : Q₁[(i + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi1)) =
              Q'[(i + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiM)) := by
            have hm1 : (i + 1) % Q₁.length = i + 1 := Nat.mod_eq_of_lt (by omega)
            have hmM : (i + 1) % Q'.length = i + 1 := Nat.mod_eq_of_lt (by omega)
            have h1 : Q₁[(i + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi1)) =
                Q₁[i + 1]'(by omega) := hGetCongr Q₁ _ _ _ _ hm1
            have h2 : Q'[(i + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiM)) =
                Q'[i + 1]'(by omega) := hGetCongr Q' _ _ _ _ hmM
            rw [h1, h2]
            exact hGet1 (i + 1) (by omega) (by omega)
          rw [hv1, hv2]
        · have hd1 : d < Q₁.length := by omega
          dsimp only [shoeTerm]
          rw [dite_eq_left hd1]
          have hv1 : Q₁[d]'hd1 = q_d := hGet1 d hd1 hd_M
          have hm0 : (d + 1) % Q₁.length = 0 := by rw [hLen1, Nat.mod_self]
          have hv2 : Q₁[(d + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hd1)) = q₀ := by
            rw [hGetCongr Q₁ _ 0 _ (by omega) hm0]
            exact hGet1 0 (by omega) h0_M
          rw [hv1, hv2]
      have hEvalQ₂ : cspe_shoelace Q₂ =
          (∑ j ∈ Finset.range (Q'.length - d), shoeTerm Q' (d + j)) + det2D q₀ q_d := by
        rw [hShoeRange Q₂, hLen2, Finset.sum_range_succ']
        congr 1
        · refine Finset.sum_congr rfl ?_
          intro j hj_mem
          have hj : j < Q'.length - d := Finset.mem_range.mp hj_mem
          have hj1 : j + 1 < Q₂.length := by omega
          have hdj : d + j < Q'.length := by omega
          dsimp only [shoeTerm]
          rw [dite_eq_left hj1, dite_eq_left hdj]
          have hv1 : Q₂[j + 1]'hj1 = Q'[d + j]'hdj := by
            rw [hGet2_pos (j + 1) (by omega) hj1 (by omega)]
            exact hGetCongr Q' _ _ _ _ (by omega)
          have hv2 : Q₂[(j + 1 + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj1)) =
              Q'[(d + j + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hdj)) := by
            by_cases hlt : j + 1 < Q'.length - d
            · have hm2 : (j + 1 + 1) % Q₂.length = j + 2 := Nat.mod_eq_of_lt (by omega)
              have hmM : (d + j + 1) % Q'.length = d + j + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hGetCongr Q₂ _ (j + 2) _ (by omega) hm2,
                  hGetCongr Q' _ (d + j + 1) _ (by omega) hmM,
                  hGet2_pos (j + 2) (by omega) (by omega) (by omega)]
              exact hGetCongr Q' _ _ _ _ (by omega)
            · have hj_end : j + 1 + 1 = Q₂.length := by omega
              have hm2 : (j + 1 + 1) % Q₂.length = 0 := by rw [hj_end, Nat.mod_self]
              have hmM : (d + j + 1) % Q'.length = 0 := by
                rw [show d + j + 1 = Q'.length by omega, Nat.mod_self]
              rw [hGetCongr Q₂ _ 0 _ (by omega) hm2,
                  hGetCongr Q' _ 0 _ h0_M hmM,
                  hGet2_0 (by omega)]
          rw [hv1, hv2]
        · have h0₂ : 0 < Q₂.length := by omega
          dsimp only [shoeTerm]
          rw [dite_eq_left h0₂]
          have hv1 : Q₂[0]'h0₂ = q₀ := hGet2_0 h0₂
          have hm1 : (0 + 1) % Q₂.length = 1 := Nat.mod_eq_of_lt (by omega)
          have hv2 : Q₂[(0 + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h0₂)) = q_d := by
            rw [hGetCongr Q₂ _ 1 _ (by omega) hm1,
                hGet2_pos 1 (by omega) (by omega) (by omega)]
            exact hGetCongr Q' _ _ _ _ (by omega)
          rw [hv1, hv2]
      have hSkew : det2D q_d q₀ + det2D q₀ q_d = 0 := by
        dsimp only [det2D]
        ring
      linarith

    · 
      intro h0 hd q₀ q_d hDisj hSub1 hSub2 hInter hBase1 hEars1 hBase2 hEars2
      have hMemQ1OrQ2 : ∀ p ∈ polyEdgeSet2D Q',
          p ∈ polyEdgeSet2D Q₁ ∨ p ∈ polyEdgeSet2D Q₂ := by
        intro p hp
        simp only [polyEdgeSet2D, Set.mem_iUnion] at hp
        rcases hp with ⟨j, hp_seg⟩
        by_cases hj : j.val < d
        · left
          simp only [polyEdgeSet2D, Set.mem_iUnion]
          have hj1 : j.val < Q₁.length := by omega
          refine ⟨⟨j.val, hj1⟩, ?_⟩
          have hv1 : Q₁[j.val]'hj1 = Q'[j.val]'j.isLt := hGet1 j.val hj1 j.isLt
          have hm1 : (j.val + 1) % Q₁.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hmM : (j.val + 1) % Q'.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hv2 : Q₁[(j.val + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj1)) =
              Q'[(j.val + 1) % Q'.length]'(Nat.mod_lt _ h0) := by
            rw [hGetCongr Q₁ _ (j.val + 1) _ (by omega) hm1,
                hGetCongr Q' _ (j.val + 1) _ (by omega) hmM]
            exact hGet1 (j.val + 1) (by omega) (by omega)
          rwa [hv1, hv2]
        · right
          simp only [polyEdgeSet2D, Set.mem_iUnion]
          let t := j.val - d + 1
          have ht_ge1 : 1 ≤ t := by dsimp [t]; omega
          have ht2 : t < Q₂.length := by have := j.isLt; dsimp [t]; omega
          refine ⟨⟨t, ht2⟩, ?_⟩
          have hv1 : Q₂[t]'ht2 = Q'[j.val]'j.isLt := by
            rw [hGet2_pos t ht_ge1 ht2 (by have := j.isLt; dsimp [t]; omega)]
            exact hGetCongr Q' _ _ _ _ (by dsimp [t]; omega)
          have hv2 : Q₂[(t + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ht2)) =
              Q'[(j.val + 1) % Q'.length]'(Nat.mod_lt _ h0) := by
            by_cases hj_lt : j.val + 1 < Q'.length
            · have hm2 : (t + 1) % Q₂.length = t + 1 :=
                Nat.mod_eq_of_lt (by dsimp [t]; omega)
              have hmM : (j.val + 1) % Q'.length = j.val + 1 := Nat.mod_eq_of_lt hj_lt
              rw [hGetCongr Q₂ _ (t + 1) _ (by dsimp [t]; omega) hm2,
                  hGetCongr Q' _ (j.val + 1) _ hj_lt hmM,
                  hGet2_pos (t + 1) (by dsimp [t]; omega) (by dsimp [t]; omega)
                    (by dsimp [t]; omega)]
              exact hGetCongr Q' _ _ _ _ (by dsimp [t]; omega)
            · have hj_end : j.val + 1 = Q'.length := by have := j.isLt; omega
              have ht_end : t + 1 = Q₂.length := by dsimp [t]; omega
              have hm2 : (t + 1) % Q₂.length = 0 := by rw [ht_end, Nat.mod_self]
              have hmM : (j.val + 1) % Q'.length = 0 := by rw [hj_end, Nat.mod_self]
              rw [hGetCongr Q₂ _ 0 _ (by omega) hm2,
                  hGetCongr Q' _ 0 _ h0 hmM,
                  hGet2_0 (by omega)]
          rwa [hv1, hv2]
      have hChordEndpts : ∀ p : ℝ × ℝ,
          p ∈ segment ℝ q₀ q_d → p ∈ polyEdgeSet2D Q' → p = q₀ ∨ p = q_d := by
        intro p hp_seg hp_edge
        rw [← insert_endpoints_openSegment ℝ q₀ q_d] at hp_seg
        rcases hp_seg with rfl | rfl | hp_open
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (Set.disjoint_left.mp hDisj hp_open hp_edge)
      have hChordInQ₁ : segment ℝ q₀ q_d ⊆ polyEdgeSet2D Q₁ := by
        intro p hp
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        have hd1 : d < Q₁.length := by omega
        refine ⟨⟨d, hd1⟩, ?_⟩
        have hv1 : Q₁[d]'hd1 = q_d := hGet1 d hd1 hd
        have hm0 : (d + 1) % Q₁.length = 0 := by rw [hLen1, Nat.mod_self]
        have hv2 : Q₁[(d + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hd1)) = q₀ := by
          rw [hGetCongr Q₁ _ 0 _ (by omega) hm0]
          exact hGet1 0 (by omega) h0
        rw [hv1, hv2, segment_symm ℝ q_d q₀]
        exact hp
      have hChordInQ₂ : segment ℝ q₀ q_d ⊆ polyEdgeSet2D Q₂ := by
        intro p hp
        simp only [polyEdgeSet2D, Set.mem_iUnion]
        have h0₂ : 0 < Q₂.length := by omega
        refine ⟨⟨0, h0₂⟩, ?_⟩
        have hv1 : Q₂[0]'h0₂ = q₀ := hGet2_0 h0₂
        have hm1 : (0 + 1) % Q₂.length = 1 := Nat.mod_eq_of_lt (by omega)
        have hv2 : Q₂[(0 + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h0₂)) = q_d := by
          rw [hGetCongr Q₂ _ 1 _ (by omega) hm1,
              hGet2_pos 1 (by omega) (by omega) (by omega)]
          exact hGetCongr Q' _ _ _ _ (by omega)
        rwa [hv1, hv2]

      
      have hLeftEar : ∃ k_L : Fin Q'.length,
          1 ≤ k_L.val ∧ k_L.val ≤ d - 1 ∧ cspe_IsBoundedEar Q' (D₁ ∪ D₂) k_L := by
        by_cases hd_eq2 : d = 2
        · 
          let k_L : Fin Q'.length := ⟨1, by omega⟩
          refine ⟨k_L, le_rfl, by dsimp [k_L]; omega, ?_⟩
          have h3_1 : Q₁.length = 3 := by omega
          have h0₁ : 0 < Q₁.length := by omega
          have h1₁ : 1 < Q₁.length := by omega
          have h2₁ : 2 < Q₁.length := by omega
          obtain ⟨hDet1, hHull1⟩ := hBase1 h3_1 h0₁ h1₁ h2₁
          let a := Q'[(k_L.val + Q'.length - 1) % Q'.length]'(Nat.mod_lt _ h0)
          let b := Q'[k_L.val]'k_L.isLt
          let c := Q'[(k_L.val + 1) % Q'.length]'(Nat.mod_lt _ h0)
          have ha_q0 : a = q₀ := by
            dsimp only [a, k_L, q₀]
            refine hGetCongr Q' _ _ _ _ ?_
            rw [show 1 + Q'.length - 1 = Q'.length by omega, Nat.mod_self]
          have hc_qd : c = q_d := by
            dsimp only [c, k_L, q_d]
            refine hGetCongr Q' _ _ _ _ ?_
            have hmod : (1 + 1) % Q'.length = 2 := Nat.mod_eq_of_lt (by omega)
            omega
          have hQ1_0 : Q₁[0]'h0₁ = a := (hGet1 0 h0₁ h0).trans ha_q0.symm
          have hQ1_1 : Q₁[1]'h1₁ = b := hGet1 1 h1₁ k_L.isLt
          have hQ1_2 : Q₁[2]'h2₁ = c := by
            rw [hGet1 2 h2₁ (by omega), hc_qd]
            exact hGetCongr Q' _ _ _ _ hd_eq2.symm
          rw [hQ1_0, hQ1_1, hQ1_2] at hDet1 hHull1
          refine ⟨⟨hDet1, ?_⟩, Set.Subset.trans hHull1 Set.subset_union_left⟩
          apply Set.Subset.antisymm
          · rintro p ⟨hp_hull, hp_edge⟩
            rcases hMemQ1OrQ2 p hp_edge with hp1 | hp2
            · simp only [polyEdgeSet2D, Set.mem_iUnion] at hp1
              rcases hp1 with ⟨idx, hp_seg⟩
              have hidx : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 := by
                have := idx.isLt; omega
              rcases hidx with h_i0 | h_i1 | h_i2
              · left
                have hm : (idx.val + 1) % Q₁.length = 1 := by
                  rw [h_i0, h3_1]
                rwa [hGetCongr Q₁ _ 0 _ h0₁ h_i0,
                     hGetCongr Q₁ _ 1 _ h1₁ hm,
                     hQ1_0, hQ1_1] at hp_seg
              · right
                have hm : (idx.val + 1) % Q₁.length = 2 := by
                  rw [h_i1, h3_1]
                rwa [hGetCongr Q₁ _ 1 _ h1₁ h_i1,
                     hGetCongr Q₁ _ 2 _ h2₁ hm,
                     hQ1_1, hQ1_2] at hp_seg
              · have hm : (idx.val + 1) % Q₁.length = 0 := by
                  rw [h_i2, h3_1]
                rw [hGetCongr Q₁ _ 2 _ h2₁ h_i2,
                    hGetCongr Q₁ _ 0 _ h0₁ hm,
                    hQ1_2, hQ1_0, hc_qd, ha_q0, segment_symm ℝ q_d q₀] at hp_seg
                rcases hChordEndpts p hp_seg hp_edge with rfl | rfl
                · exact Or.inl (ha_q0 ▸ left_mem_segment ℝ a b)
                · exact Or.inr (hc_qd ▸ right_mem_segment ℝ b c)
            · have hp_chord : p ∈ segment ℝ q₀ q_d := by
                rw [← hInter]
                exact ⟨hHull1 hp_hull, hSub2 hp2⟩
              rcases hChordEndpts p hp_chord hp_edge with rfl | rfl
              · exact Or.inl (ha_q0 ▸ left_mem_segment ℝ a b)
              · exact Or.inr (hc_qd ▸ right_mem_segment ℝ b c)
          · intro p hp
            exact ⟨hHullSides a b c hp, hAdjEdgesInPoly Q' k_L hp⟩
        · 
          obtain ⟨r₁, r₂, hr_ne, hr_adj1, hr_adj2, hBr₁, hBr₂⟩ := hEars1 (by omega)
          have hPickL : ∃ r : Fin Q₁.length,
              1 ≤ r.val ∧ r.val ≤ d - 1 ∧ cspe_IsBoundedEar Q₁ D₁ r := by
            by_cases hr1_int : 1 ≤ r₁.val ∧ r₁.val ≤ d - 1
            · exact ⟨r₁, hr1_int.1, hr1_int.2, hBr₁⟩
            · by_cases hr2_int : 1 ≤ r₂.val ∧ r₂.val ≤ d - 1
              · exact ⟨r₂, hr2_int.1, hr2_int.2, hBr₂⟩
              · exfalso
                have hr1_len : r₁.val < d + 1 := by omega
                have hr2_len : r₂.val < d + 1 := by omega
                have hcases : (r₁.val = 0 ∧ r₂.val = d) ∨ (r₁.val = d ∧ r₂.val = 0) := by omega
                rcases hcases with ⟨h10, h2d⟩ | ⟨h1d, h20⟩
                · apply hr_adj2
                  rw [h2d, h10, hLen1, Nat.mod_self]
                · apply hr_adj1
                  rw [h1d, h20, hLen1, Nat.mod_self]
          obtain ⟨r, hr_ge1, hr_led1, hBr⟩ := hPickL
          let k_L : Fin Q'.length := ⟨r.val, by omega⟩
          refine ⟨k_L, hr_ge1, hr_led1, ?_⟩
          let a := Q'[(k_L.val + Q'.length - 1) % Q'.length]'(Nat.mod_lt _ h0)
          let b := Q'[k_L.val]'k_L.isLt
          let c := Q'[(k_L.val + 1) % Q'.length]'(Nat.mod_lt _ h0)
          have ha_eq : Q₁[(r.val + Q₁.length - 1) % Q₁.length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) = a := by
            have hm1 : (r.val + Q₁.length - 1) % Q₁.length = r.val - 1 := by
              rw [show r.val + Q₁.length - 1 = (r.val - 1) + Q₁.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hmM : (k_L.val + Q'.length - 1) % Q'.length = r.val - 1 := by
              dsimp only [k_L]
              rw [show r.val + Q'.length - 1 = (r.val - 1) + Q'.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hGetCongr Q₁ _ (r.val - 1) _ (by omega) hm1, hGet1 (r.val - 1) (by omega) (by omega)]
            exact hGetCongr Q' _ _ _ _ hmM.symm
          have hb_eq : Q₁[r.val]'r.isLt = b := hGet1 r.val r.isLt k_L.isLt
          have hc_eq : Q₁[(r.val + 1) % Q₁.length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) = c := by
            have hm1 : (r.val + 1) % Q₁.length = r.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hmM : (k_L.val + 1) % Q'.length = r.val + 1 :=
              Nat.mod_eq_of_lt (by dsimp [k_L]; omega)
            rw [hGetCongr Q₁ _ (r.val + 1) _ (by omega) hm1, hGet1 (r.val + 1) (by omega) (by omega)]
            exact hGetCongr Q' _ _ _ _ hmM.symm
          obtain ⟨⟨hDet1, hCap1⟩, hHull1⟩ := hBr
          rw [ha_eq, hb_eq, hc_eq] at hDet1 hCap1 hHull1
          refine ⟨⟨hDet1, ?_⟩, Set.Subset.trans hHull1 Set.subset_union_left⟩
          apply Set.Subset.antisymm
          · rintro p ⟨hp_hull, hp_edge⟩
            have hp_in_Q1 : p ∈ polyEdgeSet2D Q₁ := by
              rcases hMemQ1OrQ2 p hp_edge with hp1 | hp2
              · exact hp1
              · apply hChordInQ₁
                rw [← hInter]
                exact ⟨hHull1 hp_hull, hSub2 hp2⟩
            rw [← hCap1]
            exact ⟨hp_hull, hp_in_Q1⟩
          · intro p hp
            exact ⟨hHullSides a b c hp, hAdjEdgesInPoly Q' k_L hp⟩

      
      have hRightEar : ∃ k_R : Fin Q'.length,
          d + 1 ≤ k_R.val ∧ k_R.val ≤ Q'.length - 1 ∧ cspe_IsBoundedEar Q' (D₁ ∪ D₂) k_R := by
        by_cases hd_end : d + 2 = Q'.length
        · 
          let k_R : Fin Q'.length := ⟨Q'.length - 1, by omega⟩
          refine ⟨k_R, by dsimp [k_R]; omega, le_rfl, ?_⟩
          have h3_2 : Q₂.length = 3 := by omega
          have h0₂ : 0 < Q₂.length := by omega
          have h1₂ : 1 < Q₂.length := by omega
          have h2₂ : 2 < Q₂.length := by omega
          obtain ⟨hDet2, hHull2⟩ := hBase2 h3_2 h0₂ h1₂ h2₂
          let a_R := Q'[(k_R.val + Q'.length - 1) % Q'.length]'(Nat.mod_lt _ h0)
          let b_R := Q'[k_R.val]'k_R.isLt
          let c_R := Q'[(k_R.val + 1) % Q'.length]'(Nat.mod_lt _ h0)
          have ha_qd : a_R = q_d := by
            dsimp only [a_R, k_R, q_d]
            refine hGetCongr Q' _ _ _ _ ?_
            rw [show Q'.length - 1 + Q'.length - 1 = d + Q'.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hd]
          have hc_q0 : c_R = q₀ := by
            dsimp only [c_R, k_R, q₀]
            refine hGetCongr Q' _ _ _ _ ?_
            rw [show Q'.length - 1 + 1 = Q'.length by omega, Nat.mod_self]
          have hQ2_0 : Q₂[0]'h0₂ = c_R := (hGet2_0 h0₂).trans hc_q0.symm
          have hQ2_1 : Q₂[1]'h1₂ = a_R := by
            rw [hGet2_pos 1 le_rfl h1₂ (by omega), ha_qd]
            exact hGetCongr Q' _ _ _ _ (by omega)
          have hQ2_2 : Q₂[2]'h2₂ = b_R := by
            rw [hGet2_pos 2 (by omega) h2₂ (by omega)]
            exact hGetCongr Q' _ _ _ _ (by dsimp [k_R]; omega)
          rw [hQ2_0, hQ2_1, hQ2_2] at hDet2 hHull2
          have hDetCyc : det2D (b_R - a_R) (c_R - a_R) = det2D (a_R - c_R) (b_R - c_R) := by
            dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
            ring
          have hHullCyc : triHull2D (a_R, b_R, c_R) = triHull2D (c_R, a_R, b_R) := by
            dsimp only [triHull2D]
            congr 1
            ext z
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto
          have hDetR : det2D (b_R - a_R) (c_R - a_R) ≠ 0 := by rwa [hDetCyc]
          have hHullR : triHull2D (a_R, b_R, c_R) ⊆ D₂ := by rwa [hHullCyc]
          refine ⟨⟨hDetR, ?_⟩, Set.Subset.trans hHullR Set.subset_union_right⟩
          apply Set.Subset.antisymm
          · rintro p ⟨hp_hull, hp_edge⟩
            rcases hMemQ1OrQ2 p hp_edge with hp1 | hp2
            · have hp_chord : p ∈ segment ℝ q₀ q_d := by
                rw [← hInter]
                exact ⟨hSub1 hp1, hHullR hp_hull⟩
              rcases hChordEndpts p hp_chord hp_edge with rfl | rfl
              · exact Or.inr (hc_q0 ▸ right_mem_segment ℝ b_R c_R)
              · exact Or.inl (ha_qd ▸ left_mem_segment ℝ a_R b_R)
            · simp only [polyEdgeSet2D, Set.mem_iUnion] at hp2
              rcases hp2 with ⟨idx, hp_seg⟩
              have hidx : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 := by
                have := idx.isLt; omega
              rcases hidx with h_i0 | h_i1 | h_i2
              · have hm : (idx.val + 1) % Q₂.length = 1 := by
                  rw [h_i0, h3_2]
                rw [hGetCongr Q₂ _ 0 _ h0₂ h_i0,
                    hGetCongr Q₂ _ 1 _ h1₂ hm,
                    hQ2_0, hQ2_1, hc_q0, ha_qd] at hp_seg
                rcases hChordEndpts p hp_seg hp_edge with rfl | rfl
                · exact Or.inr (hc_q0 ▸ right_mem_segment ℝ b_R c_R)
                · exact Or.inl (ha_qd ▸ left_mem_segment ℝ a_R b_R)
              · left
                have hm : (idx.val + 1) % Q₂.length = 2 := by
                  rw [h_i1, h3_2]
                rwa [hGetCongr Q₂ _ 1 _ h1₂ h_i1,
                     hGetCongr Q₂ _ 2 _ h2₂ hm,
                     hQ2_1, hQ2_2] at hp_seg
              · right
                have hm : (idx.val + 1) % Q₂.length = 0 := by
                  rw [h_i2, h3_2]
                rwa [hGetCongr Q₂ _ 2 _ h2₂ h_i2,
                     hGetCongr Q₂ _ 0 _ h0₂ hm,
                     hQ2_2, hQ2_0] at hp_seg
          · intro p hp
            exact ⟨hHullSides a_R b_R c_R hp, hAdjEdgesInPoly Q' k_R hp⟩
        · 
          have hLen2_4 : 4 ≤ Q₂.length := by omega
          obtain ⟨s₁, s₂, hs_ne, hs_adj1, hs_adj2, hBs₁, hBs₂⟩ := hEars2 hLen2_4
          have hPickR : ∃ s : Fin Q₂.length,
              2 ≤ s.val ∧ s.val ≤ Q'.length - d ∧ cspe_IsBoundedEar Q₂ D₂ s := by
            by_cases hs1_ge2 : 2 ≤ s₁.val
            · exact ⟨s₁, hs1_ge2, by have := s₁.isLt; omega, hBs₁⟩
            · by_cases hs2_ge2 : 2 ≤ s₂.val
              · exact ⟨s₂, hs2_ge2, by have := s₂.isLt; omega, hBs₂⟩
              · exfalso
                have hcases : (s₁.val = 0 ∧ s₂.val = 1) ∨ (s₁.val = 1 ∧ s₂.val = 0) := by omega
                rcases hcases with ⟨h10, h21⟩ | ⟨h11, h20⟩
                · apply hs_adj1
                  rw [h10, h21]
                  exact Nat.mod_eq_of_lt (by omega)
                · apply hs_adj2
                  rw [h20, h11]
                  exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨s, hs_ge2, hs_le, hBs⟩ := hPickR
          let k_R : Fin Q'.length := ⟨d + s.val - 1, by omega⟩
          refine ⟨k_R, by dsimp [k_R]; omega, by dsimp [k_R]; omega, ?_⟩
          let a_R := Q'[(k_R.val + Q'.length - 1) % Q'.length]'(Nat.mod_lt _ h0)
          let b_R := Q'[k_R.val]'k_R.isLt
          let c_R := Q'[(k_R.val + 1) % Q'.length]'(Nat.mod_lt _ h0)
          have ha_eq : Q₂[(s.val + Q₂.length - 1) % Q₂.length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)) = a_R := by
            have hm2 : (s.val + Q₂.length - 1) % Q₂.length = s.val - 1 := by
              rw [show s.val + Q₂.length - 1 = (s.val - 1) + Q₂.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hmM : (k_R.val + Q'.length - 1) % Q'.length = d + s.val - 2 := by
              dsimp only [k_R]
              rw [show d + s.val - 1 + Q'.length - 1 = (d + s.val - 2) + Q'.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hGetCongr Q₂ _ (s.val - 1) _ (by omega) hm2,
                hGet2_pos (s.val - 1) (by omega) (by omega) (by omega)]
            exact hGetCongr Q' _ _ _ _ (by omega)
          have hb_eq : Q₂[s.val]'s.isLt = b_R :=
            hGet2_pos s.val (by omega) s.isLt (by omega)
          have hc_eq : Q₂[(s.val + 1) % Q₂.length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)) = c_R := by
            by_cases hs_lt : s.val < Q'.length - d
            · have hm2 : (s.val + 1) % Q₂.length = s.val + 1 :=
                Nat.mod_eq_of_lt (by omega)
              have hmM : (k_R.val + 1) % Q'.length = d + s.val := by
                dsimp only [k_R]
                rw [show d + s.val - 1 + 1 = d + s.val by omega, Nat.mod_eq_of_lt (by omega)]
              rw [hGetCongr Q₂ _ (s.val + 1) _ (by omega) hm2,
                  hGet2_pos (s.val + 1) (by omega) (by omega) (by omega)]
              exact hGetCongr Q' _ _ _ _ (by omega)
            · have hs1_eq : s.val + 1 = Q₂.length := by omega
              have hm2 : (s.val + 1) % Q₂.length = 0 := by
                rw [hs1_eq, Nat.mod_self]
              have hmM : (k_R.val + 1) % Q'.length = 0 := by
                dsimp only [k_R]
                rw [show d + s.val - 1 + 1 = Q'.length by omega, Nat.mod_self]
              rw [hGetCongr Q₂ _ 0 _ (by omega) hm2, hGet2_0 (by omega)]
              exact hGetCongr Q' _ _ _ _ hmM.symm
          obtain ⟨⟨hDet2, hCap2⟩, hHull2⟩ := hBs
          rw [ha_eq, hb_eq, hc_eq] at hDet2 hCap2 hHull2
          refine ⟨⟨hDet2, ?_⟩, Set.Subset.trans hHull2 Set.subset_union_right⟩
          apply Set.Subset.antisymm
          · rintro p ⟨hp_hull, hp_edge⟩
            have hp_in_Q2 : p ∈ polyEdgeSet2D Q₂ := by
              rcases hMemQ1OrQ2 p hp_edge with hp1 | hp2
              · apply hChordInQ₂
                rw [← hInter]
                exact ⟨hSub1 hp1, hHull2 hp_hull⟩
              · exact hp2
            rw [← hCap2]
            exact ⟨hp_hull, hp_in_Q2⟩
          · intro p hp
            exact ⟨hHullSides a_R b_R c_R hp, hAdjEdgesInPoly Q' k_R hp⟩

      obtain ⟨k_L, hkL_lo, hkL_hi, hBL⟩ := hLeftEar
      obtain ⟨k_R, hkR_lo, hkR_hi, hBR⟩ := hRightEar
      refine ⟨k_L, k_R, by omega, ?_, ?_, hBL, hBR⟩
      · have hm : (k_L.val + 1) % Q'.length = k_L.val + 1 := Nat.mod_eq_of_lt (by omega)
        omega
      · by_cases hkR_lt : k_R.val + 1 < Q'.length
        · have hm : (k_R.val + 1) % Q'.length = k_R.val + 1 := Nat.mod_eq_of_lt hkR_lt
          omega
        · have hm : (k_R.val + 1) % Q'.length = 0 := by
            rw [show k_R.val + 1 = Q'.length by omega, Nat.mod_self]
          omega

  · 
    intro hWind P tris hSimple hLen4 hPT hEars
    let m := P.length
    have hm_pos : 0 < m := by dsimp [m]; omega
    let D_P : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
    obtain ⟨i₁, i₂, hne, _, _, hB₁, hB₂⟩ := hEars
    have hPickNonRoot : ∃ w : Fin P.length, 0 < w.val ∧ cspe_IsBoundedEar P D_P w := by
      by_cases hpos : 0 < i₁.val
      · exact ⟨i₁, hpos, hB₁⟩
      · exact ⟨i₂, by omega, hB₂⟩
    obtain ⟨w, hw_pos, hBw⟩ := hPickNonRoot
    let a := P[(w.val + m - 1) % m]'(Nat.mod_lt _ hm_pos)
    let b := P[w.val]'w.isLt
    let c := P[(w.val + 1) % m]'(Nat.mod_lt _ hm_pos)
    obtain ⟨hEar, hHullSub⟩ := hBw
    have hDetNe : det2D (b - a) (c - a) ≠ 0 := hEar.1
    rcases lt_or_gt_of_ne hDetNe with hDetNeg | hDetPos
    · 
      exfalso
      let u := b - a
      let v := c - a
      let Δ := det2D u v
      have hΔ_neg : Δ < 0 := hDetNeg
      have hΔ_ne : Δ ≠ 0 := ne_of_lt hΔ_neg
      have hNegΔ_pos : 0 < -Δ := by linarith
      have hu_sq_pos : 0 < u.1 ^ 2 + u.2 ^ 2 := by
        by_contra h_not
        have h_le : u.1 ^ 2 + u.2 ^ 2 ≤ 0 := not_lt.mp h_not
        have hu1_sq : u.1 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg u.2]) (sq_nonneg u.1)
        have hu2_sq : u.2 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg u.1]) (sq_nonneg u.2)
        have hu1 : u.1 = 0 := sq_eq_zero_iff.mp hu1_sq
        have hu2 : u.2 = 0 := sq_eq_zero_iff.mp hu2_sq
        have hΔ0 : Δ = 0 := by
          dsimp only [Δ, det2D]
          rw [hu1, hu2]
          ring
        linarith
      let i_prev : Fin P.length := ⟨w.val - 1, by omega⟩
      have hi_prev_a : P[i_prev.val]'i_prev.isLt = a := by
        dsimp only [a, i_prev, m]
        refine hGetCongr P _ _ _ _ ?_
        have hmod : (w.val + P.length - 1) % P.length = w.val - 1 := by
          rw [show w.val + P.length - 1 = (w.val - 1) + P.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact hmod.symm
      have hi_prev_b : P[(i_prev.val + 1) % P.length]'(Nat.mod_lt _ hm_pos) = b := by
        dsimp only [b, i_prev]
        refine hGetCongr P _ _ _ _ ?_
        rw [show w.val - 1 + 1 = w.val by omega]
        exact Nat.mod_eq_of_lt w.isLt
      obtain ⟨δ₀, hδ₀_pos, hJump⟩ := hWind.2.2.2.1 P hSimple i_prev
      rw [hi_prev_a, hi_prev_b] at hJump
      let mid := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
      let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
      let t_dot : ℝ := u.1 * v.1 + u.2 * v.2
      let S : ℝ := (u.1 ^ 2 + u.2 ^ 2) + t_dot ^ 2 + 1
      have hS_ge1 : 1 ≤ S := by
        dsimp only [S]
        nlinarith [sq_nonneg u.1, sq_nonneg u.2, sq_nonneg t_dot]
      have h8S_pos : 0 < 8 * S := by linarith
      let δ : ℝ := min (δ₀ / 2) ((-Δ) / (8 * S))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hNegΔ_pos h8S_pos)
      have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hδ_S : 8 * δ * S ≤ -Δ := by
        have hle : δ ≤ (-Δ) / (8 * S) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt h8S_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt h8S_pos)] at hmul
        linarith
      obtain ⟨_, hp_minus_not_edge, hw_diff⟩ := hJump δ hδ_pos hδ_lt
      let p_plus := mid + δ • nL
      let p_minus := mid - δ • nL
      have hBin : ∀ x : ℝ × ℝ, wRay P x = 0 ∨ wRay P x = 1 := hPT.2.2.2.2.2 rfl
      have hw_minus_zero : wRay P p_minus = 0 := by
        have hbp := hBin p_plus
        have hbm := hBin p_minus
        change wRay P p_plus - wRay P p_minus = 1 at hw_diff
        rcases hbp with h1 | h1 <;> rcases hbm with h2 | h2 <;> omega
      let β : ℝ := (-δ * (u.1 ^ 2 + u.2 ^ 2)) / Δ
      let α : ℝ := 1 / 2 + (δ * t_dot) / Δ
      let γ : ℝ := 1 - α - β
      have hβ_mul : β * (-Δ) = δ * (u.1 ^ 2 + u.2 ^ 2) := by
        dsimp only [β]
        field_simp [hΔ_ne]
      have hβ_pos : 0 < β := by
        have hprod_pos : 0 < β * (-Δ) := by
          rw [hβ_mul]
          exact mul_pos hδ_pos hu_sq_pos
        nlinarith
      have hβ_le : β ≤ 1 / 8 := by
        have hu_le_S : u.1 ^ 2 + u.2 ^ 2 ≤ S := by
          dsimp only [S]
          nlinarith [sq_nonneg t_dot]
        have h1 : δ * (u.1 ^ 2 + u.2 ^ 2) ≤ δ * S :=
          mul_le_mul_of_nonneg_left hu_le_S (le_of_lt hδ_pos)
        nlinarith
      have hα_mul : (α - 1 / 2) * (-Δ) = -(δ * t_dot) := by
        dsimp only [α]
        field_simp [hΔ_ne]
        ring
      have ht_hi : t_dot ≤ S := by
        dsimp only [S]
        nlinarith [sq_nonneg (t_dot - 1 / 2), sq_nonneg u.1, sq_nonneg u.2]
      have ht_lo : -S ≤ t_dot := by
        dsimp only [S]
        nlinarith [sq_nonneg (t_dot + 1 / 2), sq_nonneg u.1, sq_nonneg u.2]
      have hδt_hi : δ * t_dot ≤ δ * S :=
        mul_le_mul_of_nonneg_left ht_hi (le_of_lt hδ_pos)
      have hδt_lo : -(δ * S) ≤ δ * t_dot := by
        have h := mul_le_mul_of_nonneg_left ht_lo (le_of_lt hδ_pos)
        linarith
      have hα_lo : 3 / 8 ≤ α := by nlinarith
      have hα_hi : α ≤ 5 / 8 := by nlinarith
      have hα_pos : 0 < α := by linarith
      have hγ_pos : 0 < γ := by
        dsimp only [γ]
        linarith
      have hβ_Δ : β * Δ = -δ * (u.1 ^ 2 + u.2 ^ 2) := div_mul_cancel₀ _ hΔ_ne
      have hα_Δ : α * Δ = (1 / 2) * Δ + δ * t_dot := by
        dsimp only [α]
        rw [add_mul, div_mul_cancel₀ _ hΔ_ne]
      have hγ_Δ : γ * Δ = Δ - α * Δ - β * Δ := by
        dsimp only [γ]
        ring
      have hp_comb : p_minus = γ • a + α • b + β • c := by
        ext
        · apply mul_right_cancel₀ hΔ_ne
          change ((1 / 2 : ℝ) * a.1 + (1 / 2 : ℝ) * b.1 - δ * -(b.2 - a.2)) * Δ =
            (γ * a.1 + α * b.1 + β * c.1) * Δ
          calc ((1 / 2 : ℝ) * a.1 + (1 / 2 : ℝ) * b.1 - δ * -(b.2 - a.2)) * Δ
              = γ * Δ * a.1 + α * Δ * b.1 + β * Δ * c.1 := by
                  rw [hγ_Δ, hα_Δ, hβ_Δ]
                  dsimp only [t_dot, Δ, det2D, u, v, Prod.fst_sub, Prod.snd_sub]
                  ring
            _ = (γ * a.1 + α * b.1 + β * c.1) * Δ := by ring
        · apply mul_right_cancel₀ hΔ_ne
          change ((1 / 2 : ℝ) * a.2 + (1 / 2 : ℝ) * b.2 - δ * (b.1 - a.1)) * Δ =
            (γ * a.2 + α * b.2 + β * c.2) * Δ
          calc ((1 / 2 : ℝ) * a.2 + (1 / 2 : ℝ) * b.2 - δ * (b.1 - a.1)) * Δ
              = γ * Δ * a.2 + α * Δ * b.2 + β * Δ * c.2 := by
                  rw [hγ_Δ, hα_Δ, hβ_Δ]
                  dsimp only [t_dot, Δ, det2D, u, v, Prod.fst_sub, Prod.snd_sub]
                  ring
            _ = (γ * a.2 + α * b.2 + β * c.2) * Δ := by ring
      have hp_hull : p_minus ∈ triHull2D (a, b, c) := by
        have hConv : Convex ℝ (triHull2D (a, b, c)) := convex_convexHull ℝ _
        have ha_mem : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hb_mem : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hc_mem : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        let s : ℝ := α + β
        have hs_pos : 0 < s := by dsimp [s]; linarith
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        let q : ℝ × ℝ := (α / s) • b + (β / s) • c
        have hq_mem : q ∈ triHull2D (a, b, c) :=
          hConv hb_mem hc_mem (div_nonneg (le_of_lt hα_pos) (le_of_lt hs_pos))
            (div_nonneg (le_of_lt hβ_pos) (le_of_lt hs_pos))
            (by dsimp [s]; rw [← add_div, div_self hs_ne])
        have hcomb2 : γ • a + s • q = p_minus := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne, ← add_assoc, ← hp_comb]
        rw [← hcomb2]
        exact hConv ha_mem hq_mem (le_of_lt hγ_pos) (le_of_lt hs_pos) (by dsimp [γ, s]; ring)
      have hp_DP : p_minus ∈ D_P := hHullSub hp_hull
      have hw_minus_one : wRay P p_minus = 1 :=
        ((hPT.2.2.2.2.1 p_minus hp_minus_not_edge).1).mp hp_DP
      omega
    · 
      exact ⟨w, hw_pos, hEar, hDetPos⟩


theorem nonroot_ear_erase_and_conforming_tri_step (hWind : WindingEngineSpec)
    (P : List (ℝ × ℝ)) (w : Fin P.length)
    (hSimple : IsSimplePoly2D P) (hLen4 : 4 ≤ P.length)
    (hBinP : ∀ x : ℝ × ℝ, wRay P x = 0 ∨ wRay P x = 1)
    (hw_pos : 0 < w.val) (hEar : IsStrictEmptyEarSq4 P w) :
    let hn : 0 < P.length := Nat.zero_lt_of_lt w.isLt
    let a := P[(w.val + P.length - 1) % P.length]'(Nat.mod_lt _ hn)
    let b := P[w.val]'w.isLt
    let c := P[(w.val + 1) % P.length]'(Nat.mod_lt _ hn)
    let P' := P.eraseIdx w.val
    0 < det2D (b - a) (c - a) →
    IsSimplePoly2D P' ∧
    (∃ x_pos : ℝ × ℝ, x_pos ∉ polyEdgeSet2D P' ∧ wRay P' x_pos = 1) ∧
    (∀ tris' : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      PolyTriangulationData P' 1 tris' →
      IsConforming2DTriList tris' →
      (∃ t_star ∈ tris',
        a ∈ ({t_star.1, t_star.2.1, t_star.2.2} : Set (ℝ × ℝ)) ∧
        c ∈ ({t_star.1, t_star.2.1, t_star.2.2} : Set (ℝ × ℝ))) →
      PolyTriangulationData P 1 ((a, b, c) :: tris') ∧
      IsConforming2DTriList ((a, b, c) :: tris')) :=
by
  intro hn a b c P' hDetPos
  have hEarInter : triHull2D (a, b, c) ∩ polyEdgeSet2D P = segment ℝ a b ∪ segment ℝ b c := hEar.2
  obtain ⟨hBallConst, hRotProps, hChordSplit⟩ := simple_poly_rot_and_head_chord_split hWind
  obtain ⟨hBaseTri, hMergeTri, hRotTri⟩ := base_merge_and_rotate_poly_triangulation hWind

  
  
  
  have hm' : P'.length + 1 = P.length := List.length_eraseIdx_add_one w.isLt
  have hLenP'3 : 3 ≤ P'.length := by omega
  let u : ℕ := w.val - 1
  have huP : u < P.length := by omega
  have huP' : u < P'.length := by omega
  let Q' : List (ℝ × ℝ) := rotList2D P u

  have hGetCongr : ∀ (L : List (ℝ × ℝ)) (k₁ k₂ : ℕ) (h₁ : k₁ < L.length) (h₂ : k₂ < L.length),
      k₁ = k₂ → L[k₁]'h₁ = L[k₂]'h₂ := by
    intro L k₁ k₂ h₁ h₂ hk
    subst hk
    rfl

  have hRotLen : ∀ (L : List (ℝ × ℝ)) (v : ℕ), v < L.length → (rotList2D L v).length = L.length :=
    fun L v hv => (hRotProps L v hv).1

  have hRotGet : ∀ (L : List (ℝ × ℝ)) (v : ℕ) (hv : v < L.length) (i : ℕ)
      (hi : i < (rotList2D L v).length),
      (rotList2D L v)[i]'hi = L[(v + i) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hv)) := by
    intro L v hv i hi
    have hiL : i < L.length := by rw [hRotLen L v hv] at hi; exact hi
    have hi' : i < (L.drop v ++ L.take v).length := hi
    change (L.drop v ++ L.take v)[i]'hi' = L[(v + i) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hv))
    by_cases hlt : i < (L.drop v).length
    · have hlt' : v + i < L.length := by rw [List.length_drop] at hlt; omega
      rw [List.getElem_append_left hlt, List.getElem_drop]
      refine hGetCongr L _ _ _ _ ?_
      rw [Nat.mod_eq_of_lt hlt']
    · have hge : (L.drop v).length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge, List.getElem_take]
      refine hGetCongr L _ _ _ _ ?_
      have hdrop : (L.drop v).length = L.length - v := List.length_drop
      have hsub_lt : i - (L.drop v).length < L.length := by omega
      have hsum : v + i = (i - (L.drop v).length) + L.length := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]

  have hLenQ' : Q'.length = P.length := hRotLen P u huP
  have h0Q' : 0 < Q'.length := by omega
  have h1Q' : 1 < Q'.length := by omega
  have h2Q' : 2 < Q'.length := by omega

  have hQ'0 : Q'[0]'h0Q' = a := by
    rw [hRotGet P u huP 0 h0Q']
    refine hGetCongr P _ _ _ _ ?_
    have hsum : w.val + P.length - 1 = u + P.length := by omega
    rw [Nat.add_zero, Nat.mod_eq_of_lt huP, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt huP]

  have hQ'1 : Q'[1]'h1Q' = b := by
    rw [hRotGet P u huP 1 h1Q']
    refine hGetCongr P _ _ _ _ ?_
    have hu1 : u + 1 = w.val := by omega
    rw [hu1, Nat.mod_eq_of_lt w.isLt]

  have hQ'2 : Q'[2]'h2Q' = c := by
    rw [hRotGet P u huP 2 h2Q']
    refine hGetCongr P _ _ _ _ ?_
    have hu2 : u + 2 = w.val + 1 := by omega
    rw [hu2]

  let Q₁ : List (ℝ × ℝ) := chordPolyLeft Q' 2
  let Q₂ : List (ℝ × ℝ) := chordPolyRight Q' 2

  have hQ₁_eq : Q₁ = [a, b, c] := by
    dsimp only [Q₁, chordPolyLeft]
    have hlen_take : (Q'.take 3).length = [a, b, c].length := by
      rw [List.length_take]
      simp only [List.length_cons, List.length_nil]
      omega
    refine List.ext_getElem hlen_take (fun i hi₁ hi₂ => ?_)
    rw [List.getElem_take]
    rcases i with _ | _ | _ | i
    · exact hQ'0
    · exact hQ'1
    · exact hQ'2
    · simp only [List.length_cons, List.length_nil] at hi₂; omega

  have hChordRightProps : ∀ (L : List (ℝ × ℝ)), 4 ≤ L.length →
      (chordPolyRight L 2).length + 1 = L.length ∧
      (∀ (h0 : 0 < (chordPolyRight L 2).length) (h0L : 0 < L.length),
        (chordPolyRight L 2)[0]'h0 = L[0]'h0L) ∧
      (∀ (r : ℕ) (hr : r + 1 < (chordPolyRight L 2).length) (hrL : 2 + r < L.length),
        (chordPolyRight L 2)[r + 1]'hr = L[2 + r]'hrL) := by
    intro L hL4
    rcases L with _ | ⟨x₀, xs⟩
    · simp only [List.length_nil] at hL4; omega
    · refine ⟨?_, ?_, ?_⟩
      · simp only [chordPolyRight, List.length_cons, List.length_drop] at hL4 ⊢; omega
      · intro _ _; rfl
      · intro r _ _; simp only [chordPolyRight, List.getElem_cons_succ, List.getElem_drop]

  obtain ⟨hQ₂_len_add, hQ₂_get0_gen, hQ₂_get_succ_gen⟩ := hChordRightProps Q' (by omega)
  have hQ₂_len : Q₂.length = P'.length := by
    change (chordPolyRight Q' 2).length = P'.length
    omega

  have hQ₂_get_zero : ∀ h0 : 0 < Q₂.length, Q₂[0]'h0 = Q'[0]'h0Q' :=
    fun h0 => hQ₂_get0_gen h0 h0Q'

  have hQ₂_get_succ : ∀ (r : ℕ) (hr : r + 1 < Q₂.length),
      Q₂[r + 1]'hr = Q'[2 + r]'(by omega) :=
    fun r hr => hQ₂_get_succ_gen r hr (by omega)

  have hQ₂_eq : Q₂ = rotList2D P' u := by
    have hlen_eq : Q₂.length = (rotList2D P' u).length := by
      rw [hQ₂_len, hRotLen P' u huP']
    refine List.ext_getElem hlen_eq (fun k hk₁ hk₂ => ?_)
    rw [hRotGet P' u huP' k hk₂]
    rcases k with _ | r
    · rw [hQ₂_get_zero hk₁, hRotGet P u huP 0 h0Q']
      have hu_modP' : (u + 0) % P'.length = u := by rw [Nat.add_zero, Nat.mod_eq_of_lt huP']
      have hu_modP : (u + 0) % P.length = u := by rw [Nat.add_zero, Nat.mod_eq_of_lt huP]
      have hP'_u : P'[(u + 0) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt huP')) = P[u]'huP := by
        have hidx := hGetCongr P' ((u + 0) % P'.length) u
          (Nat.mod_lt _ (Nat.zero_lt_of_lt huP')) huP' hu_modP'
        rw [hidx]
        dsimp only [P']
        rw [List.getElem_eraseIdx]
        split_ifs with hlt
        · rfl
        · omega
      rw [hP'_u]
      exact hGetCongr P _ _ _ _ hu_modP
    · have hrQ' : 2 + r < Q'.length := by omega
      rw [hQ₂_get_succ r hk₁, hRotGet P u huP (2 + r) hrQ']
      have hrP' : r + 1 < P'.length := by rw [← hQ₂_len]; exact hk₁
      by_cases hwrap : w.val + r < P'.length
      · have hmodP' : (u + (r + 1)) % P'.length = w.val + r := by
          have heq : u + (r + 1) = w.val + r := by omega
          rw [heq, Nat.mod_eq_of_lt hwrap]
        have hmodP : (u + (2 + r)) % P.length = w.val + r + 1 := by
          have heq : u + (2 + r) = w.val + r + 1 := by omega
          rw [heq, Nat.mod_eq_of_lt (by omega)]
        have hP'_wr : P'[(u + (r + 1)) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt huP')) =
            P[w.val + r + 1]'(by omega) := by
          have hidx := hGetCongr P' ((u + (r + 1)) % P'.length) (w.val + r)
            (Nat.mod_lt _ (Nat.zero_lt_of_lt huP')) hwrap hmodP'
          rw [hidx]
          dsimp only [P']
          rw [List.getElem_eraseIdx]
          split_ifs with hlt
          · omega
          · rfl
        rw [hP'_wr]
        exact hGetCongr P _ _ _ _ hmodP
      · let j : ℕ := w.val + r - P'.length
        have hj_lt_w : j < w.val := by omega
        have hj_lt_P' : j < P'.length := by omega
        have hj_lt_P : j < P.length := by omega
        have hmodP' : (u + (r + 1)) % P'.length = j := by
          have heq : u + (r + 1) = j + P'.length := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt_P']
        have hmodP : (u + (2 + r)) % P.length = j := by
          have heq : u + (2 + r) = j + P.length := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt_P]
        have hP'_j : P'[(u + (r + 1)) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt huP')) =
            P[j]'hj_lt_P := by
          have hidx := hGetCongr P' ((u + (r + 1)) % P'.length) j
            (Nat.mod_lt _ (Nat.zero_lt_of_lt huP')) hj_lt_P' hmodP'
          rw [hidx]
          dsimp only [P']
          rw [List.getElem_eraseIdx]
          split_ifs
          rfl
        rw [hP'_j]
        exact hGetCongr P _ _ _ _ hmodP

  have h0Q₂ : 0 < Q₂.length := by omega
  have h1Q₂ : 1 < Q₂.length := by omega
  have hQ₂_0 : Q₂[0]'h0Q₂ = a := (hQ₂_get_zero h0Q₂).trans hQ'0
  have hQ₂_1 : Q₂[1]'h1Q₂ = c := (hQ₂_get_succ 0 h1Q₂).trans hQ'2

  
  
  
  let Δ : ℝ := det2D (b - a) (c - a)
  have hΔ_pos : 0 < Δ := hDetPos
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
  let S_u : ℝ := (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2
  let S_v : ℝ := (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2
  let D_uv : ℝ := (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)

  have hSu_pos : 0 < S_u := by
    by_contra hle
    have h1 : b.1 - a.1 = 0 := by
      dsimp only [S_u] at hle
      nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    have h2 : b.2 - a.2 = 0 := by
      dsimp only [S_u] at hle
      nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    have h0 : Δ = 0 := by
      dsimp only [Δ, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub, h1, h2]
      ring
    exact hΔ_ne h0

  have hSv_pos : 0 < S_v := by
    by_contra hle
    have h1 : c.1 - a.1 = 0 := by
      dsimp only [S_v] at hle
      nlinarith [sq_nonneg (c.1 - a.1), sq_nonneg (c.2 - a.2)]
    have h2 : c.2 - a.2 = 0 := by
      dsimp only [S_v] at hle
      nlinarith [sq_nonneg (c.1 - a.1), sq_nonneg (c.2 - a.2)]
    have h0 : Δ = 0 := by
      dsimp only [Δ, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub, h1, h2]
      ring
    exact hΔ_ne h0

  have hSegDetZero : ∀ p q z : ℝ × ℝ, z ∈ segment ℝ p q → det2D (q - p) (z - p) = 0 := by
    intro p q z hz
    rw [segment_eq_image] at hz
    rcases hz with ⟨θ, _, rfl⟩
    simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  let S_ear : Set (ℝ × ℝ) :=
    {z : ℝ × ℝ | ∃ γ α β : ℝ,
      0 < γ ∧ 0 ≤ α ∧ 0 < β ∧ γ + α + β = 1 ∧ z = γ • a + α • b + β • c}

  have hConv_Sear : Convex ℝ S_ear := by
    intro z₁ hz₁ z₂ hz₂ w₁ w₂ hw₁ hw₂ hw₁₂
    rcases hz₁ with ⟨γ₁, α₁, β₁, hγ₁, hα₁, hβ₁, hsum₁, rfl⟩
    rcases hz₂ with ⟨γ₂, α₂, β₂, hγ₂, hα₂, hβ₂, hsum₂, rfl⟩
    refine ⟨w₁ * γ₁ + w₂ * γ₂, w₁ * α₁ + w₂ * α₂, w₁ * β₁ + w₂ * β₂, ?_, ?_, ?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos
      · have hw₂_eq : w₂ = 1 := by linarith
        rw [hw₂_eq]; linarith
      · have h1 : 0 < w₁ * γ₁ := mul_pos hw₁_pos hγ₁
        have h2 : 0 ≤ w₂ * γ₂ := mul_nonneg hw₂ (le_of_lt hγ₂)
        linarith
    · exact add_nonneg (mul_nonneg hw₁ hα₁) (mul_nonneg hw₂ hα₂)
    · rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos
      · have hw₂_eq : w₂ = 1 := by linarith
        rw [hw₂_eq]; linarith
      · have h1 : 0 < w₁ * β₁ := mul_pos hw₁_pos hβ₁
        have h2 : 0 ≤ w₂ * β₂ := mul_nonneg hw₂ (le_of_lt hβ₂)
        linarith
    · linear_combination w₁ * hsum₁ + w₂ * hsum₂ + hw₁₂
    · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

  have hPre_Sear : IsPreconnected S_ear := hConv_Sear.isPreconnected

  have hOpenAC_sub_Sear : openSegment ℝ a c ⊆ S_ear := by
    intro p hp
    rw [openSegment_eq_image₂] at hp
    rcases hp with ⟨⟨γ, β⟩, ⟨hγ, hβ, hγβ⟩, rfl⟩
    dsimp only at hγ hβ hγβ ⊢
    refine ⟨γ, 0, β, hγ, le_rfl, hβ, by linarith, ?_⟩
    simp

  have hSear_sub_hull : S_ear ⊆ triHull2D (a, b, c) := by
    rintro z ⟨γ, α, β, hγ, hα, hβ, hsum, rfl⟩
    have ha_hull : a ∈ triHull2D (a, b, c) :=
      subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
    have hb_hull : b ∈ triHull2D (a, b, c) :=
      subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
    have hc_hull : c ∈ triHull2D (a, b, c) :=
      subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
    have hγβ_pos : 0 < γ + β := by linarith
    have hγβ_ne : γ + β ≠ 0 := ne_of_gt hγβ_pos
    let q : ℝ × ℝ := (γ / (γ + β)) • a + (β / (γ + β)) • c
    have hq_hull : q ∈ triHull2D (a, b, c) :=
      (convex_convexHull ℝ _) ha_hull hc_hull
        (div_nonneg (le_of_lt hγ) (le_of_lt hγβ_pos))
        (div_nonneg (le_of_lt hβ) (le_of_lt hγβ_pos))
        (by field_simp [hγβ_ne])
    have hz_eq : γ • a + α • b + β • c = (γ + β) • q + α • b := by
      ext <;>
        simp only [q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hγβ_ne] <;>
        ring
    rw [hz_eq]
    exact (convex_convexHull ℝ _) hq_hull hb_hull (le_of_lt hγβ_pos) hα (by linarith)

  have hBaryDets : ∀ (γ α β : ℝ), γ + α + β = 1 →
      let z := γ • a + α • b + β • c
      det2D (b - a) (z - a) = β * Δ ∧
      det2D (c - b) (z - b) = γ * Δ ∧
      det2D (a - c) (z - c) = α * Δ := by
    intro γ α β hsum
    have hγ_eq : γ = 1 - α - β := by linarith
    dsimp only [Δ, det2D]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [hγ_eq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring

  have hDisj_Sear : Disjoint S_ear (polyEdgeSet2D P) := by
    rw [Set.disjoint_left]
    intro z hz_S hz_P
    have hz_inter : z ∈ triHull2D (a, b, c) ∩ polyEdgeSet2D P := ⟨hSear_sub_hull hz_S, hz_P⟩
    rw [hEarInter] at hz_inter
    rcases hz_S with ⟨γ, α, β, hγ, _, hβ, hsum, rfl⟩
    obtain ⟨hd_ab, hd_bc, _⟩ := hBaryDets γ α β hsum
    rcases hz_inter with hz_ab | hz_bc
    · have h0 := hSegDetZero a b _ hz_ab
      have hpos : 0 < β * Δ := mul_pos hβ hΔ_pos
      linarith
    · have h0 := hSegDetZero b c _ hz_bc
      have hpos : 0 < γ * Δ := mul_pos hγ hΔ_pos
      linarith

  have hDisj_openAC : Disjoint (openSegment ℝ a c) (polyEdgeSet2D P) :=
    hDisj_Sear.mono_left hOpenAC_sub_Sear

  
  let i_ab : Fin P.length := ⟨u, huP⟩
  have hi_ab_a : P[i_ab.val]'i_ab.isLt = a := by
    refine hGetCongr P _ _ _ _ ?_
    dsimp only [i_ab]
    have hsum : w.val + P.length - 1 = u + P.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt huP]
  have hi_ab_b : P[(i_ab.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_ab.isLt)) = b := by
    refine hGetCongr P _ _ _ _ ?_
    dsimp only [i_ab]
    have hu1 : u + 1 = w.val := by omega
    rw [hu1, Nat.mod_eq_of_lt w.isLt]

  let m_ab : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  let nL_ab : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)

  have hJump_ab : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      wRay P (m_ab + δ • nL_ab) = 1 ∧ wRay P (m_ab - δ • nL_ab) = 0 := by
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hWind.2.2.2.1 P hSimple i_ab
    refine ⟨δ₀, hδ₀_pos, fun δ hδ_pos hδ_lt => ?_⟩
    have hstep := hδ₀ δ hδ_pos hδ_lt
    simp only [hi_ab_a, hi_ab_b] at hstep
    have hdiff : wRay P (m_ab + δ • nL_ab) - wRay P (m_ab - δ • nL_ab) = 1 := hstep.2.2
    rcases hBinP (m_ab + δ • nL_ab) with hp0 | hp1 <;>
      rcases hBinP (m_ab - δ • nL_ab) with hm0 | hm1 <;>
      omega
  obtain ⟨δ₀, hδ₀_pos, hδ₀_jump⟩ := hJump_ab

  let B_u : ℝ := 4 * (S_u + |D_uv| + 1)
  have hBu_pos : 0 < B_u := by
    dsimp only [B_u]
    linarith [hSu_pos, abs_nonneg D_uv]
  let δ₁ : ℝ := (1 / 2) * min δ₀ (Δ / B_u)
  have hδ₁_pos : 0 < δ₁ :=
    mul_pos (by norm_num) (lt_min hδ₀_pos (div_pos hΔ_pos hBu_pos))
  have hδ₁_lt : δ₁ < δ₀ := by
    dsimp only [δ₁]
    linarith [min_le_left δ₀ (Δ / B_u)]
  have hδ₁_prod : δ₁ * B_u ≤ (1 / 2) * Δ := by
    have hle : δ₁ ≤ (1 / 2) * (Δ / B_u) := by
      dsimp only [δ₁]
      linarith [min_le_right δ₀ (Δ / B_u)]
    calc δ₁ * B_u ≤ ((1 / 2) * (Δ / B_u)) * B_u := mul_le_mul_of_nonneg_right hle (le_of_lt hBu_pos)
      _ = (1 / 2) * Δ := by field_simp [ne_of_gt hBu_pos]

  let β_p : ℝ := (δ₁ * S_u) / Δ
  let α_p : ℝ := 1 / 2 - (δ₁ * D_uv) / Δ
  let γ_p : ℝ := 1 - α_p - β_p

  have hp_plus_mem_Sear : m_ab + δ₁ • nL_ab ∈ S_ear := by
    have hβ_pos : 0 < β_p := div_pos (mul_pos hδ₁_pos hSu_pos) hΔ_pos
    have hβ_lt : β_p < 1 / 4 := by
      dsimp only [β_p]
      rw [div_lt_iff₀ hΔ_pos]
      dsimp only [B_u] at hδ₁_prod
      nlinarith [abs_nonneg D_uv]
    have hD_hi : (δ₁ * D_uv) / Δ < 1 / 4 := by
      rw [div_lt_iff₀ hΔ_pos]
      dsimp only [B_u] at hδ₁_prod
      nlinarith [le_abs_self D_uv, hSu_pos]
    have hD_lo : -(1 / 4 : ℝ) < (δ₁ * D_uv) / Δ := by
      rw [lt_div_iff₀ hΔ_pos]
      dsimp only [B_u] at hδ₁_prod
      nlinarith [neg_abs_le D_uv, hSu_pos]
    have hα_nonneg : 0 ≤ α_p := by dsimp only [α_p]; linarith
    have hγ_pos : 0 < γ_p := by dsimp only [γ_p, α_p]; linarith
    refine ⟨γ_p, α_p, β_p, hγ_pos, hα_nonneg, hβ_pos, by dsimp only [γ_p]; ring, ?_⟩
    dsimp only [m_ab, nL_ab, γ_p, α_p, β_p, S_u, D_uv]
    ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hΔ_ne] <;>
      simp only [Δ, det2D, Prod.fst_sub, Prod.snd_sub] <;>
      ring

  have hwRay_Sear : ∀ z ∈ S_ear, wRay P z = 1 := by
    intro z hz
    have hconst := hWind.2.2.1 P hSimple.1 S_ear hPre_Sear hDisj_Sear z hz
      (m_ab + δ₁ • nL_ab) hp_plus_mem_Sear
    rw [hconst, (hδ₀_jump δ₁ hδ₁_pos hδ₁_lt).1]

  have hwRay_openAC : ∀ p ∈ openSegment ℝ a c, wRay P p = 1 :=
    fun p hp => hwRay_Sear p (hOpenAC_sub_Sear hp)

  have hHullHalfPlane : ∀ z ∈ triHull2D (a, b, c), 0 ≤ det2D (b - a) (z - a) := by
    let H_pos : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 ≤ det2D (b - a) (z - a)}
    have hSub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ H_pos := by
      intro z hz
      change 0 ≤ det2D (b - a) (z - a)
      rcases hz with rfl | rfl | rfl
      · simp [det2D]
      · simp [det2D]; ring_nf; exact le_rfl
      · exact le_of_lt hΔ_pos
    have hConvH : Convex ℝ H_pos := by
      intro z₁ hz₁ z₂ hz₂ w₁ w₂ hw₁ hw₂ hw₁₂
      change 0 ≤ det2D (b - a) ((w₁ • z₁ + w₂ • z₂) - a)
      have hw₂_eq : w₂ = 1 - w₁ := by linarith
      have hlin : det2D (b - a) ((w₁ • z₁ + w₂ • z₂) - a) =
          w₁ * det2D (b - a) (z₁ - a) + w₂ * det2D (b - a) (z₂ - a) := by
        simp only [hw₂_eq, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hlin]
      exact add_nonneg (mul_nonneg hw₁ hz₁) (mul_nonneg hw₂ hz₂)
    exact fun z hz => convexHull_min hSub hConvH hz

  have hExtBall_ab : ∀ r : ℝ, 0 < r →
      ∃ y ∈ Metric.ball m_ab r, y ∉ triHull2D (a, b, c) ∧ wRay P y = 0 := by
    intro r hr
    let N_ab : ℝ := ‖nL_ab‖ + 1
    have hN_pos : 0 < N_ab := by dsimp only [N_ab]; linarith [norm_nonneg nL_ab]
    let δ₂ : ℝ := (1 / 2) * min δ₀ (r / N_ab)
    have hδ₂_pos : 0 < δ₂ :=
      mul_pos (by norm_num) (lt_min hδ₀_pos (div_pos hr hN_pos))
    have hδ₂_lt : δ₂ < δ₀ := by
      dsimp only [δ₂]
      linarith [min_le_left δ₀ (r / N_ab)]
    have hδ₂_prod : δ₂ * N_ab ≤ (1 / 2) * r := by
      have hle : δ₂ ≤ (1 / 2) * (r / N_ab) := by
        dsimp only [δ₂]
        linarith [min_le_right δ₀ (r / N_ab)]
      calc δ₂ * N_ab ≤ ((1 / 2) * (r / N_ab)) * N_ab :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hN_pos)
        _ = (1 / 2) * r := by field_simp [ne_of_gt hN_pos]
    let y : ℝ × ℝ := m_ab - δ₂ • nL_ab
    refine ⟨y, ?_, ?_, (hδ₀_jump δ₂ hδ₂_pos hδ₂_lt).2⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hy_sub : y - m_ab = -(δ₂ • nL_ab) := by dsimp only [y]; abel
      rw [hy_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ₂_pos]
      dsimp only [N_ab] at hδ₂_prod
      nlinarith [norm_nonneg nL_ab]
    · intro hy_hull
      have hnonneg := hHullHalfPlane y hy_hull
      have hy_det : det2D (b - a) (y - a) = -(δ₂ * S_u) := by
        dsimp only [y, m_ab, nL_ab, S_u, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hy_det] at hnonneg
      nlinarith [mul_pos hδ₂_pos hSu_pos]

  have hm_ab_in_abc : m_ab ∈ polyEdgeSet2D [a, b, c] \ segment ℝ a c := by
    refine ⟨?_, ?_⟩
    · refine Set.mem_iUnion.mpr ⟨⟨0, by simp⟩, ?_⟩
      change m_ab ∈ segment ℝ a b
      rw [segment_eq_image₂]
      exact ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num, by norm_num⟩, rfl⟩
    · intro hm_ac
      have h0 := hSegDetZero a c m_ab hm_ac
      have hm_det : det2D (c - a) (m_ab - a) = -(1 / 2 : ℝ) * Δ := by
        dsimp only [m_ab, Δ, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hm_det] at h0
      linarith

  
  
  
  obtain ⟨hSimpQ', hEdgeQ', hWRayQ'P⟩ := (hRotProps P u huP).2.2.2 hSimple
  have hDisj_openQ' : Disjoint (openSegment ℝ (Q'[0]'h0Q') (Q'[2]'h2Q')) (polyEdgeSet2D Q') := by
    rwa [hQ'0, hQ'2, hEdgeQ']

  obtain ⟨hSimpQ₁, hSimpQ₂, hEdgeUnion, hWRaySplit, hDisj12, hDisj21, hPre1, _⟩ :=
    hChordSplit Q' 2 (by decide) (by omega) hSimpQ' h0Q' h2Q' hDisj_openQ'

  
  let u_inv : ℕ := (P'.length - u) % P'.length
  have hu_inv_P' : u_inv < P'.length := Nat.mod_lt _ (by omega)
  have hu_inv_Q₂ : u_inv < Q₂.length := by rwa [hQ₂_len]
  have hu_sum_mod : (u + u_inv) % P'.length = 0 := by
    dsimp only [u_inv]
    by_cases hu0 : u = 0
    · rw [hu0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    · have hsub_lt : P'.length - u < P'.length := by omega
      rw [Nat.mod_eq_of_lt hsub_lt, show u + (P'.length - u) = P'.length by omega, Nat.mod_self]

  have hUnrot : rotList2D Q₂ u_inv = P' := by
    rw [hQ₂_eq, (hRotProps P' u huP').2.2.1 u_inv hu_inv_P', hu_sum_mod,
        (hRotProps P' 0 (by omega)).2.1 rfl]

  obtain ⟨hSimpP'_rot, hEdgeP'_rot, hWRayP'_rot⟩ := (hRotProps Q₂ u_inv hu_inv_Q₂).2.2.2 hSimpQ₂
  have hSimpP' : IsSimplePoly2D P' := hUnrot ▸ hSimpP'_rot
  have hEdgeP' : polyEdgeSet2D P' = polyEdgeSet2D Q₂ := hUnrot ▸ hEdgeP'_rot
  have hWRayP' : ∀ x : ℝ × ℝ, wRay P' x = wRay Q₂ x := fun x => hUnrot ▸ hWRayP'_rot x

  have hWRayP_split : ∀ x : ℝ × ℝ, wRay P x = wRay [a, b, c] x + wRay Q₂ x := by
    intro x
    rw [← hWRayQ'P x, hWRaySplit x]
    change wRay Q₁ x + wRay Q₂ x = wRay [a, b, c] x + wRay Q₂ x
    rw [hQ₁_eq]

  obtain ⟨hTriOut, hTriInt, _⟩ :=
    hWind.2.2.2.2.1 a b c 1 (Or.inl rfl) (by simpa only [Int.cast_one, one_mul] using hΔ_pos)

  
  have hPosWitness : ∃ x_pos : ℝ × ℝ, x_pos ∉ polyEdgeSet2D P' ∧ wRay P' x_pos = 1 := by
    let i0_Q₂ : Fin Q₂.length := ⟨0, h0Q₂⟩
    have hi0_a : Q₂[i0_Q₂.val]'i0_Q₂.isLt = a := hQ₂_0
    have hi0_c : Q₂[(i0_Q₂.val + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i0_Q₂.isLt)) = c := by
      have hmod1 : (i0_Q₂.val + 1) % Q₂.length = 1 := by
        dsimp only [i0_Q₂]
        exact Nat.mod_eq_of_lt h1Q₂
      exact (hGetCongr Q₂ _ 1 _ h1Q₂ hmod1).trans hQ₂_1
    obtain ⟨η₀, hη₀_pos, hη₀_jump⟩ := hWind.2.2.2.1 Q₂ hSimpQ₂ i0_Q₂
    let B_v : ℝ := 4 * (S_v + |D_uv| + 1)
    have hBv_pos : 0 < B_v := by
      dsimp only [B_v]
      linarith [hSv_pos, abs_nonneg D_uv]
    let η : ℝ := (1 / 2) * min η₀ (Δ / B_v)
    have hη_pos : 0 < η :=
      mul_pos (by norm_num) (lt_min hη₀_pos (div_pos hΔ_pos hBv_pos))
    have hη_lt : η < η₀ := by
      dsimp only [η]
      linarith [min_le_left η₀ (Δ / B_v)]
    have hη_prod : η * B_v ≤ (1 / 2) * Δ := by
      have hle : η ≤ (1 / 2) * (Δ / B_v) := by
        dsimp only [η]
        linarith [min_le_right η₀ (Δ / B_v)]
      calc η * B_v ≤ ((1 / 2) * (Δ / B_v)) * B_v := mul_le_mul_of_nonneg_right hle (le_of_lt hBv_pos)
        _ = (1 / 2) * Δ := by field_simp [ne_of_gt hBv_pos]
    let m_ac : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c
    let nL_ac : ℝ × ℝ := (-(c.2 - a.2), c.1 - a.1)
    let x_plus : ℝ × ℝ := m_ac + η • nL_ac
    let x_minus : ℝ × ℝ := m_ac - η • nL_ac
    have hstep := hη₀_jump η hη_pos hη_lt
    simp only [hi0_a, hi0_c] at hstep
    have hx_plus_not_Q₂ : x_plus ∉ polyEdgeSet2D Q₂ := hstep.1
    have hx_jump : wRay Q₂ x_plus - wRay Q₂ x_minus = 1 := hstep.2.2

    let α_m : ℝ := (η * S_v) / Δ
    let β_m : ℝ := 1 / 2 - (η * D_uv) / Δ
    let γ_m : ℝ := 1 - α_m - β_m
    have hαm_pos : 0 < α_m := div_pos (mul_pos hη_pos hSv_pos) hΔ_pos
    have hαm_lt : α_m < 1 / 4 := by
      dsimp only [α_m]
      rw [div_lt_iff₀ hΔ_pos]
      dsimp only [B_v] at hη_prod
      nlinarith [abs_nonneg D_uv]
    have hDm_hi : (η * D_uv) / Δ < 1 / 4 := by
      rw [div_lt_iff₀ hΔ_pos]
      dsimp only [B_v] at hη_prod
      nlinarith [le_abs_self D_uv, hSv_pos]
    have hDm_lo : -(1 / 4 : ℝ) < (η * D_uv) / Δ := by
      rw [lt_div_iff₀ hΔ_pos]
      dsimp only [B_v] at hη_prod
      nlinarith [neg_abs_le D_uv, hSv_pos]
    have hβm_pos : 0 < β_m := by dsimp only [β_m]; linarith
    have hγm_pos : 0 < γ_m := by dsimp only [γ_m, β_m]; linarith
    have hsum_m : γ_m + α_m + β_m = 1 := by dsimp only [γ_m]; ring
    have hx_minus_bary : x_minus = γ_m • a + α_m • b + β_m • c := by
      dsimp only [x_minus, m_ac, nL_ac, γ_m, α_m, β_m, S_v, D_uv]
      ext <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hΔ_ne] <;>
        simp only [Δ, det2D, Prod.fst_sub, Prod.snd_sub] <;>
        ring
    have hx_minus_Sear : x_minus ∈ S_ear :=
      ⟨γ_m, α_m, β_m, hγm_pos, le_of_lt hαm_pos, hβm_pos, hsum_m, hx_minus_bary⟩
    have hx_minus_int : x_minus ∈ triInt2D (a, b, c) := by
      refine ⟨hSear_sub_hull hx_minus_Sear, ?_⟩
      intro hx_edges
      obtain ⟨hd_ab, hd_bc, hd_ca⟩ := hBaryDets γ_m α_m β_m hsum_m
      rw [← hx_minus_bary] at hd_ab hd_bc hd_ca
      rcases hx_edges with (hx_ab | hx_bc) | hx_ca
      · have h0 := hSegDetZero a b x_minus hx_ab
        linarith [mul_pos hβm_pos hΔ_pos]
      · have h0 := hSegDetZero b c x_minus hx_bc
        linarith [mul_pos hγm_pos hΔ_pos]
      · have h0 := hSegDetZero c a x_minus hx_ca
        linarith [mul_pos hαm_pos hΔ_pos]
    have hwP_xm : wRay P x_minus = 1 := hwRay_Sear x_minus hx_minus_Sear
    have hwT_xm : wRay [a, b, c] x_minus = 1 := hTriInt x_minus hx_minus_int
    have hwQ₂_xm : wRay Q₂ x_minus = 0 := by
      have hsp := hWRayP_split x_minus
      omega
    refine ⟨x_plus, ?_, ?_⟩
    · rwa [hEdgeP']
    · rw [hWRayP' x_plus]
      omega

  refine ⟨hSimpP', hPosWitness, ?_⟩

  
  intro tris' hPT' hConf' hStar
  obtain ⟨ε₁, hPT_abc⟩ := hBaseTri [a, b, c] rfl (hQ₁_eq ▸ hSimpQ₁)
  have hε₁_eq : ε₁ = 1 := by
    have hpos := (hPT_abc.2.1 (a, b, c) (List.mem_singleton.mpr rfl)).2.2.2
    rcases hPT_abc.1 with h1 | hm1
    · exact h1
    · exfalso
      rw [hm1] at hpos
      norm_num at hpos
      linarith
  have hPT₁ : PolyTriangulationData Q₁ 1 [(a, b, c)] := by
    rw [hQ₁_eq, ← hε₁_eq]
    exact hPT_abc

  have hPT₂ : PolyTriangulationData Q₂ 1 tris' :=
    hRotTri Q₂ u_inv hSimpQ₂.1 hu_inv_Q₂ 1 tris' (hUnrot.symm ▸ hPT')

  have hChordW_Q' : ∀ p ∈ openSegment ℝ (Q'[0]'h0Q') (Q'[2]'h2Q'), wRay Q' p = 1 := by
    intro p hp
    rw [hQ'0, hQ'2] at hp
    rw [hWRayQ'P p]
    exact hwRay_openAC p hp

  have hExcl1 : ∀ z ∈ polyEdgeSet2D Q₁ \ segment ℝ (Q'[0]'h0Q') (Q'[2]'h2Q'),
      z ∉ polyEdgeSet2D Q₂ ∧ wRay Q₂ z = 0 := by
    intro z hz
    have hz_not_Q₂ : z ∉ polyEdgeSet2D Q₂ := Set.disjoint_left.mp hDisj12 hz
    have hm_in_Q₁ : m_ab ∈ polyEdgeSet2D Q₁ \ segment ℝ (Q'[0]'h0Q') (Q'[2]'h2Q') := by
      rwa [hQ₁_eq, hQ'0, hQ'2]
    have hm_not_Q₂ : m_ab ∉ polyEdgeSet2D Q₂ := Set.disjoint_left.mp hDisj12 hm_in_Q₁
    obtain ⟨r, hr_pos, _, hr_const⟩ := hBallConst Q₂ hSimpQ₂.1 m_ab hm_not_Q₂
    obtain ⟨y, hy_ball, hy_not_hull, hwP_y⟩ := hExtBall_ab r hr_pos
    have hwT_y : wRay [a, b, c] y = 0 := hTriOut y hy_not_hull
    have hwQ₂_y : wRay Q₂ y = 0 := by
      have hsp := hWRayP_split y
      omega
    have hwQ₂_m : wRay Q₂ m_ab = 0 := (hr_const y hy_ball).symm.trans hwQ₂_y
    have hwQ₂_z : wRay Q₂ z = 0 :=
      (hWind.2.2.1 Q₂ hSimpQ₂.1 _ hPre1 hDisj12 z hz m_ab hm_in_Q₁).trans hwQ₂_m
    exact ⟨hz_not_Q₂, hwQ₂_z⟩

  have hExcl2 : ∀ z ∈ polyEdgeSet2D Q₂ \ segment ℝ (Q'[0]'h0Q') (Q'[2]'h2Q'),
      z ∉ polyEdgeSet2D Q₁ ∧ wRay Q₁ z = 0 := by
    intro z hz
    have hz_not_Q₁ : z ∉ polyEdgeSet2D Q₁ := Set.disjoint_left.mp hDisj21 hz
    refine ⟨hz_not_Q₁, ?_⟩
    have hz_union : z ∈ polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂ := Or.inr hz.1
    rw [hEdgeUnion, hEdgeQ'] at hz_union
    have hz_in_P : z ∈ polyEdgeSet2D P := by
      rcases hz_union with hzP | hzSeg
      · exact hzP
      · exact absurd hzSeg hz.2
    have hz_not_hull : z ∉ triHull2D (a, b, c) := by
      intro hz_hull
      have hz_inter : z ∈ triHull2D (a, b, c) ∩ polyEdgeSet2D P := ⟨hz_hull, hz_in_P⟩
      rw [hEarInter] at hz_inter
      have hz_in_abc : z ∈ polyEdgeSet2D [a, b, c] := by
        rcases hz_inter with hz_ab | hz_bc
        · exact Set.mem_iUnion.mpr ⟨⟨0, by simp⟩, hz_ab⟩
        · exact Set.mem_iUnion.mpr ⟨⟨1, by simp⟩, hz_bc⟩
      rw [← hQ₁_eq] at hz_in_abc
      exact hz_not_Q₁ hz_in_abc
    rw [hQ₁_eq]
    exact hTriOut z hz_not_hull

  obtain ⟨hPT_Q', hInterEq⟩ :=
    hMergeTri Q' 2 1 [(a, b, c)] tris' (by decide) (by omega) (Or.inl rfl)
      hSimpQ' hSimpQ₁ hSimpQ₂ h0Q' h2Q' hDisj_openQ' hChordW_Q' hExcl1 hExcl2 hPT₁ hPT₂

  have hPT_P : PolyTriangulationData P 1 ((a, b, c) :: tris') :=
    hRotTri P u hSimple.1 huP 1 ((a, b, c) :: tris') hPT_Q'

  
  have hInterSub : triHull2D (a, b, c) ∩ (⋃ t ∈ tris', triHull2D t) ⊆ segment ℝ a c := by
    intro x hx
    rw [← hQ'0, ← hQ'2, ← hInterEq]
    exact ⟨Set.mem_iUnion₂.mpr ⟨(a, b, c), List.mem_singleton.mpr rfl, hx.1⟩, hx.2⟩

  obtain ⟨hNe', hDet', hPair', hInter'⟩ := hConf'
  let T₀ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (a, b, c)

  have hac_ne : a ≠ c := by
    intro heq
    have h0 : Δ = 0 := by
      dsimp only [Δ, det2D]
      rw [heq]
      simp
    exact hΔ_ne h0

  obtain ⟨t_star, ht_star_mem, ha_star, hc_star⟩ := hStar
  have hDet_star : 0 < det2D (t_star.2.1 - t_star.1) (t_star.2.2 - t_star.1) :=
    hDet' t_star ht_star_mem

  have hThirdVert : ∃ d_star : ℝ × ℝ,
      ({t_star.1, t_star.2.1, t_star.2.2} : Set (ℝ × ℝ)) = {a, c, d_star} ∧
      det2D (c - a) (d_star - a) ≠ 0 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_star hc_star
    rcases ha_star with ha1 | ha2 | ha3 <;> rcases hc_star with hc1 | hc2 | hc3
    · exact absurd (ha1.trans hc1.symm) hac_ne
    · refine ⟨t_star.2.2, ?_, ?_⟩
      · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ha1, hc2]
      · intro h0
        have heq : det2D (t_star.2.1 - t_star.1) (t_star.2.2 - t_star.1) =
            det2D (c - a) (t_star.2.2 - a) := by
          simp only [ha1, hc2]
        linarith
    · refine ⟨t_star.2.1, ?_, ?_⟩
      · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ha1, hc3]; tauto
      · intro h0
        have heq : det2D (t_star.2.1 - t_star.1) (t_star.2.2 - t_star.1) =
            -det2D (c - a) (t_star.2.1 - a) := by
          simp only [ha1, hc3, det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
    · refine ⟨t_star.2.2, ?_, ?_⟩
      · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ha2, hc1]; tauto
      · intro h0
        have heq : det2D (t_star.2.1 - t_star.1) (t_star.2.2 - t_star.1) =
            -det2D (c - a) (t_star.2.2 - a) := by
          simp only [ha2, hc1, det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
    · exact absurd (ha2.trans hc2.symm) hac_ne
    · refine ⟨t_star.1, ?_, ?_⟩
      · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ha2, hc3]; tauto
      · intro h0
        have heq : det2D (t_star.2.1 - t_star.1) (t_star.2.2 - t_star.1) =
            det2D (c - a) (t_star.1 - a) := by
          simp only [ha2, hc3, det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
    · refine ⟨t_star.2.1, ?_, ?_⟩
      · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ha3, hc1]; tauto
      · intro h0
        have heq : det2D (t_star.2.1 - t_star.1) (t_star.2.2 - t_star.1) =
            det2D (c - a) (t_star.2.1 - a) := by
          simp only [ha3, hc1, det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
    · refine ⟨t_star.1, ?_, ?_⟩
      · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ha3, hc2]; tauto
      · intro h0
        have heq : det2D (t_star.2.1 - t_star.1) (t_star.2.2 - t_star.1) =
            -det2D (c - a) (t_star.1 - a) := by
          simp only [ha3, hc2, det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
    · exact absurd (ha3.trans hc3.symm) hac_ne
  obtain ⟨d_star, hVstar_eq, hDet_dstar⟩ := hThirdVert

  have ha_star' : a ∈ ({t_star.1, t_star.2.1, t_star.2.2} : Set (ℝ × ℝ)) := by
    rw [hVstar_eq]; simp
  have hc_star' : c ∈ ({t_star.1, t_star.2.1, t_star.2.2} : Set (ℝ × ℝ)) := by
    rw [hVstar_eq]; simp

  have hCoreInter : ∀ t ∈ tris',
      triHull2D T₀ ∩ triHull2D t =
        convexHull ℝ (({T₀.1, T₀.2.1, T₀.2.2} : Set (ℝ × ℝ)) ∩ {t.1, t.2.1, t.2.2}) := by
    intro t ht
    let V_t : Set (ℝ × ℝ) := {t.1, t.2.1, t.2.2}
    let V_0 : Set (ℝ × ℝ) := {T₀.1, T₀.2.1, T₀.2.2}
    apply Set.Subset.antisymm
    · intro x hx
      have hx_ac : x ∈ segment ℝ a c :=
        hInterSub ⟨hx.1, Set.mem_iUnion₂.mpr ⟨t, ht, hx.2⟩⟩
      have hx_ac_img := hx_ac
      rw [segment_eq_image] at hx_ac_img
      rcases hx_ac_img with ⟨θx, _, hθx_eq⟩
      have hdet_xa : det2D (c - a) (x - a) = 0 := by
        rw [← hθx_eq]
        simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hdet_xc : det2D (c - a) (x - c) = 0 := by
        rw [← hθx_eq]
        simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hx_star : x ∈ triHull2D t_star :=
        segment_subset_convexHull ha_star' hc_star' hx_ac
      have hx_star_t : x ∈ convexHull ℝ (({t_star.1, t_star.2.1, t_star.2.2} : Set (ℝ × ℝ)) ∩ V_t) := by
        rw [← hInter' t_star ht_star_mem t ht]
        exact ⟨hx_star, hx.2⟩
      rw [hVstar_eq] at hx_star_t
      by_cases ha_t : a ∈ V_t <;> by_cases hc_t : c ∈ V_t
      · have ha_0t : a ∈ V_0 ∩ V_t := ⟨by simp [V_0, T₀], ha_t⟩
        have hc_0t : c ∈ V_0 ∩ V_t := ⟨by simp [V_0, T₀], hc_t⟩
        exact segment_subset_convexHull ha_0t hc_0t hx_ac
      · have hsub : ({a, c, d_star} : Set (ℝ × ℝ)) ∩ V_t ⊆ {a, d_star} := by
          rintro z ⟨hz_s, hz_t⟩
          rcases hz_s with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hz_t hc_t
          · exact Or.inr rfl
        have hx_ad : x ∈ convexHull ℝ ({a, d_star} : Set (ℝ × ℝ)) :=
          convexHull_mono hsub hx_star_t
        rw [convexHull_pair, segment_eq_image] at hx_ad
        rcases hx_ad with ⟨θ, _, hθ_eq⟩
        have hdet_θ : det2D (c - a) (x - a) = θ * det2D (c - a) (d_star - a) := by
          rw [← hθ_eq]
          simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hdet_xa] at hdet_θ
        have hθ0 : θ = 0 := by
          rcases mul_eq_zero.mp hdet_θ.symm with h0 | h0
          · exact h0
          · exact absurd h0 hDet_dstar
        have hx_eq_a : x = a := by rw [← hθ_eq, hθ0]; simp
        rw [hx_eq_a]
        exact subset_convexHull ℝ (V_0 ∩ V_t) ⟨by simp [V_0, T₀], ha_t⟩
      · have hsub : ({a, c, d_star} : Set (ℝ × ℝ)) ∩ V_t ⊆ {c, d_star} := by
          rintro z ⟨hz_s, hz_t⟩
          rcases hz_s with rfl | rfl | rfl
          · exact absurd hz_t ha_t
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hx_cd : x ∈ convexHull ℝ ({c, d_star} : Set (ℝ × ℝ)) :=
          convexHull_mono hsub hx_star_t
        rw [convexHull_pair, segment_eq_image] at hx_cd
        rcases hx_cd with ⟨θ, _, hθ_eq⟩
        have hdet_θ : det2D (c - a) (x - c) = θ * det2D (c - a) (d_star - a) := by
          rw [← hθ_eq]
          simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hdet_xc] at hdet_θ
        have hθ0 : θ = 0 := by
          rcases mul_eq_zero.mp hdet_θ.symm with h0 | h0
          · exact h0
          · exact absurd h0 hDet_dstar
        have hx_eq_c : x = c := by rw [← hθ_eq, hθ0]; simp
        rw [hx_eq_c]
        exact subset_convexHull ℝ (V_0 ∩ V_t) ⟨by simp [V_0, T₀], hc_t⟩
      · have hsub : ({a, c, d_star} : Set (ℝ × ℝ)) ∩ V_t ⊆ {d_star} := by
          rintro z ⟨hz_s, hz_t⟩
          rcases hz_s with rfl | rfl | rfl
          · exact absurd hz_t ha_t
          · exact absurd hz_t hc_t
          · exact rfl
        have hx_d : x ∈ convexHull ℝ ({d_star} : Set (ℝ × ℝ)) :=
          convexHull_mono hsub hx_star_t
        rw [convexHull_singleton] at hx_d
        have hx_eq_d : x = d_star := Set.mem_singleton_iff.mp hx_d
        rw [hx_eq_d] at hdet_xa
        exact absurd hdet_xa hDet_dstar
    · intro x hx
      exact ⟨convexHull_mono Set.inter_subset_left hx, convexHull_mono Set.inter_subset_right hx⟩

  have hConf_P : IsConforming2DTriList (T₀ :: tris') := by
    refine ⟨List.cons_ne_nil T₀ tris', ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hDetPos
      · exact hDet' t ht'
    · rw [List.pairwise_cons]
      refine ⟨?_, hPair'⟩
      intro t ht'
      rw [Set.disjoint_left]
      intro x hx0 hxt
      have hx_ac : x ∈ segment ℝ a c :=
        hInterSub ⟨hx0.1, Set.mem_iUnion₂.mpr ⟨t, ht', hxt.1⟩⟩
      have hx_ca : x ∈ segment ℝ c a := by rwa [segment_symm]
      have hx_edges : x ∈ triEdges2D T₀ := Or.inr hx_ca
      exact hx0.2 hx_edges
    · intro t₁ ht₁ t₂ ht₂
      rcases List.mem_cons.mp ht₁ with rfl | ht₁' <;>
        rcases List.mem_cons.mp ht₂ with rfl | ht₂'
      · rw [Set.inter_self, Set.inter_self]
        rfl
      · exact hCoreInter t₂ ht₂'
      · rw [Set.inter_comm (triHull2D t₁), hCoreInter t₁ ht₁', Set.inter_comm]
      · exact hInter' t₁ ht₁' t₂ ht₂'

  exact ⟨hPT_P, hConf_P⟩


theorem nonroot_ear_comb_shelling_base_and_step : (∀ (m : ℕ) (h3 : m = 3),
      cspe_CombEarShelling m [(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)]
        (fun i : Fin m => i.val)) ∧
    (∀ (m' m : ℕ) (hm' : m' + 1 = m),
      4 ≤ m →
      ∀ (w : Fin m), 0 < w.val →
      ∀ (ear_idx' : List (Fin m' × Fin m' × Fin m')) (rk' : Fin m' → ℕ),
        cspe_CombEarShelling m' ear_idx' rk' →
        cspe_CombEarShelling m (cspe_stepEarIdx hm' w ear_idx') (cspe_stepRk hm' w rk')) :=
by
  constructor
  · 
    intro m h3
    subst h3
    let t₀ : Fin 3 × Fin 3 × Fin 3 := (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)
    refine ⟨rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i hi
        simp only [Set.mem_ofPred_eq] at hi
        simp only [Set.mem_Icc]
        have := i.isLt
        omega
      · intro i₁ _ i₂ _ hEq
        exact Fin.ext hEq
      · intro y hy
        simp only [Set.mem_Icc] at hy
        refine ⟨⟨y, by omega⟩, ?_, rfl⟩
        simp only [Set.mem_ofPred_eq]
        omega
    · intro i hi
      fin_cases i
      · simp at hi
      · let fan : List (Fin 3) := [⟨2, by omega⟩, ⟨0, by omega⟩]
        refine ⟨fan, by decide, by decide, ?_, rfl, rfl, ?_, ?_⟩
        · intro u hu
          simp only [fan, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> decide
        · intro t ht
          rw [List.mem_singleton.mp ht]
          exact ⟨fun _ => ⟨0, by decide, Or.inr (Or.inr rfl)⟩,
            fun _ => Or.inr (Or.inl rfl)⟩
        · refine ⟨1, 1, by omega, by decide, ?_⟩
          intro r
          fin_cases r <;> decide
      · let fan : List (Fin 3) := [⟨0, by omega⟩, ⟨1, by omega⟩]
        refine ⟨fan, by decide, by decide, ?_, rfl, rfl, ?_, ?_⟩
        · intro u hu
          simp only [fan, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> decide
        · intro t ht
          rw [List.mem_singleton.mp ht]
          exact ⟨fun _ => ⟨0, by decide, Or.inr (Or.inl rfl)⟩,
            fun _ => Or.inr (Or.inr rfl)⟩
        · refine ⟨0, 1, by omega, by decide, ?_⟩
          intro r
          fin_cases r <;> decide
    · intro k
      have hFin3 : ∀ x : Fin 3, x = t₀.1 ∨ x = t₀.2.1 ∨ x = t₀.2.2 := by
        intro x
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      exact ⟨t₀, List.mem_singleton.mpr rfl, hFin3 k, hFin3 _⟩
    · intro u v huv _
      have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      have hu := u.isLt
      have hv := v.isLt
      omega
  · 
    intro m' m hm' hm4 w hw_pos ear_idx' rk' hComb'
    obtain ⟨hLen', hRk0', hBij', hFans', hBdryCov', hUniqEdge'⟩ := hComb'
    have hm_pos : 0 < m := Nat.zero_lt_of_lt w.isLt
    have hm'_pos : 0 < m' := by omega
    let ι : Fin m' → Fin m := cspe_embFin hm' w
    let π : (i : Fin m) → i ≠ w → Fin m' := cspe_projFin hm' w
    let rk : Fin m → ℕ := cspe_stepRk hm' w rk'
    let ear_idx : List (Fin m × Fin m × Fin m) := cspe_stepEarIdx hm' w ear_idx'
    let succM : Fin m → Fin m := fun x => ⟨(x.val + 1) % m, Nat.mod_lt _ hm_pos⟩
    let predM : Fin m → Fin m := fun x => ⟨(x.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩
    let succM' : Fin m' → Fin m' := fun x => ⟨(x.val + 1) % m', Nat.mod_lt _ hm'_pos⟩
    let predM' : Fin m' → Fin m' := fun x => ⟨(x.val + m' - 1) % m', Nat.mod_lt _ hm'_pos⟩
    let w_prev : Fin m := predM w
    let w_next : Fin m := succM w
    let t₀ : Fin m × Fin m × Fin m := (w_prev, w, w_next)
    have hEarEq : ear_idx = t₀ :: ear_idx'.map (cspe_mapTri ι) := rfl

    
    have hGetCongrFin : ∀ {n : ℕ} (L : List (Fin n)) (k₁ k₂ : ℕ)
        (h₁ : k₁ < L.length) (h₂ : k₂ < L.length),
        k₁ = k₂ → L[k₁]'h₁ = L[k₂]'h₂ := by
      intro n L k₁ k₂ h₁ h₂ hk
      subst hk
      rfl
    have hGetOfSome : ∀ {n : ℕ} (L : List (Fin n)) (k : ℕ) (hk : k < L.length) (x : Fin n),
        L[k]? = some x → L[k]'hk = x := by
      intro n L k hk x hOpt
      exact Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hOpt)
    have hSomeOfGet : ∀ {n : ℕ} (L : List (Fin n)) (k : ℕ) (hk : k < L.length) (x : Fin n),
        L[k]'hk = x → L[k]? = some x := by
      intro n L k hk x hEq
      rw [List.getElem?_eq_getElem hk, hEq]
    have hSingletonGet : ∀ (x : Fin m) (k : ℕ) (hk : k < [x].length), [x][k]'hk = x := by
      intro x k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      rfl

    
    have hEmbNe : ∀ r : Fin m', ι r ≠ w := by
      intro r hEq
      have hval : (ι r).val = w.val := congrArg Fin.val hEq
      dsimp [ι, cspe_embFin, cspe_embNat] at hval
      split_ifs at hval <;> omega
    have hProjEmb : ∀ (r : Fin m') (h : ι r ≠ w), π (ι r) h = r := by
      intro r h
      apply Fin.ext
      dsimp [ι, π, cspe_embFin, cspe_projFin, cspe_embNat]
      split_ifs <;> omega
    have hEmbProj : ∀ (i : Fin m) (h : i ≠ w), ι (π i h) = i := by
      intro i h
      have hne : i.val ≠ w.val := fun hv => h (Fin.ext hv)
      apply Fin.ext
      dsimp [ι, π, cspe_embFin, cspe_projFin, cspe_embNat]
      split_ifs <;> omega
    have hEmbInj : Function.Injective ι := by
      intro r₁ r₂ hEq
      have hval : (ι r₁).val = (ι r₂).val := congrArg Fin.val hEq
      apply Fin.ext
      dsimp [ι, cspe_embFin, cspe_embNat] at hval
      split_ifs at hval <;> omega
    have hMapTriInj : Function.Injective (cspe_mapTri ι) := by
      rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ hEq
      dsimp [cspe_mapTri] at hEq
      injection hEq with ha hbc
      injection hbc with hb hc
      rw [hEmbInj ha, hEmbInj hb, hEmbInj hc]
    have hPosEmb : ∀ r : Fin m', 0 < (ι r).val ↔ 0 < r.val := by
      intro r
      dsimp [ι, cspe_embFin, cspe_embNat]
      split_ifs <;> omega
    have hPosProj : ∀ (i : Fin m) (h : i ≠ w), 0 < (π i h).val ↔ 0 < i.val := by
      intro i h
      rw [← hPosEmb (π i h), hEmbProj i h]

    
    have hRkW : rk w = m - 1 := by
      dsimp [rk, cspe_stepRk]
      rw [dite_eq_left rfl]
    have hRkNe : ∀ (i : Fin m) (h : i ≠ w), rk i = rk' (π i h) := by
      intro i h
      dsimp [rk, cspe_stepRk]
      rw [dite_eq_right h]
    have hRkEmb : ∀ r : Fin m', rk (ι r) = rk' r := by
      intro r
      rw [hRkNe (ι r) (hEmbNe r), hProjEmb r (hEmbNe r)]
    have hRkLtW : ∀ (u : Fin m), u ≠ w → rk u < rk w := by
      intro u hu
      rw [hRkW, hRkNe u hu]
      let r := π u hu
      by_cases hr0 : r.val = 0
      · have hr_eq : r = ⟨0, hm'_pos⟩ := Fin.ext hr0
        change rk' r < m - 1
        rw [hr_eq, hRk0' hm'_pos]
        omega
      · have hr_pos : 0 < r.val := by omega
        have hMem : rk' r ∈ Set.Icc 1 (m' - 1) := hBij'.1 hr_pos
        simp only [Set.mem_Icc] at hMem
        change rk' r < m - 1
        omega

    
    have hSuccVal : ∀ {k : ℕ} (hk : 0 < k) (x : Fin k),
        (x.val + 1) % k = if x.val + 1 < k then x.val + 1 else 0 := by
      intro k hk x
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have heq : x.val + 1 = k := by have := x.isLt; omega
        rw [heq, Nat.mod_self]
    have hPredVal : ∀ {k : ℕ} (hk : 0 < k) (x : Fin k),
        (x.val + k - 1) % k = if x.val = 0 then k - 1 else x.val - 1 := by
      intro k hk x
      split_ifs with hz
      · rw [hz, zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      · have hsum : x.val + k - 1 = (x.val - 1) + k := by omega
        rw [hsum, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by have := x.isLt; omega)
    have hSuccPredM : ∀ x : Fin m, succM (predM x) = x := by
      intro x
      apply Fin.ext
      change ((predM x).val + 1) % m = x.val
      rw [hSuccVal hm_pos (predM x)]
      change (if (x.val + m - 1) % m + 1 < m then (x.val + m - 1) % m + 1 else 0) = x.val
      rw [hPredVal hm_pos x]
      by_cases hx : x.val = 0
      · rw [ite_eq_left hx, ite_eq_right (by omega)]; omega
      · rw [ite_eq_right hx, ite_eq_left (by have := x.isLt; omega)]; omega
    have hPredSuccM : ∀ x : Fin m, predM (succM x) = x := by
      intro x
      apply Fin.ext
      change ((succM x).val + m - 1) % m = x.val
      rw [hPredVal hm_pos (succM x)]
      change (if (x.val + 1) % m = 0 then m - 1 else (x.val + 1) % m - 1) = x.val
      rw [hSuccVal hm_pos x]
      by_cases hx : x.val + 1 < m
      · rw [ite_eq_left hx, ite_eq_right (by omega)]; omega
      · rw [ite_eq_right hx, ite_eq_left rfl]; have := x.isLt; omega
    have hSuccPredM' : ∀ x : Fin m', succM' (predM' x) = x := by
      intro x
      apply Fin.ext
      change ((predM' x).val + 1) % m' = x.val
      rw [hSuccVal hm'_pos (predM' x)]
      change (if (x.val + m' - 1) % m' + 1 < m' then (x.val + m' - 1) % m' + 1 else 0) = x.val
      rw [hPredVal hm'_pos x]
      by_cases hx : x.val = 0
      · rw [ite_eq_left hx, ite_eq_right (by omega)]; omega
      · rw [ite_eq_right hx, ite_eq_left (by have := x.isLt; omega)]; omega
    have hPredSuccM' : ∀ x : Fin m', predM' (succM' x) = x := by
      intro x
      apply Fin.ext
      change ((succM' x).val + m' - 1) % m' = x.val
      rw [hPredVal hm'_pos (succM' x)]
      change (if (x.val + 1) % m' = 0 then m' - 1 else (x.val + 1) % m' - 1) = x.val
      rw [hSuccVal hm'_pos x]
      by_cases hx : x.val + 1 < m'
      · rw [ite_eq_left hx, ite_eq_right (by omega)]; omega
      · rw [ite_eq_right hx, ite_eq_left rfl]; have := x.isLt; omega

    
    have hw_prev_val : w_prev.val = w.val - 1 := by
      change (w.val + m - 1) % m = w.val - 1
      rw [hPredVal hm_pos w, ite_eq_right (by omega)]
    have hw_prev_ne : w_prev ≠ w := by
      intro h
      have := congrArg Fin.val h
      omega
    have hw_next_ne : w_next ≠ w := by
      intro h
      have hval : (w.val + 1) % m = w.val := congrArg Fin.val h
      rw [hSuccVal hm_pos w] at hval
      split_ifs at hval <;> omega
    have hw_prev_ne_next : w_prev ≠ w_next := by
      intro h
      have hval : w_prev.val = (w.val + 1) % m := congrArg Fin.val h
      rw [hw_prev_val, hSuccVal hm_pos w] at hval
      have := w.isLt
      split_ifs at hval <;> omega
    have hSuccWPrev : succM w_prev = w := hSuccPredM w
    have hPredWNext : predM w_next = w := hPredSuccM w

    let w'_prev : Fin m' := π w_prev hw_prev_ne
    let w'_next : Fin m' := π w_next hw_next_ne
    have hEmbWPrev : ι w'_prev = w_prev := hEmbProj w_prev hw_prev_ne
    have hEmbWNext : ι w'_next = w_next := hEmbProj w_next hw_next_ne
    have hw'_prev_ne_next : w'_prev ≠ w'_next := by
      intro h
      exact hw_prev_ne_next (by rw [← hEmbWPrev, ← hEmbWNext, h])
    have hw'_prev_val : w'_prev.val = w.val - 1 := by
      dsimp [w'_prev, π, cspe_projFin]
      rw [hw_prev_val, ite_eq_left (by omega)]
    have hw'_next_val : w'_next.val = if w.val < m' then w.val else 0 := by
      dsimp [w'_next, π, cspe_projFin]
      change (if (w.val + 1) % m < w.val then (w.val + 1) % m else (w.val + 1) % m - 1) =
        if w.val < m' then w.val else 0
      rw [hSuccVal hm_pos w]
      by_cases hw_lt : w.val + 1 < m
      · rw [ite_eq_left hw_lt, ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      · rw [ite_eq_right hw_lt, ite_eq_left hw_pos, ite_eq_right (by omega)]
    have hSuccW'Prev : succM' w'_prev = w'_next := by
      apply Fin.ext
      change (w'_prev.val + 1) % m' = w'_next.val
      rw [hSuccVal hm'_pos w'_prev, hw'_prev_val, hw'_next_val]
      split_ifs <;> omega
    have hPredW'Next : predM' w'_next = w'_prev := by
      rw [← hSuccW'Prev, hPredSuccM']

    have hSuccEmb : ∀ r : Fin m', r ≠ w'_prev → ι (succM' r) = succM (ι r) := by
      intro r hr
      have hr_val : r.val ≠ w.val - 1 := by
        intro hv
        apply hr
        apply Fin.ext
        rw [hv, hw'_prev_val]
      apply Fin.ext
      have hsr : (succM' r).val = if r.val + 1 < m' then r.val + 1 else 0 := hSuccVal hm'_pos r
      have hir : (ι r).val = if r.val < w.val then r.val else r.val + 1 := rfl
      change (if (succM' r).val < w.val then (succM' r).val else (succM' r).val + 1) =
        ((ι r).val + 1) % m
      rw [hSuccVal hm_pos (ι r)]
      have := r.isLt
      have := w.isLt
      by_cases h1 : r.val + 1 < m' <;> by_cases h2 : r.val < w.val
      · have hs1 : (succM' r).val = r.val + 1 := by rw [hsr, ite_eq_left h1]
        have hi1 : (ι r).val = r.val := by rw [hir, ite_eq_left h2]
        simp only [hs1, hi1]
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      · have hs1 : (succM' r).val = r.val + 1 := by rw [hsr, ite_eq_left h1]
        have hi1 : (ι r).val = r.val + 1 := by rw [hir, ite_eq_right h2]
        simp only [hs1, hi1]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · exfalso; omega
      · have hs1 : (succM' r).val = 0 := by rw [hsr, ite_eq_right h1]
        have hi1 : (ι r).val = r.val + 1 := by rw [hir, ite_eq_right h2]
        simp only [hs1, hi1]
        rw [ite_eq_left hw_pos, ite_eq_right (by omega)]
    have hPredEmb : ∀ r : Fin m', r ≠ w'_next → ι (predM' r) = predM (ι r) := by
      intro r hr
      have hy_ne : predM' r ≠ w'_prev := by
        intro hy
        apply hr
        rw [← hSuccPredM' r, hy, hSuccW'Prev]
      have hStep := hSuccEmb (predM' r) hy_ne
      rw [hSuccPredM' r] at hStep
      rw [hStep, hPredSuccM]

    
    let inTri : ∀ {k : ℕ}, Fin k → (Fin k × Fin k × Fin k) → Prop :=
      fun x t => x = t.1 ∨ x = t.2.1 ∨ x = t.2.2
    let isCyc : ∀ {k : ℕ}, Fin k → Fin k → Fin k → (Fin k × Fin k × Fin k) → Prop :=
      fun x u v t => t = (x, u, v) ∨ t = (u, v, x) ∨ t = (v, x, u)
    have hInTriOfCyc : ∀ {k : ℕ} (x u v : Fin k) (t : Fin k × Fin k × Fin k),
        isCyc x u v t → inTri x t := by
      rintro k x u v t (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    have hInTriMap : ∀ (r : Fin m') (t' : Fin m' × Fin m' × Fin m'),
        inTri (ι r) (cspe_mapTri ι t') ↔ inTri r t' := by
      intro r t'
      dsimp [inTri, cspe_mapTri]
      simp only [hEmbInj.eq_iff]
    have hNotWInMap : ∀ (t' : Fin m' × Fin m' × Fin m'), ¬ inTri w (cspe_mapTri ι t') := by
      rintro t' (h1 | h2 | h3)
      · exact hEmbNe t'.1 h1.symm
      · exact hEmbNe t'.2.1 h2.symm
      · exact hEmbNe t'.2.2 h3.symm
    have hIsCycMap : ∀ (x' u' v' : Fin m') (t' : Fin m' × Fin m' × Fin m'),
        isCyc x' u' v' t' → isCyc (ι x') (ι u') (ι v') (cspe_mapTri ι t') := by
      rintro x' u' v' t' (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

    
    change cspe_CombEarShelling m ear_idx rk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · 
      rw [hEarEq, List.length_cons, List.length_map]
      omega
    · 
      intro h0
      have h0_ne : (⟨0, h0⟩ : Fin m) ≠ w := by
        intro h
        have := congrArg Fin.val h
        dsimp at this
        omega
      rw [hRkNe ⟨0, h0⟩ h0_ne]
      have hp0 : π ⟨0, h0⟩ h0_ne = ⟨0, hm'_pos⟩ := by
        apply Fin.ext
        dsimp [π, cspe_projFin]
        rw [ite_eq_left hw_pos]
      rw [hp0]
      exact hRk0' hm'_pos
    · 
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        simp only [Set.mem_ofPred_eq] at hi
        simp only [Set.mem_Icc]
        by_cases hiw : i = w
        · rw [hiw, hRkW]
          omega
        · rw [hRkNe i hiw]
          have hi'_pos : 0 < (π i hiw).val := (hPosProj i hiw).mpr hi
          have hMem := hBij'.1 hi'_pos
          simp only [Set.mem_Icc] at hMem
          omega
      · intro i₁ hi₁ i₂ hi₂ hEqRk
        simp only [Set.mem_ofPred_eq] at hi₁ hi₂
        dsimp only at hEqRk
        by_cases h1 : i₁ = w <;> by_cases h2 : i₂ = w
        · rw [h1, h2]
        · exfalso
          rw [h1] at hEqRk
          have hlt := hRkLtW i₂ h2
          omega
        · exfalso
          rw [h2] at hEqRk
          have hlt := hRkLtW i₁ h1
          omega
        · rw [hRkNe i₁ h1, hRkNe i₂ h2] at hEqRk
          have hp1 : 0 < (π i₁ h1).val := (hPosProj i₁ h1).mpr hi₁
          have hp2 : 0 < (π i₂ h2).val := (hPosProj i₂ h2).mpr hi₂
          have hEqP : π i₁ h1 = π i₂ h2 := hBij'.2.1 hp1 hp2 hEqRk
          rw [← hEmbProj i₁ h1, ← hEmbProj i₂ h2, hEqP]
      · intro y hy
        simp only [Set.mem_Icc] at hy
        by_cases hy_max : y = m - 1
        · rw [hy_max]
          exact ⟨w, hw_pos, hRkW⟩
        · have hy' : y ∈ Set.Icc 1 (m' - 1) := by
            simp only [Set.mem_Icc]
            omega
          obtain ⟨r, hr_pos, hr_rk⟩ := hBij'.2.2 hy'
          simp only [Set.mem_ofPred_eq] at hr_pos
          dsimp only at hr_rk
          refine ⟨ι r, ?_, ?_⟩
          · simp only [Set.mem_ofPred_eq]
            exact (hPosEmb r).mpr hr_pos
          · dsimp only
            rw [hRkEmb r, hr_rk]
    · 
      intro i hi_pos
      by_cases hiw : i = w
      · 
        rw [hiw]
        let fan : List (Fin m) := [w_next, w_prev]
        refine ⟨fan, by simp [fan], ?_, ?_, rfl, rfl, ?_, ?_⟩
        · rw [List.nodup_cons]
          exact ⟨fun hmem => hw_prev_ne_next (List.mem_singleton.mp hmem).symm,
            List.nodup_singleton _⟩
        · intro u hu
          simp only [fan, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hw_next_ne
          · exact hw_prev_ne
        · intro t ht
          rw [hEarEq, List.mem_cons] at ht
          constructor
          · intro hit
            rcases ht with rfl | hmap
            · exact ⟨0, by simp [fan], Or.inr (Or.inr rfl)⟩
            · rcases List.mem_map.mp hmap with ⟨t', _, rfl⟩
              exact absurd hit (hNotWInMap t')
          · rintro ⟨r, hr, hCyc⟩
            exact hInTriOfCyc w _ _ t hCyc
        · refine ⟨0, 1, by omega, by simp [fan], ?_⟩
          intro r
          fin_cases r
          · have h0 : fan[0]'(by simp [fan]) = w_next := rfl
            change rk (fan[0]'(by simp [fan])) < rk w ↔ 0 ≤ 0 ∧ 0 ≤ 1
            rw [h0]
            exact ⟨fun _ => ⟨le_rfl, by omega⟩, fun _ => hRkLtW w_next hw_next_ne⟩
          · have h1 : fan[1]'(by simp [fan]) = w_prev := rfl
            change rk (fan[1]'(by simp [fan])) < rk w ↔ 0 ≤ 1 ∧ 1 ≤ 1
            rw [h1]
            exact ⟨fun _ => ⟨by omega, le_rfl⟩, fun _ => hRkLtW w_prev hw_prev_ne⟩
      · by_cases hip : i = w_prev
        · 
          rw [hip]
          have hw_prev_pos : 0 < w_prev.val := hip ▸ hi_pos
          have hw'_prev_pos : 0 < w'_prev.val := (hPosProj w_prev hw_prev_ne).mpr hw_prev_pos
          obtain ⟨fan', hLenF', hNodup', hAvoid', hFirst', hLast', hTriF', a', b', hab', hbF', hIntF'⟩ :=
            hFans' w'_prev hw'_prev_pos
          let fan : List (Fin m) := w :: fan'.map ι
          have hLenF : fan.length = fan'.length + 1 := by simp [fan]
          have hF'0 : fan'[0]'(by omega) = w'_next := by
            rw [hGetOfSome fan' 0 (by omega) _ hFirst']
            exact hSuccW'Prev
          have hF'Last : fan'[fan'.length - 1]'(by omega) = predM' w'_prev :=
            hGetOfSome fan' (fan'.length - 1) (by omega) _ hLast'
          refine ⟨fan, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.nodup_cons]
            refine ⟨?_, hNodup'.map hEmbInj⟩
            intro hmem
            rcases List.mem_map.mp hmem with ⟨r, _, hrEq⟩
            exact hEmbNe r hrEq
          · intro u hu
            simp only [fan, List.mem_cons, List.mem_map] at hu
            rcases hu with rfl | ⟨u', hu'_mem, rfl⟩
            · exact hw_prev_ne.symm
            · intro hEq
              rw [← hEmbWPrev] at hEq
              exact hAvoid' u' hu'_mem (hEmbInj hEq)
          · refine hSomeOfGet fan 0 (by omega) (succM w_prev) ?_
            simp only [fan, List.getElem_cons_zero]
            exact hSuccWPrev.symm
          · refine hSomeOfGet fan (fan.length - 1) (by omega) (predM w_prev) ?_
            have hIdx : fan.length - 1 = (fan'.length - 1) + 1 := by omega
            rw [hGetCongrFin fan (fan.length - 1) ((fan'.length - 1) + 1) (by omega) (by omega) hIdx]
            simp only [fan, List.getElem_cons_succ, List.getElem_map]
            rw [hF'Last, hPredEmb w'_prev hw'_prev_ne_next, hEmbWPrev]
          · intro t ht
            rw [hEarEq, List.mem_cons] at ht
            constructor
            · intro hit
              rcases ht with rfl | hmap
              · refine ⟨0, by omega, ?_⟩
                left
                simp only [fan, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
                rw [hF'0, hEmbWNext]
              · rcases List.mem_map.mp hmap with ⟨t', ht'_mem, rfl⟩
                rw [← hEmbWPrev] at hit
                have hit' : inTri w'_prev t' := (hInTriMap w'_prev t').mp hit
                obtain ⟨s, hs, hCyc'⟩ := (hTriF' t' ht'_mem).mp hit'
                refine ⟨s + 1, by omega, ?_⟩
                simp only [fan, List.getElem_cons_succ, List.getElem_map]
                change isCyc w_prev (ι (fan'[s]'(Nat.lt_of_succ_lt hs)))
                  (ι (fan'[s + 1]'hs)) (cspe_mapTri ι t')
                rw [← hEmbWPrev]
                exact hIsCycMap w'_prev (fan'[s]'(Nat.lt_of_succ_lt hs)) (fan'[s + 1]'hs) t' hCyc'
            · rintro ⟨r, hr, hCyc⟩
              exact hInTriOfCyc w_prev _ _ t hCyc
          · refine ⟨a' + 1, b' + 1, by omega, by omega, ?_⟩
            intro r
            by_cases hr0 : r.val = 0
            · have hGet0 : fan[r.val]'r.isLt = w := by
                rw [hGetCongrFin fan r.val 0 r.isLt (by omega) hr0]
                rfl
              rw [hGet0, hr0]
              have hNotLt : ¬ rk w < rk w_prev := by
                have := hRkLtW w_prev hw_prev_ne
                omega
              exact ⟨fun h => absurd h hNotLt, fun h => by omega⟩
            · let s : ℕ := r.val - 1
              have hs_lt : s < fan'.length := by omega
              have hr_eq : r.val = s + 1 := by omega
              have hGetS : fan[r.val]'r.isLt = ι (fan'[s]'hs_lt) := by
                rw [hGetCongrFin fan r.val (s + 1) r.isLt (by omega) hr_eq]
                simp only [fan, List.getElem_cons_succ, List.getElem_map]
              rw [hGetS, hRkEmb, ← hEmbWPrev, hRkEmb, hIntF' ⟨s, hs_lt⟩]
              dsimp only
              omega
        · by_cases hin : i = w_next
          · 
            rw [hin]
            have hw_next_pos : 0 < w_next.val := hin ▸ hi_pos
            have hw'_next_pos : 0 < w'_next.val := (hPosProj w_next hw_next_ne).mpr hw_next_pos
            obtain ⟨fan', hLenF', hNodup', hAvoid', hFirst', hLast', hTriF', a', b', hab', hbF', hIntF'⟩ :=
              hFans' w'_next hw'_next_pos
            let L' : ℕ := fan'.length
            let fan : List (Fin m) := fan'.map ι ++ [w]
            have hLenMap : (fan'.map ι).length = L' := List.length_map _
            have hLenF : fan.length = L' + 1 := by simp [fan, L']
            have hF'0 : fan'[0]'(by omega) = succM' w'_next :=
              hGetOfSome fan' 0 (by omega) _ hFirst'
            have hF'Last : fan'[L' - 1]'(by omega) = w'_prev := by
              rw [hGetOfSome fan' (L' - 1) (by omega) _ hLast']
              exact hPredW'Next
            refine ⟨fan, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [List.nodup_append]
              refine ⟨hNodup'.map hEmbInj, List.nodup_singleton w, ?_⟩
              intro x hx y hy hxy
              rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
              rw [List.mem_singleton.mp hy] at hxy
              exact hEmbNe r hxy
            · intro u hu
              simp only [fan, List.mem_append, List.mem_map, List.mem_singleton] at hu
              rcases hu with ⟨u', hu'_mem, rfl⟩ | rfl
              · intro hEq
                rw [← hEmbWNext] at hEq
                exact hAvoid' u' hu'_mem (hEmbInj hEq)
              · exact hw_next_ne.symm
            · refine hSomeOfGet fan 0 (by omega) (succM w_next) ?_
              have h0_lt : 0 < (fan'.map ι).length := by omega
              simp only [fan]
              rw [List.getElem_append_left h0_lt, List.getElem_map, hF'0,
                hSuccEmb w'_next hw'_prev_ne_next.symm, hEmbWNext]
            · refine hSomeOfGet fan (fan.length - 1) (by omega) (predM w_next) ?_
              have hIdx : fan.length - 1 = L' := by omega
              rw [hGetCongrFin fan (fan.length - 1) L' (by omega) (by omega) hIdx]
              have hge : (fan'.map ι).length ≤ L' := by omega
              simp only [fan]
              rw [List.getElem_append_right hge, hSingletonGet w]
              exact hPredWNext.symm
            · intro t ht
              rw [hEarEq, List.mem_cons] at ht
              constructor
              · intro hit
                rcases ht with rfl | hmap
                · refine ⟨L' - 1, by omega, ?_⟩
                  right; left
                  have hlt1 : L' - 1 < (fan'.map ι).length := by omega
                  have hge2 : (fan'.map ι).length ≤ L' - 1 + 1 := by omega
                  have h1 : fan[L' - 1]'(by omega) = w_prev := by
                    simp only [fan]
                    rw [List.getElem_append_left hlt1, List.getElem_map, hF'Last, hEmbWPrev]
                  have h2 : fan[L' - 1 + 1]'(by omega) = w := by
                    simp only [fan]
                    rw [List.getElem_append_right hge2, hSingletonGet w]
                  rw [h1, h2]
                · rcases List.mem_map.mp hmap with ⟨t', ht'_mem, rfl⟩
                  rw [← hEmbWNext] at hit
                  have hit' : inTri w'_next t' := (hInTriMap w'_next t').mp hit
                  obtain ⟨s, hs, hCyc'⟩ := (hTriF' t' ht'_mem).mp hit'
                  refine ⟨s, by omega, ?_⟩
                  have hs1 : s < (fan'.map ι).length := by omega
                  have hs2 : s + 1 < (fan'.map ι).length := by omega
                  have h1 : fan[s]'(by omega) = ι (fan'[s]'(Nat.lt_of_succ_lt hs)) := by
                    simp only [fan]
                    rw [List.getElem_append_left hs1, List.getElem_map]
                  have h2 : fan[s + 1]'(by omega) = ι (fan'[s + 1]'hs) := by
                    simp only [fan]
                    rw [List.getElem_append_left hs2, List.getElem_map]
                  change isCyc w_next (fan[s]'(by omega)) (fan[s + 1]'(by omega)) (cspe_mapTri ι t')
                  rw [h1, h2, ← hEmbWNext]
                  exact hIsCycMap w'_next _ _ t' hCyc'
              · rintro ⟨r, hr, hCyc⟩
                exact hInTriOfCyc w_next _ _ t hCyc
            · refine ⟨a', b', hab', by omega, ?_⟩
              intro r
              by_cases hr_lt : r.val < L'
              · have hr_map : r.val < (fan'.map ι).length := by omega
                have hGetR : fan[r.val]'r.isLt = ι (fan'[r.val]'hr_lt) := by
                  simp only [fan]
                  rw [List.getElem_append_left hr_map, List.getElem_map]
                rw [hGetR, hRkEmb, ← hEmbWNext, hRkEmb]
                exact hIntF' ⟨r.val, hr_lt⟩
              · have hr_eq : r.val = L' := by omega
                have hge : (fan'.map ι).length ≤ r.val := by omega
                have hGetW : fan[r.val]'r.isLt = w := by
                  simp only [fan]
                  rw [List.getElem_append_right hge, hSingletonGet w]
                rw [hGetW, hr_eq]
                have hNotLt : ¬ rk w < rk w_next := by
                  have := hRkLtW w_next hw_next_ne
                  omega
                exact ⟨fun h => absurd h hNotLt, fun h => by omega⟩
          · 
            let i' : Fin m' := π i hiw
            have hEmbI' : ι i' = i := hEmbProj i hiw
            have hi'_pos : 0 < i'.val := (hPosProj i hiw).mpr hi_pos
            have hi'_ne_prev : i' ≠ w'_prev := by
              intro h
              exact hip (by rw [← hEmbI', h, hEmbWPrev])
            have hi'_ne_next : i' ≠ w'_next := by
              intro h
              exact hin (by rw [← hEmbI', h, hEmbWNext])
            obtain ⟨fan', hLenF', hNodup', hAvoid', hFirst', hLast', hTriF', a', b', hab', hbF', hIntF'⟩ :=
              hFans' i' hi'_pos
            let fan : List (Fin m) := fan'.map ι
            have hLenF : fan.length = fan'.length := List.length_map _
            have hF'0 : fan'[0]'(by omega) = succM' i' :=
              hGetOfSome fan' 0 (by omega) _ hFirst'
            have hF'Last : fan'[fan'.length - 1]'(by omega) = predM' i' :=
              hGetOfSome fan' (fan'.length - 1) (by omega) _ hLast'
            refine ⟨fan, by omega, hNodup'.map hEmbInj, ?_, ?_, ?_, ?_, ?_⟩
            · intro u hu
              rcases List.mem_map.mp hu with ⟨u', hu'_mem, rfl⟩
              intro hEq
              rw [← hEmbI'] at hEq
              exact hAvoid' u' hu'_mem (hEmbInj hEq)
            · refine hSomeOfGet fan 0 (by omega) (succM i) ?_
              simp only [fan, List.getElem_map]
              rw [hF'0, hSuccEmb i' hi'_ne_prev, hEmbI']
            · refine hSomeOfGet fan (fan.length - 1) (by omega) (predM i) ?_
              rw [hGetCongrFin fan (fan.length - 1) (fan'.length - 1) (by omega) (by omega) (by omega)]
              simp only [fan, List.getElem_map]
              rw [hF'Last, hPredEmb i' hi'_ne_next, hEmbI']
            · intro t ht
              rw [hEarEq, List.mem_cons] at ht
              constructor
              · intro hit
                rcases ht with rfl | hmap
                · rcases hit with h1 | h2 | h3
                  · exact absurd h1 hip
                  · exact absurd h2 hiw
                  · exact absurd h3 hin
                · rcases List.mem_map.mp hmap with ⟨t', ht'_mem, rfl⟩
                  rw [← hEmbI'] at hit
                  have hit' : inTri i' t' := (hInTriMap i' t').mp hit
                  obtain ⟨s, hs, hCyc'⟩ := (hTriF' t' ht'_mem).mp hit'
                  refine ⟨s, by omega, ?_⟩
                  simp only [fan, List.getElem_map]
                  change isCyc i (ι (fan'[s]'(Nat.lt_of_succ_lt hs))) (ι (fan'[s + 1]'hs)) (cspe_mapTri ι t')
                  rw [← hEmbI']
                  exact hIsCycMap i' _ _ t' hCyc'
              · rintro ⟨r, hr, hCyc⟩
                exact hInTriOfCyc i _ _ t hCyc
            · refine ⟨a', b', hab', by omega, ?_⟩
              intro r
              have hr_lt : r.val < fan'.length := by omega
              simp only [fan, List.getElem_map]
              rw [hRkEmb, ← hEmbI', hRkEmb]
              exact hIntF' ⟨r.val, hr_lt⟩
    · 
      intro k
      by_cases hkp : k = w_prev
      · rw [hkp]
        refine ⟨t₀, ?_, Or.inl rfl, ?_⟩
        · rw [hEarEq]; exact List.mem_cons_self
        · change inTri (succM w_prev) t₀
          rw [hSuccWPrev]
          exact Or.inr (Or.inl rfl)
      · by_cases hkw : k = w
        · rw [hkw]
          refine ⟨t₀, ?_, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
          rw [hEarEq]; exact List.mem_cons_self
        · let k' : Fin m' := π k hkw
          have hEmbK' : ι k' = k := hEmbProj k hkw
          have hk'_ne : k' ≠ w'_prev := by
            intro h
            exact hkp (by rw [← hEmbK', h, hEmbWPrev])
          obtain ⟨t', ht'_mem, hk'_in, hkn'_in⟩ := hBdryCov' k'
          refine ⟨cspe_mapTri ι t', ?_, ?_, ?_⟩
          · rw [hEarEq]
            exact List.mem_cons_of_mem _ (List.mem_map_of_mem ht'_mem)
          · change inTri k (cspe_mapTri ι t')
            rw [← hEmbK']
            exact (hInTriMap k' t').mpr hk'_in
          · change inTri (succM k) (cspe_mapTri ι t')
            rw [← hEmbK', ← hSuccEmb k' hk'_ne]
            exact (hInTriMap (succM' k') t').mpr hkn'_in
    · 
      intro u v huv hUniq
      obtain ⟨t_star, ⟨ht_mem, hu_in, hv_in⟩, hOnly⟩ := hUniq
      have hNotChord : ¬ ((u = w_prev ∧ v = w_next) ∨ (u = w_next ∧ v = w_prev)) := by
        intro hCh
        obtain ⟨t'_cov, ht'_cov_mem, hp_in, hn_in⟩ := hBdryCov' w'_prev
        have hn_in' : inTri w'_next t'_cov := by
          rw [← hSuccW'Prev]
          exact hn_in
        let t_cov := cspe_mapTri ι t'_cov
        have ht_cov_mem : t_cov ∈ ear_idx := by
          rw [hEarEq]
          exact List.mem_cons_of_mem _ (List.mem_map_of_mem ht'_cov_mem)
        have ht0_mem : t₀ ∈ ear_idx := by
          rw [hEarEq]
          exact List.mem_cons_self
        have hp_cov : inTri w_prev t_cov := by
          rw [← hEmbWPrev]
          exact (hInTriMap w'_prev t'_cov).mpr hp_in
        have hn_cov : inTri w_next t_cov := by
          rw [← hEmbWNext]
          exact (hInTriMap w'_next t'_cov).mpr hn_in'
        have ht0_uv : inTri u t₀ ∧ inTri v t₀ := by
          rcases hCh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
          · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
        have htcov_uv : inTri u t_cov ∧ inTri v t_cov := by
          rcases hCh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hp_cov, hn_cov⟩
          · exact ⟨hn_cov, hp_cov⟩
        have hEq0 : t₀ = t_star := hOnly t₀ ⟨ht0_mem, ht0_uv.1, ht0_uv.2⟩
        have hEq1 : t_cov = t_star := hOnly t_cov ⟨ht_cov_mem, htcov_uv.1, htcov_uv.2⟩
        have hEq01 : t_cov = t₀ := hEq1.trans hEq0.symm
        exact hEmbNe t'_cov.2.1 (congrArg (fun p => p.2.1) hEq01)
      suffices hAdj : v = succM u ∨ u = succM v by
        rcases hAdj with h1 | h2
        · left; exact congrArg Fin.val h1
        · right; exact congrArg Fin.val h2
      rw [hEarEq, List.mem_cons] at ht_mem
      rcases ht_mem with rfl | hmap
      · 
        rcases hu_in with rfl | rfl | rfl <;> rcases hv_in with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact Or.inl hSuccWPrev.symm
        · exact absurd (Or.inl ⟨rfl, rfl⟩) hNotChord
        · exact Or.inr hSuccWPrev.symm
        · exact absurd rfl huv
        · exact Or.inl rfl
        · exact absurd (Or.inr ⟨rfl, rfl⟩) hNotChord
        · exact Or.inr rfl
        · exact absurd rfl huv
      · 
        rcases List.mem_map.mp hmap with ⟨t'₀, ht'₀_mem, hEq_star⟩
        rw [← hEq_star] at hu_in hv_in
        have hu_ne : u ≠ w := fun h => hNotWInMap t'₀ (h ▸ hu_in)
        have hv_ne : v ≠ w := fun h => hNotWInMap t'₀ (h ▸ hv_in)
        let u' : Fin m' := π u hu_ne
        let v' : Fin m' := π v hv_ne
        have hEmbU' : ι u' = u := hEmbProj u hu_ne
        have hEmbV' : ι v' = v := hEmbProj v hv_ne
        have huv' : u' ≠ v' := fun h => huv (by rw [← hEmbU', ← hEmbV', h])
        have hu'_in : inTri u' t'₀ := (hInTriMap u' t'₀).mp (hEmbU' ▸ hu_in)
        have hv'_in : inTri v' t'₀ := (hInTriMap v' t'₀).mp (hEmbV' ▸ hv_in)
        have hUniq' : ∃! t' : Fin m' × Fin m' × Fin m',
            t' ∈ ear_idx' ∧ inTri u' t' ∧ inTri v' t' := by
          refine ⟨t'₀, ⟨ht'₀_mem, hu'_in, hv'_in⟩, ?_⟩
          intro t'₁ ⟨ht'₁_mem, hu'₁, hv'₁⟩
          have hMem₁ : cspe_mapTri ι t'₁ ∈ ear_idx := by
            rw [hEarEq]
            exact List.mem_cons_of_mem _ (List.mem_map_of_mem ht'₁_mem)
          have hu₁ : inTri u (cspe_mapTri ι t'₁) := by
            rw [← hEmbU']
            exact (hInTriMap u' t'₁).mpr hu'₁
          have hv₁ : inTri v (cspe_mapTri ι t'₁) := by
            rw [← hEmbV']
            exact (hInTriMap v' t'₁).mpr hv'₁
          have hMapEq : cspe_mapTri ι t'₁ = cspe_mapTri ι t'₀ :=
            (hOnly (cspe_mapTri ι t'₁) ⟨hMem₁, hu₁, hv₁⟩).trans hEq_star.symm
          exact hMapTriInj hMapEq
        have hAdj' := hUniqEdge' u' v' huv' hUniq'
        rcases hAdj' with h1 | h2
        · have hv'_eq : v' = succM' u' := Fin.ext h1
          have hu'_ne_prev : u' ≠ w'_prev := by
            intro hp
            have hv'_next : v' = w'_next := by rw [hv'_eq, hp, hSuccW'Prev]
            exact hNotChord (Or.inl ⟨by rw [← hEmbU', hp, hEmbWPrev],
              by rw [← hEmbV', hv'_next, hEmbWNext]⟩)
          left
          rw [← hEmbV', ← hEmbU', hv'_eq, hSuccEmb u' hu'_ne_prev]
        · have hu'_eq : u' = succM' v' := Fin.ext h2
          have hv'_ne_prev : v' ≠ w'_prev := by
            intro hp
            have hu'_next : u' = w'_next := by rw [hu'_eq, hp, hSuccW'Prev]
            exact hNotChord (Or.inr ⟨by rw [← hEmbU', hu'_next, hEmbWNext],
              by rw [← hEmbV', hp, hEmbWPrev]⟩)
          right
          rw [← hEmbU', ← hEmbV', hu'_eq, hSuccEmb v' hv'_ne_prev]


theorem ccw_simple_poly_nonroot_ear_shelling : WindingEngineSpec →
    ∀ (P : List (ℝ × ℝ)),
      IsSimplePoly2D P →
      0 < ((List.finRange P.length).map (fun i =>
        det2D (P[i.val]'i.isLt)
          (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))).sum →
      ∃ (ear_idx : List (Fin P.length × Fin P.length × Fin P.length))
        (rk : Fin P.length → ℕ),
        EarShellSpec P ear_idx rk ∧
        (∀ k : Fin P.length,
          let kn : Fin P.length := ⟨(k.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
          ∃ t ∈ ear_idx,
            (k = t.1 ∨ k = t.2.1 ∨ k = t.2.2) ∧
            (kn = t.1 ∨ kn = t.2.1 ∨ kn = t.2.2)) ∧
        (∀ u v : Fin P.length,
          u ≠ v →
          (∃! t : Fin P.length × Fin P.length × Fin P.length,
            t ∈ ear_idx ∧
            (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) ∧
            (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2)) →
          v.val = (u.val + 1) % P.length ∨ u.val = (v.val + 1) % P.length) :=
by
  intro hWind P₀ hSimple₀ hShoe₀
  have hShoe₀' : 0 < cspe_shoelace P₀ := by
    dsimp [cspe_shoelace]
    simpa using hShoe₀
  obtain ⟨hBaseTri, hMergeTri, hRotTri⟩ := base_merge_and_rotate_poly_triangulation hWind
  obtain ⟨hShoe3, hShoeRot, hShoeSplit, hExtractPosEar⟩ := shoelace_chord_lift_and_ccw_nonroot_ear
  obtain ⟨hCombBase, hCombStep⟩ := nonroot_ear_comb_shelling_base_and_step

  have hGetCongr : ∀ (L : List (ℝ × ℝ)) (k₁ k₂ : ℕ) (h₁ : k₁ < L.length) (h₂ : k₂ < L.length),
      k₁ = k₂ → L[k₁]'h₁ = L[k₂]'h₂ := by
    intro L k₁ k₂ h₁ h₂ hk
    subst hk
    rfl

  have hBiUnionAppend : ∀ L₁ L₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (⋃ t ∈ L₁ ++ L₂, triHull2D t) = (⋃ t ∈ L₁, triHull2D t) ∪ (⋃ t ∈ L₂, triHull2D t) := by
    intro L₁ L₂
    ext x
    simp only [Set.mem_iUnion, List.mem_append, Set.mem_union]
    constructor
    · rintro ⟨t, ht₁ | ht₂, hx⟩
      · exact Or.inl ⟨t, ht₁, hx⟩
      · exact Or.inr ⟨t, ht₂, hx⟩
    · rintro (⟨t, ht₁, hx⟩ | ⟨t, ht₂, hx⟩)
      · exact ⟨t, Or.inl ht₁, hx⟩
      · exact ⟨t, Or.inr ht₂, hx⟩

  have hMeistersShoe : ∀ (M : ℕ) (Q : List (ℝ × ℝ)),
      Q.length = M → IsSimplePoly2D Q →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        tris ≠ [] ∧
        PolyTriangulationData Q ε tris ∧
        cspe_shoelace Q = (tris.map (fun t => det2D (t.2.1 - t.1) (t.2.2 - t.1))).sum ∧
        (Q.length = 3 →
          ∀ (h0 : 0 < Q.length) (h1 : 1 < Q.length) (h2 : 2 < Q.length),
            det2D (Q[1]'h1 - Q[0]'h0) (Q[2]'h2 - Q[0]'h0) ≠ 0 ∧
            triHull2D (Q[0]'h0, Q[1]'h1, Q[2]'h2) ⊆ ⋃ t ∈ tris, triHull2D t) ∧
        (4 ≤ Q.length → cspe_HasTwoBoundedEars Q (⋃ t ∈ tris, triHull2D t)) := by
    intro M
    refine Nat.strong_induction_on M ?_
    intro M ih Q hLenM hSimpleQ
    have hLen3 : 3 ≤ Q.length := hSimpleQ.1
    by_cases hLen4 : 4 ≤ Q.length
    · obtain ⟨u, d, ε, hu, hd2, hdM, hε, hSplitProps⟩ :=
        meisters_rotated_head_chord_split hWind Q hSimpleQ hLen4
      let Q' := rotList2D Q u
      let Q₁ := chordPolyLeft Q' d
      let Q₂ := chordPolyRight Q' d
      obtain ⟨hSimpQ', hSimpQ₁, hSimpQ₂, hChordProps⟩ := hSplitProps
      have hLenQ' : Q'.length = Q.length := by
        dsimp [Q', rotList2D]
        rw [List.length_append, List.length_drop, List.length_take]
        omega
      have hLenQ₁ : Q₁.length = d + 1 := by
        dsimp [Q₁, chordPolyLeft]
        rw [List.length_take]
        omega
      have hLenQ₂ : Q₂.length = Q'.length - d + 1 := by
        rcases hQ' : Q' with _ | ⟨x₀, xs⟩
        · rw [hQ'] at hLenQ'; simp at hLenQ'; omega
        · dsimp [Q₂]
          rw [hQ']
          simp [chordPolyRight]
      have h0' : 0 < Q'.length := by omega
      have hd' : d < Q'.length := by omega
      obtain ⟨hDisjOpen, hChordW, ⟨x₁, hx₁_not, hwx₁⟩, ⟨x₂, hx₂_not, hwx₂⟩, hExcl1, hExcl2⟩ :=
        hChordProps h0' hd'
      obtain ⟨ε₁, tris₁, hne₁, hPT₁, hShoe₁, hBase₁, hEars₁⟩ :=
        ih Q₁.length (by omega) Q₁ rfl hSimpQ₁
      obtain ⟨ε₂, tris₂, hne₂, hPT₂, hShoe₂, hBase₂, hEars₂⟩ :=
        ih Q₂.length (by omega) Q₂ rfl hSimpQ₂
      have hε_ne0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> omega
      have hε₁_eq : ε₁ = ε := by
        have h1 := (hPT₁.2.2.2.2.1 x₁ hx₁_not).2
        rw [hwx₁] at h1
        rcases h1 with h0_eq | heq
        · exact absurd h0_eq hε_ne0
        · exact heq.symm
      have hε₂_eq : ε₂ = ε := by
        have h2 := (hPT₂.2.2.2.2.1 x₂ hx₂_not).2
        rw [hwx₂] at h2
        rcases h2 with h0_eq | heq
        · exact absurd h0_eq hε_ne0
        · exact heq.symm
      rw [hε₁_eq] at hPT₁
      rw [hε₂_eq] at hPT₂
      obtain ⟨hPT_Q', hInterD⟩ :=
        hMergeTri Q' d ε tris₁ tris₂ hd2 (by omega) hε hSimpQ' hSimpQ₁ hSimpQ₂
          h0' hd' hDisjOpen hChordW hExcl1 hExcl2 hPT₁ hPT₂
      have hPT_Q : PolyTriangulationData Q ε (tris₁ ++ tris₂) :=
        hRotTri Q u hLen3 hu ε (tris₁ ++ tris₂) hPT_Q'
      refine ⟨ε, tris₁ ++ tris₂, ?_, hPT_Q, ?_, ?_, ?_⟩
      · intro hNil
        exact hne₁ (List.append_eq_nil_iff.mp hNil).1
      · have hRotShoe := (hShoeRot Q u ∅ hLen3 hu).1
        have hSplitShoe := (hShoeSplit Q' d (⋃ t ∈ tris₁, triHull2D t)
          (⋃ t ∈ tris₂, triHull2D t) hd2 (by omega) hSimpQ').1
        rw [← hRotShoe, ← hSplitShoe, hShoe₁, hShoe₂, List.map_append, List.sum_append]
      · intro h3; omega
      · intro _
        rw [hBiUnionAppend]
        have hEarsQ' :=
          (hShoeSplit Q' d (⋃ t ∈ tris₁, triHull2D t) (⋃ t ∈ tris₂, triHull2D t)
            hd2 (by omega) hSimpQ').2 h0' hd' hDisjOpen
            hPT₁.2.2.2.1 hPT₂.2.2.2.1 hInterD hBase₁ hEars₁ hBase₂ hEars₂
        exact (hShoeRot Q u ((⋃ t ∈ tris₁, triHull2D t) ∪ (⋃ t ∈ tris₂, triHull2D t))
          hLen3 hu).2 hLen4 hEarsQ'
    · have h3 : Q.length = 3 := by omega
      obtain ⟨ε, hPT⟩ := hBaseTri Q h3 hSimpleQ
      let t₀ := (Q[0]'(by omega), Q[1]'(by omega), Q[2]'(by omega))
      refine ⟨ε, [t₀], List.cons_ne_nil _ _, hPT, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, t₀]
        exact hShoe3 Q h3 (by omega) (by omega) (by omega)
      · intro _ h0 h1 h2
        have ht₀_eq : (Q[0]'h0, Q[1]'h1, Q[2]'h2) = t₀ := rfl
        rw [ht₀_eq]
        refine ⟨?_, Set.subset_biUnion_of_mem (List.mem_singleton.mpr rfl)⟩
        have hpos := (hPT.2.1 t₀ (List.mem_singleton.mpr rfl)).2.2.2
        intro hdet0
        rw [hdet0, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      · intro h4; omega

  have hPosMulShoe : ∀ (Q : List (ℝ × ℝ)) (ε : ℤ)
      (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      tris ≠ [] →
      PolyTriangulationData Q ε tris →
      cspe_shoelace Q = (tris.map (fun t => det2D (t.2.1 - t.1) (t.2.2 - t.1))).sum →
      0 < (ε : ℝ) * cspe_shoelace Q := by
    intro Q ε tris hne hPT hShoeSum
    rw [hShoeSum, ← List.sum_map_mul_left tris (fun t => det2D (t.2.1 - t.1) (t.2.2 - t.1)) (ε : ℝ)]
    refine List.sum_pos _ ?_ (by simpa using hne)
    intro y hy
    rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
    exact (hPT.2.1 t ht).2.2.2

  have hShoeOfPosWinding : ∀ (Q : List (ℝ × ℝ)),
      IsSimplePoly2D Q →
      (∃ x₀ : ℝ × ℝ, x₀ ∉ polyEdgeSet2D Q ∧ wRay Q x₀ = 1) →
      0 < cspe_shoelace Q := by
    intro Q hSimpQ ⟨x₀, hx₀_not, hwx₀⟩
    obtain ⟨ε, tris, hne, hPT, hShoeSum, _, _⟩ := hMeistersShoe Q.length Q rfl hSimpQ
    have hMulPos := hPosMulShoe Q ε tris hne hPT hShoeSum
    have h1 := (hPT.2.2.2.2.1 x₀ hx₀_not).2
    rw [hwx₀] at h1
    have hε1 : ε = 1 := by omega
    subst hε1
    simpa using hMulPos

  have hCCWEarPkg : ∀ (Q : List (ℝ × ℝ)),
      IsSimplePoly2D Q →
      0 < cspe_shoelace Q →
      (∀ x : ℝ × ℝ, wRay Q x = 0 ∨ wRay Q x = 1) ∧
      (4 ≤ Q.length →
        ∃ w : Fin Q.length,
          0 < w.val ∧
          IsStrictEmptyEarSq4 Q w ∧
          0 < det2D
            (Q[w.val]'w.isLt -
              Q[(w.val + Q.length - 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt w.isLt)))
            (Q[(w.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt w.isLt)) -
              Q[(w.val + Q.length - 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt w.isLt)))) := by
    intro Q hSimpQ hShoePos
    obtain ⟨ε, tris, hne, hPT, hShoeSum, _, hEars⟩ := hMeistersShoe Q.length Q rfl hSimpQ
    have hMulPos := hPosMulShoe Q ε tris hne hPT hShoeSum
    have hε1 : ε = 1 := by
      rcases hPT.1 with h1 | hm1
      · exact h1
      · exfalso
        rw [hm1] at hMulPos
        norm_num at hMulPos
        linarith
    subst hε1
    refine ⟨hPT.2.2.2.2.2 rfl, fun hLen4 => ?_⟩
    exact hExtractPosEar hWind Q tris hSimpQ hLen4 hPT (hEars hLen4)

  have hShellInd : ∀ (m : ℕ) (P : List (ℝ × ℝ)),
      P.length = m →
      IsSimplePoly2D P →
      0 < cspe_shoelace P →
      ∃ (ear_idx : List (Fin P.length × Fin P.length × Fin P.length))
        (rk : Fin P.length → ℕ),
        PolyTriangulationData P 1 (ear_idx.map (eval2DTri P)) ∧
        IsConforming2DTriList (ear_idx.map (eval2DTri P)) ∧
        cspe_CombEarShelling P.length ear_idx rk := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih P hLenM hSimpleP hShoeP
    by_cases hLen4 : 4 ≤ P.length
    · obtain ⟨hBinP, hEarEx⟩ := hCCWEarPkg P hSimpleP hShoeP
      obtain ⟨w, hw_pos, hEar, hDetPos⟩ := hEarEx hLen4
      let hn : 0 < P.length := Nat.zero_lt_of_lt w.isLt
      let a := P[(w.val + P.length - 1) % P.length]'(Nat.mod_lt _ hn)
      let b := P[w.val]'w.isLt
      let c := P[(w.val + 1) % P.length]'(Nat.mod_lt _ hn)
      let P' := P.eraseIdx w.val
      obtain ⟨hSimpleP', hPosW', hPaste⟩ :=
        nonroot_ear_erase_and_conforming_tri_step hWind P w hSimpleP hLen4 hBinP hw_pos hEar hDetPos
      have hShoeP' : 0 < cspe_shoelace P' := hShoeOfPosWinding P' hSimpleP' hPosW'
      have hm' : P'.length + 1 = P.length := List.length_eraseIdx_add_one w.isLt
      obtain ⟨ear_idx', rk', hPT', hConf', hComb'⟩ :=
        ih P'.length (by omega) P' rfl hSimpleP' hShoeP'
      let ear_idx := cspe_stepEarIdx hm' w ear_idx'
      let rk := cspe_stepRk hm' w rk'
      have hComb : cspe_CombEarShelling P.length ear_idx rk :=
        hCombStep P'.length P.length hm' hLen4 w hw_pos ear_idx' rk' hComb'
      have hGetEmb : ∀ r : Fin P'.length,
          P[(cspe_embFin hm' w r).val]'(cspe_embFin hm' w r).isLt = P'[r.val]'r.isLt := by
        intro r
        dsimp only [P', cspe_embFin, cspe_embNat]
        rw [List.getElem_eraseIdx]
        split_ifs with hlt
        · rfl
        · rfl
      have hEvalMap : ear_idx.map (eval2DTri P) = (a, b, c) :: ear_idx'.map (eval2DTri P') := by
        dsimp only [ear_idx, cspe_stepEarIdx]
        rw [List.map_cons, List.map_map]
        congr 1
        refine List.map_congr_left ?_
        intro t' _
        dsimp only [Function.comp_apply, eval2DTri, cspe_mapTri]
        rw [hGetEmb t'.1, hGetEmb t'.2.1, hGetEmb t'.2.2]
      let k_new : Fin P'.length := ⟨w.val - 1, by omega⟩
      let kn_new : Fin P'.length :=
        ⟨(k_new.val + 1) % P'.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k_new.isLt)⟩
      have hk_eq_a : P'[k_new.val]'k_new.isLt = a := by
        rw [← hGetEmb k_new]
        refine hGetCongr P _ _ _ _ ?_
        dsimp only [k_new, cspe_embFin, cspe_embNat]
        rw [ite_eq_left (by omega)]
        have hsum : w.val + P.length - 1 = (w.val - 1) + P.length := by omega
        have hlt_P : w.val - 1 < P.length := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_P]
      have hkn_eq_c : P'[kn_new.val]'kn_new.isLt = c := by
        rw [← hGetEmb kn_new]
        refine hGetCongr P _ _ _ _ ?_
        have hk1 : k_new.val + 1 = w.val := by dsimp [k_new]; omega
        dsimp only [kn_new, cspe_embFin, cspe_embNat]
        rw [hk1]
        by_cases hw_lt : w.val < P'.length
        · have hmod1 : w.val % P'.length = w.val := Nat.mod_eq_of_lt hw_lt
          have hmod2 : (w.val + 1) % P.length = w.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod1, ite_eq_right (Nat.lt_irrefl _), hmod2]
        · have hw_eq : w.val = P'.length := by omega
          rw [hw_eq, Nat.mod_self, ite_eq_left (by omega), hm', Nat.mod_self]
      obtain ⟨idx_star, hidx_mem, hk_in, hkn_in⟩ := hComb'.2.2.2.2.1 k_new
      have ht_star_ex : ∃ t_star ∈ ear_idx'.map (eval2DTri P'),
          a ∈ ({t_star.1, t_star.2.1, t_star.2.2} : Set (ℝ × ℝ)) ∧
          c ∈ ({t_star.1, t_star.2.1, t_star.2.2} : Set (ℝ × ℝ)) := by
        refine ⟨eval2DTri P' idx_star, List.mem_map_of_mem hidx_mem, ?_, ?_⟩
        · rw [← hk_eq_a]
          dsimp only [eval2DTri]
          rcases hk_in with h1 | h2 | h3
          · left; exact congrArg (fun j : Fin P'.length => P'[j.val]'j.isLt) h1
          · right; left; exact congrArg (fun j : Fin P'.length => P'[j.val]'j.isLt) h2
          · right; right; exact congrArg (fun j : Fin P'.length => P'[j.val]'j.isLt) h3
        · rw [← hkn_eq_c]
          dsimp only [eval2DTri]
          rcases hkn_in with h1 | h2 | h3
          · left; exact congrArg (fun j : Fin P'.length => P'[j.val]'j.isLt) h1
          · right; left; exact congrArg (fun j : Fin P'.length => P'[j.val]'j.isLt) h2
          · right; right; exact congrArg (fun j : Fin P'.length => P'[j.val]'j.isLt) h3
      obtain ⟨hPT_P, hConf_P⟩ := hPaste (ear_idx'.map (eval2DTri P')) hPT' hConf' ht_star_ex
      rw [← hEvalMap] at hPT_P hConf_P
      exact ⟨ear_idx, rk, hPT_P, hConf_P, hComb⟩
    · have h3 : P.length = 3 := by
        have hge3 := hSimpleP.1
        omega
      let ear_idx : List (Fin P.length × Fin P.length × Fin P.length) :=
        [(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)]
      let rk : Fin P.length → ℕ := fun i => i.val
      have hComb : cspe_CombEarShelling P.length ear_idx rk := hCombBase P.length h3
      obtain ⟨ε, hPT⟩ := hBaseTri P h3 hSimpleP
      let T₀ := (P[0]'(by omega), P[1]'(by omega), P[2]'(by omega))
      have hMapEq : ear_idx.map (eval2DTri P) = [T₀] := rfl
      have hDetEq : det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) = cspe_shoelace P :=
        (hShoe3 P h3 (by omega) (by omega) (by omega)).symm
      have hDetPos : 0 < det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) := by
        rw [hDetEq]
        exact hShoeP
      have hMulPos := (hPT.2.1 T₀ (List.mem_singleton.mpr rfl)).2.2.2
      have hε1 : ε = 1 := by
        rcases hPT.1 with h1 | hm1
        · exact h1
        · exfalso
          rw [hm1] at hMulPos
          norm_num at hMulPos
          linarith
      subst hε1
      have hConf : IsConforming2DTriList [T₀] := by
        refine ⟨List.cons_ne_nil _ _, ?_, List.pairwise_singleton _ _, ?_⟩
        · intro t ht
          rw [List.mem_singleton.mp ht]
          exact hDetPos
        · intro t₁ ht₁ t₂ ht₂
          rw [List.mem_singleton.mp ht₁, List.mem_singleton.mp ht₂, Set.inter_self, Set.inter_self]
          rfl
      refine ⟨ear_idx, rk, ?_, ?_, hComb⟩
      · rwa [hMapEq]
      · rwa [hMapEq]

  obtain ⟨ear_idx, rk, hPT, hConf, hComb⟩ := hShellInd P₀.length P₀ rfl hSimple₀ hShoe₀'
  obtain ⟨hLen, hRk0, hBij, hFans, hBdryCov, hUniqEdge⟩ := hComb
  exact ⟨ear_idx, rk, ⟨hLen, hPT, hConf, hRk0, hBij, hFans⟩, hBdryCov, hUniqEdge⟩

