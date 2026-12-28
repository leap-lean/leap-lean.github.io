import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part59

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zero_saddle_reeb_sweep_and_slab_cycles (K : List (R3 × R3 × R3))
    (hConf : IsConformingTriList K)
    (hMan : PolySphereManifoldSpec K)
    (hGen : IsGenericHeightDir K (BraidClosure.mkR3 0 0 1))
    (hZero : sphereSaddleMult K (BraidClosure.mkR3 0 0 1) = 0) :
    ∃ (verts : List R3) (C : ℕ → List (R3 × R3)),
      4 ≤ verts.length ∧
      verts.Nodup ∧
      (∀ v, v ∈ verts ↔ v ∈ surfVertFinset K) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < verts.length,
        (verts[k]'(Nat.lt_of_succ_lt hk)) 2 < (verts[k + 1]'hk) 2) ∧
      (∀ k : ℕ, ∀ hk1 : k + 1 < verts.length,
        StradEdgeCycleAt K ((verts[k]'(Nat.lt_of_succ_lt hk1)) 2) ((verts[k + 1]'hk1) 2) (C k)) ∧
      (∀ h0 : 0 < verts.length, ∀ e ∈ C 0, e.1 = verts[0]'h0) ∧
      (∀ hN : verts.length - 1 < verts.length, ∀ e ∈ C (verts.length - 2),
        e.2 = verts[verts.length - 1]'hN) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ hk1 : k + 1 < verts.length,
        VertexLinkSplitAt (verts[k]'(Nat.lt_of_succ_lt hk1)) (C (k - 1)) (C k)) :=
by
  classical
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hInnerE2 : ∀ d : R3, inner ℝ e₂ d = d 2 := by
    intro d
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [e₂, BraidClosure.mkR3]
  have hMemFinset : ∀ v : R3, v ∈ surfVertFinset K ↔ v ∈ K.flatMap surfTriVertList := by
    intro v
    dsimp only [surfVertFinset]
    exact @List.mem_toFinset R3 (Classical.decEq R3) (K.flatMap surfTriVertList) v
  have hTriVertInFinset : ∀ t ∈ K, ∀ v ∈ surfTriVerts t, v ∈ surfVertFinset K := by
    intro t ht v hv
    rw [hMemFinset]
    have hv_list : v ∈ surfTriVertList t := by
      simpa [surfTriVerts, surfTriVertList] using hv
    exact List.mem_flatMap.mpr ⟨t, ht, hv_list⟩
  have hFinsetExistsTri : ∀ v ∈ surfVertFinset K, ∃ t ∈ K, v ∈ surfTriVerts t := by
    intro v hv
    rcases List.mem_flatMap.mp ((hMemFinset v).mp hv) with ⟨t, ht, hv_list⟩
    refine ⟨t, ht, ?_⟩
    simpa [surfTriVerts, surfTriVertList] using hv_list
  have hUniqueZ : ∀ u ∈ surfVertFinset K, ∀ w ∈ surfVertFinset K, u 2 = w 2 → u = w := by
    intro u hu w hw heq
    apply hGen.2 u ((hMemFinset u).mp hu) w ((hMemFinset w).mp hw)
    rw [hInnerE2, hInnerE2]
    exact heq

  let r : R3 → R3 → Prop := fun u v => u 2 ≤ v 2
  have hTot : Std.Total r := ⟨fun u v => le_total (u 2) (v 2)⟩
  have hTrans : IsTrans R3 r := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
  let verts : List R3 :=
    (surfVertFinset K).toList.mergeSort (fun u v => decide (r u v))
  have hPerm : verts.Perm (surfVertFinset K).toList :=
    List.mergeSort_perm (surfVertFinset K).toList (fun u v => decide (r u v))
  have hLenVertsEq : verts.length = (surfVertFinset K).card := by
    rw [hPerm.length_eq, Finset.length_toList]
  have hLen4 : 4 ≤ verts.length := by
    rw [hLenVertsEq]
    exact hMan.2.2.1
  have hNodupVerts : verts.Nodup :=
    hPerm.nodup_iff.mpr (Finset.nodup_toList _)
  have hMemVerts : ∀ v : R3, v ∈ verts ↔ v ∈ surfVertFinset K := by
    intro v
    exact hPerm.mem_iff.trans (Finset.mem_toList)
  have hPairwiseVerts : List.Pairwise r verts :=
    @List.pairwise_mergeSort' R3 r _ hTot hTrans (surfVertFinset K).toList

  have hVertsEq : ∀ (i j : ℕ) (hi : i < verts.length) (hj : j < verts.length),
      i = j → verts[i]'hi = verts[j]'hj := by
    intro i j hi hj hij
    subst hij
    rfl
  have hLtVerts : ∀ (i j : ℕ) (hij : i < j) (hj : j < verts.length),
      (verts[i]'(Nat.lt_trans hij hj)) 2 < (verts[j]'hj) 2 := by
    intro i j hij hj
    have hi : i < verts.length := Nat.lt_trans hij hj
    have hle : (verts[i]'hi) 2 ≤ (verts[j]'hj) 2 :=
      List.Pairwise.rel_get_of_lt hPairwiseVerts (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) hij
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hvi_mem : verts[i]'hi ∈ surfVertFinset K := (hMemVerts _).mp (List.getElem_mem hi)
      have hvj_mem : verts[j]'hj ∈ surfVertFinset K := (hMemVerts _).mp (List.getElem_mem hj)
      have hv_eq : verts[i]'hi = verts[j]'hj := hUniqueZ _ hvi_mem _ hvj_mem heq
      have hij_eq : i = j := (List.Nodup.getElem_inj_iff hNodupVerts).mp hv_eq
      omega
  have hStepLt : ∀ k : ℕ, ∀ hk : k + 1 < verts.length,
      (verts[k]'(Nat.lt_of_succ_lt hk)) 2 < (verts[k + 1]'hk) 2 :=
    fun k hk => hLtVerts k (k + 1) (Nat.lt_succ_self k) hk
  have hLeVerts : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < verts.length),
      (verts[i]'(Nat.lt_of_le_of_lt hij hj)) 2 ≤ (verts[j]'hj) 2 := by
    intro i j hij hj
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hLtVerts i j hlt hj)

  have hListMemIdx : ∀ (α : Type _) (L : List α) (x : α), x ∈ L →
      ∃ (j : ℕ) (hj : j < L.length), L[j]'hj = x := by
    intro α L
    induction L with
    | nil =>
      intro x hx
      cases hx
    | cons a as ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := ih x hmem
        exact ⟨j + 1, Nat.succ_lt_succ hj, rfl⟩

  have hSlabDichotomy : ∀ (k : ℕ) (hk1 : k + 1 < verts.length) (v : R3),
      v ∈ surfVertFinset K →
      v 2 ≤ (verts[k]'(Nat.lt_of_succ_lt hk1)) 2 ∨ (verts[k + 1]'hk1) 2 ≤ v 2 := by
    intro k hk1 v hv
    obtain ⟨j, hj, rfl⟩ := hListMemIdx R3 verts v ((hMemVerts v).mpr hv)
    by_cases hjk : j ≤ k
    · exact Or.inl (hLeVerts j k hjk (Nat.lt_of_succ_lt hk1))
    · exact Or.inr (hLeVerts (k + 1) j (by omega) hj)
  have hGapLoVerts : ∀ (k : ℕ) (hk1 : k + 1 < verts.length) (u : R3),
      u ∈ surfVertFinset K →
      u 2 < (verts[k + 1]'hk1) 2 →
      u 2 ≤ (verts[k]'(Nat.lt_of_succ_lt hk1)) 2 := by
    intro k hk1 u hu hlt
    rcases hSlabDichotomy k hk1 u hu with hle | hge
    · exact hle
    · linarith
  have hGapHiVerts : ∀ (k : ℕ) (hk2 : k + 2 < verts.length) (w : R3),
      w ∈ surfVertFinset K →
      (verts[k + 1]'(Nat.lt_of_succ_lt hk2)) 2 < w 2 →
      (verts[k + 2]'hk2) 2 ≤ w 2 := by
    intro k hk2 w hw hgt
    rcases hSlabDichotomy (k + 1) hk2 w hw with hle | hge
    · linarith
    · exact hge

  have hNoSaddle : ∀ v ∈ surfVertFinset K, surfMidTriCount K e₂ v < 4 := by
    intro v hv
    by_contra hge4
    have h4 : 4 ≤ surfMidTriCount K e₂ v := by omega
    have hv_sad : v ∈ surfSaddleFinset K e₂ := Finset.mem_filter.mpr ⟨hv, h4⟩
    have hsum : ∑ x ∈ surfSaddleFinset K e₂, (surfMidTriCount K e₂ x / 2 - 1) = 0 := hZero
    have hzero_v : surfMidTriCount K e₂ v / 2 - 1 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hsum v hv_sad
    omega

  obtain ⟨hFullLink, hArcSplit⟩ :=
    poly_sphere_link_cycle_and_zero_saddle_split K hConf hMan hGen
  obtain ⟨hBaseTube, hCapOff, hToStrad⟩ :=
    partial_reeb_tube_base_cap_and_strad_cycle K hConf hMan

  have hVisitedVertInFinset : ∀ (T₀ : List (R3 × R3 × R3)) (C₀ : List (R3 × R3))
      (z_a z_b : ℝ),
      PartialReebTubeAt K z_a z_b T₀ C₀ →
      ∀ (t : R3 × R3 × R3), InTubeVisited K T₀ C₀ t → t ∈ K := by
    intro T₀ C₀ z_a z_b hT t hVis
    rcases hVis with htT | htC
    · exact (hT.2.2.2.2.2.1 t htT).1
    · exact htC.1

  have hUpwardStep : ∀ (k : ℕ) (hk2 : k + 2 < verts.length)
      (T_k : List (R3 × R3 × R3)) (C_k : List (R3 × R3)),
      PartialReebTubeAt K
        ((verts[k]'(by omega)) 2) ((verts[k + 1]'(by omega)) 2) T_k C_k →
      ∃ p : List (R3 × R3 × R3) × List (R3 × R3),
        PartialReebTubeAt K
          ((verts[k + 1]'(by omega)) 2) ((verts[k + 2]'hk2) 2) p.1 p.2 ∧
        ((∃ e ∈ C_k, e.2 = verts[k + 1]'(by omega)) →
          VertexLinkSplitAt (verts[k + 1]'(by omega)) C_k p.2) ∧
        ((¬ ∃ e ∈ C_k, e.2 = verts[k + 1]'(by omega)) →
          p = (T_k, C_k)) ∧
        (∀ t : R3 × R3 × R3, InTubeVisited K T_k C_k t → InTubeVisited K p.1 p.2 t) ∧
        (∀ t : R3 × R3 × R3,
          InTubeVisited K p.1 p.2 t → ¬ InTubeVisited K T_k C_k t →
            ∀ w ∈ surfTriVerts t, (verts[k + 1]'(by omega)) 2 ≤ w 2) := by
    intro k hk2 T_k C_k hTube_k
    have hk0 : k < verts.length := by omega
    have hk1 : k + 1 < verts.length := by omega
    let v : R3 := verts[k + 1]'hk1
    have hv_fin : v ∈ surfVertFinset K := (hMemVerts v).mp (List.getElem_mem hk1)
    by_cases hHit : ∃ e ∈ C_k, e.2 = v
    · have hExLo : ∃ t₁ ∈ K, v ∈ surfTriVerts t₁ ∧ ∃ u₀ ∈ surfTriVerts t₁, u₀ 2 < v 2 := by
        rcases hHit with ⟨e_star, he_mem, he_snd⟩
        obtain ⟨idx, hidx, he_idx⟩ := hListMemIdx (R3 × R3) C_k e_star he_mem
        obtain ⟨_, ⟨t₁, ht₁_K, ht₁_verts⟩⟩ := hTube_k.2.2.2.2.1 ⟨idx, hidx⟩
        have he_bnds := hTube_k.2.2.2.1 e_star he_mem
        have hz_lt : (verts[k]'hk0) 2 < v 2 := hStepLt k hk1
        refine ⟨t₁, ht₁_K, ?_, e_star.1, ?_, by linarith [he_bnds.2.2.1]⟩
        · rw [ht₁_verts]
          left; right
          rw [he_idx]
          exact he_snd.symm
        · rw [ht₁_verts]
          left; left
          rw [he_idx]
      have hExHi : ∃ t₂ ∈ K, v ∈ surfTriVerts t₂ ∧ ∃ w₀ ∈ surfTriVerts t₂, v 2 < w₀ 2 := by
        by_contra hNoUp
        obtain ⟨lk, hLk⟩ := hFullLink v hv_fin
        have hLkLo : ∀ u ∈ lk, u 2 ≤ (verts[k]'hk0) 2 := by
          intro u hu_lk
          obtain ⟨idx, hidx, rfl⟩ := hListMemIdx R3 lk u hu_lk
          obtain ⟨t_u, ht_u_K, ht_u_verts⟩ := hLk.2.2.2.2 ⟨idx, hidx⟩
          have hv_in_tu : v ∈ surfTriVerts t_u := by
            rw [ht_u_verts]; left; rfl
          have hu_in_tu : lk[idx]'hidx ∈ surfTriVerts t_u := by
            rw [ht_u_verts]; right; left; rfl
          have hnot_gt : ¬ (v 2 < (lk[idx]'hidx) 2) := fun hgt =>
            hNoUp ⟨t_u, ht_u_K, hv_in_tu, lk[idx]'hidx, hu_in_tu, hgt⟩
          have hu_info := hLk.2.2.1 (lk[idx]'hidx) (List.getElem_mem hidx)
          have hu_ne_z : (lk[idx]'hidx) 2 ≠ v 2 := fun hz_eq =>
            hu_info.2 (hUniqueZ _ hu_info.1 v hv_fin hz_eq)
          have hu_lt_v : (lk[idx]'hidx) 2 < v 2 :=
            lt_of_le_of_ne (not_lt.mp hnot_gt) hu_ne_z
          exact hGapLoVerts k hk1 _ hu_info.1 hu_lt_v
        obtain ⟨hAllC_v, hAllVis_k⟩ :=
          hCapOff ((verts[k]'hk0) 2) (v 2) T_k C_k v lk hTube_k hv_fin rfl hHit hLk hLkLo
        let v_next : R3 := verts[k + 2]'hk2
        have hv_next_fin : v_next ∈ surfVertFinset K :=
          (hMemVerts v_next).mp (List.getElem_mem hk2)
        obtain ⟨t_next, ht_next_K, hv_in_tnext⟩ := hFinsetExistsTri v_next hv_next_fin
        have hz_k_lt_v : (verts[k]'hk0) 2 < v 2 := hStepLt k hk1
        have hz_v_lt_next : v 2 < v_next 2 := hStepLt (k + 1) hk2
        rcases hAllVis_k t_next ht_next_K with ht_in_T | ⟨_, i_c, ht_verts_c⟩
        · have hle := (hTube_k.2.2.2.2.2.1 t_next ht_in_T).2 v_next hv_in_tnext
          linarith
        · rw [ht_verts_c] at hv_in_tnext
          let e₀ := C_k[i_c.val]'i_c.isLt
          let e₁ := C_k[(i_c.val + 1) % C_k.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_c.isLt))
          have he₀_mem : e₀ ∈ C_k := List.getElem_mem _
          have he₁_mem : e₁ ∈ C_k := List.getElem_mem _
          rcases hv_in_tnext with (h_eq | h_eq) | (h_eq | h_eq)
          · have hb := (hTube_k.2.2.2.1 e₀ he₀_mem).2.2.1
            rw [← h_eq] at hb
            linarith
          · have heq : e₀.2 = v := hAllC_v e₀ he₀_mem
            rw [h_eq, heq] at hz_v_lt_next
            linarith
          · have hb := (hTube_k.2.2.2.1 e₁ he₁_mem).2.2.1
            rw [← h_eq] at hb
            linarith
          · have heq : e₁.2 = v := hAllC_v e₁ he₁_mem
            rw [h_eq, heq] at hz_v_lt_next
            linarith
      obtain ⟨down_u, up_w, hArc⟩ := hArcSplit v hv_fin (hNoSaddle v hv_fin) hExLo hExHi
      obtain ⟨T_hi, C_hi, hTube_hi, hSplit, hMono, hNewGe⟩ :=
        partial_reeb_tube_intermediate_split_step K hConf hMan hGen
          ((verts[k]'hk0) 2) ((verts[k + 2]'hk2) 2) v T_k C_k down_u up_w
          hv_fin (hStepLt k hk1) (hStepLt (k + 1) hk2)
          (hGapLoVerts k hk1) (hGapHiVerts k hk2) hTube_k hHit hArc
      exact ⟨(T_hi, C_hi), hTube_hi, fun _ => hSplit, fun hnh => absurd hHit hnh, hMono, hNewGe⟩
    · refine ⟨(T_k, C_k), ?_, fun hh => absurd hh hHit, fun _ => rfl, fun _ h => h,
          fun _ h nh => absurd h nh⟩
      have hz_k_lt_v : (verts[k]'hk0) 2 < v 2 := hStepLt k hk1
      have hz_v_lt_next : v 2 < (verts[k + 2]'hk2) 2 := hStepLt (k + 1) hk2
      refine ⟨hz_v_lt_next, hTube_k.2.1, hTube_k.2.2.1, ?_, hTube_k.2.2.2.2.1, ?_, ?_⟩
      · intro e he
        obtain ⟨he1_fin, he2_fin, he1_le, he2_ge⟩ := hTube_k.2.2.2.1 e he
        have he2_ne_v : e.2 ≠ v := fun heq => hHit ⟨e, he, heq⟩
        have he2_ne_z : v 2 ≠ e.2 2 := fun hzeq =>
          he2_ne_v (hUniqueZ e.2 he2_fin v hv_fin hzeq.symm)
        have hv_lt_e2 : v 2 < e.2 2 := lt_of_le_of_ne he2_ge he2_ne_z
        exact ⟨he1_fin, he2_fin, by linarith, hGapHiVerts k hk2 e.2 he2_fin hv_lt_e2⟩
      · intro t ht
        obtain ⟨htK, htw⟩ := hTube_k.2.2.2.2.2.1 t ht
        exact ⟨htK, fun w hw => le_trans (htw w hw) (le_of_lt hz_k_lt_v)⟩
      · intro t₀ ht₀ w hw_t₀ hw_le_v t ht hw_t
        have ht₀' : InTubeVisited K T_k C_k t₀ := ht₀
        have ht₀_K : t₀ ∈ K := hVisitedVertInFinset T_k C_k _ _ hTube_k t₀ ht₀'
        have hw_fin : w ∈ surfVertFinset K := hTriVertInFinset t₀ ht₀_K w hw_t₀
        have hw_ne_v : w ≠ v := by
          intro hweq
          rcases ht₀' with ht₀_T | ⟨_, i_c, ht₀_verts⟩
          · have hle := (hTube_k.2.2.2.2.2.1 t₀ ht₀_T).2 w hw_t₀
            rw [hweq] at hle
            linarith
          · rw [ht₀_verts] at hw_t₀
            let e₀ := C_k[i_c.val]'i_c.isLt
            let e₁ := C_k[(i_c.val + 1) % C_k.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_c.isLt))
            have he₀_mem : e₀ ∈ C_k := List.getElem_mem _
            have he₁_mem : e₁ ∈ C_k := List.getElem_mem _
            rcases hw_t₀ with (h_eq | h_eq) | (h_eq | h_eq)
            · have hb := (hTube_k.2.2.2.1 e₀ he₀_mem).2.2.1
              rw [← h_eq, hweq] at hb
              linarith
            · exact hHit ⟨e₀, he₀_mem, h_eq.symm.trans hweq⟩
            · have hb := (hTube_k.2.2.2.1 e₁ he₁_mem).2.2.1
              rw [← h_eq, hweq] at hb
              linarith
            · exact hHit ⟨e₁, he₁_mem, h_eq.symm.trans hweq⟩
        have hw_ne_z : w 2 ≠ v 2 := fun hzeq => hw_ne_v (hUniqueZ w hw_fin v hv_fin hzeq)
        have hw_lt_v : w 2 < v 2 := lt_of_le_of_ne hw_le_v hw_ne_z
        have hw_le_k : w 2 ≤ (verts[k]'hk0) 2 := hGapLoVerts k hk1 w hw_fin hw_lt_v
        exact hTube_k.2.2.2.2.2.2 t₀ ht₀ w hw_t₀ hw_le_k t ht hw_t

  have h0_lt : 0 < verts.length := by omega
  have h1_lt : 1 < verts.length := by omega
  let v₀ : R3 := verts[0]'h0_lt
  have hv₀_fin : v₀ ∈ surfVertFinset K := (hMemVerts v₀).mp (List.getElem_mem h0_lt)
  let lk₀ : List R3 := Classical.choose (hFullLink v₀ hv₀_fin)
  have hLk₀ : FullLinkCycle K v₀ lk₀ := Classical.choose_spec (hFullLink v₀ hv₀_fin)
  have hMinVert0 : ∀ u ∈ surfVertFinset K, u = v₀ ∨ (verts[1]'h1_lt) 2 ≤ u 2 := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := hListMemIdx R3 verts u ((hMemVerts u).mpr hu)
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact Or.inl (hVertsEq 0 0 hj h0_lt rfl)
    · exact Or.inr (hLeVerts 1 j hj_pos hj)
  have hBase₀ :
      (∀ e ∈ lk₀.map (fun u => (v₀, u)), e.1 = v₀) ∧
      PartialReebTubeAt K (v₀ 2) ((verts[1]'h1_lt) 2) [] (lk₀.map (fun u => (v₀, u))) :=
    hBaseTube v₀ ((verts[1]'h1_lt) 2) lk₀ hv₀_fin (hStepLt 0 h1_lt) hMinVert0 hLk₀

  let sweepPair : ℕ → List (R3 × R3 × R3) × List (R3 × R3) :=
    Nat.rec ([], lk₀.map (fun u => (v₀, u))) (fun k prev =>
      if hk2 : k + 2 < verts.length then
        if hT : PartialReebTubeAt K
            ((verts[k]'(by omega)) 2) ((verts[k + 1]'(by omega)) 2) prev.1 prev.2 then
          Classical.choose (hUpwardStep k hk2 prev.1 prev.2 hT)
        else ([], [])
      else ([], []))
  let T : ℕ → List (R3 × R3 × R3) := fun k => (sweepPair k).1
  let C : ℕ → List (R3 × R3) := fun k => (sweepPair k).2

  have hTubeAt : ∀ (k : ℕ) (hk1 : k + 1 < verts.length),
      PartialReebTubeAt K
        ((verts[k]'(Nat.lt_of_succ_lt hk1)) 2) ((verts[k + 1]'hk1) 2) (T k) (C k) := by
    intro k
    induction k with
    | zero =>
      intro hk1
      dsimp only [T, C, sweepPair]
      exact hBase₀.2
    | succ k ih =>
      intro hk2
      have hk1 : k + 1 < verts.length := Nat.lt_of_succ_lt hk2
      have hTk : PartialReebTubeAt K
          ((verts[k]'(Nat.lt_of_succ_lt hk1)) 2) ((verts[k + 1]'hk1) 2) (T k) (C k) := ih hk1
      have hPairEq : sweepPair (k + 1) =
          Classical.choose (hUpwardStep k hk2 (T k) (C k) hTk) := by
        change (if hk2' : k + 2 < verts.length then
            if hT : PartialReebTubeAt K
                ((verts[k]'(by omega)) 2) ((verts[k + 1]'(by omega)) 2)
                (sweepPair k).1 (sweepPair k).2 then
              Classical.choose (hUpwardStep k hk2' (sweepPair k).1 (sweepPair k).2 hT)
            else ([], [])
          else ([], [])) = _
        rw [dite_eq_left hk2, dite_eq_left hTk]
      have hSpec := Classical.choose_spec (hUpwardStep k hk2 (T k) (C k) hTk)
      dsimp only [T, C]
      rw [hPairEq]
      exact hSpec.1

  have hStepProps : ∀ (k : ℕ) (hk2 : k + 2 < verts.length),
      ((∃ e ∈ C k, e.2 = verts[k + 1]'(Nat.lt_of_succ_lt hk2)) →
        VertexLinkSplitAt (verts[k + 1]'(Nat.lt_of_succ_lt hk2)) (C k) (C (k + 1))) ∧
      ((¬ ∃ e ∈ C k, e.2 = verts[k + 1]'(Nat.lt_of_succ_lt hk2)) →
        T (k + 1) = T k ∧ C (k + 1) = C k) ∧
      (∀ t : R3 × R3 × R3, InTubeVisited K (T k) (C k) t →
        InTubeVisited K (T (k + 1)) (C (k + 1)) t) ∧
      (∀ t : R3 × R3 × R3,
        InTubeVisited K (T (k + 1)) (C (k + 1)) t → ¬ InTubeVisited K (T k) (C k) t →
          ∀ w ∈ surfTriVerts t, (verts[k + 1]'(Nat.lt_of_succ_lt hk2)) 2 ≤ w 2) := by
    intro k hk2
    have hk1 : k + 1 < verts.length := Nat.lt_of_succ_lt hk2
    have hTk := hTubeAt k hk1
    have hPairEq : sweepPair (k + 1) =
        Classical.choose (hUpwardStep k hk2 (T k) (C k) hTk) := by
      change (if hk2' : k + 2 < verts.length then
          if hT : PartialReebTubeAt K
              ((verts[k]'(by omega)) 2) ((verts[k + 1]'(by omega)) 2)
              (sweepPair k).1 (sweepPair k).2 then
            Classical.choose (hUpwardStep k hk2' (sweepPair k).1 (sweepPair k).2 hT)
          else ([], [])
        else ([], [])) = _
      rw [dite_eq_left hk2, dite_eq_left hTk]
    obtain ⟨_, hSp, hSk, hMo, hNg⟩ := Classical.choose_spec (hUpwardStep k hk2 (T k) (C k) hTk)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hh
      dsimp only [C]
      rw [hPairEq]
      exact hSp hh
    · intro hnh
      have hp := hSk hnh
      dsimp only [T, C]
      rw [hPairEq, hp]
      exact ⟨rfl, rfl⟩
    · intro t ht
      dsimp only [T, C]
      rw [hPairEq]
      exact hMo t ht
    · intro t ht hnt
      dsimp only [T, C] at ht
      rw [hPairEq] at ht
      exact hNg t ht hnt

  have hFutureGe : ∀ (k d : ℕ) (hkd : k + d + 1 < verts.length) (t : R3 × R3 × R3),
      InTubeVisited K (T (k + d)) (C (k + d)) t →
      ¬ InTubeVisited K (T k) (C k) t →
      ∀ w ∈ surfTriVerts t, (verts[k + 1]'(by omega)) 2 ≤ w 2 := by
    intro k d
    induction d with
    | zero =>
      intro hkd t hVis hNotVis
      simpa only [Nat.add_zero] using absurd hVis hNotVis
    | succ d ih =>
      intro hkd t hVis hNotVis w hw
      by_cases hMid : InTubeVisited K (T (k + d)) (C (k + d)) t
      · exact ih (by omega) t hMid hNotVis w hw
      · have hkd2 : (k + d) + 2 < verts.length := by omega
        have hVis' : InTubeVisited K (T ((k + d) + 1)) (C ((k + d) + 1)) t := by
          simpa only [Nat.add_assoc] using hVis
        have hge_kd1 := (hStepProps (k + d) hkd2).2.2.2 t hVis' hMid w hw
        exact le_trans (hLeVerts (k + 1) (k + d + 1) (by omega) (by omega)) hge_kd1

  have hN_lt : verts.length - 1 < verts.length := by omega
  have hLast_succ : (verts.length - 2) + 1 < verts.length := by omega
  have hLast_lt : verts.length - 2 < verts.length := by omega
  let v_N : R3 := verts[verts.length - 1]'hN_lt
  have hvN_eq : verts[(verts.length - 2) + 1]'hLast_succ = v_N :=
    hVertsEq ((verts.length - 2) + 1) (verts.length - 1) hLast_succ hN_lt (by omega)
  have hvN_fin : v_N ∈ surfVertFinset K := (hMemVerts v_N).mp (List.getElem_mem hN_lt)
  have hTubeLast : PartialReebTubeAt K
      ((verts[verts.length - 2]'hLast_lt) 2) (v_N 2)
      (T (verts.length - 2)) (C (verts.length - 2)) := by
    have h := hTubeAt (verts.length - 2) hLast_succ
    rwa [hvN_eq] at h
  have hMaxVertN : ∀ u ∈ surfVertFinset K,
      u 2 ≤ v_N 2 ∧ (u ≠ v_N → u 2 ≤ (verts[verts.length - 2]'hLast_lt) 2) := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := hListMemIdx R3 verts u ((hMemVerts u).mpr hu)
    refine ⟨hLeVerts j (verts.length - 1) (by omega) hN_lt, ?_⟩
    intro hne
    have hj_ne : j ≠ verts.length - 1 := fun hjeq =>
      hne (hVertsEq j (verts.length - 1) hj hN_lt hjeq)
    exact hLeVerts j (verts.length - 2) (by omega) hLast_lt
  have hHitLast : ∃ e ∈ C (verts.length - 2), e.2 = v_N := by
    have hlen3 : 3 ≤ (C (verts.length - 2)).length := hTubeLast.2.1
    have h0c : 0 < (C (verts.length - 2)).length := by omega
    let e_top := (C (verts.length - 2))[0]'h0c
    have he_mem : e_top ∈ C (verts.length - 2) := List.getElem_mem h0c
    obtain ⟨_, he2_fin, _, he2_ge⟩ := hTubeLast.2.2.2.1 e_top he_mem
    have he2_le : e_top.2 2 ≤ v_N 2 := (hMaxVertN e_top.2 he2_fin).1
    have he2_eq : e_top.2 = v_N :=
      hUniqueZ e_top.2 he2_fin v_N hvN_fin (le_antisymm he2_le he2_ge)
    exact ⟨e_top, he_mem, he2_eq⟩
  obtain ⟨lk_N, hLk_N⟩ := hFullLink v_N hvN_fin
  have hLkN_lo : ∀ u ∈ lk_N, u 2 ≤ (verts[verts.length - 2]'hLast_lt) 2 := by
    intro u hu
    obtain ⟨hu_fin, hu_ne⟩ := hLk_N.2.2.1 u hu
    exact (hMaxVertN u hu_fin).2 hu_ne
  obtain ⟨hAllC_top, hAllVisLast⟩ :=
    hCapOff ((verts[verts.length - 2]'hLast_lt) 2) (v_N 2)
      (T (verts.length - 2)) (C (verts.length - 2)) v_N lk_N
      hTubeLast hvN_fin rfl hHitLast hLk_N hLkN_lo

  have hVisAtSlab : ∀ (k : ℕ) (hk1 : k + 1 < verts.length) (t : R3 × R3 × R3),
      t ∈ K →
      (∃ u ∈ surfTriVerts t, u 2 ≤ (verts[k]'(Nat.lt_of_succ_lt hk1)) 2) →
      InTubeVisited K (T k) (C k) t := by
    intro k hk1 t htK ⟨u, hu_t, hu_le⟩
    by_contra hNotVis_k
    let d : ℕ := (verts.length - 2) - k
    have hkd_eq : k + d = verts.length - 2 := by omega
    have hVis_kd : InTubeVisited K (T (k + d)) (C (k + d)) t := by
      rw [hkd_eq]
      exact hAllVisLast t htK
    have hge_k1 : (verts[k + 1]'hk1) 2 ≤ u 2 :=
      hFutureGe k d (by omega) t hVis_kd hNotVis_k u hu_t
    have hlt_k : (verts[k]'(Nat.lt_of_succ_lt hk1)) 2 < (verts[k + 1]'hk1) 2 := hStepLt k hk1
    linarith

  refine ⟨verts, C, hLen4, hNodupVerts, hMemVerts, hStepLt, ?_, ?_, ?_, ?_⟩
  · intro k hk1
    exact hToStrad
      ((verts[k]'(Nat.lt_of_succ_lt hk1)) 2) ((verts[k + 1]'hk1) 2) (T k) (C k)
      (hTubeAt k hk1)
      (fun t ht v hv => hSlabDichotomy k hk1 v (hTriVertInFinset t ht v hv))
      (hVisAtSlab k hk1)
  · intro h0 e he
    have hv0_eq : verts[0]'h0 = v₀ := rfl
    rw [hv0_eq]
    exact hBase₀.1 e he
  · intro hN e he
    have hvN_eq' : verts[verts.length - 1]'hN = v_N := rfl
    rw [hvN_eq']
    exact hAllC_top e he
  · intro k hk_ge1 hk1
    let j : ℕ := k - 1
    have hj_succ : j + 1 = k := by omega
    have hj2 : j + 2 < verts.length := by omega
    have hv_j1 : verts[j + 1]'(Nat.lt_of_succ_lt hj2) = verts[k]'(Nat.lt_of_succ_lt hk1) :=
      hVertsEq (j + 1) k (Nat.lt_of_succ_lt hj2) (Nat.lt_of_succ_lt hk1) hj_succ
    have hHit_j : ∃ e ∈ C j, e.2 = verts[j + 1]'(Nat.lt_of_succ_lt hj2) := by
      by_contra hNoHit_j
      obtain ⟨hT_eq, hC_eq⟩ := (hStepProps j hj2).2.1 hNoHit_j
      let v_k : R3 := verts[k]'(Nat.lt_of_succ_lt hk1)
      have hvk_fin : v_k ∈ surfVertFinset K :=
        (hMemVerts v_k).mp (List.getElem_mem (Nat.lt_of_succ_lt hk1))
      obtain ⟨t_vk, ht_vk_K, hvk_in_t⟩ := hFinsetExistsTri v_k hvk_fin
      have hVis_vk : InTubeVisited K (T k) (C k) t_vk :=
        hVisAtSlab k hk1 t_vk ht_vk_K ⟨v_k, hvk_in_t, le_rfl⟩
      have hVis_j : InTubeVisited K (T j) (C j) t_vk := by
        have hT_k : T k = T j := by rw [← hj_succ]; exact hT_eq
        have hC_k : C k = C j := by rw [← hj_succ]; exact hC_eq
        rwa [hT_k, hC_k] at hVis_vk
      have hTube_j := hTubeAt j (Nat.lt_of_succ_lt hj2)
      have hz_j_lt : (verts[j]'(by omega)) 2 < v_k 2 := by
        have h := hStepLt j (Nat.lt_of_succ_lt hj2)
        rwa [hv_j1] at h
      rcases hVis_j with ht_Tj | ⟨_, i_c, ht_verts⟩
      · have hle := (hTube_j.2.2.2.2.2.1 t_vk ht_Tj).2 v_k hvk_in_t
        linarith
      · rw [ht_verts] at hvk_in_t
        let e₀ := (C j)[i_c.val]'i_c.isLt
        let e₁ := (C j)[(i_c.val + 1) % (C j).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_c.isLt))
        have he₀_mem : e₀ ∈ C j := List.getElem_mem _
        have he₁_mem : e₁ ∈ C j := List.getElem_mem _
        rcases hvk_in_t with (h_eq | h_eq) | (h_eq | h_eq)
        · have hb := (hTube_j.2.2.2.1 e₀ he₀_mem).2.2.1
          rw [← h_eq] at hb
          linarith
        · exact hNoHit_j ⟨e₀, he₀_mem, h_eq.symm.trans hv_j1.symm⟩
        · have hb := (hTube_j.2.2.2.1 e₁ he₁_mem).2.2.1
          rw [← h_eq] at hb
          linarith
        · exact hNoHit_j ⟨e₁, he₁_mem, h_eq.symm.trans hv_j1.symm⟩
    have hSplit_j := (hStepProps j hj2).1 hHit_j
    rw [hv_j1, hj_succ] at hSplit_j
    exact hSplit_j


theorem straddling_cycle_slab_flow_and_end_cones (K : List (R3 × R3 × R3))
    (hConf : IsConformingTriList K)
    (R₀ : ℝ) (hR₀ : 2 < R₀)
    (hBound : ∀ y ∈ surfCarrier K, |y 0| < R₀ / 2 ∧ |y 1| < R₀ / 2) :
    (∀ (z_lo z_hi a b : ℝ) (C : List (R3 × R3)),
      StradEdgeCycleAt K z_lo z_hi C →
      z_lo < a → a < b → b < z_hi →
      ValidSlabPolygonFlow (surfCarrier K) R₀ a b
        (C.map (sliceEdgePt2D a)) (C.map (sliceEdgePt2D b))) ∧
    (∀ (L : List (ℝ × ℝ)) (u : ℕ), polyEdgeSet2D (rotList2D L u) = polyEdgeSet2D L) ∧
    (∀ (v₀ : R3) (z₁ z_cut : ℝ) (C₀ : List (R3 × R3)),
      v₀ ∈ surfVertFinset K →
      (∀ v ∈ surfVertFinset K, v = v₀ ∨ z₁ ≤ v 2) →
      v₀ 2 < z_cut → z_cut < z₁ →
      StradEdgeCycleAt K (v₀ 2) z₁ C₀ →
      (∀ e ∈ C₀, e.1 = v₀) →
      {y ∈ surfCarrier K | y 2 ≤ z_cut} =
        coneSet3D v₀ (liftPt2D z_cut '' polyEdgeSet2D (C₀.map (sliceEdgePt2D z_cut)))) ∧
    (∀ (v_N : R3) (z_prev z_cut : ℝ) (C_top : List (R3 × R3)),
      v_N ∈ surfVertFinset K →
      (∀ v ∈ surfVertFinset K, v = v_N ∨ v 2 ≤ z_prev) →
      z_prev < z_cut → z_cut < v_N 2 →
      StradEdgeCycleAt K z_prev (v_N 2) C_top →
      (∀ e ∈ C_top, e.2 = v_N) →
      {y ∈ surfCarrier K | z_cut ≤ y 2} =
        coneSet3D v_N (liftPt2D z_cut '' polyEdgeSet2D (C_top.map (sliceEdgePt2D z_cut)))) :=
by
  
  have hGetIdxEq : ∀ (L : List (ℝ × ℝ)) {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    intro L a b ha hb hab
    subst hab
    rfl

  have hHalfLoConv : ∀ c : ℝ, Convex ℝ {x : R3 | x 2 ≤ c} := by
    intro c x hx y hy a b ha hb hab
    change a * x 2 + b * y 2 ≤ c
    have hx' : x 2 ≤ c := hx
    have hy' : y 2 ≤ c := hy
    calc a * x 2 + b * y 2
        ≤ a * c + b * c :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = (a + b) * c := by ring
      _ = c := by rw [hab, one_mul]

  have hHalfHiConv : ∀ c : ℝ, Convex ℝ {x : R3 | c ≤ x 2} := by
    intro c x hx y hy a b ha hb hab
    change c ≤ a * x 2 + b * y 2
    have hx' : c ≤ x 2 := hx
    have hy' : c ≤ y 2 := hy
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := by ring
      _ ≤ a * x 2 + b * y 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)

  have hMemConvexHull3 : ∀ (v₀ v₁ v₂ y : R3),
      y ∈ convexHull ℝ ({v₀, v₁, v₂} : Set R3) ↔
        ∃ l₀ l₁ l₂ : ℝ, 0 ≤ l₀ ∧ 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ l₀ + l₁ + l₂ = 1 ∧
          y = l₀ • v₀ + l₁ • v₁ + l₂ • v₂ := by
    intro v₀ v₁ v₂ y
    constructor
    · intro hy
      let H : Set R3 := {z | ∃ l₀ l₁ l₂ : ℝ,
        0 ≤ l₀ ∧ 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ l₀ + l₁ + l₂ = 1 ∧ z = l₀ • v₀ + l₁ • v₁ + l₂ • v₂}
      have hSub : ({v₀, v₁, v₂} : Set R3) ⊆ H := by
        rintro z (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      have hConvH : Convex ℝ H := by
        rintro x ⟨l₀, l₁, l₂, hl₀, hl₁, hl₂, hlsum, rfl⟩
               x' ⟨m₀, m₁, m₂, hm₀, hm₁, hm₂, hmsum, rfl⟩ a b ha hb hab
        refine ⟨a * l₀ + b * m₀, a * l₁ + b * m₁, a * l₂ + b * m₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext i
        change a * (l₀ * v₀ i + l₁ * v₁ i + l₂ * v₂ i) +
            b * (m₀ * v₀ i + m₁ * v₁ i + m₂ * v₂ i) =
          (a * l₀ + b * m₀) * v₀ i + (a * l₁ + b * m₁) * v₁ i + (a * l₂ + b * m₂) * v₂ i
        ring
      exact convexHull_min hSub hConvH hy
    · rintro ⟨l₀, l₁, l₂, hl₀, hl₁, hl₂, hlsum, rfl⟩
      have hc := convex_convexHull ℝ ({v₀, v₁, v₂} : Set R3)
      have hv₀ : v₀ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hv₁ : v₁ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hv₂ : v₂ ∈ convexHull ℝ ({v₀, v₁, v₂} : Set R3) := subset_convexHull ℝ _ (by simp)
      rcases eq_or_lt_of_le (add_nonneg hl₁ hl₂) with hzero | hpos
      · have hl₁0 : l₁ = 0 := by linarith
        have hl₂0 : l₂ = 0 := by linarith
        have hl₀1 : l₀ = 1 := by linarith
        simpa [hl₀1, hl₁0, hl₂0] using hv₀
      · let μ : ℝ := l₁ + l₂
        have hμ_pos : 0 < μ := hpos
        have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
        let q : R3 := (l₁ / μ) • v₁ + (l₂ / μ) • v₂
        have hq : q ∈ convexHull ℝ ({v₀, v₁, v₂} : Set R3) :=
          hc hv₁ hv₂ (div_nonneg hl₁ (le_of_lt hμ_pos)) (div_nonneg hl₂ (le_of_lt hμ_pos))
            (by dsimp [μ]; rw [← add_div]; exact div_self hμ_ne)
        have hcomb : l₀ • v₀ + μ • q ∈ convexHull ℝ ({v₀, v₁, v₂} : Set R3) :=
          hc hv₀ hq hl₀ (le_of_lt hμ_pos) (by dsimp [μ]; linarith)
        have heq : l₀ • v₀ + μ • q = l₀ • v₀ + l₁ • v₁ + l₂ • v₂ := by
          ext i
          change l₀ * v₀ i + μ * ((l₁ / μ) * v₁ i + (l₂ / μ) * v₂ i) =
            l₀ * v₀ i + l₁ * v₁ i + l₂ * v₂ i
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ l₁ hμ_ne,
              ← mul_assoc, mul_div_cancel₀ l₂ hμ_ne, ← add_assoc]
        rwa [← heq]

  have hLift2 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 2 = z := by
    intro z p
    simp [liftPt2D, BraidClosure.mkR3]

  have hLiftInj : ∀ (z : ℝ) {p q : ℝ × ℝ}, liftPt2D z p = liftPt2D z q → p = q := by
    intro z p q h
    apply Prod.ext
    · have h0 := congr_arg (fun x : R3 => x 0) h
      simpa [liftPt2D, BraidClosure.mkR3] using h0
    · have h1 := congr_arg (fun x : R3 => x 1) h
      simpa [liftPt2D, BraidClosure.mkR3] using h1

  have hLiftSeg : ∀ (z : ℝ) (p q : ℝ × ℝ),
      liftPt2D z '' segment ℝ p q = segment ℝ (liftPt2D z p) (liftPt2D z q) := by
    intro z p q
    rw [segment_eq_image ℝ p q, segment_eq_image ℝ (liftPt2D z p) (liftPt2D z q),
        ← Set.image_comp]
    refine Set.image_congr fun θ _ => ?_
    ext i
    fin_cases i <;> simp [liftPt2D, BraidClosure.mkR3]
    ring

  have hSlicePtSeg : ∀ (z : ℝ) (e : R3 × R3),
      e.1 2 < z → z < e.2 2 → sliceEdgePt3D z e ∈ segment ℝ e.1 e.2 := by
    intro z e hlo hhi
    rw [segment_eq_image' ℝ e.1 e.2]
    exact ⟨(z - e.1 2) / (e.2 2 - e.1 2),
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, rfl⟩

  have hSlicePtZ : ∀ (z : ℝ) (e : R3 × R3),
      e.1 2 < z → z < e.2 2 → (sliceEdgePt3D z e) 2 = z := by
    intro z e hlo hhi
    change e.1 2 + ((z - e.1 2) / (e.2 2 - e.1 2)) * (e.2 2 - e.1 2) = z
    rw [div_mul_cancel₀ _ (by linarith)]
    ring

  have hLiftSlicePt : ∀ (z : ℝ) (e : R3 × R3),
      e.1 2 < z → z < e.2 2 → liftPt2D z (sliceEdgePt2D z e) = sliceEdgePt3D z e := by
    intro z e hlo hhi
    have hz := hSlicePtZ z e hlo hhi
    ext i
    fin_cases i <;> simp [liftPt2D, sliceEdgePt2D, BraidClosure.mkR3, hz]

  have hSlicePtUniq : ∀ (z : ℝ) (e : R3 × R3),
      e.1 2 < z → z < e.2 2 →
      ∀ y ∈ segment ℝ e.1 e.2, y 2 = z → y = sliceEdgePt3D z e := by
    intro z e hlo hhi y hy hy2
    rw [segment_eq_image' ℝ e.1 e.2] at hy
    rcases hy with ⟨τ, _, rfl⟩
    have hτ : τ = (z - e.1 2) / (e.2 2 - e.1 2) := by
      have h2 : e.1 2 + τ * (e.2 2 - e.1 2) = z := hy2
      rw [eq_div_iff (by linarith)]
      linarith
    rw [hτ]
    rfl

  have hSlicePtTopForm : ∀ (z : ℝ) (e : R3 × R3),
      e.1 2 < e.2 2 →
      sliceEdgePt3D z e = e.2 + ((e.2 2 - z) / (e.2 2 - e.1 2)) • (e.1 - e.2) := by
    intro z e hlt
    have hne : e.2 2 - e.1 2 ≠ 0 := by linarith
    ext i
    change e.1 i + ((z - e.1 2) / (e.2 2 - e.1 2)) * (e.2 i - e.1 i) =
      e.2 i + ((e.2 2 - z) / (e.2 2 - e.1 2)) * (e.1 i - e.2 i)
    field_simp [hne]
    ring

  
  have hTriSlice : ∀ (z : ℝ) (e₀ e₁ : R3 × R3) (t : R3 × R3 × R3),
      e₀.1 2 < z → z < e₀.2 2 →
      e₁.1 2 < z → z < e₁.2 2 →
      (e₀.1 = e₁.1 ∨ e₀.2 = e₁.2) →
      surfTriVerts t = ({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2} →
      surfTriHull t ∩ {y : R3 | y 2 = z} =
        segment ℝ (sliceEdgePt3D z e₀) (sliceEdgePt3D z e₁) := by
    intro z e₀ e₁ t h0lo h0hi h1lo h1hi hShare hVerts
    apply Set.Subset.antisymm
    · rintro y ⟨hyHull, hy2⟩
      change y 2 = z at hy2
      unfold surfTriHull at hyHull
      rw [hVerts] at hyHull
      rcases hShare with he1 | he2
      · 
        let u : R3 := e₀.1
        let w₀ : R3 := e₀.2
        let w₁ : R3 := e₁.2
        have hSetEq : (({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2}) = {u, w₀, w₁} := by
          ext x
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, u, w₀, w₁, ← he1]
          tauto
        rw [hSetEq, hMemConvexHull3] at hyHull
        rcases hyHull with ⟨l_u, l₀, l₁, hlu, hl₀, hl₁, hlsum, rfl⟩
        have hy2_exp : l_u * u 2 + l₀ * w₀ 2 + l₁ * w₁ 2 = z := hy2
        have hzu_pos : 0 < z - u 2 := by dsimp [u]; linarith
        have hzu_ne : z - u 2 ≠ 0 := ne_of_gt hzu_pos
        have hw₀_pos : 0 < w₀ 2 - u 2 := by dsimp [u, w₀]; linarith
        have hw₀_ne : w₀ 2 - u 2 ≠ 0 := ne_of_gt hw₀_pos
        have hw₁_pos : 0 < w₁ 2 - u 2 := by dsimp [u, w₁]; rw [he1]; linarith
        have hw₁_ne : w₁ 2 - u 2 ≠ 0 := ne_of_gt hw₁_pos
        let μ₀ : ℝ := l₀ * (w₀ 2 - u 2) / (z - u 2)
        let μ₁ : ℝ := l₁ * (w₁ 2 - u 2) / (z - u 2)
        have hμ₀_nn : 0 ≤ μ₀ := div_nonneg (mul_nonneg hl₀ (le_of_lt hw₀_pos)) (le_of_lt hzu_pos)
        have hμ₁_nn : 0 ≤ μ₁ := div_nonneg (mul_nonneg hl₁ (le_of_lt hw₁_pos)) (le_of_lt hzu_pos)
        have hnum_eq : l₀ * (w₀ 2 - u 2) + l₁ * (w₁ 2 - u 2) = z - u 2 := by
          calc l₀ * (w₀ 2 - u 2) + l₁ * (w₁ 2 - u 2)
              = (1 - l₀ - l₁) * u 2 + l₀ * w₀ 2 + l₁ * w₁ 2 - u 2 := by ring
            _ = l_u * u 2 + l₀ * w₀ 2 + l₁ * w₁ 2 - u 2 := by
                rw [show 1 - l₀ - l₁ = l_u by linarith]
            _ = z - u 2 := by rw [hy2_exp]
        have hμ_sum : μ₀ + μ₁ = 1 := by
          dsimp [μ₀, μ₁]
          rw [← add_div, hnum_eq]
          exact div_self hzu_ne
        have hμ₀_mul : μ₀ * ((z - u 2) / (w₀ 2 - u 2)) = l₀ := by
          dsimp [μ₀]
          field_simp [hzu_ne, hw₀_ne]
        have hμ₁_mul : μ₁ * ((z - u 2) / (w₁ 2 - u 2)) = l₁ := by
          dsimp [μ₁]
          field_simp [hzu_ne, hw₁_ne]
        rw [segment_eq_image ℝ]
        refine ⟨μ₁, ⟨hμ₁_nn, by linarith⟩, ?_⟩
        ext i
        have hP₀i : (sliceEdgePt3D z e₀) i = u i + ((z - u 2) / (w₀ 2 - u 2)) * (w₀ i - u i) := rfl
        have hP₁i : (sliceEdgePt3D z e₁) i = u i + ((z - u 2) / (w₁ 2 - u 2)) * (w₁ i - u i) := by
          change e₁.1 i + ((z - e₁.1 2) / (e₁.2 2 - e₁.1 2)) * (e₁.2 i - e₁.1 i) = _
          simp only [u, w₁, he1]
        change (1 - μ₁) * (sliceEdgePt3D z e₀) i + μ₁ * (sliceEdgePt3D z e₁) i =
          l_u * u i + l₀ * w₀ i + l₁ * w₁ i
        rw [show 1 - μ₁ = μ₀ by linarith, hP₀i, hP₁i]
        calc μ₀ * (u i + (z - u 2) / (w₀ 2 - u 2) * (w₀ i - u i)) +
              μ₁ * (u i + (z - u 2) / (w₁ 2 - u 2) * (w₁ i - u i))
            = (μ₀ + μ₁) * u i + (μ₀ * ((z - u 2) / (w₀ 2 - u 2))) * (w₀ i - u i) +
                (μ₁ * ((z - u 2) / (w₁ 2 - u 2))) * (w₁ i - u i) := by ring
          _ = 1 * u i + l₀ * (w₀ i - u i) + l₁ * (w₁ i - u i) := by
              rw [hμ_sum, hμ₀_mul, hμ₁_mul]
          _ = (1 - l₀ - l₁) * u i + l₀ * w₀ i + l₁ * w₁ i := by ring
          _ = l_u * u i + l₀ * w₀ i + l₁ * w₁ i := by
              rw [show 1 - l₀ - l₁ = l_u by linarith]
      · 
        let w : R3 := e₀.2
        let u₀ : R3 := e₀.1
        let u₁ : R3 := e₁.1
        have hSetEq : (({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2}) = {u₀, u₁, w} := by
          ext x
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, u₀, u₁, w, ← he2]
          tauto
        rw [hSetEq, hMemConvexHull3] at hyHull
        rcases hyHull with ⟨l₀, l₁, l_w, hl₀, hl₁, hlw, hlsum, rfl⟩
        have hy2_exp : l₀ * u₀ 2 + l₁ * u₁ 2 + l_w * w 2 = z := hy2
        have hwz_pos : 0 < w 2 - z := by dsimp [w]; linarith
        have hwz_ne : w 2 - z ≠ 0 := ne_of_gt hwz_pos
        have hu₀_pos : 0 < w 2 - u₀ 2 := by dsimp [w, u₀]; linarith
        have hu₀_ne : w 2 - u₀ 2 ≠ 0 := ne_of_gt hu₀_pos
        have hu₁_pos : 0 < w 2 - u₁ 2 := by dsimp [w, u₁]; rw [he2]; linarith
        have hu₁_ne : w 2 - u₁ 2 ≠ 0 := ne_of_gt hu₁_pos
        let μ₀ : ℝ := l₀ * (w 2 - u₀ 2) / (w 2 - z)
        let μ₁ : ℝ := l₁ * (w 2 - u₁ 2) / (w 2 - z)
        have hμ₀_nn : 0 ≤ μ₀ := div_nonneg (mul_nonneg hl₀ (le_of_lt hu₀_pos)) (le_of_lt hwz_pos)
        have hμ₁_nn : 0 ≤ μ₁ := div_nonneg (mul_nonneg hl₁ (le_of_lt hu₁_pos)) (le_of_lt hwz_pos)
        have hnum_eq : l₀ * (w 2 - u₀ 2) + l₁ * (w 2 - u₁ 2) = w 2 - z := by
          calc l₀ * (w 2 - u₀ 2) + l₁ * (w 2 - u₁ 2)
              = w 2 - (l₀ * u₀ 2 + l₁ * u₁ 2 + (1 - l₀ - l₁) * w 2) := by ring
            _ = w 2 - (l₀ * u₀ 2 + l₁ * u₁ 2 + l_w * w 2) := by
                rw [show 1 - l₀ - l₁ = l_w by linarith]
            _ = w 2 - z := by rw [hy2_exp]
        have hμ_sum : μ₀ + μ₁ = 1 := by
          dsimp [μ₀, μ₁]
          rw [← add_div, hnum_eq]
          exact div_self hwz_ne
        have hμ₀_mul : μ₀ * ((w 2 - z) / (w 2 - u₀ 2)) = l₀ := by
          dsimp [μ₀]
          field_simp [hwz_ne, hu₀_ne]
        have hμ₁_mul : μ₁ * ((w 2 - z) / (w 2 - u₁ 2)) = l₁ := by
          dsimp [μ₁]
          field_simp [hwz_ne, hu₁_ne]
        have hP₀_top := hSlicePtTopForm z e₀ (by linarith)
        have hP₁_top := hSlicePtTopForm z e₁ (by linarith)
        rw [segment_eq_image ℝ]
        refine ⟨μ₁, ⟨hμ₁_nn, by linarith⟩, ?_⟩
        ext i
        have hP₀i : (sliceEdgePt3D z e₀) i = w i + ((w 2 - z) / (w 2 - u₀ 2)) * (u₀ i - w i) := by
          rw [hP₀_top]; rfl
        have hP₁i : (sliceEdgePt3D z e₁) i = w i + ((w 2 - z) / (w 2 - u₁ 2)) * (u₁ i - w i) := by
          rw [hP₁_top]
          change e₁.2 i + ((e₁.2 2 - z) / (e₁.2 2 - e₁.1 2)) * (e₁.1 i - e₁.2 i) = _
          simp only [w, u₁, he2]
        change (1 - μ₁) * (sliceEdgePt3D z e₀) i + μ₁ * (sliceEdgePt3D z e₁) i =
          l₀ * u₀ i + l₁ * u₁ i + l_w * w i
        rw [show 1 - μ₁ = μ₀ by linarith, hP₀i, hP₁i]
        calc μ₀ * (w i + (w 2 - z) / (w 2 - u₀ 2) * (u₀ i - w i)) +
              μ₁ * (w i + (w 2 - z) / (w 2 - u₁ 2) * (u₁ i - w i))
            = (μ₀ + μ₁) * w i + (μ₀ * ((w 2 - z) / (w 2 - u₀ 2))) * (u₀ i - w i) +
                (μ₁ * ((w 2 - z) / (w 2 - u₁ 2))) * (u₁ i - w i) := by ring
          _ = 1 * w i + l₀ * (u₀ i - w i) + l₁ * (u₁ i - w i) := by
              rw [hμ_sum, hμ₀_mul, hμ₁_mul]
          _ = l₀ * u₀ i + l₁ * u₁ i + (1 - l₀ - l₁) * w i := by ring
          _ = l₀ * u₀ i + l₁ * u₁ i + l_w * w i := by
              rw [show 1 - l₀ - l₁ = l_w by linarith]
    · intro y hy
      have hP₀_mem : sliceEdgePt3D z e₀ ∈ surfTriHull t :=
        segment_subset_convexHull
          (by rw [hVerts]; left; simp)
          (by rw [hVerts]; left; simp)
          (hSlicePtSeg z e₀ h0lo h0hi)
      have hP₁_mem : sliceEdgePt3D z e₁ ∈ surfTriHull t :=
        segment_subset_convexHull
          (by rw [hVerts]; right; simp)
          (by rw [hVerts]; right; simp)
          (hSlicePtSeg z e₁ h1lo h1hi)
      refine ⟨(convex_convexHull ℝ (surfTriVerts t)).segment_subset hP₀_mem hP₁_mem hy, ?_⟩
      rw [segment_eq_image ℝ] at hy
      rcases hy with ⟨θ, _, rfl⟩
      change (1 - θ) * (sliceEdgePt3D z e₀) 2 + θ * (sliceEdgePt3D z e₁) 2 = z
      rw [hSlicePtZ z e₀ h0lo h0hi, hSlicePtZ z e₁ h1lo h1hi]
      ring

  
  have hLevelSlice : ∀ (z_lo z_hi z : ℝ) (C : List (R3 × R3)),
      StradEdgeCycleAt K z_lo z_hi C →
      z_lo < z → z < z_hi →
      IsSimplePoly2D (C.map (sliceEdgePt2D z)) ∧
      surfCarrier K ∩ {y : R3 | y 2 = z} =
        liftPt2D z '' polyEdgeSet2D (C.map (sliceEdgePt2D z)) := by
    intro z_lo z_hi z C hC hz_lo hz_hi
    rcases hC with ⟨_, hLen3, _hNodup, hVertDich, hEdgeBnds, hAdjTri, hStradTri, _, hPairwise⟩
    let M : ℕ := C.length
    have hM_pos : 0 < M := by dsimp [M]; omega
    let Q : List (ℝ × ℝ) := C.map (sliceEdgePt2D z)
    have hQLen : Q.length = M := List.length_map _
    have hEdgeStrict : ∀ e ∈ C, e.1 2 < z ∧ z < e.2 2 := by
      intro e he
      obtain ⟨_, _, helo, hehi⟩ := hEdgeBnds e he
      exact ⟨lt_of_le_of_lt helo hz_lo, lt_of_lt_of_le hz_hi hehi⟩
    have hModQ : ∀ n : ℕ, n % Q.length = n % M := fun n => by rw [hQLen]
    have hLiftQGet : ∀ (k : ℕ) (hk : k < M),
        liftPt2D z (Q[k]'(Nat.lt_of_lt_of_eq hk hQLen.symm)) = sliceEdgePt3D z (C[k]'hk) := by
      intro k hk
      have hget : Q[k]'(Nat.lt_of_lt_of_eq hk hQLen.symm) = sliceEdgePt2D z (C[k]'hk) :=
        List.getElem_map _
      rw [hget]
      have hst := hEdgeStrict (C[k]'hk) (List.getElem_mem hk)
      exact hLiftSlicePt z (C[k]'hk) hst.1 hst.2
    have hLiftSegIdx : ∀ (k : ℕ) (hk : k < M),
        liftPt2D z '' segment ℝ (Q[k]'(Nat.lt_of_lt_of_eq hk hQLen.symm))
          (Q[(k + 1) % Q.length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_eq hM_pos hQLen.symm))) =
          segment ℝ (sliceEdgePt3D z (C[k]'hk))
            (sliceEdgePt3D z (C[(k + 1) % M]'(Nat.mod_lt _ hM_pos))) := by
      intro k hk
      rw [hLiftSeg]
      have hidx : Q[(k + 1) % Q.length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_eq hM_pos hQLen.symm)) =
          Q[(k + 1) % M]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hM_pos) hQLen.symm) :=
        hGetIdxEq Q _ _ (hModQ (k + 1))
      rw [hLiftQGet k hk, hidx, hLiftQGet ((k + 1) % M) (Nat.mod_lt _ hM_pos)]

    
    have hSliceEq : surfCarrier K ∩ {y : R3 | y 2 = z} = liftPt2D z '' polyEdgeSet2D Q := by
      apply Set.Subset.antisymm
      · rintro y ⟨hyC, hy2⟩
        change y 2 = z at hy2
        simp only [surfCarrier, Set.mem_iUnion] at hyC
        rcases hyC with ⟨t, ht, hyt⟩
        have hex_hi : ∃ w ∈ surfTriVerts t, z_hi ≤ w 2 := by
          by_contra hall_lo
          have hSubLo : surfTriVerts t ⊆ {x : R3 | x 2 ≤ z_lo} := by
            intro v hv
            rcases hVertDich t ht v hv with hle | hge
            · exact hle
            · exact absurd ⟨v, hv, hge⟩ hall_lo
          have hy_lo : y 2 ≤ z_lo := convexHull_min hSubLo (hHalfLoConv z_lo) hyt
          linarith
        have hex_lo : ∃ u ∈ surfTriVerts t, u 2 ≤ z_lo := by
          by_contra hall_hi
          have hSubHi : surfTriVerts t ⊆ {x : R3 | z_hi ≤ x 2} := by
            intro v hv
            rcases hVertDich t ht v hv with hle | hge
            · exact absurd ⟨v, hv, hle⟩ hall_hi
            · exact hge
          have hy_hi : z_hi ≤ y 2 := convexHull_min hSubHi (hHalfHiConv z_hi) hyt
          linarith
        obtain ⟨i, hVerts_i⟩ := hStradTri t ht ⟨hex_lo, hex_hi⟩
        let e₀ := C[i.val]'i.isLt
        let e₁ := C[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos)
        obtain ⟨hShare_i, _⟩ := hAdjTri i
        have h0s := hEdgeStrict e₀ (List.getElem_mem i.isLt)
        have h1s := hEdgeStrict e₁ (List.getElem_mem (Nat.mod_lt _ hM_pos))
        have hy_seg : y ∈ segment ℝ (sliceEdgePt3D z e₀) (sliceEdgePt3D z e₁) := by
          rw [← hTriSlice z e₀ e₁ t h0s.1 h0s.2 h1s.1 h1s.2 hShare_i hVerts_i]
          exact ⟨hyt, hy2⟩
        rw [← hLiftSegIdx i.val i.isLt] at hy_seg
        rcases hy_seg with ⟨p, hp, rfl⟩
        refine ⟨p, ?_, rfl⟩
        unfold polyEdgeSet2D
        exact Set.mem_iUnion.mpr ⟨⟨i.val, by rw [hQLen]; exact i.isLt⟩, hp⟩
      · rintro y ⟨p, hp, rfl⟩
        unfold polyEdgeSet2D at hp
        rw [Set.mem_iUnion] at hp
        rcases hp with ⟨iQ, hp_seg⟩
        have hi : iQ.val < M := Nat.lt_of_lt_of_eq iQ.isLt hQLen
        have hy_seg : liftPt2D z p ∈
            segment ℝ (sliceEdgePt3D z (C[iQ.val]'hi))
              (sliceEdgePt3D z (C[(iQ.val + 1) % M]'(Nat.mod_lt _ hM_pos))) := by
          rw [← hLiftSegIdx iQ.val hi]
          exact Set.mem_image_of_mem _ hp_seg
        obtain ⟨hShare_i, t, ht, hVerts_i⟩ := hAdjTri ⟨iQ.val, hi⟩
        have h0s := hEdgeStrict (C[iQ.val]'hi) (List.getElem_mem hi)
        have h1s := hEdgeStrict (C[(iQ.val + 1) % M]'(Nat.mod_lt _ hM_pos))
          (List.getElem_mem (Nat.mod_lt _ hM_pos))
        rw [← hTriSlice z _ _ t h0s.1 h0s.2 h1s.1 h1s.2 hShare_i hVerts_i] at hy_seg
        exact ⟨Set.mem_biUnion ht hy_seg.1, hy_seg.2⟩

    
    have hSimpleQ : IsSimplePoly2D Q := by
      refine ⟨by rw [hQLen]; exact hLen3, ?_, ?_, ?_⟩
      · 
        intro iQ
        have hi : iQ.val < C.length := Nat.lt_of_lt_of_eq iQ.isLt hQLen
        let idx : Fin C.length := ⟨iQ.val, hi⟩
        let e₀ : R3 × R3 := C[idx.val]'idx.isLt
        let e₁ : R3 × R3 := C[(idx.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
        intro hEqQ
        have hEq3D : sliceEdgePt3D z e₀ = sliceEdgePt3D z e₁ := by
          have hL := congr_arg (liftPt2D z) hEqQ
          have hidx0 : Q[iQ.val]'iQ.isLt =
              Q[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt hQLen.symm) :=
            hGetIdxEq Q _ _ rfl
          have hidx1 : Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
              Q[(idx.val + 1) % M]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hM_pos) hQLen.symm) :=
            hGetIdxEq Q _ _ (hModQ (iQ.val + 1))
          rw [hidx0, hLiftQGet idx.val idx.isLt,
              hidx1, hLiftQGet ((idx.val + 1) % M) (Nat.mod_lt _ hM_pos)] at hL
          exact hL
        obtain ⟨hShare, t, ht, hVerts⟩ := hAdjTri idx
        change (e₀.1 = e₁.1 ∨ e₀.2 = e₁.2) at hShare
        change surfTriVerts t = ({e₀.1, e₀.2} : Set R3) ∪ {e₁.1, e₁.2} at hVerts
        have hNC := hConf.2.1 t ht
        have h0s := hEdgeStrict e₀ (List.getElem_mem idx.isLt)
        have h1s := hEdgeStrict e₁ (List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)))
        rcases hShare with he1 | he2
        · let u := e₀.1
          let w₀ := e₀.2
          let w₁ := e₁.2
          let α₀ := (z - u 2) / (w₀ 2 - u 2)
          let α₁ := (z - u 2) / (w₁ 2 - u 2)
          have hα₁_pos : 0 < α₁ :=
            div_pos (by dsimp [u]; linarith) (by dsimp [u, w₁]; rw [he1]; linarith)
          have hα₁_ne : α₁ ≠ 0 := ne_of_gt hα₁_pos
          have he1' : e₁.1 = e₀.1 := he1.symm
          have hEqSmul : α₀ • (w₀ - u) = α₁ • (w₁ - u) := by
            have htmp : u + α₀ • (w₀ - u) = u + α₁ • (w₁ - u) := by
              have h := hEq3D
              unfold sliceEdgePt3D at h
              rw [he1'] at h
              exact h
            exact add_left_cancel htmp
          have hw₁_eq : w₁ = (α₁⁻¹ * α₀) • (w₀ - u) + u := by
            have h1 : α₁⁻¹ • (α₁ • (w₁ - u)) = α₁⁻¹ • (α₀ • (w₀ - u)) := by rw [hEqSmul]
            rw [smul_smul, inv_mul_cancel₀ hα₁_ne, one_smul, smul_smul] at h1
            exact eq_add_of_sub_eq h1
          apply hNC
          rw [hVerts, collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨u, w₀ - u, ?_⟩
          intro p hp
          rcases hp with (rfl | rfl) | (hp1 | rfl)
          · exact ⟨0, by simp [u, w₀]⟩
          · exact ⟨1, by simp [u, w₀]⟩
          · rw [he1'] at hp1
            subst hp1
            exact ⟨0, by simp [u, w₀]⟩
          · exact ⟨α₁⁻¹ * α₀, by simpa [vadd_eq_add, u, w₀, w₁] using hw₁_eq⟩
        · let w := e₀.2
          let u₀ := e₀.1
          let u₁ := e₁.1
          let β₀ := (w 2 - z) / (w 2 - u₀ 2)
          let β₁ := (w 2 - z) / (w 2 - u₁ 2)
          have hβ₁_pos : 0 < β₁ :=
            div_pos (by dsimp [w]; linarith) (by dsimp [w, u₁]; rw [he2]; linarith)
          have hβ₁_ne : β₁ ≠ 0 := ne_of_gt hβ₁_pos
          have he2' : e₁.2 = e₀.2 := he2.symm
          have hEqTop : w + β₀ • (u₀ - w) = w + β₁ • (u₁ - w) := by
            have htmp := hEq3D
            rw [hSlicePtTopForm z e₀ (by linarith), hSlicePtTopForm z e₁ (by linarith), he2'] at htmp
            exact htmp
          have hEqSmul : β₀ • (u₀ - w) = β₁ • (u₁ - w) := add_left_cancel hEqTop
          have hu₁_eq : u₁ = (β₁⁻¹ * β₀) • (u₀ - w) + w := by
            have h1 : β₁⁻¹ • (β₁ • (u₁ - w)) = β₁⁻¹ • (β₀ • (u₀ - w)) := by rw [hEqSmul]
            rw [smul_smul, inv_mul_cancel₀ hβ₁_ne, one_smul, smul_smul] at h1
            exact eq_add_of_sub_eq h1
          apply hNC
          rw [hVerts, collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨w, u₀ - w, ?_⟩
          intro p hp
          rcases hp with (rfl | rfl) | (rfl | hp2)
          · exact ⟨1, by simp [w, u₀]⟩
          · exact ⟨0, by simp [w, u₀]⟩
          · exact ⟨β₁⁻¹ * β₀, by simpa [vadd_eq_add, w, u₀, u₁] using hu₁_eq⟩
          · rw [he2'] at hp2
            subst hp2
            exact ⟨0, by simp [w, u₀]⟩

      · 
        intro iQ p ⟨hp1, hp2⟩
        have hi : iQ.val < M := Nat.lt_of_lt_of_eq iQ.isLt hQLen
        let i : Fin M := ⟨iQ.val, hi⟩
        let j : Fin M := ⟨(i.val + 1) % M, Nat.mod_lt _ hM_pos⟩
        have hMod2 : (j.val + 1) % Q.length = (iQ.val + 2) % Q.length := by
          dsimp [j, i]
          rw [hModQ, hModQ, Nat.mod_add_mod, Nat.add_assoc]
        have hp2' : p ∈ segment ℝ (Q[j.val]'(Nat.lt_of_lt_of_eq j.isLt hQLen.symm))
            (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_eq hM_pos hQLen.symm))) := by
          have hget1 : Q[j.val]'(Nat.lt_of_lt_of_eq j.isLt hQLen.symm) =
              Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) :=
            hGetIdxEq Q _ _ (hModQ (iQ.val + 1)).symm
          have hget2 : Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_eq hM_pos hQLen.symm)) =
              Q[(iQ.val + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) :=
            hGetIdxEq Q _ _ hMod2
          rw [hget1, hget2]
          exact hp2
        let y : R3 := liftPt2D z p
        have hy2 : y 2 = z := hLift2 z p
        have hy_seg_i : y ∈ segment ℝ (sliceEdgePt3D z (C[i.val]'i.isLt))
            (sliceEdgePt3D z (C[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos))) := by
          rw [← hLiftSegIdx i.val i.isLt]
          exact Set.mem_image_of_mem _ hp1
        have hy_seg_j : y ∈ segment ℝ (sliceEdgePt3D z (C[j.val]'j.isLt))
            (sliceEdgePt3D z (C[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos))) := by
          rw [← hLiftSegIdx j.val j.isLt]
          exact Set.mem_image_of_mem _ hp2'
        obtain ⟨hShare_i, t_i, ht_i, hVerts_i⟩ := hAdjTri i
        obtain ⟨hShare_j, t_j, ht_j, hVerts_j⟩ := hAdjTri j
        have hi0s := hEdgeStrict (C[i.val]'i.isLt) (List.getElem_mem i.isLt)
        have hi1s := hEdgeStrict (C[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos))
          (List.getElem_mem (Nat.mod_lt _ hM_pos))
        have hj0s := hEdgeStrict (C[j.val]'j.isLt) (List.getElem_mem j.isLt)
        have hj1s := hEdgeStrict (C[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos))
          (List.getElem_mem (Nat.mod_lt _ hM_pos))
        have hy_hull_i : y ∈ surfTriHull t_i := by
          have h := hTriSlice z _ _ t_i hi0s.1 hi0s.2 hi1s.1 hi1s.2 hShare_i hVerts_i
          have hmem : y ∈ surfTriHull t_i ∩ {x : R3 | x 2 = z} := h.symm ▸ hy_seg_i
          exact hmem.1
        have hy_hull_j : y ∈ surfTriHull t_j := by
          have h := hTriSlice z _ _ t_j hj0s.1 hj0s.2 hj1s.1 hj1s.2 hShare_j hVerts_j
          have hmem : y ∈ surfTriHull t_j ∩ {x : R3 | x 2 = z} := h.symm ▸ hy_seg_j
          exact hmem.1
        have hy_inter : y ∈ convexHull ℝ (surfTriVerts t_i ∩ surfTriVerts t_j) := by
          rw [← hConf.2.2.2 t_i ht_i t_j ht_j]
          exact ⟨hy_hull_i, hy_hull_j⟩
        let V_i : Set R3 := ({(C[i.val]'i.isLt).1, (C[i.val]'i.isLt).2} : Set R3) ∪
          {(C[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos)).1, (C[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos)).2}
        let V_j : Set R3 := ({(C[j.val]'j.isLt).1, (C[j.val]'j.isLt).2} : Set R3) ∪
          {(C[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos)).1, (C[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos)).2}
        have hy_Vij : y ∈ convexHull ℝ (V_i ∩ V_j) := by
          rwa [hVerts_i, hVerts_j] at hy_inter
        have hex_w₀ : ∃ w₀ ∈ V_i ∩ V_j, z_hi ≤ w₀ 2 := by
          by_contra hall_lo
          have hSub : V_i ∩ V_j ⊆ {x : R3 | x 2 ≤ z_lo} := by
            intro v hv
            have hv_ti : v ∈ surfTriVerts t_i := hVerts_i ▸ hv.1
            rcases hVertDich t_i ht_i v hv_ti with hle | hge
            · exact hle
            · exact absurd ⟨v, hv, hge⟩ hall_lo
          have hyle : y 2 ≤ z_lo := convexHull_min hSub (hHalfLoConv z_lo) hy_Vij
          linarith
        have hex_u₀ : ∃ u₀ ∈ V_i ∩ V_j, u₀ 2 ≤ z_lo := by
          by_contra hall_hi
          have hSub : V_i ∩ V_j ⊆ {x : R3 | z_hi ≤ x 2} := by
            intro v hv
            have hv_ti : v ∈ surfTriVerts t_i := hVerts_i ▸ hv.1
            rcases hVertDich t_i ht_i v hv_ti with hle | hge
            · exact absurd ⟨v, hv, hle⟩ hall_hi
            · exact hge
          have hyge : z_hi ≤ y 2 := convexHull_min hSub (hHalfHiConv z_hi) hy_Vij
          linarith
        obtain ⟨w₀, hw₀_mem, hw₀_hi⟩ := hex_w₀
        obtain ⟨u₀, hu₀_mem, hu₀_lo⟩ := hex_u₀
        have hij_ne : i ≠ j := by
          intro heq
          have hval : i.val = (i.val + 1) % M := congr_arg Fin.val heq
          by_cases h1 : i.val + 1 < M
          · rw [Nat.mod_eq_of_lt h1] at hval; omega
          · rw [show i.val + 1 = M by omega, Nat.mod_self] at hval; omega
        have hji_ne : (j.val + 1) % M ≠ i.val := by
          dsimp [j]
          rw [Nat.mod_add_mod, Nat.add_assoc]
          by_cases h2 : i.val + 2 < M
          · rw [Nat.mod_eq_of_lt h2]; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        let e_i1 := C[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos)
        have hSubPair : V_i ∩ V_j ⊆ ({e_i1.1, e_i1.2} : Set R3) := by
          intro v hv
          have hv_ti : v ∈ surfTriVerts t_i := hVerts_i ▸ hv.1
          rcases hVertDich t_i ht_i v hv_ti with hv_lo | hv_hi
          · rcases hPairwise i j v hv w₀ hw₀_mem hv_lo hw₀_hi with heq | ⟨_, hvw⟩ | ⟨hmod, _⟩
            · exact absurd heq hij_ne
            · have hv1 : v = e_i1.1 := congr_arg Prod.fst hvw
              simp [hv1]
            · exact absurd hmod hji_ne
          · rcases hPairwise i j u₀ hu₀_mem v hv hu₀_lo hv_hi with heq | ⟨_, huv⟩ | ⟨hmod, _⟩
            · exact absurd heq hij_ne
            · have hv2 : v = e_i1.2 := congr_arg Prod.snd huv
              simp [hv2]
            · exact absurd hmod hji_ne
        have hy_seg_e1 : y ∈ segment ℝ e_i1.1 e_i1.2 := by
          have hpair : convexHull ℝ ({e_i1.1, e_i1.2} : Set R3) = segment ℝ e_i1.1 e_i1.2 :=
            convexHull_pair e_i1.1 e_i1.2
          rw [← hpair]
          exact convexHull_mono hSubPair hy_Vij
        have hy_eq : y = sliceEdgePt3D z e_i1 :=
          hSlicePtUniq z e_i1 hi1s.1 hi1s.2 y hy_seg_e1 hy2
        have hLiftEq : liftPt2D z p =
            liftPt2D z (Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt))) := by
          have hidx : Q[(iQ.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
              Q[(i.val + 1) % M]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hM_pos) hQLen.symm) :=
            hGetIdxEq Q _ _ (hModQ (iQ.val + 1))
          rw [hidx, hLiftQGet ((i.val + 1) % M) (Nat.mod_lt _ hM_pos)]
          exact hy_eq
        exact Set.mem_singleton_iff.mpr (hLiftInj z hLiftEq)

      · 
        intro iQ jQ hne hij hji
        rw [Set.disjoint_left]
        intro p hp_i hp_j
        have hi : iQ.val < M := Nat.lt_of_lt_of_eq iQ.isLt hQLen
        have hj : jQ.val < M := Nat.lt_of_lt_of_eq jQ.isLt hQLen
        let i : Fin M := ⟨iQ.val, hi⟩
        let j : Fin M := ⟨jQ.val, hj⟩
        let y : R3 := liftPt2D z p
        have hy2 : y 2 = z := hLift2 z p
        have hy_seg_i : y ∈ segment ℝ (sliceEdgePt3D z (C[i.val]'i.isLt))
            (sliceEdgePt3D z (C[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos))) := by
          rw [← hLiftSegIdx i.val i.isLt]
          exact Set.mem_image_of_mem _ hp_i
        have hy_seg_j : y ∈ segment ℝ (sliceEdgePt3D z (C[j.val]'j.isLt))
            (sliceEdgePt3D z (C[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos))) := by
          rw [← hLiftSegIdx j.val j.isLt]
          exact Set.mem_image_of_mem _ hp_j
        obtain ⟨hShare_i, t_i, ht_i, hVerts_i⟩ := hAdjTri i
        obtain ⟨hShare_j, t_j, ht_j, hVerts_j⟩ := hAdjTri j
        have hi0s := hEdgeStrict (C[i.val]'i.isLt) (List.getElem_mem i.isLt)
        have hi1s := hEdgeStrict (C[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos))
          (List.getElem_mem (Nat.mod_lt _ hM_pos))
        have hj0s := hEdgeStrict (C[j.val]'j.isLt) (List.getElem_mem j.isLt)
        have hj1s := hEdgeStrict (C[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos))
          (List.getElem_mem (Nat.mod_lt _ hM_pos))
        have hy_hull_i : y ∈ surfTriHull t_i := by
          have h := hTriSlice z _ _ t_i hi0s.1 hi0s.2 hi1s.1 hi1s.2 hShare_i hVerts_i
          exact (h.symm ▸ hy_seg_i).1
        have hy_hull_j : y ∈ surfTriHull t_j := by
          have h := hTriSlice z _ _ t_j hj0s.1 hj0s.2 hj1s.1 hj1s.2 hShare_j hVerts_j
          exact (h.symm ▸ hy_seg_j).1
        have hy_inter : y ∈ convexHull ℝ (surfTriVerts t_i ∩ surfTriVerts t_j) := by
          rw [← hConf.2.2.2 t_i ht_i t_j ht_j]
          exact ⟨hy_hull_i, hy_hull_j⟩
        let V_i : Set R3 := ({(C[i.val]'i.isLt).1, (C[i.val]'i.isLt).2} : Set R3) ∪
          {(C[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos)).1, (C[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos)).2}
        let V_j : Set R3 := ({(C[j.val]'j.isLt).1, (C[j.val]'j.isLt).2} : Set R3) ∪
          {(C[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos)).1, (C[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos)).2}
        have hy_Vij : y ∈ convexHull ℝ (V_i ∩ V_j) := by
          rwa [hVerts_i, hVerts_j] at hy_inter
        have hex_w₀ : ∃ w₀ ∈ V_i ∩ V_j, z_hi ≤ w₀ 2 := by
          by_contra hall_lo
          have hSub : V_i ∩ V_j ⊆ {x : R3 | x 2 ≤ z_lo} := by
            intro v hv
            rcases hVertDich t_i ht_i v (hVerts_i ▸ hv.1) with hle | hge
            · exact hle
            · exact absurd ⟨v, hv, hge⟩ hall_lo
          have hyle : y 2 ≤ z_lo := convexHull_min hSub (hHalfLoConv z_lo) hy_Vij
          linarith
        have hex_u₀ : ∃ u₀ ∈ V_i ∩ V_j, u₀ 2 ≤ z_lo := by
          by_contra hall_hi
          have hSub : V_i ∩ V_j ⊆ {x : R3 | z_hi ≤ x 2} := by
            intro v hv
            rcases hVertDich t_i ht_i v (hVerts_i ▸ hv.1) with hle | hge
            · exact absurd ⟨v, hv, hle⟩ hall_hi
            · exact hge
          have hyge : z_hi ≤ y 2 := convexHull_min hSub (hHalfHiConv z_hi) hy_Vij
          linarith
        obtain ⟨w₀, hw₀_mem, hw₀_hi⟩ := hex_w₀
        obtain ⟨u₀, hu₀_mem, hu₀_lo⟩ := hex_u₀
        rcases hPairwise i j u₀ hu₀_mem w₀ hw₀_mem hu₀_lo hw₀_hi with heq | ⟨h1, _⟩ | ⟨h2, _⟩
        · have hval : iQ.val = jQ.val := congr_arg (fun r : Fin M => r.val) heq
          exact hne hval
        · have h1' : (iQ.val + 1) % Q.length = jQ.val := by
            rw [hModQ]
            exact h1
          exact hij h1'
        · have h2' : (jQ.val + 1) % Q.length = iQ.val := by
            rw [hModQ]
            exact h2
          exact hji h2'

    exact ⟨hSimpleQ, hSliceEq⟩

  
  have hMemFinset : ∀ v : R3, v ∈ surfVertFinset K ↔ v ∈ K.flatMap surfTriVertList := by
    intro v
    dsimp only [surfVertFinset]
    exact @List.mem_toFinset R3 (Classical.decEq R3) (K.flatMap surfTriVertList) v

  have hTriVertInFinset : ∀ t ∈ K, ∀ v ∈ surfTriVerts t, v ∈ surfVertFinset K := by
    intro t ht v hv
    have hv_list : v ∈ surfTriVertList t := by simpa [surfTriVerts, surfTriVertList] using hv
    exact (hMemFinset v).mpr (List.mem_flatMap.mpr ⟨t, ht, hv_list⟩)

  have hDistinctTriVerts : ∀ t ∈ K, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
    intro t ht
    have hNC := hConf.2.1 t ht
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      apply hNC
      refine (collinear_pair ℝ t.1 t.2.2).subset ?_
      rintro x (rfl | rfl | rfl)
      · simp
      · rw [← heq]; simp
      · simp
    · intro heq
      apply hNC
      refine (collinear_pair ℝ t.1 t.2.1).subset ?_
      rintro x (rfl | rfl | rfl)
      · simp
      · simp
      · rw [← heq]; simp
    · intro heq
      apply hNC
      refine (collinear_pair ℝ t.1 t.2.1).subset ?_
      rintro x (rfl | rfl | rfl)
      · simp
      · simp
      · rw [← heq]; simp

  
  refine ⟨?_, ?_, ?_, ?_⟩

  · 
    intro z_lo z_hi a b C hC ha hab hb
    have hSlicePtBound : ∀ (z : ℝ), z_lo < z → z < z_hi →
        ∀ p ∈ C.map (sliceEdgePt2D z), |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 := by
      intro z hz_lo hz_hi p hp
      rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      let idx : Fin C.length := ⟨i, hi⟩
      obtain ⟨_, t, ht, hVerts⟩ := hC.2.2.2.2.2.1 idx
      obtain ⟨_, _, helo, hehi⟩ := hC.2.2.2.2.1 (C[idx.val]'idx.isLt) (List.getElem_mem idx.isLt)
      have hseg : sliceEdgePt3D z (C[idx.val]'idx.isLt) ∈
          segment ℝ (C[idx.val]'idx.isLt).1 (C[idx.val]'idx.isLt).2 :=
        hSlicePtSeg z (C[idx.val]'idx.isLt)
          (lt_of_le_of_lt helo hz_lo) (lt_of_lt_of_le hz_hi hehi)
      have hHull : sliceEdgePt3D z (C[idx.val]'idx.isLt) ∈ surfTriHull t :=
        segment_subset_convexHull
          (by rw [hVerts]; left; simp)
          (by rw [hVerts]; left; simp)
          hseg
      exact hBound (sliceEdgePt3D z (C[idx.val]'idx.isLt)) (Set.mem_biUnion ht hHull)

    have hLerpMap : ∀ (L : List (R3 × R3)) (θ : ℝ),
        lerpChain2D (L.map (sliceEdgePt2D a)) (L.map (sliceEdgePt2D b)) θ =
          L.map (sliceEdgePt2D ((1 - θ) * a + θ * b)) := by
      intro L θ
      induction L with
      | nil => rfl
      | cons e es ih =>
        simp only [List.map_cons, lerpChain2D, List.zipWith_cons_cons]
        rw [show List.zipWith (fun p q : ℝ × ℝ => (1 - θ) • p + θ • q)
              (es.map (sliceEdgePt2D a)) (es.map (sliceEdgePt2D b)) =
            lerpChain2D (es.map (sliceEdgePt2D a)) (es.map (sliceEdgePt2D b)) θ from rfl, ih]
        congr 1
        apply Prod.ext
        · change (1 - θ) * (e.1 0 + ((a - e.1 2) / (e.2 2 - e.1 2)) * (e.2 0 - e.1 0)) +
              θ * (e.1 0 + ((b - e.1 2) / (e.2 2 - e.1 2)) * (e.2 0 - e.1 0)) =
            e.1 0 + (((1 - θ) * a + θ * b - e.1 2) / (e.2 2 - e.1 2)) * (e.2 0 - e.1 0)
          simp only [div_eq_mul_inv]
          ring
        · change (1 - θ) * (e.1 1 + ((a - e.1 2) / (e.2 2 - e.1 2)) * (e.2 1 - e.1 1)) +
              θ * (e.1 1 + ((b - e.1 2) / (e.2 2 - e.1 2)) * (e.2 1 - e.1 1)) =
            e.1 1 + (((1 - θ) * a + θ * b - e.1 2) / (e.2 2 - e.1 2)) * (e.2 1 - e.1 1)
          simp only [div_eq_mul_inv]
          ring

    have hAlgBot : ∀ (x₀ z₀ x₁ d₁ x₂ d₂ : ℝ), a - z₀ ≠ 0 →
        (x₀ + (b - z₀) / d₁ * x₁) - (x₀ + (b - z₀) / d₂ * x₂) =
          ((b - z₀) / (a - z₀)) *
            ((x₀ + (a - z₀) / d₁ * x₁) - (x₀ + (a - z₀) / d₂ * x₂)) := by
      intro x₀ z₀ x₁ d₁ x₂ d₂ hne
      have hmul : ((b - z₀) / (a - z₀)) * (a - z₀) = b - z₀ := div_mul_cancel₀ _ hne
      calc (x₀ + (b - z₀) / d₁ * x₁) - (x₀ + (b - z₀) / d₂ * x₂)
          = (b - z₀) * (x₁ * d₁⁻¹ - x₂ * d₂⁻¹) := by simp only [div_eq_mul_inv]; ring
        _ = (((b - z₀) / (a - z₀)) * (a - z₀)) * (x₁ * d₁⁻¹ - x₂ * d₂⁻¹) := by rw [hmul]
        _ = ((b - z₀) / (a - z₀)) *
              ((x₀ + (a - z₀) / d₁ * x₁) - (x₀ + (a - z₀) / d₂ * x₂)) := by
            simp only [div_eq_mul_inv]; ring

    have hAlgTop : ∀ (x₀ z₀ x₁ d₁ x₂ d₂ : ℝ), z₀ - a ≠ 0 →
        (x₀ + (z₀ - b) / d₁ * x₁) - (x₀ + (z₀ - b) / d₂ * x₂) =
          ((z₀ - b) / (z₀ - a)) *
            ((x₀ + (z₀ - a) / d₁ * x₁) - (x₀ + (z₀ - a) / d₂ * x₂)) := by
      intro x₀ z₀ x₁ d₁ x₂ d₂ hne
      have hmul : ((z₀ - b) / (z₀ - a)) * (z₀ - a) = z₀ - b := div_mul_cancel₀ _ hne
      calc (x₀ + (z₀ - b) / d₁ * x₁) - (x₀ + (z₀ - b) / d₂ * x₂)
          = (z₀ - b) * (x₁ * d₁⁻¹ - x₂ * d₂⁻¹) := by simp only [div_eq_mul_inv]; ring
        _ = (((z₀ - b) / (z₀ - a)) * (z₀ - a)) * (x₁ * d₁⁻¹ - x₂ * d₂⁻¹) := by rw [hmul]
        _ = ((z₀ - b) / (z₀ - a)) *
              ((x₀ + (z₀ - a) / d₁ * x₁) - (x₀ + (z₀ - a) / d₂ * x₂)) := by
            simp only [div_eq_mul_inv]; ring

    refine ⟨hR₀, hab, by simp, by simpa using hC.2.1,
      hSlicePtBound a ha (lt_trans hab hb),
      hSlicePtBound b (lt_trans ha hab) hb, ?_, ?_⟩
    · 
      intro i hi_b hj_b
      have hiC : i.val < C.length := by simpa using i.isLt
      let idx : Fin C.length := ⟨i.val, hiC⟩
      have hM_pos : 0 < C.length := Nat.zero_lt_of_lt hiC
      let j : ℕ := (idx.val + 1) % C.length
      have hjC : j < C.length := Nat.mod_lt _ hM_pos
      let e₀ := C[idx.val]'idx.isLt
      let e₁ := C[j]'hjC
      have hPa0 : (C.map (sliceEdgePt2D a))[i.val]'i.isLt = sliceEdgePt2D a e₀ :=
        List.getElem_map _
      have hPb0 : (C.map (sliceEdgePt2D b))[i.val]'hi_b = sliceEdgePt2D b e₀ :=
        List.getElem_map _
      have hModPa : ∀ n : ℕ, n % (C.map (sliceEdgePt2D a)).length = n % C.length :=
        fun n => by rw [List.length_map]
      have hPa1 : (C.map (sliceEdgePt2D a))[(i.val + 1) % (C.map (sliceEdgePt2D a)).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          sliceEdgePt2D a e₁ := by
        have hidx : (C.map (sliceEdgePt2D a))[(i.val + 1) % (C.map (sliceEdgePt2D a)).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            (C.map (sliceEdgePt2D a))[j]'(by simp [j, hjC]) :=
          hGetIdxEq (C.map (sliceEdgePt2D a)) _ _ (hModPa (i.val + 1))
        rw [hidx, List.getElem_map]
      have hPb1 : (C.map (sliceEdgePt2D b))[(i.val + 1) % (C.map (sliceEdgePt2D a)).length]'hj_b =
          sliceEdgePt2D b e₁ := by
        have hidx : (C.map (sliceEdgePt2D b))[(i.val + 1) % (C.map (sliceEdgePt2D a)).length]'hj_b =
            (C.map (sliceEdgePt2D b))[j]'(by simp [j, hjC]) :=
          hGetIdxEq (C.map (sliceEdgePt2D b)) _ _ (hModPa (i.val + 1))
        rw [hidx, List.getElem_map]
      rw [hPa0, hPb0, hPa1, hPb1]
      obtain ⟨_, _, he0lo, he0hi⟩ := hC.2.2.2.2.1 e₀ (List.getElem_mem idx.isLt)
      obtain ⟨_, _, he1lo, he1hi⟩ := hC.2.2.2.2.1 e₁ (List.getElem_mem hjC)
      obtain ⟨hShare, _⟩ := hC.2.2.2.2.2.1 idx
      change (e₀.1 = e₁.1 ∨ e₀.2 = e₁.2) at hShare
      rcases hShare with he1 | he2
      · 
        have hau_pos : 0 < a - e₀.1 2 := by linarith
        have hbu_pos : 0 < b - e₀.1 2 := by linarith
        have hau_ne : a - e₀.1 2 ≠ 0 := ne_of_gt hau_pos
        have he1' : e₁.1 = e₀.1 := he1.symm
        refine ⟨(b - e₀.1 2) / (a - e₀.1 2), div_pos hbu_pos hau_pos, ?_⟩
        apply Prod.ext
        · change (e₁.1 0 + ((b - e₁.1 2) / (e₁.2 2 - e₁.1 2)) * (e₁.2 0 - e₁.1 0)) -
              (e₀.1 0 + ((b - e₀.1 2) / (e₀.2 2 - e₀.1 2)) * (e₀.2 0 - e₀.1 0)) =
            ((b - e₀.1 2) / (a - e₀.1 2)) *
              ((e₁.1 0 + ((a - e₁.1 2) / (e₁.2 2 - e₁.1 2)) * (e₁.2 0 - e₁.1 0)) -
               (e₀.1 0 + ((a - e₀.1 2) / (e₀.2 2 - e₀.1 2)) * (e₀.2 0 - e₀.1 0)))
          rw [he1']
          exact hAlgBot (e₀.1 0) (e₀.1 2) (e₁.2 0 - e₀.1 0) (e₁.2 2 - e₀.1 2)
            (e₀.2 0 - e₀.1 0) (e₀.2 2 - e₀.1 2) hau_ne
        · change (e₁.1 1 + ((b - e₁.1 2) / (e₁.2 2 - e₁.1 2)) * (e₁.2 1 - e₁.1 1)) -
              (e₀.1 1 + ((b - e₀.1 2) / (e₀.2 2 - e₀.1 2)) * (e₀.2 1 - e₀.1 1)) =
            ((b - e₀.1 2) / (a - e₀.1 2)) *
              ((e₁.1 1 + ((a - e₁.1 2) / (e₁.2 2 - e₁.1 2)) * (e₁.2 1 - e₁.1 1)) -
               (e₀.1 1 + ((a - e₀.1 2) / (e₀.2 2 - e₀.1 2)) * (e₀.2 1 - e₀.1 1)))
          rw [he1']
          exact hAlgBot (e₀.1 1) (e₀.1 2) (e₁.2 1 - e₀.1 1) (e₁.2 2 - e₀.1 2)
            (e₀.2 1 - e₀.1 1) (e₀.2 2 - e₀.1 2) hau_ne
      · 
        have hwa_pos : 0 < e₀.2 2 - a := by linarith
        have hwb_pos : 0 < e₀.2 2 - b := by linarith
        have hwa_ne : e₀.2 2 - a ≠ 0 := ne_of_gt hwa_pos
        have he2' : e₁.2 = e₀.2 := he2.symm
        refine ⟨(e₀.2 2 - b) / (e₀.2 2 - a), div_pos hwb_pos hwa_pos, ?_⟩
        have hTop0a := hSlicePtTopForm a e₀ (by linarith)
        have hTop0b := hSlicePtTopForm b e₀ (by linarith)
        have hTop1a := hSlicePtTopForm a e₁ (by linarith)
        have hTop1b := hSlicePtTopForm b e₁ (by linarith)
        apply Prod.ext
        · change (sliceEdgePt3D b e₁) 0 - (sliceEdgePt3D b e₀) 0 =
            ((e₀.2 2 - b) / (e₀.2 2 - a)) * ((sliceEdgePt3D a e₁) 0 - (sliceEdgePt3D a e₀) 0)
          rw [hTop1b, hTop0b, hTop1a, hTop0a]
          change (e₁.2 0 + ((e₁.2 2 - b) / (e₁.2 2 - e₁.1 2)) * (e₁.1 0 - e₁.2 0)) -
              (e₀.2 0 + ((e₀.2 2 - b) / (e₀.2 2 - e₀.1 2)) * (e₀.1 0 - e₀.2 0)) =
            ((e₀.2 2 - b) / (e₀.2 2 - a)) *
              ((e₁.2 0 + ((e₁.2 2 - a) / (e₁.2 2 - e₁.1 2)) * (e₁.1 0 - e₁.2 0)) -
               (e₀.2 0 + ((e₀.2 2 - a) / (e₀.2 2 - e₀.1 2)) * (e₀.1 0 - e₀.2 0)))
          rw [he2']
          exact hAlgTop (e₀.2 0) (e₀.2 2) (e₁.1 0 - e₀.2 0) (e₀.2 2 - e₁.1 2)
            (e₀.1 0 - e₀.2 0) (e₀.2 2 - e₀.1 2) hwa_ne
        · change (sliceEdgePt3D b e₁) 1 - (sliceEdgePt3D b e₀) 1 =
            ((e₀.2 2 - b) / (e₀.2 2 - a)) * ((sliceEdgePt3D a e₁) 1 - (sliceEdgePt3D a e₀) 1)
          rw [hTop1b, hTop0b, hTop1a, hTop0a]
          change (e₁.2 1 + ((e₁.2 2 - b) / (e₁.2 2 - e₁.1 2)) * (e₁.1 1 - e₁.2 1)) -
              (e₀.2 1 + ((e₀.2 2 - b) / (e₀.2 2 - e₀.1 2)) * (e₀.1 1 - e₀.2 1)) =
            ((e₀.2 2 - b) / (e₀.2 2 - a)) *
              ((e₁.2 1 + ((e₁.2 2 - a) / (e₁.2 2 - e₁.1 2)) * (e₁.1 1 - e₁.2 1)) -
               (e₀.2 1 + ((e₀.2 2 - a) / (e₀.2 2 - e₀.1 2)) * (e₀.1 1 - e₀.2 1)))
          rw [he2']
          exact hAlgTop (e₀.2 1) (e₀.2 2) (e₁.1 1 - e₀.2 1) (e₀.2 2 - e₁.1 2)
            (e₀.1 1 - e₀.2 1) (e₀.2 2 - e₀.1 2) hwa_ne
    · 
      intro θ ⟨hθ0, hθ1⟩
      let z := (1 - θ) * a + θ * b
      have hz_lo : z_lo < z := by dsimp [z]; nlinarith
      have hz_hi : z < z_hi := by dsimp [z]; nlinarith
      dsimp only
      rw [hLerpMap C θ]
      exact hLevelSlice z_lo z_hi z C hC hz_lo hz_hi

  · 
    intro L u
    rcases le_or_gt L.length u with hle | hu
    · have hrot : rotList2D L u = L := by
        unfold rotList2D
        rw [List.drop_of_length_le hle, List.take_of_length_le hle, List.nil_append]
      rw [hrot]
    · let M := L.length
      have hM_pos : 0 < M := Nat.zero_lt_of_lt hu
      have hLen' : (rotList2D L u).length = M := by
        unfold rotList2D
        rw [List.length_append, List.length_drop, List.length_take]
        dsimp [M]
        omega
      have hModRot : ∀ n : ℕ, n % (rotList2D L u).length = n % M := fun n => by rw [hLen']
      have hGet' : ∀ (k : ℕ) (hk : k < M),
          (rotList2D L u)[k]'(Nat.lt_of_lt_of_eq hk hLen'.symm) =
            L[(k + u) % M]'(Nat.mod_lt _ hM_pos) := by
        intro k hk
        have hk_app : k < (L.drop u ++ L.take u).length := Nat.lt_of_lt_of_eq hk hLen'.symm
        change (L.drop u ++ L.take u)[k]'hk_app = L[(k + u) % M]'(Nat.mod_lt _ hM_pos)
        by_cases hku : k < (L.drop u).length
        · rw [List.getElem_append_left hku, List.getElem_drop]
          have hlt : k + u < M := by rw [List.length_drop] at hku; dsimp [M]; omega
          have hmod : (k + u) % M = u + k := by
            rw [Nat.mod_eq_of_lt hlt]
            omega
          exact hGetIdxEq L _ _ hmod.symm
        · have hge : (L.drop u).length ≤ k := Nat.le_of_not_lt hku
          rw [List.getElem_append_right hge, List.getElem_take]
          have hlen_drop : (L.drop u).length = M - u := List.length_drop
          have hgeM : M ≤ k + u := by rw [hlen_drop] at hge; omega
          have hltM : k + u - M < M := by dsimp [M] at hk hu ⊢; omega
          have hmod : (k + u) % M = k - (L.drop u).length := by
            rw [Nat.mod_eq_sub_mod hgeM, Nat.mod_eq_of_lt hltM, hlen_drop]
            omega
          exact hGetIdxEq L _ _ hmod.symm
      have hSeg' : ∀ (k : ℕ) (hk : k < M),
          segment ℝ ((rotList2D L u)[k]'(Nat.lt_of_lt_of_eq hk hLen'.symm))
            ((rotList2D L u)[(k + 1) % (rotList2D L u).length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_eq hM_pos hLen'.symm))) =
          segment ℝ (L[(k + u) % M]'(Nat.mod_lt _ hM_pos))
            (L[((k + u) % M + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
        intro k hk
        have hidx1 :
            (rotList2D L u)[(k + 1) % (rotList2D L u).length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_eq hM_pos hLen'.symm)) =
            (rotList2D L u)[(k + 1) % M]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hM_pos) hLen'.symm) :=
          hGetIdxEq (rotList2D L u) _ _ (hModRot (k + 1))
        rw [hGet' k hk, hidx1, hGet' ((k + 1) % M) (Nat.mod_lt _ hM_pos)]
        have hmod_succ : ((k + 1) % M + u) % M = ((k + u) % M + 1) % M := by
          calc ((k + 1) % M + u) % M = (k + 1 + u) % M := Nat.mod_add_mod _ _ _
            _ = (k + u + 1) % M := by congr 1; omega
            _ = ((k + u) % M + 1) % M := (Nat.mod_add_mod (k + u) M 1).symm
        rw [hGetIdxEq L _ _ hmod_succ]
      apply Set.Subset.antisymm
      · intro p hp
        unfold polyEdgeSet2D at hp ⊢
        rw [Set.mem_iUnion] at hp ⊢
        rcases hp with ⟨i, hp_i⟩
        have hi : i.val < M := Nat.lt_of_lt_of_eq i.isLt hLen'
        rw [hSeg' i.val hi] at hp_i
        exact ⟨⟨(i.val + u) % M, Nat.mod_lt _ hM_pos⟩, hp_i⟩
      · intro p hp
        unfold polyEdgeSet2D at hp ⊢
        rw [Set.mem_iUnion] at hp ⊢
        rcases hp with ⟨j, hp_j⟩
        let k : ℕ := (j.val + (M - u)) % M
        have hk : k < M := Nat.mod_lt _ hM_pos
        have hku_eq : (k + u) % M = j.val := by
          dsimp [k]
          calc ((j.val + (M - u)) % M + u) % M
              = (j.val + (M - u) + u) % M := Nat.mod_add_mod _ _ _
            _ = (j.val + M) % M := by congr 1; dsimp [M] at hu ⊢; omega
            _ = j.val % M := Nat.add_mod_right _ _
            _ = j.val := Nat.mod_eq_of_lt j.isLt
        refine ⟨⟨k, Nat.lt_of_lt_of_eq hk hLen'.symm⟩, ?_⟩
        rw [hSeg' k hk]
        have heq1 : L[(k + u) % M]'(Nat.mod_lt _ hM_pos) = L[j.val]'j.isLt :=
          hGetIdxEq L _ _ hku_eq
        have heq2 : L[((k + u) % M + 1) % M]'(Nat.mod_lt _ hM_pos) =
            L[(j.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
          hGetIdxEq L _ _ (by dsimp [M]; rw [hku_eq])
        rw [heq1, heq2]
        exact hp_j

  · 
    intro v₀ z₁ z_cut C₀ _hv₀ hMin hlo hhi hC₀ _hBot
    have hSliceCut := (hLevelSlice (v₀ 2) z₁ z_cut C₀ hC₀ hlo hhi).2
    rw [← hSliceCut]
    let B_bot : Set R3 := surfCarrier K ∩ {y : R3 | y 2 = z_cut}
    have hB_ne : B_bot.Nonempty := by
      dsimp [B_bot]
      rw [hSliceCut]
      let Q₀ := C₀.map (sliceEdgePt2D z_cut)
      have hQ₀_pos : 0 < Q₀.length := by simp [Q₀]; linarith [hC₀.2.1]
      refine ⟨liftPt2D z_cut (Q₀[0]'hQ₀_pos), Set.mem_image_of_mem _ ?_⟩
      unfold polyEdgeSet2D
      exact Set.mem_iUnion.mpr ⟨⟨0, hQ₀_pos⟩, left_mem_segment ℝ _ _⟩
    obtain ⟨b_star, hb_star⟩ := hB_ne
    apply Set.Subset.antisymm
    · 
      rintro y ⟨hyC, hy_le⟩
      change y 2 ≤ z_cut at hy_le
      simp only [surfCarrier, Set.mem_iUnion] at hyC
      rcases hyC with ⟨t, ht, hyt⟩
      have hv₀_in_t : v₀ ∈ surfTriVerts t := by
        by_contra hnv
        have hSub : surfTriVerts t ⊆ {x : R3 | z₁ ≤ x 2} := by
          intro v hv
          rcases hMin v (hTriVertInFinset t ht v hv) with rfl | hge
          · exact absurd hv hnv
          · exact hge
        have hy_ge : z₁ ≤ y 2 := convexHull_min hSub (hHalfHiConv z₁) hyt
        linarith
      obtain ⟨hd12, hd23, hd13⟩ := hDistinctTriVerts t ht
      have hDecomp : ∃ w₁ w₂ : R3,
          surfTriVerts t = {v₀, w₁, w₂} ∧
          w₁ ∈ surfTriVerts t ∧ w₂ ∈ surfTriVerts t ∧ w₁ ≠ v₀ ∧ w₂ ≠ v₀ := by
        rcases hv₀_in_t with rfl | rfl | rfl
        · exact ⟨t.2.1, t.2.2, rfl, by simp [surfTriVerts], by simp [surfTriVerts],
            Ne.symm hd12, Ne.symm hd13⟩
        · refine ⟨t.1, t.2.2, ?_, by simp [surfTriVerts], by simp [surfTriVerts],
            hd12, Ne.symm hd23⟩
          ext x; simp [surfTriVerts]; tauto
        · refine ⟨t.1, t.2.1, ?_, by simp [surfTriVerts], by simp [surfTriVerts],
            hd13, hd23⟩
          ext x; simp [surfTriVerts]; tauto
      obtain ⟨w₁, w₂, hVertsEq, hw₁_t, hw₂_t, hw₁_ne, hw₂_ne⟩ := hDecomp
      have hw₁_ge : z₁ ≤ w₁ 2 :=
        (hMin w₁ (hTriVertInFinset t ht w₁ hw₁_t)).resolve_left hw₁_ne
      have hw₂_ge : z₁ ≤ w₂ 2 :=
        (hMin w₂ (hTriVertInFinset t ht w₂ hw₂_t)).resolve_left hw₂_ne
      unfold surfTriHull at hyt
      rw [hVertsEq, hMemConvexHull3] at hyt
      rcases hyt with ⟨l₀, l₁, l₂, hl₀, hl₁, hl₂, hlsum, rfl⟩
      rcases eq_or_lt_of_le (add_nonneg hl₁ hl₂) with hμ0 | hμ_pos
      · have hl₁0 : l₁ = 0 := by linarith
        have hl₂0 : l₂ = 0 := by linarith
        have hl₀1 : l₀ = 1 := by linarith
        have hy_eq : l₀ • v₀ + l₁ • w₁ + l₂ • w₂ = v₀ := by simp [hl₀1, hl₁0, hl₂0]
        rw [hy_eq]
        exact Set.mem_biUnion hb_star (left_mem_segment ℝ v₀ b_star)
      · let μ : ℝ := l₁ + l₂
        have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
        let q : R3 := (l₁ / μ) • w₁ + (l₂ / μ) • w₂
        have hq_sum : l₁ / μ + l₂ / μ = 1 := by
          dsimp [μ]; rw [← add_div]; exact div_self hμ_ne
        have hq_hull : q ∈ surfTriHull t :=
          (convex_convexHull ℝ (surfTriVerts t))
            (subset_convexHull ℝ _ hw₁_t) (subset_convexHull ℝ _ hw₂_t)
            (div_nonneg hl₁ (le_of_lt hμ_pos)) (div_nonneg hl₂ (le_of_lt hμ_pos)) hq_sum
        have hq_ge : z₁ ≤ q 2 := by
          change z₁ ≤ (l₁ / μ) * w₁ 2 + (l₂ / μ) * w₂ 2
          calc z₁ = (l₁ / μ + l₂ / μ) * z₁ := by rw [hq_sum, one_mul]
            _ = (l₁ / μ) * z₁ + (l₂ / μ) * z₁ := by ring
            _ ≤ (l₁ / μ) * w₁ 2 + (l₂ / μ) * w₂ 2 :=
                add_le_add
                  (mul_le_mul_of_nonneg_left hw₁_ge (div_nonneg hl₁ (le_of_lt hμ_pos)))
                  (mul_le_mul_of_nonneg_left hw₂_ge (div_nonneg hl₂ (le_of_lt hμ_pos)))
        have hy_as_q : l₀ • v₀ + l₁ • w₁ + l₂ • w₂ = (1 - μ) • v₀ + μ • q := by
          ext i
          change l₀ * v₀ i + l₁ * w₁ i + l₂ * w₂ i =
            (1 - μ) * v₀ i + μ * ((l₁ / μ) * w₁ i + (l₂ / μ) * w₂ i)
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ l₁ hμ_ne,
              ← mul_assoc, mul_div_cancel₀ l₂ hμ_ne,
              show 1 - μ = l₀ by dsimp [μ]; linarith, ← add_assoc]
        have hqv_pos : 0 < q 2 - v₀ 2 := by linarith
        have hqv_ne : q 2 - v₀ 2 ≠ 0 := ne_of_gt hqv_pos
        let τ_star : ℝ := (z_cut - v₀ 2) / (q 2 - v₀ 2)
        have hτ_pos : 0 < τ_star := div_pos (by linarith) hqv_pos
        have hτ_ne : τ_star ≠ 0 := ne_of_gt hτ_pos
        have hτ_lt1 : τ_star < 1 := (div_lt_one hqv_pos).mpr (by linarith)
        let b : R3 := (1 - τ_star) • v₀ + τ_star • q
        have hb_hull : b ∈ surfTriHull t :=
          (convex_convexHull ℝ (surfTriVerts t))
            (subset_convexHull ℝ _ hv₀_in_t) hq_hull
            (by linarith) (le_of_lt hτ_pos) (by ring)
        have hb2 : b 2 = z_cut := by
          change (1 - τ_star) * v₀ 2 + τ_star * q 2 = z_cut
          calc (1 - τ_star) * v₀ 2 + τ_star * q 2
              = v₀ 2 + τ_star * (q 2 - v₀ 2) := by ring
            _ = v₀ 2 + (z_cut - v₀ 2) := by dsimp [τ_star]; rw [div_mul_cancel₀ _ hqv_ne]
            _ = z_cut := by ring
        have hb_mem : b ∈ B_bot := ⟨Set.mem_biUnion ht hb_hull, hb2⟩
        have hy2_eq : (l₀ • v₀ + l₁ • w₁ + l₂ • w₂) 2 = v₀ 2 + μ * (q 2 - v₀ 2) := by
          rw [hy_as_q]
          change (1 - μ) * v₀ 2 + μ * q 2 = v₀ 2 + μ * (q 2 - v₀ 2)
          ring
        have hμ_le_τ : μ ≤ τ_star := by
          have hmul_le : μ * (q 2 - v₀ 2) ≤ τ_star * (q 2 - v₀ 2) := by
            have h1 : τ_star * (q 2 - v₀ 2) = z_cut - v₀ 2 := by
              dsimp [τ_star]; exact div_mul_cancel₀ _ hqv_ne
            linarith
          exact le_of_mul_le_mul_right hmul_le hqv_pos
        let s : ℝ := μ / τ_star
        have hs_nn : 0 ≤ s := div_nonneg (le_of_lt hμ_pos) (le_of_lt hτ_pos)
        have hs_le1 : s ≤ 1 := (div_le_one hτ_pos).mpr hμ_le_τ
        refine Set.mem_biUnion hb_mem ?_
        rw [segment_eq_image ℝ]
        refine ⟨s, ⟨hs_nn, hs_le1⟩, ?_⟩
        rw [hy_as_q]
        ext i
        change (1 - s) * v₀ i + s * ((1 - τ_star) * v₀ i + τ_star * q i) =
          (1 - μ) * v₀ i + μ * q i
        have hsτ : s * τ_star = μ := div_mul_cancel₀ μ hτ_ne
        calc (1 - s) * v₀ i + s * ((1 - τ_star) * v₀ i + τ_star * q i)
            = (1 - s * τ_star) * v₀ i + (s * τ_star) * q i := by ring
          _ = (1 - μ) * v₀ i + μ * q i := by rw [hsτ]
    · 
      intro y hy
      simp only [coneSet3D, Set.mem_iUnion] at hy
      rcases hy with ⟨b, ⟨hbC, hb2⟩, hy_seg⟩
      change b 2 = z_cut at hb2
      simp only [surfCarrier, Set.mem_iUnion] at hbC
      rcases hbC with ⟨t, ht, hbt⟩
      have hv₀_in_t : v₀ ∈ surfTriVerts t := by
        by_contra hnv
        have hSub : surfTriVerts t ⊆ {x : R3 | z₁ ≤ x 2} := by
          intro v hv
          rcases hMin v (hTriVertInFinset t ht v hv) with rfl | hge
          · exact absurd hv hnv
          · exact hge
        have hb_ge : z₁ ≤ b 2 := convexHull_min hSub (hHalfHiConv z₁) hbt
        linarith
      have hy_hull : y ∈ surfTriHull t :=
        (convex_convexHull ℝ (surfTriVerts t)).segment_subset
          (subset_convexHull ℝ _ hv₀_in_t) hbt hy_seg
      refine ⟨Set.mem_biUnion ht hy_hull, ?_⟩
      rw [segment_eq_image ℝ] at hy_seg
      rcases hy_seg with ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩
      change (1 - τ) * v₀ 2 + τ * b 2 ≤ z_cut
      rw [hb2]
      nlinarith

  · 
    intro v_N z_prev z_cut C_top _hv_N hMax hlo hhi hC_top _hTop
    have hSliceCut := (hLevelSlice z_prev (v_N 2) z_cut C_top hC_top hlo hhi).2
    rw [← hSliceCut]
    let B_top : Set R3 := surfCarrier K ∩ {y : R3 | y 2 = z_cut}
    have hB_ne : B_top.Nonempty := by
      dsimp [B_top]
      rw [hSliceCut]
      let Q_top := C_top.map (sliceEdgePt2D z_cut)
      have hQ_pos : 0 < Q_top.length := by simp [Q_top]; linarith [hC_top.2.1]
      refine ⟨liftPt2D z_cut (Q_top[0]'hQ_pos), Set.mem_image_of_mem _ ?_⟩
      unfold polyEdgeSet2D
      exact Set.mem_iUnion.mpr ⟨⟨0, hQ_pos⟩, left_mem_segment ℝ _ _⟩
    obtain ⟨b_star, hb_star⟩ := hB_ne
    apply Set.Subset.antisymm
    · 
      rintro y ⟨hyC, hy_ge⟩
      change z_cut ≤ y 2 at hy_ge
      simp only [surfCarrier, Set.mem_iUnion] at hyC
      rcases hyC with ⟨t, ht, hyt⟩
      have hvN_in_t : v_N ∈ surfTriVerts t := by
        by_contra hnv
        have hSub : surfTriVerts t ⊆ {x : R3 | x 2 ≤ z_prev} := by
          intro v hv
          rcases hMax v (hTriVertInFinset t ht v hv) with rfl | hle
          · exact absurd hv hnv
          · exact hle
        have hy_le : y 2 ≤ z_prev := convexHull_min hSub (hHalfLoConv z_prev) hyt
        linarith
      obtain ⟨hd12, hd23, hd13⟩ := hDistinctTriVerts t ht
      have hDecomp : ∃ u₁ u₂ : R3,
          surfTriVerts t = {v_N, u₁, u₂} ∧
          u₁ ∈ surfTriVerts t ∧ u₂ ∈ surfTriVerts t ∧ u₁ ≠ v_N ∧ u₂ ≠ v_N := by
        rcases hvN_in_t with rfl | rfl | rfl
        · exact ⟨t.2.1, t.2.2, rfl, by simp [surfTriVerts], by simp [surfTriVerts],
            Ne.symm hd12, Ne.symm hd13⟩
        · refine ⟨t.1, t.2.2, ?_, by simp [surfTriVerts], by simp [surfTriVerts],
            hd12, Ne.symm hd23⟩
          ext x; simp [surfTriVerts]; tauto
        · refine ⟨t.1, t.2.1, ?_, by simp [surfTriVerts], by simp [surfTriVerts],
            hd13, hd23⟩
          ext x; simp [surfTriVerts]; tauto
      obtain ⟨u₁, u₂, hVertsEq, hu₁_t, hu₂_t, hu₁_ne, hu₂_ne⟩ := hDecomp
      have hu₁_le : u₁ 2 ≤ z_prev :=
        (hMax u₁ (hTriVertInFinset t ht u₁ hu₁_t)).resolve_left hu₁_ne
      have hu₂_le : u₂ 2 ≤ z_prev :=
        (hMax u₂ (hTriVertInFinset t ht u₂ hu₂_t)).resolve_left hu₂_ne
      unfold surfTriHull at hyt
      rw [hVertsEq, hMemConvexHull3] at hyt
      rcases hyt with ⟨l₀, l₁, l₂, hl₀, hl₁, hl₂, hlsum, rfl⟩
      rcases eq_or_lt_of_le (add_nonneg hl₁ hl₂) with hμ0 | hμ_pos
      · have hl₁0 : l₁ = 0 := by linarith
        have hl₂0 : l₂ = 0 := by linarith
        have hl₀1 : l₀ = 1 := by linarith
        have hy_eq : l₀ • v_N + l₁ • u₁ + l₂ • u₂ = v_N := by simp [hl₀1, hl₁0, hl₂0]
        rw [hy_eq]
        exact Set.mem_biUnion hb_star (left_mem_segment ℝ v_N b_star)
      · let μ : ℝ := l₁ + l₂
        have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
        let q : R3 := (l₁ / μ) • u₁ + (l₂ / μ) • u₂
        have hq_sum : l₁ / μ + l₂ / μ = 1 := by
          dsimp [μ]; rw [← add_div]; exact div_self hμ_ne
        have hq_hull : q ∈ surfTriHull t :=
          (convex_convexHull ℝ (surfTriVerts t))
            (subset_convexHull ℝ _ hu₁_t) (subset_convexHull ℝ _ hu₂_t)
            (div_nonneg hl₁ (le_of_lt hμ_pos)) (div_nonneg hl₂ (le_of_lt hμ_pos)) hq_sum
        have hq_le : q 2 ≤ z_prev := by
          change (l₁ / μ) * u₁ 2 + (l₂ / μ) * u₂ 2 ≤ z_prev
          calc (l₁ / μ) * u₁ 2 + (l₂ / μ) * u₂ 2
              ≤ (l₁ / μ) * z_prev + (l₂ / μ) * z_prev :=
                add_le_add
                  (mul_le_mul_of_nonneg_left hu₁_le (div_nonneg hl₁ (le_of_lt hμ_pos)))
                  (mul_le_mul_of_nonneg_left hu₂_le (div_nonneg hl₂ (le_of_lt hμ_pos)))
            _ = (l₁ / μ + l₂ / μ) * z_prev := by ring
            _ = z_prev := by rw [hq_sum, one_mul]
        have hy_as_q : l₀ • v_N + l₁ • u₁ + l₂ • u₂ = (1 - μ) • v_N + μ • q := by
          ext i
          change l₀ * v_N i + l₁ * u₁ i + l₂ * u₂ i =
            (1 - μ) * v_N i + μ * ((l₁ / μ) * u₁ i + (l₂ / μ) * u₂ i)
          rw [mul_add, ← mul_assoc, mul_div_cancel₀ l₁ hμ_ne,
              ← mul_assoc, mul_div_cancel₀ l₂ hμ_ne,
              show 1 - μ = l₀ by dsimp [μ]; linarith, ← add_assoc]
        have hvq_pos : 0 < v_N 2 - q 2 := by linarith
        have hvq_ne : v_N 2 - q 2 ≠ 0 := ne_of_gt hvq_pos
        let τ_star : ℝ := (v_N 2 - z_cut) / (v_N 2 - q 2)
        have hτ_pos : 0 < τ_star := div_pos (by linarith) hvq_pos
        have hτ_ne : τ_star ≠ 0 := ne_of_gt hτ_pos
        have hτ_lt1 : τ_star < 1 := (div_lt_one hvq_pos).mpr (by linarith)
        let b : R3 := (1 - τ_star) • v_N + τ_star • q
        have hb_hull : b ∈ surfTriHull t :=
          (convex_convexHull ℝ (surfTriVerts t))
            (subset_convexHull ℝ _ hvN_in_t) hq_hull
            (by linarith) (le_of_lt hτ_pos) (by ring)
        have hb2 : b 2 = z_cut := by
          change (1 - τ_star) * v_N 2 + τ_star * q 2 = z_cut
          calc (1 - τ_star) * v_N 2 + τ_star * q 2
              = v_N 2 - τ_star * (v_N 2 - q 2) := by ring
            _ = v_N 2 - (v_N 2 - z_cut) := by dsimp [τ_star]; rw [div_mul_cancel₀ _ hvq_ne]
            _ = z_cut := by ring
        have hb_mem : b ∈ B_top := ⟨Set.mem_biUnion ht hb_hull, hb2⟩
        have hy2_eq : (l₀ • v_N + l₁ • u₁ + l₂ • u₂) 2 = v_N 2 - μ * (v_N 2 - q 2) := by
          rw [hy_as_q]
          change (1 - μ) * v_N 2 + μ * q 2 = v_N 2 - μ * (v_N 2 - q 2)
          ring
        have hμ_le_τ : μ ≤ τ_star := by
          have hmul_le : μ * (v_N 2 - q 2) ≤ τ_star * (v_N 2 - q 2) := by
            have h1 : τ_star * (v_N 2 - q 2) = v_N 2 - z_cut := by
              dsimp [τ_star]; exact div_mul_cancel₀ _ hvq_ne
            linarith
          exact le_of_mul_le_mul_right hmul_le hvq_pos
        let s : ℝ := μ / τ_star
        have hs_nn : 0 ≤ s := div_nonneg (le_of_lt hμ_pos) (le_of_lt hτ_pos)
        have hs_le1 : s ≤ 1 := (div_le_one hτ_pos).mpr hμ_le_τ
        refine Set.mem_biUnion hb_mem ?_
        rw [segment_eq_image ℝ]
        refine ⟨s, ⟨hs_nn, hs_le1⟩, ?_⟩
        rw [hy_as_q]
        ext i
        change (1 - s) * v_N i + s * ((1 - τ_star) * v_N i + τ_star * q i) =
          (1 - μ) * v_N i + μ * q i
        have hsτ : s * τ_star = μ := div_mul_cancel₀ μ hτ_ne
        calc (1 - s) * v_N i + s * ((1 - τ_star) * v_N i + τ_star * q i)
            = (1 - s * τ_star) * v_N i + (s * τ_star) * q i := by ring
          _ = (1 - μ) * v_N i + μ * q i := by rw [hsτ]
    · 
      intro y hy
      simp only [coneSet3D, Set.mem_iUnion] at hy
      rcases hy with ⟨b, ⟨hbC, hb2⟩, hy_seg⟩
      change b 2 = z_cut at hb2
      simp only [surfCarrier, Set.mem_iUnion] at hbC
      rcases hbC with ⟨t, ht, hbt⟩
      have hvN_in_t : v_N ∈ surfTriVerts t := by
        by_contra hnv
        have hSub : surfTriVerts t ⊆ {x : R3 | x 2 ≤ z_prev} := by
          intro v hv
          rcases hMax v (hTriVertInFinset t ht v hv) with rfl | hle
          · exact absurd hv hnv
          · exact hle
        have hb_le : b 2 ≤ z_prev := convexHull_min hSub (hHalfLoConv z_prev) hbt
        linarith
      have hy_hull : y ∈ surfTriHull t :=
        (convex_convexHull ℝ (surfTriVerts t)).segment_subset
          (subset_convexHull ℝ _ hvN_in_t) hbt hy_seg
      refine ⟨Set.mem_biUnion ht hy_hull, ?_⟩
      rw [segment_eq_image ℝ] at hy_seg
      rcases hy_seg with ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩
      change z_cut ≤ (1 - τ) * v_N 2 + τ * b 2
      rw [hb2]
      nlinarith


theorem vertex_star_and_rotated_box_setup : ∀ (K : List (R3 × R3 × R3)),
      IsConformingTriList K →
      ∀ (R₀ : ℝ), 2 < R₀ →
      (∀ y ∈ surfCarrier K, |y 0| < R₀ / 2 ∧ |y 1| < R₀ / 2) →
      ∀ (z_prev z_next : ℝ) (v_k : R3) (C_lo C_hi : List (R3 × R3))
        (u_lo u_hi : ℕ) (e_L e_R : R3 × R3)
        (down_u up_w : List R3) (ext_rest : List (R3 × R3)),
        v_k ∈ surfVertFinset K →
        (∀ v ∈ surfVertFinset K, v 2 = v_k 2 → v = v_k) →
        z_prev < v_k 2 →
        v_k 2 < z_next →
        StradEdgeCycleAt K z_prev (v_k 2) C_lo →
        StradEdgeCycleAt K (v_k 2) z_next C_hi →
        u_lo < C_lo.length →
        u_hi < C_hi.length →
        e_L ≠ e_R →
        e_L.1 2 < v_k 2 → v_k 2 < e_L.2 2 →
        e_R.1 2 < v_k 2 → v_k 2 < e_R.2 2 →
        1 ≤ down_u.length → (∀ u ∈ down_u, u 2 < v_k 2) →
        1 ≤ up_w.length → (∀ w ∈ up_w, v_k 2 < w 2) →
        (∀ e ∈ ext_rest, e.1 2 < v_k 2 ∧ v_k 2 < e.2 2) →
        rotEdgeList C_lo u_lo = [e_L] ++ down_u.map (fun u => (u, v_k)) ++ [e_R] ++ ext_rest →
        rotEdgeList C_hi u_hi = [e_L] ++ up_w.map (fun w => (v_k, w)) ++ [e_R] ++ ext_rest →
        ∃ (d_k : ℝ × ℝ) (ρ_d ρ_n ε_k : ℝ),
          LocalVertexBoxSpec K R₀ z_prev z_next v_k C_lo C_hi u_lo u_hi
            e_L e_R down_u up_w ext_rest d_k ρ_d ρ_n ε_k :=
by
  classical
  intro K hConf R₀ hR₀ hBound z_prev z_next v_k C_lo C_hi u_lo u_hi e_L e_R down_u up_w ext_rest
    hv_k hUniqueZ hz_prev hz_next hClo hChi hu_lo hu_hi he_ne heL1 heL2 heR1 heR2
    hdown_len hdown_z hup_len hup_z hext_z hrot_lo hrot_hi

  
  have hvk_bnd : |v_k 0| < R₀ / 2 ∧ |v_k 1| < R₀ / 2 := by
    have hMemFinset : v_k ∈ surfVertFinset K ↔ v_k ∈ K.flatMap surfTriVertList := by
      dsimp only [surfVertFinset]
      exact @List.mem_toFinset R3 (Classical.decEq R3) (K.flatMap surfTriVertList) v_k
    rcases List.mem_flatMap.mp (hMemFinset.mp hv_k) with ⟨t, ht, hv_list⟩
    have hv_set : v_k ∈ surfTriVerts t := by
      simpa [surfTriVerts, surfTriVertList] using hv_list
    exact hBound v_k (Set.mem_biUnion ht (subset_convexHull ℝ (surfTriVerts t) hv_set))
  obtain ⟨hvk_x, hvk_y⟩ := hvk_bnd

  
  have hStage1 :
      StradEdgeCycleAt K z_prev (v_k 2) (rotEdgeList C_lo u_lo) ∧
      StradEdgeCycleAt K (v_k 2) z_next (rotEdgeList C_hi u_hi) ∧
      (∀ t ∈ K, ∀ v ∈ surfTriVerts t, v 2 ≤ z_prev ∨ v = v_k ∨ z_next ≤ v 2) ∧
      (∀ h0 : 0 < down_u.length, down_u[0]'h0 = e_L.1) ∧
      (∀ hL : down_u.length - 1 < down_u.length, down_u[down_u.length - 1]'hL = e_R.1) ∧
      (∀ h0 : 0 < up_w.length, up_w[0]'h0 = e_L.2) ∧
      (∀ hL : up_w.length - 1 < up_w.length, up_w[up_w.length - 1]'hL = e_R.2) ∧
      (∀ u ∈ down_u, u 2 ≤ z_prev) ∧
      (∀ w ∈ up_w, z_next ≤ w 2) ∧
      (∀ e ∈ ([e_R] ++ ext_rest ++ [e_L]), e.1 2 ≤ z_prev ∧ z_next ≤ e.2 2) ∧
      (∃ t_L ∈ K, surfTriVerts t_L = {v_k, e_L.1, e_L.2}) ∧
      (∃ t_R ∈ K, surfTriVerts t_R = {v_k, e_R.1, e_R.2}) ∧
      (∀ s : ℕ, ∀ hs : s + 1 < down_u.length,
        ∃ t ∈ K, surfTriVerts t = {v_k, down_u[s]'(Nat.lt_of_succ_lt hs), down_u[s + 1]'hs}) ∧
      (∀ s : ℕ, ∀ hs : s + 1 < up_w.length,
        ∃ t ∈ K, surfTriVerts t = {v_k, up_w[s]'(Nat.lt_of_succ_lt hs), up_w[s + 1]'hs}) ∧
      (∀ t ∈ K, v_k ∈ surfTriVerts t →
        surfTriVerts t = {v_k, e_L.1, e_L.2} ∨
        surfTriVerts t = {v_k, e_R.1, e_R.2} ∨
        (∃ s : ℕ, ∃ hs : s + 1 < down_u.length,
          surfTriVerts t = {v_k, down_u[s]'(Nat.lt_of_succ_lt hs), down_u[s + 1]'hs}) ∨
        (∃ s : ℕ, ∃ hs : s + 1 < up_w.length,
          surfTriVerts t = {v_k, up_w[s]'(Nat.lt_of_succ_lt hs), up_w[s + 1]'hs})) := by
    have hGetPairEq : ∀ (L : List (R3 × R3)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
        a = b → L[a]'ha = L[b]'hb := by
      intro L a b ha hb hab
      subst hab
      rfl
    have hListEqGet : ∀ (L₁ L₂ : List (R3 × R3)) (hEq : L₁ = L₂) (k : ℕ)
        (h₁ : k < L₁.length) (h₂ : k < L₂.length),
        L₁[k]'h₁ = L₂[k]'h₂ := by
      intro L₁ L₂ hEq k h₁ h₂
      subst hEq
      rfl
    have hRotCycle : ∀ (z_lo z_hi : ℝ) (C : List (R3 × R3)) (u : ℕ),
        StradEdgeCycleAt K z_lo z_hi C →
        u < C.length →
        StradEdgeCycleAt K z_lo z_hi (rotEdgeList C u) := by
      intro z_lo z_hi C u hC hu
      rcases hC with ⟨hz_lt, hLen3, hNodup, hVertZ, hEdgeMem, hAdj, hStradTri, hStradEdge, hPairUniq⟩
      let M : ℕ := C.length
      have hM_pos : 0 < M := by dsimp only [M]; omega
      let C' : List (R3 × R3) := rotEdgeList C u
      have hLen' : C'.length = M := by
        dsimp only [C', rotEdgeList, M]
        simp [Nat.le_of_lt hu]
      have hLen3' : 3 ≤ C'.length := by omega
      have hPerm : C'.Perm C := by
        dsimp only [C', rotEdgeList]
        exact List.perm_append_comm.trans (by rw [List.take_append_drop])
      have hNodup' : C'.Nodup := hPerm.nodup_iff.mpr hNodup
      have hMem' : ∀ e : R3 × R3, e ∈ C' ↔ e ∈ C := fun _ => hPerm.mem_iff
      have hGetRot : ∀ (k : ℕ) (hk : k < C'.length),
          C'[k]'hk = C[(k + u) % M]'(Nat.mod_lt _ hM_pos) := by
        intro k hk
        have hkM : k < M := by omega
        have hdrop_len : (C.drop u).length = M - u := by dsimp only [M]; simp
        by_cases hlt : k < M - u
        · have hk_drop : k < (C.drop u).length := by omega
          have h1 : C'[k]'hk = (C.drop u)[k]'hk_drop := List.getElem_append_left hk_drop
          have h2 : (C.drop u)[k]'hk_drop = C[u + k]'(by dsimp only [M] at hlt; omega) := by simp
          have hmod : (k + u) % M = u + k := by
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          rw [h1, h2]
          exact hGetPairEq C _ _ _ _ hmod.symm
        · have hge : (C.drop u).length ≤ k := by omega
          have hk_take : k - (C.drop u).length < (C.take u).length := by
            simp [Nat.le_of_lt hu]
            omega
          have h1 : C'[k]'hk = (C.take u)[k - (C.drop u).length]'hk_take :=
            List.getElem_append_right hge
          have h2 : (C.take u)[k - (C.drop u).length]'hk_take =
              C[k - (C.drop u).length]'(by omega) := by simp
          have hmod : (k + u) % M = k - (C.drop u).length := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          rw [h1, h2]
          exact hGetPairEq C _ _ _ _ hmod.symm
      let fwd : Fin C'.length → Fin M := fun k => ⟨(k.val + u) % M, Nat.mod_lt _ hM_pos⟩
      let inv : Fin M → Fin C'.length := fun j =>
        ⟨(j.val + (M - u)) % M, by rw [hLen']; exact Nat.mod_lt _ hM_pos⟩
      let succ' : Fin C'.length → Fin C'.length := fun k =>
        ⟨(k.val + 1) % C'.length, Nat.mod_lt _ (by omega)⟩
      let succ : Fin M → Fin M := fun j => ⟨(j.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      have hInvFwd : ∀ k : Fin C'.length, inv (fwd k) = k := by
        intro k
        apply Fin.ext
        dsimp only [fwd, inv]
        have hkM : k.val < M := by omega
        calc ((k.val + u) % M + (M - u)) % M
            = (k.val + u + (M - u)) % M := Nat.mod_add_mod _ _ _
          _ = (k.val + M) % M := by congr 1; omega
          _ = k.val % M := Nat.add_mod_right _ _
          _ = k.val := Nat.mod_eq_of_lt hkM
      have hFwdInv : ∀ j : Fin M, fwd (inv j) = j := by
        intro j
        apply Fin.ext
        dsimp only [fwd, inv]
        calc ((j.val + (M - u)) % M + u) % M
            = (j.val + (M - u) + u) % M := Nat.mod_add_mod _ _ _
          _ = (j.val + M) % M := by congr 1; omega
          _ = j.val % M := Nat.add_mod_right _ _
          _ = j.val := Nat.mod_eq_of_lt j.isLt
      have hFwdInj : Function.Injective fwd := Function.LeftInverse.injective hInvFwd
      have hFwdSucc : ∀ k : Fin C'.length, fwd (succ' k) = succ (fwd k) := by
        intro k
        apply Fin.ext
        dsimp only [fwd, succ', succ]
        have hmod_len : (k.val + 1) % C'.length = (k.val + 1) % M := by
          congr 1
        rw [hmod_len]
        calc ((k.val + 1) % M + u) % M
            = (k.val + 1 + u) % M := Nat.mod_add_mod _ _ _
          _ = (k.val + u + 1) % M := by congr 1; omega
          _ = ((k.val + u) % M + 1) % M := (Nat.mod_add_mod _ _ _).symm
      have hGetFwd : ∀ k : Fin C'.length, C'[k.val]'k.isLt = C[(fwd k).val]'(fwd k).isLt :=
        fun k => hGetRot k.val k.isLt
      have hGetSucc : ∀ k : Fin C'.length,
          C'[(k.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            C[((fwd k).val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (fwd k).isLt)) := by
        intro k
        have h1 : C'[(k.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            C[(fwd (succ' k)).val]'(fwd (succ' k)).isLt := hGetFwd (succ' k)
        rw [h1]
        exact hGetPairEq C _ _ _ _ (congrArg Fin.val (hFwdSucc k))
      refine ⟨hz_lt, hLen3', hNodup', hVertZ, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        exact hEdgeMem e ((hMem' e).mp he)
      · intro i
        dsimp only
        rw [hGetFwd i, hGetSucc i]
        exact hAdj (fwd i)
      · intro t ht hstrad
        obtain ⟨j, hj⟩ := hStradTri t ht hstrad
        refine ⟨inv j, ?_⟩
        dsimp only
        rw [hGetFwd (inv j), hGetSucc (inv j)]
        have hfj : (fwd (inv j)).val = j.val := congrArg Fin.val (hFwdInv j)
        have he0 : C[(fwd (inv j)).val]'(fwd (inv j)).isLt = C[j.val]'j.isLt :=
          hGetPairEq C _ _ _ _ hfj
        have he1 : C[((fwd (inv j)).val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (fwd (inv j)).isLt)) =
            C[(j.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) :=
          hGetPairEq C _ _ _ _ (by rw [hfj])
        rw [he0, he1]
        exact hj
      · intro t ht u₀ hu₀ w₀ hw₀ huz hwz
        exact (hMem' (u₀, w₀)).mpr (hStradEdge t ht u₀ hu₀ w₀ hw₀ huz hwz)
      · intro i j
        dsimp only
        rw [hGetFwd i, hGetSucc i, hGetFwd j, hGetSucc j]
        intro u₀ hu₀ w₀ hw₀ huz hwz
        rcases hPairUniq (fwd i) (fwd j) u₀ hu₀ w₀ hw₀ huz hwz with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hFwdInj heq)
        · right; left
          refine ⟨?_, h2⟩
          have hs : fwd (succ' i) = fwd j := by
            rw [hFwdSucc i]
            exact Fin.ext h1
          exact congrArg Fin.val (hFwdInj hs)
        · right; right
          refine ⟨?_, h2⟩
          have hs : fwd (succ' j) = fwd i := by
            rw [hFwdSucc j]
            exact Fin.ext h1
          exact congrArg Fin.val (hFwdInj hs)

    let C_lo' : List (R3 × R3) := rotEdgeList C_lo u_lo
    let C_hi' : List (R3 × R3) := rotEdgeList C_hi u_hi
    have hClo' : StradEdgeCycleAt K z_prev (v_k 2) C_lo' :=
      hRotCycle z_prev (v_k 2) C_lo u_lo hClo hu_lo
    have hChi' : StradEdgeCycleAt K (v_k 2) z_next C_hi' :=
      hRotCycle (v_k 2) z_next C_hi u_hi hChi hu_hi

    have hMemFinset : ∀ v : R3, v ∈ surfVertFinset K ↔ v ∈ K.flatMap surfTriVertList := by
      intro v
      dsimp only [surfVertFinset]
      exact @List.mem_toFinset R3 (Classical.decEq R3) (K.flatMap surfTriVertList) v

    have hTrichot : ∀ t ∈ K, ∀ v ∈ surfTriVerts t, v 2 ≤ z_prev ∨ v = v_k ∨ z_next ≤ v 2 := by
      intro t ht v hv
      rcases hClo'.2.2.2.1 t ht v hv with hlo | hge
      · exact Or.inl hlo
      · rcases hChi'.2.2.2.1 t ht v hv with hle | hhi
        · right; left
          have hv_list : v ∈ surfTriVertList t := by
            simpa [surfTriVerts, surfTriVertList] using hv
          have hv_fin : v ∈ surfVertFinset K :=
            (hMemFinset v).mpr (List.mem_flatMap.mpr ⟨t, ht, hv_list⟩)
          exact hUniqueZ v hv_fin (le_antisymm hle hge)
        · exact Or.inr (Or.inr hhi)

    have hDownZLe : ∀ u ∈ down_u, u 2 ≤ z_prev := by
      intro u hu
      have hmem : (u, v_k) ∈ C_lo' := by
        dsimp only [C_lo']
        rw [hrot_lo]
        simp [hu]
      exact (hClo'.2.2.2.2.1 (u, v_k) hmem).2.2.1

    have hUpZGe : ∀ w ∈ up_w, z_next ≤ w 2 := by
      intro w hw
      have hmem : (v_k, w) ∈ C_hi' := by
        dsimp only [C_hi']
        rw [hrot_hi]
        simp [hw]
      exact (hChi'.2.2.2.2.1 (v_k, w) hmem).2.2.2

    have hExtBounds : ∀ e ∈ ([e_R] ++ ext_rest ++ [e_L]), e.1 2 ≤ z_prev ∧ z_next ≤ e.2 2 := by
      intro e he
      have he_cases : e = e_R ∨ e ∈ ext_rest ∨ e = e_L := by simpa using he
      have hmem_lo : e ∈ C_lo' := by
        dsimp only [C_lo']
        rw [hrot_lo]
        rcases he_cases with rfl | hrest | rfl
        · simp
        · simp [hrest]
        · simp
      have hmem_hi : e ∈ C_hi' := by
        dsimp only [C_hi']
        rw [hrot_hi]
        rcases he_cases with rfl | hrest | rfl
        · simp
        · simp [hrest]
        · simp
      exact ⟨(hClo'.2.2.2.2.1 e hmem_lo).2.2.1, (hChi'.2.2.2.2.1 e hmem_hi).2.2.2⟩

    let L_down : List (R3 × R3) := down_u.map (fun u => (u, v_k))
    let R_lo : List (R3 × R3) := e_L :: (L_down ++ (e_R :: ext_rest))
    have hEqLo : C_lo' = R_lo := by
      dsimp only [C_lo', R_lo, L_down]
      rw [hrot_lo]
      simp
    have hLenLo : C_lo'.length = down_u.length + 2 + ext_rest.length := by
      rw [hEqLo]
      simp [R_lo, L_down]
      omega
    have hGetLo0 : ∀ h : 0 < C_lo'.length, C_lo'[0]'h = e_L := by
      intro h
      rw [hListEqGet C_lo' R_lo hEqLo 0 h (by simp [R_lo])]
      rfl
    have hGetLoMid : ∀ (s : ℕ) (hs : s < down_u.length) (hk : s + 1 < C_lo'.length),
        C_lo'[s + 1]'hk = (down_u[s]'hs, v_k) := by
      intro s hs hk
      rw [hListEqGet C_lo' R_lo hEqLo (s + 1) hk (by simp [R_lo, L_down]; omega)]
      change (L_down ++ (e_R :: ext_rest))[s]'(by simp [L_down]; omega) = (down_u[s]'hs, v_k)
      have hs_ld : s < L_down.length := by simp [L_down, hs]
      rw [List.getElem_append_left hs_ld]
      simp [L_down]
    have hGetLoR : ∀ hk : down_u.length + 1 < C_lo'.length,
        C_lo'[down_u.length + 1]'hk = e_R := by
      intro hk
      rw [hListEqGet C_lo' R_lo hEqLo (down_u.length + 1) hk (by simp [R_lo, L_down])]
      change (L_down ++ (e_R :: ext_rest))[down_u.length]'(by simp [L_down]) = e_R
      have hge : L_down.length ≤ down_u.length := by simp [L_down]
      rw [List.getElem_append_right hge]
      simp [L_down]
    have hGetLoExt : ∀ (k : ℕ) (hk : k < C_lo'.length),
        (k = 0 ∨ down_u.length + 1 ≤ k) → C_lo'[k]'hk ∈ ([e_R] ++ ext_rest ++ [e_L]) := by
      intro k hk hcond
      rcases hcond with rfl | hge
      · rw [hGetLo0 hk]
        simp
      · have hk_r : k < R_lo.length := hEqLo ▸ hk
        have hlen_r : R_lo.length = (L_down ++ (e_R :: ext_rest)).length + 1 := rfl
        have hk_tail : k - 1 < (L_down ++ (e_R :: ext_rest)).length := by omega
        rw [hListEqGet C_lo' R_lo hEqLo k hk hk_r]
        have hk_eq : k = (k - 1) + 1 := by omega
        have h1 : R_lo[k]'hk_r = (L_down ++ (e_R :: ext_rest))[k - 1]'hk_tail := by
          have hidx : R_lo[(k - 1) + 1]'(by omega) =
              (L_down ++ (e_R :: ext_rest))[k - 1]'hk_tail := rfl
          exact (hGetPairEq R_lo k ((k - 1) + 1) hk_r (by omega) hk_eq).trans hidx
        rw [h1]
        have hge_ld : L_down.length ≤ k - 1 := by simp [L_down]; omega
        rw [List.getElem_append_right hge_ld]
        have hmem : (e_R :: ext_rest)[k - 1 - L_down.length]'(by
            simp only [List.length_append] at hk_tail; omega) ∈ e_R :: ext_rest :=
          List.getElem_mem _
        rcases List.mem_cons.mp hmem with heq | hrest
        · simp [heq]
        · simp [hrest]

    let L_up : List (R3 × R3) := up_w.map (fun w => (v_k, w))
    let R_hi : List (R3 × R3) := e_L :: (L_up ++ (e_R :: ext_rest))
    have hEqHi : C_hi' = R_hi := by
      dsimp only [C_hi', R_hi, L_up]
      rw [hrot_hi]
      simp
    have hLenHi : C_hi'.length = up_w.length + 2 + ext_rest.length := by
      rw [hEqHi]
      simp [R_hi, L_up]
      omega
    have hGetHi0 : ∀ h : 0 < C_hi'.length, C_hi'[0]'h = e_L := by
      intro h
      rw [hListEqGet C_hi' R_hi hEqHi 0 h (by simp [R_hi])]
      rfl
    have hGetHiMid : ∀ (s : ℕ) (hs : s < up_w.length) (hk : s + 1 < C_hi'.length),
        C_hi'[s + 1]'hk = (v_k, up_w[s]'hs) := by
      intro s hs hk
      rw [hListEqGet C_hi' R_hi hEqHi (s + 1) hk (by simp [R_hi, L_up]; omega)]
      change (L_up ++ (e_R :: ext_rest))[s]'(by simp [L_up]; omega) = (v_k, up_w[s]'hs)
      have hs_lu : s < L_up.length := by simp [L_up, hs]
      rw [List.getElem_append_left hs_lu]
      simp [L_up]
    have hGetHiR : ∀ hk : up_w.length + 1 < C_hi'.length,
        C_hi'[up_w.length + 1]'hk = e_R := by
      intro hk
      rw [hListEqGet C_hi' R_hi hEqHi (up_w.length + 1) hk (by simp [R_hi, L_up])]
      change (L_up ++ (e_R :: ext_rest))[up_w.length]'(by simp [L_up]) = e_R
      have hge : L_up.length ≤ up_w.length := by simp [L_up]
      rw [List.getElem_append_right hge]
      simp [L_up]
    have hGetHiExt : ∀ (k : ℕ) (hk : k < C_hi'.length),
        (k = 0 ∨ up_w.length + 1 ≤ k) → C_hi'[k]'hk ∈ ([e_R] ++ ext_rest ++ [e_L]) := by
      intro k hk hcond
      rcases hcond with rfl | hge
      · rw [hGetHi0 hk]
        simp
      · have hk_r : k < R_hi.length := hEqHi ▸ hk
        have hlen_r : R_hi.length = (L_up ++ (e_R :: ext_rest)).length + 1 := rfl
        have hk_tail : k - 1 < (L_up ++ (e_R :: ext_rest)).length := by omega
        rw [hListEqGet C_hi' R_hi hEqHi k hk hk_r]
        have hk_eq : k = (k - 1) + 1 := by omega
        have h1 : R_hi[k]'hk_r = (L_up ++ (e_R :: ext_rest))[k - 1]'hk_tail := by
          have hidx : R_hi[(k - 1) + 1]'(by omega) =
              (L_up ++ (e_R :: ext_rest))[k - 1]'hk_tail := rfl
          exact (hGetPairEq R_hi k ((k - 1) + 1) hk_r (by omega) hk_eq).trans hidx
        rw [h1]
        have hge_lu : L_up.length ≤ k - 1 := by simp [L_up]; omega
        rw [List.getElem_append_right hge_lu]
        have hmem : (e_R :: ext_rest)[k - 1 - L_up.length]'(by
            simp only [List.length_append] at hk_tail; omega) ∈ e_R :: ext_rest :=
          List.getElem_mem _
        rcases List.mem_cons.mp hmem with heq | hrest
        · simp [heq]
        · simp [hrest]

    have hDown0Pos : 0 < down_u.length := by omega
    have hDownLastLt : down_u.length - 1 < down_u.length := by omega
    have hUp0Pos : 0 < up_w.length := by omega
    have hUpLastLt : up_w.length - 1 < up_w.length := by omega

    have hAdjLo0 : down_u[0]'hDown0Pos = e_L.1 ∧
        ∃ t_L ∈ K, surfTriVerts t_L = {v_k, e_L.1, e_L.2} := by
      have hi0 : 0 < C_lo'.length := by omega
      have hi1 : 1 < C_lo'.length := by omega
      obtain ⟨hshare, t_L, ht_L, hverts⟩ := hClo'.2.2.2.2.2.1 ⟨0, hi0⟩
      dsimp only at hshare hverts
      have hmod : (0 + 1) % C_lo'.length = 1 := Nat.mod_eq_of_lt hi1
      have he0 : C_lo'[0]'hi0 = e_L := hGetLo0 hi0
      have he1 : C_lo'[(0 + 1) % C_lo'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi0)) =
          (down_u[0]'hDown0Pos, v_k) :=
        (hGetPairEq C_lo' _ 1 _ hi1 hmod).trans (hGetLoMid 0 hDown0Pos hi1)
      rw [he0, he1] at hshare hverts
      have hne : e_L.2 ≠ v_k := fun h => by rw [h] at heL2; linarith
      have hd0 : down_u[0]'hDown0Pos = e_L.1 := (hshare.resolve_right hne).symm
      refine ⟨hd0, t_L, ht_L, ?_⟩
      rw [hverts, hd0]
      ext x
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

    have hAdjLoR : down_u[down_u.length - 1]'hDownLastLt = e_R.1 ∧
        ∃ t_R ∈ K, surfTriVerts t_R = {v_k, e_R.1, e_R.2} := by
      have hi : down_u.length < C_lo'.length := by omega
      have hi1 : down_u.length + 1 < C_lo'.length := by omega
      obtain ⟨hshare, t_R, ht_R, hverts⟩ := hClo'.2.2.2.2.2.1 ⟨down_u.length, hi⟩
      dsimp only at hshare hverts
      have hmod : (down_u.length + 1) % C_lo'.length = down_u.length + 1 := Nat.mod_eq_of_lt hi1
      have hidx : down_u.length = (down_u.length - 1) + 1 := by omega
      have he0 : C_lo'[down_u.length]'hi = (down_u[down_u.length - 1]'hDownLastLt, v_k) :=
        (hGetPairEq C_lo' _ ((down_u.length - 1) + 1) hi (by omega) hidx).trans
          (hGetLoMid (down_u.length - 1) hDownLastLt (by omega))
      have he1 : C_lo'[(down_u.length + 1) % C_lo'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = e_R :=
        (hGetPairEq C_lo' _ (down_u.length + 1) _ hi1 hmod).trans (hGetLoR hi1)
      rw [he0, he1] at hshare hverts
      have hne : v_k ≠ e_R.2 := fun h => by rw [h] at heR2; linarith
      have hdL : down_u[down_u.length - 1]'hDownLastLt = e_R.1 := hshare.resolve_right hne
      refine ⟨hdL, t_R, ht_R, ?_⟩
      rw [hverts, hdL]
      ext x
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

    have hDownFan : ∀ s : ℕ, ∀ hs : s + 1 < down_u.length,
        ∃ t ∈ K, surfTriVerts t = {v_k, down_u[s]'(Nat.lt_of_succ_lt hs), down_u[s + 1]'hs} := by
      intro s hs
      have hi : s + 1 < C_lo'.length := by omega
      have hi1 : s + 2 < C_lo'.length := by omega
      obtain ⟨_, t, ht, hverts⟩ := hClo'.2.2.2.2.2.1 ⟨s + 1, hi⟩
      dsimp only at hverts
      have hmod : (s + 1 + 1) % C_lo'.length = (s + 1) + 1 := Nat.mod_eq_of_lt hi1
      have he0 : C_lo'[s + 1]'hi = (down_u[s]'(Nat.lt_of_succ_lt hs), v_k) :=
        hGetLoMid s (Nat.lt_of_succ_lt hs) hi
      have he1 : C_lo'[(s + 1 + 1) % C_lo'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) =
          (down_u[s + 1]'hs, v_k) :=
        (hGetPairEq C_lo' _ ((s + 1) + 1) _ hi1 hmod).trans (hGetLoMid (s + 1) hs hi1)
      rw [he0, he1] at hverts
      refine ⟨t, ht, ?_⟩
      rw [hverts]
      ext x
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

    have hUp0Eq : up_w[0]'hUp0Pos = e_L.2 := by
      have hi0 : 0 < C_hi'.length := by omega
      have hi1 : 1 < C_hi'.length := by omega
      obtain ⟨hshare, _⟩ := hChi'.2.2.2.2.2.1 ⟨0, hi0⟩
      dsimp only at hshare
      have hmod : (0 + 1) % C_hi'.length = 1 := Nat.mod_eq_of_lt hi1
      have he0 : C_hi'[0]'hi0 = e_L := hGetHi0 hi0
      have he1 : C_hi'[(0 + 1) % C_hi'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi0)) =
          (v_k, up_w[0]'hUp0Pos) :=
        (hGetPairEq C_hi' _ 1 _ hi1 hmod).trans (hGetHiMid 0 hUp0Pos hi1)
      rw [he0, he1] at hshare
      have hne : e_L.1 ≠ v_k := fun h => by rw [h] at heL1; linarith
      exact (hshare.resolve_left hne).symm

    have hUpLastEq : up_w[up_w.length - 1]'hUpLastLt = e_R.2 := by
      have hi : up_w.length < C_hi'.length := by omega
      have hi1 : up_w.length + 1 < C_hi'.length := by omega
      obtain ⟨hshare, _⟩ := hChi'.2.2.2.2.2.1 ⟨up_w.length, hi⟩
      dsimp only at hshare
      have hmod : (up_w.length + 1) % C_hi'.length = up_w.length + 1 := Nat.mod_eq_of_lt hi1
      have hidx : up_w.length = (up_w.length - 1) + 1 := by omega
      have he0 : C_hi'[up_w.length]'hi = (v_k, up_w[up_w.length - 1]'hUpLastLt) :=
        (hGetPairEq C_hi' _ ((up_w.length - 1) + 1) hi (by omega) hidx).trans
          (hGetHiMid (up_w.length - 1) hUpLastLt (by omega))
      have he1 : C_hi'[(up_w.length + 1) % C_hi'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = e_R :=
        (hGetPairEq C_hi' _ (up_w.length + 1) _ hi1 hmod).trans (hGetHiR hi1)
      rw [he0, he1] at hshare
      have hne : v_k ≠ e_R.1 := fun h => by rw [← h] at heR1; linarith
      exact hshare.resolve_left hne

    have hUpFan : ∀ s : ℕ, ∀ hs : s + 1 < up_w.length,
        ∃ t ∈ K, surfTriVerts t = {v_k, up_w[s]'(Nat.lt_of_succ_lt hs), up_w[s + 1]'hs} := by
      intro s hs
      have hi : s + 1 < C_hi'.length := by omega
      have hi1 : s + 2 < C_hi'.length := by omega
      obtain ⟨_, t, ht, hverts⟩ := hChi'.2.2.2.2.2.1 ⟨s + 1, hi⟩
      dsimp only at hverts
      have hmod : (s + 1 + 1) % C_hi'.length = (s + 1) + 1 := Nat.mod_eq_of_lt hi1
      have he0 : C_hi'[s + 1]'hi = (v_k, up_w[s]'(Nat.lt_of_succ_lt hs)) :=
        hGetHiMid s (Nat.lt_of_succ_lt hs) hi
      have he1 : C_hi'[(s + 1 + 1) % C_hi'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) =
          (v_k, up_w[s + 1]'hs) :=
        (hGetPairEq C_hi' _ ((s + 1) + 1) _ hi1 hmod).trans (hGetHiMid (s + 1) hs hi1)
      rw [he0, he1] at hverts
      refine ⟨t, ht, ?_⟩
      rw [hverts]
      ext x
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

    have hStarClass : ∀ t ∈ K, v_k ∈ surfTriVerts t →
        surfTriVerts t = {v_k, e_L.1, e_L.2} ∨
        surfTriVerts t = {v_k, e_R.1, e_R.2} ∨
        (∃ s : ℕ, ∃ hs : s + 1 < down_u.length,
          surfTriVerts t = {v_k, down_u[s]'(Nat.lt_of_succ_lt hs), down_u[s + 1]'hs}) ∨
        (∃ s : ℕ, ∃ hs : s + 1 < up_w.length,
          surfTriVerts t = {v_k, up_w[s]'(Nat.lt_of_succ_lt hs), up_w[s + 1]'hs}) := by
      intro t ht hv_t
      by_cases hHasLo : ∃ u₀ ∈ surfTriVerts t, u₀ 2 ≤ z_prev
      · obtain ⟨i, hverts⟩ := hClo'.2.2.2.2.2.2.1 t ht ⟨hHasLo, v_k, hv_t, le_rfl⟩
        dsimp only at hverts
        by_cases hi0 : i.val = 0
        · left
          have hi1 : 1 < C_lo'.length := by omega
          have hmod : (i.val + 1) % C_lo'.length = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt hi1
          have he0 : C_lo'[i.val]'i.isLt = e_L :=
            (hGetPairEq C_lo' i.val 0 i.isLt (by omega) hi0).trans (hGetLo0 (by omega))
          have he1 : C_lo'[(i.val + 1) % C_lo'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              (down_u[0]'hDown0Pos, v_k) :=
            (hGetPairEq C_lo' _ 1 _ hi1 hmod).trans (hGetLoMid 0 hDown0Pos hi1)
          rw [hverts, he0, he1, hAdjLo0.1]
          ext x
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        · by_cases hi_mid : i.val < down_u.length
          · right; right; left
            let s : ℕ := i.val - 1
            have hs_lt : s + 1 < down_u.length := by dsimp only [s]; omega
            have hi_eq : i.val = s + 1 := by dsimp only [s]; omega
            have hi2 : s + 2 < C_lo'.length := by omega
            have hmod : (i.val + 1) % C_lo'.length = (s + 1) + 1 := by
              rw [hi_eq]; exact Nat.mod_eq_of_lt hi2
            have he0 : C_lo'[i.val]'i.isLt = (down_u[s]'(Nat.lt_of_succ_lt hs_lt), v_k) :=
              (hGetPairEq C_lo' i.val (s + 1) i.isLt (by omega) hi_eq).trans
                (hGetLoMid s (Nat.lt_of_succ_lt hs_lt) (by omega))
            have he1 : C_lo'[(i.val + 1) % C_lo'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                (down_u[s + 1]'hs_lt, v_k) :=
              (hGetPairEq C_lo' _ ((s + 1) + 1) _ hi2 hmod).trans (hGetLoMid (s + 1) hs_lt hi2)
            refine ⟨s, hs_lt, ?_⟩
            rw [hverts, he0, he1]
            ext x
            simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto
          · by_cases hi_R : i.val = down_u.length
            · right; left
              have hi1 : down_u.length + 1 < C_lo'.length := by omega
              have hmod : (i.val + 1) % C_lo'.length = down_u.length + 1 := by
                rw [hi_R]; exact Nat.mod_eq_of_lt hi1
              have hidx : i.val = (down_u.length - 1) + 1 := by omega
              have he0 : C_lo'[i.val]'i.isLt = (down_u[down_u.length - 1]'hDownLastLt, v_k) :=
                (hGetPairEq C_lo' i.val ((down_u.length - 1) + 1) i.isLt (by omega) hidx).trans
                  (hGetLoMid (down_u.length - 1) hDownLastLt (by omega))
              have he1 : C_lo'[(i.val + 1) % C_lo'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = e_R :=
                (hGetPairEq C_lo' _ (down_u.length + 1) _ hi1 hmod).trans (hGetLoR hi1)
              rw [hverts, he0, he1, hAdjLoR.1]
              ext x
              simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
              tauto
            · exfalso
              have hi_ge : down_u.length + 1 ≤ i.val := by omega
              have hnext_cond : (i.val + 1) % C_lo'.length = 0 ∨
                  down_u.length + 1 ≤ (i.val + 1) % C_lo'.length := by
                by_cases hwrap : i.val + 1 = C_lo'.length
                · left; rw [hwrap, Nat.mod_self]
                · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
              have he0_ext := hExtBounds _ (hGetLoExt i.val i.isLt (Or.inr hi_ge))
              have he1_ext := hExtBounds _
                (hGetLoExt ((i.val + 1) % C_lo'.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hnext_cond)
              have hvk_in : v_k ∈ ({(C_lo'[i.val]'i.isLt).1, (C_lo'[i.val]'i.isLt).2} : Set R3) ∪
                  {(C_lo'[(i.val + 1) % C_lo'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).1,
                   (C_lo'[(i.val + 1) % C_lo'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2} := by
                rwa [← hverts]
              simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hvk_in
              rcases hvk_in with (heq | heq) | (heq | heq)
              · rw [← heq] at he0_ext; linarith
              · rw [← heq] at he0_ext; linarith
              · rw [← heq] at he1_ext; linarith
              · rw [← heq] at he1_ext; linarith
      · have hHasHi : ∃ w₀ ∈ surfTriVerts t, z_next ≤ w₀ 2 := by
          by_contra hNoHi
          apply hConf.2.1 t ht
          refine Collinear.subset ?_ (collinear_pair ℝ v_k v_k)
          intro w hw
          rcases hTrichot t ht w hw with hlo | rfl | hhi
          · exact absurd ⟨w, hw, hlo⟩ hHasLo
          · simp
          · exact absurd ⟨w, hw, hhi⟩ hNoHi
        obtain ⟨i, hverts⟩ := hChi'.2.2.2.2.2.2.1 t ht ⟨⟨v_k, hv_t, le_rfl⟩, hHasHi⟩
        dsimp only at hverts
        by_cases hi0 : i.val = 0
        · left
          have hi1 : 1 < C_hi'.length := by omega
          have hmod : (i.val + 1) % C_hi'.length = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt hi1
          have he0 : C_hi'[i.val]'i.isLt = e_L :=
            (hGetPairEq C_hi' i.val 0 i.isLt (by omega) hi0).trans (hGetHi0 (by omega))
          have he1 : C_hi'[(i.val + 1) % C_hi'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              (v_k, up_w[0]'hUp0Pos) :=
            (hGetPairEq C_hi' _ 1 _ hi1 hmod).trans (hGetHiMid 0 hUp0Pos hi1)
          rw [hverts, he0, he1, hUp0Eq]
          ext x
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        · by_cases hi_mid : i.val < up_w.length
          · right; right; right
            let s : ℕ := i.val - 1
            have hs_lt : s + 1 < up_w.length := by dsimp only [s]; omega
            have hi_eq : i.val = s + 1 := by dsimp only [s]; omega
            have hi2 : s + 2 < C_hi'.length := by omega
            have hmod : (i.val + 1) % C_hi'.length = (s + 1) + 1 := by
              rw [hi_eq]; exact Nat.mod_eq_of_lt hi2
            have he0 : C_hi'[i.val]'i.isLt = (v_k, up_w[s]'(Nat.lt_of_succ_lt hs_lt)) :=
              (hGetPairEq C_hi' i.val (s + 1) i.isLt (by omega) hi_eq).trans
                (hGetHiMid s (Nat.lt_of_succ_lt hs_lt) (by omega))
            have he1 : C_hi'[(i.val + 1) % C_hi'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                (v_k, up_w[s + 1]'hs_lt) :=
              (hGetPairEq C_hi' _ ((s + 1) + 1) _ hi2 hmod).trans (hGetHiMid (s + 1) hs_lt hi2)
            refine ⟨s, hs_lt, ?_⟩
            rw [hverts, he0, he1]
            ext x
            simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto
          · by_cases hi_R : i.val = up_w.length
            · right; left
              have hi1 : up_w.length + 1 < C_hi'.length := by omega
              have hmod : (i.val + 1) % C_hi'.length = up_w.length + 1 := by
                rw [hi_R]; exact Nat.mod_eq_of_lt hi1
              have hidx : i.val = (up_w.length - 1) + 1 := by omega
              have he0 : C_hi'[i.val]'i.isLt = (v_k, up_w[up_w.length - 1]'hUpLastLt) :=
                (hGetPairEq C_hi' i.val ((up_w.length - 1) + 1) i.isLt (by omega) hidx).trans
                  (hGetHiMid (up_w.length - 1) hUpLastLt (by omega))
              have he1 : C_hi'[(i.val + 1) % C_hi'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = e_R :=
                (hGetPairEq C_hi' _ (up_w.length + 1) _ hi1 hmod).trans (hGetHiR hi1)
              rw [hverts, he0, he1, hUpLastEq]
              ext x
              simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
              tauto
            · exfalso
              have hi_ge : up_w.length + 1 ≤ i.val := by omega
              have hnext_cond : (i.val + 1) % C_hi'.length = 0 ∨
                  up_w.length + 1 ≤ (i.val + 1) % C_hi'.length := by
                by_cases hwrap : i.val + 1 = C_hi'.length
                · left; rw [hwrap, Nat.mod_self]
                · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
              have he0_ext := hExtBounds _ (hGetHiExt i.val i.isLt (Or.inr hi_ge))
              have he1_ext := hExtBounds _
                (hGetHiExt ((i.val + 1) % C_hi'.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hnext_cond)
              have hvk_in : v_k ∈ ({(C_hi'[i.val]'i.isLt).1, (C_hi'[i.val]'i.isLt).2} : Set R3) ∪
                  {(C_hi'[(i.val + 1) % C_hi'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).1,
                   (C_hi'[(i.val + 1) % C_hi'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).2} := by
                rwa [← hverts]
              simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hvk_in
              rcases hvk_in with (heq | heq) | (heq | heq)
              · rw [← heq] at he0_ext; linarith
              · rw [← heq] at he0_ext; linarith
              · rw [← heq] at he1_ext; linarith
              · rw [← heq] at he1_ext; linarith

    exact ⟨hClo', hChi', hTrichot, fun _ => hAdjLo0.1, fun _ => hAdjLoR.1,
      fun _ => hUp0Eq, fun _ => hUpLastEq, hDownZLe, hUpZGe, hExtBounds,
      hAdjLo0.2, hAdjLoR.2, hDownFan, hUpFan, hStarClass⟩

  rcases hStage1 with ⟨hClo', hChi', hTrichot, hDown0Eq, hDownLastEq, hUp0Eq, hUpLastEq,
    hDownZLe, hUpZGe, hExtBounds, ht_L_ex, ht_R_ex, hDownFan, hUpFan, hStarClass⟩

  
  have hTriHull3 : ∀ (a b c : R3) (w₀ w₁ w₂ : ℝ),
      0 ≤ w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • a + w₁ • b + w₂ • c ∈ convexHull ℝ ({a, b, c} : Set R3) := by
    intro a b c w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
    have ha_in : a ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hb_in : b ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hc_in : c ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
    let s₁₂ : ℝ := w₁ + w₂
    have hs₁₂_pos : 0 < s₁₂ := by dsimp only [s₁₂]; linarith
    have hs₁₂_ne : s₁₂ ≠ 0 := ne_of_gt hs₁₂_pos
    let q : R3 := (w₁ / s₁₂) • b + (w₂ / s₁₂) • c
    have hq_in : q ∈ convexHull ℝ ({a, b, c} : Set R3) := by
      refine (convex_convexHull ℝ _) hb_in hc_in (div_nonneg (le_of_lt hw₁) (le_of_lt hs₁₂_pos))
        (div_nonneg (le_of_lt hw₂) (le_of_lt hs₁₂_pos)) ?_
      dsimp only [s₁₂]
      field_simp [hs₁₂_ne]
    have hcomb : w₀ • a + s₁₂ • q = w₀ • a + w₁ • b + w₂ • c := by
      dsimp only [q]
      ext i
      change w₀ * a i + s₁₂ * ((w₁ / s₁₂) * b i + (w₂ / s₁₂) * c i) =
        w₀ * a i + w₁ * b i + w₂ * c i
      field_simp [hs₁₂_ne]
      ring
    rw [← hcomb]
    exact (convex_convexHull ℝ _) ha_in hq_in hw₀ (le_of_lt hs₁₂_pos) (by dsimp only [s₁₂]; linarith)

  have hSlicePtZ : ∀ (z : ℝ) (e : R3 × R3), e.1 2 < e.2 2 → (sliceEdgePt3D z e) 2 = z := by
    intro z e hlt
    have hne : e.2 2 - e.1 2 ≠ 0 := by linarith
    change e.1 2 + ((z - e.1 2) / (e.2 2 - e.1 2)) * (e.2 2 - e.1 2) = z
    rw [div_mul_cancel₀ _ hne]
    ring

  have hSliceCombo : ∀ (z : ℝ) (e : R3 × R3),
      sliceEdgePt3D z e = (1 - (z - e.1 2) / (e.2 2 - e.1 2)) • e.1 +
        ((z - e.1 2) / (e.2 2 - e.1 2)) • e.2 := by
    intro z e
    ext i
    change e.1 i + ((z - e.1 2) / (e.2 2 - e.1 2)) * (e.2 i - e.1 i) =
      (1 - (z - e.1 2) / (e.2 2 - e.1 2)) * e.1 i + ((z - e.1 2) / (e.2 2 - e.1 2)) * e.2 i
    ring

  
  have hStage2 : ∃ (d_k : ℝ × ℝ) (δ_noninc : ℝ),
      d_k.1 ^ 2 + d_k.2 ^ 2 = 1 ∧
      0 < dot2D (sliceEdgePt2D (v_k 2) e_R - (v_k 0, v_k 1)) d_k ∧
      dot2D (sliceEdgePt2D (v_k 2) e_L - (v_k 0, v_k 1)) d_k < 0 ∧
      0 < δ_noninc ∧
      (∀ t ∈ K, v_k ∉ surfTriVerts t → ∀ y ∈ surfTriHull t, δ_noninc ≤ ‖y - v_k‖) := by
    obtain ⟨t_L, ht_L, ht_L_verts⟩ := ht_L_ex
    obtain ⟨t_R, ht_R, ht_R_verts⟩ := ht_R_ex

    have hLineHull : ∀ (a b y : R3),
        y ∈ convexHull ℝ ({a, b} : Set R3) → ∃ θ : ℝ, y = (1 - θ) • a + θ • b := by
      intro a b y hy
      let S : Set R3 := {x : R3 | ∃ θ : ℝ, x = (1 - θ) • a + θ • b}
      have hSub : ({a, b} : Set R3) ⊆ S := by
        intro x hx
        rcases hx with rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
      have hConv : Convex ℝ S := by
        rintro x ⟨θ₁, rfl⟩ z ⟨θ₂, rfl⟩ u v _ _ huv
        refine ⟨u * θ₁ + v * θ₂, ?_⟩
        ext i
        change u * ((1 - θ₁) * a i + θ₁ * b i) + v * ((1 - θ₂) * a i + θ₂ * b i) =
          (1 - (u * θ₁ + v * θ₂)) * a i + (u * θ₁ + v * θ₂) * b i
        linear_combination (a i) * huv
      exact convexHull_min hSub hConv hy

    have hCollinear3 : ∀ (a b c : R3) (θ : ℝ),
        a = (1 - θ) • b + θ • c → Collinear ℝ ({a, b, c} : Set R3) := by
      intro a b c θ ha
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨b, c - b, ?_⟩
      intro p hp
      rcases hp with rfl | rfl | rfl
      · refine ⟨θ, ?_⟩
        rw [vadd_eq_add, ha]
        ext i
        change (1 - θ) * b i + θ * c i = θ * (c i - b i) + b i
        ring
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩

    let z_star : ℝ := v_k 2
    let c_k : ℝ × ℝ := (v_k 0, v_k 1)
    let P_L_star : R3 := sliceEdgePt3D z_star e_L
    let P_R_star : R3 := sliceEdgePt3D z_star e_R
    let Δ_L : ℝ × ℝ := sliceEdgePt2D z_star e_L - c_k
    let Δ_R : ℝ × ℝ := sliceEdgePt2D z_star e_R - c_k

    have hCritRayProps : ∀ (e : R3 × R3) (t : R3 × R3 × R3),
        e.1 2 < z_star → z_star < e.2 2 → t ∈ K → surfTriVerts t = {v_k, e.1, e.2} →
        sliceEdgePt3D z_star e ∈ surfTriHull t ∧
        sliceEdgePt3D z_star e ≠ v_k ∧
        sliceEdgePt2D z_star e - c_k ≠ (0, 0) := by
      intro e t he1 he2 ht hverts
      let α : ℝ := (z_star - e.1 2) / (e.2 2 - e.1 2)
      have hD_pos : 0 < e.2 2 - e.1 2 := by linarith
      have hα_pos : 0 < α := div_pos (by linarith) hD_pos
      have h1α_pos : 0 < 1 - α := by
        have hlt : α < 1 := (div_lt_one hD_pos).mpr (by linarith)
        linarith
      have hP_eq : sliceEdgePt3D z_star e = (0 : ℝ) • v_k + (1 - α) • e.1 + α • e.2 := by
        rw [zero_smul, zero_add]
        exact hSliceCombo z_star e
      have hInHull : sliceEdgePt3D z_star e ∈ surfTriHull t := by
        dsimp only [surfTriHull]
        rw [hverts, hP_eq]
        exact hTriHull3 v_k e.1 e.2 0 (1 - α) α le_rfl h1α_pos hα_pos (by ring)
      have hNeVk : sliceEdgePt3D z_star e ≠ v_k := by
        intro heq
        apply hConf.2.1 t ht
        rw [hverts]
        exact hCollinear3 v_k e.1 e.2 α (heq.symm.trans (hSliceCombo z_star e))
      have hNe2D : sliceEdgePt2D z_star e - c_k ≠ (0, 0) := by
        intro hzero
        apply hNeVk
        have h0 : (sliceEdgePt3D z_star e) 0 - v_k 0 = 0 := congrArg Prod.fst hzero
        have h1 : (sliceEdgePt3D z_star e) 1 - v_k 1 = 0 := congrArg Prod.snd hzero
        have h2 : (sliceEdgePt3D z_star e) 2 = v_k 2 := hSlicePtZ z_star e (lt_trans he1 he2)
        ext i
        fin_cases i
        · change (sliceEdgePt3D z_star e) 0 = v_k 0; linarith
        · change (sliceEdgePt3D z_star e) 1 = v_k 1; linarith
        · change (sliceEdgePt3D z_star e) 2 = v_k 2; exact h2
      exact ⟨hInHull, hNeVk, hNe2D⟩

    obtain ⟨hPL_hull, hPL_ne, hΔL_ne⟩ := hCritRayProps e_L t_L heL1 heL2 ht_L ht_L_verts
    obtain ⟨hPR_hull, hPR_ne, hΔR_ne⟩ := hCritRayProps e_R t_R heR1 heR2 ht_R ht_R_verts

    let S_L : ℝ := Δ_L.1 ^ 2 + Δ_L.2 ^ 2
    let S_R : ℝ := Δ_R.1 ^ 2 + Δ_R.2 ^ 2
    have hSL_pos : 0 < S_L := by
      by_contra hle
      have h01 : Δ_L.1 = 0 := by nlinarith [sq_nonneg Δ_L.1, sq_nonneg Δ_L.2]
      have h02 : Δ_L.2 = 0 := by nlinarith [sq_nonneg Δ_L.1, sq_nonneg Δ_L.2]
      exact hΔL_ne (Prod.ext h01 h02)
    have hSR_pos : 0 < S_R := by
      by_contra hle
      have h01 : Δ_R.1 = 0 := by nlinarith [sq_nonneg Δ_R.1, sq_nonneg Δ_R.2]
      have h02 : Δ_R.2 = 0 := by nlinarith [sq_nonneg Δ_R.1, sq_nonneg Δ_R.2]
      exact hΔR_ne (Prod.ext h01 h02)

    let r_L : ℝ := Real.sqrt S_L
    let r_R : ℝ := Real.sqrt S_R
    have hrL_pos : 0 < r_L := Real.sqrt_pos.mpr hSL_pos
    have hrR_pos : 0 < r_R := Real.sqrt_pos.mpr hSR_pos
    have hrL_ne : r_L ≠ 0 := ne_of_gt hrL_pos
    have hrR_ne : r_R ≠ 0 := ne_of_gt hrR_pos
    have hrL_sq : r_L ^ 2 = S_L := Real.sq_sqrt (le_of_lt hSL_pos)
    have hrR_sq : r_R ^ 2 = S_R := Real.sq_sqrt (le_of_lt hSR_pos)

    let u_L : ℝ × ℝ := (r_L⁻¹ * Δ_L.1, r_L⁻¹ * Δ_L.2)
    let u_R : ℝ × ℝ := (r_R⁻¹ * Δ_R.1, r_R⁻¹ * Δ_R.2)
    have huL_unit : u_L.1 ^ 2 + u_L.2 ^ 2 = 1 := by
      dsimp only [u_L]
      calc (r_L⁻¹ * Δ_L.1) ^ 2 + (r_L⁻¹ * Δ_L.2) ^ 2
          = (r_L ^ 2)⁻¹ * (Δ_L.1 ^ 2 + Δ_L.2 ^ 2) := by ring
        _ = S_L⁻¹ * S_L := by rw [hrL_sq]
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hSL_pos)
    have huR_unit : u_R.1 ^ 2 + u_R.2 ^ 2 = 1 := by
      dsimp only [u_R]
      calc (r_R⁻¹ * Δ_R.1) ^ 2 + (r_R⁻¹ * Δ_R.2) ^ 2
          = (r_R ^ 2)⁻¹ * (Δ_R.1 ^ 2 + Δ_R.2 ^ 2) := by ring
        _ = S_R⁻¹ * S_R := by rw [hrR_sq]
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hSR_pos)

    have hu_ne : u_L ≠ u_R := by
      intro hu_eq
      let lam : ℝ := r_R / r_L
      have hlam_pos : 0 < lam := div_pos hrR_pos hrL_pos
      have hu1 : r_L⁻¹ * Δ_L.1 = r_R⁻¹ * Δ_R.1 := congrArg Prod.fst hu_eq
      have hu2 : r_L⁻¹ * Δ_L.2 = r_R⁻¹ * Δ_R.2 := congrArg Prod.snd hu_eq
      have hΔR1 : Δ_R.1 = lam * Δ_L.1 := by
        dsimp only [lam]
        calc Δ_R.1 = r_R * (r_R⁻¹ * Δ_R.1) := by field_simp [hrR_ne]
          _ = r_R * (r_L⁻¹ * Δ_L.1) := by rw [← hu1]
          _ = (r_R / r_L) * Δ_L.1 := by ring
      have hΔR2 : Δ_R.2 = lam * Δ_L.2 := by
        dsimp only [lam]
        calc Δ_R.2 = r_R * (r_R⁻¹ * Δ_R.2) := by field_simp [hrR_ne]
          _ = r_R * (r_L⁻¹ * Δ_L.2) := by rw [← hu2]
          _ = (r_R / r_L) * Δ_L.2 := by ring
      have hPL_z : P_L_star 2 = z_star := hSlicePtZ z_star e_L (lt_trans heL1 heL2)
      have hPR_z : P_R_star 2 = z_star := hSlicePtZ z_star e_R (lt_trans heR1 heR2)
      have hScaleR3 : P_R_star = (1 - lam) • v_k + lam • P_L_star := by
        ext i
        fin_cases i
        · change P_R_star 0 = (1 - lam) * v_k 0 + lam * P_L_star 0
          have hd : P_R_star 0 - v_k 0 = lam * (P_L_star 0 - v_k 0) := hΔR1
          linarith
        · change P_R_star 1 = (1 - lam) * v_k 1 + lam * P_L_star 1
          have hd : P_R_star 1 - v_k 1 = lam * (P_L_star 1 - v_k 1) := hΔR2
          linarith
        · change P_R_star 2 = (1 - lam) * v_k 2 + lam * P_L_star 2
          rw [hPL_z, hPR_z]
          dsimp only [z_star]
          ring
      have hvk_in_L : v_k ∈ surfTriHull t_L :=
        subset_convexHull ℝ (surfTriVerts t_L) (by rw [ht_L_verts]; simp)
      have hvk_in_R : v_k ∈ surfTriHull t_R :=
        subset_convexHull ℝ (surfTriVerts t_R) (by rw [ht_R_verts]; simp)
      have hCommonY : ∃ Y : R3, Y ∈ surfTriHull t_L ∩ surfTriHull t_R ∧ Y ≠ v_k ∧ Y 2 = z_star := by
        rcases le_or_gt lam 1 with hle1 | hgt1
        · refine ⟨P_R_star, ⟨?_, hPR_hull⟩, hPR_ne, hPR_z⟩
          rw [hScaleR3]
          exact (convex_convexHull ℝ _) hvk_in_L hPL_hull (by linarith) (le_of_lt hlam_pos) (by ring)
        · let μ : ℝ := lam⁻¹
          have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
          have hμ_pos : 0 < μ := inv_pos.mpr hlam_pos
          have hμ_lt1 : μ < 1 := inv_lt_one_of_one_lt₀ hgt1
          have hScaleInv : P_L_star = (1 - μ) • v_k + μ • P_R_star := by
            rw [hScaleR3]
            ext i
            change P_L_star i = (1 - μ) * v_k i + μ * ((1 - lam) * v_k i + lam * P_L_star i)
            dsimp only [μ]
            field_simp [hlam_ne]
            ring
          refine ⟨P_L_star, ⟨hPL_hull, ?_⟩, hPL_ne, hPL_z⟩
          rw [hScaleInv]
          exact (convex_convexHull ℝ _) hvk_in_R hPR_hull (by linarith) (le_of_lt hμ_pos) (by ring)
      obtain ⟨Y, hY_inter, hY_ne, hY_z⟩ := hCommonY
      rw [hConf.2.2.2 t_L ht_L t_R ht_R, ht_L_verts, ht_R_verts] at hY_inter
      let W : Set R3 := ({v_k, e_L.1, e_L.2} : Set R3) ∩ {v_k, e_R.1, e_R.2}
      have hNotBoth : ¬ (e_L.1 ∈ W ∧ e_L.2 ∈ W) := by
        rintro ⟨h1W, h2W⟩
        have h1R : e_L.1 ∈ ({v_k, e_R.1, e_R.2} : Set R3) := h1W.2
        have h2R : e_L.2 ∈ ({v_k, e_R.1, e_R.2} : Set R3) := h2W.2
        have heq1 : e_L.1 = e_R.1 := by
          rcases h1R with h | h | h
          · exfalso; rw [h] at heL1; linarith
          · exact h
          · exfalso; rw [h] at heL1; linarith
        have heq2 : e_L.2 = e_R.2 := by
          rcases h2R with h | h | h
          · exfalso; rw [h] at heL2; linarith
          · exfalso; rw [h] at heL2; linarith
          · exact h
        exact he_ne (Prod.ext heq1 heq2)
      have hW_sub : ∃ q : R3, q 2 ≠ z_star ∧ W ⊆ ({v_k, q} : Set R3) := by
        by_cases h1W : e_L.1 ∈ W
        · have h2nW : e_L.2 ∉ W := fun h2W => hNotBoth ⟨h1W, h2W⟩
          refine ⟨e_L.1, ne_of_lt heL1, ?_⟩
          intro x hx
          rcases hx.1 with rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hx h2nW
        · refine ⟨e_L.2, ne_of_gt heL2, ?_⟩
          intro x hx
          rcases hx.1 with rfl | rfl | rfl
          · simp
          · exact absurd hx h1W
          · simp
      obtain ⟨q, hq_ne_z, hW_q⟩ := hW_sub
      have hY_vq : Y ∈ convexHull ℝ ({v_k, q} : Set R3) := convexHull_mono hW_q hY_inter
      obtain ⟨θ, hY_eq⟩ := hLineHull v_k q Y hY_vq
      have hYz_eq : Y 2 = (1 - θ) * v_k 2 + θ * q 2 := by rw [hY_eq]; rfl
      have hθ_mul : θ * (q 2 - z_star) = 0 := by
        dsimp only [z_star] at hY_z ⊢
        linarith
      have hθ_zero : θ = 0 := (mul_eq_zero.mp hθ_mul).resolve_right (sub_ne_zero.mpr hq_ne_z)
      rw [hθ_zero] at hY_eq
      simp at hY_eq
      exact hY_ne hY_eq

    let S_RL : ℝ := (u_R.1 - u_L.1) ^ 2 + (u_R.2 - u_L.2) ^ 2
    have hSRL_pos : 0 < S_RL := by
      by_contra hle
      have h1 : u_R.1 - u_L.1 = 0 := by nlinarith [sq_nonneg (u_R.1 - u_L.1), sq_nonneg (u_R.2 - u_L.2)]
      have h2 : u_R.2 - u_L.2 = 0 := by nlinarith [sq_nonneg (u_R.1 - u_L.1), sq_nonneg (u_R.2 - u_L.2)]
      exact hu_ne (Prod.ext (by linarith) (by linarith))
    let σ : ℝ := Real.sqrt S_RL
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hSRL_pos
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
    have hσ_sq : σ ^ 2 = S_RL := Real.sq_sqrt (le_of_lt hSRL_pos)
    let d_k : ℝ × ℝ := (σ⁻¹ * (u_R.1 - u_L.1), σ⁻¹ * (u_R.2 - u_L.2))

    have hd_unit : d_k.1 ^ 2 + d_k.2 ^ 2 = 1 := by
      dsimp only [d_k]
      calc (σ⁻¹ * (u_R.1 - u_L.1)) ^ 2 + (σ⁻¹ * (u_R.2 - u_L.2)) ^ 2
          = (σ ^ 2)⁻¹ * S_RL := by dsimp only [S_RL]; ring
        _ = S_RL⁻¹ * S_RL := by rw [hσ_sq]
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hSRL_pos)

    have hdR_pos : 0 < dot2D Δ_R d_k := by
      have hΔR1 : Δ_R.1 = r_R * u_R.1 := by dsimp only [u_R]; field_simp [hrR_ne]
      have hΔR2 : Δ_R.2 = r_R * u_R.2 := by dsimp only [u_R]; field_simp [hrR_ne]
      have hdot_u : 2 * (u_R.1 * (u_R.1 - u_L.1) + u_R.2 * (u_R.2 - u_L.2)) = σ ^ 2 := by
        rw [hσ_sq]
        dsimp only [S_RL]
        linear_combination huR_unit - huL_unit
      have heq : dot2D Δ_R d_k = r_R * σ / 2 := by
        dsimp only [dot2D, d_k]
        rw [hΔR1, hΔR2]
        field_simp [hσ_ne]
        linarith
      rw [heq]
      positivity

    have hdL_neg : dot2D Δ_L d_k < 0 := by
      have hΔL1 : Δ_L.1 = r_L * u_L.1 := by dsimp only [u_L]; field_simp [hrL_ne]
      have hΔL2 : Δ_L.2 = r_L * u_L.2 := by dsimp only [u_L]; field_simp [hrL_ne]
      have hdot_u : 2 * (u_L.1 * (u_R.1 - u_L.1) + u_L.2 * (u_R.2 - u_L.2)) = -(σ ^ 2) := by
        rw [hσ_sq]
        dsimp only [S_RL]
        linear_combination huR_unit - huL_unit
      have heq : dot2D Δ_L d_k = -(r_L * σ / 2) := by
        dsimp only [dot2D, d_k]
        rw [hΔL1, hΔL2]
        field_simp [hσ_ne]
        linarith
      rw [heq]
      have hp : 0 < r_L * σ / 2 := by positivity
      linarith

    have hCompTri : ∀ t : R3 × R3 × R3, IsCompact (surfTriHull t) := by
      intro t
      let φ : ℝ × ℝ → R3 := fun p => (1 - p.1) • t.1 + p.1 • ((1 - p.2) • t.2.1 + p.2 • t.2.2)
      let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      have hCont : Continuous φ := by
        dsimp only [φ]
        exact ((continuous_const.sub continuous_fst).smul continuous_const).add
          (continuous_fst.smul
            (((continuous_const.sub continuous_snd).smul continuous_const).add
              (continuous_snd.smul continuous_const)))
      have hCompImg : IsCompact (φ '' Q) := (isCompact_Icc.prod isCompact_Icc).image hCont
      have hEq : surfTriHull t = φ '' Q := by
        apply Set.Subset.antisymm
        · refine convexHull_min ?_ ?_
          · intro x hx
            rcases hx with rfl | rfl | rfl
            · refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
              dsimp only [φ]; simp
            · refine ⟨(1, 0), ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
              dsimp only [φ]; simp
            · refine ⟨(1, 1), ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩, ?_⟩
              dsimp only [φ]; simp
          · rintro x ⟨⟨u₁, v₁⟩, hq₁, rfl⟩ y ⟨⟨u₂, v₂⟩, hq₂, rfl⟩ α β hα hβ hαβ
            have hu₁0 : 0 ≤ u₁ := hq₁.1.1
            have hu₁1 : u₁ ≤ 1 := hq₁.1.2
            have hv₁0 : 0 ≤ v₁ := hq₁.2.1
            have hv₁1 : v₁ ≤ 1 := hq₁.2.2
            have hu₂0 : 0 ≤ u₂ := hq₂.1.1
            have hu₂1 : u₂ ≤ 1 := hq₂.1.2
            have hv₂0 : 0 ≤ v₂ := hq₂.2.1
            have hv₂1 : v₂ ≤ 1 := hq₂.2.2
            let u : ℝ := α * u₁ + β * u₂
            have hu0 : 0 ≤ u := by dsimp only [u]; positivity
            have hu1 : u ≤ 1 := by
              dsimp only [u]
              calc α * u₁ + β * u₂ ≤ α * 1 + β * 1 :=
                  add_le_add (mul_le_mul_of_nonneg_left hu₁1 hα) (mul_le_mul_of_nonneg_left hu₂1 hβ)
                _ = 1 := by linarith
            rcases eq_or_lt_of_le hu0 with hu_zero | hu_pos
            · refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
              have hαu₁ : α * u₁ = 0 := by
                have h1 : 0 ≤ α * u₁ := mul_nonneg hα hu₁0
                have h2 : 0 ≤ β * u₂ := mul_nonneg hβ hu₂0
                dsimp only [u] at hu_zero
                linarith
              have hβu₂ : β * u₂ = 0 := by
                have h1 : 0 ≤ α * u₁ := mul_nonneg hα hu₁0
                have h2 : 0 ≤ β * u₂ := mul_nonneg hβ hu₂0
                dsimp only [u] at hu_zero
                linarith
              ext i
              change (1 - (0 : ℝ)) * t.1 i + (0 : ℝ) * ((1 - (0 : ℝ)) * t.2.1 i + (0 : ℝ) * t.2.2 i) =
                α * ((1 - u₁) * t.1 i + u₁ * ((1 - v₁) * t.2.1 i + v₁ * t.2.2 i)) +
                β * ((1 - u₂) * t.1 i + u₂ * ((1 - v₂) * t.2.1 i + v₂ * t.2.2 i))
              have hmul1 : α * (u₁ * ((1 - v₁) * t.2.1 i + v₁ * t.2.2 i)) = 0 := by
                rw [← mul_assoc, hαu₁, zero_mul]
              have hmul2 : β * (u₂ * ((1 - v₂) * t.2.1 i + v₂ * t.2.2 i)) = 0 := by
                rw [← mul_assoc, hβu₂, zero_mul]
              linear_combination -(t.1 i) * hαβ + (t.1 i) * hαu₁ + (t.1 i) * hβu₂ - hmul1 - hmul2
            · have hu_ne : u ≠ 0 := ne_of_gt hu_pos
              let v : ℝ := (α * u₁ * v₁ + β * u₂ * v₂) / u
              have hv0 : 0 ≤ v := div_nonneg (by positivity) (le_of_lt hu_pos)
              have hv1 : v ≤ 1 := by
                refine (div_le_one hu_pos).mpr ?_
                dsimp only [u]
                exact add_le_add (mul_le_of_le_one_right (mul_nonneg hα hu₁0) hv₁1)
                  (mul_le_of_le_one_right (mul_nonneg hβ hu₂0) hv₂1)
              refine ⟨(u, v), ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, ?_⟩
              ext i
              change (1 - u) * t.1 i + u * ((1 - v) * t.2.1 i + v * t.2.2 i) =
                α * ((1 - u₁) * t.1 i + u₁ * ((1 - v₁) * t.2.1 i + v₁ * t.2.2 i)) +
                β * ((1 - u₂) * t.1 i + u₂ * ((1 - v₂) * t.2.1 i + v₂ * t.2.2 i))
              dsimp only [v]
              field_simp [hu_ne]
              dsimp only [u]
              rw [show β = 1 - α by linarith]
              ring
        · rintro y ⟨⟨u, v⟩, hq, rfl⟩
          have hu0 : 0 ≤ u := hq.1.1
          have hu1 : u ≤ 1 := hq.1.2
          have hv0 : 0 ≤ v := hq.2.1
          have hv1 : v ≤ 1 := hq.2.2
          dsimp only [φ, surfTriHull]
          have ha_in : t.1 ∈ convexHull ℝ (surfTriVerts t) :=
            subset_convexHull ℝ _ (by simp [surfTriVerts])
          have hb_in : t.2.1 ∈ convexHull ℝ (surfTriVerts t) :=
            subset_convexHull ℝ _ (by simp [surfTriVerts])
          have hc_in : t.2.2 ∈ convexHull ℝ (surfTriVerts t) :=
            subset_convexHull ℝ _ (by simp [surfTriVerts])
          have hbc_in : (1 - v) • t.2.1 + v • t.2.2 ∈ convexHull ℝ (surfTriVerts t) :=
            (convex_convexHull ℝ _) hb_in hc_in (by linarith) hv0 (by ring)
          exact (convex_convexHull ℝ _) ha_in hbc_in (by linarith) hu0 (by ring)
      rwa [hEq]

    let nonincUnion : List (R3 × R3 × R3) → Set R3 := fun L =>
      {y : R3 | ∃ t ∈ L, v_k ∉ surfTriVerts t ∧ y ∈ surfTriHull t}
    have hCompNoninc : ∀ L : List (R3 × R3 × R3), IsCompact (nonincUnion L) := by
      intro L
      induction L with
      | nil =>
        have hempty : nonincUnion [] = ∅ := by ext y; simp [nonincUnion]
        rw [hempty]
        exact isCompact_empty
      | cons t ts ih =>
        by_cases hmem : v_k ∈ surfTriVerts t
        · have heq : nonincUnion (t :: ts) = nonincUnion ts := by
            ext y
            dsimp only [nonincUnion]
            constructor
            · rintro ⟨t', ht_cons, hnv, hy⟩
              rcases List.mem_cons.mp ht_cons with rfl | ht'
              · exact absurd hmem hnv
              · exact ⟨t', ht', hnv, hy⟩
            · rintro ⟨t', ht', hnv, hy⟩
              exact ⟨t', List.mem_cons_of_mem _ ht', hnv, hy⟩
          rw [heq]
          exact ih
        · have heq : nonincUnion (t :: ts) = surfTriHull t ∪ nonincUnion ts := by
            ext y
            dsimp only [nonincUnion]
            constructor
            · rintro ⟨t', ht_cons, hnv, hy⟩
              rcases List.mem_cons.mp ht_cons with rfl | ht'
              · exact Or.inl hy
              · exact Or.inr ⟨t', ht', hnv, hy⟩
            · rintro (hy | ⟨t', ht', hnv, hy⟩)
              · exact ⟨t, List.mem_cons_self, hmem, hy⟩
              · exact ⟨t', List.mem_cons_of_mem _ ht', hnv, hy⟩
          rw [heq]
          exact (hCompTri t).union ih

    have hVkNotInNoninc : v_k ∉ nonincUnion K := by
      rintro ⟨t, ht, hnv, hy⟩
      have hvk_in_L : v_k ∈ surfTriHull t_L :=
        subset_convexHull ℝ (surfTriVerts t_L) (by rw [ht_L_verts]; simp)
      have hinter : v_k ∈ surfTriHull t_L ∩ surfTriHull t := ⟨hvk_in_L, hy⟩
      rw [hConf.2.2.2 t_L ht_L t ht, ht_L_verts] at hinter
      have hsub : ({v_k, e_L.1, e_L.2} : Set R3) ∩ surfTriVerts t ⊆ ({e_L.1, e_L.2} : Set R3) := by
        intro x hx
        rcases hx.1 with rfl | rfl | rfl
        · exact absurd hx.2 hnv
        · simp
        · simp
      obtain ⟨θ, hvk_eq⟩ := hLineHull e_L.1 e_L.2 v_k (convexHull_mono hsub hinter)
      apply hConf.2.1 t_L ht_L
      rw [ht_L_verts]
      exact hCollinear3 v_k e_L.1 e_L.2 θ hvk_eq

    by_cases hNe : (nonincUnion K).Nonempty
    · have hCont : Continuous (fun y : R3 => ‖y - v_k‖) :=
        continuous_norm.comp (continuous_id.sub continuous_const)
      obtain ⟨y_min, hy_min, hMin⟩ := (hCompNoninc K).exists_isMinOn hNe hCont.continuousOn
      have hy_ne : y_min ≠ v_k := fun heq => hVkNotInNoninc (heq ▸ hy_min)
      refine ⟨d_k, ‖y_min - v_k‖, hd_unit, hdR_pos, hdL_neg,
        norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne), ?_⟩
      intro t ht hnv y hy
      exact isMinOn_iff.mp hMin y ⟨t, ht, hnv, hy⟩
    · refine ⟨d_k, 1, hd_unit, hdR_pos, hdL_neg, by norm_num, ?_⟩
      intro t ht hnv y hy
      exact absurd ⟨y, t, ht, hnv, hy⟩ hNe

  obtain ⟨d_k, δ_noninc, hd_unit, hdR_pos, hdL_neg, hδ_pos, hδ_sep⟩ := hStage2

  
  have hStage3 : ∃ (ρ_d ρ_n ε_k : ℝ),
      let c_k : ℝ × ℝ := (v_k 0, v_k 1)
      let n_k : ℝ × ℝ := (-d_k.2, d_k.1)
      let B_k : Set (ℝ × ℝ) := rotRect2D c_k d_k n_k ρ_d ρ_n
      let B_k_open : Set (ℝ × ℝ) := openRotRect2D c_k d_k n_k ρ_d ρ_n
      0 < ρ_d ∧ 0 < ρ_n ∧ 0 < ε_k ∧
      z_prev < v_k 2 - 2 * ε_k ∧ v_k 2 + 2 * ε_k < z_next ∧
      (∀ p ∈ B_k, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) ∧
      (∀ t ∈ K, v_k ∉ surfTriVerts t →
        ∀ y ∈ surfTriHull t, |y 2 - v_k 2| ≤ ε_k → (y 0, y 1) ∉ B_k) ∧
      (∀ z ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k),
        let aL := vBoxPtL2D v_k d_k ρ_d e_L z
        let aR := vBoxPtR2D v_k d_k ρ_d e_R z
        let AL := vBoxPtL3D v_k d_k ρ_d e_L z
        let AR := vBoxPtR3D v_k d_k ρ_d e_R z
        0 < vBoxTauL c_k d_k (sliceEdgePt2D (v_k 2) e_L - c_k) ρ_d e_L z ∧
        0 < vBoxTauR c_k d_k (sliceEdgePt2D (v_k 2) e_R - c_k) ρ_d e_R z ∧
        AL ∈ convexHull ℝ ({v_k, e_L.1, e_L.2} : Set R3) ∧
        AR ∈ convexHull ℝ ({v_k, e_R.1, e_R.2} : Set R3) ∧
        AL 2 = z ∧ AR 2 = z ∧
        liftPt2D z aL = AL ∧ liftPt2D z aR = AR ∧
        dot2D (aL - c_k) d_k = -ρ_d ∧ |dot2D (aL - c_k) n_k| < ρ_n ∧
        dot2D (aR - c_k) d_k = ρ_d ∧ |dot2D (aR - c_k) n_k| < ρ_n ∧
        dot2D (sliceEdgePt2D z e_L - c_k) d_k < -ρ_d ∧
        ρ_d < dot2D (sliceEdgePt2D z e_R - c_k) d_k ∧
        (z < v_k 2 → ∀ u ∈ down_u, sliceEdgePt2D z (u, v_k) ∈ B_k_open) ∧
        (v_k 2 < z → ∀ w ∈ up_w, sliceEdgePt2D z (v_k, w) ∈ B_k_open)) := by
    let z_star : ℝ := v_k 2
    let c_k : ℝ × ℝ := (v_k 0, v_k 1)
    let n_k : ℝ × ℝ := (-d_k.2, d_k.1)
    let Δ_L : ℝ × ℝ := sliceEdgePt2D z_star e_L - c_k
    let Δ_R : ℝ × ℝ := sliceEdgePt2D z_star e_R - c_k
    have hδL_pos : 0 < dot2D Δ_L (-d_k) := by
      have h : dot2D Δ_L (-d_k) = -dot2D Δ_L d_k := by
        dsimp only [dot2D]
        simp only [Prod.fst_neg, Prod.snd_neg]
        ring
      rw [h]
      linarith

    
    have hRadii : ∃ ρ_d ρ_n : ℝ,
        0 < ρ_d ∧ 0 < ρ_n ∧
        ρ_d ≤ ρ_n ∧
        4 * ρ_n ≤ R₀ / 2 - |v_k 0| ∧
        4 * ρ_n ≤ R₀ / 2 - |v_k 1| ∧
        4 * ρ_n ≤ δ_noninc ∧
        ρ_d ≤ dot2D Δ_R d_k / 2 ∧
        ρ_d ≤ dot2D Δ_L (-d_k) / 2 ∧
        (ρ_d / dot2D Δ_R d_k) * |dot2D Δ_R n_k| ≤ ρ_n / 2 ∧
        (ρ_d / dot2D Δ_L (-d_k)) * |dot2D Δ_L (-(-d_k).2, (-d_k).1)| ≤ ρ_n / 2 := by
      let δ_R : ℝ := dot2D Δ_R d_k
      let δ_L_pos : ℝ := dot2D Δ_L (-d_k)
      let ν_R : ℝ := |dot2D Δ_R n_k|
      let ν_L : ℝ := |dot2D Δ_L (-(-d_k).2, (-d_k).1)|
      let ρ_n : ℝ := min (min (R₀ / 2 - |v_k 0|) (R₀ / 2 - |v_k 1|)) δ_noninc / 4
      have hρn_pos : 0 < ρ_n := by
        have hm : 0 < min (min (R₀ / 2 - |v_k 0|) (R₀ / 2 - |v_k 1|)) δ_noninc :=
          lt_min (lt_min (by linarith) (by linarith)) hδ_pos
        dsimp only [ρ_n]; linarith
      have hρn_le_x : 4 * ρ_n ≤ R₀ / 2 - |v_k 0| := by
        have hm : min (min (R₀ / 2 - |v_k 0|) (R₀ / 2 - |v_k 1|)) δ_noninc ≤ R₀ / 2 - |v_k 0| :=
          le_trans (min_le_left _ _) (min_le_left _ _)
        dsimp only [ρ_n]; linarith
      have hρn_le_y : 4 * ρ_n ≤ R₀ / 2 - |v_k 1| := by
        have hm : min (min (R₀ / 2 - |v_k 0|) (R₀ / 2 - |v_k 1|)) δ_noninc ≤ R₀ / 2 - |v_k 1| :=
          le_trans (min_le_left _ _) (min_le_right _ _)
        dsimp only [ρ_n]; linarith
      have hρn_le_δ : 4 * ρ_n ≤ δ_noninc := by
        have hm : min (min (R₀ / 2 - |v_k 0|) (R₀ / 2 - |v_k 1|)) δ_noninc ≤ δ_noninc :=
          min_le_right _ _
        dsimp only [ρ_n]; linarith
      let ρ_d : ℝ :=
        min ρ_n
          (min (min (δ_R / 2) (δ_L_pos / 2))
               (min (ρ_n * δ_R / (2 * (ν_R + 1))) (ρ_n * δ_L_pos / (2 * (ν_L + 1)))))
      have hνR_nn : 0 ≤ ν_R := abs_nonneg _
      have hνL_nn : 0 ≤ ν_L := abs_nonneg _
      have hδR_pos : 0 < δ_R := hdR_pos
      have hρd_pos : 0 < ρ_d := by
        have h1 : 0 < min (δ_R / 2) (δ_L_pos / 2) := lt_min (by positivity) (by positivity)
        have h2 : 0 < min (ρ_n * δ_R / (2 * (ν_R + 1))) (ρ_n * δ_L_pos / (2 * (ν_L + 1))) :=
          lt_min (by positivity) (by positivity)
        exact lt_min hρn_pos (lt_min h1 h2)
      have hρd_le_ρn : ρ_d ≤ ρ_n := min_le_left _ _
      have hρd_le_R2 : ρ_d ≤ δ_R / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
      have hρd_le_L2 : ρ_d ≤ δ_L_pos / 2 :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      have hρd_le_Rν : ρ_d ≤ ρ_n * δ_R / (2 * (ν_R + 1)) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hρd_le_Lν : ρ_d ≤ ρ_n * δ_L_pos / (2 * (ν_L + 1)) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have hTransR : (ρ_d / δ_R) * ν_R ≤ ρ_n / 2 := by
        have hden_pos : 0 < 2 * (ν_R + 1) := by positivity
        have h1 : ρ_d * (2 * (ν_R + 1)) ≤ ρ_n * δ_R := (le_div_iff₀ hden_pos).mp hρd_le_Rν
        have h2 : ρ_d * (2 * ν_R) ≤ ρ_n * δ_R := by nlinarith [le_of_lt hρd_pos, hνR_nn]
        have h3 : (ρ_d / δ_R) * ν_R * (2 * δ_R) = ρ_d * (2 * ν_R) := by
          field_simp [ne_of_gt hδR_pos]
        nlinarith
      have hTransL : (ρ_d / δ_L_pos) * ν_L ≤ ρ_n / 2 := by
        have hδL_ne : δ_L_pos ≠ 0 := ne_of_gt hδL_pos
        have hden_pos : 0 < 2 * (ν_L + 1) := by positivity
        have h1 : ρ_d * (2 * (ν_L + 1)) ≤ ρ_n * δ_L_pos := (le_div_iff₀ hden_pos).mp hρd_le_Lν
        have h2 : ρ_d * (2 * ν_L) ≤ ρ_n * δ_L_pos := by nlinarith [le_of_lt hρd_pos, hνL_nn]
        have h3 : (ρ_d / δ_L_pos) * ν_L * (2 * δ_L_pos) = ρ_d * (2 * ν_L) := by
          field_simp [hδL_ne]
        nlinarith
      exact ⟨ρ_d, ρ_n, hρd_pos, hρn_pos, hρd_le_ρn, hρn_le_x, hρn_le_y, hρn_le_δ,
        hρd_le_R2, hρd_le_L2, hTransR, hTransL⟩

    obtain ⟨ρ_d, ρ_n, hρd_pos, hρn_pos, hρd_le_ρn, hρn_le_x, hρn_le_y, hρn_le_δ,
      hρd_le_R2, hρd_le_L2, hTransR, hTransL⟩ := hRadii

    have hBkSq : ∀ p ∈ rotRect2D c_k d_k n_k ρ_d ρ_n,
        (p.1 - v_k 0) ^ 2 + (p.2 - v_k 1) ^ 2 ≤ 2 * ρ_n ^ 2 := by
      intro p hp
      rcases hp with ⟨hpd, hpn⟩
      have hparseval : (p.1 - v_k 0) ^ 2 + (p.2 - v_k 1) ^ 2 =
          ((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2) ^ 2 +
          ((p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2) ^ 2 := by
        dsimp only [c_k, n_k]
        linear_combination -((p.1 - v_k 0) ^ 2 + (p.2 - v_k 1) ^ 2) * hd_unit
      have hsq_d : ((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2) ^ 2 ≤ ρ_n ^ 2 := by
        have habs : |(p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2| ≤ ρ_n :=
          le_trans hpd hρd_le_ρn
        nlinarith [sq_abs ((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2),
          abs_nonneg ((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2)]
      have hsq_n : ((p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2) ^ 2 ≤ ρ_n ^ 2 := by
        nlinarith [sq_abs ((p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2),
          abs_nonneg ((p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2)]
      linarith

    have hBkBnd : ∀ p ∈ rotRect2D c_k d_k n_k ρ_d ρ_n, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 := by
      intro p hp
      have hsq := hBkSq p hp
      have hx_lt : |p.1 - v_k 0| < 2 * ρ_n := by
        nlinarith [sq_abs (p.1 - v_k 0), sq_nonneg (p.2 - v_k 1), abs_nonneg (p.1 - v_k 0)]
      have hy_lt : |p.2 - v_k 1| < 2 * ρ_n := by
        nlinarith [sq_abs (p.2 - v_k 1), sq_nonneg (p.1 - v_k 0), abs_nonneg (p.2 - v_k 1)]
      have htri0 : |p.1| ≤ |p.1 - v_k 0| + |v_k 0| := by
        calc |p.1| = |(p.1 - v_k 0) + v_k 0| := by ring_nf
          _ ≤ |p.1 - v_k 0| + |v_k 0| := abs_add_le _ _
      have htri1 : |p.2| ≤ |p.2 - v_k 1| + |v_k 1| := by
        calc |p.2| = |(p.2 - v_k 1) + v_k 1| := by ring_nf
          _ ≤ |p.2 - v_k 1| + |v_k 1| := abs_add_le _ _
      exact ⟨by linarith, by linarith⟩

    have hWallSide : ∀ (e : R3 × R3) (d : ℝ × ℝ),
        e.1 2 < z_star → z_star < e.2 2 →
        d.1 ^ 2 + d.2 ^ 2 = 1 →
        0 < dot2D (sliceEdgePt2D z_star e - c_k) d →
        ρ_d ≤ dot2D (sliceEdgePt2D z_star e - c_k) d / 2 →
        (ρ_d / dot2D (sliceEdgePt2D z_star e - c_k) d) *
          |dot2D (sliceEdgePt2D z_star e - c_k) (-d.2, d.1)| ≤ ρ_n / 2 →
        ∃ ε_e : ℝ, 0 < ε_e ∧
          ∀ z : ℝ, |z - z_star| ≤ ε_e →
            let Δ := sliceEdgePt2D z_star e - c_k
            let n := (-d.2, d.1)
            let A := vBoxPtR3D v_k d ρ_d e z
            let a := vBoxPtR2D v_k d ρ_d e z
            0 < vBoxTauR c_k d Δ ρ_d e z ∧
            A ∈ convexHull ℝ ({v_k, e.1, e.2} : Set R3) ∧
            A 2 = z ∧
            liftPt2D z a = A ∧
            dot2D (a - c_k) d = ρ_d ∧
            |dot2D (a - c_k) n| < ρ_n ∧
            ρ_d < dot2D (sliceEdgePt2D z e - c_k) d := by
      intro e d he1 he2 _ hδ_e_pos hρd_e_half hTrans_e
      let linGuard : ℝ → ℝ → ℝ := fun c₀ c₁ => c₀ / (2 * (|c₁| + 1))
      have hLinGuardPos : ∀ c₀ c₁ : ℝ, 0 < c₀ → 0 < linGuard c₀ c₁ := by
        intro c₀ c₁ hc₀; dsimp only [linGuard]; positivity
      have hLinGuardBnd : ∀ c₀ c₁ ζ : ℝ,
          0 < c₀ → |ζ| ≤ linGuard c₀ c₁ → |c₁ * ζ| ≤ c₀ / 2 ∧ 0 < c₀ + c₁ * ζ := by
        intro c₀ c₁ ζ hc₀ hζ
        have hden_pos : 0 < 2 * (|c₁| + 1) := by positivity
        have hden_ne : 2 * (|c₁| + 1) ≠ 0 := ne_of_gt hden_pos
        have habs_mul : |c₁ * ζ| ≤ c₀ / 2 := by
          rw [abs_mul]
          calc |c₁| * |ζ|
              ≤ (|c₁| + 1) * (c₀ / (2 * (|c₁| + 1))) :=
                mul_le_mul (by linarith) hζ (abs_nonneg ζ) (by positivity)
            _ = c₀ / 2 := by field_simp [hden_ne]
        exact ⟨habs_mul, by linarith [(abs_le.mp habs_mul).1]⟩
      let D : ℝ := e.2 2 - e.1 2
      have hD_pos : 0 < D := by dsimp only [D]; linarith
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      let α_star : ℝ := (z_star - e.1 2) / D
      have hα_pos : 0 < α_star := div_pos (by linarith) hD_pos
      have h1α_pos : 0 < 1 - α_star := by
        have hlt : α_star < 1 := (div_lt_one hD_pos).mpr (by dsimp only [D]; linarith)
        linarith
      let Δ : ℝ × ℝ := sliceEdgePt2D z_star e - c_k
      let n : ℝ × ℝ := (-d.2, d.1)
      let δ_e : ℝ := dot2D Δ d
      have hδ_e_ne : dot2D Δ d ≠ 0 := ne_of_gt hδ_e_pos
      let v_e : ℝ × ℝ := ((e.2 0 - e.1 0) / D, (e.2 1 - e.1 1) / D)
      let τ₀ : ℝ := 1 - ρ_d / δ_e
      let τ₁ : ℝ := dot2D v_e d / δ_e
      have h1τ₀_eq : 1 - τ₀ = ρ_d / δ_e := by dsimp only [τ₀]; ring
      have h1τ₀_pos : 0 < 1 - τ₀ := by rw [h1τ₀_eq]; exact div_pos hρd_pos hδ_e_pos
      let w₁₀ : ℝ := (1 - τ₀) * (1 - α_star)
      let w₁₁ : ℝ := -D⁻¹ - τ₁ * (1 - α_star)
      let w₂₀ : ℝ := (1 - τ₀) * α_star
      let w₂₁ : ℝ := D⁻¹ - τ₁ * α_star
      let ν₀ : ℝ := (1 - τ₀) * dot2D Δ n
      let ν₁ : ℝ := dot2D v_e n - τ₁ * dot2D Δ n
      have hw₁₀_pos : 0 < w₁₀ := mul_pos h1τ₀_pos h1α_pos
      have hw₂₀_pos : 0 < w₂₀ := mul_pos h1τ₀_pos hα_pos
      have hgap_pos : 0 < δ_e - ρ_d := by dsimp only [δ_e, Δ] at hρd_e_half ⊢; linarith
      let g₁ : ℝ := linGuard (δ_e - ρ_d) (dot2D v_e d)
      let g₂ : ℝ := linGuard w₁₀ w₁₁
      let g₃ : ℝ := linGuard w₂₀ w₂₁
      let g₄ : ℝ := linGuard (ρ_n / 2) ν₁
      let ε_e : ℝ := min (min g₁ g₂) (min g₃ g₄)
      have hε_e_pos : 0 < ε_e :=
        lt_min (lt_min (hLinGuardPos _ _ hgap_pos) (hLinGuardPos _ _ hw₁₀_pos))
               (lt_min (hLinGuardPos _ _ hw₂₀_pos) (hLinGuardPos _ _ (by positivity)))
      refine ⟨ε_e, hε_e_pos, ?_⟩
      intro z hz_abs
      let ζ : ℝ := z - z_star
      have hζ_g1 : |ζ| ≤ g₁ := le_trans hz_abs (le_trans (min_le_left _ _) (min_le_left _ _))
      have hζ_g2 : |ζ| ≤ g₂ := le_trans hz_abs (le_trans (min_le_left _ _) (min_le_right _ _))
      have hζ_g3 : |ζ| ≤ g₃ := le_trans hz_abs (le_trans (min_le_right _ _) (min_le_left _ _))
      have hζ_g4 : |ζ| ≤ g₄ := le_trans hz_abs (le_trans (min_le_right _ _) (min_le_right _ _))
      have hSlice2D_lin : sliceEdgePt2D z e - c_k = (Δ.1 + ζ * v_e.1, Δ.2 + ζ * v_e.2) := by
        apply Prod.ext
        · change (e.1 0 + ((z - e.1 2) / D) * (e.2 0 - e.1 0)) - v_k 0 =
            ((e.1 0 + ((z_star - e.1 2) / D) * (e.2 0 - e.1 0)) - v_k 0) +
              (z - z_star) * ((e.2 0 - e.1 0) / D)
          field_simp [hD_ne]; ring
        · change (e.1 1 + ((z - e.1 2) / D) * (e.2 1 - e.1 1)) - v_k 1 =
            ((e.1 1 + ((z_star - e.1 2) / D) * (e.2 1 - e.1 1)) - v_k 1) +
              (z - z_star) * ((e.2 1 - e.1 1) / D)
          field_simp [hD_ne]; ring
      have hDotD_lin : dot2D (sliceEdgePt2D z e - c_k) d - ρ_d = (δ_e - ρ_d) + dot2D v_e d * ζ := by
        rw [hSlice2D_lin]
        dsimp only [dot2D, δ_e]
        ring
      have hOutPos : 0 < dot2D (sliceEdgePt2D z e - c_k) d - ρ_d := by
        rw [hDotD_lin]
        exact (hLinGuardBnd (δ_e - ρ_d) (dot2D v_e d) ζ hgap_pos hζ_g1).2
      have hTauPos : 0 < vBoxTauR c_k d Δ ρ_d e z := by
        unfold vBoxTauR
        exact div_pos hOutPos hδ_e_pos
      have hTauLin : vBoxTauR c_k d Δ ρ_d e z = τ₀ + τ₁ * ζ := by
        unfold vBoxTauR
        rw [hDotD_lin]
        dsimp only [τ₀, τ₁, δ_e]
        field_simp [hδ_e_ne]
      let A : R3 := vBoxPtR3D v_k d ρ_d e z
      let a : ℝ × ℝ := vBoxPtR2D v_k d ρ_d e z
      have hA2 : A 2 = z := by
        have hz1 : (sliceEdgePt3D z e) 2 = z := hSlicePtZ z e (lt_trans he1 he2)
        have hz2 : (sliceEdgePt3D z_star e) 2 = z_star := hSlicePtZ z_star e (lt_trans he1 he2)
        change (sliceEdgePt3D z e) 2 -
          (vBoxTauR c_k d Δ ρ_d e z) * ((sliceEdgePt3D z_star e) 2 - v_k 2) = z
        rw [hz1, hz2]
        dsimp only [z_star]
        ring
      have hLiftA : liftPt2D z a = A := by
        ext i
        fin_cases i
        · rfl
        · rfl
        · exact hA2.symm
      have ha_diff : a - c_k =
          ((sliceEdgePt2D z e - c_k).1 - (vBoxTauR c_k d Δ ρ_d e z) * Δ.1,
           (sliceEdgePt2D z e - c_k).2 - (vBoxTauR c_k d Δ ρ_d e z) * Δ.2) := by
        apply Prod.ext
        · change ((sliceEdgePt3D z e) 0 - (vBoxTauR c_k d Δ ρ_d e z) *
              ((sliceEdgePt3D z_star e) 0 - v_k 0)) - v_k 0 =
            ((sliceEdgePt3D z e) 0 - v_k 0) - (vBoxTauR c_k d Δ ρ_d e z) *
              ((sliceEdgePt3D z_star e) 0 - v_k 0)
          ring
        · change ((sliceEdgePt3D z e) 1 - (vBoxTauR c_k d Δ ρ_d e z) *
              ((sliceEdgePt3D z_star e) 1 - v_k 1)) - v_k 1 =
            ((sliceEdgePt3D z e) 1 - v_k 1) - (vBoxTauR c_k d Δ ρ_d e z) *
              ((sliceEdgePt3D z_star e) 1 - v_k 1)
          ring
      have hDotAd : dot2D (a - c_k) d = ρ_d := by
        rw [ha_diff]
        have h1 : dot2D ((sliceEdgePt2D z e - c_k).1 - (vBoxTauR c_k d Δ ρ_d e z) * Δ.1,
            (sliceEdgePt2D z e - c_k).2 - (vBoxTauR c_k d Δ ρ_d e z) * Δ.2) d =
            dot2D (sliceEdgePt2D z e - c_k) d - (vBoxTauR c_k d Δ ρ_d e z) * δ_e := by
          dsimp only [dot2D, δ_e]
          ring
        rw [h1]
        unfold vBoxTauR
        dsimp only [δ_e]
        rw [div_mul_cancel₀ _ hδ_e_ne]
        ring
      have hDotAn_lin : dot2D (a - c_k) n = ν₀ + ν₁ * ζ := by
        rw [ha_diff, hSlice2D_lin, hTauLin]
        dsimp only [dot2D, ν₀, ν₁]
        ring
      have hDotAn_lt : |dot2D (a - c_k) n| < ρ_n := by
        rw [hDotAn_lin]
        have hν0_abs : |ν₀| ≤ ρ_n / 2 := by
          dsimp only [ν₀]
          rw [abs_mul, abs_of_pos h1τ₀_pos, h1τ₀_eq]
          exact hTrans_e
        have hν1_abs : |ν₁ * ζ| ≤ (ρ_n / 2) / 2 :=
          (hLinGuardBnd (ρ_n / 2) ν₁ ζ (by positivity) hζ_g4).1
        have htri : |ν₀ + ν₁ * ζ| ≤ |ν₀| + |ν₁ * ζ| := abs_add_le _ _
        linarith
      let w₀ : ℝ := vBoxTauR c_k d Δ ρ_d e z
      let w₁ : ℝ := w₁₀ + w₁₁ * ζ
      let w₂ : ℝ := w₂₀ + w₂₁ * ζ
      have hw₁_pos : 0 < w₁ := (hLinGuardBnd w₁₀ w₁₁ ζ hw₁₀_pos hζ_g2).2
      have hw₂_pos : 0 < w₂ := (hLinGuardBnd w₂₀ w₂₁ ζ hw₂₀_pos hζ_g3).2
      have hw_sum : w₀ + w₁ + w₂ = 1 := by
        dsimp only [w₀, w₁, w₂, w₁₀, w₁₁, w₂₀, w₂₁]
        rw [hTauLin]
        ring
      have hA_bary : A = w₀ • v_k + w₁ • e.1 + w₂ • e.2 := by
        have hαz_eq : (z - e.1 2) / D = α_star + D⁻¹ * ζ := by
          dsimp only [α_star, ζ]
          field_simp [hD_ne]; ring
        have hw1_eq : (1 - (z - e.1 2) / D) - w₀ * (1 - α_star) = w₁ := by
          rw [hαz_eq]
          dsimp only [w₀, w₁, w₁₀, w₁₁]
          rw [hTauLin]; ring
        have hw2_eq : (z - e.1 2) / D - w₀ * α_star = w₂ := by
          rw [hαz_eq]
          dsimp only [w₀, w₂, w₂₀, w₂₁]
          rw [hTauLin]; ring
        dsimp only [A, vBoxPtR3D]
        change sliceEdgePt3D z e - w₀ • (sliceEdgePt3D z_star e - v_k) =
          w₀ • v_k + w₁ • e.1 + w₂ • e.2
        rw [hSliceCombo z e, hSliceCombo z_star e]
        ext i
        change ((1 - (z - e.1 2) / D) * e.1 i + ((z - e.1 2) / D) * e.2 i) -
          w₀ * (((1 - α_star) * e.1 i + α_star * e.2 i) - v_k i) =
          w₀ * v_k i + w₁ * e.1 i + w₂ * e.2 i
        rw [← hw1_eq, ← hw2_eq]
        ring
      have hA_hull : A ∈ convexHull ℝ ({v_k, e.1, e.2} : Set R3) := by
        rw [hA_bary]
        exact hTriHull3 v_k e.1 e.2 w₀ w₁ w₂ (le_of_lt hTauPos) hw₁_pos hw₂_pos hw_sum
      exact ⟨hTauPos, hA_hull, hA2, hLiftA, hDotAd, hDotAn_lt, by linarith⟩

    obtain ⟨ε_R, hεR_pos, hWallR⟩ :=
      hWallSide e_R d_k heR1 heR2 hd_unit hdR_pos hρd_le_R2 hTransR
    have hd_neg_unit : (-d_k).1 ^ 2 + (-d_k).2 ^ 2 = 1 := by
      calc (-d_k).1 ^ 2 + (-d_k).2 ^ 2
          = d_k.1 ^ 2 + d_k.2 ^ 2 := by simp only [Prod.fst_neg, Prod.snd_neg]; ring
        _ = 1 := hd_unit
    obtain ⟨ε_L, hεL_pos, hWallL_raw⟩ :=
      hWallSide e_L (-d_k) heL1 heL2 hd_neg_unit hδL_pos hρd_le_L2 hTransL

    have hTauRefl : ∀ z : ℝ,
        vBoxTauL c_k d_k Δ_L ρ_d e_L z = vBoxTauR c_k (-d_k) Δ_L ρ_d e_L z := by
      intro z
      unfold vBoxTauL vBoxTauR
      have hnum : dot2D (sliceEdgePt2D z e_L - c_k) (-d_k) - ρ_d =
          -(dot2D (sliceEdgePt2D z e_L - c_k) d_k + ρ_d) := by
        dsimp only [dot2D]; simp only [Prod.fst_neg, Prod.snd_neg]; ring
      have hden : dot2D Δ_L (-d_k) = -(dot2D Δ_L d_k) := by
        dsimp only [dot2D]; simp only [Prod.fst_neg, Prod.snd_neg]; ring
      rw [hnum, hden, neg_div_neg_eq]
    have hPt3DRefl : ∀ z : ℝ,
        vBoxPtL3D v_k d_k ρ_d e_L z = vBoxPtR3D v_k (-d_k) ρ_d e_L z := by
      intro z
      unfold vBoxPtL3D vBoxPtR3D
      change sliceEdgePt3D z e_L - (vBoxTauL c_k d_k Δ_L ρ_d e_L z) • (sliceEdgePt3D z_star e_L - v_k) =
        sliceEdgePt3D z e_L - (vBoxTauR c_k (-d_k) Δ_L ρ_d e_L z) • (sliceEdgePt3D z_star e_L - v_k)
      rw [hTauRefl z]
    have hPt2DRefl : ∀ z : ℝ,
        vBoxPtL2D v_k d_k ρ_d e_L z = vBoxPtR2D v_k (-d_k) ρ_d e_L z := by
      intro z
      unfold vBoxPtL2D vBoxPtR2D
      rw [hPt3DRefl z]

    have hd_abs1 : |d_k.1| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg d_k.2], by nlinarith [sq_nonneg d_k.2]⟩
    have hd_abs2 : |d_k.2| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg d_k.1], by nlinarith [sq_nonneg d_k.1]⟩
    have hL1InOpen : ∀ p : ℝ × ℝ,
        |p.1 - v_k 0| + |p.2 - v_k 1| < ρ_d → p ∈ openRotRect2D c_k d_k n_k ρ_d ρ_n := by
      intro p hl1
      have h1 : |(p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2| ≤ |p.1 - v_k 0| + |p.2 - v_k 1| := by
        dsimp only [c_k]
        calc |(p.1 - v_k 0) * d_k.1 + (p.2 - v_k 1) * d_k.2|
            ≤ |(p.1 - v_k 0) * d_k.1| + |(p.2 - v_k 1) * d_k.2| := abs_add_le _ _
          _ = |p.1 - v_k 0| * |d_k.1| + |p.2 - v_k 1| * |d_k.2| := by rw [abs_mul, abs_mul]
          _ ≤ |p.1 - v_k 0| * 1 + |p.2 - v_k 1| * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hd_abs1 (abs_nonneg _))
                         (mul_le_mul_of_nonneg_left hd_abs2 (abs_nonneg _))
          _ = |p.1 - v_k 0| + |p.2 - v_k 1| := by ring
      have h2 : |(p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2| ≤ |p.1 - v_k 0| + |p.2 - v_k 1| := by
        dsimp only [c_k, n_k]
        calc |(p.1 - v_k 0) * (-d_k.2) + (p.2 - v_k 1) * d_k.1|
            ≤ |(p.1 - v_k 0) * (-d_k.2)| + |(p.2 - v_k 1) * d_k.1| := abs_add_le _ _
          _ = |p.1 - v_k 0| * |d_k.2| + |p.2 - v_k 1| * |d_k.1| := by rw [abs_mul, abs_mul, abs_neg]
          _ ≤ |p.1 - v_k 0| * 1 + |p.2 - v_k 1| * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hd_abs2 (abs_nonneg _))
                         (mul_le_mul_of_nonneg_left hd_abs1 (abs_nonneg _))
          _ = |p.1 - v_k 0| + |p.2 - v_k 1| := by ring
      exact ⟨lt_of_le_of_lt h1 hl1, lt_of_le_of_lt h2 (lt_of_lt_of_le hl1 hρd_le_ρn)⟩

    
    have hEpsExists : ∃ ε_k : ℝ,
        0 < ε_k ∧
        ε_k ≤ (z_star - z_prev) / 4 ∧
        ε_k ≤ (z_next - z_star) / 4 ∧
        ε_k ≤ δ_noninc / 2 ∧
        ε_k ≤ ε_R ∧
        ε_k ≤ ε_L ∧
        (∀ u ∈ down_u, ∀ z : ℝ, |z - z_star| ≤ ε_k →
          (|z - z_star| / |u 2 - z_star|) * (|u 0 - v_k 0| + |u 1 - v_k 1|) < ρ_d) ∧
        (∀ w ∈ up_w, ∀ z : ℝ, |z - z_star| ≤ ε_k →
          (|z - z_star| / |w 2 - z_star|) * (|w 0 - v_k 0| + |w 1 - v_k 1|) < ρ_d) := by
      let fanBound : R3 → ℝ := fun q =>
        ρ_d / (2 * ((|q 0 - v_k 0| + |q 1 - v_k 1|) / |q 2 - z_star| + 1))
      have hFanBoundPos : ∀ q : R3, q 2 ≠ z_star → 0 < fanBound q := by
        intro q hne
        have hpos : 0 < |q 2 - z_star| := abs_pos.mpr (sub_ne_zero.mpr hne)
        have hnn : 0 ≤ (|q 0 - v_k 0| + |q 1 - v_k 1|) / |q 2 - z_star| :=
          div_nonneg (by positivity) (le_of_lt hpos)
        dsimp only [fanBound]
        positivity
      have hFanScale : ∀ (q : R3) (z : ℝ), q 2 ≠ z_star → |z - z_star| ≤ fanBound q →
          (|z - z_star| / |q 2 - z_star|) * (|q 0 - v_k 0| + |q 1 - v_k 1|) < ρ_d := by
        intro q z hne hz_le
        have hpos : 0 < |q 2 - z_star| := abs_pos.mpr (sub_ne_zero.mpr hne)
        let S_q : ℝ := (|q 0 - v_k 0| + |q 1 - v_k 1|) / |q 2 - z_star|
        have hSq_nn : 0 ≤ S_q := div_nonneg (by positivity) (le_of_lt hpos)
        have hden_pos : 0 < 2 * (S_q + 1) := by positivity
        have hden_ne : 2 * (S_q + 1) ≠ 0 := ne_of_gt hden_pos
        have hprod_eq : (|z - z_star| / |q 2 - z_star|) * (|q 0 - v_k 0| + |q 1 - v_k 1|) =
            |z - z_star| * S_q := by dsimp only [S_q]; ring
        have hle_half : |z - z_star| * S_q ≤ ρ_d / 2 := by
          calc |z - z_star| * S_q
              ≤ (ρ_d / (2 * (S_q + 1))) * (S_q + 1) :=
                mul_le_mul hz_le (by linarith) hSq_nn (by positivity)
            _ = ρ_d / 2 := by field_simp [hden_ne]
        rw [hprod_eq]
        linarith
      have hFoldMinPos : ∀ (L : List ℝ) (init : ℝ), 0 < init → (∀ x ∈ L, 0 < x) →
          0 < L.foldr min init := by
        intro L init hinit
        induction L with
        | nil => intro _; exact hinit
        | cons a as ih =>
          intro hall
          simp only [List.foldr_cons]
          exact lt_min (hall a List.mem_cons_self)
            (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)))
      have hFoldMinLe : ∀ (L : List ℝ) (init x : ℝ), x ∈ L → L.foldr min init ≤ x := by
        intro L init x
        induction L with
        | nil => intro hx; cases hx
        | cons a as ih =>
          intro hx
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (ih hmem)
      let bounds : List ℝ :=
        [(z_star - z_prev) / 4, (z_next - z_star) / 4, δ_noninc / 2, ε_R, ε_L] ++
          down_u.map fanBound ++ up_w.map fanBound
      let ε_k : ℝ := bounds.foldr min 1
      have hε_k_pos : 0 < ε_k := by
        apply hFoldMinPos bounds 1 (by norm_num)
        intro x hx
        simp only [bounds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
        rcases hx with ((rfl | rfl | rfl | rfl | rfl) | ⟨u, hu, rfl⟩) | ⟨w, hw, rfl⟩
        · dsimp only [z_star]; linarith
        · dsimp only [z_star]; linarith
        · positivity
        · exact hεR_pos
        · exact hεL_pos
        · exact hFanBoundPos u (ne_of_lt (hdown_z u hu))
        · exact hFanBoundPos w (ne_of_gt (hup_z w hw))
      refine ⟨ε_k, hε_k_pos,
        hFoldMinLe bounds 1 _ (by simp [bounds]),
        hFoldMinLe bounds 1 _ (by simp [bounds]),
        hFoldMinLe bounds 1 _ (by simp [bounds]),
        hFoldMinLe bounds 1 _ (by simp [bounds]),
        hFoldMinLe bounds 1 _ (by simp [bounds]),
        ?_, ?_⟩
      · intro u hu z hz_le
        have hε_u : ε_k ≤ fanBound u :=
          hFoldMinLe bounds 1 (fanBound u)
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩)))
        exact hFanScale u z (ne_of_lt (hdown_z u hu)) (le_trans hz_le hε_u)
      · intro w hw z hz_le
        have hε_w : ε_k ≤ fanBound w :=
          hFoldMinLe bounds 1 (fanBound w)
            (List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩))
        exact hFanScale w z (ne_of_gt (hup_z w hw)) (le_trans hz_le hε_w)

    obtain ⟨ε_k, hε_k_pos, hε_le_prev, hε_le_next, hε_le_δ, hε_le_R, hε_le_L, hFanDown, hFanUp⟩ :=
      hEpsExists

    have hNonincBox : ∀ t ∈ K, v_k ∉ surfTriVerts t →
        ∀ y ∈ surfTriHull t, |y 2 - v_k 2| ≤ ε_k → (y 0, y 1) ∉ rotRect2D c_k d_k n_k ρ_d ρ_n := by
      intro t ht hnv y hy hy_z hy_bk
      have hge : δ_noninc ≤ ‖y - v_k‖ := hδ_sep t ht hnv y hy
      have hxy_sq : (y 0 - v_k 0) ^ 2 + (y 1 - v_k 1) ^ 2 ≤ 2 * (δ_noninc / 4) ^ 2 := by
        have h1 := hBkSq (y 0, y 1) hy_bk
        have h2 : ρ_n ≤ δ_noninc / 4 := by linarith
        nlinarith [le_of_lt hρn_pos]
      have hz_sq : (y 2 - v_k 2) ^ 2 ≤ (δ_noninc / 2) ^ 2 := by
        have h1 : |y 2 - v_k 2| ≤ δ_noninc / 2 := le_trans hy_z hε_le_δ
        nlinarith [sq_abs (y 2 - v_k 2), abs_nonneg (y 2 - v_k 2)]
      have hnorm_sq : ‖y - v_k‖ ^ 2 =
          (y 0 - v_k 0) ^ 2 + (y 1 - v_k 1) ^ 2 + (y 2 - v_k 2) ^ 2 := by
        have hsq : ‖y - v_k‖ ^ 2 = ∑ i : Fin 3, ‖(y - v_k).ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (y - v_k)
        rw [Fin.sum_univ_three] at hsq
        have h0 : ‖(y - v_k).ofLp 0‖ ^ 2 = (y 0 - v_k 0) ^ 2 := by
          simp [Real.norm_eq_abs, sq_abs]
        have h1 : ‖(y - v_k).ofLp 1‖ ^ 2 = (y 1 - v_k 1) ^ 2 := by
          simp [Real.norm_eq_abs, sq_abs]
        have h2 : ‖(y - v_k).ofLp 2‖ ^ 2 = (y 2 - v_k 2) ^ 2 := by
          simp [Real.norm_eq_abs, sq_abs]
        linarith
      nlinarith [norm_nonneg (y - v_k)]

    refine ⟨ρ_d, ρ_n, ε_k, hρd_pos, hρn_pos, hε_k_pos,
      by dsimp only [z_star] at hε_le_prev; linarith,
      by dsimp only [z_star] at hε_le_next; linarith,
      hBkBnd, hNonincBox, ?_⟩

    intro z hz_mem
    have hz_abs : |z - z_star| ≤ ε_k := by
      dsimp only [z_star]
      exact abs_le.mpr ⟨by linarith [hz_mem.1], by linarith [hz_mem.2]⟩
    obtain ⟨hTauR_pos, hAR_hull, hAR_z, hAR_lift, haR_d, haR_n, hOutR⟩ :=
      hWallR z (le_trans hz_abs hε_le_R)
    obtain ⟨hTauL_raw, hAL_raw_hull, hAL_raw_z, hAL_raw_lift, haL_raw_d, haL_raw_n, hOutL_raw⟩ :=
      hWallL_raw z (le_trans hz_abs hε_le_L)

    have hTauL_pos : 0 < vBoxTauL c_k d_k Δ_L ρ_d e_L z := by
      rw [hTauRefl z]; exact hTauL_raw
    have hAL_hull : vBoxPtL3D v_k d_k ρ_d e_L z ∈ convexHull ℝ ({v_k, e_L.1, e_L.2} : Set R3) := by
      rw [hPt3DRefl z]; exact hAL_raw_hull
    have hAL_z : (vBoxPtL3D v_k d_k ρ_d e_L z) 2 = z := by
      rw [hPt3DRefl z]; exact hAL_raw_z
    have hAL_lift : liftPt2D z (vBoxPtL2D v_k d_k ρ_d e_L z) = vBoxPtL3D v_k d_k ρ_d e_L z := by
      rw [hPt2DRefl z, hPt3DRefl z]; exact hAL_raw_lift
    have haL_d : dot2D (vBoxPtL2D v_k d_k ρ_d e_L z - c_k) d_k = -ρ_d := by
      rw [hPt2DRefl z]
      have hneg : dot2D (vBoxPtR2D v_k (-d_k) ρ_d e_L z - c_k) (-d_k) =
          -dot2D (vBoxPtR2D v_k (-d_k) ρ_d e_L z - c_k) d_k := by
        dsimp only [dot2D]; simp only [Prod.fst_neg, Prod.snd_neg]; ring
      linarith
    have haL_n : |dot2D (vBoxPtL2D v_k d_k ρ_d e_L z - c_k) n_k| < ρ_n := by
      rw [hPt2DRefl z]
      have hneg : dot2D (vBoxPtR2D v_k (-d_k) ρ_d e_L z - c_k) (-(-d_k).2, (-d_k).1) =
          -dot2D (vBoxPtR2D v_k (-d_k) ρ_d e_L z - c_k) n_k := by
        dsimp only [dot2D, n_k]; simp only [Prod.fst_neg, Prod.snd_neg]; ring
      have habs : |dot2D (vBoxPtR2D v_k (-d_k) ρ_d e_L z - c_k) (-(-d_k).2, (-d_k).1)| =
          |dot2D (vBoxPtR2D v_k (-d_k) ρ_d e_L z - c_k) n_k| := by
        rw [hneg, abs_neg]
      linarith
    have hOutL : dot2D (sliceEdgePt2D z e_L - c_k) d_k < -ρ_d := by
      have hneg : dot2D (sliceEdgePt2D z e_L - c_k) (-d_k) =
          -dot2D (sliceEdgePt2D z e_L - c_k) d_k := by
        dsimp only [dot2D]; simp only [Prod.fst_neg, Prod.snd_neg]; ring
      linarith

    have hDownInOpen : z < v_k 2 →
        ∀ u ∈ down_u, sliceEdgePt2D z (u, v_k) ∈ openRotRect2D c_k d_k n_k ρ_d ρ_n := by
      intro _ u hu
      have hu_lt : u 2 < z_star := hdown_z u hu
      have hdu_ne : z_star - u 2 ≠ 0 := by linarith
      have hne' : u 2 - z_star ≠ 0 := by linarith
      apply hL1InOpen
      have h0 : (sliceEdgePt2D z (u, v_k)).1 - v_k 0 =
          (-(z - z_star) / -(u 2 - z_star)) * (u 0 - v_k 0) := by
        change (u 0 + ((z - u 2) / (z_star - u 2)) * (v_k 0 - u 0)) - v_k 0 =
          (-(z - z_star) / -(u 2 - z_star)) * (u 0 - v_k 0)
        rw [neg_div_neg_eq]
        field_simp [hdu_ne, hne']; ring
      have h1 : (sliceEdgePt2D z (u, v_k)).2 - v_k 1 =
          (-(z - z_star) / -(u 2 - z_star)) * (u 1 - v_k 1) := by
        change (u 1 + ((z - u 2) / (z_star - u 2)) * (v_k 1 - u 1)) - v_k 1 =
          (-(z - z_star) / -(u 2 - z_star)) * (u 1 - v_k 1)
        rw [neg_div_neg_eq]
        field_simp [hdu_ne, hne']; ring
      have hl1_eq : |(sliceEdgePt2D z (u, v_k)).1 - v_k 0| + |(sliceEdgePt2D z (u, v_k)).2 - v_k 1| =
          (|z - z_star| / |u 2 - z_star|) * (|u 0 - v_k 0| + |u 1 - v_k 1|) := by
        rw [h0, h1, neg_div_neg_eq, abs_mul, abs_mul, abs_div, ← mul_add]
      rw [hl1_eq]
      exact hFanDown u hu z hz_abs

    have hUpInOpen : v_k 2 < z →
        ∀ w ∈ up_w, sliceEdgePt2D z (v_k, w) ∈ openRotRect2D c_k d_k n_k ρ_d ρ_n := by
      intro _ w hw
      apply hL1InOpen
      have h0 : (sliceEdgePt2D z (v_k, w)).1 - v_k 0 =
          ((z - z_star) / (w 2 - z_star)) * (w 0 - v_k 0) := by
        change (v_k 0 + ((z - z_star) / (w 2 - z_star)) * (w 0 - v_k 0)) - v_k 0 =
          ((z - z_star) / (w 2 - z_star)) * (w 0 - v_k 0)
        ring
      have h1 : (sliceEdgePt2D z (v_k, w)).2 - v_k 1 =
          ((z - z_star) / (w 2 - z_star)) * (w 1 - v_k 1) := by
        change (v_k 1 + ((z - z_star) / (w 2 - z_star)) * (w 1 - v_k 1)) - v_k 1 =
          ((z - z_star) / (w 2 - z_star)) * (w 1 - v_k 1)
        ring
      have hl1_eq : |(sliceEdgePt2D z (v_k, w)).1 - v_k 0| + |(sliceEdgePt2D z (v_k, w)).2 - v_k 1| =
          (|z - z_star| / |w 2 - z_star|) * (|w 0 - v_k 0| + |w 1 - v_k 1|) := by
        rw [h0, h1, abs_mul, abs_mul, abs_div, ← mul_add]
      rw [hl1_eq]
      exact hFanUp w hw z hz_abs

    exact ⟨hTauL_pos, hTauR_pos, hAL_hull, hAR_hull, hAL_z, hAR_z, hAL_lift, hAR_lift,
      haL_d, haL_n, haR_d, haR_n, hOutL, hOutR, hDownInOpen, hUpInOpen⟩

  obtain ⟨ρ_d, ρ_n, ε_k, hρd_pos, hρn_pos, hε_k_pos, hz_prev_ε, hz_next_ε,
    hBkBnd, hNonincBox, hBoxZ⟩ := hStage3

  exact ⟨d_k, ρ_d, ρ_n, ε_k,
    hR₀, hε_k_pos, hu_lo, hu_hi, hz_prev_ε, hz_next_ε,
    hd_unit, hρd_pos, hρn_pos, hBkBnd,
    hdown_len, hup_len, he_ne, hrot_lo, hrot_hi,
    hClo', hChi', hTrichot,
    hDown0Eq, hDownLastEq, hUp0Eq, hUpLastEq,
    hDownZLe, hUpZGe, hExtBounds,
    ht_L_ex, ht_R_ex,
    hDownFan, hUpFan, hStarClass,
    hNonincBox, hdR_pos, hdL_neg, hBoxZ⟩


theorem simple_poly_rot_head_subdiv_and_prefix_chain : (∀ (L : List (ℝ × ℝ)) (u : ℕ),
      IsSimplePoly2D L → IsSimplePoly2D (rotList2D L u)) ∧
    (∀ (P : List (ℝ × ℝ)) (m : ℝ × ℝ),
      IsSimplePoly2D P →
      (∀ h0 : 0 < P.length, ∀ hL : P.length - 1 < P.length,
        m ∈ openSegment ℝ (P[P.length - 1]'hL) (P[0]'h0)) →
      IsSimplePoly2D (m :: P) ∧ polyEdgeSet2D (m :: P) = polyEdgeSet2D P) ∧
    (∀ (γ β Q : List (ℝ × ℝ)),
      2 ≤ γ.length → 3 ≤ β.length →
      (∀ hγL : γ.length - 1 < γ.length, ∀ hβ0 : 0 < β.length,
        β[0]'hβ0 = γ[γ.length - 1]'hγL) →
      Q = γ.dropLast ++ β.dropLast →
      IsSimplePoly2D Q →
      ∀ i j : Fin (γ.length - 1),
        let s_i := segment ℝ (γ[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
          (γ[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))
        let s_j := segment ℝ (γ[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
          (γ[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))
        γ[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) ≠
          γ[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∧
        (i.val + 1 = j.val →
          s_i ∩ s_j = {γ[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _))}) ∧
        (i.val + 1 < j.val → Disjoint s_i s_j)) :=
by
  have hGetIdxEq : ∀ (A : List (ℝ × ℝ)) {a b : ℕ} (ha : a < A.length) (hb : b < A.length),
      a = b → A[a]'ha = A[b]'hb := by
    intro A a b ha hb hab
    subst hab
    rfl
  refine ⟨?_, ?_, ?_⟩
  · 
    intro L u hSimp
    rcases le_or_gt L.length u with hle | hu
    · have hEq : rotList2D L u = L := by
        simp [rotList2D, List.drop_of_length_le hle, List.take_of_length_le hle]
      rwa [hEq]
    · rcases hSimp with ⟨hLen3, hNe, hAdj, hDisj⟩
      have hM_pos : 0 < L.length := by omega
      have hLen' : (rotList2D L u).length = L.length := by
        simp only [rotList2D, List.length_append, List.length_drop, List.length_take]
        omega
      have hModL' : ∀ n : ℕ, n % (rotList2D L u).length = n % L.length :=
        fun n => by rw [hLen']
      have hGet' : ∀ (k : ℕ) (hk' : k < (rotList2D L u).length),
          (rotList2D L u)[k]'hk' = L[(k + u) % L.length]'(Nat.mod_lt _ hM_pos) := by
        intro k hk'
        have hk : k < L.length := by omega
        dsimp only [rotList2D] at hk' ⊢
        by_cases hku : k < (L.drop u).length
        · rw [List.getElem_append_left hku, List.getElem_drop]
          apply hGetIdxEq L
          have hku' : k + u < L.length := by simp only [List.length_drop] at hku; omega
          rw [Nat.mod_eq_of_lt hku']
          omega
        · have hge : (L.drop u).length ≤ k := Nat.le_of_not_lt hku
          rw [List.getElem_append_right hge, List.getElem_take]
          apply hGetIdxEq L
          have hge' : L.length ≤ k + u := by simp only [List.length_drop] at hge; omega
          have hsub_lt : k + u - L.length < L.length := by omega
          rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt hsub_lt]
          simp only [List.length_drop]
          omega
      have hShiftMod : ∀ k r : ℕ,
          ((k + r) % (rotList2D L u).length + u) % L.length =
            ((k + u) % L.length + r) % L.length := by
        intro k r
        rw [hModL', Nat.mod_add_mod, show k + r + u = (k + u) + r by omega, ← Nat.mod_add_mod]
      have hGetMod' : ∀ (k r : ℕ)
          (hkr : (k + r) % (rotList2D L u).length < (rotList2D L u).length),
          (rotList2D L u)[(k + r) % (rotList2D L u).length]'hkr =
            L[((k + u) % L.length + r) % L.length]'(Nat.mod_lt _ hM_pos) := by
        intro k r hkr
        rw [hGet' ((k + r) % (rotList2D L u).length) hkr]
        exact hGetIdxEq L _ _ (hShiftMod k r)
      have hShiftInj : ∀ {a b : ℕ}, a < L.length → b < L.length →
          (a + u) % L.length = (b + u) % L.length → a = b := by
        intro a b ha hb heq
        have hInv : ∀ {c : ℕ}, c < L.length →
            ((c + u) % L.length + (L.length - u)) % L.length = c := by
          intro c hc
          rw [Nat.mod_add_mod, show c + u + (L.length - u) = c + L.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hc]
        calc a = ((a + u) % L.length + (L.length - u)) % L.length := (hInv ha).symm
          _ = ((b + u) % L.length + (L.length - u)) % L.length := by rw [heq]
          _ = b := hInv hb
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i'
        let i : Fin L.length := ⟨(i'.val + u) % L.length, Nat.mod_lt _ hM_pos⟩
        rw [hGet' i'.val i'.isLt, hGetMod' i'.val 1 _]
        exact hNe i
      · intro i'
        let i : Fin L.length := ⟨(i'.val + u) % L.length, Nat.mod_lt _ hM_pos⟩
        rw [hGet' i'.val i'.isLt, hGetMod' i'.val 1 _, hGetMod' i'.val 2 _]
        exact hAdj i
      · intro i' j' hne hn1 hn2
        let i : Fin L.length := ⟨(i'.val + u) % L.length, Nat.mod_lt _ hM_pos⟩
        let j : Fin L.length := ⟨(j'.val + u) % L.length, Nat.mod_lt _ hM_pos⟩
        rw [hGet' i'.val i'.isLt, hGetMod' i'.val 1 _,
            hGet' j'.val j'.isLt, hGetMod' j'.val 1 _]
        apply hDisj i j
        · intro hij
          exact hne (hShiftInj (by omega) (by omega) hij)
        · intro hij1
          have h1 : ((i'.val + 1) % (rotList2D L u).length + u) % L.length =
              (j'.val + u) % L.length :=
            (hShiftMod i'.val 1).trans hij1
          have hlt1 : (i'.val + 1) % (rotList2D L u).length < L.length := by
            rw [hModL']
            exact Nat.mod_lt _ hM_pos
          exact hn1 (hShiftInj hlt1 (by omega) h1)
        · intro hji1
          have h2 : ((j'.val + 1) % (rotList2D L u).length + u) % L.length =
              (i'.val + u) % L.length :=
            (hShiftMod j'.val 1).trans hji1
          have hlt2 : (j'.val + 1) % (rotList2D L u).length < L.length := by
            rw [hModL']
            exact Nat.mod_lt _ hM_pos
          exact hn2 (hShiftInj hlt2 (by omega) h2)
  · 
    intro P m hSimpP hm_hyp
    rcases hSimpP with ⟨hM3, hNeP, hAdjP, hDisjP⟩
    have h0 : 0 < P.length := by omega
    have hL : P.length - 1 < P.length := by omega
    let a : ℝ × ℝ := P[P.length - 1]'hL
    let b : ℝ × ℝ := P[0]'h0
    have hLastMod0 : (P.length - 1 + 1) % P.length = 0 := by
      rw [show P.length - 1 + 1 = P.length by omega, Nat.mod_self]
    have hab : a ≠ b := by
      have h := hNeP ⟨P.length - 1, hL⟩
      dsimp only at h
      rw [hGetIdxEq P _ h0 hLastMod0] at h
      exact h
    have hd_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hm : m ∈ openSegment ℝ a b := hm_hyp h0 hL
    rw [openSegment_eq_image'] at hm
    rcases hm with ⟨lam, ⟨hlam0, hlam1⟩, hlam_eq⟩
    let Φ : ℝ → ℝ × ℝ := fun τ => a + τ • (b - a)
    have hΦ0 : Φ 0 = a := by simp [Φ]
    have hΦlam : Φ lam = m := hlam_eq
    have hΦ1 : Φ 1 = b := by simp [Φ]
    have hΦ_inj : Function.Injective Φ := by
      intro τ₁ τ₂ hEq
      dsimp only [Φ] at hEq
      have hsmul : (τ₁ - τ₂) • (b - a) = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact add_left_cancel hEq
      rcases smul_eq_zero.mp hsmul with hdiff | hd0
      · linarith
      · exact False.elim (hd_ne hd0)
    have hSeg_ab : segment ℝ a b = Φ '' Set.Icc 0 1 := segment_eq_image' ℝ a b
    have hSeg_am : segment ℝ a m = Φ '' Set.Icc 0 lam := by
      rw [segment_eq_image' ℝ a m]
      apply Set.Subset.antisymm
      · rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
        refine ⟨s * lam, ⟨mul_nonneg hs0 (le_of_lt hlam0), ?_⟩, ?_⟩
        · nlinarith
        · ext <;> simp [Φ, ← hlam_eq] <;> ring
      · rintro _ ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩
        have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
        refine ⟨τ / lam, ⟨div_nonneg hτ0 (le_of_lt hlam0), (div_le_one hlam0).mpr hτ1⟩, ?_⟩
        ext <;> simp [Φ, ← hlam_eq] <;> field_simp [hlam_ne]
    have hSeg_mb : segment ℝ m b = Φ '' Set.Icc lam 1 := by
      rw [segment_eq_image' ℝ m b]
      apply Set.Subset.antisymm
      · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine ⟨lam + t * (1 - lam), ⟨?_, ?_⟩, ?_⟩
        · nlinarith
        · nlinarith
        · ext <;> simp [Φ, ← hlam_eq] <;> ring
      · rintro _ ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩
        have h1lam_pos : 0 < 1 - lam := by linarith
        have h1lam_ne : 1 - lam ≠ 0 := ne_of_gt h1lam_pos
        refine ⟨(τ - lam) / (1 - lam),
          ⟨div_nonneg (by linarith) (le_of_lt h1lam_pos),
           (div_le_one h1lam_pos).mpr (by linarith)⟩, ?_⟩
        ext <;> simp [Φ, ← hlam_eq] <;> field_simp [h1lam_ne] <;> ring
    have hma : m ≠ a := by
      intro heq
      have h := hΦ_inj (by rw [hΦlam, hΦ0, heq] : Φ lam = Φ 0)
      linarith
    have hmb : m ≠ b := by
      intro heq
      have h := hΦ_inj (by rw [hΦlam, hΦ1, heq] : Φ lam = Φ 1)
      linarith
    have hUnion : segment ℝ a m ∪ segment ℝ m b = segment ℝ a b := by
      rw [hSeg_am, hSeg_mb, hSeg_ab, ← Set.image_union,
          Set.Icc_union_Icc_eq_Icc (le_of_lt hlam0) (le_of_lt hlam1)]
    have hInter : segment ℝ a m ∩ segment ℝ m b = {m} := by
      rw [hSeg_am, hSeg_mb, ← Set.image_inter hΦ_inj,
          Set.Icc_inter_Icc_eq_singleton (le_of_lt hlam0) (le_of_lt hlam1),
          Set.image_singleton, hΦlam]
    have ha_not_mb : a ∉ segment ℝ m b := by
      rw [hSeg_mb]
      rintro ⟨τ, ⟨hτ0, _⟩, hEq⟩
      have h0eq : τ = 0 := hΦ_inj (by rw [hEq, hΦ0])
      linarith
    have hb_not_am : b ∉ segment ℝ a m := by
      rw [hSeg_am]
      rintro ⟨τ, ⟨_, hτ1⟩, hEq⟩
      have h1eq : τ = 1 := hΦ_inj (by rw [hEq, hΦ1])
      linarith
    let E : ∀ k : ℕ, k < P.length → Set (ℝ × ℝ) := fun k hk =>
      segment ℝ (P[k]'hk) (P[(k + 1) % P.length]'(Nat.mod_lt _ h0))
    let E' : ∀ k' : ℕ, k' < (m :: P).length → Set (ℝ × ℝ) := fun k' hk' =>
      segment ℝ ((m :: P)[k']'hk')
        ((m :: P)[(k' + 1) % (m :: P).length]'(Nat.mod_lt _ (by simp)))
    have hE_idxEq : ∀ {x y : ℕ} (hx : x < P.length) (hy : y < P.length),
        x = y → E x hx = E y hy := by
      intro x y hx hy hxy
      subst hxy
      rfl
    have hE'_idxEq : ∀ {x y : ℕ} (hx : x < (m :: P).length) (hy : y < (m :: P).length),
        x = y → E' x hx = E' y hy := by
      intro x y hx hy hxy
      subst hxy
      rfl
    have hE_last : E (P.length - 1) hL = segment ℝ a b := by
      dsimp only [E, a, b]
      congr 1
      exact hGetIdxEq P _ h0 hLastMod0
    have hE'_zero : ∀ hk' : 0 < (m :: P).length, E' 0 hk' = segment ℝ m b := by
      intro hk'
      dsimp only [E', b]
      have hmod1 : (0 + 1) % (m :: P).length = 1 :=
        Nat.mod_eq_of_lt (by simp; omega)
      rw [hGetIdxEq (m :: P) _ (by simp; omega) hmod1]
      simp
    have hE'_mid : ∀ (r : ℕ) (hr : r < P.length - 1) (hk' : r + 1 < (m :: P).length),
        E' (r + 1) hk' = E r (by omega) := by
      intro r hr hk'
      dsimp only [E', E]
      have hmod_cons : (r + 1 + 1) % (m :: P).length = r + 2 :=
        Nat.mod_eq_of_lt (by simp; omega)
      have hmod_P : (r + 1) % P.length = r + 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hGetIdxEq (m :: P) _ (by simp; omega) hmod_cons,
          hGetIdxEq P _ (by omega) hmod_P]
      simp
    have hE'_last : ∀ hk' : P.length < (m :: P).length,
        E' P.length hk' = segment ℝ a m := by
      intro hk'
      dsimp only [E', a]
      have hmod0 : (P.length + 1) % (m :: P).length = 0 := by
        rw [show (m :: P).length = P.length + 1 from rfl, Nat.mod_self]
      have hcons_last : (m :: P)[P.length]'hk' = P[P.length - 1]'hL := by
        rw [hGetIdxEq (m :: P) hk' (by simp; omega) (show P.length = (P.length - 1) + 1 by omega)]
        simp
      rw [hcons_last, hGetIdxEq (m :: P) _ (by simp) hmod0]
      simp
    have hEdgeSetEq : polyEdgeSet2D (m :: P) = polyEdgeSet2D P := by
      ext x
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨i', hx⟩
        change x ∈ E' i'.val i'.isLt at hx
        by_cases hi0 : i'.val = 0
        · rw [hE'_idxEq i'.isLt (by simp) hi0, hE'_zero] at hx
          refine ⟨⟨P.length - 1, hL⟩, ?_⟩
          change x ∈ E (P.length - 1) hL
          rw [hE_last, ← hUnion]
          exact Or.inr hx
        · by_cases hiL : i'.val = P.length
          · rw [hE'_idxEq i'.isLt (by simp) hiL, hE'_last] at hx
            refine ⟨⟨P.length - 1, hL⟩, ?_⟩
            change x ∈ E (P.length - 1) hL
            rw [hE_last, ← hUnion]
            exact Or.inl hx
          · have hi'_lt : i'.val < P.length + 1 := i'.isLt
            have hlt : i'.val < P.length := by omega
            have hr : i'.val - 1 < P.length - 1 := by omega
            have hEqIdx : i'.val = (i'.val - 1) + 1 := by omega
            rw [hE'_idxEq i'.isLt (by simp only [List.length_cons]; omega) hEqIdx,
                hE'_mid (i'.val - 1) hr] at hx
            exact ⟨⟨i'.val - 1, by omega⟩, hx⟩
      · rintro ⟨i, hx⟩
        change x ∈ E i.val i.isLt at hx
        by_cases hi : i.val < P.length - 1
        · refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ?_⟩
          change x ∈ E' (i.val + 1) _
          rw [hE'_mid i.val hi]
          exact hx
        · have hi_eq : i.val = P.length - 1 := by omega
          rw [hE_idxEq i.isLt hL hi_eq, hE_last, ← hUnion] at hx
          rcases hx with hx_am | hx_mb
          · refine ⟨⟨P.length, by simp⟩, ?_⟩
            change x ∈ E' P.length _
            rwa [hE'_last]
          · refine ⟨⟨0, by simp⟩, ?_⟩
            change x ∈ E' 0 _
            rwa [hE'_zero]
    have hAdjP_E : ∀ (r : ℕ) (hr : r < P.length),
        E r hr ∩ E ((r + 1) % P.length) (Nat.mod_lt _ h0) ⊆
          {P[(r + 1) % P.length]'(Nat.mod_lt _ h0)} := by
      intro r hr
      have hEq2 : E ((r + 1) % P.length) (Nat.mod_lt _ h0) =
          segment ℝ (P[(r + 1) % P.length]'(Nat.mod_lt _ h0))
            (P[(r + 2) % P.length]'(Nat.mod_lt _ h0)) := by
        dsimp only [E]
        congr 1
        exact hGetIdxEq P _ _ (Nat.mod_add_mod (r + 1) P.length 1)
      rw [hEq2]
      exact hAdjP ⟨r, hr⟩
    have hSeg2_E' : ∀ i' : Fin (m :: P).length,
        segment ℝ
          ((m :: P)[(i'.val + 1) % (m :: P).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)))
          ((m :: P)[(i'.val + 2) % (m :: P).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt))) =
        E' ((i'.val + 1) % (m :: P).length) (Nat.mod_lt _ (by simp)) := by
      intro i'
      dsimp only [E']
      congr 1
      exact hGetIdxEq (m :: P) _ _ (Nat.mod_add_mod (i'.val + 1) (m :: P).length 1).symm
    refine ⟨⟨by simp; omega, ?_, ?_, ?_⟩, hEdgeSetEq⟩
    · 
      intro i'
      have hi'_lt : i'.val < P.length + 1 := i'.isLt
      by_cases hi0 : i'.val = 0
      · have hmod1 : (i'.val + 1) % (m :: P).length = 1 := by
          rw [hi0]
          exact Nat.mod_eq_of_lt (by simp; omega)
        rw [hGetIdxEq (m :: P) i'.isLt (by simp) hi0,
            hGetIdxEq (m :: P) _ (by simp; omega) hmod1]
        simpa [b] using hmb
      · by_cases hiL : i'.val = P.length
        · have hmod0 : (i'.val + 1) % (m :: P).length = 0 := by
            rw [hiL, show (m :: P).length = P.length + 1 from rfl, Nat.mod_self]
          have hcons_last : (m :: P)[i'.val]'i'.isLt = a := by
            rw [hGetIdxEq (m :: P) i'.isLt (by simp; omega)
                (show i'.val = (P.length - 1) + 1 by omega)]
            simp [a]
          rw [hcons_last, hGetIdxEq (m :: P) _ (by simp) hmod0]
          simpa using hma.symm
        · have hr : i'.val - 1 < P.length - 1 := by omega
          have hEq1 : i'.val = (i'.val - 1) + 1 := by omega
          have hmod_cons : (i'.val + 1) % (m :: P).length = (i'.val - 1) + 2 := by
            rw [show i'.val + 1 = (i'.val - 1) + 2 by omega]
            exact Nat.mod_eq_of_lt (by simp; omega)
          have hmod_P : ((i'.val - 1) + 1) % P.length = (i'.val - 1) + 1 :=
            Nat.mod_eq_of_lt (by omega)
          rw [hGetIdxEq (m :: P) i'.isLt (by simp; omega) hEq1,
              hGetIdxEq (m :: P) _ (by simp; omega) hmod_cons]
          simp only [List.getElem_cons_succ]
          have hP := hNeP ⟨i'.val - 1, by omega⟩
          dsimp only at hP
          rwa [hGetIdxEq P _ (by omega) hmod_P] at hP
    · 
      intro i'
      rw [hSeg2_E']
      change E' i'.val i'.isLt ∩ E' ((i'.val + 1) % (m :: P).length) _ ⊆ _
      have hi'_lt : i'.val < P.length + 1 := i'.isLt
      by_cases hi0 : i'.val = 0
      · have hmod1 : (i'.val + 1) % (m :: P).length = 1 := by
          rw [hi0]
          exact Nat.mod_eq_of_lt (by simp; omega)
        rw [hE'_idxEq i'.isLt (by simp) hi0, hE'_zero,
            hE'_idxEq _ (by simp; omega) hmod1,
            hE'_mid 0 (by omega),
            hGetIdxEq (m :: P) _ (by simp; omega) hmod1]
        simp only [List.getElem_cons_succ]
        intro p hp
        have hp' : p ∈ E (P.length - 1) hL ∩ E 0 h0 := by
          refine ⟨?_, hp.2⟩
          rw [hE_last, ← hUnion]
          exact Or.inr hp.1
        have hSub := hAdjP_E (P.length - 1) hL
        rw [hE_idxEq _ h0 hLastMod0, hGetIdxEq P _ h0 hLastMod0] at hSub
        exact hSub hp'
      · by_cases hiL : i'.val = P.length
        · have hmod0 : (i'.val + 1) % (m :: P).length = 0 := by
            rw [hiL, show (m :: P).length = P.length + 1 from rfl, Nat.mod_self]
          rw [hE'_idxEq i'.isLt (by simp) hiL, hE'_last,
              hE'_idxEq _ (by simp) hmod0, hE'_zero,
              hGetIdxEq (m :: P) _ (by simp) hmod0, hInter]
          simp
        · by_cases hiLm1 : i'.val = P.length - 1
          · have hmodL : (i'.val + 1) % (m :: P).length = P.length := by
              rw [hiLm1, show P.length - 1 + 1 = P.length by omega]
              exact Nat.mod_eq_of_lt (by simp)
            have hEqIdx : i'.val = (P.length - 2) + 1 := by omega
            have hModPm2 : (P.length - 2 + 1) % P.length = P.length - 1 := by
              rw [show P.length - 2 + 1 = P.length - 1 by omega]
              exact Nat.mod_eq_of_lt hL
            rw [hE'_idxEq i'.isLt (by simp; omega) hEqIdx,
                hE'_mid (P.length - 2) (by omega),
                hE'_idxEq _ (by simp) hmodL, hE'_last,
                hGetIdxEq (m :: P) _ (by simp; omega)
                  (hmodL.trans (show P.length = (P.length - 1) + 1 by omega))]
            simp only [List.getElem_cons_succ]
            intro p hp
            have hp' : p ∈ E (P.length - 2) (by omega) ∩ E (P.length - 1) hL := by
              refine ⟨hp.1, ?_⟩
              rw [hE_last, ← hUnion]
              exact Or.inl hp.2
            have hSub := hAdjP_E (P.length - 2) (by omega)
            rw [hE_idxEq _ hL hModPm2, hGetIdxEq P _ hL hModPm2] at hSub
            exact hSub hp'
          · let r : ℕ := i'.val - 1
            have hr_lt : r < P.length - 2 := by dsimp [r]; omega
            have hEq1 : i'.val = r + 1 := by dsimp [r]; omega
            have hmod2 : (i'.val + 1) % (m :: P).length = (r + 1) + 1 := by
              rw [show i'.val + 1 = r + 2 by dsimp [r]; omega]
              exact Nat.mod_eq_of_lt (by simp; omega)
            have hModPr : (r + 1) % P.length = r + 1 :=
              Nat.mod_eq_of_lt (by omega)
            rw [hE'_idxEq i'.isLt (by simp; omega) hEq1,
                hE'_mid r (by omega),
                hE'_idxEq _ (by simp; omega) hmod2,
                hE'_mid (r + 1) (by omega),
                hGetIdxEq (m :: P) _ (by simp; omega) hmod2]
            simp only [List.getElem_cons_succ]
            have hSub := hAdjP_E r (by omega)
            rw [hE_idxEq _ (by omega) hModPr, hGetIdxEq P _ (by omega) hModPr] at hSub
            exact hSub
    · 
      let π : ℕ → ℕ := fun k' => if k' = 0 ∨ k' = P.length then P.length - 1 else k' - 1
      have hπ_pos : ∀ {k' : ℕ}, (k' = 0 ∨ k' = P.length) → π k' = P.length - 1 := by
        intro k' hk'
        simp [π, hk']
      have hπ_neg : ∀ {k' : ℕ}, ¬ (k' = 0 ∨ k' = P.length) → π k' = k' - 1 := by
        intro k' hk'
        simp [π, hk']
      have hπ_lt : ∀ k' : ℕ, k' < (m :: P).length → π k' < P.length := by
        intro k' hk'
        dsimp only [π]
        split_ifs <;> simp at hk' <;> omega
      have hE'_sub_E : ∀ (k' : ℕ) (hk' : k' < (m :: P).length),
          E' k' hk' ⊆ E (π k') (hπ_lt k' hk') := by
        intro k' hk'
        by_cases hk0 : k' = 0
        · have hπ0 : π k' = P.length - 1 := hπ_pos (Or.inl hk0)
          rw [hE'_idxEq hk' (by simp) hk0, hE'_zero, hE_idxEq _ hL hπ0, hE_last, ← hUnion]
          exact Set.subset_union_right
        · by_cases hkL : k' = P.length
          · have hπL : π k' = P.length - 1 := hπ_pos (Or.inr hkL)
            rw [hE'_idxEq hk' (by simp) hkL, hE'_last, hE_idxEq _ hL hπL, hE_last, ← hUnion]
            exact Set.subset_union_left
          · have hπm : π k' = k' - 1 := hπ_neg (by tauto)
            have hlt : k' < P.length := by simp at hk'; omega
            have hEq : k' = (k' - 1) + 1 := by omega
            rw [hE'_idxEq hk' (by simp; omega) hEq, hE'_mid (k' - 1) (by omega),
                hE_idxEq _ (by omega) hπm]
      have hDisj_M_1 : Disjoint (E' P.length (by simp)) (E' 1 (by simp; omega)) := by
        rw [hE'_last, hE'_mid 0 (by omega), Set.disjoint_left]
        intro p hp_am hp_0
        have hp_inter : p ∈ E (P.length - 1) hL ∩ E 0 h0 := by
          refine ⟨?_, hp_0⟩
          rw [hE_last, ← hUnion]
          exact Or.inl hp_am
        have hSub := hAdjP_E (P.length - 1) hL
        rw [hE_idxEq _ h0 hLastMod0, hGetIdxEq P _ h0 hLastMod0] at hSub
        have hp_eq : p = b := hSub hp_inter
        rw [hp_eq] at hp_am
        exact hb_not_am hp_am
      have hDisj_Mm1_0 : Disjoint
          (E' (P.length - 1) (by simp only [List.length_cons]; omega))
          (E' 0 (by simp)) := by
        have hEqIdx : P.length - 1 = (P.length - 2) + 1 := by omega
        have hModPm2 : (P.length - 2 + 1) % P.length = P.length - 1 := by
          rw [show P.length - 2 + 1 = P.length - 1 by omega]
          exact Nat.mod_eq_of_lt hL
        rw [hE'_idxEq _ (by simp only [List.length_cons]; omega) hEqIdx,
            hE'_mid (P.length - 2) (by omega),
            hE'_zero, Set.disjoint_left]
        intro p hp_m2 hp_mb
        have hp_inter : p ∈ E (P.length - 2) (by omega) ∩ E (P.length - 1) hL := by
          refine ⟨hp_m2, ?_⟩
          rw [hE_last, ← hUnion]
          exact Or.inr hp_mb
        have hSub := hAdjP_E (P.length - 2) (by omega)
        rw [hE_idxEq _ hL hModPm2, hGetIdxEq P _ hL hModPm2] at hSub
        have hp_eq : p = a := hSub hp_inter
        rw [hp_eq] at hp_mb
        exact ha_not_mb hp_mb
      have hAdjProj : ∀ {u' v' : ℕ}, u' < (m :: P).length → v' < (m :: P).length →
          (u' + 1) % (m :: P).length ≠ v' →
          (π u' + 1) % P.length = π v' →
          (u' = P.length ∧ v' = 1) ∨ (u' = P.length - 1 ∧ v' = 0) := by
        intro u' v' hu' hv' huv_n1 hmod
        have hu_lt : u' < P.length + 1 := hu'
        have hv_lt : v' < P.length + 1 := hv'
        by_cases hu0 : u' = 0
        · exfalso
          have hπu : π u' = P.length - 1 := hπ_pos (Or.inl hu0)
          rw [hπu, hLastMod0] at hmod
          have hv_mid : ¬ (v' = 0 ∨ v' = P.length) := by
            intro hvm
            have hπv : π v' = P.length - 1 := hπ_pos hvm
            omega
          have hπv : π v' = v' - 1 := hπ_neg hv_mid
          have hv1 : v' = 1 := by omega
          apply huv_n1
          rw [hu0, hv1]
          exact Nat.mod_eq_of_lt (by simp; omega)
        · by_cases huL : u' = P.length
          · left
            have hπu : π u' = P.length - 1 := hπ_pos (Or.inr huL)
            rw [hπu, hLastMod0] at hmod
            have hv_mid : ¬ (v' = 0 ∨ v' = P.length) := by
              intro hvm
              have hπv : π v' = P.length - 1 := hπ_pos hvm
              omega
            have hπv : π v' = v' - 1 := hπ_neg hv_mid
            exact ⟨huL, by omega⟩
          · by_cases huLm1 : u' = P.length - 1
            · right
              have hπu : π u' = P.length - 2 := by
                have hneg : ¬ (u' = 0 ∨ u' = P.length) := by omega
                rw [hπ_neg hneg]
                omega
              rw [hπu, show P.length - 2 + 1 = P.length - 1 by omega,
                  Nat.mod_eq_of_lt hL] at hmod
              by_cases hv_end : v' = 0 ∨ v' = P.length
              · rcases hv_end with hv0 | hvL
                · exact ⟨huLm1, hv0⟩
                · exfalso
                  apply huv_n1
                  rw [huLm1, hvL, show P.length - 1 + 1 = P.length by omega]
                  exact Nat.mod_eq_of_lt (by simp)
              · exfalso
                have hπv : π v' = v' - 1 := hπ_neg hv_end
                omega
            · exfalso
              have hπu : π u' = u' - 1 := hπ_neg (by omega)
              have hu_le : u' ≤ P.length - 2 := by omega
              rw [hπu, show u' - 1 + 1 = u' by omega, Nat.mod_eq_of_lt (by omega)] at hmod
              have hv_mid : ¬ (v' = 0 ∨ v' = P.length) := by
                intro hvm
                have hπv : π v' = P.length - 1 := hπ_pos hvm
                omega
              have hπv : π v' = v' - 1 := hπ_neg hv_mid
              have hv_eq : v' = u' + 1 := by omega
              apply huv_n1
              rw [hv_eq]
              exact Nat.mod_eq_of_lt (by simp; omega)
      intro i' j' hne hn1 hn2
      change Disjoint (E' i'.val i'.isLt) (E' j'.val j'.isLt)
      have hπ_ne : π i'.val ≠ π j'.val := by
        intro hπ_eq
        have hi_lt : i'.val < P.length + 1 := i'.isLt
        have hj_lt : j'.val < P.length + 1 := j'.isLt
        by_cases hi_end : i'.val = 0 ∨ i'.val = P.length
        · have hπi : π i'.val = P.length - 1 := hπ_pos hi_end
          by_cases hj_end : j'.val = 0 ∨ j'.val = P.length
          · rcases hi_end with hi0 | hiL <;> rcases hj_end with hj0 | hjL
            · exact hne (hi0.trans hj0.symm)
            · apply hn2
              rw [hjL, hi0, show (m :: P).length = P.length + 1 from rfl, Nat.mod_self]
            · apply hn1
              rw [hiL, hj0, show (m :: P).length = P.length + 1 from rfl, Nat.mod_self]
            · exact hne (hiL.trans hjL.symm)
          · have hπj : π j'.val = j'.val - 1 := hπ_neg hj_end
            omega
        · have hπi : π i'.val = i'.val - 1 := hπ_neg hi_end
          by_cases hj_end : j'.val = 0 ∨ j'.val = P.length
          · have hπj : π j'.val = P.length - 1 := hπ_pos hj_end
            omega
          · have hπj : π j'.val = j'.val - 1 := hπ_neg hj_end
            exact hne (by omega)
      by_cases h1 : (π i'.val + 1) % P.length = π j'.val
      · rcases hAdjProj i'.isLt j'.isLt hn1 h1 with ⟨hiL, hj1⟩ | ⟨hiLm1, hj0⟩
        · rw [hE'_idxEq i'.isLt (by simp) hiL,
              hE'_idxEq j'.isLt (by simp only [List.length_cons]; omega) hj1]
          exact hDisj_M_1
        · rw [hE'_idxEq i'.isLt (by simp only [List.length_cons]; omega) hiLm1,
              hE'_idxEq j'.isLt (by simp) hj0]
          exact hDisj_Mm1_0
      · by_cases h2 : (π j'.val + 1) % P.length = π i'.val
        · rcases hAdjProj j'.isLt i'.isLt hn2 h2 with ⟨hjL, hi1⟩ | ⟨hjLm1, hi0⟩
          · rw [hE'_idxEq i'.isLt (by simp only [List.length_cons]; omega) hi1,
                hE'_idxEq j'.isLt (by simp) hjL]
            exact hDisj_M_1.symm
          · rw [hE'_idxEq i'.isLt (by simp) hi0,
                hE'_idxEq j'.isLt (by simp only [List.length_cons]; omega) hjLm1]
            exact hDisj_Mm1_0.symm
        · exact Disjoint.mono (hE'_sub_E i'.val i'.isLt) (hE'_sub_E j'.val j'.isLt)
            (hDisjP ⟨π i'.val, hπ_lt i'.val i'.isLt⟩ ⟨π j'.val, hπ_lt j'.val j'.isLt⟩
              hπ_ne h1 h2)
  · 
    intro γ β Q hγ2 hβ3 hBridge hQ hSimpQ i j
    subst hQ
    rcases hSimpQ with ⟨_, hNeQ, hAdjQ, hDisjQ⟩
    have hLenQ : (γ.dropLast ++ β.dropLast).length = (γ.length - 1) + (β.length - 1) := by
      rw [List.length_append, List.length_dropLast, List.length_dropLast]
    have hQ_gt : γ.length < (γ.dropLast ++ β.dropLast).length := by omega
    have hQ_eq_γ : ∀ (k : ℕ) (hk : k < γ.length)
        (hkQ : k < (γ.dropLast ++ β.dropLast).length),
        (γ.dropLast ++ β.dropLast)[k]'hkQ = γ[k]'hk := by
      intro k hk hkQ
      by_cases hk_dl : k < γ.dropLast.length
      · rw [List.getElem_append_left hk_dl, List.getElem_dropLast]
      · have hle : γ.dropLast.length ≤ k := Nat.le_of_not_lt hk_dl
        rw [List.getElem_append_right hle, List.getElem_dropLast]
        have hk_last : k = γ.length - 1 := by
          simp only [List.length_dropLast] at hk_dl
          omega
        have hsub0 : k - γ.dropLast.length = 0 := by
          simp only [List.length_dropLast]
          omega
        rw [hGetIdxEq β _ (by omega) hsub0, hBridge (by omega) (by omega)]
        exact hGetIdxEq γ _ hk hk_last.symm
    let iQ : Fin (γ.dropLast ++ β.dropLast).length := ⟨i.val, by omega⟩
    let jQ : Fin (γ.dropLast ++ β.dropLast).length := ⟨j.val, by omega⟩
    have hi1_mod : (iQ.val + 1) % (γ.dropLast ++ β.dropLast).length = i.val + 1 :=
      Nat.mod_eq_of_lt (by dsimp [iQ]; omega)
    have hj1_mod : (jQ.val + 1) % (γ.dropLast ++ β.dropLast).length = j.val + 1 :=
      Nat.mod_eq_of_lt (by dsimp [jQ]; omega)
    have hi0_eq : (γ.dropLast ++ β.dropLast)[iQ.val]'iQ.isLt =
        γ[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) :=
      hQ_eq_γ i.val _ iQ.isLt
    have hi1_eq : (γ.dropLast ++ β.dropLast)[(iQ.val + 1) % (γ.dropLast ++ β.dropLast).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
        γ[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) := by
      rw [hGetIdxEq (γ.dropLast ++ β.dropLast) _ (by omega) hi1_mod]
      exact hQ_eq_γ (i.val + 1) _ _
    have hj0_eq : (γ.dropLast ++ β.dropLast)[jQ.val]'jQ.isLt =
        γ[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)) :=
      hQ_eq_γ j.val _ jQ.isLt
    have hj1_eq : (γ.dropLast ++ β.dropLast)[(jQ.val + 1) % (γ.dropLast ++ β.dropLast).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt jQ.isLt)) =
        γ[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt) := by
      rw [hGetIdxEq (γ.dropLast ++ β.dropLast) _ (by omega) hj1_mod]
      exact hQ_eq_γ (j.val + 1) _ _
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · have hNe_i := hNeQ iQ
      rwa [hi0_eq, hi1_eq] at hNe_i
    · intro hij
      have hi2_mod : (iQ.val + 2) % (γ.dropLast ++ β.dropLast).length = j.val + 1 := by
        rw [show iQ.val + 2 = j.val + 1 by dsimp [iQ]; omega]
        exact Nat.mod_eq_of_lt (by omega)
      have hi2_eq :
          (γ.dropLast ++ β.dropLast)[(iQ.val + 2) % (γ.dropLast ++ β.dropLast).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
          γ[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt) := by
        rw [hGetIdxEq (γ.dropLast ++ β.dropLast) _ (by omega) hi2_mod]
        exact hQ_eq_γ (j.val + 1) _ _
      have hij_γ : γ[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) =
          γ[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)) :=
        hGetIdxEq γ _ _ hij
      apply Set.Subset.antisymm
      · have hSub := hAdjQ iQ
        rw [hi0_eq, hi1_eq, hi2_eq] at hSub
        rw [hij_γ] at hSub ⊢
        exact hSub
      · rw [Set.singleton_subset_iff]
        refine ⟨?_, left_mem_segment ℝ _ _⟩
        rw [← hij_γ]
        exact right_mem_segment ℝ _ _
    · intro hij
      have hDisj_ij := hDisjQ iQ jQ (by dsimp [iQ, jQ]; omega)
        (by rw [hi1_mod]; dsimp [jQ]; omega)
        (by rw [hj1_mod]; dsimp [iQ]; omega)
      rwa [hi0_eq, hi1_eq, hj0_eq, hj1_eq] at hDisj_ij


theorem subdivided_slice_polygons_and_outer_slab_flows : ∀ (K : List (R3 × R3 × R3)) (R₀ z_prev z_next : ℝ) (v_k : R3)
      (C_lo C_hi : List (R3 × R3)) (u_lo u_hi : ℕ)
      (e_L e_R : R3 × R3) (down_u up_w : List R3) (ext_rest : List (R3 × R3))
      (d_k : ℝ × ℝ) (ρ_d ρ_n ε_k : ℝ),
      LocalVertexBoxSpec K R₀ z_prev z_next v_k C_lo C_hi u_lo u_hi
        e_L e_R down_u up_w ext_rest d_k ρ_d ρ_n ε_k →
      (∀ (z_lo z_hi a b : ℝ) (C : List (R3 × R3)),
        StradEdgeCycleAt K z_lo z_hi C →
        z_lo < a → a < b → b < z_hi →
        ValidSlabPolygonFlow (surfCarrier K) R₀ a b
          (C.map (sliceEdgePt2D a)) (C.map (sliceEdgePt2D b))) →
      (∀ (L : List (ℝ × ℝ)) (u : ℕ), polyEdgeSet2D (rotList2D L u) = polyEdgeSet2D L) →
      (∀ (L : List (ℝ × ℝ)) (u : ℕ), IsSimplePoly2D L → IsSimplePoly2D (rotList2D L u)) →
      (∀ (P : List (ℝ × ℝ)) (m : ℝ × ℝ),
        IsSimplePoly2D P →
        (∀ h0 : 0 < P.length, ∀ hL : P.length - 1 < P.length,
          m ∈ openSegment ℝ (P[P.length - 1]'hL) (P[0]'h0)) →
        IsSimplePoly2D (m :: P) ∧ polyEdgeSet2D (m :: P) = polyEdgeSet2D P) →
      (∀ z ∈ Set.Ico (v_k 2 - ε_k) (v_k 2),
        let γ := vBoxGammaLo v_k d_k ρ_d e_L e_R down_u z
        let Q := vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest z
        IsSimplePoly2D Q ∧
        polyEdgeSet2D Q = polyEdgeSet2D (C_lo.map (sliceEdgePt2D z)) ∧
        polyChainSet2D γ \ {vBoxPtL2D v_k d_k ρ_d e_L z, vBoxPtR2D v_k d_k ρ_d e_R z} ⊆
          openRotRect2D (v_k 0, v_k 1) d_k (-d_k.2, d_k.1) ρ_d ρ_n) ∧
      (∀ z ∈ Set.Ioc (v_k 2) (v_k 2 + ε_k),
        let γ := vBoxGammaHi v_k d_k ρ_d e_L e_R up_w z
        let Q := vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest z
        IsSimplePoly2D Q ∧
        polyEdgeSet2D Q = polyEdgeSet2D (C_hi.map (sliceEdgePt2D z)) ∧
        polyChainSet2D γ \ {vBoxPtL2D v_k d_k ρ_d e_L z, vBoxPtR2D v_k d_k ρ_d e_R z} ⊆
          openRotRect2D (v_k 0, v_k 1) d_k (-d_k.2, d_k.1) ρ_d ρ_n) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) ε_k, ∀ ε₁ ∈ Set.Ioo (0 : ℝ) ε,
        ValidSlabPolygonFlow (surfCarrier K) R₀ (v_k 2 - ε) (v_k 2 - ε₁)
          (vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest (v_k 2 - ε))
          (vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest (v_k 2 - ε₁)) ∧
        ValidSlabPolygonFlow (surfCarrier K) R₀ (v_k 2 + ε₁) (v_k 2 + ε)
          (vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest (v_k 2 + ε₁))
          (vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest (v_k 2 + ε))) :=
by
  intro K R₀ z_prev z_next v_k C_lo C_hi u_lo u_hi e_L e_R down_u up_w ext_rest d_k ρ_d ρ_n ε_k
    hSpec hSlabBuilder hRotEdge hRotSimp hHeadSubdiv
  let c_k : ℝ × ℝ := (v_k 0, v_k 1)
  let n_k : ℝ × ℝ := (-d_k.2, d_k.1)
  let B_k : Set (ℝ × ℝ) := rotRect2D c_k d_k n_k ρ_d ρ_n
  let B_k_open : Set (ℝ × ℝ) := openRotRect2D c_k d_k n_k ρ_d ρ_n
  let C_lo' : List (R3 × R3) := rotEdgeList C_lo u_lo
  let C_hi' : List (R3 × R3) := rotEdgeList C_hi u_hi
  let Δ_L : ℝ × ℝ := sliceEdgePt2D (v_k 2) e_L - c_k
  let Δ_R : ℝ × ℝ := sliceEdgePt2D (v_k 2) e_R - c_k
  rcases hSpec with
    ⟨hR₀, hε_k, _hu_lo, _hu_hi, hz_prev_gap, hz_next_gap, _hd_unit, hρ_d, hρ_n, hBk_bnd,
     hdown_len, hup_len, _he_ne, hClo'_eq, hChi'_eq, hClo', hChi', _hTrich,
     hdown0, hdownL, hup0, hupL, _hdown_z, _hup_z, hext_z,
     _ht_L, _ht_R, _hdown_tri, _hup_tri, _hvk_star, _hvk_nonstar,
     hΔR_pos, hΔL_neg, hBoxZ⟩
  have heR_mem : e_R ∈ [e_R] ++ ext_rest ++ [e_L] := by simp
  have heL_mem : e_L ∈ [e_R] ++ ext_rest ++ [e_L] := by simp
  have heR1_lt : e_R.1 2 < v_k 2 := by linarith [(hext_z e_R heR_mem).1, hz_prev_gap, hε_k]
  have heR2_gt : v_k 2 < e_R.2 2 := by linarith [(hext_z e_R heR_mem).2, hz_next_gap, hε_k]
  have heL1_lt : e_L.1 2 < v_k 2 := by linarith [(hext_z e_L heL_mem).1, hz_prev_gap, hε_k]
  have heL2_gt : v_k 2 < e_L.2 2 := by linarith [(hext_z e_L heL_mem).2, hz_next_gap, hε_k]

  
  have hGetFull : ∀ {L₁ L₂ : List (ℝ × ℝ)} {i₁ i₂ : ℕ}
      (hL : L₁ = L₂) (hi : i₁ = i₂) (h₁ : i₁ < L₁.length) (h₂ : i₂ < L₂.length),
      L₁[i₁]'h₁ = L₂[i₂]'h₂ := by
    intro L₁ L₂ i₁ i₂ hL hi h₁ h₂
    subst hL; subst hi; rfl
  have hGetSplitPt : ∀ (L A B : List (ℝ × ℝ)) (x : ℝ × ℝ) (idx : ℕ) (h : idx < L.length),
      L = A ++ (x :: B) → idx = A.length → L[idx]'h = x := by
    intro L A B x idx h hL hidx
    rw [hGetFull hL hidx h (by simp)]
    rw [List.getElem_append_right le_rfl]
    simp
  have hGetSplitBlock : ∀ (L A M B : List (ℝ × ℝ)) (k idx : ℕ)
      (hk : k < M.length) (h : idx < L.length),
      L = A ++ (M ++ B) → idx = A.length + k → L[idx]'h = M[k]'hk := by
    intro L A M B k idx hk h hL hidx
    rw [hGetFull hL hidx h (by simp; omega)]
    rw [List.getElem_append_right (by omega)]
    rw [hGetFull rfl (show A.length + k - A.length = k by omega) _ (by simp; omega)]
    exact List.getElem_append_left hk
  have hRotAppend : ∀ (A B : List (ℝ × ℝ)) (k : ℕ),
      A.length = k → rotList2D (A ++ B) k = B ++ A := by
    intro A B k hk
    unfold rotList2D
    rw [List.drop_left' hk, List.take_left' hk]
  have hRotEdgeMap : ∀ (C : List (R3 × R3)) (u : ℕ) (z : ℝ),
      (rotEdgeList C u).map (sliceEdgePt2D z) = rotList2D (C.map (sliceEdgePt2D z)) u := by
    intro C u z
    unfold rotEdgeList rotList2D
    rw [List.map_append, List.map_drop, List.map_take]
  have hPosRatio : ∀ {v₁ v₂ w : ℝ × ℝ} {c₁ c₂ : ℝ},
      0 < c₁ → 0 < c₂ → v₁ = c₁ • w → v₂ = c₂ • w →
      ∃ κ : ℝ, 0 < κ ∧ v₂ = κ • v₁ := by
    intro v₁ v₂ w c₁ c₂ hc₁ hc₂ h₁ h₂
    exact ⟨c₂ / c₁, div_pos hc₂ hc₁, by
      rw [h₁, h₂, smul_smul, div_mul_cancel₀ _ (ne_of_gt hc₁)]⟩

  
  have hSlice3D_apply : ∀ (z : ℝ) (e : R3 × R3) (i : Fin 3),
      (sliceEdgePt3D z e) i = e.1 i + ((z - e.1 2) / (e.2 2 - e.1 2)) * (e.2 i - e.1 i) := by
    intro z e i
    simp [sliceEdgePt3D, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hPtR2D_eq : ∀ z : ℝ,
      vBoxPtR2D v_k d_k ρ_d e_R z =
        sliceEdgePt2D z e_R - (vBoxTauR c_k d_k Δ_R ρ_d e_R z) • Δ_R := by
    intro z
    apply Prod.ext <;>
      simp [vBoxPtR2D, vBoxPtR3D, sliceEdgePt2D, c_k, Δ_R,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hPtL2D_eq : ∀ z : ℝ,
      vBoxPtL2D v_k d_k ρ_d e_L z =
        sliceEdgePt2D z e_L - (vBoxTauL c_k d_k Δ_L ρ_d e_L z) • Δ_L := by
    intro z
    apply Prod.ext <;>
      simp [vBoxPtL2D, vBoxPtL3D, sliceEdgePt2D, c_k, Δ_L,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hSlice2D_lerp : ∀ (z₁ z₂ θ : ℝ) (e : R3 × R3),
      (1 - θ) • sliceEdgePt2D z₁ e + θ • sliceEdgePt2D z₂ e =
        sliceEdgePt2D ((1 - θ) * z₁ + θ * z₂) e := by
    intro z₁ z₂ θ e
    apply Prod.ext <;> {
      simp only [sliceEdgePt2D, hSlice3D_apply, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, smul_eq_mul, div_eq_mul_inv]
      ring
    }
  have hTauR_lerp : ∀ (z₁ z₂ θ : ℝ),
      (1 - θ) * vBoxTauR c_k d_k Δ_R ρ_d e_R z₁ + θ * vBoxTauR c_k d_k Δ_R ρ_d e_R z₂ =
        vBoxTauR c_k d_k Δ_R ρ_d e_R ((1 - θ) * z₁ + θ * z₂) := by
    intro z₁ z₂ θ
    unfold vBoxTauR
    rw [← hSlice2D_lerp z₁ z₂ θ e_R]
    dsimp only [dot2D]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv]
    ring
  have hTauL_lerp : ∀ (z₁ z₂ θ : ℝ),
      (1 - θ) * vBoxTauL c_k d_k Δ_L ρ_d e_L z₁ + θ * vBoxTauL c_k d_k Δ_L ρ_d e_L z₂ =
        vBoxTauL c_k d_k Δ_L ρ_d e_L ((1 - θ) * z₁ + θ * z₂) := by
    intro z₁ z₂ θ
    unfold vBoxTauL
    rw [← hSlice2D_lerp z₁ z₂ θ e_L]
    dsimp only [dot2D]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv]
    ring
  have hPtR2D_lerp : ∀ (z₁ z₂ θ : ℝ),
      (1 - θ) • vBoxPtR2D v_k d_k ρ_d e_R z₁ + θ • vBoxPtR2D v_k d_k ρ_d e_R z₂ =
        vBoxPtR2D v_k d_k ρ_d e_R ((1 - θ) * z₁ + θ * z₂) := by
    intro z₁ z₂ θ
    rw [hPtR2D_eq, hPtR2D_eq, hPtR2D_eq, ← hSlice2D_lerp z₁ z₂ θ e_R, ← hTauR_lerp z₁ z₂ θ]
    ext <;> simp [smul_eq_mul] <;> ring
  have hPtL2D_lerp : ∀ (z₁ z₂ θ : ℝ),
      (1 - θ) • vBoxPtL2D v_k d_k ρ_d e_L z₁ + θ • vBoxPtL2D v_k d_k ρ_d e_L z₂ =
        vBoxPtL2D v_k d_k ρ_d e_L ((1 - θ) * z₁ + θ * z₂) := by
    intro z₁ z₂ θ
    rw [hPtL2D_eq, hPtL2D_eq, hPtL2D_eq, ← hSlice2D_lerp z₁ z₂ θ e_L, ← hTauL_lerp z₁ z₂ θ]
    ext <;> simp [smul_eq_mul] <;> ring
  have hQlo_eq : ∀ z : ℝ,
      vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest z =
        [vBoxPtL2D v_k d_k ρ_d e_L z] ++ down_u.map (fun u => sliceEdgePt2D z (u, v_k)) ++
        [vBoxPtR2D v_k d_k ρ_d e_R z, sliceEdgePt2D z e_R] ++
        ext_rest.map (sliceEdgePt2D z) ++ [sliceEdgePt2D z e_L] := by
    intro z
    unfold vBoxQlo vBoxGammaLo vBoxBeta
    rw [List.dropLast_concat, List.dropLast_concat]
    simp only [List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append]
  have hQhi_eq : ∀ z : ℝ,
      vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest z =
        [vBoxPtL2D v_k d_k ρ_d e_L z] ++ up_w.map (fun w => sliceEdgePt2D z (v_k, w)) ++
        [vBoxPtR2D v_k d_k ρ_d e_R z, sliceEdgePt2D z e_R] ++
        ext_rest.map (sliceEdgePt2D z) ++ [sliceEdgePt2D z e_L] := by
    intro z
    unfold vBoxQhi vBoxGammaHi vBoxBeta
    rw [List.dropLast_concat, List.dropLast_concat]
    simp only [List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append]
  have hLerpMapEdges : ∀ (L : List (R3 × R3)) (z₁ z₂ θ : ℝ),
      lerpChain2D (L.map (sliceEdgePt2D z₁)) (L.map (sliceEdgePt2D z₂)) θ =
        L.map (sliceEdgePt2D ((1 - θ) * z₁ + θ * z₂)) := by
    intro L z₁ z₂ θ
    induction L with
    | nil => rfl
    | cons e es ih =>
      unfold lerpChain2D at ih ⊢
      simp only [List.map_cons, List.zipWith_cons_cons, hSlice2D_lerp, ih]
  have hLerpMapVerts : ∀ (L : List R3) (f : R3 → R3 × R3) (z₁ z₂ θ : ℝ),
      lerpChain2D (L.map (fun x => sliceEdgePt2D z₁ (f x)))
          (L.map (fun x => sliceEdgePt2D z₂ (f x))) θ =
        L.map (fun x => sliceEdgePt2D ((1 - θ) * z₁ + θ * z₂) (f x)) := by
    intro L f z₁ z₂ θ
    induction L with
    | nil => rfl
    | cons x xs ih =>
      unfold lerpChain2D at ih ⊢
      simp only [List.map_cons, List.zipWith_cons_cons, hSlice2D_lerp, ih]
  have hLerpQlo : ∀ (z₁ z₂ θ : ℝ),
      lerpChain2D (vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest z₁)
          (vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest z₂) θ =
        vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest ((1 - θ) * z₁ + θ * z₂) := by
    intro z₁ z₂ θ
    rw [hQlo_eq z₁, hQlo_eq z₂, hQlo_eq ((1 - θ) * z₁ + θ * z₂)]
    unfold lerpChain2D
    rw [List.zipWith_append (by simp), List.zipWith_append (by simp),
        List.zipWith_append (by simp), List.zipWith_append (by simp)]
    have hF := hLerpMapVerts down_u (fun u => (u, v_k)) z₁ z₂ θ
    have hE := hLerpMapEdges ext_rest z₁ z₂ θ
    unfold lerpChain2D at hF hE
    rw [hF, hE]
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right,
      hPtL2D_lerp, hPtR2D_lerp, hSlice2D_lerp]
  have hLerpQhi : ∀ (z₁ z₂ θ : ℝ),
      lerpChain2D (vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest z₁)
          (vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest z₂) θ =
        vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest ((1 - θ) * z₁ + θ * z₂) := by
    intro z₁ z₂ θ
    rw [hQhi_eq z₁, hQhi_eq z₂, hQhi_eq ((1 - θ) * z₁ + θ * z₂)]
    unfold lerpChain2D
    rw [List.zipWith_append (by simp), List.zipWith_append (by simp),
        List.zipWith_append (by simp), List.zipWith_append (by simp)]
    have hF := hLerpMapVerts up_w (fun w => (v_k, w)) z₁ z₂ θ
    have hE := hLerpMapEdges ext_rest z₁ z₂ θ
    unfold lerpChain2D at hF hE
    rw [hF, hE]
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right,
      hPtL2D_lerp, hPtR2D_lerp, hSlice2D_lerp]

  
  have hRayEnds : ∀ z : ℝ,
      vBoxPtL2D v_k d_k ρ_d e_L z - sliceEdgePt2D z e_L =
        (vBoxTauL c_k d_k Δ_L ρ_d e_L z) • (-Δ_L) ∧
      sliceEdgePt2D z e_R - vBoxPtR2D v_k d_k ρ_d e_R z =
        (vBoxTauR c_k d_k Δ_R ρ_d e_R z) • Δ_R := by
    intro z
    rw [hPtL2D_eq z, hPtR2D_eq z]
    constructor <;> (ext <;> simp [smul_eq_mul])
  have hChordLo : ∀ (z : ℝ) (e : R3 × R3),
      e.1 2 < v_k 2 → v_k 2 < e.2 2 →
      sliceEdgePt2D z e - sliceEdgePt2D z (e.1, v_k) =
        ((z - e.1 2) / (v_k 2 - e.1 2)) • (sliceEdgePt2D (v_k 2) e - c_k) := by
    intro z e he1 he2
    have h_uv : v_k 2 - e.1 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt he1)
    have h_ew : e.2 2 - e.1 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans he1 he2))
    apply Prod.ext <;> {
      simp only [sliceEdgePt2D, hSlice3D_apply, c_k,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [h_uv, h_ew]
      ring
    }
  have hChordHi : ∀ (z : ℝ) (e : R3 × R3),
      e.1 2 < v_k 2 → v_k 2 < e.2 2 →
      sliceEdgePt2D z e - sliceEdgePt2D z (v_k, e.2) =
        ((e.2 2 - z) / (e.2 2 - v_k 2)) • (sliceEdgePt2D (v_k 2) e - c_k) := by
    intro z e he1 he2
    have h_vw : e.2 2 - v_k 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt he2)
    have h_ew : e.2 2 - e.1 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans he1 he2))
    apply Prod.ext <;> {
      simp only [sliceEdgePt2D, hSlice3D_apply, c_k,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [h_vw, h_ew]
      ring
    }
  have hBoxExitRay : ∀ (z : ℝ) (pL pR : ℝ × ℝ) (μL μR : ℝ),
      z ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) →
      pL ∈ B_k_open → pR ∈ B_k_open →
      sliceEdgePt2D z e_L - pL = μL • Δ_L →
      sliceEdgePt2D z e_R - pR = μR • Δ_R →
      (∃ η_L : ℝ, 0 < η_L ∧ pL - vBoxPtL2D v_k d_k ρ_d e_L z = η_L • (-Δ_L)) ∧
      (∃ η_R : ℝ, 0 < η_R ∧ vBoxPtR2D v_k d_k ρ_d e_R z - pR = η_R • Δ_R) ∧
      vBoxPtL2D v_k d_k ρ_d e_L z ∈ openSegment ℝ (sliceEdgePt2D z e_L) pL ∧
      vBoxPtR2D v_k d_k ρ_d e_R z ∈ openSegment ℝ pR (sliceEdgePt2D z e_R) := by
    intro z pL pR μL μR hz hpL hpR hqLpL hqRpR
    rcases hBoxZ z hz with
      ⟨hτL_pos, hτR_pos, _, _, _, _, _, _, haL_d, _, haR_d, _, _, _, _, _⟩
    obtain ⟨haLqL, hqRaR⟩ := hRayEnds z
    let aL := vBoxPtL2D v_k d_k ρ_d e_L z
    let aR := vBoxPtR2D v_k d_k ρ_d e_R z
    let qL := sliceEdgePt2D z e_L
    let qR := sliceEdgePt2D z e_R
    let τL := vBoxTauL c_k d_k Δ_L ρ_d e_L z
    let τR := vBoxTauR c_k d_k Δ_R ρ_d e_R z
    let ηL : ℝ := μL - τL
    let ηR : ℝ := μR - τR
    have hpLaL : pL - aL = ηL • (-Δ_L) := by
      calc pL - aL = -(qL - pL) - (aL - qL) := by abel
        _ = -(μL • Δ_L) - τL • (-Δ_L) := by rw [hqLpL, haLqL]
        _ = ηL • (-Δ_L) := by ext <;> simp [ηL, smul_eq_mul] <;> ring
    have haRpR : aR - pR = ηR • Δ_R := by
      calc aR - pR = (qR - pR) - (qR - aR) := by abel
        _ = μR • Δ_R - τR • Δ_R := by rw [hqRpR, hqRaR]
        _ = ηR • Δ_R := by ext <;> simp [ηR, smul_eq_mul] <;> ring
    have hdot_L : ηL * (-dot2D Δ_L d_k) = dot2D (pL - c_k) d_k + ρ_d := by
      calc ηL * (-dot2D Δ_L d_k)
          = dot2D (ηL • (-Δ_L)) d_k := by dsimp [dot2D]; ring
        _ = dot2D (pL - aL) d_k := by rw [← hpLaL]
        _ = dot2D (pL - c_k) d_k - dot2D (aL - c_k) d_k := by dsimp [dot2D]; ring
        _ = dot2D (pL - c_k) d_k + ρ_d := by rw [haL_d]; ring
    have hpL_lo : -ρ_d < dot2D (pL - c_k) d_k := (abs_lt.mp hpL.1).1
    have hηL_pos : 0 < ηL := by nlinarith [hdot_L, hpL_lo, hΔL_neg]
    have hdot_R : ηR * dot2D Δ_R d_k = ρ_d - dot2D (pR - c_k) d_k := by
      calc ηR * dot2D Δ_R d_k
          = dot2D (ηR • Δ_R) d_k := by dsimp [dot2D]; ring
        _ = dot2D (aR - pR) d_k := by rw [← haRpR]
        _ = dot2D (aR - c_k) d_k - dot2D (pR - c_k) d_k := by dsimp [dot2D]; ring
        _ = ρ_d - dot2D (pR - c_k) d_k := by rw [haR_d]
    have hpR_hi : dot2D (pR - c_k) d_k < ρ_d := (abs_lt.mp hpR.1).2
    have hηR_pos : 0 < ηR := by nlinarith [hdot_R, hpR_hi, hΔR_pos]
    have hμL_pos : 0 < μL := by dsimp only [ηL] at hηL_pos; linarith
    have hμL_ne : μL ≠ 0 := ne_of_gt hμL_pos
    have hμR_pos : 0 < μR := by dsimp only [ηR] at hηR_pos; linarith
    have hμR_ne : μR ≠ 0 := ne_of_gt hμR_pos
    refine ⟨⟨ηL, hηL_pos, hpLaL⟩, ⟨ηR, hηR_pos, haRpR⟩, ?_, ?_⟩
    · have hpL_eq : pL = qL - μL • Δ_L := by
        calc pL = qL - (qL - pL) := by abel
          _ = qL - μL • Δ_L := by rw [hqLpL]
      have haL_eq : aL = qL + τL • (-Δ_L) := by
        calc aL = qL + (aL - qL) := by abel
          _ = qL + τL • (-Δ_L) := by rw [haLqL]
      refine ⟨ηL / μL, τL / μL, div_pos hηL_pos hμL_pos, div_pos hτL_pos hμL_pos,
        by dsimp only [ηL]; field_simp [hμL_ne]; ring, ?_⟩
      change (ηL / μL) • qL + (τL / μL) • pL = aL
      rw [hpL_eq, haL_eq]
      ext <;> {
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, smul_eq_mul]
        dsimp only [ηL]
        field_simp [hμL_ne]
        ring
      }
    · have hqR_eq : qR = pR + μR • Δ_R := by
        calc qR = pR + (qR - pR) := by abel
          _ = pR + μR • Δ_R := by rw [hqRpR]
      have haR_eq : aR = pR + ηR • Δ_R := by
        calc aR = pR + (aR - pR) := by abel
          _ = pR + ηR • Δ_R := by rw [haRpR]
      refine ⟨τR / μR, ηR / μR, div_pos hτR_pos hμR_pos, div_pos hηR_pos hμR_pos,
        by dsimp only [ηR]; field_simp [hμR_ne]; ring, ?_⟩
      change (τR / μR) • pR + (ηR / μR) • qR = aR
      rw [hqR_eq, haR_eq]
      ext <;> {
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        dsimp only [ηR]
        field_simp [hμR_ne]
        ring
      }

  
  have hSubdivSimpEdge : ∀ (aL aR qL qR : ℝ × ℝ) (F E : List (ℝ × ℝ)) (hF : 1 ≤ F.length),
      IsSimplePoly2D ([qL] ++ F ++ [qR] ++ E) →
      aR ∈ openSegment ℝ (F[F.length - 1]'(by omega)) qR →
      aL ∈ openSegment ℝ qL (F[0]'(by omega)) →
      IsSimplePoly2D ([aL] ++ F ++ [aR, qR] ++ E ++ [qL]) ∧
      polyEdgeSet2D ([aL] ++ F ++ [aR, qR] ++ E ++ [qL]) =
        polyEdgeSet2D ([qL] ++ F ++ [qR] ++ E) := by
    intro aL aR qL qR F E hF hSimpP haR_seg haL_seg
    let P := [qL] ++ F ++ [qR] ++ E
    let P₁ := rotList2D P (1 + F.length)
    have hP_regroup : P = ([qL] ++ F) ++ ([qR] ++ E) := by simp [P, List.append_assoc]
    have hP₁_eq : P₁ = ([qR] ++ E ++ [qL]) ++ F := by
      dsimp only [P₁]
      rw [hP_regroup, hRotAppend ([qL] ++ F) ([qR] ++ E) (1 + F.length) (by simp; omega)]
      simp [List.append_assoc]
    have hSimpP₁ : IsSimplePoly2D P₁ := hRotSimp P (1 + F.length) hSimpP
    have hEdgeP₁ : polyEdgeSet2D P₁ = polyEdgeSet2D P := hRotEdge P (1 + F.length)
    have hSub₁ : IsSimplePoly2D (aR :: P₁) ∧ polyEdgeSet2D (aR :: P₁) = polyEdgeSet2D P₁ := by
      refine hHeadSubdiv P₁ aR hSimpP₁ (fun h0 hL => ?_)
      have hFirst : P₁[0]'h0 = qR :=
        hGetSplitPt P₁ [] (E ++ [qL] ++ F) qR 0 h0
          (by rw [hP₁_eq]; simp [List.append_assoc]) rfl
      have hLast : P₁[P₁.length - 1]'hL = F[F.length - 1]'(by omega) :=
        hGetSplitBlock P₁ ([qR] ++ E ++ [qL]) F [] (F.length - 1) (P₁.length - 1) (by omega) hL
          (by rw [hP₁_eq]; simp [List.append_assoc])
          (by rw [hP₁_eq]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      rw [hLast, hFirst]
      exact haR_seg
    let P₂ := aR :: P₁
    let P₃ := rotList2D P₂ (3 + E.length)
    have hP₂_regroup : P₂ = ([aR, qR] ++ E ++ [qL]) ++ F := by
      dsimp only [P₂]; rw [hP₁_eq]; simp [List.append_assoc]
    have hP₃_eq : P₃ = F ++ [aR, qR] ++ E ++ [qL] := by
      dsimp only [P₃]
      rw [hP₂_regroup, hRotAppend ([aR, qR] ++ E ++ [qL]) F (3 + E.length) (by simp; omega)]
      simp [List.append_assoc]
    have hSimpP₃ : IsSimplePoly2D P₃ := hRotSimp P₂ (3 + E.length) hSub₁.1
    have hEdgeP₃ : polyEdgeSet2D P₃ = polyEdgeSet2D P₂ := hRotEdge P₂ (3 + E.length)
    have hSub₂ : IsSimplePoly2D (aL :: P₃) ∧ polyEdgeSet2D (aL :: P₃) = polyEdgeSet2D P₃ := by
      refine hHeadSubdiv P₃ aL hSimpP₃ (fun h0 hL => ?_)
      have hFirst : P₃[0]'h0 = F[0]'(by omega) :=
        hGetSplitBlock P₃ [] F ([aR, qR] ++ E ++ [qL]) 0 0 (by omega) h0
          (by rw [hP₃_eq]; simp [List.append_assoc]) rfl
      have hLast : P₃[P₃.length - 1]'hL = qL :=
        hGetSplitPt P₃ (F ++ [aR, qR] ++ E) [] qL (P₃.length - 1) hL
          hP₃_eq
          (by rw [hP₃_eq]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      rw [hLast, hFirst]
      exact haL_seg
    have hQ_final : aL :: P₃ = [aL] ++ F ++ [aR, qR] ++ E ++ [qL] := by
      rw [hP₃_eq]; simp [List.append_assoc]
    rw [← hQ_final]
    exact ⟨hSub₂.1, hSub₂.2.trans (hEdgeP₃.trans (hSub₁.2.trans hEdgeP₁))⟩

  have hOpenRectChain : ∀ (aL aR : ℝ × ℝ) (F : List (ℝ × ℝ)),
      1 ≤ F.length →
      dot2D (aL - c_k) d_k = -ρ_d → |dot2D (aL - c_k) n_k| < ρ_n →
      dot2D (aR - c_k) d_k = ρ_d → |dot2D (aR - c_k) n_k| < ρ_n →
      (∀ p ∈ F, p ∈ B_k_open) →
      polyChainSet2D ([aL] ++ F ++ [aR]) \ {aL, aR} ⊆ B_k_open := by
    intro aL aR F hF haL_d haL_n haR_d haR_n hF_in p ⟨hp_chain, hp_not⟩
    have hp_ne_aL : p ≠ aL := fun h => hp_not (by simp [h])
    have hp_ne_aR : p ≠ aR := fun h => hp_not (by simp [h])
    let γ := [aL] ++ F ++ [aR]
    change p ∈ polyChainSet2D γ at hp_chain
    simp only [polyChainSet2D, Set.mem_iUnion] at hp_chain
    rcases hp_chain with ⟨i, hp_seg⟩
    rw [segment_eq_image ℝ] at hp_seg
    rcases hp_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hDotComb : ∀ (u w v : ℝ × ℝ),
        dot2D (((1 - θ) • u + θ • w) - c_k) v =
          (1 - θ) * dot2D (u - c_k) v + θ * dot2D (w - c_k) v := by
      intro u w v; dsimp [dot2D]; ring
    have hAbsCombStrict : ∀ {α β B : ℝ},
        |α| < B → |β| < B → |(1 - θ) * α + θ * β| < B := by
      intro α β B hα hβ
      rcases abs_lt.mp hα with ⟨hα1, hα2⟩
      rcases abs_lt.mp hβ with ⟨hβ1, hβ2⟩
      rcases lt_or_eq_of_le hθ0 with hθ_pos | hθ_zero
      · have hlo1 : (1 - θ) * (-B) ≤ (1 - θ) * α :=
          mul_le_mul_of_nonneg_left (le_of_lt hα1) (by linarith)
        have hlo2 : θ * (-B) < θ * β := mul_lt_mul_of_pos_left hβ1 hθ_pos
        have hhi1 : (1 - θ) * α ≤ (1 - θ) * B :=
          mul_le_mul_of_nonneg_left (le_of_lt hα2) (by linarith)
        have hhi2 : θ * β < θ * B := mul_lt_mul_of_pos_left hβ2 hθ_pos
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · subst hθ_zero; simp; exact abs_lt.mpr ⟨hα1, hα2⟩
    have hi_lt : i.val < F.length + 1 := by
      have hi := i.isLt; simp [γ] at hi; omega
    let x := γ[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))
    let y := γ[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)
    change ((1 - θ) • x + θ • y) ∈ openRotRect2D c_k d_k n_k ρ_d ρ_n
    change |dot2D (((1 - θ) • x + θ • y) - c_k) d_k| < ρ_d ∧
      |dot2D (((1 - θ) • x + θ • y) - c_k) n_k| < ρ_n
    rw [hDotComb x y d_k, hDotComb x y n_k]
    by_cases hi0 : i.val = 0
    · have hx : x = aL :=
        hGetSplitPt γ [] (F ++ [aR]) aL i.val _ (by simp [γ, List.append_assoc]) hi0
      have hy : y = F[0]'(by omega) :=
        hGetSplitBlock γ [aL] F [aR] 0 (i.val + 1) (by omega) _
          (by simp [γ, List.append_assoc]) (by simp [hi0])
      rw [hx, hy]
      have hF0 : F[0]'(by omega) ∈ B_k_open := hF_in _ (List.getElem_mem _)
      have hθ_pos : 0 < θ := by
        refine lt_of_le_of_ne hθ0 (fun h0 => hp_ne_aL ?_)
        change (1 - θ) • x + θ • y = aL
        rw [← h0, hx]; simp
      rcases abs_lt.mp hF0.1 with ⟨hF0_d1, hF0_d2⟩
      refine ⟨abs_lt.mpr ⟨?_, ?_⟩, hAbsCombStrict haL_n hF0.2⟩
      · rw [haL_d]
        have h2 : θ * (-ρ_d) < θ * dot2D (F[0]'(by omega) - c_k) d_k :=
          mul_lt_mul_of_pos_left hF0_d1 hθ_pos
        linarith
      · rw [haL_d]
        have h1 : (1 - θ) * (-ρ_d) ≤ (1 - θ) * ρ_d :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h2 : θ * dot2D (F[0]'(by omega) - c_k) d_k < θ * ρ_d :=
          mul_lt_mul_of_pos_left hF0_d2 hθ_pos
        linarith
    · by_cases hiF : i.val < F.length
      · let k := i.val - 1
        have hk0 : k < F.length := by omega
        have hk1 : k + 1 < F.length := by omega
        have hx : x = F[k]'hk0 :=
          hGetSplitBlock γ [aL] F [aR] k i.val hk0 _
            (by simp [γ, List.append_assoc]) (by simp; omega)
        have hy : y = F[k + 1]'hk1 :=
          hGetSplitBlock γ [aL] F [aR] (k + 1) (i.val + 1) hk1 _
            (by simp [γ, List.append_assoc]) (by simp; omega)
        rw [hx, hy]
        have hFk0 : F[k]'hk0 ∈ B_k_open := hF_in _ (List.getElem_mem _)
        have hFk1 : F[k + 1]'hk1 ∈ B_k_open := hF_in _ (List.getElem_mem _)
        exact ⟨hAbsCombStrict hFk0.1 hFk1.1, hAbsCombStrict hFk0.2 hFk1.2⟩
      · have hi_eq : i.val = F.length := by omega
        let k := F.length - 1
        have hk : k < F.length := by omega
        have hx : x = F[k]'hk :=
          hGetSplitBlock γ [aL] F [aR] k i.val hk _
            (by simp [γ, List.append_assoc]) (by simp; omega)
        have hy : y = aR :=
          hGetSplitPt γ ([aL] ++ F) [] aR (i.val + 1) _
            (by simp [γ, List.append_assoc]) (by simp; omega)
        rw [hx, hy]
        have hFk : F[k]'hk ∈ B_k_open := hF_in _ (List.getElem_mem _)
        have h1θ_pos : 0 < 1 - θ := by
          have hne : θ ≠ 1 := fun h1 => hp_ne_aR (by
            change (1 - θ) • x + θ • y = aR
            rw [h1, hy]; simp)
          linarith [lt_of_le_of_ne hθ1 hne]
        rcases abs_lt.mp hFk.1 with ⟨hFk_d1, hFk_d2⟩
        refine ⟨abs_lt.mpr ⟨?_, ?_⟩, hAbsCombStrict hFk.2 haR_n⟩
        · rw [haR_d]
          have h1 : (1 - θ) * (-ρ_d) < (1 - θ) * dot2D (F[k]'hk - c_k) d_k :=
            mul_lt_mul_of_pos_left hFk_d1 h1θ_pos
          have h2 : θ * (-ρ_d) ≤ θ * ρ_d :=
            mul_le_mul_of_nonneg_left (by linarith) hθ0
          linarith
        · rw [haR_d]
          have h1 : (1 - θ) * dot2D (F[k]'hk - c_k) d_k < (1 - θ) * ρ_d :=
            mul_lt_mul_of_pos_left hFk_d2 h1θ_pos
          linarith

  have hParSubdiv : ∀ (aL₁ aR₁ qL₁ qR₁ aL₂ aR₂ qL₂ qR₂ : ℝ × ℝ)
      (F₁ F₂ E₁ E₂ : List (ℝ × ℝ)),
      1 ≤ F₁.length → F₁.length = F₂.length → E₁.length = E₂.length →
      (let P₁ := [qL₁] ++ F₁ ++ [qR₁] ++ E₁
       let P₂ := [qL₂] ++ F₂ ++ [qR₂] ++ E₂
       ∀ j : Fin P₁.length, ∀ hj₁ : j.val < P₂.length,
         ∀ hj₂ : (j.val + 1) % P₁.length < P₂.length,
         ∃ κ : ℝ, 0 < κ ∧
           (P₂[(j.val + 1) % P₁.length]'hj₂ - P₂[j.val]'hj₁) =
             κ • (P₁[(j.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) -
                  P₁[j.val]'j.isLt)) →
      (∀ h1 : 0 < F₁.length, ∀ h2 : 0 < F₂.length,
        ∃ κ : ℝ, 0 < κ ∧ (F₂[0]'h2 - aL₂) = κ • (F₁[0]'h1 - aL₁)) →
      (∀ h1 : F₁.length - 1 < F₁.length, ∀ h2 : F₂.length - 1 < F₂.length,
        ∃ κ : ℝ, 0 < κ ∧ (aR₂ - F₂[F₂.length - 1]'h2) = κ • (aR₁ - F₁[F₁.length - 1]'h1)) →
      (∃ κ : ℝ, 0 < κ ∧ (qR₂ - aR₂) = κ • (qR₁ - aR₁)) →
      (∃ κ : ℝ, 0 < κ ∧ (aL₂ - qL₂) = κ • (aL₁ - qL₁)) →
      let Q₁ := [aL₁] ++ F₁ ++ [aR₁, qR₁] ++ E₁ ++ [qL₁]
      let Q₂ := [aL₂] ++ F₂ ++ [aR₂, qR₂] ++ E₂ ++ [qL₂]
      ∀ i : Fin Q₁.length, ∀ hi₁ : i.val < Q₂.length,
        ∀ hi₂ : (i.val + 1) % Q₁.length < Q₂.length,
        ∃ κ : ℝ, 0 < κ ∧
          (Q₂[(i.val + 1) % Q₁.length]'hi₂ - Q₂[i.val]'hi₁) =
            κ • (Q₁[(i.val + 1) % Q₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) -
                 Q₁[i.val]'i.isLt) := by
    intro aL₁ aR₁ qL₁ qR₁ aL₂ aR₂ qL₂ qR₂ F₁ F₂ E₁ E₂
      hF₁ hF_len hE_len hParP hSeg0 hSegR1 hSegR2 hSegL Q₁ Q₂ i hi₁ hi₂
    let P₁ := [qL₁] ++ F₁ ++ [qR₁] ++ E₁
    let P₂ := [qL₂] ++ F₂ ++ [qR₂] ++ E₂
    let r := F₁.length
    let m := E₁.length
    have hP₁_len : P₁.length = r + m + 2 := by
      dsimp only [P₁, r, m]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hP₂_len : P₂.length = r + m + 2 := by
      dsimp only [P₂, r, m]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hQ₁_len : Q₁.length = r + m + 4 := by
      dsimp only [Q₁, r, m]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hQ₂_len : Q₂.length = r + m + 4 := by
      dsimp only [Q₂, r, m]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hi_lt : i.val < r + m + 4 := by have := i.isLt; omega
    have hi_next_bound : (i.val + 1) % Q₁.length < Q₁.length :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
    by_cases hc1 : i.val = 0
    · have hmod : (i.val + 1) % Q₁.length = 1 := by
        rw [hc1]; exact Nat.mod_eq_of_lt (by omega)
      have hQ₁_0 : Q₁[i.val]'i.isLt = aL₁ :=
        hGetSplitPt Q₁ [] (F₁ ++ [aR₁, qR₁] ++ E₁ ++ [qL₁]) aL₁ i.val i.isLt
          (by dsimp only [Q₁]; simp only [List.append_assoc, List.cons_append, List.nil_append]) hc1
      have hQ₂_0 : Q₂[i.val]'hi₁ = aL₂ :=
        hGetSplitPt Q₂ [] (F₂ ++ [aR₂, qR₂] ++ E₂ ++ [qL₂]) aL₂ i.val hi₁
          (by dsimp only [Q₂]; simp only [List.append_assoc, List.cons_append, List.nil_append]) hc1
      have hQ₁_1 : Q₁[(i.val + 1) % Q₁.length]'hi_next_bound = F₁[0]'(by omega) :=
        hGetSplitBlock Q₁ [aL₁] F₁ ([aR₁, qR₁] ++ E₁ ++ [qL₁]) 0 _ (by omega) hi_next_bound
          (by dsimp only [Q₁]; simp only [List.append_assoc, List.cons_append, List.nil_append]) hmod
      have hQ₂_1 : Q₂[(i.val + 1) % Q₁.length]'hi₂ = F₂[0]'(by omega) :=
        hGetSplitBlock Q₂ [aL₂] F₂ ([aR₂, qR₂] ++ E₂ ++ [qL₂]) 0 _ (by omega) hi₂
          (by dsimp only [Q₂]; simp only [List.append_assoc, List.cons_append, List.nil_append]) hmod
      rw [hQ₁_0, hQ₂_0, hQ₁_1, hQ₂_1]
      exact hSeg0 (by omega) (by omega)
    · by_cases hc2 : i.val < r
      · let k := i.val - 1
        have hk0_1 : k < F₁.length := by omega
        have hk1_1 : k + 1 < F₁.length := by omega
        have hk0_2 : k < F₂.length := by omega
        have hk1_2 : k + 1 < F₂.length := by omega
        have hmodQ : (i.val + 1) % Q₁.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hmodP : (i.val + 1) % P₁.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hjP₁ : i.val < P₁.length := by omega
        have hjP₂ : i.val < P₂.length := by omega
        have hjP₁_next : (i.val + 1) % P₁.length < P₁.length := Nat.mod_lt _ (by omega)
        have hjP₂_next : (i.val + 1) % P₁.length < P₂.length := by omega
        obtain ⟨κ, hκ_pos, hκ_eq⟩ := hParP ⟨i.val, hjP₁⟩ hjP₂ hjP₂_next
        have hQ₁_cur : Q₁[i.val]'i.isLt = F₁[k]'hk0_1 :=
          hGetSplitBlock Q₁ [aL₁] F₁ ([aR₁, qR₁] ++ E₁ ++ [qL₁]) k i.val hk0_1 i.isLt
            (by dsimp only [Q₁]; simp only [List.append_assoc, List.cons_append, List.nil_append])
            (by simp only [k, List.length_cons, List.length_nil]; omega)
        have hQ₂_cur : Q₂[i.val]'hi₁ = F₂[k]'hk0_2 :=
          hGetSplitBlock Q₂ [aL₂] F₂ ([aR₂, qR₂] ++ E₂ ++ [qL₂]) k i.val hk0_2 hi₁
            (by dsimp only [Q₂]; simp only [List.append_assoc, List.cons_append, List.nil_append])
            (by simp only [k, List.length_cons, List.length_nil]; omega)
        have hQ₁_nxt : Q₁[(i.val + 1) % Q₁.length]'hi_next_bound = F₁[k + 1]'hk1_1 :=
          hGetSplitBlock Q₁ [aL₁] F₁ ([aR₁, qR₁] ++ E₁ ++ [qL₁]) (k + 1) _ hk1_1 hi_next_bound
            (by dsimp only [Q₁]; simp only [List.append_assoc, List.cons_append, List.nil_append])
            (by rw [hmodQ]; simp only [k, List.length_cons, List.length_nil]; omega)
        have hQ₂_nxt : Q₂[(i.val + 1) % Q₁.length]'hi₂ = F₂[k + 1]'hk1_2 :=
          hGetSplitBlock Q₂ [aL₂] F₂ ([aR₂, qR₂] ++ E₂ ++ [qL₂]) (k + 1) _ hk1_2 hi₂
            (by dsimp only [Q₂]; simp only [List.append_assoc, List.cons_append, List.nil_append])
            (by rw [hmodQ]; simp only [k, List.length_cons, List.length_nil]; omega)
        have hP₁_cur : P₁[i.val]'hjP₁ = F₁[k]'hk0_1 :=
          hGetSplitBlock P₁ [qL₁] F₁ ([qR₁] ++ E₁) k i.val hk0_1 hjP₁
            (by dsimp only [P₁]; simp only [List.append_assoc, List.cons_append, List.nil_append])
            (by simp only [k, List.length_cons, List.length_nil]; omega)
        have hP₂_cur : P₂[i.val]'hjP₂ = F₂[k]'hk0_2 :=
          hGetSplitBlock P₂ [qL₂] F₂ ([qR₂] ++ E₂) k i.val hk0_2 hjP₂
            (by dsimp only [P₂]; simp only [List.append_assoc, List.cons_append, List.nil_append])
            (by simp only [k, List.length_cons, List.length_nil]; omega)
        have hP₁_nxt : P₁[(i.val + 1) % P₁.length]'hjP₁_next = F₁[k + 1]'hk1_1 :=
          hGetSplitBlock P₁ [qL₁] F₁ ([qR₁] ++ E₁) (k + 1) _ hk1_1 hjP₁_next
            (by dsimp only [P₁]; simp only [List.append_assoc, List.cons_append, List.nil_append])
            (by rw [hmodP]; simp only [k, List.length_cons, List.length_nil]; omega)
        have hP₂_nxt : P₂[(i.val + 1) % P₁.length]'hjP₂_next = F₂[k + 1]'hk1_2 :=
          hGetSplitBlock P₂ [qL₂] F₂ ([qR₂] ++ E₂) (k + 1) _ hk1_2 hjP₂_next
            (by dsimp only [P₂]; simp only [List.append_assoc, List.cons_append, List.nil_append])
            (by rw [hmodP]; simp only [k, List.length_cons, List.length_nil]; omega)
        rw [hQ₁_cur, hQ₂_cur, hQ₁_nxt, hQ₂_nxt]
        rw [hP₁_cur, hP₂_cur, hP₁_nxt, hP₂_nxt] at hκ_eq
        exact ⟨κ, hκ_pos, hκ_eq⟩
      · by_cases hc3 : i.val = r
        · have hmodQ : (i.val + 1) % Q₁.length = r + 1 := by
            rw [hc3]; exact Nat.mod_eq_of_lt (by omega)
          have hQ₁_cur : Q₁[i.val]'i.isLt = F₁[F₁.length - 1]'(by omega) :=
            hGetSplitBlock Q₁ [aL₁] F₁ ([aR₁, qR₁] ++ E₁ ++ [qL₁]) (F₁.length - 1) i.val
              (by omega) i.isLt
              (by dsimp only [Q₁]; simp only [List.append_assoc, List.cons_append, List.nil_append])
              (by rw [hc3]; simp only [r, List.length_cons, List.length_nil]; omega)
          have hQ₂_cur : Q₂[i.val]'hi₁ = F₂[F₂.length - 1]'(by omega) :=
            hGetSplitBlock Q₂ [aL₂] F₂ ([aR₂, qR₂] ++ E₂ ++ [qL₂]) (F₂.length - 1) i.val
              (by omega) hi₁
              (by dsimp only [Q₂]; simp only [List.append_assoc, List.cons_append, List.nil_append])
              (by rw [hc3]; simp only [r, List.length_cons, List.length_nil]; omega)
          have hQ₁_nxt : Q₁[(i.val + 1) % Q₁.length]'hi_next_bound = aR₁ :=
            hGetSplitPt Q₁ ([aL₁] ++ F₁) (qR₁ :: (E₁ ++ [qL₁])) aR₁ _ hi_next_bound
              (by dsimp only [Q₁]; simp only [List.append_assoc, List.cons_append, List.nil_append])
              (by rw [hmodQ]; simp only [r, List.length_append, List.length_cons, List.length_nil]; omega)
          have hQ₂_nxt : Q₂[(i.val + 1) % Q₁.length]'hi₂ = aR₂ :=
            hGetSplitPt Q₂ ([aL₂] ++ F₂) (qR₂ :: (E₂ ++ [qL₂])) aR₂ _ hi₂
              (by dsimp only [Q₂]; simp only [List.append_assoc, List.cons_append, List.nil_append])
              (by rw [hmodQ]; simp only [r, List.length_append, List.length_cons, List.length_nil]; omega)
          rw [hQ₁_cur, hQ₂_cur, hQ₁_nxt, hQ₂_nxt]
          exact hSegR1 (by omega) (by omega)
        · by_cases hc4 : i.val = r + 1
          · have hmodQ : (i.val + 1) % Q₁.length = r + 2 := by
              rw [hc4]; exact Nat.mod_eq_of_lt (by omega)
            have hQ₁_cur : Q₁[i.val]'i.isLt = aR₁ :=
              hGetSplitPt Q₁ ([aL₁] ++ F₁) (qR₁ :: (E₁ ++ [qL₁])) aR₁ i.val i.isLt
                (by dsimp only [Q₁]; simp only [List.append_assoc, List.cons_append, List.nil_append])
                (by rw [hc4]; simp only [r, List.length_append, List.length_cons, List.length_nil]; omega)
            have hQ₂_cur : Q₂[i.val]'hi₁ = aR₂ :=
              hGetSplitPt Q₂ ([aL₂] ++ F₂) (qR₂ :: (E₂ ++ [qL₂])) aR₂ i.val hi₁
                (by dsimp only [Q₂]; simp only [List.append_assoc, List.cons_append, List.nil_append])
                (by rw [hc4]; simp only [r, List.length_append, List.length_cons, List.length_nil]; omega)
            have hQ₁_nxt : Q₁[(i.val + 1) % Q₁.length]'hi_next_bound = qR₁ :=
              hGetSplitPt Q₁ ([aL₁] ++ F₁ ++ [aR₁]) (E₁ ++ [qL₁]) qR₁ _ hi_next_bound
                (by dsimp only [Q₁]; simp only [List.append_assoc, List.cons_append, List.nil_append])
                (by rw [hmodQ]; simp only [r, List.length_append, List.length_cons, List.length_nil]; omega)
            have hQ₂_nxt : Q₂[(i.val + 1) % Q₁.length]'hi₂ = qR₂ :=
              hGetSplitPt Q₂ ([aL₂] ++ F₂ ++ [aR₂]) (E₂ ++ [qL₂]) qR₂ _ hi₂
                (by dsimp only [Q₂]; simp only [List.append_assoc, List.cons_append, List.nil_append])
                (by rw [hmodQ]; simp only [r, List.length_append, List.length_cons, List.length_nil]; omega)
            rw [hQ₁_cur, hQ₂_cur, hQ₁_nxt, hQ₂_nxt]
            exact hSegR2
          · by_cases hc5 : i.val ≤ r + m + 2
            · let k := i.val - (r + 2)
              let j := r + 1 + k
              have hk_le : k ≤ m := by omega
              have hi_eq : i.val = r + 2 + k := by omega
              have hmodQ : (i.val + 1) % Q₁.length = r + 3 + k := by
                have hlt : i.val + 1 < Q₁.length := by omega
                rw [Nat.mod_eq_of_lt hlt]; omega
              have hjP₁ : j < P₁.length := by omega
              have hjP₂ : j < P₂.length := by omega
              have hjP₁_next : (j + 1) % P₁.length < P₁.length := Nat.mod_lt _ (by omega)
              have hjP₂_next : (j + 1) % P₁.length < P₂.length := by omega
              obtain ⟨κ, hκ_pos, hκ_eq⟩ := hParP ⟨j, hjP₁⟩ hjP₂ hjP₂_next
              have hCurEq : Q₁[i.val]'i.isLt = P₁[j]'hjP₁ ∧ Q₂[i.val]'hi₁ = P₂[j]'hjP₂ := by
                by_cases hk0 : k = 0
                · constructor
                  · rw [hGetSplitPt Q₁ ([aL₁] ++ F₁ ++ [aR₁]) (E₁ ++ [qL₁]) qR₁ i.val i.isLt
                      (by dsimp only [Q₁]; simp only [List.append_assoc, List.cons_append, List.nil_append])
                      (by rw [hi_eq, hk0]; simp only [r, List.length_append, List.length_cons, List.length_nil]; omega)]
                    exact (hGetSplitPt P₁ ([qL₁] ++ F₁) E₁ qR₁ j hjP₁
                      (by dsimp only [P₁]; simp only [List.append_assoc, List.cons_append, List.nil_append])
                      (by simp only [j, hk0, r, List.length_append, List.length_cons, List.length_nil]; omega)).symm
                  · rw [hGetSplitPt Q₂ ([aL₂] ++ F₂ ++ [aR₂]) (E₂ ++ [qL₂]) qR₂ i.val hi₁
                      (by dsimp only [Q₂]; simp only [List.append_assoc, List.cons_append, List.nil_append])
                      (by rw [hi_eq, hk0]; simp only [r, List.length_append, List.length_cons, List.length_nil]; omega)]
                    exact (hGetSplitPt P₂ ([qL₂] ++ F₂) E₂ qR₂ j hjP₂
                      (by dsimp only [P₂]; simp only [List.append_assoc, List.cons_append, List.nil_append])
                      (by simp only [j, hk0, r, List.length_append, List.length_cons, List.length_nil]; omega)).symm
                · let s := k - 1
                  have hs₁ : s < E₁.length := by omega
                  have hs₂ : s < E₂.length := by omega
                  constructor
                  · rw [hGetSplitBlock Q₁ ([aL₁] ++ F₁ ++ [aR₁, qR₁]) E₁ [qL₁] s i.val hs₁ i.isLt
                      (by dsimp only [Q₁]; simp only [List.append_assoc, List.cons_append, List.nil_append])
                      (by simp only [r, s, k, List.length_append, List.length_cons, List.length_nil]; omega)]
                    exact (hGetSplitBlock P₁ ([qL₁] ++ F₁ ++ [qR₁]) E₁ [] s j hs₁ hjP₁
                      (by dsimp only [P₁]; simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil])
                      (by simp only [j, r, s, k, List.length_append, List.length_cons, List.length_nil]; omega)).symm
                  · rw [hGetSplitBlock Q₂ ([aL₂] ++ F₂ ++ [aR₂, qR₂]) E₂ [qL₂] s i.val hs₂ hi₁
                      (by dsimp only [Q₂]; simp only [List.append_assoc, List.cons_append, List.nil_append])
                      (by simp only [r, s, k, List.length_append, List.length_cons, List.length_nil]; omega)]
                    exact (hGetSplitBlock P₂ ([qL₂] ++ F₂ ++ [qR₂]) E₂ [] s j hs₂ hjP₂
                      (by dsimp only [P₂]; simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil])
                      (by simp only [j, r, s, k, List.length_append, List.length_cons, List.length_nil]; omega)).symm
              have hNxtEq :
                  Q₁[(i.val + 1) % Q₁.length]'hi_next_bound = P₁[(j + 1) % P₁.length]'hjP₁_next ∧
                  Q₂[(i.val + 1) % Q₁.length]'hi₂ = P₂[(j + 1) % P₁.length]'hjP₂_next := by
                by_cases hkm : k < m
                · have hk₁ : k < E₁.length := hkm
                  have hk₂ : k < E₂.length := by omega
                  have hmodP : (j + 1) % P₁.length = r + 2 + k := by
                    have hlt : j + 1 < P₁.length := by omega
                    rw [Nat.mod_eq_of_lt hlt]; omega
                  constructor
                  · rw [hGetSplitBlock Q₁ ([aL₁] ++ F₁ ++ [aR₁, qR₁]) E₁ [qL₁] k _ hk₁ hi_next_bound
                      (by dsimp only [Q₁]; simp only [List.append_assoc, List.cons_append, List.nil_append])
                      (by rw [hmodQ]; simp only [r, List.length_append, List.length_cons, List.length_nil]; omega)]
                    exact (hGetSplitBlock P₁ ([qL₁] ++ F₁ ++ [qR₁]) E₁ [] k _ hk₁ hjP₁_next
                      (by dsimp only [P₁]; simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil])
                      (by rw [hmodP]; simp only [r, List.length_append, List.length_cons, List.length_nil]; omega)).symm
                  · rw [hGetSplitBlock Q₂ ([aL₂] ++ F₂ ++ [aR₂, qR₂]) E₂ [qL₂] k _ hk₂ hi₂
                      (by dsimp only [Q₂]; simp only [List.append_assoc, List.cons_append, List.nil_append])
                      (by rw [hmodQ]; simp only [r, List.length_append, List.length_cons, List.length_nil]; omega)]
                    exact (hGetSplitBlock P₂ ([qL₂] ++ F₂ ++ [qR₂]) E₂ [] k _ hk₂ hjP₂_next
                      (by dsimp only [P₂]; simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil])
                      (by rw [hmodP]; simp only [r, List.length_append, List.length_cons, List.length_nil]; omega)).symm
                · have hkm_eq : k = m := by omega
                  have hmodP : (j + 1) % P₁.length = 0 := by
                    have heq : j + 1 = P₁.length := by omega
                    rw [heq, Nat.mod_self]
                  constructor
                  · rw [hGetSplitPt Q₁ ([aL₁] ++ F₁ ++ [aR₁, qR₁] ++ E₁) [] qL₁ _ hi_next_bound rfl
                      (by rw [hmodQ, hkm_eq]; simp only [r, m, List.length_append, List.length_cons, List.length_nil]; omega)]
                    exact (hGetSplitPt P₁ [] (F₁ ++ [qR₁] ++ E₁) qL₁ _ hjP₁_next
                      (by dsimp only [P₁]; simp only [List.append_assoc, List.cons_append, List.nil_append]) hmodP).symm
                  · rw [hGetSplitPt Q₂ ([aL₂] ++ F₂ ++ [aR₂, qR₂] ++ E₂) [] qL₂ _ hi₂ rfl
                      (by rw [hmodQ, hkm_eq]; simp only [r, m, List.length_append, List.length_cons, List.length_nil]; omega)]
                    exact (hGetSplitPt P₂ [] (F₂ ++ [qR₂] ++ E₂) qL₂ _ hjP₂_next
                      (by dsimp only [P₂]; simp only [List.append_assoc, List.cons_append, List.nil_append]) hmodP).symm
              rw [hCurEq.1, hCurEq.2, hNxtEq.1, hNxtEq.2]
              exact ⟨κ, hκ_pos, hκ_eq⟩
            · have hc6 : i.val = r + m + 3 := by omega
              have hmodQ : (i.val + 1) % Q₁.length = 0 := by
                have heq : i.val + 1 = Q₁.length := by omega
                rw [heq, Nat.mod_self]
              have hQ₁_cur : Q₁[i.val]'i.isLt = qL₁ :=
                hGetSplitPt Q₁ ([aL₁] ++ F₁ ++ [aR₁, qR₁] ++ E₁) [] qL₁ i.val i.isLt rfl
                  (by rw [hc6]; simp only [r, m, List.length_append, List.length_cons, List.length_nil]; omega)
              have hQ₂_cur : Q₂[i.val]'hi₁ = qL₂ :=
                hGetSplitPt Q₂ ([aL₂] ++ F₂ ++ [aR₂, qR₂] ++ E₂) [] qL₂ i.val hi₁ rfl
                  (by rw [hc6]; simp only [r, m, List.length_append, List.length_cons, List.length_nil]; omega)
              have hQ₁_nxt : Q₁[(i.val + 1) % Q₁.length]'hi_next_bound = aL₁ :=
                hGetSplitPt Q₁ [] (F₁ ++ [aR₁, qR₁] ++ E₁ ++ [qL₁]) aL₁ _ hi_next_bound
                  (by dsimp only [Q₁]; simp only [List.append_assoc, List.cons_append, List.nil_append]) hmodQ
              have hQ₂_nxt : Q₂[(i.val + 1) % Q₁.length]'hi₂ = aL₂ :=
                hGetSplitPt Q₂ [] (F₂ ++ [aR₂, qR₂] ++ E₂ ++ [qL₂]) aL₂ _ hi₂
                  (by dsimp only [Q₂]; simp only [List.append_assoc, List.cons_append, List.nil_append]) hmodQ
              rw [hQ₁_cur, hQ₂_cur, hQ₁_nxt, hQ₂_nxt]
              exact hSegL

  
  have hClo'_map : ∀ z : ℝ,
      C_lo'.map (sliceEdgePt2D z) =
        [sliceEdgePt2D z e_L] ++ down_u.map (fun u => sliceEdgePt2D z (u, v_k)) ++
        [sliceEdgePt2D z e_R] ++ ext_rest.map (sliceEdgePt2D z) := by
    intro z
    dsimp only [C_lo']
    rw [hClo'_eq]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
  have hChi'_map : ∀ z : ℝ,
      C_hi'.map (sliceEdgePt2D z) =
        [sliceEdgePt2D z e_L] ++ up_w.map (fun w => sliceEdgePt2D z (v_k, w)) ++
        [sliceEdgePt2D z e_R] ++ ext_rest.map (sliceEdgePt2D z) := by
    intro z
    dsimp only [C_hi']
    rw [hChi'_eq]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
  have hClo'_edge : ∀ z : ℝ,
      polyEdgeSet2D (C_lo'.map (sliceEdgePt2D z)) = polyEdgeSet2D (C_lo.map (sliceEdgePt2D z)) := by
    intro z
    dsimp only [C_lo']
    rw [hRotEdgeMap C_lo u_lo z, hRotEdge]
  have hChi'_edge : ∀ z : ℝ,
      polyEdgeSet2D (C_hi'.map (sliceEdgePt2D z)) = polyEdgeSet2D (C_hi.map (sliceEdgePt2D z)) := by
    intro z
    dsimp only [C_hi']
    rw [hRotEdgeMap C_hi u_hi z, hRotEdge]

  
  have hLoProps : ∀ z ∈ Set.Ico (v_k 2 - ε_k) (v_k 2),
      let γ := vBoxGammaLo v_k d_k ρ_d e_L e_R down_u z
      let Q := vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest z
      IsSimplePoly2D Q ∧
      polyEdgeSet2D Q = polyEdgeSet2D (C_lo.map (sliceEdgePt2D z)) ∧
      polyChainSet2D γ \ {vBoxPtL2D v_k d_k ρ_d e_L z, vBoxPtR2D v_k d_k ρ_d e_R z} ⊆
        B_k_open := by
    intro z hz
    dsimp only
    have hz_prev_lt : z_prev < z := by linarith [hz_prev_gap, hz.1, hε_k]
    have hz_lt_vk : z < v_k 2 := hz.2
    have hz_Icc : z ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) := ⟨hz.1, by linarith [hz.2, hε_k]⟩
    let δ : ℝ := min (z - z_prev) (v_k 2 - z) / 2
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      exact half_pos (lt_min (by linarith) (by linarith))
    have ha_gt : z_prev < z - δ := by
      have hle : min (z - z_prev) (v_k 2 - z) ≤ z - z_prev := min_le_left _ _
      dsimp only [δ]; linarith
    have hab : z - δ < z + δ := by linarith
    have hb_lt : z + δ < v_k 2 := by
      have hle : min (z - z_prev) (v_k 2 - z) ≤ v_k 2 - z := min_le_right _ _
      dsimp only [δ]; linarith
    have hSimpP : IsSimplePoly2D (C_lo'.map (sliceEdgePt2D z)) := by
      have hMid := ((hSlabBuilder z_prev (v_k 2) (z - δ) (z + δ) C_lo'
        hClo' ha_gt hab hb_lt).2.2.2.2.2.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩).1
      rw [hLerpMapEdges C_lo' (z - δ) (z + δ) (1 / 2),
        show (1 - (1 / 2 : ℝ)) * (z - δ) + (1 / 2 : ℝ) * (z + δ) = z by ring] at hMid
      exact hMid
    rcases hBoxZ z hz_Icc with
      ⟨_, _, _, _, _, _, _, _, haL_d, haL_n, haR_d, haR_n, _, _, hdown_in, _⟩
    let F_lo := down_u.map (fun u => sliceEdgePt2D z (u, v_k))
    have hF_lo_len : 1 ≤ F_lo.length := by simp [F_lo, hdown_len]
    have hF_lo_in : ∀ p ∈ F_lo, p ∈ B_k_open := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
      exact hdown_in hz_lt_vk u hu
    have hF_lo_0 : F_lo[0]'(by omega) = sliceEdgePt2D z (e_L.1, v_k) := by
      simp only [F_lo, List.getElem_map]
      rw [hdown0 (by omega)]
    have hF_lo_last : F_lo[F_lo.length - 1]'(by omega) = sliceEdgePt2D z (e_R.1, v_k) := by
      have hlen_eq : F_lo.length - 1 = down_u.length - 1 := by simp [F_lo]
      rw [hGetFull rfl hlen_eq _ (by simp [F_lo]; omega)]
      simp only [F_lo, List.getElem_map]
      rw [hdownL (by omega)]
    have hpL_in : sliceEdgePt2D z (e_L.1, v_k) ∈ B_k_open := by
      rw [← hF_lo_0]; exact hF_lo_in _ (List.getElem_mem _)
    have hpR_in : sliceEdgePt2D z (e_R.1, v_k) ∈ B_k_open := by
      rw [← hF_lo_last]; exact hF_lo_in _ (List.getElem_mem _)
    obtain ⟨_, _, haL_seg, haR_seg⟩ :=
      hBoxExitRay z (sliceEdgePt2D z (e_L.1, v_k)) (sliceEdgePt2D z (e_R.1, v_k))
        ((z - e_L.1 2) / (v_k 2 - e_L.1 2)) ((z - e_R.1 2) / (v_k 2 - e_R.1 2))
        hz_Icc hpL_in hpR_in (hChordLo z e_L heL1_lt heL2_gt) (hChordLo z e_R heR1_lt heR2_gt)
    rw [hClo'_map z] at hSimpP
    obtain ⟨hSimpQ, hEdgeQ⟩ := hSubdivSimpEdge
      (vBoxPtL2D v_k d_k ρ_d e_L z) (vBoxPtR2D v_k d_k ρ_d e_R z)
      (sliceEdgePt2D z e_L) (sliceEdgePt2D z e_R)
      F_lo (ext_rest.map (sliceEdgePt2D z)) hF_lo_len hSimpP
      (by rw [hF_lo_last]; exact haR_seg) (by rw [hF_lo_0]; exact haL_seg)
    rw [hQlo_eq z]
    refine ⟨hSimpQ, ?_, ?_⟩
    · rw [hEdgeQ, ← hClo'_map z, hClo'_edge z]
    · unfold vBoxGammaLo
      exact hOpenRectChain _ _ F_lo hF_lo_len haL_d haL_n haR_d haR_n hF_lo_in

  
  have hHiProps : ∀ z ∈ Set.Ioc (v_k 2) (v_k 2 + ε_k),
      let γ := vBoxGammaHi v_k d_k ρ_d e_L e_R up_w z
      let Q := vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest z
      IsSimplePoly2D Q ∧
      polyEdgeSet2D Q = polyEdgeSet2D (C_hi.map (sliceEdgePt2D z)) ∧
      polyChainSet2D γ \ {vBoxPtL2D v_k d_k ρ_d e_L z, vBoxPtR2D v_k d_k ρ_d e_R z} ⊆
        B_k_open := by
    intro z hz
    dsimp only
    have hvk_lt_z : v_k 2 < z := hz.1
    have hz_lt_next : z < z_next := by linarith [hz_next_gap, hz.2, hε_k]
    have hz_Icc : z ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) := ⟨by linarith [hz.1, hε_k], hz.2⟩
    let δ : ℝ := min (z - v_k 2) (z_next - z) / 2
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      exact half_pos (lt_min (by linarith) (by linarith))
    have ha_gt : v_k 2 < z - δ := by
      have hle : min (z - v_k 2) (z_next - z) ≤ z - v_k 2 := min_le_left _ _
      dsimp only [δ]; linarith
    have hab : z - δ < z + δ := by linarith
    have hb_lt : z + δ < z_next := by
      have hle : min (z - v_k 2) (z_next - z) ≤ z_next - z := min_le_right _ _
      dsimp only [δ]; linarith
    have hSimpP : IsSimplePoly2D (C_hi'.map (sliceEdgePt2D z)) := by
      have hMid := ((hSlabBuilder (v_k 2) z_next (z - δ) (z + δ) C_hi'
        hChi' ha_gt hab hb_lt).2.2.2.2.2.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩).1
      rw [hLerpMapEdges C_hi' (z - δ) (z + δ) (1 / 2),
        show (1 - (1 / 2 : ℝ)) * (z - δ) + (1 / 2 : ℝ) * (z + δ) = z by ring] at hMid
      exact hMid
    rcases hBoxZ z hz_Icc with
      ⟨_, _, _, _, _, _, _, _, haL_d, haL_n, haR_d, haR_n, _, _, _, hup_in⟩
    let F_hi := up_w.map (fun w => sliceEdgePt2D z (v_k, w))
    have hF_hi_len : 1 ≤ F_hi.length := by simp [F_hi, hup_len]
    have hF_hi_in : ∀ p ∈ F_hi, p ∈ B_k_open := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
      exact hup_in hvk_lt_z w hw
    have hF_hi_0 : F_hi[0]'(by omega) = sliceEdgePt2D z (v_k, e_L.2) := by
      simp only [F_hi, List.getElem_map]
      rw [hup0 (by omega)]
    have hF_hi_last : F_hi[F_hi.length - 1]'(by omega) = sliceEdgePt2D z (v_k, e_R.2) := by
      have hlen_eq : F_hi.length - 1 = up_w.length - 1 := by simp [F_hi]
      rw [hGetFull rfl hlen_eq _ (by simp [F_hi]; omega)]
      simp only [F_hi, List.getElem_map]
      rw [hupL (by omega)]
    have hpL_in : sliceEdgePt2D z (v_k, e_L.2) ∈ B_k_open := by
      rw [← hF_hi_0]; exact hF_hi_in _ (List.getElem_mem _)
    have hpR_in : sliceEdgePt2D z (v_k, e_R.2) ∈ B_k_open := by
      rw [← hF_hi_last]; exact hF_hi_in _ (List.getElem_mem _)
    obtain ⟨_, _, haL_seg, haR_seg⟩ :=
      hBoxExitRay z (sliceEdgePt2D z (v_k, e_L.2)) (sliceEdgePt2D z (v_k, e_R.2))
        ((e_L.2 2 - z) / (e_L.2 2 - v_k 2)) ((e_R.2 2 - z) / (e_R.2 2 - v_k 2))
        hz_Icc hpL_in hpR_in (hChordHi z e_L heL1_lt heL2_gt) (hChordHi z e_R heR1_lt heR2_gt)
    rw [hChi'_map z] at hSimpP
    obtain ⟨hSimpQ, hEdgeQ⟩ := hSubdivSimpEdge
      (vBoxPtL2D v_k d_k ρ_d e_L z) (vBoxPtR2D v_k d_k ρ_d e_R z)
      (sliceEdgePt2D z e_L) (sliceEdgePt2D z e_R)
      F_hi (ext_rest.map (sliceEdgePt2D z)) hF_hi_len hSimpP
      (by rw [hF_hi_last]; exact haR_seg) (by rw [hF_hi_0]; exact haL_seg)
    rw [hQhi_eq z]
    refine ⟨hSimpQ, ?_, ?_⟩
    · rw [hEdgeQ, ← hChi'_map z, hChi'_edge z]
    · unfold vBoxGammaHi
      exact hOpenRectChain _ _ F_hi hF_hi_len haL_d haL_n haR_d haR_n hF_hi_in

  
  have haLaR_bnd : ∀ z ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k),
      (|(vBoxPtL2D v_k d_k ρ_d e_L z).1| < R₀ / 2 ∧
       |(vBoxPtL2D v_k d_k ρ_d e_L z).2| < R₀ / 2) ∧
      (|(vBoxPtR2D v_k d_k ρ_d e_R z).1| < R₀ / 2 ∧
       |(vBoxPtR2D v_k d_k ρ_d e_R z).2| < R₀ / 2) := by
    intro z hz
    rcases hBoxZ z hz with
      ⟨_, _, _, _, _, _, _, _, haL_d, haL_n, haR_d, haR_n, _, _, _, _⟩
    have haL_Bk : vBoxPtL2D v_k d_k ρ_d e_L z ∈ B_k := by
      refine ⟨?_, le_of_lt haL_n⟩
      change |dot2D (vBoxPtL2D v_k d_k ρ_d e_L z - c_k) d_k| ≤ ρ_d
      rw [haL_d, abs_neg, abs_of_pos hρ_d]
    have haR_Bk : vBoxPtR2D v_k d_k ρ_d e_R z ∈ B_k := by
      refine ⟨?_, le_of_lt haR_n⟩
      change |dot2D (vBoxPtR2D v_k d_k ρ_d e_R z - c_k) d_k| ≤ ρ_d
      rw [haR_d, abs_of_pos hρ_d]
    exact ⟨hBk_bnd _ haL_Bk, hBk_bnd _ haR_Bk⟩

  
  refine ⟨hLoProps, hHiProps, fun ε hε ε₁ hε₁ => ⟨?_, ?_⟩⟩
  · 
    let z₁ : ℝ := v_k 2 - ε
    let z₂ : ℝ := v_k 2 - ε₁
    have hz₁_gt : z_prev < z₁ := by dsimp only [z₁]; linarith [hz_prev_gap, hε.2, hε_k]
    have hz₁₂ : z₁ < z₂ := by dsimp only [z₁, z₂]; linarith [hε₁.2]
    have hz₂_lt : z₂ < v_k 2 := by dsimp only [z₂]; linarith [hε₁.1]
    have hz₁_Icc : z₁ ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) :=
      ⟨by dsimp only [z₁]; linarith [hε.2], by dsimp only [z₁]; linarith [hε.1, hε_k]⟩
    have hz₂_Icc : z₂ ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) :=
      ⟨by dsimp only [z₂]; linarith [hε₁.2, hε.2], by dsimp only [z₂]; linarith [hε₁.1, hε_k]⟩
    have hFlowP_orig := hSlabBuilder z_prev (v_k 2) z₁ z₂ C_lo' hClo' hz₁_gt hz₁₂ hz₂_lt
    have hFlowP := hFlowP_orig
    rw [hClo'_map z₁, hClo'_map z₂] at hFlowP
    rcases hFlowP with ⟨_, _, _, _, hBndP₁, hBndP₂, hParP, _⟩
    rcases hBoxZ z₁ hz₁_Icc with
      ⟨hτL₁, hτR₁, _, _, _, _, _, _, _, _, _, _, _, _, hdown_in₁, _⟩
    rcases hBoxZ z₂ hz₂_Icc with
      ⟨hτL₂, hτR₂, _, _, _, _, _, _, _, _, _, _, _, _, hdown_in₂, _⟩
    have hmem_eL_down : e_L.1 ∈ down_u := by
      rw [← hdown0 (by omega)]; exact List.getElem_mem _
    have hmem_eR_down : e_R.1 ∈ down_u := by
      rw [← hdownL (by omega)]; exact List.getElem_mem _
    obtain ⟨⟨ηL₁, hηL₁_pos, hηL₁_eq⟩, ⟨ηR₁, hηR₁_pos, hηR₁_eq⟩, _, _⟩ :=
      hBoxExitRay z₁ (sliceEdgePt2D z₁ (e_L.1, v_k)) (sliceEdgePt2D z₁ (e_R.1, v_k))
        ((z₁ - e_L.1 2) / (v_k 2 - e_L.1 2)) ((z₁ - e_R.1 2) / (v_k 2 - e_R.1 2))
        hz₁_Icc (hdown_in₁ (by linarith) e_L.1 hmem_eL_down)
        (hdown_in₁ (by linarith) e_R.1 hmem_eR_down)
        (hChordLo z₁ e_L heL1_lt heL2_gt) (hChordLo z₁ e_R heR1_lt heR2_gt)
    obtain ⟨⟨ηL₂, hηL₂_pos, hηL₂_eq⟩, ⟨ηR₂, hηR₂_pos, hηR₂_eq⟩, _, _⟩ :=
      hBoxExitRay z₂ (sliceEdgePt2D z₂ (e_L.1, v_k)) (sliceEdgePt2D z₂ (e_R.1, v_k))
        ((z₂ - e_L.1 2) / (v_k 2 - e_L.1 2)) ((z₂ - e_R.1 2) / (v_k 2 - e_R.1 2))
        hz₂_Icc (hdown_in₂ hz₂_lt e_L.1 hmem_eL_down)
        (hdown_in₂ hz₂_lt e_R.1 hmem_eR_down)
        (hChordLo z₂ e_L heL1_lt heL2_gt) (hChordLo z₂ e_R heR1_lt heR2_gt)
    change ValidSlabPolygonFlow (surfCarrier K) R₀ z₁ z₂
      (vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest z₁)
      (vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest z₂)
    have hQ₁_exp := hQlo_eq z₁
    have hQ₂_exp := hQlo_eq z₂
    rw [hQ₁_exp, hQ₂_exp]
    refine ⟨hR₀, hz₁₂, by simp, by simp; omega, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (((rfl | hpF) | (rfl | rfl)) | hpE) | rfl
      · exact (haLaR_bnd z₁ hz₁_Icc).1
      · exact hBndP₁ p (by simp [hpF])
      · exact (haLaR_bnd z₁ hz₁_Icc).2
      · exact hBndP₁ _ (by simp)
      · exact hBndP₁ p (by simp [hpE])
      · exact hBndP₁ _ (by simp)
    · intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (((rfl | hpF) | (rfl | rfl)) | hpE) | rfl
      · exact (haLaR_bnd z₂ hz₂_Icc).1
      · exact hBndP₂ p (by simp [hpF])
      · exact (haLaR_bnd z₂ hz₂_Icc).2
      · exact hBndP₂ _ (by simp)
      · exact hBndP₂ p (by simp [hpE])
      · exact hBndP₂ _ (by simp)
    · refine hParSubdiv
        (vBoxPtL2D v_k d_k ρ_d e_L z₁) (vBoxPtR2D v_k d_k ρ_d e_R z₁)
        (sliceEdgePt2D z₁ e_L) (sliceEdgePt2D z₁ e_R)
        (vBoxPtL2D v_k d_k ρ_d e_L z₂) (vBoxPtR2D v_k d_k ρ_d e_R z₂)
        (sliceEdgePt2D z₂ e_L) (sliceEdgePt2D z₂ e_R)
        (down_u.map (fun u => sliceEdgePt2D z₁ (u, v_k)))
        (down_u.map (fun u => sliceEdgePt2D z₂ (u, v_k)))
        (ext_rest.map (sliceEdgePt2D z₁)) (ext_rest.map (sliceEdgePt2D z₂))
        (by simp [hdown_len]) (by simp) (by simp) hParP ?_ ?_
        (hPosRatio hτR₁ hτR₂ (hRayEnds z₁).2 (hRayEnds z₂).2)
        (hPosRatio hτL₁ hτL₂ (hRayEnds z₁).1 (hRayEnds z₂).1)
      · intro h1 h2
        simp only [List.getElem_map, hdown0 (by omega)]
        exact hPosRatio hηL₁_pos hηL₂_pos hηL₁_eq hηL₂_eq
      · intro h1 h2
        have hi1_eq : (down_u.map (fun u => sliceEdgePt2D z₁ (u, v_k))).length - 1 =
            down_u.length - 1 := by simp
        have hi2_eq : (down_u.map (fun u => sliceEdgePt2D z₂ (u, v_k))).length - 1 =
            down_u.length - 1 := by simp
        rw [hGetFull rfl hi1_eq h1 (by simp; omega),
            hGetFull rfl hi2_eq h2 (by simp; omega)]
        simp only [List.getElem_map, hdownL (by omega)]
        exact hPosRatio hηR₁_pos hηR₂_pos hηR₁_eq hηR₂_eq
    · intro θ hθ
      dsimp only
      rw [← hQ₁_exp, ← hQ₂_exp, hLerpQlo z₁ z₂ θ]
      let z_θ := (1 - θ) * z₁ + θ * z₂
      have hz_θ_Ico : z_θ ∈ Set.Ico (v_k 2 - ε_k) (v_k 2) := by
        have h1 : θ * z₁ ≤ θ * z₂ := mul_le_mul_of_nonneg_left (le_of_lt hz₁₂) hθ.1
        have h2 : (1 - θ) * z₁ ≤ (1 - θ) * z₂ :=
          mul_le_mul_of_nonneg_left (le_of_lt hz₁₂) (by linarith [hθ.2])
        exact ⟨by dsimp only [z_θ]; linarith [hz₁_Icc.1],
               by dsimp only [z_θ]; linarith [hz₂_lt]⟩
      obtain ⟨hSimpQθ, hEdgeQθ, _⟩ := hLoProps z_θ hz_θ_Ico
      have hOrigθ := (hFlowP_orig.2.2.2.2.2.2.2 θ hθ).2
      rw [hLerpMapEdges C_lo' z₁ z₂ θ] at hOrigθ
      change IsSimplePoly2D (vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest z_θ) ∧
        surfCarrier K ∩ {y : R3 | y 2 = z_θ} =
          liftPt2D z_θ '' polyEdgeSet2D (vBoxQlo v_k d_k ρ_d e_L e_R down_u ext_rest z_θ)
      refine ⟨hSimpQθ, ?_⟩
      rw [hEdgeQθ, ← hClo'_edge z_θ]
      exact hOrigθ
  · 
    let z₁ : ℝ := v_k 2 + ε₁
    let z₂ : ℝ := v_k 2 + ε
    have hz₁_gt : v_k 2 < z₁ := by dsimp only [z₁]; linarith [hε₁.1]
    have hz₁₂ : z₁ < z₂ := by dsimp only [z₁, z₂]; linarith [hε₁.2]
    have hz₂_lt : z₂ < z_next := by dsimp only [z₂]; linarith [hz_next_gap, hε.2, hε_k]
    have hz₁_Icc : z₁ ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) :=
      ⟨by dsimp only [z₁]; linarith [hε₁.1, hε_k], by dsimp only [z₁]; linarith [hε₁.2, hε.2]⟩
    have hz₂_Icc : z₂ ∈ Set.Icc (v_k 2 - ε_k) (v_k 2 + ε_k) :=
      ⟨by dsimp only [z₂]; linarith [hε.1, hε_k], by dsimp only [z₂]; linarith [hε.2]⟩
    have hFlowP_orig := hSlabBuilder (v_k 2) z_next z₁ z₂ C_hi' hChi' hz₁_gt hz₁₂ hz₂_lt
    have hFlowP := hFlowP_orig
    rw [hChi'_map z₁, hChi'_map z₂] at hFlowP
    rcases hFlowP with ⟨_, _, _, _, hBndP₁, hBndP₂, hParP, _⟩
    rcases hBoxZ z₁ hz₁_Icc with
      ⟨hτL₁, hτR₁, _, _, _, _, _, _, _, _, _, _, _, _, _, hup_in₁⟩
    rcases hBoxZ z₂ hz₂_Icc with
      ⟨hτL₂, hτR₂, _, _, _, _, _, _, _, _, _, _, _, _, _, hup_in₂⟩
    have hmem_eL_up : e_L.2 ∈ up_w := by
      rw [← hup0 (by omega)]; exact List.getElem_mem _
    have hmem_eR_up : e_R.2 ∈ up_w := by
      rw [← hupL (by omega)]; exact List.getElem_mem _
    obtain ⟨⟨ηL₁, hηL₁_pos, hηL₁_eq⟩, ⟨ηR₁, hηR₁_pos, hηR₁_eq⟩, _, _⟩ :=
      hBoxExitRay z₁ (sliceEdgePt2D z₁ (v_k, e_L.2)) (sliceEdgePt2D z₁ (v_k, e_R.2))
        ((e_L.2 2 - z₁) / (e_L.2 2 - v_k 2)) ((e_R.2 2 - z₁) / (e_R.2 2 - v_k 2))
        hz₁_Icc (hup_in₁ hz₁_gt e_L.2 hmem_eL_up)
        (hup_in₁ hz₁_gt e_R.2 hmem_eR_up)
        (hChordHi z₁ e_L heL1_lt heL2_gt) (hChordHi z₁ e_R heR1_lt heR2_gt)
    obtain ⟨⟨ηL₂, hηL₂_pos, hηL₂_eq⟩, ⟨ηR₂, hηR₂_pos, hηR₂_eq⟩, _, _⟩ :=
      hBoxExitRay z₂ (sliceEdgePt2D z₂ (v_k, e_L.2)) (sliceEdgePt2D z₂ (v_k, e_R.2))
        ((e_L.2 2 - z₂) / (e_L.2 2 - v_k 2)) ((e_R.2 2 - z₂) / (e_R.2 2 - v_k 2))
        hz₂_Icc (hup_in₂ (by linarith) e_L.2 hmem_eL_up)
        (hup_in₂ (by linarith) e_R.2 hmem_eR_up)
        (hChordHi z₂ e_L heL1_lt heL2_gt) (hChordHi z₂ e_R heR1_lt heR2_gt)
    change ValidSlabPolygonFlow (surfCarrier K) R₀ z₁ z₂
      (vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest z₁)
      (vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest z₂)
    have hQ₁_exp := hQhi_eq z₁
    have hQ₂_exp := hQhi_eq z₂
    rw [hQ₁_exp, hQ₂_exp]
    refine ⟨hR₀, hz₁₂, by simp, by simp; omega, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (((rfl | hpF) | (rfl | rfl)) | hpE) | rfl
      · exact (haLaR_bnd z₁ hz₁_Icc).1
      · exact hBndP₁ p (by simp [hpF])
      · exact (haLaR_bnd z₁ hz₁_Icc).2
      · exact hBndP₁ _ (by simp)
      · exact hBndP₁ p (by simp [hpE])
      · exact hBndP₁ _ (by simp)
    · intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (((rfl | hpF) | (rfl | rfl)) | hpE) | rfl
      · exact (haLaR_bnd z₂ hz₂_Icc).1
      · exact hBndP₂ p (by simp [hpF])
      · exact (haLaR_bnd z₂ hz₂_Icc).2
      · exact hBndP₂ _ (by simp)
      · exact hBndP₂ p (by simp [hpE])
      · exact hBndP₂ _ (by simp)
    · refine hParSubdiv
        (vBoxPtL2D v_k d_k ρ_d e_L z₁) (vBoxPtR2D v_k d_k ρ_d e_R z₁)
        (sliceEdgePt2D z₁ e_L) (sliceEdgePt2D z₁ e_R)
        (vBoxPtL2D v_k d_k ρ_d e_L z₂) (vBoxPtR2D v_k d_k ρ_d e_R z₂)
        (sliceEdgePt2D z₂ e_L) (sliceEdgePt2D z₂ e_R)
        (up_w.map (fun w => sliceEdgePt2D z₁ (v_k, w)))
        (up_w.map (fun w => sliceEdgePt2D z₂ (v_k, w)))
        (ext_rest.map (sliceEdgePt2D z₁)) (ext_rest.map (sliceEdgePt2D z₂))
        (by simp [hup_len]) (by simp) (by simp) hParP ?_ ?_
        (hPosRatio hτR₁ hτR₂ (hRayEnds z₁).2 (hRayEnds z₂).2)
        (hPosRatio hτL₁ hτL₂ (hRayEnds z₁).1 (hRayEnds z₂).1)
      · intro h1 h2
        simp only [List.getElem_map, hup0 (by omega)]
        exact hPosRatio hηL₁_pos hηL₂_pos hηL₁_eq hηL₂_eq
      · intro h1 h2
        have hi1_eq : (up_w.map (fun w => sliceEdgePt2D z₁ (v_k, w))).length - 1 =
            up_w.length - 1 := by simp
        have hi2_eq : (up_w.map (fun w => sliceEdgePt2D z₂ (v_k, w))).length - 1 =
            up_w.length - 1 := by simp
        rw [hGetFull rfl hi1_eq h1 (by simp; omega),
            hGetFull rfl hi2_eq h2 (by simp; omega)]
        simp only [List.getElem_map, hupL (by omega)]
        exact hPosRatio hηR₁_pos hηR₂_pos hηR₁_eq hηR₂_eq
    · intro θ hθ
      dsimp only
      rw [← hQ₁_exp, ← hQ₂_exp, hLerpQhi z₁ z₂ θ]
      let z_θ := (1 - θ) * z₁ + θ * z₂
      have hz_θ_Ioc : z_θ ∈ Set.Ioc (v_k 2) (v_k 2 + ε_k) := by
        have h1 : θ * z₁ ≤ θ * z₂ := mul_le_mul_of_nonneg_left (le_of_lt hz₁₂) hθ.1
        have h2 : (1 - θ) * z₁ ≤ (1 - θ) * z₂ :=
          mul_le_mul_of_nonneg_left (le_of_lt hz₁₂) (by linarith [hθ.2])
        exact ⟨by dsimp only [z_θ]; linarith [hz₁_gt],
               by dsimp only [z_θ]; linarith [hz₂_Icc.2]⟩
      obtain ⟨hSimpQθ, hEdgeQθ, _⟩ := hHiProps z_θ hz_θ_Ioc
      have hOrigθ := (hFlowP_orig.2.2.2.2.2.2.2 θ hθ).2
      rw [hLerpMapEdges C_hi' z₁ z₂ θ] at hOrigθ
      change IsSimplePoly2D (vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest z_θ) ∧
        surfCarrier K ∩ {y : R3 | y 2 = z_θ} =
          liftPt2D z_θ '' polyEdgeSet2D (vBoxQhi v_k d_k ρ_d e_L e_R up_w ext_rest z_θ)
      refine ⟨hSimpQθ, ?_⟩
      rw [hEdgeQθ, ← hChi'_edge z_θ]
      exact hOrigθ

