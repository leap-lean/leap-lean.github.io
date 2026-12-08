import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part23

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem c2_window_edge_cycles_and_surf_split (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ L : ℕ) (w : ℕ → ℕ) (δ_win : ℝ)
    (hR : 2 ≤ R)
    (hBdy : ∀ u, hexPolarNumIntVerts R ≤ u → u < hexPolarNumVerts R → (X u).2 = 0)
    (hDirNd : (hexPolarDirEdges R).Nodup)
    (hDirRev : ∀ e ∈ hexPolarDirEdges R,
      (hexPolarNumIntVerts R ≤ e.1 ∧ hexPolarNumIntVerts R ≤ e.2) ∨
      (e.2, e.1) ∈ hexPolarDirEdges R)
    (hDesc : ∀ u : ℕ, 0 < u → u < hexPolarNumVerts R →
      ∃ u' < u, ∃ T ∈ hexPolarTriangles R,
        u ∈ [T.1, T.2.1, T.2.2] ∧ u' ∈ [T.1, T.2.1, T.2.2])
    (hTriV : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧
      T.2.2 < hexPolarNumVerts R ∧ List.Nodup [T.1, T.2.1, T.2.2])
    (hTriDet : ∀ T ∈ hexPolarTriangles R,
      0 < ((hexPolarPoint R 0 T.2.1).1 - (hexPolarPoint R 0 T.1).1) *
            ((hexPolarPoint R 0 T.2.2).2 - (hexPolarPoint R 0 T.1).2) -
          ((hexPolarPoint R 0 T.2.1).2 - (hexPolarPoint R 0 T.1).2) *
            ((hexPolarPoint R 0 T.2.2).1 - (hexPolarPoint R 0 T.1).1))
    (hv₀ : v₀ < hexPolarNumIntVerts R)
    (h_hi : ∃ v_hi < hexPolarNumIntVerts R, (X v₀).2 < (X v_hi).2)
    (hδ_pos : 0 < δ_win) (hδ_lt : δ_win < (X v₀).2)
    (h_sep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|)
    (hL : L ∈ Set.Icc 1 5)
    (hw_nd : ((List.range 6).map w).Nodup)
    (hw_lt : ∀ m < 6, w m < hexPolarNumVerts R ∧ w m ≠ v₀)
    (hw_lo : ∀ m < L, (X (w m)).2 < (X v₀).2 - δ_win)
    (hw_hi : ∀ m, L ≤ m → m < 6 → (X v₀).2 + δ_win < (X (w m)).2)
    (hStarMem : ∀ m < 6,
      (v₀, w m, w ((m + 1) % 6)) ∈ hexPolarTriangles R ∨
      (w ((m + 1) % 6), v₀, w m) ∈ hexPolarTriangles R ∨
      (w m, w ((m + 1) % 6), v₀) ∈ hexPolarTriangles R)
    (hStarChar : ∀ T ∈ hexPolarTriangles R,
      v₀ ∈ [T.1, T.2.1, T.2.2] ↔
        ∃ m < 6,
          T = (v₀, w m, w ((m + 1) % 6)) ∨
          T = (w ((m + 1) % 6), v₀, w m) ∨
          T = (w m, w ((m + 1) % 6), v₀))
    (hTransComp : ∀ (t : ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)),
      p ∈ activeTransitionPairs R X t →
      sublevelCompIdx R X t p.1.2 = sublevelCompIdx R X t p.2.2) :
    let e_in := (w 5, w 0)
    let e_out := (w L, w (L - 1))
    let t_star := (X v₀).2
    ∃ (R_mid : List (ℕ × ℕ)) (extCycs : List (List (ℕ × ℕ))),
      (∀ e ∈ R_mid ++ [e_in, e_out] ++ extCycs.flatMap id,
        e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R ∧
        e.1 ≠ v₀ ∧ e.2 ≠ v₀ ∧
        t_star + δ_win < (X e.1).2 ∧ (X e.2).2 < t_star - δ_win) ∧
      (R_mid ++ [e_in, e_out] ++ extCycs.flatMap id).Nodup ∧
      (∀ cyc ∈ extCycs, 3 ≤ cyc.length) ∧
      (let arc_ext := [e_out] ++ R_mid ++ [e_in]
       ∀ r < R_mid.length + 1,
         let e := arc_ext.getD r (0, 0)
         let e' := arc_ext.getD (r + 1) (0, 0)
         ∃ T ∈ hexPolarTriangles R,
           v₀ ∉ [T.1, T.2.1, T.2.2] ∧
           e ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
           (e'.2, e'.1) ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
           (X e.1).2 > t_star ∧ t_star > (X e.2).2 ∧
           (X e'.1).2 > t_star ∧ t_star > (X e'.2).2) ∧
      (∀ cyc ∈ extCycs, ∀ k : Fin cyc.length,
         let e := cyc[k.val]'k.isLt
         let e' := cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
         ∃ T ∈ hexPolarTriangles R,
           v₀ ∉ [T.1, T.2.1, T.2.2] ∧
           e ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
           (e'.2, e'.1) ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
           (X e.1).2 > t_star ∧ t_star > (X e.2).2 ∧
           (X e'.1).2 > t_star ∧ t_star > (X e'.2).2) ∧
      (∀ η ∈ Set.Ioo (0 : ℝ) δ_win,
        let t_m := t_star - η
        let t_p := t_star + η
        let spokes_m := (List.range L).map (fun m => (v₀, w m))
        let spokes_p := (List.range (6 - L)).map (fun r => (w (5 - r), v₀))
        let tgt_m := (R_mid ++ [e_in] ++ spokes_m ++ [e_out]) :: extCycs
        let tgt_p := (R_mid ++ [e_in] ++ spokes_p ++ [e_out]) :: extCycs
        ∃ (hLen_m : (rawSliceEdgeCycles R X t_m).length = extCycs.length + 1)
          (hLen_p : (rawSliceEdgeCycles R X t_p).length = extCycs.length + 1)
          (σ_m σ_p : Equiv.Perm (Fin (extCycs.length + 1)))
          (u_rep : Fin (extCycs.length + 1) → ℕ),
          ∀ i : Fin (extCycs.length + 1),
            (∃ A B : List (ℕ × ℕ),
              (rawSliceEdgeCycles R X t_m)[(σ_m i).val]'(Nat.lt_of_lt_of_eq (σ_m i).isLt hLen_m.symm) = A ++ B ∧
              tgt_m[i.val]'i.isLt = B ++ A) ∧
            (∃ A B : List (ℕ × ℕ),
              (rawSliceEdgeCycles R X t_p)[(σ_p i).val]'(Nat.lt_of_lt_of_eq (σ_p i).isLt hLen_p.symm) = A ++ B ∧
              tgt_p[i.val]'i.isLt = B ++ A) ∧
            u_rep i < hexPolarNumVerts R ∧
            u_rep i ≠ v₀ ∧
            (X (u_rep i)).2 < t_star ∧
            (rawSliceSurfComps R X t_m).getD (σ_m i).val 0 = sublevelCompIdx R X t_m (u_rep i) ∧
            (rawSliceSurfComps R X t_p).getD (σ_p i).val 0 = sublevelCompIdx R X t_p (u_rep i)) :=
by
  
  have getElem_idx_eq : ∀ {α : Type} (l : List α) {i j : ℕ}
      (hi : i < l.length) (hj : j < l.length), i = j → l[i]'hi = l[j]'hj := by
    intro _ _ _ _ _ _ h; subst h; rfl

  have getElem_list_eq : ∀ {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
      (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i]'h₁ = l₂[i]'h₂ := by
    intro _ _ _ h _ _ _; subst h; rfl

  have getElem_app_l : ∀ {α : Type} (l₁ l₂ : List α) (i : ℕ)
      (h₁ : i < l₁.length) (h : i < (l₁ ++ l₂).length), (l₁ ++ l₂)[i]'h = l₁[i]'h₁ := by
    intro _ _ _ _ h₁ _; exact List.getElem_append_left h₁

  have getElem_app_r : ∀ {α : Type} (l₁ l₂ : List α) (i : ℕ)
      (hge : l₁.length ≤ i) (h : i < (l₁ ++ l₂).length) (h₂ : i - l₁.length < l₂.length),
      (l₁ ++ l₂)[i]'h = l₂[i - l₁.length]'h₂ := by
    intro _ _ _ _ hge _ _; exact List.getElem_append_right hge

  have getElem_take_eq : ∀ {α : Type} (l : List α) (n i : ℕ)
      (hi : i < (l.take n).length) (hil : i < l.length), (l.take n)[i]'hi = l[i]'hil := by
    intro _ _ _ _ _ _; exact List.getElem_take

  have getElem_drop_eq : ∀ {α : Type} (l : List α) (n i : ℕ)
      (hi : i < (l.drop n).length) (hil : n + i < l.length),
      (l.drop n)[i]'hi = l[n + i]'hil := by
    intro _ _ _ _ _ _; exact List.getElem_drop

  have drop_cons_getElem : ∀ {α : Type} (l : List α) (i : ℕ) (hi : i < l.length),
      l.drop i = l[i]'hi :: l.drop (i + 1) := by
    intro _ _ _ hi; exact List.drop_eq_getElem_cons hi

  have perm_swap_mid : ∀ {α : Type} (A B C : List α),
      List.Perm (A ++ B ++ C) (A ++ C ++ B) := by
    intro α A B C
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left A List.perm_append_comm

  
  
  
  have s1_orbit_surgery : ∀ (eds_m eds_p : List (ℕ × ℕ))
      (nxt_m nxt_p : (ℕ × ℕ) → (ℕ × ℕ))
      (spokes_m spokes_p : List (ℕ × ℕ))
      (e_in e_out : ℕ × ℕ),
      eds_m.Nodup →
      (∀ e ∈ eds_m, nxt_m e ∈ eds_m) →
      (∀ e₁ ∈ eds_m, ∀ e₂ ∈ eds_m, nxt_m e₁ = nxt_m e₂ → e₁ = e₂) →
      (∀ e ∈ eds_m, nxt_m e ≠ e ∧ nxt_m (nxt_m e) ≠ e) →
      eds_p.Nodup →
      (∀ e ∈ eds_p, nxt_p e ∈ eds_p) →
      (∀ e₁ ∈ eds_p, ∀ e₂ ∈ eds_p, nxt_p e₁ = nxt_p e₂ → e₁ = e₂) →
      (∀ e ∈ eds_p, nxt_p e ≠ e ∧ nxt_p (nxt_p e) ≠ e) →
      ∀ (hSp_m_ne : 1 ≤ spokes_m.length) (hSp_p_ne : 1 ≤ spokes_p.length),
      spokes_p.Nodup →
      e_in ≠ e_out →
      (e_in ∈ eds_m ∧ e_in ∉ spokes_m) →
      (e_out ∈ eds_m ∧ e_out ∉ spokes_m) →
      (∀ e ∈ spokes_m, e ∈ eds_m) →
      (∀ e ∈ spokes_p, e ∈ eds_p) →
      (∀ e : ℕ × ℕ, (e ∈ eds_m ∧ e ∉ spokes_m) ↔ (e ∈ eds_p ∧ e ∉ spokes_p)) →
      nxt_m e_in = spokes_m[0]'hSp_m_ne →
      (∀ r, (hr : r + 1 < spokes_m.length) →
        nxt_m (spokes_m[r]'(Nat.lt_of_succ_lt hr)) = spokes_m[r + 1]'hr) →
      nxt_m (spokes_m[spokes_m.length - 1]'(Nat.sub_lt hSp_m_ne zero_lt_one)) = e_out →
      nxt_p e_in = spokes_p[0]'hSp_p_ne →
      (∀ r, (hr : r + 1 < spokes_p.length) →
        nxt_p (spokes_p[r]'(Nat.lt_of_succ_lt hr)) = spokes_p[r + 1]'hr) →
      nxt_p (spokes_p[spokes_p.length - 1]'(Nat.sub_lt hSp_p_ne zero_lt_one)) = e_out →
      (∀ e ∈ eds_m, e ∉ spokes_m → e ≠ e_in → nxt_p e = nxt_m e) →
      let cycs_m := collectEdgeCyclesAux nxt_m eds_m.length eds_m.length eds_m
      let cycs_p := collectEdgeCyclesAux nxt_p eds_p.length eds_p.length eds_p
      ∃ (R_mid : List (ℕ × ℕ)) (extCycs : List (List (ℕ × ℕ)))
        (hLen_m : cycs_m.length = extCycs.length + 1)
        (hLen_p : cycs_p.length = extCycs.length + 1)
        (σ_m σ_p : Equiv.Perm (Fin (extCycs.length + 1))),
        (∀ e ∈ R_mid ++ [e_in, e_out] ++ extCycs.flatMap id, e ∈ eds_m ∧ e ∉ spokes_m) ∧
        (R_mid ++ [e_in, e_out] ++ extCycs.flatMap id).Nodup ∧
        (∀ cyc ∈ extCycs, 3 ≤ cyc.length) ∧
        (let arc_ext := [e_out] ++ R_mid ++ [e_in]
         ∀ r < R_mid.length + 1,
           let e := arc_ext.getD r (0, 0)
           e ∈ eds_m ∧ e ∉ spokes_m ∧ e ≠ e_in ∧ arc_ext.getD (r + 1) (0, 0) = nxt_m e) ∧
        (∀ cyc ∈ extCycs, ∀ k : Fin cyc.length,
           let e := cyc[k.val]'k.isLt
           e ∈ eds_m ∧ e ∉ spokes_m ∧ e ≠ e_in ∧
           cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = nxt_m e) ∧
        (∀ cyc ∈ cycs_m,
           ∀ k : Fin cyc.length,
             cyc[k.val]'k.isLt ∈ eds_m ∧
             cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
               nxt_m (cyc[k.val]'k.isLt)) ∧
        (∀ cyc ∈ cycs_p,
           ∀ k : Fin cyc.length,
             cyc[k.val]'k.isLt ∈ eds_p ∧
             cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
               nxt_p (cyc[k.val]'k.isLt)) ∧
        (let tgt_m := (R_mid ++ [e_in] ++ spokes_m ++ [e_out]) :: extCycs
         let tgt_p := (R_mid ++ [e_in] ++ spokes_p ++ [e_out]) :: extCycs
         ∀ i : Fin (extCycs.length + 1),
           (∃ A B : List (ℕ × ℕ),
             cycs_m[(σ_m i).val]'(Nat.lt_of_lt_of_eq (σ_m i).isLt hLen_m.symm) = A ++ B ∧
             tgt_m[i.val]'i.isLt = B ++ A) ∧
           (∃ A B : List (ℕ × ℕ),
             cycs_p[(σ_p i).val]'(Nat.lt_of_lt_of_eq (σ_p i).isLt hLen_p.symm) = A ++ B ∧
             tgt_p[i.val]'i.isLt = B ++ A)) := by
    intro eds_m eds_p nxt_m nxt_p spokes_m spokes_p e_in e_out
      hNd_m hMaps_m hInj_m hNoShort_m hNd_p hMaps_p hInj_p hNoShort_p
      hSp_m_ne hSp_p_ne hSp_p_nd he_ne he_in_m he_out_m hSp_m_sub hSp_p_sub hExtEq
      hChain_m_in hChain_m_mid hChain_m_out hChain_p_in hChain_p_mid hChain_p_out hNxtAgree

    
    have hOrbitEngine : ∀ (eds : List (ℕ × ℕ)) (nxt : (ℕ × ℕ) → (ℕ × ℕ)),
        eds.Nodup →
        (∀ e ∈ eds, nxt e ∈ eds) →
        (∀ e₁ ∈ eds, ∀ e₂ ∈ eds, nxt e₁ = nxt e₂ → e₁ = e₂) →
        (∀ e ∈ eds, nxt e ≠ e ∧ nxt (nxt e) ≠ e) →
        let cycs := collectEdgeCyclesAux nxt eds.length eds.length eds
        (∀ m : ℕ, ∀ e ∈ eds, (nxt^[m]) e ∈ eds) ∧
        (∀ m : ℕ, ∀ x ∈ eds, ∀ y ∈ eds, (nxt^[m]) x = (nxt^[m]) y → x = y) ∧
        (∀ cyc ∈ cycs,
          3 ≤ cyc.length ∧
          cyc.Nodup ∧
          (∀ k : Fin cyc.length,
            cyc[k.val]'k.isLt ∈ eds ∧
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              nxt (cyc[k.val]'k.isLt))) ∧
        (cycs.flatMap id).Nodup ∧
        (∀ x : ℕ × ℕ, x ∈ cycs.flatMap id ↔ x ∈ eds) ∧
        (∀ tgt : List (List (ℕ × ℕ)),
          (tgt.flatMap id).Nodup →
          (∀ x : ℕ × ℕ, x ∈ tgt.flatMap id ↔ x ∈ eds) →
          (∀ C' ∈ tgt, 1 ≤ C'.length ∧
            ∀ k : Fin C'.length,
              C'[(k.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
                nxt (C'[k.val]'k.isLt)) →
          ∃ (hLen : cycs.length = tgt.length) (σ : Equiv.Perm (Fin tgt.length)),
            ∀ i : Fin tgt.length,
              ∃ A B : List (ℕ × ℕ),
                cycs[(σ i).val]'(Nat.lt_of_lt_of_eq (σ i).isLt hLen.symm) = A ++ B ∧
                tgt[i.val]'i.isLt = B ++ A) := by
      intro eds nxt hEdsNd hMaps hInj hNoShort
      let M := eds.length
      have hIterMem : ∀ (m : ℕ), ∀ e ∈ eds, (nxt^[m]) e ∈ eds := by
        intro m
        induction m with
        | zero => intro e he; exact he
        | succ m ih => intro e he; rw [Function.iterate_succ_apply']; exact hMaps _ (ih e he)

      have hIterInj : ∀ (m : ℕ), ∀ x ∈ eds, ∀ y ∈ eds, (nxt^[m]) x = (nxt^[m]) y → x = y := by
        intro m
        induction m with
        | zero => intro x _ y _ h; exact h
        | succ m ih =>
          intro x hx y hy h
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
          exact ih x hx y hy (hInj _ (hIterMem m x hx) _ (hIterMem m y hy) h)

      have hTraceSpec : ∀ e ∈ eds,
          let cyc := traceEdgeCycle nxt e M e
          3 ≤ cyc.length ∧
          e ∈ cyc ∧
          cyc.Nodup ∧
          (∀ k : Fin cyc.length,
            cyc[k.val]'k.isLt ∈ eds ∧
            cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
              nxt (cyc[k.val]'k.isLt)) ∧
          (∀ rem : List (ℕ × ℕ),
            (∀ z ∈ rem, z ∈ eds) →
            (∀ z ∈ rem, nxt z ∈ rem) →
            e ∈ rem →
            (∀ x ∈ cyc, x ∈ rem) ∧
            (∀ z ∈ rem, z ∈ cyc ↔ nxt z ∈ cyc)) := by
        intro e he
        have hCardLt : eds.toFinset.card < (Finset.range (M + 1)).card := by
          rw [List.toFinset_card_of_nodup hEdsNd, Finset.card_range]
          exact Nat.lt_succ_self M
        have hMapsFin : Set.MapsTo (fun k => (nxt^[k]) e) (Finset.range (M + 1)) eds.toFinset := by
          intro k _
          exact List.mem_toFinset.mpr (hIterMem k e he)
        obtain ⟨a, ha_mem, b, hb_mem, hab_ne, hab_eq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hCardLt hMapsFin
        rw [Finset.mem_range] at ha_mem hb_mem
        have hExBdd : ∃ d : ℕ, 1 ≤ d ∧ d ≤ M ∧ (nxt^[d]) e = e := by
          rcases lt_or_gt_of_ne hab_ne with hlt | hgt
          · refine ⟨b - a, by omega, by omega, ?_⟩
            have hb_eq : b = a + (b - a) := by omega
            rw [hb_eq, Function.iterate_add_apply] at hab_eq
            exact (hIterInj a e he _ (hIterMem (b - a) e he) hab_eq).symm
          · refine ⟨a - b, by omega, by omega, ?_⟩
            have ha_eq : a = b + (a - b) := by omega
            rw [ha_eq, Function.iterate_add_apply] at hab_eq
            exact hIterInj b _ (hIterMem (a - b) e he) e he hab_eq
        rcases hExBdd with ⟨d₀, hd₀_ge1, hd₀_leM, hd₀_per⟩
        obtain ⟨p, hp_ge1, hp_leM, hp_per, hp_min⟩ :
            ∃ p : ℕ, 1 ≤ p ∧ p ≤ M ∧ (nxt^[p]) e = e ∧
              (∀ m : ℕ, 1 ≤ m → m < p → (nxt^[m]) e ≠ e) := by
          have hExPer : ∃ m : ℕ, 1 ≤ m ∧ (nxt^[m]) e = e := ⟨d₀, hd₀_ge1, hd₀_per⟩
          let instDec : DecidablePred (fun m : ℕ => 1 ≤ m ∧ (nxt^[m]) e = e) := Classical.decPred _
          refine ⟨@Nat.find _ instDec hExPer, (@Nat.find_spec _ instDec hExPer).1,
            le_trans (@Nat.find_min' _ instDec hExPer _ ⟨hd₀_ge1, hd₀_per⟩) hd₀_leM,
            (@Nat.find_spec _ instDec hExPer).2, ?_⟩
          intro m hm1 hmlt hper
          exact @Nat.find_min _ instDec hExPer _ hmlt ⟨hm1, hper⟩
        have hp_ge3 : 3 ≤ p := by
          obtain ⟨hn1, hn2⟩ := hNoShort e he
          by_contra hlt3
          have hp_cases : p = 1 ∨ p = 2 := by omega
          rcases hp_cases with hp1 | hp2
          · rw [hp1] at hp_per; exact hn1 hp_per
          · rw [hp2] at hp_per; exact hn2 hp_per
        have hTraceInd : ∀ d : ℕ, d < p → ∀ fuel : ℕ, d + 1 ≤ fuel →
            traceEdgeCycle nxt e fuel ((nxt^[p - 1 - d]) e) =
              (List.range (d + 1)).map (fun m => (nxt^[p - 1 - d + m]) e) := by
          intro d
          induction d with
          | zero =>
            intro _ fuel hfuel
            cases fuel with
            | zero => omega
            | succ f =>
              have hnext : nxt ((nxt^[p - 1]) e) = e := by
                calc nxt ((nxt^[p - 1]) e)
                    = (nxt^[p - 1 + 1]) e := (Function.iterate_succ_apply' nxt (p - 1) e).symm
                  _ = (nxt^[p]) e := by rw [show p - 1 + 1 = p by omega]
                  _ = e := hp_per
              simp [traceEdgeCycle, hnext, List.range_one]
          | succ d ih =>
            intro hd_lt fuel hfuel
            cases fuel with
            | zero => omega
            | succ f =>
              have hk_succ : p - 1 - (d + 1) + 1 = p - 1 - d := by omega
              have hcur' : nxt ((nxt^[p - 1 - (d + 1)]) e) = (nxt^[p - 1 - d]) e := by
                calc nxt ((nxt^[p - 1 - (d + 1)]) e)
                    = (nxt^[p - 1 - (d + 1) + 1]) e :=
                      (Function.iterate_succ_apply' nxt (p - 1 - (d + 1)) e).symm
                  _ = (nxt^[p - 1 - d]) e := by rw [hk_succ]
              have hne : (nxt^[p - 1 - d]) e ≠ e := hp_min (p - 1 - d) (by omega) (by omega)
              have hbeq : ((nxt^[p - 1 - d]) e == e) = false := beq_eq_false_iff_ne.mpr hne
              have hrec := ih (by omega) f (by omega)
              have hlhs : traceEdgeCycle nxt e (f + 1) ((nxt^[p - 1 - (d + 1)]) e) =
                  (nxt^[p - 1 - (d + 1)]) e ::
                    (List.range (d + 1)).map (fun m => (nxt^[p - 1 - d + m]) e) := by
                dsimp only [traceEdgeCycle]
                rw [hcur', hbeq]
                simp only [Bool.false_eq_true, ↓reduceIte, hrec]
              have hrhs : (List.range (d + 1 + 1)).map (fun m => (nxt^[p - 1 - (d + 1) + m]) e) =
                  (nxt^[p - 1 - (d + 1)]) e ::
                    (List.range (d + 1)).map (fun m => (nxt^[p - 1 - d + m]) e) := by
                rw [List.range_succ_eq_map, List.map_cons, List.map_map]
                simp only [Nat.add_zero]
                congr 1
                apply List.map_congr_left
                intro m _
                dsimp only [Function.comp]
                have hidx : p - 1 - (d + 1) + (m + 1) = p - 1 - d + m := by omega
                rw [hidx]
              exact hlhs.trans hrhs.symm
        have hCycEq : traceEdgeCycle nxt e M e = (List.range p).map (fun m => (nxt^[m]) e) := by
          have h := hTraceInd (p - 1) (by omega) M (by omega)
          have hsub0 : p - 1 - (p - 1) = 0 := by omega
          have hsub1 : p - 1 + 1 = p := by omega
          rw [hsub0, hsub1] at h
          simpa only [Function.iterate_zero_apply, zero_add] using h
        dsimp only
        rw [hCycEq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [List.length_map, List.length_range]; exact hp_ge3
        · rw [List.mem_map]
          exact ⟨0, List.mem_range.mpr (by omega), rfl⟩
        · rw [List.nodup_map_iff_inj_on List.nodup_range]
          intro m₁ hm₁ m₂ hm₂ heq_m
          rw [List.mem_range] at hm₁ hm₂
          rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
          · have hm₂_eq : m₂ = m₁ + (m₂ - m₁) := by omega
            rw [hm₂_eq, Function.iterate_add_apply] at heq_m
            have hper := (hIterInj m₁ e he _ (hIterMem (m₂ - m₁) e he) heq_m).symm
            exact False.elim (hp_min (m₂ - m₁) (by omega) (by omega) hper)
          · rfl
          · have hm₁_eq : m₁ = m₂ + (m₁ - m₂) := by omega
            rw [hm₁_eq, Function.iterate_add_apply] at heq_m
            have hper := hIterInj m₂ _ (hIterMem (m₁ - m₂) e he) e he heq_m
            exact False.elim (hp_min (m₁ - m₂) (by omega) (by omega) hper)
        · intro k
          have hk_p : k.val < p := by simpa only [List.length_map, List.length_range] using k.isLt
          simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
          refine ⟨hIterMem k.val e he, ?_⟩
          by_cases hk1 : k.val + 1 < p
          · rw [Nat.mod_eq_of_lt hk1, Function.iterate_succ_apply']
          · have hk_eq : k.val + 1 = p := by omega
            simp only [hk_eq, Nat.mod_self, Function.iterate_zero_apply]
            calc e = (nxt^[p]) e := hp_per.symm
              _ = (nxt^[k.val + 1]) e := by rw [hk_eq]
              _ = nxt ((nxt^[k.val]) e) := Function.iterate_succ_apply' nxt k.val e
        · intro rem hRemEds hRemMaps he_rem
          have hIterRem : ∀ m : ℕ, (nxt^[m]) e ∈ rem := by
            intro m
            induction m with
            | zero => exact he_rem
            | succ m ih => rw [Function.iterate_succ_apply']; exact hRemMaps _ ih
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
            exact hIterRem m
          · intro z hz
            constructor
            · intro hz_cyc
              rcases List.mem_map.mp hz_cyc with ⟨m, hm, rfl⟩
              rw [List.mem_range] at hm
              rw [List.mem_map]
              by_cases hm1 : m + 1 < p
              · exact ⟨m + 1, List.mem_range.mpr hm1, Function.iterate_succ_apply' nxt m e⟩
              · have hm_eq : m + 1 = p := by omega
                refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
                calc (nxt^[0]) e = e := rfl
                  _ = (nxt^[p]) e := hp_per.symm
                  _ = (nxt^[m + 1]) e := by rw [hm_eq]
                  _ = nxt ((nxt^[m]) e) := Function.iterate_succ_apply' nxt m e
            · intro hnz_cyc
              rcases List.mem_map.mp hnz_cyc with ⟨m, hm, hnz_eq⟩
              rw [List.mem_range] at hm
              rw [List.mem_map]
              by_cases hm0 : m = 0
              · refine ⟨p - 1, List.mem_range.mpr (by omega), ?_⟩
                apply hInj _ (hIterMem (p - 1) e he) _ (hRemEds z hz)
                calc nxt ((nxt^[p - 1]) e)
                    = (nxt^[p - 1 + 1]) e := (Function.iterate_succ_apply' nxt (p - 1) e).symm
                  _ = (nxt^[p]) e := by rw [show p - 1 + 1 = p by omega]
                  _ = e := hp_per
                  _ = (nxt^[m]) e := by simp [hm0]
                  _ = nxt z := hnz_eq
              · refine ⟨m - 1, List.mem_range.mpr (by omega), ?_⟩
                apply hInj _ (hIterMem (m - 1) e he) _ (hRemEds z hz)
                calc nxt ((nxt^[m - 1]) e)
                    = (nxt^[m - 1 + 1]) e := (Function.iterate_succ_apply' nxt (m - 1) e).symm
                  _ = (nxt^[m]) e := by rw [show m - 1 + 1 = m by omega]
                  _ = nxt z := hnz_eq

      have hAuxSpec : ∀ (fuel : ℕ) (rem : List (ℕ × ℕ)),
          rem.Nodup →
          rem.length ≤ fuel →
          (∀ z ∈ rem, z ∈ eds) →
          (∀ z ∈ rem, nxt z ∈ rem) →
          let cycs := collectEdgeCyclesAux nxt M fuel rem
          (∀ cyc ∈ cycs,
            (∀ x ∈ cyc, x ∈ rem) ∧
            3 ≤ cyc.length ∧
            cyc.Nodup ∧
            (∀ k : Fin cyc.length,
              cyc[k.val]'k.isLt ∈ eds ∧
              cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
                nxt (cyc[k.val]'k.isLt))) ∧
          List.Pairwise List.Disjoint cycs ∧
          (∀ x : ℕ × ℕ, x ∈ cycs.flatMap id ↔ x ∈ rem) := by
        intro fuel
        induction fuel with
        | zero =>
          intro rem _ hlen _ _
          have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil
          simp [collectEdgeCyclesAux]
        | succ fuel ih =>
          intro rem hRemNd hRemLen hRemEds hRemMaps
          cases rem with
          | nil => simp [collectEdgeCyclesAux]
          | cons e rest =>
            have he_eds : e ∈ eds := hRemEds e (by simp)
            obtain ⟨hLen3, he_cyc, hCycNd, hCycStep, hCycInv⟩ := hTraceSpec e he_eds
            obtain ⟨hCycSub, hCycBi⟩ := hCycInv (e :: rest) hRemEds hRemMaps (by simp)
            let cyc := traceEdgeCycle nxt e M e
            let rem' := (e :: rest).filter (fun x => !cyc.contains x)
            have hRem'Nd : rem'.Nodup := hRemNd.filter _
            have hRem'Len : rem'.length ≤ fuel := by
              have he_cont : cyc.contains e = true := List.contains_iff_mem.mpr he_cyc
              have hRem'Eq : rem' = rest.filter (fun x => !cyc.contains x) := by
                dsimp only [rem', List.filter]
                rw [he_cont]
                rfl
              rw [hRem'Eq]
              have h1 : (rest.filter (fun x => !cyc.contains x)).length ≤ rest.length :=
                List.length_filter_le _ _
              simp only [List.length_cons] at hRemLen
              omega
            have hRem'Sub : ∀ z ∈ rem', z ∈ e :: rest := fun z hz => (List.mem_filter.mp hz).1
            have hRem'Eds : ∀ z ∈ rem', z ∈ eds := fun z hz => hRemEds z (hRem'Sub z hz)
            have hRem'Maps : ∀ z ∈ rem', nxt z ∈ rem' := by
              intro z hz
              rcases List.mem_filter.mp hz with ⟨hz_in, hz_ncont⟩
              rw [List.mem_filter]
              refine ⟨hRemMaps z hz_in, ?_⟩
              rw [Bool.not_eq_true'] at hz_ncont ⊢
              apply Bool.eq_false_iff.mpr
              intro hcont
              have hnz_cyc : nxt z ∈ cyc := List.contains_iff_mem.mp hcont
              have hz_cyc : z ∈ cyc := (hCycBi z hz_in).mpr hnz_cyc
              have hc_true : cyc.contains z = true := List.contains_iff_mem.mpr hz_cyc
              rw [hc_true] at hz_ncont
              cases hz_ncont
            obtain ⟨ihAll, ihDisj, ihCover⟩ := ih rem' hRem'Nd hRem'Len hRem'Eds hRem'Maps
            dsimp only [collectEdgeCyclesAux]
            refine ⟨?_, ?_, ?_⟩
            · intro c hc
              rw [List.mem_cons] at hc
              rcases hc with rfl | hc_tl
              · exact ⟨hCycSub, hLen3, hCycNd, hCycStep⟩
              · obtain ⟨hc_sub', hc_len, hc_nd, hc_step⟩ := ihAll c hc_tl
                exact ⟨fun x hx => hRem'Sub x (hc_sub' x hx), hc_len, hc_nd, hc_step⟩
            · rw [List.pairwise_cons]
              refine ⟨?_, ihDisj⟩
              intro c' hc' x hx_cyc hx_c'
              have hx_rem' : x ∈ rem' := (ihAll c' hc').1 x hx_c'
              rcases List.mem_filter.mp hx_rem' with ⟨_, hx_ncont⟩
              have hx_cont : cyc.contains x = true := List.contains_iff_mem.mpr hx_cyc
              rw [hx_cont] at hx_ncont
              cases hx_ncont
            · intro x
              simp only [List.flatMap_cons, id_eq, List.mem_append]
              constructor
              · rintro (hx_cyc | hx_tl)
                · exact hCycSub x hx_cyc
                · exact hRem'Sub x ((ihCover x).mp hx_tl)
              · intro hx_er
                by_cases hx_cyc : x ∈ cyc
                · exact Or.inl hx_cyc
                · right
                  apply (ihCover x).mpr
                  rw [List.mem_filter]
                  refine ⟨hx_er, ?_⟩
                  cases hc : cyc.contains x
                  · rfl
                  · exact False.elim (hx_cyc (List.contains_iff_mem.mp hc))

      let cycs := collectEdgeCyclesAux nxt M M eds
      obtain ⟨hCycsAll, hCycsDisj, hCycsCover⟩ :=
        hAuxSpec M eds hEdsNd le_rfl (fun _ h => h) hMaps
      have hCycsFlatNd : (cycs.flatMap id).Nodup :=
        List.nodup_flatMap.mpr ⟨fun c hc => (hCycsAll c hc).2.2.1, hCycsDisj⟩
      refine ⟨hIterMem, hIterInj,
        fun c hc => ⟨(hCycsAll c hc).2.1, (hCycsAll c hc).2.2.1, (hCycsAll c hc).2.2.2⟩,
        hCycsFlatNd, hCycsCover, ?_⟩

      
      intro tgt hTgtNd hTgtMem hTgtCyc
      have hTgtEachNd : ∀ C' ∈ tgt, C'.Nodup := (List.nodup_flatMap.mp hTgtNd).1
      have hTgtDisj : List.Pairwise List.Disjoint tgt := (List.nodup_flatMap.mp hTgtNd).2

      have hSplitPair : ∀ (C C' : List (ℕ × ℕ)),
          C ∈ cycs → C' ∈ tgt →
          ∀ (k₀ : Fin C.length) (h0 : 0 < C'.length),
            C[k₀.val]'k₀.isLt = C'[0]'h0 →
            (∃ A B : List (ℕ × ℕ), C = A ++ B ∧ C' = B ++ A) ∧
            (∀ z : ℕ × ℕ, z ∈ C ↔ z ∈ C') := by
        intro C C' hC hC' k₀ h0 hk₀_eq
        let p := C.length
        let q := C'.length
        let x₀ := C'[0]'h0
        obtain ⟨_, hp3, hCNd, hCStep⟩ := hCycsAll C hC
        have hC'Nd : C'.Nodup := hTgtEachNd C' hC'
        obtain ⟨hq1, hC'Step⟩ := hTgtCyc C' hC'
        have hIterC : ∀ r : ℕ, C[(k₀.val + r) % p]'(Nat.mod_lt _ (by omega)) = (nxt^[r]) x₀ := by
          intro r
          induction r with
          | zero =>
            have hmod : (k₀.val + 0) % p = k₀.val := by
              rw [Nat.add_zero]
              exact Nat.mod_eq_of_lt k₀.isLt
            rw [getElem_idx_eq C _ k₀.isLt hmod, hk₀_eq]
            rfl
          | succ r ih =>
            let m := (k₀.val + r) % p
            have hm : m < p := Nat.mod_lt _ (by omega)
            have hmod : (k₀.val + (r + 1)) % p = (m + 1) % p := by
              rw [← Nat.add_assoc]
              exact (Nat.mod_add_mod (k₀.val + r) p 1).symm
            rw [getElem_idx_eq C _ (Nat.mod_lt _ (by omega)) hmod,
              (hCStep ⟨m, hm⟩).2, ih]
            exact (Function.iterate_succ_apply' nxt r x₀).symm
        have hIterC' : ∀ r : ℕ, C'[r % q]'(Nat.mod_lt _ (by omega)) = (nxt^[r]) x₀ := by
          intro r
          induction r with
          | zero =>
            have hmod : 0 % q = 0 := Nat.zero_mod q
            rw [getElem_idx_eq C' _ h0 hmod]
            rfl
          | succ r ih =>
            let m := r % q
            have hm : m < q := Nat.mod_lt _ (by omega)
            have hmod : (r + 1) % q = (m + 1) % q := (Nat.mod_add_mod r q 1).symm
            rw [getElem_idx_eq C' _ (Nat.mod_lt _ (by omega)) hmod,
              hC'Step ⟨m, hm⟩, ih]
            exact (Function.iterate_succ_apply' nxt r x₀).symm
        have hpq : p = q := by
          rcases lt_trichotomy p q with hlt | heq | hgt
          · have h1 : C'[p % q]'(Nat.mod_lt _ (by omega)) = C'[0]'h0 := by
              rw [hIterC' p, ← hIterC p]
              have hmod : (k₀.val + p) % p = k₀.val := by
                rw [Nat.add_mod_right]
                exact Nat.mod_eq_of_lt k₀.isLt
              rw [getElem_idx_eq C _ k₀.isLt hmod, hk₀_eq]
            have hinj := (List.Nodup.getElem_inj_iff hC'Nd).mp h1
            rw [Nat.mod_eq_of_lt hlt] at hinj
            omega
          · exact heq
          · have h1 : C[(k₀.val + q) % p]'(Nat.mod_lt _ (by omega)) = C[k₀.val]'k₀.isLt := by
              rw [hIterC q, ← hIterC' q]
              have hmod : q % q = 0 := Nat.mod_self q
              rw [getElem_idx_eq C' _ h0 hmod, ← hk₀_eq]
            have hinj := (List.Nodup.getElem_inj_iff hCNd).mp h1
            by_cases hsum : k₀.val + q < p
            · rw [Nat.mod_eq_of_lt hsum] at hinj
              omega
            · have hsub_lt : k₀.val + q - p < p := by have := k₀.isLt; omega
              have hmod : (k₀.val + q) % p = k₀.val + q - p := by
                calc (k₀.val + q) % p
                    = ((k₀.val + q - p) + p) % p := congrArg (· % p) (by omega)
                  _ = (k₀.val + q - p) % p := Nat.add_mod_right _ p
                  _ = k₀.val + q - p := Nat.mod_eq_of_lt hsub_lt
              rw [hmod] at hinj
              omega
        let A := C.take k₀.val
        let B := C.drop k₀.val
        have hCAB : C = A ++ B := (List.take_append_drop k₀.val C).symm
        have hB_len : B.length = p - k₀.val := List.length_drop
        have hA_len : A.length = k₀.val := List.length_take_of_le (le_of_lt k₀.isLt)
        have hC'BA : C' = B ++ A := by
          apply List.ext_getElem
          · rw [List.length_append, hB_len, hA_len]
            have := k₀.isLt
            dsimp only [p, q] at hpq ⊢
            omega
          · intro r hr₁ hr₂
            have hr_q : r < q := hr₁
            have hr_p : r < p := hpq ▸ hr_q
            have hCr : C'[r]'hr₁ = C[(k₀.val + r) % p]'(Nat.mod_lt _ (by omega)) := by
              have hrmod : r % q = r := Nat.mod_eq_of_lt hr_q
              rw [← getElem_idx_eq C' (Nat.mod_lt r h0) hr₁ hrmod, hIterC' r, ← hIterC r]
            rw [hCr]
            by_cases hB : r < p - k₀.val
            · have hrB : r < B.length := by rwa [hB_len]
              rw [getElem_app_l B A r hrB hr₂, getElem_drop_eq C k₀.val r hrB (by omega)]
              have hmod : (k₀.val + r) % p = k₀.val + r := Nat.mod_eq_of_lt (by omega)
              exact getElem_idx_eq C _ _ hmod
            · have hgeB : B.length ≤ r := by rw [hB_len]; omega
              have hrA : r - B.length < A.length := by
                rw [hB_len, hA_len]
                have := k₀.isLt
                omega
              rw [getElem_app_r B A r hgeB hr₂ hrA,
                getElem_take_eq C k₀.val (r - B.length) hrA (by rw [hB_len]; omega)]
              have hsub_lt : r - (p - k₀.val) < p := by omega
              have hmod : (k₀.val + r) % p = r - B.length := by
                rw [hB_len]
                have heq_sum : k₀.val + r = (r - (p - k₀.val)) + p := by
                  have := k₀.isLt; omega
                rw [heq_sum, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
              exact getElem_idx_eq C _ _ hmod
        refine ⟨⟨A, B, hCAB, hC'BA⟩, ?_⟩
        intro z
        rw [hCAB, hC'BA, List.mem_append, List.mem_append]
        exact or_comm

      have hExJ : ∀ i : Fin tgt.length,
          ∃ j : Fin cycs.length,
            (∃ A B : List (ℕ × ℕ), cycs[j.val]'j.isLt = A ++ B ∧ tgt[i.val]'i.isLt = B ++ A) ∧
            (∀ z : ℕ × ℕ, z ∈ cycs[j.val]'j.isLt ↔ z ∈ tgt[i.val]'i.isLt) := by
        intro i
        let C' := tgt[i.val]'i.isLt
        have hC'_mem : C' ∈ tgt := List.getElem_mem i.isLt
        have h0 : 0 < C'.length := (hTgtCyc C' hC'_mem).1
        let x₀ := C'[0]'h0
        have hx₀_tgt : x₀ ∈ tgt.flatMap id :=
          List.mem_flatMap.mpr ⟨C', hC'_mem, List.getElem_mem h0⟩
        have hx₀_cycs : x₀ ∈ cycs.flatMap id :=
          (hCycsCover x₀).mpr ((hTgtMem x₀).mp hx₀_tgt)
        rcases List.mem_flatMap.mp hx₀_cycs with ⟨C, hC_mem, hx₀_C⟩
        rcases List.mem_iff_getElem.mp hC_mem with ⟨j, hj, rfl⟩
        rcases List.mem_iff_getElem.mp hx₀_C with ⟨k₀, hk₀, hk₀_eq⟩
        exact ⟨⟨j, hj⟩, hSplitPair (cycs[j]'hj) C' (List.getElem_mem hj) hC'_mem ⟨k₀, hk₀⟩ h0 hk₀_eq⟩

      let f : Fin tgt.length → Fin cycs.length := fun i => Classical.choose (hExJ i)
      have hf_spec := fun i => Classical.choose_spec (hExJ i)

      have hf_inj : Function.Injective f := by
        intro i₁ i₂ heq
        have h0₁ : 0 < (tgt[i₁.val]'i₁.isLt).length :=
          (hTgtCyc _ (List.getElem_mem i₁.isLt)).1
        let x₀ := (tgt[i₁.val]'i₁.isLt)[0]'h0₁
        have hx₀_1 : x₀ ∈ tgt[i₁.val]'i₁.isLt := List.getElem_mem h0₁
        have hx₀_cyc : x₀ ∈ cycs[(f i₁).val]'(f i₁).isLt := ((hf_spec i₁).2 x₀).mpr hx₀_1
        have hx₀_cyc2 : x₀ ∈ cycs[(f i₂).val]'(f i₂).isLt := by rwa [heq] at hx₀_cyc
        have hx₀_2 : x₀ ∈ tgt[i₂.val]'i₂.isLt := ((hf_spec i₂).2 x₀).mp hx₀_cyc2
        rcases lt_trichotomy i₁.val i₂.val with hlt | hval | hgt
        · exact False.elim
            (List.pairwise_iff_getElem.mp hTgtDisj i₁.val i₂.val i₁.isLt i₂.isLt hlt hx₀_1 hx₀_2)
        · exact Fin.ext hval
        · exact False.elim
            (List.pairwise_iff_getElem.mp hTgtDisj i₂.val i₁.val i₂.isLt i₁.isLt hgt hx₀_2 hx₀_1)

      have hf_surj : Function.Surjective f := by
        intro j
        have hlen3 : 3 ≤ (cycs[j.val]'j.isLt).length :=
          (hCycsAll _ (List.getElem_mem j.isLt)).2.1
        have h0 : 0 < (cycs[j.val]'j.isLt).length := by omega
        let y₀ := (cycs[j.val]'j.isLt)[0]'h0
        have hy₀_j : y₀ ∈ cycs[j.val]'j.isLt := List.getElem_mem h0
        have hy₀_cycs : y₀ ∈ cycs.flatMap id :=
          List.mem_flatMap.mpr ⟨cycs[j.val]'j.isLt, List.getElem_mem j.isLt, hy₀_j⟩
        have hy₀_tgt : y₀ ∈ tgt.flatMap id :=
          (hTgtMem y₀).mpr ((hCycsCover y₀).mp hy₀_cycs)
        rcases List.mem_flatMap.mp hy₀_tgt with ⟨C', hC'_mem, hy₀_C'⟩
        rcases List.mem_iff_getElem.mp hC'_mem with ⟨i, hi, rfl⟩
        let idx : Fin tgt.length := ⟨i, hi⟩
        have hy₀_fi : y₀ ∈ cycs[(f idx).val]'(f idx).isLt := ((hf_spec idx).2 y₀).mpr hy₀_C'
        refine ⟨idx, ?_⟩
        rcases lt_trichotomy (f idx).val j.val with hlt | hval | hgt
        · exact False.elim
            (List.pairwise_iff_getElem.mp hCycsDisj (f idx).val j.val (f idx).isLt j.isLt hlt hy₀_fi hy₀_j)
        · exact Fin.ext hval
        · exact False.elim
            (List.pairwise_iff_getElem.mp hCycsDisj j.val (f idx).val j.isLt (f idx).isLt hgt hy₀_j hy₀_fi)

      have hf_bij : Function.Bijective f := ⟨hf_inj, hf_surj⟩
      have hLen : cycs.length = tgt.length := by
        have hcard := Fintype.card_of_bijective hf_bij
        simpa using hcard.symm
      let σ : Equiv.Perm (Fin tgt.length) := (Equiv.ofBijective f hf_bij).trans (finCongr hLen)
      refine ⟨hLen, σ, ?_⟩
      intro i
      have hσ_val : (σ i).val = (f i).val := rfl
      obtain ⟨A, B, hAB, hBA⟩ := (hf_spec i).1
      refine ⟨A, B, ?_, hBA⟩
      exact (getElem_idx_eq cycs (Nat.lt_of_lt_of_eq (σ i).isLt hLen.symm) (f i).isLt hσ_val).trans hAB

    
    obtain ⟨hIterMem_m, hIterInj_m, hCycsProps_m, hCycsFlatNd_m, hCycsCover_m, hAlignEngine_m⟩ :=
      hOrbitEngine eds_m nxt_m hNd_m hMaps_m hInj_m hNoShort_m
    obtain ⟨_, _, hCycsProps_p, _, _, hAlignEngine_p⟩ :=
      hOrbitEngine eds_p nxt_p hNd_p hMaps_p hInj_p hNoShort_p
    let cycs_m := collectEdgeCyclesAux nxt_m eds_m.length eds_m.length eds_m
    let cycs_p := collectEdgeCyclesAux nxt_p eds_p.length eds_p.length eds_p

    
    have he_out_cycs : e_out ∈ cycs_m.flatMap id := (hCycsCover_m e_out).mpr he_out_m.1
    rcases List.mem_flatMap.mp he_out_cycs with ⟨cyc_star_raw, hcs_mem, he_out_cs⟩
    dsimp only [id_eq] at he_out_cs
    rcases List.mem_iff_getElem.mp hcs_mem with ⟨i_m_val, hi_m, rfl⟩
    let i_m : Fin cycs_m.length := ⟨i_m_val, hi_m⟩
    let cyc_star := cycs_m[i_m.val]'i_m.isLt
    change e_out ∈ cyc_star at he_out_cs
    rcases List.mem_iff_getElem.mp he_out_cs with ⟨k_out_val, hk_out, hk_out_eq⟩
    let p_m := cyc_star.length
    obtain ⟨hp_m_ge3, hcs_nd, hcs_step⟩ := hCycsProps_m cyc_star (List.getElem_mem i_m.isLt)

    have hIterOut : ∀ n : ℕ,
        (nxt_m^[n]) e_out = cyc_star[(k_out_val + n) % p_m]'(Nat.mod_lt _ (by omega)) := by
      intro n
      induction n with
      | zero =>
        have hmod : (k_out_val + 0) % p_m = k_out_val := by
          rw [Nat.add_zero]
          exact Nat.mod_eq_of_lt hk_out
        rw [getElem_idx_eq cyc_star _ hk_out hmod, hk_out_eq]
        rfl
      | succ n ih =>
        let m := (k_out_val + n) % p_m
        have hm : m < p_m := Nat.mod_lt _ (by omega)
        have hmod : (k_out_val + (n + 1)) % p_m = (m + 1) % p_m := by
          rw [← Nat.add_assoc]
          exact (Nat.mod_add_mod (k_out_val + n) p_m 1).symm
        rw [Function.iterate_succ_apply', ih, (hcs_step ⟨m, hm⟩).2.symm]
        exact getElem_idx_eq cyc_star _ _ hmod.symm

    have hPerOut : (nxt_m^[p_m]) e_out = e_out := by
      rw [hIterOut p_m]
      have hmod : (k_out_val + p_m) % p_m = k_out_val := by
        rw [Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hk_out
      rw [getElem_idx_eq cyc_star _ hk_out hmod, hk_out_eq]

    let L_m := spokes_m.length
    have hIterSpokes_m : ∀ r : ℕ, (hr : r < L_m) → (nxt_m^[r + 1]) e_in = spokes_m[r]'hr := by
      intro r
      induction r with
      | zero =>
        intro _
        exact hChain_m_in
      | succ r ih =>
        intro hr
        rw [Function.iterate_succ_apply', ih (Nat.lt_of_succ_lt hr)]
        exact hChain_m_mid r hr

    have hIterInToOut : (nxt_m^[L_m + 1]) e_in = e_out := by
      have hsub : (L_m - 1) + 1 = L_m := by omega
      calc (nxt_m^[L_m + 1]) e_in
          = nxt_m ((nxt_m^[L_m]) e_in) := Function.iterate_succ_apply' nxt_m L_m e_in
        _ = nxt_m ((nxt_m^[(L_m - 1) + 1]) e_in) := by rw [hsub]
        _ = nxt_m (spokes_m[L_m - 1]'(Nat.sub_lt hSp_m_ne zero_lt_one)) := by
            rw [hIterSpokes_m (L_m - 1) (Nat.sub_lt hSp_m_ne zero_lt_one)]
        _ = e_out := hChain_m_out

    have hp_m_ge_Lm2 : L_m + 2 ≤ p_m := by
      by_contra hlt
      let d := (L_m + 1) - p_m
      have hd_eq : p_m + d = L_m + 1 := by omega
      have h_iter_eq : (nxt_m^[p_m]) ((nxt_m^[d]) e_in) = (nxt_m^[p_m]) e_out := by
        rw [← Function.iterate_add_apply, hd_eq, hIterInToOut, hPerOut]
      have hd_eq_out : (nxt_m^[d]) e_in = e_out :=
        hIterInj_m p_m _ (hIterMem_m d e_in he_in_m.1) e_out he_out_m.1 h_iter_eq
      rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
      · rw [hd0, Function.iterate_zero_apply] at hd_eq_out
        exact he_ne hd_eq_out
      · have hd_lt : d - 1 < L_m := by omega
        have hd_succ : (d - 1) + 1 = d := by omega
        rw [← hd_succ, hIterSpokes_m (d - 1) hd_lt] at hd_eq_out
        exact he_out_m.2 (hd_eq_out ▸ List.getElem_mem hd_lt)

    let K_mid := p_m - (L_m + 2)
    have hp_m_split : p_m = K_mid + L_m + 2 := by omega
    let R_mid := (List.range K_mid).map (fun j => (nxt_m^[j + 1]) e_out)
    let C_rot := (List.range p_m).map (fun j => (nxt_m^[j + 1]) e_out)

    have hR_mid_len : R_mid.length = K_mid := by simp [R_mid]

    have hK_to_in : (nxt_m^[K_mid + 1]) e_out = e_in := by
      apply hIterInj_m (L_m + 1) _ (hIterMem_m (K_mid + 1) e_out he_out_m.1) e_in he_in_m.1
      rw [← Function.iterate_add_apply]
      have hsum : (L_m + 1) + (K_mid + 1) = p_m := by omega
      rw [hsum, hPerOut, hIterInToOut]

    
    have hC_rot_perm : List.Perm C_rot cyc_star := by
      let k₁ := (k_out_val + 1) % p_m
      have hk₁_lt : k₁ < p_m := Nat.mod_lt _ (by omega)
      have hC_rot_eq : C_rot = cyc_star.drop k₁ ++ cyc_star.take k₁ := by
        apply List.ext_getElem
        · simp only [C_rot, List.length_map, List.length_range, List.length_append,
            List.length_drop, List.length_take_of_le (le_of_lt hk₁_lt)]
          dsimp only [p_m] at hk₁_lt ⊢
          omega
        · intro j hj₁ hj₂
          have hj_p : j < p_m := by simpa only [C_rot, List.length_map, List.length_range] using hj₁
          simp only [C_rot, List.getElem_map, List.getElem_range]
          rw [hIterOut (j + 1)]
          have hmod_step : (k_out_val + (j + 1)) % p_m = (k₁ + j) % p_m := by
            have hassoc : k_out_val + (j + 1) = (k_out_val + 1) + j := by omega
            rw [hassoc]
            exact (Nat.mod_add_mod (k_out_val + 1) p_m j).symm
          rw [getElem_idx_eq cyc_star _ (Nat.mod_lt _ (by omega)) hmod_step]
          by_cases hdrop : j < p_m - k₁
          · have hj_drop : j < (cyc_star.drop k₁).length := by
              rw [List.length_drop]; exact hdrop
            rw [getElem_app_l _ _ j hj_drop hj₂,
              getElem_drop_eq cyc_star k₁ j hj_drop (by omega)]
            have hmod : (k₁ + j) % p_m = k₁ + j := Nat.mod_eq_of_lt (by omega)
            exact getElem_idx_eq cyc_star _ _ hmod
          · have hge_drop : (cyc_star.drop k₁).length ≤ j := by
              rw [List.length_drop]; omega
            have hj_take : j - (cyc_star.drop k₁).length < (cyc_star.take k₁).length := by
              rw [List.length_drop, List.length_take_of_le (le_of_lt hk₁_lt)]
              omega
            rw [getElem_app_r _ _ j hge_drop hj₂ hj_take,
              getElem_take_eq cyc_star k₁ _ hj_take (by rw [List.length_drop]; omega)]
            have hsub_lt : j - (p_m - k₁) < p_m := by omega
            have hmod : (k₁ + j) % p_m = j - (cyc_star.drop k₁).length := by
              rw [List.length_drop]
              have heq_sum : k₁ + j = (j - (p_m - k₁)) + p_m := by omega
              rw [heq_sum, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
            exact getElem_idx_eq cyc_star _ _ hmod
      rw [hC_rot_eq]
      exact List.perm_append_comm.trans (by rw [List.take_append_drop])

    
    let M₁ := R_mid ++ [e_in]
    have hM₁_len : M₁.length = K_mid + 1 := by simp [M₁, R_mid]
    have hM₁_get : ∀ j : ℕ, (hj : j < M₁.length) → M₁[j]'hj = (nxt_m^[j + 1]) e_out := by
      intro j hj
      by_cases hjK : j < K_mid
      · have hjR : j < R_mid.length := by rwa [hR_mid_len]
        rw [getElem_app_l R_mid [e_in] j hjR hj]
        simp [R_mid]
      · have hj_eq : j = K_mid := by rw [hM₁_len] at hj; omega
        have hge : R_mid.length ≤ j := by rw [hR_mid_len]; omega
        have hsub : j - R_mid.length < ([e_in] : List (ℕ × ℕ)).length := by
          simp [hR_mid_len, hj_eq]
        rw [getElem_app_r R_mid [e_in] j hge hj hsub]
        have h0 : j - R_mid.length = 0 := by rw [hR_mid_len, hj_eq, Nat.sub_self]
        rw [getElem_idx_eq [e_in] hsub (by simp) h0]
        simp [hj_eq, hK_to_in]

    let M₂_m := spokes_m ++ [e_out]
    have hM₂_m_len : M₂_m.length = L_m + 1 := by simp [M₂_m, L_m]
    have hM₂_m_get : ∀ r : ℕ, (hr : r < M₂_m.length) →
        M₂_m[r]'hr = (nxt_m^[K_mid + 1 + (r + 1)]) e_out := by
      intro r hr
      by_cases hrL : r < L_m
      · rw [getElem_app_l spokes_m [e_out] r hrL hr, ← hIterSpokes_m r hrL,
          ← hK_to_in, ← Function.iterate_add_apply]
        congr 1
        omega
      · have hr_eq : r = L_m := by rw [hM₂_m_len] at hr; omega
        have hge : spokes_m.length ≤ r := by dsimp [L_m] at hr_eq; omega
        have hsub : r - spokes_m.length < ([e_out] : List (ℕ × ℕ)).length := by
          dsimp [L_m] at hr_eq; simp [hr_eq]
        rw [getElem_app_r spokes_m [e_out] r hge hr hsub]
        have h0 : r - spokes_m.length = 0 := by dsimp [L_m] at hr_eq; omega
        rw [getElem_idx_eq [e_out] hsub (by simp) h0]
        simp only [List.getElem_cons_zero]
        have htot : K_mid + 1 + (r + 1) = p_m := by omega
        rw [htot, hPerOut]

    have hC_rot_decomp : C_rot = R_mid ++ [e_in] ++ spokes_m ++ [e_out] := by
      have hassoc : R_mid ++ [e_in] ++ spokes_m ++ [e_out] = M₁ ++ M₂_m := by
        simp only [M₁, M₂_m, List.append_assoc]
      rw [hassoc]
      apply List.ext_getElem
      · simp only [C_rot, List.length_map, List.length_range, List.length_append, hM₁_len, hM₂_m_len]
        omega
      · intro j hj₁ hj₂
        simp only [C_rot, List.getElem_map, List.getElem_range]
        by_cases hj1 : j < M₁.length
        · rw [getElem_app_l M₁ M₂_m j hj1 hj₂, hM₁_get j hj1]
        · have hge1 : M₁.length ≤ j := Nat.le_of_not_lt hj1
          have hj2 : j - M₁.length < M₂_m.length := by
            rw [List.length_append] at hj₂; omega
          rw [getElem_app_r M₁ M₂_m j hge1 hj₂ hj2, hM₂_m_get (j - M₁.length) hj2]
          congr 1
          rw [hM₁_len] at hge1 ⊢
          omega

    have hC_rot_step : ∀ k : Fin C_rot.length,
        C_rot[(k.val + 1) % C_rot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          nxt_m (C_rot[k.val]'k.isLt) := by
      intro k
      have hk_p : k.val < p_m := by simpa only [C_rot, List.length_map, List.length_range] using k.isLt
      have hlen_eq : C_rot.length = p_m := by simp [C_rot]
      simp only [C_rot, List.getElem_map, List.getElem_range]
      by_cases hk1 : k.val + 1 < p_m
      · have hmod : (k.val + 1) % C_rot.length = k.val + 1 :=
          Nat.mod_eq_of_lt (lt_of_lt_of_eq hk1 hlen_eq.symm)
        rw [hmod, Function.iterate_succ_apply']
      · have hk_eq : k.val + 1 = p_m := by omega
        have hmod : (k.val + 1) % C_rot.length = 0 :=
          (congrArg (· % C_rot.length) (hk_eq.trans hlen_eq.symm)).trans (Nat.mod_self _)
        rw [hmod, hk_eq, hPerOut]
        rfl

    
    let pre := cycs_m.take i_m.val
    let suf := cycs_m.drop (i_m.val + 1)
    let extCycs := pre ++ suf

    have hExtSub : ∀ cyc ∈ extCycs, cyc ∈ cycs_m := by
      intro cyc hcyc
      have hsplit : cycs_m = pre ++ (cyc_star :: suf) := by
        calc cycs_m = cycs_m.take i_m.val ++ cycs_m.drop i_m.val :=
              (List.take_append_drop i_m.val cycs_m).symm
          _ = pre ++ (cyc_star :: suf) := by
              rw [drop_cons_getElem cycs_m i_m.val i_m.isLt]
      rw [hsplit, List.mem_append, List.mem_cons]
      rcases List.mem_append.mp hcyc with hpre | hsuf
      · exact Or.inl hpre
      · exact Or.inr (Or.inr hsuf)

    have hExtLen3 : ∀ cyc ∈ extCycs, 3 ≤ cyc.length :=
      fun cyc hcyc => (hCycsProps_m cyc (hExtSub cyc hcyc)).1

    let tgt_m := (R_mid ++ [e_in] ++ spokes_m ++ [e_out]) :: extCycs
    let tgt_p := (R_mid ++ [e_in] ++ spokes_p ++ [e_out]) :: extCycs
    let all_ext := R_mid ++ [e_in, e_out] ++ extCycs.flatMap id

    have hPermTgtM_CycsM : List.Perm (tgt_m.flatMap id) (cycs_m.flatMap id) := by
      have hsplit : cycs_m = pre ++ (cyc_star :: suf) := by
        calc cycs_m = cycs_m.take i_m.val ++ cycs_m.drop i_m.val :=
              (List.take_append_drop i_m.val cycs_m).symm
          _ = pre ++ (cyc_star :: suf) := by
              rw [drop_cons_getElem cycs_m i_m.val i_m.isLt]
      have hfm_cycs : cycs_m.flatMap id = pre.flatMap id ++ cyc_star ++ suf.flatMap id := by
        rw [hsplit, List.flatMap_append, List.flatMap_cons, id_eq, List.append_assoc]
      have hfm_tgt : tgt_m.flatMap id = C_rot ++ (pre.flatMap id ++ suf.flatMap id) := by
        dsimp only [tgt_m, extCycs]
        rw [← hC_rot_decomp, List.flatMap_cons, id_eq, List.flatMap_append]
      rw [hfm_tgt, hfm_cycs]
      have hp1 : List.Perm (C_rot ++ (pre.flatMap id ++ suf.flatMap id))
          (cyc_star ++ (pre.flatMap id ++ suf.flatMap id)) :=
        hC_rot_perm.append_right _
      have hp2 : List.Perm (cyc_star ++ (pre.flatMap id ++ suf.flatMap id))
          (pre.flatMap id ++ cyc_star ++ suf.flatMap id) := by
        rw [← List.append_assoc]
        exact List.perm_append_comm.append_right _
      exact hp1.trans hp2

    have hTgtMNd : (tgt_m.flatMap id).Nodup :=
      hPermTgtM_CycsM.nodup_iff.mpr hCycsFlatNd_m
    have hTgtMMem : ∀ x : ℕ × ℕ, x ∈ tgt_m.flatMap id ↔ x ∈ eds_m :=
      fun x => hPermTgtM_CycsM.mem_iff.trans (hCycsCover_m x)

    have hPermTgtM_AllExt : List.Perm (tgt_m.flatMap id) (all_ext ++ spokes_m) := by
      have hlhs : tgt_m.flatMap id =
          (R_mid ++ [e_in]) ++ spokes_m ++ ([e_out] ++ extCycs.flatMap id) := by
        dsimp only [tgt_m]
        simp only [List.flatMap_cons, id_eq, List.append_assoc]
      have hrhs : all_ext ++ spokes_m =
          (R_mid ++ [e_in]) ++ ([e_out] ++ extCycs.flatMap id) ++ spokes_m := by
        dsimp only [all_ext]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hlhs, hrhs]
      exact perm_swap_mid (R_mid ++ [e_in]) spokes_m ([e_out] ++ extCycs.flatMap id)

    have hAllExtSpMNd : (all_ext ++ spokes_m).Nodup :=
      hPermTgtM_AllExt.nodup_iff.mp hTgtMNd
    have hAllExtNd : all_ext.Nodup := (List.nodup_append.mp hAllExtSpMNd).1
    have hDisjAllSpM : List.Disjoint all_ext spokes_m :=
      fun a ha₁ ha₂ => (List.nodup_append.mp hAllExtSpMNd).2.2 a ha₁ a ha₂ rfl

    have hAllExtCharM : ∀ e : ℕ × ℕ, e ∈ all_ext ↔ (e ∈ eds_m ∧ e ∉ spokes_m) := by
      intro e
      constructor
      · intro he_all
        have he_tgt : e ∈ tgt_m.flatMap id :=
          hPermTgtM_AllExt.mem_iff.mpr (List.mem_append_left spokes_m he_all)
        exact ⟨(hTgtMMem e).mp he_tgt, fun hsp => hDisjAllSpM he_all hsp⟩
      · rintro ⟨he_eds, he_not_sp⟩
        have he_app : e ∈ all_ext ++ spokes_m :=
          hPermTgtM_AllExt.mem_iff.mp ((hTgtMMem e).mpr he_eds)
        rcases List.mem_append.mp he_app with hall | hsp
        · exact hall
        · exact False.elim (he_not_sp hsp)

    have hAllExtCharP : ∀ e : ℕ × ℕ, e ∈ all_ext ↔ (e ∈ eds_p ∧ e ∉ spokes_p) :=
      fun e => (hAllExtCharM e).trans (hExtEq e)

    have hPermTgtP_AllExt : List.Perm (tgt_p.flatMap id) (all_ext ++ spokes_p) := by
      have hlhs : tgt_p.flatMap id =
          (R_mid ++ [e_in]) ++ spokes_p ++ ([e_out] ++ extCycs.flatMap id) := by
        dsimp only [tgt_p]
        simp only [List.flatMap_cons, id_eq, List.append_assoc]
      have hrhs : all_ext ++ spokes_p =
          (R_mid ++ [e_in]) ++ ([e_out] ++ extCycs.flatMap id) ++ spokes_p := by
        dsimp only [all_ext]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hlhs, hrhs]
      exact perm_swap_mid (R_mid ++ [e_in]) spokes_p ([e_out] ++ extCycs.flatMap id)

    have hDisjAllSpP : List.Disjoint all_ext spokes_p :=
      fun _ he_all he_sp => ((hAllExtCharP _).mp he_all).2 he_sp
    have hTgtPNd : (tgt_p.flatMap id).Nodup :=
      hPermTgtP_AllExt.nodup_iff.mpr
        (List.nodup_append.mpr ⟨hAllExtNd, hSp_p_nd, fun a ha b hb hab => hDisjAllSpP ha (hab ▸ hb)⟩)
    have hTgtPMem : ∀ x : ℕ × ℕ, x ∈ tgt_p.flatMap id ↔ x ∈ eds_p := by
      intro x
      rw [hPermTgtP_AllExt.mem_iff, List.mem_append, hAllExtCharP]
      constructor
      · rintro (⟨hx, _⟩ | hsp)
        · exact hx
        · exact hSp_p_sub x hsp
      · intro hx
        by_cases hsp : x ∈ spokes_p
        · exact Or.inr hsp
        · exact Or.inl ⟨hx, hsp⟩

    
    let arc_ext := [e_out] ++ R_mid ++ [e_in]
    have hArcEqCons : arc_ext = e_out :: M₁ := by
      simp [arc_ext, M₁, List.append_assoc]
    have hArcLen : arc_ext.length = K_mid + 2 := by
      rw [hArcEqCons, List.length_cons, hM₁_len]
    have hArcGetD : ∀ idx : ℕ, idx < K_mid + 2 →
        arc_ext.getD idx (0, 0) = (nxt_m^[idx]) e_out := by
      intro idx hidx
      have hidx_len : idx < arc_ext.length := by rwa [hArcLen]
      rw [List.getD_eq_getElem arc_ext (0, 0) hidx_len]
      cases idx with
      | zero =>
        rw [getElem_list_eq hArcEqCons 0 hidx_len (by simp)]
        rfl
      | succ j =>
        have hj_M₁ : j < M₁.length := by rw [hM₁_len]; omega
        rw [getElem_list_eq hArcEqCons (j + 1) hidx_len (by simp [hj_M₁])]
        simp only [List.getElem_cons_succ]
        exact hM₁_get j hj_M₁

    have hDisjRmidInOut : List.Disjoint R_mid [e_in, e_out] :=
      fun a ha₁ ha₂ => (List.nodup_append.mp (List.nodup_append.mp hAllExtNd).1).2.2 a ha₁ a ha₂ rfl
    have hDisjHeadExt : List.Disjoint (R_mid ++ [e_in, e_out]) (extCycs.flatMap id) :=
      fun a ha₁ ha₂ => (List.nodup_append.mp hAllExtNd).2.2 a ha₁ a ha₂ rfl

    have hArcStep : ∀ r < R_mid.length + 1,
        let e := arc_ext.getD r (0, 0)
        e ∈ eds_m ∧ e ∉ spokes_m ∧ e ≠ e_in ∧ arc_ext.getD (r + 1) (0, 0) = nxt_m e := by
      intro r hr
      rw [hR_mid_len] at hr
      have hstep : arc_ext.getD (r + 1) (0, 0) = nxt_m (arc_ext.getD r (0, 0)) := by
        rw [hArcGetD (r + 1) (by omega), hArcGetD r (by omega), Function.iterate_succ_apply']
      cases r with
      | zero =>
        have he0 : arc_ext.getD 0 (0, 0) = e_out := hArcGetD 0 (by omega)
        dsimp only
        rw [he0]
        exact ⟨he_out_m.1, he_out_m.2, he_ne.symm, hstep.trans (congrArg nxt_m he0)⟩
      | succ j =>
        have hj_K : j < K_mid := by omega
        have hj_R : j < R_mid.length := by rwa [hR_mid_len]
        have hej : arc_ext.getD (j + 1) (0, 0) = R_mid[j]'hj_R := by
          rw [hArcGetD (j + 1) (by omega)]
          simp [R_mid]
        have hmem_R : R_mid[j]'hj_R ∈ R_mid := List.getElem_mem hj_R
        have hmem_all : R_mid[j]'hj_R ∈ all_ext :=
          List.mem_append_left _ (List.mem_append_left _ hmem_R)
        obtain ⟨hm_eds, hm_nsp⟩ := (hAllExtCharM _).mp hmem_all
        have hne_in : R_mid[j]'hj_R ≠ e_in :=
          fun heq => hDisjRmidInOut hmem_R (by simp [heq])
        dsimp only
        rw [hej]
        exact ⟨hm_eds, hm_nsp, hne_in, hstep.trans (congrArg nxt_m hej)⟩

    have hExtStep : ∀ cyc ∈ extCycs, ∀ k : Fin cyc.length,
        let e := cyc[k.val]'k.isLt
        e ∈ eds_m ∧ e ∉ spokes_m ∧ e ≠ e_in ∧
        cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = nxt_m e := by
      intro cyc hcyc k
      obtain ⟨_, _, hc_step⟩ := hCycsProps_m cyc (hExtSub cyc hcyc)
      let e := cyc[k.val]'k.isLt
      have he_fm : e ∈ extCycs.flatMap id :=
        List.mem_flatMap.mpr ⟨cyc, hcyc, List.getElem_mem k.isLt⟩
      have he_all : e ∈ all_ext := List.mem_append_right _ he_fm
      obtain ⟨hm_eds, hm_nsp⟩ := (hAllExtCharM e).mp he_all
      have hne_in : e ≠ e_in :=
        fun heq => hDisjHeadExt (by simp [heq]) he_fm
      exact ⟨hm_eds, hm_nsp, hne_in, (hc_step k).2⟩

    
    have hTgtMCyc : ∀ C' ∈ tgt_m, 1 ≤ C'.length ∧
        ∀ k : Fin C'.length,
          C'[(k.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            nxt_m (C'[k.val]'k.isLt) := by
      intro C' hC'
      rw [List.mem_cons] at hC'
      rcases hC' with rfl | hC'_ext
      · rw [← hC_rot_decomp]
        refine ⟨by simp only [C_rot, List.length_map, List.length_range]; omega, hC_rot_step⟩
      · refine ⟨by have := hExtLen3 C' hC'_ext; omega, ?_⟩
        intro k
        exact (hExtStep C' hC'_ext k).2.2.2

    let L_p := spokes_p.length
    let M₂_p := spokes_p ++ [e_out]
    have hM₂_p_len : M₂_p.length = L_p + 1 := by simp [M₂_p, L_p]

    have hTgtPCyc : ∀ C' ∈ tgt_p, 1 ≤ C'.length ∧
        ∀ k : Fin C'.length,
          C'[(k.val + 1) % C'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            nxt_p (C'[k.val]'k.isLt) := by
      intro C' hC'
      rw [List.mem_cons] at hC'
      rcases hC' with rfl | hC'_ext
      · have hassoc : R_mid ++ [e_in] ++ spokes_p ++ [e_out] = M₁ ++ M₂_p := by
          simp only [M₁, M₂_p, List.append_assoc]
        rw [hassoc]
        have htot_len : (M₁ ++ M₂_p).length = (K_mid + 1) + (L_p + 1) := by
          rw [List.length_append, hM₁_len, hM₂_p_len]
        refine ⟨by rw [htot_len]; omega, ?_⟩
        intro k
        by_cases hk1 : k.val + 1 < (M₁ ++ M₂_p).length
        · have hmod : (k.val + 1) % (M₁ ++ M₂_p).length = k.val + 1 := Nat.mod_eq_of_lt hk1
          rw [getElem_idx_eq (M₁ ++ M₂_p) _ hk1 hmod]
          by_cases hkK : k.val < K_mid
          · have hk_M₁ : k.val < M₁.length := by rw [hM₁_len]; omega
            have hk1_M₁ : k.val + 1 < M₁.length := by rw [hM₁_len]; omega
            rw [getElem_app_l M₁ M₂_p k.val hk_M₁ k.isLt,
              getElem_app_l M₁ M₂_p (k.val + 1) hk1_M₁ hk1]
            have hget_k : M₁[k.val]'hk_M₁ = arc_ext.getD (k.val + 1) (0, 0) := by
              rw [hM₁_get k.val hk_M₁, hArcGetD (k.val + 1) (by omega)]
            have hget_k1 : M₁[k.val + 1]'hk1_M₁ = arc_ext.getD (k.val + 2) (0, 0) := by
              rw [hM₁_get (k.val + 1) hk1_M₁, hArcGetD (k.val + 2) (by omega)]
            obtain ⟨he_eds, he_nsp, he_nin, he_nxt⟩ :=
              hArcStep (k.val + 1) (by rw [hR_mid_len]; omega)
            rw [hget_k, hget_k1, hNxtAgree _ he_eds he_nsp he_nin, he_nxt]
          · by_cases hkEqK : k.val = K_mid
            · have hk_M₁ : k.val < M₁.length := by rw [hM₁_len]; omega
              have hge_k1 : M₁.length ≤ k.val + 1 := by rw [hM₁_len]; omega
              have hsub0 : (k.val + 1) - M₁.length = 0 := by omega
              have hlt_M₂ : (k.val + 1) - M₁.length < M₂_p.length := by rw [hsub0, hM₂_p_len]; omega
              rw [getElem_app_l M₁ M₂_p k.val hk_M₁ k.isLt,
                getElem_app_r M₁ M₂_p (k.val + 1) hge_k1 hk1 hlt_M₂,
                hM₁_get k.val hk_M₁]
              have hm1_K : (nxt_m^[k.val + 1]) e_out = e_in := by rw [hkEqK, hK_to_in]
              have hm2_0 : M₂_p[(k.val + 1) - M₁.length]'hlt_M₂ = spokes_p[0]'hSp_p_ne := by
                have h0_lt : 0 < M₂_p.length := by rw [hM₂_p_len]; omega
                rw [getElem_idx_eq M₂_p hlt_M₂ h0_lt hsub0,
                  getElem_app_l spokes_p [e_out] 0 hSp_p_ne h0_lt]
              rw [hm2_0, hm1_K, hChain_p_in]
            · have hge_k : M₁.length ≤ k.val := by omega
              have hge_k1 : M₁.length ≤ k.val + 1 := by omega
              let r := k.val - M₁.length
              have hr_lt_Lp : r < L_p := by dsimp only [r]; omega
              have hr_M₂ : r < M₂_p.length := by rw [hM₂_p_len]; omega
              have hr1_eq : (k.val + 1) - M₁.length = r + 1 := by dsimp [r]; omega
              have hr1_M₂ : (k.val + 1) - M₁.length < M₂_p.length := by
                rw [hr1_eq, hM₂_p_len]; omega
              rw [getElem_app_r M₁ M₂_p k.val hge_k k.isLt hr_M₂,
                getElem_app_r M₁ M₂_p (k.val + 1) hge_k1 hk1 hr1_M₂]
              have hcur_sp : M₂_p[r]'hr_M₂ = spokes_p[r]'hr_lt_Lp :=
                getElem_app_l spokes_p [e_out] r hr_lt_Lp hr_M₂
              rw [hcur_sp]
              by_cases hr1_Lp : r + 1 < L_p
              · have hnxt_sp : M₂_p[(k.val + 1) - M₁.length]'hr1_M₂ = spokes_p[r + 1]'hr1_Lp := by
                  have hlt' : r + 1 < M₂_p.length := by rw [hM₂_p_len]; omega
                  rw [getElem_idx_eq M₂_p hr1_M₂ hlt' hr1_eq,
                    getElem_app_l spokes_p [e_out] (r + 1) hr1_Lp hlt']
                rw [hnxt_sp, hChain_p_mid r hr1_Lp]
              · have hr_last : r = L_p - 1 := by omega
                have hnxt_out : M₂_p[(k.val + 1) - M₁.length]'hr1_M₂ = e_out := by
                  have hlt' : L_p < M₂_p.length := by rw [hM₂_p_len]; omega
                  have heq' : (k.val + 1) - M₁.length = L_p := by omega
                  rw [getElem_idx_eq M₂_p hr1_M₂ hlt' heq',
                    getElem_app_r spokes_p [e_out] L_p (le_refl _) hlt' (by simp [L_p])]
                  have hsub0 : L_p - spokes_p.length = 0 := Nat.sub_self _
                  rw [getElem_idx_eq [e_out] _ (by simp) hsub0]
                  rfl
                rw [hnxt_out, getElem_idx_eq spokes_p hr_lt_Lp (Nat.sub_lt hSp_p_ne zero_lt_one) hr_last,
                  hChain_p_out]
        · have hk_last : k.val + 1 = (M₁ ++ M₂_p).length := by have := k.isLt; omega
          have hmod0 : (k.val + 1) % (M₁ ++ M₂_p).length = 0 := by
            rw [hk_last, Nat.mod_self]
          have h0_tot : 0 < (M₁ ++ M₂_p).length := by rw [htot_len]; omega
          have h0_M₁ : 0 < M₁.length := by rw [hM₁_len]; omega
          rw [getElem_idx_eq (M₁ ++ M₂_p) _ h0_tot hmod0,
            getElem_app_l M₁ M₂_p 0 h0_M₁ h0_tot, hM₁_get 0 h0_M₁]
          have hge_k : M₁.length ≤ k.val := by
            have : 1 ≤ L_p := hSp_p_ne
            omega
          have hk_sub : k.val - M₁.length = L_p := by
            have : 1 ≤ L_p := hSp_p_ne
            omega
          have hk_M₂ : k.val - M₁.length < M₂_p.length := by rw [hk_sub, hM₂_p_len]; omega
          rw [getElem_app_r M₁ M₂_p k.val hge_k k.isLt hk_M₂]
          have hcur_out : M₂_p[k.val - M₁.length]'hk_M₂ = e_out := by
            have hlt' : L_p < M₂_p.length := by rw [hM₂_p_len]; omega
            rw [getElem_idx_eq M₂_p hk_M₂ hlt' hk_sub,
              getElem_app_r spokes_p [e_out] L_p (le_refl _) hlt' (by simp [L_p])]
            have hsub0 : L_p - spokes_p.length = 0 := Nat.sub_self _
            rw [getElem_idx_eq [e_out] _ (by simp) hsub0]
            rfl
          rw [hcur_out, Function.iterate_one,
            (hNxtAgree e_out he_out_m.1 he_out_m.2 he_ne.symm).symm]
      · refine ⟨by have := hExtLen3 C' hC'_ext; omega, ?_⟩
        intro k
        obtain ⟨he_eds, he_nsp, he_nin, he_nxt⟩ := hExtStep C' hC'_ext k
        rw [he_nxt, hNxtAgree _ he_eds he_nsp he_nin]

    obtain ⟨hLen_m, σ_m, hAlign_m⟩ := hAlignEngine_m tgt_m hTgtMNd hTgtMMem hTgtMCyc
    obtain ⟨hLen_p, σ_p, hAlign_p⟩ := hAlignEngine_p tgt_p hTgtPNd hTgtPMem hTgtPCyc

    exact ⟨R_mid, extCycs, hLen_m, hLen_p, σ_m, σ_p,
      fun e he => (hAllExtCharM e).mp he,
      hAllExtNd, hExtLen3, hArcStep, hExtStep,
      fun cyc hcyc => (hCycsProps_m cyc hcyc).2.2,
      fun cyc hcyc => (hCycsProps_p cyc hcyc).2.2,
      fun i => ⟨hAlign_m i, hAlign_p i⟩⟩

  
  
  
  let triEdges : ℕ × ℕ × ℕ → List (ℕ × ℕ) :=
    fun T => [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]

  let pIn : ℝ → ℕ × ℕ → Bool :=
    fun t e => @decide ((X e.1).2 > t ∧ t > (X e.2).2) (Classical.propDecidable _)
  let pOut : ℝ → ℕ × ℕ → Bool :=
    fun t e => @decide ((X e.1).2 < t ∧ t < (X e.2).2) (Classical.propDecidable _)
  let triOpt : ℝ → ℕ × ℕ × ℕ → Option ((ℕ × ℕ) × (ℕ × ℕ)) := fun t T =>
    let eds : List (ℕ × ℕ) := [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]
    let eIn := eds.find? (pIn t)
    let eOut := eds.find? (pOut t)
    match eIn, eOut with
    | some (x, y), some (z, w) => some ((x, y), (w, z))
    | _, _ => none

  have hpIn_t : ∀ t x y, t < (X x).2 → (X y).2 < t → pIn t (x, y) = true :=
    fun t x y h1 h2 => @decide_eq_true _ (Classical.propDecidable _) ⟨h1, h2⟩
  have hpIn_f1 : ∀ t x y, (X x).2 < t → pIn t (x, y) = false :=
    fun t x y h1 => @decide_eq_false _ (Classical.propDecidable _) (fun h => by linarith [h.1])
  have hpIn_f2 : ∀ t x y, t < (X y).2 → pIn t (x, y) = false :=
    fun t x y h2 => @decide_eq_false _ (Classical.propDecidable _) (fun h => by linarith [h.2])
  have hpOut_t : ∀ t x y, (X x).2 < t → t < (X y).2 → pOut t (x, y) = true :=
    fun t x y h1 h2 => @decide_eq_true _ (Classical.propDecidable _) ⟨h1, h2⟩
  have hpOut_f1 : ∀ t x y, t < (X x).2 → pOut t (x, y) = false :=
    fun t x y h1 => @decide_eq_false _ (Classical.propDecidable _) (fun h => by linarith [h.1])
  have hpOut_f2 : ∀ t x y, (X y).2 < t → pOut t (x, y) = false :=
    fun t x y h2 => @decide_eq_false _ (Classical.propDecidable _) (fun h => by linarith [h.2])

  have hPairWitness : ∀ (t : ℝ) (T : ℕ × ℕ × ℕ) (e e' : ℕ × ℕ),
      triOpt t T = some (e, e') →
      e ∈ triEdges T ∧
      (e'.2, e'.1) ∈ triEdges T ∧
      (X e.1).2 > t ∧ t > (X e.2).2 ∧
      (X e'.1).2 > t ∧ t > (X e'.2).2 := by
    intro t T e e' hOpt
    dsimp only [triOpt] at hOpt
    cases hIn : (triEdges T).find? (pIn t) with
    | none =>
      change (match (triEdges T).find? (pIn t), (triEdges T).find? (pOut t) with
        | some (x, y), some (z, w) => some ((x, y), (w, z))
        | _, _ => none) = some (e, e') at hOpt
      rw [hIn] at hOpt
      cases hOpt
    | some xy =>
      cases hOut : (triEdges T).find? (pOut t) with
      | none =>
        change (match (triEdges T).find? (pIn t), (triEdges T).find? (pOut t) with
          | some (x, y), some (z, w) => some ((x, y), (w, z))
          | _, _ => none) = some (e, e') at hOpt
        rw [hIn, hOut] at hOpt
        cases hOpt
      | some zw =>
        change (match (triEdges T).find? (pIn t), (triEdges T).find? (pOut t) with
          | some (x, y), some (z, w) => some ((x, y), (w, z))
          | _, _ => none) = some (e, e') at hOpt
        rw [hIn, hOut] at hOpt
        rcases xy with ⟨x, y⟩
        rcases zw with ⟨z, w⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hOpt
        rcases hOpt with ⟨rfl, rfl⟩
        have hxy_mem : (x, y) ∈ triEdges T := List.mem_of_find?_eq_some hIn
        have hzw_mem : (z, w) ∈ triEdges T := List.mem_of_find?_eq_some hOut
        have hIn_t : pIn t (x, y) = true := List.find?_some hIn
        have hOut_t : pOut t (z, w) = true := List.find?_some hOut
        have hxy_p : (X x).2 > t ∧ t > (X y).2 :=
          (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hIn_t
        have hzw_p : (X z).2 < t ∧ t < (X w).2 :=
          (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hOut_t
        exact ⟨hxy_mem, hzw_mem, hxy_p.1, hxy_p.2, hzw_p.2, hzw_p.1⟩

  have hShareDirEdge : ∀ T₁ ∈ hexPolarTriangles R, ∀ T₂ ∈ hexPolarTriangles R,
      ∀ d : ℕ × ℕ, d ∈ triEdges T₁ → d ∈ triEdges T₂ → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ d hd₁ hd₂
    have hPairDisj : List.Pairwise (Function.onFun List.Disjoint triEdges) (hexPolarTriangles R) :=
      (List.nodup_flatMap.mp hDirNd).2
    rw [List.mem_iff_getElem] at hT₁ hT₂
    rcases hT₁ with ⟨i₁, hi₁, rfl⟩
    rcases hT₂ with ⟨i₂, hi₂, rfl⟩
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact False.elim (List.pairwise_iff_getElem.mp hPairDisj i₁ i₂ hi₁ hi₂ hlt hd₁ hd₂)
    · rfl
    · exact False.elim (List.pairwise_iff_getElem.mp hPairDisj i₂ i₁ hi₂ hi₁ hgt hd₂ hd₁)

  have hNoAntiCyclic : ∀ (a b c : ℕ) (T₂ : ℕ × ℕ × ℕ),
      (a, b, c) ∈ hexPolarTriangles R →
      T₂ ∈ hexPolarTriangles R →
      (T₂ = (a, c, b) ∨ T₂ = (c, b, a) ∨ T₂ = (b, a, c)) →
      False := by
    intro a b c T₂ hT₁ hT₂ hOdd
    have h1 := hTriDet (a, b, c) hT₁
    have h2 := hTriDet T₂ hT₂
    dsimp only at h1
    rcases hOdd with rfl | rfl | rfl <;> dsimp only at h2 <;> linarith

  have hTriEq : ∀ T₁ ∈ hexPolarTriangles R, ∀ T₂ ∈ hexPolarTriangles R,
      (∀ u : ℕ, u ∈ [T₁.1, T₁.2.1, T₁.2.2] ↔ u ∈ [T₂.1, T₂.2.1, T₂.2.2]) → T₁ = T₂ := by
    intro ⟨a, b, c⟩ hT₁ ⟨x, y, z⟩ hT₂ hSame
    have hNd₁ : List.Nodup [a, b, c] := (hTriV (a, b, c) hT₁).2.2.2
    have hNd₂ : List.Nodup [x, y, z] := (hTriV (x, y, z) hT₂).2.2.2
    have hab : a ≠ b := by rintro rfl; simp at hNd₁
    have hac : a ≠ c := by rintro rfl; simp at hNd₁
    have hbc : b ≠ c := by rintro rfl; simp at hNd₁
    have hxy : x ≠ y := by rintro rfl; simp at hNd₂
    have hxz : x ≠ z := by rintro rfl; simp at hNd₂
    have hyz : y ≠ z := by rintro rfl; simp at hNd₂
    have hx : x = a ∨ x = b ∨ x = c := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using (hSame x).mpr (by simp)
    have hy : y = a ∨ y = b ∨ y = c := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using (hSame y).mpr (by simp)
    have hz : z = a ∨ z = b ∨ z = c := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using (hSame z).mpr (by simp)
    rcases hx with hx | hx | hx <;> subst x <;>
      rcases hy with hy | hy | hy <;> subst y <;>
      rcases hz with hz | hz | hz <;> subst z
    · exact False.elim (hxy rfl)
    · exact False.elim (hxy rfl)
    · exact False.elim (hxy rfl)
    · exact False.elim (hxz rfl)
    · exact False.elim (hyz rfl)
    · rfl
    · exact False.elim (hxz rfl)
    · exact False.elim (hNoAntiCyclic a b c (a, c, b) hT₁ hT₂ (Or.inl rfl))
    · exact False.elim (hyz rfl)
    · exact False.elim (hyz rfl)
    · exact False.elim (hxz rfl)
    · exact False.elim (hNoAntiCyclic a b c (b, a, c) hT₁ hT₂ (Or.inr (Or.inr rfl)))
    · exact False.elim (hxy rfl)
    · exact False.elim (hxy rfl)
    · exact False.elim (hxy rfl)
    · have heq := hShareDirEdge (a, b, c) hT₁ (b, c, a) hT₂ (a, b)
        (by simp [triEdges]) (by simp [triEdges])
      injection heq with h1 _
      exact False.elim (hab h1)
    · exact False.elim (hxz rfl)
    · exact False.elim (hyz rfl)
    · exact False.elim (hyz rfl)
    · have heq := hShareDirEdge (a, b, c) hT₁ (c, a, b) hT₂ (a, b)
        (by simp [triEdges]) (by simp [triEdges])
      injection heq with h1 _
      exact False.elim (hac h1)
    · exact False.elim (hxz rfl)
    · exact False.elim (hNoAntiCyclic a b c (c, b, a) hT₁ hT₂ (Or.inr (Or.inl rfl)))
    · exact False.elim (hyz rfl)
    · exact False.elim (hxz rfl)
    · exact False.elim (hxy rfl)
    · exact False.elim (hxy rfl)
    · exact False.elim (hxy rfl)

  have s2_reg_bij : ∀ (t : ℝ), 0 < t → (∀ v < hexPolarNumIntVerts R, t ≠ (X v).2) →
      let eds := activeMeshEdges R X t
      let nxt := nextActiveEdge R X t
      eds.Nodup ∧
      (∀ e : ℕ × ℕ, e ∈ eds ↔ e ∈ hexPolarDirEdges R ∧ (X e.1).2 > t ∧ t > (X e.2).2) ∧
      (∀ p ∈ activeTransitionPairs R X t, p.1 ∈ eds ∧ nxt p.1 = p.2) ∧
      (∀ e ∈ eds, nxt e ∈ eds ∧ (e, nxt e) ∈ activeTransitionPairs R X t) ∧
      (∀ e₁ ∈ eds, ∀ e₂ ∈ eds, nxt e₁ = nxt e₂ → e₁ = e₂) ∧
      (∀ e ∈ eds, nxt e ≠ e ∧ nxt (nxt e) ≠ e) ∧
      (∀ j : ℕ, (hj : j < (rawSliceEdgeCycles R X t).length) →
        let cyc := (rawSliceEdgeCycles R X t)[j]'hj
        (∀ k : Fin cyc.length,
          cyc[k.val]'k.isLt ∈ eds ∧
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            nxt (cyc[k.val]'k.isLt)) →
        ∀ e ∈ cyc, (rawSliceSurfComps R X t).getD j 0 = sublevelCompIdx R X t e.2) := by
    intro t ht hReg
    have hVertSplit : ∀ u < hexPolarNumVerts R, (X u).2 < t ∨ t < (X u).2 := by
      intro u hu
      by_cases hu_int : u < hexPolarNumIntVerts R
      · exact lt_or_gt_of_ne (Ne.symm (hReg u hu_int))
      · left
        rw [hBdy u (Nat.le_of_not_lt hu_int) hu]
        exact ht

    have hIntOfGt : ∀ u < hexPolarNumVerts R, t < (X u).2 → u < hexPolarNumIntVerts R := by
      intro u hu hgt
      by_contra hge
      have h0 := hBdy u (Nat.le_of_not_lt hge) hu
      linarith

    have hTri8 : ∀ a b c : ℕ,
        ((X a).2 < t ∨ t < (X a).2) →
        ((X b).2 < t ∨ t < (X b).2) →
        ((X c).2 < t ∨ t < (X c).2) →
        ((triOpt t (a, b, c)).toList).map Prod.fst = (triEdges (a, b, c)).filter (pIn t) ∧
        ((triOpt t (a, b, c)).toList).map Prod.snd =
          ((triEdges (a, b, c)).filter (pOut t)).map Prod.swap := by
      intro a b c ha hb hc
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
        simp only [triOpt, triEdges, List.find?, List.filter, List.map, Option.toList,
          Prod.swap, hpIn_t, hpIn_f1, hpIn_f2, hpOut_t, hpOut_f1, hpOut_f2, ha, hb, hc, and_self]

    have hFilterMapEq : ∀ L_tri : List (ℕ × ℕ × ℕ),
        (∀ T ∈ L_tri, T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧ T.2.2 < hexPolarNumVerts R) →
        (L_tri.filterMap (triOpt t)).map Prod.fst = (L_tri.flatMap triEdges).filter (pIn t) ∧
        (L_tri.filterMap (triOpt t)).map Prod.snd = ((L_tri.flatMap triEdges).filter (pOut t)).map Prod.swap := by
      intro L_tri hLt
      induction L_tri with
      | nil => exact ⟨rfl, rfl⟩
      | cons T Ts ih =>
        obtain ⟨hT1, hT2, hT3⟩ := hLt T (by simp)
        obtain ⟨ih1, ih2⟩ := ih (fun T' hT' => hLt T' (by simp [hT']))
        obtain ⟨hs1, hs2⟩ := hTri8 T.1 T.2.1 T.2.2
          (hVertSplit T.1 hT1) (hVertSplit T.2.1 hT2) (hVertSplit T.2.2 hT3)
        have hT_eta : (T.1, T.2.1, T.2.2) = T := by cases T with | mk a bc => cases bc; rfl
        rw [hT_eta] at hs1 hs2
        cases hOpt : triOpt t T with
        | none =>
          rw [hOpt] at hs1 hs2
          simp only [Option.toList, List.map_nil] at hs1 hs2
          simp only [List.filterMap_cons_none hOpt, List.flatMap_cons, List.filter_append,
            List.map_append, ← hs1, ← hs2, List.nil_append, ih1, ih2, and_self]
        | some p =>
          rw [hOpt] at hs1 hs2
          simp only [Option.toList, List.map_cons, List.map_nil] at hs1 hs2
          simp only [List.filterMap_cons_some hOpt, List.map_cons, List.flatMap_cons,
            List.filter_append, List.map_append, ← hs1, ← hs2, List.cons_append, List.nil_append,
            ih1, ih2, and_self]

    obtain ⟨hMapFst, hMapSnd⟩ := hFilterMapEq (hexPolarTriangles R)
      (fun T hT => ⟨(hTriV T hT).1, (hTriV T hT).2.1, (hTriV T hT).2.2.1⟩)
    change (activeTransitionPairs R X t).map Prod.fst = (hexPolarDirEdges R).filter (pIn t) at hMapFst
    change (activeTransitionPairs R X t).map Prod.snd =
      ((hexPolarDirEdges R).filter (pOut t)).map Prod.swap at hMapSnd

    have hFstNd : ((activeTransitionPairs R X t).map Prod.fst).Nodup := by
      rw [hMapFst]
      exact hDirNd.filter (pIn t)

    have hSndNd : ((activeTransitionPairs R X t).map Prod.snd).Nodup := by
      rw [hMapSnd]
      refine List.Nodup.map ?_ (hDirNd.filter (pOut t))
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.swap, Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1

    have hDedupNd : ∀ l : List (ℕ × ℕ), l.Nodup → dedupNatPairs l = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rcases List.nodup_cons.mp hl with ⟨hx, hxs⟩
        have hrest : dedupNatPairs xs = xs := ih hxs
        have hcont : xs.contains x = false :=
          Bool.eq_false_iff.mpr (fun hc => hx (List.contains_iff_mem.mp hc))
        dsimp only [dedupNatPairs]
        rw [hrest, hcont]
        rfl

    let eds := activeMeshEdges R X t
    let nxt := nextActiveEdge R X t

    have hEdsPerm : List.Perm eds ((activeTransitionPairs R X t).map Prod.fst) := by
      dsimp only [eds, activeMeshEdges]
      rw [hDedupNd _ hFstNd]
      exact List.mergeSort_perm _ _

    have hEdsNd : eds.Nodup := hEdsPerm.nodup_iff.mpr hFstNd

    have hMemEdsIff : ∀ e : ℕ × ℕ,
        e ∈ eds ↔ e ∈ hexPolarDirEdges R ∧ (X e.1).2 > t ∧ t > (X e.2).2 := by
      intro e
      rw [hEdsPerm.mem_iff, hMapFst, List.mem_filter]
      dsimp only [pIn]
      rw [@decide_eq_true_eq _ (Classical.propDecidable _)]

    have hDirVerts : ∀ e ∈ hexPolarDirEdges R,
        e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨T, hT, heT⟩
      rcases hTriV T hT with ⟨h1, h2, h3, _⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heT
      rcases heT with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩

    have hMemSndIff : ∀ e : ℕ × ℕ, e ∈ (activeTransitionPairs R X t).map Prod.snd ↔ e ∈ eds := by
      intro ⟨x, y⟩
      rw [hMapSnd, hMemEdsIff]
      simp only [List.mem_map, List.mem_filter, Prod.swap, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨hab_dir, hab_out⟩, rfl, rfl⟩
        dsimp only [pOut] at hab_out
        rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hab_out
        have hb_lt : b < hexPolarNumVerts R := (hDirVerts (a, b) hab_dir).2
        have hb_int : b < hexPolarNumIntVerts R := hIntOfGt b hb_lt hab_out.2
        rcases hDirRev (a, b) hab_dir with ⟨_, hb_ge⟩ | hrev
        · omega
        · exact ⟨hrev, hab_out.2, hab_out.1⟩
      · rintro ⟨hxy_dir, hx_gt, hy_lt⟩
        have hx_lt : x < hexPolarNumVerts R := (hDirVerts (x, y) hxy_dir).1
        have hx_int : x < hexPolarNumIntVerts R := hIntOfGt x hx_lt hx_gt
        rcases hDirRev (x, y) hxy_dir with ⟨hx_ge, _⟩ | hrev
        · omega
        · refine ⟨(y, x), ⟨hrev, ?_⟩, rfl, rfl⟩
          dsimp only [pOut]
          exact @decide_eq_true _ (Classical.propDecidable _) ⟨hy_lt, hx_gt⟩

    have hPairMem : ∀ e ∈ eds, (e, nxt e) ∈ activeTransitionPairs R X t := by
      intro e he
      have he_fst : e ∈ (activeTransitionPairs R X t).map Prod.fst := hEdsPerm.mem_iff.mp he
      rcases List.mem_map.mp he_fst with ⟨p₀, hp₀_mem, hp₀_fst⟩
      have hIsSome : ((activeTransitionPairs R X t).find? (fun p => p.1 == e)).isSome = true :=
        List.find?_isSome.mpr ⟨p₀, hp₀_mem, beq_iff_eq.mpr hp₀_fst⟩
      rcases Option.isSome_iff_exists.mp hIsSome with ⟨p, hp_find⟩
      have hp_mem : p ∈ activeTransitionPairs R X t := List.mem_of_find?_eq_some hp_find
      have hp_eq : p.1 = e := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hp_find).1
      have hnxt_eq : nxt e = p.2 := by
        dsimp only [nxt, nextActiveEdge]
        rw [hp_find]
        rfl
      rw [hnxt_eq, ← hp_eq]
      exact hp_mem

    have hMaps : ∀ e ∈ eds, nxt e ∈ eds :=
      fun e he => (hMemSndIff (nxt e)).mp (List.mem_map.mpr ⟨(e, nxt e), hPairMem e he, rfl⟩)

    have hPairToNxt : ∀ p ∈ activeTransitionPairs R X t, p.1 ∈ eds ∧ nxt p.1 = p.2 := by
      intro p hp
      have hp1 : p.1 ∈ eds := hEdsPerm.mem_iff.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hp_nxt := hPairMem p.1 hp1
      have heq := List.inj_on_of_nodup_map hFstNd hp_nxt hp rfl
      exact ⟨hp1, (Prod.mk.inj heq).2⟩

    have hInj : ∀ e₁ ∈ eds, ∀ e₂ ∈ eds, nxt e₁ = nxt e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ heq
      have hp := List.inj_on_of_nodup_map hSndNd (hPairMem e₁ he₁) (hPairMem e₂ he₂) heq
      exact congrArg Prod.fst hp

    have hTriPairVerts : ∀ (T : ℕ × ℕ × ℕ) (e e' : ℕ × ℕ),
        List.Nodup [T.1, T.2.1, T.2.2] →
        e ∈ triEdges T →
        (e'.2, e'.1) ∈ triEdges T →
        (X e.1).2 > t → t > (X e'.2).2 →
        e' ≠ e ∧ ∀ u : ℕ, u ∈ [T.1, T.2.1, T.2.2] ↔ u ∈ [e.1, e.2, e'.1, e'.2] := by
      rintro ⟨a, b, c⟩ ⟨e1, e2⟩ ⟨d1, d2⟩ hNd he hd hgt hlt
      have hab : a ≠ b := by rintro rfl; simp at hNd
      have hac : a ≠ c := by rintro rfl; simp at hNd
      have hbc : b ≠ c := by rintro rfl; simp at hNd
      simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he hd
      rcases he with ⟨he1, he2⟩ | ⟨he1, he2⟩ | ⟨he1, he2⟩ <;> subst e1 e2 <;>
        rcases hd with ⟨hd2, hd1⟩ | ⟨hd2, hd1⟩ | ⟨hd2, hd1⟩ <;> subst d1 d2
      · linarith
      · refine ⟨fun h => hac (Prod.mk.inj h).1.symm, ?_⟩; intro u; simp; tauto
      · refine ⟨fun h => hbc (Prod.mk.inj h).2.symm, ?_⟩; intro u; simp; tauto
      · refine ⟨fun h => hac (Prod.mk.inj h).2, ?_⟩; intro u; simp; tauto
      · linarith
      · refine ⟨fun h => hab (Prod.mk.inj h).1, ?_⟩; intro u; simp; tauto
      · refine ⟨fun h => hbc (Prod.mk.inj h).1, ?_⟩; intro u; simp; tauto
      · refine ⟨fun h => hab (Prod.mk.inj h).2.symm, ?_⟩; intro u; simp; tauto
      · linarith

    have hNoShort : ∀ e ∈ eds, nxt e ≠ e ∧ nxt (nxt e) ≠ e := by
      intro e he
      have hm1 : (e, nxt e) ∈ (hexPolarTriangles R).filterMap (triOpt t) := hPairMem e he
      rcases List.mem_filterMap.mp hm1 with ⟨T₁, hT₁, hOpt₁⟩
      obtain ⟨he_T₁, hn_T₁, he1_gt, _, _, hn2_lt⟩ := hPairWitness t T₁ e (nxt e) hOpt₁
      obtain ⟨hne1, hVerts₁⟩ := hTriPairVerts T₁ e (nxt e)
        (hTriV T₁ hT₁).2.2.2 he_T₁ hn_T₁ he1_gt hn2_lt
      refine ⟨hne1, ?_⟩
      intro h2
      have hm2 : (nxt e, e) ∈ (hexPolarTriangles R).filterMap (triOpt t) := by
        have hp' := hPairMem (nxt e) (hMaps e he)
        rwa [h2] at hp'
      rcases List.mem_filterMap.mp hm2 with ⟨T₂, hT₂, hOpt₂⟩
      obtain ⟨he'_T₂, he_rev_T₂, he'1_gt, _, _, he2_lt⟩ := hPairWitness t T₂ (nxt e) e hOpt₂
      obtain ⟨_, hVerts₂⟩ := hTriPairVerts T₂ (nxt e) e
        (hTriV T₂ hT₂).2.2.2 he'_T₂ he_rev_T₂ he'1_gt he2_lt
      have hT_eq : T₁ = T₂ := by
        apply hTriEq T₁ hT₁ T₂ hT₂
        intro u
        rw [hVerts₁ u, hVerts₂ u]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        tauto
      rw [hT_eq, hOpt₂] at hOpt₁
      injection hOpt₁ with hp_eq
      exact hne1 (Prod.mk.inj hp_eq).1

    have hSurfConst : ∀ j : ℕ, (hj : j < (rawSliceEdgeCycles R X t).length) →
        let cyc := (rawSliceEdgeCycles R X t)[j]'hj
        (∀ k : Fin cyc.length,
          cyc[k.val]'k.isLt ∈ eds ∧
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            nxt (cyc[k.val]'k.isLt)) →
        ∀ e ∈ cyc, (rawSliceSurfComps R X t).getD j 0 = sublevelCompIdx R X t e.2 := by
      intro j hj cyc hStep e he
      rcases List.mem_iff_getElem.mp he with ⟨k₀, hk₀, rfl⟩
      have h0 : 0 < cyc.length := Nat.zero_lt_of_lt hk₀
      have hSurfHead : (rawSliceSurfComps R X t).getD j 0 = sublevelCompIdx R X t (cyc[0]'h0).2 := by
        have hj_map : j < (rawSliceSurfComps R X t).length := by
          unfold rawSliceSurfComps
          rw [List.length_map]
          exact hj
        rw [List.getD_eq_getElem (rawSliceSurfComps R X t) 0 hj_map]
        simp only [rawSliceSurfComps, List.getElem_map]
        change (match cyc with | [] => 0 | e₀ :: _ => sublevelCompIdx R X t e₀.2) = _
        revert h0
        cases cyc with
        | nil => intro h0; cases h0
        | cons e₀ tl => intro _; rfl
      rw [hSurfHead]
      have hWalk : ∀ m : ℕ, (hm : m < cyc.length) →
          sublevelCompIdx R X t (cyc[0]'h0).2 = sublevelCompIdx R X t (cyc[m]'hm).2 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm1
          have hm : m < cyc.length := Nat.lt_of_succ_lt hm1
          obtain ⟨hem_eds, hem_nxt⟩ := hStep ⟨m, hm⟩
          have hmod : (m + 1) % cyc.length = m + 1 := Nat.mod_eq_of_lt hm1
          have hnxt_eq : cyc[m + 1]'hm1 = nxt (cyc[m]'hm) := by
            rw [← getElem_idx_eq cyc (Nat.mod_lt _ (Nat.zero_lt_of_lt hm)) hm1 hmod]
            exact hem_nxt
          have hp_mem : (cyc[m]'hm, nxt (cyc[m]'hm)) ∈ activeTransitionPairs R X t :=
            hPairMem _ hem_eds
          rw [ih hm, hnxt_eq]
          exact hTransComp t _ hp_mem
      exact hWalk k₀ hk₀

    exact ⟨hEdsNd, hMemEdsIff, hPairToNxt, fun e he => ⟨hMaps e he, hPairMem e he⟩,
      hInj, hNoShort, hSurfConst⟩

  have s2_slab_eq : ∀ t₁ t₂ : ℝ,
      (∀ u < hexPolarNumVerts R,
        ((X u).2 < t₁ ↔ (X u).2 < t₂) ∧ (t₁ < (X u).2 ↔ t₂ < (X u).2)) →
      activeTransitionPairs R X t₁ = activeTransitionPairs R X t₂ ∧
      rawSliceEdgeCycles R X t₁ = rawSliceEdgeCycles R X t₂ := by
    intro t₁ t₂ hEqSign
    have dec_congr : ∀ {P Q : Prop}, (P ↔ Q) →
        @decide P (Classical.propDecidable P) = @decide Q (Classical.propDecidable Q) :=
      fun h => congrArg (fun R_p => @decide R_p (Classical.propDecidable R_p)) (propext h)
    have hPairs : activeTransitionPairs R X t₁ = activeTransitionPairs R X t₂ := by
      unfold activeTransitionPairs
      apply List.filterMap_congr
      intro T hT
      rcases hTriV T hT with ⟨h1, h2, h3, _⟩
      have heVerts : ∀ e ∈ ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] : List (ℕ × ℕ)),
          e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R := by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
      have hFindIn :
          ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] : List (ℕ × ℕ)).find?
            (fun e => @decide ((X e.1).2 > t₁ ∧ t₁ > (X e.2).2) (Classical.propDecidable _)) =
          ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] : List (ℕ × ℕ)).find?
            (fun e => @decide ((X e.1).2 > t₂ ∧ t₂ > (X e.2).2) (Classical.propDecidable _)) := by
        apply List.find?_congr
        intro e he
        obtain ⟨he1, he2⟩ := heVerts e he
        exact dec_congr ⟨fun h => ⟨(hEqSign e.1 he1).2.mp h.1, (hEqSign e.2 he2).1.mp h.2⟩,
                         fun h => ⟨(hEqSign e.1 he1).2.mpr h.1, (hEqSign e.2 he2).1.mpr h.2⟩⟩
      have hFindOut :
          ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] : List (ℕ × ℕ)).find?
            (fun e => @decide ((X e.1).2 < t₁ ∧ t₁ < (X e.2).2) (Classical.propDecidable _)) =
          ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] : List (ℕ × ℕ)).find?
            (fun e => @decide ((X e.1).2 < t₂ ∧ t₂ < (X e.2).2) (Classical.propDecidable _)) := by
        apply List.find?_congr
        intro e he
        obtain ⟨he1, he2⟩ := heVerts e he
        exact dec_congr ⟨fun h => ⟨(hEqSign e.1 he1).1.mp h.1, (hEqSign e.2 he2).2.mp h.2⟩,
                         fun h => ⟨(hEqSign e.1 he1).1.mpr h.1, (hEqSign e.2 he2).2.mpr h.2⟩⟩
      dsimp only
      rw [hFindIn, hFindOut]
    have hEds : activeMeshEdges R X t₁ = activeMeshEdges R X t₂ := by
      unfold activeMeshEdges; rw [hPairs]
    have hNxt : nextActiveEdge R X t₁ = nextActiveEdge R X t₂ := by
      funext e; unfold nextActiveEdge; rw [hPairs]
    have hCycs : rawSliceEdgeCycles R X t₁ = rawSliceEdgeCycles R X t₂ := by
      unfold rawSliceEdgeCycles; rw [hEds, hNxt]
    exact ⟨hPairs, hCycs⟩

  
  
  
  let e_in : ℕ × ℕ := (w 5, w 0)
  let e_out : ℕ × ℕ := (w L, w (L - 1))
  let t_star : ℝ := (X v₀).2
  let t_ref_m : ℝ := t_star - δ_win / 2
  let t_ref_p : ℝ := t_star + δ_win / 2
  let spokes_m : List (ℕ × ℕ) := (List.range L).map (fun m => (v₀, w m))
  let spokes_p : List (ℕ × ℕ) := (List.range (6 - L)).map (fun r => (w (5 - r), v₀))

  have hL_lo : 1 ≤ L := hL.1
  have hL_hi : L ≤ 5 := hL.2

  
  have hVertWin : ∀ u < hexPolarNumVerts R, u ≠ v₀ →
      (X u).2 < t_star - δ_win ∨ t_star + δ_win < (X u).2 := by
    intro u hu hne
    by_cases hu_int : u < hexPolarNumIntVerts R
    · have hsep := h_sep u hu_int hne
      rw [lt_abs] at hsep
      rcases hsep with h1 | h2
      · right; dsimp [t_star]; linarith
      · left; dsimp [t_star]; linarith
    · left
      rw [hBdy u (Nat.le_of_not_lt hu_int) hu]
      dsimp [t_star]
      linarith

  
  have hIntLtV : hexPolarNumIntVerts R < hexPolarNumVerts R := by
    dsimp only [hexPolarNumIntVerts, hexPolarNumVerts]
    have hlt : R - 1 < R + 1 := by omega
    have hpos : 0 < 3 * R := by omega
    have hmul : 3 * R * (R - 1) < 3 * R * (R + 1) := Nat.mul_lt_mul_of_pos_left hlt hpos
    omega

  have hWinSign : ∀ η ∈ Set.Ioo (0 : ℝ) δ_win,
      0 < t_star - η ∧ (∀ v < hexPolarNumIntVerts R, t_star - η ≠ (X v).2) ∧
      0 < t_star + η ∧ (∀ v < hexPolarNumIntVerts R, t_star + η ≠ (X v).2) ∧
      (∀ u < hexPolarNumVerts R,
        ((X u).2 < t_star - η ↔ (X u).2 < t_ref_m) ∧
        (t_star - η < (X u).2 ↔ t_ref_m < (X u).2)) ∧
      (∀ u < hexPolarNumVerts R,
        ((X u).2 < t_star + η ↔ (X u).2 < t_ref_p) ∧
        (t_star + η < (X u).2 ↔ t_ref_p < (X u).2)) := by
    intro η ⟨hη_pos, hη_lt⟩
    refine ⟨by dsimp [t_star]; linarith, ?_, by dsimp [t_star]; linarith, ?_, ?_, ?_⟩
    · intro v hv heq
      by_cases hv0 : v = v₀
      · subst hv0; dsimp [t_star] at heq; linarith
      · rcases hVertWin v (lt_trans hv hIntLtV) hv0 with hlo | hhi <;>
          linarith
    · intro v hv heq
      by_cases hv0 : v = v₀
      · subst hv0; dsimp [t_star] at heq; linarith
      · rcases hVertWin v (lt_trans hv hIntLtV) hv0 with hlo | hhi <;>
          linarith
    · intro u hu
      by_cases hu0 : u = v₀
      · subst hu0
        dsimp [t_star, t_ref_m]
        exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
               ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
      · rcases hVertWin u hu hu0 with hlo | hhi
        · dsimp [t_ref_m]
          exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩,
                 ⟨fun h => by linarith, fun h => by linarith⟩⟩
        · dsimp [t_ref_m]
          exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
                 ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
    · intro u hu
      by_cases hu0 : u = v₀
      · subst hu0
        dsimp [t_star, t_ref_p]
        exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩,
               ⟨fun h => by linarith, fun h => by linarith⟩⟩
      · rcases hVertWin u hu hu0 with hlo | hhi
        · dsimp [t_ref_p]
          exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩,
                 ⟨fun h => by linarith, fun h => by linarith⟩⟩
        · dsimp [t_ref_p]
          exact ⟨⟨fun h => by linarith, fun _ => by linarith⟩,
                 ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

  
  have hw_inj : ∀ m₁ < 6, ∀ m₂ < 6, w m₁ = w m₂ → m₁ = m₂ := by
    have hinj := (List.nodup_map_iff_inj_on List.nodup_range).mp hw_nd
    intro m₁ hm₁ m₂ hm₂ heq
    exact hinj m₁ (List.mem_range.mpr hm₁) m₂ (List.mem_range.mpr hm₂) heq

  have hSp_m_ne : 1 ≤ spokes_m.length := by simp [spokes_m]; omega
  have hSp_p_ne : 1 ≤ spokes_p.length := by simp [spokes_p]; omega

  have hSp_p_nd : spokes_p.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro r₁ hr₁ r₂ hr₂ heq
    rw [List.mem_range] at hr₁ hr₂
    have hw_eq : w (5 - r₁) = w (5 - r₂) := (Prod.mk.inj heq).1
    have hsub_eq : 5 - r₁ = 5 - r₂ := hw_inj (5 - r₁) (by omega) (5 - r₂) (by omega) hw_eq
    omega

  have he_ne : e_in ≠ e_out := by
    intro heq
    rcases Prod.mk.inj heq with ⟨h1, h2⟩
    have hm1 : 5 = L := hw_inj 5 (by omega) L (by omega) h1
    have hm2 : 0 = L - 1 := hw_inj 0 (by omega) (L - 1) (by omega) h2
    omega

  have he_in_not_sp_m : e_in ∉ spokes_m := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨m, _, hm_eq⟩
    exact (hw_lt 5 (by omega)).2 (Prod.mk.inj hm_eq).1.symm

  have he_out_not_sp_m : e_out ∉ spokes_m := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨m, _, hm_eq⟩
    exact (hw_lt L (by omega)).2 (Prod.mk.inj hm_eq).1.symm

  
  have hStarDirEdges : ∀ m < 6,
      (v₀, w m) ∈ hexPolarDirEdges R ∧
      (w m, w ((m + 1) % 6)) ∈ hexPolarDirEdges R ∧
      (w ((m + 1) % 6), v₀) ∈ hexPolarDirEdges R := by
    intro m hm
    unfold hexPolarDirEdges
    rcases hStarMem m hm with hT | hT | hT
    · exact ⟨List.mem_flatMap.mpr ⟨_, hT, by simp⟩,
             List.mem_flatMap.mpr ⟨_, hT, by simp⟩,
             List.mem_flatMap.mpr ⟨_, hT, by simp⟩⟩
    · exact ⟨List.mem_flatMap.mpr ⟨_, hT, by simp⟩,
             List.mem_flatMap.mpr ⟨_, hT, by simp⟩,
             List.mem_flatMap.mpr ⟨_, hT, by simp⟩⟩
    · exact ⟨List.mem_flatMap.mpr ⟨_, hT, by simp⟩,
             List.mem_flatMap.mpr ⟨_, hT, by simp⟩,
             List.mem_flatMap.mpr ⟨_, hT, by simp⟩⟩

  have he_in_dir : e_in ∈ hexPolarDirEdges R ∧ (X e_in.1).2 > t_ref_m ∧ t_ref_m > (X e_in.2).2 := by
    have hd := (hStarDirEdges 5 (by omega)).2.1
    have hhi5 := hw_hi 5 hL_hi (by omega)
    have hlo0 := hw_lo 0 hL_lo
    exact ⟨hd, by dsimp [e_in, t_ref_m, t_star]; linarith, by dsimp [e_in, t_ref_m, t_star]; linarith⟩

  have he_out_dir : e_out ∈ hexPolarDirEdges R ∧ (X e_out.1).2 > t_ref_m ∧ t_ref_m > (X e_out.2).2 := by
    have hd_rev : (w (L - 1), w L) ∈ hexPolarDirEdges R := by
      have hd := (hStarDirEdges (L - 1) (by omega)).2.1
      have hmod : (L - 1 + 1) % 6 = L := by omega
      rwa [hmod] at hd
    have hhiL := hw_hi L le_rfl (by omega)
    have hloL1 := hw_lo (L - 1) (by omega)
    have hwL_lt : w L < hexPolarNumVerts R := (hw_lt L (by omega)).1
    have hwL_int : w L < hexPolarNumIntVerts R := by
      by_contra hge
      have h0 := hBdy (w L) (Nat.le_of_not_lt hge) hwL_lt
      linarith
    have hd_out : e_out ∈ hexPolarDirEdges R := by
      rcases hDirRev _ hd_rev with ⟨_, hge⟩ | hrev
      · omega
      · exact hrev
    exact ⟨hd_out, by dsimp [e_out, t_ref_m, t_star]; linarith, by dsimp [e_out, t_ref_m, t_star]; linarith⟩

  have hSp_m_dir : ∀ e ∈ spokes_m,
      e ∈ hexPolarDirEdges R ∧ (X e.1).2 > t_ref_m ∧ t_ref_m > (X e.2).2 := by
    intro e he
    rcases List.mem_map.mp he with ⟨m, hm_r, rfl⟩
    have hm_L : m < L := List.mem_range.mp hm_r
    have hd := (hStarDirEdges m (by omega)).1
    have hlo := hw_lo m hm_L
    exact ⟨hd, by dsimp [t_ref_m, t_star]; linarith, by dsimp [t_ref_m, t_star]; linarith⟩

  have hSp_p_dir : ∀ e ∈ spokes_p,
      e ∈ hexPolarDirEdges R ∧ (X e.1).2 > t_ref_p ∧ t_ref_p > (X e.2).2 := by
    intro e he
    rcases List.mem_map.mp he with ⟨r, hr_r, rfl⟩
    have hr_lt : r < 6 - L := List.mem_range.mp hr_r
    have hd := (hStarDirEdges (4 - r) (by omega)).2.2
    have hmod : (4 - r + 1) % 6 = 5 - r := by omega
    rw [hmod] at hd
    have hhi := hw_hi (5 - r) (by omega) (by omega)
    exact ⟨hd, by dsimp [t_ref_p, t_star]; linarith, by dsimp [t_ref_p, t_star]; linarith⟩

  
  have hExtBounds_m : ∀ e : ℕ × ℕ,
      e ∈ hexPolarDirEdges R → (X e.1).2 > t_ref_m → t_ref_m > (X e.2).2 → e ∉ spokes_m →
      e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R ∧
      e.1 ≠ v₀ ∧ e.2 ≠ v₀ ∧
      t_star + δ_win < (X e.1).2 ∧ (X e.2).2 < t_star - δ_win := by
    intro e he_dir he1_gt he2_lt he_nsp
    rcases List.mem_flatMap.mp he_dir with ⟨T, hT, he_T⟩
    rcases hTriV T hT with ⟨hT1, hT2, hT3, _⟩
    have he_V : e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_T
      rcases he_T with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    have he2_ne : e.2 ≠ v₀ := by
      intro heq
      rw [heq] at he2_lt
      dsimp [t_ref_m, t_star] at he2_lt
      linarith
    have he1_ne : e.1 ≠ v₀ := by
      intro heq
      have hv0_T : v₀ ∈ [T.1, T.2.1, T.2.2] := by
        rw [← heq]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_T ⊢
        rcases he_T with h | h | h <;> rw [h] <;> simp
      obtain ⟨m, hm6, hT_sh⟩ := (hStarChar T hT).mp hv0_T
      have hwm_ne : w m ≠ v₀ := (hw_lt m hm6).2
      have hwm1_ne : w ((m + 1) % 6) ≠ v₀ := (hw_lt ((m + 1) % 6) (Nat.mod_lt _ (by omega))).2
      have he_eq_wm : e = (v₀, w m) := by
        rcases hT_sh with rfl | rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he_T <;>
          (rcases he_T with rfl | rfl | rfl <;> first | rfl | exact False.elim (hwm_ne heq) | exact False.elim (hwm1_ne heq))
      rw [he_eq_wm] at he2_lt he_nsp
      have hm_lt_L : m < L := by
        by_contra hge
        have hhi := hw_hi m (Nat.le_of_not_lt hge) hm6
        dsimp [t_ref_m, t_star] at he2_lt
        linarith
      exact he_nsp (List.mem_map.mpr ⟨m, List.mem_range.mpr hm_lt_L, rfl⟩)
    have hhi_e1 : t_star + δ_win < (X e.1).2 := by
      rcases hVertWin e.1 he_V.1 he1_ne with hlo | hhi
      · dsimp [t_ref_m] at he1_gt; linarith
      · exact hhi
    have hlo_e2 : (X e.2).2 < t_star - δ_win := by
      rcases hVertWin e.2 he_V.2 he2_ne with hlo | hhi
      · exact hlo
      · dsimp [t_ref_m] at he2_lt; linarith
    exact ⟨he_V.1, he_V.2, he1_ne, he2_ne, hhi_e1, hlo_e2⟩

  have hExtDirEq : ∀ e : ℕ × ℕ,
      (e ∈ hexPolarDirEdges R ∧ (X e.1).2 > t_ref_m ∧ t_ref_m > (X e.2).2 ∧ e ∉ spokes_m) ↔
      (e ∈ hexPolarDirEdges R ∧ (X e.1).2 > t_ref_p ∧ t_ref_p > (X e.2).2 ∧ e ∉ spokes_p) := by
    intro e
    constructor
    · rintro ⟨he_dir, he1_gt, he2_lt, he_nsp⟩
      obtain ⟨_, _, _, he2_ne, hhi_e1, hlo_e2⟩ := hExtBounds_m e he_dir he1_gt he2_lt he_nsp
      refine ⟨he_dir, by dsimp [t_ref_p]; linarith, by dsimp [t_ref_p]; linarith, ?_⟩
      intro hsp_p
      rcases List.mem_map.mp hsp_p with ⟨r, _, hr_eq⟩
      exact he2_ne (Prod.mk.inj hr_eq).2.symm
    · rintro ⟨he_dir, he1_gt, he2_lt, he_nsp_p⟩
      rcases List.mem_flatMap.mp he_dir with ⟨T, hT, he_T⟩
      rcases hTriV T hT with ⟨hT1, hT2, hT3, _⟩
      have he_V : e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_T
        rcases he_T with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
      have he1_ne : e.1 ≠ v₀ := by
        intro heq
        rw [heq] at he1_gt
        dsimp [t_ref_p, t_star] at he1_gt
        linarith
      have he2_ne : e.2 ≠ v₀ := by
        intro heq
        have hv0_T : v₀ ∈ [T.1, T.2.1, T.2.2] := by
          rw [← heq]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he_T ⊢
          rcases he_T with h | h | h <;> rw [h] <;> simp
        obtain ⟨m, hm6, hT_sh⟩ := (hStarChar T hT).mp hv0_T
        have hwm_ne : w m ≠ v₀ := (hw_lt m hm6).2
        have hwm1_ne : w ((m + 1) % 6) ≠ v₀ := (hw_lt ((m + 1) % 6) (Nat.mod_lt _ (by omega))).2
        have he_eq_wm1 : e = (w ((m + 1) % 6), v₀) := by
          rcases hT_sh with rfl | rfl | rfl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he_T <;>
            (rcases he_T with rfl | rfl | rfl <;> first | rfl | exact False.elim (hwm_ne heq) | exact False.elim (hwm1_ne heq))
        rw [he_eq_wm1] at he1_gt he_nsp_p
        let idx := (m + 1) % 6
        have hidx_lt6 : idx < 6 := Nat.mod_lt _ (by omega)
        have hL_le_idx : L ≤ idx := by
          by_contra hlt
          have hlo := hw_lo idx (Nat.lt_of_not_le hlt)
          dsimp [t_ref_p, t_star] at he1_gt
          linarith
        have hsub : 5 - (5 - idx) = idx := by omega
        exact he_nsp_p (List.mem_map.mpr ⟨5 - idx, List.mem_range.mpr (by omega), by simp [hsub, idx]⟩)
      have hhi_e1 : t_star + δ_win < (X e.1).2 := by
        rcases hVertWin e.1 he_V.1 he1_ne with hlo | hhi
        · dsimp [t_ref_p] at he1_gt; linarith
        · exact hhi
      have hlo_e2 : (X e.2).2 < t_star - δ_win := by
        rcases hVertWin e.2 he_V.2 he2_ne with hlo | hhi
        · exact hlo
        · dsimp [t_ref_p] at he2_lt; linarith
      refine ⟨he_dir, by dsimp [t_ref_m]; linarith, by dsimp [t_ref_m]; linarith, ?_⟩
      intro hsp_m
      rcases List.mem_map.mp hsp_m with ⟨m, _, hm_eq⟩
      exact he1_ne (Prod.mk.inj hm_eq).1.symm

  
  have hStarOptHLL : ∀ (t : ℝ) (a b : ℕ) (T : ℕ × ℕ × ℕ),
      (T = (v₀, a, b) ∨ T = (b, v₀, a) ∨ T = (a, b, v₀)) →
      t < (X v₀).2 → (X a).2 < t → (X b).2 < t →
      triOpt t T = some ((v₀, a), (v₀, b)) := by
    intro t a b T hSh hv ha hb
    rcases hSh with rfl | rfl | rfl <;>
      simp only [triOpt, List.find?, hpIn_t, hpIn_f1, hpOut_t, hpOut_f1, hpOut_f2, hv, ha, hb]

  have hStarOptHLH : ∀ (t : ℝ) (a b : ℕ) (T : ℕ × ℕ × ℕ),
      (T = (v₀, a, b) ∨ T = (b, v₀, a) ∨ T = (a, b, v₀)) →
      t < (X v₀).2 → (X a).2 < t → t < (X b).2 →
      triOpt t T = some ((v₀, a), (b, a)) := by
    intro t a b T hSh hv ha hb
    rcases hSh with rfl | rfl | rfl <;>
      simp only [triOpt, List.find?, hpIn_t, hpIn_f1, hpIn_f2, hpOut_t, hpOut_f1, hv, ha, hb]

  have hStarOptHHL : ∀ (t : ℝ) (a b : ℕ) (T : ℕ × ℕ × ℕ),
      (T = (v₀, a, b) ∨ T = (b, v₀, a) ∨ T = (a, b, v₀)) →
      t < (X v₀).2 → t < (X a).2 → (X b).2 < t →
      triOpt t T = some ((a, b), (v₀, b)) := by
    intro t a b T hSh hv ha hb
    rcases hSh with rfl | rfl | rfl <;>
      simp only [triOpt, List.find?, hpIn_t, hpIn_f1, hpIn_f2, hpOut_t, hpOut_f1, hv, ha, hb]

  have hStarOptHHH : ∀ (t : ℝ) (a b : ℕ) (T : ℕ × ℕ × ℕ),
      (T = (v₀, a, b) ∨ T = (b, v₀, a) ∨ T = (a, b, v₀)) →
      t < (X v₀).2 → t < (X a).2 → t < (X b).2 →
      triOpt t T = none := by
    intro t a b T hSh hv ha hb
    rcases hSh with rfl | rfl | rfl <;>
      simp only [triOpt, List.find?, hpIn_f2, hpOut_f1, hv, ha, hb]

  have hStarOptLHL : ∀ (t : ℝ) (a b : ℕ) (T : ℕ × ℕ × ℕ),
      (T = (v₀, a, b) ∨ T = (b, v₀, a) ∨ T = (a, b, v₀)) →
      (X v₀).2 < t → t < (X a).2 → (X b).2 < t →
      triOpt t T = some ((a, b), (a, v₀)) := by
    intro t a b T hSh hv ha hb
    rcases hSh with rfl | rfl | rfl <;>
      simp only [triOpt, List.find?, hpIn_t, hpIn_f1, hpOut_t, hpOut_f1, hpOut_f2, hv, ha, hb]

  have hStarOptLHH : ∀ (t : ℝ) (a b : ℕ) (T : ℕ × ℕ × ℕ),
      (T = (v₀, a, b) ∨ T = (b, v₀, a) ∨ T = (a, b, v₀)) →
      (X v₀).2 < t → t < (X a).2 → t < (X b).2 →
      triOpt t T = some ((b, v₀), (a, v₀)) := by
    intro t a b T hSh hv ha hb
    rcases hSh with rfl | rfl | rfl <;>
      simp only [triOpt, List.find?, hpIn_t, hpIn_f1, hpIn_f2, hpOut_t, hpOut_f1, hv, ha, hb]

  have hStarOptLLH : ∀ (t : ℝ) (a b : ℕ) (T : ℕ × ℕ × ℕ),
      (T = (v₀, a, b) ∨ T = (b, v₀, a) ∨ T = (a, b, v₀)) →
      (X v₀).2 < t → (X a).2 < t → t < (X b).2 →
      triOpt t T = some ((b, v₀), (b, a)) := by
    intro t a b T hSh hv ha hb
    rcases hSh with rfl | rfl | rfl <;>
      simp only [triOpt, List.find?, hpIn_t, hpIn_f1, hpOut_t, hpOut_f1, hpOut_f2, hv, ha, hb]

  have hMemTriOfStar : ∀ m < 6, ∃ T ∈ hexPolarTriangles R,
      T = (v₀, w m, w ((m + 1) % 6)) ∨
      T = (w ((m + 1) % 6), v₀, w m) ∨
      T = (w m, w ((m + 1) % 6), v₀) := by
    intro m hm
    rcases hStarMem m hm with h1 | h2 | h3
    · exact ⟨_, h1, Or.inl rfl⟩
    · exact ⟨_, h2, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, h3, Or.inr (Or.inr rfl)⟩

  have hPair_m_in : (e_in, spokes_m[0]'hSp_m_ne) ∈ activeTransitionPairs R X t_ref_m := by
    obtain ⟨T, hT, hSh⟩ := hMemTriOfStar 5 (by omega)
    have hhi5 := hw_hi 5 hL_hi (by omega)
    have hlo0 := hw_lo 0 hL_lo
    have hOpt := hStarOptHHL t_ref_m (w 5) (w 0) T hSh
      (by dsimp [t_ref_m, t_star]; linarith)
      (by dsimp [t_ref_m, t_star]; linarith)
      (by dsimp [t_ref_m, t_star]; linarith)
    change _ ∈ (hexPolarTriangles R).filterMap (triOpt t_ref_m)
    refine List.mem_filterMap.mpr ⟨T, hT, ?_⟩
    simpa [e_in, spokes_m] using hOpt

  have hPair_m_mid : ∀ r, (hr : r + 1 < spokes_m.length) →
      (spokes_m[r]'(Nat.lt_of_succ_lt hr), spokes_m[r + 1]'hr) ∈
        activeTransitionPairs R X t_ref_m := by
    intro r hr
    have hr1_L : r + 1 < L := by simpa [spokes_m] using hr
    obtain ⟨T, hT, hSh⟩ := hMemTriOfStar r (by omega)
    have hmod : (r + 1) % 6 = r + 1 := by omega
    rw [hmod] at hSh
    have hlor := hw_lo r (by omega)
    have hlor1 := hw_lo (r + 1) hr1_L
    have hOpt := hStarOptHLL t_ref_m (w r) (w (r + 1)) T hSh
      (by dsimp [t_ref_m, t_star]; linarith)
      (by dsimp [t_ref_m, t_star]; linarith)
      (by dsimp [t_ref_m, t_star]; linarith)
    change _ ∈ (hexPolarTriangles R).filterMap (triOpt t_ref_m)
    refine List.mem_filterMap.mpr ⟨T, hT, ?_⟩
    simpa [spokes_m] using hOpt

  have hPair_m_out :
      (spokes_m[spokes_m.length - 1]'(Nat.sub_lt hSp_m_ne zero_lt_one), e_out) ∈
        activeTransitionPairs R X t_ref_m := by
    obtain ⟨T, hT, hSh⟩ := hMemTriOfStar (L - 1) (by omega)
    have hmod : (L - 1 + 1) % 6 = L := by omega
    rw [hmod] at hSh
    have hloL1 := hw_lo (L - 1) (by omega)
    have hhiL := hw_hi L le_rfl (by omega)
    have hOpt := hStarOptHLH t_ref_m (w (L - 1)) (w L) T hSh
      (by dsimp [t_ref_m, t_star]; linarith)
      (by dsimp [t_ref_m, t_star]; linarith)
      (by dsimp [t_ref_m, t_star]; linarith)
    change _ ∈ (hexPolarTriangles R).filterMap (triOpt t_ref_m)
    refine List.mem_filterMap.mpr ⟨T, hT, ?_⟩
    simpa [spokes_m, e_out] using hOpt

  have hPair_p_in : (e_in, spokes_p[0]'hSp_p_ne) ∈ activeTransitionPairs R X t_ref_p := by
    obtain ⟨T, hT, hSh⟩ := hMemTriOfStar 5 (by omega)
    have hhi5 := hw_hi 5 hL_hi (by omega)
    have hlo0 := hw_lo 0 hL_lo
    have hOpt := hStarOptLHL t_ref_p (w 5) (w 0) T hSh
      (by dsimp [t_ref_p, t_star]; linarith)
      (by dsimp [t_ref_p, t_star]; linarith)
      (by dsimp [t_ref_p, t_star]; linarith)
    change _ ∈ (hexPolarTriangles R).filterMap (triOpt t_ref_p)
    refine List.mem_filterMap.mpr ⟨T, hT, ?_⟩
    simpa [e_in, spokes_p] using hOpt

  have hPair_p_mid : ∀ r, (hr : r + 1 < spokes_p.length) →
      (spokes_p[r]'(Nat.lt_of_succ_lt hr), spokes_p[r + 1]'hr) ∈
        activeTransitionPairs R X t_ref_p := by
    intro r hr
    have hr1_lt : r + 1 < 6 - L := by simpa [spokes_p] using hr
    obtain ⟨T, hT, hSh⟩ := hMemTriOfStar (4 - r) (by omega)
    have hmod : (4 - r + 1) % 6 = 5 - r := by omega
    rw [hmod] at hSh
    have hhi_a := hw_hi (4 - r) (by omega) (by omega)
    have hhi_b := hw_hi (5 - r) (by omega) (by omega)
    have hOpt := hStarOptLHH t_ref_p (w (4 - r)) (w (5 - r)) T hSh
      (by dsimp [t_ref_p, t_star]; linarith)
      (by dsimp [t_ref_p, t_star]; linarith)
      (by dsimp [t_ref_p, t_star]; linarith)
    change _ ∈ (hexPolarTriangles R).filterMap (triOpt t_ref_p)
    refine List.mem_filterMap.mpr ⟨T, hT, ?_⟩
    have hsub : 5 - (r + 1) = 4 - r := by omega
    simpa [spokes_p, hsub] using hOpt

  have hPair_p_out :
      (spokes_p[spokes_p.length - 1]'(Nat.sub_lt hSp_p_ne zero_lt_one), e_out) ∈
        activeTransitionPairs R X t_ref_p := by
    obtain ⟨T, hT, hSh⟩ := hMemTriOfStar (L - 1) (by omega)
    have hmod : (L - 1 + 1) % 6 = L := by omega
    rw [hmod] at hSh
    have hloL1 := hw_lo (L - 1) (by omega)
    have hhiL := hw_hi L le_rfl (by omega)
    have hOpt := hStarOptLLH t_ref_p (w (L - 1)) (w L) T hSh
      (by dsimp [t_ref_p, t_star]; linarith)
      (by dsimp [t_ref_p, t_star]; linarith)
      (by dsimp [t_ref_p, t_star]; linarith)
    change _ ∈ (hexPolarTriangles R).filterMap (triOpt t_ref_p)
    refine List.mem_filterMap.mpr ⟨T, hT, ?_⟩
    have hsub : 5 - (6 - L - 1) = L := by omega
    simpa [spokes_p, e_out, hsub] using hOpt

  have hNonStar : ∀ p ∈ activeTransitionPairs R X t_ref_m,
      p.1 ∉ spokes_m → p.1 ≠ e_in →
      p ∈ activeTransitionPairs R X t_ref_p ∧
      ∃ T ∈ hexPolarTriangles R,
        v₀ ∉ [T.1, T.2.1, T.2.2] ∧
        p.1 ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
        (p.2.2, p.2.1) ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
        (X p.1.1).2 > t_star ∧ t_star > (X p.1.2).2 ∧
        (X p.2.1).2 > t_star ∧ t_star > (X p.2.2).2 := by
    intro p hp hp_nsp hp_nin
    change p ∈ (hexPolarTriangles R).filterMap (triOpt t_ref_m) at hp
    rcases List.mem_filterMap.mp hp with ⟨T, hT, hOpt_m⟩
    have hv0_not_T : v₀ ∉ [T.1, T.2.1, T.2.2] := by
      intro hv0_T
      obtain ⟨m, hm6, hSh⟩ := (hStarChar T hT).mp hv0_T
      by_cases hmL : m < L
      · by_cases hm1 : m + 1 < L
        · have hmod : (m + 1) % 6 = m + 1 := by omega
          rw [hmod] at hSh
          have hlo1 := hw_lo m hmL
          have hlo2 := hw_lo (m + 1) hm1
          have hOpt := hStarOptHLL t_ref_m (w m) (w (m + 1)) T hSh
            (by dsimp [t_ref_m, t_star]; linarith)
            (by dsimp [t_ref_m, t_star]; linarith)
            (by dsimp [t_ref_m, t_star]; linarith)
          rw [hOpt] at hOpt_m
          injection hOpt_m with hp_eq
          have hp1_eq : p.1 = (v₀, w m) := ((Prod.mk.inj hp_eq).1).symm
          exact hp_nsp (hp1_eq ▸ List.mem_map.mpr ⟨m, List.mem_range.mpr hmL, rfl⟩)
        · have hm_eq : m = L - 1 := by omega
          subst hm_eq
          have hmod : (L - 1 + 1) % 6 = L := by omega
          rw [hmod] at hSh
          have hlo1 := hw_lo (L - 1) hmL
          have hhi2 := hw_hi L le_rfl (by omega)
          have hOpt := hStarOptHLH t_ref_m (w (L - 1)) (w L) T hSh
            (by dsimp [t_ref_m, t_star]; linarith)
            (by dsimp [t_ref_m, t_star]; linarith)
            (by dsimp [t_ref_m, t_star]; linarith)
          rw [hOpt] at hOpt_m
          injection hOpt_m with hp_eq
          have hp1_eq : p.1 = (v₀, w (L - 1)) := ((Prod.mk.inj hp_eq).1).symm
          exact hp_nsp (hp1_eq ▸ List.mem_map.mpr ⟨L - 1, List.mem_range.mpr hmL, rfl⟩)
      · by_cases hm5 : m < 5
        · have hmod : (m + 1) % 6 = m + 1 := by omega
          rw [hmod] at hSh
          have hhi1 := hw_hi m (Nat.le_of_not_lt hmL) hm6
          have hhi2 := hw_hi (m + 1) (by omega) (by omega)
          have hOpt := hStarOptHHH t_ref_m (w m) (w (m + 1)) T hSh
            (by dsimp [t_ref_m, t_star]; linarith)
            (by dsimp [t_ref_m, t_star]; linarith)
            (by dsimp [t_ref_m, t_star]; linarith)
          rw [hOpt] at hOpt_m
          cases hOpt_m
        · have hm_eq : m = 5 := by omega
          subst hm_eq
          have hhi5 := hw_hi 5 hL_hi (by omega)
          have hlo0 := hw_lo 0 hL_lo
          have hOpt := hStarOptHHL t_ref_m (w 5) (w 0) T hSh
            (by dsimp [t_ref_m, t_star]; linarith)
            (by dsimp [t_ref_m, t_star]; linarith)
            (by dsimp [t_ref_m, t_star]; linarith)
          rw [hOpt] at hOpt_m
          injection hOpt_m with hp_eq
          exact hp_nin ((Prod.mk.inj hp_eq).1).symm

    rcases hTriV T hT with ⟨hT1, hT2, hT3, _⟩
    have hTVertWin : ∀ u ∈ [T.1, T.2.1, T.2.2],
        (X u).2 < t_star - δ_win ∨ t_star + δ_win < (X u).2 := by
      intro u hu
      have hu_ne : u ≠ v₀ := fun heq => hv0_not_T (heq ▸ hu)
      have hu_V : u < hexPolarNumVerts R := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      exact hVertWin u hu_V hu_ne

    have hOpt_eq : triOpt t_ref_p T = triOpt t_ref_m T := by
      have dec_congr : ∀ {P Q : Prop}, (P ↔ Q) →
          @decide P (Classical.propDecidable P) = @decide Q (Classical.propDecidable Q) :=
        fun h => congrArg (fun R_p => @decide R_p (Classical.propDecidable R_p)) (propext h)
      have heMem : ∀ e ∈ triEdges T, e.1 ∈ [T.1, T.2.1, T.2.2] ∧ e.2 ∈ [T.1, T.2.1, T.2.2] := by
        intro e he
        simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> simp
      have hIn_eq : (triEdges T).find? (pIn t_ref_p) = (triEdges T).find? (pIn t_ref_m) := by
        apply List.find?_congr
        intro e he
        obtain ⟨he1, he2⟩ := heMem e he
        apply dec_congr
        rcases hTVertWin e.1 he1 with h1 | h1 <;> rcases hTVertWin e.2 he2 with h2 | h2 <;>
          (dsimp [t_ref_p, t_ref_m]; constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩)
      have hOut_eq : (triEdges T).find? (pOut t_ref_p) = (triEdges T).find? (pOut t_ref_m) := by
        apply List.find?_congr
        intro e he
        obtain ⟨he1, he2⟩ := heMem e he
        apply dec_congr
        rcases hTVertWin e.1 he1 with h1 | h1 <;> rcases hTVertWin e.2 he2 with h2 | h2 <;>
          (dsimp [t_ref_p, t_ref_m]; constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩)
      dsimp only [triOpt]
      change (match (triEdges T).find? (pIn t_ref_p), (triEdges T).find? (pOut t_ref_p) with
        | some (x, y), some (z, w) => some ((x, y), (w, z)) | _, _ => none) =
        (match (triEdges T).find? (pIn t_ref_m), (triEdges T).find? (pOut t_ref_m) with
        | some (x, y), some (z, w) => some ((x, y), (w, z)) | _, _ => none)
      rw [hIn_eq, hOut_eq]

    have hp_mem_p : p ∈ activeTransitionPairs R X t_ref_p :=
      List.mem_filterMap.mpr ⟨T, hT, hOpt_eq.trans hOpt_m⟩

    obtain ⟨hp1_T, hp2_T, hp11_gt, hp12_lt, hp21_gt, hp22_lt⟩ :=
      hPairWitness t_ref_m T p.1 p.2 (by simpa only [Prod.mk.eta] using hOpt_m)

    have hp_verts : p.1.1 ∈ [T.1, T.2.1, T.2.2] ∧ p.1.2 ∈ [T.1, T.2.1, T.2.2] ∧
        p.2.1 ∈ [T.1, T.2.1, T.2.2] ∧ p.2.2 ∈ [T.1, T.2.1, T.2.2] := by
      simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at hp1_T hp2_T
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases hp1_T with h | h | h <;> rw [h] <;> simp
      · rcases hp1_T with h | h | h <;> rw [h] <;> simp
      · rcases hp2_T with h | h | h <;> have h1 := (Prod.mk.inj h).2 <;> rw [h1] <;> simp
      · rcases hp2_T with h | h | h <;> have h2 := (Prod.mk.inj h).1 <;> rw [h2] <;> simp

    have h11_star : (X p.1.1).2 > t_star := by
      rcases hTVertWin p.1.1 hp_verts.1 with hlo | hhi
      · dsimp [t_ref_m] at hp11_gt; linarith
      · linarith
    have h21_star : (X p.2.1).2 > t_star := by
      rcases hTVertWin p.2.1 hp_verts.2.2.1 with hlo | hhi
      · dsimp [t_ref_m] at hp21_gt; linarith
      · linarith

    exact ⟨hp_mem_p, T, hT, hv0_not_T, hp1_T, hp2_T,
      h11_star, by dsimp [t_ref_m] at hp12_lt; linarith,
      h21_star, by dsimp [t_ref_m] at hp22_lt; linarith⟩

  
  
  
  have hHalfMem : δ_win / 2 ∈ Set.Ioo (0 : ℝ) δ_win := ⟨by linarith, by linarith⟩
  obtain ⟨ht_ref_m_pos, ht_ref_m_reg, ht_ref_p_pos, ht_ref_p_reg, _, _⟩ :=
    hWinSign (δ_win / 2) hHalfMem

  obtain ⟨hNd_ref_m, hMem_ref_m, hPairNxt_ref_m, hMapsPair_ref_m, hInj_ref_m, hNoShort_ref_m, _⟩ :=
    s2_reg_bij t_ref_m ht_ref_m_pos ht_ref_m_reg
  obtain ⟨hNd_ref_p, hMem_ref_p, hPairNxt_ref_p, hMapsPair_ref_p, hInj_ref_p, hNoShort_ref_p, _⟩ :=
    s2_reg_bij t_ref_p ht_ref_p_pos ht_ref_p_reg

  let eds_m := activeMeshEdges R X t_ref_m
  let nxt_m := nextActiveEdge R X t_ref_m
  let eds_p := activeMeshEdges R X t_ref_p
  let nxt_p := nextActiveEdge R X t_ref_p

  have hNxtAgree : ∀ e ∈ eds_m, e ∉ spokes_m → e ≠ e_in → nxt_p e = nxt_m e := by
    intro e he_m he_nsp he_nin
    have hp_m : (e, nxt_m e) ∈ activeTransitionPairs R X t_ref_m := (hMapsPair_ref_m e he_m).2
    have hp_p : (e, nxt_m e) ∈ activeTransitionPairs R X t_ref_p :=
      (hNonStar (e, nxt_m e) hp_m he_nsp he_nin).1
    exact (hPairNxt_ref_p (e, nxt_m e) hp_p).2

  obtain ⟨R_mid, extCycs, hLen_ref_m, hLen_ref_p, σ_m, σ_p,
      hAllExtMem, hAllExtNd, hExtLen3, hArcStep, hExtStep,
      hCycStep_ref_m, hCycStep_ref_p, hAlignRef⟩ :=
    s1_orbit_surgery eds_m eds_p nxt_m nxt_p spokes_m spokes_p e_in e_out
      hNd_ref_m (fun e he => (hMapsPair_ref_m e he).1) hInj_ref_m hNoShort_ref_m
      hNd_ref_p (fun e he => (hMapsPair_ref_p e he).1) hInj_ref_p hNoShort_ref_p
      hSp_m_ne hSp_p_ne hSp_p_nd he_ne
      ⟨(hMem_ref_m e_in).mpr he_in_dir, he_in_not_sp_m⟩
      ⟨(hMem_ref_m e_out).mpr he_out_dir, he_out_not_sp_m⟩
      (fun e he => (hMem_ref_m e).mpr (hSp_m_dir e he))
      (fun e he => (hMem_ref_p e).mpr (hSp_p_dir e he))
      (fun e => by rw [hMem_ref_m, hMem_ref_p]; simp only [and_assoc]; exact hExtDirEq e)
      (hPairNxt_ref_m _ hPair_m_in).2
      (fun r hr => (hPairNxt_ref_m _ (hPair_m_mid r hr)).2)
      (hPairNxt_ref_m _ hPair_m_out).2
      (hPairNxt_ref_p _ hPair_p_in).2
      (fun r hr => (hPairNxt_ref_p _ (hPair_p_mid r hr)).2)
      (hPairNxt_ref_p _ hPair_p_out).2
      hNxtAgree

  have hAllExtBounds : ∀ e ∈ R_mid ++ [e_in, e_out] ++ extCycs.flatMap id,
      e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R ∧
      e.1 ≠ v₀ ∧ e.2 ≠ v₀ ∧
      t_star + δ_win < (X e.1).2 ∧ (X e.2).2 < t_star - δ_win := by
    intro e he
    obtain ⟨he_eds, he_nsp⟩ := hAllExtMem e he
    obtain ⟨he_dir, he1_gt, he2_lt⟩ := (hMem_ref_m e).mp he_eds
    exact hExtBounds_m e he_dir he1_gt he2_lt he_nsp

  refine ⟨R_mid, extCycs, hAllExtBounds, hAllExtNd, hExtLen3, ?_, ?_, ?_⟩
  · 
    dsimp only
    intro r hr
    obtain ⟨he_eds, he_nsp, he_nin, he'_eq⟩ := hArcStep r hr
    let e := ([e_out] ++ R_mid ++ [e_in]).getD r (0, 0)
    have hp_m : (e, nxt_m e) ∈ activeTransitionPairs R X t_ref_m := (hMapsPair_ref_m e he_eds).2
    obtain ⟨_, T, hT, hv0_nT, he_T, hn_T, h1, h2, h3, h4⟩ :=
      hNonStar (e, nxt_m e) hp_m he_nsp he_nin
    refine ⟨T, hT, hv0_nT, he_T, ?_, h1, h2, ?_, ?_⟩
    · rwa [he'_eq]
    · rwa [he'_eq]
    · rwa [he'_eq]
  · 
    intro cyc hcyc k
    obtain ⟨he_eds, he_nsp, he_nin, he'_eq⟩ := hExtStep cyc hcyc k
    let e := cyc[k.val]'k.isLt
    have hp_m : (e, nxt_m e) ∈ activeTransitionPairs R X t_ref_m := (hMapsPair_ref_m e he_eds).2
    obtain ⟨_, T, hT, hv0_nT, he_T, hn_T, h1, h2, h3, h4⟩ :=
      hNonStar (e, nxt_m e) hp_m he_nsp he_nin
    refine ⟨T, hT, hv0_nT, he_T, ?_, h1, h2, ?_, ?_⟩
    · rwa [he'_eq]
    · rwa [he'_eq]
    · rwa [he'_eq]
  · 
    intro η hη
    let t_m := t_star - η
    let t_p := t_star + η
    obtain ⟨ht_m_pos, ht_m_reg, ht_p_pos, ht_p_reg, hEqSign_m, hEqSign_p⟩ := hWinSign η hη
    obtain ⟨hPairs_m, hCycs_m⟩ := s2_slab_eq t_m t_ref_m hEqSign_m
    obtain ⟨hPairs_p, hCycs_p⟩ := s2_slab_eq t_p t_ref_p hEqSign_p
    have hEds_m_eq : activeMeshEdges R X t_m = eds_m := by
      unfold activeMeshEdges; dsimp only [eds_m, activeMeshEdges]; rw [hPairs_m]
    have hNxt_m_eq : nextActiveEdge R X t_m = nxt_m := by
      funext e; unfold nextActiveEdge; dsimp only [nxt_m, nextActiveEdge]; rw [hPairs_m]
    have hEds_p_eq : activeMeshEdges R X t_p = eds_p := by
      unfold activeMeshEdges; dsimp only [eds_p, activeMeshEdges]; rw [hPairs_p]
    have hNxt_p_eq : nextActiveEdge R X t_p = nxt_p := by
      funext e; unfold nextActiveEdge; dsimp only [nxt_p, nextActiveEdge]; rw [hPairs_p]

    obtain ⟨_, _, _, _, _, _, hSurfConst_m⟩ := s2_reg_bij t_m ht_m_pos ht_m_reg
    obtain ⟨_, _, _, _, _, _, hSurfConst_p⟩ := s2_reg_bij t_p ht_p_pos ht_p_reg

    have hLen_m : (rawSliceEdgeCycles R X t_m).length = extCycs.length + 1 := by
      rw [hCycs_m]; exact hLen_ref_m
    have hLen_p : (rawSliceEdgeCycles R X t_p).length = extCycs.length + 1 := by
      rw [hCycs_p]; exact hLen_ref_p

    let e_rep : Fin (extCycs.length + 1) → ℕ × ℕ := fun i =>
      if hi0 : i.val = 0 then e_in
      else
        let cyc_i := extCycs[i.val - 1]'(by omega)
        have hc_pos : 0 < cyc_i.length := by
          have := hExtLen3 cyc_i (List.getElem_mem (by omega)); omega
        cyc_i[0]'hc_pos
    let u_rep : Fin (extCycs.length + 1) → ℕ := fun i => (e_rep i).2

    refine ⟨hLen_m, hLen_p, σ_m, σ_p, u_rep, ?_⟩
    intro i
    obtain ⟨⟨A_m, B_m, hAB_m, hBA_m⟩, ⟨A_p, B_p, hAB_p, hBA_p⟩⟩ := hAlignRef i
    have hSplit_m :
        (rawSliceEdgeCycles R X t_m)[(σ_m i).val]'(Nat.lt_of_lt_of_eq (σ_m i).isLt hLen_m.symm) =
          A_m ++ B_m := by
      rw [getElem_list_eq hCycs_m (σ_m i).val _ (Nat.lt_of_lt_of_eq (σ_m i).isLt hLen_ref_m.symm)]
      exact hAB_m
    have hSplit_p :
        (rawSliceEdgeCycles R X t_p)[(σ_p i).val]'(Nat.lt_of_lt_of_eq (σ_p i).isLt hLen_p.symm) =
          A_p ++ B_p := by
      rw [getElem_list_eq hCycs_p (σ_p i).val _ (Nat.lt_of_lt_of_eq (σ_p i).isLt hLen_ref_p.symm)]
      exact hAB_p

    let tgt_m := (R_mid ++ [e_in] ++ spokes_m ++ [e_out]) :: extCycs
    let tgt_p := (R_mid ++ [e_in] ++ spokes_p ++ [e_out]) :: extCycs

    have he_rep_props :
        e_rep i ∈ tgt_m[i.val]'i.isLt ∧
        e_rep i ∈ tgt_p[i.val]'i.isLt ∧
        u_rep i < hexPolarNumVerts R ∧
        u_rep i ≠ v₀ ∧
        (X (u_rep i)).2 < t_star := by
      by_cases hi0 : i.val = 0
      · have he_eq : e_rep i = e_in := by dsimp only [e_rep]; split_ifs; rfl
        have hu_eq : u_rep i = w 0 := by dsimp [u_rep]; rw [he_eq]
        have htgt_m0 : tgt_m[i.val]'i.isLt = R_mid ++ [e_in] ++ spokes_m ++ [e_out] := by
          rw [getElem_idx_eq tgt_m i.isLt (by simp [tgt_m]) hi0]; rfl
        have htgt_p0 : tgt_p[i.val]'i.isLt = R_mid ++ [e_in] ++ spokes_p ++ [e_out] := by
          rw [getElem_idx_eq tgt_p i.isLt (by simp [tgt_p]) hi0]; rfl
        have hlo0 := hw_lo 0 hL_lo
        refine ⟨by rw [he_eq, htgt_m0]; simp,
                by rw [he_eq, htgt_p0]; simp,
                by rw [hu_eq]; exact (hw_lt 0 (by omega)).1,
                by rw [hu_eq]; exact (hw_lt 0 (by omega)).2,
                by rw [hu_eq]; dsimp [t_star]; linarith⟩
      · have hc_lt : i.val - 1 < extCycs.length := by omega
        let cyc_i := extCycs[i.val - 1]'hc_lt
        have hc_pos : 0 < cyc_i.length := by
          have := hExtLen3 cyc_i (List.getElem_mem hc_lt); omega
        have he_eq : e_rep i = cyc_i[0]'hc_pos := by dsimp only [e_rep]; split_ifs; rfl
        have hi_succ : i.val = (i.val - 1) + 1 := by omega
        have htgt_mc : tgt_m[i.val]'i.isLt = cyc_i := by
          have hlt' : (i.val - 1) + 1 < tgt_m.length := by simp [tgt_m, hc_lt]
          rw [getElem_idx_eq tgt_m i.isLt hlt' hi_succ]
          rfl
        have htgt_pc : tgt_p[i.val]'i.isLt = cyc_i := by
          have hlt' : (i.val - 1) + 1 < tgt_p.length := by simp [tgt_p, hc_lt]
          rw [getElem_idx_eq tgt_p i.isLt hlt' hi_succ]
          rfl
        have he_all : cyc_i[0]'hc_pos ∈ R_mid ++ [e_in, e_out] ++ extCycs.flatMap id :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨cyc_i, List.getElem_mem hc_lt, List.getElem_mem hc_pos⟩)
        obtain ⟨_, he2_V, _, he2_ne, _, he2_lo⟩ := hAllExtBounds _ he_all
        refine ⟨by rw [he_eq, htgt_mc]; exact List.getElem_mem hc_pos,
                by rw [he_eq, htgt_pc]; exact List.getElem_mem hc_pos,
                by dsimp [u_rep]; rw [he_eq]; exact he2_V,
                by dsimp [u_rep]; rw [he_eq]; exact he2_ne,
                by dsimp [u_rep]; rw [he_eq]; linarith⟩

    obtain ⟨he_in_tgt_m, he_in_tgt_p, hu_lt_V, hu_ne_v0, hu_lt_tstar⟩ := he_rep_props

    have he_in_raw_m :
        e_rep i ∈ (rawSliceEdgeCycles R X t_m)[(σ_m i).val]'(Nat.lt_of_lt_of_eq (σ_m i).isLt hLen_m.symm) := by
      rw [hSplit_m, List.mem_append, or_comm, ← List.mem_append, ← hBA_m]
      exact he_in_tgt_m

    have he_in_raw_p :
        e_rep i ∈ (rawSliceEdgeCycles R X t_p)[(σ_p i).val]'(Nat.lt_of_lt_of_eq (σ_p i).isLt hLen_p.symm) := by
      rw [hSplit_p, List.mem_append, or_comm, ← List.mem_append, ← hBA_p]
      exact he_in_tgt_p

    have hStep_raw_m :
        let cyc := (rawSliceEdgeCycles R X t_m)[(σ_m i).val]'(Nat.lt_of_lt_of_eq (σ_m i).isLt hLen_m.symm)
        ∀ k : Fin cyc.length,
          cyc[k.val]'k.isLt ∈ activeMeshEdges R X t_m ∧
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            nextActiveEdge R X t_m (cyc[k.val]'k.isLt) := by
      have hmem_ref :
          (rawSliceEdgeCycles R X t_m)[(σ_m i).val]'(Nat.lt_of_lt_of_eq (σ_m i).isLt hLen_m.symm) ∈
            rawSliceEdgeCycles R X t_ref_m := by
        rw [← hCycs_m]
        exact List.getElem_mem _
      rw [hEds_m_eq, hNxt_m_eq]
      exact hCycStep_ref_m _ hmem_ref

    have hStep_raw_p :
        let cyc := (rawSliceEdgeCycles R X t_p)[(σ_p i).val]'(Nat.lt_of_lt_of_eq (σ_p i).isLt hLen_p.symm)
        ∀ k : Fin cyc.length,
          cyc[k.val]'k.isLt ∈ activeMeshEdges R X t_p ∧
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            nextActiveEdge R X t_p (cyc[k.val]'k.isLt) := by
      have hmem_ref :
          (rawSliceEdgeCycles R X t_p)[(σ_p i).val]'(Nat.lt_of_lt_of_eq (σ_p i).isLt hLen_p.symm) ∈
            rawSliceEdgeCycles R X t_ref_p := by
        rw [← hCycs_p]
        exact List.getElem_mem _
      rw [hEds_p_eq, hNxt_p_eq]
      exact hCycStep_ref_p _ hmem_ref

    exact ⟨⟨A_m, B_m, hSplit_m, hBA_m⟩,
           ⟨A_p, B_p, hSplit_p, hBA_p⟩,
           hu_lt_V, hu_ne_v0, hu_lt_tstar,
           hSurfConst_m (σ_m i).val _ hStep_raw_m (e_rep i) he_in_raw_m,
           hSurfConst_p (σ_p i).val _ hStep_raw_p (e_rep i) he_in_raw_p⟩


theorem c2_critical_base_link_embedded (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ L : ℕ) (w : ℕ → ℕ) (δ_win : ℝ)
    (R_mid : List (ℕ × ℕ)) (extCycs : List (List (ℕ × ℕ)))
    (hInj4 : ∀ t₁ ∈ hexPolarTriangles R, ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
      ∀ t₂ ∈ hexPolarTriangles R, ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
        plEvalTri X t₁ w₁ = plEvalTri X t₂ w₂ →
        ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u)
    (hDirNd : (hexPolarDirEdges R).Nodup)
    (hTriV : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧
      T.2.2 < hexPolarNumVerts R ∧ List.Nodup [T.1, T.2.1, T.2.2])
    (hTriDet : ∀ T ∈ hexPolarTriangles R,
      0 < ((hexPolarPoint R 0 T.2.1).1 - (hexPolarPoint R 0 T.1).1) *
            ((hexPolarPoint R 0 T.2.2).2 - (hexPolarPoint R 0 T.1).2) -
          ((hexPolarPoint R 0 T.2.1).2 - (hexPolarPoint R 0 T.1).2) *
            ((hexPolarPoint R 0 T.2.2).1 - (hexPolarPoint R 0 T.1).1))
    (hδ_pos : 0 < δ_win)
    (hL : L ∈ Set.Icc 1 5)
    (hw_nd : ((List.range 6).map w).Nodup)
    (hw_lt : ∀ m < 6, w m < hexPolarNumVerts R ∧ w m ≠ v₀)
    (hw_lo : ∀ m < L, (X (w m)).2 < (X v₀).2 - δ_win)
    (hw_hi : ∀ m, L ≤ m → m < 6 → (X v₀).2 + δ_win < (X (w m)).2)
    (hStarMem : ∀ m < 6,
      (v₀, w m, w ((m + 1) % 6)) ∈ hexPolarTriangles R ∨
      (w ((m + 1) % 6), v₀, w m) ∈ hexPolarTriangles R ∨
      (w m, w ((m + 1) % 6), v₀) ∈ hexPolarTriangles R)
    (hAllExtNd : (R_mid ++ [(w 5, w 0), (w L, w (L - 1))] ++ extCycs.flatMap id).Nodup)
    (hExtLen3 : ∀ cyc ∈ extCycs, 3 ≤ cyc.length)
    (hArcTrans :
      let e_in := (w 5, w 0)
      let e_out := (w L, w (L - 1))
      let t_star := (X v₀).2
      let arc_ext := [e_out] ++ R_mid ++ [e_in]
      ∀ r < R_mid.length + 1,
        let e := arc_ext.getD r (0, 0)
        let e' := arc_ext.getD (r + 1) (0, 0)
        ∃ T ∈ hexPolarTriangles R,
          v₀ ∉ [T.1, T.2.1, T.2.2] ∧
          e ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
          (e'.2, e'.1) ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
          (X e.1).2 > t_star ∧ t_star > (X e.2).2 ∧
          (X e'.1).2 > t_star ∧ t_star > (X e'.2).2)
    (hExtTrans :
      let t_star := (X v₀).2
      ∀ cyc ∈ extCycs, ∀ k : Fin cyc.length,
        let e := cyc[k.val]'k.isLt
        let e' := cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        ∃ T ∈ hexPolarTriangles R,
          v₀ ∉ [T.1, T.2.1, T.2.2] ∧
          e ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
          (e'.2, e'.1) ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] ∧
          (X e.1).2 > t_star ∧ t_star > (X e.2).2 ∧
          (X e'.1).2 > t_star ∧ t_star > (X e'.2).2) :
    IsEmbeddedPolygonalLink
      (c2AssembleLink X R_mid (w 5, w 0) (w L, w (L - 1)) extCycs (X v₀).2 [(X v₀).1]) :=
by
  let e_in : ℕ × ℕ := (w 5, w 0)
  let e_out : ℕ × ℕ := (w L, w (L - 1))
  let t_star : ℝ := (X v₀).2
  let V_star : R3 := (X v₀).1
  let K_mid : ℕ := R_mid.length
  let M₀ : List (ℕ × ℕ) := R_mid ++ [e_in]
  let P₀ : List R3 := M₀.map (plLevelPt X t_star) ++ [V_star, plLevelPt X t_star e_out]
  let P_base : List (List R3) := c2AssembleLink X R_mid e_in e_out extCycs t_star [V_star]
  change IsEmbeddedPolygonalLink P_base

  have getElem_congr_idx : ∀ {α : Type} (V : List α) (a b : ℕ)
      (ha : a < V.length) (hb : b < V.length), a = b → V[a]'ha = V[b]'hb := by
    intro α V a b _ _ hab
    subst hab
    rfl

  have hM₀_len : M₀.length = K_mid + 1 := by
    simp [M₀, K_mid]

  have hP₀_len : P₀.length = K_mid + 3 := by
    simp [P₀, hM₀_len]

  have hP_base_eq :
      P_base = P₀ :: extCycs.map (fun cyc => cyc.map (plLevelPt X t_star)) := by
    dsimp only [P_base, c2AssembleLink, P₀, M₀]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rfl

  have hP_base_len : P_base.length = extCycs.length + 1 := by
    rw [hP_base_eq]
    simp

  have hLinkNe : 1 ≤ P_base.length := by
    omega

  have hLinkLen3 : ∀ P ∈ P_base, 3 ≤ P.length := by
    intro P hP
    rw [hP_base_eq, List.mem_cons] at hP
    rcases hP with rfl | hmem
    · omega
    · rw [List.mem_map] at hmem
      rcases hmem with ⟨cyc, hcyc, rfl⟩
      rw [List.length_map]
      exact hExtLen3 cyc hcyc

  
  have hCurveDecomp : ∀ (P : List R3), 3 ≤ P.length →
      ∀ s₀ ∈ Set.Ico (0 : ℝ) (P.length : ℝ),
        ∃ (k : Fin P.length) (β : ℝ),
          β ∈ Set.Ico (0 : ℝ) 1 ∧
          s₀ = (k.val : ℝ) + β ∧
          plCurve P s₀ =
            (1 - β) • (P[k.val]'k.isLt) +
              β • (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    intro P hP3 s₀ hs₀
    have hn_ne : P.length ≠ 0 := by omega
    have hn_pos_nat : 0 < P.length := by omega
    have hn_pos : (0 : ℝ) < (P.length : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hfl_div : Int.floor (s₀ / (P.length : ℝ)) = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg hs₀.1 (le_of_lt hn_pos), (div_lt_one hn_pos).mpr hs₀.2⟩
    let s_in : ℝ := s₀ - (P.length : ℝ) * (Int.floor (s₀ / (P.length : ℝ)) : ℝ)
    have hs_in_eq : s_in = s₀ := by
      dsimp only [s_in]
      rw [hfl_div]
      simp
    have hfl_nonneg : 0 ≤ Int.floor s₀ := Int.floor_nonneg.mpr hs₀.1
    have hfl_lt : Int.floor s₀ < (P.length : ℤ) := Int.floor_lt.mpr hs₀.2
    let k_nat : ℕ := (Int.floor s₀).toNat
    have hk_int : (k_nat : ℤ) = Int.floor s₀ := Int.toNat_of_nonneg hfl_nonneg
    have hk_lt : k_nat < P.length := by omega
    have hk_real : (k_nat : ℝ) = (Int.floor s₀ : ℝ) := by exact_mod_cast hk_int
    let β : ℝ := s₀ - (k_nat : ℝ)
    have hβ_mem : β ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · dsimp only [β]; rw [hk_real]; linarith [Int.floor_le s₀]
      · dsimp only [β]; rw [hk_real]; linarith [Int.lt_floor_add_one s₀]
    refine ⟨⟨k_nat, hk_lt⟩, β, hβ_mem, by dsimp only [β]; ring, ?_⟩
    unfold plCurve
    rw [dif_neg hn_ne]
    dsimp only
    have hk_in : (Int.floor s_in).toNat = k_nat := by
      dsimp only [k_nat]
      rw [hs_in_eq]
    have hα_in : s_in - ((Int.floor s_in).toNat : ℝ) = β := by
      rw [hk_in, hs_in_eq]
    have hidx1 : (Int.floor s_in).toNat % P.length = k_nat := by
      rw [hk_in, Nat.mod_eq_of_lt hk_lt]
    have hidx2 : ((Int.floor s_in).toNat + 1) % P.length = (k_nat + 1) % P.length := by
      rw [hk_in]
    rw [hα_in]
    congr 1
    · congr 1
      exact getElem_congr_idx P _ _ _ _ hidx1
    · congr 1
      exact getElem_congr_idx P _ _ _ _ hidx2

  
  let edgeOf : (i : Fin P_base.length) → Fin (P_base[i.val]'i.isLt).length → ℕ × ℕ :=
    fun i k =>
      if i.val = 0 then
        if k.val ≤ K_mid then M₀.getD k.val (0, 0) else e_out
      else
        (extCycs.getD (i.val - 1) []).getD k.val (0, 0)

  have hNdReassoc : ((M₀ ++ [e_out]) ++ extCycs.flatMap id).Nodup := by
    have h_eq : M₀ ++ [e_out] = R_mid ++ [e_in, e_out] := by
      dsimp only [M₀]
      simp [List.append_assoc]
    rwa [h_eq]

  obtain ⟨hM₀Out_nd, hExtFlat_nd, hDisj_M₀_ext⟩ := List.nodup_append.mp hNdReassoc
  obtain ⟨hM₀_nd, he_out_nd, hDisj_M₀_out⟩ := List.nodup_append.mp hM₀Out_nd
  have he_out_not_mem : e_out ∉ M₀ := fun hm => hDisj_M₀_out e_out hm e_out (by simp) rfl
  have hExtEach_nd : ∀ cyc ∈ extCycs, cyc.Nodup := by
    intro cyc hcyc
    exact ((List.nodup_flatMap.mp hExtFlat_nd).1 cyc hcyc)
  have hExtPW_disj : List.Pairwise (Function.onFun List.Disjoint id) extCycs :=
    (List.nodup_flatMap.mp hExtFlat_nd).2

  have hComp0_eq : ∀ (i : Fin P_base.length), i.val = 0 → P_base[i.val]'i.isLt = P₀ := by
    intro i hi0
    have h0 : 0 < P_base.length := hLinkNe
    exact (getElem_congr_idx P_base i.val 0 i.isLt h0 hi0).trans (by simp [hP_base_eq])

  have hCompSucc_eq : ∀ (i : Fin P_base.length), i.val ≠ 0 →
      ∃ (c : ℕ) (hc : c < extCycs.length),
        i.val = c + 1 ∧
        P_base[i.val]'i.isLt = (extCycs[c]'hc).map (plLevelPt X t_star) := by
    intro i hi_ne
    let c : ℕ := i.val - 1
    have hc_lt : c < extCycs.length := by omega
    refine ⟨c, hc_lt, by omega, ?_⟩
    have hc1_lt : c + 1 < P_base.length := by omega
    have hstep : P_base[i.val]'i.isLt = P_base[c + 1]'hc1_lt :=
      getElem_congr_idx P_base i.val (c + 1) i.isLt hc1_lt (by omega)
    have h_getD : P_base[c + 1]'hc1_lt = P_base.getD (c + 1) [] :=
      (List.getD_eq_getElem P_base [] hc1_lt).symm
    have h_head : P_base.getD (c + 1) [] =
        (P₀ :: extCycs.map (fun cyc => cyc.map (plLevelPt X t_star))).getD (c + 1) [] :=
      congrArg (fun L => L.getD (c + 1) []) hP_base_eq
    rw [hstep, h_getD, h_head]
    simp only [List.getD_cons_succ]
    have hmap_lt : c < (extCycs.map (fun cyc => cyc.map (plLevelPt X t_star))).length := by
      simp [hc_lt]
    rw [List.getD_eq_getElem _ [] hmap_lt, List.getElem_map]

  have hEdgeMem0 : ∀ (i : Fin P_base.length) (k : Fin (P_base[i.val]'i.isLt).length),
      i.val = 0 → k.val ≠ K_mid + 1 → edgeOf i k ∈ M₀ ++ [e_out] := by
    intro i k hi0 hk_ne
    have hlen : (P_base[i.val]'i.isLt).length = K_mid + 3 := by
      rw [hComp0_eq i hi0, hP₀_len]
    have hk_lt : k.val < K_mid + 3 := by
      have := k.isLt; omega
    dsimp only [edgeOf]
    rw [if_pos hi0]
    by_cases hle : k.val ≤ K_mid
    · rw [if_pos hle]
      have hk_M₀ : k.val < M₀.length := by omega
      rw [List.getD_eq_getElem M₀ (0, 0) hk_M₀]
      exact List.mem_append_left _ (List.getElem_mem hk_M₀)
    · rw [if_neg hle]
      exact List.mem_append_right _ (by simp)

  have hEdgeMemSucc : ∀ (i : Fin P_base.length) (k : Fin (P_base[i.val]'i.isLt).length)
      (c : ℕ) (hc : c < extCycs.length),
      i.val = c + 1 →
      ∃ hk_c : k.val < (extCycs[c]'hc).length,
        edgeOf i k = (extCycs[c]'hc)[k.val]'hk_c ∧
        edgeOf i k ∈ extCycs.flatMap id := by
    intro i k c hc hi_eq
    have hi_ne : i.val ≠ 0 := by omega
    have hP_eq : P_base[i.val]'i.isLt = (extCycs[c]'hc).map (plLevelPt X t_star) := by
      obtain ⟨c', hc', hi_eq', hP'⟩ := hCompSucc_eq i hi_ne
      have hc_eq : c' = c := by omega
      subst hc_eq
      exact hP'
    have hk_c : k.val < (extCycs[c]'hc).length := by
      have hlen : (P_base[i.val]'i.isLt).length = (extCycs[c]'hc).length := by
        rw [hP_eq, List.length_map]
      have := k.isLt; omega
    have hval : edgeOf i k = (extCycs[c]'hc)[k.val]'hk_c := by
      dsimp only [edgeOf]
      rw [if_neg hi_ne]
      have hc_sub : i.val - 1 = c := by omega
      rw [hc_sub, List.getD_eq_getElem extCycs [] hc,
          List.getD_eq_getElem (extCycs[c]'hc) (0, 0) hk_c]
    refine ⟨hk_c, hval, ?_⟩
    rw [hval, List.mem_flatMap]
    exact ⟨extCycs[c]'hc, List.getElem_mem hc, List.getElem_mem hk_c⟩

  have hEdgeInj : ∀ (i₁ i₂ : Fin P_base.length)
      (k₁ : Fin (P_base[i₁.val]'i₁.isLt).length)
      (k₂ : Fin (P_base[i₂.val]'i₂.isLt).length),
      ¬(i₁.val = 0 ∧ k₁.val = K_mid + 1) →
      ¬(i₂.val = 0 ∧ k₂.val = K_mid + 1) →
      edgeOf i₁ k₁ = edgeOf i₂ k₂ →
      i₁ = i₂ ∧ k₁.val = k₂.val := by
    intro i₁ i₂ k₁ k₂ hnot₁ hnot₂ heq
    by_cases hi₁ : i₁.val = 0
    · by_cases hi₂ : i₂.val = 0
      · refine ⟨Fin.ext (hi₁.trans hi₂.symm), ?_⟩
        have hk₁_ne : k₁.val ≠ K_mid + 1 := fun h => hnot₁ ⟨hi₁, h⟩
        have hk₂_ne : k₂.val ≠ K_mid + 1 := fun h => hnot₂ ⟨hi₂, h⟩
        have hk₁_lt : k₁.val < K_mid + 3 := by
          have hlen := congrArg List.length (hComp0_eq i₁ hi₁)
          rw [hP₀_len] at hlen
          have := k₁.isLt; omega
        have hk₂_lt : k₂.val < K_mid + 3 := by
          have hlen := congrArg List.length (hComp0_eq i₂ hi₂)
          rw [hP₀_len] at hlen
          have := k₂.isLt; omega
        dsimp only [edgeOf] at heq
        rw [if_pos hi₁, if_pos hi₂] at heq
        by_cases hle₁ : k₁.val ≤ K_mid
        · rw [if_pos hle₁] at heq
          have hk₁_M : k₁.val < M₀.length := by omega
          rw [List.getD_eq_getElem M₀ (0, 0) hk₁_M] at heq
          by_cases hle₂ : k₂.val ≤ K_mid
          · rw [if_pos hle₂] at heq
            have hk₂_M : k₂.val < M₀.length := by omega
            rw [List.getD_eq_getElem M₀ (0, 0) hk₂_M] at heq
            exact (hM₀_nd.getElem_inj_iff).mp heq
          · rw [if_neg hle₂] at heq
            have hm : e_out ∈ M₀ := by rw [← heq]; exact List.getElem_mem hk₁_M
            exact False.elim (he_out_not_mem hm)
        · rw [if_neg hle₁] at heq
          by_cases hle₂ : k₂.val ≤ K_mid
          · rw [if_pos hle₂] at heq
            have hk₂_M : k₂.val < M₀.length := by omega
            rw [List.getD_eq_getElem M₀ (0, 0) hk₂_M] at heq
            have hm : e_out ∈ M₀ := by rw [heq]; exact List.getElem_mem hk₂_M
            exact False.elim (he_out_not_mem hm)
          · omega
      · obtain ⟨c₂, hc₂, hi₂_eq, _⟩ := hCompSucc_eq i₂ hi₂
        have hm₁ := hEdgeMem0 i₁ k₁ hi₁ (fun h => hnot₁ ⟨hi₁, h⟩)
        obtain ⟨_, _, hm₂⟩ := hEdgeMemSucc i₂ k₂ c₂ hc₂ hi₂_eq
        exact False.elim (hDisj_M₀_ext (edgeOf i₁ k₁) hm₁ (edgeOf i₂ k₂) hm₂ heq)
    · by_cases hi₂ : i₂.val = 0
      · obtain ⟨c₁, hc₁, hi₁_eq, _⟩ := hCompSucc_eq i₁ hi₁
        obtain ⟨_, _, hm₁⟩ := hEdgeMemSucc i₁ k₁ c₁ hc₁ hi₁_eq
        have hm₂ := hEdgeMem0 i₂ k₂ hi₂ (fun h => hnot₂ ⟨hi₂, h⟩)
        exact False.elim (hDisj_M₀_ext (edgeOf i₂ k₂) hm₂ (edgeOf i₁ k₁) hm₁ heq.symm)
      · obtain ⟨c₁, hc₁, hi₁_eq, _⟩ := hCompSucc_eq i₁ hi₁
        obtain ⟨c₂, hc₂, hi₂_eq, _⟩ := hCompSucc_eq i₂ hi₂
        obtain ⟨hk₁_c, hv₁, _⟩ := hEdgeMemSucc i₁ k₁ c₁ hc₁ hi₁_eq
        obtain ⟨hk₂_c, hv₂, _⟩ := hEdgeMemSucc i₂ k₂ c₂ hc₂ hi₂_eq
        rw [hv₁, hv₂] at heq
        have hc_eq : c₁ = c₂ := by
          by_contra hc_ne
          rcases lt_or_gt_of_ne hc_ne with hlt | hgt
          · have hdisj := List.pairwise_iff_getElem.mp hExtPW_disj c₁ c₂ hc₁ hc₂ hlt
            have hm₂' : (extCycs[c₁]'hc₁)[k₁.val]'hk₁_c ∈ extCycs[c₂]'hc₂ := by
              rw [heq]; exact List.getElem_mem hk₂_c
            exact hdisj (List.getElem_mem hk₁_c) hm₂'
          · have hdisj := List.pairwise_iff_getElem.mp hExtPW_disj c₂ c₁ hc₂ hc₁ hgt
            have hm₁' : (extCycs[c₂]'hc₂)[k₂.val]'hk₂_c ∈ extCycs[c₁]'hc₁ := by
              rw [← heq]; exact List.getElem_mem hk₁_c
            exact hdisj (List.getElem_mem hk₂_c) hm₁'
        subst hc_eq
        refine ⟨Fin.ext (hi₁_eq.trans hi₂_eq.symm), ?_⟩
        exact ((hExtEach_nd _ (List.getElem_mem hc₁)).getElem_inj_iff).mp heq

  
  have hP₀_getD_M₀ : ∀ m < K_mid + 1,
      P₀.getD m 0 = plLevelPt X t_star (M₀.getD m (0, 0)) := by
    intro m hm
    have hm_P₀ : m < P₀.length := by omega
    have hm_map : m < (M₀.map (plLevelPt X t_star)).length := by simp [hM₀_len, hm]
    have hm_M₀ : m < M₀.length := by omega
    rw [List.getD_eq_getElem P₀ 0 hm_P₀]
    dsimp only [P₀]
    rw [List.getElem_append_left hm_map, List.getElem_map, List.getD_eq_getElem M₀ (0, 0) hm_M₀]

  have hP₀_getD_V : P₀.getD (K_mid + 1) 0 = V_star := by
    have hm_P₀ : K_mid + 1 < P₀.length := by omega
    have hm_ge : (M₀.map (plLevelPt X t_star)).length ≤ K_mid + 1 := by simp [hM₀_len]
    rw [List.getD_eq_getElem P₀ 0 hm_P₀]
    dsimp only [P₀]
    rw [List.getElem_append_right hm_ge]
    have hsub : K_mid + 1 - (M₀.map (plLevelPt X t_star)).length = 0 := by simp [hM₀_len]
    exact getElem_congr_idx [V_star, plLevelPt X t_star e_out] _ 0 _ (by simp) hsub

  have hP₀_getD_out : P₀.getD (K_mid + 2) 0 = plLevelPt X t_star e_out := by
    have hm_P₀ : K_mid + 2 < P₀.length := by omega
    have hm_ge : (M₀.map (plLevelPt X t_star)).length ≤ K_mid + 2 := by simp [hM₀_len]
    rw [List.getD_eq_getElem P₀ 0 hm_P₀]
    dsimp only [P₀]
    rw [List.getElem_append_right hm_ge]
    have hsub : K_mid + 2 - (M₀.map (plLevelPt X t_star)).length = 1 := by simp [hM₀_len]
    exact getElem_congr_idx [V_star, plLevelPt X t_star e_out] _ 1 _ (by simp) hsub

  have hM₀_getD_last : M₀.getD K_mid (0, 0) = e_in := by
    have hm_M₀ : K_mid < M₀.length := by omega
    rw [List.getD_eq_getElem M₀ (0, 0) hm_M₀]
    dsimp only [M₀]
    have hge : R_mid.length ≤ K_mid := le_rfl
    rw [List.getElem_append_right hge]
    have hsub : K_mid - R_mid.length = 0 := Nat.sub_self _
    exact getElem_congr_idx [e_in] _ 0 _ (by simp) hsub

  have hArc_eq : ([e_out] ++ R_mid ++ [e_in] : List (ℕ × ℕ)) = e_out :: M₀ := by
    dsimp only [M₀]
    simp

  let f_edges : (ℕ × ℕ × ℕ) → List (ℕ × ℕ) := fun T =>
    [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]

  have hSegCat : ∀ (i : Fin P_base.length) (k : Fin (P_base[i.val]'i.isLt).length),
      let P := P_base[i.val]'i.isLt
      let p_a := P[k.val]'k.isLt
      let p_b := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      (i.val = 0 ∧ k.val = K_mid ∧ edgeOf i k = e_in ∧
        p_a = plLevelPt X t_star e_in ∧ p_b = V_star) ∨
      (i.val = 0 ∧ k.val = K_mid + 1 ∧
        p_a = V_star ∧ p_b = plLevelPt X t_star e_out) ∨
      (¬(i.val = 0 ∧ k.val = K_mid) ∧ ¬(i.val = 0 ∧ k.val = K_mid + 1) ∧
        ∃ (e' : ℕ × ℕ) (T : ℕ × ℕ × ℕ),
          let e := edgeOf i k
          p_a = plLevelPt X t_star e ∧
          p_b = plLevelPt X t_star e' ∧
          T ∈ hexPolarTriangles R ∧
          v₀ ∉ [T.1, T.2.1, T.2.2] ∧
          e ∈ f_edges T ∧
          (e'.2, e'.1) ∈ f_edges T ∧
          (X e.1).2 > t_star ∧ t_star > (X e.2).2 ∧
          (X e'.1).2 > t_star ∧ t_star > (X e'.2).2) := by
    intro i k
    dsimp only
    by_cases hi0 : i.val = 0
    · have hP_eq : P_base[i.val]'i.isLt = P₀ := hComp0_eq i hi0
      have hPlen : (P_base[i.val]'i.isLt).length = K_mid + 3 := by rw [hP_eq, hP₀_len]
      have hk_lt : k.val < K_mid + 3 := by have := k.isLt; omega
      have hpa_eq : (P_base[i.val]'i.isLt)[k.val]'k.isLt = P₀.getD k.val 0 :=
        (List.getD_eq_getElem (P_base[i.val]'i.isLt) 0 k.isLt).symm.trans
          (congrArg (fun L => L.getD k.val 0) hP_eq)
      have hpb_eq :
          (P_base[i.val]'i.isLt)[(k.val + 1) % (P_base[i.val]'i.isLt).length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            P₀.getD ((k.val + 1) % (K_mid + 3)) 0 := by
        have h1 := (List.getD_eq_getElem (P_base[i.val]'i.isLt) 0
          (Nat.mod_lt (k.val + 1) (Nat.zero_lt_of_lt k.isLt))).symm
        have h2 := congrArg (fun L => L.getD ((k.val + 1) % L.length) 0) hP_eq
        exact h1.trans (h2.trans (by rw [hP₀_len]))
      by_cases hk_lt_mid : k.val < K_mid
      · right; right
        refine ⟨by omega, by omega, ?_⟩
        have hedge_eq : edgeOf i k = M₀.getD k.val (0, 0) := by
          dsimp only [edgeOf]
          rw [if_pos hi0, if_pos (le_of_lt hk_lt_mid)]
        have hmod : (k.val + 1) % (K_mid + 3) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        obtain ⟨T, hT, hv₀T, heT, he'T, h1, h2, h3, h4⟩ :=
          hArcTrans (k.val + 1) (by dsimp only [K_mid] at hk_lt_mid; omega)
        have harc1 : ([(w L, w (L - 1))] ++ R_mid ++ [(w 5, w 0)]).getD (k.val + 1) (0, 0) =
            edgeOf i k := by
          change ([e_out] ++ R_mid ++ [e_in]).getD (k.val + 1) (0, 0) = edgeOf i k
          rw [hArc_eq, List.getD_cons_succ, hedge_eq]
        have harc2 : ([(w L, w (L - 1))] ++ R_mid ++ [(w 5, w 0)]).getD (k.val + 1 + 1) (0, 0) =
            M₀.getD (k.val + 1) (0, 0) := by
          change ([e_out] ++ R_mid ++ [e_in]).getD (k.val + 1 + 1) (0, 0) = M₀.getD (k.val + 1) (0, 0)
          rw [hArc_eq, List.getD_cons_succ]
        rw [harc1] at heT h1 h2
        rw [harc2] at he'T h3 h4
        refine ⟨M₀.getD (k.val + 1) (0, 0), T, ?_, ?_, hT, hv₀T, heT, he'T, h1, h2, h3, h4⟩
        · rw [hpa_eq, hP₀_getD_M₀ k.val (by omega), hedge_eq]
        · rw [hpb_eq, hmod, hP₀_getD_M₀ (k.val + 1) (by omega)]
      · by_cases hk_eq_mid : k.val = K_mid
        · left
          have hedge_eq : edgeOf i k = e_in := by
            dsimp only [edgeOf]
            rw [if_pos hi0, if_pos (le_of_eq hk_eq_mid), hk_eq_mid, hM₀_getD_last]
          have hmod : (k.val + 1) % (K_mid + 3) = K_mid + 1 := by
            rw [hk_eq_mid]
            exact Nat.mod_eq_of_lt (by omega)
          refine ⟨hi0, hk_eq_mid, hedge_eq, ?_, ?_⟩
          · rw [hpa_eq, hk_eq_mid, hP₀_getD_M₀ K_mid (by omega), hM₀_getD_last]
          · rw [hpb_eq, hmod, hP₀_getD_V]
        · by_cases hk_eq_mid1 : k.val = K_mid + 1
          · right; left
            have hmod : (k.val + 1) % (K_mid + 3) = K_mid + 2 := by
              rw [hk_eq_mid1]
              exact Nat.mod_eq_of_lt (by omega)
            refine ⟨hi0, hk_eq_mid1, ?_, ?_⟩
            · rw [hpa_eq, hk_eq_mid1, hP₀_getD_V]
            · rw [hpb_eq, hmod, hP₀_getD_out]
          · right; right
            have hk_eq_mid2 : k.val = K_mid + 2 := by omega
            refine ⟨by omega, by omega, ?_⟩
            have hedge_eq : edgeOf i k = e_out := by
              dsimp only [edgeOf]
              rw [if_pos hi0, if_neg (by omega)]
            have hmod : (k.val + 1) % (K_mid + 3) = 0 := by
              have hsum : k.val + 1 = K_mid + 3 := by omega
              rw [hsum, Nat.mod_self]
            obtain ⟨T, hT, hv₀T, heT, he'T, h1, h2, h3, h4⟩ := hArcTrans 0 (by omega)
            have harc1 : ([(w L, w (L - 1))] ++ R_mid ++ [(w 5, w 0)]).getD 0 (0, 0) =
                edgeOf i k := by
              change ([e_out] ++ R_mid ++ [e_in]).getD 0 (0, 0) = edgeOf i k
              rw [hArc_eq, List.getD_cons_zero, hedge_eq]
            have harc2 : ([(w L, w (L - 1))] ++ R_mid ++ [(w 5, w 0)]).getD 1 (0, 0) =
                M₀.getD 0 (0, 0) := by
              change ([e_out] ++ R_mid ++ [e_in]).getD 1 (0, 0) = M₀.getD 0 (0, 0)
              rw [hArc_eq, List.getD_cons_succ]
            rw [harc1] at heT h1 h2
            rw [harc2] at he'T h3 h4
            refine ⟨M₀.getD 0 (0, 0), T, ?_, ?_, hT, hv₀T, heT, he'T, h1, h2, h3, h4⟩
            · rw [hpa_eq, hk_eq_mid2, hP₀_getD_out, hedge_eq]
            · rw [hpb_eq, hmod, hP₀_getD_M₀ 0 (by omega)]
    · right; right
      refine ⟨fun h => hi0 h.1, fun h => hi0 h.1, ?_⟩
      obtain ⟨c, hc, hi_eq, hP_eq⟩ := hCompSucc_eq i hi0
      obtain ⟨hk_c, hedge_eq, _⟩ := hEdgeMemSucc i k c hc hi_eq
      let cyc := extCycs[c]'hc
      have hcyc_mem : cyc ∈ extCycs := List.getElem_mem hc
      have hmod_lt : (k.val + 1) % cyc.length < cyc.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hk_c)
      let e'_cyc := cyc[(k.val + 1) % cyc.length]'hmod_lt
      obtain ⟨T, hT, hv₀T, heT, he'T, h1, h2, h3, h4⟩ :=
        hExtTrans cyc hcyc_mem ⟨k.val, hk_c⟩
      dsimp only at heT he'T h1 h2 h3 h4
      rw [← hedge_eq] at heT h1 h2
      refine ⟨e'_cyc, T, ?_, ?_, hT, hv₀T, heT, he'T, h1, h2, h3, h4⟩
      · have h1_get := (List.getD_eq_getElem (P_base[i.val]'i.isLt) 0 k.isLt).symm
        have h2_get := congrArg (fun L => L.getD k.val 0) hP_eq
        have hk_map : k.val < (cyc.map (plLevelPt X t_star)).length := by
          rw [List.length_map]; exact hk_c
        rw [h1_get, h2_get, List.getD_eq_getElem _ 0 hk_map, List.getElem_map, hedge_eq]
      · have h1_get := (List.getD_eq_getElem (P_base[i.val]'i.isLt) 0
          (Nat.mod_lt (k.val + 1) (Nat.zero_lt_of_lt k.isLt))).symm
        have h2_get := congrArg (fun L => L.getD ((k.val + 1) % L.length) 0) hP_eq
        have hm_map : (k.val + 1) % cyc.length < (cyc.map (plLevelPt X t_star)).length := by
          rw [List.length_map]; exact hmod_lt
        rw [h1_get, h2_get]
        simp only [List.length_map]
        rw [List.getD_eq_getElem _ 0 hm_map, List.getElem_map]

  
  have hDirShared : ∀ T₁ ∈ hexPolarTriangles R, ∀ T₂ ∈ hexPolarTriangles R,
      ∀ d : ℕ × ℕ, d ∈ f_edges T₁ → d ∈ f_edges T₂ → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ d hd₁ hd₂
    have hDirNd' : ((hexPolarTriangles R).flatMap f_edges).Nodup := hDirNd
    have hPW : List.Pairwise (Function.onFun List.Disjoint f_edges) (hexPolarTriangles R) :=
      (List.nodup_flatMap.mp hDirNd').2
    obtain ⟨a₁, ha₁, rfl⟩ := List.mem_iff_getElem.mp hT₁
    obtain ⟨a₂, ha₂, rfl⟩ := List.mem_iff_getElem.mp hT₂
    by_cases ha : a₁ = a₂
    · subst ha; rfl
    · rcases lt_or_gt_of_ne ha with hlt | hgt
      · exact False.elim ((List.pairwise_iff_getElem.mp hPW a₁ a₂ ha₁ ha₂ hlt) hd₁ hd₂)
      · exact False.elim ((List.pairwise_iff_getElem.mp hPW a₂ a₁ ha₂ ha₁ hgt) hd₂ hd₁)

  have hTriEq : ∀ T₁ ∈ hexPolarTriangles R, ∀ T₂ ∈ hexPolarTriangles R,
      (∀ u : ℕ, u ∈ [T₁.1, T₁.2.1, T₁.2.2] ↔ u ∈ [T₂.1, T₂.2.1, T₂.2.2]) →
      T₁ = T₂ := by
    rintro ⟨a, b, c⟩ hT₁ ⟨x, y, z⟩ hT₂ hSet
    have hNd₁ := (hTriV (a, b, c) hT₁).2.2.2
    have hNd₂ := (hTriV (x, y, z) hT₂).2.2.2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hNd₁ hNd₂
    rcases hNd₁ with ⟨⟨hab, hac⟩, hbc⟩
    rcases hNd₂ with ⟨⟨hxy, hxz⟩, hyz⟩
    have hx : x = a ∨ x = b ∨ x = c := by simpa using (hSet x).mpr (by simp)
    have hy : y = a ∨ y = b ∨ y = c := by simpa using (hSet y).mpr (by simp)
    have hz : z = a ∨ z = b ∨ z = c := by simpa using (hSet z).mpr (by simp)
    have hDet₁ := hTriDet (a, b, c) hT₁
    have hDet₂ := hTriDet (x, y, z) hT₂
    dsimp only at hDet₁ hDet₂
    rcases hx with hx | hx | hx <;>
      rcases hy with hy | hy | hy <;>
      rcases hz with hz | hz | hz <;>
      (rw [hx, hy] at hxy; rw [hx, hz] at hxz; rw [hy, hz] at hyz;
       rw [hx, hy, hz] at hDet₂ hT₂;
       try exact False.elim (hxy rfl);
       try exact False.elim (hxz rfl);
       try exact False.elim (hyz rfl))
    · rw [hx, hy, hz]
    · have hneg :
          ((hexPolarPoint R 0 c).1 - (hexPolarPoint R 0 a).1) *
              ((hexPolarPoint R 0 b).2 - (hexPolarPoint R 0 a).2) -
            ((hexPolarPoint R 0 c).2 - (hexPolarPoint R 0 a).2) *
              ((hexPolarPoint R 0 b).1 - (hexPolarPoint R 0 a).1) =
          -(((hexPolarPoint R 0 b).1 - (hexPolarPoint R 0 a).1) *
              ((hexPolarPoint R 0 c).2 - (hexPolarPoint R 0 a).2) -
            ((hexPolarPoint R 0 b).2 - (hexPolarPoint R 0 a).2) *
              ((hexPolarPoint R 0 c).1 - (hexPolarPoint R 0 a).1)) := by ring
      linarith
    · have hneg :
          ((hexPolarPoint R 0 a).1 - (hexPolarPoint R 0 b).1) *
              ((hexPolarPoint R 0 c).2 - (hexPolarPoint R 0 b).2) -
            ((hexPolarPoint R 0 a).2 - (hexPolarPoint R 0 b).2) *
              ((hexPolarPoint R 0 c).1 - (hexPolarPoint R 0 b).1) =
          -(((hexPolarPoint R 0 b).1 - (hexPolarPoint R 0 a).1) *
              ((hexPolarPoint R 0 c).2 - (hexPolarPoint R 0 a).2) -
            ((hexPolarPoint R 0 b).2 - (hexPolarPoint R 0 a).2) *
              ((hexPolarPoint R 0 c).1 - (hexPolarPoint R 0 a).1)) := by ring
      linarith
    · have heq := hDirShared (a, b, c) hT₁ (b, c, a) hT₂ (a, b)
        (by simp [f_edges]) (by simp [f_edges])
      exact False.elim (hab (congrArg Prod.fst heq))
    · have heq := hDirShared (a, b, c) hT₁ (c, a, b) hT₂ (a, b)
        (by simp [f_edges]) (by simp [f_edges])
      exact False.elim (hac (congrArg Prod.fst heq))
    · have hneg :
          ((hexPolarPoint R 0 b).1 - (hexPolarPoint R 0 c).1) *
              ((hexPolarPoint R 0 a).2 - (hexPolarPoint R 0 c).2) -
            ((hexPolarPoint R 0 b).2 - (hexPolarPoint R 0 c).2) *
              ((hexPolarPoint R 0 a).1 - (hexPolarPoint R 0 c).1) =
          -(((hexPolarPoint R 0 b).1 - (hexPolarPoint R 0 a).1) *
              ((hexPolarPoint R 0 c).2 - (hexPolarPoint R 0 a).2) -
            ((hexPolarPoint R 0 b).2 - (hexPolarPoint R 0 a).2) *
              ((hexPolarPoint R 0 c).1 - (hexPolarPoint R 0 a).1)) := by ring
      linarith

  
  let e_T : (ℕ × ℕ × ℕ) → ℕ → ℝ × ℝ × ℝ := fun T u =>
    (if u = T.1 then 1 else 0, if u = T.2.1 then 1 else 0, if u = T.2.2 then 1 else 0)

  let baryComb : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun lam w₁ w₂ =>
    ((1 - lam) * w₁.1 + lam * w₂.1,
     (1 - lam) * w₁.2.1 + lam * w₂.2.1,
     (1 - lam) * w₁.2.2 + lam * w₂.2.2)

  have he_T_bary : ∀ (T : ℕ × ℕ × ℕ) (u : ℕ),
      List.Nodup [T.1, T.2.1, T.2.2] → u ∈ [T.1, T.2.1, T.2.2] →
      IsBarycentric3 (e_T T u) := by
    intro T u hNd hu
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hNd hu
    rcases hNd with ⟨⟨h12, h13⟩, h23⟩
    rcases hu with rfl | rfl | rfl
    · unfold IsBarycentric3; dsimp only [e_T]; simp [h12, h13, zero_le_one]
    · unfold IsBarycentric3; dsimp only [e_T]; simp [Ne.symm h12, h23, zero_le_one]
    · unfold IsBarycentric3; dsimp only [e_T]; simp [Ne.symm h13, Ne.symm h23, zero_le_one]

  have he_T_eval : ∀ (T : ℕ × ℕ × ℕ) (u : ℕ),
      List.Nodup [T.1, T.2.1, T.2.2] → u ∈ [T.1, T.2.1, T.2.2] →
      plEvalTri X T (e_T T u) = X u := by
    intro T u hNd hu
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hNd hu
    rcases hNd with ⟨⟨h12, h13⟩, h23⟩
    rcases hu with rfl | rfl | rfl
    · unfold plEvalTri; dsimp only [e_T]; simp [h12, h13]
    · unfold plEvalTri; dsimp only [e_T]; simp [Ne.symm h12, h23]
    · unfold plEvalTri; dsimp only [e_T]; simp [Ne.symm h13, Ne.symm h23]

  have he_T_wt : ∀ (T : ℕ × ℕ × ℕ) (u v : ℕ),
      List.Nodup [T.1, T.2.1, T.2.2] → u ∈ [T.1, T.2.1, T.2.2] →
      plTriWeight T (e_T T u) v = if v = u then 1 else 0 := by
    intro T u v hNd hu
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hNd hu
    rcases hNd with ⟨⟨h12, h13⟩, h23⟩
    rcases hu with rfl | rfl | rfl
    · unfold plTriWeight; dsimp only [e_T]; simp [h12, h13]
    · unfold plTriWeight; dsimp only [e_T]; simp [Ne.symm h12, h23]
    · unfold plTriWeight; dsimp only [e_T]; simp [Ne.symm h13, Ne.symm h23]

  have hbary_bary : ∀ (lam : ℝ) (w₁ w₂ : ℝ × ℝ × ℝ),
      0 ≤ lam → lam ≤ 1 → IsBarycentric3 w₁ → IsBarycentric3 w₂ →
      IsBarycentric3 (baryComb lam w₁ w₂) := by
    intro lam w₁ w₂ h0 h1 hw₁ hw₂
    rcases hw₁ with ⟨h1a, h1b, h1c, h1s⟩
    rcases hw₂ with ⟨h2a, h2b, h2c, h2s⟩
    refine ⟨by dsimp [baryComb]; nlinarith,
            by dsimp [baryComb]; nlinarith,
            by dsimp [baryComb]; nlinarith,
            by dsimp [baryComb]; nlinarith⟩

  have hbary_eval : ∀ (T : ℕ × ℕ × ℕ) (lam : ℝ) (w₁ w₂ : ℝ × ℝ × ℝ),
      plEvalTri X T (baryComb lam w₁ w₂) =
        (1 - lam) • plEvalTri X T w₁ + lam • plEvalTri X T w₂ := by
    intro T lam w₁ w₂
    unfold plEvalTri
    dsimp only [baryComb]
    simp only [add_smul, mul_smul, smul_add]
    abel

  have hbary_wt : ∀ (T : ℕ × ℕ × ℕ) (lam : ℝ) (w₁ w₂ : ℝ × ℝ × ℝ) (v : ℕ),
      plTriWeight T (baryComb lam w₁ w₂) v =
        (1 - lam) * plTriWeight T w₁ v + lam * plTriWeight T w₂ v := by
    intro T lam w₁ w₂ v
    unfold plTriWeight
    dsimp only [baryComb]
    split_ifs <;> ring

  have hwt_zero_of_not_mem : ∀ (T : ℕ × ℕ × ℕ) (wb : ℝ × ℝ × ℝ) (v : ℕ),
      v ∉ [T.1, T.2.1, T.2.2] → plTriWeight T wb v = 0 := by
    intro T wb v hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    unfold plTriWeight
    simp [hnot.1, hnot.2.1, hnot.2.2]

  have hwt_pos_mem : ∀ (T : ℕ × ℕ × ℕ) (wb : ℝ × ℝ × ℝ) (v : ℕ),
      0 < plTriWeight T wb v → v ∈ [T.1, T.2.1, T.2.2] := by
    intro T wb v hpos
    by_contra hnot
    rw [hwt_zero_of_not_mem T wb v hnot] at hpos
    exact lt_irrefl 0 hpos

  have hSliceComb : ∀ (lam : ℝ) (p₁ p₂ : R3),
      (1 - lam) • (p₁, t_star) + lam • (p₂, t_star) =
        ((1 - lam) • p₁ + lam • p₂, t_star) := by
    intro lam p₁ p₂
    apply Prod.ext
    · rfl
    · change (1 - lam) * t_star + lam * t_star = t_star
      ring

  let alphaEdge : (ℕ × ℕ) → ℝ := fun e =>
    (t_star - (X e.2).2) / ((X e.1).2 - (X e.2).2)
  let w_edge : (ℕ × ℕ × ℕ) → (ℕ × ℕ) → (ℝ × ℝ × ℝ) := fun T e =>
    baryComb (alphaEdge e) (e_T T e.2) (e_T T e.1)

  have hw_edge_props : ∀ (T : ℕ × ℕ × ℕ) (e : ℕ × ℕ),
      T ∈ hexPolarTriangles R →
      e.1 ∈ [T.1, T.2.1, T.2.2] →
      e.2 ∈ [T.1, T.2.1, T.2.2] →
      (X e.1).2 > t_star → t_star > (X e.2).2 →
      IsBarycentric3 (w_edge T e) ∧
      plEvalTri X T (w_edge T e) = (plLevelPt X t_star e, t_star) ∧
      (∀ v : ℕ, 0 ≤ plTriWeight T (w_edge T e) v) ∧
      (∀ v : ℕ, 0 < plTriWeight T (w_edge T e) v ↔ v = e.1 ∨ v = e.2) ∧
      (∀ v : ℕ, v ≠ e.1 → v ≠ e.2 → plTriWeight T (w_edge T e) v = 0) := by
    intro T e hT he1 he2 hhi hlo
    have hNd := (hTriV T hT).2.2.2
    have hden : 0 < (X e.1).2 - (X e.2).2 := by linarith
    have hα_pos : 0 < alphaEdge e := div_pos (by linarith) hden
    have hα_lt1 : alphaEdge e < 1 := (div_lt_one hden).mpr (by linarith)
    have hwt_eq : ∀ v : ℕ, plTriWeight T (w_edge T e) v =
        (1 - alphaEdge e) * (if v = e.2 then 1 else 0) +
          alphaEdge e * (if v = e.1 then 1 else 0) := by
      intro v
      dsimp only [w_edge]
      rw [hbary_wt, he_T_wt T e.2 v hNd he2, he_T_wt T e.1 v hNd he1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hbary_bary (alphaEdge e) _ _ (le_of_lt hα_pos) (le_of_lt hα_lt1)
        (he_T_bary T e.2 hNd he2) (he_T_bary T e.1 hNd he1)
    · dsimp only [w_edge]
      rw [hbary_eval, he_T_eval T e.2 hNd he2, he_T_eval T e.1 hNd he1]
      apply Prod.ext
      · change (1 - alphaEdge e) • (X e.2).1 + alphaEdge e • (X e.1).1 =
            alphaEdge e • (X e.1).1 + (1 - alphaEdge e) • (X e.2).1
        exact add_comm _ _
      · change (1 - alphaEdge e) * (X e.2).2 + alphaEdge e * (X e.1).2 = t_star
        have hmul : alphaEdge e * ((X e.1).2 - (X e.2).2) = t_star - (X e.2).2 :=
          div_mul_cancel₀ _ (ne_of_gt hden)
        linarith
    · intro v
      rw [hwt_eq v]
      split_ifs <;> linarith
    · intro v
      rw [hwt_eq v]
      constructor
      · intro hpos
        by_contra hnot
        rcases not_or.mp hnot with ⟨hne1, hne2⟩
        simp [hne1, hne2] at hpos
      · rintro (rfl | rfl) <;> simp only [↓reduceIte, mul_one] <;> split_ifs <;> linarith
    · intro v hne1 hne2
      rw [hwt_eq v]
      simp [hne1, hne2]

  
  have hf_mem_verts : ∀ (T : ℕ × ℕ × ℕ) (d : ℕ × ℕ),
      d ∈ f_edges T → d.1 ∈ [T.1, T.2.1, T.2.2] ∧ d.2 ∈ [T.1, T.2.1, T.2.2] := by
    intro T d hd
    simp only [f_edges, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp

  have hOffDiag : ∀ (T : ℕ × ℕ × ℕ) (e e' : ℕ × ℕ),
      List.Nodup [T.1, T.2.1, T.2.2] →
      e ∈ f_edges T → (e'.2, e'.1) ∈ f_edges T →
      (X e.1).2 > t_star → t_star > (X e'.2).2 →
      (∀ u ∈ [T.1, T.2.1, T.2.2], (u = e.1 ∨ u = e.2) ∨ (u = e'.1 ∨ u = e'.2)) ∧
      (∃ z ∈ [T.1, T.2.1, T.2.2], z ≠ e.1 ∧ z ≠ e.2 ∧ (z = e'.1 ∨ z = e'.2)) := by
    rintro ⟨a, b, c⟩ ⟨e1, e2⟩ ⟨e1', e2'⟩ hNd he hq hhi hlo
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hNd
    rcases hNd with ⟨⟨hab, hac⟩, hbc⟩
    dsimp only at hhi hlo ⊢
    simp only [f_edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he hq
    rcases he with ⟨he1, he2⟩ | ⟨he1, he2⟩ | ⟨he1, he2⟩ <;>
      rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ <;>
      (rw [he1] at hhi; rw [hq1] at hlo; rw [he1, he2, hq1, hq2])
    · linarith
    · refine ⟨by intro u hu; simp at hu ⊢; tauto, c, by simp, Ne.symm hac, Ne.symm hbc, Or.inl rfl⟩
    · refine ⟨by intro u hu; simp at hu ⊢; tauto, c, by simp, Ne.symm hac, Ne.symm hbc, Or.inr rfl⟩
    · refine ⟨by intro u hu; simp at hu ⊢; tauto, a, by simp, hab, hac, Or.inr rfl⟩
    · linarith
    · refine ⟨by intro u hu; simp at hu ⊢; tauto, a, by simp, hab, hac, Or.inl rfl⟩
    · refine ⟨by intro u hu; simp at hu ⊢; tauto, b, by simp, hbc, Ne.symm hab, Or.inl rfl⟩
    · refine ⟨by intro u hu; simp at hu ⊢; tauto, b, by simp, hbc, Ne.symm hab, Or.inr rfl⟩
    · linarith

  have hUniqueInEdge : ∀ (T : ℕ × ℕ × ℕ) (d₁ d₂ : ℕ × ℕ),
      d₁ ∈ f_edges T → d₂ ∈ f_edges T →
      (X d₁.1).2 > t_star → t_star > (X d₁.2).2 →
      (X d₂.1).2 > t_star → t_star > (X d₂.2).2 →
      d₁ = d₂ := by
    rintro ⟨a, b, c⟩ ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hd₁ hd₂ h1a h1b h2a h2b
    dsimp only at h1a h1b h2a h2b
    simp only [f_edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hd₁ hd₂
    rcases hd₁ with ⟨hx₁, hy₁⟩ | ⟨hx₁, hy₁⟩ | ⟨hx₁, hy₁⟩ <;>
      rcases hd₂ with ⟨hx₂, hy₂⟩ | ⟨hx₂, hy₂⟩ | ⟨hx₂, hy₂⟩ <;>
      (rw [hx₁] at h1a; rw [hy₁] at h1b; rw [hx₂] at h2a; rw [hy₂] at h2b;
       rw [hx₁, hy₁, hx₂, hy₂]; try linarith)

  have hUniqueOutEdge : ∀ (T : ℕ × ℕ × ℕ) (e'₁ e'₂ : ℕ × ℕ),
      (e'₁.2, e'₁.1) ∈ f_edges T → (e'₂.2, e'₂.1) ∈ f_edges T →
      (X e'₁.1).2 > t_star → t_star > (X e'₁.2).2 →
      (X e'₂.1).2 > t_star → t_star > (X e'₂.2).2 →
      e'₁ = e'₂ := by
    rintro ⟨a, b, c⟩ ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hq₁ hq₂ h1a h1b h2a h2b
    dsimp only at h1a h1b h2a h2b
    simp only [f_edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hq₁ hq₂
    rcases hq₁ with ⟨hy₁, hx₁⟩ | ⟨hy₁, hx₁⟩ | ⟨hy₁, hx₁⟩ <;>
      rcases hq₂ with ⟨hy₂, hx₂⟩ | ⟨hy₂, hx₂⟩ | ⟨hy₂, hx₂⟩ <;>
      (rw [hx₁] at h1a; rw [hy₁] at h1b; rw [hx₂] at h2a; rw [hy₂] at h2b;
       rw [hx₁, hy₁, hx₂, hy₂]; try linarith)

  let w_seg : (ℕ × ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → ℝ → (ℝ × ℝ × ℝ) :=
    fun T e e' β => baryComb β (w_edge T e) (w_edge T e')

  have hw_seg_props : ∀ (T : ℕ × ℕ × ℕ) (e e' : ℕ × ℕ) (β : ℝ),
      T ∈ hexPolarTriangles R →
      e ∈ f_edges T → (e'.2, e'.1) ∈ f_edges T →
      (X e.1).2 > t_star → t_star > (X e.2).2 →
      (X e'.1).2 > t_star → t_star > (X e'.2).2 →
      β ∈ Set.Ico (0 : ℝ) 1 →
      IsBarycentric3 (w_seg T e e' β) ∧
      plEvalTri X T (w_seg T e e' β) =
        ((1 - β) • plLevelPt X t_star e + β • plLevelPt X t_star e', t_star) ∧
      (v₀ ∉ [T.1, T.2.1, T.2.2] → plTriWeight T (w_seg T e e' β) v₀ = 0) ∧
      (β = 0 → ∀ v : ℕ, 0 < plTriWeight T (w_seg T e e' β) v ↔ v = e.1 ∨ v = e.2) ∧
      (0 < β → ∀ v : ℕ, 0 < plTriWeight T (w_seg T e e' β) v ↔ v ∈ [T.1, T.2.1, T.2.2]) := by
    intro T e e' β hT he hq hhi_e hlo_e hhi_e' hlo_e' hβ
    obtain ⟨he1, he2⟩ := hf_mem_verts T e he
    obtain ⟨he'2, he'1⟩ := hf_mem_verts T (e'.2, e'.1) hq
    obtain ⟨hb_e, hev_e, hnn_e, hpos_e, _⟩ := hw_edge_props T e hT he1 he2 hhi_e hlo_e
    obtain ⟨hb_e', hev_e', hnn_e', hpos_e', _⟩ := hw_edge_props T e' hT he'1 he'2 hhi_e' hlo_e'
    have hNd := (hTriV T hT).2.2.2
    obtain ⟨hCov, _⟩ := hOffDiag T e e' hNd he hq hhi_e hlo_e'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hbary_bary β _ _ hβ.1 (le_of_lt hβ.2) hb_e hb_e'
    · dsimp only [w_seg]
      rw [hbary_eval, hev_e, hev_e', hSliceComb]
    · intro hv₀_not
      exact hwt_zero_of_not_mem T _ v₀ hv₀_not
    · rintro rfl v
      dsimp only [w_seg]
      rw [hbary_wt]
      simp [hpos_e v]
    · intro hβ_pos v
      have h1m : 0 < 1 - β := by linarith [hβ.2]
      constructor
      · exact hwt_pos_mem T (w_seg T e e' β) v
      · intro hv_mem
        dsimp only [w_seg]
        rw [hbary_wt]
        have h_nn1 : 0 ≤ plTriWeight T (w_edge T e) v := hnn_e v
        have h_nn2 : 0 ≤ plTriWeight T (w_edge T e') v := hnn_e' v
        rcases hCov v hv_mem with hv_e | hv_e'
        · have hp : 0 < plTriWeight T (w_edge T e) v := (hpos_e v).mpr hv_e
          nlinarith
        · have hp : 0 < plTriWeight T (w_edge T e') v := (hpos_e' v).mpr hv_e'
          nlinarith

  have hEdgeVsNs : ∀ (T_a : ℕ × ℕ × ℕ) (e_a : ℕ × ℕ)
      (T₂ : ℕ × ℕ × ℕ) (e₂ e'₂ : ℕ × ℕ) (β₂ : ℝ),
      T_a ∈ hexPolarTriangles R →
      e_a.1 ∈ [T_a.1, T_a.2.1, T_a.2.2] →
      e_a.2 ∈ [T_a.1, T_a.2.1, T_a.2.2] →
      (X e_a.1).2 > t_star → t_star > (X e_a.2).2 →
      T₂ ∈ hexPolarTriangles R →
      e₂ ∈ f_edges T₂ → (e'₂.2, e'₂.1) ∈ f_edges T₂ →
      (X e₂.1).2 > t_star → t_star > (X e₂.2).2 →
      (X e'₂.1).2 > t_star → t_star > (X e'₂.2).2 →
      β₂ ∈ Set.Ico (0 : ℝ) 1 →
      plLevelPt X t_star e_a =
        (1 - β₂) • plLevelPt X t_star e₂ + β₂ • plLevelPt X t_star e'₂ →
      e_a = e₂ ∧ β₂ = 0 := by
    intro T_a e_a T₂ e₂ e'₂ β₂ hTa hea1 hea2 hhia hloa hT₂ he₂ hq₂ hhi₂ hlo₂ hhi'₂ hlo'₂ hβ₂ heq
    obtain ⟨hb_a, hev_a, _, hpos_a, _⟩ := hw_edge_props T_a e_a hTa hea1 hea2 hhia hloa
    obtain ⟨hb_2, hev_2, _, hβ0_2, hβp_2⟩ :=
      hw_seg_props T₂ e₂ e'₂ β₂ hT₂ he₂ hq₂ hhi₂ hlo₂ hhi'₂ hlo'₂ hβ₂
    have hev_eq : plEvalTri X T_a (w_edge T_a e_a) = plEvalTri X T₂ (w_seg T₂ e₂ e'₂ β₂) := by
      rw [hev_a, hev_2, heq]
    have hW := hInj4 T_a hTa _ hb_a T₂ hT₂ _ hb_2 hev_eq
    have hβ₂_zero : β₂ = 0 := by
      rcases eq_or_lt_of_le hβ₂.1 with h0 | hpos
      · exact h0.symm
      · exfalso
        have hNd₂ := (hTriV T₂ hT₂).2.2.2
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true] at hNd₂
        rcases hNd₂ with ⟨⟨h12, h13⟩, h23⟩
        have hm1 : T₂.1 = e_a.1 ∨ T₂.1 = e_a.2 :=
          (hpos_a T₂.1).mp (by rw [hW T₂.1]; exact (hβp_2 hpos T₂.1).mpr (by simp))
        have hm2 : T₂.2.1 = e_a.1 ∨ T₂.2.1 = e_a.2 :=
          (hpos_a T₂.2.1).mp (by rw [hW T₂.2.1]; exact (hβp_2 hpos T₂.2.1).mpr (by simp))
        have hm3 : T₂.2.2 = e_a.1 ∨ T₂.2.2 = e_a.2 :=
          (hpos_a T₂.2.2).mp (by rw [hW T₂.2.2]; exact (hβp_2 hpos T₂.2.2).mpr (by simp))
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> rcases hm3 with h3 | h3 <;> omega
    have hSupp : ∀ v : ℕ, (v = e_a.1 ∨ v = e_a.2) ↔ (v = e₂.1 ∨ v = e₂.2) := by
      intro v
      rw [← hpos_a v, hW v, hβ0_2 hβ₂_zero v]
    have h1_eq : e_a.1 = e₂.1 := by
      rcases (hSupp e_a.1).mp (Or.inl rfl) with h | h
      · exact h
      · exfalso; rw [h] at hhia; linarith
    have h2_eq : e_a.2 = e₂.2 := by
      rcases (hSupp e_a.2).mp (Or.inr rfl) with h | h
      · exfalso; rw [h] at hloa; linarith
      · exact h
    exact ⟨Prod.ext h1_eq h2_eq, hβ₂_zero⟩

  have hNsVsNs : ∀ (T₁ T₂ : ℕ × ℕ × ℕ) (e₁ e'₁ e₂ e'₂ : ℕ × ℕ) (β₁ β₂ : ℝ),
      T₁ ∈ hexPolarTriangles R → T₂ ∈ hexPolarTriangles R →
      e₁ ∈ f_edges T₁ → (e'₁.2, e'₁.1) ∈ f_edges T₁ →
      (X e₁.1).2 > t_star → t_star > (X e₁.2).2 →
      (X e'₁.1).2 > t_star → t_star > (X e'₁.2).2 →
      e₂ ∈ f_edges T₂ → (e'₂.2, e'₂.1) ∈ f_edges T₂ →
      (X e₂.1).2 > t_star → t_star > (X e₂.2).2 →
      (X e'₂.1).2 > t_star → t_star > (X e'₂.2).2 →
      β₁ ∈ Set.Ico (0 : ℝ) 1 → β₂ ∈ Set.Ico (0 : ℝ) 1 →
      (1 - β₁) • plLevelPt X t_star e₁ + β₁ • plLevelPt X t_star e'₁ =
        (1 - β₂) • plLevelPt X t_star e₂ + β₂ • plLevelPt X t_star e'₂ →
      e₁ = e₂ ∧ β₁ = β₂ := by
    intro T₁ T₂ e₁ e'₁ e₂ e'₂ β₁ β₂ hT₁ hT₂ he₁ hq₁ hhi₁ hlo₁ hhi'₁ hlo'₁
      he₂ hq₂ hhi₂ hlo₂ hhi'₂ hlo'₂ hβ₁ hβ₂ heq
    rcases eq_or_lt_of_le hβ₁.1 with hβ₁0 | hβ₁_pos
    · subst hβ₁0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
      obtain ⟨he11, he12⟩ := hf_mem_verts T₁ e₁ he₁
      obtain ⟨he_eq, hβ₂0⟩ :=
        hEdgeVsNs T₁ e₁ T₂ e₂ e'₂ β₂ hT₁ he11 he12 hhi₁ hlo₁
          hT₂ he₂ hq₂ hhi₂ hlo₂ hhi'₂ hlo'₂ hβ₂ heq
      exact ⟨he_eq, hβ₂0.symm⟩
    · rcases eq_or_lt_of_le hβ₂.1 with hβ₂0 | hβ₂_pos
      · subst hβ₂0
        simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
        obtain ⟨he21, he22⟩ := hf_mem_verts T₂ e₂ he₂
        obtain ⟨he_eq, hβ₁0⟩ :=
          hEdgeVsNs T₂ e₂ T₁ e₁ e'₁ β₁ hT₂ he21 he22 hhi₂ hlo₂
            hT₁ he₁ hq₁ hhi₁ hlo₁ hhi'₁ hlo'₁ hβ₁ heq.symm
        exact ⟨he_eq.symm, hβ₁0⟩
      · obtain ⟨hb₁, hev₁, _, _, hpos₁⟩ :=
          hw_seg_props T₁ e₁ e'₁ β₁ hT₁ he₁ hq₁ hhi₁ hlo₁ hhi'₁ hlo'₁ hβ₁
        obtain ⟨hb₂, hev₂, _, _, hpos₂⟩ :=
          hw_seg_props T₂ e₂ e'₂ β₂ hT₂ he₂ hq₂ hhi₂ hlo₂ hhi'₂ hlo'₂ hβ₂
        have hev_eq : plEvalTri X T₁ (w_seg T₁ e₁ e'₁ β₁) = plEvalTri X T₂ (w_seg T₂ e₂ e'₂ β₂) := by
          rw [hev₁, hev₂, heq]
        have hW := hInj4 T₁ hT₁ _ hb₁ T₂ hT₂ _ hb₂ hev_eq
        have hSet : ∀ u : ℕ, u ∈ [T₁.1, T₁.2.1, T₁.2.2] ↔ u ∈ [T₂.1, T₂.2.1, T₂.2.2] := by
          intro u
          rw [← hpos₁ hβ₁_pos u, hW u, hpos₂ hβ₂_pos u]
        have hT_eq : T₁ = T₂ := hTriEq T₁ hT₁ T₂ hT₂ hSet
        rw [← hT_eq] at he₂ hq₂
        have he_eq : e₁ = e₂ := hUniqueInEdge T₁ e₁ e₂ he₁ he₂ hhi₁ hlo₁ hhi₂ hlo₂
        have he'_eq : e'₁ = e'₂ := hUniqueOutEdge T₁ e'₁ e'₂ hq₁ hq₂ hhi'₁ hlo'₁ hhi'₂ hlo'₂
        refine ⟨he_eq, ?_⟩
        have hNd₁ := (hTriV T₁ hT₁).2.2.2
        obtain ⟨_, z, _, hz_ne1, hz_ne2, hz_e'⟩ := hOffDiag T₁ e₁ e'₁ hNd₁ he₁ hq₁ hhi₁ hlo'₁
        obtain ⟨he11, he12⟩ := hf_mem_verts T₁ e₁ he₁
        obtain ⟨he'12, he'11⟩ := hf_mem_verts T₁ (e'₁.2, e'₁.1) hq₁
        obtain ⟨_, _, _, _, hzero_e₁⟩ := hw_edge_props T₁ e₁ hT₁ he11 he12 hhi₁ hlo₁
        obtain ⟨_, _, _, hpos_e'₁, _⟩ := hw_edge_props T₁ e'₁ hT₁ he'11 he'12 hhi'₁ hlo'₁
        have hz_eval := hW z
        rw [← hT_eq, ← he_eq, ← he'_eq] at hz_eval
        dsimp only [w_seg] at hz_eval
        rw [hbary_wt T₁ β₁, hbary_wt T₁ β₂, hzero_e₁ z hz_ne1 hz_ne2] at hz_eval
        simp only [mul_zero, zero_add] at hz_eval
        have hWz_pos : 0 < plTriWeight T₁ (w_edge T₁ e'₁) z := (hpos_e'₁ z).mpr hz_e'
        exact mul_right_cancel₀ (ne_of_gt hWz_pos) hz_eval

  
  rcases hL with ⟨hL_ge1, hL_le5⟩
  have hw_inj : ∀ m₁ < 6, ∀ m₂ < 6, w m₁ = w m₂ → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ heq
    exact (List.nodup_map_iff_inj_on List.nodup_range).mp hw_nd
      m₁ (List.mem_range.mpr hm₁) m₂ (List.mem_range.mpr hm₂) heq

  have h_hi_w5 : (X (w 5)).2 > t_star := by
    have h := hw_hi 5 (by omega) (by omega)
    dsimp only [t_star]
    linarith
  have h_lo_w0 : t_star > (X (w 0)).2 := by
    have h := hw_lo 0 (by omega)
    dsimp only [t_star]
    linarith
  have h_hi_wL : (X (w L)).2 > t_star := by
    have h := hw_hi L le_rfl (by omega)
    dsimp only [t_star]
    linarith
  have h_lo_wLm1 : t_star > (X (w (L - 1))).2 := by
    have h := hw_lo (L - 1) (by omega)
    dsimp only [t_star]
    linarith

  have hStarInEx : ∃ T_in ∈ hexPolarTriangles R,
      ∀ u : ℕ, u ∈ [T_in.1, T_in.2.1, T_in.2.2] ↔ (u = v₀ ∨ u = w 5 ∨ u = w 0) := by
    have hmem := hStarMem 5 (by omega)
    have hmod : (5 + 1) % 6 = 0 := by decide
    rw [hmod] at hmem
    rcases hmem with h1 | h2 | h3
    · exact ⟨(v₀, w 5, w 0), h1, fun u => by simp⟩
    · exact ⟨(w 0, v₀, w 5), h2, fun u => by simp; tauto⟩
    · exact ⟨(w 5, w 0, v₀), h3, fun u => by simp; tauto⟩

  have hStarOutEx : ∃ T_out ∈ hexPolarTriangles R,
      ∀ u : ℕ, u ∈ [T_out.1, T_out.2.1, T_out.2.2] ↔ (u = v₀ ∨ u = w (L - 1) ∨ u = w L) := by
    have hmem := hStarMem (L - 1) (by omega)
    have hmod : (L - 1 + 1) % 6 = L := by omega
    rw [hmod] at hmem
    rcases hmem with h1 | h2 | h3
    · exact ⟨(v₀, w (L - 1), w L), h1, fun u => by simp⟩
    · exact ⟨(w L, v₀, w (L - 1)), h2, fun u => by simp; tauto⟩
    · exact ⟨(w (L - 1), w L, v₀), h3, fun u => by simp; tauto⟩

  obtain ⟨T_in, hT_in, hTin_verts⟩ := hStarInEx
  obtain ⟨T_out, hT_out, hTout_verts⟩ := hStarOutEx
  have hNd_in := (hTriV T_in hT_in).2.2.2
  have hNd_out := (hTriV T_out hT_out).2.2.2
  have hv₀_in : v₀ ∈ [T_in.1, T_in.2.1, T_in.2.2] := (hTin_verts v₀).mpr (Or.inl rfl)
  have hw5_in : e_in.1 ∈ [T_in.1, T_in.2.1, T_in.2.2] :=
    (hTin_verts (w 5)).mpr (Or.inr (Or.inl rfl))
  have hw0_in : e_in.2 ∈ [T_in.1, T_in.2.1, T_in.2.2] :=
    (hTin_verts (w 0)).mpr (Or.inr (Or.inr rfl))
  have hv₀_out : v₀ ∈ [T_out.1, T_out.2.1, T_out.2.2] := (hTout_verts v₀).mpr (Or.inl rfl)
  have hwL_out : e_out.1 ∈ [T_out.1, T_out.2.1, T_out.2.2] :=
    (hTout_verts (w L)).mpr (Or.inr (Or.inr rfl))
  have hwLm1_out : e_out.2 ∈ [T_out.1, T_out.2.1, T_out.2.2] :=
    (hTout_verts (w (L - 1))).mpr (Or.inr (Or.inl rfl))

  obtain ⟨hb_ein, hev_ein, _, hpos_ein, hzero_ein⟩ :=
    hw_edge_props T_in e_in hT_in hw5_in hw0_in h_hi_w5 h_lo_w0
  obtain ⟨hb_eout, hev_eout, _, _, hzero_eout⟩ :=
    hw_edge_props T_out e_out hT_out hwL_out hwLm1_out h_hi_wL h_lo_wLm1

  let w_in : ℝ → ℝ × ℝ × ℝ := fun β => baryComb β (w_edge T_in e_in) (e_T T_in v₀)
  let w_out : ℝ → ℝ × ℝ × ℝ := fun β => baryComb β (e_T T_out v₀) (w_edge T_out e_out)

  have hw_in_props : ∀ β ∈ Set.Ico (0 : ℝ) 1,
      IsBarycentric3 (w_in β) ∧
      plEvalTri X T_in (w_in β) = ((1 - β) • plLevelPt X t_star e_in + β • V_star, t_star) ∧
      plTriWeight T_in (w_in β) v₀ = β ∧
      0 < plTriWeight T_in (w_in β) (w 5) ∧
      0 < plTriWeight T_in (w_in β) (w 0) := by
    intro β hβ
    have h1m : 0 < 1 - β := by linarith [hβ.2]
    have hv₀_ne_w5 : v₀ ≠ w 5 := Ne.symm (hw_lt 5 (by omega)).2
    have hv₀_ne_w0 : v₀ ≠ w 0 := Ne.symm (hw_lt 0 (by omega)).2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hbary_bary β _ _ hβ.1 (le_of_lt hβ.2) hb_ein (he_T_bary T_in v₀ hNd_in hv₀_in)
    · dsimp only [w_in]
      rw [hbary_eval, hev_ein, he_T_eval T_in v₀ hNd_in hv₀_in]
      have hXv₀ : X v₀ = (V_star, t_star) := Prod.mk.eta.symm
      rw [hXv₀, hSliceComb]
    · dsimp only [w_in]
      rw [hbary_wt, hzero_ein v₀ hv₀_ne_w5 hv₀_ne_w0, he_T_wt T_in v₀ v₀ hNd_in hv₀_in]
      simp
    · dsimp only [w_in]
      rw [hbary_wt, he_T_wt T_in v₀ (w 5) hNd_in hv₀_in, if_neg (hw_lt 5 (by omega)).2]
      have hp5 : 0 < plTriWeight T_in (w_edge T_in e_in) (w 5) := (hpos_ein (w 5)).mpr (Or.inl rfl)
      nlinarith
    · dsimp only [w_in]
      rw [hbary_wt, he_T_wt T_in v₀ (w 0) hNd_in hv₀_in, if_neg (hw_lt 0 (by omega)).2]
      have hp0 : 0 < plTriWeight T_in (w_edge T_in e_in) (w 0) := (hpos_ein (w 0)).mpr (Or.inr rfl)
      nlinarith

  have hw_out_props : ∀ β ∈ Set.Ico (0 : ℝ) 1,
      IsBarycentric3 (w_out β) ∧
      plEvalTri X T_out (w_out β) = ((1 - β) • V_star + β • plLevelPt X t_star e_out, t_star) ∧
      plTriWeight T_out (w_out β) v₀ = 1 - β := by
    intro β hβ
    have hv₀_ne_wL : v₀ ≠ w L := Ne.symm (hw_lt L (by omega)).2
    have hv₀_ne_wLm1 : v₀ ≠ w (L - 1) := Ne.symm (hw_lt (L - 1) (by omega)).2
    refine ⟨?_, ?_, ?_⟩
    · exact hbary_bary β _ _ hβ.1 (le_of_lt hβ.2) (he_T_bary T_out v₀ hNd_out hv₀_out) hb_eout
    · dsimp only [w_out]
      rw [hbary_eval, he_T_eval T_out v₀ hNd_out hv₀_out, hev_eout]
      have hXv₀ : X v₀ = (V_star, t_star) := Prod.mk.eta.symm
      rw [hXv₀, hSliceComb]
    · dsimp only [w_out]
      rw [hbary_wt, he_T_wt T_out v₀ v₀ hNd_out hv₀_out, hzero_eout v₀ hv₀_ne_wL hv₀_ne_wLm1]
      simp

  have hInOutDisj : ∀ (β₁ β₂ : ℝ),
      β₁ ∈ Set.Ico (0 : ℝ) 1 → β₂ ∈ Set.Ico (0 : ℝ) 1 →
      (1 - β₁) • plLevelPt X t_star e_in + β₁ • V_star ≠
        (1 - β₂) • V_star + β₂ • plLevelPt X t_star e_out := by
    intro β₁ β₂ hβ₁ hβ₂ heq
    obtain ⟨hb₁, hev₁, _, hp5, hp0⟩ := hw_in_props β₁ hβ₁
    obtain ⟨hb₂, hev₂, _⟩ := hw_out_props β₂ hβ₂
    have hev_eq : plEvalTri X T_in (w_in β₁) = plEvalTri X T_out (w_out β₂) := by
      rw [hev₁, hev₂, heq]
    have hW := hInj4 T_in hT_in _ hb₁ T_out hT_out _ hb₂ hev_eq
    have hw5_mem : w 5 = v₀ ∨ w 5 = w (L - 1) ∨ w 5 = w L :=
      (hTout_verts (w 5)).mp (hwt_pos_mem T_out (w_out β₂) (w 5) (by rwa [← hW (w 5)]))
    have h5_eq_L : 5 = L := by
      rcases hw5_mem with h | h | h
      · exact False.elim ((hw_lt 5 (by omega)).2 h)
      · exfalso; rw [h] at h_hi_w5; linarith
      · exact hw_inj 5 (by omega) L (by omega) h
    have hw0_mem : w 0 = v₀ ∨ w 0 = w (L - 1) ∨ w 0 = w L :=
      (hTout_verts (w 0)).mp (hwt_pos_mem T_out (w_out β₂) (w 0) (by rwa [← hW (w 0)]))
    have h0_eq_Lm1 : 0 = L - 1 := by
      rcases hw0_mem with h | h | h
      · exact False.elim ((hw_lt 0 (by omega)).2 h)
      · exact hw_inj 0 (by omega) (L - 1) (by omega) h
      · exfalso; rw [h] at h_lo_w0; linarith
    omega

  
  have hJointInj : ∀ (i₁ i₂ : Fin P_base.length) (s₁ s₂ : ℝ),
      s₁ ∈ Set.Ico (0 : ℝ) ((P_base[i₁.val]'i₁.isLt).length : ℝ) →
      s₂ ∈ Set.Ico (0 : ℝ) ((P_base[i₂.val]'i₂.isLt).length : ℝ) →
      plCurve (P_base[i₁.val]'i₁.isLt) s₁ = plCurve (P_base[i₂.val]'i₂.isLt) s₂ →
      i₁ = i₂ ∧ s₁ = s₂ := by
    intro i₁ i₂ s₁ s₂ hs₁ hs₂ heq
    obtain ⟨k₁, β₁, hβ₁, rfl, hcur₁⟩ :=
      hCurveDecomp _ (hLinkLen3 _ (List.getElem_mem i₁.isLt)) s₁ hs₁
    obtain ⟨k₂, β₂, hβ₂, rfl, hcur₂⟩ :=
      hCurveDecomp _ (hLinkLen3 _ (List.getElem_mem i₂.isLt)) s₂ hs₂
    rw [hcur₁, hcur₂] at heq
    suffices h : i₁ = i₂ ∧ k₁.val = k₂.val ∧ β₁ = β₂ by
      exact ⟨h.1, by rw [h.2.1, h.2.2]⟩
    rcases hSegCat i₁ k₁ with c1_in | c1_out | c1_ns <;>
      rcases hSegCat i₂ k₂ with c2_in | c2_out | c2_ns
    · 
      rcases c1_in with ⟨hi₁, hk₁, _, hpa₁, hpb₁⟩
      rcases c2_in with ⟨hi₂, hk₂, _, hpa₂, hpb₂⟩
      rw [hpa₁, hpb₁, hpa₂, hpb₂] at heq
      obtain ⟨hb₁, hev₁, hwt₁, _, _⟩ := hw_in_props β₁ hβ₁
      obtain ⟨hb₂, hev₂, hwt₂, _, _⟩ := hw_in_props β₂ hβ₂
      have hev_eq : plEvalTri X T_in (w_in β₁) = plEvalTri X T_in (w_in β₂) := by
        rw [hev₁, hev₂, heq]
      have hβ_eq : β₁ = β₂ := by
        have hwv := hInj4 T_in hT_in _ hb₁ T_in hT_in _ hb₂ hev_eq v₀
        rwa [hwt₁, hwt₂] at hwv
      exact ⟨Fin.ext (hi₁.trans hi₂.symm), hk₁.trans hk₂.symm, hβ_eq⟩
    · 
      rcases c1_in with ⟨_, _, _, hpa₁, hpb₁⟩
      rcases c2_out with ⟨_, _, hpa₂, hpb₂⟩
      rw [hpa₁, hpb₁, hpa₂, hpb₂] at heq
      exact False.elim (hInOutDisj β₁ β₂ hβ₁ hβ₂ heq)
    · 
      rcases c1_in with ⟨hi₁, hk₁, hedge₁, hpa₁, hpb₁⟩
      rcases c2_ns with ⟨hnot₂_in, hnot₂_out, e'₂, T₂, hpa₂, hpb₂,
        hT₂, hv₀T₂, he₂, hq₂, hhi₂, hlo₂, hhi'₂, hlo'₂⟩
      rw [hpa₁, hpb₁, hpa₂, hpb₂] at heq
      obtain ⟨hb₁, hev₁, hwt₁, _, _⟩ := hw_in_props β₁ hβ₁
      obtain ⟨hb₂, hev₂, hwt₂, _, _⟩ :=
        hw_seg_props T₂ (edgeOf i₂ k₂) e'₂ β₂ hT₂ he₂ hq₂ hhi₂ hlo₂ hhi'₂ hlo'₂ hβ₂
      have hev_eq : plEvalTri X T_in (w_in β₁) =
          plEvalTri X T₂ (w_seg T₂ (edgeOf i₂ k₂) e'₂ β₂) := by
        rw [hev₁, hev₂, heq]
      have hβ₁0 : β₁ = 0 := by
        have hwv := hInj4 T_in hT_in _ hb₁ T₂ hT₂ _ hb₂ hev_eq v₀
        rwa [hwt₁, hwt₂ hv₀T₂] at hwv
      rw [hβ₁0] at heq
      simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
      obtain ⟨he_eq, _⟩ :=
        hEdgeVsNs T_in e_in T₂ (edgeOf i₂ k₂) e'₂ β₂ hT_in hw5_in hw0_in h_hi_w5 h_lo_w0
          hT₂ he₂ hq₂ hhi₂ hlo₂ hhi'₂ hlo'₂ hβ₂ heq
      obtain ⟨hi_eq, hk_eq⟩ := hEdgeInj i₁ i₂ k₁ k₂ (by omega) hnot₂_out (hedge₁.trans he_eq)
      exact False.elim (hnot₂_in ⟨(congrArg Fin.val hi_eq).symm.trans hi₁, hk_eq.symm.trans hk₁⟩)
    · 
      rcases c1_out with ⟨_, _, hpa₁, hpb₁⟩
      rcases c2_in with ⟨_, _, _, hpa₂, hpb₂⟩
      rw [hpa₁, hpb₁, hpa₂, hpb₂] at heq
      exact False.elim (hInOutDisj β₂ β₁ hβ₂ hβ₁ heq.symm)
    · 
      rcases c1_out with ⟨hi₁, hk₁, hpa₁, hpb₁⟩
      rcases c2_out with ⟨hi₂, hk₂, hpa₂, hpb₂⟩
      rw [hpa₁, hpb₁, hpa₂, hpb₂] at heq
      obtain ⟨hb₁, hev₁, hwt₁⟩ := hw_out_props β₁ hβ₁
      obtain ⟨hb₂, hev₂, hwt₂⟩ := hw_out_props β₂ hβ₂
      have hev_eq : plEvalTri X T_out (w_out β₁) = plEvalTri X T_out (w_out β₂) := by
        rw [hev₁, hev₂, heq]
      have hwv := hInj4 T_out hT_out _ hb₁ T_out hT_out _ hb₂ hev_eq v₀
      rw [hwt₁, hwt₂] at hwv
      exact ⟨Fin.ext (hi₁.trans hi₂.symm), hk₁.trans hk₂.symm, by linarith⟩
    · 
      rcases c1_out with ⟨_, _, hpa₁, hpb₁⟩
      rcases c2_ns with ⟨_, _, e'₂, T₂, hpa₂, hpb₂, hT₂, hv₀T₂, he₂, hq₂, hhi₂, hlo₂, hhi'₂, hlo'₂⟩
      rw [hpa₁, hpb₁, hpa₂, hpb₂] at heq
      obtain ⟨hb₁, hev₁, hwt₁⟩ := hw_out_props β₁ hβ₁
      obtain ⟨hb₂, hev₂, hwt₂, _, _⟩ :=
        hw_seg_props T₂ (edgeOf i₂ k₂) e'₂ β₂ hT₂ he₂ hq₂ hhi₂ hlo₂ hhi'₂ hlo'₂ hβ₂
      have hev_eq : plEvalTri X T_out (w_out β₁) =
          plEvalTri X T₂ (w_seg T₂ (edgeOf i₂ k₂) e'₂ β₂) := by
        rw [hev₁, hev₂, heq]
      have hwv := hInj4 T_out hT_out _ hb₁ T₂ hT₂ _ hb₂ hev_eq v₀
      rw [hwt₁, hwt₂ hv₀T₂] at hwv
      linarith [hβ₁.2]
    · 
      rcases c1_ns with ⟨hnot₁_in, hnot₁_out, e'₁, T₁, hpa₁, hpb₁,
        hT₁, hv₀T₁, he₁, hq₁, hhi₁, hlo₁, hhi'₁, hlo'₁⟩
      rcases c2_in with ⟨hi₂, hk₂, hedge₂, hpa₂, hpb₂⟩
      rw [hpa₁, hpb₁, hpa₂, hpb₂] at heq
      obtain ⟨hb₁, hev₁, hwt₁, _, _⟩ :=
        hw_seg_props T₁ (edgeOf i₁ k₁) e'₁ β₁ hT₁ he₁ hq₁ hhi₁ hlo₁ hhi'₁ hlo'₁ hβ₁
      obtain ⟨hb₂, hev₂, hwt₂, _, _⟩ := hw_in_props β₂ hβ₂
      have hev_eq : plEvalTri X T₁ (w_seg T₁ (edgeOf i₁ k₁) e'₁ β₁) =
          plEvalTri X T_in (w_in β₂) := by
        rw [hev₁, hev₂, heq]
      have hβ₂0 : β₂ = 0 := by
        have hwv := hInj4 T₁ hT₁ _ hb₁ T_in hT_in _ hb₂ hev_eq v₀
        rw [hwt₁ hv₀T₁, hwt₂] at hwv
        exact hwv.symm
      rw [hβ₂0] at heq
      simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
      obtain ⟨he_eq, _⟩ :=
        hEdgeVsNs T_in e_in T₁ (edgeOf i₁ k₁) e'₁ β₁ hT_in hw5_in hw0_in h_hi_w5 h_lo_w0
          hT₁ he₁ hq₁ hhi₁ hlo₁ hhi'₁ hlo'₁ hβ₁ heq.symm
      obtain ⟨hi_eq, hk_eq⟩ := hEdgeInj i₂ i₁ k₂ k₁ (by omega) hnot₁_out (hedge₂.trans he_eq)
      exact False.elim (hnot₁_in ⟨(congrArg Fin.val hi_eq).symm.trans hi₂, hk_eq.symm.trans hk₂⟩)
    · 
      rcases c1_ns with ⟨_, _, e'₁, T₁, hpa₁, hpb₁, hT₁, hv₀T₁, he₁, hq₁, hhi₁, hlo₁, hhi'₁, hlo'₁⟩
      rcases c2_out with ⟨_, _, hpa₂, hpb₂⟩
      rw [hpa₁, hpb₁, hpa₂, hpb₂] at heq
      obtain ⟨hb₁, hev₁, hwt₁, _, _⟩ :=
        hw_seg_props T₁ (edgeOf i₁ k₁) e'₁ β₁ hT₁ he₁ hq₁ hhi₁ hlo₁ hhi'₁ hlo'₁ hβ₁
      obtain ⟨hb₂, hev₂, hwt₂⟩ := hw_out_props β₂ hβ₂
      have hev_eq : plEvalTri X T₁ (w_seg T₁ (edgeOf i₁ k₁) e'₁ β₁) =
          plEvalTri X T_out (w_out β₂) := by
        rw [hev₁, hev₂, heq]
      have hwv := hInj4 T₁ hT₁ _ hb₁ T_out hT_out _ hb₂ hev_eq v₀
      rw [hwt₁ hv₀T₁, hwt₂] at hwv
      linarith [hβ₂.2]
    · 
      rcases c1_ns with ⟨_, hnot₁_out, e'₁, T₁, hpa₁, hpb₁,
        hT₁, _, he₁, hq₁, hhi₁, hlo₁, hhi'₁, hlo'₁⟩
      rcases c2_ns with ⟨_, hnot₂_out, e'₂, T₂, hpa₂, hpb₂,
        hT₂, _, he₂, hq₂, hhi₂, hlo₂, hhi'₂, hlo'₂⟩
      rw [hpa₁, hpb₁, hpa₂, hpb₂] at heq
      obtain ⟨he_eq, hβ_eq⟩ :=
        hNsVsNs T₁ T₂ (edgeOf i₁ k₁) e'₁ (edgeOf i₂ k₂) e'₂ β₁ β₂
          hT₁ hT₂ he₁ hq₁ hhi₁ hlo₁ hhi'₁ hlo'₁
          he₂ hq₂ hhi₂ hlo₂ hhi'₂ hlo'₂ hβ₁ hβ₂ heq
      obtain ⟨hi_eq, hk_eq⟩ := hEdgeInj i₁ i₂ k₁ k₂ hnot₁_out hnot₂_out he_eq
      exact ⟨hi_eq, hk_eq, hβ_eq⟩

  
  refine ⟨hLinkNe, ?_, ?_⟩
  · intro P hP
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hP
    refine ⟨hLinkLen3 _ (List.getElem_mem hidx), ?_⟩
    intro s₁ hs₁ s₂ hs₂ heq
    exact (hJointInj ⟨idx, hidx⟩ ⟨idx, hidx⟩ s₁ s₂ hs₁ hs₂ heq).2
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
    exact hij (hJointInj i j s₁ s₂ hs₁ hs₂ heq.symm).1


theorem c2_slice_cycle_split_and_base_embedded (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ L : ℕ) (w : ℕ → ℕ) (δ_win : ℝ)
    (hR : 2 ≤ R)
    (hBdy : ∀ u, hexPolarNumIntVerts R ≤ u → u < hexPolarNumVerts R → (X u).2 = 0)
    (hInj4 : ∀ t₁ ∈ hexPolarTriangles R, ∀ w₁ : ℝ × ℝ × ℝ, IsBarycentric3 w₁ →
      ∀ t₂ ∈ hexPolarTriangles R, ∀ w₂ : ℝ × ℝ × ℝ, IsBarycentric3 w₂ →
        plEvalTri X t₁ w₁ = plEvalTri X t₂ w₂ →
        ∀ u : ℕ, plTriWeight t₁ w₁ u = plTriWeight t₂ w₂ u)
    (hDirNd : (hexPolarDirEdges R).Nodup)
    (hDirRev : ∀ e ∈ hexPolarDirEdges R,
      (hexPolarNumIntVerts R ≤ e.1 ∧ hexPolarNumIntVerts R ≤ e.2) ∨
      (e.2, e.1) ∈ hexPolarDirEdges R)
    (hDesc : ∀ u : ℕ, 0 < u → u < hexPolarNumVerts R →
      ∃ u' < u, ∃ T ∈ hexPolarTriangles R,
        u ∈ [T.1, T.2.1, T.2.2] ∧ u' ∈ [T.1, T.2.1, T.2.2])
    (hTriV : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧
      T.2.2 < hexPolarNumVerts R ∧ List.Nodup [T.1, T.2.1, T.2.2])
    (hTriDet : ∀ T ∈ hexPolarTriangles R,
      0 < ((hexPolarPoint R 0 T.2.1).1 - (hexPolarPoint R 0 T.1).1) *
            ((hexPolarPoint R 0 T.2.2).2 - (hexPolarPoint R 0 T.1).2) -
          ((hexPolarPoint R 0 T.2.1).2 - (hexPolarPoint R 0 T.1).2) *
            ((hexPolarPoint R 0 T.2.2).1 - (hexPolarPoint R 0 T.1).1))
    (hRegSlice : ∀ t : ℝ, 0 < t →
      (∀ v < hexPolarNumIntVerts R, t ≠ (X v).2) →
      (∃ v < hexPolarNumIntVerts R, t < (X v).2) →
      IsEmbeddedPolygonalLink (rawSlicePolys R X t) ∧
        IsValidSurfLabeling
          (rawSlicePolys R X t) (rawSliceSurfComps R X t) (rawSliceNumSecond R X t))
    (hv₀ : v₀ < hexPolarNumIntVerts R)
    (h_hi : ∃ v_hi < hexPolarNumIntVerts R, (X v₀).2 < (X v_hi).2)
    (hδ_pos : 0 < δ_win) (hδ_lt : δ_win < (X v₀).2)
    (h_sep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|)
    (hL : L ∈ Set.Icc 1 5)
    (hw_nd : ((List.range 6).map w).Nodup)
    (hw_lt : ∀ m < 6, w m < hexPolarNumVerts R ∧ w m ≠ v₀)
    (hw_lo : ∀ m < L, (X (w m)).2 < (X v₀).2 - δ_win)
    (hw_hi : ∀ m, L ≤ m → m < 6 → (X v₀).2 + δ_win < (X (w m)).2)
    (hStarMem : ∀ m < 6,
      (v₀, w m, w ((m + 1) % 6)) ∈ hexPolarTriangles R ∨
      (w ((m + 1) % 6), v₀, w m) ∈ hexPolarTriangles R ∨
      (w m, w ((m + 1) % 6), v₀) ∈ hexPolarTriangles R)
    (hStarChar : ∀ T ∈ hexPolarTriangles R,
      v₀ ∈ [T.1, T.2.1, T.2.2] ↔
        ∃ m < 6,
          T = (v₀, w m, w ((m + 1) % 6)) ∨
          T = (w ((m + 1) % 6), v₀, w m) ∨
          T = (w m, w ((m + 1) % 6), v₀))
    (hTransComp : ∀ (t : ℝ) (p : (ℕ × ℕ) × (ℕ × ℕ)),
      p ∈ activeTransitionPairs R X t →
      sublevelCompIdx R X t p.1.2 = sublevelCompIdx R X t p.2.2) :
    let e_in := (w 5, w 0)
    let e_out := (w L, w (L - 1))
    ∃ (R_mid : List (ℕ × ℕ)) (extCycs : List (List (ℕ × ℕ))),
      let P_base := c2AssembleLink X R_mid e_in e_out extCycs (X v₀).2 [(X v₀).1]
      (∀ e ∈ R_mid ++ [e_in, e_out] ++ extCycs.flatMap id,
        e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R ∧
        e.1 ≠ v₀ ∧ e.2 ≠ v₀ ∧
        (X v₀).2 + δ_win < (X e.1).2 ∧ (X e.2).2 < (X v₀).2 - δ_win) ∧
      IsEmbeddedPolygonalLink P_base ∧
      (∀ η ∈ Set.Ioo (0 : ℝ) δ_win,
        let t_m := (X v₀).2 - η
        let t_p := (X v₀).2 + η
        let qs_m := (List.range L).map (fun m => plLevelPt X t_m (v₀, w m))
        let qs_p := (List.range (6 - L)).map (fun r => plLevelPt X t_p (w (5 - r), v₀))
        IsEmbeddedPolygonalLink (c2AssembleLink X R_mid e_in e_out extCycs t_m qs_m) ∧
        IsEmbeddedPolygonalLink (c2AssembleLink X R_mid e_in e_out extCycs t_p qs_p) ∧
        ∀ τ_inv : ℕ → ℕ,
          τ_inv 0 = 0 →
          Set.BijOn τ_inv (Set.Icc 1 (rawSliceNumSecond R X t_p))
            (Set.Icc 1 (rawSliceNumSecond R X t_p)) →
          (∀ u < hexPolarNumVerts R, u ≠ v₀ → (X u).2 < (X v₀).2 →
            τ_inv (sublevelCompIdx R X t_p u) = sublevelCompIdx R X t_m u) →
          τ_inv (sublevelCompIdx R X t_p v₀) = sublevelCompIdx R X t_m (w 0) →
          ∃ (scs_base : List ℕ)
            (σ_m : Equiv.Perm (Fin (rawSlicePolys R X t_m).length))
            (σ_p : Equiv.Perm (Fin (rawSlicePolys R X t_p).length)),
            IsValidSurfLabeling P_base scs_base (rawSliceNumSecond R X t_m) ∧
            scs_base = List.ofFn (fun i => (rawSliceSurfComps R X t_m).getD (σ_m i).val 0) ∧
            scs_base = List.ofFn (fun i =>
              τ_inv ((rawSliceSurfComps R X t_p).getD (σ_p i).val 0)) ∧
            PLLinkIsotopic
              (List.ofFn (fun i => (rawSlicePolys R X t_m)[(σ_m i).val]'(σ_m i).isLt))
              (c2AssembleLink X R_mid e_in e_out extCycs t_m qs_m) ∧
            PLLinkIsotopic
              (List.ofFn (fun i => (rawSlicePolys R X t_p)[(σ_p i).val]'(σ_p i).isLt))
              (c2AssembleLink X R_mid e_in e_out extCycs t_p qs_p)) :=
by
  have getElem_eq_of_eq : ∀ {l₁ l₂ : List (List R3)} (heq : l₁ = l₂) (k : ℕ)
      (h₁ : k < l₁.length) (h₂ : k < l₂.length), l₁[k]'h₁ = l₂[k]'h₂ := by
    intro l₁ l₂ heq k h₁ h₂
    subst heq
    rfl
  obtain ⟨R_mid, extCycs, hExtEdgesFull, hAllExtNd, hExtLen3, hArcTrans, hExtTrans, hWin⟩ :=
    c2_window_edge_cycles_and_surf_split R X v₀ L w δ_win
      hR hBdy hDirNd hDirRev hDesc hTriV hTriDet
      hv₀ h_hi hδ_pos hδ_lt h_sep hL hw_nd hw_lt hw_lo hw_hi hStarMem hStarChar hTransComp
  have hEmb_base :
      IsEmbeddedPolygonalLink
        (c2AssembleLink X R_mid (w 5, w 0) (w L, w (L - 1)) extCycs (X v₀).2 [(X v₀).1]) :=
    c2_critical_base_link_embedded R X v₀ L w δ_win R_mid extCycs
      hInj4 hDirNd hTriV hTriDet hδ_pos hL hw_nd hw_lt hw_lo hw_hi hStarMem
      hAllExtNd hExtLen3 hArcTrans hExtTrans
  refine ⟨R_mid, extCycs, hExtEdgesFull, hEmb_base, ?_⟩
  intro η hη
  rcases hη with ⟨hη_pos, hη_lt⟩
  let e_in : ℕ × ℕ := (w 5, w 0)
  let e_out : ℕ × ℕ := (w L, w (L - 1))
  let t_star : ℝ := (X v₀).2
  let t_m : ℝ := t_star - η
  let t_p : ℝ := t_star + η
  let qs_m : List R3 := (List.range L).map (fun m => plLevelPt X t_m (v₀, w m))
  let qs_p : List R3 := (List.range (6 - L)).map (fun r => plLevelPt X t_p (w (5 - r), v₀))
  let P_base : List (List R3) := c2AssembleLink X R_mid e_in e_out extCycs t_star [(X v₀).1]

  have ht_m_pos : 0 < t_m := by dsimp [t_m, t_star]; linarith
  have ht_p_pos : 0 < t_p := by dsimp [t_p, t_star]; linarith
  have ht_m_ne : ∀ v < hexPolarNumIntVerts R, t_m ≠ (X v).2 := by
    intro v hv heq
    by_cases hv_eq : v = v₀
    · subst hv_eq
      dsimp [t_m, t_star] at heq
      linarith
    · have hsep := h_sep v hv hv_eq
      rw [lt_abs] at hsep
      dsimp [t_m, t_star] at heq
      rcases hsep with h1 | h2 <;> linarith
  have ht_p_ne : ∀ v < hexPolarNumIntVerts R, t_p ≠ (X v).2 := by
    intro v hv heq
    by_cases hv_eq : v = v₀
    · subst hv_eq
      dsimp [t_p, t_star] at heq
      linarith
    · have hsep := h_sep v hv hv_eq
      rw [lt_abs] at hsep
      dsimp [t_p, t_star] at heq
      rcases hsep with h1 | h2 <;> linarith
  have ht_p_hi : ∃ v < hexPolarNumIntVerts R, t_p < (X v).2 := by
    rcases h_hi with ⟨v_hi, hv_hi, hlt_hi⟩
    have hne_hi : v_hi ≠ v₀ := by
      intro heq
      subst heq
      exact lt_irrefl _ hlt_hi
    have hsep := h_sep v_hi hv_hi hne_hi
    have habs : |(X v_hi).2 - (X v₀).2| = (X v_hi).2 - (X v₀).2 :=
      abs_of_pos (by linarith)
    rw [habs] at hsep
    exact ⟨v_hi, hv_hi, by dsimp [t_p, t_star]; linarith⟩
  have ht_m_hi : ∃ v < hexPolarNumIntVerts R, t_m < (X v).2 := by
    rcases ht_p_hi with ⟨v_hi, hv_hi, hlt_hi⟩
    exact ⟨v_hi, hv_hi, by dsimp [t_m, t_p] at hlt_hi ⊢; linarith⟩

  obtain ⟨hEmb_raw_m, hSurf_raw_m⟩ := hRegSlice t_m ht_m_pos ht_m_ne ht_m_hi
  obtain ⟨hEmb_raw_p, _⟩ := hRegSlice t_p ht_p_pos ht_p_ne ht_p_hi
  obtain ⟨hLen_m, hLen_p, σ_m, σ_p, u_rep, hAlign⟩ := hWin η ⟨hη_pos, hη_lt⟩

  let spokes_m : List (ℕ × ℕ) := (List.range L).map (fun m => (v₀, w m))
  let spokes_p : List (ℕ × ℕ) := (List.range (6 - L)).map (fun r => (w (5 - r), v₀))
  let tgt_m : List (List (ℕ × ℕ)) := (R_mid ++ [e_in] ++ spokes_m ++ [e_out]) :: extCycs
  let tgt_p : List (List (ℕ × ℕ)) := (R_mid ++ [e_in] ++ spokes_p ++ [e_out]) :: extCycs

  have hPLen_m : (rawSlicePolys R X t_m).length = extCycs.length + 1 := by
    unfold rawSlicePolys
    rw [List.length_map, hLen_m]
  have hPLen_p : (rawSlicePolys R X t_p).length = extCycs.length + 1 := by
    unfold rawSlicePolys
    rw [List.length_map, hLen_p]

  have hAsm_m_eq :
      c2AssembleLink X R_mid e_in e_out extCycs t_m qs_m =
        tgt_m.map (fun cyc => cyc.map (plLevelPt X t_m)) := by
    dsimp only [c2AssembleLink, tgt_m, spokes_m, qs_m]
    simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def]
  have hAsm_p_eq :
      c2AssembleLink X R_mid e_in e_out extCycs t_p qs_p =
        tgt_p.map (fun cyc => cyc.map (plLevelPt X t_p)) := by
    dsimp only [c2AssembleLink, tgt_p, spokes_p, qs_p]
    simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def]

  have hAsm_m_len :
      (c2AssembleLink X R_mid e_in e_out extCycs t_m qs_m).length =
        (rawSlicePolys R X t_m).length := by
    rw [hAsm_m_eq, List.length_map, hPLen_m]
    rfl
  have hAsm_p_len :
      (c2AssembleLink X R_mid e_in e_out extCycs t_p qs_p).length =
        (rawSlicePolys R X t_p).length := by
    rw [hAsm_p_eq, List.length_map, hPLen_p]
    rfl

  let σ_m_poly : Equiv.Perm (Fin (rawSlicePolys R X t_m).length) :=
    { toFun := fun i =>
        ⟨(σ_m ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPLen_m⟩).val,
         Nat.lt_of_lt_of_eq (σ_m ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPLen_m⟩).isLt hPLen_m.symm⟩
      invFun := fun i =>
        ⟨(σ_m.symm ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPLen_m⟩).val,
         Nat.lt_of_lt_of_eq (σ_m.symm ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPLen_m⟩).isLt hPLen_m.symm⟩
      left_inv := fun i => by
        ext
        dsimp only
        have h := σ_m.symm_apply_apply ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPLen_m⟩
        exact congrArg Fin.val h
      right_inv := fun i => by
        ext
        dsimp only
        have h := σ_m.apply_symm_apply ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPLen_m⟩
        exact congrArg Fin.val h }

  let σ_p_poly : Equiv.Perm (Fin (rawSlicePolys R X t_p).length) :=
    { toFun := fun i =>
        ⟨(σ_p ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPLen_p⟩).val,
         Nat.lt_of_lt_of_eq (σ_p ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPLen_p⟩).isLt hPLen_p.symm⟩
      invFun := fun i =>
        ⟨(σ_p.symm ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPLen_p⟩).val,
         Nat.lt_of_lt_of_eq (σ_p.symm ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPLen_p⟩).isLt hPLen_p.symm⟩
      left_inv := fun i => by
        ext
        dsimp only
        have h := σ_p.symm_apply_apply ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPLen_p⟩
        exact congrArg Fin.val h
      right_inv := fun i => by
        ext
        dsimp only
        have h := σ_p.apply_symm_apply ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPLen_p⟩
        exact congrArg Fin.val h }

  obtain ⟨hEmb_asm_m, hIso_m⟩ :=
    permuted_cyclic_rot_embedded_and_isotopic
      (rawSlicePolys R X t_m)
      (c2AssembleLink X R_mid e_in e_out extCycs t_m qs_m)
      hEmb_raw_m hAsm_m_len σ_m_poly
      (by
        intro i
        let i' : Fin (extCycs.length + 1) := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPLen_m⟩
        obtain ⟨A_e, B_e, hAB, hBA⟩ := (hAlign i').1
        refine ⟨A_e.map (plLevelPt X t_m), B_e.map (plLevelPt X t_m), ?_, ?_⟩
        · have hget :
              (rawSlicePolys R X t_m)[(σ_m_poly i).val]'(σ_m_poly i).isLt =
                ((rawSliceEdgeCycles R X t_m)[(σ_m i').val]'(Nat.lt_of_lt_of_eq (σ_m i').isLt hLen_m.symm)).map
                  (plLevelPt X t_m) := by
            simp only [rawSlicePolys, List.getElem_map]
            rfl
          rw [hget, hAB, List.map_append]
        · have hlt_map : i.val < (tgt_m.map (fun cyc => cyc.map (plLevelPt X t_m))).length := by
            rw [List.length_map]
            exact i'.isLt
          have hstep := getElem_eq_of_eq hAsm_m_eq i.val (Nat.lt_of_lt_of_eq i.isLt hAsm_m_len.symm) hlt_map
          rw [hstep, List.getElem_map, hBA, List.map_append])

  obtain ⟨hEmb_asm_p, hIso_p⟩ :=
    permuted_cyclic_rot_embedded_and_isotopic
      (rawSlicePolys R X t_p)
      (c2AssembleLink X R_mid e_in e_out extCycs t_p qs_p)
      hEmb_raw_p hAsm_p_len σ_p_poly
      (by
        intro i
        let i' : Fin (extCycs.length + 1) := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPLen_p⟩
        obtain ⟨A_e, B_e, hAB, hBA⟩ := (hAlign i').2.1
        refine ⟨A_e.map (plLevelPt X t_p), B_e.map (plLevelPt X t_p), ?_, ?_⟩
        · have hget :
              (rawSlicePolys R X t_p)[(σ_p_poly i).val]'(σ_p_poly i).isLt =
                ((rawSliceEdgeCycles R X t_p)[(σ_p i').val]'(Nat.lt_of_lt_of_eq (σ_p i').isLt hLen_p.symm)).map
                  (plLevelPt X t_p) := by
            simp only [rawSlicePolys, List.getElem_map]
            rfl
          rw [hget, hAB, List.map_append]
        · have hlt_map : i.val < (tgt_p.map (fun cyc => cyc.map (plLevelPt X t_p))).length := by
            rw [List.length_map]
            exact i'.isLt
          have hstep := getElem_eq_of_eq hAsm_p_eq i.val (Nat.lt_of_lt_of_eq i.isLt hAsm_p_len.symm) hlt_map
          rw [hstep, List.getElem_map, hBA, List.map_append])

  refine ⟨hEmb_asm_m, hEmb_asm_p, ?_⟩
  intro τ_inv _hτ0 _hτbij hτ_u _hτ_v0
  let scs_base : List ℕ :=
    List.ofFn (fun i : Fin (rawSlicePolys R X t_m).length =>
      (rawSliceSurfComps R X t_m).getD (σ_m_poly i).val 0)
  have hP_base_len : P_base.length = extCycs.length + 1 := by
    dsimp [P_base, c2AssembleLink]
    simp
  have hSurf_base : IsValidSurfLabeling P_base scs_base (rawSliceNumSecond R X t_m) := by
    rcases hSurf_raw_m with ⟨hSLen_m, hSLe_m, hSMem_m⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [scs_base, hPLen_m, hP_base_len]
    · intro α hα
      rw [List.mem_iff_getElem] at hα
      rcases hα with ⟨k, hk, rfl⟩
      simp only [scs_base, List.getElem_ofFn]
      let ik : Fin (rawSlicePolys R X t_m).length := ⟨k, by simpa [scs_base] using hk⟩
      have hlt_s : (σ_m_poly ik).val < (rawSliceSurfComps R X t_m).length := by
        rw [hSLen_m]
        exact (σ_m_poly ik).isLt
      rw [List.getD_eq_getElem _ 0 hlt_s]
      exact hSLe_m _ (List.getElem_mem hlt_s)
    · intro α hα_le
      have hmem := hSMem_m α hα_le
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨j, hj, rfl⟩
      have hj_poly : j < (rawSlicePolys R X t_m).length := by rwa [← hSLen_m]
      let idx : Fin (rawSlicePolys R X t_m).length := σ_m_poly.symm ⟨j, hj_poly⟩
      have hidx_scs : idx.val < scs_base.length := by
        simp [scs_base, idx.isLt]
      have heq_idx : scs_base[idx.val]'hidx_scs = (rawSliceSurfComps R X t_m)[j]'hj := by
        simp only [scs_base, List.getElem_ofFn]
        have hfin : (⟨idx.val, idx.isLt⟩ : Fin (rawSlicePolys R X t_m).length) = idx := rfl
        rw [hfin, σ_m_poly.apply_symm_apply]
        exact List.getD_eq_getElem _ 0 hj
      rw [← heq_idx]
      exact List.getElem_mem hidx_scs
  have hScs_p_eq :
      scs_base = List.ofFn (fun i : Fin (rawSlicePolys R X t_p).length =>
        τ_inv ((rawSliceSurfComps R X t_p).getD (σ_p_poly i).val 0)) := by
    apply List.ext_getElem (by simp [scs_base, hPLen_m, hPLen_p])
    intro k hk₁ hk₂
    simp only [scs_base, List.getElem_ofFn]
    have hk_ext : k < extCycs.length + 1 := by
      have hk_m : k < (rawSlicePolys R X t_m).length := by simpa [scs_base] using hk₁
      omega
    let i' : Fin (extCycs.length + 1) := ⟨k, hk_ext⟩
    obtain ⟨_, _, hu_lt, hu_ne, hu_ht, hSurf_m_eq, hSurf_p_eq⟩ := hAlign i'
    have hval_m : (σ_m_poly ⟨k, by simpa [scs_base] using hk₁⟩).val = (σ_m i').val := rfl
    have hval_p : (σ_p_poly ⟨k, by simpa using hk₂⟩).val = (σ_p i').val := rfl
    rw [hval_m, hval_p, hSurf_m_eq, hSurf_p_eq]
    exact (hτ_u (u_rep i') hu_lt hu_ne hu_ht).symm
  exact ⟨scs_base, σ_m_poly, σ_p_poly, hSurf_base, rfl, hScs_p_eq, hIso_m, hIso_p⟩


theorem pl_ear_move_and_sliver_clearance : (∀ (polys : List (List R3)) (h0 : 0 < polys.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3),
      IsEmbeddedPolygonalLink polys →
      polys[0]'h0 = L₁ ++ [A, B, C] ++ L₂ →
      1 ≤ L₁.length + L₂.length →
      A ≠ C →
      (∀ k : Fin (polys[0]'h0).length,
        k.val ≠ L₁.length → k.val ≠ L₁.length + 1 →
        let P := polys[0]'h0
        let U := P[k.val]'k.isLt
        let W := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        if k.val = (L₁.length + P.length - 1) % P.length then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {A}
        else if k.val = L₁.length + 2 then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {C}
        else
          Disjoint (segment ℝ U W) (convexHull ℝ ({A, B, C} : Set R3))) →
      (∀ j : Fin polys.length, j.val ≠ 0 →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
      IsEmbeddedPolygonalLink (polys.set 0 (L₁ ++ [A, C] ++ L₂)) ∧
        ElementaryLinkStep polys (polys.set 0 (L₁ ++ [A, C] ++ L₂))) ∧
    (∀ (polys : List (List R3)) (h0 : 0 < polys.length) (L₁ : List R3) (A B C N_vec : R3) (L₂ : List R3),
      IsEmbeddedPolygonalLink polys →
      polys[0]'h0 = L₁ ++ [A, C] ++ L₂ →
      inner ℝ N_vec (C - A) = 0 →
      inner ℝ N_vec (B - A) ≠ 0 →
      (∀ k : Fin (polys[0]'h0).length,
        k.val ≠ L₁.length →
        let P := polys[0]'h0
        let U := P[k.val]'k.isLt
        let W := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        if k.val = (L₁.length + P.length - 1) % P.length then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {A}
        else if k.val = (L₁.length + 1) % P.length then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {C}
        else
          Disjoint (segment ℝ U W) (convexHull ℝ ({A, B, C} : Set R3))) →
      (∀ j : Fin polys.length, j.val ≠ 0 →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
      IsEmbeddedPolygonalLink (polys.set 0 (L₁ ++ [A, B, C] ++ L₂)) ∧
        ElementaryLinkStep polys (polys.set 0 (L₁ ++ [A, B, C] ++ L₂))) ∧
    (∀ (R_base : List R3) (A_star V_star B_star : R3) (ext_base : List (List R3)),
      IsEmbeddedPolygonalLink ((R_base ++ [A_star, V_star, B_star]) :: ext_base) →
      ∃ r_clr : ℝ, 0 < r_clr ∧
        ∀ (R_cur : List R3) (A_cur B_cur : R3) (ext_cur : List (List R3)),
          R_cur.length = R_base.length →
          (∀ i < R_base.length, ‖R_cur.getD i 0 - R_base.getD i 0‖ < r_clr) →
          ‖A_cur - A_star‖ < r_clr →
          ‖B_cur - B_star‖ < r_clr →
          ext_cur.length = ext_base.length →
          (∀ c < ext_base.length, (ext_cur.getD c []).length = (ext_base.getD c []).length) →
          (∀ c < ext_base.length, ∀ k < (ext_base.getD c []).length,
            ‖(ext_cur.getD c []).getD k 0 - (ext_base.getD c []).getD k 0‖ < r_clr) →
          let ch := [B_cur] ++ R_cur ++ [A_cur]
          (∀ P₁ P₂ P₃ : R3,
            ‖P₁ - V_star‖ < r_clr → ‖P₂ - V_star‖ < r_clr → ‖P₃ - V_star‖ < r_clr →
            (∀ r < R_cur.length + 1,
              Disjoint (segment ℝ (ch.getD r 0) (ch.getD (r + 1) 0))
                (convexHull ℝ ({P₁, P₂, P₃} : Set R3))) ∧
            (∀ c : Fin ext_cur.length,
              Disjoint (plPolyImage (ext_cur[c.val]'c.isLt))
                (convexHull ℝ ({P₁, P₂, P₃} : Set R3)))) ∧
          (∀ X_p Y_p : R3,
            ‖X_p - V_star‖ < r_clr → ‖Y_p - V_star‖ < r_clr →
            segment ℝ (ch.getD R_cur.length 0) (ch.getD (R_cur.length + 1) 0) ∩
              convexHull ℝ ({A_cur, X_p, Y_p} : Set R3) ⊆ {A_cur} ∧
            (∀ r < R_cur.length,
              Disjoint (segment ℝ (ch.getD r 0) (ch.getD (r + 1) 0))
                (convexHull ℝ ({A_cur, X_p, Y_p} : Set R3))) ∧
            (∀ c : Fin ext_cur.length,
              Disjoint (plPolyImage (ext_cur[c.val]'c.isLt))
                (convexHull ℝ ({A_cur, X_p, Y_p} : Set R3)))) ∧
          (∀ X_p Y_p : R3,
            ‖X_p - V_star‖ < r_clr → ‖Y_p - V_star‖ < r_clr →
            segment ℝ (ch.getD 0 0) (ch.getD 1 0) ∩
              convexHull ℝ ({X_p, Y_p, B_cur} : Set R3) ⊆ {B_cur} ∧
            (∀ r, 0 < r → r < R_cur.length + 1 →
              Disjoint (segment ℝ (ch.getD r 0) (ch.getD (r + 1) 0))
                (convexHull ℝ ({X_p, Y_p, B_cur} : Set R3))) ∧
            (∀ c : Fin ext_cur.length,
              Disjoint (plPolyImage (ext_cur[c.val]'c.isLt))
                (convexHull ℝ ({X_p, Y_p, B_cur} : Set R3))))) :=
by
  obtain ⟨hImgEq, hSimpIff, hTailExp⟩ := pl_simple_and_tail_tri_embedded

  
  let edgeSeg : List R3 → ℕ → Set R3 :=
    fun P k => segment ℝ (P.getD k 0) (P.getD ((k + 1) % P.length) 0)

  have hGetElem_eq_getD : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 :=
    fun P k hk => (List.getD_eq_getElem P 0 hk).symm

  have hGetD_append_left : ∀ (X Y : List R3) (k : ℕ),
      k < X.length → (X ++ Y).getD k 0 = X.getD k 0 := by
    intro X Y k hk
    have hkXY : k < (X ++ Y).length := by simp only [List.length_append]; omega
    rw [List.getD_eq_getElem (X ++ Y) 0 hkXY, List.getD_eq_getElem X 0 hk,
      List.getElem_append_left hk]

  have hGetD_append_right : ∀ (X Y : List R3) (k : ℕ),
      X.length ≤ k → k < X.length + Y.length →
      (X ++ Y).getD k 0 = Y.getD (k - X.length) 0 := by
    intro X Y k hle hk
    have hkXY : k < (X ++ Y).length := by simp only [List.length_append]; omega
    have hkY : k - X.length < Y.length := by omega
    rw [List.getD_eq_getElem (X ++ Y) 0 hkXY, List.getD_eq_getElem Y 0 hkY,
      List.getElem_append_right hle]

  have hEdgeUnion_eq : ∀ P : List R3,
      plEdgeUnion P = ⋃ i : Fin P.length, edgeSeg P i.val := by
    intro P
    unfold plEdgeUnion
    apply Set.iUnion_congr
    intro i
    dsimp only [edgeSeg]
    rw [hGetElem_eq_getD P i.val i.isLt,
      hGetElem_eq_getD P ((i.val + 1) % P.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))]

  have hEdgeSeg_succ : ∀ (P : List R3) (k : ℕ),
      segment ℝ (P.getD ((k + 1) % P.length) 0) (P.getD ((k + 2) % P.length) 0) =
        edgeSeg P ((k + 1) % P.length) := by
    intro P k
    dsimp only [edgeSeg]
    rw [Nat.mod_add_mod]

  have hMod_succ_inj : ∀ {n x y : ℕ}, x < n → y < n →
      (x + 1) % n = (y + 1) % n → x = y := by
    intro n x y hx hy heq
    by_cases hx1 : x + 1 < n <;> by_cases hy1 : y + 1 < n
    · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at heq; omega
    · have hyn : y + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hx1, hyn, Nat.mod_self] at heq; omega
    · have hxn : x + 1 = n := by omega
      rw [hxn, Nat.mod_self, Nat.mod_eq_of_lt hy1] at heq; omega
    · omega

  have hSegSimple_iff : ∀ V : List R3, SegmentSimple V ↔
      3 ≤ V.length ∧
      (∀ k < V.length, V.getD k 0 ≠ V.getD ((k + 1) % V.length) 0) ∧
      (∀ k < V.length,
        edgeSeg V k ∩ edgeSeg V ((k + 1) % V.length) ⊆ {V.getD ((k + 1) % V.length) 0}) ∧
      (∀ k₁ < V.length, ∀ k₂ < V.length,
        k₁ ≠ k₂ → (k₁ + 1) % V.length ≠ k₂ → (k₂ + 1) % V.length ≠ k₁ →
        Disjoint (edgeSeg V k₁) (edgeSeg V k₂)) := by
    intro V
    constructor
    · rintro ⟨h3, hNe, hAdj, hDisj⟩
      refine ⟨h3, ?_, ?_, ?_⟩
      · intro k hk
        have h := hNe ⟨k, hk⟩
        rwa [hGetElem_eq_getD V k hk,
          hGetElem_eq_getD V ((k + 1) % V.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hk))] at h
      · intro k hk
        have h := hAdj ⟨k, hk⟩
        rwa [hGetElem_eq_getD V k hk,
          hGetElem_eq_getD V ((k + 1) % V.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hk)),
          hGetElem_eq_getD V ((k + 2) % V.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hk)),
          hEdgeSeg_succ V k] at h
      · intro k₁ hk₁ k₂ hk₂ h12 h1s h2s
        have h := hDisj ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ h12 h1s h2s
        rwa [hGetElem_eq_getD V k₁ hk₁,
          hGetElem_eq_getD V ((k₁ + 1) % V.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁)),
          hGetElem_eq_getD V k₂ hk₂,
          hGetElem_eq_getD V ((k₂ + 1) % V.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂))] at h
    · rintro ⟨h3, hNe, hAdj, hDisj⟩
      refine ⟨h3, ?_, ?_, ?_⟩
      · intro i
        rw [hGetElem_eq_getD V i.val i.isLt,
          hGetElem_eq_getD V ((i.val + 1) % V.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))]
        exact hNe i.val i.isLt
      · intro i
        rw [hGetElem_eq_getD V i.val i.isLt,
          hGetElem_eq_getD V ((i.val + 1) % V.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)),
          hGetElem_eq_getD V ((i.val + 2) % V.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)),
          hEdgeSeg_succ V i.val]
        exact hAdj i.val i.isLt
      · intro i j h12 h1s h2s
        rw [hGetElem_eq_getD V i.val i.isLt,
          hGetElem_eq_getD V ((i.val + 1) % V.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)),
          hGetElem_eq_getD V j.val j.isLt,
          hGetElem_eq_getD V ((j.val + 1) % V.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))]
        exact hDisj i.val i.isLt j.val j.isLt h12 h1s h2s

  let rotIdx : List R3 → List R3 → ℕ → ℕ :=
    fun X Y k => (k + Y.length) % (X.length + Y.length)

  have hRot_lt : ∀ (X Y : List R3) (k : ℕ),
      0 < X.length + Y.length → rotIdx X Y k < Y.length + X.length := by
    intro X Y k hpos
    dsimp only [rotIdx]
    have hlt := Nat.mod_lt (k + Y.length) hpos
    omega

  have hGetD_rot : ∀ (X Y : List R3) (k : ℕ),
      k < X.length + Y.length →
      (Y ++ X).getD (rotIdx X Y k) 0 = (X ++ Y).getD k 0 := by
    intro X Y k hk
    by_cases hkX : k < X.length
    · have hrot : rotIdx X Y k = k + Y.length := by
        dsimp only [rotIdx]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hrot, hGetD_append_left X Y k hkX,
        hGetD_append_right Y X (k + Y.length) (by omega) (by omega)]
      have hsub : k + Y.length - Y.length = k := by omega
      rw [hsub]
    · have hrot : rotIdx X Y k = k - X.length := by
        dsimp only [rotIdx]
        have heq : k + Y.length = (k - X.length) + (X.length + Y.length) := by omega
        rw [heq, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hrot, hGetD_append_right X Y k (by omega) hk,
        hGetD_append_left Y X (k - X.length) (by omega)]

  have hRot_succ : ∀ (X Y : List R3) (k : ℕ),
      (rotIdx X Y k + 1) % (Y.length + X.length) =
        rotIdx X Y ((k + 1) % (X.length + Y.length)) := by
    intro X Y k
    dsimp only [rotIdx]
    have hcomm : Y.length + X.length = X.length + Y.length := Nat.add_comm _ _
    rw [hcomm, Nat.mod_add_mod, Nat.mod_add_mod]
    have hadd : k + Y.length + 1 = k + 1 + Y.length := by omega
    rw [hadd]

  have hEdgeSeg_rot : ∀ (X Y : List R3) (k : ℕ),
      k < X.length + Y.length →
      edgeSeg (Y ++ X) (rotIdx X Y k) = edgeSeg (X ++ Y) k := by
    intro X Y k hk
    have hpos : 0 < X.length + Y.length := by omega
    have hk_succ : (k + 1) % (X.length + Y.length) < X.length + Y.length :=
      Nat.mod_lt _ hpos
    dsimp only [edgeSeg]
    simp only [List.length_append]
    rw [hRot_succ X Y k, hGetD_rot X Y k hk, hGetD_rot X Y _ hk_succ]

  have hRot_inv : ∀ (X Y : List R3) (k : ℕ),
      k < X.length + Y.length → rotIdx Y X (rotIdx X Y k) = k := by
    intro X Y k hk
    dsimp only [rotIdx]
    have hcomm : Y.length + X.length = X.length + Y.length := Nat.add_comm _ _
    rw [hcomm, Nat.mod_add_mod]
    have heq : k + Y.length + X.length = k + (X.length + Y.length) := by omega
    rw [heq, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hk

  have hEdgeUnion_append_sub : ∀ (X Y : List R3),
      plEdgeUnion (X ++ Y) ⊆ plEdgeUnion (Y ++ X) := by
    intro X Y
    rw [hEdgeUnion_eq (X ++ Y), hEdgeUnion_eq (Y ++ X)]
    refine Set.iUnion_subset (fun i => ?_)
    have hi : i.val < X.length + Y.length := by simpa [List.length_append] using i.isLt
    have hpos : 0 < X.length + Y.length := by omega
    have hj_lt : rotIdx X Y i.val < (Y ++ X).length := by
      simpa [List.length_append] using hRot_lt X Y i.val hpos
    rw [← hEdgeSeg_rot X Y i.val hi]
    exact Set.subset_iUnion (fun j : Fin (Y ++ X).length => edgeSeg (Y ++ X) j.val)
      ⟨rotIdx X Y i.val, hj_lt⟩

  have hPolyImage_append_comm : ∀ (X Y : List R3),
      3 ≤ (X ++ Y).length → plPolyImage (X ++ Y) = plPolyImage (Y ++ X) := by
    intro X Y h3
    have h3' : 3 ≤ (Y ++ X).length := by
      simp only [List.length_append] at h3 ⊢; omega
    rw [hImgEq (X ++ Y) h3, hImgEq (Y ++ X) h3']
    exact Set.Subset.antisymm (hEdgeUnion_append_sub X Y) (hEdgeUnion_append_sub Y X)

  have hSimp_append_comm : ∀ (X Y : List R3),
      IsSimplePoly (X ++ Y) → IsSimplePoly (Y ++ X) := by
    intro X Y hSimp
    rw [hSimpIff] at hSimp ⊢
    rw [hSegSimple_iff] at hSimp ⊢
    rcases hSimp with ⟨h3, hNe, hAdj, hDisj⟩
    have hlen_eq : (Y ++ X).length = X.length + Y.length := by
      simp only [List.length_append]; omega
    have hlen_XY : (X ++ Y).length = X.length + Y.length := List.length_append
    have hpos : 0 < Y.length + X.length := by omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i hi
      rw [hlen_eq] at hi ⊢
      let k := rotIdx Y X i
      have hk : k < X.length + Y.length := hRot_lt Y X i hpos
      have hik : rotIdx X Y k = i := hRot_inv Y X i (by omega)
      have hsucc : (i + 1) % (X.length + Y.length) =
          rotIdx X Y ((k + 1) % (X.length + Y.length)) := by
        have h := hRot_succ X Y k
        have hc : Y.length + X.length = X.length + Y.length := by omega
        rwa [hc, hik] at h
      have hk_succ : (k + 1) % (X.length + Y.length) < X.length + Y.length :=
        Nat.mod_lt _ (by omega)
      rw [← hik, hGetD_rot X Y k hk, hik, hsucc, hGetD_rot X Y _ hk_succ]
      simpa [hlen_XY] using hNe k (by omega)
    · intro i hi
      let k := rotIdx Y X i
      have hk : k < X.length + Y.length := hRot_lt Y X i hpos
      have hik : rotIdx X Y k = i := hRot_inv Y X i (by simpa [List.length_append] using hi)
      have hsucc : (i + 1) % (Y ++ X).length =
          rotIdx X Y ((k + 1) % (X.length + Y.length)) := by
        simpa [List.length_append, hik] using hRot_succ X Y k
      have hk_succ : (k + 1) % (X.length + Y.length) < X.length + Y.length :=
        Nat.mod_lt _ (by omega)
      rw [← hik, hEdgeSeg_rot X Y k hk, hik, hsucc,
        hEdgeSeg_rot X Y _ hk_succ, hGetD_rot X Y _ hk_succ]
      simpa [hlen_XY] using hAdj k (by omega)
    · intro i₁ hi₁ i₂ hi₂ h12 h1s h2s
      let k₁ := rotIdx Y X i₁
      let k₂ := rotIdx Y X i₂
      have hk₁ : k₁ < X.length + Y.length := hRot_lt Y X i₁ hpos
      have hk₂ : k₂ < X.length + Y.length := hRot_lt Y X i₂ hpos
      have hik₁ : rotIdx X Y k₁ = i₁ := hRot_inv Y X i₁ (by simpa [List.length_append] using hi₁)
      have hik₂ : rotIdx X Y k₂ = i₂ := hRot_inv Y X i₂ (by simpa [List.length_append] using hi₂)
      have hk12 : k₁ ≠ k₂ := fun heq => h12 (by rw [← hik₁, ← hik₂, heq])
      have hk1s : (k₁ + 1) % (X ++ Y).length ≠ k₂ := by
        intro heq
        apply h1s
        have hs := hRot_succ X Y k₁
        simp only [List.length_append] at heq ⊢
        rw [hik₁] at hs
        rw [hs, heq, hik₂]
      have hk2s : (k₂ + 1) % (X ++ Y).length ≠ k₁ := by
        intro heq
        apply h2s
        have hs := hRot_succ X Y k₂
        simp only [List.length_append] at heq ⊢
        rw [hik₂] at hs
        rw [hs, heq, hik₁]
      rw [← hik₁, ← hik₂, hEdgeSeg_rot X Y k₁ hk₁, hEdgeSeg_rot X Y k₂ hk₂]
      exact hDisj k₁ (by simpa [hlen_XY] using hk₁) k₂ (by simpa [hlen_XY] using hk₂)
        hk12 hk1s hk2s

  have hEmb_set0_append_comm : ∀ (polys : List (List R3)) (X Y : List R3),
      0 < polys.length →
      IsEmbeddedPolygonalLink (polys.set 0 (X ++ Y)) →
      IsEmbeddedPolygonalLink (polys.set 0 (Y ++ X)) := by
    intro polys X Y h0 hEmbXY
    rcases hEmbXY with ⟨h1, hAllSimp, hPairDisj⟩
    have h0_XY : 0 < (polys.set 0 (X ++ Y)).length := by simpa using h0
    have hSimp_XY : IsSimplePoly (X ++ Y) := by
      have hmem : (polys.set 0 (X ++ Y))[0]'h0_XY ∈ polys.set 0 (X ++ Y) :=
        List.getElem_mem h0_XY
      rw [List.getElem_set_self h0_XY] at hmem
      exact hAllSimp (X ++ Y) hmem
    have hImg_comm : plPolyImage (Y ++ X) = plPolyImage (X ++ Y) :=
      (hPolyImage_append_comm X Y hSimp_XY.1).symm
    refine ⟨by simpa using h1, ?_, ?_⟩
    · intro Q hQ
      rw [List.mem_iff_getElem] at hQ
      rcases hQ with ⟨k, hk, rfl⟩
      by_cases hk0 : k = 0
      · subst hk0
        rw [List.getElem_set_self hk]
        exact hSimp_append_comm X Y hSimp_XY
      · have hk_p : k < polys.length := by simpa using hk
        have hk_xy : k < (polys.set 0 (X ++ Y)).length := by simpa using hk
        rw [List.getElem_set_of_ne (Ne.symm hk0) (Y ++ X) hk]
        have hmem : (polys.set 0 (X ++ Y))[k]'hk_xy ∈ polys.set 0 (X ++ Y) :=
          List.getElem_mem hk_xy
        rw [List.getElem_set_of_ne (Ne.symm hk0) (X ++ Y) hk_xy] at hmem
        exact hAllSimp _ hmem
    · intro i j hij
      have hi_xy : i.val < (polys.set 0 (X ++ Y)).length := by simpa using i.isLt
      have hj_xy : j.val < (polys.set 0 (X ++ Y)).length := by simpa using j.isLt
      have hij_xy : (⟨i.val, hi_xy⟩ : Fin (polys.set 0 (X ++ Y)).length) ≠ ⟨j.val, hj_xy⟩ :=
        fun h => hij (Fin.ext (congrArg (fun x => x.val) h))
      have hD := hPairDisj ⟨i.val, hi_xy⟩ ⟨j.val, hj_xy⟩ hij_xy
      have hEqIdx : ∀ (r : ℕ) (hr1 : r < (polys.set 0 (Y ++ X)).length)
          (hr2 : r < (polys.set 0 (X ++ Y)).length),
          plPolyImage ((polys.set 0 (Y ++ X))[r]'hr1) =
            plPolyImage ((polys.set 0 (X ++ Y))[r]'hr2) := by
        intro r hr1 hr2
        by_cases hr0 : r = 0
        · subst hr0
          rw [List.getElem_set_self hr1, List.getElem_set_self hr2, hImg_comm]
        · rw [List.getElem_set_of_ne (Ne.symm hr0) (Y ++ X) hr1,
            List.getElem_set_of_ne (Ne.symm hr0) (X ++ Y) hr2]
      rw [hEqIdx i.val i.isLt hi_xy, hEqIdx j.val j.isLt hj_xy]
      exact hD

  
  have hConj2 : ∀ (polys : List (List R3)) (h0 : 0 < polys.length)
      (L₁ : List R3) (A B C N_vec : R3) (L₂ : List R3),
      IsEmbeddedPolygonalLink polys →
      polys[0]'h0 = L₁ ++ [A, C] ++ L₂ →
      inner ℝ N_vec (C - A) = 0 →
      inner ℝ N_vec (B - A) ≠ 0 →
      (∀ k : Fin (polys[0]'h0).length,
        k.val ≠ L₁.length →
        let P := polys[0]'h0
        let U := P[k.val]'k.isLt
        let W := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        if k.val = (L₁.length + P.length - 1) % P.length then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {A}
        else if k.val = (L₁.length + 1) % P.length then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {C}
        else
          Disjoint (segment ℝ U W) (convexHull ℝ ({A, B, C} : Set R3))) →
      (∀ j : Fin polys.length, j.val ≠ 0 →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
      IsEmbeddedPolygonalLink (polys.set 0 (L₁ ++ [A, B, C] ++ L₂)) ∧
        ElementaryLinkStep polys (polys.set 0 (L₁ ++ [A, B, C] ++ L₂)) := by
    intro polys h0 L₁ A B C N_vec L₂ hEmb hP0 hNCA hNBA hEdges hOther
    let P₁ := L₁ ++ [A, C] ++ L₂
    let P₂ := L₁ ++ [A, B, C] ++ L₂
    have hP₁_mem : P₁ ∈ polys := by
      dsimp only [P₁]; rw [← hP0]; exact List.getElem_mem h0
    have hSimp₁ : IsSimplePoly P₁ := hEmb.2.1 P₁ hP₁_mem
    have h3_P₁ : 3 ≤ P₁.length := hSimp₁.1
    have hP₁_len : P₁.length = L₁.length + 2 + L₂.length := by
      simp only [P₁, List.length_append, List.length_cons, List.length_nil]
    have hP₁_A : P₁.getD L₁.length 0 = A := by
      dsimp only [P₁]
      rw [hGetD_append_left (L₁ ++ [A, C]) L₂ L₁.length (by simp),
        hGetD_append_right L₁ [A, C] L₁.length le_rfl (by simp)]
      simp
    have hP₁_C : P₁.getD (L₁.length + 1) 0 = C := by
      dsimp only [P₁]
      rw [hGetD_append_left (L₁ ++ [A, C]) L₂ (L₁.length + 1) (by simp),
        hGetD_append_right L₁ [A, C] (L₁.length + 1) (by omega) (by simp)]
      have hsub : L₁.length + 1 - L₁.length = 1 := by omega
      rw [hsub]; rfl
    have hEdge_AC : edgeSeg P₁ L₁.length = segment ℝ A C := by
      dsimp only [edgeSeg]
      have hmod : (L₁.length + 1) % P₁.length = L₁.length + 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod, hP₁_A, hP₁_C]
    have hAC_hull : segment ℝ A C ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
      segment_subset_convexHull (by simp) (by simp)
    have hClr_P₁ : plPolyImage P₁ ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C := by
      rw [hImgEq P₁ h3_P₁, hEdgeUnion_eq P₁]
      apply Set.Subset.antisymm
      · rintro x ⟨hx₁, hx₂⟩
        rw [Set.mem_iUnion] at hx₁
        rcases hx₁ with ⟨i, hxi⟩
        by_cases hi : i.val = L₁.length
        · rwa [hi, hEdge_AC] at hxi
        · have hi0 : i.val < (polys[0]'h0).length := by rw [hP0]; exact i.isLt
          have hE := hEdges ⟨i.val, hi0⟩ hi
          dsimp only at hE
          have hSegEq : segment ℝ ((polys[0]'h0)[i.val]'hi0)
              ((polys[0]'h0)[(i.val + 1) % (polys[0]'h0).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi0))) =
              edgeSeg P₁ i.val := by
            rw [hGetElem_eq_getD (polys[0]'h0) i.val hi0,
              hGetElem_eq_getD (polys[0]'h0) _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hi0)), hP0]
          rw [hSegEq] at hE
          split_ifs at hE
          · have hxA : x = A := hE ⟨hxi, hx₂⟩
            rw [hxA]; exact left_mem_segment ℝ A C
          · have hxC : x = C := hE ⟨hxi, hx₂⟩
            rw [hxC]; exact right_mem_segment ℝ A C
          · exact False.elim (Set.disjoint_left.mp hE hxi hx₂)
      · intro x hx
        refine ⟨Set.mem_iUnion.mpr ⟨⟨L₁.length, by omega⟩, ?_⟩, hAC_hull hx⟩
        rwa [hEdge_AC]
    let M := L₂ ++ L₁
    have hM_len : 1 ≤ M.length := by
      simp only [M, List.length_append]; omega
    have hSetSelf : polys.set 0 P₁ = polys := by
      apply List.ext_getElem (by simp)
      intro k hk₁ hk₂
      by_cases hk0 : k = 0
      · subst hk0; rw [List.getElem_set_self hk₁, hP0]
      · exact List.getElem_set_of_ne (Ne.symm hk0) P₁ hk₁
    have hEmb_rot : IsEmbeddedPolygonalLink (polys.set 0 (M ++ [A, C])) := by
      have h1 : IsEmbeddedPolygonalLink (polys.set 0 ((L₁ ++ [A, C]) ++ L₂)) := by
        change IsEmbeddedPolygonalLink (polys.set 0 P₁)
        rwa [hSetSelf]
      have h2 := hEmb_set0_append_comm polys (L₁ ++ [A, C]) L₂ h0 h1
      have hassoc : L₂ ++ (L₁ ++ [A, C]) = M ++ [A, C] :=
        (List.append_assoc L₂ L₁ [A, C]).symm
      rwa [hassoc] at h2
    let polys_rot := polys.set 0 (M ++ [A, C])
    let i₀ : Fin polys_rot.length := ⟨0, by simpa [polys_rot] using h0⟩
    have hi₀_eq : polys_rot[i₀.val]'i₀.isLt = M ++ [A, C] :=
      List.getElem_set_self i₀.isLt
    have hImg_rot : plPolyImage (M ++ [A, C]) = plPolyImage P₁ := by
      have hassoc : M ++ [A, C] = L₂ ++ (L₁ ++ [A, C]) := List.append_assoc L₂ L₁ [A, C]
      rw [hassoc]
      exact (hPolyImage_append_comm (L₁ ++ [A, C]) L₂ h3_P₁).symm
    have hClr_rot : plPolyImage (polys_rot[i₀.val]'i₀.isLt) ∩
        convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C := by
      rw [hi₀_eq, hImg_rot]; exact hClr_P₁
    have hOther_rot : ∀ j : Fin polys_rot.length, j ≠ i₀ →
        Disjoint (plPolyImage (polys_rot[j.val]'j.isLt))
          (convexHull ℝ ({A, B, C} : Set R3)) := by
      intro j hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have hj_p : j.val < polys.length := by simpa [polys_rot] using j.isLt
      rw [List.getElem_set_of_ne (Ne.symm hj0) (M ++ [A, C]) j.isLt]
      exact hOther ⟨j.val, hj_p⟩ hj0
    have hEmb_exp_rot : IsEmbeddedPolygonalLink (polys_rot.set 0 (M ++ [A, B, C])) :=
      hTailExp polys_rot i₀ M A B C N_vec hEmb_rot hM_len hi₀_eq hNCA hNBA hClr_rot hOther_rot
    have hEmb₂ : IsEmbeddedPolygonalLink (polys.set 0 P₂) := by
      have hset : polys_rot.set 0 (M ++ [A, B, C]) =
          polys.set 0 (L₂ ++ (L₁ ++ [A, B, C])) := by
        dsimp only [polys_rot]
        rw [List.set_set, List.append_assoc L₂ L₁ [A, B, C]]
      rw [hset] at hEmb_exp_rot
      exact hEmb_set0_append_comm polys L₂ (L₁ ++ [A, B, C]) h0 hEmb_exp_rot
    refine ⟨hEmb₂, hEmb, hEmb₂, List.length_set.symm, ⟨0, h0⟩, ?_, ?_⟩
    · intro j hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      exact (List.getElem_set_of_ne (Ne.symm hj0) P₂ _).symm
    · right; right; left
      refine ⟨L₁, A, B, C, L₂, hP0, List.getElem_set_self _, ?_, ?_⟩
      · rw [hP0]; exact hClr_P₁
      · intro j hj
        exact hOther j (fun h => hj (Fin.ext h))

  
  have hConj1 : ∀ (polys : List (List R3)) (h0 : 0 < polys.length)
      (L₁ : List R3) (A B C : R3) (L₂ : List R3),
      IsEmbeddedPolygonalLink polys →
      polys[0]'h0 = L₁ ++ [A, B, C] ++ L₂ →
      1 ≤ L₁.length + L₂.length →
      A ≠ C →
      (∀ k : Fin (polys[0]'h0).length,
        k.val ≠ L₁.length → k.val ≠ L₁.length + 1 →
        let P := polys[0]'h0
        let U := P[k.val]'k.isLt
        let W := P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        if k.val = (L₁.length + P.length - 1) % P.length then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {A}
        else if k.val = L₁.length + 2 then
          segment ℝ U W ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {C}
        else
          Disjoint (segment ℝ U W) (convexHull ℝ ({A, B, C} : Set R3))) →
      (∀ j : Fin polys.length, j.val ≠ 0 →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
      IsEmbeddedPolygonalLink (polys.set 0 (L₁ ++ [A, C] ++ L₂)) ∧
        ElementaryLinkStep polys (polys.set 0 (L₁ ++ [A, C] ++ L₂)) := by
    intro polys h0 L₁ A B C L₂ hEmb hP0 hLen hAC hEdges hOther
    let a := L₁.length
    let b := L₂.length
    let P₁ := L₁ ++ [A, C] ++ L₂
    let P₂ := L₁ ++ [A, B, C] ++ L₂
    have hn₁ : P₁.length = a + 2 + b := by
      simp only [P₁, a, b, List.length_append, List.length_cons, List.length_nil]
    have hn₂ : P₂.length = a + 3 + b := by
      simp only [P₂, a, b, List.length_append, List.length_cons, List.length_nil]
    have h3_P₁ : 3 ≤ P₁.length := by omega
    have h4_P₂ : 4 ≤ P₂.length := by omega
    have hP₂_mem : P₂ ∈ polys := by
      dsimp only [P₂]; rw [← hP0]; exact List.getElem_mem h0
    have hSeg₂ : SegmentSimple P₂ :=
      (hSimpIff P₂).mp (hEmb.2.1 P₂ hP₂_mem)
    rcases (hSegSimple_iff P₂).mp hSeg₂ with ⟨_, hNe₂, hAdj₂, hDisj₂⟩

    let liftIdx : ℕ → ℕ := fun idx => if idx ≤ a then idx else idx + 1
    have hLift_strict : ∀ {x y : ℕ}, x < y → liftIdx x < liftIdx y := by
      intro x y hxy; dsimp only [liftIdx]; split_ifs <;> omega
    have hLift_inj : ∀ {x y : ℕ}, liftIdx x = liftIdx y ↔ x = y := by
      intro x y
      constructor
      · intro heq
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · exact absurd heq (ne_of_lt (hLift_strict hlt))
        · rfl
        · exact absurd heq (ne_of_gt (hLift_strict hgt))
      · intro h; rw [h]
    have hLift_lt : ∀ {idx : ℕ}, idx < P₁.length → liftIdx idx < P₂.length := by
      intro idx hidx; dsimp only [liftIdx]; split_ifs <;> omega
    have hLift_ne_ear : ∀ {r : ℕ}, r ≠ a → liftIdx r ≠ a ∧ liftIdx r ≠ a + 1 := by
      intro r hr; dsimp only [liftIdx]; split_ifs <;> omega

    have hGetD_lift : ∀ idx < P₁.length, P₁.getD idx 0 = P₂.getD (liftIdx idx) 0 := by
      intro idx hidx
      by_cases hlt : idx < a
      · have hl : liftIdx idx = idx := if_pos (le_of_lt hlt)
        rw [hl]
        dsimp only [P₁, P₂]
        rw [hGetD_append_left (L₁ ++ [A, C]) L₂ idx (by simp; omega),
          hGetD_append_left L₁ [A, C] idx hlt,
          hGetD_append_left (L₁ ++ [A, B, C]) L₂ idx (by simp; omega),
          hGetD_append_left L₁ [A, B, C] idx hlt]
      · by_cases heq_a : idx = a
        · subst heq_a
          have hl : liftIdx a = a := if_pos le_rfl
          rw [hl]
          dsimp only [P₁, P₂]
          rw [hGetD_append_left (L₁ ++ [A, C]) L₂ a (by simp [a]),
             hGetD_append_right L₁ [A, C] a le_rfl (by simp [a]),
            hGetD_append_left (L₁ ++ [A, B, C]) L₂ a (by simp [a]),
            hGetD_append_right L₁ [A, B, C] a le_rfl (by simp [a])]
          simp [a]
        · by_cases heq_a1 : idx = a + 1
          · subst heq_a1
            have hl : liftIdx (a + 1) = a + 2 := if_neg (by omega)
            rw [hl]
            dsimp only [P₁, P₂]
            rw [hGetD_append_left (L₁ ++ [A, C]) L₂ (a + 1) (by simp [a]),
              hGetD_append_right L₁ [A, C] (a + 1) (by omega) (by simp [a]),
              hGetD_append_left (L₁ ++ [A, B, C]) L₂ (a + 2) (by simp [a]),
              hGetD_append_right L₁ [A, B, C] (a + 2) (by omega) (by simp [a])]
            have hs1 : a + 1 - L₁.length = 1 := by omega
            have hs2 : a + 2 - L₁.length = 2 := by omega
            rw [hs1, hs2]; rfl
          · have hl : liftIdx idx = idx + 1 := if_neg (by omega)
            rw [hl]
            dsimp only [P₁, P₂]
            rw [hGetD_append_right (L₁ ++ [A, C]) L₂ idx (by simp; omega)
                (by simp [a, b] at hn₁ ⊢; omega),
              hGetD_append_right (L₁ ++ [A, B, C]) L₂ (idx + 1) (by simp; omega)
                (by simp [a, b] at hn₁ ⊢; omega)]
            have hsub : idx - (L₁ ++ [A, C]).length = idx + 1 - (L₁ ++ [A, B, C]).length := by
              simp only [List.length_append, List.length_cons, List.length_nil]; omega
            rw [hsub]

    have hP₁_A : P₁.getD a 0 = A := by
      dsimp only [P₁]
      rw [hGetD_append_left (L₁ ++ [A, C]) L₂ a (by simp [a]),
        hGetD_append_right L₁ [A, C] a le_rfl (by simp [a])]
      simp [a]
    have hP₁_C : P₁.getD (a + 1) 0 = C := by
      dsimp only [P₁]
      rw [hGetD_append_left (L₁ ++ [A, C]) L₂ (a + 1) (by simp [a]),
        hGetD_append_right L₁ [A, C] (a + 1) (by omega) (by simp [a])]
      have hs1 : a + 1 - L₁.length = 1 := by omega
      rw [hs1]; rfl
    have hEdge_P₁_a : edgeSeg P₁ a = segment ℝ A C := by
      dsimp only [edgeSeg]
      rw [Nat.mod_eq_of_lt (by omega : a + 1 < P₁.length), hP₁_A, hP₁_C]
    have hAC_hull : segment ℝ A C ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
      segment_subset_convexHull (by simp) (by simp)

    have hLift_mod_succ : ∀ r < P₁.length, r ≠ a →
        (liftIdx r + 1) % P₂.length = liftIdx ((r + 1) % P₁.length) := by
      intro r hr hr_ne
      by_cases hr_lt : r < a
      · have hl1 : liftIdx r = r := if_pos (le_of_lt hr_lt)
        have hm1 : (r + 1) % P₁.length = r + 1 := Nat.mod_eq_of_lt (by omega)
        have hl2 : liftIdx (r + 1) = r + 1 := if_pos (by omega)
        rw [hl1, hm1, hl2, Nat.mod_eq_of_lt (by omega)]
      · have hl1 : liftIdx r = r + 1 := if_neg (by omega)
        by_cases hr_end : r + 1 < P₁.length
        · have hm1 : (r + 1) % P₁.length = r + 1 := Nat.mod_eq_of_lt hr_end
          have hl2 : liftIdx (r + 1) = r + 2 := if_neg (by omega)
          rw [hl1, hm1, hl2, Nat.mod_eq_of_lt (by omega)]
        · have hr_eq : r + 1 = P₁.length := by omega
          have hr2_eq : P₁.length + 1 = P₂.length := by omega
          have hl0 : liftIdx 0 = 0 := if_pos (Nat.zero_le a)
          rw [hl1, hr_eq, Nat.mod_self, hl0, hr2_eq, Nat.mod_self]

    have hEdgeSeg_lift : ∀ r < P₁.length, r ≠ a →
        edgeSeg P₁ r = edgeSeg P₂ (liftIdx r) := by
      intro r hr hr_ne
      have hr_succ : (r + 1) % P₁.length < P₁.length := Nat.mod_lt _ (by omega)
      dsimp only [edgeSeg]
      rw [hGetD_lift r hr, hGetD_lift _ hr_succ, ← hLift_mod_succ r hr hr_ne]

    let r_prev := (a + P₁.length - 1) % P₁.length
    let k_prev := (a + P₂.length - 1) % P₂.length
    have hr_prev_props :
        r_prev < P₁.length ∧ r_prev ≠ a ∧ liftIdx r_prev = k_prev ∧
        (r_prev + 1) % P₁.length = a ∧ k_prev ≠ a + 2 := by
      dsimp only [r_prev, k_prev, liftIdx]
      by_cases ha0 : a = 0
      · have hm1 : (a + P₁.length - 1) % P₁.length = P₁.length - 1 := by
          rw [ha0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hm2 : (a + P₂.length - 1) % P₂.length = P₂.length - 1 := by
          rw [ha0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2]
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · rw [if_neg (by omega)]; omega
        · have hs : P₁.length - 1 + 1 = P₁.length := by omega
          rw [hs, Nat.mod_self]; omega
      · have hm1 : (a + P₁.length - 1) % P₁.length = a - 1 := by
          have heq : a + P₁.length - 1 = (a - 1) + P₁.length := by omega
          rw [heq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        have hm2 : (a + P₂.length - 1) % P₂.length = a - 1 := by
          have heq : a + P₂.length - 1 = (a - 1) + P₂.length := by omega
          rw [heq, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2]
        refine ⟨by omega, by omega, if_pos (by omega), ?_, by omega⟩
        have hs : a - 1 + 1 = a := by omega
        rw [hs]; exact Nat.mod_eq_of_lt (by omega)
    rcases hr_prev_props with ⟨hr_prev_lt, hr_prev_ne, hLift_r_prev, hr_prev_succ, hk_prev_ne_a2⟩

    have hEdges_P₂ : ∀ k < P₂.length, k ≠ a → k ≠ a + 1 →
        if k = k_prev then
          edgeSeg P₂ k ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {A}
        else if k = a + 2 then
          edgeSeg P₂ k ∩ convexHull ℝ ({A, B, C} : Set R3) ⊆ {C}
        else
          Disjoint (edgeSeg P₂ k) (convexHull ℝ ({A, B, C} : Set R3)) := by
      intro k hk hka hka1
      have hk0 : k < (polys[0]'h0).length := by rw [hP0]; exact hk
      have hE := hEdges ⟨k, hk0⟩ hka hka1
      dsimp only at hE
      have hk_val : (⟨k, hk0⟩ : Fin (polys[0]'h0).length).val = k := rfl
      have hSegEq : segment ℝ ((polys[0]'h0)[k]'hk0)
          ((polys[0]'h0)[(k + 1) % (polys[0]'h0).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk0))) =
          edgeSeg P₂ k := by
        rw [hGetElem_eq_getD (polys[0]'h0) k hk0,
          hGetElem_eq_getD (polys[0]'h0) _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hk0)), hP0]
      have hLenEq : (polys[0]'h0).length = P₂.length := by rw [hP0]
      rw [hSegEq] at hE
      simp only [hLenEq, a, k_prev] at hE ⊢
      exact hE

    have hClr_P₁ : plPolyImage P₁ ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C := by
      rw [hImgEq P₁ h3_P₁, hEdgeUnion_eq P₁]
      apply Set.Subset.antisymm
      · rintro x ⟨hx₁, hx₂⟩
        rw [Set.mem_iUnion] at hx₁
        rcases hx₁ with ⟨i, hxi⟩
        by_cases hi : i.val = a
        · rwa [hi, hEdge_P₁_a] at hxi
        · obtain ⟨hne1, hne2⟩ := hLift_ne_ear hi
          have hE := hEdges_P₂ (liftIdx i.val) (hLift_lt i.isLt) hne1 hne2
          rw [hEdgeSeg_lift i.val i.isLt hi] at hxi
          split_ifs at hE
          · have hxA : x = A := hE ⟨hxi, hx₂⟩
            rw [hxA]; exact left_mem_segment ℝ A C
          · have hxC : x = C := hE ⟨hxi, hx₂⟩
            rw [hxC]; exact right_mem_segment ℝ A C
          · exact False.elim (Set.disjoint_left.mp hE hxi hx₂)
      · intro x hx
        refine ⟨Set.mem_iUnion.mpr ⟨⟨a, by omega⟩, ?_⟩, hAC_hull hx⟩
        rwa [hEdge_P₁_a]

    have hDisj_ear_other : ∀ r < P₁.length, r ≠ a → r ≠ a + 1 → r ≠ r_prev →
        Disjoint (edgeSeg P₁ a) (edgeSeg P₁ r) := by
      intro r hr hra hra1 hrr
      obtain ⟨hne1, hne2⟩ := hLift_ne_ear hra
      have hE := hEdges_P₂ (liftIdx r) (hLift_lt hr) hne1 hne2
      have hne_prev : liftIdx r ≠ k_prev := by
        rw [← hLift_r_prev]; exact fun h => hrr (hLift_inj.mp h)
      have hLift_a1 : liftIdx (a + 1) = a + 2 := if_neg (by omega)
      have hne_a2 : liftIdx r ≠ a + 2 := by
        rw [← hLift_a1]; exact fun h => hra1 (hLift_inj.mp h)
      rw [if_neg hne_prev, if_neg hne_a2] at hE
      rw [hEdge_P₁_a, hEdgeSeg_lift r hr hra]
      exact (hE.mono_right hAC_hull).symm

    have hSeg₁ : SegmentSimple P₁ := by
      rw [hSegSimple_iff]
      refine ⟨h3_P₁, ?_, ?_, ?_⟩
      · intro k hk
        by_cases hka : k = a
        · subst hka
          rw [Nat.mod_eq_of_lt (by omega : a + 1 < P₁.length), hP₁_A, hP₁_C]
          exact hAC
        · have hk_succ : (k + 1) % P₁.length < P₁.length := Nat.mod_lt _ (by omega)
          rw [hGetD_lift k hk, hGetD_lift _ hk_succ, ← hLift_mod_succ k hk hka]
          exact hNe₂ (liftIdx k) (hLift_lt hk)
      · intro k hk
        by_cases hk_prev : k = r_prev
        · subst hk_prev
          rw [hr_prev_succ, hP₁_A, hEdgeSeg_lift r_prev hr_prev_lt hr_prev_ne,
            hLift_r_prev, hEdge_P₁_a]
          obtain ⟨hne1, hne2⟩ := hLift_ne_ear hr_prev_ne
          rw [hLift_r_prev] at hne1 hne2
          have hE := hEdges_P₂ k_prev (by rw [← hLift_r_prev]; exact hLift_lt hr_prev_lt) hne1 hne2
          rw [if_pos rfl] at hE
          intro x ⟨hx₁, hx₂⟩
          exact hE ⟨hx₁, hAC_hull hx₂⟩
        · by_cases hka : k = a
          · subst hka
            have hm1 : (a + 1) % P₁.length = a + 1 := Nat.mod_eq_of_lt (by omega)
            have hl_a1 : liftIdx (a + 1) = a + 2 := if_neg (by omega)
            rw [hm1, hP₁_C, hEdge_P₁_a,
              hEdgeSeg_lift (a + 1) (by omega) (by omega), hl_a1]
            have hE := hEdges_P₂ (a + 2) (by omega) (by omega) (by omega)
            rw [if_neg (Ne.symm hk_prev_ne_a2), if_pos rfl] at hE
            intro x ⟨hx₁, hx₂⟩
            exact hE ⟨hx₂, hAC_hull hx₁⟩
          · have hk_succ_lt : (k + 1) % P₁.length < P₁.length := Nat.mod_lt _ (by omega)
            have hk_succ_ne : (k + 1) % P₁.length ≠ a := by
              intro heq
              rw [← hr_prev_succ] at heq
              exact hk_prev (hMod_succ_inj hk hr_prev_lt heq)
            rw [hEdgeSeg_lift k hk hka,
              hEdgeSeg_lift _ hk_succ_lt hk_succ_ne,
              hGetD_lift _ hk_succ_lt,
              ← hLift_mod_succ k hk hka]
            exact hAdj₂ (liftIdx k) (hLift_lt hk)
      · intro k₁ hk₁ k₂ hk₂ h12 h1s h2s
        by_cases hk₁_a : k₁ = a
        · subst hk₁_a
          have hm1 : (a + 1) % P₁.length = a + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm1] at h1s
          have hk₂_prev : k₂ ≠ r_prev := by
            intro heq; subst heq; exact h2s hr_prev_succ
          exact hDisj_ear_other k₂ hk₂ (Ne.symm h12) (Ne.symm h1s) hk₂_prev
        · by_cases hk₂_a : k₂ = a
          · subst hk₂_a
            have hm1 : (a + 1) % P₁.length = a + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hm1] at h2s
            have hk₁_prev : k₁ ≠ r_prev := by
              intro heq; subst heq; exact h1s hr_prev_succ
            exact (hDisj_ear_other k₁ hk₁ hk₁_a (Ne.symm h2s) hk₁_prev).symm
          · rw [hEdgeSeg_lift k₁ hk₁ hk₁_a, hEdgeSeg_lift k₂ hk₂ hk₂_a]
            refine hDisj₂ (liftIdx k₁) (hLift_lt hk₁) (liftIdx k₂) (hLift_lt hk₂)
              (fun h => h12 (hLift_inj.mp h)) ?_ ?_
            · rw [hLift_mod_succ k₁ hk₁ hk₁_a]
              exact fun h => h1s (hLift_inj.mp h)
            · rw [hLift_mod_succ k₂ hk₂ hk₂_a]
              exact fun h => h2s (hLift_inj.mp h)

    have hSimp₁ : IsSimplePoly P₁ := (hSimpIff P₁).mpr hSeg₁
    have hSub_P₁ : plPolyImage P₁ ⊆ plPolyImage P₂ ∪ convexHull ℝ ({A, B, C} : Set R3) := by
      rw [hImgEq P₁ h3_P₁, hImgEq P₂ (by omega), hEdgeUnion_eq P₁, hEdgeUnion_eq P₂]
      refine Set.iUnion_subset (fun i => ?_)
      by_cases hi : i.val = a
      · rw [hi, hEdge_P₁_a]
        exact fun x hx => Or.inr (hAC_hull hx)
      · rw [hEdgeSeg_lift i.val i.isLt hi]
        exact fun x hx => Or.inl (Set.mem_iUnion.mpr ⟨⟨liftIdx i.val, hLift_lt i.isLt⟩, hx⟩)

    have hEmb₁ : IsEmbeddedPolygonalLink (polys.set 0 P₁) := by
      refine ⟨by simpa using hEmb.1, ?_, ?_⟩
      · intro Q hQ
        rw [List.mem_iff_getElem] at hQ
        rcases hQ with ⟨k, hk, rfl⟩
        by_cases hk0 : k = 0
        · subst hk0; rw [List.getElem_set_self hk]; exact hSimp₁
        · have hk_p : k < polys.length := by simpa using hk
          rw [List.getElem_set_of_ne (Ne.symm hk0) P₁ hk]
          exact hEmb.2.1 _ (List.getElem_mem hk_p)
      · intro i j hij
        have hi_p : i.val < polys.length := by simpa using i.isLt
        have hj_p : j.val < polys.length := by simpa using j.isLt
        by_cases hi0 : i.val = 0
        · have hj0 : j.val ≠ 0 := fun h => hij (Fin.ext (hi0.trans h.symm))
          have hi_eq : (polys.set 0 P₁)[i.val]'i.isLt = P₁ := by
            have hidx : i = ⟨0, by simpa using h0⟩ := Fin.ext hi0
            subst hidx; exact List.getElem_set_self _
          rw [hi_eq, List.getElem_set_of_ne (Ne.symm hj0) P₁ j.isLt]
          have hD₁ : Disjoint (plPolyImage P₂) (plPolyImage (polys[j.val]'hj_p)) := by
            have h := hEmb.2.2 ⟨0, h0⟩ ⟨j.val, hj_p⟩ (fun h => hj0 (congrArg (fun x => x.val) h).symm)
            dsimp only at h
            rwa [hP0] at h
          have hD₂ : Disjoint (convexHull ℝ ({A, B, C} : Set R3))
              (plPolyImage (polys[j.val]'hj_p)) :=
            (hOther ⟨j.val, hj_p⟩ hj0).symm
          exact (hD₁.union_left hD₂).mono_left hSub_P₁
        · by_cases hj0 : j.val = 0
          · have hj_eq : (polys.set 0 P₁)[j.val]'j.isLt = P₁ := by
              have hidx : j = ⟨0, by simpa using h0⟩ := Fin.ext hj0
              subst hidx; exact List.getElem_set_self _
            rw [List.getElem_set_of_ne (Ne.symm hi0) P₁ i.isLt, hj_eq]
            have hD₁ : Disjoint (plPolyImage P₂) (plPolyImage (polys[i.val]'hi_p)) := by
              have h := hEmb.2.2 ⟨0, h0⟩ ⟨i.val, hi_p⟩ (fun h => hi0 (congrArg (fun x => x.val) h).symm)
              dsimp only at h
              rwa [hP0] at h
            have hD₂ : Disjoint (convexHull ℝ ({A, B, C} : Set R3))
                (plPolyImage (polys[i.val]'hi_p)) :=
              (hOther ⟨i.val, hi_p⟩ hi0).symm
            exact ((hD₁.union_left hD₂).mono_left hSub_P₁).symm
          · rw [List.getElem_set_of_ne (Ne.symm hi0) P₁ i.isLt,
              List.getElem_set_of_ne (Ne.symm hj0) P₁ j.isLt]
            exact hEmb.2.2 ⟨i.val, hi_p⟩ ⟨j.val, hj_p⟩
              (fun h => hij (Fin.ext (congrArg (fun x => x.val) h)))

    refine ⟨hEmb₁, hEmb, hEmb₁, List.length_set.symm, ⟨0, h0⟩, ?_, ?_⟩
    · intro j hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      exact (List.getElem_set_of_ne (Ne.symm hj0) P₁ _).symm
    · right; right; right
      refine ⟨L₁, A, B, C, L₂, List.getElem_set_self _, hP0, ?_, ?_⟩
      · rw [List.getElem_set_self _]; exact hClr_P₁
      · intro j hj
        have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        have hj_p : j.val < polys.length := by simpa using j.isLt
        rw [List.getElem_set_of_ne (Ne.symm hj0) P₁ j.isLt]
        exact hOther ⟨j.val, hj_p⟩ hj0

  
  have hHull3_bary : ∀ (Q₁ Q₂ Q₃ x : R3),
      x ∈ convexHull ℝ ({Q₁, Q₂, Q₃} : Set R3) →
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        x = a • Q₁ + b • Q₂ + c • Q₃ := by
    intro Q₁ Q₂ Q₃
    let S : Set R3 := {x | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      x = a • Q₁ + b • Q₂ + c • Q₃}
    have hSub : ({Q₁, Q₂, Q₃} : Set R3) ⊆ S := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
    have hConv : Convex ℝ S := by
      rintro x₁ ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hsum₁, rfl⟩
        x₂ ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hsum₂, rfl⟩ p q hp hq hpq
      refine ⟨p * a₁ + q * a₂, p * b₁ + q * b₂, p * c₁ + q * c₂,
        by positivity, by positivity, by positivity, ?_, ?_⟩
      · nlinarith
      · simp only [add_smul, smul_add, mul_smul]
        abel
    exact fun x hx => convexHull_min hSub hConv hx

  have hIsCompact_seg : ∀ U W : R3, IsCompact (segment ℝ U W) := by
    intro U W
    rw [segment_eq_image]
    exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))

  have hDisj_seg_hull3 : ∀ (U_star W_star S₁ S₂ : R3),
      Disjoint (segment ℝ U_star W_star) (segment ℝ S₁ S₂) →
      ∃ r : ℝ, 0 < r ∧
        ∀ (U_cur W_cur Q₁ Q₂ Q₃ : R3),
          ‖U_cur - U_star‖ < r →
          ‖W_cur - W_star‖ < r →
          ‖Q₁ - S₁‖ < r →
          ‖Q₂ - S₂‖ < r →
          ‖Q₃ - S₂‖ < r →
          Disjoint (segment ℝ U_cur W_cur) (convexHull ℝ ({Q₁, Q₂, Q₃} : Set R3)) := by
    intro U_star W_star S₁ S₂ hDisj
    let K : Set (R3 × R3) := segment ℝ U_star W_star ×ˢ segment ℝ S₁ S₂
    have hK_comp : IsCompact K := (hIsCompact_seg U_star W_star).prod (hIsCompact_seg S₁ S₂)
    have hK_ne : K.Nonempty :=
      ⟨(U_star, S₁), left_mem_segment ℝ U_star W_star, left_mem_segment ℝ S₁ S₂⟩
    have hf_cont : ContinuousOn (fun p : R3 × R3 => ‖p.1 - p.2‖) K :=
      (continuous_fst.sub continuous_snd).norm.continuousOn
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hf_cont
    have hp₀_ne : p₀.1 ≠ p₀.2 :=
      fun heq => Set.disjoint_left.mp hDisj hp₀_mem.1 (heq ▸ hp₀_mem.2)
    let d : ℝ := ‖p₀.1 - p₀.2‖
    have hd_pos : 0 < d := norm_sub_pos_iff.mpr hp₀_ne
    have hd_le : ∀ x ∈ segment ℝ U_star W_star, ∀ y ∈ segment ℝ S₁ S₂, d ≤ ‖x - y‖ :=
      fun x hx y hy => isMinOn_iff.mp hp₀_min (x, y) ⟨hx, hy⟩
    refine ⟨d / 3, by linarith, ?_⟩
    intro U_cur W_cur Q₁ Q₂ Q₃ hU hW hQ₁ hQ₂ hQ₃
    rw [Set.disjoint_left]
    intro z hz_seg hz_hull
    rcases hz_seg with ⟨s₁, s₂, hs₁, hs₂, hss, rfl⟩
    obtain ⟨a, b, c, ha, hb, hc, habc, hz_eq⟩ := hHull3_bary Q₁ Q₂ Q₃ _ hz_hull
    let x := s₁ • U_star + s₂ • W_star
    have hx_mem : x ∈ segment ℝ U_star W_star := ⟨s₁, s₂, hs₁, hs₂, hss, rfl⟩
    let y := a • S₁ + (b + c) • S₂
    have hy_mem : y ∈ segment ℝ S₁ S₂ := ⟨a, b + c, ha, by linarith, by linarith, rfl⟩
    have hzx_eq : (s₁ • U_cur + s₂ • W_cur) - x =
        s₁ • (U_cur - U_star) + s₂ • (W_cur - W_star) := by
      dsimp only [x]; simp only [smul_sub]; abel
    let m₁ := max ‖U_cur - U_star‖ ‖W_cur - W_star‖
    have hm₁_lt : m₁ < d / 3 := max_lt hU hW
    have hzx_lt : ‖(s₁ • U_cur + s₂ • W_cur) - x‖ < d / 3 := by
      rw [hzx_eq]
      have h1 : ‖s₁ • (U_cur - U_star) + s₂ • (W_cur - W_star)‖ ≤
          s₁ * ‖U_cur - U_star‖ + s₂ * ‖W_cur - W_star‖ := by
        calc ‖s₁ • (U_cur - U_star) + s₂ • (W_cur - W_star)‖
            ≤ ‖s₁ • (U_cur - U_star)‖ + ‖s₂ • (W_cur - W_star)‖ := norm_add_le _ _
          _ = s₁ * ‖U_cur - U_star‖ + s₂ * ‖W_cur - W_star‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg hs₁, abs_of_nonneg hs₂]
      have h2 : s₁ * ‖U_cur - U_star‖ ≤ s₁ * m₁ :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hs₁
      have h3 : s₂ * ‖W_cur - W_star‖ ≤ s₂ * m₁ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hs₂
      have h4 : s₁ * m₁ + s₂ * m₁ = m₁ := by nlinarith
      linarith
    have hzy_eq : (a • Q₁ + b • Q₂ + c • Q₃) - y =
        a • (Q₁ - S₁) + b • (Q₂ - S₂) + c • (Q₃ - S₂) := by
      dsimp only [y]; simp only [smul_sub, add_smul]; abel
    let m₂ := max (max ‖Q₁ - S₁‖ ‖Q₂ - S₂‖) ‖Q₃ - S₂‖
    have hm₂_lt : m₂ < d / 3 := max_lt (max_lt hQ₁ hQ₂) hQ₃
    have hzy_lt : ‖(s₁ • U_cur + s₂ • W_cur) - y‖ < d / 3 := by
      rw [hz_eq, hzy_eq]
      have h1 : ‖a • (Q₁ - S₁) + b • (Q₂ - S₂) + c • (Q₃ - S₂)‖ ≤
          a * ‖Q₁ - S₁‖ + b * ‖Q₂ - S₂‖ + c * ‖Q₃ - S₂‖ := by
        calc ‖a • (Q₁ - S₁) + b • (Q₂ - S₂) + c • (Q₃ - S₂)‖
            ≤ ‖a • (Q₁ - S₁) + b • (Q₂ - S₂)‖ + ‖c • (Q₃ - S₂)‖ := norm_add_le _ _
          _ ≤ ‖a • (Q₁ - S₁)‖ + ‖b • (Q₂ - S₂)‖ + ‖c • (Q₃ - S₂)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ = a * ‖Q₁ - S₁‖ + b * ‖Q₂ - S₂‖ + c * ‖Q₃ - S₂‖ := by
              simp only [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc]
      have h2 : a * ‖Q₁ - S₁‖ ≤ a * m₂ :=
        mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_left _ _)) ha
      have h3 : b * ‖Q₂ - S₂‖ ≤ b * m₂ :=
        mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_left _ _)) hb
      have h4 : c * ‖Q₃ - S₂‖ ≤ c * m₂ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hc
      have h5 : a * m₂ + b * m₂ + c * m₂ = m₂ := by nlinarith
      linarith
    have hxy_ge : d ≤ ‖x - y‖ := hd_le x hx_mem y hy_mem
    have hxy_tri : ‖x - y‖ ≤
        ‖(s₁ • U_cur + s₂ • W_cur) - x‖ + ‖(s₁ • U_cur + s₂ • W_cur) - y‖ := by
      rw [norm_sub_rev _ x]
      calc ‖x - y‖ = ‖(x - (s₁ • U_cur + s₂ • W_cur)) + ((s₁ • U_cur + s₂ • W_cur) - y)‖ := by
            congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith

  have hAdj_corner_hull3 : ∀ (U V W : R3),
      U ≠ V → W ≠ V →
      segment ℝ U V ∩ segment ℝ V W ⊆ {V} →
      ∃ r : ℝ, 0 < r ∧
        ∀ (U' V' X_p Y_p : R3),
          ‖U' - U‖ < r →
          ‖V' - V‖ < r →
          ‖X_p - W‖ < r →
          ‖Y_p - W‖ < r →
          segment ℝ U' V' ∩ convexHull ℝ ({V', X_p, Y_p} : Set R3) ⊆ {V'} := by
    intro U V W hUV hWV hSub
    let u := U - V
    let w := W - V
    have hu_pos : 0 < ‖u‖ := norm_sub_pos_iff.mpr hUV
    have hw_pos : 0 < ‖w‖ := norm_sub_pos_iff.mpr hWV
    let c_vec : R3 := ‖w‖ • u - ‖u‖ • w
    let η : ℝ := ‖c_vec‖
    have hη_pos : 0 < η := by
      by_contra hle0
      have hη0 : η = 0 := le_antisymm (not_lt.mp hle0) (norm_nonneg _)
      have heq_uw : ‖w‖ • u = ‖u‖ • w := sub_eq_zero.mp (norm_eq_zero.mp hη0)
      rcases le_total ‖u‖ ‖w‖ with h_uw | h_wu
      · let θ : ℝ := ‖u‖ / ‖w‖
        have hθ0 : 0 ≤ θ := div_nonneg (le_of_lt hu_pos) (le_of_lt hw_pos)
        have hθ1 : θ ≤ 1 := (div_le_one hw_pos).mpr h_uw
        have hθw : θ • w = u := by
          dsimp only [θ]
          rw [div_eq_inv_mul, mul_smul, ← heq_uw, ← mul_smul,
            inv_mul_cancel₀ (ne_of_gt hw_pos), one_smul]
        have hU_mem : U ∈ segment ℝ V W := by
          refine ⟨1 - θ, θ, by linarith, hθ0, by ring, ?_⟩
          have hlin : (1 - θ) • V + θ • W = V + θ • w := by
            dsimp only [w]; simp only [sub_smul, smul_sub, one_smul]; abel
          rw [hlin, hθw]
          dsimp only [u]; abel
        exact hUV (hSub ⟨left_mem_segment ℝ U V, hU_mem⟩)
      · let θ : ℝ := ‖w‖ / ‖u‖
        have hθ0 : 0 ≤ θ := div_nonneg (le_of_lt hw_pos) (le_of_lt hu_pos)
        have hθ1 : θ ≤ 1 := (div_le_one hu_pos).mpr h_wu
        have hθu : θ • u = w := by
          dsimp only [θ]
          rw [div_eq_inv_mul, mul_smul, heq_uw, ← mul_smul,
            inv_mul_cancel₀ (ne_of_gt hu_pos), one_smul]
        have hW_mem : W ∈ segment ℝ U V := by
          refine ⟨θ, 1 - θ, hθ0, by linarith, by ring, ?_⟩
          have hlin : θ • U + (1 - θ) • V = V + θ • u := by
            dsimp only [u]; simp only [sub_smul, smul_sub, one_smul]; abel
          rw [hlin, hθu]
          dsimp only [w]; abel
        exact hWV (hSub ⟨hW_mem, right_mem_segment ℝ V W⟩)
    let D : ℝ := 8 * (‖u‖ + ‖w‖ + 2)
    have hD_pos : 0 < D := by dsimp only [D]; linarith
    let r : ℝ := min 1 (η / D)
    have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hη_pos hD_pos)
    have hr_le1 : r ≤ 1 := min_le_left _ _
    have hDr : D * r ≤ η := by
      calc D * r ≤ D * (η / D) := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hD_pos)
        _ = η := mul_div_cancel₀ η (ne_of_gt hD_pos)
    refine ⟨r, hr_pos, ?_⟩
    intro U' V' X_p Y_p hU' hV' hX hY x ⟨hx_seg, hx_hull⟩
    simp only [Set.mem_singleton_iff]
    by_contra hx_ne
    rcases hx_seg with ⟨s, s', hs0, _, hss', hx_s⟩
    let u' : R3 := U' - V'
    have hx_u' : s • u' = x - V' := by
      rw [← hx_s, show s' = 1 - s by linarith]
      dsimp only [u']; simp only [sub_smul, smul_sub, one_smul]; abel
    have hs_ne : s ≠ 0 := by
      intro hs_z
      rw [hs_z, zero_smul] at hx_u'
      exact hx_ne (sub_eq_zero.mp hx_u'.symm)
    have hu'_diff : ‖u' - u‖ ≤ 2 * r := by
      have heq : u' - u = (U' - U) - (V' - V) := by dsimp only [u', u]; abel
      rw [heq]
      linarith [norm_sub_le (U' - U) (V' - V)]
    obtain ⟨a, b, c, _, hb, hc, habc, hx_abc⟩ := hHull3_bary V' X_p Y_p x hx_hull
    have hx_bc : x - V' = b • (X_p - V') + c • (Y_p - V') := by
      rw [hx_abc, show a = 1 - b - c by linarith]
      simp only [sub_smul, smul_sub, one_smul]; abel
    let t : ℝ := b + c
    have ht_pos : 0 < t := by
      have ht_nn : 0 ≤ t := add_nonneg hb hc
      rcases eq_or_lt_of_le ht_nn with ht0 | hlt
      · have hb0 : b = 0 := by linarith
        have hc0 : c = 0 := by linarith
        rw [hb0, hc0, zero_smul, zero_smul, add_zero] at hx_bc
        exact False.elim (hx_ne (sub_eq_zero.mp hx_bc))
      · exact hlt
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    let α : ℝ := b / t
    let β : ℝ := c / t
    have hα0 : 0 ≤ α := div_nonneg hb (le_of_lt ht_pos)
    have hβ0 : 0 ≤ β := div_nonneg hc (le_of_lt ht_pos)
    have hαβ : α + β = 1 := by
      dsimp only [α, β]; rw [← add_div, div_self ht_ne]
    let w' : R3 := α • (X_p - V') + β • (Y_p - V')
    have htw' : t • w' = x - V' := by
      dsimp only [w', α, β]
      rw [smul_add, ← mul_smul, ← mul_smul, mul_div_cancel₀ b ht_ne,
        mul_div_cancel₀ c ht_ne, ← hx_bc]
    have hst_eq : s • u' = t • w' := hx_u'.trans htw'.symm
    have hw'_diff : ‖w' - w‖ ≤ 2 * r := by
      have heq : w' - w = α • ((X_p - W) - (V' - V)) + β • ((Y_p - W) - (V' - V)) := by
        dsimp only [w', w]
        rw [← one_smul ℝ (W - V), ← hαβ, add_smul]
        simp only [smul_sub]; abel
      rw [heq]
      have h1 : ‖(X_p - W) - (V' - V)‖ ≤ 2 * r := by
        linarith [norm_sub_le (X_p - W) (V' - V)]
      have h2 : ‖(Y_p - W) - (V' - V)‖ ≤ 2 * r := by
        linarith [norm_sub_le (Y_p - W) (V' - V)]
      have h3 : ‖α • ((X_p - W) - (V' - V)) + β • ((Y_p - W) - (V' - V))‖ ≤
          α * ‖(X_p - W) - (V' - V)‖ + β * ‖(Y_p - W) - (V' - V)‖ := by
        calc ‖α • ((X_p - W) - (V' - V)) + β • ((Y_p - W) - (V' - V))‖
            ≤ ‖α • ((X_p - W) - (V' - V))‖ + ‖β • ((Y_p - W) - (V' - V))‖ := norm_add_le _ _
          _ = _ := by
              simp only [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg hα0, abs_of_nonneg hβ0]
      have h4 : α * ‖(X_p - W) - (V' - V)‖ ≤ α * (2 * r) :=
        mul_le_mul_of_nonneg_left h1 hα0
      have h5 : β * ‖(Y_p - W) - (V' - V)‖ ≤ β * (2 * r) :=
        mul_le_mul_of_nonneg_left h2 hβ0
      have h6 : α * (2 * r) + β * (2 * r) = 2 * r := by nlinarith
      linarith
    have hu'_abs : |‖u'‖ - ‖u‖| ≤ 2 * r :=
      le_trans (abs_norm_sub_norm_le u' u) hu'_diff
    have hw'_abs : |‖w'‖ - ‖w‖| ≤ 2 * r :=
      le_trans (abs_norm_sub_norm_le w' w) hw'_diff
    have hu'_le : ‖u'‖ ≤ ‖u‖ + 2 := by
      have h := (abs_le.mp hu'_abs).2; linarith
    have hw'_le : ‖w'‖ ≤ ‖w‖ + 2 := by
      have h := (abs_le.mp hw'_abs).2; linarith
    let c_vec' : R3 := ‖w'‖ • u' - ‖u'‖ • w'
    have hc_diff : ‖c_vec' - c_vec‖ ≤ η / 2 := by
      have heq : c_vec' - c_vec =
          ((‖w'‖ - ‖w‖) • u' + ‖w‖ • (u' - u)) -
          ((‖u'‖ - ‖u‖) • w' + ‖u‖ • (w' - w)) := by
        dsimp only [c_vec', c_vec]; simp only [sub_smul, smul_sub]; abel
      rw [heq]
      have htri : ‖((‖w'‖ - ‖w‖) • u' + ‖w‖ • (u' - u)) -
          ((‖u'‖ - ‖u‖) • w' + ‖u‖ • (w' - w))‖ ≤
          |‖w'‖ - ‖w‖| * ‖u'‖ + ‖w‖ * ‖u' - u‖ +
          |‖u'‖ - ‖u‖| * ‖w'‖ + ‖u‖ * ‖w' - w‖ := by
        calc ‖((‖w'‖ - ‖w‖) • u' + ‖w‖ • (u' - u)) -
              ((‖u'‖ - ‖u‖) • w' + ‖u‖ • (w' - w))‖
            ≤ ‖(‖w'‖ - ‖w‖) • u' + ‖w‖ • (u' - u)‖ +
              ‖(‖u'‖ - ‖u‖) • w' + ‖u‖ • (w' - w)‖ := norm_sub_le _ _
          _ ≤ (‖(‖w'‖ - ‖w‖) • u'‖ + ‖‖w‖ • (u' - u)‖) +
              (‖(‖u'‖ - ‖u‖) • w'‖ + ‖‖u‖ • (w' - w)‖) :=
              add_le_add (norm_add_le _ _) (norm_add_le _ _)
          _ = |‖w'‖ - ‖w‖| * ‖u'‖ + ‖w‖ * ‖u' - u‖ +
              |‖u'‖ - ‖u‖| * ‖w'‖ + ‖u‖ * ‖w' - w‖ := by
              simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
              ring
      have hb1 : |‖w'‖ - ‖w‖| * ‖u'‖ ≤ (2 * r) * (‖u‖ + 2) :=
        mul_le_mul hw'_abs hu'_le (norm_nonneg _) (by linarith)
      have hb2 : ‖w‖ * ‖u' - u‖ ≤ ‖w‖ * (2 * r) :=
        mul_le_mul_of_nonneg_left hu'_diff (norm_nonneg _)
      have hb3 : |‖u'‖ - ‖u‖| * ‖w'‖ ≤ (2 * r) * (‖w‖ + 2) :=
        mul_le_mul hu'_abs hw'_le (norm_nonneg _) (by linarith)
      have hb4 : ‖u‖ * ‖w' - w‖ ≤ ‖u‖ * (2 * r) :=
        mul_le_mul_of_nonneg_left hw'_diff (norm_nonneg _)
      have hsum : (2 * r) * (‖u‖ + 2) + ‖w‖ * (2 * r) +
          (2 * r) * (‖w‖ + 2) + ‖u‖ * (2 * r) = D * r / 2 := by
        dsimp only [D]; ring
      linarith
    have hc'_ne : c_vec' ≠ 0 := by
      intro hc0
      have hη_le : η ≤ ‖c_vec' - c_vec‖ := by
        dsimp only [η]
        rw [hc0, zero_sub, norm_neg]
      linarith
    have h_snorm : s * ‖u'‖ = t * ‖w'‖ := by
      have hn := congrArg norm hst_eq
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs0, abs_of_nonneg (le_of_lt ht_pos)] at hn
      exact hn
    have hsc'_zero : s • c_vec' = 0 := by
      calc s • c_vec'
          = (s * ‖w'‖) • u' - (s * ‖u'‖) • w' := by
              dsimp only [c_vec']
              rw [smul_sub, ← mul_smul, ← mul_smul]
        _ = ‖w'‖ • (s • u') - (t * ‖w'‖) • w' := by
              rw [mul_comm s ‖w'‖, mul_smul, h_snorm]
        _ = (‖w'‖ * t) • w' - (t * ‖w'‖) • w' := by
              rw [hst_eq, ← mul_smul]
        _ = 0 := by rw [mul_comm ‖w'‖ t, sub_self]
    rcases smul_eq_zero.mp hsc'_zero with hs_z | hc'_z
    · exact hs_ne hs_z
    · exact hc'_ne hc'_z

  
  have hFinMin : ∀ {ι : Type} [Fintype ι] (r_of : ι → ℝ),
      (∀ x : ι, 0 < r_of x) →
      ∃ r_m : ℝ, 0 < r_m ∧ ∀ x : ι, r_m ≤ r_of x := by
    intro ι _ r_of hpos
    let S : Finset ℝ := insert 1 (Finset.univ.image r_of)
    have hSne : S.Nonempty := Finset.insert_nonempty _ _
    refine ⟨S.min' hSne, ?_, ?_⟩
    · rw [Finset.lt_min'_iff]
      intro y hy
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with rfl | ⟨x, rfl⟩
      · exact zero_lt_one
      · exact hpos x
    · intro x
      apply Finset.min'_le S (r_of x)
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨x, rfl⟩

  have hConj3 : ∀ (R_base : List R3) (A_star V_star B_star : R3) (ext_base : List (List R3)),
      IsEmbeddedPolygonalLink ((R_base ++ [A_star, V_star, B_star]) :: ext_base) →
      ∃ r_clr : ℝ, 0 < r_clr ∧
        ∀ (R_cur : List R3) (A_cur B_cur : R3) (ext_cur : List (List R3)),
          R_cur.length = R_base.length →
          (∀ i < R_base.length, ‖R_cur.getD i 0 - R_base.getD i 0‖ < r_clr) →
          ‖A_cur - A_star‖ < r_clr →
          ‖B_cur - B_star‖ < r_clr →
          ext_cur.length = ext_base.length →
          (∀ c < ext_base.length, (ext_cur.getD c []).length = (ext_base.getD c []).length) →
          (∀ c < ext_base.length, ∀ k < (ext_base.getD c []).length,
            ‖(ext_cur.getD c []).getD k 0 - (ext_base.getD c []).getD k 0‖ < r_clr) →
          let ch := [B_cur] ++ R_cur ++ [A_cur]
          (∀ P₁ P₂ P₃ : R3,
            ‖P₁ - V_star‖ < r_clr → ‖P₂ - V_star‖ < r_clr → ‖P₃ - V_star‖ < r_clr →
            (∀ r < R_cur.length + 1,
              Disjoint (segment ℝ (ch.getD r 0) (ch.getD (r + 1) 0))
                (convexHull ℝ ({P₁, P₂, P₃} : Set R3))) ∧
            (∀ c : Fin ext_cur.length,
              Disjoint (plPolyImage (ext_cur[c.val]'c.isLt))
                (convexHull ℝ ({P₁, P₂, P₃} : Set R3)))) ∧
          (∀ X_p Y_p : R3,
            ‖X_p - V_star‖ < r_clr → ‖Y_p - V_star‖ < r_clr →
            segment ℝ (ch.getD R_cur.length 0) (ch.getD (R_cur.length + 1) 0) ∩
              convexHull ℝ ({A_cur, X_p, Y_p} : Set R3) ⊆ {A_cur} ∧
            (∀ r < R_cur.length,
              Disjoint (segment ℝ (ch.getD r 0) (ch.getD (r + 1) 0))
                (convexHull ℝ ({A_cur, X_p, Y_p} : Set R3))) ∧
            (∀ c : Fin ext_cur.length,
              Disjoint (plPolyImage (ext_cur[c.val]'c.isLt))
                (convexHull ℝ ({A_cur, X_p, Y_p} : Set R3)))) ∧
          (∀ X_p Y_p : R3,
            ‖X_p - V_star‖ < r_clr → ‖Y_p - V_star‖ < r_clr →
            segment ℝ (ch.getD 0 0) (ch.getD 1 0) ∩
              convexHull ℝ ({X_p, Y_p, B_cur} : Set R3) ⊆ {B_cur} ∧
            (∀ r, 0 < r → r < R_cur.length + 1 →
              Disjoint (segment ℝ (ch.getD r 0) (ch.getD (r + 1) 0))
                (convexHull ℝ ({X_p, Y_p, B_cur} : Set R3))) ∧
            (∀ c : Fin ext_cur.length,
              Disjoint (plPolyImage (ext_cur[c.val]'c.isLt))
                (convexHull ℝ ({X_p, Y_p, B_cur} : Set R3)))) := by
    intro R_base A_star V_star B_star ext_base hEmb
    let m := R_base.length
    let P_star := R_base ++ [A_star, V_star, B_star]
    let ch_star := [B_star] ++ R_base ++ [A_star]
    have hP_len : P_star.length = m + 3 := by
      simp only [P_star, m, List.length_append, List.length_cons, List.length_nil]
    have hSeg_star : SegmentSimple P_star :=
      (hSimpIff P_star).mp (hEmb.2.1 P_star List.mem_cons_self)
    rcases (hSegSimple_iff P_star).mp hSeg_star with ⟨h3_star, hNe_star, hAdj_star, hDisj_star⟩

    have hP_getD_lt : ∀ i < m, P_star.getD i 0 = R_base.getD i 0 :=
      fun i hi => hGetD_append_left R_base [A_star, V_star, B_star] i hi
    have hP_A : P_star.getD m 0 = A_star := by
      dsimp only [P_star]
      rw [hGetD_append_right R_base [A_star, V_star, B_star] m le_rfl (by simp [m])]
      simp [m]
    have hP_V : P_star.getD (m + 1) 0 = V_star := by
      dsimp only [P_star]
      rw [hGetD_append_right R_base [A_star, V_star, B_star] (m + 1) (by omega) (by simp [m])]
      have hs : m + 1 - R_base.length = 1 := by omega
      rw [hs]; rfl
    have hP_B : P_star.getD (m + 2) 0 = B_star := by
      dsimp only [P_star]
      rw [hGetD_append_right R_base [A_star, V_star, B_star] (m + 2) (by omega) (by simp [m])]
      have hs : m + 2 - R_base.length = 2 := by omega
      rw [hs]; rfl

    have hEdge_AV : edgeSeg P_star m = segment ℝ A_star V_star := by
      dsimp only [edgeSeg]
      rw [hP_len, Nat.mod_eq_of_lt (by omega : m + 1 < m + 3), hP_A, hP_V]
    have hEdge_VB : edgeSeg P_star (m + 1) = segment ℝ V_star B_star := by
      dsimp only [edgeSeg]
      rw [hP_len, Nat.mod_eq_of_lt (by omega : m + 1 + 1 < m + 3), hP_V, hP_B]

    have hCh_getD : ∀ (R_list : List R3) (A_pt B_pt : R3) (s : ℕ),
        R_list.length = m →
        ([B_pt] ++ R_list ++ [A_pt]).getD s 0 =
          if s = 0 then B_pt
          else if s ≤ m then R_list.getD (s - 1) 0
          else if s = m + 1 then A_pt
          else 0 := by
      intro R_list A_pt B_pt s hRlen
      by_cases hs0 : s = 0
      · subst hs0; rfl
      · rw [if_neg hs0]
        by_cases hsm : s ≤ m
        · rw [if_pos hsm, List.append_assoc,
            hGetD_append_right [B_pt] (R_list ++ [A_pt]) s (by simp; omega)
              (by simp [hRlen]; omega),
            hGetD_append_left R_list [A_pt] (s - [B_pt].length) (by simp [hRlen]; omega)]
          rfl
        · rw [if_neg hsm]
          by_cases hsm1 : s = m + 1
          · subst hsm1
            rw [if_pos rfl, List.append_assoc,
              hGetD_append_right [B_pt] (R_list ++ [A_pt]) (m + 1) (by simp)
                (by simp [hRlen]),
              hGetD_append_right R_list [A_pt] (m + 1 - [B_pt].length) (by simp [hRlen])
                (by simp [hRlen])]
            have hsub : m + 1 - [B_pt].length - R_list.length = 0 := by simp [hRlen]
            rw [hsub]; rfl
          · rw [if_neg hsm1]
            exact List.getD_eq_default _ 0 (by simp [hRlen]; omega)

    have hCh_star_pos : ∀ s : ℕ, 1 ≤ s → s ≤ m + 1 →
        ch_star.getD s 0 = P_star.getD (s - 1) 0 := by
      intro s hs1 hsm1
      rw [hCh_getD R_base A_star B_star s rfl, if_neg (by omega)]
      by_cases hsm : s ≤ m
      · rw [if_pos hsm, hP_getD_lt (s - 1) (by omega)]
      · have heq : s = m + 1 := by omega
        subst heq
        rw [if_neg hsm, if_pos rfl]
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub, hP_A]

    let chEdgeIdx : ℕ → ℕ := fun r => if r = 0 then m + 2 else r - 1
    have hChEdge_lt : ∀ r < m + 1, chEdgeIdx r < P_star.length := by
      intro r hr; dsimp only [chEdgeIdx]; split_ifs <;> omega
    have hChEdge_eq : ∀ r < m + 1,
        segment ℝ (ch_star.getD r 0) (ch_star.getD (r + 1) 0) =
          edgeSeg P_star (chEdgeIdx r) := by
      intro r hr
      by_cases hr0 : r = 0
      · subst hr0
        have hc0 : ch_star.getD 0 0 = B_star := by
          rw [hCh_getD R_base A_star B_star 0 rfl, if_pos rfl]
        have hc1 : ch_star.getD 1 0 = P_star.getD 0 0 :=
          hCh_star_pos 1 le_rfl (by omega)
        dsimp only [chEdgeIdx, edgeSeg]
        rw [if_pos rfl, hc0, hc1, hP_B, hP_len]
        have hm : (m + 2 + 1) % (m + 3) = 0 := Nat.mod_self (m + 3)
        rw [hm]
      · dsimp only [chEdgeIdx, edgeSeg]
        rw [if_neg hr0, hCh_star_pos r (by omega) (by omega),
          hCh_star_pos (r + 1) (by omega) (by omega), hP_len]
        have hsub : r + 1 - 1 = r := by omega
        have hm : (r - 1 + 1) % (m + 3) = r := by
          have hs : r - 1 + 1 = r := by omega
          rw [hs]; exact Nat.mod_eq_of_lt (by omega)
        rw [hsub, hm]

    
    have hBase_ch_ball : ∀ r < m + 1,
        Disjoint (segment ℝ (ch_star.getD r 0) (ch_star.getD (r + 1) 0))
          (segment ℝ V_star V_star) := by
      intro r hr
      rw [hChEdge_eq r hr, segment_same ℝ V_star, Set.disjoint_singleton_right]
      intro hV_mem
      by_cases hr0 : r = 0
      · subst hr0
        dsimp only [chEdgeIdx] at hV_mem
        have hVB_mem : V_star ∈ edgeSeg P_star (m + 1) := by
          rw [hEdge_VB]; exact left_mem_segment ℝ V_star B_star
        have hadj := hAdj_star (m + 1) (by omega)
        have hm : (m + 1 + 1) % P_star.length = m + 2 := by
          rw [hP_len]; exact Nat.mod_eq_of_lt (by omega)
        rw [hm, hP_B] at hadj
        have hVB_eq : V_star = B_star := hadj ⟨hVB_mem, hV_mem⟩
        have hne := hNe_star (m + 1) (by omega)
        rw [hm, hP_V, hP_B] at hne
        exact hne hVB_eq
      · by_cases hrm : r = m
        · subst hrm
          dsimp only [chEdgeIdx] at hV_mem
          rw [if_neg hr0] at hV_mem
          have hAV_mem : V_star ∈ edgeSeg P_star m := by
            rw [hEdge_AV]; exact right_mem_segment ℝ A_star V_star
          have hadj := hAdj_star (m - 1) (by omega)
          have hm : (m - 1 + 1) % P_star.length = m := by
            rw [hP_len]
            have hs : m - 1 + 1 = m := by omega
            rw [hs]; exact Nat.mod_eq_of_lt (by omega)
          rw [hm, hP_A] at hadj
          have hVA_eq : V_star = A_star := hadj ⟨hV_mem, hAV_mem⟩
          have hne := hNe_star m (by omega)
          have hm1 : (m + 1) % P_star.length = m + 1 := by
            rw [hP_len]; exact Nat.mod_eq_of_lt (by omega)
          rw [hm1, hP_A, hP_V] at hne
          exact hne hVA_eq.symm
        · dsimp only [chEdgeIdx] at hV_mem
          rw [if_neg hr0] at hV_mem
          have hVB_mem : V_star ∈ edgeSeg P_star (m + 1) := by
            rw [hEdge_VB]; exact left_mem_segment ℝ V_star B_star
          have hD := hDisj_star (r - 1) (by omega) (m + 1) (by omega) (by omega) ?_ ?_
          · exact Set.disjoint_left.mp hD hV_mem hVB_mem
          · rw [hP_len]
            have hs : r - 1 + 1 = r := by omega
            rw [hs, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [hP_len, Nat.mod_eq_of_lt (by omega)]; omega

    have hBase_ch_left : ∀ r < m,
        Disjoint (segment ℝ (ch_star.getD r 0) (ch_star.getD (r + 1) 0))
          (segment ℝ A_star V_star) := by
      intro r hr
      rw [hChEdge_eq r (by omega), ← hEdge_AV]
      by_cases hr0 : r = 0
      · subst hr0
        dsimp only [chEdgeIdx]
        refine hDisj_star (m + 2) (by omega) m (by omega) (by omega) ?_ ?_
        · rw [hP_len, Nat.mod_self]; omega
        · rw [hP_len, Nat.mod_eq_of_lt (by omega)]; omega
      · dsimp only [chEdgeIdx]; rw [if_neg hr0]
        refine hDisj_star (r - 1) (by omega) m (by omega) (by omega) ?_ ?_
        · rw [hP_len]
          have hs : r - 1 + 1 = r := by omega
          rw [hs, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [hP_len, Nat.mod_eq_of_lt (by omega)]; omega

    have hBase_ch_right : ∀ r, 0 < r → r < m + 1 →
        Disjoint (segment ℝ (ch_star.getD r 0) (ch_star.getD (r + 1) 0))
          (segment ℝ B_star V_star) := by
      intro r hr0 hr
      rw [hChEdge_eq r hr, segment_symm ℝ B_star V_star, ← hEdge_VB]
      dsimp only [chEdgeIdx]; rw [if_neg (by omega)]
      refine hDisj_star (r - 1) (by omega) (m + 1) (by omega) (by omega) ?_ ?_
      · rw [hP_len]
        have hs : r - 1 + 1 = r := by omega
        rw [hs, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [hP_len, Nat.mod_eq_of_lt (by omega)]; omega

    
    have hBase_ext : ∀ (c : Fin ext_base.length) (k : Fin (ext_base[c.val]'c.isLt).length),
        let P_ext := ext_base[c.val]'c.isLt
        Disjoint (edgeSeg P_ext k.val) (segment ℝ V_star V_star) ∧
        Disjoint (edgeSeg P_ext k.val) (segment ℝ A_star V_star) ∧
        Disjoint (edgeSeg P_ext k.val) (segment ℝ B_star V_star) := by
      intro c k
      let P_ext := ext_base[c.val]'c.isLt
      have hP_ext_mem : P_ext ∈ (P_star :: ext_base) :=
        List.mem_cons_of_mem P_star (List.getElem_mem c.isLt)
      have h3_ext : 3 ≤ P_ext.length := (hEmb.2.1 P_ext hP_ext_mem).1
      have hDisj_comp : Disjoint (plPolyImage P_ext) (plPolyImage P_star) := by
        have h := hEmb.2.2 ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩
          (fun heq => Nat.succ_ne_zero c.val (congrArg Fin.val heq))
        simpa [P_ext] using h
      rw [hImgEq P_ext h3_ext, hImgEq P_star h3_star,
        hEdgeUnion_eq P_ext, hEdgeUnion_eq P_star] at hDisj_comp
      have hk_sub : edgeSeg P_ext k.val ⊆ ⋃ i : Fin P_ext.length, edgeSeg P_ext i.val :=
        Set.subset_iUnion (fun i : Fin P_ext.length => edgeSeg P_ext i.val) k
      have hAV_sub : segment ℝ A_star V_star ⊆ ⋃ i : Fin P_star.length, edgeSeg P_star i.val := by
        rw [← hEdge_AV]
        exact Set.subset_iUnion (fun i : Fin P_star.length => edgeSeg P_star i.val) ⟨m, by omega⟩
      have hBV_sub : segment ℝ B_star V_star ⊆ ⋃ i : Fin P_star.length, edgeSeg P_star i.val := by
        rw [segment_symm ℝ B_star V_star, ← hEdge_VB]
        exact Set.subset_iUnion (fun i : Fin P_star.length => edgeSeg P_star i.val) ⟨m + 1, by omega⟩
      have hVV_sub : segment ℝ V_star V_star ⊆ ⋃ i : Fin P_star.length, edgeSeg P_star i.val := by
        refine Set.Subset.trans ?_ hAV_sub
        rw [segment_same ℝ V_star]
        intro z hz; rw [Set.mem_singleton_iff.mp hz]
        exact right_mem_segment ℝ A_star V_star
      exact ⟨(hDisj_comp.mono_left hk_sub).mono_right hVV_sub,
             (hDisj_comp.mono_left hk_sub).mono_right hAV_sub,
             (hDisj_comp.mono_left hk_sub).mono_right hBV_sub⟩

    
    let U_A := ch_star.getD m 0
    have hCorner_A : U_A ≠ A_star ∧ V_star ≠ A_star ∧
        segment ℝ U_A A_star ∩ segment ℝ A_star V_star ⊆ {A_star} := by
      let k_A := chEdgeIdx m
      have hk_A_lt : k_A < P_star.length := hChEdge_lt m (by omega)
      have hk_A_succ : (k_A + 1) % P_star.length = m := by
        dsimp only [k_A, chEdgeIdx]
        by_cases hm0 : m = 0
        · rw [if_pos hm0, hP_len, hm0]
        · rw [if_neg hm0, hP_len]
          have hs : m - 1 + 1 = m := by omega
          rw [hs]; exact Nat.mod_eq_of_lt (by omega)
      have hUA_eq : P_star.getD k_A 0 = U_A := by
        dsimp only [U_A, k_A, chEdgeIdx]
        by_cases hm0 : m = 0
        · rw [if_pos hm0, hP_B, hm0, hCh_getD R_base A_star B_star 0 rfl, if_pos rfl]
        · rw [if_neg hm0, hCh_star_pos m (by omega) (by omega)]
      have hcA_eq : ch_star.getD (m + 1) 0 = A_star := by
        rw [hCh_getD R_base A_star B_star (m + 1) rfl,
          if_neg (by omega), if_neg (by omega), if_pos rfl]
      have hSeg_UA : segment ℝ U_A A_star = edgeSeg P_star k_A := by
        have h := hChEdge_eq m (by omega)
        rwa [hcA_eq] at h
      have hne1 : U_A ≠ A_star := by
        have h := hNe_star k_A hk_A_lt
        rwa [hUA_eq, hk_A_succ, hP_A] at h
      have hne2 : V_star ≠ A_star := by
        have h := hNe_star m (by omega)
        have hm1 : (m + 1) % P_star.length = m + 1 := by
          rw [hP_len]; exact Nat.mod_eq_of_lt (by omega)
        rw [hm1, hP_A, hP_V] at h
        exact h.symm
      have hsub : segment ℝ U_A A_star ∩ segment ℝ A_star V_star ⊆ {A_star} := by
        rw [hSeg_UA, ← hEdge_AV]
        have h := hAdj_star k_A hk_A_lt
        rwa [hk_A_succ, hP_A] at h
      exact ⟨hne1, hne2, hsub⟩

    let U_B := ch_star.getD 1 0
    have hCorner_B : U_B ≠ B_star ∧ V_star ≠ B_star ∧
        segment ℝ U_B B_star ∩ segment ℝ B_star V_star ⊆ {B_star} := by
      have hUB_eq : U_B = P_star.getD 0 0 := hCh_star_pos 1 le_rfl (by omega)
      have hm2_succ : (m + 2 + 1) % P_star.length = 0 := by
        rw [hP_len]; exact Nat.mod_self (m + 3)
      have hm1_succ : (m + 1 + 1) % P_star.length = m + 2 := by
        rw [hP_len]; exact Nat.mod_eq_of_lt (by omega)
      have hne1 : U_B ≠ B_star := by
        have h := hNe_star (m + 2) (by omega)
        rw [hP_B, hm2_succ, ← hUB_eq] at h
        exact h.symm
      have hne2 : V_star ≠ B_star := by
        have h := hNe_star (m + 1) (by omega)
        rwa [hP_V, hm1_succ, hP_B] at h
      have hEdge_m2 : edgeSeg P_star (m + 2) = segment ℝ B_star U_B := by
        dsimp only [edgeSeg]
        rw [hP_B, hm2_succ, ← hUB_eq]
      have hsub : segment ℝ U_B B_star ∩ segment ℝ B_star V_star ⊆ {B_star} := by
        have h := hAdj_star (m + 1) (by omega)
        rw [hm1_succ, hP_B, hEdge_VB, hEdge_m2,
          segment_symm ℝ V_star B_star, segment_symm ℝ B_star U_B, Set.inter_comm] at h
        exact h
      exact ⟨hne1, hne2, hsub⟩

    
    have hEx_ch_ball : ∀ i : Fin (m + 1), ∃ r : ℝ, 0 < r ∧
        ∀ U_cur W_cur Q₁ Q₂ Q₃ : R3,
          ‖U_cur - ch_star.getD i.val 0‖ < r →
          ‖W_cur - ch_star.getD (i.val + 1) 0‖ < r →
          ‖Q₁ - V_star‖ < r → ‖Q₂ - V_star‖ < r → ‖Q₃ - V_star‖ < r →
          Disjoint (segment ℝ U_cur W_cur) (convexHull ℝ ({Q₁, Q₂, Q₃} : Set R3)) :=
      fun i => hDisj_seg_hull3 _ _ V_star V_star (hBase_ch_ball i.val i.isLt)
    let r_cb_of : Fin (m + 1) → ℝ := fun i => Classical.choose (hEx_ch_ball i)
    have hr_cb_spec := fun i => Classical.choose_spec (hEx_ch_ball i)
    obtain ⟨r_cb, hr_cb_pos, hr_cb_le⟩ := hFinMin r_cb_of (fun i => (hr_cb_spec i).1)

    have hEx_ch_left : ∀ i : Fin m, ∃ r : ℝ, 0 < r ∧
        ∀ U_cur W_cur Q₁ Q₂ Q₃ : R3,
          ‖U_cur - ch_star.getD i.val 0‖ < r →
          ‖W_cur - ch_star.getD (i.val + 1) 0‖ < r →
          ‖Q₁ - A_star‖ < r → ‖Q₂ - V_star‖ < r → ‖Q₃ - V_star‖ < r →
          Disjoint (segment ℝ U_cur W_cur) (convexHull ℝ ({Q₁, Q₂, Q₃} : Set R3)) :=
      fun i => hDisj_seg_hull3 _ _ A_star V_star (hBase_ch_left i.val i.isLt)
    let r_cl_of : Fin m → ℝ := fun i => Classical.choose (hEx_ch_left i)
    have hr_cl_spec := fun i => Classical.choose_spec (hEx_ch_left i)
    obtain ⟨r_cl, hr_cl_pos, hr_cl_le⟩ := hFinMin r_cl_of (fun i => (hr_cl_spec i).1)

    have hEx_ch_right : ∀ i : Fin m, ∃ r : ℝ, 0 < r ∧
        ∀ U_cur W_cur Q₁ Q₂ Q₃ : R3,
          ‖U_cur - ch_star.getD (i.val + 1) 0‖ < r →
          ‖W_cur - ch_star.getD (i.val + 2) 0‖ < r →
          ‖Q₁ - B_star‖ < r → ‖Q₂ - V_star‖ < r → ‖Q₃ - V_star‖ < r →
          Disjoint (segment ℝ U_cur W_cur) (convexHull ℝ ({Q₁, Q₂, Q₃} : Set R3)) :=
      fun i => hDisj_seg_hull3 _ _ B_star V_star
        (hBase_ch_right (i.val + 1) (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt))
    let r_cr_of : Fin m → ℝ := fun i => Classical.choose (hEx_ch_right i)
    have hr_cr_spec := fun i => Classical.choose_spec (hEx_ch_right i)
    obtain ⟨r_cr, hr_cr_pos, hr_cr_le⟩ := hFinMin r_cr_of (fun i => (hr_cr_spec i).1)

    let ExtIdx := Σ c : Fin ext_base.length, Fin (ext_base[c.val]'c.isLt).length
    have hEx_ext : ∀ p : ExtIdx, ∃ r : ℝ, 0 < r ∧
        let P_ext := ext_base[p.1.val]'p.1.isLt
        let U_s := P_ext.getD p.2.val 0
        let W_s := P_ext.getD ((p.2.val + 1) % P_ext.length) 0
        ∀ U_cur W_cur : R3,
          ‖U_cur - U_s‖ < r → ‖W_cur - W_s‖ < r →
          (∀ Q₁ Q₂ Q₃ : R3,
            ‖Q₁ - V_star‖ < r → ‖Q₂ - V_star‖ < r → ‖Q₃ - V_star‖ < r →
            Disjoint (segment ℝ U_cur W_cur) (convexHull ℝ ({Q₁, Q₂, Q₃} : Set R3))) ∧
          (∀ Q₁ Q₂ Q₃ : R3,
            ‖Q₁ - A_star‖ < r → ‖Q₂ - V_star‖ < r → ‖Q₃ - V_star‖ < r →
            Disjoint (segment ℝ U_cur W_cur) (convexHull ℝ ({Q₁, Q₂, Q₃} : Set R3))) ∧
          (∀ Q₁ Q₂ Q₃ : R3,
            ‖Q₁ - B_star‖ < r → ‖Q₂ - V_star‖ < r → ‖Q₃ - V_star‖ < r →
            Disjoint (segment ℝ U_cur W_cur) (convexHull ℝ ({Q₁, Q₂, Q₃} : Set R3))) := by
      intro p
      obtain ⟨hD1, hD2, hD3⟩ := hBase_ext p.1 p.2
      obtain ⟨r1, hr1, hS1⟩ := hDisj_seg_hull3 _ _ V_star V_star hD1
      obtain ⟨r2, hr2, hS2⟩ := hDisj_seg_hull3 _ _ A_star V_star hD2
      obtain ⟨r3, hr3, hS3⟩ := hDisj_seg_hull3 _ _ B_star V_star hD3
      let r := min (min r1 r2) r3
      have hr : 0 < r := lt_min (lt_min hr1 hr2) hr3
      have hr_le1 : r ≤ r1 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hr_le2 : r ≤ r2 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hr_le3 : r ≤ r3 := min_le_right _ _
      refine ⟨r, hr, fun U_cur W_cur hU hW => ⟨?_, ?_, ?_⟩⟩
      · intro Q₁ Q₂ Q₃ h1 h2 h3
        exact hS1 U_cur W_cur Q₁ Q₂ Q₃
          (lt_of_lt_of_le hU hr_le1) (lt_of_lt_of_le hW hr_le1)
          (lt_of_lt_of_le h1 hr_le1) (lt_of_lt_of_le h2 hr_le1) (lt_of_lt_of_le h3 hr_le1)
      · intro Q₁ Q₂ Q₃ h1 h2 h3
        exact hS2 U_cur W_cur Q₁ Q₂ Q₃
          (lt_of_lt_of_le hU hr_le2) (lt_of_lt_of_le hW hr_le2)
          (lt_of_lt_of_le h1 hr_le2) (lt_of_lt_of_le h2 hr_le2) (lt_of_lt_of_le h3 hr_le2)
      · intro Q₁ Q₂ Q₃ h1 h2 h3
        exact hS3 U_cur W_cur Q₁ Q₂ Q₃
          (lt_of_lt_of_le hU hr_le3) (lt_of_lt_of_le hW hr_le3)
          (lt_of_lt_of_le h1 hr_le3) (lt_of_lt_of_le h2 hr_le3) (lt_of_lt_of_le h3 hr_le3)
    let r_ext_of : ExtIdx → ℝ := fun p => Classical.choose (hEx_ext p)
    have hr_ext_spec := fun p => Classical.choose_spec (hEx_ext p)
    obtain ⟨r_ext, hr_ext_pos, hr_ext_le⟩ := hFinMin r_ext_of (fun p => (hr_ext_spec p).1)

    obtain ⟨r_A, hr_A_pos, hr_A_spec⟩ :=
      hAdj_corner_hull3 U_A A_star V_star hCorner_A.1 hCorner_A.2.1 hCorner_A.2.2
    obtain ⟨r_B, hr_B_pos, hr_B_spec⟩ :=
      hAdj_corner_hull3 U_B B_star V_star hCorner_B.1 hCorner_B.2.1 hCorner_B.2.2

    have hEx_r_clr : ∃ r_clr : ℝ, 0 < r_clr ∧
        r_clr ≤ r_cb ∧ r_clr ≤ r_cl ∧ r_clr ≤ r_cr ∧ r_clr ≤ r_ext ∧
        r_clr ≤ r_A ∧ r_clr ≤ r_B :=
      ⟨min (min (min r_cb r_cl) (min r_cr r_ext)) (min r_A r_B),
       lt_min (lt_min (lt_min hr_cb_pos hr_cl_pos) (lt_min hr_cr_pos hr_ext_pos))
         (lt_min hr_A_pos hr_B_pos),
       le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)),
       le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)),
       le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)),
       le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)),
       le_trans (min_le_right _ _) (min_le_left _ _),
       le_trans (min_le_right _ _) (min_le_right _ _)⟩
    obtain ⟨r_clr, hr_clr_pos, hle_cb, hle_cl, hle_cr, hle_ext, hle_A, hle_B⟩ := hEx_r_clr

    refine ⟨r_clr, hr_clr_pos, ?_⟩
    intro R_cur A_cur B_cur ext_cur hR_len hR_dist hA_dist hB_dist hext_len hext_clen hext_dist ch
    have hCh_dist : ∀ s < m + 2, ‖ch.getD s 0 - ch_star.getD s 0‖ < r_clr := by
      intro s hs
      rw [hCh_getD R_cur A_cur B_cur s hR_len, hCh_getD R_base A_star B_star s rfl]
      by_cases hs0 : s = 0
      · rw [if_pos hs0, if_pos hs0]; exact hB_dist
      · rw [if_neg hs0, if_neg hs0]
        by_cases hsm : s ≤ m
        · rw [if_pos hsm, if_pos hsm]; exact hR_dist (s - 1) (by omega)
        · have hsm1 : s = m + 1 := by omega
          rw [if_neg hsm, if_neg hsm, if_pos hsm1, if_pos hsm1]; exact hA_dist

    have hCh_0 : ch.getD 0 0 = B_cur := by
      rw [hCh_getD R_cur A_cur B_cur 0 hR_len, if_pos rfl]
    have hCh_m1 : ch.getD (m + 1) 0 = A_cur := by
      rw [hCh_getD R_cur A_cur B_cur (m + 1) hR_len,
        if_neg (by omega), if_neg (by omega), if_pos rfl]

    have hExt_all : ∀ c : Fin ext_cur.length,
        let cb : Fin ext_base.length := ⟨c.val, hext_len ▸ c.isLt⟩
        let P_c := ext_cur[c.val]'c.isLt
        let P_b := ext_base[cb.val]'cb.isLt
        P_c.length = P_b.length ∧ 3 ≤ P_c.length ∧
        ∀ k : Fin P_c.length,
          ‖P_c.getD k.val 0 - P_b.getD k.val 0‖ < r_clr ∧
          ‖P_c.getD ((k.val + 1) % P_c.length) 0 -
            P_b.getD ((k.val + 1) % P_b.length) 0‖ < r_clr := by
      intro c
      let cb : Fin ext_base.length := ⟨c.val, hext_len ▸ c.isLt⟩
      let P_c := ext_cur[c.val]'c.isLt
      let P_b := ext_base[cb.val]'cb.isLt
      have hPc_getD : ext_cur.getD c.val [] = P_c :=
        List.getD_eq_getElem ext_cur [] c.isLt
      have hPb_getD : ext_base.getD c.val [] = P_b :=
        List.getD_eq_getElem ext_base [] cb.isLt
      have hlen_cb : P_c.length = P_b.length := by
        have h := hext_clen c.val cb.isLt
        rwa [hPc_getD, hPb_getD] at h
      have h3_b : 3 ≤ P_b.length :=
        (hEmb.2.1 P_b (List.mem_cons_of_mem P_star (List.getElem_mem cb.isLt))).1
      have h3_c : 3 ≤ P_c.length := by rw [hlen_cb]; exact h3_b
      refine ⟨hlen_cb, h3_c, ?_⟩
      intro k
      have hd_idx : ∀ idx < P_b.length,
          ‖P_c.getD idx 0 - P_b.getD idx 0‖ < r_clr := by
        intro idx hidx
        have hidx_raw : idx < (ext_base.getD c.val []).length := by
          rwa [hPb_getD]
        have h := hext_dist c.val cb.isLt idx hidx_raw
        rwa [hPc_getD, hPb_getD] at h
      have hd1 : ‖P_c.getD k.val 0 - P_b.getD k.val 0‖ < r_clr :=
        hd_idx k.val (hlen_cb ▸ k.isLt)
      let k_succ : ℕ := (k.val + 1) % P_b.length
      have hk_succ_eq : (k.val + 1) % P_c.length = k_succ :=
        congrArg (fun n => (k.val + 1) % n) hlen_cb
      have hd2 : ‖P_c.getD ((k.val + 1) % P_c.length) 0 -
          P_b.getD ((k.val + 1) % P_b.length) 0‖ < r_clr := by
        rw [hk_succ_eq]
        exact hd_idx k_succ (Nat.mod_lt _ (by omega))
      exact ⟨hd1, hd2⟩

    refine ⟨?_, ?_, ?_⟩
    · 
      intro P₁ P₂ P₃ hP₁ hP₂ hP₃
      refine ⟨?_, ?_⟩
      · intro r hr
        rw [hR_len] at hr
        let idx : Fin (m + 1) := ⟨r, hr⟩
        have hr_le : r_clr ≤ r_cb_of idx := le_trans hle_cb (hr_cb_le idx)
        exact (hr_cb_spec idx).2 _ _ P₁ P₂ P₃
          (lt_of_lt_of_le (hCh_dist r (by omega)) hr_le)
          (lt_of_lt_of_le (hCh_dist (r + 1) (by omega)) hr_le)
          (lt_of_lt_of_le hP₁ hr_le)
          (lt_of_lt_of_le hP₂ hr_le)
          (lt_of_lt_of_le hP₃ hr_le)
      · intro c
        obtain ⟨hlen_cb, h3_c, hEdges_c⟩ := hExt_all c
        rw [hImgEq _ h3_c, hEdgeUnion_eq]
        rw [Set.disjoint_iUnion_left]
        intro k
        let cb : Fin ext_base.length := ⟨c.val, hext_len ▸ c.isLt⟩
        let kb : Fin (ext_base[cb.val]'cb.isLt).length := ⟨k.val, hlen_cb ▸ k.isLt⟩
        have hr_le : r_clr ≤ r_ext_of ⟨cb, kb⟩ := le_trans hle_ext (hr_ext_le ⟨cb, kb⟩)
        obtain ⟨hd1, hd2⟩ := hEdges_c k
        exact ((hr_ext_spec ⟨cb, kb⟩).2 _ _
          (lt_of_lt_of_le hd1 hr_le) (lt_of_lt_of_le hd2 hr_le)).1 P₁ P₂ P₃
          (lt_of_lt_of_le hP₁ hr_le)
          (lt_of_lt_of_le hP₂ hr_le)
          (lt_of_lt_of_le hP₃ hr_le)
    · 
      intro X_p Y_p hX hY
      refine ⟨?_, ?_, ?_⟩
      · rw [hR_len, hCh_m1]
        exact hr_A_spec (ch.getD m 0) A_cur X_p Y_p
          (lt_of_lt_of_le (hCh_dist m (by omega)) hle_A)
          (lt_of_lt_of_le hA_dist hle_A)
          (lt_of_lt_of_le hX hle_A)
          (lt_of_lt_of_le hY hle_A)
      · intro r hr
        rw [hR_len] at hr
        let idx : Fin m := ⟨r, hr⟩
        have hr_le : r_clr ≤ r_cl_of idx := le_trans hle_cl (hr_cl_le idx)
        exact (hr_cl_spec idx).2 _ _ A_cur X_p Y_p
          (lt_of_lt_of_le (hCh_dist r (by omega)) hr_le)
          (lt_of_lt_of_le (hCh_dist (r + 1) (by omega)) hr_le)
          (lt_of_lt_of_le hA_dist hr_le)
          (lt_of_lt_of_le hX hr_le)
          (lt_of_lt_of_le hY hr_le)
      · intro c
        obtain ⟨hlen_cb, h3_c, hEdges_c⟩ := hExt_all c
        rw [hImgEq _ h3_c, hEdgeUnion_eq]
        rw [Set.disjoint_iUnion_left]
        intro k
        let cb : Fin ext_base.length := ⟨c.val, hext_len ▸ c.isLt⟩
        let kb : Fin (ext_base[cb.val]'cb.isLt).length := ⟨k.val, hlen_cb ▸ k.isLt⟩
        have hr_le : r_clr ≤ r_ext_of ⟨cb, kb⟩ := le_trans hle_ext (hr_ext_le ⟨cb, kb⟩)
        obtain ⟨hd1, hd2⟩ := hEdges_c k
        exact ((hr_ext_spec ⟨cb, kb⟩).2 _ _
          (lt_of_lt_of_le hd1 hr_le) (lt_of_lt_of_le hd2 hr_le)).2.1 A_cur X_p Y_p
          (lt_of_lt_of_le hA_dist hr_le)
          (lt_of_lt_of_le hX hr_le)
          (lt_of_lt_of_le hY hr_le)
    · 
      intro X_p Y_p hX hY
      have hSetEq : ({X_p, Y_p, B_cur} : Set R3) = ({B_cur, X_p, Y_p} : Set R3) := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hSetEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [hCh_0, segment_symm ℝ B_cur (ch.getD 1 0)]
        exact hr_B_spec (ch.getD 1 0) B_cur X_p Y_p
          (lt_of_lt_of_le (hCh_dist 1 (by omega)) hle_B)
          (lt_of_lt_of_le hB_dist hle_B)
          (lt_of_lt_of_le hX hle_B)
          (lt_of_lt_of_le hY hle_B)
      · intro r hr0 hr
        rw [hR_len] at hr
        let idx : Fin m := ⟨r - 1, by omega⟩
        have hr_le : r_clr ≤ r_cr_of idx := le_trans hle_cr (hr_cr_le idx)
        have hs1 : idx.val + 1 = r := by dsimp [idx]; omega
        have hs2 : idx.val + 2 = r + 1 := by dsimp [idx]; omega
        have hd_r1 : ‖ch.getD r 0 - ch_star.getD (idx.val + 1) 0‖ < r_clr := by
          rw [hs1]; exact hCh_dist r (by omega)
        have hd_r2 : ‖ch.getD (r + 1) 0 - ch_star.getD (idx.val + 2) 0‖ < r_clr := by
          rw [hs2]; exact hCh_dist (r + 1) (by omega)
        exact (hr_cr_spec idx).2 (ch.getD r 0) (ch.getD (r + 1) 0) B_cur X_p Y_p
          (lt_of_lt_of_le hd_r1 hr_le)
          (lt_of_lt_of_le hd_r2 hr_le)
          (lt_of_lt_of_le hB_dist hr_le)
          (lt_of_lt_of_le hX hr_le)
          (lt_of_lt_of_le hY hr_le)
      · intro c
        obtain ⟨hlen_cb, h3_c, hEdges_c⟩ := hExt_all c
        rw [hImgEq _ h3_c, hEdgeUnion_eq]
        rw [Set.disjoint_iUnion_left]
        intro k
        let cb : Fin ext_base.length := ⟨c.val, hext_len ▸ c.isLt⟩
        let kb : Fin (ext_base[cb.val]'cb.isLt).length := ⟨k.val, hlen_cb ▸ k.isLt⟩
        have hr_le : r_clr ≤ r_ext_of ⟨cb, kb⟩ := le_trans hle_ext (hr_ext_le ⟨cb, kb⟩)
        obtain ⟨hd1, hd2⟩ := hEdges_c k
        exact ((hr_ext_spec ⟨cb, kb⟩).2 _ _
          (lt_of_lt_of_le hd1 hr_le) (lt_of_lt_of_le hd2 hr_le)).2.2 B_cur X_p Y_p
          (lt_of_lt_of_le hB_dist hr_le)
          (lt_of_lt_of_le hX hr_le)
          (lt_of_lt_of_le hY hr_le)

  
  exact ⟨hConj1, hConj2, hConj3⟩

