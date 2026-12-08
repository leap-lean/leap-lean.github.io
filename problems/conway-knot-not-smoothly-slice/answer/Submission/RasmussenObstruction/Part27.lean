import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part26

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem saddle_exterior_chains_and_model_cycles (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ) (δ_win : ℝ)
    (hk : k = 2 ∨ k = 3)
    (bdyEdges : Fin (2 * k) → ℕ × ℕ)
    (lowRuns highRuns : Fin k → List ℕ)
    (hBdy : ∀ w, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → (X w).2 = 0)
    (hTriV : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧
      T.2.2 < hexPolarNumVerts R ∧ List.Nodup [T.1, T.2.1, T.2.2])
    (hDirNd : (hexPolarDirEdges R).Nodup)
    (hv₀ : v₀ < hexPolarNumIntVerts R)
    (hδ_pos : 0 < δ_win) (hδ_lt : δ_win < (X v₀).2)
    (h_sep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|)
    (hBdyInj : Function.Injective bdyEdges)
    (hBdyProps : ∀ s : Fin (2 * k),
      (bdyEdges s).1 < hexPolarNumVerts R ∧ (bdyEdges s).2 < hexPolarNumVerts R ∧
      (bdyEdges s).1 ≠ v₀ ∧ (bdyEdges s).2 ≠ v₀ ∧
      (X v₀).2 + δ_win < (X (bdyEdges s).1).2 ∧ (X (bdyEdges s).2).2 < (X v₀).2 - δ_win)
    (hRunsProps : ∀ j : Fin k,
      1 ≤ (lowRuns j).length ∧ 1 ≤ (highRuns j).length ∧
      (lowRuns j).Nodup ∧ (highRuns j).Nodup ∧
      (lowRuns j).getD 0 0 = (bdyEdges ⟨2 * j.val, by omega⟩).2)
    (hRunsDisj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      List.Disjoint (lowRuns j₁) (lowRuns j₂) ∧ List.Disjoint (highRuns j₁) (highRuns j₂))
    (hBdyStarIn : ∀ T ∈ hexPolarTriangles R, ∀ e ∈ [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)],
      v₀ ∉ [e.1, e.2] → (X v₀).2 < (X e.1).2 → (X e.2).2 < (X v₀).2 →
      (v₀ ∈ [T.1, T.2.1, T.2.2] ↔ ∃ j : Fin k, e = bdyEdges ⟨2 * j.val, by omega⟩))
    (hBdyStarOut : ∀ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] →
      ∀ j : Fin k,
        ((bdyEdges ⟨2 * j.val + 1, by omega⟩).2, (bdyEdges ⟨2 * j.val + 1, by omega⟩).1) ∉
          [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)])
    (hStar_m :
      let t₀_m := (X v₀).2 - δ_win / 2
      (∀ e ∈ activeMeshEdges R X t₀_m,
        v₀ ∈ [e.1, e.2] ↔ ∃ j : Fin k, ∃ u ∈ lowRuns j, e = (v₀, u)) ∧
      (∀ j : Fin k, ∀ u ∈ lowRuns j, (v₀, u) ∈ activeMeshEdges R X t₀_m) ∧
      (∀ j : Fin k,
        nextActiveEdge R X t₀_m (bdyEdges ⟨2 * j.val, by omega⟩) =
          (v₀, (lowRuns j).getD 0 0) ∧
        (∀ r : ℕ, r + 1 < (lowRuns j).length →
          nextActiveEdge R X t₀_m (v₀, (lowRuns j).getD r 0) =
            (v₀, (lowRuns j).getD (r + 1) 0)) ∧
        nextActiveEdge R X t₀_m (v₀, (lowRuns j).getD ((lowRuns j).length - 1) 0) =
          bdyEdges ⟨2 * j.val + 1, by omega⟩))
    (hStar_p :
      let t₀_p := (X v₀).2 + δ_win / 2
      (∀ e ∈ activeMeshEdges R X t₀_p,
        v₀ ∈ [e.1, e.2] ↔ ∃ j_hi : Fin k, ∃ w ∈ highRuns j_hi, e = (w, v₀)) ∧
      (∀ j_hi : Fin k, ∀ w ∈ highRuns j_hi, (w, v₀) ∈ activeMeshEdges R X t₀_p) ∧
      (∀ j_in : Fin k,
        let j_hi : Fin k := ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
        let hrRev := (highRuns j_hi).reverse
        nextActiveEdge R X t₀_p (bdyEdges ⟨2 * j_in.val, by omega⟩) =
          (hrRev.getD 0 0, v₀) ∧
        (∀ r : ℕ, r + 1 < hrRev.length →
          nextActiveEdge R X t₀_p (hrRev.getD r 0, v₀) =
            (hrRev.getD (r + 1) 0, v₀)) ∧
        nextActiveEdge R X t₀_p (hrRev.getD (hrRev.length - 1) 0, v₀) =
          bdyEdges ⟨2 * j_hi.val + 1, by omega⟩))
    (hEmb_m : IsEmbeddedPolygonalLink (rawSlicePolys R X ((X v₀).2 - δ_win / 2)))
    (hSlice_m :
      let t := (X v₀).2 - δ_win / 2
      let eds := activeMeshEdges R X t
      let nxt := nextActiveEdge R X t
      let cycs := rawSliceEdgeCycles R X t
      eds.Nodup ∧
      (∀ e : ℕ × ℕ, e ∈ eds ↔ e ∈ hexPolarDirEdges R ∧ (X e.1).2 > t ∧ t > (X e.2).2) ∧
      (∀ e ∈ eds, nxt e ∈ eds ∧ (e, nxt e) ∈ activeTransitionPairs R X t ∧
        sublevelCompIdx R X t e.2 = sublevelCompIdx R X t (nxt e).2) ∧
      (∀ e₁ ∈ eds, ∀ e₂ ∈ eds, nxt e₁ = nxt e₂ → e₁ = e₂) ∧
      (∀ C ∈ cycs, 1 ≤ C.length ∧ C.Nodup ∧ (∀ e ∈ C, e ∈ eds) ∧
        (∀ idx < C.length, C.getD ((idx + 1) % C.length) (0, 0) = nxt (C.getD idx (0, 0))) ∧
        (∀ e ∈ C, sublevelCompIdx R X t e.2 = sublevelCompIdx R X t (C.getD 0 (0, 0)).2)) ∧
      (∀ i₁ < cycs.length, ∀ i₂ < cycs.length, i₁ ≠ i₂ →
        List.Disjoint (cycs.getD i₁ []) (cycs.getD i₂ [])) ∧
      (∀ e ∈ eds, ∃ C ∈ cycs, e ∈ C))
    (hSlice_p :
      let t := (X v₀).2 + δ_win / 2
      let eds := activeMeshEdges R X t
      let nxt := nextActiveEdge R X t
      let cycs := rawSliceEdgeCycles R X t
      eds.Nodup ∧
      (∀ e : ℕ × ℕ, e ∈ eds ↔ e ∈ hexPolarDirEdges R ∧ (X e.1).2 > t ∧ t > (X e.2).2) ∧
      (∀ e ∈ eds, nxt e ∈ eds ∧ (e, nxt e) ∈ activeTransitionPairs R X t ∧
        sublevelCompIdx R X t e.2 = sublevelCompIdx R X t (nxt e).2) ∧
      (∀ e₁ ∈ eds, ∀ e₂ ∈ eds, nxt e₁ = nxt e₂ → e₁ = e₂) ∧
      (∀ C ∈ cycs, 1 ≤ C.length ∧ C.Nodup ∧ (∀ e ∈ C, e ∈ eds) ∧
        (∀ idx < C.length, C.getD ((idx + 1) % C.length) (0, 0) = nxt (C.getD idx (0, 0))) ∧
        (∀ e ∈ C, sublevelCompIdx R X t e.2 = sublevelCompIdx R X t (C.getD 0 (0, 0)).2)) ∧
      (∀ i₁ < cycs.length, ∀ i₂ < cycs.length, i₁ ≠ i₂ →
        List.Disjoint (cycs.getD i₁ []) (cycs.getD i₂ [])) ∧
      (∀ e ∈ eds, ∃ C ∈ cycs, e ∈ C)) :
    let tStar := (X v₀).2
    let t₀_m := tStar - δ_win / 2
    let t₀_p := tStar + δ_win / 2
    let inSurf_m : Fin k → ℕ := fun j => sublevelCompIdx R X t₀_m ((lowRuns j).getD 0 0)
    ∃ (nextIn : Equiv.Perm (Fin k))
      (extChains : Fin k → List (ℕ × ℕ))
      (bgCycles : List (List (ℕ × ℕ))),
      let bgScs_m : List ℕ := bgCycles.map (fun cyc =>
        match cyc with | [] => 0 | e :: _ => sublevelCompIdx R X t₀_m e.2)
      (∀ j : Fin k,
        2 ≤ (extChains j).length ∧
        (extChains j).getD 0 (0, 0) = bdyEdges ⟨2 * j.val + 1, by omega⟩ ∧
        (extChains j).getD ((extChains j).length - 1) (0, 0) =
          bdyEdges ⟨2 * (nextIn j).val, by omega⟩ ∧
        (∀ idx : ℕ, idx < (extChains j).length →
          let e := (extChains j).getD idx (0, 0)
          e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R ∧
          v₀ ∉ [e.1, e.2] ∧ tStar < (X e.1).2 ∧ (X e.2).2 < tStar ∧
          (0 < idx → idx + 1 < (extChains j).length → ∀ s : Fin (2 * k), e ≠ bdyEdges s)) ∧
        (∀ idx : ℕ, idx + 1 < (extChains j).length →
          ∃ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] ∧
            ((extChains j).getD idx (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
            ((extChains j).getD idx (0, 0)).2 ∈ [T.1, T.2.1, T.2.2] ∧
            ((extChains j).getD (idx + 1) (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
            ((extChains j).getD (idx + 1) (0, 0)).2 ∈ [T.1, T.2.1, T.2.2])) ∧
      bgScs_m.length = bgCycles.length ∧
      (∀ cyc ∈ bgCycles,
        3 ≤ cyc.length ∧ cyc.Nodup ∧
        (∀ e ∈ cyc, e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R ∧
          v₀ ∉ [e.1, e.2] ∧ tStar < (X e.1).2 ∧ (X e.2).2 < tStar ∧
          ∀ s : Fin (2 * k), e ≠ bdyEdges s) ∧
        (∀ idx : ℕ, idx < cyc.length →
          ∃ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] ∧
            (cyc.getD idx (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
            (cyc.getD idx (0, 0)).2 ∈ [T.1, T.2.1, T.2.2] ∧
            (cyc.getD ((idx + 1) % cyc.length) (0, 0)).1 ∈ [T.1, T.2.1, T.2.2] ∧
            (cyc.getD ((idx + 1) % cyc.length) (0, 0)).2 ∈ [T.1, T.2.1, T.2.2])) ∧
      (∀ j₁ j₂ : Fin k, ∀ idx₁ < (extChains j₁).length, ∀ idx₂ < (extChains j₂).length,
        (extChains j₁).getD idx₁ (0, 0) = (extChains j₂).getD idx₂ (0, 0) →
        j₁ = j₂ ∧ idx₁ = idx₂) ∧
      (∀ j : Fin k, ∀ e ∈ extChains j, ∀ cyc ∈ bgCycles, e ∉ cyc) ∧
      (∀ c₁ < bgCycles.length, ∀ c₂ < bgCycles.length, c₁ ≠ c₂ →
        List.Disjoint (bgCycles.getD c₁ []) (bgCycles.getD c₂ [])) ∧
      (∀ j : Fin k, inSurf_m (nextIn j) = inSurf_m j) ∧
      (∀ orb_m : List (List (Fin k)),
        (∀ L ∈ orb_m, 1 ≤ L.length ∧ L.Nodup ∧
          ∀ idx < L.length, L.getD ((idx + 1) % L.length) ⟨0, by omega⟩ =
            nextIn (L.getD idx ⟨0, by omega⟩)) →
        (∀ j : Fin k, ∃! c : Fin orb_m.length, j ∈ orb_m[c.val]'c.isLt) →
        let cycs_m_mod : List (List (ℕ × ℕ)) :=
          (orb_m.map (fun L => L.flatMap (fun j =>
            ((lowRuns j).map (fun u => (v₀, u))) ++ extChains j))) ++ bgCycles
        (∀ C' ∈ cycs_m_mod,
          1 ≤ C'.length ∧ C'.Nodup ∧ (∀ e ∈ C', e ∈ activeMeshEdges R X t₀_m) ∧
          (∀ idx < C'.length,
            C'.getD ((idx + 1) % C'.length) (0, 0) = nextActiveEdge R X t₀_m (C'.getD idx (0, 0)))) ∧
        (∀ i₁ < cycs_m_mod.length, ∀ i₂ < cycs_m_mod.length, i₁ ≠ i₂ →
          List.Disjoint (cycs_m_mod.getD i₁ []) (cycs_m_mod.getD i₂ [])) ∧
        (∀ e ∈ activeMeshEdges R X t₀_m, ∃ C' ∈ cycs_m_mod, e ∈ C')) ∧
      (∀ orb_p : List (List (Fin k)),
        (∀ L ∈ orb_p, 1 ≤ L.length ∧ L.Nodup ∧
          ∀ idx < L.length, L.getD ((idx + 1) % L.length) ⟨0, by omega⟩ =
            nextIn ⟨((L.getD idx ⟨0, by omega⟩).val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) →
        (∀ j : Fin k, ∃! c : Fin orb_p.length, j ∈ orb_p[c.val]'c.isLt) →
        let cycs_p_mod : List (List (ℕ × ℕ)) :=
          (orb_p.map (fun L => L.flatMap (fun j_in =>
            let j_hi : Fin k := ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
            ((highRuns j_hi).reverse.map (fun w => (w, v₀))) ++ extChains j_hi))) ++ bgCycles
        (∀ C' ∈ cycs_p_mod,
          1 ≤ C'.length ∧ C'.Nodup ∧ (∀ e ∈ C', e ∈ activeMeshEdges R X t₀_p) ∧
          (∀ idx < C'.length,
            C'.getD ((idx + 1) % C'.length) (0, 0) = nextActiveEdge R X t₀_p (C'.getD idx (0, 0)))) ∧
        (∀ i₁ < cycs_p_mod.length, ∀ i₂ < cycs_p_mod.length, i₁ ≠ i₂ →
          List.Disjoint (cycs_p_mod.getD i₁ []) (cycs_p_mod.getD i₂ [])) ∧
        (∀ e ∈ activeMeshEdges R X t₀_p, ∃ C' ∈ cycs_p_mod, e ∈ C')) :=
by
  intro tStar t₀_m t₀_p inSurf_m
  have cdec_iff : ∀ (P : Prop), (@decide P (Classical.propDecidable _) = true) ↔ P :=
    fun P => @decide_eq_true_iff P (Classical.propDecidable _)
  have cdec_eq : ∀ {P Q : Prop}, (P ↔ Q) →
      @decide P (Classical.propDecidable _) = @decide Q (Classical.propDecidable _) := by
    intro P Q h
    apply Bool.eq_iff_iff.mpr
    rw [cdec_iff, cdec_iff]
    exact h
  have find?_congr_mem : ∀ {α : Type} (xs : List α) (p₁ p₂ : α → Bool),
      (∀ x ∈ xs, p₁ x = p₂ x) → xs.find? p₁ = xs.find? p₂ := by
    intro α xs p₁ p₂ h
    induction xs with
    | nil => rfl
    | cons a as ih =>
        simp only [List.find?_cons]
        rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

  have getD_append_lo : ∀ {α : Type} (A B : List α) (idx : ℕ) (d : α),
      idx < A.length → (A ++ B).getD idx d = A.getD idx d := by
    intro α A B idx d
    induction A generalizing idx with
    | nil => intro h; simp at h
    | cons _ as ih =>
        intro h
        simp only [List.length_cons] at h
        cases idx with
        | zero => rfl
        | succ m => exact ih m (by omega)

  have getD_append_hi : ∀ {α : Type} (A B : List α) (idx : ℕ) (d : α),
      A.length ≤ idx → (A ++ B).getD idx d = B.getD (idx - A.length) d := by
    intro α A B idx d
    induction A generalizing idx with
    | nil => intro _; simp
    | cons _ as ih =>
        intro h
        simp only [List.length_cons] at h
        cases idx with
        | zero => omega
        | succ m =>
            have hsub : m + 1 - (as.length + 1) = m - as.length := by omega
            simpa [List.length_cons, hsub] using ih m (by omega)

  have getD_map : ∀ {α β : Type} (f : α → β) (L : List α) (idx : ℕ) (d : α) (d' : β),
      idx < L.length → (L.map f).getD idx d' = f (L.getD idx d) := by
    intro α β f L idx d d' h
    have hm : idx < (L.map f).length := by simpa using h
    rw [List.getD_eq_getElem _ d' hm, List.getD_eq_getElem L d h, List.getElem_map]

  have getD_mem : ∀ {α : Type} (L : List α) (idx : ℕ) (d : α),
      idx < L.length → L.getD idx d ∈ L := by
    intro α L idx d h
    rw [List.getD_eq_getElem L d h]
    exact List.getElem_mem h

  have hNotMemPair : ∀ {x a b : ℕ}, x ∉ [a, b] ↔ a ≠ x ∧ b ≠ x := by
    intro x a b
    simp [ne_comm]

  
  have hIntSep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ →
      (X u).2 < tStar - δ_win ∨ tStar + δ_win < (X u).2 := by
    intro u hu hne
    have h := h_sep u hu hne
    by_contra hcontr
    push_neg at hcontr
    have hlt_self : |(X u).2 - tStar| < |(X u).2 - tStar| :=
      lt_of_le_of_lt (abs_le.mpr ⟨by dsimp only [tStar] at hcontr ⊢; linarith,
                                  by dsimp only [tStar] at hcontr ⊢; linarith⟩) h
    exact lt_irrefl _ hlt_self

  have hGap : ∀ u < hexPolarNumVerts R, u ≠ v₀ →
      (X u).2 < tStar - δ_win ∨ tStar + δ_win < (X u).2 := by
    intro u hu hne
    by_cases hu_int : u < hexPolarNumIntVerts R
    · exact hIntSep u hu_int hne
    · left
      have h0 := hBdy u (by omega) hu
      dsimp only [tStar]
      linarith

  let triEdges : ℕ × ℕ × ℕ → List (ℕ × ℕ) :=
    fun T => [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)]

  have hTriEdgeVerts : ∀ (T : ℕ × ℕ × ℕ) (d : ℕ × ℕ),
      d ∈ triEdges T → d.1 ∈ [T.1, T.2.1, T.2.2] ∧ d.2 ∈ [T.1, T.2.1, T.2.2] := by
    intro T d hd
    simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp

  have hDirVerts : ∀ e ∈ hexPolarDirEdges R,
      e.1 < hexPolarNumVerts R ∧ e.2 < hexPolarNumVerts R := by
    intro e he
    unfold hexPolarDirEdges at he
    rcases List.mem_flatMap.mp he with ⟨T, hT, heT⟩
    rcases hTriV T hT with ⟨h1, h2, h3, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at heT
    rcases heT with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩

  have hTriUnique : ∀ {T₁ T₂ : ℕ × ℕ × ℕ} {e : ℕ × ℕ},
      T₁ ∈ hexPolarTriangles R → T₂ ∈ hexPolarTriangles R →
      e ∈ triEdges T₁ → e ∈ triEdges T₂ → T₁ = T₂ := by
    intro T₁ T₂ e hT₁ hT₂ he₁ he₂
    have hPW : (hexPolarTriangles R).Pairwise (Function.onFun List.Disjoint triEdges) := by
      have hnd := hDirNd
      unfold hexPolarDirEdges at hnd
      exact (List.nodup_flatMap.mp hnd).2
    rcases List.mem_iff_getElem.mp hT₁ with ⟨i₁, hi₁, rfl⟩
    rcases List.mem_iff_getElem.mp hT₂ with ⟨i₂, hi₂, rfl⟩
    by_cases hij : i₁ = i₂
    · subst hij; rfl
    · exfalso
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hdisj := List.pairwise_iff_getElem.mp hPW i₁ i₂ hi₁ hi₂ hlt
        exact List.disjoint_left.mp hdisj he₁ he₂
      · have hdisj := List.pairwise_iff_getElem.mp hPW i₂ i₁ hi₂ hi₁ hgt
        exact List.disjoint_left.mp hdisj he₂ he₁

  let eds_m := activeMeshEdges R X t₀_m
  let nxt_m := nextActiveEdge R X t₀_m
  let cycs_m := rawSliceEdgeCycles R X t₀_m
  let eds_p := activeMeshEdges R X t₀_p
  let nxt_p := nextActiveEdge R X t₀_p
  let sc_m := sublevelCompIdx R X t₀_m

  have hExtEdge_m : ∀ e : ℕ × ℕ,
      (e ∈ eds_m ∧ v₀ ∉ [e.1, e.2]) ↔
        (e ∈ hexPolarDirEdges R ∧ v₀ ∉ [e.1, e.2] ∧ tStar < (X e.1).2 ∧ (X e.2).2 < tStar) := by
    intro e
    constructor
    · rintro ⟨he, hv₀⟩
      rcases (hSlice_m.2.1 e).mp he with ⟨hdir, h1, h2⟩
      rcases hDirVerts e hdir with ⟨hv1, hv2⟩
      rcases hNotMemPair.mp hv₀ with ⟨hne1, hne2⟩
      have ht1 : tStar < (X e.1).2 := by
        rcases hGap e.1 hv1 hne1 with hlo | hhi <;> (dsimp only [t₀_m, tStar] at *; linarith)
      have ht2 : (X e.2).2 < tStar := by
        rcases hGap e.2 hv2 hne2 with hlo | hhi <;> (dsimp only [t₀_m, tStar] at *; linarith)
      exact ⟨hdir, hv₀, ht1, ht2⟩
    · rintro ⟨hdir, hv₀, ht1, ht2⟩
      rcases hDirVerts e hdir with ⟨hv1, hv2⟩
      rcases hNotMemPair.mp hv₀ with ⟨hne1, hne2⟩
      have h1 : (X e.1).2 > t₀_m := by
        rcases hGap e.1 hv1 hne1 with hlo | hhi <;> (dsimp only [t₀_m, tStar] at *; linarith)
      have h2 : t₀_m > (X e.2).2 := by
        rcases hGap e.2 hv2 hne2 with hlo | hhi <;> (dsimp only [t₀_m, tStar] at *; linarith)
      exact ⟨(hSlice_m.2.1 e).mpr ⟨hdir, h1, h2⟩, hv₀⟩

  have hExtEdge_p : ∀ e : ℕ × ℕ,
      (e ∈ eds_p ∧ v₀ ∉ [e.1, e.2]) ↔
        (e ∈ hexPolarDirEdges R ∧ v₀ ∉ [e.1, e.2] ∧ tStar < (X e.1).2 ∧ (X e.2).2 < tStar) := by
    intro e
    constructor
    · rintro ⟨he, hv₀⟩
      rcases (hSlice_p.2.1 e).mp he with ⟨hdir, h1, h2⟩
      rcases hDirVerts e hdir with ⟨hv1, hv2⟩
      rcases hNotMemPair.mp hv₀ with ⟨hne1, hne2⟩
      have ht1 : tStar < (X e.1).2 := by
        rcases hGap e.1 hv1 hne1 with hlo | hhi <;> (dsimp only [t₀_p, tStar] at *; linarith)
      have ht2 : (X e.2).2 < tStar := by
        rcases hGap e.2 hv2 hne2 with hlo | hhi <;> (dsimp only [t₀_p, tStar] at *; linarith)
      exact ⟨hdir, hv₀, ht1, ht2⟩
    · rintro ⟨hdir, hv₀, ht1, ht2⟩
      rcases hDirVerts e hdir with ⟨hv1, hv2⟩
      rcases hNotMemPair.mp hv₀ with ⟨hne1, hne2⟩
      have h1 : (X e.1).2 > t₀_p := by
        rcases hGap e.1 hv1 hne1 with hlo | hhi <;> (dsimp only [t₀_p, tStar] at *; linarith)
      have h2 : t₀_p > (X e.2).2 := by
        rcases hGap e.2 hv2 hne2 with hlo | hhi <;> (dsimp only [t₀_p, tStar] at *; linarith)
      exact ⟨(hSlice_p.2.1 e).mpr ⟨hdir, h1, h2⟩, hv₀⟩

  have unpack_trans : ∀ (t : ℝ) (e e' : ℕ × ℕ),
      (e, e') ∈ activeTransitionPairs R X t →
      ∃ T ∈ hexPolarTriangles R,
        e ∈ triEdges T ∧
        (triEdges T).find? (fun d =>
          @decide ((X d.1).2 < t ∧ t < (X d.2).2) (Classical.propDecidable _)) =
          some (e'.2, e'.1) := by
    intro t e e' hmem
    unfold activeTransitionPairs at hmem
    rcases List.mem_filterMap.mp hmem with ⟨T, hT, hmatch⟩
    dsimp only at hmatch
    generalize hIn : ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] : List (ℕ × ℕ)).find?
      (fun d => @decide ((X d.1).2 > t ∧ t > (X d.2).2) (Classical.propDecidable _)) = oIn at hmatch
    generalize hOut : ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] : List (ℕ × ℕ)).find?
      (fun d => @decide ((X d.1).2 < t ∧ t < (X d.2).2) (Classical.propDecidable _)) = oOut at hmatch
    cases oIn with
    | none => simp at hmatch
    | some xy =>
        rcases xy with ⟨x, y⟩
        cases oOut with
        | none => simp at hmatch
        | some zw =>
            rcases zw with ⟨z, w⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
            rcases hmatch with ⟨rfl, rfl⟩
            exact ⟨T, hT, List.mem_of_find?_eq_some hIn, hOut⟩

  have hExtStepFull : ∀ e ∈ eds_m, v₀ ∉ [e.1, e.2] →
      (∀ j : Fin k, e ≠ bdyEdges ⟨2 * j.val, by omega⟩) →
      nxt_p e = nxt_m e ∧
      v₀ ∉ [(nxt_m e).1, (nxt_m e).2] ∧
      (∀ j : Fin k, nxt_m e ≠ bdyEdges ⟨2 * j.val + 1, by omega⟩) ∧
      (∃ T ∈ hexPolarTriangles R, v₀ ∉ [T.1, T.2.1, T.2.2] ∧
        e.1 ∈ [T.1, T.2.1, T.2.2] ∧ e.2 ∈ [T.1, T.2.1, T.2.2] ∧
        (nxt_m e).1 ∈ [T.1, T.2.1, T.2.2] ∧
        (nxt_m e).2 ∈ [T.1, T.2.1, T.2.2]) := by
    intro e he_m hv₀_e hNotIn
    rcases (hExtEdge_m e).mp ⟨he_m, hv₀_e⟩ with ⟨hdir, _, ht1, ht2⟩
    have he_p : e ∈ eds_p := ((hExtEdge_p e).mpr ⟨hdir, hv₀_e, ht1, ht2⟩).1
    obtain ⟨T₁, hT₁, he_T₁, hOut_m⟩ :=
      unpack_trans t₀_m e (nxt_m e) (hSlice_m.2.2.1 e he_m).2.1
    obtain ⟨T₂, hT₂, he_T₂, hOut_p⟩ :=
      unpack_trans t₀_p e (nxt_p e) (hSlice_p.2.2.1 e he_p).2.1
    have hT_eq : T₂ = T₁ := hTriUnique hT₂ hT₁ he_T₂ he_T₁
    rw [hT_eq] at hOut_p
    have hv₀_T₁ : v₀ ∉ [T₁.1, T₁.2.1, T₁.2.2] := by
      intro hvT
      rcases (hBdyStarIn T₁ hT₁ e he_T₁ hv₀_e ht1 ht2).mp hvT with ⟨j, hj⟩
      exact hNotIn j hj
    have h_e_verts := hTriEdgeVerts T₁ e he_T₁
    have h_rev_mem : ((nxt_m e).2, (nxt_m e).1) ∈ triEdges T₁ :=
      List.mem_of_find?_eq_some hOut_m
    have h_nxt_verts := hTriEdgeVerts T₁ ((nxt_m e).2, (nxt_m e).1) h_rev_mem
    have hv₀_nxt : v₀ ∉ [(nxt_m e).1, (nxt_m e).2] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h)
      · exact hv₀_T₁ (h ▸ h_nxt_verts.2)
      · exact hv₀_T₁ (h ▸ h_nxt_verts.1)
    have hNotOut : ∀ j : Fin k, nxt_m e ≠ bdyEdges ⟨2 * j.val + 1, by omega⟩ := by
      intro j heq
      apply hBdyStarOut T₁ hT₁ hv₀_T₁ j
      rw [← heq]
      exact h_rev_mem
    have hFindEq : (triEdges T₁).find?
        (fun d => @decide ((X d.1).2 < t₀_m ∧ t₀_m < (X d.2).2) (Classical.propDecidable _)) =
        (triEdges T₁).find?
        (fun d => @decide ((X d.1).2 < t₀_p ∧ t₀_p < (X d.2).2) (Classical.propDecidable _)) := by
      apply find?_congr_mem
      intro d hd
      rcases hTriEdgeVerts T₁ d hd with ⟨hd1_T, hd2_T⟩
      rcases hTriV T₁ hT₁ with ⟨hvT1, hvT2, hvT3, _⟩
      have hd1_lt : d.1 < hexPolarNumVerts R := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd1_T
        rcases hd1_T with h | h | h <;> (rw [h]; assumption)
      have hd2_lt : d.2 < hexPolarNumVerts R := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd2_T
        rcases hd2_T with h | h | h <;> (rw [h]; assumption)
      have hd1_ne : d.1 ≠ v₀ := fun h => hv₀_T₁ (h ▸ hd1_T)
      have hd2_ne : d.2 ≠ v₀ := fun h => hv₀_T₁ (h ▸ hd2_T)
      apply cdec_eq
      constructor
      · rintro ⟨ha, hb⟩
        refine ⟨?_, ?_⟩
        · rcases hGap d.1 hd1_lt hd1_ne with hlo | hhi <;> (dsimp only [t₀_m, t₀_p, tStar] at *; linarith)
        · rcases hGap d.2 hd2_lt hd2_ne with hlo | hhi <;> (dsimp only [t₀_m, t₀_p, tStar] at *; linarith)
      · rintro ⟨ha, hb⟩
        refine ⟨?_, ?_⟩
        · rcases hGap d.1 hd1_lt hd1_ne with hlo | hhi <;> (dsimp only [t₀_m, t₀_p, tStar] at *; linarith)
        · rcases hGap d.2 hd2_lt hd2_ne with hlo | hhi <;> (dsimp only [t₀_m, t₀_p, tStar] at *; linarith)
    have hSomeEq : some ((nxt_m e).2, (nxt_m e).1) = some ((nxt_p e).2, (nxt_p e).1) := by
      rw [← hOut_m, ← hOut_p, hFindEq]
    simp only [Option.some.injEq, Prod.mk.injEq] at hSomeEq
    have hNxtEq : nxt_p e = nxt_m e := Prod.ext hSomeEq.2.symm hSomeEq.1.symm
    exact ⟨hNxtEq, hv₀_nxt, hNotOut,
      ⟨T₁, hT₁, hv₀_T₁, h_e_verts.1, h_e_verts.2, h_nxt_verts.2, h_nxt_verts.1⟩⟩

  
  have hCycLen3 : ∀ C ∈ cycs_m, 3 ≤ C.length := by
    intro C hC
    have hP : C.map (plLevelPt X t₀_m) ∈ rawSlicePolys R X t₀_m :=
      List.mem_map.mpr ⟨C, hC, rfl⟩
    have h3 : 3 ≤ (C.map (plLevelPt X t₀_m)).length := (hEmb_m.2.1 _ hP).1
    rwa [List.length_map] at h3

  have iter_mem : ∀ (m : ℕ) {e : ℕ × ℕ}, e ∈ eds_m → (nxt_m^[m]) e ∈ eds_m := by
    intro m
    induction m with
    | zero => intro e he; exact he
    | succ m ih =>
        intro e he
        rw [Function.iterate_succ_apply']
        exact (hSlice_m.2.2.1 _ (ih he)).1

  have iter_sc : ∀ (m : ℕ) {e : ℕ × ℕ}, e ∈ eds_m →
      sc_m ((nxt_m^[m]) e).2 = sc_m e.2 := by
    intro m
    induction m with
    | zero => intro e _; rfl
    | succ m ih =>
        intro e he
        have hstep_sc : sc_m ((nxt_m^[m]) e).2 = sc_m (nxt_m ((nxt_m^[m]) e)).2 :=
          (hSlice_m.2.2.1 _ (iter_mem m he)).2.2
        rw [Function.iterate_succ_apply', ← hstep_sc, ih he]

  have iter_inj : ∀ (m : ℕ) {e₁ e₂ : ℕ × ℕ},
      e₁ ∈ eds_m → e₂ ∈ eds_m → (nxt_m^[m]) e₁ = (nxt_m^[m]) e₂ → e₁ = e₂ := by
    intro m
    induction m with
    | zero => intro e₁ e₂ _ _ h; exact h
    | succ m ih =>
        intro e₁ e₂ h1 h2 heq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
        exact ih h1 h2 (hSlice_m.2.2.2.1 _ (iter_mem m h1) _ (iter_mem m h2) heq)

  have cyc_iter : ∀ {C : List (ℕ × ℕ)}, C ∈ cycs_m → ∀ {i₀ : ℕ}, i₀ < C.length →
      ∀ m : ℕ, C.getD ((i₀ + m) % C.length) (0, 0) = (nxt_m^[m]) (C.getD i₀ (0, 0)) := by
    intro C hC i₀ hi₀ m
    have hp_pos : 0 < C.length := by have := hCycLen3 C hC; omega
    induction m with
    | zero =>
        simp only [Nat.add_zero, Nat.mod_eq_of_lt hi₀, Function.iterate_zero, id_eq]
    | succ m ih =>
        have hq : (i₀ + m) % C.length < C.length := Nat.mod_lt _ hp_pos
        have hmod : (i₀ + (m + 1)) % C.length = ((i₀ + m) % C.length + 1) % C.length := by
          rw [← Nat.add_assoc, ← Nat.mod_add_mod]
        rw [hmod, (hSlice_m.2.2.2.2.1 C hC).2.2.2.1 _ hq, ih, Function.iterate_succ_apply']

  let eIn : Fin k → ℕ × ℕ := fun j => bdyEdges ⟨2 * j.val, by omega⟩
  let eOut : Fin k → ℕ × ℕ := fun j => bdyEdges ⟨2 * j.val + 1, by omega⟩

  have hBdyNoV₀ : ∀ s : Fin (2 * k), v₀ ∉ [(bdyEdges s).1, (bdyEdges s).2] := by
    intro s
    rcases hBdyProps s with ⟨_, _, h1, h2, _, _⟩
    exact hNotMemPair.mpr ⟨h1, h2⟩

  have hOutNeIn : ∀ j₁ j₂ : Fin k, eOut j₁ ≠ eIn j₂ := by
    intro j₁ j₂ heq
    have hfin := hBdyInj heq
    have hval : 2 * j₁.val + 1 = 2 * j₂.val := congrArg Fin.val hfin
    omega

  let isInBdy : ℕ × ℕ → Prop := fun e => ∃ j' : Fin k, e = eIn j'
  let D_ext : ℕ × ℕ → Prop := fun e => e ∈ eds_m ∧ v₀ ∉ [e.1, e.2] ∧ ¬ isInBdy e
  let C_ext : ℕ × ℕ → Prop := fun e => e ∈ eds_m ∧ v₀ ∉ [e.1, e.2] ∧ ∀ j' : Fin k, e ≠ eOut j'

  have hStepDC : ∀ {e : ℕ × ℕ}, D_ext e → C_ext (nxt_m e) := by
    rintro e ⟨he, hv₀, hnin⟩
    have hne : ∀ j' : Fin k, e ≠ bdyEdges ⟨2 * j'.val, by omega⟩ :=
      fun j' h => hnin ⟨j', h⟩
    have hfull := hExtStepFull e he hv₀ hne
    exact ⟨(hSlice_m.2.2.1 e he).1, hfull.2.1, hfull.2.2.1⟩

  have hOutD : ∀ j : Fin k, D_ext (eOut j) := by
    intro j
    have hlo_len : 1 ≤ (lowRuns j).length := (hRunsProps j).1
    let u_last := (lowRuns j).getD ((lowRuns j).length - 1) 0
    have hu_mem : u_last ∈ lowRuns j := getD_mem (lowRuns j) _ 0 (by omega)
    have hsp_mem : (v₀, u_last) ∈ eds_m := hStar_m.2.1 j u_last hu_mem
    have hout_mem : eOut j ∈ eds_m := by
      have hnxt := (hStar_m.2.2 j).2.2
      dsimp only [eOut, u_last] at hnxt ⊢
      rw [← hnxt]
      exact (hSlice_m.2.2.1 _ hsp_mem).1
    refine ⟨hout_mem, hBdyNoV₀ ⟨2 * j.val + 1, by omega⟩, ?_⟩
    rintro ⟨j', hj'⟩
    exact hOutNeIn j j' hj'

  have hHit : ∀ j : Fin k, ∃ m : ℕ, isInBdy ((nxt_m^[m]) (eOut j)) := by
    intro j
    obtain ⟨C, hC, heC⟩ := hSlice_m.2.2.2.2.2.2 (eOut j) (hOutD j).1
    have hp3 : 3 ≤ C.length := hCycLen3 C hC
    rcases List.mem_iff_getElem.mp heC with ⟨i₀, hi₀, hi₀_eq⟩
    have hget₀ : C.getD i₀ (0, 0) = eOut j := by
      rw [List.getD_eq_getElem C (0, 0) hi₀]; exact hi₀_eq
    have hper : (nxt_m^[C.length]) (eOut j) = eOut j := by
      have hc := cyc_iter hC hi₀ C.length
      rw [hget₀, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀, hget₀] at hc
      exact hc.symm
    by_contra hno
    push_neg at hno
    have hAllD : ∀ m : ℕ, D_ext ((nxt_m^[m]) (eOut j)) := by
      intro m
      induction m with
      | zero => exact hOutD j
      | succ m ih =>
          have hc := hStepDC ih
          rw [← Function.iterate_succ_apply' nxt_m m (eOut j)] at hc
          exact ⟨hc.1, hc.2.1, hno (m + 1)⟩
    have hC_end := hStepDC (hAllD (C.length - 1))
    have hsub : (C.length - 1).succ = C.length := by omega
    rw [← Function.iterate_succ_apply' nxt_m (C.length - 1) (eOut j), hsub, hper] at hC_end
    exact hC_end.2.2 j rfl

  let L : Fin k → ℕ := fun j => @Nat.find _ (Classical.decPred _) (hHit j)
  have hL_spec : ∀ j : Fin k, isInBdy ((nxt_m^[L j]) (eOut j)) :=
    fun j => @Nat.find_spec _ (Classical.decPred _) (hHit j)
  have hL_min : ∀ (j : Fin k) (m : ℕ), m < L j → ¬ isInBdy ((nxt_m^[m]) (eOut j)) :=
    fun j m hm => @Nat.find_min _ (Classical.decPred _) (hHit j) m hm
  have hL_pos : ∀ j : Fin k, 1 ≤ L j := by
    intro j
    by_contra h0
    have heq0 : L j = 0 := by omega
    have hs := hL_spec j
    rw [heq0, Function.iterate_zero, id_eq] at hs
    exact (hOutD j).2.2 hs

  have hChainD : ∀ (j : Fin k) (idx : ℕ), idx < L j → D_ext ((nxt_m^[idx]) (eOut j)) := by
    intro j idx
    induction idx with
    | zero => intro _; exact hOutD j
    | succ idx ih =>
        intro hlt
        have hc := hStepDC (ih (by omega))
        rw [← Function.iterate_succ_apply' nxt_m idx (eOut j)] at hc
        exact ⟨hc.1, hc.2.1, hL_min j (idx + 1) hlt⟩

  have hChainC : ∀ (j : Fin k) (idx : ℕ), 0 < idx → idx ≤ L j →
      C_ext ((nxt_m^[idx]) (eOut j)) := by
    intro j idx hpos hle
    have hsub : (idx - 1).succ = idx := by omega
    have hc := hStepDC (hChainD j (idx - 1) (by omega))
    rwa [← Function.iterate_succ_apply' nxt_m (idx - 1) (eOut j), hsub] at hc

  have hChainMemV₀ : ∀ (j : Fin k) (idx : ℕ), idx ≤ L j →
      (nxt_m^[idx]) (eOut j) ∈ eds_m ∧
      v₀ ∉ [((nxt_m^[idx]) (eOut j)).1, ((nxt_m^[idx]) (eOut j)).2] := by
    intro j idx hle
    cases idx with
    | zero => exact ⟨(hOutD j).1, (hOutD j).2.1⟩
    | succ m =>
        have hc := hChainC j (m + 1) (by omega) hle
        exact ⟨hc.1, hc.2.1⟩

  let extChains : Fin k → List (ℕ × ℕ) :=
    fun j => (List.range (L j + 1)).map (fun idx => (nxt_m^[idx]) (eOut j))

  have hExtLen : ∀ j : Fin k, (extChains j).length = L j + 1 := by
    intro j; simp [extChains]

  have hExtGetD : ∀ (j : Fin k) (idx : ℕ), idx < (extChains j).length →
      (extChains j).getD idx (0, 0) = (nxt_m^[idx]) (eOut j) := by
    intro j idx hlt
    have hr : idx < (List.range (L j + 1)).length := by simpa [extChains] using hlt
    dsimp only [extChains]
    rw [getD_map _ (List.range (L j + 1)) idx 0 (0, 0) hr,
        List.getD_eq_getElem (List.range (L j + 1)) 0 hr, List.getElem_range]

  have hExtStepM : ∀ (j : Fin k) (idx : ℕ), idx + 1 < (extChains j).length →
      (extChains j).getD (idx + 1) (0, 0) = nxt_m ((extChains j).getD idx (0, 0)) := by
    intro j idx hlt
    rw [hExtGetD j (idx + 1) hlt, hExtGetD j idx (by omega), Function.iterate_succ_apply']

  have hChainInjAux : ∀ (j₁ j₂ : Fin k) (idx₁ idx₂ : ℕ),
      idx₁ ≤ L j₁ → idx₂ ≤ L j₂ → idx₁ < idx₂ →
      (nxt_m^[idx₁]) (eOut j₁) ≠ (nxt_m^[idx₂]) (eOut j₂) := by
    intro j₁ j₂ idx₁ idx₂ hle₁ hle₂ hlt heq
    have hadd : idx₁ + (idx₂ - idx₁) = idx₂ := by omega
    rw [← hadd, Function.iterate_add_apply] at heq
    have heq0 : eOut j₁ = (nxt_m^[idx₂ - idx₁]) (eOut j₂) :=
      iter_inj idx₁ (hOutD j₁).1 (iter_mem (idx₂ - idx₁) (hOutD j₂).1) heq
    have hc := hChainC j₂ (idx₂ - idx₁) (by omega) (by omega)
    rw [← heq0] at hc
    exact hc.2.2 j₁ rfl

  have hExtInj : ∀ j₁ j₂ : Fin k, ∀ idx₁ < (extChains j₁).length, ∀ idx₂ < (extChains j₂).length,
      (extChains j₁).getD idx₁ (0, 0) = (extChains j₂).getD idx₂ (0, 0) →
      j₁ = j₂ ∧ idx₁ = idx₂ := by
    intro j₁ j₂ idx₁ h1 idx₂ h2 heq
    rw [hExtGetD j₁ idx₁ h1, hExtGetD j₂ idx₂ h2] at heq
    have hle₁ : idx₁ ≤ L j₁ := by rw [hExtLen] at h1; omega
    have hle₂ : idx₂ ≤ L j₂ := by rw [hExtLen] at h2; omega
    rcases lt_trichotomy idx₁ idx₂ with hlt | rfl | hgt
    · exact False.elim (hChainInjAux j₁ j₂ idx₁ idx₂ hle₁ hle₂ hlt heq)
    · have he0 : eOut j₁ = eOut j₂ := iter_inj idx₁ (hOutD j₁).1 (hOutD j₂).1 heq
      have hfin := hBdyInj he0
      have hval : 2 * j₁.val + 1 = 2 * j₂.val + 1 := congrArg Fin.val hfin
      exact ⟨Fin.ext (by omega), rfl⟩
    · exact False.elim (hChainInjAux j₂ j₁ idx₂ idx₁ hle₂ hle₁ hgt heq.symm)

  have hExtNodup : ∀ j : Fin k, (extChains j).Nodup := by
    intro j
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i₁ i₂ hi₁ hi₂ hlt heq
    rw [← List.getD_eq_getElem (extChains j) (0, 0) hi₁,
        ← List.getD_eq_getElem (extChains j) (0, 0) hi₂] at heq
    have hidx := (hExtInj j j i₁ hi₁ i₂ hi₂ heq).2
    omega

  let nextIn_fn : Fin k → Fin k := fun j => Classical.choose (hL_spec j)
  have hNextIn_fn_spec : ∀ j : Fin k, (nxt_m^[L j]) (eOut j) = eIn (nextIn_fn j) :=
    fun j => Classical.choose_spec (hL_spec j)

  have hNextIn_fn_inj : Function.Injective nextIn_fn := by
    intro j₁ j₂ hfn
    have h1 : L j₁ < (extChains j₁).length := by rw [hExtLen]; omega
    have h2 : L j₂ < (extChains j₂).length := by rw [hExtLen]; omega
    have heq : (extChains j₁).getD (L j₁) (0, 0) = (extChains j₂).getD (L j₂) (0, 0) := by
      rw [hExtGetD j₁ (L j₁) h1, hExtGetD j₂ (L j₂) h2,
          hNextIn_fn_spec j₁, hNextIn_fn_spec j₂, hfn]
    exact (hExtInj j₁ j₂ (L j₁) h1 (L j₂) h2 heq).1

  let nextIn : Equiv.Perm (Fin k) :=
    Equiv.ofBijective nextIn_fn (Finite.injective_iff_bijective.mp hNextIn_fn_inj)
  have hNextIn_eq : ∀ j : Fin k, (nxt_m^[L j]) (eOut j) = eIn (nextIn j) := by
    intro j
    change (nxt_m^[L j]) (eOut j) = eIn (Equiv.ofBijective nextIn_fn _ j)
    rw [Equiv.ofBijective_apply]
    exact hNextIn_fn_spec j

  have not_bdy_of_not_in_out : ∀ {e : ℕ × ℕ},
      (∀ j' : Fin k, e ≠ eIn j') → (∀ j' : Fin k, e ≠ eOut j') →
      ∀ s : Fin (2 * k), e ≠ bdyEdges s := by
    intro e hni hno s hs
    let j' : Fin k := ⟨s.val / 2, by omega⟩
    by_cases hpar : s.val % 2 = 0
    · have hs_eq : s = ⟨2 * j'.val, by omega⟩ := Fin.ext (by dsimp [j']; omega)
      rw [hs_eq] at hs
      exact hni j' hs
    · have hs_eq : s = ⟨2 * j'.val + 1, by omega⟩ := Fin.ext (by dsimp [j']; omega)
      rw [hs_eq] at hs
      exact hno j' hs

  let bgCycles : List (List (ℕ × ℕ)) :=
    cycs_m.filter (fun cyc => @decide (∀ e ∈ cyc, v₀ ∉ [e.1, e.2]) (Classical.propDecidable _))

  have hBgMem : ∀ {cyc : List (ℕ × ℕ)}, cyc ∈ bgCycles ↔
      cyc ∈ cycs_m ∧ (∀ e ∈ cyc, v₀ ∉ [e.1, e.2]) := by
    intro cyc
    simp only [bgCycles, List.mem_filter, cdec_iff]

  have hBgNoBdy : ∀ cyc ∈ bgCycles, ∀ e ∈ cyc, ∀ s : Fin (2 * k), e ≠ bdyEdges s := by
    intro cyc hcyc e he
    rcases hBgMem.mp hcyc with ⟨hcyc_m, hnov₀⟩
    have hp3 : 3 ≤ cyc.length := hCycLen3 cyc hcyc_m
    rcases List.mem_iff_getElem.mp he with ⟨idx, hidx, hidx_eq⟩
    have hget : cyc.getD idx (0, 0) = e := by
      rw [List.getD_eq_getElem cyc (0, 0) hidx]; exact hidx_eq
    apply not_bdy_of_not_in_out
    · intro j' he_in
      have hnext_idx : (idx + 1) % cyc.length < cyc.length := Nat.mod_lt _ (by omega)
      have hstep := (hSlice_m.2.2.2.2.1 cyc hcyc_m).2.2.2.1 idx hidx
      rw [hget, he_in] at hstep
      dsimp only [eIn] at hstep
      rw [(hStar_m.2.2 j').1] at hstep
      have hmem_next : (v₀, (lowRuns j').getD 0 0) ∈ cyc := by
        rw [← hstep]
        exact getD_mem cyc _ (0, 0) hnext_idx
      exact hnov₀ _ hmem_next (by simp)
    · intro j' he_out
      let prev := (idx + cyc.length - 1) % cyc.length
      have hprev_lt : prev < cyc.length := Nat.mod_lt _ (by omega)
      have hprev_succ : (prev + 1) % cyc.length = idx := by
        dsimp only [prev]
        rw [Nat.mod_add_mod]
        have h1 : idx + cyc.length - 1 + 1 = idx + cyc.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
      have hstep := (hSlice_m.2.2.2.2.1 cyc hcyc_m).2.2.2.1 prev hprev_lt
      rw [hprev_succ, hget, he_out] at hstep
      let u_last := (lowRuns j').getD ((lowRuns j').length - 1) 0
      have hu_mem : u_last ∈ lowRuns j' :=
        getD_mem (lowRuns j') _ 0 (by have := (hRunsProps j').1; omega)
      have hsp_eds : (v₀, u_last) ∈ eds_m := hStar_m.2.1 j' u_last hu_mem
      have hprev_mem : cyc.getD prev (0, 0) ∈ cyc := getD_mem cyc prev (0, 0) hprev_lt
      have hprev_eds : cyc.getD prev (0, 0) ∈ eds_m :=
        (hSlice_m.2.2.2.2.1 cyc hcyc_m).2.2.1 _ hprev_mem
      have hsp_nxt : nxt_m (v₀, u_last) = eOut j' := (hStar_m.2.2 j').2.2
      have heq_prev : cyc.getD prev (0, 0) = (v₀, u_last) :=
        hSlice_m.2.2.2.1 _ hprev_eds _ hsp_eds (hstep.symm.trans hsp_nxt.symm)
      rw [heq_prev] at hprev_mem
      exact hnov₀ _ hprev_mem (by simp)

  have hExtBgDisj : ∀ j : Fin k, ∀ e ∈ extChains j, ∀ cyc ∈ bgCycles, e ∉ cyc := by
    intro j e he_ext cyc hcyc he_cyc
    rcases hBgMem.mp hcyc with ⟨hcyc_m, _⟩
    rcases List.mem_iff_getElem.mp he_ext with ⟨idx, hidx, hidx_eq⟩
    have hget_ext : e = (nxt_m^[idx]) (eOut j) := by
      rw [← hidx_eq, ← List.getD_eq_getElem (extChains j) (0, 0) hidx]
      exact hExtGetD j idx hidx
    have hle : idx ≤ L j := by rw [hExtLen] at hidx; omega
    rcases List.mem_iff_getElem.mp he_cyc with ⟨i₀, hi₀, hi₀_eq⟩
    have hget_cyc : cyc.getD i₀ (0, 0) = e := by
      rw [List.getD_eq_getElem cyc (0, 0) hi₀]; exact hi₀_eq
    have hc := cyc_iter hcyc_m hi₀ (L j - idx)
    have hadd : (L j - idx) + idx = L j := by omega
    rw [hget_cyc, hget_ext, ← Function.iterate_add_apply, hadd, hNextIn_eq j] at hc
    have hrem_lt : (i₀ + (L j - idx)) % cyc.length < cyc.length :=
      Nat.mod_lt _ (by have := hCycLen3 cyc hcyc_m; omega)
    have hmem_in : eIn (nextIn j) ∈ cyc := by
      rw [← hc]
      exact getD_mem cyc _ (0, 0) hrem_lt
    exact hBgNoBdy cyc hcyc (eIn (nextIn j)) hmem_in ⟨2 * (nextIn j).val, by omega⟩ rfl

  have hBgDisj : ∀ c₁ < bgCycles.length, ∀ c₂ < bgCycles.length, c₁ ≠ c₂ →
      List.Disjoint (bgCycles.getD c₁ []) (bgCycles.getD c₂ []) := by
    have hPW_m : cycs_m.Pairwise List.Disjoint := by
      rw [List.pairwise_iff_getElem]
      intro i₁ i₂ hi₁ hi₂ hlt
      have h := hSlice_m.2.2.2.2.2.1 i₁ hi₁ i₂ hi₂ (ne_of_lt hlt)
      rwa [List.getD_eq_getElem cycs_m [] hi₁, List.getD_eq_getElem cycs_m [] hi₂] at h
    have hPW_bg : bgCycles.Pairwise List.Disjoint := hPW_m.filter _
    intro c₁ hc₁ c₂ hc₂ hne
    rw [List.getD_eq_getElem bgCycles [] hc₁, List.getD_eq_getElem bgCycles [] hc₂]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hPW_bg c₁ c₂ hc₁ hc₂ hlt
    · exact (List.pairwise_iff_getElem.mp hPW_bg c₂ c₁ hc₂ hc₁ hgt).symm

  have hInSurfNext : ∀ j : Fin k, inSurf_m (nextIn j) = inSurf_m j := by
    intro j
    let m_lo := (lowRuns j).length
    have hm_lo : 1 ≤ m_lo := (hRunsProps j).1
    have hLoIter : ∀ r : ℕ, r < m_lo →
        (nxt_m^[r]) (v₀, (lowRuns j).getD 0 0) = (v₀, (lowRuns j).getD r 0) := by
      intro r
      induction r with
      | zero => intro _; rfl
      | succ r ih =>
          intro hr
          rw [Function.iterate_succ_apply', ih (by omega)]
          exact (hStar_m.2.2 j).2.1 r hr
    have hToOut : (nxt_m^[m_lo]) (v₀, (lowRuns j).getD 0 0) = eOut j := by
      have hsub : m_lo - 1 + 1 = m_lo := by omega
      rw [← hsub, Function.iterate_succ_apply', hLoIter (m_lo - 1) (by omega)]
      exact (hStar_m.2.2 j).2.2
    have hToIn : (nxt_m^[L j + m_lo]) (v₀, (lowRuns j).getD 0 0) = eIn (nextIn j) := by
      rw [Function.iterate_add_apply, hToOut, hNextIn_eq j]
    have hu0_mem : (lowRuns j).getD 0 0 ∈ lowRuns j := getD_mem (lowRuns j) 0 0 (by omega)
    have he0_eds : (v₀, (lowRuns j).getD 0 0) ∈ eds_m := hStar_m.2.1 j _ hu0_mem
    have hsc := iter_sc (L j + m_lo) he0_eds
    rw [hToIn] at hsc
    dsimp only [inSurf_m, eIn] at hsc ⊢
    rw [(hRunsProps (nextIn j)).2.2.2.2]
    exact hsc

  have hExtPart : ∀ e ∈ eds_m, v₀ ∉ [e.1, e.2] →
      (∃ j : Fin k, e ∈ extChains j) ∨ (∃ cyc ∈ bgCycles, e ∈ cyc) := by
    intro e he hv₀_e
    obtain ⟨C, hC, heC⟩ := hSlice_m.2.2.2.2.2.2 e he
    by_cases hAllAvoid : ∀ d ∈ C, v₀ ∉ [d.1, d.2]
    · exact Or.inr ⟨C, hBgMem.mpr ⟨hC, hAllAvoid⟩, heC⟩
    · left
      push_neg at hAllAvoid
      rcases hAllAvoid with ⟨d₀, hd₀_mem, hd₀_v₀⟩
      let p := C.length
      have hp3 : 3 ≤ p := hCycLen3 C hC
      rcases List.mem_iff_getElem.mp heC with ⟨i_e, hi_e, hi_e_eq⟩
      have hget_e : C.getD i_e (0, 0) = e := by
        rw [List.getD_eq_getElem C (0, 0) hi_e]; exact hi_e_eq
      rcases List.mem_iff_getElem.mp hd₀_mem with ⟨i₀, hi₀, hi₀_eq⟩
      have hget_0 : C.getD i₀ (0, 0) = d₀ := by
        rw [List.getD_eq_getElem C (0, 0) hi₀]; exact hi₀_eq
      have hne_i : i₀ ≠ i_e := by
        intro heq
        rw [heq, hget_e] at hget_0
        rw [hget_0] at hv₀_e
        exact hv₀_e hd₀_v₀
      let P_back : ℕ → Prop := fun s =>
        1 ≤ s ∧ s ≤ p ∧
        v₀ ∈ [(C.getD ((i_e + p - s) % p) (0, 0)).1, (C.getD ((i_e + p - s) % p) (0, 0)).2]
      have hBackEx : ∃ s : ℕ, P_back s := by
        rcases lt_or_gt_of_ne hne_i with hlt | hgt
        · refine ⟨i_e - i₀, by omega, by omega, ?_⟩
          have hmod : (i_e + p - (i_e - i₀)) % p = i₀ := by
            have h1 : i_e + p - (i_e - i₀) = i₀ + p := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀]
          rw [hmod, hget_0]
          exact hd₀_v₀
        · refine ⟨i_e + p - i₀, by omega, by omega, ?_⟩
          have hmod : (i_e + p - (i_e + p - i₀)) % p = i₀ := by
            have h1 : i_e + p - (i_e + p - i₀) = i₀ := by omega
            rw [h1, Nat.mod_eq_of_lt hi₀]
          rw [hmod, hget_0]
          exact hd₀_v₀
      let s_min := @Nat.find P_back (Classical.decPred P_back) hBackEx
      rcases @Nat.find_spec P_back (Classical.decPred P_back) hBackEx with
        ⟨hs_lo, hs_hi, hs_v₀⟩
      let idx_last := (i_e + p - s_min) % p
      have hidx_last_lt : idx_last < p := Nat.mod_lt _ (by omega)
      let d_last := C.getD idx_last (0, 0)
      have hd_last_mem : d_last ∈ C := getD_mem C idx_last (0, 0) hidx_last_lt
      have hd_last_eds : d_last ∈ eds_m := (hSlice_m.2.2.2.2.1 C hC).2.2.1 _ hd_last_mem
      have hStepFromLast : ∀ r : ℕ, r ≤ s_min →
          (nxt_m^[r]) d_last = C.getD ((i_e + p - (s_min - r)) % p) (0, 0) := by
        intro r hr
        have hc := cyc_iter hC hidx_last_lt r
        dsimp only [d_last, idx_last] at hc ⊢
        rw [← hc]
        congr 1
        rw [Nat.mod_add_mod]
        congr 1
        omega
      have hReachE : (nxt_m^[s_min]) d_last = e := by
        rw [hStepFromLast s_min le_rfl]
        have hsub : s_min - s_min = 0 := by omega
        have hi_ep : i_e < p := hi_e
        have hmod : (i_e + p - 0) % p = i_e := by
          simp only [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi_ep]
        rw [hsub, hmod, hget_e]
      have hAvoidAfter : ∀ r : ℕ, 1 ≤ r → r ≤ s_min →
          v₀ ∉ [((nxt_m^[r]) d_last).1, ((nxt_m^[r]) d_last).2] := by
        intro r hr1 hr2
        rcases eq_or_lt_of_le hr2 with rfl | hlt
        · rw [hReachE]; exact hv₀_e
        · rw [hStepFromLast r hr2]
          have hmin := @Nat.find_min P_back (Classical.decPred P_back) hBackEx
            (s_min - r) (by omega)
          intro hv
          exact hmin ⟨by omega, by omega, hv⟩
      have hNxtAvoid : v₀ ∉ [(nxt_m d_last).1, (nxt_m d_last).2] :=
        hAvoidAfter 1 le_rfl hs_lo
      obtain ⟨j, u, hu_mem, hd_eq⟩ := (hStar_m.1 d_last hd_last_eds).mp hs_v₀
      rcases List.mem_iff_getElem.mp hu_mem with ⟨r₀, hr₀, hr₀_eq⟩
      have hu_get : (lowRuns j).getD r₀ 0 = u := by
        rw [List.getD_eq_getElem (lowRuns j) 0 hr₀]; exact hr₀_eq
      have hr₀_last : r₀ = (lowRuns j).length - 1 := by
        by_contra hne_r
        have hr₀_lt : r₀ + 1 < (lowRuns j).length := by omega
        have hnxt_sp : nxt_m d_last = (v₀, (lowRuns j).getD (r₀ + 1) 0) := by
          rw [hd_eq, ← hu_get]
          exact (hStar_m.2.2 j).2.1 r₀ hr₀_lt
        rw [hnxt_sp] at hNxtAvoid
        exact hNxtAvoid (by simp)
      have hNxtIsOut : nxt_m d_last = eOut j := by
        rw [hd_eq, ← hu_get, hr₀_last]
        exact (hStar_m.2.2 j).2.2
      have hs_le_L : s_min ≤ L j + 1 := by
        by_contra hgt_L
        have h2 : L j + 2 ≤ s_min := by omega
        have hav := hAvoidAfter (L j + 2) (by omega) h2
        have hcalc : (nxt_m^[L j + 2]) d_last = (v₀, (lowRuns (nextIn j)).getD 0 0) := by
          have hsplit : L j + 2 = (L j + 1) + 1 := by omega
          rw [hsplit, Function.iterate_succ_apply, Function.iterate_succ_apply',
              hNxtIsOut, hNextIn_eq j]
          exact (hStar_m.2.2 (nextIn j)).1
        rw [hcalc] at hav
        exact hav (by simp)
      refine ⟨j, ?_⟩
      have hidx_lt : s_min - 1 < (extChains j).length := by rw [hExtLen]; omega
      have hget_chain := hExtGetD j (s_min - 1) hidx_lt
      have he_chain : (extChains j).getD (s_min - 1) (0, 0) = e := by
        rw [hget_chain, ← hNxtIsOut, ← Function.iterate_succ_apply]
        have hsub1 : (s_min - 1).succ = s_min := by omega
        rw [hsub1, hReachE]
      rw [← he_chain]
      exact getD_mem (extChains j) (s_min - 1) (0, 0) hidx_lt

  
  have orbit_splicing : ∀ (π : Fin k → Fin k) (eds : List (ℕ × ℕ))
      (nxt : (ℕ × ℕ) → (ℕ × ℕ)) (B : Fin k → List (ℕ × ℕ))
      (orb : List (List (Fin k))),
      (∀ j : Fin k,
        1 ≤ (B j).length ∧ (B j).Nodup ∧ (∀ e ∈ B j, e ∈ eds) ∧
        (∀ r : ℕ, r + 1 < (B j).length → (B j).getD (r + 1) (0, 0) = nxt ((B j).getD r (0, 0))) ∧
        (B (π j)).getD 0 (0, 0) = nxt ((B j).getD ((B j).length - 1) (0, 0))) →
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → List.Disjoint (B j₁) (B j₂)) →
      (∀ cyc ∈ bgCycles,
        (∀ e ∈ cyc, e ∈ eds) ∧
        (∀ idx < cyc.length, cyc.getD ((idx + 1) % cyc.length) (0, 0) = nxt (cyc.getD idx (0, 0)))) →
      (∀ j : Fin k, ∀ e ∈ B j, ∀ cyc ∈ bgCycles, e ∉ cyc) →
      (∀ e ∈ eds, (∃ j : Fin k, e ∈ B j) ∨ (∃ cyc ∈ bgCycles, e ∈ cyc)) →
      (∀ L_orb ∈ orb, 1 ≤ L_orb.length ∧ L_orb.Nodup ∧
        ∀ idx < L_orb.length, L_orb.getD ((idx + 1) % L_orb.length) ⟨0, by omega⟩ =
          π (L_orb.getD idx ⟨0, by omega⟩)) →
      (∀ j : Fin k, ∃! c : Fin orb.length, j ∈ orb[c.val]'c.isLt) →
      let cycs_mod : List (List (ℕ × ℕ)) := (orb.map (fun L_orb => L_orb.flatMap B)) ++ bgCycles
      (∀ C' ∈ cycs_mod,
        1 ≤ C'.length ∧ C'.Nodup ∧ (∀ e ∈ C', e ∈ eds) ∧
        (∀ idx < C'.length, C'.getD ((idx + 1) % C'.length) (0, 0) = nxt (C'.getD idx (0, 0)))) ∧
      (∀ i₁ < cycs_mod.length, ∀ i₂ < cycs_mod.length, i₁ ≠ i₂ →
        List.Disjoint (cycs_mod.getD i₁ []) (cycs_mod.getD i₂ [])) ∧
      (∀ e ∈ eds, ∃ C' ∈ cycs_mod, e ∈ C') := by
    intro π eds nxt B orb hB_props hB_disj hBg_eds hB_bg_disj hEds_cov hOrb_cyc hOrb_part
    intro cycs_mod
    let d₀ : Fin k := ⟨0, by omega⟩
    have hFlatChain : ∀ (xs : List (Fin k)),
        1 ≤ xs.length →
        (∀ m : ℕ, m + 1 < xs.length → xs.getD (m + 1) d₀ = π (xs.getD m d₀)) →
        let F := xs.flatMap B
        1 ≤ F.length ∧
        F.getD 0 (0, 0) = (B (xs.getD 0 d₀)).getD 0 (0, 0) ∧
        F.getD (F.length - 1) (0, 0) =
          (B (xs.getD (xs.length - 1) d₀)).getD ((B (xs.getD (xs.length - 1) d₀)).length - 1) (0, 0) ∧
        (∀ idx : ℕ, idx + 1 < F.length → F.getD (idx + 1) (0, 0) = nxt (F.getD idx (0, 0))) := by
      intro xs
      induction xs with
      | nil =>
          intro hlen
          simp at hlen
      | cons j rest ih =>
          intro _ hstep
          cases rest with
          | nil =>
              dsimp only
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton,
                Nat.sub_self]
              exact ⟨(hB_props j).1, rfl, rfl, (hB_props j).2.2.2.1⟩
          | cons j₂ tl =>
              have hrest_len : 1 ≤ (j₂ :: tl).length := by simp
              have hrest_step : ∀ m : ℕ, m + 1 < (j₂ :: tl).length →
                  (j₂ :: tl).getD (m + 1) d₀ = π ((j₂ :: tl).getD m d₀) := by
                intro m hm
                exact hstep (m + 1) (by simp only [List.length_cons] at hm ⊢; omega)
              obtain ⟨hF₂_len, hF₂_0, hF₂_last, hF₂_step⟩ := ih hrest_len hrest_step
              have hj₂_eq : j₂ = π j := hstep 0 (by simp)
              let M₁ := (B j).length
              let F₂ := (j₂ :: tl).flatMap B
              let M₂ := F₂.length
              have hM₁ : 1 ≤ M₁ := (hB_props j).1
              have hM₂ : 1 ≤ M₂ := hF₂_len
              change 1 ≤ (B j ++ F₂).length ∧
                (B j ++ F₂).getD 0 (0, 0) = (B j).getD 0 (0, 0) ∧
                (B j ++ F₂).getD ((B j ++ F₂).length - 1) (0, 0) =
                  (B ((j₂ :: tl).getD ((j₂ :: tl).length - 1) d₀)).getD
                    ((B ((j₂ :: tl).getD ((j₂ :: tl).length - 1) d₀)).length - 1) (0, 0) ∧
                (∀ idx : ℕ, idx + 1 < (B j ++ F₂).length →
                  (B j ++ F₂).getD (idx + 1) (0, 0) = nxt ((B j ++ F₂).getD idx (0, 0)))
              have hAppLen : (B j ++ F₂).length = M₁ + M₂ := List.length_append
              refine ⟨by rw [hAppLen]; omega,
                      getD_append_lo (B j) F₂ 0 (0, 0) (by omega), ?_, ?_⟩
              · rw [hAppLen, getD_append_hi (B j) F₂ (M₁ + M₂ - 1) (0, 0) (by omega)]
                have hsubM : M₁ + M₂ - 1 - M₁ = M₂ - 1 := by omega
                rw [hsubM]
                exact hF₂_last
              · intro idx hidx
                rw [hAppLen] at hidx
                by_cases hlt1 : idx + 1 < M₁
                · rw [getD_append_lo (B j) F₂ (idx + 1) (0, 0) hlt1,
                      getD_append_lo (B j) F₂ idx (0, 0) (by omega)]
                  exact (hB_props j).2.2.2.1 idx hlt1
                · by_cases heq1 : idx + 1 = M₁
                  · have hidx_eq : idx = M₁ - 1 := by omega
                    rw [heq1, getD_append_hi (B j) F₂ M₁ (0, 0) le_rfl, Nat.sub_self,
                        hidx_eq, getD_append_lo (B j) F₂ (M₁ - 1) (0, 0) (by omega)]
                    change F₂.getD 0 (0, 0) = nxt ((B j).getD ((B j).length - 1) (0, 0))
                    rw [hF₂_0]
                    change (B j₂).getD 0 (0, 0) = nxt ((B j).getD ((B j).length - 1) (0, 0))
                    rw [hj₂_eq]
                    exact (hB_props j).2.2.2.2
                  · have hge1 : M₁ ≤ idx := by omega
                    rw [getD_append_hi (B j) F₂ (idx + 1) (0, 0) (by omega),
                        getD_append_hi (B j) F₂ idx (0, 0) hge1]
                    have hsub_succ : idx + 1 - M₁ = (idx - M₁) + 1 := by omega
                    rw [hsub_succ]
                    exact hF₂_step (idx - M₁) (by change (idx - M₁) + 1 < M₂; omega)
    refine ⟨?_, ?_, ?_⟩
    · intro C' hC'
      dsimp only [cycs_mod] at hC'
      rcases List.mem_append.mp hC' with hMap | hBg
      · rcases List.mem_map.mp hMap with ⟨L_orb, hL_mem, rfl⟩
        rcases hOrb_cyc L_orb hL_mem with ⟨hL_len, hL_nd, hL_step⟩
        have hLinStep : ∀ m : ℕ, m + 1 < L_orb.length →
            L_orb.getD (m + 1) d₀ = π (L_orb.getD m d₀) := by
          intro m hm
          have h := hL_step m (by omega)
          rwa [Nat.mod_eq_of_lt hm] at h
        obtain ⟨hF_len, hF_0, hF_last, hF_step⟩ := hFlatChain L_orb hL_len hLinStep
        have hF_nd : (L_orb.flatMap B).Nodup :=
          List.nodup_flatMap.mpr ⟨fun j _ => (hB_props j).2.1,
            hL_nd.imp (fun {j₁ j₂} hne => hB_disj j₁ j₂ hne)⟩
        have hF_eds : ∀ e ∈ L_orb.flatMap B, e ∈ eds := by
          intro e he
          rcases List.mem_flatMap.mp he with ⟨j, _, heB⟩
          exact (hB_props j).2.2.1 e heB
        refine ⟨hF_len, hF_nd, hF_eds, ?_⟩
        intro idx hidx
        let M := (L_orb.flatMap B).length
        by_cases hlt : idx + 1 < M
        · rw [Nat.mod_eq_of_lt hlt]
          exact hF_step idx hlt
        · have hidx_eq : idx = M - 1 := by omega
          have hmod0 : (idx + 1) % M = 0 := by
            have heqM : idx + 1 = M := by omega
            rw [heqM, Nat.mod_self]
          have hL_wrap : L_orb.getD 0 d₀ = π (L_orb.getD (L_orb.length - 1) d₀) := by
            have hw := hL_step (L_orb.length - 1) (by omega)
            have hsubL : L_orb.length - 1 + 1 = L_orb.length := by omega
            rwa [hsubL, Nat.mod_self] at hw
          rw [hmod0, hidx_eq, hF_0, hF_last, hL_wrap]
          exact (hB_props (L_orb.getD (L_orb.length - 1) d₀)).2.2.2.2
      · rcases hBgMem.mp hBg with ⟨hcyc_m, _⟩
        have hp3 : 3 ≤ C'.length := hCycLen3 C' hcyc_m
        have hnd : C'.Nodup := (hSlice_m.2.2.2.2.1 C' hcyc_m).2.1
        rcases hBg_eds C' hBg with ⟨heds, hstep⟩
        exact ⟨by omega, hnd, heds, hstep⟩
    · intro i₁ hi₁ i₂ hi₂ hne
      let M_orb := (orb.map (fun L_orb => L_orb.flatMap B)).length
      have hM_orb : M_orb = orb.length := List.length_map _
      have hTot : cycs_mod.length = orb.length + bgCycles.length := by
        simp [cycs_mod]
      have hGetOrb : ∀ (i : ℕ) (hi : i < orb.length),
          cycs_mod.getD i [] = (orb[i]'hi).flatMap B := by
        intro i hi
        dsimp only [cycs_mod]
        have hi_map : i < (orb.map (fun L_orb => L_orb.flatMap B)).length := by simpa using hi
        rw [getD_append_lo _ bgCycles i [] hi_map,
            List.getD_eq_getElem _ [] hi_map, List.getElem_map]
      have hGetBg : ∀ (i : ℕ), orb.length ≤ i →
          cycs_mod.getD i [] = bgCycles.getD (i - orb.length) [] := by
        intro i hge
        dsimp only [cycs_mod]
        have hge_map : (orb.map (fun L_orb => L_orb.flatMap B)).length ≤ i := by simpa using hge
        rw [getD_append_hi _ bgCycles i [] hge_map]
        simp
      have hOrbBgDisj : ∀ (i : ℕ) (hi : i < orb.length) (c : ℕ) (hc : c < bgCycles.length),
          List.Disjoint ((orb[i]'hi).flatMap B) (bgCycles.getD c []) := by
        intro i hi c hc
        rw [List.disjoint_left]
        intro e he_orb he_bg
        rcases List.mem_flatMap.mp he_orb with ⟨j, _, heB⟩
        have hcyc_mem : bgCycles.getD c [] ∈ bgCycles := getD_mem bgCycles c [] hc
        exact hB_bg_disj j e heB _ hcyc_mem he_bg
      by_cases h1 : i₁ < orb.length
      · by_cases h2 : i₂ < orb.length
        · rw [hGetOrb i₁ h1, hGetOrb i₂ h2, List.disjoint_left]
          intro e he₁ he₂
          rcases List.mem_flatMap.mp he₁ with ⟨j₁, hj₁, heB₁⟩
          rcases List.mem_flatMap.mp he₂ with ⟨j₂, hj₂, heB₂⟩
          by_cases hj : j₁ = j₂
          · subst hj
            have hc_eq : (⟨i₁, h1⟩ : Fin orb.length) = ⟨i₂, h2⟩ :=
              (hOrb_part j₁).unique hj₁ hj₂
            exact hne (congrArg Fin.val hc_eq)
          · exact List.disjoint_left.mp (hB_disj j₁ j₂ hj) heB₁ heB₂
        · have hge2 : orb.length ≤ i₂ := by omega
          have hc2 : i₂ - orb.length < bgCycles.length := by omega
          rw [hGetOrb i₁ h1, hGetBg i₂ hge2]
          exact hOrbBgDisj i₁ h1 (i₂ - orb.length) hc2
      · have hge1 : orb.length ≤ i₁ := by omega
        have hc1 : i₁ - orb.length < bgCycles.length := by omega
        by_cases h2 : i₂ < orb.length
        · rw [hGetBg i₁ hge1, hGetOrb i₂ h2]
          exact (hOrbBgDisj i₂ h2 (i₁ - orb.length) hc1).symm
        · have hge2 : orb.length ≤ i₂ := by omega
          have hc2 : i₂ - orb.length < bgCycles.length := by omega
          rw [hGetBg i₁ hge1, hGetBg i₂ hge2]
          exact hBgDisj (i₁ - orb.length) hc1 (i₂ - orb.length) hc2 (by omega)
    · intro e he
      rcases hEds_cov e he with ⟨j, heB⟩ | ⟨cyc, hcyc, heC⟩
      · obtain ⟨c, hjc⟩ := (hOrb_part j).exists
        refine ⟨(orb[c.val]'c.isLt).flatMap B, ?_, List.mem_flatMap.mpr ⟨j, hjc, heB⟩⟩
        exact List.mem_append_left _ (List.mem_map.mpr ⟨orb[c.val]'c.isLt, List.getElem_mem c.isLt, rfl⟩)
      · exact ⟨cyc, List.mem_append_right _ hcyc, heC⟩

  
  refine ⟨nextIn, extChains, bgCycles, ?_⟩
  intro bgScs_m
  refine ⟨?_, by simp [bgScs_m], ?_, hExtInj, hExtBgDisj, hBgDisj, hInSurfNext, ?_, ?_⟩
  · 
    intro j
    have hL1 : 1 ≤ L j := hL_pos j
    have hlen : (extChains j).length = L j + 1 := hExtLen j
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [hExtGetD j 0 (by omega), Function.iterate_zero, id_eq]
    · have hsub : (extChains j).length - 1 = L j := by omega
      rw [hsub, hExtGetD j (L j) (by omega), hNextIn_eq j]
    · intro idx hidx
      dsimp only
      have hget := hExtGetD j idx hidx
      have hle : idx ≤ L j := by omega
      rcases hChainMemV₀ j idx hle with ⟨heds, hv₀_not⟩
      rcases (hExtEdge_m _).mp ⟨heds, hv₀_not⟩ with ⟨hdir, _, ht1, ht2⟩
      rcases hDirVerts _ hdir with ⟨hv1, hv2⟩
      rw [hget]
      refine ⟨hv1, hv2, hv₀_not, ht1, ht2, ?_⟩
      intro hpos hidx1
      have hD := hChainD j idx (by omega)
      have hC := hChainC j idx hpos hle
      exact not_bdy_of_not_in_out (fun j' h => hD.2.2 ⟨j', h⟩) hC.2.2
    · intro idx hidx1
      have hlt_L : idx < L j := by omega
      have hD := hChainD j idx hlt_L
      have hne_in : ∀ j' : Fin k, (nxt_m^[idx]) (eOut j) ≠ bdyEdges ⟨2 * j'.val, by omega⟩ :=
        fun j' h => hD.2.2 ⟨j', h⟩
      have hfull := hExtStepFull _ hD.1 hD.2.1 hne_in
      rw [hExtStepM j idx hidx1, hExtGetD j idx (by omega)]
      exact hfull.2.2.2
  · 
    intro cyc hcyc
    rcases hBgMem.mp hcyc with ⟨hcyc_m, hnov₀⟩
    have hp3 : 3 ≤ cyc.length := hCycLen3 cyc hcyc_m
    rcases hSlice_m.2.2.2.2.1 cyc hcyc_m with ⟨_, hnd, heds_all, hstep_all, _⟩
    refine ⟨hp3, hnd, ?_, ?_⟩
    · intro e he
      have hv₀_not := hnov₀ e he
      rcases (hExtEdge_m e).mp ⟨heds_all e he, hv₀_not⟩ with ⟨hdir, _, ht1, ht2⟩
      rcases hDirVerts e hdir with ⟨hv1, hv2⟩
      exact ⟨hv1, hv2, hv₀_not, ht1, ht2, hBgNoBdy cyc hcyc e he⟩
    · intro idx hidx
      let e := cyc.getD idx (0, 0)
      have he_mem : e ∈ cyc := getD_mem cyc idx (0, 0) hidx
      have hne_in : ∀ j' : Fin k, e ≠ bdyEdges ⟨2 * j'.val, by omega⟩ :=
        fun j' => hBgNoBdy cyc hcyc e he_mem ⟨2 * j'.val, by omega⟩
      have hfull := hExtStepFull e (heds_all e he_mem) (hnov₀ e he_mem) hne_in
      rw [hstep_all idx hidx]
      exact hfull.2.2.2
  · 
    intro orb_m hOrb_cyc hOrb_part
    let B_m : Fin k → List (ℕ × ℕ) :=
      fun j => ((lowRuns j).map (fun u => (v₀, u))) ++ extChains j
    exact orbit_splicing (fun j => nextIn j) eds_m nxt_m B_m orb_m
      (by
        intro j
        let sp := (lowRuns j).map (fun u => (v₀, u))
        have hlo_len : 1 ≤ (lowRuns j).length := (hRunsProps j).1
        have hsp_len : sp.length = (lowRuns j).length := List.length_map _
        have hext_len : (extChains j).length = L j + 1 := hExtLen j
        have hL1 : 1 ≤ L j := hL_pos j
        have hsp_nd : sp.Nodup :=
          ((hRunsProps j).2.2.1).map (fun u₁ u₂ h => (Prod.mk.inj h).2)
        have hsp_ext_disj : List.Disjoint sp (extChains j) := by
          rw [List.disjoint_left]
          intro e he_sp he_ext
          rcases List.mem_map.mp he_sp with ⟨u, _, rfl⟩
          rcases List.mem_iff_getElem.mp he_ext with ⟨idx, hidx, hidx_eq⟩
          have hget := hExtGetD j idx hidx
          rw [List.getD_eq_getElem (extChains j) (0, 0) hidx, hidx_eq] at hget
          have hv₀_not := (hChainMemV₀ j idx (by omega)).2
          rw [← hget] at hv₀_not
          exact hv₀_not (by simp)
        have hBm_nd : (B_m j).Nodup :=
          List.nodup_append.mpr ⟨hsp_nd, hExtNodup j,
            fun a ha b hb heq => List.disjoint_left.mp hsp_ext_disj ha (heq ▸ hb)⟩
        have hBm_eds : ∀ e ∈ B_m j, e ∈ eds_m := by
          intro e he
          rcases List.mem_append.mp he with he_sp | he_ext
          · rcases List.mem_map.mp he_sp with ⟨u, hu, rfl⟩
            exact hStar_m.2.1 j u hu
          · rcases List.mem_iff_getElem.mp he_ext with ⟨idx, hidx, hidx_eq⟩
            have hget := hExtGetD j idx hidx
            rw [List.getD_eq_getElem (extChains j) (0, 0) hidx, hidx_eq] at hget
            rw [hget]
            exact (hChainMemV₀ j idx (by omega)).1
        refine ⟨by dsimp [B_m]; rw [List.length_append, hsp_len, hext_len]; omega,
                hBm_nd, hBm_eds, ?_, ?_⟩
        · intro r hr
          dsimp only [B_m] at hr ⊢
          rw [List.length_append, hsp_len] at hr
          by_cases hlt : r + 1 < (lowRuns j).length
          · rw [getD_append_lo sp (extChains j) (r + 1) (0, 0) (by omega),
                getD_append_lo sp (extChains j) r (0, 0) (by omega),
                getD_map _ (lowRuns j) (r + 1) 0 (0, 0) hlt,
                getD_map _ (lowRuns j) r 0 (0, 0) (by omega)]
            exact ((hStar_m.2.2 j).2.1 r hlt).symm
          · by_cases heq : r + 1 = (lowRuns j).length
            · have hr_eq : r = (lowRuns j).length - 1 := by omega
              rw [heq, getD_append_hi sp (extChains j) (lowRuns j).length (0, 0) (by omega),
                  hsp_len, Nat.sub_self,
                  hr_eq, getD_append_lo sp (extChains j) ((lowRuns j).length - 1) (0, 0) (by omega),
                  getD_map _ (lowRuns j) ((lowRuns j).length - 1) 0 (0, 0) (by omega),
                  hExtGetD j 0 (by omega), Function.iterate_zero, id_eq]
              exact ((hStar_m.2.2 j).2.2).symm
            · have hge : (lowRuns j).length ≤ r := by omega
              rw [getD_append_hi sp (extChains j) (r + 1) (0, 0) (by omega),
                  getD_append_hi sp (extChains j) r (0, 0) (by omega), hsp_len]
              have hsub : r + 1 - (lowRuns j).length = (r - (lowRuns j).length) + 1 := by omega
              rw [hsub]
              exact hExtStepM j (r - (lowRuns j).length) (by omega)
        · dsimp only [B_m]
          have hlo_next : 0 < ((lowRuns (nextIn j)).map (fun u => (v₀, u))).length := by
            rw [List.length_map]; have := (hRunsProps (nextIn j)).1; omega
          have hlo_next0 : 0 < (lowRuns (nextIn j)).length := (hRunsProps (nextIn j)).1
          rw [getD_append_lo _ (extChains (nextIn j)) 0 (0, 0) hlo_next,
              getD_map _ (lowRuns (nextIn j)) 0 0 (0, 0) hlo_next0,
              List.length_append, hsp_len, hext_len,
              getD_append_hi sp (extChains j) ((lowRuns j).length + (L j + 1) - 1) (0, 0) (by omega),
              hsp_len]
          have hsub_end : (lowRuns j).length + (L j + 1) - 1 - (lowRuns j).length = L j := by omega
          rw [hsub_end, hExtGetD j (L j) (by omega), hNextIn_eq j]
          exact ((hStar_m.2.2 (nextIn j)).1).symm)
      (by
        intro j₁ j₂ hne
        rw [List.disjoint_left]
        intro e he₁ he₂
        rcases List.mem_append.mp he₁ with hsp₁ | hext₁
        · rcases List.mem_map.mp hsp₁ with ⟨u₁, hu₁, rfl⟩
          rcases List.mem_append.mp he₂ with hsp₂ | hext₂
          · rcases List.mem_map.mp hsp₂ with ⟨u₂, hu₂, heq⟩
            rcases Prod.mk.inj heq with ⟨_, rfl⟩
            exact List.disjoint_left.mp (hRunsDisj j₁ j₂ hne).1 hu₁ hu₂
          · rcases List.mem_iff_getElem.mp hext₂ with ⟨idx₂, hidx₂, hidx₂_eq⟩
            have hget := hExtGetD j₂ idx₂ hidx₂
            rw [List.getD_eq_getElem (extChains j₂) (0, 0) hidx₂, hidx₂_eq] at hget
            have hv₀_not := (hChainMemV₀ j₂ idx₂ (by rw [hExtLen] at hidx₂; omega)).2
            rw [← hget] at hv₀_not
            exact hv₀_not (by simp)
        · rcases List.mem_iff_getElem.mp hext₁ with ⟨idx₁, hidx₁, hidx₁_eq⟩
          have hget₁ : (extChains j₁).getD idx₁ (0, 0) = e := by
            rw [List.getD_eq_getElem (extChains j₁) (0, 0) hidx₁]; exact hidx₁_eq
          rcases List.mem_append.mp he₂ with hsp₂ | hext₂
          · rcases List.mem_map.mp hsp₂ with ⟨u₂, _, rfl⟩
            have hget := hExtGetD j₁ idx₁ hidx₁
            rw [hget₁] at hget
            have hv₀_not := (hChainMemV₀ j₁ idx₁ (by rw [hExtLen] at hidx₁; omega)).2
            rw [← hget] at hv₀_not
            exact hv₀_not (by simp)
          · rcases List.mem_iff_getElem.mp hext₂ with ⟨idx₂, hidx₂, hidx₂_eq⟩
            have hget₂ : (extChains j₂).getD idx₂ (0, 0) = e := by
              rw [List.getD_eq_getElem (extChains j₂) (0, 0) hidx₂]; exact hidx₂_eq
            exact hne (hExtInj j₁ j₂ idx₁ hidx₁ idx₂ hidx₂ (hget₁.trans hget₂.symm)).1)
      (by
        intro cyc hcyc
        rcases hBgMem.mp hcyc with ⟨hcyc_m, _⟩
        rcases hSlice_m.2.2.2.2.1 cyc hcyc_m with ⟨_, _, heds_all, hstep_all, _⟩
        exact ⟨heds_all, hstep_all⟩)
      (by
        intro j e heB cyc hcyc heC
        rcases List.mem_append.mp heB with hsp | hext
        · rcases List.mem_map.mp hsp with ⟨u, _, rfl⟩
          exact (hBgMem.mp hcyc).2 (v₀, u) heC (by simp)
        · exact hExtBgDisj j e hext cyc hcyc heC)
      (by
        intro e he
        by_cases hv : v₀ ∈ [e.1, e.2]
        · obtain ⟨j, u, hu, rfl⟩ := (hStar_m.1 e he).mp hv
          exact Or.inl ⟨j, List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩)⟩
        · rcases hExtPart e he hv with ⟨j, he_ext⟩ | ⟨cyc, hcyc, heC⟩
          · exact Or.inl ⟨j, List.mem_append_right _ he_ext⟩
          · exact Or.inr ⟨cyc, hcyc, heC⟩)
      hOrb_cyc hOrb_part
  · 
    intro orb_p hOrb_cyc hOrb_part
    let predK : Fin k → Fin k := fun j_in => ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    let succK : Fin k → Fin k := fun j_hi => ⟨(j_hi.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have predK_succK : ∀ j_hi : Fin k, predK (succK j_hi) = j_hi := by
      intro j_hi; apply Fin.ext; dsimp [predK, succK]
      have := j_hi.isLt
      rcases hk with rfl | rfl <;> omega
    have succK_predK : ∀ j_in : Fin k, succK (predK j_in) = j_in := by
      intro j_in; apply Fin.ext; dsimp [predK, succK]
      have := j_in.isLt
      rcases hk with rfl | rfl <;> omega
    have predK_inj : ∀ j₁ j₂ : Fin k, predK j₁ = predK j₂ → j₁ = j₂ := by
      intro j₁ j₂ h
      rw [← succK_predK j₁, ← succK_predK j₂, h]
    let π_p : Fin k → Fin k :=
      fun j_in => nextIn ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    let B_p : Fin k → List (ℕ × ℕ) := fun j_in =>
      let j_hi : Fin k := ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      ((highRuns j_hi).reverse.map (fun w => (w, v₀))) ++ extChains j_hi
    exact orbit_splicing π_p eds_p nxt_p B_p orb_p
      (by
        intro j_in
        let j_hi := predK j_in
        let hrRev := (highRuns j_hi).reverse
        let sp := hrRev.map (fun w => (w, v₀))
        have hhi_len : 1 ≤ hrRev.length := by
          rw [List.length_reverse]; exact (hRunsProps j_hi).2.1
        have hsp_len : sp.length = hrRev.length := List.length_map _
        have hext_len : (extChains j_hi).length = L j_hi + 1 := hExtLen j_hi
        have hL1 : 1 ≤ L j_hi := hL_pos j_hi
        have hsp_nd : sp.Nodup :=
          (List.nodup_reverse.mpr (hRunsProps j_hi).2.2.2.1).map
            (fun w₁ w₂ h => (Prod.mk.inj h).1)
        have hsp_ext_disj : List.Disjoint sp (extChains j_hi) := by
          rw [List.disjoint_left]
          intro e he_sp he_ext
          rcases List.mem_map.mp he_sp with ⟨w, _, rfl⟩
          rcases List.mem_iff_getElem.mp he_ext with ⟨idx, hidx, hidx_eq⟩
          have hget := hExtGetD j_hi idx hidx
          rw [List.getD_eq_getElem (extChains j_hi) (0, 0) hidx, hidx_eq] at hget
          have hv₀_not := (hChainMemV₀ j_hi idx (by omega)).2
          rw [← hget] at hv₀_not
          exact hv₀_not (by simp)
        have hBp_nd : (B_p j_in).Nodup := by
          change (sp ++ extChains j_hi).Nodup
          exact List.nodup_append.mpr ⟨hsp_nd, hExtNodup j_hi,
            fun a ha b hb heq => List.disjoint_left.mp hsp_ext_disj ha (heq ▸ hb)⟩
        have hBp_eds : ∀ e ∈ B_p j_in, e ∈ eds_p := by
          intro e he
          change e ∈ sp ++ extChains j_hi at he
          rcases List.mem_append.mp he with he_sp | he_ext
          · rcases List.mem_map.mp he_sp with ⟨w, hw_rev, rfl⟩
            exact hStar_p.2.1 j_hi w (List.mem_reverse.mp hw_rev)
          · rcases List.mem_iff_getElem.mp he_ext with ⟨idx, hidx, hidx_eq⟩
            have hget := hExtGetD j_hi idx hidx
            rw [List.getD_eq_getElem (extChains j_hi) (0, 0) hidx, hidx_eq] at hget
            rcases hChainMemV₀ j_hi idx (by omega) with ⟨heds_m, hv₀_not⟩
            rw [hget]
            exact ((hExtEdge_p _).mpr ((hExtEdge_m _).mp ⟨heds_m, hv₀_not⟩)).1
        refine ⟨by change 1 ≤ (sp ++ extChains j_hi).length;
                   rw [List.length_append, hsp_len, hext_len]; omega,
                hBp_nd, hBp_eds, ?_, ?_⟩
        · intro r hr
          change r + 1 < (sp ++ extChains j_hi).length at hr
          change (sp ++ extChains j_hi).getD (r + 1) (0, 0) =
            nxt_p ((sp ++ extChains j_hi).getD r (0, 0))
          rw [List.length_append, hsp_len] at hr
          by_cases hlt : r + 1 < hrRev.length
          · rw [getD_append_lo sp (extChains j_hi) (r + 1) (0, 0) (by omega),
                getD_append_lo sp (extChains j_hi) r (0, 0) (by omega),
                getD_map _ hrRev (r + 1) 0 (0, 0) hlt,
                getD_map _ hrRev r 0 (0, 0) (by omega)]
            exact ((hStar_p.2.2 j_in).2.1 r hlt).symm
          · by_cases heq : r + 1 = hrRev.length
            · have hr_eq : r = hrRev.length - 1 := by omega
              rw [heq, getD_append_hi sp (extChains j_hi) hrRev.length (0, 0) (by omega),
                  hsp_len, Nat.sub_self,
                  hr_eq, getD_append_lo sp (extChains j_hi) (hrRev.length - 1) (0, 0) (by omega),
                  getD_map _ hrRev (hrRev.length - 1) 0 (0, 0) (by omega),
                  hExtGetD j_hi 0 (by omega), Function.iterate_zero, id_eq]
              exact ((hStar_p.2.2 j_in).2.2).symm
            · have hge : hrRev.length ≤ r := by omega
              rw [getD_append_hi sp (extChains j_hi) (r + 1) (0, 0) (by omega),
                  getD_append_hi sp (extChains j_hi) r (0, 0) (by omega), hsp_len]
              let idx := r - hrRev.length
              have hsub : r + 1 - hrRev.length = idx + 1 := by omega
              have hidx1 : idx + 1 < (extChains j_hi).length := by omega
              have hD := hChainD j_hi idx (by omega)
              have hne_in : ∀ j' : Fin k,
                  (nxt_m^[idx]) (eOut j_hi) ≠ bdyEdges ⟨2 * j'.val, by omega⟩ :=
                fun j' h => hD.2.2 ⟨j', h⟩
              have hNxtEq := (hExtStepFull _ hD.1 hD.2.1 hne_in).1
              rw [hsub, hExtStepM j_hi idx hidx1, hExtGetD j_hi idx (by omega), hNxtEq]
        · let j_in' := π_p j_in
          let j_hi' := predK j_in'
          let hrRev' := (highRuns j_hi').reverse
          have hhi'_pos : 0 < hrRev'.length := by
            rw [List.length_reverse]; exact (hRunsProps j_hi').2.1
          have hsp'_pos : 0 < (hrRev'.map (fun w => (w, v₀))).length := by
            rw [List.length_map]; exact hhi'_pos
          change ((hrRev'.map (fun w => (w, v₀))) ++ extChains j_hi').getD 0 (0, 0) =
            nxt_p ((sp ++ extChains j_hi).getD ((sp ++ extChains j_hi).length - 1) (0, 0))
          rw [getD_append_lo _ (extChains j_hi') 0 (0, 0) hsp'_pos,
              getD_map _ hrRev' 0 0 (0, 0) hhi'_pos,
              List.length_append, hsp_len, hext_len,
              getD_append_hi sp (extChains j_hi) (hrRev.length + (L j_hi + 1) - 1) (0, 0) (by omega),
              hsp_len]
          have hsub_end : hrRev.length + (L j_hi + 1) - 1 - hrRev.length = L j_hi := by omega
          rw [hsub_end, hExtGetD j_hi (L j_hi) (by omega), hNextIn_eq j_hi]
          exact ((hStar_p.2.2 j_in').1).symm)
      (by
        intro j₁ j₂ hne
        have hne_hi : predK j₁ ≠ predK j₂ := fun h => hne (predK_inj j₁ j₂ h)
        rw [List.disjoint_left]
        intro e he₁ he₂
        change e ∈ ((highRuns (predK j₁)).reverse.map (fun w => (w, v₀))) ++ extChains (predK j₁) at he₁
        change e ∈ ((highRuns (predK j₂)).reverse.map (fun w => (w, v₀))) ++ extChains (predK j₂) at he₂
        rcases List.mem_append.mp he₁ with hsp₁ | hext₁
        · rcases List.mem_map.mp hsp₁ with ⟨w₁, hw₁, rfl⟩
          rcases List.mem_append.mp he₂ with hsp₂ | hext₂
          · rcases List.mem_map.mp hsp₂ with ⟨w₂, hw₂, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, _⟩
            exact List.disjoint_left.mp (hRunsDisj (predK j₁) (predK j₂) hne_hi).2
              (List.mem_reverse.mp hw₁) (List.mem_reverse.mp hw₂)
          · rcases List.mem_iff_getElem.mp hext₂ with ⟨idx₂, hidx₂, hidx₂_eq⟩
            have hget := hExtGetD (predK j₂) idx₂ hidx₂
            rw [List.getD_eq_getElem (extChains (predK j₂)) (0, 0) hidx₂, hidx₂_eq] at hget
            have hv₀_not := (hChainMemV₀ (predK j₂) idx₂ (by rw [hExtLen] at hidx₂; omega)).2
            rw [← hget] at hv₀_not
            exact hv₀_not (by simp)
        · rcases List.mem_iff_getElem.mp hext₁ with ⟨idx₁, hidx₁, hidx₁_eq⟩
          have hget₁ : (extChains (predK j₁)).getD idx₁ (0, 0) = e := by
            rw [List.getD_eq_getElem (extChains (predK j₁)) (0, 0) hidx₁]; exact hidx₁_eq
          rcases List.mem_append.mp he₂ with hsp₂ | hext₂
          · rcases List.mem_map.mp hsp₂ with ⟨w₂, _, rfl⟩
            have hget := hExtGetD (predK j₁) idx₁ hidx₁
            rw [hget₁] at hget
            have hv₀_not := (hChainMemV₀ (predK j₁) idx₁ (by rw [hExtLen] at hidx₁; omega)).2
            rw [← hget] at hv₀_not
            exact hv₀_not (by simp)
          · rcases List.mem_iff_getElem.mp hext₂ with ⟨idx₂, hidx₂, hidx₂_eq⟩
            have hget₂ : (extChains (predK j₂)).getD idx₂ (0, 0) = e := by
              rw [List.getD_eq_getElem (extChains (predK j₂)) (0, 0) hidx₂]; exact hidx₂_eq
            exact hne_hi (hExtInj (predK j₁) (predK j₂) idx₁ hidx₁ idx₂ hidx₂
              (hget₁.trans hget₂.symm)).1)
      (by
        intro cyc hcyc
        rcases hBgMem.mp hcyc with ⟨hcyc_m, hnov₀⟩
        rcases hSlice_m.2.2.2.2.1 cyc hcyc_m with ⟨_, _, heds_all, hstep_all, _⟩
        refine ⟨?_, ?_⟩
        · intro e he
          exact ((hExtEdge_p e).mpr ((hExtEdge_m e).mp ⟨heds_all e he, hnov₀ e he⟩)).1
        · intro idx hidx
          let e := cyc.getD idx (0, 0)
          have he_mem : e ∈ cyc := getD_mem cyc idx (0, 0) hidx
          have hne_in : ∀ j' : Fin k, e ≠ bdyEdges ⟨2 * j'.val, by omega⟩ :=
            fun j' => hBgNoBdy cyc hcyc e he_mem ⟨2 * j'.val, by omega⟩
          have hNxtEq := (hExtStepFull e (heds_all e he_mem) (hnov₀ e he_mem) hne_in).1
          rw [hNxtEq]
          exact hstep_all idx hidx)
      (by
        intro j_in e heB cyc hcyc heC
        rcases List.mem_append.mp heB with hsp | hext
        · rcases List.mem_map.mp hsp with ⟨w, _, rfl⟩
          exact (hBgMem.mp hcyc).2 (w, v₀) heC (by simp)
        · exact hExtBgDisj (predK j_in) e hext cyc hcyc heC)
      (by
        intro e he_p
        by_cases hv : v₀ ∈ [e.1, e.2]
        · obtain ⟨j_hi, w, hw, rfl⟩ := (hStar_p.1 e he_p).mp hv
          refine Or.inl ⟨succK j_hi, ?_⟩
          change (w, v₀) ∈ ((highRuns (predK (succK j_hi))).reverse.map (fun w => (w, v₀))) ++
            extChains (predK (succK j_hi))
          rw [predK_succK j_hi]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨w, List.mem_reverse.mpr hw, rfl⟩)
        · have he_m : e ∈ eds_m := ((hExtEdge_m e).mpr ((hExtEdge_p e).mp ⟨he_p, hv⟩)).1
          rcases hExtPart e he_m hv with ⟨j_hi, he_ext⟩ | ⟨cyc, hcyc, heC⟩
          · refine Or.inl ⟨succK j_hi, ?_⟩
            change e ∈ ((highRuns (predK (succK j_hi))).reverse.map (fun w => (w, v₀))) ++
              extChains (predK (succK j_hi))
            rw [predK_succK j_hi]
            exact List.mem_append_right _ he_ext
          · exact Or.inr ⟨cyc, hcyc, heC⟩)
      hOrb_cyc hOrb_part


theorem saddle_sublevel_merge_bijection (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (hk : k = 2 ∨ k = 3)
    (lowRuns : Fin k → List ℕ)
    (t₀_m t₀_p : ℝ)
    (hR : 2 ≤ R)
    (hBdy : ∀ w, hexPolarNumIntVerts R ≤ w → w < hexPolarNumVerts R → (X w).2 = 0)
    (hv₀ : v₀ < hexPolarNumIntVerts R)
    (ht_ord : 0 < t₀_m ∧ t₀_m < (X v₀).2 ∧ (X v₀).2 < t₀_p)
    (hU_sep : ∀ u < hexPolarNumVerts R, u ≠ v₀ → ((X u).2 < t₀_p → (X u).2 < t₀_m))
    (hStarNbrs : ∀ T ∈ hexPolarTriangles R, v₀ ∈ [T.1, T.2.1, T.2.2] →
      ∀ u ∈ [T.1, T.2.1, T.2.2], u ≠ v₀ → (X u).2 < t₀_p → ∃ j : Fin k, u ∈ lowRuns j)
    (hLowProps : ∀ j : Fin k,
      1 ≤ (lowRuns j).length ∧
      (∀ u ∈ lowRuns j, u < hexPolarNumVerts R ∧ u ≠ v₀ ∧ (X u).2 < t₀_m) ∧
      (∃ w_hi : ℕ, triMemStar R v₀ w_hi ((lowRuns j).getD 0 0)) ∧
      (∀ r : ℕ, r + 1 < (lowRuns j).length →
        triMemStar R v₀ ((lowRuns j).getD r 0) ((lowRuns j).getD (r + 1) 0))) :
    let q_m := rawSliceNumSecond R X t₀_m
    let inSurf_m : Fin k → ℕ := fun j => sublevelCompIdx R X t₀_m ((lowRuns j).getD 0 0)
    let step1 := fun β : ℕ =>
      if inSurf_m ⟨0, by omega⟩ = inSurf_m ⟨1 % k, Nat.mod_lt _ (by omega)⟩ then β
      else mergeSurfIdx (inSurf_m ⟨0, by omega⟩) (inSurf_m ⟨1 % k, Nat.mod_lt _ (by omega)⟩) β
    let q_mid :=
      if inSurf_m ⟨0, by omega⟩ = inSurf_m ⟨1 % k, Nat.mod_lt _ (by omega)⟩ then q_m else q_m - 1
    let step2 := fun β : ℕ =>
      if k = 2 then step1 β
      else
        let b0 := step1 (inSurf_m ⟨0, by omega⟩)
        let b2 := step1 (inSurf_m ⟨2 % k, Nat.mod_lt _ (by omega)⟩)
        if b0 = b2 then step1 β else mergeSurfIdx b0 b2 (step1 β)
    let q_end :=
      if k = 2 then q_mid
      else
        let b0 := step1 (inSurf_m ⟨0, by omega⟩)
        let b2 := step1 (inSurf_m ⟨2 % k, Nat.mod_lt _ (by omega)⟩)
        if b0 = b2 then q_mid else q_mid - 1
    (∀ j : Fin k, step2 (inSurf_m j) = step2 (inSurf_m ⟨0, by omega⟩)) ∧
    rawSliceNumSecond R X t₀_p = q_end ∧
    ∃ τ_p : ℕ → ℕ,
      τ_p 0 = 0 ∧
      Set.BijOn τ_p (Set.Icc 1 q_end) (Set.Icc 1 q_end) ∧
      (∀ u < hexPolarNumVerts R, u ≠ v₀ → (X u).2 < t₀_m →
        τ_p (sublevelCompIdx R X t₀_p u) = step2 (sublevelCompIdx R X t₀_m u)) ∧
      τ_p (sublevelCompIdx R X t₀_p v₀) = step2 (inSurf_m ⟨0, by omega⟩) :=
by
  
  
  
  have cdec_eq : ∀ {P Q : Prop}, (P ↔ Q) →
      @decide P (Classical.propDecidable _) = @decide Q (Classical.propDecidable _) :=
    fun h => @decide_eq_decide _ _ (Classical.propDecidable _) (Classical.propDecidable _) |>.mpr h

  have s1_spec : ∀ (t : ℝ),
      (∀ u : ℕ, sublevelCompIdx R X t u ≤ rawSliceNumSecond R X t) ∧
      sublevelCompIdx R X t (hexPolarNumIntVerts R) = 0 ∧
      (∀ u₁ u₂ : ℕ,
        Relation.ReflTransGen (SublevelStep R X t) u₁ u₂ →
          Relation.ReflTransGen (SublevelStep R X t) u₂ u₁ ∧
          sublevelCompIdx R X t u₁ = sublevelCompIdx R X t u₂) ∧
      (∀ u ∈ sublevelLowVerts R X t,
        sublevelCompIdx R X t u = 0 ↔
          Relation.ReflTransGen (SublevelStep R X t) u (hexPolarNumIntVerts R)) ∧
      (∀ u₁ ∈ sublevelLowVerts R X t, ∀ u₂ ∈ sublevelLowVerts R X t,
        sublevelCompIdx R X t u₁ = sublevelCompIdx R X t u₂ ↔
          Relation.ReflTransGen (SublevelStep R X t) u₁ u₂) ∧
      (∀ (idx : ℕ) (hidx : idx < (sublevelNonRootReps R X t).length),
        let r := (sublevelNonRootReps R X t)[idx]'hidx
        r ∈ sublevelLowVerts R X t ∧
        ¬ Relation.ReflTransGen (SublevelStep R X t) r (hexPolarNumIntVerts R) ∧
        sublevelCompIdx R X t r = idx + 1) ∧
      (∀ u ∈ sublevelLowVerts R X t,
        ¬ Relation.ReflTransGen (SublevelStep R X t) u (hexPolarNumIntVerts R) →
        ∃ (idx : ℕ) (hidx : idx < (sublevelNonRootReps R X t).length),
          sublevelCompIdx R X t u = idx + 1 ∧
          Relation.ReflTransGen (SublevelStep R X t) u
            ((sublevelNonRootReps R X t)[idx]'hidx)) := by
    intro t
    let N := hexPolarNumIntVerts R
    let low := sublevelLowVerts R X t
    let reps := sublevelNonRootReps R X t
    let S := SublevelStep R X t
    let E := Relation.ReflTransGen S
    have hS_symm : ∀ {a b : ℕ}, S a b → S b a := by
      rintro a b ⟨h1, h2, h3, h4, T, hT, hm1, hm2⟩
      exact ⟨h2, h1, h4, h3, T, hT, hm2, hm1⟩
    have hE_symm : ∀ {a b : ℕ}, E a b → E b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact (Relation.ReflTransGen.single (hS_symm hbc)).trans ih
    have h_le : ∀ u : ℕ, sublevelCompIdx R X t u ≤ rawSliceNumSecond R X t := by
      intro u
      unfold sublevelCompIdx rawSliceNumSecond
      split_ifs
      · exact Nat.zero_le _
      · dsimp only
        generalize hf :
          (List.range (sublevelNonRootReps R X t).length).find?
            (fun idx =>
              @decide
                (Relation.ReflTransGen (SublevelStep R X t) u
                  ((sublevelNonRootReps R X t).getD idx 0))
                (Classical.propDecidable _)) = opt
        cases opt with
        | none => exact Nat.zero_le _
        | some idx =>
            dsimp only
            have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hf)
            omega
    have h_root : sublevelCompIdx R X t N = 0 := by
      unfold sublevelCompIdx
      have hrefl : @decide (Relation.ReflTransGen (SublevelStep R X t) N (hexPolarNumIntVerts R))
          (Classical.propDecidable _) = true :=
        @decide_eq_true_eq _ (Classical.propDecidable _) |>.mpr Relation.ReflTransGen.refl
      rw [if_pos hrefl]
    have h_inv : ∀ u₁ u₂ : ℕ, E u₁ u₂ → E u₂ u₁ ∧ sublevelCompIdx R X t u₁ = sublevelCompIdx R X t u₂ := by
      intro u₁ u₂ h12
      have h21 := hE_symm h12
      refine ⟨h21, ?_⟩
      have hiff : ∀ z : ℕ, E u₁ z ↔ E u₂ z :=
        fun z => ⟨fun hz => h21.trans hz, fun hz => h12.trans hz⟩
      unfold sublevelCompIdx
      have hd1 : @decide (E u₁ N) (Classical.propDecidable _) =
          @decide (E u₂ N) (Classical.propDecidable _) := cdec_eq (hiff N)
      have hd2 : (fun idx => @decide (E u₁ (reps.getD idx 0)) (Classical.propDecidable _)) =
          (fun idx => @decide (E u₂ (reps.getD idx 0)) (Classical.propDecidable _)) := by
        funext idx
        exact cdec_eq (hiff _)
      change (if @decide (E u₁ N) (Classical.propDecidable _) = true then 0 else _) =
        (if @decide (E u₂ N) (Classical.propDecidable _) = true then 0 else _)
      rw [hd1]
      split_ifs
      · rfl
      · dsimp only
        change (match (List.range reps.length).find?
            (fun idx => @decide (E u₁ (reps.getD idx 0)) (Classical.propDecidable _)) with
          | some idx => idx + 1 | none => 0) =
          (match (List.range reps.length).find?
            (fun idx => @decide (E u₂ (reps.getD idx 0)) (Classical.propDecidable _)) with
          | some idx => idx + 1 | none => 0)
        rw [hd2]
    have h_nd_reps : reps.Nodup := by
      have h1 : List.Pairwise (· < ·) (List.range (hexPolarNumVerts R)) := List.pairwise_lt_range
      have h2 : List.Pairwise (· < ·) low := h1.filter _
      have h3 : List.Pairwise (· < ·) reps := h2.filter _
      exact h3.imp ne_of_lt
    have h_reps_eval : ∀ (idx : ℕ) (hidx : idx < reps.length),
        let r := reps[idx]'hidx
        r ∈ low ∧ ¬ E r N ∧ sublevelCompIdx R X t r = idx + 1 := by
      intro idx hidx
      let r := reps[idx]'hidx
      have hr_in_reps : r ∈ reps := List.getElem_mem hidx
      have hr_unpack : r ∈ low ∧ (¬ E r N ∧ ∀ u' ∈ low, E r u' → r ≤ u') := by
        simpa only [reps, sublevelNonRootReps, List.mem_filter,
          @decide_eq_true_eq _ (Classical.propDecidable _)] using hr_in_reps
      rcases hr_unpack with ⟨hr_low, hr_nr, hr_min⟩
      refine ⟨hr_low, hr_nr, ?_⟩
      unfold sublevelCompIdx
      have h_if_false : ¬ (@decide (E r N) (Classical.propDecidable _) = true) := by
        rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
        exact hr_nr
      change (if @decide (E r N) (Classical.propDecidable _) = true then 0 else _) = idx + 1
      rw [if_neg h_if_false]
      dsimp only
      let p : ℕ → Bool := fun j => @decide (E r (reps.getD j 0)) (Classical.propDecidable _)
      have hp_idx : p idx = true := by
        dsimp only [p]
        rw [List.getD_eq_getElem reps 0 hidx, @decide_eq_true_eq _ (Classical.propDecidable _)]
      have hsome : ((List.range reps.length).find? p).isSome = true :=
        List.find?_isSome.mpr ⟨idx, List.mem_range.mpr hidx, hp_idx⟩
      change (match (List.range reps.length).find? p with
        | some j => j + 1 | none => 0) = idx + 1
      cases hfind : (List.range reps.length).find? p with
      | none =>
          rw [hfind] at hsome
          cases hsome
      | some j =>
          have hj_lt : j < reps.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hp_j : p j = true := List.find?_some hfind
          have hE_rj : E r (reps[j]'hj_lt) := by
            dsimp only [p] at hp_j
            rwa [List.getD_eq_getElem reps 0 hj_lt,
              @decide_eq_true_eq _ (Classical.propDecidable _)] at hp_j
          have hj_in_reps : reps[j]'hj_lt ∈ reps := List.getElem_mem hj_lt
          have hj_unpack : reps[j]'hj_lt ∈ low ∧
              (¬ E (reps[j]'hj_lt) N ∧ ∀ u' ∈ low, E (reps[j]'hj_lt) u' → reps[j]'hj_lt ≤ u') := by
            simpa only [reps, sublevelNonRootReps, List.mem_filter,
              @decide_eq_true_eq _ (Classical.propDecidable _)] using hj_in_reps
          have hle1 : r ≤ reps[j]'hj_lt := hr_min _ hj_unpack.1 hE_rj
          have hle2 : reps[j]'hj_lt ≤ r := hj_unpack.2.2 r hr_low (hE_symm hE_rj)
          have heq_elem : reps[idx]'hidx = reps[j]'hj_lt := Nat.le_antisymm hle1 hle2
          have hij : idx = j := (List.Nodup.getElem_inj_iff h_nd_reps).mp heq_elem
          dsimp only [reps, E, S, p] at hfind ⊢
          rw [hij]
    have h_lookup : ∀ u ∈ low, ¬ E u N →
        ∃ (idx : ℕ) (hidx : idx < reps.length),
          sublevelCompIdx R X t u = idx + 1 ∧ E u (reps[idx]'hidx) := by
      intro u hu_low hu_nr
      let F : Finset ℕ := (low.filter (fun z => @decide (E u z) (Classical.propDecidable _))).toFinset
      have hu_F : u ∈ F := by
        simp only [F, List.mem_toFinset, List.mem_filter,
          @decide_eq_true_eq _ (Classical.propDecidable _)]
        exact ⟨hu_low, Relation.ReflTransGen.refl⟩
      let r := F.min' ⟨u, hu_F⟩
      have hr_F : r ∈ F := Finset.min'_mem F ⟨u, hu_F⟩
      have hr_low_E : r ∈ low ∧ E u r := by
        simpa only [F, List.mem_toFinset, List.mem_filter,
          @decide_eq_true_eq _ (Classical.propDecidable _)] using hr_F
      rcases hr_low_E with ⟨hr_low, hE_ur⟩
      have hr_nr : ¬ E r N := fun hE_rN => hu_nr (hE_ur.trans hE_rN)
      have hr_min : ∀ u' ∈ low, E r u' → r ≤ u' := by
        intro u' hu'_low hE_ru'
        have hu'_F : u' ∈ F := by
          simp only [F, List.mem_toFinset, List.mem_filter,
            @decide_eq_true_eq _ (Classical.propDecidable _)]
          exact ⟨hu'_low, hE_ur.trans hE_ru'⟩
        exact Finset.min'_le F u' hu'_F
      have hr_reps : r ∈ reps := by
        simp only [reps, sublevelNonRootReps, List.mem_filter,
          @decide_eq_true_eq _ (Classical.propDecidable _)]
        exact ⟨hr_low, hr_nr, hr_min⟩
      obtain ⟨idx, hidx, hr_eq⟩ := List.mem_iff_getElem.mp hr_reps
      have hE_u_idx : E u (reps[idx]'hidx) := hr_eq ▸ hE_ur
      have hc_eq : sublevelCompIdx R X t u = idx + 1 :=
        (h_inv u (reps[idx]'hidx) hE_u_idx).2.trans (h_reps_eval idx hidx).2.2
      exact ⟨idx, hidx, hc_eq, hE_u_idx⟩
    have h_zero : ∀ u ∈ low, sublevelCompIdx R X t u = 0 ↔ E u N := by
      intro u hu_low
      constructor
      · intro hc0
        by_contra hnr
        obtain ⟨idx, _, hc_eq, _⟩ := h_lookup u hu_low hnr
        omega
      · intro hEuN
        unfold sublevelCompIdx
        have hd : @decide (E u N) (Classical.propDecidable _) = true :=
          @decide_eq_true_eq _ (Classical.propDecidable _) |>.mpr hEuN
        change (if @decide (E u N) (Classical.propDecidable _) = true then 0 else _) = 0
        rw [if_pos hd]
    have h_iff : ∀ u₁ ∈ low, ∀ u₂ ∈ low,
        sublevelCompIdx R X t u₁ = sublevelCompIdx R X t u₂ ↔ E u₁ u₂ := by
      intro u₁ hu₁ u₂ hu₂
      constructor
      · intro heq
        by_cases h1 : E u₁ N
        · have hc1 : sublevelCompIdx R X t u₁ = 0 := (h_zero u₁ hu₁).mpr h1
          have h2 : E u₂ N := (h_zero u₂ hu₂).mp (heq.symm.trans hc1)
          exact h1.trans (hE_symm h2)
        · obtain ⟨idx₁, hidx₁, hc1, hE1⟩ := h_lookup u₁ hu₁ h1
          have h2 : ¬ E u₂ N := by
            intro h2N
            have hc2 : sublevelCompIdx R X t u₂ = 0 := (h_zero u₂ hu₂).mpr h2N
            omega
          obtain ⟨idx₂, hidx₂, hc2, hE2⟩ := h_lookup u₂ hu₂ h2
          have hidx_eq : idx₁ = idx₂ := by omega
          subst hidx_eq
          exact hE1.trans (hE_symm hE2)
      · exact fun hE => (h_inv u₁ u₂ hE).2
    exact ⟨h_le, h_root, h_inv, h_zero, h_iff, h_reps_eval, h_lookup⟩

  
  
  
  have single_merge : ∀ (q α₁ α₂ : ℕ), α₁ ≤ q → α₂ ≤ q →
      let f := fun β : ℕ => if α₁ = α₂ then β else mergeSurfIdx α₁ α₂ β
      let q' := if α₁ = α₂ then q else q - 1
      f α₁ = f α₂ ∧
      f 0 = 0 ∧
      (∀ β ≤ q, f β ≤ q') ∧
      (∀ γ ≤ q', ∃ β ≤ q, f β = γ) ∧
      (∀ β₁ ≤ q, ∀ β₂ ≤ q,
        f β₁ = f β₂ ↔ β₁ = β₂ ∨ ((β₁ = α₁ ∨ β₁ = α₂) ∧ (β₂ = α₁ ∨ β₂ = α₂))) := by
    intro q α₁ α₂ hα₁ hα₂
    dsimp only
    have hf_eq : (if α₁ = α₂ then α₁ else mergeSurfIdx α₁ α₂ α₁) =
        (if α₁ = α₂ then α₂ else mergeSurfIdx α₁ α₂ α₂) := by
      unfold mergeSurfIdx
      simp only [beq_iff_eq, Nat.min_def, Nat.max_def]
      split_ifs <;> omega
    refine ⟨hf_eq, ?_, ?_, ?_, ?_⟩
    · unfold mergeSurfIdx
      simp only [beq_iff_eq, Nat.min_def, Nat.max_def]
      split_ifs <;> omega
    · intro β hβ
      unfold mergeSurfIdx
      simp only [beq_iff_eq, Nat.min_def, Nat.max_def]
      split_ifs <;> omega
    · intro γ hγ
      let β := if α₁ = α₂ then γ else if γ < max α₁ α₂ then γ else γ + 1
      refine ⟨β, ?_, ?_⟩
      · dsimp only [β]
        simp only [Nat.max_def] at hγ ⊢
        split_ifs at hγ ⊢ <;> omega
      · dsimp only [β]
        unfold mergeSurfIdx
        simp only [beq_iff_eq, Nat.min_def, Nat.max_def] at hγ ⊢
        split_ifs at hγ ⊢ <;> omega
    · intro β₁ hβ₁ β₂ hβ₂
      constructor
      · intro h
        unfold mergeSurfIdx at h
        simp only [beq_iff_eq, Nat.min_def, Nat.max_def] at h
        split_ifs at h <;> omega
      · rintro (rfl | ⟨rfl | rfl, rfl | rfl⟩)
        · rfl
        · rfl
        · exact hf_eq
        · exact hf_eq.symm
        · rfl

  have s2_merge : ∀ (k' q_m' : ℕ) (hk' : k' = 2 ∨ k' = 3)
      (inSurf' : Fin k' → ℕ) (h_le' : ∀ j : Fin k', inSurf' j ≤ q_m'),
      let step1' := fun β : ℕ =>
        if inSurf' ⟨0, by omega⟩ = inSurf' ⟨1 % k', Nat.mod_lt _ (by omega)⟩ then β
        else mergeSurfIdx (inSurf' ⟨0, by omega⟩) (inSurf' ⟨1 % k', Nat.mod_lt _ (by omega)⟩) β
      let q_mid' :=
        if inSurf' ⟨0, by omega⟩ = inSurf' ⟨1 % k', Nat.mod_lt _ (by omega)⟩ then q_m' else q_m' - 1
      let step2' := fun β : ℕ =>
        if k' = 2 then step1' β
        else
          let b0 := step1' (inSurf' ⟨0, by omega⟩)
          let b2 := step1' (inSurf' ⟨2 % k', Nat.mod_lt _ (by omega)⟩)
          if b0 = b2 then step1' β else mergeSurfIdx b0 b2 (step1' β)
      let q_end' :=
        if k' = 2 then q_mid'
        else
          let b0 := step1' (inSurf' ⟨0, by omega⟩)
          let b2 := step1' (inSurf' ⟨2 % k', Nat.mod_lt _ (by omega)⟩)
          if b0 = b2 then q_mid' else q_mid' - 1
      (∀ j : Fin k', step2' (inSurf' j) = step2' (inSurf' ⟨0, by omega⟩)) ∧
      step2' 0 = 0 ∧
      (∀ β ≤ q_m', step2' β ≤ q_end') ∧
      (∀ γ ≤ q_end', ∃ β ≤ q_m', step2' β = γ) ∧
      (∀ β₁ ≤ q_m', ∀ β₂ ≤ q_m',
        step2' β₁ = step2' β₂ ↔
          β₁ = β₂ ∨
            ((∃ j₁ : Fin k', β₁ = inSurf' j₁) ∧ (∃ j₂ : Fin k', β₂ = inSurf' j₂))) := by
    intro k' q_m' hk' inSurf' h_le'
    rcases hk' with rfl | rfl
    · dsimp only [↓reduceIte]
      let j₀ : Fin 2 := ⟨0, by omega⟩
      let j₁ : Fin 2 := ⟨1 % 2, Nat.mod_lt _ (by omega)⟩
      have hfin2 : ∀ j : Fin 2, j = j₀ ∨ j = j₁ := by
        rintro ⟨_ | _ | n, hj⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · omega
      have hex2 : ∀ x : ℕ, (∃ j : Fin 2, x = inSurf' j) ↔ (x = inSurf' j₀ ∨ x = inSurf' j₁) := by
        intro x
        constructor
        · rintro ⟨j, rfl⟩
          rcases hfin2 j with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (h | h)
          · exact ⟨j₀, h⟩
          · exact ⟨j₁, h⟩
      obtain ⟨h1_eq, h1_0, h1_le, h1_surj, h1_ker⟩ :=
        single_merge q_m' (inSurf' j₀) (inSurf' j₁) (h_le' j₀) (h_le' j₁)
      refine ⟨?_, h1_0, h1_le, h1_surj, ?_⟩
      · intro j
        rcases hfin2 j with rfl | rfl
        · rfl
        · exact h1_eq.symm
      · intro β₁ hβ₁ β₂ hβ₂
        rw [hex2 β₁, hex2 β₂]
        exact h1_ker β₁ hβ₁ β₂ hβ₂
    · have h3ne2 : (3 : ℕ) ≠ 2 := by decide
      let j₀ : Fin 3 := ⟨0, by omega⟩
      let j₁ : Fin 3 := ⟨1 % 3, Nat.mod_lt _ (by omega)⟩
      let j₂ : Fin 3 := ⟨2 % 3, Nat.mod_lt _ (by omega)⟩
      have hfin3 : ∀ j : Fin 3, j = j₀ ∨ j = j₁ ∨ j = j₂ := by
        rintro ⟨_ | _ | _ | n, hj⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · omega
      have hex3 : ∀ x : ℕ,
          (∃ j : Fin 3, x = inSurf' j) ↔
            (x = inSurf' j₀ ∨ x = inSurf' j₁ ∨ x = inSurf' j₂) := by
        intro x
        constructor
        · rintro ⟨j, rfl⟩
          rcases hfin3 j with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (h | h | h)
          · exact ⟨j₀, h⟩
          · exact ⟨j₁, h⟩
          · exact ⟨j₂, h⟩
      let step1' := fun β : ℕ =>
        if inSurf' j₀ = inSurf' j₁ then β
        else mergeSurfIdx (inSurf' j₀) (inSurf' j₁) β
      let q_mid' := if inSurf' j₀ = inSurf' j₁ then q_m' else q_m' - 1
      obtain ⟨h1_eq, h1_0, h1_le, h1_surj, h1_ker⟩ :=
        single_merge q_m' (inSurf' j₀) (inSurf' j₁) (h_le' j₀) (h_le' j₁)
      let b0 := step1' (inSurf' j₀)
      let b2 := step1' (inSurf' j₂)
      have hb0 : b0 ≤ q_mid' := h1_le (inSurf' j₀) (h_le' j₀)
      have hb2 : b2 ≤ q_mid' := h1_le (inSurf' j₂) (h_le' j₂)
      let g := fun δ : ℕ => if b0 = b2 then δ else mergeSurfIdx b0 b2 δ
      let q_end' := if b0 = b2 then q_mid' else q_mid' - 1
      obtain ⟨h2_eq, h2_0, h2_le, h2_surj, h2_ker⟩ := single_merge q_mid' b0 b2 hb0 hb2
      simp only [h3ne2, ↓reduceIte]
      change (∀ j : Fin 3, g (step1' (inSurf' j)) = g b0) ∧
        g (step1' 0) = 0 ∧
        (∀ β ≤ q_m', g (step1' β) ≤ q_end') ∧
        (∀ γ ≤ q_end', ∃ β ≤ q_m', g (step1' β) = γ) ∧
        (∀ β₁ ≤ q_m', ∀ β₂ ≤ q_m',
          g (step1' β₁) = g (step1' β₂) ↔
            β₁ = β₂ ∨ ((∃ j_a : Fin 3, β₁ = inSurf' j_a) ∧ (∃ j_b : Fin 3, β₂ = inSurf' j_b)))
      have h_mem_b : ∀ β ≤ q_m',
          (step1' β = b0 ∨ step1' β = b2) ↔
            (β = inSurf' j₀ ∨ β = inSurf' j₁ ∨ β = inSurf' j₂) := by
        intro β hβ
        have hk0 := h1_ker β hβ (inSurf' j₀) (h_le' j₀)
        have hk2 := h1_ker β hβ (inSurf' j₂) (h_le' j₂)
        change (step1' β = step1' (inSurf' j₀) ∨ step1' β = step1' (inSurf' j₂)) ↔ _
        rw [hk0, hk2]
        tauto
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j
        rcases hfin3 j with rfl | rfl | rfl
        · rfl
        · exact congrArg g h1_eq.symm
        · exact h2_eq.symm
      · exact (congrArg g h1_0).trans h2_0
      · intro β hβ
        exact h2_le (step1' β) (h1_le β hβ)
      · intro γ hγ
        obtain ⟨δ, hδ_le, hδ_eq⟩ := h2_surj γ hγ
        obtain ⟨β, hβ_le, hβ_eq⟩ := h1_surj δ hδ_le
        exact ⟨β, hβ_le, (congrArg g hβ_eq).trans hδ_eq⟩
      · intro β₁ hβ₁ β₂ hβ₂
        rw [hex3 β₁, hex3 β₂,
            h2_ker (step1' β₁) (h1_le β₁ hβ₁) (step1' β₂) (h1_le β₂ hβ₂),
            h1_ker β₁ hβ₁ β₂ hβ₂,
            h_mem_b β₁ hβ₁, h_mem_b β₂ hβ₂]
        tauto

  
  
  
  let V_int := hexPolarNumIntVerts R
  let V := hexPolarNumVerts R
  let w_lo : Fin k → ℕ := fun j => (lowRuns j).getD 0 0
  let E_m := Relation.ReflTransGen (SublevelStep R X t₀_m)
  let E_p := Relation.ReflTransGen (SublevelStep R X t₀_p)

  have hv₀_V : v₀ < V := by
    have hmul : 3 * R * (R - 1) ≤ 3 * R * (R + 1) :=
      Nat.mul_le_mul_left (3 * R) (by omega)
    dsimp only [V, hexPolarNumVerts]
    dsimp only [hexPolarNumIntVerts] at hv₀
    omega

  have mem_low_iff : ∀ (t : ℝ) (z : ℕ),
      z ∈ sublevelLowVerts R X t ↔ z < V ∧ (X z).2 < t := by
    intro t z
    simp only [sublevelLowVerts, V, List.mem_filter, List.mem_range,
      @decide_eq_true_eq _ (Classical.propDecidable _)]

  have hv₀_low_p : v₀ ∈ sublevelLowVerts R X t₀_p :=
    (mem_low_iff t₀_p v₀).mpr ⟨hv₀_V, ht_ord.2.2⟩

  have hw_lo_m : ∀ j : Fin k, w_lo j ∈ sublevelLowVerts R X t₀_m ∧ w_lo j ≠ v₀ := by
    intro j
    have hlen : 0 < (lowRuns j).length := by have := (hLowProps j).1; omega
    have hw_mem : w_lo j ∈ lowRuns j := by
      dsimp only [w_lo]
      rw [List.getD_eq_getElem (lowRuns j) 0 hlen]
      exact List.getElem_mem hlen
    rcases (hLowProps j).2.1 (w_lo j) hw_mem with ⟨hwV, hw_ne, hwt⟩
    exact ⟨(mem_low_iff t₀_m (w_lo j)).mpr ⟨hwV, hwt⟩, hw_ne⟩

  have hlow_m_sub : ∀ u ∈ sublevelLowVerts R X t₀_m,
      u ∈ sublevelLowVerts R X t₀_p ∧ u ≠ v₀ := by
    intro u hu
    rcases (mem_low_iff t₀_m u).mp hu with ⟨huV, hut⟩
    refine ⟨(mem_low_iff t₀_p u).mpr ⟨huV, by linarith [ht_ord.2.1, ht_ord.2.2]⟩, ?_⟩
    intro heq
    subst heq
    linarith [ht_ord.2.1]

  have hlow_p_iff : ∀ z : ℕ,
      z ∈ sublevelLowVerts R X t₀_p ↔ z = v₀ ∨ z ∈ sublevelLowVerts R X t₀_m := by
    intro z
    constructor
    · intro hz
      rcases (mem_low_iff t₀_p z).mp hz with ⟨hzV, hzt⟩
      by_cases hzv : z = v₀
      · exact Or.inl hzv
      · exact Or.inr ((mem_low_iff t₀_m z).mpr ⟨hzV, hU_sep z hzV hzv hzt⟩)
    · rintro (rfl | hzm)
      · exact hv₀_low_p
      · exact (hlow_m_sub z hzm).1

  have hEm_symm : ∀ {a b : ℕ}, E_m a b → E_m b a :=
    fun h => ((s1_spec t₀_m).2.2.1 _ _ h).1
  have hEp_symm : ∀ {a b : ℕ}, E_p a b → E_p b a :=
    fun h => ((s1_spec t₀_p).2.2.1 _ _ h).1

  have hEm_to_Ep : ∀ {a b : ℕ}, E_m a b → E_p a b := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih =>
        rcases hxy with ⟨hxV, hyV, hxt, hyt, T, hT, hmx, hmy⟩
        exact ih.tail ⟨hxV, hyV, by linarith [ht_ord.2.1, ht_ord.2.2],
          by linarith [ht_ord.2.1, ht_ord.2.2], T, hT, hmx, hmy⟩

  have hv₀_w_Ep : ∀ j : Fin k, E_p v₀ (w_lo j) := by
    intro j
    rcases (hLowProps j).2.2.1 with ⟨w_hi, hTri⟩
    rcases (mem_low_iff t₀_p (w_lo j)).mp (hlow_m_sub (w_lo j) (hw_lo_m j).1).1 with ⟨hwV, hwt_p⟩
    apply Relation.ReflTransGen.single
    refine ⟨hv₀_V, hwV, ht_ord.2.2, hwt_p, ?_⟩
    rcases hTri with h1 | h2 | h3
    · exact ⟨(v₀, w_hi, w_lo j), h1, Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨(w_hi, w_lo j, v₀), h2, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
    · exact ⟨(w_lo j, v₀, w_hi), h3, Or.inr (Or.inl rfl), Or.inl rfl⟩

  have h_run_conn : ∀ j : Fin k, ∀ u ∈ lowRuns j, E_m u (w_lo j) := by
    intro j
    have h_idx : ∀ r : ℕ, r < (lowRuns j).length → E_m ((lowRuns j).getD r 0) (w_lo j) := by
      intro r
      induction r with
      | zero =>
          intro _
          exact Relation.ReflTransGen.refl
      | succ r ih =>
          intro hr1
          have hr : r < (lowRuns j).length := by omega
          have mem_r : (lowRuns j).getD r 0 ∈ lowRuns j := by
            rw [List.getD_eq_getElem (lowRuns j) 0 hr]
            exact List.getElem_mem hr
          have mem_r1 : (lowRuns j).getD (r + 1) 0 ∈ lowRuns j := by
            rw [List.getD_eq_getElem (lowRuns j) 0 hr1]
            exact List.getElem_mem hr1
          rcases (hLowProps j).2.1 _ mem_r with ⟨hVr, _, htr⟩
          rcases (hLowProps j).2.1 _ mem_r1 with ⟨hVr1, _, htr1⟩
          have hstep : SublevelStep R X t₀_m ((lowRuns j).getD (r + 1) 0) ((lowRuns j).getD r 0) := by
            refine ⟨hVr1, hVr, htr1, htr, ?_⟩
            rcases (hLowProps j).2.2.2 r hr1 with h1 | h2 | h3
            · exact ⟨_, h1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
            · exact ⟨_, h2, Or.inr (Or.inl rfl), Or.inl rfl⟩
            · exact ⟨_, h3, Or.inl rfl, Or.inr (Or.inr rfl)⟩
          exact Relation.ReflTransGen.head hstep (ih hr)
    intro u hu
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hu
    rw [← List.getD_eq_getElem (lowRuns j) 0 hr]
    exact h_idx r hr

  let inA : ℕ → Prop := fun z => ∃ j : Fin k, E_m z (w_lo j)
  have h_inA_left : ∀ {x y : ℕ}, E_m x y → inA y → inA x := by
    rintro x y hxy ⟨j, hj⟩
    exact ⟨j, hxy.trans hj⟩
  have h_inA_right : ∀ {x y : ℕ}, E_m x y → inA x → inA y := by
    rintro x y hxy ⟨j, hj⟩
    exact ⟨j, (hEm_symm hxy).trans hj⟩

  let Rel : ℕ → ℕ → Prop := fun z₁ z₂ =>
    if z₁ = v₀ then (if z₂ = v₀ then True else inA z₂)
    else (if z₂ = v₀ then inA z₁ else E_m z₁ z₂ ∨ (inA z₁ ∧ inA z₂))

  have hRel_refl : ∀ z : ℕ, Rel z z := by
    intro z
    dsimp only [Rel]
    by_cases hz : z = v₀
    · rw [if_pos hz, if_pos hz]
      trivial
    · rw [if_neg hz, if_neg hz]
      exact Or.inl Relation.ReflTransGen.refl

  have hRel_trans : ∀ {a b c : ℕ}, Rel a b → Rel b c → Rel a c := by
    intro a b c hab hbc
    dsimp only [Rel] at hab hbc ⊢
    by_cases ha : a = v₀
    · rw [if_pos ha] at hab ⊢
      by_cases hc : c = v₀
      · rw [if_pos hc]
        trivial
      · rw [if_neg hc]
        by_cases hb : b = v₀
        · rw [if_pos hb, if_neg hc] at hbc
          exact hbc
        · rw [if_neg hb] at hab
          rw [if_neg hb, if_neg hc] at hbc
          rcases hbc with hEm | ⟨_, hcA⟩
          · exact h_inA_right hEm hab
          · exact hcA
    · rw [if_neg ha] at hab ⊢
      by_cases hc : c = v₀
      · rw [if_pos hc]
        by_cases hb : b = v₀
        · rw [if_pos hb] at hab
          exact hab
        · rw [if_neg hb] at hab
          rw [if_neg hb, if_pos hc] at hbc
          rcases hab with hEm | ⟨haA, _⟩
          · exact h_inA_left hEm hbc
          · exact haA
      · rw [if_neg hc]
        by_cases hb : b = v₀
        · rw [if_pos hb] at hab
          rw [if_pos hb, if_neg hc] at hbc
          exact Or.inr ⟨hab, hbc⟩
        · rw [if_neg hb] at hab
          rw [if_neg hb, if_neg hc] at hbc
          rcases hab with h1 | ⟨haA, hbA⟩ <;> rcases hbc with h2 | ⟨hbA', hcA⟩
          · exact Or.inl (h1.trans h2)
          · exact Or.inr ⟨h_inA_left h1 hbA', hcA⟩
          · exact Or.inr ⟨haA, h_inA_right h2 hbA⟩
          · exact Or.inr ⟨haA, hcA⟩

  have hSp_to_Rel : ∀ {a b : ℕ}, SublevelStep R X t₀_p a b → Rel a b := by
    rintro a b ⟨haV, hbV, hat, hbt, T, hT, hma, hmb⟩
    have haT : a ∈ [T.1, T.2.1, T.2.2] := by simp only [List.mem_cons]; tauto
    have hbT : b ∈ [T.1, T.2.1, T.2.2] := by simp only [List.mem_cons]; tauto
    dsimp only [Rel]
    by_cases ha : a = v₀
    · rw [if_pos ha]
      by_cases hb : b = v₀
      · rw [if_pos hb]
        trivial
      · rw [if_neg hb]
        have hvT : v₀ ∈ [T.1, T.2.1, T.2.2] := ha ▸ haT
        obtain ⟨j, hbj⟩ := hStarNbrs T hT hvT b hbT hb hbt
        exact ⟨j, h_run_conn j b hbj⟩
    · rw [if_neg ha]
      by_cases hb : b = v₀
      · rw [if_pos hb]
        have hvT : v₀ ∈ [T.1, T.2.1, T.2.2] := hb ▸ hbT
        obtain ⟨j, haj⟩ := hStarNbrs T hT hvT a haT ha hat
        exact ⟨j, h_run_conn j a haj⟩
      · rw [if_neg hb]
        exact Or.inl (Relation.ReflTransGen.single
          ⟨haV, hbV, hU_sep a haV ha hat, hU_sep b hbV hb hbt, T, hT, hma, hmb⟩)

  have hEp_to_Rel : ∀ {z₁ z₂ : ℕ}, E_p z₁ z₂ → Rel z₁ z₂ := by
    intro z₁ z₂ h
    induction h with
    | refl => exact hRel_refl _
    | tail _ hbc ih => exact hRel_trans ih (hSp_to_Rel hbc)

  have h_inA_Ep : ∀ {z : ℕ}, inA z → E_p z v₀ ∧ E_p v₀ z := by
    rintro z ⟨j, hj⟩
    have hzw : E_p z (w_lo j) := hEm_to_Ep hj
    have hv₀w : E_p v₀ (w_lo j) := hv₀_w_Ep j
    exact ⟨hzw.trans (hEp_symm hv₀w), hv₀w.trans (hEp_symm hzw)⟩

  have hRel_to_Ep : ∀ {z₁ z₂ : ℕ}, Rel z₁ z₂ → E_p z₁ z₂ := by
    intro z₁ z₂ h
    dsimp only [Rel] at h
    by_cases h1 : z₁ = v₀
    · rw [if_pos h1] at h
      by_cases h2 : z₂ = v₀
      · rw [h1, h2]
      · rw [if_neg h2] at h
        rw [h1]
        exact (h_inA_Ep h).2
    · rw [if_neg h1] at h
      by_cases h2 : z₂ = v₀
      · rw [if_pos h2] at h
        rw [h2]
        exact (h_inA_Ep h).1
      · rw [if_neg h2] at h
        rcases h with hEm | ⟨hA1, hA2⟩
        · exact hEm_to_Ep hEm
        · exact (h_inA_Ep hA1).1.trans (h_inA_Ep hA2).2

  have hEp_v₀ : ∀ z : ℕ, z ≠ v₀ → (E_p v₀ z ↔ inA z) := by
    intro z hne
    constructor
    · intro h
      have hr := hEp_to_Rel h
      simpa only [Rel, ↓reduceIte, hne] using hr
    · intro h
      apply hRel_to_Ep
      simpa only [Rel, ↓reduceIte, hne] using h

  have hEp_non_v₀ : ∀ u₁ u₂ : ℕ, u₁ ≠ v₀ → u₂ ≠ v₀ →
      (E_p u₁ u₂ ↔ E_m u₁ u₂ ∨ (inA u₁ ∧ inA u₂)) := by
    intro u₁ u₂ h1 h2
    constructor
    · intro h
      have hr := hEp_to_Rel h
      simpa only [Rel, h1, h2, ↓reduceIte] using hr
    · intro h
      apply hRel_to_Ep
      simpa only [Rel, h1, h2, ↓reduceIte] using h

  
  
  
  intro q_m inSurf_m step1 q_mid step2 q_end
  let low_m := sublevelLowVerts R X t₀_m
  let low_p := sublevelLowVerts R X t₀_p
  let reps_m := sublevelNonRootReps R X t₀_m
  let reps_p := sublevelNonRootReps R X t₀_p
  let q_p := rawSliceNumSecond R X t₀_p
  let c_m := sublevelCompIdx R X t₀_m
  let c_p := sublevelCompIdx R X t₀_p
  let j₀ : Fin k := ⟨0, by omega⟩

  obtain ⟨hc_m_le, hc_m_root, hEm_inv, hc_m_zero, hc_m_iff, hreps_m, _hlookup_m⟩ := s1_spec t₀_m
  obtain ⟨hc_p_le, _hc_p_root, hEp_inv, hc_p_zero, _hc_p_iff, hreps_p, hlookup_p⟩ := s1_spec t₀_p

  obtain ⟨hStep2Const, hStep2_0, hStep2_le, hStep2_surj, hStep2_ker⟩ :=
    s2_merge k q_m hk inSurf_m (fun j => hc_m_le _)

  have hV_int_lt : V_int < V := by
    have hmul : 3 * R * (R - 1) < 3 * R * (R + 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega : R - 1 < R + 1) (by omega : 0 < 3 * R)
    dsimp only [V_int, V, hexPolarNumIntVerts, hexPolarNumVerts]
    omega

  have hV_int_low_p : V_int ∈ low_p := by
    have h0 := hBdy V_int le_rfl hV_int_lt
    exact (mem_low_iff t₀_p V_int).mpr ⟨hV_int_lt, by linarith [ht_ord.1, ht_ord.2.1, ht_ord.2.2]⟩

  have hV_int_ne : V_int ≠ v₀ := by
    dsimp only [V_int]
    omega

  let Ψ : ℕ → ℕ := fun z => if z = v₀ then step2 (inSurf_m j₀) else step2 (c_m z)

  have hΨ_le : ∀ z : ℕ, Ψ z ≤ q_end := by
    intro z
    dsimp only [Ψ]
    split_ifs
    · exact hStep2_le (inSurf_m j₀) (hc_m_le _)
    · exact hStep2_le (c_m z) (hc_m_le z)

  have hΨ_root : Ψ V_int = 0 := by
    dsimp only [Ψ]
    rw [if_neg hV_int_ne]
    change step2 (sublevelCompIdx R X t₀_m (hexPolarNumIntVerts R)) = 0
    rw [hc_m_root]
    exact hStep2_0

  have hΨ_surj : ∀ γ ∈ Set.Icc 1 q_end, ∃ z ∈ low_p, Ψ z = γ := by
    rintro γ ⟨hγ1, hγ2⟩
    obtain ⟨β, hβ_le, hβ_eq⟩ := hStep2_surj γ hγ2
    have hβ_ne0 : β ≠ 0 := by
      intro h0
      subst h0
      have h0_eq : step2 0 = 0 := hStep2_0
      have hstep0 : step2 0 = γ := hβ_eq
      omega
    have hβ_idx : β - 1 < reps_m.length := by
      have hβ_qm : β ≤ reps_m.length := hβ_le
      omega
    let z := reps_m[β - 1]'hβ_idx
    obtain ⟨hz_m, _, hc_z⟩ := hreps_m (β - 1) hβ_idx
    obtain ⟨hz_p, hz_ne⟩ := hlow_m_sub z hz_m
    refine ⟨z, hz_p, ?_⟩
    dsimp only [Ψ]
    rw [if_neg hz_ne]
    have hc_z' : c_m z = β := by
      dsimp only [c_m]
      rw [hc_z]
      omega
    rw [hc_z']
    exact hβ_eq

  have h_inA_m : ∀ u ∈ low_m, (∃ j : Fin k, c_m u = inSurf_m j) ↔ inA u := by
    intro u hu
    dsimp only [inA]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, (hc_m_iff u hu (w_lo j) (hw_lo_m j).1).mp hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, (hc_m_iff u hu (w_lo j) (hw_lo_m j).1).mpr hj⟩

  have hΨ_ker : ∀ z₁ ∈ low_p, ∀ z₂ ∈ low_p, Ψ z₁ = Ψ z₂ ↔ E_p z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂
    by_cases h1 : z₁ = v₀ <;> by_cases h2 : z₂ = v₀
    · rw [h1, h2]
      exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩
    · have hz₂_m : z₂ ∈ low_m := ((hlow_p_iff z₂).mp hz₂).resolve_left h2
      dsimp only [Ψ]
      rw [if_pos h1, if_neg h2, h1,
          hStep2_ker (inSurf_m j₀) (hc_m_le _) (c_m z₂) (hc_m_le _),
          hEp_v₀ z₂ h2, ← h_inA_m z₂ hz₂_m]
      constructor
      · rintro (heq | ⟨_, j₂, hj₂⟩)
        · exact ⟨j₀, heq.symm⟩
        · exact ⟨j₂, hj₂⟩
      · rintro ⟨j, hj⟩
        exact Or.inr ⟨⟨j₀, rfl⟩, ⟨j, hj⟩⟩
    · have hz₁_m : z₁ ∈ low_m := ((hlow_p_iff z₁).mp hz₁).resolve_left h1
      dsimp only [Ψ]
      rw [if_neg h1, if_pos h2, h2,
          hStep2_ker (c_m z₁) (hc_m_le _) (inSurf_m j₀) (hc_m_le _)]
      have hEp_symm_iff : E_p z₁ v₀ ↔ E_p v₀ z₁ := ⟨hEp_symm, hEp_symm⟩
      rw [hEp_symm_iff, hEp_v₀ z₁ h1, ← h_inA_m z₁ hz₁_m]
      constructor
      · rintro (heq | ⟨⟨j₁, hj₁⟩, _⟩)
        · exact ⟨j₀, heq⟩
        · exact ⟨j₁, hj₁⟩
      · rintro ⟨j, hj⟩
        exact Or.inr ⟨⟨j, hj⟩, ⟨j₀, rfl⟩⟩
    · have hz₁_m : z₁ ∈ low_m := ((hlow_p_iff z₁).mp hz₁).resolve_left h1
      have hz₂_m : z₂ ∈ low_m := ((hlow_p_iff z₂).mp hz₂).resolve_left h2
      dsimp only [Ψ]
      rw [if_neg h1, if_neg h2,
          hStep2_ker (c_m z₁) (hc_m_le _) (c_m z₂) (hc_m_le _),
          hc_m_iff z₁ hz₁_m z₂ hz₂_m,
          h_inA_m z₁ hz₁_m, h_inA_m z₂ hz₂_m,
          hEp_non_v₀ z₁ z₂ h1 h2]

  have hΨ_zero : ∀ z ∈ low_p, Ψ z = 0 ↔ E_p z V_int := by
    intro z hz
    rw [← hΨ_root]
    exact hΨ_ker z hz V_int hV_int_low_p

  have h_idx_sub : ∀ {α : ℕ}, 1 ≤ α ∧ α ≤ q_p → α - 1 < reps_p.length := by
    rintro α ⟨h1, h2⟩
    have h2' : α ≤ reps_p.length := h2
    omega

  let τ_p : ℕ → ℕ := fun α =>
    if h : 1 ≤ α ∧ α ≤ q_p then
      Ψ (reps_p[α - 1]'(h_idx_sub h))
    else 0

  have hτ0 : τ_p 0 = 0 := by
    dsimp only [τ_p]
    rw [dif_neg (by omega)]

  have hMaster : ∀ z ∈ low_p, τ_p (c_p z) = Ψ z := by
    intro z hz
    by_cases hEz : E_p z V_int
    · have hc0 : c_p z = 0 := (hc_p_zero z hz).mpr hEz
      have hΨ0 : Ψ z = 0 := (hΨ_zero z hz).mpr hEz
      rw [hc0, hτ0, hΨ0]
    · obtain ⟨idx, hidx, hc_eq, hE_zr⟩ := hlookup_p z hz hEz
      have hidx_qp : idx < q_p := hidx
      have h_cond : 1 ≤ idx + 1 ∧ idx + 1 ≤ q_p := ⟨by omega, by omega⟩
      change τ_p (sublevelCompIdx R X t₀_p z) = Ψ z
      rw [hc_eq]
      dsimp only [τ_p]
      rw [dif_pos h_cond]
      have helem : reps_p[(idx + 1) - 1]'(h_idx_sub h_cond) = reps_p[idx]'hidx := by
        simp only [Nat.add_sub_cancel]
      rw [helem]
      exact (hΨ_ker (reps_p[idx]'hidx) (hreps_p idx hidx).1 z hz).mpr (hEp_symm hE_zr)

  have hMaps : Set.MapsTo τ_p (Set.Icc 1 q_p) (Set.Icc 1 q_end) := by
    intro α hα
    have hα_and : 1 ≤ α ∧ α ≤ q_p := hα
    have hlt : α - 1 < reps_p.length := h_idx_sub hα_and
    dsimp only [τ_p]
    rw [dif_pos hα_and]
    obtain ⟨hr_low, hr_nr, _⟩ := hreps_p (α - 1) hlt
    have hne0 : Ψ (reps_p[α - 1]'hlt) ≠ 0 :=
      fun h0 => hr_nr ((hΨ_zero _ hr_low).mp h0)
    have hle := hΨ_le (reps_p[α - 1]'hlt)
    exact ⟨by omega, hle⟩

  have hInj : Set.InjOn τ_p (Set.Icc 1 q_p) := by
    intro α₁ hα₁ α₂ hα₂ heq
    have hα₁_and : 1 ≤ α₁ ∧ α₁ ≤ q_p := hα₁
    have hα₂_and : 1 ≤ α₂ ∧ α₂ ≤ q_p := hα₂
    have hlt₁ : α₁ - 1 < reps_p.length := h_idx_sub hα₁_and
    have hlt₂ : α₂ - 1 < reps_p.length := h_idx_sub hα₂_and
    dsimp only [τ_p] at heq
    rw [dif_pos hα₁_and, dif_pos hα₂_and] at heq
    obtain ⟨hr₁_low, _, hr₁_c⟩ := hreps_p (α₁ - 1) hlt₁
    obtain ⟨hr₂_low, _, hr₂_c⟩ := hreps_p (α₂ - 1) hlt₂
    have hE12 : E_p (reps_p[α₁ - 1]'hlt₁) (reps_p[α₂ - 1]'hlt₂) :=
      (hΨ_ker _ hr₁_low _ hr₂_low).mp heq
    have hc12 : sublevelCompIdx R X t₀_p (reps_p[α₁ - 1]'hlt₁) =
        sublevelCompIdx R X t₀_p (reps_p[α₂ - 1]'hlt₂) := (hEp_inv _ _ hE12).2
    rw [hr₁_c, hr₂_c] at hc12
    rcases hα₁_and with ⟨h1_lo, _⟩
    rcases hα₂_and with ⟨h2_lo, _⟩
    omega

  have hSurj : Set.SurjOn τ_p (Set.Icc 1 q_p) (Set.Icc 1 q_end) := by
    intro γ hγ
    obtain ⟨z, hz_low, hΨz⟩ := hΨ_surj γ hγ
    have hcz_ne0 : c_p z ≠ 0 := by
      intro hc0
      have hEz : E_p z V_int := (hc_p_zero z hz_low).mp hc0
      have hΨ0 : Ψ z = 0 := (hΨ_zero z hz_low).mpr hEz
      rcases hγ with ⟨hγ1, _⟩
      omega
    have hcz_le : c_p z ≤ q_p := hc_p_le z
    refine ⟨c_p z, ⟨by omega, hcz_le⟩, ?_⟩
    rw [hMaster z hz_low, hΨz]

  have hq_eq : q_p = q_end := by
    have hMapsF : Set.MapsTo τ_p ↑(Finset.Icc 1 q_p) ↑(Finset.Icc 1 q_end) := by
      simpa only [Finset.coe_Icc] using hMaps
    have hInjF : Set.InjOn τ_p ↑(Finset.Icc 1 q_p) := by
      simpa only [Finset.coe_Icc] using hInj
    have hSurjF : Set.SurjOn τ_p ↑(Finset.Icc 1 q_p) ↑(Finset.Icc 1 q_end) := by
      simpa only [Finset.coe_Icc] using hSurj
    have hle1 : (Finset.Icc 1 q_p).card ≤ (Finset.Icc 1 q_end).card :=
      Finset.card_le_card_of_injOn τ_p hMapsF hInjF
    have hle2 : (Finset.Icc 1 q_end).card ≤ (Finset.Icc 1 q_p).card :=
      Finset.card_le_card_of_surjOn τ_p hSurjF
    rw [Nat.card_Icc, Nat.card_Icc] at hle1 hle2
    omega

  refine ⟨hStep2Const, hq_eq, τ_p, hτ0, ?_, ?_, ?_⟩
  · have hBij0 : Set.BijOn τ_p (Set.Icc 1 q_p) (Set.Icc 1 q_end) :=
      ⟨hMaps, hInj, hSurj⟩
    rwa [hq_eq] at hBij0
  · intro u huV hu_ne hut_m
    have hu_m : u ∈ low_m := (mem_low_iff t₀_m u).mpr ⟨huV, hut_m⟩
    have hu_p : u ∈ low_p := (hlow_m_sub u hu_m).1
    have hm := hMaster u hu_p
    dsimp only [Ψ] at hm
    rwa [if_neg hu_ne] at hm
  · have hm := hMaster v₀ hv₀_low_p
    dsimp only [Ψ] at hm
    rwa [if_pos rfl] at hm


theorem saddle_star_cycles_and_sublevel_merge (D : PlanarDiagram) (R : ℕ) (X : ℕ → R3 × ℝ)
    (hValid : IsValidPLSliceDisk D R X)
    (hDirNd : (hexPolarDirEdges R).Nodup)
    (hDirRev : ∀ e ∈ hexPolarDirEdges R,
      (hexPolarNumIntVerts R ≤ e.1 ∧ hexPolarNumIntVerts R ≤ e.2) ∨
      (e.2, e.1) ∈ hexPolarDirEdges R)
    (hDesc : ∀ u : ℕ, 0 < u → u < hexPolarNumVerts R →
      ∃ u' < u, ∃ T ∈ hexPolarTriangles R,
        u ∈ [T.1, T.2.1, T.2.2] ∧ u' ∈ [T.1, T.2.1, T.2.2])
    (hLink : ∀ v < hexPolarNumIntVerts R,
      (hexPolarLink R v).length = 6 ∧ (hexPolarLink R v).Nodup)
    (hRegSlice : ∀ t : ℝ, 0 < t →
      (∀ v < hexPolarNumIntVerts R, t ≠ (X v).2) →
      (∃ v < hexPolarNumIntVerts R, t < (X v).2) →
      IsEmbeddedPolygonalLink (rawSlicePolys R X t) ∧
        IsValidSurfLabeling
          (rawSlicePolys R X t) (rawSliceSurfComps R X t) (rawSliceNumSecond R X t))
    (v₀ : ℕ) (hv₀ : v₀ < hexPolarNumIntVerts R)
    (hc : plSignChanges R X v₀ = 4 ∨ plSignChanges R X v₀ = 6)
    (h_hi : ∃ v_hi < hexPolarNumIntVerts R, (X v₀).2 < (X v_hi).2)
    (δ_win : ℝ) (hδ_pos : 0 < δ_win) (hδ_lt : δ_win < (X v₀).2)
    (h_sep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|) :
    SaddleVertexSliceSpec R X v₀ (plSignChanges R X v₀ / 2) δ_win :=
by
  rcases hValid with ⟨hR, _hSingle, hBdy, _hIntPos, _hIntDist, hInj4, _hStarCrit, _hCollar⟩
  have hTriBounds := (hex_polar_ring_and_triangle_bounds R hR).2.2.2
  have hTriV : ∀ T ∈ hexPolarTriangles R,
      T.1 < hexPolarNumVerts R ∧ T.2.1 < hexPolarNumVerts R ∧
      T.2.2 < hexPolarNumVerts R ∧ List.Nodup [T.1, T.2.1, T.2.2] := by
    intro T hT
    rcases hTriBounds T hT with ⟨h1, h2, h3, h4, _⟩
    exact ⟨h1, h2, h3, h4⟩
  have hLinkRaw := (hex_polar_link_six_cycle R hR v₀ hv₀).2
  have hLinkTri : ∀ m < 6,
      triMemStar R v₀ ((hexPolarLink R v₀).getD m 0) ((hexPolarLink R v₀).getD ((m + 1) % 6) 0) := by
    intro m hm
    rcases hLinkRaw m hm with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)
  have hSlab := (raw_slice_embedded_and_slab_cycles R X hR hBdy hInj4 hDirNd hDirRev hDesc).2

  set k : ℕ := plSignChanges R X v₀ / 2 with hk_def
  set tStar : ℝ := (X v₀).2 with htStar_def
  let t₀_m : ℝ := tStar - δ_win / 2
  let t₀_p : ℝ := tStar + δ_win / 2

  have hIntSep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ →
      (X u).2 < tStar - δ_win ∨ tStar + δ_win < (X u).2 := by
    intro u hu hne
    have h := h_sep u hu hne
    by_contra hcontr
    push_neg at hcontr
    have hlt_self : |(X u).2 - tStar| < |(X u).2 - tStar| :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    exact lt_irrefl _ hlt_self

  have hGap : ∀ u < hexPolarNumVerts R, u ≠ v₀ →
      (X u).2 < tStar - δ_win ∨ tStar + δ_win < (X u).2 := by
    intro u hu hne
    by_cases hu_int : u < hexPolarNumIntVerts R
    · exact hIntSep u hu_int hne
    · left
      have h0 := hBdy u (by omega) hu
      linarith

  rcases h_hi with ⟨v_hi, hv_hi, hlt_hi⟩
  have hv_hi_ne : v_hi ≠ v₀ := by
    intro heq
    subst heq
    exact lt_irrefl _ hlt_hi
  have hv_hi_sep : tStar + δ_win < (X v_hi).2 := by
    rcases hIntSep v_hi hv_hi hv_hi_ne with hlo | hhi
    · linarith
    · exact hhi

  have ht₀_m_pos : 0 < t₀_m := by dsimp [t₀_m]; linarith
  have ht₀_p_pos : 0 < t₀_p := by dsimp [t₀_p]; linarith
  have ht₀_m_reg : ∀ v < hexPolarNumIntVerts R, t₀_m ≠ (X v).2 := by
    intro v hv
    by_cases heq : v = v₀
    · subst heq; dsimp [t₀_m, tStar]; linarith
    · rcases hIntSep v hv heq with hlo | hhi <;> dsimp [t₀_m] <;> linarith
  have ht₀_p_reg : ∀ v < hexPolarNumIntVerts R, t₀_p ≠ (X v).2 := by
    intro v hv
    by_cases heq : v = v₀
    · subst heq; dsimp [t₀_p, tStar]; linarith
    · rcases hIntSep v hv heq with hlo | hhi <;> dsimp [t₀_p] <;> linarith
  have ht₀_m_hi : ∃ v < hexPolarNumIntVerts R, t₀_m < (X v).2 :=
    ⟨v_hi, hv_hi, by dsimp [t₀_m]; linarith⟩
  have hEmb_m : IsEmbeddedPolygonalLink (rawSlicePolys R X t₀_m) :=
    (hRegSlice t₀_m ht₀_m_pos ht₀_m_reg ht₀_m_hi).1

  obtain ⟨hk, bdyEdges, lowRuns, highRuns, h2k, hBdyInj, hBdyProps, hRunsBounds,
    hRunsDisj, hRunsStar, hStarInLk, hLkInRuns, hBdyStarIn, hBdyStarOut,
    hStarAct_m, hStarMem_m, hStarNxt_m, hStarAct_p, hStarMem_p, hStarNxt_p⟩ :=
    saddle_link_runs_and_star_transitions R X v₀ δ_win
      hBdy hTriV hDirNd hv₀ (hLink v₀ hv₀) hLinkTri hc hδ_pos hδ_lt h_sep

  obtain ⟨hSlice_m, hAlign_m⟩ :=
    regular_slice_bijection_and_orbit_alignment R X t₀_m
      ht₀_m_pos hBdy hTriV hDirNd hDirRev ht₀_m_reg
  obtain ⟨hSlice_p, hAlign_p⟩ :=
    regular_slice_bijection_and_orbit_alignment R X t₀_p
      ht₀_p_pos hBdy hTriV hDirNd hDirRev ht₀_p_reg

  have hRunsProps : ∀ j : Fin k,
      1 ≤ (lowRuns j).length ∧ 1 ≤ (highRuns j).length ∧
      (lowRuns j).Nodup ∧ (highRuns j).Nodup ∧
      (lowRuns j).getD 0 0 = (bdyEdges ⟨2 * j.val, by omega⟩).2 := by
    intro j
    rcases hRunsBounds j with ⟨hLoLen, hHiLen, _⟩
    rcases hRunsStar j with ⟨hLoNd, hHiNd, hLo0, _⟩
    exact ⟨hLoLen, hHiLen, hLoNd, hHiNd, hLo0⟩

  obtain ⟨nextIn, extChains, bgCycles, hExtProps, hBgScsLen, hBgProps,
    hExtInj, hExtBgDisj, hBgDisj, hInSurfNext, hMod_m, hMod_p⟩ :=
    saddle_exterior_chains_and_model_cycles R X v₀ k δ_win hk bdyEdges lowRuns highRuns
      hBdy hTriV hDirNd hv₀ hδ_pos hδ_lt h_sep hBdyInj hBdyProps hRunsProps hRunsDisj
      hBdyStarIn hBdyStarOut
      ⟨hStarAct_m, hStarMem_m, hStarNxt_m⟩
      ⟨hStarAct_p, hStarMem_p, hStarNxt_p⟩
      hEmb_m hSlice_m hSlice_p

  obtain ⟨hStep2Const, hq_p0, τ_p, hτ0, hτBij, hτ_u, hτ_v₀⟩ :=
    saddle_sublevel_merge_bijection R X v₀ k hk lowRuns t₀_m t₀_p hR hBdy hv₀
      ⟨ht₀_m_pos, by dsimp [t₀_m, tStar]; linarith, by dsimp [t₀_p, tStar]; linarith⟩
      (by
        intro u hu hne hlt_p
        rcases hGap u hu hne with hlo | hhi <;> dsimp [t₀_m, t₀_p] at hlt_p ⊢ <;> linarith)
      (by
        intro T hT hvT u huT hne hlt_p
        have hu_lt : u < hexPolarNumVerts R := by
          rcases hTriV T hT with ⟨h1, h2, h3, _⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at huT
          rcases huT with rfl | rfl | rfl <;> assumption
        have hu_lk : u ∈ hexPolarLink R v₀ := hStarInLk T hT hvT u huT hne
        have hu_lo : (X u).2 < tStar := by
          rcases hGap u hu_lt hne with hlo | hhi <;> dsimp [t₀_p] at hlt_p <;> linarith
        exact (hLkInRuns u hu_lk).1 hu_lo)
      (by
        intro j
        rcases hRunsBounds j with ⟨hLoLen, _, _, hLoMem, _⟩
        rcases hRunsStar j with ⟨_, _, _, _, _, _, hTriIn, _, _, hTriLow, _⟩
        refine ⟨hLoLen, ?_, ⟨(bdyEdges ⟨2 * j.val, by omega⟩).1, hTriIn⟩, hTriLow⟩
        intro u hu
        rcases hLoMem u hu with ⟨_, hu_lt, hu_ne, hu_lo⟩
        exact ⟨hu_lt, hu_ne, by dsimp [t₀_m]; linarith⟩)

  have hShiftAppend : ∀ (U V : List R3),
      Relation.ReflTransGen CyclicShiftStep (U ++ V) (V ++ U) := by
    intro U
    induction U with
    | nil =>
        intro V
        simp only [List.nil_append, List.append_nil]
        exact Relation.ReflTransGen.refl
    | cons x xs ih =>
        intro V
        have hstep : CyclicShiftStep ((x :: xs) ++ V) (xs ++ (V ++ [x])) :=
          ⟨x, xs ++ V, rfl, by simp [List.append_assoc]⟩
        have hrest : Relation.ReflTransGen CyclicShiftStep (xs ++ (V ++ [x])) (V ++ (x :: xs)) := by
          simpa [List.append_assoc] using ih (V ++ [x])
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep) hrest

  have getD_append_lo : ∀ {α : Type} (A B : List α) (idx : ℕ) (d : α),
      idx < A.length → (A ++ B).getD idx d = A.getD idx d := by
    intro α A B idx d
    induction A generalizing idx with
    | nil => intro h; simp at h
    | cons _ as ih =>
        intro h
        simp only [List.length_cons] at h
        cases idx with
        | zero => rfl
        | succ m => exact ih m (by omega)

  have getD_append_hi : ∀ {α : Type} (A B : List α) (idx : ℕ) (d : α),
      A.length ≤ idx → (A ++ B).getD idx d = B.getD (idx - A.length) d := by
    intro α A B idx d
    induction A generalizing idx with
    | nil => intro _; simp
    | cons _ as ih =>
        intro h
        simp only [List.length_cons] at h
        cases idx with
        | zero => omega
        | succ m =>
            have hsub : m + 1 - (as.length + 1) = m - as.length := by omega
            simpa [List.length_cons, hsub] using ih m (by omega)

  have getD_map : ∀ {α β : Type} (f : α → β) (L : List α) (idx : ℕ) (d : α) (d' : β),
      idx < L.length → (L.map f).getD idx d' = f (L.getD idx d) := by
    intro α β f L idx d d' h
    have hm : idx < (L.map f).length := by simpa using h
    rw [List.getD_eq_getElem _ d' hm, List.getD_eq_getElem L d h, List.getElem_map]

  have getD_zero_mem : ∀ {α : Type} (L : List α) (d : α),
      1 ≤ L.length → L.getD 0 d ∈ L := by
    intro α L d h
    have h0 : 0 < L.length := by omega
    rw [List.getD_eq_getElem L d h0]
    exact List.getElem_mem h0

  have head_surf_eq : ∀ (t : ℝ) (cyc : List (ℕ × ℕ)),
      1 ≤ cyc.length →
      (match cyc with | [] => 0 | e :: _ => sublevelCompIdx R X t e.2) =
        sublevelCompIdx R X t (cyc.getD 0 (0, 0)).2 := by
    intro t cyc hlen
    cases cyc with
    | nil => simp at hlen
    | cons e es => rfl

  have hLowerAvoid : ∀ a b : ℝ, tStar - δ_win < a → b < tStar →
      ∀ v < hexPolarNumIntVerts R, (X v).2 < a ∨ b < (X v).2 := by
    intro a b ha hb v hv
    by_cases heq : v = v₀
    · subst heq
      exact Or.inr hb
    · rcases hIntSep v hv heq with hlo | hhi
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)

  have hUpperAvoid : ∀ a b : ℝ, tStar < a → b < tStar + δ_win →
      ∀ v < hexPolarNumIntVerts R, (X v).2 < a ∨ b < (X v).2 := by
    intro a b ha hb v hv
    by_cases heq : v = v₀
    · subst heq
      exact Or.inl ha
    · rcases hIntSep v hv heq with hlo | hhi
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)

  have hLowerConst : ∀ s : ℝ, tStar - δ_win < s → s < tStar →
      rawSliceEdgeCycles R X s = rawSliceEdgeCycles R X t₀_m ∧
      rawSliceSurfComps R X s = rawSliceSurfComps R X t₀_m ∧
      rawSliceNumSecond R X s = rawSliceNumSecond R X t₀_m := by
    intro s hs_lo hs_hi
    have hs_pos : 0 < s := by linarith
    rcases lt_trichotomy s t₀_m with hlt | rfl | hgt
    · have h := hSlab s t₀_m hs_pos hlt
        (hLowerAvoid s t₀_m hs_lo (by dsimp [t₀_m]; linarith))
        t₀_m ⟨le_of_lt hlt, le_rfl⟩
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact hSlab t₀_m s ht₀_m_pos hgt
        (hLowerAvoid t₀_m s (by dsimp [t₀_m]; linarith) hs_hi)
        s ⟨le_of_lt hgt, le_rfl⟩

  have hUpperConst : ∀ s : ℝ, tStar < s → s < tStar + δ_win →
      rawSliceEdgeCycles R X s = rawSliceEdgeCycles R X t₀_p ∧
      rawSliceSurfComps R X s = rawSliceSurfComps R X t₀_p ∧
      rawSliceNumSecond R X s = rawSliceNumSecond R X t₀_p := by
    intro s hs_lo hs_hi
    rcases lt_trichotomy s t₀_p with hlt | rfl | hgt
    · have hs_pos : 0 < s := by linarith
      have h := hSlab s t₀_p hs_pos hlt
        (hUpperAvoid s t₀_p hs_lo (by dsimp [t₀_p]; linarith))
        t₀_p ⟨le_of_lt hlt, le_rfl⟩
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact hSlab t₀_p s ht₀_p_pos hgt
        (hUpperAvoid t₀_p s (by dsimp [t₀_p]; linarith) hs_hi)
        s ⟨le_of_lt hgt, le_rfl⟩

  let q_m : ℕ := rawSliceNumSecond R X t₀_m
  let inSurf_m : Fin k → ℕ := fun j => sublevelCompIdx R X t₀_m ((lowRuns j).getD 0 0)
  let bgScs_m : List ℕ := bgCycles.map (fun cyc =>
    match cyc with | [] => 0 | e :: _ => sublevelCompIdx R X t₀_m e.2)

  refine ⟨hk, h2k, bdyEdges, lowRuns, highRuns, nextIn, extChains, bgCycles,
    q_m, inSurf_m, bgScs_m, hBdyInj, ?_, ?_, hRunsDisj, hRunsStar,
    hExtProps, hBgScsLen, hBgProps, hExtInj, hExtBgDisj, hBgDisj, hInSurfNext, ?_⟩
  · intro s
    rcases hBdyProps s with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, by linarith, by linarith⟩
  · intro j
    rcases hRunsBounds j with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · intro u hu
      rcases h4 u hu with ⟨ha, hb, hc_u, hd⟩
      exact ⟨ha, hb, hc_u, by linarith⟩
    · intro w hw
      rcases h5 w hw with ⟨ha, hb, hc_w, hd⟩
      exact ⟨ha, hb, hc_w, by linarith⟩
  · intro orb_m orb_p hOrb_m_cyc hOrb_m_part hOrb_p_cyc hOrb_p_part
    dsimp only
    intro η hη
    rcases hη with ⟨hη_pos, hη_lt⟩
    let cycs_m_mod : List (List (ℕ × ℕ)) :=
      (orb_m.map (fun L => L.flatMap (fun j =>
        ((lowRuns j).map (fun u => (v₀, u))) ++ extChains j))) ++ bgCycles
    let scs_m_mod : List ℕ :=
      (orb_m.map (fun L => inSurf_m (L.getD 0 ⟨0, by omega⟩))) ++ bgScs_m
    let step1 := fun β : ℕ =>
      if inSurf_m ⟨0, by omega⟩ = inSurf_m ⟨1 % k, Nat.mod_lt _ (by omega)⟩ then β
      else mergeSurfIdx (inSurf_m ⟨0, by omega⟩) (inSurf_m ⟨1 % k, Nat.mod_lt _ (by omega)⟩) β
    let q_mid :=
      if inSurf_m ⟨0, by omega⟩ = inSurf_m ⟨1 % k, Nat.mod_lt _ (by omega)⟩ then q_m else q_m - 1
    let step2 := fun β : ℕ =>
      if k = 2 then step1 β
      else
        let b0 := step1 (inSurf_m ⟨0, by omega⟩)
        let b2 := step1 (inSurf_m ⟨2 % k, Nat.mod_lt _ (by omega)⟩)
        if b0 = b2 then step1 β else mergeSurfIdx b0 b2 (step1 β)
    let q_end :=
      if k = 2 then q_mid
      else
        let b0 := step1 (inSurf_m ⟨0, by omega⟩)
        let b2 := step1 (inSurf_m ⟨2 % k, Nat.mod_lt _ (by omega)⟩)
        if b0 = b2 then q_mid else q_mid - 1
    let cycs_p_mod : List (List (ℕ × ℕ)) :=
      (orb_p.map (fun L => L.flatMap (fun j_in =>
        let j_hi : Fin k := ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
        ((highRuns j_hi).reverse.map (fun w => (w, v₀))) ++ extChains j_hi))) ++ bgCycles
    let scs_p_mod : List ℕ :=
      (orb_p.map (fun L => step2 (inSurf_m (L.getD 0 ⟨0, by omega⟩)))) ++ bgScs_m.map step2
    let tm : ℝ := tStar - η
    let tp : ℝ := tStar + η
    change rawSliceNumSecond R X tm = q_m ∧
      rawSliceNumSecond R X tp = q_end ∧
      (∃ σ_m : Equiv.Perm (Fin (rawSliceEdgeCycles R X tm).length),
        ∃ hlen_m : (rawSliceEdgeCycles R X tm).length = cycs_m_mod.length,
        scs_m_mod = List.ofFn (fun i : Fin (rawSliceEdgeCycles R X tm).length =>
          (rawSliceSurfComps R X tm).getD (σ_m i).val 0) ∧
        ∀ i : Fin (rawSliceEdgeCycles R X tm).length,
          Relation.ReflTransGen CyclicShiftStep
            (((rawSliceEdgeCycles R X tm)[(σ_m i).val]'(σ_m i).isLt).map (plLevelPt X tm))
            ((cycs_m_mod[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen_m)).map (plLevelPt X tm))) ∧
      (∃ (σ_p : Equiv.Perm (Fin (rawSliceEdgeCycles R X tp).length)) (τ_p : ℕ → ℕ),
        ∃ hlen_p : (rawSliceEdgeCycles R X tp).length = cycs_p_mod.length,
        τ_p 0 = 0 ∧
        Set.BijOn τ_p (Set.Icc 1 q_end) (Set.Icc 1 q_end) ∧
        scs_p_mod = List.ofFn (fun i : Fin (rawSliceEdgeCycles R X tp).length =>
          τ_p ((rawSliceSurfComps R X tp).getD (σ_p i).val 0)) ∧
        ∀ i : Fin (rawSliceEdgeCycles R X tp).length,
          Relation.ReflTransGen CyclicShiftStep
            (((rawSliceEdgeCycles R X tp)[(σ_p i).val]'(σ_p i).isLt).map (plLevelPt X tp))
            ((cycs_p_mod[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen_p)).map (plLevelPt X tp)))

    obtain ⟨hCycEq_m, hScsEq_m, hNumEq_m⟩ :=
      hLowerConst tm (by dsimp [tm]; linarith) (by dsimp [tm]; linarith)
    obtain ⟨hCycEq_p, hScsEq_p, hNumEq_p⟩ :=
      hUpperConst tp (by dsimp [tp]; linarith) (by dsimp [tp]; linarith)
    rw [hCycEq_m, hScsEq_m, hNumEq_m, hCycEq_p, hScsEq_p, hNumEq_p]

    obtain ⟨hMod_m1, hMod_m2, hMod_m3⟩ := hMod_m orb_m hOrb_m_cyc hOrb_m_part
    obtain ⟨σ_m0, hlen_m0, hSplit_m⟩ := hAlign_m cycs_m_mod hMod_m1 hMod_m2 hMod_m3
    obtain ⟨hMod_p1, hMod_p2, hMod_p3⟩ := hMod_p orb_p hOrb_p_cyc hOrb_p_part
    obtain ⟨σ_p0, hlen_p0, hSplit_p⟩ := hAlign_p cycs_p_mod hMod_p1 hMod_p2 hMod_p3

    refine ⟨rfl, hq_p0, ⟨σ_m0, hlen_m0, ?_, ?_⟩, ⟨σ_p0, τ_p, hlen_p0, hτ0, hτBij, ?_, ?_⟩⟩
    · have hlen_scs_m : scs_m_mod.length = (rawSliceEdgeCycles R X t₀_m).length := by
        simp [scs_m_mod, bgScs_m, cycs_m_mod, hlen_m0]
      apply List.ext_getElem (by simp [hlen_scs_m])
      intro idx h₁ h₂
      rw [← List.getD_eq_getElem scs_m_mod 0 h₁, List.getElem_ofFn]
      have hᵢ : idx < (rawSliceEdgeCycles R X t₀_m).length := by simpa using h₂
      let i : Fin (rawSliceEdgeCycles R X t₀_m).length := ⟨idx, hᵢ⟩
      have hᵢ_mod : idx < cycs_m_mod.length := Nat.lt_of_lt_of_eq hᵢ hlen_m0
      obtain ⟨A, B, hRawAB, hModBA⟩ := hSplit_m i
      have hRawSurf : ∀ e₀ ∈ cycs_m_mod.getD idx [],
          (rawSliceSurfComps R X t₀_m).getD (σ_m0 i).val 0 =
            sublevelCompIdx R X t₀_m e₀.2 := by
        intro e₀ he₀
        rw [List.getD_eq_getElem cycs_m_mod [] hᵢ_mod] at he₀
        have he₀_raw : e₀ ∈ (rawSliceEdgeCycles R X t₀_m)[(σ_m0 i).val]'(σ_m0 i).isLt := by
          rw [hRawAB]
          rw [hModBA] at he₀
          simpa [List.mem_append, or_comm] using he₀
        have hC_mem : (rawSliceEdgeCycles R X t₀_m)[(σ_m0 i).val]'(σ_m0 i).isLt ∈
            rawSliceEdgeCycles R X t₀_m := List.getElem_mem _
        rcases hSlice_m.2.2.2.2.1 _ hC_mem with ⟨hC_len, _, _, _, hC_const⟩
        unfold rawSliceSurfComps
        rw [getD_map _ (rawSliceEdgeCycles R X t₀_m) (σ_m0 i).val [] 0 (σ_m0 i).isLt,
            List.getD_eq_getElem _ [] (σ_m0 i).isLt]
        exact (head_surf_eq t₀_m _ hC_len).trans (hC_const e₀ he₀_raw).symm
      by_cases hlt : idx < orb_m.length
      · have hlt_map_s : idx < (orb_m.map (fun L => inSurf_m (L.getD 0 ⟨0, by omega⟩))).length := by
          simpa using hlt
        have hlt_map_c : idx < (orb_m.map (fun L => L.flatMap (fun j =>
            ((lowRuns j).map (fun u => (v₀, u))) ++ extChains j))).length := by
          simpa using hlt
        have hscs_idx : scs_m_mod.getD idx 0 =
            inSurf_m ((orb_m.getD idx []).getD 0 ⟨0, by omega⟩) := by
          dsimp only [scs_m_mod]
          rw [getD_append_lo _ bgScs_m idx 0 hlt_map_s,
              getD_map _ orb_m idx [] 0 hlt]
        have hcyc_idx : cycs_m_mod.getD idx [] =
            (orb_m.getD idx []).flatMap (fun j =>
              ((lowRuns j).map (fun u => (v₀, u))) ++ extChains j) := by
          dsimp only [cycs_m_mod]
          rw [getD_append_lo _ bgCycles idx [] hlt_map_c,
              getD_map _ orb_m idx [] [] hlt]
        let L := orb_m.getD idx []
        have hL_mem : L ∈ orb_m := by
          dsimp only [L]
          rw [List.getD_eq_getElem orb_m [] hlt]
          exact List.getElem_mem hlt
        let j₀ : Fin k := L.getD 0 ⟨0, by omega⟩
        have hj₀_mem : j₀ ∈ L := getD_zero_mem L ⟨0, by omega⟩ (hOrb_m_cyc L hL_mem).1
        let u₀ : ℕ := (lowRuns j₀).getD 0 0
        have hu₀_mem : u₀ ∈ lowRuns j₀ := getD_zero_mem (lowRuns j₀) 0 (hRunsBounds j₀).1
        have he₀_mem : (v₀, u₀) ∈ cycs_m_mod.getD idx [] := by
          rw [hcyc_idx]
          refine List.mem_flatMap.mpr ⟨j₀, hj₀_mem, ?_⟩
          exact List.mem_append_left _ (List.mem_map.mpr ⟨u₀, hu₀_mem, rfl⟩)
        rw [hscs_idx, hRawSurf (v₀, u₀) he₀_mem]
      · have hge : orb_m.length ≤ idx := Nat.le_of_not_lt hlt
        have hge_s : (orb_m.map (fun L => inSurf_m (L.getD 0 ⟨0, by omega⟩))).length ≤ idx := by
          simpa using hge
        have hge_c : (orb_m.map (fun L => L.flatMap (fun j =>
            ((lowRuns j).map (fun u => (v₀, u))) ++ extChains j))).length ≤ idx := by
          simpa using hge
        let c := idx - orb_m.length
        have hc_lt : c < bgCycles.length := by
          have htot : cycs_m_mod.length = orb_m.length + bgCycles.length := by simp [cycs_m_mod]
          omega
        have hscs_idx : scs_m_mod.getD idx 0 = bgScs_m.getD c 0 := by
          dsimp only [scs_m_mod, c]
          rw [getD_append_hi _ bgScs_m idx 0 hge_s]
          simp
        have hcyc_idx : cycs_m_mod.getD idx [] = bgCycles.getD c [] := by
          dsimp only [cycs_m_mod, c]
          rw [getD_append_hi _ bgCycles idx [] hge_c]
          simp
        let cyc := bgCycles.getD c []
        have hcyc_mem : cyc ∈ bgCycles := by
          dsimp only [cyc]
          rw [List.getD_eq_getElem bgCycles [] hc_lt]
          exact List.getElem_mem hc_lt
        have hcyc_len1 : 1 ≤ cyc.length := by
          have h3 := (hBgProps cyc hcyc_mem).1
          omega
        let e₀ := cyc.getD 0 (0, 0)
        have he₀_mem : e₀ ∈ cycs_m_mod.getD idx [] := by
          rw [hcyc_idx]
          exact getD_zero_mem cyc (0, 0) hcyc_len1
        have hbg_c : bgScs_m.getD c 0 = sublevelCompIdx R X t₀_m e₀.2 := by
          dsimp only [bgScs_m]
          rw [getD_map _ bgCycles c [] 0 hc_lt]
          exact head_surf_eq t₀_m cyc hcyc_len1
        rw [hscs_idx, hbg_c, hRawSurf e₀ he₀_mem]
    · intro i
      obtain ⟨A, B, hRawAB, hModBA⟩ := hSplit_m i
      rw [hRawAB, hModBA, List.map_append, List.map_append]
      exact hShiftAppend (A.map (plLevelPt X tm)) (B.map (plLevelPt X tm))
    · have hlen_scs_p : scs_p_mod.length = (rawSliceEdgeCycles R X t₀_p).length := by
        simp [scs_p_mod, bgScs_m, cycs_p_mod, hlen_p0]
      apply List.ext_getElem (by simp [hlen_scs_p])
      intro idx h₁ h₂
      rw [← List.getD_eq_getElem scs_p_mod 0 h₁, List.getElem_ofFn]
      have hᵢ : idx < (rawSliceEdgeCycles R X t₀_p).length := by simpa using h₂
      let i : Fin (rawSliceEdgeCycles R X t₀_p).length := ⟨idx, hᵢ⟩
      have hᵢ_mod : idx < cycs_p_mod.length := Nat.lt_of_lt_of_eq hᵢ hlen_p0
      obtain ⟨A, B, hRawAB, hModBA⟩ := hSplit_p i
      have hRawSurf : ∀ e₀ ∈ cycs_p_mod.getD idx [],
          (rawSliceSurfComps R X t₀_p).getD (σ_p0 i).val 0 =
            sublevelCompIdx R X t₀_p e₀.2 := by
        intro e₀ he₀
        rw [List.getD_eq_getElem cycs_p_mod [] hᵢ_mod] at he₀
        have he₀_raw : e₀ ∈ (rawSliceEdgeCycles R X t₀_p)[(σ_p0 i).val]'(σ_p0 i).isLt := by
          rw [hRawAB]
          rw [hModBA] at he₀
          simpa [List.mem_append, or_comm] using he₀
        have hC_mem : (rawSliceEdgeCycles R X t₀_p)[(σ_p0 i).val]'(σ_p0 i).isLt ∈
            rawSliceEdgeCycles R X t₀_p := List.getElem_mem _
        rcases hSlice_p.2.2.2.2.1 _ hC_mem with ⟨hC_len, _, _, _, hC_const⟩
        unfold rawSliceSurfComps
        rw [getD_map _ (rawSliceEdgeCycles R X t₀_p) (σ_p0 i).val [] 0 (σ_p0 i).isLt,
            List.getD_eq_getElem _ [] (σ_p0 i).isLt]
        exact (head_surf_eq t₀_p _ hC_len).trans (hC_const e₀ he₀_raw).symm
      by_cases hlt : idx < orb_p.length
      · have hlt_map_s : idx < (orb_p.map (fun L => step2 (inSurf_m (L.getD 0 ⟨0, by omega⟩)))).length := by
          simpa using hlt
        have hlt_map_c : idx < (orb_p.map (fun L => L.flatMap (fun j_in =>
            let j_hi : Fin k := ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
            ((highRuns j_hi).reverse.map (fun w => (w, v₀))) ++ extChains j_hi))).length := by
          simpa using hlt
        have hscs_idx : scs_p_mod.getD idx 0 =
            step2 (inSurf_m ((orb_p.getD idx []).getD 0 ⟨0, by omega⟩)) := by
          dsimp only [scs_p_mod]
          rw [getD_append_lo _ (bgScs_m.map step2) idx 0 hlt_map_s,
              getD_map _ orb_p idx [] 0 hlt]
        have hcyc_idx : cycs_p_mod.getD idx [] =
            (orb_p.getD idx []).flatMap (fun j_in =>
              let j_hi : Fin k := ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
              ((highRuns j_hi).reverse.map (fun w => (w, v₀))) ++ extChains j_hi) := by
          dsimp only [cycs_p_mod]
          rw [getD_append_lo _ bgCycles idx [] hlt_map_c,
              getD_map _ orb_p idx [] [] hlt]
        let L := orb_p.getD idx []
        have hL_mem : L ∈ orb_p := by
          dsimp only [L]
          rw [List.getD_eq_getElem orb_p [] hlt]
          exact List.getElem_mem hlt
        let j_in₀ : Fin k := L.getD 0 ⟨0, by omega⟩
        have hj_in₀_mem : j_in₀ ∈ L := getD_zero_mem L ⟨0, by omega⟩ (hOrb_p_cyc L hL_mem).1
        let j_hi₀ : Fin k := ⟨(j_in₀.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
        have hrev_len : 1 ≤ ((highRuns j_hi₀).reverse).length := by
          rw [List.length_reverse]
          exact (hRunsBounds j_hi₀).2.1
        let w₀ : ℕ := ((highRuns j_hi₀).reverse).getD 0 0
        have hw₀_mem : w₀ ∈ (highRuns j_hi₀).reverse :=
          getD_zero_mem ((highRuns j_hi₀).reverse) 0 hrev_len
        have he₀_mem : (w₀, v₀) ∈ cycs_p_mod.getD idx [] := by
          rw [hcyc_idx]
          refine List.mem_flatMap.mpr ⟨j_in₀, hj_in₀_mem, ?_⟩
          exact List.mem_append_left _ (List.mem_map.mpr ⟨w₀, hw₀_mem, rfl⟩)
        rw [hscs_idx, hRawSurf (w₀, v₀) he₀_mem]
        dsimp only
        rw [hτ_v₀]
        exact hStep2Const j_in₀
      · have hge : orb_p.length ≤ idx := Nat.le_of_not_lt hlt
        have hge_s : (orb_p.map (fun L => step2 (inSurf_m (L.getD 0 ⟨0, by omega⟩)))).length ≤ idx := by
          simpa using hge
        have hge_c : (orb_p.map (fun L => L.flatMap (fun j_in =>
            let j_hi : Fin k := ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
            ((highRuns j_hi).reverse.map (fun w => (w, v₀))) ++ extChains j_hi))).length ≤ idx := by
          simpa using hge
        let c := idx - orb_p.length
        have hc_lt : c < bgCycles.length := by
          have htot : cycs_p_mod.length = orb_p.length + bgCycles.length := by simp [cycs_p_mod]
          omega
        have hc_lt_scs : c < bgScs_m.length := by
          simp only [bgScs_m, List.length_map]
          exact hc_lt
        have hscs_idx : scs_p_mod.getD idx 0 = step2 (bgScs_m.getD c 0) := by
          dsimp only [scs_p_mod, c]
          rw [getD_append_hi _ (bgScs_m.map step2) idx 0 hge_s]
          have hc_eq : idx - (orb_p.map (fun L => step2 (inSurf_m (L.getD 0 ⟨0, by omega⟩)))).length = c := by
            simp [c]
          rw [hc_eq, getD_map step2 bgScs_m c 0 0 hc_lt_scs]
        have hcyc_idx : cycs_p_mod.getD idx [] = bgCycles.getD c [] := by
          dsimp only [cycs_p_mod, c]
          rw [getD_append_hi _ bgCycles idx [] hge_c]
          simp
        let cyc := bgCycles.getD c []
        have hcyc_mem : cyc ∈ bgCycles := by
          dsimp only [cyc]
          rw [List.getD_eq_getElem bgCycles [] hc_lt]
          exact List.getElem_mem hc_lt
        have hcyc_len1 : 1 ≤ cyc.length := by
          have h3 := (hBgProps cyc hcyc_mem).1
          omega
        let e₀ := cyc.getD 0 (0, 0)
        have he₀_in_cyc : e₀ ∈ cyc := getD_zero_mem cyc (0, 0) hcyc_len1
        have he₀_mem : e₀ ∈ cycs_p_mod.getD idx [] := by
          rwa [hcyc_idx]
        have hbg_c : bgScs_m.getD c 0 = sublevelCompIdx R X t₀_m e₀.2 := by
          dsimp only [bgScs_m]
          rw [getD_map _ bgCycles c [] 0 hc_lt]
          exact head_surf_eq t₀_m cyc hcyc_len1
        rcases (hBgProps cyc hcyc_mem).2.2.1 e₀ he₀_in_cyc with ⟨_, he₀2_lt, hv₀_not, _, he₀2_tStar, _⟩
        have he₀2_ne : e₀.2 ≠ v₀ := by
          intro heq
          exact hv₀_not (by simp [heq])
        have he₀2_lo : (X e₀.2).2 < t₀_m := by
          rcases hGap e₀.2 he₀2_lt he₀2_ne with hlo | hhi <;> dsimp [t₀_m] <;> linarith
        rw [hscs_idx, hbg_c, hRawSurf e₀ he₀_mem]
        exact (hτ_u e₀.2 he₀2_lt he₀2_ne he₀2_lo).symm
    · intro i
      obtain ⟨A, B, hRawAB, hModBA⟩ := hSplit_p i
      rw [hRawAB, hModBA, List.map_append, List.map_append]
      exact hShiftAppend (A.map (plLevelPt X tp)) (B.map (plLevelPt X tp))


theorem sqrt_free_leg_curl_isotopy_and_crossing : LegCurlGadgetSpec :=
by
  
  
  
  have hCurve_seg : ∀ (V : List R3), 3 ≤ V.length →
      ∀ (k : ℕ) (hk : k < V.length) (α : ℝ), 0 ≤ α → α < 1 →
      plCurve V ((k : ℝ) + α) =
        (1 - α) • V[k]'hk + α • V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
    intro V hV3 k hk α hα0 hα1
    have hV0 : V.length ≠ 0 := by omega
    unfold plCurve
    rw [dif_neg hV0]
    dsimp only
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := by
      exact_mod_cast (show 0 < V.length by omega)
    have hk1_le : (k : ℝ) + 1 ≤ (V.length : ℝ) := by
      exact_mod_cast (show k + 1 ≤ V.length by omega)
    have ht0 : 0 ≤ (k : ℝ) + α := by positivity
    have htn : (k : ℝ) + α < (V.length : ℝ) := by linarith
    have hfl_div : Int.floor (((k : ℝ) + α) / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht0 (le_of_lt hn_pos), (div_lt_one hn_pos).mpr htn⟩
    let s₀ : ℝ := ((k : ℝ) + α) - (V.length : ℝ) *
      (Int.floor (((k : ℝ) + α) / (V.length : ℝ)) : ℝ)
    let k₀ : ℕ := (Int.floor s₀).toNat
    let α₀ : ℝ := s₀ - (k₀ : ℝ)
    change (1 - α₀) • V[k₀ % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV0)) +
      α₀ • V[(k₀ + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV0)) = _
    have hs₀ : s₀ = (k : ℝ) + α := by dsimp [s₀]; rw [hfl_div]; simp
    have hk₀ : k₀ = k := by
      dsimp [k₀]
      rw [hs₀, Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr ⟨hα0, hα1⟩, add_zero,
        Int.toNat_natCast]
    have hα₀ : α₀ = α := by dsimp [α₀]; rw [hs₀, hk₀]; ring
    have hv1 : V[k₀ % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV0)) = V[k]'hk := by
      have hidx : k₀ % V.length = k := by rw [hk₀]; exact Nat.mod_eq_of_lt hk
      have ha : ∀ h_i : k₀ % V.length < V.length, V[k₀ % V.length]'h_i = V[k]'hk := by
        intro _; simp only [hidx]
      exact ha _
    have hv2 : V[(k₀ + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV0)) =
        V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
      have hidx : (k₀ + 1) % V.length = (k + 1) % V.length := by rw [hk₀]
      have ha : ∀ h_i : (k₀ + 1) % V.length < V.length,
          V[(k₀ + 1) % V.length]'h_i = V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
        intro _; simp only [hidx]
      exact ha _
    rw [hα₀, hv1, hv2]

  have hCurve_vert : ∀ (V : List R3), 3 ≤ V.length →
      ∀ (k : ℕ) (hk : k < V.length), plCurve V (k : ℝ) = V[k]'hk := by
    intro V hV3 k hk
    have h := hCurve_seg V hV3 k hk 0 le_rfl zero_lt_one
    simpa using h

  have hCurve_decomp : ∀ (V : List R3), 3 ≤ V.length →
      ∀ t ∈ Set.Ico (0 : ℝ) (V.length : ℝ),
      ∃ (k : ℕ) (hk : k < V.length) (α : ℝ),
        0 ≤ α ∧ α < 1 ∧ t = (k : ℝ) + α ∧
        plCurve V t =
          (1 - α) • V[k]'hk + α • V[(k + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
    intro V hV3 t ⟨ht0, htn⟩
    let k : ℕ := (Int.floor t).toNat
    have hfl0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
    have hfl_lt : Int.floor t < (V.length : ℤ) :=
      Int.floor_lt.mpr (by exact_mod_cast htn)
    have hk_int : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl0
    have hk_lt : k < V.length := by omega
    have hk_real : (k : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hk_int
    let α : ℝ := t - (k : ℝ)
    have hα0 : 0 ≤ α := by
      dsimp [α]; rw [hk_real]; linarith [Int.floor_le t]
    have hα1 : α < 1 := by
      dsimp [α]; rw [hk_real]; linarith [Int.lt_floor_add_one t]
    have ht_eq : t = (k : ℝ) + α := by dsimp [α]; ring
    refine ⟨k, hk_lt, α, hα0, hα1, ht_eq, ?_⟩
    rw [ht_eq]
    exact hCurve_seg V hV3 k hk_lt α hα0 hα1

  have hImg_eq_union : ∀ (V : List R3), 3 ≤ V.length → plPolyImage V = plEdgeUnion V := by
    intro V hV3
    apply Set.Subset.antisymm
    · rintro x ⟨t, ht, rfl⟩
      obtain ⟨k, hk, α, hα0, hα1, _, hcur⟩ := hCurve_decomp V hV3 t ht
      rw [hcur]
      unfold plEdgeUnion
      rw [Set.mem_iUnion]
      refine ⟨⟨k, hk⟩, ?_⟩
      rw [segment_eq_image]
      exact ⟨α, ⟨hα0, le_of_lt hα1⟩, rfl⟩
    · intro x hx
      unfold plEdgeUnion at hx
      rw [Set.mem_iUnion] at hx
      rcases hx with ⟨⟨k, hk⟩, hx_seg⟩
      rw [segment_eq_image] at hx_seg
      rcases hx_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      rcases lt_or_eq_of_le hθ1 with hθ_lt | rfl
      · refine ⟨(k : ℝ) + θ, ⟨by positivity, ?_⟩, hCurve_seg V hV3 k hk θ hθ0 hθ_lt⟩
        have hk1 : (k : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast (show k + 1 ≤ V.length by omega)
        linarith
      · simp only [sub_self, zero_smul, one_smul, zero_add]
        let k' : ℕ := (k + 1) % V.length
        have hk' : k' < V.length := Nat.mod_lt _ (by omega)
        refine ⟨(k' : ℝ), ⟨by positivity, by exact_mod_cast hk'⟩, ?_⟩
        exact hCurve_vert V hV3 k' hk'

  have hShift_one : ∀ (polys : List (List R3)) (i : Fin polys.length) (v : R3) (vs : List R3),
      IsEmbeddedPolygonalLink polys →
      polys[i.val]'i.isLt = v :: vs →
      IsEmbeddedPolygonalLink (polys.set i.val (vs ++ [v])) ∧
      plPolyImage (vs ++ [v]) = plPolyImage (v :: vs) ∧
      ElementaryLinkStep polys (polys.set i.val (vs ++ [v])) := by
    intro polys i v vs hEmb hPi
    let V₁ : List R3 := v :: vs
    let V₂ : List R3 := vs ++ [v]
    have hSimp₁ : IsSimplePoly V₁ := by
      have hmem : V₁ ∈ polys := by
        dsimp [V₁]
        rw [← hPi]
        exact List.getElem_mem i.isLt
      exact hEmb.2.1 V₁ hmem
    have hlen₁ : 3 ≤ V₁.length := hSimp₁.1
    let m_vs : ℕ := vs.length
    have hm_vs : 2 ≤ m_vs := by simp [V₁, m_vs] at hlen₁; omega
    let n : ℕ := m_vs + 1
    have hn_V₁ : V₁.length = n := by simp [V₁, n, m_vs]
    have hn_V₂ : V₂.length = n := by simp [V₂, n, m_vs]
    have hlen₂ : 3 ≤ V₂.length := by omega
    let rotP : ℝ → ℝ := fun s => if s < (m_vs : ℝ) then s + 1 else s - (m_vs : ℝ)
    have hrot_mem : ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ), rotP s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
      intro s ⟨hs0, hsn⟩
      have hn_eq : (n : ℝ) = (m_vs : ℝ) + 1 := by exact_mod_cast (rfl : n = m_vs + 1)
      dsimp [rotP]
      split_ifs with hlt
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hrot_inj : ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ), ∀ t ∈ Set.Ico (0 : ℝ) (n : ℝ),
        rotP s = rotP t → s = t := by
      intro s ⟨hs0, hsn⟩ t ⟨ht0, htn⟩ heq
      have hn_eq : (n : ℝ) = (m_vs : ℝ) + 1 := by exact_mod_cast (rfl : n = m_vs + 1)
      dsimp [rotP] at heq
      split_ifs at heq with hs ht ht <;> linarith
    have hrot_surj : ∀ u ∈ Set.Ico (0 : ℝ) (n : ℝ),
        ∃ s ∈ Set.Ico (0 : ℝ) (n : ℝ), rotP s = u := by
      intro u ⟨hu0, hun⟩
      have hn_eq : (n : ℝ) = (m_vs : ℝ) + 1 := by exact_mod_cast (rfl : n = m_vs + 1)
      have hm_pos : (2 : ℝ) ≤ (m_vs : ℝ) := by exact_mod_cast hm_vs
      by_cases hu1 : u < 1
      · refine ⟨u + (m_vs : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
        dsimp [rotP]
        rw [if_neg (by linarith)]
        ring
      · refine ⟨u - 1, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp [rotP]
        rw [if_pos (by linarith)]
        ring
    have hV₂_get : ∀ (k : ℕ) (hk : k < n),
        V₂[k]'(hn_V₂ ▸ hk) = V₁[(k + 1) % n]'(hn_V₁ ▸ Nat.mod_lt _ (by omega)) := by
      intro k hk
      by_cases hk_lt : k < m_vs
      · have hmod : (k + 1) % n = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hL : V₂[k]'(hn_V₂ ▸ hk) = vs[k]'hk_lt := by
          dsimp [V₂]; rw [List.getElem_append_left hk_lt]
        have hR : V₁[(k + 1) % n]'(hn_V₁ ▸ Nat.mod_lt _ (by omega)) = vs[k]'hk_lt := by
          have h1 : ∀ h_idx : (k + 1) % n < V₁.length,
              V₁[(k + 1) % n]'h_idx = V₁[k + 1]'(by rw [hn_V₁]; omega) := by
            intro _; simp only [hmod]
          rw [h1]
          rfl
        exact hL.trans hR.symm
      · have hk_eq : k = m_vs := by omega
        subst hk_eq
        have hmod : (m_vs + 1) % n = 0 := Nat.mod_self n
        have hL : V₂[m_vs]'(hn_V₂ ▸ hk) = v := by
          dsimp [V₂]
          rw [List.getElem_append_right (le_refl vs.length)]
          simp [m_vs]
        have hR : V₁[(m_vs + 1) % n]'(hn_V₁ ▸ Nat.mod_lt _ (by omega)) = v := by
          have h1 : ∀ h_idx : (m_vs + 1) % n < V₁.length,
              V₁[(m_vs + 1) % n]'h_idx = V₁[0]'(by rw [hn_V₁]; omega) := by
            intro _; simp only [hmod]
          rw [h1]
          rfl
        exact hL.trans hR.symm
    have hCurve_rot : ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ),
        plCurve V₂ s = plCurve V₁ (rotP s) := by
      intro s hs
      have hs₂ : s ∈ Set.Ico (0 : ℝ) (V₂.length : ℝ) := by rwa [hn_V₂]
      obtain ⟨k, hk₂, α, hα0, hα1, rfl, hcur₂⟩ := hCurve_decomp V₂ hlen₂ s hs₂
      have hk : k < n := hn_V₂ ▸ hk₂
      rw [hcur₂]
      by_cases hk_lt : k < m_vs
      · have hs_lt : (k : ℝ) + α < (m_vs : ℝ) := by
          have hk1 : (k : ℝ) + 1 ≤ (m_vs : ℝ) := by exact_mod_cast (show k + 1 ≤ m_vs by omega)
          linarith
        have hrot_eq : rotP ((k : ℝ) + α) = ((k + 1 : ℕ) : ℝ) + α := by
          dsimp [rotP]; rw [if_pos hs_lt]; push_cast; ring
        rw [hrot_eq, hCurve_seg V₁ hlen₁ (k + 1) (by rw [hn_V₁]; omega) α hα0 hα1]
        have hv1 : V₂[k]'hk₂ = V₁[k + 1]'(by rw [hn_V₁]; omega) := by
          have h := hV₂_get k hk
          have hmod : (k + 1) % n = k + 1 := Nat.mod_eq_of_lt (by omega)
          simpa [hmod] using h
        have hv2 : V₂[(k + 1) % V₂.length]'(Nat.mod_lt _ (by omega)) =
            V₁[(k + 1 + 1) % V₁.length]'(Nat.mod_lt _ (by omega)) := by
          have hmod1 : (k + 1) % V₂.length = k + 1 := by
            rw [hn_V₂]; exact Nat.mod_eq_of_lt (by omega)
          have h := hV₂_get (k + 1) (by omega)
          simpa [hmod1, hn_V₁] using h
        rw [hv1, hv2]
      · have hk_eq : k = m_vs := by omega
        subst hk_eq
        have hs_nlt : ¬ ((m_vs : ℝ) + α < (m_vs : ℝ)) := by linarith
        have hrot_eq : rotP ((m_vs : ℝ) + α) = ((0 : ℕ) : ℝ) + α := by
          dsimp [rotP]; rw [if_neg hs_nlt]; simp
        rw [hrot_eq, hCurve_seg V₁ hlen₁ 0 (by rw [hn_V₁]; omega) α hα0 hα1]
        have hv1 : V₂[m_vs]'hk₂ = V₁[0]'(by rw [hn_V₁]; omega) := by
          have h := hV₂_get m_vs hk
          have hmod : (m_vs + 1) % n = 0 := Nat.mod_self n
          simpa [hmod] using h
        have hv2 : V₂[(m_vs + 1) % V₂.length]'(Nat.mod_lt _ (by omega)) =
            V₁[(0 + 1) % V₁.length]'(Nat.mod_lt _ (by omega)) := by
          have hmod2 : (m_vs + 1) % V₂.length = 0 := by rw [hn_V₂]; exact Nat.mod_self n
          have h := hV₂_get 0 (by omega)
          simpa [hmod2, hn_V₁] using h
        rw [hv1, hv2]
    have hImg_eq : plPolyImage V₂ = plPolyImage V₁ := by
      ext x
      simp only [plPolyImage, Set.mem_image, hn_V₁, hn_V₂]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨rotP s, hrot_mem s hs, (hCurve_rot s hs).symm⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨s, hs, rfl⟩ := hrot_surj u hu
        exact ⟨s, hs, hCurve_rot s hs⟩
    have hSimp₂ : IsSimplePoly V₂ := by
      refine ⟨hlen₂, ?_⟩
      intro s hs t ht heq
      rw [hn_V₂] at hs ht
      rw [hCurve_rot s hs, hCurve_rot t ht] at heq
      have hrot_eq := hSimp₁.2 (rotP s) (by rw [hn_V₁]; exact hrot_mem s hs)
        (rotP t) (by rw [hn_V₁]; exact hrot_mem t ht) heq
      exact hrot_inj s hs t ht hrot_eq
    let polys' := polys.set i.val V₂
    have hlen_p : polys'.length = polys.length := List.length_set
    have hEmb' : IsEmbeddedPolygonalLink polys' := by
      refine ⟨by rw [hlen_p]; exact hEmb.1, ?_, ?_⟩
      · intro P hP
        rw [List.mem_iff_getElem] at hP
        rcases hP with ⟨k, hk, rfl⟩
        by_cases hki : k = i.val
        · subst hki
          simpa [polys', List.getElem_set_self] using hSimp₂
        · have hk_orig : k < polys.length := hlen_p ▸ hk
          have hne_ik : i.val ≠ k := Ne.symm hki
          have hget : polys'[k]'hk = polys[k]'hk_orig := by
            dsimp [polys']; simp only [List.getElem_set, hne_ik, ↓reduceIte]
          rw [hget]
          exact hEmb.2.1 _ (List.getElem_mem hk_orig)
      · intro a b hab
        have ha_orig : a.val < polys.length := hlen_p ▸ a.isLt
        have hb_orig : b.val < polys.length := hlen_p ▸ b.isLt
        have hab_orig : (⟨a.val, ha_orig⟩ : Fin polys.length) ≠ ⟨b.val, hb_orig⟩ := by
          intro h; exact hab (Fin.ext (congrArg (fun x : Fin polys.length => x.val) h))
        have hdisj := hEmb.2.2 ⟨a.val, ha_orig⟩ ⟨b.val, hb_orig⟩ hab_orig
        have hImgA : plPolyImage (polys'[a.val]'a.isLt) = plPolyImage (polys[a.val]'ha_orig) := by
          by_cases hai : a.val = i.val
          · have h1 : polys'[a.val]'a.isLt = V₂ := by
              dsimp [polys']; simp only [hai, List.getElem_set_self]
            have h2 : polys[a.val]'ha_orig = V₁ := by simp only [hai]; exact hPi
            rw [h1, h2, hImg_eq]
          · have hne_ia : i.val ≠ a.val := Ne.symm hai
            congr 1; dsimp [polys']; simp only [List.getElem_set, hne_ia, ↓reduceIte]
        have hImgB : plPolyImage (polys'[b.val]'b.isLt) = plPolyImage (polys[b.val]'hb_orig) := by
          by_cases hbi : b.val = i.val
          · have h1 : polys'[b.val]'b.isLt = V₂ := by
              dsimp [polys']; simp only [hbi, List.getElem_set_self]
            have h2 : polys[b.val]'hb_orig = V₁ := by simp only [hbi]; exact hPi
            rw [h1, h2, hImg_eq]
          · have hne_ib : i.val ≠ b.val := Ne.symm hbi
            congr 1; dsimp [polys']; simp only [List.getElem_set, hne_ib, ↓reduceIte]
        rwa [hImgA, hImgB]
    have hStep : ElementaryLinkStep polys polys' := by
      refine ⟨hEmb, hEmb', hlen_p.symm, i, ?_, ?_⟩
      · intro j hji
        have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        dsimp [polys']
        simp only [List.getElem_set, hne, ↓reduceIte]
      · dsimp only
        left
        refine ⟨v, vs, hPi, ?_⟩
        dsimp [polys', V₂]
        simp only [List.getElem_set_self]
    exact ⟨hEmb', hImg_eq, hStep⟩

  have hShift_block : ∀ (A : List R3) (polys : List (List R3)) (i : Fin polys.length) (B : List R3),
      IsEmbeddedPolygonalLink polys →
      polys[i.val]'i.isLt = A ++ B →
      IsEmbeddedPolygonalLink (polys.set i.val (B ++ A)) ∧
      plPolyImage (B ++ A) = plPolyImage (A ++ B) ∧
      PLLinkIsotopic polys (polys.set i.val (B ++ A)) := by
    intro A
    induction A with
    | nil =>
        intro polys i B hEmb hPi
        have hEq : polys.set i.val (B ++ []) = polys := by
          rw [List.append_nil]
          have hPi' : B = polys[i.val]'i.isLt := by simpa using hPi.symm
          rw [hPi', List.set_getElem_self]
        rw [hEq, List.append_nil, List.nil_append]
        exact ⟨hEmb, rfl, Relation.ReflTransGen.refl⟩
    | cons a as ih =>
        intro polys i B hEmb hPi
        have hPi_cons : polys[i.val]'i.isLt = a :: (as ++ B) := by simpa using hPi
        obtain ⟨hEmb₁, hImg₁, hStep₁⟩ := hShift_one polys i a (as ++ B) hEmb hPi_cons
        let polys₁ := polys.set i.val ((as ++ B) ++ [a])
        let i₁ : Fin polys₁.length := ⟨i.val, by simp [polys₁, i.isLt]⟩
        have hPi₁ : polys₁[i₁.val]'i₁.isLt = as ++ (B ++ [a]) := by
          dsimp [polys₁, i₁]
          simp only [List.getElem_set_self, List.append_assoc]
        obtain ⟨hEmb₂, hImg₂, hIso₂⟩ := ih polys₁ i₁ (B ++ [a]) hEmb₁ hPi₁
        have hSetEq : polys₁.set i₁.val ((B ++ [a]) ++ as) = polys.set i.val (B ++ (a :: as)) := by
          dsimp [polys₁, i₁]
          rw [List.set_set, List.append_assoc]
          rfl
        rw [hSetEq] at hEmb₂ hIso₂
        have hImg_tot : plPolyImage (B ++ (a :: as)) = plPolyImage ((a :: as) ++ B) := by
          have h1 : B ++ (a :: as) = (B ++ [a]) ++ as := by simp [List.append_assoc]
          have h2 : as ++ (B ++ [a]) = (as ++ B) ++ [a] := (List.append_assoc as B [a]).symm
          rw [h1, hImg₂, h2, hImg₁]
          rfl
        exact ⟨hEmb₂, hImg_tot,
          Relation.ReflTransGen.trans (Relation.ReflTransGen.single hStep₁) hIso₂⟩

  have hTail_step : ∀ (polys : List (List R3)) (i : Fin polys.length)
      (M : List R3) (U V W N : R3),
      IsEmbeddedPolygonalLink polys →
      1 ≤ M.length →
      polys[i.val]'i.isLt = M ++ [U, W] →
      inner ℝ N (W - U) = 0 →
      inner ℝ N (V - U) ≠ 0 →
      plPolyImage (M ++ [U, W]) ∩ convexHull ℝ ({U, V, W} : Set R3) = segment ℝ U W →
      (∀ j : Fin polys.length, j ≠ i →
        Disjoint (plPolyImage (polys[j.val]'j.isLt)) (convexHull ℝ ({U, V, W} : Set R3))) →
      IsEmbeddedPolygonalLink (polys.set i.val (M ++ [U, V, W])) ∧
      ElementaryLinkStep polys (polys.set i.val (M ++ [U, V, W])) := by
    intro polys i M U V W N hEmb hm_pos hPi hNWU hNVU hIntUW hDisjOth
    let P₁ : List R3 := M ++ [U, W]
    let P₂ : List R3 := M ++ [U, V, W]
    let m : ℕ := M.length
    have hSimp₁ : IsSimplePoly P₁ := by
      have hmem : P₁ ∈ polys := by
        dsimp [P₁]
        rw [← hPi]
        exact List.getElem_mem i.isLt
      exact hEmb.2.1 P₁ hmem
    have hlen₁_eq : P₁.length = m + 2 := by simp [P₁, m]
    have hlen₂_eq : P₂.length = m + 3 := by simp [P₂, m]
    have hlen₁ : 3 ≤ P₁.length := by omega
    have hlen₂ : 3 ≤ P₂.length := by omega
    have hP₁_get_lt : ∀ (k : ℕ) (hk : k < m), P₁[k]'(by omega) = M[k]'hk := by
      intro k hk; dsimp [P₁]; exact List.getElem_append_left hk
    have hP₂_get_lt : ∀ (k : ℕ) (hk : k < m), P₂[k]'(by omega) = M[k]'hk := by
      intro k hk; dsimp [P₂]; exact List.getElem_append_left hk
    have hP₁_m : P₁[m]'(by omega) = U := by
      dsimp [P₁]; rw [List.getElem_append_right (le_refl m)]; simp [m]
    have hP₁_m1 : P₁[m + 1]'(by omega) = W := by
      dsimp [P₁]; rw [List.getElem_append_right (by omega : m ≤ m + 1)]
      have hsub : m + 1 - M.length = 1 := by omega
      simp [hsub]
    have hP₂_m : P₂[m]'(by omega) = U := by
      dsimp [P₂]; rw [List.getElem_append_right (le_refl m)]; simp [m]
    have hP₂_m1 : P₂[m + 1]'(by omega) = V := by
      dsimp [P₂]; rw [List.getElem_append_right (by omega : m ≤ m + 1)]
      have hsub : m + 1 - M.length = 1 := by omega
      simp [hsub]
    have hP₂_m2 : P₂[m + 2]'(by omega) = W := by
      dsimp [P₂]; rw [List.getElem_append_right (by omega : m ≤ m + 2)]
      have hsub : m + 2 - M.length = 2 := by omega
      simp [hsub]
    have hUW_ne : U ≠ W := by
      intro hEq
      have hc1 : plCurve P₁ (m : ℝ) = U := (hCurve_vert P₁ hlen₁ m (by omega)).trans hP₁_m
      have hc2 : plCurve P₁ ((m + 1 : ℕ) : ℝ) = W :=
        (hCurve_vert P₁ hlen₁ (m + 1) (by omega)).trans hP₁_m1
      have hm_eq := hSimp₁.2 (m : ℝ) ⟨by positivity, by rw [hlen₁_eq]; exact_mod_cast (show m < m + 2 by omega)⟩
        ((m + 1 : ℕ) : ℝ) ⟨by positivity, by rw [hlen₁_eq]; exact_mod_cast (show m + 1 < m + 2 by omega)⟩
        (by rw [hc1, hc2, hEq])
      have : m = m + 1 := by exact_mod_cast hm_eq
      omega
    let oldP : ℝ → ℝ := fun u => if u < (m : ℝ) then u else u - 1
    have hold_prop : ∀ u ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ),
        (u < (m : ℝ) ∨ ((m + 2 : ℕ) : ℝ) ≤ u) →
        oldP u ∈ Set.Ico (0 : ℝ) ((m + 2 : ℕ) : ℝ) ∧
        oldP u ≠ (m : ℝ) ∧
        plCurve P₂ u = plCurve P₁ (oldP u) := by
      intro u ⟨hu0, hum3⟩ h_or
      rcases h_or with hu_lt | hu_ge
      · have hold_eq : oldP u = u := if_pos hu_lt
        rw [hold_eq]
        have hu_mem₂ : u ∈ Set.Ico (0 : ℝ) (P₂.length : ℝ) := ⟨hu0, by rw [hlen₂_eq]; linarith⟩
        obtain ⟨k, hk₂, α, hα0, hα1, rfl, hcur₂⟩ := hCurve_decomp P₂ hlen₂ u hu_mem₂
        have hk_lt_m : k < m := by
          by_contra hge
          have hkm : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hge)
          linarith
        refine ⟨⟨hu0, by push_cast; linarith⟩, ne_of_lt hu_lt, ?_⟩
        rw [hcur₂, hCurve_seg P₁ hlen₁ k (by omega) α hα0 hα1]
        have hv1 : P₂[k]'hk₂ = P₁[k]'(by omega) :=
          (hP₂_get_lt k hk_lt_m).trans (hP₁_get_lt k hk_lt_m).symm
        have hmod₂ : (k + 1) % P₂.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hmod₁ : (k + 1) % P₁.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hv2 : P₂[(k + 1) % P₂.length]'(Nat.mod_lt _ (by omega)) =
            P₁[(k + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) := by
          have ha : ∀ h_idx : (k + 1) % P₂.length < P₂.length,
              P₂[(k + 1) % P₂.length]'h_idx = P₂[k + 1]'(by omega) := by intro _; simp only [hmod₂]
          have hb : ∀ h_idx : (k + 1) % P₁.length < P₁.length,
              P₁[(k + 1) % P₁.length]'h_idx = P₁[k + 1]'(by omega) := by intro _; simp only [hmod₁]
          rw [ha, hb]
          by_cases hk1 : k + 1 < m
          · exact (hP₂_get_lt (k + 1) hk1).trans (hP₁_get_lt (k + 1) hk1).symm
          · have hk1_eq : k + 1 = m := by omega
            simp only [hk1_eq, hP₂_m, hP₁_m]
        rw [hv1, hv2]
      · have hu_nlt : ¬ (u < (m : ℝ)) := by push_cast at hu_ge; linarith
        have hold_eq : oldP u = u - 1 := if_neg hu_nlt
        rw [hold_eq]
        let α : ℝ := u - ((m + 2 : ℕ) : ℝ)
        have hα0 : 0 ≤ α := by dsimp [α]; linarith
        have hα1 : α < 1 := by dsimp [α]; push_cast at hum3 ⊢; linarith
        have hu_eq : u = ((m + 2 : ℕ) : ℝ) + α := by dsimp [α]; ring
        have hu1_eq : u - 1 = ((m + 1 : ℕ) : ℝ) + α := by dsimp [α]; push_cast; ring
        refine ⟨⟨by push_cast at hu_ge; linarith, by push_cast at hum3 ⊢; linarith⟩,
          by push_cast at hu_ge; linarith, ?_⟩
        rw [hu1_eq, hu_eq,
          hCurve_seg P₂ hlen₂ (m + 2) (by omega) α hα0 hα1,
          hCurve_seg P₁ hlen₁ (m + 1) (by omega) α hα0 hα1]
        have hmod₂ : (m + 2 + 1) % P₂.length = 0 := by rw [hlen₂_eq]; exact Nat.mod_self (m + 3)
        have hmod₁ : (m + 1 + 1) % P₁.length = 0 := by rw [hlen₁_eq]; exact Nat.mod_self (m + 2)
        have hv2 : P₂[(m + 2 + 1) % P₂.length]'(Nat.mod_lt _ (by omega)) =
            P₁[(m + 1 + 1) % P₁.length]'(Nat.mod_lt _ (by omega)) := by
          have ha : ∀ h_idx : (m + 2 + 1) % P₂.length < P₂.length,
              P₂[(m + 2 + 1) % P₂.length]'h_idx = P₂[0]'(by omega) := by intro _; simp only [hmod₂]
          have hb : ∀ h_idx : (m + 1 + 1) % P₁.length < P₁.length,
              P₁[(m + 1 + 1) % P₁.length]'h_idx = P₁[0]'(by omega) := by intro _; simp only [hmod₁]
          rw [ha, hb]
          exact (hP₂_get_lt 0 hm_pos).trans (hP₁_get_lt 0 hm_pos).symm
        rw [hP₂_m2, hP₁_m1, hv2]
    have hold_inj : ∀ u₁ u₂,
        (u₁ < (m : ℝ) ∨ ((m + 2 : ℕ) : ℝ) ≤ u₁) →
        (u₂ < (m : ℝ) ∨ ((m + 2 : ℕ) : ℝ) ≤ u₂) →
        oldP u₁ = oldP u₂ → u₁ = u₂ := by
      intro u₁ u₂ h1 h2 heq
      dsimp [oldP] at heq
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · rwa [if_pos h1a, if_pos h2a] at heq
      · rw [if_pos h1a, if_neg (by push_cast at h2b; linarith)] at heq
        push_cast at h2b; linarith
      · rw [if_neg (by push_cast at h1b; linarith), if_pos h2a] at heq
        push_cast at h1b; linarith
      · rw [if_neg (by push_cast at h1b; linarith), if_neg (by push_cast at h2b; linarith)] at heq
        linarith
    have hnew_prop : ∀ v ∈ Set.Ico (m : ℝ) ((m + 2 : ℕ) : ℝ),
        plCurve P₂ v ∈ convexHull ℝ ({U, V, W} : Set R3) ∧
        (inner ℝ N (plCurve P₂ v - U) = 0 → v = (m : ℝ) ∧ plCurve P₂ v = U) := by
      intro v ⟨hvm, hvm2⟩
      by_cases hv1 : v < ((m + 1 : ℕ) : ℝ)
      · let α : ℝ := v - (m : ℝ)
        have hα0 : 0 ≤ α := by dsimp [α]; linarith
        have hα1 : α < 1 := by dsimp [α]; push_cast at hv1; linarith
        have hv_eq : v = (m : ℝ) + α := by dsimp [α]; ring
        have hcur : plCurve P₂ v = (1 - α) • U + α • V := by
          rw [hv_eq, hCurve_seg P₂ hlen₂ m (by omega) α hα0 hα1]
          have hmod : (m + 1) % P₂.length = m + 1 := Nat.mod_eq_of_lt (by omega)
          have ha : ∀ h_idx : (m + 1) % P₂.length < P₂.length,
              P₂[(m + 1) % P₂.length]'h_idx = P₂[m + 1]'(by omega) := by intro _; simp only [hmod]
          rw [hP₂_m, ha, hP₂_m1]
        refine ⟨?_, ?_⟩
        · rw [hcur]
          have hseg : (1 - α) • U + α • V ∈ segment ℝ U V := by
            rw [segment_eq_image]
            exact ⟨α, ⟨hα0, le_of_lt hα1⟩, rfl⟩
          exact segment_subset_convexHull (by simp) (by simp) hseg
        · intro hin
          have hsub : plCurve P₂ v - U = α • (V - U) := by
            rw [hcur]
            ext c_i
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hsub, real_inner_smul_right] at hin
          have hα_zero : α = 0 := (mul_eq_zero.mp hin).resolve_right hNVU
          have hv_m : v = (m : ℝ) := by dsimp [α] at hα_zero; linarith
          exact ⟨hv_m, by rw [hcur, hα_zero]; simp⟩
      · let β : ℝ := v - ((m + 1 : ℕ) : ℝ)
        have hβ0 : 0 ≤ β := by dsimp [β]; linarith
        have hβ1 : β < 1 := by dsimp [β]; push_cast at hvm2 ⊢; linarith
        have hv_eq : v = ((m + 1 : ℕ) : ℝ) + β := by dsimp [β]; ring
        have hcur : plCurve P₂ v = (1 - β) • V + β • W := by
          rw [hv_eq, hCurve_seg P₂ hlen₂ (m + 1) (by omega) β hβ0 hβ1]
          have hmod : (m + 1 + 1) % P₂.length = m + 2 := Nat.mod_eq_of_lt (by omega)
          have ha : ∀ h_idx : (m + 1 + 1) % P₂.length < P₂.length,
              P₂[(m + 1 + 1) % P₂.length]'h_idx = P₂[m + 2]'(by omega) := by intro _; simp only [hmod]
          rw [hP₂_m1, ha, hP₂_m2]
        refine ⟨?_, ?_⟩
        · rw [hcur]
          have hseg : (1 - β) • V + β • W ∈ segment ℝ V W := by
            rw [segment_eq_image]
            exact ⟨β, ⟨hβ0, le_of_lt hβ1⟩, rfl⟩
          exact segment_subset_convexHull (by simp) (by simp) hseg
        · intro hin
          have hsub : plCurve P₂ v - U = (1 - β) • (V - U) + β • (W - U) := by
            rw [hcur]
            ext c_i
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            hNWU, mul_zero, add_zero] at hin
          have h1β : 1 - β = 0 := (mul_eq_zero.mp hin).resolve_right hNVU
          linarith
    have hnew_inj : ∀ v₁ ∈ Set.Ico (m : ℝ) ((m + 2 : ℕ) : ℝ),
        ∀ v₂ ∈ Set.Ico (m : ℝ) ((m + 2 : ℕ) : ℝ),
        plCurve P₂ v₁ = plCurve P₂ v₂ → v₁ = v₂ := by
      intro v₁ ⟨h1a, h1b⟩ v₂ ⟨h2a, h2b⟩ heq
      have hexp1 : ∀ v ∈ Set.Ico (m : ℝ) ((m + 1 : ℕ) : ℝ),
          plCurve P₂ v = (1 - (v - (m : ℝ))) • U + (v - (m : ℝ)) • V ∧
          inner ℝ N (plCurve P₂ v - U) = (v - (m : ℝ)) * inner ℝ N (V - U) := by
        intro v ⟨ha, hb⟩
        let α := v - (m : ℝ)
        have hα0 : 0 ≤ α := by dsimp [α]; linarith
        have hα1 : α < 1 := by dsimp [α]; push_cast at hb; linarith
        have hv_eq : v = (m : ℝ) + α := by dsimp [α]; ring
        have hcur : plCurve P₂ v = (1 - α) • U + α • V := by
          rw [hv_eq, hCurve_seg P₂ hlen₂ m (by omega) α hα0 hα1]
          have hmod : (m + 1) % P₂.length = m + 1 := Nat.mod_eq_of_lt (by omega)
          have hidx : ∀ h_i : (m + 1) % P₂.length < P₂.length,
              P₂[(m + 1) % P₂.length]'h_i = P₂[m + 1]'(by omega) := by intro _; simp only [hmod]
          rw [hP₂_m, hidx, hP₂_m1]
        refine ⟨hcur, ?_⟩
        have hsub : plCurve P₂ v - U = α • (V - U) := by
          rw [hcur]
          ext c_i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hsub, real_inner_smul_right]
      have hexp2 : ∀ v ∈ Set.Ico ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ),
          plCurve P₂ v = (1 - (v - ((m + 1 : ℕ) : ℝ))) • V + (v - ((m + 1 : ℕ) : ℝ)) • W ∧
          inner ℝ N (plCurve P₂ v - U) =
            (1 - (v - ((m + 1 : ℕ) : ℝ))) * inner ℝ N (V - U) := by
        intro v ⟨ha, hb⟩
        let β := v - ((m + 1 : ℕ) : ℝ)
        have hβ0 : 0 ≤ β := by dsimp [β]; linarith
        have hβ1 : β < 1 := by dsimp [β]; push_cast at hb ⊢; linarith
        have hv_eq : v = ((m + 1 : ℕ) : ℝ) + β := by dsimp [β]; ring
        have hcur : plCurve P₂ v = (1 - β) • V + β • W := by
          rw [hv_eq, hCurve_seg P₂ hlen₂ (m + 1) (by omega) β hβ0 hβ1]
          have hmod : (m + 1 + 1) % P₂.length = m + 2 := Nat.mod_eq_of_lt (by omega)
          have hidx : ∀ h_i : (m + 1 + 1) % P₂.length < P₂.length,
              P₂[(m + 1 + 1) % P₂.length]'h_i = P₂[m + 2]'(by omega) := by intro _; simp only [hmod]
          rw [hP₂_m1, hidx, hP₂_m2]
        refine ⟨hcur, ?_⟩
        have hsub : plCurve P₂ v - U = (1 - β) • (V - U) + β • (W - U) := by
          rw [hcur]
          ext c_i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hNWU, mul_zero, add_zero]
      have hin_eq : inner ℝ N (plCurve P₂ v₁ - U) = inner ℝ N (plCurve P₂ v₂ - U) := by rw [heq]
      by_cases hv₁_lt : v₁ < ((m + 1 : ℕ) : ℝ) <;> by_cases hv₂_lt : v₂ < ((m + 1 : ℕ) : ℝ)
      · obtain ⟨_, hi1⟩ := hexp1 v₁ ⟨h1a, hv₁_lt⟩
        obtain ⟨_, hi2⟩ := hexp1 v₂ ⟨h2a, hv₂_lt⟩
        rw [hi1, hi2] at hin_eq
        have := mul_right_cancel₀ hNVU hin_eq
        linarith
      · obtain ⟨hc1, hi1⟩ := hexp1 v₁ ⟨h1a, hv₁_lt⟩
        obtain ⟨hc2, hi2⟩ := hexp2 v₂ ⟨le_of_not_gt hv₂_lt, h2b⟩
        rw [hi1, hi2] at hin_eq
        have hrel := mul_right_cancel₀ hNVU hin_eq
        let β := v₂ - ((m + 1 : ℕ) : ℝ)
        have hα_eq : v₁ - (m : ℝ) = 1 - β := hrel
        rw [hc1, hc2, hα_eq] at heq
        have hUW_smul : β • (W - U) = 0 := by
          have h0 : (1 - (1 - β)) • U + (1 - β) • V - ((1 - β) • V + β • W) = 0 :=
            sub_eq_zero.mpr heq
          have h1 : (1 - (1 - β)) • U + (1 - β) • V - ((1 - β) • V + β • W) = -(β • (W - U)) := by
            ext c_i
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [h1, neg_eq_zero] at h0
          exact h0
        have hβ0 : β = 0 := (smul_eq_zero.mp hUW_smul).resolve_right (sub_ne_zero.mpr hUW_ne.symm)
        have : v₁ - (m : ℝ) = 1 := by linarith
        push_cast at hv₁_lt
        linarith
      · obtain ⟨hc2, hi2⟩ := hexp1 v₂ ⟨h2a, hv₂_lt⟩
        obtain ⟨hc1, hi1⟩ := hexp2 v₁ ⟨le_of_not_gt hv₁_lt, h1b⟩
        rw [hi1, hi2] at hin_eq
        have hrel := mul_right_cancel₀ hNVU hin_eq
        let β := v₁ - ((m + 1 : ℕ) : ℝ)
        have hα_eq : v₂ - (m : ℝ) = 1 - β := hrel.symm
        rw [hc1, hc2, hα_eq] at heq
        have hUW_smul : β • (W - U) = 0 := by
          have h0 : (1 - β) • V + β • W - ((1 - (1 - β)) • U + (1 - β) • V) = 0 :=
            sub_eq_zero.mpr heq
          have h1 : (1 - β) • V + β • W - ((1 - (1 - β)) • U + (1 - β) • V) = β • (W - U) := by
            ext c_i
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rwa [h1] at h0
        have hβ0 : β = 0 := (smul_eq_zero.mp hUW_smul).resolve_right (sub_ne_zero.mpr hUW_ne.symm)
        have : v₂ - (m : ℝ) = 1 := by linarith
        push_cast at hv₂_lt
        linarith
      · obtain ⟨_, hi1⟩ := hexp2 v₁ ⟨le_of_not_gt hv₁_lt, h1b⟩
        obtain ⟨_, hi2⟩ := hexp2 v₂ ⟨le_of_not_gt hv₂_lt, h2b⟩
        rw [hi1, hi2] at hin_eq
        have := mul_right_cancel₀ hNVU hin_eq
        linarith
    have hCross_disj : ∀ u ∈ Set.Ico (0 : ℝ) ((m + 3 : ℕ) : ℝ),
        (u < (m : ℝ) ∨ ((m + 2 : ℕ) : ℝ) ≤ u) →
        ∀ v ∈ Set.Ico (m : ℝ) ((m + 2 : ℕ) : ℝ),
        plCurve P₂ u ≠ plCurve P₂ v := by
      intro u hu hu_old v hv heq
      obtain ⟨hold_mem, hold_ne_m, hold_cur⟩ := hold_prop u hu hu_old
      obtain ⟨hv_hull, hv_zero⟩ := hnew_prop v hv
      have hx_in₁ : plCurve P₂ v ∈ plPolyImage P₁ := by
        rw [← heq, hold_cur]
        exact ⟨oldP u, by rwa [hlen₁_eq], rfl⟩
      have hx_seg : plCurve P₂ v ∈ segment ℝ U W := by
        have hx_inter : plCurve P₂ v ∈ plPolyImage P₁ ∩ convexHull ℝ ({U, V, W} : Set R3) :=
          ⟨hx_in₁, hv_hull⟩
        rwa [hIntUW] at hx_inter
      rw [segment_eq_image] at hx_seg
      rcases hx_seg with ⟨θ, _, hθ_eq⟩
      have hin0 : inner ℝ N (plCurve P₂ v - U) = 0 := by
        have hsub : plCurve P₂ v - U = θ • (W - U) := by
          rw [← hθ_eq]
          ext c_i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hsub, real_inner_smul_right, hNWU, mul_zero]
      obtain ⟨_, hv_eq_U⟩ := hv_zero hin0
      have hcur_m : plCurve P₁ (m : ℝ) = U :=
        (hCurve_vert P₁ hlen₁ m (by omega)).trans hP₁_m
      have hold_cur_eq : plCurve P₁ (oldP u) = plCurve P₁ (m : ℝ) := by
        rw [← hold_cur, heq, hv_eq_U, hcur_m]
      have hm_mem : (m : ℝ) ∈ Set.Ico (0 : ℝ) (P₁.length : ℝ) :=
        ⟨by positivity, by rw [hlen₁_eq]; exact_mod_cast (show m < m + 2 by omega)⟩
      exact hold_ne_m (hSimp₁.2 (oldP u) (by rwa [hlen₁_eq]) (m : ℝ) hm_mem hold_cur_eq)
    have hSimp₂ : IsSimplePoly P₂ := by
      refine ⟨hlen₂, ?_⟩
      intro s hs t ht heq
      rw [hlen₂_eq] at hs ht
      have hs_cases : (s < (m : ℝ) ∨ ((m + 2 : ℕ) : ℝ) ≤ s) ∨ s ∈ Set.Ico (m : ℝ) ((m + 2 : ℕ) : ℝ) := by
        by_cases h1 : s < (m : ℝ)
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : s < ((m + 2 : ℕ) : ℝ)
          · exact Or.inr ⟨le_of_not_gt h1, h2⟩
          · exact Or.inl (Or.inr (le_of_not_gt h2))
      have ht_cases : (t < (m : ℝ) ∨ ((m + 2 : ℕ) : ℝ) ≤ t) ∨ t ∈ Set.Ico (m : ℝ) ((m + 2 : ℕ) : ℝ) := by
        by_cases h1 : t < (m : ℝ)
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : t < ((m + 2 : ℕ) : ℝ)
          · exact Or.inr ⟨le_of_not_gt h1, h2⟩
          · exact Or.inl (Or.inr (le_of_not_gt h2))
      rcases hs_cases with hs_old | hs_new <;> rcases ht_cases with ht_old | ht_new
      · obtain ⟨hs_m, _, hs_c⟩ := hold_prop s hs hs_old
        obtain ⟨ht_m, _, ht_c⟩ := hold_prop t ht ht_old
        rw [hs_c, ht_c] at heq
        have hold_eq := hSimp₁.2 (oldP s) (by rwa [hlen₁_eq]) (oldP t) (by rwa [hlen₁_eq]) heq
        exact hold_inj s t hs_old ht_old hold_eq
      · exact False.elim (hCross_disj s hs hs_old t ht_new heq)
      · exact False.elim (hCross_disj t ht ht_old s hs_new heq.symm)
      · exact hnew_inj s hs_new t ht_new heq
    have hImg₂_sub : plPolyImage P₂ ⊆ plPolyImage P₁ ∪ convexHull ℝ ({U, V, W} : Set R3) := by
      rintro x ⟨u, hu, rfl⟩
      rw [hlen₂_eq] at hu
      by_cases hu_old : u < (m : ℝ) ∨ ((m + 2 : ℕ) : ℝ) ≤ u
      · obtain ⟨hold_m, _, hold_c⟩ := hold_prop u hu hu_old
        left
        rw [hold_c]
        exact ⟨oldP u, by rwa [hlen₁_eq], rfl⟩
      · push_neg at hu_old
        right
        exact (hnew_prop u ⟨hu_old.1, hu_old.2⟩).1
    let polys' := polys.set i.val P₂
    have hlen_p : polys'.length = polys.length := List.length_set
    have hEmb' : IsEmbeddedPolygonalLink polys' := by
      refine ⟨by rw [hlen_p]; exact hEmb.1, ?_, ?_⟩
      · intro P hP
        rw [List.mem_iff_getElem] at hP
        rcases hP with ⟨k, hk, rfl⟩
        by_cases hki : k = i.val
        · subst hki; simpa [polys', List.getElem_set_self] using hSimp₂
        · have hk_orig : k < polys.length := hlen_p ▸ hk
          have hne_ik : i.val ≠ k := Ne.symm hki
          have hget : polys'[k]'hk = polys[k]'hk_orig := by
            dsimp [polys']; simp only [List.getElem_set, hne_ik, ↓reduceIte]
          rw [hget]
          exact hEmb.2.1 _ (List.getElem_mem hk_orig)
      · intro a b hab
        have ha_orig : a.val < polys.length := hlen_p ▸ a.isLt
        have hb_orig : b.val < polys.length := hlen_p ▸ b.isLt
        have hab_orig : (⟨a.val, ha_orig⟩ : Fin polys.length) ≠ ⟨b.val, hb_orig⟩ := by
          intro h; exact hab (Fin.ext (congrArg (fun x : Fin polys.length => x.val) h))
        by_cases hai : a.val = i.val
        · have hbi : b.val ≠ i.val := by
            intro h; exact hab (Fin.ext (hai.trans h.symm))
          have hne_ib : i.val ≠ b.val := Ne.symm hbi
          have hgetA : polys'[a.val]'a.isLt = P₂ := by
            dsimp [polys']; simp only [hai, List.getElem_set_self]
          have hgetB : polys'[b.val]'b.isLt = polys[b.val]'hb_orig := by
            dsimp [polys']; simp only [List.getElem_set, hne_ib, ↓reduceIte]
          rw [hgetA, hgetB]
          apply Disjoint.mono_left hImg₂_sub
          apply Disjoint.union_left
          · have hdisj := hEmb.2.2 i ⟨b.val, hb_orig⟩
              (fun h => hbi (congrArg (fun x : Fin polys.length => x.val) h).symm)
            rwa [hPi] at hdisj
          · exact (hDisjOth ⟨b.val, hb_orig⟩
              (fun h => hbi (congrArg (fun x : Fin polys.length => x.val) h))).symm
        · have hne_ia : i.val ≠ a.val := Ne.symm hai
          by_cases hbi : b.val = i.val
          · have hgetB : polys'[b.val]'b.isLt = P₂ := by
              dsimp [polys']; simp only [hbi, List.getElem_set_self]
            have hgetA : polys'[a.val]'a.isLt = polys[a.val]'ha_orig := by
              dsimp [polys']; simp only [List.getElem_set, hne_ia, ↓reduceIte]
            rw [hgetA, hgetB]
            apply Disjoint.symm
            apply Disjoint.mono_left hImg₂_sub
            apply Disjoint.union_left
            · have hdisj := hEmb.2.2 i ⟨a.val, ha_orig⟩
                (fun h => hai (congrArg (fun x : Fin polys.length => x.val) h).symm)
              rwa [hPi] at hdisj
            · exact (hDisjOth ⟨a.val, ha_orig⟩
                (fun h => hai (congrArg (fun x : Fin polys.length => x.val) h))).symm
          · have hne_ib : i.val ≠ b.val := Ne.symm hbi
            have hgetA : polys'[a.val]'a.isLt = polys[a.val]'ha_orig := by
              dsimp [polys']; simp only [List.getElem_set, hne_ia, ↓reduceIte]
            have hgetB : polys'[b.val]'b.isLt = polys[b.val]'hb_orig := by
              dsimp [polys']; simp only [List.getElem_set, hne_ib, ↓reduceIte]
            rw [hgetA, hgetB]
            exact hEmb.2.2 ⟨a.val, ha_orig⟩ ⟨b.val, hb_orig⟩ hab_orig
    have hStep : ElementaryLinkStep polys polys' := by
      refine ⟨hEmb, hEmb', hlen_p.symm, i, ?_, ?_⟩
      · intro j hji
        have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        dsimp [polys']
        simp only [List.getElem_set, hne, ↓reduceIte]
      · dsimp only
        right; right; left
        refine ⟨M, U, V, W, [], ?_, ?_, ?_, hDisjOth⟩
        · simpa [P₁] using hPi
        · dsimp [polys', P₂]; simp [List.getElem_set_self]
        · rwa [hPi]
    exact ⟨hEmb', hStep⟩

  
  
  
  unfold LegCurlGadgetSpec
  intro P_lo P_hi δ h_xy hδ
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt : δ < 1 / 8 := hδ.2
  dsimp only
  set G := legCurlGadget P_lo P_hi δ with hG_def
  set d_xy := projXY P_hi - projXY P_lo with hd_xy_def
  set mid_xy := (1 / 2 : ℝ) • projXY P_lo + (1 / 2 : ℝ) • projXY P_hi with hmid_xy_def
  set cr_pt := (mid_xy.1 - (2 * δ / 3) * d_xy.2, mid_xy.2 + (2 * δ / 3) * d_xy.1) with hcr_pt_def

  let dx : ℝ := P_hi 0 - P_lo 0
  let dy : ℝ := P_hi 1 - P_lo 1
  let dz : ℝ := P_hi 2 - P_lo 2
  let D_xy : ℝ := dx ^ 2 + dy ^ 2

  have hD_pos : 0 < D_xy := by
    by_contra hle
    push_neg at hle
    have hdx0 : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    have hdy0 : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    apply h_xy
    ext <;> simp only [projXY] <;> dsimp [dx, dy] at hdx0 hdy0 <;> linarith

  have h_diff_ne : P_hi ≠ P_lo := fun heq => h_xy (congrArg projXY heq)
  have h_len_pos : 0 < ‖P_hi - P_lo‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h_diff_ne)

  let e_n : R3 := BraidClosure.mkR3 (-dy) dx 0
  let e_z : R3 := BraidClosure.mkR3 0 0 1
  let Phi_g : ℝ → ℝ → ℝ → R3 := fun u v w =>
    ((1 - u) / 2) • P_lo + ((1 + u) / 2) • P_hi + v • e_n + w • e_z
  let u_g : ℕ → ℝ := fun m =>
    match m with
    | 0 => -1 | 1 => -2 * δ | 2 => δ | 3 => 0 | 4 => -δ | 5 => 2 * δ | _ => 1
  let v_g : ℕ → ℝ := fun m =>
    match m with
    | 2 => δ | 3 => 2 * δ | 4 => δ | _ => 0
  let w_g : ℕ → ℝ := fun m =>
    match m with
    | 1 => -δ | 2 => -δ | 4 => δ | 5 => δ | _ => 0
  let phi_xy : ℝ → ℝ → ℝ × ℝ := fun u v =>
    ((P_lo 0 + P_hi 0) / 2 + (u / 2) * dx - v * dy,
     (P_lo 1 + P_hi 1) / 2 + (u / 2) * dy + v * dx)

  have h_mk0 : ∀ (x y z : ℝ), (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have h_mk1 : ∀ (x y z : ℝ), (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have h_mk2 : ∀ (x y z : ℝ), (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl

  have h_mkR3 : ∀ (x y z : ℝ),
      (BraidClosure.mkR3 x y z) 0 = x ∧
      (BraidClosure.mkR3 x y z) 1 = y ∧
      (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z
    exact ⟨rfl, rfl, rfl⟩

  have hPhi_coords : ∀ (u v w : ℝ),
      (Phi_g u v w) 0 = (P_lo 0 + P_hi 0) / 2 + (u / 2) * dx - v * dy ∧
      (Phi_g u v w) 1 = (P_lo 1 + P_hi 1) / 2 + (u / 2) * dy + v * dx ∧
      (Phi_g u v w) 2 = (P_lo 2 + P_hi 2) / 2 + (u / 2) * dz + w := by
    intro u v w
    dsimp only [Phi_g, e_n, e_z, dx, dy, dz]
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h_mk0, h_mk1, h_mk2]
      ring

  have hPhi_xy : ∀ (u v w : ℝ), projXY (Phi_g u v w) = phi_xy u v := by
    intro u v w
    ext
    · exact (hPhi_coords u v w).1
    · exact (hPhi_coords u v w).2.1

  have hPhi_z : ∀ (u v w : ℝ), projZ (Phi_g u v w) = (P_lo 2 + P_hi 2) / 2 + (u / 2) * dz + w := by
    intro u v w
    exact (hPhi_coords u v w).2.2

  have hG_eq_Phi : ∀ m < 7, G.getD m 0 = Phi_g (u_g m) (v_g m) (w_g m) := by
    intro m hm
    interval_cases m <;>
    · ext idx
      simp only [G, legCurlGadget, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Phi_g, u_g, v_g, w_g, e_z,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [e_n, dx, dy, projXY]
      try ring

  have hG_xy : ∀ m < 7, projXY (G.getD m 0) = phi_xy (u_g m) (v_g m) := by
    intro m hm
    rw [hG_eq_Phi m hm, hPhi_xy]

  have h_phi_inj : ∀ u₁ v₁ u₂ v₂, phi_xy u₁ v₁ = phi_xy u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ heq
    rcases Prod.mk.inj heq with ⟨hx, hy⟩
    dsimp [phi_xy] at hx hy
    have h1 : ((u₁ - u₂) / 2) * dx - (v₁ - v₂) * dy = 0 := by linarith
    have h2 : ((u₁ - u₂) / 2) * dy + (v₁ - v₂) * dx = 0 := by linarith
    have huD : ((u₁ - u₂) / 2) * D_xy = 0 := by
      dsimp [D_xy]
      calc ((u₁ - u₂) / 2) * (dx ^ 2 + dy ^ 2)
          = dx * (((u₁ - u₂) / 2) * dx - (v₁ - v₂) * dy) +
            dy * (((u₁ - u₂) / 2) * dy + (v₁ - v₂) * dx) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hvD : (v₁ - v₂) * D_xy = 0 := by
      dsimp [D_xy]
      calc (v₁ - v₂) * (dx ^ 2 + dy ^ 2)
          = -dy * (((u₁ - u₂) / 2) * dx - (v₁ - v₂) * dy) +
            dx * (((u₁ - u₂) / 2) * dy + (v₁ - v₂) * dx) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hu0 : (u₁ - u₂) / 2 = 0 := (mul_eq_zero.mp huD).resolve_right (ne_of_gt hD_pos)
    have hv0 : v₁ - v₂ = 0 := (mul_eq_zero.mp hvD).resolve_right (ne_of_gt hD_pos)
    exact ⟨by linarith, by linarith⟩

  have h_phi_aff : ∀ s u₁ v₁ u₂ v₂,
      (1 - s) • phi_xy u₁ v₁ + s • phi_xy u₂ v₂ =
        phi_xy ((1 - s) * u₁ + s * u₂) ((1 - s) * v₁ + s * v₂) := by
    intro s u₁ v₁ u₂ v₂
    ext <;> dsimp [phi_xy] <;> ring

  have hC1 : G.length = 7 := rfl
  have hC2 : G.getD 0 0 = P_lo := rfl
  have hC3 : G.getD 6 0 = P_hi := rfl

  have hC4 : projXY (G.getD 1 0) =
      ((1 + 2 * δ) / 2) • projXY P_lo + ((1 - 2 * δ) / 2) • projXY P_hi := by
    rw [hG_xy 1 (by omega)]
    ext <;> simp only [phi_xy, u_g, v_g, projXY, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dx, dy] <;> ring

  have hC5 : projXY (G.getD 5 0) =
      ((1 - 2 * δ) / 2) • projXY P_lo + ((1 + 2 * δ) / 2) • projXY P_hi := by
    rw [hG_xy 5 (by omega)]
    ext <;> simp only [phi_xy, u_g, v_g, projXY, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dx, dy] <;> ring

  have hNorm_ez : ‖e_z‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [e_z, (h_mkR3 0 0 1).1, (h_mkR3 0 0 1).2.1, (h_mkR3 0 0 1).2.2,
      Real.norm_eq_abs, sq_abs]
    norm_num

  have hNorm_en : ‖e_n‖ ≤ ‖P_hi - P_lo‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    apply Real.sqrt_le_sqrt
    simp only [e_n, (h_mkR3 (-dy) dx 0).1, (h_mkR3 (-dy) dx 0).2.1, (h_mkR3 (-dy) dx 0).2.2,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    dsimp [dx, dy]
    nlinarith [sq_nonneg (P_hi 2 - P_lo 2)]

  have hC6 : ∀ m : ℕ, 1 ≤ m → m ≤ 5 →
      dist (projXY (G.getD m 0)) mid_xy ≤ 3 * δ * dist (projXY P_hi) (projXY P_lo) ∧
      ‖G.getD m 0 - ((1 / 2 : ℝ) • P_lo + (1 / 2 : ℝ) • P_hi)‖ ≤
        3 * δ * (‖P_hi - P_lo‖ + 1) := by
    intro m hm1 hm5
    have hm7 : m < 7 := by omega
    have hcoeff : |u_g m / 2| + |v_g m| ≤ 3 * δ ∧ |w_g m| ≤ 3 * δ := by
      interval_cases m <;> simp only [u_g, v_g, w_g]
      · refine ⟨?_, ?_⟩
        · rw [show -2 * δ / 2 = -δ by ring, abs_neg, abs_of_pos hδ_pos, abs_zero]; linarith
        · rw [abs_neg, abs_of_pos hδ_pos]; linarith
      · refine ⟨?_, ?_⟩
        · rw [abs_of_pos (by linarith : 0 < δ / 2), abs_of_pos hδ_pos]; linarith
        · rw [abs_neg, abs_of_pos hδ_pos]; linarith
      · refine ⟨?_, ?_⟩
        · rw [zero_div, abs_zero, abs_of_pos (by linarith : 0 < 2 * δ)]; linarith
        · rw [abs_zero]; linarith
      · refine ⟨?_, ?_⟩
        · rw [show -δ / 2 = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith : 0 < δ / 2),
            abs_of_pos hδ_pos]; linarith
        · rw [abs_of_pos hδ_pos]; linarith
      · refine ⟨?_, ?_⟩
        · rw [show 2 * δ / 2 = δ by ring, abs_of_pos hδ_pos, abs_zero]; linarith
        · rw [abs_of_pos hδ_pos]; linarith
    constructor
    · rw [hG_xy m hm7, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
        Real.dist_eq, Real.dist_eq]
      set M₂ : ℝ := max |P_hi 0 - P_lo 0| |P_hi 1 - P_lo 1|
      have hdx_le : |dx| ≤ M₂ := le_max_left _ _
      have hdy_le : |dy| ≤ M₂ := le_max_right _ _
      have hM₂_nonneg : 0 ≤ M₂ := le_trans (abs_nonneg _) hdx_le
      have hmid1 : mid_xy.1 = (P_lo 0 + P_hi 0) / 2 := by
        simp [mid_xy, projXY]; ring
      have hmid2 : mid_xy.2 = (P_lo 1 + P_hi 1) / 2 := by
        simp [mid_xy, projXY]; ring
      apply max_le
      · rw [hmid1]
        dsimp [phi_xy]
        rw [show (P_lo 0 + P_hi 0) / 2 + u_g m / 2 * dx - v_g m * dy - (P_lo 0 + P_hi 0) / 2 =
            (u_g m / 2) * dx + (-v_g m) * dy by ring]
        calc |(u_g m / 2) * dx + (-v_g m) * dy|
            ≤ |(u_g m / 2) * dx| + |(-v_g m) * dy| := abs_add_le _ _
          _ = |u_g m / 2| * |dx| + |v_g m| * |dy| := by rw [abs_mul, abs_mul, abs_neg]
          _ ≤ |u_g m / 2| * M₂ + |v_g m| * M₂ :=
              add_le_add (mul_le_mul_of_nonneg_left hdx_le (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hdy_le (abs_nonneg _))
          _ = (|u_g m / 2| + |v_g m|) * M₂ := by ring
          _ ≤ (3 * δ) * M₂ := mul_le_mul_of_nonneg_right hcoeff.1 hM₂_nonneg
      · rw [hmid2]
        dsimp [phi_xy]
        rw [show (P_lo 1 + P_hi 1) / 2 + u_g m / 2 * dy + v_g m * dx - (P_lo 1 + P_hi 1) / 2 =
            (u_g m / 2) * dy + v_g m * dx by ring]
        calc |(u_g m / 2) * dy + v_g m * dx|
            ≤ |(u_g m / 2) * dy| + |v_g m * dx| := abs_add_le _ _
          _ = |u_g m / 2| * |dy| + |v_g m| * |dx| := by rw [abs_mul, abs_mul]
          _ ≤ |u_g m / 2| * M₂ + |v_g m| * M₂ :=
              add_le_add (mul_le_mul_of_nonneg_left hdy_le (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hdx_le (abs_nonneg _))
          _ = (|u_g m / 2| + |v_g m|) * M₂ := by ring
          _ ≤ (3 * δ) * M₂ := mul_le_mul_of_nonneg_right hcoeff.1 hM₂_nonneg
    · rw [hG_eq_Phi m hm7]
      have hdiff_eq : Phi_g (u_g m) (v_g m) (w_g m) - ((1 / 2 : ℝ) • P_lo + (1 / 2 : ℝ) • P_hi) =
          (u_g m / 2) • (P_hi - P_lo) + v_g m • e_n + w_g m • e_z := by
        ext idx
        simp only [Phi_g, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hdiff_eq]
      calc ‖(u_g m / 2) • (P_hi - P_lo) + v_g m • e_n + w_g m • e_z‖
          ≤ ‖(u_g m / 2) • (P_hi - P_lo) + v_g m • e_n‖ + ‖w_g m • e_z‖ := norm_add_le _ _
        _ ≤ ‖(u_g m / 2) • (P_hi - P_lo)‖ + ‖v_g m • e_n‖ + ‖w_g m • e_z‖ := by
            linarith [norm_add_le ((u_g m / 2) • (P_hi - P_lo)) (v_g m • e_n)]
        _ = |u_g m / 2| * ‖P_hi - P_lo‖ + |v_g m| * ‖e_n‖ + |w_g m| * ‖e_z‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ |u_g m / 2| * ‖P_hi - P_lo‖ + |v_g m| * ‖P_hi - P_lo‖ + |w_g m| * 1 := by
            rw [hNorm_ez]
            linarith [mul_le_mul_of_nonneg_left hNorm_en (abs_nonneg (v_g m))]
        _ = (|u_g m / 2| + |v_g m|) * ‖P_hi - P_lo‖ + |w_g m| := by ring
        _ ≤ (3 * δ) * ‖P_hi - P_lo‖ + 3 * δ :=
            add_le_add (mul_le_mul_of_nonneg_right hcoeff.1 (norm_nonneg _)) hcoeff.2
        _ = 3 * δ * (‖P_hi - P_lo‖ + 1) := by ring

  have hC7 : ∀ m₁ < 7, ∀ m₂ < 7, projXY (G.getD m₁ 0) = projXY (G.getD m₂ 0) → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [hG_xy m₁ hm₁, hG_xy m₂ hm₂] at heq
    obtain ⟨hu, _⟩ := h_phi_inj _ _ _ _ heq
    interval_cases m₁ <;> interval_cases m₂ <;> simp only [u_g] at hu <;> (try rfl) <;> linarith

  have hC8 : ∀ m < 7, ∀ k < 6, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      projXY (G.getD m 0) = (1 - s) • projXY (G.getD k 0) + s • projXY (G.getD (k + 1) 0) →
      (m = k ∧ s = 0) ∨ (m = k + 1 ∧ s = 1) := by
    intro m hm k hk s ⟨hs0, hs1⟩ heq
    rw [hG_xy m hm, hG_xy k (by omega), hG_xy (k + 1) (by omega), h_phi_aff] at heq
    obtain ⟨hu, hv⟩ := h_phi_inj _ _ _ _ heq
    interval_cases k <;> interval_cases m <;> norm_num [u_g, v_g] at hu hv
    · left; exact ⟨rfl, by nlinarith⟩
    · right; exact ⟨rfl, by nlinarith⟩
    · linarith
    · linarith
    · linarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · left; exact ⟨rfl, by nlinarith⟩
    · right; exact ⟨rfl, by nlinarith⟩
    · exfalso; rcases hv with hv | hv <;> linarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · left; exact ⟨rfl, by nlinarith⟩
    · right; exact ⟨rfl, by nlinarith⟩
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · left; exact ⟨rfl, by nlinarith⟩
    · right; exact ⟨rfl, by nlinarith⟩
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; rcases hv with hv | hv <;> linarith
    · left; exact ⟨rfl, by nlinarith⟩
    · right; exact ⟨rfl, by nlinarith⟩
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · linarith
    · linarith
    · linarith
    · left; exact ⟨rfl, by nlinarith⟩
    · right; exact ⟨rfl, by nlinarith⟩

  have hC9 : ∀ k₁ < 6, ∀ k₂ < 6, ∀ s₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ s₂ ∈ Set.Ioo (0 : ℝ) 1,
      (k₁, s₁) ≠ (k₂, s₂) →
      (1 - s₁) • projXY (G.getD k₁ 0) + s₁ • projXY (G.getD (k₁ + 1) 0) =
        (1 - s₂) • projXY (G.getD k₂ 0) + s₂ • projXY (G.getD (k₂ + 1) 0) →
      (k₁ = 1 ∧ k₂ = 4 ∧ s₁ = 2 / 3 ∧ s₂ = 1 / 3) ∨
      (k₁ = 4 ∧ k₂ = 1 ∧ s₁ = 1 / 3 ∧ s₂ = 2 / 3) := by
    intro k₁ hk₁ k₂ hk₂ s₁ ⟨hs₁0, hs₁1⟩ s₂ ⟨hs₂0, hs₂1⟩ hne heq
    rw [hG_xy k₁ (by omega), hG_xy (k₁ + 1) (by omega),
        hG_xy k₂ (by omega), hG_xy (k₂ + 1) (by omega), h_phi_aff, h_phi_aff] at heq
    obtain ⟨hu, hv⟩ := h_phi_inj _ _ _ _ heq
    interval_cases k₁ <;> interval_cases k₂ <;> norm_num [u_g, v_g] at hu hv
    · exfalso; apply hne; congr 1; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; apply hne; congr 1; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · left
      have h_id : (-((1 - s₁) * (2 * δ)) + s₁ * δ) - (-((1 - s₂) * δ) + s₂ * (2 * δ)) =
          (3 * s₁ - 3 * s₂ - 1) * δ := by ring
      have h_fac : (3 * s₁ - 3 * s₂ - 1) * δ = 0 := by linarith [hu, h_id]
      rcases mul_eq_zero.mp h_fac with h_lin | hδ0
      · rcases hv with hv | hδ0
        · exact ⟨rfl, rfl, by linarith, by linarith⟩
        · exfalso; linarith
      · exfalso; linarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; apply hne; congr 1; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; apply hne; congr 1; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · right
      have h_id : (-((1 - s₁) * δ) + s₁ * (2 * δ)) - (-((1 - s₂) * (2 * δ)) + s₂ * δ) =
          (3 * s₁ - 3 * s₂ + 1) * δ := by ring
      have h_fac : (3 * s₁ - 3 * s₂ + 1) * δ = 0 := by linarith [hu, h_id]
      rcases mul_eq_zero.mp h_fac with h_lin | hδ0
      · rcases hv with hv | hδ0
        · exact ⟨rfl, rfl, by linarith, by linarith⟩
        · exfalso; linarith
      · exfalso; linarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; apply hne; congr 1; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; nlinarith
    · exfalso; apply hne; congr 1; nlinarith

  
  
  
  have hC10 : ∀ (polys : List (List R3)) (c off : ℕ),
      c < polys.length →
      off + 6 < (polys.getD c []).length →
      (∀ m < 7, (polys.getD c []).getD (off + m) 0 = G.getD m 0) →
      (∀ kU < 6, ∀ kO < 6, (kU, kO) ≠ (1, 4) →
        edgePairCrossingOpt polys c (off + kU) c (off + kO) = none) ∧
      (∃ cr : RawPolyCrossing,
        edgePairCrossingOpt polys c (off + 1) c (off + 4) = some cr ∧
        cr.sU = 2 / 3 ∧ cr.sO = 1 / 3 ∧ cr.isPos = true ∧ cr.pt = cr_pt) := by
    intro polys c off _ hoff hG_sub
    have hLookup : ∀ k < 6,
        (polys.getD c []).getD (off + k) 0 = G.getD k 0 ∧
        (polys.getD c []).getD ((off + k + 1) % (polys.getD c []).length) 0 = G.getD (k + 1) 0 := by
      intro k hk
      refine ⟨hG_sub k (by omega), ?_⟩
      have hmod : (off + k + 1) % (polys.getD c []).length = off + (k + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hmod]
      exact hG_sub (k + 1) (by omega)
    constructor
    · intro kU hkU kO hkO hne14
      by_cases h41 : kU = 4 ∧ kO = 1
      · rcases h41 with ⟨rfl, rfl⟩
        unfold edgePairCrossingOpt
        dsimp only
        rw [(hLookup 4 (by omega)).1, (hLookup 4 (by omega)).2,
            (hLookup 1 (by omega)).1, (hLookup 1 (by omega)).2]
        split_ifs with hdet0 hcond
        · rfl
        · exfalso
          rw [decide_eq_true_eq] at hdet0
          rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hcond
          rcases hcond with ⟨hs0, hs1, ht0, ht1, hzlt⟩
          set a1 := projXY (G.getD 4 0)
          set a2 := projXY (G.getD 5 0)
          set b1 := projXY (G.getD 1 0)
          set b2 := projXY (G.getD 2 0)
          set dx1 := a2.1 - a1.1
          set dy1 := a2.2 - a1.2
          set dx2 := b2.1 - b1.1
          set dy2 := b2.2 - b1.2
          set det := dx1 * dy2 - dy1 * dx2
          set rx := b1.1 - a1.1
          set ry := b1.2 - a1.2
          set s := (rx * dy2 - ry * dx2) / det
          set t := (rx * dy1 - ry * dx1) / det
          have hcram : (1 - s) • a1 + s • a2 = (1 - t) • b1 + t • b2 := by
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
              dsimp [s, t, rx, ry, dx1, dy1, dx2, dy2]
              field_simp [hdet0]
              dsimp [det, dx1, dy1, dx2, dy2]
              ring
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              dsimp [s, t, rx, ry, dx1, dy1, dx2, dy2]
              field_simp [hdet0]
              dsimp [det, dx1, dy1, dx2, dy2]
              ring
          have hst := hC9 4 (by omega) 1 (by omega) s ⟨hs0, hs1⟩ t ⟨ht0, ht1⟩
            (fun h => by cases h) hcram
          have hs_val : s = 1 / 3 ∧ t = 2 / 3 := by
            rcases hst with ⟨hbad, _⟩ | ⟨_, _, hs_eq, ht_eq⟩
            · omega
            · exact ⟨hs_eq, ht_eq⟩
          have hz4 : projZ (G.getD 4 0) = (P_lo 2 + P_hi 2) / 2 + (-δ / 2) * dz + δ := by
            rw [hG_eq_Phi 4 (by omega), hPhi_z]; simp only [u_g, w_g]
          have hz5 : projZ (G.getD 5 0) = (P_lo 2 + P_hi 2) / 2 + ((2 * δ) / 2) * dz + δ := by
            rw [hG_eq_Phi 5 (by omega), hPhi_z]; simp only [u_g, w_g]
          have hz1 : projZ (G.getD 1 0) = (P_lo 2 + P_hi 2) / 2 + ((-2 * δ) / 2) * dz + (-δ) := by
            rw [hG_eq_Phi 1 (by omega), hPhi_z]; simp only [u_g, w_g]
          have hz2 : projZ (G.getD 2 0) = (P_lo 2 + P_hi 2) / 2 + (δ / 2) * dz + (-δ) := by
            rw [hG_eq_Phi 2 (by omega), hPhi_z]; simp only [u_g, w_g]
          change projZ (G.getD 4 0) + s * (projZ (G.getD 5 0) - projZ (G.getD 4 0)) <
            projZ (G.getD 1 0) + t * (projZ (G.getD 2 0) - projZ (G.getD 1 0)) at hzlt
          rw [hs_val.1, hs_val.2, hz4, hz5, hz1, hz2] at hzlt
          linarith
        · rfl
      · unfold edgePairCrossingOpt
        dsimp only
        rw [(hLookup kU hkU).1, (hLookup kU hkU).2,
            (hLookup kO hkO).1, (hLookup kO hkO).2]
        split_ifs with hdet0 hcond
        · rfl
        · exfalso
          rw [decide_eq_true_eq] at hdet0
          rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hcond
          rcases hcond with ⟨hs0, hs1, ht0, ht1, _⟩
          set a1 := projXY (G.getD kU 0)
          set a2 := projXY (G.getD (kU + 1) 0)
          set b1 := projXY (G.getD kO 0)
          set b2 := projXY (G.getD (kO + 1) 0)
          set dx1 := a2.1 - a1.1
          set dy1 := a2.2 - a1.2
          set dx2 := b2.1 - b1.1
          set dy2 := b2.2 - b1.2
          set det := dx1 * dy2 - dy1 * dx2
          set rx := b1.1 - a1.1
          set ry := b1.2 - a1.2
          set s := (rx * dy2 - ry * dx2) / det
          set t := (rx * dy1 - ry * dx1) / det
          have hk_ne : kU ≠ kO := by
            intro hk_eq
            subst hk_eq
            apply hdet0
            dsimp [det, dx1, dy1, dx2, dy2, a1, a2, b1, b2]
            ring
          have hcram : (1 - s) • a1 + s • a2 = (1 - t) • b1 + t • b2 := by
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
              dsimp [s, t, rx, ry, dx1, dy1, dx2, dy2]
              field_simp [hdet0]
              dsimp [det, dx1, dy1, dx2, dy2]
              ring
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              dsimp [s, t, rx, ry, dx1, dy1, dx2, dy2]
              field_simp [hdet0]
              dsimp [det, dx1, dy1, dx2, dy2]
              ring
          have hpair_ne : (kU, s) ≠ (kO, t) := fun h => hk_ne (congrArg Prod.fst h)
          rcases hC9 kU hkU kO hkO s ⟨hs0, hs1⟩ t ⟨ht0, ht1⟩ hpair_ne hcram with
            ⟨hkU1, hkO4, _, _⟩ | ⟨hkU4, hkO1, _, _⟩
          · exact hne14 (Prod.ext hkU1 hkO4)
          · exact h41 ⟨hkU4, hkO1⟩
        · rfl
    · unfold edgePairCrossingOpt
      dsimp only
      rw [(hLookup 1 (by omega)).1, (hLookup 1 (by omega)).2,
          (hLookup 4 (by omega)).1, (hLookup 4 (by omega)).2]
      set a1 := projXY (G.getD 1 0)
      set a2 := projXY (G.getD 2 0)
      set b1 := projXY (G.getD 4 0)
      set b2 := projXY (G.getD 5 0)
      set dx1 := a2.1 - a1.1
      set dy1 := a2.2 - a1.2
      set dx2 := b2.1 - b1.1
      set dy2 := b2.2 - b1.2
      set det := dx1 * dy2 - dy1 * dx2
      set rx := b1.1 - a1.1
      set ry := b1.2 - a1.2
      set s := (rx * dy2 - ry * dx2) / det
      set t := (rx * dy1 - ry * dx1) / det
      set zU := projZ (G.getD 1 0) + s * (projZ (G.getD 2 0) - projZ (G.getD 1 0))
      set zO := projZ (G.getD 4 0) + t * (projZ (G.getD 5 0) - projZ (G.getD 4 0))
      set detOU := dx2 * dy1 - dy2 * dx1
      have ha1 : a1 = phi_xy (-2 * δ) 0 := by dsimp [a1]; rw [hG_xy 1 (by omega)]; simp only [u_g, v_g]
      have ha2 : a2 = phi_xy δ δ := by dsimp [a2]; rw [hG_xy 2 (by omega)]; simp only [u_g, v_g]
      have hb1 : b1 = phi_xy (-δ) δ := by dsimp [b1]; rw [hG_xy 4 (by omega)]; simp only [u_g, v_g]
      have hb2 : b2 = phi_xy (2 * δ) 0 := by dsimp [b2]; rw [hG_xy 5 (by omega)]; simp only [u_g, v_g]
      have hdet_val : det = -3 * δ ^ 2 * D_xy := by
        dsimp [det, dx1, dy1, dx2, dy2, D_xy]
        rw [ha1, ha2, hb1, hb2]
        dsimp [phi_xy]
        ring
      have hdetOU_val : detOU = 3 * δ ^ 2 * D_xy := by
        dsimp [detOU, dx1, dy1, dx2, dy2, D_xy]
        rw [ha1, ha2, hb1, hb2]
        dsimp [phi_xy]
        ring
      have hdet_ne : det ≠ 0 := by
        rw [hdet_val]
        have : 0 < δ ^ 2 * D_xy := mul_pos (sq_pos_of_pos hδ_pos) hD_pos
        linarith
      have hdetOU_pos : 0 < detOU := by
        rw [hdetOU_val]
        have : 0 < δ ^ 2 * D_xy := mul_pos (sq_pos_of_pos hδ_pos) hD_pos
        linarith
      have hs_eq : s = 2 / 3 := by
        have hnum : rx * dy2 - ry * dx2 = (2 / 3) * det := by
          rw [hdet_val]
          dsimp [rx, ry, dx2, dy2, D_xy]
          rw [ha1, hb1, hb2]
          dsimp [phi_xy]
          ring
        dsimp [s]
        rw [hnum, mul_div_cancel_right₀ _ hdet_ne]
      have ht_eq : t = 1 / 3 := by
        have hnum : rx * dy1 - ry * dx1 = (1 / 3) * det := by
          rw [hdet_val]
          dsimp [rx, ry, dx1, dy1, D_xy]
          rw [ha1, ha2, hb1]
          dsimp [phi_xy]
          ring
        dsimp [t]
        rw [hnum, mul_div_cancel_right₀ _ hdet_ne]
      have hzU_lt_zO : zU < zO := by
        have hz1 : projZ (G.getD 1 0) = (P_lo 2 + P_hi 2) / 2 + ((-2 * δ) / 2) * dz + (-δ) := by
          rw [hG_eq_Phi 1 (by omega), hPhi_z]; simp only [u_g, w_g]
        have hz2 : projZ (G.getD 2 0) = (P_lo 2 + P_hi 2) / 2 + (δ / 2) * dz + (-δ) := by
          rw [hG_eq_Phi 2 (by omega), hPhi_z]; simp only [u_g, w_g]
        have hz4 : projZ (G.getD 4 0) = (P_lo 2 + P_hi 2) / 2 + (-δ / 2) * dz + δ := by
          rw [hG_eq_Phi 4 (by omega), hPhi_z]; simp only [u_g, w_g]
        have hz5 : projZ (G.getD 5 0) = (P_lo 2 + P_hi 2) / 2 + ((2 * δ) / 2) * dz + δ := by
          rw [hG_eq_Phi 5 (by omega), hPhi_z]; simp only [u_g, w_g]
        dsimp [zU, zO]
        rw [hs_eq, ht_eq, hz1, hz2, hz4, hz5]
        linarith
      have hcond_ok : 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO := by
        rw [hs_eq, ht_eq]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hzU_lt_zO⟩
      have hpt_eq : (a1.1 + s * dx1, a1.2 + s * dy1) = cr_pt := by
        rw [hs_eq]
        dsimp [dx1, dy1, cr_pt, mid_xy, d_xy, projXY]
        rw [ha1, ha2]
        ext <;> dsimp [phi_xy, dx, dy] <;> ring
      split_ifs with hd1 hd2
      · rw [decide_eq_true_eq] at hd1; exact False.elim (hdet_ne hd1)
      · refine ⟨_, rfl, hs_eq, ht_eq, ?_, hpt_eq⟩
        dsimp only
        rw [decide_eq_true_eq]
        exact hdetOU_pos
      · rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hd2; exact False.elim (hd2 hcond_ok)

  
  
  
  have hC11 : ∀ (polys : List (List R3)) (i : Fin polys.length) (L₁ L₂ : List R3) (r_clr η_cor : ℝ),
      IsEmbeddedPolygonalLink polys →
      polys[i.val]'i.isLt = L₁ ++ [P_lo, P_hi] ++ L₂ →
      0 < r_clr → 0 < η_cor →
      (∀ (j : Fin polys.length) (k : Fin (polys[j.val]'j.isLt).length),
        let Pj := polys[j.val]'j.isLt
        let A := Pj[k.val]'k.isLt
        let B := Pj[(k.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        (j.val, k.val) ≠ (i.val, L₁.length) →
        (B = P_lo →
          η_cor ≤ ‖(1 / ‖A - P_lo‖) • (A - P_lo) - (1 / ‖P_hi - P_lo‖) • (P_hi - P_lo)‖) ∧
        (A = P_hi →
          η_cor ≤ ‖(1 / ‖B - P_hi‖) • (B - P_hi) - (1 / ‖P_lo - P_hi‖) • (P_lo - P_hi)‖) ∧
        (B ≠ P_lo → A ≠ P_hi →
          ∀ x ∈ segment ℝ A B, ∀ y ∈ segment ℝ P_lo P_hi, r_clr ≤ ‖x - y‖)) →
      δ < r_clr / (8 * (‖P_hi - P_lo‖ + 1)) →
      δ < η_cor * ‖P_hi - P_lo‖ / (32 * (‖P_hi - P_lo‖ + 1)) →
      let polys' := polys.set i.val (L₁ ++ G ++ L₂)
      IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic polys polys' := by
    intro polys i L₁ L₂ r_clr η_cor hEmb hPi hr hη h_clr hδ_clr hδ_cor
    dsimp only
    let M : List R3 := L₂ ++ L₁
    let V₀ : List R3 := M ++ [P_lo, P_hi]
    have hV₀_assoc : L₂ ++ (L₁ ++ [P_lo, P_hi]) = V₀ := by
      simp [V₀, M, List.append_assoc]
    obtain ⟨hEmb₀, _, hIso₀⟩ := hShift_block (L₁ ++ [P_lo, P_hi]) polys i L₂ hEmb hPi
    rw [hV₀_assoc] at hEmb₀ hIso₀
    let Q₀ := polys.set i.val V₀
    have hSimp_V₀ : IsSimplePoly V₀ := by
      have hmem : Q₀[i.val]'(by simp [Q₀, i.isLt]) ∈ Q₀ := List.getElem_mem _
      simpa [Q₀, List.getElem_set_self] using hEmb₀.2.1 _ hmem
    let m : ℕ := M.length
    let a : ℕ := L₁.length
    let b : ℕ := L₂.length
    have hm_ab : m = b + a := by simp [m, M, a, b]
    have hm_pos : 1 ≤ m := by
      have h3 := hSimp_V₀.1
      simp [V₀, m] at h3
      omega
    let n_i : ℕ := m + 2
    have hn_V₀ : V₀.length = n_i := by simp [V₀, n_i, m]
    have hPi_len : (polys[i.val]'i.isLt).length = n_i := by
      rw [hPi]; simp [n_i, hm_ab, a, b]; omega

    
    have hV₀_inj : ∀ p₁ (hp₁ : p₁ < n_i) p₂ (hp₂ : p₂ < n_i),
        V₀[p₁]'(hn_V₀ ▸ hp₁) = V₀[p₂]'(hn_V₀ ▸ hp₂) → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hc1 := hCurve_vert V₀ hSimp_V₀.1 p₁ (hn_V₀ ▸ hp₁)
      have hc2 := hCurve_vert V₀ hSimp_V₀.1 p₂ (hn_V₀ ▸ hp₂)
      have hreal := hSimp_V₀.2 (p₁ : ℝ) ⟨by positivity, by rw [hn_V₀]; exact_mod_cast hp₁⟩
        (p₂ : ℝ) ⟨by positivity, by rw [hn_V₀]; exact_mod_cast hp₂⟩
        (by rw [hc1, hc2, heq])
      exact_mod_cast hreal

    
    let φ_idx : ℕ → ℕ := fun q => (q + a + 2) % n_i
    have hφ_lt : ∀ q, φ_idx q < (polys[i.val]'i.isLt).length := by
      intro q; rw [hPi_len]; exact Nat.mod_lt _ (by omega)
    have hV₀_Pi_eq : ∀ q (hq : q < n_i),
        V₀[q]'(hn_V₀ ▸ hq) = (polys[i.val]'i.isLt)[φ_idx q]'(hφ_lt q) := by
      intro q hq
      have hPi_get : ∀ idx (hidx : idx < (L₁ ++ [P_lo, P_hi] ++ L₂).length),
          (polys[i.val]'i.isLt)[idx]'(hPi ▸ hidx) = (L₁ ++ [P_lo, P_hi] ++ L₂)[idx]'hidx := by
        intro idx _; simp only [hPi]
      rw [hPi_get (φ_idx q) (hPi ▸ hφ_lt q)]
      by_cases hqb : q < b
      · have hmod : φ_idx q = q + a + 2 := Nat.mod_eq_of_lt (by omega)
        have hL : V₀[q]'(hn_V₀ ▸ hq) = L₂[q]'hqb := by
          dsimp [V₀, M]
          rw [List.getElem_append_left (by simp [a, b]; omega), List.getElem_append_left hqb]
        have hR : (L₁ ++ [P_lo, P_hi] ++ L₂)[φ_idx q]'(hPi ▸ hφ_lt q) = L₂[q]'hqb := by
          have hlen12 : (L₁ ++ [P_lo, P_hi]).length = a + 2 := by simp [a]
          have hge : (L₁ ++ [P_lo, P_hi]).length ≤ φ_idx q := by rw [hlen12, hmod]; omega
          rw [List.getElem_append_right hge]
          have hsub : φ_idx q - (L₁ ++ [P_lo, P_hi]).length = q := by rw [hlen12, hmod]; omega
          simp only [hsub]
        exact hL.trans hR.symm
      · have hmod : φ_idx q = q - b := by
          have hsum : q + a + 2 = n_i + (q - b) := by omega
          dsimp [φ_idx]
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hR_lt : φ_idx q < (L₁ ++ [P_lo, P_hi]).length := by simp [a, hmod]; omega
        rw [List.getElem_append_left hR_lt]
        by_cases hqm : q < m
        · have hL : V₀[q]'(hn_V₀ ▸ hq) = L₁[q - b]'(by omega) := by
            dsimp [V₀, M]
            rw [List.getElem_append_left (by simp [m] at hqm; exact hqm),
                List.getElem_append_right (Nat.le_of_not_lt hqb)]
          have hR : (L₁ ++ [P_lo, P_hi])[φ_idx q]'hR_lt = L₁[q - b]'(by omega) := by
            rw [List.getElem_append_left (by simp [a, hmod]; omega)]
            simp only [hmod]
          exact hL.trans hR.symm
        · by_cases hq_eq_m : q = m
          · subst hq_eq_m
            have hL : V₀[m]'(hn_V₀ ▸ hq) = P_lo := by
              dsimp [V₀]; rw [List.getElem_append_right (le_refl M.length)]; simp [m]
            have hqb_a : m - b = a := by omega
            have hR : (L₁ ++ [P_lo, P_hi])[φ_idx m]'hR_lt = P_lo := by
              rw [List.getElem_append_right (by simp [a, hmod, hqb_a])]
              have hsub : φ_idx m - L₁.length = 0 := by simp [a, hmod, hqb_a]
              simp [hsub]
            exact hL.trans hR.symm
          · have hq_m1 : q = m + 1 := by omega
            subst hq_m1
            have hL : V₀[m + 1]'(hn_V₀ ▸ hq) = P_hi := by
              dsimp [V₀]; rw [List.getElem_append_right (by simp [m] : M.length ≤ m + 1)]
              have hsub : m + 1 - M.length = 1 := by simp [m]
              simp [hsub]
            have hqb_a1 : m + 1 - b = a + 1 := by omega
            have hR : (L₁ ++ [P_lo, P_hi])[φ_idx (m + 1)]'hR_lt = P_hi := by
              rw [List.getElem_append_right (by simp [a, hmod, hqb_a1])]
              have hsub : φ_idx (m + 1) - L₁.length = 1 := by simp [a, hmod, hqb_a1]
              simp [hsub]
            exact hL.trans hR.symm

    have hφ_succ : ∀ q < n_i, (φ_idx q + 1) % n_i = φ_idx ((q + 1) % n_i) := by
      intro q hq
      dsimp [φ_idx]
      by_cases hq1 : q + 1 < n_i
      · rw [Nat.mod_eq_of_lt hq1, Nat.mod_add_mod]
        congr 1; omega
      · have hq_last : q + 1 = n_i := by omega
        have h1 : (q + 1) % n_i = 0 := by rw [hq_last, Nat.mod_self]
        have h2 : q + a + 2 = n_i + (a + 1) := by omega
        rw [h1, zero_add, h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : a + 1 < n_i)]

    have hφ_ne_a : ∀ q < n_i, q ≠ m → φ_idx q ≠ a := by
      intro q hq hqm heq
      dsimp [φ_idx] at heq
      by_cases hqb : q < b
      · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
      · have hsum : q + a + 2 = n_i + (q - b) := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at heq
        omega

    have hV₀_M_get : ∀ q (hq : q < m), V₀[q]'(by rw [hn_V₀]; omega) = M[q]'hq := by
      intro q hq; dsimp [V₀]; exact List.getElem_append_left hq
    have hV₀_m_eq : V₀[m]'(by rw [hn_V₀]; omega) = P_lo := by
      dsimp [V₀]; rw [List.getElem_append_right (le_refl m)]; simp [m]
    have hV₀_m1_eq : V₀[m + 1]'(by rw [hn_V₀]; omega) = P_hi := by
      dsimp [V₀]; rw [List.getElem_append_right (by omega : m ≤ m + 1)]
      have hsub : m + 1 - M.length = 1 := by simp [m]
      simp [hsub]

    have hM_tube : ∀ q (hq : q + 1 < m),
        ∀ x ∈ segment ℝ (M[q]'(by omega)) (M[q + 1]'hq),
        ∀ y ∈ segment ℝ P_lo P_hi, r_clr ≤ ‖x - y‖ := by
      intro q hq
      let k_fin : Fin (polys[i.val]'i.isLt).length := ⟨φ_idx q, hφ_lt q⟩
      have hne_pair : (i.val, k_fin.val) ≠ (i.val, L₁.length) := by
        intro heq
        exact hφ_ne_a q (by omega) (by omega) (congrArg Prod.snd heq)
      have hA_eq : (polys[i.val]'i.isLt)[k_fin.val]'k_fin.isLt = M[q]'(by omega) := by
        rw [← hV₀_Pi_eq q (by omega), hV₀_M_get q (by omega)]
      have hB_eq : (polys[i.val]'i.isLt)[(k_fin.val + 1) % (polys[i.val]'i.isLt).length]'(Nat.mod_lt _ (by omega)) =
          M[q + 1]'hq := by
        have hidx : (k_fin.val + 1) % (polys[i.val]'i.isLt).length = φ_idx (q + 1) := by
          dsimp [k_fin]
          rw [hPi_len, hφ_succ q (by omega), Nat.mod_eq_of_lt (by omega : q + 1 < n_i)]
        have ha : ∀ h_i : (k_fin.val + 1) % (polys[i.val]'i.isLt).length < (polys[i.val]'i.isLt).length,
            (polys[i.val]'i.isLt)[(k_fin.val + 1) % (polys[i.val]'i.isLt).length]'h_i =
            (polys[i.val]'i.isLt)[φ_idx (q + 1)]'(hφ_lt (q + 1)) := by intro _; simp only [hidx]
        rw [ha, ← hV₀_Pi_eq (q + 1) (by omega), hV₀_M_get (q + 1) hq]
      have hB_ne : M[q + 1]'hq ≠ P_lo := by
        intro heq
        have hV_eq : V₀[q + 1]'(by rw [hn_V₀]; omega) = V₀[m]'(by rw [hn_V₀]; omega) :=
          (hV₀_M_get (q + 1) hq).trans (heq.trans hV₀_m_eq.symm)
        have := hV₀_inj (q + 1) (by omega) m (by omega) hV_eq
        omega
      have hA_ne : M[q]'(by omega) ≠ P_hi := by
        intro heq
        have hV_eq : V₀[q]'(by rw [hn_V₀]; omega) = V₀[m + 1]'(by rw [hn_V₀]; omega) :=
          (hV₀_M_get q (by omega)).trans (heq.trans hV₀_m1_eq.symm)
        have := hV₀_inj q (by omega) (m + 1) (by omega) hV_eq
        omega
      have hc := (h_clr i k_fin hne_pair).2.2
      rw [hA_eq, hB_eq] at hc
      exact hc hB_ne hA_ne

    have hM_cor_lo : η_cor ≤
        ‖(1 / ‖M[m - 1]'(by omega) - P_lo‖) • (M[m - 1]'(by omega) - P_lo) -
          (1 / ‖P_hi - P_lo‖) • (P_hi - P_lo)‖ := by
      let k_fin : Fin (polys[i.val]'i.isLt).length := ⟨φ_idx (m - 1), hφ_lt (m - 1)⟩
      have hne_pair : (i.val, k_fin.val) ≠ (i.val, L₁.length) := by
        intro heq
        exact hφ_ne_a (m - 1) (by omega) (by omega) (congrArg Prod.snd heq)
      have hA_eq : (polys[i.val]'i.isLt)[k_fin.val]'k_fin.isLt = M[m - 1]'(by omega) := by
        rw [← hV₀_Pi_eq (m - 1) (by omega), hV₀_M_get (m - 1) (by omega)]
      have hB_eq : (polys[i.val]'i.isLt)[(k_fin.val + 1) % (polys[i.val]'i.isLt).length]'(Nat.mod_lt _ (by omega)) =
          P_lo := by
        have hsub1 : m - 1 + 1 = m := by omega
        have hidx : (k_fin.val + 1) % (polys[i.val]'i.isLt).length = φ_idx m := by
          dsimp [k_fin]
          rw [hPi_len, hφ_succ (m - 1) (by omega), hsub1, Nat.mod_eq_of_lt (by omega : m < n_i)]
        have ha : ∀ h_i : (k_fin.val + 1) % (polys[i.val]'i.isLt).length < (polys[i.val]'i.isLt).length,
            (polys[i.val]'i.isLt)[(k_fin.val + 1) % (polys[i.val]'i.isLt).length]'h_i =
            (polys[i.val]'i.isLt)[φ_idx m]'(hφ_lt m) := by intro _; simp only [hidx]
        rw [ha, ← hV₀_Pi_eq m (by omega), hV₀_m_eq]
      have hc := (h_clr i k_fin hne_pair).1
      rw [hA_eq, hB_eq] at hc
      exact hc rfl

    have hM_cor_hi : η_cor ≤
        ‖((1 : ℝ) / ‖M[0]'hm_pos - P_hi‖) • (M[0]'hm_pos - P_hi) -
          ((1 : ℝ) / ‖P_lo - P_hi‖) • (P_lo - P_hi)‖ := by
      let k_fin : Fin (polys[i.val]'i.isLt).length := ⟨φ_idx (m + 1), hφ_lt (m + 1)⟩
      have hne_pair : (i.val, k_fin.val) ≠ (i.val, L₁.length) := by
        intro heq
        exact hφ_ne_a (m + 1) (by omega) (by omega) (congrArg Prod.snd heq)
      have hA_eq : (polys[i.val]'i.isLt)[k_fin.val]'k_fin.isLt = P_hi := by
        rw [← hV₀_Pi_eq (m + 1) (by omega), hV₀_m1_eq]
      have hB_eq : (polys[i.val]'i.isLt)[(k_fin.val + 1) % (polys[i.val]'i.isLt).length]'(Nat.mod_lt _ (by omega)) =
          M[0]'hm_pos := by
        have hidx : (k_fin.val + 1) % (polys[i.val]'i.isLt).length = φ_idx 0 := by
          dsimp [k_fin]
          have hsum : m + 1 + 1 = n_i := by omega
          rw [hPi_len, hφ_succ (m + 1) (by omega), hsum, Nat.mod_self]
        have ha : ∀ h_i : (k_fin.val + 1) % (polys[i.val]'i.isLt).length < (polys[i.val]'i.isLt).length,
            (polys[i.val]'i.isLt)[(k_fin.val + 1) % (polys[i.val]'i.isLt).length]'h_i =
            (polys[i.val]'i.isLt)[φ_idx 0]'(hφ_lt 0) := by intro _; simp only [hidx]
        rw [ha, ← hV₀_Pi_eq 0 (by omega), hV₀_M_get 0 hm_pos]
      have hc := (h_clr i k_fin hne_pair).2.1
      rw [hA_eq, hB_eq] at hc
      simpa using hc rfl

    
    let rad_tube : ℝ := 3 * δ * (‖P_hi - P_lo‖ + 1)
    let S_tube : Set R3 := {z | ∃ y ∈ segment ℝ P_lo P_hi, ‖z - y‖ ≤ rad_tube}
    have hrad_lt_clr : rad_tube < r_clr := by
      have hpos8 : 0 < 8 * (‖P_hi - P_lo‖ + 1) := by positivity
      have hmul := (lt_div_iff₀ hpos8).mp hδ_clr
      dsimp [rad_tube]
      linarith
    have hConv_tube : Convex ℝ S_tube := by
      intro z₁ ⟨y₁, hy₁, hzy₁⟩ z₂ ⟨y₂, hy₂, hzy₂⟩ p q hp hq hpq
      refine ⟨p • y₁ + q • y₂, convex_segment P_lo P_hi hy₁ hy₂ hp hq hpq, ?_⟩
      have hrew : (p • z₁ + q • z₂) - (p • y₁ + q • y₂) = p • (z₁ - y₁) + q • (z₂ - y₂) := by
        ext c_i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hrew]
      calc ‖p • (z₁ - y₁) + q • (z₂ - y₂)‖
          ≤ ‖p • (z₁ - y₁)‖ + ‖q • (z₂ - y₂)‖ := norm_add_le _ _
        _ = p * ‖z₁ - y₁‖ + q * ‖z₂ - y₂‖ := by
            simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg hq]
        _ ≤ p * rad_tube + q * rad_tube :=
            add_le_add (mul_le_mul_of_nonneg_left hzy₁ hp) (mul_le_mul_of_nonneg_left hzy₂ hq)
        _ = (p + q) * rad_tube := by ring
        _ = rad_tube := by rw [hpq, one_mul]
    have hG_in_tube : ∀ idx < 7, G.getD idx 0 ∈ S_tube := by
      intro idx hidx
      by_cases h0 : idx = 0
      · subst h0; rw [hC2]
        exact ⟨P_lo, left_mem_segment ℝ P_lo P_hi, by simp [rad_tube]; positivity⟩
      · by_cases h6 : idx = 6
        · subst h6; rw [hC3]
          exact ⟨P_hi, right_mem_segment ℝ P_lo P_hi, by simp [rad_tube]; positivity⟩
        · refine ⟨(1 / 2 : ℝ) • P_lo + (1 / 2 : ℝ) • P_hi, ?_,
            (hC6 idx (by omega) (by omega)).2⟩
          rw [segment_eq_image]
          exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
    have hTri_sub_tube : ∀ r < 5,
        convexHull ℝ ({G.getD r 0, G.getD (r + 1) 0, G.getD 6 0} : Set R3) ⊆ S_tube := by
      intro r hr_lt
      apply convexHull_min _ hConv_tube
      rintro z (rfl | rfl | rfl)
      · exact hG_in_tube r (by omega)
      · exact hG_in_tube (r + 1) (by omega)
      · exact hG_in_tube 6 (by omega)
    have hTube_disj : ∀ (S : Set R3),
        (∀ x ∈ S, ∀ y ∈ segment ℝ P_lo P_hi, r_clr ≤ ‖x - y‖) →
        ∀ r < 5, Disjoint S (convexHull ℝ ({G.getD r 0, G.getD (r + 1) 0, G.getD 6 0} : Set R3)) := by
      intro S hS r hr_lt
      rw [Set.disjoint_left]
      intro x hxS hxH
      obtain ⟨y, hy, hxy⟩ := hTri_sub_tube r hr_lt hxH
      have hge := hS x hxS y hy
      linarith

    
    let ℓ_len : ℝ := ‖P_hi - P_lo‖
    let K_cone : R3 → R3 → Set R3 := fun P₀ P₁ =>
      {z | ∃ β ≥ (0 : ℝ), ∃ F : R3,
        z - P₀ = β • (P₁ - P₀) + F ∧ ‖F‖ ≤ 6 * δ * (ℓ_len + 1) * β}
    have hConv_cone : ∀ P₀ P₁, Convex ℝ (K_cone P₀ P₁) := by
      intro P₀ P₁ z₁ ⟨β₁, hβ₁, F₁, hz₁, hF₁⟩ z₂ ⟨β₂, hβ₂, F₂, hz₂, hF₂⟩ p q hp hq hpq
      refine ⟨p * β₁ + q * β₂, by positivity, p • F₁ + q • F₂, ?_, ?_⟩
      · have hpz : p • z₁ + q • z₂ - P₀ = p • (z₁ - P₀) + q • (z₂ - P₀) := by
          calc p • z₁ + q • z₂ - P₀
              = p • z₁ + q • z₂ - (p + q) • P₀ := by rw [hpq, one_smul]
            _ = p • (z₁ - P₀) + q • (z₂ - P₀) := by
                ext c_i
                simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                ring
        rw [hpz, hz₁, hz₂]
        ext c_i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · calc ‖p • F₁ + q • F₂‖
            ≤ ‖p • F₁‖ + ‖q • F₂‖ := norm_add_le _ _
          _ = p * ‖F₁‖ + q * ‖F₂‖ := by
              simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg hq]
          _ ≤ p * (6 * δ * (ℓ_len + 1) * β₁) + q * (6 * δ * (ℓ_len + 1) * β₂) :=
              add_le_add (mul_le_mul_of_nonneg_left hF₁ hp) (mul_le_mul_of_nonneg_left hF₂ hq)
          _ = 6 * δ * (ℓ_len + 1) * (p * β₁ + q * β₂) := by ring
    have hG_in_cone : ∀ P₀ P₁,
        ((P₀ = P_lo ∧ P₁ = P_hi) ∨ (P₀ = P_hi ∧ P₁ = P_lo)) →
        ∀ idx < 7, G.getD idx 0 ∈ K_cone P₀ P₁ := by
      intro P₀ P₁ hpair idx hidx
      have hmid_sym : (1 / 2 : ℝ) • P_lo + (1 / 2 : ℝ) • P_hi =
          (1 / 2 : ℝ) • P₀ + (1 / 2 : ℝ) • P₁ := by
        rcases hpair with ⟨h0e, h1e⟩ | ⟨h0e, h1e⟩
        · rw [h0e, h1e]
        · rw [h0e, h1e, add_comm]
      by_cases h0 : idx = 0
      · subst h0; rw [hC2]
        rcases hpair with ⟨h0e, h1e⟩ | ⟨h0e, h1e⟩
        · rw [h0e, h1e]; exact ⟨0, le_rfl, 0, by simp, by simp⟩
        · rw [h0e, h1e]; exact ⟨1, zero_le_one, 0, by simp, by simp only [norm_zero]; positivity⟩
      · by_cases h6 : idx = 6
        · subst h6; rw [hC3]
          rcases hpair with ⟨h0e, h1e⟩ | ⟨h0e, h1e⟩
          · rw [h0e, h1e]; exact ⟨1, zero_le_one, 0, by simp, by simp only [norm_zero]; positivity⟩
          · rw [h0e, h1e]; exact ⟨0, le_rfl, 0, by simp, by simp⟩
        · let mid3 := (1 / 2 : ℝ) • P_lo + (1 / 2 : ℝ) • P_hi
          refine ⟨1 / 2, by norm_num, G.getD idx 0 - mid3, ?_, ?_⟩
          · dsimp [mid3]
            rw [hmid_sym]
            ext c
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          · have hbnd := (hC6 idx (by omega) (by omega)).2
            dsimp [ℓ_len]
            linarith
    have hCone_sep : ∀ (P₀ P₁ Q : R3),
        ((P₀ = P_lo ∧ P₁ = P_hi) ∨ (P₀ = P_hi ∧ P₁ = P_lo)) →
        η_cor ≤ ‖((1 : ℝ) / ‖Q - P₀‖) • (Q - P₀) - ((1 : ℝ) / ‖P₁ - P₀‖) • (P₁ - P₀)‖ →
        ∀ r < 5,
          segment ℝ Q P₀ ∩ convexHull ℝ ({G.getD r 0, G.getD (r + 1) 0, G.getD 6 0} : Set R3) ⊆
            {P₀} := by
      intro P₀ P₁ Q hpair hdir r hr_lt x ⟨hx_seg, hx_hull⟩
      rw [Set.mem_singleton_iff]
      by_contra hx_ne
      have hTri_cone : convexHull ℝ ({G.getD r 0, G.getD (r + 1) 0, G.getD 6 0} : Set R3) ⊆
          K_cone P₀ P₁ := by
        apply convexHull_min _ (hConv_cone P₀ P₁)
        rintro z (rfl | rfl | rfl)
        · exact hG_in_cone P₀ P₁ hpair r (by omega)
        · exact hG_in_cone P₀ P₁ hpair (r + 1) (by omega)
        · exact hG_in_cone P₀ P₁ hpair 6 (by omega)
      obtain ⟨β, hβ0, F, hxF, hF_bnd⟩ := hTri_cone hx_hull
      have hℓ_eq : ‖P₁ - P₀‖ = ℓ_len := by
        rcases hpair with ⟨h0e, h1e⟩ | ⟨h0e, h1e⟩
        · rw [h0e, h1e]
        · rw [h0e, h1e]; exact norm_sub_rev P_lo P_hi
      have hℓ_pos : 0 < ℓ_len := h_len_pos
      rw [segment_eq_image] at hx_seg
      rcases hx_seg with ⟨θ, ⟨hθ0, hθ1⟩, hx_θ⟩
      let s_q : ℝ := 1 - θ
      have hs_q0 : 0 ≤ s_q := by dsimp [s_q]; linarith
      have hx_sub : x - P₀ = s_q • (Q - P₀) := by
        rw [← hx_θ]
        dsimp [s_q]
        ext c_i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hx_sub_ne : x - P₀ ≠ 0 := sub_ne_zero.mpr hx_ne
      have hs_q_pos : 0 < s_q := by
        rcases eq_or_lt_of_le hs_q0 with h0 | hpos
        · exfalso; apply hx_sub_ne; rw [hx_sub, ← h0, zero_smul]
        · exact hpos
      have hQ_sub_ne : Q - P₀ ≠ 0 := by
        intro h0; apply hx_sub_ne; rw [hx_sub, h0, smul_zero]
      let q_norm : ℝ := ‖Q - P₀‖
      have hq_pos : 0 < q_norm := norm_pos_iff.mpr hQ_sub_ne
      let x_norm : ℝ := ‖x - P₀‖
      have hx_norm_eq : x_norm = s_q * q_norm := by
        dsimp [x_norm, q_norm]
        rw [hx_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs_q_pos]
      have hx_norm_pos : 0 < x_norm := norm_pos_iff.mpr hx_sub_ne
      let u_hat : R3 := (1 / q_norm) • (Q - P₀)
      let d_hat : R3 := (1 / ℓ_len) • (P₁ - P₀)
      have hu_norm : ‖u_hat‖ = 1 := by
        dsimp [u_hat]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hq_pos)]
        exact one_div_mul_cancel (ne_of_gt hq_pos)
      have hd_norm : ‖d_hat‖ = 1 := by
        dsimp [d_hat]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hℓ_pos), hℓ_eq]
        exact one_div_mul_cancel (ne_of_gt hℓ_pos)
      have hdir' : η_cor ≤ ‖u_hat - d_hat‖ := by
        dsimp [u_hat, d_hat, q_norm]
        rwa [← hℓ_eq]
      have hη_le2 : η_cor ≤ 2 := by
        calc η_cor ≤ ‖u_hat - d_hat‖ := hdir'
          _ ≤ ‖u_hat‖ + ‖d_hat‖ := norm_sub_le _ _
          _ = 2 := by rw [hu_norm, hd_norm]; norm_num
      have hxu_eq : x - P₀ = x_norm • u_hat := by
        dsimp [u_hat]
        rw [hx_sub, hx_norm_eq, smul_smul, mul_assoc, mul_one_div_cancel (ne_of_gt hq_pos), mul_one]
      have hlow_x : η_cor * x_norm ≤ ‖(x - P₀) - x_norm • d_hat‖ := by
        have hrew : (x - P₀) - x_norm • d_hat = x_norm • (u_hat - d_hat) := by
          rw [hxu_eq, smul_sub]
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos hx_norm_pos, mul_comm]
        exact mul_le_mul_of_nonneg_left hdir' (le_of_lt hx_norm_pos)
      have hβ_pos : 0 < β := by
        rcases eq_or_lt_of_le hβ0 with h0 | hpos
        · exfalso
          rw [← h0, mul_zero] at hF_bnd
          have hF0 : F = 0 := norm_le_zero_iff.mp hF_bnd
          apply hx_sub_ne
          rw [hxF, ← h0, zero_smul, hF0, add_zero]
        · exact hpos
      let c_val : ℝ := β * ℓ_len
      have hc_pos : 0 < c_val := mul_pos hβ_pos hℓ_pos
      have hxF_d : x - P₀ = c_val • d_hat + F := by
        rw [hxF]; dsimp [c_val, d_hat]
        rw [smul_smul, mul_assoc, mul_one_div_cancel (ne_of_gt hℓ_pos), mul_one]
      have hF_lt : ‖F‖ < (3 / 16) * η_cor * c_val := by
        have hpos32 : 0 < 32 * (ℓ_len + 1) := by positivity
        have hcor_mul := (lt_div_iff₀ hpos32).mp hδ_cor
        have hcor_β : δ * (32 * (ℓ_len + 1)) * β < (η_cor * ℓ_len) * β :=
          mul_lt_mul_of_pos_right hcor_mul hβ_pos
        dsimp [c_val]
        linarith
      have hF_lt_c : ‖F‖ < (3 / 8) * c_val := by
        have h1 : (3 / 16) * η_cor * c_val ≤ (3 / 16) * 2 * c_val := by nlinarith
        linarith
      have hcd_norm : ‖c_val • d_hat‖ = c_val := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hd_norm, mul_one]
      have habs_cx : |c_val - x_norm| ≤ ‖F‖ := by
        rw [abs_le]
        constructor
        · have h1 : x_norm ≤ ‖c_val • d_hat‖ + ‖F‖ := by
            dsimp [x_norm]; rw [hxF_d]; exact norm_add_le _ _
          rw [hcd_norm] at h1; linarith
        · have h2 : ‖c_val • d_hat‖ ≤ x_norm + ‖F‖ := by
            have hrew : c_val • d_hat = (x - P₀) - F := by rw [hxF_d, add_sub_cancel_right]
            rw [hrew]; exact norm_sub_le _ _
          rw [hcd_norm] at h2; linarith
      have hx_gt : (5 / 8) * c_val < x_norm := by
        have := (abs_le.mp habs_cx).2
        linarith
      have hupp_x : ‖(x - P₀) - x_norm • d_hat‖ ≤ 2 * ‖F‖ := by
        have hrew : (x - P₀) - x_norm • d_hat = (c_val - x_norm) • d_hat + F := by
          rw [hxF_d]
          ext c_i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hrew]
        calc ‖(c_val - x_norm) • d_hat + F‖
            ≤ ‖(c_val - x_norm) • d_hat‖ + ‖F‖ := norm_add_le _ _
          _ = |c_val - x_norm| * ‖d_hat‖ + ‖F‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ = |c_val - x_norm| + ‖F‖ := by rw [hd_norm, mul_one]
          _ ≤ ‖F‖ + ‖F‖ := by linarith [habs_cx]
          _ = 2 * ‖F‖ := by ring
      have hF_lt2 : 2 * ‖F‖ < (3 / 8) * (η_cor * c_val) := by linarith
      have h_contra1 : (5 / 8) * (η_cor * c_val) < η_cor * x_norm := by
        have := mul_lt_mul_of_pos_left hx_gt hη
        linarith
      have hpos_ec : 0 < η_cor * c_val := mul_pos hη hc_pos
      linarith

    
    let xi_u : R3 := BraidClosure.mkR3 (2 * dx) (2 * dy) 0
    let xi_v : R3 := BraidClosure.mkR3 (-dy) dx 0
    let xi_w : R3 := BraidClosure.mkR3 (-dz * dx) (-dz * dy) D_xy
    let Xi : ℝ → ℝ → ℝ → R3 := fun pa pb pc => pa • xi_u + pb • xi_v + pc • xi_w

    have hXi_inner : ∀ (pa pb pc u₁ v₁ w₁ u₂ v₂ w₂ : ℝ),
        inner ℝ (Xi pa pb pc) (Phi_g u₂ v₂ w₂ - Phi_g u₁ v₁ w₁) =
          D_xy * (pa * (u₂ - u₁) + pb * (v₂ - v₁) + pc * (w₂ - w₁)) := by
      intro pa pb pc u₁ v₁ w₁ u₂ v₂ w₂
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [Xi, xi_u, xi_v, xi_w, h_mk0, h_mk1, h_mk2,
        (hPhi_coords u₁ v₁ w₁).1, (hPhi_coords u₁ v₁ w₁).2.1, (hPhi_coords u₁ v₁ w₁).2.2,
        (hPhi_coords u₂ v₂ w₂).1, (hPhi_coords u₂ v₂ w₂).2.1, (hPhi_coords u₂ v₂ w₂).2.2,
        D_xy]
      ring

    have hNormals : ∀ r < 5, ∃ N_r : R3,
        inner ℝ N_r (G.getD 6 0 - G.getD r 0) = 0 ∧
        inner ℝ N_r (G.getD (r + 1) 0 - G.getD r 0) ≠ 0 := by
      intro r hr_lt
      have hDδ_pos : 0 < D_xy * δ := mul_pos hD_pos hδ_pos
      interval_cases r
      · refine ⟨Xi 0 0 1, ?_, ?_⟩
        · rw [hG_eq_Phi 6 (by omega), hG_eq_Phi 0 (by omega), hXi_inner]
          simp only [u_g, v_g, w_g]; ring
        · rw [hG_eq_Phi 1 (by omega), hG_eq_Phi 0 (by omega), hXi_inner]
          simp only [u_g, v_g, w_g]
          intro hzero
          have hrew : D_xy * (0 * (-2 * δ - -1) + 0 * (0 - 0) + 1 * (-δ - 0)) =
              -(D_xy * δ) := by ring
          rw [hrew] at hzero; linarith
      · refine ⟨Xi 0 1 0, ?_, ?_⟩
        · rw [hG_eq_Phi 6 (by omega), hG_eq_Phi 1 (by omega), hXi_inner]
          simp only [u_g, v_g, w_g]; ring
        · rw [hG_eq_Phi 2 (by omega), hG_eq_Phi 1 (by omega), hXi_inner]
          simp only [u_g, v_g, w_g]
          intro hzero
          have hrew : D_xy * (0 * (δ - -2 * δ) + 1 * (δ - 0) + 0 * (-δ - -δ)) =
              D_xy * δ := by ring
          rw [hrew] at hzero; linarith
      · refine ⟨Xi 0 1 1, ?_, ?_⟩
        · rw [hG_eq_Phi 6 (by omega), hG_eq_Phi 2 (by omega), hXi_inner]
          simp only [u_g, v_g, w_g]; ring
        · rw [hG_eq_Phi 3 (by omega), hG_eq_Phi 2 (by omega), hXi_inner]
          simp only [u_g, v_g, w_g]
          intro hzero
          have hrew : D_xy * (0 * (0 - δ) + 1 * (2 * δ - δ) + 1 * (0 - -δ)) =
              2 * (D_xy * δ) := by ring
          rw [hrew] at hzero; linarith
      · refine ⟨Xi 0 0 1, ?_, ?_⟩
        · rw [hG_eq_Phi 6 (by omega), hG_eq_Phi 3 (by omega), hXi_inner]
          simp only [u_g, v_g, w_g]; ring
        · rw [hG_eq_Phi 4 (by omega), hG_eq_Phi 3 (by omega), hXi_inner]
          simp only [u_g, v_g, w_g]
          intro hzero
          have hrew : D_xy * (0 * (-δ - 0) + 0 * (δ - 2 * δ) + 1 * (δ - 0)) =
              D_xy * δ := by ring
          rw [hrew] at hzero; linarith
      · refine ⟨Xi δ (1 + δ) 0, ?_, ?_⟩
        · rw [hG_eq_Phi 6 (by omega), hG_eq_Phi 4 (by omega), hXi_inner]
          simp only [u_g, v_g, w_g]; ring
        · rw [hG_eq_Phi 5 (by omega), hG_eq_Phi 4 (by omega), hXi_inner]
          simp only [u_g, v_g, w_g]
          have hprod : 0 < δ * (1 - 2 * δ) * D_xy :=
            mul_pos (mul_pos hδ_pos (by linarith)) hD_pos
          intro hzero
          have hrew : D_xy * (δ * (2 * δ - -δ) + (1 + δ) * (0 - δ) + 0 * (δ - δ)) =
              -(δ * (1 - 2 * δ) * D_xy) := by ring
          rw [hrew] at hzero
          linarith

    let mid₀ : R3 := Phi_g 0 0 0
    let L_fn : R3 → ℝ := fun x => inner ℝ (Xi 1 0 4) (x - mid₀)
    let ell_g : ℕ → ℝ := fun idx =>
      match idx with
      | 0 => -1 | 1 => -6 * δ | 2 => -3 * δ | 3 => 0 | 4 => 3 * δ | 5 => 6 * δ | _ => 1

    have hL_G : ∀ idx < 7, L_fn (G.getD idx 0) = D_xy * ell_g idx := by
      intro idx hidx
      dsimp [L_fn, mid₀]
      rw [hG_eq_Phi idx hidx, hXi_inner]
      interval_cases idx <;> simp only [u_g, v_g, w_g, ell_g] <;> ring

    have hL_strict : ∀ i₁ < 7, ∀ i₂ < 7, i₁ < i₂ →
        L_fn (G.getD i₁ 0) < L_fn (G.getD i₂ 0) := by
      intro i₁ hi₁ i₂ hi₂ hlt
      rw [hL_G i₁ hi₁, hL_G i₂ hi₂]
      apply mul_lt_mul_of_pos_left _ hD_pos
      interval_cases i₁ <;> interval_cases i₂ <;> (try omega) <;> simp only [ell_g] <;> linarith

    have hL_aff : ∀ (x y : R3) (p q : ℝ), p + q = 1 →
        L_fn (p • x + q • y) = p * L_fn x + q * L_fn y := by
      intro x y p q hpq
      dsimp [L_fn]
      have hrew : (p • x + q • y) - mid₀ = p • (x - mid₀) + q • (y - mid₀) := by
        calc p • x + q • y - mid₀
            = p • x + q • y - (p + q) • mid₀ := by rw [hpq, one_smul]
          _ = p • (x - mid₀) + q • (y - mid₀) := by
              ext c_i
              simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              ring
      rw [hrew, inner_add_right, real_inner_smul_right, real_inner_smul_right]

    have hL_tri_ge : ∀ r < 5, ∀ y ∈ convexHull ℝ ({G.getD r 0, G.getD (r + 1) 0, G.getD 6 0} : Set R3),
        L_fn (G.getD r 0) ≤ L_fn y := by
      intro r hr_lt
      let H_set : Set R3 := {z | L_fn (G.getD r 0) ≤ L_fn z}
      have hConv_H : Convex ℝ H_set := by
        intro z₁ hz₁ z₂ hz₂ p q hp hq hpq
        dsimp [H_set] at hz₁ hz₂ ⊢
        rw [hL_aff z₁ z₂ p q hpq]
        calc L_fn (G.getD r 0)
            = (p + q) * L_fn (G.getD r 0) := by rw [hpq, one_mul]
          _ = p * L_fn (G.getD r 0) + q * L_fn (G.getD r 0) := by ring
          _ ≤ p * L_fn z₁ + q * L_fn z₂ :=
              add_le_add (mul_le_mul_of_nonneg_left hz₁ hp) (mul_le_mul_of_nonneg_left hz₂ hq)
      have hSub : convexHull ℝ ({G.getD r 0, G.getD (r + 1) 0, G.getD 6 0} : Set R3) ⊆ H_set := by
        apply convexHull_min _ hConv_H
        rintro z (rfl | rfl | rfl)
        · exact le_refl (L_fn (G.getD r 0))
        · exact le_of_lt (hL_strict r (by omega) (r + 1) (by omega) (by omega))
        · exact le_of_lt (hL_strict r (by omega) 6 (by omega) (by omega))
      exact fun y hy => hSub hy

    
    have hPlo_in_Pi : P_lo ∈ plPolyImage (polys[i.val]'i.isLt) := by
      have h3 : 3 ≤ (polys[i.val]'i.isLt).length :=
        (hEmb.2.1 _ (List.getElem_mem i.isLt)).1
      have ha_lt : a < (polys[i.val]'i.isLt).length := by rw [hPi]; simp [a]
      refine ⟨(a : ℝ), ⟨by positivity, by exact_mod_cast ha_lt⟩, ?_⟩
      rw [hCurve_vert _ h3 a ha_lt]
      have hget : (polys[i.val]'i.isLt)[a]'ha_lt = (L₁ ++ [P_lo, P_hi] ++ L₂)[a]'(hPi ▸ ha_lt) := by
        simp only [hPi]
      rw [hget, List.getElem_append_left (by simp [a]),
          List.getElem_append_right (le_refl a)]
      simp [a]

    have hPhi_in_Pi : P_hi ∈ plPolyImage (polys[i.val]'i.isLt) := by
      have h3 : 3 ≤ (polys[i.val]'i.isLt).length :=
        (hEmb.2.1 _ (List.getElem_mem i.isLt)).1
      have ha1_lt : a + 1 < (polys[i.val]'i.isLt).length := by rw [hPi]; simp [a]
      refine ⟨((a + 1 : ℕ) : ℝ), ⟨by positivity, by exact_mod_cast ha1_lt⟩, ?_⟩
      rw [hCurve_vert _ h3 (a + 1) ha1_lt]
      have hget : (polys[i.val]'i.isLt)[a + 1]'ha1_lt =
          (L₁ ++ [P_lo, P_hi] ++ L₂)[a + 1]'(hPi ▸ ha1_lt) := by simp only [hPi]
      rw [hget, List.getElem_append_left (by simp [a]),
          List.getElem_append_right (by simp [a] : L₁.length ≤ a + 1)]
      have hsub : a + 1 - L₁.length = 1 := by simp [a]
      simp [hsub]

    have hDisj_other : ∀ r < 5, ∀ j : Fin polys.length, j ≠ i →
        Disjoint (plPolyImage (polys[j.val]'j.isLt))
          (convexHull ℝ ({G.getD r 0, G.getD (r + 1) 0, G.getD 6 0} : Set R3)) := by
      intro r hr_lt j hji
      let Pj := polys[j.val]'j.isLt
      have h3j : 3 ≤ Pj.length := (hEmb.2.1 Pj (List.getElem_mem j.isLt)).1
      have hdisj_ji : Disjoint (plPolyImage Pj) (plPolyImage (polys[i.val]'i.isLt)) :=
        hEmb.2.2 j i hji
      rw [hImg_eq_union Pj h3j]
      unfold plEdgeUnion
      rw [Set.disjoint_iUnion_left]
      intro k_j
      let A_j := Pj[k_j.val]'k_j.isLt
      let B_j := Pj[(k_j.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_j.isLt))
      have hAj_in : A_j ∈ plPolyImage Pj := by
        rw [hImg_eq_union Pj h3j]; unfold plEdgeUnion; rw [Set.mem_iUnion]
        exact ⟨k_j, left_mem_segment ℝ A_j B_j⟩
      have hBj_in : B_j ∈ plPolyImage Pj := by
        rw [hImg_eq_union Pj h3j]; unfold plEdgeUnion; rw [Set.mem_iUnion]
        exact ⟨k_j, right_mem_segment ℝ A_j B_j⟩
      have hB_ne : B_j ≠ P_lo := fun heq =>
        Set.disjoint_left.mp hdisj_ji hBj_in (heq ▸ hPlo_in_Pi)
      have hA_ne : A_j ≠ P_hi := fun heq =>
        Set.disjoint_left.mp hdisj_ji hAj_in (heq ▸ hPhi_in_Pi)
      have hne_pair : (j.val, k_j.val) ≠ (i.val, L₁.length) := fun heq =>
        hji (Fin.ext (congrArg Prod.fst heq))
      exact hTube_disj (segment ℝ A_j B_j)
        ((h_clr j k_j hne_pair).2.2 hB_ne hA_ne) r hr_lt

    
    have h_take_len : ∀ r < 5, (G.take r).length = r := by
      intro r hr_lt; interval_cases r <;> rfl
    have h_take_get : ∀ r < 5, ∀ s (hs : s < (G.take r).length),
        (G.take r)[s]'hs = G.getD s 0 := by
      intro r hr_lt s hs
      have hs_r : s < r := by rwa [h_take_len r hr_lt] at hs
      interval_cases r <;> interval_cases s <;>
        simp [G, legCurlGadget, List.getD]

    have hSelf_inter : ∀ r < 5,
        plPolyImage ((M ++ G.take r) ++ [G.getD r 0, G.getD 6 0]) ∩
          convexHull ℝ ({G.getD r 0, G.getD (r + 1) 0, G.getD 6 0} : Set R3) =
        segment ℝ (G.getD r 0) (G.getD 6 0) := by
      intro r hr_lt
      let V_r := (M ++ G.take r) ++ [G.getD r 0, G.getD 6 0]
      let Δ_r := convexHull ℝ ({G.getD r 0, G.getD (r + 1) 0, G.getD 6 0} : Set R3)
      have hlen_Vr : V_r.length = m + r + 2 := by
        simp [V_r, m, h_take_len r hr_lt]; omega
      have h3_Vr : 3 ≤ V_r.length := by omega
      have hVr_M : ∀ k (hk : k < m), V_r[k]'(by omega) = M[k]'hk := by
        intro k hk; dsimp [V_r]
        rw [List.getElem_append_left (by simp [m, h_take_len r hr_lt]; omega),
            List.getElem_append_left hk]
      have hVr_Gtake : ∀ s (hs : s < r), V_r[m + s]'(by omega) = G.getD s 0 := by
        intro s hs; dsimp [V_r]
        have hlt1 : m + s < (M ++ G.take r).length := by simp [m, h_take_len r hr_lt]; omega
        rw [List.getElem_append_left hlt1, List.getElem_append_right (by simp [m] : M.length ≤ m + s)]
        have hsub : m + s - M.length = s := by simp [m]
        have hs_tk : m + s - M.length < (G.take r).length := by rw [hsub, h_take_len r hr_lt]; exact hs
        rw [h_take_get r hr_lt (m + s - M.length) hs_tk, hsub]
      have hVr_mr : V_r[m + r]'(by omega) = G.getD r 0 := by
        dsimp [V_r]
        have hle : (M ++ G.take r).length ≤ m + r := by simp [m, h_take_len r hr_lt]
        rw [List.getElem_append_right hle]
        have hsub : m + r - (M ++ G.take r).length = 0 := by simp [m, h_take_len r hr_lt]
        simp only [hsub, List.getElem_cons_zero]
      have hVr_mr1 : V_r[m + r + 1]'(by omega) = G.getD 6 0 := by
        dsimp [V_r]
        have hle : (M ++ G.take r).length ≤ m + r + 1 := by simp [m, h_take_len r hr_lt]
        rw [List.getElem_append_right hle]
        have hsub : m + r + 1 - (M ++ G.take r).length = 1 := by simp [m, h_take_len r hr_lt]
        simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hImg_eq_union V_r h3_Vr]
      apply Set.Subset.antisymm
      · rintro x ⟨hx_u, hx_d⟩
        unfold plEdgeUnion at hx_u
        rw [Set.mem_iUnion] at hx_u
        rcases hx_u with ⟨⟨k, hk_Vr⟩, hx_seg⟩
        have hk_lt : k < m + r + 2 := hlen_Vr ▸ hk_Vr
        by_cases hk_m1 : k + 1 < m
        · 
          have hmod : (k + 1) % V_r.length = k + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : V_r[k]'hk_Vr = M[k]'(by omega) := hVr_M k (by omega)
          have h2 : V_r[(k + 1) % V_r.length]'(Nat.mod_lt _ (by omega)) = M[k + 1]'hk_m1 := by
            have ha : ∀ h_i : (k + 1) % V_r.length < V_r.length,
                V_r[(k + 1) % V_r.length]'h_i = V_r[k + 1]'(by omega) := by intro _; simp only [hmod]
            rw [ha]; exact hVr_M (k + 1) hk_m1
          rw [h1, h2] at hx_seg
          exact False.elim (Set.disjoint_left.mp
            (hTube_disj _ (hM_tube k hk_m1) r hr_lt) hx_seg hx_d)
        · by_cases hk_eq_m1 : k = m - 1
          · 
            subst hk_eq_m1
            have hsub_m : m - 1 + 1 = m := by omega
            have hmod : (m - 1 + 1) % V_r.length = m := by
              rw [hsub_m]; exact Nat.mod_eq_of_lt (by omega)
            have h1 : V_r[m - 1]'hk_Vr = M[m - 1]'(by omega) := hVr_M (m - 1) (by omega)
            have h2 : V_r[(m - 1 + 1) % V_r.length]'(Nat.mod_lt _ (by omega)) = P_lo := by
              have ha : ∀ h_i : (m - 1 + 1) % V_r.length < V_r.length,
                  V_r[(m - 1 + 1) % V_r.length]'h_i = V_r[m]'(by omega) := by intro _; simp only [hmod]
              rw [ha]
              by_cases hr0 : r = 0
              · subst hr0; exact hVr_mr.trans hC2
              · exact (hVr_Gtake 0 (by omega)).trans hC2
            rw [h1, h2] at hx_seg
            have hx_Plo : x = P_lo :=
              Set.mem_singleton_iff.mp
                (hCone_sep P_lo P_hi (M[m - 1]'(by omega)) (Or.inl ⟨rfl, rfl⟩)
                  (by simpa using hM_cor_lo) r hr_lt ⟨hx_seg, hx_d⟩)
            rw [hx_Plo] at hx_d ⊢
            by_cases hr0 : r = 0
            · subst hr0; rw [← hC2]; exact left_mem_segment ℝ _ _
            · exfalso
              have hge := hL_tri_ge r hr_lt P_lo hx_d
              rw [← hC2] at hge
              have hlt := hL_strict 0 (by omega) r (by omega) (by omega)
              linarith
          · by_cases hk_mr : k < m + r
            · 
              let s := k - m
              have hs_lt : s < r := by omega
              have hk_ms : k = m + s := by omega
              have hmod : (k + 1) % V_r.length = m + (s + 1) := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              have h1 : V_r[k]'hk_Vr = G.getD s 0 := by
                have ha : V_r[k]'hk_Vr = V_r[m + s]'(by omega) := by simp only [hk_ms]
                rw [ha]; exact hVr_Gtake s hs_lt
              have h2 : V_r[(k + 1) % V_r.length]'(Nat.mod_lt _ (by omega)) = G.getD (s + 1) 0 := by
                have ha : ∀ h_i : (k + 1) % V_r.length < V_r.length,
                    V_r[(k + 1) % V_r.length]'h_i = V_r[m + (s + 1)]'(by omega) := by
                  intro _; simp only [hmod]
                rw [ha]
                by_cases hs1 : s + 1 < r
                · exact hVr_Gtake (s + 1) hs1
                · have hs1_eq : s + 1 = r := by omega
                  simp only [hs1_eq, hVr_mr]
              rw [h1, h2, segment_eq_image] at hx_seg
              rcases hx_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
              have hLx_eq : L_fn ((1 - θ) • G.getD s 0 + θ • G.getD (s + 1) 0) =
                  (1 - θ) * L_fn (G.getD s 0) + θ * L_fn (G.getD (s + 1) 0) :=
                hL_aff _ _ (1 - θ) θ (by ring)
              have hLs_lt : L_fn (G.getD s 0) < L_fn (G.getD (s + 1) 0) :=
                hL_strict s (by omega) (s + 1) (by omega) (by omega)
              have hLx_ge : L_fn (G.getD r 0) ≤
                  L_fn ((1 - θ) • G.getD s 0 + θ • G.getD (s + 1) 0) :=
                hL_tri_ge r hr_lt _ hx_d
              by_cases hs1 : s + 1 < r
              · exfalso
                have hLr_gt : L_fn (G.getD (s + 1) 0) < L_fn (G.getD r 0) :=
                  hL_strict (s + 1) (by omega) r (by omega) hs1
                nlinarith
              · have hs1_eq : s + 1 = r := by omega
                rw [hs1_eq] at hLx_eq hLs_lt hLx_ge ⊢
                have hθ_eq1 : θ = 1 := by nlinarith
                rw [hθ_eq1]
                simp only [sub_self, zero_smul, one_smul, zero_add]
                exact left_mem_segment ℝ _ _
            · by_cases hk_eq_mr : k = m + r
              · 
                subst hk_eq_mr
                have hmod : (m + r + 1) % V_r.length = m + r + 1 := Nat.mod_eq_of_lt (by omega)
                have h2 : V_r[(m + r + 1) % V_r.length]'(Nat.mod_lt _ (by omega)) = G.getD 6 0 := by
                  have ha : ∀ h_i : (m + r + 1) % V_r.length < V_r.length,
                      V_r[(m + r + 1) % V_r.length]'h_i = V_r[m + r + 1]'(by omega) := by
                    intro _; simp only [hmod]
                  rw [ha, hVr_mr1]
                rwa [hVr_mr, h2] at hx_seg
              · 
                have hk_last : k = m + r + 1 := by omega
                subst hk_last
                have hmod : (m + r + 1 + 1) % V_r.length = 0 := by
                  rw [hlen_Vr]; exact Nat.mod_self (m + r + 2)
                have h2 : V_r[(m + r + 1 + 1) % V_r.length]'(Nat.mod_lt _ (by omega)) = M[0]'hm_pos := by
                  have ha : ∀ h_i : (m + r + 1 + 1) % V_r.length < V_r.length,
                      V_r[(m + r + 1 + 1) % V_r.length]'h_i = V_r[0]'(by omega) := by
                    intro _; simp only [hmod]
                  rw [ha]; exact hVr_M 0 hm_pos
                rw [hVr_mr1, hC3, h2, segment_symm] at hx_seg
                have hx_Phi : x = P_hi :=
                  Set.mem_singleton_iff.mp
                    (hCone_sep P_hi P_lo (M[0]'hm_pos) (Or.inr ⟨rfl, rfl⟩)
                      (by simpa using hM_cor_hi) r hr_lt ⟨hx_seg, hx_d⟩)
                rw [hx_Phi, ← hC3]
                exact right_mem_segment ℝ _ _
      · intro x hx_seg
        refine ⟨?_, segment_subset_convexHull (by simp) (by simp) hx_seg⟩
        unfold plEdgeUnion
        rw [Set.mem_iUnion]
        refine ⟨⟨m + r, by omega⟩, ?_⟩
        have hmod : (m + r + 1) % V_r.length = m + r + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : V_r[(m + r + 1) % V_r.length]'(Nat.mod_lt _ (by omega)) = G.getD 6 0 := by
          have ha : ∀ h_i : (m + r + 1) % V_r.length < V_r.length,
              V_r[(m + r + 1) % V_r.length]'h_i = V_r[m + r + 1]'(by omega) := by
            intro _; simp only [hmod]
          rw [ha, hVr_mr1]
        rwa [hVr_mr, h2]

    
    let Q_step : ℕ → List (List R3) := fun r =>
      polys.set i.val (((M ++ G.take r) ++ [G.getD r 0, G.getD 6 0]))

    have hQ0_eq : Q_step 0 = Q₀ := by
      dsimp [Q_step, Q₀, V₀]
      rw [List.append_nil, hC2, hC3]

    have h_take_step : ∀ r < 5,
        ((M ++ G.take r) ++ [G.getD r 0, G.getD (r + 1) 0, G.getD 6 0]) =
        ((M ++ G.take (r + 1)) ++ [G.getD (r + 1) 0, G.getD 6 0]) := by
      intro r hr_lt
      interval_cases r <;> simp [G, legCurlGadget, List.getD, List.append_assoc]

    have hQ_chain : ∀ r ≤ 5,
        IsEmbeddedPolygonalLink (Q_step r) ∧ PLLinkIsotopic Q₀ (Q_step r) := by
      intro r
      induction r with
      | zero =>
          intro _
          rw [hQ0_eq]
          exact ⟨hEmb₀, Relation.ReflTransGen.refl⟩
      | succ r ih =>
          intro hr_le
          have hr_lt : r < 5 := by omega
          obtain ⟨hEmb_r, hIso_r⟩ := ih (by omega)
          obtain ⟨N_r, hN_orth, hN_ne⟩ := hNormals r hr_lt
          let i_r : Fin (Q_step r).length := ⟨i.val, by simp [Q_step, i.isLt]⟩
          have hMr_pos : 1 ≤ (M ++ G.take r).length := by simp [m]; omega
          have hQr_get : (Q_step r)[i_r.val]'i_r.isLt =
              (M ++ G.take r) ++ [G.getD r 0, G.getD 6 0] := by
            dsimp [Q_step, i_r]; simp only [List.getElem_set_self]
          have hDisj_Qr : ∀ j : Fin (Q_step r).length, j ≠ i_r →
              Disjoint (plPolyImage ((Q_step r)[j.val]'j.isLt))
                (convexHull ℝ ({G.getD r 0, G.getD (r + 1) 0, G.getD 6 0} : Set R3)) := by
            intro j hji
            have hj_orig : j.val < polys.length := by simpa [Q_step] using j.isLt
            have hji_orig : (⟨j.val, hj_orig⟩ : Fin polys.length) ≠ i := by
              intro h; exact hji (Fin.ext (congrArg (fun x : Fin polys.length => x.val) h))
            have hne_ij : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
            have hget : (Q_step r)[j.val]'j.isLt = polys[j.val]'hj_orig := by
              dsimp [Q_step]
              simp only [List.getElem_set, hne_ij, ↓reduceIte]
            rw [hget]
            exact hDisj_other r hr_lt ⟨j.val, hj_orig⟩ hji_orig
          obtain ⟨hEmb_next, hStep_next⟩ :=
            hTail_step (Q_step r) i_r (M ++ G.take r)
              (G.getD r 0) (G.getD (r + 1) 0) (G.getD 6 0) N_r
              hEmb_r hMr_pos hQr_get hN_orth hN_ne (hSelf_inter r hr_lt) hDisj_Qr
          have hSet_eq : (Q_step r).set i_r.val
              ((M ++ G.take r) ++ [G.getD r 0, G.getD (r + 1) 0, G.getD 6 0]) =
              Q_step (r + 1) := by
            dsimp [Q_step, i_r]
            rw [List.set_set, h_take_step r hr_lt]
          rw [hSet_eq] at hEmb_next hStep_next
          exact ⟨hEmb_next, Relation.ReflTransGen.tail hIso_r hStep_next⟩

    obtain ⟨hEmb_5, hIso_5⟩ := hQ_chain 5 le_rfl
    have h_take_5 : ((M ++ G.take 5) ++ [G.getD 5 0, G.getD 6 0]) = L₂ ++ (L₁ ++ G) := by
      simp [M, G, legCurlGadget, List.getD, List.append_assoc]
    let i_5 : Fin (Q_step 5).length := ⟨i.val, by simp [Q_step, i.isLt]⟩
    have hQ5_get : (Q_step 5)[i_5.val]'i_5.isLt = L₂ ++ (L₁ ++ G) := by
      dsimp [Q_step, i_5]
      simp only [List.getElem_set_self, h_take_5]
    obtain ⟨hEmb_fin, _, hIso_fin⟩ := hShift_block L₂ (Q_step 5) i_5 (L₁ ++ G) hEmb_5 hQ5_get
    have hFin_eq : (Q_step 5).set i_5.val ((L₁ ++ G) ++ L₂) = polys.set i.val (L₁ ++ G ++ L₂) := by
      dsimp [Q_step, i_5]
      rw [List.set_set]
    rw [hFin_eq] at hEmb_fin hIso_fin
    exact ⟨hEmb_fin,
      Relation.ReflTransGen.trans hIso₀ (Relation.ReflTransGen.trans hIso_5 hIso_fin)⟩

  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11⟩


theorem permuted_cyclic_rot_zero_movie (polys₁ polys₂ : List (List R3)) (scs₁ scs₂ : List ℕ) (q : ℕ)
    (hReg₁ : IsRegularPolygonalLink polys₁)
    (hReg₂ : IsRegularPolygonalLink polys₂)
    (hSurf₁ : IsValidSurfLabeling polys₁ scs₁ q)
    (hSurf₂ : IsValidSurfLabeling polys₂ scs₂ q)
    (hExtValid : ∀ (polys : List (List R3)) (scs : List ℕ) (q : ℕ),
      IsRegularPolygonalLink polys →
      IsValidSurfLabeling polys scs q →
      IsValidCheckerboardLink (extractCheckerboardLink polys scs q))
    (hReidx : ∀ (L₁ L₂ : CheckerboardLink),
      IsValidCheckerboardLink L₁ →
      IsReindexedCheckerboardLink L₁ L₂ →
      CheckerboardMovie L₁ L₂ 0)
    (σ : Equiv.Perm (Fin polys₁.length)) (τ : ℕ → ℕ)
    (hτ0 : τ 0 = 0)
    (hτBij : Set.BijOn τ (Set.Icc 1 q) (Set.Icc 1 q))
    (hlen : polys₂.length = polys₁.length)
    (hscs : scs₂ = List.ofFn (fun i : Fin polys₁.length => τ (scs₁.getD (σ i).val 0)))
    (hRot : ∀ i : Fin polys₁.length, ∀ hi₂ : i.val < polys₂.length,
      Relation.ReflTransGen CyclicShiftStep (polys₁[(σ i).val]'(σ i).isLt) (polys₂[i.val]'hi₂)) :
    CheckerboardMovie
      (extractCheckerboardLink polys₁ scs₁ q)
      (extractCheckerboardLink polys₂ scs₂ q) 0 :=
by
  have getElem_congr_list : ∀ {α : Type} {U V : List α} (hUV : U = V) {idx₁ idx₂ : ℕ}
      (hidx : idx₁ = idx₂) (hU : idx₁ < U.length) (hV : idx₂ < V.length),
      U[idx₁]'hU = V[idx₂]'hV := by
    intro α U V hUV idx₁ idx₂ hidx hU hV
    subst hUV
    subst hidx
    rfl

  have h_plCurve_unit : ∀ (Q : List R3) (k : ℕ) (hk : k < Q.length) (α : ℝ),
      0 ≤ α → α < 1 →
      plCurve Q ((k : ℝ) + α) =
        (1 - α) • (Q[k]'hk) +
          α • (Q[(k + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))) := by
    intro Q k hk α hα0 hα1
    have hQ_pos : 0 < Q.length := Nat.zero_lt_of_lt hk
    have hQ_ne : Q.length ≠ 0 := Nat.ne_of_gt hQ_pos
    have hQ_pos_R : (0 : ℝ) < (Q.length : ℝ) := Nat.cast_pos.mpr hQ_pos
    have hk1_le : (k : ℝ) + 1 ≤ (Q.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
    set t : ℝ := (k : ℝ) + α
    have ht_nonneg : 0 ≤ t := by dsimp [t]; linarith
    have ht_lt : t < (Q.length : ℝ) := by dsimp [t]; linarith
    have hdiv_floor : Int.floor (t / (Q.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      simp only [Int.cast_zero, zero_add]
      exact ⟨div_nonneg ht_nonneg (le_of_lt hQ_pos_R), (div_lt_one hQ_pos_R).mpr ht_lt⟩
    have hs_eq : t - (Q.length : ℝ) * (Int.floor (t / (Q.length : ℝ)) : ℝ) = t := by
      rw [hdiv_floor]
      simp
    have ht_floor : Int.floor t = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      simp only [Int.cast_natCast]
      exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    unfold plCurve
    rw [dif_neg hQ_ne]
    set s₀ : ℝ := t - (Q.length : ℝ) * (Int.floor (t / (Q.length : ℝ)) : ℝ)
    set k₀ : ℕ := (Int.floor s₀).toNat
    change (1 - (s₀ - (k₀ : ℝ))) • Q[k₀ % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hQ_ne)) +
      (s₀ - (k₀ : ℝ)) • Q[(k₀ + 1) % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hQ_ne)) = _
    have hk₀ : k₀ = k := by
      dsimp [k₀]
      rw [hs_eq, ht_floor, Int.toNat_natCast]
    have hα₀ : s₀ - (k₀ : ℝ) = α := by
      rw [hk₀, hs_eq]
      dsimp [t]
      ring
    have hv1 : Q[k₀ % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hQ_ne)) = Q[k]'hk :=
      getElem_congr_list rfl (by rw [hk₀, Nat.mod_eq_of_lt hk]) _ _
    have hv2 : Q[(k₀ + 1) % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hQ_ne)) =
        Q[(k + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) :=
      getElem_congr_list rfl (by rw [hk₀]) _ _
    rw [hα₀, hv1, hv2]

  have h_Ico_decomp : ∀ {N : ℕ} {t : ℝ},
      t ∈ Set.Ico (0 : ℝ) (N : ℝ) →
      ∃ (k : ℕ), k < N ∧ ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧ t = (k : ℝ) + α := by
    intro N t ht
    rcases ht with ⟨ht0, htN⟩
    have hf0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
    have hfN : Int.floor t < (N : ℤ) := Int.floor_lt.mpr (by simpa using htN)
    let k : ℕ := (Int.floor t).toNat
    have hk_cast_Z : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hf0
    have hk_lt : k < N := by omega
    have hk_cast_R : (k : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hk_cast_Z
    refine ⟨k, hk_lt, t - (k : ℝ), ?_, ?_, by ring⟩
    · rw [hk_cast_R]
      have hle : (Int.floor t : ℝ) ≤ t := Int.floor_le t
      linarith
    · rw [hk_cast_R]
      have hlt : t < (Int.floor t : ℝ) + 1 := Int.lt_floor_add_one t
      linarith

  have cyclic_shift_step_preserves_regular :
      ∀ (polys : List (List R3)) (i : Fin polys.length) (P' : List R3),
        IsRegularPolygonalLink polys →
        CyclicShiftStep (polys[i.val]'i.isLt) P' →
        IsRegularPolygonalLink (polys.set i.val P') := by
    intro polys i P' hReg hShift
    rcases hReg with ⟨⟨hLen1, hSimple, hDisj⟩, hR1, hR2, hR3⟩
    set P : List R3 := polys[i.val]'i.isLt
    have hP_mem : P ∈ polys := List.getElem_mem i.isLt
    rcases hSimple P hP_mem with ⟨hL_ge3, hP_inj⟩
    set L : ℕ := P.length
    have hL_pos : 0 < L := by omega
    have hL_ge3_R : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge3
    rcases hShift with ⟨v, vs, hP_eq, hP'_eq⟩
    have hL_vs : L = vs.length + 1 := by
      dsimp [L]
      rw [hP_eq, List.length_cons]
    have hP'_len : P'.length = L := by
      rw [hP'_eq, List.length_append, List.length_singleton, hL_vs]
    have hP'_vert : ∀ (k : ℕ) (hk' : k < P'.length) (hkP : (k + 1) % L < P.length),
        P'[k]'hk' = P[(k + 1) % L]'hkP := by
      intro k hk' hkP
      have hkL : k < L := hP'_len ▸ hk'
      by_cases hk_vs : k < vs.length
      · have hk_app : k < (vs ++ [v]).length := hP'_eq ▸ hk'
        have h1 : P'[k]'hk' = vs[k]'hk_vs := by
          calc P'[k]'hk'
              = (vs ++ [v])[k]'hk_app := getElem_congr_list hP'_eq rfl _ _
            _ = vs[k]'hk_vs := List.getElem_append_left hk_vs
        have hk1_lt : k + 1 < L := by omega
        have hmod : (k + 1) % L = k + 1 := Nat.mod_eq_of_lt hk1_lt
        have hk1_cons : k + 1 < (v :: vs).length := by simp [hk_vs]
        have h2 : P[(k + 1) % L]'hkP = vs[k]'hk_vs := by
          calc P[(k + 1) % L]'hkP
              = (v :: vs)[k + 1]'hk1_cons := getElem_congr_list hP_eq hmod _ _
            _ = vs[k]'hk_vs := by simp
        exact h1.trans h2.symm
      · have hk_eq : k = vs.length := by omega
        have hk_app : vs.length < (vs ++ [v]).length := by simp
        have h1 : P'[k]'hk' = v := by
          calc P'[k]'hk'
              = (vs ++ [v])[vs.length]'hk_app := getElem_congr_list hP'_eq hk_eq _ _
            _ = [v][vs.length - vs.length]'(by simp) := List.getElem_append_right le_rfl
            _ = v := by simp
        have hmod : (k + 1) % L = 0 := by
          have hk1_eq : k + 1 = L := by omega
          rw [hk1_eq, Nat.mod_self]
        have h0_cons : 0 < (v :: vs).length := by simp
        have h2 : P[(k + 1) % L]'hkP = v := by
          calc P[(k + 1) % L]'hkP
              = (v :: vs)[0]'h0_cons := getElem_congr_list hP_eq hmod _ _
            _ = v := by simp
        exact h1.trans h2.symm

    let φL : ℝ → ℝ := fun t => if t < (L : ℝ) - 1 then t + 1 else t + 1 - (L : ℝ)
    let ψL : ℝ → ℝ := fun u => if u < 1 then u + ((L : ℝ) - 1) else u - 1
    have hφL_mem_inv : ∀ t ∈ Set.Ico (0 : ℝ) (L : ℝ),
        φL t ∈ Set.Ico (0 : ℝ) (L : ℝ) ∧ ψL (φL t) = t := by
      intro t ⟨ht0, htL⟩
      by_cases hlt : t < (L : ℝ) - 1
      · have h_not : ¬ (t + 1 < 1) := by linarith
        simp only [φL, ψL, if_pos hlt, if_neg h_not, Set.mem_Ico]
        exact ⟨⟨by linarith, by linarith⟩, by ring⟩
      · have h_lt1 : t + 1 - (L : ℝ) < 1 := by linarith
        simp only [φL, ψL, if_neg hlt, if_pos h_lt1, Set.mem_Ico]
        exact ⟨⟨by linarith, by linarith⟩, by ring⟩

    have hψL_mem_inv : ∀ u ∈ Set.Ico (0 : ℝ) (L : ℝ),
        ψL u ∈ Set.Ico (0 : ℝ) (L : ℝ) ∧ φL (ψL u) = u := by
      intro u ⟨hu0, huL⟩
      by_cases hlt : u < 1
      · have h_not : ¬ (u + ((L : ℝ) - 1) < (L : ℝ) - 1) := by linarith
        simp only [ψL, φL, if_pos hlt, if_neg h_not, Set.mem_Ico]
        exact ⟨⟨by linarith, by linarith⟩, by ring⟩
      · have h_ltL1 : u - 1 < (L : ℝ) - 1 := by linarith
        simp only [ψL, φL, if_neg hlt, if_pos h_ltL1, Set.mem_Ico]
        exact ⟨⟨by linarith, by linarith⟩, by ring⟩

    have hφL_unit : ∀ (k : ℕ), k < L → ∀ α : ℝ, 0 ≤ α → α < 1 →
        φL ((k : ℝ) + α) = (((k + 1) % L : ℕ) : ℝ) + α := by
      intro k hk α hα0 hα1
      by_cases hk1 : k + 1 < L
      · have hk1_le : (k : ℝ) + 1 ≤ (L : ℝ) - 1 := by
          have h_nat : k + 2 ≤ L := by omega
          have h_cast : ((k + 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h_nat
          push_cast at h_cast
          linarith
        have hlt : (k : ℝ) + α < (L : ℝ) - 1 := by linarith
        have hmod : (k + 1) % L = k + 1 := Nat.mod_eq_of_lt hk1
        simp only [φL, if_pos hlt, hmod]
        push_cast
        ring
      · have hk_eq : k + 1 = L := by omega
        have hk_R : (k : ℝ) = (L : ℝ) - 1 := by
          have h_cast : ((k + 1 : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast hk_eq
          push_cast at h_cast
          linarith
        have h_not : ¬ ((k : ℝ) + α < (L : ℝ) - 1) := by linarith
        have hmod : (k + 1) % L = 0 := by rw [hk_eq, Nat.mod_self]
        simp only [φL, if_neg h_not, hmod, Nat.cast_zero]
        linarith

    have hCurveShift : ∀ t ∈ Set.Ico (0 : ℝ) (L : ℝ),
        plCurve P' t = plCurve P (φL t) := by
      intro t ht
      obtain ⟨k, hkL, α, hα0, hα1, rfl⟩ := h_Ico_decomp ht
      have hk' : k < P'.length := hP'_len.symm ▸ hkL
      set k_sh : ℕ := (k + 1) % L
      have hk_sh : k_sh < P.length := Nat.mod_lt _ hL_pos
      have hφ_k : φL ((k : ℝ) + α) = (k_sh : ℝ) + α := hφL_unit k hkL α hα0 hα1
      rw [h_plCurve_unit P' k hk' α hα0 hα1, hφ_k, h_plCurve_unit P k_sh hk_sh α hα0 hα1]
      have hv1 : P'[k]'hk' = P[k_sh]'hk_sh := hP'_vert k hk' hk_sh
      have hk1' : (k + 1) % P'.length < P'.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk')
      have hk1'_eq : P'[(k + 1) % P'.length]'hk1' = P'[k_sh]'(hP'_len.symm ▸ hk_sh) :=
        getElem_congr_list rfl (by dsimp [k_sh]; rw [hP'_len]) _ _
      have hv2 : P'[(k + 1) % P'.length]'hk1' =
          P[(k_sh + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_sh)) :=
        hk1'_eq.trans (hP'_vert k_sh (hP'_len.symm ▸ hk_sh) _)
      rw [hv1, hv2]

    have hImgEq : plPolyImage P' = plPolyImage P := by
      unfold plPolyImage
      rw [hP'_len]
      ext x
      simp only [Set.mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨φL t, (hφL_mem_inv t ht).1, (hCurveShift t ht).symm⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨hψ_mem, hφψ⟩ := hψL_mem_inv u hu
        refine ⟨ψL u, hψ_mem, ?_⟩
        rw [hCurveShift (ψL u) hψ_mem, hφψ]

    have hSimpleP' : IsSimplePoly P' := by
      refine ⟨by omega, ?_⟩
      intro s hs t ht heq
      have hsL : s ∈ Set.Ico (0 : ℝ) (L : ℝ) := by rwa [hP'_len] at hs
      have htL : t ∈ Set.Ico (0 : ℝ) (L : ℝ) := by rwa [hP'_len] at ht
      rw [hCurveShift s hsL, hCurveShift t htL] at heq
      have hφ_eq : φL s = φL t :=
        hP_inj (φL s) (hφL_mem_inv s hsL).1 (φL t) (hφL_mem_inv t htL).1 heq
      calc s = ψL (φL s) := (hφL_mem_inv s hsL).2.symm
        _ = ψL (φL t) := congrArg ψL hφ_eq
        _ = t := (hφL_mem_inv t htL).2

    set polys' : List (List R3) := polys.set i.val P'
    have hlen' : polys'.length = polys.length := List.length_set
    let c0Of : Fin polys'.length → Fin polys.length := fun c => ⟨c.val, hlen' ▸ c.isLt⟩

    have hCompImg : ∀ c : Fin polys'.length,
        plPolyImage (polys'[c.val]'c.isLt) =
          plPolyImage (polys[(c0Of c).val]'(c0Of c).isLt) := by
      intro c
      by_cases hc : c.val = i.val
      · have hi' : i.val < polys'.length := by rw [hlen']; exact i.isLt
        have h1 : polys'[c.val]'c.isLt = P' :=
          (getElem_congr_list rfl hc _ hi').trans (List.getElem_set_self hi')
        have h2 : polys[(c0Of c).val]'(c0Of c).isLt = P :=
          getElem_congr_list rfl hc _ i.isLt
        rw [h1, h2, hImgEq]
      · have h1 : polys'[c.val]'c.isLt = polys[(c0Of c).val]'(c0Of c).isLt :=
          List.getElem_set_ne (Ne.symm hc) c.isLt
        rw [h1]

    have hEmb' : IsEmbeddedPolygonalLink polys' := by
      refine ⟨by rw [hlen']; exact hLen1, ?_, ?_⟩
      · intro Q hQ
        rw [List.mem_iff_getElem] at hQ
        rcases hQ with ⟨c, hc_lt, rfl⟩
        by_cases hc : c = i.val
        · have hi' : i.val < polys'.length := by rw [hlen']; exact i.isLt
          have h1 : polys'[c]'hc_lt = P' :=
            (getElem_congr_list rfl hc _ hi').trans (List.getElem_set_self hi')
          rw [h1]
          exact hSimpleP'
        · have h1 : polys'[c]'hc_lt = polys[c]'(hlen' ▸ hc_lt) :=
            List.getElem_set_ne (Ne.symm hc) hc_lt
          rw [h1]
          exact hSimple _ (List.getElem_mem _)
      · intro a b hab
        rw [hCompImg a, hCompImg b]
        have hab0 : c0Of a ≠ c0Of b := by
          intro heq
          exact hab (Fin.ext (congrArg (fun x : Fin polys.length => x.val) heq))
        exact hDisj (c0Of a) (c0Of b) hab0

    have hCompLen : ∀ c : Fin polys'.length,
        (polys'[c.val]'c.isLt).length = (polys[(c0Of c).val]'(c0Of c).isLt).length := by
      intro c
      by_cases hc : c.val = i.val
      · have hi' : i.val < polys'.length := by rw [hlen']; exact i.isLt
        have h1 : polys'[c.val]'c.isLt = P' :=
          (getElem_congr_list rfl hc _ hi').trans (List.getElem_set_self hi')
        have h2 : polys[(c0Of c).val]'(c0Of c).isLt = P :=
          getElem_congr_list rfl hc _ i.isLt
        rw [h1, h2, hP'_len]
      · have h1 : polys'[c.val]'c.isLt = polys[(c0Of c).val]'(c0Of c).isLt :=
          List.getElem_set_ne (Ne.symm hc) c.isLt
        rw [h1]

    let κIdx : ∀ (c : Fin polys'.length),
        Fin (polys'[c.val]'c.isLt).length → Fin (polys[(c0Of c).val]'(c0Of c).isLt).length :=
      fun c k =>
        if hc : c.val = i.val then
          have hP_c : (polys[(c0Of c).val]'(c0Of c).isLt).length = L := by
            have h2 : polys[(c0Of c).val]'(c0Of c).isLt = P := getElem_congr_list rfl hc _ i.isLt
            rw [h2]
          ⟨(k.val + 1) % L, by rw [hP_c]; exact Nat.mod_lt _ hL_pos⟩
        else
          ⟨k.val, by rw [← hCompLen c]; exact k.isLt⟩

    let ΘParam : Fin polys'.length → ℝ → ℝ :=
      fun c s => if c.val = i.val then φL s else s

    have hVert0 : ∀ (c : Fin polys'.length) (k : Fin (polys'[c.val]'c.isLt).length),
        (polys'[c.val]'c.isLt)[k.val]'k.isLt =
          (polys[(c0Of c).val]'(c0Of c).isLt)[(κIdx c k).val]'(κIdx c k).isLt := by
      intro c k
      by_cases hc : c.val = i.val
      · have hi' : i.val < polys'.length := by rw [hlen']; exact i.isLt
        have h1 : polys'[c.val]'c.isLt = P' :=
          (getElem_congr_list rfl hc _ hi').trans (List.getElem_set_self hi')
        have h2 : polys[(c0Of c).val]'(c0Of c).isLt = P :=
          getElem_congr_list rfl hc _ i.isLt
        have hk' : k.val < P'.length := h1 ▸ k.isLt
        have hκ_val : (κIdx c k).val = (k.val + 1) % L := by simp [κIdx, hc]
        calc (polys'[c.val]'c.isLt)[k.val]'k.isLt
            = P'[k.val]'hk' := getElem_congr_list h1 rfl _ _
          _ = P[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos) := hP'_vert k.val hk' _
          _ = (polys[(c0Of c).val]'(c0Of c).isLt)[(κIdx c k).val]'(κIdx c k).isLt :=
              getElem_congr_list h2.symm hκ_val.symm _ _
      · have h1 : polys'[c.val]'c.isLt = polys[(c0Of c).val]'(c0Of c).isLt :=
          List.getElem_set_ne (Ne.symm hc) c.isLt
        have hκ_val : (κIdx c k).val = k.val := by simp [κIdx, hc]
        exact getElem_congr_list h1 hκ_val.symm _ _

    have hVert1 : ∀ (c : Fin polys'.length) (k : Fin (polys'[c.val]'c.isLt).length),
        let Q' := polys'[c.val]'c.isLt
        let Q := polys[(c0Of c).val]'(c0Of c).isLt
        Q'[(k.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          Q[((κIdx c k).val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (κIdx c k).isLt)) := by
      intro c k
      dsimp only
      let k_next : Fin (polys'[c.val]'c.isLt).length :=
        ⟨(k.val + 1) % (polys'[c.val]'c.isLt).length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      have h_step := hVert0 c k_next
      have hκ_eq : (κIdx c k_next).val =
          ((κIdx c k).val + 1) % (polys[(c0Of c).val]'(c0Of c).isLt).length := by
        by_cases hc : c.val = i.val
        · have hi' : i.val < polys'.length := by rw [hlen']; exact i.isLt
          have h1 : polys'[c.val]'c.isLt = P' :=
            (getElem_congr_list rfl hc _ hi').trans (List.getElem_set_self hi')
          have h2 : polys[(c0Of c).val]'(c0Of c).isLt = P :=
            getElem_congr_list rfl hc _ i.isLt
          have hc_len : (polys'[c.val]'c.isLt).length = L := by rw [h1, hP'_len]
          have hc0_len : (polys[(c0Of c).val]'(c0Of c).isLt).length = L := by rw [h2]
          have hv_next : (κIdx c k_next).val =
              ((k.val + 1) % (polys'[c.val]'c.isLt).length + 1) % L := by
            simp [κIdx, hc, k_next]
          have hv_cur : (κIdx c k).val = (k.val + 1) % L := by
            simp [κIdx, hc]
          rw [hv_next, hv_cur]
          set kv : ℕ := k.val
          rw [hc_len, hc0_len]
        · simp [κIdx, hc, k_next, hCompLen c]
      exact h_step.trans (getElem_congr_list rfl hκ_eq _ _)

    have hCurveTrans : ∀ (c : Fin polys'.length)
        (s : ℝ), s ∈ Set.Ico (0 : ℝ) ((polys'[c.val]'c.isLt).length : ℝ) →
        plCurve (polys'[c.val]'c.isLt) s =
          plCurve (polys[(c0Of c).val]'(c0Of c).isLt) (ΘParam c s) := by
      intro c s hs
      by_cases hc : c.val = i.val
      · have hi' : i.val < polys'.length := by rw [hlen']; exact i.isLt
        have h1 : polys'[c.val]'c.isLt = P' :=
          (getElem_congr_list rfl hc _ hi').trans (List.getElem_set_self hi')
        have h2 : polys[(c0Of c).val]'(c0Of c).isLt = P :=
          getElem_congr_list rfl hc _ i.isLt
        have hsL : s ∈ Set.Ico (0 : ℝ) (L : ℝ) := by rwa [h1, hP'_len] at hs
        simp only [ΘParam, if_pos hc, h1, h2]
        exact hCurveShift s hsL
      · have h1 : polys'[c.val]'c.isLt = polys[(c0Of c).val]'(c0Of c).isLt :=
          List.getElem_set_ne (Ne.symm hc) c.isLt
        simp only [ΘParam, if_neg hc, h1]

    have hΘ_mem : ∀ (c : Fin polys'.length) (s : ℝ),
        s ∈ Set.Ico (0 : ℝ) ((polys'[c.val]'c.isLt).length : ℝ) →
        ΘParam c s ∈ Set.Ico (0 : ℝ) ((polys[(c0Of c).val]'(c0Of c).isLt).length : ℝ) := by
      intro c s hs
      by_cases hc : c.val = i.val
      · have hi' : i.val < polys'.length := by rw [hlen']; exact i.isLt
        have h1 : polys'[c.val]'c.isLt = P' :=
          (getElem_congr_list rfl hc _ hi').trans (List.getElem_set_self hi')
        have h2 : polys[(c0Of c).val]'(c0Of c).isLt = P :=
          getElem_congr_list rfl hc _ i.isLt
        have hsL : s ∈ Set.Ico (0 : ℝ) (L : ℝ) := by rwa [h1, hP'_len] at hs
        simp only [ΘParam, if_pos hc, h2]
        exact (hφL_mem_inv s hsL).1
      · simp only [ΘParam, if_neg hc, ← hCompLen c]
        exact hs

    have hΘ_inj : ∀ (c : Fin polys'.length) (s₁ : ℝ),
        s₁ ∈ Set.Ico (0 : ℝ) ((polys'[c.val]'c.isLt).length : ℝ) →
        ∀ (s₂ : ℝ), s₂ ∈ Set.Ico (0 : ℝ) ((polys'[c.val]'c.isLt).length : ℝ) →
        ΘParam c s₁ = ΘParam c s₂ → s₁ = s₂ := by
      intro c s₁ hs₁ s₂ hs₂ heq
      by_cases hc : c.val = i.val
      · have hi' : i.val < polys'.length := by rw [hlen']; exact i.isLt
        have h1 : polys'[c.val]'c.isLt = P' :=
          (getElem_congr_list rfl hc _ hi').trans (List.getElem_set_self hi')
        have hs₁L : s₁ ∈ Set.Ico (0 : ℝ) (L : ℝ) := by rwa [h1, hP'_len] at hs₁
        have hs₂L : s₂ ∈ Set.Ico (0 : ℝ) (L : ℝ) := by rwa [h1, hP'_len] at hs₂
        simp only [ΘParam, if_pos hc] at heq
        calc s₁ = ψL (φL s₁) := (hφL_mem_inv s₁ hs₁L).2.symm
          _ = ψL (φL s₂) := congrArg ψL heq
          _ = s₂ := (hφL_mem_inv s₂ hs₂L).2
      · simpa [ΘParam, hc] using heq

    have hΘ_vert : ∀ (c : Fin polys'.length) (k : Fin (polys'[c.val]'c.isLt).length),
        ΘParam c (k.val : ℝ) = ((κIdx c k).val : ℝ) := by
      intro c k
      by_cases hc : c.val = i.val
      · have hi' : i.val < polys'.length := by rw [hlen']; exact i.isLt
        have h1 : polys'[c.val]'c.isLt = P' :=
          (getElem_congr_list rfl hc _ hi').trans (List.getElem_set_self hi')
        have hkL : k.val < L := by
          have hk' : k.val < P'.length := h1 ▸ k.isLt
          exact hP'_len ▸ hk'
        have h0 := hφL_unit k.val hkL 0 le_rfl zero_lt_one
        simp only [add_zero] at h0
        simp only [ΘParam, if_pos hc, κIdx, dif_pos hc, h0]
      · simp [ΘParam, κIdx, hc]

    have hΘ_Ioo : ∀ (c : Fin polys'.length) (k : Fin (polys'[c.val]'c.isLt).length) (s : ℝ),
        s ∈ Set.Ioo (k.val : ℝ) ((k.val : ℝ) + 1) →
        s ∈ Set.Ico (0 : ℝ) ((polys'[c.val]'c.isLt).length : ℝ) ∧
          ΘParam c s ∈ Set.Ioo ((κIdx c k).val : ℝ) (((κIdx c k).val : ℝ) + 1) := by
      intro c k s ⟨hs_lo, hs_hi⟩
      have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
      have hk1_le : (k.val : ℝ) + 1 ≤ ((polys'[c.val]'c.isLt).length : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt k.isLt)
      have hs_Ico : s ∈ Set.Ico (0 : ℝ) ((polys'[c.val]'c.isLt).length : ℝ) :=
        ⟨by linarith, by linarith⟩
      refine ⟨hs_Ico, ?_⟩
      by_cases hc : c.val = i.val
      · have hi' : i.val < polys'.length := by rw [hlen']; exact i.isLt
        have h1 : polys'[c.val]'c.isLt = P' :=
          (getElem_congr_list rfl hc _ hi').trans (List.getElem_set_self hi')
        have hkL : k.val < L := hP'_len ▸ (h1 ▸ k.isLt)
        set α : ℝ := s - (k.val : ℝ)
        have hα0 : 0 < α := by dsimp [α]; linarith
        have hα1 : α < 1 := by dsimp [α]; linarith
        have hs_decomp : s = (k.val : ℝ) + α := by dsimp [α]; ring
        have hφ_eq : φL s = (((k.val + 1) % L : ℕ) : ℝ) + α := by
          rw [hs_decomp]
          exact hφL_unit k.val hkL α (le_of_lt hα0) hα1
        simp only [ΘParam, if_pos hc, κIdx, dif_pos hc, hφ_eq, Set.mem_Ioo]
        exact ⟨by linarith, by linarith⟩
      · simp only [ΘParam, if_neg hc, κIdx, dif_neg hc, Set.mem_Ioo]
        exact ⟨hs_lo, hs_hi⟩

    refine ⟨hEmb', ?_, ?_, ?_⟩
    · intro Q hQ k
      rw [List.mem_iff_getElem] at hQ
      rcases hQ with ⟨c_idx, hc_lt, rfl⟩
      let c : Fin polys'.length := ⟨c_idx, hc_lt⟩
      rw [hVert0 c k, hVert1 c k]
      exact hR1 (polys[(c0Of c).val]'(c0Of c).isLt) (List.getElem_mem _) (κIdx c k)
    · intro c₁ k c₂ s hs hproj
      rw [hVert0 c₁ k, hCurveTrans c₂ s hs] at hproj
      obtain ⟨hc0_eq, hs_eq⟩ :=
        hR2 (c0Of c₁) (κIdx c₁ k) (c0Of c₂) (ΘParam c₂ s) (hΘ_mem c₂ s hs) hproj
      have hc_eq : c₁ = c₂ := Fin.ext (congrArg (fun x : Fin polys.length => x.val) hc0_eq)
      subst hc_eq
      refine ⟨rfl, ?_⟩
      rw [← hΘ_vert c₁ k] at hs_eq
      have hk_mem : (k.val : ℝ) ∈ Set.Ico (0 : ℝ) ((polys'[c₁.val]'c₁.isLt).length : ℝ) :=
        ⟨Nat.cast_nonneg k.val, Nat.cast_lt.mpr k.isLt⟩
      exact hΘ_inj c₁ s hs (k.val : ℝ) hk_mem hs_eq
    · intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hproj
      obtain ⟨hs₁_Ico, hΘs₁⟩ := hΘ_Ioo i₁ k₁ s₁ hs₁
      obtain ⟨hs₂_Ico, hΘs₂⟩ := hΘ_Ioo i₂ k₂ s₂ hs₂
      have hne0 : ((c0Of i₁).val, ΘParam i₁ s₁) ≠ ((c0Of i₂).val, ΘParam i₂ s₂) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨hval, hθ⟩
        have hi_eq : i₁ = i₂ := Fin.ext hval
        subst hi_eq
        exact hne (Prod.ext rfl (hΘ_inj i₁ s₁ hs₁_Ico s₂ hs₂_Ico hθ))
      rw [hCurveTrans i₁ s₁ hs₁_Ico, hCurveTrans i₂ s₂ hs₂_Ico] at hproj
      obtain ⟨hdet, h3rd⟩ :=
        hR3 (c0Of i₁) (c0Of i₂) (κIdx i₁ k₁) (κIdx i₂ k₂)
          (ΘParam i₁ s₁) hΘs₁ (ΘParam i₂ s₂) hΘs₂ hne0 hproj
      dsimp only at hdet ⊢
      rw [← hVert0 i₁ k₁, ← hVert1 i₁ k₁, ← hVert0 i₂ k₂, ← hVert1 i₂ k₂] at hdet
      refine ⟨hdet, ?_⟩
      intro i₃ s₃ hs₃ hproj₃
      rw [hCurveTrans i₃ s₃ hs₃, hCurveTrans i₁ s₁ hs₁_Ico] at hproj₃
      rcases h3rd (c0Of i₃) (ΘParam i₃ s₃) (hΘ_mem i₃ s₃ hs₃) hproj₃ with
        ⟨hi₃₁, hθ₃₁⟩ | ⟨hi₃₂, hθ₃₂⟩
      · left
        have hi_eq : i₃ = i₁ := Fin.ext (congrArg (fun x : Fin polys.length => x.val) hi₃₁)
        subst hi_eq
        exact ⟨rfl, hΘ_inj i₃ s₃ hs₃ s₁ hs₁_Ico hθ₃₁⟩
      · right
        have hi_eq : i₃ = i₂ := Fin.ext (congrArg (fun x : Fin polys.length => x.val) hi₃₂)
        subst hi_eq
        exact ⟨rfl, hΘ_inj i₃ s₃ hs₃ s₂ hs₂_Ico hθ₃₂⟩

  have movie_trans : ∀ {M₁ M₂ M₃ : CheckerboardLink} {d₁ d₂ : ℤ},
      CheckerboardMovie M₁ M₂ d₁ → CheckerboardMovie M₂ M₃ d₂ →
      CheckerboardMovie M₁ M₃ (d₁ + d₂) := by
    intro M₁ M₂ M₃ d₁ d₂ hm₁
    induction hm₁ with
    | refl M _hM =>
        intro hm₂
        simpa using hm₂
    | step A B C a₁ a₂ hA hB hStep _hRest ih =>
        intro hm₂
        have h := CheckerboardMovie.step A B M₃ a₁ (a₂ + d₂) hA hB hStep (ih hm₂)
        rwa [← add_assoc] at h

  have movie_trans_zero : ∀ {M₁ M₂ M₃ : CheckerboardLink},
      CheckerboardMovie M₁ M₂ 0 → CheckerboardMovie M₂ M₃ 0 →
      CheckerboardMovie M₁ M₃ 0 := by
    intro M₁ M₂ M₃ h₁ h₂
    simpa using movie_trans h₁ h₂

  have reindexed_of_diagram_perm_equiv : ∀ {L₁ L₂ : CheckerboardLink},
      DiagramPermEquiv L₁ L₂ → IsReindexedCheckerboardLink L₁ L₂ := by
    intro L₁ L₂ h
    rcases h with ⟨h1, h2, h3, _, h5, _, h7, _, _, _, _,
      σ_cr, π_arc, σ_free, hBij, hCr, hCC, hPSC, hFRC, hFSC⟩
    exact ⟨h1, h2, h3, h5, h7, σ_cr, π_arc, σ_free, id,
      hBij, rfl, Set.bijOn_id _, hCr, hCC, hPSC, hFRC, hFSC⟩

  have surf_of_len : ∀ (A : List (List R3)),
      A.length = polys₁.length → IsValidSurfLabeling A scs₁ q :=
    fun A hA => ⟨hSurf₁.1.trans hA.symm, hSurf₁.2⟩

  have single_shift_movie :
      ∀ (A : List (List R3)) (hA_len : A.length = polys₁.length)
        (hRegA : IsRegularPolygonalLink A) (j : Fin A.length) (P' : List R3),
        CyclicShiftStep (A[j.val]'j.isLt) P' →
        IsRegularPolygonalLink (A.set j.val P') ∧
          CheckerboardMovie
            (extractCheckerboardLink A scs₁ q)
            (extractCheckerboardLink (A.set j.val P') scs₁ q) 0 := by
    intro A hA_len hRegA j P' hShift
    have hRegB : IsRegularPolygonalLink (A.set j.val P') :=
      cyclic_shift_step_preserves_regular A j P' hRegA hShift
    have hlenAB : A.length = (A.set j.val P').length := List.length_set.symm
    have hOther : ∀ r : Fin A.length, r ≠ j →
        A[r.val]'r.isLt = (A.set j.val P')[r.val]'(hlenAB ▸ r.isLt) := by
      intro r hr
      have hne : j.val ≠ r.val := fun heq => hr (Fin.ext heq.symm)
      exact (List.getElem_set_ne hne (hlenAB ▸ r.isLt)).symm
    have hShift' : CyclicShiftStep (A[j.val]'j.isLt)
        ((A.set j.val P')[j.val]'(hlenAB ▸ j.isLt)) := by
      rw [List.getElem_set_self (hlenAB ▸ j.isLt)]
      exact hShift
    have hSync : CyclicEventExtractionSync A (A.set j.val P') :=
      cyclic_shift_to_cyclic_event_sync A (A.set j.val P') hRegA hRegB hlenAB j hOther hShift'
    have hPerm : DiagramPermEquiv
        (extractCheckerboardLink A scs₁ q)
        (extractCheckerboardLink (A.set j.val P') scs₁ q) :=
      perm_equiv_of_cyclic_event_sync A (A.set j.val P') scs₁ q hSync
    have hMov : CheckerboardMovie
        (extractCheckerboardLink A scs₁ q)
        (extractCheckerboardLink (A.set j.val P') scs₁ q) 0 :=
      hReidx _ _ (hExtValid A scs₁ q hRegA (surf_of_len A hA_len))
        (reindexed_of_diagram_perm_equiv hPerm)
    exact ⟨hRegB, hMov⟩

  have reflTrans_shift_movie :
      ∀ (A : List (List R3)) (hA_len : A.length = polys₁.length)
        (hRegA : IsRegularPolygonalLink A) (j : Fin A.length)
        {P_end : List R3},
        Relation.ReflTransGen CyclicShiftStep (A[j.val]'j.isLt) P_end →
        IsRegularPolygonalLink (A.set j.val P_end) ∧
          CheckerboardMovie
            (extractCheckerboardLink A scs₁ q)
            (extractCheckerboardLink (A.set j.val P_end) scs₁ q) 0 := by
    intro A hA_len hRegA j P_end hRT
    induction hRT with
    | refl =>
        rw [List.set_getElem_self j.isLt]
        exact ⟨hRegA, CheckerboardMovie.refl _ (hExtValid A scs₁ q hRegA (surf_of_len A hA_len))⟩
    | @tail U V _ hUV ih =>
        rcases ih with ⟨hRegU, hMovU⟩
        set A' : List (List R3) := A.set j.val U
        have hA'_len : A'.length = polys₁.length := List.length_set.trans hA_len
        have hj' : j.val < A'.length := by rw [List.length_set]; exact j.isLt
        have hA'_j : A'[j.val]'hj' = U := List.getElem_set_self hj'
        have hShift' : CyclicShiftStep (A'[j.val]'hj') V := by rwa [hA'_j]
        obtain ⟨hRegV', hMovUV'⟩ := single_shift_movie A' hA'_len hRegU ⟨j.val, hj'⟩ V hShift'
        have hSetEq : A'.set j.val V = A.set j.val V := by simp [A']
        rw [hSetEq] at hRegV' hMovUV'
        exact ⟨hRegV', movie_trans_zero hMovU hMovUV'⟩

  let m : ℕ := polys₁.length
  let polys_rot : List (List R3) :=
    List.ofFn (fun j : Fin m =>
      polys₂[(σ.symm j).val]'(Nat.lt_of_lt_of_eq (σ.symm j).isLt hlen.symm))
  have h_rot_len : polys_rot.length = m := List.length_ofFn

  have hRot_j : ∀ j : Fin m,
      Relation.ReflTransGen CyclicShiftStep
        (polys₁[j.val]'j.isLt) (polys_rot[j.val]'(h_rot_len.symm ▸ j.isLt)) := by
    intro j
    have hi₂ : (σ.symm j).val < polys₂.length :=
      Nat.lt_of_lt_of_eq (σ.symm j).isLt hlen.symm
    have h1 := hRot (σ.symm j) hi₂
    have h_lhs : polys₁[(σ (σ.symm j)).val]'(σ (σ.symm j)).isLt = polys₁[j.val]'j.isLt :=
      getElem_congr_list rfl (congrArg Fin.val (σ.apply_symm_apply j)) _ _
    have h_rhs : polys₂[(σ.symm j).val]'hi₂ = polys_rot[j.val]'(h_rot_len.symm ▸ j.isLt) := by
      simp [polys_rot]
    rwa [h_lhs, h_rhs] at h1

  let pref : ℕ → List (List R3) := fun k =>
    List.ofFn (fun j : Fin m =>
      if j.val < k then polys_rot[j.val]'(h_rot_len.symm ▸ j.isLt)
      else polys₁[j.val]'j.isLt)

  have hpref0 : pref 0 = polys₁ := by
    apply List.ext_getElem (by simp [pref, m])
    intro idx h₁ h₂
    simp [pref]

  have hPrefSweep : ∀ k : ℕ, k ≤ m →
      IsRegularPolygonalLink (pref k) ∧
        CheckerboardMovie
          (extractCheckerboardLink polys₁ scs₁ q)
          (extractCheckerboardLink (pref k) scs₁ q) 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        rw [hpref0]
        exact ⟨hReg₁, CheckerboardMovie.refl _ (hExtValid polys₁ scs₁ q hReg₁ hSurf₁)⟩
    | succ k ih =>
        intro hk1
        have hk : k < m := by omega
        obtain ⟨hReg_k, hMov_k⟩ := ih (le_of_lt hk)
        have hpk_len : (pref k).length = m := List.length_ofFn
        let jk : Fin (pref k).length := ⟨k, hpk_len.symm ▸ hk⟩
        have hpk_at_k : (pref k)[jk.val]'jk.isLt = polys₁[k]'hk := by
          simp [pref, jk]
        have hRT_k : Relation.ReflTransGen CyclicShiftStep
            ((pref k)[jk.val]'jk.isLt) (polys_rot[k]'(h_rot_len.symm ▸ hk)) := by
          rw [hpk_at_k]
          exact hRot_j ⟨k, hk⟩
        obtain ⟨hReg_set, hMov_step⟩ :=
          reflTrans_shift_movie (pref k) hpk_len hReg_k jk hRT_k
        have hSet_eq : (pref k).set jk.val (polys_rot[k]'(h_rot_len.symm ▸ hk)) = pref (k + 1) := by
          apply List.ext_getElem (by simp [pref])
          intro idx h₁ h₂
          by_cases hidx : idx = k
          · subst hidx
            have h_lhs : ((pref idx).set idx (polys_rot[idx]'(h_rot_len.symm ▸ hk)))[idx]'h₁ =
                polys_rot[idx]'(h_rot_len.symm ▸ hk) :=
              List.getElem_set_self h₁
            rw [h_lhs]
            simp [pref]
          · have hne : jk.val ≠ idx := Ne.symm hidx
            have h_lhs : ((pref k).set jk.val (polys_rot[k]'(h_rot_len.symm ▸ hk)))[idx]'h₁ =
                (pref k)[idx]'(List.length_set ▸ h₁) :=
              List.getElem_set_ne hne h₁
            rw [h_lhs]
            simp only [pref, List.getElem_ofFn]
            by_cases hlt : idx < k
            · have hlt1 : idx < k + 1 := by omega
              rw [if_pos hlt, if_pos hlt1]
            · have hlt1 : ¬ (idx < k + 1) := by omega
              rw [if_neg hlt, if_neg hlt1]
        rw [hSet_eq] at hReg_set hMov_step
        exact ⟨hReg_set, movie_trans_zero hMov_k hMov_step⟩

  have hpref_m : pref m = polys_rot := by
    apply List.ext_getElem (by simp [pref, h_rot_len])
    intro idx h₁ h₂
    have hidx_m : idx < m := by simpa [pref] using h₁
    simp [pref, hidx_m]

  obtain ⟨hReg_rot, hMov₁⟩ := hPrefSweep m le_rfl
  rw [hpref_m] at hReg_rot hMov₁

  let σ' : Equiv.Perm (Fin polys_rot.length) :=
    (finCongr h_rot_len).trans (σ.trans (finCongr h_rot_len).symm)
  have hσ'_val : ∀ i : Fin polys_rot.length,
      (σ' i).val = (σ (Fin.cast h_rot_len i)).val := by
    intro i
    simp [σ']

  have h_polys₂ : polys₂ = List.ofFn (fun i : Fin polys_rot.length =>
      polys_rot[(σ' i).val]'(σ' i).isLt) := by
    apply List.ext_getElem (by simp [hlen, h_rot_len, m])
    intro idx h₁ h₂
    simp only [List.getElem_ofFn]
    have hidx_rot : idx < polys_rot.length := by omega
    let i_rot : Fin polys_rot.length := ⟨idx, hidx_rot⟩
    let i_m : Fin m := Fin.cast h_rot_len i_rot
    have h1 : polys_rot[(σ' i_rot).val]'(σ' i_rot).isLt =
        polys_rot[(σ i_m).val]'(Nat.lt_of_lt_of_eq (σ i_m).isLt h_rot_len.symm) :=
      getElem_congr_list rfl (hσ'_val i_rot) _ _
    rw [h1]
    simp only [polys_rot, List.getElem_ofFn]
    exact getElem_congr_list rfl
      (congrArg (fun x : Fin m => x.val) (σ.symm_apply_apply i_m)).symm _ _

  have h_scs₂ : scs₂ = List.ofFn (fun i : Fin polys_rot.length =>
      τ (scs₁.getD (σ' i).val 0)) := by
    rw [hscs]
    apply List.ext_getElem (by simp [h_rot_len, m])
    intro idx h₁ h₂
    simp only [List.getElem_ofFn]
    have hidx_rot : idx < polys_rot.length := by simpa using h₂
    rw [hσ'_val ⟨idx, hidx_rot⟩]
    rfl

  have hSync₂ : PermutedPolysExtractionSync polys_rot polys₂ σ' :=
    permuted_polys_ray_crossings_and_events polys_rot polys₂ σ' hReg_rot hReg₂ h_polys₂
  have hReidx₂ : IsReindexedCheckerboardLink
      (extractCheckerboardLink polys_rot scs₁ q)
      (extractCheckerboardLink polys₂ scs₂ q) :=
    reindexed_link_of_extraction_sync polys_rot polys₂ scs₁ scs₂ q σ' τ
      hτ0 hτBij h_polys₂ h_scs₂ hSync₂
  have hMov₂ : CheckerboardMovie
      (extractCheckerboardLink polys_rot scs₁ q)
      (extractCheckerboardLink polys₂ scs₂ q) 0 :=
    hReidx _ _ (hExtValid polys_rot scs₁ q hReg_rot (surf_of_len polys_rot h_rot_len)) hReidx₂
  exact movie_trans_zero hMov₁ hMov₂


theorem saddle_exterior_ray_germ_invariance (polys₁ : List (List R3)) (scs₁ : List ℕ) (q₁ : ℕ)
    (polys₂ : List (List R3)) (scs₂ : List ℕ) (q₂ : ℕ)
    (W : TwoChordSaddleWitness polys₁ scs₁ q₁ polys₂ scs₂ q₂) :
    ∀ x₀ : ℝ × ℝ, x₀ ∉ Metric.closedBall W.p₀ W.r₀ →
      ∀ v : ℝ × ℝ, rayGermColor polys₂ x₀ v = rayGermColor polys₁ x₀ v :=
by
  let westPot : (ℝ × ℝ) → (ℝ × ℝ) → Bool := fun pt q =>
    @decide (pt.1 < W.p₀.1 - W.r₀) (Classical.propDecidable _) &&
      @decide (pt.2 < q.2) (Classical.propDecidable _)
  let adjPairs : List (ℝ × ℝ) → List ((ℝ × ℝ) × (ℝ × ℝ)) := fun L => L.zip L.tail
  let edgesXor : List ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → Bool := fun es pt =>
    es.foldr (fun e acc => bne (rayEdgeCross e.1 e.2 pt) acc) false

  have hMemBall : ∀ q : ℝ × ℝ, q ∈ Metric.closedBall W.p₀ W.r₀ →
      (W.p₀.1 - W.r₀ ≤ q.1 ∧ q.1 ≤ W.p₀.1 + W.r₀) ∧
      (W.p₀.2 - W.r₀ ≤ q.2 ∧ q.2 ≤ W.p₀.2 + W.r₀) := by
    intro q hq
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
      max_le_iff, abs_le, abs_le] at hq
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

  have hNotMemBall : ∀ pt : ℝ × ℝ, pt ∉ Metric.closedBall W.p₀ W.r₀ →
      (W.p₀.1 + W.r₀ < pt.1 ∨ pt.1 < W.p₀.1 - W.r₀) ∨
      (W.p₀.2 + W.r₀ < pt.2 ∨ pt.2 < W.p₀.2 - W.r₀) := by
    intro pt hpt
    rw [Metric.mem_closedBall, not_le, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
      lt_max_iff, lt_abs, lt_abs] at hpt
    rcases hpt with (h1 | h2) | (h3 | h4)
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

  have hXIntBound : ∀ (qa qb pt : ℝ × ℝ),
      qa ∈ Metric.closedBall W.p₀ W.r₀ →
      qb ∈ Metric.closedBall W.p₀ W.r₀ →
      ((qa.2 ≤ pt.2 ∧ pt.2 < qb.2) ∨ (qb.2 ≤ pt.2 ∧ pt.2 < qa.2)) →
      let x_int := qa.1 + (pt.2 - qa.2) * (qb.1 - qa.1) / (qb.2 - qa.2)
      W.p₀.1 - W.r₀ ≤ x_int ∧ x_int ≤ W.p₀.1 + W.r₀ := by
    intro qa qb pt hqa hqb hstrad
    obtain ⟨⟨hqa1_lo, hqa1_hi⟩, _⟩ := hMemBall qa hqa
    obtain ⟨⟨hqb1_lo, hqb1_hi⟩, _⟩ := hMemBall qb hqb
    dsimp only
    set x_int := qa.1 + (pt.2 - qa.2) * (qb.1 - qa.1) / (qb.2 - qa.2)
    rcases hstrad with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hdy : 0 < qb.2 - qa.2 := by linarith
      have hne : qb.2 - qa.2 ≠ 0 := ne_of_gt hdy
      have hid : x_int * (qb.2 - qa.2) = (qb.2 - pt.2) * qa.1 + (pt.2 - qa.2) * qb.1 := by
        dsimp only [x_int]
        rw [add_mul, div_mul_cancel₀ _ hne]
        ring
      exact ⟨by nlinarith, by nlinarith⟩
    · have hdy : 0 < qa.2 - qb.2 := by linarith
      have hne : qb.2 - qa.2 ≠ 0 := by linarith
      have hid : x_int * (qa.2 - qb.2) = (pt.2 - qb.2) * qa.1 + (qa.2 - pt.2) * qb.1 := by
        dsimp only [x_int]
        have hneg : qa.2 - qb.2 = -(qb.2 - qa.2) := by ring
        rw [hneg, mul_neg, add_mul, div_mul_cancel₀ _ hne]
        ring
      exact ⟨by nlinarith, by nlinarith⟩

  have hEdgeCoboundary : ∀ (pt qa qb : ℝ × ℝ),
      pt ∉ Metric.closedBall W.p₀ W.r₀ →
      qa ∈ Metric.closedBall W.p₀ W.r₀ →
      qb ∈ Metric.closedBall W.p₀ W.r₀ →
      rayEdgeCross qa qb pt = bne (westPot pt qa) (westPot pt qb) := by
    intro pt qa qb hOut hqa hqb
    unfold rayEdgeCross
    dsimp only [westPot]
    by_cases hW : pt.1 < W.p₀.1 - W.r₀
    · rw [decide_eq_true hW, Bool.true_and, Bool.true_and]
      by_cases hya : pt.2 < qa.2 <;> by_cases hyb : pt.2 < qb.2
      · rw [decide_eq_true hya, decide_eq_true hyb]
        exact @decide_eq_false _ (Classical.propDecidable _)
          (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ <;> linarith)
      · rw [decide_eq_true hya, decide_eq_false hyb]
        have hstrad : (qa.2 ≤ pt.2 ∧ pt.2 < qb.2) ∨ (qb.2 ≤ pt.2 ∧ pt.2 < qa.2) :=
          Or.inr ⟨le_of_not_gt hyb, hya⟩
        have hx := (hXIntBound qa qb pt hqa hqb hstrad).1
        exact @decide_eq_true _ (Classical.propDecidable _) ⟨hstrad, by linarith⟩
      · rw [decide_eq_false hya, decide_eq_true hyb]
        have hstrad : (qa.2 ≤ pt.2 ∧ pt.2 < qb.2) ∨ (qb.2 ≤ pt.2 ∧ pt.2 < qa.2) :=
          Or.inl ⟨le_of_not_gt hya, hyb⟩
        have hx := (hXIntBound qa qb pt hqa hqb hstrad).1
        exact @decide_eq_true _ (Classical.propDecidable _) ⟨hstrad, by linarith⟩
      · rw [decide_eq_false hya, decide_eq_false hyb]
        exact @decide_eq_false _ (Classical.propDecidable _)
          (by rintro ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ <;> linarith)
    · rw [decide_eq_false hW, Bool.false_and, Bool.false_and]
      refine @decide_eq_false _ (Classical.propDecidable _) ?_
      rintro ⟨hstrad, hx_lt⟩
      obtain ⟨_, hqa2_lo, hqa2_hi⟩ := hMemBall qa hqa
      obtain ⟨_, hqb2_lo, hqb2_hi⟩ := hMemBall qb hqb
      have hx_hi := (hXIntBound qa qb pt hqa hqb hstrad).2
      rcases hNotMemBall pt hOut with (hE | hW') | (hN | hS)
      · linarith
      · exact hW hW'
      · rcases hstrad with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      · rcases hstrad with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

  have hChainXor : ∀ (pt : ℝ × ℝ), pt ∉ Metric.closedBall W.p₀ W.r₀ →
      ∀ (mid : List (ℝ × ℝ)) (u w : ℝ × ℝ),
        u ∈ Metric.closedBall W.p₀ W.r₀ →
        w ∈ Metric.closedBall W.p₀ W.r₀ →
        (∀ q ∈ mid, q ∈ Metric.closedBall W.p₀ W.r₀) →
        edgesXor (adjPairs (u :: (mid ++ [w]))) pt = bne (westPot pt u) (westPot pt w) := by
    intro pt hOut mid
    induction mid with
    | nil =>
        intro u w hu hw _
        change bne (rayEdgeCross u w pt) false = _
        rw [Bool.bne_false]
        exact hEdgeCoboundary pt u w hOut hu hw
    | cons q tl ih =>
        intro u w hu hw hmid
        have hq : q ∈ Metric.closedBall W.p₀ W.r₀ := hmid q (by simp)
        have htl : ∀ z ∈ tl, z ∈ Metric.closedBall W.p₀ W.r₀ :=
          fun z hz => hmid z (by simp [hz])
        change bne (rayEdgeCross u q pt) (edgesXor (adjPairs (q :: (tl ++ [w]))) pt) = _
        rw [hEdgeCoboundary pt u q hOut hu hq, ih q w hq hw htl]
        cases westPot pt u <;> cases westPot pt q <;> cases westPot pt w <;> rfl

  have hAdjSplit : ∀ (L₁ L₂ : List (ℝ × ℝ)) (x : ℝ × ℝ),
      adjPairs (L₁ ++ [x] ++ L₂) = adjPairs (L₁ ++ [x]) ++ adjPairs ([x] ++ L₂) := by
    intro L₁ L₂ x
    induction L₁ with
    | nil => rfl
    | cons a tl ih =>
        cases tl with
        | nil => rfl
        | cons b tl' =>
            change (a, b) :: adjPairs ((b :: tl') ++ [x] ++ L₂) =
              (a, b) :: (adjPairs ((b :: tl') ++ [x]) ++ adjPairs ([x] ++ L₂))
            exact congrArg ((a, b) :: ·) ih

  have hRangeSuccMap : ∀ m : ℕ, List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        calc List.range (m + 1 + 1)
            = List.range (m + 1) ++ [m + 1] := List.range_succ
          _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ih]
          _ = 0 :: ((List.range m).map (· + 1) ++ [m + 1]) := rfl
          _ = 0 :: ((List.range m ++ [m]).map (· + 1)) := by rw [List.map_append]; rfl
          _ = 0 :: (List.range (m + 1)).map (· + 1) := by rw [← List.range_succ]

  have hAdjEqRange : ∀ L : List (ℝ × ℝ),
      adjPairs L = (List.range (L.length - 1)).map (fun k =>
        (L.getD k (0, 0), L.getD (k + 1) (0, 0))) := by
    intro L
    induction L with
    | nil => rfl
    | cons a tl ih =>
        cases tl with
        | nil => rfl
        | cons b tl' =>
            have hlen1 : (a :: b :: tl').length - 1 = tl'.length + 1 := rfl
            have hlen2 : (b :: tl').length - 1 = tl'.length := rfl
            rw [hlen1, hRangeSuccMap tl'.length]
            rw [hlen2] at ih
            change (a, b) :: adjPairs (b :: tl') =
              (a, b) :: ((List.range tl'.length).map (· + 1)).map
                (fun k => ((a :: b :: tl').getD k (0, 0), (a :: b :: tl').getD (k + 1) (0, 0)))
            rw [ih, List.map_map]
            rfl

  have hGetDAppendLeft : ∀ {α : Type} (xs ys : List α) (d : α) (k : ℕ),
      k < xs.length → (xs ++ ys).getD k d = xs.getD k d := by
    intro α xs ys d k hk
    rw [List.getD_eq_getElem _ d (by simp; omega), List.getD_eq_getElem _ d hk,
      List.getElem_append_left hk]

  have hGetDAppendEnd : ∀ {α : Type} (xs : List α) (y d : α),
      (xs ++ [y]).getD xs.length d = y := by
    intro α xs y d
    induction xs with
    | nil => rfl
    | cons _ tl ih => exact ih

  have hGetDMapXY : ∀ (P : List R3) (k : ℕ),
      k < P.length → (P.map projXY).getD k (0, 0) = projXY (P.getD k 0) := by
    intro P k hk
    rw [List.getD_eq_getElem _ (0, 0) (by simp [hk]), List.getD_eq_getElem _ 0 hk, List.getElem_map]

  have hPolyEdgesEq : ∀ P : List R3, 1 ≤ P.length →
      polyEdges2D P = adjPairs (P.map projXY ++ [projXY (P.getD 0 0)]) := by
    intro P hP
    unfold polyEdges2D
    rw [hAdjEqRange]
    have hlen : (P.map projXY ++ [projXY (P.getD 0 0)]).length - 1 = P.length := by simp
    rw [hlen]
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    have h1 : (P.map projXY ++ [projXY (P.getD 0 0)]).getD k (0, 0) = projXY (P.getD k 0) := by
      rw [hGetDAppendLeft (P.map projXY) _ (0, 0) k (by simp [hk]), hGetDMapXY P k hk]
    have h2 : (P.map projXY ++ [projXY (P.getD 0 0)]).getD (k + 1) (0, 0) =
        projXY (P.getD ((k + 1) % P.length) 0) := by
      by_cases hk1 : k + 1 < P.length
      · rw [Nat.mod_eq_of_lt hk1,
          hGetDAppendLeft (P.map projXY) _ (0, 0) (k + 1) (by simp [hk1]),
          hGetDMapXY P (k + 1) hk1]
      · have hkeq : k + 1 = P.length := by omega
        rw [hkeq, Nat.mod_self]
        have hlen_map : P.length = (P.map projXY).length := (List.length_map _).symm
        rw [hlen_map, hGetDAppendEnd]
    rw [h1, h2]

  have hSplitLast : ∀ P : List R3, 1 ≤ P.length →
      ∃ init : List (ℝ × ℝ), P.map projXY = init ++ [projXY (P.getD (P.length - 1) 0)] := by
    intro P hP
    have hlast : (P.map projXY).getD (P.length - 1) (0, 0) = projXY (P.getD (P.length - 1) 0) :=
      hGetDMapXY P (P.length - 1) (by omega)
    rw [← hlast]
    have hlen : 1 ≤ (P.map projXY).length := by simp; omega
    have hlen_eq : P.length = (P.map projXY).length := (List.length_map _).symm
    rw [hlen_eq]
    generalize P.map projXY = L at hlen ⊢
    induction L with
    | nil => simp at hlen
    | cons x tl ih =>
        cases tl with
        | nil => exact ⟨[], rfl⟩
        | cons y tl' =>
            obtain ⟨init', hinit'⟩ := ih (by simp)
            exact ⟨x :: init', congrArg (x :: ·) hinit'⟩

  have hSplitHead : ∀ P : List R3, 1 ≤ P.length →
      ∃ tail : List (ℝ × ℝ), P.map projXY = [projXY (P.getD 0 0)] ++ tail := by
    intro P hP
    cases P with
    | nil => simp at hP
    | cons x tl => exact ⟨tl.map projXY, rfl⟩

  have hOneChord : ∀ (U D : List R3), 1 ≤ U.length →
      polyEdges2D (U ++ D) =
        adjPairs (U.map projXY) ++
          adjPairs (projXY (U.getD (U.length - 1) 0) :: (D.map projXY ++ [projXY (U.getD 0 0)])) := by
    intro U D hU
    have hUD : 1 ≤ (U ++ D).length := by simp; omega
    have h0 : (U ++ D).getD 0 0 = U.getD 0 0 := hGetDAppendLeft U D 0 0 (by omega)
    obtain ⟨initU, hinitU⟩ := hSplitLast U hU
    rw [hPolyEdgesEq (U ++ D) hUD, h0, List.map_append]
    have hassoc : U.map projXY ++ D.map projXY ++ [projXY (U.getD 0 0)] =
        initU ++ [projXY (U.getD (U.length - 1) 0)] ++ (D.map projXY ++ [projXY (U.getD 0 0)]) := by
      rw [hinitU]; simp [List.append_assoc]
    rw [hassoc, hAdjSplit, ← hinitU]
    rfl

  have hTwoChord : ∀ (A B C₁ C₂ : List R3), 1 ≤ A.length → 1 ≤ B.length →
      polyEdges2D (A ++ C₁ ++ B ++ C₂) =
        adjPairs (A.map projXY) ++
          (adjPairs (projXY (A.getD (A.length - 1) 0) :: (C₁.map projXY ++ [projXY (B.getD 0 0)])) ++
            (adjPairs (B.map projXY) ++
              adjPairs (projXY (B.getD (B.length - 1) 0) :: (C₂.map projXY ++ [projXY (A.getD 0 0)])))) := by
    intro A B C₁ C₂ hA hB
    set a₀ := projXY (A.getD 0 0)
    set a₁ := projXY (A.getD (A.length - 1) 0)
    set b₀ := projXY (B.getD 0 0)
    set b₁ := projXY (B.getD (B.length - 1) 0)
    have hQ : 1 ≤ (A ++ C₁ ++ B ++ C₂).length := by simp; omega
    have h0 : (A ++ C₁ ++ B ++ C₂).getD 0 0 = A.getD 0 0 := by
      simpa [List.append_assoc] using hGetDAppendLeft A (C₁ ++ B ++ C₂) 0 0 (by omega)
    obtain ⟨initA, hinitA⟩ := hSplitLast A hA
    obtain ⟨tailB, htailB⟩ := hSplitHead B hB
    obtain ⟨initB, hinitB⟩ := hSplitLast B hB
    rw [hPolyEdgesEq (A ++ C₁ ++ B ++ C₂) hQ, h0]
    simp only [List.map_append]
    have hs1 : A.map projXY ++ C₁.map projXY ++ B.map projXY ++ C₂.map projXY ++ [a₀] =
        initA ++ [a₁] ++ (C₁.map projXY ++ B.map projXY ++ C₂.map projXY ++ [a₀]) := by
      rw [hinitA]
      simp only [a₁, List.append_assoc, List.cons_append, List.nil_append]
    rw [hs1, hAdjSplit, ← hinitA]
    have hs2 : [a₁] ++ (C₁.map projXY ++ B.map projXY ++ C₂.map projXY ++ [a₀]) =
        ([a₁] ++ C₁.map projXY) ++ [b₀] ++ (tailB ++ C₂.map projXY ++ [a₀]) := by
      rw [htailB]
      simp only [b₀, List.append_assoc, List.cons_append, List.nil_append]
    rw [hs2, hAdjSplit]
    have hs3 : [b₀] ++ (tailB ++ C₂.map projXY ++ [a₀]) =
        initB ++ [b₁] ++ (C₂.map projXY ++ [a₀]) := by
      have hb_eq : [b₀] ++ tailB = initB ++ [b₁] := htailB.symm.trans hinitB
      calc [b₀] ++ (tailB ++ C₂.map projXY ++ [a₀])
          = ([b₀] ++ tailB) ++ (C₂.map projXY ++ [a₀]) := by
              simp only [List.append_assoc, List.cons_append, List.nil_append]
        _ = initB ++ [b₁] ++ (C₂.map projXY ++ [a₀]) := by rw [hb_eq]
    rw [hs3, hAdjSplit, ← hinitB]
    rfl

  have hFilterOdd : ∀ (es : List ((ℝ × ℝ) × (ℝ × ℝ))) (p : ((ℝ × ℝ) × (ℝ × ℝ)) → Bool),
      ((es.filter p).length % 2 == 1) = es.foldr (fun e acc => bne (p e) acc) false := by
    intro es p
    induction es with
    | nil => rfl
    | cons e tl ih =>
        cases hp : p e
        · simp only [List.filter, List.foldr, hp, Bool.false_bne]
          exact ih
        · simp only [List.filter, List.foldr, hp, List.length_cons]
          rw [← ih]
          set m := (tl.filter p).length
          have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
          rcases hm with hm0 | hm1
          · have hm1' : (m + 1) % 2 = 1 := by omega
            rw [hm0, hm1']; rfl
          · have hm0' : (m + 1) % 2 = 0 := by omega
            rw [hm1, hm0']; rfl

  have hRayEqXor : ∀ (polys : List (List R3)) (pt : ℝ × ℝ),
      rayColor polys pt = edgesXor (linkEdges2D polys) pt := by
    intro polys pt
    unfold rayColor
    exact hFilterOdd (linkEdges2D polys) (fun e => rayEdgeCross e.1 e.2 pt)

  have hXorAppend : ∀ (es₁ es₂ : List ((ℝ × ℝ) × (ℝ × ℝ))) (pt : ℝ × ℝ),
      edgesXor (es₁ ++ es₂) pt = bne (edgesXor es₁ pt) (edgesXor es₂ pt) := by
    intro es₁ es₂ pt
    induction es₁ with
    | nil =>
        change edgesXor es₂ pt = bne false (edgesXor es₂ pt)
        cases edgesXor es₂ pt <;> rfl
    | cons e tl ih =>
        change bne (rayEdgeCross e.1 e.2 pt) (edgesXor (tl ++ es₂) pt) =
          bne (bne (rayEdgeCross e.1 e.2 pt) (edgesXor tl pt)) (edgesXor es₂ pt)
        rw [ih]
        cases rayEdgeCross e.1 e.2 pt <;> cases edgesXor tl pt <;> cases edgesXor es₂ pt <;> rfl

  have hA_len : 1 ≤ W.extA.length := by have := W.hextA; omega
  have hB_len : 1 ≤ W.extB.length := by have := W.hextB; omega
  set a₀ := projXY (W.extA.getD 0 0)
  set a₁ := projXY (W.extA.getD (W.extA.length - 1) 0)
  set b₀ := projXY (W.extB.getD 0 0)
  set b₁ := projXY (W.extB.getD (W.extB.length - 1) 0)
  have ha₀_ball : a₀ ∈ Metric.closedBall W.p₀ W.r₀ := W.hBallVerts _ (by simp)
  have ha₁_ball : a₁ ∈ Metric.closedBall W.p₀ W.r₀ := W.hBallVerts _ (by simp)
  have hb₀_ball : b₀ ∈ Metric.closedBall W.p₀ W.r₀ := W.hBallVerts _ (by simp)
  have hb₁_ball : b₁ ∈ Metric.closedBall W.p₀ W.r₀ := W.hBallVerts _ (by simp)

  have hSwap : ∀ (D₁ D₂ C₁ C₂ : List R3) (pt : ℝ × ℝ),
      pt ∉ Metric.closedBall W.p₀ W.r₀ →
      (∀ q ∈ D₁.map projXY, q ∈ Metric.closedBall W.p₀ W.r₀) →
      (∀ q ∈ D₂.map projXY, q ∈ Metric.closedBall W.p₀ W.r₀) →
      (∀ q ∈ C₁.map projXY, q ∈ Metric.closedBall W.p₀ W.r₀) →
      (∀ q ∈ C₂.map projXY, q ∈ Metric.closedBall W.p₀ W.r₀) →
      rayColor ([W.extA ++ C₁ ++ W.extB ++ C₂] ++ W.bgPolys) pt =
        rayColor ([W.extA ++ D₁, W.extB ++ D₂] ++ W.bgPolys) pt := by
    intro D₁ D₂ C₁ C₂ pt hOut hD₁ hD₂ hC₁ hC₂
    rw [hRayEqXor, hRayEqXor]
    have hL_two : linkEdges2D ([W.extA ++ C₁ ++ W.extB ++ C₂] ++ W.bgPolys) =
        polyEdges2D (W.extA ++ C₁ ++ W.extB ++ C₂) ++ linkEdges2D W.bgPolys := by
      simp [linkEdges2D]
    have hL_one : linkEdges2D ([W.extA ++ D₁, W.extB ++ D₂] ++ W.bgPolys) =
        polyEdges2D (W.extA ++ D₁) ++ (polyEdges2D (W.extB ++ D₂) ++ linkEdges2D W.bgPolys) := by
      simp [linkEdges2D]
    rw [hL_two, hL_one,
      hTwoChord W.extA W.extB C₁ C₂ hA_len hB_len,
      hOneChord W.extA D₁ hA_len,
      hOneChord W.extB D₂ hB_len]
    repeat rw [hXorAppend]
    rw [hChainXor pt hOut (C₁.map projXY) a₁ b₀ ha₁_ball hb₀_ball hC₁,
      hChainXor pt hOut (C₂.map projXY) b₁ a₀ hb₁_ball ha₀_ball hC₂,
      hChainXor pt hOut (D₁.map projXY) a₁ a₀ ha₁_ball ha₀_ball hD₁,
      hChainXor pt hOut (D₂.map projXY) b₁ b₀ hb₁_ball hb₀_ball hD₂]
    generalize edgesXor (adjPairs (W.extA.map projXY)) pt = xA
    generalize edgesXor (adjPairs (W.extB.map projXY)) pt = xB
    generalize edgesXor (linkEdges2D W.bgPolys) pt = xBg
    generalize westPot pt a₁ = pa₁
    generalize westPot pt a₀ = pa₀
    generalize westPot pt b₁ = pb₁
    generalize westPot pt b₀ = pb₀
    cases xA <;> cases xB <;> cases xBg <;> cases pa₁ <;> cases pa₀ <;> cases pb₁ <;> cases pb₀ <;> rfl

  have hMapAB : ∀ q ∈ W.chAB.map projXY, q ∈ Metric.closedBall W.p₀ W.r₀ := by
    intro q hq; rcases List.mem_map.mp hq with ⟨u, hu, rfl⟩; exact W.hBallVerts u (by simp [hu])
  have hMapCD : ∀ q ∈ W.chCD.map projXY, q ∈ Metric.closedBall W.p₀ W.r₀ := by
    intro q hq; rcases List.mem_map.mp hq with ⟨u, hu, rfl⟩; exact W.hBallVerts u (by simp [hu])
  have hMapAD : ∀ q ∈ W.chAD.map projXY, q ∈ Metric.closedBall W.p₀ W.r₀ := by
    intro q hq; rcases List.mem_map.mp hq with ⟨u, hu, rfl⟩; exact W.hBallVerts u (by simp [hu])
  have hMapCB : ∀ q ∈ W.chCB.map projXY, q ∈ Metric.closedBall W.p₀ W.r₀ := by
    intro q hq; rcases List.mem_map.mp hq with ⟨u, hu, rfl⟩; exact W.hBallVerts u (by simp [hu])

  have hRayExtEq : ∀ pt : ℝ × ℝ, pt ∉ Metric.closedBall W.p₀ W.r₀ →
      rayColor polys₂ pt = rayColor polys₁ pt := by
    intro pt hOut
    rcases W.htop with ⟨_, _, _, _, hP₁, hP₂, _⟩ | ⟨_, _, _, hP₁, hP₂, _⟩
    · exact (congrArg (fun P => rayColor P pt) hP₂).trans
        ((hSwap W.chAB W.chCD W.chAD W.chCB pt hOut hMapAB hMapCD hMapAD hMapCB).trans
          (congrArg (fun P => rayColor P pt) hP₁).symm)
    · exact (congrArg (fun P => rayColor P pt) hP₂).trans
        ((hSwap W.chCB W.chAD W.chCD W.chAB pt hOut hMapCB hMapAD hMapCD hMapAB).symm.trans
          (congrArg (fun P => rayColor P pt) hP₁).symm)

  intro x₀ hx₀ v
  have hDistGt : W.r₀ < dist x₀ W.p₀ := by
    rw [Metric.mem_closedBall, not_le] at hx₀
    exact hx₀
  set Δ : ℝ := dist x₀ W.p₀ - W.r₀
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; linarith
  set M : ℝ := max |v.1| |v.2| + 1
  have hM_ge1 : 1 ≤ M := by
    dsimp only [M]
    have h0 : (0 : ℝ) ≤ max |v.1| |v.2| := le_trans (abs_nonneg v.1) (le_max_left _ _)
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  set δ₁ : ℝ := Δ / M
  have hδ₁_pos : 0 < δ₁ := div_pos hΔ_pos hM_pos

  have hSegOut : ∀ ε ∈ Set.Ioo (0 : ℝ) δ₁,
      (x₀.1 + ε * v.1, x₀.2 + ε * v.2) ∉ Metric.closedBall W.p₀ W.r₀ := by
    intro ε ⟨hε_pos, hε_lt⟩
    set x_ε : ℝ × ℝ := (x₀.1 + ε * v.1, x₀.2 + ε * v.2)
    have hCoordLt : ∀ (c d : ℝ), |d| ≤ max |v.1| |v.2| → dist c (c + ε * d) < Δ := by
      intro c d hd_le
      rw [Real.dist_eq]
      have hsub : c - (c + ε * d) = -(ε * d) := by ring
      rw [hsub, abs_neg, abs_mul, abs_of_pos hε_pos]
      have hd_lt : |d| < M := by dsimp only [M]; linarith
      have h1 : ε * |d| < ε * M := mul_lt_mul_of_pos_left hd_lt hε_pos
      have h2 : ε * M < δ₁ * M := mul_lt_mul_of_pos_right hε_lt hM_pos
      have h3 : δ₁ * M = Δ := div_mul_cancel₀ Δ (ne_of_gt hM_pos)
      linarith
    have hDistLt : dist x₀ x_ε < Δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hCoordLt x₀.1 v.1 (le_max_left _ _), hCoordLt x₀.2 v.2 (le_max_right _ _)⟩
    have hTri : dist x₀ W.p₀ ≤ dist x₀ x_ε + dist x_ε W.p₀ := dist_triangle x₀ x_ε W.p₀
    rw [Metric.mem_closedBall, not_le]
    dsimp only [Δ] at hDistLt
    linarith

  unfold rayGermColor
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨min δ δ₁, lt_min hδ hδ₁_pos, ?_⟩
    intro ε hε
    have hε_δ : ε ∈ Set.Ioo (0 : ℝ) δ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    have hε_δ₁ : ε ∈ Set.Ioo (0 : ℝ) δ₁ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
    rw [← hRayExtEq _ (hSegOut ε hε_δ₁)]
    exact h ε hε_δ
  · rintro ⟨δ, hδ, h⟩
    refine ⟨min δ δ₁, lt_min hδ hδ₁_pos, ?_⟩
    intro ε hε
    have hε_δ : ε ∈ Set.Ioo (0 : ℝ) δ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    have hε_δ₁ : ε ∈ Set.Ioo (0 : ℝ) δ₁ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
    rw [hRayExtEq _ (hSegOut ε hε_δ₁)]
    exact h ε hε_δ

