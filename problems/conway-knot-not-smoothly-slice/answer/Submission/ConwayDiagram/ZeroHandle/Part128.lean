import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part127

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2eas_slit_sector_link_paths_and_cycles : ∀ (N_sd : ℕ) (tris_sd : List (CombTri N_sd)) (cyc_m_sd cyc_p_sd γ_seam : List (Fin N_sd)),
      IsCut2EASCombSeamCut N_sd tris_sd cyc_m_sd cyc_p_sd γ_seam →
      IsCut2EASLinkAndSlotSpec tris_sd cyc_m_sd cyc_p_sd γ_seam →
      IsCut2EASSlitLinkDecomp tris_sd cyc_m_sd cyc_p_sd γ_seam :=
by
  intro N_sd tris_sd cyc_m_sd cyc_p_sd γ_seam hCut hSlot
  rcases hCut with ⟨hAnn, hG5, hNodupG, hG0, hGM, hGEdges, _, _⟩
  rcases hAnn with ⟨_, _, _, hTriDist, _, _, hLm3, hLp3, hNodupM, hNodupP, hDisjMP, _⟩
  rcases hSlot with ⟨hOrigLift, _, _, hOffCutConst, hIntLink,
    hSpecV0, hSpecVM, hSpecSeam, hSpecEast, hSpecWest⟩

  let M : ℕ := γ_seam.length - 1
  let L_p : ℕ := cyc_p_sd.length
  let L_m : ℕ := cyc_m_sd.length
  let K : ℕ := 2 * M + L_p + L_m
  let N_D : ℕ := N_sd + K
  let tris_D : List (Finset (Fin N_D)) := cut2easTrisD tris_sd cyc_m_sd cyc_p_sd γ_seam
  let lift : Fin N_sd → Fin N_sd → Fin N_D :=
    cut2easLiftCorner tris_sd cyc_m_sd cyc_p_sd γ_seam
  let orig : Fin N_D → Fin N_sd :=
    cut2easOrig cyc_m_sd cyc_p_sd γ_seam

  have hM_def : M = γ_seam.length - 1 := rfl
  have hLp_def : L_p = cyc_p_sd.length := rfl
  have hLm_def : L_m = cyc_m_sd.length := rfl
  have hK_def : K = 2 * M + L_p + L_m := rfl
  have hM4 : 4 ≤ M := by omega
  have hG_pos : 0 < γ_seam.length := by omega
  have hLm_pos : 0 < cyc_m_sd.length := by omega
  have hLp_pos : 0 < cyc_p_sd.length := by omega
  have hK_ge14 : 14 ≤ K := by omega
  have hK_pos : 0 < K := by omega
  have hLenAll : 5 ≤ γ_seam.length ∧ 3 ≤ cyc_m_sd.length ∧ 3 ≤ cyc_p_sd.length :=
    ⟨hG5, hLm3, hLp3⟩

  
  have hModSucc : ∀ {n x : ℕ}, x < n → (x + 1) % n = if x + 1 = n then 0 else x + 1 := by
    intro n x hx
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hModPred : ∀ {n x : ℕ}, 0 < n → x < n →
      (x + n - 1) % n = if x = 0 then n - 1 else x - 1 := by
    intro n x hn hx
    split_ifs with h
    · subst h
      simp only [zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · have h1 : x + n - 1 = (x - 1) + n := by omega
      rw [h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hGetEq : ∀ {xs : List (Fin N_sd)} {i₁ i₂ : ℕ} (h₁ : i₁ < xs.length) (h₂ : i₂ < xs.length),
      i₁ = i₂ → xs[i₁]'h₁ = xs[i₂]'h₂ := by
    rintro xs i₁ _ h₁ h₂ rfl
    rfl
  have hFinCast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (i : ℕ) (hi : i < n₁),
      (Fin.cast h ⟨i, hi⟩).val = i := fun _ _ _ => rfl

  have hOrigCast : ∀ u : Fin N_sd, orig (Fin.castAdd K u) = u := by
    intro u
    unfold orig cut2easOrig
    exact Fin.addCases_left u
  have hOrigNat : ∀ m : Fin K,
      orig (Fin.natAdd N_sd m) = cut2easBdryOrig cyc_m_sd cyc_p_sd γ_seam m := by
    intro m
    unfold orig cut2easOrig
    exact Fin.addCases_right m

  have hLiftOff : ∀ u x : Fin N_sd,
      u ∉ cyc_m_sd → u ∉ cyc_p_sd → u ∉ γ_seam → lift u x = Fin.castAdd K u := by
    intro u x huM huP huG
    have hv0 : u ≠ γ_seam[0]'hG_pos := fun h => huG (h ▸ List.getElem_mem hG_pos)
    have hvM : u ≠ γ_seam[M]'(by omega) := fun h => huG (h ▸ List.getElem_mem (by omega))
    unfold lift cut2easLiftCorner
    dsimp only
    rw [dif_pos hLenAll, dif_neg hv0, dif_neg hvM, dif_neg huG, dif_neg huP, dif_neg huM]

  have hArrowSymm : ∀ v x y : Fin N_sd,
      (x, y) ∈ combLinkArrows tris_sd v → (y, v) ∈ combLinkArrows tris_sd x := by
    intro v x y hmem
    unfold combLinkArrows at hmem ⊢
    rcases List.mem_filterMap.mp hmem with ⟨t, ht, hopt⟩
    obtain ⟨h12, h23, h31⟩ := hTriDist t ht
    refine List.mem_filterMap.mpr ⟨t, ht, ?_⟩
    by_cases hv1 : v = t.1
    · rw [if_pos hv1] at hopt
      rcases Prod.mk.inj (Option.some.inj hopt) with ⟨hx, hy⟩
      subst hx; subst hy
      rw [if_neg h12.symm, if_pos rfl, hv1]
    · rw [if_neg hv1] at hopt
      by_cases hv2 : v = t.2.1
      · rw [if_pos hv2] at hopt
        rcases Prod.mk.inj (Option.some.inj hopt) with ⟨hx, hy⟩
        subst hx; subst hy
        rw [if_neg h31, if_neg h23.symm, if_pos rfl, hv2]
      · rw [if_neg hv2] at hopt
        by_cases hv3 : v = t.2.2
        · rw [if_pos hv3] at hopt
          rcases Prod.mk.inj (Option.some.inj hopt) with ⟨hx, hy⟩
          subst hx; subst hy
          rw [if_pos rfl, hv3]
        · rw [if_neg hv3] at hopt
          cases hopt

  
  have hSdiff1 : ∀ {w₁ w₂ w₃ : Fin N_D}, w₁ ≠ w₂ → w₃ ≠ w₁ →
      ({w₁, w₂, w₃} : Finset (Fin N_D)) \ {w₁} = {w₂, w₃} := by
    intro w₁ w₂ w₃ h12 h31
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), h12.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), h31⟩
  have hSdiff2 : ∀ {w₁ w₂ w₃ : Fin N_D}, w₁ ≠ w₂ → w₂ ≠ w₃ →
      ({w₁, w₂, w₃} : Finset (Fin N_D)) \ {w₂} = {w₃, w₁} := by
    intro w₁ w₂ w₃ h12 h23
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inr rfl
      · exact absurd rfl hne
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr rfl), h23.symm⟩
      · exact ⟨Or.inl rfl, h12⟩
  have hSdiff3 : ∀ {w₁ w₂ w₃ : Fin N_D}, w₂ ≠ w₃ → w₃ ≠ w₁ →
      ({w₁, w₂, w₃} : Finset (Fin N_D)) \ {w₃} = {w₁, w₂} := by
    intro w₁ w₂ w₃ h23 h31
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hne
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, h31.symm⟩
      · exact ⟨Or.inr (Or.inl rfl), h23⟩

  have hLkFilterMap : ∀ (w₀ : Fin N_D) (T : List (CombTri N_sd)),
      (∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      (((T.map (cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam)).filter
        (fun f => decide (w₀ ∈ f))).map (fun f => f \ {w₀})) =
      (((combLinkArrows T (orig w₀)).filter (fun p => decide (lift (orig w₀) p.1 = w₀))).map
        (fun p => ({lift p.1 p.2, lift p.2 (orig w₀)} : Finset (Fin N_D)))) := by
    intro w₀ T hTDist
    induction T with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨h12, h23, h31⟩ := hTDist t List.mem_cons_self
      have htsDist : ∀ t' ∈ ts, t'.1 ≠ t'.2.1 ∧ t'.2.1 ≠ t'.2.2 ∧ t'.2.2 ≠ t'.1 :=
        fun t' ht' => hTDist t' (List.mem_cons_of_mem t ht')
      let w₁ : Fin N_D := lift t.1 t.2.1
      let w₂ : Fin N_D := lift t.2.1 t.2.2
      let w₃ : Fin N_D := lift t.2.2 t.1
      have hw12 : w₁ ≠ w₂ := fun h =>
        h12 (by simpa [w₁, w₂, orig, lift, hOrigLift] using congrArg orig h)
      have hw23 : w₂ ≠ w₃ := fun h =>
        h23 (by simpa [w₂, w₃, orig, lift, hOrigLift] using congrArg orig h)
      have hw31 : w₃ ≠ w₁ := fun h =>
        h31 (by simpa [w₃, w₁, orig, lift, hOrigLift] using congrArg orig h)
      have hSlit : cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam t =
          ({w₁, w₂, w₃} : Finset (Fin N_D)) := rfl
      by_cases hv1 : orig w₀ = t.1
      · have hCLA : combLinkArrows (t :: ts) (orig w₀) =
            (t.2.1, t.2.2) :: combLinkArrows ts (orig w₀) := by
          unfold combLinkArrows
          simp only [List.filterMap_cons, eq_true hv1, ↓reduceIte]
        have hw0_ne2 : w₀ ≠ w₂ := fun h =>
          h12 (hv1.symm.trans ((congrArg orig h).trans (hOrigLift t.2.1 t.2.2)))
        have hw0_ne3 : w₀ ≠ w₃ := fun h =>
          h31.symm (hv1.symm.trans ((congrArg orig h).trans (hOrigLift t.2.2 t.1)))
        by_cases hw : w₁ = w₀
        · have hmem : decide (w₀ ∈ ({w₁, w₂, w₃} : Finset (Fin N_D))) = true :=
            decide_eq_true (by simp [hw])
          have hcond : decide (lift (orig w₀) t.2.1 = w₀) = true :=
            decide_eq_true (by simpa [hv1, w₁] using hw)
          rw [List.map_cons, hSlit, hCLA]
          simp only [List.filter_cons, hmem, hcond, ↓reduceIte, List.map_cons]
          congr 1
          · rw [hv1, ← hw, hSdiff1 hw12 hw31]
          · exact ih htsDist
        · have hnmem : decide (w₀ ∈ ({w₁, w₂, w₃} : Finset (Fin N_D))) = false := by
            refine decide_eq_false ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨Ne.symm hw, hw0_ne2, hw0_ne3⟩
          have hncond : decide (lift (orig w₀) t.2.1 = w₀) = false :=
            decide_eq_false (by simpa [hv1, w₁] using hw)
          rw [List.map_cons, hSlit, hCLA]
          simp only [List.filter_cons, hnmem, hncond, Bool.false_eq_true, ↓reduceIte]
          exact ih htsDist
      · by_cases hv2 : orig w₀ = t.2.1
        · have hCLA : combLinkArrows (t :: ts) (orig w₀) =
              (t.2.2, t.1) :: combLinkArrows ts (orig w₀) := by
            unfold combLinkArrows
            simp only [List.filterMap_cons, eq_false hv1, eq_true hv2, ↓reduceIte]
          have hw0_ne1 : w₀ ≠ w₁ := fun h =>
            h12.symm (hv2.symm.trans ((congrArg orig h).trans (hOrigLift t.1 t.2.1)))
          have hw0_ne3 : w₀ ≠ w₃ := fun h =>
            h23 (hv2.symm.trans ((congrArg orig h).trans (hOrigLift t.2.2 t.1)))
          by_cases hw : w₂ = w₀
          · have hmem : decide (w₀ ∈ ({w₁, w₂, w₃} : Finset (Fin N_D))) = true :=
              decide_eq_true (by simp [hw])
            have hcond : decide (lift (orig w₀) t.2.2 = w₀) = true :=
              decide_eq_true (by simpa [hv2, w₂] using hw)
            rw [List.map_cons, hSlit, hCLA]
            simp only [List.filter_cons, hmem, hcond, ↓reduceIte, List.map_cons]
            congr 1
            · rw [hv2, ← hw, hSdiff2 hw12 hw23]
            · exact ih htsDist
          · have hnmem : decide (w₀ ∈ ({w₁, w₂, w₃} : Finset (Fin N_D))) = false := by
              refine decide_eq_false ?_
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hw0_ne1, Ne.symm hw, hw0_ne3⟩
            have hncond : decide (lift (orig w₀) t.2.2 = w₀) = false :=
              decide_eq_false (by simpa [hv2, w₂] using hw)
            rw [List.map_cons, hSlit, hCLA]
            simp only [List.filter_cons, hnmem, hncond, Bool.false_eq_true, ↓reduceIte]
            exact ih htsDist
        · by_cases hv3 : orig w₀ = t.2.2
          · have hCLA : combLinkArrows (t :: ts) (orig w₀) =
                (t.1, t.2.1) :: combLinkArrows ts (orig w₀) := by
              unfold combLinkArrows
              simp only [List.filterMap_cons, eq_false hv1, eq_false hv2, eq_true hv3, ↓reduceIte]
            have hw0_ne1 : w₀ ≠ w₁ := fun h =>
              h31 (hv3.symm.trans ((congrArg orig h).trans (hOrigLift t.1 t.2.1)))
            have hw0_ne2 : w₀ ≠ w₂ := fun h =>
              h23.symm (hv3.symm.trans ((congrArg orig h).trans (hOrigLift t.2.1 t.2.2)))
            by_cases hw : w₃ = w₀
            · have hmem : decide (w₀ ∈ ({w₁, w₂, w₃} : Finset (Fin N_D))) = true :=
                decide_eq_true (by simp [hw])
              have hcond : decide (lift (orig w₀) t.1 = w₀) = true :=
                decide_eq_true (by simpa [hv3, w₃] using hw)
              rw [List.map_cons, hSlit, hCLA]
              simp only [List.filter_cons, hmem, hcond, ↓reduceIte, List.map_cons]
              congr 1
              · rw [hv3, ← hw, hSdiff3 hw23 hw31]
              · exact ih htsDist
            · have hnmem : decide (w₀ ∈ ({w₁, w₂, w₃} : Finset (Fin N_D))) = false := by
                refine decide_eq_false ?_
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hw0_ne1, hw0_ne2, Ne.symm hw⟩
              have hncond : decide (lift (orig w₀) t.1 = w₀) = false :=
                decide_eq_false (by simpa [hv3, w₃] using hw)
              rw [List.map_cons, hSlit, hCLA]
              simp only [List.filter_cons, hnmem, hncond, Bool.false_eq_true, ↓reduceIte]
              exact ih htsDist
          · have hCLA : combLinkArrows (t :: ts) (orig w₀) = combLinkArrows ts (orig w₀) := by
              unfold combLinkArrows
              simp only [List.filterMap_cons, eq_false hv1, eq_false hv2, eq_false hv3, ↓reduceIte]
            have hnmem : decide (w₀ ∈ ({w₁, w₂, w₃} : Finset (Fin N_D))) = false := by
              refine decide_eq_false ?_
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h => hv1 ((congrArg orig h).trans (hOrigLift t.1 t.2.1)),
                      fun h => hv2 ((congrArg orig h).trans (hOrigLift t.2.1 t.2.2)),
                      fun h => hv3 ((congrArg orig h).trans (hOrigLift t.2.2 t.1))⟩
            rw [List.map_cons, hSlit, hCLA]
            simp only [List.filter_cons, hnmem, Bool.false_eq_true, ↓reduceIte]
            exact ih htsDist

  
  have hIntCyc : ∀ u : Fin N_sd, u ∉ cyc_m_sd → u ∉ cyc_p_sd → u ∉ γ_seam →
      let w := Fin.castAdd K u
      let lkEdges := (tris_D.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      ∃ U : List (Fin N_D),
        3 ≤ U.length ∧ U.Nodup ∧
        lkEdges.Perm ((List.finRange U.length).map (fun r =>
          ({U[r.val]'r.isLt,
            U[(r.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} :
              Finset (Fin N_D)))) := by
    intro u huM huP huG
    dsimp only
    let w : Fin N_D := Fin.castAdd K u
    let w_u : Fin N_sd → Fin N_D := fun x => lift x u
    have hw_u_inj : Function.Injective w_u := by
      intro x₁ x₂ h
      have := congrArg orig h
      simpa [w_u, orig, lift, hOrigLift] using this
    have hLk1 := hLkFilterMap w tris_sd hTriDist
    rw [hOrigCast u] at hLk1
    have hFiltAll : (combLinkArrows tris_sd u).filter (fun p => decide (lift u p.1 = w)) =
        combLinkArrows tris_sd u := by
      rw [List.filter_eq_self]
      intro p _
      simp only [decide_eq_true_eq]
      exact hLiftOff u p.1 huM huP huG
    rw [hFiltAll] at hLk1
    have hMapCongr :
        ((combLinkArrows tris_sd u).map (fun p => ({lift p.1 p.2, lift p.2 u} : Finset (Fin N_D)))) =
        ((combLinkArrows tris_sd u).map (fun p => ({w_u p.1, w_u p.2} : Finset (Fin N_D)))) := by
      refine List.map_congr_left (fun p hp => ?_)
      have hSymm : (p.2, u) ∈ combLinkArrows tris_sd p.1 := hArrowSymm u p.1 p.2 hp
      have hEq1 : lift p.1 p.2 = w_u p.1 := hOffCutConst p.1 p.2 u hSymm huM huP huG
      rw [hEq1]
    obtain ⟨us_u, hNodup_u, _, hLen3_u, hPerm_u⟩ := hIntLink u huM huP huG
    let U : List (Fin N_D) := us_u.map w_u
    have hLenU : U.length = us_u.length := List.length_map _
    refine ⟨U, by omega, hNodup_u.map hw_u_inj, ?_⟩
    have hPermMap := hPerm_u.map (fun p => ({w_u p.1, w_u p.2} : Finset (Fin N_D)))
    have hRhsEq :
        (((List.finRange us_u.length).map fun i =>
          (us_u[i.val]'i.isLt,
           us_u[(i.val + 1) % us_u.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).map
            (fun p => ({w_u p.1, w_u p.2} : Finset (Fin N_D)))) =
        ((List.finRange U.length).map (fun r =>
          ({U[r.val]'r.isLt,
            U[(r.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} :
              Finset (Fin N_D)))) := by
      refine List.ext_getElem (by simp [U]) (fun r h1 h2 => ?_)
      simp [U]
    change (((tris_sd.map (cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam)).filter
      (fun f => decide (w ∈ f))).map (fun f => f \ {w})).Perm _
    rw [hLk1, hMapCongr, ← hRhsEq]
    exact hPermMap

  
  let IsSectorChain (m : Fin K) (S : List (Fin N_sd)) : Prop :=
    let b : Fin N_D := Fin.natAdd N_sd m
    let v : Fin N_sd := orig b
    3 ≤ S.length ∧
    S.Nodup ∧
    ((combLinkArrows tris_sd v).filter (fun p => decide (lift v p.1 = b))).Perm
      ((List.finRange (S.length - 1)).map fun k =>
        (S[k.val]'(by have := k.isLt; omega),
         S[k.val + 1]'(by have := k.isLt; omega))) ∧
    (∀ k : ℕ, ∀ hk : k + 1 < S.length, 0 < k →
      S[k]'(Nat.lt_of_succ_lt hk) ∉ cyc_m_sd ∧
      S[k]'(Nat.lt_of_succ_lt hk) ∉ cyc_p_sd ∧
      S[k]'(Nat.lt_of_succ_lt hk) ∉ γ_seam) ∧
    (∀ h1 : 1 < S.length,
      (lift (S[0]'(by omega)) (S[1]'h1)).val = N_sd + (m.val + 1) % K) ∧
    (∀ hL : S.length - 1 < S.length,
      (lift (S[S.length - 1]'hL) v).val = N_sd + (m.val + K - 1) % K)

  have hChainToPath : ∀ (m : Fin K) (S : List (Fin N_sd)),
      IsSectorChain m S →
      let b := Fin.natAdd N_sd m
      let lkEdges := (tris_D.filter (fun f => decide (b ∈ f))).map (fun f => f \ {b})
      ∃ W : List (Fin N_D),
        3 ≤ W.length ∧ W.Nodup ∧
        (∀ h0 : 0 < W.length,
          W[0]'h0 = Fin.natAdd N_sd ⟨(m.val + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) ∧
        (∀ hL : W.length - 1 < W.length,
          W[W.length - 1]'hL =
            Fin.natAdd N_sd ⟨(m.val + K - 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) ∧
        (∀ s : ℕ, ∀ hs : s + 1 < W.length, 0 < s →
          (W[s]'(Nat.lt_of_succ_lt hs)).val < N_sd) ∧
        lkEdges.Perm ((List.finRange (W.length - 1)).map (fun s =>
          ({W[s.val]'(by have := s.isLt; omega),
            W[s.val + 1]'(by have := s.isLt; omega)} : Finset (Fin N_D)))) := by
    intro m S hChain
    rcases hChain with ⟨hSLen, hSNodup, hPermS, hIntOff, hInit, hTerm⟩
    dsimp only
    let b : Fin N_D := Fin.natAdd N_sd m
    let v : Fin N_sd := orig b
    have hLk := hLkFilterMap b tris_sd hTriDist
    let b_next : Fin N_D :=
      Fin.natAdd N_sd ⟨(m.val + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    let b_prev : Fin N_D :=
      Fin.natAdd N_sd ⟨(m.val + K - 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩
    have hb_ne : b_next ≠ b_prev := by
      intro hEq
      have hVal := congrArg Fin.val hEq
      simp only [b_next, b_prev, Fin.val_natAdd] at hVal
      have hModEq : (m.val + 1) % K = (m.val + K - 1) % K := by omega
      rw [hModSucc m.isLt, hModPred hK_pos m.isLt] at hModEq
      have hm_lt := m.isLt
      split_ifs at hModEq <;> omega
    let wFn : Fin S.length → Fin N_D := fun k =>
      if hk0 : k.val = 0 then b_next
      else if hkL : k.val = S.length - 1 then b_prev
      else Fin.castAdd K (S[k.val]'k.isLt)
    let W : List (Fin N_D) := List.ofFn wFn
    have hWLen : W.length = S.length := List.length_ofFn
    have hwFn_inj : Function.Injective wFn := by
      intro k₁ k₂ hEq
      have hk1 := k₁.isLt
      have hk2 := k₂.isLt
      dsimp only [wFn] at hEq
      split_ifs at hEq with h10 h1L h20 h2L h20' h2L' h20'' h2L''
      · exact Fin.ext (by omega)
      · exact absurd hEq hb_ne
      · have hv := congrArg Fin.val hEq
        simp only [b_next, Fin.val_natAdd, Fin.val_castAdd] at hv
        have := (S[k₂.val]'k₂.isLt).isLt
        omega
      · exact absurd hEq.symm hb_ne
      · exact Fin.ext (by omega)
      · have hv := congrArg Fin.val hEq
        simp only [b_prev, Fin.val_natAdd, Fin.val_castAdd] at hv
        have := (S[k₂.val]'k₂.isLt).isLt
        omega
      · have hv := congrArg Fin.val hEq
        simp only [b_next, Fin.val_natAdd, Fin.val_castAdd] at hv
        have := (S[k₁.val]'k₁.isLt).isLt
        omega
      · have hv := congrArg Fin.val hEq
        simp only [b_prev, Fin.val_natAdd, Fin.val_castAdd] at hv
        have := (S[k₁.val]'k₁.isLt).isLt
        omega
      · have hS_eq : S[k₁.val]'k₁.isLt = S[k₂.val]'k₂.isLt :=
          Fin.castAdd_injective N_sd K hEq
        have hIdxEq := hSNodup.getElem_inj_iff.mp hS_eq
        exact Fin.ext hIdxEq
    refine ⟨W, by omega, List.nodup_ofFn.mpr hwFn_inj, ?_, ?_, ?_, ?_⟩
    · intro h0
      simp only [W, List.getElem_ofFn, wFn, ↓reduceDIte]
      rfl
    · intro hL
      have hSub : W.length - 1 = S.length - 1 := by omega
      have hNe0 : S.length - 1 ≠ 0 := by omega
      simp only [W, List.getElem_ofFn, wFn, hSub, hNe0, ↓reduceDIte]
      rfl
    · intro s hs hs_pos
      have hs0 : s ≠ 0 := by omega
      have hsL : s ≠ S.length - 1 := by omega
      simp only [W, List.getElem_ofFn, wFn, hs0, hsL, ↓reduceDIte, Fin.val_castAdd]
      exact (S[s]'(by omega)).isLt
    · let edgeFn : Fin N_sd × Fin N_sd → Finset (Fin N_D) :=
        fun q => ({lift q.1 q.2, lift q.2 v} : Finset (Fin N_D))
      have hPermEdges := hPermS.map edgeFn
      have hListEq :
          (((List.finRange (S.length - 1)).map fun k =>
            (S[k.val]'(by have := k.isLt; omega),
             S[k.val + 1]'(by have := k.isLt; omega))).map edgeFn) =
          ((List.finRange (W.length - 1)).map fun s =>
            ({W[s.val]'(by have := s.isLt; omega),
              W[s.val + 1]'(by have := s.isLt; omega)} : Finset (Fin N_D))) := by
        refine List.ext_getElem (by simp [hWLen]) (fun s h1 h2 => ?_)
        have hs_lt : s < S.length - 1 := by simpa using h1
        simp only [List.getElem_map, List.getElem_finRange, hFinCast, edgeFn,
          W, List.getElem_ofFn]
        by_cases hs0 : s = 0
        · subst hs0
          have h1_lt : 1 < S.length := by omega
          have hFirst : lift (S[0]'(by omega)) (S[0 + 1]'h1_lt) = b_next :=
            Fin.ext (by simp only [b_next, Fin.val_natAdd]; exact hInit h1_lt)
          obtain ⟨hM1, hP1, hG1⟩ := hIntOff 1 (by omega) (by omega)
          have hSecond : lift (S[0 + 1]'h1_lt) v = Fin.castAdd K (S[1]'h1_lt) :=
            hLiftOff _ v hM1 hP1 hG1
          have h1_neL : 1 ≠ S.length - 1 := by omega
          rw [hFirst, hSecond]
          simp only [wFn, ↓reduceDIte, Nat.zero_add, one_ne_zero, h1_neL]
        · by_cases hsL : s + 1 = S.length - 1
          · have hs_neL : s ≠ S.length - 1 := by omega
            obtain ⟨hMs, hPs, hGs⟩ := hIntOff s (by omega) (by omega)
            have hFirst : lift (S[s]'(by omega)) (S[s + 1]'(by omega)) =
                Fin.castAdd K (S[s]'(by omega)) :=
              hLiftOff _ _ hMs hPs hGs
            have hSecond : lift (S[s + 1]'(by omega)) v = b_prev := by
              have hEqLast : S[s + 1]'(by omega) = S[S.length - 1]'(by omega) :=
                hGetEq _ _ hsL
              rw [hEqLast]
              exact Fin.ext (by simp only [b_prev, Fin.val_natAdd]; exact hTerm (by omega))
            have hL_ne0 : S.length - 1 ≠ 0 := by omega
            rw [hFirst, hSecond]
            simp only [wFn, hs0, hs_neL, hsL, hL_ne0, ↓reduceDIte]
          · have hs_neL : s ≠ S.length - 1 := by omega
            have hs1_ne0 : s + 1 ≠ 0 := by omega
            obtain ⟨hMs, hPs, hGs⟩ := hIntOff s (by omega) (by omega)
            obtain ⟨hMs1, hPs1, hGs1⟩ := hIntOff (s + 1) (by omega) (by omega)
            have hFirst : lift (S[s]'(by omega)) (S[s + 1]'(by omega)) =
                Fin.castAdd K (S[s]'(by omega)) :=
              hLiftOff _ _ hMs hPs hGs
            have hSecond : lift (S[s + 1]'(by omega)) v =
                Fin.castAdd K (S[s + 1]'(by omega)) :=
              hLiftOff _ v hMs1 hPs1 hGs1
            rw [hFirst, hSecond]
            simp only [wFn, hs0, hs_neL, hs1_ne0, hsL, ↓reduceDIte]
      change (((tris_sd.map (cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam)).filter
        (fun f => decide (b ∈ f))).map (fun f => f \ {b})).Perm _
      rw [hLk, ← hListEq]
      exact hPermEdges

  
  have hRangeFilter : ∀ (n a p : ℕ) (pred : ℕ → Bool),
      a + p ≤ n →
      (∀ i < n, (pred i = true ↔ a ≤ i ∧ i < a + p)) →
      (List.range n).filter pred = (List.range p).map (fun k => a + k) := by
    intro n a p pred hap hpred
    have hn_split : n = (a + p) + (n - (a + p)) := by omega
    rw [hn_split, @List.range_add (a + p) (n - (a + p)), @List.range_add a p,
        List.filter_append, List.filter_append]
    have hf1 : List.filter pred (List.range a) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i hi
      have hi_lt : i < a := List.mem_range.mp hi
      rw [hpred i (by omega)]
      omega
    have hf2 : List.filter pred (List.map (fun k => a + k) (List.range p)) =
        List.map (fun k => a + k) (List.range p) := by
      rw [List.filter_eq_self]
      intro i hi
      rcases List.mem_map.mp hi with ⟨k, hk, rfl⟩
      have hk_lt : k < p := List.mem_range.mp hk
      rw [hpred (a + k) (by omega)]
      omega
    have hf3 : List.filter pred
        (List.map (fun k => (a + p) + k) (List.range (n - (a + p)))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i hi
      rcases List.mem_map.mp hi with ⟨k, hk, rfl⟩
      have hk_lt : k < n - (a + p) := List.mem_range.mp hk
      rw [hpred ((a + p) + k) (by omega)]
      omega
    rw [hf1, hf2, hf3, List.nil_append, List.append_nil]

  have hArrowPath : ∀ (v₀ : Fin N_sd) (L' : List (Fin N_sd)),
      (combLinkArrows tris_sd v₀).Perm ((List.finRange (L'.length - 1)).map fun i =>
        (L'[i.val]'(by have := i.isLt; omega),
         L'[i.val + 1]'(by have := i.isLt; omega))) →
      ∀ (q : ℕ) (hq1 : q + 1 < L'.length),
      (L'[q + 1]'hq1, v₀) ∈ combLinkArrows tris_sd (L'[q]'(Nat.lt_of_succ_lt hq1)) := by
    intro v₀ L' hPerm' q hq1
    apply hArrowSymm v₀
    refine hPerm'.symm.mem_iff.mp ?_
    have hq_sub : q < L'.length - 1 := by omega
    exact List.mem_map.mpr ⟨⟨q, hq_sub⟩, List.mem_finRange ⟨q, hq_sub⟩, rfl⟩

  have hPredPath : ∀ (u₀ v z : Fin N_sd) (L' : List (Fin N_sd)),
      L'.Nodup →
      (combLinkArrows tris_sd u₀).Perm ((List.finRange (L'.length - 1)).map fun i =>
        (L'[i.val]'(by have := i.isLt; omega),
         L'[i.val + 1]'(by have := i.isLt; omega))) →
      (z, v) ∈ combLinkArrows tris_sd u₀ →
      ∀ (q_v : ℕ) (hq_lt : q_v < L'.length),
      L'[q_v]'hq_lt = v →
      0 < q_v ∧ List.idxOf z L' = q_v - 1 := by
    intro u₀ v z L' hNodup' hPerm' hMem' q_v hq_lt hq_eq
    have hMemMap := hPerm'.mem_iff.mp hMem'
    rcases List.mem_map.mp hMemMap with ⟨i, _, hi_eq⟩
    rcases Prod.mk.inj hi_eq with ⟨hz_eq, hv_eq⟩
    have hv_eq' : L'[i.val + 1]'(by have := i.isLt; omega) = L'[q_v]'hq_lt :=
      hv_eq.trans hq_eq.symm
    have hIdx1 : i.val + 1 = q_v := hNodup'.getElem_inj_iff.mp hv_eq'
    have hi_idx : List.idxOf z L' = i.val := by
      rw [← hz_eq]
      exact hNodup'.idxOf_getElem i.val (by have := i.isLt; omega)
    exact ⟨by omega, by omega⟩

  have hArrowCyc : ∀ (v₀ : Fin N_sd) (L' : List (Fin N_sd)),
      (combLinkArrows tris_sd v₀).Perm ((List.finRange L'.length).map fun i =>
        (L'[i.val]'i.isLt,
         L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
      ∀ (q : ℕ) (hq : q < L'.length),
      (L'[(q + 1) % L'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq)), v₀) ∈
        combLinkArrows tris_sd (L'[q]'hq) := by
    intro v₀ L' hPerm' q hq
    apply hArrowSymm v₀
    refine hPerm'.symm.mem_iff.mp ?_
    exact List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_finRange ⟨q, hq⟩, rfl⟩

  have hPredCyc : ∀ (u₀ v z : Fin N_sd) (L' : List (Fin N_sd)),
      L'.Nodup →
      ∀ hpos' : 0 < L'.length,
      (combLinkArrows tris_sd u₀).Perm ((List.finRange L'.length).map fun i =>
        (L'[i.val]'i.isLt,
         L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
      (z, v) ∈ combLinkArrows tris_sd u₀ →
      ∀ (q_v : ℕ) (hq_lt : q_v < L'.length),
      L'[q_v]'hq_lt = v →
      List.idxOf z L' = if q_v = 0 then L'.length - 1 else q_v - 1 := by
    intro u₀ v z L' hNodup' hpos' hPerm' hMem' q_v hq_lt hq_eq
    have hMemMap := hPerm'.mem_iff.mp hMem'
    rcases List.mem_map.mp hMemMap with ⟨i, _, hi_eq⟩
    rcases Prod.mk.inj hi_eq with ⟨hz_eq, hv_eq⟩
    have hv_eq' : L'[(i.val + 1) % L'.length]'(Nat.mod_lt _ hpos') = L'[q_v]'hq_lt :=
      hv_eq.trans hq_eq.symm
    have hmod_eq : (i.val + 1) % L'.length = q_v := hNodup'.getElem_inj_iff.mp hv_eq'
    rw [hModSucc i.isLt] at hmod_eq
    have hi_idx : List.idxOf z L' = i.val := by
      rw [← hz_eq]
      exact hNodup'.idxOf_getElem i.val i.isLt
    rw [hi_idx]
    have hi_lt := i.isLt
    split_ifs at hmod_eq ⊢ <;> omega

  
  let v₀ : Fin N_sd := γ_seam[0]'hG_pos
  let v_M : Fin N_sd := γ_seam[M]'(by omega)
  have hv0_eq_m0 : v₀ = cyc_m_sd[0]'hLm_pos := hG0 hG_pos hLm_pos
  have hvM_eq_p0 : v_M = cyc_p_sd[0]'hLp_pos := hGM (by omega) hLp_pos
  have hvM_ne_v0 : v_M ≠ v₀ := by
    intro hEq
    have hm : v₀ ∈ cyc_m_sd := hv0_eq_m0 ▸ List.getElem_mem hLm_pos
    have hp : v₀ ∈ cyc_p_sd := hEq ▸ hvM_eq_p0 ▸ List.getElem_mem hLp_pos
    exact hDisjMP v₀ hm hp

  let d₀ : ℕ := (combLinkArrows tris_sd v₀).length
  let us₀ : List (Fin N_sd) :=
    cut2easLinkWalk tris_sd v₀ (d₀ + 1) (cyc_m_sd[L_m - 1]'(by omega))
  let i_seam₀ : ℕ := List.idxOf (γ_seam[1]'(by omega)) us₀

  let d_M : ℕ := (combLinkArrows tris_sd v_M).length
  let us_M : List (Fin N_sd) :=
    cut2easLinkWalk tris_sd v_M (d_M + 1) (cyc_p_sd[1]'(by omega))
  let i_seam_M : ℕ := List.idxOf (γ_seam[M - 1]'(by omega)) us_M

  let us_seam (r : ℕ) (hr : r < M) : List (Fin N_sd) :=
    cut2easLinkWalk tris_sd (γ_seam[r]'(by omega))
      (combLinkArrows tris_sd (γ_seam[r]'(by omega))).length
      (γ_seam[r + 1]'(by omega))
  let i_prev_seam (r : ℕ) (hr : r < M) : ℕ :=
    List.idxOf (γ_seam[r - 1]'(by omega)) (us_seam r hr)

  let us_east (j : ℕ) (hj : j < L_p) : List (Fin N_sd) :=
    cut2easLinkWalk tris_sd (cyc_p_sd[j]'hj)
      ((combLinkArrows tris_sd (cyc_p_sd[j]'hj)).length + 1)
      (cyc_p_sd[(j + 1) % L_p]'(Nat.mod_lt _ hLp_pos))

  let us_west (s : ℕ) (hs : s < L_m) : List (Fin N_sd) :=
    cut2easLinkWalk tris_sd (cyc_m_sd[s]'hs)
      ((combLinkArrows tris_sd (cyc_m_sd[s]'hs)).length + 1)
      (cyc_m_sd[(s + L_m - 1) % L_m]'(Nat.mod_lt _ hLm_pos))

  have hLiftV0 : ∀ x : Fin N_sd,
      (lift v₀ x).val = N_sd + (if List.idxOf x us₀ < i_seam₀ then 2 * M + L_p else 0) := by
    intro x
    unfold lift cut2easLiftCorner
    dsimp only
    rw [dif_pos hLenAll, dif_pos (rfl : v₀ = γ_seam[0]'(by omega)), Fin.val_natAdd]

  have hLiftVM : ∀ x : Fin N_sd,
      (lift v_M x).val = N_sd + (if List.idxOf x us_M < i_seam_M then M else M + L_p) := by
    intro x
    unfold lift cut2easLiftCorner
    dsimp only
    rw [dif_pos hLenAll, dif_neg hvM_ne_v0, dif_pos (rfl : v_M = γ_seam[M]'(by omega)),
        Fin.val_natAdd]

  have hLiftSeam : ∀ (r : ℕ) (hr : r < M), 0 < r → ∀ x : Fin N_sd,
      (lift (γ_seam[r]'(by omega)) x).val = N_sd +
        (if List.idxOf x (us_seam r hr) < i_prev_seam r hr then r else 2 * M + L_p - r) := by
    intro r hr hr_pos x
    have hv0_ne : γ_seam[r]'(by omega) ≠ v₀ := by
      intro hEq
      have := hNodupG.getElem_inj_iff.mp hEq
      omega
    have hvM_ne : γ_seam[r]'(by omega) ≠ v_M := by
      intro hEq
      have := hNodupG.getElem_inj_iff.mp hEq
      omega
    have hvg_mem : γ_seam[r]'(by omega) ∈ γ_seam := List.getElem_mem (by omega)
    have hr_idx : List.idxOf (γ_seam[r]'(by omega)) γ_seam = r :=
      hNodupG.idxOf_getElem r (by omega)
    have hr_cond : 0 < List.idxOf (γ_seam[r]'(by omega)) γ_seam ∧
        List.idxOf (γ_seam[r]'(by omega)) γ_seam < M := by
      rw [hr_idx]; exact ⟨hr_pos, hr⟩
    unfold lift cut2easLiftCorner
    dsimp only
    rw [dif_pos hLenAll, dif_neg hv0_ne, dif_neg hvM_ne, dif_pos hvg_mem, dif_pos hr_cond,
        Fin.val_natAdd]
    dsimp only
    have hNextEq : γ_seam[List.idxOf (γ_seam[r]'(by omega)) γ_seam + 1]'(by omega) =
        γ_seam[r + 1]'(by omega) :=
      hGetEq _ _ (by rw [hr_idx])
    have hPrevEq : γ_seam[List.idxOf (γ_seam[r]'(by omega)) γ_seam - 1]'(by omega) =
        γ_seam[r - 1]'(by omega) :=
      hGetEq _ _ (by rw [hr_idx])
    rw [hNextEq, hPrevEq]
    simp only [hr_idx]
    rfl

  have hLiftEast : ∀ (j : ℕ) (hj : j < L_p), 0 < j → ∀ x : Fin N_sd,
      (lift (cyc_p_sd[j]'hj) x).val = N_sd + (M + j) := by
    intro j hj hj_pos x
    have hvp_mem : cyc_p_sd[j]'hj ∈ cyc_p_sd := List.getElem_mem hj
    have hv0_ne : cyc_p_sd[j]'hj ≠ v₀ := fun hEq =>
      hDisjMP v₀ (hv0_eq_m0 ▸ List.getElem_mem hLm_pos) (hEq ▸ hvp_mem)
    have hvM_ne : cyc_p_sd[j]'hj ≠ v_M := by
      intro hEq
      have hEq0 : cyc_p_sd[j]'hj = cyc_p_sd[0]'hLp_pos := hEq.trans hvM_eq_p0
      have := hNodupP.getElem_inj_iff.mp hEq0
      omega
    have hvg_nmem : cyc_p_sd[j]'hj ∉ γ_seam := by
      intro h_in
      let r := List.idxOf (cyc_p_sd[j]'hj) γ_seam
      have hr_lt : r < γ_seam.length := List.idxOf_lt_length_of_mem h_in
      have hr_eq : γ_seam[r]'hr_lt = cyc_p_sd[j]'hj := List.getElem_idxOf hr_lt
      by_cases hr0 : r = 0
      · exact hv0_ne (hr_eq.symm.trans (hGetEq _ _ hr0))
      · by_cases hrM : r = M
        · exact hvM_ne (hr_eq.symm.trans (hGetEq _ _ hrM))
        · have hr_mid : r + 1 < γ_seam.length := by omega
          have hNotP := ((hGEdges r hr_mid).1 (by omega)).2
          exact hNotP (hr_eq ▸ hvp_mem)
    have hj_idx : List.idxOf (cyc_p_sd[j]'hj) cyc_p_sd = j := hNodupP.idxOf_getElem j hj
    have hj_cond : 0 < List.idxOf (cyc_p_sd[j]'hj) cyc_p_sd ∧
        List.idxOf (cyc_p_sd[j]'hj) cyc_p_sd < L_p := by
      rw [hj_idx]; exact ⟨hj_pos, hj⟩
    unfold lift cut2easLiftCorner
    dsimp only
    rw [dif_pos hLenAll, dif_neg hv0_ne, dif_neg hvM_ne, dif_neg hvg_nmem,
        dif_pos hvp_mem, dif_pos hj_cond, Fin.val_natAdd]
    dsimp only
    rw [hj_idx]

  have hLiftWest : ∀ (s : ℕ) (hs : s < L_m), 0 < s → ∀ x : Fin N_sd,
      (lift (cyc_m_sd[s]'hs) x).val = N_sd + (2 * M + L_p + (L_m - s)) := by
    intro s hs hs_pos x
    have hvm_mem : cyc_m_sd[s]'hs ∈ cyc_m_sd := List.getElem_mem hs
    have hv0_ne : cyc_m_sd[s]'hs ≠ v₀ := by
      intro hEq
      have hEq0 : cyc_m_sd[s]'hs = cyc_m_sd[0]'hLm_pos := hEq.trans hv0_eq_m0
      have := hNodupM.getElem_inj_iff.mp hEq0
      omega
    have hvp_nmem : cyc_m_sd[s]'hs ∉ cyc_p_sd := hDisjMP _ hvm_mem
    have hvM_ne : cyc_m_sd[s]'hs ≠ v_M := fun hEq =>
      hvp_nmem (hEq ▸ hvM_eq_p0 ▸ List.getElem_mem hLp_pos)
    have hvg_nmem : cyc_m_sd[s]'hs ∉ γ_seam := by
      intro h_in
      let r := List.idxOf (cyc_m_sd[s]'hs) γ_seam
      have hr_lt : r < γ_seam.length := List.idxOf_lt_length_of_mem h_in
      have hr_eq : γ_seam[r]'hr_lt = cyc_m_sd[s]'hs := List.getElem_idxOf hr_lt
      by_cases hr0 : r = 0
      · exact hv0_ne (hr_eq.symm.trans (hGetEq _ _ hr0))
      · by_cases hrM : r = M
        · exact hvM_ne (hr_eq.symm.trans (hGetEq _ _ hrM))
        · have hr_mid : r + 1 < γ_seam.length := by omega
          have hNotM := ((hGEdges r hr_mid).1 (by omega)).1
          exact hNotM (hr_eq ▸ hvm_mem)
    have hs_idx : List.idxOf (cyc_m_sd[s]'hs) cyc_m_sd = s := hNodupM.idxOf_getElem s hs
    have hs_cond : 0 < List.idxOf (cyc_m_sd[s]'hs) cyc_m_sd ∧
        List.idxOf (cyc_m_sd[s]'hs) cyc_m_sd < L_m := by
      rw [hs_idx]; exact ⟨hs_pos, hs⟩
    unfold lift cut2easLiftCorner
    dsimp only
    rw [dif_pos hLenAll, dif_neg hv0_ne, dif_neg hvM_ne, dif_neg hvg_nmem,
        dif_neg hvp_nmem, dif_pos hvm_mem, dif_pos hs_cond, Fin.val_natAdd]
    dsimp only
    rw [hs_idx]

  
  obtain ⟨hus₀_len0, hus₀_nodup0, _, hOrd₀_1_0, hOrd₀_2_0,
    hus₀_0_0, hus₀_s_0, hus₀_d_0, hPerm₀_0, hCut₀_0⟩ := hSpecV0 hG5 hLm3 hLp3
  have hus₀_len : us₀.length = d₀ + 1 := hus₀_len0
  have hus₀_nodup : us₀.Nodup := hus₀_nodup0
  have hOrd₀_1 : 2 ≤ i_seam₀ := hOrd₀_1_0
  have hOrd₀_2 : i_seam₀ + 2 ≤ d₀ := hOrd₀_2_0
  have hus₀_0 : us₀[0]'(by omega) = cyc_m_sd[L_m - 1]'(by omega) := hus₀_0_0 (by omega)
  have hus₀_s : us₀[i_seam₀]'(by omega) = γ_seam[1]'(by omega) := hus₀_s_0 (by omega)
  have hus₀_d : us₀[d₀]'(by omega) = cyc_m_sd[1]'(by omega) := hus₀_d_0 (by omega)
  have hPerm₀ : (combLinkArrows tris_sd v₀).Perm ((List.finRange (us₀.length - 1)).map fun i =>
      (us₀[i.val]'(by have := i.isLt; omega),
       us₀[i.val + 1]'(by have := i.isLt; omega))) := hPerm₀_0
  have hCut₀ : ∀ q : Fin us₀.length,
      (us₀[q.val]'q.isLt ∈ cyc_m_sd ∨ us₀[q.val]'q.isLt ∈ cyc_p_sd ∨ us₀[q.val]'q.isLt ∈ γ_seam) ↔
        (q.val = 0 ∨ q.val = i_seam₀ ∨ q.val = d₀) := hCut₀_0

  obtain ⟨husM_len0, husM_nodup0, _, hOrdM_1_0, hOrdM_2_0,
    husM_0_0, husM_s_0, husM_d_0, hPermM_0, hCutM_0⟩ := hSpecVM hG5 hLm3 hLp3
  have husM_len : us_M.length = d_M + 1 := husM_len0
  have husM_nodup : us_M.Nodup := husM_nodup0
  have hOrdM_1 : 2 ≤ i_seam_M := hOrdM_1_0
  have hOrdM_2 : i_seam_M + 2 ≤ d_M := hOrdM_2_0
  have husM_0 : us_M[0]'(by omega) = cyc_p_sd[1]'(by omega) := husM_0_0 (by omega)
  have husM_s : us_M[i_seam_M]'(by omega) = γ_seam[M - 1]'(by omega) := husM_s_0 (by omega)
  have husM_d : us_M[d_M]'(by omega) = cyc_p_sd[L_p - 1]'(by omega) := husM_d_0 (by omega)
  have hPermM : (combLinkArrows tris_sd v_M).Perm ((List.finRange (us_M.length - 1)).map fun i =>
      (us_M[i.val]'(by have := i.isLt; omega),
       us_M[i.val + 1]'(by have := i.isLt; omega))) := hPermM_0
  have hCutM : ∀ q : Fin us_M.length,
      (us_M[q.val]'q.isLt ∈ cyc_m_sd ∨ us_M[q.val]'q.isLt ∈ cyc_p_sd ∨ us_M[q.val]'q.isLt ∈ γ_seam) ↔
        (q.val = 0 ∨ q.val = i_seam_M ∨ q.val = d_M) := hCutM_0

  have hOrdSeam : ∀ (r : ℕ) (hr : r < M), 0 < r →
      2 ≤ i_prev_seam r hr ∧ i_prev_seam r hr + 2 ≤ (us_seam r hr).length := by
    intro r hr hr_pos
    obtain ⟨hL, _, _, ho1, ho2, _⟩ := hSpecSeam hG5 hLm3 hLp3 r hr hr_pos
    have hL' : (us_seam r hr).length =
        (combLinkArrows tris_sd (γ_seam[r]'(by omega))).length := hL
    have ho2' : i_prev_seam r hr + 2 ≤
        (combLinkArrows tris_sd (γ_seam[r]'(by omega))).length := ho2
    exact ⟨ho1, by omega⟩

  have hUnpackSeam : ∀ (r : ℕ) (hr : r < M) (hr_pos : 0 < r),
      (us_seam r hr).Nodup ∧
      2 ≤ i_prev_seam r hr ∧
      i_prev_seam r hr + 2 ≤ (us_seam r hr).length ∧
      (us_seam r hr)[0]'(by have := hOrdSeam r hr hr_pos; omega) = γ_seam[r + 1]'(by omega) ∧
      (us_seam r hr)[i_prev_seam r hr]'(by have := hOrdSeam r hr hr_pos; omega) =
        γ_seam[r - 1]'(by omega) ∧
      (combLinkArrows tris_sd (γ_seam[r]'(by omega))).Perm
        ((List.finRange (us_seam r hr).length).map fun i =>
          ((us_seam r hr)[i.val]'i.isLt,
           (us_seam r hr)[(i.val + 1) % (us_seam r hr).length]'(Nat.mod_lt _
             (Nat.zero_lt_of_lt i.isLt)))) ∧
      (∀ q : Fin (us_seam r hr).length,
        ((us_seam r hr)[q.val]'q.isLt ∈ cyc_m_sd ∨
         (us_seam r hr)[q.val]'q.isLt ∈ cyc_p_sd ∨
         (us_seam r hr)[q.val]'q.isLt ∈ γ_seam) ↔
          (q.val = 0 ∨ q.val = i_prev_seam r hr)) := by
    intro r hr hr_pos
    obtain ⟨_, hN, _, ho1, _, hg0, hgp, hperm, hcut⟩ := hSpecSeam hG5 hLm3 hLp3 r hr hr_pos
    have hOrd := hOrdSeam r hr hr_pos
    exact ⟨hN, ho1, hOrd.2, hg0 (by omega), hgp (by omega), hperm, hcut⟩

  
  have hBuildPathPrefix : ∀ (m : Fin K) (us : List (Fin N_sd)) (d c : ℕ)
      (hus_len : us.length = d + 1),
      us.Nodup →
      (hc_lo : 2 ≤ c) →
      (hc_hi : c + 2 ≤ d) →
      (combLinkArrows tris_sd (orig (Fin.natAdd N_sd m))).Perm
        ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(by have := i.isLt; omega),
           us[i.val + 1]'(by have := i.isLt; omega))) →
      (∀ (i : ℕ) (hi : i < d),
        ((lift (orig (Fin.natAdd N_sd m)) (us[i]'(by omega))).val = N_sd + m.val ↔ i < c)) →
      (∀ (k : ℕ), 0 < k → (hkc : k < c) →
        us[k]'(by omega) ∉ cyc_m_sd ∧ us[k]'(by omega) ∉ cyc_p_sd ∧ us[k]'(by omega) ∉ γ_seam) →
      (lift (us[0]'(by omega)) (us[1]'(by omega))).val = N_sd + (m.val + 1) % K →
      (lift (us[c]'(by omega)) (orig (Fin.natAdd N_sd m))).val = N_sd + (m.val + K - 1) % K →
      ∃ S : List (Fin N_sd), IsSectorChain m S := by
    intro m us d c hus_len hus_nodup hc_lo hc_hi hPerm hFiltIff hOff hInit0 hTerm0
    let b : Fin N_D := Fin.natAdd N_sd m
    let v : Fin N_sd := orig b
    let S : List (Fin N_sd) := List.ofFn (fun k : Fin (c + 1) => us[k.val]'(by omega))
    have hSLen : S.length = c + 1 := List.length_ofFn
    have hSNodup : S.Nodup := List.nodup_ofFn.mpr fun k₁ k₂ hEq =>
      Fin.ext (hus_nodup.getElem_inj_iff.mp hEq)
    refine ⟨S, by omega, hSNodup, ?_, ?_, ?_, ?_⟩
    · let arrowNat : ℕ → Fin N_sd × Fin N_sd := fun i =>
        if hi : i < d then (us[i]'(by omega), us[i + 1]'(by omega)) else (v, v)
      have hMapEq :
          ((List.finRange (us.length - 1)).map fun i =>
            (us[i.val]'(by have := i.isLt; omega),
             us[i.val + 1]'(by have := i.isLt; omega))) =
          (List.range d).map arrowNat := by
        refine List.ext_getElem (by simp [hus_len]) (fun i h1 h2 => ?_)
        have hi : i < d := by simpa using h2
        simp [arrowNat, hi, hFinCast]
      let predB : Fin N_sd × Fin N_sd → Bool := fun q => decide (lift v q.1 = b)
      have hPermFilt := (hMapEq ▸ hPerm).filter predB
      rw [List.filter_map] at hPermFilt
      have hFiltRange := hRangeFilter d 0 c (predB ∘ arrowNat) (by omega) (fun i hi => by
        simp only [Function.comp_apply, arrowNat, hi, ↓reduceDIte, predB, decide_eq_true_eq,
          Fin.ext_iff, b, Fin.val_natAdd]
        rw [hFiltIff i hi]
        omega)
      rw [hFiltRange] at hPermFilt
      have hRhsEq :
          List.map arrowNat (List.map (fun k => 0 + k) (List.range c)) =
          (List.finRange (S.length - 1)).map fun k =>
            (S[k.val]'(by have := k.isLt; omega),
             S[k.val + 1]'(by have := k.isLt; omega)) := by
        refine List.ext_getElem (by simp [hSLen]) (fun k h1 h2 => ?_)
        have hk : k < c := by simpa using h1
        have hk_d : k < d := by omega
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, hFinCast,
          Nat.zero_add, arrowNat, hk_d, ↓reduceDIte, S, List.getElem_ofFn]
      rwa [hRhsEq] at hPermFilt
    · intro k hk hk_pos
      have hEq : S[k]'(Nat.lt_of_succ_lt hk) = us[k]'(by omega) := by
        simp only [S, List.getElem_ofFn]
      rw [hEq]
      exact hOff k hk_pos (by omega)
    · intro h1
      have h0Eq : S[0]'(by omega) = us[0]'(by omega) := by simp only [S, List.getElem_ofFn]
      have h1Eq : S[1]'h1 = us[1]'(by omega) := by simp only [S, List.getElem_ofFn]
      rw [h0Eq, h1Eq]
      exact hInit0
    · intro hL
      have hcEq : S[S.length - 1]'hL = us[c]'(by omega) := by
        have hSub : S.length - 1 = c := by omega
        have : S[S.length - 1]'hL = S[c]'(by omega) := hGetEq _ _ hSub
        rw [this]; simp only [S, List.getElem_ofFn]
      rw [hcEq]
      exact hTerm0

  have hBuildPathSuffix : ∀ (m : Fin K) (us : List (Fin N_sd)) (d a : ℕ)
      (hus_len : us.length = d + 1),
      us.Nodup →
      (ha_lo : 2 ≤ a) →
      (ha_hi : a + 2 ≤ d) →
      (combLinkArrows tris_sd (orig (Fin.natAdd N_sd m))).Perm
        ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(by have := i.isLt; omega),
           us[i.val + 1]'(by have := i.isLt; omega))) →
      (∀ (i : ℕ) (hi : i < d),
        ((lift (orig (Fin.natAdd N_sd m)) (us[i]'(by omega))).val = N_sd + m.val ↔ a ≤ i)) →
      (∀ (k : ℕ), 0 < k → (hak : a + k < d) →
        us[a + k]'(by omega) ∉ cyc_m_sd ∧
        us[a + k]'(by omega) ∉ cyc_p_sd ∧
        us[a + k]'(by omega) ∉ γ_seam) →
      (lift (us[a]'(by omega)) (us[a + 1]'(by omega))).val = N_sd + (m.val + 1) % K →
      (lift (us[d]'(by omega)) (orig (Fin.natAdd N_sd m))).val = N_sd + (m.val + K - 1) % K →
      ∃ S : List (Fin N_sd), IsSectorChain m S := by
    intro m us d a hus_len hus_nodup ha_lo ha_hi hPerm hFiltIff hOff hInit0 hTerm0
    let b : Fin N_D := Fin.natAdd N_sd m
    let v : Fin N_sd := orig b
    let S : List (Fin N_sd) := List.ofFn (fun k : Fin (d - a + 1) => us[a + k.val]'(by omega))
    have hSLen : S.length = d - a + 1 := List.length_ofFn
    have hSNodup : S.Nodup := List.nodup_ofFn.mpr fun k₁ k₂ hEq => by
      have hIdx := hus_nodup.getElem_inj_iff.mp hEq
      exact Fin.ext (by omega)
    refine ⟨S, by omega, hSNodup, ?_, ?_, ?_, ?_⟩
    · let arrowNat : ℕ → Fin N_sd × Fin N_sd := fun i =>
        if hi : i < d then (us[i]'(by omega), us[i + 1]'(by omega)) else (v, v)
      have hMapEq :
          ((List.finRange (us.length - 1)).map fun i =>
            (us[i.val]'(by have := i.isLt; omega),
             us[i.val + 1]'(by have := i.isLt; omega))) =
          (List.range d).map arrowNat := by
        refine List.ext_getElem (by simp [hus_len]) (fun i h1 h2 => ?_)
        have hi : i < d := by simpa using h2
        simp [arrowNat, hi, hFinCast]
      let predB : Fin N_sd × Fin N_sd → Bool := fun q => decide (lift v q.1 = b)
      have hPermFilt := (hMapEq ▸ hPerm).filter predB
      rw [List.filter_map] at hPermFilt
      have hFiltRange := hRangeFilter d a (d - a) (predB ∘ arrowNat) (by omega) (fun i hi => by
        simp only [Function.comp_apply, arrowNat, hi, ↓reduceDIte, predB, decide_eq_true_eq,
          Fin.ext_iff, b, Fin.val_natAdd]
        rw [hFiltIff i hi]
        omega)
      rw [hFiltRange] at hPermFilt
      have hRhsEq :
          List.map arrowNat (List.map (fun k => a + k) (List.range (d - a))) =
          (List.finRange (S.length - 1)).map fun k =>
            (S[k.val]'(by have := k.isLt; omega),
             S[k.val + 1]'(by have := k.isLt; omega)) := by
        refine List.ext_getElem (by simp [hSLen]) (fun k h1 h2 => ?_)
        have hk : k < d - a := by simpa using h1
        have hk_d : a + k < d := by omega
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, hFinCast,
          arrowNat, hk_d, ↓reduceDIte, S, List.getElem_ofFn]
        exact Prod.ext rfl (hGetEq _ _ (by omega))
      rwa [hRhsEq] at hPermFilt
    · intro k hk hk_pos
      have hEq : S[k]'(Nat.lt_of_succ_lt hk) = us[a + k]'(by omega) := by
        simp only [S, List.getElem_ofFn]
      rw [hEq]
      exact hOff k hk_pos (by omega)
    · intro h1
      have h0Eq : S[0]'(by omega) = us[a]'(by omega) := by
        simp only [S, List.getElem_ofFn]; exact hGetEq _ _ (Nat.add_zero a)
      have h1Eq : S[1]'h1 = us[a + 1]'(by omega) := by simp only [S, List.getElem_ofFn]
      rw [h0Eq, h1Eq]
      exact hInit0
    · intro hL
      have hdEq : S[S.length - 1]'hL = us[d]'(by omega) := by
        have hSub : S.length - 1 = d - a := by omega
        have : S[S.length - 1]'hL = S[d - a]'(by omega) := hGetEq _ _ hSub
        rw [this]
        simp only [S, List.getElem_ofFn]
        exact hGetEq _ _ (by omega)
      rw [hdEq]
      exact hTerm0

  have hBuildFullPath : ∀ (m : Fin K) (us : List (Fin N_sd)) (d : ℕ)
      (hus_len : us.length = d + 1),
      us.Nodup →
      (hd2 : 2 ≤ d) →
      (combLinkArrows tris_sd (orig (Fin.natAdd N_sd m))).Perm
        ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(by have := i.isLt; omega),
           us[i.val + 1]'(by have := i.isLt; omega))) →
      (∀ x : Fin N_sd, (lift (orig (Fin.natAdd N_sd m)) x).val = N_sd + m.val) →
      (∀ (k : ℕ), 0 < k → (hkd : k < d) →
        us[k]'(by omega) ∉ cyc_m_sd ∧ us[k]'(by omega) ∉ cyc_p_sd ∧ us[k]'(by omega) ∉ γ_seam) →
      (lift (us[0]'(by omega)) (us[1]'(by omega))).val = N_sd + (m.val + 1) % K →
      (lift (us[d]'(by omega)) (orig (Fin.natAdd N_sd m))).val = N_sd + (m.val + K - 1) % K →
      ∃ S : List (Fin N_sd), IsSectorChain m S := by
    intro m us d hus_len hus_nodup hd2 hPerm hAllB hOff hInit0 hTerm0
    let b : Fin N_D := Fin.natAdd N_sd m
    let v : Fin N_sd := orig b
    have hFiltSelf :
        (combLinkArrows tris_sd v).filter (fun p => decide (lift v p.1 = b)) =
        combLinkArrows tris_sd v := by
      rw [List.filter_eq_self]
      intro p _
      simp only [decide_eq_true_eq, Fin.ext_iff, b, Fin.val_natAdd]
      exact hAllB p.1
    refine ⟨us, by omega, hus_nodup, ?_, ?_, ?_, ?_⟩
    · rw [hFiltSelf]
      exact hPerm
    · intro k hk hk_pos
      exact hOff k hk_pos (by omega)
    · intro _
      exact hInit0
    · intro hL
      have hdEq : us[us.length - 1]'hL = us[d]'(by omega) := hGetEq _ _ (by omega)
      rw [hdEq]
      exact hTerm0

  
  have hBdryLoopChains : ∀ m : Fin K,
      (m.val = 0 ∨ (M ≤ m.val ∧ m.val ≤ M + L_p) ∨ 2 * M + L_p ≤ m.val) →
      ∃ S : List (Fin N_sd), IsSectorChain m S := by
    intro m hLoop
    have hm_lt := m.isLt
    rcases hLoop with hm0 | ⟨hm_lo, hm_hi⟩ | hm_west
    · 
      have hv_m : orig (Fin.natAdd N_sd m) = v₀ := by
        rw [hOrigNat]
        unfold cut2easBdryOrig
        dsimp only
        rw [dif_pos hG_pos, dif_pos (by omega : m.val ≤ M)]
        exact hGetEq _ _ hm0
      refine hBuildPathSuffix m us₀ d₀ i_seam₀ hus₀_len hus₀_nodup hOrd₀_1 hOrd₀_2
        (hv_m.symm ▸ hPerm₀) ?_ ?_ ?_ ?_
      · intro i hi
        rw [hv_m, hLiftV0, hus₀_nodup.idxOf_getElem i (by omega), hm0]
        split_ifs <;> omega
      · intro k hk_pos hk_hi
        have hNot := mt (hCut₀ ⟨i_seam₀ + k, by omega⟩).mp (by dsimp only; omega)
        exact ⟨fun h => hNot (Or.inl h),
               fun h => hNot (Or.inr (Or.inl h)),
               fun h => hNot (Or.inr (Or.inr h))⟩
      · have hArr0 := hArrowPath v₀ us₀ hPerm₀ i_seam₀ (by omega)
        have hArr : (us₀[i_seam₀ + 1]'(by omega), v₀) ∈
            combLinkArrows tris_sd (γ_seam[1]'(by omega)) := by
          rw [← hus₀_s]; exact hArr0
        obtain ⟨hN_1, ho1_1, ho2_1, _, hp_1, hP_1, _⟩ :=
          hUnpackSeam 1 (by omega) (by omega)
        have hp1_v0 : (us_seam 1 (by omega))[i_prev_seam 1 (by omega)]'(by omega) = v₀ := hp_1
        have hIdx := hPredCyc (γ_seam[1]'(by omega)) v₀ (us₀[i_seam₀ + 1]'(by omega))
          (us_seam 1 (by omega)) hN_1 (by omega) hP_1 hArr
          (i_prev_seam 1 (by omega)) (by omega) hp1_v0
        rw [hus₀_s, hLiftSeam 1 (by omega) (by omega), hIdx, hModSucc m.isLt, hm0]
        split_ifs <;> omega
      · rw [hv_m, hus₀_d, hLiftWest 1 (by omega) (by omega), hModPred hK_pos m.isLt, hm0]
        split_ifs <;> omega
    · by_cases hmM : m.val = M
      · 
        have hv_m : orig (Fin.natAdd N_sd m) = v_M := by
          rw [hOrigNat]
          unfold cut2easBdryOrig
          dsimp only
          rw [dif_pos hG_pos, dif_pos (by omega : m.val ≤ M)]
          exact hGetEq _ _ hmM
        refine hBuildPathPrefix m us_M d_M i_seam_M husM_len husM_nodup hOrdM_1 hOrdM_2
          (hv_m.symm ▸ hPermM) ?_ ?_ ?_ ?_
        · intro i hi
          rw [hv_m, hLiftVM, husM_nodup.idxOf_getElem i (by omega), hmM]
          split_ifs <;> omega
        · intro k hk_pos hk_hi
          have hNot := mt (hCutM ⟨k, by omega⟩).mp (by dsimp only; omega)
          exact ⟨fun h => hNot (Or.inl h),
                 fun h => hNot (Or.inr (Or.inl h)),
                 fun h => hNot (Or.inr (Or.inr h))⟩
        · rw [husM_0, hLiftEast 1 (by omega) (by omega), hModSucc m.isLt, hmM]
          split_ifs <;> omega
        · obtain ⟨hN_p, ho1_p, ho2_p, hg0_p, _, _, _⟩ :=
            hUnpackSeam (M - 1) (by omega) (by omega)
          have hg0_vM : (us_seam (M - 1) (by omega))[0]'(by omega) = v_M :=
            hg0_p.trans (hGetEq _ _ (by omega))
          have hIdx : List.idxOf v_M (us_seam (M - 1) (by omega)) = 0 := by
            rw [← hg0_vM]; exact hN_p.idxOf_getElem 0 (by omega)
          rw [hv_m, husM_s, hLiftSeam (M - 1) (by omega) (by omega), hIdx,
              hModPred hK_pos m.isLt, hmM]
          split_ifs <;> omega
      · by_cases hmMLp : m.val = M + L_p
        · 
          have hv_m : orig (Fin.natAdd N_sd m) = v_M := by
            rw [hOrigNat]
            unfold cut2easBdryOrig
            dsimp only
            rw [dif_pos hG_pos, dif_neg (by omega : ¬ m.val ≤ M),
                dif_neg (by omega : ¬ m.val < M + L_p),
                dif_pos (by omega : m.val ≤ 2 * M + L_p)]
            exact hGetEq _ _ (by omega)
          refine hBuildPathSuffix m us_M d_M i_seam_M husM_len husM_nodup hOrdM_1 hOrdM_2
            (hv_m.symm ▸ hPermM) ?_ ?_ ?_ ?_
          · intro i hi
            rw [hv_m, hLiftVM, husM_nodup.idxOf_getElem i (by omega), hmMLp]
            split_ifs <;> omega
          · intro k hk_pos hk_hi
            have hNot := mt (hCutM ⟨i_seam_M + k, by omega⟩).mp (by dsimp only; omega)
            exact ⟨fun h => hNot (Or.inl h),
                   fun h => hNot (Or.inr (Or.inl h)),
                   fun h => hNot (Or.inr (Or.inr h))⟩
          · have hArr0 := hArrowPath v_M us_M hPermM i_seam_M (by omega)
            have hArr : (us_M[i_seam_M + 1]'(by omega), v_M) ∈
                combLinkArrows tris_sd (γ_seam[M - 1]'(by omega)) := by
              rw [← husM_s]; exact hArr0
            obtain ⟨hN_p, ho1_p, ho2_p, hg0_p, _, hP_p, _⟩ :=
              hUnpackSeam (M - 1) (by omega) (by omega)
            have hg0_vM : (us_seam (M - 1) (by omega))[0]'(by omega) = v_M :=
              hg0_p.trans (hGetEq _ _ (by omega))
            have hIdx := hPredCyc (γ_seam[M - 1]'(by omega)) v_M (us_M[i_seam_M + 1]'(by omega))
              (us_seam (M - 1) (by omega)) hN_p (by omega) hP_p hArr 0 (by omega) hg0_vM
            rw [husM_s, hLiftSeam (M - 1) (by omega) (by omega), hIdx, hModSucc m.isLt, hmMLp]
            split_ifs <;> omega
          · rw [hv_m, husM_d, hLiftEast (L_p - 1) (by omega) (by omega),
                hModPred hK_pos m.isLt, hmMLp]
            split_ifs <;> omega
        · 
          let j : ℕ := m.val - M
          have hj_def : j = m.val - M := rfl
          have hj : j < L_p := by omega
          have hj_pos : 0 < j := by omega
          have hv_m : orig (Fin.natAdd N_sd m) = cyc_p_sd[j]'hj := by
            rw [hOrigNat]
            unfold cut2easBdryOrig
            dsimp only
            rw [dif_pos hG_pos, dif_neg (by omega : ¬ m.val ≤ M),
                dif_pos (by omega : m.val < M + L_p)]
          let d_e : ℕ := (combLinkArrows tris_sd (cyc_p_sd[j]'hj)).length
          obtain ⟨hLen_e0, hN_e0, _, hd2_e0, hg0_e0, hgd_e0, hP_e0, hCut_e0⟩ :=
            hSpecEast hG5 hLm3 hLp3 j hj hj_pos
          have hLen_e : (us_east j hj).length = d_e + 1 := hLen_e0
          have hd2_e : 2 ≤ d_e := hd2_e0
          have hg0_e : (us_east j hj)[0]'(by omega) =
              cyc_p_sd[(j + 1) % L_p]'(Nat.mod_lt _ hLp_pos) := hg0_e0 (by omega)
          have hgd_e : (us_east j hj)[d_e]'(by omega) =
              cyc_p_sd[(j + L_p - 1) % L_p]'(Nat.mod_lt _ hLp_pos) := hgd_e0 (by omega)
          refine hBuildFullPath m (us_east j hj) d_e hLen_e hN_e0 hd2_e
            (hv_m.symm ▸ hP_e0) ?_ ?_ ?_ ?_
          · intro x
            rw [hv_m, hLiftEast j hj hj_pos]
            omega
          · intro k hk_pos hk_hi
            have hNot := mt (hCut_e0 ⟨k, by omega⟩).mp (by dsimp only; omega)
            exact ⟨fun h => hNot (Or.inl h),
                   fun h => hNot (Or.inr (Or.inl h)),
                   fun h => hNot (Or.inr (Or.inr h))⟩
          · have hArr0 := hArrowPath (cyc_p_sd[j]'hj) (us_east j hj) hP_e0 0 (by omega)
            by_cases hj1 : j + 1 = L_p
            · have h0_vM : (us_east j hj)[0]'(by omega) = v_M := by
                have hmod : (j + 1) % L_p = 0 := by rw [hj1, Nat.mod_self]
                exact (hg0_e.trans (hGetEq _ _ hmod)).trans hvM_eq_p0.symm
              have hArr : ((us_east j hj)[1]'(by omega), cyc_p_sd[j]'hj) ∈
                  combLinkArrows tris_sd v_M := by
                rw [← h0_vM]; exact hArr0
              have husM_d_j : us_M[d_M]'(by omega) = cyc_p_sd[j]'hj :=
                husM_d.trans (hGetEq _ _ (by omega))
              obtain ⟨_, hIdx⟩ := hPredPath v_M (cyc_p_sd[j]'hj) ((us_east j hj)[1]'(by omega))
                us_M husM_nodup hPermM hArr d_M (by omega) husM_d_j
              rw [h0_vM, hLiftVM, hIdx, hModSucc m.isLt]
              split_ifs <;> omega
            · have hj1_lt : j + 1 < L_p := by omega
              have h0_eq : (us_east j hj)[0]'(by omega) = cyc_p_sd[j + 1]'hj1_lt :=
                hg0_e.trans (hGetEq _ _ (Nat.mod_eq_of_lt hj1_lt))
              rw [h0_eq, hLiftEast (j + 1) hj1_lt (by omega), hModSucc m.isLt]
              split_ifs <;> omega
          · have hmod_pred : (j + L_p - 1) % L_p = j - 1 := by
              rw [hModPred hLp_pos hj]; split_ifs <;> omega
            have hgd_eq : (us_east j hj)[d_e]'(by omega) = cyc_p_sd[j - 1]'(by omega) :=
              hgd_e.trans (hGetEq _ _ hmod_pred)
            by_cases hj_one : j = 1
            · have h_vM : cyc_p_sd[j - 1]'(by omega) = v_M :=
                (hGetEq _ _ (by omega)).trans hvM_eq_p0.symm
              have husM_0_j : us_M[0]'(by omega) = cyc_p_sd[j]'hj :=
                husM_0.trans (hGetEq _ _ hj_one.symm)
              have hIdx : List.idxOf (cyc_p_sd[j]'hj) us_M = 0 := by
                rw [← husM_0_j]; exact husM_nodup.idxOf_getElem 0 (by omega)
              rw [hv_m, hgd_eq, h_vM, hLiftVM, hIdx, hModPred hK_pos m.isLt]
              split_ifs <;> omega
            · have hj1_lt : j - 1 < L_p := by omega
              have hj1_pos : 0 < j - 1 := by omega
              rw [hv_m, hgd_eq, hLiftEast (j - 1) hj1_lt hj1_pos, hModPred hK_pos m.isLt]
              split_ifs <;> omega
    · by_cases hm2MLp : m.val = 2 * M + L_p
      · 
        have hv_m : orig (Fin.natAdd N_sd m) = v₀ := by
          rw [hOrigNat]
          unfold cut2easBdryOrig
          dsimp only
          rw [dif_pos hG_pos, dif_neg (by omega : ¬ m.val ≤ M),
              dif_neg (by omega : ¬ m.val < M + L_p),
              dif_pos (by omega : m.val ≤ 2 * M + L_p)]
          exact hGetEq _ _ (by omega)
        refine hBuildPathPrefix m us₀ d₀ i_seam₀ hus₀_len hus₀_nodup hOrd₀_1 hOrd₀_2
          (hv_m.symm ▸ hPerm₀) ?_ ?_ ?_ ?_
        · intro i hi
          rw [hv_m, hLiftV0, hus₀_nodup.idxOf_getElem i (by omega), hm2MLp]
          split_ifs <;> omega
        · intro k hk_pos hk_hi
          have hNot := mt (hCut₀ ⟨k, by omega⟩).mp (by dsimp only; omega)
          exact ⟨fun h => hNot (Or.inl h),
                 fun h => hNot (Or.inr (Or.inl h)),
                 fun h => hNot (Or.inr (Or.inr h))⟩
        · rw [hus₀_0, hLiftWest (L_m - 1) (by omega) (by omega), hModSucc m.isLt, hm2MLp]
          split_ifs <;> omega
        · obtain ⟨hN_1, ho1_1, ho2_1, _, hp_1, _, _⟩ :=
            hUnpackSeam 1 (by omega) (by omega)
          have hp1_v0 : (us_seam 1 (by omega))[i_prev_seam 1 (by omega)]'(by omega) = v₀ := hp_1
          have hIdx : List.idxOf v₀ (us_seam 1 (by omega)) = i_prev_seam 1 (by omega) := by
            rw [← hp1_v0]; exact hN_1.idxOf_getElem _ (by omega)
          rw [hv_m, hus₀_s, hLiftSeam 1 (by omega) (by omega), hIdx,
              hModPred hK_pos m.isLt, hm2MLp]
          split_ifs <;> omega
      · 
        let s : ℕ := K - m.val
        have hs_def : s = K - m.val := rfl
        have hs : s < L_m := by omega
        have hs_pos : 0 < s := by omega
        have hv_m : orig (Fin.natAdd N_sd m) = cyc_m_sd[s]'hs := by
          rw [hOrigNat]
          unfold cut2easBdryOrig
          dsimp only
          rw [dif_pos hG_pos, dif_neg (by omega : ¬ m.val ≤ M),
              dif_neg (by omega : ¬ m.val < M + L_p),
              dif_neg (by omega : ¬ m.val ≤ 2 * M + L_p)]
        let d_w : ℕ := (combLinkArrows tris_sd (cyc_m_sd[s]'hs)).length
        obtain ⟨hLen_w0, hN_w0, _, hd2_w0, hg0_w0, hgd_w0, hP_w0, hCut_w0⟩ :=
          hSpecWest hG5 hLm3 hLp3 s hs hs_pos
        have hLen_w : (us_west s hs).length = d_w + 1 := hLen_w0
        have hd2_w : 2 ≤ d_w := hd2_w0
        have hg0_w : (us_west s hs)[0]'(by omega) =
            cyc_m_sd[(s + L_m - 1) % L_m]'(Nat.mod_lt _ hLm_pos) := hg0_w0 (by omega)
        have hgd_w : (us_west s hs)[d_w]'(by omega) =
            cyc_m_sd[(s + 1) % L_m]'(Nat.mod_lt _ hLm_pos) := hgd_w0 (by omega)
        refine hBuildFullPath m (us_west s hs) d_w hLen_w hN_w0 hd2_w
          (hv_m.symm ▸ hP_w0) ?_ ?_ ?_ ?_
        · intro x
          rw [hv_m, hLiftWest s hs hs_pos]
          omega
        · intro k hk_pos hk_hi
          have hNot := mt (hCut_w0 ⟨k, by omega⟩).mp (by dsimp only; omega)
          exact ⟨fun h => hNot (Or.inl h),
                 fun h => hNot (Or.inr (Or.inl h)),
                 fun h => hNot (Or.inr (Or.inr h))⟩
        · have hArr0 := hArrowPath (cyc_m_sd[s]'hs) (us_west s hs) hP_w0 0 (by omega)
          have hmod_pred : (s + L_m - 1) % L_m = s - 1 := by
            rw [hModPred hLm_pos hs]; split_ifs <;> omega
          have hg0_eq : (us_west s hs)[0]'(by omega) = cyc_m_sd[s - 1]'(by omega) :=
            hg0_w.trans (hGetEq _ _ hmod_pred)
          by_cases hs_one : s = 1
          · have h0_v0 : (us_west s hs)[0]'(by omega) = v₀ :=
              (hg0_eq.trans (hGetEq _ _ (by omega))).trans hv0_eq_m0.symm
            have hArr : ((us_west s hs)[1]'(by omega), cyc_m_sd[s]'hs) ∈
                combLinkArrows tris_sd v₀ := by
              rw [← h0_v0]; exact hArr0
            have hus₀_d_s : us₀[d₀]'(by omega) = cyc_m_sd[s]'hs :=
              hus₀_d.trans (hGetEq _ _ hs_one.symm)
            obtain ⟨_, hIdx⟩ := hPredPath v₀ (cyc_m_sd[s]'hs) ((us_west s hs)[1]'(by omega))
              us₀ hus₀_nodup hPerm₀ hArr d₀ (by omega) hus₀_d_s
            rw [h0_v0, hLiftV0, hIdx, hModSucc m.isLt]
            split_ifs <;> omega
          · have hs1_lt : s - 1 < L_m := by omega
            have hs1_pos : 0 < s - 1 := by omega
            rw [hg0_eq, hLiftWest (s - 1) hs1_lt hs1_pos, hModSucc m.isLt]
            split_ifs <;> omega
        · by_cases hs1 : s + 1 = L_m
          · have hd_v0 : (us_west s hs)[d_w]'(by omega) = v₀ := by
              have hmod : (s + 1) % L_m = 0 := by rw [hs1, Nat.mod_self]
              exact (hgd_w.trans (hGetEq _ _ hmod)).trans hv0_eq_m0.symm
            have hus₀_0_s : us₀[0]'(by omega) = cyc_m_sd[s]'hs :=
              hus₀_0.trans (hGetEq _ _ (by omega))
            have hIdx : List.idxOf (cyc_m_sd[s]'hs) us₀ = 0 := by
              rw [← hus₀_0_s]; exact hus₀_nodup.idxOf_getElem 0 (by omega)
            rw [hv_m, hd_v0, hLiftV0, hIdx, hModPred hK_pos m.isLt]
            split_ifs <;> omega
          · have hs1_lt : s + 1 < L_m := by omega
            have hd_eq : (us_west s hs)[d_w]'(by omega) = cyc_m_sd[s + 1]'hs1_lt :=
              hgd_w.trans (hGetEq _ _ (Nat.mod_eq_of_lt hs1_lt))
            rw [hv_m, hd_eq, hLiftWest (s + 1) hs1_lt (by omega), hModPred hK_pos m.isLt]
            split_ifs <;> omega

  
  have hSeamIntChains : ∀ m : Fin K,
      ((0 < m.val ∧ m.val < M) ∨ (M + L_p < m.val ∧ m.val < 2 * M + L_p)) →
      ∃ S : List (Fin N_sd), IsSectorChain m S := by
    intro m hSeam
    have hm_lt := m.isLt
    let b : Fin N_D := Fin.natAdd N_sd m
    rcases hSeam with ⟨hm_pos, hm_M⟩ | ⟨hm_lo, hm_hi⟩
    · 
      let r : ℕ := m.val
      have hr_def : r = m.val := rfl
      have hr : r < M := hm_M
      have hr_pos : 0 < r := hm_pos
      have hv_m : orig b = γ_seam[r]'(by omega) := by
        rw [hOrigNat]
        unfold cut2easBdryOrig
        dsimp only
        rw [dif_pos hG_pos, dif_pos (by omega : m.val ≤ M)]
      obtain ⟨hN_r, ho1_r, ho2_r, hg0_r, hgp_r, hP_r, hCut_r⟩ := hUnpackSeam r hr hr_pos
      let us_r : List (Fin N_sd) := us_seam r hr
      let d_r : ℕ := us_r.length
      let ip : ℕ := i_prev_seam r hr
      have hd_r_def : d_r = (us_seam r hr).length := rfl
      have hip_def : ip = i_prev_seam r hr := rfl
      let S : List (Fin N_sd) := List.ofFn (fun k : Fin (ip + 1) => us_r[k.val]'(by omega))
      have hSLen : S.length = ip + 1 := List.length_ofFn
      have hSNodup : S.Nodup := List.nodup_ofFn.mpr fun k₁ k₂ hEq =>
        Fin.ext (hN_r.getElem_inj_iff.mp hEq)
      refine ⟨S, by omega, hSNodup, ?_, ?_, ?_, ?_⟩
      · rw [hv_m]
        let arrowNat : ℕ → Fin N_sd × Fin N_sd := fun i =>
          if hi : i < d_r then
            (us_r[i]'hi, us_r[(i + 1) % d_r]'(Nat.mod_lt _ (by omega)))
          else (v₀, v₀)
        have hMapEq :
            ((List.finRange d_r).map fun i =>
              (us_r[i.val]'i.isLt,
               us_r[(i.val + 1) % d_r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            (List.range d_r).map arrowNat := by
          refine List.ext_getElem (by simp [d_r]) (fun i h1 h2 => ?_)
          have hi : i < d_r := by simpa using h2
          simp [arrowNat, hi, hFinCast]
        let predB : Fin N_sd × Fin N_sd → Bool :=
          fun q => decide (lift (γ_seam[r]'(by omega)) q.1 = b)
        have hPermFilt := (hMapEq ▸ hP_r).filter predB
        rw [List.filter_map] at hPermFilt
        have hFiltRange := hRangeFilter d_r 0 ip (predB ∘ arrowNat) (by omega) (fun i hi => by
          simp only [Function.comp_apply, arrowNat, hi, ↓reduceDIte, predB, decide_eq_true_eq,
            Fin.ext_iff, b, Fin.val_natAdd]
          rw [hLiftSeam r hr hr_pos, hN_r.idxOf_getElem i hi]
          split_ifs <;> omega)
        rw [hFiltRange] at hPermFilt
        have hRhsEq :
            List.map arrowNat (List.map (fun k => 0 + k) (List.range ip)) =
            (List.finRange (S.length - 1)).map fun k =>
              (S[k.val]'(by have := k.isLt; omega),
               S[k.val + 1]'(by have := k.isLt; omega)) := by
          refine List.ext_getElem (by simp [hSLen]) (fun k h1 h2 => ?_)
          have hk : k < ip := by simpa using h1
          have hk_d : k < d_r := by omega
          have hmod : (k + 1) % d_r = k + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, hFinCast,
            Nat.zero_add, arrowNat, hk_d, ↓reduceDIte, S, List.getElem_ofFn]
          exact Prod.ext rfl (hGetEq _ _ hmod)
        rwa [hRhsEq] at hPermFilt
      · intro k hk hk_pos
        have hEq : S[k]'(Nat.lt_of_succ_lt hk) = us_r[k]'(by omega) := by
          simp only [S, List.getElem_ofFn]
        rw [hEq]
        have hNot := mt (hCut_r ⟨k, by omega⟩).mp (by dsimp only; omega)
        exact ⟨fun h => hNot (Or.inl h),
               fun h => hNot (Or.inr (Or.inl h)),
               fun h => hNot (Or.inr (Or.inr h))⟩
      · intro h1
        have h0Eq : S[0]'(by omega) = γ_seam[r + 1]'(by omega) := by
          simp only [S, List.getElem_ofFn]; exact hg0_r
        have h1Eq : S[1]'h1 = us_r[1]'(by omega) := by simp only [S, List.getElem_ofFn]
        have hArr0 := hArrowCyc (γ_seam[r]'(by omega)) us_r hP_r 0 (by omega)
        have hmod1 : (0 + 1) % d_r = 1 := Nat.mod_eq_of_lt (by omega)
        have hArr : (us_r[1]'(by omega), γ_seam[r]'(by omega)) ∈
            combLinkArrows tris_sd (γ_seam[r + 1]'(by omega)) := by
          have hmEq : us_r[(0 + 1) % d_r]'(Nat.mod_lt _ (by omega)) = us_r[1]'(by omega) :=
            hGetEq _ _ hmod1
          rw [← hmEq, ← hg0_r]; exact hArr0
        rw [h0Eq, h1Eq]
        by_cases hr1 : r + 1 = M
        · have hvM_eq : γ_seam[r + 1]'(by omega) = v_M := hGetEq _ _ hr1
          have hArrM : (us_r[1]'(by omega), γ_seam[r]'(by omega)) ∈ combLinkArrows tris_sd v_M :=
            hvM_eq ▸ hArr
          have husM_s_r : us_M[i_seam_M]'(by omega) = γ_seam[r]'(by omega) :=
            husM_s.trans (hGetEq _ _ (by omega))
          obtain ⟨_, hIdx⟩ := hPredPath v_M (γ_seam[r]'(by omega)) (us_r[1]'(by omega))
            us_M husM_nodup hPermM hArrM i_seam_M (by omega) husM_s_r
          rw [hvM_eq, hLiftVM, hIdx, hModSucc m.isLt]
          split_ifs <;> omega
        · have hr1_lt : r + 1 < M := by omega
          obtain ⟨hN_n, ho1_n, ho2_n, _, hgp_n, hP_n, _⟩ :=
            hUnpackSeam (r + 1) hr1_lt (by omega)
          have hgp_n_r :
              (us_seam (r + 1) hr1_lt)[i_prev_seam (r + 1) hr1_lt]'(by omega) =
              γ_seam[r]'(by omega) :=
            hgp_n.trans (hGetEq _ _ (by omega))
          have hIdx := hPredCyc (γ_seam[r + 1]'(by omega)) (γ_seam[r]'(by omega))
            (us_r[1]'(by omega)) (us_seam (r + 1) hr1_lt) hN_n (by omega) hP_n hArr
            (i_prev_seam (r + 1) hr1_lt) (by omega) hgp_n_r
          rw [hLiftSeam (r + 1) hr1_lt (by omega), hIdx, hModSucc m.isLt]
          split_ifs <;> omega
      · intro hL
        have hLastEq : S[S.length - 1]'hL = γ_seam[r - 1]'(by omega) := by
          have hSub : S.length - 1 = ip := by omega
          have : S[S.length - 1]'hL = S[ip]'(by omega) := hGetEq _ _ hSub
          rw [this]; simp only [S, List.getElem_ofFn]; exact hgp_r
        rw [hv_m, hLastEq]
        by_cases hr_one : r = 1
        · have hv0_eq : γ_seam[r - 1]'(by omega) = v₀ := hGetEq _ _ (by omega)
          have hus₀_s_r : us₀[i_seam₀]'(by omega) = γ_seam[r]'(by omega) :=
            hus₀_s.trans (hGetEq _ _ hr_one.symm)
          have hIdx : List.idxOf (γ_seam[r]'(by omega)) us₀ = i_seam₀ := by
            rw [← hus₀_s_r]; exact hus₀_nodup.idxOf_getElem i_seam₀ (by omega)
          rw [hv0_eq, hLiftV0, hIdx, hModPred hK_pos m.isLt]
          split_ifs <;> omega
        · have hr1_lt : r - 1 < M := by omega
          have hr1_pos : 0 < r - 1 := by omega
          obtain ⟨hN_p, ho1_p, ho2_p, hg0_p, _, _, _⟩ :=
            hUnpackSeam (r - 1) hr1_lt hr1_pos
          have hg0_p_r : (us_seam (r - 1) hr1_lt)[0]'(by omega) = γ_seam[r]'(by omega) :=
            hg0_p.trans (hGetEq _ _ (by omega))
          have hIdx : List.idxOf (γ_seam[r]'(by omega)) (us_seam (r - 1) hr1_lt) = 0 := by
            rw [← hg0_p_r]; exact hN_p.idxOf_getElem 0 (by omega)
          rw [hLiftSeam (r - 1) hr1_lt hr1_pos, hIdx, hModPred hK_pos m.isLt]
          split_ifs <;> omega
    · 
      let r : ℕ := 2 * M + L_p - m.val
      have hr_def : r = 2 * M + L_p - m.val := rfl
      have hr : r < M := by omega
      have hr_pos : 0 < r := by omega
      have hv_m : orig b = γ_seam[r]'(by omega) := by
        rw [hOrigNat]
        unfold cut2easBdryOrig
        dsimp only
        rw [dif_pos hG_pos, dif_neg (by omega : ¬ m.val ≤ M),
            dif_neg (by omega : ¬ m.val < M + L_p),
            dif_pos (by omega : m.val ≤ 2 * M + L_p)]
      obtain ⟨hN_r, ho1_r, ho2_r, hg0_r, hgp_r, hP_r, hCut_r⟩ := hUnpackSeam r hr hr_pos
      let us_r : List (Fin N_sd) := us_seam r hr
      let d_r : ℕ := us_r.length
      let ip : ℕ := i_prev_seam r hr
      have hd_r_def : d_r = (us_seam r hr).length := rfl
      have hip_def : ip = i_prev_seam r hr := rfl
      have hd_r_pos : 0 < d_r := by omega
      let S : List (Fin N_sd) := List.ofFn (fun k : Fin (d_r - ip + 1) =>
        us_r[(ip + k.val) % d_r]'(Nat.mod_lt _ hd_r_pos))
      have hSLen : S.length = d_r - ip + 1 := List.length_ofFn
      have hWrapEval : ∀ k ≤ d_r - ip,
          (ip + k) % d_r = if k = d_r - ip then 0 else ip + k := by
        intro k hk
        split_ifs with h
        · have : ip + k = d_r := by omega
          rw [this, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      have hSNodup : S.Nodup := List.nodup_ofFn.mpr fun k₁ k₂ hEq => by
        have hk1 := k₁.isLt
        have hk2 := k₂.isLt
        have hModEq := hN_r.getElem_inj_iff.mp hEq
        rw [hWrapEval k₁.val (by omega), hWrapEval k₂.val (by omega)] at hModEq
        split_ifs at hModEq <;> exact Fin.ext (by omega)
      refine ⟨S, by omega, hSNodup, ?_, ?_, ?_, ?_⟩
      · rw [hv_m]
        let arrowNat : ℕ → Fin N_sd × Fin N_sd := fun i =>
          if hi : i < d_r then
            (us_r[i]'hi, us_r[(i + 1) % d_r]'(Nat.mod_lt _ hd_r_pos))
          else (v₀, v₀)
        have hMapEq :
            ((List.finRange d_r).map fun i =>
              (us_r[i.val]'i.isLt,
               us_r[(i.val + 1) % d_r]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
            (List.range d_r).map arrowNat := by
          refine List.ext_getElem (by simp [d_r]) (fun i h1 h2 => ?_)
          have hi : i < d_r := by simpa using h2
          simp [arrowNat, hi, hFinCast]
        let predB : Fin N_sd × Fin N_sd → Bool :=
          fun q => decide (lift (γ_seam[r]'(by omega)) q.1 = b)
        have hPermFilt := (hMapEq ▸ hP_r).filter predB
        rw [List.filter_map] at hPermFilt
        have hFiltRange := hRangeFilter d_r ip (d_r - ip) (predB ∘ arrowNat) (by omega)
          (fun i hi => by
            simp only [Function.comp_apply, arrowNat, hi, ↓reduceDIte, predB, decide_eq_true_eq,
              Fin.ext_iff, b, Fin.val_natAdd]
            rw [hLiftSeam r hr hr_pos, hN_r.idxOf_getElem i hi]
            split_ifs <;> omega)
        rw [hFiltRange] at hPermFilt
        have hRhsEq :
            List.map arrowNat (List.map (fun k => ip + k) (List.range (d_r - ip))) =
            (List.finRange (S.length - 1)).map fun k =>
              (S[k.val]'(by have := k.isLt; omega),
               S[k.val + 1]'(by have := k.isLt; omega)) := by
          refine List.ext_getElem (by simp [hSLen]) (fun k h1 h2 => ?_)
          have hk : k < d_r - ip := by simpa using h1
          have hk_d : ip + k < d_r := by omega
          have hmod0 : (ip + k) % d_r = ip + k := Nat.mod_eq_of_lt hk_d
          have hmod1 : (ip + (k + 1)) % d_r = (ip + k + 1) % d_r := rfl
          simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, hFinCast,
            arrowNat, hk_d, ↓reduceDIte, S, List.getElem_ofFn]
          exact Prod.ext (hGetEq _ _ hmod0.symm) (hGetEq _ _ hmod1.symm)
        rwa [hRhsEq] at hPermFilt
      · intro k hk hk_pos
        have hk_lt : k < d_r - ip := by omega
        have hmod : (ip + k) % d_r = ip + k := Nat.mod_eq_of_lt (by omega)
        have hEq : S[k]'(Nat.lt_of_succ_lt hk) = us_r[ip + k]'(by omega) := by
          simp only [S, List.getElem_ofFn]; exact hGetEq _ _ hmod
        rw [hEq]
        have hNot := mt (hCut_r ⟨ip + k, by omega⟩).mp (by dsimp only; omega)
        exact ⟨fun h => hNot (Or.inl h),
               fun h => hNot (Or.inr (Or.inl h)),
               fun h => hNot (Or.inr (Or.inr h))⟩
      · intro h1
        have hmod0 : (ip + 0) % d_r = ip := by
          rw [Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
        have hmod1 : (ip + 1) % d_r = ip + 1 := Nat.mod_eq_of_lt (by omega)
        have h0Eq : S[0]'(by omega) = γ_seam[r - 1]'(by omega) := by
          simp only [S, List.getElem_ofFn]; exact (hGetEq _ _ hmod0).trans hgp_r
        have h1Eq : S[1]'h1 = us_r[ip + 1]'(by omega) := by
          simp only [S, List.getElem_ofFn]; exact hGetEq _ _ hmod1
        have hArr0 := hArrowCyc (γ_seam[r]'(by omega)) us_r hP_r ip (by omega)
        have hArr : (us_r[ip + 1]'(by omega), γ_seam[r]'(by omega)) ∈
            combLinkArrows tris_sd (γ_seam[r - 1]'(by omega)) := by
          have hmEq : us_r[(ip + 1) % d_r]'(Nat.mod_lt _ hd_r_pos) = us_r[ip + 1]'(by omega) :=
            hGetEq _ _ hmod1
          rw [← hmEq, ← hgp_r]; exact hArr0
        rw [h0Eq, h1Eq]
        by_cases hr_one : r = 1
        · have hv0_eq : γ_seam[r - 1]'(by omega) = v₀ := hGetEq _ _ (by omega)
          have hArrV0 : (us_r[ip + 1]'(by omega), γ_seam[r]'(by omega)) ∈
              combLinkArrows tris_sd v₀ := hv0_eq ▸ hArr
          have hus₀_s_r : us₀[i_seam₀]'(by omega) = γ_seam[r]'(by omega) :=
            hus₀_s.trans (hGetEq _ _ hr_one.symm)
          obtain ⟨_, hIdx⟩ := hPredPath v₀ (γ_seam[r]'(by omega)) (us_r[ip + 1]'(by omega))
            us₀ hus₀_nodup hPerm₀ hArrV0 i_seam₀ (by omega) hus₀_s_r
          rw [hv0_eq, hLiftV0, hIdx, hModSucc m.isLt]
          split_ifs <;> omega
        · have hr1_lt : r - 1 < M := by omega
          have hr1_pos : 0 < r - 1 := by omega
          obtain ⟨hN_p, ho1_p, ho2_p, hg0_p, _, hP_p, _⟩ :=
            hUnpackSeam (r - 1) hr1_lt hr1_pos
          have hg0_p_r : (us_seam (r - 1) hr1_lt)[0]'(by omega) = γ_seam[r]'(by omega) :=
            hg0_p.trans (hGetEq _ _ (by omega))
          have hIdx := hPredCyc (γ_seam[r - 1]'(by omega)) (γ_seam[r]'(by omega))
            (us_r[ip + 1]'(by omega)) (us_seam (r - 1) hr1_lt) hN_p (by omega) hP_p hArr
            0 (by omega) hg0_p_r
          rw [hLiftSeam (r - 1) hr1_lt hr1_pos, hIdx, hModSucc m.isLt]
          split_ifs <;> omega
      · intro hL
        have hLastEq : S[S.length - 1]'hL = γ_seam[r + 1]'(by omega) := by
          have hSub : S.length - 1 = d_r - ip := by omega
          have h1 : S[S.length - 1]'hL = S[d_r - ip]'(by omega) := hGetEq _ _ hSub
          have hmodLast : (ip + (d_r - ip)) % d_r = 0 := by
            rw [show ip + (d_r - ip) = d_r by omega, Nat.mod_self]
          rw [h1]; simp only [S, List.getElem_ofFn]
          exact (hGetEq _ _ hmodLast).trans hg0_r
        rw [hv_m, hLastEq]
        by_cases hr1 : r + 1 = M
        · have hvM_eq : γ_seam[r + 1]'(by omega) = v_M := hGetEq _ _ hr1
          have husM_s_r : us_M[i_seam_M]'(by omega) = γ_seam[r]'(by omega) :=
            husM_s.trans (hGetEq _ _ (by omega))
          have hIdx : List.idxOf (γ_seam[r]'(by omega)) us_M = i_seam_M := by
            rw [← husM_s_r]; exact husM_nodup.idxOf_getElem i_seam_M (by omega)
          rw [hvM_eq, hLiftVM, hIdx, hModPred hK_pos m.isLt]
          split_ifs <;> omega
        · have hr1_lt : r + 1 < M := by omega
          obtain ⟨hN_n, ho1_n, ho2_n, _, hgp_n, _, _⟩ :=
            hUnpackSeam (r + 1) hr1_lt (by omega)
          have hgp_n_r :
              (us_seam (r + 1) hr1_lt)[i_prev_seam (r + 1) hr1_lt]'(by omega) =
              γ_seam[r]'(by omega) :=
            hgp_n.trans (hGetEq _ _ (by omega))
          have hIdx : List.idxOf (γ_seam[r]'(by omega)) (us_seam (r + 1) hr1_lt) =
              i_prev_seam (r + 1) hr1_lt := by
            rw [← hgp_n_r]; exact hN_n.idxOf_getElem _ (by omega)
          rw [hLiftSeam (r + 1) hr1_lt (by omega), hIdx, hModPred hK_pos m.isLt]
          split_ifs <;> omega

  
  have hBdryPath : ∀ m : Fin K,
      let b := Fin.natAdd N_sd m
      let lkEdges := (tris_D.filter (fun f => decide (b ∈ f))).map (fun f => f \ {b})
      ∃ W : List (Fin N_D),
        3 ≤ W.length ∧ W.Nodup ∧
        (∀ h0 : 0 < W.length,
          W[0]'h0 = Fin.natAdd N_sd ⟨(m.val + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) ∧
        (∀ hL : W.length - 1 < W.length,
          W[W.length - 1]'hL =
            Fin.natAdd N_sd ⟨(m.val + K - 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)⟩) ∧
        (∀ s : ℕ, ∀ hs : s + 1 < W.length, 0 < s →
          (W[s]'(Nat.lt_of_succ_lt hs)).val < N_sd) ∧
        lkEdges.Perm ((List.finRange (W.length - 1)).map (fun s =>
          ({W[s.val]'(by have := s.isLt; omega),
            W[s.val + 1]'(by have := s.isLt; omega)} : Finset (Fin N_D)))) := by
    intro m
    by_cases hSeam : (0 < m.val ∧ m.val < M) ∨ (M + L_p < m.val ∧ m.val < 2 * M + L_p)
    · obtain ⟨S, hS⟩ := hSeamIntChains m hSeam
      exact hChainToPath m S hS
    · have hLoop : m.val = 0 ∨ (M ≤ m.val ∧ m.val ≤ M + L_p) ∨ 2 * M + L_p ≤ m.val := by omega
      obtain ⟨S, hS⟩ := hBdryLoopChains m hLoop
      exact hChainToPath m S hS

  
  have hMemOfLkPos : ∀ w₀ : Fin N_D,
      0 < ((tris_D.filter (fun f => decide (w₀ ∈ f))).map (fun f => f \ {w₀})).length →
      w₀ ∈ surf2Verts N_D tris_D := by
    intro w₀ hPos
    rw [List.length_map] at hPos
    obtain ⟨f, hf_filt⟩ := List.length_pos_iff_exists_mem.mp hPos
    obtain ⟨hf_mem, hw₀_dec⟩ := List.mem_filter.mp hf_filt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, f, hf_mem, of_decide_eq_true hw₀_dec⟩

  have hLiftShape : ∀ a x : Fin N_sd,
      (∃ u : Fin N_sd, u ∉ cyc_m_sd ∧ u ∉ cyc_p_sd ∧ u ∉ γ_seam ∧ lift a x = Fin.castAdd K u) ∨
      (∃ m : Fin K, lift a x = Fin.natAdd N_sd m) := by
    intro a x
    unfold lift cut2easLiftCorner
    dsimp only
    rw [dif_pos hLenAll]
    by_cases hv0 : a = γ_seam[0]'(by omega)
    · rw [dif_pos hv0]; exact Or.inr ⟨_, rfl⟩
    · rw [dif_neg hv0]
      by_cases hvM : a = γ_seam[M]'(by omega)
      · rw [dif_pos hvM]; exact Or.inr ⟨_, rfl⟩
      · rw [dif_neg hvM]
        by_cases hvg : a ∈ γ_seam
        · rw [dif_pos hvg]
          have hr_lt : List.idxOf a γ_seam < γ_seam.length := List.idxOf_lt_length_of_mem hvg
          have ha_eq : γ_seam[List.idxOf a γ_seam]'hr_lt = a := List.getElem_idxOf hr_lt
          have hr_ne0 : List.idxOf a γ_seam ≠ 0 := fun h0 =>
            hv0 (ha_eq.symm.trans (hGetEq _ _ h0))
          have hr_neM : List.idxOf a γ_seam ≠ M := fun hM =>
            hvM (ha_eq.symm.trans (hGetEq _ _ hM))
          have hr_cond : 0 < List.idxOf a γ_seam ∧ List.idxOf a γ_seam < M := by omega
          rw [dif_pos hr_cond]
          exact Or.inr ⟨_, rfl⟩
        · rw [dif_neg hvg]
          by_cases hvp : a ∈ cyc_p_sd
          · rw [dif_pos hvp]
            have hj_lt : List.idxOf a cyc_p_sd < L_p := List.idxOf_lt_length_of_mem hvp
            have ha_eq : cyc_p_sd[List.idxOf a cyc_p_sd]'hj_lt = a := List.getElem_idxOf hj_lt
            have hj_ne0 : List.idxOf a cyc_p_sd ≠ 0 := fun h0 =>
              hvM ((ha_eq.symm.trans (hGetEq _ _ h0)).trans hvM_eq_p0.symm)
            have hj_cond : 0 < List.idxOf a cyc_p_sd ∧ List.idxOf a cyc_p_sd < L_p := by omega
            rw [dif_pos hj_cond]
            exact Or.inr ⟨_, rfl⟩
          · rw [dif_neg hvp]
            by_cases hvm : a ∈ cyc_m_sd
            · rw [dif_pos hvm]
              have hs_lt : List.idxOf a cyc_m_sd < L_m := List.idxOf_lt_length_of_mem hvm
              have ha_eq : cyc_m_sd[List.idxOf a cyc_m_sd]'hs_lt = a := List.getElem_idxOf hs_lt
              have hs_ne0 : List.idxOf a cyc_m_sd ≠ 0 := fun h0 =>
                hv0 ((ha_eq.symm.trans (hGetEq _ _ h0)).trans hv0_eq_m0.symm)
              have hs_cond : 0 < List.idxOf a cyc_m_sd ∧ List.idxOf a cyc_m_sd < L_m := by omega
              rw [dif_pos hs_cond]
              exact Or.inr ⟨_, rfl⟩
            · rw [dif_neg hvm]
              exact Or.inl ⟨a, hvm, hvp, hvg, rfl⟩

  have hVertsIff : ∀ w : Fin N_D,
      w ∈ surf2Verts N_D tris_D ↔
        (∃ u : Fin N_sd, u ∉ cyc_m_sd ∧ u ∉ cyc_p_sd ∧ u ∉ γ_seam ∧ w = Fin.castAdd K u) ∨
        (∃ m : Fin K, w = Fin.natAdd N_sd m) := by
    intro w
    constructor
    · intro hw
      rcases Finset.mem_filter.mp hw with ⟨_, f, hf_mem, hw_f⟩
      rcases List.mem_map.mp hf_mem with ⟨t, _, rfl⟩
      simp only [cut2easSlitTri, Finset.mem_insert, Finset.mem_singleton] at hw_f
      rcases hw_f with rfl | rfl | rfl
      · exact hLiftShape t.1 t.2.1
      · exact hLiftShape t.2.1 t.2.2
      · exact hLiftShape t.2.2 t.1
    · rintro (⟨u, huM, huP, huG, rfl⟩ | ⟨m, rfl⟩)
      · obtain ⟨U, hLenU, _, hPermU⟩ := hIntCyc u huM huP huG
        apply hMemOfLkPos
        have hEqLen := hPermU.length_eq
        simp only [List.length_map, List.length_finRange] at hEqLen ⊢
        omega
      · obtain ⟨W, hLenW, _, _, _, _, hPermW⟩ := hBdryPath m
        apply hMemOfLkPos
        have hEqLen := hPermW.length_eq
        simp only [List.length_map, List.length_finRange] at hEqLen ⊢
        omega

  exact ⟨hVertsIff, hIntCyc, hBdryPath⟩


theorem cut2eas_slit_comb_disk_and_bdry_walk : ∀ (N_sd : ℕ) (tris_sd : List (CombTri N_sd)) (cyc_m_sd cyc_p_sd γ_seam : List (Fin N_sd)),
      IsCut2EASCombSeamCut N_sd tris_sd cyc_m_sd cyc_p_sd γ_seam →
      IsCut2EASLinkAndSlotSpec tris_sd cyc_m_sd cyc_p_sd γ_seam →
      IsCut2EASSlitLinkDecomp tris_sd cyc_m_sd cyc_p_sd γ_seam →
      let K := 2 * (γ_seam.length - 1) + cyc_p_sd.length + cyc_m_sd.length
      let N_D := N_sd + K
      IsCombDisk2 N_D (cut2easTrisD tris_sd cyc_m_sd cyc_p_sd γ_seam) ∧
      IsBdryCycleWalk2 N_D (cut2easTrisD tris_sd cyc_m_sd cyc_p_sd γ_seam)
        (cut2easCycD N_sd (γ_seam.length - 1) cyc_p_sd.length cyc_m_sd.length) :=
by
  intro N_sd tris_sd cyc_m_sd cyc_p_sd γ_seam hCut hSlot hLink
  dsimp only
  rcases hCut with ⟨hAnn, hG5, hGNodup, hG0, hGM, hGEdges, _, _⟩
  rcases hAnn with ⟨_, hTrisSdNe, _, hTriDist, _, hConn_sd,
    hLm3, hLp3, hNodup_m, hNodup_p, hDisj_mp,
    hDirNodup, hBdryDir, hIntDirIff, hBdryEdges_sd, _, hChi_sd⟩
  rcases hSlot with ⟨_, hTrisDNodup, hSlitTriSpec, _⟩
  rcases hLink with ⟨hVertsIff, hIntLink, hBdryLink⟩
  let M : ℕ := γ_seam.length - 1
  let L_p : ℕ := cyc_p_sd.length
  let L_m : ℕ := cyc_m_sd.length
  let K : ℕ := 2 * M + L_p + L_m
  let N_D : ℕ := N_sd + K
  let tris_D : List (Finset (Fin N_D)) := cut2easTrisD tris_sd cyc_m_sd cyc_p_sd γ_seam
  let cyc_D : List (Fin N_D) := cut2easCycD N_sd M L_p L_m
  have hM4 : 4 ≤ M := by dsimp [M]; omega
  have hK_ge : 14 ≤ K := by dsimp [K, L_p, L_m]; omega
  have hK_pos : 0 < K := by omega

  
  have hModSucc : ∀ (d k : ℕ), k < d → (k + 1) % d = if k + 1 < d then k + 1 else 0 := by
    intro d k hk
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : k + 1 = d := by omega
      rw [heq, Nat.mod_self]
  have hModPred : ∀ (d k : ℕ), k < d → (k + d - 1) % d = if k = 0 then d - 1 else k - 1 := by
    intro d k hk
    split_ifs with h0
    · subst h0
      simp only [zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · have heq : k + d - 1 = (k - 1) + d := by omega
      rw [heq, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hReflTransSymm : ∀ {γ : Type} {R : γ → γ → Prop} {x y : γ},
      Relation.ReflTransGen R x y → (∀ a b, R a b → R b a) →
      Relation.ReflTransGen R y x := by
    intro γ R x y hxy hSymm
    induction hxy with
    | refl => exact .refl
    | tail _ hbc ih => exact .head (hSymm _ _ hbc) ih

  
  have hD1 : tris_D ≠ [] := by
    dsimp [tris_D, cut2easTrisD]
    cases h : tris_sd with
    | nil => exact absurd h hTrisSdNe
    | cons _ _ => simp
  have hD2 : tris_D.Nodup := hTrisDNodup
  have hD3 : ∀ f ∈ tris_D, f.card = 3 := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
    exact (hSlitTriSpec t ht).1

  
  let lkEdgesOf : Fin N_D → List (Finset (Fin N_D)) :=
    fun v => (tris_D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
  let lkVertsOf : Fin N_D → Finset (Fin N_D) :=
    fun v => Finset.univ.filter (fun u => ∃ s ∈ lkEdgesOf v, u ∈ s)
  have hMultEq : ∀ (v u : Fin N_D), u ≠ v →
      ((lkEdgesOf v).filter (fun s => decide (u ∈ s))).length =
        (tris_D.filter (fun f => decide ({v, u} ⊆ f))).length := by
    intro v u huv
    have hAux : ∀ L : List (Finset (Fin N_D)),
        (((L.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
          (fun s => decide (u ∈ s))).length =
        (L.filter (fun f => decide ({v, u} ⊆ f))).length := by
      intro L
      induction L with
      | nil => rfl
      | cons f fs ih =>
        have hiff : (v ∈ f ∧ u ∈ f \ {v}) ↔ ({v, u} : Finset (Fin N_D)) ⊆ f := by
          rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.insert_subset_iff,
            Finset.singleton_subset_iff]
          exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, huv⟩⟩
        by_cases hv : v ∈ f
        · by_cases hu : u ∈ f \ {v}
          · have hsub : ({v, u} : Finset (Fin N_D)) ⊆ f := hiff.mp ⟨hv, hu⟩
            simp [hv, hu, hsub, ih]
          · have hnsub : ¬ (({v, u} : Finset (Fin N_D)) ⊆ f) := fun hs => hu (hiff.mpr hs).2
            simp [hv, hu, hnsub, ih]
        · have hnsub : ¬ (({v, u} : Finset (Fin N_D)) ⊆ f) := fun hs => hv (hiff.mpr hs).1
          simp [hv, hnsub, ih]
    exact hAux tris_D
  have hLkVertIff : ∀ (v u : Fin N_D), u ≠ v →
      (u ∈ lkVertsOf v ↔ ∃ f ∈ tris_D, ({v, u} : Finset (Fin N_D)) ⊆ f) := by
    intro v u huv
    simp only [lkVertsOf, lkEdgesOf, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨f, ⟨hf, hv⟩, rfl⟩, hu⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hu
      exact ⟨f, hf, Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hu.1⟩⟩
    · rintro ⟨f, hf, hsub⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
      exact ⟨f \ {v}, ⟨f, ⟨hf, hsub.1⟩, rfl⟩,
        Finset.mem_sdiff.mpr ⟨hsub.2, by simp [huv]⟩⟩

  
  have hCycleLink : ∀ (lk : List (Finset (Fin N_D))) (U : List (Fin N_D)),
      3 ≤ U.length → U.Nodup →
      lk.Perm ((List.finRange U.length).map (fun r =>
        ({U[r.val]'r.isLt,
          U[(r.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))} :
            Finset (Fin N_D)))) →
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lk, u ∈ s)
      (∀ u : Fin N_D, u ∈ lkV ↔ u ∈ U) ∧
      IsSimpleGraphConn lkV lk ∧
      (∀ u ∈ lkV, (lk.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro lk U hU3 hUNodup hPerm lkV
    have hMemIff : ∀ u : Fin N_D, u ∈ lkV ↔ u ∈ U := by
      intro u
      simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, hs, hus⟩
        have hs' := hPerm.mem_iff.mp hs
        rcases List.mem_map.mp hs' with ⟨r, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hus
        rcases hus with rfl | rfl <;> exact List.getElem_mem _
      · intro hu
        rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
        let r : Fin U.length := ⟨i, hi⟩
        let s : Finset (Fin N_D) :=
          {U[r.val]'r.isLt, U[(r.val + 1) % U.length]'(Nat.mod_lt _ (by omega))}
        have hs_mem : s ∈ lk :=
          hPerm.mem_iff.mpr (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
        exact ⟨s, hs_mem, Finset.mem_insert_self _ _⟩
    have hReach0 : ∀ k : ℕ, ∀ hk : k < U.length,
        Relation.ReflTransGen (fun a b => ∃ c ∈ lk, a ∈ c ∧ b ∈ c)
          (U[0]'(by omega)) (U[k]'hk) := by
      intro k
      induction k with
      | zero => intro _; exact .refl
      | succ k ih =>
        intro hk1
        let r : Fin U.length := ⟨k, by omega⟩
        have hmod : (r.val + 1) % U.length = k + 1 := Nat.mod_eq_of_lt hk1
        let c : Finset (Fin N_D) :=
          {U[r.val]'r.isLt, U[(r.val + 1) % U.length]'(Nat.mod_lt _ (by omega))}
        have hc_mem : c ∈ lk :=
          hPerm.mem_iff.mpr (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
        have hUk : U[k]'(by omega) ∈ c := Finset.mem_insert_self _ _
        have hUk1 : U[k + 1]'hk1 ∈ c := by
          have heq : U[(r.val + 1) % U.length]'(Nat.mod_lt _ (by omega)) = U[k + 1]'hk1 := by
            simp only [hmod]
          rw [← heq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact (ih (by omega)).tail ⟨c, hc_mem, hUk, hUk1⟩
    have hConn : IsSimpleGraphConn lkV lk := by
      refine ⟨⟨U[0]'(by omega), (hMemIff _).mpr (List.getElem_mem _)⟩, ?_⟩
      intro u hu v hv
      rcases List.mem_iff_getElem.mp ((hMemIff u).mp hu) with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp ((hMemIff v).mp hv) with ⟨j, hj, rfl⟩
      have h1 := hReflTransSymm (hReach0 i hi) (fun a b ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩)
      exact h1.trans (hReach0 j hj)
    have hDeg2 : ∀ u ∈ lkV, (lk.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro u hu
      rcases List.mem_iff_getElem.mp ((hMemIff u).mp hu) with ⟨i, hi, rfl⟩
      let g : Fin U.length → Finset (Fin N_D) := fun r =>
        {U[r.val]'r.isLt, U[(r.val + 1) % U.length]'(Nat.mod_lt _ (by omega))}
      rw [(hPerm.filter (fun s => decide (U[i]'hi ∈ s))).length_eq, List.filter_map, List.length_map]
      let L_f := (List.finRange U.length).filter ((fun s => decide (U[i]'hi ∈ s)) ∘ g)
      have hLfNodup : L_f.Nodup := (List.nodup_finRange U.length).filter _
      change L_f.length = 2
      rw [← List.toFinset_card_of_nodup hLfNodup]
      let r₀ : Fin U.length := ⟨i, hi⟩
      let r_prev : Fin U.length :=
        ⟨if i = 0 then U.length - 1 else i - 1, by split_ifs <;> omega⟩
      have hne_r : r₀ ≠ r_prev := by
        intro hEq
        have hv_eq := congrArg Fin.val hEq
        dsimp [r₀, r_prev] at hv_eq
        split_ifs at hv_eq <;> omega
      have hSetEq : L_f.toFinset = ({r₀, r_prev} : Finset (Fin U.length)) := by
        ext r
        simp only [L_f, g, Function.comp_apply, List.mem_toFinset, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_insert,
          Finset.mem_singleton, hUNodup.getElem_inj_iff]
        rw [hModSucc U.length r.val r.isLt]
        dsimp [r₀, r_prev]
        rw [Fin.ext_iff, Fin.ext_iff]
        dsimp
        split_ifs <;> omega
      rw [hSetEq, Finset.card_pair hne_r]
    exact ⟨hMemIff, hConn, hDeg2⟩

  
  have hPathLink : ∀ (lk : List (Finset (Fin N_D))) (W : List (Fin N_D)),
      3 ≤ W.length → W.Nodup →
      lk.Perm ((List.finRange (W.length - 1)).map (fun s =>
        ({W[s.val]'(by have := s.isLt; omega),
          W[s.val + 1]'(by have := s.isLt; omega)} : Finset (Fin N_D)))) →
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lk, u ∈ s)
      (∀ u : Fin N_D, u ∈ lkV ↔ u ∈ W) ∧
      IsSimpleGraphConn lkV lk ∧
      (∀ r : ℕ, ∀ hr : r < W.length,
        (lk.filter (fun s => decide (W[r]'hr ∈ s))).length =
          if r = 0 ∨ r = W.length - 1 then 1 else 2) ∧
      (lkV.filter (fun u => (lk.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
      (∀ u ∈ lkV,
        (lk.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lk.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro lk W hW3 hWNodup hPerm lkV
    let p : ℕ := W.length - 1
    have hp2 : 2 ≤ p := by dsimp [p]; omega
    have hMemIff : ∀ u : Fin N_D, u ∈ lkV ↔ u ∈ W := by
      intro u
      simp only [lkV, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, hc, huc⟩
        have hc' := hPerm.mem_iff.mp hc
        rcases List.mem_map.mp hc' with ⟨s, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at huc
        rcases huc with rfl | rfl <;> exact List.getElem_mem _
      · intro hu
        rcases List.mem_iff_getElem.mp hu with ⟨r, hr, rfl⟩
        by_cases hrp : r < p
        · let s : Fin p := ⟨r, hrp⟩
          let c : Finset (Fin N_D) := {W[s.val]'(by omega), W[s.val + 1]'(by omega)}
          have hc_mem : c ∈ lk :=
            hPerm.mem_iff.mpr (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)
          exact ⟨c, hc_mem, Finset.mem_insert_self _ _⟩
        · have hr_eq : r = p := by omega
          let s : Fin p := ⟨p - 1, by omega⟩
          let c : Finset (Fin N_D) := {W[s.val]'(by omega), W[s.val + 1]'(by omega)}
          have hc_mem : c ∈ lk :=
            hPerm.mem_iff.mpr (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)
          have hWr_in : W[r]'hr ∈ c := by
            have heq : W[s.val + 1]'(by omega) = W[r]'hr := by
              congr 1; dsimp [s]; omega
            rw [← heq]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact ⟨c, hc_mem, hWr_in⟩
    have hReach0 : ∀ k : ℕ, ∀ hk : k < W.length,
        Relation.ReflTransGen (fun a b => ∃ c ∈ lk, a ∈ c ∧ b ∈ c)
          (W[0]'(by omega)) (W[k]'hk) := by
      intro k
      induction k with
      | zero => intro _; exact .refl
      | succ k ih =>
        intro hk1
        let s : Fin p := ⟨k, by dsimp [p]; omega⟩
        let c : Finset (Fin N_D) := {W[s.val]'(by omega), W[s.val + 1]'(by omega)}
        have hc_mem : c ∈ lk :=
          hPerm.mem_iff.mpr (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)
        exact (ih (by omega)).tail
          ⟨c, hc_mem, Finset.mem_insert_self _ _,
           Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hConn : IsSimpleGraphConn lkV lk := by
      refine ⟨⟨W[0]'(by omega), (hMemIff _).mpr (List.getElem_mem _)⟩, ?_⟩
      intro u hu v hv
      rcases List.mem_iff_getElem.mp ((hMemIff u).mp hu) with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp ((hMemIff v).mp hv) with ⟨j, hj, rfl⟩
      have h1 := hReflTransSymm (hReach0 i hi) (fun a b ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩)
      exact h1.trans (hReach0 j hj)
    have hDegFormula : ∀ r : ℕ, ∀ hr : r < W.length,
        (lk.filter (fun s => decide (W[r]'hr ∈ s))).length =
          if r = 0 ∨ r = W.length - 1 then 1 else 2 := by
      intro r hr
      let g : Fin p → Finset (Fin N_D) := fun s =>
        {W[s.val]'(by have := s.isLt; omega), W[s.val + 1]'(by have := s.isLt; omega)}
      rw [(hPerm.filter (fun c => decide (W[r]'hr ∈ c))).length_eq, List.filter_map, List.length_map]
      let L_f := (List.finRange p).filter ((fun c => decide (W[r]'hr ∈ c)) ∘ g)
      have hLfNodup : L_f.Nodup := (List.nodup_finRange p).filter _
      change L_f.length = if r = 0 ∨ r = W.length - 1 then 1 else 2
      rw [← List.toFinset_card_of_nodup hLfNodup]
      have hMemLf : ∀ s : Fin p, s ∈ L_f.toFinset ↔ (r = s.val ∨ r = s.val + 1) := by
        intro s
        simp only [L_f, g, Function.comp_apply, List.mem_toFinset, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_insert,
          Finset.mem_singleton, hWNodup.getElem_inj_iff]
      by_cases hr0 : r = 0
      · simp only [hr0, true_or, ↓reduceIte]
        have hSetEq : L_f.toFinset = ({⟨0, by omega⟩} : Finset (Fin p)) := by
          ext s; rw [hMemLf, Finset.mem_singleton, Fin.ext_iff]; dsimp; omega
        rw [hSetEq, Finset.card_singleton]
      · by_cases hrL : r = W.length - 1
        · simp only [hrL, or_true, ↓reduceIte]
          have hSetEq : L_f.toFinset = ({⟨p - 1, by omega⟩} : Finset (Fin p)) := by
            ext s; rw [hMemLf, Finset.mem_singleton, Fin.ext_iff]; dsimp [p] at *; omega
          rw [hSetEq, Finset.card_singleton]
        · simp only [hr0, hrL, or_self, ↓reduceIte]
          let s₁ : Fin p := ⟨r, by dsimp [p]; omega⟩
          let s₂ : Fin p := ⟨r - 1, by dsimp [p]; omega⟩
          have hne_s : s₁ ≠ s₂ := by
            intro hEq; have := congrArg Fin.val hEq; dsimp [s₁, s₂] at this; omega
          have hSetEq : L_f.toFinset = ({s₁, s₂} : Finset (Fin p)) := by
            ext s
            rw [hMemLf, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
            dsimp [s₁, s₂]; omega
          rw [hSetEq, Finset.card_pair hne_s]
    have hDeg12 : ∀ u ∈ lkV,
        (lk.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lk.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro u hu
      rcases List.mem_iff_getElem.mp ((hMemIff u).mp hu) with ⟨r, hr, rfl⟩
      rw [hDegFormula r hr]
      split_ifs <;> simp
    have hCardDeg1 :
        (lkV.filter (fun u => (lk.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 := by
      let e₀ : Fin N_D := W[0]'(by omega)
      let eL : Fin N_D := W[W.length - 1]'(by omega)
      have he_ne : e₀ ≠ eL := by
        dsimp [e₀, eL]
        rw [hWNodup.getElem_inj_iff]
        omega
      have hFilterEq :
          lkV.filter (fun u => (lk.filter (fun s => decide (u ∈ s))).length = 1) =
            ({e₀, eL} : Finset (Fin N_D)) := by
        ext u
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, h1⟩
          rcases List.mem_iff_getElem.mp ((hMemIff u).mp hu) with ⟨r, hr, rfl⟩
          rw [hDegFormula r hr] at h1
          by_cases hEnd : r = 0 ∨ r = W.length - 1
          · rcases hEnd with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · simp only [hEnd, ↓reduceIte] at h1; omega
        · rintro (rfl | rfl)
          · exact ⟨(hMemIff e₀).mpr (List.getElem_mem _), by
              simpa [e₀] using hDegFormula 0 (by omega)⟩
          · exact ⟨(hMemIff eL).mpr (List.getElem_mem _), by
              have h := hDegFormula (W.length - 1) (by omega)
              simpa [eL] using h⟩
      rw [hFilterEq, Finset.card_pair he_ne]
    exact ⟨hMemIff, hConn, hDegFormula, hCardDeg1, hDeg12⟩

  
  let bdryEdgeAt : Fin K → Finset (Fin N_D) := fun k =>
    {Fin.natAdd N_sd k, Fin.natAdd N_sd ⟨(k.val + 1) % K, Nat.mod_lt _ hK_pos⟩}
  have hBdryEdgeMem : ∀ k : Fin K, bdryEdgeAt k ∈ surf2BdryEdges N_D tris_D := by
    intro k
    let b_k : Fin N_D := Fin.natAdd N_sd k
    let k1 : Fin K := ⟨(k.val + 1) % K, Nat.mod_lt _ hK_pos⟩
    let b_k1 : Fin N_D := Fin.natAdd N_sd k1
    have hbk_ne : b_k1 ≠ b_k := by
      intro hEq
      have hk_eq : k1 = k := (Fin.natAdd_inj N_sd).mp hEq
      have hv_eq : (k.val + 1) % K = k.val := congrArg Fin.val hk_eq
      rw [hModSucc K k.val k.isLt] at hv_eq
      split_ifs at hv_eq <;> omega
    obtain ⟨W, hW3, hWNodup, hW0, _, _, hWPerm⟩ := hBdryLink k
    obtain ⟨_, _, hDegF, _, _⟩ := hPathLink (lkEdgesOf b_k) W hW3 hWNodup hWPerm
    have hW0_eq : W[0]'(by omega) = b_k1 := hW0 (by omega)
    have hMult1 : (tris_D.filter (fun f => decide ({b_k, b_k1} ⊆ f))).length = 1 := by
      rw [← hMultEq b_k b_k1 hbk_ne, ← hW0_eq, hDegF 0 (by omega)]
      simp
    have hPos : 0 < (tris_D.filter (fun f => decide ({b_k, b_k1} ⊆ f))).length := by omega
    rcases List.length_pos_iff_exists_mem.mp hPos with ⟨f, hf_filt⟩
    rcases List.mem_filter.mp hf_filt with ⟨hf_mem, hsub_dec⟩
    have hsub : ({b_k, b_k1} : Finset (Fin N_D)) ⊆ f := of_decide_eq_true hsub_dec
    have hcard2 : ({b_k, b_k1} : Finset (Fin N_D)).card = 2 := Finset.card_pair hbk_ne.symm
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard2, f, hf_mem, hsub⟩, hMult1⟩

  have hEdgeMultAndBdry : ∀ e ∈ surf2Edges N_D tris_D,
      ((tris_D.filter (fun f => decide (e ⊆ f))).length = 1 ∨
       (tris_D.filter (fun f => decide (e ⊆ f))).length = 2) ∧
      ((tris_D.filter (fun f => decide (e ⊆ f))).length = 1 →
        ∃ k : Fin K, e = bdryEdgeAt k) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨_, hcard2, f₀, hf₀, he_sub⟩
    rcases Finset.card_eq_two.mp hcard2 with ⟨v, u, hvu, rfl⟩
    have hv_in : v ∈ surf2Verts N_D tris_D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, ?_⟩
      exact he_sub (Finset.mem_insert_self _ _)
    have hu_in : u ∈ surf2Verts N_D tris_D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, ?_⟩
      exact he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hu_lk : u ∈ lkVertsOf v := (hLkVertIff v u hvu.symm).mpr ⟨f₀, hf₀, he_sub⟩
    have hv_lk : v ∈ lkVertsOf u := by
      rw [Finset.pair_comm] at he_sub
      exact (hLkVertIff u v hvu).mpr ⟨f₀, hf₀, he_sub⟩
    rcases (hVertsIff v).mp hv_in with ⟨x, hxm, hxp, hxg, rfl⟩ | ⟨m₁, rfl⟩
    · obtain ⟨U, hU3, hUNodup, hUPerm⟩ := hIntLink x hxm hxp hxg
      obtain ⟨_, _, hDeg2⟩ := hCycleLink (lkEdgesOf (Fin.castAdd K x)) U hU3 hUNodup hUPerm
      have hLen2 : (tris_D.filter (fun f => decide ({Fin.castAdd K x, u} ⊆ f))).length = 2 := by
        rw [← hMultEq (Fin.castAdd K x) u hvu.symm]
        exact hDeg2 u hu_lk
      exact ⟨Or.inr hLen2, fun h1 => by rw [hLen2] at h1; cases h1⟩
    · rcases (hVertsIff u).mp hu_in with ⟨y, hym, hyp, hyg, rfl⟩ | ⟨m₂, rfl⟩
      · obtain ⟨U, hU3, hUNodup, hUPerm⟩ := hIntLink y hym hyp hyg
        obtain ⟨_, _, hDeg2⟩ := hCycleLink (lkEdgesOf (Fin.castAdd K y)) U hU3 hUNodup hUPerm
        have hLen2 :
            (tris_D.filter (fun f => decide ({Fin.natAdd N_sd m₁, Fin.castAdd K y} ⊆ f))).length = 2 := by
          have hPairEq :
              ({Fin.natAdd N_sd m₁, Fin.castAdd K y} : Finset (Fin N_D)) =
                {Fin.castAdd K y, Fin.natAdd N_sd m₁} := Finset.pair_comm _ _
          simp only [hPairEq]
          rw [← hMultEq (Fin.castAdd K y) (Fin.natAdd N_sd m₁) hvu]
          exact hDeg2 (Fin.natAdd N_sd m₁) hv_lk
        exact ⟨Or.inr hLen2, fun h1 => by rw [hLen2] at h1; cases h1⟩
      · obtain ⟨W, hW3, hWNodup, hW0, hWL, hWInt, hWPerm⟩ := hBdryLink m₁
        obtain ⟨hMemW, _, hDegF, _, _⟩ :=
          hPathLink (lkEdgesOf (Fin.natAdd N_sd m₁)) W hW3 hWNodup hWPerm
        rcases List.mem_iff_getElem.mp ((hMemW _).mp hu_lk) with ⟨r, hr, hWr⟩
        have hr_end : r = 0 ∨ r = W.length - 1 := by
          by_contra hmid
          have hr_gt0 : 0 < r := by omega
          have hr1_lt : r + 1 < W.length := by omega
          have hval_lt : (W[r]'hr).val < N_sd := hWInt r hr1_lt hr_gt0
          rw [hWr, Fin.val_natAdd] at hval_lt
          omega
        have hLen1 :
            (tris_D.filter (fun f =>
              decide ({Fin.natAdd N_sd m₁, Fin.natAdd N_sd m₂} ⊆ f))).length = 1 := by
          rw [← hMultEq (Fin.natAdd N_sd m₁) (Fin.natAdd N_sd m₂) hvu.symm, ← hWr,
            hDegF r hr]
          simp only [hr_end, ↓reduceIte]
        refine ⟨Or.inl hLen1, fun _ => ?_⟩
        rcases hr_end with rfl | rfl
        · have hu_eq : Fin.natAdd N_sd m₂ =
              Fin.natAdd N_sd ⟨(m₁.val + 1) % K, Nat.mod_lt _ hK_pos⟩ := by
            rw [← hWr, hW0 (by omega)]
          exact ⟨m₁, by simp [bdryEdgeAt, hu_eq]⟩
        · have hu_eq : Fin.natAdd N_sd m₂ =
              Fin.natAdd N_sd ⟨(m₁.val + K - 1) % K, Nat.mod_lt _ hK_pos⟩ := by
            rw [← hWr, hWL (by omega)]
          have hm₂_val : m₂.val = (m₁.val + K - 1) % K :=
            congrArg Fin.val ((Fin.natAdd_inj N_sd).mp hu_eq)
          have hm₂_succ : (m₂.val + 1) % K = m₁.val := by
            rw [hm₂_val, hModPred K m₁.val m₁.isLt, hModSucc K _ (by split_ifs <;> omega)]
            split_ifs <;> omega
          have hv_eq : Fin.natAdd N_sd ⟨(m₂.val + 1) % K, Nat.mod_lt _ hK_pos⟩ =
              Fin.natAdd N_sd m₁ := by
            congr 1; exact Fin.ext hm₂_succ
          exact ⟨m₂, by simp only [bdryEdgeAt, hv_eq, Finset.pair_comm]⟩

  have hD4 : ∀ e ∈ surf2Edges N_D tris_D,
      (tris_D.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (tris_D.filter (fun f => decide (e ⊆ f))).length = 2 :=
    fun e he => (hEdgeMultAndBdry e he).1

  have hBdryEdgesIff : ∀ e : Finset (Fin N_D),
      e ∈ surf2BdryEdges N_D tris_D ↔ ∃ k : Fin K, e = bdryEdgeAt k := by
    intro e
    constructor
    · intro he
      rcases Finset.mem_filter.mp he with ⟨he_edges, he_len1⟩
      exact (hEdgeMultAndBdry e he_edges).2 he_len1
    · rintro ⟨k, rfl⟩
      exact hBdryEdgeMem k

  have hBdryVertIff : ∀ w : Fin N_D,
      (∃ e ∈ surf2BdryEdges N_D tris_D, w ∈ e) ↔ ∃ m : Fin K, w = Fin.natAdd N_sd m := by
    intro w
    constructor
    · rintro ⟨e, he, hw⟩
      rcases (hBdryEdgesIff e).mp he with ⟨k, rfl⟩
      simp only [bdryEdgeAt, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨k, rfl⟩
      · exact ⟨⟨(k.val + 1) % K, Nat.mod_lt _ hK_pos⟩, rfl⟩
    · rintro ⟨m, rfl⟩
      exact ⟨bdryEdgeAt m, hBdryEdgeMem m, Finset.mem_insert_self _ _⟩

  
  have hD5 : ∀ v ∈ surf2Verts N_D tris_D,
      let lkEdges := (tris_D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges N_D tris_D, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges N_D tris_D, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v hv
    rcases (hVertsIff v).mp hv with ⟨u, hum, hup, hug, rfl⟩ | ⟨m, rfl⟩
    · have hNotBdry : ¬ ∃ e ∈ surf2BdryEdges N_D tris_D, Fin.castAdd K u ∈ e := by
        rw [hBdryVertIff]
        rintro ⟨m, hEq⟩
        have hval := congrArg Fin.val hEq
        rw [Fin.val_castAdd, Fin.val_natAdd] at hval
        have := u.isLt
        omega
      obtain ⟨U, hU3, hUNodup, hUPerm⟩ := hIntLink u hum hup hug
      obtain ⟨_, hConn, hDeg2⟩ := hCycleLink (lkEdgesOf (Fin.castAdd K u)) U hU3 hUNodup hUPerm
      exact ⟨hConn, fun hB => absurd hB hNotBdry, fun _ => hDeg2⟩
    · have hIsBdry : ∃ e ∈ surf2BdryEdges N_D tris_D, Fin.natAdd N_sd m ∈ e :=
        (hBdryVertIff _).mpr ⟨m, rfl⟩
      obtain ⟨W, hW3, hWNodup, _, _, _, hWPerm⟩ := hBdryLink m
      obtain ⟨_, hConn, _, hCard1, hDeg12⟩ :=
        hPathLink (lkEdgesOf (Fin.natAdd N_sd m)) W hW3 hWNodup hWPerm
      exact ⟨hConn, fun _ => ⟨hCard1, hDeg12⟩, fun hNB => absurd hIsBdry hNB⟩

  
  have hD7 : (surf2BdryEdges N_D tris_D).Nonempty :=
    ⟨bdryEdgeAt ⟨0, hK_pos⟩, hBdryEdgeMem ⟨0, hK_pos⟩⟩

  have hBdryReach0 : ∀ r : ℕ, ∀ hr : r < K,
      Relation.ReflTransGen
        (fun a b => ∃ e ∈ surf2BdryEdges N_D tris_D, a ∈ e ∧ b ∈ e)
        (Fin.natAdd N_sd ⟨0, hK_pos⟩) (Fin.natAdd N_sd ⟨r, hr⟩) := by
    intro r
    induction r with
    | zero => intro _; exact .refl
    | succ r ih =>
      intro hr1
      let k : Fin K := ⟨r, by omega⟩
      have hmod : (k.val + 1) % K = r + 1 := Nat.mod_eq_of_lt hr1
      have he_mem : bdryEdgeAt k ∈ surf2BdryEdges N_D tris_D := hBdryEdgeMem k
      have ha : Fin.natAdd N_sd k ∈ bdryEdgeAt k := Finset.mem_insert_self _ _
      have hb : Fin.natAdd N_sd ⟨r + 1, hr1⟩ ∈ bdryEdgeAt k := by
        have heq : (⟨(k.val + 1) % K, Nat.mod_lt _ hK_pos⟩ : Fin K) = ⟨r + 1, hr1⟩ :=
          Fin.ext hmod
        dsimp only [bdryEdgeAt]
        rw [heq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (ih (by omega)).tail ⟨bdryEdgeAt k, he_mem, ha, hb⟩

  have hD8 : ∀ u : Fin N_D, (∃ e ∈ surf2BdryEdges N_D tris_D, u ∈ e) →
      ∀ v : Fin N_D, (∃ e ∈ surf2BdryEdges N_D tris_D, v ∈ e) →
        Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N_D tris_D, a ∈ e ∧ b ∈ e) u v := by
    intro u hu v hv
    rcases (hBdryVertIff u).mp hu with ⟨m₁, rfl⟩
    rcases (hBdryVertIff v).mp hv with ⟨m₂, rfl⟩
    have h1 := hReflTransSymm (hBdryReach0 m₁.val m₁.isLt)
      (fun a b ⟨e, he, ha, hb⟩ => ⟨e, he, hb, ha⟩)
    exact h1.trans (hBdryReach0 m₂.val m₂.isLt)

  
  have hCycLen : cyc_D.length = K := by
    simp [cyc_D, cut2easCycD, K]
  have hWalk : IsBdryCycleWalk2 N_D tris_D cyc_D := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · dsimp [cyc_D, cut2easCycD]
      exact (List.nodup_finRange K).map (fun a b h => (Fin.natAdd_inj N_sd).mp h)
    · intro v
      rw [hBdryVertIff]
      simp only [cyc_D, cut2easCycD, List.mem_map, List.mem_finRange, true_and]
      exact ⟨fun ⟨m, hm⟩ => ⟨m, hm.symm⟩, fun ⟨m, hm⟩ => ⟨m, hm.symm⟩⟩
    · intro k
      have hkK : k.val < K := hCycLen ▸ k.isLt
      have hget0 : cyc_D[k.val]'k.isLt = Fin.natAdd N_sd ⟨k.val, hkK⟩ := by
        simp [cyc_D, cut2easCycD]
      have hget1 : cyc_D[(k.val + 1) % cyc_D.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          Fin.natAdd N_sd ⟨(k.val + 1) % K, Nat.mod_lt _ hK_pos⟩ := by
        simp [cyc_D, cut2easCycD, K]
      rw [hget0, hget1]
      exact hBdryEdgeMem ⟨k.val, hkK⟩

  have hBdryCard : (surf2BdryEdges N_D tris_D).card = K := by
    have hSetEq : surf2BdryEdges N_D tris_D = (Finset.univ : Finset (Fin K)).image bdryEdgeAt := by
      ext e
      rw [hBdryEdgesIff, Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
    have hInj : Function.Injective bdryEdgeAt := by
      intro k₁ k₂ hEq
      have hm1 : Fin.natAdd N_sd k₁ ∈ bdryEdgeAt k₂ := by
        rw [← hEq]; exact Finset.mem_insert_self _ _
      have hm2 : Fin.natAdd N_sd ⟨(k₁.val + 1) % K, Nat.mod_lt _ hK_pos⟩ ∈ bdryEdgeAt k₂ := by
        rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [bdryEdgeAt, Finset.mem_insert, Finset.mem_singleton, Fin.natAdd_inj] at hm1 hm2
      rcases hm1 with h1 | h1
      · exact h1
      · rcases hm2 with h2 | h2
        · exfalso
          have hv1 : k₁.val = (k₂.val + 1) % K := congrArg Fin.val h1
          have hv2 : (k₁.val + 1) % K = k₂.val := congrArg Fin.val h2
          rw [hModSucc K k₂.val k₂.isLt] at hv1
          rw [hModSucc K k₁.val k₁.isLt] at hv2
          split_ifs at hv1 hv2 <;> omega
        · have hv2 : (k₁.val + 1) % K = (k₂.val + 1) % K := congrArg Fin.val h2
          rw [hModSucc K k₁.val k₁.isLt, hModSucc K k₂.val k₂.isLt] at hv2
          apply Fin.ext
          have := k₁.isLt; have := k₂.isLt
          split_ifs at hv2 <;> omega
    rw [hSetEq, Finset.card_image_of_injective _ hInj, Finset.card_fin]

  
  let adj_D : Fin N_D → Fin N_D → Prop := fun a b => ∃ f ∈ tris_D, a ∈ f ∧ b ∈ f
  let b₀ : Fin N_D := Fin.natAdd N_sd ⟨0, hK_pos⟩
  have hb₀_mem : b₀ ∈ surf2Verts N_D tris_D :=
    (hVertsIff b₀).mpr (Or.inr ⟨⟨0, hK_pos⟩, rfl⟩)
  have hBdryToB0 : ∀ m : Fin K, Relation.ReflTransGen adj_D (Fin.natAdd N_sd m) b₀ := by
    have hImp : ∀ a b : Fin N_D,
        (∃ e ∈ surf2BdryEdges N_D tris_D, a ∈ e ∧ b ∈ e) → adj_D a b := by
      rintro a b ⟨e, he, ha, hb⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp he).1 with ⟨_, _, f, hf, hsub⟩
      exact ⟨f, hf, hsub ha, hsub hb⟩
    have hMono : ∀ {x y : Fin N_D},
        Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N_D tris_D, a ∈ e ∧ b ∈ e) x y →
        Relation.ReflTransGen adj_D x y := by
      intro x y h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail (hImp _ _ hstep)
    intro m
    exact hMono (hReflTransSymm (hBdryReach0 m.val m.isLt)
      (fun a b ⟨e, he, ha, hb⟩ => ⟨e, he, hb, ha⟩))

  have hOffCutLift : ∀ (x z : Fin N_sd), x ∉ cyc_m_sd → x ∉ cyc_p_sd → x ∉ γ_seam →
      cut2easLiftCorner tris_sd cyc_m_sd cyc_p_sd γ_seam x z = Fin.castAdd K x := by
    intro x z hxm hxp hxg
    have hne0 : ∀ h0 : 0 < γ_seam.length, ¬ (x = γ_seam[0]'h0) :=
      fun _ h => hxg (h ▸ List.getElem_mem _)
    have hneM : ∀ hM : γ_seam.length - 1 < γ_seam.length, ¬ (x = γ_seam[γ_seam.length - 1]'hM) :=
      fun _ h => hxg (h ▸ List.getElem_mem _)
    unfold cut2easLiftCorner
    simp only [hG5, hLm3, hLp3, and_self, ↓reduceDIte, hne0, hneM, hxg, hxp, hxm]
    rfl

  have hOffCutMemSlit : ∀ (x : Fin N_sd) (t : CombTri N_sd),
      x ∉ cyc_m_sd → x ∉ cyc_p_sd → x ∉ γ_seam → x ∈ dTriFinset t →
      Fin.castAdd K x ∈ cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam t := by
    intro x t hxm hxp hxg hxt
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hxt
    simp only [cut2easSlitTri, Finset.mem_insert, Finset.mem_singleton]
    rcases hxt with hx | hx | hx <;> subst hx
    · exact Or.inl (hOffCutLift _ t.2.1 hxm hxp hxg).symm
    · exact Or.inr (Or.inl (hOffCutLift _ t.2.2 hxm hxp hxg).symm)
    · exact Or.inr (Or.inr (hOffCutLift _ t.1 hxm hxp hxg).symm)

  have hIntToB0 : ∀ u : Fin N_sd,
      u ∈ cyc_m_sd ∨ u ∈ cyc_p_sd ∨ u ∈ γ_seam ∨
        Relation.ReflTransGen adj_D (Fin.castAdd K u) b₀ := by
    intro u
    let v_star : Fin N_sd := γ_seam[0]'(by omega)
    have hPath := hConn_sd.2 v_star (Finset.mem_univ _) u (Finset.mem_univ _)
    induction hPath with
    | refl => exact Or.inr (Or.inr (Or.inl (List.getElem_mem _)))
    | @tail y x _ hyx ih =>
      by_cases hxm : x ∈ cyc_m_sd
      · exact Or.inl hxm
      · by_cases hxp : x ∈ cyc_p_sd
        · exact Or.inr (Or.inl hxp)
        · by_cases hxg : x ∈ γ_seam
          · exact Or.inr (Or.inr (Or.inl hxg))
          · right; right; right
            rcases hyx with ⟨c, hc_mem, hyc, hxc⟩
            rcases List.mem_map.mp hc_mem with ⟨t, ht, rfl⟩
            let f : Finset (Fin N_D) := cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam t
            have hf_mem : f ∈ tris_D := List.mem_map_of_mem ht
            have hx_f : Fin.castAdd K x ∈ f := hOffCutMemSlit x t hxm hxp hxg hxc
            have hy_img : y ∈ f.image (cut2easOrig cyc_m_sd cyc_p_sd γ_seam) := by
              rw [(hSlitTriSpec t ht).2]; exact hyc
            rcases Finset.mem_image.mp hy_img with ⟨w_y, hwy_f, hwy_orig⟩
            have hadj_x_wy : adj_D (Fin.castAdd K x) w_y := ⟨f, hf_mem, hx_f, hwy_f⟩
            have hwy_vert : w_y ∈ surf2Verts N_D tris_D :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_mem, hwy_f⟩
            rcases (hVertsIff w_y).mp hwy_vert with ⟨u', hu'm, hu'p, hu'g, rfl⟩ | ⟨m_y, rfl⟩
            · have hy_eq : u' = y := by
                simpa [cut2easOrig, Fin.addCases_left] using hwy_orig
              subst hy_eq
              rcases ih with hym | hyp | hyg | hConn_y
              · exact absurd hym hu'm
              · exact absurd hyp hu'p
              · exact absurd hyg hu'g
              · exact .head hadj_x_wy hConn_y
            · exact .head hadj_x_wy (hBdryToB0 m_y)

  have hAllToB0 : ∀ w ∈ surf2Verts N_D tris_D, Relation.ReflTransGen adj_D w b₀ := by
    intro w hw
    rcases (hVertsIff w).mp hw with ⟨u, hum, hup, hug, rfl⟩ | ⟨m, rfl⟩
    · rcases hIntToB0 u with h1 | h2 | h3 | h4
      · exact absurd h1 hum
      · exact absurd h2 hup
      · exact absurd h3 hug
      · exact h4
    · exact hBdryToB0 m

  have hD6 : IsSimpleGraphConn (surf2Verts N_D tris_D) tris_D := by
    refine ⟨⟨b₀, hb₀_mem⟩, ?_⟩
    intro u hu v hv
    have h1 := hAllToB0 u hu
    have h2 := hReflTransSymm (hAllToB0 v hv) (fun a b ⟨f, hf, ha, hb⟩ => ⟨f, hf, hb, ha⟩)
    exact h1.trans h2

  
  
  let B_ann : Finset (Fin N_sd) := cyc_m_sd.toFinset ∪ cyc_p_sd.toFinset
  let G_set : Finset (Fin N_sd) := γ_seam.toFinset
  let W_set : Finset (Fin N_sd) := B_ann ∪ G_set
  let S_off : Finset (Fin N_sd) := Finset.univ \ W_set
  have hVertCard : (surf2Verts N_D tris_D).card = N_sd + M + 1 := by
    have hUnionEq : surf2Verts N_D tris_D =
        S_off.image (Fin.castAdd K) ∪ (Finset.univ : Finset (Fin K)).image (Fin.natAdd N_sd) := by
      ext w
      rw [hVertsIff, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      simp only [S_off, W_set, B_ann, G_set, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_union, List.mem_toFinset, true_and]
      constructor
      · rintro (⟨u, hum, hup, hug, rfl⟩ | ⟨m, rfl⟩)
        · exact Or.inl ⟨u, fun h => by rcases h with (hm | hp) | hg; exact hum hm; exact hup hp; exact hug hg, rfl⟩
        · exact Or.inr ⟨m, rfl⟩
      · rintro (⟨u, hnot, rfl⟩ | ⟨m, rfl⟩)
        · exact Or.inl ⟨u, fun hm => hnot (Or.inl (Or.inl hm)),
            fun hp => hnot (Or.inl (Or.inr hp)),
            fun hg => hnot (Or.inr hg), rfl⟩
        · exact Or.inr ⟨m, rfl⟩
    have hDisjVD : Disjoint (S_off.image (Fin.castAdd K))
        ((Finset.univ : Finset (Fin K)).image (Fin.natAdd N_sd)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨m, _, hEq⟩
      have hval := congrArg Fin.val hEq
      rw [Fin.val_natAdd, Fin.val_castAdd] at hval
      have := u.isLt
      omega
    have hCardVD : (surf2Verts N_D tris_D).card = S_off.card + K := by
      rw [hUnionEq, Finset.card_union_of_disjoint hDisjVD,
        Finset.card_image_of_injective _ (fun a b h => Fin.castAdd_inj.mp h),
        Finset.card_image_of_injective _ (fun a b h => (Fin.natAdd_inj N_sd).mp h),
        Finset.card_fin]
    have hCardOff : S_off.card + W_set.card = N_sd := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W_set)
      rwa [Finset.card_fin] at this
    have hDisjMP : Disjoint cyc_m_sd.toFinset cyc_p_sd.toFinset := by
      rw [Finset.disjoint_left]
      intro u hum hup
      exact hDisj_mp u (List.mem_toFinset.mp hum) (List.mem_toFinset.mp hup)
    have hCardBann : B_ann.card = L_m + L_p := by
      rw [Finset.card_union_of_disjoint hDisjMP,
        List.toFinset_card_of_nodup hNodup_m,
        List.toFinset_card_of_nodup hNodup_p]
    have hCardG : G_set.card = γ_seam.length := List.toFinset_card_of_nodup hGNodup
    let v₀ : Fin N_sd := γ_seam[0]'(by omega)
    let v_M : Fin N_sd := γ_seam[γ_seam.length - 1]'(by omega)
    have hv_ne : v₀ ≠ v_M := by
      dsimp [v₀, v_M]
      rw [hGNodup.getElem_inj_iff]
      omega
    have hInterBG : B_ann ∩ G_set = ({v₀, v_M} : Finset (Fin N_sd)) := by
      ext u
      simp only [B_ann, G_set, Finset.mem_inter, Finset.mem_union, List.mem_toFinset,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hB, hG⟩
        rcases List.mem_iff_getElem.mp hG with ⟨r, hr, rfl⟩
        by_cases hr0 : r = 0
        · subst hr0; exact Or.inl rfl
        · by_cases hrM : r = γ_seam.length - 1
          · right
            dsimp [v_M]
            congr 1
          · exfalso
            have hNotB := (hGEdges r (by omega)).1 (by omega)
            rcases hB with hm | hp
            · exact hNotB.1 hm
            · exact hNotB.2 hp
      · rintro (rfl | rfl)
        · refine ⟨Or.inl ?_, List.getElem_mem _⟩
          dsimp [v₀]
          rw [hG0 (by omega) (by omega)]
          exact List.getElem_mem _
        · refine ⟨Or.inr ?_, List.getElem_mem _⟩
          dsimp [v_M]
          rw [hGM (by omega) (by omega)]
          exact List.getElem_mem _
    have hCardW : W_set.card + 2 = (L_m + L_p) + γ_seam.length := by
      have hIE := Finset.card_union_add_card_inter B_ann G_set
      rw [hInterBG, Finset.card_pair hv_ne, hCardBann, hCardG] at hIE
      exact hIE
    dsimp [K, M, L_p, L_m] at hCardVD hCardBann hCardW ⊢
    omega

  
  have hTrisDLen : tris_D.length = tris_sd.length := by
    simp [tris_D, cut2easTrisD]
  have hIncidenceD : 3 * tris_sd.length + K = 2 * (surf2Edges N_D tris_D).card := by
    let F_set : Finset (Finset (Fin N_D)) := tris_D.toFinset
    let E_set : Finset (Finset (Fin N_D)) := surf2Edges N_D tris_D
    let B_set : Finset (Finset (Fin N_D)) := surf2BdryEdges N_D tris_D
    have hFCard : F_set.card = tris_sd.length := by
      rw [List.toFinset_card_of_nodup hTrisDNodup, hTrisDLen]
    have hMultCard : ∀ e : Finset (Fin N_D),
        (F_set.filter (fun f => e ⊆ f)).card =
          (tris_D.filter (fun f => decide (e ⊆ f))).length := by
      intro e
      have hSubNodup : (tris_D.filter (fun f => decide (e ⊆ f))).Nodup := hTrisDNodup.filter _
      rw [← List.toFinset_card_of_nodup hSubNodup]
      congr 1
      ext f
      simp [F_set]
    let I : ℕ := ∑ e ∈ E_set, ∑ f ∈ F_set, if e ⊆ f then 1 else 0
    have hI_edges : I + K = 2 * E_set.card := by
      have hI_rw : I = ∑ e ∈ E_set, (tris_D.filter (fun f => decide (e ⊆ f))).length := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.card_filter, hMultCard]
      let p : Finset (Fin N_D) → Prop :=
        fun e => (tris_D.filter (fun f => decide (e ⊆ f))).length = 1
      have hSplitSum := (Finset.sum_filter_add_sum_filter_not E_set p
        (fun e => (tris_D.filter (fun f => decide (e ⊆ f))).length)).symm
      have hSplitCard := Finset.card_filter_add_card_filter_not (s := E_set) p
      have hFiltEq : E_set.filter p = B_set := rfl
      have hSum1 : (∑ e ∈ E_set.filter p, (tris_D.filter (fun f => decide (e ⊆ f))).length) =
          B_set.card := by
        rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2), Finset.sum_const,
          smul_eq_mul, mul_one, hFiltEq]
      have hSum2 : (∑ e ∈ E_set.filter (fun e => ¬ p e),
          (tris_D.filter (fun f => decide (e ⊆ f))).length) =
          2 * (E_set.filter (fun e => ¬ p e)).card := by
        have hEach2 : ∀ e ∈ E_set.filter (fun e => ¬ p e),
            (tris_D.filter (fun f => decide (e ⊆ f))).length = 2 := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨he_E, hnp⟩
          rcases hD4 e he_E with h1 | h2
          · exact absurd h1 hnp
          · exact h2
        rw [Finset.sum_congr rfl hEach2, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hI_rw, hSplitSum, hSum1, hSum2]
      rw [hFiltEq] at hSplitCard
      have hB : B_set.card = K := hBdryCard
      omega
    have hI_faces : I = 3 * tris_sd.length := by
      dsimp [I]
      rw [Finset.sum_comm]
      have hEach3 : ∀ f ∈ F_set, (∑ e ∈ E_set, if e ⊆ f then 1 else 0) = 3 := by
        intro f hf
        have hf_mem : f ∈ tris_D := List.mem_toFinset.mp hf
        rw [← Finset.card_filter]
        have hPowEq : E_set.filter (fun e => e ⊆ f) = f.powersetCard 2 := by
          ext e
          simp only [E_set, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨hc2, _⟩, hsub⟩ => ⟨hsub, hc2⟩,
                 fun ⟨hsub, hc2⟩ => ⟨⟨hc2, f, hf_mem, hsub⟩, hsub⟩⟩
        rw [hPowEq, Finset.card_powersetCard, hD3 f hf_mem]
        decide
      rw [Finset.sum_congr rfl hEach3, Finset.sum_const, smul_eq_mul, mul_comm, hFCard]
    dsimp only [E_set] at hI_edges
    rw [← hI_edges, hI_faces]

  
  
  let F_sd : List (Finset (Fin N_sd)) := tris_sd.map dTriFinset
  let E_sd : Finset (Finset (Fin N_sd)) := surf2Edges N_sd F_sd
  let B_sd : Finset (Finset (Fin N_sd)) := surf2BdryEdges N_sd F_sd
  let bdryDir : List (Fin N_sd × Fin N_sd) :=
    cut2eCycleDirEdges cyc_p_sd ++ (cut2eCycleDirEdges cyc_m_sd).map Prod.swap
  let D_sd : Finset (Fin N_sd × Fin N_sd) := (combDirEdges tris_sd).toFinset

  have hBsdCard : B_sd.card = L_p + L_m := by
    let cycUndirEdge : (cyc : List (Fin N_sd)) → Fin cyc.length → Finset (Fin N_sd) :=
      fun cyc i =>
        {cyc[i.val]'i.isLt,
         cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}
    have hCycUndirInj : ∀ (cyc : List (Fin N_sd)), 3 ≤ cyc.length → cyc.Nodup →
        Function.Injective (cycUndirEdge cyc) := by
      intro cyc hL3 hNod i₁ i₂ hEq
      have hL_pos : 0 < cyc.length := by omega
      have hm1 : cyc[i₁.val]'i₁.isLt ∈ cycUndirEdge cyc i₂ := by
        rw [← hEq]; exact Finset.mem_insert_self _ _
      have hm2 : cyc[(i₁.val + 1) % cyc.length]'(Nat.mod_lt _ hL_pos) ∈ cycUndirEdge cyc i₂ := by
        rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [cycUndirEdge, Finset.mem_insert, Finset.mem_singleton, hNod.getElem_inj_iff] at hm1 hm2
      rcases hm1 with h1 | h1
      · exact Fin.ext h1
      · rcases hm2 with h2 | h2
        · exfalso
          rw [hModSucc cyc.length i₂.val i₂.isLt] at h1
          rw [hModSucc cyc.length i₁.val i₁.isLt] at h2
          split_ifs at h1 h2 <;> omega
        · rw [hModSucc cyc.length i₁.val i₁.isLt, hModSucc cyc.length i₂.val i₂.isLt] at h2
          apply Fin.ext
          have := i₁.isLt; have := i₂.isLt
          split_ifs at h2 <;> omega
    have hBsdEq : B_sd =
        (Finset.univ : Finset (Fin cyc_p_sd.length)).image (cycUndirEdge cyc_p_sd) ∪
        (Finset.univ : Finset (Fin cyc_m_sd.length)).image (cycUndirEdge cyc_m_sd) := by
      ext e
      rw [hBdryEdges_sd e, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      simp only [cut2eCycleDirEdges, List.mem_append, List.mem_map, List.mem_finRange,
        Finset.mem_univ, true_and, Prod.swap]
      constructor
      · rintro ⟨d, (⟨i, rfl⟩ | ⟨p, ⟨i, rfl⟩, rfl⟩), rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, Finset.pair_comm _ _⟩
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩
        · refine ⟨(_, _), Or.inr ⟨(_, _), ⟨i, rfl⟩, rfl⟩, ?_⟩
          exact Finset.pair_comm _ _
    have hDisjImg : Disjoint
        ((Finset.univ : Finset (Fin cyc_p_sd.length)).image (cycUndirEdge cyc_p_sd))
        ((Finset.univ : Finset (Fin cyc_m_sd.length)).image (cycUndirEdge cyc_m_sd)) := by
      rw [Finset.disjoint_left]
      intro e hep hem
      rcases Finset.mem_image.mp hep with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hem with ⟨j, _, hEq⟩
      have hmem : cyc_p_sd[i.val]'i.isLt ∈ cycUndirEdge cyc_m_sd j := by
        rw [hEq]; exact Finset.mem_insert_self _ _
      simp only [cycUndirEdge, Finset.mem_insert, Finset.mem_singleton] at hmem
      have hin_m : cyc_p_sd[i.val]'i.isLt ∈ cyc_m_sd := by
        rcases hmem with h | h <;> rw [h] <;> exact List.getElem_mem _
      exact hDisj_mp _ hin_m (List.getElem_mem _)
    rw [hBsdEq, Finset.card_union_of_disjoint hDisjImg,
      Finset.card_image_of_injective _ (hCycUndirInj cyc_p_sd hLp3 hNodup_p),
      Finset.card_image_of_injective _ (hCycUndirInj cyc_m_sd hLm3 hNodup_m),
      Finset.card_fin, Finset.card_fin]

  have hAnnDouble : 3 * tris_sd.length + L_p + L_m = 2 * E_sd.card := by
    have hDirLen : ∀ L : List (CombTri N_sd), (combDirEdges L).length = 3 * L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons t ts ih =>
        unfold combDirEdges at ih ⊢
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
        omega
    have hDsdCard : D_sd.card = 3 * tris_sd.length := by
      rw [List.toFinset_card_of_nodup hDirNodup, hDirLen]
    have hDirProps : ∀ d ∈ combDirEdges tris_sd,
        d.1 ≠ d.2 ∧ ∃ τ ∈ tris_sd, ({d.1, d.2} : Finset (Fin N_sd)) ⊆ dTriFinset τ := by
      rintro ⟨x, y⟩ hd
      rcases List.mem_flatMap.mp hd with ⟨τ, hτ, hmem⟩
      have hne := hTriDist τ hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne.1, τ, hτ, by simp [dTriFinset]⟩
      · exact ⟨hne.2.1, τ, hτ, by simp [dTriFinset]⟩
      · exact ⟨hne.2.2, τ, hτ, Finset.insert_subset_iff.mpr
          ⟨by simp [dTriFinset], Finset.singleton_subset_iff.mpr (by simp [dTriFinset])⟩⟩
    let undir : Fin N_sd × Fin N_sd → Finset (Fin N_sd) := fun d => {d.1, d.2}
    have hMapsTo : Set.MapsTo undir (D_sd : Set (Fin N_sd × Fin N_sd))
        (E_sd : Set (Finset (Fin N_sd))) := by
      intro d hd
      have hd_mem : d ∈ combDirEdges tris_sd := List.mem_toFinset.mp (Finset.mem_coe.mp hd)
      obtain ⟨hne, τ, hτ, hsub⟩ := hDirProps d hd_mem
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.card_pair hne, dTriFinset τ, List.mem_map_of_mem hτ, hsub⟩)
    have hSurjE : ∀ e ∈ E_sd, ∃ a b : Fin N_sd,
        a ≠ b ∧ e = {a, b} ∧ (a, b) ∈ combDirEdges tris_sd := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨_, hc2, f, hf, hsub⟩
      rcases Finset.card_eq_two.mp hc2 with ⟨u, v, huv, rfl⟩
      rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
      have hu : u ∈ dTriFinset τ := hsub (Finset.mem_insert_self _ _)
      have hv : v ∈ dTriFinset τ :=
        hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact ⟨_, _, huv, rfl, List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩⟩
      · exact ⟨_, _, huv.symm, Finset.pair_comm _ _, List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩⟩
      · exact ⟨_, _, huv.symm, Finset.pair_comm _ _, List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩⟩
      · exact absurd rfl huv
      · exact ⟨_, _, huv, rfl, List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩⟩
      · exact ⟨_, _, huv, rfl, List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩⟩
      · exact ⟨_, _, huv.symm, Finset.pair_comm _ _, List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩⟩
      · exact absurd rfl huv
    have hPairEqIff : ∀ {x y a b : Fin N_sd}, a ≠ b → x ≠ y →
        (({x, y} : Finset (Fin N_sd)) = {a, b} ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
      intro x y a b _hab hxy
      constructor
      · intro hEq
        have hx : x ∈ ({a, b} : Finset (Fin N_sd)) := hEq ▸ Finset.mem_insert_self _ _
        have hy : y ∈ ({a, b} : Finset (Fin N_sd)) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact Finset.pair_comm _ _
    have hFiber1 : ∀ e ∈ B_sd, (D_sd.filter (fun d => undir d = e)).card = 1 := by
      intro e heB
      obtain ⟨⟨a, b⟩, hd₀_bdry, rfl⟩ := (hBdryEdges_sd e).mp heB
      obtain ⟨hab_in, hba_not⟩ := hBdryDir (a, b) hd₀_bdry
      have hab_ne : a ≠ b := (hDirProps (a, b) hab_in).1
      have hFiltEq : D_sd.filter (fun d => undir d = {a, b}) = {(a, b)} := by
        ext ⟨x, y⟩
        simp only [D_sd, undir, Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨hxy_in, hEq⟩
          have hxy_ne : x ≠ y := (hDirProps (x, y) hxy_in).1
          rcases (hPairEqIff hab_ne hxy_ne).mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact absurd hxy_in hba_not
        · rintro ⟨rfl, rfl⟩
          exact ⟨hab_in, rfl⟩
      dsimp only
      rw [hFiltEq, Finset.card_singleton]
    have hFiber2 : ∀ e ∈ E_sd, e ∉ B_sd → (D_sd.filter (fun d => undir d = e)).card = 2 := by
      intro e heE heNotB
      obtain ⟨a, b, hab_ne, rfl, hab_in⟩ := hSurjE e heE
      have hab_not_bdry : (a, b) ∉ bdryDir :=
        fun hb => heNotB ((hBdryEdges_sd {a, b}).mpr ⟨(a, b), hb, rfl⟩)
      have hba_in : (b, a) ∈ combDirEdges tris_sd := (hIntDirIff (a, b) hab_in).mpr hab_not_bdry
      have hne_pair : ((a, b) : Fin N_sd × Fin N_sd) ≠ (b, a) :=
        fun h => hab_ne (Prod.mk.inj h).1
      have hFiltEq : D_sd.filter (fun d => undir d = {a, b}) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [D_sd, undir, Finset.mem_filter, List.mem_toFinset, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hxy_in, hEq⟩
          have hxy_ne : x ≠ y := (hDirProps (x, y) hxy_in).1
          exact (hPairEqIff hab_ne hxy_ne).mp hEq
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab_in, rfl⟩
          · exact ⟨hba_in, Finset.pair_comm _ _⟩
      rw [hFiltEq, Finset.card_pair hne_pair]
    have hFibSum : D_sd.card = ∑ e ∈ E_sd, (D_sd.filter (fun d => undir d = e)).card :=
      Finset.card_eq_sum_card_fiberwise (f := undir) (s := D_sd) (t := E_sd) hMapsTo
    let q : Finset (Fin N_sd) → Prop := fun e => e ∈ B_sd
    have hSplitSum := (Finset.sum_filter_add_sum_filter_not E_sd q
      (fun e => (D_sd.filter (fun d => undir d = e)).card)).symm
    have hSplitCard := Finset.card_filter_add_card_filter_not (s := E_sd) q
    have hFiltB : E_sd.filter q = B_sd := by
      ext e
      simp only [q, B_sd, surf2BdryEdges, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    have hSum1 : (∑ e ∈ E_sd.filter q, (D_sd.filter (fun d => undir d = e)).card) = B_sd.card := by
      rw [hFiltB, Finset.sum_congr rfl hFiber1, Finset.sum_const, smul_eq_mul, mul_one]
    have hSum2 : (∑ e ∈ E_sd.filter (fun e => ¬ q e),
        (D_sd.filter (fun d => undir d = e)).card) =
        2 * (E_sd.filter (fun e => ¬ q e)).card := by
      have hEach2 : ∀ e ∈ E_sd.filter (fun e => ¬ q e),
          (D_sd.filter (fun d => undir d = e)).card = 2 := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, hnq⟩
        exact hFiber2 e heE hnq
      rw [Finset.sum_congr rfl hEach2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hSplitSum, hSum1, hSum2] at hFibSum
    rw [hFiltB] at hSplitCard
    omega

  have hD9 : ((surf2Verts N_D tris_D).card : ℤ) - ((surf2Edges N_D tris_D).card : ℤ) +
      (tris_D.length : ℤ) = 1 := by
    rw [hVertCard, hTrisDLen]
    dsimp [K, M, L_p, L_m] at hIncidenceD hAnnDouble ⊢
    dsimp [E_sd, F_sd] at hAnnDouble
    omega

  exact ⟨⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8, hD9⟩, hWalk⟩


theorem cut2eas_slit_gluing_map_and_south_inj : ∀ (N₁ : ℕ) (tris_ann : List (CombTri N₁)) (cyc_m cyc_p : List (Fin N₁))
      (z_m : Fin (cyc_m.length + 1) → ℝ) (z_p : Fin (cyc_p.length + 1) → ℝ)
      (N_sd : ℕ) (tris_sd : List (CombTri N_sd))
      (cyc_m_sd cyc_p_sd : List (Fin N_sd))
      (z_m_sd : Fin (cyc_m_sd.length + 1) → ℝ)
      (z_p_sd : Fin (cyc_p_sd.length + 1) → ℝ)
      (ι_sd : (Fin N_sd → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
      (γ_seam : List (Fin N_sd)),
      let M := γ_seam.length - 1
      let L_m := cyc_m_sd.length
      let L_p := cyc_p_sd.length
      let K := 2 * M + L_p + L_m
      let N_D := N_sd + K
      let tris_D := cut2easTrisD tris_sd cyc_m_sd cyc_p_sd γ_seam
      let cyc_D := cut2easCycD N_sd M L_p L_m
      let π_gl : (Fin N_D → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ) :=
        ι_sd.comp (cut2easPushOrig cyc_m_sd cyc_p_sd γ_seam)
      IsCut2EASeamPreparedAnnulus tris_ann cyc_m cyc_p z_m z_p
        N_sd tris_sd cyc_m_sd cyc_p_sd z_m_sd z_p_sd ι_sd γ_seam →
      IsCut2EASLinkAndSlotSpec tris_sd cyc_m_sd cyc_p_sd γ_seam →
      IsCut2EASSlitLinkDecomp tris_sd cyc_m_sd cyc_p_sd γ_seam →
      π_gl '' (surf2Carrier N_D tris_D) = surf2Carrier N₁ (tris_ann.map dTriFinset) ∧
      (∀ v : Fin N₁, ∃ w : Fin N_D, w ∈ surf2Verts N_D tris_D ∧
        π_gl (Pi.single w (1 : ℝ)) = Pi.single v (1 : ℝ)) ∧
      (∀ f ∈ tris_D, Set.InjOn π_gl (simplexCarrier N_D f) ∧
        ∃ σ ∈ tris_ann, ∀ w ∈ f, π_gl (Pi.single w (1 : ℝ)) ∈ zhSimplexCarrier N₁ (dTriFinset σ)) ∧
      Set.InjOn π_gl (surf2Carrier N_D tris_D \ cut2eaSouthBdrySet N_D cyc_D M) ∧
      (∀ r : ℕ, r < M →
        ∀ (hs0 : r < cyc_D.length) (hs1 : r + 1 < cyc_D.length)
          (hn0 : 2 * M + L_p - r < cyc_D.length)
          (hn1 : 2 * M + L_p - r - 1 < cyc_D.length) (α : ℝ),
          π_gl ((1 - α) • (Pi.single (cyc_D[r]'hs0) 1 : Fin N_D → ℝ) +
                α • (Pi.single (cyc_D[r + 1]'hs1) 1 : Fin N_D → ℝ)) =
            π_gl ((1 - α) • (Pi.single (cyc_D[2 * M + L_p - r]'hn0) 1 : Fin N_D → ℝ) +
                  α • (Pi.single (cyc_D[2 * M + L_p - r - 1]'hn1) 1 : Fin N_D → ℝ))) ∧
      (∀ j : Fin L_p,
        ∀ (hj0 : M + j.val < cyc_D.length) (hj1 : M + j.val + 1 < cyc_D.length),
        ∃ (i : Fin cyc_p.length) (α₀ α₁ : ℝ),
          0 ≤ α₀ ∧ α₀ < α₁ ∧ α₁ ≤ 1 ∧
          ∀ β ∈ Set.Icc (0 : ℝ) 1,
            let α := (1 - β) * α₀ + β * α₁
            π_gl ((1 - β) • (Pi.single (cyc_D[M + j.val]'hj0) 1 : Fin N_D → ℝ) +
                  β • (Pi.single (cyc_D[M + j.val + 1]'hj1) 1 : Fin N_D → ℝ)) =
              (1 - α) • (Pi.single (cyc_p[i.val]'i.isLt) 1 : Fin N₁ → ℝ) +
              α • (Pi.single (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) 1 : Fin N₁ → ℝ) ∧
            (QuotientAddGroup.mk ((1 - β) * z_p_sd j.castSucc + β * z_p_sd j.succ) : AddCircle (1 : ℝ)) =
              QuotientAddGroup.mk ((1 - α) * z_p i.castSucc + α * z_p i.succ)) ∧
      (∀ s : Fin L_m,
        let m_top := 2 * M + L_p + (L_m - 1 - s.val)
        let m_bot := (2 * M + L_p + (L_m - s.val)) % cyc_D.length
        ∀ (ht : m_top < cyc_D.length) (hb : m_bot < cyc_D.length),
        ∃ (i : Fin cyc_m.length) (α₀ α₁ : ℝ),
          0 ≤ α₀ ∧ α₀ < α₁ ∧ α₁ ≤ 1 ∧
          ∀ β ∈ Set.Icc (0 : ℝ) 1,
            let α := (1 - β) * α₀ + β * α₁
            π_gl ((1 - β) • (Pi.single (cyc_D[m_bot]'hb) 1 : Fin N_D → ℝ) +
                  β • (Pi.single (cyc_D[m_top]'ht) 1 : Fin N_D → ℝ)) =
              (1 - α) • (Pi.single (cyc_m[i.val]'i.isLt) 1 : Fin N₁ → ℝ) +
              α • (Pi.single (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) 1 : Fin N₁ → ℝ) ∧
            (QuotientAddGroup.mk ((1 - β) * z_m_sd s.castSucc + β * z_m_sd s.succ) : AddCircle (1 : ℝ)) =
              QuotientAddGroup.mk ((1 - α) * z_m i.castSucc + α * z_m i.succ)) :=
by
  classical
  intro N₁ tris_ann cyc_m cyc_p z_m z_p
    N_sd tris_sd cyc_m_sd cyc_p_sd z_m_sd z_p_sd ι_sd γ_seam
    M L_m L_p K N_D tris_D cyc_D π_gl
    hPrep hSlot hLink
  have hM_def : M = γ_seam.length - 1 := rfl
  have hLm_def : L_m = cyc_m_sd.length := rfl
  have hLp_def : L_p = cyc_p_sd.length := rfl
  have hK_def : K = 2 * M + L_p + L_m := rfl
  have hND_def : N_D = N_sd + K := rfl
  rcases hPrep with ⟨hAnn, hInj_ι, hImg_ι, hPre_ι, hSimp_ι,
    _hzm_per, _hzp_per, _hzm_mono, _hzp_mono, hzm_edge, hzp_edge,
    hG5, hGNodup, hG0, hGM, hGEdges, hOffCut, _hChordless⟩
  rcases hAnn with ⟨_hNsd_pos, _hTrisNe, hFsd_nodup, hTriDist, hVertsUniv,
    _hConn, hLm3, hLp3, hCmNodup, hCpNodup, hCmCpDisj, _⟩
  rcases hSlot with ⟨hOrigLift, _hTrisDNodup, hSlitCardImg, hOffCutConst, _⟩
  rcases hLink with ⟨hSurfVertsD, _hIntLk, hBdryLk⟩

  let orig : Fin N_D → Fin N_sd := cut2easOrig cyc_m_sd cyc_p_sd γ_seam
  let bdryOrig : Fin K → Fin N_sd := cut2easBdryOrig cyc_m_sd cyc_p_sd γ_seam
  let P : (Fin N_D → ℝ) →ₗ[ℝ] (Fin N_sd → ℝ) := cut2easPushOrig cyc_m_sd cyc_p_sd γ_seam
  let lift : Fin N_sd → Fin N_sd → Fin N_D :=
    cut2easLiftCorner tris_sd cyc_m_sd cyc_p_sd γ_seam
  let slitTri : CombTri N_sd → Finset (Fin N_D) :=
    cut2easSlitTri tris_sd cyc_m_sd cyc_p_sd γ_seam

  have hG_pos : 0 < γ_seam.length := by omega
  have hM4 : 4 ≤ M := by omega
  have hK_pos : 0 < K := by omega
  have hCycLen : cyc_D.length = K := by
    dsimp only [cyc_D, K]
    simp [cut2easCycD]

  have hCycGet : ∀ (m : ℕ) (hm : m < cyc_D.length) (hmK : m < K),
      cyc_D[m]'hm = Fin.natAdd N_sd ⟨m, hmK⟩ := by
    intro m hm hmK
    dsimp only [cyc_D, K]
    simp [cut2easCycD]

  have hOrigCast : ∀ u : Fin N_sd, orig (Fin.castAdd K u) = u := by
    intro u
    exact Fin.addCases_left u

  have hOrigNat : ∀ m : Fin K, orig (Fin.natAdd N_sd m) = bdryOrig m := by
    intro m
    exact Fin.addCases_right m

  
  have hBO_0 : ∀ (q : ℕ) (hq : q < K) (hq0 : q ≤ M),
      bdryOrig ⟨q, hq⟩ = γ_seam[q]'(by omega) := by
    intro q hq hq0
    have hq0' : q ≤ γ_seam.length - 1 := by omega
    dsimp only [bdryOrig]
    unfold cut2easBdryOrig
    dsimp only
    simp only [hG_pos, hq0', ↓reduceDIte]

  have hBO_1 : ∀ (q : ℕ) (hq : q < K) (_hq_gt : M < q) (hq1 : q < M + L_p),
      bdryOrig ⟨q, hq⟩ = cyc_p_sd[q - M]'(by omega) := by
    intro q hq hq_gt hq1
    have hnot0 : ¬ q ≤ γ_seam.length - 1 := by omega
    have hq1' : q < γ_seam.length - 1 + cyc_p_sd.length := by omega
    dsimp only [bdryOrig]
    unfold cut2easBdryOrig
    dsimp only
    simp only [hG_pos, hnot0, hq1', ↓reduceDIte]
    rfl

  have hBO_2 : ∀ (q : ℕ) (hq : q < K) (hq_ge : M + L_p ≤ q) (hq2 : q ≤ 2 * M + L_p),
      bdryOrig ⟨q, hq⟩ = γ_seam[2 * M + L_p - q]'(by omega) := by
    intro q hq hq_ge hq2
    have hnot0 : ¬ q ≤ γ_seam.length - 1 := by omega
    have hnot1 : ¬ q < γ_seam.length - 1 + cyc_p_sd.length := by omega
    have hq2' : q ≤ 2 * (γ_seam.length - 1) + cyc_p_sd.length := by omega
    dsimp only [bdryOrig]
    unfold cut2easBdryOrig
    dsimp only
    simp only [hG_pos, hnot0, hnot1, hq2', ↓reduceDIte]
    rfl

  have hBO_3 : ∀ (q : ℕ) (hq : q < K) (hq_gt : 2 * M + L_p < q),
      bdryOrig ⟨q, hq⟩ = cyc_m_sd[K - q]'(by omega) := by
    intro q hq hq_gt
    have hnot0 : ¬ q ≤ γ_seam.length - 1 := by omega
    have hnot1 : ¬ q < γ_seam.length - 1 + cyc_p_sd.length := by omega
    have hnot2 : ¬ q ≤ 2 * (γ_seam.length - 1) + cyc_p_sd.length := by omega
    dsimp only [bdryOrig]
    unfold cut2easBdryOrig
    dsimp only
    simp only [hG_pos, hnot0, hnot1, hnot2, ↓reduceDIte]
    rfl

  
  have hP_single : ∀ w : Fin N_D,
      P (Pi.single w (1 : ℝ)) = Pi.single (orig w) (1 : ℝ) := by
    intro w
    change ∑ w' : Fin N_D,
        ((Pi.single w (1 : ℝ) : Fin N_D → ℝ) w') •
          (Pi.single (orig w') (1 : ℝ) : Fin N_sd → ℝ) =
      (Pi.single (orig w) (1 : ℝ) : Fin N_sd → ℝ)
    rw [Finset.sum_eq_single w]
    · simp [Pi.single_eq_same]
    · intro w' _ hw'
      simp [Pi.single_eq_of_ne hw']
    · intro hw
      exact absurd (Finset.mem_univ w) hw

  have hPi_single : ∀ w : Fin N_D,
      π_gl (Pi.single w (1 : ℝ)) = ι_sd (Pi.single (orig w) (1 : ℝ)) := by
    intro w
    change ι_sd (P (Pi.single w (1 : ℝ))) = ι_sd (Pi.single (orig w) (1 : ℝ))
    rw [hP_single]

  have hP_apply : ∀ (z : Fin N_D → ℝ) (u : Fin N_sd),
      P z u = ∑ w : Fin N_D, (if u = orig w then z w else 0) := by
    intro z u
    change (∑ w : Fin N_D, z w • (Pi.single (orig w) (1 : ℝ) : Fin N_sd → ℝ)) u = _
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases h : u = orig w
    · subst h
      simp [Pi.single_eq_same]
    · simp [h]

  have hP_coord_of_inj : ∀ (s : Finset (Fin N_D)),
      Set.InjOn orig (s : Set (Fin N_D)) →
      ∀ z ∈ simplexCarrier N_D s, ∀ w ∈ s, P z (orig w) = z w := by
    intro s hInj z hz w hw
    rcases hz with ⟨_hz_nn, _hz_sum, hz_out⟩
    rw [hP_apply, Finset.sum_eq_single w]
    · simp
    · intro w' _ hw'ne
      by_cases hw' : w' ∈ s
      · have horig_ne : orig w ≠ orig w' := fun heq => hw'ne (hInj hw hw' heq).symm
        simp [horig_ne]
      · simp [hz_out w' hw']
    · intro hw_u
      exact absurd (Finset.mem_univ w) hw_u

  have hP_out_of_inj : ∀ (s : Finset (Fin N_D)) (z : Fin N_D → ℝ),
      z ∈ simplexCarrier N_D s →
      ∀ u : Fin N_sd, u ∉ s.image orig → P z u = 0 := by
    intro s z hz u hu
    rcases hz with ⟨_hz_nn, _hz_sum, hz_out⟩
    rw [hP_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases h : u = orig w
    · have hw_not : w ∉ s := fun hw => hu (h ▸ Finset.mem_image_of_mem orig hw)
      simp [h, hz_out w hw_not]
    · simp [h]

  have hP_maps_of_inj : ∀ (s : Finset (Fin N_D)),
      Set.InjOn orig (s : Set (Fin N_D)) →
      ∀ z ∈ simplexCarrier N_D s, P z ∈ simplexCarrier N_sd (s.image orig) := by
    intro s _hInj z hz
    have ⟨hz_nn, hz_sum, _hz_out⟩ := hz
    refine ⟨?_, ?_, fun u hu => hP_out_of_inj s z hz u hu⟩
    · intro u
      rw [hP_apply]
      refine Finset.sum_nonneg fun w _ => ?_
      split_ifs
      · exact hz_nn w
      · exact le_rfl
    · simp_rw [hP_apply]
      rw [Finset.sum_comm]
      have hInner : ∀ w : Fin N_D,
          (∑ u : Fin N_sd, if u = orig w then z w else 0) = z w := by
        intro w
        rw [Finset.sum_eq_single (orig w)]
        · simp
        · intro u _ hu; simp [hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hInner]
      exact hz_sum

  have hP_injOn_of_inj : ∀ (s : Finset (Fin N_D)),
      Set.InjOn orig (s : Set (Fin N_D)) →
      Set.InjOn P (simplexCarrier N_D s) := by
    intro s hInj z₁ hz₁ z₂ hz₂ hEq
    funext w
    by_cases hw : w ∈ s
    · calc z₁ w = P z₁ (orig w) := (hP_coord_of_inj s hInj z₁ hz₁ w hw).symm
        _ = P z₂ (orig w) := by rw [hEq]
        _ = z₂ w := hP_coord_of_inj s hInj z₂ hz₂ w hw
    · rw [hz₁.2.2 w hw, hz₂.2.2 w hw]

  have hP_surj_of_inj : ∀ (s : Finset (Fin N_D)),
      Set.InjOn orig (s : Set (Fin N_D)) →
      ∀ y ∈ simplexCarrier N_sd (s.image orig),
        ∃ z ∈ simplexCarrier N_D s, P z = y := by
    intro s hInj y hy
    rcases hy with ⟨hy_nn, hy_sum, hy_out⟩
    let z : Fin N_D → ℝ := fun w => if w ∈ s then y (orig w) else 0
    have hz_mem : z ∈ simplexCarrier N_D s := by
      refine ⟨?_, ?_, ?_⟩
      · intro w
        dsimp only [z]
        split_ifs
        · exact hy_nn (orig w)
        · exact le_rfl
      · have h1 : (∑ w : Fin N_D, z w) = ∑ w ∈ s, z w :=
          (Finset.sum_subset (Finset.subset_univ s) (fun w _ hw => by simp [z, hw])).symm
        have h2 : (∑ w ∈ s, z w) = ∑ w ∈ s, y (orig w) :=
          Finset.sum_congr rfl fun w hw => by simp [z, hw]
        have h3 : (∑ w ∈ s, y (orig w)) = ∑ u ∈ s.image orig, y u :=
          (Finset.sum_image hInj).symm
        have h4 : (∑ u ∈ s.image orig, y u) = ∑ u : Fin N_sd, y u :=
          Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hy_out u hu)
        rw [h1, h2, h3, h4, hy_sum]
      · intro w hw
        simp [z, hw]
    refine ⟨z, hz_mem, ?_⟩
    funext u
    by_cases hu : u ∈ s.image orig
    · rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      rw [hP_coord_of_inj s hInj z hz_mem w hw]
      simp [z, hw]
    · rw [hP_out_of_inj s z hz_mem u hu, hy_out u hu]

  have hdTriCard3 : ∀ t ∈ tris_sd, (dTriFinset t).card = 3 := by
    intro t ht
    rcases hTriDist t ht with ⟨h12, h23, h31⟩
    have h1_not : t.1 ∉ ({t.2.1, t.2.2} : Finset (Fin N_sd)) := by
      simp [h12, h31.symm]
    rw [dTriFinset, Finset.card_insert_of_notMem h1_not, Finset.card_pair h23]

  have hOrigInjSlit : ∀ t ∈ tris_sd,
      Set.InjOn orig (slitTri t : Set (Fin N_D)) := by
    intro t ht
    rcases hSlitCardImg t ht with ⟨hCard, hImg⟩
    refine Finset.injOn_of_card_image_eq ?_
    rw [hImg, hdTriCard3 t ht, hCard]

  have hPushImg : P '' (surf2Carrier N_D tris_D) =
      surf2Carrier N_sd (tris_sd.map dTriFinset) := by
    ext y
    constructor
    · rintro ⟨z, ⟨f, hf, hz⟩, rfl⟩
      rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
      have hInj := hOrigInjSlit t ht
      have hMem := hP_maps_of_inj (slitTri t) hInj z hz
      rw [(hSlitCardImg t ht).2] at hMem
      exact ⟨dTriFinset t, List.mem_map_of_mem ht, hMem⟩
    · rintro ⟨g, hg, hy⟩
      rcases List.mem_map.mp hg with ⟨t, ht, rfl⟩
      have hInj := hOrigInjSlit t ht
      rw [← (hSlitCardImg t ht).2] at hy
      obtain ⟨z, hz, hPz⟩ := hP_surj_of_inj (slitTri t) hInj y hy
      exact ⟨z, ⟨slitTri t, List.mem_map_of_mem ht, hz⟩, hPz⟩

  
  have hConj1 : π_gl '' (surf2Carrier N_D tris_D) =
      surf2Carrier N₁ (tris_ann.map dTriFinset) := by
    change (⇑ι_sd ∘ ⇑P) '' (surf2Carrier N_D tris_D) = _
    rw [Set.image_comp, hPushImg, hImg_ι]

  
  have hConj2 : ∀ v : Fin N₁, ∃ w : Fin N_D,
      w ∈ surf2Verts N_D tris_D ∧ π_gl (Pi.single w (1 : ℝ)) = Pi.single v (1 : ℝ) := by
    intro v
    obtain ⟨u, hu_eq⟩ := hPre_ι v
    have hu_mem : u ∈ surf2Verts N_sd (tris_sd.map dTriFinset) := by
      rw [hVertsUniv]
      exact Finset.mem_univ u
    rcases (Finset.mem_filter.mp hu_mem).2 with ⟨g, hg, hu_g⟩
    rcases List.mem_map.mp hg with ⟨t, ht, rfl⟩
    rw [← (hSlitCardImg t ht).2] at hu_g
    rcases Finset.mem_image.mp hu_g with ⟨w, hw_f, horig_w⟩
    change orig w = u at horig_w
    refine ⟨w, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, slitTri t, List.mem_map_of_mem ht, hw_f⟩
    · rw [hPi_single, horig_w, hu_eq]

  
  have hConj3 : ∀ f ∈ tris_D, Set.InjOn π_gl (simplexCarrier N_D f) ∧
      ∃ σ ∈ tris_ann, ∀ w ∈ f,
        π_gl (Pi.single w (1 : ℝ)) ∈ zhSimplexCarrier N₁ (dTriFinset σ) := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨t, ht, rfl⟩
    have hInj := hOrigInjSlit t ht
    have hInjP_f : Set.InjOn P (simplexCarrier N_D (slitTri t)) :=
      hP_injOn_of_inj (slitTri t) hInj
    have hMaps_f : Set.MapsTo P (simplexCarrier N_D (slitTri t))
        (surf2Carrier N_sd (tris_sd.map dTriFinset)) := by
      intro z hz
      have hMem := hP_maps_of_inj (slitTri t) hInj z hz
      rw [(hSlitCardImg t ht).2] at hMem
      exact ⟨dTriFinset t, List.mem_map_of_mem ht, hMem⟩
    have hInjPi_f : Set.InjOn π_gl (simplexCarrier N_D (slitTri t)) :=
      hInj_ι.comp hInjP_f hMaps_f
    obtain ⟨σ, hσ_mem, hσ_sub, _⟩ := hSimp_ι t ht
    refine ⟨hInjPi_f, σ, hσ_mem, fun w hw => ?_⟩
    rw [hPi_single]
    apply hσ_sub (orig w)
    rw [← (hSlitCardImg t ht).2]
    exact Finset.mem_image_of_mem orig hw

  
  let suppD : (Fin N_D → ℝ) → Finset (Fin N_D) :=
    fun z => Finset.univ.filter (fun w => 0 < z w)
  let suppSd : (Fin N_sd → ℝ) → Finset (Fin N_sd) :=
    fun y => Finset.univ.filter (fun u => 0 < y u)

  have hSuppD_sub : ∀ {s : Finset (Fin N_D)} {z : Fin N_D → ℝ},
      z ∈ simplexCarrier N_D s → suppD z ⊆ s := by
    intro s z hz w hw
    have hpos : 0 < z w := (Finset.mem_filter.mp hw).2
    by_contra hnot
    linarith [hz.2.2 w hnot]

  have hZero_of_notMem_suppD : ∀ {s : Finset (Fin N_D)} {z : Fin N_D → ℝ},
      z ∈ simplexCarrier N_D s → ∀ w : Fin N_D, w ∉ suppD z → z w = 0 := by
    intro s z hz w hw
    have hle : z w ≤ 0 :=
      le_of_not_gt fun hgt => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hgt⟩)
    linarith [hz.1 w]

  have hSuppD_nonempty : ∀ {s : Finset (Fin N_D)} {z : Fin N_D → ℝ},
      z ∈ simplexCarrier N_D s → (suppD z).Nonempty := by
    intro s z hz
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : ∀ w : Fin N_D, z w = 0 := by
      intro w
      apply hZero_of_notMem_suppD hz w
      rw [hempty]
      exact Finset.notMem_empty w
    have hsum0 : (∑ w : Fin N_D, z w) = 0 :=
      Finset.sum_eq_zero fun w _ => hzero w
    linarith [hz.2.1]

  have hSuppSd_eq_img : ∀ t ∈ tris_sd, ∀ z ∈ simplexCarrier N_D (slitTri t),
      suppSd (P z) = (suppD z).image orig := by
    intro t ht z hz
    have hInj := hOrigInjSlit t ht
    ext u
    simp only [suppSd, suppD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hpos
      have hu_in : u ∈ (slitTri t).image orig := by
        by_contra hnot
        linarith [hP_out_of_inj (slitTri t) z hz u hnot]
      rcases Finset.mem_image.mp hu_in with ⟨w, hw_f, rfl⟩
      rw [hP_coord_of_inj (slitTri t) hInj z hz w hw_f] at hpos
      exact ⟨w, hpos, rfl⟩
    · rintro ⟨w, hw_pos, rfl⟩
      have hw_f : w ∈ slitTri t := hSuppD_sub hz (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_pos⟩)
      rw [hP_coord_of_inj (slitTri t) hInj z hz w hw_f]
      exact hw_pos

  have hSuppSd_card : ∀ t ∈ tris_sd, ∀ z ∈ simplexCarrier N_D (slitTri t),
      (suppSd (P z)).card = (suppD z).card := by
    intro t ht z hz
    rw [hSuppSd_eq_img t ht z hz]
    exact Finset.card_image_of_injOn
      ((hOrigInjSlit t ht).mono (Finset.coe_subset.mpr (hSuppD_sub hz)))

  have hSuppD_card_bounds : ∀ t ∈ tris_sd, ∀ z ∈ simplexCarrier N_D (slitTri t),
      1 ≤ (suppD z).card ∧ (suppD z).card ≤ 3 := by
    intro t ht z hz
    refine ⟨Finset.card_pos.mpr (hSuppD_nonempty hz), ?_⟩
    calc (suppD z).card ≤ (slitTri t).card := Finset.card_le_card (hSuppD_sub hz)
      _ = 3 := (hSlitCardImg t ht).1

  have hEq_of_suppD_eq : ∀ {t₁ t₂ : CombTri N_sd} (_ht₁ : t₁ ∈ tris_sd) (_ht₂ : t₂ ∈ tris_sd)
      {z₁ z₂ : Fin N_D → ℝ},
      z₁ ∈ simplexCarrier N_D (slitTri t₁) →
      z₂ ∈ simplexCarrier N_D (slitTri t₂) →
      P z₁ = P z₂ →
      suppD z₁ = suppD z₂ →
      z₁ = z₂ := by
    intro t₁ t₂ ht₁ ht₂ z₁ z₂ hz₁ hz₂ hPz hSuppEq
    funext w
    by_cases hw : w ∈ suppD z₁
    · have hw₁ : w ∈ slitTri t₁ := hSuppD_sub hz₁ hw
      have hw₂ : w ∈ slitTri t₂ := hSuppD_sub hz₂ (hSuppEq ▸ hw)
      calc z₁ w = P z₁ (orig w) := (hP_coord_of_inj (slitTri t₁) (hOrigInjSlit t₁ ht₁) z₁ hz₁ w hw₁).symm
        _ = P z₂ (orig w) := by rw [hPz]
        _ = z₂ w := hP_coord_of_inj (slitTri t₂) (hOrigInjSlit t₂ ht₂) z₂ hz₂ w hw₂
    · have hw₂ : w ∉ suppD z₂ := hSuppEq ▸ hw
      rw [hZero_of_notMem_suppD hz₁ w hw, hZero_of_notMem_suppD hz₂ w hw₂]

  
  have hLiftOffCut : ∀ (u q : Fin N_sd),
      u ∉ cyc_m_sd → u ∉ cyc_p_sd → u ∉ γ_seam →
      lift u q = Fin.castAdd K u := by
    intro u q hum hup hug
    dsimp only [lift]
    unfold cut2easLiftCorner
    dsimp only
    by_cases hLen : 5 ≤ γ_seam.length ∧ 3 ≤ cyc_m_sd.length ∧ 3 ≤ cyc_p_sd.length
    · have hnot0 : u ≠ γ_seam[0]'(by omega) := fun h => hug (h ▸ List.getElem_mem _)
      have hnotM : u ≠ γ_seam[γ_seam.length - 1]'(by omega) := fun h => hug (h ▸ List.getElem_mem _)
      simp only [hLen, and_self, hnot0, hnotM, hug, hup, hum, ↓reduceDIte]
      rfl
    · simp only [hLen, ↓reduceDIte]
      rfl

  have hSlitOffCutSelf : ∀ {t : CombTri N_sd} {u : Fin N_sd} {w : Fin N_D},
      w ∈ slitTri t → orig w = u →
      u ∉ cyc_m_sd → u ∉ cyc_p_sd → u ∉ γ_seam →
      w = Fin.castAdd K u := by
    intro t u w hw horig hum hup hug
    dsimp only [slitTri, cut2easSlitTri] at hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have hv : t.1 = u := by rw [← hOrigLift t.1 t.2.1]; exact horig
      subst hv
      exact hLiftOffCut t.1 t.2.1 hum hup hug
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · have hv : t.2.1 = u := by rw [← hOrigLift t.2.1 t.2.2]; exact horig
        subst hv
        exact hLiftOffCut t.2.1 t.2.2 hum hup hug
      · have hw_eq := Finset.mem_singleton.mp hw
        subst hw_eq
        have hv : t.2.2 = u := by rw [← hOrigLift t.2.2 t.1]; exact horig
        subst hv
        exact hLiftOffCut t.2.2 t.1 hum hup hug

  have hSlitOffCutPartner : ∀ {t : CombTri N_sd} (ht : t ∈ tris_sd)
      {u x : Fin N_sd} {w : Fin N_D},
      u ∈ dTriFinset t → x ≠ u →
      u ∉ cyc_m_sd → u ∉ cyc_p_sd → u ∉ γ_seam →
      w ∈ slitTri t → orig w = x →
      w = lift x u := by
    intro t ht u x w hu_in hxu hum hup hug hw horig
    rcases hTriDist t ht with ⟨h12, h23, h31⟩
    dsimp only [dTriFinset] at hu_in
    dsimp only [slitTri, cut2easSlitTri] at hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have hx : t.1 = x := by rw [← hOrigLift t.1 t.2.1]; exact horig
      subst hx
      rcases Finset.mem_insert.mp hu_in with rfl | hu_in
      · exact absurd rfl hxu
      · rcases Finset.mem_insert.mp hu_in with rfl | hu_in
        · rfl
        · have hu_eq := Finset.mem_singleton.mp hu_in
          subst hu_eq
          have hArr : (t.2.1, t.2.2) ∈ combLinkArrows tris_sd t.1 :=
            List.mem_filterMap.mpr ⟨t, ht, by simp⟩
          exact hOffCutConst t.1 t.2.1 t.2.2 hArr hum hup hug
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · have hx : t.2.1 = x := by rw [← hOrigLift t.2.1 t.2.2]; exact horig
        subst hx
        rcases Finset.mem_insert.mp hu_in with rfl | hu_in
        · have hArr : (t.2.2, t.1) ∈ combLinkArrows tris_sd t.2.1 :=
            List.mem_filterMap.mpr ⟨t, ht, by simp [h12.symm]⟩
          exact hOffCutConst t.2.1 t.2.2 t.1 hArr hum hup hug
        · rcases Finset.mem_insert.mp hu_in with rfl | hu_in
          · exact absurd rfl hxu
          · have hu_eq := Finset.mem_singleton.mp hu_in
            subst hu_eq
            rfl
      · have hw_eq := Finset.mem_singleton.mp hw
        subst hw_eq
        have hx : t.2.2 = x := by rw [← hOrigLift t.2.2 t.1]; exact horig
        subst hx
        rcases Finset.mem_insert.mp hu_in with rfl | hu_in
        · rfl
        · rcases Finset.mem_insert.mp hu_in with rfl | hu_in
          · have hArr : (t.1, t.2.1) ∈ combLinkArrows tris_sd t.2.2 :=
              List.mem_filterMap.mpr ⟨t, ht, by simp [h31, h23.symm]⟩
            exact hOffCutConst t.2.2 t.1 t.2.1 hArr hum hup hug
          · have hu_eq := Finset.mem_singleton.mp hu_in
            subst hu_eq
            exact absurd rfl hxu

  have hOffCutInj : ∀ {z₁ z₂ : Fin N_D → ℝ},
      z₁ ∈ surf2Carrier N_D tris_D →
      z₂ ∈ surf2Carrier N_D tris_D →
      (∃ u : Fin N_sd, u ∉ cyc_m_sd ∧ u ∉ cyc_p_sd ∧ u ∉ γ_seam ∧ 0 < P z₁ u) →
      P z₁ = P z₂ →
      z₁ = z₂ := by
    intro z₁ z₂ hz₁_c hz₂_c ⟨u, hum, hup, hug, hu_pos⟩ hPz
    rcases hz₁_c with ⟨f₁, hf₁, hz₁⟩
    rcases hz₂_c with ⟨f₂, hf₂, hz₂⟩
    rcases List.mem_map.mp hf₁ with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp hf₂ with ⟨t₂, ht₂, rfl⟩
    let S := suppSd (P z₁)
    have hS_eq2 : suppSd (P z₂) = S := by dsimp only [S]; rw [hPz]
    have hu_S : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_pos⟩
    have hS_sub1 : S ⊆ dTriFinset t₁ := by
      dsimp only [S]
      rw [hSuppSd_eq_img t₁ ht₁ z₁ hz₁, ← (hSlitCardImg t₁ ht₁).2]
      exact Finset.image_subset_image (hSuppD_sub hz₁)
    have hS_sub2 : S ⊆ dTriFinset t₂ := by
      rw [← hS_eq2, hSuppSd_eq_img t₂ ht₂ z₂ hz₂, ← (hSlitCardImg t₂ ht₂).2]
      exact Finset.image_subset_image (hSuppD_sub hz₂)
    have hCard1 : S.card = (suppD z₁).card := hSuppSd_card t₁ ht₁ z₁ hz₁
    have hCard2 : S.card = (suppD z₂).card := by
      rw [← hS_eq2]
      exact hSuppSd_card t₂ ht₂ z₂ hz₂
    have ⟨hc_lo, hc_hi⟩ := hSuppD_card_bounds t₁ ht₁ z₁ hz₁
    have hCases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    refine hEq_of_suppD_eq ht₁ ht₂ hz₁ hz₂ hPz ?_
    rcases hCases with hc1 | hc2 | hc3
    · have hS_u : S = {u} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu_S)
          (by simp [hc1])).symm
      have hSub : ∀ {t : CombTri N_sd} (ht : t ∈ tris_sd) {z : Fin N_D → ℝ}
          (hz : z ∈ simplexCarrier N_D (slitTri t)),
          suppSd (P z) = S → (suppD z).card = 1 → suppD z = {Fin.castAdd K u} := by
        intro t ht z hz hSz hcz
        refine Finset.eq_of_subset_of_card_le ?_ (by simp [hcz])
        intro w hw
        have horig_mem : orig w ∈ S := by
          rw [← hSz, hSuppSd_eq_img t ht z hz]
          exact Finset.mem_image_of_mem orig hw
        have horig_eq : orig w = u := Finset.mem_singleton.mp (hS_u ▸ horig_mem)
        rw [Finset.mem_singleton]
        exact hSlitOffCutSelf (hSuppD_sub hz hw) horig_eq hum hup hug
      rw [hSub ht₁ hz₁ rfl (hCard1.symm.trans hc1),
          hSub ht₂ hz₂ hS_eq2 (hCard2.symm.trans hc1)]
    · have hErase1 : (S.erase u).card = 1 := by
        rw [Finset.card_erase_of_mem hu_S, hc2]
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hErase1
      have hx_mem_er : x ∈ S.erase u := by rw [hx_eq]; exact Finset.mem_singleton_self x
      have hxu : x ≠ u := (Finset.mem_erase.mp hx_mem_er).1
      have hS_ux : S = {u, x} := by
        calc S = insert u (S.erase u) := (Finset.insert_erase hu_S).symm
          _ = {u, x} := by rw [hx_eq]
      have hSub : ∀ {t : CombTri N_sd} (ht : t ∈ tris_sd) {z : Fin N_D → ℝ}
          (hz : z ∈ simplexCarrier N_D (slitTri t)),
          S ⊆ dTriFinset t → suppSd (P z) = S → (suppD z).card = 2 →
          suppD z = {Fin.castAdd K u, lift x u} := by
        intro t ht z hz hSt hSz hcz
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro w hw
          have horig_mem : orig w ∈ S := by
            rw [← hSz, hSuppSd_eq_img t ht z hz]
            exact Finset.mem_image_of_mem orig hw
          rw [hS_ux] at horig_mem
          rcases Finset.mem_insert.mp horig_mem with horig_u | horig_x
          · rw [hSlitOffCutSelf (hSuppD_sub hz hw) horig_u hum hup hug]
            exact Finset.mem_insert_self _ _
          · have horig_x' := Finset.mem_singleton.mp horig_x
            rw [hSlitOffCutPartner ht (hSt hu_S) hxu hum hup hug (hSuppD_sub hz hw) horig_x']
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [hcz]
          calc ({Fin.castAdd K u, lift x u} : Finset (Fin N_D)).card
              ≤ ({lift x u} : Finset (Fin N_D)).card + 1 := Finset.card_insert_le _ _
            _ = 2 := by simp
      rw [hSub ht₁ hz₁ hS_sub1 rfl (hCard1.symm.trans hc2),
          hSub ht₂ hz₂ hS_sub2 hS_eq2 (hCard2.symm.trans hc2)]
    · have hd1 : S = dTriFinset t₁ :=
        Finset.eq_of_subset_of_card_le hS_sub1 (by rw [hdTriCard3 t₁ ht₁, hc3])
      have hd2 : S = dTriFinset t₂ :=
        Finset.eq_of_subset_of_card_le hS_sub2 (by rw [hdTriCard3 t₂ ht₂, hc3])
      have hd12 : dTriFinset t₁ = dTriFinset t₂ := hd1.symm.trans hd2
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp ht₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp ht₂
      have hi_eq : i₁ = i₂ := by
        have hmap1 : (tris_sd.map dTriFinset)[i₁]'(by simpa using hi₁) =
            dTriFinset (tris_sd[i₁]'hi₁) := List.getElem_map _
        have hmap2 : (tris_sd.map dTriFinset)[i₂]'(by simpa using hi₂) =
            dTriFinset (tris_sd[i₂]'hi₂) := List.getElem_map _
        exact (hFsd_nodup.getElem_inj_iff
          (i := i₁) (j := i₂) (hi := by simpa using hi₁) (hj := by simpa using hi₂)).mp
          (by rw [hmap1, hmap2, hd12])
      subst hi_eq
      have hf1 : suppD z₁ = slitTri (tris_sd[i₁]'hi₁) :=
        Finset.eq_of_subset_of_card_le (hSuppD_sub hz₁)
          (by rw [(hSlitCardImg _ ht₁).1, ← hCard1, hc3])
      have hf2 : suppD z₂ = slitTri (tris_sd[i₁]'hi₁) :=
        Finset.eq_of_subset_of_card_le (hSuppD_sub hz₂)
          (by rw [(hSlitCardImg _ ht₁).1, ← hCard2, hc3])
      rw [hf1, hf2]

  
  have hGInt : ∀ r : ℕ, 0 < r → ∀ hr : r < M,
      γ_seam[r]'(by omega) ∉ cyc_m_sd ∧ γ_seam[r]'(by omega) ∉ cyc_p_sd := by
    intro r hr_pos hrM
    have hr1 : r + 1 < γ_seam.length := by omega
    exact (hGEdges r hr1).1 hr_pos

  have hP_int : ∀ (j : ℕ) (hj : j < L_p), 0 < j →
      cyc_p_sd[j]'hj ∉ cyc_m_sd ∧ cyc_p_sd[j]'hj ∉ γ_seam := by
    intro j hj hj_pos
    refine ⟨fun hm => hCmCpDisj _ hm (List.getElem_mem hj), ?_⟩
    intro hg
    obtain ⟨r, hr, hrg⟩ := List.mem_iff_getElem.mp hg
    by_cases hr0 : r = 0
    · subst hr0
      have h0eq : γ_seam[0]'hr = cyc_m_sd[0]'(by omega) := hG0 hr (by omega)
      rw [h0eq] at hrg
      exact hCmCpDisj _ (List.getElem_mem _) (hrg ▸ List.getElem_mem hj)
    · by_cases hrM : r < M
      · exact (hGInt r (by omega) hrM).2 (hrg ▸ List.getElem_mem hj)
      · have hr_eq : r = γ_seam.length - 1 := by omega
        subst hr_eq
        have hMeq : γ_seam[γ_seam.length - 1]'hr = cyc_p_sd[0]'(by omega) := hGM hr (by omega)
        rw [hMeq] at hrg
        have h0j : 0 = j := (hCpNodup.getElem_inj_iff).mp hrg
        omega

  have hM_int : ∀ (s : ℕ) (hs : s < L_m), 0 < s →
      cyc_m_sd[s]'hs ∉ cyc_p_sd ∧ cyc_m_sd[s]'hs ∉ γ_seam := by
    intro s hs hs_pos
    refine ⟨hCmCpDisj _ (List.getElem_mem hs), ?_⟩
    intro hg
    obtain ⟨r, hr, hrg⟩ := List.mem_iff_getElem.mp hg
    by_cases hr0 : r = 0
    · subst hr0
      have h0eq : γ_seam[0]'hr = cyc_m_sd[0]'(by omega) := hG0 hr (by omega)
      rw [h0eq] at hrg
      have h0s : 0 = s := (hCmNodup.getElem_inj_iff).mp hrg
      omega
    · by_cases hrM : r < M
      · exact (hGInt r (by omega) hrM).1 (hrg ▸ List.getElem_mem hs)
      · have hr_eq : r = γ_seam.length - 1 := by omega
        subst hr_eq
        have hMeq : γ_seam[γ_seam.length - 1]'hr = cyc_p_sd[0]'(by omega) := hGM hr (by omega)
        rw [hMeq] at hrg
        exact hCmCpDisj _ (List.getElem_mem hs) (hrg ▸ List.getElem_mem _)

  have hBO_east : ∀ (q : ℕ) (hq : q ≤ L_p) (hmq : M + q < K),
      bdryOrig ⟨M + q, hmq⟩ = cyc_p_sd[q % L_p]'(Nat.mod_lt _ (by omega)) := by
    intro q hq hmq
    by_cases hq0 : q = 0
    · subst hq0
      rw [hBO_0 (M + 0) hmq (by omega)]
      simp only [Nat.add_zero, Nat.zero_mod]
      exact hGM (by omega) (by omega)
    · by_cases hqL : q < L_p
      · rw [hBO_1 (M + q) hmq (by omega) (by omega)]
        have hmod : q % L_p = q := Nat.mod_eq_of_lt hqL
        congr 1; omega
      · have hq_eq : q = L_p := by omega
        subst hq_eq
        rw [hBO_2 (M + L_p) hmq (by omega) (by omega)]
        have hsub : 2 * M + L_p - (M + L_p) = γ_seam.length - 1 := by omega
        have hmod : L_p % L_p = 0 := Nat.mod_self L_p
        simpa only [hsub, hmod] using hGM (by omega) (by omega)

  have hBO_west_bot : ∀ (s : ℕ) (hs : s < L_m),
      bdryOrig ⟨(2 * M + L_p + (L_m - s)) % K, Nat.mod_lt _ hK_pos⟩ =
        cyc_m_sd[s]'hs := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have hK_eq : 2 * M + L_p + (L_m - 0) = K := by omega
      have hmod0 : (2 * M + L_p + (L_m - 0)) % K = 0 := by rw [hK_eq, Nat.mod_self]
      have hfin : (⟨(2 * M + L_p + (L_m - 0)) % K, Nat.mod_lt _ hK_pos⟩ : Fin K) =
          ⟨0, hK_pos⟩ := Fin.ext hmod0
      rw [hfin, hBO_0 0 hK_pos (by omega)]
      exact hG0 hG_pos (by omega)
    · have hltK : 2 * M + L_p + (L_m - s) < K := by omega
      have hmod : (2 * M + L_p + (L_m - s)) % K = 2 * M + L_p + (L_m - s) :=
        Nat.mod_eq_of_lt hltK
      rw [hBO_3 ((2 * M + L_p + (L_m - s)) % K) (Nat.mod_lt _ hK_pos) (by omega)]
      congr 1; omega

  have hBO_west_top : ∀ (s : ℕ) (hs : s < L_m) (hmt : 2 * M + L_p + (L_m - 1 - s) < K),
      bdryOrig ⟨2 * M + L_p + (L_m - 1 - s), hmt⟩ =
        cyc_m_sd[(s + 1) % L_m]'(Nat.mod_lt _ (by omega)) := by
    intro s hs hmt
    by_cases hsL : s + 1 = L_m
    · have hval : 2 * M + L_p + (L_m - 1 - s) = 2 * M + L_p := by omega
      have hfin : (⟨2 * M + L_p + (L_m - 1 - s), hmt⟩ : Fin K) =
          ⟨2 * M + L_p, by omega⟩ := Fin.ext hval
      rw [hfin, hBO_2 (2 * M + L_p) (by omega) (by omega) (by omega)]
      have hmod : (s + 1) % L_m = 0 := by rw [hsL, Nat.mod_self]
      simpa only [Nat.sub_self, hmod] using hG0 hG_pos (by omega)
    · rw [hBO_3 (2 * M + L_p + (L_m - 1 - s)) hmt (by omega)]
      have hmod : (s + 1) % L_m = s + 1 := Nat.mod_eq_of_lt (by omega)
      congr 1; omega

  
  have hCyclePairInj : ∀ (L : List (Fin N_sd)),
      L.Nodup → 3 ≤ L.length →
      ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
        ({L[a]'ha, L[(a + 1) % L.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin N_sd)) =
        {L[b]'hb, L[(b + 1) % L.length]'(Nat.mod_lt _ (by omega))} →
        a = b := by
    intro L hNodup h3 a b ha hb hEq
    by_contra hab
    have hmem_a : L[a]'ha ∈
        ({L[b]'hb, L[(b + 1) % L.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin N_sd)) := by
      rw [← hEq]
      exact Finset.mem_insert_self _ _
    have hmem_a1 : L[(a + 1) % L.length]'(Nat.mod_lt _ (by omega)) ∈
        ({L[b]'hb, L[(b + 1) % L.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin N_sd)) := by
      rw [← hEq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have ha_b1 : a = (b + 1) % L.length := by
      rcases Finset.mem_insert.mp hmem_a with h1 | h2
      · exact absurd ((hNodup.getElem_inj_iff).mp h1) hab
      · exact (hNodup.getElem_inj_iff).mp (Finset.mem_singleton.mp h2)
    have ha1_b_or : (a + 1) % L.length = b ∨ (a + 1) % L.length = (b + 1) % L.length := by
      rcases Finset.mem_insert.mp hmem_a1 with h1 | h2
      · exact Or.inl ((hNodup.getElem_inj_iff).mp h1)
      · exact Or.inr ((hNodup.getElem_inj_iff).mp (Finset.mem_singleton.mp h2))
    by_cases ha1 : a + 1 < L.length <;> by_cases hb1 : b + 1 < L.length
    · have hma : (a + 1) % L.length = a + 1 := Nat.mod_eq_of_lt ha1
      have hmb : (b + 1) % L.length = b + 1 := Nat.mod_eq_of_lt hb1
      omega
    · have hma : (a + 1) % L.length = a + 1 := Nat.mod_eq_of_lt ha1
      have hmb : (b + 1) % L.length = 0 := by
        have heq : b + 1 = L.length := by omega
        rw [heq, Nat.mod_self]
      omega
    · have hma : (a + 1) % L.length = 0 := by
        have heq : a + 1 = L.length := by omega
        rw [heq, Nat.mod_self]
      have hmb : (b + 1) % L.length = b + 1 := Nat.mod_eq_of_lt hb1
      omega
    · omega

  have hPureWInj : ∀ {z₁ z₂ : Fin N_D → ℝ},
      z₁ ∈ surf2Carrier N_D tris_D \ cut2eaSouthBdrySet N_D cyc_D M →
      z₂ ∈ surf2Carrier N_D tris_D \ cut2eaSouthBdrySet N_D cyc_D M →
      (∀ u : Fin N_sd, 0 < P z₁ u → u ∈ cyc_m_sd ∨ u ∈ cyc_p_sd ∨ u ∈ γ_seam) →
      P z₁ = P z₂ →
      z₁ = z₂ := by
    intro z₁ z₂ ⟨hz₁_c, hz₁_ns⟩ ⟨hz₂_c, hz₂_ns⟩ hAllW hPz
    rcases hz₁_c with ⟨f₁, hf₁, hz₁⟩
    rcases hz₂_c with ⟨f₂, hf₂, hz₂⟩
    rcases List.mem_map.mp hf₁ with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp hf₂ with ⟨t₂, ht₂, rfl⟩
    let S := suppSd (P z₁)
    have hS_eq2 : suppSd (P z₂) = S := by dsimp only [S]; rw [hPz]
    have hCard1 : S.card = (suppD z₁).card := hSuppSd_card t₁ ht₁ z₁ hz₁
    have hCard2 : S.card = (suppD z₂).card := by
      rw [← hS_eq2]
      exact hSuppSd_card t₂ ht₂ z₂ hz₂
    have hSW : ∀ u ∈ S, u ∈ cyc_m_sd ∨ u ∈ cyc_p_sd ∨ u ∈ γ_seam := by
      intro u hu
      exact hAllW u (Finset.mem_filter.mp hu).2
    have hNatAddOfSupp : ∀ {t : CombTri N_sd} (ht : t ∈ tris_sd) {z : Fin N_D → ℝ}
        (hz : z ∈ simplexCarrier N_D (slitTri t)),
        suppSd (P z) = S →
        ∀ w ∈ suppD z, ∃ m : Fin K, w = Fin.natAdd N_sd m := by
      intro t ht z hz hSz w hw
      have hw_f : w ∈ slitTri t := hSuppD_sub hz hw
      have hw_vert : w ∈ surf2Verts N_D tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, slitTri t, List.mem_map_of_mem ht, hw_f⟩
      have horig_S : orig w ∈ S := by
        rw [← hSz, hSuppSd_eq_img t ht z hz]
        exact Finset.mem_image_of_mem orig hw
      rcases (hSurfVertsD w).mp hw_vert with ⟨u, hum, hup, hug, rfl⟩ | ⟨m, hm⟩
      · exfalso
        rw [hOrigCast] at horig_S
        rcases hSW u horig_S with hm | hp | hg
        · exact hum hm
        · exact hup hp
        · exact hug hg
      · exact ⟨m, hm⟩
    have hNotCard3 : S.card ≠ 3 := by
      intro hc3
      have hS_sub1 : S ⊆ dTriFinset t₁ := by
        dsimp only [S]
        rw [hSuppSd_eq_img t₁ ht₁ z₁ hz₁, ← (hSlitCardImg t₁ ht₁).2]
        exact Finset.image_subset_image (hSuppD_sub hz₁)
      have hS_dt : S = dTriFinset t₁ :=
        Finset.eq_of_subset_of_card_le hS_sub1 (by rw [hdTriCard3 t₁ ht₁, hc3])
      obtain ⟨u, hu_dt, hum, hup, hug⟩ := hOffCut t₁ ht₁
      rcases hSW u (hS_dt.symm ▸ hu_dt) with hm | hp | hg
      · exact hum hm
      · exact hup hp
      · exact hug hg
    have ⟨hc_lo, hc_hi⟩ := hSuppD_card_bounds t₁ ht₁ z₁ hz₁
    have hCard12 : S.card = 1 ∨ S.card = 2 := by omega
    refine hEq_of_suppD_eq ht₁ ht₂ hz₁ hz₂ hPz ?_
    rcases hCard12 with hc1 | hc2
    · 
      have hSingleZ : ∀ {t : CombTri N_sd} (ht : t ∈ tris_sd) {z : Fin N_D → ℝ}
          (hz : z ∈ simplexCarrier N_D (slitTri t)) (hz_ns : z ∉ cut2eaSouthBdrySet N_D cyc_D M),
          suppSd (P z) = S → (suppD z).card = 1 →
          ∃ m : Fin K, M < m.val ∧ suppD z = {Fin.natAdd N_sd m} ∧ S = {bdryOrig m} := by
        intro t ht z hz hz_ns hSz hcz
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcz
        have hw_mem : w ∈ suppD z := by rw [hw_eq]; exact Finset.mem_singleton_self w
        obtain ⟨m, rfl⟩ := hNatAddOfSupp ht hz hSz w hw_mem
        have hz_eq_single : z = Pi.single (Fin.natAdd N_sd m) (1 : ℝ) := by
          have hz_ne : ∀ w' : Fin N_D, w' ≠ Fin.natAdd N_sd m → z w' = 0 := by
            intro w' hw'
            apply hZero_of_notMem_suppD hz w'
            rw [hw_eq, Finset.mem_singleton]
            exact hw'
          have hz_m : z (Fin.natAdd N_sd m) = 1 := by
            have hsum := hz.2.1
            rw [Finset.sum_eq_single (Fin.natAdd N_sd m)] at hsum
            · exact hsum
            · intro w' _ hw'; exact hz_ne w' hw'
            · intro h; exact absurd (Finset.mem_univ _) h
          funext w'
          by_cases hw' : w' = Fin.natAdd N_sd m
          · subst hw'; simp [hz_m]
          · simp [Pi.single_eq_of_ne hw', hz_ne w' hw']
        have hm_gt : M < m.val := by
          by_contra hm_le
          apply hz_ns
          by_cases hm_lt : m.val < M
          · have hs0 : m.val < cyc_D.length := by rw [hCycLen]; exact m.isLt
            have hs1 : m.val + 1 < cyc_D.length := by rw [hCycLen]; omega
            refine ⟨m.val, hs0, hs1, 0, hm_lt, ⟨le_rfl, zero_le_one⟩, ?_⟩
            rw [hCycGet m.val hs0 m.isLt, hz_eq_single]
            simp
          · have hm_eqM : m.val = M := by omega
            have hs0 : M - 1 < cyc_D.length := by rw [hCycLen]; omega
            have hs1 : (M - 1) + 1 < cyc_D.length := by rw [hCycLen]; omega
            refine ⟨M - 1, hs0, hs1, 1, by omega, ⟨zero_le_one, le_rfl⟩, ?_⟩
            have hidx : (M - 1) + 1 = m.val := by omega
            have hget : cyc_D[(M - 1) + 1]'hs1 = Fin.natAdd N_sd m := by
              rw [hCycGet ((M - 1) + 1) hs1 (by omega)]
              congr 1
              exact Fin.ext hidx
            rw [hget, hz_eq_single]
            simp
        have hS_m : S = {bdryOrig m} := by
          rw [← hSz, hSuppSd_eq_img t ht z hz, hw_eq, Finset.image_singleton, hOrigNat]
        exact ⟨m, hm_gt, hw_eq, hS_m⟩
      obtain ⟨m₁, hm₁_gt, hsupp1, hSm₁⟩ := hSingleZ ht₁ hz₁ hz₁_ns rfl (hCard1.symm.trans hc1)
      obtain ⟨m₂, hm₂_gt, hsupp2, hSm₂⟩ := hSingleZ ht₂ hz₂ hz₂_ns hS_eq2 (hCard2.symm.trans hc1)
      have hBO_eq : bdryOrig m₁ = bdryOrig m₂ :=
        Finset.singleton_inj.mp (hSm₁.symm.trans hSm₂)
      have hm_eq : m₁ = m₂ := by
        have hRange : ∀ m : Fin K, M < m.val →
            (m.val < M + L_p ∧ bdryOrig m ∉ γ_seam ∧ bdryOrig m ∉ cyc_m_sd) ∨
            ((M + L_p ≤ m.val ∧ m.val ≤ 2 * M + L_p) ∧ bdryOrig m ∈ γ_seam) ∨
            (2 * M + L_p < m.val ∧ bdryOrig m ∉ γ_seam ∧ bdryOrig m ∈ cyc_m_sd) := by
          intro m hm_gt
          by_cases h1 : m.val < M + L_p
          · left
            rw [hBO_1 m.val m.isLt hm_gt h1]
            have hp := hP_int (m.val - M) (by omega) (by omega)
            exact ⟨h1, hp.2, hp.1⟩
          · by_cases h2 : m.val ≤ 2 * M + L_p
            · right; left
              rw [hBO_2 m.val m.isLt (by omega) h2]
              exact ⟨⟨by omega, h2⟩, List.getElem_mem _⟩
            · right; right
              rw [hBO_3 m.val m.isLt (by omega)]
              have hm_i := hM_int (K - m.val) (by have := m.isLt; omega) (by have := m.isLt; omega)
              exact ⟨by omega, hm_i.2, List.getElem_mem _⟩
        rcases hRange m₁ hm₁_gt with ⟨hr1, hng1, hnm1⟩ | ⟨⟨hr1a, hr1b⟩, hg1⟩ | ⟨hr1, hng1, hm1⟩
        · rcases hRange m₂ hm₂_gt with ⟨hr2, _, _⟩ | ⟨_, hg2⟩ | ⟨_, _, hm2⟩
          · rw [hBO_1 m₁.val m₁.isLt hm₁_gt hr1, hBO_1 m₂.val m₂.isLt hm₂_gt hr2] at hBO_eq
            have hsub := (hCpNodup.getElem_inj_iff).mp hBO_eq
            exact Fin.ext (by omega)
          · exact absurd (hBO_eq ▸ hg2) hng1
          · exact absurd (hBO_eq ▸ hm2) hnm1
        · rcases hRange m₂ hm₂_gt with ⟨_, hng2, _⟩ | ⟨⟨hr2a, hr2b⟩, _⟩ | ⟨_, hng2, _⟩
          · exact absurd (hBO_eq ▸ hg1) hng2
          · rw [hBO_2 m₁.val m₁.isLt hr1a hr1b, hBO_2 m₂.val m₂.isLt hr2a hr2b] at hBO_eq
            have hsub := (hGNodup.getElem_inj_iff).mp hBO_eq
            exact Fin.ext (by omega)
          · exact absurd (hBO_eq ▸ hg1) hng2
        · rcases hRange m₂ hm₂_gt with ⟨_, _, hnm2⟩ | ⟨_, hg2⟩ | ⟨hr2, _, _⟩
          · exact absurd (hBO_eq ▸ hm1) hnm2
          · exact absurd (hBO_eq ▸ hg2) hng1
          · rw [hBO_3 m₁.val m₁.isLt hr1, hBO_3 m₂.val m₂.isLt hr2] at hBO_eq
            have hsub := (hCmNodup.getElem_inj_iff).mp hBO_eq
            have := m₁.isLt; have := m₂.isLt
            exact Fin.ext (by omega)
      rw [hsupp1, hsupp2, hm_eq]
    · 
      let E : ∀ (k : ℕ), k < K → Finset (Fin N_sd) := fun k hk =>
        {bdryOrig ⟨k, hk⟩, bdryOrig ⟨(k + 1) % K, Nat.mod_lt _ hK_pos⟩}
      have hPairZ : ∀ {t : CombTri N_sd} (ht : t ∈ tris_sd) {z : Fin N_D → ℝ}
          (hz : z ∈ simplexCarrier N_D (slitTri t)) (hz_ns : z ∉ cut2eaSouthBdrySet N_D cyc_D M),
          suppSd (P z) = S → (suppD z).card = 2 →
          ∃ (k : ℕ) (hk : k < K), M ≤ k ∧
            suppD z = {Fin.natAdd N_sd ⟨k, hk⟩,
              Fin.natAdd N_sd ⟨(k + 1) % K, Nat.mod_lt _ hK_pos⟩} ∧
            S = E k hk := by
        intro t ht z hz hz_ns hSz hcz
        obtain ⟨w_a, w_b, hw_ne, hw_eq⟩ := Finset.card_eq_two.mp hcz
        have hwa_mem : w_a ∈ suppD z := by rw [hw_eq]; exact Finset.mem_insert_self _ _
        have hwb_mem : w_b ∈ suppD z := by
          rw [hw_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        obtain ⟨a, rfl⟩ := hNatAddOfSupp ht hz hSz w_a hwa_mem
        obtain ⟨b, rfl⟩ := hNatAddOfSupp ht hz hSz w_b hwb_mem
        have hwa_f : Fin.natAdd N_sd a ∈ slitTri t := hSuppD_sub hz hwa_mem
        have hwb_f : Fin.natAdd N_sd b ∈ slitTri t := hSuppD_sub hz hwb_mem
        obtain ⟨W_lk, hW_len, _hW_nodup, hW0, hWL, hW_int, hW_perm⟩ := hBdryLk a
        have hf_lk : slitTri t \ {Fin.natAdd N_sd a} ∈
            (tris_D.filter (fun f => decide (Fin.natAdd N_sd a ∈ f))).map
              (fun f => f \ {Fin.natAdd N_sd a}) := by
          refine List.mem_map.mpr ⟨slitTri t, ?_, rfl⟩
          exact List.mem_filter.mpr ⟨List.mem_map_of_mem ht, decide_eq_true hwa_f⟩
        rcases List.mem_map.mp (hW_perm.mem_iff.mp hf_lk) with ⟨s_idx, _hs_in, hs_eq⟩
        have hwb_sdiff : Fin.natAdd N_sd b ∈ slitTri t \ {Fin.natAdd N_sd a} :=
          Finset.mem_sdiff.mpr ⟨hwb_f, Finset.notMem_singleton.mpr hw_ne.symm⟩
        rw [← hs_eq] at hwb_sdiff
        have hex_q : ∃ (q : ℕ) (hq : q < W_lk.length), W_lk[q]'hq = Fin.natAdd N_sd b := by
          rcases Finset.mem_insert.mp hwb_sdiff with h1 | h2
          · exact ⟨s_idx.val, by have := s_idx.isLt; omega, h1.symm⟩
          · exact ⟨s_idx.val + 1, by have := s_idx.isLt; omega, (Finset.mem_singleton.mp h2).symm⟩
        obtain ⟨q, hq, hWq⟩ := hex_q
        have hq_end : q = 0 ∨ q = W_lk.length - 1 := by
          by_contra hmid
          have hq_pos : 0 < q := by omega
          have hq1 : q + 1 < W_lk.length := by omega
          have hlt := hW_int q hq1 hq_pos
          have hval : (W_lk[q]'hq).val = N_sd + b.val := by
            rw [hWq, Fin.val_natAdd]
          omega
        have hex_k : ∃ (k : ℕ) (hk : k < K),
            suppD z = {Fin.natAdd N_sd ⟨k, hk⟩,
              Fin.natAdd N_sd ⟨(k + 1) % K, Nat.mod_lt _ hK_pos⟩} := by
          rcases hq_end with rfl | hqL
          · have hb_eq : Fin.natAdd N_sd b =
                Fin.natAdd N_sd ⟨(a.val + 1) % K, Nat.mod_lt _ hK_pos⟩ :=
              hWq.symm.trans (hW0 hq)
            refine ⟨a.val, a.isLt, ?_⟩
            rw [hw_eq, hb_eq]
          · subst hqL
            have hb_eq : Fin.natAdd N_sd b =
                Fin.natAdd N_sd ⟨(a.val + K - 1) % K, Nat.mod_lt _ hK_pos⟩ :=
              hWq.symm.trans (hWL hq)
            have hb_val : b.val = (a.val + K - 1) % K := by
              have hfin := Fin.natAdd_injective K N_sd hb_eq
              exact congrArg Fin.val hfin
            have hba1 : (b.val + 1) % K = a.val := by
              rw [hb_val, Nat.mod_add_mod]
              have hsum : a.val + K - 1 + 1 = a.val + K := by omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
            refine ⟨b.val, b.isLt, ?_⟩
            rw [hw_eq, Finset.pair_comm]
            have ha_eq : (⟨(b.val + 1) % K, Nat.mod_lt _ hK_pos⟩ : Fin K) = a :=
              Fin.ext hba1
            rw [ha_eq]
        obtain ⟨k, hk, hsupp_k⟩ := hex_k
        have hk_geM : M ≤ k := by
          by_contra hk_not_ge
          have hk_ltM : k < M := by omega
          apply hz_ns
          have hk1_lt : k + 1 < K := by omega
          have hmod_k1 : (k + 1) % K = k + 1 := Nat.mod_eq_of_lt hk1_lt
          let u₀ : Fin N_D := Fin.natAdd N_sd ⟨k, hk⟩
          let u₁ : Fin N_D := Fin.natAdd N_sd ⟨k + 1, hk1_lt⟩
          have hu₁_eq : Fin.natAdd N_sd ⟨(k + 1) % K, Nat.mod_lt _ hK_pos⟩ = u₁ := by
            dsimp only [u₁]
            congr 1
            exact Fin.ext hmod_k1
          have hsupp_u : suppD z = {u₀, u₁} := by
            rw [hsupp_k, hu₁_eq]
          have hu₀₁_ne : u₀ ≠ u₁ := by
            intro heq
            have hval : u₀.val = u₁.val := congrArg Fin.val heq
            simp only [u₀, u₁, Fin.val_natAdd] at hval
            omega
          have hsum_pair : z u₀ + z u₁ = 1 := by
            have h1 : (∑ w : Fin N_D, z w) = ∑ w ∈ ({u₀, u₁} : Finset (Fin N_D)), z w := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_).symm
              apply hZero_of_notMem_suppD hz w
              rwa [hsupp_u]
            rw [hz.2.1, Finset.sum_pair hu₀₁_ne] at h1
            exact h1.symm
          have hs0 : k < cyc_D.length := by rw [hCycLen]; exact hk
          have hs1 : k + 1 < cyc_D.length := by rw [hCycLen]; exact hk1_lt
          refine ⟨k, hs0, hs1, z u₁, hk_ltM, ⟨hz.1 u₁, by linarith [hz.1 u₀]⟩, ?_⟩
          rw [hCycGet k hs0 hk, hCycGet (k + 1) hs1 hk1_lt]
          funext w
          change z w =
            ((1 - z u₁) • (Pi.single u₀ (1 : ℝ) : Fin N_D → ℝ) +
              z u₁ • (Pi.single u₁ (1 : ℝ) : Fin N_D → ℝ)) w
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hw0 : w = u₀
          · subst hw0
            rw [Pi.single_eq_same, Pi.single_eq_of_ne hu₀₁_ne]
            linarith
          · by_cases hw1 : w = u₁
            · subst hw1
              rw [Pi.single_eq_of_ne (Ne.symm hu₀₁_ne), Pi.single_eq_same]
              ring
            · have hnot : w ∉ suppD z := by
                rw [hsupp_u]
                simp [hw0, hw1]
              rw [hZero_of_notMem_suppD hz w hnot,
                  Pi.single_eq_of_ne hw0, Pi.single_eq_of_ne hw1]
              ring
        have hS_Ek : S = E k hk := by
          rw [← hSz, hSuppSd_eq_img t ht z hz, hsupp_k,
              Finset.image_insert, Finset.image_singleton, hOrigNat, hOrigNat]
        exact ⟨k, hk, hk_geM, hsupp_k, hS_Ek⟩
      obtain ⟨k₁, hk₁, hk₁_ge, hsupp1, hSE1⟩ :=
        hPairZ ht₁ hz₁ hz₁_ns rfl (hCard1.symm.trans hc2)
      obtain ⟨k₂, hk₂, hk₂_ge, hsupp2, hSE2⟩ :=
        hPairZ ht₂ hz₂ hz₂_ns hS_eq2 (hCard2.symm.trans hc2)
      have hEEq : E k₁ hk₁ = E k₂ hk₂ := hSE1.symm.trans hSE2
      
      have hEastEval : ∀ (k : ℕ) (hk : k < K), M ≤ k → ∀ hk1 : k < M + L_p,
          E k hk = {cyc_p_sd[k - M]'(by omega),
            cyc_p_sd[(k - M + 1) % L_p]'(Nat.mod_lt _ (by omega))} ∧
          (∀ u ∈ E k hk, u ∉ cyc_m_sd) ∧
          (∃ u ∈ E k hk, u ∉ γ_seam) := by
        intro k hk hk_ge hk1
        let j := k - M
        have hj : j < L_p := by omega
        have hk_eq : k = M + j := by omega
        have hk_mod : (k + 1) % K = M + (j + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        have hbo0 : bdryOrig ⟨k, hk⟩ = cyc_p_sd[j]'hj := by
          have hfin : (⟨k, hk⟩ : Fin K) = ⟨M + j, by omega⟩ := Fin.ext hk_eq
          rw [hfin, hBO_east j (by omega) (by omega)]
          have hmod : j % L_p = j := Nat.mod_eq_of_lt hj
          congr 1
        have hbo1 : bdryOrig ⟨(k + 1) % K, Nat.mod_lt _ hK_pos⟩ =
            cyc_p_sd[(j + 1) % L_p]'(Nat.mod_lt _ (by omega)) := by
          have hfin : (⟨(k + 1) % K, Nat.mod_lt _ hK_pos⟩ : Fin K) =
              ⟨M + (j + 1), by omega⟩ := Fin.ext hk_mod
          rw [hfin, hBO_east (j + 1) (by omega) (by omega)]
        have hE_eq : E k hk =
            {cyc_p_sd[j]'hj, cyc_p_sd[(j + 1) % L_p]'(Nat.mod_lt _ (by omega))} := by
          dsimp only [E]
          rw [hbo0, hbo1]
        refine ⟨hE_eq, ?_, ?_⟩
        · intro u hu
          rw [hE_eq] at hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact fun hm => hCmCpDisj _ hm (List.getElem_mem _)
          · rw [Finset.mem_singleton.mp hu]
            exact fun hm => hCmCpDisj _ hm (List.getElem_mem _)
        · rw [hE_eq]
          by_cases hj0 : j = 0
          · refine ⟨cyc_p_sd[(j + 1) % L_p]'(Nat.mod_lt _ (by omega)),
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
            have h1mod : (j + 1) % L_p = 1 := by
              rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            exact (hP_int ((j + 1) % L_p) _ (by omega)).2
          · exact ⟨cyc_p_sd[j]'hj, Finset.mem_insert_self _ _, (hP_int j hj (by omega)).2⟩
      have hNorthEval : ∀ (k : ℕ) (hk : k < K) (hk_ge : M + L_p ≤ k) (hk_lt : k < 2 * M + L_p),
          E k hk = {γ_seam[2 * M + L_p - k]'(by omega),
            γ_seam[2 * M + L_p - 1 - k]'(by omega)} ∧
          (∀ u ∈ E k hk, u ∈ γ_seam) ∧
          (∃ u ∈ E k hk, u ∉ cyc_m_sd) := by
        intro k hk hk_ge hk_lt
        have hk_mod : (k + 1) % K = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hbo0 : bdryOrig ⟨k, hk⟩ = γ_seam[2 * M + L_p - k]'(by omega) :=
          hBO_2 k hk hk_ge (by omega)
        have hbo1 : bdryOrig ⟨(k + 1) % K, Nat.mod_lt _ hK_pos⟩ =
            γ_seam[2 * M + L_p - 1 - k]'(by omega) := by
          have hfin : (⟨(k + 1) % K, Nat.mod_lt _ hK_pos⟩ : Fin K) =
              ⟨k + 1, by omega⟩ := Fin.ext hk_mod
          rw [hfin, hBO_2 (k + 1) (by omega) (by omega) (by omega)]
          congr 1; omega
        have hE_eq : E k hk =
            {γ_seam[2 * M + L_p - k]'(by omega), γ_seam[2 * M + L_p - 1 - k]'(by omega)} := by
          dsimp only [E]
          rw [hbo0, hbo1]
        refine ⟨hE_eq, ?_, ?_⟩
        · intro u hu
          rw [hE_eq] at hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact List.getElem_mem _
          · rw [Finset.mem_singleton.mp hu]
            exact List.getElem_mem _
        · rw [hE_eq]
          by_cases hk0 : k = M + L_p
          · refine ⟨γ_seam[2 * M + L_p - 1 - k]'(by omega),
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
            exact (hGInt (2 * M + L_p - 1 - k) (by omega) (by omega)).1
          · refine ⟨γ_seam[2 * M + L_p - k]'(by omega), Finset.mem_insert_self _ _, ?_⟩
            exact (hGInt (2 * M + L_p - k) (by omega) (by omega)).1
      have hWestEval : ∀ (k : ℕ) (hk : k < K) (hk_ge : 2 * M + L_p ≤ k),
          E k hk = {cyc_m_sd[K - 1 - k]'(by omega),
            cyc_m_sd[(K - 1 - k + 1) % L_m]'(Nat.mod_lt _ (by omega))} ∧
          (∀ u ∈ E k hk, u ∈ cyc_m_sd) ∧
          (∃ u ∈ E k hk, u ∈ cyc_m_sd) := by
        intro k hk hk_ge
        let s := K - 1 - k
        have hs : s < L_m := by omega
        have hk_eq : k = 2 * M + L_p + (L_m - 1 - s) := by omega
        have hk1_eq : k + 1 = 2 * M + L_p + (L_m - s) := by omega
        have hbo0 : bdryOrig ⟨k, hk⟩ =
            cyc_m_sd[(s + 1) % L_m]'(Nat.mod_lt _ (by omega)) := by
          have hfin : (⟨k, hk⟩ : Fin K) = ⟨2 * M + L_p + (L_m - 1 - s), by omega⟩ :=
            Fin.ext hk_eq
          rw [hfin, hBO_west_top s hs (by omega)]
        have hbo1 : bdryOrig ⟨(k + 1) % K, Nat.mod_lt _ hK_pos⟩ = cyc_m_sd[s]'hs := by
          have hfin : (⟨(k + 1) % K, Nat.mod_lt _ hK_pos⟩ : Fin K) =
              ⟨(2 * M + L_p + (L_m - s)) % K, Nat.mod_lt _ hK_pos⟩ := by
            ext; dsimp only; rw [hk1_eq]
          rw [hfin, hBO_west_bot s hs]
        have hE_eq : E k hk =
            {cyc_m_sd[s]'hs, cyc_m_sd[(s + 1) % L_m]'(Nat.mod_lt _ (by omega))} := by
          dsimp only [E]
          rw [hbo0, hbo1, Finset.pair_comm]
        refine ⟨hE_eq, ?_, ?_⟩
        · intro u hu
          rw [hE_eq] at hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact List.getElem_mem _
          · rw [Finset.mem_singleton.mp hu]
            exact List.getElem_mem _
        · rw [hE_eq]
          exact ⟨cyc_m_sd[s]'hs, Finset.mem_insert_self _ _, List.getElem_mem _⟩
      have hk_eq : k₁ = k₂ := by
        by_cases h1E : k₁ < M + L_p
        · obtain ⟨hEv1, hnm1, ⟨ug1, hug1_in, hug1_ng⟩⟩ := hEastEval k₁ hk₁ hk₁_ge h1E
          by_cases h2E : k₂ < M + L_p
          · obtain ⟨hEv2, _, _⟩ := hEastEval k₂ hk₂ hk₂_ge h2E
            rw [hEv1, hEv2] at hEEq
            have hsub := hCyclePairInj cyc_p_sd hCpNodup hLp3
              (k₁ - M) (k₂ - M) (by omega) (by omega) hEEq
            omega
          · by_cases h2N : k₂ < 2 * M + L_p
            · obtain ⟨_, hg2, _⟩ := hNorthEval k₂ hk₂ (by omega) h2N
              exact absurd (hg2 ug1 (hEEq ▸ hug1_in)) hug1_ng
            · obtain ⟨_, _, ⟨um2, hum2_in, hum2_m⟩⟩ := hWestEval k₂ hk₂ (by omega)
              exact absurd hum2_m (hnm1 um2 (hEEq.symm ▸ hum2_in))
        · by_cases h1N : k₁ < 2 * M + L_p
          · obtain ⟨hNv1, hg1, ⟨un1, hun1_in, hun1_nm⟩⟩ := hNorthEval k₁ hk₁ (by omega) h1N
            by_cases h2E : k₂ < M + L_p
            · obtain ⟨_, _, ⟨ug2, hug2_in, hug2_ng⟩⟩ := hEastEval k₂ hk₂ hk₂_ge h2E
              exact absurd (hg1 ug2 (hEEq.symm ▸ hug2_in)) hug2_ng
            · by_cases h2N : k₂ < 2 * M + L_p
              · obtain ⟨hNv2, _, _⟩ := hNorthEval k₂ hk₂ (by omega) h2N
                rw [hNv1, hNv2] at hEEq
                have hm1 : γ_seam[2 * M + L_p - k₁]'(by omega) ∈
                    ({γ_seam[2 * M + L_p - k₂]'(by omega),
                      γ_seam[2 * M + L_p - 1 - k₂]'(by omega)} : Finset (Fin N_sd)) := by
                  rw [← hEEq]; exact Finset.mem_insert_self _ _
                have hm2 : γ_seam[2 * M + L_p - 1 - k₁]'(by omega) ∈
                    ({γ_seam[2 * M + L_p - k₂]'(by omega),
                      γ_seam[2 * M + L_p - 1 - k₂]'(by omega)} : Finset (Fin N_sd)) := by
                  rw [← hEEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                have hc1 : 2 * M + L_p - k₁ = 2 * M + L_p - k₂ ∨
                    2 * M + L_p - k₁ = 2 * M + L_p - 1 - k₂ := by
                  rcases Finset.mem_insert.mp hm1 with h | h
                  · exact Or.inl ((hGNodup.getElem_inj_iff).mp h)
                  · exact Or.inr ((hGNodup.getElem_inj_iff).mp (Finset.mem_singleton.mp h))
                have hc2 : 2 * M + L_p - 1 - k₁ = 2 * M + L_p - k₂ ∨
                    2 * M + L_p - 1 - k₁ = 2 * M + L_p - 1 - k₂ := by
                  rcases Finset.mem_insert.mp hm2 with h | h
                  · exact Or.inl ((hGNodup.getElem_inj_iff).mp h)
                  · exact Or.inr ((hGNodup.getElem_inj_iff).mp (Finset.mem_singleton.mp h))
                omega
              · obtain ⟨_, hm2_all, _⟩ := hWestEval k₂ hk₂ (by omega)
                exact absurd (hm2_all un1 (hEEq ▸ hun1_in)) hun1_nm
          · obtain ⟨hWv1, hm1_all, ⟨um1, hum1_in, hum1_m⟩⟩ := hWestEval k₁ hk₁ (by omega)
            by_cases h2E : k₂ < M + L_p
            · obtain ⟨_, hnm2, _⟩ := hEastEval k₂ hk₂ hk₂_ge h2E
              exact absurd hum1_m (hnm2 um1 (hEEq ▸ hum1_in))
            · by_cases h2N : k₂ < 2 * M + L_p
              · obtain ⟨_, _, ⟨un2, hun2_in, hun2_nm⟩⟩ := hNorthEval k₂ hk₂ (by omega) h2N
                exact absurd (hm1_all un2 (hEEq.symm ▸ hun2_in)) hun2_nm
              · obtain ⟨hWv2, _, _⟩ := hWestEval k₂ hk₂ (by omega)
                rw [hWv1, hWv2] at hEEq
                have hsub := hCyclePairInj cyc_m_sd hCmNodup hLm3
                  (K - 1 - k₁) (K - 1 - k₂) (by omega) (by omega) hEEq
                omega
      subst hk_eq
      rw [hsupp1, hsupp2]

  
  have hInjP_dom : Set.InjOn P (surf2Carrier N_D tris_D \ cut2eaSouthBdrySet N_D cyc_D M) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    by_cases hOff : ∃ u : Fin N_sd, u ∉ cyc_m_sd ∧ u ∉ cyc_p_sd ∧ u ∉ γ_seam ∧ 0 < P z₁ u
    · exact hOffCutInj hz₁.1 hz₂.1 hOff hEq
    · refine hPureWInj hz₁ hz₂ (fun u hu => ?_) hEq
      by_contra hnotW
      exact hOff ⟨u, fun h => hnotW (Or.inl h), fun h => hnotW (Or.inr (Or.inl h)),
        fun h => hnotW (Or.inr (Or.inr h)), hu⟩

  have hMapsP_dom : Set.MapsTo P
      (surf2Carrier N_D tris_D \ cut2eaSouthBdrySet N_D cyc_D M)
      (surf2Carrier N_sd (tris_sd.map dTriFinset)) := by
    intro z hz
    rw [← hPushImg]
    exact Set.mem_image_of_mem P hz.1

  have hConj4 : Set.InjOn π_gl
      (surf2Carrier N_D tris_D \ cut2eaSouthBdrySet N_D cyc_D M) :=
    hInj_ι.comp hInjP_dom hMapsP_dom

  
  have hPi_lin2 : ∀ (a b : ℕ) (ha : a < cyc_D.length) (hb : b < cyc_D.length) (c₁ c₂ : ℝ),
      π_gl (c₁ • (Pi.single (cyc_D[a]'ha) 1 : Fin N_D → ℝ) +
            c₂ • (Pi.single (cyc_D[b]'hb) 1 : Fin N_D → ℝ)) =
        ι_sd (c₁ • (Pi.single (bdryOrig ⟨a, hCycLen ▸ ha⟩) 1 : Fin N_sd → ℝ) +
              c₂ • (Pi.single (bdryOrig ⟨b, hCycLen ▸ hb⟩) 1 : Fin N_sd → ℝ)) := by
    intro a b ha hb c₁ c₂
    change ι_sd (P (c₁ • Pi.single (cyc_D[a]'ha) (1 : ℝ) +
      c₂ • Pi.single (cyc_D[b]'hb) (1 : ℝ))) = _
    rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul,
        hCycGet a ha (hCycLen ▸ ha), hCycGet b hb (hCycLen ▸ hb),
        hP_single, hP_single, hOrigNat, hOrigNat]

  
  have hSN_slot : ∀ (q : ℕ) (hq : q ≤ M) (hs : q < K) (hn : 2 * M + L_p - q < K),
      bdryOrig ⟨q, hs⟩ = bdryOrig ⟨2 * M + L_p - q, hn⟩ := by
    intro q hq hs hn
    rw [hBO_0 q hs hq, hBO_2 (2 * M + L_p - q) hn (by omega) (by omega)]
    congr 1; omega

  have hConj5 : ∀ r : ℕ, r < M →
      ∀ (hs0 : r < cyc_D.length) (hs1 : r + 1 < cyc_D.length)
        (hn0 : 2 * M + L_p - r < cyc_D.length)
        (hn1 : 2 * M + L_p - r - 1 < cyc_D.length) (α : ℝ),
        π_gl ((1 - α) • (Pi.single (cyc_D[r]'hs0) 1 : Fin N_D → ℝ) +
              α • (Pi.single (cyc_D[r + 1]'hs1) 1 : Fin N_D → ℝ)) =
          π_gl ((1 - α) • (Pi.single (cyc_D[2 * M + L_p - r]'hn0) 1 : Fin N_D → ℝ) +
                α • (Pi.single (cyc_D[2 * M + L_p - r - 1]'hn1) 1 : Fin N_D → ℝ)) := by
    intro r hrM hs0 hs1 hn0 hn1 α
    rw [hPi_lin2 r (r + 1) hs0 hs1 (1 - α) α,
        hPi_lin2 (2 * M + L_p - r) (2 * M + L_p - r - 1) hn0 hn1 (1 - α) α]
    have h0 : bdryOrig ⟨r, hCycLen ▸ hs0⟩ =
        bdryOrig ⟨2 * M + L_p - r, hCycLen ▸ hn0⟩ :=
      hSN_slot r (by omega) (hCycLen ▸ hs0) (hCycLen ▸ hn0)
    have h1 : bdryOrig ⟨r + 1, hCycLen ▸ hs1⟩ =
        bdryOrig ⟨2 * M + L_p - r - 1, hCycLen ▸ hn1⟩ := by
      have hfin : (⟨2 * M + L_p - r - 1, hCycLen ▸ hn1⟩ : Fin K) =
          ⟨2 * M + L_p - (r + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]
      exact hSN_slot (r + 1) (by omega) (hCycLen ▸ hs1) (by omega)
    rw [h0, h1]

  
  have hConj6 : ∀ j : Fin L_p,
      ∀ (hj0 : M + j.val < cyc_D.length) (hj1 : M + j.val + 1 < cyc_D.length),
      ∃ (i : Fin cyc_p.length) (α₀ α₁ : ℝ),
        0 ≤ α₀ ∧ α₀ < α₁ ∧ α₁ ≤ 1 ∧
        ∀ β ∈ Set.Icc (0 : ℝ) 1,
          let α := (1 - β) * α₀ + β * α₁
          π_gl ((1 - β) • (Pi.single (cyc_D[M + j.val]'hj0) 1 : Fin N_D → ℝ) +
                β • (Pi.single (cyc_D[M + j.val + 1]'hj1) 1 : Fin N_D → ℝ)) =
            (1 - α) • (Pi.single (cyc_p[i.val]'i.isLt) 1 : Fin N₁ → ℝ) +
            α • (Pi.single (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) 1 : Fin N₁ → ℝ) ∧
          (QuotientAddGroup.mk ((1 - β) * z_p_sd j.castSucc + β * z_p_sd j.succ) : AddCircle (1 : ℝ)) =
            QuotientAddGroup.mk ((1 - α) * z_p i.castSucc + α * z_p i.succ) := by
    intro j hj0 hj1
    obtain ⟨i, α₀, α₁, h0, h01, h1, hSeg⟩ := hzp_edge j
    refine ⟨i, α₀, α₁, h0, h01, h1, fun β hβ => ?_⟩
    rw [hPi_lin2 (M + j.val) (M + j.val + 1) hj0 hj1 (1 - β) β]
    have he0 : bdryOrig ⟨M + j.val, hCycLen ▸ hj0⟩ = cyc_p_sd[j.val]'j.isLt := by
      rw [hBO_east j.val (le_of_lt j.isLt) (hCycLen ▸ hj0)]
      have hmod : j.val % L_p = j.val := Nat.mod_eq_of_lt j.isLt
      congr 1
    have he1 : bdryOrig ⟨M + j.val + 1, hCycLen ▸ hj1⟩ =
        cyc_p_sd[(j.val + 1) % cyc_p_sd.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) := by
      have hfin : (⟨M + j.val + 1, hCycLen ▸ hj1⟩ : Fin K) =
          ⟨M + (j.val + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin, hBO_east (j.val + 1) j.isLt (by omega)]
    rw [he0, he1]
    exact hSeg β hβ

  
  have hConj7 : ∀ s : Fin L_m,
      let m_top := 2 * M + L_p + (L_m - 1 - s.val)
      let m_bot := (2 * M + L_p + (L_m - s.val)) % cyc_D.length
      ∀ (ht : m_top < cyc_D.length) (hb : m_bot < cyc_D.length),
      ∃ (i : Fin cyc_m.length) (α₀ α₁ : ℝ),
        0 ≤ α₀ ∧ α₀ < α₁ ∧ α₁ ≤ 1 ∧
        ∀ β ∈ Set.Icc (0 : ℝ) 1,
          let α := (1 - β) * α₀ + β * α₁
          π_gl ((1 - β) • (Pi.single (cyc_D[m_bot]'hb) 1 : Fin N_D → ℝ) +
                β • (Pi.single (cyc_D[m_top]'ht) 1 : Fin N_D → ℝ)) =
            (1 - α) • (Pi.single (cyc_m[i.val]'i.isLt) 1 : Fin N₁ → ℝ) +
            α • (Pi.single (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) 1 : Fin N₁ → ℝ) ∧
          (QuotientAddGroup.mk ((1 - β) * z_m_sd s.castSucc + β * z_m_sd s.succ) : AddCircle (1 : ℝ)) =
            QuotientAddGroup.mk ((1 - α) * z_m i.castSucc + α * z_m i.succ) := by
    intro s m_top m_bot ht hb
    obtain ⟨i, α₀, α₁, h0, h01, h1, hSeg⟩ := hzm_edge s
    refine ⟨i, α₀, α₁, h0, h01, h1, fun β hβ => ?_⟩
    rw [hPi_lin2 m_bot m_top hb ht (1 - β) β]
    have hw_bot : bdryOrig ⟨m_bot, hCycLen ▸ hb⟩ = cyc_m_sd[s.val]'s.isLt := by
      have hfin : (⟨m_bot, hCycLen ▸ hb⟩ : Fin K) =
          ⟨(2 * M + L_p + (L_m - s.val)) % K, Nat.mod_lt _ hK_pos⟩ := by
        ext; dsimp only [m_bot]; rw [hCycLen]
      rw [hfin, hBO_west_bot s.val s.isLt]
    have hw_top : bdryOrig ⟨m_top, hCycLen ▸ ht⟩ =
        cyc_m_sd[(s.val + 1) % cyc_m_sd.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)) :=
      hBO_west_top s.val s.isLt (hCycLen ▸ ht)
    rw [hw_bot, hw_top]
    exact hSeg β hβ

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6, hConj7⟩


theorem cut2ea_slit_annulus_along_seam_to_disk : ∀ (N₁ : ℕ) (tris_ann : List (CombTri N₁)) (cyc_m cyc_p : List (Fin N₁))
      (z_m : Fin (cyc_m.length + 1) → ℝ) (z_p : Fin (cyc_p.length + 1) → ℝ)
      (N_sd : ℕ) (tris_sd : List (CombTri N_sd))
      (cyc_m_sd cyc_p_sd : List (Fin N_sd))
      (z_m_sd : Fin (cyc_m_sd.length + 1) → ℝ)
      (z_p_sd : Fin (cyc_p_sd.length + 1) → ℝ)
      (ι_sd : (Fin N_sd → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
      (γ_seam : List (Fin N_sd)),
      IsCut2EASeamPreparedAnnulus tris_ann cyc_m cyc_p z_m z_p
        N_sd tris_sd cyc_m_sd cyc_p_sd z_m_sd z_p_sd ι_sd γ_seam →
      ∃ (N_D : ℕ) (tris_D : List (Finset (Fin N_D))) (cyc_D : List (Fin N_D))
        (π_gl : (Fin N_D → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)),
        IsCut2EAPeriodicCombDisk tris_ann cyc_m cyc_p z_m z_p
          (γ_seam.length - 1) cyc_m_sd.length cyc_p_sd.length
          z_m_sd z_p_sd N_D tris_D cyc_D π_gl :=
by
  intro N₁ tris_ann cyc_m cyc_p z_m z_p
    N_sd tris_sd cyc_m_sd cyc_p_sd z_m_sd z_p_sd ι_sd γ_seam hPrep
  have ⟨hAnn, _hInj, _hImg, _hPre, _hSimp, _hzm_per, _hzp_per, _hzm_mono, _hzp_mono,
      _hzm_edge, _hzp_edge, hG5, hGNodup, hG0, hGM, hGEdges, hOffCut, hChordless⟩ := hPrep
  have hCut : IsCut2EASCombSeamCut N_sd tris_sd cyc_m_sd cyc_p_sd γ_seam :=
    ⟨hAnn, hG5, hGNodup, hG0, hGM, hGEdges, hOffCut, hChordless⟩
  obtain ⟨_, _, _, _, _, _, hLm3, hLp3, _⟩ := hAnn
  have hM4 : 4 ≤ γ_seam.length - 1 := by omega
  let M : ℕ := γ_seam.length - 1
  let L_m : ℕ := cyc_m_sd.length
  let L_p : ℕ := cyc_p_sd.length
  let K : ℕ := 2 * M + L_p + L_m
  let N_D : ℕ := N_sd + K
  let tris_D : List (Finset (Fin N_D)) := cut2easTrisD tris_sd cyc_m_sd cyc_p_sd γ_seam
  let cyc_D : List (Fin N_D) := cut2easCycD N_sd M L_p L_m
  let π_gl : (Fin N_D → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ) :=
    ι_sd.comp (cut2easPushOrig cyc_m_sd cyc_p_sd γ_seam)
  have hCycLen : cyc_D.length = 2 * M + L_p + L_m := by
    simp [cyc_D, cut2easCycD]
  have hSlot : IsCut2EASLinkAndSlotSpec tris_sd cyc_m_sd cyc_p_sd γ_seam :=
    cut2eas_link_walk_and_off_cut_constancy N_sd tris_sd cyc_m_sd cyc_p_sd γ_seam hCut
  have hLink : IsCut2EASSlitLinkDecomp tris_sd cyc_m_sd cyc_p_sd γ_seam :=
    cut2eas_slit_sector_link_paths_and_cycles N_sd tris_sd cyc_m_sd cyc_p_sd γ_seam hCut hSlot
  obtain ⟨hDisk, hWalk⟩ :=
    cut2eas_slit_comb_disk_and_bdry_walk N_sd tris_sd cyc_m_sd cyc_p_sd γ_seam hCut hSlot hLink
  have hGlue :=
    cut2eas_slit_gluing_map_and_south_inj N₁ tris_ann cyc_m cyc_p z_m z_p
      N_sd tris_sd cyc_m_sd cyc_p_sd z_m_sd z_p_sd ι_sd γ_seam hPrep hSlot hLink
  exact ⟨N_D, tris_D, cyc_D, π_gl, hM4, hLm3, hLp3, hCycLen, hDisk, hWalk, hGlue⟩


theorem cut2ea_para_poly_geom_and_weak_convex : ∀ (M L_m L_p : ℕ) (z_m_sd : Fin (L_m + 1) → ℝ) (zp_sh : Fin (L_p + 1) → ℝ)
      (hM : 4 ≤ M) (hLm : 3 ≤ L_m) (hLp : 3 ≤ L_p),
      z_m_sd (Fin.last L_m) = z_m_sd 0 + 1 →
      zp_sh (Fin.last L_p) = zp_sh 0 + 1 →
      (∀ s : Fin L_m, z_m_sd s.castSucc < z_m_sd s.succ) →
      (∀ j : Fin L_p, zp_sh j.castSucc < zp_sh j.succ) →
      |zp_sh 0 - z_m_sd 0| ≤ 1 / 2 →
      let Q0 := cut2eaParaPoly M L_m L_p z_m_sd zp_sh
      let S_fund := cut2eaFundSet (z_m_sd 0) (zp_sh 0)
      Q0.length = 2 * M + L_p + L_m ∧
      IsWeakConvexCCW Q0 ∧
      convexHull ℝ {q : ℝ × ℝ | q ∈ Q0} = S_fund ∧
      (∀ q₁ ∈ S_fund, ∀ q₂ ∈ S_fund, |(q₂ - q₁).1| ≤ 1 / 4 ∧ |(q₂ - q₁).2| ≤ 3 / 2) ∧
      (((1 / 8 : ℝ), zp_sh 0), ((1 / 8 : ℝ), zp_sh ⟨1, by omega⟩)) ∈ polyDirEdges Q0 :=
by
  intro M L_m L_p z_m_sd zp_sh hM hLm hLp hzm_per hzp_per hzm_mono hzp_mono hOff
  dsimp only
  let Q0 := cut2eaParaPoly M L_m L_p z_m_sd zp_sh
  let S_fund := cut2eaFundSet (z_m_sd 0) (zp_sh 0)
  change Q0.length = 2 * M + L_p + L_m ∧
    IsWeakConvexCCW Q0 ∧
    convexHull ℝ {q : ℝ × ℝ | q ∈ Q0} = S_fund ∧
    (∀ q₁ ∈ S_fund, ∀ q₂ ∈ S_fund, |(q₂ - q₁).1| ≤ 1 / 4 ∧ |(q₂ - q₁).2| ≤ 3 / 2) ∧
    (((1 / 8 : ℝ), zp_sh 0), ((1 / 8 : ℝ), zp_sh ⟨1, by omega⟩)) ∈ polyDirEdges Q0

  
  have hzm_strict : StrictMono z_m_sd := Fin.strictMono_iff_lt_succ.mpr hzm_mono
  have hzp_strict : StrictMono zp_sh := Fin.strictMono_iff_lt_succ.mpr hzp_mono
  have hzm_wk : Monotone z_m_sd := hzm_strict.monotone
  have hzp_wk : Monotone zp_sh := hzp_strict.monotone
  have hzm_lt : ∀ (a b : ℕ) (ha : a < L_m + 1) (hb : b < L_m + 1),
      a < b → z_m_sd ⟨a, ha⟩ < z_m_sd ⟨b, hb⟩ :=
    fun _ _ ha hb hab => hzm_strict (show (⟨_, ha⟩ : Fin (L_m + 1)) < ⟨_, hb⟩ from hab)
  have hzm_le : ∀ (a b : ℕ) (ha : a < L_m + 1) (hb : b < L_m + 1),
      a ≤ b → z_m_sd ⟨a, ha⟩ ≤ z_m_sd ⟨b, hb⟩ :=
    fun _ _ ha hb hab => hzm_wk (show (⟨_, ha⟩ : Fin (L_m + 1)) ≤ ⟨_, hb⟩ from hab)
  have hzp_lt : ∀ (a b : ℕ) (ha : a < L_p + 1) (hb : b < L_p + 1),
      a < b → zp_sh ⟨a, ha⟩ < zp_sh ⟨b, hb⟩ :=
    fun _ _ ha hb hab => hzp_strict (show (⟨_, ha⟩ : Fin (L_p + 1)) < ⟨_, hb⟩ from hab)
  have hzp_le : ∀ (a b : ℕ) (ha : a < L_p + 1) (hb : b < L_p + 1),
      a ≤ b → zp_sh ⟨a, ha⟩ ≤ zp_sh ⟨b, hb⟩ :=
    fun _ _ ha hb hab => hzp_wk (show (⟨_, ha⟩ : Fin (L_p + 1)) ≤ ⟨_, hb⟩ from hab)

  have hM_pos_nat : 0 < M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have h4M_pos : (0 : ℝ) < 4 * (M : ℝ) := by positivity
  have hInv4M_pos : (0 : ℝ) < 1 / (4 * (M : ℝ)) := by positivity

  let zm0 : ℝ := z_m_sd 0
  let zp0 : ℝ := zp_sh 0
  let ell : ℝ → ℝ := cut2eaSeamLine zm0 zp0
  let x_S : ℕ → ℝ := fun r => -(1 / 8 : ℝ) + (r : ℝ) / (4 * (M : ℝ))
  let x_N : ℕ → ℝ := fun r => (1 / 8 : ℝ) - (r : ℝ) / (4 * (M : ℝ))

  have hell_west : ell (-(1 / 8 : ℝ)) = zm0 := by
    dsimp [ell, cut2eaSeamLine]; ring
  have hell_east : ell (1 / 8 : ℝ) = zp0 := by
    dsimp [ell, cut2eaSeamLine]; ring
  have hell_zero : ell 0 = (zm0 + zp0) / 2 := by
    dsimp [ell, cut2eaSeamLine]; ring
  have hell_center : ∀ x₀ : ℝ, ell x₀ = (zm0 + zp0) / 2 + 4 * x₀ * (zp0 - zm0) := by
    intro x₀; dsimp [ell, cut2eaSeamLine]; ring
  have hell_aff : ∀ {u v a b : ℝ}, u + v = 1 → u * ell a + v * ell b = ell (u * a + v * b) := by
    intro u v a b huv
    have hv : v = 1 - u := by linarith
    subst hv
    dsimp [ell, cut2eaSeamLine]
    ring

  have hxS_0 : x_S 0 = -(1 / 8 : ℝ) := by dsimp [x_S]; norm_num
  have hxS_M : x_S M = (1 / 8 : ℝ) := by dsimp [x_S]; field_simp [hM_ne]; ring
  have hxN_0 : x_N 0 = (1 / 8 : ℝ) := by dsimp [x_N]; norm_num
  have hxN_M : x_N M = -(1 / 8 : ℝ) := by dsimp [x_N]; field_simp [hM_ne]; ring
  have hxS_lt : ∀ {a b : ℕ}, a < b → x_S a < x_S b := by
    intro a b hab
    dsimp [x_S]
    have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    linarith [div_lt_div_of_pos_right hlt h4M_pos]
  have hxS_le : ∀ {a b : ℕ}, a ≤ b → x_S a ≤ x_S b := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hxS_lt hlt)
  have hxN_lt : ∀ {a b : ℕ}, a < b → x_N b < x_N a := by
    intro a b hab
    dsimp [x_N]
    have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    linarith [div_lt_div_of_pos_right hlt h4M_pos]
  have hxN_le : ∀ {a b : ℕ}, a ≤ b → x_N b ≤ x_N a := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hxN_lt hlt)
  have hxS_in : ∀ {r : ℕ}, r ≤ M → -(1 / 8 : ℝ) ≤ x_S r ∧ x_S r ≤ 1 / 8 :=
    fun hr => ⟨by rw [← hxS_0]; exact hxS_le (Nat.zero_le _), by rw [← hxS_M]; exact hxS_le hr⟩
  have hxN_in : ∀ {r : ℕ}, r ≤ M → -(1 / 8 : ℝ) ≤ x_N r ∧ x_N r ≤ 1 / 8 :=
    fun hr => ⟨by rw [← hxN_M]; exact hxN_le hr, by rw [← hxN_0]; exact hxN_le (Nat.zero_le _)⟩

  
  let S_list : List (ℝ × ℝ) := (List.range M).map (fun r : ℕ =>
    let x₀ : ℝ := -(1 / 8 : ℝ) + (r : ℝ) / (4 * (M : ℝ))
    (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀))
  let E_list : List (ℝ × ℝ) := (List.finRange L_p).map (fun j : Fin L_p =>
    ((1 / 8 : ℝ), zp_sh j.castSucc))
  let N_list : List (ℝ × ℝ) := (List.range M).map (fun r : ℕ =>
    let x₀ : ℝ := (1 / 8 : ℝ) - (r : ℝ) / (4 * (M : ℝ))
    (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀ + 1))
  let W_list : List (ℝ × ℝ) := (List.finRange L_m).map (fun s : Fin L_m =>
    (-(1 / 8 : ℝ), z_m_sd ⟨L_m - s.val, by omega⟩))

  have hQ0_eq : Q0 = ((S_list ++ E_list) ++ N_list) ++ W_list := rfl
  have hS_len : S_list.length = M := by simp [S_list]
  have hE_len : E_list.length = L_p := by simp [E_list]
  have hN_len : N_list.length = M := by simp [N_list]
  have hW_len : W_list.length = L_m := by simp [W_list]
  have hSE_len : (S_list ++ E_list).length = M + L_p := by simp [hS_len, hE_len]
  have hSEN_len : ((S_list ++ E_list) ++ N_list).length = 2 * M + L_p := by
    rw [List.length_append, hSE_len, hN_len]; omega
  have hLen : Q0.length = 2 * M + L_p + L_m := by
    rw [hQ0_eq, List.length_append, hSEN_len, hW_len]
  have hQ0_pos : 0 < Q0.length := by omega
  have hIdxQ : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < Q0.length) (h₂ : k₂ < Q0.length),
      k₁ = k₂ → Q0[k₁]'h₁ = Q0[k₂]'h₂ := by
    rintro _ _ _ _ rfl; rfl

  have hVert_S : ∀ (i : ℕ) (hi : i < Q0.length), i < M →
      Q0[i]'hi = (x_S i, ell (x_S i)) := by
    intro i hi hiM
    have h1 : i < ((S_list ++ E_list) ++ N_list).length := by rw [hSEN_len]; omega
    have h2 : i < (S_list ++ E_list).length := by rw [hSE_len]; omega
    have h3 : i < S_list.length := by rw [hS_len]; exact hiM
    have hEq : Q0[i]'hi = (((S_list ++ E_list) ++ N_list) ++ W_list)[i]'(hQ0_eq ▸ hi) := rfl
    rw [hEq, List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_append_left h3]
    simp [S_list, x_S, ell, zm0, zp0]

  have hVert_E : ∀ (i : ℕ) (hi : i < Q0.length) (_hlo : M ≤ i) (_hhi : i < M + L_p),
      Q0[i]'hi = ((1 / 8 : ℝ), zp_sh ⟨i - M, by omega⟩) := by
    intro i hi hlo hhi
    have h1 : i < ((S_list ++ E_list) ++ N_list).length := by rw [hSEN_len]; omega
    have h2 : i < (S_list ++ E_list).length := by rw [hSE_len]; exact hhi
    have h3 : S_list.length ≤ i := by rw [hS_len]; exact hlo
    have hEq : Q0[i]'hi = (((S_list ++ E_list) ++ N_list) ++ W_list)[i]'(hQ0_eq ▸ hi) := rfl
    rw [hEq, List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_append_right h3]
    simp only [E_list, List.getElem_map, List.getElem_finRange, Prod.mk.injEq, true_and]
    exact congrArg zp_sh (Fin.ext (by simp [hS_len]))

  have hVert_N : ∀ (i : ℕ) (hi : i < Q0.length), M + L_p ≤ i → i < 2 * M + L_p →
      Q0[i]'hi = (x_N (i - (M + L_p)), ell (x_N (i - (M + L_p))) + 1) := by
    intro i hi hlo hhi
    have h1 : i < ((S_list ++ E_list) ++ N_list).length := by rw [hSEN_len]; exact hhi
    have h2 : (S_list ++ E_list).length ≤ i := by rw [hSE_len]; exact hlo
    have hEq : Q0[i]'hi = (((S_list ++ E_list) ++ N_list) ++ W_list)[i]'(hQ0_eq ▸ hi) := rfl
    rw [hEq, List.getElem_append_left h1, List.getElem_append_right h2]
    simp only [N_list, List.getElem_map, List.getElem_range, hSE_len]
    rfl

  have hVert_W : ∀ (i : ℕ) (hi : i < Q0.length) (_hlo : 2 * M + L_p ≤ i),
      Q0[i]'hi = (-(1 / 8 : ℝ), z_m_sd ⟨L_m - (i - (2 * M + L_p)), by omega⟩) := by
    intro i hi hlo
    have h1 : ((S_list ++ E_list) ++ N_list).length ≤ i := by rw [hSEN_len]; exact hlo
    have hEq : Q0[i]'hi = (((S_list ++ E_list) ++ N_list) ++ W_list)[i]'(hQ0_eq ▸ hi) := rfl
    rw [hEq, List.getElem_append_right h1]
    simp only [W_list, List.getElem_map, List.getElem_finRange, Prod.mk.injEq, true_and]
    exact congrArg z_m_sd (Fin.ext (by simp [hS_len, hE_len, hN_len]; omega))

  have hNext_S : ∀ (i : ℕ) (hn : (i + 1) % Q0.length < Q0.length), i < M →
      Q0[(i + 1) % Q0.length]'hn = (x_S (i + 1), ell (x_S (i + 1))) := by
    intro i hn hiM
    have hmod : (i + 1) % Q0.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hi1 : i + 1 < Q0.length := by omega
    rw [hIdxQ _ _ hn hi1 hmod]
    by_cases hlt : i + 1 < M
    · exact hVert_S (i + 1) hi1 hlt
    · have heq : i + 1 = M := by omega
      rw [hIdxQ _ _ hi1 (by omega) heq, hVert_E M (by omega) le_rfl (by omega), heq, hxS_M, hell_east]
      have h0 : (⟨M - M, by omega⟩ : Fin (L_p + 1)) = 0 := Fin.ext (by simp)
      rw [h0]

  have hNext_E : ∀ (i : ℕ) (hn : (i + 1) % Q0.length < Q0.length)
      (_hlo : M ≤ i) (_hhi : i < M + L_p),
      Q0[(i + 1) % Q0.length]'hn = ((1 / 8 : ℝ), zp_sh ⟨i - M + 1, by omega⟩) := by
    intro i hn hlo hhi
    have hmod : (i + 1) % Q0.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hi1 : i + 1 < Q0.length := by omega
    rw [hIdxQ _ _ hn hi1 hmod]
    by_cases hlt : i + 1 < M + L_p
    · rw [hVert_E (i + 1) hi1 (by omega) hlt]
      exact congrArg ((1 / 8 : ℝ), ·) (congrArg zp_sh (Fin.ext (by dsimp; omega)))
    · have heq : i + 1 = M + L_p := by omega
      rw [hIdxQ _ _ hi1 (by omega) heq, hVert_N (M + L_p) (by omega) le_rfl (by omega)]
      simp only [Nat.sub_self, hxN_0, hell_east, Prod.mk.injEq, true_and]
      have hlast : (⟨i - M + 1, by omega⟩ : Fin (L_p + 1)) = Fin.last L_p := Fin.ext (by dsimp [Fin.last]; omega)
      rw [hlast, hzp_per]

  have hNext_N : ∀ (i : ℕ) (hn : (i + 1) % Q0.length < Q0.length), M + L_p ≤ i → i < 2 * M + L_p →
      Q0[(i + 1) % Q0.length]'hn =
        (x_N (i - (M + L_p) + 1), ell (x_N (i - (M + L_p) + 1)) + 1) := by
    intro i hn hlo hhi
    have hmod : (i + 1) % Q0.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hi1 : i + 1 < Q0.length := by omega
    rw [hIdxQ _ _ hn hi1 hmod]
    by_cases hlt : i + 1 < 2 * M + L_p
    · rw [hVert_N (i + 1) hi1 (by omega) hlt]
      have hsub : i + 1 - (M + L_p) = i - (M + L_p) + 1 := by omega
      rw [hsub]
    · have heq : i + 1 = 2 * M + L_p := by omega
      have hsub : i - (M + L_p) + 1 = M := by omega
      rw [hIdxQ _ _ hi1 (by omega) heq, hVert_W (2 * M + L_p) (by omega) le_rfl, hsub, hxN_M, hell_west]
      simp only [Prod.mk.injEq, true_and]
      have hlast : (⟨L_m - (2 * M + L_p - (2 * M + L_p)), by omega⟩ : Fin (L_m + 1)) =
          Fin.last L_m := Fin.ext (by dsimp [Fin.last]; omega)
      rw [hlast, hzm_per]

  have hNext_W : ∀ (i : ℕ) (hi : i < Q0.length) (hn : (i + 1) % Q0.length < Q0.length),
      2 * M + L_p ≤ i →
      Q0[(i + 1) % Q0.length]'hn =
        (-(1 / 8 : ℝ), z_m_sd ⟨L_m - 1 - (i - (2 * M + L_p)), by omega⟩) := by
    intro i hi hn hlo
    by_cases hlt : i + 1 < Q0.length
    · have hmod : (i + 1) % Q0.length = i + 1 := Nat.mod_eq_of_lt hlt
      rw [hIdxQ _ _ hn hlt hmod, hVert_W (i + 1) hlt (by omega)]
      exact congrArg (-(1 / 8 : ℝ), ·) (congrArg z_m_sd (Fin.ext (by dsimp; omega)))
    · have heq : i + 1 = Q0.length := by omega
      have hmod : (i + 1) % Q0.length = 0 := by rw [heq, Nat.mod_self]
      rw [hIdxQ _ _ hn hQ0_pos hmod, hVert_S 0 hQ0_pos hM_pos_nat, hxS_0, hell_west]
      simp only [Prod.mk.injEq, true_and]
      have h0 : (⟨L_m - 1 - (i - (2 * M + L_p)), by omega⟩ : Fin (L_m + 1)) = 0 :=
        Fin.ext (by simp; omega)
      rw [h0]

  
  have hEastEdge : (((1 / 8 : ℝ), zp_sh 0), ((1 / 8 : ℝ), zp_sh ⟨1, by omega⟩)) ∈ polyDirEdges Q0 := by
    unfold polyDirEdges
    rw [List.mem_map]
    let i_E0 : Fin Q0.length := ⟨M, by omega⟩
    refine ⟨i_E0, List.mem_finRange i_E0, ?_⟩
    have h1 := hVert_E M i_E0.isLt le_rfl (by omega)
    have h2 := hNext_E M (Nat.mod_lt (M + 1) hQ0_pos) le_rfl (by omega)
    dsimp only [i_E0]
    rw [h1, h2]
    have hf0 : (⟨M - M, by omega⟩ : Fin (L_p + 1)) = 0 := Fin.ext (by simp)
    have hf1 : (⟨M - M + 1, by omega⟩ : Fin (L_p + 1)) = ⟨1, by omega⟩ := Fin.ext (by simp)
    rw [hf0, hf1]

  
  have hInterval : ∀ {u v a b : ℝ}, 0 ≤ u → 0 ≤ v → u + v = 1 → a ≤ b →
      a ≤ u * a + v * b ∧ u * a + v * b ≤ b := by
    intro u v a b hu hv huv hab
    constructor
    · calc a = (u + v) * a := by rw [huv, one_mul]
        _ = u * a + v * a := by ring
        _ ≤ u * a + v * b := add_le_add le_rfl (mul_le_mul_of_nonneg_left hab hv)
    · calc u * a + v * b
        ≤ u * b + v * b := add_le_add (mul_le_mul_of_nonneg_left hab hu) le_rfl
        _ = (u + v) * b := by ring
        _ = b := by rw [huv, one_mul]

  let segOf : (k : ℕ) → k < Q0.length → Set (ℝ × ℝ) := fun k hk =>
    segment ℝ (Q0[k]'hk) (Q0[(k + 1) % Q0.length]'(Nat.mod_lt _ hQ0_pos))
  have hSegEq : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < Q0.length) (h₂ : k₂ < Q0.length),
      k₁ = k₂ → segOf k₁ h₁ = segOf k₂ h₂ := by
    rintro _ _ _ _ rfl; rfl

  have hSeg_S : ∀ (k : ℕ) (hk : k < Q0.length), k < M → ∀ {p : ℝ × ℝ},
      p ∈ segOf k hk → x_S k ≤ p.1 ∧ p.1 ≤ x_S (k + 1) ∧ p.2 = ell p.1 := by
    intro k hk hkM p hp
    dsimp only [segOf] at hp
    rw [hVert_S k hk hkM, hNext_S k _ hkM] at hp
    rcases hp with ⟨u, v, hu, hv, huv, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h1 := hInterval hu hv huv (hxS_le (Nat.le_succ k))
    exact ⟨h1.1, h1.2, hell_aff huv⟩

  have hSeg_E : ∀ (k : ℕ) (hk : k < Q0.length) (_hlo : M ≤ k) (_hhi : k < M + L_p), ∀ {p : ℝ × ℝ},
      p ∈ segOf k hk →
      p.1 = (1 / 8 : ℝ) ∧
      zp_sh ⟨k - M, by omega⟩ ≤ p.2 ∧ p.2 ≤ zp_sh ⟨k - M + 1, by omega⟩ := by
    intro k hk hlo hhi p hp
    dsimp only [segOf] at hp
    rw [hVert_E k hk hlo hhi, hNext_E k _ hlo hhi] at hp
    rcases hp with ⟨u, v, hu, hv, huv, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h2 := hInterval hu hv huv (hzp_le (k - M) (k - M + 1) (by omega) (by omega) (Nat.le_succ _))
    exact ⟨by linear_combination (1 / 8 : ℝ) * huv, h2.1, h2.2⟩

  have hSeg_N : ∀ (k : ℕ) (hk : k < Q0.length), M + L_p ≤ k → k < 2 * M + L_p → ∀ {p : ℝ × ℝ},
      p ∈ segOf k hk →
      x_N (k - (M + L_p) + 1) ≤ p.1 ∧ p.1 ≤ x_N (k - (M + L_p)) ∧ p.2 = ell p.1 + 1 := by
    intro k hk hlo hhi p hp
    dsimp only [segOf] at hp
    rw [hVert_N k hk hlo hhi, hNext_N k _ hlo hhi] at hp
    rcases hp with ⟨u, v, hu, hv, huv, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h1 := hInterval hv hu (by linarith) (hxN_le (Nat.le_succ (k - (M + L_p))))
    refine ⟨by linarith [h1.1], by linarith [h1.2], ?_⟩
    calc u * (ell (x_N (k - (M + L_p))) + 1) + v * (ell (x_N (k - (M + L_p) + 1)) + 1)
        = (u * ell (x_N (k - (M + L_p))) + v * ell (x_N (k - (M + L_p) + 1))) + (u + v) := by ring
      _ = ell (u * x_N (k - (M + L_p)) + v * x_N (k - (M + L_p) + 1)) + 1 := by
          rw [hell_aff huv, huv]

  have hSeg_W : ∀ (k : ℕ) (hk : k < Q0.length), 2 * M + L_p ≤ k → ∀ {p : ℝ × ℝ},
      p ∈ segOf k hk →
      p.1 = -(1 / 8 : ℝ) ∧
      z_m_sd ⟨L_m - 1 - (k - (2 * M + L_p)), by omega⟩ ≤ p.2 ∧
      p.2 ≤ z_m_sd ⟨L_m - (k - (2 * M + L_p)), by omega⟩ := by
    intro k hk hlo p hp
    dsimp only [segOf] at hp
    rw [hVert_W k hk hlo, hNext_W k hk _ hlo] at hp
    rcases hp with ⟨u, v, hu, hv, huv, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hle_z := hzm_le (L_m - 1 - (k - (2 * M + L_p))) (L_m - (k - (2 * M + L_p)))
      (by omega) (by omega) (by omega)
    have h2 := hInterval hv hu (by linarith) hle_z
    exact ⟨by linear_combination (-(1 / 8 : ℝ)) * huv, by linarith [h2.1], by linarith [h2.2]⟩

  have hDisjLt : ∀ (a b : ℕ) (ha : a < Q0.length) (hb : b < Q0.length),
      a < b →
      (a + 1) % Q0.length ≠ b →
      (b + 1) % Q0.length ≠ a →
      Disjoint (segOf a ha) (segOf b hb) := by
    intro a b ha hb hab hne_ab hne_ba
    have ha1_mod : (a + 1) % Q0.length = a + 1 := Nat.mod_eq_of_lt (by omega)
    have ha2_le_b : a + 2 ≤ b := by omega
    have hnot_wrap : ¬ (a = 0 ∧ b + 1 = Q0.length) := by
      rintro ⟨rfl, hbL⟩
      apply hne_ba
      rw [hbL, Nat.mod_self]
    rw [Set.disjoint_left]
    intro p hpa hpb
    by_cases haS : a < M
    · obtain ⟨hxa_lo, hxa_hi, hya⟩ := hSeg_S a ha haS hpa
      by_cases hbS : b < M
      · obtain ⟨hxb_lo, _, _⟩ := hSeg_S b hb hbS hpb
        linarith [hxS_lt (show a + 1 < b by omega)]
      · by_cases hbE : b < M + L_p
        · obtain ⟨hxb, hyb_lo, _⟩ := hSeg_E b hb (by omega) hbE hpb
          by_cases haM : a + 1 < M
          · have hlt := hxS_lt haM
            rw [hxS_M] at hlt
            linarith
          · have ha_eq : a + 1 = M := by omega
            have hlt := hzp_lt 0 (b - M) (by omega) (by omega) (by omega)
            have h0 : zp_sh ⟨0, by omega⟩ = zp0 := rfl
            rw [hxb, hell_east] at hya
            linarith
        · by_cases hbN : b < 2 * M + L_p
          · obtain ⟨_, _, hyb⟩ := hSeg_N b hb (by omega) hbN hpb
            linarith
          · obtain ⟨hxb, hyb_lo, _⟩ := hSeg_W b hb (by omega) hpb
            by_cases ha0 : 0 < a
            · have hlt := hxS_lt ha0
              rw [hxS_0] at hlt
              linarith
            · have ha_zero : a = 0 := by omega
              have hb_lt : b + 1 < Q0.length := by omega
              have hlt := hzm_lt 0 (L_m - 1 - (b - (2 * M + L_p))) (by omega) (by omega) (by omega)
              have h0 : z_m_sd ⟨0, by omega⟩ = zm0 := rfl
              rw [hxb, hell_west] at hya
              linarith
    · by_cases haE : a < M + L_p
      · obtain ⟨hxa, _, hya_hi⟩ := hSeg_E a ha (by omega) haE hpa
        by_cases hbE : b < M + L_p
        · obtain ⟨_, hyb_lo, _⟩ := hSeg_E b hb (by omega) hbE hpb
          linarith [hzp_lt (a - M + 1) (b - M) (by omega) (by omega) (by omega)]
        · by_cases hbN : b < 2 * M + L_p
          · obtain ⟨_, hxb_hi, hyb⟩ := hSeg_N b hb (by omega) hbN hpb
            by_cases ha_end : a + 1 < M + L_p
            · have hlt := hzp_lt (a - M + 1) L_p (by omega) (by omega) (by omega)
              have hlast : zp_sh ⟨L_p, by omega⟩ = zp0 + 1 := hzp_per
              rw [hxa, hell_east] at hyb
              linarith
            · have hlt := hxN_lt (show 0 < b - (M + L_p) by omega)
              rw [hxN_0] at hlt
              linarith
          · obtain ⟨hxb, _, _⟩ := hSeg_W b hb (by omega) hpb
            linarith
      · by_cases haN : a < 2 * M + L_p
        · obtain ⟨hxa_lo, _, hya⟩ := hSeg_N a ha (by omega) haN hpa
          by_cases hbN : b < 2 * M + L_p
          · obtain ⟨_, hxb_hi, _⟩ := hSeg_N b hb (by omega) hbN hpb
            linarith [hxN_lt (show a - (M + L_p) + 1 < b - (M + L_p) by omega)]
          · obtain ⟨hxb, _, hyb_hi⟩ := hSeg_W b hb (by omega) hpb
            by_cases ha_end : a + 1 < 2 * M + L_p
            · have hlt := hxN_lt (show a - (M + L_p) + 1 < M by omega)
              rw [hxN_M] at hlt
              linarith
            · have hlt := hzm_lt (L_m - (b - (2 * M + L_p))) L_m (by omega) (by omega) (by omega)
              have hlast : z_m_sd ⟨L_m, by omega⟩ = zm0 + 1 := hzm_per
              rw [hxb, hell_west] at hya
              linarith
        · obtain ⟨_, hya_lo, _⟩ := hSeg_W a ha (by omega) hpa
          obtain ⟨_, _, hyb_hi⟩ := hSeg_W b hb (by omega) hpb
          linarith [hzm_lt (L_m - (b - (2 * M + L_p))) (L_m - 1 - (a - (2 * M + L_p)))
            (by omega) (by omega) (by omega)]

  have hSimple : IsSimplePoly2D Q0 := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i
      have hi := i.isLt
      have hn : (i.val + 1) % Q0.length < Q0.length := Nat.mod_lt _ hQ0_pos
      by_cases hS : i.val < M
      · rw [hVert_S i.val hi hS, hNext_S i.val hn hS]
        intro hEq
        exact ne_of_lt (hxS_lt (Nat.lt_succ_self i.val)) (congrArg Prod.fst hEq)
      · by_cases hE : i.val < M + L_p
        · rw [hVert_E i.val hi (by omega) hE, hNext_E i.val hn (by omega) hE]
          intro hEq
          exact ne_of_lt (hzp_lt (i.val - M) (i.val - M + 1) (by omega) (by omega) (Nat.lt_succ_self _))
            (congrArg Prod.snd hEq)
        · by_cases hN : i.val < 2 * M + L_p
          · rw [hVert_N i.val hi (by omega) hN, hNext_N i.val hn (by omega) hN]
            intro hEq
            exact ne_of_gt (hxN_lt (Nat.lt_succ_self (i.val - (M + L_p)))) (congrArg Prod.fst hEq)
          · rw [hVert_W i.val hi (by omega), hNext_W i.val hi hn (by omega)]
            intro hEq
            exact ne_of_gt (hzm_lt (L_m - 1 - (i.val - (2 * M + L_p))) (L_m - (i.val - (2 * M + L_p)))
              (by omega) (by omega) (by omega)) (congrArg Prod.snd hEq)
    · intro i p hp
      have hi := i.isLt
      let j : ℕ := (i.val + 1) % Q0.length
      have hj : j < Q0.length := Nat.mod_lt _ hQ0_pos
      have hj_next : (j + 1) % Q0.length = (i.val + 2) % Q0.length := by
        dsimp only [j]; rw [Nat.mod_add_mod]
      have hseg2 : segment ℝ (Q0[j]'hj) (Q0[(i.val + 2) % Q0.length]'(Nat.mod_lt _ hQ0_pos)) =
          segOf j hj := by
        dsimp only [segOf]
        rw [hIdxQ _ _ (Nat.mod_lt _ hQ0_pos) (Nat.mod_lt _ hQ0_pos) hj_next]
      rcases hp with ⟨hpa, hpb⟩
      rw [hseg2] at hpb
      change p ∈ segOf i.val hi at hpa
      rw [Set.mem_singleton_iff]
      change p = Q0[j]'hj
      by_cases hlt_len : i.val + 1 < Q0.length
      · have hj_eq : j = i.val + 1 := Nat.mod_eq_of_lt hlt_len
        have hpb' : p ∈ segOf (i.val + 1) hlt_len := by
          rwa [← hSegEq j (i.val + 1) hj hlt_len hj_eq]
        rw [hIdxQ _ _ hj hlt_len hj_eq]
        by_cases hiS : i.val < M
        · obtain ⟨_, hxa_hi, hya⟩ := hSeg_S i.val hi hiS hpa
          by_cases hi1S : i.val + 1 < M
          · obtain ⟨hxb_lo, _, _⟩ := hSeg_S (i.val + 1) hlt_len hi1S hpb'
            have hx : p.1 = x_S (i.val + 1) := le_antisymm hxa_hi hxb_lo
            rw [hVert_S (i.val + 1) hlt_len hi1S]
            exact Prod.ext hx (by rw [hya, hx])
          · have heq : i.val + 1 = M := by omega
            obtain ⟨hxb, _, _⟩ := hSeg_E (i.val + 1) hlt_len (by omega) (by omega) hpb'
            rw [hVert_E (i.val + 1) hlt_len (by omega) (by omega)]
            have h0 : zp_sh ⟨i.val + 1 - M, by omega⟩ = zp0 :=
              congrArg zp_sh (Fin.ext (by simp [heq]))
            rw [h0]
            exact Prod.ext hxb (by rw [hya, hxb, hell_east])
        · by_cases hiE : i.val < M + L_p
          · obtain ⟨hxa, _, hya_hi⟩ := hSeg_E i.val hi (by omega) hiE hpa
            by_cases hi1E : i.val + 1 < M + L_p
            · obtain ⟨_, hyb_lo, _⟩ := hSeg_E (i.val + 1) hlt_len (by omega) hi1E hpb'
              have hidx : zp_sh ⟨i.val + 1 - M, by omega⟩ = zp_sh ⟨i.val - M + 1, by omega⟩ :=
                congrArg zp_sh (Fin.ext (by dsimp; omega))
              rw [hVert_E (i.val + 1) hlt_len (by omega) hi1E, hidx]
              rw [hidx] at hyb_lo
              exact Prod.ext hxa (le_antisymm hya_hi hyb_lo)
            · have heq : i.val + 1 = M + L_p := by omega
              obtain ⟨_, _, hyb⟩ := hSeg_N (i.val + 1) hlt_len (by omega) (by omega) hpb'
              rw [hVert_N (i.val + 1) hlt_len (by omega) (by omega)]
              have hsub : i.val + 1 - (M + L_p) = 0 := by omega
              rw [hsub, hxN_0, hell_east]
              exact Prod.ext hxa (by rw [hyb, hxa, hell_east])
          · by_cases hiN : i.val < 2 * M + L_p
            · obtain ⟨hxa_lo, _, hya⟩ := hSeg_N i.val hi (by omega) hiN hpa
              by_cases hi1N : i.val + 1 < 2 * M + L_p
              · obtain ⟨_, hxb_hi, _⟩ := hSeg_N (i.val + 1) hlt_len (by omega) hi1N hpb'
                have hsub : i.val + 1 - (M + L_p) = i.val - (M + L_p) + 1 := by omega
                rw [hVert_N (i.val + 1) hlt_len (by omega) hi1N, hsub]
                rw [hsub] at hxb_hi
                have hx : p.1 = x_N (i.val - (M + L_p) + 1) := le_antisymm hxb_hi hxa_lo
                exact Prod.ext hx (by rw [hya, hx])
              · have heq : i.val + 1 = 2 * M + L_p := by omega
                obtain ⟨hxb, _, _⟩ := hSeg_W (i.val + 1) hlt_len (by omega) hpb'
                rw [hVert_W (i.val + 1) hlt_len (by omega)]
                have hlast : z_m_sd ⟨L_m - (i.val + 1 - (2 * M + L_p)), by omega⟩ = zm0 + 1 := by
                  have hf : (⟨L_m - (i.val + 1 - (2 * M + L_p)), by omega⟩ : Fin (L_m + 1)) =
                      Fin.last L_m := Fin.ext (by dsimp [Fin.last]; omega)
                  rw [hf, hzm_per]
                rw [hlast]
                exact Prod.ext hxb (by rw [hya, hxb, hell_west])
            · obtain ⟨hxa, hya_lo, _⟩ := hSeg_W i.val hi (by omega) hpa
              obtain ⟨_, _, hyb_hi⟩ := hSeg_W (i.val + 1) hlt_len (by omega) hpb'
              have hidx : z_m_sd ⟨L_m - (i.val + 1 - (2 * M + L_p)), by omega⟩ =
                  z_m_sd ⟨L_m - 1 - (i.val - (2 * M + L_p)), by omega⟩ :=
                congrArg z_m_sd (Fin.ext (by dsimp; omega))
              rw [hVert_W (i.val + 1) hlt_len (by omega), hidx]
              rw [hidx] at hyb_hi
              exact Prod.ext hxa (le_antisymm hyb_hi hya_lo)
      · have heq : i.val + 1 = Q0.length := by omega
        have hj0 : j = 0 := by dsimp only [j]; rw [heq, Nat.mod_self]
        have hpb0 : p ∈ segOf 0 hQ0_pos := by rwa [← hSegEq j 0 hj hQ0_pos hj0]
        obtain ⟨hxa, _, _⟩ := hSeg_W i.val hi (by omega) hpa
        obtain ⟨_, _, hyb⟩ := hSeg_S 0 hQ0_pos hM_pos_nat hpb0
        rw [hIdxQ _ _ hj hQ0_pos hj0, hVert_S 0 hQ0_pos hM_pos_nat, hxS_0, hell_west]
        exact Prod.ext hxa (by rw [hyb, hxa, hell_west])
    · intro i j hne hne_ij hne_ji
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hDisjLt i.val j.val i.isLt j.isLt hlt hne_ij hne_ji
      · exact (hDisjLt j.val i.val j.isLt i.isLt hgt hne_ji hne_ij).symm

  
  have hConvFund : Convex ℝ S_fund := by
    rintro p ⟨hp1a, hp1b, hp2a, hp2b⟩ q ⟨hq1a, hq1b, hq2a, hq2b⟩ a b ha hb hab
    simp only [S_fund, cut2eaFundSet, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hlin : cut2eaSeamLine (z_m_sd 0) (zp_sh 0) (a * p.1 + b * q.1) =
        a * ell p.1 + b * ell q.1 := (hell_aff hab).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc -(1 / 8 : ℝ) = (a + b) * (-(1 / 8 : ℝ)) := by rw [hab, one_mul]
        _ = a * (-(1 / 8 : ℝ)) + b * (-(1 / 8 : ℝ)) := by ring
        _ ≤ a * p.1 + b * q.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hp1a ha) (mul_le_mul_of_nonneg_left hq1a hb)
    · calc a * p.1 + b * q.1
        ≤ a * (1 / 8 : ℝ) + b * (1 / 8 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hp1b ha) (mul_le_mul_of_nonneg_left hq1b hb)
        _ = (a + b) * (1 / 8 : ℝ) := by ring
        _ = 1 / 8 := by rw [hab, one_mul]
    · rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left hp2a ha) (mul_le_mul_of_nonneg_left hq2a hb)
    · rw [hlin]
      calc a * p.2 + b * q.2
        ≤ a * (ell p.1 + 1) + b * (ell q.1 + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hp2b ha) (mul_le_mul_of_nonneg_left hq2b hb)
        _ = a * ell p.1 + b * ell q.1 + (a + b) := by ring
        _ = a * ell p.1 + b * ell q.1 + 1 := by rw [hab]

  have hVertsInFund : {q : ℝ × ℝ | q ∈ Q0} ⊆ S_fund := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    dsimp only [S_fund, cut2eaFundSet, Set.mem_setOf_eq]
    by_cases hS : i < M
    · rw [hVert_S i hi hS]
      have hx := hxS_in (by omega : i ≤ M)
      exact ⟨hx.1, hx.2, le_rfl, by dsimp only; linarith⟩
    · by_cases hE : i < M + L_p
      · rw [hVert_E i hi (by omega) hE]
        have hlo := hzp_le 0 (i - M) (by omega) (by omega) (Nat.zero_le _)
        have hhi := hzp_le (i - M) L_p (by omega) (by omega) (by omega)
        have hlast : zp_sh ⟨L_p, by omega⟩ = zp0 + 1 := hzp_per
        have heast_val : cut2eaSeamLine (z_m_sd 0) (zp_sh 0) (1 / 8) = zp0 := hell_east
        exact ⟨by norm_num, by norm_num, by dsimp only; rw [heast_val]; exact hlo,
          by dsimp only; rw [heast_val]; linarith⟩
      · by_cases hN : i < 2 * M + L_p
        · rw [hVert_N i hi (by omega) hN]
          have hx := hxN_in (by omega : i - (M + L_p) ≤ M)
          exact ⟨hx.1, hx.2, by dsimp only; linarith, le_rfl⟩
        · rw [hVert_W i hi (by omega)]
          have hlo := hzm_le 0 (L_m - (i - (2 * M + L_p))) (by omega) (by omega) (Nat.zero_le _)
          have hhi := hzm_le (L_m - (i - (2 * M + L_p))) L_m (by omega) (by omega) (by omega)
          have hlast : z_m_sd ⟨L_m, by omega⟩ = zm0 + 1 := hzm_per
          have hwest_val : cut2eaSeamLine (z_m_sd 0) (zp_sh 0) (-(1 / 8)) = zm0 := hell_west
          exact ⟨by norm_num, by norm_num, by dsimp only; rw [hwest_val]; exact hlo,
            by dsimp only; rw [hwest_val]; linarith⟩

  have hHull : convexHull ℝ {q : ℝ × ℝ | q ∈ Q0} = S_fund := by
    refine Set.Subset.antisymm (convexHull_min hVertsInFund hConvFund) ?_
    let C : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q0}
    have hConvC : Convex ℝ C := convex_convexHull ℝ {q : ℝ × ℝ | q ∈ Q0}
    have hMemC : ∀ (k : ℕ) (hk : k < Q0.length), Q0[k]'hk ∈ C :=
      fun k hk => subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q0} (List.getElem_mem hk)
    have hSW : (-(1 / 8 : ℝ), zm0) ∈ C := by
      have h := hMemC 0 hQ0_pos
      rwa [hVert_S 0 hQ0_pos hM_pos_nat, hxS_0, hell_west] at h
    have hSE : ((1 / 8 : ℝ), zp0) ∈ C := by
      have h := hMemC M (by omega)
      rw [hVert_E M (by omega) le_rfl (by omega)] at h
      have h0 : zp_sh ⟨M - M, by omega⟩ = zp0 := congrArg zp_sh (Fin.ext (by simp))
      rwa [h0] at h
    have hNE : ((1 / 8 : ℝ), zp0 + 1) ∈ C := by
      have h := hMemC (M + L_p) (by omega)
      rwa [hVert_N (M + L_p) (by omega) le_rfl (by omega), Nat.sub_self, hxN_0, hell_east] at h
    have hNW : (-(1 / 8 : ℝ), zm0 + 1) ∈ C := by
      have h := hMemC (2 * M + L_p) (by omega)
      rw [hVert_W (2 * M + L_p) (by omega) le_rfl] at h
      have hlast : z_m_sd ⟨L_m - (2 * M + L_p - (2 * M + L_p)), by omega⟩ = zm0 + 1 := by
        have hf : (⟨L_m - (2 * M + L_p - (2 * M + L_p)), by omega⟩ : Fin (L_m + 1)) =
            Fin.last L_m := Fin.ext (by simp [Fin.last])
        rw [hf, hzm_per]
      rwa [hlast] at h
    intro p ⟨hp1a, hp1b, hp2a, hp2b⟩
    let u : ℝ := 4 * (p.1 + 1 / 8)
    let v : ℝ := p.2 - ell p.1
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp [u]; linarith
    have hv0 : 0 ≤ v := by dsimp [v]; linarith
    have hv1 : 0 ≤ 1 - v := by dsimp [v]; linarith
    have hp_bot : (p.1, ell p.1) ∈ C := by
      have h := hConvC hSW hSE hu1 hu0 (by ring)
      have heq : (1 - u) • (-(1 / 8 : ℝ), zm0) + u • ((1 / 8 : ℝ), zp0) = (p.1, ell p.1) := by
        ext <;> dsimp [u, ell, cut2eaSeamLine] <;> ring
      rwa [heq] at h
    have hp_top : (p.1, ell p.1 + 1) ∈ C := by
      have h := hConvC hNW hNE hu1 hu0 (by ring)
      have heq : (1 - u) • (-(1 / 8 : ℝ), zm0 + 1) + u • ((1 / 8 : ℝ), zp0 + 1) =
          (p.1, ell p.1 + 1) := by
        ext <;> dsimp [u, ell, cut2eaSeamLine] <;> ring
      rwa [heq] at h
    have h := hConvC hp_bot hp_top hv1 hv0 (by ring)
    have heq : (1 - v) • (p.1, ell p.1) + v • (p.1, ell p.1 + 1) = p := by
      ext <;> dsimp [v] <;> ring
    rwa [heq] at h

  let y_star : ℝ := (zm0 + zp0) / 2 + 1 / 2
  let p_int : ℝ × ℝ := ((0 : ℝ), y_star)

  have hSeamBnd : ∀ {x₀ : ℝ}, -(1 / 8 : ℝ) ≤ x₀ → x₀ ≤ 1 / 8 →
      y_star - 3 / 4 ≤ ell x₀ ∧ ell x₀ ≤ y_star - 1 / 4 := by
    intro x₀ hxlo hxhi
    have hx_abs : |x₀| ≤ 1 / 8 := abs_le.mpr ⟨hxlo, hxhi⟩
    have hprod : |4 * x₀ * (zp0 - zm0)| ≤ 1 / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h1 : |x₀| * |zp0 - zm0| ≤ (1 / 8) * (1 / 2) :=
        mul_le_mul hx_abs hOff (abs_nonneg _) (by norm_num)
      linarith
    rcases abs_le.mp hprod with ⟨hlo, hhi⟩
    rw [hell_center x₀]
    dsimp only [y_star]
    exact ⟨by linarith, by linarith⟩

  have hSpan : ∀ q₁ ∈ S_fund, ∀ q₂ ∈ S_fund,
      |(q₂ - q₁).1| ≤ 1 / 4 ∧ |(q₂ - q₁).2| ≤ 3 / 2 := by
    rintro q₁ ⟨hq1x_lo, hq1x_hi, hq1y_lo, hq1y_hi⟩ q₂ ⟨hq2x_lo, hq2x_hi, hq2y_lo, hq2y_hi⟩
    obtain ⟨hs1_lo, hs1_hi⟩ := hSeamBnd hq1x_lo hq1x_hi
    obtain ⟨hs2_lo, hs2_hi⟩ := hSeamBnd hq2x_lo hq2x_hi
    simp only [Prod.fst_sub, Prod.snd_sub]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

  have hDet_S : ∀ (i : ℕ) (hi : i < Q0.length), i < M → ∀ p : ℝ × ℝ,
      det2D (Q0[(i + 1) % Q0.length]'(Nat.mod_lt _ hQ0_pos) - Q0[i]'hi) (p - Q0[i]'hi) =
        (1 / (4 * (M : ℝ))) * (p.2 - ell p.1) := by
    intro i hi hiM p
    rw [hVert_S i hi hiM, hNext_S i _ hiM]
    dsimp [det2D, x_S, ell, cut2eaSeamLine]
    push_cast
    ring

  have hDet_E : ∀ (i : ℕ) (hi : i < Q0.length) (_hlo : M ≤ i) (_hhi : i < M + L_p), ∀ p : ℝ × ℝ,
      det2D (Q0[(i + 1) % Q0.length]'(Nat.mod_lt _ hQ0_pos) - Q0[i]'hi) (p - Q0[i]'hi) =
        (zp_sh ⟨i - M + 1, by omega⟩ - zp_sh ⟨i - M, by omega⟩) * (1 / 8 - p.1) := by
    intro i hi hlo hhi p
    rw [hVert_E i hi hlo hhi, hNext_E i _ hlo hhi]
    dsimp [det2D]
    ring

  have hDet_N : ∀ (i : ℕ) (hi : i < Q0.length), M + L_p ≤ i → i < 2 * M + L_p → ∀ p : ℝ × ℝ,
      det2D (Q0[(i + 1) % Q0.length]'(Nat.mod_lt _ hQ0_pos) - Q0[i]'hi) (p - Q0[i]'hi) =
        (1 / (4 * (M : ℝ))) * (ell p.1 + 1 - p.2) := by
    intro i hi hlo hhi p
    rw [hVert_N i hi hlo hhi, hNext_N i _ hlo hhi]
    dsimp [det2D, x_N, ell, cut2eaSeamLine]
    push_cast
    ring

  have hDet_W : ∀ (i : ℕ) (hi : i < Q0.length), 2 * M + L_p ≤ i → ∀ p : ℝ × ℝ,
      det2D (Q0[(i + 1) % Q0.length]'(Nat.mod_lt _ hQ0_pos) - Q0[i]'hi) (p - Q0[i]'hi) =
        (z_m_sd ⟨L_m - (i - (2 * M + L_p)), by omega⟩ -
          z_m_sd ⟨L_m - 1 - (i - (2 * M + L_p)), by omega⟩) * (p.1 + 1 / 8) := by
    intro i hi hlo p
    rw [hVert_W i hi hlo, hNext_W i hi _ hlo]
    dsimp [det2D]
    ring

  have hHalfIff : ∀ p : ℝ × ℝ, p ∈ S_fund ↔
      ∀ i : Fin Q0.length,
        0 ≤ det2D (Q0[(i.val + 1) % Q0.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) -
                    Q0[i.val]'i.isLt)
                  (p - Q0[i.val]'i.isLt) := by
    intro p
    constructor
    · rintro ⟨hp1a, hp1b, hp2a, hp2b⟩ i
      have hi := i.isLt
      by_cases hS : i.val < M
      · rw [hDet_S i.val hi hS p]
        exact mul_nonneg (le_of_lt hInv4M_pos) (by linarith)
      · by_cases hE : i.val < M + L_p
        · rw [hDet_E i.val hi (by omega) hE p]
          have hgt := hzp_lt (i.val - M) (i.val - M + 1) (by omega) (by omega) (Nat.lt_succ_self _)
          exact mul_nonneg (by linarith) (by linarith)
        · by_cases hN : i.val < 2 * M + L_p
          · rw [hDet_N i.val hi (by omega) hN p]
            exact mul_nonneg (le_of_lt hInv4M_pos) (by linarith)
          · rw [hDet_W i.val hi (by omega) p]
            have hgt := hzm_lt (L_m - 1 - (i.val - (2 * M + L_p))) (L_m - (i.val - (2 * M + L_p)))
              (by omega) (by omega) (by omega)
            exact mul_nonneg (by linarith) (by linarith)
    · intro hAll
      have h0 := hAll ⟨0, hQ0_pos⟩
      rw [hDet_S 0 hQ0_pos hM_pos_nat p] at h0
      have hM_idx := hAll ⟨M, by omega⟩
      rw [hDet_E M (by omega) le_rfl (by omega) p] at hM_idx
      have hN_idx := hAll ⟨M + L_p, by omega⟩
      rw [hDet_N (M + L_p) (by omega) le_rfl (by omega) p] at hN_idx
      have hW_idx := hAll ⟨2 * M + L_p, by omega⟩
      rw [hDet_W (2 * M + L_p) (by omega) le_rfl p] at hW_idx
      have hstepE : 0 < zp_sh ⟨M - M + 1, by omega⟩ - zp_sh ⟨M - M, by omega⟩ := by
        linarith [hzp_lt (M - M) (M - M + 1) (by omega) (by omega) (Nat.lt_succ_self _)]
      have hstepW : 0 < z_m_sd ⟨L_m - (2 * M + L_p - (2 * M + L_p)), by omega⟩ -
          z_m_sd ⟨L_m - 1 - (2 * M + L_p - (2 * M + L_p)), by omega⟩ := by
        linarith [hzm_lt (L_m - 1 - (2 * M + L_p - (2 * M + L_p)))
          (L_m - (2 * M + L_p - (2 * M + L_p))) (by omega) (by omega) (by omega)]
      have hp2a : ell p.1 ≤ p.2 := by
        linarith [nonneg_of_mul_nonneg_right h0 hInv4M_pos]
      have hp1b : p.1 ≤ 1 / 8 := by
        linarith [nonneg_of_mul_nonneg_right hM_idx hstepE]
      have hp2b : p.2 ≤ ell p.1 + 1 := by
        linarith [nonneg_of_mul_nonneg_right hN_idx hInv4M_pos]
      have hp1a : -(1 / 8 : ℝ) ≤ p.1 := by
        linarith [nonneg_of_mul_nonneg_right hW_idx hstepW]
      exact ⟨hp1a, hp1b, hp2a, hp2b⟩

  have hPosInt : ∀ i : Fin Q0.length,
      0 < det2D (Q0[(i.val + 1) % Q0.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) -
                  Q0[i.val]'i.isLt)
                (p_int - Q0[i.val]'i.isLt) := by
    intro i
    have hi := i.isLt
    by_cases hS : i.val < M
    · rw [hDet_S i.val hi hS p_int]
      exact mul_pos hInv4M_pos (by dsimp [p_int, y_star]; rw [hell_zero]; norm_num)
    · by_cases hE : i.val < M + L_p
      · rw [hDet_E i.val hi (by omega) hE p_int]
        have hgt := hzp_lt (i.val - M) (i.val - M + 1) (by omega) (by omega) (Nat.lt_succ_self _)
        exact mul_pos (by linarith) (by dsimp [p_int]; norm_num)
      · by_cases hN : i.val < 2 * M + L_p
        · rw [hDet_N i.val hi (by omega) hN p_int]
          exact mul_pos hInv4M_pos (by dsimp [p_int, y_star]; rw [hell_zero]; norm_num)
        · rw [hDet_W i.val hi (by omega) p_int]
          have hgt := hzm_lt (L_m - 1 - (i.val - (2 * M + L_p))) (L_m - (i.val - (2 * M + L_p)))
            (by omega) (by omega) (by omega)
          exact mul_pos (by linarith) (by dsimp [p_int]; norm_num)

  
  have hwRay : wRay Q0 p_int = 1 := by
    classical
    obtain ⟨hsE_lo, hsE_hi⟩ := hSeamBnd (by norm_num : -(1 / 8 : ℝ) ≤ 1 / 8) le_rfl
    have hzp0_lt : zp_sh 0 < y_star := by
      have h : zp0 ≤ y_star - 1 / 4 := by rwa [hell_east] at hsE_hi
      linarith
    have hzpL_gt : y_star < zp_sh (Fin.last L_p) := by
      have h : y_star - 3 / 4 ≤ zp0 := by rwa [hell_east] at hsE_lo
      rw [hzp_per]
      linarith
    let S_le : Finset (Fin (L_p + 1)) := Finset.univ.filter (fun k => zp_sh k ≤ y_star)
    have h0_mem : (0 : Fin (L_p + 1)) ∈ S_le :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hzp0_lt⟩
    have hS_ne : S_le.Nonempty := ⟨0, h0_mem⟩
    let k_max : Fin (L_p + 1) := S_le.max' hS_ne
    have hk_mem : k_max ∈ S_le := Finset.max'_mem S_le hS_ne
    have hk_le : zp_sh k_max ≤ y_star := (Finset.mem_filter.mp hk_mem).2
    have hk_ne_last : k_max ≠ Fin.last L_p := by
      intro hEq; rw [hEq] at hk_le; linarith
    have hk_lt_Lp : k_max.val < L_p := by
      have := k_max.isLt
      have hne_val : k_max.val ≠ L_p := fun h => hk_ne_last (Fin.ext h)
      omega
    have hk1_gt : y_star < zp_sh ⟨k_max.val + 1, by omega⟩ := by
      by_contra hnot
      push_neg at hnot
      have hmem1 : (⟨k_max.val + 1, by omega⟩ : Fin (L_p + 1)) ∈ S_le :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      have hle_max : (⟨k_max.val + 1, by omega⟩ : Fin (L_p + 1)) ≤ k_max :=
        Finset.le_max' S_le _ hmem1
      have hval_le : k_max.val + 1 ≤ k_max.val := hle_max
      omega
    let i_star : Fin Q0.length := ⟨M + k_max.val, by omega⟩
    unfold wRay
    rw [← Fin.sum_univ_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i_star)]
    have hAtStar : edgeCrossInt (Q0[i_star.val]'i_star.isLt)
        (Q0[(i_star.val + 1) % Q0.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_star.isLt)))
        p_int = 1 := by
      rw [hVert_E i_star.val i_star.isLt (by dsimp [i_star]; omega) (by dsimp [i_star]; omega),
          hNext_E i_star.val _ (by dsimp [i_star]; omega) (by dsimp [i_star]; omega)]
      have hf0 : zp_sh ⟨i_star.val - M, by dsimp [i_star]; omega⟩ = zp_sh k_max :=
        congrArg zp_sh (Fin.ext (by dsimp [i_star]; omega))
      have hf1 : zp_sh ⟨i_star.val - M + 1, by dsimp [i_star]; omega⟩ =
          zp_sh ⟨k_max.val + 1, by omega⟩ :=
        congrArg zp_sh (Fin.ext (by dsimp [i_star]; omega))
      rw [hf0, hf1]
      unfold edgeCrossInt
      have hcond1 : zp_sh k_max ≤ p_int.2 ∧ p_int.2 < zp_sh ⟨k_max.val + 1, by omega⟩ :=
        ⟨hk_le, hk1_gt⟩
      simp only [hcond1, and_self, ↓reduceIte]
      have hcond2 : (p_int.1 - 1 / 8) * (zp_sh ⟨k_max.val + 1, by omega⟩ - zp_sh k_max) <
          ((1 / 8 : ℝ) - 1 / 8) * (p_int.2 - zp_sh k_max) := by
        dsimp [p_int]
        linarith
      simp only [hcond2, ↓reduceIte]
    have hRestZero : ∑ i ∈ Finset.univ.erase i_star,
        edgeCrossInt (Q0[i.val]'i.isLt)
          (Q0[(i.val + 1) % Q0.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) p_int = 0 := by
      refine Finset.sum_eq_zero (fun i hi_mem => ?_)
      have hne_star : i.val ≠ M + k_max.val := by
        intro hEq
        exact (Finset.mem_erase.mp hi_mem).1 (Fin.ext hEq)
      have hi := i.isLt
      by_cases hS : i.val < M
      · rw [hVert_S i.val hi hS, hNext_S i.val _ hS]
        have hx0 := hxS_in (by omega : i.val ≤ M)
        have hx1 := hxS_in (by omega : i.val + 1 ≤ M)
        have ha_bnd := (hSeamBnd hx0.1 hx0.2).2
        have hb_bnd := (hSeamBnd hx1.1 hx1.2).2
        unfold edgeCrossInt
        have hc1 : ¬ (ell (x_S i.val) ≤ p_int.2 ∧ p_int.2 < ell (x_S (i.val + 1))) := by
          dsimp [p_int]; intro h; linarith
        have hc2 : ¬ (ell (x_S (i.val + 1)) ≤ p_int.2 ∧ p_int.2 < ell (x_S i.val)) := by
          dsimp [p_int]; intro h; linarith
        simp only [hc1, hc2, ↓reduceIte]
      · by_cases hE : i.val < M + L_p
        · rw [hVert_E i.val hi (by omega) hE, hNext_E i.val _ (by omega) hE]
          have hstep := hzp_lt (i.val - M) (i.val - M + 1) (by omega) (by omega) (Nat.lt_succ_self _)
          unfold edgeCrossInt
          have hc2 : ¬ (zp_sh ⟨i.val - M + 1, by omega⟩ ≤ p_int.2 ∧
              p_int.2 < zp_sh ⟨i.val - M, by omega⟩) := by
            intro h; linarith
          have hc1 : ¬ (zp_sh ⟨i.val - M, by omega⟩ ≤ p_int.2 ∧
              p_int.2 < zp_sh ⟨i.val - M + 1, by omega⟩) := by
            rcases lt_or_gt_of_ne (show i.val - M ≠ k_max.val by omega) with hlt | hgt
            · have hle : zp_sh ⟨i.val - M + 1, by omega⟩ ≤ zp_sh k_max :=
                hzp_wk (show (⟨i.val - M + 1, by omega⟩ : Fin (L_p + 1)) ≤ k_max from hlt)
              dsimp [p_int]; intro h; linarith
            · have hle : zp_sh ⟨k_max.val + 1, by omega⟩ ≤ zp_sh ⟨i.val - M, by omega⟩ :=
                hzp_le (k_max.val + 1) (i.val - M) (by omega) (by omega) hgt
              dsimp [p_int]; intro h; linarith
          simp only [hc1, hc2, ↓reduceIte]
        · by_cases hN : i.val < 2 * M + L_p
          · rw [hVert_N i.val hi (by omega) hN, hNext_N i.val _ (by omega) hN]
            have hx0 := hxN_in (by omega : i.val - (M + L_p) ≤ M)
            have hx1 := hxN_in (by omega : i.val - (M + L_p) + 1 ≤ M)
            have ha_bnd := (hSeamBnd hx0.1 hx0.2).1
            have hb_bnd := (hSeamBnd hx1.1 hx1.2).1
            unfold edgeCrossInt
            have hc1 : ¬ (ell (x_N (i.val - (M + L_p))) + 1 ≤ p_int.2 ∧
                p_int.2 < ell (x_N (i.val - (M + L_p) + 1)) + 1) := by
              dsimp [p_int]; intro h; linarith
            have hc2 : ¬ (ell (x_N (i.val - (M + L_p) + 1)) + 1 ≤ p_int.2 ∧
                p_int.2 < ell (x_N (i.val - (M + L_p))) + 1) := by
              dsimp [p_int]; intro h; linarith
            simp only [hc1, hc2, ↓reduceIte]
          · rw [hVert_W i.val hi (by omega), hNext_W i.val hi _ (by omega)]
            have hstep := hzm_lt (L_m - 1 - (i.val - (2 * M + L_p)))
              (L_m - (i.val - (2 * M + L_p))) (by omega) (by omega) (by omega)
            unfold edgeCrossInt
            have hc1 : ¬ (z_m_sd ⟨L_m - (i.val - (2 * M + L_p)), by omega⟩ ≤ p_int.2 ∧
                p_int.2 < z_m_sd ⟨L_m - 1 - (i.val - (2 * M + L_p)), by omega⟩) := by
              intro h; linarith
            have hcx : ¬ ((p_int.1 - (-(1 / 8 : ℝ))) *
                (z_m_sd ⟨L_m - (i.val - (2 * M + L_p)), by omega⟩ -
                  z_m_sd ⟨L_m - 1 - (i.val - (2 * M + L_p)), by omega⟩) <
                ((-(1 / 8 : ℝ)) - (-(1 / 8 : ℝ))) *
                  (p_int.2 - z_m_sd ⟨L_m - 1 - (i.val - (2 * M + L_p)), by omega⟩)) := by
              dsimp [p_int]; linarith
            simp only [hc1, hcx, ↓reduceIte, ite_self]
    rw [hAtStar, hRestZero, add_zero]

  have hWeak : IsWeakConvexCCW Q0 := by
    refine ⟨hSimple, ?_, ?_, ⟨p_int, hPosInt, hwRay⟩⟩
    · intro i p hpC
      rw [hHull] at hpC
      exact (hHalfIff p).mp hpC i
    · rw [hHull]
      ext p
      exact hHalfIff p

  exact ⟨hLen, hWeak, hHull, hSpan, hEastEdge⟩


theorem cut2ea_mid_subdiv_once_conforming_step : ∀ (Q : List (ℝ × ℝ)) (B_x B_y : ℝ)
      (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      3 ≤ Q.length →
      IsConformingPolyTri2D Q pTris →
      (∀ T ∈ pTris,
        |(T.2.1 - T.1).1| ≤ B_x ∧ |(T.2.1 - T.1).2| ≤ B_y ∧
        |(T.2.2 - T.1).1| ≤ B_x ∧ |(T.2.2 - T.1).2| ≤ B_y ∧
        |(T.2.2 - T.2.1).1| ≤ B_x ∧ |(T.2.2 - T.2.1).2| ≤ B_y) →
      let Q' := cut2eaSubdivPolyOnce Q
      let pTris' := cut2eaMidSubdivOnce pTris
      3 ≤ Q'.length ∧
      convexHull ℝ {q : ℝ × ℝ | q ∈ Q'} = convexHull ℝ {q : ℝ × ℝ | q ∈ Q} ∧
      (∀ e ∈ polyDirEdges Q, (e.1, (1 / 2 : ℝ) • (e.1 + e.2)) ∈ polyDirEdges Q') ∧
      IsConformingPolyTri2D Q' pTris' ∧
      (∀ T' ∈ pTris',
        |(T'.2.1 - T'.1).1| ≤ B_x / 2 ∧ |(T'.2.1 - T'.1).2| ≤ B_y / 2 ∧
        |(T'.2.2 - T'.1).1| ≤ B_x / 2 ∧ |(T'.2.2 - T'.1).2| ≤ B_y / 2 ∧
        |(T'.2.2 - T'.2.1).1| ≤ B_x / 2 ∧ |(T'.2.2 - T'.2.1).2| ≤ B_y / 2) ∧
      (∀ T' ∈ pTris', ∃ T ∈ pTris, triHull2D T' ⊆ triHull2D T) :=
by
  intro Q B_x B_y pTris h3Q hConf hBnd
  dsimp only
  rcases hConf with ⟨hDet, hVertsNe, hInter, hDisj, hCov, _hBdrySeg, ⟨intEdges, hPerm⟩⟩

  
  have getElem_idx_eq : ∀ {α : Type} (L : List α) {a b : ℕ}
      (ha : a < L.length) (hb : b < L.length), a = b → L[a]'ha = L[b]'hb := by
    rintro α L a _ ha hb rfl
    rfl

  
  have flatMap_stride_len : ∀ {α β : Type} (d : ℕ) (L : List α) (g : α → List β),
      (∀ x ∈ L, (g x).length = d) → (L.flatMap g).length = d * L.length := by
    intro α β d L g hg
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [hg x List.mem_cons_self, ih (fun y hy => hg y (List.mem_cons_of_mem x hy))]
      ring

  have flatMap_stride_get : ∀ {α β : Type} (d : ℕ) (L : List α) (g : α → List β)
      (hg : ∀ x ∈ L, (g x).length = d)
      (i : ℕ) (hi : i < L.length) (j : ℕ) (hj : j < d),
      (L.flatMap g)[d * i + j]'(by rw [flatMap_stride_len d L g hg]; nlinarith) =
        (g (L[i]'hi))[j]'(by rw [hg _ (List.getElem_mem _)]; exact hj) := by
    intro α β d L g hg
    induction L with
    | nil =>
      intro i hi
      exact absurd hi (Nat.not_lt_zero i)
    | cons x xs ih =>
      intro i hi j hj
      have hx : (g x).length = d := hg x List.mem_cons_self
      have hxs : ∀ y ∈ xs, (g y).length = d := fun y hy => hg y (List.mem_cons_of_mem x hy)
      cases i with
      | zero =>
        have hidx : d * 0 + j = j := by omega
        have hj_app : j < (g x ++ xs.flatMap g).length := by
          rw [List.length_append, hx]; omega
        calc ((x :: xs).flatMap g)[d * 0 + j]'(by
              rw [flatMap_stride_len d (x :: xs) g hg]; simp only [List.length_cons]; nlinarith)
            = (g x ++ xs.flatMap g)[j]'hj_app :=
              getElem_idx_eq (g x ++ xs.flatMap g) _ hj_app hidx
          _ = (g x)[j]'(by rw [hx]; exact hj) :=
              List.getElem_append_left (by rw [hx]; exact hj)
      | succ i' =>
        have hi' : i' < xs.length := by simp only [List.length_cons] at hi; omega
        have hge : (g x).length ≤ d * (i' + 1) + j := by rw [hx]; nlinarith
        have happ : d * (i' + 1) + j < (g x ++ xs.flatMap g).length := by
          rw [List.length_append, hx, flatMap_stride_len d xs g hxs]; nlinarith
        have hsub_lt : d * i' + j < (xs.flatMap g).length := by
          rw [flatMap_stride_len d xs g hxs]; nlinarith
        have hsub_eq : d * (i' + 1) + j - (g x).length = d * i' + j := by
          rw [hx]; ring_nf; omega
        calc ((x :: xs).flatMap g)[d * (i' + 1) + j]'happ
            = (xs.flatMap g)[d * (i' + 1) + j - (g x).length]'(by
                rw [List.length_append] at happ; omega) :=
              List.getElem_append_right hge
          _ = (xs.flatMap g)[d * i' + j]'hsub_lt :=
              getElem_idx_eq (xs.flatMap g) _ hsub_lt hsub_eq
          _ = (g (xs[i']'hi'))[j]'(by rw [hxs _ (List.getElem_mem _)]; exact hj) :=
              ih hxs i' hi' j hj

  
  have hComb3 : ∀ {S : Set (ℝ × ℝ)}, Convex ℝ S →
      ∀ {x₀ x₁ x₂ : ℝ × ℝ}, x₀ ∈ S → x₁ ∈ S → x₂ ∈ S →
      ∀ {c₀ c₁ c₂ : ℝ}, 0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
      c₀ • x₀ + c₁ • x₁ + c₂ • x₂ ∈ S := by
    intro S hS x₀ x₁ x₂ hx₀ hx₁ hx₂ c₀ c₁ c₂ hc₀ hc₁ hc₂ hsum
    by_cases hc12 : c₁ + c₂ = 0
    · have hc1 : c₁ = 0 := by linarith
      have hc2 : c₂ = 0 := by linarith
      have hc0 : c₀ = 1 := by linarith
      rw [hc0, hc1, hc2]
      simpa using hx₀
    · have hpos : 0 < c₁ + c₂ := lt_of_le_of_ne (by linarith) (Ne.symm hc12)
      let y : ℝ × ℝ := (c₁ / (c₁ + c₂)) • x₁ + (c₂ / (c₁ + c₂)) • x₂
      have hy : y ∈ S := hS hx₁ hx₂ (div_nonneg hc₁ (le_of_lt hpos))
        (div_nonneg hc₂ (le_of_lt hpos)) (by field_simp [hc12])
      have hcomb : c₀ • x₀ + (c₁ + c₂) • y ∈ S :=
        hS hx₀ hy hc₀ (le_of_lt hpos) (by linarith)
      have hEq : c₀ • x₀ + (c₁ + c₂) • y = c₀ • x₀ + c₁ • x₁ + c₂ • x₂ := by
        ext <;> { dsimp [y]; field_simp [hc12]; ring }
      rwa [hEq] at hcomb

  have hBarySum : ∀ (W : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      pcr_bary0 W p + pcr_bary1 W p + pcr_bary2 W p = 1 := by
    intro W p
    dsimp [pcr_bary0]
    ring

  have hBaryRecon : ∀ (W : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (W.2.1 - W.1) (W.2.2 - W.1) →
      ∀ p : ℝ × ℝ,
        pcr_bary0 W p • W.1 + pcr_bary1 W p • W.2.1 + pcr_bary2 W p • W.2.2 = p := by
    intro W hDW p
    let D := det2D (W.2.1 - W.1) (W.2.2 - W.1)
    have hne : D ≠ 0 := ne_of_gt hDW
    have hm1 : D * pcr_bary1 W p = det2D (p - W.1) (W.2.2 - W.1) :=
      mul_div_cancel₀ _ hne
    have hm2 : D * pcr_bary2 W p = det2D (W.2.1 - W.1) (p - W.1) :=
      mul_div_cancel₀ _ hne
    have hm0 : D * pcr_bary0 W p = D - D * pcr_bary1 W p - D * pcr_bary2 W p := by
      dsimp [pcr_bary0]; ring
    ext
    · apply mul_left_cancel₀ hne
      calc D * (pcr_bary0 W p • W.1 + pcr_bary1 W p • W.2.1 + pcr_bary2 W p • W.2.2).1
          = (D * pcr_bary0 W p) * W.1.1 + (D * pcr_bary1 W p) * W.2.1.1 +
              (D * pcr_bary2 W p) * W.2.2.1 := by dsimp; ring
        _ = D * p.1 := by rw [hm0, hm1, hm2]; dsimp [D, det2D]; ring
    · apply mul_left_cancel₀ hne
      calc D * (pcr_bary0 W p • W.1 + pcr_bary1 W p • W.2.1 + pcr_bary2 W p • W.2.2).2
          = (D * pcr_bary0 W p) * W.1.2 + (D * pcr_bary1 W p) * W.2.1.2 +
              (D * pcr_bary2 W p) * W.2.2.2 := by dsimp; ring
        _ = D * p.2 := by rw [hm0, hm1, hm2]; dsimp [D, det2D]; ring

  have hBaryOfComb : ∀ (W : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (W.2.1 - W.1) (W.2.2 - W.1) →
      ∀ (c₀ c₁ c₂ : ℝ), c₀ + c₁ + c₂ = 1 →
        let p := c₀ • W.1 + c₁ • W.2.1 + c₂ • W.2.2
        pcr_bary0 W p = c₀ ∧ pcr_bary1 W p = c₁ ∧ pcr_bary2 W p = c₂ := by
    intro W hDW c₀ c₁ c₂ hsum p
    have hne : det2D (W.2.1 - W.1) (W.2.2 - W.1) ≠ 0 := ne_of_gt hDW
    have hc0 : c₀ = 1 - c₁ - c₂ := by linarith
    have hb1 : pcr_bary1 W p = c₁ := by
      rw [pcr_bary1, div_eq_iff hne]
      dsimp [p, det2D]; rw [hc0]; ring
    have hb2 : pcr_bary2 W p = c₂ := by
      rw [pcr_bary2, div_eq_iff hne]
      dsimp [p, det2D]; rw [hc0]; ring
    have hb0 : pcr_bary0 W p = c₀ := by
      dsimp [pcr_bary0]; rw [hb1, hb2]; linarith
    exact ⟨hb0, hb1, hb2⟩

  have hBaryAff : ∀ (W : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (W.2.1 - W.1) (W.2.2 - W.1) →
      ∀ {a b : ℝ}, a + b = 1 → ∀ (x y : ℝ × ℝ),
        pcr_bary0 W (a • x + b • y) = a * pcr_bary0 W x + b * pcr_bary0 W y ∧
        pcr_bary1 W (a • x + b • y) = a * pcr_bary1 W x + b * pcr_bary1 W y ∧
        pcr_bary2 W (a • x + b • y) = a * pcr_bary2 W x + b * pcr_bary2 W y := by
    intro W hDW a b hab x y
    have hne : det2D (W.2.1 - W.1) (W.2.2 - W.1) ≠ 0 := ne_of_gt hDW
    have hb : b = 1 - a := by linarith
    have h1 : pcr_bary1 W (a • x + b • y) = a * pcr_bary1 W x + b * pcr_bary1 W y := by
      dsimp [pcr_bary1, det2D] at hne ⊢
      rw [hb]; field_simp [hne]; ring
    have h2 : pcr_bary2 W (a • x + b • y) = a * pcr_bary2 W x + b * pcr_bary2 W y := by
      dsimp [pcr_bary2, det2D] at hne ⊢
      rw [hb]; field_simp [hne]; ring
    have h0 : pcr_bary0 W (a • x + b • y) = a * pcr_bary0 W x + b * pcr_bary0 W y := by
      dsimp [pcr_bary0]; rw [h1, h2, hb]; ring
    exact ⟨h0, h1, h2⟩

  have hHullEqBary : ∀ (W : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (W.2.1 - W.1) (W.2.2 - W.1) →
      triHull2D W = {p : ℝ × ℝ | 0 ≤ pcr_bary0 W p ∧ 0 ≤ pcr_bary1 W p ∧ 0 ≤ pcr_bary2 W p} := by
    intro W hDW
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro p (rfl | rfl | rfl)
        · have hv := hBaryOfComb W hDW 1 0 0 (by ring)
          have hp : (1 : ℝ) • W.1 + (0 : ℝ) • W.2.1 + (0 : ℝ) • W.2.2 = W.1 := by simp
          dsimp only at hv; rw [hp] at hv
          exact ⟨by linarith [hv.1], by linarith [hv.2.1], by linarith [hv.2.2]⟩
        · have hv := hBaryOfComb W hDW 0 1 0 (by ring)
          have hp : (0 : ℝ) • W.1 + (1 : ℝ) • W.2.1 + (0 : ℝ) • W.2.2 = W.2.1 := by simp
          dsimp only at hv; rw [hp] at hv
          exact ⟨by linarith [hv.1], by linarith [hv.2.1], by linarith [hv.2.2]⟩
        · have hv := hBaryOfComb W hDW 0 0 1 (by ring)
          have hp : (0 : ℝ) • W.1 + (0 : ℝ) • W.2.1 + (1 : ℝ) • W.2.2 = W.2.2 := by simp
          dsimp only at hv; rw [hp] at hv
          exact ⟨by linarith [hv.1], by linarith [hv.2.1], by linarith [hv.2.2]⟩
      · intro x hx y hy a b ha hb hab
        obtain ⟨e0, e1, e2⟩ := hBaryAff W hDW hab x y
        exact ⟨by rw [e0]; nlinarith [hx.1, hy.1],
               by rw [e1]; nlinarith [hx.2.1, hy.2.1],
               by rw [e2]; nlinarith [hx.2.2, hy.2.2]⟩
    · intro p ⟨h0, h1, h2⟩
      rw [← hBaryRecon W hDW p]
      exact hComb3 (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (Or.inl rfl))
        (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
        (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
        h0 h1 h2 (hBarySum W p)

  have hIntEqBary : ∀ (W : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (W.2.1 - W.1) (W.2.2 - W.1) →
      interior (triHull2D W) =
        {p : ℝ × ℝ | 0 < pcr_bary0 W p ∧ 0 < pcr_bary1 W p ∧ 0 < pcr_bary2 W p} := by
    intro W hDW
    apply Set.Subset.antisymm
    · intro p hp
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
      have hPert : ∀ w : ℝ × ℝ, ∃ δ : ℝ, 0 < δ ∧ ((1 : ℝ) + δ) • p + (-δ) • w ∈ triHull2D W := by
        intro w
        let den : ℝ := 2 * (‖p - w‖ + 1)
        have hden : 0 < den := by dsimp [den]; linarith [norm_nonneg (p - w)]
        let δ : ℝ := ε / den
        have hδ : 0 < δ := div_pos hε hden
        let q : ℝ × ℝ := ((1 : ℝ) + δ) • p + (-δ) • w
        have hqp : q - p = δ • (p - w) := by ext <;> dsimp [q] <;> ring
        have hdist : dist q p < ε := by
          rw [dist_eq_norm, hqp, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
          have hprod : δ * (‖p - w‖ + 1) = ε / 2 := by
            dsimp [δ, den]; field_simp [ne_of_gt hden]
          nlinarith [norm_nonneg (p - w)]
        exact ⟨δ, hδ, interior_subset (hBall (Metric.mem_ball.mpr hdist))⟩
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨δ, hδ, hq⟩ := hPert W.1
        rw [hHullEqBary W hDW] at hq
        have hv := hBaryOfComb W hDW 1 0 0 (by ring)
        have hp0 : (1 : ℝ) • W.1 + (0 : ℝ) • W.2.1 + (0 : ℝ) • W.2.2 = W.1 := by simp
        dsimp only at hv; rw [hp0] at hv
        have h1δ : ((1 : ℝ) + δ) + (-δ) = 1 := by ring
        have haff := (hBaryAff W hDW h1δ p W.1).1
        have hle : 0 ≤ pcr_bary0 W (((1 : ℝ) + δ) • p + (-δ) • W.1) := hq.1
        rw [haff, hv.1] at hle
        nlinarith
      · obtain ⟨δ, hδ, hq⟩ := hPert W.2.1
        rw [hHullEqBary W hDW] at hq
        have hv := hBaryOfComb W hDW 0 1 0 (by ring)
        have hp1 : (0 : ℝ) • W.1 + (1 : ℝ) • W.2.1 + (0 : ℝ) • W.2.2 = W.2.1 := by simp
        dsimp only at hv; rw [hp1] at hv
        have h1δ : ((1 : ℝ) + δ) + (-δ) = 1 := by ring
        have haff := (hBaryAff W hDW h1δ p W.2.1).2.1
        have hle : 0 ≤ pcr_bary1 W (((1 : ℝ) + δ) • p + (-δ) • W.2.1) := hq.2.1
        rw [haff, hv.2.1] at hle
        nlinarith
      · obtain ⟨δ, hδ, hq⟩ := hPert W.2.2
        rw [hHullEqBary W hDW] at hq
        have hv := hBaryOfComb W hDW 0 0 1 (by ring)
        have hp2 : (0 : ℝ) • W.1 + (0 : ℝ) • W.2.1 + (1 : ℝ) • W.2.2 = W.2.2 := by simp
        dsimp only at hv; rw [hp2] at hv
        have h1δ : ((1 : ℝ) + δ) + (-δ) = 1 := by ring
        have haff := (hBaryAff W hDW h1δ p W.2.2).2.2
        have hle : 0 ≤ pcr_bary2 W (((1 : ℝ) + δ) • p + (-δ) • W.2.2) := hq.2.2
        rw [haff, hv.2.2] at hle
        nlinarith
    · refine interior_maximal ?_ ?_
      · rw [hHullEqBary W hDW]
        intro p ⟨h0, h1, h2⟩
        exact ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2⟩
      · have hCont1 : Continuous (pcr_bary1 W) := by
          change Continuous (fun x : ℝ × ℝ =>
            ((x.1 - W.1.1) * (W.2.2.2 - W.1.2) - (x.2 - W.1.2) * (W.2.2.1 - W.1.1)) /
              det2D (W.2.1 - W.1) (W.2.2 - W.1))
          exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
            ((continuous_snd.sub continuous_const).mul continuous_const)).div_const _
        have hCont2 : Continuous (pcr_bary2 W) := by
          change Continuous (fun x : ℝ × ℝ =>
            ((W.2.1.1 - W.1.1) * (x.2 - W.1.2) - (W.2.1.2 - W.1.2) * (x.1 - W.1.1)) /
              det2D (W.2.1 - W.1) (W.2.2 - W.1))
          exact (((continuous_const.mul (continuous_snd.sub continuous_const))).sub
            (continuous_const.mul (continuous_fst.sub continuous_const))).div_const _
        have hCont0 : Continuous (pcr_bary0 W) :=
          (continuous_const.sub hCont1).sub hCont2
        exact (isOpen_lt continuous_const hCont0).inter
          ((isOpen_lt continuous_const hCont1).inter (isOpen_lt continuous_const hCont2))

  have hIntNonempty : ∀ (W : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (W.2.1 - W.1) (W.2.2 - W.1) → (interior (triHull2D W)).Nonempty := by
    intro W hDW
    refine ⟨(1 / 3 : ℝ) • W.1 + (1 / 3 : ℝ) • W.2.1 + (1 / 3 : ℝ) • W.2.2, ?_⟩
    rw [hIntEqBary W hDW]
    obtain ⟨h0, h1, h2⟩ := hBaryOfComb W hDW (1 / 3) (1 / 3) (1 / 3) (by ring)
    exact ⟨by linarith, by linarith, by linarith⟩

  have hHullInterSup : ∀ (U₁ U₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      convexHull ℝ (tri2Verts U₁ ∩ tri2Verts U₂) ⊆ triHull2D U₁ ∩ triHull2D U₂ := by
    intro U₁ U₂
    exact convexHull_min
      (fun q hq => ⟨subset_convexHull ℝ _ hq.1, subset_convexHull ℝ _ hq.2⟩)
      ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))

  
  let split4 : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun T =>
      let m01 : ℝ × ℝ := (1 / 2 : ℝ) • (T.1 + T.2.1)
      let m12 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.1 + T.2.2)
      let m20 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.2 + T.1)
      [(T.1, m01, m20), (m01, T.2.1, m12), (m20, m12, T.2.2), (m12, m20, m01)]

  have hDetSub : ∀ (T U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) → U ∈ split4 T →
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) := by
    intro T U hDT hU
    have hEq : det2D (U.2.1 - U.1) (U.2.2 - U.1) =
        det2D (T.2.1 - T.1) (T.2.2 - T.1) / 4 := by
      simp only [split4, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl | rfl <;> { dsimp [det2D]; ring }
    linarith

  have hBndSub : ∀ (T U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (|(T.2.1 - T.1).1| ≤ B_x ∧ |(T.2.1 - T.1).2| ≤ B_y ∧
       |(T.2.2 - T.1).1| ≤ B_x ∧ |(T.2.2 - T.1).2| ≤ B_y ∧
       |(T.2.2 - T.2.1).1| ≤ B_x ∧ |(T.2.2 - T.2.1).2| ≤ B_y) →
      U ∈ split4 T →
      |(U.2.1 - U.1).1| ≤ B_x / 2 ∧ |(U.2.1 - U.1).2| ≤ B_y / 2 ∧
      |(U.2.2 - U.1).1| ≤ B_x / 2 ∧ |(U.2.2 - U.1).2| ≤ B_y / 2 ∧
      |(U.2.2 - U.2.1).1| ≤ B_x / 2 ∧ |(U.2.2 - U.2.1).2| ≤ B_y / 2 := by
    intro T U hTB hU
    rcases hTB with ⟨h10x, h10y, h20x, h20y, h21x, h21y⟩
    rw [abs_le] at h10x h10y h20x h20y h21x h21y
    dsimp at h10x h10y h20x h20y h21x h21y
    simp only [split4, List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl <;>
    { refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      { dsimp; rw [abs_le]; constructor <;> linarith } }

  have hSubBaryAll : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      let m01 : ℝ × ℝ := (1 / 2 : ℝ) • (T.1 + T.2.1)
      let m12 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.1 + T.2.2)
      let m20 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.2 + T.1)
      let T0 := (T.1, m01, m20)
      let T1 := (m01, T.2.1, m12)
      let T2 := (m20, m12, T.2.2)
      let T3 := (m12, m20, m01)
      ∀ p : ℝ × ℝ,
        (p ∈ triHull2D T0 ↔ 1 / 2 ≤ pcr_bary0 T p ∧ 0 ≤ pcr_bary1 T p ∧ 0 ≤ pcr_bary2 T p) ∧
        (p ∈ triHull2D T1 ↔ 0 ≤ pcr_bary0 T p ∧ 1 / 2 ≤ pcr_bary1 T p ∧ 0 ≤ pcr_bary2 T p) ∧
        (p ∈ triHull2D T2 ↔ 0 ≤ pcr_bary0 T p ∧ 0 ≤ pcr_bary1 T p ∧ 1 / 2 ≤ pcr_bary2 T p) ∧
        (p ∈ triHull2D T3 ↔ pcr_bary0 T p ≤ 1 / 2 ∧ pcr_bary1 T p ≤ 1 / 2 ∧ pcr_bary2 T p ≤ 1 / 2) ∧
        (p ∈ interior (triHull2D T0) ↔
          1 / 2 < pcr_bary0 T p ∧ 0 < pcr_bary1 T p ∧ 0 < pcr_bary2 T p) ∧
        (p ∈ interior (triHull2D T1) ↔
          0 < pcr_bary0 T p ∧ 1 / 2 < pcr_bary1 T p ∧ 0 < pcr_bary2 T p) ∧
        (p ∈ interior (triHull2D T2) ↔
          0 < pcr_bary0 T p ∧ 0 < pcr_bary1 T p ∧ 1 / 2 < pcr_bary2 T p) ∧
        (p ∈ interior (triHull2D T3) ↔
          pcr_bary0 T p < 1 / 2 ∧ pcr_bary1 T p < 1 / 2 ∧ pcr_bary2 T p < 1 / 2) := by
    intro T hDT m01 m12 m20 T0 T1 T2 T3 p
    have hDT0 : 0 < det2D (T0.2.1 - T0.1) (T0.2.2 - T0.1) :=
      hDetSub T T0 hDT (by simp [split4, T0, m01, m20])
    have hDT1 : 0 < det2D (T1.2.1 - T1.1) (T1.2.2 - T1.1) :=
      hDetSub T T1 hDT (by simp [split4, T1, m01, m12])
    have hDT2 : 0 < det2D (T2.2.1 - T2.1) (T2.2.2 - T2.1) :=
      hDetSub T T2 hDT (by simp [split4, T2, m20, m12])
    have hDT3 : 0 < det2D (T3.2.1 - T3.1) (T3.2.2 - T3.1) :=
      hDetSub T T3 hDT (by simp [split4, T3, m01, m12, m20])
    have hsum := hBarySum T p
    have hc0_sum : pcr_bary0 T p = 1 - pcr_bary1 T p - pcr_bary2 T p := rfl
    have hrec := hBaryRecon T hDT p
    have hEq0 : (2 * pcr_bary0 T p - 1) • T0.1 + (2 * pcr_bary1 T p) • T0.2.1 +
        (2 * pcr_bary2 T p) • T0.2.2 = p := by
      conv_rhs => rw [← hrec]
      rw [hc0_sum]; ext <;> { dsimp [T0, m01, m20]; ring }
    have hb0 := hBaryOfComb T0 hDT0 (2 * pcr_bary0 T p - 1) (2 * pcr_bary1 T p)
      (2 * pcr_bary2 T p) (by linarith)
    dsimp only at hb0; rw [hEq0] at hb0
    have hEq1 : (2 * pcr_bary0 T p) • T1.1 + (2 * pcr_bary1 T p - 1) • T1.2.1 +
        (2 * pcr_bary2 T p) • T1.2.2 = p := by
      conv_rhs => rw [← hrec]
      rw [hc0_sum]; ext <;> { dsimp [T1, m01, m12]; ring }
    have hb1 := hBaryOfComb T1 hDT1 (2 * pcr_bary0 T p) (2 * pcr_bary1 T p - 1)
      (2 * pcr_bary2 T p) (by linarith)
    dsimp only at hb1; rw [hEq1] at hb1
    have hEq2 : (2 * pcr_bary0 T p) • T2.1 + (2 * pcr_bary1 T p) • T2.2.1 +
        (2 * pcr_bary2 T p - 1) • T2.2.2 = p := by
      conv_rhs => rw [← hrec]
      rw [hc0_sum]; ext <;> { dsimp [T2, m20, m12]; ring }
    have hb2 := hBaryOfComb T2 hDT2 (2 * pcr_bary0 T p) (2 * pcr_bary1 T p)
      (2 * pcr_bary2 T p - 1) (by linarith)
    dsimp only at hb2; rw [hEq2] at hb2
    have hEq3 : (1 - 2 * pcr_bary0 T p) • T3.1 + (1 - 2 * pcr_bary1 T p) • T3.2.1 +
        (1 - 2 * pcr_bary2 T p) • T3.2.2 = p := by
      conv_rhs => rw [← hrec]
      rw [hc0_sum]; ext <;> { dsimp [T3, m01, m12, m20]; ring }
    have hb3 := hBaryOfComb T3 hDT3 (1 - 2 * pcr_bary0 T p) (1 - 2 * pcr_bary1 T p)
      (1 - 2 * pcr_bary2 T p) (by linarith)
    dsimp only at hb3; rw [hEq3] at hb3
    rw [hIntEqBary T0 hDT0, hIntEqBary T1 hDT1, hIntEqBary T2 hDT2, hIntEqBary T3 hDT3,
        hHullEqBary T0 hDT0, hHullEqBary T1 hDT1, hHullEqBary T2 hDT2, hHullEqBary T3 hDT3]
    simp only [Set.mem_ofPred, hb0.1, hb0.2.1, hb0.2.2, hb1.1, hb1.2.1, hb1.2.2,
      hb2.1, hb2.2.1, hb2.2.2, hb3.1, hb3.2.1, hb3.2.2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    { constructor <;> rintro ⟨c0, c1, c2⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩ }

  have hSubNest : ∀ (T U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) → U ∈ split4 T →
      triHull2D U ⊆ triHull2D T := by
    intro T U hDT hU p hp
    have hsum := hBarySum T p
    obtain ⟨hH0, hH1, hH2, hH3, _, _, _, _⟩ := hSubBaryAll T hDT p
    rw [hHullEqBary T hDT]
    simp only [split4, List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl
    · obtain ⟨c0, c1, c2⟩ := hH0.mp hp; exact ⟨by linarith, c1, c2⟩
    · obtain ⟨c0, c1, c2⟩ := hH1.mp hp; exact ⟨c0, by linarith, c2⟩
    · obtain ⟨c0, c1, c2⟩ := hH2.mp hp; exact ⟨c0, c1, by linarith⟩
    · obtain ⟨c0, c1, c2⟩ := hH3.mp hp; exact ⟨by linarith, by linarith, by linarith⟩

  have hSubPart : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      triHull2D T = {p : ℝ × ℝ | ∃ U ∈ split4 T, p ∈ triHull2D U} := by
    intro T hDT
    ext p
    simp only [Set.mem_ofPred]
    constructor
    · intro hp
      rw [hHullEqBary T hDT] at hp
      rcases hp with ⟨h0, h1, h2⟩
      obtain ⟨hH0, hH1, hH2, hH3, _, _, _, _⟩ := hSubBaryAll T hDT p
      by_cases c0 : 1 / 2 ≤ pcr_bary0 T p
      · exact ⟨_, List.mem_cons_self, hH0.mpr ⟨c0, h1, h2⟩⟩
      · by_cases c1 : 1 / 2 ≤ pcr_bary1 T p
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hH1.mpr ⟨h0, c1, h2⟩⟩
        · by_cases c2 : 1 / 2 ≤ pcr_bary2 T p
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
              hH2.mpr ⟨h0, h1, c2⟩⟩
          · exact ⟨_, List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
              hH3.mpr ⟨by linarith, by linarith, by linarith⟩⟩
    · rintro ⟨U, hU, hp⟩
      exact hSubNest T U hDT hU hp

  have hSubDisj : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ∀ (a b : Fin 4), a ≠ b →
        Disjoint (interior (triHull2D ((split4 T)[a.val]'(by simp [split4]))))
                 (interior (triHull2D ((split4 T)[b.val]'(by simp [split4])))) := by
    intro T hDT a b hab
    rw [Set.disjoint_left]
    intro p hpa hpb
    have hsum := hBarySum T p
    obtain ⟨_, _, _, _, hI0, hI1, hI2, hI3⟩ := hSubBaryAll T hDT p
    fin_cases a <;> fin_cases b <;> try exact hab rfl
    all_goals
      simp only [split4, List.getElem_cons_zero, List.getElem_cons_succ] at hpa hpb
    · obtain ⟨a0, _, _⟩ := hI0.mp hpa; obtain ⟨_, b1, b2⟩ := hI1.mp hpb; linarith
    · obtain ⟨a0, a1, _⟩ := hI0.mp hpa; obtain ⟨_, _, b2⟩ := hI2.mp hpb; linarith
    · obtain ⟨a0, _, _⟩ := hI0.mp hpa; obtain ⟨b0, _, _⟩ := hI3.mp hpb; linarith
    · obtain ⟨_, a1, a2⟩ := hI1.mp hpa; obtain ⟨b0, _, _⟩ := hI0.mp hpb; linarith
    · obtain ⟨a0, a1, _⟩ := hI1.mp hpa; obtain ⟨_, _, b2⟩ := hI2.mp hpb; linarith
    · obtain ⟨_, a1, _⟩ := hI1.mp hpa; obtain ⟨_, b1, _⟩ := hI3.mp hpb; linarith
    · obtain ⟨_, a1, a2⟩ := hI2.mp hpa; obtain ⟨b0, _, _⟩ := hI0.mp hpb; linarith
    · obtain ⟨a0, _, a2⟩ := hI2.mp hpa; obtain ⟨_, b1, _⟩ := hI1.mp hpb; linarith
    · obtain ⟨_, _, a2⟩ := hI2.mp hpa; obtain ⟨_, _, b2⟩ := hI3.mp hpb; linarith
    · obtain ⟨a0, _, _⟩ := hI3.mp hpa; obtain ⟨b0, _, _⟩ := hI0.mp hpb; linarith
    · obtain ⟨_, a1, _⟩ := hI3.mp hpa; obtain ⟨_, b1, _⟩ := hI1.mp hpb; linarith
    · obtain ⟨_, _, a2⟩ := hI3.mp hpa; obtain ⟨_, _, b2⟩ := hI2.mp hpb; linarith

  have hVertsDist : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      T.1 ≠ T.2.1 ∧ T.2.1 ≠ T.2.2 ∧ T.2.2 ≠ T.1 := by
    intro T hDT
    refine ⟨?_, ?_, ?_⟩ <;> intro hEq
    · rw [hEq] at hDT; dsimp [det2D] at hDT; linarith
    · rw [← hEq] at hDT; dsimp [det2D] at hDT; linarith
    · rw [hEq] at hDT; dsimp [det2D] at hDT; linarith

  have hWithinInter : ∀ (T U₁ U₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      U₁ ∈ split4 T → U₂ ∈ split4 T →
      triHull2D U₁ ∩ triHull2D U₂ = convexHull ℝ (tri2Verts U₁ ∩ tri2Verts U₂) := by
    intro T U₁ U₂ hDT hU₁ hU₂
    apply Set.Subset.antisymm _ (hHullInterSup U₁ U₂)
    let m01 : ℝ × ℝ := (1 / 2 : ℝ) • (T.1 + T.2.1)
    let m12 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.1 + T.2.2)
    let m20 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.2 + T.1)
    let T0 := (T.1, m01, m20)
    let T1 := (m01, T.2.1, m12)
    let T2 := (m20, m12, T.2.2)
    let T3 := (m12, m20, m01)
    have h01 : triHull2D T0 ∩ triHull2D T1 ⊆ convexHull ℝ (tri2Verts T0 ∩ tri2Verts T1) := by
      intro p ⟨hp0, hp1⟩
      have hsum := hBarySum T p
      have hrec := hBaryRecon T hDT p
      obtain ⟨hH0, hH1, _, _, _, _, _, _⟩ := hSubBaryAll T hDT p
      obtain ⟨a0, _, a2⟩ := hH0.mp hp0
      obtain ⟨_, b1, _⟩ := hH1.mp hp1
      have hc0 : pcr_bary0 T p = 1 / 2 := by linarith
      have hc1 : pcr_bary1 T p = 1 / 2 := by linarith
      have hc2 : pcr_bary2 T p = 0 := by linarith
      have hp_eq : p = m01 := by
        conv_lhs => rw [← hrec]
        rw [hc0, hc1, hc2]; ext <;> { dsimp [m01]; ring }
      rw [hp_eq]
      exact subset_convexHull ℝ (tri2Verts T0 ∩ tri2Verts T1)
        ⟨by simp [tri2Verts, T0], by simp [tri2Verts, T1]⟩
    have h02 : triHull2D T0 ∩ triHull2D T2 ⊆ convexHull ℝ (tri2Verts T0 ∩ tri2Verts T2) := by
      intro p ⟨hp0, hp2⟩
      have hsum := hBarySum T p
      have hrec := hBaryRecon T hDT p
      obtain ⟨hH0, _, hH2, _, _, _, _, _⟩ := hSubBaryAll T hDT p
      obtain ⟨a0, a1, _⟩ := hH0.mp hp0
      obtain ⟨_, _, b2⟩ := hH2.mp hp2
      have hc0 : pcr_bary0 T p = 1 / 2 := by linarith
      have hc1 : pcr_bary1 T p = 0 := by linarith
      have hc2 : pcr_bary2 T p = 1 / 2 := by linarith
      have hp_eq : p = m20 := by
        conv_lhs => rw [← hrec]
        rw [hc0, hc1, hc2]; ext <;> { dsimp [m20]; ring }
      rw [hp_eq]
      exact subset_convexHull ℝ (tri2Verts T0 ∩ tri2Verts T2)
        ⟨by simp [tri2Verts, T0], by simp [tri2Verts, T2]⟩
    have h12 : triHull2D T1 ∩ triHull2D T2 ⊆ convexHull ℝ (tri2Verts T1 ∩ tri2Verts T2) := by
      intro p ⟨hp1, hp2⟩
      have hsum := hBarySum T p
      have hrec := hBaryRecon T hDT p
      obtain ⟨_, hH1, hH2, _, _, _, _, _⟩ := hSubBaryAll T hDT p
      obtain ⟨a0, a1, _⟩ := hH1.mp hp1
      obtain ⟨_, _, b2⟩ := hH2.mp hp2
      have hc0 : pcr_bary0 T p = 0 := by linarith
      have hc1 : pcr_bary1 T p = 1 / 2 := by linarith
      have hc2 : pcr_bary2 T p = 1 / 2 := by linarith
      have hp_eq : p = m12 := by
        conv_lhs => rw [← hrec]
        rw [hc0, hc1, hc2]; ext <;> { dsimp [m12]; ring }
      rw [hp_eq]
      exact subset_convexHull ℝ (tri2Verts T1 ∩ tri2Verts T2)
        ⟨by simp [tri2Verts, T1], by simp [tri2Verts, T2]⟩
    have h03 : triHull2D T0 ∩ triHull2D T3 ⊆ convexHull ℝ (tri2Verts T0 ∩ tri2Verts T3) := by
      intro p ⟨hp0, hp3⟩
      have hsum := hBarySum T p
      have hrec := hBaryRecon T hDT p
      obtain ⟨hH0, _, _, hH3, _, _, _, _⟩ := hSubBaryAll T hDT p
      obtain ⟨a0, a1, a2⟩ := hH0.mp hp0
      obtain ⟨b0, _, _⟩ := hH3.mp hp3
      have hc0 : pcr_bary0 T p = 1 / 2 := by linarith
      have hc2 : pcr_bary2 T p = 1 / 2 - pcr_bary1 T p := by linarith
      have hp_eq : p = (2 * pcr_bary1 T p) • m01 + (2 * pcr_bary2 T p) • m20 := by
        conv_lhs => rw [← hrec]
        rw [hc0, hc2]; ext <;> { dsimp [m01, m20]; ring }
      rw [hp_eq]
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ (tri2Verts T0 ∩ tri2Verts T3)
          ⟨by simp [tri2Verts, T0], by simp [tri2Verts, T3]⟩)
        (subset_convexHull ℝ (tri2Verts T0 ∩ tri2Verts T3)
          ⟨by simp [tri2Verts, T0], by simp [tri2Verts, T3]⟩)
        (by linarith) (by linarith) (by linarith)
    have h13 : triHull2D T1 ∩ triHull2D T3 ⊆ convexHull ℝ (tri2Verts T1 ∩ tri2Verts T3) := by
      intro p ⟨hp1, hp3⟩
      have hsum := hBarySum T p
      have hrec := hBaryRecon T hDT p
      obtain ⟨_, hH1, _, hH3, _, _, _, _⟩ := hSubBaryAll T hDT p
      obtain ⟨a0, a1, a2⟩ := hH1.mp hp1
      obtain ⟨_, b1, _⟩ := hH3.mp hp3
      have hc1 : pcr_bary1 T p = 1 / 2 := by linarith
      have hc2 : pcr_bary2 T p = 1 / 2 - pcr_bary0 T p := by linarith
      have hp_eq : p = (2 * pcr_bary0 T p) • m01 + (2 * pcr_bary2 T p) • m12 := by
        conv_lhs => rw [← hrec]
        rw [hc1, hc2]; ext <;> { dsimp [m01, m12]; ring }
      rw [hp_eq]
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ (tri2Verts T1 ∩ tri2Verts T3)
          ⟨by simp [tri2Verts, T1], by simp [tri2Verts, T3]⟩)
        (subset_convexHull ℝ (tri2Verts T1 ∩ tri2Verts T3)
          ⟨by simp [tri2Verts, T1], by simp [tri2Verts, T3]⟩)
        (by linarith) (by linarith) (by linarith)
    have h23 : triHull2D T2 ∩ triHull2D T3 ⊆ convexHull ℝ (tri2Verts T2 ∩ tri2Verts T3) := by
      intro p ⟨hp2, hp3⟩
      have hsum := hBarySum T p
      have hrec := hBaryRecon T hDT p
      obtain ⟨_, _, hH2, hH3, _, _, _, _⟩ := hSubBaryAll T hDT p
      obtain ⟨a0, a1, a2⟩ := hH2.mp hp2
      obtain ⟨_, _, b2⟩ := hH3.mp hp3
      have hc2 : pcr_bary2 T p = 1 / 2 := by linarith
      have hc1 : pcr_bary1 T p = 1 / 2 - pcr_bary0 T p := by linarith
      have hp_eq : p = (2 * pcr_bary0 T p) • m20 + (2 * pcr_bary1 T p) • m12 := by
        conv_lhs => rw [← hrec]
        rw [hc2, hc1]; ext <;> { dsimp [m20, m12]; ring }
      rw [hp_eq]
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ (tri2Verts T2 ∩ tri2Verts T3)
          ⟨by simp [tri2Verts, T2], by simp [tri2Verts, T3]⟩)
        (subset_convexHull ℝ (tri2Verts T2 ∩ tri2Verts T3)
          ⟨by simp [tri2Verts, T2], by simp [tri2Verts, T3]⟩)
        (by linarith) (by linarith) (by linarith)
    change U₁ ∈ [T0, T1, T2, T3] at hU₁
    change U₂ ∈ [T0, T1, T2, T3] at hU₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU₁ hU₂
    rcases hU₁ with rfl | rfl | rfl | rfl <;> rcases hU₂ with rfl | rfl | rfl | rfl
    · rw [Set.inter_self, Set.inter_self]; exact Set.Subset.rfl
    · exact h01
    · exact h02
    · exact h03
    · rw [Set.inter_comm (triHull2D T1), Set.inter_comm (tri2Verts T1)]; exact h01
    · rw [Set.inter_self, Set.inter_self]; exact Set.Subset.rfl
    · exact h12
    · exact h13
    · rw [Set.inter_comm (triHull2D T2), Set.inter_comm (tri2Verts T2)]; exact h02
    · rw [Set.inter_comm (triHull2D T2), Set.inter_comm (tri2Verts T2)]; exact h12
    · rw [Set.inter_self, Set.inter_self]; exact Set.Subset.rfl
    · exact h23
    · rw [Set.inter_comm (triHull2D T3), Set.inter_comm (tri2Verts T3)]; exact h03
    · rw [Set.inter_comm (triHull2D T3), Set.inter_comm (tri2Verts T3)]; exact h13
    · rw [Set.inter_comm (triHull2D T3), Set.inter_comm (tri2Verts T3)]; exact h23
    · rw [Set.inter_self, Set.inter_self]; exact Set.Subset.rfl

  have hTrace0 : ∀ (T U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ∀ w ∈ tri2Verts T, U ∈ split4 T → w ∈ triHull2D U → w ∈ tri2Verts U := by
    intro T U hDT w hw hU hwU
    simp only [split4, List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hw with rfl | rfl | rfl
    · have hv := hBaryOfComb T hDT 1 0 0 (by ring)
      have hp : (1 : ℝ) • T.1 + (0 : ℝ) • T.2.1 + (0 : ℝ) • T.2.2 = T.1 := by simp
      dsimp only at hv; rw [hp] at hv
      obtain ⟨hH0, hH1, hH2, hH3, _, _, _, _⟩ := hSubBaryAll T hDT T.1
      rcases hU with rfl | rfl | rfl | rfl
      · simp [tri2Verts]
      · obtain ⟨_, c1, _⟩ := hH1.mp hwU; linarith [hv.2.1]
      · obtain ⟨_, _, c2⟩ := hH2.mp hwU; linarith [hv.2.2]
      · obtain ⟨c0, _, _⟩ := hH3.mp hwU; linarith [hv.1]
    · have hv := hBaryOfComb T hDT 0 1 0 (by ring)
      have hp : (0 : ℝ) • T.1 + (1 : ℝ) • T.2.1 + (0 : ℝ) • T.2.2 = T.2.1 := by simp
      dsimp only at hv; rw [hp] at hv
      obtain ⟨hH0, hH1, hH2, hH3, _, _, _, _⟩ := hSubBaryAll T hDT T.2.1
      rcases hU with rfl | rfl | rfl | rfl
      · obtain ⟨c0, _, _⟩ := hH0.mp hwU; linarith [hv.1]
      · simp [tri2Verts]
      · obtain ⟨_, _, c2⟩ := hH2.mp hwU; linarith [hv.2.2]
      · obtain ⟨_, c1, _⟩ := hH3.mp hwU; linarith [hv.2.1]
    · have hv := hBaryOfComb T hDT 0 0 1 (by ring)
      have hp : (0 : ℝ) • T.1 + (0 : ℝ) • T.2.1 + (1 : ℝ) • T.2.2 = T.2.2 := by simp
      dsimp only at hv; rw [hp] at hv
      obtain ⟨hH0, hH1, hH2, hH3, _, _, _, _⟩ := hSubBaryAll T hDT T.2.2
      rcases hU with rfl | rfl | rfl | rfl
      · obtain ⟨c0, _, _⟩ := hH0.mp hwU; linarith [hv.1]
      · obtain ⟨_, c1, _⟩ := hH1.mp hwU; linarith [hv.2.1]
      · simp [tri2Verts]
      · obtain ⟨_, _, c2⟩ := hH3.mp hwU; linarith [hv.2.2]

  have hTrace1 : ∀ (T U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ∀ u ∈ tri2Verts T, ∀ w ∈ tri2Verts T, u ≠ w →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, U ∈ split4 T →
      (1 - t) • u + t • w ∈ triHull2D U →
      (1 / 2 : ℝ) • (u + w) ∈ tri2Verts U ∧
      (t < 1 / 2 → u ∈ tri2Verts U) ∧
      (1 / 2 < t → w ∈ tri2Verts U) := by
    intro T U hDT u hu w hw huw t ht hU hpU
    have hCyc : ∀ {u' w' : ℝ × ℝ},
        ((u' = T.1 ∧ w' = T.2.1) ∨ (u' = T.2.1 ∧ w' = T.2.2) ∨ (u' = T.2.2 ∧ w' = T.1)) →
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) • u' + s • w' ∈ triHull2D U →
        (1 / 2 : ℝ) • (u' + w') ∈ tri2Verts U ∧
        (s < 1 / 2 → u' ∈ tri2Verts U) ∧
        (1 / 2 < s → w' ∈ tri2Verts U) := by
      intro u' w' hpair s hs hsU
      simp only [split4, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hv := hBaryOfComb T hDT (1 - s) s 0 (by ring)
        have hp : (1 - s) • T.1 + s • T.2.1 + (0 : ℝ) • T.2.2 = (1 - s) • T.1 + s • T.2.1 := by simp
        dsimp only at hv; rw [hp] at hv
        obtain ⟨hH0, hH1, hH2, hH3, _, _, _, _⟩ := hSubBaryAll T hDT ((1 - s) • T.1 + s • T.2.1)
        rcases hU with rfl | rfl | rfl | rfl
        · obtain ⟨c0, _, _⟩ := hH0.mp hsU
          exact ⟨by simp [tri2Verts], fun _ => by simp [tri2Verts], fun hgt => by linarith [hv.1]⟩
        · obtain ⟨_, c1, _⟩ := hH1.mp hsU
          exact ⟨by simp [tri2Verts], fun hlt => by linarith [hv.2.1], fun _ => by simp [tri2Verts]⟩
        · obtain ⟨_, _, c2⟩ := hH2.mp hsU; linarith [hv.2.2]
        · obtain ⟨c0, c1, _⟩ := hH3.mp hsU
          exact ⟨by simp [tri2Verts], fun hlt => by linarith [hv.1], fun hgt => by linarith [hv.2.1]⟩
      · have hv := hBaryOfComb T hDT 0 (1 - s) s (by ring)
        have hp : (0 : ℝ) • T.1 + (1 - s) • T.2.1 + s • T.2.2 =
            (1 - s) • T.2.1 + s • T.2.2 := by simp
        dsimp only at hv; rw [hp] at hv
        obtain ⟨hH0, hH1, hH2, hH3, _, _, _, _⟩ := hSubBaryAll T hDT ((1 - s) • T.2.1 + s • T.2.2)
        rcases hU with rfl | rfl | rfl | rfl
        · obtain ⟨c0, _, _⟩ := hH0.mp hsU; linarith [hv.1]
        · obtain ⟨_, c1, _⟩ := hH1.mp hsU
          exact ⟨by simp [tri2Verts], fun _ => by simp [tri2Verts], fun hgt => by linarith [hv.2.1]⟩
        · obtain ⟨_, _, c2⟩ := hH2.mp hsU
          exact ⟨by simp [tri2Verts], fun hlt => by linarith [hv.2.2], fun _ => by simp [tri2Verts]⟩
        · obtain ⟨_, c1, c2⟩ := hH3.mp hsU
          exact ⟨by simp [tri2Verts], fun hlt => by linarith [hv.2.1], fun hgt => by linarith [hv.2.2]⟩
      · have hv := hBaryOfComb T hDT s 0 (1 - s) (by ring)
        have hp : s • T.1 + (0 : ℝ) • T.2.1 + (1 - s) • T.2.2 =
            (1 - s) • T.2.2 + s • T.1 := by ext <;> { dsimp; ring }
        dsimp only at hv; rw [hp] at hv
        obtain ⟨hH0, hH1, hH2, hH3, _, _, _, _⟩ := hSubBaryAll T hDT ((1 - s) • T.2.2 + s • T.1)
        rcases hU with rfl | rfl | rfl | rfl
        · obtain ⟨c0, _, _⟩ := hH0.mp hsU
          exact ⟨by simp [tri2Verts], fun hlt => by linarith [hv.1], fun _ => by simp [tri2Verts]⟩
        · obtain ⟨_, c1, _⟩ := hH1.mp hsU; linarith [hv.2.1]
        · obtain ⟨_, _, c2⟩ := hH2.mp hsU
          exact ⟨by simp [tri2Verts], fun _ => by simp [tri2Verts], fun hgt => by linarith [hv.2.2]⟩
        · obtain ⟨c0, _, c2⟩ := hH3.mp hsU
          exact ⟨by simp [tri2Verts], fun hlt => by linarith [hv.2.2], fun hgt => by linarith [hv.1]⟩
    have hSwap : ∀ {u' w' : ℝ × ℝ},
        ((w' = T.1 ∧ u' = T.2.1) ∨ (w' = T.2.1 ∧ u' = T.2.2) ∨ (w' = T.2.2 ∧ u' = T.1)) →
        (1 - t) • u' + t • w' ∈ triHull2D U →
        (1 / 2 : ℝ) • (u' + w') ∈ tri2Verts U ∧
        (t < 1 / 2 → u' ∈ tri2Verts U) ∧
        (1 / 2 < t → w' ∈ tri2Verts U) := by
      intro u' w' hrev hp'
      have hs : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hp_eq : (1 - (1 - t)) • w' + (1 - t) • u' = (1 - t) • u' + t • w' := by
        ext <;> { dsimp; ring }
      obtain ⟨hm, hw', hu'⟩ := hCyc hrev (1 - t) hs (hp_eq.symm ▸ hp')
      rw [add_comm w' u'] at hm
      exact ⟨hm, fun hlt => hu' (by linarith), fun hgt => hw' (by linarith)⟩
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · exact absurd rfl huw
    · exact hCyc (Or.inl ⟨rfl, rfl⟩) t ht hpU
    · exact hSwap (Or.inr (Or.inr ⟨rfl, rfl⟩)) hpU
    · exact hSwap (Or.inl ⟨rfl, rfl⟩) hpU
    · exact absurd rfl huw
    · exact hCyc (Or.inr (Or.inl ⟨rfl, rfl⟩)) t ht hpU
    · exact hCyc (Or.inr (Or.inr ⟨rfl, rfl⟩)) t ht hpU
    · exact hSwap (Or.inr (Or.inl ⟨rfl, rfl⟩)) hpU
    · exact absurd rfl huw

  
  let Q' := cut2eaSubdivPolyOnce Q
  let pTris' := cut2eaMidSubdivOnce pTris
  let n := Q.length
  have hn_pos : 0 < n := by omega
  let gQ : Fin n → List (ℝ × ℝ) := fun i =>
    [Q[i.val]'i.isLt,
     (1 / 2 : ℝ) • (Q[i.val]'i.isLt + Q[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos))]
  have hgQ_len : ∀ x ∈ List.finRange n, (gQ x).length = 2 := fun _ _ => rfl
  have hQ'_def : Q' = (List.finRange n).flatMap gQ := rfl
  have hQ'_len : Q'.length = 2 * n := by
    rw [hQ'_def, flatMap_stride_len 2 (List.finRange n) gQ hgQ_len, List.length_finRange]
  have h3Q' : 3 ≤ Q'.length := by omega

  have hQ'_even : ∀ (i : ℕ) (hi : i < n),
      Q'[2 * i]'(by omega) = Q[i]'hi := by
    intro i hi
    have hi_fr : i < (List.finRange n).length := by rw [List.length_finRange]; exact hi
    have hfr_eq : (List.finRange n)[i]'hi_fr = ⟨i, hi⟩ := by ext; simp
    have h1 := flatMap_stride_get 2 (List.finRange n) gQ hgQ_len i hi_fr 0 (by omega)
    have hidx : 2 * i = 2 * i + 0 := by omega
    calc Q'[2 * i]'(by omega)
        = ((List.finRange n).flatMap gQ)[2 * i + 0]'(by
            rw [flatMap_stride_len 2 (List.finRange n) gQ hgQ_len, List.length_finRange]; omega) :=
          getElem_idx_eq Q' _ _ hidx
      _ = (gQ ((List.finRange n)[i]'hi_fr))[0]'(by simp [gQ]) := h1
      _ = Q[i]'hi := by simp [hfr_eq, gQ]

  have hQ'_odd : ∀ (i : ℕ) (hi : i < n),
      Q'[2 * i + 1]'(by omega) =
        (1 / 2 : ℝ) • (Q[i]'hi + Q[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
    intro i hi
    have hi_fr : i < (List.finRange n).length := by rw [List.length_finRange]; exact hi
    have hfr_eq : (List.finRange n)[i]'hi_fr = ⟨i, hi⟩ := by ext; simp
    have h1 := flatMap_stride_get 2 (List.finRange n) gQ hgQ_len i hi_fr 1 (by omega)
    calc Q'[2 * i + 1]'(by omega)
        = (gQ ((List.finRange n)[i]'hi_fr))[1]'(by simp [gQ]) := h1
      _ = (1 / 2 : ℝ) • (Q[i]'hi + Q[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
          simp [hfr_eq, gQ]

  have hHullEq : convexHull ℝ {q : ℝ × ℝ | q ∈ Q'} = convexHull ℝ {q : ℝ × ℝ | q ∈ Q} := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro q hq
      rw [Set.mem_ofPred, hQ'_def, List.mem_flatMap] at hq
      rcases hq with ⟨i, _, hqi⟩
      simp only [gQ, List.mem_cons, List.not_mem_nil, or_false] at hqi
      rcases hqi with rfl | rfl
      · exact subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q} (List.getElem_mem _)
      · rw [smul_add]
        exact (convex_convexHull ℝ {q : ℝ × ℝ | q ∈ Q})
          (subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q} (List.getElem_mem _))
          (subset_convexHull ℝ {q : ℝ × ℝ | q ∈ Q} (List.getElem_mem _))
          (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
          (by norm_num) (by norm_num) (by norm_num)
    · apply convexHull_mono
      intro q hq
      rw [Set.mem_ofPred] at hq ⊢
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      rw [← hQ'_even i hi]
      exact List.getElem_mem _

  let subdivDirEdge : ((ℝ × ℝ) × (ℝ × ℝ)) → List ((ℝ × ℝ) × (ℝ × ℝ)) := fun e =>
    [(e.1, (1 / 2 : ℝ) • (e.1 + e.2)), ((1 / 2 : ℝ) • (e.1 + e.2), e.2)]
  have hSubEdge_len : ∀ e ∈ polyDirEdges Q, (subdivDirEdge e).length = 2 := fun _ _ => rfl

  have hPolyDirEdgesEq : polyDirEdges Q' = (polyDirEdges Q).flatMap subdivDirEdge := by
    have hpdeQ_len : (polyDirEdges Q).length = n := by simp [polyDirEdges, n]
    have hpdeQ'_len : (polyDirEdges Q').length = 2 * n := by simp [polyDirEdges, hQ'_len]
    have hRHS_len : ((polyDirEdges Q).flatMap subdivDirEdge).length = 2 * n := by
      rw [flatMap_stride_len 2 (polyDirEdges Q) subdivDirEdge hSubEdge_len, hpdeQ_len]
    refine List.ext_getElem (hpdeQ'_len.trans hRHS_len.symm) (fun r hr₁ hr₂ => ?_)
    have hr_lt : r < 2 * n := hpdeQ'_len ▸ hr₁
    let i : ℕ := r / 2
    let j : ℕ := r % 2
    have hi : i < n := Nat.div_lt_of_lt_mul hr_lt
    have hj : j < 2 := Nat.mod_lt r (by omega)
    have hr_decomp : 2 * i + j = r := Nat.div_add_mod r 2
    have hi_pde : i < (polyDirEdges Q).length := hpdeQ_len.symm ▸ hi
    have hpdeQ_i : (polyDirEdges Q)[i]'hi_pde =
        (Q[i]'hi, Q[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
      simp [polyDirEdges, n]
    have hRHS_get : ((polyDirEdges Q).flatMap subdivDirEdge)[r]'hr₂ =
        (subdivDirEdge ((polyDirEdges Q)[i]'hi_pde))[j]'(by simp [subdivDirEdge]; omega) := by
      calc ((polyDirEdges Q).flatMap subdivDirEdge)[r]'hr₂
          = ((polyDirEdges Q).flatMap subdivDirEdge)[2 * i + j]'(hr_decomp.symm ▸ hr₂) :=
            getElem_idx_eq _ _ _ hr_decomp.symm
        _ = (subdivDirEdge ((polyDirEdges Q)[i]'hi_pde))[j]'(by simp [subdivDirEdge]; omega) :=
            flatMap_stride_get 2 (polyDirEdges Q) subdivDirEdge hSubEdge_len i hi_pde j hj
    have hLHS_get : (polyDirEdges Q')[r]'hr₁ =
        (Q'[r]'(by omega), Q'[(r + 1) % Q'.length]'(Nat.mod_lt _ (by omega))) := by
      simp [polyDirEdges]
    rw [hLHS_get, hRHS_get, hpdeQ_i]
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with hj0 | hj1
    · have hr_even : r = 2 * i := by omega
      have hmod : (r + 1) % Q'.length = 2 * i + 1 := by
        rw [hr_even, hQ'_len]
        exact Nat.mod_eq_of_lt (by omega)
      have hfst : Q'[r]'(by omega) = Q[i]'hi := by
        rw [getElem_idx_eq Q' (by omega) (by omega) hr_even]
        exact hQ'_even i hi
      have hsnd : Q'[(r + 1) % Q'.length]'(Nat.mod_lt _ (by omega)) =
          (1 / 2 : ℝ) • (Q[i]'hi + Q[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
        rw [getElem_idx_eq Q' _ (by omega) hmod]
        exact hQ'_odd i hi
      simp [hj0, subdivDirEdge, hfst, hsnd]
    · have hr_odd : r = 2 * i + 1 := by omega
      have hmod : (r + 1) % Q'.length = 2 * ((i + 1) % n) := by
        calc (r + 1) % Q'.length
            = (2 * (i + 1)) % (2 * n) := by rw [hQ'_len, show r + 1 = 2 * (i + 1) by omega]
          _ = 2 * ((i + 1) % n) := Nat.mul_mod_mul_left 2 (i + 1) n
      have hfst : Q'[r]'(by omega) =
          (1 / 2 : ℝ) • (Q[i]'hi + Q[(i + 1) % n]'(Nat.mod_lt _ hn_pos)) := by
        rw [getElem_idx_eq Q' (by omega) (by omega) hr_odd]
        exact hQ'_odd i hi
      have hsnd : Q'[(r + 1) % Q'.length]'(Nat.mod_lt _ (by omega)) =
          Q[(i + 1) % n]'(Nat.mod_lt _ hn_pos) := by
        have hlt2 : 2 * ((i + 1) % n) < Q'.length := by
          have := Nat.mod_lt (i + 1) hn_pos
          omega
        rw [getElem_idx_eq Q' _ hlt2 hmod]
        exact hQ'_even ((i + 1) % n) (Nat.mod_lt _ hn_pos)
      simp [hj1, subdivDirEdge, hfst, hsnd]

  have hDirEdgeHalf : ∀ e ∈ polyDirEdges Q,
      (e.1, (1 / 2 : ℝ) • (e.1 + e.2)) ∈ polyDirEdges Q' := by
    intro e he
    rw [hPolyDirEdgesEq, List.mem_flatMap]
    exact ⟨e, he, List.mem_cons_self⟩

  let newIntOf : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → List ((ℝ × ℝ) × (ℝ × ℝ)) := fun T =>
    let m01 : ℝ × ℝ := (1 / 2 : ℝ) • (T.1 + T.2.1)
    let m12 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.1 + T.2.2)
    let m20 : ℝ × ℝ := (1 / 2 : ℝ) • (T.2.2 + T.1)
    [(m01, m20), (m12, m01), (m20, m12)]

  have hSingleTriMset : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      (triDirEdges (split4 T) : Multiset ((ℝ × ℝ) × (ℝ × ℝ))) =
        ↑((triDirEdges [T]).flatMap subdivDirEdge) + ↑(newIntOf T) +
          ↑((newIntOf T).map Prod.swap) := by
    intro T
    simp only [triDirEdges, split4, subdivDirEdge, newIntOf, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, Prod.swap]
    simp only [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil]
    abel

  have hAllTrisMset : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      (triDirEdges (cut2eaMidSubdivOnce L) : Multiset ((ℝ × ℝ) × (ℝ × ℝ))) =
        ↑((triDirEdges L).flatMap subdivDirEdge) + ↑(L.flatMap newIntOf) +
          ↑((L.flatMap newIntOf).map Prod.swap) := by
    intro L
    induction L with
    | nil => rfl
    | cons T Ts ih =>
      have h1 : triDirEdges (cut2eaMidSubdivOnce (T :: Ts)) =
          triDirEdges (split4 T) ++ triDirEdges (cut2eaMidSubdivOnce Ts) := by
        simp [cut2eaMidSubdivOnce, split4, triDirEdges]
      have h2 : (triDirEdges (T :: Ts)).flatMap subdivDirEdge =
          (triDirEdges [T]).flatMap subdivDirEdge ++ (triDirEdges Ts).flatMap subdivDirEdge := by
        simp [triDirEdges]
      have h3 : (T :: Ts).flatMap newIntOf = newIntOf T ++ Ts.flatMap newIntOf := rfl
      have h4 : ((T :: Ts).flatMap newIntOf).map Prod.swap =
          (newIntOf T).map Prod.swap ++ (Ts.flatMap newIntOf).map Prod.swap := by
        rw [h3, List.map_append]
      rw [h1, h2, h4, h3, ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add,
          ← Multiset.coe_add, hSingleTriMset T, ih]
      abel

  have hSwapSubdivMset : ∀ E : List ((ℝ × ℝ) × (ℝ × ℝ)),
      (((E.map Prod.swap).flatMap subdivDirEdge) : Multiset ((ℝ × ℝ) × (ℝ × ℝ))) =
        ↑((E.flatMap subdivDirEdge).map Prod.swap) := by
    intro E
    induction E with
    | nil => rfl
    | cons e es ih =>
      rcases e with ⟨a, b⟩
      have hhead : ((subdivDirEdge (Prod.swap (a, b))) : Multiset ((ℝ × ℝ) × (ℝ × ℝ))) =
          ↑((subdivDirEdge (a, b)).map Prod.swap) := by
        simp only [subdivDirEdge, Prod.swap, List.map_cons, List.map_nil]
        rw [add_comm b a]
        exact Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ [])
      simp only [List.map_cons, List.flatMap_cons, List.map_append, ← Multiset.coe_add]
      rw [hhead, ih]

  let intEdges' : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    intEdges.flatMap subdivDirEdge ++ pTris.flatMap newIntOf

  have hPerm' : (triDirEdges pTris').Perm
      (polyDirEdges Q' ++ intEdges' ++ intEdges'.map Prod.swap) := by
    rw [← Multiset.coe_eq_coe]
    have hPermSub :
        ((triDirEdges pTris).flatMap subdivDirEdge : Multiset ((ℝ × ℝ) × (ℝ × ℝ))) =
        ↑((polyDirEdges Q ++ intEdges ++ intEdges.map Prod.swap).flatMap subdivDirEdge) :=
      Multiset.coe_eq_coe.mpr
        (hPerm.flatMap (f := subdivDirEdge) (g := subdivDirEdge) (fun _ _ => List.Perm.rfl))
    rw [hAllTrisMset pTris, hPermSub]
    simp only [intEdges', List.flatMap_append, List.map_append, ← hPolyDirEdgesEq,
      ← Multiset.coe_add, hSwapSubdivMset intEdges]
    abel

  
  have hSplit4_len : ∀ T ∈ pTris, (split4 T).length = 4 := fun _ _ => rfl
  have hpTris'_def : pTris' = pTris.flatMap split4 := rfl
  have hpTris'_len : pTris'.length = 4 * pTris.length :=
    flatMap_stride_len 4 pTris split4 hSplit4_len

  have hDisj' : ∀ r s : Fin pTris'.length, r ≠ s →
      Disjoint (interior (triHull2D (pTris'[r.val]'r.isLt)))
               (interior (triHull2D (pTris'[s.val]'s.isLt))) := by
    intro r s hrs
    have hr4 : r.val < 4 * pTris.length := hpTris'_len ▸ r.isLt
    have hs4 : s.val < 4 * pTris.length := hpTris'_len ▸ s.isLt
    let ir : ℕ := r.val / 4
    let jr : ℕ := r.val % 4
    let is_ : ℕ := s.val / 4
    let js : ℕ := s.val % 4
    have hir : ir < pTris.length := Nat.div_lt_of_lt_mul hr4
    have hjr : jr < 4 := Nat.mod_lt r.val (by omega)
    have his : is_ < pTris.length := Nat.div_lt_of_lt_mul hs4
    have hjs : js < 4 := Nat.mod_lt s.val (by omega)
    have hr_eq : pTris'[r.val]'r.isLt = (split4 (pTris[ir]'hir))[jr]'(by simp [split4]; exact hjr) := by
      calc pTris'[r.val]'r.isLt
          = (pTris.flatMap split4)[4 * ir + jr]'(by rw [Nat.div_add_mod]; exact r.isLt) :=
            getElem_idx_eq pTris' r.isLt _ (Nat.div_add_mod r.val 4).symm
        _ = (split4 (pTris[ir]'hir))[jr]'(by simp [split4]; exact hjr) :=
            flatMap_stride_get 4 pTris split4 hSplit4_len ir hir jr hjr
    have hs_eq : pTris'[s.val]'s.isLt = (split4 (pTris[is_]'his))[js]'(by simp [split4]; exact hjs) := by
      calc pTris'[s.val]'s.isLt
          = (pTris.flatMap split4)[4 * is_ + js]'(by rw [Nat.div_add_mod]; exact s.isLt) :=
            getElem_idx_eq pTris' s.isLt _ (Nat.div_add_mod s.val 4).symm
        _ = (split4 (pTris[is_]'his))[js]'(by simp [split4]; exact hjs) :=
            flatMap_stride_get 4 pTris split4 hSplit4_len is_ his js hjs
    rw [hr_eq, hs_eq]
    by_cases hij : ir = is_
    · have hSameParent : (split4 (pTris[is_]'his))[js]'(by simp [split4]; exact hjs) =
          (split4 (pTris[ir]'hir))[js]'(by simp [split4]; exact hjs) := by
        congr 2
        exact getElem_idx_eq pTris his hir hij.symm
      rw [hSameParent]
      have hj_ne : (⟨jr, hjr⟩ : Fin 4) ≠ ⟨js, hjs⟩ := by
        intro hEq
        have hval : jr = js := congrArg Fin.val hEq
        have hrs_val : r.val = s.val := by
          calc r.val = 4 * ir + jr := (Nat.div_add_mod r.val 4).symm
            _ = 4 * is_ + js := by rw [hij, hval]
            _ = s.val := Nat.div_add_mod s.val 4
        exact hrs (Fin.ext hrs_val)
      exact hSubDisj (pTris[ir]'hir) (hDet _ (List.getElem_mem _)) ⟨jr, hjr⟩ ⟨js, hjs⟩ hj_ne
    · have hSub_r : triHull2D ((split4 (pTris[ir]'hir))[jr]'(by simp [split4]; exact hjr)) ⊆
          triHull2D (pTris[ir]'hir) :=
        hSubNest _ _ (hDet _ (List.getElem_mem _)) (List.getElem_mem _)
      have hSub_s : triHull2D ((split4 (pTris[is_]'his))[js]'(by simp [split4]; exact hjs)) ⊆
          triHull2D (pTris[is_]'his) :=
        hSubNest _ _ (hDet _ (List.getElem_mem _)) (List.getElem_mem _)
      exact Disjoint.mono (interior_mono hSub_r) (interior_mono hSub_s)
        (hDisj ⟨ir, hir⟩ ⟨is_, his⟩ (fun hEq => hij (congrArg Fin.val hEq)))

  have hDet' : ∀ U ∈ pTris', 0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) := by
    intro U hU
    rw [hpTris'_def, List.mem_flatMap] at hU
    rcases hU with ⟨T, hT, hUT⟩
    exact hDetSub T U (hDet T hT) hUT

  have hVertsNe' : ∀ r s : Fin pTris'.length, r ≠ s →
      tri2Verts (pTris'[r.val]'r.isLt) ≠ tri2Verts (pTris'[s.val]'s.isLt) := by
    intro r s hrs hEq
    have hHullEqRS : triHull2D (pTris'[r.val]'r.isLt) = triHull2D (pTris'[s.val]'s.isLt) :=
      congrArg (convexHull ℝ) hEq
    obtain ⟨x, hx⟩ := hIntNonempty (pTris'[r.val]'r.isLt) (hDet' _ (List.getElem_mem _))
    exact Disjoint.ne_of_mem (hDisj' r s hrs) hx (hHullEqRS ▸ hx) rfl

  have h3_eq_of_sub : ∀ {a b c x y z : ℝ × ℝ},
      a ≠ b → b ≠ c → c ≠ a →
      a ∈ ({x, y, z} : Set (ℝ × ℝ)) →
      b ∈ ({x, y, z} : Set (ℝ × ℝ)) →
      c ∈ ({x, y, z} : Set (ℝ × ℝ)) →
      ({a, b, c} : Set (ℝ × ℝ)) = {x, y, z} := by
    intro a b c x y z hab hbc hca ha hb hc
    rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first | contradiction | (ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; try tauto)

  have hInter' : ∀ U₁ ∈ pTris', ∀ U₂ ∈ pTris',
      triHull2D U₁ ∩ triHull2D U₂ = convexHull ℝ (tri2Verts U₁ ∩ tri2Verts U₂) := by
    intro U₁ hU₁ U₂ hU₂
    rw [hpTris'_def, List.mem_flatMap] at hU₁ hU₂
    rcases hU₁ with ⟨T₁, hT₁, hU₁T₁⟩
    rcases hU₂ with ⟨T₂, hT₂, hU₂T₂⟩
    by_cases hTT : T₁ = T₂
    · subst hTT
      exact hWithinInter T₁ U₁ U₂ (hDet T₁ hT₁) hU₁T₁ hU₂T₂
    · apply Set.Subset.antisymm _ (hHullInterSup U₁ U₂)
      intro p ⟨hpU₁, hpU₂⟩
      have hDT₁ := hDet T₁ hT₁
      have hDT₂ := hDet T₂ hT₂
      obtain ⟨i₁, hi₁, hEqT₁⟩ := List.mem_iff_getElem.mp hT₁
      obtain ⟨i₂, hi₂, hEqT₂⟩ := List.mem_iff_getElem.mp hT₂
      have hi_ne : (⟨i₁, hi₁⟩ : Fin pTris.length) ≠ ⟨i₂, hi₂⟩ := by
        intro hEq
        have hij : i₁ = i₂ := congrArg Fin.val hEq
        subst hij
        exact hTT (hEqT₁.symm.trans hEqT₂)
      have hVertsT_ne : tri2Verts T₁ ≠ tri2Verts T₂ := by
        rw [← hEqT₁, ← hEqT₂]
        exact hVertsNe ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hi_ne
      have hpT : p ∈ convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂) := by
        rw [← hInter T₁ hT₁ T₂ hT₂]
        exact ⟨hSubNest T₁ U₁ hDT₁ hU₁T₁ hpU₁, hSubNest T₂ U₂ hDT₂ hU₂T₂ hpU₂⟩
      obtain ⟨hne01, hne12, hne20⟩ := hVertsDist T₁ hDT₁
      have hSingleCase : ∀ {w : ℝ × ℝ},
          w ∈ tri2Verts T₁ → w ∈ tri2Verts T₂ →
          tri2Verts T₁ ∩ tri2Verts T₂ ⊆ {w} →
          p ∈ convexHull ℝ (tri2Verts U₁ ∩ tri2Verts U₂) := by
        intro w hw₁ hw₂ hSubW
        have hp_w : p ∈ convexHull ℝ ({w} : Set (ℝ × ℝ)) := convexHull_mono hSubW hpT
        rw [convexHull_singleton, Set.mem_singleton_iff] at hp_w
        subst hp_w
        exact subset_convexHull ℝ _
          ⟨hTrace0 T₁ U₁ hDT₁ p hw₁ hU₁T₁ hpU₁, hTrace0 T₂ U₂ hDT₂ p hw₂ hU₂T₂ hpU₂⟩
      have hPairCase : ∀ {u w : ℝ × ℝ},
          u ≠ w → u ∈ tri2Verts T₁ → u ∈ tri2Verts T₂ →
          w ∈ tri2Verts T₁ → w ∈ tri2Verts T₂ →
          tri2Verts T₁ ∩ tri2Verts T₂ ⊆ {u, w} →
          p ∈ convexHull ℝ (tri2Verts U₁ ∩ tri2Verts U₂) := by
        intro u w huw hu₁ hu₂ hw₁ hw₂ hSubUW
        have hp_uw : p ∈ convexHull ℝ ({u, w} : Set (ℝ × ℝ)) := convexHull_mono hSubUW hpT
        rw [convexHull_pair, segment_eq_image] at hp_uw
        rcases hp_uw with ⟨t, ht, hpt⟩
        dsimp only at hpt
        have hpU₁' : (1 - t) • u + t • w ∈ triHull2D U₁ := by rwa [hpt]
        have hpU₂' : (1 - t) • u + t • w ∈ triHull2D U₂ := by rwa [hpt]
        obtain ⟨hm₁, hu_lt₁, hw_gt₁⟩ :=
          hTrace1 T₁ U₁ hDT₁ u hu₁ w hw₁ huw t ht hU₁T₁ hpU₁'
        obtain ⟨hm₂, hu_lt₂, hw_gt₂⟩ :=
          hTrace1 T₂ U₂ hDT₂ u hu₂ w hw₂ huw t ht hU₂T₂ hpU₂'
        let m : ℝ × ℝ := (1 / 2 : ℝ) • (u + w)
        have hm : m ∈ tri2Verts U₁ ∩ tri2Verts U₂ := ⟨hm₁, hm₂⟩
        rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
        · have hu : u ∈ tri2Verts U₁ ∩ tri2Verts U₂ := ⟨hu_lt₁ hlt, hu_lt₂ hlt⟩
          have hp_comb : p = (1 - 2 * t) • u + (2 * t) • m := by
            rw [← hpt]; ext <;> { dsimp [m]; ring }
          rw [hp_comb]
          exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hm)
            (by linarith [ht.1]) (by linarith [ht.1]) (by ring)
        · have hp_m : p = m := by rw [← hpt]; ext <;> { dsimp [m]; ring }
          rw [hp_m]
          exact subset_convexHull ℝ _ hm
        · have hw : w ∈ tri2Verts U₁ ∩ tri2Verts U₂ := ⟨hw_gt₁ hgt, hw_gt₂ hgt⟩
          have hp_comb : p = (2 - 2 * t) • m + (2 * t - 1) • w := by
            rw [← hpt]; ext <;> { dsimp [m]; ring }
          rw [hp_comb]
          exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hm) (subset_convexHull ℝ _ hw)
            (by linarith [ht.2]) (by linarith) (by ring)
      by_cases b0 : T₁.1 ∈ tri2Verts T₂ <;>
      by_cases b1 : T₁.2.1 ∈ tri2Verts T₂ <;>
      by_cases b2 : T₁.2.2 ∈ tri2Verts T₂
      · exact absurd (h3_eq_of_sub hne01 hne12 hne20 b0 b1 b2) hVertsT_ne
      · refine hPairCase hne01 (by simp [tri2Verts]) b0 (by simp [tri2Verts]) b1 ?_
        rintro q ⟨hq₁, hq₂⟩
        rcases hq₁ with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hq₂ b2
      · refine hPairCase hne20.symm (by simp [tri2Verts]) b0 (by simp [tri2Verts]) b2 ?_
        rintro q ⟨hq₁, hq₂⟩
        rcases hq₁ with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hq₂ b1
        · exact Or.inr rfl
      · refine hSingleCase (by simp [tri2Verts]) b0 ?_
        rintro q ⟨hq₁, hq₂⟩
        rcases hq₁ with rfl | rfl | rfl
        · rfl
        · exact absurd hq₂ b1
        · exact absurd hq₂ b2
      · refine hPairCase hne12 (by simp [tri2Verts]) b1 (by simp [tri2Verts]) b2 ?_
        rintro q ⟨hq₁, hq₂⟩
        rcases hq₁ with rfl | rfl | rfl
        · exact absurd hq₂ b0
        · exact Or.inl rfl
        · exact Or.inr rfl
      · refine hSingleCase (by simp [tri2Verts]) b1 ?_
        rintro q ⟨hq₁, hq₂⟩
        rcases hq₁ with rfl | rfl | rfl
        · exact absurd hq₂ b0
        · rfl
        · exact absurd hq₂ b2
      · refine hSingleCase (by simp [tri2Verts]) b2 ?_
        rintro q ⟨hq₁, hq₂⟩
        rcases hq₁ with rfl | rfl | rfl
        · exact absurd hq₂ b0
        · exact absurd hq₂ b1
        · rfl
      · have hEmpty : tri2Verts T₁ ∩ tri2Verts T₂ = ∅ := by
          ext q
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          rintro (rfl | rfl | rfl) hq₂
          · exact b0 hq₂
          · exact b1 hq₂
          · exact b2 hq₂
        rw [hEmpty, convexHull_empty] at hpT
        exact hpT.elim

  have hCov' : convexHull ℝ {q : ℝ × ℝ | q ∈ Q'} =
      {p : ℝ × ℝ | ∃ U ∈ pTris', p ∈ triHull2D U} := by
    rw [hHullEq, hCov]
    ext p
    simp only [Set.mem_ofPred, hpTris'_def, List.mem_flatMap]
    constructor
    · rintro ⟨T, hT, hpT⟩
      rw [hSubPart T (hDet T hT)] at hpT
      rcases hpT with ⟨U, hUT, hpU⟩
      exact ⟨U, ⟨T, hT, hUT⟩, hpU⟩
    · rintro ⟨U, ⟨T, hT, hUT⟩, hpU⟩
      exact ⟨T, hT, hSubNest T U (hDet T hT) hUT hpU⟩

  have hBdrySeg' : ∀ r : Fin Q'.length,
      ∃ U ∈ pTris',
        Q'[r.val]'r.isLt ∈ tri2Verts U ∧
        Q'[(r.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) ∈ tri2Verts U := by
    intro r
    let e := (Q'[r.val]'r.isLt,
      Q'[(r.val + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))
    have he_poly : e ∈ polyDirEdges Q' :=
      List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
    have he_tri : e ∈ triDirEdges pTris' :=
      hPerm'.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ he_poly))
    rcases List.mem_flatMap.mp he_tri with ⟨U, hU, he_in⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
    rcases he_in with hEq | hEq | hEq
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      exact ⟨U, hU, h1 ▸ by simp [tri2Verts], h2 ▸ by simp [tri2Verts]⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      exact ⟨U, hU, h1 ▸ by simp [tri2Verts], h2 ▸ by simp [tri2Verts]⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      exact ⟨U, hU, h1 ▸ by simp [tri2Verts], h2 ▸ by simp [tri2Verts]⟩

  have hConf' : IsConformingPolyTri2D Q' pTris' :=
    ⟨hDet', hVertsNe', hInter', hDisj', hCov', hBdrySeg', ⟨intEdges', hPerm'⟩⟩

  have hBnd' : ∀ T' ∈ pTris',
      |(T'.2.1 - T'.1).1| ≤ B_x / 2 ∧ |(T'.2.1 - T'.1).2| ≤ B_y / 2 ∧
      |(T'.2.2 - T'.1).1| ≤ B_x / 2 ∧ |(T'.2.2 - T'.1).2| ≤ B_y / 2 ∧
      |(T'.2.2 - T'.2.1).1| ≤ B_x / 2 ∧ |(T'.2.2 - T'.2.1).2| ≤ B_y / 2 := by
    intro T' hT'
    rw [hpTris'_def, List.mem_flatMap] at hT'
    rcases hT' with ⟨T, hT, hT'T⟩
    exact hBndSub T T' (hBnd T hT) hT'T

  have hNest' : ∀ T' ∈ pTris', ∃ T ∈ pTris, triHull2D T' ⊆ triHull2D T := by
    intro T' hT'
    rw [hpTris'_def, List.mem_flatMap] at hT'
    rcases hT' with ⟨T, hT, hT'T⟩
    exact ⟨T, hT, hSubNest T T' (hDet T hT) hT'T⟩

  exact ⟨h3Q', hHullEq, hDirEdgeHalf, hConf', hBnd', hNest'⟩

