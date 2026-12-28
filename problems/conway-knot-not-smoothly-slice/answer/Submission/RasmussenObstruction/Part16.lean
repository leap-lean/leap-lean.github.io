import ChallengeDeps
import Mathlib
import Submission.Defs.RasmussenObstruction.Part

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem r2_bigon_event_sync_to_discrete_insert (polys_s polys_b : List (List R3)) (scs : List ℕ) (q : ℕ)
    (hKit : CurlStabilizesValidSpec)
    (hSurf_s : IsValidSurfLabeling polys_s scs q)
    (hSurf_b : IsValidSurfLabeling polys_b scs q)
    (hVal_s : IsValidCheckerboardLink (extractCheckerboardLink polys_s scs q))
    (hVal_b : IsValidCheckerboardLink (extractCheckerboardLink polys_b scs q))
    (hEv : R2BigonEventSync polys_s polys_b) :
    IsDiscreteR2BigonInsert
      (extractCheckerboardLink polys_s scs q)
      (extractCheckerboardLink polys_b scs q) :=
by
  let HasCyc : List (ℕ × ℕ) → ℕ → ℕ → Prop := fun xs p_out p_in =>
    ∃ (idx : ℕ) (hidx : idx < xs.length),
      (xs[idx]'hidx).2 = p_out ∧
      (xs[(idx + 1) % xs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx))).1 = p_in

  rcases hKit with ⟨_, _, _, hPermVal, _, _, hArcKit, _, hFreePerm, hCrPerm, _⟩
  rcases hEv with ⟨_, hLen_eq, hCat_s, hCat_b, hGerm,
    h_cr, σ_cr, cO, cU, oPosFirst, uPosFirst,
    hcO, hcU, hExtSync, hPosCr, hNegCr, hOther, hSplit⟩

  
  have h_block4_getD : ∀ {α β : Type} (xs : List α) (f : α → List β) (d : β),
      (∀ x, (f x).length = 4) →
      ∀ (r : ℕ) (hr : r < xs.length) (j : ℕ), j < 4 →
        (xs.flatMap f).getD (4 * r + j) d = (f (xs[r]'hr)).getD j d := by
    intro α β xs f d hflen
    induction xs with
    | nil => intro r hr; exact absurd hr (Nat.not_lt_zero _)
    | cons hd tl ih =>
        intro r hr j hj
        have hhd : (f hd).length = 4 := hflen hd
        have htl_len : (tl.flatMap f).length = 4 * tl.length := by
          clear hr ih
          induction tl with
          | nil => simp
          | cons a as iha => simp [List.flatMap_cons, hflen a, iha]; omega
        cases r with
        | zero =>
            have hlt1 : j < (f hd ++ tl.flatMap f).length := by simp [hhd]; omega
            have hlt2 : j < (f hd).length := by omega
            simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
            rw [List.getD_eq_getElem _ d hlt1, List.getD_eq_getElem _ d hlt2,
              List.getElem_append_left hlt2]
        | succ r' =>
            have hr' : r' < tl.length := by simpa using hr
            have hlt1 : 4 * (r' + 1) + j < (f hd ++ tl.flatMap f).length := by
              simp [hhd, htl_len]; omega
            have hlt2 : 4 * r' + j < (tl.flatMap f).length := by omega
            simp only [List.flatMap_cons, List.getElem_cons_succ]
            have hidx_eq : (tl.flatMap f)[4 * (r' + 1) + j - (f hd).length]'(by omega) =
                (tl.flatMap f)[4 * r' + j]'hlt2 := by congr 1; omega
            rw [List.getD_eq_getElem _ d hlt1,
              List.getElem_append_right (by omega),
              hidx_eq,
              ← List.getD_eq_getElem _ d hlt2]
            exact ih r' hr' j hj

  have h_nodup_of_getElem : ∀ {α : Type} (l : List α),
      (∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj → i = j) →
      l.Nodup := by
    intro α l hinj
    induction l with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
        rw [List.nodup_cons]
        refine ⟨?_, ih (fun i j hi hj heq =>
          Nat.succ.inj (hinj (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by simpa using heq)))⟩
        intro hx
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
        have := hinj 0 (k + 1) (by simp) (by simpa using hk) rfl
        omega

  have h_range_flatMap_nodup : ∀ (k : ℕ) (g : ℕ → List ℕ),
      (∀ i < k, (g i).Nodup) →
      (∀ i₁ < k, ∀ i₂ < k, ∀ x, x ∈ g i₁ → x ∈ g i₂ → i₁ = i₂) →
      ((List.range k).flatMap g).Nodup := by
    intro k g hnd hdisj
    induction k with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
        refine ⟨ih (fun i hi => hnd i (by omega))
          (fun i₁ h₁ i₂ h₂ x hx₁ hx₂ => hdisj i₁ (by omega) i₂ (by omega) x hx₁ hx₂),
          hnd k (by omega), ?_⟩
        intro a ha b hb hab
        subst hab
        rw [List.mem_flatMap] at ha
        rcases ha with ⟨i, hi, hai⟩
        rw [List.mem_range] at hi
        have heq := hdisj i (by omega) k (by omega) a hai hb
        omega

  
  have h_single_spec : ∀ (polys : List (List R3)),
      RegularCrossingCatalog polys →
      IsValidCheckerboardLink (extractCheckerboardLink polys scs q) →
      let crs := rawPolyCrossings polys
      let m := crs.length
      let L := extractCheckerboardLink polys scs q
      let ports : ℕ → List (ℕ × ℕ) := fun c => (compCrossingEvents crs c).map (r2EventPortPair id)
      L.crossings.length = m ∧
      L.numSecondComps = q ∧
      L.cornerColor.length = 4 * m ∧
      L.portSurfComp.length = 4 * m ∧
      (∀ r : Fin m,
        crossingIsPos (L.crossings.getD r.val (0, 0, 0, 0, true)) = (crs[r.val]'r.isLt).isPos) ∧
      (∀ r : Fin m, ∀ j < 4,
        L.cornerColor.getD (4 * r.val + j) false =
          (CrossingCornerBlock polys (crs[r.val]'r.isLt)).getD j false) ∧
      (∀ r : Fin m, ∀ j < 4,
        L.portSurfComp.getD (4 * r.val + j) 0 =
          if j % 2 = 0 then scs.getD (crs[r.val]'r.isLt).cU 0
          else scs.getD (crs[r.val]'r.isLt).cO 0) ∧
      (∀ c < polys.length, ((ports c).map Prod.snd).Nodup) ∧
      (∀ c₁ < polys.length, ∀ c₂ < polys.length, ∀ p : ℕ,
        p ∈ (ports c₁).map Prod.snd → p ∈ (ports c₂).map Prod.snd → c₁ = c₂) ∧
      (∀ c < polys.length, ∀ p_out p_in : ℕ,
        HasCyc (ports c) p_out p_in →
        p_out < 4 * m ∧
        refPortIn L.crossings p_out = false ∧
        sigmaArcFlat L.crossings p_out = p_in) ∧
      (∀ p_out < 4 * m, refPortIn L.crossings p_out = false →
        ∃ c < polys.length, HasCyc (ports c) p_out (sigmaArcFlat L.crossings p_out)) ∧
      (∀ c < polys.length, ∀ ev ∈ compCrossingEvents crs c,
        ev.2.1 < m ∧ ev.2.2.1 < 4 ∧ ev.2.2.2 < 4) := by
    intro polys hCat hVal crs m L ports
    have hL_len : L.crossings.length = m := by simp [L, extractCheckerboardLink, m, crs]
    have hL_q : L.numSecondComps = q := rfl
    have hL_cc : L.cornerColor.length = 4 * m := by rw [← hL_len]; exact hVal.2.1
    have hL_psc : L.portSurfComp.length = 4 * m := by rw [← hL_len]; exact hVal.2.2.2.1
    have hL_opp : ∀ r < m, ∀ j < 4,
        L.portSurfComp.getD (4 * r + (j + 2) % 4) 0 = L.portSurfComp.getD (4 * r + j) 0 := by
      intro r hr j hj
      have hrL : r < (extractCheckerboardLink polys scs q).crossings.length := by
        change r < L.crossings.length; omega
      exact hVal.2.2.2.2.2.2.2.2.1 r hrL j hj

    have hL_pos : ∀ r : Fin m,
        crossingIsPos (L.crossings.getD r.val (0, 0, 0, 0, true)) = (crs[r.val]'r.isLt).isPos := by
      intro r
      have hr_crs : r.val < (rawPolyCrossings polys).length := r.isLt
      dsimp only [L, extractCheckerboardLink]
      rw [List.getD_eq_getElem _ _ (by simp; exact hr_crs)]
      simp [List.getElem?_eq_getElem hr_crs, crossingIsPos]
      rfl

    have hL_pos_elem : ∀ (r : ℕ) (hr : r < L.crossings.length),
        crossingIsPos (L.crossings[r]'hr) = (crs[r]'(by omega)).isPos := by
      intro r hr
      have := hL_pos ⟨r, by omega⟩
      rwa [List.getD_eq_getElem _ _ hr] at this

    have hL_corner : ∀ r : Fin m, ∀ j < 4,
        L.cornerColor.getD (4 * r.val + j) false =
          (CrossingCornerBlock polys (crs[r.val]'r.isLt)).getD j false := by
      intro r j hj
      change (crs.flatMap (CrossingCornerBlock polys)).getD (4 * r.val + j) false = _
      exact h_block4_getD crs (CrossingCornerBlock polys) false
        (fun cr => by simp [CrossingCornerBlock]) r.val r.isLt j hj

    
    have h_ev_mem : ∀ c (ev : ℝ × ℕ × ℕ × ℕ),
        ev ∈ compCrossingEvents crs c ↔
          ∃ (r : ℕ) (hr : r < m),
            let cr := crs[r]'hr
            (cr.cU = c ∧ ev = ((cr.kU : ℝ) + cr.sU, r, 0, 2)) ∨
            (cr.cO = c ∧ ev = ((cr.kO : ℝ) + cr.sO, r,
              if cr.isPos then 3 else 1,
              if cr.isPos then 1 else 3)) := by
      intro c ev
      unfold compCrossingEvents
      rw [List.mem_mergeSort, List.mem_flatMap]
      constructor
      · rintro ⟨r, hr_rg, hmem⟩
        rw [List.mem_range] at hr_rg
        have hr : r < m := hr_rg
        rw [List.getElem?_eq_getElem hr] at hmem
        dsimp only at hmem
        rw [List.mem_append] at hmem
        refine ⟨r, hr, ?_⟩
        rcases hmem with hU | hO
        · by_cases hcU : (crs[r]'hr).cU = c
          · simp only [hcU, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hU
            exact Or.inl ⟨hcU, hU⟩
          · simp [hcU] at hU
        · by_cases hcO : (crs[r]'hr).cO = c
          · simp only [hcO, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hO
            exact Or.inr ⟨hcO, hO⟩
          · simp [hcO] at hO
      · rintro ⟨r, hr, hU | hO⟩
        · refine ⟨r, List.mem_range.mpr hr, ?_⟩
          rw [List.getElem?_eq_getElem hr]
          dsimp only
          rw [List.mem_append]
          left
          rcases hU with ⟨hcU, rfl⟩
          simp [hcU]
        · refine ⟨r, List.mem_range.mpr hr, ?_⟩
          rw [List.getElem?_eq_getElem hr]
          dsimp only
          rw [List.mem_append]
          right
          rcases hO with ⟨hcO, rfl⟩
          simp [hcO]

    have h_ev_bounds : ∀ c < polys.length, ∀ ev ∈ compCrossingEvents crs c,
        ev.2.1 < m ∧ ev.2.2.1 < 4 ∧ ev.2.2.2 < 4 := by
      intro c _ ev hev
      obtain ⟨r, hr, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := (h_ev_mem c ev).mp hev
      · dsimp only
        exact ⟨hr, by omega, by omega⟩
      · dsimp only
        cases (crs[r]'hr).isPos <;> refine ⟨hr, by simp, by simp⟩

    have h_ev_ref : ∀ c (ev : ℝ × ℕ × ℕ × ℕ), ev ∈ compCrossingEvents crs c →
        4 * ev.2.1 + ev.2.2.1 < 4 * m ∧
        4 * ev.2.1 + ev.2.2.2 < 4 * m ∧
        refPortIn L.crossings (4 * ev.2.1 + ev.2.2.1) = true ∧
        refPortIn L.crossings (4 * ev.2.1 + ev.2.2.2) = false := by
      intro c ev hev
      obtain ⟨r, hr, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := (h_ev_mem c ev).mp hev
      · dsimp only
        have hrL : r < L.crossings.length := by omega
        refine ⟨by omega, by omega, ?_, ?_⟩
        · unfold refPortIn
          simp [show (4 * r + 0) / 4 = r by omega, show (4 * r + 0) % 4 = 0 by omega]
        · unfold refPortIn
          simp [show (4 * r + 2) / 4 = r by omega, show (4 * r + 2) % 4 = 2 by omega]
      · dsimp only
        have hrL : r < L.crossings.length := by omega
        have hpos := hL_pos_elem r hrL
        cases hcr : (crs[r]'hr).isPos
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨by omega, by omega, ?_, ?_⟩
          · unfold refPortIn
            simp [show (4 * r + 1) / 4 = r by omega, show (4 * r + 1) % 4 = 1 by omega,
              hrL, hpos, hcr]
          · unfold refPortIn
            simp [show (4 * r + 3) / 4 = r by omega, show (4 * r + 3) % 4 = 3 by omega,
              hrL, hpos, hcr]
        · simp only [↓reduceIte]
          refine ⟨by omega, by omega, ?_, ?_⟩
          · unfold refPortIn
            simp [show (4 * r + 3) / 4 = r by omega, show (4 * r + 3) % 4 = 3 by omega,
              hrL, hpos, hcr]
          · unfold refPortIn
            simp [show (4 * r + 1) / 4 = r by omega, show (4 * r + 1) % 4 = 1 by omega,
              hrL, hpos, hcr]

    
    have h_ports_out_nodup : ∀ c, ((ports c).map Prod.snd).Nodup := by
      intro c
      have h_map_eq : (ports c).map Prod.snd =
          (compCrossingEvents crs c).map (fun ev => 4 * ev.2.1 + ev.2.2.2) := by
        simp [ports, List.map_map, r2EventPortPair]
      rw [h_map_eq]
      unfold compCrossingEvents
      apply ((List.mergeSort_perm _ _).map _).nodup_iff.mpr
      rw [List.map_flatMap]
      refine h_range_flatMap_nodup m _ ?_ ?_
      · intro r hr
        rw [List.getElem?_eq_getElem hr]
        dsimp only
        rw [List.map_append]
        by_cases h1 : (crs[r]'hr).cU = c <;> by_cases h2 : (crs[r]'hr).cO = c
        · simp only [h1, h2, beq_self_eq_true, ↓reduceIte, List.map_singleton]
          rw [List.nodup_append]
          refine ⟨List.nodup_singleton _, List.nodup_singleton _, ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at ha hb
          subst ha hb
          cases (crs[r]'hr).isPos <;> simp <;> omega
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      · intro r₁ hr₁ r₂ hr₂ x hx₁ hx₂
        rw [List.getElem?_eq_getElem hr₁] at hx₁
        rw [List.getElem?_eq_getElem hr₂] at hx₂
        dsimp only at hx₁ hx₂
        have hd₁ : x / 4 = r₁ := by
          rw [List.map_append, List.mem_append] at hx₁
          rcases hx₁ with h | h
          · by_cases hc1 : (crs[r₁]'hr₁).cU = c
            · simp [hc1] at h; omega
            · simp [hc1] at h
          · by_cases hc2 : (crs[r₁]'hr₁).cO = c
            · cases hb : (crs[r₁]'hr₁).isPos <;> simp [hc2, hb] at h <;> omega
            · simp [hc2] at h
        have hd₂ : x / 4 = r₂ := by
          rw [List.map_append, List.mem_append] at hx₂
          rcases hx₂ with h | h
          · by_cases hc1 : (crs[r₂]'hr₂).cU = c
            · simp [hc1] at h; omega
            · simp [hc1] at h
          · by_cases hc2 : (crs[r₂]'hr₂).cO = c
            · cases hb : (crs[r₂]'hr₂).isPos <;> simp [hc2, hb] at h <;> omega
            · simp [hc2] at h
        omega

    have h_ports_in_nodup : ∀ c, ((ports c).map Prod.fst).Nodup := by
      intro c
      have h_map_eq : (ports c).map Prod.fst =
          (compCrossingEvents crs c).map (fun ev => 4 * ev.2.1 + ev.2.2.1) := by
        simp [ports, List.map_map, r2EventPortPair]
      rw [h_map_eq]
      unfold compCrossingEvents
      apply ((List.mergeSort_perm _ _).map _).nodup_iff.mpr
      rw [List.map_flatMap]
      refine h_range_flatMap_nodup m _ ?_ ?_
      · intro r hr
        rw [List.getElem?_eq_getElem hr]
        dsimp only
        rw [List.map_append]
        by_cases h1 : (crs[r]'hr).cU = c <;> by_cases h2 : (crs[r]'hr).cO = c
        · simp only [h1, h2, beq_self_eq_true, ↓reduceIte, List.map_singleton]
          rw [List.nodup_append]
          refine ⟨List.nodup_singleton _, List.nodup_singleton _, ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at ha hb
          subst ha hb
          cases (crs[r]'hr).isPos <;> simp <;> omega
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      · intro r₁ hr₁ r₂ hr₂ x hx₁ hx₂
        rw [List.getElem?_eq_getElem hr₁] at hx₁
        rw [List.getElem?_eq_getElem hr₂] at hx₂
        dsimp only at hx₁ hx₂
        have hd₁ : x / 4 = r₁ := by
          rw [List.map_append, List.mem_append] at hx₁
          rcases hx₁ with h | h
          · by_cases hc1 : (crs[r₁]'hr₁).cU = c
            · simp [hc1] at h; omega
            · simp [hc1] at h
          · by_cases hc2 : (crs[r₁]'hr₁).cO = c
            · cases hb : (crs[r₁]'hr₁).isPos <;> simp [hc2, hb] at h <;> omega
            · simp [hc2] at h
        have hd₂ : x / 4 = r₂ := by
          rw [List.map_append, List.mem_append] at hx₂
          rcases hx₂ with h | h
          · by_cases hc1 : (crs[r₂]'hr₂).cU = c
            · simp [hc1] at h; omega
            · simp [hc1] at h
          · by_cases hc2 : (crs[r₂]'hr₂).cO = c
            · cases hb : (crs[r₂]'hr₂).isPos <;> simp [hc2, hb] at h <;> omega
            · simp [hc2] at h
        omega

    
    have h_out_comp_uniq : ∀ c₁ c₂ (p : ℕ),
        p ∈ (ports c₁).map Prod.snd → p ∈ (ports c₂).map Prod.snd → c₁ = c₂ := by
      intro c₁ c₂ p hp₁ hp₂
      simp only [ports, List.mem_map, r2EventPortPair, id_eq] at hp₁ hp₂
      rcases hp₁ with ⟨_, ⟨ev₁, hev₁, rfl⟩, hp₁_eq⟩
      rcases hp₂ with ⟨_, ⟨ev₂, hev₂, rfl⟩, hp₂_eq⟩
      obtain ⟨r₁, hr₁, hbr₁⟩ := (h_ev_mem c₁ ev₁).mp hev₁
      obtain ⟨r₂, hr₂, hbr₂⟩ := (h_ev_mem c₂ ev₂).mp hev₂
      rcases hbr₁ with ⟨hcU₁, rfl⟩ | ⟨hcO₁, rfl⟩ <;>
      rcases hbr₂ with ⟨hcU₂, rfl⟩ | ⟨hcO₂, rfl⟩
      · have hr_eq : r₁ = r₂ := by dsimp only at hp₁_eq hp₂_eq; omega
        subst hr_eq; exact hcU₁.symm.trans hcU₂
      · exfalso
        dsimp only at hp₁_eq hp₂_eq; split_ifs at hp₂_eq <;> omega
      · exfalso
        dsimp only at hp₁_eq hp₂_eq; split_ifs at hp₁_eq <;> omega
      · have hr_eq : r₁ = r₂ := by
          dsimp only at hp₁_eq hp₂_eq; split_ifs at hp₁_eq hp₂_eq <;> omega
        subst hr_eq; exact hcO₁.symm.trans hcO₂

    have h_in_comp_uniq : ∀ c₁ c₂ (p : ℕ),
        p ∈ (ports c₁).map Prod.fst → p ∈ (ports c₂).map Prod.fst → c₁ = c₂ := by
      intro c₁ c₂ p hp₁ hp₂
      simp only [ports, List.mem_map, r2EventPortPair, id_eq] at hp₁ hp₂
      rcases hp₁ with ⟨_, ⟨ev₁, hev₁, rfl⟩, hp₁_eq⟩
      rcases hp₂ with ⟨_, ⟨ev₂, hev₂, rfl⟩, hp₂_eq⟩
      obtain ⟨r₁, hr₁, hbr₁⟩ := (h_ev_mem c₁ ev₁).mp hev₁
      obtain ⟨r₂, hr₂, hbr₂⟩ := (h_ev_mem c₂ ev₂).mp hev₂
      rcases hbr₁ with ⟨hcU₁, rfl⟩ | ⟨hcO₁, rfl⟩ <;>
      rcases hbr₂ with ⟨hcU₂, rfl⟩ | ⟨hcO₂, rfl⟩
      · have hr_eq : r₁ = r₂ := by dsimp only at hp₁_eq hp₂_eq; omega
        subst hr_eq; exact hcU₁.symm.trans hcU₂
      · exfalso
        dsimp only at hp₁_eq hp₂_eq; split_ifs at hp₂_eq <;> omega
      · exfalso
        dsimp only at hp₁_eq hp₂_eq; split_ifs at hp₁_eq <;> omega
      · have hr_eq : r₁ = r₂ := by
          dsimp only at hp₁_eq hp₂_eq; split_ifs at hp₁_eq hp₂_eq <;> omega
        subst hr_eq; exact hcO₁.symm.trans hcO₂

    
    let dirBlk : ℕ → List (ℕ × ℕ × ℕ) := fun c =>
      let evs := compCrossingEvents crs c
      if evs.isEmpty then []
      else
        (List.range evs.length).map (fun idx =>
          let evOut := evs.getD idx (0, 0, 0, 0)
          let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
          (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0))
    let allDirArcs : List (ℕ × ℕ × ℕ) := (List.range polys.length).flatMap dirBlk
    let portArc : ℕ → ℕ := fun p =>
      match (List.range allDirArcs.length).find? (fun k =>
        let e := allDirArcs.getD k (0, 0, 0)
        (e.1 == p) || (e.2.1 == p)) with
      | some k => k + 1
      | none => 0

    have h_arcs_getD : ∀ p < 4 * m,
        (diagramAllArcsFlat L.crossings).getD p 0 = portArc p := by
      intro p hp
      have h_flat_eq : diagramAllArcsFlat L.crossings =
          (List.range m).flatMap (fun r =>
            [portArc (4 * r), portArc (4 * r + 1), portArc (4 * r + 2), portArc (4 * r + 3)]) := by
        dsimp only [L, extractCheckerboardLink, diagramAllArcsFlat, portArc, allDirArcs, dirBlk]
        rw [List.flatMap_map]
        rfl
      rw [h_flat_eq]
      have hr : p / 4 < (List.range m).length := by simp; omega
      have hj : p % 4 < 4 := by omega
      have hsplit : p = 4 * (p / 4) + p % 4 := by omega
      conv_lhs => rw [hsplit]
      rw [h_block4_getD (List.range m) _ 0 (fun _ => rfl) (p / 4) hr (p % 4) hj]
      simp only [List.getElem_range]
      rcases (show p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 by omega) with h0 | h1 | h2 | h3
      · rw [h0]; simp; congr 1; omega
      · rw [h1]; simp; congr 1; omega
      · rw [h2]; simp; congr 1; omega
      · rw [h3]; simp; congr 1; omega

    have h_blk_mem : ∀ c (e : ℕ × ℕ × ℕ), e ∈ dirBlk c →
        e.1 ∈ (ports c).map Prod.snd ∧
        e.2.1 ∈ (ports c).map Prod.fst ∧
        refPortIn L.crossings e.1 = false ∧
        refPortIn L.crossings e.2.1 = true ∧
        e.2.2 = scs.getD c 0 := by
      intro c e he
      dsimp only [dirBlk] at he
      split_ifs at he with hemp
      · simp at he
      · rw [List.mem_map] at he
        rcases he with ⟨idx, hidx_rg, rfl⟩
        rw [List.mem_range] at hidx_rg
        let evs := compCrossingEvents crs c
        have hidx : idx < evs.length := hidx_rg
        have hnext : (idx + 1) % evs.length < evs.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)
        rw [List.getD_eq_getElem _ _ hidx, List.getD_eq_getElem _ _ hnext]
        have hevO := List.getElem_mem hidx
        have hevI := List.getElem_mem hnext
        have hrefO := h_ev_ref c (evs[idx]'hidx) hevO
        have hrefI := h_ev_ref c (evs[(idx + 1) % evs.length]'hnext) hevI
        refine ⟨?_, ?_, hrefO.2.2.2, hrefI.2.2.1, rfl⟩
        · simp only [ports, List.mem_map, r2EventPortPair, id_eq]
          exact ⟨_, ⟨evs[idx]'hidx, hevO, rfl⟩, rfl⟩
        · simp only [ports, List.mem_map, r2EventPortPair, id_eq]
          exact ⟨_, ⟨evs[(idx + 1) % evs.length]'hnext, hevI, rfl⟩, rfl⟩

    have h_all_fst_nodup : (allDirArcs.map Prod.fst).Nodup := by
      dsimp only [allDirArcs]
      rw [List.map_flatMap]
      refine h_range_flatMap_nodup polys.length _ ?_ ?_
      · intro c _
        apply h_nodup_of_getElem
        intro i j hi hj heq
        dsimp only [dirBlk] at hi hj heq
        split_ifs at hi hj heq with hemp
        · simp at hi
        · simp only [List.length_map, List.length_range] at hi hj
          simp only [List.getElem_map, List.getElem_range] at heq
          rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
          have hnd := h_ports_out_nodup c
          have hi_p : i < ((ports c).map Prod.snd).length := by simp [ports]; exact hi
          have hj_p : j < ((ports c).map Prod.snd).length := by simp [ports]; exact hj
          have hp_eq : ((ports c).map Prod.snd)[i]'hi_p = ((ports c).map Prod.snd)[j]'hj_p := by
            simpa [ports, r2EventPortPair] using heq
          exact (hnd.getElem_inj_iff).mp hp_eq
      · intro c₁ _ c₂ _ x hx₁ hx₂
        rw [List.mem_map] at hx₁ hx₂
        rcases hx₁ with ⟨e₁, he₁, rfl⟩
        rcases hx₂ with ⟨e₂, he₂, heq⟩
        exact h_out_comp_uniq c₁ c₂ e₁.1 (h_blk_mem c₁ e₁ he₁).1
          (heq ▸ (h_blk_mem c₂ e₂ he₂).1)

    have h_all_snd_nodup : (allDirArcs.map (fun e => e.2.1)).Nodup := by
      dsimp only [allDirArcs]
      rw [List.map_flatMap]
      refine h_range_flatMap_nodup polys.length _ ?_ ?_
      · intro c _
        apply h_nodup_of_getElem
        intro i j hi hj heq
        dsimp only [dirBlk] at hi hj heq
        split_ifs at hi hj heq with hemp
        · simp at hi
        · simp only [List.length_map, List.length_range] at hi hj
          simp only [List.getElem_map, List.getElem_range] at heq
          let len := (compCrossingEvents crs c).length
          have hi' : (i + 1) % len < len := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
          have hj' : (j + 1) % len < len := Nat.mod_lt _ (Nat.zero_lt_of_lt hj)
          rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at heq
          have hnd := h_ports_in_nodup c
          have hi_p : (i + 1) % len < ((ports c).map Prod.fst).length := by simp [ports]; exact hi'
          have hj_p : (j + 1) % len < ((ports c).map Prod.fst).length := by simp [ports]; exact hj'
          have hp_eq : ((ports c).map Prod.fst)[(i + 1) % len]'hi_p =
              ((ports c).map Prod.fst)[(j + 1) % len]'hj_p := by
            simpa [ports, r2EventPortPair] using heq
          have hmod_eq : (i + 1) % len = (j + 1) % len := (hnd.getElem_inj_iff).mp hp_eq
          by_cases hi1 : i + 1 = len <;> by_cases hj1 : j + 1 = len
          · omega
          · rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
          · rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
      · intro c₁ _ c₂ _ x hx₁ hx₂
        rw [List.mem_map] at hx₁ hx₂
        rcases hx₁ with ⟨e₁, he₁, rfl⟩
        rcases hx₂ with ⟨e₂, he₂, heq⟩
        exact h_in_comp_uniq c₁ c₂ e₁.2.1 (h_blk_mem c₁ e₁ he₁).2.1
          (heq ▸ (h_blk_mem c₂ e₂ he₂).2.1)

    have h_all_mem_props : ∀ e ∈ allDirArcs,
        refPortIn L.crossings e.1 = false ∧
        refPortIn L.crossings e.2.1 = true ∧
        ∃ c < polys.length, e.1 ∈ (ports c).map Prod.snd ∧ e.2.2 = scs.getD c 0 := by
      intro e he
      dsimp only [allDirArcs] at he
      rw [List.mem_flatMap] at he
      rcases he with ⟨c, hc_rg, hec⟩
      rw [List.mem_range] at hc_rg
      obtain ⟨hm1, _, hr1, hr2, hsc⟩ := h_blk_mem c e hec
      exact ⟨hr1, hr2, c, hc_rg, hm1, hsc⟩

    
    have h_fwd_pair : ∀ c < polys.length, ∀ p_out p_in : ℕ,
        HasCyc (ports c) p_out p_in →
        p_out < 4 * m ∧
        refPortIn L.crossings p_out = false ∧
        sigmaArcFlat L.crossings p_out = p_in := by
      intro c hc p_out p_in ⟨idx, hidx_p, hp_out, hp_in⟩
      let evs := compCrossingEvents crs c
      have hidx : idx < evs.length := by simpa [ports, evs] using hidx_p
      have hnext : (idx + 1) % evs.length < evs.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)
      have hemp : evs.isEmpty = false := by
        cases hE : evs with
        | nil => rw [hE] at hidx; simp at hidx
        | cons _ _ => rfl
      have hp_out_eq : p_out = 4 * (evs[idx]'hidx).2.1 + (evs[idx]'hidx).2.2.2 := by
        simpa [ports, evs, r2EventPortPair] using hp_out.symm
      have hp_in_eq : p_in = 4 * (evs[(idx + 1) % evs.length]'hnext).2.1 +
          (evs[(idx + 1) % evs.length]'hnext).2.2.1 := by
        simpa [ports, evs, r2EventPortPair] using hp_in.symm
      have hrefO := h_ev_ref c (evs[idx]'hidx) (List.getElem_mem hidx)
      have hrefI := h_ev_ref c (evs[(idx + 1) % evs.length]'hnext) (List.getElem_mem hnext)
      rw [← hp_out_eq] at hrefO
      rw [← hp_in_eq] at hrefI
      refine ⟨hrefO.2.1, hrefO.2.2.2, ?_⟩
      have he_mem_blk : (p_out, p_in, scs.getD c 0) ∈ dirBlk c := by
        dsimp only [dirBlk]
        rw [if_neg (by simp [evs, hemp]), List.mem_map]
        refine ⟨idx, List.mem_range.mpr hidx, ?_⟩
        rw [List.getD_eq_getElem _ _ hidx, List.getD_eq_getElem _ _ hnext, ← hp_out_eq, ← hp_in_eq]
      have he_mem_all : (p_out, p_in, scs.getD c 0) ∈ allDirArcs := by
        dsimp only [allDirArcs]
        exact List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, he_mem_blk⟩
      obtain ⟨k₀, hk₀, hk₀_eq⟩ := List.mem_iff_getElem.mp he_mem_all
      have h_find_out : portArc p_out = k₀ + 1 := by
        dsimp only [portArc]
        let predOut : ℕ → Bool := fun k =>
          let e := allDirArcs.getD k (0, 0, 0)
          (e.1 == p_out) || (e.2.1 == p_out)
        have hk₀_pred : predOut k₀ = true := by
          dsimp only [predOut]
          rw [List.getD_eq_getElem _ _ hk₀, hk₀_eq]
          simp
        cases hfind : (List.range allDirArcs.length).find? predOut with
        | none =>
            exfalso
            exact (List.find?_eq_none.mp hfind k₀ (List.mem_range.mpr hk₀)) hk₀_pred
        | some k =>
            have hk : k < allDirArcs.length :=
              List.mem_range.mp (List.mem_of_find?_eq_some hfind)
            have hpk : predOut k = true := List.find?_some hfind
            dsimp only [predOut] at hpk
            rw [List.getD_eq_getElem _ _ hk] at hpk
            have hek_props := h_all_mem_props (allDirArcs[k]'hk) (List.getElem_mem hk)
            simp only [Bool.or_eq_true, beq_iff_eq] at hpk
            have hek_fst : (allDirArcs[k]'hk).1 = p_out := by
              rcases hpk with h1 | h2
              · exact h1
              · exfalso; rw [h2, hrefO.2.2.2] at hek_props; exact Bool.false_ne_true hek_props.2.1
            have hk_fst_eq : (allDirArcs.map Prod.fst)[k]'(by simp; exact hk) =
                (allDirArcs.map Prod.fst)[k₀]'(by simp; exact hk₀) := by
              simp [hek_fst, hk₀_eq]
            have hkk₀ : k = k₀ := (h_all_fst_nodup.getElem_inj_iff).mp hk_fst_eq
            simp [hkk₀]
      have h_find_in : portArc p_in = k₀ + 1 := by
        dsimp only [portArc]
        let predIn : ℕ → Bool := fun k =>
          let e := allDirArcs.getD k (0, 0, 0)
          (e.1 == p_in) || (e.2.1 == p_in)
        have hk₀_pred : predIn k₀ = true := by
          dsimp only [predIn]
          rw [List.getD_eq_getElem _ _ hk₀, hk₀_eq]
          simp
        cases hfind : (List.range allDirArcs.length).find? predIn with
        | none =>
            exfalso
            exact (List.find?_eq_none.mp hfind k₀ (List.mem_range.mpr hk₀)) hk₀_pred
        | some k =>
            have hk : k < allDirArcs.length :=
              List.mem_range.mp (List.mem_of_find?_eq_some hfind)
            have hpk : predIn k = true := List.find?_some hfind
            dsimp only [predIn] at hpk
            rw [List.getD_eq_getElem _ _ hk] at hpk
            have hek_props := h_all_mem_props (allDirArcs[k]'hk) (List.getElem_mem hk)
            simp only [Bool.or_eq_true, beq_iff_eq] at hpk
            have hek_snd : (allDirArcs[k]'hk).2.1 = p_in := by
              rcases hpk with h1 | h2
              · exfalso; rw [h1, hrefI.2.2.1] at hek_props; exact Bool.false_ne_true hek_props.1.symm
              · exact h2
            have hk_snd_eq : (allDirArcs.map (fun e => e.2.1))[k]'(by simp; exact hk) =
                (allDirArcs.map (fun e => e.2.1))[k₀]'(by simp; exact hk₀) := by
              simp [hek_snd, hk₀_eq]
            have hkk₀ : k = k₀ := (h_all_snd_nodup.getElem_inj_iff).mp hk_snd_eq
            simp [hkk₀]
      have hm1 : 1 ≤ L.crossings.length := by omega
      have hne_ports : p_in ≠ p_out := by
        intro heq
        rw [heq, hrefO.2.2.2] at hrefI
        exact Bool.false_ne_true hrefI.2.2.1
      have harc_eq : (diagramAllArcsFlat L.crossings).getD p_in 0 =
          (diagramAllArcsFlat L.crossings).getD p_out 0 := by
        rw [h_arcs_getD p_in hrefI.1, h_arcs_getD p_out hrefO.2.1, h_find_in, h_find_out]
      exact (((hArcKit L hVal hm1).2.2.1 p_out p_in (by omega) (by omega) hne_ports).mp harc_eq).symm

    
    have h_bwd_pair : ∀ p_out < 4 * m, refPortIn L.crossings p_out = false →
        ∃ c < polys.length, HasCyc (ports c) p_out (sigmaArcFlat L.crossings p_out) := by
      intro p_out hp href
      let r := p_out / 4
      let j := p_out % 4
      have hr : r < m := by omega
      have hrL : r < L.crossings.length := by omega
      let cr := crs[r]'hr
      have hcr_cat := hCat.2.1 cr (List.getElem_mem hr)
      have hcU_lt : cr.cU < polys.length := hcr_cat.1
      have hcO_lt : cr.cO < polys.length := hcr_cat.2.2.1
      have h_emit : ∃ c < polys.length, ∃ ev ∈ compCrossingEvents crs c,
          4 * ev.2.1 + ev.2.2.2 = p_out := by
        have hpos := hL_pos_elem r hrL
        unfold refPortIn at href
        dsimp only at href
        rw [dif_pos hrL, hpos] at href
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with hj | hj | hj | hj
        · simp [j, hj] at href
        · simp only [j, hj, Bool.not_eq_false'] at href
          refine ⟨cr.cO, hcO_lt, ((cr.kO : ℝ) + cr.sO, r, 3, 1), ?_, by dsimp; omega⟩
          rw [h_ev_mem]; exact ⟨r, hr, Or.inr ⟨rfl, by simp [cr, href]⟩⟩
        · refine ⟨cr.cU, hcU_lt, ((cr.kU : ℝ) + cr.sU, r, 0, 2), ?_, by dsimp; omega⟩
          rw [h_ev_mem]; exact ⟨r, hr, Or.inl ⟨rfl, rfl⟩⟩
        · have hc_pos : cr.isPos = false := by simpa [j, hj] using href
          refine ⟨cr.cO, hcO_lt, ((cr.kO : ℝ) + cr.sO, r, 1, 3), ?_, by dsimp; omega⟩
          rw [h_ev_mem]; exact ⟨r, hr, Or.inr ⟨rfl, by simp [cr, hc_pos]⟩⟩
      obtain ⟨c, hc, ev, hev, hev_p⟩ := h_emit
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hev
      let evs := compCrossingEvents crs c
      have hidx_p : idx < (ports c).length := by simp [ports]; exact hidx
      let p_in := ((ports c)[(idx + 1) % (ports c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_p))).1
      have hcyc : HasCyc (ports c) p_out p_in := by
        refine ⟨idx, hidx_p, ?_, rfl⟩
        simpa [ports, r2EventPortPair] using hev_p
      have hsig := (h_fwd_pair c hc p_out p_in hcyc).2.2
      exact ⟨c, hc, hsig ▸ hcyc⟩

    
    have h_out_surf : ∀ c₀ < polys.length, ∀ ev ∈ compCrossingEvents crs c₀,
        L.portSurfComp.getD (4 * ev.2.1 + ev.2.2.2) 0 = scs.getD c₀ 0 := by
      intro c₀ hc₀ ev hev
      let p_out := 4 * ev.2.1 + ev.2.2.2
      have href := h_ev_ref c₀ ev hev
      have hp_lt : p_out < 4 * m := href.2.1
      have hp_psc : p_out < L.portSurfComp.length := by omega
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hev
      let evs := compCrossingEvents crs c₀
      have hemp : evs.isEmpty = false := by
        cases hE : evs with
        | nil => dsimp only [evs] at hE; rw [hE] at hidx; simp at hidx
        | cons _ _ => rfl
      have hnext : (idx + 1) % evs.length < evs.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)
      let e₀ : ℕ × ℕ × ℕ :=
        (p_out, 4 * (evs[(idx + 1) % evs.length]'hnext).2.1 +
          (evs[(idx + 1) % evs.length]'hnext).2.2.1, scs.getD c₀ 0)
      have he₀_blk : e₀ ∈ dirBlk c₀ := by
        dsimp only [dirBlk]
        rw [if_neg (by simp [evs, hemp]), List.mem_map]
        refine ⟨idx, List.mem_range.mpr hidx, ?_⟩
        rw [List.getD_eq_getElem _ _ hidx, List.getD_eq_getElem _ _ hnext]
      have he₀_all : e₀ ∈ allDirArcs :=
        List.mem_flatMap.mpr ⟨c₀, List.mem_range.mpr hc₀, he₀_blk⟩
      have hp_mem_c₀ : p_out ∈ (ports c₀).map Prod.snd := (h_blk_mem c₀ e₀ he₀_blk).1
      have h_psc_def : L.portSurfComp = (List.range (4 * m)).map (fun p =>
        match allDirArcs.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
        | some e => e.2.2
        | none => 0) := rfl
      rw [h_psc_def, List.getD_eq_getElem _ _ (by simp; exact hp_lt),
        List.getElem_map, List.getElem_range]
      cases hfind : allDirArcs.find? (fun e => (e.1 == p_out) || (e.2.1 == p_out)) with
      | none =>
          exfalso
          exact (List.find?_eq_none.mp hfind e₀ he₀_all) (by simp [e₀])
      | some e =>
          dsimp only
          have he_mem := List.mem_of_find?_eq_some hfind
          have he_pred := List.find?_some hfind
          obtain ⟨_, he_in_true, c', _, he_mem_c', he_sc⟩ := h_all_mem_props e he_mem
          simp only [Bool.or_eq_true, beq_iff_eq] at he_pred
          have he1 : e.1 = p_out := by
            rcases he_pred with h1 | h2
            · exact h1
            · exfalso; rw [h2, href.2.2.2] at he_in_true; exact Bool.false_ne_true he_in_true
          rw [he1] at he_mem_c'
          have hc_eq : c' = c₀ := h_out_comp_uniq c' c₀ p_out he_mem_c' hp_mem_c₀
          rw [he_sc, hc_eq]

    have hL_surf : ∀ r : Fin m, ∀ j < 4,
        L.portSurfComp.getD (4 * r.val + j) 0 =
          if j % 2 = 0 then scs.getD (crs[r.val]'r.isLt).cU 0
          else scs.getD (crs[r.val]'r.isLt).cO 0 := by
      intro r j hj
      let cr := crs[r.val]'r.isLt
      have hcr_cat := hCat.2.1 cr (List.getElem_mem r.isLt)
      have hcU_lt : cr.cU < polys.length := hcr_cat.1
      have hcO_lt : cr.cO < polys.length := hcr_cat.2.2.1
      have hevU : ((cr.kU : ℝ) + cr.sU, r.val, 0, 2) ∈ compCrossingEvents crs cr.cU := by
        rw [h_ev_mem]; exact ⟨r.val, r.isLt, Or.inl ⟨rfl, rfl⟩⟩
      have h_surf_2 : L.portSurfComp.getD (4 * r.val + 2) 0 = scs.getD cr.cU 0 :=
        h_out_surf cr.cU hcU_lt _ hevU
      have h_surf_0 : L.portSurfComp.getD (4 * r.val + 0) 0 = scs.getD cr.cU 0 := by
        have hopp := hL_opp r.val r.isLt 0 (by omega)
        simpa using hopp.symm.trans h_surf_2
      have hevO : ((cr.kO : ℝ) + cr.sO, r.val,
          if cr.isPos then 3 else 1, if cr.isPos then 1 else 3) ∈ compCrossingEvents crs cr.cO := by
        rw [h_ev_mem]; exact ⟨r.val, r.isLt, Or.inr ⟨rfl, rfl⟩⟩
      have h_surf_odd : L.portSurfComp.getD (4 * r.val + 1) 0 = scs.getD cr.cO 0 ∧
          L.portSurfComp.getD (4 * r.val + 3) 0 = scs.getD cr.cO 0 := by
        have h_outO := h_out_surf cr.cO hcO_lt _ hevO
        have hopp1 := hL_opp r.val r.isLt 1 (by omega)
        simp only [show (1 + 2) % 4 = 3 by decide] at hopp1
        cases hpos : cr.isPos
        · simp only [hpos] at h_outO
          exact ⟨hopp1.symm.trans h_outO, h_outO⟩
        · simp only [hpos] at h_outO
          exact ⟨h_outO, hopp1.trans h_outO⟩
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
      · simpa using h_surf_0
      · simpa using h_surf_odd.1
      · simpa using h_surf_2
      · simpa using h_surf_odd.2

    exact ⟨hL_len, hL_q, hL_cc, hL_psc, hL_pos, hL_corner, hL_surf,
      fun c _ => h_ports_out_nodup c,
      fun c₁ _ c₂ _ p h1 h2 => h_out_comp_uniq c₁ c₂ p h1 h2,
      h_fwd_pair, h_bwd_pair, h_ev_bounds⟩

  
  let crs_s := rawPolyCrossings polys_s
  let n := crs_s.length
  let crs_b := rawPolyCrossings polys_b
  let L_s := extractCheckerboardLink polys_s scs q
  let L_b := extractCheckerboardLink polys_b scs q
  let rMap : ℕ → ℕ := fun r => if hr : r < crs_b.length then (σ_cr.symm ⟨r, hr⟩).val else r
  let ports_s : ℕ → List (ℕ × ℕ) := fun c => (compCrossingEvents crs_s c).map (r2EventPortPair id)
  let ports_b : ℕ → List (ℕ × ℕ) := fun c => (compCrossingEvents crs_b c).map (r2EventPortPair rMap)
  let pO := bigonPortO n oPosFirst
  let pU := bigonPortU n uPosFirst
  let passO : List (ℕ × ℕ) := [(pO.1, pO.2.1), (pO.2.2.1, pO.2.2.2)]
  let passU : List (ℕ × ℕ) := [(pU.1, pU.2.1), (pU.2.2.1, pU.2.2.2)]

  change ∀ c < polys_s.length, c ≠ cO → c ≠ cU → ports_b c = ports_s c at hOther
  change (cO ≠ cU ∧
      (∃ A B : List (ℕ × ℕ), ports_s cO = A ++ B ∧ IsCyclicPortRot (A ++ passO ++ B) (ports_b cO)) ∧
      (∃ A B : List (ℕ × ℕ), ports_s cU = A ++ B ∧ IsCyclicPortRot (A ++ passU ++ B) (ports_b cU))) ∨
    (cO = cU ∧
      ∃ A B C : List (ℕ × ℕ), ports_s cO = A ++ B ++ C ∧
        (IsCyclicPortRot (A ++ passO ++ B ++ passU ++ C) (ports_b cO) ∨
         IsCyclicPortRot (A ++ passU ++ B ++ passO ++ C) (ports_b cO))) at hSplit

  obtain ⟨hLen_Ls, hQ_Ls, hCc_Ls, hPsc_Ls, hPos_Ls, hCorner_Ls, hSurf_Ls,
    hNodup_s, hDisj_s, hPair_s, hComp_s, _⟩ := h_single_spec polys_s hCat_s hVal_s
  obtain ⟨hLen_Lb, hQ_Lb, _, _, hPos_Lb, hCorner_Lb, hSurf_Lb,
    _, _, hPair_b_id, _, hEvBnds_b⟩ := h_single_spec polys_b hCat_b hVal_b

  change L_s.crossings.length = n at hLen_Ls
  change L_s.numSecondComps = q at hQ_Ls
  change L_s.cornerColor.length = 4 * n at hCc_Ls
  change L_s.portSurfComp.length = 4 * n at hPsc_Ls
  change ∀ c < polys_s.length, ((ports_s c).map Prod.snd).Nodup at hNodup_s
  change ∀ c₁ < polys_s.length, ∀ c₂ < polys_s.length, ∀ p ∈ (ports_s c₁).map Prod.snd,
    p ∈ (ports_s c₂).map Prod.snd → c₁ = c₂ at hDisj_s
  change ∀ c < polys_s.length, ∀ p_out p_in : ℕ, HasCyc (ports_s c) p_out p_in →
    p_out < 4 * n ∧ refPortIn L_s.crossings p_out = false ∧
    sigmaArcFlat L_s.crossings p_out = p_in at hPair_s
  change ∀ p_out < 4 * n, refPortIn L_s.crossings p_out = false →
    ∃ c < polys_s.length, HasCyc (ports_s c) p_out (sigmaArcFlat L_s.crossings p_out) at hComp_s
  change L_b.crossings.length = crs_b.length at hLen_Lb
  change L_b.numSecondComps = q at hQ_Lb

  have h_crs_s_len : (rawPolyCrossings polys_s).length = n := rfl
  have h_crs_b_len : (rawPolyCrossings polys_b).length = n + 2 := h_cr
  have h_crs_b_len' : crs_b.length = n + 2 := h_cr
  have hLen_Lb_n2 : L_b.crossings.length = n + 2 := hLen_Lb.trans h_cr

  
  let e_b : Fin L_b.crossings.length ≃ Fin crs_b.length := finCongr hLen_Lb
  let π_cr : Equiv.Perm (Fin L_b.crossings.length) := e_b.trans (σ_cr.trans e_b.symm)
  let M_b : CheckerboardLink := permuteCrossingsLink L_b π_cr
  obtain ⟨hPerm_b, hCrSig_b⟩ := hCrPerm L_b π_cr hVal_b
  have hVal_Mb : IsValidCheckerboardLink M_b := hPermVal L_b M_b hVal_b hPerm_b
  have hMb_len : M_b.crossings.length = n + 2 := by
    simp [M_b, permuteCrossingsLink, hLen_Lb_n2]

  have hMb_pos_at : ∀ (k : ℕ) (hk : k < n + 2),
      crossingIsPos (M_b.crossings.getD k (0, 0, 0, 0, true)) =
        (crs_b[(σ_cr ⟨k, by omega⟩).val]'(σ_cr ⟨k, by omega⟩).isLt).isPos := by
    intro k hk
    have hMb_cr_def : M_b.crossings = List.ofFn (fun r : Fin L_b.crossings.length =>
      L_b.crossings[(π_cr r).val]'(π_cr r).isLt) := rfl
    have hk_Lb : k < L_b.crossings.length := by omega
    rw [hMb_cr_def, List.getD_eq_getElem _ _ (by simp; exact hk_Lb), List.getElem_ofFn,
      ← List.getD_eq_getElem _ (0, 0, 0, 0, true) (π_cr ⟨k, hk_Lb⟩).isLt]
    have h_idx_eq : (π_cr ⟨k, hk_Lb⟩).val = (σ_cr ⟨k, by omega⟩).val := by simp [π_cr, e_b]
    rw [h_idx_eq]
    exact hPos_Lb ⟨(σ_cr ⟨k, by omega⟩).val, (σ_cr ⟨k, by omega⟩).isLt⟩

  have hMb_pos_ext : ∀ r < n,
      crossingIsPos (M_b.crossings.getD r (0, 0, 0, 0, true)) =
        crossingIsPos (L_s.crossings.getD r (0, 0, 0, 0, true)) := by
    intro r hr
    rw [hMb_pos_at r (by omega)]
    have h1 : (crs_b[(σ_cr ⟨r, by omega⟩).val]'(σ_cr ⟨r, by omega⟩).isLt).isPos =
        (crs_s[r]'hr).isPos := (hExtSync ⟨r, hr⟩).1
    have h2 : crossingIsPos (L_s.crossings.getD r (0, 0, 0, 0, true)) =
        (crs_s[r]'hr).isPos := hPos_Ls ⟨r, hr⟩
    rw [h1, h2]

  have hMb_pos_n : crossingIsPos (M_b.crossings.getD n (0, 0, 0, 0, true)) = true := by
    rw [hMb_pos_at n (by omega)]; exact hPosCr.1

  have hMb_pos_n1 : crossingIsPos (M_b.crossings.getD (n + 1) (0, 0, 0, 0, true)) = false := by
    rw [hMb_pos_at (n + 1) (by omega)]; exact hNegCr.1

  have hMb_cc_take : M_b.cornerColor.take (4 * n) = L_s.cornerColor := by
    have hMb_cc_def : M_b.cornerColor = (List.range (4 * L_b.crossings.length)).map (fun p =>
      if h : p / 4 < L_b.crossings.length then
        L_b.cornerColor.getD (4 * (π_cr ⟨p / 4, h⟩).val + p % 4) false
      else false) := rfl
    rw [hMb_cc_def]
    have hlen1 : (((List.range (4 * L_b.crossings.length)).map (fun p =>
        if h : p / 4 < L_b.crossings.length then
          L_b.cornerColor.getD (4 * (π_cr ⟨p / 4, h⟩).val + p % 4) false
        else false)).take (4 * n)).length = 4 * n := by
      simp [hLen_Lb_n2]
    apply List.ext_getElem (hlen1.trans hCc_Ls.symm)
    intro p hp1 hp2
    rw [List.getElem_take, List.getElem_map, List.getElem_range]
    have hr : p / 4 < n := by rw [hlen1] at hp1; omega
    have hr_Lb : p / 4 < L_b.crossings.length := by omega
    have hj : p % 4 < 4 := by omega
    rw [dif_pos hr_Lb]
    have h_idx_eq : (π_cr ⟨p / 4, hr_Lb⟩).val = (σ_cr ⟨p / 4, by omega⟩).val := by simp [π_cr, e_b]
    rw [h_idx_eq]
    have h1 : L_b.cornerColor.getD (4 * (σ_cr ⟨p / 4, by omega⟩).val + p % 4) false =
        (CrossingCornerBlock polys_b (crs_b[(σ_cr ⟨p / 4, by omega⟩).val]'(σ_cr ⟨p / 4, by omega⟩).isLt)).getD (p % 4) false :=
      hCorner_Lb ⟨(σ_cr ⟨p / 4, by omega⟩).val, (σ_cr ⟨p / 4, by omega⟩).isLt⟩ (p % 4) hj
    have h2 : CrossingCornerBlock polys_b (crs_b[(σ_cr ⟨p / 4, by omega⟩).val]'(σ_cr ⟨p / 4, by omega⟩).isLt) =
        CrossingCornerBlock polys_s (crs_s[p / 4]'hr) :=
      (hExtSync ⟨p / 4, hr⟩).2.2.2
    have h3 : L_s.cornerColor.getD (4 * (p / 4) + p % 4) false =
        (CrossingCornerBlock polys_s (crs_s[p / 4]'hr)).getD (p % 4) false :=
      hCorner_Ls ⟨p / 4, hr⟩ (p % 4) hj
    rw [h1, h2, ← h3, ← List.getD_eq_getElem _ false hp2]
    congr 1; omega

  have hMb_psc_take : M_b.portSurfComp.take (4 * n) = L_s.portSurfComp := by
    have hMb_psc_def : M_b.portSurfComp = (List.range (4 * L_b.crossings.length)).map (fun p =>
      if h : p / 4 < L_b.crossings.length then
        L_b.portSurfComp.getD (4 * (π_cr ⟨p / 4, h⟩).val + p % 4) 0
      else 0) := rfl
    rw [hMb_psc_def]
    have hlen1 : (((List.range (4 * L_b.crossings.length)).map (fun p =>
        if h : p / 4 < L_b.crossings.length then
          L_b.portSurfComp.getD (4 * (π_cr ⟨p / 4, h⟩).val + p % 4) 0
        else 0)).take (4 * n)).length = 4 * n := by
      simp [hLen_Lb_n2]
    apply List.ext_getElem (hlen1.trans hPsc_Ls.symm)
    intro p hp1 hp2
    rw [List.getElem_take, List.getElem_map, List.getElem_range]
    have hr : p / 4 < n := by rw [hlen1] at hp1; omega
    have hr_Lb : p / 4 < L_b.crossings.length := by omega
    have hj : p % 4 < 4 := by omega
    rw [dif_pos hr_Lb]
    have h_idx_eq : (π_cr ⟨p / 4, hr_Lb⟩).val = (σ_cr ⟨p / 4, by omega⟩).val := by simp [π_cr, e_b]
    rw [h_idx_eq]
    have h1 : L_b.portSurfComp.getD (4 * (σ_cr ⟨p / 4, by omega⟩).val + p % 4) 0 =
        if (p % 4) % 2 = 0 then scs.getD (crs_b[(σ_cr ⟨p / 4, by omega⟩).val]'(σ_cr ⟨p / 4, by omega⟩).isLt).cU 0
        else scs.getD (crs_b[(σ_cr ⟨p / 4, by omega⟩).val]'(σ_cr ⟨p / 4, by omega⟩).isLt).cO 0 :=
      hSurf_Lb ⟨(σ_cr ⟨p / 4, by omega⟩).val, (σ_cr ⟨p / 4, by omega⟩).isLt⟩ (p % 4) hj
    have hsync_r := hExtSync ⟨p / 4, hr⟩
    have h2U : (crs_b[(σ_cr ⟨p / 4, by omega⟩).val]'(σ_cr ⟨p / 4, by omega⟩).isLt).cU =
        (crs_s[p / 4]'hr).cU := hsync_r.2.1
    have h2O : (crs_b[(σ_cr ⟨p / 4, by omega⟩).val]'(σ_cr ⟨p / 4, by omega⟩).isLt).cO =
        (crs_s[p / 4]'hr).cO := hsync_r.2.2.1
    have h3 : L_s.portSurfComp.getD (4 * (p / 4) + p % 4) 0 =
        if (p % 4) % 2 = 0 then scs.getD (crs_s[p / 4]'hr).cU 0
        else scs.getD (crs_s[p / 4]'hr).cO 0 :=
      hSurf_Ls ⟨p / 4, hr⟩ (p % 4) hj
    rw [h1, h2U, h2O, ← h3, ← List.getD_eq_getElem _ 0 hp2]
    congr 1; omega

  have hMb_psc_at : ∀ (k : ℕ) (hk : k < n + 2) (j : ℕ) (hj : j < 4),
      M_b.portSurfComp.getD (4 * k + j) 0 =
        if j % 2 = 0 then scs.getD (crs_b[(σ_cr ⟨k, by omega⟩).val]'(σ_cr ⟨k, by omega⟩).isLt).cU 0
        else scs.getD (crs_b[(σ_cr ⟨k, by omega⟩).val]'(σ_cr ⟨k, by omega⟩).isLt).cO 0 := by
    intro k hk j hj
    have hMb_psc_def : M_b.portSurfComp = (List.range (4 * L_b.crossings.length)).map (fun p =>
      if h : p / 4 < L_b.crossings.length then
        L_b.portSurfComp.getD (4 * (π_cr ⟨p / 4, h⟩).val + p % 4) 0
      else 0) := rfl
    have hk_Lb : (4 * k + j) / 4 < L_b.crossings.length := by omega
    rw [hMb_psc_def, List.getD_eq_getElem _ _ (by simp [hLen_Lb_n2]; omega),
      List.getElem_map, List.getElem_range, dif_pos hk_Lb]
    have hdiv : (4 * k + j) / 4 = k := by omega
    have hmod : (4 * k + j) % 4 = j := by omega
    have h_idx_eq : (π_cr ⟨(4 * k + j) / 4, hk_Lb⟩).val = (σ_cr ⟨k, by omega⟩).val := by
      simp [π_cr, e_b, hdiv]
    rw [h_idx_eq, hmod]
    exact hSurf_Lb ⟨(σ_cr ⟨k, by omega⟩).val, (σ_cr ⟨k, by omega⟩).isLt⟩ j hj

  have hMb_psc_O : M_b.portSurfComp.getD (bigonPortO n oPosFirst).1 0 = scs.getD cO 0 := by
    cases oPosFirst
    · change M_b.portSurfComp.getD (4 * (n + 1) + 1) 0 = _
      rw [hMb_psc_at (n + 1) (by omega) 1 (by omega), if_neg (by omega)]
      exact congrArg (fun x => scs.getD x 0) hNegCr.2.2
    · change M_b.portSurfComp.getD (4 * n + 3) 0 = _
      rw [hMb_psc_at n (by omega) 3 (by omega), if_neg (by omega)]
      exact congrArg (fun x => scs.getD x 0) hPosCr.2.2

  have hMb_psc_U : M_b.portSurfComp.getD (bigonPortU n uPosFirst).1 0 = scs.getD cU 0 := by
    cases uPosFirst
    · change M_b.portSurfComp.getD (4 * (n + 1) + 0) 0 = _
      rw [hMb_psc_at (n + 1) (by omega) 0 (by omega), if_pos rfl]
      exact congrArg (fun x => scs.getD x 0) hNegCr.2.1
    · change M_b.portSurfComp.getD (4 * n + 0) 0 = _
      rw [hMb_psc_at n (by omega) 0 (by omega), if_pos rfl]
      exact congrArg (fun x => scs.getD x 0) hPosCr.2.1

  have hPair_b : ∀ c < polys_b.length, ∀ p_out p_in : ℕ,
      HasCyc (ports_b c) p_out p_in → sigmaArcFlat M_b.crossings p_out = p_in := by
    intro c hc p_out p_in ⟨idx, hidx_p, hp_out, hp_in⟩
    let evs_b := compCrossingEvents crs_b c
    have hidx : idx < evs_b.length := by simpa [ports_b, evs_b] using hidx_p
    have hnext : (idx + 1) % evs_b.length < evs_b.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)
    let evOut := evs_b[idx]'hidx
    let evIn := evs_b[(idx + 1) % evs_b.length]'hnext
    obtain ⟨hr_out, _, hj_out⟩ := hEvBnds_b c hc evOut (List.getElem_mem hidx)
    obtain ⟨hr_in, hj_in, _⟩ := hEvBnds_b c hc evIn (List.getElem_mem hnext)
    have hr_out' : evOut.2.1 < crs_b.length := hr_out
    have hr_in' : evIn.2.1 < crs_b.length := hr_in
    have hp_out_eq : p_out = 4 * (σ_cr.symm ⟨evOut.2.1, hr_out'⟩).val + evOut.2.2.2 := by
      have h1 : (ports_b c)[idx]'hidx_p = r2EventPortPair rMap evOut := by
        simp [ports_b, evs_b, evOut]
      rw [← hp_out, h1]
      simp [r2EventPortPair, rMap, dif_pos hr_out']
    have hp_in_eq : p_in = 4 * (σ_cr.symm ⟨evIn.2.1, hr_in'⟩).val + evIn.2.2.1 := by
      have hlen_eq : (ports_b c).length = evs_b.length := by simp [ports_b, evs_b]
      have hel : (ports_b c)[(idx + 1) % (ports_b c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_p)) =
          (ports_b c)[(idx + 1) % evs_b.length]'(by simp [ports_b, evs_b]; exact hnext) := by
        congr 1; rw [hlen_eq]
      have h1 : (ports_b c)[(idx + 1) % evs_b.length]'(by simp [ports_b, evs_b]; exact hnext) =
          r2EventPortPair rMap evIn := by
        simp [ports_b, evs_b, evIn]
      rw [← hp_in, hel, h1]
      simp [r2EventPortPair, rMap, dif_pos hr_in']
    let q_out := 4 * evOut.2.1 + evOut.2.2.2
    let q_in := 4 * evIn.2.1 + evIn.2.2.1
    have hcyc_id : HasCyc ((compCrossingEvents crs_b c).map (r2EventPortPair id)) q_out q_in := by
      refine ⟨idx, by simp [evs_b, hidx], ?_, ?_⟩
      · simp [evs_b, evOut, q_out, r2EventPortPair]
      · simp [evs_b, evIn, q_in, r2EventPortPair]
    have hsig_id : sigmaArcFlat L_b.crossings q_out = q_in :=
      (hPair_b_id c hc q_out q_in hcyc_id).2.2
    let r_fin : Fin L_b.crossings.length := e_b.symm (σ_cr.symm ⟨evOut.2.1, hr_out'⟩)
    have hr_fin_val : r_fin.val = (σ_cr.symm ⟨evOut.2.1, hr_out'⟩).val := by simp [r_fin, e_b]
    have hπ_r : (π_cr r_fin).val = evOut.2.1 := by simp [π_cr, r_fin, e_b]
    obtain ⟨hq, h_perm_eq⟩ := hCrSig_b r_fin evOut.2.2.2 hj_out
    have hq_eq : sigmaArcFlat L_b.crossings (4 * (π_cr r_fin).val + evOut.2.2.2) = q_in := by
      rw [hπ_r]; exact hsig_id
    have hq_div : (sigmaArcFlat L_b.crossings (4 * (π_cr r_fin).val + evOut.2.2.2)) / 4 = evIn.2.1 := by
      rw [hq_eq]; dsimp [q_in]; omega
    have hq_mod : (sigmaArcFlat L_b.crossings (4 * (π_cr r_fin).val + evOut.2.2.2)) % 4 = evIn.2.2.1 := by
      rw [hq_eq]; dsimp [q_in]; omega
    rw [hp_out_eq, ← hr_fin_val, h_perm_eq, hq_mod, hp_in_eq]
    have h_symm_val : (π_cr.symm ⟨_, hq⟩).val = (σ_cr.symm ⟨evIn.2.1, hr_in'⟩).val := by
      simp [π_cr, e_b]
      congr 2
      exact Fin.ext hq_div
    rw [h_symm_val]

  
  let popped : List ℕ :=
    (if (ports_s cO).isEmpty then [cO] else []) ++
    (if (cO != cU) && (ports_s cU).isEmpty then [cU] else [])
  let fc_s := (List.range polys_s.length).filter (fun c => (compCrossingEvents crs_s c).isEmpty)
  let fc_b := (List.range polys_b.length).filter (fun c => (compCrossingEvents crs_b c).isEmpty)

  have h_ports_isEmpty_s : ∀ c, (ports_s c).isEmpty = (compCrossingEvents crs_s c).isEmpty := by
    intro c; dsimp only [ports_s]; cases compCrossingEvents crs_s c <;> rfl
  have h_ports_isEmpty_b : ∀ c, (ports_b c).isEmpty = (compCrossingEvents crs_b c).isEmpty := by
    intro c; dsimp only [ports_b]; cases compCrossingEvents crs_b c <;> rfl

  have h_rot_len : ∀ {X Y : List (ℕ × ℕ)}, IsCyclicPortRot X Y → Y.length = X.length := by
    rintro X Y ⟨u, v, rfl, rfl⟩; simp; omega

  have h_b_nonempty : (compCrossingEvents crs_b cO).isEmpty = false ∧
      (compCrossingEvents crs_b cU).isEmpty = false := by
    rw [← h_ports_isEmpty_b cO, ← h_ports_isEmpty_b cU]
    rcases hSplit with ⟨_, ⟨A₁, B₁, _, hR₁⟩, ⟨A₂, B₂, _, hR₂⟩⟩ | ⟨hEq, A₁, B₁, C₁, _, hR⟩
    · have hl1 := h_rot_len hR₁
      have hl2 := h_rot_len hR₂
      simp only [passO, passU, List.length_append, List.length_cons, List.length_nil] at hl1 hl2
      constructor
      · rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]; intro h; rw [h] at hl1; simp at hl1; omega
      · rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]; intro h; rw [h] at hl2; simp at hl2; omega
    · subst hEq
      have hl : 4 ≤ (ports_b cO).length := by
        rcases hR with hR₁ | hR₂
        · have h := h_rot_len hR₁; simp [passO, passU] at h; omega
        · have h := h_rot_len hR₂; simp [passO, passU] at h; omega
      have hne : (ports_b cO).isEmpty = false := by
        rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]; intro h; rw [h] at hl; simp at hl
      exact ⟨hne, hne⟩

  have h_popped_nodup : popped.Nodup := by
    dsimp only [popped]
    by_cases h1 : (ports_s cO).isEmpty = true <;>
    by_cases h2 : ((cO != cU) && (ports_s cU).isEmpty) = true
    · simp only [h1, h2, ↓reduceIte]
      simp only [Bool.and_eq_true, bne_iff_ne] at h2
      simp [h2.1]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]

  have h_popped_sub : ∀ c ∈ popped, c < polys_s.length ∧
      (compCrossingEvents crs_s c).isEmpty = true ∧
      (compCrossingEvents crs_b c).isEmpty = false := by
    intro c hc
    dsimp only [popped] at hc
    rw [List.mem_append] at hc
    rcases hc with hc1 | hc2
    · split_ifs at hc1 with h1
      · simp only [List.mem_singleton] at hc1; subst hc1
        rw [h_ports_isEmpty_s] at h1
        exact ⟨hcO, h1, h_b_nonempty.1⟩
      · simp at hc1
    · split_ifs at hc2 with h2
      · simp only [List.mem_singleton] at hc2; subst hc2
        simp only [Bool.and_eq_true] at h2
        rw [h_ports_isEmpty_s] at h2
        exact ⟨hcU, h2.2, h_b_nonempty.2⟩
      · simp at hc2

  have h_other_empty : ∀ c < polys_s.length, c ∉ popped →
      (compCrossingEvents crs_b c).isEmpty = (compCrossingEvents crs_s c).isEmpty := by
    intro c hc hnot
    by_cases heqO : c = cO
    · subst heqO
      have h1 : (ports_s c).isEmpty = false := by
        by_contra h
        simp only [Bool.not_eq_false] at h
        exact hnot (by simp [popped, h])
      rw [h_ports_isEmpty_s] at h1
      rw [h_b_nonempty.1, h1]
    · by_cases heqU : c = cU
      · subst heqU
        have h2 : (ports_s c).isEmpty = false := by
          by_contra h
          simp only [Bool.not_eq_false] at h
          have hbne : (cO != c) = true := bne_iff_ne.mpr (Ne.symm heqO)
          exact hnot (by simp [popped, hbne, h])
        rw [h_ports_isEmpty_s] at h2
        rw [h_b_nonempty.2, h2]
      · rw [← h_ports_isEmpty_b, ← h_ports_isEmpty_s, hOther c hc heqO heqU]

  let ys := fc_b ++ popped
  have h_ys_nodup : ys.Nodup := by
    dsimp only [ys]
    rw [List.nodup_append]
    refine ⟨List.Nodup.filter _ List.nodup_range, h_popped_nodup, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [List.mem_filter] at ha
    have hb_props := h_popped_sub a hb
    rw [ha.2] at hb_props
    exact Bool.false_ne_true hb_props.2.2.symm

  have h_ys_perm : ys.Perm fc_s := by
    rw [List.perm_ext_iff_of_nodup h_ys_nodup (List.Nodup.filter _ List.nodup_range)]
    intro c
    by_cases hmem : c ∈ popped
    · have hp := h_popped_sub c hmem
      have h_in_ys : c ∈ ys := List.mem_append_right _ hmem
      have h_in_fcs : c ∈ fc_s := List.mem_filter.mpr ⟨List.mem_range.mpr hp.1, hp.2.1⟩
      exact ⟨fun _ => h_in_fcs, fun _ => h_in_ys⟩
    · simp only [ys, List.mem_append, hmem, or_false, fc_b, fc_s, List.mem_filter,
        List.mem_range, hLen_eq]
      exact ⟨fun ⟨hc, hb⟩ => ⟨hc, (h_other_empty c hc hmem).symm.trans hb⟩,
             fun ⟨hc, hs⟩ => ⟨hc, (h_other_empty c hc hmem).trans hs⟩⟩

  have h_fcs_len : fc_s.length = L_s.numFree := rfl
  have h_ys_len : ys.length = L_s.numFree := h_ys_perm.length_eq.trans h_fcs_len
  have h_fcb_len : fc_b.length = L_b.numFree := rfl
  have hMb_nf_def : M_b.numFree = L_b.numFree := rfl
  have h_fcb_pop_sum : fc_b.length + popped.length = L_s.numFree := by simpa [ys] using h_ys_len
  have h_pop_le : popped.length ≤ L_s.numFree := by omega
  have h_nf_eq : M_b.numFree = L_s.numFree - popped.length := by omega

  have h_ex_idx : ∀ u : Fin L_s.numFree,
      ∃ i : Fin L_s.numFree, fc_s[i.val]'(by rw [h_fcs_len]; exact i.isLt) = ys[u.val]'(by omega) := by
    intro u
    have hu_mem : ys[u.val]'(by omega) ∈ fc_s :=
      h_ys_perm.mem_iff.mp (List.getElem_mem (by omega))
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hu_mem
    exact ⟨⟨i, by rw [← h_fcs_len]; exact hi⟩, hi_eq⟩

  let f_free : Fin L_s.numFree → Fin L_s.numFree := fun u => Classical.choose (h_ex_idx u)
  have hf_free_spec : ∀ u : Fin L_s.numFree,
      fc_s[(f_free u).val]'(by rw [h_fcs_len]; exact (f_free u).isLt) = ys[u.val]'(by omega) :=
    fun u => Classical.choose_spec (h_ex_idx u)
  have hf_free_bij : Function.Bijective f_free := by
    apply Finite.injective_iff_bijective.mp
    intro u₁ u₂ heq
    have h1 := hf_free_spec u₁
    have h2 := hf_free_spec u₂
    have h_fcs_eq : fc_s[(f_free u₁).val]'(by rw [h_fcs_len]; exact (f_free u₁).isLt) =
        fc_s[(f_free u₂).val]'(by rw [h_fcs_len]; exact (f_free u₂).isLt) := by
      congr 1; exact congrArg Fin.val heq
    have h_ys_eq : ys[u₁.val]'(by omega) = ys[u₂.val]'(by omega) :=
      h1.symm.trans (h_fcs_eq.trans h2)
    exact Fin.ext ((h_ys_nodup.getElem_inj_iff).mp h_ys_eq)

  let π_free : Equiv.Perm (Fin L_s.numFree) := Equiv.ofBijective f_free hf_free_bij
  let M_s : CheckerboardLink := permuteFreeAndSurfLink L_s π_free id
  have hPerm_s : DiagramPermEquiv L_s M_s := hFreePerm L_s π_free hVal_s
  have hVal_Ms : IsValidCheckerboardLink M_s := hPermVal L_s M_s hVal_s hPerm_s
  have hMs_cr : M_s.crossings = L_s.crossings := rfl
  have hMs_cc : M_s.cornerColor = L_s.cornerColor := rfl
  have hMs_psc : M_s.portSurfComp = L_s.portSurfComp := by
    simp [M_s, permuteFreeAndSurfLink]
  have hMs_nf : M_s.numFree = L_s.numFree := rfl
  have hMs_len : M_s.crossings.length = n := hLen_Ls
  have hMs_frc_len : M_s.freeRightColor.length = M_s.numFree := hVal_Ms.2.2.1
  have hMs_fsc_len : M_s.freeSurfComp.length = M_s.numFree := hVal_Ms.2.2.2.2.1

  have hMs_frc_getD : ∀ (u : ℕ) (hu : u < L_s.numFree),
      M_s.freeRightColor.getD u false =
        FreeEdge0RightGerm polys_s (ys[u]'(by omega)) := by
    intro u hu
    have h_ms_def : M_s.freeRightColor = List.ofFn (fun u : Fin L_s.numFree =>
      L_s.freeRightColor.getD (π_free u).val false) := rfl
    have h_ls_def : L_s.freeRightColor = fc_s.map (FreeEdge0RightGerm polys_s) := rfl
    rw [h_ms_def, List.getD_eq_getElem _ _ (by simp; exact hu), List.getElem_ofFn,
      h_ls_def, List.getD_eq_getElem _ _ (by simp [h_fcs_len]),
      List.getElem_map]
    exact congrArg (FreeEdge0RightGerm polys_s) (hf_free_spec ⟨u, hu⟩)

  have hMs_fsc_getD : ∀ (u : ℕ) (hu : u < L_s.numFree),
      M_s.freeSurfComp.getD u 0 =
        scs.getD (ys[u]'(by omega)) 0 := by
    intro u hu
    have h_ms_def : M_s.freeSurfComp = List.ofFn (fun u : Fin L_s.numFree =>
      L_s.freeSurfComp.getD (π_free u).val 0) := rfl
    have h_ls_def : L_s.freeSurfComp = fc_s.map (fun c => scs.getD c 0) := rfl
    rw [h_ms_def, List.getD_eq_getElem _ _ (by simp; exact hu), List.getElem_ofFn,
      h_ls_def, List.getD_eq_getElem _ _ (by simp [h_fcs_len]),
      List.getElem_map]
    exact congrArg (fun c => scs.getD c 0) (hf_free_spec ⟨u, hu⟩)

  have hMb_frc_take : M_b.freeRightColor = M_s.freeRightColor.take (M_s.numFree - popped.length) := by
    have hMb_frc_def : M_b.freeRightColor = fc_b.map (FreeEdge0RightGerm polys_b) := rfl
    have hlen_lhs : M_b.freeRightColor.length = L_b.numFree := by rw [hMb_frc_def]; simp [h_fcb_len]
    have hlen_rhs : (M_s.freeRightColor.take (M_s.numFree - popped.length)).length = L_b.numFree := by
      rw [List.length_take, hMs_frc_len]; omega
    apply List.ext_getElem (hlen_lhs.trans hlen_rhs.symm)
    intro k hk1 hk2
    rw [List.getElem_take]
    have hk_fcb : k < fc_b.length := by omega
    have hk_Ls : k < L_s.numFree := by omega
    have hk_Ms_frc : k < M_s.freeRightColor.length := by omega
    rw [← List.getD_eq_getElem M_s.freeRightColor false hk_Ms_frc, hMs_frc_getD k hk_Ls]
    have h_ys_k : ys[k]'(by omega) = fc_b[k]'hk_fcb := List.getElem_append_left hk_fcb
    rw [h_ys_k]
    have hc_lt : fc_b[k]'hk_fcb < polys_s.length := by
      have hmem := List.getElem_mem hk_fcb
      rw [List.mem_filter, List.mem_range] at hmem
      omega
    rw [← hGerm _ hc_lt, ← List.getD_eq_getElem M_b.freeRightColor false hk1,
      hMb_frc_def, List.getD_eq_getElem _ false (by simp; exact hk_fcb), List.getElem_map]

  have hMb_fsc_take : M_b.freeSurfComp = M_s.freeSurfComp.take (M_s.numFree - popped.length) := by
    have hMb_fsc_def : M_b.freeSurfComp = fc_b.map (fun c => scs.getD c 0) := rfl
    have hlen_lhs : M_b.freeSurfComp.length = L_b.numFree := by rw [hMb_fsc_def]; simp [h_fcb_len]
    have hlen_rhs : (M_s.freeSurfComp.take (M_s.numFree - popped.length)).length = L_b.numFree := by
      rw [List.length_take, hMs_fsc_len]; omega
    apply List.ext_getElem (hlen_lhs.trans hlen_rhs.symm)
    intro k hk1 hk2
    rw [List.getElem_take]
    have hk_fcb : k < fc_b.length := by omega
    have hk_Ls : k < L_s.numFree := by omega
    have hk_Ms_fsc : k < M_s.freeSurfComp.length := by omega
    rw [← List.getD_eq_getElem M_s.freeSurfComp 0 hk_Ms_fsc, hMs_fsc_getD k hk_Ls]
    have h_ys_k : ys[k]'(by omega) = fc_b[k]'hk_fcb := List.getElem_append_left hk_fcb
    rw [h_ys_k, ← List.getD_eq_getElem M_b.freeSurfComp 0 hk1,
      hMb_fsc_def, List.getD_eq_getElem _ 0 (by simp; exact hk_fcb), List.getElem_map]

  have hMs_fsc_tail : ∀ (j : ℕ), j < popped.length →
      M_s.freeSurfComp.getD (M_s.numFree - popped.length + j) 0 =
        scs.getD (popped.getD j 0) 0 := by
    intro j hj
    have h_idx_lt : M_s.numFree - popped.length + j < L_s.numFree := by omega
    rw [hMs_fsc_getD _ h_idx_lt, List.getD_eq_getElem popped 0 hj]
    have h_ge : fc_b.length ≤ M_s.numFree - popped.length + j := by omega
    have h_ys_eq : ys[M_s.numFree - popped.length + j]'(by omega) = popped[j]'hj := by
      dsimp only [ys]
      rw [List.getElem_append_right h_ge]
      congr 1; omega
    rw [h_ys_eq]

  
  have h_app_comm_imp : ∀ (u v : List (ℕ × ℕ)) (p_out p_in : ℕ),
      HasCyc (u ++ v) p_out p_in → HasCyc (v ++ u) p_out p_in := by
    intro u v p_out p_in ⟨idx, hidx, hp1, hp2⟩
    let M := v.length + u.length
    have hM_eq : (u ++ v).length = M := by simp [M]; omega
    have hM_vu : (v ++ u).length = M := by simp [M]
    have hM_pos : 0 < M := by omega
    have h_shift : ∀ (i : ℕ) (hi : i < (u ++ v).length),
        (v ++ u)[(i + v.length) % M]'(by rw [hM_vu]; exact Nat.mod_lt _ hM_pos) = (u ++ v)[i]'hi := by
      intro i hi
      by_cases hiu : i < u.length
      · have hmod : (i + v.length) % M = v.length + i := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hlt_vu : v.length + i < (v ++ u).length := by simp; omega
        calc (v ++ u)[(i + v.length) % M]'(by rw [hM_vu]; exact Nat.mod_lt _ hM_pos)
            = (v ++ u)[v.length + i]'hlt_vu := by congr 1
          _ = u[i]'hiu := by
              rw [List.getElem_append_right (by omega)]
              congr 1; omega
          _ = (u ++ v)[i]'hi := (List.getElem_append_left hiu).symm
      · have hmod : (i + v.length) % M = i - u.length := by
          rw [show i + v.length = (i - u.length) + M by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by simp at hi; omega)]
        have hlt_v : i - u.length < v.length := by simp at hi; omega
        have hlt_vu : i - u.length < (v ++ u).length := by simp; omega
        calc (v ++ u)[(i + v.length) % M]'(by rw [hM_vu]; exact Nat.mod_lt _ hM_pos)
            = (v ++ u)[i - u.length]'hlt_vu := by congr 1
          _ = v[i - u.length]'hlt_v := List.getElem_append_left hlt_v
          _ = (u ++ v)[i]'hi := (List.getElem_append_right (by omega)).symm
    let idx' := (idx + v.length) % M
    have hidx'_lt : idx' < (v ++ u).length := by rw [hM_vu]; exact Nat.mod_lt _ hM_pos
    refine ⟨idx', hidx'_lt, ?_, ?_⟩
    · rw [h_shift idx hidx, hp1]
    · have h_next_mod : (idx' + 1) % (v ++ u).length =
          ((idx + 1) % (u ++ v).length + v.length) % M := by
        rw [hM_vu, hM_eq]
        dsimp only [idx']
        calc ((idx + v.length) % M + 1) % M
            = (idx + v.length + 1) % M := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = ((idx + 1) + v.length) % M := by congr 1; omega
          _ = ((idx + 1) % M + v.length) % M := by
              rw [Nat.add_mod ((idx + 1) % M), Nat.mod_mod, ← Nat.add_mod]
      have h_next_elem : (v ++ u)[(idx' + 1) % (v ++ u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx'_lt)) =
          (v ++ u)[((idx + 1) % (u ++ v).length + v.length) % M]'(by rw [hM_vu]; exact Nat.mod_lt _ hM_pos) := by
        congr 1
      rw [h_next_elem, h_shift ((idx + 1) % (u ++ v).length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)), hp2]

  have h_app_comm : ∀ (u v : List (ℕ × ℕ)) (p_out p_in : ℕ),
      HasCyc (u ++ v) p_out p_in ↔ HasCyc (v ++ u) p_out p_in :=
    fun u v p_out p_in => ⟨h_app_comm_imp u v p_out p_in, h_app_comm_imp v u p_out p_in⟩

  have h_rot_iff : ∀ {X Y : List (ℕ × ℕ)} (p_out p_in : ℕ),
      IsCyclicPortRot X Y → (HasCyc X p_out p_in ↔ HasCyc Y p_out p_in) := by
    rintro X Y p_out p_in ⟨u, v, rfl, rfl⟩
    exact h_app_comm u v p_out p_in

  have h_mid_pair : ∀ (pre suf : List (ℕ × ℕ)) (a b c d : ℕ),
      HasCyc (pre ++ [(a, b), (c, d)] ++ suf) b c := by
    intro pre suf a b c d
    let full := pre ++ [(a, b), (c, d)] ++ suf
    have hidx : pre.length < full.length := by simp [full]
    have hnext_mod : (pre.length + 1) % full.length = pre.length + 1 :=
      Nat.mod_eq_of_lt (by simp [full])
    refine ⟨pre.length, hidx, ?_, ?_⟩
    · have : full = pre ++ ([(a, b), (c, d)] ++ suf) := List.append_assoc _ _ _
      simp [this, List.getElem_append_right]
    · have h_el : full[(pre.length + 1) % full.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)) =
          full[pre.length + 1]'(by simp [full]) := by congr 1
      rw [h_el]
      have : full = pre ++ ([(a, b), (c, d)] ++ suf) := List.append_assoc _ _ _
      simp only [this]
      rw [List.getElem_append_right (by omega)]
      simp [show pre.length + 1 - pre.length = 1 by omega]

  
  have h_extend_sigma : ∀ (Excl : List ℕ),
      (∀ u ∈ Excl, u < 4 * n ∧ refPortIn M_s.crossings u = false) →
      (∀ q_out < 4 * n, refPortIn M_s.crossings q_out = false → q_out ∉ Excl →
        sigmaArcFlat M_b.crossings q_out = sigmaArcFlat M_s.crossings q_out) →
      ∀ p < 4 * n,
        (∀ u ∈ Excl, p ≠ u ∧ p ≠ sigmaArcFlat M_s.crossings u) →
        sigmaArcFlat M_b.crossings p = sigmaArcFlat M_s.crossings p := by
    intro Excl _ hOutEq p hp hNotExcl
    have hn1 : 1 ≤ M_s.crossings.length := by omega
    have hnb1 : 1 ≤ M_b.crossings.length := by omega
    cases href : refPortIn M_s.crossings p
    · apply hOutEq p hp href
      intro hmem
      exact (hNotExcl p hmem).1 rfl
    · let q₀ := sigmaArcFlat M_s.crossings p
      have hq₀_props := (hArcKit M_s hVal_Ms hn1).2.1 p (by omega)
      have hq₀_lt : q₀ < 4 * n := by dsimp [q₀]; rw [← hMs_len]; exact hq₀_props.2.1
      have hq₀_inv : sigmaArcFlat M_s.crossings q₀ = p := hq₀_props.2.2.2.1
      have hq₀_ref : refPortIn M_s.crossings q₀ = false := by
        dsimp [q₀]; rw [hq₀_props.2.2.2.2.1, href]; rfl
      have hq₀_not_excl : q₀ ∉ Excl := by
        intro hmem
        exact (hNotExcl q₀ hmem).2 hq₀_inv.symm
      have h_db_q₀ : sigmaArcFlat M_b.crossings q₀ = p := by
        rw [hOutEq q₀ hq₀_lt hq₀_ref hq₀_not_excl, hq₀_inv]
      have h_mb_inv := ((hArcKit M_b hVal_Mb hnb1).2.1 q₀ (by omega)).2.2.2.1
      rw [h_db_q₀] at h_mb_inv
      exact h_mb_inv

  
  have h_single_ins : ∀ (Z : List (ℕ × ℕ)) (hZ : Z ≠ []) (a b c d : ℕ),
      let k := Z.length
      have hk : 0 < k := List.length_pos_of_ne_nil hZ
      let pOut := (Z[k - 1]'(by omega)).2
      let pIn := (Z[0]'hk).1
      let pass : List (ℕ × ℕ) := [(a, b), (c, d)]
      pOut ∈ Z.map Prod.snd ∧
      HasCyc Z pOut pIn ∧
      HasCyc (Z ++ pass) pOut a ∧
      HasCyc (Z ++ pass) d pIn ∧
      (∀ q_out q_in : ℕ, HasCyc Z q_out q_in → q_out ≠ pOut → HasCyc (Z ++ pass) q_out q_in) := by
    intro Z hZ a b c d k hk pOut pIn pass
    refine ⟨List.mem_map_of_mem (List.getElem_mem (by omega)), ?_, ?_, ?_, ?_⟩
    · refine ⟨k - 1, by omega, rfl, ?_⟩
      have hmod : (k - 1 + 1) % k = 0 := by rw [show k - 1 + 1 = k by omega, Nat.mod_self]
      have hel : Z[(k - 1 + 1) % k]'(Nat.mod_lt _ hk) = Z[0]'hk := by congr 1
      rw [hel]
    · have hlen : (Z ++ pass).length = k + 2 := by simp [pass, k]
      refine ⟨k - 1, by omega, ?_, ?_⟩
      · rw [List.getElem_append_left (by omega)]
      · have hmod : (k - 1 + 1) % (Z ++ pass).length = k := by
          rw [hlen, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt (by omega)]
        have hel : (Z ++ pass)[(k - 1 + 1) % (Z ++ pass).length]'(by omega) =
            (Z ++ pass)[k]'(by omega) := by congr 1
        rw [hel, List.getElem_append_right (by omega)]
        simp [pass, k]
    · have hlen : (Z ++ pass).length = k + 2 := by simp [pass, k]
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]
        simp [pass, k]
      · have hmod : (k + 1 + 1) % (Z ++ pass).length = 0 := by
          rw [hlen, Nat.mod_self]
        have hel : (Z ++ pass)[(k + 1 + 1) % (Z ++ pass).length]'(by omega) =
            (Z ++ pass)[0]'(by omega) := by congr 1
        rw [hel, List.getElem_append_left hk]
    · intro q_out q_in ⟨idx, hidx, hq1, hq2⟩ hne
      have hidx_lt : idx < k - 1 := by
        by_contra hge
        have heq : idx = k - 1 := by omega
        apply hne
        rw [← hq1]
        congr 2
      have hlen : (Z ++ pass).length = k + 2 := by simp [pass, k]
      refine ⟨idx, by omega, ?_, ?_⟩
      · rw [List.getElem_append_left hidx, hq1]
      · have hm1 : (idx + 1) % k = idx + 1 := Nat.mod_eq_of_lt (by omega)
        have hm2 : (idx + 1) % (Z ++ pass).length = idx + 1 := by
          rw [hlen]; exact Nat.mod_eq_of_lt (by omega)
        have hel1 : Z[(idx + 1) % k]'(Nat.mod_lt _ hk) = Z[idx + 1]'(by omega) := by congr 1
        have hel2 : (Z ++ pass)[(idx + 1) % (Z ++ pass).length]'(by omega) =
            (Z ++ pass)[idx + 1]'(by omega) := by congr 1
        rw [hel1] at hq2
        rw [hel2, List.getElem_append_left (by omega), hq2]

  have h_consec_ins : ∀ (Z : List (ℕ × ℕ)) (hZ : Z ≠ []) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ),
      let k := Z.length
      have hk : 0 < k := List.length_pos_of_ne_nil hZ
      let pOut := (Z[k - 1]'(by omega)).2
      let pIn := (Z[0]'hk).1
      let pass₁ : List (ℕ × ℕ) := [(a₁, b₁), (c₁, d₁)]
      let pass₂ : List (ℕ × ℕ) := [(a₂, b₂), (c₂, d₂)]
      HasCyc Z pOut pIn ∧
      HasCyc (Z ++ pass₁ ++ pass₂) pOut a₁ ∧
      HasCyc (Z ++ pass₁ ++ pass₂) d₁ a₂ ∧
      HasCyc (Z ++ pass₁ ++ pass₂) d₂ pIn ∧
      (∀ q_out q_in : ℕ, HasCyc Z q_out q_in → q_out ≠ pOut →
        HasCyc (Z ++ pass₁ ++ pass₂) q_out q_in) := by
    intro Z hZ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ k hk pOut pIn pass₁ pass₂
    let tail4 : List (ℕ × ℕ) := [(a₁, b₁), (c₁, d₁), (a₂, b₂), (c₂, d₂)]
    have h_assoc : Z ++ pass₁ ++ pass₂ = Z ++ tail4 := by simp [pass₁, pass₂, tail4]
    have hlen : (Z ++ tail4).length = k + 4 := by simp [tail4, k]
    rw [h_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨k - 1, by omega, rfl, ?_⟩
      have hmod : (k - 1 + 1) % k = 0 := by rw [show k - 1 + 1 = k by omega, Nat.mod_self]
      have hel : Z[(k - 1 + 1) % k]'(Nat.mod_lt _ hk) = Z[0]'hk := by congr 1
      rw [hel]
    · refine ⟨k - 1, by omega, ?_, ?_⟩
      · rw [List.getElem_append_left (by omega)]
      · have hmod : (k - 1 + 1) % (Z ++ tail4).length = k := by
          rw [hlen, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt (by omega)]
        have hel : (Z ++ tail4)[(k - 1 + 1) % (Z ++ tail4).length]'(by omega) =
            (Z ++ tail4)[k]'(by omega) := by congr 1
        rw [hel, List.getElem_append_right (by omega)]
        simp [tail4, k]
    · refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]
        simp [tail4, k]
      · have hmod : (k + 1 + 1) % (Z ++ tail4).length = k + 2 := by
          rw [hlen, Nat.mod_eq_of_lt (by omega)]
        have hel : (Z ++ tail4)[(k + 1 + 1) % (Z ++ tail4).length]'(by omega) =
            (Z ++ tail4)[k + 2]'(by omega) := by congr 1
        rw [hel, List.getElem_append_right (by omega)]
        simp [tail4, k]
    · refine ⟨k + 3, by omega, ?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]
        simp [tail4, k]
      · have hmod : (k + 3 + 1) % (Z ++ tail4).length = 0 := by rw [hlen, Nat.mod_self]
        have hel : (Z ++ tail4)[(k + 3 + 1) % (Z ++ tail4).length]'(by omega) =
            (Z ++ tail4)[0]'(by omega) := by congr 1
        rw [hel, List.getElem_append_left hk]
    · intro q_out q_in ⟨idx, hidx, hq1, hq2⟩ hne
      have hidx_lt : idx < k - 1 := by
        by_contra hge
        have heq : idx = k - 1 := by omega
        apply hne; rw [← hq1]; congr 2
      refine ⟨idx, by omega, ?_, ?_⟩
      · rw [List.getElem_append_left hidx, hq1]
      · have hm1 : (idx + 1) % k = idx + 1 := Nat.mod_eq_of_lt (by omega)
        have hm2 : (idx + 1) % (Z ++ tail4).length = idx + 1 := by
          rw [hlen]; exact Nat.mod_eq_of_lt (by omega)
        have hel1 : Z[(idx + 1) % k]'(Nat.mod_lt _ hk) = Z[idx + 1]'(by omega) := by congr 1
        have hel2 : (Z ++ tail4)[(idx + 1) % (Z ++ tail4).length]'(by omega) =
            (Z ++ tail4)[idx + 1]'(by omega) := by congr 1
        rw [hel1] at hq2
        rw [hel2, List.getElem_append_left (by omega), hq2]

  have h_sep_ins : ∀ (W B : List (ℕ × ℕ)) (hW : W ≠ []) (hB : B ≠ [])
      (hNd : ((W ++ B).map Prod.snd).Nodup) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ),
      let kW := W.length
      let kB := B.length
      have hkW : 0 < kW := List.length_pos_of_ne_nil hW
      have hkB : 0 < kB := List.length_pos_of_ne_nil hB
      let pOut₁ := (W[kW - 1]'(by omega)).2
      let pIn₁ := (B[0]'hkB).1
      let pOut₂ := (B[kB - 1]'(by omega)).2
      let pIn₂ := (W[0]'hkW).1
      let pass₁ : List (ℕ × ℕ) := [(a₁, b₁), (c₁, d₁)]
      let pass₂ : List (ℕ × ℕ) := [(a₂, b₂), (c₂, d₂)]
      let full := W ++ pass₁ ++ B ++ pass₂
      pOut₁ ≠ pOut₂ ∧
      HasCyc (W ++ B) pOut₁ pIn₁ ∧
      HasCyc (W ++ B) pOut₂ pIn₂ ∧
      HasCyc full pOut₁ a₁ ∧
      HasCyc full d₁ pIn₁ ∧
      HasCyc full pOut₂ a₂ ∧
      HasCyc full d₂ pIn₂ ∧
      (∀ q_out q_in : ℕ, HasCyc (W ++ B) q_out q_in →
        q_out ≠ pOut₁ → q_out ≠ pOut₂ → HasCyc full q_out q_in) := by
    intro W B hW hB hNd a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ kW kB hkW hkB pOut₁ pIn₁ pOut₂ pIn₂ pass₁ pass₂ full
    have hlenWB : (W ++ B).length = kW + kB := by simp [kW, kB]
    have hlenFull : full.length = kW + 2 + kB + 2 := by simp [full, pass₁, pass₂, kW, kB]; omega
    have hF_W : ∀ (i : ℕ) (hi : i < kW), full[i]'(by omega) = W[i]'hi := by
      intro i hi
      have h_eq : full = W ++ (pass₁ ++ B ++ pass₂) := by simp [full, List.append_assoc]
      simp only [h_eq]
      exact List.getElem_append_left hi
    have hF_p1_0 : full[kW]'(by omega) = (a₁, b₁) := by
      have h_eq : full = W ++ ((a₁, b₁) :: (c₁, d₁) :: (B ++ pass₂)) := by
        simp [full, pass₁, List.append_assoc]
      simp only [h_eq]
      rw [List.getElem_append_right (by omega)]
      simp [kW]
    have hF_p1_1 : full[kW + 1]'(by omega) = (c₁, d₁) := by
      have h_eq : full = W ++ ((a₁, b₁) :: (c₁, d₁) :: (B ++ pass₂)) := by
        simp [full, pass₁, List.append_assoc]
      simp only [h_eq]
      rw [List.getElem_append_right (by omega)]
      have hsub : kW + 1 - W.length = 1 := by omega
      simp [hsub]
    have hF_B : ∀ (j : ℕ) (hj : j < kB), full[kW + 2 + j]'(by omega) = B[j]'hj := by
      intro j hj
      have h_eq : full = (W ++ pass₁) ++ (B ++ pass₂) := by simp [full, List.append_assoc]
      simp only [h_eq]
      rw [List.getElem_append_right (by simp [pass₁, kW]),
        List.getElem_append_left (by simp [pass₁, kW]; omega)]
      congr 1; simp [pass₁, kW]
    have hF_p2_0 : full[kW + 2 + kB]'(by omega) = (a₂, b₂) := by
      dsimp only [full]
      rw [List.getElem_append_right (by simp [pass₁, kW, kB]; omega)]
      have hel : pass₂[kW + 2 + kB - (W ++ pass₁ ++ B).length]'(by simp [pass₁, pass₂, kW, kB]; omega) =
          pass₂[0]'(by simp [pass₂]) := by congr 1; simp [pass₁, kW, kB]; omega
      rw [hel]; rfl
    have hF_p2_1 : full[kW + 2 + kB + 1]'(by omega) = (c₂, d₂) := by
      dsimp only [full]
      rw [List.getElem_append_right (by simp [pass₁, kW, kB]; omega)]
      have hel : pass₂[kW + 2 + kB + 1 - (W ++ pass₁ ++ B).length]'(by simp [pass₁, pass₂, kW, kB]; omega) =
          pass₂[1]'(by simp [pass₂]) := by congr 1; simp [pass₁, kW, kB]; omega
      rw [hel]; rfl
    have h_ne_12 : pOut₁ ≠ pOut₂ := by
      intro heq
      have hi1 : kW - 1 < ((W ++ B).map Prod.snd).length := by simp [kW, kB]; omega
      have hi2 : kW + kB - 1 < ((W ++ B).map Prod.snd).length := by simp [kW, kB]; omega
      have h_el_eq : ((W ++ B).map Prod.snd)[kW - 1]'hi1 =
          ((W ++ B).map Prod.snd)[kW + kB - 1]'hi2 := by
        simp only [List.getElem_map]
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hb_eq : B[kW + kB - 1 - W.length]'(by omega) = B[kB - 1]'(by omega) := by
          congr 1; omega
        rw [hb_eq]
        exact heq
      have h_idx_eq := (hNd.getElem_inj_iff).mp h_el_eq
      omega
    refine ⟨h_ne_12, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨kW - 1, by omega, ?_, ?_⟩
      · rw [List.getElem_append_left (by omega)]
      · have hmod : (kW - 1 + 1) % (W ++ B).length = kW := by
          rw [hlenWB, show kW - 1 + 1 = kW by omega, Nat.mod_eq_of_lt (by omega)]
        have hel : (W ++ B)[(kW - 1 + 1) % (W ++ B).length]'(by omega) =
            (W ++ B)[kW]'(by omega) := by congr 1
        rw [hel, List.getElem_append_right (by omega)]
        simp [pIn₁, kW]
    · refine ⟨kW + kB - 1, by omega, ?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]
        dsimp [pOut₂]; congr 2; omega
      · have hmod : (kW + kB - 1 + 1) % (W ++ B).length = 0 := by
          rw [hlenWB, show kW + kB - 1 + 1 = kW + kB by omega, Nat.mod_self]
        have hel : (W ++ B)[(kW + kB - 1 + 1) % (W ++ B).length]'(by omega) =
            (W ++ B)[0]'(by omega) := by congr 1
        rw [hel, List.getElem_append_left hkW]
    · refine ⟨kW - 1, by omega, ?_, ?_⟩
      · rw [hF_W (kW - 1) (by omega)]
      · have hmod : (kW - 1 + 1) % full.length = kW := by
          rw [hlenFull, show kW - 1 + 1 = kW by omega, Nat.mod_eq_of_lt (by omega)]
        have hel : full[(kW - 1 + 1) % full.length]'(by omega) = full[kW]'(by omega) := by congr 1
        rw [hel, hF_p1_0]
    · refine ⟨kW + 1, by omega, ?_, ?_⟩
      · rw [hF_p1_1]
      · have hmod : (kW + 1 + 1) % full.length = kW + 2 := by
          rw [hlenFull, Nat.mod_eq_of_lt (by omega)]
        have hel : full[(kW + 1 + 1) % full.length]'(by omega) = full[kW + 2 + 0]'(by omega) := by
          congr 1
        rw [hel, hF_B 0 hkB]
    · refine ⟨kW + 2 + kB - 1, by omega, ?_, ?_⟩
      · have h_idx : full[kW + 2 + kB - 1]'(by omega) = full[kW + 2 + (kB - 1)]'(by omega) := by
          congr 1; omega
        rw [h_idx, hF_B (kB - 1) (by omega)]
      · have hmod : (kW + 2 + kB - 1 + 1) % full.length = kW + 2 + kB := by
          rw [hlenFull, show kW + 2 + kB - 1 + 1 = kW + 2 + kB by omega, Nat.mod_eq_of_lt (by omega)]
        have hel : full[(kW + 2 + kB - 1 + 1) % full.length]'(by omega) =
            full[kW + 2 + kB]'(by omega) := by congr 1
        rw [hel, hF_p2_0]
    · refine ⟨kW + 2 + kB + 1, by omega, ?_, ?_⟩
      · rw [hF_p2_1]
      · have hmod : (kW + 2 + kB + 1 + 1) % full.length = 0 := by rw [hlenFull, Nat.mod_self]
        have hel : full[(kW + 2 + kB + 1 + 1) % full.length]'(by omega) = full[0]'(by omega) := by congr 1
        rw [hel, hF_W 0 hkW]
    · intro q_out q_in ⟨idx, hidx, hq1, hq2⟩ hne1 hne2
      by_cases h_in_W : idx < kW
      · have hidx_lt : idx < kW - 1 := by
          by_contra hge
          have heq : idx = kW - 1 := by omega
          apply hne1
          rw [← hq1, List.getElem_append_left h_in_W]
          dsimp [pOut₁]; congr 2
        refine ⟨idx, by omega, ?_, ?_⟩
        · rw [hF_W idx h_in_W]
          rw [List.getElem_append_left h_in_W] at hq1
          exact hq1
        · have hm1 : (idx + 1) % (W ++ B).length = idx + 1 := by
            rw [hlenWB]; exact Nat.mod_eq_of_lt (by omega)
          have hm2 : (idx + 1) % full.length = idx + 1 := by
            rw [hlenFull]; exact Nat.mod_eq_of_lt (by omega)
          have hel1 : (W ++ B)[(idx + 1) % (W ++ B).length]'(by omega) =
              (W ++ B)[idx + 1]'(by omega) := by congr 1
          have hel2 : full[(idx + 1) % full.length]'(by omega) = full[idx + 1]'(by omega) := by congr 1
          rw [hel1, List.getElem_append_left (by omega)] at hq2
          rw [hel2, hF_W (idx + 1) (by omega), hq2]
      · let d := idx - kW
        have hd_lt : d < kB := by omega
        have hd_lt1 : d < kB - 1 := by
          by_contra hge
          have heq : d = kB - 1 := by omega
          apply hne2
          rw [← hq1, List.getElem_append_right (by omega)]
          dsimp [pOut₂, d] at heq ⊢; congr 2
        let idx' := kW + 2 + d
        refine ⟨idx', by omega, ?_, ?_⟩
        · rw [hF_B d hd_lt]
          rw [List.getElem_append_right (by omega)] at hq1
          exact hq1
        · have hm1 : (idx + 1) % (W ++ B).length = idx + 1 := by
            rw [hlenWB]; exact Nat.mod_eq_of_lt (by omega)
          have hm2 : (idx' + 1) % full.length = idx' + 1 := by
            rw [hlenFull]; exact Nat.mod_eq_of_lt (by omega)
          have hel1 : (W ++ B)[(idx + 1) % (W ++ B).length]'(by omega) =
              (W ++ B)[idx + 1]'(by omega) := by congr 1
          have hel2 : full[(idx' + 1) % full.length]'(by omega) =
              full[kW + 2 + (d + 1)]'(by omega) := by
            congr 1
          rw [hel1, List.getElem_append_right (by omega)] at hq2
          have hb_next : B[d + 1]'(by omega) = B[idx + 1 - W.length]'(by omega) := by
            congr 1; omega
          rw [hel2, hF_B (d + 1) (by omega), hb_next, hq2]

  
  have hcO_b : cO < polys_b.length := by omega
  have hcU_b : cU < polys_b.length := by omega

  have h_mid_OU : sigmaArcFlat M_b.crossings pO.2.1 = pO.2.2.1 ∧
      sigmaArcFlat M_b.crossings pU.2.1 = pU.2.2.1 := by
    rcases hSplit with ⟨_, ⟨A₁, B₁, _, hR₁⟩, ⟨A₂, B₂, _, hR₂⟩⟩ | ⟨_, A₁, B₁, C₁, _, hR⟩
    · constructor
      · exact hPair_b cO hcO_b _ _ ((h_rot_iff _ _ hR₁).mp (h_mid_pair A₁ B₁ _ _ _ _))
      · exact hPair_b cU hcU_b _ _ ((h_rot_iff _ _ hR₂).mp (h_mid_pair A₂ B₂ _ _ _ _))
    · rcases hR with hR₁ | hR₂
      · constructor
        · have hmO : HasCyc (A₁ ++ passO ++ (B₁ ++ passU ++ C₁)) pO.2.1 pO.2.2.1 :=
            h_mid_pair A₁ (B₁ ++ passU ++ C₁) _ _ _ _
          have h_eq : A₁ ++ passO ++ (B₁ ++ passU ++ C₁) = A₁ ++ passO ++ B₁ ++ passU ++ C₁ := by
            simp [List.append_assoc]
          rw [h_eq] at hmO
          exact hPair_b cO hcO_b _ _ ((h_rot_iff _ _ hR₁).mp hmO)
        · have hmU : HasCyc ((A₁ ++ passO ++ B₁) ++ passU ++ C₁) pU.2.1 pU.2.2.1 :=
            h_mid_pair (A₁ ++ passO ++ B₁) C₁ _ _ _ _
          exact hPair_b cO hcO_b _ _ ((h_rot_iff _ _ hR₁).mp hmU)
      · constructor
        · have hmO : HasCyc ((A₁ ++ passU ++ B₁) ++ passO ++ C₁) pO.2.1 pO.2.2.1 :=
            h_mid_pair (A₁ ++ passU ++ B₁) C₁ _ _ _ _
          exact hPair_b cO hcO_b _ _ ((h_rot_iff _ _ hR₂).mp hmO)
        · have hmU : HasCyc (A₁ ++ passU ++ (B₁ ++ passO ++ C₁)) pU.2.1 pU.2.2.1 :=
            h_mid_pair A₁ (B₁ ++ passO ++ C₁) _ _ _ _
          have h_eq : A₁ ++ passU ++ (B₁ ++ passO ++ C₁) = A₁ ++ passU ++ B₁ ++ passO ++ C₁ := by
            simp [List.append_assoc]
          rw [h_eq] at hmU
          exact hPair_b cO hcO_b _ _ ((h_rot_iff _ _ hR₂).mp hmU)

  have h_zero_pop : popped = [] →
      M_b.numFree = M_s.numFree ∧
      M_b.freeRightColor = M_s.freeRightColor ∧
      M_b.freeSurfComp = M_s.freeSurfComp := by
    intro hnil
    have hplen : popped.length = 0 := by simp [hnil]
    refine ⟨by omega, ?_, ?_⟩
    · rw [hMb_frc_take, hplen, Nat.sub_zero]
      exact List.take_of_length_le (by rw [hMs_frc_len])
    · rw [hMb_fsc_take, hplen, Nat.sub_zero]
      exact List.take_of_length_le (by rw [hMs_fsc_len])

  
  unfold IsDiscreteR2BigonInsert
  refine ⟨M_s, M_b, oPosFirst, uPosFirst, ?_⟩
  dsimp only
  simp only [hMs_len]
  refine ⟨hPerm_s, hPerm_b, hMb_len, ?_, ?_, hMb_pos_n, hMb_pos_n1, ?_, ?_,
    h_mid_OU.1, h_mid_OU.2, ?_⟩
  · change L_b.numSecondComps = L_s.numSecondComps
    exact hQ_Lb.trans hQ_Ls.symm
  · intro r hr
    rw [hMs_cr]
    exact hMb_pos_ext r hr
  · rw [hMs_cc]; exact hMb_cc_take
  · rw [hMs_psc]; exact hMb_psc_take
  · 
    rcases hSplit with ⟨hneOU, ⟨A_O, B_O, hAB_O, hRot_O⟩, ⟨A_U, B_U, hAB_U, hRot_U⟩⟩ |
        ⟨hEqOU, A, B, C, hABC, hRot2⟩
    · 
      let Z_O := B_O ++ A_O
      let Z_U := B_U ++ A_U
      have h_cyc_sO : ∀ p q, HasCyc (ports_s cO) p q ↔ HasCyc Z_O p q := by
        intro p q; rw [hAB_O]; exact h_app_comm A_O B_O p q
      have h_cyc_bO : ∀ p q, HasCyc (ports_b cO) p q ↔ HasCyc (Z_O ++ passO) p q := by
        intro p q
        rw [← h_rot_iff p q hRot_O]
        have h1 := h_app_comm (A_O ++ passO) B_O p q
        simpa [Z_O, List.append_assoc] using h1
      have h_cyc_sU : ∀ p q, HasCyc (ports_s cU) p q ↔ HasCyc Z_U p q := by
        intro p q; rw [hAB_U]; exact h_app_comm A_U B_U p q
      have h_cyc_bU : ∀ p q, HasCyc (ports_b cU) p q ↔ HasCyc (Z_U ++ passU) p q := by
        intro p q
        rw [← h_rot_iff p q hRot_U]
        have h1 := h_app_comm (A_U ++ passU) B_U p q
        simpa [Z_U, List.append_assoc] using h1

      by_cases hZO : Z_O = [] <;> by_cases hZU : Z_U = []
      · 
        have hsO_nil : ports_s cO = [] := by
          simp only [Z_O, List.append_eq_nil_iff] at hZO
          rw [hAB_O, hZO.2, hZO.1]; rfl
        have hsU_nil : ports_s cU = [] := by
          simp only [Z_U, List.append_eq_nil_iff] at hZU
          rw [hAB_U, hZU.2, hZU.1]; rfl
        have hpop_eq : popped = [cO, cU] := by
          simp [popped, hsO_nil, hsU_nil, bne_iff_ne.mpr hneOU]
        have hplen : popped.length = 2 := by simp [hpop_eq]
        right; right; right; left
        refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hMb_frc_take, hplen]
        · rw [hMb_fsc_take, hplen]
        · intro p hp
          refine h_extend_sigma [] (by simp) ?_ p hp (by simp)
          intro q_out hq href _
          rw [hMs_cr] at href ⊢
          obtain ⟨c, hc, hcyc⟩ := hComp_s q_out hq href
          have hc_neO : c ≠ cO := by
            rintro rfl; rcases hcyc with ⟨idx, hidx, _⟩; simp [hsO_nil] at hidx
          have hc_neU : c ≠ cU := by
            rintro rfl; rcases hcyc with ⟨idx, hidx, _⟩; simp [hsU_nil] at hidx
          rw [← hOther c hc hc_neO hc_neU] at hcyc
          exact hPair_b c (by omega) q_out _ hcyc
        · apply hPair_b cO hcO_b
          rw [h_cyc_bO, hZO, List.nil_append]
          refine ⟨1, by simp [passO], by simp [passO, pO], by simp [passO, pO]⟩
        · apply hPair_b cU hcU_b
          rw [h_cyc_bU, hZU, List.nil_append]
          refine ⟨1, by simp [passU], by simp [passU, pU], by simp [passU, pU]⟩
        · rw [hMb_psc_O]
          have h0 := hMs_fsc_tail 0 (by omega)
          simpa [hpop_eq] using h0.symm
        · rw [hMb_psc_U]
          have h1 := hMs_fsc_tail 1 (by omega)
          rw [hplen, show M_s.numFree - 2 + 1 = M_s.numFree - 1 by omega] at h1
          simpa [hpop_eq] using h1.symm

      · 
        have hsO_nil : ports_s cO = [] := by
          simp only [Z_O, List.append_eq_nil_iff] at hZO
          rw [hAB_O, hZO.2, hZO.1]; rfl
        have hsU_ne : (ports_s cU).isEmpty = false := by
          rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
          intro h; apply hZU; rw [h] at hAB_U
          simp only [eq_comm, List.append_eq_nil_iff] at hAB_U
          simp [Z_U, hAB_U.1, hAB_U.2]
        have hpop_eq : popped = [cO] := by
          simp [popped, hsO_nil, hsU_ne]
        have hplen : popped.length = 1 := by simp [hpop_eq]
        obtain ⟨_, hCycU_s, hCycU_b1, hCycU_b2, hCycU_pres⟩ :=
          h_single_ins Z_U hZU pU.1 pU.2.1 pU.2.2.1 pU.2.2.2
        let pOut := (Z_U[Z_U.length - 1]'(by have := List.length_pos_of_ne_nil hZU; omega)).2
        let pIn := (Z_U[0]'(List.length_pos_of_ne_nil hZU)).1
        obtain ⟨hpOut_lt, hpOut_ref, hpOut_sig⟩ :=
          hPair_s cU hcU pOut pIn ((h_cyc_sU pOut pIn).mpr hCycU_s)
        right; right; left
        refine ⟨by omega, by omega, by omega, ?_, ?_, pOut, true, hpOut_lt, ?_, ?_, ?_⟩
        · rw [hMb_frc_take, hplen]
        · rw [hMb_fsc_take, hplen]
        · rw [hMs_cr]; exact hpOut_ref
        · intro p hp hne1 hne2
          apply h_extend_sigma [pOut]
          · intro u hu; simp only [List.mem_singleton] at hu; subst hu
            rw [hMs_cr]; exact ⟨hpOut_lt, hpOut_ref⟩
          · intro q_out hq href hnot
            simp only [List.mem_singleton] at hnot
            rw [hMs_cr] at href ⊢
            obtain ⟨c, hc, hcyc⟩ := hComp_s q_out hq href
            have hc_neO : c ≠ cO := by
              rintro rfl; rcases hcyc with ⟨idx, hidx, _⟩; simp [hsO_nil] at hidx
            by_cases hcU_eq : c = cU
            · subst hcU_eq
              have hcycZ := (h_cyc_sU q_out _).mp hcyc
              have hcycZ' := hCycU_pres q_out _ hcycZ hnot
              exact hPair_b c hcU_b q_out _ ((h_cyc_bU q_out _).mpr hcycZ')
            · rw [← hOther c hc hc_neO hcU_eq] at hcyc
              exact hPair_b c (by omega) q_out _ hcyc
          · exact hp
          · intro u hu; simp only [List.mem_singleton] at hu; subst hu
            exact ⟨hne1, hne2⟩
        · simp only [↓reduceIte, hMs_cr, hpOut_sig]
          refine ⟨?_, ?_, ?_, ?_⟩
          · apply hPair_b cO hcO_b
            rw [h_cyc_bO, hZO, List.nil_append]
            refine ⟨1, by simp [passO], by simp [passO, pO], by simp [passO, pO]⟩
          · rw [hMb_psc_O]
            have h0 := hMs_fsc_tail 0 (by omega)
            simpa [hpop_eq] using h0.symm
          · exact hPair_b cU hcU_b pOut pU.1 ((h_cyc_bU _ _).mpr hCycU_b1)
          · exact hPair_b cU hcU_b pU.2.2.2 pIn ((h_cyc_bU _ _).mpr hCycU_b2)

      · 
        have hsU_nil : ports_s cU = [] := by
          simp only [Z_U, List.append_eq_nil_iff] at hZU
          rw [hAB_U, hZU.2, hZU.1]; rfl
        have hsO_ne : (ports_s cO).isEmpty = false := by
          rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
          intro h; apply hZO; rw [h] at hAB_O
          simp only [eq_comm, List.append_eq_nil_iff] at hAB_O
          simp [Z_O, hAB_O.1, hAB_O.2]
        have hpop_eq : popped = [cU] := by
          simp [popped, hsO_ne, hsU_nil, bne_iff_ne.mpr hneOU]
        have hplen : popped.length = 1 := by simp [hpop_eq]
        obtain ⟨_, hCycO_s, hCycO_b1, hCycO_b2, hCycO_pres⟩ :=
          h_single_ins Z_O hZO pO.1 pO.2.1 pO.2.2.1 pO.2.2.2
        let pOut := (Z_O[Z_O.length - 1]'(by have := List.length_pos_of_ne_nil hZO; omega)).2
        let pIn := (Z_O[0]'(List.length_pos_of_ne_nil hZO)).1
        obtain ⟨hpOut_lt, hpOut_ref, hpOut_sig⟩ :=
          hPair_s cO hcO pOut pIn ((h_cyc_sO pOut pIn).mpr hCycO_s)
        right; right; left
        refine ⟨by omega, by omega, by omega, ?_, ?_, pOut, false, hpOut_lt, ?_, ?_, ?_⟩
        · rw [hMb_frc_take, hplen]
        · rw [hMb_fsc_take, hplen]
        · rw [hMs_cr]; exact hpOut_ref
        · intro p hp hne1 hne2
          apply h_extend_sigma [pOut]
          · intro u hu; simp only [List.mem_singleton] at hu; subst hu
            rw [hMs_cr]; exact ⟨hpOut_lt, hpOut_ref⟩
          · intro q_out hq href hnot
            simp only [List.mem_singleton] at hnot
            rw [hMs_cr] at href ⊢
            obtain ⟨c, hc, hcyc⟩ := hComp_s q_out hq href
            have hc_neU : c ≠ cU := by
              rintro rfl; rcases hcyc with ⟨idx, hidx, _⟩; simp [hsU_nil] at hidx
            by_cases hcO_eq : c = cO
            · subst hcO_eq
              have hcycZ := (h_cyc_sO q_out _).mp hcyc
              have hcycZ' := hCycO_pres q_out _ hcycZ hnot
              exact hPair_b c hcO_b q_out _ ((h_cyc_bO q_out _).mpr hcycZ')
            · rw [← hOther c hc hcO_eq hc_neU] at hcyc
              exact hPair_b c (by omega) q_out _ hcyc
          · exact hp
          · intro u hu; simp only [List.mem_singleton] at hu; subst hu
            exact ⟨hne1, hne2⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, hMs_cr, hpOut_sig]
          refine ⟨?_, ?_, ?_, ?_⟩
          · apply hPair_b cU hcU_b
            rw [h_cyc_bU, hZU, List.nil_append]
            refine ⟨1, by simp [passU], by simp [passU, pU], by simp [passU, pU]⟩
          · rw [hMb_psc_U]
            have h0 := hMs_fsc_tail 0 (by omega)
            simpa [hpop_eq] using h0.symm
          · exact hPair_b cO hcO_b pOut pO.1 ((h_cyc_bO _ _).mpr hCycO_b1)
          · exact hPair_b cO hcO_b pO.2.2.2 pIn ((h_cyc_bO _ _).mpr hCycO_b2)

      · 
        have hsO_ne : (ports_s cO).isEmpty = false := by
          rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
          intro h; apply hZO; rw [h] at hAB_O
          simp only [eq_comm, List.append_eq_nil_iff] at hAB_O
          simp [Z_O, hAB_O.1, hAB_O.2]
        have hsU_ne : (ports_s cU).isEmpty = false := by
          rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
          intro h; apply hZU; rw [h] at hAB_U
          simp only [eq_comm, List.append_eq_nil_iff] at hAB_U
          simp [Z_U, hAB_U.1, hAB_U.2]
        have hpop_nil : popped = [] := by simp [popped, hsO_ne, hsU_ne]
        obtain ⟨hnf0, hfrc0, hfsc0⟩ := h_zero_pop hpop_nil
        obtain ⟨hMemO, hCycO_s, hCycO_b1, hCycO_b2, hCycO_pres⟩ :=
          h_single_ins Z_O hZO pO.1 pO.2.1 pO.2.2.1 pO.2.2.2
        obtain ⟨hMemU, hCycU_s, hCycU_b1, hCycU_b2, hCycU_pres⟩ :=
          h_single_ins Z_U hZU pU.1 pU.2.1 pU.2.2.1 pU.2.2.2
        let pOut_O := (Z_O[Z_O.length - 1]'(by have := List.length_pos_of_ne_nil hZO; omega)).2
        let pIn_O := (Z_O[0]'(List.length_pos_of_ne_nil hZO)).1
        let pOut_U := (Z_U[Z_U.length - 1]'(by have := List.length_pos_of_ne_nil hZU; omega)).2
        let pIn_U := (Z_U[0]'(List.length_pos_of_ne_nil hZU)).1
        obtain ⟨hpO_lt, hpO_ref, hpO_sig⟩ :=
          hPair_s cO hcO pOut_O pIn_O ((h_cyc_sO pOut_O pIn_O).mpr hCycO_s)
        obtain ⟨hpU_lt, hpU_ref, hpU_sig⟩ :=
          hPair_s cU hcU pOut_U pIn_U ((h_cyc_sU pOut_U pIn_U).mpr hCycU_s)
        have hpOU_ne : pOut_O ≠ pOut_U := by
          intro heq
          have hmO : pOut_O ∈ (ports_s cO).map Prod.snd := by
            rw [hAB_O]; exact ((List.perm_append_comm.map Prod.snd).mem_iff).mpr hMemO
          have hmU : pOut_O ∈ (ports_s cU).map Prod.snd := by
            rw [heq, hAB_U]; exact ((List.perm_append_comm.map Prod.snd).mem_iff).mpr hMemU
          exact hneOU (hDisj_s cO hcO cU hcU pOut_O hmO hmU)
        left
        refine ⟨by omega, hnf0, hfrc0, hfsc0, pOut_O, pOut_U,
          hpO_lt, hpU_lt, hpOU_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hMs_cr]; exact hpO_ref
        · rw [hMs_cr]; exact hpU_ref
        · intro p hp hnot_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot_mem
          apply h_extend_sigma [pOut_O, pOut_U]
          · intro u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rw [hMs_cr]
            rcases hu with rfl | rfl
            · exact ⟨hpO_lt, hpO_ref⟩
            · exact ⟨hpU_lt, hpU_ref⟩
          · intro q_out hq href hnot_q
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot_q
            rw [hMs_cr] at href ⊢
            obtain ⟨c, hc, hcyc⟩ := hComp_s q_out hq href
            by_cases hcO_eq : c = cO
            · subst hcO_eq
              have hcycZ := (h_cyc_sO q_out _).mp hcyc
              exact hPair_b c hcO_b q_out _ ((h_cyc_bO q_out _).mpr
                (hCycO_pres q_out _ hcycZ hnot_q.1))
            · by_cases hcU_eq : c = cU
              · subst hcU_eq
                have hcycZ := (h_cyc_sU q_out _).mp hcyc
                exact hPair_b c hcU_b q_out _ ((h_cyc_bU q_out _).mpr
                  (hCycU_pres q_out _ hcycZ hnot_q.2))
              · rw [← hOther c hc hcO_eq hcU_eq] at hcyc
                exact hPair_b c (by omega) q_out _ hcyc
          · exact hp
          · intro u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact ⟨hnot_mem.1, hnot_mem.2.1⟩
            · exact ⟨hnot_mem.2.2.1, hnot_mem.2.2.2⟩
        · exact hPair_b cO hcO_b pOut_O pO.1 ((h_cyc_bO _ _).mpr hCycO_b1)
        · rw [hMs_cr, hpO_sig]
          exact hPair_b cO hcO_b pO.2.2.2 pIn_O ((h_cyc_bO _ _).mpr hCycO_b2)
        · exact hPair_b cU hcU_b pOut_U pU.1 ((h_cyc_bU _ _).mpr hCycU_b1)
        · rw [hMs_cr, hpU_sig]
          exact hPair_b cU hcU_b pU.2.2.2 pIn_U ((h_cyc_bU _ _).mpr hCycU_b2)

    · 
      have h_unify : ∃ oFirst : Bool,
          let pass₁ := if oFirst then passO else passU
          let pass₂ := if oFirst then passU else passO
          IsCyclicPortRot (A ++ pass₁ ++ B ++ pass₂ ++ C) (ports_b cO) := by
        rcases hRot2 with h1 | h2
        · exact ⟨true, h1⟩
        · exact ⟨false, h2⟩
      obtain ⟨oFirst, hRot_uni⟩ := h_unify
      let pass₁ := if oFirst then passO else passU
      let pass₂ := if oFirst then passU else passO
      let W := C ++ A

      have h_cyc_sWB : ∀ p q, HasCyc (ports_s cO) p q ↔ HasCyc (W ++ B) p q := by
        intro p q
        rw [hABC]
        have h1 := h_app_comm (A ++ B) C p q
        simpa [W, List.append_assoc] using h1

      have h_cyc_bWB : ∀ p q, HasCyc (ports_b cO) p q ↔ HasCyc (W ++ pass₁ ++ B ++ pass₂) p q := by
        intro p q
        rw [← h_rot_iff p q hRot_uni]
        have h1 := h_app_comm (A ++ pass₁ ++ B ++ pass₂) C p q
        simpa [W, List.append_assoc] using h1

      have h_WB_nodup : ((W ++ B).map Prod.snd).Nodup := by
        have hperm : (W ++ B).Perm (ports_s cO) := by
          rw [hABC]
          have : W ++ B = C ++ (A ++ B) := by simp [W, List.append_assoc]
          rw [this]
          exact List.perm_append_comm
        exact (hperm.map Prod.snd).nodup_iff.mpr (hNodup_s cO hcO)

      by_cases hW : W = [] <;> by_cases hB : B = []
      · 
        have hsO_nil : ports_s cO = [] := by
          simp only [W, List.append_eq_nil_iff] at hW
          rw [hABC, hW.2, hB, hW.1]; rfl
        have hpop_eq : popped = [cO] := by
          simp [popped, ← hEqOU, hsO_nil]
        have hplen : popped.length = 1 := by simp [hpop_eq]
        have h_cyc_OU : ∀ p q, HasCyc (ports_b cO) p q ↔ HasCyc (passO ++ passU) p q := by
          intro p q
          rw [h_cyc_bWB p q, hW, hB]
          simp only [List.nil_append, List.append_nil]
          cases oFirst
          · dsimp only [pass₁, pass₂]; exact h_app_comm passU passO p q
          · dsimp only [pass₁, pass₂]; exact Iff.rfl
        right; right; right; right
        refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hMb_frc_take, hplen]
        · rw [hMb_fsc_take, hplen]
        · intro p hp
          refine h_extend_sigma [] (by simp) ?_ p hp (by simp)
          intro q_out hq href _
          rw [hMs_cr] at href ⊢
          obtain ⟨c, hc, hcyc⟩ := hComp_s q_out hq href
          have hc_neO : c ≠ cO := by
            rintro rfl; rcases hcyc with ⟨idx, hidx, _⟩; simp [hsO_nil] at hidx
          have hc_neU : c ≠ cU := by rw [← hEqOU]; exact hc_neO
          rw [← hOther c hc hc_neO hc_neU] at hcyc
          exact hPair_b c (by omega) q_out _ hcyc
        · apply hPair_b cO hcO_b
          rw [h_cyc_OU]
          refine ⟨1, by simp [passO, passU], ?_, ?_⟩
          · simp [passO, passU, pO, pU]
          · simp [passO, passU, pO, pU]
        · apply hPair_b cO hcO_b
          rw [h_cyc_OU]
          refine ⟨3, by simp [passO, passU], ?_, ?_⟩
          · simp [passO, passU, pO, pU]
          · simp [passO, passU, pO, pU]
        · rw [hMb_psc_O]
          have h0 := hMs_fsc_tail 0 (by omega)
          simpa [hpop_eq] using h0.symm

      · 
        have hsO_ne : (ports_s cO).isEmpty = false := by
          rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
          intro h; apply hB; rw [h] at hABC
          simp [List.append_eq_nil_iff] at hABC
          exact hABC.2.1
        have hpop_nil : popped = [] := by simp [popped, ← hEqOU, hsO_ne]
        obtain ⟨hnf0, hfrc0, hfsc0⟩ := h_zero_pop hpop_nil
        let oBeforeU := !oFirst
        have h_cyc_b_rot : ∀ p q, HasCyc (ports_b cO) p q ↔ HasCyc (B ++ pass₂ ++ pass₁) p q := by
          intro p q
          rw [h_cyc_bWB p q, hW]
          simp only [List.nil_append]
          have h1 := h_app_comm pass₁ (B ++ pass₂) p q
          simpa [List.append_assoc] using h1
        let q1 := if oBeforeU then pO else pU
        let q2 := if oBeforeU then pU else pO
        have hp2_eq : pass₂ = [(q1.1, q1.2.1), (q1.2.2.1, q1.2.2.2)] := by
          cases oFirst <;> rfl
        have hp1_eq : pass₁ = [(q2.1, q2.2.1), (q2.2.2.1, q2.2.2.2)] := by
          cases oFirst <;> rfl
        obtain ⟨hCycB_s, hCycB_1, hCycB_2, hCycB_3, hCycB_pres⟩ :=
          h_consec_ins B hB q1.1 q1.2.1 q1.2.2.1 q1.2.2.2 q2.1 q2.2.1 q2.2.2.1 q2.2.2.2
        rw [← hp2_eq, ← hp1_eq] at hCycB_1 hCycB_2 hCycB_3 hCycB_pres
        let pOut := (B[B.length - 1]'(by have := List.length_pos_of_ne_nil hB; omega)).2
        let pIn := (B[0]'(List.length_pos_of_ne_nil hB)).1
        have h_s_pOut : HasCyc (ports_s cO) pOut pIn := by
          rw [h_cyc_sWB, hW, List.nil_append]; exact hCycB_s
        obtain ⟨hpOut_lt, hpOut_ref, hpOut_sig⟩ := hPair_s cO hcO pOut pIn h_s_pOut
        right; left
        refine ⟨by omega, hnf0, hfrc0, hfsc0, pOut, oBeforeU, hpOut_lt, ?_, ?_, ?_⟩
        · rw [hMs_cr]; exact hpOut_ref
        · intro p hp hne1 hne2
          apply h_extend_sigma [pOut]
          · intro u hu; simp only [List.mem_singleton] at hu; subst hu
            rw [hMs_cr]; exact ⟨hpOut_lt, hpOut_ref⟩
          · intro q_out hq href hnot
            simp only [List.mem_singleton] at hnot
            rw [hMs_cr] at href ⊢
            obtain ⟨c, hc, hcyc⟩ := hComp_s q_out hq href
            by_cases hcO_eq : c = cO
            · subst hcO_eq
              rw [h_cyc_sWB, hW, List.nil_append] at hcyc
              exact hPair_b c hcO_b q_out _
                ((h_cyc_b_rot q_out _).mpr (hCycB_pres q_out _ hcyc hnot))
            · have hcU_ne : c ≠ cU := by rw [← hEqOU]; exact hcO_eq
              rw [← hOther c hc hcO_eq hcU_ne] at hcyc
              exact hPair_b c (by omega) q_out _ hcyc
          · exact hp
          · intro u hu; simp only [List.mem_singleton] at hu; subst hu
            exact ⟨hne1, hne2⟩
        · rw [hMs_cr, hpOut_sig]
          have hb1 := hPair_b cO hcO_b pOut q1.1 ((h_cyc_b_rot _ _).mpr hCycB_1)
          have hb2 := hPair_b cO hcO_b q1.2.2.2 q2.1 ((h_cyc_b_rot _ _).mpr hCycB_2)
          have hb3 := hPair_b cO hcO_b q2.2.2.2 pIn ((h_cyc_b_rot _ _).mpr hCycB_3)
          cases oFirst <;> exact ⟨hb1, hb2, hb3⟩

      · 
        have hsO_ne : (ports_s cO).isEmpty = false := by
          rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
          intro h; apply hW; rw [h] at hABC
          simp only [eq_comm, List.append_eq_nil_iff] at hABC
          simp [W, hABC.1.1, hABC.2]
        have hpop_nil : popped = [] := by simp [popped, ← hEqOU, hsO_ne]
        obtain ⟨hnf0, hfrc0, hfsc0⟩ := h_zero_pop hpop_nil
        let q1 := if oFirst then pO else pU
        let q2 := if oFirst then pU else pO
        have hp1_eq : pass₁ = [(q1.1, q1.2.1), (q1.2.2.1, q1.2.2.2)] := by
          cases oFirst <;> rfl
        have hp2_eq : pass₂ = [(q2.1, q2.2.1), (q2.2.2.1, q2.2.2.2)] := by
          cases oFirst <;> rfl
        obtain ⟨hCycW_s, hCycW_1, hCycW_2, hCycW_3, hCycW_pres⟩ :=
          h_consec_ins W hW q1.1 q1.2.1 q1.2.2.1 q1.2.2.2 q2.1 q2.2.1 q2.2.2.1 q2.2.2.2
        rw [← hp1_eq, ← hp2_eq] at hCycW_1 hCycW_2 hCycW_3 hCycW_pres
        let pOut := (W[W.length - 1]'(by have := List.length_pos_of_ne_nil hW; omega)).2
        let pIn := (W[0]'(List.length_pos_of_ne_nil hW)).1
        have h_s_pOut : HasCyc (ports_s cO) pOut pIn := by
          rw [h_cyc_sWB, hB, List.append_nil]; exact hCycW_s
        obtain ⟨hpOut_lt, hpOut_ref, hpOut_sig⟩ := hPair_s cO hcO pOut pIn h_s_pOut
        have h_cyc_bW : ∀ p q, HasCyc (ports_b cO) p q ↔ HasCyc (W ++ pass₁ ++ pass₂) p q := by
          intro p q; rw [h_cyc_bWB p q, hB, List.append_nil]
        right; left
        refine ⟨by omega, hnf0, hfrc0, hfsc0, pOut, oFirst, hpOut_lt, ?_, ?_, ?_⟩
        · rw [hMs_cr]; exact hpOut_ref
        · intro p hp hne1 hne2
          apply h_extend_sigma [pOut]
          · intro u hu; simp only [List.mem_singleton] at hu; subst hu
            rw [hMs_cr]; exact ⟨hpOut_lt, hpOut_ref⟩
          · intro q_out hq href hnot
            simp only [List.mem_singleton] at hnot
            rw [hMs_cr] at href ⊢
            obtain ⟨c, hc, hcyc⟩ := hComp_s q_out hq href
            by_cases hcO_eq : c = cO
            · subst hcO_eq
              rw [h_cyc_sWB, hB, List.append_nil] at hcyc
              exact hPair_b c hcO_b q_out _
                ((h_cyc_bW q_out _).mpr (hCycW_pres q_out _ hcyc hnot))
            · have hcU_ne : c ≠ cU := by rw [← hEqOU]; exact hcO_eq
              rw [← hOther c hc hcO_eq hcU_ne] at hcyc
              exact hPair_b c (by omega) q_out _ hcyc
          · exact hp
          · intro u hu; simp only [List.mem_singleton] at hu; subst hu
            exact ⟨hne1, hne2⟩
        · rw [hMs_cr, hpOut_sig]
          have hb1 := hPair_b cO hcO_b pOut q1.1 ((h_cyc_bW _ _).mpr hCycW_1)
          have hb2 := hPair_b cO hcO_b q1.2.2.2 q2.1 ((h_cyc_bW _ _).mpr hCycW_2)
          have hb3 := hPair_b cO hcO_b q2.2.2.2 pIn ((h_cyc_bW _ _).mpr hCycW_3)
          cases oFirst <;> exact ⟨hb1, hb2, hb3⟩

      · 
        have hsO_ne : (ports_s cO).isEmpty = false := by
          rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
          intro h; apply hB; rw [h] at hABC
          simp [List.append_eq_nil_iff] at hABC
          exact hABC.2.1
        have hpop_nil : popped = [] := by simp [popped, ← hEqOU, hsO_ne]
        obtain ⟨hnf0, hfrc0, hfsc0⟩ := h_zero_pop hpop_nil
        let q1 := if oFirst then pO else pU
        let q2 := if oFirst then pU else pO
        have hp1_eq : pass₁ = [(q1.1, q1.2.1), (q1.2.2.1, q1.2.2.2)] := by
          cases oFirst <;> rfl
        have hp2_eq : pass₂ = [(q2.1, q2.2.1), (q2.2.2.1, q2.2.2.2)] := by
          cases oFirst <;> rfl
        obtain ⟨hNe12, hCyc1_s, hCyc2_s, hCyc1_a, hCyc1_d, hCyc2_a, hCyc2_d, hCyc_pres⟩ :=
          h_sep_ins W B hW hB h_WB_nodup q1.1 q1.2.1 q1.2.2.1 q1.2.2.2 q2.1 q2.2.1 q2.2.2.1 q2.2.2.2
        rw [← hp1_eq, ← hp2_eq] at hCyc1_a hCyc1_d hCyc2_a hCyc2_d hCyc_pres
        let pOut₁ := (W[W.length - 1]'(by have := List.length_pos_of_ne_nil hW; omega)).2
        let pIn₁ := (B[0]'(List.length_pos_of_ne_nil hB)).1
        let pOut₂ := (B[B.length - 1]'(by have := List.length_pos_of_ne_nil hB; omega)).2
        let pIn₂ := (W[0]'(List.length_pos_of_ne_nil hW)).1
        obtain ⟨hp1_lt, hp1_ref, hp1_sig⟩ :=
          hPair_s cO hcO pOut₁ pIn₁ ((h_cyc_sWB _ _).mpr hCyc1_s)
        obtain ⟨hp2_lt, hp2_ref, hp2_sig⟩ :=
          hPair_s cO hcO pOut₂ pIn₂ ((h_cyc_sWB _ _).mpr hCyc2_s)
        let pOut_O := if oFirst then pOut₁ else pOut₂
        let pOut_U := if oFirst then pOut₂ else pOut₁
        have hpO_lt : pOut_O < 4 * n := by cases oFirst <;> [exact hp2_lt; exact hp1_lt]
        have hpU_lt : pOut_U < 4 * n := by cases oFirst <;> [exact hp1_lt; exact hp2_lt]
        have hpOU_ne : pOut_O ≠ pOut_U := by
          cases oFirst
          · exact hNe12.symm
          · exact hNe12
        have hpO_ref : refPortIn M_s.crossings pOut_O = false := by
          rw [hMs_cr]; cases oFirst <;> [exact hp2_ref; exact hp1_ref]
        have hpU_ref : refPortIn M_s.crossings pOut_U = false := by
          rw [hMs_cr]; cases oFirst <;> [exact hp1_ref; exact hp2_ref]
        left
        refine ⟨by omega, hnf0, hfrc0, hfsc0, pOut_O, pOut_U,
          hpO_lt, hpU_lt, hpOU_ne, hpO_ref, hpU_ref, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp hnot_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot_mem
          apply h_extend_sigma [pOut_O, pOut_U]
          · intro u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact ⟨hpO_lt, hpO_ref⟩
            · exact ⟨hpU_lt, hpU_ref⟩
          · intro q_out hq href hnot_q
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot_q
            rw [hMs_cr] at href ⊢
            obtain ⟨c, hc, hcyc⟩ := hComp_s q_out hq href
            by_cases hcO_eq : c = cO
            · subst hcO_eq
              have hcycWB := (h_cyc_sWB q_out _).mp hcyc
              have hnot1 : q_out ≠ pOut₁ := by
                cases oFirst <;> [exact hnot_q.2; exact hnot_q.1]
              have hnot2 : q_out ≠ pOut₂ := by
                cases oFirst <;> [exact hnot_q.1; exact hnot_q.2]
              exact hPair_b c hcO_b q_out _
                ((h_cyc_bWB q_out _).mpr (hCyc_pres q_out _ hcycWB hnot1 hnot2))
            · have hcU_ne : c ≠ cU := by rw [← hEqOU]; exact hcO_eq
              rw [← hOther c hc hcO_eq hcU_ne] at hcyc
              exact hPair_b c (by omega) q_out _ hcyc
          · exact hp
          · intro u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact ⟨hnot_mem.1, hnot_mem.2.1⟩
            · exact ⟨hnot_mem.2.2.1, hnot_mem.2.2.2⟩
        · have hb1 := hPair_b cO hcO_b pOut₁ q1.1 ((h_cyc_bWB _ _).mpr hCyc1_a)
          have hb2 := hPair_b cO hcO_b pOut₂ q2.1 ((h_cyc_bWB _ _).mpr hCyc2_a)
          cases oFirst <;> [exact hb2; exact hb1]
        · have hb1 := hPair_b cO hcO_b q1.2.2.2 pIn₁ ((h_cyc_bWB _ _).mpr hCyc1_d)
          have hb2 := hPair_b cO hcO_b q2.2.2.2 pIn₂ ((h_cyc_bWB _ _).mpr hCyc2_d)
          rw [hMs_cr]
          cases oFirst
          · simp only [pOut_O, q2, Bool.false_eq_true, ↓reduceIte] at hb2 ⊢; rw [hp2_sig]; exact hb2
          · simp only [pOut_O, q1, ↓reduceIte] at hb1 ⊢; rw [hp1_sig]; exact hb1
        · have hb1 := hPair_b cO hcO_b pOut₁ q1.1 ((h_cyc_bWB _ _).mpr hCyc1_a)
          have hb2 := hPair_b cO hcO_b pOut₂ q2.1 ((h_cyc_bWB _ _).mpr hCyc2_a)
          cases oFirst <;> [exact hb1; exact hb2]
        · have hb1 := hPair_b cO hcO_b q1.2.2.2 pIn₁ ((h_cyc_bWB _ _).mpr hCyc1_d)
          have hb2 := hPair_b cO hcO_b q2.2.2.2 pIn₂ ((h_cyc_bWB _ _).mpr hCyc2_d)
          rw [hMs_cr]
          cases oFirst
          · simp only [pOut_U, q1, Bool.false_eq_true, ↓reduceIte] at hb1 ⊢; rw [hp1_sig]; exact hb1
          · simp only [pOut_U, q2, ↓reduceIte] at hb2 ⊢; rw [hp2_sig]; exact hb2


theorem r2_chord_to_bigon_event_sync (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (c₀ k₀ : ℕ)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hChord : IsR2TriChordGeom polys₁ i L₁ A B C c₀ k₀) :
    R2BigonEventSync polys₁ polys₂ :=
by
  let m : ℕ := L₁.length
  let a : ℝ × ℝ := projXY A
  let b : ℝ × ℝ := projXY B
  let c : ℝ × ℝ := projXY C
  let T2D : Set (ℝ × ℝ) := triHull2D (a, b, c)
  let D : ℝ := det2XY A B C
  rcases hCom with ⟨hReg₁, _hReg₂, hm, hDet, ⟨hlen_com, _hOtherComp, hP₁_eq, hP₂_eq⟩,
    _hPolyImg, _hOtherDisj3D, _hMid⟩
  rcases hSync with ⟨hlen_sync, _hSurf₂, hCat₁, hCat₂, _hRayExt, _hRayInt, _hGermExt,
    hFreeGerm, hShiftEdge, hEdgeSurj, hDisj3D_all, hExtFwd, hExtBwd⟩
  rcases hChord with ⟨hPrev, hNext, hBg, hp₀, hp₁, hDisjAC, hAB, hBC, hOtherBg⟩
  have hc₀_lt₁ : c₀ < polys₁.length := hBg.1
  have hk₀_lt₁ : k₀ < (polys₁.getD c₀ []).length := hBg.2.1
  have hc₀k₀_ne_m : (c₀, k₀) ≠ (i.val, m) := hBg.2.2.2.1
  let P₀ : List R3 := polys₁.getD c₀ []
  let Q₀ : R3 := P₀.getD k₀ 0
  let Q₁ : R3 := P₀.getD ((k₀ + 1) % P₀.length) 0
  let p₀ : ℝ × ℝ := projXY Q₀
  let p₁ : ℝ × ℝ := projXY Q₁
  have hDisj3D : Disjoint (segment ℝ Q₀ Q₁) (convexHull ℝ ({A, B, C} : Set R3)) :=
    hDisj3D_all c₀ k₀ hBg

  
  
  
  let β_fn : ℝ × ℝ → ℝ := fun x => det2D (x - a) (c - a) / D
  let γ_fn : ℝ × ℝ → ℝ := fun x => det2D (b - a) (x - a) / D
  let α_fn : ℝ × ℝ → ℝ := fun x => 1 - β_fn x - γ_fn x

  have bary_sum : ∀ x : ℝ × ℝ, α_fn x + β_fn x + γ_fn x = 1 := by
    intro x; dsimp [α_fn]; ring

  have bary_rec : ∀ x : ℝ × ℝ, α_fn x • a + β_fn x • b + γ_fn x • c = x := by
    intro x
    have hD_ne : D ≠ 0 := hDet
    ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      dsimp [α_fn, β_fn, γ_fn, det2D] <;>
      field_simp [hD_ne] <;>
      dsimp [D, det2XY, a, b, c] <;>
      ring

  have bary_uniq : ∀ (x : ℝ × ℝ) (u v w : ℝ),
      u + v + w = 1 → u • a + v • b + w • c = x →
      u = α_fn x ∧ v = β_fn x ∧ w = γ_fn x := by
    intro x u v w hsum heq
    have hx1 : u * a.1 + v * b.1 + w * c.1 = x.1 := by simpa using congrArg Prod.fst heq
    have hx2 : u * a.2 + v * b.2 + w * c.2 = x.2 := by simpa using congrArg Prod.snd heq
    have hu : u = 1 - v - w := by linarith
    have hvD : det2D (x - a) (c - a) = v * D := by
      dsimp [det2D, D, det2XY, a, b, c]
      rw [← hx1, ← hx2, hu]
      ring
    have hwD : det2D (b - a) (x - a) = w * D := by
      dsimp [det2D, D, det2XY, a, b, c]
      rw [← hx1, ← hx2, hu]
      ring
    have hv : v = β_fn x := by
      dsimp [β_fn]; rw [hvD, mul_div_cancel_right₀ _ hDet]
    have hw : w = γ_fn x := by
      dsimp [γ_fn]; rw [hwD, mul_div_cancel_right₀ _ hDet]
    exact ⟨by dsimp [α_fn]; linarith, hv, hw⟩

  have bary_aff : ∀ (x y : ℝ × ℝ) (θ : ℝ),
      α_fn ((1 - θ) • x + θ • y) = (1 - θ) * α_fn x + θ * α_fn y ∧
      β_fn ((1 - θ) • x + θ • y) = (1 - θ) * β_fn x + θ * β_fn y ∧
      γ_fn ((1 - θ) • x + θ • y) = (1 - θ) * γ_fn x + θ * γ_fn y := by
    intro x y θ
    have h := bary_uniq ((1 - θ) • x + θ • y)
      ((1 - θ) * α_fn x + θ * α_fn y)
      ((1 - θ) * β_fn x + θ * β_fn y)
      ((1 - θ) * γ_fn x + θ * γ_fn y)
      (by
        have sx := bary_sum x
        have sy := bary_sum y
        linarith)
      (by
        have rx := bary_rec x
        have ry := bary_rec y
        calc
          ((1 - θ) * α_fn x + θ * α_fn y) • a +
              ((1 - θ) * β_fn x + θ * β_fn y) • b +
              ((1 - θ) * γ_fn x + θ * γ_fn y) • c
            = (1 - θ) • (α_fn x • a + β_fn x • b + γ_fn x • c) +
              θ • (α_fn y • a + β_fn y • b + γ_fn y • c) := by
                ext <;> simp <;> ring
          _ = (1 - θ) • x + θ • y := by rw [rx, ry])
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

  have mem_hull3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (x₁ x₂ x₃ : E) (u v w : ℝ),
      0 ≤ u → 0 ≤ v → 0 ≤ w → u + v + w = 1 →
      u • x₁ + v • x₂ + w • x₃ ∈ convexHull ℝ ({x₁, x₂, x₃} : Set E) := by
    intro E _ _ x₁ x₂ x₃ u v w hu hv hw hsum
    have hx₁ : x₁ ∈ convexHull ℝ ({x₁, x₂, x₃} : Set E) :=
      subset_convexHull ℝ _ (by simp)
    have hx₂ : x₂ ∈ convexHull ℝ ({x₁, x₂, x₃} : Set E) :=
      subset_convexHull ℝ _ (by simp)
    have hx₃ : x₃ ∈ convexHull ℝ ({x₁, x₂, x₃} : Set E) :=
      subset_convexHull ℝ _ (by simp)
    have hconv := convex_convexHull ℝ ({x₁, x₂, x₃} : Set E)
    by_cases hvw : v + w = 0
    · have hv0 : v = 0 := by linarith
      have hw0 : w = 0 := by linarith
      have hu1 : u = 1 := by linarith
      simpa [hv0, hw0, hu1] using hx₁
    · have hvw_pos : 0 < v + w := lt_of_le_of_ne (add_nonneg hv hw) (Ne.symm hvw)
      let M : E := (v / (v + w)) • x₂ + (w / (v + w)) • x₃
      have hM : M ∈ convexHull ℝ ({x₁, x₂, x₃} : Set E) :=
        hconv hx₂ hx₃ (div_nonneg hv hvw_pos.le) (div_nonneg hw hvw_pos.le) (by field_simp)
      have heq : u • x₁ + v • x₂ + w • x₃ = u • x₁ + (v + w) • M := by
        dsimp [M]
        rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ (ne_of_gt hvw_pos),
          mul_div_cancel₀ _ (ne_of_gt hvw_pos), ← add_assoc]
      rw [heq]
      exact hconv hx₁ hM hu hvw_pos.le (by linarith)

  have mem_T2D_iff : ∀ x : ℝ × ℝ, x ∈ T2D ↔ 0 ≤ α_fn x ∧ 0 ≤ β_fn x ∧ 0 ≤ γ_fn x := by
    intro x
    constructor
    · intro hx
      let S : Set (ℝ × ℝ) := {z | 0 ≤ α_fn z ∧ 0 ≤ β_fn z ∧ 0 ≤ γ_fn z}
      have hsub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ S := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · obtain ⟨h1, h2, h3⟩ := bary_uniq a 1 0 0 (by ring) (by simp)
          exact ⟨by linarith, by linarith, by linarith⟩
        · obtain ⟨h1, h2, h3⟩ := bary_uniq b 0 1 0 (by ring) (by simp)
          exact ⟨by linarith, by linarith, by linarith⟩
        · obtain ⟨h1, h2, h3⟩ := bary_uniq c 0 0 1 (by ring) (by simp)
          exact ⟨by linarith, by linarith, by linarith⟩
      have hconvS : Convex ℝ S := by
        intro z₁ hz₁ z₂ hz₂ θ₁ θ₂ hθ₁ hθ₂ hθsum
        have hθ₁_eq : θ₁ = 1 - θ₂ := by linarith
        rw [hθ₁_eq]
        obtain ⟨ha, hb, hc⟩ := bary_aff z₁ z₂ θ₂
        refine ⟨?_, ?_, ?_⟩
        · rw [ha]; rw [← hθ₁_eq]; nlinarith [hz₁.1, hz₂.1]
        · rw [hb]; rw [← hθ₁_eq]; nlinarith [hz₁.2.1, hz₂.2.1]
        · rw [hc]; rw [← hθ₁_eq]; nlinarith [hz₁.2.2, hz₂.2.2]
      exact convexHull_min hsub hconvS hx
    · rintro ⟨ha, hb, hc⟩
      have h := mem_hull3 a b c (α_fn x) (β_fn x) (γ_fn x) ha hb hc (bary_sum x)
      rwa [bary_rec x] at h

  let q_ch : ℝ → ℝ × ℝ := fun s => (1 - s) • p₀ + s • p₁
  have hp₀' : p₀ ∉ T2D := hp₀
  have hp₁' : p₁ ∉ T2D := hp₁
  have hq_ch_0 : q_ch 0 = p₀ := by dsimp [q_ch]; simp
  have hq_ch_1 : q_ch 1 = p₁ := by dsimp [q_ch]; simp
  obtain ⟨x_ab, hx_ab_seg, hx_ab_open⟩ := hAB
  rw [polyEdgeSeg2D, segment_eq_image] at hx_ab_seg
  rcases hx_ab_seg with ⟨s_ab, ⟨hs_ab0, hs_ab1⟩, rfl⟩
  rw [openSegment_eq_image] at hx_ab_open
  rcases hx_ab_open with ⟨t_ab, ⟨ht_ab0, ht_ab1⟩, hq_ab_eq⟩
  have hq_ab_eq' : q_ch s_ab = (1 - t_ab) • a + t_ab • b := hq_ab_eq.symm
  have hq_ab_T2D : q_ch s_ab ∈ T2D := by
    rw [hq_ab_eq']
    dsimp only [T2D, triHull2D]
    simpa using mem_hull3 a b c (1 - t_ab) t_ab 0 (by linarith) (by linarith) le_rfl (by ring)
  have hs_ab_pos : 0 < s_ab := by
    rcases eq_or_lt_of_le hs_ab0 with rfl | hlt
    · rw [hq_ch_0] at hq_ab_T2D; exact False.elim (hp₀' hq_ab_T2D)
    · exact hlt
  have hs_ab_lt1 : s_ab < 1 := by
    rcases eq_or_lt_of_le hs_ab1 with rfl | hlt
    · rw [hq_ch_1] at hq_ab_T2D; exact False.elim (hp₁' hq_ab_T2D)
    · exact hlt
  have hbary_ab : α_fn (q_ch s_ab) = 1 - t_ab ∧ β_fn (q_ch s_ab) = t_ab ∧ γ_fn (q_ch s_ab) = 0 := by
    obtain ⟨h1, h2, h3⟩ := bary_uniq (q_ch s_ab) (1 - t_ab) t_ab 0 (by ring)
      (by simpa using hq_ab_eq'.symm)
    exact ⟨h1.symm, h2.symm, h3.symm⟩

  obtain ⟨x_bc, hx_bc_seg, hx_bc_open⟩ := hBC
  rw [polyEdgeSeg2D, segment_eq_image] at hx_bc_seg
  rcases hx_bc_seg with ⟨s_bc, ⟨hs_bc0, hs_bc1⟩, rfl⟩
  rw [openSegment_eq_image] at hx_bc_open
  rcases hx_bc_open with ⟨t_bc, ⟨ht_bc0, ht_bc1⟩, hq_bc_eq⟩
  have hq_bc_eq' : q_ch s_bc = (1 - t_bc) • b + t_bc • c := hq_bc_eq.symm
  have hq_bc_T2D : q_ch s_bc ∈ T2D := by
    rw [hq_bc_eq']
    dsimp only [T2D, triHull2D]
    simpa using mem_hull3 a b c 0 (1 - t_bc) t_bc le_rfl (by linarith) (by linarith) (by ring)
  have hs_bc_pos : 0 < s_bc := by
    rcases eq_or_lt_of_le hs_bc0 with rfl | hlt
    · rw [hq_ch_0] at hq_bc_T2D; exact False.elim (hp₀' hq_bc_T2D)
    · exact hlt
  have hs_bc_lt1 : s_bc < 1 := by
    rcases eq_or_lt_of_le hs_bc1 with rfl | hlt
    · rw [hq_ch_1] at hq_bc_T2D; exact False.elim (hp₁' hq_bc_T2D)
    · exact hlt
  have hbary_bc : α_fn (q_ch s_bc) = 0 ∧ β_fn (q_ch s_bc) = 1 - t_bc ∧ γ_fn (q_ch s_bc) = t_bc := by
    obtain ⟨h1, h2, h3⟩ := bary_uniq (q_ch s_bc) 0 (1 - t_bc) t_bc (by ring)
      (by simpa using hq_bc_eq'.symm)
    exact ⟨h1.symm, h2.symm, h3.symm⟩

  have hs_ne : s_ab ≠ s_bc := by
    intro heq
    have h1 := hbary_ab.2.2
    have h2 := hbary_bc.2.2
    rw [heq] at h1
    linarith
  have hs_diff_ne : s_bc - s_ab ≠ 0 := sub_ne_zero.mpr hs_ne.symm

  let s_lo : ℝ := min s_ab s_bc
  let s_hi : ℝ := max s_ab s_bc
  have hs_lo_pos : 0 < s_lo := lt_min hs_ab_pos hs_bc_pos
  have hs_hi_lt1 : s_hi < 1 := max_lt hs_ab_lt1 hs_bc_lt1
  have hs_lo_lt_hi : s_lo < s_hi := by
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · simpa [s_lo, s_hi, min_eq_left hlt.le, max_eq_right hlt.le] using hlt
    · simpa [s_lo, s_hi, min_eq_right hgt.le, max_eq_left hgt.le] using hgt

  have h_slab_iff : ∀ s : ℝ, q_ch s ∈ T2D ↔ s ∈ Set.Icc s_lo s_hi := by
    intro s
    let τ : ℝ := (s - s_ab) / (s_bc - s_ab)
    have hq_tau : q_ch s = (1 - τ) • q_ch s_ab + τ • q_ch s_bc := by
      ext <;> dsimp [q_ch, τ] <;> field_simp [hs_diff_ne] <;> ring
    obtain ⟨ha_s, hb_s, hc_s⟩ := bary_aff (q_ch s_ab) (q_ch s_bc) τ
    rw [← hq_tau, hbary_ab.1, hbary_bc.1] at ha_s
    rw [← hq_tau, hbary_ab.2.1, hbary_bc.2.1] at hb_s
    rw [← hq_tau, hbary_ab.2.2, hbary_bc.2.2] at hc_s
    rw [mem_T2D_iff, ha_s, hb_s, hc_s]
    have htau_iff : (0 ≤ (1 - τ) * (1 - t_ab) + τ * 0 ∧
        0 ≤ (1 - τ) * t_ab + τ * (1 - t_bc) ∧
        0 ≤ (1 - τ) * 0 + τ * t_bc) ↔ (0 ≤ τ ∧ τ ≤ 1) := by
      constructor
      · rintro ⟨h1, _, h3⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨h0, h1⟩
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    rw [htau_iff]
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · have hmin : s_lo = s_ab := min_eq_left hlt.le
      have hmax : s_hi = s_bc := max_eq_right hlt.le
      rw [hmin, hmax]
      constructor
      · rintro ⟨h0, h1⟩
        have hd : 0 < s_bc - s_ab := by linarith
        have hs1 : 0 ≤ s - s_ab := by
          have := mul_nonneg h0 hd.le
          rwa [div_mul_cancel₀ _ hs_diff_ne] at this
        have hs2 : s - s_ab ≤ s_bc - s_ab := by
          have := mul_le_mul_of_nonneg_right h1 hd.le
          simpa [τ, div_mul_cancel₀ _ hs_diff_ne] using this
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hlo, hhi⟩
        refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
        rw [div_le_one (by linarith)]
        linarith
    · have hmin : s_lo = s_bc := min_eq_right hgt.le
      have hmax : s_hi = s_ab := max_eq_left hgt.le
      rw [hmin, hmax]
      constructor
      · rintro ⟨h0, h1⟩
        have hd : 0 < s_ab - s_bc := by linarith
        have hτ_eq : τ * (s_bc - s_ab) = s - s_ab := div_mul_cancel₀ _ hs_diff_ne
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨hlo, hhi⟩
        have hd : s_bc - s_ab < 0 := by linarith
        have h0 : 0 ≤ τ := div_nonneg_of_nonpos (by linarith) hd.le
        have h1 : τ ≤ 1 := by
          have hsub : 0 ≤ (1 - τ) := by
            have heq1 : 1 - τ = (s_bc - s) / (s_bc - s_ab) := by
              dsimp [τ]; field_simp [hs_diff_ne]; ring
            rw [heq1]
            exact div_nonneg_of_nonpos (by linarith) hd.le
          linarith
        exact ⟨h0, h1⟩

  
  have hdiff_p1 : (s_bc - s_ab) * (p₁.1 - p₀.1) =
      (1 - t_bc) * b.1 + t_bc * c.1 - ((1 - t_ab) * a.1 + t_ab * b.1) := by
    have h1 := congrArg Prod.fst hq_ab_eq'
    have h2 := congrArg Prod.fst hq_bc_eq'
    dsimp [q_ch] at h1 h2
    linarith
  have hdiff_p2 : (s_bc - s_ab) * (p₁.2 - p₀.2) =
      (1 - t_bc) * b.2 + t_bc * c.2 - ((1 - t_ab) * a.2 + t_ab * b.2) := by
    have h1 := congrArg Prod.snd hq_ab_eq'
    have h2 := congrArg Prod.snd hq_bc_eq'
    dsimp [q_ch] at h1 h2
    linarith
  have hdet_ab_mul : (s_bc - s_ab) * det2D (b - a) (p₁ - p₀) = t_bc * D := by
    calc
      (s_bc - s_ab) * det2D (b - a) (p₁ - p₀)
        = (b.1 - a.1) * ((s_bc - s_ab) * (p₁.2 - p₀.2)) -
          (b.2 - a.2) * ((s_bc - s_ab) * (p₁.1 - p₀.1)) := by
            dsimp [det2D]; ring
      _ = t_bc * D := by
            rw [hdiff_p1, hdiff_p2]
            dsimp [D, det2XY, a, b, c]
            ring
  have hdet_bc_mul : (s_bc - s_ab) * det2D (c - b) (p₁ - p₀) = -(1 - t_ab) * D := by
    calc
      (s_bc - s_ab) * det2D (c - b) (p₁ - p₀)
        = (c.1 - b.1) * ((s_bc - s_ab) * (p₁.2 - p₀.2)) -
          (c.2 - b.2) * ((s_bc - s_ab) * (p₁.1 - p₀.1)) := by
            dsimp [det2D]; ring
      _ = -(1 - t_ab) * D := by
            rw [hdiff_p1, hdiff_p2]
            dsimp [D, det2XY, a, b, c]
            ring
  have hdet_prod_neg : det2D (b - a) (p₁ - p₀) * det2D (c - b) (p₁ - p₀) < 0 := by
    have hsq_pos : 0 < (s_bc - s_ab) ^ 2 := sq_pos_of_ne_zero hs_diff_ne
    have hD2_pos : 0 < D ^ 2 := sq_pos_of_ne_zero hDet
    have hprod_scaled :
        ((s_bc - s_ab) ^ 2) * (det2D (b - a) (p₁ - p₀) * det2D (c - b) (p₁ - p₀)) =
          -(t_bc * (1 - t_ab) * D ^ 2) := by
      calc
        ((s_bc - s_ab) ^ 2) * (det2D (b - a) (p₁ - p₀) * det2D (c - b) (p₁ - p₀))
          = ((s_bc - s_ab) * det2D (b - a) (p₁ - p₀)) *
            ((s_bc - s_ab) * det2D (c - b) (p₁ - p₀)) := by ring
        _ = (t_bc * D) * (-(1 - t_ab) * D) := by rw [hdet_ab_mul, hdet_bc_mul]
        _ = -(t_bc * (1 - t_ab) * D ^ 2) := by ring
    have hrhs_neg : -(t_bc * (1 - t_ab) * D ^ 2) < 0 := by
      have : 0 < t_bc * (1 - t_ab) := mul_pos ht_bc0 (by linarith)
      nlinarith
    nlinarith
  have hdet_ab_ne : det2D (b - a) (p₁ - p₀) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hdet_prod_neg; linarith
  have hdet_bc_ne : det2D (c - b) (p₁ - p₀) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdet_prod_neg; linarith

  
  let g_gap : ℝ → ℝ := fun s =>
    ((1 - s) * projZ Q₀ + s * projZ Q₁) -
      (α_fn (q_ch s) * projZ A + β_fn (q_ch s) * projZ B + γ_fn (q_ch s) * projZ C)

  have hg_ne_zero : ∀ s ∈ Set.Icc s_lo s_hi, g_gap s ≠ 0 := by
    intro s hs hzero
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hs_lo_pos.le hs.1, le_trans hs.2 hs_hi_lt1.le⟩
    let X_s : R3 := (1 - s) • Q₀ + s • Q₁
    have hX_seg : X_s ∈ segment ℝ Q₀ Q₁ := by
      rw [segment_eq_image]
      exact ⟨s, hs01, rfl⟩
    have hq_mem : q_ch s ∈ T2D := (h_slab_iff s).mpr hs
    obtain ⟨ha0, hb0, hc0⟩ := (mem_T2D_iff (q_ch s)).mp hq_mem
    let Y_s : R3 := α_fn (q_ch s) • A + β_fn (q_ch s) • B + γ_fn (q_ch s) • C
    have hY_hull : Y_s ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      mem_hull3 A B C _ _ _ ha0 hb0 hc0 (bary_sum (q_ch s))
    have hrec_s := bary_rec (q_ch s)
    have hXY_eq : X_s = Y_s := by
      ext j
      fin_cases j
      · have h0 := congrArg Prod.fst hrec_s
        simp only [X_s, Y_s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - s) * p₀.1 + s * p₁.1 =
          α_fn (q_ch s) * a.1 + β_fn (q_ch s) * b.1 + γ_fn (q_ch s) * c.1
        dsimp [q_ch] at h0
        linarith
      · have h1 := congrArg Prod.snd hrec_s
        simp only [X_s, Y_s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - s) * p₀.2 + s * p₁.2 =
          α_fn (q_ch s) * a.2 + β_fn (q_ch s) * b.2 + γ_fn (q_ch s) * c.2
        dsimp [q_ch] at h1
        linarith
      · simp only [X_s, Y_s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (1 - s) * projZ Q₀ + s * projZ Q₁ =
          α_fn (q_ch s) * projZ A + β_fn (q_ch s) * projZ B + γ_fn (q_ch s) * projZ C
        dsimp [g_gap] at hzero
        linarith
    rw [hXY_eq] at hX_seg
    exact Set.disjoint_left.mp hDisj3D hX_seg hY_hull

  have hg_aff : ∀ θ : ℝ, g_gap ((1 - θ) * s_ab + θ * s_bc) = (1 - θ) * g_gap s_ab + θ * g_gap s_bc := by
    intro θ
    have hq_lin : q_ch ((1 - θ) * s_ab + θ * s_bc) = (1 - θ) • q_ch s_ab + θ • q_ch s_bc := by
      ext <;> dsimp [q_ch] <;> ring
    obtain ⟨ha_θ, hb_θ, hc_θ⟩ := bary_aff (q_ch s_ab) (q_ch s_bc) θ
    dsimp [g_gap]
    rw [hq_lin, ha_θ, hb_θ, hc_θ]
    ring

  have hg_same_sign : (0 < g_gap s_ab ∧ 0 < g_gap s_bc) ∨ (g_gap s_ab < 0 ∧ g_gap s_bc < 0) := by
    have hab_mem : s_ab ∈ Set.Icc s_lo s_hi := ⟨min_le_left _ _, le_max_left _ _⟩
    have hbc_mem : s_bc ∈ Set.Icc s_lo s_hi := ⟨min_le_right _ _, le_max_right _ _⟩
    have hgab_ne : g_gap s_ab ≠ 0 := hg_ne_zero s_ab hab_mem
    have hgbc_ne : g_gap s_bc ≠ 0 := hg_ne_zero s_bc hbc_mem
    rcases lt_or_gt_of_ne hgab_ne with hab_neg | hab_pos
    · rcases lt_or_gt_of_ne hgbc_ne with hbc_neg | hbc_pos
      · exact Or.inr ⟨hab_neg, hbc_neg⟩
      · exfalso
        have hden : g_gap s_ab - g_gap s_bc < 0 := by linarith
        let θ : ℝ := g_gap s_ab / (g_gap s_ab - g_gap s_bc)
        have hθ0 : 0 ≤ θ := div_nonneg_of_nonpos hab_neg.le hden.le
        have hθ1 : θ ≤ 1 := by
          have : 1 - θ = (-g_gap s_bc) / (g_gap s_ab - g_gap s_bc) := by
            dsimp [θ]; field_simp [ne_of_lt hden]; ring
          have h1m : 0 ≤ 1 - θ := by rw [this]; exact div_nonneg_of_nonpos (by linarith) hden.le
          linarith
        let s_star : ℝ := (1 - θ) * s_ab + θ * s_bc
        have hs_star_mem : s_star ∈ Set.Icc s_lo s_hi := by
          refine ⟨?_, ?_⟩
          · have h1 : s_lo ≤ s_ab := min_le_left _ _
            have h2 : s_lo ≤ s_bc := min_le_right _ _
            dsimp [s_star]; nlinarith
          · have h1 : s_ab ≤ s_hi := le_max_left _ _
            have h2 : s_bc ≤ s_hi := le_max_right _ _
            dsimp [s_star]; nlinarith
        have hzero : g_gap s_star = 0 := by
          dsimp [s_star]
          rw [hg_aff θ]
          dsimp [θ]
          field_simp [ne_of_lt hden]
          ring
        exact hg_ne_zero s_star hs_star_mem hzero
    · rcases lt_or_gt_of_ne hgbc_ne with hbc_neg | hbc_pos
      · exfalso
        have hden : 0 < g_gap s_ab - g_gap s_bc := by linarith
        let θ : ℝ := g_gap s_ab / (g_gap s_ab - g_gap s_bc)
        have hθ0 : 0 ≤ θ := div_nonneg hab_pos.le hden.le
        have hθ1 : θ ≤ 1 := by
          rw [div_le_one hden]; linarith
        let s_star : ℝ := (1 - θ) * s_ab + θ * s_bc
        have hs_star_mem : s_star ∈ Set.Icc s_lo s_hi := by
          refine ⟨?_, ?_⟩
          · have h1 : s_lo ≤ s_ab := min_le_left _ _
            have h2 : s_lo ≤ s_bc := min_le_right _ _
            dsimp [s_star]; nlinarith
          · have h1 : s_ab ≤ s_hi := le_max_left _ _
            have h2 : s_bc ≤ s_hi := le_max_right _ _
            dsimp [s_star]; nlinarith
        have hzero : g_gap s_star = 0 := by
          dsimp [s_star]
          rw [hg_aff θ]
          dsimp [θ]
          field_simp [ne_of_gt hden]
          ring
        exact hg_ne_zero s_star hs_star_mem hzero
      · exact Or.inl ⟨hab_pos, hbc_pos⟩

  have hgab_val : g_gap s_ab =
      ((1 - s_ab) * projZ Q₀ + s_ab * projZ Q₁) - ((1 - t_ab) * projZ A + t_ab * projZ B) := by
    dsimp [g_gap]
    rw [hbary_ab.1, hbary_ab.2.1, hbary_ab.2.2]
    ring
  have hgbc_val : g_gap s_bc =
      ((1 - s_bc) * projZ Q₀ + s_bc * projZ Q₁) - ((1 - t_bc) * projZ B + t_bc * projZ C) := by
    dsimp [g_gap]
    rw [hbary_bc.1, hbary_bc.2.1, hbary_bc.2.2]
    ring

  
  
  
  have unpack_edge_opt : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
      edgePairCrossingOpt polys cU kU cO kO = some cr →
      let PU := polys.getD cU []
      let PO := polys.getD cO []
      let a1 := projXY (PU.getD kU 0)
      let a2 := projXY (PU.getD ((kU + 1) % PU.length) 0)
      let b1 := projXY (PO.getD kO 0)
      let b2 := projXY (PO.getD ((kO + 1) % PO.length) 0)
      (cU, kU) ≠ (cO, kO) ∧
      cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO ∧ cr.kO = kO ∧
      0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
      cr.pt = (1 - cr.sU) • a1 + cr.sU • a2 ∧
      cr.pt = (1 - cr.sO) • b1 + cr.sO • b2 := by
    intro polys cU kU cO kO cr hopt
    dsimp only [edgePairCrossingOpt] at hopt
    set PU := polys.getD cU []
    set PO := polys.getD cO []
    set p1 := PU.getD kU 0
    set p2 := PU.getD ((kU + 1) % PU.length) 0
    set q1 := PO.getD kO 0
    set q2 := PO.getD ((kO + 1) % PO.length) 0
    set a1 := projXY p1
    set a2 := projXY p2
    set b1 := projXY q1
    set b2 := projXY q2
    set dx1 := a2.1 - a1.1
    set dy1 := a2.2 - a1.2
    set dx2 := b2.1 - b1.1
    set dy2 := b2.2 - b1.2
    set det := dx1 * dy2 - dy1 * dx2
    by_cases hdet : det = 0
    · rw [@decide_eq_true _ (Classical.propDecidable _) hdet] at hopt; simp at hopt
    · rw [@decide_eq_false _ (Classical.propDecidable _) hdet] at hopt
      simp only [Bool.false_eq_true, ↓reduceIte] at hopt
      set rx := b1.1 - a1.1
      set ry := b1.2 - a1.2
      set s := (rx * dy2 - ry * dx2) / det
      set t := (rx * dy1 - ry * dx1) / det
      set zU := projZ p1 + s * (projZ p2 - projZ p1)
      set zO := projZ q1 + t * (projZ q2 - projZ q1)
      by_cases hcond : 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO
      · rw [@decide_eq_true _ (Classical.propDecidable _) hcond] at hopt
        simp only [↓reduceIte, Option.some.injEq] at hopt
        subst hopt
        refine ⟨?_, rfl, rfl, rfl, rfl, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, ?_, ?_⟩
        · rintro ⟨rfl, rfl⟩
          apply hdet
          dsimp [det, dx1, dy1, dx2, dy2, a1, a2, b1, b2, p1, p2, q1, q2, PU, PO]
          ring
        · ext <;> dsimp [dx1, dy1] <;> ring
        · change (a1.1 + s * dx1, a1.2 + s * dy1) = (1 - t) • b1 + t • b2
          ext <;>
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            dsimp only [s, t] <;>
            field_simp [hdet] <;>
            dsimp only [rx, ry, det, dx1, dy1, dx2, dy2] <;>
            ring
      · rw [@decide_eq_false _ (Classical.propDecidable _) hcond] at hopt; simp at hopt

  have eval_edge_opt : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (s₀ t₀ : ℝ),
      let PU := polys.getD cU []
      let PO := polys.getD cO []
      let p1 := PU.getD kU 0
      let p2 := PU.getD ((kU + 1) % PU.length) 0
      let q1 := PO.getD kO 0
      let q2 := PO.getD ((kO + 1) % PO.length) 0
      let a1 := projXY p1
      let a2 := projXY p2
      let b1 := projXY q1
      let b2 := projXY q2
      det2D (a2 - a1) (b2 - b1) ≠ 0 →
      0 < s₀ → s₀ < 1 → 0 < t₀ → t₀ < 1 →
      (1 - s₀) • a1 + s₀ • a2 = (1 - t₀) • b1 + t₀ • b2 →
      (1 - s₀) * projZ p1 + s₀ * projZ p2 < (1 - t₀) * projZ q1 + t₀ * projZ q2 →
      edgePairCrossingOpt polys cO kO cU kU = none ∧
      ∃ cr : RawPolyCrossing,
        edgePairCrossingOpt polys cU kU cO kO = some cr ∧
        cr.cU = cU ∧ cr.kU = kU ∧ cr.sU = s₀ ∧
        cr.cO = cO ∧ cr.kO = kO ∧ cr.sO = t₀ ∧
        cr.pt = (1 - s₀) • a1 + s₀ • a2 ∧
        cr.isPos = @decide (0 < det2D (b2 - b1) (a2 - a1)) (Classical.propDecidable _) := by
    intro polys cU kU cO kO s₀ t₀
    dsimp only
    intro hdet_ne hs0 hs1 ht0 ht1 hpt_eq hz_lt
    set PU := polys.getD cU [] with hPU_def
    set PO := polys.getD cO [] with hPO_def
    set p1 := PU.getD kU 0 with hp1_def
    set p2 := PU.getD ((kU + 1) % PU.length) 0 with hp2_def
    set q1 := PO.getD kO 0 with hq1_def
    set q2 := PO.getD ((kO + 1) % PO.length) 0 with hq2_def
    set a1 := projXY p1 with ha1_def
    set a2 := projXY p2 with ha2_def
    set b1 := projXY q1 with hb1_def
    set b2 := projXY q2 with hb2_def
    have hpt1 : (1 - s₀) * a1.1 + s₀ * a2.1 = (1 - t₀) * b1.1 + t₀ * b2.1 :=
      congrArg Prod.fst hpt_eq
    have hpt2 : (1 - s₀) * a1.2 + s₀ * a2.2 = (1 - t₀) * b1.2 + t₀ * b2.2 :=
      congrArg Prod.snd hpt_eq
    have hrx : b1.1 - a1.1 = s₀ * (a2.1 - a1.1) - t₀ * (b2.1 - b1.1) := by linarith
    have hry : b1.2 - a1.2 = s₀ * (a2.2 - a1.2) - t₀ * (b2.2 - b1.2) := by linarith
    have hdet1 : (a2.1 - a1.1) * (b2.2 - b1.2) - (a2.2 - a1.2) * (b2.1 - b1.1) ≠ 0 := hdet_ne
    have hdet2 : (b2.1 - b1.1) * (a2.2 - a1.2) - (b2.2 - b1.2) * (a2.1 - a1.1) ≠ 0 := by
      intro h0; apply hdet1; linarith
    constructor
    · dsimp only [edgePairCrossingOpt]
      simp only [← hPU_def, ← hPO_def, ← hp1_def, ← hp2_def, ← hq1_def, ← hq2_def,
        ← ha1_def, ← ha2_def, ← hb1_def, ← hb2_def]
      rw [@decide_eq_false _ (Classical.propDecidable _) hdet2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hs_rev : ((a1.1 - b1.1) * (a2.2 - a1.2) - (a1.2 - b1.2) * (a2.1 - a1.1)) /
          ((b2.1 - b1.1) * (a2.2 - a1.2) - (b2.2 - b1.2) * (a2.1 - a1.1)) = t₀ := by
        have hax : a1.1 - b1.1 = -(b1.1 - a1.1) := by ring
        have hay : a1.2 - b1.2 = -(b1.2 - a1.2) := by ring
        rw [div_eq_iff hdet2, hax, hay, hrx, hry]; ring
      have ht_rev : ((a1.1 - b1.1) * (b2.2 - b1.2) - (a1.2 - b1.2) * (b2.1 - b1.1)) /
          ((b2.1 - b1.1) * (a2.2 - a1.2) - (b2.2 - b1.2) * (a2.1 - a1.1)) = s₀ := by
        have hax : a1.1 - b1.1 = -(b1.1 - a1.1) := by ring
        have hay : a1.2 - b1.2 = -(b1.2 - a1.2) := by ring
        rw [div_eq_iff hdet2, hax, hay, hrx, hry]; ring
      rw [hs_rev, ht_rev]
      have hncond : ¬ (0 < t₀ ∧ t₀ < 1 ∧ 0 < s₀ ∧ s₀ < 1 ∧
          projZ q1 + t₀ * (projZ q2 - projZ q1) < projZ p1 + s₀ * (projZ p2 - projZ p1)) := by
        rintro ⟨_, _, _, _, hlt⟩; linarith
      rw [@decide_eq_false _ (Classical.propDecidable _) hncond]
      simp only [Bool.false_eq_true, ↓reduceIte]
    · dsimp only [edgePairCrossingOpt]
      simp only [← hPU_def, ← hPO_def, ← hp1_def, ← hp2_def, ← hq1_def, ← hq2_def,
        ← ha1_def, ← ha2_def, ← hb1_def, ← hb2_def]
      rw [@decide_eq_false _ (Classical.propDecidable _) hdet1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hs_fwd : ((b1.1 - a1.1) * (b2.2 - b1.2) - (b1.2 - a1.2) * (b2.1 - b1.1)) /
          ((a2.1 - a1.1) * (b2.2 - b1.2) - (a2.2 - a1.2) * (b2.1 - b1.1)) = s₀ := by
        rw [div_eq_iff hdet1, hrx, hry]; ring
      have ht_fwd : ((b1.1 - a1.1) * (a2.2 - a1.2) - (b1.2 - a1.2) * (a2.1 - a1.1)) /
          ((a2.1 - a1.1) * (b2.2 - b1.2) - (a2.2 - a1.2) * (b2.1 - b1.1)) = t₀ := by
        rw [div_eq_iff hdet1, hrx, hry]; ring
      rw [hs_fwd, ht_fwd]
      have hcond : 0 < s₀ ∧ s₀ < 1 ∧ 0 < t₀ ∧ t₀ < 1 ∧
          projZ p1 + s₀ * (projZ p2 - projZ p1) < projZ q1 + t₀ * (projZ q2 - projZ q1) :=
        ⟨hs0, hs1, ht0, ht1, by linarith⟩
      rw [@decide_eq_true _ (Classical.propDecidable _) hcond]
      simp only [↓reduceIte]
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
      ext <;> dsimp <;> ring

  have getD_mid : ∀ (xs tail : List R3) (x : R3),
      (xs ++ x :: tail).getD xs.length 0 = x := by
    intro xs tail x
    have hlt : xs.length < (xs ++ x :: tail).length := by simp
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right (le_refl _)]
    simp

  
  have hP₁_getD : polys₁.getD i.val [] = L₁ ++ [A, C] ++ L₂ := by
    rw [List.getD_eq_getElem _ _ i.isLt, hP₁_eq]
  have hP₁_len : (polys₁.getD i.val []).length = m + 2 + L₂.length := by
    rw [hP₁_getD]; simp [m]; omega
  have hP₁_m : (polys₁.getD i.val []).getD m 0 = A := by
    rw [hP₁_getD, List.append_assoc]
    exact getD_mid L₁ (C :: L₂) A
  have hP₁_m1 : (polys₁.getD i.val []).getD (m + 1) 0 = C := by
    rw [hP₁_getD]
    have heq : L₁ ++ [A, C] ++ L₂ = (L₁ ++ [A]) ++ C :: L₂ := by simp
    have hmlen : (L₁ ++ [A]).length = m + 1 := by simp [m]
    rw [heq, ← hmlen]
    exact getD_mid (L₁ ++ [A]) L₂ C

  have hPrev_no_int : ∀ s : ℝ, 0 < s → s < 1 →
      let P₁ := polys₁.getD i.val []
      (1 - s) • projXY (P₁.getD (m - 1) 0) + s • projXY (P₁.getD ((m - 1 + 1) % P₁.length) 0) ∉ T2D := by
    intro s hs0 hs1 P₁ hmem
    have hm_sub : m - 1 + 1 = m := by omega
    have hm_lt : m < P₁.length := by dsimp [P₁]; rw [hP₁_len]; omega
    have hmod : (m - 1 + 1) % P₁.length = m := by rw [hm_sub, Nat.mod_eq_of_lt hm_lt]
    have hend2 : projXY (P₁.getD ((m - 1 + 1) % P₁.length) 0) = a := by
      dsimp [P₁, a]; rw [hmod, hP₁_m]
    have hseg : (1 - s) • projXY (P₁.getD (m - 1) 0) + s • projXY (P₁.getD ((m - 1 + 1) % P₁.length) 0) ∈
        polyEdgeSeg2D polys₁ i.val (m - 1) := by
      rw [polyEdgeSeg2D, segment_eq_image]
      exact ⟨s, ⟨hs0.le, hs1.le⟩, rfl⟩
    have hin : (1 - s) • projXY (P₁.getD (m - 1) 0) + s • a ∈ ({a} : Set (ℝ × ℝ)) := by
      rw [← hPrev]
      rw [hend2] at hmem hseg
      exact ⟨hseg, hmem⟩
    rw [Set.mem_singleton_iff] at hin
    have h1 : (1 - s) * ((projXY (P₁.getD (m - 1) 0)).1 - a.1) = 0 := by
      have := congrArg Prod.fst hin; dsimp at this; linarith
    have h2 : (1 - s) * ((projXY (P₁.getD (m - 1) 0)).2 - a.2) = 0 := by
      have := congrArg Prod.snd hin; dsimp at this; linarith
    have h1s_ne : 1 - s ≠ 0 := by linarith
    have heq_end : projXY (P₁.getD (m - 1) 0) = a := by
      ext
      · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h1s_ne)
      · exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h1s_ne)
    have hP₁_mem : polys₁[i.val]'i.isLt ∈ polys₁ := List.getElem_mem i.isLt
    have hm1_lt : m - 1 < (polys₁[i.val]'i.isLt).length := by
      rw [← List.getD_eq_getElem polys₁ [] i.isLt, hP₁_len]; omega
    have hnonvert := hReg₁.2.1 (polys₁[i.val]'i.isLt) hP₁_mem ⟨m - 1, hm1_lt⟩
    apply hnonvert
    have hget_eq : polys₁[i.val]'i.isLt = P₁ := (List.getD_eq_getElem polys₁ [] i.isLt).symm
    have h1' : projXY ((polys₁[i.val]'i.isLt)[(m - 1 + 1) % (polys₁[i.val]'i.isLt).length]'
        (Nat.mod_lt _ (Nat.zero_lt_of_lt hm1_lt))) = a := by
      rw [← List.getD_eq_getElem _ 0]
      simpa [hget_eq] using hend2
    have h2' : projXY ((polys₁[i.val]'i.isLt)[m - 1]'hm1_lt) = projXY (P₁.getD (m - 1) 0) := by
      rw [← List.getD_eq_getElem _ 0]
      simp [hget_eq]
    rw [h1', h2', heq_end]

  have hNext_no_int : ∀ s : ℝ, 0 < s → s < 1 →
      let P₁ := polys₁.getD i.val []
      (1 - s) • projXY (P₁.getD (m + 1) 0) + s • projXY (P₁.getD ((m + 1 + 1) % P₁.length) 0) ∉ T2D := by
    intro s hs0 hs1 P₁ hmem
    have hend1 : projXY (P₁.getD (m + 1) 0) = c := by dsimp [P₁, c]; rw [hP₁_m1]
    have hseg : (1 - s) • projXY (P₁.getD (m + 1) 0) + s • projXY (P₁.getD ((m + 1 + 1) % P₁.length) 0) ∈
        polyEdgeSeg2D polys₁ i.val (m + 1) := by
      rw [polyEdgeSeg2D, segment_eq_image]
      exact ⟨s, ⟨hs0.le, hs1.le⟩, rfl⟩
    let v_next := projXY (P₁.getD ((m + 1 + 1) % P₁.length) 0)
    have hin : (1 - s) • c + s • v_next ∈ ({c} : Set (ℝ × ℝ)) := by
      rw [← hNext]
      rw [hend1] at hmem hseg
      exact ⟨hseg, hmem⟩
    rw [Set.mem_singleton_iff] at hin
    have h1 : s * (v_next.1 - c.1) = 0 := by
      have := congrArg Prod.fst hin; dsimp at this; linarith
    have h2 : s * (v_next.2 - c.2) = 0 := by
      have := congrArg Prod.snd hin; dsimp at this; linarith
    have hs_ne0 : s ≠ 0 := ne_of_gt hs0
    have heq_end : v_next = c := by
      ext
      · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hs_ne0)
      · exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hs_ne0)
    have hP₁_mem : polys₁[i.val]'i.isLt ∈ polys₁ := List.getElem_mem i.isLt
    have hm1_lt : m + 1 < (polys₁[i.val]'i.isLt).length := by
      rw [← List.getD_eq_getElem polys₁ [] i.isLt, hP₁_len]; omega
    have hnonvert := hReg₁.2.1 (polys₁[i.val]'i.isLt) hP₁_mem ⟨m + 1, hm1_lt⟩
    apply hnonvert
    have hget_eq : polys₁[i.val]'i.isLt = P₁ := (List.getD_eq_getElem polys₁ [] i.isLt).symm
    have h1' : projXY ((polys₁[i.val]'i.isLt)[(m + 1 + 1) % (polys₁[i.val]'i.isLt).length]'
        (Nat.mod_lt _ (Nat.zero_lt_of_lt hm1_lt))) = v_next := by
      rw [← List.getD_eq_getElem _ 0]
      simp [hget_eq, v_next]
    have h2' : projXY ((polys₁[i.val]'i.isLt)[m + 1]'hm1_lt) = c := by
      rw [← List.getD_eq_getElem _ 0]
      simpa [hget_eq] using hend1
    rw [h1', h2', heq_end]

  have hEdge1_hit : ∀ c₁ < polys₁.length, ∀ k₁ < (polys₁.getD c₁ []).length, ∀ s : ℝ,
      0 < s → s < 1 →
      let P := polys₁.getD c₁ []
      (1 - s) • projXY (P.getD k₁ 0) + s • projXY (P.getD ((k₁ + 1) % P.length) 0) ∈ T2D →
      (c₁, k₁) = (i.val, m) ∨ (c₁, k₁) = (c₀, k₀) := by
    intro c₁ hc₁ k₁ hk₁ s hs0 hs1 P hmem
    by_cases heq_m1 : (c₁, k₁) = (i.val, m - 1)
    · rcases Prod.mk.inj heq_m1 with ⟨rfl, rfl⟩
      exact False.elim (hPrev_no_int s hs0 hs1 hmem)
    · by_cases heq_m : (c₁, k₁) = (i.val, m)
      · exact Or.inl heq_m
      · by_cases heq_mp1 : (c₁, k₁) = (i.val, m + 1)
        · rcases Prod.mk.inj heq_mp1 with ⟨rfl, rfl⟩
          exact False.elim (hNext_no_int s hs0 hs1 hmem)
        · by_cases heq_c0 : (c₁, k₁) = (c₀, k₀)
          · exact Or.inr heq_c0
          · exfalso
            have hbg : IsNonIncBgEdgeIdx polys₁ i m c₁ k₁ :=
              ⟨hc₁, hk₁, heq_m1, heq_m, heq_mp1⟩
            have hdisj := hOtherBg c₁ k₁ hbg heq_c0
            have hseg : (1 - s) • projXY (P.getD k₁ 0) + s • projXY (P.getD ((k₁ + 1) % P.length) 0) ∈
                polyEdgeSeg2D polys₁ c₁ k₁ := by
              rw [polyEdgeSeg2D, segment_eq_image]
              exact ⟨s, ⟨hs0.le, hs1.le⟩, rfl⟩
            exact Set.disjoint_left.mp hdisj hseg hmem

  have hSegAC_eq : polyEdgeSeg2D polys₁ i.val m = segment ℝ a c := by
    unfold polyEdgeSeg2D
    dsimp only
    have hm1_lt : m + 1 < (polys₁.getD i.val []).length := by rw [hP₁_len]; omega
    rw [Nat.mod_eq_of_lt hm1_lt, hP₁_m, hP₁_m1]

  have hCrs1_no_T2D : ∀ cr₁ ∈ rawPolyCrossings polys₁, cr₁.pt ∉ T2D := by
    intro cr₁ hmem hpt
    obtain ⟨hcU, hkU, hcO, hkO, _, _, _, _, _, hopt⟩ := hCat₁.2.1 cr₁ hmem
    obtain ⟨hne_pair, _, _, _, _, hsU0, hsU1, hsO0, hsO1, hptU, hptO⟩ :=
      unpack_edge_opt polys₁ cr₁.cU cr₁.kU cr₁.cO cr₁.kO cr₁ hopt
    have hU_cases := hEdge1_hit cr₁.cU hcU cr₁.kU hkU cr₁.sU hsU0 hsU1 (hptU ▸ hpt)
    have hO_cases := hEdge1_hit cr₁.cO hcO cr₁.kO hkO cr₁.sO hsO0 hsO1 (hptO ▸ hpt)
    have hsegU : cr₁.pt ∈ polyEdgeSeg2D polys₁ cr₁.cU cr₁.kU := by
      rw [hptU, polyEdgeSeg2D, segment_eq_image]
      exact ⟨cr₁.sU, ⟨hsU0.le, hsU1.le⟩, rfl⟩
    have hsegO : cr₁.pt ∈ polyEdgeSeg2D polys₁ cr₁.cO cr₁.kO := by
      rw [hptO, polyEdgeSeg2D, segment_eq_image]
      exact ⟨cr₁.sO, ⟨hsO0.le, hsO1.le⟩, rfl⟩
    rcases hU_cases with hU | hU <;> rcases hO_cases with hO | hO
    · exact hne_pair (hU.trans hO.symm)
    · rcases Prod.mk.inj hU with ⟨hU1, hU2⟩
      rcases Prod.mk.inj hO with ⟨hO1, hO2⟩
      rw [hU1, hU2, hSegAC_eq] at hsegU
      rw [hO1, hO2] at hsegO
      exact Set.disjoint_left.mp hDisjAC hsegO hsegU
    · rcases Prod.mk.inj hU with ⟨hU1, hU2⟩
      rcases Prod.mk.inj hO with ⟨hO1, hO2⟩
      rw [hU1, hU2] at hsegU
      rw [hO1, hO2, hSegAC_eq] at hsegO
      exact Set.disjoint_left.mp hDisjAC hsegU hsegO
    · exact hne_pair (hU.trans hO.symm)

  have hCrs1_chord_sep : ∀ cr₁ ∈ rawPolyCrossings polys₁,
      ((cr₁.cU, cr₁.kU) = (c₀, k₀) → cr₁.sU < s_lo ∨ s_hi < cr₁.sU) ∧
      ((cr₁.cO, cr₁.kO) = (c₀, k₀) → cr₁.sO < s_lo ∨ s_hi < cr₁.sO) := by
    intro cr₁ hmem
    have hnot := hCrs1_no_T2D cr₁ hmem
    obtain ⟨_, _, _, _, _, _, _, _, _, hopt⟩ := hCat₁.2.1 cr₁ hmem
    obtain ⟨_, _, _, _, _, _, _, _, _, hptU, hptO⟩ :=
      unpack_edge_opt polys₁ cr₁.cU cr₁.kU cr₁.cO cr₁.kO cr₁ hopt
    constructor
    · intro hU
      rcases Prod.mk.inj hU with ⟨hc_eq, hk_eq⟩
      have hq_not : q_ch cr₁.sU ∉ T2D := by
        intro hq
        apply hnot
        rw [hptU, hc_eq, hk_eq]
        exact hq
      have hnot_icc : cr₁.sU ∉ Set.Icc s_lo s_hi := fun h => hq_not ((h_slab_iff cr₁.sU).mpr h)
      by_contra hcon
      rcases not_or.mp hcon with ⟨h1, h2⟩
      exact hnot_icc ⟨not_lt.mp h1, not_lt.mp h2⟩
    · intro hO
      rcases Prod.mk.inj hO with ⟨hc_eq, hk_eq⟩
      have hq_not : q_ch cr₁.sO ∉ T2D := by
        intro hq
        apply hnot
        rw [hptO, hc_eq, hk_eq]
        exact hq
      have hnot_icc : cr₁.sO ∉ Set.Icc s_lo s_hi := fun h => hq_not ((h_slab_iff cr₁.sO).mpr h)
      by_contra hcon
      rcases not_or.mp hcon with ⟨h1, h2⟩
      exact hnot_icc ⟨not_lt.mp h1, not_lt.mp h2⟩

  
  let k₀' : ℕ := shiftTriEdge i.val m c₀ k₀
  have hi_lt₂ : i.val < polys₂.length := hlen_com ▸ i.isLt
  have hc₀_lt₂ : c₀ < polys₂.length := hlen_sync ▸ hc₀_lt₁
  obtain ⟨hk₀'_lt₂, hQ₀_2_raw, hQ₁_2_raw, _⟩ := hShiftEdge c₀ hc₀_lt₁ k₀ hk₀_lt₁ hc₀k₀_ne_m
  have hQ₀_2 : (polys₂.getD c₀ []).getD k₀' 0 = Q₀ := hQ₀_2_raw
  have hQ₁_2 : (polys₂.getD c₀ []).getD ((k₀' + 1) % (polys₂.getD c₀ []).length) 0 = Q₁ := hQ₁_2_raw
  have hP₂_getD : polys₂.getD i.val [] = L₁ ++ [A, B, C] ++ L₂ := by
    rw [List.getD_eq_getElem _ _ hi_lt₂, hP₂_eq]
  have hP₂_len : (polys₂.getD i.val []).length = m + 3 + L₂.length := by
    rw [hP₂_getD]; simp [m]; omega
  have hm_lt_P₂ : m < (polys₂.getD i.val []).length := by rw [hP₂_len]; omega
  have hm1_lt_P₂ : m + 1 < (polys₂.getD i.val []).length := by rw [hP₂_len]; omega
  have hm2_lt_P₂ : m + 2 < (polys₂.getD i.val []).length := by rw [hP₂_len]; omega
  have hP₂_m : (polys₂.getD i.val []).getD m 0 = A := by
    rw [hP₂_getD, List.append_assoc]; exact getD_mid L₁ (B :: C :: L₂) A
  have hP₂_m1 : (polys₂.getD i.val []).getD (m + 1) 0 = B := by
    rw [hP₂_getD]
    have heq : L₁ ++ [A, B, C] ++ L₂ = (L₁ ++ [A]) ++ B :: C :: L₂ := by simp
    have hmlen : (L₁ ++ [A]).length = m + 1 := by simp [m]
    rw [heq, ← hmlen]; exact getD_mid (L₁ ++ [A]) (C :: L₂) B
  have hP₂_m2 : (polys₂.getD i.val []).getD (m + 2) 0 = C := by
    rw [hP₂_getD]
    have heq : L₁ ++ [A, B, C] ++ L₂ = (L₁ ++ [A, B]) ++ C :: L₂ := by simp
    have hmlen : (L₁ ++ [A, B]).length = m + 2 := by simp [m]
    rw [heq, ← hmlen]; exact getD_mid (L₁ ++ [A, B]) L₂ C
  have hP₂_m1_mod : (polys₂.getD i.val []).getD ((m + 1) % (polys₂.getD i.val []).length) 0 = B := by
    rw [Nat.mod_eq_of_lt hm1_lt_P₂, hP₂_m1]
  have hP₂_m2_mod : (polys₂.getD i.val []).getD ((m + 1 + 1) % (polys₂.getD i.val []).length) 0 = C := by
    have : m + 1 + 1 = m + 2 := rfl
    rw [this, Nat.mod_eq_of_lt hm2_lt_P₂, hP₂_m2]

  have hk₀'_ne_m : (c₀, k₀') ≠ (i.val, m) := by
    dsimp [k₀', shiftTriEdge]
    split_ifs with hcond
    · intro heq; have := (Prod.mk.inj heq).2; omega
    · exact hc₀k₀_ne_m
  have hk₀'_ne_m1 : (c₀, k₀') ≠ (i.val, m + 1) := by
    dsimp [k₀', shiftTriEdge]
    split_ifs with hcond
    · intro heq; have := (Prod.mk.inj heq).2; omega
    · intro heq
      rcases Prod.mk.inj heq with ⟨hc_eq, hk_eq⟩
      exact hcond ⟨hc_eq, by omega⟩

  have hEdge2_hit : ∀ c₂ < polys₂.length, ∀ k₂ < (polys₂.getD c₂ []).length, ∀ s : ℝ,
      0 < s → s < 1 →
      let P := polys₂.getD c₂ []
      (1 - s) • projXY (P.getD k₂ 0) + s • projXY (P.getD ((k₂ + 1) % P.length) 0) ∈ T2D →
      (c₂, k₂) = (i.val, m) ∨ (c₂, k₂) = (i.val, m + 1) ∨ (c₂, k₂) = (c₀, k₀') := by
    intro c₂ hc₂ k₂ hk₂ s hs0 hs1 P hmem
    rcases hEdgeSurj c₂ hc₂ k₂ hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k₁, hk₁, hne_m, hk₂_eq⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right
      have hc₂_lt₁ : c₂ < polys₁.length := hlen_sync.symm ▸ hc₂
      obtain ⟨_, hend0, hend1, _⟩ := hShiftEdge c₂ hc₂_lt₁ k₁ hk₁ hne_m
      have hmem1 : (1 - s) • projXY ((polys₁.getD c₂ []).getD k₁ 0) +
          s • projXY ((polys₁.getD c₂ []).getD ((k₁ + 1) % (polys₁.getD c₂ []).length) 0) ∈ T2D := by
        dsimp [P] at hmem
        rwa [hk₂_eq, hend0, hend1] at hmem
      rcases hEdge1_hit c₂ hc₂_lt₁ k₁ hk₁ s hs0 hs1 hmem1 with h1 | h2
      · exact False.elim (hne_m h1)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact Prod.ext rfl hk₂_eq

  have hAB_BC_none : edgePairCrossingOpt polys₂ i.val m i.val (m + 1) = none ∧
      edgePairCrossingOpt polys₂ i.val (m + 1) i.val m = none := by
    have no_inter : ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 →
        (1 - s) • a + s • b ≠ (1 - t) • b + t • c := by
      intro s t hs0 hs1 ht0 ht1 heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp at h1 h2
      have hD0 : t * D = 0 := by
        dsimp [D, det2XY, a, b, c]
        have hx : t * (c.1 - a.1) = (s + t - 1) * (b.1 - a.1) := by linarith
        have hy : t * (c.2 - a.2) = (s + t - 1) * (b.2 - a.2) := by linarith
        calc
          t * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1))
            = (b.1 - a.1) * (t * (c.2 - a.2)) - (b.2 - a.2) * (t * (c.1 - a.1)) := by ring
          _ = 0 := by rw [hx, hy]; ring
      exact hDet ((mul_eq_zero.mp hD0).resolve_left (ne_of_gt ht0))
    constructor
    · by_contra hne
      obtain ⟨cr, hopt⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨_, _, _, _, _, hs0, hs1, ht0, ht1, hptU, hptO⟩ :=
        unpack_edge_opt polys₂ i.val m i.val (m + 1) cr hopt
      rw [hP₂_m, hP₂_m1_mod] at hptU
      rw [hP₂_m1, hP₂_m2_mod] at hptO
      exact no_inter cr.sU cr.sO hs0 hs1 ht0 ht1 (hptU.symm.trans hptO)
    · by_contra hne
      obtain ⟨cr, hopt⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨_, _, _, _, _, hs0, hs1, ht0, ht1, hptU, hptO⟩ :=
        unpack_edge_opt polys₂ i.val (m + 1) i.val m cr hopt
      rw [hP₂_m1, hP₂_m2_mod] at hptU
      rw [hP₂_m, hP₂_m1_mod] at hptO
      exact no_inter cr.sO cr.sU ht0 ht1 hs0 hs1 (hptO.symm.trans hptU)

  have opp_decide_of_mul_neg : ∀ d₁ d₂ : ℝ, d₁ * d₂ < 0 →
      @decide (0 < d₁) (Classical.propDecidable _) =
        !(@decide (0 < d₂) (Classical.propDecidable _)) := by
    intro d₁ d₂ hneg
    by_cases hd₁ : 0 < d₁
    · have hd₂ : ¬ (0 < d₂) := by intro h2; nlinarith
      rw [@decide_eq_true _ (Classical.propDecidable _) hd₁,
          @decide_eq_false _ (Classical.propDecidable _) hd₂]; rfl
    · have hd₂ : 0 < d₂ := by
        by_contra h2
        have := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hd₁) (not_lt.mp h2)
        linarith
      rw [@decide_eq_false _ (Classical.propDecidable _) hd₁,
          @decide_eq_true _ (Classical.propDecidable _) hd₂]; rfl

  
  have hLocalPair : ∃ (triUnder : Bool) (cr_ab cr_bc : RawPolyCrossing),
      cr_ab ∈ rawPolyCrossings polys₂ ∧
      cr_bc ∈ rawPolyCrossings polys₂ ∧
      cr_ab.pt ∈ T2D ∧
      cr_bc.pt ∈ T2D ∧
      cr_ab.isPos = !cr_bc.isPos ∧
      (∀ cr₂ ∈ rawPolyCrossings polys₂, cr₂.pt ∈ T2D → cr₂ = cr_ab ∨ cr₂ = cr_bc) ∧
      (if triUnder then
         cr_ab.cU = i.val ∧ cr_ab.kU = m ∧ cr_ab.sU = t_ab ∧
         cr_ab.cO = c₀ ∧ cr_ab.kO = k₀' ∧ cr_ab.sO = s_ab ∧
         cr_bc.cU = i.val ∧ cr_bc.kU = m + 1 ∧ cr_bc.sU = t_bc ∧
         cr_bc.cO = c₀ ∧ cr_bc.kO = k₀' ∧ cr_bc.sO = s_bc
       else
         cr_ab.cU = c₀ ∧ cr_ab.kU = k₀' ∧ cr_ab.sU = s_ab ∧
         cr_ab.cO = i.val ∧ cr_ab.kO = m ∧ cr_ab.sO = t_ab ∧
         cr_bc.cU = c₀ ∧ cr_bc.kU = k₀' ∧ cr_bc.sU = s_bc ∧
         cr_bc.cO = i.val ∧ cr_bc.kO = m + 1 ∧ cr_bc.sO = t_bc) := by
    rcases hg_same_sign with ⟨hgab_pos, hgbc_pos⟩ | ⟨hgab_neg, hgbc_neg⟩
    · 
      have hzab : (1 - t_ab) * projZ A + t_ab * projZ B <
          (1 - s_ab) * projZ Q₀ + s_ab * projZ Q₁ := by linarith [hgab_val]
      have hzbc : (1 - t_bc) * projZ B + t_bc * projZ C <
          (1 - s_bc) * projZ Q₀ + s_bc * projZ Q₁ := by linarith [hgbc_val]
      obtain ⟨hnone_ab_rev, cr_ab, hopt_ab, hab_fields⟩ :=
        eval_edge_opt polys₂ i.val m c₀ k₀' t_ab s_ab
          (by rw [hP₂_m, hP₂_m1_mod, hQ₀_2, hQ₁_2]; exact hdet_ab_ne)
          ht_ab0 ht_ab1 hs_ab_pos hs_ab_lt1
          (by rw [hP₂_m, hP₂_m1_mod, hQ₀_2, hQ₁_2]; exact hq_ab_eq'.symm)
          (by rw [hP₂_m, hP₂_m1_mod, hQ₀_2, hQ₁_2]; exact hzab)
      obtain ⟨hnone_bc_rev, cr_bc, hopt_bc, hbc_fields⟩ :=
        eval_edge_opt polys₂ i.val (m + 1) c₀ k₀' t_bc s_bc
          (by rw [hP₂_m1, hP₂_m2_mod, hQ₀_2, hQ₁_2]; exact hdet_bc_ne)
          ht_bc0 ht_bc1 hs_bc_pos hs_bc_lt1
          (by rw [hP₂_m1, hP₂_m2_mod, hQ₀_2, hQ₁_2]; exact hq_bc_eq'.symm)
          (by rw [hP₂_m1, hP₂_m2_mod, hQ₀_2, hQ₁_2]; exact hzbc)
      rcases hab_fields with ⟨hab_cU, hab_kU, hab_sU, hab_cO, hab_kO, hab_sO, hab_pt, hab_pos⟩
      rcases hbc_fields with ⟨hbc_cU, hbc_kU, hbc_sU, hbc_cO, hbc_kO, hbc_sO, hbc_pt, hbc_pos⟩
      rw [hP₂_m, hP₂_m1_mod] at hab_pt
      rw [hP₂_m, hP₂_m1_mod, hQ₀_2, hQ₁_2] at hab_pos
      rw [hP₂_m1, hP₂_m2_mod] at hbc_pt
      rw [hP₂_m1, hP₂_m2_mod, hQ₀_2, hQ₁_2] at hbc_pos
      have hab_mem : cr_ab ∈ rawPolyCrossings polys₂ :=
        hCat₂.2.2.1 i.val hi_lt₂ m hm_lt_P₂ c₀ hc₀_lt₂ k₀' hk₀'_lt₂ cr_ab hopt_ab
      have hbc_mem : cr_bc ∈ rawPolyCrossings polys₂ :=
        hCat₂.2.2.1 i.val hi_lt₂ (m + 1) hm1_lt_P₂ c₀ hc₀_lt₂ k₀' hk₀'_lt₂ cr_bc hopt_bc
      have hab_T2D : cr_ab.pt ∈ T2D := by
        rw [hab_pt]; change (1 - t_ab) • a + t_ab • b ∈ T2D; rw [← hq_ab_eq']; exact hq_ab_T2D
      have hbc_T2D : cr_bc.pt ∈ T2D := by
        rw [hbc_pt]; change (1 - t_bc) • b + t_bc • c ∈ T2D; rw [← hq_bc_eq']; exact hq_bc_T2D
      have hisPos_opp : cr_ab.isPos = !cr_bc.isPos := by
        rw [hab_pos, hbc_pos]
        apply opp_decide_of_mul_neg
        have hswap : det2D (p₁ - p₀) (b - a) * det2D (p₁ - p₀) (c - b) =
            det2D (b - a) (p₁ - p₀) * det2D (c - b) (p₁ - p₀) := by
          dsimp [det2D]; ring
        change det2D (p₁ - p₀) (b - a) * det2D (p₁ - p₀) (c - b) < 0
        rw [hswap]; exact hdet_prod_neg
      refine ⟨true, cr_ab, cr_bc, hab_mem, hbc_mem, hab_T2D, hbc_T2D, hisPos_opp, ?_, ?_⟩
      · intro cr₂ hmem₂ hpt₂
        obtain ⟨hcU, hkU, hcO, hkO, _, _, _, _, _, hopt₂⟩ := hCat₂.2.1 cr₂ hmem₂
        obtain ⟨hne_pair, _, _, _, _, hsU0, hsU1, hsO0, hsO1, hptU, hptO⟩ :=
          unpack_edge_opt polys₂ cr₂.cU cr₂.kU cr₂.cO cr₂.kO cr₂ hopt₂
        have hU := hEdge2_hit cr₂.cU hcU cr₂.kU hkU cr₂.sU hsU0 hsU1 (hptU ▸ hpt₂)
        have hO := hEdge2_hit cr₂.cO hcO cr₂.kO hkO cr₂.sO hsO0 hsO1 (hptO ▸ hpt₂)
        rcases hU with hU | hU | hU <;> rcases hO with hO | hO | hO
        · exact False.elim (hne_pair (hU.trans hO.symm))
        · rcases Prod.mk.inj hU with ⟨hU1, hU2⟩; rcases Prod.mk.inj hO with ⟨hO1, hO2⟩
          rw [hU1, hU2, hO1, hO2, hAB_BC_none.1] at hopt₂; simp at hopt₂
        · rcases Prod.mk.inj hU with ⟨hU1, hU2⟩; rcases Prod.mk.inj hO with ⟨hO1, hO2⟩
          rw [hU1, hU2, hO1, hO2, hopt_ab] at hopt₂
          exact Or.inl (Option.some.inj hopt₂).symm
        · rcases Prod.mk.inj hU with ⟨hU1, hU2⟩; rcases Prod.mk.inj hO with ⟨hO1, hO2⟩
          rw [hU1, hU2, hO1, hO2, hAB_BC_none.2] at hopt₂; simp at hopt₂
        · exact False.elim (hne_pair (hU.trans hO.symm))
        · rcases Prod.mk.inj hU with ⟨hU1, hU2⟩; rcases Prod.mk.inj hO with ⟨hO1, hO2⟩
          rw [hU1, hU2, hO1, hO2, hopt_bc] at hopt₂
          exact Or.inr (Option.some.inj hopt₂).symm
        · rcases Prod.mk.inj hU with ⟨hU1, hU2⟩; rcases Prod.mk.inj hO with ⟨hO1, hO2⟩
          rw [hU1, hU2, hO1, hO2, hnone_ab_rev] at hopt₂; simp at hopt₂
        · rcases Prod.mk.inj hU with ⟨hU1, hU2⟩; rcases Prod.mk.inj hO with ⟨hO1, hO2⟩
          rw [hU1, hU2, hO1, hO2, hnone_bc_rev] at hopt₂; simp at hopt₂
        · exact False.elim (hne_pair (hU.trans hO.symm))
      · exact ⟨hab_cU, hab_kU, hab_sU, hab_cO, hab_kO, hab_sO,
               hbc_cU, hbc_kU, hbc_sU, hbc_cO, hbc_kO, hbc_sO⟩
    · 
      have hzab : (1 - s_ab) * projZ Q₀ + s_ab * projZ Q₁ <
          (1 - t_ab) * projZ A + t_ab * projZ B := by linarith [hgab_val]
      have hzbc : (1 - s_bc) * projZ Q₀ + s_bc * projZ Q₁ <
          (1 - t_bc) * projZ B + t_bc * projZ C := by linarith [hgbc_val]
      have hdet_ab_rev : det2D (p₁ - p₀) (b - a) ≠ 0 := by
        intro h0; apply hdet_ab_ne; dsimp [det2D] at h0 ⊢; linarith
      have hdet_bc_rev : det2D (p₁ - p₀) (c - b) ≠ 0 := by
        intro h0; apply hdet_bc_ne; dsimp [det2D] at h0 ⊢; linarith
      obtain ⟨hnone_ab_rev, cr_ab, hopt_ab, hab_fields⟩ :=
        eval_edge_opt polys₂ c₀ k₀' i.val m s_ab t_ab
          (by rw [hP₂_m, hP₂_m1_mod, hQ₀_2, hQ₁_2]; exact hdet_ab_rev)
          hs_ab_pos hs_ab_lt1 ht_ab0 ht_ab1
          (by rw [hP₂_m, hP₂_m1_mod, hQ₀_2, hQ₁_2]; exact hq_ab_eq')
          (by rw [hP₂_m, hP₂_m1_mod, hQ₀_2, hQ₁_2]; exact hzab)
      obtain ⟨hnone_bc_rev, cr_bc, hopt_bc, hbc_fields⟩ :=
        eval_edge_opt polys₂ c₀ k₀' i.val (m + 1) s_bc t_bc
          (by rw [hP₂_m1, hP₂_m2_mod, hQ₀_2, hQ₁_2]; exact hdet_bc_rev)
          hs_bc_pos hs_bc_lt1 ht_bc0 ht_bc1
          (by rw [hP₂_m1, hP₂_m2_mod, hQ₀_2, hQ₁_2]; exact hq_bc_eq')
          (by rw [hP₂_m1, hP₂_m2_mod, hQ₀_2, hQ₁_2]; exact hzbc)
      rcases hab_fields with ⟨hab_cU, hab_kU, hab_sU, hab_cO, hab_kO, hab_sO, hab_pt, hab_pos⟩
      rcases hbc_fields with ⟨hbc_cU, hbc_kU, hbc_sU, hbc_cO, hbc_kO, hbc_sO, hbc_pt, hbc_pos⟩
      rw [hQ₀_2, hQ₁_2] at hab_pt
      rw [hP₂_m, hP₂_m1_mod, hQ₀_2, hQ₁_2] at hab_pos
      rw [hQ₀_2, hQ₁_2] at hbc_pt
      rw [hP₂_m1, hP₂_m2_mod, hQ₀_2, hQ₁_2] at hbc_pos
      have hab_mem : cr_ab ∈ rawPolyCrossings polys₂ :=
        hCat₂.2.2.1 c₀ hc₀_lt₂ k₀' hk₀'_lt₂ i.val hi_lt₂ m hm_lt_P₂ cr_ab hopt_ab
      have hbc_mem : cr_bc ∈ rawPolyCrossings polys₂ :=
        hCat₂.2.2.1 c₀ hc₀_lt₂ k₀' hk₀'_lt₂ i.val hi_lt₂ (m + 1) hm1_lt_P₂ cr_bc hopt_bc
      have hab_T2D : cr_ab.pt ∈ T2D := by
        rw [hab_pt]; exact hq_ab_T2D
      have hbc_T2D : cr_bc.pt ∈ T2D := by
        rw [hbc_pt]; exact hq_bc_T2D
      have hisPos_opp : cr_ab.isPos = !cr_bc.isPos := by
        rw [hab_pos, hbc_pos]
        exact opp_decide_of_mul_neg _ _ hdet_prod_neg
      refine ⟨false, cr_ab, cr_bc, hab_mem, hbc_mem, hab_T2D, hbc_T2D, hisPos_opp, ?_, ?_⟩
      · intro cr₂ hmem₂ hpt₂
        obtain ⟨hcU, hkU, hcO, hkO, _, _, _, _, _, hopt₂⟩ := hCat₂.2.1 cr₂ hmem₂
        obtain ⟨hne_pair, _, _, _, _, hsU0, hsU1, hsO0, hsO1, hptU, hptO⟩ :=
          unpack_edge_opt polys₂ cr₂.cU cr₂.kU cr₂.cO cr₂.kO cr₂ hopt₂
        have hU := hEdge2_hit cr₂.cU hcU cr₂.kU hkU cr₂.sU hsU0 hsU1 (hptU ▸ hpt₂)
        have hO := hEdge2_hit cr₂.cO hcO cr₂.kO hkO cr₂.sO hsO0 hsO1 (hptO ▸ hpt₂)
        rcases hU with hU | hU | hU <;> rcases hO with hO | hO | hO
        · exact False.elim (hne_pair (hU.trans hO.symm))
        · rcases Prod.mk.inj hU with ⟨hU1, hU2⟩; rcases Prod.mk.inj hO with ⟨hO1, hO2⟩
          rw [hU1, hU2, hO1, hO2, hAB_BC_none.1] at hopt₂; simp at hopt₂
        · rcases Prod.mk.inj hU with ⟨hU1, hU2⟩; rcases Prod.mk.inj hO with ⟨hO1, hO2⟩
          rw [hU1, hU2, hO1, hO2, hnone_ab_rev] at hopt₂; simp at hopt₂
        · rcases Prod.mk.inj hU with ⟨hU1, hU2⟩; rcases Prod.mk.inj hO with ⟨hO1, hO2⟩
          rw [hU1, hU2, hO1, hO2, hAB_BC_none.2] at hopt₂; simp at hopt₂
        · exact False.elim (hne_pair (hU.trans hO.symm))
        · rcases Prod.mk.inj hU with ⟨hU1, hU2⟩; rcases Prod.mk.inj hO with ⟨hO1, hO2⟩
          rw [hU1, hU2, hO1, hO2, hnone_bc_rev] at hopt₂; simp at hopt₂
        · rcases Prod.mk.inj hU with ⟨hU1, hU2⟩; rcases Prod.mk.inj hO with ⟨hO1, hO2⟩
          rw [hU1, hU2, hO1, hO2, hopt_ab] at hopt₂
          exact Or.inl (Option.some.inj hopt₂).symm
        · rcases Prod.mk.inj hU with ⟨hU1, hU2⟩; rcases Prod.mk.inj hO with ⟨hO1, hO2⟩
          rw [hU1, hU2, hO1, hO2, hopt_bc] at hopt₂
          exact Or.inr (Option.some.inj hopt₂).symm
        · exact False.elim (hne_pair (hU.trans hO.symm))
      · exact ⟨hab_cU, hab_kU, hab_sU, hab_cO, hab_kO, hab_sO,
               hbc_cU, hbc_kU, hbc_sU, hbc_cO, hbc_kO, hbc_sO⟩

  obtain ⟨triUnder, cr_ab, cr_bc, hab_mem, hbc_mem, hab_T2D, hbc_T2D,
    hisPos_opp, hLoc_exh, hLoc_fields⟩ := hLocalPair

  
  
  
  have bool_cases : ∀ b : Bool, b = false ∨ b = true := fun b => by cases b <;> simp

  let crs₁ : List RawPolyCrossing := rawPolyCrossings polys₁
  let n : ℕ := crs₁.length
  let crs₂ : List RawPolyCrossing := rawPolyCrossings polys₂

  have hlen1_pos : 1 ≤ polys₁.length := by have := i.isLt; omega
  refine ⟨hlen1_pos, hlen_sync.symm, hCat₁, hCat₂, hFreeGerm, ?_⟩

  let shiftCr : RawPolyCrossing → RawPolyCrossing := fun cr =>
    { cr with kU := shiftTriEdge i.val m cr.cU cr.kU,
              kO := shiftTriEdge i.val m cr.cO cr.kO }
  let cr_pos : RawPolyCrossing := if cr_ab.isPos then cr_ab else cr_bc
  let cr_neg : RawPolyCrossing := if cr_ab.isPos then cr_bc else cr_ab

  have hcr_pos_isPos : cr_pos.isPos = true := by
    dsimp [cr_pos]
    rcases bool_cases cr_ab.isPos with h1 | h1
    · have h2 := hisPos_opp; rw [h1] at h2
      rcases bool_cases cr_bc.isPos with hbc | hbc
      · rw [hbc] at h2; cases h2
      · simp [h1, hbc]
    · simp [h1]
  have hcr_neg_isPos : cr_neg.isPos = false := by
    dsimp [cr_neg]
    rcases bool_cases cr_ab.isPos with h1 | h1
    · simp [h1]
    · have h2 := hisPos_opp; rw [h1] at h2
      rcases bool_cases cr_bc.isPos with hbc | hbc
      · simp [h1, hbc]
      · rw [hbc] at h2; cases h2
  have hcr_pos_ne_neg : cr_pos ≠ cr_neg := by
    intro heq
    have := congrArg RawPolyCrossing.isPos heq
    rw [hcr_pos_isPos, hcr_neg_isPos] at this
    simp at this
  have hcr_pos_mem : cr_pos ∈ crs₂ := by
    dsimp [cr_pos]; split_ifs <;> assumption
  have hcr_neg_mem : cr_neg ∈ crs₂ := by
    dsimp [cr_neg]; split_ifs <;> assumption
  have hcr_pos_T2D : cr_pos.pt ∈ T2D := by
    dsimp [cr_pos]; split_ifs <;> assumption
  have hcr_neg_T2D : cr_neg.pt ∈ T2D := by
    dsimp [cr_neg]; split_ifs <;> assumption

  have shiftTriEdge_inj : ∀ c k₁ k₂ : ℕ,
      (c, k₁) ≠ (i.val, m) → (c, k₂) ≠ (i.val, m) →
      shiftTriEdge i.val m c k₁ = shiftTriEdge i.val m c k₂ → k₁ = k₂ := by
    intro c k₁ k₂ hne1 hne2 heq
    dsimp [shiftTriEdge] at heq
    split_ifs at heq with h1 h2 h2
    · omega
    · exfalso
      rcases h1 with ⟨rfl, hmk₁⟩
      have hk₂_le : k₂ ≤ m := by
        by_contra hgt; exact h2 ⟨rfl, by omega⟩
      have hk₂_ne : k₂ ≠ m := fun h => hne2 (Prod.ext rfl h)
      omega
    · exfalso
      rcases h2 with ⟨rfl, hmk₂⟩
      have hk₁_le : k₁ ≤ m := by
        by_contra hgt; exact h1 ⟨rfl, by omega⟩
      have hk₁_ne : k₁ ≠ m := fun h => hne1 (Prod.ext rfl h)
      omega
    · exact heq

  let modelCrs₂ : List RawPolyCrossing := crs₁.map shiftCr ++ [cr_pos, cr_neg]
  have hmap_nodup : (crs₁.map shiftCr).Nodup := by
    rw [List.nodup_map_iff_inj_on hCat₁.1]
    intro x hx y hy heq
    obtain ⟨hxU, hxO, _, _⟩ := hExtFwd x hx (hCrs1_no_T2D x hx)
    obtain ⟨hyU, hyO, _, _⟩ := hExtFwd y hy (hCrs1_no_T2D y hy)
    cases x; cases y
    dsimp [shiftCr] at heq hxU hxO hyU hyO
    injection heq with hcU hkU hsU hcO hkO hsO hpt hdu hdo his
    subst hcU hsU hcO hsO hpt hdu hdo his
    have hkU_eq := shiftTriEdge_inj _ _ _ hxU hyU hkU
    have hkO_eq := shiftTriEdge_inj _ _ _ hxO hyO hkO
    subst hkU_eq hkO_eq
    rfl

  have hmodel_nodup : modelCrs₂.Nodup := by
    rw [List.nodup_append]
    refine ⟨hmap_nodup, ?_, ?_⟩
    · simp [hcr_pos_ne_neg]
    · intro z hz w hw heq
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      have hx_out : (shiftCr x).pt ∉ T2D := hCrs1_no_T2D x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | hw
      · rw [heq, hw] at hx_out; exact hx_out hcr_pos_T2D
      · rw [heq, hw] at hx_out; exact hx_out hcr_neg_T2D

  have hmodel_mem_iff : ∀ z : RawPolyCrossing, z ∈ modelCrs₂ ↔ z ∈ crs₂ := by
    intro z
    constructor
    · intro hz
      rw [List.mem_append] at hz
      rcases hz with hz | hz
      · rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        exact (hExtFwd x hx (hCrs1_no_T2D x hx)).2.2.1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hcr_pos_mem
        · exact hcr_neg_mem
    · intro hz
      by_cases hpt : z.pt ∈ T2D
      · rcases hLoc_exh z hz hpt with hz_eq | hz_eq
        · rw [hz_eq, List.mem_append]; right
          dsimp [cr_pos, cr_neg]
          rcases bool_cases cr_ab.isPos with hp | hp <;> simp [hp]
        · rw [hz_eq, List.mem_append]; right
          dsimp [cr_pos, cr_neg]
          rcases bool_cases cr_ab.isPos with hp | hp <;> simp [hp]
      · obtain ⟨x, hx, _, rfl⟩ := hExtBwd z hz hpt
        rw [List.mem_append]; left
        exact List.mem_map_of_mem hx

  have hPerm_crs : modelCrs₂.Perm crs₂ :=
    (List.perm_ext_iff_of_nodup hmodel_nodup hCat₂.1).mpr hmodel_mem_iff
  have hmodel_len : modelCrs₂.length = n + 2 := by
    simp [modelCrs₂, n]
  have h_cr : crs₂.length = n + 2 := by
    rw [← hPerm_crs.length_eq, hmodel_len]

  have h_ex_idx : ∀ j : Fin crs₂.length,
      ∃ k : Fin crs₂.length,
        crs₂[k.val]'k.isLt = modelCrs₂[j.val]'(by rw [hmodel_len, ← h_cr]; exact j.isLt) := by
    intro j
    have hj_lt : j.val < modelCrs₂.length := by rw [hmodel_len, ← h_cr]; exact j.isLt
    have hmem : modelCrs₂[j.val]'hj_lt ∈ crs₂ :=
      (hmodel_mem_iff _).mp (List.getElem_mem hj_lt)
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨k, hk⟩, heq⟩

  let f_cr : Fin crs₂.length → Fin crs₂.length := fun j => Classical.choose (h_ex_idx j)
  have hf_cr_spec : ∀ j : Fin crs₂.length,
      crs₂[(f_cr j).val]'(f_cr j).isLt =
        modelCrs₂[j.val]'(by rw [hmodel_len, ← h_cr]; exact j.isLt) :=
    fun j => Classical.choose_spec (h_ex_idx j)
  have hf_cr_inj : Function.Injective f_cr := by
    intro j₁ j₂ heq
    have h1 := hf_cr_spec j₁
    have h2 := hf_cr_spec j₂
    rw [heq] at h1
    have hm_eq := h1.symm.trans h2
    have hj_val : j₁.val = j₂.val := (hmodel_nodup.getElem_inj_iff).mp hm_eq
    exact Fin.ext hj_val
  have hf_cr_surj : Function.Surjective f_cr := by
    intro k
    have hmem_m : crs₂[k.val]'k.isLt ∈ modelCrs₂ :=
      (hmodel_mem_iff _).mpr (List.getElem_mem k.isLt)
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem_m
    let j_fin : Fin crs₂.length := ⟨j, by rw [h_cr]; rw [hmodel_len] at hj; exact hj⟩
    have hspec := hf_cr_spec j_fin
    have hcrs_eq : crs₂[(f_cr j_fin).val]'(f_cr j_fin).isLt = crs₂[k.val]'k.isLt :=
      hspec.trans heq
    have hk_val : (f_cr j_fin).val = k.val := (hCat₂.1.getElem_inj_iff).mp hcrs_eq
    exact ⟨j_fin, Fin.ext hk_val⟩
  let σ_cr : Equiv.Perm (Fin crs₂.length) :=
    Equiv.ofBijective f_cr ⟨hf_cr_inj, hf_cr_surj⟩
  have hσ_spec : ∀ j : Fin crs₂.length,
      crs₂[(σ_cr j).val]'(σ_cr j).isLt =
        modelCrs₂[j.val]'(by rw [hmodel_len, ← h_cr]; exact j.isLt) := hf_cr_spec

  let cU : ℕ := if triUnder then i.val else c₀
  let cO : ℕ := if triUnder then c₀ else i.val
  let triPosFirst : Bool := cr_ab.isPos
  let chordPosFirst : Bool := (cr_ab.isPos == @decide (s_ab < s_bc) (Classical.propDecidable _))
  let uPosFirst : Bool := if triUnder then triPosFirst else chordPosFirst
  let oPosFirst : Bool := if triUnder then chordPosFirst else triPosFirst

  have hcO_lt : cO < polys₁.length := by
    dsimp [cO]; split_ifs; exact hc₀_lt₁; exact i.isLt
  have hcU_lt : cU < polys₁.length := by
    dsimp [cU]; split_ifs; exact i.isLt; exact hc₀_lt₁

  have hab_cU : cr_ab.cU = cU := by
    dsimp [cU]
    rcases bool_cases triUnder with htu | htu <;>
      (have hf := hLoc_fields; simp only [htu, Bool.false_eq_true, ↓reduceIte] at hf ⊢; exact hf.1)
  have hab_cO : cr_ab.cO = cO := by
    dsimp [cO]
    rcases bool_cases triUnder with htu | htu <;>
      (have hf := hLoc_fields; simp only [htu, Bool.false_eq_true, ↓reduceIte] at hf ⊢; exact hf.2.2.2.1)
  have hbc_cU : cr_bc.cU = cU := by
    dsimp [cU]
    rcases bool_cases triUnder with htu | htu <;>
      (have hf := hLoc_fields; simp only [htu, Bool.false_eq_true, ↓reduceIte] at hf ⊢; exact hf.2.2.2.2.2.2.1)
  have hbc_cO : cr_bc.cO = cO := by
    dsimp [cO]
    rcases bool_cases triUnder with htu | htu <;>
      (have hf := hLoc_fields; simp only [htu, Bool.false_eq_true, ↓reduceIte] at hf ⊢; exact hf.2.2.2.2.2.2.2.2.2.1)

  have hcr_pos_cU : cr_pos.cU = cU := by
    dsimp [cr_pos]; split_ifs; exact hab_cU; exact hbc_cU
  have hcr_pos_cO : cr_pos.cO = cO := by
    dsimp [cr_pos]; split_ifs; exact hab_cO; exact hbc_cO
  have hcr_neg_cU : cr_neg.cU = cU := by
    dsimp [cr_neg]; split_ifs; exact hbc_cU; exact hab_cU
  have hcr_neg_cO : cr_neg.cO = cO := by
    dsimp [cr_neg]; split_ifs; exact hbc_cO; exact hab_cO

  have hmodel_ext : ∀ r : Fin n,
      modelCrs₂[r.val]'(by rw [hmodel_len]; omega) = shiftCr (crs₁[r.val]'r.isLt) := by
    intro r
    have hr_map : r.val < (crs₁.map shiftCr).length := by simp [n, r.isLt]
    rw [List.getElem_append_left hr_map, List.getElem_map]
  have hmodel_pos : modelCrs₂[n]'(by rw [hmodel_len]; omega) = cr_pos := by
    have hlen_map : (crs₁.map shiftCr).length = n := by simp [n]
    rw [List.getElem_append_right (by omega)]
    simp [hlen_map]
  have hmodel_neg : modelCrs₂[n + 1]'(by rw [hmodel_len]; omega) = cr_neg := by
    have hlen_map : (crs₁.map shiftCr).length = n := by simp [n]
    rw [List.getElem_append_right (by omega)]
    simp [hlen_map]

  have hr_lt_crs₂ : ∀ r : Fin n, r.val < crs₂.length := fun r => by
    have hr : r.val < n := r.isLt
    omega

  refine ⟨h_cr, σ_cr, cO, cU, oPosFirst, uPosFirst, hcO_lt, hcU_lt, ?_, ?_, ?_, ?_⟩
  · 
    intro r
    change (crs₂[(σ_cr ⟨r.val, hr_lt_crs₂ r⟩).val]'(σ_cr ⟨r.val, hr_lt_crs₂ r⟩).isLt).isPos =
        (crs₁[r.val]'r.isLt).isPos ∧
      (crs₂[(σ_cr ⟨r.val, hr_lt_crs₂ r⟩).val]'(σ_cr ⟨r.val, hr_lt_crs₂ r⟩).isLt).cU =
        (crs₁[r.val]'r.isLt).cU ∧
      (crs₂[(σ_cr ⟨r.val, hr_lt_crs₂ r⟩).val]'(σ_cr ⟨r.val, hr_lt_crs₂ r⟩).isLt).cO =
        (crs₁[r.val]'r.isLt).cO ∧
      CrossingCornerBlock polys₂
          (crs₂[(σ_cr ⟨r.val, hr_lt_crs₂ r⟩).val]'(σ_cr ⟨r.val, hr_lt_crs₂ r⟩).isLt) =
        CrossingCornerBlock polys₁ (crs₁[r.val]'r.isLt)
    have hcr_eq : crs₂[(σ_cr ⟨r.val, hr_lt_crs₂ r⟩).val]'(σ_cr ⟨r.val, hr_lt_crs₂ r⟩).isLt =
        shiftCr (crs₁[r.val]'r.isLt) := by
      rw [hσ_spec ⟨r.val, hr_lt_crs₂ r⟩, hmodel_ext r]
    rw [hcr_eq]
    have hmem_r : crs₁[r.val]'r.isLt ∈ crs₁ := List.getElem_mem r.isLt
    have hcb := (hExtFwd _ hmem_r (hCrs1_no_T2D _ hmem_r)).2.2.2
    exact ⟨rfl, rfl, rfl, hcb⟩
  · 
    have hn_lt_crs₂ : n < crs₂.length := by omega
    change (crs₂[(σ_cr ⟨n, hn_lt_crs₂⟩).val]'(σ_cr ⟨n, hn_lt_crs₂⟩).isLt).isPos = true ∧
      (crs₂[(σ_cr ⟨n, hn_lt_crs₂⟩).val]'(σ_cr ⟨n, hn_lt_crs₂⟩).isLt).cU = cU ∧
      (crs₂[(σ_cr ⟨n, hn_lt_crs₂⟩).val]'(σ_cr ⟨n, hn_lt_crs₂⟩).isLt).cO = cO
    have hcr_eq : crs₂[(σ_cr ⟨n, hn_lt_crs₂⟩).val]'(σ_cr ⟨n, hn_lt_crs₂⟩).isLt = cr_pos := by
      rw [hσ_spec ⟨n, hn_lt_crs₂⟩, hmodel_pos]
    rw [hcr_eq]
    exact ⟨hcr_pos_isPos, hcr_pos_cU, hcr_pos_cO⟩
  · 
    have hn1_lt_crs₂ : n + 1 < crs₂.length := by omega
    change (crs₂[(σ_cr ⟨n + 1, hn1_lt_crs₂⟩).val]'(σ_cr ⟨n + 1, hn1_lt_crs₂⟩).isLt).isPos = false ∧
      (crs₂[(σ_cr ⟨n + 1, hn1_lt_crs₂⟩).val]'(σ_cr ⟨n + 1, hn1_lt_crs₂⟩).isLt).cU = cU ∧
      (crs₂[(σ_cr ⟨n + 1, hn1_lt_crs₂⟩).val]'(σ_cr ⟨n + 1, hn1_lt_crs₂⟩).isLt).cO = cO
    have hcr_eq : crs₂[(σ_cr ⟨n + 1, hn1_lt_crs₂⟩).val]'(σ_cr ⟨n + 1, hn1_lt_crs₂⟩).isLt = cr_neg := by
      rw [hσ_spec ⟨n + 1, hn1_lt_crs₂⟩, hmodel_neg]
    rw [hcr_eq]
    exact ⟨hcr_neg_isPos, hcr_neg_cU, hcr_neg_cO⟩
  · 
    let idx_pos : Fin crs₂.length := σ_cr ⟨n, by omega⟩
    let idx_neg : Fin crs₂.length := σ_cr ⟨n + 1, by omega⟩
    let rMap : ℕ → ℕ := fun r =>
      if hr : r < crs₂.length then (σ_cr.symm ⟨r, hr⟩).val else r
    let rFwd : ℕ → ℕ := fun r =>
      if hr : r < n then (σ_cr ⟨r, by omega⟩).val else r
    let shiftParam : ℕ → ℝ → ℝ := fun c t =>
      if @decide (c = i.val ∧ (m : ℝ) < t) (Classical.propDecidable _) then t + 1 else t
    let shiftExtEv : ℕ → (ℝ × ℕ × ℕ × ℕ) → (ℝ × ℕ × ℕ × ℕ) := fun c ev =>
      (shiftParam c ev.1, rFwd ev.2.1, ev.2.2.1, ev.2.2.2)
    let emitEv : ℕ → ℕ → RawPolyCrossing → List (ℝ × ℕ × ℕ × ℕ) := fun c r cr =>
      (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
      (if cr.cO == c then
        [((cr.kO : ℝ) + cr.sO, r,
          if cr.isPos then 3 else 1,
          if cr.isPos then 1 else 3)]
       else [])
    let ports_s : ℕ → List (ℕ × ℕ) := fun c =>
      (compCrossingEvents crs₁ c).map (r2EventPortPair id)
    let ports_b : ℕ → List (ℕ × ℕ) := fun c =>
      (compCrossingEvents crs₂ c).map (r2EventPortPair rMap)
    let pO := bigonPortO n oPosFirst
    let pU := bigonPortU n uPosFirst
    let passO : List (ℕ × ℕ) := [(pO.1, pO.2.1), (pO.2.2.1, pO.2.2.2)]
    let passU : List (ℕ × ℕ) := [(pU.1, pU.2.1), (pU.2.2.1, pU.2.2.2)]

    
    have eq_of_perm_sorted : ∀ {l₁ l₂ : List (ℝ × ℕ × ℕ × ℕ)},
        l₁.Perm l₂ →
        List.Pairwise (fun x y => x.1 < y.1) l₁ →
        List.Pairwise (fun x y => x.1 < y.1) l₂ →
        l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
          intro l₂ hp _ _
          exact (List.perm_nil.mp hp.symm).symm
      | cons x xs ih =>
          intro l₂ hp hs₁ hs₂
          cases l₂ with
          | nil => cases List.Perm.nil_eq hp.symm
          | cons y ys =>
              rcases List.pairwise_cons.mp hs₁ with ⟨hx_lt, hxs_pw⟩
              rcases List.pairwise_cons.mp hs₂ with ⟨hy_lt, hys_pw⟩
              by_cases hxy : x = y
              · subst hxy
                exact congrArg (x :: ·) (ih (List.Perm.cons_inv hp) hxs_pw hys_pw)
              · exfalso
                have hx_mem : x ∈ y :: ys := hp.subset (by simp)
                have hy_mem : y ∈ x :: xs := hp.symm.subset (by simp)
                have hx_in_ys : x ∈ ys := (List.mem_cons.mp hx_mem).resolve_left hxy
                have hy_in_xs : y ∈ xs := (List.mem_cons.mp hy_mem).resolve_left (Ne.symm hxy)
                have h1 := hy_lt x hx_in_ys
                have h2 := hx_lt y hy_in_xs
                linarith

    let ltPred : ℝ → (ℝ × ℕ × ℕ × ℕ) → Bool := fun T e =>
      @decide (e.1 < T) (Classical.propDecidable _)

    have split_sorted : ∀ (xs : List (ℝ × ℕ × ℕ × ℕ)) (T : ℝ),
        List.Pairwise (fun x y => x.1 < y.1) xs →
        xs = xs.filter (ltPred T) ++ xs.filter (fun e => !(ltPred T e)) := by
      intro xs T
      induction xs with
      | nil => intro _; rfl
      | cons x rest ih =>
          intro hpw
          rcases List.pairwise_cons.mp hpw with ⟨hx_lt, hrest⟩
          by_cases hx : ltPred T x = true
          · have hnx : (!(ltPred T x)) = false := by rw [hx]; rfl
            rw [List.filter_cons_of_pos hx, List.filter_cons_of_neg (by simp [hnx]),
                List.cons_append]
            exact congrArg (x :: ·) (ih hrest)
          · have hxF : ltPred T x = false := Bool.eq_false_iff.mpr hx
            have hx_ge : ¬ (x.1 < T) := of_decide_eq_false hxF
            have hrest_nil : rest.filter (ltPred T) = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy
              have hxy := hx_lt y hy
              have hy_ge : ¬ (y.1 < T) := by linarith
              simp [ltPred, @decide_eq_false _ (Classical.propDecidable _) hy_ge]
            have hrest_all : rest.filter (fun e => !(ltPred T e)) = rest := by
              rw [List.filter_eq_self]
              intro y hy
              have hxy := hx_lt y hy
              have hy_ge : ¬ (y.1 < T) := by linarith
              simp [ltPred, @decide_eq_false _ (Classical.propDecidable _) hy_ge]
            rw [List.filter_cons_of_neg hx,
                List.filter_cons_of_pos (by simp [hxF]),
                hrest_nil, hrest_all, List.nil_append]

    have pairwise_glue : ∀ {l₁ l₂ : List (ℝ × ℕ × ℕ × ℕ)},
        List.Pairwise (fun x y => x.1 < y.1) l₁ →
        List.Pairwise (fun x y => x.1 < y.1) l₂ →
        (∀ x ∈ l₁, ∀ y ∈ l₂, x.1 < y.1) →
        List.Pairwise (fun x y => x.1 < y.1) (l₁ ++ l₂) :=
      fun h₁ h₂ hxy => List.pairwise_append.mpr ⟨h₁, h₂, hxy⟩

    have shiftParam_pos : ∀ {c : ℕ} {t : ℝ},
        (c = i.val ∧ (m : ℝ) < t) → shiftParam c t = t + 1 := by
      intro c t h
      dsimp [shiftParam]
      rw [@decide_eq_true _ (Classical.propDecidable _) h]
      rfl

    have shiftParam_neg : ∀ {c : ℕ} {t : ℝ},
        ¬ (c = i.val ∧ (m : ℝ) < t) → shiftParam c t = t := by
      intro c t h
      dsimp [shiftParam]
      rw [@decide_eq_false _ (Classical.propDecidable _) h]
      rfl

    have shiftParam_mono : ∀ (c : ℕ) {t₁ t₂ : ℝ}, t₁ < t₂ → shiftParam c t₁ < shiftParam c t₂ := by
      intro c t₁ t₂ hlt
      by_cases h1 : c = i.val ∧ (m : ℝ) < t₁
      · have h2 : c = i.val ∧ (m : ℝ) < t₂ := ⟨h1.1, lt_trans h1.2 hlt⟩
        rw [shiftParam_pos h1, shiftParam_pos h2]
        linarith
      · rw [shiftParam_neg h1]
        by_cases h2 : c = i.val ∧ (m : ℝ) < t₂
        · rw [shiftParam_pos h2]; linarith
        · rw [shiftParam_neg h2]; exact hlt

    have shiftTriEdge_param_eq : ∀ (c k : ℕ) (s : ℝ),
        0 < s → s < 1 → (c, k) ≠ (i.val, m) →
        ((shiftTriEdge i.val m c k : ℕ) : ℝ) + s = shiftParam c ((k : ℝ) + s) := by
      intro c k s hs0 hs1 hne
      dsimp [shiftTriEdge]
      by_cases hc : c = i.val
      · subst hc
        have hk_ne : k ≠ m := fun h => hne (Prod.ext rfl h)
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · have hnot1 : ¬ (i.val = i.val ∧ m < k) := by omega
          have hk1_le : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
          have hnot2 : ¬ (i.val = i.val ∧ (m : ℝ) < (k : ℝ) + s) := by
            rintro ⟨_, hgt'⟩; linarith
          rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot1 h)), shiftParam_neg hnot2]
        · have hyes1 : i.val = i.val ∧ m < k := ⟨rfl, hgt⟩
          have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_lt hgt)
          have hyes2 : i.val = i.val ∧ (m : ℝ) < (k : ℝ) + s := ⟨rfl, by linarith⟩
          rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hyes1)), shiftParam_pos hyes2]
          push_cast; ring
      · have hnot1 : ¬ (c = i.val ∧ m < k) := fun h => hc h.1
        have hnot2 : ¬ (c = i.val ∧ (m : ℝ) < (k : ℝ) + s) := fun h => hc h.1
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot1 h)), shiftParam_neg hnot2]

    
    have hRange_perm : (List.range crs₂.length).Perm
        ((List.range n).map rFwd ++ [idx_pos.val, idx_neg.val]) := by
      let g_idx : ℕ → ℕ := fun j => if hj : j < crs₂.length then (σ_cr ⟨j, hj⟩).val else j
      have hrhs_eq : (List.range n).map rFwd ++ [idx_pos.val, idx_neg.val] =
          (List.range (n + 2)).map g_idx := by
        rw [List.range_succ, List.range_succ, List.append_assoc, List.map_append]
        congr 1
        · apply List.map_congr_left
          intro r hr
          have hr_lt : r < n := List.mem_range.mp hr
          have hr_lt2 : r < crs₂.length := by omega
          dsimp [rFwd, g_idx]
          rw [dif_pos hr_lt, dif_pos hr_lt2]
        · have hn_lt : n < crs₂.length := by omega
          have hn1_lt : n + 1 < crs₂.length := by omega
          simp [g_idx, idx_pos, idx_neg, dif_pos hn_lt, dif_pos hn1_lt]
      rw [hrhs_eq]
      have hmap_nd : ((List.range (n + 2)).map g_idx).Nodup := by
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ < crs₂.length := by have := List.mem_range.mp hj₁; omega
        have h2 : j₂ < crs₂.length := by have := List.mem_range.mp hj₂; omega
        dsimp [g_idx] at heq
        rw [dif_pos h1, dif_pos h2] at heq
        have hfin := σ_cr.injective (Fin.ext heq)
        exact congrArg Fin.val hfin
      apply (List.perm_ext_iff_of_nodup List.nodup_range hmap_nd).mpr
      intro k
      constructor
      · intro hk
        have hk_lt : k < crs₂.length := List.mem_range.mp hk
        let j := σ_cr.symm ⟨k, hk_lt⟩
        rw [List.mem_map]
        refine ⟨j.val, List.mem_range.mpr (by omega), ?_⟩
        simp only [g_idx, j.isLt, ↓reduceDIte, Fin.eta]
        exact congrArg Fin.val (σ_cr.apply_symm_apply ⟨k, hk_lt⟩)
      · intro hk
        rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩
        have hj_lt : j < crs₂.length := by have := List.mem_range.mp hj; omega
        dsimp [g_idx]
        rw [dif_pos hj_lt]
        exact List.mem_range.mpr (σ_cr ⟨j, hj_lt⟩).isLt

    have hEvs2_perm : ∀ c : ℕ,
        (compCrossingEvents crs₂ c).Perm
          ((compCrossingEvents crs₁ c).map (shiftExtEv c) ++
            emitEv c idx_pos.val cr_pos ++ emitEv c idx_neg.val cr_neg) := by
      intro c
      let F₁ : ℕ → List (ℝ × ℕ × ℕ × ℕ) := fun r =>
        match crs₁[r]? with
        | none => []
        | some cr => emitEv c r cr
      let F₂ : ℕ → List (ℝ × ℕ × ℕ × ℕ) := fun r =>
        match crs₂[r]? with
        | none => []
        | some cr => emitEv c r cr
      have hms2 : (compCrossingEvents crs₂ c).Perm ((List.range crs₂.length).flatMap F₂) :=
        List.mergeSort_perm _ _
      have hms1 : (compCrossingEvents crs₁ c).Perm ((List.range n).flatMap F₁) :=
        List.mergeSort_perm _ _
      have hfm_perm : ((List.range crs₂.length).flatMap F₂).Perm
          (((List.range n).map rFwd ++ [idx_pos.val, idx_neg.val]).flatMap F₂) :=
        List.Perm.flatMap_right F₂ hRange_perm
      have hfm_split : ((List.range n).map rFwd ++ [idx_pos.val, idx_neg.val]).flatMap F₂ =
          ((List.range n).map rFwd).flatMap F₂ ++ F₂ idx_pos.val ++ F₂ idx_neg.val := by
        simp [List.flatMap_append, List.append_assoc]
      have hF₂_pos : F₂ idx_pos.val = emitEv c idx_pos.val cr_pos := by
        dsimp [F₂]
        rw [List.getElem?_eq_getElem idx_pos.isLt]
        have := hσ_spec ⟨n, by omega⟩
        change crs₂[idx_pos.val]'idx_pos.isLt = _ at this
        rw [this, hmodel_pos]
      have hF₂_neg : F₂ idx_neg.val = emitEv c idx_neg.val cr_neg := by
        dsimp [F₂]
        rw [List.getElem?_eq_getElem idx_neg.isLt]
        have := hσ_spec ⟨n + 1, by omega⟩
        change crs₂[idx_neg.val]'idx_neg.isLt = _ at this
        rw [this, hmodel_neg]
      have hmap_fm : ((List.range n).map rFwd).flatMap F₂ =
          ((List.range n).flatMap F₁).map (shiftExtEv c) := by
        rw [List.flatMap_map, List.map_flatMap]
        apply List.flatMap_congr
        intro r hr
        have hr_lt : r < n := List.mem_range.mp hr
        have hr2_lt : rFwd r < crs₂.length := by
          dsimp [rFwd]; rw [dif_pos hr_lt]; exact (σ_cr ⟨r, by omega⟩).isLt
        have hcrs2_get : crs₂[rFwd r]'hr2_lt = shiftCr (crs₁[r]'hr_lt) := by
          dsimp [rFwd]
          have h := hσ_spec ⟨r, by omega⟩
          rw [hmodel_ext ⟨r, hr_lt⟩] at h
          simpa [dif_pos hr_lt] using h
        dsimp [F₁, F₂]
        rw [List.getElem?_eq_getElem hr_lt, List.getElem?_eq_getElem hr2_lt, hcrs2_get]
        set cr₁ := crs₁[r]'hr_lt
        have hmem_r : cr₁ ∈ crs₁ := List.getElem_mem hr_lt
        obtain ⟨_, _, _, _, hsU0, hsU1, hsO0, hsO1, _, _⟩ := hCat₁.2.1 cr₁ hmem_r
        obtain ⟨hneU, hneO, _, _⟩ := hExtFwd cr₁ hmem_r (hCrs1_no_T2D cr₁ hmem_r)
        dsimp [emitEv, shiftCr]
        rw [List.map_append]
        congr 1
        · by_cases hU : (cr₁.cU == c) = true
          · have hcU_eq : cr₁.cU = c := eq_of_beq hU
            subst hcU_eq
            simp only [hU, ↓reduceIte, List.map_cons, List.map_nil, shiftExtEv]
            rw [shiftTriEdge_param_eq cr₁.cU cr₁.kU cr₁.sU hsU0 hsU1 hneU]
          · simp [hU]
        · by_cases hO : (cr₁.cO == c) = true
          · have hcO_eq : cr₁.cO = c := eq_of_beq hO
            subst hcO_eq
            simp only [hO, ↓reduceIte, List.map_cons, List.map_nil, shiftExtEv]
            rw [shiftTriEdge_param_eq cr₁.cO cr₁.kO cr₁.sO hsO0 hsO1 hneO]
          · simp [hO]
      refine hms2.trans (hfm_perm.trans ?_)
      rw [hfm_split, hF₂_pos, hF₂_neg, hmap_fm]
      exact ((hms1.symm.map (shiftExtEv c)).append_right _).append_right _

    
    have hEvs1_props : ∀ (c : ℕ) (ev : ℝ × ℕ × ℕ × ℕ),
        ev ∈ compCrossingEvents crs₁ c →
        ev.2.1 < n ∧
        ∃ k : ℕ, ∃ s : ℝ,
          0 < s ∧ s < 1 ∧
          (c, k) ≠ (i.val, m) ∧
          ((c, k) = (c₀, k₀) → s < s_lo ∨ s_hi < s) ∧
          ev.1 = (k : ℝ) + s := by
      intro c ev hev
      have hmem_raw := (List.mergeSort_perm _ polyEventLe).subset hev
      rw [List.mem_flatMap] at hmem_raw
      rcases hmem_raw with ⟨r, hr_mem, hev_r⟩
      have hr_lt : r < n := List.mem_range.mp hr_mem
      rw [List.getElem?_eq_getElem hr_lt] at hev_r
      set cr₁ := crs₁[r]'hr_lt
      have hmem_cr : cr₁ ∈ crs₁ := List.getElem_mem hr_lt
      obtain ⟨_, _, _, _, hsU0, hsU1, hsO0, hsO1, _, _⟩ := hCat₁.2.1 cr₁ hmem_cr
      obtain ⟨hneU, hneO, _, _⟩ := hExtFwd cr₁ hmem_cr (hCrs1_no_T2D cr₁ hmem_cr)
      obtain ⟨hsepU, hsepO⟩ := hCrs1_chord_sep cr₁ hmem_cr
      rw [List.mem_append] at hev_r
      rcases hev_r with hU | hO
      · by_cases hcU : (cr₁.cU == c) = true
        · simp only [hcU, ↓reduceIte, List.mem_singleton] at hU
          have hc_eq : cr₁.cU = c := eq_of_beq hcU
          subst hU hc_eq
          exact ⟨hr_lt, cr₁.kU, cr₁.sU, hsU0, hsU1, hneU, hsepU, rfl⟩
        · simp [hcU] at hU
      · by_cases hcO : (cr₁.cO == c) = true
        · simp only [hcO, ↓reduceIte, List.mem_singleton] at hO
          have hc_eq : cr₁.cO = c := eq_of_beq hcO
          subst hO hc_eq
          exact ⟨hr_lt, cr₁.kO, cr₁.sO, hsO0, hsO1, hneO, hsepO, rfl⟩
        · simp [hcO] at hO

    have hPort_shift_eq : ∀ (c : ℕ) (xs : List (ℝ × ℕ × ℕ × ℕ)),
        (∀ ev ∈ xs, ev ∈ compCrossingEvents crs₁ c) →
        (xs.map (shiftExtEv c)).map (r2EventPortPair rMap) =
          xs.map (r2EventPortPair id) := by
      intro c xs hsub
      rw [List.map_map]
      apply List.map_congr_left
      intro ev hev
      obtain ⟨hr_lt, _⟩ := hEvs1_props c ev (hsub ev hev)
      dsimp [Function.comp, r2EventPortPair, shiftExtEv, rFwd, rMap]
      rw [dif_pos hr_lt]
      let j : Fin crs₂.length := ⟨ev.2.1, by omega⟩
      have hj_lt : (σ_cr j).val < crs₂.length := (σ_cr j).isLt
      rw [dif_pos hj_lt]
      have hsymm : σ_cr.symm ⟨(σ_cr j).val, hj_lt⟩ = j := σ_cr.symm_apply_apply j
      have hval : (σ_cr.symm ⟨(σ_cr j).val, hj_lt⟩).val = ev.2.1 := congrArg Fin.val hsymm
      rw [hval]

    have hShift_pw : ∀ (c : ℕ) (xs : List (ℝ × ℕ × ℕ × ℕ)),
        List.Pairwise (fun x y => x.1 < y.1) xs →
        List.Pairwise (fun x y => x.1 < y.1) (xs.map (shiftExtEv c)) := by
      intro c xs hpw
      exact hpw.map (shiftExtEv c) (fun x y hlt => shiftParam_mono c hlt)

    have hTri_gap : ∀ ev ∈ compCrossingEvents crs₁ i.val,
        ¬ (ev.1 < (m : ℝ)) → (m : ℝ) + 1 < ev.1 ∧ (m : ℝ) + 2 < (shiftExtEv i.val ev).1 := by
      intro ev hev hge
      obtain ⟨_, k, s, hs0, hs1, hne_m, _, hev1⟩ := hEvs1_props i.val ev hev
      have hk_ne : k ≠ m := fun h => hne_m (Prod.ext rfl h)
      have hm_lt_k : m < k := by
        by_contra hle
        have hlt : k < m := by omega
        have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
        linarith
      have hmp1_le : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show m + 1 ≤ k by omega)
      have hgt1 : (m : ℝ) + 1 < ev.1 := by linarith
      refine ⟨hgt1, ?_⟩
      dsimp [shiftExtEv]
      have hcond : i.val = i.val ∧ (m : ℝ) < ev.1 := ⟨rfl, by linarith⟩
      rw [shiftParam_pos hcond]
      linarith

    have hChord_gap : ∀ ev ∈ compCrossingEvents crs₁ c₀,
        ¬ (ev.1 < (k₀ : ℝ) + s_lo) → (k₀ : ℝ) + s_hi < ev.1 := by
      intro ev hev hge
      obtain ⟨_, k, s, hs0, hs1, _, hsep, hev1⟩ := hEvs1_props c₀ ev hev
      by_contra hle
      have hle' : ev.1 ≤ (k₀ : ℝ) + s_hi := not_lt.mp hle
      have hk_lt1 : (k₀ : ℝ) < (k : ℝ) + 1 := by linarith
      have hk_lt2 : (k : ℝ) < (k₀ : ℝ) + 1 := by linarith
      have hk_ge : k₀ < k + 1 := by exact_mod_cast hk_lt1
      have hk_le : k < k₀ + 1 := by exact_mod_cast hk_lt2
      have hk_eq : k = k₀ := by omega
      subst hk_eq
      rcases hsep rfl with hslt | hsgt <;> linarith

    
    have hrMap_pos : rMap idx_pos.val = n := by
      simp only [rMap, idx_pos.isLt, ↓reduceDIte, Fin.eta]
      exact congrArg Fin.val (σ_cr.symm_apply_apply ⟨n, by omega⟩)
    have hrMap_neg : rMap idx_neg.val = n + 1 := by
      simp only [rMap, idx_neg.isLt, ↓reduceDIte, Fin.eta]
      exact congrArg Fin.val (σ_cr.symm_apply_apply ⟨n + 1, by omega⟩)

    let idx_ab : ℕ := if cr_ab.isPos then idx_pos.val else idx_neg.val
    let idx_bc : ℕ := if cr_ab.isPos then idx_neg.val else idx_pos.val
    have hLoc_perm_ab_bc : ∀ c : ℕ,
        (emitEv c idx_pos.val cr_pos ++ emitEv c idx_neg.val cr_neg).Perm
          (emitEv c idx_ab cr_ab ++ emitEv c idx_bc cr_bc) := by
      intro c
      dsimp [idx_ab, idx_bc, cr_pos, cr_neg]
      rcases bool_cases cr_ab.isPos with hp | hp
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        exact List.perm_append_comm
      · simp only [hp, ↓reduceIte]
        exact List.Perm.refl _

    let mkOneEv : Bool → ℕ → ℝ → Bool → (ℝ × ℕ × ℕ × ℕ) := fun isUnder r t isP =>
      if isUnder then (t, r, 0, 2)
      else (t, r, if isP then 3 else 1, if isP then 1 else 3)

    have mkOneEv_fst : ∀ b r t p, (mkOneEv b r t p).1 = t := by
      intro b r t p; dsimp [mkOneEv]; cases b <;> rfl

    let e_tri_1 : ℝ × ℕ × ℕ × ℕ := mkOneEv triUnder idx_ab ((m : ℝ) + t_ab) cr_ab.isPos
    let e_tri_2 : ℝ × ℕ × ℕ × ℕ := mkOneEv triUnder idx_bc (((m + 1 : ℕ) : ℝ) + t_bc) cr_bc.isPos
    let e_ch_ab : ℝ × ℕ × ℕ × ℕ := mkOneEv (!triUnder) idx_ab ((k₀' : ℝ) + s_ab) cr_ab.isPos
    let e_ch_bc : ℝ × ℕ × ℕ × ℕ := mkOneEv (!triUnder) idx_bc ((k₀' : ℝ) + s_bc) cr_bc.isPos
    let e_ch_1 : ℝ × ℕ × ℕ × ℕ :=
      if @decide (s_ab < s_bc) (Classical.propDecidable _) then e_ch_ab else e_ch_bc
    let e_ch_2 : ℝ × ℕ × ℕ × ℕ :=
      if @decide (s_ab < s_bc) (Classical.propDecidable _) then e_ch_bc else e_ch_ab

    have he_tri_1_val : e_tri_1.1 = (m : ℝ) + t_ab := mkOneEv_fst _ _ _ _
    have he_tri_2_val : e_tri_2.1 = (m : ℝ) + 1 + t_bc := by
      dsimp only [e_tri_2]; rw [mkOneEv_fst]; push_cast; ring
    have he_tri_pw : List.Pairwise (fun x y => x.1 < y.1) [e_tri_1, e_tri_2] := by
      simp [he_tri_1_val, he_tri_2_val]
      linarith

    have he_ch_1_val : e_ch_1.1 = (k₀' : ℝ) + s_lo := by
      dsimp only [e_ch_1, e_ch_ab, e_ch_bc, s_lo]
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · simp only [@decide_eq_true _ (Classical.propDecidable _) hlt, ↓reduceIte,
          min_eq_left hlt.le, mkOneEv_fst]
      · have hnlt : ¬ (s_ab < s_bc) := not_lt.mpr hgt.le
        simp only [@decide_eq_false _ (Classical.propDecidable _) hnlt, Bool.false_eq_true,
          ↓reduceIte, min_eq_right hgt.le, mkOneEv_fst]
    have he_ch_2_val : e_ch_2.1 = (k₀' : ℝ) + s_hi := by
      dsimp only [e_ch_2, e_ch_ab, e_ch_bc, s_hi]
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · simp only [@decide_eq_true _ (Classical.propDecidable _) hlt, ↓reduceIte,
          max_eq_right hlt.le, mkOneEv_fst]
      · have hnlt : ¬ (s_ab < s_bc) := not_lt.mpr hgt.le
        simp only [@decide_eq_false _ (Classical.propDecidable _) hnlt, Bool.false_eq_true,
          ↓reduceIte, max_eq_left hgt.le, mkOneEv_fst]
    have he_ch_pw : List.Pairwise (fun x y => x.1 < y.1) [e_ch_1, e_ch_2] := by
      simp [he_ch_1_val, he_ch_2_val, hs_lo_lt_hi]
    have he_ch_perm : [e_ch_ab, e_ch_bc].Perm [e_ch_1, e_ch_2] := by
      dsimp only [e_ch_1, e_ch_2]
      by_cases hlt : s_ab < s_bc
      · simp only [@decide_eq_true _ (Classical.propDecidable _) hlt, ↓reduceIte]
        exact List.Perm.refl _
      · simp only [@decide_eq_false _ (Classical.propDecidable _) hlt, Bool.false_eq_true,
          ↓reduceIte]
        exact List.Perm.swap _ _ []

    let pass_tri : List (ℕ × ℕ) := if triUnder then passU else passO
    let pass_ch : List (ℕ × ℕ) := if triUnder then passO else passU

    have hPass_tri_eq : [e_tri_1, e_tri_2].map (r2EventPortPair rMap) = pass_tri := by
      dsimp [e_tri_1, e_tri_2, mkOneEv, pass_tri, passU, passO, pU, pO,
        bigonPortU, bigonPortO, uPosFirst, oPosFirst, triPosFirst, idx_ab, idx_bc]
      have hbc_p : cr_bc.isPos = !cr_ab.isPos := by rw [hisPos_opp, Bool.not_not]
      rcases bool_cases triUnder with htu | htu <;>
        rcases bool_cases cr_ab.isPos with hp | hp <;>
        simp [r2EventPortPair, htu, hp, hbc_p, hrMap_pos, hrMap_neg, Nat.mul_add, Nat.add_assoc]

    have hPass_ch_eq : [e_ch_1, e_ch_2].map (r2EventPortPair rMap) = pass_ch := by
      dsimp [e_ch_1, e_ch_2, e_ch_ab, e_ch_bc, mkOneEv, pass_ch, passU, passO, pU, pO,
        bigonPortU, bigonPortO, uPosFirst, oPosFirst, chordPosFirst, idx_ab, idx_bc]
      have hbc_p : cr_bc.isPos = !cr_ab.isPos := by rw [hisPos_opp, Bool.not_not]
      rcases bool_cases triUnder with htu | htu <;>
        rcases bool_cases cr_ab.isPos with hp | hp <;>
        rcases bool_cases (@decide (s_ab < s_bc) (Classical.propDecidable _)) with hd | hd <;>
        simp [r2EventPortPair, htu, hp, hd, hbc_p, hrMap_pos, hrMap_neg, Nat.mul_add, Nat.add_assoc]

    have cyc_refl : ∀ xs : List (ℕ × ℕ), IsCyclicPortRot xs xs :=
      fun xs => ⟨[], xs, rfl, (List.append_nil xs).symm⟩

    constructor
    · 
      intro c hc_lt hc_ne_O hc_ne_U
      have hc_lt₂ : c < polys₂.length := hlen_sync ▸ hc_lt
      have hpos_nil : emitEv c idx_pos.val cr_pos = [] := by
        dsimp [emitEv]
        rw [hcr_pos_cU, hcr_pos_cO, beq_eq_false_iff_ne.mpr (Ne.symm hc_ne_U),
            beq_eq_false_iff_ne.mpr (Ne.symm hc_ne_O)]
        rfl
      have hneg_nil : emitEv c idx_neg.val cr_neg = [] := by
        dsimp [emitEv]
        rw [hcr_neg_cU, hcr_neg_cO, beq_eq_false_iff_ne.mpr (Ne.symm hc_ne_U),
            beq_eq_false_iff_ne.mpr (Ne.symm hc_ne_O)]
        rfl
      have hp := hEvs2_perm c
      rw [hpos_nil, hneg_nil, List.append_nil, List.append_nil] at hp
      have heq_evs : compCrossingEvents crs₂ c = (compCrossingEvents crs₁ c).map (shiftExtEv c) :=
        eq_of_perm_sorted hp (hCat₂.2.2.2.2 c hc_lt₂) (hShift_pw c _ (hCat₁.2.2.2.2 c hc_lt))
      dsimp [ports_b, ports_s]
      rw [heq_evs]
      exact hPort_shift_eq c _ (fun _ h => h)
    · 
      by_cases hc₀_eq_i : c₀ = i.val
      · 
        right
        have hcO_eq_i : cO = i.val := by dsimp [cO]; rw [hc₀_eq_i]; split_ifs <;> rfl
        have hcU_eq_i : cU = i.val := by dsimp [cU]; rw [hc₀_eq_i]; split_ifs <;> rfl
        have hcO_eq_cU : cO = cU := hcO_eq_i.trans hcU_eq_i.symm
        refine ⟨hcO_eq_cU, ?_⟩
        change ∃ A B C : List (ℕ × ℕ), ports_s cO = A ++ B ++ C ∧
          (IsCyclicPortRot (A ++ passO ++ B ++ passU ++ C) (ports_b cO) ∨
           IsCyclicPortRot (A ++ passU ++ B ++ passO ++ C) (ports_b cO))
        rw [hcO_eq_i]
        have hk₀_ne_m : k₀ ≠ m := fun hk => hc₀k₀_ne_m (Prod.ext hc₀_eq_i hk)
        
        have hLoc_perm4 : (emitEv i.val idx_pos.val cr_pos ++ emitEv i.val idx_neg.val cr_neg).Perm
            ([e_tri_1, e_tri_2] ++ [e_ch_1, e_ch_2]) := by
          refine (hLoc_perm_ab_bc i.val).trans ?_
          have hmid4 : ∀ {α : Type} (x1 y1 x2 y2 : α),
              ([x1, y1] ++ [x2, y2]).Perm ([x1, x2] ++ [y1, y2]) := by
            intro α x1 y1 x2 y2
            exact List.Perm.cons x1 (List.Perm.swap x2 y1 [y2])
          have h_ab_bc_4 : emitEv i.val idx_ab cr_ab ++ emitEv i.val idx_bc cr_bc =
              if triUnder then [e_tri_1, e_ch_ab] ++ [e_tri_2, e_ch_bc]
              else [e_ch_ab, e_tri_1] ++ [e_ch_bc, e_tri_2] := by
            rcases bool_cases triUnder with htu | htu
            · have hf := hLoc_fields
              simp only [htu, Bool.false_eq_true, ↓reduceIte] at hf ⊢
              rcases hf with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
              dsimp [emitEv, e_tri_1, e_tri_2, e_ch_ab, e_ch_bc, mkOneEv]
              rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hc₀_eq_i, htu]
              simp
            · have hf := hLoc_fields
              simp only [htu, ↓reduceIte] at hf ⊢
              rcases hf with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
              dsimp [emitEv, e_tri_1, e_tri_2, e_ch_ab, e_ch_bc, mkOneEv]
              rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hc₀_eq_i, htu]
              simp
          rw [h_ab_bc_4]
          rcases bool_cases triUnder with htu | htu
          · simp only [htu, Bool.false_eq_true, ↓reduceIte]
            refine (hmid4 _ _ _ _).trans ?_
            exact List.perm_append_comm.trans (List.Perm.append_left _ he_ch_perm)
          · simp only [htu, ↓reduceIte]
            exact (hmid4 _ _ _ _).trans (List.Perm.append_left _ he_ch_perm)

        let evs₁ := compCrossingEvents crs₁ i.val
        have hevs₁_pw : List.Pairwise (fun x y => x.1 < y.1) evs₁ := hCat₁.2.2.2.2 i.val i.isLt
        rcases lt_or_gt_of_ne hk₀_ne_m with hk₀_lt_m | hm_lt_k₀
        · 
          have hk₀'_eq : k₀' = k₀ := by
            dsimp [k₀', shiftTriEdge]; rw [if_neg (by omega)]
          let T₁ : ℝ := (k₀ : ℝ) + s_lo
          let T₂ : ℝ := (m : ℝ)
          let sA := evs₁.filter (ltPred T₁)
          let sBC := evs₁.filter (fun e => !(ltPred T₁ e))
          let sB := sBC.filter (ltPred T₂)
          let sC := sBC.filter (fun e => !(ltPred T₂ e))
          have hevs₁_split : evs₁ = sA ++ sB ++ sC := by
            have h1 : evs₁ = sA ++ sBC := split_sorted evs₁ T₁ hevs₁_pw
            have h2 : sBC = sB ++ sC := split_sorted sBC T₂ (hevs₁_pw.filter _)
            rw [h1, h2, List.append_assoc]
          let sA' := sA.map (shiftExtEv i.val)
          let sB' := sB.map (shiftExtEv i.val)
          let sC' := sC.map (shiftExtEv i.val)
          let cand := sA' ++ [e_ch_1, e_ch_2] ++ sB' ++ [e_tri_1, e_tri_2] ++ sC'
          have hk₀_hi_lt_m : (k₀ : ℝ) + s_hi < (m : ℝ) := by
            have : (k₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k₀ + 1 ≤ m by omega)
            linarith
          have hsA'_ub : ∀ x ∈ sA', x.1 < (k₀' : ℝ) + s_lo := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
            have hlt : e.1 < T₁ := of_decide_eq_true (List.mem_filter.mp he).2
            have he_lt_m : e.1 < (m : ℝ) := by dsimp [T₁] at hlt; linarith
            have hncond : ¬ (i.val = i.val ∧ (m : ℝ) < e.1) := by rintro ⟨_, h⟩; linarith
            dsimp [shiftExtEv]
            rw [shiftParam_neg hncond, hk₀'_eq]
            exact hlt
          have hsB'_bd : ∀ x ∈ sB', (k₀' : ℝ) + s_hi < x.1 ∧ x.1 < (m : ℝ) := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
            obtain ⟨he_BC, he_lt2⟩ := List.mem_filter.mp he
            obtain ⟨he_mem, he_ge1⟩ := List.mem_filter.mp he_BC
            have hlt_m : e.1 < (m : ℝ) := of_decide_eq_true he_lt2
            have hge_T1 : ¬ (e.1 < T₁) := by
              have hF : ltPred T₁ e = false := by simpa using he_ge1
              exact of_decide_eq_false hF
            have hgt_hi : (k₀ : ℝ) + s_hi < e.1 := by
              have hc0_mem : e ∈ compCrossingEvents crs₁ c₀ := by rwa [hc₀_eq_i]
              exact hChord_gap e hc0_mem hge_T1
            have hncond : ¬ (i.val = i.val ∧ (m : ℝ) < e.1) := by rintro ⟨_, h⟩; linarith
            dsimp [shiftExtEv]
            rw [shiftParam_neg hncond, hk₀'_eq]
            exact ⟨hgt_hi, hlt_m⟩
          have hsC'_lb : ∀ x ∈ sC', (m : ℝ) + 2 < x.1 := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
            obtain ⟨he_BC, he_ge2⟩ := List.mem_filter.mp he
            have he_mem : e ∈ evs₁ := (List.mem_filter.mp he_BC).1
            have hnlt_m : ¬ (e.1 < (m : ℝ)) := by
              have hF : ltPred T₂ e = false := by simpa using he_ge2
              exact of_decide_eq_false hF
            exact (hTri_gap e he_mem hnlt_m).2
          have hcand_pw : List.Pairwise (fun x y => x.1 < y.1) cand := by
            have pwA : List.Pairwise (fun x y => x.1 < y.1) sA' := hShift_pw _ _ (hevs₁_pw.filter _)
            have pwB : List.Pairwise (fun x y => x.1 < y.1) sB' :=
              hShift_pw _ _ ((hevs₁_pw.filter _).filter _)
            have pwC : List.Pairwise (fun x y => x.1 < y.1) sC' :=
              hShift_pw _ _ ((hevs₁_pw.filter _).filter _)
            have pw1 : List.Pairwise (fun x y => x.1 < y.1) (sA' ++ [e_ch_1, e_ch_2]) :=
              pairwise_glue pwA he_ch_pw (fun x hx y hy => by
                have hx' := hsA'_ub x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl
                · rw [he_ch_1_val]; linarith
                · rw [he_ch_2_val]; linarith)
            have pw2 : List.Pairwise (fun x y => x.1 < y.1) (sA' ++ [e_ch_1, e_ch_2] ++ sB') :=
              pairwise_glue pw1 pwB (fun x hx y hy => by
                have hy' := (hsB'_bd y hy).1
                rw [List.mem_append] at hx
                rcases hx with hx | hx
                · have hx' := hsA'_ub x hx; linarith
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · rw [he_ch_1_val]; linarith
                  · rw [he_ch_2_val]; linarith)
            have pw3 : List.Pairwise (fun x y => x.1 < y.1)
                (sA' ++ [e_ch_1, e_ch_2] ++ sB' ++ [e_tri_1, e_tri_2]) :=
              pairwise_glue pw2 he_tri_pw (fun x hx y hy => by
                have hx_ub : x.1 < (m : ℝ) := by
                  rw [List.mem_append] at hx
                  rcases hx with hx | hx
                  · rw [List.mem_append] at hx
                    rcases hx with hx | hx
                    · have := hsA'_ub x hx; rw [hk₀'_eq] at this; linarith
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl
                      · rw [he_ch_1_val, hk₀'_eq]; linarith
                      · rw [he_ch_2_val, hk₀'_eq]; linarith
                  · exact (hsB'_bd x hx).2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl
                · rw [he_tri_1_val]; linarith
                · rw [he_tri_2_val]; linarith)
            exact pairwise_glue pw3 pwC (fun x hx y hy => by
              have hy' := hsC'_lb y hy
              have hx_ub : x.1 < (m : ℝ) + 2 := by
                rw [List.mem_append] at hx
                rcases hx with hx | hx
                · rw [List.mem_append] at hx
                  rcases hx with hx | hx
                  · rw [List.mem_append] at hx
                    rcases hx with hx | hx
                    · have := hsA'_ub x hx; rw [hk₀'_eq] at this; linarith
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl
                      · rw [he_ch_1_val, hk₀'_eq]; linarith
                      · rw [he_ch_2_val, hk₀'_eq]; linarith
                  · have := (hsB'_bd x hx).2; linarith
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · rw [he_tri_1_val]; linarith
                  · rw [he_tri_2_val]; linarith
              linarith)
          have hcand_perm : (compCrossingEvents crs₂ i.val).Perm cand := by
            have hp0 := hEvs2_perm i.val
            rw [List.append_assoc] at hp0
            have hp1 : (compCrossingEvents crs₂ i.val).Perm
                (evs₁.map (shiftExtEv i.val) ++ ([e_tri_1, e_tri_2] ++ [e_ch_1, e_ch_2])) :=
              hp0.trans (List.Perm.append_left _ hLoc_perm4)
            have hevs_map : evs₁.map (shiftExtEv i.val) = sA' ++ sB' ++ sC' := by
              change evs₁.map _ = _
              rw [hevs₁_split, List.map_append, List.map_append]
            rw [hevs_map] at hp1
            refine hp1.trans ?_
            have p_helper : ∀ {α : Type} (u v w x y : List α),
                ((u ++ v ++ w) ++ (x ++ y)).Perm (u ++ y ++ v ++ x ++ w) := by
              intro α u v w x y
              have s1 : (u ++ ((v ++ w ++ x) ++ y)).Perm (u ++ (y ++ (v ++ w ++ x))) :=
                List.Perm.append_left u List.perm_append_comm
              have s2 : ((u ++ y ++ v) ++ (w ++ x)).Perm ((u ++ y ++ v) ++ (x ++ w)) :=
                List.Perm.append_left (u ++ y ++ v) List.perm_append_comm
              have s1' : ((u ++ v ++ w) ++ (x ++ y)).Perm ((u ++ y ++ v) ++ (w ++ x)) := by
                simpa only [List.append_assoc] using s1
              have s2' : ((u ++ y ++ v) ++ (w ++ x)).Perm (u ++ y ++ v ++ x ++ w) := by
                simpa only [List.append_assoc] using s2
              exact s1'.trans s2'
            exact p_helper sA' sB' sC' [e_tri_1, e_tri_2] [e_ch_1, e_ch_2]
          have hevs2_eq : compCrossingEvents crs₂ i.val = cand :=
            eq_of_perm_sorted hcand_perm (hCat₂.2.2.2.2 i.val hi_lt₂) hcand_pw
          let pA := sA.map (r2EventPortPair id)
          let pB := sB.map (r2EventPortPair id)
          let pC := sC.map (r2EventPortPair id)
          have hpA_eq : sA'.map (r2EventPortPair rMap) = pA :=
            hPort_shift_eq i.val sA (fun _ h => (List.mem_filter.mp h).1)
          have hpB_eq : sB'.map (r2EventPortPair rMap) = pB :=
            hPort_shift_eq i.val sB (fun _ h => (List.mem_filter.mp (List.mem_filter.mp h).1).1)
          have hpC_eq : sC'.map (r2EventPortPair rMap) = pC :=
            hPort_shift_eq i.val sC (fun _ h => (List.mem_filter.mp (List.mem_filter.mp h).1).1)
          have hports_s_eq : ports_s i.val = pA ++ pB ++ pC := by
            dsimp [ports_s]; change evs₁.map _ = _; rw [hevs₁_split, List.map_append, List.map_append]
          have hports_b_eq : ports_b i.val = pA ++ pass_ch ++ pB ++ pass_tri ++ pC := by
            change (compCrossingEvents crs₂ i.val).map (r2EventPortPair rMap) = _
            rw [hevs2_eq]
            dsimp only [cand]
            simp only [List.map_append, hpA_eq, hpB_eq, hpC_eq, hPass_ch_eq, hPass_tri_eq]
          refine ⟨pA, pB, pC, hports_s_eq, ?_⟩
          rw [hports_b_eq]
          rcases bool_cases triUnder with htu | htu
          · right
            have hch : pass_ch = passU := by dsimp [pass_ch]; rw [htu]; rfl
            have htr : pass_tri = passO := by dsimp [pass_tri]; rw [htu]; rfl
            rw [hch, htr]
            exact cyc_refl _
          · left
            have hch : pass_ch = passO := by dsimp [pass_ch]; rw [htu]; rfl
            have htr : pass_tri = passU := by dsimp [pass_tri]; rw [htu]; rfl
            rw [hch, htr]
            exact cyc_refl _
        · 
          have hk₀'_eq : k₀' = k₀ + 1 := by
            dsimp [k₀', shiftTriEdge]; rw [if_pos ⟨hc₀_eq_i, hm_lt_k₀⟩]
          let T₁ : ℝ := (m : ℝ)
          let T₂ : ℝ := (k₀ : ℝ) + s_lo
          let sA := evs₁.filter (ltPred T₁)
          let sBC := evs₁.filter (fun e => !(ltPred T₁ e))
          let sB := sBC.filter (ltPred T₂)
          let sC := sBC.filter (fun e => !(ltPred T₂ e))
          have hevs₁_split : evs₁ = sA ++ sB ++ sC := by
            have h1 : evs₁ = sA ++ sBC := split_sorted evs₁ T₁ hevs₁_pw
            have h2 : sBC = sB ++ sC := split_sorted sBC T₂ (hevs₁_pw.filter _)
            rw [h1, h2, List.append_assoc]
          let sA' := sA.map (shiftExtEv i.val)
          let sB' := sB.map (shiftExtEv i.val)
          let sC' := sC.map (shiftExtEv i.val)
          let cand := sA' ++ [e_tri_1, e_tri_2] ++ sB' ++ [e_ch_1, e_ch_2] ++ sC'
          have hm2_lt_k₀'_lo : (m : ℝ) + 2 < (k₀' : ℝ) + s_lo := by
            have : (m : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast (show m + 1 ≤ k₀ by omega)
            rw [hk₀'_eq]; push_cast; linarith
          have hsA'_ub : ∀ x ∈ sA', x.1 < (m : ℝ) := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
            have hlt : e.1 < (m : ℝ) := of_decide_eq_true (List.mem_filter.mp he).2
            have hncond : ¬ (i.val = i.val ∧ (m : ℝ) < e.1) := by rintro ⟨_, h⟩; linarith
            dsimp [shiftExtEv]
            rw [shiftParam_neg hncond]
            exact hlt
          have hsB'_bd : ∀ x ∈ sB', (m : ℝ) + 2 < x.1 ∧ x.1 < (k₀' : ℝ) + s_lo := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
            obtain ⟨he_BC, he_lt2⟩ := List.mem_filter.mp he
            obtain ⟨he_mem, he_ge1⟩ := List.mem_filter.mp he_BC
            have hlt_T2 : e.1 < (k₀ : ℝ) + s_lo := of_decide_eq_true he_lt2
            have hnlt_m : ¬ (e.1 < (m : ℝ)) := by
              have hF : ltPred T₁ e = false := by simpa using he_ge1
              exact of_decide_eq_false hF
            obtain ⟨hgt1, hgt2⟩ := hTri_gap e he_mem hnlt_m
            refine ⟨hgt2, ?_⟩
            have hcond : i.val = i.val ∧ (m : ℝ) < e.1 := ⟨rfl, by linarith⟩
            dsimp [shiftExtEv]
            rw [shiftParam_pos hcond, hk₀'_eq]
            push_cast; linarith
          have hsC'_lb : ∀ x ∈ sC', (k₀' : ℝ) + s_hi < x.1 := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
            obtain ⟨he_BC, he_ge2⟩ := List.mem_filter.mp he
            have he_mem : e ∈ evs₁ := (List.mem_filter.mp he_BC).1
            have hnlt_T2 : ¬ (e.1 < (k₀ : ℝ) + s_lo) := by
              have hF : ltPred T₂ e = false := by simpa using he_ge2
              exact of_decide_eq_false hF
            have hc0_mem : e ∈ compCrossingEvents crs₁ c₀ := by rwa [hc₀_eq_i]
            have hgt_hi : (k₀ : ℝ) + s_hi < e.1 := hChord_gap e hc0_mem hnlt_T2
            have hm_le_k0 : (m : ℝ) < (k₀ : ℝ) := by exact_mod_cast hm_lt_k₀
            have hcond : i.val = i.val ∧ (m : ℝ) < e.1 := ⟨rfl, by linarith⟩
            dsimp [shiftExtEv]
            rw [shiftParam_pos hcond, hk₀'_eq]
            push_cast; linarith
          have hcand_pw : List.Pairwise (fun x y => x.1 < y.1) cand := by
            have pwA : List.Pairwise (fun x y => x.1 < y.1) sA' := hShift_pw _ _ (hevs₁_pw.filter _)
            have pwB : List.Pairwise (fun x y => x.1 < y.1) sB' :=
              hShift_pw _ _ ((hevs₁_pw.filter _).filter _)
            have pwC : List.Pairwise (fun x y => x.1 < y.1) sC' :=
              hShift_pw _ _ ((hevs₁_pw.filter _).filter _)
            have pw1 : List.Pairwise (fun x y => x.1 < y.1) (sA' ++ [e_tri_1, e_tri_2]) :=
              pairwise_glue pwA he_tri_pw (fun x hx y hy => by
                have hx' := hsA'_ub x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl
                · rw [he_tri_1_val]; linarith
                · rw [he_tri_2_val]; linarith)
            have pw2 : List.Pairwise (fun x y => x.1 < y.1) (sA' ++ [e_tri_1, e_tri_2] ++ sB') :=
              pairwise_glue pw1 pwB (fun x hx y hy => by
                have hy' := (hsB'_bd y hy).1
                rw [List.mem_append] at hx
                rcases hx with hx | hx
                · have hx' := hsA'_ub x hx; linarith
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · rw [he_tri_1_val]; linarith
                  · rw [he_tri_2_val]; linarith)
            have pw3 : List.Pairwise (fun x y => x.1 < y.1)
                (sA' ++ [e_tri_1, e_tri_2] ++ sB' ++ [e_ch_1, e_ch_2]) :=
              pairwise_glue pw2 he_ch_pw (fun x hx y hy => by
                have hx_ub : x.1 < (k₀' : ℝ) + s_lo := by
                  rw [List.mem_append] at hx
                  rcases hx with hx | hx
                  · rw [List.mem_append] at hx
                    rcases hx with hx | hx
                    · have := hsA'_ub x hx; linarith
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl
                      · rw [he_tri_1_val]; linarith
                      · rw [he_tri_2_val]; linarith
                  · exact (hsB'_bd x hx).2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl
                · rw [he_ch_1_val]; linarith
                · rw [he_ch_2_val]; linarith)
            exact pairwise_glue pw3 pwC (fun x hx y hy => by
              have hy' := hsC'_lb y hy
              have hx_ub : x.1 ≤ (k₀' : ℝ) + s_hi := by
                rw [List.mem_append] at hx
                rcases hx with hx | hx
                · rw [List.mem_append] at hx
                  rcases hx with hx | hx
                  · rw [List.mem_append] at hx
                    rcases hx with hx | hx
                    · have := hsA'_ub x hx; linarith
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl
                      · rw [he_tri_1_val]; linarith
                      · rw [he_tri_2_val]; linarith
                  · have := (hsB'_bd x hx).2; linarith
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · rw [he_ch_1_val]; linarith
                  · rw [he_ch_2_val]
              linarith)
          have hcand_perm : (compCrossingEvents crs₂ i.val).Perm cand := by
            have hp0 := hEvs2_perm i.val
            rw [List.append_assoc] at hp0
            have hp1 : (compCrossingEvents crs₂ i.val).Perm
                (evs₁.map (shiftExtEv i.val) ++ ([e_tri_1, e_tri_2] ++ [e_ch_1, e_ch_2])) :=
              hp0.trans (List.Perm.append_left _ hLoc_perm4)
            have hevs_map : evs₁.map (shiftExtEv i.val) = sA' ++ sB' ++ sC' := by
              change evs₁.map _ = _
              rw [hevs₁_split, List.map_append, List.map_append]
            rw [hevs_map] at hp1
            refine hp1.trans ?_
            have p_helper : ∀ {α : Type} (u v w x y : List α),
                ((u ++ v ++ w) ++ (x ++ y)).Perm (u ++ x ++ v ++ y ++ w) := by
              intro α u v w x y
              have s1 : (u ++ ((v ++ w) ++ x) ++ y).Perm (u ++ (x ++ (v ++ w)) ++ y) :=
                List.Perm.append_right y (List.Perm.append_left u List.perm_append_comm)
              have s2 : ((u ++ x ++ v) ++ (w ++ y)).Perm ((u ++ x ++ v) ++ (y ++ w)) :=
                List.Perm.append_left (u ++ x ++ v) List.perm_append_comm
              have s1' : ((u ++ v ++ w) ++ (x ++ y)).Perm ((u ++ x ++ v) ++ (w ++ y)) := by
                simpa only [List.append_assoc] using s1
              have s2' : ((u ++ x ++ v) ++ (w ++ y)).Perm (u ++ x ++ v ++ y ++ w) := by
                simpa only [List.append_assoc] using s2
              exact s1'.trans s2'
            exact p_helper sA' sB' sC' [e_tri_1, e_tri_2] [e_ch_1, e_ch_2]
          have hevs2_eq : compCrossingEvents crs₂ i.val = cand :=
            eq_of_perm_sorted hcand_perm (hCat₂.2.2.2.2 i.val hi_lt₂) hcand_pw
          let pA := sA.map (r2EventPortPair id)
          let pB := sB.map (r2EventPortPair id)
          let pC := sC.map (r2EventPortPair id)
          have hpA_eq : sA'.map (r2EventPortPair rMap) = pA :=
            hPort_shift_eq i.val sA (fun _ h => (List.mem_filter.mp h).1)
          have hpB_eq : sB'.map (r2EventPortPair rMap) = pB :=
            hPort_shift_eq i.val sB (fun _ h => (List.mem_filter.mp (List.mem_filter.mp h).1).1)
          have hpC_eq : sC'.map (r2EventPortPair rMap) = pC :=
            hPort_shift_eq i.val sC (fun _ h => (List.mem_filter.mp (List.mem_filter.mp h).1).1)
          have hports_s_eq : ports_s i.val = pA ++ pB ++ pC := by
            dsimp [ports_s]; change evs₁.map _ = _; rw [hevs₁_split, List.map_append, List.map_append]
          have hports_b_eq : ports_b i.val = pA ++ pass_tri ++ pB ++ pass_ch ++ pC := by
            change (compCrossingEvents crs₂ i.val).map (r2EventPortPair rMap) = _
            rw [hevs2_eq]
            dsimp only [cand]
            simp only [List.map_append, hpA_eq, hpB_eq, hpC_eq, hPass_ch_eq, hPass_tri_eq]
          refine ⟨pA, pB, pC, hports_s_eq, ?_⟩
          rw [hports_b_eq]
          rcases bool_cases triUnder with htu | htu
          · left
            have hch : pass_ch = passU := by dsimp [pass_ch]; rw [htu]; rfl
            have htr : pass_tri = passO := by dsimp [pass_tri]; rw [htu]; rfl
            rw [hch, htr]
            exact cyc_refl _
          · right
            have hch : pass_ch = passO := by dsimp [pass_ch]; rw [htu]; rfl
            have htr : pass_tri = passU := by dsimp [pass_tri]; rw [htu]; rfl
            rw [hch, htr]
            exact cyc_refl _
      · 
        left
        change cO ≠ cU ∧
          (∃ A B : List (ℕ × ℕ), ports_s cO = A ++ B ∧ IsCyclicPortRot (A ++ passO ++ B) (ports_b cO)) ∧
          (∃ A B : List (ℕ × ℕ), ports_s cU = A ++ B ∧ IsCyclicPortRot (A ++ passU ++ B) (ports_b cU))
        have hcO_ne_cU : cO ≠ cU := by
          dsimp [cO, cU]
          rcases bool_cases triUnder with htu | htu <;>
            simp [htu, hc₀_eq_i, Ne.symm hc₀_eq_i]
        have hk₀'_eq : k₀' = k₀ := by
          dsimp [k₀', shiftTriEdge]
          rw [if_neg (fun h => hc₀_eq_i h.1)]
        
        have hTri_comp : ∃ pA pB : List (ℕ × ℕ),
            ports_s i.val = pA ++ pB ∧
            IsCyclicPortRot (pA ++ pass_tri ++ pB) (ports_b i.val) := by
          have hLoc_tri : emitEv i.val idx_ab cr_ab ++ emitEv i.val idx_bc cr_bc =
              [e_tri_1, e_tri_2] := by
            rcases bool_cases triUnder with htu | htu
            · have hf := hLoc_fields
              simp only [htu, Bool.false_eq_true, ↓reduceIte] at hf ⊢
              rcases hf with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
              dsimp [emitEv, e_tri_1, e_tri_2, mkOneEv]
              rw [h1, h4, h5, h6, h7, h10, h11, h12, htu, beq_eq_false_iff_ne.mpr hc₀_eq_i]
              simp
            · have hf := hLoc_fields
              simp only [htu, ↓reduceIte] at hf ⊢
              rcases hf with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
              dsimp [emitEv, e_tri_1, e_tri_2, mkOneEv]
              rw [h1, h2, h3, h4, h7, h8, h9, h10, htu, beq_eq_false_iff_ne.mpr hc₀_eq_i]
              simp
          let evs₁ := compCrossingEvents crs₁ i.val
          have hevs₁_pw : List.Pairwise (fun x y => x.1 < y.1) evs₁ := hCat₁.2.2.2.2 i.val i.isLt
          let sA := evs₁.filter (ltPred (m : ℝ))
          let sB := evs₁.filter (fun e => !(ltPred (m : ℝ) e))
          have hevs₁_split : evs₁ = sA ++ sB := split_sorted evs₁ (m : ℝ) hevs₁_pw
          let sA' := sA.map (shiftExtEv i.val)
          let sB' := sB.map (shiftExtEv i.val)
          let cand := sA' ++ [e_tri_1, e_tri_2] ++ sB'
          have hsA'_ub : ∀ x ∈ sA', x.1 < (m : ℝ) := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
            have hlt : e.1 < (m : ℝ) := of_decide_eq_true (List.mem_filter.mp he).2
            have hncond : ¬ (i.val = i.val ∧ (m : ℝ) < e.1) := by rintro ⟨_, h⟩; linarith
            dsimp [shiftExtEv]
            rw [shiftParam_neg hncond]
            exact hlt
          have hsB'_lb : ∀ x ∈ sB', (m : ℝ) + 2 < x.1 := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
            obtain ⟨he_mem, he_ge⟩ := List.mem_filter.mp he
            have hnlt : ¬ (e.1 < (m : ℝ)) := by
              have hF : ltPred (m : ℝ) e = false := by simpa using he_ge
              exact of_decide_eq_false hF
            exact (hTri_gap e he_mem hnlt).2
          have hcand_pw : List.Pairwise (fun x y => x.1 < y.1) cand := by
            have pwA : List.Pairwise (fun x y => x.1 < y.1) sA' :=
              hShift_pw i.val sA (hevs₁_pw.filter (ltPred (m : ℝ)))
            have pwB : List.Pairwise (fun x y => x.1 < y.1) sB' :=
              hShift_pw i.val sB (hevs₁_pw.filter (fun e => !(ltPred (m : ℝ) e)))
            have pw1 : List.Pairwise (fun x y => x.1 < y.1) (sA' ++ [e_tri_1, e_tri_2]) :=
              pairwise_glue pwA he_tri_pw (fun x hx y hy => by
                have hx' := hsA'_ub x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl
                · rw [he_tri_1_val]; linarith
                · rw [he_tri_2_val]; linarith)
            exact pairwise_glue pw1 pwB (fun x hx y hy => by
              have hy' := hsB'_lb y hy
              rw [List.mem_append] at hx
              rcases hx with hx | hx
              · have hx' := hsA'_ub x hx; linarith
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · rw [he_tri_1_val]; linarith
                · rw [he_tri_2_val]; linarith)
          have hcand_perm : (compCrossingEvents crs₂ i.val).Perm cand := by
            have hp0 := hEvs2_perm i.val
            rw [List.append_assoc] at hp0
            have hp1 : (compCrossingEvents crs₂ i.val).Perm
                (evs₁.map (shiftExtEv i.val) ++ (emitEv i.val idx_ab cr_ab ++ emitEv i.val idx_bc cr_bc)) :=
              hp0.trans (List.Perm.append_left (evs₁.map (shiftExtEv i.val)) (hLoc_perm_ab_bc i.val))
            rw [hLoc_tri] at hp1
            have hevs_map : evs₁.map (shiftExtEv i.val) = sA' ++ sB' := by
              change evs₁.map _ = _; rw [hevs₁_split, List.map_append]
            rw [hevs_map] at hp1
            refine hp1.trans ?_
            have hswap : (sA' ++ (sB' ++ [e_tri_1, e_tri_2])).Perm
                (sA' ++ ([e_tri_1, e_tri_2] ++ sB')) :=
              List.Perm.append_left sA' List.perm_append_comm
            simpa only [cand, List.append_assoc] using hswap
          have hevs2_eq : compCrossingEvents crs₂ i.val = cand :=
            eq_of_perm_sorted hcand_perm (hCat₂.2.2.2.2 i.val hi_lt₂) hcand_pw
          let pA := sA.map (r2EventPortPair id)
          let pB := sB.map (r2EventPortPair id)
          have hpA_eq : sA'.map (r2EventPortPair rMap) = pA :=
            hPort_shift_eq i.val sA (fun _ h => (List.mem_filter.mp h).1)
          have hpB_eq : sB'.map (r2EventPortPair rMap) = pB :=
            hPort_shift_eq i.val sB (fun _ h => (List.mem_filter.mp h).1)
          refine ⟨pA, pB, ?_, ?_⟩
          · dsimp [ports_s]; change evs₁.map _ = _; rw [hevs₁_split, List.map_append]
          · change IsCyclicPortRot _ ((compCrossingEvents crs₂ i.val).map (r2EventPortPair rMap))
            rw [hevs2_eq]
            dsimp only [cand]
            simp only [List.map_append, hpA_eq, hpB_eq, hPass_tri_eq]
            exact cyc_refl _

        
        have hChord_comp : ∃ pA pB : List (ℕ × ℕ),
            ports_s c₀ = pA ++ pB ∧
            IsCyclicPortRot (pA ++ pass_ch ++ pB) (ports_b c₀) := by
          have hLoc_ch : (emitEv c₀ idx_ab cr_ab ++ emitEv c₀ idx_bc cr_bc).Perm
              [e_ch_1, e_ch_2] := by
            have heq : emitEv c₀ idx_ab cr_ab ++ emitEv c₀ idx_bc cr_bc = [e_ch_ab, e_ch_bc] := by
              rcases bool_cases triUnder with htu | htu
              · have hf := hLoc_fields
                simp only [htu, Bool.false_eq_true, ↓reduceIte] at hf ⊢
                rcases hf with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
                dsimp [emitEv, e_ch_ab, e_ch_bc, mkOneEv]
                rw [h1, h2, h3, h4, h7, h8, h9, h10, htu, beq_eq_false_iff_ne.mpr (Ne.symm hc₀_eq_i)]
                simp
              · have hf := hLoc_fields
                simp only [htu, ↓reduceIte] at hf ⊢
                rcases hf with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
                dsimp [emitEv, e_ch_ab, e_ch_bc, mkOneEv]
                rw [h1, h4, h5, h6, h7, h10, h11, h12, htu, beq_eq_false_iff_ne.mpr (Ne.symm hc₀_eq_i)]
                simp
            rw [heq]
            exact he_ch_perm
          let evs₁ := compCrossingEvents crs₁ c₀
          have hevs₁_pw : List.Pairwise (fun x y => x.1 < y.1) evs₁ := hCat₁.2.2.2.2 c₀ hc₀_lt₁
          let T₀ : ℝ := (k₀ : ℝ) + s_lo
          let sA := evs₁.filter (ltPred T₀)
          let sB := evs₁.filter (fun e => !(ltPred T₀ e))
          have hevs₁_split : evs₁ = sA ++ sB := split_sorted evs₁ T₀ hevs₁_pw
          let sA' := sA.map (shiftExtEv c₀)
          let sB' := sB.map (shiftExtEv c₀)
          let cand := sA' ++ [e_ch_1, e_ch_2] ++ sB'
          have hshift_c0 : ∀ e : ℝ × ℕ × ℕ × ℕ, (shiftExtEv c₀ e).1 = e.1 := by
            intro e
            dsimp [shiftExtEv]
            have hncond : ¬ (c₀ = i.val ∧ (m : ℝ) < e.1) := fun h => hc₀_eq_i h.1
            exact shiftParam_neg hncond
          have hsA'_ub : ∀ x ∈ sA', x.1 < (k₀' : ℝ) + s_lo := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
            rw [hshift_c0 e, hk₀'_eq]
            exact of_decide_eq_true (List.mem_filter.mp he).2
          have hsB'_lb : ∀ x ∈ sB', (k₀' : ℝ) + s_hi < x.1 := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
            obtain ⟨he_mem, he_ge⟩ := List.mem_filter.mp he
            have hnlt : ¬ (e.1 < T₀) := by
              have hF : ltPred T₀ e = false := by simpa using he_ge
              exact of_decide_eq_false hF
            rw [hshift_c0 e, hk₀'_eq]
            exact hChord_gap e he_mem hnlt
          have hcand_pw : List.Pairwise (fun x y => x.1 < y.1) cand := by
            have pwA : List.Pairwise (fun x y => x.1 < y.1) sA' :=
              hShift_pw c₀ sA (hevs₁_pw.filter (ltPred T₀))
            have pwB : List.Pairwise (fun x y => x.1 < y.1) sB' :=
              hShift_pw c₀ sB (hevs₁_pw.filter (fun e => !(ltPred T₀ e)))
            have pw1 : List.Pairwise (fun x y => x.1 < y.1) (sA' ++ [e_ch_1, e_ch_2]) :=
              pairwise_glue pwA he_ch_pw (fun x hx y hy => by
                have hx' := hsA'_ub x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl
                · rw [he_ch_1_val]; linarith
                · rw [he_ch_2_val]; linarith)
            exact pairwise_glue pw1 pwB (fun x hx y hy => by
              have hy' := hsB'_lb y hy
              rw [List.mem_append] at hx
              rcases hx with hx | hx
              · have hx' := hsA'_ub x hx; linarith
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · rw [he_ch_1_val]; linarith
                · rw [he_ch_2_val]; linarith)
          have hcand_perm : (compCrossingEvents crs₂ c₀).Perm cand := by
            have hp0 := hEvs2_perm c₀
            rw [List.append_assoc] at hp0
            have hp1 : (compCrossingEvents crs₂ c₀).Perm
                (evs₁.map (shiftExtEv c₀) ++ [e_ch_1, e_ch_2]) :=
              hp0.trans (List.Perm.append_left (evs₁.map (shiftExtEv c₀))
                ((hLoc_perm_ab_bc c₀).trans hLoc_ch))
            have hevs_map : evs₁.map (shiftExtEv c₀) = sA' ++ sB' := by
              change evs₁.map _ = _; rw [hevs₁_split, List.map_append]
            rw [hevs_map] at hp1
            refine hp1.trans ?_
            have hswap : (sA' ++ (sB' ++ [e_ch_1, e_ch_2])).Perm
                (sA' ++ ([e_ch_1, e_ch_2] ++ sB')) :=
              List.Perm.append_left sA' List.perm_append_comm
            simpa only [cand, List.append_assoc] using hswap
          have hevs2_eq : compCrossingEvents crs₂ c₀ = cand :=
            eq_of_perm_sorted hcand_perm (hCat₂.2.2.2.2 c₀ hc₀_lt₂) hcand_pw
          let pA := sA.map (r2EventPortPair id)
          let pB := sB.map (r2EventPortPair id)
          have hpA_eq : sA'.map (r2EventPortPair rMap) = pA :=
            hPort_shift_eq c₀ sA (fun _ h => (List.mem_filter.mp h).1)
          have hpB_eq : sB'.map (r2EventPortPair rMap) = pB :=
            hPort_shift_eq c₀ sB (fun _ h => (List.mem_filter.mp h).1)
          refine ⟨pA, pB, ?_, ?_⟩
          · dsimp [ports_s]; change evs₁.map _ = _; rw [hevs₁_split, List.map_append]
          · change IsCyclicPortRot _ ((compCrossingEvents crs₂ c₀).map (r2EventPortPair rMap))
            rw [hevs2_eq]
            dsimp only [cand]
            simp only [List.map_append, hpA_eq, hpB_eq, hPass_ch_eq]
            exact cyc_refl _

        refine ⟨hcO_ne_cU, ?_, ?_⟩
        · rcases bool_cases triUnder with htu | htu
          · have hcO_eq : cO = i.val := by dsimp [cO]; rw [htu]; rfl
            have htr : pass_tri = passO := by dsimp [pass_tri]; rw [htu]; rfl
            rw [hcO_eq, ← htr]
            exact hTri_comp
          · have hcO_eq : cO = c₀ := by dsimp [cO]; rw [htu]; rfl
            have hch : pass_ch = passO := by dsimp [pass_ch]; rw [htu]; rfl
            rw [hcO_eq, ← hch]
            exact hChord_comp
        · rcases bool_cases triUnder with htu | htu
          · have hcU_eq : cU = c₀ := by dsimp [cU]; rw [htu]; rfl
            have hch : pass_ch = passU := by dsimp [pass_ch]; rw [htu]; rfl
            rw [hcU_eq, ← hch]
            exact hChord_comp
          · have hcU_eq : cU = i.val := by dsimp [cU]; rw [htu]; rfl
            have htr : pass_tri = passU := by dsimp [pass_tri]; rw [htu]; rfl
            rw [hcU_eq, ← htr]
            exact hTri_comp

