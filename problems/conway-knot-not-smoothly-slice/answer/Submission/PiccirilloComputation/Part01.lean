import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem planar_lee_khovanov_bicomplex (D : PlanarDiagram) (csign : List Bool)
    (h_cb : isCheckerboardColoredBool D csign = true) :
    (∀ z : LeeGen → ℚ, leeDiff D z = khDiff D z + leePerturb D z) ∧
    (∀ (i q : ℤ) (x : LeeGen → ℚ), IsKhChain D i q x →
      IsKhChain D (i + 1) q (khDiff D x) ∧
      IsKhChain D (i + 1) (q + 4) (leePerturb D x) ∧
      khDiff D (khDiff D x) = 0 ∧
      khDiff D (leePerturb D x) + leePerturb D (khDiff D x) = 0 ∧
      leePerturb D (leePerturb D x) = 0) :=
by
  let n := D.length
  let arcs := diagramAllArcsFlat D
  have h_ext_getD : ∀ {α : Type} (d : α) {l₁ l₂ : List α},
      l₁.length = l₂.length →
      (∀ i < l₁.length, l₁.getD i d = l₂.getD i d) → l₁ = l₂ := by
    intro α d l₁ l₂ hlen hget
    apply List.ext_getElem hlen
    intro i h₁ h₂
    have hi := hget i h₁
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁,
      List.getElem?_eq_getElem h₂, Option.getD_some] at hi
    exact hi
  have h_ins_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        unfold insertSortedNat
        cases Nat.ble x y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (ih.cons y).trans (List.Perm.swap x y ys)
        · simp only [↓reduceIte]
          exact List.Perm.refl _
  have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl _
    | cons x xs ih =>
        unfold sortNatList
        exact (h_ins_perm x (sortNatList xs)).trans (ih.cons x)

  
  have h_cb_unp : 1 ≤ n ∧ csign.length = n ∧
      (∀ col : Bool, (khColoredPortArcs D csign col).Perm ((List.range (2 * n)).map (· + 1))) := by
    unfold isCheckerboardColoredBool at h_cb
    dsimp only at h_cb
    have h123 := (Bool.and_eq_true _ _).mp h_cb
    have h12 := (Bool.and_eq_true _ _).mp h123.1
    have h1 := (Bool.and_eq_true _ _).mp h12.1
    have h_ble_1n : Nat.ble 1 n = true ↔ 1 ≤ n := of_eq Nat.ble_eq
    have hn : 1 ≤ n := h_ble_1n.mp h1.1
    have hcs : csign.length = n := beq_iff_eq.mp h1.2
    have h_t : sortNatList (khColoredPortArcs D csign true) = (List.range (2 * n)).map (· + 1) :=
      beq_iff_eq.mp h12.2
    have h_f : sortNatList (khColoredPortArcs D csign false) = (List.range (2 * n)).map (· + 1) :=
      beq_iff_eq.mp h123.2
    refine ⟨hn, hcs, fun col => ?_⟩
    cases col
    · have hp := (h_sort_perm (khColoredPortArcs D csign false)).symm
      rw [h_f] at hp
      exact hp
    · have hp := (h_sort_perm (khColoredPortArcs D csign true)).symm
      rw [h_t] at hp
      exact hp
  obtain ⟨hn_pos, hcs_len, h_col_perm⟩ := h_cb_unp

  
  have h_arcs_len_gen : ∀ ds : PlanarDiagram, (diagramAllArcsFlat ds).length = 4 * ds.length := by
    intro ds
    induction ds with
    | nil => rfl
    | cons c ds ih =>
        simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil] at ih ⊢
        omega
  have h_arcs_len : arcs.length = 4 * n := h_arcs_len_gen D

  have h_range_add4 : ∀ m : ℕ,
      List.range (4 * (m + 1)) = [0, 1, 2, 3] ++ (List.range (4 * m)).map (· + 4) := by
    intro m
    apply List.ext_getElem
    · simp only [List.length_range, List.length_append, List.length_cons, List.length_nil,
        List.length_map]
      omega
    · intro i h₁ h₂
      rw [List.getElem_range]
      by_cases hi4 : i < 4
      · rw [List.getElem_append_left (by simp; exact hi4)]
        interval_cases i <;> rfl
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_cons, List.length_nil, List.getElem_map, List.getElem_range]
        omega

  have h_colored_filter : ∀ (ds : PlanarDiagram) (cs : List Bool) (col : Bool),
      cs.length = ds.length →
      khColoredPortArcs ds cs col =
        ((List.range (4 * ds.length)).filter (fun p => khPortColor cs p == col)).map
          (fun p => (diagramAllArcsFlat ds).getD p 0) := by
    intro ds
    induction ds with
    | nil =>
        intro cs col _
        simp [khColoredPortArcs]
    | cons c ds ih =>
        intro cs col hlen
        cases cs with
        | nil => simp at hlen
        | cons s ss =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            rw [List.length_cons, h_range_add4 ds.length, List.filter_append, List.map_append]
            unfold khColoredPortArcs
            rw [List.zip_cons_cons, List.flatMap_cons]
            congr 1
            · cases s <;> cases col <;> rfl
            · change khColoredPortArcs ds ss col = _
              rw [List.filter_map, List.map_map, ih ss col hlen]
              have h_flt : ((fun p => khPortColor (s :: ss) p == col) ∘ (· + 4)) =
                  (fun p => khPortColor ss p == col) := by
                funext p
                simp only [Function.comp_apply, khPortColor]
                have hdiv : (p + 4) / 4 = p / 4 + 1 := by omega
                have hmod : (p + 4) % 2 = p % 2 := by omega
                rw [hdiv, hmod]
                rfl
              rw [h_flt]
              apply List.map_congr_left
              intro p _
              simp only [Function.comp_apply, diagramAllArcsFlat, List.flatMap_cons]
              change (diagramAllArcsFlat ds).getD p 0 =
                ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat ds).getD (p + 4) 0
              simp [List.getD_eq_getElem?_getD]

  
  have h_req_nodup : ((List.range (2 * n)).map (· + 1)).Nodup :=
    List.Nodup.map (fun _ _ h => by omega) List.nodup_range

  have h_Pcol_inj : ∀ (col : Bool) (p q : ℕ),
      p < 4 * n → q < 4 * n →
      khPortColor csign p = col → khPortColor csign q = col →
      arcs.getD p 0 = arcs.getD q 0 → p = q := by
    intro col p q hp hq hcp hcq heq
    let Pcol := (List.range (4 * n)).filter (fun x => khPortColor csign x == col)
    have hP_nodup : Pcol.Nodup := List.Nodup.filter _ List.nodup_range
    have hmap_perm := h_col_perm col
    rw [h_colored_filter D csign col hcs_len] at hmap_perm
    have hmap_nodup : (Pcol.map (fun x => arcs.getD x 0)).Nodup :=
      (hmap_perm.nodup_iff).mpr h_req_nodup
    have hinj := (List.nodup_map_iff_inj_on hP_nodup).mp hmap_nodup
    have hp_mem : p ∈ Pcol := List.mem_filter.mpr ⟨List.mem_range.mpr hp, beq_iff_eq.mpr hcp⟩
    have hq_mem : q ∈ Pcol := List.mem_filter.mpr ⟨List.mem_range.mpr hq, beq_iff_eq.mpr hcq⟩
    exact hinj p hp_mem q hq_mem heq

  have h_Pcol_exists : ∀ (col : Bool) (p : ℕ), p < 4 * n →
      ∃ q < 4 * n, khPortColor csign q = col ∧ arcs.getD q 0 = arcs.getD p 0 := by
    intro col p hp
    let c0 := khPortColor csign p
    let P0 := (List.range (4 * n)).filter (fun x => khPortColor csign x == c0)
    let Pcol := (List.range (4 * n)).filter (fun x => khPortColor csign x == col)
    have hp_mem : p ∈ P0 := List.mem_filter.mpr ⟨List.mem_range.mpr hp, beq_iff_eq.mpr rfl⟩
    have hlbl_in0 : arcs.getD p 0 ∈ P0.map (fun x => arcs.getD x 0) :=
      List.mem_map_of_mem hp_mem
    have hp0 := h_col_perm c0
    rw [h_colored_filter D csign c0 hcs_len] at hp0
    have hlbl_req : arcs.getD p 0 ∈ (List.range (2 * n)).map (· + 1) := hp0.mem_iff.mp hlbl_in0
    have hp1 := h_col_perm col
    rw [h_colored_filter D csign col hcs_len] at hp1
    have hlbl_in1 : arcs.getD p 0 ∈ Pcol.map (fun x => arcs.getD x 0) := hp1.mem_iff.mpr hlbl_req
    obtain ⟨q, hq_mem, hq_eq⟩ := List.mem_map.mp hlbl_in1
    obtain ⟨hq_rng, hq_col⟩ := List.mem_filter.mp hq_mem
    exact ⟨q, List.mem_range.mp hq_rng, beq_iff_eq.mp hq_col, hq_eq⟩

  have h_sigmaArc_partner : ∀ p < 4 * n,
      ∃ q₀ < 4 * n, q₀ ≠ p ∧ khPortColor csign q₀ = !khPortColor csign p ∧
        arcs.getD q₀ 0 = arcs.getD p 0 ∧
        (∀ q < 4 * n, q ≠ p → (arcs.getD q 0 = arcs.getD p 0 ↔ q = q₀)) := by
    intro p hp
    let c0 := khPortColor csign p
    obtain ⟨q₀, hq₀_lt, hq₀_col, hq₀_eq⟩ := h_Pcol_exists (!c0) p hp
    have hq₀_ne : q₀ ≠ p := by
      intro heq
      subst heq
      change khPortColor csign q₀ = !khPortColor csign q₀ at hq₀_col
      cases khPortColor csign q₀ <;> simp at hq₀_col
    refine ⟨q₀, hq₀_lt, hq₀_ne, hq₀_col, hq₀_eq, fun q hq hq_ne => ?_⟩
    constructor
    · intro h_eq
      by_cases hqc : khPortColor csign q = c0
      · exact absurd (h_Pcol_inj c0 q p hq hp hqc rfl h_eq) hq_ne
      · have hqc' : khPortColor csign q = !c0 := by
          revert hqc; cases khPortColor csign q <;> cases c0 <;> simp
        exact h_Pcol_inj (!c0) q q₀ hq hq₀_lt hqc' hq₀_col (h_eq.trans hq₀_eq.symm)
    · rintro rfl
      exact hq₀_eq

  have h_sigmaArc : ∀ p < 4 * n,
      sigmaArcFlat D p < 4 * n ∧
      sigmaArcFlat D p ≠ p ∧
      khPortColor csign (sigmaArcFlat D p) = !khPortColor csign p ∧
      arcs.getD (sigmaArcFlat D p) 0 = arcs.getD p 0 ∧
      sigmaArcFlat D (sigmaArcFlat D p) = p := by
    have h_eval : ∀ p < 4 * n, ∀ q₀ < 4 * n, q₀ ≠ p →
        arcs.getD q₀ 0 = arcs.getD p 0 →
        (∀ q < 4 * n, q ≠ p → (arcs.getD q 0 = arcs.getD p 0 ↔ q = q₀)) →
        sigmaArcFlat D p = q₀ := by
      intro p _ q₀ hq₀_lt hq₀_ne hq₀_eq h_uniq
      unfold sigmaArcFlat
      dsimp only
      let pred : ℕ → Bool := fun q => (q != p) && (arcs.getD q 0 == arcs.getD p 0)
      have h_pred_q0 : pred q₀ = true := by
        simp only [pred, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
        exact ⟨hq₀_ne, hq₀_eq⟩
      cases hfind : (List.range (4 * n)).find? pred with
      | none =>
          have hnone := List.find?_eq_none.mp hfind q₀ (List.mem_range.mpr hq₀_lt)
          exact absurd h_pred_q0 hnone
      | some q' =>
          have hq'_lt : q' < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hq'_pr : pred q' = true := List.find?_some hfind
          simp only [pred, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hq'_pr
          exact (h_uniq q' hq'_lt hq'_pr.1).mp hq'_pr.2
    intro p hp
    obtain ⟨q₀, hq₀_lt, hq₀_ne, hq₀_col, hq₀_eq, h_uniq⟩ := h_sigmaArc_partner p hp
    have h_sp : sigmaArcFlat D p = q₀ := h_eval p hp q₀ hq₀_lt hq₀_ne hq₀_eq h_uniq
    obtain ⟨q₁, hq₁_lt, hq₁_ne, _, hq₁_eq, h_uniq₁⟩ := h_sigmaArc_partner q₀ hq₀_lt
    have hp_eq_q1 : p = q₁ := (h_uniq₁ p hp hq₀_ne.symm).mp hq₀_eq.symm
    have h_sq0 : sigmaArcFlat D q₀ = p := by
      rw [h_eval q₀ hq₀_lt q₁ hq₁_lt hq₁_ne hq₁_eq h_uniq₁, ← hp_eq_q1]
    rw [h_sp]
    exact ⟨hq₀_lt, hq₀_ne, hq₀_col, hq₀_eq, h_sq0⟩

  
  have h_sigmaRes : ∀ (v : List Bool) (p : ℕ), p < 4 * n →
      sigmaResFlat v p < 4 * n ∧
      (sigmaResFlat v p) / 4 = p / 4 ∧
      sigmaResFlat v (sigmaResFlat v p) = p ∧
      khPortColor csign (sigmaResFlat v p) = !khPortColor csign p := by
    intro v p hp
    have hr : p / 4 < n := by omega
    have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    unfold sigmaResFlat khPortColor
    dsimp only
    rcases hj with hj0 | hj1 | hj2 | hj3
    · have hp_eq : 4 * (p / 4) + 0 = p := by omega
      cases hb : v.getD (p / 4) false
      · have h1 : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
        have h2 : (4 * (p / 4) + 1) % 4 = 1 := by omega
        have h3 : (4 * (p / 4) + 1) % 2 = 1 := by omega
        have h4 : p % 2 = 0 := by omega
        simp only [hj0, hb, Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h4]
        refine ⟨by omega, trivial, hp_eq, ?_⟩
        cases csign.getD (p / 4) false <;> rfl
      · have h1 : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
        have h2 : (4 * (p / 4) + 3) % 4 = 3 := by omega
        have h3 : (4 * (p / 4) + 3) % 2 = 1 := by omega
        have h4 : p % 2 = 0 := by omega
        simp only [hj0, hb, ↓reduceIte, h1, h2, h3, h4]
        refine ⟨by omega, trivial, hp_eq, ?_⟩
        cases csign.getD (p / 4) false <;> rfl
    · have hp_eq : 4 * (p / 4) + 1 = p := by omega
      cases hb : v.getD (p / 4) false
      · have h1 : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
        have h2 : (4 * (p / 4) + 0) % 4 = 0 := by omega
        have h3 : (4 * (p / 4) + 0) % 2 = 0 := by omega
        have h4 : p % 2 = 1 := by omega
        simp only [hj1, hb, Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h4]
        refine ⟨by omega, trivial, hp_eq, ?_⟩
        cases csign.getD (p / 4) false <;> rfl
      · have h1 : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
        have h2 : (4 * (p / 4) + 2) % 4 = 2 := by omega
        have h3 : (4 * (p / 4) + 2) % 2 = 0 := by omega
        have h4 : p % 2 = 1 := by omega
        simp only [hj1, hb, ↓reduceIte, h1, h2, h3, h4]
        refine ⟨by omega, trivial, hp_eq, ?_⟩
        cases csign.getD (p / 4) false <;> rfl
    · have hp_eq : 4 * (p / 4) + 2 = p := by omega
      cases hb : v.getD (p / 4) false
      · have h1 : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
        have h2 : (4 * (p / 4) + 3) % 4 = 3 := by omega
        have h3 : (4 * (p / 4) + 3) % 2 = 1 := by omega
        have h4 : p % 2 = 0 := by omega
        simp only [hj2, hb, Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h4]
        refine ⟨by omega, trivial, hp_eq, ?_⟩
        cases csign.getD (p / 4) false <;> rfl
      · have h1 : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
        have h2 : (4 * (p / 4) + 1) % 4 = 1 := by omega
        have h3 : (4 * (p / 4) + 1) % 2 = 1 := by omega
        have h4 : p % 2 = 0 := by omega
        simp only [hj2, hb, ↓reduceIte, h1, h2, h3, h4]
        refine ⟨by omega, trivial, hp_eq, ?_⟩
        cases csign.getD (p / 4) false <;> rfl
    · have hp_eq : 4 * (p / 4) + 3 = p := by omega
      cases hb : v.getD (p / 4) false
      · have h1 : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
        have h2 : (4 * (p / 4) + 2) % 4 = 2 := by omega
        have h3 : (4 * (p / 4) + 2) % 2 = 0 := by omega
        have h4 : p % 2 = 1 := by omega
        simp only [hj3, hb, Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h4]
        refine ⟨by omega, trivial, hp_eq, ?_⟩
        cases csign.getD (p / 4) false <;> rfl
      · have h1 : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
        have h2 : (4 * (p / 4) + 0) % 4 = 0 := by omega
        have h3 : (4 * (p / 4) + 0) % 2 = 0 := by omega
        have h4 : p % 2 = 1 := by omega
        simp only [hj3, hb, ↓reduceIte, h1, h2, h3, h4]
        refine ⟨by omega, trivial, hp_eq, ?_⟩
        cases csign.getD (p / 4) false <;> rfl

  
  have h_mem_dedup : ∀ (xs : List ℕ) (x : ℕ), x ∈ dedupNat xs ↔ x ∈ xs := by
    intro xs
    induction xs with
    | nil => intro x; rfl
    | cons y ys ih =>
        intro x
        unfold dedupNat
        dsimp only
        by_cases hc : (dedupNat ys).contains y = true
        · rw [if_pos hc, ih x]
          have hy : y ∈ ys := (ih y).mp (List.contains_iff_mem.mp hc)
          simp only [List.mem_cons]
          exact ⟨fun h => Or.inr h, fun h => h.elim (fun hxy => hxy ▸ hy) id⟩
        · rw [if_neg hc]
          simp [ih x]

  have h_mem_step : ∀ (v : List Bool) (L : List ℕ) (x : ℕ),
      x ∈ leeStepPortFlat D v L ↔
        x ∈ L ∨ (∃ y ∈ L, sigmaArcFlat D y = x) ∨ (∃ y ∈ L, sigmaResFlat v y = x) := by
    intro v L x
    unfold leeStepPortFlat
    rw [h_mem_dedup]
    simp only [List.append_assoc, List.mem_append, List.mem_map]

  have h_circle_lfp : ∀ (v : List Bool) (p : ℕ), p < 4 * n →
      p ∈ circleOfFlat D v p ∧
      (∀ x ∈ circleOfFlat D v p,
        x < 4 * n ∧
        sigmaArcFlat D x ∈ circleOfFlat D v p ∧
        sigmaResFlat v x ∈ circleOfFlat D v p) ∧
      (∀ S : _root_.Set ℕ, p ∈ S →
        (∀ x ∈ S, x < 4 * n → sigmaArcFlat D x ∈ S ∧ sigmaResFlat v x ∈ S) →
        ∀ x ∈ circleOfFlat D v p, x ∈ S) := by
    intro v p hp
    let F := leeStepPortFlat D v
    have hF_ext : ∀ A B : List ℕ, A.toFinset = B.toFinset → (F A).toFinset = (F B).toFinset := by
      intro A B hAB
      ext x
      have hmem : ∀ y, y ∈ A ↔ y ∈ B := fun y => by
        simpa only [List.mem_toFinset] using Finset.ext_iff.mp hAB y
      simp only [List.mem_toFinset]
      rw [h_mem_step v A x, h_mem_step v B x]
      simp only [hmem]
    have h_iter_props : ∀ k : ℕ,
        p ∈ (F^[k]) [p] ∧
        (∀ x ∈ (F^[k]) [p], x < 4 * n) ∧
        ((F^[k]) [p]).toFinset ⊆ ((F^[k + 1]) [p]).toFinset ∧
        (∀ S : _root_.Set ℕ, p ∈ S →
          (∀ x ∈ S, x < 4 * n → sigmaArcFlat D x ∈ S ∧ sigmaResFlat v x ∈ S) →
          ∀ x ∈ (F^[k]) [p], x ∈ S) := by
      intro k
      induction k with
      | zero =>
          refine ⟨List.mem_singleton_self p, ?_, ?_, ?_⟩
          · intro x hx; rw [List.mem_singleton.mp hx]; exact hp
          · intro x hx
            simp only [Function.iterate_zero_apply, List.mem_toFinset] at hx ⊢
            exact (h_mem_step v [p] x).mpr (Or.inl hx)
          · intro S hpS _ x hx
            rw [List.mem_singleton.mp hx]; exact hpS
      | succ k ih =>
          obtain ⟨hp_k, hlt_k, _, hlfp_k⟩ := ih
          have h_step_eq : ∀ m, (F^[m + 1]) [p] = F ((F^[m]) [p]) :=
            fun m => Function.iterate_succ_apply' F m [p]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [h_step_eq k]
            exact (h_mem_step v _ p).mpr (Or.inl hp_k)
          · intro x hx
            rw [h_step_eq k, h_mem_step] at hx
            rcases hx with hxL | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
            · exact hlt_k x hxL
            · exact (h_sigmaArc y (hlt_k y hy)).1
            · exact (h_sigmaRes v y (hlt_k y hy)).1
          · intro x hx
            rw [List.mem_toFinset] at hx ⊢
            rw [h_step_eq (k + 1)]
            exact (h_mem_step v _ x).mpr (Or.inl hx)
          · intro S hpS hS x hx
            rw [h_step_eq k, h_mem_step] at hx
            rcases hx with hxL | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
            · exact hlfp_k S hpS hS x hxL
            · exact (hS y (hlfp_k S hpS hS y hy) (hlt_k y hy)).1
            · exact (hS y (hlfp_k S hpS hS y hy) (hlt_k y hy)).2
    have h_stab : ∃ t < 4 * n, ((F^[t]) [p]).toFinset = ((F^[t + 1]) [p]).toFinset := by
      by_contra h_nostab
      push_neg at h_nostab
      have h_card_lb : ∀ t ≤ 4 * n, 1 + t ≤ (((F^[t]) [p]).toFinset).card := by
        intro t ht
        induction t with
        | zero => simp
        | succ t iht =>
            have hsub := (h_iter_props t).2.2.1
            have hne := h_nostab t (by omega)
            have hlt : (((F^[t]) [p]).toFinset).card < (((F^[t + 1]) [p]).toFinset).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
            have := iht (by omega)
            omega
      have h_ub : (((F^[4 * n]) [p]).toFinset).card ≤ (Finset.range (4 * n)).card := by
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_range.mpr ((h_iter_props (4 * n)).2.1 x (List.mem_toFinset.mp hx))
      have h_lb := h_card_lb (4 * n) (le_refl _)
      rw [Finset.card_range] at h_ub
      omega
    obtain ⟨t, ht_lt, ht_eq⟩ := h_stab
    have h_stab_from : ∀ d : ℕ,
        ((F^[t + d]) [p]).toFinset = ((F^[t + d + 1]) [p]).toFinset := by
      intro d
      induction d with
      | zero => simpa using ht_eq
      | succ d ihd =>
          have h1 : (F^[t + (d + 1)]) [p] = F ((F^[t + d]) [p]) := by
            rw [← Nat.add_assoc, Function.iterate_succ_apply']
          have h2 : (F^[t + (d + 1) + 1]) [p] = F ((F^[t + d + 1]) [p]) := by
            rw [Function.iterate_succ_apply', Nat.add_assoc]
          rw [h1, h2]
          exact hF_ext _ _ ihd
    have h_4n_eq : ((F^[4 * n]) [p]).toFinset = ((F^[4 * n + 1]) [p]).toFinset := by
      have hd : t + (4 * n - t) = 4 * n := by omega
      have := h_stab_from (4 * n - t)
      rwa [hd] at this
    have h_step_4n : (F^[4 * n + 1]) [p] = F (circleOfFlat D v p) :=
      Function.iterate_succ_apply' F (4 * n) [p]
    refine ⟨(h_iter_props (4 * n)).1, ?_, (h_iter_props (4 * n)).2.2.2⟩
    intro x hx
    have hx_lt := (h_iter_props (4 * n)).2.1 x hx
    have h_mem_F : ∀ z ∈ F (circleOfFlat D v p), z ∈ circleOfFlat D v p := by
      intro z hz
      have hz' : z ∈ ((F^[4 * n + 1]) [p]).toFinset := by
        rw [h_step_4n]; exact List.mem_toFinset.mpr hz
      rw [← h_4n_eq] at hz'
      exact List.mem_toFinset.mp hz'
    refine ⟨hx_lt, ?_, ?_⟩
    · exact h_mem_F _ ((h_mem_step v _ _).mpr (Or.inr (Or.inl ⟨x, hx, rfl⟩)))
    · exact h_mem_F _ ((h_mem_step v _ _).mpr (Or.inr (Or.inr ⟨x, hx, rfl⟩)))

  have h_same_iff : ∀ (v : List Bool) (p q : ℕ),
      sameCircleFlat D v p q = true ↔ q ∈ circleOfFlat D v p :=
    fun _ _ _ => List.contains_iff_mem

  have h_same_refl : ∀ (v : List Bool) (p : ℕ), p < 4 * n → sameCircleFlat D v p p = true :=
    fun v p hp => (h_same_iff v p p).mpr (h_circle_lfp v p hp).1

  have h_same_trans : ∀ (v : List Bool) (p q w : ℕ), p < 4 * n →
      sameCircleFlat D v p q = true → sameCircleFlat D v q w = true →
      sameCircleFlat D v p w = true := by
    intro v p q w hp hpq hqw
    rw [h_same_iff] at hpq hqw ⊢
    have hq_lt : q < 4 * n := ((h_circle_lfp v p hp).2.1 q hpq).1
    refine (h_circle_lfp v q hq_lt).2.2 {x | x ∈ circleOfFlat D v p} hpq ?_ w hqw
    intro x hx _
    exact ⟨((h_circle_lfp v p hp).2.1 x hx).2.1, ((h_circle_lfp v p hp).2.1 x hx).2.2⟩

  have h_same_symm : ∀ (v : List Bool) (p q : ℕ), p < 4 * n → q < 4 * n →
      sameCircleFlat D v p q = sameCircleFlat D v q p := by
    have h_imp : ∀ (v : List Bool) (p q : ℕ), p < 4 * n → q < 4 * n →
        q ∈ circleOfFlat D v p → p ∈ circleOfFlat D v q := by
      intro v p q hp hq hpq
      by_contra hnot
      let S : _root_.Set ℕ := {x | x < 4 * n ∧ x ∉ circleOfFlat D v q}
      have hpS : p ∈ S := ⟨hp, hnot⟩
      have hS_cl : ∀ x ∈ S, x < 4 * n → sigmaArcFlat D x ∈ S ∧ sigmaResFlat v x ∈ S := by
        intro x ⟨hx_lt, hx_not⟩ _
        constructor
        · refine ⟨(h_sigmaArc x hx_lt).1, fun h_in => hx_not ?_⟩
          have := ((h_circle_lfp v q hq).2.1 _ h_in).2.1
          rwa [(h_sigmaArc x hx_lt).2.2.2.2] at this
        · refine ⟨(h_sigmaRes v x hx_lt).1, fun h_in => hx_not ?_⟩
          have := ((h_circle_lfp v q hq).2.1 _ h_in).2.2
          rwa [(h_sigmaRes v x hx_lt).2.2.1] at this
      have hqS := (h_circle_lfp v p hp).2.2 S hpS hS_cl q hpq
      exact hqS.2 (h_circle_lfp v q hq).1
    intro v p q hp hq
    cases h1 : sameCircleFlat D v p q <;> cases h2 : sameCircleFlat D v q p
    · rfl
    · exfalso
      have := (h_same_iff v p q).mpr (h_imp v q p hq hp ((h_same_iff v q p).mp h2))
      rw [h1] at this; cases this
    · exfalso
      have := (h_same_iff v q p).mpr (h_imp v p q hp hq ((h_same_iff v p q).mp h1))
      rw [h2] at this; cases this
    · rfl

  have h_same_row_eq : ∀ (v : List Bool) (p q : ℕ), p < 4 * n → q < 4 * n →
      sameCircleFlat D v p q = true →
      (fun x => sameCircleFlat D v p x) = (fun x => sameCircleFlat D v q x) := by
    intro v p q hp hq hpq
    funext x
    by_cases hx : x < 4 * n
    · cases hqx : sameCircleFlat D v q x
      · cases hpx : sameCircleFlat D v p x
        · rfl
        · have hqp : sameCircleFlat D v q p = true := by rwa [h_same_symm v q p hq hp]
          have := h_same_trans v q p x hq hqp hpx
          rw [hqx] at this; cases this
      · rw [h_same_trans v p q x hp hpq hqx]
    · have h1 : sameCircleFlat D v p x = false := by
        rw [Bool.eq_false_iff]; intro h_in
        exact hx ((h_circle_lfp v p hp).2.1 x ((h_same_iff v p x).mp h_in)).1
      have h2 : sameCircleFlat D v q x = false := by
        rw [Bool.eq_false_iff]; intro h_in
        exact hx ((h_circle_lfp v q hq).2.1 x ((h_same_iff v q x).mp h_in)).1
      rw [h1, h2]

  have h_reps_spec : ∀ v : List Bool,
      (circleRepsFlat D v).Nodup ∧
      (∀ r ∈ circleRepsFlat D v, r < 4 * n) ∧
      (∀ r₁ ∈ circleRepsFlat D v, ∀ r₂ ∈ circleRepsFlat D v, r₁ ≠ r₂ →
        sameCircleFlat D v r₁ r₂ = false) ∧
      (∀ q < 4 * n, ∃ r ∈ circleRepsFlat D v, sameCircleFlat D v r q = true) := by
    intro v
    refine ⟨List.Nodup.filter _ List.nodup_range, ?_, ?_, ?_⟩
    · intro r hr
      exact List.mem_range.mp (List.mem_filter.mp hr).1
    · intro r₁ hr₁ r₂ hr₂ hne
      rw [Bool.eq_false_iff]
      intro hsame
      obtain ⟨hr₁_rng, hf₁⟩ := List.mem_filter.mp hr₁
      obtain ⟨hr₂_rng, hf₂⟩ := List.mem_filter.mp hr₂
      rw [beq_iff_eq] at hf₁ hf₂
      rw [h_same_row_eq v r₁ r₂ (List.mem_range.mp hr₁_rng) (List.mem_range.mp hr₂_rng) hsame,
        hf₂] at hf₁
      exact hne (Option.some.inj hf₁).symm
    · intro q hq
      cases hfind : (List.range (4 * n)).find? (fun x => sameCircleFlat D v q x) with
      | none =>
          have := List.find?_eq_none.mp hfind q (List.mem_range.mpr hq)
          exact absurd (h_same_refl v q hq) this
      | some r₀ =>
          have hr₀_lt : r₀ < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hqr₀ : sameCircleFlat D v q r₀ = true := List.find?_some hfind
          have hr₀q : sameCircleFlat D v r₀ q = true := by
            rwa [h_same_symm v r₀ q hr₀_lt hq]
          refine ⟨r₀, List.mem_filter.mpr ⟨List.mem_range.mpr hr₀_lt, ?_⟩, hr₀q⟩
          rw [beq_iff_eq, h_same_row_eq v r₀ q hr₀_lt hq hr₀q]
          exact hfind

  
  have h_valid_iff : ∀ v f : List Bool,
      isValidLeeGen D (v, f) = true ↔
        (v.length = n ∧ f.length = 4 * n ∧
          ∀ p < 4 * n, ∀ x ∈ circleOfFlat D v p, f.getD x false = f.getD p false) := by
    intro v f
    unfold isValidLeeGen
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    constructor
    · rintro ⟨⟨hv, hf⟩, hall⟩
      refine ⟨hv, hf, fun p hp x hx => ?_⟩
      let S : _root_.Set ℕ := {z | z < 4 * n ∧ f.getD z false = f.getD p false}
      have hpS : p ∈ S := ⟨hp, rfl⟩
      have hS_cl : ∀ z ∈ S, z < 4 * n → sigmaArcFlat D z ∈ S ∧ sigmaResFlat v z ∈ S := by
        intro z ⟨hz_lt, hz_eq⟩ _
        obtain ⟨ha_eq, hr_eq⟩ := hall z hz_lt
        exact ⟨⟨(h_sigmaArc z hz_lt).1, ha_eq.trans hz_eq⟩,
               ⟨(h_sigmaRes v z hz_lt).1, hr_eq.trans hz_eq⟩⟩
      exact ((h_circle_lfp v p hp).2.2 S hpS hS_cl x hx).2
    · rintro ⟨hv, hf, hconst⟩
      refine ⟨⟨hv, hf⟩, fun p hp => ?_⟩
      have hp_c := (h_circle_lfp v p hp).1
      exact ⟨hconst p hp _ ((h_circle_lfp v p hp).2.1 p hp_c).2.1,
             hconst p hp _ ((h_circle_lfp v p hp).2.1 p hp_c).2.2⟩

  have h_setLbl_len : ∀ C b f, (setCircleLabelFlat n C b f).length = 4 * n := by
    intro C b f
    simp [setCircleLabelFlat]

  have h_setLbl_getD : ∀ C b f p, p < 4 * n →
      (setCircleLabelFlat n C b f).getD p false = if p ∈ C then b else f.getD p false := by
    intro C b f p hp
    unfold setCircleLabelFlat
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp,
      Option.map_some, Option.getD_some, List.contains_iff_mem]

  let foldLbl (v : List Bool) (rs : List ℕ) : List (List Bool) :=
    rs.foldr
      (fun rep acc =>
        let c := circleOfFlat D v rep
        acc.map (fun f => setCircleLabelFlat n c false f) ++
        acc.map (fun f => setCircleLabelFlat n c true f))
      [List.replicate (4 * n) false]

  have h_foldLbl_spec : ∀ (v : List Bool) (rs : List ℕ),
      rs.Nodup →
      (∀ r ∈ rs, r < 4 * n) →
      (∀ r₁ ∈ rs, ∀ r₂ ∈ rs, r₁ ≠ r₂ → sameCircleFlat D v r₁ r₂ = false) →
      (foldLbl v rs).Nodup ∧
      (∀ f : List Bool, f ∈ foldLbl v rs ↔
        f.length = 4 * n ∧
        (∀ r ∈ rs, ∀ x ∈ circleOfFlat D v r, f.getD x false = f.getD r false) ∧
        (∀ p < 4 * n, (∀ r ∈ rs, p ∉ circleOfFlat D v r) → f.getD p false = false)) ∧
      (∀ Φ : Bool → ℕ → ℚ,
        ((foldLbl v rs).map (fun κ => (rs.map (fun p => Φ (κ.getD p false) p)).prod)).sum =
          (rs.map (fun p => Φ false p + Φ true p)).prod) := by
    intro v rs h_nd h_lt h_disj
    induction rs with
    | nil =>
        refine ⟨List.nodup_singleton _, fun f => ?_, fun Φ => by simp [foldLbl]⟩
        simp only [foldLbl, List.foldr_nil, List.mem_singleton, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, true_and]
        constructor
        · rintro rfl
          refine ⟨List.length_replicate, fun p hp => ?_⟩
          simp [List.getD_eq_getElem?_getD, hp]
        · rintro ⟨hlen, hzero⟩
          apply h_ext_getD false (hlen.trans List.length_replicate.symm)
          intro p hp
          rw [hlen] at hp
          rw [hzero p hp trivial]
          simp [List.getD_eq_getElem?_getD, hp]
    | cons r rs ih =>
        obtain ⟨hr_notin, hrs_nd⟩ := List.nodup_cons.mp h_nd
        have hr_lt : r < 4 * n := h_lt r List.mem_cons_self
        have hrs_lt : ∀ r' ∈ rs, r' < 4 * n := fun r' hr' => h_lt r' (List.mem_cons_of_mem r hr')
        have hrs_disj : ∀ r₁ ∈ rs, ∀ r₂ ∈ rs, r₁ ≠ r₂ → sameCircleFlat D v r₁ r₂ = false :=
          fun r₁ h₁ r₂ h₂ hne => h_disj r₁ (List.mem_cons_of_mem r h₁) r₂ (List.mem_cons_of_mem r h₂) hne
        obtain ⟨ih_nd, ih_mem, ih_prod⟩ := ih hrs_nd hrs_lt hrs_disj
        let c := circleOfFlat D v r
        have hc_disj_rs : ∀ r' ∈ rs, ∀ x ∈ c, x ∉ circleOfFlat D v r' := by
          intro r' hr' x hxc hxr'
          have hne : r ≠ r' := fun heq => hr_notin (heq ▸ hr')
          have hx_lt : x < 4 * n := ((h_circle_lfp v r hr_lt).2.1 x hxc).1
          have h1 : sameCircleFlat D v r x = true := (h_same_iff v r x).mpr hxc
          have h2 : sameCircleFlat D v x r' = true := by
            rw [h_same_symm v x r' hx_lt (hrs_lt r' hr')]
            exact (h_same_iff v r' x).mpr hxr'
          have := h_same_trans v r x r' hr_lt h1 h2
          rw [h_disj r List.mem_cons_self r' (List.mem_cons_of_mem r hr') hne] at this
          cases this
        have h_retract : ∀ f ∈ foldLbl v rs, ∀ b : Bool,
            setCircleLabelFlat n c false (setCircleLabelFlat n c b f) = f := by
          intro f hf b
          obtain ⟨hflen, _, hf0⟩ := (ih_mem f).mp hf
          apply h_ext_getD false ((h_setLbl_len _ _ _).trans hflen.symm)
          intro p hp
          rw [h_setLbl_len] at hp
          rw [h_setLbl_getD c false _ p hp, h_setLbl_getD c b f p hp]
          split_ifs with hpc
          · symm
            exact hf0 p hp (fun r' hr' => hc_disj_rs r' hr' p hpc)
          · rfl
        have hr_in_c : r ∈ c := (h_circle_lfp v r hr_lt).1
        refine ⟨?_, ?_, ?_⟩
        · simp only [foldLbl, List.foldr_cons]
          have h_inj_b : ∀ b : Bool, ((foldLbl v rs).map (setCircleLabelFlat n c b)).Nodup := by
            intro b
            refine List.Nodup.map_on (fun f₁ hf₁ f₂ hf₂ heq => ?_) ih_nd
            rw [← h_retract f₁ hf₁ b, ← h_retract f₂ hf₂ b, heq]
          refine List.Nodup.append (h_inj_b false) (h_inj_b true) ?_
          rw [List.disjoint_left]
          intro g hgF hgT
          obtain ⟨f₁, _, rfl⟩ := List.mem_map.mp hgF
          obtain ⟨f₂, _, heq⟩ := List.mem_map.mp hgT
          have hget : (setCircleLabelFlat n c true f₂).getD r false =
              (setCircleLabelFlat n c false f₁).getD r false :=
            congr_arg (fun l => l.getD r false) heq
          rw [h_setLbl_getD c true f₂ r hr_lt, h_setLbl_getD c false f₁ r hr_lt,
            if_pos hr_in_c, if_pos hr_in_c] at hget
          cases hget
        · intro g
          simp only [foldLbl, List.foldr_cons, List.mem_append, List.mem_map]
          constructor
          · rintro (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
            · obtain ⟨hflen, hf_c, hf_0⟩ := (ih_mem f).mp hf
              refine ⟨h_setLbl_len _ _ _, ?_, ?_⟩
              · intro r' hr' x hx
                have hx_lt : x < 4 * n := ((h_circle_lfp v r' (h_lt r' hr')).2.1 x hx).1
                rcases List.mem_cons.mp hr' with rfl | hr'_rs
                · rw [h_setLbl_getD c false f x hx_lt, h_setLbl_getD c false f r' hr_lt,
                    if_pos hx, if_pos hr_in_c]
                · have hr'_lt := hrs_lt r' hr'_rs
                  rw [h_setLbl_getD c false f x hx_lt, h_setLbl_getD c false f r' hr'_lt,
                    if_neg (fun hxc => hc_disj_rs r' hr'_rs x hxc hx),
                    if_neg (fun hrc => hc_disj_rs r' hr'_rs r' hrc (h_circle_lfp v r' hr'_lt).1)]
                  exact hf_c r' hr'_rs x hx
              · intro p hp hp_out
                rw [h_setLbl_getD c false f p hp]
                split_ifs with hpc
                · rfl
                · exact hf_0 p hp (fun r' hr' => hp_out r' (List.mem_cons_of_mem r hr'))
            · obtain ⟨hflen, hf_c, hf_0⟩ := (ih_mem f).mp hf
              refine ⟨h_setLbl_len _ _ _, ?_, ?_⟩
              · intro r' hr' x hx
                have hx_lt : x < 4 * n := ((h_circle_lfp v r' (h_lt r' hr')).2.1 x hx).1
                rcases List.mem_cons.mp hr' with rfl | hr'_rs
                · rw [h_setLbl_getD c true f x hx_lt, h_setLbl_getD c true f r' hr_lt,
                    if_pos hx, if_pos hr_in_c]
                · have hr'_lt := hrs_lt r' hr'_rs
                  rw [h_setLbl_getD c true f x hx_lt, h_setLbl_getD c true f r' hr'_lt,
                    if_neg (fun hxc => hc_disj_rs r' hr'_rs x hxc hx),
                    if_neg (fun hrc => hc_disj_rs r' hr'_rs r' hrc (h_circle_lfp v r' hr'_lt).1)]
                  exact hf_c r' hr'_rs x hx
              · intro p hp hp_out
                rw [h_setLbl_getD c true f p hp, if_neg (hp_out r List.mem_cons_self)]
                exact hf_0 p hp (fun r' hr' => hp_out r' (List.mem_cons_of_mem r hr'))
          · rintro ⟨hglen, hg_c, hg_0⟩
            let f := setCircleLabelFlat n c false g
            have hf_mem : f ∈ foldLbl v rs := by
              rw [ih_mem]
              refine ⟨h_setLbl_len _ _ _, ?_, ?_⟩
              · intro r' hr' x hx
                have hr'_lt := hrs_lt r' hr'
                have hx_lt := ((h_circle_lfp v r' hr'_lt).2.1 x hx).1
                dsimp only [f]
                rw [h_setLbl_getD c false g x hx_lt, h_setLbl_getD c false g r' hr'_lt,
                  if_neg (fun hxc => hc_disj_rs r' hr' x hxc hx),
                  if_neg (fun hrc => hc_disj_rs r' hr' r' hrc (h_circle_lfp v r' hr'_lt).1)]
                exact hg_c r' (List.mem_cons_of_mem r hr') x hx
              · intro p hp hp_out
                dsimp only [f]
                rw [h_setLbl_getD c false g p hp]
                split_ifs with hpc
                · rfl
                · exact hg_0 p hp (fun r' hr' => by
                    rcases List.mem_cons.mp hr' with rfl | hr'_rs
                    · exact hpc
                    · exact hp_out r' hr'_rs)
            have h_rec : setCircleLabelFlat n c (g.getD r false) f = g := by
              apply h_ext_getD false ((h_setLbl_len _ _ _).trans hglen.symm)
              intro p hp
              rw [h_setLbl_len] at hp
              rw [h_setLbl_getD c (g.getD r false) f p hp]
              split_ifs with hpc
              · exact (hg_c r List.mem_cons_self p hpc).symm
              · dsimp only [f]
                rw [h_setLbl_getD c false g p hp, if_neg hpc]
            cases hb : g.getD r false
            · rw [hb] at h_rec
              exact Or.inl ⟨f, hf_mem, h_rec⟩
            · rw [hb] at h_rec
              exact Or.inr ⟨f, hf_mem, h_rec⟩
        · intro Φ
          simp only [foldLbl, List.foldr_cons, List.map_append, List.sum_append, List.map_map]
          have h_term : ∀ (b : Bool) (κ : List Bool),
              ((r :: rs).map (fun p => Φ ((setCircleLabelFlat n c b κ).getD p false) p)).prod =
                Φ b r * (rs.map (fun p => Φ (κ.getD p false) p)).prod := by
            intro b κ
            simp only [List.map_cons, List.prod_cons]
            rw [h_setLbl_getD c b κ r hr_lt, if_pos hr_in_c]
            congr 1
            congr 1
            apply List.map_congr_left
            intro p hp_rs
            have hp_lt := hrs_lt p hp_rs
            have hp_not_c : p ∉ c := fun hpc =>
              hc_disj_rs p hp_rs p hpc (h_circle_lfp v p hp_lt).1
            rw [h_setLbl_getD c b κ p hp_lt, if_neg hp_not_c]
          have hF : (List.map ((fun κ => ((r :: rs).map (fun p => Φ (κ.getD p false) p)).prod) ∘
              setCircleLabelFlat n c false) (foldLbl v rs)).sum =
              Φ false r * ((foldLbl v rs).map (fun κ => (rs.map (fun p => Φ (κ.getD p false) p)).prod)).sum := by
            simp only [Function.comp_def, h_term false, List.sum_map_mul_left]
          have hT : (List.map ((fun κ => ((r :: rs).map (fun p => Φ (κ.getD p false) p)).prod) ∘
              setCircleLabelFlat n c true) (foldLbl v rs)).sum =
              Φ true r * ((foldLbl v rs).map (fun κ => (rs.map (fun p => Φ (κ.getD p false) p)).prod)).sum := by
            simp only [Function.comp_def, h_term true, List.sum_map_mul_left]
          rw [hF, hT, ih_prod Φ, List.map_cons, List.prod_cons, add_mul]
  have h_allLbl_spec : ∀ v : List Bool,
      (allCircleLabelingsFlat D v).Nodup ∧
      (v.length = n → ∀ f : List Bool,
        f ∈ allCircleLabelingsFlat D v ↔ isValidLeeGen D (v, f) = true) ∧
      (∀ Φ : Bool → ℕ → ℚ,
        ((allCircleLabelingsFlat D v).map (fun κ =>
          ((circleRepsFlat D v).map (fun p => Φ (κ.getD p false) p)).prod)).sum =
          ((circleRepsFlat D v).map (fun p => Φ false p + Φ true p)).prod) := by
    intro v
    obtain ⟨hr_nd, hr_lt, hr_disj, hr_ex⟩ := h_reps_spec v
    obtain ⟨h_nd, h_mem, h_pr⟩ := h_foldLbl_spec v (circleRepsFlat D v) hr_nd hr_lt hr_disj
    refine ⟨h_nd, fun hv_len f => ?_, h_pr⟩
    change f ∈ foldLbl v (circleRepsFlat D v) ↔ _
    rw [h_mem, h_valid_iff]
    constructor
    · rintro ⟨hflen, hfc, _⟩
      refine ⟨hv_len, hflen, fun p hp x hx => ?_⟩
      obtain ⟨rep, hrep_mem, hrep_p⟩ := hr_ex p hp
      have hrep_lt := hr_lt rep hrep_mem
      have hp_in : p ∈ circleOfFlat D v rep := (h_same_iff v rep p).mp hrep_p
      have hx_in : x ∈ circleOfFlat D v rep :=
        (h_same_iff v rep x).mp (h_same_trans v rep p x hrep_lt hrep_p ((h_same_iff v p x).mpr hx))
      exact (hfc rep hrep_mem x hx_in).trans (hfc rep hrep_mem p hp_in).symm
    · rintro ⟨_, hflen, hconst⟩
      refine ⟨hflen, fun rep hrep x hx => hconst rep (hr_lt rep hrep) x hx, fun p hp hp_out => ?_⟩
      obtain ⟨rep, hrep_mem, hrep_p⟩ := hr_ex p hp
      exact absurd ((h_same_iff v rep p).mp hrep_p) (hp_out rep hrep_mem)

  have h_allBool_spec : ∀ k : ℕ,
      (allBoolLists k).Nodup ∧ (∀ v : List Bool, v ∈ allBoolLists k ↔ v.length = k) := by
    intro k
    induction k with
    | zero =>
        refine ⟨List.nodup_singleton _, fun v => ?_⟩
        simp [allBoolLists, List.length_eq_zero_iff]
    | succ k ih =>
        obtain ⟨ih_nd, ih_mem⟩ := ih
        unfold allBoolLists
        refine ⟨?_, fun v => ?_⟩
        · refine List.Nodup.append
            (List.Nodup.map (fun _ _ h => List.cons.inj h |>.2) ih_nd)
            (List.Nodup.map (fun _ _ h => List.cons.inj h |>.2) ih_nd) ?_
          rw [List.disjoint_left]
          intro xs hF hT
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hF
          obtain ⟨_, _, h⟩ := List.mem_map.mp hT
          cases h
        · simp only [List.mem_append, List.mem_map, ih_mem]
          cases v with
          | nil => simp
          | cons b bs =>
              cases b <;> simp

  have h_nodup_flatMap : ∀ {α β : Type} {xs : List α} {f : α → List β},
      xs.Nodup →
      (∀ x ∈ xs, (f x).Nodup) →
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ z ∈ f x, z ∉ f y) →
      (xs.flatMap f).Nodup := by
    intro α β xs f hxs hf hdisj
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
        obtain ⟨hx_notin, hxs_nd⟩ := List.nodup_cons.mp hxs
        simp only [List.flatMap_cons]
        refine List.Nodup.append (hf x List.mem_cons_self)
          (ih hxs_nd (fun y hy => hf y (List.mem_cons_of_mem x hy))
            (fun y₁ hy₁ y₂ hy₂ hne =>
              hdisj y₁ (List.mem_cons_of_mem x hy₁) y₂ (List.mem_cons_of_mem x hy₂) hne)) ?_
        rw [List.disjoint_left]
        intro z hzx hz_rest
        rw [List.mem_flatMap] at hz_rest
        obtain ⟨y, hy, hzy⟩ := hz_rest
        have hne : x ≠ y := fun heq => hx_notin (heq ▸ hy)
        exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hne z hzx hzy

  have h_allValid_spec :
      (allValidLeeGens D).Nodup ∧
      (∀ g : LeeGen, g ∈ allValidLeeGens D ↔ isValidLeeGen D g = true) := by
    obtain ⟨hb_nd, hb_mem⟩ := h_allBool_spec n
    unfold allValidLeeGens
    constructor
    · refine h_nodup_flatMap hb_nd (fun v _ => ?_) (fun v₁ _ v₂ _ hne g hg₁ hg₂ => ?_)
      · exact List.Nodup.map (fun _ _ h => Prod.mk.inj h |>.2) (h_allLbl_spec v).1
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg₁
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hg₂
        exact hne (Prod.mk.inj heq).1.symm
    · intro ⟨v, f⟩
      simp only [List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨v', hv'_mem, ⟨f', hf', heq⟩⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ((h_allLbl_spec v').2.1 ((hb_mem v').mp hv'_mem) f').mp hf'
      · intro hval
        have hv_len : v.length = n := ((h_valid_iff v f).mp hval).1
        exact ⟨v, (hb_mem v).mpr hv_len, f, ((h_allLbl_spec v).2.1 hv_len f).mpr hval, rfl⟩

  
  have h_surgery : ∀ (v : List Bool) (r : ℕ),
      v.length = n → r < n → v.getD r false = false →
      let v' := v.set r true
      let a := 4 * r
      let b := 4 * r + 2
      let y₂ := 4 * r + 1
      let P_act : ℕ → Prop := fun p => p ∈ circleOfFlat D v a ∨ p ∈ circleOfFlat D v b
      let R_v := (circleRepsFlat D v).toFinset
      let R_v' := (circleRepsFlat D v').toFinset
      (∀ q < 4 * n, ¬ P_act q →
        (∀ x : ℕ, x ∈ circleOfFlat D v' q ↔ x ∈ circleOfFlat D v q) ∧
        ¬ (q ∈ circleOfFlat D v' a ∨ q ∈ circleOfFlat D v' y₂)) ∧
      R_v'.filter (fun p => ¬ P_act p) = R_v.filter (fun p => ¬ P_act p) ∧
      (sameCircleFlat D v a b = false →
        (∀ x : ℕ, x ∈ circleOfFlat D v' a ↔ P_act x) ∧
        (circleRepsFlat D v').length + 1 = (circleRepsFlat D v).length ∧
        (∃ rep₀ rep₂ rep_m : ℕ,
          rep₀ ≠ rep₂ ∧
          rep₀ ∈ circleOfFlat D v a ∧ rep₂ ∈ circleOfFlat D v b ∧
          rep_m ∈ circleOfFlat D v' a ∧
          R_v.filter P_act = {rep₀, rep₂} ∧
          R_v'.filter P_act = {rep_m})) ∧
      (sameCircleFlat D v a b = true →
        sameCircleFlat D v' a y₂ = false ∧
        (∀ x : ℕ, P_act x ↔ x ∈ circleOfFlat D v a) ∧
        (∀ x : ℕ, x ∈ circleOfFlat D v a ↔
          x ∈ circleOfFlat D v' a ∨ x ∈ circleOfFlat D v' y₂) ∧
        (circleRepsFlat D v').length = (circleRepsFlat D v).length + 1 ∧
        (∃ rep₀ rep'₁ rep'₂ : ℕ,
          rep'₁ ≠ rep'₂ ∧
          rep₀ ∈ circleOfFlat D v a ∧
          rep'₁ ∈ circleOfFlat D v' a ∧ rep'₁ ∉ circleOfFlat D v' y₂ ∧
          rep'₂ ∈ circleOfFlat D v' y₂ ∧ rep'₂ ∉ circleOfFlat D v' a ∧
          R_v.filter P_act = {rep₀} ∧
          R_v'.filter P_act = {rep'₁, rep'₂})) := by
    intro v r hv_len hr hvr
    dsimp only
    let v' := v.set r true
    let a := 4 * r
    let b := 4 * r + 2
    let y₂ := 4 * r + 1
    let P_act : ℕ → Prop := fun p => p ∈ circleOfFlat D v a ∨ p ∈ circleOfFlat D v b
    have ha_lt : a < 4 * n := by omega
    have hb_lt : b < 4 * n := by omega
    have hy₂_lt : y₂ < 4 * n := by omega
    have hv'r : v'.getD r false = true := by
      have hr_v : r < v.length := by omega
      simp [v', List.getD_eq_getElem?_getD, hr_v]
    have hv'_other : ∀ k : ℕ, k ≠ r → v'.getD k false = v.getD k false := by
      intro k hk
      simp [v', List.getD_eq_getElem?_getD, Ne.symm hk]
    have h_res_v : sigmaResFlat v a = y₂ ∧ sigmaResFlat v y₂ = a ∧
        sigmaResFlat v b = 4 * r + 3 ∧ sigmaResFlat v (4 * r + 3) = b := by
      dsimp only [a, b, y₂]
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold sigmaResFlat; dsimp only
        rw [show (4 * r) / 4 = r by omega, show (4 * r) % 4 = 0 by omega, hvr]; simp
      · unfold sigmaResFlat; dsimp only
        rw [show (4 * r + 1) / 4 = r by omega, show (4 * r + 1) % 4 = 1 by omega, hvr]; simp
      · unfold sigmaResFlat; dsimp only
        rw [show (4 * r + 2) / 4 = r by omega, show (4 * r + 2) % 4 = 2 by omega, hvr]; simp
      · unfold sigmaResFlat; dsimp only
        rw [show (4 * r + 3) / 4 = r by omega, show (4 * r + 3) % 4 = 3 by omega, hvr]; simp
    have h_res_v' : sigmaResFlat v' a = 4 * r + 3 ∧ sigmaResFlat v' (4 * r + 3) = a ∧
        sigmaResFlat v' y₂ = b ∧ sigmaResFlat v' b = y₂ := by
      dsimp only [a, b, y₂]
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold sigmaResFlat; dsimp only
        rw [show (4 * r) / 4 = r by omega, show (4 * r) % 4 = 0 by omega, hv'r]; simp
      · unfold sigmaResFlat; dsimp only
        rw [show (4 * r + 3) / 4 = r by omega, show (4 * r + 3) % 4 = 3 by omega, hv'r]; simp
      · unfold sigmaResFlat; dsimp only
        rw [show (4 * r + 1) / 4 = r by omega, show (4 * r + 1) % 4 = 1 by omega, hv'r]; simp
      · unfold sigmaResFlat; dsimp only
        rw [show (4 * r + 2) / 4 = r by omega, show (4 * r + 2) % 4 = 2 by omega, hv'r]; simp
    have h_res_eq : ∀ x : ℕ, x / 4 ≠ r → sigmaResFlat v' x = sigmaResFlat v x := by
      intro x hxr
      unfold sigmaResFlat
      dsimp only
      rw [hv'_other (x / 4) hxr]

    
    let T_act : ℕ → Prop := fun p => p ∈ circleOfFlat D v' a ∨ p ∈ circleOfFlat D v' y₂
    have h_four_S : a ∈ ({x | P_act x} : _root_.Set ℕ) ∧ y₂ ∈ ({x | P_act x} : _root_.Set ℕ) ∧
        b ∈ ({x | P_act x} : _root_.Set ℕ) ∧ (4 * r + 3) ∈ ({x | P_act x} : _root_.Set ℕ) := by
      have ha_in := (h_circle_lfp v a ha_lt).1
      have hb_in := (h_circle_lfp v b hb_lt).1
      have hy₂_in : y₂ ∈ circleOfFlat D v a := by
        rw [← h_res_v.1]; exact ((h_circle_lfp v a ha_lt).2.1 a ha_in).2.2
      have h3_in : 4 * r + 3 ∈ circleOfFlat D v b := by
        rw [← h_res_v.2.2.1]; exact ((h_circle_lfp v b hb_lt).2.1 b hb_in).2.2
      exact ⟨Or.inl ha_in, Or.inl hy₂_in, Or.inr hb_in, Or.inr h3_in⟩
    have h_four_T : a ∈ ({x | T_act x} : _root_.Set ℕ) ∧ y₂ ∈ ({x | T_act x} : _root_.Set ℕ) ∧
        b ∈ ({x | T_act x} : _root_.Set ℕ) ∧ (4 * r + 3) ∈ ({x | T_act x} : _root_.Set ℕ) := by
      have ha_in := (h_circle_lfp v' a ha_lt).1
      have hy₂_in := (h_circle_lfp v' y₂ hy₂_lt).1
      have h3_in : 4 * r + 3 ∈ circleOfFlat D v' a := by
        rw [← h_res_v'.1]; exact ((h_circle_lfp v' a ha_lt).2.1 a ha_in).2.2
      have hb_in : b ∈ circleOfFlat D v' y₂ := by
        rw [← h_res_v'.2.2.1]; exact ((h_circle_lfp v' y₂ hy₂_lt).2.1 y₂ hy₂_in).2.2
      exact ⟨Or.inl ha_in, Or.inr hy₂_in, Or.inr hb_in, Or.inl h3_in⟩
    have h_four_cases : ∀ x : ℕ, x / 4 = r →
        x = a ∨ x = y₂ ∨ x = b ∨ x = 4 * r + 3 := by
      intro x hxr; dsimp only [a, b, y₂]; omega
    have h_T_eq_S : ∀ p : ℕ, T_act p ↔ P_act p := by
      have hS_cl_v' : ∀ x ∈ ({z | P_act z} : _root_.Set ℕ), x < 4 * n →
          sigmaArcFlat D x ∈ ({z | P_act z} : _root_.Set ℕ) ∧
          sigmaResFlat v' x ∈ ({z | P_act z} : _root_.Set ℕ) := by
        intro x hx hx_lt
        constructor
        · rcases hx with hxa | hxb
          · exact Or.inl ((h_circle_lfp v a ha_lt).2.1 x hxa).2.1
          · exact Or.inr ((h_circle_lfp v b hb_lt).2.1 x hxb).2.1
        · by_cases hxr : x / 4 = r
          · have hsr : (sigmaResFlat v' x) / 4 = r := by
              rw [(h_sigmaRes v' x hx_lt).2.1, hxr]
            rcases h_four_cases _ hsr with h0 | h1 | h2 | h3
            · rw [h0]; exact h_four_S.1
            · rw [h1]; exact h_four_S.2.1
            · rw [h2]; exact h_four_S.2.2.1
            · rw [h3]; exact h_four_S.2.2.2
          · rw [h_res_eq x hxr]
            rcases hx with hxa | hxb
            · exact Or.inl ((h_circle_lfp v a ha_lt).2.1 x hxa).2.2
            · exact Or.inr ((h_circle_lfp v b hb_lt).2.1 x hxb).2.2
      have hT_cl_v : ∀ x ∈ ({z | T_act z} : _root_.Set ℕ), x < 4 * n →
          sigmaArcFlat D x ∈ ({z | T_act z} : _root_.Set ℕ) ∧
          sigmaResFlat v x ∈ ({z | T_act z} : _root_.Set ℕ) := by
        intro x hx hx_lt
        constructor
        · rcases hx with hxa | hxy
          · exact Or.inl ((h_circle_lfp v' a ha_lt).2.1 x hxa).2.1
          · exact Or.inr ((h_circle_lfp v' y₂ hy₂_lt).2.1 x hxy).2.1
        · by_cases hxr : x / 4 = r
          · have hsr : (sigmaResFlat v x) / 4 = r := by
              rw [(h_sigmaRes v x hx_lt).2.1, hxr]
            rcases h_four_cases _ hsr with h0 | h1 | h2 | h3
            · rw [h0]; exact h_four_T.1
            · rw [h1]; exact h_four_T.2.1
            · rw [h2]; exact h_four_T.2.2.1
            · rw [h3]; exact h_four_T.2.2.2
          · rw [← h_res_eq x hxr]
            rcases hx with hxa | hxy
            · exact Or.inl ((h_circle_lfp v' a ha_lt).2.1 x hxa).2.2
            · exact Or.inr ((h_circle_lfp v' y₂ hy₂_lt).2.1 x hxy).2.2
      intro p
      constructor
      · rintro (hpa | hpy)
        · exact (h_circle_lfp v' a ha_lt).2.2 _ h_four_S.1 hS_cl_v' p hpa
        · exact (h_circle_lfp v' y₂ hy₂_lt).2.2 _ h_four_S.2.1 hS_cl_v' p hpy
      · rintro (hpa | hpb)
        · exact (h_circle_lfp v a ha_lt).2.2 _ h_four_T.1 hT_cl_v p hpa
        · exact (h_circle_lfp v b hb_lt).2.2 _ h_four_T.2.2.1 hT_cl_v p hpb

    have h_inact : ∀ q < 4 * n, ¬ P_act q →
        (∀ x : ℕ, x ∈ circleOfFlat D v' q ↔ x ∈ circleOfFlat D v q) ∧
        ¬ T_act q := by
      intro q hq hq_not
      have hq_notT : ¬ T_act q := fun hT => hq_not ((h_T_eq_S q).mp hT)
      refine ⟨fun x => ?_, hq_notT⟩
      constructor
      · intro hx'
        refine (h_circle_lfp v' q hq).2.2 {z | z ∈ circleOfFlat D v q}
          (h_circle_lfp v q hq).1 ?_ x hx'
        intro z hz _
        have hz_lt := ((h_circle_lfp v q hq).2.1 z hz).1
        have hzr : z / 4 ≠ r := by
          intro h_eq
          have hz_P : P_act z := by
            rcases h_four_cases z h_eq with rfl | rfl | rfl | rfl
            · exact h_four_S.1
            · exact h_four_S.2.1
            · exact h_four_S.2.2.1
            · exact h_four_S.2.2.2
          have hzq : sameCircleFlat D v z q = true := by
            rw [h_same_symm v z q hz_lt hq]
            exact (h_same_iff v q z).mpr hz
          apply hq_not
          rcases hz_P with hza | hzb
          · exact Or.inl ((h_same_iff v a q).mp (h_same_trans v a z q ha_lt ((h_same_iff v a z).mpr hza) hzq))
          · exact Or.inr ((h_same_iff v b q).mp (h_same_trans v b z q hb_lt ((h_same_iff v b z).mpr hzb) hzq))
        rw [h_res_eq z hzr]
        exact ⟨((h_circle_lfp v q hq).2.1 z hz).2.1, ((h_circle_lfp v q hq).2.1 z hz).2.2⟩
      · intro hx
        refine (h_circle_lfp v q hq).2.2 {z | z ∈ circleOfFlat D v' q}
          (h_circle_lfp v' q hq).1 ?_ x hx
        intro z hz' _
        have hz_lt := ((h_circle_lfp v' q hq).2.1 z hz').1
        have hzr : z / 4 ≠ r := by
          intro h_eq
          have hz_T : T_act z := by
            rcases h_four_cases z h_eq with rfl | rfl | rfl | rfl
            · exact h_four_T.1
            · exact h_four_T.2.1
            · exact h_four_T.2.2.1
            · exact h_four_T.2.2.2
          have hzq : sameCircleFlat D v' z q = true := by
            rw [h_same_symm v' z q hz_lt hq]
            exact (h_same_iff v' q z).mpr hz'
          apply hq_notT
          rcases hz_T with hza | hzy
          · exact Or.inl ((h_same_iff v' a q).mp (h_same_trans v' a z q ha_lt ((h_same_iff v' a z).mpr hza) hzq))
          · exact Or.inr ((h_same_iff v' y₂ q).mp (h_same_trans v' y₂ z q hy₂_lt ((h_same_iff v' y₂ z).mpr hzy) hzq))
        rw [← h_res_eq z hzr]
        exact ⟨((h_circle_lfp v' q hq).2.1 z hz').2.1, ((h_circle_lfp v' q hq).2.1 z hz').2.2⟩

    have h_R_inact_eq : (circleRepsFlat D v').toFinset.filter (fun p => ¬ P_act p) =
        (circleRepsFlat D v).toFinset.filter (fun p => ¬ P_act p) := by
      ext p
      simp only [Finset.mem_filter, List.mem_toFinset]
      constructor <;> rintro ⟨hp_mem, hp_not⟩
      · refine ⟨?_, hp_not⟩
        obtain ⟨hp_rng, hp_find⟩ := List.mem_filter.mp hp_mem
        have hp_lt := List.mem_range.mp hp_rng
        have h_row : (fun x => sameCircleFlat D v' p x) = (fun x => sameCircleFlat D v p x) := by
          funext x
          rw [Bool.eq_iff_iff, h_same_iff, h_same_iff]
          exact (h_inact p hp_lt hp_not).1 x
        rw [h_row] at hp_find
        exact List.mem_filter.mpr ⟨hp_rng, hp_find⟩
      · refine ⟨?_, hp_not⟩
        obtain ⟨hp_rng, hp_find⟩ := List.mem_filter.mp hp_mem
        have hp_lt := List.mem_range.mp hp_rng
        have h_row : (fun x => sameCircleFlat D v' p x) = (fun x => sameCircleFlat D v p x) := by
          funext x
          rw [Bool.eq_iff_iff, h_same_iff, h_same_iff]
          exact (h_inact p hp_lt hp_not).1 x
        rw [← h_row] at hp_find
        exact List.mem_filter.mpr ⟨hp_rng, hp_find⟩

    
    let c₀ := khPortColor csign a
    have h_col_r : khPortColor csign a = c₀ ∧ khPortColor csign b = c₀ ∧
        khPortColor csign y₂ = !c₀ ∧ khPortColor csign (4 * r + 3) = !c₀ := by
      refine ⟨rfl, ?_, ?_, ?_⟩
      · unfold khPortColor
        have d1 : b / 4 = r := by omega
        have d2 : a / 4 = r := by omega
        have m1 : b % 2 = 0 := by omega
        have m2 : a % 2 = 0 := by omega
        simp only [d1, m1, c₀, khPortColor, d2, m2]
      · unfold khPortColor
        have d1 : y₂ / 4 = r := by omega
        have d2 : a / 4 = r := by omega
        have m1 : y₂ % 2 = 1 := by omega
        have m2 : a % 2 = 0 := by omega
        simp only [d1, m1, c₀, khPortColor, d2, m2]
        cases csign.getD r false <;> rfl
      · unfold khPortColor
        have d1 : (4 * r + 3) / 4 = r := by omega
        have d2 : a / 4 = r := by omega
        have m1 : (4 * r + 3) % 2 = 1 := by omega
        have m2 : a % 2 = 0 := by omega
        simp only [d1, m1, c₀, khPortColor, d2, m2]
        cases csign.getD r false <;> rfl

    let tau : List Bool → ℕ → ℕ := fun w p => sigmaResFlat w (sigmaArcFlat D p)
    let tauInv : List Bool → ℕ → ℕ := fun w p => sigmaArcFlat D (sigmaResFlat w p)
    have h_tau_props : ∀ (w : List Bool) (p : ℕ), p < 4 * n →
        tau w p < 4 * n ∧
        khPortColor csign (tau w p) = khPortColor csign p ∧
        tauInv w (tau w p) = p ∧
        (∀ q < 4 * n, p ∈ circleOfFlat D w q → tau w p ∈ circleOfFlat D w q) := by
      intro w p hp
      have hu_lt := (h_sigmaArc p hp).1
      have ht_lt := (h_sigmaRes w (sigmaArcFlat D p) hu_lt).1
      have ht_col : khPortColor csign (tau w p) = khPortColor csign p := by
        dsimp only [tau]
        rw [(h_sigmaRes w _ hu_lt).2.2.2, (h_sigmaArc p hp).2.2.1, Bool.not_not]
      have ht_inv : tauInv w (tau w p) = p := by
        dsimp only [tau, tauInv]
        rw [(h_sigmaRes w _ hu_lt).2.2.1, (h_sigmaArc p hp).2.2.2.2]
      refine ⟨ht_lt, ht_col, ht_inv, fun q hq hpq => ?_⟩
      have h1 := ((h_circle_lfp w q hq).2.1 p hpq).2.1
      exact ((h_circle_lfp w q hq).2.1 _ h1).2.2

    have h_tau_swap : ∀ p < 4 * n, khPortColor csign p = c₀ →
        tau v' p = Equiv.swap a b (tau v p) := by
      intro p hp hpc
      let u := sigmaArcFlat D p
      have hu_lt : u < 4 * n := (h_sigmaArc p hp).1
      have hu_col : khPortColor csign u = !c₀ := by
        rw [(h_sigmaArc p hp).2.2.1, hpc]
      by_cases hur : u / 4 = r
      · rcases h_four_cases u hur with h0 | h1 | h2 | h3
        · exfalso; rw [h0, h_col_r.1] at hu_col; cases c₀ <;> simp at hu_col
        · dsimp only [tau]; change sigmaResFlat v' u = Equiv.swap a b (sigmaResFlat v u)
          rw [h1, h_res_v.2.1, h_res_v'.2.2.1, Equiv.swap_apply_left]
        · exfalso; rw [h2, h_col_r.2.1] at hu_col; cases c₀ <;> simp at hu_col
        · dsimp only [tau]; change sigmaResFlat v' u = Equiv.swap a b (sigmaResFlat v u)
          rw [h3, h_res_v.2.2.2, h_res_v'.2.1, Equiv.swap_apply_right]
      · dsimp only [tau]
        rw [h_res_eq u hur]
        have h_div : (sigmaResFlat v u) / 4 ≠ r := by
          rw [(h_sigmaRes v u hu_lt).2.1]; exact hur
        have hne_a : sigmaResFlat v u ≠ a := fun h => h_div (by rw [h]; omega)
        have hne_b : sigmaResFlat v u ≠ b := fun h => h_div (by rw [h]; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]

    have h_iter_tau : ∀ (w : List Bool) (t : ℕ),
        ((tau w)^[t]) a < 4 * n ∧
        khPortColor csign (((tau w)^[t]) a) = c₀ ∧
        ((tau w)^[t]) a ∈ circleOfFlat D w a := by
      intro w t
      induction t with
      | zero => exact ⟨ha_lt, rfl, (h_circle_lfp w a ha_lt).1⟩
      | succ t iht =>
          rw [Function.iterate_succ_apply']
          obtain ⟨ht_lt, ht_col, ht_mem⟩ := iht
          obtain ⟨h1, h2, _, h4⟩ := h_tau_props w (((tau w)^[t]) a) ht_lt
          exact ⟨h1, h2.trans ht_col, h4 a ha_lt ht_mem⟩

    have h_tau_inj_iter : ∀ (t₁ d : ℕ),
        ((tau v)^[t₁ + d]) a = ((tau v)^[t₁]) a → ((tau v)^[d]) a = a := by
      intro t₁ d heq
      induction t₁ with
      | zero => simpa using heq
      | succ t₁ ih =>
          apply ih
          have h_add : t₁ + 1 + d = (t₁ + d) + 1 := by omega
          rw [h_add, Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
          have h1 := (h_tau_props v (((tau v)^[t₁ + d]) a) (h_iter_tau v (t₁ + d)).1).2.2.1
          have h2 := (h_tau_props v (((tau v)^[t₁]) a) (h_iter_tau v t₁).1).2.2.1
          rw [heq] at h1
          exact h1.symm.trans h2

    have h_ex_per : ∃ d : ℕ, 1 ≤ d ∧ ((tau v)^[d]) a = a := by
      have h_maps : _root_.Set.MapsTo (fun t => ((tau v)^[t]) a)
          ↑(Finset.range (4 * n + 1)) ↑(Finset.range (4 * n)) := by
        intro t _
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (h_iter_tau v t).1)
      have h_lt_card : (Finset.range (4 * n)).card < (Finset.range (4 * n + 1)).card := by
        simp
      obtain ⟨t₁, _, t₂, _, hne, heq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to h_lt_card h_maps
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨t₂ - t₁, by omega, h_tau_inj_iter t₁ (t₂ - t₁) ?_⟩
        have hsum : t₁ + (t₂ - t₁) = t₂ := by omega
        rw [hsum]; exact heq.symm
      · refine ⟨t₁ - t₂, by omega, h_tau_inj_iter t₂ (t₁ - t₂) ?_⟩
        have hsum : t₂ + (t₁ - t₂) = t₁ := by omega
        rw [hsum]; exact heq

    let m := Nat.find h_ex_per
    have hm_spec : 1 ≤ m ∧ ((tau v)^[m]) a = a := Nat.find_spec h_ex_per
    have hm_min : ∀ d < m, 1 ≤ d → ((tau v)^[d]) a ≠ a := by
      intro d hd hd1 h_eq
      exact Nat.find_min h_ex_per hd ⟨hd1, h_eq⟩
    have hm_dist : ∀ t₁ t₂ : ℕ, t₁ < t₂ → t₂ < m →
        ((tau v)^[t₁]) a ≠ ((tau v)^[t₂]) a := by
      intro t₁ t₂ hlt hlt_m heq
      have hsum : t₁ + (t₂ - t₁) = t₂ := by omega
      rw [← hsum] at heq
      exact hm_min (t₂ - t₁) (by omega) (by omega) (h_tau_inj_iter t₁ (t₂ - t₁) heq.symm)

    
    let O_a : _root_.Set ℕ := {x | ∃ t < m, ((tau v)^[t]) a = x}
    let U_a : _root_.Set ℕ := O_a ∪ (sigmaArcFlat D '' O_a)
    have h_Cva_eq_Ua : ∀ x : ℕ, x ∈ circleOfFlat D v a ↔ x ∈ U_a := by
      intro x
      constructor
      · intro hxa
        have ha_Ua : a ∈ U_a := Or.inl ⟨0, hm_spec.1, rfl⟩
        refine (h_circle_lfp v a ha_lt).2.2 U_a ha_Ua ?_ x hxa
        intro z hz hz_lt
        constructor
        · rcases hz with hzO | ⟨y, hyO, rfl⟩
          · exact Or.inr ⟨z, hzO, rfl⟩
          · obtain ⟨t, ht, rfl⟩ := hyO
            rw [(h_sigmaArc _ (h_iter_tau v t).1).2.2.2.2]
            exact Or.inl ⟨t, ht, rfl⟩
        · rcases hz with ⟨t, ht, rfl⟩ | ⟨y, ⟨t, ht, rfl⟩, rfl⟩
          · let t' := if t = 0 then m - 1 else t - 1
            have ht'_lt : t' < m := by dsimp [t']; split_ifs <;> omega
            have ht'_step : tau v (((tau v)^[t']) a) = ((tau v)^[t]) a := by
              rw [← Function.iterate_succ_apply' (tau v) t' a, Nat.succ_eq_add_one]
              by_cases ht0 : t = 0
              · have h1 : t' + 1 = m := by dsimp [t']; rw [if_pos ht0]; omega
                rw [h1, ht0, hm_spec.2]; rfl
              · have h1 : t' + 1 = t := by dsimp [t']; rw [if_neg ht0]; omega
                rw [h1]
            have h_inv_res : sigmaResFlat v (((tau v)^[t]) a) = sigmaArcFlat D (((tau v)^[t']) a) := by
              rw [← ht'_step]
              dsimp only [tau]
              exact (h_sigmaRes v _ (h_sigmaArc _ (h_iter_tau v t').1).1).2.2.1
            rw [h_inv_res]
            exact Or.inr ⟨((tau v)^[t']) a, ⟨t', ht'_lt, rfl⟩, rfl⟩
          · change tau v (((tau v)^[t]) a) ∈ U_a
            rw [← Function.iterate_succ_apply' (tau v) t a, Nat.succ_eq_add_one]
            by_cases htm : t + 1 < m
            · exact Or.inl ⟨t + 1, htm, rfl⟩
            · have heq_m : t + 1 = m := by omega
              rw [heq_m, hm_spec.2]
              exact Or.inl ⟨0, hm_spec.1, rfl⟩
      · rintro (⟨t, _, rfl⟩ | ⟨y, ⟨t, _, rfl⟩, rfl⟩)
        · exact (h_iter_tau v t).2.2
        · exact ((h_circle_lfp v a ha_lt).2.1 _ (h_iter_tau v t).2.2).2.1

    
    have h_rep_unique : ∀ (w : List Bool) (z : ℕ), z < 4 * n →
        ∃! rep : ℕ, rep ∈ (circleRepsFlat D w).toFinset ∧ rep ∈ circleOfFlat D w z := by
      intro w z hz
      obtain ⟨hr_nd, hr_lt, hr_disj, hr_ex⟩ := h_reps_spec w
      obtain ⟨rep, hrep_mem, hrep_z⟩ := hr_ex z hz
      have hrep_lt := hr_lt rep hrep_mem
      have h_in : rep ∈ circleOfFlat D w z := by
        rw [← h_same_iff, h_same_symm w z rep hz hrep_lt]; exact hrep_z
      refine ⟨rep, ⟨List.mem_toFinset.mpr hrep_mem, h_in⟩, fun rep' ⟨hrep'_mem, h_in'⟩ => ?_⟩
      have hrep'_r := List.mem_toFinset.mp hrep'_mem
      by_contra hne
      have h1 : sameCircleFlat D w rep' z = true := by
        rw [h_same_symm w rep' z (hr_lt rep' hrep'_r) hz, h_same_iff]; exact h_in'
      have h2 : sameCircleFlat D w z rep = true := (h_same_iff w z rep).mpr h_in
      have := h_same_trans w rep' z rep (hr_lt rep' hrep'_r) h1 h2
      rw [hr_disj rep' hrep'_r rep hrep_mem hne] at this
      cases this

    refine ⟨h_inact, h_R_inact_eq, ?_, ?_⟩
    · 
      intro h_merge
      have hb_not_Cva : b ∉ circleOfFlat D v a := by
        intro h_in; have := (h_same_iff v a b).mpr h_in; rw [h_merge] at this; cases this
      have h_prefix : ∀ t ≤ m - 1, ((tau v')^[t]) a = ((tau v)^[t]) a := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t iht =>
            rw [Function.iterate_succ_apply', iht (by omega)]
            rw [h_tau_swap _ (h_iter_tau v t).1 (h_iter_tau v t).2.1]
            rw [← Function.iterate_succ_apply' (tau v) t a]
            have hne_a : ((tau v)^[t + 1]) a ≠ a := hm_min (t + 1) (by omega) (by omega)
            have hne_b : ((tau v)^[t + 1]) a ≠ b := fun h_eq =>
              hb_not_Cva (h_eq ▸ (h_iter_tau v (t + 1)).2.2)
            exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
      have h_at_m : ((tau v')^[m]) a = b := by
        have hm_pred : (m - 1) + 1 = m := by omega
        rw [← hm_pred, Function.iterate_succ_apply', h_prefix (m - 1) (le_refl _)]
        rw [h_tau_swap _ (h_iter_tau v (m - 1)).1 (h_iter_tau v (m - 1)).2.1]
        have hstep : tau v (((tau v)^[m - 1]) a) = a := by
          rw [← Function.iterate_succ_apply' (tau v) (m - 1) a, Nat.succ_eq_add_one, hm_pred, hm_spec.2]
        rw [hstep, Equiv.swap_apply_left]
      have hb_in_Cv'a : b ∈ circleOfFlat D v' a := h_at_m ▸ (h_iter_tau v' m).2.2
      have hy₂_in_Cv'a : y₂ ∈ circleOfFlat D v' a := by
        rw [← h_res_v'.2.2.2]
        exact ((h_circle_lfp v' a ha_lt).2.1 b hb_in_Cv'a).2.2
      have h_Cv'a_eq : ∀ x : ℕ, x ∈ circleOfFlat D v' a ↔ P_act x := by
        intro x
        rw [← h_T_eq_S x]
        dsimp only [T_act]
        constructor
        · exact Or.inl
        · rintro (hxa | hxy)
          · exact hxa
          · exact (h_same_iff v' a x).mp
              (h_same_trans v' a y₂ x ha_lt ((h_same_iff v' a y₂).mpr hy₂_in_Cv'a)
                ((h_same_iff v' y₂ x).mpr hxy))
      obtain ⟨rep₀, ⟨hrep₀_mem, hrep₀_in⟩, hrep₀_uniq⟩ := h_rep_unique v a ha_lt
      obtain ⟨rep₂, ⟨hrep₂_mem, hrep₂_in⟩, hrep₂_uniq⟩ := h_rep_unique v b hb_lt
      obtain ⟨rep_m, ⟨hrepm_mem, hrepm_in⟩, hrepm_uniq⟩ := h_rep_unique v' a ha_lt
      have hrep_ne : rep₀ ≠ rep₂ := by
        intro heq
        subst heq
        have hr₀_lt := (h_reps_spec v).2.1 rep₀ (List.mem_toFinset.mp hrep₀_mem)
        have h1 : sameCircleFlat D v a rep₀ = true := (h_same_iff v a rep₀).mpr hrep₀_in
        have h2 : sameCircleFlat D v rep₀ b = true := by
          rw [h_same_symm v rep₀ b hr₀_lt hb_lt, h_same_iff]; exact hrep₂_in
        have := h_same_trans v a rep₀ b ha_lt h1 h2
        rw [h_merge] at this; cases this
      have h_filt_v : (circleRepsFlat D v).toFinset.filter P_act = {rep₀, rep₂} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hp_mem, hpa | hpb⟩
          · exact Or.inl (hrep₀_uniq p ⟨hp_mem, hpa⟩)
          · exact Or.inr (hrep₂_uniq p ⟨hp_mem, hpb⟩)
        · rintro (rfl | rfl)
          · exact ⟨hrep₀_mem, Or.inl hrep₀_in⟩
          · exact ⟨hrep₂_mem, Or.inr hrep₂_in⟩
      have h_filt_v' : (circleRepsFlat D v').toFinset.filter P_act = {rep_m} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hp_mem, hp_act⟩
          exact hrepm_uniq p ⟨hp_mem, (h_Cv'a_eq p).mpr hp_act⟩
        · rintro rfl
          exact ⟨hrepm_mem, (h_Cv'a_eq p).mp hrepm_in⟩
      have h_len_eq : (circleRepsFlat D v').length + 1 = (circleRepsFlat D v).length := by
        have hc_v := Finset.card_filter_add_card_filter_not (s := (circleRepsFlat D v).toFinset) P_act
        have hc_v' := Finset.card_filter_add_card_filter_not (s := (circleRepsFlat D v').toFinset) P_act
        rw [List.toFinset_card_of_nodup (h_reps_spec v).1, h_filt_v,
          Finset.card_pair hrep_ne] at hc_v
        rw [List.toFinset_card_of_nodup (h_reps_spec v').1, h_filt_v',
          Finset.card_singleton] at hc_v'
        change 1 + ((circleRepsFlat D v').toFinset.filter (fun p => ¬ P_act p)).card = _ at hc_v'
        change 2 + ((circleRepsFlat D v).toFinset.filter (fun p => ¬ P_act p)).card = _ at hc_v
        rw [h_R_inact_eq] at hc_v'
        omega
      exact ⟨h_Cv'a_eq, h_len_eq, rep₀, rep₂, rep_m, hrep_ne, hrep₀_in, hrep₂_in, hrepm_in,
        h_filt_v, h_filt_v'⟩

    · 
      intro h_split
      have hb_in_Ua : b ∈ U_a := (h_Cva_eq_Ua b).mp ((h_same_iff v a b).mp h_split)
      have hb_in_Oa : b ∈ O_a := by
        rcases hb_in_Ua with hbO | ⟨y, ⟨t, _, rfl⟩, h_eq⟩
        · exact hbO
        · exfalso
          have hcol := h_col_r.2.1
          rw [← h_eq, (h_sigmaArc _ (h_iter_tau v t).1).2.2.1, (h_iter_tau v t).2.1] at hcol
          cases c₀ <;> simp at hcol
      obtain ⟨k, hk_lt_m, hk_eq⟩ := hb_in_Oa
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk_zero : k = 0 := by omega
        rw [hk_zero, Function.iterate_zero_apply] at hk_eq
        dsimp only [a, b] at hk_eq; omega
      let S₂ : _root_.Set ℕ := {x | ∃ t < k, ((tau v)^[t]) a = x}
      let U₂ : _root_.Set ℕ := S₂ ∪ (sigmaArcFlat D '' S₂)
      have hb_not_S₂ : b ∉ S₂ := by
        rintro ⟨t, ht_k, ht_eq⟩
        exact hm_dist t k ht_k hk_lt_m (ht_eq.trans hk_eq.symm)
      have hb_not_U₂ : b ∉ U₂ := by
        rintro (hbS | ⟨y, ⟨t, _, rfl⟩, h_eq⟩)
        · exact hb_not_S₂ hbS
        · have hcol := h_col_r.2.1
          rw [← h_eq, (h_sigmaArc _ (h_iter_tau v t).1).2.2.1, (h_iter_tau v t).2.1] at hcol
          cases c₀ <;> simp at hcol
      have h_tau'_S₂ : ∀ t < k,
          tau v' (((tau v)^[t]) a) = if t + 1 < k then ((tau v)^[t + 1]) a else a := by
        intro t ht
        rw [h_tau_swap _ (h_iter_tau v t).1 (h_iter_tau v t).2.1]
        rw [← Function.iterate_succ_apply' (tau v) t a, Nat.succ_eq_add_one]
        split_ifs with htk
        · have hne_a : ((tau v)^[t + 1]) a ≠ a := hm_min (t + 1) (by omega) (by omega)
          have hne_b : ((tau v)^[t + 1]) a ≠ b := fun h_eq =>
            hm_dist (t + 1) k htk hk_lt_m (h_eq.trans hk_eq.symm)
          exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
        · have heq_k : t + 1 = k := by omega
          rw [heq_k, hk_eq, Equiv.swap_apply_right]
      have h_Cv'a_sub_U₂ : ∀ x ∈ circleOfFlat D v' a, x ∈ U₂ := by
        refine (h_circle_lfp v' a ha_lt).2.2 U₂ (Or.inl ⟨0, hk_pos, rfl⟩) ?_
        intro z hz _
        constructor
        · rcases hz with hzS | ⟨y, hyS, rfl⟩
          · exact Or.inr ⟨z, hzS, rfl⟩
          · obtain ⟨t, ht, rfl⟩ := hyS
            rw [(h_sigmaArc _ (h_iter_tau v t).1).2.2.2.2]
            exact Or.inl ⟨t, ht, rfl⟩
        · rcases hz with ⟨t, ht, rfl⟩ | ⟨y, ⟨t, ht, rfl⟩, rfl⟩
          · let t' := if t = 0 then k - 1 else t - 1
            have ht'_lt : t' < k := by dsimp [t']; split_ifs <;> omega
            have ht'_step : tau v' (((tau v)^[t']) a) = ((tau v)^[t]) a := by
              rw [h_tau'_S₂ t' ht'_lt]
              by_cases ht0 : t = 0
              · have h_not : ¬ (t' + 1 < k) := by dsimp [t']; rw [if_pos ht0]; omega
                rw [if_neg h_not, ht0]; rfl
              · have h_lt_k : t' + 1 < k := by dsimp [t']; rw [if_neg ht0]; omega
                have h_eq : t' + 1 = t := by dsimp [t']; rw [if_neg ht0]; omega
                rw [if_pos h_lt_k, h_eq]
            have h_inv_res : sigmaResFlat v' (((tau v)^[t]) a) = sigmaArcFlat D (((tau v)^[t']) a) := by
              rw [← ht'_step]
              dsimp only [tau]
              exact (h_sigmaRes v' _ (h_sigmaArc _ (h_iter_tau v t').1).1).2.2.1
            rw [h_inv_res]
            exact Or.inr ⟨((tau v)^[t']) a, ⟨t', ht'_lt, rfl⟩, rfl⟩
          · change tau v' (((tau v)^[t]) a) ∈ U₂
            rw [h_tau'_S₂ t ht]
            split_ifs with htk
            · exact Or.inl ⟨t + 1, htk, rfl⟩
            · exact Or.inl ⟨0, hk_pos, rfl⟩
      have hb_not_Cv'a : b ∉ circleOfFlat D v' a := fun h_in => hb_not_U₂ (h_Cv'a_sub_U₂ b h_in)
      have hb_in_Cv'y : b ∈ circleOfFlat D v' y₂ := by
        rw [← h_res_v'.2.2.1]
        exact ((h_circle_lfp v' y₂ hy₂_lt).2.1 y₂ (h_circle_lfp v' y₂ hy₂_lt).1).2.2
      have h_disj_v' : sameCircleFlat D v' a y₂ = false := by
        rw [Bool.eq_false_iff]
        intro h_same
        exact hb_not_Cv'a ((h_same_iff v' a b).mp
          (h_same_trans v' a y₂ b ha_lt h_same ((h_same_iff v' y₂ b).mpr hb_in_Cv'y)))
      have h_Pact_eq_Cva : ∀ x : ℕ, P_act x ↔ x ∈ circleOfFlat D v a := by
        intro x
        dsimp only [P_act]
        constructor
        · rintro (hxa | hxb)
          · exact hxa
          · exact (h_same_iff v a x).mp (h_same_trans v a b x ha_lt h_split ((h_same_iff v b x).mpr hxb))
        · exact Or.inl
      have h_Cva_split : ∀ x : ℕ, x ∈ circleOfFlat D v a ↔
          x ∈ circleOfFlat D v' a ∨ x ∈ circleOfFlat D v' y₂ := by
        intro x
        rw [← h_Pact_eq_Cva x, ← h_T_eq_S x]
      obtain ⟨rep₀, ⟨hrep₀_mem, hrep₀_in⟩, hrep₀_uniq⟩ := h_rep_unique v a ha_lt
      obtain ⟨rep'₁, ⟨hrep'₁_mem, hrep'₁_in⟩, hrep'₁_uniq⟩ := h_rep_unique v' a ha_lt
      obtain ⟨rep'₂, ⟨hrep'₂_mem, hrep'₂_in⟩, hrep'₂_uniq⟩ := h_rep_unique v' y₂ hy₂_lt
      have hrep'₁_not : rep'₁ ∉ circleOfFlat D v' y₂ := by
        intro h_in
        have hr1_lt := (h_reps_spec v').2.1 rep'₁ (List.mem_toFinset.mp hrep'₁_mem)
        have h1 : sameCircleFlat D v' a rep'₁ = true := (h_same_iff v' a rep'₁).mpr hrep'₁_in
        have h2 : sameCircleFlat D v' rep'₁ y₂ = true := by
          rw [h_same_symm v' rep'₁ y₂ hr1_lt hy₂_lt, h_same_iff]; exact h_in
        have := h_same_trans v' a rep'₁ y₂ ha_lt h1 h2
        rw [h_disj_v'] at this; cases this
      have hrep'₂_not : rep'₂ ∉ circleOfFlat D v' a := by
        intro h_in
        have hr2_lt := (h_reps_spec v').2.1 rep'₂ (List.mem_toFinset.mp hrep'₂_mem)
        have h1 : sameCircleFlat D v' a rep'₂ = true := (h_same_iff v' a rep'₂).mpr h_in
        have h2 : sameCircleFlat D v' rep'₂ y₂ = true := by
          rw [h_same_symm v' rep'₂ y₂ hr2_lt hy₂_lt, h_same_iff]; exact hrep'₂_in
        have := h_same_trans v' a rep'₂ y₂ ha_lt h1 h2
        rw [h_disj_v'] at this; cases this
      have hrep'_ne : rep'₁ ≠ rep'₂ := fun heq => hrep'₁_not (heq ▸ hrep'₂_in)
      have h_filt_v : (circleRepsFlat D v).toFinset.filter P_act = {rep₀} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hp_mem, hp_act⟩
          exact hrep₀_uniq p ⟨hp_mem, (h_Pact_eq_Cva p).mp hp_act⟩
        · rintro rfl
          exact ⟨hrep₀_mem, Or.inl hrep₀_in⟩
      have h_filt_v' : (circleRepsFlat D v').toFinset.filter P_act = {rep'₁, rep'₂} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hp_mem, hp_act⟩
          rcases (h_Cva_split p).mp ((h_Pact_eq_Cva p).mp hp_act) with h1 | h2
          · exact Or.inl (hrep'₁_uniq p ⟨hp_mem, h1⟩)
          · exact Or.inr (hrep'₂_uniq p ⟨hp_mem, h2⟩)
        · rintro (rfl | rfl)
          · exact ⟨hrep'₁_mem, (h_Pact_eq_Cva p).mpr ((h_Cva_split p).mpr (Or.inl hrep'₁_in))⟩
          · exact ⟨hrep'₂_mem, (h_Pact_eq_Cva p).mpr ((h_Cva_split p).mpr (Or.inr hrep'₂_in))⟩
      have h_len_eq : (circleRepsFlat D v').length = (circleRepsFlat D v).length + 1 := by
        have hc_v := Finset.card_filter_add_card_filter_not (s := (circleRepsFlat D v).toFinset) P_act
        have hc_v' := Finset.card_filter_add_card_filter_not (s := (circleRepsFlat D v').toFinset) P_act
        rw [List.toFinset_card_of_nodup (h_reps_spec v).1, h_filt_v,
          Finset.card_singleton] at hc_v
        rw [List.toFinset_card_of_nodup (h_reps_spec v').1, h_filt_v',
          Finset.card_pair hrep'_ne] at hc_v'
        change 1 + ((circleRepsFlat D v).toFinset.filter (fun p => ¬ P_act p)).card = _ at hc_v
        change 2 + ((circleRepsFlat D v').toFinset.filter (fun p => ¬ P_act p)).card = _ at hc_v'
        rw [h_R_inact_eq] at hc_v'
        omega
      exact ⟨h_disj_v', h_Pact_eq_Cva, h_Cva_split, h_len_eq, rep₀, rep'₁, rep'₂,
        hrep'_ne, hrep₀_in, hrep'₁_in, hrep'₁_not, hrep'₂_in, hrep'₂_not,
        h_filt_v, h_filt_v'⟩
  
  let L_all := allValidLeeGens D
  let mkOp (c : LeeGen → LeeGen → ℤ) (z : LeeGen → ℚ) : LeeGen → ℚ :=
    fun g' => if L_all.contains g' then (L_all.map (fun g => z g * (c g g' : ℚ))).sum else 0

  have h_mkOp_zero : ∀ c, mkOp c 0 = 0 := by
    intro c; ext g'
    simp only [mkOp, Pi.zero_apply, zero_mul, List.map_const', List.sum_replicate,
      nsmul_zero, ite_self]

  have h_mkOp_add : ∀ c (u w : LeeGen → ℚ), mkOp c (u + w) = mkOp c u + mkOp c w := by
    intro c u w; ext g'
    simp only [mkOp, Pi.add_apply]
    split_ifs
    · simp only [add_mul, List.sum_map_add]
    · ring

  have h_mkOp_smul : ∀ c (s : ℚ) (u : LeeGen → ℚ), mkOp c (s • u) = s • mkOp c u := by
    intro c s u; ext g'
    simp only [mkOp, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp only [mul_assoc, List.sum_map_mul_left]
    · ring

  have h_mkOp_sum_finset : ∀ {ι : Type} [DecidableEq ι] c (s : Finset ι) (f : ι → LeeGen → ℚ),
      mkOp c (∑ i ∈ s, f i) = ∑ i ∈ s, mkOp c (f i) := by
    intro ι _ c s f
    induction s using Finset.induction_on with
    | empty => simp [h_mkOp_zero]
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, h_mkOp_add, ih, Finset.sum_insert ha]

  have h_mkOp_sum_list : ∀ c (us : List (LeeGen → ℚ)),
      mkOp c us.sum = (us.map (mkOp c)).sum := by
    intro c us
    induction us with
    | nil => simp [h_mkOp_zero]
    | cons u us ih => simp only [List.sum_cons, List.map_cons, h_mkOp_add, ih]

  have h_mkOp_congr : ∀ c (u w : LeeGen → ℚ),
      (∀ g ∈ L_all, u g = w g) → mkOp c u = mkOp c w := by
    intro c u w heq; ext g'
    dsimp only [mkOp]
    split_ifs
    · congr 1
      apply List.map_congr_left
      intro g hg
      rw [heq g hg]
    · rfl

  have h_edge_split : ∀ (g g' : LeeGen) (r : ℕ),
      leeEdgeCoeffInt D g g' r = khEdgeCoeffInt D g g' r + leePerturbEdgeCoeffInt D g g' r := by
    intro g g' r
    unfold leeEdgeCoeffInt khEdgeCoeffInt leePerturbEdgeCoeffInt
    dsimp only
    cases g.1.getD r false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases sameCircleFlat D g.1 (4 * r) (4 * r + 2)
      · cases g.2.getD (4 * r) false <;> cases g.2.getD (4 * r + 2) false <;> simp
      · cases g.2.getD (4 * r) false <;> simp
    · simp

  have h_coeff_split : ∀ g g' : LeeGen,
      leeDiffCoeffInt D g g' = khDiffCoeffInt D g g' + leePerturbCoeffInt D g g' := by
    intro g g'
    unfold leeDiffCoeffInt khDiffCoeffInt leePerturbCoeffInt
    cases isValidLeeGen D g
    · simp
    · simp only [↓reduceIte, h_edge_split, List.sum_map_add]

  have h_op_split : ∀ z : LeeGen → ℚ, leeDiff D z = khDiff D z + leePerturb D z := by
    intro z; ext g'
    unfold leeDiff khDiff leePerturb
    simp only [Pi.add_apply]
    split_ifs
    · simp only [h_coeff_split, Int.cast_add, mul_add, List.sum_map_add]
    · ring

  have h_valid_set_r : ∀ (v κ : List Bool) (r : ℕ),
      isValidLeeGen D (v, κ) = true → r < n → v.getD r false = false →
      κ.getD (4 * r) false = κ.getD (4 * r + 2) false →
      isValidLeeGen D (v.set r true, κ) = true := by
    intro v κ r hvk hr hvr hκ_eq
    unfold isValidLeeGen at hvk ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      List.length_set] at hvk ⊢
    obtain ⟨⟨hv_len, hκ_len⟩, hall⟩ := hvk
    refine ⟨⟨hv_len, hκ_len⟩, fun p hp => ⟨(hall p hp).1, ?_⟩⟩
    by_cases hpr : p / 4 = r
    · have hsr0 : sigmaResFlat v (4 * r) = 4 * r + 1 := by
        unfold sigmaResFlat
        have d0 : (4 * r) / 4 = r := by omega
        have m0 : (4 * r) % 4 = 0 := by omega
        simp only [d0, m0, hvr, Bool.false_eq_true, ↓reduceIte]
      have hsr2 : sigmaResFlat v (4 * r + 2) = 4 * r + 3 := by
        unfold sigmaResFlat
        have d2 : (4 * r + 2) / 4 = r := by omega
        have m2 : (4 * r + 2) % 4 = 2 := by omega
        simp only [d2, m2, hvr, Bool.false_eq_true, ↓reduceIte]
      have hκ1 : κ.getD (4 * r + 1) false = κ.getD (4 * r) false := by
        have := (hall (4 * r) (by omega)).2
        rwa [hsr0] at this
      have hκ3 : κ.getD (4 * r + 3) false = κ.getD (4 * r) false := by
        have := (hall (4 * r + 2) (by omega)).2
        rw [hsr2] at this
        exact this.trans hκ_eq.symm
      have h_all4 : ∀ z : ℕ, z / 4 = r → κ.getD z false = κ.getD (4 * r) false := by
        intro z hz
        have hcases : z = 4 * r ∨ z = 4 * r + 1 ∨ z = 4 * r + 2 ∨ z = 4 * r + 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · rfl
        · exact hκ1
        · exact hκ_eq.symm
        · exact hκ3
      have hsp_div : (sigmaResFlat (v.set r true) p) / 4 = r := by
        rw [(h_sigmaRes (v.set r true) p hp).2.1, hpr]
      rw [h_all4 _ hsp_div, h_all4 p hpr]
    · have hres_eq : sigmaResFlat (v.set r true) p = sigmaResFlat v p := by
        unfold sigmaResFlat; dsimp only
        have hget : (v.set r true).getD (p / 4) false = v.getD (p / 4) false := by
          simp [List.getD_eq_getElem?_getD, Ne.symm hpr]
        rw [hget]
      rw [hres_eq]
      exact (hall p hp).2

  let χ_had (c b : Bool) : ℚ := if (!c) && b then (-1 : ℚ) else 1

  have h_lee_purePsi : ∀ (v κ : List Bool),
      isValidLeeGen D (v, κ) = true →
      leeDiff D (purePsi D v κ) =
        ∑ r ∈ Finset.range n, muEdgeCoeff D v κ r • purePsi D (v.set r true) κ := by
    intro v κ hvk
    obtain ⟨hv_len, hκ_len, hκ_const⟩ := (h_valid_iff v κ).mp hvk
    ext ⟨v', f'⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    unfold leeDiff
    by_cases hg'_in : L_all.contains (v', f') = true
    · rw [if_pos hg'_in]
      have hg'_val : isValidLeeGen D (v', f') = true :=
        (h_allValid_spec.2 (v', f')).mp (List.contains_iff_mem.mp hg'_in)
      obtain ⟨hv'_len, hf'_len, hf'_const⟩ := (h_valid_iff v' f').mp hg'_val
      rw [← List.sum_toFinset _ h_allValid_spec.1]
      let F_v : Finset (List Bool) := (allCircleLabelingsFlat D v).toFinset
      let S_v : Finset LeeGen := F_v.image (fun f => (v, f))
      have h_sub : S_v ⊆ (allValidLeeGens D).toFinset := by
        intro g hg
        obtain ⟨f, hf_in, rfl⟩ := Finset.mem_image.mp hg
        exact List.mem_toFinset.mpr ((h_allValid_spec.2 (v, f)).mpr
          (((h_allLbl_spec v).2.1 hv_len f).mp (List.mem_toFinset.mp hf_in)))
      have h_zero_out : ∀ g ∈ (allValidLeeGens D).toFinset, g ∉ S_v →
          purePsi D v κ g * (leeDiffCoeffInt D g (v', f') : ℚ) = 0 := by
        intro ⟨w, f⟩ hg_mem hg_not
        have hwf_val : isValidLeeGen D (w, f) = true :=
          (h_allValid_spec.2 (w, f)).mp (List.mem_toFinset.mp hg_mem)
        by_cases hwv : w = v
        · subst hwv
          exfalso; apply hg_not
          exact Finset.mem_image.mpr ⟨f, List.mem_toFinset.mpr
            (((h_allLbl_spec w).2.1 hv_len f).mpr hwf_val), rfl⟩
        · have hpsi0 : purePsi D v κ (w, f) = 0 := by
            unfold purePsi; simp [hwv]
          rw [hpsi0, zero_mul]
      rw [← Finset.sum_subset h_sub h_zero_out,
        Finset.sum_image (fun f₁ _ f₂ _ h => (Prod.mk.inj h).2)]
      have h_expand_r : ∀ f ∈ F_v,
          purePsi D v κ (v, f) * (leeDiffCoeffInt D (v, f) (v', f') : ℚ) =
            ∑ r ∈ Finset.range n,
              purePsi D v κ (v, f) * (leeEdgeCoeffInt D (v, f) (v', f') r : ℚ) := by
        intro f hf
        have hvf_val : isValidLeeGen D (v, f) = true :=
          ((h_allLbl_spec v).2.1 hv_len f).mp (List.mem_toFinset.mp hf)
        have hd_eq : leeDiffCoeffInt D (v, f) (v', f') =
            ∑ r ∈ Finset.range n, leeEdgeCoeffInt D (v, f) (v', f') r := by
          unfold leeDiffCoeffInt
          rw [if_pos hvf_val, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
        rw [hd_eq, Int.cast_sum, Finset.mul_sum]
      rw [Finset.sum_congr rfl h_expand_r, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r hr_mem
      have hr : r < n := Finset.mem_range.mp hr_mem
      by_cases hvr : v.getD r false = true
      · have hlhs : ∑ f ∈ F_v, purePsi D v κ (v, f) * (leeEdgeCoeffInt D (v, f) (v', f') r : ℚ) = 0 := by
          apply Finset.sum_eq_zero; intro f _
          have he0 : leeEdgeCoeffInt D (v, f) (v', f') r = 0 := by
            unfold leeEdgeCoeffInt; dsimp only; rw [if_pos hvr]
          rw [he0, Int.cast_zero, mul_zero]
        have hrhs : muEdgeCoeff D v κ r = 0 := by
          unfold muEdgeCoeff; rw [if_pos hr, hvr]; simp only [Bool.true_or, ↓reduceIte]
        rw [hlhs, hrhs, zero_mul]
      · have hvr_f : v.getD r false = false := by
          revert hvr; cases v.getD r false <;> simp
        by_cases hv'_eq : v' = v.set r true
        · subst hv'_eq
          let v₁ := v.set r true
          let a := 4 * r
          let b := 4 * r + 2
          let y₂ := 4 * r + 1
          let P_act : ℕ → Prop := fun p => p ∈ circleOfFlat D v a ∨ p ∈ circleOfFlat D v b
          have ha_lt : a < 4 * n := by omega
          have hb_lt : b < 4 * n := by omega
          have hy₂_lt : y₂ < 4 * n := by omega
          obtain ⟨h_inact, h_R_inact_eq, h_merge_br, h_split_br⟩ := h_surgery v r hv_len hr hvr_f
          have hpsi_eval : ∀ (w f : List Bool), isValidLeeGen D (w, f) = true →
              purePsi D w κ (w, f) =
                ∏ p ∈ (circleRepsFlat D w).toFinset, χ_had (κ.getD p false) (f.getD p false) := by
            intro w f hwf
            have hc : (allValidLeeGens D).contains (w, f) = true :=
              List.contains_iff_mem.mpr ((h_allValid_spec.2 (w, f)).mpr hwf)
            unfold purePsi
            simp only [hc, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            rw [← List.prod_toFinset _ (h_reps_spec w).1]
          let R_inact := (circleRepsFlat D v).toFinset.filter (fun p => ¬ P_act p)
          let I_prod : ℚ := ∏ p ∈ R_inact, χ_had (κ.getD p false) (f'.getD p false)
          cases h_same : sameCircleFlat D v a b
          · 
            obtain ⟨h_Cv'a_eq, _, rep₀, rep₂, rep_m, hrep_ne, hrep₀_in, hrep₂_in, hrepm_in,
              h_filt_v, h_filt_v'⟩ := h_merge_br h_same
            have hb_not_Cva : b ∉ circleOfFlat D v a := by
              intro hin; have := (h_same_iff v a b).mpr hin; rw [h_same] at this; cases this
            let mkPre (p : Bool × Bool) : List Bool :=
              setCircleLabelFlat n (circleOfFlat D v a) p.1
                (setCircleLabelFlat n (circleOfFlat D v b) p.2 f')
            have h_mkPre_a : ∀ p, (mkPre p).getD a false = p.1 := by
              intro p; dsimp only [mkPre]
              rw [h_setLbl_getD _ _ _ a ha_lt, if_pos (h_circle_lfp v a ha_lt).1]
            have h_mkPre_b : ∀ p, (mkPre p).getD b false = p.2 := by
              intro p; dsimp only [mkPre]
              rw [h_setLbl_getD _ _ _ b hb_lt, if_neg hb_not_Cva,
                h_setLbl_getD _ _ _ b hb_lt, if_pos (h_circle_lfp v b hb_lt).1]
            have h_mkPre_val : ∀ p, isValidLeeGen D (v, mkPre p) = true := by
              intro p; rw [h_valid_iff]
              refine ⟨hv_len, h_setLbl_len _ _ _, fun q hq x hx => ?_⟩
              have hx_lt := ((h_circle_lfp v q hq).2.1 x hx).1
              have hqx : sameCircleFlat D v q x = true := (h_same_iff v q x).mpr hx
              have hxq : sameCircleFlat D v x q = true := by rwa [h_same_symm v x q hx_lt hq]
              by_cases hqa : q ∈ circleOfFlat D v a
              · have hxa : x ∈ circleOfFlat D v a :=
                  (h_same_iff v a x).mp (h_same_trans v a q x ha_lt ((h_same_iff v a q).mpr hqa) hqx)
                dsimp only [mkPre]
                rw [h_setLbl_getD _ _ _ x hx_lt, if_pos hxa, h_setLbl_getD _ _ _ q hq, if_pos hqa]
              · by_cases hqb : q ∈ circleOfFlat D v b
                · have hxb : x ∈ circleOfFlat D v b :=
                    (h_same_iff v b x).mp (h_same_trans v b q x hb_lt ((h_same_iff v b q).mpr hqb) hqx)
                  have hxa : x ∉ circleOfFlat D v a := fun hin =>
                    hqa ((h_same_iff v a q).mp (h_same_trans v a x q ha_lt ((h_same_iff v a x).mpr hin) hxq))
                  dsimp only [mkPre]
                  rw [h_setLbl_getD _ _ _ x hx_lt, if_neg hxa, h_setLbl_getD _ _ _ x hx_lt, if_pos hxb,
                    h_setLbl_getD _ _ _ q hq, if_neg hqa, h_setLbl_getD _ _ _ q hq, if_pos hqb]
                · have hq_not : ¬ P_act q := fun h => h.elim hqa hqb
                  have hxa : x ∉ circleOfFlat D v a := fun hin =>
                    hqa ((h_same_iff v a q).mp (h_same_trans v a x q ha_lt ((h_same_iff v a x).mpr hin) hxq))
                  have hxb : x ∉ circleOfFlat D v b := fun hin =>
                    hqb ((h_same_iff v b q).mp (h_same_trans v b x q hb_lt ((h_same_iff v b x).mpr hin) hxq))
                  have hx_v' : x ∈ circleOfFlat D v₁ q := ((h_inact q hq hq_not).1 x).mpr hx
                  dsimp only [mkPre]
                  rw [h_setLbl_getD _ _ _ x hx_lt, if_neg hxa, h_setLbl_getD _ _ _ x hx_lt, if_neg hxb,
                    h_setLbl_getD _ _ _ q hq, if_neg hqa, h_setLbl_getD _ _ _ q hq, if_neg hqb]
                  exact hf'_const q hq x hx_v'
            let S4 : Finset (List Bool) := (Finset.univ : Finset (Bool × Bool)).image mkPre
            have hS4_sub : S4 ⊆ F_v := by
              intro f hf
              obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hf
              exact List.mem_toFinset.mpr (((h_allLbl_spec v).2.1 hv_len _).mpr (h_mkPre_val p))
            have hS4_zero : ∀ f ∈ F_v, f ∉ S4 →
                purePsi D v κ (v, f) * (leeEdgeCoeffInt D (v, f) (v₁, f') r : ℚ) = 0 := by
              intro f hf_in hf_not
              by_contra hnz
              have he_nz : leeEdgeCoeffInt D (v, f) (v₁, f') r ≠ 0 := by
                intro h0; rw [h0, Int.cast_zero, mul_zero] at hnz; exact hnz rfl
              have hvf_val : isValidLeeGen D (v, f) = true :=
                ((h_allLbl_spec v).2.1 hv_len f).mp (List.mem_toFinset.mp hf_in)
              obtain ⟨_, hf_len, hf_const⟩ := (h_valid_iff v f).mp hvf_val
              unfold leeEdgeCoeffInt at he_nz
              dsimp only at he_nz
              change (if v.getD r false then 0 else _) ≠ 0 at he_nz
              rw [if_neg (by rw [hvr_f]; decide)] at he_nz
              change (if !sameCircleFlat D v a b then _ else _) ≠ 0 at he_nz
              rw [h_same] at he_nz
              simp only [Bool.not_false, ↓reduceIte] at he_nz
              have hf'_eq : f' = setCircleLabelFlat n (circleOfFlat D v₁ a)
                  (f.getD a false == f.getD b false) f := by
                by_contra hne
                have hbeq : ((v₁, f') == (v₁, setCircleLabelFlat n (circleOfFlat D v₁ a)
                    (f.getD a false == f.getD b false) f)) = false :=
                  Bool.eq_false_iff.mpr (fun h => hne (Prod.mk.inj (beq_iff_eq.mp h)).2)
                rw [hbeq] at he_nz; simp at he_nz
              apply hf_not
              refine Finset.mem_image.mpr ⟨(f.getD a false, f.getD b false), Finset.mem_univ _, ?_⟩
              apply h_ext_getD false ((h_setLbl_len _ _ _).trans hf_len.symm)
              intro q hq; rw [h_setLbl_len] at hq
              dsimp only [mkPre]
              rw [h_setLbl_getD _ _ _ q hq]
              split_ifs with hqa
              · exact (hf_const a ha_lt q hqa).symm
              · rw [h_setLbl_getD _ _ _ q hq]
                split_ifs with hqb
                · exact (hf_const b hb_lt q hqb).symm
                · have hq_not_cm : q ∉ circleOfFlat D v₁ a := fun hcm =>
                    ((h_Cv'a_eq q).mp hcm).elim hqa hqb
                  rw [hf'_eq, h_setLbl_getD _ _ _ q hq, if_neg hq_not_cm]
            have h_mkPre_inj : ∀ p₁ ∈ (Finset.univ : Finset (Bool × Bool)),
                ∀ p₂ ∈ (Finset.univ : Finset (Bool × Bool)), mkPre p₁ = mkPre p₂ → p₁ = p₂ := by
              intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
              have h1 := h_mkPre_a (x₁, y₁); have h2 := h_mkPre_a (x₂, y₂)
              have h3 := h_mkPre_b (x₁, y₁); have h4 := h_mkPre_b (x₂, y₂)
              rw [heq] at h1 h3
              exact Prod.ext (h1.symm.trans h2) (h3.symm.trans h4)
            rw [← Finset.sum_subset hS4_sub hS4_zero, Finset.sum_image h_mkPre_inj]
            have h_edge_mkPre : ∀ p : Bool × Bool,
                leeEdgeCoeffInt D (v, mkPre p) (v₁, f') r =
                  if f'.getD a false == (p.1 == p.2) then koszulSignInt v r else 0 := by
              intro p
              unfold leeEdgeCoeffInt; dsimp only
              rw [if_neg (by rw [hvr_f]; decide)]
              change (if !sameCircleFlat D v a b then _ else _) = _
              rw [h_same]; simp only [Bool.not_false, ↓reduceIte]
              change (if (v₁, f') == (v₁, setCircleLabelFlat n (circleOfFlat D v₁ a)
                ((mkPre p).getD a false == (mkPre p).getD b false) (mkPre p)) then _ else 0) = _
              rw [h_mkPre_a p, h_mkPre_b p]
              have h_cond : ((v₁, f') == (v₁, setCircleLabelFlat n (circleOfFlat D v₁ a)
                  (p.1 == p.2) (mkPre p))) = (f'.getD a false == (p.1 == p.2)) := by
                rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
                constructor
                · intro h
                  have hf'eq := (Prod.mk.inj h).2
                  rw [hf'eq, h_setLbl_getD _ _ _ a ha_lt, if_pos (h_circle_lfp v₁ a ha_lt).1]
                · intro hfa
                  congr 1
                  apply h_ext_getD false (hf'_len.trans (h_setLbl_len _ _ _).symm)
                  intro q hq; rw [hf'_len] at hq
                  rw [h_setLbl_getD _ _ _ q hq]
                  split_ifs with hq_cm
                  · exact (hf'_const a ha_lt q hq_cm).trans hfa
                  · have hq_not : ¬ P_act q := fun hp_act => hq_cm ((h_Cv'a_eq q).mpr hp_act)
                    dsimp only [mkPre]
                    rw [h_setLbl_getD _ _ _ q hq, if_neg (fun h => hq_not (Or.inl h)),
                      h_setLbl_getD _ _ _ q hq, if_neg (fun h => hq_not (Or.inr h))]
              rw [h_cond]
            have h_psi_mkPre : ∀ p : Bool × Bool,
                purePsi D v κ (v, mkPre p) =
                  (χ_had (κ.getD a false) p.1 * χ_had (κ.getD b false) p.2) * I_prod := by
              intro p
              rw [hpsi_eval v (mkPre p) (h_mkPre_val p),
                ← Finset.prod_filter_mul_prod_filter_not _ P_act, h_filt_v,
                Finset.prod_pair hrep_ne]
              have hr0_lt := (h_reps_spec v).2.1 rep₀ (by
                have : rep₀ ∈ (circleRepsFlat D v).toFinset.filter P_act := by
                  rw [h_filt_v]; exact Finset.mem_insert_self _ _
                exact List.mem_toFinset.mp (Finset.mem_filter.mp this).1)
              have hr2_lt := (h_reps_spec v).2.1 rep₂ (by
                have : rep₂ ∈ (circleRepsFlat D v).toFinset.filter P_act := by
                  rw [h_filt_v]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                exact List.mem_toFinset.mp (Finset.mem_filter.mp this).1)
              have hr2_not_a : rep₂ ∉ circleOfFlat D v a := fun hin => by
                have h1 : sameCircleFlat D v a rep₂ = true := (h_same_iff v a rep₂).mpr hin
                have h2 : sameCircleFlat D v rep₂ b = true := by
                  rw [h_same_symm v rep₂ b hr2_lt hb_lt, h_same_iff]; exact hrep₂_in
                have := h_same_trans v a rep₂ b ha_lt h1 h2
                rw [h_same] at this; cases this
              have hm0 : (mkPre p).getD rep₀ false = p.1 := by
                dsimp only [mkPre]; rw [h_setLbl_getD _ _ _ rep₀ hr0_lt, if_pos hrep₀_in]
              have hm2 : (mkPre p).getD rep₂ false = p.2 := by
                dsimp only [mkPre]
                rw [h_setLbl_getD _ _ _ rep₂ hr2_lt, if_neg hr2_not_a,
                  h_setLbl_getD _ _ _ rep₂ hr2_lt, if_pos hrep₂_in]
              have hκ0 : κ.getD rep₀ false = κ.getD a false := hκ_const a ha_lt rep₀ hrep₀_in
              have hκ2 : κ.getD rep₂ false = κ.getD b false := hκ_const b hb_lt rep₂ hrep₂_in
              rw [hm0, hm2, hκ0, hκ2]
              congr 1
              apply Finset.prod_congr rfl
              intro q hq_in
              have hq_not := (Finset.mem_filter.mp hq_in).2
              have hq_lt := (h_reps_spec v).2.1 q (List.mem_toFinset.mp (Finset.mem_filter.mp hq_in).1)
              have hm_in : (mkPre p).getD q false = f'.getD q false := by
                dsimp only [mkPre]
                rw [h_setLbl_getD _ _ _ q hq_lt, if_neg (fun h => hq_not (Or.inl h)),
                  h_setLbl_getD _ _ _ q hq_lt, if_neg (fun h => hq_not (Or.inr h))]
              rw [hm_in]
            simp only [h_psi_mkPre, h_edge_mkPre, Fintype.sum_prod_type, Fintype.sum_bool]
            unfold muEdgeCoeff
            rw [if_pos hr]
            change _ = (if v.getD r false || (κ.getD a false != κ.getD b false) then 0 else _) * _
            rw [hvr_f, Bool.false_or]
            by_cases hκ_ab : κ.getD a false = κ.getD b false
            · have hvk' : isValidLeeGen D (v₁, κ) = true := h_valid_set_r v κ r hvk hr hvr_f hκ_ab
              obtain ⟨_, _, hκ'_const⟩ := (h_valid_iff v₁ κ).mp hvk'
              rw [hpsi_eval v₁ f' hg'_val, ← Finset.prod_filter_mul_prod_filter_not _ P_act,
                h_filt_v', Finset.prod_singleton, h_R_inact_eq]
              have hκm : κ.getD rep_m false = κ.getD a false := hκ'_const a ha_lt rep_m hrepm_in
              have hfm : f'.getD rep_m false = f'.getD a false := hf'_const a ha_lt rep_m hrepm_in
              rw [hκm, hfm, ← hκ_ab, h_same]
              change _ = _ * (χ_had (κ.getD a false) (f'.getD a false) * I_prod)
              generalize I_prod = Ip
              cases κ.getD a false <;> cases f'.getD a false <;> simp [χ_had] <;> ring
            · have hbne : (κ.getD a false != κ.getD b false) = true := bne_iff_ne.mpr hκ_ab
              rw [hbne]; simp only [↓reduceIte, zero_mul]
              generalize I_prod = Ip
              revert hκ_ab
              cases κ.getD a false <;> cases κ.getD b false <;> cases f'.getD a false <;>
                intro hne <;> try exact absurd rfl hne
              all_goals { simp [χ_had] }

          · 
            obtain ⟨h_disj_v', h_Pact_eq_Cva, h_Cva_split, _, rep₀, rep'₁, rep'₂,
              hrep'_ne, hrep₀_in, hrep'₁_in, hrep'₁_not, hrep'₂_in, hrep'₂_not,
              h_filt_v, h_filt_v'⟩ := h_split_br h_same
            have hκ_ab : κ.getD a false = κ.getD b false :=
              (hκ_const a ha_lt b ((h_same_iff v a b).mp h_same)).symm
            have hvk' : isValidLeeGen D (v₁, κ) = true := h_valid_set_r v κ r hvk hr hvr_f hκ_ab
            obtain ⟨_, _, hκ'_const⟩ := (h_valid_iff v₁ κ).mp hvk'
            have hy₂_in_Cva : y₂ ∈ circleOfFlat D v a := by
              have : sigmaResFlat v a = y₂ := by
                dsimp only [a, y₂]; unfold sigmaResFlat; dsimp only
                have d0 : (4 * r) / 4 = r := by omega
                have m0 : (4 * r) % 4 = 0 := by omega
                simp only [d0, m0, hvr_f, Bool.false_eq_true, ↓reduceIte]
              rw [← this]
              exact ((h_circle_lfp v a ha_lt).2.1 a (h_circle_lfp v a ha_lt).1).2.2
            have hκ_y2 : κ.getD y₂ false = κ.getD a false := hκ_const a ha_lt y₂ hy₂_in_Cva
            let mkPre1 (b0 : Bool) : List Bool := setCircleLabelFlat n (circleOfFlat D v a) b0 f'
            have h_mkPre1_a : ∀ b0, (mkPre1 b0).getD a false = b0 := by
              intro b0; dsimp only [mkPre1]
              rw [h_setLbl_getD _ _ _ a ha_lt, if_pos (h_circle_lfp v a ha_lt).1]
            have h_mkPre1_val : ∀ b0, isValidLeeGen D (v, mkPre1 b0) = true := by
              intro b0; rw [h_valid_iff]
              refine ⟨hv_len, h_setLbl_len _ _ _, fun q hq x hx => ?_⟩
              have hx_lt := ((h_circle_lfp v q hq).2.1 x hx).1
              have hqx : sameCircleFlat D v q x = true := (h_same_iff v q x).mpr hx
              have hxq : sameCircleFlat D v x q = true := by rwa [h_same_symm v x q hx_lt hq]
              by_cases hqa : q ∈ circleOfFlat D v a
              · have hxa : x ∈ circleOfFlat D v a :=
                  (h_same_iff v a x).mp (h_same_trans v a q x ha_lt ((h_same_iff v a q).mpr hqa) hqx)
                dsimp only [mkPre1]
                rw [h_setLbl_getD _ _ _ x hx_lt, if_pos hxa, h_setLbl_getD _ _ _ q hq, if_pos hqa]
              · have hq_not : ¬ P_act q := fun hp_act => hqa ((h_Pact_eq_Cva q).mp hp_act)
                have hxa : x ∉ circleOfFlat D v a := fun hin =>
                  hqa ((h_same_iff v a q).mp (h_same_trans v a x q ha_lt ((h_same_iff v a x).mpr hin) hxq))
                have hx_v' : x ∈ circleOfFlat D v₁ q := ((h_inact q hq hq_not).1 x).mpr hx
                dsimp only [mkPre1]
                rw [h_setLbl_getD _ _ _ x hx_lt, if_neg hxa, h_setLbl_getD _ _ _ q hq, if_neg hqa]
                exact hf'_const q hq x hx_v'
            let S2 : Finset (List Bool) := (Finset.univ : Finset Bool).image mkPre1
            have hS2_sub : S2 ⊆ F_v := by
              intro f hf
              obtain ⟨b0, _, rfl⟩ := Finset.mem_image.mp hf
              exact List.mem_toFinset.mpr (((h_allLbl_spec v).2.1 hv_len _).mpr (h_mkPre1_val b0))
            have hc1_disj_c2 : ∀ q : ℕ, q ∈ circleOfFlat D v₁ a → q ∉ circleOfFlat D v₁ y₂ := by
              intro q hq1 hq2
              have hq_lt := ((h_circle_lfp v₁ a ha_lt).2.1 q hq1).1
              have h1 : sameCircleFlat D v₁ a q = true := (h_same_iff v₁ a q).mpr hq1
              have h2 : sameCircleFlat D v₁ q y₂ = true := by
                rw [h_same_symm v₁ q y₂ hq_lt hy₂_lt, h_same_iff]; exact hq2
              have := h_same_trans v₁ a q y₂ ha_lt h1 h2
              rw [h_disj_v'] at this; cases this
            have h_fout_eq_iff : ∀ (β₁ β₂ b0 : Bool),
                ((v₁, f') == (v₁, setCircleLabelFlat n (circleOfFlat D v₁ a) β₁
                  (setCircleLabelFlat n (circleOfFlat D v₁ y₂) β₂ (mkPre1 b0)))) =
                ((f'.getD a false == β₁) && (f'.getD y₂ false == β₂)) := by
              intro β₁ β₂ b0
              rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
              constructor
              · intro h
                have hf'eq := (Prod.mk.inj h).2
                constructor
                · rw [hf'eq, h_setLbl_getD _ _ _ a ha_lt, if_pos (h_circle_lfp v₁ a ha_lt).1]
                · rw [hf'eq, h_setLbl_getD _ _ _ y₂ hy₂_lt,
                    if_neg (fun hy => hc1_disj_c2 y₂ hy (h_circle_lfp v₁ y₂ hy₂_lt).1),
                    h_setLbl_getD _ _ _ y₂ hy₂_lt, if_pos (h_circle_lfp v₁ y₂ hy₂_lt).1]
              · rintro ⟨hf1, hf2⟩
                congr 1
                apply h_ext_getD false (hf'_len.trans (h_setLbl_len _ _ _).symm)
                intro q hq; rw [hf'_len] at hq
                rw [h_setLbl_getD _ _ _ q hq]
                split_ifs with hq1
                · exact (hf'_const a ha_lt q hq1).trans hf1
                · rw [h_setLbl_getD _ _ _ q hq]
                  split_ifs with hq2
                  · exact (hf'_const y₂ hy₂_lt q hq2).trans hf2
                  · have hqa : q ∉ circleOfFlat D v a := fun hin =>
                      ((h_Cva_split q).mp hin).elim hq1 hq2
                    dsimp only [mkPre1]
                    rw [h_setLbl_getD _ _ _ q hq, if_neg hqa]
            have hS2_zero : ∀ f ∈ F_v, f ∉ S2 →
                purePsi D v κ (v, f) * (leeEdgeCoeffInt D (v, f) (v₁, f') r : ℚ) = 0 := by
              intro f hf_in hf_not
              by_contra hnz
              have he_nz : leeEdgeCoeffInt D (v, f) (v₁, f') r ≠ 0 := by
                intro h0; rw [h0, Int.cast_zero, mul_zero] at hnz; exact hnz rfl
              have hvf_val : isValidLeeGen D (v, f) = true :=
                ((h_allLbl_spec v).2.1 hv_len f).mp (List.mem_toFinset.mp hf_in)
              obtain ⟨_, hf_len, hf_const⟩ := (h_valid_iff v f).mp hvf_val
              unfold leeEdgeCoeffInt at he_nz; dsimp only at he_nz
              change (if v.getD r false then 0 else _) ≠ 0 at he_nz
              rw [if_neg (by rw [hvr_f]; decide)] at he_nz
              change (if !sameCircleFlat D v a b then _ else _) ≠ 0 at he_nz
              rw [h_same] at he_nz; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he_nz
              have h_ex_β : ∃ β₁ β₂ : Bool,
                  f' = setCircleLabelFlat n (circleOfFlat D v₁ a) β₁
                    (setCircleLabelFlat n (circleOfFlat D v₁ y₂) β₂ f) := by
                by_contra hnone; push_neg at hnone
                change (if f.getD a false then _ else _) ≠ 0 at he_nz
                cases hb0 : f.getD a false
                · rw [hb0] at he_nz; simp only [Bool.false_eq_true, ↓reduceIte] at he_nz
                  have h1 : ((v₁, f') == (v₁, setCircleLabelFlat n (circleOfFlat D v₁ a) false
                      (setCircleLabelFlat n (circleOfFlat D v₁ y₂) false f))) = false :=
                    Bool.eq_false_iff.mpr (fun h => hnone false false (Prod.mk.inj (beq_iff_eq.mp h)).2)
                  have h2 : ((v₁, f') == (v₁, setCircleLabelFlat n (circleOfFlat D v₁ a) true
                      (setCircleLabelFlat n (circleOfFlat D v₁ y₂) true f))) = false :=
                    Bool.eq_false_iff.mpr (fun h => hnone true true (Prod.mk.inj (beq_iff_eq.mp h)).2)
                  change ((if ((v₁, f') == (v₁, setCircleLabelFlat n (circleOfFlat D v₁ a) false
                      (setCircleLabelFlat n (circleOfFlat D v₁ y₂) false f))) then _ else 0) +
                    (if ((v₁, f') == (v₁, setCircleLabelFlat n (circleOfFlat D v₁ a) true
                      (setCircleLabelFlat n (circleOfFlat D v₁ y₂) true f))) then _ else 0)) ≠ 0 at he_nz
                  rw [h1, h2] at he_nz; simp at he_nz
                · rw [hb0] at he_nz; simp only [↓reduceIte] at he_nz
                  have h1 : ((v₁, f') == (v₁, setCircleLabelFlat n (circleOfFlat D v₁ a) true
                      (setCircleLabelFlat n (circleOfFlat D v₁ y₂) false f))) = false :=
                    Bool.eq_false_iff.mpr (fun h => hnone true false (Prod.mk.inj (beq_iff_eq.mp h)).2)
                  have h2 : ((v₁, f') == (v₁, setCircleLabelFlat n (circleOfFlat D v₁ a) false
                      (setCircleLabelFlat n (circleOfFlat D v₁ y₂) true f))) = false :=
                    Bool.eq_false_iff.mpr (fun h => hnone false true (Prod.mk.inj (beq_iff_eq.mp h)).2)
                  change ((if ((v₁, f') == (v₁, setCircleLabelFlat n (circleOfFlat D v₁ a) true
                      (setCircleLabelFlat n (circleOfFlat D v₁ y₂) false f))) then _ else 0) +
                    (if ((v₁, f') == (v₁, setCircleLabelFlat n (circleOfFlat D v₁ a) false
                      (setCircleLabelFlat n (circleOfFlat D v₁ y₂) true f))) then _ else 0)) ≠ 0 at he_nz
                  rw [h1, h2] at he_nz; simp at he_nz
              obtain ⟨β₁, β₂, hf'_eq⟩ := h_ex_β
              apply hf_not
              refine Finset.mem_image.mpr ⟨f.getD a false, Finset.mem_univ _, ?_⟩
              apply h_ext_getD false ((h_setLbl_len _ _ _).trans hf_len.symm)
              intro q hq; rw [h_setLbl_len] at hq
              rw [h_setLbl_getD _ _ _ q hq]
              split_ifs with hqa
              · exact (hf_const a ha_lt q hqa).symm
              · have hq1 : q ∉ circleOfFlat D v₁ a := fun h => hqa ((h_Cva_split q).mpr (Or.inl h))
                have hq2 : q ∉ circleOfFlat D v₁ y₂ := fun h => hqa ((h_Cva_split q).mpr (Or.inr h))
                rw [hf'_eq, h_setLbl_getD _ _ _ q hq, if_neg hq1, h_setLbl_getD _ _ _ q hq, if_neg hq2]
            have h_mkPre1_inj : ∀ b₁ ∈ (Finset.univ : Finset Bool),
                ∀ b₂ ∈ (Finset.univ : Finset Bool), mkPre1 b₁ = mkPre1 b₂ → b₁ = b₂ := by
              intro b₁ _ b₂ _ heq
              have h1 := h_mkPre1_a b₁; have h2 := h_mkPre1_a b₂
              rw [heq] at h1; exact h1.symm.trans h2
            rw [← Finset.sum_subset hS2_sub hS2_zero, Finset.sum_image h_mkPre1_inj]
            have h_edge_mkPre1 : ∀ b0 : Bool,
                leeEdgeCoeffInt D (v, mkPre1 b0) (v₁, f') r =
                  if b0 then
                    (if (f'.getD a false == true) && (f'.getD y₂ false == false) then koszulSignInt v r else 0) +
                    (if (f'.getD a false == false) && (f'.getD y₂ false == true) then koszulSignInt v r else 0)
                  else
                    (if (f'.getD a false == false) && (f'.getD y₂ false == false) then koszulSignInt v r else 0) +
                    (if (f'.getD a false == true) && (f'.getD y₂ false == true) then koszulSignInt v r else 0) := by
              intro b0
              unfold leeEdgeCoeffInt; dsimp only
              rw [if_neg (by rw [hvr_f]; decide)]
              change (if !sameCircleFlat D v a b then _ else _) = _
              rw [h_same]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              let c1 := circleOfFlat D v₁ a
              let c2 := circleOfFlat D v₁ y₂
              change (if (mkPre1 b0).getD a false then
                  (if (v₁, f') == (v₁, setCircleLabelFlat n c1 true (setCircleLabelFlat n c2 false (mkPre1 b0))) then koszulSignInt v r else 0) +
                  (if (v₁, f') == (v₁, setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 true (mkPre1 b0))) then koszulSignInt v r else 0)
                else
                  (if (v₁, f') == (v₁, setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 false (mkPre1 b0))) then koszulSignInt v r else 0) +
                  (if (v₁, f') == (v₁, setCircleLabelFlat n c1 true (setCircleLabelFlat n c2 true (mkPre1 b0))) then koszulSignInt v r else 0)) = _
              rw [h_mkPre1_a b0]
              cases b0 <;> simp only [Bool.false_eq_true, ↓reduceIte, c1, c2, h_fout_eq_iff]
            have h_psi_mkPre1 : ∀ b0 : Bool,
                purePsi D v κ (v, mkPre1 b0) = χ_had (κ.getD a false) b0 * I_prod := by
              intro b0
              rw [hpsi_eval v (mkPre1 b0) (h_mkPre1_val b0),
                ← Finset.prod_filter_mul_prod_filter_not _ P_act, h_filt_v, Finset.prod_singleton]
              have hr0_lt := (h_reps_spec v).2.1 rep₀ (by
                have : rep₀ ∈ (circleRepsFlat D v).toFinset.filter P_act := by
                  rw [h_filt_v]; exact Finset.mem_singleton_self _
                exact List.mem_toFinset.mp (Finset.mem_filter.mp this).1)
              have hm0 : (mkPre1 b0).getD rep₀ false = b0 := by
                dsimp only [mkPre1]; rw [h_setLbl_getD _ _ _ rep₀ hr0_lt, if_pos hrep₀_in]
              have hκ0 : κ.getD rep₀ false = κ.getD a false := hκ_const a ha_lt rep₀ hrep₀_in
              rw [hm0, hκ0]
              congr 1
              apply Finset.prod_congr rfl
              intro q hq_in
              have hq_not := (Finset.mem_filter.mp hq_in).2
              have hq_lt := (h_reps_spec v).2.1 q (List.mem_toFinset.mp (Finset.mem_filter.mp hq_in).1)
              have hqa : q ∉ circleOfFlat D v a := fun hin => hq_not (Or.inl hin)
              have hm_in : (mkPre1 b0).getD q false = f'.getD q false := by
                dsimp only [mkPre1]; rw [h_setLbl_getD _ _ _ q hq_lt, if_neg hqa]
              rw [hm_in]
            simp only [h_psi_mkPre1, h_edge_mkPre1, Fintype.sum_bool]
            unfold muEdgeCoeff
            rw [if_pos hr]
            change _ = (if v.getD r false || (κ.getD a false != κ.getD b false) then 0 else _) * _
            rw [hvr_f, ← hκ_ab]; simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            change _ = (if !sameCircleFlat D v a b then _ else _) * _
            rw [h_same]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [hpsi_eval v₁ f' hg'_val, ← Finset.prod_filter_mul_prod_filter_not _ P_act,
              h_filt_v', Finset.prod_pair hrep'_ne, h_R_inact_eq]
            have hκ'1 : κ.getD rep'₁ false = κ.getD a false := hκ'_const a ha_lt rep'₁ hrep'₁_in
            have hκ'2 : κ.getD rep'₂ false = κ.getD a false :=
              (hκ'_const y₂ hy₂_lt rep'₂ hrep'₂_in).trans hκ_y2
            have hf'1 : f'.getD rep'₁ false = f'.getD a false := hf'_const a ha_lt rep'₁ hrep'₁_in
            have hf'2 : f'.getD rep'₂ false = f'.getD y₂ false := hf'_const y₂ hy₂_lt rep'₂ hrep'₂_in
            rw [hκ'1, hκ'2, hf'1, hf'2]
            change _ = _ * ((χ_had (κ.getD a false) (f'.getD a false) *
              χ_had (κ.getD a false) (f'.getD y₂ false)) * I_prod)
            generalize I_prod = Ip
            cases κ.getD a false <;> cases f'.getD a false <;> cases f'.getD y₂ false <;>
              simp [χ_had] <;> ring
        · 
          have hlhs : ∑ f ∈ F_v, purePsi D v κ (v, f) * (leeEdgeCoeffInt D (v, f) (v', f') r : ℚ) = 0 := by
            apply Finset.sum_eq_zero; intro f _
            have he0 : leeEdgeCoeffInt D (v, f) (v', f') r = 0 := by
              unfold leeEdgeCoeffInt; dsimp only
              rw [if_neg (by rw [hvr_f]; decide)]
              have hneq : ∀ u : List Bool, ((v', f') == (v.set r true, u)) = false := fun u =>
                Bool.eq_false_iff.mpr (fun h => hv'_eq (Prod.mk.inj (beq_iff_eq.mp h)).1)
              cases !sameCircleFlat D v (4 * r) (4 * r + 2)
              · cases f.getD (4 * r) false <;> simp [hneq]
              · simp [hneq]
            rw [he0, Int.cast_zero, mul_zero]
          have hrhs : purePsi D (v.set r true) κ (v', f') = 0 := by
            unfold purePsi; simp [hv'_eq]
          rw [hlhs, hrhs, mul_zero]
    · rw [if_neg hg'_in]
      symm
      apply Finset.sum_eq_zero; intro r _
      have hrhs : purePsi D (v.set r true) κ (v', f') = 0 := by
        unfold purePsi
        have hc : (allValidLeeGens D).contains (v', f') = false :=
          Bool.eq_false_iff.mpr hg'_in
        rw [hc]; simp
      rw [hrhs, mul_zero]

  
  have h_take_set_gt : ∀ (xs : List Bool) (i j : ℕ) (b : Bool),
      i < j → (xs.set j b).take i = xs.take i := by
    intro xs
    induction xs with
    | nil => intro i j b _; rfl
    | cons x xs ih =>
        intro i j b hij
        cases i with
        | zero => rfl
        | succ i =>
            cases j with
            | zero => omega
            | succ j =>
                simp only [List.set_cons_succ, List.take_succ_cons]
                congr 1
                exact ih i j b (by omega)

  have h_filter_take_set_lt : ∀ (xs : List Bool) (i j : ℕ),
      i < j → j ≤ xs.length → xs.getD i false = false →
      (((xs.set i true).take j).filter (fun b => b)).length =
        ((xs.take j).filter (fun b => b)).length + 1 := by
    intro xs
    induction xs with
    | nil => intro i j hij hj _; simp at hj; omega
    | cons x xs ih =>
        intro i j hij hj hget
        cases j with
        | zero => omega
        | succ j =>
            cases i with
            | zero =>
                have hx : x = false := by simpa using hget
                subst hx
                simp [List.take_succ_cons]
            | succ i =>
                simp only [List.length_cons] at hj
                have hget' : xs.getD i false = false := by simpa using hget
                have sub := ih i j (by omega) (by omega) hget'
                cases x <;> simp [List.set_cons_succ, List.take_succ_cons, sub]

  have h_lee_sq_purePsi : ∀ (v κ : List Bool),
      isValidLeeGen D (v, κ) = true →
      leeDiff D (leeDiff D (purePsi D v κ)) = 0 := by
    intro v κ hvk
    obtain ⟨hv_len, hκ_len, hκ_const⟩ := (h_valid_iff v κ).mp hvk
    rw [h_lee_purePsi v κ hvk]
    change mkOp (leeDiffCoeffInt D) _ = 0
    rw [h_mkOp_sum_finset]
    let A (r₁ r₂ : ℕ) : ℚ := muEdgeCoeff D v κ r₁ * muEdgeCoeff D (v.set r₁ true) κ r₂
    let B (r₁ r₂ : ℕ) : LeeGen → ℚ := A r₁ r₂ • purePsi D ((v.set r₁ true).set r₂ true) κ
    have h_step2 : ∀ r₁ ∈ Finset.range n,
        mkOp (leeDiffCoeffInt D) (muEdgeCoeff D v κ r₁ • purePsi D (v.set r₁ true) κ) =
          ∑ r₂ ∈ Finset.range n, B r₁ r₂ := by
      intro r₁ hr₁_mem
      have hr₁ : r₁ < n := Finset.mem_range.mp hr₁_mem
      rw [h_mkOp_smul]
      by_cases hμ0 : muEdgeCoeff D v κ r₁ = 0
      · rw [hμ0, zero_smul]
        symm; apply Finset.sum_eq_zero; intro r₂ _
        dsimp only [B, A]; rw [hμ0, zero_mul, zero_smul]
      · have hvr₁_f : v.getD r₁ false = false ∧
            κ.getD (4 * r₁) false = κ.getD (4 * r₁ + 2) false := by
          unfold muEdgeCoeff at hμ0
          rw [if_pos hr₁] at hμ0
          by_contra hnot
          have hcond : (v.getD r₁ false || (κ.getD (4 * r₁) false != κ.getD (4 * r₁ + 2) false)) = true := by
            rw [Bool.or_eq_true, bne_iff_ne]
            by_cases hv1 : v.getD r₁ false = true
            · exact Or.inl hv1
            · right; intro hκ1; apply hnot
              refine ⟨?_, hκ1⟩
              revert hv1; cases v.getD r₁ false <;> simp
          rw [if_pos hcond] at hμ0; exact hμ0 rfl
        have hvk1 := h_valid_set_r v κ r₁ hvk hr₁ hvr₁_f.1 hvr₁_f.2
        change muEdgeCoeff D v κ r₁ • leeDiff D (purePsi D (v.set r₁ true) κ) = _
        rw [h_lee_purePsi (v.set r₁ true) κ hvk1, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro r₂ _
        rw [smul_smul]
    rw [Finset.sum_congr rfl h_step2]
    have hA_lt : ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ < n → A r₁ r₂ + A r₂ r₁ = 0 := by
      intro r₁ r₂ hlt hr₂
      have hr₁ : r₁ < n := by omega
      let v₁ := v.set r₁ true
      let v₂ := v.set r₂ true
      by_cases hvr₁ : v.getD r₁ false = true
      · have h1 : muEdgeCoeff D v κ r₁ = 0 := by
          unfold muEdgeCoeff; rw [if_pos hr₁, hvr₁]; simp only [Bool.true_or, ↓reduceIte]
        have hv₂_r₁ : v₂.getD r₁ false = true := by
          have : v₂.getD r₁ false = v.getD r₁ false := by
            simp [v₂, List.getD_eq_getElem?_getD, Nat.ne_of_gt hlt]
          rw [this, hvr₁]
        have h2 : muEdgeCoeff D v₂ κ r₁ = 0 := by
          unfold muEdgeCoeff; rw [if_pos hr₁, hv₂_r₁]; simp only [Bool.true_or, ↓reduceIte]
        dsimp only [A]; rw [h1, h2]; ring
      · by_cases hvr₂ : v.getD r₂ false = true
        · have h1 : muEdgeCoeff D v κ r₂ = 0 := by
            unfold muEdgeCoeff; rw [if_pos hr₂, hvr₂]; simp only [Bool.true_or, ↓reduceIte]
          have hv₁_r₂ : v₁.getD r₂ false = true := by
            have : v₁.getD r₂ false = v.getD r₂ false := by
              simp [v₁, List.getD_eq_getElem?_getD, Nat.ne_of_lt hlt]
            rw [this, hvr₂]
          have h2 : muEdgeCoeff D v₁ κ r₂ = 0 := by
            unfold muEdgeCoeff; rw [if_pos hr₂, hv₁_r₂]; simp only [Bool.true_or, ↓reduceIte]
          dsimp only [A]; rw [h1, h2]; ring
        · have hvr₁_f : v.getD r₁ false = false := by revert hvr₁; cases v.getD r₁ false <;> simp
          have hvr₂_f : v.getD r₂ false = false := by revert hvr₂; cases v.getD r₂ false <;> simp
          by_cases hκ₁ : κ.getD (4 * r₁) false = κ.getD (4 * r₁ + 2) false
          · by_cases hκ₂ : κ.getD (4 * r₂) false = κ.getD (4 * r₂ + 2) false
            · have hv₁_r₂ : v₁.getD r₂ false = false := by
                have : v₁.getD r₂ false = v.getD r₂ false := by
                  simp [v₁, List.getD_eq_getElem?_getD, Nat.ne_of_lt hlt]
                rw [this, hvr₂_f]
              have hv₂_r₁ : v₂.getD r₁ false = false := by
                have : v₂.getD r₁ false = v.getD r₁ false := by
                  simp [v₂, List.getD_eq_getElem?_getD, Nat.ne_of_gt hlt]
                rw [this, hvr₁_f]
              have h_ks_21 : koszulSignInt v₂ r₁ = koszulSignInt v r₁ := by
                unfold koszulSignInt; dsimp only
                rw [h_take_set_gt v r₁ r₂ true hlt]
              have h_ks_12 : (koszulSignInt v₁ r₂ : ℚ) = -(koszulSignInt v r₂ : ℚ) := by
                unfold koszulSignInt; dsimp only
                rw [h_filter_take_set_lt v r₁ r₂ hlt (by omega) hvr₁_f]
                set cnt := ((v.take r₂).filter (fun b => b)).length
                by_cases hev : cnt % 2 = 0
                · have hodd : (cnt + 1) % 2 ≠ 0 := by omega
                  simp [hev, hodd]
                · have hev' : (cnt + 1) % 2 = 0 := by omega
                  simp [hev, hev']
              let c₁ := κ.getD (4 * r₁) false
              let c₂ := κ.getD (4 * r₂) false
              have hμ_eval : ∀ (w : List Bool) (r : ℕ), r < n → w.getD r false = false →
                  κ.getD (4 * r) false = κ.getD (4 * r + 2) false →
                  muEdgeCoeff D w κ r = (koszulSignInt w r : ℚ) *
                    (if !sameCircleFlat D w (4 * r) (4 * r + 2) then
                      (if κ.getD (4 * r) false then 2 else -2) else 1) := by
                intro w r hr_in hwr hκr
                unfold muEdgeCoeff
                rw [if_pos hr_in, hwr, ← hκr]
                simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                split_ifs <;> ring
              dsimp only [A]
              rw [hμ_eval v r₁ hr₁ hvr₁_f hκ₁, hμ_eval v₁ r₂ hr₂ hv₁_r₂ hκ₂,
                hμ_eval v r₂ hr₂ hvr₂_f hκ₂, hμ_eval v₂ r₁ hr₁ hv₂_r₁ hκ₁,
                h_ks_21, h_ks_12]
              by_cases hc12 : c₁ = c₂
              · 
                have hc_eq : κ.getD (4 * r₂) false = c₁ := hc12.symm
                rw [hc_eq]
                dsimp only [c₁]
                have h_surg_step : ∀ (w : List Bool) (r : ℕ), w.length = n → r < n →
                    w.getD r false = false →
                    ((circleRepsFlat D (w.set r true)).length : ℤ) =
                      ((circleRepsFlat D w).length : ℤ) +
                        (if sameCircleFlat D w (4 * r) (4 * r + 2) then 1 else -1) := by
                  intro w r hw_len hr_in hwr
                  obtain ⟨_, _, hm_br, hs_br⟩ := h_surgery w r hw_len hr_in hwr
                  cases hs : sameCircleFlat D w (4 * r) (4 * r + 2)
                  · have hlen := (hm_br hs).2.1
                    simp only [Bool.false_eq_true, ↓reduceIte]; omega
                  · have hlen := (hs_br hs).2.2.2.1
                    simp only [↓reduceIte]; omega
                have hk_v1 := h_surg_step v r₁ hv_len hr₁ hvr₁_f
                have hk_v12 := h_surg_step v₁ r₂ (by simp [v₁, hv_len]) hr₂ hv₁_r₂
                have hk_v2 := h_surg_step v r₂ hv_len hr₂ hvr₂_f
                have hk_v21 := h_surg_step v₂ r₁ (by simp [v₂, hv_len]) hr₁ hv₂_r₁
                have hv12_comm : v₁.set r₂ true = v₂.set r₁ true :=
                  List.set_comm true true (Nat.ne_of_lt hlt)
                rw [hv12_comm] at hk_v12
                dsimp only [v₁, v₂] at hk_v12 hk_v21 ⊢
                have h_delta_eq :
                    (if sameCircleFlat D v (4 * r₁) (4 * r₁ + 2) then (1 : ℤ) else -1) +
                    (if sameCircleFlat D (v.set r₁ true) (4 * r₂) (4 * r₂ + 2) then 1 else -1) =
                    (if sameCircleFlat D v (4 * r₂) (4 * r₂ + 2) then 1 else -1) +
                    (if sameCircleFlat D (v.set r₂ true) (4 * r₁) (4 * r₁ + 2) then 1 else -1) := by omega
                revert h_delta_eq
                cases sameCircleFlat D v (4 * r₁) (4 * r₁ + 2) <;>
                cases sameCircleFlat D (v.set r₁ true) (4 * r₂) (4 * r₂ + 2) <;>
                cases sameCircleFlat D v (4 * r₂) (4 * r₂ + 2) <;>
                cases sameCircleFlat D (v.set r₂ true) (4 * r₁) (4 * r₁ + 2) <;>
                intro h_d
                all_goals {
                  simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h_d ⊢
                  first | omega | ring
                }
              · 
                have hvk1 := h_valid_set_r v κ r₁ hvk hr₁ hvr₁_f hκ₁
                have hvk2 := h_valid_set_r v κ r₂ hvk hr₂ hvr₂_f hκ₂
                have h_avoid : ∀ (ra rb : ℕ), ra < n → rb < n → ra ≠ rb →
                    v.getD ra false = false →
                    κ.getD (4 * ra) false = κ.getD (4 * ra + 2) false →
                    isValidLeeGen D (v.set ra true, κ) = true →
                    κ.getD (4 * ra) false ≠ κ.getD (4 * rb) false →
                    sameCircleFlat D (v.set ra true) (4 * rb) (4 * rb + 2) =
                      sameCircleFlat D v (4 * rb) (4 * rb + 2) := by
                  intro ra rb hra hrb hne hvra hκra hvka hcol_ne
                  obtain ⟨_, _, hκa_const⟩ := (h_valid_iff (v.set ra true) κ).mp hvka
                  have h_ra_ports : ∀ z : ℕ, z / 4 = ra → κ.getD z false = κ.getD (4 * ra) false := by
                    intro z hz
                    have hsr0 : sigmaResFlat v (4 * ra) = 4 * ra + 1 := by
                      unfold sigmaResFlat
                      have d0 : (4 * ra) / 4 = ra := by omega
                      have m0 : (4 * ra) % 4 = 0 := by omega
                      simp only [d0, m0, hvra, Bool.false_eq_true, ↓reduceIte]
                    have hsr2 : sigmaResFlat v (4 * ra + 2) = 4 * ra + 3 := by
                      unfold sigmaResFlat
                      have d2 : (4 * ra + 2) / 4 = ra := by omega
                      have m2 : (4 * ra + 2) % 4 = 2 := by omega
                      simp only [d2, m2, hvra, Bool.false_eq_true, ↓reduceIte]
                    have hc : z = 4 * ra ∨ z = 4 * ra + 1 ∨ z = 4 * ra + 2 ∨ z = 4 * ra + 3 := by omega
                    rcases hc with rfl | rfl | rfl | rfl
                    · rfl
                    · rw [← hsr0]; exact hκ_const (4 * ra) (by omega) _
                        (((h_circle_lfp v (4 * ra) (by omega)).2.1 _ (h_circle_lfp v (4 * ra) (by omega)).1).2.2)
                    · exact hκra.symm
                    · rw [← hsr2]; exact (hκ_const (4 * ra + 2) (by omega) _
                        (((h_circle_lfp v (4 * ra + 2) (by omega)).2.1 _ (h_circle_lfp v (4 * ra + 2) (by omega)).1).2.2)).trans hκra.symm
                  have hrb_lt : 4 * rb < 4 * n := by omega
                  have h_eq_mem : ∀ x : ℕ,
                      x ∈ circleOfFlat D (v.set ra true) (4 * rb) ↔ x ∈ circleOfFlat D v (4 * rb) := by
                    intro x; constructor
                    · intro hx
                      refine (h_circle_lfp (v.set ra true) (4 * rb) hrb_lt).2.2
                        {z | z ∈ circleOfFlat D v (4 * rb)}
                        (h_circle_lfp v (4 * rb) hrb_lt).1 ?_ x hx
                      intro z hz _
                      have hz_not_ra : z / 4 ≠ ra := by
                        intro h_eq
                        apply hcol_ne
                        rw [← h_ra_ports z h_eq]
                        exact hκ_const (4 * rb) hrb_lt z hz
                      have hres : sigmaResFlat (v.set ra true) z = sigmaResFlat v z := by
                        unfold sigmaResFlat; dsimp only
                        have hget : (v.set ra true).getD (z / 4) false = v.getD (z / 4) false := by
                          simp [List.getD_eq_getElem?_getD, Ne.symm hz_not_ra]
                        rw [hget]
                      rw [hres]
                      exact ⟨((h_circle_lfp v (4 * rb) hrb_lt).2.1 z hz).2.1,
                             ((h_circle_lfp v (4 * rb) hrb_lt).2.1 z hz).2.2⟩
                    · intro hx
                      refine (h_circle_lfp v (4 * rb) hrb_lt).2.2
                        {z | z ∈ circleOfFlat D (v.set ra true) (4 * rb)}
                        (h_circle_lfp (v.set ra true) (4 * rb) hrb_lt).1 ?_ x hx
                      intro z hz' _
                      have hz_not_ra : z / 4 ≠ ra := by
                        intro h_eq
                        apply hcol_ne
                        rw [← h_ra_ports z h_eq]
                        exact hκa_const (4 * rb) hrb_lt z hz'
                      have hres : sigmaResFlat v z = sigmaResFlat (v.set ra true) z := by
                        unfold sigmaResFlat; dsimp only
                        have hget : (v.set ra true).getD (z / 4) false = v.getD (z / 4) false := by
                          simp [List.getD_eq_getElem?_getD, Ne.symm hz_not_ra]
                        rw [hget]
                      rw [hres]
                      exact ⟨((h_circle_lfp (v.set ra true) (4 * rb) hrb_lt).2.1 z hz').2.1,
                             ((h_circle_lfp (v.set ra true) (4 * rb) hrb_lt).2.1 z hz').2.2⟩
                  rw [Bool.eq_iff_iff, h_same_iff, h_same_iff]
                  exact h_eq_mem (4 * rb + 2)
                have hs12 := h_avoid r₁ r₂ hr₁ hr₂ (Nat.ne_of_lt hlt) hvr₁_f hκ₁ hvk1 hc12
                have hs21 := h_avoid r₂ r₁ hr₂ hr₁ (Nat.ne_of_gt hlt) hvr₂_f hκ₂ hvk2 (Ne.symm hc12)
                rw [hs12, hs21]
                ring
            · have hbne : (κ.getD (4 * r₂) false != κ.getD (4 * r₂ + 2) false) = true := bne_iff_ne.mpr hκ₂
              have h1 : muEdgeCoeff D v₁ κ r₂ = 0 := by
                unfold muEdgeCoeff; rw [if_pos hr₂, hbne]; simp only [Bool.or_true, ↓reduceIte]
              have h2 : muEdgeCoeff D v κ r₂ = 0 := by
                unfold muEdgeCoeff; rw [if_pos hr₂, hbne]; simp only [Bool.or_true, ↓reduceIte]
              dsimp only [A]; rw [h1, h2]; ring
          · have hbne : (κ.getD (4 * r₁) false != κ.getD (4 * r₁ + 2) false) = true := bne_iff_ne.mpr hκ₁
            have h1 : muEdgeCoeff D v κ r₁ = 0 := by
              unfold muEdgeCoeff; rw [if_pos hr₁, hbne]; simp only [Bool.or_true, ↓reduceIte]
            have h2 : muEdgeCoeff D v₂ κ r₁ = 0 := by
              unfold muEdgeCoeff; rw [if_pos hr₁, hbne]; simp only [Bool.or_true, ↓reduceIte]
            dsimp only [A]; rw [h1, h2]; ring

    have hB_antisymm : ∀ r₁ ∈ Finset.range n, ∀ r₂ ∈ Finset.range n, B r₁ r₂ + B r₂ r₁ = 0 := by
      intro r₁ hr₁_m r₂ hr₂_m
      have hr₁ : r₁ < n := Finset.mem_range.mp hr₁_m
      have hr₂ : r₂ < n := Finset.mem_range.mp hr₂_m
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · dsimp only [B]
        rw [List.set_comm true true (Nat.ne_of_gt hlt), ← add_smul, hA_lt r₁ r₂ hlt hr₂, zero_smul]
      · have hv1_t : (v.set r₁ true).getD r₁ false = true := by
          have hr1_v : r₁ < v.length := by omega
          simp [List.getD_eq_getElem?_getD, hr1_v]
        have hμ0 : muEdgeCoeff D (v.set r₁ true) κ r₁ = 0 := by
          unfold muEdgeCoeff; rw [if_pos hr₁, hv1_t]; simp only [Bool.true_or, ↓reduceIte]
        dsimp only [B, A]; rw [hμ0, mul_zero, zero_smul, add_zero]
      · dsimp only [B]
        rw [List.set_comm true true (Nat.ne_of_lt hgt), ← add_smul, add_comm (A r₁ r₂),
          hA_lt r₂ r₁ hgt hr₁, zero_smul]

    ext g
    simp only [Pi.zero_apply, Finset.sum_apply]
    set S_g : ℚ := ∑ r₁ ∈ Finset.range n, ∑ r₂ ∈ Finset.range n, B r₁ r₂ g
    have h2S : S_g + S_g = 0 := by
      calc
        S_g + S_g
          = (∑ r₁ ∈ Finset.range n, ∑ r₂ ∈ Finset.range n, B r₁ r₂ g) +
            (∑ r₂ ∈ Finset.range n, ∑ r₁ ∈ Finset.range n, B r₂ r₁ g) := rfl
        _ = (∑ r₁ ∈ Finset.range n, ∑ r₂ ∈ Finset.range n, B r₁ r₂ g) +
            (∑ r₁ ∈ Finset.range n, ∑ r₂ ∈ Finset.range n, B r₂ r₁ g) := by
              rw [Finset.sum_comm (f := fun r₂ r₁ => B r₂ r₁ g)]
        _ = ∑ r₁ ∈ Finset.range n, ∑ r₂ ∈ Finset.range n, (B r₁ r₂ g + B r₂ r₁ g) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro r₁ _
              rw [← Finset.sum_add_distrib]
        _ = 0 := by
              apply Finset.sum_eq_zero; intro r₁ hr₁
              apply Finset.sum_eq_zero; intro r₂ hr₂
              exact congr_fun (hB_antisymm r₁ hr₁ r₂ hr₂) g
    linarith

  
  let hadInv (g₀ : LeeGen) : LeeGen → ℚ :=
    ((allCircleLabelingsFlat D g₀.1).map (fun κ =>
      (((circleRepsFlat D g₀.1).map (fun p =>
        (1 / 2 : ℚ) * χ_had (κ.getD p false) (g₀.2.getD p false))).prod) •
      purePsi D g₀.1 κ)).sum

  have h_hadInv_delta : ∀ g₀ ∈ L_all, ∀ g ∈ L_all,
      hadInv g₀ g = if g = g₀ then 1 else 0 := by
    intro ⟨v₀, f₀⟩ hg₀ ⟨v, f⟩ hg
    have hv₀f₀_val : isValidLeeGen D (v₀, f₀) = true := (h_allValid_spec.2 _).mp hg₀
    have hvf_val : isValidLeeGen D (v, f) = true := (h_allValid_spec.2 _).mp hg
    obtain ⟨hv₀_len, hf₀_len, hf₀_const⟩ := (h_valid_iff v₀ f₀).mp hv₀f₀_val
    obtain ⟨hv_len, hf_len, hf_const⟩ := (h_valid_iff v f).mp hvf_val
    have h_sum_eval : ∀ (us : List (LeeGen → ℚ)) (x : LeeGen),
        us.sum x = (us.map (fun u => u x)).sum := by
      intro us x; induction us with
      | nil => rfl
      | cons u us ih => simp [ih]
    dsimp only [hadInv]
    rw [h_sum_eval, List.map_map]
    by_cases hvv₀ : v = v₀
    · subst hvv₀
      have hc : (allValidLeeGens D).contains (v, f) = true := List.contains_iff_mem.mpr hg
      have h_map_eq : List.map
          ((fun u : LeeGen → ℚ => u (v, f)) ∘ fun κ =>
            ((List.map (fun p => (1 / 2 : ℚ) * χ_had (κ.getD p false) (f₀.getD p false))
              (circleRepsFlat D v)).prod) • purePsi D v κ)
          (allCircleLabelingsFlat D v) =
          (allCircleLabelingsFlat D v).map (fun κ =>
            ((circleRepsFlat D v).map (fun p =>
              (1 / 2 : ℚ) * χ_had (κ.getD p false) (f₀.getD p false) *
                χ_had (κ.getD p false) (f.getD p false))).prod) := by
        apply List.map_congr_left; intro κ _
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, purePsi, hc,
          beq_self_eq_true, Bool.and_self, ↓reduceIte, ← List.prod_map_mul]
        rfl
      rw [h_map_eq, (h_allLbl_spec v).2.2 (fun b p =>
        (1 / 2 : ℚ) * χ_had b (f₀.getD p false) * χ_had b (f.getD p false))]
      have h_orth : ∀ b₁ b₂ : Bool,
          (1 / 2 : ℚ) * χ_had false b₁ * χ_had false b₂ +
          (1 / 2 : ℚ) * χ_had true b₁ * χ_had true b₂ = if b₁ = b₂ then 1 else 0 := by
        intro b₁ b₂; cases b₁ <;> cases b₂ <;> simp [χ_had] <;> norm_num
      simp only [h_orth]
      by_cases hff₀ : f = f₀
      · subst hff₀; simp
      · rw [if_neg (fun h => hff₀ (Prod.mk.inj h).2)]
        have h_ex_diff : ∃ rep ∈ circleRepsFlat D v, f₀.getD rep false ≠ f.getD rep false := by
          by_contra h_all_eq; push_neg at h_all_eq
          apply hff₀
          apply h_ext_getD false (hf_len.trans hf₀_len.symm)
          intro q hq; rw [hf_len] at hq
          obtain ⟨rep, hrep_mem, hrep_q⟩ := (h_reps_spec v).2.2.2 q hq
          have hq_in : q ∈ circleOfFlat D v rep := (h_same_iff v rep q).mp hrep_q
          have hr_lt := (h_reps_spec v).2.1 rep hrep_mem
          rw [hf_const rep hr_lt q hq_in, hf₀_const rep hr_lt q hq_in, (h_all_eq rep hrep_mem).symm]
        obtain ⟨rep, hrep_mem, hrep_ne⟩ := h_ex_diff
        apply List.prod_eq_zero
        rw [List.mem_map]
        exact ⟨rep, hrep_mem, if_neg hrep_ne⟩
    · rw [if_neg (fun h => hvv₀ (Prod.mk.inj h).1)]
      have h_all0 : ∀ κ ∈ allCircleLabelingsFlat D v₀,
          (((fun u : LeeGen → ℚ => u (v, f)) ∘ fun κ =>
            ((List.map (fun p => (1 / 2 : ℚ) * χ_had (κ.getD p false) (f₀.getD p false))
              (circleRepsFlat D v₀)).prod) • purePsi D v₀ κ) κ) = 0 := by
        intro κ _
        simp [Function.comp_apply, Pi.smul_apply, purePsi, hvv₀]
      exact List.sum_eq_zero (fun x hx => by
        obtain ⟨κ, hκ, rfl⟩ := List.mem_map.mp hx; exact h_all0 κ hκ)

  have h_lee_sq_hadInv : ∀ g₀ ∈ L_all, leeDiff D (leeDiff D (hadInv g₀)) = 0 := by
    intro ⟨v₀, f₀⟩ hg₀
    have hv₀_len : v₀.length = n := ((h_valid_iff v₀ f₀).mp ((h_allValid_spec.2 _).mp hg₀)).1
    change mkOp (leeDiffCoeffInt D) (mkOp (leeDiffCoeffInt D) (hadInv (v₀, f₀))) = 0
    dsimp only [hadInv]
    rw [h_mkOp_sum_list, h_mkOp_sum_list, List.map_map, List.map_map]
    have h_zero_each : ∀ κ ∈ allCircleLabelingsFlat D v₀,
        ((mkOp (leeDiffCoeffInt D) ∘ mkOp (leeDiffCoeffInt D) ∘ fun κ =>
          ((List.map (fun p => (1 / 2 : ℚ) * χ_had (κ.getD p false) (f₀.getD p false))
            (circleRepsFlat D v₀)).prod) • purePsi D v₀ κ) κ) = 0 := by
      intro κ hκ
      simp only [Function.comp_apply, h_mkOp_smul]
      have hvk : isValidLeeGen D (v₀, κ) = true := ((h_allLbl_spec v₀).2.1 hv₀_len κ).mp hκ
      change _ • leeDiff D (leeDiff D (purePsi D v₀ κ)) = 0
      rw [h_lee_sq_purePsi v₀ κ hvk, smul_zero]
    exact List.sum_eq_zero (fun u hu => by
      obtain ⟨κ, hκ, h_eq⟩ := List.mem_map.mp hu
      rw [← h_eq]; exact h_zero_each κ hκ)

  have h_lee_sq_zero : ∀ z : LeeGen → ℚ, leeDiff D (leeDiff D z) = 0 := by
    intro z
    let z_hat : LeeGen → ℚ := (L_all.map (fun g₀ => z g₀ • hadInv g₀)).sum
    have hz_eq : ∀ g ∈ L_all, z g = z_hat g := by
      intro g hg
      have h_sum_eval : ∀ (us : List (LeeGen → ℚ)),
          us.sum g = (us.map (fun u => u g)).sum := by
        intro us; induction us with
        | nil => rfl
        | cons u us ih => simp [ih]
      dsimp only [z_hat]
      rw [h_sum_eval, List.map_map, ← List.sum_toFinset _ h_allValid_spec.1]
      rw [Finset.sum_eq_single g]
      · simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul,
          h_hadInv_delta g hg g hg, ↓reduceIte, mul_one]
      · intro g₀ hg₀ hne
        have hg₀_l := List.mem_toFinset.mp hg₀
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul,
          h_hadInv_delta g₀ hg₀_l g hg, if_neg (Ne.symm hne), mul_zero]
      · intro hnot; exact absurd (List.mem_toFinset.mpr hg) hnot
    have hd1 : leeDiff D z = leeDiff D z_hat := h_mkOp_congr (leeDiffCoeffInt D) z z_hat hz_eq
    rw [hd1]
    change mkOp (leeDiffCoeffInt D) (mkOp (leeDiffCoeffInt D) z_hat) = 0
    dsimp only [z_hat]
    rw [h_mkOp_sum_list, h_mkOp_sum_list, List.map_map, List.map_map]
    exact List.sum_eq_zero (fun u hu => by
      obtain ⟨g₀, hg₀, h_eq⟩ := List.mem_map.mp hu
      rw [← h_eq]
      simp only [Function.comp_apply, h_mkOp_smul]
      change z g₀ • leeDiff D (leeDiff D (hadInv g₀)) = 0
      rw [h_lee_sq_hadInv g₀ hg₀, smul_zero])

  
  have h_filter_set_true : ∀ (xs : List Bool) (r : ℕ),
      r < xs.length → xs.getD r false = false →
      (((xs.set r true).filter (fun b => b)).length) =
        ((xs.filter (fun b => b)).length) + 1 := by
    intro xs
    induction xs with
    | nil => intro r hr _; simp at hr
    | cons x xs ih =>
        intro r hr hget
        cases r with
        | zero =>
            have hx : x = false := by simpa using hget
            subst hx; simp [List.filter]
        | succ r =>
            simp only [List.length_cons] at hr
            have sub := ih r (by omega) (by simpa using hget)
            cases x <;> simp [List.set_cons_succ, List.filter, sub]

  have h_hom_shift : ∀ (v : List Bool) (r : ℕ),
      v.length = n → r < n → v.getD r false = false →
      leeHomGrading D (v.set r true) = leeHomGrading D v + 1 := by
    intro v r hv_len hr hvr
    unfold leeHomGrading
    rw [h_filter_set_true v r (by omega) hvr]
    push_cast; ring

  let wt_bool (b : Bool) : ℤ := if b then 1 else -1

  have h_edge_bideg : ∀ (v f : List Bool) (g' : LeeGen) (r : ℕ),
      isValidLeeGen D (v, f) = true → r < n →
      (khEdgeCoeffInt D (v, f) g' r ≠ 0 →
        leeHomGrading D g'.1 = leeHomGrading D v + 1 ∧
        leeQuantumGrading D g' = leeQuantumGrading D (v, f)) ∧
      (leePerturbEdgeCoeffInt D (v, f) g' r ≠ 0 →
        leeHomGrading D g'.1 = leeHomGrading D v + 1 ∧
        leeQuantumGrading D g' = leeQuantumGrading D (v, f) + 4) := by
    intro v f g' r hvf hr
    obtain ⟨hv_len, hf_len, hf_const⟩ := (h_valid_iff v f).mp hvf
    by_cases hvr : v.getD r false = true
    · constructor <;> intro hnz <;> exfalso <;> apply hnz
      · unfold khEdgeCoeffInt; dsimp only; rw [if_pos hvr]
      · unfold leePerturbEdgeCoeffInt; dsimp only; rw [if_pos hvr]
    · have hvr_f : v.getD r false = false := by revert hvr; cases v.getD r false <;> simp
      let v' := v.set r true
      let a := 4 * r
      let b := 4 * r + 2
      let y₂ := 4 * r + 1
      let P_act : ℕ → Prop := fun p => p ∈ circleOfFlat D v a ∨ p ∈ circleOfFlat D v b
      have ha_lt : a < 4 * n := by omega
      have hb_lt : b < 4 * n := by omega
      have hy₂_lt : y₂ < 4 * n := by omega
      have h_hom' : leeHomGrading D v' = leeHomGrading D v + 1 :=
        h_hom_shift v r hv_len hr hvr_f
      obtain ⟨_, h_R_inact_eq, h_merge_br, h_split_br⟩ := h_surgery v r hv_len hr hvr_f
      have h_pgrad_eq : ∀ (w h : List Bool),
          leePGrading D (w, h) = ∑ p ∈ (circleRepsFlat D w).toFinset, wt_bool (h.getD p false) := by
        intro w h
        unfold leePGrading
        rw [← List.sum_toFinset _ (h_reps_spec w).1]
      
      have h_p_merge : sameCircleFlat D v a b = false → ∀ (b_out : Bool),
          leePGrading D (v', setCircleLabelFlat n (circleOfFlat D v' a) b_out f) -
            leePGrading D (v, f) =
          wt_bool b_out - (wt_bool (f.getD a false) + wt_bool (f.getD b false)) := by
        intro h_same b_out
        obtain ⟨h_Cv'a_eq, _, rep₀, rep₂, rep_m, hrep_ne, hrep₀_in, hrep₂_in, hrepm_in,
          h_filt_v, h_filt_v'⟩ := h_merge_br h_same
        rw [h_pgrad_eq, h_pgrad_eq,
          ← Finset.sum_filter_add_sum_filter_not (circleRepsFlat D v').toFinset P_act,
          ← Finset.sum_filter_add_sum_filter_not (circleRepsFlat D v).toFinset P_act,
          h_filt_v', h_filt_v, Finset.sum_singleton, Finset.sum_pair hrep_ne]
        have hrm_lt := (h_reps_spec v').2.1 rep_m (by
          have : rep_m ∈ (circleRepsFlat D v').toFinset.filter P_act := by
            rw [h_filt_v']; exact Finset.mem_singleton_self _
          exact List.mem_toFinset.mp (Finset.mem_filter.mp this).1)
        have h_out_rm : (setCircleLabelFlat n (circleOfFlat D v' a) b_out f).getD rep_m false = b_out := by
          rw [h_setLbl_getD _ _ _ rep_m hrm_lt, if_pos hrepm_in]
        have hf0 : f.getD rep₀ false = f.getD a false := hf_const a ha_lt rep₀ hrep₀_in
        have hf2 : f.getD rep₂ false = f.getD b false := hf_const b hb_lt rep₂ hrep₂_in
        have h_inact_sum :
            (∑ p ∈ (circleRepsFlat D v').toFinset with ¬ P_act p,
              wt_bool ((setCircleLabelFlat n (circleOfFlat D v' a) b_out f).getD p false)) =
            (∑ p ∈ (circleRepsFlat D v).toFinset with ¬ P_act p, wt_bool (f.getD p false)) := by
          rw [h_R_inact_eq]
          apply Finset.sum_congr rfl; intro q hq_in
          have hq_not := (Finset.mem_filter.mp hq_in).2
          have hq_lt := (h_reps_spec v).2.1 q (List.mem_toFinset.mp (Finset.mem_filter.mp hq_in).1)
          have hq_not_cm : q ∉ circleOfFlat D v' a := fun hcm => hq_not ((h_Cv'a_eq q).mp hcm)
          rw [h_setLbl_getD _ _ _ q hq_lt, if_neg hq_not_cm]
        rw [h_out_rm, hf0, hf2, h_inact_sum]
        ring
      
      have h_p_split : sameCircleFlat D v a b = true → ∀ (β₁ β₂ : Bool),
          leePGrading D (v', setCircleLabelFlat n (circleOfFlat D v' a) β₁
            (setCircleLabelFlat n (circleOfFlat D v' y₂) β₂ f)) -
            leePGrading D (v, f) =
          (wt_bool β₁ + wt_bool β₂) - wt_bool (f.getD a false) := by
        intro h_same β₁ β₂
        obtain ⟨_, _, h_Cva_split, _, rep₀, rep'₁, rep'₂,
          hrep'_ne, hrep₀_in, hrep'₁_in, hrep'₁_not, hrep'₂_in, hrep'₂_not,
          h_filt_v, h_filt_v'⟩ := h_split_br h_same
        rw [h_pgrad_eq, h_pgrad_eq,
          ← Finset.sum_filter_add_sum_filter_not (circleRepsFlat D v').toFinset P_act,
          ← Finset.sum_filter_add_sum_filter_not (circleRepsFlat D v).toFinset P_act,
          h_filt_v', h_filt_v, Finset.sum_pair hrep'_ne, Finset.sum_singleton]
        have hr'1_lt := (h_reps_spec v').2.1 rep'₁ (by
          have : rep'₁ ∈ (circleRepsFlat D v').toFinset.filter P_act := by
            rw [h_filt_v']; exact Finset.mem_insert_self _ _
          exact List.mem_toFinset.mp (Finset.mem_filter.mp this).1)
        have hr'2_lt := (h_reps_spec v').2.1 rep'₂ (by
          have : rep'₂ ∈ (circleRepsFlat D v').toFinset.filter P_act := by
            rw [h_filt_v']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact List.mem_toFinset.mp (Finset.mem_filter.mp this).1)
        let fout := setCircleLabelFlat n (circleOfFlat D v' a) β₁
          (setCircleLabelFlat n (circleOfFlat D v' y₂) β₂ f)
        have hout1 : fout.getD rep'₁ false = β₁ := by
          dsimp only [fout]; rw [h_setLbl_getD _ _ _ rep'₁ hr'1_lt, if_pos hrep'₁_in]
        have hout2 : fout.getD rep'₂ false = β₂ := by
          dsimp only [fout]
          rw [h_setLbl_getD _ _ _ rep'₂ hr'2_lt, if_neg hrep'₂_not,
            h_setLbl_getD _ _ _ rep'₂ hr'2_lt, if_pos hrep'₂_in]
        have hf0 : f.getD rep₀ false = f.getD a false := hf_const a ha_lt rep₀ hrep₀_in
        have h_inact_sum :
            (∑ p ∈ (circleRepsFlat D v').toFinset with ¬ P_act p, wt_bool (fout.getD p false)) =
            (∑ p ∈ (circleRepsFlat D v).toFinset with ¬ P_act p, wt_bool (f.getD p false)) := by
          rw [h_R_inact_eq]
          apply Finset.sum_congr rfl; intro q hq_in
          have hq_not := (Finset.mem_filter.mp hq_in).2
          have hq_lt := (h_reps_spec v).2.1 q (List.mem_toFinset.mp (Finset.mem_filter.mp hq_in).1)
          have hqa : q ∉ circleOfFlat D v a := fun hin => hq_not (Or.inl hin)
          have hq1 : q ∉ circleOfFlat D v' a := fun h => hqa ((h_Cva_split q).mpr (Or.inl h))
          have hq2 : q ∉ circleOfFlat D v' y₂ := fun h => hqa ((h_Cva_split q).mpr (Or.inr h))
          dsimp only [fout]
          rw [h_setLbl_getD _ _ _ q hq_lt, if_neg hq1, h_setLbl_getD _ _ _ q hq_lt, if_neg hq2]
        rw [hout1, hout2, hf0, h_inact_sum]
        ring

      have hq_def : ∀ (w h : List Bool),
          leeQuantumGrading D (w, h) =
            leePGrading D (w, h) + leeHomGrading D w +
              (numPosCrossings D : ℤ) - (numNegCrossings D : ℤ) := fun _ _ => rfl
      constructor
      · 
        intro hnz
        unfold khEdgeCoeffInt at hnz; dsimp only at hnz
        rw [if_neg (by rw [hvr_f]; decide)] at hnz
        change (if !sameCircleFlat D v a b then _ else _) ≠ 0 at hnz
        cases h_same : sameCircleFlat D v a b
        · rw [h_same] at hnz; simp only [Bool.not_false, ↓reduceIte] at hnz
          by_cases h_or : (f.getD a false || f.getD b false) = true
          · rw [if_pos h_or] at hnz
            have hg'_eq : g' = (v', setCircleLabelFlat n (circleOfFlat D v' a)
                (f.getD a false && f.getD b false) f) := by
              by_contra hne
              have hb : (g' == (v', setCircleLabelFlat n (circleOfFlat D v' a)
                  (f.getD a false && f.getD b false) f)) = false :=
                Bool.eq_false_iff.mpr (fun h => hne (beq_iff_eq.mp h))
              rw [hb] at hnz; simp at hnz
            rw [hg'_eq]
            refine ⟨h_hom', ?_⟩
            have hp_diff := h_p_merge h_same (f.getD a false && f.getD b false)
            rw [hq_def, hq_def, h_hom']
            have hwt_m : wt_bool (f.getD a false && f.getD b false) -
                (wt_bool (f.getD a false) + wt_bool (f.getD b false)) = -1 := by
              revert h_or
              cases f.getD a false <;> cases f.getD b false <;>
                simp [wt_bool]
            rw [hwt_m] at hp_diff
            omega
          · rw [if_neg h_or] at hnz; exact absurd rfl hnz
        · rw [h_same] at hnz; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnz
          cases hb0 : f.getD a false
          · rw [hb0] at hnz; simp only [Bool.false_eq_true, ↓reduceIte] at hnz
            let fout1 := setCircleLabelFlat n (circleOfFlat D v' a) false
              (setCircleLabelFlat n (circleOfFlat D v' y₂) false f)
            have hg'_eq : g' = (v', fout1) := by
              by_contra hne
              have hb : (g' == (v', fout1)) = false :=
                Bool.eq_false_iff.mpr (fun h => hne (beq_iff_eq.mp h))
              rw [hb] at hnz; simp at hnz
            rw [hg'_eq]
            refine ⟨h_hom', ?_⟩
            have hp_diff := h_p_split h_same false false
            rw [hb0] at hp_diff
            change leePGrading D (v', fout1) - leePGrading D (v, f) = (-1 + -1) - -1 at hp_diff
            rw [hq_def, hq_def, h_hom']
            omega
          · rw [hb0] at hnz; simp only [↓reduceIte] at hnz
            let fout1 := setCircleLabelFlat n (circleOfFlat D v' a) true
              (setCircleLabelFlat n (circleOfFlat D v' y₂) false f)
            let fout2 := setCircleLabelFlat n (circleOfFlat D v' a) false
              (setCircleLabelFlat n (circleOfFlat D v' y₂) true f)
            have hg'_or : g' = (v', fout1) ∨ g' = (v', fout2) := by
              by_contra hnone; push_neg at hnone
              have hb1 : (g' == (v', fout1)) = false :=
                Bool.eq_false_iff.mpr (fun h => hnone.1 (beq_iff_eq.mp h))
              have hb2 : (g' == (v', fout2)) = false :=
                Bool.eq_false_iff.mpr (fun h => hnone.2 (beq_iff_eq.mp h))
              rw [hb1, hb2] at hnz; simp at hnz
            rcases hg'_or with rfl | rfl
            · refine ⟨h_hom', ?_⟩
              have hp_diff := h_p_split h_same true false
              rw [hb0] at hp_diff
              change leePGrading D (v', fout1) - leePGrading D (v, f) = 1 + -1 - 1 at hp_diff
              rw [hq_def, hq_def, h_hom']
              omega
            · refine ⟨h_hom', ?_⟩
              have hp_diff := h_p_split h_same false true
              rw [hb0] at hp_diff
              change leePGrading D (v', fout2) - leePGrading D (v, f) = -1 + 1 - 1 at hp_diff
              rw [hq_def, hq_def, h_hom']
              omega
      · 
        intro hnz
        unfold leePerturbEdgeCoeffInt at hnz; dsimp only at hnz
        rw [if_neg (by rw [hvr_f]; decide)] at hnz
        change (if !sameCircleFlat D v a b then _ else _) ≠ 0 at hnz
        cases h_same : sameCircleFlat D v a b
        · rw [h_same] at hnz; simp only [Bool.not_false, ↓reduceIte] at hnz
          by_cases h_both : (!f.getD a false && !f.getD b false) = true
          · rw [if_pos h_both] at hnz
            have hg'_eq : g' = (v', setCircleLabelFlat n (circleOfFlat D v' a) true f) := by
              by_contra hne
              have hb : (g' == (v', setCircleLabelFlat n (circleOfFlat D v' a) true f)) = false :=
                Bool.eq_false_iff.mpr (fun h => hne (beq_iff_eq.mp h))
              rw [hb] at hnz; simp at hnz
            rw [hg'_eq]
            refine ⟨h_hom', ?_⟩
            have hp_diff := h_p_merge h_same true
            rw [hq_def, hq_def, h_hom']
            have hwt_p : wt_bool true - (wt_bool (f.getD a false) + wt_bool (f.getD b false)) = 3 := by
              revert h_both
              cases f.getD a false <;> cases f.getD b false <;> simp [wt_bool]
            rw [hwt_p] at hp_diff
            omega
          · rw [if_neg h_both] at hnz; exact absurd rfl hnz
        · rw [h_same] at hnz; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnz
          cases hb0 : f.getD a false
          · rw [hb0] at hnz; simp only [Bool.not_false, ↓reduceIte] at hnz
            let fout2 := setCircleLabelFlat n (circleOfFlat D v' a) true
              (setCircleLabelFlat n (circleOfFlat D v' y₂) true f)
            have hg'_eq : g' = (v', fout2) := by
              by_contra hne
              have hb : (g' == (v', fout2)) = false :=
                Bool.eq_false_iff.mpr (fun h => hne (beq_iff_eq.mp h))
              rw [hb] at hnz; simp at hnz
            rw [hg'_eq]
            refine ⟨h_hom', ?_⟩
            have hp_diff := h_p_split h_same true true
            rw [hb0] at hp_diff
            change leePGrading D (v', fout2) - leePGrading D (v, f) = 1 + 1 - -1 at hp_diff
            rw [hq_def, hq_def, h_hom']
            omega
          · rw [hb0] at hnz; simp at hnz

  
  have h_kh_deg : ∀ (i q : ℤ) (x : LeeGen → ℚ),
      IsKhChain D i q x →
      IsKhChain D (i + 1) q (khDiff D x) ∧
      IsKhChain D (i + 1) (q + 4) (leePerturb D x) := by
    intro i q x hx
    constructor
    · intro g' hg'
      unfold khDiff at hg'
      by_cases hc' : (allValidLeeGens D).contains g' = true
      · rw [if_pos hc'] at hg'
        have h_ex_g : ∃ g ∈ allValidLeeGens D, x g * (khDiffCoeffInt D g g' : ℚ) ≠ 0 := by
          by_contra hall0; push_neg at hall0
          exact hg' (List.sum_eq_zero (fun v hv => by
            obtain ⟨g, hg_in, rfl⟩ := List.mem_map.mp hv; exact hall0 g hg_in))
        obtain ⟨⟨v, f⟩, hg_mem, hprod_nz⟩ := h_ex_g
        have hxg_nz : x (v, f) ≠ 0 := fun h0 => hprod_nz (by rw [h0, zero_mul])
        have hc_nz : khDiffCoeffInt D (v, f) g' ≠ 0 := fun h0 =>
          hprod_nz (by rw [h0, Int.cast_zero, mul_zero])
        obtain ⟨_, hi_g, hq_g⟩ := hx (v, f) hxg_nz
        dsimp only at hi_g
        have hvf_val : isValidLeeGen D (v, f) = true := (h_allValid_spec.2 _).mp hg_mem
        unfold khDiffCoeffInt at hc_nz
        rw [if_pos hvf_val] at hc_nz
        have h_ex_r : ∃ r ∈ List.range n, khEdgeCoeffInt D (v, f) g' r ≠ 0 := by
          by_contra hall0; push_neg at hall0
          exact hc_nz (List.sum_eq_zero (fun v' hv' => by
            obtain ⟨r, hr_in, rfl⟩ := List.mem_map.mp hv'; exact hall0 r hr_in))
        obtain ⟨r, hr_mem, hr_nz⟩ := h_ex_r
        obtain ⟨hd_i, hd_q⟩ := (h_edge_bideg v f g' r hvf_val (List.mem_range.mp hr_mem)).1 hr_nz
        exact ⟨hc', by omega, by omega⟩
      · rw [if_neg hc'] at hg'; exact absurd rfl hg'
    · intro g' hg'
      unfold leePerturb at hg'
      by_cases hc' : (allValidLeeGens D).contains g' = true
      · rw [if_pos hc'] at hg'
        have h_ex_g : ∃ g ∈ allValidLeeGens D, x g * (leePerturbCoeffInt D g g' : ℚ) ≠ 0 := by
          by_contra hall0; push_neg at hall0
          exact hg' (List.sum_eq_zero (fun v hv => by
            obtain ⟨g, hg_in, rfl⟩ := List.mem_map.mp hv; exact hall0 g hg_in))
        obtain ⟨⟨v, f⟩, hg_mem, hprod_nz⟩ := h_ex_g
        have hxg_nz : x (v, f) ≠ 0 := fun h0 => hprod_nz (by rw [h0, zero_mul])
        have hc_nz : leePerturbCoeffInt D (v, f) g' ≠ 0 := fun h0 =>
          hprod_nz (by rw [h0, Int.cast_zero, mul_zero])
        obtain ⟨_, hi_g, hq_g⟩ := hx (v, f) hxg_nz
        dsimp only at hi_g
        have hvf_val : isValidLeeGen D (v, f) = true := (h_allValid_spec.2 _).mp hg_mem
        unfold leePerturbCoeffInt at hc_nz
        rw [if_pos hvf_val] at hc_nz
        have h_ex_r : ∃ r ∈ List.range n, leePerturbEdgeCoeffInt D (v, f) g' r ≠ 0 := by
          by_contra hall0; push_neg at hall0
          exact hc_nz (List.sum_eq_zero (fun v' hv' => by
            obtain ⟨r, hr_in, rfl⟩ := List.mem_map.mp hv'; exact hall0 r hr_in))
        obtain ⟨r, hr_mem, hr_nz⟩ := h_ex_r
        obtain ⟨hd_i, hd_q⟩ := (h_edge_bideg v f g' r hvf_val (List.mem_range.mp hr_mem)).2 hr_nz
        exact ⟨hc', by omega, by omega⟩
      · rw [if_neg hc'] at hg'; exact absurd rfl hg'

  have h_khChain_add : ∀ (i q : ℤ) (u w : LeeGen → ℚ),
      IsKhChain D i q u → IsKhChain D i q w → IsKhChain D i q (u + w) := by
    intro i q u w hu hw g hsum
    by_cases hug : u g = 0
    · have hwg : w g ≠ 0 := fun h0 => hsum (by simp [Pi.add_apply, hug, h0])
      exact hw g hwg
    · exact hu g hug

  
  refine ⟨h_op_split, fun i q x hx => ?_⟩
  obtain ⟨hd0_x, hphi_x⟩ := h_kh_deg i q x hx
  obtain ⟨hd0_d0, hphi_d0⟩ := h_kh_deg (i + 1) q (khDiff D x) hd0_x
  obtain ⟨hd0_phi, hphi_phi⟩ := h_kh_deg (i + 1) (q + 4) (leePerturb D x) hphi_x
  let w₀ := khDiff D (khDiff D x)
  let w₁ := khDiff D (leePerturb D x) + leePerturb D (khDiff D x)
  let w₂ := leePerturb D (leePerturb D x)
  have hw₀_ch : IsKhChain D (i + 1 + 1) q w₀ := hd0_d0
  have hw₁_ch : IsKhChain D (i + 1 + 1) (q + 4) w₁ :=
    h_khChain_add (i + 1 + 1) (q + 4) _ _ hd0_phi hphi_d0
  have hw₂_ch : IsKhChain D (i + 1 + 1) (q + 4 + 4) w₂ := hphi_phi
  have h_sum_zero : w₀ + w₁ + w₂ = 0 := by
    have hsq := h_lee_sq_zero x
    rw [h_op_split x, h_op_split (khDiff D x + leePerturb D x)] at hsq
    have hd_add : khDiff D (khDiff D x + leePerturb D x) =
        khDiff D (khDiff D x) + khDiff D (leePerturb D x) :=
      h_mkOp_add (khDiffCoeffInt D) _ _
    have hp_add : leePerturb D (khDiff D x + leePerturb D x) =
        leePerturb D (khDiff D x) + leePerturb D (leePerturb D x) :=
      h_mkOp_add (leePerturbCoeffInt D) _ _
    rw [hd_add, hp_add] at hsq
    dsimp only [w₀, w₁, w₂]
    ext g
    have hg := congr_fun hsq g
    simp only [Pi.add_apply, Pi.zero_apply] at hg ⊢
    linarith
  have hw₀_eq : w₀ = 0 := by
    ext g; by_contra hnz
    have hq0 := (hw₀_ch g hnz).2.2
    have hw1_0 : w₁ g = 0 := by
      by_contra h1; have hq1 := (hw₁_ch g h1).2.2; omega
    have hw2_0 : w₂ g = 0 := by
      by_contra h2; have hq2 := (hw₂_ch g h2).2.2; omega
    have hsum_g := congr_fun h_sum_zero g
    simp only [Pi.add_apply, Pi.zero_apply, hw1_0, hw2_0, add_zero] at hsum_g
    exact hnz hsum_g
  have hw₁_eq : w₁ = 0 := by
    ext g; by_contra hnz
    have hq1 := (hw₁_ch g hnz).2.2
    have hw0_0 : w₀ g = 0 := by rw [hw₀_eq]; rfl
    have hw2_0 : w₂ g = 0 := by
      by_contra h2; have hq2 := (hw₂_ch g h2).2.2; omega
    have hsum_g := congr_fun h_sum_zero g
    simp only [Pi.add_apply, Pi.zero_apply, hw0_0, hw2_0, zero_add, add_zero] at hsum_g
    exact hnz hsum_g
  have hw₂_eq : w₂ = 0 := by
    ext g
    have hsum_g := congr_fun h_sum_zero g
    have hw0_0 : w₀ g = 0 := by rw [hw₀_eq]; rfl
    have hw1_0 : w₁ g = 0 := by rw [hw₁_eq]; rfl
    simp only [Pi.add_apply, Pi.zero_apply, hw0_0, hw1_0, zero_add] at hsum_g
    exact hsum_g
  exact ⟨hd0_x, hphi_x, hw₀_eq, hw₁_eq, hw₂_eq⟩


theorem khovanov_diagram_perm_invariance (D₁ D₂ : PlanarDiagram) (i q : ℤ)
    (h_wf : IsWellFormedDiagram D₁) (h_perm : D₁.Perm D₂) :
    (HasNonzeroKhClass D₁ i q → HasNonzeroKhClass D₂ i q) ∧
    (IsExactKhAt D₁ i q → IsExactKhAt D₂ i q) :=
by
  
  
  
  have h_getD_lt : ∀ {α : Type} (xs : List α) (idx : ℕ) (d : α) (hidx : idx < xs.length),
      xs.getD idx d = xs[idx]'hidx := by
    intro α xs idx d hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rfl
  have h_getD_ge : ∀ {α : Type} (xs : List α) (idx : ℕ) (d : α),
      xs.length ≤ idx → xs.getD idx d = d := by
    intro α xs idx d hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hidx]
    rfl
  have h_ins_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        unfold insertSortedNat
        cases Nat.ble x y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (ih.cons y).trans (List.Perm.swap x y ys)
        · simp only [↓reduceIte]
          exact List.Perm.refl _
  have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl _
    | cons x xs ih =>
        unfold sortNatList
        exact (h_ins_perm x (sortNatList xs)).trans (ih.cons x)
  have h_ble_t : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
  have h_ble_f : ∀ a b : ℕ, Nat.ble a b = false ↔ b < a := by
    intro a b
    rw [Bool.eq_false_iff, Ne, h_ble_t]
    omega
  have h_ins_comm : ∀ (x y : ℕ) (zs : List ℕ),
      insertSortedNat x (insertSortedNat y zs) = insertSortedNat y (insertSortedNat x zs) := by
    intro x y zs
    induction zs with
    | nil =>
        cases hxy : Nat.ble x y <;> cases hyx : Nat.ble y x
        · rw [h_ble_f] at hxy hyx; omega
        · simp only [insertSortedNat, hxy, hyx, Bool.false_eq_true, ↓reduceIte]
        · simp only [insertSortedNat, hxy, hyx, Bool.false_eq_true, ↓reduceIte]
        · rw [h_ble_t] at hxy hyx
          have heq : x = y := le_antisymm hxy hyx
          subst heq
          rfl
    | cons z zs ih =>
        simp only [insertSortedNat]
        cases hxz : Nat.ble x z <;> cases hyz : Nat.ble y z
        · simp only [Bool.false_eq_true, ↓reduceIte, insertSortedNat, hxz, hyz, ih]
        · have hxy : Nat.ble x y = false := by
            rw [h_ble_f] at hxz ⊢; rw [h_ble_t] at hyz; omega
          simp only [Bool.false_eq_true, ↓reduceIte, insertSortedNat, hxz, hyz, hxy]
        · have hyx : Nat.ble y x = false := by
            rw [h_ble_t] at hxz; rw [h_ble_f] at hyz ⊢; omega
          simp only [Bool.false_eq_true, ↓reduceIte, insertSortedNat, hxz, hyz, hyx]
        · simp only [↓reduceIte, insertSortedNat, hxz, hyz]
          cases hxy : Nat.ble x y <;> cases hyx : Nat.ble y x
          · rw [h_ble_f] at hxy hyx; omega
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · rw [h_ble_t] at hxy hyx
            have heq : x = y := le_antisymm hxy hyx
            subst heq
            rfl
  have h_perm_sort_eq : ∀ {xs ys : List ℕ}, xs.Perm ys → sortNatList xs = sortNatList ys := by
    intro xs ys hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp [sortNatList, ih]
    | swap x y zs => simp [sortNatList, h_ins_comm]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have h_arcs_perm : ∀ {A B : PlanarDiagram},
      A.Perm B → (diagramAllArcsFlat A).Perm (diagramAllArcsFlat B) := by
    intro A B hp
    induction hp with
    | nil => exact List.Perm.refl _
    | cons c _ ih =>
        simp only [diagramAllArcsFlat, List.flatMap_cons]
        exact ih.append_left [c.1, c.2.1, c.2.2.1, c.2.2.2.1]
    | swap x y L =>
        simp only [diagramAllArcsFlat, List.flatMap_cons]
        rw [List.perm_iff_count]
        intro a
        simp only [List.count_append, List.count_cons, List.count_nil]
        omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have h_wf_perm : ∀ {A B : PlanarDiagram},
      A.Perm B → IsWellFormedDiagram A → IsWellFormedDiagram B := by
    intro A B hp hA
    unfold IsWellFormedDiagram isWellFormedDiagramBool at hA ⊢
    dsimp only at hA ⊢
    rw [← hp.length_eq, ← h_perm_sort_eq (h_arcs_perm hp)]
    exact hA
  have h_arcs_len : ∀ cs : PlanarDiagram, (diagramAllArcsFlat cs).length = 4 * cs.length := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c tl ih =>
        simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil]
        change 4 + (diagramAllArcsFlat tl).length = 4 * (tl.length + 1)
        omega
  have h_arcs_getD : ∀ (cs : PlanarDiagram) (p : ℕ), p < 4 * cs.length →
      (diagramAllArcsFlat cs).getD p 0 =
        (let c := cs.getD (p / 4) (0, 0, 0, 0, true)
         [c.1, c.2.1, c.2.2.1, c.2.2.2.1].getD (p % 4) 0) := by
    intro cs
    induction cs with
    | nil => intro p hp; simp at hp
    | cons c tl ih =>
        intro p hp
        change ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat tl).getD p 0 = _
        by_cases hp4 : p < 4
        · have hdiv : p / 4 = 0 := by omega
          have hmod : p % 4 = p := by omega
          have hlenL : p < ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat tl).length := by
            simp only [List.length_append, List.length_cons, List.length_nil, h_arcs_len]
            omega
          have hlen4 : p < [c.1, c.2.1, c.2.2.1, c.2.2.2.1].length := by simp [hp4]
          rw [h_getD_lt _ p 0 hlenL, List.getElem_append_left hlen4, hdiv, hmod]
          exact (h_getD_lt [c.1, c.2.1, c.2.2.1, c.2.2.2.1] p 0 hlen4).symm
        · have hp_ge4 : 4 ≤ p := by omega
          have hsub_lt : p - 4 < 4 * tl.length := by
            simp only [List.length_cons] at hp; omega
          have hlenL : p < ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat tl).length := by
            simp only [List.length_append, List.length_cons, List.length_nil, h_arcs_len]
            omega
          have hlen4 : [c.1, c.2.1, c.2.2.1, c.2.2.2.1].length ≤ p := by simp [hp_ge4]
          have hdiv : p / 4 = (p - 4) / 4 + 1 := by omega
          have hmod : p % 4 = (p - 4) % 4 := by omega
          have hsub_len : p - 4 < (diagramAllArcsFlat tl).length := by rw [h_arcs_len]; exact hsub_lt
          rw [h_getD_lt _ p 0 hlenL, List.getElem_append_right hlen4]
          change (diagramAllArcsFlat tl)[p - 4]'hsub_len = _
          rw [← h_getD_lt (diagramAllArcsFlat tl) (p - 4) 0 hsub_len, ih (p - 4) hsub_lt, hdiv, hmod]
          rfl
  have h_mem_dedup : ∀ (xs : List ℕ) (y : ℕ), y ∈ dedupNat xs ↔ y ∈ xs := by
    intro xs
    induction xs with
    | nil => intro y; simp [dedupNat]
    | cons x xs ih =>
        intro y
        unfold dedupNat
        dsimp only
        cases hcon : (dedupNat xs).contains x
        · simp [ih]
        · simp only [↓reduceIte, ih, List.mem_cons]
          have hx : x ∈ xs := (ih x).mp (List.contains_iff_mem.mp hcon)
          exact ⟨fun hy => Or.inr hy, fun h => h.elim (fun hyx => hyx ▸ hx) id⟩
  have h_allBool : ∀ k : ℕ,
      (allBoolLists k).Nodup ∧ ∀ bs : List Bool, bs ∈ allBoolLists k ↔ bs.length = k := by
    intro k
    induction k with
    | zero =>
        refine ⟨List.nodup_singleton [], ?_⟩
        intro bs
        simp [allBoolLists, List.length_eq_zero_iff]
    | succ k ih =>
        obtain ⟨ih_nd, ih_mem⟩ := ih
        unfold allBoolLists
        refine ⟨?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨ih_nd.map (fun _ _ h => List.cons.inj h |>.2),
                  ih_nd.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
          intro a ha b hb hab
          rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
          cases hab
        · intro bs
          cases bs with
          | nil => simp
          | cons b tl =>
              cases b <;> simp [ih_mem]
  have h_set_len : ∀ (m : ℕ) (C : List ℕ) (b : Bool) (f : List Bool),
      (setCircleLabelFlat m C b f).length = 4 * m := by
    intro m C b f
    simp [setCircleLabelFlat]
  have h_set_getD : ∀ (m : ℕ) (C : List ℕ) (b : Bool) (f : List Bool) (p : ℕ), p < 4 * m →
      (setCircleLabelFlat m C b f).getD p false =
        if C.contains p then b else f.getD p false := by
    intro m C b f p hp
    have hlen : p < (setCircleLabelFlat m C b f).length := by rw [h_set_len]; exact hp
    rw [h_getD_lt _ p false hlen]
    simp [setCircleLabelFlat]

  
  
  
  have h_count_dupRange : ∀ (m a : ℕ),
      ((List.range m).flatMap (fun k => [k + 1, k + 1])).count a =
        if 1 ≤ a ∧ a ≤ m then 2 else 0 := by
    intro m a
    induction m with
    | zero =>
        simp only [List.range_zero, List.flatMap_nil, List.count_nil]
        split_ifs with h <;> omega
    | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.count_append, ih]
        by_cases hma : m + 1 = a
        · subst hma
          have hnot : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ m) := by omega
          have hyes : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
              ite_eq_left_iff.mpr (fun h => absurd hyes h)]
          simp
        · have hmem : a ∉ [m + 1, m + 1] := by simp [Ne.symm hma]
          rw [List.count_eq_zero.mpr hmem, add_zero]
          split_ifs <;> omega
  have h_count_map_filter : ∀ (l : List ℕ) (f : ℕ → ℕ) (b : ℕ),
      (l.map f).count b = (l.filter (fun x => f x == b)).length := by
    intro l f b
    induction l with
    | nil => rfl
    | cons x xs ih =>
        by_cases hfx : f x = b
        · simp [hfx, ih]
        · have hbeq : (f x == b) = false :=
            Bool.eq_false_iff.mpr (fun h => hfx (beq_iff_eq.mp h))
          simp [hbeq, hfx, ih]
  have h_wf_comb : ∀ (D : PlanarDiagram), IsWellFormedDiagram D →
      (allValidLeeGens D).Nodup ∧
      (∀ g : LeeGen, g ∈ allValidLeeGens D ↔ isValidLeeGen D g = true) ∧
      (∀ p q : ℕ, p < 4 * D.length →
        (q = sigmaArcFlat D p ↔
          q < 4 * D.length ∧ q ≠ p ∧
            (diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0)) ∧
      (∀ p : ℕ, 4 * D.length ≤ p → sigmaArcFlat D p = p) ∧
      (∀ (v : List Bool) {p q : ℕ}, p < 4 * D.length → q < 4 * D.length →
        sameCircleFlat D v p q = sameCircleFlat D v q p) ∧
      (∀ (v : List Bool) {p q r : ℕ}, p < 4 * D.length →
        sameCircleFlat D v p q = true → sameCircleFlat D v q r = true →
        sameCircleFlat D v p r = true) ∧
      (∀ v : List Bool,
        (circleRepsFlat D v).Nodup ∧
        (∀ r ∈ circleRepsFlat D v, r < 4 * D.length) ∧
        (∀ p < 4 * D.length, ∃! r : ℕ, r ∈ circleRepsFlat D v ∧ sameCircleFlat D v p r = true)) ∧
      (∀ (v f : List Bool), isValidLeeGen D (v, f) = true →
        ∀ p q : ℕ, p < 4 * D.length → q < 4 * D.length →
          sameCircleFlat D v p q = true → f.getD p false = f.getD q false) := by
    intro D hD_wf
    let n := D.length
    let arcs := diagramAllArcsFlat D
    have h_wf_and : Nat.ble 1 n = true ∧
        (sortNatList arcs == (List.range (2 * n)).flatMap (fun k => [k + 1, k + 1])) = true := by
      unfold IsWellFormedDiagram isWellFormedDiagramBool at hD_wf
      exact Bool.and_eq_true _ _ |>.mp hD_wf
    have h_sort_eq : sortNatList arcs = (List.range (2 * n)).flatMap (fun k => [k + 1, k + 1]) :=
      beq_iff_eq.mp h_wf_and.2
    have h_arcs_count : ∀ a : ℕ, arcs.count a = if 1 ≤ a ∧ a ≤ 2 * n then 2 else 0 := by
      intro a
      rw [← (h_sort_perm arcs).count_eq a, h_sort_eq, h_count_dupRange]
    have h_arcs_len_n : arcs.length = 4 * n := h_arcs_len D
    have h_arcs_pos : ∀ q : ℕ, q < 4 * n → 1 ≤ arcs.getD q 0 ∧ arcs.getD q 0 ≤ 2 * n := by
      intro q hq
      have hq_len : q < arcs.length := by omega
      rw [h_getD_lt arcs q 0 hq_len]
      have hmem : arcs[q]'hq_len ∈ arcs := List.getElem_mem hq_len
      have hcnt_pos : 0 < arcs.count (arcs[q]'hq_len) := List.count_pos_iff.mpr hmem
      rw [h_arcs_count] at hcnt_pos
      split_ifs at hcnt_pos with h_in
      · exact h_in
      · omega
    have h_sigmaArc_ge : ∀ p : ℕ, 4 * n ≤ p → sigmaArcFlat D p = p := by
      intro p hp
      unfold sigmaArcFlat
      dsimp only
      have hp_ge : arcs.length ≤ p := by omega
      have hlbl : (diagramAllArcsFlat D).getD p 0 = 0 := h_getD_ge arcs p 0 hp_ge
      have hnone : (List.range (4 * D.length)).find?
          (fun q => (q != p) && ((diagramAllArcsFlat D).getD q 0 == (diagramAllArcsFlat D).getD p 0)) = none := by
        rw [List.find?_eq_none]
        intro q hq htrue
        have hq_lt : q < 4 * n := List.mem_range.mp hq
        have h1 := (h_arcs_pos q hq_lt).1
        rw [hlbl] at htrue
        have heq0 : arcs.getD q 0 = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp htrue).2
        omega
      rw [hnone]
    have h_arcs_eq_map : arcs = (List.range (4 * n)).map (fun q => arcs.getD q 0) := by
      apply List.ext_getElem
      · simp [h_arcs_len_n]
      · intro idx hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        exact (h_getD_lt arcs idx 0 hi1).symm
    have h_sigmaArc_char : ∀ p q : ℕ, p < 4 * n →
        (q = sigmaArcFlat D p ↔ q < 4 * n ∧ q ≠ p ∧ arcs.getD q 0 = arcs.getD p 0) := by
      intro p q hp
      let lbl := arcs.getD p 0
      have hlbl_rng : 1 ≤ lbl ∧ lbl ≤ 2 * n := h_arcs_pos p hp
      let qs := (List.range (4 * n)).filter (fun x => arcs.getD x 0 == lbl)
      have h_qs_nodup : qs.Nodup := List.nodup_range.filter _
      have h_qs_len : qs.length = 2 := by
        have hc := h_arcs_count lbl
        rw [ite_eq_left_iff.mpr (fun h => absurd hlbl_rng h)] at hc
        rw [h_arcs_eq_map, h_count_map_filter] at hc
        exact hc
      have h_qs_mem : ∀ x : ℕ, x ∈ qs ↔ x < 4 * n ∧ arcs.getD x 0 = lbl := by
        intro x
        simp [qs, List.mem_filter, List.mem_range, beq_iff_eq]
      rcases hqs_eq : qs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
      · rw [hqs_eq] at h_qs_len; simp at h_qs_len
      · rw [hqs_eq] at h_qs_len; simp at h_qs_len
      · rw [hqs_eq] at h_qs_nodup h_qs_mem
        have hab : a ≠ b := by
          intro h; exact (List.nodup_cons.mp h_qs_nodup).1 (by simp [h])
        have hp_mem : p ∈ [a, b] := (h_qs_mem p).mpr ⟨hp, rfl⟩
        let q0 := if p = a then b else a
        have hq0_mem : q0 ∈ [a, b] := by
          dsimp [q0]; split_ifs <;> simp
        have hq0_lt : q0 < 4 * n := ((h_qs_mem q0).mp hq0_mem).1
        have hq0_lbl : arcs.getD q0 0 = lbl := ((h_qs_mem q0).mp hq0_mem).2
        have hq0_ne : q0 ≠ p := by
          dsimp [q0]
          rcases List.mem_cons.mp hp_mem with hpa | hp_b
          · rw [hpa]; simp [hab.symm]
          · have hpb : p = b := by simpa using hp_b
            rw [hpb]; simp [hab, hab.symm]
        have h_uniq : ∀ x : ℕ, (x < 4 * n ∧ x ≠ p ∧ arcs.getD x 0 = lbl) ↔ x = q0 := by
          intro x
          constructor
          · rintro ⟨hx_lt, hx_ne, hx_lbl⟩
            have hx_mem : x ∈ [a, b] := (h_qs_mem x).mpr ⟨hx_lt, hx_lbl⟩
            dsimp [q0]
            rcases List.mem_cons.mp hp_mem with hpa | hp_b
            · rw [hpa] at hx_ne ⊢
              simp only [↓reduceIte]
              rcases List.mem_cons.mp hx_mem with hxa | hx_b
              · exact absurd hxa hx_ne
              · simpa using hx_b
            · have hpb : p = b := by simpa using hp_b
              rw [hpb] at hx_ne ⊢
              simp only [hab.symm, ↓reduceIte]
              rcases List.mem_cons.mp hx_mem with hxa | hx_b
              · exact hxa
              · have hxb : x = b := by simpa using hx_b
                exact absurd hxb hx_ne
          · rintro rfl
            exact ⟨hq0_lt, hq0_ne, hq0_lbl⟩
        have h_sig_eq : sigmaArcFlat D p = q0 := by
          unfold sigmaArcFlat
          dsimp only
          let pred : ℕ → Bool := fun x =>
            (x != p) && ((diagramAllArcsFlat D).getD x 0 == (diagramAllArcsFlat D).getD p 0)
          change (match (List.range (4 * D.length)).find? pred with | some x => x | none => p) = q0
          generalize hfind : (List.range (4 * D.length)).find? pred = opt
          cases opt with
          | none =>
              have hn := List.find?_eq_none.mp hfind q0 (List.mem_range.mpr hq0_lt)
              exfalso; apply hn
              dsimp [pred]
              rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
              exact ⟨hq0_ne, hq0_lbl⟩
          | some q1 =>
              have hq1_in : q1 < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
              have hq1_p : pred q1 = true := List.find?_some hfind
              dsimp [pred] at hq1_p
              have hq1_pr := Bool.and_eq_true _ _ |>.mp hq1_p
              exact (h_uniq q1).mp ⟨hq1_in, bne_iff_ne.mp hq1_pr.1, beq_iff_eq.mp hq1_pr.2⟩
        rw [h_sig_eq, h_uniq]
      · rw [hqs_eq] at h_qs_len; simp at h_qs_len
    have h_sigmaArc_lt : ∀ p : ℕ, p < 4 * n ↔ sigmaArcFlat D p < 4 * n := by
      intro p
      by_cases hp : p < 4 * n
      · exact ⟨fun _ => ((h_sigmaArc_char p (sigmaArcFlat D p) hp).mp rfl).1, fun _ => hp⟩
      · have hge : 4 * n ≤ p := by omega
        rw [h_sigmaArc_ge p hge]
    have h_sigmaArc_inv : ∀ p : ℕ, sigmaArcFlat D (sigmaArcFlat D p) = p := by
      intro p
      by_cases hp : p < 4 * n
      · obtain ⟨hq_lt, hq_ne, hq_lbl⟩ := (h_sigmaArc_char p (sigmaArcFlat D p) hp).mp rfl
        exact ((h_sigmaArc_char (sigmaArcFlat D p) p hq_lt).mpr ⟨hp, hq_ne.symm, hq_lbl.symm⟩).symm
      · have hge : 4 * n ≤ p := by omega
        rw [h_sigmaArc_ge p hge, h_sigmaArc_ge p hge]
    have h_sigmaRes_props : ∀ (v : List Bool) (p : ℕ),
        sigmaResFlat v (sigmaResFlat v p) = p ∧ (p < 4 * n ↔ sigmaResFlat v p < 4 * n) := by
      intro v p
      unfold sigmaResFlat
      have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
      cases hv : v.getD (p / 4) false <;> rcases hj with h0 | h1 | h2 | h3
      · have hd : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 1) % 4 = 1 := by omega
        simp only [h0, hv, Bool.false_eq_true, ↓reduceIte, hd, hm]; omega
      · have hd : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 0) % 4 = 0 := by omega
        simp only [h1, hv, Bool.false_eq_true, ↓reduceIte, hd, hm]; omega
      · have hd : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 3) % 4 = 3 := by omega
        simp only [h2, hv, Bool.false_eq_true, ↓reduceIte, hd, hm]; omega
      · have hd : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 2) % 4 = 2 := by omega
        simp only [h3, hv, Bool.false_eq_true, ↓reduceIte, hd, hm]; omega
      · have hd : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 3) % 4 = 3 := by omega
        simp only [h0, hv, ↓reduceIte, hd, hm]; omega
      · have hd : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 2) % 4 = 2 := by omega
        simp only [h1, hv, ↓reduceIte, hd, hm]; omega
      · have hd : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 1) % 4 = 1 := by omega
        simp only [h2, hv, ↓reduceIte, hd, hm]; omega
      · have hd : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 0) % 4 = 0 := by omega
        simp only [h3, hv, ↓reduceIte, hd, hm]; omega
    let stepRel (v : List Bool) (x y : ℕ) : Prop :=
      y = sigmaArcFlat D x ∨ y = sigmaResFlat v x
    have h_stepRel_symm : ∀ (v : List Bool) {x y : ℕ}, stepRel v x y → stepRel v y x := by
      intro v x y hxy
      rcases hxy with rfl | rfl
      · exact Or.inl (h_sigmaArc_inv x).symm
      · exact Or.inr (h_sigmaRes_props v x).1.symm
    have h_rt_symm : ∀ (v : List Bool) {x y : ℕ},
        Relation.ReflTransGen (stepRel v) x y → Relation.ReflTransGen (stepRel v) y x := by
      intro v x y hrt
      induction hrt with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head (h_stepRel_symm v hbc) ih
    let stepFin (v : List Bool) (A : Finset ℕ) : Finset ℕ :=
      A ∪ A.image (sigmaArcFlat D) ∪ A.image (sigmaResFlat v)
    have h_sub_stepFin : ∀ (v : List Bool) (A : Finset ℕ), A ⊆ stepFin v A := by
      intro v A x hx
      simp [stepFin, hx]
    have h_step_toFinset : ∀ (v : List Bool) (L : List ℕ),
        (leeStepPortFlat D v L).toFinset = stepFin v L.toFinset := by
      intro v L
      ext x
      simp only [leeStepPortFlat, stepFin, List.mem_toFinset, h_mem_dedup, List.mem_append,
        List.mem_map, Finset.mem_union, Finset.mem_image]
    have h_iter_toFinset : ∀ (v : List Bool) (k p : ℕ),
        (((leeStepPortFlat D v)^[k]) [p]).toFinset = ((stepFin v)^[k]) {p} := by
      intro v k p
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h_step_toFinset, ih]
    have h_circle_iff : ∀ (v : List Bool) (p : ℕ), p < 4 * n → ∀ q : ℕ,
        sameCircleFlat D v p q = true ↔
          q < 4 * n ∧ Relation.ReflTransGen (stepRel v) p q := by
      intro v p hp q
      unfold sameCircleFlat circleOfFlat
      rw [List.contains_iff_mem, ← List.mem_toFinset]
      change q ∈ (((leeStepPortFlat D v)^[4 * n]) [p]).toFinset ↔ _
      rw [h_iter_toFinset]
      have h_sound : ∀ (k : ℕ) (x : ℕ), x ∈ ((stepFin v)^[k]) {p} →
          x < 4 * n ∧ Relation.ReflTransGen (stepRel v) p x := by
        intro k
        induction k with
        | zero =>
            intro x hx
            simp only [Function.iterate_zero_apply, Finset.mem_singleton] at hx
            subst hx
            exact ⟨hp, Relation.ReflTransGen.refl⟩
        | succ k ih =>
            intro x hx
            rw [Function.iterate_succ_apply'] at hx
            simp only [stepFin, Finset.mem_union, Finset.mem_image] at hx
            rcases hx with (hxA | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
            · exact ih x hxA
            · obtain ⟨hy_lt, hy_rt⟩ := ih y hy
              exact ⟨(h_sigmaArc_lt y).mp hy_lt, hy_rt.tail (Or.inl rfl)⟩
            · obtain ⟨hy_lt, hy_rt⟩ := ih y hy
              exact ⟨(h_sigmaRes_props v y).2.mp hy_lt, hy_rt.tail (Or.inr rfl)⟩
      have h_sub_range : ∀ k : ℕ, ((stepFin v)^[k]) {p} ⊆ Finset.range (4 * n) := by
        intro k x hx
        exact Finset.mem_range.mpr (h_sound k x hx).1
      have h_p_mem : ∀ k : ℕ, p ∈ ((stepFin v)^[k]) {p} := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Function.iterate_succ_apply']
            exact h_sub_stepFin v _ ih
      have h_stab : stepFin v (((stepFin v)^[4 * n]) {p}) = ((stepFin v)^[4 * n]) {p} := by
        by_contra h_neq
        have h_strict : ∀ j < 4 * n,
            ((stepFin v)^[j]) {p} ⊂ ((stepFin v)^[j + 1]) {p} := by
          intro j hj
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · rw [Function.iterate_succ_apply']
            exact h_sub_stepFin v _
          · intro h_eq
            have h_persist : ∀ d : ℕ, ((stepFin v)^[j + d]) {p} = ((stepFin v)^[j]) {p} := by
              intro d
              induction d with
              | zero => simp
              | succ d ihd =>
                  have h1 : j + (d + 1) = (j + d) + 1 := by omega
                  rw [h1, Function.iterate_succ_apply', ihd,
                      ← Function.iterate_succ_apply' (stepFin v), h_eq.symm]
            have h4n : 4 * n = j + (4 * n - j) := by omega
            apply h_neq
            rw [h4n, h_persist (4 * n - j), ← Function.iterate_succ_apply' (stepFin v), h_eq.symm]
        have h_card_lb : ∀ j ≤ 4 * n, j + 1 ≤ (((stepFin v)^[j]) {p}).card := by
          intro j hj
          induction j with
          | zero => simp
          | succ j ihj =>
              have hj_lt : j < 4 * n := by omega
              have hlt := Finset.card_lt_card (h_strict j hj_lt)
              have hprev := ihj (by omega)
              omega
        have h1 := h_card_lb (4 * n) (le_refl _)
        have h2 : (((stepFin v)^[4 * n]) {p}).card ≤ 4 * n := by
          calc (((stepFin v)^[4 * n]) {p}).card
            _ ≤ (Finset.range (4 * n)).card := Finset.card_le_card (h_sub_range (4 * n))
            _ = 4 * n := Finset.card_range (4 * n)
        omega
      have h_comp : ∀ {x : ℕ}, Relation.ReflTransGen (stepRel v) p x →
          x ∈ ((stepFin v)^[4 * n]) {p} := by
        intro x hrt
        induction hrt with
        | refl => exact h_p_mem (4 * n)
        | tail _ hbc ih =>
            rw [← h_stab]
            simp only [stepFin, Finset.mem_union, Finset.mem_image]
            rcases hbc with rfl | rfl
            · exact Or.inl (Or.inr ⟨_, ih, rfl⟩)
            · exact Or.inr ⟨_, ih, rfl⟩
      exact ⟨h_sound (4 * n) q, fun ⟨_, hrt⟩ => h_comp hrt⟩
    have h_same_refl : ∀ (v : List Bool) (p : ℕ), p < 4 * n → sameCircleFlat D v p p = true :=
      fun v p hp => (h_circle_iff v p hp p).mpr ⟨hp, Relation.ReflTransGen.refl⟩
    have h_same_lt : ∀ (v : List Bool) {p q : ℕ}, p < 4 * n → sameCircleFlat D v p q = true → q < 4 * n :=
      fun v {_ _} hp h => ((h_circle_iff v _ hp _).mp h).1
    have h_same_symm : ∀ (v : List Bool) {p q : ℕ}, p < 4 * n → q < 4 * n →
        sameCircleFlat D v p q = sameCircleFlat D v q p := by
      intro v p q hp hq
      rw [Bool.eq_iff_iff, h_circle_iff v p hp q, h_circle_iff v q hq p]
      exact ⟨fun ⟨_, h⟩ => ⟨hp, h_rt_symm v h⟩, fun ⟨_, h⟩ => ⟨hq, h_rt_symm v h⟩⟩
    have h_same_trans : ∀ (v : List Bool) {p q r : ℕ}, p < 4 * n →
        sameCircleFlat D v p q = true → sameCircleFlat D v q r = true →
        sameCircleFlat D v p r = true := by
      intro v p q r hp hpq hqr
      obtain ⟨hq, hrt1⟩ := (h_circle_iff v p hp q).mp hpq
      obtain ⟨hr, hrt2⟩ := (h_circle_iff v q hq r).mp hqr
      exact (h_circle_iff v p hp r).mpr ⟨hr, hrt1.trans hrt2⟩
    have h_same_fn_eq : ∀ (v : List Bool) {p x : ℕ}, p < 4 * n →
        sameCircleFlat D v p x = true →
        (fun q => sameCircleFlat D v x q) = (fun q => sameCircleFlat D v p q) := by
      intro v p x hp hpx
      have hx : x < 4 * n := h_same_lt v hp hpx
      have hxp : sameCircleFlat D v x p = true := by rw [h_same_symm v hx hp]; exact hpx
      funext q
      rw [Bool.eq_iff_iff]
      exact ⟨h_same_trans v hp hpx, h_same_trans v hx hxp⟩
    have h_reps : ∀ v : List Bool,
        (circleRepsFlat D v).Nodup ∧
        (∀ r ∈ circleRepsFlat D v, r < 4 * n) ∧
        (∀ p < 4 * n, ∃! r : ℕ, r ∈ circleRepsFlat D v ∧ sameCircleFlat D v p r = true) := by
      intro v
      refine ⟨List.nodup_range.filter _, ?_, ?_⟩
      · intro r hr
        unfold circleRepsFlat at hr
        exact List.mem_range.mp (List.mem_filter.mp hr).1
      · intro p hp
        generalize hfind : (List.range (4 * n)).find? (fun q => sameCircleFlat D v p q) = opt
        cases opt with
        | none =>
            exfalso
            exact List.find?_eq_none.mp hfind p (List.mem_range.mpr hp) (h_same_refl v p hp)
        | some r0 =>
            have hr0_lt : r0 < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
            have hpr0 : sameCircleFlat D v p r0 = true := List.find?_some hfind
            have hr0_mem : r0 ∈ circleRepsFlat D v := by
              unfold circleRepsFlat
              rw [List.mem_filter]
              refine ⟨List.mem_range.mpr hr0_lt, ?_⟩
              rw [beq_iff_eq, h_same_fn_eq v hp hpr0]
              exact hfind
            refine ⟨r0, ⟨hr0_mem, hpr0⟩, ?_⟩
            rintro r1 ⟨hr1_mem, hpr1⟩
            unfold circleRepsFlat at hr1_mem
            have hr1_find : (List.range (4 * n)).find? (fun q => sameCircleFlat D v r1 q) = some r1 :=
              beq_iff_eq.mp (List.mem_filter.mp hr1_mem).2
            rw [h_same_fn_eq v hp hpr1] at hr1_find
            exact Option.some.inj (hr1_find.symm.trans hfind)
    have h_valid_const : ∀ (v f : List Bool), isValidLeeGen D (v, f) = true →
        ∀ p q : ℕ, p < 4 * n → q < 4 * n →
          sameCircleFlat D v p q = true → f.getD p false = f.getD q false := by
      intro v f hval p q hp _ hpq
      unfold isValidLeeGen at hval
      have h_all : ∀ x < 4 * n,
          f.getD (sigmaArcFlat D x) false = f.getD x false ∧
          f.getD (sigmaResFlat v x) false = f.getD x false := by
        intro x hx
        have hall := (Bool.and_eq_true _ _ |>.mp hval).2
        have hx_pr := List.all_eq_true.mp hall x (List.mem_range.mpr hx)
        have hx_and := Bool.and_eq_true _ _ |>.mp hx_pr
        exact ⟨beq_iff_eq.mp hx_and.1, beq_iff_eq.mp hx_and.2⟩
      obtain ⟨_, hrt⟩ := (h_circle_iff v p hp q).mp hpq
      have h_ind : ∀ {y : ℕ}, Relation.ReflTransGen (stepRel v) p y →
          y < 4 * n ∧ f.getD p false = f.getD y false := by
        intro y hry
        induction hry with
        | refl => exact ⟨hp, rfl⟩
        | tail _ hbc ih =>
            obtain ⟨hb_lt, hb_eq⟩ := ih
            rcases hbc with rfl | rfl
            · exact ⟨(h_sigmaArc_lt _).mp hb_lt, hb_eq.trans (h_all _ hb_lt).1.symm⟩
            · exact ⟨(h_sigmaRes_props v _).2.mp hb_lt, hb_eq.trans (h_all _ hb_lt).2.symm⟩
      exact (h_ind hrt).2
    have h_foldr_circles : ∀ (v : List Bool) (rs : List ℕ),
        rs.Nodup →
        (∀ r ∈ rs, r < 4 * n) →
        (∀ r1 ∈ rs, ∀ r2 ∈ rs, r1 ≠ r2 → ∀ q < 4 * n,
          ¬(sameCircleFlat D v r1 q = true ∧ sameCircleFlat D v r2 q = true)) →
        let L_rs := rs.foldr
          (fun rep acc =>
            let c := circleOfFlat D v rep
            acc.map (fun f => setCircleLabelFlat n c false f) ++
            acc.map (fun f => setCircleLabelFlat n c true f))
          [List.replicate (4 * n) false]
        L_rs.Nodup ∧
        ∀ f : List Bool, f ∈ L_rs ↔
          f.length = 4 * n ∧
          (∀ r ∈ rs, ∀ q < 4 * n, sameCircleFlat D v r q = true → f.getD q false = f.getD r false) ∧
          (∀ q < 4 * n, (∀ r ∈ rs, sameCircleFlat D v r q = false) → f.getD q false = false) := by
      intro v rs
      induction rs with
      | nil =>
          intro _ _ _
          dsimp only [List.foldr_nil]
          refine ⟨List.nodup_singleton _, ?_⟩
          intro f
          simp only [List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and]
          constructor
          · rintro rfl
            refine ⟨List.length_replicate, ?_⟩
            intro q hq
            have hq' : q < (List.replicate (4 * n) false).length := by simp [hq]
            rw [h_getD_lt _ q false hq']
            simp
          · rintro ⟨hlen, hzero⟩
            apply List.ext_getElem
            · simp [hlen]
            · intro idx hi1 hi2
              have hi_lt : idx < 4 * n := by omega
              have hz := hzero idx hi_lt
              rw [h_getD_lt f idx false hi1] at hz
              simp [hz]
      | cons rep rs' ih =>
          intro hnd hrs_lt hrs_disj
          obtain ⟨hrep_not_mem, hrs'_nd⟩ := List.nodup_cons.mp hnd
          have hrep_lt : rep < 4 * n := hrs_lt rep List.mem_cons_self
          have hrs'_lt : ∀ r ∈ rs', r < 4 * n := fun r hr => hrs_lt r (List.mem_cons_of_mem _ hr)
          have hrs'_disj : ∀ r1 ∈ rs', ∀ r2 ∈ rs', r1 ≠ r2 → ∀ q < 4 * n,
              ¬(sameCircleFlat D v r1 q = true ∧ sameCircleFlat D v r2 q = true) :=
            fun r1 hr1 r2 hr2 hne =>
              hrs_disj r1 (List.mem_cons_of_mem _ hr1) r2 (List.mem_cons_of_mem _ hr2) hne
          obtain ⟨ih_nd, ih_mem⟩ := ih hrs'_nd hrs'_lt hrs'_disj
          let acc := rs'.foldr
            (fun r acc =>
              let c := circleOfFlat D v r
              acc.map (fun f => setCircleLabelFlat n c false f) ++
              acc.map (fun f => setCircleLabelFlat n c true f))
            [List.replicate (4 * n) false]
          let c := circleOfFlat D v rep
          have hc_eq : ∀ q : ℕ, c.contains q = sameCircleFlat D v rep q := fun _ => rfl
          have h_disj_rep : ∀ r ∈ rs', ∀ q < 4 * n,
              sameCircleFlat D v rep q = true → sameCircleFlat D v r q = false := by
            intro r hr q hq hrep_q
            have hne : rep ≠ r := fun heq => hrep_not_mem (heq ▸ hr)
            cases hr_q : sameCircleFlat D v r q
            · rfl
            · exfalso
              exact hrs_disj rep List.mem_cons_self r (List.mem_cons_of_mem _ hr) hne q hq ⟨hrep_q, hr_q⟩
          have h_inj_b : ∀ b : Bool,
              ∀ f1 ∈ acc, ∀ f2 ∈ acc,
                setCircleLabelFlat n c b f1 = setCircleLabelFlat n c b f2 → f1 = f2 := by
            intro b f1 hf1 f2 hf2 heq
            obtain ⟨hlen1, _, hout1⟩ := (ih_mem f1).mp hf1
            obtain ⟨hlen2, _, hout2⟩ := (ih_mem f2).mp hf2
            apply List.ext_getElem (hlen1.trans hlen2.symm)
            intro q hq1 hq2
            have hq_lt : q < 4 * n := by omega
            rw [← h_getD_lt f1 q false hq1, ← h_getD_lt f2 q false hq2]
            cases hcq : c.contains q
            · have hget := congr_arg (fun xs => xs.getD q false) heq
              rw [h_set_getD n c b f1 q hq_lt, h_set_getD n c b f2 q hq_lt, hcq] at hget
              simpa using hget
            · have hrep_q : sameCircleFlat D v rep q = true := hc_eq q ▸ hcq
              have hall_f : ∀ r ∈ rs', sameCircleFlat D v r q = false :=
                fun r hr => h_disj_rep r hr q hq_lt hrep_q
              rw [hout1 q hq_lt hall_f, hout2 q hq_lt hall_f]
          dsimp only [List.foldr_cons]
          change (acc.map (fun f => setCircleLabelFlat n c false f) ++
                  acc.map (fun f => setCircleLabelFlat n c true f)).Nodup ∧ _
          refine ⟨?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨ih_nd.map_on (h_inj_b false), ih_nd.map_on (h_inj_b true), ?_⟩
            intro fL hfL fR hfR h_eq
            rcases List.mem_map.mp hfL with ⟨f1, _, rfl⟩
            rcases List.mem_map.mp hfR with ⟨f2, _, rfl⟩
            have hget := congr_arg (fun xs => xs.getD rep false) h_eq
            have hc_rep : c.contains rep = true := by
              rw [hc_eq]; exact h_same_refl v rep hrep_lt
            rw [h_set_getD n c false f1 rep hrep_lt, h_set_getD n c true f2 rep hrep_lt, hc_rep] at hget
            simp at hget
          · intro f
            rw [List.mem_append, List.mem_map, List.mem_map]
            constructor
            · rintro (⟨f0, hf0, rfl⟩ | ⟨f0, hf0, rfl⟩)
              all_goals
                obtain ⟨hlen0, hconst0, hout0⟩ := (ih_mem f0).mp hf0
                have hc_rep : c.contains rep = true := by
                  rw [hc_eq]; exact h_same_refl v rep hrep_lt
                refine ⟨h_set_len n c _ f0, ?_, ?_⟩
                · intro r hr q hq hrq
                  rcases List.mem_cons.mp hr with rfl | hr'
                  · rw [h_set_getD n c _ f0 q hq, h_set_getD n c _ f0 r hrep_lt, hc_eq q, hrq, hc_rep]
                    rfl
                  · have hcq_f : c.contains q = false := by
                      rw [hc_eq]
                      cases hrep_q : sameCircleFlat D v rep q
                      · rfl
                      · exact absurd hrq (by rw [h_disj_rep r hr' q hq hrep_q]; simp)
                    have hcr_f : c.contains r = false := by
                      rw [hc_eq]
                      cases hrep_r : sameCircleFlat D v rep r
                      · rfl
                      · have hrr := h_same_refl v r (hrs'_lt r hr')
                        exact absurd hrr (by rw [h_disj_rep r hr' r (hrs'_lt r hr') hrep_r]; simp)
                    rw [h_set_getD n c _ f0 q hq, h_set_getD n c _ f0 r (hrs'_lt r hr'), hcq_f, hcr_f]
                    simpa using hconst0 r hr' q hq hrq
                · intro q hq hall_out
                  have hcq_f : c.contains q = false := by
                    rw [hc_eq]; exact hall_out rep List.mem_cons_self
                  rw [h_set_getD n c _ f0 q hq, hcq_f]
                  simpa using hout0 q hq (fun r hr => hall_out r (List.mem_cons_of_mem _ hr))
            · rintro ⟨hlen, hconst, hout⟩
              let f0 := setCircleLabelFlat n c false f
              have hf0_mem : f0 ∈ acc := by
                rw [ih_mem]
                refine ⟨h_set_len n c false f, ?_, ?_⟩
                · intro r hr' q hq hrq
                  have hcq_f : c.contains q = false := by
                    rw [hc_eq]
                    cases hrep_q : sameCircleFlat D v rep q
                    · rfl
                    · exact absurd hrq (by rw [h_disj_rep r hr' q hq hrep_q]; simp)
                  have hcr_f : c.contains r = false := by
                    rw [hc_eq]
                    cases hrep_r : sameCircleFlat D v rep r
                    · rfl
                    · have hrr := h_same_refl v r (hrs'_lt r hr')
                      exact absurd hrr (by rw [h_disj_rep r hr' r (hrs'_lt r hr') hrep_r]; simp)
                  dsimp only [f0]
                  rw [h_set_getD n c false f q hq, h_set_getD n c false f r (hrs'_lt r hr'), hcq_f, hcr_f]
                  simpa using hconst r (List.mem_cons_of_mem _ hr') q hq hrq
                · intro q hq hall_out'
                  dsimp only [f0]
                  rw [h_set_getD n c false f q hq]
                  cases hcq : c.contains q
                  · simpa using hout q hq (fun r hr => by
                      rcases List.mem_cons.mp hr with rfl | hr'
                      · exact hc_eq q ▸ hcq
                      · exact hall_out' r hr')
                  · rfl
              have h_recon : setCircleLabelFlat n c (f.getD rep false) f0 = f := by
                apply List.ext_getElem (by rw [h_set_len, hlen])
                intro q hq1 hq2
                have hq_lt : q < 4 * n := by omega
                rw [← h_getD_lt _ q false hq1, ← h_getD_lt f q false hq2,
                    h_set_getD n c (f.getD rep false) f0 q hq_lt]
                cases hcq : c.contains q
                · dsimp only [f0]
                  rw [h_set_getD n c false f q hq_lt, hcq]
                  rfl
                · simp only [↓reduceIte]
                  have hrep_q : sameCircleFlat D v rep q = true := hc_eq q ▸ hcq
                  exact (hconst rep List.mem_cons_self q hq_lt hrep_q).symm
              cases hb : f.getD rep false
              · left; refine ⟨f0, hf0_mem, ?_⟩; rw [← hb]; exact h_recon
              · right; refine ⟨f0, hf0_mem, ?_⟩; rw [← hb]; exact h_recon
    have h_allCircle : ∀ v : List Bool,
        (allCircleLabelingsFlat D v).Nodup ∧
        ∀ f : List Bool, f ∈ allCircleLabelingsFlat D v ↔
          f.length = 4 * n ∧
          ∀ p < 4 * n,
            f.getD (sigmaArcFlat D p) false = f.getD p false ∧
            f.getD (sigmaResFlat v p) false = f.getD p false := by
      intro v
      obtain ⟨hreps_nd, hreps_lt, hreps_uniq⟩ := h_reps v
      have hreps_disj : ∀ r1 ∈ circleRepsFlat D v, ∀ r2 ∈ circleRepsFlat D v, r1 ≠ r2 →
          ∀ q < 4 * n, ¬(sameCircleFlat D v r1 q = true ∧ sameCircleFlat D v r2 q = true) := by
        intro r1 hr1 r2 hr2 hne q hq ⟨h1, h2⟩
        obtain ⟨r0, _, huniq⟩ := hreps_uniq q hq
        have hq1 : sameCircleFlat D v q r1 = true := by
          rw [h_same_symm v hq (hreps_lt r1 hr1)]; exact h1
        have hq2 : sameCircleFlat D v q r2 = true := by
          rw [h_same_symm v hq (hreps_lt r2 hr2)]; exact h2
        exact hne ((huniq r1 ⟨hr1, hq1⟩).trans (huniq r2 ⟨hr2, hq2⟩).symm)
      obtain ⟨hL_nd, hL_mem⟩ := h_foldr_circles v (circleRepsFlat D v) hreps_nd hreps_lt hreps_disj
      unfold allCircleLabelingsFlat
      refine ⟨hL_nd, ?_⟩
      intro f
      rw [hL_mem f]
      constructor
      · rintro ⟨hlen, hconst, _⟩
        refine ⟨hlen, ?_⟩
        intro p hp
        obtain ⟨r0, ⟨hr0_mem, hpr0⟩, _⟩ := hreps_uniq p hp
        have hr0_lt : r0 < 4 * n := hreps_lt r0 hr0_mem
        have hr0p : sameCircleFlat D v r0 p = true := by
          rw [h_same_symm v hr0_lt hp]; exact hpr0
        have hp_arc : sigmaArcFlat D p < 4 * n := (h_sigmaArc_lt p).mp hp
        have hp_res : sigmaResFlat v p < 4 * n := (h_sigmaRes_props v p).2.mp hp
        have hr0_arc : sameCircleFlat D v r0 (sigmaArcFlat D p) = true := by
          have hstep : sameCircleFlat D v p (sigmaArcFlat D p) = true :=
            (h_circle_iff v p hp _).mpr ⟨hp_arc, Relation.ReflTransGen.single (Or.inl rfl)⟩
          exact h_same_trans v hr0_lt hr0p hstep
        have hr0_res : sameCircleFlat D v r0 (sigmaResFlat v p) = true := by
          have hstep : sameCircleFlat D v p (sigmaResFlat v p) = true :=
            (h_circle_iff v p hp _).mpr ⟨hp_res, Relation.ReflTransGen.single (Or.inr rfl)⟩
          exact h_same_trans v hr0_lt hr0p hstep
        rw [hconst r0 hr0_mem p hp hr0p,
            hconst r0 hr0_mem (sigmaArcFlat D p) hp_arc hr0_arc,
            hconst r0 hr0_mem (sigmaResFlat v p) hp_res hr0_res]
        exact ⟨rfl, rfl⟩
      · rintro ⟨hlen, hstep_eq⟩
        refine ⟨hlen, ?_, ?_⟩
        · intro r hr q hq hrq
          have h_ind : ∀ {y : ℕ}, Relation.ReflTransGen (stepRel v) r y →
              y < 4 * n ∧ f.getD y false = f.getD r false := by
            intro y hry
            induction hry with
            | refl => exact ⟨hreps_lt r hr, rfl⟩
            | tail _ hbc ih =>
                obtain ⟨hb_lt, hb_eq⟩ := ih
                rcases hbc with rfl | rfl
                · exact ⟨(h_sigmaArc_lt _).mp hb_lt, (hstep_eq _ hb_lt).1.trans hb_eq⟩
                · exact ⟨(h_sigmaRes_props v _).2.mp hb_lt, (hstep_eq _ hb_lt).2.trans hb_eq⟩
          exact (h_ind ((h_circle_iff v r (hreps_lt r hr) q).mp hrq).2).2
        · intro q hq hall_false
          obtain ⟨r0, ⟨hr0_mem, hqr0⟩, _⟩ := hreps_uniq q hq
          have hr0q : sameCircleFlat D v r0 q = true := by
            rw [h_same_symm v (hreps_lt r0 hr0_mem) hq]; exact hqr0
          exact absurd hr0q (by rw [hall_false r0 hr0_mem]; simp)
    have h_allValid : (allValidLeeGens D).Nodup ∧
        ∀ g : LeeGen, g ∈ allValidLeeGens D ↔ isValidLeeGen D g = true := by
      unfold allValidLeeGens
      obtain ⟨hb_nd, hb_mem⟩ := h_allBool n
      refine ⟨?_, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro v _
          exact (h_allCircle v).1.map (fun _ _ h => Prod.mk.inj h |>.2)
        · refine hb_nd.imp ?_
          intro v1 v2 hne g hg1 hg2
          rcases List.mem_map.mp hg1 with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hg2 with ⟨_, _, h_eq⟩
          exact hne (Prod.mk.inj h_eq).1.symm
      · intro ⟨v, f⟩
        rw [List.mem_flatMap]
        unfold isValidLeeGen
        dsimp only
        constructor
        · rintro ⟨v', hv', hmem_f⟩
          rcases List.mem_map.mp hmem_f with ⟨f', hf', hpair⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          have hv_len : v'.length = n := (hb_mem v').mp hv'
          obtain ⟨hf_len, hf_step⟩ := (h_allCircle v').2 f' |>.mp hf'
          rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, List.all_eq_true]
          refine ⟨⟨hv_len, hf_len⟩, ?_⟩
          intro p hp
          obtain ⟨ha, hr⟩ := hf_step p (List.mem_range.mp hp)
          rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
          exact ⟨ha, hr⟩
        · intro hval
          have hand12 := Bool.and_eq_true _ _ |>.mp hval
          have hand1 := Bool.and_eq_true _ _ |>.mp hand12.1
          have hv_len : v.length = n := beq_iff_eq.mp hand1.1
          have hf_len : f.length = 4 * n := beq_iff_eq.mp hand1.2
          have hall := List.all_eq_true.mp hand12.2
          refine ⟨v, (hb_mem v).mpr hv_len, List.mem_map.mpr ⟨f, ?_, rfl⟩⟩
          rw [(h_allCircle v).2 f]
          refine ⟨hf_len, ?_⟩
          intro p hp
          have hpr := Bool.and_eq_true _ _ |>.mp (hall p (List.mem_range.mpr hp))
          exact ⟨beq_iff_eq.mp hpr.1, beq_iff_eq.mp hpr.2⟩
    exact ⟨h_allValid.1, h_allValid.2, h_sigmaArc_char, h_sigmaArc_ge,
           h_same_symm, h_same_trans, h_reps, h_valid_const⟩

  
  
  
  let swapCrossIdx (r k : ℕ) : ℕ :=
    if k = r then r + 1 else if k = r + 1 then r else k
  let swapPortIdx (r p : ℕ) : ℕ :=
    4 * swapCrossIdx r (p / 4) + p % 4
  let swapGen (r : ℕ) (g : LeeGen) : LeeGen :=
    (swapListAdj g.1 r, swapPortBlock4 g.2 r false)
  let swapSignInt (r : ℕ) (v : List Bool) : ℤ :=
    if v.getD r false && v.getD (r + 1) false then -1 else 1
  let swapSign (r : ℕ) (v : List Bool) : ℚ :=
    (swapSignInt r v : ℚ)
  let swapChainMap (D' : PlanarDiagram) (r : ℕ) (x : LeeGen → ℚ) : LeeGen → ℚ :=
    fun g' =>
      if (allValidLeeGens D').contains g' then
        swapSign r g'.1 * x (swapGen r g')
      else 0

  have h_crossIdx_inv : ∀ r k : ℕ, swapCrossIdx r (swapCrossIdx r k) = k := by
    intro r k
    dsimp [swapCrossIdx]
    split_ifs <;> omega
  have h_crossIdx_lt : ∀ {r m : ℕ}, r + 1 < m → ∀ k : ℕ, swapCrossIdx r k < m ↔ k < m := by
    intro r m hrm k
    dsimp [swapCrossIdx]
    split_ifs <;> omega
  have h_portIdx_div_mod : ∀ r p : ℕ,
      (swapPortIdx r p) / 4 = swapCrossIdx r (p / 4) ∧ (swapPortIdx r p) % 4 = p % 4 := by
    intro r p
    dsimp [swapPortIdx]
    omega
  have h_portIdx_inv : ∀ r p : ℕ, swapPortIdx r (swapPortIdx r p) = p := by
    intro r p
    obtain ⟨hd, hm⟩ := h_portIdx_div_mod r p
    dsimp [swapPortIdx]
    rw [hd, hm, h_crossIdx_inv]
    omega
  have h_portIdx_4k : ∀ (r k j : ℕ), j < 4 →
      swapPortIdx r (4 * k + j) = 4 * swapCrossIdx r k + j := by
    intro r k j hj
    dsimp [swapPortIdx]
    have hd : (4 * k + j) / 4 = k := by omega
    have hm : (4 * k + j) % 4 = j := by omega
    rw [hd, hm]
  have h_portIdx_lt : ∀ {r n : ℕ}, r + 1 < n → ∀ p : ℕ, swapPortIdx r p < 4 * n ↔ p < 4 * n := by
    intro r n hrn p
    have h1 : p / 4 < n ↔ p < 4 * n := by omega
    have h2 : swapCrossIdx r (p / 4) < n ↔ p / 4 < n := h_crossIdx_lt hrn (p / 4)
    dsimp [swapPortIdx]
    omega

  have h_swapList_len : ∀ {α : Type} (xs : List α) (r : ℕ),
      (swapListAdj xs r).length = xs.length := by
    intro α xs r
    unfold swapListAdj
    split_ifs <;> simp [List.length_set]
  have h_swapList_getElem : ∀ {α : Type} (xs : List α) (r : ℕ) (hr : r + 1 < xs.length)
      (k : ℕ) (hk : k < (swapListAdj xs r).length),
      (swapListAdj xs r)[k]'hk =
        xs[swapCrossIdx r k]'((h_crossIdx_lt hr k).mpr ((h_swapList_len xs r) ▸ hk)) := by
    intro α xs r hr k hk
    have h_idx_eq : ∀ {m1 m2 : ℕ} (hm : m1 = m2) (h1 : m1 < xs.length) (h2 : m2 < xs.length),
        xs[m1]'h1 = xs[m2]'h2 := by
      rintro m1 _ rfl _ _; rfl
    unfold swapListAdj
    simp only [hr, ↓reduceDIte, List.getElem_set]
    dsimp [swapCrossIdx]
    split_ifs <;> first | omega | (apply h_idx_eq; (try split_ifs) <;> omega)
  have h_swapList_inv : ∀ {α : Type} (xs : List α) (r : ℕ),
      swapListAdj (swapListAdj xs r) r = xs := by
    intro α xs r
    by_cases hr : r + 1 < xs.length
    · have hr' : r + 1 < (swapListAdj xs r).length := by rw [h_swapList_len]; exact hr
      apply List.ext_getElem (by rw [h_swapList_len, h_swapList_len])
      intro k hk1 hk2
      rw [h_swapList_getElem _ r hr' k hk1, h_swapList_getElem xs r hr]
      simp [h_crossIdx_inv]
    · unfold swapListAdj
      simp [hr]
  have h_swapList_getD : ∀ {α : Type} (xs : List α) (r : ℕ) (d : α),
      r + 1 < xs.length →
      ∀ k : ℕ, (swapListAdj xs r).getD k d = xs.getD (swapCrossIdx r k) d := by
    intro α xs r d hr k
    by_cases hk : k < xs.length
    · have hk1 : k < (swapListAdj xs r).length := by rw [h_swapList_len]; exact hk
      have hk2 : swapCrossIdx r k < xs.length := (h_crossIdx_lt hr k).mpr hk
      rw [h_getD_lt _ k d hk1, h_getD_lt xs _ d hk2, h_swapList_getElem xs r hr k hk1]
    · have hge1 : (swapListAdj xs r).length ≤ k := by rw [h_swapList_len]; omega
      have hge2 : xs.length ≤ swapCrossIdx r k := by
        have := (h_crossIdx_lt hr k).not; omega
      rw [h_getD_ge _ k d hge1, h_getD_ge xs _ d hge2]
  have h_swapList_zero : ∀ {α : Type} (a b : α) (tl : List α),
      swapListAdj (a :: b :: tl) 0 = b :: a :: tl := by
    intro α a b tl
    rfl
  have h_swapList_succ : ∀ {α : Type} (c : α) (tl : List α) (r : ℕ),
      swapListAdj (c :: tl) (r + 1) = c :: swapListAdj tl r := by
    intro α c tl r
    by_cases hr : r + 1 < tl.length
    · have hr' : (r + 1) + 1 < (c :: tl).length := by simp; omega
      apply List.ext_getElem (by simp [h_swapList_len])
      intro k hk1 hk2
      rw [h_swapList_getElem (c :: tl) (r + 1) hr' k hk1]
      cases k with
      | zero => rfl
      | succ k' =>
          have hk'_sw : k' < (swapListAdj tl r).length := by simp at hk2; exact hk2
          have hsh : swapCrossIdx (r + 1) (k' + 1) = swapCrossIdx r k' + 1 := by
            dsimp [swapCrossIdx]; split_ifs <;> omega
          simp only [List.getElem_cons_succ, h_swapList_getElem tl r hr k' hk'_sw, hsh]
    · unfold swapListAdj
      simp [hr]
  have h_swapList_perm : ∀ {α : Type} (xs : List α) (r : ℕ), (swapListAdj xs r).Perm xs := by
    intro α xs r
    induction r generalizing xs with
    | zero =>
        rcases xs with _ | ⟨a, _ | ⟨b, tl⟩⟩
        · exact List.Perm.refl _
        · exact List.Perm.refl _
        · rw [h_swapList_zero]
          exact List.Perm.swap a b tl
    | succ r ih =>
        rcases xs with _ | ⟨c, tl⟩
        · exact List.Perm.refl _
        · rw [h_swapList_succ]
          exact (ih tl).cons c
  have h_swapList_set : ∀ (v : List Bool) (r k : ℕ) (b : Bool),
      r + 1 < v.length → k < v.length →
      (swapListAdj v r).set (swapCrossIdx r k) b = swapListAdj (v.set k b) r := by
    intro v r k b hr hk
    have hr_set : r + 1 < (v.set k b).length := by rw [List.length_set]; exact hr
    apply List.ext_getElem (by simp [h_swapList_len, List.length_set])
    intro idx hi1 hi2
    rw [List.getElem_set, h_swapList_getElem (v.set k b) r hr_set idx hi2, List.getElem_set]
    have hk_iff : swapCrossIdx r k = idx ↔ k = swapCrossIdx r idx := by
      constructor <;> (intro h; have := congr_arg (swapCrossIdx r) h; simpa [h_crossIdx_inv] using this)
    by_cases h_eq : swapCrossIdx r k = idx
    · rw [ite_eq_left_iff.mpr (fun h => absurd h_eq h),
          ite_eq_left_iff.mpr (fun h => absurd (hk_iff.mp h_eq) h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h_eq),
          ite_eq_right_iff.mpr (fun h => absurd (hk_iff.mpr h) h_eq),
          h_swapList_getElem v r hr idx]

  have h_swapBlock_len : ∀ (ys : List Bool) (r : ℕ),
      (swapPortBlock4 ys r false).length = ys.length := by
    intro ys r
    simp [swapPortBlock4]
  have h_swapBlock_getD : ∀ {r n : ℕ}, r + 1 < n →
      ∀ (ys : List Bool), ys.length = 4 * n →
      ∀ p : ℕ, (swapPortBlock4 ys r false).getD p false = ys.getD (swapPortIdx r p) false := by
    intro r n hrn ys hys p
    by_cases hp : p < 4 * n
    · have hp_len : p < (swapPortBlock4 ys r false).length := by rw [h_swapBlock_len, hys]; exact hp
      rw [h_getD_lt _ p false hp_len]
      simp only [swapPortBlock4, List.getElem_map, List.getElem_range]
      dsimp only [swapPortIdx, swapCrossIdx]
      by_cases hpr : p / 4 = r
      · simp [hpr]
      · by_cases hpr1 : p / 4 = r + 1
        · simp [hpr1]
        · have h1 : (p / 4 == r) = false := Bool.eq_false_iff.mpr (fun h => hpr (beq_iff_eq.mp h))
          have h2 : (p / 4 == r + 1) = false := Bool.eq_false_iff.mpr (fun h => hpr1 (beq_iff_eq.mp h))
          have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
          simp [hpr, hpr1, h1, h2, hp_eq]
    · have hge1 : (swapPortBlock4 ys r false).length ≤ p := by rw [h_swapBlock_len, hys]; omega
      have hge2 : ys.length ≤ swapPortIdx r p := by
        rw [hys]; have := (h_portIdx_lt hrn p).not; omega
      rw [h_getD_ge _ p false hge1, h_getD_ge ys _ false hge2]
  have h_swapBlock_inv : ∀ {r n : ℕ}, r + 1 < n →
      ∀ (ys : List Bool), ys.length = 4 * n →
      swapPortBlock4 (swapPortBlock4 ys r false) r false = ys := by
    intro r n hrn ys hys
    have hys1 : (swapPortBlock4 ys r false).length = 4 * n := by rw [h_swapBlock_len, hys]
    apply List.ext_getElem (by rw [h_swapBlock_len, h_swapBlock_len])
    intro p hp1 hp2
    rw [← h_getD_lt _ p false hp1, ← h_getD_lt ys p false hp2,
        h_swapBlock_getD hrn _ hys1 p, h_swapBlock_getD hrn ys hys, h_portIdx_inv]

  
  let bSign (b : Bool) : ℤ := if b then -1 else 1
  have h_bSign_sq : ∀ b : Bool, bSign b * bSign b = 1 := by intro b; cases b <;> rfl
  have h_koszul_prod_aux : ∀ xs : List Bool,
      (if (xs.filter (fun b => b)).length % 2 == 0 then (1 : ℤ) else -1) =
        (xs.map bSign).prod := by
    intro xs
    induction xs with
    | nil => rfl
    | cons b tl ih =>
        cases b
        · change (if (tl.filter (fun b => b)).length % 2 == 0 then (1 : ℤ) else -1) =
            1 * (tl.map bSign).prod
          rw [one_mul]
          exact ih
        · simp only [List.filter_cons, ↓reduceIte, List.length_cons, List.map_cons,
            List.prod_cons, bSign, ← ih]
          let m := (tl.filter (fun b => b)).length
          change (if (m + 1) % 2 == 0 then (1 : ℤ) else -1) = -1 * (if m % 2 == 0 then 1 else -1)
          rcases Nat.mod_two_eq_zero_or_one m with hm | hm
          · have hm1 : (m + 1) % 2 = 1 := by omega
            simp [hm, hm1]
          · have hm1 : (m + 1) % 2 = 0 := by omega
            simp [hm, hm1]
  have h_koszul_prod : ∀ (w : List Bool) (m : ℕ),
      koszulSignInt w m = ((w.take m).map bSign).prod := fun w m => h_koszul_prod_aux (w.take m)
  have h_koszul_succ : ∀ (w : List Bool) (m : ℕ), m < w.length →
      koszulSignInt w (m + 1) = koszulSignInt w m * bSign (w.getD m false) := by
    intro w m hm
    rw [h_koszul_prod, h_koszul_prod, List.take_add_one, List.getElem?_eq_getElem hm,
        ← h_getD_lt w m false hm]
    simp [List.map_append, List.prod_append]
  have h_swapSignInt_sq : ∀ (r : ℕ) (w : List Bool), swapSignInt r w * swapSignInt r w = 1 := by
    intro r w
    dsimp [swapSignInt]
    cases w.getD r false && w.getD (r + 1) false <;> rfl
  have h_swapSignInt_symm : ∀ (r : ℕ) (w : List Bool), r + 1 < w.length →
      swapSignInt r (swapListAdj w r) = swapSignInt r w := by
    intro r w hr
    dsimp [swapSignInt]
    rw [h_swapList_getD w r false hr r, h_swapList_getD w r false hr (r + 1)]
    have h1 : swapCrossIdx r r = r + 1 := by dsimp [swapCrossIdx]; simp
    have h2 : swapCrossIdx r (r + 1) = r := by dsimp [swapCrossIdx]; split_ifs <;> omega
    rw [h1, h2, Bool.and_comm]
  have h_koszul_4region : ∀ (v : List Bool) (r k : ℕ),
      r + 1 < v.length → k < v.length → v.getD k false = false →
      koszulSignInt (swapListAdj v r) (swapCrossIdx r k) =
        swapSignInt r v * swapSignInt r (v.set k true) * koszulSignInt v k := by
    intro v r k hr hk hk_false
    let v' := swapListAdj v r
    have hv'_len : v'.length = v.length := h_swapList_len v r
    have h_take_r : v'.take r = v.take r := by
      apply List.ext_getElem (by simp [hv'_len])
      intro t ht1 ht2
      have ht_r : t < r := by simp [hv'_len] at ht1; omega
      have ht_v' : t < v'.length := by simp [hv'_len]; omega
      rw [List.getElem_take, List.getElem_take, h_swapList_getElem v r hr t ht_v']
      have hidx : swapCrossIdx r t = t := by dsimp [swapCrossIdx]; split_ifs <;> omega
      simp [hidx]
    have h_set_getD_other : ∀ m : ℕ, m < v.length → m ≠ k →
        (v.set k true).getD m false = v.getD m false := by
      intro m hm hmk
      have hm_s : m < (v.set k true).length := by rw [List.length_set]; exact hm
      rw [h_getD_lt _ m false hm_s, h_getD_lt v m false hm, List.getElem_set]
      have hkm : ¬ (k = m) := Ne.symm hmk
      simp [hkm]
    have h_set_getD_self : (v.set k true).getD k false = true := by
      have hk_s : k < (v.set k true).length := by rw [List.length_set]; exact hk
      rw [h_getD_lt _ k false hk_s, List.getElem_set]
      simp
    rcases (by omega : k < r ∨ r + 1 < k ∨ k = r ∨ k = r + 1) with hlt | hgt | hkr | hkr1
    · 
      have hkc : swapCrossIdx r k = k := by dsimp [swapCrossIdx]; split_ifs <;> omega
      have h_take_k : v'.take k = v.take k := by
        apply List.ext_getElem (by simp [hv'_len])
        intro t ht1 ht2
        have ht_r : t < r := by simp [hv'_len] at ht1; omega
        have ht_v' : t < v'.length := by simp [hv'_len]; omega
        rw [List.getElem_take, List.getElem_take, h_swapList_getElem v r hr t ht_v']
        have hidx : swapCrossIdx r t = t := by dsimp [swapCrossIdx]; split_ifs <;> omega
        simp [hidx]
      have hsgn_eq : swapSignInt r (v.set k true) = swapSignInt r v := by
        dsimp [swapSignInt]
        rw [h_set_getD_other r (by omega) (by omega), h_set_getD_other (r + 1) hr (by omega)]
      rw [hkc, h_koszul_prod v' k, h_take_k, ← h_koszul_prod v k, hsgn_eq, h_swapSignInt_sq, one_mul]
    · 
      have hkc : swapCrossIdx r k = k := by dsimp [swapCrossIdx]; split_ifs <;> omega
      have h_take_perm : v'.take k = swapListAdj (v.take k) r := by
        have hr_tk : r + 1 < (v.take k).length := by simp; omega
        apply List.ext_getElem (by simp [hv'_len, h_swapList_len])
        intro t ht1 ht2
        have ht_k : t < k := by simp [List.length_take] at ht1; omega
        have ht_v' : t < v'.length := by omega
        have ht_sw : t < (swapListAdj (v.take k) r).length := by
          rw [h_swapList_len, List.length_take]; omega
        rw [List.getElem_take, h_swapList_getElem v r hr t ht_v',
            h_swapList_getElem (v.take k) r hr_tk t ht_sw, List.getElem_take]
      have h_prod_eq : koszulSignInt v' k = koszulSignInt v k := by
        rw [h_koszul_prod v' k, h_koszul_prod v k, h_take_perm]
        exact ((h_swapList_perm (v.take k) r).map bSign).prod_eq
      have hsgn_eq : swapSignInt r (v.set k true) = swapSignInt r v := by
        dsimp [swapSignInt]
        rw [h_set_getD_other r (by omega) (by omega), h_set_getD_other (r + 1) hr (by omega)]
      rw [hkc, h_prod_eq, hsgn_eq, h_swapSignInt_sq, one_mul]
    · 
      rw [hkr] at hk_false h_set_getD_self h_set_getD_other ⊢
      have hkc : swapCrossIdx r r = r + 1 := by dsimp [swapCrossIdx]; simp
      have hr_v' : r < v'.length := by omega
      have hv'_getD_r : v'.getD r false = v.getD (r + 1) false := by
        rw [h_swapList_getD v r false hr r, hkc]
      have hsgn_v : swapSignInt r v = 1 := by
        dsimp [swapSignInt]; rw [hk_false]; simp
      have hsgn_set : swapSignInt r (v.set r true) = bSign (v.getD (r + 1) false) := by
        dsimp [swapSignInt, bSign]
        rw [h_set_getD_self, h_set_getD_other (r + 1) hr (by omega)]
        cases v.getD (r + 1) false <;> rfl
      have hkosz_r : koszulSignInt v' r = koszulSignInt v r := by
        rw [h_koszul_prod v' r, h_take_r, ← h_koszul_prod v r]
      rw [hkc, h_koszul_succ v' r hr_v', hkosz_r, hv'_getD_r, hsgn_v, hsgn_set]
      ring
    · 
      rw [hkr1] at hk_false h_set_getD_self h_set_getD_other ⊢
      have hkc : swapCrossIdx r (r + 1) = r := by dsimp [swapCrossIdx]; split_ifs <;> omega
      have hsgn_v : swapSignInt r v = 1 := by
        dsimp [swapSignInt]; rw [hk_false]; simp
      have hsgn_set : swapSignInt r (v.set (r + 1) true) = bSign (v.getD r false) := by
        dsimp [swapSignInt, bSign]
        rw [h_set_getD_other r (by omega) (by omega), h_set_getD_self]
        cases v.getD r false <;> rfl
      have hkosz_r : koszulSignInt v' r = koszulSignInt v r := by
        rw [h_koszul_prod v' r, h_take_r, ← h_koszul_prod v r]
      rw [hkc, hkosz_r, h_koszul_succ v r (by omega), hsgn_v, hsgn_set]
      calc koszulSignInt v r
        _ = koszulSignInt v r * (bSign (v.getD r false) * bSign (v.getD r false)) := by
              rw [h_bSign_sq, mul_one]
        _ = 1 * bSign (v.getD r false) * (koszulSignInt v r * bSign (v.getD r false)) := by ring

  
  
  have h_adj_dir : ∀ (D D' : PlanarDiagram) (r : ℕ),
      IsWellFormedDiagram D → r + 1 < D.length → D' = swapListAdj D r →
      (swapChainMap D' r 0 = 0) ∧
      (∀ (j : ℤ) (x : LeeGen → ℚ),
        IsKhChain D j q x →
          IsKhChain D' j q (swapChainMap D' r x) ∧
          swapChainMap D r (swapChainMap D' r x) = x) ∧
      (∀ z : LeeGen → ℚ,
        khDiff D' (swapChainMap D' r z) = swapChainMap D' r (khDiff D z)) := by
    intro D D' r hD_wf hr hD'_eq
    have hD_perm : D'.Perm D := hD'_eq ▸ h_swapList_perm D r
    have hD'_wf : IsWellFormedDiagram D' := h_wf_perm hD_perm.symm hD_wf
    have hD'_len : D'.length = D.length := by rw [hD'_eq, h_swapList_len]
    obtain ⟨hG_nd, hG_mem, hArc_char, hArc_ge, hSame_symm, hSame_trans, hReps, hVal_const⟩ :=
      h_wf_comb D hD_wf
    obtain ⟨hG'_nd, hG'_mem, hArc'_char, hArc'_ge, _, _, hReps', _⟩ :=
      h_wf_comb D' hD'_wf

    have h_arcs_eqv : ∀ p < 4 * D.length,
        (diagramAllArcsFlat D').getD p 0 = (diagramAllArcsFlat D).getD (swapPortIdx r p) 0 := by
      intro p hp
      have hp' : p < 4 * D'.length := by rw [hD'_len]; exact hp
      have hp_sw : swapPortIdx r p < 4 * D.length := (h_portIdx_lt hr p).mpr hp
      obtain ⟨hdiv, hmod⟩ := h_portIdx_div_mod r p
      rw [h_arcs_getD D' p hp', h_arcs_getD D (swapPortIdx r p) hp_sw, hdiv, hmod, hD'_eq,
          h_swapList_getD D r (0, 0, 0, 0, true) hr (p / 4)]
    have h_sigmaArc_eqv : ∀ p : ℕ,
        sigmaArcFlat D' p = swapPortIdx r (sigmaArcFlat D (swapPortIdx r p)) := by
      intro p
      by_cases hp : p < 4 * D.length
      · have hp' : p < 4 * D'.length := by rw [hD'_len]; exact hp
        have hp_sw : swapPortIdx r p < 4 * D.length := (h_portIdx_lt hr p).mpr hp
        obtain ⟨hq_lt, hq_ne, hq_lbl⟩ := (hArc_char (swapPortIdx r p) _ hp_sw).mp rfl
        have hq'_lt : swapPortIdx r (sigmaArcFlat D (swapPortIdx r p)) < 4 * D'.length := by
          rw [hD'_len]; exact (h_portIdx_lt hr _).mpr hq_lt
        have hq'_ne : swapPortIdx r (sigmaArcFlat D (swapPortIdx r p)) ≠ p := by
          intro heq
          have := congr_arg (swapPortIdx r) heq
          rw [h_portIdx_inv] at this
          exact hq_ne this
        have hq'_lbl : (diagramAllArcsFlat D').getD
            (swapPortIdx r (sigmaArcFlat D (swapPortIdx r p))) 0 =
            (diagramAllArcsFlat D').getD p 0 := by
          rw [h_arcs_eqv _ ((h_portIdx_lt hr _).mpr hq_lt), h_portIdx_inv, hq_lbl, h_arcs_eqv p hp]
        exact ((hArc'_char p _ hp').mpr ⟨hq'_lt, hq'_ne, hq'_lbl⟩).symm
      · have hge' : 4 * D'.length ≤ p := by rw [hD'_len]; omega
        have hge_sw : 4 * D.length ≤ swapPortIdx r p := by
          have := (h_portIdx_lt hr p).not; omega
        rw [hArc'_ge p hge', hArc_ge _ hge_sw, h_portIdx_inv]
    have h_sigmaRes_eqv : ∀ (v : List Bool), r + 1 < v.length →
        ∀ p : ℕ, sigmaResFlat (swapListAdj v r) p = swapPortIdx r (sigmaResFlat v (swapPortIdx r p)) := by
      intro v hrv p
      obtain ⟨hdiv, hmod⟩ := h_portIdx_div_mod r p
      unfold sigmaResFlat
      dsimp only
      rw [h_swapList_getD v r false hrv (p / 4), hdiv, hmod]
      have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
      cases hv_bit : v.getD (swapCrossIdx r (p / 4)) false <;> rcases hj with hj0 | hj1 | hj2 | hj3
      · simp only [hj0, Bool.false_eq_true, ↓reduceIte]
        rw [h_portIdx_4k r (swapCrossIdx r (p / 4)) 1 (by omega), h_crossIdx_inv]
      · simp only [hj1, Bool.false_eq_true, ↓reduceIte]
        rw [h_portIdx_4k r (swapCrossIdx r (p / 4)) 0 (by omega), h_crossIdx_inv]
      · simp only [hj2, Bool.false_eq_true, ↓reduceIte]
        rw [h_portIdx_4k r (swapCrossIdx r (p / 4)) 3 (by omega), h_crossIdx_inv]
      · simp only [hj3, Bool.false_eq_true, ↓reduceIte]
        rw [h_portIdx_4k r (swapCrossIdx r (p / 4)) 2 (by omega), h_crossIdx_inv]
      · simp only [hj0, ↓reduceIte]
        rw [h_portIdx_4k r (swapCrossIdx r (p / 4)) 3 (by omega), h_crossIdx_inv]
      · simp only [hj1, ↓reduceIte]
        rw [h_portIdx_4k r (swapCrossIdx r (p / 4)) 2 (by omega), h_crossIdx_inv]
      · simp only [hj2, ↓reduceIte]
        rw [h_portIdx_4k r (swapCrossIdx r (p / 4)) 1 (by omega), h_crossIdx_inv]
      · simp only [hj3, ↓reduceIte]
        rw [h_portIdx_4k r (swapCrossIdx r (p / 4)) 0 (by omega), h_crossIdx_inv]
    have h_circle_eqv : ∀ (v : List Bool), r + 1 < v.length →
        ∀ p q : ℕ,
          (circleOfFlat D' (swapListAdj v r) p).contains q =
            (circleOfFlat D v (swapPortIdx r p)).contains (swapPortIdx r q) := by
      intro v hrv p q
      let v' := swapListAdj v r
      have h_iter : ∀ (k x y : ℕ),
          y ∈ ((leeStepPortFlat D' v')^[k]) [x] ↔
            swapPortIdx r y ∈ ((leeStepPortFlat D v)^[k]) [swapPortIdx r x] := by
        intro k
        induction k with
        | zero =>
            intro x y
            simp only [Function.iterate_zero_apply, List.mem_singleton]
            exact ⟨congr_arg (swapPortIdx r), fun h => by
              have := congr_arg (swapPortIdx r) h; simpa [h_portIdx_inv] using this⟩
        | succ k ih =>
            intro x y
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            unfold leeStepPortFlat
            rw [h_mem_dedup, h_mem_dedup]
            simp only [List.mem_append, List.mem_map]
            constructor
            · rintro ((hy | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
              · exact Or.inl (Or.inl ((ih x y).mp hy))
              · refine Or.inl (Or.inr ⟨swapPortIdx r u, (ih x u).mp hu, ?_⟩)
                rw [h_sigmaArc_eqv u, h_portIdx_inv]
              · refine Or.inr ⟨swapPortIdx r u, (ih x u).mp hu, ?_⟩
                rw [h_sigmaRes_eqv v hrv u, h_portIdx_inv]
            · rintro ((hy | ⟨u, hu, hy_eq⟩) | ⟨u, hu, hy_eq⟩)
              · exact Or.inl (Or.inl ((ih x y).mpr hy))
              · have hu' : swapPortIdx r (swapPortIdx r u) ∈ ((leeStepPortFlat D v)^[k]) [swapPortIdx r x] := by
                  rw [h_portIdx_inv]; exact hu
                refine Or.inl (Or.inr ⟨swapPortIdx r u, (ih x (swapPortIdx r u)).mpr hu', ?_⟩)
                rw [h_sigmaArc_eqv, h_portIdx_inv, hy_eq, h_portIdx_inv]
              · have hu' : swapPortIdx r (swapPortIdx r u) ∈ ((leeStepPortFlat D v)^[k]) [swapPortIdx r x] := by
                  rw [h_portIdx_inv]; exact hu
                refine Or.inr ⟨swapPortIdx r u, (ih x (swapPortIdx r u)).mpr hu', ?_⟩
                rw [h_sigmaRes_eqv v hrv, h_portIdx_inv, hy_eq, h_portIdx_inv]
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
      unfold circleOfFlat
      rw [hD'_len]
      exact h_iter (4 * D.length) p q
    have h_same_eqv : ∀ (v : List Bool), r + 1 < v.length →
        ∀ p q : ℕ,
          sameCircleFlat D' (swapListAdj v r) p q =
            sameCircleFlat D v (swapPortIdx r p) (swapPortIdx r q) := h_circle_eqv

    have h_valid_eqv : ∀ g' : LeeGen,
        isValidLeeGen D' g' = isValidLeeGen D (swapGen r g') := by
      rintro ⟨v', f'⟩
      unfold isValidLeeGen
      dsimp only [swapGen]
      rw [hD'_len, h_swapList_len, h_swapBlock_len]
      by_cases hv : v'.length = D.length
      · by_cases hf : f'.length = 4 * D.length
        · have hrv' : r + 1 < v'.length := by omega
          have hrv : r + 1 < (swapListAdj v' r).length := by rw [h_swapList_len]; exact hrv'
          rw [Bool.eq_iff_iff]
          simp only [hv, hf, beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range,
            Bool.and_eq_true, beq_iff_eq]
          constructor
          · intro hall p hp
            let p' := swapPortIdx r p
            have hp' : p' < 4 * D.length := (h_portIdx_lt hr p).mpr hp
            obtain ⟨ha', hr'⟩ := hall p' hp'
            rw [h_swapBlock_getD hr f' hf (sigmaArcFlat D p),
                h_swapBlock_getD hr f' hf (sigmaResFlat (swapListAdj v' r) p),
                h_swapBlock_getD hr f' hf p]
            have harc_p' : sigmaArcFlat D' p' = swapPortIdx r (sigmaArcFlat D p) := by
              rw [h_sigmaArc_eqv p']; dsimp [p']; rw [h_portIdx_inv]
            have hres_p' : sigmaResFlat v' p' = swapPortIdx r (sigmaResFlat (swapListAdj v' r) p) := by
              have h := h_sigmaRes_eqv (swapListAdj v' r) hrv p'
              rw [h_swapList_inv] at h
              rw [h]; dsimp [p']; rw [h_portIdx_inv]
            rw [← harc_p', ← hres_p']
            exact ⟨ha', hr'⟩
          · intro hall p' hp'
            let p := swapPortIdx r p'
            have hp : p < 4 * D.length := (h_portIdx_lt hr p').mpr hp'
            obtain ⟨ha, hres⟩ := hall p hp
            rw [h_swapBlock_getD hr f' hf (sigmaArcFlat D p),
                h_swapBlock_getD hr f' hf p] at ha
            rw [h_swapBlock_getD hr f' hf (sigmaResFlat (swapListAdj v' r) p),
                h_swapBlock_getD hr f' hf p] at hres
            have hp_inv : swapPortIdx r p = p' := h_portIdx_inv r p'
            have harc_p : swapPortIdx r (sigmaArcFlat D p) = sigmaArcFlat D' p' := by
              rw [h_sigmaArc_eqv p']
            have hres_p : swapPortIdx r (sigmaResFlat (swapListAdj v' r) p) = sigmaResFlat v' p' := by
              have h := h_sigmaRes_eqv (swapListAdj v' r) hrv p'
              rw [h_swapList_inv] at h
              exact h.symm
            rw [hp_inv, harc_p] at ha
            rw [hp_inv, hres_p] at hres
            exact ⟨ha, hres⟩
        · have hf_b : (f'.length == 4 * D.length) = false :=
            Bool.eq_false_iff.mpr (fun h => hf (beq_iff_eq.mp h))
          simp [hf_b]
      · have hv_b : (v'.length == D.length) = false :=
          Bool.eq_false_iff.mpr (fun h => hv (beq_iff_eq.mp h))
        simp [hv_b]

    have h_mem_eqv : ∀ g' : LeeGen, g' ∈ allValidLeeGens D' ↔ swapGen r g' ∈ allValidLeeGens D := by
      intro g'
      rw [hG'_mem, hG_mem, h_valid_eqv]
    have h_gen_len_D : ∀ g ∈ allValidLeeGens D, g.1.length = D.length ∧ g.2.length = 4 * D.length := by
      rintro ⟨v, f⟩ hg
      have hval := (hG_mem (v, f)).mp hg
      unfold isValidLeeGen at hval
      have hand := Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hval).1
      exact ⟨beq_iff_eq.mp hand.1, beq_iff_eq.mp hand.2⟩
    have h_gen_len_D' : ∀ g' ∈ allValidLeeGens D', g'.1.length = D.length ∧ g'.2.length = 4 * D.length := by
      rintro ⟨v', f'⟩ hg'
      have hval := (hG'_mem (v', f')).mp hg'
      unfold isValidLeeGen at hval
      rw [hD'_len] at hval
      have hand := Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hval).1
      exact ⟨beq_iff_eq.mp hand.1, beq_iff_eq.mp hand.2⟩
    have h_swapGen_inv_D : ∀ g ∈ allValidLeeGens D, swapGen r (swapGen r g) = g := by
      rintro ⟨v, f⟩ hg
      obtain ⟨_, hf_len⟩ := h_gen_len_D (v, f) hg
      dsimp [swapGen]
      rw [h_swapList_inv, h_swapBlock_inv hr f hf_len]
    have h_swapGen_inv_D' : ∀ g' ∈ allValidLeeGens D', swapGen r (swapGen r g') = g' := by
      rintro ⟨v', f'⟩ hg'
      obtain ⟨_, hf'_len⟩ := h_gen_len_D' (v', f') hg'
      dsimp [swapGen]
      rw [h_swapList_inv, h_swapBlock_inv hr f' hf'_len]
    have h_gens_perm : ((allValidLeeGens D).map (swapGen r)).Perm (allValidLeeGens D') := by
      have hmap_nd : ((allValidLeeGens D).map (swapGen r)).Nodup := by
        refine hG_nd.map_on ?_
        intro g1 hg1 g2 hg2 heq
        have := congr_arg (swapGen r) heq
        rwa [h_swapGen_inv_D g1 hg1, h_swapGen_inv_D g2 hg2] at this
      rw [List.perm_ext_iff_of_nodup hmap_nd hG'_nd]
      intro g'
      rw [List.mem_map]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact (h_mem_eqv (swapGen r g)).mpr (by rw [h_swapGen_inv_D g hg]; exact hg)
      · intro hg'
        exact ⟨swapGen r g', (h_mem_eqv g').mp hg', h_swapGen_inv_D' g' hg'⟩

    
    have h_gradings_eq : ∀ g' ∈ allValidLeeGens D',
        leeHomGrading D' g'.1 = leeHomGrading D (swapGen r g').1 ∧
        leeQuantumGrading D' g' = leeQuantumGrading D (swapGen r g') := by
      rintro ⟨v', f'⟩ hg'
      let v := swapListAdj v' r
      let f := swapPortBlock4 f' r false
      have hg : (v, f) ∈ allValidLeeGens D := (h_mem_eqv (v', f')).mp hg'
      have hlen_pair := h_gen_len_D' (v', f') hg'
      dsimp only at hlen_pair
      obtain ⟨hv'_len, hf'_len⟩ := hlen_pair
      have hrv' : r + 1 < v'.length := by omega
      have hrv : r + 1 < v.length := by dsimp [v]; rw [h_swapList_len]; exact hrv'
      have h_pos_eq : numPosCrossings D' = numPosCrossings D :=
        (hD_perm.filter crossingIsPos).length_eq
      have h_neg_eq : numNegCrossings D' = numNegCrossings D :=
        (hD_perm.filter (fun c => !crossingIsPos c)).length_eq
      have h_hom_eq : leeHomGrading D' v' = leeHomGrading D v := by
        unfold leeHomGrading
        rw [h_neg_eq, ((h_swapList_perm v' r).filter (fun b => b)).length_eq]
      obtain ⟨hreps_nd, hreps_lt, hreps_uniq⟩ := hReps v
      obtain ⟨hreps'_nd, hreps'_lt, hreps'_uniq⟩ := hReps' v'
      have hv'_inv : swapListAdj v r = v' := h_swapList_inv v' r
      let ρ (p' : ℕ) : ℕ :=
        ((circleRepsFlat D v).find? (fun x => sameCircleFlat D v (swapPortIdx r p') x)).getD 0
      have hρ_spec : ∀ p' : ℕ, p' < 4 * D.length →
          ρ p' ∈ circleRepsFlat D v ∧ sameCircleFlat D v (swapPortIdx r p') (ρ p') = true := by
        intro p' hp'
        have hp_sw : swapPortIdx r p' < 4 * D.length := (h_portIdx_lt hr p').mpr hp'
        obtain ⟨r0, ⟨hr0_mem, hr0_same⟩, _⟩ := hreps_uniq (swapPortIdx r p') hp_sw
        dsimp [ρ]
        generalize hfind : (circleRepsFlat D v).find?
          (fun x => sameCircleFlat D v (swapPortIdx r p') x) = opt
        cases opt with
        | none =>
            exfalso
            exact List.find?_eq_none.mp hfind r0 hr0_mem hr0_same
        | some r1 =>
            exact ⟨List.mem_of_find?_eq_some hfind, List.find?_some hfind⟩
      have h_reps_perm : ((circleRepsFlat D' v').map ρ).Perm (circleRepsFlat D v) := by
        have hmap_nd : ((circleRepsFlat D' v').map ρ).Nodup := by
          refine hreps'_nd.map_on ?_
          intro p1 hp1 p2 hp2 heq
          have hp1_lt' : p1 < 4 * D'.length := hreps'_lt p1 hp1
          have hp1_lt : p1 < 4 * D.length := hD'_len ▸ hp1_lt'
          have hp2_lt : p2 < 4 * D.length := hD'_len ▸ hreps'_lt p2 hp2
          obtain ⟨hρ1_mem, hρ1_same⟩ := hρ_spec p1 hp1_lt
          obtain ⟨_, hρ2_same⟩ := hρ_spec p2 hp2_lt
          rw [← heq] at hρ2_same
          have hρ1_lt : ρ p1 < 4 * D.length := hreps_lt (ρ p1) hρ1_mem
          have hp2_sw_lt : swapPortIdx r p2 < 4 * D.length := (h_portIdx_lt hr p2).mpr hp2_lt
          have hp1_sw_lt : swapPortIdx r p1 < 4 * D.length := (h_portIdx_lt hr p1).mpr hp1_lt
          have hρ1_p2 : sameCircleFlat D v (ρ p1) (swapPortIdx r p2) = true := by
            rw [hSame_symm v hρ1_lt hp2_sw_lt]; exact hρ2_same
          have hp1_p2_D : sameCircleFlat D v (swapPortIdx r p1) (swapPortIdx r p2) = true :=
            hSame_trans v hp1_sw_lt hρ1_same hρ1_p2
          have hp1_p2_D' : sameCircleFlat D' v' p1 p2 = true := by
            rw [← hv'_inv, h_same_eqv v hrv p1 p2]; exact hp1_p2_D
          have hp1_refl : sameCircleFlat D' v' p1 p1 = true := by
            rw [← hv'_inv, h_same_eqv v hrv p1 p1]
            exact hSame_trans v hp1_sw_lt hρ1_same
              (by rw [hSame_symm v hρ1_lt hp1_sw_lt]; exact hρ1_same)
          obtain ⟨r0', _, huniq'⟩ := hreps'_uniq p1 hp1_lt'
          exact (huniq' p1 ⟨hp1, hp1_refl⟩).trans (huniq' p2 ⟨hp2, hp1_p2_D'⟩).symm
        rw [List.perm_ext_iff_of_nodup hmap_nd hreps_nd]
        intro q0
        rw [List.mem_map]
        constructor
        · rintro ⟨p', hp', rfl⟩
          exact (hρ_spec p' (hD'_len ▸ hreps'_lt p' hp')).1
        · intro hq0_mem
          have hq0_lt : q0 < 4 * D.length := hreps_lt q0 hq0_mem
          let x' := swapPortIdx r q0
          have hx'_lt : x' < 4 * D'.length := by
            rw [hD'_len]; exact (h_portIdx_lt hr q0).mpr hq0_lt
          obtain ⟨p0', ⟨hp0'_mem, hx'_p0'⟩, _⟩ := hreps'_uniq x' hx'_lt
          have hp0'_lt : p0' < 4 * D.length := hD'_len ▸ hreps'_lt p0' hp0'_mem
          have hp0'_sw_lt : swapPortIdx r p0' < 4 * D.length := (h_portIdx_lt hr p0').mpr hp0'_lt
          have hq0_p0' : sameCircleFlat D v q0 (swapPortIdx r p0') = true := by
            have h := hx'_p0'
            rw [← hv'_inv, h_same_eqv v hrv x' p0'] at h
            dsimp [x'] at h
            rw [h_portIdx_inv] at h
            exact h
          have hp0'_q0 : sameCircleFlat D v (swapPortIdx r p0') q0 = true := by
            rw [hSame_symm v hp0'_sw_lt hq0_lt]; exact hq0_p0'
          obtain ⟨hρ0_mem, hρ0_same⟩ := hρ_spec p0' hp0'_lt
          obtain ⟨r_u, _, huniq⟩ := hreps_uniq (swapPortIdx r p0') hp0'_sw_lt
          have hρ0_eq : ρ p0' = q0 :=
            (huniq (ρ p0') ⟨hρ0_mem, hρ0_same⟩).trans (huniq q0 ⟨hq0_mem, hp0'_q0⟩).symm
          exact ⟨p0', hp0'_mem, hρ0_eq⟩
      have h_pgrad_eq : leePGrading D' (v', f') = leePGrading D (v, f) := by
        unfold leePGrading
        dsimp only
        let term (fl : List Bool) (p : ℕ) : ℤ := if fl.getD p false then 1 else -1
        change ((circleRepsFlat D' v').map (term f')).sum =
               ((circleRepsFlat D v).map (term f)).sum
        rw [← (h_reps_perm.map (term f)).sum_eq, List.map_map]
        congr 1
        apply List.map_congr_left
        intro p' hp'
        have hp'_lt : p' < 4 * D.length := hD'_len ▸ hreps'_lt p' hp'
        have hp_sw_lt : swapPortIdx r p' < 4 * D.length := (h_portIdx_lt hr p').mpr hp'_lt
        obtain ⟨hρ_mem, hρ_same⟩ := hρ_spec p' hp'_lt
        have hf_const : f.getD (swapPortIdx r p') false = f.getD (ρ p') false :=
          hVal_const v f ((hG_mem (v, f)).mp hg) (swapPortIdx r p') (ρ p')
            hp_sw_lt (hreps_lt _ hρ_mem) hρ_same
        have hf'_get : f'.getD p' false = f.getD (swapPortIdx r p') false := by
          dsimp [f]
          rw [h_swapBlock_getD hr f' hf'_len (swapPortIdx r p'), h_portIdx_inv]
        dsimp [term, Function.comp]
        rw [hf'_get, hf_const]
      refine ⟨h_hom_eq, ?_⟩
      unfold leeQuantumGrading
      dsimp only [swapGen]
      rw [h_pgrad_eq, h_hom_eq, h_pos_eq, h_neg_eq]

    
    have h_map_zero : swapChainMap D' r 0 = 0 := by
      funext g'
      dsimp [swapChainMap]
      simp
    have h_chain_and_inv : ∀ (j : ℤ) (x : LeeGen → ℚ),
        IsKhChain D j q x →
          IsKhChain D' j q (swapChainMap D' r x) ∧
          swapChainMap D r (swapChainMap D' r x) = x := by
      intro j x hx
      refine ⟨?_, ?_⟩
      · intro g' hnz
        dsimp [swapChainMap] at hnz
        cases hcon : (allValidLeeGens D').contains g'
        · rw [hcon] at hnz; simp at hnz
        · rw [hcon] at hnz
          simp only [↓reduceIte] at hnz
          have hxg_nz : x (swapGen r g') ≠ 0 := right_ne_zero_of_mul hnz
          obtain ⟨_, hg_hom, hg_q⟩ := hx (swapGen r g') hxg_nz
          have hg'_mem : g' ∈ allValidLeeGens D' := List.contains_iff_mem.mp hcon
          obtain ⟨hhom_eq, hq_eq⟩ := h_gradings_eq g' hg'_mem
          exact ⟨rfl, hhom_eq.trans hg_hom, hq_eq.trans hg_q⟩
      · funext g
        dsimp [swapChainMap]
        cases hcon : (allValidLeeGens D).contains g
        · simp only [Bool.false_eq_true, ↓reduceIte]
          symm
          by_contra hxg
          exact absurd (hx g hxg).1 (by rw [hcon]; simp)
        · simp only [↓reduceIte]
          have hg_mem : g ∈ allValidLeeGens D := List.contains_iff_mem.mp hcon
          have hg'_mem : swapGen r g ∈ allValidLeeGens D' :=
            (h_mem_eqv (swapGen r g)).mpr (by rw [h_swapGen_inv_D g hg_mem]; exact hg_mem)
          have hcon' : (allValidLeeGens D').contains (swapGen r g) = true :=
            List.contains_iff_mem.mpr hg'_mem
          rw [hcon']
          simp only [↓reduceIte, h_swapGen_inv_D g hg_mem]
          obtain ⟨hv_len, _⟩ := h_gen_len_D g hg_mem
          have hsgn_symm : swapSign r (swapGen r g).1 = swapSign r g.1 := by
            dsimp [swapSign, swapGen]
            rw [h_swapSignInt_symm r g.1 (by omega)]
          have hsgn_sq : swapSign r g.1 * swapSign r g.1 = 1 := by
            dsimp [swapSign]
            exact_mod_cast h_swapSignInt_sq r g.1
          rw [hsgn_symm, ← mul_assoc, hsgn_sq, one_mul]

    
    have h_setCircle_eqv : ∀ (C C' : List ℕ) (b : Bool) (f : List Bool),
        f.length = 4 * D.length →
        (∀ p : ℕ, C'.contains p = C.contains (swapPortIdx r p)) →
        setCircleLabelFlat D'.length C' b (swapPortBlock4 f r false) =
          swapPortBlock4 (setCircleLabelFlat D.length C b f) r false := by
      intro C C' b f hf hCC'
      apply List.ext_getElem (by rw [h_set_len, h_swapBlock_len, h_set_len, hD'_len])
      intro p hp1 hp2
      have hp_lt' : p < 4 * D'.length := by rw [h_set_len] at hp1; exact hp1
      have hp_lt : p < 4 * D.length := hD'_len ▸ hp_lt'
      have hp_sw : swapPortIdx r p < 4 * D.length := (h_portIdx_lt hr p).mpr hp_lt
      rw [← h_getD_lt _ p false hp1, ← h_getD_lt _ p false hp2,
          h_set_getD D'.length C' b _ p hp_lt',
          h_swapBlock_getD hr _ (h_set_len D.length C b f) p,
          h_set_getD D.length C b f _ hp_sw,
          hCC' p, h_swapBlock_getD hr f hf p]
    have h_ind_eq : ∀ (v w : List Bool) (fq : List Bool) (k : ℕ) (fout : List Bool),
        fq.length = 4 * D.length → fout.length = 4 * D.length →
        (if swapGen r (w, fq) == (swapListAdj (v.set k true) r, swapPortBlock4 fout r false)
         then swapSignInt r v * swapSignInt r (v.set k true) * koszulSignInt v k
         else 0) =
        swapSignInt r v * swapSignInt r w *
          (if (w, fq) == (v.set k true, fout) then koszulSignInt v k else 0) := by
      intro v w fq k fout hfq hfout
      have h_iff : swapGen r (w, fq) = (swapListAdj (v.set k true) r, swapPortBlock4 fout r false) ↔
          (w, fq) = (v.set k true, fout) := by
        constructor
        · intro heq
          have h := congr_arg (swapGen r) heq
          dsimp [swapGen] at h
          rw [h_swapList_inv, h_swapBlock_inv hr fq hfq,
              h_swapList_inv, h_swapBlock_inv hr fout hfout] at h
          exact h
        · intro heq
          rw [heq]
      by_cases h_eq : (w, fq) = (v.set k true, fout)
      · have h_eq' := h_iff.mpr h_eq
        have hw_eq : w = v.set k true := (Prod.mk.inj h_eq).1
        have hb1 : (swapGen r (w, fq) == (swapListAdj (v.set k true) r, swapPortBlock4 fout r false)) = true :=
          beq_iff_eq.mpr h_eq'
        have hb2 : ((w, fq) == (v.set k true, fout)) = true := beq_iff_eq.mpr h_eq
        rw [hb1, hb2, hw_eq]
        simp
      · have hb1 : (swapGen r (w, fq) == (swapListAdj (v.set k true) r, swapPortBlock4 fout r false)) = false :=
          Bool.eq_false_iff.mpr (fun h => h_eq (h_iff.mp (beq_iff_eq.mp h)))
        have hb2 : ((w, fq) == (v.set k true, fout)) = false :=
          Bool.eq_false_iff.mpr (fun h => h_eq (beq_iff_eq.mp h))
        rw [hb1, hb2]
        simp
    have h_edge_eqv : ∀ (g h : LeeGen) (k : ℕ),
        g.1.length = D.length → g.2.length = 4 * D.length →
        h.1.length = D.length → h.2.length = 4 * D.length →
        k < D.length →
        khEdgeCoeffInt D' (swapGen r g) (swapGen r h) (swapCrossIdx r k) =
          swapSignInt r g.1 * swapSignInt r h.1 * khEdgeCoeffInt D g h k := by
      rintro ⟨v, f⟩ ⟨w, fq⟩ k hv hf hw hfq hk
      dsimp only at hv hf hw hfq ⊢
      let k' := swapCrossIdx r k
      have hrv : r + 1 < v.length := by omega
      have hv_k' : (swapListAdj v r).getD k' false = v.getD k false := by
        rw [h_swapList_getD v r false hrv k', h_crossIdx_inv]
      unfold khEdgeCoeffInt
      dsimp only [swapGen]
      rw [hv_k']
      cases hvk : v.getD k false
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hp0 : swapPortIdx r (4 * k') = 4 * k := by
          have := h_portIdx_4k r k' 0 (by omega)
          dsimp [k'] at this ⊢
          simpa [h_crossIdx_inv] using this
        have hp1 : swapPortIdx r (4 * k' + 1) = 4 * k + 1 := by
          have := h_portIdx_4k r k' 1 (by omega)
          dsimp [k'] at this ⊢
          simpa [h_crossIdx_inv] using this
        have hp2 : swapPortIdx r (4 * k' + 2) = 4 * k + 2 := by
          have := h_portIdx_4k r k' 2 (by omega)
          dsimp [k'] at this ⊢
          simpa [h_crossIdx_inv] using this
        have hb0_eq : (swapPortBlock4 f r false).getD (4 * k') false = f.getD (4 * k) false := by
          rw [h_swapBlock_getD hr f hf (4 * k'), hp0]
        have hb2_eq : (swapPortBlock4 f r false).getD (4 * k' + 2) false = f.getD (4 * k + 2) false := by
          rw [h_swapBlock_getD hr f hf (4 * k' + 2), hp2]
        have hsame_p02 : sameCircleFlat D' (swapListAdj v r) (4 * k') (4 * k' + 2) =
            sameCircleFlat D v (4 * k) (4 * k + 2) := by
          rw [h_same_eqv v hrv (4 * k') (4 * k' + 2), hp0, hp2]
        have hv_set_eq : (swapListAdj v r).set k' true = swapListAdj (v.set k true) r :=
          h_swapList_set v r k true hrv (by omega)
        have hkosz_eq : koszulSignInt (swapListAdj v r) k' =
            swapSignInt r v * swapSignInt r (v.set k true) * koszulSignInt v k :=
          h_koszul_4region v r k hrv (by omega) hvk
        have hrv1 : r + 1 < (v.set k true).length := by rw [List.length_set]; exact hrv
        have hc0_eqv : ∀ p : ℕ,
            (circleOfFlat D' (swapListAdj (v.set k true) r) (4 * k')).contains p =
              (circleOfFlat D (v.set k true) (4 * k)).contains (swapPortIdx r p) := by
          intro p
          rw [h_circle_eqv (v.set k true) hrv1 (4 * k') p, hp0]
        have hc1_eqv : ∀ p : ℕ,
            (circleOfFlat D' (swapListAdj (v.set k true) r) (4 * k' + 1)).contains p =
              (circleOfFlat D (v.set k true) (4 * k + 1)).contains (swapPortIdx r p) := by
          intro p
          rw [h_circle_eqv (v.set k true) hrv1 (4 * k' + 1) p, hp1]
        rw [hb0_eq, hb2_eq, hsame_p02, hv_set_eq, hkosz_eq]
        cases sameCircleFlat D v (4 * k) (4 * k + 2)
        · simp only [Bool.not_false, ↓reduceIte]
          cases f.getD (4 * k) false || f.getD (4 * k + 2) false
          · simp
          · simp only [↓reduceIte]
            rw [h_setCircle_eqv _ _ _ f hf hc0_eqv]
            exact h_ind_eq v w fq k _ hfq (h_set_len D.length _ _ f)
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          let c1 := circleOfFlat D (v.set k true) (4 * k)
          let c2 := circleOfFlat D (v.set k true) (4 * k + 1)
          let c1' := circleOfFlat D' (swapListAdj (v.set k true) r) (4 * k')
          let c2' := circleOfFlat D' (swapListAdj (v.set k true) r) (4 * k' + 1)
          cases f.getD (4 * k) false
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [h_setCircle_eqv c2 c2' false f hf hc1_eqv,
                h_setCircle_eqv c1 c1' false _ (h_set_len D.length c2 false f) hc0_eqv]
            exact h_ind_eq v w fq k _ hfq (h_set_len D.length c1 false _)
          · simp only [↓reduceIte]
            rw [h_setCircle_eqv c2 c2' false f hf hc1_eqv,
                h_setCircle_eqv c1 c1' true _ (h_set_len D.length c2 false f) hc0_eqv,
                h_setCircle_eqv c2 c2' true f hf hc1_eqv,
                h_setCircle_eqv c1 c1' false _ (h_set_len D.length c2 true f) hc0_eqv,
                h_ind_eq v w fq k _ hfq (h_set_len D.length c1 true _),
                h_ind_eq v w fq k _ hfq (h_set_len D.length c1 false _),
                ← mul_add]
      · simp

    have h_range_perm : ((List.range D.length).map (swapCrossIdx r)).Perm (List.range D.length) := by
      have hnd : ((List.range D.length).map (swapCrossIdx r)).Nodup := by
        refine List.nodup_range.map_on ?_
        intro a _ b _ hab
        have := congr_arg (swapCrossIdx r) hab
        simpa [h_crossIdx_inv] using this
      rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
      intro k
      rw [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (h_crossIdx_lt hr a).mpr (List.mem_range.mp ha)
      · intro hk
        exact ⟨swapCrossIdx r k, List.mem_range.mpr ((h_crossIdx_lt hr k).mpr hk), h_crossIdx_inv r k⟩

    have h_diffCoeff_eqv : ∀ g ∈ allValidLeeGens D, ∀ h ∈ allValidLeeGens D,
        khDiffCoeffInt D' (swapGen r g) (swapGen r h) =
          swapSignInt r g.1 * swapSignInt r h.1 * khDiffCoeffInt D g h := by
      intro g hg h hh
      obtain ⟨hg1, hg2⟩ := h_gen_len_D g hg
      obtain ⟨hh1, hh2⟩ := h_gen_len_D h hh
      have hg_val : isValidLeeGen D g = true := (hG_mem g).mp hg
      have hg'_val : isValidLeeGen D' (swapGen r g) = true := by
        rw [h_valid_eqv, h_swapGen_inv_D g hg]; exact hg_val
      unfold khDiffCoeffInt
      rw [hg'_val, hg_val, hD'_len]
      simp only [↓reduceIte]
      rw [← (h_range_perm.map (fun k' => khEdgeCoeffInt D' (swapGen r g) (swapGen r h) k')).sum_eq,
          List.map_map]
      have hcongr : List.map ((fun k' => khEdgeCoeffInt D' (swapGen r g) (swapGen r h) k') ∘ swapCrossIdx r)
          (List.range D.length) =
          List.map (fun k => (swapSignInt r g.1 * swapSignInt r h.1) * khEdgeCoeffInt D g h k)
            (List.range D.length) := by
        apply List.map_congr_left
        intro k hk
        exact h_edge_eqv g h k hg1 hg2 hh1 hh2 (List.mem_range.mp hk)
      rw [hcongr, List.sum_map_mul_left]

    have h_diff_comm : ∀ z : LeeGen → ℚ,
        khDiff D' (swapChainMap D' r z) = swapChainMap D' r (khDiff D z) := by
      intro z
      funext h'
      unfold khDiff
      dsimp only [swapChainMap]
      cases hcon' : (allValidLeeGens D').contains h'
      · simp
      · simp only [↓reduceIte]
        have hh'_mem : h' ∈ allValidLeeGens D' := List.contains_iff_mem.mp hcon'
        let h := swapGen r h'
        have hh_mem : h ∈ allValidLeeGens D := (h_mem_eqv h').mp hh'_mem
        have hcon_D : (allValidLeeGens D).contains h = true := List.contains_iff_mem.mpr hh_mem
        change ((allValidLeeGens D').map (fun g' =>
          (if (allValidLeeGens D').contains g' then swapSign r g'.1 * z (swapGen r g') else 0) *
            (khDiffCoeffInt D' g' h' : ℚ))).sum =
          swapSign r h'.1 * (if (allValidLeeGens D).contains h then
            ((allValidLeeGens D).map (fun g => z g * (khDiffCoeffInt D g h : ℚ))).sum else 0)
        rw [hcon_D]
        simp only [↓reduceIte]
        let term' (g' : LeeGen) : ℚ :=
          (if (allValidLeeGens D').contains g' then swapSign r g'.1 * z (swapGen r g') else 0) *
            (khDiffCoeffInt D' g' h' : ℚ)
        change ((allValidLeeGens D').map term').sum = _
        rw [← (h_gens_perm.map term').sum_eq, List.map_map]
        have h_map_eq : List.map (term' ∘ swapGen r) (allValidLeeGens D) =
            List.map (fun g => swapSign r h'.1 * (z g * (khDiffCoeffInt D g h : ℚ)))
              (allValidLeeGens D) := by
          apply List.map_congr_left
          intro g hg
          have hg'_mem : swapGen r g ∈ allValidLeeGens D' :=
            (h_mem_eqv (swapGen r g)).mpr (by rw [h_swapGen_inv_D g hg]; exact hg)
          have hg'_con : (allValidLeeGens D').contains (swapGen r g) = true :=
            List.contains_iff_mem.mpr hg'_mem
          have hh'_inv : swapGen r h = h' := h_swapGen_inv_D' h' hh'_mem
          obtain ⟨hg1_len, _⟩ := h_gen_len_D g hg
          obtain ⟨hh'1_len, _⟩ := h_gen_len_D' h' hh'_mem
          have hsgn_g : swapSign r (swapGen r g).1 = swapSign r g.1 := by
            dsimp [swapSign, swapGen]; rw [h_swapSignInt_symm r g.1 (by omega)]
          have hsgn_h : (swapSignInt r h.1 : ℚ) = swapSign r h'.1 := by
            dsimp [swapSign, h]; rw [h_swapSignInt_symm r h'.1 (by omega)]
          have hsgn_g_sq : swapSign r g.1 * swapSign r g.1 = 1 := by
            dsimp [swapSign]; exact_mod_cast h_swapSignInt_sq r g.1
          have hcoeff := h_diffCoeff_eqv g hg h hh_mem
          rw [hh'_inv] at hcoeff
          dsimp [term', Function.comp]
          rw [hg'_con]
          simp only [↓reduceIte]
          rw [h_swapGen_inv_D g hg, hsgn_g, hcoeff]
          push_cast
          change (swapSign r g.1 * z g) *
              (swapSign r g.1 * (swapSignInt r h.1 : ℚ) * (khDiffCoeffInt D g h : ℚ)) = _
          rw [hsgn_h]
          calc (swapSign r g.1 * z g) *
                (swapSign r g.1 * swapSign r h'.1 * (khDiffCoeffInt D g h : ℚ))
            _ = (swapSign r g.1 * swapSign r g.1) *
                (swapSign r h'.1 * (z g * (khDiffCoeffInt D g h : ℚ))) := by ring
            _ = swapSign r h'.1 * (z g * (khDiffCoeffInt D g h : ℚ)) := by rw [hsgn_g_sq, one_mul]
        rw [h_map_eq, List.sum_map_mul_left]

    exact ⟨h_map_zero, h_chain_and_inv, h_diff_comm⟩

  
  
  
  let adjStep (A B : PlanarDiagram) : Prop :=
    ∃ r : ℕ, r + 1 < A.length ∧ B = swapListAdj A r

  have h_step_transfer : ∀ {A B : PlanarDiagram},
      IsWellFormedDiagram A → adjStep A B →
      IsWellFormedDiagram B ∧
      (HasNonzeroKhClass A i q → HasNonzeroKhClass B i q) ∧
      (IsExactKhAt A i q → IsExactKhAt B i q) := by
    rintro A B hA_wf ⟨r, hr, hB_eq⟩
    have hAB_perm : A.Perm B := hB_eq ▸ (h_swapList_perm A r).symm
    have hB_wf : IsWellFormedDiagram B := h_wf_perm hAB_perm hA_wf
    have hrB : r + 1 < B.length := by rw [hB_eq, h_swapList_len]; exact hr
    have hA_eq : A = swapListAdj B r := by rw [hB_eq, h_swapList_inv]
    obtain ⟨hΨ_zero, hΨ_ch, hΨ_diff⟩ := h_adj_dir A B r hA_wf hr hB_eq
    obtain ⟨hΦ_zero, hΦ_ch, hΦ_diff⟩ := h_adj_dir B A r hB_wf hrB hA_eq
    refine ⟨hB_wf, ?_, ?_⟩
    · rintro ⟨x, hx_ch, hx_coc, hx_not_cob⟩
      refine ⟨swapChainMap B r x, (hΨ_ch i x hx_ch).1, ?_, ?_⟩
      · rw [hΨ_diff x, hx_coc, hΨ_zero]
      · rintro ⟨y', hy'_ch, hy'_eq⟩
        apply hx_not_cob
        refine ⟨swapChainMap A r y', (hΦ_ch (i - 1) y' hy'_ch).1, ?_⟩
        rw [hΦ_diff y', hy'_eq, (hΨ_ch i x hx_ch).2]
    · intro hEx w' hw'_ch hw'_coc
      have hw_ch : IsKhChain A i q (swapChainMap A r w') := (hΦ_ch i w' hw'_ch).1
      have hw_coc : khDiff A (swapChainMap A r w') = 0 := by
        rw [hΦ_diff w', hw'_coc, hΦ_zero]
      obtain ⟨u, hu_ch, hu_eq⟩ := hEx (swapChainMap A r w') hw_ch hw_coc
      refine ⟨swapChainMap B r u, (hΨ_ch (i - 1) u hu_ch).1, ?_⟩
      rw [hΨ_diff u, hu_eq, (hΦ_ch i w' hw'_ch).2]

  have h_rt_cons : ∀ (c : Crossing) {X Y : PlanarDiagram},
      Relation.ReflTransGen adjStep X Y →
      Relation.ReflTransGen adjStep (c :: X) (c :: Y) := by
    intro c X Y hrt
    induction hrt with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih_rt =>
        rcases hstep with ⟨r, hr, rfl⟩
        exact ih_rt.tail ⟨r + 1, Nat.succ_lt_succ hr, (h_swapList_succ c _ r).symm⟩
  have h_perm_to_rt : ∀ {A B : PlanarDiagram},
      A.Perm B → Relation.ReflTransGen adjStep A B := by
    intro A B hp
    induction hp with
    | nil => exact Relation.ReflTransGen.refl
    | cons c _ ih => exact h_rt_cons c ih
    | swap x y L =>
        exact Relation.ReflTransGen.single ⟨0, by simp, (h_swapList_zero y x L).symm⟩
    | trans _ _ ih1 ih2 => exact ih1.trans ih2

  have h_rt_D : Relation.ReflTransGen adjStep D₁ D₂ := h_perm_to_rt h_perm
  have h_ind_rt : ∀ {A B : PlanarDiagram},
      Relation.ReflTransGen adjStep A B →
      IsWellFormedDiagram A →
      (HasNonzeroKhClass A i q → HasNonzeroKhClass B i q) ∧
      (IsExactKhAt A i q → IsExactKhAt B i q) := by
    intro A B hrt
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; exact ⟨id, id⟩
    | head hAC _ ih =>
        intro hA_wf
        obtain ⟨hC_wf, hAC_nz, hAC_ex⟩ := h_step_transfer hA_wf hAC
        obtain ⟨hCB_nz, hCB_ex⟩ := ih hC_wf
        exact ⟨fun h => hCB_nz (hAC_nz h), fun h => hCB_ex (hAC_ex h)⟩

  exact h_ind_rt h_rt_D h_wf


theorem kh_trie_frac_and_uf_foundations : TrieAndFracSpec ∧ UfForestSpec :=
by
  have h_nbeq_refl : ∀ a : ℕ, Nat.beq a a = true := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => exact ih
  have h_nbeq_t : ∀ a b : ℕ, Nat.beq a b = true ↔ a = b :=
    fun a b => ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ h_nbeq_refl a⟩
  have h_nbeq_f : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b := by
    intro a b
    rw [Bool.eq_false_iff, Ne, h_nbeq_t]
  have h_ble_t : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
  have h_ble_f : ∀ a b : ℕ, Nat.ble a b = false ↔ b < a := by
    intro a b
    rw [Bool.eq_false_iff, Ne, h_ble_t]
    omega
  have h_bbeq_t : ∀ a b : Bool, Bool.beq a b = true ↔ a = b := by
    intro a b; cases a <;> cases b <;> decide
  have h_bbeq_f : ∀ a b : Bool, Bool.beq a b = false ↔ a ≠ b := by
    intro a b; cases a <;> cases b <;> decide
  have h_succ_beq0 : ∀ u : ℕ, Nat.beq (u + 1) 0 = false := fun _ => rfl
  have h_shl1 : ∀ x : ℕ, x <<< 1 = x * 2 := fun x => Nat.shiftLeft_eq x 1
  have h_shr1 : ∀ x : ℕ, x >>> 1 = x / 2 := fun x => Nat.shiftRight_eq_div_pow x 1
  have h_and1 : ∀ x : ℕ, (x &&& 1) = x % 2 := Nat.and_one_is_mod

  
  
  
  have h_enc_inj : Function.Injective khEncodeInt := by
    intro a b hab
    cases a <;> cases b <;> simp only [khEncodeInt, h_shl1] at hab
    · congr; omega
    · omega
    · omega
    · congr; omega

  have h_int_nonneg : ∀ a : ℤ, khIntNonneg a = true ↔ 0 ≤ a := by
    intro a
    cases a with
    | ofNat n =>
        simp only [khIntNonneg, Int.ofNat_eq_natCast, true_iff]
        omega
    | negSucc n =>
        simp only [khIntNonneg, Bool.false_eq_true, false_iff]
        omega

  have h_int_le : ∀ a b : ℤ, khIntLe a b = true ↔ a ≤ b := by
    intro a b
    unfold khIntLe
    rw [h_int_nonneg]
    omega

  have h_int_eq : ∀ a b : ℤ, khIntEq a b = true ↔ a = b := by
    intro a b
    unfold khIntEq
    cases h : a - b with
    | ofNat n =>
        cases n with
        | zero =>
            simp only [Int.ofNat_eq_natCast, Nat.cast_zero] at h
            simp only [true_iff]
            omega
        | succ n =>
            simp only [Int.ofNat_eq_natCast, Nat.cast_succ] at h
            simp only [Bool.false_eq_true, false_iff]
            omega
    | negSucc n =>
        simp only [Bool.false_eq_true, false_iff]
        omega

  have h_int_even : ∀ a : ℤ, khIntEven a = true ↔ Even a := by
    intro a
    rw [Int.even_iff]
    cases a with
    | ofNat n =>
        simp only [khIntEven, h_and1, h_nbeq_t, Int.ofNat_eq_natCast]
        omega
    | negSucc n =>
        simp only [khIntEven, h_and1, h_nbeq_t]
        omega

  have h_pop_zero : ∀ f : ℕ, khPopcountAux f 0 = 0 := by
    intro f; cases f <;> rfl

  have h_pop_stab : ∀ n : ℕ, ∀ f : ℕ, n ≤ f → khPopcountAux f n = khPopcount n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro f hnf
        cases n with
        | zero => exact h_pop_zero f
        | succ m =>
            cases f with
            | zero => omega
            | succ f' =>
                unfold khPopcount
                simp only [khPopcountAux, Nat.beq, Bool.false_eq_true, ↓reduceIte, h_shr1]
                have h_lt : (m + 1) / 2 < m + 1 := by omega
                have h_le1 : (m + 1) / 2 ≤ f' := by omega
                have h_le2 : (m + 1) / 2 ≤ m := by omega
                rw [ih _ h_lt f' h_le1, ih _ h_lt m h_le2]

  have h_pop_rec : ∀ n : ℕ, khPopcount n = n % 2 + khPopcount (n / 2) := by
    intro n
    cases n with
    | zero => rfl
    | succ m =>
        unfold khPopcount
        simp only [khPopcountAux, Nat.beq, Bool.false_eq_true, ↓reduceIte, h_and1, h_shr1]
        rw [h_pop_stab ((m + 1) / 2) m (by omega)]
        rfl

  have h_pop_pos : ∀ m : ℕ, 0 < m → 0 < khPopcount m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro hm
        rw [h_pop_rec]
        by_cases h1 : m = 1
        · subst h1; omega
        · have hdiv_pos : 0 < m / 2 := by omega
          have hdiv_lt : m / 2 < m := by omega
          have := ih (m / 2) hdiv_lt hdiv_pos
          omega

  have h_pop_eq_zero : ∀ m : ℕ, khPopcount m = 0 ↔ m = 0 := by
    intro m
    constructor
    · intro h0
      by_contra hne
      have := h_pop_pos m (by omega)
      omega
    · rintro rfl; rfl

  have h_testBit_zero : ∀ bits : ℕ, khTestBit bits 0 = Nat.beq (bits % 2) 1 := by
    intro bits
    unfold khTestBit
    simp only [Nat.shiftRight_zero, h_and1]

  have h_testBit_succ : ∀ bits i : ℕ, khTestBit bits (i + 1) = khTestBit (bits / 2) i := by
    intro bits i
    unfold khTestBit
    have h_add : i + 1 = 1 + i := by omega
    rw [h_add, Nat.shiftRight_add, h_shr1]

  have h_pop_range : ∀ c bits : ℕ, bits < (1 <<< c) →
      khPopcount bits = ((List.range c).filter (khTestBit bits)).length := by
    intro c
    induction c with
    | zero =>
        intro bits hlt
        rw [Nat.shiftLeft_eq] at hlt
        have hb0 : bits = 0 := by omega
        subst hb0
        rfl
    | succ c ih =>
        intro bits hlt
        rw [Nat.shiftLeft_eq, pow_succ] at hlt
        have hlt_half : bits / 2 < (1 <<< c) := by
          rw [Nat.shiftLeft_eq]
          omega
        rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
        have h_comp : (khTestBit bits ∘ Nat.succ) = khTestBit (bits / 2) := by
          funext i
          exact h_testBit_succ bits i
        rw [h_comp, h_testBit_zero, h_pop_rec bits]
        by_cases hmod : bits % 2 = 1
        · have hbeq : Nat.beq (bits % 2) 1 = true := (h_nbeq_t _ _).mpr hmod
          rw [hbeq]
          simp only [↓reduceIte, List.length_cons, List.length_map, ← ih (bits / 2) hlt_half]
          omega
        · have hbeq : Nat.beq (bits % 2) 1 = false := (h_nbeq_f _ _).mpr hmod
          rw [hbeq]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, ← ih (bits / 2) hlt_half]
          omega

  
  
  
  have h_mk_get : ∀ {α : Type} (v : Option α) (l r : KhNatTrie α) (k' : ℕ),
      khTrieGet (khTrieMkNode v l r) k' = khTrieGet (.node v l r) k' := by
    intro α v l r k'
    cases v <;> cases l <;> cases r <;> try rfl
    simp only [khTrieMkNode, khTrieGet]
    cases Nat.beq k' 0 <;> cases Nat.beq (k' &&& 1) 0 <;> rfl

  have h_mk_canon : ∀ {α : Type} (v : Option α) (l r : KhNatTrie α),
      (∀ vl ll rl, l = .node vl ll rl → vl = none) →
      IsCanonicalTrie l → IsCanonicalTrie r →
      IsCanonicalTrie (khTrieMkNode v l r) := by
    intro α v l r hnr hl hr
    cases v <;> cases l <;> cases r
    · exact trivial
    · exact ⟨(by rintro ⟨_, _, h⟩; cases h), hnr, hl, hr⟩
    · exact ⟨(by rintro ⟨_, h, _⟩; cases h), hnr, hl, hr⟩
    · exact ⟨(by rintro ⟨_, h, _⟩; cases h), hnr, hl, hr⟩
    · exact ⟨(by rintro ⟨h, _, _⟩; cases h), hnr, hl, hr⟩
    · exact ⟨(by rintro ⟨h, _, _⟩; cases h), hnr, hl, hr⟩
    · exact ⟨(by rintro ⟨h, _, _⟩; cases h), hnr, hl, hr⟩
    · exact ⟨(by rintro ⟨h, _, _⟩; cases h), hnr, hl, hr⟩

  have h_mk_none_root : ∀ {α : Type} (l r : KhNatTrie α) (vl : Option α) (ll rl : KhNatTrie α),
      khTrieMkNode none l r = .node vl ll rl → vl = none := by
    intro α l r vl ll rl h
    cases l <;> cases r <;> simp [khTrieMkNode] at h
    · exact h.1.symm
    · exact h.1.symm
    · exact h.1.symm

  have h_setAux_none_root : ∀ {α : Type} (fuel : ℕ) (t : KhNatTrie α) (m : ℕ) (val : Option α),
      (∀ vl ll rl, t = .node vl ll rl → vl = none) →
      ∀ vl ll rl, khTrieSetAux fuel t (m + 1) val = .node vl ll rl → vl = none := by
    intro α fuel t m val hnr vl ll rl h
    cases fuel with
    | zero => exact hnr vl ll rl h
    | succ fuel =>
        cases t with
        | empty =>
            cases val with
            | none => cases h
            | some x =>
                change (if Nat.beq ((m + 1) &&& 1) 0 then
                  khTrieMkNode none (khTrieSetAux fuel .empty ((m + 1) >>> 1) (some x)) .empty
                else
                  khTrieMkNode none .empty (khTrieSetAux fuel .empty ((m + 1) >>> 1) (some x))) =
                    .node vl ll rl at h
                split_ifs at h <;> exact h_mk_none_root _ _ vl ll rl h
        | node v0 l r =>
            have hv0 : v0 = none := hnr v0 l r rfl
            subst hv0
            change (if Nat.beq ((m + 1) &&& 1) 0 then
              khTrieMkNode none (khTrieSetAux fuel l ((m + 1) >>> 1) val) r
            else
              khTrieMkNode none l (khTrieSetAux fuel r ((m + 1) >>> 1) val)) =
                .node vl ll rl at h
            split_ifs at h <;> exact h_mk_none_root _ _ vl ll rl h

  have h_setAux_spec : ∀ {α : Type} (fuel : ℕ) (t : KhNatTrie α) (k : ℕ) (val : Option α),
      k < fuel →
      (∀ k' : ℕ, khTrieGet (khTrieSetAux fuel t k val) k' =
        if k' = k then val else khTrieGet t k') ∧
      (IsCanonicalTrie t → IsCanonicalTrie (khTrieSetAux fuel t k val)) := by
    intro α fuel
    induction fuel with
    | zero =>
        intro t k val hk
        omega
    | succ fuel ih =>
        intro t k val hk
        cases t with
        | empty =>
            cases k with
            | zero =>
                cases val with
                | none =>
                    refine ⟨fun k' => ?_, fun _ => trivial⟩
                    simp only [khTrieSetAux, khTrieGet]
                    split_ifs <;> rfl
                | some x =>
                    refine ⟨fun k' => ?_, fun _ => ?_⟩
                    · cases k' with
                      | zero => rfl
                      | succ m' => simp [khTrieSetAux, khTrieGet, h_succ_beq0]
                    · exact ⟨(by rintro ⟨h, _, _⟩; cases h), (fun _ _ _ h => by cases h), trivial, trivial⟩
            | succ m =>
                have h_div_lt : ((m + 1) >>> 1) < fuel := by rw [h_shr1]; omega
                cases val with
                | none =>
                    refine ⟨fun k' => ?_, fun _ => trivial⟩
                    change khTrieGet .empty k' = if k' = m + 1 then none else khTrieGet .empty k'
                    split_ifs <;> rfl
                | some x =>
                    obtain ⟨ih_get, ih_can⟩ := ih (.empty : KhNatTrie α) ((m + 1) >>> 1) (some x) h_div_lt
                    change (∀ k', khTrieGet (if Nat.beq ((m + 1) &&& 1) 0 then
                        khTrieMkNode none (khTrieSetAux fuel .empty ((m + 1) >>> 1) (some x)) .empty
                      else
                        khTrieMkNode none .empty (khTrieSetAux fuel .empty ((m + 1) >>> 1) (some x))) k' =
                        if k' = m + 1 then some x else khTrieGet .empty k') ∧
                      (IsCanonicalTrie (.empty : KhNatTrie α) →
                        IsCanonicalTrie (if Nat.beq ((m + 1) &&& 1) 0 then
                          khTrieMkNode none (khTrieSetAux fuel .empty ((m + 1) >>> 1) (some x)) .empty
                        else
                          khTrieMkNode none .empty (khTrieSetAux fuel .empty ((m + 1) >>> 1) (some x))))
                    constructor
                    · intro k'
                      cases hp : Nat.beq ((m + 1) &&& 1) 0
                      · simp only [Bool.false_eq_true, ↓reduceIte, h_mk_get]
                        cases k' with
                        | zero => simp [khTrieGet]
                        | succ m' =>
                            simp only [khTrieGet, h_succ_beq0, Bool.false_eq_true, ↓reduceIte]
                            cases hp' : Nat.beq ((m' + 1) &&& 1) 0
                            · simp only [Bool.false_eq_true, ↓reduceIte, ih_get]
                              have hm_odd : (m + 1) % 2 = 1 := by
                                have := (h_nbeq_f _ _).mp hp; rw [h_and1] at this; omega
                              have hm'_odd : (m' + 1) % 2 = 1 := by
                                have := (h_nbeq_f _ _).mp hp'; rw [h_and1] at this; omega
                              have heq_iff : ((m' + 1) >>> 1 = (m + 1) >>> 1) ↔ (m' + 1 = m + 1) := by
                                rw [h_shr1, h_shr1]; omega
                              by_cases h1 : m' + 1 = m + 1
                              · rw [if_pos (heq_iff.mpr h1), if_pos h1]
                              · rw [if_neg (mt heq_iff.mp h1), if_neg h1]; rfl
                            · simp only [↓reduceIte]
                              have hm_odd : (m + 1) % 2 = 1 := by
                                have := (h_nbeq_f _ _).mp hp; rw [h_and1] at this; omega
                              have hm'_even : (m' + 1) % 2 = 0 := by
                                have := (h_nbeq_t _ _).mp hp'; rw [h_and1] at this; exact this
                              have hne_m : m' + 1 ≠ m + 1 := by omega
                              rw [if_neg hne_m]
                      · simp only [↓reduceIte, h_mk_get]
                        cases k' with
                        | zero => simp [khTrieGet]
                        | succ m' =>
                            simp only [khTrieGet, h_succ_beq0, Bool.false_eq_true, ↓reduceIte]
                            cases hp' : Nat.beq ((m' + 1) &&& 1) 0
                            · simp only [Bool.false_eq_true, ↓reduceIte]
                              have hm_even : (m + 1) % 2 = 0 := by
                                have := (h_nbeq_t _ _).mp hp; rw [h_and1] at this; exact this
                              have hm'_odd : (m' + 1) % 2 = 1 := by
                                have := (h_nbeq_f _ _).mp hp'; rw [h_and1] at this; omega
                              have hne_m : m' + 1 ≠ m + 1 := by omega
                              rw [if_neg hne_m]
                            · simp only [↓reduceIte, ih_get]
                              have hm_even : (m + 1) % 2 = 0 := by
                                have := (h_nbeq_t _ _).mp hp; rw [h_and1] at this; exact this
                              have hm'_even : (m' + 1) % 2 = 0 := by
                                have := (h_nbeq_t _ _).mp hp'; rw [h_and1] at this; exact this
                              have heq_iff : ((m' + 1) >>> 1 = (m + 1) >>> 1) ↔ (m' + 1 = m + 1) := by
                                rw [h_shr1, h_shr1]; omega
                              by_cases h1 : m' + 1 = m + 1
                              · rw [if_pos (heq_iff.mpr h1), if_pos h1]
                              · rw [if_neg (mt heq_iff.mp h1), if_neg h1]; rfl
                    · intro _
                      cases hp : Nat.beq ((m + 1) &&& 1) 0
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        exact h_mk_canon none .empty _ (fun _ _ _ h => by cases h) trivial (ih_can trivial)
                      · simp only [↓reduceIte]
                        have hm_even : (m + 1) % 2 = 0 := by
                          have := (h_nbeq_t _ _).mp hp; rw [h_and1] at this; exact this
                        have h_pos_shr : ∃ q, (m + 1) >>> 1 = q + 1 := ⟨(m + 1) / 2 - 1, by rw [h_shr1]; omega⟩
                        obtain ⟨q, hq⟩ := h_pos_shr
                        rw [hq]
                        exact h_mk_canon none _ .empty
                          (h_setAux_none_root fuel .empty q (some x) (fun _ _ _ h => by cases h))
                          (hq ▸ ih_can trivial) trivial
        | node v0 l r =>
            cases k with
            | zero =>
                refine ⟨fun k' => ?_, fun hcan => ?_⟩
                · simp only [khTrieSetAux, h_mk_get]
                  cases k' with
                  | zero => simp [khTrieGet]
                  | succ m' => simp [khTrieGet, h_succ_beq0]
                · obtain ⟨_, hnr, hl, hr⟩ := hcan
                  exact h_mk_canon val l r hnr hl hr
            | succ m =>
                have h_div_lt : ((m + 1) >>> 1) < fuel := by rw [h_shr1]; omega
                change (∀ k', khTrieGet (if Nat.beq ((m + 1) &&& 1) 0 then
                    khTrieMkNode v0 (khTrieSetAux fuel l ((m + 1) >>> 1) val) r
                  else
                    khTrieMkNode v0 l (khTrieSetAux fuel r ((m + 1) >>> 1) val)) k' =
                    if k' = m + 1 then val else khTrieGet (.node v0 l r) k') ∧
                  (IsCanonicalTrie (.node v0 l r) →
                    IsCanonicalTrie (if Nat.beq ((m + 1) &&& 1) 0 then
                      khTrieMkNode v0 (khTrieSetAux fuel l ((m + 1) >>> 1) val) r
                    else
                      khTrieMkNode v0 l (khTrieSetAux fuel r ((m + 1) >>> 1) val)))
                constructor
                · intro k'
                  cases hp : Nat.beq ((m + 1) &&& 1) 0
                  · obtain ⟨ih_get, _⟩ := ih r ((m + 1) >>> 1) val h_div_lt
                    simp only [Bool.false_eq_true, ↓reduceIte, h_mk_get]
                    cases k' with
                    | zero => simp [khTrieGet]
                    | succ m' =>
                        simp only [khTrieGet, h_succ_beq0, Bool.false_eq_true, ↓reduceIte]
                        cases hp' : Nat.beq ((m' + 1) &&& 1) 0
                        · simp only [Bool.false_eq_true, ↓reduceIte, ih_get]
                          have hm_odd : (m + 1) % 2 = 1 := by
                            have := (h_nbeq_f _ _).mp hp; rw [h_and1] at this; omega
                          have hm'_odd : (m' + 1) % 2 = 1 := by
                            have := (h_nbeq_f _ _).mp hp'; rw [h_and1] at this; omega
                          have heq_iff : ((m' + 1) >>> 1 = (m + 1) >>> 1) ↔ (m' + 1 = m + 1) := by
                            rw [h_shr1, h_shr1]; omega
                          by_cases h1 : m' + 1 = m + 1
                          · rw [if_pos (heq_iff.mpr h1), if_pos h1]
                          · rw [if_neg (mt heq_iff.mp h1), if_neg h1]
                        · simp only [↓reduceIte]
                          have hm_odd : (m + 1) % 2 = 1 := by
                            have := (h_nbeq_f _ _).mp hp; rw [h_and1] at this; omega
                          have hm'_even : (m' + 1) % 2 = 0 := by
                            have := (h_nbeq_t _ _).mp hp'; rw [h_and1] at this; exact this
                          have hne_m : m' + 1 ≠ m + 1 := by omega
                          rw [if_neg hne_m]
                  · obtain ⟨ih_get, _⟩ := ih l ((m + 1) >>> 1) val h_div_lt
                    simp only [↓reduceIte, h_mk_get]
                    cases k' with
                    | zero => simp [khTrieGet]
                    | succ m' =>
                        simp only [khTrieGet, h_succ_beq0, Bool.false_eq_true, ↓reduceIte]
                        cases hp' : Nat.beq ((m' + 1) &&& 1) 0
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          have hm_even : (m + 1) % 2 = 0 := by
                            have := (h_nbeq_t _ _).mp hp; rw [h_and1] at this; exact this
                          have hm'_odd : (m' + 1) % 2 = 1 := by
                            have := (h_nbeq_f _ _).mp hp'; rw [h_and1] at this; omega
                          have hne_m : m' + 1 ≠ m + 1 := by omega
                          rw [if_neg hne_m]
                        · simp only [↓reduceIte, ih_get]
                          have hm_even : (m + 1) % 2 = 0 := by
                            have := (h_nbeq_t _ _).mp hp; rw [h_and1] at this; exact this
                          have hm'_even : (m' + 1) % 2 = 0 := by
                            have := (h_nbeq_t _ _).mp hp'; rw [h_and1] at this; exact this
                          have heq_iff : ((m' + 1) >>> 1 = (m + 1) >>> 1) ↔ (m' + 1 = m + 1) := by
                            rw [h_shr1, h_shr1]; omega
                          by_cases h1 : m' + 1 = m + 1
                          · rw [if_pos (heq_iff.mpr h1), if_pos h1]
                          · rw [if_neg (mt heq_iff.mp h1), if_neg h1]
                · rintro ⟨_, hnr, hl, hr⟩
                  cases hp : Nat.beq ((m + 1) &&& 1) 0
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact h_mk_canon v0 l _ hnr hl ((ih r ((m + 1) >>> 1) val h_div_lt).2 hr)
                  · simp only [↓reduceIte]
                    have hm_even : (m + 1) % 2 = 0 := by
                      have := (h_nbeq_t _ _).mp hp; rw [h_and1] at this; exact this
                    have h_pos_shr : ∃ q, (m + 1) >>> 1 = q + 1 := ⟨(m + 1) / 2 - 1, by rw [h_shr1]; omega⟩
                    obtain ⟨q, hq⟩ := h_pos_shr
                    rw [hq]
                    exact h_mk_canon v0 _ r
                      (h_setAux_none_root fuel l q val hnr)
                      (hq ▸ (ih l ((m + 1) >>> 1) val h_div_lt).2 hl) hr

  have h_trie_set_canon : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α),
      IsCanonicalTrie t → IsCanonicalTrie (khTrieSet t k val) :=
    fun t k val h => (h_setAux_spec (k + 1) t k val (Nat.lt_succ_self k)).2 h

  have h_trie_get_set : ∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α) (k' : ℕ),
      khTrieGet (khTrieSet t k val) k' = if k' = k then val else khTrieGet t k' :=
    fun t k val k' => (h_setAux_spec (k + 1) t k val (Nat.lt_succ_self k)).1 k'

  have h_empty_get_none : ∀ {α : Type} (t : KhNatTrie α),
      khTrieIsEmpty t = true → ∀ k, khTrieGet t k = none := by
    intro α t
    induction t with
    | empty => intro _ _; rfl
    | node v l r ihl ihr =>
        intro hemp k
        cases v with
        | some _ => cases hemp
        | none =>
            simp only [khTrieIsEmpty, Bool.and_eq_true] at hemp
            cases k with
            | zero => rfl
            | succ m =>
                simp only [khTrieGet, h_succ_beq0, Bool.false_eq_true, ↓reduceIte]
                split_ifs
                · exact ihl hemp.1 _
                · exact ihr hemp.2 _

  have h_canon_isEmpty_iff : ∀ {α : Type} (t : KhNatTrie α),
      IsCanonicalTrie t → (khTrieIsEmpty t = true ↔ t = .empty) := by
    intro α t
    induction t with
    | empty => intro _; simp [khTrieIsEmpty]
    | node v l r ihl ihr =>
        rintro ⟨hne, _, hl, hr⟩
        constructor
        · intro hemp
          cases v with
          | some _ => cases hemp
          | none =>
              simp only [khTrieIsEmpty, Bool.and_eq_true] at hemp
              exact absurd ⟨rfl, (ihl hl).mp hemp.1, (ihr hr).mp hemp.2⟩ hne
        · intro h; cases h

  have h_canon2_empty : ∀ {α : Type}, IsCanonicalTrie2 (.empty : KhNatTrie (KhNatTrie α)) :=
    ⟨trivial, fun _ _ h => by cases h⟩

  have h_canon2_set : ∀ {α : Type} (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ) (val : Option α),
      IsCanonicalTrie2 t → IsCanonicalTrie2 (khTrieSet2 t k1 k2 val) := by
    intro α t k1 k2 val ⟨ht, hsub⟩
    unfold khTrieSet2
    refine ⟨h_trie_set_canon t k1 _ ht, fun k1' t2' hget => ?_⟩
    rw [h_trie_get_set] at hget
    by_cases hk : k1' = k1
    · rw [if_pos hk] at hget
      let sub := (khTrieGet t k1).getD .empty
      have hsub_can : IsCanonicalTrie sub := by
        dsimp [sub]
        cases hg : khTrieGet t k1 with
        | none => exact trivial
        | some s => exact (hsub k1 s hg).1
      let t2 := khTrieSet sub k2 val
      have ht2_can : IsCanonicalTrie t2 := h_trie_set_canon sub k2 val hsub_can
      change (if khTrieIsEmpty t2 then none else some t2) = some t2' at hget
      cases hemp : khTrieIsEmpty t2
      · rw [hemp] at hget
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hget
        subst hget
        refine ⟨ht2_can, ?_⟩
        intro heq
        rw [heq] at hemp
        cases hemp
      · rw [hemp] at hget
        cases hget
    · rw [if_neg hk] at hget
      exact hsub k1' t2' hget

  have h_trie_get2_set2 : ∀ {α : Type} (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ) (val : Option α)
      (k1' k2' : ℕ),
      khTrieGet2 (khTrieSet2 t k1 k2 val) k1' k2' =
        if k1' = k1 ∧ k2' = k2 then val else khTrieGet2 t k1' k2' := by
    intro α t k1 k2 val k1' k2'
    unfold khTrieGet2 khTrieSet2
    rw [h_trie_get_set]
    by_cases hk1 : k1' = k1
    · subst hk1
      simp only [↓reduceIte, true_and]
      let sub := (khTrieGet t k1').getD .empty
      have h_sub_get : khTrieGet sub k2' =
          match khTrieGet t k1' with | none => none | some t2 => khTrieGet t2 k2' := by
        dsimp [sub]
        cases khTrieGet t k1' <;> rfl
      let t2 := khTrieSet sub k2 val
      cases hemp : khTrieIsEmpty t2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change khTrieGet t2 k2' = _
        dsimp [t2]
        rw [h_trie_get_set, h_sub_get]
        by_cases h2 : k2' = k2
        · simp [h2]
        · simp only [if_neg h2]
          cases khTrieGet t k1' <;> rfl
      · simp only [↓reduceIte]
        have hnone : khTrieGet t2 k2' = none := h_empty_get_none t2 hemp k2'
        dsimp [t2] at hnone
        rw [h_trie_get_set, h_sub_get] at hnone
        by_cases h2 : k2' = k2
        · simp [h2] at hnone ⊢; exact hnone.symm
        · simp only [if_neg h2] at hnone ⊢
          cases hgt : khTrieGet t k1' <;> rw [hgt] at hnone <;> exact hnone.symm
    · simp only [hk1, false_and, ↓reduceIte]

  have h_empty_get2_none : ∀ {α : Type} (t : KhNatTrie (KhNatTrie α)),
      khTrieIsEmpty t = true → ∀ k1 k2, khTrieGet2 t k1 k2 = none := by
    intro α t hemp k1 k2
    unfold khTrieGet2
    rw [h_empty_get_none t hemp k1]

  have h_trie_get4_set4 : ∀ {α : Type} (t : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie α))))
      (k1 k2 k3 k4 : ℕ) (val : Option α) (k1' k2' k3' k4' : ℕ),
      khTrieGet4 (khTrieSet4 t k1 k2 k3 k4 val) k1' k2' k3' k4' =
        if k1' = k1 ∧ k2' = k2 ∧ k3' = k3 ∧ k4' = k4 then val else khTrieGet4 t k1' k2' k3' k4' := by
    intro α t k1 k2 k3 k4 val k1' k2' k3' k4'
    unfold khTrieGet4 khTrieSet4
    rw [h_trie_get2_set2]
    by_cases hk12 : k1' = k1 ∧ k2' = k2
    · rcases hk12 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, true_and]
      let sub := (khTrieGet2 t k1' k2').getD .empty
      have h_sub_get : khTrieGet2 sub k3' k4' =
          match khTrieGet2 t k1' k2' with | none => none | some t3 => khTrieGet2 t3 k3' k4' := by
        dsimp [sub]
        cases khTrieGet2 t k1' k2' <;> rfl
      let sub' := khTrieSet2 sub k3 k4 val
      cases hemp : khTrieIsEmpty sub'
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change khTrieGet2 sub' k3' k4' = _
        dsimp [sub']
        rw [h_trie_get2_set2, h_sub_get]
        by_cases h34 : k3' = k3 ∧ k4' = k4
        · simp [h34]
        · simp only [if_neg h34]
          cases khTrieGet2 t k1' k2' <;> rfl
      · simp only [↓reduceIte]
        have hnone : khTrieGet2 sub' k3' k4' = none := h_empty_get2_none sub' hemp k3' k4'
        dsimp [sub'] at hnone
        rw [h_trie_get2_set2, h_sub_get] at hnone
        by_cases h34 : k3' = k3 ∧ k4' = k4
        · simp [h34] at hnone ⊢; exact hnone.symm
        · simp only [if_neg h34] at hnone ⊢
          cases hgt : khTrieGet2 t k1' k2' <;> rw [hgt] at hnone <;> exact hnone.symm
    · rw [if_neg hk12]
      have h_false : ¬(k1' = k1 ∧ k2' = k2 ∧ k3' = k3 ∧ k4' = k4) := by
        rintro ⟨h1, h2, _, _⟩; exact hk12 ⟨h1, h2⟩
      rw [if_neg h_false]

  have h_trie_get5_set5 : ∀ {α : Type}
      (t : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie α)))))
      (k1 k2 k3 k4 k5 : ℕ) (val : Option α) (k1' k2' k3' k4' k5' : ℕ),
      khTrieGet5 (khTrieSet5 t k1 k2 k3 k4 k5 val) k1' k2' k3' k4' k5' =
        if k1' = k1 ∧ k2' = k2 ∧ k3' = k3 ∧ k4' = k4 ∧ k5' = k5 then val
        else khTrieGet5 t k1' k2' k3' k4' k5' := by
    intro α t k1 k2 k3 k4 k5 val k1' k2' k3' k4' k5'
    unfold khTrieGet5 khTrieSet5
    rw [h_trie_get_set]
    by_cases hk1 : k1' = k1
    · subst hk1
      simp only [↓reduceIte, true_and]
      let sub := (khTrieGet t k1').getD .empty
      have h_sub_get : khTrieGet4 sub k2' k3' k4' k5' =
          match khTrieGet t k1' with | none => none | some t2 => khTrieGet4 t2 k2' k3' k4' k5' := by
        dsimp [sub]
        cases khTrieGet t k1' <;> rfl
      let sub' := khTrieSet4 sub k2 k3 k4 k5 val
      cases hemp : khTrieIsEmpty sub'
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change khTrieGet4 sub' k2' k3' k4' k5' = _
        dsimp [sub']
        rw [h_trie_get4_set4, h_sub_get]
        split_ifs <;> cases khTrieGet t k1' <;> rfl
      · simp only [↓reduceIte]
        have hnone : khTrieGet4 sub' k2' k3' k4' k5' = none := by
          unfold khTrieGet4 khTrieGet2
          rw [h_empty_get_none sub' hemp k2']
        dsimp [sub'] at hnone
        rw [h_trie_get4_set4, h_sub_get] at hnone
        revert hnone
        cases khTrieGet t k1' <;> (intro hnone; exact hnone.symm)
    · simp only [hk1, false_and, ↓reduceIte]

  have h_toListAux_eq : ∀ {α : Type} (t : KhNatTrie α) (base mult : ℕ) (acc : List (ℕ × α)),
      khTrieToListAux t base mult acc =
        (khTrieToList t).map (fun p => (base + mult * p.1, p.2)) ++ acc := by
    intro α t
    induction t with
    | empty => intro _ _ _; rfl
    | node v l r ihl ihr =>
        intro base mult acc
        have h_node_01 : khTrieToList (.node v l r) =
            (match v with | some x => [(0, x)] | none => []) ++
            ((khTrieToList l).map (fun p => (2 * p.1, p.2)) ++
             (khTrieToList r).map (fun p => (1 + 2 * p.1, p.2))) := by
          unfold khTrieToList
          simp only [khTrieToListAux, h_shl1]
          rw [ihr (0 + 1) (1 * 2) [], ihl 0 (1 * 2) _]
          have hf1 : (fun p : ℕ × α => (0 + 1 * 2 * p.1, p.2)) = (fun p => (2 * p.1, p.2)) := by
            funext p; simp
          have hf2 : (fun p : ℕ × α => (0 + 1 + 1 * 2 * p.1, p.2)) = (fun p => (1 + 2 * p.1, p.2)) := by
            funext p; simp
          rw [hf1, hf2, List.append_nil]
          cases v <;> rfl
        simp only [khTrieToListAux, h_shl1]
        rw [ihr (base + mult) (mult * 2) acc, ihl base (mult * 2) _, h_node_01]
        simp only [List.map_append, List.map_map, List.append_assoc]
        have hg1 : ((fun p : ℕ × α => (base + mult * p.1, p.2)) ∘ (fun p : ℕ × α => (2 * p.1, p.2))) =
            (fun p : ℕ × α => (base + mult * 2 * p.1, p.2)) := by
          funext p; dsimp; congr 1; ring
        have hg2 : ((fun p : ℕ × α => (base + mult * p.1, p.2)) ∘ (fun p : ℕ × α => (1 + 2 * p.1, p.2))) =
            (fun p : ℕ × α => (base + mult + mult * 2 * p.1, p.2)) := by
          funext p; dsimp; congr 1; ring
        rw [hg1, hg2]
        cases v <;> simp

  have h_trie_toList_spec : ∀ {α : Type} (t : KhNatTrie α),
      IsCanonicalTrie t →
      ((khTrieToList t).map Prod.fst).Nodup ∧
      (∀ k x, (k, x) ∈ khTrieToList t ↔ khTrieGet t k = some x) := by
    intro α t
    induction t with
    | empty =>
        intro _
        refine ⟨List.nodup_nil, fun k x => ?_⟩
        simp [khTrieToList, khTrieToListAux, khTrieGet]
    | node v l r ihl ihr =>
        rintro ⟨_, hnr, hl, hr⟩
        obtain ⟨hl_nd, hl_mem⟩ := ihl hl
        obtain ⟨hr_nd, hr_mem⟩ := ihr hr
        have hl_get0 : khTrieGet l 0 = none := by
          cases l with
          | empty => rfl
          | node vl ll rl => exact hnr vl ll rl rfl
        have hl_pos : ∀ p ∈ khTrieToList l, 1 ≤ p.1 := by
          intro p hp
          rcases p with ⟨kl, xl⟩
          have hg := (hl_mem kl xl).mp hp
          cases kl with
          | zero => rw [hl_get0] at hg; cases hg
          | succ m => omega
        let rootL : List (ℕ × α) := match v with | some x => [(0, x)] | none => []
        let L_l := (khTrieToList l).map (fun p : ℕ × α => (2 * p.1, p.2))
        let L_r := (khTrieToList r).map (fun p : ℕ × α => (1 + 2 * p.1, p.2))
        have h_decomp : khTrieToList (.node v l r) = rootL ++ (L_l ++ L_r) := by
          unfold khTrieToList
          simp only [khTrieToListAux, h_shl1]
          rw [h_toListAux_eq r (0 + 1) (1 * 2) [], h_toListAux_eq l 0 (1 * 2) _]
          have hf1 : (fun p : ℕ × α => (0 + 1 * 2 * p.1, p.2)) = (fun p => (2 * p.1, p.2)) := by
            funext p; simp
          have hf2 : (fun p : ℕ × α => (0 + 1 + 1 * 2 * p.1, p.2)) = (fun p => (1 + 2 * p.1, p.2)) := by
            funext p; simp
          rw [hf1, hf2, List.append_nil]
          cases v <;> rfl
        rw [h_decomp]
        have hLl_fst : L_l.map Prod.fst = ((khTrieToList l).map Prod.fst).map (fun k => 2 * k) := by
          simp [L_l, List.map_map]
        have hLr_fst : L_r.map Prod.fst = ((khTrieToList r).map Prod.fst).map (fun k => 1 + 2 * k) := by
          simp [L_r, List.map_map]
        have hLl_nd : (L_l.map Prod.fst).Nodup := by
          rw [hLl_fst]
          exact hl_nd.map (fun a b h => by omega)
        have hLr_nd : (L_r.map Prod.fst).Nodup := by
          rw [hLr_fst]
          exact hr_nd.map (fun a b h => by omega)
        have hLlr_nd : ((L_l ++ L_r).map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hLl_nd, hLr_nd, ?_⟩
          intro a ha b hb hab
          rw [hLl_fst, List.mem_map] at ha
          rw [hLr_fst, List.mem_map] at hb
          obtain ⟨kl, _, rfl⟩ := ha
          obtain ⟨kr, _, rfl⟩ := hb
          omega
        have h0_not_mem : 0 ∉ (L_l ++ L_r).map Prod.fst := by
          rw [List.map_append, List.mem_append]
          rintro (ha | hb)
          · rw [hLl_fst, List.mem_map] at ha
            obtain ⟨kl, hkl_in, h0⟩ := ha
            rw [List.mem_map] at hkl_in
            obtain ⟨p, hp_in, rfl⟩ := hkl_in
            have := hl_pos p hp_in
            omega
          · rw [hLr_fst, List.mem_map] at hb
            obtain ⟨kr, _, h0⟩ := hb
            omega
        constructor
        · cases v with
          | none => exact hLlr_nd
          | some x =>
              change (([(0, x)] ++ (L_l ++ L_r)).map Prod.fst).Nodup
              simp only [List.singleton_append, List.map_cons, List.nodup_cons]
              exact ⟨h0_not_mem, hLlr_nd⟩
        · intro k x
          cases k with
          | zero =>
              have h_not_Ll : (0, x) ∉ L_l := by
                intro hm
                have : (0 : ℕ) ∈ (L_l ++ L_r).map Prod.fst := by
                  rw [List.map_append, List.mem_append]
                  exact Or.inl (List.mem_map_of_mem hm)
                exact h0_not_mem this
              have h_not_Lr : (0, x) ∉ L_r := by
                intro hm
                have : (0 : ℕ) ∈ (L_l ++ L_r).map Prod.fst := by
                  rw [List.map_append, List.mem_append]
                  exact Or.inr (List.mem_map_of_mem hm)
                exact h0_not_mem this
              cases v with
              | none =>
                  change (0, x) ∈ [] ++ (L_l ++ L_r) ↔ khTrieGet (.node none l r) 0 = some x
                  simp only [List.nil_append, List.mem_append, h_not_Ll, h_not_Lr, or_self,
                    khTrieGet, Nat.beq, ↓reduceIte, reduceCtorEq]
              | some y =>
                  change (0, x) ∈ [(0, y)] ++ (L_l ++ L_r) ↔ khTrieGet (.node (some y) l r) 0 = some x
                  simp only [List.singleton_append, List.mem_cons, List.mem_append,
                    h_not_Ll, h_not_Lr, or_self, or_false, Prod.mk.injEq, true_and, khTrieGet,
                    Nat.beq, ↓reduceIte, Option.some.injEq]
                  exact ⟨fun h => h.symm, fun h => h.symm⟩
          | succ m =>
              have h_not_root : (m + 1, x) ∉ rootL := by
                dsimp [rootL]
                cases v <;> simp
              simp only [List.mem_append, h_not_root, false_or, khTrieGet,
                h_succ_beq0, Bool.false_eq_true, ↓reduceIte]
              cases hp : Nat.beq ((m + 1) &&& 1) 0
              · simp only [Bool.false_eq_true, ↓reduceIte, h_shr1]
                have hm_odd : (m + 1) % 2 = 1 := by
                  have := (h_nbeq_f _ _).mp hp; rw [h_and1] at this; omega
                have h_not_Ll : (m + 1, x) ∉ L_l := by
                  simp only [L_l, List.mem_map, Prod.mk.injEq]
                  rintro ⟨⟨kl, _⟩, _, h1, _⟩
                  omega
                simp only [h_not_Ll, false_or, L_r, List.mem_map, Prod.mk.injEq]
                rw [← hr_mem ((m + 1) / 2) x]
                constructor
                · rintro ⟨⟨kr, xr⟩, hmem, hk_eq, hx_eq⟩
                  have hkr : kr = (m + 1) / 2 := by omega
                  subst hkr hx_eq
                  exact hmem
                · intro hmem
                  exact ⟨((m + 1) / 2, x), hmem, by omega, rfl⟩
              · simp only [↓reduceIte, h_shr1]
                have hm_even : (m + 1) % 2 = 0 := by
                  have := (h_nbeq_t _ _).mp hp; rw [h_and1] at this; exact this
                have h_not_Lr : (m + 1, x) ∉ L_r := by
                  simp only [L_r, List.mem_map, Prod.mk.injEq]
                  rintro ⟨⟨kr, _⟩, _, h1, _⟩
                  omega
                simp only [h_not_Lr, or_false, L_l, List.mem_map, Prod.mk.injEq]
                rw [← hl_mem ((m + 1) / 2) x]
                constructor
                · rintro ⟨⟨kl, xl⟩, hmem, hk_eq, hx_eq⟩
                  have hkl : kl = (m + 1) / 2 := by omega
                  subst hkl hx_eq
                  exact hmem
                · intro hmem
                  exact ⟨((m + 1) / 2, x), hmem, by omega, rfl⟩

  
  
  
  have h_wf_zero : IsWfFrac khFracZero := le_rfl
  have h_wf_one : IsWfFrac khFracOne := le_rfl
  have h_wf_negOne : IsWfFrac khFracNegOne := le_rfl
  have h_wf_wt : ∀ (b : Bool) (wt : ℕ), IsWfFrac (b, wt, 1) := fun _ _ => le_rfl

  have h_wf_norm : ∀ (pos : Bool) (n d : ℕ), IsWfFrac (khFracNormSigned pos n d) := by
    intro pos n d
    unfold khFracNormSigned IsWfFrac
    cases hn0 : Nat.beq n 0
    · cases hd0 : Nat.beq d 0
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        have hd_ne0 : d ≠ 0 := (h_nbeq_f d 0).mp hd0
        cases hd1 : Nat.beq d 1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hd_ne1 : d ≠ 1 := (h_nbeq_f d 1).mp hd1
          cases hg1 : Nat.beq (Nat.gcd n d) 1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hg_pos : 0 < Nat.gcd n d := Nat.gcd_pos_of_pos_right n (by omega)
            have hg_le : Nat.gcd n d ≤ d := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n d)
            exact Nat.div_pos hg_le hg_pos
          · simp only [↓reduceIte]; omega
        · simp only [↓reduceIte]; exact le_rfl
      · simp [khFracZero]
    · simp [khFracZero]

  have h_rat_zero : khFracToRat khFracZero = 0 := by simp [khFracToRat, khFracZero]
  have h_rat_one : khFracToRat khFracOne = 1 := by simp [khFracToRat, khFracOne]
  have h_rat_negOne : khFracToRat khFracNegOne = -1 := by simp [khFracToRat, khFracNegOne]
  have h_rat_wt : ∀ wt : ℕ, khFracToRat (true, wt, 1) = (wt : ℚ) := by
    intro wt; simp [khFracToRat]

  have h_frac_isZero_iff : ∀ a : KhFrac, IsWfFrac a → (khFracIsZero a = true ↔ khFracToRat a = 0) := by
    rintro ⟨pa, na, da⟩ hda
    change 1 ≤ da at hda
    have hda_ne : (da : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold khFracIsZero khFracToRat
    rw [h_nbeq_t]
    cases pa <;> simp [div_eq_zero_iff, hda_ne]

  have h_rat_norm : ∀ (pos : Bool) (n d : ℕ), 1 ≤ d →
      khFracToRat (khFracNormSigned pos n d) =
        if pos then (n : ℚ) / (d : ℚ) else -((n : ℚ) / (d : ℚ)) := by
    intro pos n d hd
    have hd0 : Nat.beq d 0 = false := (h_nbeq_f d 0).mpr (by omega)
    unfold khFracNormSigned
    rw [hd0, Bool.or_false]
    cases hn0 : Nat.beq n 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hd1 : Nat.beq d 1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hg1 : Nat.beq (Nat.gcd n d) 1
        · simp only [Bool.false_eq_true, ↓reduceIte, khFracToRat]
          let g := Nat.gcd n d
          have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n (by omega)
          have hg_q : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hn_eq : (n / g) * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n d)
          have hd_eq : (d / g) * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right n d)
          have hdiv : ((n / g : ℕ) : ℚ) / ((d / g : ℕ) : ℚ) = (n : ℚ) / (d : ℚ) := by
            conv_rhs => rw [← hn_eq, ← hd_eq]
            push_cast
            exact (mul_div_mul_right ((n / g : ℕ) : ℚ) ((d / g : ℕ) : ℚ) hg_q).symm
          rw [hdiv]
        · simp only [↓reduceIte, khFracToRat]
      · have hd_eq1 : d = 1 := (h_nbeq_t d 1).mp hd1
        subst hd_eq1
        simp only [↓reduceIte, khFracToRat]
    · have hn_eq0 : n = 0 := (h_nbeq_t n 0).mp hn0
      subst hn_eq0
      simp only [↓reduceIte, h_rat_zero]
      cases pos <;> simp

  have h_frac_add : ∀ a b : KhFrac, IsWfFrac a → IsWfFrac b →
      IsWfFrac (khFracAdd a b) ∧ khFracToRat (khFracAdd a b) = khFracToRat a + khFracToRat b := by
    rintro ⟨pa, na, da⟩ ⟨pb, nb, db⟩ ha hb
    change 1 ≤ da at ha
    change 1 ≤ db at hb
    cases hna : Nat.beq na 0
    · cases hnb : Nat.beq nb 0
      · let tup : ℕ × ℕ × ℕ := if Nat.beq da db then (na, nb, da) else (na * db, nb * da, da * db)
        let m1 := tup.1
        let m2 := tup.2.1
        let d := tup.2.2
        have h_common : 1 ≤ d ∧
            (na : ℚ) / (da : ℚ) = (m1 : ℚ) / (d : ℚ) ∧
            (nb : ℚ) / (db : ℚ) = (m2 : ℚ) / (d : ℚ) := by
          dsimp [m1, m2, d, tup]
          cases hdd : Nat.beq da db
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hda_q : (da : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hdb_q : (db : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            refine ⟨Nat.mul_pos ha hb, ?_, ?_⟩
            · push_cast; field_simp
            · push_cast; field_simp
          · have h_eq : da = db := (h_nbeq_t da db).mp hdd
            subst h_eq
            exact ⟨ha, rfl, rfl⟩
        obtain ⟨hd_pos, hq1, hq2⟩ := h_common
        have h_unfold : khFracAdd (pa, na, da) (pb, nb, db) =
            (if Bool.beq pa pb then khFracNormSigned pa (m1 + m2) d
             else if Nat.beq m1 m2 then khFracZero
             else if Nat.ble m2 m1 then khFracNormSigned pa (m1 - m2) d
             else khFracNormSigned pb (m2 - m1) d) := by
          unfold khFracAdd
          simp only [hna, hnb, Bool.false_eq_true, ↓reduceIte]
          rfl
        rw [h_unfold]
        cases hpab : Bool.beq pa pb
        · have hp_ne : pa ≠ pb := (h_bbeq_f pa pb).mp hpab
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hm12 : Nat.beq m1 m2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hble : Nat.ble m2 m1
            · have hlt : m1 < m2 := (h_ble_f m2 m1).mp hble
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨h_wf_norm pb (m2 - m1) d, ?_⟩
              rw [h_rat_norm pb (m2 - m1) d hd_pos, Nat.cast_sub (le_of_lt hlt)]
              unfold khFracToRat
              simp only [hq1, hq2]
              cases pa <;> cases pb <;> try (exfalso; exact hp_ne rfl)
              · simp; ring
              · simp; ring
            · have hle : m2 ≤ m1 := (h_ble_t m2 m1).mp hble
              simp only [↓reduceIte]
              refine ⟨h_wf_norm pa (m1 - m2) d, ?_⟩
              rw [h_rat_norm pa (m1 - m2) d hd_pos, Nat.cast_sub hle]
              unfold khFracToRat
              simp only [hq1, hq2]
              cases pa <;> cases pb <;> try (exfalso; exact hp_ne rfl)
              · simp; ring
              · simp; ring
          · have hm_eq : m1 = m2 := (h_nbeq_t m1 m2).mp hm12
            simp only [↓reduceIte]
            refine ⟨h_wf_zero, ?_⟩
            rw [h_rat_zero]
            unfold khFracToRat
            simp only [hq1, hq2, hm_eq]
            cases pa <;> cases pb <;> try (exfalso; exact hp_ne rfl)
            · simp
            · simp
        · have hp_eq : pa = pb := (h_bbeq_t pa pb).mp hpab
          subst hp_eq
          simp only [↓reduceIte]
          refine ⟨h_wf_norm pa (m1 + m2) d, ?_⟩
          rw [h_rat_norm pa (m1 + m2) d hd_pos, Nat.cast_add]
          unfold khFracToRat
          simp only [hq1, hq2]
          cases pa <;> simp <;> ring
      · have hnb0 : nb = 0 := (h_nbeq_t nb 0).mp hnb
        subst hnb0
        unfold khFracAdd
        simp only [hna, Nat.beq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨ha, ?_⟩
        have hb_rat : khFracToRat (pb, 0, db) = 0 := by cases pb <;> simp [khFracToRat]
        rw [hb_rat, add_zero]
    · have hna0 : na = 0 := (h_nbeq_t na 0).mp hna
      subst hna0
      unfold khFracAdd
      simp only [Nat.beq, ↓reduceIte]
      refine ⟨hb, ?_⟩
      have ha_rat : khFracToRat (pa, 0, da) = 0 := by cases pa <;> simp [khFracToRat]
      rw [ha_rat, zero_add]

  have h_frac_mul : ∀ a b : KhFrac, IsWfFrac a → IsWfFrac b →
      IsWfFrac (khFracMul a b) ∧ khFracToRat (khFracMul a b) = khFracToRat a * khFracToRat b := by
    rintro ⟨pa, na, da⟩ ⟨pb, nb, db⟩ ha hb
    change 1 ≤ da at ha
    change 1 ≤ db at hb
    unfold khFracMul
    cases hna : Nat.beq na 0
    · cases hnb : Nat.beq nb 0
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        refine ⟨h_wf_norm (Bool.beq pa pb) (na * nb) (da * db), ?_⟩
        rw [h_rat_norm (Bool.beq pa pb) (na * nb) (da * db) (Nat.mul_pos ha hb)]
        push_cast
        unfold khFracToRat
        cases pa <;> cases pb <;> simp [Bool.beq, div_mul_div_comm]
      · have hnb0 : nb = 0 := (h_nbeq_t nb 0).mp hnb
        subst hnb0
        simp only [Bool.or_true, ↓reduceIte]
        refine ⟨h_wf_zero, ?_⟩
        rw [h_rat_zero]
        cases pb <;> simp [khFracToRat]
    · have hna0 : na = 0 := (h_nbeq_t na 0).mp hna
      subst hna0
      simp only [Bool.true_or, ↓reduceIte]
      refine ⟨h_wf_zero, ?_⟩
      rw [h_rat_zero]
      cases pa <;> simp [khFracToRat]

  have h_frac_neg : ∀ a : KhFrac, IsWfFrac a →
      IsWfFrac (khFracNeg a) ∧ khFracToRat (khFracNeg a) = -khFracToRat a := by
    rintro ⟨pa, na, da⟩ ha
    unfold khFracNeg
    cases hna : Nat.beq na 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨ha, ?_⟩
      cases pa <;> simp [khFracToRat]
    · have hna0 : na = 0 := (h_nbeq_t na 0).mp hna
      subst hna0
      simp only [↓reduceIte]
      refine ⟨h_wf_zero, ?_⟩
      rw [h_rat_zero]
      cases pa <;> simp [khFracToRat]

  have h_frac_inv : ∀ a : KhFrac, IsWfFrac a → khFracIsZero a = false →
      IsWfFrac (khFracInv a) ∧ khFracToRat (khFracInv a) = (khFracToRat a)⁻¹ := by
    rintro ⟨pa, na, da⟩ ha hnz
    change Nat.beq na 0 = false at hnz
    have hna_ne : na ≠ 0 := (h_nbeq_f na 0).mp hnz
    unfold khFracInv
    simp only [hnz, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by change 1 ≤ na; omega, ?_⟩
    cases pa <;> simp [khFracToRat, inv_div, inv_neg]

  
  
  
  have h_nodup_filter_mem : ∀ (L : List (ℕ × KhFrac)) (m : ℕ) (v : KhFrac),
      (L.map Prod.fst).Nodup → (m, v) ∈ L →
      L.filter (fun p => Nat.beq p.1 m) = [(m, v)] := by
    intro L
    induction L with
    | nil => intro _ _ _ h; cases h
    | cons hd tl ih =>
        rcases hd with ⟨k, w⟩
        intro m v hnd hmem
        simp only [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hmem with heq | htl
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          simp only [List.filter_cons, h_nbeq_refl m, ↓reduceIte]
          have h_nil : tl.filter (fun p => Nat.beq p.1 m) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp hbeq
            have hpk : p.1 = m := (h_nbeq_t p.1 m).mp hbeq
            exact hnd.1 (hpk ▸ List.mem_map_of_mem hp)
          rw [h_nil]
        · have hm_in : m ∈ tl.map Prod.fst := List.mem_map_of_mem htl
          have hkm_ne : k ≠ m := fun h => hnd.1 (h ▸ hm_in)
          simp only [List.filter_cons, (h_nbeq_f k m).mpr hkm_ne, Bool.false_eq_true, ↓reduceIte]
          exact ih m v hnd.2 htl

  have h_eval_toList : ∀ t : KhNatTrie KhFrac, IsWfFracTrie t →
      ∀ m : ℕ, evalCobLc (khTrieToList t) m = khFracToRat ((khTrieGet t m).getD khFracZero) := by
    intro t ⟨hcan, _⟩ m
    obtain ⟨hnd, hmem⟩ := h_trie_toList_spec t hcan
    unfold evalCobLc
    cases hget : khTrieGet t m with
    | none =>
        have h_nil : (khTrieToList t).filter (fun p => Nat.beq p.1 m) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp hbeq
          have hpm : p.1 = m := (h_nbeq_t p.1 m).mp hbeq
          have hg := (hmem p.1 p.2).mp hp
          rw [hpm, hget] at hg
          cases hg
        rw [h_nil]
        simp [h_rat_zero]
    | some v =>
        have h_in : (m, v) ∈ khTrieToList t := (hmem m v).mpr hget
        rw [h_nodup_filter_mem (khTrieToList t) m v hnd h_in]
        simp

  have h_addLc_spec : ∀ (t : KhNatTrie KhFrac) (items : KhCobLinComb) (scale : KhFrac),
      IsWfFracTrie t → (∀ p ∈ items, IsWfFrac p.2) → IsWfFrac scale →
      IsWfFracTrie (khAddLinCombTrie t items scale) ∧
      ∀ m : ℕ, khFracToRat ((khTrieGet (khAddLinCombTrie t items scale) m).getD khFracZero) =
        khFracToRat ((khTrieGet t m).getD khFracZero) + khFracToRat scale * evalCobLc items m := by
    intro t items scale ht hitems hscale
    unfold khAddLinCombTrie
    cases hsc0 : khFracIsZero scale
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let step (acc : KhNatTrie KhFrac) (p : ℕ × KhFrac) : KhNatTrie KhFrac :=
        let (m, v) := p
        let cur := (khTrieGet acc m).getD khFracZero
        let nv := khFracAdd cur (khFracMul scale v)
        if khFracIsZero nv then khTrieSet acc m none else khTrieSet acc m (some nv)
      have h_step : ∀ (acc : KhNatTrie KhFrac) (k : ℕ) (v : KhFrac),
          IsWfFracTrie acc → IsWfFrac v →
          IsWfFracTrie (step acc (k, v)) ∧
          ∀ m : ℕ, khFracToRat ((khTrieGet (step acc (k, v)) m).getD khFracZero) =
            khFracToRat ((khTrieGet acc m).getD khFracZero) +
              if Nat.beq k m then khFracToRat scale * khFracToRat v else 0 := by
        intro acc k v ⟨hacc_can, hacc_wf⟩ hv
        let cur := (khTrieGet acc k).getD khFracZero
        have hcur_wf : IsWfFrac cur := by
          dsimp [cur]
          cases hg : khTrieGet acc k with
          | none => exact h_wf_zero
          | some w => exact (hacc_wf k w hg).1
        obtain ⟨hmul_wf, hmul_rat⟩ := h_frac_mul scale v hscale hv
        obtain ⟨hnv_wf, hnv_rat⟩ := h_frac_add cur (khFracMul scale v) hcur_wf hmul_wf
        rw [hmul_rat] at hnv_rat
        let nv := khFracAdd cur (khFracMul scale v)
        change IsWfFracTrie (if khFracIsZero nv then khTrieSet acc k none else khTrieSet acc k (some nv)) ∧
          ∀ m : ℕ, khFracToRat ((khTrieGet (if khFracIsZero nv then khTrieSet acc k none else khTrieSet acc k (some nv)) m).getD khFracZero) =
            khFracToRat ((khTrieGet acc m).getD khFracZero) +
              if Nat.beq k m then khFracToRat scale * khFracToRat v else 0
        cases hnv0 : khFracIsZero nv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨h_trie_set_canon acc k (some nv) hacc_can, ?_⟩, ?_⟩
          · intro k' w hget
            rw [h_trie_get_set] at hget
            by_cases hk' : k' = k
            · rw [if_pos hk', Option.some.injEq] at hget
              subst hget
              exact ⟨hnv_wf, hnv0⟩
            · rw [if_neg hk'] at hget
              exact hacc_wf k' w hget
          · intro m
            rw [h_trie_get_set]
            by_cases hmk : m = k
            · subst hmk
              simp only [↓reduceIte, h_nbeq_refl m, Option.getD_some]
              exact hnv_rat
            · have hkm_f : Nat.beq k m = false := (h_nbeq_f k m).mpr (Ne.symm hmk)
              simp only [if_neg hmk, hkm_f, Bool.false_eq_true, ↓reduceIte, add_zero]
        · simp only [↓reduceIte]
          have hnv_zero : khFracToRat nv = 0 := (h_frac_isZero_iff nv hnv_wf).mp hnv0
          refine ⟨⟨h_trie_set_canon acc k none hacc_can, ?_⟩, ?_⟩
          · intro k' w hget
            rw [h_trie_get_set] at hget
            by_cases hk' : k' = k
            · rw [if_pos hk'] at hget; cases hget
            · rw [if_neg hk'] at hget; exact hacc_wf k' w hget
          · intro m
            rw [h_trie_get_set]
            by_cases hmk : m = k
            · subst hmk
              simp only [↓reduceIte, h_nbeq_refl m, Option.getD_none, h_rat_zero]
              linarith
            · have hkm_f : Nat.beq k m = false := (h_nbeq_f k m).mpr (Ne.symm hmk)
              simp only [if_neg hmk, hkm_f, Bool.false_eq_true, ↓reduceIte, add_zero]
      have h_fold : ∀ (ls : KhCobLinComb) (acc : KhNatTrie KhFrac),
          IsWfFracTrie acc → (∀ p ∈ ls, IsWfFrac p.2) →
          IsWfFracTrie (ls.foldl step acc) ∧
          ∀ m : ℕ, khFracToRat ((khTrieGet (ls.foldl step acc) m).getD khFracZero) =
            khFracToRat ((khTrieGet acc m).getD khFracZero) + khFracToRat scale * evalCobLc ls m := by
        intro ls
        induction ls with
        | nil =>
            intro acc hacc _
            refine ⟨hacc, fun m => ?_⟩
            simp [evalCobLc]
        | cons hd tl ih =>
            rcases hd with ⟨k, v⟩
            intro acc hacc hls
            have hv : IsWfFrac v := hls (k, v) List.mem_cons_self
            have htl : ∀ p ∈ tl, IsWfFrac p.2 := fun p hp => hls p (List.mem_cons_of_mem _ hp)
            obtain ⟨hacc', hval'⟩ := h_step acc k v hacc hv
            obtain ⟨hfin_wf, hfin_val⟩ := ih (step acc (k, v)) hacc' htl
            refine ⟨hfin_wf, fun m => ?_⟩
            simp only [List.foldl_cons]
            rw [hfin_val m, hval' m]
            unfold evalCobLc
            rw [List.filter_cons]
            cases hkm : Nat.beq k m
            · simp only [Bool.false_eq_true, ↓reduceIte]
              ring
            · simp only [↓reduceIte, List.map_cons, List.sum_cons]
              ring
      exact h_fold items t ht hitems
    · simp only [↓reduceIte]
      have hsc_rat : khFracToRat scale = 0 := (h_frac_isZero_iff scale hscale).mp hsc0
      refine ⟨ht, fun m => ?_⟩
      rw [hsc_rat, zero_mul, add_zero]

  have h_addNat_spec : ∀ (t : KhNatTrie KhFrac) (items : List (ℕ × ℕ)) (scale : KhFrac),
      IsWfFracTrie t → IsWfFrac scale →
      IsWfFracTrie (khAddNatItemsTrie t items scale) ∧
      ∀ m : ℕ, khFracToRat ((khTrieGet (khAddNatItemsTrie t items scale) m).getD khFracZero) =
        khFracToRat ((khTrieGet t m).getD khFracZero) +
          khFracToRat scale * (((items.filter (fun p => Nat.beq p.1 m)).map (fun p => (p.2 : ℚ))).sum) := by
    intro t items scale ht hscale
    let items' : KhCobLinComb := items.map (fun p => (p.1, (true, p.2, 1)))
    have h_eq : khAddNatItemsTrie t items scale = khAddLinCombTrie t items' scale := by
      unfold khAddNatItemsTrie khAddLinCombTrie
      cases khFracIsZero scale
      · simp only [Bool.false_eq_true, ↓reduceIte, items', List.foldl_map]
      · rfl
    have h_items'_wf : ∀ q ∈ items', IsWfFrac q.2 := by
      intro q hq
      simp only [items', List.mem_map] at hq
      obtain ⟨p, _, rfl⟩ := hq
      exact le_rfl
    have h_eval_eq : ∀ m : ℕ, evalCobLc items' m =
        (((items.filter (fun p => Nat.beq p.1 m)).map (fun p => (p.2 : ℚ))).sum) := by
      intro m
      unfold evalCobLc
      simp only [items', List.filter_map]
      have h_pred : ((fun p : ℕ × KhFrac => Nat.beq p.1 m) ∘ (fun p : ℕ × ℕ => (p.1, (true, p.2, 1)))) =
          (fun p : ℕ × ℕ => Nat.beq p.1 m) := rfl
      rw [h_pred, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      exact h_rat_wt p.2
    rw [h_eq]
    obtain ⟨hwf', hval'⟩ := h_addLc_spec t items' scale ht h_items'_wf hscale
    exact ⟨hwf', fun m => by rw [hval' m, h_eval_eq m]⟩

  
  
  
  have h_uf_spec : UfForestSpec := by
    have h_uf_root : ∀ (par : List ℕ) (r k : ℕ), par.getD r r = r → khUfFindAux par k r = r := by
      intro par r k hroot
      cases k with
      | zero => rfl
      | succ k =>
          unfold khUfFindAux
          dsimp only
          rw [hroot, h_nbeq_refl r]
          rfl

    have h_uf_add : ∀ (par : List ℕ) (a b x : ℕ),
        khUfFindAux par (a + b) x = khUfFindAux par b (khUfFindAux par a x) := by
      intro par a b
      induction a with
      | zero => intro x; simp [khUfFindAux]
      | succ a ih =>
          intro x
          have h_add : a + 1 + b = (a + b) + 1 := by omega
          rw [h_add]
          simp only [khUfFindAux]
          cases hpx : Nat.beq (par.getD x x) x
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih (par.getD x x)
          · simp only [↓reduceIte]
            have hroot : par.getD x x = x := (h_nbeq_t _ _).mp hpx
            exact (h_uf_root par x b hroot).symm

    have h_uf_ge : ∀ (par : List ℕ) (d m x r : ℕ),
        khUfFindAux par d x = r → par.getD r r = r → d ≤ m → khUfFindAux par m x = r := by
      intro par d m x r hd hroot hle
      have hm : m = d + (m - d) := (Nat.add_sub_of_le hle).symm
      rw [hm, h_uf_add, hd, h_uf_root par r (m - d) hroot]

    have h_getD_set : ∀ (l : List ℕ) (i v z defVal : ℕ), i < l.length →
        (l.set i v).getD z defVal = if z = i then v else l.getD z defVal := by
      intro l
      induction l with
      | nil => intro i _ _ _ hi; simp at hi
      | cons a as ih =>
          intro i v z defVal hi
          cases i with
          | zero =>
              cases z <;> rfl
          | succ i =>
              simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
              cases z with
              | zero => rfl
              | succ z =>
                  change (as.set i v).getD z defVal = if z + 1 = i + 1 then v else as.getD z defVal
                  rw [ih i v z defVal hi]
                  by_cases hzi : z = i
                  · subst hzi; simp
                  · have hzi' : z + 1 ≠ i + 1 := by omega
                    rw [if_neg hzi, if_neg hzi']

    have h_uf_set_keep : ∀ (par : List ℕ) (rx ry r d z : ℕ),
        rx < par.length → ry < par.length → rx ≠ ry →
        par.getD rx rx = rx → par.getD r r = r → r ≠ rx →
        khUfFindAux par d z = r → khUfFindAux (par.set rx ry) d z = r := by
      intro par rx ry r d
      induction d with
      | zero => intro z _ _ _ _ _ _ hz; exact hz
      | succ d ih =>
          intro z hrx hry hne hroot_rx hroot_r hr_ne hz
          simp only [khUfFindAux] at hz ⊢
          cases hpx : Nat.beq (par.getD z z) z
          · simp only [hpx, Bool.false_eq_true, ↓reduceIte] at hz
            have hz_ne_rx : z ≠ rx := by
              intro heq; subst heq
              rw [hroot_rx, h_nbeq_refl z] at hpx; cases hpx
            rw [h_getD_set par rx ry z z hrx, if_neg hz_ne_rx, hpx]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih (par.getD z z) hrx hry hne hroot_rx hroot_r hr_ne hz
          · simp only [hpx, ↓reduceIte] at hz
            subst hz
            rw [h_getD_set par rx ry z z hrx, if_neg hr_ne, hpx]
            simp only [↓reduceIte]

    have h_uf_set_redir : ∀ (par : List ℕ) (rx ry d z : ℕ),
        rx < par.length → ry < par.length → rx ≠ ry →
        par.getD rx rx = rx → par.getD ry ry = ry →
        khUfFindAux par d z = rx → khUfFindAux (par.set rx ry) (d + 1) z = ry := by
      intro par rx ry d
      induction d with
      | zero =>
          intro z hrx _ hne _ _ hz
          change z = rx at hz
          subst z
          unfold khUfFindAux
          dsimp only
          rw [h_getD_set par rx ry rx rx hrx, if_pos rfl, (h_nbeq_f ry rx).mpr (Ne.symm hne)]
          rfl
      | succ d ih =>
          intro z hrx hry hne hroot_rx hroot_ry hz
          simp only [khUfFindAux] at hz
          cases hpx : Nat.beq (par.getD z z) z
          · simp only [hpx, Bool.false_eq_true, ↓reduceIte] at hz
            have hz_ne_rx : z ≠ rx := by
              intro heq; subst heq
              rw [hroot_rx, h_nbeq_refl z] at hpx; cases hpx
            change (let px := (par.set rx ry).getD z z;
              if Nat.beq px z then z else khUfFindAux (par.set rx ry) (d + 1) px) = ry
            rw [h_getD_set par rx ry z z hrx, if_neg hz_ne_rx]
            simp only [hpx, Bool.false_eq_true, ↓reduceIte]
            exact ih (par.getD z z) hrx hry hne hroot_rx hroot_ry hz
          · simp only [hpx, ↓reduceIte] at hz
            subst hz
            have hroot'_ry : (par.set z ry).getD ry ry = ry := by
              rw [h_getD_set par z ry ry ry hrx, if_neg (Ne.symm hne)]
              exact hroot_ry
            change (let px := (par.set z ry).getD z z;
              if Nat.beq px z then z else khUfFindAux (par.set z ry) (d + 1) px) = ry
            rw [h_getD_set par z ry z z hrx, if_pos rfl]
            simp only [(h_nbeq_f ry z).mpr (Ne.symm hne), Bool.false_eq_true, ↓reduceIte]
            exact h_uf_root (par.set z ry) ry (d + 1) hroot'_ry

    have h_disj_filter_len : ∀ (xs : List ℕ) (P Q R : ℕ → Bool),
        (∀ z ∈ xs, (P z = true → R z = true) ∧ (Q z = true → R z = true) ∧ ¬(P z = true ∧ Q z = true)) →
        (xs.filter P).length + (xs.filter Q).length ≤ (xs.filter R).length := by
      intro xs P Q R
      induction xs with
      | nil => intro _; simp
      | cons a as ih =>
          intro hall
          obtain ⟨hPR, hQR, hPQ⟩ := hall a List.mem_cons_self
          have h_rest := ih (fun z hz => hall z (List.mem_cons_of_mem a hz))
          simp only [List.filter_cons]
          cases hP : P a <;> cases hQ : Q a <;> cases hR : R a
          · simp; omega
          · simp; omega
          · exfalso; exact absurd (hQR hQ) (by simp [hR])
          · simp; omega
          · exfalso; exact absurd (hPR hP) (by simp [hR])
          · simp; omega
          · exfalso; exact hPQ ⟨hP, hQ⟩
          · exfalso; exact hPQ ⟨hP, hQ⟩

    intro n pairs h_pairs
    dsimp only
    let ufFold (ps : List (ℕ × ℕ)) : List ℕ :=
      ps.foldl (fun p e => khUfUnion p e.1 e.2) (List.range n)
    have h_state : ∀ ps : List (ℕ × ℕ),
        (∀ p ∈ ps, p.1 < n ∧ p.2 < n) →
        (ufFold ps).length = n ∧
        ∃ (rep depth : ℕ → ℕ),
          (∀ x < n, rep x < n ∧ (ufFold ps).getD (rep x) (rep x) = rep x) ∧
          (∀ x < n, khUfFindAux (ufFold ps) (depth x) x = rep x) ∧
          (∀ x < n, depth x < ((List.range n).filter (fun z => Nat.beq (rep z) (rep x))).length) ∧
          (∀ x < n, ∀ y < n, rep x = rep y ↔ Relation.EqvGen (fun a b => (a, b) ∈ ps) x y) := by
      intro ps
      induction ps using List.reverseRecOn with
      | nil =>
          intro _
          have h_emp_eqv : ∀ u v : ℕ,
              Relation.EqvGen (fun a b => (a, b) ∈ ([] : List (ℕ × ℕ))) u v → u = v := by
            intro u v h
            induction h with
            | rel a b hab => cases hab
            | refl a => rfl
            | symm a b _ ih_s => exact ih_s.symm
            | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
          refine ⟨List.length_range, id, fun _ => 0, ?_, ?_, ?_, ?_⟩
          · intro x hx
            refine ⟨hx, ?_⟩
            change (List.range n).getD x x = x
            rw [List.getD_eq_getElem?_getD, List.getElem?_range hx]
            rfl
          · intro x _; rfl
          · intro x hx
            apply List.length_pos_of_mem
            rw [List.mem_filter, List.mem_range]
            exact ⟨hx, h_nbeq_refl x⟩
          · intro x _ y _
            exact ⟨by rintro rfl; exact Relation.EqvGen.refl x, h_emp_eqv x y⟩
      | append_singleton ps e ih =>
          rcases e with ⟨x0, y0⟩
          intro h_all
          have h_ps : ∀ p ∈ ps, p.1 < n ∧ p.2 < n :=
            fun p hp => h_all p (List.mem_append_left _ hp)
          obtain ⟨hx0, hy0⟩ := h_all (x0, y0) (by simp)
          let par := ufFold ps
          obtain ⟨hlen, rep, depth, hrep_root, hfind_d, hdepth_lt, heqv⟩ := ih h_ps
          have hfind_n : ∀ x < n, khUfFindAux par n x = rep x := by
            intro x hx
            have hd_lt_n : depth x < n :=
              lt_of_lt_of_le (hdepth_lt x hx)
                (le_trans (List.length_filter_le _ _) (le_of_eq List.length_range))
            exact h_uf_ge par (depth x) n x (rep x) (hfind_d x hx) (hrep_root x hx).2 (by omega)
          have h_eqv_mono : ∀ u v : ℕ,
              Relation.EqvGen (fun a b => (a, b) ∈ ps) u v →
              Relation.EqvGen (fun a b => (a, b) ∈ ps ++ [(x0, y0)]) u v := by
            intro u v h
            induction h with
            | rel a b hab => exact Relation.EqvGen.rel a b (List.mem_append_left _ hab)
            | refl a => exact Relation.EqvGen.refl a
            | symm a b _ ih_s => exact Relation.EqvGen.symm _ _ ih_s
            | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
          let rx := rep x0
          let ry := rep y0
          have h_step_eq : ufFold (ps ++ [(x0, y0)]) =
              if Nat.beq rx ry then par else par.set rx ry := by
            dsimp only [ufFold]
            rw [List.foldl_append]
            change khUfUnion par x0 y0 = _
            unfold khUfUnion
            dsimp only
            rw [hlen, hfind_n x0 hx0, hfind_n y0 hy0]
          rw [h_step_eq]
          obtain ⟨hrx_lt, hrx_root⟩ := hrep_root x0 hx0
          obtain ⟨hry_lt, hry_root⟩ := hrep_root y0 hy0
          have hrep_ry : rep ry = ry := by
            rw [← hfind_d ry hry_lt, h_uf_root par ry (depth ry) hry_root]
          cases hrxy : Nat.beq rx ry
          · have hne : rx ≠ ry := (h_nbeq_f rx ry).mp hrxy
            simp only [Bool.false_eq_true, ↓reduceIte]
            let par' := par.set rx ry
            let rep' : ℕ → ℕ := fun z => if rep z = rx then ry else rep z
            let depth' : ℕ → ℕ := fun z => if rep z = rx then depth z + 1 else depth z
            have hpar'_len : par'.length = n := by rw [List.length_set, hlen]
            refine ⟨hpar'_len, rep', depth', ?_, ?_, ?_, ?_⟩
            · intro x hx
              dsimp [rep', par']
              split_ifs with hrx_x
              · refine ⟨hry_lt, ?_⟩
                rw [h_getD_set par rx ry ry ry (hlen ▸ hrx_lt), if_neg (Ne.symm hne)]
                exact hry_root
              · obtain ⟨hx_lt, hx_root⟩ := hrep_root x hx
                refine ⟨hx_lt, ?_⟩
                rw [h_getD_set par rx ry (rep x) (rep x) (hlen ▸ hrx_lt), if_neg hrx_x]
                exact hx_root
            · intro x hx
              dsimp [rep', depth', par']
              split_ifs with hrx_x
              · exact h_uf_set_redir par rx ry (depth x) x
                  (hlen ▸ hrx_lt) (hlen ▸ hry_lt) hne hrx_root hry_root
                  (hrx_x ▸ hfind_d x hx)
              · exact h_uf_set_keep par rx ry (rep x) (depth x) x
                  (hlen ▸ hrx_lt) (hlen ▸ hry_lt) hne hrx_root (hrep_root x hx).2 hrx_x
                  (hfind_d x hx)
            · intro x hx
              let P : ℕ → Bool := fun z => Nat.beq (rep z) rx
              let Q : ℕ → Bool := fun z => Nat.beq (rep z) ry
              let R : ℕ → Bool := fun z => Nat.beq (rep' z) ry
              have h_disj := h_disj_filter_len (List.range n) P Q R (by
                intro z _
                refine ⟨?_, ?_, ?_⟩
                · intro hPz
                  have hz : rep z = rx := (h_nbeq_t _ _).mp hPz
                  dsimp [R, rep']
                  rw [if_pos hz]
                  exact h_nbeq_refl ry
                · intro hQz
                  have hz : rep z = ry := (h_nbeq_t _ _).mp hQz
                  dsimp [R, rep']
                  rw [if_neg (hz ▸ Ne.symm hne), hz]
                  exact h_nbeq_refl ry
                · rintro ⟨hPz, hQz⟩
                  exact hne (((h_nbeq_t _ _).mp hPz).symm.trans ((h_nbeq_t _ _).mp hQz)))
              have hQ_pos : 1 ≤ ((List.range n).filter Q).length := by
                apply List.length_pos_of_mem
                rw [List.mem_filter, List.mem_range]
                exact ⟨hry_lt, (h_nbeq_t _ _).mpr hrep_ry⟩
              dsimp [rep', depth']
              split_ifs with hrx_x
              · have hd_P : depth x < ((List.range n).filter P).length := by
                  simpa [P, hrx_x] using hdepth_lt x hx
                change depth x + 1 < ((List.range n).filter R).length
                omega
              · by_cases hry_x : rep x = ry
                · have hd_Q : depth x < ((List.range n).filter Q).length := by
                    simpa [Q, hry_x] using hdepth_lt x hx
                  change depth x < ((List.range n).filter (fun z => Nat.beq (rep' z) (rep x))).length
                  rw [hry_x]
                  change depth x < ((List.range n).filter R).length
                  omega
                · have h_filt_eq : (List.range n).filter (fun z => Nat.beq (rep' z) (rep x)) =
                      (List.range n).filter (fun z => Nat.beq (rep z) (rep x)) := by
                    apply List.filter_congr
                    intro z _
                    dsimp [rep']
                    split_ifs with hz_rx
                    · rw [(h_nbeq_f ry (rep x)).mpr (Ne.symm hry_x),
                          (h_nbeq_f (rep z) (rep x)).mpr (hz_rx ▸ Ne.symm hrx_x)]
                    · rfl
                  rw [h_filt_eq]
                  exact hdepth_lt x hx
            · intro x hx y hy
              have h_edge : Relation.EqvGen (fun a b => (a, b) ∈ ps ++ [(x0, y0)]) x0 y0 :=
                Relation.EqvGen.rel x0 y0 (by simp)
              constructor
              · intro hrep_eq
                dsimp [rep'] at hrep_eq
                by_cases h1 : rep x = rx <;> by_cases h2 : rep y = rx
                · exact h_eqv_mono x y ((heqv x hx y hy).mp (h1.trans h2.symm))
                · rw [if_pos h1, if_neg h2] at hrep_eq
                  have hx_x0 := h_eqv_mono x x0 ((heqv x hx x0 hx0).mp h1)
                  have hy0_y := h_eqv_mono y0 y ((heqv y0 hy0 y hy).mp hrep_eq)
                  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hx_x0 h_edge) hy0_y
                · rw [if_neg h1, if_pos h2] at hrep_eq
                  have hx_y0 := h_eqv_mono x y0 ((heqv x hx y0 hy0).mp hrep_eq)
                  have hx0_y := h_eqv_mono x0 y ((heqv x0 hx0 y hy).mp h2.symm)
                  exact Relation.EqvGen.trans _ _ _
                    (Relation.EqvGen.trans _ _ _ hx_y0 (Relation.EqvGen.symm _ _ h_edge)) hx0_y
                · rw [if_neg h1, if_neg h2] at hrep_eq
                  exact h_eqv_mono x y ((heqv x hx y hy).mp hrep_eq)
              · intro heqv'
                let EqRel (a b : ℕ) : Prop := a = b ∨ (a < n ∧ b < n ∧ rep' a = rep' b)
                have h_rel : ∀ a b : ℕ,
                    Relation.EqvGen (fun u v => (u, v) ∈ ps ++ [(x0, y0)]) a b → EqRel a b := by
                  intro a b h
                  induction h with
                  | rel a b hab =>
                      rcases List.mem_append.mp hab with h_in | h_end
                      · obtain ⟨ha, hb⟩ := h_ps (a, b) h_in
                        have hab_rep : rep a = rep b :=
                          (heqv a ha b hb).mpr (Relation.EqvGen.rel a b h_in)
                        refine Or.inr ⟨ha, hb, ?_⟩
                        dsimp [rep']
                        rw [hab_rep]
                      · simp only [List.mem_singleton, Prod.mk.injEq] at h_end
                        rcases h_end with ⟨rfl, rfl⟩
                        refine Or.inr ⟨hx0, hy0, ?_⟩
                        dsimp [rep']
                        rw [if_pos rfl, if_neg (Ne.symm hne)]
                  | refl a => exact Or.inl rfl
                  | symm a b _ ih_s =>
                      rcases ih_s with rfl | ⟨ha, hb, heq⟩
                      · exact Or.inl rfl
                      · exact Or.inr ⟨hb, ha, heq.symm⟩
                  | trans a b c _ _ ih1 ih2 =>
                      rcases ih1 with rfl | ⟨ha, hb, h1⟩
                      · exact ih2
                      · rcases ih2 with rfl | ⟨_, hc, h2⟩
                        · exact Or.inr ⟨ha, hb, h1⟩
                        · exact Or.inr ⟨ha, hc, h1.trans h2⟩
                rcases h_rel x y heqv' with rfl | ⟨_, _, heq⟩
                · rfl
                · exact heq
          · have heq_r : rx = ry := (h_nbeq_t rx ry).mp hrxy
            simp only [↓reduceIte]
            have hx0_y0 : Relation.EqvGen (fun a b => (a, b) ∈ ps) x0 y0 :=
              (heqv x0 hx0 y0 hy0).mp heq_r
            refine ⟨hlen, rep, depth, hrep_root, hfind_d, hdepth_lt, ?_⟩
            intro x hx y hy
            rw [heqv x hx y hy]
            constructor
            · exact h_eqv_mono x y
            · intro h
              clear hx hy
              induction h with
              | rel a b hab =>
                  rcases List.mem_append.mp hab with h_in | h_end
                  · exact Relation.EqvGen.rel a b h_in
                  · simp only [List.mem_singleton, Prod.mk.injEq] at h_end
                    rcases h_end with ⟨rfl, rfl⟩
                    exact hx0_y0
              | refl a => exact Relation.EqvGen.refl a
              | symm a b _ ih_s => exact Relation.EqvGen.symm _ _ ih_s
              | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

    obtain ⟨_, rep, depth, hrep_root, hfind_d, hdepth_lt, heqv⟩ := h_state pairs h_pairs
    have hfind_n : ∀ x < n, khUfFindAux (ufFold pairs) n x = rep x := by
      intro x hx
      have hd_lt_n : depth x < n :=
        lt_of_lt_of_le (hdepth_lt x hx)
          (le_trans (List.length_filter_le _ _) (le_of_eq List.length_range))
      exact h_uf_ge (ufFold pairs) (depth x) n x (rep x) (hfind_d x hx) (hrep_root x hx).2 (by omega)
    intro x hx
    change khUfFindAux (ufFold pairs) n x < n ∧
      khUfFindAux (ufFold pairs) n (khUfFindAux (ufFold pairs) n x) = khUfFindAux (ufFold pairs) n x ∧
      ∀ y < n, (khUfFindAux (ufFold pairs) n x = khUfFindAux (ufFold pairs) n y ↔
        Relation.EqvGen (fun a b => (a, b) ∈ pairs) x y)
    rw [hfind_n x hx]
    refine ⟨(hrep_root x hx).1, h_uf_root (ufFold pairs) (rep x) n (hrep_root x hx).2, ?_⟩
    intro y hy
    rw [hfind_n y hy]
    exact heqv x hx y hy

  refine ⟨?_, h_uf_spec⟩
  exact ⟨trivial, h_trie_set_canon, h_canon2_empty, h_canon2_set,
    h_trie_get_set, h_trie_get2_set2, h_trie_get4_set4, h_trie_get5_set5,
    h_empty_get_none, h_canon_isEmpty_iff, h_trie_toList_spec,
    h_enc_inj, h_int_le, h_int_eq, h_int_nonneg, h_int_even,
    h_pop_eq_zero, h_pop_range,
    h_wf_zero, h_wf_one, h_wf_negOne, h_wf_wt, h_wf_norm,
    h_frac_isZero_iff, h_rat_zero, h_rat_one, h_rat_negOne, h_rat_wt,
    h_frac_add, h_frac_mul, h_frac_neg, h_frac_inv,
    h_eval_toList, h_addLc_spec, h_addNat_spec⟩

