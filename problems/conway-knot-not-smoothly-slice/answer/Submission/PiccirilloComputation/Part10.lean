import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cpuc_ust_orbit_and_matching_spec : ∀ (crs : PlanarDiagram) (cs : List Bool),
      IsSubCheckerboard crs cs → CpucUstOrbitSpec crs cs :=
by
  intro crs cs hSub
  let m := crs.length
  let B := subFrontier crs
  let col := subFrontierCol crs cs
  let arcs := diagramAllArcsFlat crs

  have h_ble_t : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
  have h_ble_f : ∀ a b : ℕ, Nat.ble a b = false ↔ b < a := by
    intro a b
    rw [Bool.eq_false_iff, Ne, h_ble_t]
    omega
  have h_beq_t : ∀ a b : ℕ, Nat.beq a b = true ↔ a = b := fun _ _ => of_eq Nat.beq_eq
  have h_beq_f : ∀ a b : ℕ, Nat.beq a b = false ↔ a ≠ b := by
    intro a b
    rw [Bool.eq_false_iff, Ne, h_beq_t]
  have h_blt_t : ∀ a b : ℕ, Nat.blt a b = true ↔ a < b := by
    intro a b
    unfold Nat.blt
    rw [h_ble_t]
    omega

  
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

  have h_ins_sorted : ∀ (x : ℕ) (ys : List ℕ),
      List.Pairwise (· ≤ ·) ys → List.Pairwise (· ≤ ·) (insertSortedNat x ys) := by
    intro x ys hpw
    induction ys with
    | nil => simp [insertSortedNat]
    | cons y ys ih =>
        rw [List.pairwise_cons] at hpw
        unfold insertSortedNat
        cases hxy : Nat.ble x y
        · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
          refine ⟨fun z hz => ?_, ih hpw.2⟩
          have hz' := (h_ins_perm x ys).subset hz
          rcases List.mem_cons.mp hz' with hzx | hzy
          · have := (h_ble_f x y).mp hxy; omega
          · exact hpw.1 z hzy
        · simp only [↓reduceIte]
          rw [List.pairwise_cons]
          have hle : x ≤ y := (h_ble_t x y).mp hxy
          refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hpw⟩
          rcases List.mem_cons.mp hz with rfl | hzy
          · exact hle
          · exact le_trans hle (hpw.1 z hzy)

  have h_sort_sorted : ∀ xs : List ℕ, List.Pairwise (· ≤ ·) (sortNatList xs) := by
    intro xs
    induction xs with
    | nil => simp [sortNatList]
    | cons x xs ih => exact h_ins_sorted x (sortNatList xs) ih

  have h_le_nodup_lt : ∀ ys : List ℕ,
      List.Pairwise (· ≤ ·) ys → ys.Nodup → List.Pairwise (· < ·) ys := by
    intro ys
    induction ys with
    | nil => intros; simp
    | cons y ys ih =>
        intro hpw hnd
        rw [List.pairwise_cons] at hpw ⊢
        rw [List.nodup_cons] at hnd
        refine ⟨fun z hz => ?_, ih hpw.2 hnd.2⟩
        have hle := hpw.1 z hz
        have hne : y ≠ z := fun h => hnd.1 (h ▸ hz)
        omega

  have h_dedup_spec : ∀ ys : List ℕ, List.Pairwise (· ≤ ·) ys →
      List.Pairwise (· < ·) (khDedupSortedNat ys) ∧
      ∀ a : ℕ, (a ∈ khDedupSortedNat ys ↔ a ∈ ys) := by
    intro ys
    induction ys with
    | nil =>
        intro _
        simp [khDedupSortedNat]
    | cons x rest ih =>
        intro hpw
        cases rest with
        | nil => simp [khDedupSortedNat]
        | cons y tl =>
            rw [List.pairwise_cons] at hpw
            obtain ⟨ih_lt, ih_mem⟩ := ih hpw.2
            have hxy_le : x ≤ y := hpw.1 y List.mem_cons_self
            unfold khDedupSortedNat
            cases hbeq : Nat.beq x y
            · have hne : x ≠ y := (h_beq_f x y).mp hbeq
              have hlt : x < y := by omega
              simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
              refine ⟨⟨fun z hz => ?_, ih_lt⟩, fun a => by simp only [List.mem_cons, ih_mem]⟩
              rw [ih_mem, List.mem_cons] at hz
              rcases hz with rfl | hztl
              · exact hlt
              · have hyz : y ≤ z := (List.pairwise_cons.mp hpw.2).1 z hztl
                omega
            · have heq : x = y := (h_beq_t x y).mp hbeq
              subst heq
              simp only [↓reduceIte]
              refine ⟨ih_lt, fun a => ?_⟩
              rw [ih_mem]
              simp only [List.mem_cons]
              exact ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => Or.inl h1) id⟩

  have h_strict_eq : ∀ (l₁ l₂ : List ℕ),
      List.Pairwise (· < ·) l₁ → List.Pairwise (· < ·) l₂ →
      (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ _ _ hmem
        cases l₂ with
        | nil => rfl
        | cons b bs => cases (hmem b).mpr List.mem_cons_self
    | cons a as ih =>
        intro l₂ hpw1 hpw2 hmem
        cases l₂ with
        | nil => cases (hmem a).mp List.mem_cons_self
        | cons b bs =>
            rw [List.pairwise_cons] at hpw1 hpw2
            have hab : a = b := by
              have ha : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
              have hb : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
              rcases List.mem_cons.mp ha with rfl | habs
              · rfl
              · rcases List.mem_cons.mp hb with rfl | hbas
                · rfl
                · have h1 := hpw2.1 a habs
                  have h2 := hpw1.1 b hbas
                  omega
            subst hab
            congr 1
            apply ih bs hpw1.2 hpw2.2
            intro x
            constructor
            · intro hx
              have hxa : a < x := hpw1.1 x hx
              rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hxbs
              · omega
              · exact hxbs
            · intro hx
              have hxa : a < x := hpw2.1 x hx
              rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hxas
              · omega
              · exact hxas

  have h_B_spec : List.Pairwise (· < ·) B ∧ ∀ a : ℕ, (a ∈ B ↔ arcs.count a = 1) := by
    dsimp only [B, arcs]
    unfold subFrontier
    have h_dd := h_dedup_spec (sortNatList (diagramAllArcsFlat crs))
      (h_sort_sorted (diagramAllArcsFlat crs))
    refine ⟨h_dd.1.filter _, fun a => ?_⟩
    rw [List.mem_filter, h_dd.2, (h_sort_perm (diagramAllArcsFlat crs)).mem_iff]
    constructor
    · rintro ⟨_, hbeq⟩
      exact (h_beq_t _ _).mp hbeq
    · intro hcnt
      refine ⟨List.count_pos_iff.mp (by omega), ?_⟩
      rw [hcnt]
      rfl

  have hPwB : List.Pairwise (· < ·) B := h_B_spec.1
  have hC3 : ∀ a : ℕ, a ∈ B ↔ arcs.count a = 1 := h_B_spec.2
  have hNodupB : B.Nodup := List.nodup_iff_pairwise_ne.mpr (hPwB.imp (by omega))

  
  have hC1_gen : ∀ ds : PlanarDiagram, (diagramAllArcsFlat ds).length = 4 * ds.length := by
    intro ds
    induction ds with
    | nil => rfl
    | cons c ds ih =>
        simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append,
          List.length_cons, List.length_nil] at ih ⊢
        omega
  have hC1 : arcs.length = 4 * m := hC1_gen crs

  have h_range_add4 : ∀ n : ℕ, List.range (n + 4) = [0, 1, 2, 3] ++ (List.range n).map (· + 4) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        have h1 : n + 1 + 4 = (n + 4) + 1 := by omega
        rw [h1, List.range_succ, ih, List.range_succ, List.map_append, List.map_singleton,
          List.append_assoc]

  have h_count_arcs : ∀ (ds : PlanarDiagram) (cs_in : List Bool),
      cs_in.length = ds.length →
      ∀ a : ℕ, (diagramAllArcsFlat ds).count a =
        (khColoredPortArcs ds cs_in true).count a + (khColoredPortArcs ds cs_in false).count a := by
    intro ds
    induction ds with
    | nil =>
        intro cs_in _ a
        simp [diagramAllArcsFlat, khColoredPortArcs]
    | cons c ds ih =>
        intro cs_in hlen a
        cases cs_in with
        | nil => simp at hlen
        | cons s ss =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have ih_a := ih ss hlen a
            cases s
            · change ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat ds).count a =
                ([c.2.1, c.2.2.2.1] ++ khColoredPortArcs ds ss true).count a +
                ([c.1, c.2.2.1] ++ khColoredPortArcs ds ss false).count a
              simp only [List.count_append, List.count_cons, List.count_nil]
              omega
            · change ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat ds).count a =
                ([c.1, c.2.2.1] ++ khColoredPortArcs ds ss true).count a +
                ([c.2.1, c.2.2.2.1] ++ khColoredPortArcs ds ss false).count a
              simp only [List.count_append, List.count_cons, List.count_nil]
              omega

  have h_port_filter : ∀ (ds : PlanarDiagram) (cs_in : List Bool),
      cs_in.length = ds.length →
      ∀ b : Bool,
        khColoredPortArcs ds cs_in b =
          ((List.range (4 * ds.length)).filter (fun p => khPortColor cs_in p == b)).map
            (fun p => (diagramAllArcsFlat ds).getD p 0) := by
    intro ds
    induction ds with
    | nil =>
        intro cs_in _ b
        simp [khColoredPortArcs]
    | cons c ds ih =>
        intro cs_in hlen b
        cases cs_in with
        | nil => simp at hlen
        | cons s ss =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have h_head :
                (([0, 1, 2, 3] : List ℕ).filter (fun p => khPortColor (s :: ss) p == b)).map
                  (fun p => ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat ds).getD p 0) =
                (if s == b then [c.1, c.2.2.1] else [c.2.1, c.2.2.2.1]) := by
              cases s <;> cases b <;> rfl
            have h_col_shift : ∀ p : ℕ, khPortColor (s :: ss) (p + 4) = khPortColor ss p := by
              intro p
              unfold khPortColor
              have hdiv : (p + 4) / 4 = p / 4 + 1 := by omega
              have hmod : (p + 4) % 2 = p % 2 := by omega
              rw [hdiv, hmod]
              rfl
            have h_getD_shift : ∀ p : ℕ,
                ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat ds).getD (p + 4) 0 =
                  (diagramAllArcsFlat ds).getD p 0 := fun _ => rfl
            have hm4 : 4 * (c :: ds).length = 4 * ds.length + 4 := by
              simp only [List.length_cons]; omega
            change (if s == b then [c.1, c.2.2.1] else [c.2.1, c.2.2.2.1]) ++ khColoredPortArcs ds ss b =
              ((List.range (4 * (c :: ds).length)).filter (fun p => khPortColor (s :: ss) p == b)).map
                (fun p => ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat ds).getD p 0)
            rw [hm4, h_range_add4 (4 * ds.length), List.filter_append, List.map_append,
                h_head, List.filter_map, List.map_map, ih ss hlen b]
            congr 1
            simp only [Function.comp_def, h_col_shift, h_getD_shift]

  obtain ⟨h_cs_len, h_nd_true, h_nd_false⟩ := hSub
  have h_nd_col : ∀ b : Bool, (khColoredPortArcs crs cs b).Nodup := by
    intro b; cases b
    · exact h_nd_false
    · exact h_nd_true

  have hC2 : ∀ a : ℕ, arcs.count a ≤ 2 := by
    intro a
    have hsplit := h_count_arcs crs cs h_cs_len a
    have ht : (khColoredPortArcs crs cs true).count a ≤ 1 := by
      rw [h_nd_true.count]; split_ifs <;> omega
    have hf : (khColoredPortArcs crs cs false).count a ≤ 1 := by
      rw [h_nd_false.count]; split_ifs <;> omega
    dsimp only [arcs]
    omega

  
  let P_col : Bool → List ℕ := fun b =>
    (List.range (4 * m)).filter (fun p => khPortColor cs p == b)
  have h_mem_P_col : ∀ (b : Bool) (p : ℕ),
      p ∈ P_col b ↔ p < 4 * m ∧ khPortColor cs p = b := by
    intro b p
    simp only [P_col, List.mem_filter, List.mem_range, beq_iff_eq]

  have h_mono_inj : ∀ p q : ℕ, p < 4 * m → q < 4 * m →
      khPortColor cs p = khPortColor cs q →
      arcs.getD p 0 = arcs.getD q 0 → p = q := by
    intro p q hp hq hcol harc
    let b := khPortColor cs p
    have hnd_map : ((P_col b).map (fun x => arcs.getD x 0)).Nodup := by
      have hpf := h_port_filter crs cs h_cs_len b
      dsimp only [P_col, arcs, m]
      rw [← hpf]
      exact h_nd_col b
    have hp_in : p ∈ P_col b := (h_mem_P_col b p).mpr ⟨hp, rfl⟩
    have hq_in : q ∈ P_col b := (h_mem_P_col b q).mpr ⟨hq, hcol.symm⟩
    exact (List.nodup_map_iff_inj_on (List.Nodup.filter _ List.nodup_range)).mp hnd_map p hp_in q hq_in harc

  have h_diff_port_flip : ∀ p q : ℕ, p < 4 * m → q < 4 * m → q ≠ p →
      arcs.getD q 0 = arcs.getD p 0 → khPortColor cs q = !khPortColor cs p := by
    intro p q hp hq hne harc
    cases hc1 : khPortColor cs p <;> cases hc2 : khPortColor cs q
    · exfalso; exact hne (h_mono_inj q p hq hp (by rw [hc1, hc2]) harc)
    · rfl
    · rfl
    · exfalso; exact hne (h_mono_inj q p hq hp (by rw [hc1, hc2]) harc)

  have h_diff_port_uniq : ∀ p q q' : ℕ, p < 4 * m → q < 4 * m → q' < 4 * m →
      q ≠ p → q' ≠ p →
      arcs.getD q 0 = arcs.getD p 0 → arcs.getD q' 0 = arcs.getD p 0 → q' = q := by
    intro p q q' hp hq hq' hne hne' harc harc'
    have hc1 := h_diff_port_flip p q hp hq hne harc
    have hc2 := h_diff_port_flip p q' hp hq' hne' harc'
    exact h_mono_inj q' q hq' hq (hc2.trans hc1.symm) (harc'.trans harc.symm)

  
  let predArc : ℕ → ℕ → Bool := fun p0 q => (q != p0) && (arcs.getD q 0 == arcs.getD p0 0)
  have h_predArc_iff : ∀ p0 q : ℕ, predArc p0 q = true ↔ q ≠ p0 ∧ arcs.getD q 0 = arcs.getD p0 0 := by
    intro p0 q
    simp only [predArc, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]

  have h_C467 : ∀ p < 4 * m,
      (sigmaArcFlat crs p < 4 * m ∧
       sigmaArcFlat crs (sigmaArcFlat crs p) = p ∧
       arcs.getD (sigmaArcFlat crs p) 0 = arcs.getD p 0 ∧
       (sigmaArcFlat crs p = p ↔ arcs.getD p 0 ∈ B) ∧
       (∀ q < 4 * m, q ≠ p → arcs.getD q 0 = arcs.getD p 0 → sigmaArcFlat crs p = q)) ∧
      (sigmaArcFlat crs p ≠ p → khPortColor cs (sigmaArcFlat crs p) = !khPortColor cs p) ∧
      (sigmaArcFlat crs p = p → col (arcs.getD p 0) = khPortColor cs p) := by
    intro p hp
    let a := arcs.getD p 0
    let c0 := khPortColor cs p
    have ha_mem_c0 : a ∈ khColoredPortArcs crs cs c0 := by
      rw [h_port_filter crs cs h_cs_len c0]
      exact List.mem_map.mpr ⟨p, (h_mem_P_col c0 p).mpr ⟨hp, rfl⟩, rfl⟩
    have hcnt_c0 : (khColoredPortArcs crs cs c0).count a = 1 := by
      rw [(h_nd_col c0).count]; simp only [ha_mem_c0, ↓reduceIte]
    have hsig_def : ∀ p0 : ℕ, sigmaArcFlat crs p0 =
        match (List.range (4 * m)).find? (predArc p0) with
        | some q => q
        | none => p0 := fun _ => rfl
    cases hfind : (List.range (4 * m)).find? (predArc p) with
    | none =>
        have hsig : sigmaArcFlat crs p = p := by rw [hsig_def p, hfind]
        have h_no_other : ∀ q < 4 * m, q ≠ p → arcs.getD q 0 ≠ a := by
          intro q hq hne harc
          have hnone := List.find?_eq_none.mp hfind q (List.mem_range.mpr hq)
          exact hnone ((h_predArc_iff p q).mpr ⟨hne, harc⟩)
        have ha_not_nc0 : a ∉ khColoredPortArcs crs cs (!c0) := by
          intro hmem
          rw [h_port_filter crs cs h_cs_len (!c0), List.mem_map] at hmem
          obtain ⟨q, hq_in, hq_arc⟩ := hmem
          obtain ⟨hq_lt, hq_col⟩ := (h_mem_P_col (!c0) q).mp hq_in
          have hne : q ≠ p := by
            intro heq
            subst heq
            change c0 = !c0 at hq_col
            cases c0 <;> simp at hq_col
          exact h_no_other q hq_lt hne hq_arc
        have hcnt_nc0 : (khColoredPortArcs crs cs (!c0)).count a = 0 := by
          rw [(h_nd_col (!c0)).count]; simp only [ha_not_nc0, ↓reduceIte]
        have ha_in_B : a ∈ B := by
          rw [hC3]
          have hsp := h_count_arcs crs cs h_cs_len a
          dsimp only [arcs] at hsp ⊢
          cases hc0_val : c0
          · rw [hc0_val] at hcnt_c0 hcnt_nc0
            simp only [Bool.not_false] at hcnt_nc0
            omega
          · rw [hc0_val] at hcnt_c0 hcnt_nc0
            simp only [Bool.not_true] at hcnt_nc0
            omega
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [hsig]; exact hp
        · rw [hsig, hsig]
        · rw [hsig]
        · rw [hsig]; exact ⟨fun _ => ha_in_B, fun _ => rfl⟩
        · intro q hq hne harc; exact absurd harc (h_no_other q hq hne)
        · intro hne; exact absurd hsig hne
        · intro _
          change (khColoredPortArcs crs cs true).contains a = c0
          cases hc0_val : c0
          · rw [hc0_val] at ha_not_nc0
            simp only [Bool.not_false] at ha_not_nc0
            cases hcont : (khColoredPortArcs crs cs true).contains a
            · rfl
            · exact absurd (List.contains_iff_mem.mp hcont) ha_not_nc0
          · rw [hc0_val] at ha_mem_c0
            exact List.contains_iff_mem.mpr ha_mem_c0
    | some q0 =>
        have hsig : sigmaArcFlat crs p = q0 := by rw [hsig_def p, hfind]
        have hq0_lt : q0 < 4 * m := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        obtain ⟨hq0_ne, hq0_arc⟩ := (h_predArc_iff p q0).mp (List.find?_some hfind)
        have hq0_col : khPortColor cs q0 = !c0 := h_diff_port_flip p q0 hp hq0_lt hq0_ne hq0_arc
        have hsig_q0 : sigmaArcFlat crs q0 = p := by
          rw [hsig_def q0]
          cases hfind2 : (List.range (4 * m)).find? (predArc q0) with
          | none =>
              exfalso
              have hnone := List.find?_eq_none.mp hfind2 p (List.mem_range.mpr hp)
              exact hnone ((h_predArc_iff q0 p).mpr ⟨hq0_ne.symm, hq0_arc.symm⟩)
          | some p' =>
              have hp'_lt : p' < 4 * m := List.mem_range.mp (List.mem_of_find?_eq_some hfind2)
              obtain ⟨hp'_ne, hp'_arc⟩ := (h_predArc_iff q0 p').mp (List.find?_some hfind2)
              exact h_diff_port_uniq q0 p p' hq0_lt hp hp'_lt hq0_ne.symm hp'_ne hq0_arc.symm hp'_arc
        have ha_mem_nc0 : a ∈ khColoredPortArcs crs cs (!c0) := by
          rw [h_port_filter crs cs h_cs_len (!c0)]
          exact List.mem_map.mpr ⟨q0, (h_mem_P_col (!c0) q0).mpr ⟨hq0_lt, hq0_col⟩, hq0_arc⟩
        have hcnt_nc0 : (khColoredPortArcs crs cs (!c0)).count a = 1 := by
          rw [(h_nd_col (!c0)).count]; simp only [ha_mem_nc0, ↓reduceIte]
        have ha_not_B : a ∉ B := by
          rw [hC3]
          have hsp := h_count_arcs crs cs h_cs_len a
          dsimp only [arcs] at hsp ⊢
          cases hc0_val : c0
          · rw [hc0_val] at hcnt_c0 hcnt_nc0
            simp only [Bool.not_false] at hcnt_nc0
            omega
          · rw [hc0_val] at hcnt_c0 hcnt_nc0
            simp only [Bool.not_true] at hcnt_nc0
            omega
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [hsig]; exact hq0_lt
        · rw [hsig, hsig_q0]
        · rw [hsig]; exact hq0_arc
        · rw [hsig]; exact ⟨fun h => absurd h hq0_ne, fun h => absurd h ha_not_B⟩
        · intro q hq hne harc
          rw [hsig]
          exact (h_diff_port_uniq p q0 q hp hq0_lt hq hq0_ne hne hq0_arc harc).symm
        · intro _; rw [hsig]; exact hq0_col
        · intro h; rw [hsig] at h; exact absurd h hq0_ne

  have hC4 : ∀ p < 4 * m,
      sigmaArcFlat crs p < 4 * m ∧
      sigmaArcFlat crs (sigmaArcFlat crs p) = p ∧
      arcs.getD (sigmaArcFlat crs p) 0 = arcs.getD p 0 ∧
      (sigmaArcFlat crs p = p ↔ arcs.getD p 0 ∈ B) ∧
      (∀ q < 4 * m, q ≠ p → arcs.getD q 0 = arcs.getD p 0 → sigmaArcFlat crs p = q) :=
    fun p hp => (h_C467 p hp).1
  have hC6 : ∀ p < 4 * m, sigmaArcFlat crs p ≠ p →
      khPortColor cs (sigmaArcFlat crs p) = !khPortColor cs p :=
    fun p hp => (h_C467 p hp).2.1
  have hC7 : ∀ p < 4 * m, sigmaArcFlat crs p = p →
      col (arcs.getD p 0) = khPortColor cs p :=
    fun p hp => (h_C467 p hp).2.2

  have h_mem_exists_getD : ∀ (xs : List ℕ) (a : ℕ), a ∈ xs → ∃ i < xs.length, xs.getD i 0 = a := by
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons x xs ih =>
        intro a h
        rcases List.mem_cons.mp h with rfl | hmem
        · exact ⟨0, by simp, rfl⟩
        · obtain ⟨i, hi, hget⟩ := ih a hmem
          exact ⟨i + 1, by simp; omega, hget⟩

  have hC5 : ∀ a ∈ B,
      cpucSubPortOfArc crs a < 4 * m ∧
      arcs.getD (cpucSubPortOfArc crs a) 0 = a ∧
      ∀ p < 4 * m, arcs.getD p 0 = a → p = cpucSubPortOfArc crs a := by
    intro a ha
    have hcnt1 : arcs.count a = 1 := (hC3 a).mp ha
    have ha_mem : a ∈ arcs := List.count_pos_iff.mp (by omega)
    obtain ⟨p0, hp0_len, hp0_arc⟩ := h_mem_exists_getD arcs a ha_mem
    rw [hC1] at hp0_len
    have hp0_fix : sigmaArcFlat crs p0 = p0 := by
      have hc4 := (hC4 p0 hp0_len).2.2.2.1
      rw [hp0_arc] at hc4
      exact hc4.mpr ha
    have hp0_uniq : ∀ p < 4 * m, arcs.getD p 0 = a → p = p0 := by
      intro p hp harc
      by_contra hne
      have hpartner := (hC4 p0 hp0_len).2.2.2.2 p hp hne (harc.trans hp0_arc.symm)
      rw [hp0_fix] at hpartner
      exact hne hpartner.symm
    have hport_eq : cpucSubPortOfArc crs a = p0 := by
      unfold cpucSubPortOfArc
      change (((List.range (4 * m)).find? (fun p => Nat.beq (arcs.getD p 0) a)).getD 0) = p0
      cases hfind : (List.range (4 * m)).find? (fun p => Nat.beq (arcs.getD p 0) a) with
      | none =>
          exfalso
          have hnone := List.find?_eq_none.mp hfind p0 (List.mem_range.mpr hp0_len)
          exact hnone ((h_beq_t _ _).mpr hp0_arc)
      | some q =>
          have hq_lt : q < 4 * m := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hq_raw := List.find?_some hfind
          have hq_arc : arcs.getD q 0 = a := (h_beq_t _ _).mp hq_raw
          exact hp0_uniq q hq_lt hq_arc
    rw [hport_eq]
    exact ⟨hp0_len, hp0_arc, hp0_uniq⟩

  
  have h_dedupNat : ∀ xs : List ℕ,
      (dedupNat xs).Nodup ∧ ∀ x : ℕ, (x ∈ dedupNat xs ↔ x ∈ xs) := by
    intro xs
    induction xs with
    | nil => exact ⟨List.nodup_nil, fun _ => Iff.rfl⟩
    | cons y ys ih =>
        unfold dedupNat
        dsimp only
        cases hcont : (dedupNat ys).contains y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hy_not : y ∉ dedupNat ys := fun hm => by
            rw [List.contains_iff_mem.mpr hm] at hcont; cases hcont
          refine ⟨List.nodup_cons.mpr ⟨hy_not, ih.1⟩, fun x => ?_⟩
          simp only [List.mem_cons, ih.2]
        · simp only [↓reduceIte]
          have hy_in : y ∈ ys := ih.2 _ |>.mp (List.contains_iff_mem.mp hcont)
          refine ⟨ih.1, fun x => ?_⟩
          rw [ih.2, List.mem_cons]
          exact ⟨fun h => Or.inr h, fun h => h.elim (fun hxy => hxy ▸ hy_in) id⟩

  have h_sigmaRes : ∀ (v : List Bool) (p : ℕ), p < 4 * m →
      sigmaResFlat v p < 4 * m ∧
      sigmaResFlat v p ≠ p ∧
      sigmaResFlat v (sigmaResFlat v p) = p ∧
      khPortColor cs (sigmaResFlat v p) = !khPortColor cs p := by
    intro v p hp
    have hr : p / 4 < m := by omega
    have hj_cases : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    rcases hj_cases with hj | hj | hj | hj <;> cases hvr : v.getD (p / 4) false
    · have hsr : sigmaResFlat v p = 4 * (p / 4) + 1 := by
        unfold sigmaResFlat; dsimp only; rw [hj, hvr]; rfl
      have hsr2 : sigmaResFlat v (4 * (p / 4) + 1) = p := by
        unfold sigmaResFlat; dsimp only
        have hd : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 1) % 4 = 1 := by omega
        rw [hd, hm, hvr]
        change 4 * (p / 4) + 0 = p; omega
      rw [hsr]
      refine ⟨by omega, by omega, hsr2, ?_⟩
      unfold khPortColor
      have hd1 : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
      have hm1 : (4 * (p / 4) + 1) % 2 = 1 := by omega
      have hm0 : p % 2 = 0 := by omega
      rw [hd1, hm1, hm0]
      cases cs.getD (p / 4) false <;> rfl
    · have hsr : sigmaResFlat v p = 4 * (p / 4) + 3 := by
        unfold sigmaResFlat; dsimp only; rw [hj, hvr]; rfl
      have hsr2 : sigmaResFlat v (4 * (p / 4) + 3) = p := by
        unfold sigmaResFlat; dsimp only
        have hd : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 3) % 4 = 3 := by omega
        rw [hd, hm, hvr]
        change 4 * (p / 4) + 0 = p; omega
      rw [hsr]
      refine ⟨by omega, by omega, hsr2, ?_⟩
      unfold khPortColor
      have hd1 : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
      have hm1 : (4 * (p / 4) + 3) % 2 = 1 := by omega
      have hm0 : p % 2 = 0 := by omega
      rw [hd1, hm1, hm0]
      cases cs.getD (p / 4) false <;> rfl
    · have hsr : sigmaResFlat v p = 4 * (p / 4) + 0 := by
        unfold sigmaResFlat; dsimp only; rw [hj, hvr]; rfl
      have hsr2 : sigmaResFlat v (4 * (p / 4) + 0) = p := by
        unfold sigmaResFlat; dsimp only
        have hd : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 0) % 4 = 0 := by omega
        rw [hd, hm, hvr]
        change 4 * (p / 4) + 1 = p; omega
      rw [hsr]
      refine ⟨by omega, by omega, hsr2, ?_⟩
      unfold khPortColor
      have hd1 : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
      have hm1 : (4 * (p / 4) + 0) % 2 = 0 := by omega
      have hm0 : p % 2 = 1 := by omega
      rw [hd1, hm1, hm0]
      cases cs.getD (p / 4) false <;> rfl
    · have hsr : sigmaResFlat v p = 4 * (p / 4) + 2 := by
        unfold sigmaResFlat; dsimp only; rw [hj, hvr]; rfl
      have hsr2 : sigmaResFlat v (4 * (p / 4) + 2) = p := by
        unfold sigmaResFlat; dsimp only
        have hd : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 2) % 4 = 2 := by omega
        rw [hd, hm, hvr]
        change 4 * (p / 4) + 1 = p; omega
      rw [hsr]
      refine ⟨by omega, by omega, hsr2, ?_⟩
      unfold khPortColor
      have hd1 : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
      have hm1 : (4 * (p / 4) + 2) % 2 = 0 := by omega
      have hm0 : p % 2 = 1 := by omega
      rw [hd1, hm1, hm0]
      cases cs.getD (p / 4) false <;> rfl
    · have hsr : sigmaResFlat v p = 4 * (p / 4) + 3 := by
        unfold sigmaResFlat; dsimp only; rw [hj, hvr]; rfl
      have hsr2 : sigmaResFlat v (4 * (p / 4) + 3) = p := by
        unfold sigmaResFlat; dsimp only
        have hd : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 3) % 4 = 3 := by omega
        rw [hd, hm, hvr]
        change 4 * (p / 4) + 2 = p; omega
      rw [hsr]
      refine ⟨by omega, by omega, hsr2, ?_⟩
      unfold khPortColor
      have hd1 : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
      have hm1 : (4 * (p / 4) + 3) % 2 = 1 := by omega
      have hm0 : p % 2 = 0 := by omega
      rw [hd1, hm1, hm0]
      cases cs.getD (p / 4) false <;> rfl
    · have hsr : sigmaResFlat v p = 4 * (p / 4) + 1 := by
        unfold sigmaResFlat; dsimp only; rw [hj, hvr]; rfl
      have hsr2 : sigmaResFlat v (4 * (p / 4) + 1) = p := by
        unfold sigmaResFlat; dsimp only
        have hd : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 1) % 4 = 1 := by omega
        rw [hd, hm, hvr]
        change 4 * (p / 4) + 2 = p; omega
      rw [hsr]
      refine ⟨by omega, by omega, hsr2, ?_⟩
      unfold khPortColor
      have hd1 : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
      have hm1 : (4 * (p / 4) + 1) % 2 = 1 := by omega
      have hm0 : p % 2 = 0 := by omega
      rw [hd1, hm1, hm0]
      cases cs.getD (p / 4) false <;> rfl
    · have hsr : sigmaResFlat v p = 4 * (p / 4) + 2 := by
        unfold sigmaResFlat; dsimp only; rw [hj, hvr]; rfl
      have hsr2 : sigmaResFlat v (4 * (p / 4) + 2) = p := by
        unfold sigmaResFlat; dsimp only
        have hd : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 2) % 4 = 2 := by omega
        rw [hd, hm, hvr]
        change 4 * (p / 4) + 3 = p; omega
      rw [hsr]
      refine ⟨by omega, by omega, hsr2, ?_⟩
      unfold khPortColor
      have hd1 : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
      have hm1 : (4 * (p / 4) + 2) % 2 = 0 := by omega
      have hm0 : p % 2 = 1 := by omega
      rw [hd1, hm1, hm0]
      cases cs.getD (p / 4) false <;> rfl
    · have hsr : sigmaResFlat v p = 4 * (p / 4) + 0 := by
        unfold sigmaResFlat; dsimp only; rw [hj, hvr]; rfl
      have hsr2 : sigmaResFlat v (4 * (p / 4) + 0) = p := by
        unfold sigmaResFlat; dsimp only
        have hd : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
        have hm : (4 * (p / 4) + 0) % 4 = 0 := by omega
        rw [hd, hm, hvr]
        change 4 * (p / 4) + 3 = p; omega
      rw [hsr]
      refine ⟨by omega, by omega, hsr2, ?_⟩
      unfold khPortColor
      have hd1 : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
      have hm1 : (4 * (p / 4) + 0) % 2 = 0 := by omega
      have hm0 : p % 2 = 1 := by omega
      rw [hd1, hm1, hm0]
      cases cs.getD (p / 4) false <;> rfl

  
  have hC8 : ∀ v : List Bool, v.length = m →
      (∀ p < 4 * m,
        sigmaResFlat v p < 4 * m ∧
        sigmaResFlat v p ≠ p ∧
        sigmaResFlat v (sigmaResFlat v p) = p ∧
        (circleOfFlat crs v p).Nodup ∧
        p ∈ circleOfFlat crs v p ∧
        (∀ x ∈ circleOfFlat crs v p,
          x < 4 * m ∧
          sigmaArcFlat crs x ∈ circleOfFlat crs v p ∧
          sigmaResFlat v x ∈ circleOfFlat crs v p) ∧
        (∀ S : Set ℕ, p ∈ S →
          (∀ x ∈ S, x < 4 * m → sigmaArcFlat crs x ∈ S ∧ sigmaResFlat v x ∈ S) →
          ∀ x ∈ circleOfFlat crs v p, x ∈ S)) ∧
      (∀ p q : ℕ, p < 4 * m → q < 4 * m →
        sameCircleFlat crs v p q = sameCircleFlat crs v q p) ∧
      (∀ p q w : ℕ, p < 4 * m →
        sameCircleFlat crs v p q = true → sameCircleFlat crs v q w = true →
        sameCircleFlat crs v p w = true) ∧
      (circleRepsFlat crs v).Nodup ∧
      (∀ r ∈ circleRepsFlat crs v, r < 4 * m) ∧
      (∀ r₁ ∈ circleRepsFlat crs v, ∀ r₂ ∈ circleRepsFlat crs v, r₁ ≠ r₂ →
        sameCircleFlat crs v r₁ r₂ = false) ∧
      (∀ q < 4 * m, ∃ r ∈ circleRepsFlat crs v, sameCircleFlat crs v r q = true) ∧
      IsBipartiteMatching B col (cpucSubMatching crs v) ∧
      (∀ a ∈ B,
        let b := khPartner (cpucSubMatching crs v) a
        let pa := cpucSubPortOfArc crs a
        let pb := cpucSubPortOfArc crs b
        b ∈ B ∧ b ≠ a ∧ col b ≠ col a ∧
        pb ∈ circleOfFlat crs v pa ∧
        (∀ x ∈ circleOfFlat crs v pa, sigmaArcFlat crs x = x ↔ (x = pa ∨ x = pb))) ∧
      (∀ p < 4 * m, cpucIsOpenOrbit crs v p = true →
        cpucOrbitBdryArc crs v p ∈ B ∧
        cpucSubPortOfArc crs (cpucOrbitBdryArc crs v p) ∈ circleOfFlat crs v p) := by
    intro v hv_len
    let F : List ℕ → List ℕ := leeStepPortFlat crs v
    have hF_spec : ∀ L : List ℕ,
        (F L).Nodup ∧
        ∀ x : ℕ, (x ∈ F L ↔
          x ∈ L ∨ (∃ y ∈ L, sigmaArcFlat crs y = x) ∨ (∃ y ∈ L, sigmaResFlat v y = x)) := by
      intro L
      dsimp only [F, leeStepPortFlat]
      refine ⟨(h_dedupNat _).1, fun x => ?_⟩
      rw [(h_dedupNat _).2]
      simp only [List.mem_append, List.mem_map, or_assoc]
    have hF_ext : ∀ A₁ A₂ : List ℕ,
        A₁.toFinset = A₂.toFinset → (F A₁).toFinset = (F A₂).toFinset := by
      intro A₁ A₂ heq
      have hmem : ∀ y, y ∈ A₁ ↔ y ∈ A₂ := fun y => by
        simpa only [List.mem_toFinset] using Finset.ext_iff.mp heq y
      ext x
      simp only [List.mem_toFinset, (hF_spec A₁).2, (hF_spec A₂).2]
      simp only [hmem]

    have hC8a : ∀ p < 4 * m,
        sigmaResFlat v p < 4 * m ∧
        sigmaResFlat v p ≠ p ∧
        sigmaResFlat v (sigmaResFlat v p) = p ∧
        (circleOfFlat crs v p).Nodup ∧
        p ∈ circleOfFlat crs v p ∧
        (∀ x ∈ circleOfFlat crs v p,
          x < 4 * m ∧
          sigmaArcFlat crs x ∈ circleOfFlat crs v p ∧
          sigmaResFlat v x ∈ circleOfFlat crs v p) ∧
        (∀ S : Set ℕ, p ∈ S →
          (∀ x ∈ S, x < 4 * m → sigmaArcFlat crs x ∈ S ∧ sigmaResFlat v x ∈ S) →
          ∀ x ∈ circleOfFlat crs v p, x ∈ S) := by
      intro p hp
      have h_iter : ∀ k : ℕ,
          ((F^[k]) [p]).Nodup ∧
          p ∈ (F^[k]) [p] ∧
          (∀ x ∈ (F^[k]) [p], x < 4 * m) ∧
          (∀ x ∈ (F^[k]) [p], x ∈ (F^[k + 1]) [p]) ∧
          (∀ S : Set ℕ, p ∈ S →
            (∀ x ∈ S, x < 4 * m → sigmaArcFlat crs x ∈ S ∧ sigmaResFlat v x ∈ S) →
            ∀ x ∈ (F^[k]) [p], x ∈ S) := by
        intro k
        induction k with
        | zero =>
            change [p].Nodup ∧ p ∈ [p] ∧ (∀ x ∈ [p], x < 4 * m) ∧
              (∀ x ∈ [p], x ∈ F [p]) ∧
              (∀ S : Set ℕ, p ∈ S →
                (∀ x ∈ S, x < 4 * m → sigmaArcFlat crs x ∈ S ∧ sigmaResFlat v x ∈ S) →
                ∀ x ∈ [p], x ∈ S)
            refine ⟨List.nodup_singleton p, by simp, ?_, ?_, ?_⟩
            · intro x hx; rw [List.mem_singleton.mp hx]; exact hp
            · intro x hx
              rw [(hF_spec [p]).2]
              exact Or.inl hx
            · intro S hpS _ x hx
              rw [List.mem_singleton.mp hx]; exact hpS
        | succ k ih =>
            obtain ⟨_, ih_p, ih_lt, _, ih_min⟩ := ih
            have hstep : (F^[k + 1]) [p] = F ((F^[k]) [p]) := Function.iterate_succ_apply' F k [p]
            have hstep2 : (F^[k + 1 + 1]) [p] = F ((F^[k + 1]) [p]) :=
              Function.iterate_succ_apply' F (k + 1) [p]
            refine ⟨hstep ▸ (hF_spec _).1, ?_, ?_, ?_, ?_⟩
            · rw [hstep, (hF_spec _).2]; exact Or.inl ih_p
            · intro x hx
              rw [hstep, (hF_spec _).2] at hx
              rcases hx with hx0 | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
              · exact ih_lt x hx0
              · exact (hC4 y (ih_lt y hy)).1
              · exact (h_sigmaRes v y (ih_lt y hy)).1
            · intro x hx
              rw [hstep2, (hF_spec _).2]; exact Or.inl hx
            · intro S hpS hS x hx
              rw [hstep, (hF_spec _).2] at hx
              rcases hx with hx0 | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
              · exact ih_min S hpS hS x hx0
              · exact (hS y (ih_min S hpS hS y hy) (ih_lt y hy)).1
              · exact (hS y (ih_min S hpS hS y hy) (ih_lt y hy)).2

      let S_fin : ℕ → Finset ℕ := fun k => ((F^[k]) [p]).toFinset
      have h_sub_succ : ∀ k : ℕ, S_fin k ⊆ S_fin (k + 1) := by
        intro k x hx
        simp only [S_fin, List.mem_toFinset] at hx ⊢
        exact (h_iter k).2.2.2.1 x hx
      have h_sub_range : ∀ k : ℕ, S_fin k ⊆ Finset.range (4 * m) := by
        intro k x hx
        simp only [S_fin, List.mem_toFinset, Finset.mem_range] at hx ⊢
        exact (h_iter k).2.2.1 x hx
      have h_stab_ex : ∃ t < 4 * m, S_fin t = S_fin (t + 1) := by
        by_contra h_no
        have h_card_grow : ∀ t ≤ 4 * m, t + 1 ≤ (S_fin t).card := by
          intro t
          induction t with
          | zero =>
              intro _
              simp [S_fin]
          | succ t ih =>
              intro ht1
              have ih_t := ih (by omega)
              have hne : S_fin t ≠ S_fin (t + 1) := fun heq => h_no ⟨t, by omega, heq⟩
              have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h_sub_succ t, hne⟩)
              omega
        have h_ge := h_card_grow (4 * m) (le_refl _)
        have h_le : (S_fin (4 * m)).card ≤ 4 * m :=
          (Finset.card_le_card (h_sub_range (4 * m))).trans (by simp)
        omega
      obtain ⟨t0, ht0_lt, ht0_eq⟩ := h_stab_ex
      have h_stab_shift : ∀ d : ℕ, S_fin (t0 + d) = S_fin (t0 + d + 1) := by
        intro d
        induction d with
        | zero => simpa using ht0_eq
        | succ d ih =>
            have h1 : t0 + (d + 1) = t0 + d + 1 := by omega
            rw [h1]
            dsimp only [S_fin]
            rw [Function.iterate_succ_apply' F (t0 + d) [p],
                Function.iterate_succ_apply' F (t0 + d + 1) [p]]
            exact hF_ext _ _ ih
      have h_stab_4m : S_fin (4 * m) = S_fin (4 * m + 1) := by
        have hd := h_stab_shift (4 * m - t0)
        have hsum : t0 + (4 * m - t0) = 4 * m := by omega
        rwa [hsum] at hd
      have h_closed_mem : ∀ z : ℕ, z ∈ F (circleOfFlat crs v p) ↔ z ∈ circleOfFlat crs v p := by
        intro z
        have h_ext := Finset.ext_iff.mp h_stab_4m z
        simp only [S_fin, List.mem_toFinset] at h_ext
        rw [Function.iterate_succ_apply' F (4 * m) [p]] at h_ext
        exact h_ext.symm
      obtain ⟨hsr1, hsr2, hsr3, _⟩ := h_sigmaRes v p hp
      obtain ⟨hnd4, hp4, hlt4, _, hmin4⟩ := h_iter (4 * m)
      refine ⟨hsr1, hsr2, hsr3, hnd4, hp4, ?_, hmin4⟩
      intro x hx
      refine ⟨hlt4 x hx, ?_, ?_⟩
      · apply (h_closed_mem _).mp
        rw [(hF_spec _).2]
        exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
      · apply (h_closed_mem _).mp
        rw [(hF_spec _).2]
        exact Or.inr (Or.inr ⟨x, hx, rfl⟩)

    have hC8c : ∀ p q w : ℕ, p < 4 * m →
        sameCircleFlat crs v p q = true → sameCircleFlat crs v q w = true →
        sameCircleFlat crs v p w = true := by
      intro p q w hp hpq hqw
      unfold sameCircleFlat at hpq hqw ⊢
      rw [List.contains_iff_mem] at hpq hqw ⊢
      have hq_lt : q < 4 * m := ((hC8a p hp).2.2.2.2.2.1 q hpq).1
      exact (hC8a q hq_lt).2.2.2.2.2.2 {x | x ∈ circleOfFlat crs v p} hpq
        (fun x hx _ => ⟨((hC8a p hp).2.2.2.2.2.1 x hx).2.1,
                        ((hC8a p hp).2.2.2.2.2.1 x hx).2.2⟩) w hqw

    have h_symm_mem : ∀ p q : ℕ, p < 4 * m → q < 4 * m →
        q ∈ circleOfFlat crs v p → p ∈ circleOfFlat crs v q := by
      intro p q hp hq hpq
      by_contra hnot
      let S : Set ℕ := {x | x < 4 * m ∧ x ∉ circleOfFlat crs v q}
      have hpS : p ∈ S := ⟨hp, hnot⟩
      have hS_closed : ∀ x ∈ S, x < 4 * m → sigmaArcFlat crs x ∈ S ∧ sigmaResFlat v x ∈ S := by
        intro x ⟨hx_lt, hx_not⟩ _
        refine ⟨⟨(hC4 x hx_lt).1, ?_⟩, ⟨(h_sigmaRes v x hx_lt).1, ?_⟩⟩
        · intro h_in
          have h_back := ((hC8a q hq).2.2.2.2.2.1 _ h_in).2.1
          rw [(hC4 x hx_lt).2.1] at h_back
          exact hx_not h_back
        · intro h_in
          have h_back := ((hC8a q hq).2.2.2.2.2.1 _ h_in).2.2
          rw [(h_sigmaRes v x hx_lt).2.2.1] at h_back
          exact hx_not h_back
      have hqS := (hC8a p hp).2.2.2.2.2.2 S hpS hS_closed q hpq
      exact hqS.2 (hC8a q hq).2.2.2.2.1

    have hC8b : ∀ p q : ℕ, p < 4 * m → q < 4 * m →
        sameCircleFlat crs v p q = sameCircleFlat crs v q p := by
      intro p q hp hq
      cases h1 : sameCircleFlat crs v p q <;> cases h2 : sameCircleFlat crs v q p
      · rfl
      · exfalso
        have hqp := List.contains_iff_mem.mp h2
        have hpq := List.contains_iff_mem.mpr (h_symm_mem q p hq hp hqp)
        change sameCircleFlat crs v p q = true at hpq
        rw [h1] at hpq; cases hpq
      · exfalso
        have hpq := List.contains_iff_mem.mp h1
        have hqp := List.contains_iff_mem.mpr (h_symm_mem p q hp hq hpq)
        change sameCircleFlat crs v q p = true at hqp
        rw [h2] at hqp; cases hqp
      · rfl

    have h_same_row : ∀ p q : ℕ, p < 4 * m → q < 4 * m →
        sameCircleFlat crs v p q = true →
        sameCircleFlat crs v p = sameCircleFlat crs v q := by
      intro p q hp hq hpq
      ext x
      by_cases hx : x < 4 * m
      · cases hpx : sameCircleFlat crs v p x <;> cases hqx : sameCircleFlat crs v q x
        · rfl
        · exfalso
          have hpx' := hC8c p q x hp hpq hqx
          rw [hpx] at hpx'; cases hpx'
        · exfalso
          have hqp : sameCircleFlat crs v q p = true := by rw [hC8b q p hq hp]; exact hpq
          have hqx' := hC8c q p x hq hqp hpx
          rw [hqx] at hqx'; cases hqx'
        · rfl
      · have hf1 : sameCircleFlat crs v p x = false := by
          cases hb : sameCircleFlat crs v p x
          · rfl
          · exact absurd ((hC8a p hp).2.2.2.2.2.1 x (List.contains_iff_mem.mp hb)).1 hx
        have hf2 : sameCircleFlat crs v q x = false := by
          cases hb : sameCircleFlat crs v q x
          · rfl
          · exact absurd ((hC8a q hq).2.2.2.2.2.1 x (List.contains_iff_mem.mp hb)).1 hx
        rw [hf1, hf2]

    have hC8d : (circleRepsFlat crs v).Nodup :=
      List.Nodup.filter _ List.nodup_range

    have hC8e : ∀ r ∈ circleRepsFlat crs v, r < 4 * m := by
      intro r hr
      unfold circleRepsFlat at hr
      exact List.mem_range.mp (List.mem_filter.mp hr).1

    have hC8f : ∀ r₁ ∈ circleRepsFlat crs v, ∀ r₂ ∈ circleRepsFlat crs v, r₁ ≠ r₂ →
        sameCircleFlat crs v r₁ r₂ = false := by
      intro r₁ hr₁ r₂ hr₂ hne
      cases hs : sameCircleFlat crs v r₁ r₂
      · rfl
      · exfalso
        have hr₁_lt := hC8e r₁ hr₁
        have hr₂_lt := hC8e r₂ hr₂
        unfold circleRepsFlat at hr₁ hr₂
        have hf1 : (List.range (4 * m)).find? (fun q => sameCircleFlat crs v r₁ q) = some r₁ :=
          beq_iff_eq.mp (List.mem_filter.mp hr₁).2
        have hf2 : (List.range (4 * m)).find? (fun q => sameCircleFlat crs v r₂ q) = some r₂ :=
          beq_iff_eq.mp (List.mem_filter.mp hr₂).2
        have hrow := h_same_row r₁ r₂ hr₁_lt hr₂_lt hs
        rw [hrow, hf2] at hf1
        exact hne (Option.some.inj hf1).symm

    have hC8g : ∀ q < 4 * m, ∃ r ∈ circleRepsFlat crs v, sameCircleFlat crs v r q = true := by
      intro q hq
      have hqq : sameCircleFlat crs v q q = true :=
        List.contains_iff_mem.mpr (hC8a q hq).2.2.2.2.1
      cases hfind : (List.range (4 * m)).find? (fun x => sameCircleFlat crs v q x) with
      | none =>
          exfalso
          exact List.find?_eq_none.mp hfind q (List.mem_range.mpr hq) hqq
      | some r =>
          have hr_lt : r < 4 * m := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hqr : sameCircleFlat crs v q r = true := List.find?_some hfind
          have hrq : sameCircleFlat crs v r q = true := by rw [hC8b r q hr_lt hq]; exact hqr
          refine ⟨r, ?_, hrq⟩
          unfold circleRepsFlat
          rw [List.mem_filter]
          refine ⟨List.mem_range.mpr hr_lt, beq_iff_eq.mpr ?_⟩
          have hrow := h_same_row r q hr_lt hq hrq
          change (List.range (4 * m)).find? (sameCircleFlat crs v r) = some r
          rw [hrow]
          exact hfind

    
    let σA := sigmaArcFlat crs
    let σR := sigmaResFlat v
    let τ : ℕ → ℕ := fun x => σA (σR x)
    let τInv : ℕ → ℕ := fun x => σR (σA x)

    have hτ_lt : ∀ x < 4 * m, τ x < 4 * m := fun x hx =>
      (hC4 (σR x) (h_sigmaRes v x hx).1).1
    have hτ_left_inv : ∀ x < 4 * m, τInv (τ x) = x := by
      intro x hx
      dsimp only [τ, τInv, σA, σR]
      rw [(hC4 (sigmaResFlat v x) (h_sigmaRes v x hx).1).2.1,
          (h_sigmaRes v x hx).2.2.1]
    have h_dihedral_refl : ∀ x < 4 * m, σA (τ x) = σR x ∧ τInv (σA x) = σR x := by
      intro x hx
      dsimp only [τ, τInv, σA, σR]
      exact ⟨(hC4 (sigmaResFlat v x) (h_sigmaRes v x hx).1).2.1,
             congrArg (sigmaResFlat v) (hC4 x hx).2.1⟩

    have h_bdry_orbit : ∀ pa < 4 * m, σA pa = pa →
        ∃ pb < 4 * m,
          pb ∈ circleOfFlat crs v pa ∧
          pb ≠ pa ∧
          σA pb = pb ∧
          (∀ x ∈ circleOfFlat crs v pa, σA x = x ↔ (x = pa ∨ x = pb)) ∧
          khPortColor cs pb = !khPortColor cs pa := by
      intro pa hpa hpa_fix
      let e : ℕ → ℕ := fun t => (τ^[t]) pa
      have he_step : ∀ t : ℕ, e (t + 1) = τ (e t) := fun t =>
        Function.iterate_succ_apply' τ t pa
      have he_lt_mem : ∀ t : ℕ, e t < 4 * m ∧ e t ∈ circleOfFlat crs v pa := by
        intro t
        induction t with
        | zero => exact ⟨hpa, (hC8a pa hpa).2.2.2.2.1⟩
        | succ t ih =>
            rw [he_step t]
            refine ⟨hτ_lt (e t) ih.1, ?_⟩
            have h1 := ((hC8a pa hpa).2.2.2.2.2.1 (e t) ih.2).2.2
            exact ((hC8a pa hpa).2.2.2.2.2.1 (σR (e t)) h1).2.1
      have he_cancel : ∀ t₁ d : ℕ, e (t₁ + d) = e t₁ → e d = pa := by
        intro t₁
        induction t₁ with
        | zero => intro d h; simpa [e] using h
        | succ t₁ ih =>
            intro d h
            have h_assoc : (t₁ + 1) + d = (t₁ + d) + 1 := by omega
            rw [h_assoc, he_step (t₁ + d), he_step t₁] at h
            have h_inv := congrArg τInv h
            rw [hτ_left_inv (e (t₁ + d)) (he_lt_mem _).1,
                hτ_left_inv (e t₁) (he_lt_mem _).1] at h_inv
            exact ih d h_inv
      have h_ex_period : ∃ d : ℕ, 1 ≤ d ∧ e d = pa := by
        have h_card : (Finset.range (4 * m)).card < (Finset.range (4 * m + 1)).card := by simp
        have h_maps : Set.MapsTo e ↑(Finset.range (4 * m + 1)) ↑(Finset.range (4 * m)) := by
          intro t _; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (he_lt_mem t).1)
        obtain ⟨t₁, _, t₂, _, hne, heq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to h_card h_maps
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨t₂ - t₁, by omega, ?_⟩
          apply he_cancel t₁ (t₂ - t₁)
          have hsum : t₁ + (t₂ - t₁) = t₂ := by omega
          rw [hsum]; exact heq.symm
        · refine ⟨t₁ - t₂, by omega, ?_⟩
          apply he_cancel t₂ (t₁ - t₂)
          have hsum : t₂ + (t₁ - t₂) = t₁ := by omega
          rw [hsum]; exact heq
      let L : ℕ := Nat.find h_ex_period
      have hL_spec : 1 ≤ L ∧ e L = pa := Nat.find_spec h_ex_period
      have hL_min : ∀ d < L, 1 ≤ d → e d ≠ pa := by
        intro d hd hd1 heq
        exact Nat.find_min h_ex_period hd ⟨hd1, heq⟩
      have he_inj : ∀ t₁ < L, ∀ t₂ < L, e t₁ = e t₂ → t₁ = t₂ := by
        intro t₁ ht₁ t₂ ht₂ heq
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hd : e (t₂ - t₁) = pa := by
            apply he_cancel t₁ (t₂ - t₁)
            have hsum : t₁ + (t₂ - t₁) = t₂ := by omega
            rw [hsum]; exact heq.symm
          exact hL_min (t₂ - t₁) (by omega) (by omega) hd
        · have hd : e (t₁ - t₂) = pa := by
            apply he_cancel t₂ (t₁ - t₂)
            have hsum : t₂ + (t₁ - t₂) = t₁ := by omega
            rw [hsum]; exact heq
          exact hL_min (t₁ - t₂) (by omega) (by omega) hd
      have h_ref_A : ∀ t ≤ L, σA (e t) = e (L - t) := by
        intro t
        induction t with
        | zero =>
            intro _
            simp only [Nat.sub_zero]
            change σA pa = e L
            rw [hpa_fix, hL_spec.2]
        | succ t ih =>
            intro ht1
            have ih_t := ih (by omega)
            have hsub : L - t = (L - (t + 1)) + 1 := by omega
            rw [he_step t, (h_dihedral_refl (e t) (he_lt_mem t).1).1,
                ← (h_dihedral_refl (e t) (he_lt_mem t).1).2, ih_t, hsub,
                he_step (L - (t + 1)), hτ_left_inv _ (he_lt_mem _).1]
      have h_ref_R : ∀ t < L, σR (e t) = e (L - 1 - t) := by
        intro t ht
        have hsub : L - (t + 1) = L - 1 - t := by omega
        rw [← (h_dihedral_refl (e t) (he_lt_mem t).1).1, ← he_step t,
            h_ref_A (t + 1) (by omega), hsub]
      have h_orb_eq : ∀ x ∈ circleOfFlat crs v pa, ∃ t < L, e t = x := by
        let O : Set ℕ := {x | ∃ t < L, e t = x}
        have hpa_O : pa ∈ O := ⟨0, by omega, rfl⟩
        have hO_closed : ∀ x ∈ O, x < 4 * m → σA x ∈ O ∧ σR x ∈ O := by
          rintro x ⟨t, ht, rfl⟩ _
          refine ⟨?_, ⟨L - 1 - t, by omega, (h_ref_R t ht).symm⟩⟩
          by_cases ht0 : t = 0
          · subst ht0
            exact ⟨0, ht, hpa_fix.symm⟩
          · exact ⟨L - t, by omega, (h_ref_A t (by omega)).symm⟩
        exact (hC8a pa hpa).2.2.2.2.2.2 O hpa_O hO_closed
      have hL_even : L % 2 = 0 := by
        by_contra hodd
        let k := L / 2
        have hk_lt : k < L := by omega
        have hk_sub : L - 1 - k = k := by omega
        have hfix_R : σR (e k) = e k := by rw [h_ref_R k hk_lt, hk_sub]
        exact (h_sigmaRes v (e k) (he_lt_mem k).1).2.1 hfix_R
      let K := L / 2
      have hK_pos : 1 ≤ K := by have := hL_spec.1; omega
      have hK_lt : K < L := by omega
      have hL_2K : L = 2 * K := by omega
      let pb := e K
      have hpb_lt : pb < 4 * m := (he_lt_mem K).1
      have hpb_mem : pb ∈ circleOfFlat crs v pa := (he_lt_mem K).2
      have hpb_ne : pb ≠ pa := fun heq => by
        have h0K : K = 0 := he_inj K hK_lt 0 (by omega) heq
        omega
      have hpb_fix : σA pb = pb := by
        dsimp only [pb]
        rw [h_ref_A K (by omega)]
        have hsub : L - K = K := by omega
        rw [hsub]
      have h_fix_iff : ∀ x ∈ circleOfFlat crs v pa, σA x = x ↔ (x = pa ∨ x = pb) := by
        intro x hx
        constructor
        · intro hfix
          obtain ⟨t, ht, rfl⟩ := h_orb_eq x hx
          by_cases ht0 : t = 0
          · subst ht0; exact Or.inl rfl
          · right
            rw [h_ref_A t (by omega)] at hfix
            have h_eq_t : L - t = t := he_inj (L - t) (by omega) t ht hfix
            have htK : t = K := by omega
            subst htK; rfl
        · rintro (rfl | rfl)
          · exact hpa_fix
          · exact hpb_fix
      have h_col_half : ∀ s ≤ K - 1, khPortColor cs (e s) = khPortColor cs pa := by
        intro s
        induction s with
        | zero => intro _; rfl
        | succ s ih =>
            intro hs1
            have ih_s := ih (by omega)
            have hs_lt : s < L := by omega
            let u := σR (e s)
            have hu_eq : u = e (L - 1 - s) := h_ref_R s hs_lt
            have hu_lt : u < 4 * m := (h_sigmaRes v (e s) (he_lt_mem s).1).1
            have hu_mem : u ∈ circleOfFlat crs v pa := by
              rw [hu_eq]; exact (he_lt_mem (L - 1 - s)).2
            have hu_not_pa : u ≠ pa := by
              rw [hu_eq]
              intro heq
              have h0 := he_inj (L - 1 - s) (by omega) 0 (by omega) heq
              omega
            have hu_not_pb : u ≠ pb := by
              rw [hu_eq]
              intro heq
              have hK := he_inj (L - 1 - s) (by omega) K hK_lt heq
              omega
            have hu_nfix : σA u ≠ u := by
              intro hfix
              rcases (h_fix_iff u hu_mem).mp hfix with h1 | h2
              · exact hu_not_pa h1
              · exact hu_not_pb h2
            have he_succ : e (s + 1) = σA u := he_step s
            rw [he_succ, hC6 u hu_lt hu_nfix,
                (h_sigmaRes v (e s) (he_lt_mem s).1).2.2.2, Bool.not_not, ih_s]
      have hpb_col : khPortColor cs pb = !khPortColor cs pa := by
        have hc_km1 := h_col_half (K - 1) (le_refl _)
        have h_km1_lt : K - 1 < L := by omega
        have h_sub_km1 : L - 1 - (K - 1) = K := by omega
        have h_sr_km1 : σR (e (K - 1)) = pb := by
          rw [h_ref_R (K - 1) h_km1_lt, h_sub_km1]
        rw [← h_sr_km1, (h_sigmaRes v (e (K - 1)) (he_lt_mem (K - 1)).1).2.2.2, hc_km1]
      exact ⟨pb, hpb_lt, hpb_mem, hpb_ne, hpb_fix, h_fix_iff, hpb_col⟩

    
    let π := cpucSubPartnerArc crs v
    have hπ_spec : ∀ a ∈ B,
        let pa := cpucSubPortOfArc crs a
        let b := π a
        let pb := cpucSubPortOfArc crs b
        b ∈ B ∧ b ≠ a ∧ col b ≠ col a ∧
        pb ∈ circleOfFlat crs v pa ∧
        (∀ x ∈ circleOfFlat crs v pa, σA x = x ↔ (x = pa ∨ x = pb)) ∧
        π b = a := by
      intro a ha
      let pa := cpucSubPortOfArc crs a
      obtain ⟨hpa_lt, hpa_arc, hpa_uniq⟩ := hC5 a ha
      have hpa_fix : σA pa = pa := by
        have hc4 := (hC4 pa hpa_lt).2.2.2.1
        rw [hpa_arc] at hc4
        exact hc4.mpr ha
      obtain ⟨pb0, hpb0_lt, hpb0_mem, hpb0_ne, hpb0_fix, hpb0_iff, hpb0_col⟩ :=
        h_bdry_orbit pa hpa_lt hpa_fix
      have h_find_pa : (circleOfFlat crs v pa).find?
          (fun q => !Nat.beq q pa && Nat.beq (σA q) q) = some pb0 := by
        cases hfind : (circleOfFlat crs v pa).find?
            (fun q => !Nat.beq q pa && Nat.beq (σA q) q) with
        | none =>
            exfalso
            have hnone := List.find?_eq_none.mp hfind pb0 hpb0_mem
            apply hnone
            simp only [Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨(h_beq_f pb0 pa).mpr hpb0_ne, (h_beq_t _ _).mpr hpb0_fix⟩
        | some q =>
            have hq_mem : q ∈ circleOfFlat crs v pa := List.mem_of_find?_eq_some hfind
            have hq_raw := List.find?_some hfind
            have hq_pred := (Bool.and_eq_true _ _).mp hq_raw
            have hq_ne : q ≠ pa := (h_beq_f q pa).mp (Bool.not_eq_true' _ |>.mp hq_pred.1)
            have hq_fix : σA q = q := (h_beq_t _ _).mp hq_pred.2
            rcases (hpb0_iff q hq_mem).mp hq_fix with rfl | rfl
            · exact absurd rfl hq_ne
            · rfl
      have hπa_eq : π a = arcs.getD pb0 0 := by
        dsimp only [π]
        unfold cpucSubPartnerArc
        change (match (circleOfFlat crs v pa).find?
            (fun q => !Nat.beq q pa && Nat.beq (σA q) q) with
          | some q => arcs.getD q 0
          | none => a) = arcs.getD pb0 0
        rw [h_find_pa]
      let b := π a
      have hb_in_B : b ∈ B := by
        dsimp only [b]; rw [hπa_eq]
        exact (hC4 pb0 hpb0_lt).2.2.2.1.mp hpb0_fix
      have hpb_eq : cpucSubPortOfArc crs b = pb0 := by
        obtain ⟨_, _, hb_uniq⟩ := hC5 b hb_in_B
        exact (hb_uniq pb0 hpb0_lt hπa_eq.symm).symm
      have hb_ne_a : b ≠ a := by
        intro heq
        have hp_eq : cpucSubPortOfArc crs b = pa := congrArg (cpucSubPortOfArc crs) heq
        rw [hpb_eq] at hp_eq
        exact hpb0_ne hp_eq
      have hcol_ne : col b ≠ col a := by
        have hcol_a : col a = khPortColor cs pa := by
          rw [← hpa_arc]; exact hC7 pa hpa_lt hpa_fix
        have hcol_b : col b = khPortColor cs pb0 := by
          dsimp only [b]; rw [hπa_eq]; exact hC7 pb0 hpb0_lt hpb0_fix
        rw [hcol_a, hcol_b, hpb0_col]
        cases khPortColor cs pa <;> decide
      have h_same_orb : ∀ x : ℕ, x ∈ circleOfFlat crs v pb0 ↔ x ∈ circleOfFlat crs v pa := by
        intro x
        rw [← List.contains_iff_mem, ← List.contains_iff_mem]
        change sameCircleFlat crs v pb0 x = true ↔ sameCircleFlat crs v pa x = true
        have h_pa_pb0 : sameCircleFlat crs v pa pb0 = true :=
          List.contains_iff_mem.mpr hpb0_mem
        rw [h_same_row pa pb0 hpa_lt hpb0_lt h_pa_pb0]
      have h_find_pb0 : (circleOfFlat crs v pb0).find?
          (fun q => !Nat.beq q pb0 && Nat.beq (σA q) q) = some pa := by
        cases hfind : (circleOfFlat crs v pb0).find?
            (fun q => !Nat.beq q pb0 && Nat.beq (σA q) q) with
        | none =>
            exfalso
            have hpa_in_pb0 : pa ∈ circleOfFlat crs v pb0 :=
              (h_same_orb pa).mpr (hC8a pa hpa_lt).2.2.2.2.1
            have hnone := List.find?_eq_none.mp hfind pa hpa_in_pb0
            apply hnone
            simp only [Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨(h_beq_f pa pb0).mpr hpb0_ne.symm, (h_beq_t _ _).mpr hpa_fix⟩
        | some q =>
            have hq_mem : q ∈ circleOfFlat crs v pa :=
              (h_same_orb q).mp (List.mem_of_find?_eq_some hfind)
            have hq_raw := List.find?_some hfind
            have hq_pred := (Bool.and_eq_true _ _).mp hq_raw
            have hq_ne : q ≠ pb0 := (h_beq_f q pb0).mp (Bool.not_eq_true' _ |>.mp hq_pred.1)
            have hq_fix : σA q = q := (h_beq_t _ _).mp hq_pred.2
            rcases (hpb0_iff q hq_mem).mp hq_fix with rfl | rfl
            · rfl
            · exact absurd rfl hq_ne
      have hπb_eq : π b = a := by
        dsimp only [π]
        unfold cpucSubPartnerArc
        change (match (circleOfFlat crs v (cpucSubPortOfArc crs b)).find?
            (fun q => !Nat.beq q (cpucSubPortOfArc crs b) && Nat.beq (σA q) q) with
          | some q => arcs.getD q 0
          | none => b) = a
        rw [hpb_eq, h_find_pb0]
        exact hpa_arc
      refine ⟨hb_in_B, hb_ne_a, hcol_ne, ?_, ?_, hπb_eq⟩
      · rw [hpb_eq]; exact hpb0_mem
      · rw [hpb_eq]; exact hpb0_iff

    have h_sortPairs_id : ∀ ps : List (ℕ × ℕ),
        List.Pairwise (fun p q : ℕ × ℕ => p.1 < q.1) ps → khSortPairsNat ps = ps := by
      intro ps
      induction ps with
      | nil => intro _; rfl
      | cons p qs ih =>
          intro hpw
          rw [List.pairwise_cons] at hpw
          unfold khSortPairsNat
          rw [ih hpw.2]
          cases qs with
          | nil => rfl
          | cons q rest =>
              have hpq : p.1 < q.1 := hpw.1 q List.mem_cons_self
              have hbeq : Nat.beq p.1 q.1 = false := (h_beq_f _ _).mpr (by omega)
              have hble : Nat.ble p.1 q.1 = true := (h_ble_t _ _).mpr (by omega)
              simp [khInsertPairNat, hbeq, hble]

    let B_lo := B.filter (fun a => Nat.blt a (π a))
    let M_raw := B_lo.map (fun a => (a, π a))
    have hPw_Blo : List.Pairwise (· < ·) B_lo := hPwB.filter _
    have hNodup_Blo : B_lo.Nodup := List.nodup_iff_pairwise_ne.mpr (hPw_Blo.imp (by omega))
    have hPw_Mraw : List.Pairwise (fun p q : ℕ × ℕ => p.1 < q.1) M_raw :=
      List.Pairwise.map (fun a => (a, π a)) (fun _ _ h => h) hPw_Blo
    have hM_eq_raw : cpucSubMatching crs v = M_raw := by
      unfold cpucSubMatching
      exact h_sortPairs_id M_raw hPw_Mraw

    have h_mem_Blo : ∀ a : ℕ, a ∈ B_lo ↔ a ∈ B ∧ a < π a := by
      intro a
      simp only [B_lo, List.mem_filter, h_blt_t]

    let L_flat := M_raw.flatMap (fun p => [p.1, p.2])
    have h_Lflat_eq : L_flat = B_lo.flatMap (fun a => [a, π a]) := by
      simp [L_flat, M_raw, List.flatMap_map]
    have h_Lflat_mem : ∀ x : ℕ, x ∈ L_flat ↔ x ∈ B := by
      intro x
      rw [h_Lflat_eq, List.mem_flatMap]
      constructor
      · rintro ⟨a, ha_lo, hx_pair⟩
        have ha_B : a ∈ B := ((h_mem_Blo a).mp ha_lo).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_pair
        rcases hx_pair with rfl | rfl
        · exact ha_B
        · exact (hπ_spec a ha_B).1
      · intro hx_B
        obtain ⟨hπx_B, hπx_ne, _, _, _, hππx⟩ := hπ_spec x hx_B
        rcases Nat.lt_or_gt_of_ne hπx_ne with hgt | hlt
        · refine ⟨π x, (h_mem_Blo (π x)).mpr ⟨hπx_B, ?_⟩, ?_⟩
          · rw [hππx]; exact hgt
          · rw [hππx]; simp
        · exact ⟨x, (h_mem_Blo x).mpr ⟨hx_B, hlt⟩, by simp⟩

    have h_Lflat_nodup_aux : ∀ xs : List ℕ,
        xs.Nodup → (∀ a ∈ xs, a ∈ B ∧ a < π a) →
        (xs.flatMap (fun a => [a, π a])).Nodup := by
      intro xs
      induction xs with
      | nil => intros; exact List.nodup_nil
      | cons a as ih =>
          intro hnd hprop
          rw [List.nodup_cons] at hnd
          obtain ⟨ha_B, ha_lt⟩ := hprop a List.mem_cons_self
          have has_prop : ∀ c ∈ as, c ∈ B ∧ c < π c :=
            fun c hc => hprop c (List.mem_cons_of_mem a hc)
          simp only [List.flatMap_cons]
          rw [List.nodup_append]
          refine ⟨?_, ih hnd.2 has_prop, ?_⟩
          · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil,
              not_false_eq_true, List.nodup_nil, and_true]
            omega
          · intro y hy1 z hz2 heq
            subst heq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy1
            rw [List.mem_flatMap] at hz2
            obtain ⟨c, hc_as, hy_c⟩ := hz2
            obtain ⟨hc_B, hc_lt⟩ := has_prop c hc_as
            have hca_ne : c ≠ a := fun h => hnd.1 (h ▸ hc_as)
            have hππa : π (π a) = a := (hπ_spec a ha_B).2.2.2.2.2
            have hππc : π (π c) = c := (hπ_spec c hc_B).2.2.2.2.2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy_c
            rcases hy1 with rfl | rfl <;> rcases hy_c with h1 | h2
            · exact hca_ne h1.symm
            · have h_eq : π y = c := by rw [h2, hππc]
              omega
            · have h_eq : π c = a := by rw [← h1, hππa]
              omega
            · have h_eq : a = c := by rw [← hππa, h2, hππc]
              exact hca_ne h_eq.symm

    have h_Lflat_nodup : L_flat.Nodup := by
      rw [h_Lflat_eq]
      exact h_Lflat_nodup_aux B_lo hNodup_Blo (fun a ha => (h_mem_Blo a).mp ha)

    have hC8h : IsBipartiteMatching B col (cpucSubMatching crs v) := by
      rw [hM_eq_raw]
      refine ⟨(h_sortPairs_id M_raw hPw_Mraw).symm, ?_, ?_⟩
      · have hnd_sort : (sortNatList L_flat).Nodup :=
          (h_sort_perm L_flat).nodup_iff.mpr h_Lflat_nodup
        have hlt_sort : List.Pairwise (· < ·) (sortNatList L_flat) :=
          h_le_nodup_lt _ (h_sort_sorted L_flat) hnd_sort
        apply h_strict_eq _ _ hlt_sort hPwB
        intro x
        rw [(h_sort_perm L_flat).mem_iff]
        exact h_Lflat_mem x
      · intro p hp
        rw [List.mem_map] at hp
        obtain ⟨a, ha_lo, rfl⟩ := hp
        obtain ⟨ha_B, ha_lt⟩ := (h_mem_Blo a).mp ha_lo
        exact ⟨ha_lt, (hπ_spec a ha_B).2.2.1.symm⟩

    have h_partner_eq : ∀ a ∈ B, khPartner (cpucSubMatching crs v) a = π a := by
      intro a ha
      rw [hM_eq_raw]
      unfold khPartner
      obtain ⟨hπa_B, hπa_ne, _, _, _, hππa⟩ := hπ_spec a ha
      let p0 : ℕ × ℕ := if a < π a then (a, π a) else (π a, a)
      have hp0_mem : p0 ∈ M_raw := by
        dsimp only [p0, M_raw]
        split_ifs with hlt
        · exact List.mem_map.mpr ⟨a, (h_mem_Blo a).mpr ⟨ha, hlt⟩, rfl⟩
        · have hgt : π a < a := by omega
          refine List.mem_map.mpr ⟨π a, (h_mem_Blo (π a)).mpr ⟨hπa_B, ?_⟩, ?_⟩
          · rw [hππa]; exact hgt
          · rw [hππa]
      have hp0_match : (Nat.beq p0.1 a || Nat.beq p0.2 a) = true := by
        dsimp only [p0]
        split_ifs
        · simp
        · simp
      cases hfind : M_raw.find? (fun p => Nat.beq p.1 a || Nat.beq p.2 a) with
      | none =>
          exfalso
          exact List.find?_eq_none.mp hfind p0 hp0_mem hp0_match
      | some uw =>
          rcases uw with ⟨u, w⟩
          have huw_mem : (u, w) ∈ M_raw := List.mem_of_find?_eq_some hfind
          have huw_raw := List.find?_some hfind
          have huw_pred : (Nat.beq u a || Nat.beq w a) = true := huw_raw
          rw [List.mem_map] at huw_mem
          obtain ⟨c, hc_lo, hpair⟩ := huw_mem
          obtain ⟨hc_B, hc_lt⟩ := (h_mem_Blo c).mp hc_lo
          have hu : u = c := congrArg Prod.fst hpair.symm
          have hw : w = π c := congrArg Prod.snd hpair.symm
          rw [hu, hw] at huw_pred ⊢
          rcases Bool.or_eq_true_iff.mp huw_pred with h1 | h2
          · have hca : c = a := (h_beq_t c a).mp h1
            subst hca
            change (if Nat.beq c c then π c else c) = π c
            rw [(h_beq_t c c).mpr rfl]
            rfl
          · have hπca : π c = a := (h_beq_t (π c) a).mp h2
            have hc_eq : c = π a := by rw [← hπca, (hπ_spec c hc_B).2.2.2.2.2]
            have hbeqf : Nat.beq c a = false := (h_beq_f c a).mpr (by omega)
            change (if Nat.beq c a then π c else c) = π a
            rw [hbeqf]
            exact hc_eq

    have hC8i : ∀ a ∈ B,
        let b := khPartner (cpucSubMatching crs v) a
        let pa := cpucSubPortOfArc crs a
        let pb := cpucSubPortOfArc crs b
        b ∈ B ∧ b ≠ a ∧ col b ≠ col a ∧
        pb ∈ circleOfFlat crs v pa ∧
        (∀ x ∈ circleOfFlat crs v pa, sigmaArcFlat crs x = x ↔ (x = pa ∨ x = pb)) := by
      intro a ha
      dsimp only
      rw [h_partner_eq a ha]
      obtain ⟨h1, h2, h3, h4, h5, _⟩ := hπ_spec a ha
      exact ⟨h1, h2, h3, h4, h5⟩

    have hC8j : ∀ p < 4 * m, cpucIsOpenOrbit crs v p = true →
        cpucOrbitBdryArc crs v p ∈ B ∧
        cpucSubPortOfArc crs (cpucOrbitBdryArc crs v p) ∈ circleOfFlat crs v p := by
      intro p hp hopen
      unfold cpucIsOpenOrbit at hopen
      have hall_f : (circleOfFlat crs v p).all (fun x => !Nat.beq (σA x) x) = false := by
        cases hb : (circleOfFlat crs v p).all (fun x => !Nat.beq (σA x) x)
        · rfl
        · rw [hb] at hopen; cases hopen
      cases hfind : (circleOfFlat crs v p).find? (fun x => Nat.beq (σA x) x) with
      | none =>
          exfalso
          have hnone := List.find?_eq_none.mp hfind
          have hall_t : (circleOfFlat crs v p).all (fun x => !Nat.beq (σA x) x) = true := by
            rw [List.all_eq_true]
            intro x hx
            cases hbx : Nat.beq (σA x) x
            · rfl
            · exact absurd hbx (hnone x hx)
          rw [hall_t] at hall_f; cases hall_f
      | some q0 =>
          have hq0_mem : q0 ∈ circleOfFlat crs v p := List.mem_of_find?_eq_some hfind
          have hq0_lt : q0 < 4 * m := ((hC8a p hp).2.2.2.2.2.1 q0 hq0_mem).1
          have hq0_raw := List.find?_some hfind
          have hq0_fix : σA q0 = q0 := (h_beq_t _ _).mp hq0_raw
          have hbdry_eq : cpucOrbitBdryArc crs v p = arcs.getD q0 0 := by
            unfold cpucOrbitBdryArc
            change arcs.getD (((circleOfFlat crs v p).find? (fun x => Nat.beq (σA x) x)).getD 0) 0 = _
            rw [hfind]
            rfl
          rw [hbdry_eq]
          have h_in_B : arcs.getD q0 0 ∈ B := (hC4 q0 hq0_lt).2.2.2.1.mp hq0_fix
          have h_port_q0 : cpucSubPortOfArc crs (arcs.getD q0 0) = q0 :=
            ((hC5 _ h_in_B).2.2 q0 hq0_lt rfl).symm
          rw [h_port_q0]
          exact ⟨h_in_B, hq0_mem⟩

    exact ⟨hC8a, hC8b, hC8c, hC8d, hC8e, hC8f, hC8g, hC8h, hC8i, hC8j⟩

  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8⟩


theorem cpuc_ust_saddle_surgery_spec : ∀ (crs : PlanarDiagram) (cs : List Bool),
      IsSubCheckerboard crs cs → CpucUstOrbitSpec crs cs → CpucUstSurgerySpec crs :=
by
  intro crs cs _hSub hOrb
  let m := crs.length
  let B := subFrontier crs
  let col := subFrontierCol crs cs
  obtain ⟨_, _, _, hArcSpec, hBdryPort, hArcColInt, hArcColBdry, hForV⟩ := hOrb
  unfold CpucUstSurgerySpec
  dsimp only
  intro v r hv hr hvr
  let v' := v.set r true
  let p0 := 4 * r
  let p1 := 4 * r + 1
  let p2 := 4 * r + 2
  let p3 := 4 * r + 3
  let c0 := khPortColor cs p0
  have hv' : v'.length = m := by
    dsimp only [v']
    rw [List.length_set, hv]
  have hp0_lt : p0 < 4 * m := by omega
  have hp1_lt : p1 < 4 * m := by omega
  have hp2_lt : p2 < 4 * m := by omega
  have hp3_lt : p3 < 4 * m := by omega
  have hv'r : v'.getD r false = true := by
    dsimp only [v']
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
    rfl
  have hv'_other : ∀ k : ℕ, k ≠ r → v'.getD k false = v.getD k false := by
    intro k hkr
    dsimp only [v']
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hkr.symm]

  
  have h_bool_ne : ∀ b1 b2 : Bool, b1 ≠ b2 → b1 = !b2 := by
    intro b1 b2 hne; cases b1 <;> cases b2 <;> first | rfl | exact absurd rfl hne
  have h_col_step : ∀ q p : ℕ, q / 4 = p / 4 → q % 2 = 1 - p % 2 →
      khPortColor cs q = !khPortColor cs p := by
    intro q p hdiv hmod
    unfold khPortColor
    rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with hp0 | hp1
    · have hq1 : q % 2 = 1 := by omega
      rw [hdiv, hp0, hq1]
      cases cs.getD (p / 4) false <;> rfl
    · have hq0 : q % 2 = 0 := by omega
      rw [hdiv, hp1, hq0]
      cases cs.getD (p / 4) false <;> rfl
  have h_res_div_mod : ∀ (w : List Bool) (p : ℕ),
      (sigmaResFlat w p) / 4 = p / 4 ∧ (sigmaResFlat w p) % 2 = 1 - p % 2 := by
    intro w p
    unfold sigmaResFlat
    dsimp only
    rcases (by omega : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3) with h | h | h | h <;>
      cases w.getD (p / 4) false <;> simp [h] <;> omega
  have h_res_col : ∀ (w : List Bool) (p : ℕ),
      khPortColor cs (sigmaResFlat w p) = !khPortColor cs p :=
    fun w p => h_col_step _ p (h_res_div_mod w p).1 (h_res_div_mod w p).2
  have h_res_v : sigmaResFlat v p0 = p1 ∧ sigmaResFlat v p1 = p0 ∧
      sigmaResFlat v p2 = p3 ∧ sigmaResFlat v p3 = p2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold sigmaResFlat; dsimp only [p0, p1]
      rw [show (4 * r) / 4 = r by omega, show (4 * r) % 4 = 0 by omega, hvr]; simp
    · unfold sigmaResFlat; dsimp only [p0, p1]
      rw [show (4 * r + 1) / 4 = r by omega, show (4 * r + 1) % 4 = 1 by omega, hvr]; simp
    · unfold sigmaResFlat; dsimp only [p2, p3]
      rw [show (4 * r + 2) / 4 = r by omega, show (4 * r + 2) % 4 = 2 by omega, hvr]; simp
    · unfold sigmaResFlat; dsimp only [p2, p3]
      rw [show (4 * r + 3) / 4 = r by omega, show (4 * r + 3) % 4 = 3 by omega, hvr]; simp
  have h_res_v' : sigmaResFlat v' p0 = p3 ∧ sigmaResFlat v' p3 = p0 ∧
      sigmaResFlat v' p1 = p2 ∧ sigmaResFlat v' p2 = p1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold sigmaResFlat; dsimp only [p0, p3]
      rw [show (4 * r) / 4 = r by omega, show (4 * r) % 4 = 0 by omega, hv'r]; simp
    · unfold sigmaResFlat; dsimp only [p0, p3]
      rw [show (4 * r + 3) / 4 = r by omega, show (4 * r + 3) % 4 = 3 by omega, hv'r]; simp
    · unfold sigmaResFlat; dsimp only [p1, p2]
      rw [show (4 * r + 1) / 4 = r by omega, show (4 * r + 1) % 4 = 1 by omega, hv'r]; simp
    · unfold sigmaResFlat; dsimp only [p1, p2]
      rw [show (4 * r + 2) / 4 = r by omega, show (4 * r + 2) % 4 = 2 by omega, hv'r]; simp
  have h_res_eq : ∀ x : ℕ, x / 4 ≠ r → sigmaResFlat v' x = sigmaResFlat v x := by
    intro x hxr
    unfold sigmaResFlat
    dsimp only
    rw [hv'_other (x / 4) hxr]
  have hp2_col : khPortColor cs p2 = c0 := by
    unfold khPortColor
    dsimp only [c0, khPortColor, p0, p2]
    rw [show (4 * r + 2) / 4 = r by omega, show (4 * r) / 4 = r by omega,
        show (4 * r + 2) % 2 = 0 by omega, show (4 * r) % 2 = 0 by omega]
  have hp1_col : khPortColor cs p1 = !c0 := by
    rw [← h_res_v.1, h_res_col]
  have hp3_col : khPortColor cs p3 = !c0 := by
    rw [← h_res_v.2.2.1, h_res_col, hp2_col]
  have h_four_cases : ∀ x : ℕ, x / 4 = r → x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 := by
    intro x hxr; dsimp only [p0, p1, p2, p3]; omega
  have h_res_swap_nc0 : ∀ u : ℕ, khPortColor cs u = !c0 →
      sigmaResFlat v' u = Equiv.swap p0 p2 (sigmaResFlat v u) := by
    intro u hu_col
    by_cases hur : u / 4 = r
    · rcases h_four_cases u hur with rfl | rfl | rfl | rfl
      · exfalso; change c0 = !c0 at hu_col; cases c0 <;> simp at hu_col
      · rw [h_res_v'.2.2.1, h_res_v.2.1, Equiv.swap_apply_left]
      · exfalso; rw [hp2_col] at hu_col; cases c0 <;> simp at hu_col
      · rw [h_res_v'.2.1, h_res_v.2.2.2, Equiv.swap_apply_right]
    · rw [h_res_eq u hur]
      have hdiv : (sigmaResFlat v u) / 4 ≠ r := by
        rw [(h_res_div_mod v u).1]; exact hur
      have hne0 : sigmaResFlat v u ≠ p0 := fun h => hdiv (by rw [h]; omega)
      have hne2 : sigmaResFlat v u ≠ p2 := fun h => hdiv (by rw [h]; omega)
      exact (Equiv.swap_apply_of_ne_of_ne hne0 hne2).symm

  
  have h_same_iff : ∀ (w : List Bool) (p q : ℕ),
      sameCircleFlat crs w p q = true ↔ q ∈ circleOfFlat crs w p :=
    fun _ _ _ => List.contains_iff_mem
  have h_mem_symm : ∀ (w : List Bool), w.length = m → ∀ p < 4 * m, ∀ q ∈ circleOfFlat crs w p,
      q < 4 * m ∧ p ∈ circleOfFlat crs w q := by
    intro w hw p hp q hq_in
    obtain ⟨hResC, hSymm, _, _, _, _, _, _, _, _⟩ := hForV w hw
    have hq_lt : q < 4 * m := ((hResC p hp).2.2.2.2.2.1 q hq_in).1
    refine ⟨hq_lt, (h_same_iff w q p).mp ?_⟩
    rw [hSymm q p hq_lt hp]
    exact (h_same_iff w p q).mpr hq_in
  have h_mem_trans : ∀ (w : List Bool), w.length = m → ∀ p < 4 * m,
      ∀ q ∈ circleOfFlat crs w p, ∀ u ∈ circleOfFlat crs w q, u ∈ circleOfFlat crs w p := by
    intro w hw p hp q hq_in u hu_in
    obtain ⟨_, _, hTrans, _, _, _, _, _, _, _⟩ := hForV w hw
    exact (h_same_iff w p u).mp
      (hTrans p q u hp ((h_same_iff w p q).mpr hq_in) ((h_same_iff w q u).mpr hu_in))
  have h_same_orbit_iff : ∀ (w : List Bool), w.length = m → ∀ p < 4 * m,
      ∀ q ∈ circleOfFlat crs w p, ∀ x : ℕ, x ∈ circleOfFlat crs w q ↔ x ∈ circleOfFlat crs w p := by
    intro w hw p hp q hq_in x
    obtain ⟨hq_lt, hp_in⟩ := h_mem_symm w hw p hp q hq_in
    exact ⟨fun hx => h_mem_trans w hw p hp q hq_in x hx,
           fun hx => h_mem_trans w hw q hq_lt p hp_in x hx⟩
  have h_diff_orbit_disj : ∀ (w : List Bool), w.length = m → ∀ p < 4 * m, ∀ q < 4 * m,
      sameCircleFlat crs w p q = false →
      ∀ x : ℕ, x ∈ circleOfFlat crs w p → x ∈ circleOfFlat crs w q → False := by
    intro w hw p hp q hq hfalse x hxp hxq
    obtain ⟨hx_lt, hqx⟩ := h_mem_symm w hw q hq x hxq
    have hqp : q ∈ circleOfFlat crs w p := h_mem_trans w hw p hp x hxp q hqx
    have htrue : sameCircleFlat crs w p q = true := (h_same_iff w p q).mpr hqp
    rw [hfalse] at htrue
    cases htrue

  obtain ⟨hResC_v, _, _, _, _, _, _, _, hMatch_v, hOpenBdry_v⟩ := hForV v hv
  obtain ⟨hResC_v', _, _, _, _, _, _, _, hMatch_v', _⟩ := hForV v' hv'

  
  let P_act : ℕ → Prop := fun x => x ∈ circleOfFlat crs v p0 ∨ x ∈ circleOfFlat crs v p2
  let T_act : ℕ → Prop := fun x => x ∈ circleOfFlat crs v' p0 ∨ x ∈ circleOfFlat crs v' p1
  have h_four_P : p0 ∈ ({x | P_act x} : _root_.Set ℕ) ∧ p1 ∈ ({x | P_act x} : _root_.Set ℕ) ∧
      p2 ∈ ({x | P_act x} : _root_.Set ℕ) ∧ p3 ∈ ({x | P_act x} : _root_.Set ℕ) := by
    have hp0_in := (hResC_v p0 hp0_lt).2.2.2.2.1
    have hp2_in := (hResC_v p2 hp2_lt).2.2.2.2.1
    have hp1_in : p1 ∈ circleOfFlat crs v p0 := by
      rw [← h_res_v.1]; exact ((hResC_v p0 hp0_lt).2.2.2.2.2.1 p0 hp0_in).2.2
    have hp3_in : p3 ∈ circleOfFlat crs v p2 := by
      rw [← h_res_v.2.2.1]; exact ((hResC_v p2 hp2_lt).2.2.2.2.2.1 p2 hp2_in).2.2
    exact ⟨Or.inl hp0_in, Or.inl hp1_in, Or.inr hp2_in, Or.inr hp3_in⟩
  have h_four_T : p0 ∈ ({x | T_act x} : _root_.Set ℕ) ∧ p1 ∈ ({x | T_act x} : _root_.Set ℕ) ∧
      p2 ∈ ({x | T_act x} : _root_.Set ℕ) ∧ p3 ∈ ({x | T_act x} : _root_.Set ℕ) := by
    have hp0_in := (hResC_v' p0 hp0_lt).2.2.2.2.1
    have hp1_in := (hResC_v' p1 hp1_lt).2.2.2.2.1
    have hp3_in : p3 ∈ circleOfFlat crs v' p0 := by
      rw [← h_res_v'.1]; exact ((hResC_v' p0 hp0_lt).2.2.2.2.2.1 p0 hp0_in).2.2
    have hp2_in : p2 ∈ circleOfFlat crs v' p1 := by
      rw [← h_res_v'.2.2.1]; exact ((hResC_v' p1 hp1_lt).2.2.2.2.2.1 p1 hp1_in).2.2
    exact ⟨Or.inl hp0_in, Or.inr hp1_in, Or.inr hp2_in, Or.inl hp3_in⟩
  have h_T_eq_P : ∀ x : ℕ, T_act x ↔ P_act x := by
    have hP_cl : ∀ x ∈ ({z | P_act z} : _root_.Set ℕ), x < 4 * m →
        sigmaArcFlat crs x ∈ ({z | P_act z} : _root_.Set ℕ) ∧
        sigmaResFlat v' x ∈ ({z | P_act z} : _root_.Set ℕ) := by
      intro x hx _
      constructor
      · rcases hx with hx0 | hx2
        · exact Or.inl ((hResC_v p0 hp0_lt).2.2.2.2.2.1 x hx0).2.1
        · exact Or.inr ((hResC_v p2 hp2_lt).2.2.2.2.2.1 x hx2).2.1
      · by_cases hxr : x / 4 = r
        · have hsr : (sigmaResFlat v' x) / 4 = r := by rw [(h_res_div_mod v' x).1, hxr]
          rcases h_four_cases _ hsr with h0 | h1 | h2 | h3
          · rw [h0]; exact h_four_P.1
          · rw [h1]; exact h_four_P.2.1
          · rw [h2]; exact h_four_P.2.2.1
          · rw [h3]; exact h_four_P.2.2.2
        · rw [h_res_eq x hxr]
          rcases hx with hx0 | hx2
          · exact Or.inl ((hResC_v p0 hp0_lt).2.2.2.2.2.1 x hx0).2.2
          · exact Or.inr ((hResC_v p2 hp2_lt).2.2.2.2.2.1 x hx2).2.2
    have hT_cl : ∀ x ∈ ({z | T_act z} : _root_.Set ℕ), x < 4 * m →
        sigmaArcFlat crs x ∈ ({z | T_act z} : _root_.Set ℕ) ∧
        sigmaResFlat v x ∈ ({z | T_act z} : _root_.Set ℕ) := by
      intro x hx _
      constructor
      · rcases hx with hx0 | hx1
        · exact Or.inl ((hResC_v' p0 hp0_lt).2.2.2.2.2.1 x hx0).2.1
        · exact Or.inr ((hResC_v' p1 hp1_lt).2.2.2.2.2.1 x hx1).2.1
      · by_cases hxr : x / 4 = r
        · have hsr : (sigmaResFlat v x) / 4 = r := by rw [(h_res_div_mod v x).1, hxr]
          rcases h_four_cases _ hsr with h0 | h1 | h2 | h3
          · rw [h0]; exact h_four_T.1
          · rw [h1]; exact h_four_T.2.1
          · rw [h2]; exact h_four_T.2.2.1
          · rw [h3]; exact h_four_T.2.2.2
        · rw [← h_res_eq x hxr]
          rcases hx with hx0 | hx1
          · exact Or.inl ((hResC_v' p0 hp0_lt).2.2.2.2.2.1 x hx0).2.2
          · exact Or.inr ((hResC_v' p1 hp1_lt).2.2.2.2.2.1 x hx1).2.2
    intro x
    constructor
    · rintro (hx0 | hx1)
      · exact (hResC_v' p0 hp0_lt).2.2.2.2.2.2 _ h_four_P.1 hP_cl x hx0
      · exact (hResC_v' p1 hp1_lt).2.2.2.2.2.2 _ h_four_P.2.1 hP_cl x hx1
    · rintro (hx0 | hx2)
      · exact (hResC_v p0 hp0_lt).2.2.2.2.2.2 _ h_four_T.1 hT_cl x hx0
      · exact (hResC_v p2 hp2_lt).2.2.2.2.2.2 _ h_four_T.2.2.1 hT_cl x hx2

  have h_passive : ∀ q < 4 * m, q ∉ circleOfFlat crs v p0 → q ∉ circleOfFlat crs v p2 →
      ∀ x : ℕ, x ∈ circleOfFlat crs v' q ↔ x ∈ circleOfFlat crs v q := by
    intro q hq hq0 hq2 x
    have hq_notP : ¬ P_act q := by rintro (h0 | h2); exact hq0 h0; exact hq2 h2
    have hq_notT : ¬ T_act q := fun hT => hq_notP ((h_T_eq_P q).mp hT)
    constructor
    · intro hx'
      refine (hResC_v' q hq).2.2.2.2.2.2 {z | z ∈ circleOfFlat crs v q}
        (hResC_v q hq).2.2.2.2.1 ?_ x hx'
      intro z hz _
      have hzr : z / 4 ≠ r := by
        intro heq
        obtain ⟨_, hqz⟩ := h_mem_symm v hv q hq z hz
        have hzP : P_act z := by
          rcases h_four_cases z heq with rfl | rfl | rfl | rfl
          · exact h_four_P.1
          · exact h_four_P.2.1
          · exact h_four_P.2.2.1
          · exact h_four_P.2.2.2
        apply hq_notP
        rcases hzP with hz0 | hz2
        · exact Or.inl (h_mem_trans v hv p0 hp0_lt z hz0 q hqz)
        · exact Or.inr (h_mem_trans v hv p2 hp2_lt z hz2 q hqz)
      rw [h_res_eq z hzr]
      exact ⟨((hResC_v q hq).2.2.2.2.2.1 z hz).2.1, ((hResC_v q hq).2.2.2.2.2.1 z hz).2.2⟩
    · intro hx
      refine (hResC_v q hq).2.2.2.2.2.2 {z | z ∈ circleOfFlat crs v' q}
        (hResC_v' q hq).2.2.2.2.1 ?_ x hx
      intro z hz' _
      have hzr : z / 4 ≠ r := by
        intro heq
        obtain ⟨_, hqz⟩ := h_mem_symm v' hv' q hq z hz'
        have hzT : T_act z := by
          rcases h_four_cases z heq with rfl | rfl | rfl | rfl
          · exact h_four_T.1
          · exact h_four_T.2.1
          · exact h_four_T.2.2.1
          · exact h_four_T.2.2.2
        apply hq_notT
        rcases hzT with hz0 | hz1
        · exact Or.inl (h_mem_trans v' hv' p0 hp0_lt z hz0 q hqz)
        · exact Or.inr (h_mem_trans v' hv' p1 hp1_lt z hz1 q hqz)
      rw [← h_res_eq z hzr]
      exact ⟨((hResC_v' q hq).2.2.2.2.2.1 z hz').2.1, ((hResC_v' q hq).2.2.2.2.2.1 z hz').2.2⟩

  
  have h_open_false_iff : ∀ (w : List Bool) (p : ℕ),
      cpucIsOpenOrbit crs w p = false ↔
        ∀ x ∈ circleOfFlat crs w p, sigmaArcFlat crs x ≠ x := by
    intro w p
    unfold cpucIsOpenOrbit
    rw [Bool.not_eq_false', List.all_eq_true]
    constructor
    · intro hall x hx heq
      have hb := hall x hx
      rw [heq, Nat.beq_refl] at hb
      cases hb
    · intro hall x hx
      cases hbeq : Nat.beq (sigmaArcFlat crs x) x
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hbeq) (hall x hx)
  have h_open_true_iff : ∀ (w : List Bool) (p : ℕ),
      cpucIsOpenOrbit crs w p = true ↔
        ∃ x ∈ circleOfFlat crs w p, sigmaArcFlat crs x = x := by
    intro w p
    constructor
    · intro htrue
      by_contra hnone
      have hfalse : cpucIsOpenOrbit crs w p = false :=
        (h_open_false_iff w p).mpr (fun x hx heq => hnone ⟨x, hx, heq⟩)
      rw [htrue] at hfalse
      cases hfalse
    · rintro ⟨x, hx, heq⟩
      cases ho : cpucIsOpenOrbit crs w p
      · exact absurd heq ((h_open_false_iff w p).mp ho x hx)
      · rfl

  have h_bdry_port_props : ∀ a ∈ B,
      cpucSubPortOfArc crs a < 4 * m ∧
      (diagramAllArcsFlat crs).getD (cpucSubPortOfArc crs a) 0 = a ∧
      sigmaArcFlat crs (cpucSubPortOfArc crs a) = cpucSubPortOfArc crs a ∧
      khPortColor cs (cpucSubPortOfArc crs a) = col a := by
    intro a haB
    obtain ⟨hpa_lt, hpa_arc, _⟩ := hBdryPort a haB
    have hpa_fix : sigmaArcFlat crs (cpucSubPortOfArc crs a) = cpucSubPortOfArc crs a :=
      (hArcSpec _ hpa_lt).2.2.2.1.mpr (by rw [hpa_arc]; exact haB)
    have hpa_col : khPortColor cs (cpucSubPortOfArc crs a) = col a := by
      have := hArcColBdry _ hpa_lt hpa_fix
      rw [hpa_arc] at this
      exact this.symm
    exact ⟨hpa_lt, hpa_arc, hpa_fix, hpa_col⟩

  have h_port_inj_on_B : ∀ a ∈ B, ∀ b ∈ B,
      cpucSubPortOfArc crs a = cpucSubPortOfArc crs b → a = b := by
    intro a ha b hb heq
    have ha_arc := (hBdryPort a ha).2.1
    have hb_arc := (hBdryPort b hb).2.1
    rw [heq] at ha_arc
    exact ha_arc.symm.trans hb_arc

  have h_partner_invol : ∀ (w : List Bool), w.length = m → ∀ a ∈ B,
      khPartner (cpucSubMatching crs w) (khPartner (cpucSubMatching crs w) a) = a := by
    intro w hw a haB
    obtain ⟨_, _, _, _, _, _, _, _, hMatchW, _⟩ := hForV w hw
    obtain ⟨hbB, hba, _, hpb_in, huniq_a⟩ := hMatchW a haB
    let b := khPartner (cpucSubMatching crs w) a
    obtain ⟨hcB, hcb, _, hpc_in, _⟩ := hMatchW b hbB
    let c := khPartner (cpucSubMatching crs w) b
    have hpa_lt := (h_bdry_port_props a haB).1
    have hpc_fix := (h_bdry_port_props c hcB).2.2.1
    have hpc_in_a : cpucSubPortOfArc crs c ∈ circleOfFlat crs w (cpucSubPortOfArc crs a) :=
      h_mem_trans w hw _ hpa_lt _ hpb_in _ hpc_in
    rcases (huniq_a _ hpc_in_a).mp hpc_fix with hca_port | hcb_port
    · exact h_port_inj_on_B c hcB a haB hca_port
    · exact absurd (h_port_inj_on_B c hcB b hbB hcb_port) hcb

  have h_partner_arc_eval : ∀ (w : List Bool), w.length = m → ∀ a ∈ B,
      cpucSubPartnerArc crs w a = khPartner (cpucSubMatching crs w) a := by
    intro w hw a haB
    obtain ⟨_, _, _, _, _, _, _, _, hMatchW, _⟩ := hForV w hw
    obtain ⟨hbB, hba, _, hpb_in, huniq_a⟩ := hMatchW a haB
    let b := khPartner (cpucSubMatching crs w) a
    let pa := cpucSubPortOfArc crs a
    let pb := cpucSubPortOfArc crs b
    have hpb_ne_pa : pb ≠ pa := fun heq => hba (h_port_inj_on_B b hbB a haB heq)
    have hpb_fix : sigmaArcFlat crs pb = pb := (h_bdry_port_props b hbB).2.2.1
    unfold cpucSubPartnerArc
    dsimp only
    let pred : ℕ → Bool := fun q => !Nat.beq q pa && Nat.beq (sigmaArcFlat crs q) q
    have hpred_pb : pred pb = true := by
      dsimp only [pred]
      rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · cases hbeq : Nat.beq pb pa
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hbeq) hpb_ne_pa
      · rw [hpb_fix]; exact Nat.beq_refl pb
    cases hfind : (circleOfFlat crs w pa).find? pred with
    | none =>
        exact absurd hpred_pb (List.find?_eq_none.mp hfind pb hpb_in)
    | some q =>
        have hq_in : q ∈ circleOfFlat crs w pa := List.mem_of_find?_eq_some hfind
        have hq_pred : pred q = true := List.find?_some hfind
        obtain ⟨hq_ne_b, hq_fix_b⟩ := (Bool.and_eq_true _ _).mp hq_pred
        have hq_ne_pa : q ≠ pa := by
          intro heq; subst heq; rw [Nat.beq_refl] at hq_ne_b; cases hq_ne_b
        have hq_fix : sigmaArcFlat crs q = q := Nat.eq_of_beq_eq_true hq_fix_b
        rcases (huniq_a q hq_in).mp hq_fix with rfl | hq_eq_pb
        · exact absurd rfl hq_ne_pa
        · dsimp only
          rw [hq_eq_pb]
          exact (h_bdry_port_props b hbB).2.1

  let M0 := cpucSubMatching crs v
  have h_matching_eq_of_bdry :
      (∀ a ∈ B, cpucSubPortOfArc crs (khPartner M0 a) ∈
        circleOfFlat crs v' (cpucSubPortOfArc crs a)) →
      cpucSubMatching crs v' = cpucSubMatching crs v := by
    intro h_keep
    have h_part_eq : ∀ a ∈ B, cpucSubPartnerArc crs v' a = cpucSubPartnerArc crs v a := by
      intro a haB
      rw [h_partner_arc_eval v' hv' a haB, h_partner_arc_eval v hv a haB]
      obtain ⟨hb0B, hb0_ne, _, _, _⟩ := hMatch_v a haB
      obtain ⟨hb1B, _, _, _, huniq_v'⟩ := hMatch_v' a haB
      let pa := cpucSubPortOfArc crs a
      let b0 := khPartner M0 a
      let pb0 := cpucSubPortOfArc crs b0
      have hpb0_ne : pb0 ≠ pa := fun heq => hb0_ne (h_port_inj_on_B b0 hb0B a haB heq)
      have hpb0_fix : sigmaArcFlat crs pb0 = pb0 := (h_bdry_port_props b0 hb0B).2.2.1
      have hpb0_in' : pb0 ∈ circleOfFlat crs v' pa := h_keep a haB
      rcases (huniq_v' pb0 hpb0_in').mp hpb0_fix with h_eq_pa | h_eq_pb1
      · exact absurd h_eq_pa hpb0_ne
      · exact (h_port_inj_on_B b0 hb0B (khPartner (cpucSubMatching crs v') a) hb1B h_eq_pb1).symm
    unfold cpucSubMatching
    dsimp only
    have h_filt : B.filter (fun a => Nat.blt a (cpucSubPartnerArc crs v' a)) =
        B.filter (fun a => Nat.blt a (cpucSubPartnerArc crs v a)) :=
      List.filter_congr (fun a haB => by rw [h_part_eq a haB])
    rw [h_filt]
    congr 1
    exact List.map_congr_left (fun a haF => by
      have haB : a ∈ B := (List.mem_filter.mp haF).1
      rw [h_part_eq a haB])

  
  have h_v_orbit_at_most_two_bdry : ∀ z < 4 * m,
      ∃ q1 q2 : ℕ, ∀ x ∈ circleOfFlat crs v z, sigmaArcFlat crs x = x → (x = q1 ∨ x = q2) := by
    intro z hz_lt
    cases ho : cpucIsOpenOrbit crs v z
    · refine ⟨0, 0, fun x hx hfix => ?_⟩
      exact absurd hfix ((h_open_false_iff v z).mp ho x hx)
    · obtain ⟨haB, hpa_in⟩ := hOpenBdry_v z hz_lt ho
      let a := cpucOrbitBdryArc crs v z
      let pa := cpucSubPortOfArc crs a
      let pb := cpucSubPortOfArc crs (khPartner M0 a)
      obtain ⟨_, _, _, _, huniq_a⟩ := hMatch_v a haB
      refine ⟨pa, pb, fun x hx hfix => ?_⟩
      have hx_in_pa : x ∈ circleOfFlat crs v pa :=
        (h_same_orbit_iff v hv z hz_lt pa hpa_in x).mpr hx
      exact (huniq_a x hx_in_pa).mp hfix

  
  have h_one_bdry_pair_orbit :
      ∀ (w : List Bool), w.length = m →
      ∀ (π : ℕ → ℕ) (U : _root_.Set ℕ) (z q1 q2 : ℕ),
        (∀ x < 4 * m, π x < 4 * m ∧ π (π x) = x) →
        (∀ x < 4 * m, sigmaArcFlat crs x ≠ x → π x = sigmaArcFlat crs x) →
        z ∈ U →
        (∀ x ∈ U, x < 4 * m) →
        (∀ x ∈ U, π x ∈ U ∧ sigmaResFlat w x ∈ U) →
        (∀ S : _root_.Set ℕ, z ∈ S →
          (∀ x ∈ S, x < 4 * m → π x ∈ S ∧ sigmaResFlat w x ∈ S) →
          ∀ x ∈ U, x ∈ S) →
        (∀ x ∈ U, sigmaArcFlat crs x = x → (x = q1 ∨ x = q2)) →
        ∀ x : ℕ, x ∈ circleOfFlat crs w z ↔ x ∈ U := by
    intro w hw π U z q1 q2 hπ_inv hπ_int hzU hU_lt hU_cl hU_min hU_bdry
    obtain ⟨hResCW, _, _, _, _, _, _, _, hMatchW, _⟩ := hForV w hw
    have hz_lt : z < 4 * m := hU_lt z hzU
    have h_sub : ∀ x ∈ circleOfFlat crs w z, x ∈ U := by
      refine (hResCW z hz_lt).2.2.2.2.2.2 U hzU ?_
      intro y hyU hy_lt
      refine ⟨?_, (hU_cl y hyU).2⟩
      by_cases hfix : sigmaArcFlat crs y = y
      · rw [hfix]; exact hyU
      · rw [← hπ_int y hy_lt hfix]; exact (hU_cl y hyU).1
    intro x
    refine ⟨h_sub x, ?_⟩
    intro hxU
    refine hU_min {u | u ∈ circleOfFlat crs w z} (hResCW z hz_lt).2.2.2.2.1 ?_ x hxU
    intro y hyS hy_lt
    refine ⟨?_, ((hResCW z hz_lt).2.2.2.2.2.1 y hyS).2.2⟩
    by_cases hfix : sigmaArcFlat crs y = y
    · by_contra hy'_notS
      let y' := π y
      have hyU : y ∈ U := h_sub y hyS
      have hy'U : y' ∈ U := (hU_cl y hyU).1
      have hy'_lt : y' < 4 * m := hU_lt y' hy'U
      have hne_y'_y : y' ≠ y := by
        intro heq; apply hy'_notS; change y' ∈ _; rw [heq]; exact hyS
      have hfix' : sigmaArcFlat crs y' = y' := by
        by_contra hne'
        have h1 : sigmaArcFlat crs y' = y := by
          rw [← hπ_int y' hy'_lt hne', (hπ_inv y hy_lt).2]
        have h2 : sigmaArcFlat crs (sigmaArcFlat crs y') = sigmaArcFlat crs y :=
          congrArg (sigmaArcFlat crs) h1
        rw [(hArcSpec y' hy'_lt).2.1, hfix] at h2
        exact hne_y'_y h2
      let a := (diagramAllArcsFlat crs).getD y 0
      have haB : a ∈ B := (hArcSpec y hy_lt).2.2.2.1.mp hfix
      have hy_pa : y = cpucSubPortOfArc crs a := (hBdryPort a haB).2.2 y hy_lt rfl
      obtain ⟨hbB, hba, _, hpb_in, _⟩ := hMatchW a haB
      let b := khPartner (cpucSubMatching crs w) a
      let pb := cpucSubPortOfArc crs b
      have hpb_ne_y : pb ≠ y := by
        rw [hy_pa]
        exact fun heq => hba (h_port_inj_on_B b hbB a haB heq)
      have hpb_fix : sigmaArcFlat crs pb = pb := (h_bdry_port_props b hbB).2.2.1
      have hpb_in_y : pb ∈ circleOfFlat crs w y := by rw [hy_pa]; exact hpb_in
      have hpbS : pb ∈ circleOfFlat crs w z := h_mem_trans w hw z hz_lt y hyS pb hpb_in_y
      have hpbU : pb ∈ U := h_sub pb hpbS
      have hne_y'_pb : y' ≠ pb := by
        intro heq; apply hy'_notS; change y' ∈ _; rw [heq]; exact hpbS
      rcases hU_bdry y hyU hfix with rfl | rfl <;>
        rcases hU_bdry pb hpbU hpb_fix with hpb1 | hpb2 <;>
        rcases hU_bdry y' hy'U hfix' with hy'1 | hy'2 <;>
        omega
    · rw [hπ_int y hy_lt hfix]
      exact ((hResCW z hz_lt).2.2.2.2.2.1 y hyS).2.1

  have h_cyclic_return_orbit :
      ∀ (w : List Bool), w.length = m →
      ∀ (π : ℕ → ℕ) (N : ℕ) (g : ℕ → ℕ),
        (∀ x < 4 * m, π x < 4 * m ∧ π (π x) = x) →
        1 ≤ N →
        (∀ t < N, g t < 4 * m) →
        (∀ t < N, sigmaResFlat w (π (g t)) = if t + 1 < N then g (t + 1) else g 0) →
        let Eg : _root_.Set ℕ := {x | ∃ t < N, g t = x}
        let Ug : _root_.Set ℕ := Eg ∪ (π '' Eg)
        g 0 ∈ Ug ∧
        (∀ x ∈ Ug, x < 4 * m) ∧
        (∀ x ∈ Ug, π x ∈ Ug ∧ sigmaResFlat w x ∈ Ug) ∧
        (∀ S : _root_.Set ℕ, g 0 ∈ S →
          (∀ x ∈ S, x < 4 * m → π x ∈ S ∧ sigmaResFlat w x ∈ S) →
          ∀ x ∈ Ug, x ∈ S) := by
    intro w hw π N g hπ_inv hN hg_lt hg_step Eg Ug
    obtain ⟨hResCW, _, _, _, _, _, _, _, _, _⟩ := hForV w hw
    refine ⟨Or.inl ⟨0, by omega, rfl⟩, ?_, ?_, ?_⟩
    · rintro x (⟨t, ht, rfl⟩ | ⟨y, ⟨t, ht, rfl⟩, rfl⟩)
      · exact hg_lt t ht
      · exact (hπ_inv (g t) (hg_lt t ht)).1
    · intro x hx
      constructor
      · rcases hx with hxE | ⟨y, ⟨t, ht, rfl⟩, rfl⟩
        · exact Or.inr ⟨x, hxE, rfl⟩
        · rw [(hπ_inv (g t) (hg_lt t ht)).2]
          exact Or.inl ⟨t, ht, rfl⟩
      · rcases hx with ⟨t, ht, rfl⟩ | ⟨y, ⟨t, ht, rfl⟩, rfl⟩
        · let t' := if t = 0 then N - 1 else t - 1
          have ht'_lt : t' < N := by dsimp [t']; split_ifs <;> omega
          have hstep_t' : sigmaResFlat w (π (g t')) = g t := by
            rw [hg_step t' ht'_lt]
            by_cases ht0 : t = 0
            · have hnlt : ¬ (t' + 1 < N) := by dsimp [t']; rw [if_pos ht0]; omega
              rw [if_neg hnlt, ht0]
            · have hlt' : t' + 1 < N := by dsimp [t']; rw [if_neg ht0]; omega
              have heq' : t' + 1 = t := by dsimp [t']; rw [if_neg ht0]; omega
              rw [if_pos hlt', heq']
          have hπ_lt : π (g t') < 4 * m := (hπ_inv (g t') (hg_lt t' ht'_lt)).1
          have hinv : sigmaResFlat w (g t) = π (g t') := by
            rw [← hstep_t']
            exact (hResCW _ hπ_lt).2.2.1
          rw [hinv]
          exact Or.inr ⟨g t', ⟨t', ht'_lt, rfl⟩, rfl⟩
        · rw [hg_step t ht]
          by_cases ht1 : t + 1 < N
          · rw [if_pos ht1]; exact Or.inl ⟨t + 1, ht1, rfl⟩
          · rw [if_neg ht1]; exact Or.inl ⟨0, by omega, rfl⟩
    · intro S h0S hS_cl
      have h_all_t : ∀ t : ℕ, t < N → g t ∈ S := by
        intro t
        induction t with
        | zero => exact fun _ => h0S
        | succ t iht =>
            intro ht1
            have hgtS : g t ∈ S := iht (by omega)
            have hgt_lt : g t < 4 * m := hg_lt t (by omega)
            have hπS : π (g t) ∈ S := (hS_cl (g t) hgtS hgt_lt).1
            have hπ_lt : π (g t) < 4 * m := (hπ_inv (g t) hgt_lt).1
            have hresS : sigmaResFlat w (π (g t)) ∈ S := (hS_cl (π (g t)) hπS hπ_lt).2
            rw [hg_step t (by omega), if_pos ht1] at hresS
            exact hresS
      rintro x (⟨t, ht, rfl⟩ | ⟨y, ⟨t, ht, rfl⟩, rfl⟩)
      · exact h_all_t t ht
      · exact (hS_cl (g t) (h_all_t t ht) (hg_lt t ht)).1

  
  let sigmaTilde : ℕ → ℕ := fun x =>
    if x < 4 * m ∧ sigmaArcFlat crs x = x then
      cpucSubPortOfArc crs (khPartner M0 ((diagramAllArcsFlat crs).getD x 0))
    else
      sigmaArcFlat crs x

  have hTilde_int : ∀ x < 4 * m, sigmaArcFlat crs x ≠ x → sigmaTilde x = sigmaArcFlat crs x := by
    intro x _ hne
    dsimp only [sigmaTilde]
    exact if_neg (fun h => hne h.2)

  have hTilde_props : ∀ x < 4 * m,
      sigmaTilde x < 4 * m ∧
      sigmaTilde (sigmaTilde x) = x ∧
      khPortColor cs (sigmaTilde x) = !khPortColor cs x ∧
      (∀ q < 4 * m, x ∈ circleOfFlat crs v q → sigmaTilde x ∈ circleOfFlat crs v q) := by
    intro x hx_lt
    by_cases hfix : sigmaArcFlat crs x = x
    · have hcond : x < 4 * m ∧ sigmaArcFlat crs x = x := ⟨hx_lt, hfix⟩
      have h_eq : sigmaTilde x =
          cpucSubPortOfArc crs (khPartner M0 ((diagramAllArcsFlat crs).getD x 0)) :=
        if_pos hcond
      let a := (diagramAllArcsFlat crs).getD x 0
      have haB : a ∈ B := (hArcSpec x hx_lt).2.2.2.1.mp hfix
      have hx_pa : x = cpucSubPortOfArc crs a := (hBdryPort a haB).2.2 x hx_lt rfl
      obtain ⟨hbB, _, hcol_ne, hpb_in, _⟩ := hMatch_v a haB
      let b := khPartner M0 a
      let pb := cpucSubPortOfArc crs b
      obtain ⟨hpb_lt, hpb_arc, hpb_fix, hpb_col⟩ := h_bdry_port_props b hbB
      have hT_pb : sigmaTilde pb = x := by
        dsimp only [sigmaTilde]
        rw [if_pos ⟨hpb_lt, hpb_fix⟩, hpb_arc, h_partner_invol v hv a haB, ← hx_pa]
      have hx_col : khPortColor cs x = col a := by
        rw [hx_pa]; exact (h_bdry_port_props a haB).2.2.2
      have hcol_flip : col b = !col a := h_bool_ne _ _ hcol_ne
      refine ⟨h_eq ▸ hpb_lt, ?_, ?_, ?_⟩
      · rw [h_eq]; exact hT_pb
      · rw [h_eq, hpb_col, hx_col, hcol_flip]
      · intro q hq hxq
        rw [h_eq]
        have hpb_in_x : pb ∈ circleOfFlat crs v x := by rw [hx_pa]; exact hpb_in
        exact h_mem_trans v hv q hq x hxq pb hpb_in_x
    · have h_eq : sigmaTilde x = sigmaArcFlat crs x := hTilde_int x hx_lt hfix
      let y := sigmaArcFlat crs x
      have hy_lt : y < 4 * m := (hArcSpec x hx_lt).1
      have hy_inv : sigmaArcFlat crs y = x := (hArcSpec x hx_lt).2.1
      have hy_nfix : sigmaArcFlat crs y ≠ y := by
        intro hyf
        have hxy : x = y := hy_inv.symm.trans hyf
        exact hfix (hxy ▸ hyf)
      refine ⟨h_eq ▸ hy_lt, ?_, ?_, ?_⟩
      · rw [h_eq, hTilde_int y hy_lt hy_nfix, hy_inv]
      · rw [h_eq]; exact hArcColInt x hx_lt hfix
      · intro q hq hxq
        rw [h_eq]
        exact ((hResC_v q hq).2.2.2.2.2.1 x hxq).2.1

  have hTilde_inv : ∀ x < 4 * m, sigmaTilde x < 4 * m ∧ sigmaTilde (sigmaTilde x) = x :=
    fun x hx => ⟨(hTilde_props x hx).1, (hTilde_props x hx).2.1⟩

  let tau0 : ℕ → ℕ := fun x => sigmaResFlat v (sigmaTilde x)
  let tau0Inv : ℕ → ℕ := fun x => sigmaTilde (sigmaResFlat v x)
  let tau1 : ℕ → ℕ := fun x => sigmaResFlat v' (sigmaTilde x)

  have h_tau0_props : ∀ x < 4 * m,
      tau0 x < 4 * m ∧
      khPortColor cs (tau0 x) = khPortColor cs x ∧
      tau0Inv (tau0 x) = x ∧
      (∀ q < 4 * m, x ∈ circleOfFlat crs v q → tau0 x ∈ circleOfFlat crs v q) := by
    intro x hx
    obtain ⟨hTx_lt, hTx_inv, hTx_col, hTx_orb⟩ := hTilde_props x hx
    refine ⟨(hResC_v _ hTx_lt).1, ?_, ?_, ?_⟩
    · dsimp only [tau0]
      rw [h_res_col, hTx_col, Bool.not_not]
    · dsimp only [tau0, tau0Inv]
      rw [(hResC_v _ hTx_lt).2.2.1, hTx_inv]
    · intro q hq hxq
      exact ((hResC_v q hq).2.2.2.2.2.1 _ (hTx_orb q hq hxq)).2.2

  have h_tau1_swap : ∀ x < 4 * m, khPortColor cs x = c0 →
      tau1 x = Equiv.swap p0 p2 (tau0 x) := by
    intro x hx hx_col
    dsimp only [tau1, tau0]
    have hTx_col : khPortColor cs (sigmaTilde x) = !c0 := by
      rw [(hTilde_props x hx).2.2.1, hx_col]
    exact h_res_swap_nc0 (sigmaTilde x) hTx_col

  have h_min_period_v : ∀ z < 4 * m, khPortColor cs z = c0 →
      ∃ Lz : ℕ,
        1 ≤ Lz ∧
        (tau0^[Lz]) z = z ∧
        (∀ d < Lz, 1 ≤ d → (tau0^[d]) z ≠ z) ∧
        (∀ t1 t2 : ℕ, t1 < t2 → t2 < Lz → (tau0^[t1]) z ≠ (tau0^[t2]) z) ∧
        (∀ t : ℕ, (tau0^[t]) z < 4 * m ∧ khPortColor cs ((tau0^[t]) z) = c0 ∧
          (tau0^[t]) z ∈ circleOfFlat crs v z) ∧
        (∀ x : ℕ, x ∈ circleOfFlat crs v z ↔
          (∃ t < Lz, (tau0^[t]) z = x) ∨
            (∃ y, (∃ t < Lz, (tau0^[t]) z = y) ∧ sigmaTilde y = x)) ∧
        (∀ x : ℕ, (x ∈ circleOfFlat crs v z ∧ khPortColor cs x = c0) ↔
          ∃ t < Lz, (tau0^[t]) z = x) := by
    intro z hz_lt hz_col
    have h_iter : ∀ t : ℕ,
        (tau0^[t]) z < 4 * m ∧
        khPortColor cs ((tau0^[t]) z) = c0 ∧
        (tau0^[t]) z ∈ circleOfFlat crs v z := by
      intro t
      induction t with
      | zero => exact ⟨hz_lt, hz_col, (hResC_v z hz_lt).2.2.2.2.1⟩
      | succ t iht =>
          rw [Function.iterate_succ_apply']
          obtain ⟨ht_lt, ht_col, ht_mem⟩ := iht
          obtain ⟨h1, h2, _, h4⟩ := h_tau0_props ((tau0^[t]) z) ht_lt
          exact ⟨h1, h2.trans ht_col, h4 z hz_lt ht_mem⟩
    have h_inj_iter : ∀ t1 d : ℕ,
        (tau0^[t1 + d]) z = (tau0^[t1]) z → (tau0^[d]) z = z := by
      intro t1 d heq
      induction t1 with
      | zero => simpa using heq
      | succ t1 iht =>
          apply iht
          have hadd : t1 + 1 + d = (t1 + d) + 1 := by omega
          rw [hadd, Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
          have h1 := (h_tau0_props _ (h_iter (t1 + d)).1).2.2.1
          have h2 := (h_tau0_props _ (h_iter t1).1).2.2.1
          rw [heq] at h1
          exact h1.symm.trans h2
    have h_ex_per : ∃ d : ℕ, 1 ≤ d ∧ (tau0^[d]) z = z := by
      have h_maps : _root_.Set.MapsTo (fun t => (tau0^[t]) z)
          ↑(Finset.range (4 * m + 1)) ↑(Finset.range (4 * m)) :=
        fun t _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (h_iter t).1)
      have h_lt_card : (Finset.range (4 * m)).card < (Finset.range (4 * m + 1)).card := by simp
      obtain ⟨t1, _, t2, _, hne, heq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to h_lt_card h_maps
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨t2 - t1, by omega, h_inj_iter t1 (t2 - t1) ?_⟩
        rw [show t1 + (t2 - t1) = t2 by omega]; exact heq.symm
      · refine ⟨t1 - t2, by omega, h_inj_iter t2 (t1 - t2) ?_⟩
        rw [show t2 + (t1 - t2) = t1 by omega]; exact heq
    let Lz := Nat.find h_ex_per
    have hLz_spec : 1 ≤ Lz ∧ (tau0^[Lz]) z = z := Nat.find_spec h_ex_per
    have hLz_min : ∀ d < Lz, 1 ≤ d → (tau0^[d]) z ≠ z :=
      fun d hd hd1 heq => Nat.find_min h_ex_per hd ⟨hd1, heq⟩
    have hLz_dist : ∀ t1 t2 : ℕ, t1 < t2 → t2 < Lz → (tau0^[t1]) z ≠ (tau0^[t2]) z := by
      intro t1 t2 h12 h2L heq
      have hsum : t1 + (t2 - t1) = t2 := by omega
      rw [← hsum] at heq
      exact hLz_min (t2 - t1) (by omega) (by omega) (h_inj_iter t1 (t2 - t1) heq.symm)
    have hg_step : ∀ t < Lz,
        sigmaResFlat v (sigmaTilde ((tau0^[t]) z)) =
          if t + 1 < Lz then (tau0^[t + 1]) z else (tau0^[0]) z := by
      intro t ht
      change tau0 ((tau0^[t]) z) = _
      rw [← Function.iterate_succ_apply' tau0 t z, Nat.succ_eq_add_one]
      by_cases ht1 : t + 1 < Lz
      · rw [if_pos ht1]
      · rw [if_neg ht1, show t + 1 = Lz by omega, hLz_spec.2]; rfl
    obtain ⟨hzU, _, hU_cl, hU_min⟩ :=
      h_cyclic_return_orbit v hv sigmaTilde Lz (fun t => (tau0^[t]) z)
        hTilde_inv hLz_spec.1 (fun t _ => (h_iter t).1) hg_step
    have h_orb_iff : ∀ x : ℕ, x ∈ circleOfFlat crs v z ↔
        (∃ t < Lz, (tau0^[t]) z = x) ∨
          (∃ y, (∃ t < Lz, (tau0^[t]) z = y) ∧ sigmaTilde y = x) := by
      intro x
      constructor
      · intro hxz
        refine (hResC_v z hz_lt).2.2.2.2.2.2 _ hzU ?_ x hxz
        intro u hu hu_lt
        refine ⟨?_, (hU_cl u hu).2⟩
        by_cases hfix : sigmaArcFlat crs u = u
        · rw [hfix]; exact hu
        · rw [← hTilde_int u hu_lt hfix]; exact (hU_cl u hu).1
      · intro hxU
        refine hU_min {u | u ∈ circleOfFlat crs v z} (hResC_v z hz_lt).2.2.2.2.1 ?_ x hxU
        intro u huS hu_lt
        exact ⟨(hTilde_props u hu_lt).2.2.2 z hz_lt huS, ((hResC_v z hz_lt).2.2.2.2.2.1 u huS).2.2⟩
    have h_c0_iff : ∀ x : ℕ, (x ∈ circleOfFlat crs v z ∧ khPortColor cs x = c0) ↔
        ∃ t < Lz, (tau0^[t]) z = x := by
      intro x
      constructor
      · rintro ⟨hxz, hx_col⟩
        rcases (h_orb_iff x).mp hxz with hO | ⟨y, ⟨t, ht, rfl⟩, rfl⟩
        · exact hO
        · exfalso
          have hcolT : khPortColor cs (sigmaTilde ((tau0^[t]) z)) = !c0 := by
            rw [(hTilde_props _ (h_iter t).1).2.2.1, (h_iter t).2.1]
          rw [hx_col] at hcolT
          cases c0 <;> simp at hcolT
      · rintro ⟨t, _, rfl⟩
        exact ⟨(h_iter t).2.2, (h_iter t).2.1⟩
    exact ⟨Lz, hLz_spec.1, hLz_spec.2, hLz_min, hLz_dist, h_iter, h_orb_iff, h_c0_iff⟩

  refine ⟨h_passive, ?_, ?_⟩
  · 
    intro h_disj
    have h_v02_disj : ∀ x : ℕ, x ∈ circleOfFlat crs v p0 → x ∈ circleOfFlat crs v p2 → False :=
      h_diff_orbit_disj v hv p0 hp0_lt p2 hp2_lt h_disj
    obtain ⟨L0, hL0_pos, hL0_per, hL0_min, hL0_dist, hL0_iter, hL0_orb, hL0_c0⟩ :=
      h_min_period_v p0 hp0_lt rfl
    obtain ⟨L2, hL2_pos, hL2_per, hL2_min, hL2_dist, hL2_iter, hL2_orb, hL2_c0⟩ :=
      h_min_period_v p2 hp2_lt hp2_col
    refine ⟨?_, ?_⟩
    · 
      intro h_not_both
      let N_M := L0 + L2
      let g_M : ℕ → ℕ := fun t => if t < L0 then (tau0^[t]) p0 else (tau0^[t - L0]) p2
      have hgM_0 : g_M 0 = p0 := by
        dsimp only [g_M]; rw [if_pos (by omega : 0 < L0)]; rfl
      have hgM_lt : ∀ t < N_M, g_M t < 4 * m := by
        intro t _; dsimp only [g_M]; split_ifs
        · exact (hL0_iter t).1
        · exact (hL2_iter (t - L0)).1
      have hgM_step : ∀ t < N_M,
          sigmaResFlat v' (sigmaTilde (g_M t)) = if t + 1 < N_M then g_M (t + 1) else g_M 0 := by
        intro t ht
        change tau1 (g_M t) = _
        by_cases ht0 : t < L0
        · have hgm_eq : g_M t = (tau0^[t]) p0 := if_pos ht0
          have ht1_lt_N : t + 1 < N_M := by dsimp [N_M]; omega
          rw [hgm_eq, if_pos ht1_lt_N, h_tau1_swap _ (hL0_iter t).1 (hL0_iter t).2.1,
              ← Function.iterate_succ_apply' tau0 t p0, Nat.succ_eq_add_one]
          by_cases ht1 : t + 1 < L0
          · have hne0 : (tau0^[t + 1]) p0 ≠ p0 := hL0_min (t + 1) ht1 (by omega)
            have hne2 : (tau0^[t + 1]) p0 ≠ p2 := fun heq =>
              h_v02_disj p2 (heq ▸ (hL0_iter (t + 1)).2.2) (hResC_v p2 hp2_lt).2.2.2.2.1
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne2]
            dsimp only [g_M]; rw [if_pos ht1]
          · have heqL0 : t + 1 = L0 := by omega
            rw [heqL0, hL0_per, Equiv.swap_apply_left]
            dsimp only [g_M]; rw [if_neg (by omega), Nat.sub_self]; rfl
        · let s := t - L0
          have hs_lt : s < L2 := by dsimp [s, N_M] at *; omega
          have hgm_eq : g_M t = (tau0^[s]) p2 := if_neg ht0
          rw [hgm_eq, h_tau1_swap _ (hL2_iter s).1 (hL2_iter s).2.1,
              ← Function.iterate_succ_apply' tau0 s p2, Nat.succ_eq_add_one]
          by_cases ht1 : t + 1 < N_M
          · have hs1_lt : s + 1 < L2 := by dsimp [s, N_M] at *; omega
            have hne0 : (tau0^[s + 1]) p2 ≠ p0 := fun heq =>
              h_v02_disj p0 (hResC_v p0 hp0_lt).2.2.2.2.1 (heq ▸ (hL2_iter (s + 1)).2.2)
            have hne2 : (tau0^[s + 1]) p2 ≠ p2 := hL2_min (s + 1) hs1_lt (by omega)
            rw [if_pos ht1, Equiv.swap_apply_of_ne_of_ne hne0 hne2]
            dsimp only [g_M]
            rw [if_neg (by omega), show t + 1 - L0 = s + 1 by omega]
          · have hs1_eq : s + 1 = L2 := by dsimp [s, N_M] at *; omega
            rw [if_neg ht1, hs1_eq, hL2_per, Equiv.swap_apply_right, hgM_0]
      obtain ⟨hzM_U, hUM_lt, hUM_cl, hUM_min⟩ :=
        h_cyclic_return_orbit v' hv' sigmaTilde N_M g_M
          hTilde_inv (by dsimp [N_M]; omega) hgM_lt hgM_step
      let E_M : _root_.Set ℕ := {x | ∃ t < N_M, g_M t = x}
      let U_M : _root_.Set ℕ := E_M ∪ (sigmaTilde '' E_M)
      have hEM_iff : ∀ x : ℕ, x ∈ E_M ↔
          (∃ t < L0, (tau0^[t]) p0 = x) ∨ (∃ s < L2, (tau0^[s]) p2 = x) := by
        intro x
        constructor
        · rintro ⟨t, ht, rfl⟩
          dsimp only [g_M]
          by_cases ht0 : t < L0
          · rw [if_pos ht0]; exact Or.inl ⟨t, ht0, rfl⟩
          · rw [if_neg ht0]; exact Or.inr ⟨t - L0, by dsimp [N_M] at ht; omega, rfl⟩
        · rintro (⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩)
          · exact ⟨t, by dsimp [N_M]; omega, if_pos ht⟩
          · refine ⟨L0 + s, by dsimp [N_M]; omega, ?_⟩
            dsimp only [g_M]
            rw [if_neg (by omega), show L0 + s - L0 = s by omega]
      have hUM_iff : ∀ x : ℕ, x ∈ U_M ↔
          x ∈ circleOfFlat crs v p0 ∨ x ∈ circleOfFlat crs v p2 := by
        intro x
        rw [hL0_orb x, hL2_orb x]
        change (x ∈ E_M ∨ ∃ y, y ∈ E_M ∧ sigmaTilde y = x) ↔ _
        rw [hEM_iff x]
        constructor
        · rintro ((h0 | h2) | ⟨y, hyE, rfl⟩)
          · exact Or.inl (Or.inl h0)
          · exact Or.inr (Or.inl h2)
          · rcases (hEM_iff y).mp hyE with h0 | h2
            · exact Or.inl (Or.inr ⟨y, h0, rfl⟩)
            · exact Or.inr (Or.inr ⟨y, h2, rfl⟩)
        · rintro ((h0 | ⟨y, h0, rfl⟩) | (h2 | ⟨y, h2, rfl⟩))
          · exact Or.inl (Or.inl h0)
          · exact Or.inr ⟨y, (hEM_iff y).mpr (Or.inl h0), rfl⟩
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨y, (hEM_iff y).mpr (Or.inr h2), rfl⟩
      have hUM_bdry : ∃ q1 q2 : ℕ, ∀ x ∈ U_M, sigmaArcFlat crs x = x → (x = q1 ∨ x = q2) := by
        rcases Bool.and_eq_false_iff.mp h_not_both with ho0 | ho2
        · obtain ⟨q1, q2, hq2⟩ := h_v_orbit_at_most_two_bdry p2 hp2_lt
          refine ⟨q1, q2, fun x hxU hfix => ?_⟩
          rcases (hUM_iff x).mp hxU with hx0 | hx2
          · exact absurd hfix ((h_open_false_iff v p0).mp ho0 x hx0)
          · exact hq2 x hx2 hfix
        · obtain ⟨q1, q2, hq0⟩ := h_v_orbit_at_most_two_bdry p0 hp0_lt
          refine ⟨q1, q2, fun x hxU hfix => ?_⟩
          rcases (hUM_iff x).mp hxU with hx0 | hx2
          · exact hq0 x hx0 hfix
          · exact absurd hfix ((h_open_false_iff v p2).mp ho2 x hx2)
      obtain ⟨q1, q2, hUM_q12⟩ := hUM_bdry
      have hp0_UM : p0 ∈ U_M := hgM_0 ▸ hzM_U
      have hUM_min' : ∀ S : _root_.Set ℕ, p0 ∈ S →
          (∀ x ∈ S, x < 4 * m → sigmaTilde x ∈ S ∧ sigmaResFlat v' x ∈ S) →
          ∀ x ∈ U_M, x ∈ S := by
        intro S hp0S hS_cl
        exact hUM_min S (hgM_0.symm ▸ hp0S) hS_cl
      have h_v'0_eq : ∀ x : ℕ, x ∈ circleOfFlat crs v' p0 ↔
          x ∈ circleOfFlat crs v p0 ∨ x ∈ circleOfFlat crs v p2 := by
        intro x
        rw [h_one_bdry_pair_orbit v' hv' sigmaTilde U_M p0 q1 q2
              hTilde_inv hTilde_int hp0_UM hUM_lt hUM_cl hUM_min' hUM_q12 x,
            hUM_iff x]
      have h_match_eq : cpucSubMatching crs v' = cpucSubMatching crs v := by
        apply h_matching_eq_of_bdry
        intro a haB
        obtain ⟨_, _, _, hpb_in, _⟩ := hMatch_v a haB
        let pa := cpucSubPortOfArc crs a
        let pb := cpucSubPortOfArc crs (khPartner M0 a)
        have hpa_lt : pa < 4 * m := (h_bdry_port_props a haB).1
        by_cases hpa_act : pa ∈ circleOfFlat crs v p0 ∨ pa ∈ circleOfFlat crs v p2
        · have hpb_act : pb ∈ circleOfFlat crs v p0 ∨ pb ∈ circleOfFlat crs v p2 := by
            rcases hpa_act with h0 | h2
            · exact Or.inl (h_mem_trans v hv p0 hp0_lt pa h0 pb hpb_in)
            · exact Or.inr (h_mem_trans v hv p2 hp2_lt pa h2 pb hpb_in)
          have hpa_v' : pa ∈ circleOfFlat crs v' p0 := (h_v'0_eq pa).mpr hpa_act
          have hpb_v' : pb ∈ circleOfFlat crs v' p0 := (h_v'0_eq pb).mpr hpb_act
          exact (h_same_orbit_iff v' hv' p0 hp0_lt pa hpa_v' pb).mpr hpb_v'
        · push_neg at hpa_act
          exact (h_passive pa hpa_lt hpa_act.1 hpa_act.2 pb).mpr hpb_in
      exact ⟨h_match_eq, h_v'0_eq⟩
    · 
      intro h_both
      obtain ⟨ho0, ho2⟩ := (Bool.and_eq_true _ _).mp h_both
      have h_norm_bdry : ∀ z < 4 * m, cpucIsOpenOrbit crs v z = true →
          ∃ azp azm : ℕ,
            let qzp := cpucSubPortOfArc crs azp
            let qzm := cpucSubPortOfArc crs azm
            azp ∈ B ∧ azm ∈ B ∧
            khPartner M0 azp = azm ∧ khPartner M0 azm = azp ∧
            qzp < 4 * m ∧ qzm < 4 * m ∧
            sigmaArcFlat crs qzp = qzp ∧ sigmaArcFlat crs qzm = qzm ∧
            khPortColor cs qzp = c0 ∧ khPortColor cs qzm = !c0 ∧
            sigmaTilde qzp = qzm ∧ sigmaTilde qzm = qzp ∧
            qzp ∈ circleOfFlat crs v z ∧ qzm ∈ circleOfFlat crs v z ∧
            (∀ x ∈ circleOfFlat crs v z, sigmaArcFlat crs x = x ↔ (x = qzp ∨ x = qzm)) := by
        intro z hz_lt hoz
        obtain ⟨hαB, hpα_in⟩ := hOpenBdry_v z hz_lt hoz
        let αz := cpucOrbitBdryArc crs v z
        let βz := khPartner M0 αz
        obtain ⟨hβB, _, hcol_ne, hpβ_in, huniq_α⟩ := hMatch_v αz hαB
        have hβ_inv : khPartner M0 βz = αz := h_partner_invol v hv αz hαB
        have hpβ_in_z : cpucSubPortOfArc crs βz ∈ circleOfFlat crs v z :=
          h_mem_trans v hv z hz_lt _ hpα_in _ hpβ_in
        have hcol_flip : col βz = !col αz := h_bool_ne _ _ hcol_ne
        have h_mk_tilde : ∀ u w_arc : ℕ, u ∈ B → khPartner M0 u = w_arc →
            sigmaTilde (cpucSubPortOfArc crs u) = cpucSubPortOfArc crs w_arc := by
          intro u w_arc huB hpart
          obtain ⟨hpu_lt, hpu_arc, hpu_fix, _⟩ := h_bdry_port_props u huB
          dsimp only [sigmaTilde]
          rw [if_pos ⟨hpu_lt, hpu_fix⟩, hpu_arc, hpart]
        by_cases hα_c0 : col αz = c0
        · refine ⟨αz, βz, hαB, hβB, rfl, hβ_inv,
                  (h_bdry_port_props αz hαB).1, (h_bdry_port_props βz hβB).1,
                  (h_bdry_port_props αz hαB).2.2.1, (h_bdry_port_props βz hβB).2.2.1,
                  (h_bdry_port_props αz hαB).2.2.2.trans hα_c0,
                  (h_bdry_port_props βz hβB).2.2.2.trans (hcol_flip.trans (congrArg Bool.not hα_c0)),
                  h_mk_tilde αz βz hαB rfl, h_mk_tilde βz αz hβB hβ_inv,
                  hpα_in, hpβ_in_z, ?_⟩
          intro x hx_z
          rw [← h_same_orbit_iff v hv z hz_lt _ hpα_in x] at hx_z
          exact huniq_α x hx_z
        · have hα_nc0 : col αz = !c0 := h_bool_ne _ _ hα_c0
          have hβ_c0 : col βz = c0 := by rw [hcol_flip, hα_nc0, Bool.not_not]
          refine ⟨βz, αz, hβB, hαB, hβ_inv, rfl,
                  (h_bdry_port_props βz hβB).1, (h_bdry_port_props αz hαB).1,
                  (h_bdry_port_props βz hβB).2.2.1, (h_bdry_port_props αz hαB).2.2.1,
                  (h_bdry_port_props βz hβB).2.2.2.trans hβ_c0,
                  (h_bdry_port_props αz hαB).2.2.2.trans hα_nc0,
                  h_mk_tilde βz αz hβB hβ_inv, h_mk_tilde αz βz hαB rfl,
                  hpβ_in_z, hpα_in, ?_⟩
          intro x hx_z
          rw [← h_same_orbit_iff v hv z hz_lt _ hpα_in x] at hx_z
          rw [huniq_α x hx_z, or_comm]

      obtain ⟨a0p, a0m, ha0pB, ha0mB, hpart0p, hpart0m, hq0p_lt, hq0m_lt,
              hq0p_fix, hq0m_fix, hq0p_col, hq0m_col, hq0p_tilde, _,
              hq0p_in0, hq0m_in0, huniq0⟩ := h_norm_bdry p0 hp0_lt ho0
      obtain ⟨a2p, a2m, ha2pB, ha2mB, hpart2p, hpart2m, hq2p_lt, hq2m_lt,
              hq2p_fix, hq2m_fix, hq2p_col, hq2m_col, hq2p_tilde, _,
              hq2p_in2, hq2m_in2, huniq2⟩ := h_norm_bdry p2 hp2_lt ho2
      let q0p := cpucSubPortOfArc crs a0p
      let q0m := cpucSubPortOfArc crs a0m
      let q2p := cpucSubPortOfArc crs a2p
      let q2m := cpucSubPortOfArc crs a2m

      obtain ⟨i, hi_lt, hi_eq⟩ := (hL0_c0 q0p).mp ⟨hq0p_in0, hq0p_col⟩
      obtain ⟨j, hj_lt, hj_eq⟩ := (hL2_c0 q2p).mp ⟨hq2p_in2, hq2p_col⟩

      
      let α : ℕ → ℕ := Equiv.swap q0m q2m
      let sigmaHat : ℕ → ℕ := fun x => α (sigmaTilde (α x))
      let tau1Hat : ℕ → ℕ := fun x => sigmaResFlat v' (sigmaHat x)

      have hα_lt : ∀ x < 4 * m, α x < 4 * m := by
        intro x hx; dsimp only [α]
        by_cases hx0 : x = q0m
        · rw [hx0, Equiv.swap_apply_left]; exact hq2m_lt
        · by_cases hx2 : x = q2m
          · rw [hx2, Equiv.swap_apply_right]; exact hq0m_lt
          · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx2]; exact hx
      have hα_col : ∀ x : ℕ, khPortColor cs (α x) = khPortColor cs x := by
        intro x; dsimp only [α]
        by_cases hx0 : x = q0m
        · rw [hx0, Equiv.swap_apply_left, hq2m_col, hq0m_col]
        · by_cases hx2 : x = q2m
          · rw [hx2, Equiv.swap_apply_right, hq0m_col, hq2m_col]
          · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx2]
      have hα_c0 : ∀ x : ℕ, khPortColor cs x = c0 → α x = x := by
        intro x hx_col
        dsimp only [α]
        have hne0 : x ≠ q0m := by
          intro heq; rw [heq, hq0m_col] at hx_col; cases c0 <;> simp at hx_col
        have hne2 : x ≠ q2m := by
          intro heq; rw [heq, hq2m_col] at hx_col; cases c0 <;> simp at hx_col
        exact Equiv.swap_apply_of_ne_of_ne hne0 hne2
      have hHat_inv : ∀ x < 4 * m, sigmaHat x < 4 * m ∧ sigmaHat (sigmaHat x) = x := by
        intro x hx
        have hαx_lt := hα_lt x hx
        have hTαx_lt := (hTilde_inv (α x) hαx_lt).1
        refine ⟨hα_lt _ hTαx_lt, ?_⟩
        dsimp only [sigmaHat, α]
        rw [Equiv.swap_apply_self, (hTilde_inv (Equiv.swap q0m q2m x) hαx_lt).2,
            Equiv.swap_apply_self]
      have hHat_col : ∀ x < 4 * m, khPortColor cs (sigmaHat x) = !khPortColor cs x := by
        intro x hx
        dsimp only [sigmaHat]
        rw [hα_col, (hTilde_props (α x) (hα_lt x hx)).2.2.1, hα_col]
      have hHat_int : ∀ x < 4 * m, sigmaArcFlat crs x ≠ x → sigmaHat x = sigmaArcFlat crs x := by
        intro x hx hne
        have hx_ne0 : x ≠ q0m := fun heq => hne (heq ▸ hq0m_fix)
        have hx_ne2 : x ≠ q2m := fun heq => hne (heq ▸ hq2m_fix)
        let y := sigmaArcFlat crs x
        have hy_inv : sigmaArcFlat crs y = x := (hArcSpec x hx).2.1
        have hy_nfix : sigmaArcFlat crs y ≠ y := by
          intro hyf
          have hxy : x = y := hy_inv.symm.trans hyf
          exact hne (hxy ▸ hyf)
        have hy_ne0 : y ≠ q0m := fun heq => hy_nfix (heq ▸ hq0m_fix)
        have hy_ne2 : y ≠ q2m := fun heq => hy_nfix (heq ▸ hq2m_fix)
        dsimp only [sigmaHat, α]
        rw [Equiv.swap_apply_of_ne_of_ne hx_ne0 hx_ne2,
            hTilde_int x hx hne,
            Equiv.swap_apply_of_ne_of_ne hy_ne0 hy_ne2]
      have hHat_c0 : ∀ x : ℕ, khPortColor cs x = c0 → sigmaHat x = α (sigmaTilde x) := by
        intro x hx_col
        dsimp only [sigmaHat]
        rw [hα_c0 x hx_col]
      have htau1Hat_c0 : ∀ x < 4 * m, khPortColor cs x = c0 →
          tau1Hat x = Equiv.swap p0 p2 (sigmaResFlat v (α (sigmaTilde x))) := by
        intro x hx hx_col
        dsimp only [tau1Hat]
        rw [hHat_c0 x hx_col]
        have hcol_nc0 : khPortColor cs (α (sigmaTilde x)) = !c0 := by
          rw [hα_col, (hTilde_props x hx).2.2.1, hx_col]
        exact h_res_swap_nc0 _ hcol_nc0

      
      have h_splice_step :
          ∀ (zA LA qAp qAm iA zB LB qBp qBm iB : ℕ),
            1 ≤ LA → (tau0^[LA]) zA = zA →
            (∀ d < LA, 1 ≤ d → (tau0^[d]) zA ≠ zA) →
            (∀ t1 t2 : ℕ, t1 < t2 → t2 < LA → (tau0^[t1]) zA ≠ (tau0^[t2]) zA) →
            (∀ t : ℕ, (tau0^[t]) zA < 4 * m ∧ khPortColor cs ((tau0^[t]) zA) = c0 ∧
              (tau0^[t]) zA ∈ circleOfFlat crs v zA) →
            1 ≤ LB → (tau0^[LB]) zB = zB →
            (∀ d < LB, 1 ≤ d → (tau0^[d]) zB ≠ zB) →
            (∀ t1 t2 : ℕ, t1 < t2 → t2 < LB → (tau0^[t1]) zB ≠ (tau0^[t2]) zB) →
            (∀ t : ℕ, (tau0^[t]) zB < 4 * m ∧ khPortColor cs ((tau0^[t]) zB) = c0 ∧
              (tau0^[t]) zB ∈ circleOfFlat crs v zB) →
            (∀ x : ℕ, x ∈ circleOfFlat crs v zA → x ∈ circleOfFlat crs v zB → False) →
            iA < LA → (tau0^[iA]) zA = qAp →
            iB < LB → (tau0^[iB]) zB = qBp →
            sigmaTilde qAp = qAm → sigmaTilde qBp = qBm →
            Equiv.swap zA zB = Equiv.swap p0 p2 →
            Equiv.swap qAm qBm = α →
            let N_AB := (iA + 1) + (LB - 1 - iB)
            let g_AB : ℕ → ℕ := fun t =>
              if t ≤ iA then (tau0^[t]) zA else (tau0^[iB + 1 + (t - (iA + 1))]) zB
            1 ≤ N_AB ∧
            g_AB 0 = zA ∧
            (∀ t < N_AB, g_AB t < 4 * m ∧ khPortColor cs (g_AB t) = c0) ∧
            (∀ t < N_AB, tau1Hat (g_AB t) = if t + 1 < N_AB then g_AB (t + 1) else g_AB 0) ∧
            (∀ x : ℕ, (∃ t < N_AB, g_AB t = x) ↔
              (∃ t ≤ iA, (tau0^[t]) zA = x) ∨ (∃ s, iB < s ∧ s < LB ∧ (tau0^[s]) zB = x)) := by
        intro zA LA qAp qAm iA zB LB qBp qBm iB
          _ hLA_per hLA_min hLA_dist hLA_iter
          _ hLB_per hLB_min hLB_dist hLB_iter
          hAB_disj hiA_lt hiA_eq hiB_lt hiB_eq hqAp_tilde hqBp_tilde hSwapZ hSwapQ N_AB g_AB
        have hN_pos : 1 ≤ N_AB := by dsimp [N_AB]; omega
        have hg0 : g_AB 0 = zA := by dsimp only [g_AB]; rw [if_pos (Nat.zero_le iA)]; rfl
        have hqAp_lt : qAp < 4 * m := hiA_eq ▸ (hLA_iter iA).1
        have hqBp_lt : qBp < 4 * m := hiB_eq ▸ (hLB_iter iB).1
        have hg_lt_col : ∀ t < N_AB, g_AB t < 4 * m ∧ khPortColor cs (g_AB t) = c0 := by
          intro t _; dsimp only [g_AB]; split_ifs
          · exact ⟨(hLA_iter t).1, (hLA_iter t).2.1⟩
          · exact ⟨(hLB_iter _).1, (hLB_iter _).2.1⟩
        refine ⟨hN_pos, hg0, hg_lt_col, ?_, ?_⟩
        · intro t ht
          obtain ⟨hgt_lt, hgt_col⟩ := hg_lt_col t ht
          rw [htau1Hat_c0 (g_AB t) hgt_lt hgt_col, ← hSwapZ, ← hSwapQ]
          by_cases ht_lt : t < iA
          · have ht_le : t ≤ iA := by omega
            have ht1_le : t + 1 ≤ iA := by omega
            have ht1_ltN : t + 1 < N_AB := by dsimp [N_AB]; omega
            have hgt_eq : g_AB t = (tau0^[t]) zA := if_pos ht_le
            have hne_qAm : sigmaTilde ((tau0^[t]) zA) ≠ qAm := by
              intro heq
              have h1 : sigmaTilde (sigmaTilde ((tau0^[t]) zA)) = sigmaTilde qAm :=
                congrArg sigmaTilde heq
              rw [← hqAp_tilde, (hTilde_inv _ (hLA_iter t).1).2,
                  (hTilde_inv qAp hqAp_lt).2, ← hiA_eq] at h1
              exact hLA_dist t iA ht_lt hiA_lt h1
            have hne_qBm : sigmaTilde ((tau0^[t]) zA) ≠ qBm := by
              intro heq
              have h1 : sigmaTilde (sigmaTilde ((tau0^[t]) zA)) = sigmaTilde qBm :=
                congrArg sigmaTilde heq
              rw [← hqBp_tilde, (hTilde_inv _ (hLA_iter t).1).2,
                  (hTilde_inv qBp hqBp_lt).2, ← hiB_eq] at h1
              exact hAB_disj _ (hLA_iter t).2.2 (h1 ▸ (hLB_iter iB).2.2)
            rw [hgt_eq, if_pos ht1_ltN, Equiv.swap_apply_of_ne_of_ne hne_qAm hne_qBm]
            change Equiv.swap zA zB (tau0 ((tau0^[t]) zA)) = g_AB (t + 1)
            rw [← Function.iterate_succ_apply' tau0 t zA, Nat.succ_eq_add_one]
            have hne_zA : (tau0^[t + 1]) zA ≠ zA := hLA_min (t + 1) (by omega) (by omega)
            have hne_zB : (tau0^[t + 1]) zA ≠ zB := fun heq =>
              hAB_disj zB (heq ▸ (hLA_iter (t + 1)).2.2) (hLB_iter 0).2.2
            rw [Equiv.swap_apply_of_ne_of_ne hne_zA hne_zB]
            dsimp only [g_AB]; rw [if_pos ht1_le]
          · by_cases ht_eq : t = iA
            · subst t
              have hgiA : g_AB iA = qAp := by dsimp only [g_AB]; rw [if_pos (le_refl iA), hiA_eq]
              rw [hgiA, hqAp_tilde, Equiv.swap_apply_left, ← hqBp_tilde]
              change Equiv.swap zA zB (tau0 qBp) = _
              rw [← hiB_eq, ← Function.iterate_succ_apply' tau0 iB zB, Nat.succ_eq_add_one]
              by_cases hend : iA + 1 < N_AB
              · have hiB1_lt : iB + 1 < LB := by dsimp [N_AB] at hend; omega
                have hne_zA : (tau0^[iB + 1]) zB ≠ zA := fun heq =>
                  hAB_disj zA (hLA_iter 0).2.2 (heq ▸ (hLB_iter (iB + 1)).2.2)
                have hne_zB : (tau0^[iB + 1]) zB ≠ zB := hLB_min (iB + 1) hiB1_lt (by omega)
                rw [if_pos hend, Equiv.swap_apply_of_ne_of_ne hne_zA hne_zB]
                dsimp only [g_AB]
                rw [if_neg (by omega), Nat.sub_self, Nat.add_zero]
              · have hiB1_eq : iB + 1 = LB := by dsimp [N_AB] at hend; omega
                rw [if_neg hend, hiB1_eq, hLB_per, Equiv.swap_apply_right, hg0]
            · have hiA_lt_t : iA < t := by omega
              let s := iB + 1 + (t - (iA + 1))
              have hs_gt : iB < s := by dsimp [s]; omega
              have hs_lt : s < LB := by dsimp [s, N_AB] at *; omega
              have hgt_eq : g_AB t = (tau0^[s]) zB := if_neg (by omega)
              have hne_qAm : sigmaTilde ((tau0^[s]) zB) ≠ qAm := by
                intro heq
                have h1 : sigmaTilde (sigmaTilde ((tau0^[s]) zB)) = sigmaTilde qAm :=
                  congrArg sigmaTilde heq
                rw [← hqAp_tilde, (hTilde_inv _ (hLB_iter s).1).2,
                    (hTilde_inv qAp hqAp_lt).2, ← hiA_eq] at h1
                exact hAB_disj _ (h1 ▸ (hLA_iter iA).2.2) (hLB_iter s).2.2
              have hne_qBm : sigmaTilde ((tau0^[s]) zB) ≠ qBm := by
                intro heq
                have h1 : sigmaTilde (sigmaTilde ((tau0^[s]) zB)) = sigmaTilde qBm :=
                  congrArg sigmaTilde heq
                rw [← hqBp_tilde, (hTilde_inv _ (hLB_iter s).1).2,
                    (hTilde_inv qBp hqBp_lt).2, ← hiB_eq] at h1
                exact hLB_dist iB s hs_gt hs_lt h1.symm
              rw [hgt_eq, Equiv.swap_apply_of_ne_of_ne hne_qAm hne_qBm]
              change Equiv.swap zA zB (tau0 ((tau0^[s]) zB)) = _
              rw [← Function.iterate_succ_apply' tau0 s zB, Nat.succ_eq_add_one]
              by_cases hend : t + 1 < N_AB
              · have hs1_lt : s + 1 < LB := by dsimp [s, N_AB] at *; omega
                have hne_zA : (tau0^[s + 1]) zB ≠ zA := fun heq =>
                  hAB_disj zA (hLA_iter 0).2.2 (heq ▸ (hLB_iter (s + 1)).2.2)
                have hne_zB : (tau0^[s + 1]) zB ≠ zB := hLB_min (s + 1) hs1_lt (by omega)
                rw [if_pos hend, Equiv.swap_apply_of_ne_of_ne hne_zA hne_zB]
                dsimp only [g_AB]
                rw [if_neg (by omega), show iB + 1 + (t + 1 - (iA + 1)) = s + 1 by omega]
              · have hs1_eq : s + 1 = LB := by dsimp [s, N_AB] at *; omega
                rw [if_neg hend, hs1_eq, hLB_per, Equiv.swap_apply_right, hg0]
        · intro x
          constructor
          · rintro ⟨t, ht, rfl⟩
            dsimp only [g_AB]
            by_cases hle : t ≤ iA
            · rw [if_pos hle]; exact Or.inl ⟨t, hle, rfl⟩
            · rw [if_neg hle]
              exact Or.inr ⟨iB + 1 + (t - (iA + 1)), by omega, by dsimp [N_AB] at ht; omega, rfl⟩
          · rintro (⟨t, hle, rfl⟩ | ⟨s, hs1, hs2, rfl⟩)
            · exact ⟨t, by dsimp [N_AB]; omega, if_pos hle⟩
            · refine ⟨(iA + 1) + (s - (iB + 1)), by dsimp [N_AB]; omega, ?_⟩
              dsimp only [g_AB]
              rw [if_neg (by omega), show iB + 1 + ((iA + 1) + (s - (iB + 1)) - (iA + 1)) = s by omega]

      
      have h_v20_disj : ∀ x : ℕ, x ∈ circleOfFlat crs v p2 → x ∈ circleOfFlat crs v p0 → False :=
        fun x hx2 hx0 => h_v02_disj x hx0 hx2
      obtain ⟨hN0_pos, hg0_0, hg0_lt_col, hg0_step, hE0p_iff⟩ :=
        h_splice_step p0 L0 q0p q0m i p2 L2 q2p q2m j
          hL0_pos hL0_per hL0_min hL0_dist hL0_iter
          hL2_pos hL2_per hL2_min hL2_dist hL2_iter
          h_v02_disj hi_lt hi_eq hj_lt hj_eq hq0p_tilde hq2p_tilde rfl rfl
      obtain ⟨hN1_pos, hg1_0, hg1_lt_col, hg1_step, hE1p_iff⟩ :=
        h_splice_step p2 L2 q2p q2m j p0 L0 q0p q0m i
          hL2_pos hL2_per hL2_min hL2_dist hL2_iter
          hL0_pos hL0_per hL0_min hL0_dist hL0_iter
          h_v20_disj hj_lt hj_eq hi_lt hi_eq hq2p_tilde hq0p_tilde
          (Equiv.swap_comm p2 p0) (by dsimp only [α]; rw [Equiv.swap_comm])

      let N0 := (i + 1) + (L2 - 1 - j)
      let g0 : ℕ → ℕ := fun t => if t ≤ i then (tau0^[t]) p0 else (tau0^[j + 1 + (t - (i + 1))]) p2
      let E0p : _root_.Set ℕ := {x | ∃ t < N0, g0 t = x}
      let U0 : _root_.Set ℕ := E0p ∪ (sigmaHat '' E0p)

      let N1 := (j + 1) + (L0 - 1 - i)
      let g1 : ℕ → ℕ := fun t => if t ≤ j then (tau0^[t]) p2 else (tau0^[i + 1 + (t - (j + 1))]) p0
      let E1p : _root_.Set ℕ := {x | ∃ t < N1, g1 t = x}
      let U1 : _root_.Set ℕ := E1p ∪ (sigmaHat '' E1p)

      obtain ⟨hz0_U0, hU0_lt, hU0_cl, hU0_min⟩ :=
        h_cyclic_return_orbit v' hv' sigmaHat N0 g0
          hHat_inv hN0_pos (fun t ht => (hg0_lt_col t ht).1) hg0_step
      obtain ⟨hz1_U1, hU1_lt, hU1_cl, hU1_min⟩ :=
        h_cyclic_return_orbit v' hv' sigmaHat N1 g1
          hHat_inv hN1_pos (fun t ht => (hg1_lt_col t ht).1) hg1_step

      have hE01_disj : ∀ x : ℕ, x ∈ E0p → x ∈ E1p → False := by
        intro x hx0 hx1
        have hx0' := (hE0p_iff x).mp hx0
        have hx1' := (hE1p_iff x).mp hx1
        rcases hx0' with ⟨t, hti, rfl⟩ | ⟨s, hs1, hs2, rfl⟩ <;>
          rcases hx1' with ⟨s', hs'j, heq⟩ | ⟨t', ht'1, ht'2, heq⟩
        · exact h_v02_disj _ (hL0_iter t).2.2 (heq ▸ (hL2_iter s').2.2)
        · exact hL0_dist t t' (by omega) ht'2 heq.symm
        · exact hL2_dist s' s (by omega) hs2 heq
        · exact h_v02_disj _ (heq.symm ▸ (hL0_iter t').2.2) (hL2_iter s).2.2

      have hE0p_lt_col : ∀ x ∈ E0p, x < 4 * m ∧ khPortColor cs x = c0 := by
        rintro x ⟨t, ht, rfl⟩; exact hg0_lt_col t ht
      have hE1p_lt_col : ∀ x ∈ E1p, x < 4 * m ∧ khPortColor cs x = c0 := by
        rintro x ⟨t, ht, rfl⟩; exact hg1_lt_col t ht

      have hU01_disj : ∀ x : ℕ, x ∈ U0 → x ∈ U1 → False := by
        rintro x (hxE0 | ⟨y0, hy0E, rfl⟩) (hxE1 | ⟨y1, hy1E, heq⟩)
        · exact hE01_disj x hxE0 hxE1
        · have hc1 : khPortColor cs x = c0 := (hE0p_lt_col x hxE0).2
          have hc2 : khPortColor cs (sigmaHat y1) = !c0 := by
            rw [hHat_col y1 (hE1p_lt_col y1 hy1E).1, (hE1p_lt_col y1 hy1E).2]
          rw [heq, hc1] at hc2; cases c0 <;> simp at hc2
        · have hc1 : khPortColor cs (sigmaHat y0) = !c0 := by
            rw [hHat_col y0 (hE0p_lt_col y0 hy0E).1, (hE0p_lt_col y0 hy0E).2]
          have hc2 : khPortColor cs (sigmaHat y0) = c0 := (hE1p_lt_col _ hxE1).2
          rw [hc2] at hc1; cases c0 <;> simp at hc1
        · have h1 : sigmaHat (sigmaHat y1) = sigmaHat (sigmaHat y0) := congrArg sigmaHat heq
          rw [(hHat_inv y1 (hE1p_lt_col y1 hy1E).1).2,
              (hHat_inv y0 (hE0p_lt_col y0 hy0E).1).2] at h1
          exact hE01_disj y0 hy0E (h1 ▸ hy1E)

      have h_in_P_of_c0 : ∀ y : ℕ, y < 4 * m → khPortColor cs y = c0 → P_act y →
          P_act y ∧ P_act (sigmaHat y) := by
        intro y hy_lt hy_col hyP
        refine ⟨hyP, ?_⟩
        rw [hHat_c0 y hy_col]
        dsimp only [α]
        by_cases h0 : sigmaTilde y = q0m
        · rw [h0, Equiv.swap_apply_left]; exact Or.inr hq2m_in2
        · by_cases h2 : sigmaTilde y = q2m
          · rw [h2, Equiv.swap_apply_right]; exact Or.inl hq0m_in0
          · rw [Equiv.swap_apply_of_ne_of_ne h0 h2]
            rcases hyP with hy0 | hy2
            · exact Or.inl ((hTilde_props y hy_lt).2.2.2 p0 hp0_lt hy0)
            · exact Or.inr ((hTilde_props y hy_lt).2.2.2 p2 hp2_lt hy2)

      have hE0p_P : ∀ y ∈ E0p, P_act y := by
        intro y hy
        rcases (hE0p_iff y).mp hy with ⟨t, _, rfl⟩ | ⟨s, _, _, rfl⟩
        · exact Or.inl (hL0_iter t).2.2
        · exact Or.inr (hL2_iter s).2.2
      have hE1p_P : ∀ y ∈ E1p, P_act y := by
        intro y hy
        rcases (hE1p_iff y).mp hy with ⟨s, _, rfl⟩ | ⟨t, _, _, rfl⟩
        · exact Or.inr (hL2_iter s).2.2
        · exact Or.inl (hL0_iter t).2.2

      have hU0_P : ∀ x ∈ U0, P_act x := by
        rintro x (hxE | ⟨y, hyE, rfl⟩)
        · exact hE0p_P x hxE
        · exact (h_in_P_of_c0 y (hE0p_lt_col y hyE).1 (hE0p_lt_col y hyE).2 (hE0p_P y hyE)).2
      have hU1_P : ∀ x ∈ U1, P_act x := by
        rintro x (hxE | ⟨y, hyE, rfl⟩)
        · exact hE1p_P x hxE
        · exact (h_in_P_of_c0 y (hE1p_lt_col y hyE).1 (hE1p_lt_col y hyE).2 (hE1p_P y hyE)).2

      have hq0p_E0 : q0p ∈ E0p := (hE0p_iff q0p).mpr (Or.inl ⟨i, le_refl i, hi_eq⟩)
      have hq0p_U0 : q0p ∈ U0 := Or.inl hq0p_E0
      have hq2m_U0 : q2m ∈ U0 := by
        refine Or.inr ⟨q0p, hq0p_E0, ?_⟩
        rw [hHat_c0 q0p hq0p_col, hq0p_tilde]
        exact Equiv.swap_apply_left q0m q2m

      have hq2p_E1 : q2p ∈ E1p := (hE1p_iff q2p).mpr (Or.inl ⟨j, le_refl j, hj_eq⟩)
      have hq2p_U1 : q2p ∈ U1 := Or.inl hq2p_E1
      have hq0m_U1 : q0m ∈ U1 := by
        refine Or.inr ⟨q2p, hq2p_E1, ?_⟩
        rw [hHat_c0 q2p hq2p_col, hq2p_tilde]
        exact Equiv.swap_apply_right q0m q2m

      have hU0_bdry : ∀ x ∈ U0, sigmaArcFlat crs x = x → (x = q0p ∨ x = q2m) := by
        intro x hxU0 hfix
        rcases hU0_P x hxU0 with hx0 | hx2
        · rcases (huniq0 x hx0).mp hfix with rfl | rfl
          · exact Or.inl rfl
          · exact absurd hq0m_U1 (hU01_disj q0m hxU0)
        · rcases (huniq2 x hx2).mp hfix with rfl | rfl
          · exact absurd hq2p_U1 (hU01_disj q2p hxU0)
          · exact Or.inr rfl

      have hU1_bdry : ∀ x ∈ U1, sigmaArcFlat crs x = x → (x = q2p ∨ x = q0m) := by
        intro x hxU1 hfix
        rcases hU1_P x hxU1 with hx0 | hx2
        · rcases (huniq0 x hx0).mp hfix with rfl | rfl
          · exact absurd hxU1 (hU01_disj q0p hq0p_U0)
          · exact Or.inr rfl
        · rcases (huniq2 x hx2).mp hfix with rfl | rfl
          · exact Or.inl rfl
          · exact absurd hxU1 (hU01_disj q2m hq2m_U0)

      have hg0_z : g0 0 = p0 := hg0_0
      have hg1_z : g1 0 = p2 := hg1_0
      have hp0_U0 : p0 ∈ U0 := by rw [← hg0_z]; exact hz0_U0
      have hp2_U1 : p2 ∈ U1 := by rw [← hg1_z]; exact hz1_U1
      have hU0_min' : ∀ S : _root_.Set ℕ, p0 ∈ S →
          (∀ x ∈ S, x < 4 * m → sigmaHat x ∈ S ∧ sigmaResFlat v' x ∈ S) →
          ∀ x ∈ U0, x ∈ S := by
        intro S hp0S hS_cl
        apply hU0_min S _ hS_cl
        rw [hg0_z]; exact hp0S
      have hU1_min' : ∀ S : _root_.Set ℕ, p2 ∈ S →
          (∀ x ∈ S, x < 4 * m → sigmaHat x ∈ S ∧ sigmaResFlat v' x ∈ S) →
          ∀ x ∈ U1, x ∈ S := by
        intro S hp2S hS_cl
        apply hU1_min S _ hS_cl
        rw [hg1_z]; exact hp2S

      have h_v'0_U0 : ∀ x : ℕ, x ∈ circleOfFlat crs v' p0 ↔ x ∈ U0 :=
        h_one_bdry_pair_orbit v' hv' sigmaHat U0 p0 q0p q2m
          hHat_inv hHat_int hp0_U0 hU0_lt hU0_cl hU0_min' hU0_bdry
      have h_v'2_U1 : ∀ x : ℕ, x ∈ circleOfFlat crs v' p2 ↔ x ∈ U1 :=
        h_one_bdry_pair_orbit v' hv' sigmaHat U1 p2 q2p q0m
          hHat_inv hHat_int hp2_U1 hU1_lt hU1_cl hU1_min' hU1_bdry
      have hp1_in_v'2 : p1 ∈ circleOfFlat crs v' p2 := by
        rw [← h_res_v'.2.2.2]
        exact ((hResC_v' p2 hp2_lt).2.2.2.2.2.1 p2 (hResC_v' p2 hp2_lt).2.2.2.2.1).2.2
      have h_v'1_U1 : ∀ x : ℕ, x ∈ circleOfFlat crs v' p1 ↔ x ∈ U1 :=
        fun x => (h_same_orbit_iff v' hv' p2 hp2_lt p1 hp1_in_v'2 x).trans (h_v'2_U1 x)

      have h_same_v'01 : sameCircleFlat crs v' p0 p1 = false := by
        cases hs : sameCircleFlat crs v' p0 p1
        · rfl
        · exfalso
          have hp1_U0 : p1 ∈ U0 := (h_v'0_U0 p1).mp ((h_same_iff v' p0 p1).mp hs)
          have hp1_U1 : p1 ∈ U1 := (h_v'1_U1 p1).mp (hResC_v' p1 hp1_lt).2.2.2.2.1
          exact hU01_disj p1 hp1_U0 hp1_U1

      have h_open_v'0 : cpucIsOpenOrbit crs v' p0 = true :=
        (h_open_true_iff v' p0).mpr ⟨q0p, (h_v'0_U0 q0p).mpr hq0p_U0, hq0p_fix⟩
      have h_open_v'1 : cpucIsOpenOrbit crs v' p1 = true :=
        (h_open_true_iff v' p1).mpr ⟨q2p, (h_v'1_U1 q2p).mpr hq2p_U1, hq2p_fix⟩

      refine ⟨h_same_v'01, h_open_v'0, h_open_v'1, h_T_eq_P,
              ⟨a0p, a2m, ha0pB, ha2mB, hq0p_in0, hq2m_in2,
               (h_v'0_U0 q0p).mpr hq0p_U0, (h_v'0_U0 q2m).mpr hq2m_U0, ?_, ?_⟩⟩
      · rw [hpart0p]; exact (h_v'1_U1 q0m).mpr hq0m_U1
      · rw [hpart2m]; exact (h_v'1_U1 q2p).mpr hq2p_U1

  · 
    intro h_same
    have hp2_in0 : p2 ∈ circleOfFlat crs v p0 := (h_same_iff v p0 p2).mp h_same
    obtain ⟨L0, hL0_pos, hL0_per, hL0_min, hL0_dist, hL0_iter, hL0_orb, hL0_c0⟩ :=
      h_min_period_v p0 hp0_lt rfl
    obtain ⟨k, hk_lt, hk_eq⟩ := (hL0_c0 p2).mp ⟨hp2_in0, hp2_col⟩
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_z : k = 0 := by omega
      rw [hk_z] at hk_eq
      change p0 = p2 at hk_eq
      dsimp only [p0, p2] at hk_eq
      omega

    let g_S0 : ℕ → ℕ := fun t => (tau0^[t]) p0
    let g_S1 : ℕ → ℕ := fun s => (tau0^[k + s]) p0

    have hgS0_step : ∀ t < k,
        sigmaResFlat v' (sigmaTilde (g_S0 t)) = if t + 1 < k then g_S0 (t + 1) else g_S0 0 := by
      intro t ht
      change tau1 ((tau0^[t]) p0) = _
      rw [h_tau1_swap _ (hL0_iter t).1 (hL0_iter t).2.1,
          ← Function.iterate_succ_apply' tau0 t p0, Nat.succ_eq_add_one]
      by_cases ht1 : t + 1 < k
      · have hne0 : (tau0^[t + 1]) p0 ≠ p0 := hL0_min (t + 1) (by omega) (by omega)
        have hne2 : (tau0^[t + 1]) p0 ≠ p2 := by
          rw [← hk_eq]; exact hL0_dist (t + 1) k ht1 hk_lt
        rw [if_pos ht1, Equiv.swap_apply_of_ne_of_ne hne0 hne2]
      · have heqk : t + 1 = k := by omega
        rw [if_neg ht1, heqk, hk_eq, Equiv.swap_apply_right]; rfl

    have hgS1_step : ∀ s < L0 - k,
        sigmaResFlat v' (sigmaTilde (g_S1 s)) =
          if s + 1 < L0 - k then g_S1 (s + 1) else g_S1 0 := by
      intro s hs
      change tau1 ((tau0^[k + s]) p0) = _
      rw [h_tau1_swap _ (hL0_iter (k + s)).1 (hL0_iter (k + s)).2.1,
          ← Function.iterate_succ_apply' tau0 (k + s) p0, Nat.succ_eq_add_one]
      by_cases hs1 : s + 1 < L0 - k
      · have hne0 : (tau0^[k + s + 1]) p0 ≠ p0 := hL0_min (k + s + 1) (by omega) (by omega)
        have hne2 : (tau0^[k + s + 1]) p0 ≠ p2 := by
          rw [← hk_eq]; exact (hL0_dist k (k + s + 1) (by omega) (by omega)).symm
        rw [if_pos hs1, Equiv.swap_apply_of_ne_of_ne hne0 hne2]
        dsimp only [g_S1]; rw [show k + (s + 1) = k + s + 1 by omega]
      · have heqL0 : k + s + 1 = L0 := by omega
        rw [if_neg hs1, heqL0, hL0_per, Equiv.swap_apply_left]
        dsimp only [g_S1]; rw [Nat.add_zero, hk_eq]

    let E_S0 : _root_.Set ℕ := {x | ∃ t < k, g_S0 t = x}
    let U_S0 : _root_.Set ℕ := E_S0 ∪ (sigmaTilde '' E_S0)
    let E_S1 : _root_.Set ℕ := {x | ∃ s < L0 - k, g_S1 s = x}
    let U_S1 : _root_.Set ℕ := E_S1 ∪ (sigmaTilde '' E_S1)

    obtain ⟨hzS0_U, hUS0_lt, hUS0_cl, hUS0_min⟩ :=
      h_cyclic_return_orbit v' hv' sigmaTilde k g_S0
        hTilde_inv hk_pos (fun t _ => (hL0_iter t).1) hgS0_step
    obtain ⟨hzS1_U, hUS1_lt, hUS1_cl, hUS1_min⟩ :=
      h_cyclic_return_orbit v' hv' sigmaTilde (L0 - k) g_S1
        hTilde_inv (by omega) (fun s _ => (hL0_iter (k + s)).1) hgS1_step

    have hES_disj : ∀ x : ℕ, x ∈ E_S0 → x ∈ E_S1 → False := by
      rintro x ⟨t, ht, rfl⟩ ⟨s, hs, heq⟩
      exact hL0_dist t (k + s) (by omega) (by omega) heq.symm

    have hES_union : ∀ x : ℕ, (x ∈ E_S0 ∨ x ∈ E_S1) ↔ ∃ t < L0, (tau0^[t]) p0 = x := by
      intro x
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩)
        · exact ⟨t, by omega, rfl⟩
        · exact ⟨k + s, by omega, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        by_cases htk : t < k
        · exact Or.inl ⟨t, htk, rfl⟩
        · refine Or.inr ⟨t - k, by omega, ?_⟩
          dsimp only [g_S1]; rw [show k + (t - k) = t by omega]

    have hUS_disj : ∀ x : ℕ, x ∈ U_S0 → x ∈ U_S1 → False := by
      rintro x (hx0 | ⟨y0, ⟨t, ht, rfl⟩, rfl⟩) (hx1 | ⟨y1, ⟨s, hs, rfl⟩, heq⟩)
      · exact hES_disj x hx0 hx1
      · obtain ⟨t0, _, rfl⟩ := hx0
        have hc1 : khPortColor cs ((tau0^[t0]) p0) = c0 := (hL0_iter t0).2.1
        have hc2 : khPortColor cs (sigmaTilde ((tau0^[k + s]) p0)) = !c0 := by
          rw [(hTilde_props _ (hL0_iter (k + s)).1).2.2.1, (hL0_iter (k + s)).2.1]
        dsimp only [g_S0, g_S1] at heq
        rw [heq, hc1] at hc2; cases c0 <;> simp at hc2
      · obtain ⟨s1, _, heq1⟩ := hx1
        have hc1 : khPortColor cs (sigmaTilde ((tau0^[t]) p0)) = !c0 := by
          rw [(hTilde_props _ (hL0_iter t).1).2.2.1, (hL0_iter t).2.1]
        have hc2 : khPortColor cs (sigmaTilde ((tau0^[t]) p0)) = c0 := by
          rw [← heq1]; exact (hL0_iter (k + s1)).2.1
        rw [hc2] at hc1; cases c0 <;> simp at hc1
      · have h1 : sigmaTilde (sigmaTilde ((tau0^[k + s]) p0)) =
            sigmaTilde (sigmaTilde ((tau0^[t]) p0)) := congrArg sigmaTilde heq
        rw [(hTilde_inv _ (hL0_iter (k + s)).1).2, (hTilde_inv _ (hL0_iter t).1).2] at h1
        exact hES_disj ((tau0^[t]) p0) ⟨t, ht, rfl⟩ ⟨s, hs, h1⟩

    have hUS_union : ∀ x : ℕ, x ∈ circleOfFlat crs v p0 ↔ (x ∈ U_S0 ∨ x ∈ U_S1) := by
      intro x
      rw [hL0_orb x, ← hES_union x]
      dsimp only [U_S0, U_S1, _root_.Set.mem_union, _root_.Set.mem_image]
      constructor
      · rintro ((h0 | h1) | ⟨y, hyE, rfl⟩)
        · exact Or.inl (Or.inl h0)
        · exact Or.inr (Or.inl h1)
        · rcases (hES_union y).mpr hyE with h0 | h1
          · exact Or.inl (Or.inr ⟨y, h0, rfl⟩)
          · exact Or.inr (Or.inr ⟨y, h1, rfl⟩)
      · rintro ((h0 | ⟨y, h0, rfl⟩) | (h1 | ⟨y, h1, rfl⟩))
        · exact Or.inl (Or.inl h0)
        · exact Or.inr ⟨y, (hES_union y).mp (Or.inl h0), rfl⟩
        · exact Or.inl (Or.inr h1)
        · exact Or.inr ⟨y, (hES_union y).mp (Or.inr h1), rfl⟩

    obtain ⟨q1, q2, hq0_bdry⟩ := h_v_orbit_at_most_two_bdry p0 hp0_lt
    have hUS0_bdry : ∀ x ∈ U_S0, sigmaArcFlat crs x = x → (x = q1 ∨ x = q2) :=
      fun x hx hfix => hq0_bdry x ((hUS_union x).mpr (Or.inl hx)) hfix
    have hUS1_bdry : ∀ x ∈ U_S1, sigmaArcFlat crs x = x → (x = q1 ∨ x = q2) :=
      fun x hx hfix => hq0_bdry x ((hUS_union x).mpr (Or.inr hx)) hfix

    have hgS1_0 : g_S1 0 = p2 := by dsimp only [g_S1]; rw [Nat.add_zero, hk_eq]
    have hp2_US1 : p2 ∈ U_S1 := by
      rw [← hgS1_0]; exact hzS1_U
    have hUS1_min' : ∀ S : _root_.Set ℕ, p2 ∈ S →
        (∀ x ∈ S, x < 4 * m → sigmaTilde x ∈ S ∧ sigmaResFlat v' x ∈ S) →
        ∀ x ∈ U_S1, x ∈ S := by
      intro S hp2S hS_cl
      apply hUS1_min S _ hS_cl
      rw [hgS1_0]; exact hp2S

    have h_v'0_US0 : ∀ x : ℕ, x ∈ circleOfFlat crs v' p0 ↔ x ∈ U_S0 :=
      h_one_bdry_pair_orbit v' hv' sigmaTilde U_S0 p0 q1 q2
        hTilde_inv hTilde_int hzS0_U hUS0_lt hUS0_cl hUS0_min hUS0_bdry
    have h_v'2_US1 : ∀ x : ℕ, x ∈ circleOfFlat crs v' p2 ↔ x ∈ U_S1 :=
      h_one_bdry_pair_orbit v' hv' sigmaTilde U_S1 p2 q1 q2
        hTilde_inv hTilde_int hp2_US1 hUS1_lt hUS1_cl hUS1_min' hUS1_bdry
    have hp1_in_v'2 : p1 ∈ circleOfFlat crs v' p2 := by
      rw [← h_res_v'.2.2.2]
      exact ((hResC_v' p2 hp2_lt).2.2.2.2.2.1 p2 (hResC_v' p2 hp2_lt).2.2.2.2.1).2.2
    have h_v'1_US1 : ∀ x : ℕ, x ∈ circleOfFlat crs v' p1 ↔ x ∈ U_S1 :=
      fun x => (h_same_orbit_iff v' hv' p2 hp2_lt p1 hp1_in_v'2 x).trans (h_v'2_US1 x)

    have h_same_v'01 : sameCircleFlat crs v' p0 p1 = false := by
      cases hs : sameCircleFlat crs v' p0 p1
      · rfl
      · exfalso
        have hp1_0 : p1 ∈ U_S0 := (h_v'0_US0 p1).mp ((h_same_iff v' p0 p1).mp hs)
        have hp1_1 : p1 ∈ U_S1 := (h_v'1_US1 p1).mp (hResC_v' p1 hp1_lt).2.2.2.2.1
        exact hUS_disj p1 hp1_0 hp1_1

    have h_part_iff : ∀ x : ℕ, x ∈ circleOfFlat crs v p0 ↔
        x ∈ circleOfFlat crs v' p0 ∨ x ∈ circleOfFlat crs v' p1 := by
      intro x
      rw [h_v'0_US0 x, h_v'1_US1 x, hUS_union x]

    have h_S1_closed : cpucIsOpenOrbit crs v p0 = false →
        cpucIsOpenOrbit crs v' p0 = false ∧ cpucIsOpenOrbit crs v' p1 = false := by
      intro ho_f
      refine ⟨(h_open_false_iff v' p0).mpr fun x hx hfix => ?_,
              (h_open_false_iff v' p1).mpr fun x hx hfix => ?_⟩
      · exact (h_open_false_iff v p0).mp ho_f x ((h_part_iff x).mpr (Or.inl hx)) hfix
      · exact (h_open_false_iff v p0).mp ho_f x ((h_part_iff x).mpr (Or.inr hx)) hfix

    have h_S2_open : cpucIsOpenOrbit crs v p0 = true →
        cpucIsOpenOrbit crs v' p0 ≠ cpucIsOpenOrbit crs v' p1 ∧
        (∀ a ∈ B, cpucSubPortOfArc crs a ∈ circleOfFlat crs v p0 →
          cpucSubPortOfArc crs (khPartner M0 a) ∈
            circleOfFlat crs v' (cpucSubPortOfArc crs a)) := by
      intro ho_t
      obtain ⟨ha0B, hpa0_in⟩ := hOpenBdry_v p0 hp0_lt ho_t
      let a0 := cpucOrbitBdryArc crs v p0
      let pa0 := cpucSubPortOfArc crs a0
      let b0 := khPartner M0 a0
      let pb0 := cpucSubPortOfArc crs b0
      obtain ⟨hb0B, _, _, _, huniq_a0⟩ := hMatch_v a0 ha0B
      obtain ⟨hpa0_lt, hpa0_arc, hpa0_fix, _⟩ := h_bdry_port_props a0 ha0B
      obtain ⟨hpb0_lt, _, hpb0_fix, _⟩ := h_bdry_port_props b0 hb0B
      have htilde_pa0 : sigmaTilde pa0 = pb0 := by
        dsimp only [sigmaTilde]
        rw [if_pos ⟨hpa0_lt, hpa0_fix⟩, hpa0_arc]
      have h_all_bdry_in0 : ∀ x ∈ circleOfFlat crs v p0,
          sigmaArcFlat crs x = x → (x = pa0 ∨ x = pb0) := by
        intro x hx hfix
        rw [← h_same_orbit_iff v hv p0 hp0_lt pa0 hpa0_in x] at hx
        exact (huniq_a0 x hx).mp hfix
      rcases (hUS_union pa0).mp hpa0_in with hpa_0 | hpa_1
      · have hpb_0 : pb0 ∈ U_S0 := htilde_pa0 ▸ (hUS0_cl pa0 hpa_0).1
        have ho'_0 : cpucIsOpenOrbit crs v' p0 = true :=
          (h_open_true_iff v' p0).mpr ⟨pa0, (h_v'0_US0 pa0).mpr hpa_0, hpa0_fix⟩
        have ho'_1 : cpucIsOpenOrbit crs v' p1 = false := by
          refine (h_open_false_iff v' p1).mpr fun x hx hfix => ?_
          have hx_1 : x ∈ U_S1 := (h_v'1_US1 x).mp hx
          have hx_v0 : x ∈ circleOfFlat crs v p0 := (hUS_union x).mpr (Or.inr hx_1)
          rcases h_all_bdry_in0 x hx_v0 hfix with rfl | rfl
          · exact hUS_disj pa0 hpa_0 hx_1
          · exact hUS_disj pb0 hpb_0 hx_1
        refine ⟨by rw [ho'_0, ho'_1]; decide, fun a haB hpa_in => ?_⟩
        have hpa_fix : sigmaArcFlat crs (cpucSubPortOfArc crs a) = cpucSubPortOfArc crs a :=
          (h_bdry_port_props a haB).2.2.1
        rcases h_all_bdry_in0 _ hpa_in hpa_fix with h_eq0 | h_eq1
        · have ha_eq : a = a0 := h_port_inj_on_B a haB a0 ha0B h_eq0
          subst ha_eq
          exact (h_same_orbit_iff v' hv' p0 hp0_lt pa0 ((h_v'0_US0 pa0).mpr hpa_0) pb0).mpr
            ((h_v'0_US0 pb0).mpr hpb_0)
        · have ha_eq : a = b0 := h_port_inj_on_B a haB b0 hb0B h_eq1
          subst ha_eq
          rw [h_partner_invol v hv a0 ha0B]
          exact (h_same_orbit_iff v' hv' p0 hp0_lt pb0 ((h_v'0_US0 pb0).mpr hpb_0) pa0).mpr
            ((h_v'0_US0 pa0).mpr hpa_0)
      · have hpb_1 : pb0 ∈ U_S1 := htilde_pa0 ▸ (hUS1_cl pa0 hpa_1).1
        have ho'_1 : cpucIsOpenOrbit crs v' p1 = true :=
          (h_open_true_iff v' p1).mpr ⟨pa0, (h_v'1_US1 pa0).mpr hpa_1, hpa0_fix⟩
        have ho'_0 : cpucIsOpenOrbit crs v' p0 = false := by
          refine (h_open_false_iff v' p0).mpr fun x hx hfix => ?_
          have hx_0 : x ∈ U_S0 := (h_v'0_US0 x).mp hx
          have hx_v0 : x ∈ circleOfFlat crs v p0 := (hUS_union x).mpr (Or.inl hx_0)
          rcases h_all_bdry_in0 x hx_v0 hfix with rfl | rfl
          · exact hUS_disj pa0 hx_0 hpa_1
          · exact hUS_disj pb0 hx_0 hpb_1
        refine ⟨by rw [ho'_0, ho'_1]; decide, fun a haB hpa_in => ?_⟩
        have hpa_fix : sigmaArcFlat crs (cpucSubPortOfArc crs a) = cpucSubPortOfArc crs a :=
          (h_bdry_port_props a haB).2.2.1
        rcases h_all_bdry_in0 _ hpa_in hpa_fix with h_eq0 | h_eq1
        · have ha_eq : a = a0 := h_port_inj_on_B a haB a0 ha0B h_eq0
          subst ha_eq
          exact (h_same_orbit_iff v' hv' p1 hp1_lt pa0 ((h_v'1_US1 pa0).mpr hpa_1) pb0).mpr
            ((h_v'1_US1 pb0).mpr hpb_1)
        · have ha_eq : a = b0 := h_port_inj_on_B a haB b0 hb0B h_eq1
          subst ha_eq
          rw [h_partner_invol v hv a0 ha0B]
          exact (h_same_orbit_iff v' hv' p1 hp1_lt pb0 ((h_v'1_US1 pb0).mpr hpb_1) pa0).mpr
            ((h_v'1_US1 pa0).mpr hpa_1)

    have h_match_eq : cpucSubMatching crs v' = cpucSubMatching crs v := by
      apply h_matching_eq_of_bdry
      intro a haB
      obtain ⟨_, _, _, hpb_in, _⟩ := hMatch_v a haB
      let pa := cpucSubPortOfArc crs a
      have hpa_lt : pa < 4 * m := (h_bdry_port_props a haB).1
      have hpa_fix : sigmaArcFlat crs pa = pa := (h_bdry_port_props a haB).2.2.1
      by_cases hpa_in0 : pa ∈ circleOfFlat crs v p0
      · have ho_t : cpucIsOpenOrbit crs v p0 = true :=
          (h_open_true_iff v p0).mpr ⟨pa, hpa_in0, hpa_fix⟩
        exact (h_S2_open ho_t).2 a haB hpa_in0
      · have hpa_notin2 : pa ∉ circleOfFlat crs v p2 :=
          fun hpa_in2 => hpa_in0 ((h_same_orbit_iff v hv p0 hp0_lt p2 hp2_in0 pa).mp hpa_in2)
        exact (h_passive pa hpa_lt hpa_in0 hpa_notin2 _).mpr hpb_in

    exact ⟨h_match_eq, h_same_v'01, h_part_iff, h_S1_closed, fun ho_t => (h_S2_open ho_t).1⟩


theorem cpuc_ust_attach_matrix_step : TrieAndFracSpec → BipartiteCobordismSpec →
      ∀ (crs : PlanarDiagram) (cs : List Bool) (c : Crossing) (s : Bool) (T : KhTangleComplex),
        IsSubCheckerboard (crs ++ [c]) (cs ++ [s]) →
        ValidTangleComplex (subFrontier crs) (subFrontierCol crs cs) T →
        CpucUstAttachMatrixSpec crs cs c s T :=
by
  intro hTF hCob crs cs c s T hSub hValid
  let bPrev := subFrontier crs
  let bNew := subFrontier (crs ++ [c])
  let col' := subFrontierCol (crs ++ [c]) (cs ++ [s])
  let isPos := c.2.2.2.2
  let h0 : ℤ := if isPos then 0 else -1
  let q0 : ℤ := if isPos then 1 else -2
  let h1 : ℤ := if isPos then 1 else 0
  let q1 : ℤ := if isPos then 2 else -1
  let T' := khAttachUnreducedStep T c none
  have hModel : KhauUnreducedModel bPrev bNew c T T' :=
    kh_attach_unreduced_model_spec hTF hCob crs cs c s T hSub hValid
  have hValidNew : ValidTangleComplex bNew col' T' :=
    kh_attach_model_valid_complex hTF hCob crs cs c s T T' hSub hValid hModel
  have hObjsEq : ∀ nh : ℤ,
      khGetObjs T' nh = (khauDegDescs bPrev c T nh).map (khauObjOfDesc bPrev c T nh) :=
    hModel.2.2.2.1
  have hDiffModelEq : ∀ nh : ℤ, ∀ u < (khGetObjs T' nh).length, ∀ v < (khGetObjs T' (nh + 1)).length,
      tangleDiffEntry T' nh u v = khauDiffModel bPrev c T nh u v :=
    hModel.2.2.2.2.2
  have hObjsLen : ∀ nh : ℤ,
      (khGetObjs T' nh).length = (khauDegDescs bPrev c T nh).length := by
    intro nh
    rw [hObjsEq nh, List.length_map]
  have h_h1_eq : h1 = h0 + 1 := by
    cases hpos : c.2.2.2.2 <;> simp [h0, h1, isPos, hpos]
  have h_nh_sub_h1 : ∀ nh : ℤ, nh - h1 = (nh - h0) - 1 := by
    intro nh; omega
  have h_add_sub_cancel_res : ∀ (h : ℤ) (res : Bool),
      (if res then (h + (if res then h1 else h0)) - h1
       else (h + (if res then h1 else h0)) - h0) = h := by
    intro h res
    cases res <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have h_sub_add_cancel_res : ∀ (nh : ℤ) (res : Bool),
      (if res then nh - h1 else nh - h0) + (if res then h1 else h0) = nh := by
    intro nh res
    cases res <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hGetD_eq_getElem : ∀ {α : Type} (L : List α) (k : ℕ) (hk : k < L.length) (d0 : α),
      L.getD k d0 = L[k] := by
    intro α L k hk d0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  have hBlockMem : ∀ (objs : List (KhMatching × ℤ)) (res : Bool) (d : Bool × ℕ × ℕ),
      d ∈ khauBlockDescs bPrev c objs res ↔
        d.1 = res ∧ d.2.1 < objs.length ∧
        d.2.2 < (1 <<< (khSmoothCrossing bPrev (objs.getD d.2.1 ([], 0)).1 c res).loops.length) := by
    intro objs res d
    unfold khauBlockDescs
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨idx, hidx, hd_map⟩
      rw [List.mem_range] at hidx
      rw [List.mem_map] at hd_map
      obtain ⟨bits, hbits, hEq⟩ := hd_map
      rw [List.mem_range] at hbits
      subst hEq
      exact ⟨rfl, hidx, hbits⟩
    · rintro ⟨hd1, hd2, hd3⟩
      rcases d with ⟨r', idx, bits⟩
      dsimp only at hd1 hd2 hd3
      subst hd1
      refine ⟨idx, List.mem_range.mpr hd2, ?_⟩
      rw [List.mem_map]
      exact ⟨bits, List.mem_range.mpr hd3, rfl⟩
  have hBlockNodup : ∀ (objs : List (KhMatching × ℤ)) (res : Bool),
      (khauBlockDescs bPrev c objs res).Nodup := by
    intro objs res
    unfold khauBlockDescs
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro idx _
      apply List.Nodup.map _ List.nodup_range
      intro b1 b2 hbEq
      exact congrArg (fun p => p.2.2) hbEq
    · apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
      intro i1 i2 hne x hx1 hx2
      rw [List.mem_map] at hx1 hx2
      obtain ⟨b1, _, rfl⟩ := hx1
      obtain ⟨b2, _, hEq⟩ := hx2
      exact hne (congrArg (fun p => p.2.1) hEq).symm
  have hDegDescsNodup : ∀ nh : ℤ, (khauDegDescs bPrev c T nh).Nodup := by
    intro nh
    unfold khauDegDescs
    dsimp only
    rw [List.nodup_append]
    refine ⟨hBlockNodup _ true, hBlockNodup _ false, ?_⟩
    intro x hx1 y hy2 hxy
    subst hxy
    have h1_true := (hBlockMem _ true x).mp hx1 |>.1
    have h2_false := (hBlockMem _ false x).mp hy2 |>.1
    rw [h1_true] at h2_false
    cases h2_false
  have hDegDescsMem : ∀ (nh : ℤ) (res : Bool) (idx bits : ℕ),
      (res, idx, bits) ∈ khauDegDescs bPrev c T nh ↔
        let h := if res then nh - h1 else nh - h0
        idx < (khGetObjs T h).length ∧
        bits < (1 <<< (khSmoothCrossing bPrev ((khGetObjs T h).getD idx ([], 0)).1 c res).loops.length) := by
    intro nh res idx bits
    unfold khauDegDescs
    dsimp only
    rw [List.mem_append, hBlockMem, hBlockMem]
    dsimp only
    have h_eq1 : nh - (if c.2.2.2.2 = true then (0 : ℤ) else -1) - 1 = nh - h1 := by
      change (nh - h0) - 1 = nh - h1
      omega
    have h_eq0 : nh - (if c.2.2.2.2 = true then (0 : ℤ) else -1) = nh - h0 := rfl
    rw [h_eq1, h_eq0]
    cases res <;> simp
  let descEq : (Bool × ℕ × ℕ) → (Bool × ℕ × ℕ) → Bool := fun x y =>
    Bool.beq x.1 y.1 && Nat.beq x.2.1 y.2.1 && Nat.beq x.2.2 y.2.2
  have hDescEq : ∀ x y : Bool × ℕ × ℕ, descEq x y = true ↔ x = y := by
    rintro ⟨r1, i1, b1⟩ ⟨r2, i2, b2⟩
    cases r1 <;> cases r2 <;> simp [descEq, Bool.beq, Nat.beq_eq]
  have hKhauObjEq : ∀ (nh : ℤ) (res : Bool) (idx bits : ℕ),
      khauObjOfDesc bPrev c T nh (res, idx, bits) =
        let h := if res then nh - h1 else nh - h0
        let dq := if res then q1 else q0
        let obj := (khGetObjs T h).getD idx ([], 0)
        let sm := khSmoothCrossing bPrev obj.1 c res
        (sm.mNew, obj.2 + dq + 2 * (khPopcount bits : ℤ) - (sm.loops.length : ℤ)) := by
    intro nh res idx bits
    unfold khauObjOfDesc
    dsimp only [h0, q0, h1, q1, isPos]
    by_cases hpos : c.2.2.2.2 = true
    · have hPosIte : ∀ {α : Type} (x y : α), (if c.2.2.2.2 = true then x else y) = x :=
        fun _ _ => if_pos hpos
      cases res
      · simp only [hPosIte, Bool.false_eq_true, ↓reduceIte]
      · simp only [hPosIte, Bool.false_eq_true, ↓reduceIte]
        have hh : nh - (0 : ℤ) - 1 = nh - 1 := by omega
        rw [hh]
    · have hNegIte : ∀ {α : Type} (x y : α), (if c.2.2.2.2 = true then x else y) = y :=
        fun _ _ => if_neg hpos
      cases res
      · simp only [hNegIte, Bool.false_eq_true, ↓reduceIte]
      · simp only [hNegIte, Bool.false_eq_true, ↓reduceIte]
        have hh : nh - (-1 : ℤ) - 1 = nh - 0 := by omega
        rw [hh]
  let stepUnpack : ℤ → ℕ → Bool × ℕ × ℕ := fun nh nidx =>
    (khauDegDescs bPrev c T nh).getD nidx (false, 0, 0)
  let stepPack : ℤ → Bool → ℕ → ℕ → ℕ := fun h res idx bits =>
    let nh : ℤ := h + (if res then h1 else h0)
    let descs := khauDegDescs bPrev c T nh
    ((List.range descs.length).find? (fun k =>
      descEq (descs.getD k (false, 0, 0)) (res, idx, bits))).getD 0
  refine ⟨hValidNew, stepUnpack, stepPack, ?_, ?_, ?_⟩
  · intro nh nidx hnidx
    let descs := khauDegDescs bPrev c T nh
    have hnidx_d : nidx < descs.length := by
      change nidx < (khauDegDescs bPrev c T nh).length
      rw [← hObjsLen nh]
      exact hnidx
    let rib := stepUnpack nh nidx
    let res := rib.1
    let idx := rib.2.1
    let bits := rib.2.2
    let h := if res then nh - h1 else nh - h0
    let dq := if res then q1 else q0
    let obj := (khGetObjs T h).getD idx ([], 0)
    let sm := khSmoothCrossing bPrev obj.1 c res
    have hrib_eq : (res, idx, bits) = rib := rfl
    have hrib_elem : rib = descs[nidx] := hGetD_eq_getElem descs nidx hnidx_d (false, 0, 0)
    have hrib_mem : (res, idx, bits) ∈ descs := by
      rw [hrib_eq, hrib_elem]
      exact List.getElem_mem hnidx_d
    obtain ⟨hIdxLt, hBitsLt⟩ := (hDegDescsMem nh res idx bits).mp hrib_mem
    have hPackEq : stepPack h res idx bits = nidx := by
      have hNhBack : h + (if res then h1 else h0) = nh := h_sub_add_cancel_res nh res
      change ((List.range (khauDegDescs bPrev c T (h + if res then h1 else h0)).length).find? (fun k =>
        descEq ((khauDegDescs bPrev c T (h + if res then h1 else h0)).getD k (false, 0, 0))
          (res, idx, bits))).getD 0 = nidx
      rw [hNhBack]
      change ((List.range descs.length).find? (fun k =>
        descEq (descs.getD k (false, 0, 0)) (res, idx, bits))).getD 0 = nidx
      cases hFind : (List.range descs.length).find? (fun k =>
          descEq (descs.getD k (false, 0, 0)) (res, idx, bits)) with
      | none =>
          exfalso
          have hNone := (List.find?_eq_none.mp hFind) nidx (List.mem_range.mpr hnidx_d)
          have hSelf : descEq (descs.getD nidx (false, 0, 0)) (res, idx, bits) = true :=
            (hDescEq _ _).mpr hrib_eq.symm
          exact hNone hSelf
      | some j =>
          have hj_lt : j < descs.length := List.mem_range.mp (List.mem_of_find?_eq_some hFind)
          have hj_pred := List.find?_some hFind
          have hj_eq : descs.getD j (false, 0, 0) = (res, idx, bits) :=
            (hDescEq _ _).mp hj_pred
          have hj_elem : descs[j] = descs[nidx] := by
            rw [← hGetD_eq_getElem descs j hj_lt (false, 0, 0), hj_eq, hrib_eq, hrib_elem]
          have hj_idx : j = nidx := (hDegDescsNodup nh).getElem_inj_iff.mp hj_elem
          simp [hj_idx]
    have hObjVal : (khGetObjs T' nh).getD nidx ([], 0) =
        (sm.mNew, obj.2 + dq + 2 * (khPopcount bits : ℤ) - (sm.loops.length : ℤ)) := by
      rw [hObjsEq nh, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hnidx_d]
      change khauObjOfDesc bPrev c T nh descs[nidx] =
        (sm.mNew, obj.2 + dq + 2 * (khPopcount bits : ℤ) - (sm.loops.length : ℤ))
      rw [← hrib_elem, ← hrib_eq]
      exact hKhauObjEq nh res idx bits
    exact ⟨hIdxLt, hBitsLt, hPackEq, hObjVal⟩
  · intro h res idx bits hIdxLt obj sm hBitsLt nh
    let descs := khauDegDescs bPrev c T nh
    have hSubBack : (if res then nh - h1 else nh - h0) = h := h_add_sub_cancel_res h res
    have hMem : (res, idx, bits) ∈ descs := by
      change (res, idx, bits) ∈ khauDegDescs bPrev c T nh
      rw [hDegDescsMem nh res idx bits]
      change idx < (khGetObjs T (if res then nh - h1 else nh - h0)).length ∧
        bits < (1 <<< (khSmoothCrossing bPrev
          ((khGetObjs T (if res then nh - h1 else nh - h0)).getD idx ([], 0)).1 c res).loops.length)
      rw [hSubBack]
      exact ⟨hIdxLt, hBitsLt⟩
    obtain ⟨k, hk_lt, hk_elem⟩ := List.mem_iff_getElem.mp hMem
    have hk_getD : descs.getD k (false, 0, 0) = (res, idx, bits) := by
      rw [hGetD_eq_getElem descs k hk_lt (false, 0, 0)]
      exact hk_elem
    change stepPack h res idx bits < (khGetObjs T' nh).length ∧
      stepUnpack nh (stepPack h res idx bits) = (res, idx, bits)
    rw [hObjsLen nh]
    change stepPack h res idx bits < descs.length ∧
      descs.getD (stepPack h res idx bits) (false, 0, 0) = (res, idx, bits)
    have hPackDef : stepPack h res idx bits =
        ((List.range descs.length).find? (fun j =>
          descEq (descs.getD j (false, 0, 0)) (res, idx, bits))).getD 0 := rfl
    rw [hPackDef]
    cases hFind : (List.range descs.length).find? (fun j =>
        descEq (descs.getD j (false, 0, 0)) (res, idx, bits)) with
    | none =>
        exfalso
        have hNone := (List.find?_eq_none.mp hFind) k (List.mem_range.mpr hk_lt)
        exact hNone ((hDescEq _ _).mpr hk_getD)
    | some pk =>
        have hpk_lt : pk < descs.length := List.mem_range.mp (List.mem_of_find?_eq_some hFind)
        have hpk_pred := List.find?_some hFind
        have hpk_eq : descs.getD pk (false, 0, 0) = (res, idx, bits) :=
          (hDescEq _ _).mp hpk_pred
        exact ⟨hpk_lt, hpk_eq⟩
  · intro nh ns nt outM hns hnt
    have hDE := congrFun (hDiffModelEq nh ns hns nt hnt) outM
    change tangleDiffEntry T' nh ns nt outM =
      (let rib0 := (khauDegDescs bPrev c T nh).getD ns (false, 0, 0)
       let rib1 := (khauDegDescs bPrev c T (nh + 1)).getD nt (false, 0, 0)
       let res0 := rib0.1
       let idx0 := rib0.2.1
       let b0 := rib0.2.2
       let res1 := rib1.1
       let idx1 := rib1.2.1
       let b1 := rib1.2.2
       let hs := if res0 then nh - h1 else nh - h0
       let ht := if res1 then (nh + 1) - h1 else (nh + 1) - h0
       let M0 := ((khGetObjs T hs).getD idx0 ([], 0)).1
       let M1 := ((khGetObjs T ht).getD idx1 ([], 0)).1
       match res0, res1 with
       | false, false =>
           horizAttachMap bPrev c false M0 M1 (tangleDiffEntry T hs idx0 idx1) b0 b1 outM
       | true, true =>
           horizAttachMap bPrev c true M0 M1 (tangleDiffEntry T hs idx0 idx1) b0 b1 outM
       | false, true =>
           if idx0 = idx1 then
             (if khIntEven hs then (1 : ℚ) else -1) * horizSaddleMap bPrev c M0 b0 b1 outM
           else 0
       | true, false => 0)
    rw [hDE]
    unfold khauDiffModel
    have h0_fold : (if c.2.2.2.2 = true then (0 : ℤ) else -1) = h0 := rfl
    rcases (khauDegDescs bPrev c T nh).getD ns (false, 0, 0) with ⟨res0, idx0, b0⟩
    rcases (khauDegDescs bPrev c T (nh + 1)).getD nt (false, 0, 0) with ⟨res1, idx1, b1⟩
    dsimp only
    rw [h0_fold]
    cases res0 <;> cases res1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have heq : nh - h0 + 1 = nh + 1 - h0 := by omega
      rw [heq]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hidx : idx0 = idx1
      · rw [if_pos hidx, if_pos hidx]
      · rw [if_neg hidx, if_neg hidx]
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have heq1 : nh - h0 - 1 = nh - h1 := by omega
      have heq2 : nh - h0 = nh + 1 - h1 := by omega
      rw [heq1, heq2]


theorem cpuc_ust_shf_port_and_smoothing_bridge : BipartiteCobordismSpec → MatchingGenusSpec →
    ∀ (crs : PlanarDiagram) (cs : List Bool) (c : Crossing) (s : Bool),
      IsSubCheckerboard (crs ++ [c]) (cs ++ [s]) →
      CpucUstOrbitSpec crs cs →
      CpucUstOrbitSpec (crs ++ [c]) (cs ++ [s]) →
      CpucUstSmoothBridgeSpec crs c :=
by
  intro hCob hMG crs cs c s hSub hOrbPrev hOrbNew
  let m := crs.length
  let crs' := crs ++ [c]
  let bPrev := subFrontier crs
  let bNew := subFrontier crs'
  let kB := bPrev.length
  let nNodes := kB + 4
  let cArcs : List ℕ := [c.1, c.2.1, c.2.2.1, c.2.2.2.1]
  let nodeLbl : List ℕ := bPrev ++ cArcs
  let ι := cpucUstNodePort crs
  let smBase := khSmoothCrossing bPrev [] c false
  let glues := smBase.glues
  let openPairs := smBase.openPairs
  let openNds := openPairs.map Prod.snd
  let ndOfLbl (lbl : ℕ) : ℕ := ((openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0

  
  have h_ble_t : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
  have h_ble_f : ∀ a b : ℕ, Nat.ble a b = false ↔ b < a := by
    intro a b; rw [Bool.eq_false_iff, Ne, h_ble_t]; omega
  have h_blt_t : ∀ a b : ℕ, Nat.blt a b = true ↔ a < b := fun _ _ => of_eq Nat.blt_eq
  have h_blt_f : ∀ a b : ℕ, Nat.blt a b = false ↔ b ≤ a := by
    intro a b; rw [Bool.eq_false_iff, Ne, h_blt_t]; omega

  have h_getD_mem : ∀ (l : List ℕ) (i : ℕ), i < l.length → l.getD i 0 ∈ l := by
    intro l i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  have h_getD_inj : ∀ (l : List ℕ), l.Nodup → ∀ i j : ℕ,
      i < l.length → j < l.length → l.getD i 0 = l.getD j 0 → i = j := by
    intro l hnd i j hi hj heq
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at heq
    exact hnd.getElem_inj_iff.mp heq
  have h_mem_getD : ∀ (l : List ℕ) (a : ℕ), a ∈ l → ∃ i < l.length, l.getD i 0 = a := by
    intro l a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    refine ⟨i, hi, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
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
    | cons x xs ih => exact (h_ins_perm x (sortNatList xs)).trans (ih.cons x)

  have h_ins_sorted : ∀ (x : ℕ) (ys : List ℕ),
      List.Pairwise (· ≤ ·) ys → List.Pairwise (· ≤ ·) (insertSortedNat x ys) := by
    intro x ys hpw
    induction ys with
    | nil => simp [insertSortedNat]
    | cons y ys ih =>
        rw [List.pairwise_cons] at hpw
        unfold insertSortedNat
        cases hxy : Nat.ble x y
        · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
          refine ⟨fun z hz => ?_, ih hpw.2⟩
          rcases List.mem_cons.mp ((h_ins_perm x ys).subset hz) with hzx | hzy
          · have := (h_ble_f x y).mp hxy; omega
          · exact hpw.1 z hzy
        · simp only [↓reduceIte]
          rw [List.pairwise_cons]
          have hle : x ≤ y := (h_ble_t x y).mp hxy
          refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hpw⟩
          rcases List.mem_cons.mp hz with rfl | hzy
          · exact hle
          · exact le_trans hle (hpw.1 z hzy)

  have h_sort_sorted : ∀ xs : List ℕ, List.Pairwise (· ≤ ·) (sortNatList xs) := by
    intro xs
    induction xs with
    | nil => simp [sortNatList]
    | cons x xs ih => exact h_ins_sorted x (sortNatList xs) ih

  have h_dedup_spec : ∀ ys : List ℕ, List.Pairwise (· ≤ ·) ys →
      List.Pairwise (· < ·) (khDedupSortedNat ys) ∧
      ∀ a : ℕ, (a ∈ khDedupSortedNat ys ↔ a ∈ ys) := by
    intro ys
    induction ys with
    | nil => intro _; simp [khDedupSortedNat]
    | cons x rest ih =>
        intro hpw
        cases rest with
        | nil => simp [khDedupSortedNat]
        | cons y tl =>
            rw [List.pairwise_cons] at hpw
            obtain ⟨ih_lt, ih_mem⟩ := ih hpw.2
            have hxy_le : x ≤ y := hpw.1 y List.mem_cons_self
            unfold khDedupSortedNat
            cases hbeq : Nat.beq x y
            · have hne : x ≠ y := fun h => by subst h; simp at hbeq
              have hlt : x < y := by omega
              simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
              refine ⟨⟨fun z hz => ?_, ih_lt⟩, fun a => by simp only [List.mem_cons, ih_mem]⟩
              rw [ih_mem, List.mem_cons] at hz
              rcases hz with rfl | hztl
              · exact hlt
              · have hyz : y ≤ z := (List.pairwise_cons.mp hpw.2).1 z hztl
                omega
            · have heq : x = y := Nat.eq_of_beq_eq_true hbeq
              subst heq
              simp only [↓reduceIte]
              refine ⟨ih_lt, fun a => ?_⟩
              rw [ih_mem]
              simp only [List.mem_cons]
              exact ⟨fun h => Or.inr h, fun h => h.elim Or.inl id⟩

  
  have hCobStep := hCob.2.2.2 crs cs c s hSub
  have hSubPrev : IsSubCheckerboard crs cs := hCobStep.1
  have hBipPrev : IsBipartiteFrontier bPrev (subFrontierCol crs cs) := hCob.2.1 crs cs hSubPrev
  have hBipNew : IsBipartiteFrontier bNew (subFrontierCol crs' (cs ++ [s])) :=
    hCob.2.1 crs' (cs ++ [s]) hSub
  have hB1 : List.Pairwise (· < ·) bPrev := hBipPrev.1
  have hB2 : List.Pairwise (· < ·) bNew := hBipNew.1
  have hNdPrev : bPrev.Nodup := hB1.nodup
  have hNdNew : bNew.Nodup := hB2.nodup

  rcases hOrbPrev with ⟨hOP_len, hOP_cnt2, hOP_cnt1, hOP_arc, hOP_port, _, _, hOP_dyn⟩
  rcases hOrbNew with ⟨hON_len, hON_cnt2, hON_cnt1, hON_arc, hON_port, _, _, hON_dyn⟩

  have hLenCrs' : crs'.length = m + 1 := by simp [crs', m]
  have hON_len' : (diagramAllArcsFlat crs').length = 4 * (m + 1) := by
    rw [hON_len, hLenCrs']
  have hArcsAppend : diagramAllArcsFlat crs' = diagramAllArcsFlat crs ++ cArcs := by
    unfold diagramAllArcsFlat
    dsimp only [crs', cArcs]
    rw [List.flatMap_append]
    rfl
  have hLenNodeLbl : nodeLbl.length = nNodes := by simp [nodeLbl, nNodes, kB, cArcs]

  
  have hB3 : ∀ nd < nNodes,
      ι nd < 4 * (m + 1) ∧
      (diagramAllArcsFlat crs').getD (ι nd) 0 = nodeLbl.getD nd 0 := by
    intro nd hnd
    dsimp only [ι, cpucUstNodePort]
    by_cases hlt : nd < kB
    · rw [if_pos hlt]
      have ha_mem : bPrev.getD nd 0 ∈ bPrev := h_getD_mem bPrev nd hlt
      obtain ⟨hPortLt, hPortLbl, _⟩ := hOP_port (bPrev.getD nd 0) ha_mem
      refine ⟨by change cpucSubPortOfArc crs (bPrev.getD nd 0) < 4 * (crs.length + 1); omega, ?_⟩
      rw [hArcsAppend, List.getD_append _ _ 0 _ (by rw [hOP_len]; exact hPortLt), hPortLbl]
      dsimp only [nodeLbl]
      rw [List.getD_append bPrev cArcs 0 nd hlt]
    · rw [if_neg hlt]
      have hge : kB ≤ nd := Nat.le_of_not_lt hlt
      refine ⟨by change 4 * m + (nd - kB) < 4 * (m + 1); omega, ?_⟩
      change (diagramAllArcsFlat crs').getD (4 * m + (nd - kB)) 0 = (bPrev ++ cArcs).getD nd 0
      rw [hArcsAppend,
          List.getD_append_right (diagramAllArcsFlat crs) cArcs 0 (4 * m + (nd - kB))
            (by rw [hOP_len]; omega),
          List.getD_append_right bPrev cArcs 0 nd hge, hOP_len]
      have hsub : 4 * m + (nd - kB) - 4 * m = nd - kB := by omega
      rw [hsub]

  
  have h_iota_lt_iff : ∀ nd < nNodes, ι nd < 4 * m ↔ nd < kB := by
    intro nd hnd
    dsimp only [ι, cpucUstNodePort]
    by_cases hlt : nd < kB
    · rw [if_pos hlt]
      exact ⟨fun _ => hlt, fun _ => (hOP_port _ (h_getD_mem bPrev nd hlt)).1⟩
    · rw [if_neg hlt]
      change 4 * m + (nd - kB) < 4 * m ↔ nd < kB
      omega

  have hB4 : ∀ nd1 < nNodes, ∀ nd2 < nNodes, ι nd1 = ι nd2 → nd1 = nd2 := by
    intro nd1 h1 nd2 h2 heq
    by_cases hlt1 : nd1 < kB
    · have hlt2 : nd2 < kB := (h_iota_lt_iff nd2 h2).mp (by rw [← heq]; exact (h_iota_lt_iff nd1 h1).mpr hlt1)
      have hL1 := (hB3 nd1 h1).2
      have hL2 := (hB3 nd2 h2).2
      rw [heq, hL2] at hL1
      dsimp only [nodeLbl] at hL1
      rw [List.getD_append bPrev cArcs 0 nd1 hlt1, List.getD_append bPrev cArcs 0 nd2 hlt2] at hL1
      exact h_getD_inj bPrev hNdPrev nd1 nd2 hlt1 hlt2 hL1.symm
    · have hlt2 : ¬ (nd2 < kB) := fun h => hlt1 ((h_iota_lt_iff nd1 h1).mp (by rw [heq]; exact (h_iota_lt_iff nd2 h2).mpr h))
      dsimp only [ι, cpucUstNodePort] at heq
      rw [if_neg hlt1, if_neg hlt2] at heq
      change 4 * m + (nd1 - kB) = 4 * m + (nd2 - kB) at heq
      omega

  
  have hB5 : ∀ p < 4 * (m + 1),
      (∃ nd < nNodes, ι nd = p) ↔ (4 * m ≤ p ∨ sigmaArcFlat crs p = p) := by
    intro p hp
    constructor
    · rintro ⟨nd, hnd, rfl⟩
      by_cases hlt : nd < kB
      · right
        have ha_mem : bPrev.getD nd 0 ∈ bPrev := h_getD_mem bPrev nd hlt
        have h_eq_port : ι nd = cpucSubPortOfArc crs (bPrev.getD nd 0) := if_pos hlt
        rw [h_eq_port]
        obtain ⟨hPortLt, hPortLbl, _⟩ := hOP_port (bPrev.getD nd 0) ha_mem
        exact (hOP_arc _ hPortLt).2.2.2.1.mpr (by rw [hPortLbl]; exact ha_mem)
      · left
        have : ¬ (ι nd < 4 * m) := fun h => hlt ((h_iota_lt_iff nd hnd).mp h)
        omega
    · intro hor
      by_cases hp4 : 4 * m ≤ p
      · refine ⟨kB + (p - 4 * m), by omega, ?_⟩
        dsimp only [ι, cpucUstNodePort]
        rw [if_neg (by change ¬ (kB + (p - 4 * m) < kB); omega)]
        change 4 * m + (kB + (p - 4 * m) - kB) = p
        omega
      · have hplt : p < 4 * m := by omega
        rcases hor with hge | hfix
        · omega
        · have ha_mem : (diagramAllArcsFlat crs).getD p 0 ∈ bPrev :=
            (hOP_arc p hplt).2.2.2.1.mp hfix
          have hp_eq : p = cpucSubPortOfArc crs ((diagramAllArcsFlat crs).getD p 0) :=
            (hOP_port _ ha_mem).2.2 p hplt rfl
          obtain ⟨nd, hnd_lt, hnd_eq⟩ := h_mem_getD bPrev _ ha_mem
          refine ⟨nd, by omega, ?_⟩
          dsimp only [ι, cpucUstNodePort]
          rw [if_pos hnd_lt, hnd_eq, ← hp_eq]

  
  have hB6 : ∀ p < 4 * m, sigmaArcFlat crs p ≠ p → sigmaArcFlat crs' p = sigmaArcFlat crs p := by
    intro p hp hne
    let q := sigmaArcFlat crs p
    obtain ⟨hq_lt, _, hq_lbl, _, _⟩ := hOP_arc p hp
    have hp_lt' : p < 4 * crs'.length := by rw [hLenCrs']; omega
    have hq_lt' : q < 4 * crs'.length := by rw [hLenCrs']; omega
    apply (hON_arc p hp_lt').2.2.2.2 q hq_lt' hne
    rw [hArcsAppend,
        List.getD_append _ _ 0 q (by rw [hOP_len]; exact hq_lt),
        List.getD_append _ _ 0 p (by rw [hOP_len]; exact hp)]
    exact hq_lbl

  
  have hB8 : openPairs.map Prod.fst = bNew := by
    let v0 := List.replicate m false
    have hv0 : v0.length = m := List.length_replicate
    have hM0 : IsBipartiteMatching bPrev (subFrontierCol crs cs) (cpucSubMatching crs v0) :=
      (hOP_dyn v0 hv0).2.2.2.2.2.2.2.1
    exact (hCobStep.2.2.1 (cpucSubMatching crs v0) false hM0).1

  have hB7 : ∀ (M : KhMatching) (res : Bool),
      (khSmoothCrossing bPrev M c res).glues = glues ∧
      (khSmoothCrossing bPrev M c res).openPairs = openPairs ∧
      (khSmoothCrossing bPrev M c res).bNew = bNew := by
    intro M res
    refine ⟨rfl, rfl, ?_⟩
    exact hB8

  
  let distinctLbls := khDedupSortedNat (sortNatList nodeLbl)
  obtain ⟨hPwDist, hMemDist_raw⟩ := h_dedup_spec (sortNatList nodeLbl) (h_sort_sorted nodeLbl)
  have hNdDist : distinctLbls.Nodup := hPwDist.nodup
  have hMemDist : ∀ a : ℕ, a ∈ distinctLbls ↔ a ∈ nodeLbl := by
    intro a
    rw [hMemDist_raw, (h_sort_perm nodeLbl).mem_iff]

  have h_range_map_getD : ∀ L : List ℕ, (List.range L.length).map (fun i => L.getD i 0) = L := by
    intro L
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h2, Option.getD_some]

  have h_filter_beq_count : ∀ (L : List ℕ) (a : ℕ),
      (L.filter (fun x => Nat.beq x a)).length = L.count a := by
    intro L a
    induction L with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.filter_cons, List.count_cons]
        by_cases hxa : x = a
        · subst hxa; simp [ih]
        · have hbf : Nat.beq x a = false := by
            rw [Bool.eq_false_iff]; intro h; exact hxa (Nat.eq_of_beq_eq_true h)
          have hbe : (x == a) = false := beq_false_of_ne hxa
          simp [hbf, hbe, ih]

  have h_range_filter_len : ∀ (L : List ℕ) (a : ℕ),
      ((List.range L.length).filter (fun i => Nat.beq (L.getD i 0) a)).length = L.count a := by
    intro L a
    have hm := congrArg (fun xs : List ℕ => (xs.filter (fun x => Nat.beq x a)).length) (h_range_map_getD L)
    rw [List.filter_map, List.length_map] at hm
    exact hm.trans (h_filter_beq_count L a)

  let occs (lbl : ℕ) : List ℕ :=
    (List.range nNodes).filter (fun nd => Nat.beq (nodeLbl.getD nd 0) lbl)
  let portsOf (lbl : ℕ) : List ℕ :=
    (List.range (4 * (m + 1))).filter (fun p => Nat.beq ((diagramAllArcsFlat crs').getD p 0) lbl)

  have h_occs_pw : ∀ lbl : ℕ, List.Pairwise (· < ·) (occs lbl) :=
    fun lbl => List.pairwise_lt_range.filter _
  have h_occs_nd : ∀ lbl : ℕ, (occs lbl).Nodup := fun lbl => (h_occs_pw lbl).nodup
  have h_ports_nd : ∀ lbl : ℕ, (portsOf lbl).Nodup :=
    fun lbl => (List.pairwise_lt_range.filter _).nodup

  have h_nodup_same_mem_len : ∀ (l₁ l₂ : List ℕ),
      l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.length = l₂.length := by
    intro l₁ l₂ h1 h2 hmem
    have hp : l₁.Perm l₂ := by
      rw [List.perm_iff_count]
      intro x
      rw [h1.count, h2.count]
      by_cases hx : x ∈ l₁
      · rw [if_pos hx, if_pos ((hmem x).mp hx)]
      · rw [if_neg hx, if_neg (fun h => hx ((hmem x).mpr h))]
    exact hp.length_eq

  have h_fiber_len : ∀ lbl ∈ nodeLbl,
      1 ≤ (occs lbl).length ∧
      (occs lbl).length = (diagramAllArcsFlat crs').count lbl ∧
      (diagramAllArcsFlat crs').count lbl ≤ 2 := by
    intro lbl hlbl
    have h_occs_cnt : (occs lbl).length = nodeLbl.count lbl := by
      dsimp only [occs]
      rw [← hLenNodeLbl]
      exact h_range_filter_len nodeLbl lbl
    have h_ge1 : 1 ≤ (occs lbl).length := by
      rw [h_occs_cnt]
      exact List.count_pos_iff.mpr hlbl
    have h_ports_cnt : (portsOf lbl).length = (diagramAllArcsFlat crs').count lbl := by
      dsimp only [portsOf]
      rw [← hON_len']
      exact h_range_filter_len (diagramAllArcsFlat crs') lbl
    have h_map_nd : ((occs lbl).map ι).Nodup := by
      rw [List.nodup_map_iff_inj_on (h_occs_nd lbl)]
      intro x hx y hy heq
      have hx_lt : x < nNodes := List.mem_range.mp (List.mem_of_mem_filter hx)
      have hy_lt : y < nNodes := List.mem_range.mp (List.mem_of_mem_filter hy)
      exact hB4 x hx_lt y hy_lt heq
    have h_same_mem : ∀ p : ℕ, p ∈ (occs lbl).map ι ↔ p ∈ portsOf lbl := by
      intro p
      constructor
      · intro hp
        obtain ⟨nd, hnd_occ, rfl⟩ := List.mem_map.mp hp
        rw [List.mem_filter, List.mem_range] at hnd_occ
        have hnd_lbl : nodeLbl.getD nd 0 = lbl := Nat.eq_of_beq_eq_true hnd_occ.2
        obtain ⟨h_ilt, h_ilbl⟩ := hB3 nd hnd_occ.1
        rw [List.mem_filter, List.mem_range]
        refine ⟨h_ilt, ?_⟩
        rw [h_ilbl, hnd_lbl]
        simp
      · intro hp
        rw [List.mem_filter, List.mem_range] at hp
        have hp_lbl : (diagramAllArcsFlat crs').getD p 0 = lbl := Nat.eq_of_beq_eq_true hp.2
        have h_in_im : ∃ nd < nNodes, ι nd = p := by
          by_contra h_not_im
          have h_not_or := mt (hB5 p hp.1).mpr h_not_im
          push_neg at h_not_or
          obtain ⟨hp_lt4m, hp_nfix⟩ := h_not_or
          have hp_lbl_old : (diagramAllArcsFlat crs).getD p 0 = lbl := by
            rw [hArcsAppend, List.getD_append _ _ 0 p (by rw [hOP_len]; exact hp_lt4m)] at hp_lbl
            exact hp_lbl
          have h_not_bPrev : lbl ∉ bPrev := by
            intro hb
            apply hp_nfix
            exact (hOP_arc p hp_lt4m).2.2.2.1.mpr (by rw [hp_lbl_old]; exact hb)
          have h_in_old : lbl ∈ diagramAllArcsFlat crs := by
            rw [← hp_lbl_old]
            exact h_getD_mem (diagramAllArcsFlat crs) p (by rw [hOP_len]; exact hp_lt4m)
          have h_cnt_ge1 : 1 ≤ (diagramAllArcsFlat crs).count lbl :=
            List.count_pos_iff.mpr h_in_old
          have h_cnt_ne1 : (diagramAllArcsFlat crs).count lbl ≠ 1 :=
            fun hc1 => h_not_bPrev ((hOP_cnt1 lbl).mpr hc1)
          have h_cnt_le2 : (diagramAllArcsFlat crs).count lbl ≤ 2 := hOP_cnt2 lbl
          have h_cnt_eq2 : (diagramAllArcsFlat crs).count lbl = 2 := by omega
          have h_cnt_tot : (diagramAllArcsFlat crs').count lbl ≤ 2 := hON_cnt2 lbl
          rw [hArcsAppend, List.count_append, h_cnt_eq2] at h_cnt_tot
          have h_cnt_c0 : cArcs.count lbl = 0 := by omega
          have h_not_cArcs : lbl ∉ cArcs := fun hc => by
            have := List.count_pos_iff.mpr hc; omega
          rcases List.mem_append.mp hlbl with hb | hc
          · exact h_not_bPrev hb
          · exact h_not_cArcs hc
        obtain ⟨nd, hnd_lt, rfl⟩ := h_in_im
        apply List.mem_map_of_mem
        rw [List.mem_filter, List.mem_range]
        refine ⟨hnd_lt, ?_⟩
        have h_nlbl : nodeLbl.getD nd 0 = lbl := by
          rw [← (hB3 nd hnd_lt).2, hp_lbl]
        rw [h_nlbl]
        simp
    have h_len_eq := h_nodup_same_mem_len ((occs lbl).map ι) (portsOf lbl) h_map_nd (h_ports_nd lbl) h_same_mem
    rw [List.length_map, h_ports_cnt] at h_len_eq
    exact ⟨h_ge1, h_len_eq, hON_cnt2 lbl⟩

  let glueOf (lbl : ℕ) : List (ℕ × ℕ) :=
    match occs lbl with
    | [n1, n2] => [(n1, n2)]
    | _ => []
  let openOf (lbl : ℕ) : List (ℕ × ℕ) :=
    match occs lbl with
    | [n1] => [(lbl, n1)]
    | _ => []
  let stepGO (st : List (ℕ × ℕ) × List (ℕ × ℕ)) (lbl : ℕ) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
    match occs lbl with
    | [n1, n2] => (st.1 ++ [(n1, n2)], st.2)
    | [n1] => (st.1, st.2 ++ [(lbl, n1)])
    | _ => st

  have h_fold_go : ∀ (ls : List ℕ) (gs0 ops0 : List (ℕ × ℕ)),
      ls.foldl stepGO (gs0, ops0) = (gs0 ++ ls.flatMap glueOf, ops0 ++ ls.flatMap openOf) := by
    intro ls
    induction ls with
    | nil => intro gs0 ops0; simp
    | cons l rest ih =>
        intro gs0 ops0
        simp only [List.foldl_cons, List.flatMap_cons]
        dsimp only [stepGO]
        cases hoc : occs l with
        | nil =>
            rw [ih gs0 ops0]
            have hg0 : glueOf l = [] := by dsimp only [glueOf]; rw [hoc]
            have ho0 : openOf l = [] := by dsimp only [openOf]; rw [hoc]
            rw [hg0, ho0]; simp
        | cons n1 tl =>
            cases tl with
            | nil =>
                rw [ih gs0 (ops0 ++ [(l, n1)])]
                have hg0 : glueOf l = [] := by dsimp only [glueOf]; rw [hoc]
                have ho0 : openOf l = [(l, n1)] := by dsimp only [openOf]; rw [hoc]
                rw [hg0, ho0]; simp [List.append_assoc]
            | cons n2 tl2 =>
                cases tl2 with
                | nil =>
                    rw [ih (gs0 ++ [(n1, n2)]) ops0]
                    have hg0 : glueOf l = [(n1, n2)] := by dsimp only [glueOf]; rw [hoc]
                    have ho0 : openOf l = [] := by dsimp only [openOf]; rw [hoc]
                    rw [hg0, ho0]; simp [List.append_assoc]
                | cons n3 tl3 =>
                    rw [ih gs0 ops0]
                    have hg0 : glueOf l = [] := by dsimp only [glueOf]; rw [hoc]
                    have ho0 : openOf l = [] := by dsimp only [openOf]; rw [hoc]
                    rw [hg0, ho0]; simp

  have h_go_eq : (glues, openPairs) = (distinctLbls.flatMap glueOf, distinctLbls.flatMap openOf) := by
    have hraw := h_fold_go distinctLbls [] []
    simp only [List.nil_append] at hraw
    exact hraw

  have h_glues_eq : glues = distinctLbls.flatMap glueOf := congrArg Prod.fst h_go_eq
  have h_ops_eq : openPairs = distinctLbls.flatMap openOf := congrArg Prod.snd h_go_eq

  
  have hB12 : ∀ g ∈ glues,
      g.1 < g.2 ∧ kB ≤ g.2 ∧ g.2 < nNodes ∧
      sigmaArcFlat crs' (ι g.1) = ι g.2 ∧
      sigmaArcFlat crs' (ι g.2) = ι g.1 := by
    intro g hg
    rw [h_glues_eq, List.mem_flatMap] at hg
    obtain ⟨lbl, hlbl_d, hg_in⟩ := hg
    dsimp only [glueOf] at hg_in
    cases hoccs : occs lbl with
    | nil => simp [hoccs] at hg_in
    | cons n1 tl =>
        cases tl with
        | nil => simp [hoccs] at hg_in
        | cons n2 tl2 =>
            cases tl2 with
            | cons n3 tl3 => simp [hoccs] at hg_in
            | nil =>
                simp only [hoccs, List.mem_singleton] at hg_in
                subst hg_in
                have hpw := h_occs_pw lbl
                rw [hoccs, List.pairwise_cons] at hpw
                have hn1_lt_n2 : n1 < n2 := hpw.1 n2 List.mem_cons_self
                have hn1_occ : n1 ∈ occs lbl := by rw [hoccs]; simp
                have hn2_occ : n2 ∈ occs lbl := by rw [hoccs]; simp
                rw [List.mem_filter, List.mem_range] at hn1_occ hn2_occ
                have hn1_lbl : nodeLbl.getD n1 0 = lbl := Nat.eq_of_beq_eq_true hn1_occ.2
                have hn2_lbl : nodeLbl.getD n2 0 = lbl := Nat.eq_of_beq_eq_true hn2_occ.2
                have hkB_n2 : kB ≤ n2 := by
                  by_contra hlt2
                  have hn2_kB : n2 < kB := Nat.lt_of_not_le hlt2
                  have hn1_kB : n1 < kB := by omega
                  dsimp only [nodeLbl] at hn1_lbl hn2_lbl
                  rw [List.getD_append bPrev cArcs 0 n1 hn1_kB] at hn1_lbl
                  rw [List.getD_append bPrev cArcs 0 n2 hn2_kB] at hn2_lbl
                  have heq := h_getD_inj bPrev hNdPrev n1 n2 hn1_kB hn2_kB (hn1_lbl.trans hn2_lbl.symm)
                  omega
                obtain ⟨hi1_lt, hi1_lbl⟩ := hB3 n1 hn1_occ.1
                obtain ⟨hi2_lt, hi2_lbl⟩ := hB3 n2 hn2_occ.1
                have hi1_lt' : ι n1 < 4 * crs'.length := by rw [hLenCrs']; exact hi1_lt
                have hi2_lt' : ι n2 < 4 * crs'.length := by rw [hLenCrs']; exact hi2_lt
                have hine : ι n1 ≠ ι n2 := fun h => by
                  have := hB4 n1 hn1_occ.1 n2 hn2_occ.1 h; omega
                have hlbl_eq : (diagramAllArcsFlat crs').getD (ι n2) 0 =
                    (diagramAllArcsFlat crs').getD (ι n1) 0 := by
                  rw [hi1_lbl, hi2_lbl, hn1_lbl, hn2_lbl]
                exact ⟨hn1_lt_n2, hkB_n2, hn2_occ.1,
                  (hON_arc (ι n1) hi1_lt').2.2.2.2 (ι n2) hi2_lt' hine.symm hlbl_eq,
                  (hON_arc (ι n2) hi2_lt').2.2.2.2 (ι n1) hi1_lt' hine hlbl_eq.symm⟩

  
  have h_lbl_split_cnt : ∀ lbl ∈ distinctLbls, ∀ x : ℕ,
      ((glueOf lbl).flatMap (fun g => [g.1, g.2])).count x +
        ((openOf lbl).map Prod.snd).count x = (occs lbl).count x := by
    intro lbl hlbl_d x
    have hlbl_in : lbl ∈ nodeLbl := (hMemDist lbl).mp hlbl_d
    obtain ⟨hge1, hlen_eq, hle2⟩ := h_fiber_len lbl hlbl_in
    dsimp only [glueOf, openOf]
    cases hoccs : occs lbl with
    | nil => rw [hoccs] at hge1; simp at hge1
    | cons n1 tl =>
        cases tl with
        | nil => simp
        | cons n2 tl2 =>
            cases tl2 with
            | nil => simp
            | cons n3 tl3 =>
                rw [hoccs] at hlen_eq
                simp only [List.length_cons] at hlen_eq
                omega

  have h_flat_count_sum : ∀ {α : Type} (ls : List α) (f : α → List ℕ) (x : ℕ),
      (ls.flatMap f).count x = (ls.map (fun a => (f a).count x)).sum := by
    intro α ls f x
    induction ls with
    | nil => simp
    | cons a as ih => simp [List.flatMap_cons, List.count_append, ih]

  have hB11 : (glues.flatMap (fun g => [g.1, g.2]) ++ openNds).Perm (List.range nNodes) := by
    rw [List.perm_iff_count]
    intro x
    rw [List.count_append]
    have hc1 : (glues.flatMap (fun g => [g.1, g.2])).count x =
        (distinctLbls.map (fun lbl => ((glueOf lbl).flatMap (fun g => [g.1, g.2])).count x)).sum := by
      rw [h_glues_eq, List.flatMap_assoc, h_flat_count_sum]
    have hc2 : openNds.count x =
        (distinctLbls.map (fun lbl => ((openOf lbl).map Prod.snd).count x)).sum := by
      dsimp only [openNds]
      rw [h_ops_eq, List.map_flatMap, h_flat_count_sum]
    rw [hc1, hc2, ← List.sum_map_add]
    have h_sum_occs :
        (distinctLbls.map (fun lbl =>
          ((glueOf lbl).flatMap (fun g => [g.1, g.2])).count x +
            ((openOf lbl).map Prod.snd).count x)).sum =
        (distinctLbls.map (fun lbl => (occs lbl).count x)).sum := by
      congr 1
      apply List.map_congr_left
      intro lbl hlbl
      exact h_lbl_split_cnt lbl hlbl x
    rw [h_sum_occs, ← h_flat_count_sum]
    by_cases hx : x < nNodes
    · have hrhs : (List.range nNodes).count x = 1 := by
        rw [List.nodup_range.count, if_pos (List.mem_range.mpr hx)]
      rw [hrhs, h_flat_count_sum]
      let lbl0 := nodeLbl.getD x 0
      have hlbl0_mem : lbl0 ∈ distinctLbls :=
        (hMemDist lbl0).mpr (h_getD_mem nodeLbl x (by rw [hLenNodeLbl]; exact hx))
      have h_single : ∀ (ys : List ℕ), ys.Nodup → lbl0 ∈ ys →
          (ys.map (fun lbl => (occs lbl).count x)).sum = (occs lbl0).count x := by
        intro ys
        induction ys with
        | nil => intro _ h; cases h
        | cons y tl ih =>
            intro hnd hmem
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmem with rfl | htl
            · have hz : (tl.map (fun lbl => (occs lbl).count x)).sum = 0 := by
                apply List.sum_eq_zero
                intro v hv
                obtain ⟨lbl, hlbl_tl, rfl⟩ := List.mem_map.mp hv
                have hne : lbl ≠ lbl0 := fun he => hnd.1 (he ▸ hlbl_tl)
                rw [(h_occs_nd lbl).count, if_neg]
                intro hx_in
                rw [List.mem_filter] at hx_in
                exact hne (Nat.eq_of_beq_eq_true hx_in.2).symm
              rw [hz, add_zero]
            · have hy0 : (occs y).count x = 0 := by
                have hne : y ≠ lbl0 := fun he => hnd.1 (he ▸ htl)
                rw [(h_occs_nd y).count, if_neg]
                intro hx_in
                rw [List.mem_filter] at hx_in
                exact hne (Nat.eq_of_beq_eq_true hx_in.2).symm
              rw [hy0, zero_add, ih hnd.2 htl]
      rw [h_single distinctLbls hNdDist hlbl0_mem, (h_occs_nd lbl0).count, if_pos]
      rw [List.mem_filter, List.mem_range]
      exact ⟨hx, by simp [lbl0]⟩
    · have hrhs : (List.range nNodes).count x = 0 := by
        rw [List.nodup_range.count, if_neg (fun h => hx (List.mem_range.mp h))]
      rw [hrhs]
      rw [List.count_eq_zero]
      intro hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨lbl, _, hx_occ⟩ := hmem
      exact hx (List.mem_range.mp (List.mem_of_mem_filter hx_occ))

  have hAllNd : (glues.flatMap (fun g => [g.1, g.2]) ++ openNds).Nodup :=
    hB11.nodup_iff.mpr List.nodup_range

  have hB10 : openNds.Nodup := (List.nodup_append.mp hAllNd).2.1

  have hB9 : glues.Nodup := by
    have hgn : (glues.flatMap (fun g => [g.1, g.2])).Nodup := (List.nodup_append.mp hAllNd).1
    have h_aux : ∀ gs : List (ℕ × ℕ), (gs.flatMap (fun g => [g.1, g.2])).Nodup → gs.Nodup := by
      intro gs
      induction gs with
      | nil => intro _; exact List.nodup_nil
      | cons g rest ih =>
          intro hnd
          simp only [List.flatMap_cons] at hnd
          obtain ⟨_, hrest_nd, hdisj⟩ := List.nodup_append.mp hnd
          rw [List.nodup_cons]
          refine ⟨fun hg_in => ?_, ih hrest_nd⟩
          have hg1_rest : g.1 ∈ rest.flatMap (fun q => [q.1, q.2]) :=
            List.mem_flatMap.mpr ⟨g, hg_in, by simp⟩
          exact hdisj g.1 (by simp) g.1 hg1_rest rfl
    exact h_aux glues hgn

  
  have hOpsFstNd : (openPairs.map Prod.fst).Nodup := by
    rw [hB8]; exact hNdNew

  have hB14 : ∀ p ∈ openPairs, p.1 ∈ bNew ∧ p.2 = ndOfLbl p.1 := by
    intro p hp
    have hp1_bNew : p.1 ∈ bNew := by
      rw [← hB8]; exact List.mem_map_of_mem hp
    refine ⟨hp1_bNew, ?_⟩
    dsimp only [ndOfLbl]
    cases hfind : openPairs.find? (fun q => Nat.beq q.1 p.1) with
    | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hfind p hp
        simp at hnone
    | some q =>
        have hq_mem : q ∈ openPairs := List.mem_of_find?_eq_some hfind
        have hq_pred := List.find?_some hfind
        have hq1 : q.1 = p.1 := Nat.eq_of_beq_eq_true hq_pred
        have hqp : q = p :=
          (List.nodup_map_iff_inj_on hOpsFstNd.of_map).mp hOpsFstNd q hq_mem p hp hq1
        subst hqp
        rfl

  have hB13 : ∀ lbl ∈ bNew,
      (lbl, ndOfLbl lbl) ∈ openPairs ∧
      ndOfLbl lbl < nNodes ∧
      ndOfLbl lbl ∈ openNds ∧
      ι (ndOfLbl lbl) = cpucSubPortOfArc crs' lbl ∧
      sigmaArcFlat crs' (ι (ndOfLbl lbl)) = ι (ndOfLbl lbl) := by
    intro lbl hlbl
    have hlbl_map : lbl ∈ openPairs.map Prod.fst := by rw [hB8]; exact hlbl
    obtain ⟨p, hp_mem, hp1⟩ := List.mem_map.mp hlbl_map
    have hp2 := (hB14 p hp_mem).2
    have hp_eq : p = (lbl, ndOfLbl lbl) := by
      rcases p with ⟨a, b⟩
      dsimp only at hp1 hp2
      subst hp1; subst hp2; rfl
    rw [hp_eq] at hp_mem
    have h_in_openNds : ndOfLbl lbl ∈ openNds := by
      dsimp only [openNds]
      exact List.mem_map.mpr ⟨(lbl, ndOfLbl lbl), hp_mem, rfl⟩
    have hp_openOf := hp_mem
    rw [h_ops_eq, List.mem_flatMap] at hp_openOf
    obtain ⟨l0, _, hl0_open⟩ := hp_openOf
    dsimp only [openOf] at hl0_open
    cases hoccs : occs l0 with
    | nil => simp [hoccs] at hl0_open
    | cons n1 tl =>
        cases tl with
        | cons n2 tl2 => simp [hoccs] at hl0_open
        | nil =>
            simp only [hoccs, List.mem_singleton, Prod.mk.injEq] at hl0_open
            obtain ⟨hlbl_eq, hnd_eq⟩ := hl0_open
            subst hlbl_eq
            have hn1_occ : ndOfLbl lbl ∈ occs lbl := by rw [hnd_eq, hoccs]; simp
            rw [List.mem_filter, List.mem_range] at hn1_occ
            have hnd_lbl : nodeLbl.getD (ndOfLbl lbl) 0 = lbl := Nat.eq_of_beq_eq_true hn1_occ.2
            obtain ⟨hi_lt, hi_lbl⟩ := hB3 (ndOfLbl lbl) hn1_occ.1
            rw [hnd_lbl] at hi_lbl
            have hi_lt' : ι (ndOfLbl lbl) < 4 * crs'.length := by rw [hLenCrs']; exact hi_lt
            have h_port_eq : ι (ndOfLbl lbl) = cpucSubPortOfArc crs' lbl :=
              (hON_port lbl hlbl).2.2 (ι (ndOfLbl lbl)) hi_lt' hi_lbl
            have h_fix : sigmaArcFlat crs' (ι (ndOfLbl lbl)) = ι (ndOfLbl lbl) :=
              (hON_arc (ι (ndOfLbl lbl)) hi_lt').2.2.2.1.mpr (by rw [hi_lbl]; exact hlbl)
            exact ⟨hp_mem, hn1_occ.1, h_in_openNds, h_port_eq, h_fix⟩

  have hB15 : ∀ x < 4 * (m + 1),
      sigmaArcFlat crs' x = x ↔ ∃ lbl ∈ bNew, x = ι (ndOfLbl lbl) := by
    intro x hx
    have hx' : x < 4 * crs'.length := by rw [hLenCrs']; exact hx
    constructor
    · intro hfix
      have hlbl_mem : (diagramAllArcsFlat crs').getD x 0 ∈ bNew :=
        (hON_arc x hx').2.2.2.1.mp hfix
      refine ⟨(diagramAllArcsFlat crs').getD x 0, hlbl_mem, ?_⟩
      rw [(hB13 _ hlbl_mem).2.2.2.1]
      exact (hON_port _ hlbl_mem).2.2 x hx' rfl
    · rintro ⟨lbl, hlbl, rfl⟩
      exact (hB13 lbl hlbl).2.2.2.2

  refine ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9, hB10, hB11, hB12, hB13, hB14, hB15, ?_⟩

  
  intro v res hv
  let v' := v ++ [res]
  let M := cpucSubMatching crs v
  let sm := khSmoothCrossing bPrev M c res
  let μ := cpucUstMatchAdj bPrev M res
  let R_sm (u w : ℕ) : Prop :=
    u < nNodes ∧ w < nNodes ∧ (μ u = w ∨ (u, w) ∈ glues ∨ (w, u) ∈ glues)

  have hv' : v'.length = crs'.length := by simp [v', crs', hv]
  obtain ⟨hOP_orb, hOP_sym, hOP_trans, hOP_repsNd, hOP_repsLt, _, hOP_repsEx, hBipM, hOP_part, _⟩ :=
    hOP_dyn v hv
  obtain ⟨hON_orb, hON_sym, hON_trans, hON_repsNd, hON_repsLt, _, hON_repsEx, _, hON_part, _⟩ :=
    hON_dyn v' hv'
  obtain ⟨_, _, _, _, hMG_match, _, _⟩ := hMG.2 bPrev (subFrontierCol crs cs) hBipPrev
  obtain ⟨_, _, _, _, hMG_part⟩ := hMG_match M hBipM

  have h_same_true : ∀ (D : PlanarDiagram) (w : List Bool) (p q : ℕ),
      sameCircleFlat D w p q = true ↔ q ∈ circleOfFlat D w p :=
    fun _ _ _ _ => List.contains_iff_mem
  have h_same_false : ∀ (D : PlanarDiagram) (w : List Bool) (p q : ℕ),
      sameCircleFlat D w p q = false ↔ q ∉ circleOfFlat D w p := by
    intro D w p q
    rw [Bool.eq_false_iff, Ne, h_same_true]

  have h_open_iff : ∀ (D : PlanarDiagram) (w : List Bool) (p : ℕ),
      cpucIsOpenOrbit D w p = true ↔ ∃ x ∈ circleOfFlat D w p, sigmaArcFlat D x = x := by
    intro D w p
    unfold cpucIsOpenOrbit
    cases hall : (circleOfFlat D w p).all (fun x => !Nat.beq (sigmaArcFlat D x) x)
    · simp only [Bool.not_false, true_iff]
      by_contra h_none
      push_neg at h_none
      have ht : (circleOfFlat D w p).all (fun x => !Nat.beq (sigmaArcFlat D x) x) = true := by
        rw [List.all_eq_true]
        intro x hx
        have hne := h_none x hx
        cases hb : Nat.beq (sigmaArcFlat D x) x
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hne
      rw [hall] at ht
      cases ht
    · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
      rintro ⟨x, hx, hfix⟩
      have hx_pred := List.all_eq_true.mp hall x hx
      rw [hfix] at hx_pred
      simp at hx_pred

  have h_closed_iff : ∀ (D : PlanarDiagram) (w : List Bool) (p : ℕ),
      cpucIsOpenOrbit D w p = false ↔ ∀ x ∈ circleOfFlat D w p, sigmaArcFlat D x ≠ x := by
    intro D w p
    rw [Bool.eq_false_iff, Ne, h_open_iff]
    push_neg
    rfl

  
  have h_mu_kB : ∀ nd < kB,
      μ nd < kB ∧
      bPrev.getD (μ nd) 0 = khPartner M (bPrev.getD nd 0) ∧
      ι (μ nd) ∈ circleOfFlat crs v (ι nd) ∧
      μ nd ≠ nd := by
    intro nd hnd
    have hblt : Nat.blt nd kB = true := (h_blt_t nd kB).mpr hnd
    let u := bPrev.getD nd 0
    have hu : u ∈ bPrev := h_getD_mem bPrev nd hnd
    obtain ⟨hw_mem, hw_ne, _, _, _⟩ := hMG_part u hu
    obtain ⟨iw, hiw_lt, hiw_eq⟩ := h_mem_getD bPrev (khPartner M u) hw_mem
    have hmu_def : μ nd = ((List.range kB).find? (fun i => Nat.beq (bPrev.getD i 0) (khPartner M u))).getD 0 := by
      dsimp only [μ, cpucUstMatchAdj]
      rw [hblt]
      rfl
    rw [hmu_def]
    cases hfind : (List.range kB).find? (fun i => Nat.beq (bPrev.getD i 0) (khPartner M u)) with
    | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hfind iw (List.mem_range.mpr hiw_lt)
        rw [hiw_eq] at hnone
        simp at hnone
    | some j =>
        dsimp only [Option.getD]
        have hj_lt : j < kB := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hj_pred := List.find?_some hfind
        have hj_eq : bPrev.getD j 0 = khPartner M u := Nat.eq_of_beq_eq_true hj_pred
        have h_iota_nd : ι nd = cpucSubPortOfArc crs u := if_pos hnd
        have h_iota_j : ι j = cpucSubPortOfArc crs (khPartner M u) := by
          dsimp only [ι, cpucUstNodePort]
          rw [if_pos hj_lt, hj_eq]
        have hj_ne : j ≠ nd := fun he => by
          subst he
          exact hw_ne hj_eq.symm
        refine ⟨hj_lt, hj_eq, ?_, hj_ne⟩
        rw [h_iota_nd, h_iota_j]
        exact (hOP_part u hu).2.2.2.1

  have hD3 : ∀ nd < kB,
      μ nd < kB ∧
      bPrev.getD (μ nd) 0 = khPartner M (bPrev.getD nd 0) ∧
      ι (μ nd) ∈ circleOfFlat crs v (ι nd) :=
    fun nd hnd => ⟨(h_mu_kB nd hnd).1, (h_mu_kB nd hnd).2.1, (h_mu_kB nd hnd).2.2.1⟩

  have h_iota_add : ∀ x : ℕ, ι (kB + x) = 4 * m + x := by
    intro x
    dsimp only [ι, cpucUstNodePort]
    rw [if_neg (by change ¬ (kB + x < kB); omega)]
    change 4 * m + (kB + x - kB) = 4 * m + x
    omega

  have h_mu_add : ∀ x : ℕ, μ (kB + x) = kB +
      (if res then match x with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
       else match x with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) := by
    intro x
    dsimp only [μ, cpucUstMatchAdj]
    have hbf : Nat.blt (kB + x) kB = false := (h_blt_f _ _).mpr (by omega)
    rw [hbf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : kB + x - kB = x := by omega
    rw [hsub]
    rfl

  have hv'_m : v'.getD m false = res := by
    dsimp only [v']
    rw [List.getD_append_right v [res] false m (by omega), hv, Nat.sub_self]
    rfl

  have h_mu_ge : ∀ nd : ℕ, kB ≤ nd → nd < nNodes →
      kB ≤ μ nd ∧ μ nd < nNodes ∧ μ (μ nd) = nd ∧ μ nd ≠ nd ∧
      sigmaResFlat v' (ι nd) = ι (μ nd) := by
    intro nd hge hnd
    let j := nd - kB
    have hj_lt : j < 4 := by omega
    have hnd_eq : nd = kB + j := by omega
    rw [hnd_eq]
    have h_quad : ∀ (x y : ℕ), x < 4 → y < 4 → y ≠ x →
        (if res then match x with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
         else match x with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) = y →
        (if res then match y with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
         else match y with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) = x →
        kB ≤ μ (kB + x) ∧ μ (kB + x) < nNodes ∧
        μ (μ (kB + x)) = kB + x ∧ μ (kB + x) ≠ kB + x ∧
        sigmaResFlat v' (ι (kB + x)) = ι (μ (kB + x)) := by
      intro x y hx hy hne hx_eq hy_eq
      rw [h_mu_add x, hx_eq, h_mu_add y, hy_eq]
      dsimp only [nNodes]
      refine ⟨by omega, by omega, rfl, by omega, ?_⟩
      rw [h_iota_add x, h_iota_add y]
      unfold sigmaResFlat
      have hdiv : (4 * m + x) / 4 = m := by omega
      have hmod : (4 * m + x) % 4 = x := by omega
      rw [hdiv, hmod]
      dsimp only
      rw [hv'_m]
      have hx4 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases res with _ | _ <;> rcases hx4 with rfl | rfl | rfl | rfl <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hx_eq ⊢ <;>
        omega
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases res with _ | _ <;> rcases hj_cases with hj | hj | hj | hj
    · rw [hj]; exact h_quad 0 1 (by decide) (by decide) (by decide) rfl rfl
    · rw [hj]; exact h_quad 1 0 (by decide) (by decide) (by decide) rfl rfl
    · rw [hj]; exact h_quad 2 3 (by decide) (by decide) (by decide) rfl rfl
    · rw [hj]; exact h_quad 3 2 (by decide) (by decide) (by decide) rfl rfl
    · rw [hj]; exact h_quad 0 3 (by decide) (by decide) (by decide) rfl rfl
    · rw [hj]; exact h_quad 1 2 (by decide) (by decide) (by decide) rfl rfl
    · rw [hj]; exact h_quad 2 1 (by decide) (by decide) (by decide) rfl rfl
    · rw [hj]; exact h_quad 3 0 (by decide) (by decide) (by decide) rfl rfl

  have hD2 : ∀ nd < nNodes, μ nd < nNodes ∧ μ (μ nd) = nd ∧ μ nd ≠ nd := by
    intro nd hnd
    by_cases hlt : nd < kB
    · obtain ⟨h1, h2, _, h4⟩ := h_mu_kB nd hlt
      obtain ⟨h1', h2', _, _⟩ := h_mu_kB (μ nd) h1
      have h_inv_lbl : khPartner M (khPartner M (bPrev.getD nd 0)) = bPrev.getD nd 0 :=
        (hMG_part (bPrev.getD nd 0) (h_getD_mem bPrev nd hlt)).2.2.1
      rw [h2, h_inv_lbl] at h2'
      exact ⟨by omega, h_getD_inj bPrev hNdPrev (μ (μ nd)) nd h1' hlt h2', h4⟩
    · obtain ⟨_, h2, h3, h4, _⟩ := h_mu_ge nd (Nat.le_of_not_lt hlt) hnd
      exact ⟨h2, h3, h4⟩

  
  have h_res_lt : ∀ x < 4 * m, sigmaResFlat v' x = sigmaResFlat v x := by
    intro x hx
    unfold sigmaResFlat
    have hdiv : x / 4 < v.length := by omega
    dsimp only [v']
    rw [List.getD_append v [res] false (x / 4) hdiv]

  
  have hD4 : ∀ q < 4 * m, cpucIsOpenOrbit crs v q = false →
      (∀ x : ℕ, x ∈ circleOfFlat crs' v' q ↔ x ∈ circleOfFlat crs v q) ∧
      cpucIsOpenOrbit crs' v' q = false := by
    intro q hq hclosed
    have h_no_fix := (h_closed_iff crs v q).mp hclosed
    have hq_lt' : q < 4 * crs'.length := by rw [hLenCrs']; omega
    have h_sub1 : ∀ x ∈ circleOfFlat crs' v' q, x ∈ circleOfFlat crs v q := by
      let S_old : _root_.Set ℕ := {x | x ∈ circleOfFlat crs v q}
      apply (hON_orb q hq_lt').2.2.2.2.2.2 S_old (hOP_orb q hq).2.2.2.2.1
      intro x hx _
      have hx_props := (hOP_orb q hq).2.2.2.2.2.1 x hx
      have hx_nfix : sigmaArcFlat crs x ≠ x := h_no_fix x hx
      refine ⟨?_, ?_⟩
      · change sigmaArcFlat crs' x ∈ circleOfFlat crs v q
        rw [hB6 x hx_props.1 hx_nfix]
        exact hx_props.2.1
      · change sigmaResFlat v' x ∈ circleOfFlat crs v q
        rw [h_res_lt x hx_props.1]
        exact hx_props.2.2
    have h_sub2 : ∀ x ∈ circleOfFlat crs v q, x ∈ circleOfFlat crs' v' q := by
      let S_new : _root_.Set ℕ := {x | x ∈ circleOfFlat crs' v' q}
      apply (hOP_orb q hq).2.2.2.2.2.2 S_new (hON_orb q hq_lt').2.2.2.2.1
      intro x hx hx_lt
      have hx_old : x ∈ circleOfFlat crs v q := h_sub1 x hx
      have hx_nfix : sigmaArcFlat crs x ≠ x := h_no_fix x hx_old
      have hx_new_props := (hON_orb q hq_lt').2.2.2.2.2.1 x hx
      refine ⟨?_, ?_⟩
      · change sigmaArcFlat crs x ∈ circleOfFlat crs' v' q
        rw [← hB6 x hx_lt hx_nfix]
        exact hx_new_props.2.1
      · change sigmaResFlat v x ∈ circleOfFlat crs' v' q
        rw [← h_res_lt x hx_lt]
        exact hx_new_props.2.2
    refine ⟨fun x => ⟨h_sub1 x, h_sub2 x⟩, ?_⟩
    rw [h_closed_iff]
    intro x hx
    have hx_old : x ∈ circleOfFlat crs v q := h_sub1 x hx
    have hx_lt : x < 4 * m := (hOP_orb q hq).2.2.2.2.2.1 x hx_old |>.1
    have hx_nfix : sigmaArcFlat crs x ≠ x := h_no_fix x hx_old
    rw [hB6 x hx_lt hx_nfix]
    exact hx_nfix

  
  have hD5 : ∀ nd < kB, ∀ x ∈ circleOfFlat crs v (ι nd), x ∈ circleOfFlat crs' v' (ι nd) := by
    intro nd hnd
    have hi_lt : ι nd < 4 * m := (h_iota_lt_iff nd (by omega)).mpr hnd
    have hi_lt' : ι nd < 4 * crs'.length := by rw [hLenCrs']; omega
    let S_new : _root_.Set ℕ := {x | x ∈ circleOfFlat crs' v' (ι nd)}
    apply (hOP_orb (ι nd) hi_lt).2.2.2.2.2.2 S_new (hON_orb (ι nd) hi_lt').2.2.2.2.1
    intro x hx hx_lt
    have hx_props := (hON_orb (ι nd) hi_lt').2.2.2.2.2.1 x hx
    refine ⟨?_, ?_⟩
    · change sigmaArcFlat crs x ∈ circleOfFlat crs' v' (ι nd)
      by_cases hfix : sigmaArcFlat crs x = x
      · rw [hfix]; exact hx
      · rw [← hB6 x hx_lt hfix]; exact hx_props.2.1
    · change sigmaResFlat v x ∈ circleOfFlat crs' v' (ι nd)
      rw [← h_res_lt x hx_lt]
      exact hx_props.2.2

  
  have h_eqv_lt : ∀ u w : ℕ, Relation.EqvGen R_sm u w → (u < nNodes ↔ w < nNodes) := by
    intro u w heqv
    induction heqv with
    | rel x y hR => exact ⟨fun _ => hR.2.1, fun _ => hR.1⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

  have h_eqv_to_mem : ∀ u w : ℕ,
      Relation.EqvGen R_sm u w → u < nNodes → w < nNodes →
      ι w ∈ circleOfFlat crs' v' (ι u) := by
    intro u w heqv
    induction heqv with
    | rel x y hR =>
        intro hx hy
        have hix_lt : ι x < 4 * crs'.length := by rw [hLenCrs']; exact (hB3 x hx).1
        rcases hR.2.2 with rfl | hgl1 | hgl2
        · by_cases hlt : x < kB
          · exact hD5 x hlt (ι (μ x)) (hD3 x hlt).2.2
          · rw [← (h_mu_ge x (Nat.le_of_not_lt hlt) hx).2.2.2.2]
            exact (hON_orb (ι x) hix_lt).2.2.2.2.2.1 (ι x) (hON_orb (ι x) hix_lt).2.2.2.2.1 |>.2.2
        · rw [← (hB12 (x, y) hgl1).2.2.2.1]
          exact (hON_orb (ι x) hix_lt).2.2.2.2.2.1 (ι x) (hON_orb (ι x) hix_lt).2.2.2.2.1 |>.2.1
        · rw [← (hB12 (y, x) hgl2).2.2.2.2]
          exact (hON_orb (ι x) hix_lt).2.2.2.2.2.1 (ι x) (hON_orb (ι x) hix_lt).2.2.2.2.1 |>.2.1
    | refl x =>
        intro hx _
        have hix_lt : ι x < 4 * crs'.length := by rw [hLenCrs']; exact (hB3 x hx).1
        exact (hON_orb (ι x) hix_lt).2.2.2.2.1
    | symm x y hxy ih =>
        intro hy hx
        have hix_lt : ι x < 4 * crs'.length := by rw [hLenCrs']; exact (hB3 x hx).1
        have hiy_lt : ι y < 4 * crs'.length := by rw [hLenCrs']; exact (hB3 y hy).1
        rw [← h_same_true, hON_sym (ι y) (ι x) hiy_lt hix_lt, h_same_true]
        exact ih hx hy
    | trans x y z hxy hyz ih1 ih2 =>
        intro hx hz
        have hy : y < nNodes := (h_eqv_lt x y hxy).mp hx
        have hix_lt : ι x < 4 * crs'.length := by rw [hLenCrs']; exact (hB3 x hx).1
        rw [← h_same_true]
        exact hON_trans (ι x) (ι y) (ι z) hix_lt
          ((h_same_true _ _ _ _).mpr (ih1 hx hy))
          ((h_same_true _ _ _ _).mpr (ih2 hy hz))

  have h_arc_node : ∀ nd < nNodes,
      sigmaArcFlat crs' (ι nd) = ι nd ∨
      ∃ w < nNodes, R_sm nd w ∧ sigmaArcFlat crs' (ι nd) = ι w := by
    intro nd hnd
    have hmem_part : nd ∈ glues.flatMap (fun g => [g.1, g.2]) ++ openNds :=
      hB11.symm.subset (List.mem_range.mpr hnd)
    rcases List.mem_append.mp hmem_part with hgl | hop
    · rw [List.mem_flatMap] at hgl
      obtain ⟨g, hg_mem, hnd_g⟩ := hgl
      obtain ⟨hg_lt, _, hg2_lt, hsw1, hsw2⟩ := hB12 g hg_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd_g
      rcases g with ⟨g1, g2⟩
      dsimp only at hg_lt hg2_lt hsw1 hsw2 hnd_g
      rcases hnd_g with rfl | rfl
      · exact Or.inr ⟨g2, hg2_lt, ⟨hnd, hg2_lt, Or.inr (Or.inl hg_mem)⟩, hsw1⟩
      · exact Or.inr ⟨g1, by omega, ⟨hnd, by omega, Or.inr (Or.inr hg_mem)⟩, hsw2⟩
    · left
      obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hop
      obtain ⟨hp1_bNew, hp2_eq⟩ := hB14 p hp_mem
      rw [hp2_eq]
      exact (hB13 p.1 hp1_bNew).2.2.2.2

  let W_hat (nd0 : ℕ) : _root_.Set ℕ :=
    {x | (∃ nd < kB, Relation.EqvGen R_sm nd0 nd ∧ x ∈ circleOfFlat crs v (ι nd)) ∨
         (∃ nd, kB ≤ nd ∧ nd < nNodes ∧ Relation.EqvGen R_sm nd0 nd ∧ x = ι nd)}

  have h_iota_in_What : ∀ nd0 nd : ℕ, nd < nNodes → Relation.EqvGen R_sm nd0 nd →
      ι nd ∈ W_hat nd0 := by
    intro nd0 nd hnd heqv
    by_cases hlt : nd < kB
    · left
      have hi_lt : ι nd < 4 * m := (h_iota_lt_iff nd hnd).mpr hlt
      exact ⟨nd, hlt, heqv, (hOP_orb (ι nd) hi_lt).2.2.2.2.1⟩
    · right
      exact ⟨nd, Nat.le_of_not_lt hlt, hnd, heqv, rfl⟩

  have hD7 : ∀ nd0 < nNodes, ∀ x < 4 * (m + 1),
      x ∈ circleOfFlat crs' v' (ι nd0) ↔
        (∃ nd < kB, Relation.EqvGen R_sm nd0 nd ∧ x ∈ circleOfFlat crs v (ι nd)) ∨
        (∃ nd, kB ≤ nd ∧ nd < nNodes ∧ Relation.EqvGen R_sm nd0 nd ∧ x = ι nd) := by
    intro nd0 hnd0 x hx
    constructor
    · intro hx_in
      have hi0_lt : ι nd0 < 4 * crs'.length := by rw [hLenCrs']; exact (hB3 nd0 hnd0).1
      apply (hON_orb (ι nd0) hi0_lt).2.2.2.2.2.2 (W_hat nd0)
        (h_iota_in_What nd0 nd0 hnd0 (Relation.EqvGen.refl _)) _ x hx_in
      intro y hy _
      rcases hy with ⟨nd, hnd_kB, heqv, hy_old⟩ | ⟨nd, hnd_ge, hnd_lt, heqv, rfl⟩
      · have hi_lt : ι nd < 4 * m := (h_iota_lt_iff nd (by omega)).mpr hnd_kB
        have hy_props := (hOP_orb (ι nd) hi_lt).2.2.2.2.2.1 y hy_old
        refine ⟨?_, ?_⟩
        · by_cases hfix : sigmaArcFlat crs y = y
          · have ha_mem : bPrev.getD nd 0 ∈ bPrev := h_getD_mem bPrev nd hnd_kB
            have h_iota_nd : ι nd = cpucSubPortOfArc crs (bPrev.getD nd 0) := if_pos hnd_kB
            have h_iota_mu : ι (μ nd) = cpucSubPortOfArc crs (khPartner M (bPrev.getD nd 0)) := by
              dsimp only [ι, cpucUstNodePort]
              rw [if_pos (hD3 nd hnd_kB).1, (hD3 nd hnd_kB).2.1]
            have hy_or := (hOP_part (bPrev.getD nd 0) ha_mem).2.2.2.2 y (by rw [← h_iota_nd]; exact hy_old)
            rw [← h_iota_nd, ← h_iota_mu] at hy_or
            have h_node_y : ∃ nd_y < nNodes, Relation.EqvGen R_sm nd0 nd_y ∧ y = ι nd_y := by
              rcases hy_or.mp hfix with rfl | rfl
              · exact ⟨nd, by omega, heqv, rfl⟩
              · have hmu_lt : μ nd < nNodes := (hD2 nd (by omega)).1
                exact ⟨μ nd, hmu_lt,
                  Relation.EqvGen.trans _ _ _ heqv (Relation.EqvGen.rel _ _ ⟨by omega, hmu_lt, Or.inl rfl⟩),
                  rfl⟩
            obtain ⟨nd_y, hnd_y_lt, heqv_y, rfl⟩ := h_node_y
            rcases h_arc_node nd_y hnd_y_lt with hself | ⟨w, hw_lt, hR_yw, hsw⟩
            · change sigmaArcFlat crs' (ι nd_y) ∈ W_hat nd0
              rw [hself]
              exact h_iota_in_What nd0 nd_y hnd_y_lt heqv_y
            · change sigmaArcFlat crs' (ι nd_y) ∈ W_hat nd0
              rw [hsw]
              exact h_iota_in_What nd0 w hw_lt
                (Relation.EqvGen.trans _ _ _ heqv_y (Relation.EqvGen.rel _ _ hR_yw))
          · left
            refine ⟨nd, hnd_kB, heqv, ?_⟩
            rw [hB6 y hy_props.1 hfix]
            exact hy_props.2.1
        · left
          refine ⟨nd, hnd_kB, heqv, ?_⟩
          rw [h_res_lt y hy_props.1]
          exact hy_props.2.2
      · refine ⟨?_, ?_⟩
        · rcases h_arc_node nd hnd_lt with hself | ⟨w, hw_lt, hR_nw, hsw⟩
          · change sigmaArcFlat crs' (ι nd) ∈ W_hat nd0
            rw [hself]
            exact h_iota_in_What nd0 nd hnd_lt heqv
          · change sigmaArcFlat crs' (ι nd) ∈ W_hat nd0
            rw [hsw]
            exact h_iota_in_What nd0 w hw_lt
              (Relation.EqvGen.trans _ _ _ heqv (Relation.EqvGen.rel _ _ hR_nw))
        · obtain ⟨hmu_ge, hmu_lt, _, _, hres_eq⟩ := h_mu_ge nd hnd_ge hnd_lt
          rw [hres_eq]
          exact Or.inr ⟨μ nd, hmu_ge, hmu_lt,
            Relation.EqvGen.trans _ _ _ heqv (Relation.EqvGen.rel _ _ ⟨hnd_lt, hmu_lt, Or.inl rfl⟩),
            rfl⟩
    · intro hW
      have hi0_lt : ι nd0 < 4 * crs'.length := by rw [hLenCrs']; exact (hB3 nd0 hnd0).1
      rcases hW with ⟨nd, hnd_kB, heqv, hx_old⟩ | ⟨nd, _, hnd_lt, heqv, rfl⟩
      · have h1 : sameCircleFlat crs' v' (ι nd0) (ι nd) = true :=
          (h_same_true _ _ _ _).mpr (h_eqv_to_mem nd0 nd heqv hnd0 (by omega))
        have h2 : sameCircleFlat crs' v' (ι nd) x = true :=
          (h_same_true _ _ _ _).mpr (hD5 nd hnd_kB x hx_old)
        exact (h_same_true _ _ _ _).mp (hON_trans (ι nd0) (ι nd) x hi0_lt h1 h2)
      · exact h_eqv_to_mem nd0 nd heqv hnd0 hnd_lt

  have hD6 : ∀ nd0 < nNodes, ∀ nd1 < nNodes,
      ι nd1 ∈ circleOfFlat crs' v' (ι nd0) ↔ Relation.EqvGen R_sm nd0 nd1 := by
    intro nd0 hnd0 nd1 hnd1
    constructor
    · intro hmem
      rcases (hD7 nd0 hnd0 (ι nd1) (hB3 nd1 hnd1).1).mp hmem with
        ⟨nd, hnd_kB, heqv, hi1_old⟩ | ⟨nd, _, hnd_lt, heqv, hi_eq⟩
      · have hi_lt : ι nd < 4 * m := (h_iota_lt_iff nd (by omega)).mpr hnd_kB
        have hi1_lt4m : ι nd1 < 4 * m := (hOP_orb (ι nd) hi_lt).2.2.2.2.2.1 (ι nd1) hi1_old |>.1
        have hfix1 : sigmaArcFlat crs (ι nd1) = ι nd1 := by
          rcases (hB5 (ι nd1) (hB3 nd1 hnd1).1).mp ⟨nd1, hnd1, rfl⟩ with hge | hf
          · omega
          · exact hf
        have ha_mem : bPrev.getD nd 0 ∈ bPrev := h_getD_mem bPrev nd hnd_kB
        have h_iota_nd : ι nd = cpucSubPortOfArc crs (bPrev.getD nd 0) := if_pos hnd_kB
        have h_iota_mu : ι (μ nd) = cpucSubPortOfArc crs (khPartner M (bPrev.getD nd 0)) := by
          dsimp only [ι, cpucUstNodePort]
          rw [if_pos (hD3 nd hnd_kB).1, (hD3 nd hnd_kB).2.1]
        have hor := (hOP_part (bPrev.getD nd 0) ha_mem).2.2.2.2 (ι nd1) (by rw [← h_iota_nd]; exact hi1_old)
        rw [← h_iota_nd, ← h_iota_mu] at hor
        rcases hor.mp hfix1 with heq_nd | heq_mu
        · rw [← hB4 nd1 hnd1 nd (by omega) heq_nd] at heqv
          exact heqv
        · have hmu_lt : μ nd < nNodes := (hD2 nd (by omega)).1
          have h1_eq : nd1 = μ nd := hB4 nd1 hnd1 (μ nd) hmu_lt heq_mu
          rw [h1_eq]
          exact Relation.EqvGen.trans _ _ _ heqv (Relation.EqvGen.rel _ _ ⟨by omega, hmu_lt, Or.inl rfl⟩)
      · rw [hB4 nd1 hnd1 nd hnd_lt hi_eq]
        exact heqv
    · intro heqv
      exact h_eqv_to_mem nd0 nd1 heqv hnd0 hnd1

  have h_open_node_iff : ∀ nd < nNodes,
      cpucIsOpenOrbit crs' v' (ι nd) = true ↔ ∃ lbl ∈ bNew, Relation.EqvGen R_sm nd (ndOfLbl lbl) := by
    intro nd hnd
    rw [h_open_iff]
    have hi_lt : ι nd < 4 * crs'.length := by rw [hLenCrs']; exact (hB3 nd hnd).1
    constructor
    · rintro ⟨x, hx_mem, hx_fix⟩
      have hx_lt : x < 4 * (m + 1) := by
        have := (hON_orb (ι nd) hi_lt).2.2.2.2.2.1 x hx_mem |>.1
        rw [hLenCrs'] at this; exact this
      obtain ⟨lbl, hlbl, rfl⟩ := (hB15 x hx_lt).mp hx_fix
      exact ⟨lbl, hlbl, (hD6 nd hnd (ndOfLbl lbl) (hB13 lbl hlbl).2.1).mp hx_mem⟩
    · rintro ⟨lbl, hlbl, heqv⟩
      refine ⟨ι (ndOfLbl lbl), (hD6 nd hnd (ndOfLbl lbl) (hB13 lbl hlbl).2.1).mpr heqv,
        (hB13 lbl hlbl).2.2.2.2⟩

  
  have hD11 : (cpucIntCircleReps crs v).Nodup := hOP_repsNd.filter _
  have hD12 : (cpucIntCircleReps crs' v').Nodup := hON_repsNd.filter _

  have h_find_pw_some : ∀ (xs : List ℕ) (P : ℕ → Bool) (p : ℕ),
      List.Pairwise (· < ·) xs →
      (xs.find? P = some p ↔ p ∈ xs ∧ P p = true ∧ ∀ q ∈ xs, q < p → P q = false) := by
    intro xs P p hpw
    induction xs with
    | nil => simp
    | cons a as ih =>
        rw [List.pairwise_cons] at hpw
        simp only [List.find?_cons]
        cases hPa : P a
        · simp only [ih hpw.2, List.mem_cons]
          constructor
          · rintro ⟨hp_as, hPp, hmin⟩
            refine ⟨Or.inr hp_as, hPp, ?_⟩
            intro q hq hqp
            rcases hq with rfl | hq_as
            · exact hPa
            · exact hmin q hq_as hqp
          · rintro ⟨rfl | hp_as, hPp, hmin⟩
            · rw [hPa] at hPp; cases hPp
            · exact ⟨hp_as, hPp, fun q hq_as hqp => hmin q (Or.inr hq_as) hqp⟩
        · simp only [Option.some.injEq, List.mem_cons]
          constructor
          · rintro rfl
            refine ⟨Or.inl rfl, hPa, ?_⟩
            intro q hq hqa
            rcases hq with rfl | hq_as
            · omega
            · have := hpw.1 q hq_as; omega
          · rintro ⟨rfl | hp_as, _, hmin⟩
            · rfl
            · have halp : a < p := hpw.1 p hp_as
              have hfa := hmin a (Or.inl rfl) halp
              rw [hPa] at hfa; cases hfa

  have h_mem_reps_iff : ∀ (D : PlanarDiagram) (w : List Bool) (r : ℕ),
      r ∈ circleRepsFlat D w ↔
        r < 4 * D.length ∧ sameCircleFlat D w r r = true ∧
          ∀ q < r, sameCircleFlat D w r q = false := by
    intro D w r
    unfold circleRepsFlat
    rw [List.mem_filter, List.mem_range, beq_iff_eq,
        h_find_pw_some (List.range (4 * D.length)) _ r List.pairwise_lt_range]
    constructor
    · rintro ⟨hr_lt, _, hrr, hmin⟩
      exact ⟨hr_lt, hrr, fun q hqr => hmin q (List.mem_range.mpr (by omega)) hqr⟩
    · rintro ⟨hr_lt, hrr, hmin⟩
      exact ⟨hr_lt, List.mem_range.mpr hr_lt, hrr, fun q _ hqr => hmin q hqr⟩

  have h_mem_int_reps_iff : ∀ (D : PlanarDiagram) (w : List Bool) (r : ℕ),
      r ∈ cpucIntCircleReps D w ↔ r ∈ circleRepsFlat D w ∧ cpucIsOpenOrbit D w r = false := by
    intro D w r
    unfold cpucIntCircleReps cpucIsOpenOrbit
    rw [List.mem_filter]
    cases (circleOfFlat D w r).all (fun x => !Nat.beq (sigmaArcFlat D x) x) <;> simp

  have h_old_rep_prop : ∀ r0 ∈ cpucIntCircleReps crs v,
      r0 ∈ cpucIntCircleReps crs' v' ∧
      ∀ nd < nNodes, sameCircleFlat crs' v' (ι nd) r0 = false := by
    intro r0 hr0
    rw [h_mem_int_reps_iff] at hr0
    obtain ⟨hr0_rep, hr0_cl⟩ := hr0
    rw [h_mem_reps_iff] at hr0_rep
    obtain ⟨hr0_lt, hr0_self, hr0_min⟩ := hr0_rep
    obtain ⟨h_orb_eq, hr0_cl'⟩ := hD4 r0 hr0_lt hr0_cl
    have h_same_eq : ∀ q : ℕ, sameCircleFlat crs' v' r0 q = sameCircleFlat crs v r0 q := by
      intro q
      cases hs : sameCircleFlat crs v r0 q
      · rw [h_same_false] at hs ⊢
        exact fun h => hs ((h_orb_eq q).mp h)
      · rw [h_same_true] at hs ⊢
        exact (h_orb_eq q).mpr hs
    have hr0_in_new : r0 ∈ cpucIntCircleReps crs' v' := by
      rw [h_mem_int_reps_iff, h_mem_reps_iff]
      refine ⟨⟨by rw [hLenCrs']; omega, ?_, ?_⟩, hr0_cl'⟩
      · rw [h_same_eq]; exact hr0_self
      · intro q hqr0; rw [h_same_eq]; exact hr0_min q hqr0
    refine ⟨hr0_in_new, ?_⟩
    intro nd hnd
    rw [hON_sym (ι nd) r0 (by rw [hLenCrs']; exact (hB3 nd hnd).1) (by rw [hLenCrs']; omega),
        h_same_eq, h_same_false]
    intro hi_in
    have hi_lt4m : ι nd < 4 * m := (hOP_orb r0 hr0_lt).2.2.2.2.2.1 (ι nd) hi_in |>.1
    have hi_nfix : sigmaArcFlat crs (ι nd) ≠ ι nd := (h_closed_iff crs v r0).mp hr0_cl (ι nd) hi_in
    rcases (hB5 (ι nd) (hB3 nd hnd).1).mp ⟨nd, hnd, rfl⟩ with hge | hfix
    · omega
    · exact hi_nfix hfix

  have h_new_rep_meets_node : ∀ r' ∈ cpucIntCircleReps crs' v', r' ∉ cpucIntCircleReps crs v →
      ∃ nd < nNodes,
        cpucIsOpenOrbit crs' v' (ι nd) = false ∧
        sameCircleFlat crs' v' (ι nd) r' = true := by
    intro r' hr' hr'_not_old
    rw [h_mem_int_reps_iff] at hr'
    obtain ⟨hr'_rep, hr'_cl'⟩ := hr'
    rw [h_mem_reps_iff] at hr'_rep
    obtain ⟨hr'_lt, hr'_self, hr'_min⟩ := hr'_rep
    have h_meets : ∃ nd < nNodes, ι nd ∈ circleOfFlat crs' v' r' := by
      by_contra h_disj
      push_neg at h_disj
      have h_all_int : ∀ x ∈ circleOfFlat crs' v' r', x < 4 * m ∧ sigmaArcFlat crs x ≠ x := by
        intro x hx
        have hx_lt' : x < 4 * (m + 1) := by
          have := (hON_orb r' hr'_lt).2.2.2.2.2.1 x hx |>.1
          rw [hLenCrs'] at this; exact this
        have hx_not_im : ¬ (∃ nd < nNodes, ι nd = x) := by
          rintro ⟨nd, hnd, rfl⟩
          exact h_disj nd hnd hx
        have h_nor := mt (hB5 x hx_lt').mpr hx_not_im
        push_neg at h_nor
        exact h_nor
      have hr'_in_self : r' ∈ circleOfFlat crs' v' r' := (hON_orb r' hr'_lt).2.2.2.2.1
      have hr'_lt4m : r' < 4 * m := (h_all_int r' hr'_in_self).1
      have h_old_sub_new : ∀ x ∈ circleOfFlat crs v r', x ∈ circleOfFlat crs' v' r' := by
        let S' : _root_.Set ℕ := {x | x ∈ circleOfFlat crs' v' r'}
        apply (hOP_orb r' hr'_lt4m).2.2.2.2.2.2 S' hr'_in_self
        intro x hx hx_lt
        have hx_nfix := (h_all_int x hx).2
        have hx_props := (hON_orb r' hr'_lt).2.2.2.2.2.1 x hx
        refine ⟨?_, ?_⟩
        · change sigmaArcFlat crs x ∈ circleOfFlat crs' v' r'
          rw [← hB6 x hx_lt hx_nfix]; exact hx_props.2.1
        · change sigmaResFlat v x ∈ circleOfFlat crs' v' r'
          rw [← h_res_lt x hx_lt]; exact hx_props.2.2
      have hr'_cl_old : cpucIsOpenOrbit crs v r' = false := by
        rw [h_closed_iff]
        intro x hx
        exact (h_all_int x (h_old_sub_new x hx)).2
      obtain ⟨h_orb_eq, _⟩ := hD4 r' hr'_lt4m hr'_cl_old
      have h_same_eq : ∀ q : ℕ, sameCircleFlat crs v r' q = sameCircleFlat crs' v' r' q := by
        intro q
        cases hs : sameCircleFlat crs' v' r' q
        · rw [h_same_false] at hs ⊢
          exact fun h => hs ((h_orb_eq q).mpr h)
        · rw [h_same_true] at hs ⊢
          exact (h_orb_eq q).mp hs
      apply hr'_not_old
      rw [h_mem_int_reps_iff, h_mem_reps_iff]
      refine ⟨⟨hr'_lt4m, ?_, ?_⟩, hr'_cl_old⟩
      · rw [h_same_eq]; exact hr'_self
      · intro q hqr'; rw [h_same_eq]; exact hr'_min q hqr'
    obtain ⟨nd, hnd, hi_in⟩ := h_meets
    have hi_lt' : ι nd < 4 * crs'.length := by rw [hLenCrs']; exact (hB3 nd hnd).1
    have h_same_nd_r' : sameCircleFlat crs' v' (ι nd) r' = true := by
      rw [hON_sym (ι nd) r' hi_lt' hr'_lt, h_same_true]
      exact hi_in
    have h_cl_nd : cpucIsOpenOrbit crs' v' (ι nd) = false := by
      rw [h_closed_iff]
      intro x hx
      have hx_in_r' : x ∈ circleOfFlat crs' v' r' := by
        rw [← h_same_true]
        exact hON_trans r' (ι nd) x hr'_lt
          ((h_same_true _ _ _ _).mpr hi_in)
          ((h_same_true _ _ _ _).mpr hx)
      exact (h_closed_iff crs' v' r').mp hr'_cl' x hx_in_r'
    exact ⟨nd, hnd, h_cl_nd, h_same_nd_r'⟩

  have h_closed_node_has_new_rep : ∀ nd < nNodes, cpucIsOpenOrbit crs' v' (ι nd) = false →
      ∃ r' ∈ cpucIntCircleReps crs' v',
        r' ∉ cpucIntCircleReps crs v ∧
        sameCircleFlat crs' v' (ι nd) r' = true := by
    intro nd hnd hcl
    have hi_lt' : ι nd < 4 * crs'.length := by rw [hLenCrs']; exact (hB3 nd hnd).1
    obtain ⟨r', hr'_rep, h_same_r'_nd⟩ := hON_repsEx (ι nd) hi_lt'
    have hr'_lt : r' < 4 * crs'.length := hON_repsLt r' hr'_rep
    have h_same_nd_r' : sameCircleFlat crs' v' (ι nd) r' = true := by
      rw [hON_sym (ι nd) r' hi_lt' hr'_lt]
      exact h_same_r'_nd
    have hr'_cl : cpucIsOpenOrbit crs' v' r' = false := by
      rw [h_closed_iff]
      intro x hx
      have hx_in_nd : x ∈ circleOfFlat crs' v' (ι nd) := by
        rw [← h_same_true]
        exact hON_trans (ι nd) r' x hi_lt' h_same_nd_r' ((h_same_true _ _ _ _).mpr hx)
      exact (h_closed_iff crs' v' (ι nd)).mp hcl x hx_in_nd
    have hr'_int : r' ∈ cpucIntCircleReps crs' v' :=
      (h_mem_int_reps_iff crs' v' r').mpr ⟨hr'_rep, hr'_cl⟩
    have hr'_not_old : r' ∉ cpucIntCircleReps crs v := by
      intro hold
      have hf := (h_old_rep_prop r' hold).2 nd hnd
      rw [h_same_nd_r'] at hf
      cases hf
    exact ⟨r', hr'_int, hr'_not_old, h_same_nd_r'⟩

  
  have h_khNatMem_true : ∀ (x : ℕ) (xs : List ℕ), khNatMem x xs = true ↔ x ∈ xs := by
    intro x xs
    induction xs with
    | nil => simp [khNatMem]
    | cons y ys ih =>
        unfold khNatMem
        cases hxy : Nat.beq x y
        · have hne : x ≠ y := fun h => by subst h; simp at hxy
          simp [hne, ih]
        · have heq : x = y := Nat.eq_of_beq_eq_true hxy
          subst heq
          simp
  have h_khNatMem_false : ∀ (x : ℕ) (xs : List ℕ), khNatMem x xs = false ↔ x ∉ xs := by
    intro x xs
    rw [Bool.eq_false_iff, Ne, h_khNatMem_true]

  let glueAdj (nd : ℕ) : Option ℕ :=
    match glues.find? (fun p => Nat.beq p.1 nd || Nat.beq p.2 nd) with
    | some (n1, n2) => some (if Nat.beq n1 nd then n2 else n1)
    | none => none

  have h_glue_unique : ∀ g1 ∈ glues, ∀ g2 ∈ glues, ∀ u : ℕ,
      (u = g1.1 ∨ u = g1.2) → (u = g2.1 ∨ u = g2.2) → g1 = g2 := by
    have hgn : (glues.flatMap (fun g => [g.1, g.2])).Nodup := (List.nodup_append.mp hAllNd).1
    have h_aux : ∀ (gs : List (ℕ × ℕ)), (gs.flatMap (fun g => [g.1, g.2])).Nodup →
        ∀ g1 ∈ gs, ∀ g2 ∈ gs, ∀ u : ℕ,
        (u = g1.1 ∨ u = g1.2) → (u = g2.1 ∨ u = g2.2) → g1 = g2 := by
      intro gs
      induction gs with
      | nil => intro _ _ h; cases h
      | cons g rest ih =>
          intro hnd g1 hg1 g2 hg2 u hu1 hu2
          simp only [List.flatMap_cons] at hnd
          obtain ⟨_, hrest_nd, hdisj⟩ := List.nodup_append.mp hnd
          have hin_pair : ∀ (q : ℕ × ℕ), (u = q.1 ∨ u = q.2) → u ∈ [q.1, q.2] := by
            rintro ⟨a, b⟩ (rfl | rfl) <;> simp
          rcases List.mem_cons.mp hg1 with rfl | hg1_r <;>
            rcases List.mem_cons.mp hg2 with rfl | hg2_r
          · rfl
          · exfalso
            exact hdisj u (hin_pair g1 hu1) u (List.mem_flatMap.mpr ⟨g2, hg2_r, hin_pair g2 hu2⟩) rfl
          · exfalso
            exact hdisj u (hin_pair g2 hu2) u (List.mem_flatMap.mpr ⟨g1, hg1_r, hin_pair g1 hu1⟩) rfl
          · exact ih hrest_nd g1 hg1_r g2 hg2_r u hu1 hu2
    exact h_aux glues hgn

  have h_glue_disj_open : ∀ g ∈ glues, g.1 ∉ openNds ∧ g.2 ∉ openNds := by
    intro g hg
    have hdisj := (List.nodup_append.mp hAllNd).2.2
    exact ⟨fun h1 => hdisj g.1 (List.mem_flatMap.mpr ⟨g, hg, by simp⟩) g.1 h1 rfl,
           fun h2 => hdisj g.2 (List.mem_flatMap.mpr ⟨g, hg, by simp⟩) g.2 h2 rfl⟩

  have h_glue_none : ∀ u < nNodes, glueAdj u = none ↔ u ∈ openNds := by
    intro u hu
    dsimp only [glueAdj]
    constructor
    · intro hnone
      cases hfind : glues.find? (fun p => Nat.beq p.1 u || Nat.beq p.2 u) with
      | some g => rw [hfind] at hnone; cases hnone
      | none =>
          have hmem := hB11.symm.subset (List.mem_range.mpr hu)
          rcases List.mem_append.mp hmem with hgl | hop
          · exfalso
            rw [List.mem_flatMap] at hgl
            obtain ⟨g, hg, hug⟩ := hgl
            have hf := List.find?_eq_none.mp hfind g hg
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hug
            rcases hug with rfl | rfl <;> simp at hf
          · exact hop
    · intro hop
      cases hfind : glues.find? (fun p => Nat.beq p.1 u || Nat.beq p.2 u) with
      | none => rfl
      | some g =>
          exfalso
          have hg_mem : g ∈ glues := List.mem_of_find?_eq_some hfind
          have hg_pred := List.find?_some hfind
          rcases Bool.or_eq_true_iff.mp hg_pred with h1 | h2
          · rw [← Nat.eq_of_beq_eq_true h1] at hop
            exact (h_glue_disj_open g hg_mem).1 hop
          · rw [← Nat.eq_of_beq_eq_true h2] at hop
            exact (h_glue_disj_open g hg_mem).2 hop

  have h_glue_some : ∀ u < nNodes, ∀ w : ℕ,
      glueAdj u = some w ↔ ((u, w) ∈ glues ∨ (w, u) ∈ glues) := by
    intro u hu w
    dsimp only [glueAdj]
    constructor
    · intro hsome
      cases hfind : glues.find? (fun p => Nat.beq p.1 u || Nat.beq p.2 u) with
      | none => rw [hfind] at hsome; cases hsome
      | some g =>
          rw [hfind] at hsome
          rcases g with ⟨n1, n2⟩
          dsimp only at hsome
          injection hsome with hw_eq
          have hg_mem : (n1, n2) ∈ glues := List.mem_of_find?_eq_some hfind
          have hg_pred := List.find?_some hfind
          dsimp only at hg_pred
          cases hb1 : Nat.beq n1 u
          · rw [hb1] at hw_eq hg_pred
            simp only [Bool.false_eq_true, ↓reduceIte] at hw_eq
            simp only [Bool.false_or] at hg_pred
            have hn2_eq : n2 = u := Nat.eq_of_beq_eq_true hg_pred
            subst hn2_eq; subst hw_eq
            exact Or.inr hg_mem
          · rw [hb1] at hw_eq
            simp only [↓reduceIte] at hw_eq
            have hn1_eq : n1 = u := Nat.eq_of_beq_eq_true hb1
            subst hn1_eq; subst hw_eq
            exact Or.inl hg_mem
    · intro hor
      cases hfind : glues.find? (fun p => Nat.beq p.1 u || Nat.beq p.2 u) with
      | none =>
          exfalso
          rcases hor with hg1 | hg2
          · have hf := List.find?_eq_none.mp hfind (u, w) hg1
            simp at hf
          · have hf := List.find?_eq_none.mp hfind (w, u) hg2
            simp at hf
      | some g =>
          have hg_mem : g ∈ glues := List.mem_of_find?_eq_some hfind
          have hg_pred := List.find?_some hfind
          have hu_g : u = g.1 ∨ u = g.2 := by
            rcases Bool.or_eq_true_iff.mp hg_pred with h1 | h2
            · exact Or.inl (Nat.eq_of_beq_eq_true h1).symm
            · exact Or.inr (Nat.eq_of_beq_eq_true h2).symm
          rcases hor with hg1 | hg2
          · have hgeq : g = (u, w) := h_glue_unique g hg_mem (u, w) hg1 u hu_g (Or.inl rfl)
            subst hgeq
            simp
          · have hgeq : g = (w, u) := h_glue_unique g hg_mem (w, u) hg2 u hu_g (Or.inr rfl)
            subst hgeq
            have hlt : w < u := (hB12 (w, u) hg2).1
            have hbf : Nat.beq w u = false := by
              rw [Bool.eq_false_iff]; intro h; have := Nat.eq_of_beq_eq_true h; omega
            dsimp only
            rw [hbf]
            simp

  have h_glue_props : ∀ u < nNodes, ∀ w : ℕ, glueAdj u = some w →
      w < nNodes ∧ w ≠ u ∧ w ∉ openNds ∧ glueAdj w = some u ∧ R_sm u w := by
    intro u hu w hgw
    rcases (h_glue_some u hu w).mp hgw with hg1 | hg2
    · obtain ⟨hlt, _, hw_lt, _, _⟩ := hB12 (u, w) hg1
      exact ⟨hw_lt, by omega, (h_glue_disj_open (u, w) hg1).2,
        (h_glue_some w hw_lt u).mpr (Or.inr hg1),
        ⟨hu, hw_lt, Or.inr (Or.inl hg1)⟩⟩
    · obtain ⟨hlt, _, _, _, _⟩ := hB12 (w, u) hg2
      have hw_lt : w < nNodes := by omega
      exact ⟨hw_lt, by omega, (h_glue_disj_open (w, u) hg2).1,
        (h_glue_some w hw_lt u).mpr (Or.inl hg2),
        ⟨hu, hw_lt, Or.inr (Or.inr hg2)⟩⟩

  let stepO (u : ℕ) : ℕ := (glueAdj (μ u)).getD u

  have h_stepO_not_open : ∀ u < nNodes, μ u ∉ openNds →
      glueAdj (μ u) = some (stepO u) ∧ stepO u < nNodes ∧ stepO u ∉ openNds ∧ R_sm (μ u) (stepO u) := by
    intro u hu hnot
    have hmu_lt : μ u < nNodes := (hD2 u hu).1
    dsimp only [stepO]
    cases hg : glueAdj (μ u) with
    | none => exact absurd ((h_glue_none (μ u) hmu_lt).mp hg) hnot
    | some w =>
        dsimp only [Option.getD]
        obtain ⟨hw_lt, _, hw_not, _, hR⟩ := h_glue_props (μ u) hmu_lt w hg
        exact ⟨rfl, hw_lt, hw_not, hR⟩

  have h_stepO_lt : ∀ u < nNodes, stepO u < nNodes := by
    intro u hu
    dsimp only [stepO]
    cases hg : glueAdj (μ u) with
    | none => exact hu
    | some w => exact (h_glue_props (μ u) (hD2 u hu).1 w hg).1

  have h_iter_lt : ∀ (k u : ℕ), u < nNodes → (stepO^[k]) u < nNodes := by
    intro k
    induction k with
    | zero => intro u hu; exact hu
    | succ k ih =>
        intro u hu
        rw [Function.iterate_succ_apply']
        exact h_stepO_lt _ (ih u hu)

  have h_stepO_inj : ∀ u1 < nNodes, ∀ u2 < nNodes,
      μ u1 ∉ openNds → μ u2 ∉ openNds → stepO u1 = stepO u2 → u1 = u2 := by
    intro u1 hu1 u2 hu2 hn1 hn2 heq
    have hg1 := (h_stepO_not_open u1 hu1 hn1).1
    have hg2 := (h_stepO_not_open u2 hu2 hn2).1
    have hsym1 := (h_glue_props (μ u1) (hD2 u1 hu1).1 (stepO u1) hg1).2.2.2.1
    have hsym2 := (h_glue_props (μ u2) (hD2 u2 hu2).1 (stepO u2) hg2).2.2.2.1
    rw [heq, hsym2] at hsym1
    injection hsym1 with hmu_eq
    have hinv1 := (hD2 u1 hu1).2.1
    have hinv2 := (hD2 u2 hu2).2.1
    rw [← hinv1, ← hmu_eq, hinv2]

  
  have h_dihedral_no_reflect : ∀ z < nNodes, ∀ d : ℕ,
      (∀ k < d, μ ((stepO^[k]) z) ∉ openNds) →
      μ ((stepO^[d]) z) = z → False := by
    intro z hz d h_no_open h_end
    have h_refl : ∀ k ≤ d, μ ((stepO^[d - k]) z) = (stepO^[k]) z := by
      intro k
      induction k with
      | zero => intro _; simpa using h_end
      | succ k ih =>
          intro hk1
          have hm_lt : d - (k + 1) < d := by omega
          have hsub_eq : d - k = (d - (k + 1)) + 1 := by omega
          have ihk := ih (by omega)
          rw [hsub_eq, Function.iterate_succ_apply'] at ihk
          have h_st_lt : stepO ((stepO^[d - (k + 1)]) z) < nNodes :=
            h_stepO_lt _ (h_iter_lt _ z hz)
          have hyk_eq : stepO ((stepO^[d - (k + 1)]) z) = μ ((stepO^[k]) z) := by
            rw [← ihk, (hD2 _ h_st_lt).2.1]
          have hg_m := (h_stepO_not_open _ (h_iter_lt _ z hz) (h_no_open _ hm_lt)).1
          rw [hyk_eq] at hg_m
          have hg_sym := (h_glue_props _ (hD2 _ (h_iter_lt _ z hz)).1 _ hg_m).2.2.2.1
          have hstep_k : (stepO^[k + 1]) z = μ ((stepO^[d - (k + 1)]) z) := by
            rw [Function.iterate_succ_apply']
            dsimp only [stepO]
            rw [hg_sym]
            rfl
          exact hstep_k.symm
    by_cases hev : d % 2 = 0
    · have h1 := h_refl (d / 2) (by omega)
      have hd2 : d - d / 2 = d / 2 := by omega
      rw [hd2] at h1
      exact (hD2 _ (h_iter_lt _ z hz)).2.2 h1
    · have hk_lt : d / 2 < d := by omega
      have h1 := h_refl (d / 2) (by omega)
      have hd2 : d - d / 2 = d / 2 + 1 := by omega
      rw [hd2, Function.iterate_succ_apply'] at h1
      have h_st_lt : stepO ((stepO^[d / 2]) z) < nNodes := h_stepO_lt _ (h_iter_lt _ z hz)
      have hstep_eq : stepO ((stepO^[d / 2]) z) = μ ((stepO^[d / 2]) z) := by
        conv_rhs => rw [← h1]
        exact ((hD2 _ h_st_lt).2.1).symm
      have hg := (h_stepO_not_open _ (h_iter_lt _ z hz) (h_no_open _ hk_lt)).1
      rw [hstep_eq] at hg
      exact (h_glue_props _ (hD2 _ (h_iter_lt _ z hz)).1 _ hg).2.1 rfl

  
  have h_walk_open_vis : ∀ (fuel cur : ℕ) (vis : List ℕ),
      khWalkOpenAux μ glueAdj fuel cur vis =
        ((khWalkOpenAux μ glueAdj fuel cur []).1,
         (khWalkOpenAux μ glueAdj fuel cur []).2 ++ vis) := by
    intro fuel
    induction fuel with
    | zero => intro cur vis; simp [khWalkOpenAux]
    | succ fuel ih =>
        intro cur vis
        cases hg : glueAdj (μ cur) with
        | none => simp [khWalkOpenAux, hg]
        | some nxtG =>
            simp only [khWalkOpenAux, hg]
            rw [ih nxtG (cur :: μ cur :: vis), ih nxtG [cur, μ cur]]
            simp [List.append_assoc]

  have h_openNds_lt : ∀ nd ∈ openNds, nd < nNodes := by
    intro nd hnd
    exact List.mem_range.mp (hB11.subset (List.mem_append_right _ hnd))

  have h_walk_open_eval : ∀ startNd ∈ openNds,
      let r := khWalkOpenAux μ glueAdj (nNodes + 1) startNd []
      r.1 ∈ openNds ∧
      r.1 ≠ startNd ∧
      (∀ w : ℕ, w ∈ r.2 ↔ Relation.EqvGen R_sm startNd w) ∧
      (∀ w ∈ r.2, w ∈ openNds ↔ (w = startNd ∨ w = r.1)) := by
    intro startNd hStartOpen
    have hStartLt : startNd < nNodes := h_openNds_lt startNd hStartOpen
    have hExHit : ∃ t : ℕ, t ≤ nNodes ∧ μ ((stepO^[t]) startNd) ∈ openNds := by
      by_contra h_never
      push_neg at h_never
      have hcard : (Finset.range nNodes).card < (Finset.range (nNodes + 1)).card := by simp
      have hmaps : ∀ t ∈ Finset.range (nNodes + 1), (stepO^[t]) startNd ∈ Finset.range nNodes :=
        fun t _ => Finset.mem_range.mpr (h_iter_lt t startNd hStartLt)
      obtain ⟨t1, ht1, t2, ht2, hne, heq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      rw [Finset.mem_range] at ht1 ht2
      have h_ord : ∃ a b : ℕ, a < b ∧ b ≤ nNodes ∧ (stepO^[a]) startNd = (stepO^[b]) startNd := by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨t1, t2, hlt, by omega, heq⟩
        · exact ⟨t2, t1, hgt, by omega, heq.symm⟩
      obtain ⟨a, b, hab, hb_le, hab_eq⟩ := h_ord
      have h_desc : ∀ (k m : ℕ), k < m → m ≤ nNodes →
          (stepO^[k]) startNd = (stepO^[m]) startNd → startNd = (stepO^[m - k]) startNd := by
        intro k
        induction k with
        | zero => intro m _ _ h; simpa using h
        | succ k ih =>
            intro m hkm hm_le h_eq
            have hm1 : m = (m - 1) + 1 := by omega
            rw [Function.iterate_succ_apply', hm1, Function.iterate_succ_apply'] at h_eq
            have h_inj := h_stepO_inj _ (h_iter_lt k startNd hStartLt)
              _ (h_iter_lt (m - 1) startNd hStartLt)
              (h_never k (by omega)) (h_never (m - 1) (by omega)) h_eq
            have hsub : m - (k + 1) = (m - 1) - k := by omega
            rw [hsub]
            exact ih (m - 1) (by omega) (by omega) h_inj
      have h0_eq := h_desc a b hab hb_le hab_eq
      have hd_eq : b - a = (b - a - 1) + 1 := by omega
      rw [hd_eq, Function.iterate_succ_apply'] at h0_eq
      have h_not_op := (h_stepO_not_open _ (h_iter_lt (b - a - 1) startNd hStartLt)
        (h_never (b - a - 1) (by omega))).2.2.1
      rw [← h0_eq] at h_not_op
      exact h_not_op hStartOpen

    let L := @Nat.find _ (Classical.decPred _) hExHit
    obtain ⟨hL_le, hL_open⟩ := @Nat.find_spec _ (Classical.decPred _) hExHit
    have hL_min : ∀ t < L, μ ((stepO^[t]) startNd) ∉ openNds := by
      intro t ht h_in
      exact @Nat.find_min _ (Classical.decPred _) hExHit t ht ⟨by omega, h_in⟩

    have h_aux : ∀ (rem t fuel : ℕ) (acc : List ℕ),
        t ≤ L → L - t = rem → rem + 1 ≤ fuel →
        let r := khWalkOpenAux μ glueAdj fuel ((stepO^[t]) startNd) acc
        r.1 = μ ((stepO^[L]) startNd) ∧
        ∀ w : ℕ, w ∈ r.2 ↔ w ∈ acc ∨
          ∃ s : ℕ, t ≤ s ∧ s ≤ L ∧ (w = (stepO^[s]) startNd ∨ w = μ ((stepO^[s]) startNd)) := by
      intro rem
      induction rem with
      | zero =>
          intro t fuel acc htL hrem hfuel
          have ht_eq : t = L := by omega
          subst ht_eq
          obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
          unfold khWalkOpenAux
          have hnone : glueAdj (μ ((stepO^[L]) startNd)) = none :=
            (h_glue_none _ (hD2 _ (h_iter_lt L startNd hStartLt)).1).mpr hL_open
          dsimp only
          rw [hnone]
          refine ⟨rfl, fun w => ?_⟩
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | rfl | hw_acc)
            · exact Or.inr ⟨L, le_refl L, le_refl L, Or.inl rfl⟩
            · exact Or.inr ⟨L, le_refl L, le_refl L, Or.inr rfl⟩
            · exact Or.inl hw_acc
          · rintro (hw_acc | ⟨s, hts, hsL, h_or⟩)
            · exact Or.inr (Or.inr hw_acc)
            · have hs_eq : s = L := by omega
              subst hs_eq
              rcases h_or with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
      | succ rem ih =>
          intro t fuel acc htL hrem hfuel
          have ht_lt : t < L := by omega
          obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
          unfold khWalkOpenAux
          have hsome := (h_stepO_not_open _ (h_iter_lt t startNd hStartLt) (hL_min t ht_lt)).1
          dsimp only
          rw [hsome, ← Function.iterate_succ_apply' stepO t startNd]
          obtain ⟨ih1, ih2⟩ := ih (t + 1) fuel'
            ((stepO^[t]) startNd :: μ ((stepO^[t]) startNd) :: acc)
            (by omega) (by omega) (by omega)
          refine ⟨ih1, fun w => ?_⟩
          rw [ih2 w]
          simp only [List.mem_cons]
          constructor
          · rintro ((rfl | rfl | hw_acc) | ⟨s, hts, hsL, h_or⟩)
            · exact Or.inr ⟨t, le_refl t, htL, Or.inl rfl⟩
            · exact Or.inr ⟨t, le_refl t, htL, Or.inr rfl⟩
            · exact Or.inl hw_acc
            · exact Or.inr ⟨s, by omega, hsL, h_or⟩
          · rintro (hw_acc | ⟨s, hts, hsL, h_or⟩)
            · exact Or.inl (Or.inr (Or.inr hw_acc))
            · rcases Nat.eq_or_lt_of_le hts with rfl | hlt
              · rcases h_or with rfl | rfl
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr (Or.inl rfl))
              · exact Or.inr ⟨s, by omega, hsL, h_or⟩

    obtain ⟨h_end, h_vis_mem_raw⟩ := h_aux L 0 (nNodes + 1) [] (Nat.zero_le L) (Nat.sub_zero L) (by omega)
    dsimp only [Function.iterate_zero_apply] at h_end h_vis_mem_raw
    let r := khWalkOpenAux μ glueAdj (nNodes + 1) startNd []
    have h_vis_mem : ∀ w : ℕ, w ∈ r.2 ↔
        ∃ s ≤ L, w = (stepO^[s]) startNd ∨ w = μ ((stepO^[s]) startNd) := by
      intro w
      rw [h_vis_mem_raw w]
      simp

    have h_end_open : r.1 ∈ openNds := by rw [h_end]; exact hL_open
    have h_end_ne : r.1 ≠ startNd := by
      rw [h_end]
      intro heq
      exact h_dihedral_no_reflect startNd hStartLt L hL_min heq

    have h_iter_eqv : ∀ s ≤ L,
        Relation.EqvGen R_sm startNd ((stepO^[s]) startNd) ∧
        Relation.EqvGen R_sm startNd (μ ((stepO^[s]) startNd)) := by
      intro s
      induction s with
      | zero =>
          intro _
          dsimp only [Function.iterate_zero_apply]
          exact ⟨Relation.EqvGen.refl _,
            Relation.EqvGen.rel _ _ ⟨hStartLt, (hD2 startNd hStartLt).1, Or.inl rfl⟩⟩
      | succ s ih =>
          intro hs1
          have hs_lt : s < L := by omega
          obtain ⟨_, ih_mu⟩ := ih (by omega)
          have hR_step := (h_stepO_not_open _ (h_iter_lt s startNd hStartLt) (hL_min s hs_lt)).2.2.2
          rw [← Function.iterate_succ_apply' stepO s startNd] at hR_step
          have heqv_s1 := Relation.EqvGen.trans _ _ _ ih_mu (Relation.EqvGen.rel _ _ hR_step)
          have h_s1_lt := h_iter_lt (s + 1) startNd hStartLt
          exact ⟨heqv_s1, Relation.EqvGen.trans _ _ _ heqv_s1
            (Relation.EqvGen.rel _ _ ⟨h_s1_lt, (hD2 _ h_s1_lt).1, Or.inl rfl⟩)⟩

    have h_vis_closed : ∀ u w : ℕ, u ∈ r.2 → R_sm u w → w ∈ r.2 := by
      intro u w hu hR
      rw [h_vis_mem] at hu ⊢
      obtain ⟨s, hsL, hu_or⟩ := hu
      rcases hR.2.2 with rfl | hgl1 | hgl2
      · rcases hu_or with rfl | rfl
        · exact ⟨s, hsL, Or.inr rfl⟩
        · exact ⟨s, hsL, Or.inl ((hD2 _ (h_iter_lt s startNd hStartLt)).2.1)⟩
      · have hgw : glueAdj u = some w := (h_glue_some u hR.1 w).mpr (Or.inl hgl1)
        have hu_not_op : u ∉ openNds := fun hop => by
          rw [(h_glue_none u hR.1).mpr hop] at hgw; cases hgw
        rcases hu_or with rfl | rfl
        · by_cases hs0 : s = 0
          · subst hs0; exact absurd hStartOpen hu_not_op
          · have hs1_lt : s - 1 < L := by omega
            have hs_eq : (s - 1).succ = s := by omega
            have hg_prev := (h_stepO_not_open _ (h_iter_lt (s - 1) startNd hStartLt) (hL_min _ hs1_lt)).1
            have hg_sym := (h_glue_props _ (hD2 _ (h_iter_lt (s - 1) startNd hStartLt)).1 _ hg_prev).2.2.2.1
            rw [← Function.iterate_succ_apply' stepO (s - 1) startNd, hs_eq, hgw] at hg_sym
            injection hg_sym with hw_eq
            exact ⟨s - 1, by omega, Or.inr hw_eq⟩
        · by_cases hs_eqL : s = L
          · subst hs_eqL; exact absurd hL_open hu_not_op
          · have hs_lt : s < L := by omega
            have hg_cur := (h_stepO_not_open _ (h_iter_lt s startNd hStartLt) (hL_min s hs_lt)).1
            rw [hgw] at hg_cur
            injection hg_cur with hw_eq
            rw [hw_eq, ← Function.iterate_succ_apply' stepO s startNd]
            exact ⟨s.succ, by omega, Or.inl rfl⟩
      · have hgw : glueAdj u = some w := (h_glue_some u hR.1 w).mpr (Or.inr hgl2)
        have hu_not_op : u ∉ openNds := fun hop => by
          rw [(h_glue_none u hR.1).mpr hop] at hgw; cases hgw
        rcases hu_or with rfl | rfl
        · by_cases hs0 : s = 0
          · subst hs0; exact absurd hStartOpen hu_not_op
          · have hs1_lt : s - 1 < L := by omega
            have hs_eq : (s - 1).succ = s := by omega
            have hg_prev := (h_stepO_not_open _ (h_iter_lt (s - 1) startNd hStartLt) (hL_min _ hs1_lt)).1
            have hg_sym := (h_glue_props _ (h_iter_lt (s - 1) startNd hStartLt |> fun h => (hD2 _ h).1) _ hg_prev).2.2.2.1
            rw [← Function.iterate_succ_apply' stepO (s - 1) startNd, hs_eq, hgw] at hg_sym
            injection hg_sym with hw_eq
            exact ⟨s - 1, by omega, Or.inr hw_eq⟩
        · by_cases hs_eqL : s = L
          · subst hs_eqL; exact absurd hL_open hu_not_op
          · have hs_lt : s < L := by omega
            have hg_cur := (h_stepO_not_open _ (h_iter_lt s startNd hStartLt) (hL_min s hs_lt)).1
            rw [hgw] at hg_cur
            injection hg_cur with hw_eq
            rw [hw_eq, ← Function.iterate_succ_apply' stepO s startNd]
            exact ⟨s.succ, by omega, Or.inl rfl⟩

    have hR_sym : ∀ u w : ℕ, R_sm u w → R_sm w u := by
      rintro u w ⟨hu, hw, rfl | hg1 | hg2⟩
      · exact ⟨hw, hu, Or.inl (hD2 u hu).2.1⟩
      · exact ⟨hw, hu, Or.inr (Or.inr hg1)⟩
      · exact ⟨hw, hu, Or.inr (Or.inl hg2)⟩

    have h_vis_eqv : ∀ w : ℕ, w ∈ r.2 ↔ Relation.EqvGen R_sm startNd w := by
      intro w
      constructor
      · intro hw
        obtain ⟨s, hsL, rfl | rfl⟩ := (h_vis_mem w).mp hw
        · exact (h_iter_eqv s hsL).1
        · exact (h_iter_eqv s hsL).2
      · intro heqv
        have h_cls : ∀ x y : ℕ, Relation.EqvGen R_sm x y → (x ∈ r.2 ↔ y ∈ r.2) := by
          intro x y hxy
          induction hxy with
          | rel a b hR => exact ⟨fun ha => h_vis_closed a b ha hR,
                                 fun hb => h_vis_closed b a hb (hR_sym a b hR)⟩
          | refl a => exact Iff.rfl
          | symm a b _ ih => exact ih.symm
          | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
        exact (h_cls startNd w heqv).mp ((h_vis_mem startNd).mpr ⟨0, Nat.zero_le L, Or.inl rfl⟩)

    have h_vis_open : ∀ w ∈ r.2, w ∈ openNds ↔ (w = startNd ∨ w = r.1) := by
      intro w hw
      constructor
      · intro hw_op
        obtain ⟨s, hsL, rfl | rfl⟩ := (h_vis_mem w).mp hw
        · by_cases hs0 : s = 0
          · subst hs0; exact Or.inl rfl
          · exfalso
            have hs_eq : s = (s - 1) + 1 := by omega
            rw [hs_eq, Function.iterate_succ_apply'] at hw_op
            exact (h_stepO_not_open _ (h_iter_lt (s - 1) startNd hStartLt)
              (hL_min (s - 1) (by omega))).2.2.1 hw_op
        · by_cases hs_eqL : s = L
          · subst hs_eqL; exact Or.inr h_end.symm
          · exact absurd hw_op (hL_min s (by omega))
      · rintro (rfl | rfl)
        · exact hStartOpen
        · exact h_end_open

    exact ⟨h_end_open, h_end_ne, h_vis_eqv, h_vis_open⟩

  
  have h_openPairs_eq : openPairs = bNew.map (fun a => (a, ndOfLbl a)) := by
    rw [← hB8, List.map_map]
    conv_lhs => rw [← List.map_id openPairs]
    apply List.map_congr_left
    intro p hp
    have hp2 := (hB14 p hp).2
    rcases p with ⟨a, b⟩
    dsimp only [Function.comp_apply, id_eq] at hp2 ⊢
    rw [hp2]

  have h_openNds_map : openNds = bNew.map ndOfLbl := by
    dsimp only [openNds]
    rw [h_openPairs_eq, List.map_map]
    rfl

  have h_ndOfLbl_inj : ∀ a1 ∈ bNew, ∀ a2 ∈ bNew, ndOfLbl a1 = ndOfLbl a2 → a1 = a2 := by
    have hnd_map : (bNew.map ndOfLbl).Nodup := by rw [← h_openNds_map]; exact hB10
    exact (List.nodup_map_iff_inj_on hNdNew).mp hnd_map

  have h_openNds_surj : ∀ nd ∈ openNds, ∃ a ∈ bNew, ndOfLbl a = nd := by
    intro nd hnd
    rw [h_openNds_map] at hnd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hnd
    exact ⟨a, ha, rfl⟩

  have h_find_lbl_of_nd : ∀ a ∈ bNew, ∀ d : ℕ,
      ((openPairs.find? (fun p => Nat.beq p.2 (ndOfLbl a))).map Prod.fst).getD d = a := by
    intro a ha d
    have hp_mem : (a, ndOfLbl a) ∈ openPairs := (hB13 a ha).1
    cases hfind : openPairs.find? (fun p => Nat.beq p.2 (ndOfLbl a)) with
    | none =>
        exfalso
        have hf := List.find?_eq_none.mp hfind (a, ndOfLbl a) hp_mem
        simp at hf
    | some q =>
        dsimp only [Option.map, Option.getD]
        have hq_mem : q ∈ openPairs := List.mem_of_find?_eq_some hfind
        have hq_pred := List.find?_some hfind
        have hq2 : q.2 = ndOfLbl a := Nat.eq_of_beq_eq_true hq_pred
        obtain ⟨hq1_bNew, hq2_eq⟩ := hB14 q hq_mem
        exact h_ndOfLbl_inj q.1 hq1_bNew a ha (hq2_eq.symm.trans hq2)

  let walkPartner (a : ℕ) : ℕ :=
    ((openPairs.find? (fun p =>
      Nat.beq p.2 (khWalkOpenAux μ glueAdj (nNodes + 1) (ndOfLbl a) []).1)).map Prod.fst).getD a

  have h_walkPartner_props : ∀ a ∈ bNew,
      walkPartner a ∈ bNew ∧
      walkPartner a ≠ a ∧
      ndOfLbl (walkPartner a) = (khWalkOpenAux μ glueAdj (nNodes + 1) (ndOfLbl a) []).1 ∧
      Relation.EqvGen R_sm (ndOfLbl a) (ndOfLbl (walkPartner a)) ∧
      ∀ b ∈ bNew, Relation.EqvGen R_sm (ndOfLbl a) (ndOfLbl b) ↔ (b = a ∨ b = walkPartner a) := by
    intro a ha
    have ha_op : ndOfLbl a ∈ openNds := (hB13 a ha).2.2.1
    obtain ⟨hend_op, hend_ne, h_vis_eqv, h_vis_open⟩ := h_walk_open_eval (ndOfLbl a) ha_op
    obtain ⟨b, hb_mem, hb_nd⟩ := h_openNds_surj _ hend_op
    have hwp_eq : walkPartner a = b := by
      dsimp only [walkPartner]
      rw [← hb_nd]
      exact h_find_lbl_of_nd b hb_mem a
    rw [hwp_eq]
    have hba_ne : b ≠ a := fun he => by subst he; exact hend_ne hb_nd.symm
    have hend_in_vis : (khWalkOpenAux μ glueAdj (nNodes + 1) (ndOfLbl a) []).1 ∈
        (khWalkOpenAux μ glueAdj (nNodes + 1) (ndOfLbl a) []).2 := by
      have h_end_mem : ∀ (fuel cur : ℕ) (vis : List ℕ),
          (khWalkOpenAux μ glueAdj fuel cur vis).1 ∈ (khWalkOpenAux μ glueAdj fuel cur vis).2 := by
        intro fuel
        induction fuel with
        | zero => intro cur vis; simp [khWalkOpenAux]
        | succ fuel ih =>
            intro cur vis
            unfold khWalkOpenAux
            dsimp only
            cases glueAdj (μ cur) with
            | none => simp
            | some nxtG => exact ih nxtG _
      exact h_end_mem (nNodes + 1) (ndOfLbl a) []
    have heqv_ab : Relation.EqvGen R_sm (ndOfLbl a) (ndOfLbl b) := by
      rw [hb_nd, ← h_vis_eqv]
      exact hend_in_vis
    refine ⟨hb_mem, hba_ne, hb_nd, heqv_ab, ?_⟩
    intro x hx
    rw [← h_vis_eqv]
    constructor
    · intro hx_vis
      have hx_op : ndOfLbl x ∈ openNds := (hB13 x hx).2.2.1
      rcases (h_vis_open (ndOfLbl x) hx_vis).mp hx_op with h1 | h2
      · exact Or.inl (h_ndOfLbl_inj x hx a ha h1)
      · exact Or.inr (h_ndOfLbl_inj x hx b hb_mem (h2.trans hb_nd.symm))
    · rintro (hxa | hxb)
      · rw [hxa]; exact (h_vis_eqv (ndOfLbl a)).mpr (Relation.EqvGen.refl _)
      · rw [hxb, hb_nd]; exact hend_in_vis

  let stepOpen : List ℕ × List (ℕ × ℕ) → ℕ × ℕ → List ℕ × List (ℕ × ℕ) :=
    fun (vis, mAcc) (lbl, startNd) =>
      if khNatMem startNd vis then (vis, mAcc)
      else
        let (endNd, vis') := khWalkOpenAux μ glueAdj (nNodes + 1) startNd vis
        let endLbl := (openPairs.find? (fun p => Nat.beq p.2 endNd)).map Prod.fst |>.getD lbl
        let pair := if Nat.ble lbl endLbl then (lbl, endLbl) else (endLbl, lbl)
        (vis', pair :: mAcc)

  have h_open_fold_inv : ∀ (suff pref : List ℕ),
      pref ++ suff = bNew →
      (let st := pref.foldl (fun acc a => stepOpen acc (a, ndOfLbl a)) ([], [])
       (∀ w : ℕ, w ∈ st.1 ↔ ∃ x ∈ pref, Relation.EqvGen R_sm (ndOfLbl x) w) ∧
       st.2 = ((pref.filter (fun x => Nat.blt x (walkPartner x))).map
         (fun x => (x, walkPartner x))).reverse) →
      (let st := (pref ++ suff).foldl (fun acc a => stepOpen acc (a, ndOfLbl a)) ([], [])
       (∀ w : ℕ, w ∈ st.1 ↔ ∃ x ∈ pref ++ suff, Relation.EqvGen R_sm (ndOfLbl x) w) ∧
       st.2 = (((pref ++ suff).filter (fun x => Nat.blt x (walkPartner x))).map
         (fun x => (x, walkPartner x))).reverse) := by
    intro suff
    induction suff with
    | nil =>
        intro pref _ hInv
        simpa using hInv
    | cons a suff' ih =>
        intro pref h_eq hInv
        have h_assoc : pref ++ a :: suff' = (pref ++ [a]) ++ suff' := by simp [List.append_assoc]
        rw [h_assoc]
        apply ih (pref ++ [a]) (h_assoc ▸ h_eq)
        obtain ⟨hInvVis, hInvM⟩ := hInv
        have ha_bNew : a ∈ bNew := by rw [← h_eq]; simp
        obtain ⟨hwp_mem, hwp_ne, hwp_nd, hwp_eqv, hwp_iff⟩ := h_walkPartner_props a ha_bNew
        have h_pw_bNew := hB2
        rw [← h_eq, List.pairwise_append] at h_pw_bNew
        have h_pref_lt_a : ∀ x ∈ pref, x < a :=
          fun x hx => h_pw_bNew.2.2 x hx a List.mem_cons_self
        have h_a_lt_suff : ∀ z ∈ suff', a < z :=
          (List.pairwise_cons.mp h_pw_bNew.2.1).1
        have h_step_open : (pref ++ [a]).foldl (fun acc x => stepOpen acc (x, ndOfLbl x)) ([], []) =
            stepOpen (pref.foldl (fun acc x => stepOpen acc (x, ndOfLbl x)) ([], [])) (a, ndOfLbl a) := by
          rw [List.foldl_append]
          rfl
        rw [h_step_open]
        rcases hst : pref.foldl (fun acc x => stepOpen acc (x, ndOfLbl x)) ([], []) with ⟨vis, mAcc⟩
        rw [hst] at hInvVis hInvM
        dsimp only at hInvVis hInvM ⊢
        rcases Nat.lt_or_gt_of_ne hwp_ne.symm with ha_lt_wp | hwp_lt_a
        · 
          have h_not_vis : ndOfLbl a ∉ vis := by
            intro hin
            obtain ⟨x, hx_pref, heqv_xa⟩ := (hInvVis (ndOfLbl a)).mp hin
            have hx_bNew : x ∈ bNew := by rw [← h_eq]; exact List.mem_append_left _ hx_pref
            rcases (hwp_iff x hx_bNew).mp (Relation.EqvGen.symm _ _ heqv_xa) with hxa | hxeq
            · rw [hxa] at hx_pref; exact Nat.lt_irrefl a (h_pref_lt_a a hx_pref)
            · have := h_pref_lt_a (walkPartner a) (hxeq ▸ hx_pref); omega
          have hmemF : khNatMem (ndOfLbl a) vis = false := (h_khNatMem_false _ _).mpr h_not_vis
          dsimp only [stepOpen]
          rw [hmemF]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [h_walk_open_vis (nNodes + 1) (ndOfLbl a) vis]
          dsimp only
          have hend_lbl_eq : ((openPairs.find? (fun p =>
              Nat.beq p.2 (khWalkOpenAux μ glueAdj (nNodes + 1) (ndOfLbl a) []).1)).map Prod.fst).getD a =
              walkPartner a := rfl
          rw [hend_lbl_eq]
          have hble_t : Nat.ble a (walkPartner a) = true := (h_ble_t _ _).mpr (by omega)
          have hblt_t_a : Nat.blt a (walkPartner a) = true := (h_blt_t _ _).mpr ha_lt_wp
          rw [hble_t]
          simp only [↓reduceIte]
          obtain ⟨_, _, h_vis0_eqv, _⟩ := h_walk_open_eval (ndOfLbl a) (hB13 a ha_bNew).2.2.1
          refine ⟨fun w => ?_, ?_⟩
          · rw [List.mem_append, h_vis0_eqv w, hInvVis w]
            simp only [List.mem_append, List.mem_singleton]
            exact ⟨fun h => h.elim (fun ha_w => ⟨a, Or.inr rfl, ha_w⟩)
              (fun ⟨x, hx, hxw⟩ => ⟨x, Or.inl hx, hxw⟩),
              fun ⟨x, hx_or, hxw⟩ => hx_or.elim (fun hx => Or.inr ⟨x, hx, hxw⟩)
                (fun hxa => Or.inl (hxa ▸ hxw))⟩
          · rw [List.filter_append, List.filter_singleton, hblt_t_a]
            simp [List.map_append, List.reverse_append, hInvM]
        · 
          have hwp_in_pref : walkPartner a ∈ pref := by
            have hmem := hwp_mem
            rw [← h_eq, List.mem_append, List.mem_cons] at hmem
            rcases hmem with hp | heq_wp | hs
            · exact hp
            · omega
            · have := h_a_lt_suff (walkPartner a) hs; omega
          have h_in_vis : ndOfLbl a ∈ vis :=
            (hInvVis (ndOfLbl a)).mpr ⟨walkPartner a, hwp_in_pref, Relation.EqvGen.symm _ _ hwp_eqv⟩
          have hmemT : khNatMem (ndOfLbl a) vis = true := (h_khNatMem_true _ _).mpr h_in_vis
          dsimp only [stepOpen]
          rw [hmemT]
          simp only [↓reduceIte]
          have hblt_f_a : Nat.blt a (walkPartner a) = false := (h_blt_f _ _).mpr (by omega)
          refine ⟨fun w => ?_, ?_⟩
          · rw [hInvVis w]
            simp only [List.mem_append, List.mem_singleton]
            constructor
            · rintro ⟨x, hx, hxw⟩
              exact ⟨x, Or.inl hx, hxw⟩
            · rintro ⟨x, hx | hxa, hxw⟩
              · exact ⟨x, hx, hxw⟩
              · rw [hxa] at hxw
                exact ⟨walkPartner a, hwp_in_pref,
                  Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hwp_eqv) hxw⟩
          · rw [List.filter_append, List.filter_singleton, hblt_f_a]
            simp [hInvM]

  have h_open_done := h_open_fold_inv bNew [] (List.nil_append bNew) (by simp)
  simp only [List.nil_append] at h_open_done
  have h_fold_map_eq : openPairs.foldl stepOpen ([], []) =
      bNew.foldl (fun acc a => stepOpen acc (a, ndOfLbl a)) ([], []) := by
    rw [h_openPairs_eq, List.foldl_map]
  let visAfterOpen := (openPairs.foldl stepOpen ([], [])).1
  let mNewRaw := (openPairs.foldl stepOpen ([], [])).2
  have h_visAfterOpen : ∀ w : ℕ, w ∈ visAfterOpen ↔ ∃ a ∈ bNew, Relation.EqvGen R_sm (ndOfLbl a) w := by
    dsimp only [visAfterOpen]
    rw [h_fold_map_eq]
    exact h_open_done.1
  have h_mNewRaw : mNewRaw = ((bNew.filter (fun x => Nat.blt x (walkPartner x))).map
      (fun x => (x, walkPartner x))).reverse := by
    dsimp only [mNewRaw]
    rw [h_fold_map_eq]
    exact h_open_done.2

  
  let pairLe (p q : ℕ × ℕ) : Bool :=
    if Nat.beq p.1 q.1 then Nat.ble p.2 q.2 else Nat.ble p.1 q.1
  have h_pairLe_t : ∀ p q : ℕ × ℕ,
      pairLe p q = true ↔ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)) := by
    intro p q
    dsimp only [pairLe]
    cases hb : Nat.beq p.1 q.1
    · have hne : p.1 ≠ q.1 := fun h => by rw [h] at hb; simp at hb
      simp only [Bool.false_eq_true, ↓reduceIte, h_ble_t]
      omega
    · have heq : p.1 = q.1 := Nat.eq_of_beq_eq_true hb
      simp only [↓reduceIte, h_ble_t]
      omega
  have h_pairLe_f : ∀ p q : ℕ × ℕ,
      pairLe p q = false ↔ (q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)) := by
    intro p q
    rw [Bool.eq_false_iff, Ne, h_pairLe_t]
    omega

  have h_insPair_comm : ∀ (x y : ℕ × ℕ) (zs : List (ℕ × ℕ)),
      khInsertPairNat x (khInsertPairNat y zs) = khInsertPairNat y (khInsertPairNat x zs) := by
    intro x y zs
    induction zs with
    | nil =>
        change (if pairLe x y then [x, y] else [y, x]) = (if pairLe y x then [y, x] else [x, y])
        cases hxy : pairLe x y <;> cases hyx : pairLe y x
        · rw [h_pairLe_f] at hxy hyx; omega
        · rfl
        · rfl
        · rw [h_pairLe_t] at hxy hyx
          have heq : x = y := Prod.ext (by omega) (by omega)
          subst heq; rfl
    | cons z zs ih =>
        change khInsertPairNat x (if pairLe y z then y :: z :: zs else z :: khInsertPairNat y zs) =
          khInsertPairNat y (if pairLe x z then x :: z :: zs else z :: khInsertPairNat x zs)
        cases hxz : pairLe x z <;> cases hyz : pairLe y z
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change (if pairLe x z then x :: z :: khInsertPairNat y zs else z :: khInsertPairNat x (khInsertPairNat y zs)) =
            (if pairLe y z then y :: z :: khInsertPairNat x zs else z :: khInsertPairNat y (khInsertPairNat x zs))
          rw [hxz, hyz, ih]
          simp
        · have hxy : pairLe x y = false := by
            rw [h_pairLe_f] at hxz ⊢; rw [h_pairLe_t] at hyz; omega
          simp only [Bool.false_eq_true, ↓reduceIte]
          change (if pairLe x y then x :: y :: z :: zs else y :: (if pairLe x z then x :: z :: zs else z :: khInsertPairNat x zs)) =
            (if pairLe y z then y :: z :: khInsertPairNat x zs else z :: khInsertPairNat y (khInsertPairNat x zs))
          rw [hxy, hxz, hyz]
          simp
        · have hyx : pairLe y x = false := by
            rw [h_pairLe_t] at hxz; rw [h_pairLe_f] at hyz ⊢; omega
          simp only [Bool.false_eq_true, ↓reduceIte]
          change (if pairLe x z then x :: z :: khInsertPairNat y zs else z :: khInsertPairNat x (khInsertPairNat y zs)) =
            (if pairLe y x then y :: x :: z :: zs else x :: (if pairLe y z then y :: z :: zs else z :: khInsertPairNat y zs))
          rw [hyx, hxz, hyz]
          simp
        · simp only [↓reduceIte]
          change (if pairLe x y then x :: y :: z :: zs else y :: (if pairLe x z then x :: z :: zs else z :: khInsertPairNat x zs)) =
            (if pairLe y x then y :: x :: z :: zs else x :: (if pairLe y z then y :: z :: zs else z :: khInsertPairNat y zs))
          rw [hxz, hyz]
          cases hxy : pairLe x y <;> cases hyx : pairLe y x
          · rw [h_pairLe_f] at hxy hyx; omega
          · simp
          · simp
          · rw [h_pairLe_t] at hxy hyx
            have heq : x = y := Prod.ext (by omega) (by omega)
            subst heq; simp

  have h_sortPairs_perm : ∀ {xs ys : List (ℕ × ℕ)},
      xs.Perm ys → khSortPairsNat xs = khSortPairsNat ys := by
    intro xs ys hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp [khSortPairsNat, ih]
    | swap x y zs => simp [khSortPairsNat, h_insPair_comm]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2

  have h_wp_eq_subPartner : ∀ a ∈ bNew, walkPartner a = cpucSubPartnerArc crs' v' a := by
    intro a ha
    obtain ⟨hb_mem, hba_ne, _, heqv_ab, _⟩ := h_walkPartner_props a ha
    let b := walkPartner a
    let pa := cpucSubPortOfArc crs' a
    let pb := cpucSubPortOfArc crs' b
    have hpa_eq : ι (ndOfLbl a) = pa := (hB13 a ha).2.2.2.1
    have hpb_eq : ι (ndOfLbl b) = pb := (hB13 b hb_mem).2.2.2.1
    have hpb_fix : sigmaArcFlat crs' pb = pb := by
      rw [← hpb_eq]; exact (hB13 b hb_mem).2.2.2.2
    have hpb_lbl : (diagramAllArcsFlat crs').getD pb 0 = b := (hON_port b hb_mem).2.1
    have hpa_lbl : (diagramAllArcsFlat crs').getD pa 0 = a := (hON_port a ha).2.1
    have hpb_ne_pa : pb ≠ pa := fun he => by
      have := hpb_lbl.symm.trans (he ▸ hpa_lbl)
      exact hba_ne this
    have hpb_in_pa : pb ∈ circleOfFlat crs' v' pa := by
      rw [← hpa_eq, ← hpb_eq]
      exact (hD6 (ndOfLbl a) (hB13 a ha).2.1 (ndOfLbl b) (hB13 b hb_mem).2.1).mpr heqv_ab
    unfold cpucSubPartnerArc
    dsimp only
    change b = match (circleOfFlat crs' v' pa).find?
        (fun q => !Nat.beq q pa && Nat.beq (sigmaArcFlat crs' q) q) with
      | some q => (diagramAllArcsFlat crs').getD q 0
      | none => a
    cases hfind : (circleOfFlat crs' v' pa).find?
        (fun q => !Nat.beq q pa && Nat.beq (sigmaArcFlat crs' q) q) with
    | none =>
        exfalso
        have hf := List.find?_eq_none.mp hfind pb hpb_in_pa
        have hbf : Nat.beq pb pa = false := by
          rw [Bool.eq_false_iff]; intro h; exact hpb_ne_pa (Nat.eq_of_beq_eq_true h)
        rw [hbf, hpb_fix] at hf
        simp at hf
    | some q =>
        have hq_in : q ∈ circleOfFlat crs' v' pa := List.mem_of_find?_eq_some hfind
        have hq_pred := List.find?_some hfind
        obtain ⟨hq_ne_b, hq_fix_b⟩ := Bool.and_eq_true_iff.mp hq_pred
        have hq_ne_pa : q ≠ pa := fun he => by subst he; simp at hq_ne_b
        have hq_fix : sigmaArcFlat crs' q = q := Nat.eq_of_beq_eq_true hq_fix_b
        have h_char := (hON_part a ha).2.2.2.2
        have hq_partner : q = cpucSubPortOfArc crs' (khPartner (cpucSubMatching crs' v') a) := by
          rcases (h_char q hq_in).mp hq_fix with rfl | hqp
          · exact absurd rfl hq_ne_pa
          · exact hqp
        have hpb_partner : pb = cpucSubPortOfArc crs' (khPartner (cpucSubMatching crs' v') a) := by
          rcases (h_char pb hpb_in_pa).mp hpb_fix with he | hpbp
          · exact absurd he hpb_ne_pa
          · exact hpbp
        have hq_eq_pb : q = pb := hq_partner.trans hpb_partner.symm
        dsimp only
        rw [hq_eq_pb, hpb_lbl]

  have hD1 : sm.mNew = cpucSubMatching crs' v' := by
    have hsm_mNew : sm.mNew = khSortPairsNat mNewRaw := rfl
    rw [hsm_mNew, h_mNewRaw, h_sortPairs_perm (List.reverse_perm _)]
    unfold cpucSubMatching
    dsimp only [bNew]
    congr 1
    have hf_eq : bNew.filter (fun x => Nat.blt x (walkPartner x)) =
        bNew.filter (fun x => Nat.blt x (cpucSubPartnerArc crs' v' x)) :=
      List.filter_congr (fun x hx => by rw [h_wp_eq_subPartner x hx])
    rw [hf_eq]
    apply List.map_congr_left
    intro x hx
    rw [h_wp_eq_subPartner x (List.mem_of_mem_filter hx)]

  
  have h_le_nd_to_lt : ∀ xs : List ℕ,
      List.Pairwise (· ≤ ·) xs → xs.Nodup → List.Pairwise (· < ·) xs := by
    intro xs hle hnd
    induction xs with
    | nil => exact List.Pairwise.nil
    | cons x tl ih =>
        rw [List.pairwise_cons] at hle ⊢
        rw [List.nodup_cons] at hnd
        refine ⟨fun y hy => ?_, ih hle.2 hnd.2⟩
        have hxy_le := hle.1 y hy
        have hxy_ne : x ≠ y := fun he => hnd.1 (he ▸ hy)
        omega

  have h_walk_loop_eval : ∀ nd < nNodes, nd ∉ visAfterOpen →
      let comp := sortNatList (khWalkLoopAux μ glueAdj (nNodes + 1) nd [])
      comp ≠ [] ∧
      List.Pairwise (· < ·) comp ∧
      (∀ w ∈ comp, w < nNodes ∧ w ∉ openNds) ∧
      (∃ w ∈ comp, kB ≤ w) ∧
      nd ∈ comp ∧
      (∀ w : ℕ, w ∈ comp ↔ Relation.EqvGen R_sm (comp.headD 0) w) ∧
      ¬ (∃ lbl ∈ bNew, Relation.EqvGen R_sm (comp.headD 0) (ndOfLbl lbl)) := by
    intro nd hnd hnot_vis
    have h_no_bNew : ∀ w : ℕ, Relation.EqvGen R_sm nd w →
        w < nNodes ∧ w ∉ openNds ∧ ¬ (∃ lbl ∈ bNew, Relation.EqvGen R_sm w (ndOfLbl lbl)) := by
      intro w heqv
      have hw_lt : w < nNodes := (h_eqv_lt nd w heqv).mp hnd
      have h_no_lbl : ¬ (∃ lbl ∈ bNew, Relation.EqvGen R_sm w (ndOfLbl lbl)) := by
        rintro ⟨lbl, hlbl, heqv_wl⟩
        apply hnot_vis
        rw [h_visAfterOpen]
        exact ⟨lbl, hlbl, Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ heqv heqv_wl)⟩
      have hw_not_op : w ∉ openNds := by
        intro hop
        obtain ⟨lbl, hlbl, hnd_eq⟩ := h_openNds_surj w hop
        exact h_no_lbl ⟨lbl, hlbl, by rw [hnd_eq]; exact Relation.EqvGen.refl w⟩
      exact ⟨hw_lt, hw_not_op, h_no_lbl⟩

    have h_orb_eqv : ∀ t : ℕ,
        Relation.EqvGen R_sm nd ((stepO^[t]) nd) ∧
        Relation.EqvGen R_sm nd (μ ((stepO^[t]) nd)) := by
      intro t
      induction t with
      | zero =>
          dsimp only [Function.iterate_zero_apply]
          exact ⟨Relation.EqvGen.refl nd,
            Relation.EqvGen.rel _ _ ⟨hnd, (hD2 nd hnd).1, Or.inl rfl⟩⟩
      | succ t ih =>
          obtain ⟨_, ih_mu⟩ := ih
          have hmu_not_op : μ ((stepO^[t]) nd) ∉ openNds := (h_no_bNew _ ih_mu).2.1
          have hR_st := (h_stepO_not_open _ (h_iter_lt t nd hnd) hmu_not_op).2.2.2
          rw [← Function.iterate_succ_apply' stepO t nd] at hR_st
          have heqv_t1 := Relation.EqvGen.trans _ _ _ ih_mu (Relation.EqvGen.rel _ _ hR_st)
          have ht1_lt := h_iter_lt (t + 1) nd hnd
          exact ⟨heqv_t1, Relation.EqvGen.trans _ _ _ heqv_t1
            (Relation.EqvGen.rel _ _ ⟨ht1_lt, (hD2 _ ht1_lt).1, Or.inl rfl⟩)⟩

    have h_orb_mu_not_op : ∀ t : ℕ, μ ((stepO^[t]) nd) ∉ openNds :=
      fun t => (h_no_bNew _ (h_orb_eqv t).2).2.1

    have h_orb_cancel : ∀ (k a b : ℕ),
        (stepO^[k + a]) nd = (stepO^[k + b]) nd → (stepO^[a]) nd = (stepO^[b]) nd := by
      intro k
      induction k with
      | zero => intro a b h; simpa using h
      | succ k ih =>
          intro a b h
          have hk1a : k + 1 + a = (k + a) + 1 := by omega
          have hk1b : k + 1 + b = (k + b) + 1 := by omega
          rw [hk1a, hk1b, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
          exact ih a b (h_stepO_inj _ (h_iter_lt (k + a) nd hnd) _ (h_iter_lt (k + b) nd hnd)
            (h_orb_mu_not_op (k + a)) (h_orb_mu_not_op (k + b)) h)

    have hExPer : ∃ d : ℕ, 1 ≤ d ∧ d ≤ nNodes ∧ (stepO^[d]) nd = nd := by
      have hcard : (Finset.range nNodes).card < (Finset.range (nNodes + 1)).card := by simp
      have hmaps : ∀ t ∈ Finset.range (nNodes + 1), (stepO^[t]) nd ∈ Finset.range nNodes :=
        fun t _ => Finset.mem_range.mpr (h_iter_lt t nd hnd)
      obtain ⟨t1, ht1, t2, ht2, hne, heq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      rw [Finset.mem_range] at ht1 ht2
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨t2 - t1, by omega, by omega, ?_⟩
        have h_c := h_orb_cancel t1 (t2 - t1) 0 (by
          have ht2_eq : t1 + (t2 - t1) = t2 := by omega
          rw [ht2_eq, Nat.add_zero]
          exact heq.symm)
        simpa using h_c
      · refine ⟨t1 - t2, by omega, by omega, ?_⟩
        have h_c := h_orb_cancel t2 (t1 - t2) 0 (by
          have ht1_eq : t2 + (t1 - t2) = t1 := by omega
          rw [ht1_eq, Nat.add_zero]
          exact heq)
        simpa using h_c

    let L := @Nat.find _ (Classical.decPred _) hExPer
    obtain ⟨hL_ge1, hL_le, hL_per⟩ := @Nat.find_spec _ (Classical.decPred _) hExPer
    have hL_min : ∀ d : ℕ, 1 ≤ d → d < L → (stepO^[d]) nd ≠ nd := by
      intro d hd1 hd_lt h_eq
      exact @Nat.find_min _ (Classical.decPred _) hExPer d hd_lt ⟨hd1, by omega, h_eq⟩

    have h_u_inj : ∀ s < L, ∀ t < L, (stepO^[s]) nd = (stepO^[t]) nd → s = t := by
      intro s hs t ht heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hc := h_orb_cancel s (t - s) 0 (by
          have ht_eq : s + (t - s) = t := by omega
          rw [ht_eq, Nat.add_zero]; exact heq.symm)
        dsimp only [Function.iterate_zero_apply] at hc
        exact hL_min (t - s) (by omega) (by omega) hc
      · have hc := h_orb_cancel t (s - t) 0 (by
          have hs_eq : t + (s - t) = s := by omega
          rw [hs_eq, Nat.add_zero]; exact heq)
        dsimp only [Function.iterate_zero_apply] at hc
        exact hL_min (s - t) (by omega) (by omega) hc

    have h_u_ne_mu : ∀ s : ℕ, ∀ t : ℕ, (stepO^[s]) nd ≠ μ ((stepO^[t]) nd) := by
      intro s t heq
      rcases le_or_gt s t with hle | hgt
      · have ht_eq : t = (t - s) + s := by omega
        have hiter : (stepO^[t]) nd = (stepO^[t - s]) ((stepO^[s]) nd) := by
          conv_lhs => rw [ht_eq]
          exact Function.iterate_add_apply stepO (t - s) s nd
        have h_refl_eq : μ ((stepO^[t - s]) ((stepO^[s]) nd)) = (stepO^[s]) nd := by
          rw [← hiter]; exact heq.symm
        exact h_dihedral_no_reflect ((stepO^[s]) nd) (h_iter_lt s nd hnd) (t - s)
          (fun k _ => by
            rw [← Function.iterate_add_apply stepO k s nd]
            exact h_orb_mu_not_op (k + s))
          h_refl_eq
      · have hs_eq : s = (s - t) + t := by omega
        have hiter : (stepO^[s]) nd = (stepO^[s - t]) ((stepO^[t]) nd) := by
          conv_lhs => rw [hs_eq]
          exact Function.iterate_add_apply stepO (s - t) t nd
        have h_refl_eq : μ ((stepO^[s - t]) ((stepO^[t]) nd)) = (stepO^[t]) nd := by
          rw [← hiter, heq]
          exact (hD2 _ (h_iter_lt t nd hnd)).2.1
        exact h_dihedral_no_reflect ((stepO^[t]) nd) (h_iter_lt t nd hnd) (s - t)
          (fun k _ => by
            rw [← Function.iterate_add_apply stepO k t nd]
            exact h_orb_mu_not_op (k + t))
          h_refl_eq

    have h_loop_aux : ∀ (rem t fuel : ℕ) (acc : List ℕ),
        t ≤ L → L - t = rem → rem + 1 ≤ fuel →
        acc.Nodup →
        (∀ w : ℕ, w ∈ acc ↔ ∃ s < t, w = (stepO^[s]) nd ∨ w = μ ((stepO^[s]) nd)) →
        let out := khWalkLoopAux μ glueAdj fuel ((stepO^[t]) nd) acc
        out.Nodup ∧
        ∀ w : ℕ, w ∈ out ↔ ∃ s < L, w = (stepO^[s]) nd ∨ w = μ ((stepO^[s]) nd) := by
      intro rem
      induction rem with
      | zero =>
          intro t fuel acc htL hrem hfuel hnd_acc hmem_acc
          have ht_eq : t = L := by omega
          subst ht_eq
          obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
          unfold khWalkLoopAux
          have h_in_acc : (stepO^[L]) nd ∈ acc := by
            rw [hL_per, hmem_acc]
            exact ⟨0, hL_ge1, Or.inl rfl⟩
          have hmemT : khNatMem ((stepO^[L]) nd) acc = true := (h_khNatMem_true _ _).mpr h_in_acc
          rw [hmemT]
          simp only [↓reduceIte]
          exact ⟨hnd_acc, hmem_acc⟩
      | succ rem ih =>
          intro t fuel acc htL hrem hfuel hnd_acc hmem_acc
          have ht_lt : t < L := by omega
          obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
          unfold khWalkLoopAux
          have hut_not_acc : (stepO^[t]) nd ∉ acc := by
            rw [hmem_acc]
            rintro ⟨s, hst, heq | heq⟩
            · have := h_u_inj t ht_lt s (by omega) heq; omega
            · exact h_u_ne_mu t s heq
          have hmu_not_acc : μ ((stepO^[t]) nd) ∉ acc := by
            rw [hmem_acc]
            rintro ⟨s, hst, heq | heq⟩
            · exact h_u_ne_mu s t heq.symm
            · have h_ut_eq : (stepO^[t]) nd = (stepO^[s]) nd := by
                rw [← (hD2 _ (h_iter_lt t nd hnd)).2.1, heq, (hD2 _ (h_iter_lt s nd hnd)).2.1]
              have := h_u_inj t ht_lt s (by omega) h_ut_eq; omega
          have hut_ne_mu : (stepO^[t]) nd ≠ μ ((stepO^[t]) nd) := h_u_ne_mu t t
          have hmemF : khNatMem ((stepO^[t]) nd) acc = false :=
            (h_khNatMem_false _ _).mpr hut_not_acc
          have hsome := (h_stepO_not_open _ (h_iter_lt t nd hnd) (h_orb_mu_not_op t)).1
          rw [hmemF]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hsome, ← Function.iterate_succ_apply' stepO t nd]
          have hnd_acc' : ((stepO^[t]) nd :: μ ((stepO^[t]) nd) :: acc).Nodup := by
            rw [List.nodup_cons, List.nodup_cons]
            exact ⟨by simp [hut_ne_mu, hut_not_acc], hmu_not_acc, hnd_acc⟩
          have hmem_acc' : ∀ w : ℕ, w ∈ ((stepO^[t]) nd :: μ ((stepO^[t]) nd) :: acc) ↔
              ∃ s < t + 1, w = (stepO^[s]) nd ∨ w = μ ((stepO^[s]) nd) := by
            intro w
            simp only [List.mem_cons, hmem_acc w]
            constructor
            · rintro (rfl | rfl | ⟨s, hst, h_or⟩)
              · exact ⟨t, Nat.lt_succ_self t, Or.inl rfl⟩
              · exact ⟨t, Nat.lt_succ_self t, Or.inr rfl⟩
              · exact ⟨s, by omega, h_or⟩
            · rintro ⟨s, hs_lt1, h_or⟩
              rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hs_lt1) with rfl | hst
              · rcases h_or with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨s, hst, h_or⟩)
          exact ih (t + 1) fuel' _ (by omega) (by omega) (by omega) hnd_acc' hmem_acc'

    obtain ⟨h_raw_nd, h_raw_mem⟩ := h_loop_aux L 0 (nNodes + 1) [] (Nat.zero_le L) (Nat.sub_zero L)
      (by omega) List.nodup_nil (by simp)
    dsimp only [Function.iterate_zero_apply] at h_raw_nd h_raw_mem

    let rawComp := khWalkLoopAux μ glueAdj (nNodes + 1) nd []
    let comp := sortNatList rawComp

    have h_raw_closed : ∀ u w : ℕ, u ∈ rawComp → R_sm u w → w ∈ rawComp := by
      intro u w hu hR
      rw [h_raw_mem] at hu ⊢
      obtain ⟨s, hsL, hu_or⟩ := hu
      rcases hR.2.2 with rfl | hgl1 | hgl2
      · rcases hu_or with rfl | rfl
        · exact ⟨s, hsL, Or.inr rfl⟩
        · exact ⟨s, hsL, Or.inl ((hD2 _ (h_iter_lt s nd hnd)).2.1)⟩
      · have hgw : glueAdj u = some w := (h_glue_some u hR.1 w).mpr (Or.inl hgl1)
        rcases hu_or with rfl | rfl
        · let s_prev := if s = 0 then L - 1 else s - 1
          have hsp_lt : s_prev < L := by dsimp [s_prev]; split_ifs <;> omega
          have h_step_sp : stepO ((stepO^[s_prev]) nd) = (stepO^[s]) nd := by
            rw [← Function.iterate_succ_apply' stepO s_prev nd]
            by_cases hs0 : s = 0
            · have hsp : s_prev.succ = L := by dsimp only [s_prev]; rw [if_pos hs0]; omega
              rw [hsp, hs0, hL_per]; rfl
            · have hsp : s_prev.succ = s := by dsimp only [s_prev]; rw [if_neg hs0]; omega
              rw [hsp]
          have hg_prev := (h_stepO_not_open _ (h_iter_lt s_prev nd hnd) (h_orb_mu_not_op s_prev)).1
          have hg_sym := (h_glue_props _ (hD2 _ (h_iter_lt s_prev nd hnd)).1 _ hg_prev).2.2.2.1
          rw [h_step_sp, hgw] at hg_sym
          injection hg_sym with hw_eq
          exact ⟨s_prev, hsp_lt, Or.inr hw_eq⟩
        · have hg_cur := (h_stepO_not_open _ (h_iter_lt s nd hnd) (h_orb_mu_not_op s)).1
          rw [hgw] at hg_cur
          injection hg_cur with hw_eq
          rw [hw_eq, ← Function.iterate_succ_apply' stepO s nd]
          by_cases hs1_eq : s.succ = L
          · rw [hs1_eq, hL_per]
            exact ⟨0, hL_ge1, Or.inl rfl⟩
          · exact ⟨s.succ, by omega, Or.inl rfl⟩
      · have hgw : glueAdj u = some w := (h_glue_some u hR.1 w).mpr (Or.inr hgl2)
        rcases hu_or with rfl | rfl
        · let s_prev := if s = 0 then L - 1 else s - 1
          have hsp_lt : s_prev < L := by dsimp [s_prev]; split_ifs <;> omega
          have h_step_sp : stepO ((stepO^[s_prev]) nd) = (stepO^[s]) nd := by
            rw [← Function.iterate_succ_apply' stepO s_prev nd]
            by_cases hs0 : s = 0
            · have hsp : s_prev.succ = L := by dsimp only [s_prev]; rw [if_pos hs0]; omega
              rw [hsp, hs0, hL_per]; rfl
            · have hsp : s_prev.succ = s := by dsimp only [s_prev]; rw [if_neg hs0]; omega
              rw [hsp]
          have hg_prev := (h_stepO_not_open _ (h_iter_lt s_prev nd hnd) (h_orb_mu_not_op s_prev)).1
          have hg_sym := (h_glue_props _ (hD2 _ (h_iter_lt s_prev nd hnd)).1 _ hg_prev).2.2.2.1
          rw [h_step_sp, hgw] at hg_sym
          injection hg_sym with hw_eq
          exact ⟨s_prev, hsp_lt, Or.inr hw_eq⟩
        · have hg_cur := (h_stepO_not_open _ (h_iter_lt s nd hnd) (h_orb_mu_not_op s)).1
          rw [hgw] at hg_cur
          injection hg_cur with hw_eq
          rw [hw_eq, ← Function.iterate_succ_apply' stepO s nd]
          by_cases hs1_eq : s.succ = L
          · rw [hs1_eq, hL_per]
            exact ⟨0, hL_ge1, Or.inl rfl⟩
          · exact ⟨s.succ, by omega, Or.inl rfl⟩

    have hR_sym : ∀ u w : ℕ, R_sm u w → R_sm w u := by
      rintro u w ⟨hu, hw, rfl | hg1 | hg2⟩
      · exact ⟨hw, hu, Or.inl (hD2 u hu).2.1⟩
      · exact ⟨hw, hu, Or.inr (Or.inr hg1)⟩
      · exact ⟨hw, hu, Or.inr (Or.inl hg2)⟩

    have h_comp_eqv_nd : ∀ w : ℕ, w ∈ comp ↔ Relation.EqvGen R_sm nd w := by
      intro w
      rw [(h_sort_perm rawComp).mem_iff]
      constructor
      · intro hw
        obtain ⟨s, _, rfl | rfl⟩ := (h_raw_mem w).mp hw
        · exact (h_orb_eqv s).1
        · exact (h_orb_eqv s).2
      · intro heqv
        have h_cls : ∀ x y : ℕ, Relation.EqvGen R_sm x y → (x ∈ rawComp ↔ y ∈ rawComp) := by
          intro x y hxy
          induction hxy with
          | rel a b hR => exact ⟨fun ha => h_raw_closed a b ha hR,
                                 fun hb => h_raw_closed b a hb (hR_sym a b hR)⟩
          | refl a => exact Iff.rfl
          | symm a b _ ih => exact ih.symm
          | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
        exact (h_cls nd w heqv).mp ((h_raw_mem nd).mpr ⟨0, hL_ge1, Or.inl rfl⟩)

    have h_nd_in_comp : nd ∈ comp := (h_comp_eqv_nd nd).mpr (Relation.EqvGen.refl nd)
    have h_comp_ne : comp ≠ [] := fun he => by rw [he] at h_nd_in_comp; cases h_nd_in_comp
    have h_comp_nd : comp.Nodup := (h_sort_perm rawComp).nodup_iff.mpr h_raw_nd
    have h_comp_pw : List.Pairwise (· < ·) comp :=
      h_le_nd_to_lt comp (h_sort_sorted rawComp) h_comp_nd
    have h_head_in : comp.headD 0 ∈ comp := by
      cases hc : comp with
      | nil => exact absurd hc h_comp_ne
      | cons hd tl => simp
    have h_eqv_nd_head : Relation.EqvGen R_sm nd (comp.headD 0) :=
      (h_comp_eqv_nd (comp.headD 0)).mp h_head_in

    have h_comp_eqv_head : ∀ w : ℕ, w ∈ comp ↔ Relation.EqvGen R_sm (comp.headD 0) w := by
      intro w
      rw [h_comp_eqv_nd w]
      exact ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h_eqv_nd_head) h,
             fun h => Relation.EqvGen.trans _ _ _ h_eqv_nd_head h⟩

    have h_comp_bounds : ∀ w ∈ comp, w < nNodes ∧ w ∉ openNds := by
      intro w hw
      have heqv := (h_comp_eqv_nd w).mp hw
      exact ⟨(h_no_bNew w heqv).1, (h_no_bNew w heqv).2.1⟩

    have h_comp_ge_kB : ∃ w ∈ comp, kB ≤ w := by
      have hnd_not_op : nd ∉ openNds := (h_no_bNew nd (Relation.EqvGen.refl nd)).2.1
      cases hg : glueAdj nd with
      | none => exact absurd ((h_glue_none nd hnd).mp hg) hnd_not_op
      | some w0 =>
          rcases (h_glue_some nd hnd w0).mp hg with hg1 | hg2
          · obtain ⟨_, hkB_w0, hw0_lt, _, _⟩ := hB12 (nd, w0) hg1
            exact ⟨w0, (h_comp_eqv_nd w0).mpr (Relation.EqvGen.rel _ _ ⟨hnd, hw0_lt, Or.inr (Or.inl hg1)⟩),
              hkB_w0⟩
          · obtain ⟨_, hkB_nd, _, _, _⟩ := hB12 (w0, nd) hg2
            exact ⟨nd, h_nd_in_comp, hkB_nd⟩

    exact ⟨h_comp_ne, h_comp_pw, h_comp_bounds, h_comp_ge_kB, h_nd_in_comp, h_comp_eqv_head,
      (h_no_bNew (comp.headD 0) h_eqv_nd_head).2.2⟩

  let stepLoop : List ℕ × List (List ℕ) → ℕ → List ℕ × List (List ℕ) :=
    fun (vis, lAcc) nd =>
      if khNatMem nd vis then (vis, lAcc)
      else
        let comp := sortNatList (khWalkLoopAux μ glueAdj (nNodes + 1) nd [])
        (vis ++ comp, lAcc ++ [comp])

  have h_loop_fold_inv : ∀ k ≤ nNodes,
      let st := (List.range k).foldl stepLoop (visAfterOpen, [])
      let vis := st.1
      let lAcc := st.2
      (∀ w : ℕ, w ∈ vis ↔ w ∈ visAfterOpen ∨ ∃ i < lAcc.length, w ∈ lAcc.getD i []) ∧
      (∀ i < lAcc.length,
        let lp := lAcc.getD i []
        lp ≠ [] ∧
        List.Pairwise (· < ·) lp ∧
        (∀ w ∈ lp, w < nNodes ∧ w ∉ openNds) ∧
        (∃ w ∈ lp, kB ≤ w) ∧
        (∀ w : ℕ, w ∈ lp ↔ Relation.EqvGen R_sm (lp.headD 0) w) ∧
        ¬ (∃ lbl ∈ bNew, Relation.EqvGen R_sm (lp.headD 0) (ndOfLbl lbl))) ∧
      (∀ i < lAcc.length, ∀ j < lAcc.length, i ≠ j →
        ¬ Relation.EqvGen R_sm ((lAcc.getD i []).headD 0) ((lAcc.getD j []).headD 0)) ∧
      (∀ nd < k, nd ∈ vis) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [List.range_zero, List.foldl_nil]
        refine ⟨fun w => by simp, fun i hi => by simp at hi, fun i hi => by simp at hi,
          fun nd hnd => by omega⟩
    | succ k ih =>
        intro hk1
        have hk_lt : k < nNodes := by omega
        obtain ⟨ihVis, ihLoops, ihDisj, ihCov⟩ := ih (by omega)
        have h_step : (List.range (k + 1)).foldl stepLoop (visAfterOpen, []) =
            stepLoop ((List.range k).foldl stepLoop (visAfterOpen, [])) k := by
          rw [List.range_succ, List.foldl_append]
          rfl
        rw [h_step]
        rcases hst : (List.range k).foldl stepLoop (visAfterOpen, []) with ⟨vis, lAcc⟩
        rw [hst] at ihVis ihLoops ihDisj ihCov
        dsimp only at ihVis ihLoops ihDisj ihCov ⊢
        by_cases hk_in : k ∈ vis
        · have hmemT : khNatMem k vis = true := (h_khNatMem_true k vis).mpr hk_in
          dsimp only [stepLoop]
          rw [hmemT]
          simp only [↓reduceIte]
          refine ⟨ihVis, ihLoops, ihDisj, ?_⟩
          intro nd hnd_lt
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hnd_lt) with rfl | hlt
          · exact hk_in
          · exact ihCov nd hlt
        · have hmemF : khNatMem k vis = false := (h_khNatMem_false k vis).mpr hk_in
          dsimp only [stepLoop]
          rw [hmemF]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hk_not_open : k ∉ visAfterOpen := fun ho => hk_in ((ihVis k).mpr (Or.inl ho))
          obtain ⟨hc_ne, hc_pw, hc_bds, hc_ge, hk_in_c, hc_eqv, hc_no_lbl⟩ :=
            h_walk_loop_eval k hk_lt hk_not_open
          let comp := sortNatList (khWalkLoopAux μ glueAdj (nNodes + 1) k [])
          have h_len_app : (lAcc ++ [comp]).length = lAcc.length + 1 := by simp
          have h_getD_lt : ∀ i < lAcc.length, (lAcc ++ [comp]).getD i [] = lAcc.getD i [] :=
            fun i hi => List.getD_append lAcc [comp] [] i hi
          have h_getD_eq : (lAcc ++ [comp]).getD lAcc.length [] = comp := by
            rw [List.getD_append_right lAcc [comp] [] lAcc.length (le_refl _), Nat.sub_self]
            rfl
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro w
            rw [List.mem_append, ihVis w, h_len_app]
            constructor
            · rintro ((hw_op | ⟨i, hi, hwi⟩) | hwc)
              · exact Or.inl hw_op
              · exact Or.inr ⟨i, by omega, by rw [h_getD_lt i hi]; exact hwi⟩
              · exact Or.inr ⟨lAcc.length, by omega, by rw [h_getD_eq]; exact hwc⟩
            · rintro (hw_op | ⟨i, hi1, hwi⟩)
              · exact Or.inl (Or.inl hw_op)
              · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi1) with rfl | hilt
                · rw [h_getD_eq] at hwi; exact Or.inr hwi
                · rw [h_getD_lt i hilt] at hwi; exact Or.inl (Or.inr ⟨i, hilt, hwi⟩)
          · intro i hi1
            rw [h_len_app] at hi1
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi1) with rfl | hilt
            · rw [h_getD_eq]
              exact ⟨hc_ne, hc_pw, hc_bds, hc_ge, hc_eqv, hc_no_lbl⟩
            · rw [h_getD_lt i hilt]
              exact ihLoops i hilt
          · intro i hi1 j hj1 hne
            rw [h_len_app] at hi1 hj1
            have h_not_eqv_new : ∀ idx < lAcc.length,
                ¬ Relation.EqvGen R_sm ((lAcc.getD idx []).headD 0) (comp.headD 0) := by
              intro idx hidx heqv_ic
              have hk_eqv_c : Relation.EqvGen R_sm (comp.headD 0) k := (hc_eqv k).mp hk_in_c
              have hk_in_idx : k ∈ lAcc.getD idx [] :=
                ((ihLoops idx hidx).2.2.2.2.1 k).mpr (Relation.EqvGen.trans _ _ _ heqv_ic hk_eqv_c)
              exact hk_in ((ihVis k).mpr (Or.inr ⟨idx, hidx, hk_in_idx⟩))
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi1) with rfl | hilt <;>
              rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj1) with rfl | hjlt
            · exact absurd rfl hne
            · rw [h_getD_eq, h_getD_lt j hjlt]
              exact fun h => h_not_eqv_new j hjlt (Relation.EqvGen.symm _ _ h)
            · rw [h_getD_lt i hilt, h_getD_eq]
              exact h_not_eqv_new i hilt
            · rw [h_getD_lt i hilt, h_getD_lt j hjlt]
              exact ihDisj i hilt j hjlt hne
          · intro nd hnd_lt
            rw [List.mem_append]
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hnd_lt) with rfl | hlt
            · exact Or.inr hk_in_c
            · exact Or.inl (ihCov nd hlt)

  obtain ⟨hLVis, hLLoops, hLDisj, hLCov⟩ := h_loop_fold_inv nNodes (le_refl nNodes)
  have h_sm_loops_eq : sm.loops = ((List.range nNodes).foldl stepLoop (visAfterOpen, [])).2 := rfl
  rw [← h_sm_loops_eq] at hLLoops hLDisj hLVis

  
  have h_head_lt : ∀ i < sm.loops.length, (sm.loops.getD i []).headD 0 < nNodes := by
    intro i hi
    obtain ⟨hne, _, hbds, _, _, _⟩ := hLLoops i hi
    have hmem : (sm.loops.getD i []).headD 0 ∈ sm.loops.getD i [] := by
      cases hc : sm.loops.getD i [] with
      | nil => exact absurd hc hne
      | cons hd tl => simp
    exact (hbds _ hmem).1

  have h_head_closed : ∀ i < sm.loops.length,
      cpucIsOpenOrbit crs' v' (ι ((sm.loops.getD i []).headD 0)) = false := by
    intro i hi
    have hh_lt := h_head_lt i hi
    have hno_lbl := (hLLoops i hi).2.2.2.2.2
    rw [Bool.eq_false_iff, Ne, h_open_node_iff _ hh_lt]
    exact hno_lbl

  have hD8 : ∀ i < sm.loops.length,
      sm.loops.getD i [] ≠ [] ∧
      List.Pairwise (· < ·) (sm.loops.getD i []) ∧
      (∀ nd ∈ sm.loops.getD i [], nd < nNodes ∧ nd ∉ openNds) ∧
      (∃ nd ∈ sm.loops.getD i [], kB ≤ nd) ∧
      (∀ nd < nNodes,
        nd ∈ sm.loops.getD i [] ↔ Relation.EqvGen R_sm ((sm.loops.getD i []).headD 0) nd) ∧
      cpucIsOpenOrbit crs' v' (ι ((sm.loops.getD i []).headD 0)) = false := by
    intro i hi
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := hLLoops i hi
    exact ⟨h1, h2, h3, h4, fun nd _ => h5 nd, h_head_closed i hi⟩

  have hD9 : ∀ i < sm.loops.length, ∀ j < sm.loops.length, i ≠ j →
      sameCircleFlat crs' v'
        (ι ((sm.loops.getD i []).headD 0))
        (ι ((sm.loops.getD j []).headD 0)) = false := by
    intro i hi j hj hne
    rw [h_same_false, hD6 _ (h_head_lt i hi) _ (h_head_lt j hj)]
    exact hLDisj i hi j hj hne

  have hD10 : ∀ nd < nNodes,
      (cpucIsOpenOrbit crs' v' (ι nd) = false ↔ ∃ i < sm.loops.length, nd ∈ sm.loops.getD i []) ∧
      (cpucIsOpenOrbit crs' v' (ι nd) = true ↔ ∃ lbl ∈ bNew, Relation.EqvGen R_sm nd (ndOfLbl lbl)) := by
    intro nd hnd
    refine ⟨?_, h_open_node_iff nd hnd⟩
    rw [Bool.eq_false_iff, Ne, h_open_node_iff nd hnd]
    constructor
    · intro hno_lbl
      have hnot_open : nd ∉ visAfterOpen := by
        rw [h_visAfterOpen]
        rintro ⟨lbl, hlbl, heqv⟩
        exact hno_lbl ⟨lbl, hlbl, Relation.EqvGen.symm _ _ heqv⟩
      rcases (hLVis nd).mp (hLCov nd hnd) with hop | hex
      · exact absurd hop hnot_open
      · exact hex
    · rintro ⟨i, hi, hnd_in⟩ ⟨lbl, hlbl, heqv_nl⟩
      have heqv_hn : Relation.EqvGen R_sm ((sm.loops.getD i []).headD 0) nd :=
        ((hLLoops i hi).2.2.2.2.1 nd).mp hnd_in
      exact (hLLoops i hi).2.2.2.2.2 ⟨lbl, hlbl, Relation.EqvGen.trans _ _ _ heqv_hn heqv_nl⟩

  have hD13 : ∀ r0 ∈ cpucIntCircleReps crs v,
      r0 ∈ cpucIntCircleReps crs' v' ∧
      ∀ i < sm.loops.length,
        sameCircleFlat crs' v' (ι ((sm.loops.getD i []).headD 0)) r0 = false := by
    intro r0 hr0
    obtain ⟨hr0_new, hr0_disj⟩ := h_old_rep_prop r0 hr0
    exact ⟨hr0_new, fun i hi => hr0_disj _ (h_head_lt i hi)⟩

  have hD14 : ∀ r' ∈ cpucIntCircleReps crs' v', r' ∉ cpucIntCircleReps crs v →
      ∃ i < sm.loops.length,
        sameCircleFlat crs' v' (ι ((sm.loops.getD i []).headD 0)) r' = true := by
    intro r' hr' hr'_not
    obtain ⟨nd, hnd, hcl_nd, h_same_nd⟩ := h_new_rep_meets_node r' hr' hr'_not
    obtain ⟨i, hi, hnd_in⟩ := (hD10 nd hnd).1.mp hcl_nd
    have hh_lt := h_head_lt i hi
    have h_same_hi_nd : sameCircleFlat crs' v' (ι ((sm.loops.getD i []).headD 0)) (ι nd) = true := by
      rw [h_same_true, hD6 _ hh_lt nd hnd]
      exact ((hLLoops i hi).2.2.2.2.1 nd).mp hnd_in
    have hih_lt' : ι ((sm.loops.getD i []).headD 0) < 4 * crs'.length := by
      rw [hLenCrs']; exact (hB3 _ hh_lt).1
    exact ⟨i, hi, hON_trans _ (ι nd) r' hih_lt' h_same_hi_nd h_same_nd⟩

  have hD15 : ∀ i < sm.loops.length,
      ∃ r' ∈ cpucIntCircleReps crs' v',
        r' ∉ cpucIntCircleReps crs v ∧
        sameCircleFlat crs' v' (ι ((sm.loops.getD i []).headD 0)) r' = true :=
    fun i hi => h_closed_node_has_new_rep _ (h_head_lt i hi) (h_head_closed i hi)

  exact ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8, hD9, hD10, hD11, hD12, hD13, hD14, hD15⟩

