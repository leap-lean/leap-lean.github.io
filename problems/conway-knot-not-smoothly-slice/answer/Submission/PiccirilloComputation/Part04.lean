import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem chd_crossing_port_walk_and_smoothing : MatchingGenusSpec →
    ∀ (crs : PlanarDiagram) (cs : List Bool) (c : Crossing) (s : Bool),
      IsSubCheckerboard (crs ++ [c]) (cs ++ [s]) →
      let B := subFrontier crs
      let col := subFrontierCol crs cs
      let bNew := subFrontier (crs ++ [c])
      let col' := subFrontierCol (crs ++ [c]) (cs ++ [s])
      let allArcs := sortNatList (B ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1])
      IsSubCheckerboard crs cs →
      IsBipartiteFrontier B col →
      IsBipartiteFrontier bNew col' →
      (khDedupSortedNat allArcs).filter (fun a =>
        Nat.beq ((allArcs.filter (Nat.beq a)).length) 1) = bNew →
      ChdSmoothSpec B col c s bNew col' :=
by
  have h_part1 :
      ∀ (crs : PlanarDiagram) (cs : List Bool) (c : Crossing) (s : Bool),
        IsSubCheckerboard (crs ++ [c]) (cs ++ [s]) →
        let B := subFrontier crs
        let col := subFrontierCol crs cs
        let bNew := subFrontier (crs ++ [c])
        let col' := subFrontierCol (crs ++ [c]) (cs ++ [s])
        let allArcs := sortNatList (B ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1])
        IsSubCheckerboard crs cs →
        IsBipartiteFrontier B col →
        IsBipartiteFrontier bNew col' →
        (khDedupSortedNat allArcs).filter (fun a =>
          Nat.beq ((allArcs.filter (Nat.beq a)).length) 1) = bNew →
        let kB := B.length
        let nNodes := kB + 4
        let glues := (chdCrossingPorts B c).1
        let openPairs := (chdCrossingPorts B c).2
        let openNds := openPairs.map Prod.snd
        let ndOfLbl (lbl : ℕ) : ℕ := ((openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
        openPairs.map Prod.fst = bNew ∧
        glues.Nodup ∧
        openNds.Nodup ∧
        (∀ p ∈ glues, p.1 < p.2 ∧ p.2 < nNodes ∧
          chdNodeCol B col s p.1 ≠ chdNodeCol B col s p.2) ∧
        (∀ p ∈ openPairs, p.2 < nNodes ∧ col' p.1 = chdNodeCol B col s p.2) ∧
        (glues.flatMap (fun p => [p.1, p.2]) ++ openNds).Perm (List.range nNodes) ∧
        (∀ lbl ∈ bNew, (lbl, ndOfLbl lbl) ∈ openPairs ∧ ndOfLbl lbl < nNodes ∧
          ndOfLbl lbl ∈ openNds ∧ col' lbl = chdNodeCol B col s (ndOfLbl lbl)) ∧
        (∀ lbl₁ ∈ bNew, ∀ lbl₂ ∈ bNew, ndOfLbl lbl₁ = ndOfLbl lbl₂ → lbl₁ = lbl₂) ∧
        (∀ nd ∈ openNds, ∃ lbl ∈ bNew, ndOfLbl lbl = nd) := by
    intro crs cs c s hSub1
    dsimp only
    intro hSub0 hBip0 hBip1 hAllArcs
    set B := subFrontier crs
    set col := subFrontierCol crs cs
    set bNew := subFrontier (crs ++ [c])
    set col' := subFrontierCol (crs ++ [c]) (cs ++ [s])
    set cArcs : List ℕ := [c.1, c.2.1, c.2.2.1, c.2.2.2.1]
    set nodeLbl : List ℕ := B ++ cArcs
    set allArcs : List ℕ := sortNatList nodeLbl
    set distinctLbls : List ℕ := khDedupSortedNat allArcs
    set kB : ℕ := B.length
    set nNodes : ℕ := kB + 4
    set glues := (chdCrossingPorts B c).1
    set openPairs := (chdCrossingPorts B c).2
    set openNds := openPairs.map Prod.snd
    set ndOfLbl : ℕ → ℕ := fun lbl => ((openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0

    have h_ble_t : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
    have h_ble_f : ∀ a b : ℕ, Nat.ble a b = false ↔ b < a := by
      intro a b
      rw [Bool.eq_false_iff, Ne, h_ble_t]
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
              · have hne : x ≠ y := by
                  intro h; subst h; simp at hbeq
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
                exact ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => Or.inl h1) id⟩

    have h_subFrontier_mem : ∀ (D : PlanarDiagram) (a : ℕ),
        a ∈ subFrontier D ↔ (diagramAllArcsFlat D).count a = 1 := by
      intro D a
      unfold subFrontier
      have h_dd := h_dedup_spec (sortNatList (diagramAllArcsFlat D))
        (h_sort_sorted (diagramAllArcsFlat D))
      rw [List.mem_filter, h_dd.2, (h_sort_perm (diagramAllArcsFlat D)).mem_iff]
      constructor
      · rintro ⟨_, hbeq⟩; exact Nat.eq_of_beq_eq_true hbeq
      · intro hcnt; refine ⟨List.count_pos_iff.mp (by omega), ?_⟩; rw [hcnt]; rfl

    have h_count_arcs : ∀ (D : PlanarDiagram) (csign : List Bool),
        csign.length = D.length →
        ∀ a : ℕ, (diagramAllArcsFlat D).count a =
          (khColoredPortArcs D csign true).count a + (khColoredPortArcs D csign false).count a := by
      intro D
      induction D with
      | nil =>
          intro csign _ a
          simp [diagramAllArcsFlat, khColoredPortArcs]
      | cons cr ds ih =>
          intro csign hlen a
          cases csign with
          | nil => simp at hlen
          | cons sg ss =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
              have ih_a := ih ss hlen a
              cases sg
              · change ([cr.1, cr.2.1, cr.2.2.1, cr.2.2.2.1] ++ diagramAllArcsFlat ds).count a =
                  ([cr.2.1, cr.2.2.2.1] ++ khColoredPortArcs ds ss true).count a +
                  ([cr.1, cr.2.2.1] ++ khColoredPortArcs ds ss false).count a
                simp only [List.count_append, List.count_cons, List.count_nil]
                omega
              · change ([cr.1, cr.2.1, cr.2.2.1, cr.2.2.2.1] ++ diagramAllArcsFlat ds).count a =
                  ([cr.1, cr.2.2.1] ++ khColoredPortArcs ds ss true).count a +
                  ([cr.2.1, cr.2.2.2.1] ++ khColoredPortArcs ds ss false).count a
                simp only [List.count_append, List.count_cons, List.count_nil]
                omega

    have h_filter_beq_l : ∀ (xs : List ℕ) (a : ℕ),
        (xs.filter (Nat.beq a)).length = xs.count a := by
      intro xs a
      induction xs with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.filter_cons, List.count_cons]
          cases h1 : Nat.beq a x <;> cases h2 : (x == a)
          · simp [ih]
          · exfalso; have heq : x = a := beq_iff_eq.mp h2; subst heq; simp at h1
          · exfalso; have heq : a = x := Nat.eq_of_beq_eq_true h1; subst heq; simp at h2
          · simp [ih]

    have h_filter_beq_r : ∀ (xs : List ℕ) (a : ℕ),
        (xs.filter (fun x => Nat.beq x a)).length = xs.count a := by
      intro xs a
      induction xs with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.filter_cons, List.count_cons]
          cases h1 : Nat.beq x a <;> cases h2 : (x == a)
          · simp [ih]
          · exfalso; have heq : x = a := beq_iff_eq.mp h2; subst heq; simp at h1
          · exfalso; have heq : x = a := Nat.eq_of_beq_eq_true h1; subst heq; simp at h2
          · simp [ih]

    have h_getD_eq : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length), l.getD i 0 = l[i] := by
      intro l
      induction l with
      | nil => intro i hi; simp at hi
      | cons a as ih =>
        intro i hi
        cases i with
        | zero => rfl
        | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

    have h_getD_append : ∀ (l₁ l₂ : List ℕ) (i : ℕ),
        (l₁ ++ l₂).getD i 0 = if i < l₁.length then l₁.getD i 0 else l₂.getD (i - l₁.length) 0 := by
      intro l₁ l₂
      induction l₁ with
      | nil => intro i; simp
      | cons a as ih =>
        intro i
        cases i with
        | zero => simp
        | succ j =>
          simp only [List.cons_append, List.length_cons, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]
          exact ih j

    have h_range_map_getD : ∀ (l : List ℕ), (List.range l.length).map (fun i => l.getD i 0) = l := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
        have h0 : (x :: xs).getD 0 0 = x := rfl
        have hsucc : ((fun i => (x :: xs).getD i 0) ∘ Nat.succ) = (fun i => xs.getD i 0) := by
          funext i; rfl
        rw [h0, hsucc, ih]

    have h_range_pw : ∀ n : ℕ, List.Pairwise (· < ·) (List.range n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.pairwise_append]
        refine ⟨ih, by simp, fun a ha b hb => ?_⟩
        simp only [List.mem_range, List.mem_singleton] at ha hb
        subst hb
        exact ha

    have hB_nd : B.Nodup := hBip0.1.nodup
    have hbNew_nd : bNew.Nodup := hBip1.1.nodup
    obtain ⟨hlen0, hnd_t0, hnd_f0⟩ := hSub0
    obtain ⟨hlen1, hnd_t1_full, hnd_f1_full⟩ := hSub1

    set Lt0 := khColoredPortArcs crs cs true
    set Lf0 := khColoredPortArcs crs cs false
    set Ltc := khColoredPortArcs [c] [s] true
    set Lfc := khColoredPortArcs [c] [s] false

    have h_split_ports : ∀ colB : Bool,
        khColoredPortArcs (crs ++ [c]) (cs ++ [s]) colB =
          khColoredPortArcs crs cs colB ++ khColoredPortArcs [c] [s] colB := by
      intro colB
      unfold khColoredPortArcs
      rw [List.zip_append hlen0.symm, List.flatMap_append]

    have hnd_t_app : (Lt0 ++ Ltc).Nodup := by
      dsimp only [Lt0, Ltc]; rw [← h_split_ports true]; exact hnd_t1_full
    have hnd_f_app : (Lf0 ++ Lfc).Nodup := by
      dsimp only [Lf0, Lfc]; rw [← h_split_ports false]; exact hnd_f1_full

    have h_disj_t : ∀ x, x ∈ Lt0 → x ∈ Ltc → False :=
      fun x h1 h2 => (List.nodup_append.mp hnd_t_app).2.2 x h1 x h2 rfl
    have h_disj_f : ∀ x, x ∈ Lf0 → x ∈ Lfc → False :=
      fun x h1 h2 => (List.nodup_append.mp hnd_f_app).2.2 x h1 x h2 rfl
    have hnd_tc : Ltc.Nodup := (List.nodup_append.mp hnd_t_app).2.1
    have hnd_fc : Lfc.Nodup := (List.nodup_append.mp hnd_f_app).2.1

    have hB_mem_ports : ∀ a ∈ B,
        (col a = true → a ∈ Lt0) ∧ (col a = false → a ∈ Lf0) := by
      intro a haB
      have hcnt1 : (diagramAllArcsFlat crs).count a = 1 := (h_subFrontier_mem crs a).mp haB
      rw [h_count_arcs crs cs hlen0 a] at hcnt1
      change Lt0.count a + Lf0.count a = 1 at hcnt1
      constructor
      · intro hct
        exact List.contains_iff_mem.mp hct
      · intro hcf
        have hnot : a ∉ Lt0 := by
          intro hin
          have hct : col a = true := List.contains_iff_mem.mpr hin
          rw [hct] at hcf; cases hcf
        have hc0 : Lt0.count a = 0 := List.count_eq_zero.mpr hnot
        exact List.count_pos_iff.mp (by omega)

    set f : ℕ → ℕ := fun nd => nodeLbl.getD nd 0

    have h_nodeLbl_len : nodeLbl.length = nNodes := by
      simp [nodeLbl, cArcs, nNodes, kB]

    have h_map_f : (List.range nNodes).map f = nodeLbl := by
      dsimp only [f]
      rw [← h_nodeLbl_len]
      exact h_range_map_getD nodeLbl

    have h_f_lt : ∀ nd < kB, f nd = B.getD nd 0 ∧ f nd ∈ B ∧ chdNodeCol B col s nd = col (f nd) := by
      intro nd hnd
      have hf_eq : f nd = B.getD nd 0 := by
        dsimp only [f, nodeLbl]
        rw [h_getD_append B cArcs nd]
        simp [kB, hnd]
      have hmem : f nd ∈ B := by
        rw [hf_eq, h_getD_eq B nd hnd]
        exact List.getElem_mem hnd
      have hcol : chdNodeCol B col s nd = col (f nd) := by
        unfold chdNodeCol
        simp only [show nd < B.length from hnd, ↓reduceIte, hf_eq]
      exact ⟨hf_eq, hmem, hcol⟩

    have h_cPort_mem :
        (∀ j < 4, chdNodeCol B col s (kB + j) = true → f (kB + j) ∈ Ltc) ∧
        (∀ j < 4, chdNodeCol B col s (kB + j) = false → f (kB + j) ∈ Lfc) ∧
        (∀ x ∈ Ltc, ∃ j < 4, chdNodeCol B col s (kB + j) = true ∧ f (kB + j) = x) ∧
        (∀ j1 < 4, ∀ j2 < 4,
          f (kB + j1) = f (kB + j2) →
          chdNodeCol B col s (kB + j1) = chdNodeCol B col s (kB + j2) → j1 = j2) := by
      have hf_kB : ∀ j, f (kB + j) = cArcs.getD j 0 := by
        intro j
        dsimp only [f, nodeLbl]
        rw [h_getD_append B cArcs (kB + j)]
        have hnot : ¬ (kB + j < B.length) := by dsimp [kB]; omega
        have hsub : kB + j - B.length = j := by dsimp [kB]; omega
        simp [hnot, hsub]
      have hc_kB : ∀ j, chdNodeCol B col s (kB + j) = Bool.beq s (Nat.beq (j % 2) 0) := by
        intro j
        unfold chdNodeCol
        have hnot : ¬ (kB + j < B.length) := by dsimp [kB]; omega
        have hsub : kB + j - B.length = j := by dsimp [kB]; omega
        simp [hnot, hsub]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj hcol
        rw [hf_kB, hc_kB] at *
        rcases j with _ | _ | _ | _ | hj4
        · cases s <;> simp [cArcs, Ltc, khColoredPortArcs, Bool.beq] at hcol ⊢
        · cases s <;> simp [cArcs, Ltc, khColoredPortArcs, Bool.beq] at hcol ⊢
        · cases s <;> simp [cArcs, Ltc, khColoredPortArcs, Bool.beq] at hcol ⊢
        · cases s <;> simp [cArcs, Ltc, khColoredPortArcs, Bool.beq] at hcol ⊢
        · omega
      · intro j hj hcol
        rw [hf_kB, hc_kB] at *
        rcases j with _ | _ | _ | _ | hj4
        · cases s <;> simp [cArcs, Lfc, khColoredPortArcs, Bool.beq] at hcol ⊢
        · cases s <;> simp [cArcs, Lfc, khColoredPortArcs, Bool.beq] at hcol ⊢
        · cases s <;> simp [cArcs, Lfc, khColoredPortArcs, Bool.beq] at hcol ⊢
        · cases s <;> simp [cArcs, Lfc, khColoredPortArcs, Bool.beq] at hcol ⊢
        · omega
      · intro x hx
        cases s
        · simp only [Ltc, khColoredPortArcs, List.zip_cons_cons, List.zip_nil_right,
            List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
          change x ∈ [c.2.1, c.2.2.2.1] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · refine ⟨1, by omega, ?_, ?_⟩
            · rw [hc_kB]; rfl
            · rw [hf_kB]; rfl
          · refine ⟨3, by omega, ?_, ?_⟩
            · rw [hc_kB]; rfl
            · rw [hf_kB]; rfl
        · simp only [Ltc, khColoredPortArcs, List.zip_cons_cons, List.zip_nil_right,
            List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
          change x ∈ [c.1, c.2.2.1] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · refine ⟨0, by omega, ?_, ?_⟩
            · rw [hc_kB]; rfl
            · rw [hf_kB]; rfl
          · refine ⟨2, by omega, ?_, ?_⟩
            · rw [hc_kB]; rfl
            · rw [hf_kB]; rfl
      · intro j1 hj1 j2 hj2 hfeq hceq
        rw [hf_kB, hf_kB] at hfeq
        rw [hc_kB, hc_kB] at hceq
        cases s
        · have h_nd_t : c.2.1 ≠ c.2.2.2.1 := by
            have : [c.2.1, c.2.2.2.1].Nodup := hnd_tc
            simpa using this
          have h_nd_f : c.1 ≠ c.2.2.1 := by
            have : [c.1, c.2.2.1].Nodup := hnd_fc
            simpa using this
          rcases j1 with _ | _ | _ | _ | h1 <;> try omega
          all_goals
            rcases j2 with _ | _ | _ | _ | h2 <;> try omega
            all_goals
              simp [cArcs, Bool.beq] at hfeq hceq
              try exact absurd hfeq h_nd_f
              try exact absurd hfeq.symm h_nd_f
              try exact absurd hfeq h_nd_t
              try exact absurd hfeq.symm h_nd_t
        · have h_nd_t : c.1 ≠ c.2.2.1 := by
            have : [c.1, c.2.2.1].Nodup := hnd_tc
            simpa using this
          have h_nd_f : c.2.1 ≠ c.2.2.2.1 := by
            have : [c.2.1, c.2.2.2.1].Nodup := hnd_fc
            simpa using this
          rcases j1 with _ | _ | _ | _ | h1 <;> try omega
          all_goals
            rcases j2 with _ | _ | _ | _ | h2 <;> try omega
            all_goals
              simp [cArcs, Bool.beq] at hfeq hceq
              try exact absurd hfeq h_nd_f
              try exact absurd hfeq.symm h_nd_f
              try exact absurd hfeq h_nd_t
              try exact absurd hfeq.symm h_nd_t

    have h_col_inj : ∀ n1 < nNodes, ∀ n2 < nNodes,
        f n1 = f n2 → chdNodeCol B col s n1 = chdNodeCol B col s n2 → n1 = n2 := by
      intro n1 hn1 n2 hn2 hfeq hceq
      by_cases h1 : n1 < kB <;> by_cases h2 : n2 < kB
      · obtain ⟨hf1, _, _⟩ := h_f_lt n1 h1
        obtain ⟨hf2, _, _⟩ := h_f_lt n2 h2
        rw [hf1, hf2, h_getD_eq B n1 h1, h_getD_eq B n2 h2] at hfeq
        exact (hB_nd.getElem_inj_iff).mp hfeq
      · exfalso
        obtain ⟨_, hm1, hc1⟩ := h_f_lt n1 h1
        have hj2 : n2 - kB < 4 := by omega
        have hn2_eq : kB + (n2 - kB) = n2 := by omega
        cases hcb : chdNodeCol B col s n1
        · have hin0 : f n1 ∈ Lf0 := (hB_mem_ports (f n1) hm1).2 (hc1.symm.trans hcb)
          have hcb2 : chdNodeCol B col s (kB + (n2 - kB)) = false := by
            rw [hn2_eq, ← hceq, hcb]
          have hinc : f n1 ∈ Lfc := by
            rw [hfeq, ← hn2_eq]
            exact h_cPort_mem.2.1 (n2 - kB) hj2 hcb2
          exact h_disj_f (f n1) hin0 hinc
        · have hin0 : f n1 ∈ Lt0 := (hB_mem_ports (f n1) hm1).1 (hc1.symm.trans hcb)
          have hcb2 : chdNodeCol B col s (kB + (n2 - kB)) = true := by
            rw [hn2_eq, ← hceq, hcb]
          have hinc : f n1 ∈ Ltc := by
            rw [hfeq, ← hn2_eq]
            exact h_cPort_mem.1 (n2 - kB) hj2 hcb2
          exact h_disj_t (f n1) hin0 hinc
      · exfalso
        obtain ⟨_, hm2, hc2⟩ := h_f_lt n2 h2
        have hj1 : n1 - kB < 4 := by omega
        have hn1_eq : kB + (n1 - kB) = n1 := by omega
        cases hcb : chdNodeCol B col s n2
        · have hin0 : f n2 ∈ Lf0 := (hB_mem_ports (f n2) hm2).2 (hc2.symm.trans hcb)
          have hcb1 : chdNodeCol B col s (kB + (n1 - kB)) = false := by
            rw [hn1_eq, hceq, hcb]
          have hinc : f n2 ∈ Lfc := by
            rw [← hfeq, ← hn1_eq]
            exact h_cPort_mem.2.1 (n1 - kB) hj1 hcb1
          exact h_disj_f (f n2) hin0 hinc
        · have hin0 : f n2 ∈ Lt0 := (hB_mem_ports (f n2) hm2).1 (hc2.symm.trans hcb)
          have hcb1 : chdNodeCol B col s (kB + (n1 - kB)) = true := by
            rw [hn1_eq, hceq, hcb]
          have hinc : f n2 ∈ Ltc := by
            rw [← hfeq, ← hn1_eq]
            exact h_cPort_mem.1 (n1 - kB) hj1 hcb1
          exact h_disj_t (f n2) hin0 hinc
      · have hj1 : n1 - kB < 4 := by omega
        have hj2 : n2 - kB < 4 := by omega
        have hn1_eq : kB + (n1 - kB) = n1 := by omega
        have hn2_eq : kB + (n2 - kB) = n2 := by omega
        have hjeq := h_cPort_mem.2.2.2 (n1 - kB) hj1 (n2 - kB) hj2
          (by rw [hn1_eq, hn2_eq]; exact hfeq)
          (by rw [hn1_eq, hn2_eq]; exact hceq)
        omega

    set occs : ℕ → List ℕ := fun lbl => (List.range nNodes).filter (fun nd => Nat.beq (f nd) lbl)

    have h_occs_mem : ∀ lbl nd : ℕ, nd ∈ occs lbl ↔ nd < nNodes ∧ f nd = lbl := by
      intro lbl nd
      simp only [occs, List.mem_filter, List.mem_range, Nat.beq_eq]

    have h_occs_pw : ∀ lbl : ℕ, List.Pairwise (· < ·) (occs lbl) :=
      fun lbl => (h_range_pw nNodes).filter _

    have h_occs_len : ∀ lbl : ℕ, (occs lbl).length = (allArcs.filter (Nat.beq lbl)).length := by
      intro lbl
      have hmap : (occs lbl).map f = nodeLbl.filter (fun x => Nat.beq x lbl) := by
        change ((List.range nNodes).filter ((fun x => Nat.beq x lbl) ∘ f)).map f =
          nodeLbl.filter (fun x => Nat.beq x lbl)
        rw [← List.filter_map, h_map_f]
      have h1 : (occs lbl).length = (nodeLbl.filter (fun x => Nat.beq x lbl)).length := by
        rw [← hmap, List.length_map]
      rw [h1, h_filter_beq_r, h_filter_beq_l]
      exact ((h_sort_perm nodeLbl).count_eq lbl).symm

    have h_dd_all := h_dedup_spec allArcs (h_sort_sorted nodeLbl)
    have h_dist_pw : List.Pairwise (· < ·) distinctLbls := h_dd_all.1
    have h_dist_nd : distinctLbls.Nodup := h_dist_pw.nodup
    have h_dist_mem : ∀ a : ℕ, a ∈ distinctLbls ↔ a ∈ nodeLbl := by
      intro a
      rw [h_dd_all.2 a, (h_sort_perm nodeLbl).mem_iff]

    have h_occs_trichot : ∀ lbl ∈ distinctLbls,
        (∃ n1, occs lbl = [n1] ∧ n1 < nNodes ∧ f n1 = lbl ∧
          col' lbl = chdNodeCol B col s n1) ∨
        (∃ n1 n2, occs lbl = [n1, n2] ∧ n1 < n2 ∧ n2 < nNodes ∧
          f n1 = lbl ∧ f n2 = lbl ∧ chdNodeCol B col s n1 ≠ chdNodeCol B col s n2) := by
      intro lbl hlbl
      have hlbl_in : lbl ∈ nodeLbl := (h_dist_mem lbl).mp hlbl
      rw [← h_map_f, List.mem_map] at hlbl_in
      obtain ⟨nd0, hnd0_r, hnd0_f⟩ := hlbl_in
      have hnd0_occ : nd0 ∈ occs lbl := (h_occs_mem lbl nd0).mpr ⟨List.mem_range.mp hnd0_r, hnd0_f⟩
      have hpw := h_occs_pw lbl
      rcases hoc : occs lbl with _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, tl⟩⟩⟩
      · rw [hoc] at hnd0_occ; cases hnd0_occ
      · left
        have hn1 : n1 < nNodes ∧ f n1 = lbl := (h_occs_mem lbl n1).mp (by rw [hoc]; simp)
        have h_uniq : ∀ nd < nNodes, f nd = lbl → nd = n1 := by
          intro nd hlt hfeq
          have hin : nd ∈ occs lbl := (h_occs_mem lbl nd).mpr ⟨hlt, hfeq⟩
          rw [hoc, List.mem_singleton] at hin
          exact hin
        refine ⟨n1, rfl, hn1.1, hn1.2, ?_⟩
        have hcol'_iff : col' lbl = true ↔ lbl ∈ Lt0 ∨ lbl ∈ Ltc := by
          dsimp only [col']
          unfold subFrontierCol
          rw [List.contains_iff_mem, h_split_ports true, List.mem_append]
        by_cases hn1_lt : n1 < kB
        · obtain ⟨_, _, hc_n1⟩ := h_f_lt n1 hn1_lt
          rw [hn1.2] at hc_n1
          have h_not_ltc : lbl ∉ Ltc := by
            intro hin_ltc
            obtain ⟨j, hj, _, hfj⟩ := h_cPort_mem.2.2.1 lbl hin_ltc
            have heq := h_uniq (kB + j) (by omega) hfj
            omega
          rw [hc_n1]
          cases hcb : col lbl
          · rw [Bool.eq_false_iff, Ne, hcol'_iff]
            rintro (hin0 | hinc)
            · have hct : col lbl = true := List.contains_iff_mem.mpr hin0
              rw [hct] at hcb; cases hcb
            · exact h_not_ltc hinc
          · rw [hcol'_iff]
            exact Or.inl (List.contains_iff_mem.mp hcb)
        · have hj : n1 - kB < 4 := by omega
          have hn1_eq : kB + (n1 - kB) = n1 := by omega
          have h_not_B : lbl ∉ B := by
            intro hinB
            obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hinB
            have hfi : f i = lbl := by
              rw [(h_f_lt i hi).1, h_getD_eq B i hi, hi_eq]
            have heq := h_uniq i (by omega) hfi
            omega
          have h_cnt_ne1 : Lt0.count lbl + Lf0.count lbl ≠ 1 := by
            rw [← h_count_arcs crs cs hlen0 lbl]
            intro h1
            exact h_not_B ((h_subFrontier_mem crs lbl).mpr h1)
          have h_not_lt0 : lbl ∉ Lt0 := by
            intro hin0
            cases hcb : chdNodeCol B col s (kB + (n1 - kB))
            · have hinc : lbl ∈ Lfc := by
                rw [← hn1.2, ← hn1_eq]
                exact h_cPort_mem.2.1 (n1 - kB) hj hcb
              have hc_t0 : Lt0.count lbl = 1 := by
                rw [hnd_t0.count]; simp [hin0]
              have hc_f0_le : Lf0.count lbl ≤ 1 := by
                rw [hnd_f0.count]; split_ifs <;> omega
              have hin_f0 : lbl ∈ Lf0 := List.count_pos_iff.mp (by omega)
              exact h_disj_f lbl hin_f0 hinc
            · have hinc : lbl ∈ Ltc := by
                rw [← hn1.2, ← hn1_eq]
                exact h_cPort_mem.1 (n1 - kB) hj hcb
              exact h_disj_t lbl hin0 hinc
          cases hcb : chdNodeCol B col s n1
          · rw [Bool.eq_false_iff, Ne, hcol'_iff]
            rintro (hin0 | hinc)
            · exact h_not_lt0 hin0
            · obtain ⟨j', hj', hcj', hfj'⟩ := h_cPort_mem.2.2.1 lbl hinc
              have heq := h_uniq (kB + j') (by omega) hfj'
              rw [heq, hcb] at hcj'
              cases hcj'
          · rw [hcol'_iff]
            right
            rw [← hn1.2, ← hn1_eq]
            rw [← hn1_eq] at hcb
            exact h_cPort_mem.1 (n1 - kB) hj hcb
      · right
        rw [hoc, List.pairwise_cons, List.pairwise_cons] at hpw
        have hn12 : n1 < n2 := hpw.1 n2 List.mem_cons_self
        have hn1 : n1 < nNodes ∧ f n1 = lbl := (h_occs_mem lbl n1).mp (by rw [hoc]; simp)
        have hn2 : n2 < nNodes ∧ f n2 = lbl := (h_occs_mem lbl n2).mp (by rw [hoc]; simp)
        refine ⟨n1, n2, rfl, hn12, hn2.1, hn1.2, hn2.2, fun hceq => ?_⟩
        have heq := h_col_inj n1 hn1.1 n2 hn2.1 (hn1.2.trans hn2.2.symm) hceq
        omega
      · exfalso
        rw [hoc, List.pairwise_cons, List.pairwise_cons] at hpw
        have h12 : n1 < n2 := hpw.1 n2 List.mem_cons_self
        have h13 : n1 < n3 := hpw.1 n3 (List.mem_cons_of_mem n2 List.mem_cons_self)
        have h23 : n2 < n3 := hpw.2.1 n3 List.mem_cons_self
        have hn1 : n1 < nNodes ∧ f n1 = lbl := (h_occs_mem lbl n1).mp (by rw [hoc]; simp)
        have hn2 : n2 < nNodes ∧ f n2 = lbl := (h_occs_mem lbl n2).mp (by rw [hoc]; simp)
        have hn3 : n3 < nNodes ∧ f n3 = lbl := (h_occs_mem lbl n3).mp (by rw [hoc]; simp)
        cases hc1 : chdNodeCol B col s n1 <;>
          cases hc2 : chdNodeCol B col s n2 <;>
          cases hc3 : chdNodeCol B col s n3
        · have := h_col_inj n1 hn1.1 n2 hn2.1 (hn1.2.trans hn2.2.symm) (hc1.trans hc2.symm); omega
        · have := h_col_inj n1 hn1.1 n2 hn2.1 (hn1.2.trans hn2.2.symm) (hc1.trans hc2.symm); omega
        · have := h_col_inj n1 hn1.1 n3 hn3.1 (hn1.2.trans hn3.2.symm) (hc1.trans hc3.symm); omega
        · have := h_col_inj n2 hn2.1 n3 hn3.1 (hn2.2.trans hn3.2.symm) (hc2.trans hc3.symm); omega
        · have := h_col_inj n2 hn2.1 n3 hn3.1 (hn2.2.trans hn3.2.symm) (hc2.trans hc3.symm); omega
        · have := h_col_inj n1 hn1.1 n3 hn3.1 (hn1.2.trans hn3.2.symm) (hc1.trans hc3.symm); omega
        · have := h_col_inj n1 hn1.1 n2 hn2.1 (hn1.2.trans hn2.2.symm) (hc1.trans hc2.symm); omega
        · have := h_col_inj n1 hn1.1 n2 hn2.1 (hn1.2.trans hn2.2.symm) (hc1.trans hc2.symm); omega

    let stepPort (acc : List (ℕ × ℕ) × List (ℕ × ℕ)) (lbl : ℕ) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
      match occs lbl with
      | [n1, n2] => (acc.1 ++ [(n1, n2)], acc.2)
      | [n1] => (acc.1, acc.2 ++ [(lbl, n1)])
      | _ => (acc.1, acc.2)

    have h_ports_eq : chdCrossingPorts B c = distinctLbls.foldl stepPort ([], []) := rfl

    have h_fold_fst : ∀ ls : List ℕ,
        (ls.foldl stepPort ([], [])).2.map Prod.fst =
          ls.filter (fun lbl => Nat.beq ((allArcs.filter (Nat.beq lbl)).length) 1) := by
      intro ls
      induction ls using List.reverseRecOn with
      | nil => rfl
      | append_singleton xs lbl ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append, List.filter_cons,
            List.filter_nil]
        set prev := xs.foldl stepPort ([], [])
        change (match occs lbl with
          | [n1, n2] => (prev.1 ++ [(n1, n2)], prev.2)
          | [n1] => (prev.1, prev.2 ++ [(lbl, n1)])
          | _ => (prev.1, prev.2)).2.map Prod.fst = _
        have hlen_eq := h_occs_len lbl
        rcases hoc : occs lbl with _ | ⟨n1, _ | ⟨n2, tl⟩⟩
        · rw [hoc] at hlen_eq
          have hbeq : Nat.beq ((allArcs.filter (Nat.beq lbl)).length) 1 = false := by
            rw [← hlen_eq]; rfl
          simp [hbeq, ih]
        · rw [hoc] at hlen_eq
          have hbeq : Nat.beq ((allArcs.filter (Nat.beq lbl)).length) 1 = true := by
            rw [← hlen_eq]; rfl
          simp [hbeq, ih]
        · rw [hoc] at hlen_eq
          have hbeq : Nat.beq ((allArcs.filter (Nat.beq lbl)).length) 1 = false := by
            rw [← hlen_eq]; simp [Nat.beq]
          rcases tl with _ | ⟨n3, tl'⟩ <;> simp [hbeq, ih]

    have hA1 : openPairs.map Prod.fst = bNew := by
      dsimp only [openPairs]
      rw [h_ports_eq, h_fold_fst distinctLbls]
      exact hAllArcs

    have h_fold_inv : ∀ ls : List ℕ,
        ls.Nodup → (∀ lbl ∈ ls, lbl ∈ distinctLbls) →
        let res := ls.foldl stepPort ([], [])
        let gs := res.1
        let ops := res.2
        (gs.flatMap (fun p => [p.1, p.2]) ++ ops.map Prod.snd).Nodup ∧
        (∀ x : ℕ, x ∈ gs.flatMap (fun p => [p.1, p.2]) ++ ops.map Prod.snd ↔
          x < nNodes ∧ f x ∈ ls) ∧
        (∀ p ∈ gs, p.1 < p.2 ∧ p.2 < nNodes ∧
          chdNodeCol B col s p.1 ≠ chdNodeCol B col s p.2) ∧
        (∀ p ∈ ops, p.2 < nNodes ∧ f p.2 = p.1 ∧ col' p.1 = chdNodeCol B col s p.2) ∧
        gs.Nodup := by
      intro ls
      induction ls using List.reverseRecOn with
      | nil =>
        intro _ _
        simp
      | append_singleton xs lbl ih =>
        intro hnd_ls hsub_ls
        rw [List.nodup_append] at hnd_ls
        have hnd_xs : xs.Nodup := hnd_ls.1
        have hlbl_notin : lbl ∉ xs := fun hx => hnd_ls.2.2 lbl hx lbl (List.mem_singleton_self lbl) rfl
        have hsub_xs : ∀ a ∈ xs, a ∈ distinctLbls :=
          fun a ha => hsub_ls a (List.mem_append_left _ ha)
        have hlbl_dist : lbl ∈ distinctLbls :=
          hsub_ls lbl (List.mem_append_right _ (List.mem_singleton_self lbl))
        obtain ⟨ih_nd, ih_mem, ih_gs, ih_ops, ih_gs_nd⟩ := ih hnd_xs hsub_xs
        set gs := (xs.foldl stepPort ([], [])).1
        set ops := (xs.foldl stepPort ([], [])).2
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [stepPort]
        rcases h_occs_trichot lbl hlbl_dist with
          ⟨n1, hoc, hn1_lt, hfn1, hcol1⟩ | ⟨n1, n2, hoc, hn12, hn2_lt, hfn1, hfn2, hcol12⟩
        · rw [hoc]
          dsimp only
          have hn1_notin : n1 ∉ gs.flatMap (fun p => [p.1, p.2]) ++ ops.map Prod.snd := by
            intro hin
            exact hlbl_notin (hfn1 ▸ (ih_mem n1).mp hin |>.2)
          refine ⟨?_, ?_, ih_gs, ?_, ih_gs_nd⟩
          · rw [List.map_append, List.map_singleton, ← List.append_assoc, List.nodup_append]
            refine ⟨ih_nd, List.nodup_singleton n1, fun x hx y hy hxy => ?_⟩
            rw [List.mem_singleton] at hy
            subst hy; subst hxy
            exact hn1_notin hx
          · intro x
            rw [List.map_append, List.map_singleton, ← List.append_assoc, List.mem_append,
                List.mem_singleton, ih_mem x, List.mem_append, List.mem_singleton]
            constructor
            · rintro (⟨hx_lt, hfx⟩ | rfl)
              · exact ⟨hx_lt, Or.inl hfx⟩
              · exact ⟨hn1_lt, Or.inr hfn1⟩
            · rintro ⟨hx_lt, hfx | hfx⟩
              · exact Or.inl ⟨hx_lt, hfx⟩
              · right
                have hin_occ : x ∈ occs lbl := (h_occs_mem lbl x).mpr ⟨hx_lt, hfx⟩
                rw [hoc, List.mem_singleton] at hin_occ
                exact hin_occ
          · intro p hp
            rw [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact ih_ops p hp
            · exact ⟨hn1_lt, hfn1, hcol1⟩
        · rw [hoc]
          dsimp only
          have hn1_lt : n1 < nNodes := by omega
          have hn1_notin : n1 ∉ gs.flatMap (fun p => [p.1, p.2]) ++ ops.map Prod.snd := by
            intro hin
            exact hlbl_notin (hfn1 ▸ (ih_mem n1).mp hin |>.2)
          have hn2_notin : n2 ∉ gs.flatMap (fun p => [p.1, p.2]) ++ ops.map Prod.snd := by
            intro hin
            exact hlbl_notin (hfn2 ▸ (ih_mem n2).mp hin |>.2)
          have h_perm_cov :
              ((gs ++ [(n1, n2)]).flatMap (fun p => [p.1, p.2]) ++ ops.map Prod.snd).Perm
                ((gs.flatMap (fun p => [p.1, p.2]) ++ ops.map Prod.snd) ++ [n1, n2]) := by
            rw [List.flatMap_append, List.flatMap_singleton, List.perm_iff_count]
            intro z
            simp only [List.count_append, List.count_cons, List.count_nil]
            omega
          refine ⟨?_, ?_, ?_, ih_ops, ?_⟩
          · rw [h_perm_cov.nodup_iff, List.nodup_append]
            have h12_nd : [n1, n2].Nodup := by simp [Nat.ne_of_lt hn12]
            refine ⟨ih_nd, h12_nd, fun x hx y hy hxy => ?_⟩
            subst hxy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact hn1_notin hx
            · exact hn2_notin hx
          · intro x
            rw [h_perm_cov.mem_iff, List.mem_append, ih_mem x, List.mem_cons, List.mem_singleton,
                List.mem_append, List.mem_singleton]
            constructor
            · rintro (⟨hx_lt, hfx⟩ | rfl | rfl)
              · exact ⟨hx_lt, Or.inl hfx⟩
              · exact ⟨hn1_lt, Or.inr hfn1⟩
              · exact ⟨hn2_lt, Or.inr hfn2⟩
            · rintro ⟨hx_lt, hfx | hfx⟩
              · exact Or.inl ⟨hx_lt, hfx⟩
              · right
                have hin_occ : x ∈ occs lbl := (h_occs_mem lbl x).mpr ⟨hx_lt, hfx⟩
                rw [hoc, List.mem_cons, List.mem_singleton] at hin_occ
                exact hin_occ
          · intro p hp
            rw [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact ih_gs p hp
            · exact ⟨hn12, hn2_lt, hcol12⟩
          · rw [List.nodup_append]
            refine ⟨ih_gs_nd, List.nodup_singleton _, fun p hp q hq hpq => ?_⟩
            rw [List.mem_singleton] at hq
            subst hq; subst hpq
            apply hn1_notin
            rw [List.mem_append]
            left
            rw [List.mem_flatMap]
            exact ⟨(n1, n2), hp, by simp⟩

    obtain ⟨hCov_nd, hCov_mem, hA4, hOps_spec, hA2⟩ := h_fold_inv distinctLbls h_dist_nd (fun _ h => h)
    rw [← h_ports_eq] at hCov_nd hCov_mem hA4 hOps_spec hA2

    have hA3 : openNds.Nodup := (List.nodup_append.mp hCov_nd).2.1
    have hA5 : ∀ p ∈ openPairs, p.2 < nNodes ∧ col' p.1 = chdNodeCol B col s p.2 :=
      fun p hp => ⟨(hOps_spec p hp).1, (hOps_spec p hp).2.2⟩
    have hA6 : (glues.flatMap (fun p => [p.1, p.2]) ++ openNds).Perm (List.range nNodes) := by
      rw [List.perm_ext_iff_of_nodup hCov_nd List.nodup_range]
      intro x
      rw [hCov_mem x, List.mem_range]
      constructor
      · exact fun h => h.1
      · intro hx
        refine ⟨hx, (h_dist_mem (f x)).mpr ?_⟩
        rw [← h_map_f]
        exact List.mem_map_of_mem (List.mem_range.mpr hx)

    have h_find_key : ∀ {α : Type} (ps : List α) (key : α → ℕ),
        (ps.map key).Nodup → ∀ p ∈ ps, ps.find? (fun q => Nat.beq (key q) (key p)) = some p := by
      intro α ps key
      induction ps with
      | nil => intro _ p hp; cases hp
      | cons hd tl ih =>
        intro hnd p hp
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hp with rfl | htl
        · simp [List.find?]
        · have hne : key hd ≠ key p := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htl)
          have hbeq : Nat.beq (key hd) (key p) = false := by
            cases hb : Nat.beq (key hd) (key p)
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hb) hne
          simp only [List.find?_cons, hbeq]
          exact ih hnd.2 p htl

    have h_fst_nd : (openPairs.map Prod.fst).Nodup := hA1.symm ▸ hbNew_nd

    have hA7 : ∀ lbl ∈ bNew, (lbl, ndOfLbl lbl) ∈ openPairs ∧ ndOfLbl lbl < nNodes ∧
        ndOfLbl lbl ∈ openNds ∧ col' lbl = chdNodeCol B col s (ndOfLbl lbl) := by
      intro lbl hlbl
      rw [← hA1, List.mem_map] at hlbl
      obtain ⟨⟨lbl0, nd⟩, hp_in, hp_fst⟩ := hlbl
      dsimp only at hp_fst
      subst lbl0
      have hfind := h_find_key openPairs Prod.fst h_fst_nd (lbl, nd) hp_in
      have hnd_eq : ndOfLbl lbl = nd := by
        dsimp only [ndOfLbl]
        rw [hfind]
        rfl
      rw [hnd_eq]
      obtain ⟨hnd_lt, _, hcol⟩ := hOps_spec (lbl, nd) hp_in
      exact ⟨hp_in, hnd_lt, List.mem_map_of_mem hp_in, hcol⟩

    have hA8 : ∀ lbl₁ ∈ bNew, ∀ lbl₂ ∈ bNew, ndOfLbl lbl₁ = ndOfLbl lbl₂ → lbl₁ = lbl₂ := by
      intro lbl₁ h₁ lbl₂ h₂ heq
      have hp1 := (hA7 lbl₁ h₁).1
      have hp2 := (hA7 lbl₂ h₂).1
      rw [heq] at hp1
      have hf1 := h_find_key openPairs Prod.snd hA3 (lbl₁, ndOfLbl lbl₂) hp1
      have hf2 := h_find_key openPairs Prod.snd hA3 (lbl₂, ndOfLbl lbl₂) hp2
      dsimp only at hf1 hf2
      rw [hf1] at hf2
      injection hf2 with hpair
      exact (Prod.mk.inj hpair).1

    have hA9 : ∀ nd ∈ openNds, ∃ lbl ∈ bNew, ndOfLbl lbl = nd := by
      intro nd hnd
      rw [List.mem_map] at hnd
      obtain ⟨⟨lbl, nd0⟩, hp_in, hp_snd⟩ := hnd
      dsimp only at hp_snd
      subst nd0
      have hlbl : lbl ∈ bNew := by
        rw [← hA1]
        exact List.mem_map_of_mem (f := Prod.fst) hp_in
      have hfind := h_find_key openPairs Prod.fst h_fst_nd (lbl, nd) hp_in
      refine ⟨lbl, hlbl, ?_⟩
      dsimp only [ndOfLbl]
      rw [hfind]
      rfl

    exact ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9⟩

  have h_part23 :
      ∀ (hMG : MatchingGenusSpec)
        (B : List ℕ) (col : ℕ → Bool) (c : Crossing) (s : Bool)
        (bNew : List ℕ) (col' : ℕ → Bool),
        IsBipartiteFrontier B col →
        IsBipartiteFrontier bNew col' →
        (chdCrossingPorts B c).2.map Prod.fst = bNew →
        (chdCrossingPorts B c).1.Nodup →
        ((chdCrossingPorts B c).2.map Prod.snd).Nodup →
        (∀ p ∈ (chdCrossingPorts B c).1, p.1 < p.2 ∧ p.2 < B.length + 4 ∧
          chdNodeCol B col s p.1 ≠ chdNodeCol B col s p.2) →
        (∀ p ∈ (chdCrossingPorts B c).2, p.2 < B.length + 4 ∧
          col' p.1 = chdNodeCol B col s p.2) →
        ((chdCrossingPorts B c).1.flatMap (fun p => [p.1, p.2]) ++
          (chdCrossingPorts B c).2.map Prod.snd).Perm (List.range (B.length + 4)) →
        (∀ lbl ∈ bNew,
          let openPairs := (chdCrossingPorts B c).2
          let openNds := openPairs.map Prod.snd
          let ndOfLbl (l : ℕ) : ℕ := ((openPairs.find? (fun p => Nat.beq p.1 l)).map Prod.snd).getD 0
          (lbl, ndOfLbl lbl) ∈ openPairs ∧ ndOfLbl lbl < B.length + 4 ∧
          ndOfLbl lbl ∈ openNds ∧ col' lbl = chdNodeCol B col s (ndOfLbl lbl)) →
        (∀ lbl₁ ∈ bNew, ∀ lbl₂ ∈ bNew,
          let openPairs := (chdCrossingPorts B c).2
          let ndOfLbl (l : ℕ) : ℕ := ((openPairs.find? (fun p => Nat.beq p.1 l)).map Prod.snd).getD 0
          ndOfLbl lbl₁ = ndOfLbl lbl₂ → lbl₁ = lbl₂) →
        (∀ nd ∈ (chdCrossingPorts B c).2.map Prod.snd, ∃ lbl ∈ bNew,
          ((chdCrossingPorts B c).2.find? (fun p => Nat.beq p.1 lbl) |>.map Prod.snd |>.getD 0) = nd) →
        let kB := B.length
        let nNodes := kB + 4
        let glues := (chdCrossingPorts B c).1
        let openPairs := (chdCrossingPorts B c).2
        let openNds := openPairs.map Prod.snd
        let ndOfLbl (lbl : ℕ) : ℕ := ((openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
        ∀ (M : KhMatching) (res : Bool), IsBipartiteMatching B col M →
          let sm := khSmoothCrossing B M c res
          let μ := chdMatchAdj B M res
          let τ := chdClosePartner B c sm
          let step := fun nd => τ (μ nd)
          let R_sm (u v : Fin nNodes) : Prop :=
            μ u.val = v.val ∨ (u.val, v.val) ∈ glues ∨ (v.val, u.val) ∈ glues
          sm.bNew = bNew ∧
          sm.glues = glues ∧
          sm.openPairs = openPairs ∧
          IsBipartiteMatching bNew col' sm.mNew ∧
          (∀ nd < nNodes, μ nd < nNodes ∧ μ (μ nd) = nd ∧ μ nd ≠ nd ∧
            chdNodeCol B col s (μ nd) = !chdNodeCol B col s nd) ∧
          (∀ nd < kB, μ nd < kB ∧ B.getD (μ nd) 0 = khPartner M (B.getD nd 0)) ∧
          (∀ j < 4, μ (kB + j) = kB +
            (if res then match j with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
             else match j with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2)) ∧
          (∀ nd < nNodes, τ nd < nNodes ∧ τ (τ nd) = nd ∧ τ nd ≠ nd ∧
            chdNodeCol B col s (τ nd) = !chdNodeCol B col s nd) ∧
          (∀ i < sm.loops.length,
            sm.loops.getD i [] ≠ [] ∧
            List.Pairwise (· < ·) (sm.loops.getD i []) ∧
            (∀ x ∈ sm.loops.getD i [], x < nNodes ∧ x ∉ openNds) ∧
            (∃ x ∈ sm.loops.getD i [], chdNodeCol B col s x = true)) ∧
          (∀ i < sm.loops.length, ∀ j < sm.loops.length, ∀ x,
            x ∈ sm.loops.getD i [] → x ∈ sm.loops.getD j [] → i = j) ∧
          (∀ i < sm.loops.length, ∀ u : Fin nNodes, u.val ∈ sm.loops.getD i [] →
            ∀ v : Fin nNodes, (v.val ∈ sm.loops.getD i [] ↔ Relation.EqvGen R_sm u v)) ∧
          (∀ u : Fin nNodes,
            (∃ i < sm.loops.length, u.val ∈ sm.loops.getD i []) ↔
              ¬ (∃ lbl ∈ bNew, ∃ h : ndOfLbl lbl < nNodes, Relation.EqvGen R_sm u ⟨ndOfLbl lbl, h⟩)) ∧
          (∀ lbl ∈ bNew, ∀ lbl' ∈ bNew, ∀ (h₁ : ndOfLbl lbl < nNodes) (h₂ : ndOfLbl lbl' < nNodes),
            Relation.EqvGen R_sm ⟨ndOfLbl lbl, h₁⟩ ⟨ndOfLbl lbl', h₂⟩ ↔
              lbl' = lbl ∨ lbl' = khPartner sm.mNew lbl) ∧
          (∀ i < sm.loops.length, ∀ u < nNodes, ∀ v < nNodes,
            chdNodeCol B col s u = true → chdNodeCol B col s v = true →
            u ∈ sm.loops.getD i [] →
            ((∃ t : ℕ, (step^[t]) u = v) ↔ v ∈ sm.loops.getD i [])) ∧
          (∀ lbl ∈ bNew, col' lbl = true →
            ∃ L : ℕ,
              (∀ t ≤ L, μ ((step^[t]) (ndOfLbl lbl)) ∈ openNds ↔ t = L) ∧
              μ ((step^[L]) (ndOfLbl lbl)) = ndOfLbl (khPartner sm.mNew lbl) ∧
              (step^[L + 1]) (ndOfLbl lbl) = ndOfLbl lbl ∧
              (∀ (h₀ : ndOfLbl lbl < nNodes) (v : Fin nNodes),
                chdNodeCol B col s v.val = true →
                (Relation.EqvGen R_sm ⟨ndOfLbl lbl, h₀⟩ v ↔ ∃ t ≤ L, (step^[t]) (ndOfLbl lbl) = v.val))) := by
    intro hMG B col c s bNew col' hBip0 hBip1 hA1 _hA2 hA3 hA4 hA5 hA6 hA7 hA8 hA9
    dsimp only
    set kB : ℕ := B.length
    set nNodes : ℕ := kB + 4
    set glues := (chdCrossingPorts B c).1
    set openPairs := (chdCrossingPorts B c).2
    set openNds := openPairs.map Prod.snd
    set ndOfLbl : ℕ → ℕ := fun lbl => ((openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0

    have h_ble_t : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
    have h_ble_f : ∀ a b : ℕ, Nat.ble a b = false ↔ b < a := by
      intro a b; rw [Bool.eq_false_iff, Ne, h_ble_t]; omega
    have h_blt_t : ∀ a b : ℕ, Nat.blt a b = true ↔ a < b := fun _ _ => of_eq Nat.blt_eq
    have h_blt_f : ∀ a b : ℕ, Nat.blt a b = false ↔ b ≤ a := by
      intro a b; rw [Bool.eq_false_iff, Ne, h_blt_t]; omega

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

    have h_le_nodup_lt : ∀ (ys : List ℕ),
        List.Pairwise (· ≤ ·) ys → ys.Nodup → List.Pairwise (· < ·) ys := by
      intro ys hle hnd
      induction ys with
      | nil => simp
      | cons y ys ih =>
        rw [List.pairwise_cons] at hle ⊢
        rw [List.nodup_cons] at hnd
        refine ⟨fun z hz => ?_, ih hle.2 hnd.2⟩
        have h1 : y ≤ z := hle.1 z hz
        have h2 : y ≠ z := fun heq => hnd.1 (heq ▸ hz)
        omega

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

    have h_getD_eq : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length), l.getD i 0 = l[i] := by
      intro l
      induction l with
      | nil => intro i hi; simp at hi
      | cons a as ih =>
        intro i hi
        cases i with
        | zero => rfl
        | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

    have h_range_map_getD : ∀ (l : List ℕ), (List.range l.length).map (fun i => l.getD i 0) = l := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
        have h0 : (x :: xs).getD 0 0 = x := rfl
        have hsucc : ((fun i => (x :: xs).getD i 0) ∘ Nat.succ) = (fun i => xs.getD i 0) := by
          funext i; rfl
        rw [h0, hsucc, ih]

    have h_find_key : ∀ {α : Type} (ps : List α) (key : α → ℕ),
        (ps.map key).Nodup → ∀ p ∈ ps, ps.find? (fun q => Nat.beq (key q) (key p)) = some p := by
      intro α ps key
      induction ps with
      | nil => intro _ p hp; cases hp
      | cons hd tl ih =>
        intro hnd p hp
        rw [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hp with rfl | htl
        · simp [List.find?]
        · have hne : key hd ≠ key p := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htl)
          have hbeq : Nat.beq (key hd) (key p) = false := by
            cases hb : Nat.beq (key hd) (key p)
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hb) hne
          simp only [List.find?_cons, hbeq]
          exact ih hnd.2 p htl

    have h_khNatMem : ∀ (x : ℕ) (xs : List ℕ), khNatMem x xs = true ↔ x ∈ xs := by
      intro x xs
      induction xs with
      | nil => simp [khNatMem]
      | cons y ys ih =>
        unfold khNatMem
        cases hxy : Nat.beq x y
        · have hne : x ≠ y := fun h => by subst h; simp at hxy
          simp [ih, hne]
        · have heq : x = y := Nat.eq_of_beq_eq_true hxy
          subst heq
          simp

    let lexLe (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)
    have h_lex_test : ∀ p q : ℕ × ℕ,
        (if Nat.beq p.1 q.1 then Nat.ble p.2 q.2 else Nat.ble p.1 q.1) = true ↔ lexLe p q := by
      rintro ⟨p1, p2⟩ ⟨q1, q2⟩
      by_cases h1 : p1 = q1
      · subst h1
        simp [lexLe, h_ble_t]
      · have hbeq : Nat.beq p1 q1 = false := by
          cases hb : Nat.beq p1 q1
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) h1
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, h_ble_t, lexLe, h1, false_and, or_false]
        omega

    have h_insPair_perm : ∀ (p : ℕ × ℕ) (qs : List (ℕ × ℕ)),
        (khInsertPairNat p qs).Perm (p :: qs) := by
      intro p qs
      induction qs with
      | nil => exact List.Perm.refl _
      | cons q qs ih =>
        unfold khInsertPairNat
        dsimp only
        cases (if Nat.beq p.1 q.1 then Nat.ble p.2 q.2 else Nat.ble p.1 q.1)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (ih.cons q).trans (List.Perm.swap p q qs)
        · simp only [↓reduceIte]
          exact List.Perm.refl _

    have h_sortPairs_perm : ∀ ps : List (ℕ × ℕ), (khSortPairsNat ps).Perm ps := by
      intro ps
      induction ps with
      | nil => exact List.Perm.refl _
      | cons p ps ih =>
        unfold khSortPairsNat
        exact (h_insPair_perm p (khSortPairsNat ps)).trans (ih.cons p)

    have h_insPair_sorted : ∀ (p : ℕ × ℕ) (qs : List (ℕ × ℕ)),
        List.Pairwise lexLe qs → List.Pairwise lexLe (khInsertPairNat p qs) := by
      intro p qs hpw
      induction qs with
      | nil => simp [khInsertPairNat]
      | cons q qs ih =>
        rw [List.pairwise_cons] at hpw
        unfold khInsertPairNat
        dsimp only
        cases htest : (if Nat.beq p.1 q.1 then Nat.ble p.2 q.2 else Nat.ble p.1 q.1)
        · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
          have hqp : lexLe q p := by
            have hnot : ¬ lexLe p q := fun h => by rw [(h_lex_test p q).mpr h] at htest; cases htest
            dsimp only [lexLe] at hnot ⊢
            omega
          refine ⟨fun r hr => ?_, ih hpw.2⟩
          rcases List.mem_cons.mp ((h_insPair_perm p qs).subset hr) with rfl | hrq
          · exact hqp
          · exact hpw.1 r hrq
        · simp only [↓reduceIte]
          rw [List.pairwise_cons]
          have hpq : lexLe p q := (h_lex_test p q).mp htest
          refine ⟨fun r hr => ?_, List.pairwise_cons.mpr hpw⟩
          rcases List.mem_cons.mp hr with rfl | hrq
          · exact hpq
          · have hqr := hpw.1 r hrq
            dsimp only [lexLe] at hpq hqr ⊢
            omega

    have h_sortPairs_sorted : ∀ ps : List (ℕ × ℕ), List.Pairwise lexLe (khSortPairsNat ps) := by
      intro ps
      induction ps with
      | nil => simp [khSortPairsNat]
      | cons p ps ih => exact h_insPair_sorted p (khSortPairsNat ps) ih

    have h_sortPairs_of_sorted : ∀ qs : List (ℕ × ℕ),
        List.Pairwise lexLe qs → khSortPairsNat qs = qs := by
      intro qs hpw
      induction qs with
      | nil => rfl
      | cons p rest ih =>
        rw [List.pairwise_cons] at hpw
        unfold khSortPairsNat
        rw [ih hpw.2]
        cases rest with
        | nil => rfl
        | cons q tl =>
          have hpq : lexLe p q := hpw.1 q List.mem_cons_self
          have htest : (if Nat.beq p.1 q.1 then Nat.ble p.2 q.2 else Nat.ble p.1 q.1) = true :=
            (h_lex_test p q).mpr hpq
          unfold khInsertPairNat
          dsimp only
          rw [htest]
          rfl

    have h_sortPairs_idem : ∀ ps : List (ℕ × ℕ),
        khSortPairsNat (khSortPairsNat ps) = khSortPairsNat ps :=
      fun ps => h_sortPairs_of_sorted (khSortPairsNat ps) (h_sortPairs_sorted ps)

    have h_perm_flatMap2 : ∀ {ps qs : List (ℕ × ℕ)},
        ps.Perm qs → (ps.flatMap (fun p => [p.1, p.2])).Perm (qs.flatMap (fun p => [p.1, p.2])) := by
      intro ps qs hp
      induction hp with
      | nil => exact List.Perm.refl _
      | cons p _ ih => exact ih.append_left [p.1, p.2]
      | swap p q l =>
        simp only [List.flatMap_cons]
        rw [List.perm_iff_count]
        intro x
        simp only [List.count_cons, List.count_append, List.count_nil]
        omega
      | trans _ _ ih1 ih2 => exact ih1.trans ih2

    have hB_nd : B.Nodup := hBip0.1.nodup
    have hbNew_nd : bNew.Nodup := hBip1.1.nodup
    have h_fst_nd : (openPairs.map Prod.fst).Nodup := hA1.symm ▸ hbNew_nd
    have h_op_nd : openPairs.Nodup := List.Nodup.of_map Prod.fst h_fst_nd

    have h_op_spec : ∀ p ∈ openPairs,
        p.1 ∈ bNew ∧ p.2 = ndOfLbl p.1 ∧
        openPairs.find? (fun q => Nat.beq q.1 p.1) = some p ∧
        openPairs.find? (fun q => Nat.beq q.2 p.2) = some p := by
      intro ⟨lbl, nd⟩ hp
      have hlbl : lbl ∈ bNew := by
        rw [← hA1]
        exact List.mem_map_of_mem (f := Prod.fst) hp
      have hf1 := h_find_key openPairs Prod.fst h_fst_nd (lbl, nd) hp
      have hf2 := h_find_key openPairs Prod.snd hA3 (lbl, nd) hp
      dsimp only at hf1 hf2 ⊢
      refine ⟨hlbl, ?_, hf1, hf2⟩
      dsimp only [ndOfLbl]
      rw [hf1]
      rfl

    let glueAdj (nd : ℕ) : Option ℕ :=
      match glues.find? (fun p => Nat.beq p.1 nd || Nat.beq p.2 nd) with
      | some (n1, n2) => some (if Nat.beq n1 nd then n2 else n1)
      | none => none
    let γ (nd : ℕ) : ℕ := (glueAdj nd).getD nd

    have h_cov_nd : (glues.flatMap (fun p => [p.1, p.2]) ++ openNds).Nodup :=
      hA6.nodup_iff.mpr List.nodup_range
    have h_flatG_nd : (glues.flatMap (fun p => [p.1, p.2])).Nodup :=
      (List.nodup_append.mp h_cov_nd).1
    have h_flatG_disj : ∀ x, x ∈ glues.flatMap (fun p => [p.1, p.2]) → x ∉ openNds :=
      fun x hx hox => (List.nodup_append.mp h_cov_nd).2.2 x hx x hox rfl

    have h_find_glue_mem : ∀ (gs : List (ℕ × ℕ)),
        (gs.flatMap (fun p => [p.1, p.2])).Nodup →
        ∀ p ∈ gs, ∀ x : ℕ, (x = p.1 ∨ x = p.2) →
          gs.find? (fun q => Nat.beq q.1 x || Nat.beq q.2 x) = some p := by
      intro gs
      induction gs with
      | nil => intro _ p hp; cases hp
      | cons hd tl ih =>
        intro hnd p hp x hx
        simp only [List.flatMap_cons, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons] at hnd
        rcases List.mem_cons.mp hp with rfl | htl
        · have hpred : (Nat.beq p.1 x || Nat.beq p.2 x) = true := by
            rcases hx with rfl | rfl <;> simp
          simp [hpred]
        · have hx_tl : x ∈ tl.flatMap (fun q => [q.1, q.2]) := by
            rw [List.mem_flatMap]
            exact ⟨p, htl, by rcases hx with rfl | rfl <;> simp⟩
          have hne1 : hd.1 ≠ x := fun h => hnd.1 (Or.inr (h ▸ hx_tl))
          have hne2 : hd.2 ≠ x := fun h => hnd.2.1 (h ▸ hx_tl)
          have hpred : (Nat.beq hd.1 x || Nat.beq hd.2 x) = false := by
            cases hb1 : Nat.beq hd.1 x <;> cases hb2 : Nat.beq hd.2 x
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hb2) hne2
            · exact absurd (Nat.eq_of_beq_eq_true hb1) hne1
            · exact absurd (Nat.eq_of_beq_eq_true hb1) hne1
          simp only [List.find?_cons, hpred]
          exact ih hnd.2.2 p htl x hx

    have h_glue_none : ∀ nd : ℕ, (nd ∈ openNds ∨ nNodes ≤ nd) →
        glues.find? (fun p => Nat.beq p.1 nd || Nat.beq p.2 nd) = none := by
      intro nd hcond
      rw [List.find?_eq_none]
      intro p hp hpred
      simp only [Bool.or_eq_true, Nat.beq_eq] at hpred
      have hnd_in_flat : nd ∈ glues.flatMap (fun q => [q.1, q.2]) := by
        rw [List.mem_flatMap]
        exact ⟨p, hp, by rcases hpred with rfl | rfl <;> simp⟩
      rcases hcond with hop | hge
      · exact h_flatG_disj nd hnd_in_flat hop
      · obtain ⟨hp12, hp2_lt, _⟩ := hA4 p hp
        rcases hpred with rfl | rfl <;> omega

    have h_glue_edge : ∀ a b : ℕ,
        ((a, b) ∈ glues ∨ (b, a) ∈ glues) →
        a < nNodes ∧ b < nNodes ∧ a ∉ openNds ∧ b ∉ openNds ∧
        glueAdj a = some b ∧ γ a = b ∧ chdNodeCol B col s b = !chdNodeCol B col s a := by
      intro a b hab
      rcases hab with hab | hba
      · obtain ⟨hlt, hb_lt, hcol_ne⟩ := hA4 (a, b) hab
        have ha_lt : a < nNodes := by omega
        have ha_fl : a ∈ glues.flatMap (fun q => [q.1, q.2]) := by
          rw [List.mem_flatMap]; exact ⟨(a, b), hab, by simp⟩
        have hb_fl : b ∈ glues.flatMap (fun q => [q.1, q.2]) := by
          rw [List.mem_flatMap]; exact ⟨(a, b), hab, by simp⟩
        have hf_a := h_find_glue_mem glues h_flatG_nd (a, b) hab a (Or.inl rfl)
        have hga : glueAdj a = some b := by
          dsimp only [glueAdj]; rw [hf_a]; simp
        have hcol_flip : chdNodeCol B col s b = !chdNodeCol B col s a := by
          cases hc1 : chdNodeCol B col s a <;> cases hc2 : chdNodeCol B col s b
          · exact absurd (hc1.trans hc2.symm) hcol_ne
          · rfl
          · rfl
          · exact absurd (hc1.trans hc2.symm) hcol_ne
        exact ⟨ha_lt, hb_lt, h_flatG_disj a ha_fl, h_flatG_disj b hb_fl, hga,
          by dsimp [γ]; rw [hga]; rfl, hcol_flip⟩
      · obtain ⟨hlt, ha_lt, hcol_ne⟩ := hA4 (b, a) hba
        have hb_lt : b < nNodes := by omega
        have ha_fl : a ∈ glues.flatMap (fun q => [q.1, q.2]) := by
          rw [List.mem_flatMap]; exact ⟨(b, a), hba, by simp⟩
        have hb_fl : b ∈ glues.flatMap (fun q => [q.1, q.2]) := by
          rw [List.mem_flatMap]; exact ⟨(b, a), hba, by simp⟩
        have hf_a := h_find_glue_mem glues h_flatG_nd (b, a) hba a (Or.inr rfl)
        have hne_ba : Nat.beq b a = false := by
          cases hb : Nat.beq b a
          · rfl
          · have := Nat.eq_of_beq_eq_true hb; omega
        have hga : glueAdj a = some b := by
          dsimp only [glueAdj]; rw [hf_a]; dsimp only; rw [hne_ba]; rfl
        have hcol_flip : chdNodeCol B col s b = !chdNodeCol B col s a := by
          cases hc1 : chdNodeCol B col s a <;> cases hc2 : chdNodeCol B col s b
          · exact absurd (hc2.trans hc1.symm) hcol_ne
          · rfl
          · rfl
          · exact absurd (hc2.trans hc1.symm) hcol_ne
        exact ⟨ha_lt, hb_lt, h_flatG_disj a ha_fl, h_flatG_disj b hb_fl, hga,
          by dsimp [γ]; rw [hga]; rfl, hcol_flip⟩

    have h_gamma_closed : ∀ nd < nNodes, nd ∉ openNds →
        glueAdj nd = some (γ nd) ∧
        γ nd < nNodes ∧
        γ nd ∉ openNds ∧
        ((nd, γ nd) ∈ glues ∨ (γ nd, nd) ∈ glues) ∧
        γ (γ nd) = nd ∧
        γ nd ≠ nd ∧
        chdNodeCol B col s (γ nd) = !chdNodeCol B col s nd := by
      intro nd hnd_lt hnd_nop
      have hmem_cov : nd ∈ glues.flatMap (fun p => [p.1, p.2]) ++ openNds :=
        hA6.mem_iff.mpr (List.mem_range.mpr hnd_lt)
      have hmem_fl : nd ∈ glues.flatMap (fun p => [p.1, p.2]) := by
        rcases List.mem_append.mp hmem_cov with hfl | hop
        · exact hfl
        · exact absurd hop hnd_nop
      rw [List.mem_flatMap] at hmem_fl
      obtain ⟨⟨n1, n2⟩, hp_in, hp_mem⟩ := hmem_fl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
      obtain ⟨hn12, _, _⟩ := hA4 (n1, n2) hp_in
      rcases hp_mem with hnd1 | hnd2
      · subst n1
        obtain ⟨_, hn2_lt, _, hn2_nop, hg1, hgam1, hc1⟩ := h_glue_edge nd n2 (Or.inl hp_in)
        obtain ⟨_, _, _, _, _, hgam2, _⟩ := h_glue_edge n2 nd (Or.inr hp_in)
        rw [hgam1]
        exact ⟨hg1, hn2_lt, hn2_nop, Or.inl hp_in, hgam2, by omega, hc1⟩
      · subst n2
        obtain ⟨_, hn1_lt, _, hn1_nop, hg2, hgam2, hc2⟩ := h_glue_edge nd n1 (Or.inr hp_in)
        obtain ⟨_, _, _, _, _, hgam1, _⟩ := h_glue_edge n1 nd (Or.inl hp_in)
        rw [hgam2]
        exact ⟨hg2, hn1_lt, hn1_nop, Or.inr hp_in, hgam1, by omega, hc2⟩

    have h_getD_snoc : ∀ (ls : List (List ℕ)) (x : List ℕ) (i : ℕ),
        (ls ++ [x]).getD i [] =
          if i < ls.length then ls.getD i [] else if i = ls.length then x else [] := by
      intro ls x
      induction ls with
      | nil =>
        intro i
        cases i <;> simp
      | cons a as ih =>
        intro i
        cases i with
        | zero => simp
        | succ j =>
          simp only [List.cons_append, List.length_cons, List.getD_cons_succ,
            Nat.succ_lt_succ_iff, Nat.succ_inj]
          exact ih j

    intro M res hM
    set sm := khSmoothCrossing B M c res
    set μ := chdMatchAdj B M res
    set τ := chdClosePartner B c sm
    set step : ℕ → ℕ := fun nd => τ (μ nd)
    set R_sm : Fin nNodes → Fin nNodes → Prop := fun u v =>
      μ u.val = v.val ∨ (u.val, v.val) ∈ glues ∨ (v.val, u.val) ∈ glues

    have hB2 : sm.glues = glues := rfl
    have hB3 : sm.openPairs = openPairs := rfl
    have hB1 : sm.bNew = bNew := hA1

    obtain ⟨_, _, _, _, hM_spec_B, _, _⟩ := hMG.2 B col hBip0
    obtain ⟨_, _, _, _, hPart_M⟩ := hM_spec_B M hM

    have h_B_key_nd : ((List.range kB).map (fun i => B.getD i 0)).Nodup := by
      dsimp only [kB]
      rw [h_range_map_getD B]
      exact hB_nd

    have hB6 : ∀ nd < kB, μ nd < kB ∧ B.getD (μ nd) 0 = khPartner M (B.getD nd 0) := by
      intro nd hnd
      have hblt : Nat.blt nd kB = true := (h_blt_t nd kB).mpr hnd
      have hu_in : B.getD nd 0 ∈ B := by
        rw [h_getD_eq B nd hnd]; exact List.getElem_mem hnd
      have hv_in : khPartner M (B.getD nd 0) ∈ B := (hPart_M _ hu_in).1
      obtain ⟨i0, hi0_lt, hi0_eq⟩ := List.mem_iff_getElem.mp hv_in
      have hi0_getD : B.getD i0 0 = khPartner M (B.getD nd 0) := by
        rw [h_getD_eq B i0 hi0_lt, hi0_eq]
      have hfind := h_find_key (List.range kB) (fun i => B.getD i 0) h_B_key_nd
        i0 (List.mem_range.mpr hi0_lt)
      rw [hi0_getD] at hfind
      have hmu_eq : μ nd = i0 := by
        dsimp only [μ]
        unfold chdMatchAdj
        change (if Nat.blt nd kB then
          ((List.range kB).find? (fun i => Nat.beq (B.getD i 0) (khPartner M (B.getD nd 0)))).getD 0
          else _) = i0
        rw [hblt]
        simp only [↓reduceIte, hfind, Option.getD_some]
      rw [hmu_eq]
      exact ⟨hi0_lt, hi0_getD⟩

    have hB7 : ∀ j < 4, μ (kB + j) = kB +
        (if res then match j with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
         else match j with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) := by
      intro j _
      have hblt : Nat.blt (kB + j) kB = false := (h_blt_f (kB + j) kB).mpr (by omega)
      have hsub : kB + j - kB = j := by omega
      dsimp only [μ]
      unfold chdMatchAdj
      change (if Nat.blt (kB + j) kB then _ else kB + _) = _
      rw [hblt, show kB + j - B.length = j from hsub]
      rfl

    have hB5 : ∀ nd < nNodes, μ nd < nNodes ∧ μ (μ nd) = nd ∧ μ nd ≠ nd ∧
        chdNodeCol B col s (μ nd) = !chdNodeCol B col s nd := by
      intro nd hnd
      by_cases hlt : nd < kB
      · obtain ⟨hmu_kB, hmu_getD⟩ := hB6 nd hlt
        obtain ⟨hmmu_kB, hmmu_getD⟩ := hB6 (μ nd) hmu_kB
        have hu_in : B.getD nd 0 ∈ B := by
          rw [h_getD_eq B nd hlt]; exact List.getElem_mem hlt
        obtain ⟨_, hpart_ne, hpart_inv, hpart_col, _⟩ := hPart_M (B.getD nd 0) hu_in
        rw [hmu_getD, hpart_inv] at hmmu_getD
        have hmmu_eq : μ (μ nd) = nd := by
          rw [h_getD_eq B (μ (μ nd)) hmmu_kB, h_getD_eq B nd hlt] at hmmu_getD
          exact (hB_nd.getElem_inj_iff).mp hmmu_getD
        have hmu_ne : μ nd ≠ nd := by
          intro heq
          rw [heq] at hmu_getD
          exact hpart_ne hmu_getD.symm
        have hmu_col : chdNodeCol B col s (μ nd) = !chdNodeCol B col s nd := by
          unfold chdNodeCol
          simp only [show μ nd < B.length from hmu_kB, show nd < B.length from hlt, ↓reduceIte]
          rw [hmu_getD, hpart_col]
        exact ⟨by omega, hmmu_eq, hmu_ne, hmu_col⟩
      · have hj : nd - kB < 4 := by omega
        have hnd_eq : kB + (nd - kB) = nd := by omega
        rw [← hnd_eq]
        set j := nd - kB
        have hc_kB : ∀ m, chdNodeCol B col s (kB + m) = Bool.beq s (Nat.beq (m % 2) 0) := by
          intro m
          unfold chdNodeCol
          have hnot : ¬ (kB + m < B.length) := by dsimp [kB]; omega
          have hsub : kB + m - B.length = m := by dsimp [kB]; omega
          simp [hnot, hsub]
        rcases j with _ | _ | _ | _ | hj4
        · cases res
          · rw [hB7 0 (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hB7 1 (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by omega, trivial, by omega, ?_⟩; rw [hc_kB, hc_kB]; cases s <;> rfl
          · rw [hB7 0 (by omega)]; simp only [↓reduceIte]
            rw [hB7 3 (by omega)]; simp only [↓reduceIte]
            refine ⟨by omega, trivial, by omega, ?_⟩; rw [hc_kB, hc_kB]; cases s <;> rfl
        · cases res
          · rw [hB7 1 (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hB7 0 (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by omega, trivial, by omega, ?_⟩; rw [hc_kB, hc_kB]; cases s <;> rfl
          · rw [hB7 1 (by omega)]; simp only [↓reduceIte]
            rw [hB7 2 (by omega)]; simp only [↓reduceIte]
            refine ⟨by omega, trivial, by omega, ?_⟩; rw [hc_kB, hc_kB]; cases s <;> rfl
        · cases res
          · rw [hB7 2 (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hB7 3 (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by omega, trivial, by omega, ?_⟩; rw [hc_kB, hc_kB]; cases s <;> rfl
          · rw [hB7 2 (by omega)]; simp only [↓reduceIte]
            rw [hB7 1 (by omega)]; simp only [↓reduceIte]
            refine ⟨by omega, trivial, by omega, ?_⟩; rw [hc_kB, hc_kB]; cases s <;> rfl
        · cases res
          · rw [hB7 3 (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hB7 2 (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by omega, trivial, by omega, ?_⟩; rw [hc_kB, hc_kB]; cases s <;> rfl
          · rw [hB7 3 (by omega)]; simp only [↓reduceIte]
            rw [hB7 0 (by omega)]; simp only [↓reduceIte]
            refine ⟨by omega, trivial, by omega, ?_⟩; rw [hc_kB, hc_kB]; cases s <;> rfl
        · omega

    have hR_symm : ∀ u v : Fin nNodes, R_sm u v → R_sm v u := by
      intro u v huv
      rcases huv with hmu | hg1 | hg2
      · left
        have := (hB5 u.val u.isLt).2.1
        rw [hmu] at this
        exact this
      · exact Or.inr (Or.inr hg1)
      · exact Or.inr (Or.inl hg2)

    have h_walkOpen_shift : ∀ (fuel cur : ℕ) (pfx vis : List ℕ),
        khWalkOpenAux μ glueAdj fuel cur (pfx ++ vis) =
          ((khWalkOpenAux μ glueAdj fuel cur pfx).1,
           (khWalkOpenAux μ glueAdj fuel cur pfx).2 ++ vis) := by
      intro fuel
      induction fuel with
      | zero => intro cur pfx vis; rfl
      | succ f' ih =>
        intro cur pfx vis
        unfold khWalkOpenAux
        dsimp only
        cases glueAdj (μ cur) with
        | none => rfl
        | some nxtG =>
          change khWalkOpenAux μ glueAdj f' nxtG ((cur :: μ cur :: pfx) ++ vis) = _
          exact ih nxtG (cur :: μ cur :: pfx) vis

    let rawStep (nd : ℕ) : ℕ := γ (μ nd)

    have h_open_walk_spec : ∀ u₀ ∈ openNds, ∀ hu₀ : u₀ < nNodes,
        ∃ (L : ℕ) (W : List ℕ),
          let uSeq := fun t => (rawStep^[t]) u₀
          let vSeq := fun t => μ (uSeq t)
          L < nNodes ∧
          vSeq L ∈ openNds ∧
          vSeq L < nNodes ∧
          chdNodeCol B col s (vSeq L) = !chdNodeCol B col s u₀ ∧
          vSeq L ≠ u₀ ∧
          (∀ k < L, vSeq k ∉ openNds) ∧
          (∀ t ≤ L, uSeq t < nNodes ∧ vSeq t < nNodes ∧
            chdNodeCol B col s (uSeq t) = chdNodeCol B col s u₀ ∧
            chdNodeCol B col s (vSeq t) = !chdNodeCol B col s u₀) ∧
          (∀ vis : List ℕ, khWalkOpenAux μ glueAdj (nNodes + 1) u₀ vis = (vSeq L, W ++ vis)) ∧
          W.Nodup ∧
          (∀ x ∈ W, x < nNodes) ∧
          u₀ ∈ W ∧ vSeq L ∈ W ∧
          (∀ z ∈ W, z ∈ openNds ↔ z = u₀ ∨ z = vSeq L) ∧
          (∀ z : Fin nNodes, z.val ∈ W ↔ Relation.EqvGen R_sm ⟨u₀, hu₀⟩ z) ∧
          (∀ z : Fin nNodes, z.val ∈ W ↔ ∃ k ≤ L, z.val = uSeq k ∨ z.val = vSeq k) := by
      intro u₀ hu₀_op hu₀
      let uSeq : ℕ → ℕ := fun t => (rawStep^[t]) u₀
      let vSeq : ℕ → ℕ := fun t => μ (uSeq t)
      let openAcc : ℕ → List ℕ := fun m => Nat.rec [] (fun k acc => uSeq k :: vSeq k :: acc) m
      have h_uSeq_succ : ∀ t : ℕ, uSeq (t + 1) = γ (vSeq t) :=
        fun t => Function.iterate_succ_apply' rawStep t u₀
      have h_acc_mem : ∀ m x : ℕ, x ∈ openAcc m ↔ ∃ k < m, x = uSeq k ∨ x = vSeq k := by
        intro m
        induction m with
        | zero => intro x; simp [openAcc]
        | succ m ih =>
          intro x
          change x ∈ uSeq m :: vSeq m :: openAcc m ↔ _
          rw [List.mem_cons, List.mem_cons, ih x]
          constructor
          · rintro (rfl | rfl | ⟨k, hk, hkx⟩)
            · exact ⟨m, Nat.lt_succ_self m, Or.inl rfl⟩
            · exact ⟨m, Nat.lt_succ_self m, Or.inr rfl⟩
            · exact ⟨k, Nat.lt_succ_of_lt hk, hkx⟩
          · rintro ⟨k, hk, hkx⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact Or.inr (Or.inr ⟨k, hlt, hkx⟩)
            · rcases hkx with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
      have h_pre : ∀ t : ℕ, (∀ k < t, vSeq k ∉ openNds) →
          ∃ (hu_lt : uSeq t < nNodes) (hv_lt : vSeq t < nNodes),
            chdNodeCol B col s (uSeq t) = chdNodeCol B col s u₀ ∧
            chdNodeCol B col s (vSeq t) = !chdNodeCol B col s u₀ ∧
            (1 ≤ t → uSeq t ∉ openNds) ∧
            Relation.EqvGen R_sm ⟨u₀, hu₀⟩ ⟨uSeq t, hu_lt⟩ ∧
            Relation.EqvGen R_sm ⟨u₀, hu₀⟩ ⟨vSeq t, hv_lt⟩ := by
        intro t
        induction t with
        | zero =>
          intro _
          have hv0 := hB5 u₀ hu₀
          refine ⟨hu₀, hv0.1, rfl, hv0.2.2.2, fun h => by omega,
            Relation.EqvGen.refl _, Relation.EqvGen.rel _ _ (Or.inl rfl)⟩
        | succ t ih =>
          intro h_no
          obtain ⟨_, hvt_lt, _, hvt_col, _, _, heqv_vt⟩ :=
            ih (fun k hk => h_no k (Nat.lt_succ_of_lt hk))
          have hvt_nop : vSeq t ∉ openNds := h_no t (Nat.lt_succ_self t)
          obtain ⟨_, hgam_lt, hgam_nop, hgam_gl, _, _, hgam_col⟩ :=
            h_gamma_closed (vSeq t) hvt_lt hvt_nop
          have hu1_lt : uSeq (t + 1) < nNodes := by rw [h_uSeq_succ]; exact hgam_lt
          have hu1_nop : uSeq (t + 1) ∉ openNds := by rw [h_uSeq_succ]; exact hgam_nop
          have hu1_col : chdNodeCol B col s (uSeq (t + 1)) = chdNodeCol B col s u₀ := by
            rw [h_uSeq_succ, hgam_col, hvt_col, Bool.not_not]
          have heqv_u1 : Relation.EqvGen R_sm ⟨u₀, hu₀⟩ ⟨uSeq (t + 1), hu1_lt⟩ := by
            apply Relation.EqvGen.trans _ ⟨vSeq t, hvt_lt⟩ _ heqv_vt
            refine Relation.EqvGen.rel _ _ ?_
            dsimp only [R_sm]
            rw [h_uSeq_succ]
            exact Or.inr hgam_gl
          have hv1 := hB5 (uSeq (t + 1)) hu1_lt
          have hv1_lt : vSeq (t + 1) < nNodes := hv1.1
          have hv1_col : chdNodeCol B col s (vSeq (t + 1)) = !chdNodeCol B col s u₀ := by
            dsimp only [vSeq]; rw [hv1.2.2.2, hu1_col]
          have heqv_v1 : Relation.EqvGen R_sm ⟨u₀, hu₀⟩ ⟨vSeq (t + 1), hv1_lt⟩ :=
            Relation.EqvGen.trans _ ⟨uSeq (t + 1), hu1_lt⟩ _ heqv_u1
              (Relation.EqvGen.rel _ _ (Or.inl rfl))
          exact ⟨hu1_lt, hv1_lt, hu1_col, hv1_col, fun _ => hu1_nop, heqv_u1, heqv_v1⟩

      have h_uSeq_inj : ∀ T : ℕ, (∀ k < T, vSeq k ∉ openNds) →
          ∀ a b : ℕ, a < b → b ≤ T → uSeq a ≠ uSeq b := by
        intro T hT a
        induction a with
        | zero =>
          intro b hab hbT heq
          obtain ⟨_, _, _, _, h_nop_b, _, _⟩ := h_pre b (fun k hk => hT k (lt_of_lt_of_le hk hbT))
          have hb_nop : uSeq b ∉ openNds := h_nop_b (by omega)
          rw [← heq] at hb_nop
          exact hb_nop hu₀_op
        | succ a ih =>
          intro b hab hbT heq
          obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
          have hab' : a < b' := by omega
          have hb'T : b' < T := by omega
          have haT : a < T := by omega
          obtain ⟨hua_lt, hva_lt, _, _, _, _, _⟩ := h_pre a (fun k hk => hT k (lt_trans hk haT))
          obtain ⟨hub_lt, hvb_lt, _, _, _, _, _⟩ := h_pre b' (fun k hk => hT k (lt_trans hk hb'T))
          rw [h_uSeq_succ a, h_uSeq_succ b'] at heq
          have hva_eq : vSeq a = vSeq b' := by
            have h1 := (h_gamma_closed (vSeq a) hva_lt (hT a haT)).2.2.2.2.1
            have h2 := (h_gamma_closed (vSeq b') hvb_lt (hT b' hb'T)).2.2.2.2.1
            rw [← h1, ← h2, heq]
          have hua_eq : uSeq a = uSeq b' := by
            have h1 := (hB5 (uSeq a) hua_lt).2.1
            have h2 := (hB5 (uSeq b') hub_lt).2.1
            rw [← h1, ← h2]
            exact congrArg μ hva_eq
          exact ih b' hab' (Nat.le_of_lt hb'T) hua_eq

      have hex_lt : ∃ k : ℕ, k < nNodes ∧ vSeq k ∈ openNds := by
        by_contra h_none
        have h_no : ∀ k < nNodes, vSeq k ∉ openNds :=
          fun k hk hin => h_none ⟨k, hk, hin⟩
        let g : Fin (nNodes + 1) → Fin nNodes := fun i =>
          ⟨uSeq i.val, (h_pre i.val (fun k hk => h_no k (lt_of_lt_of_le hk (Nat.le_of_lt_succ i.isLt)))).1⟩
        have hcard : Fintype.card (Fin nNodes) < Fintype.card (Fin (nNodes + 1)) := by simp
        obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
        have hu_eq : uSeq i.val = uSeq j.val := congrArg Fin.val hij_eq
        have hij_val : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hij_val with hlt | hgt
        · exact h_uSeq_inj nNodes h_no i.val j.val hlt (Nat.le_of_lt_succ j.isLt) hu_eq
        · exact h_uSeq_inj nNodes h_no j.val i.val hgt (Nat.le_of_lt_succ i.isLt) hu_eq.symm

      obtain ⟨k₀, hk₀_lt, hk₀_in⟩ := hex_lt
      have hex : ∃ k : ℕ, vSeq k ∈ openNds := ⟨k₀, hk₀_in⟩
      let L : ℕ := Nat.find hex
      have hL_in : vSeq L ∈ openNds := Nat.find_spec hex
      have hL_min : ∀ k < L, vSeq k ∉ openNds := fun k hk => Nat.find_min hex hk
      have hL_le : L ≤ k₀ := Nat.find_min' hex hk₀_in
      have hL_lt : L < nNodes := lt_of_le_of_lt hL_le hk₀_lt

      have h_step_le : ∀ t ≤ L,
          ∃ (hu_lt : uSeq t < nNodes) (hv_lt : vSeq t < nNodes),
            chdNodeCol B col s (uSeq t) = chdNodeCol B col s u₀ ∧
            chdNodeCol B col s (vSeq t) = !chdNodeCol B col s u₀ ∧
            (1 ≤ t → uSeq t ∉ openNds) ∧
            Relation.EqvGen R_sm ⟨u₀, hu₀⟩ ⟨uSeq t, hu_lt⟩ ∧
            Relation.EqvGen R_sm ⟨u₀, hu₀⟩ ⟨vSeq t, hv_lt⟩ :=
        fun t ht => h_pre t (fun k hk => hL_min k (lt_of_lt_of_le hk ht))

      obtain ⟨_, hvL_lt, _, hvL_col, _, _, _⟩ := h_step_le L (le_refl L)
      have hvL_ne : vSeq L ≠ u₀ := by
        intro heq
        rw [heq] at hvL_col
        generalize chdNodeCol B col s u₀ = cb at hvL_col
        cases cb <;> cases hvL_col

      have h_walk_down : ∀ d ≤ L, ∀ fuel : ℕ, d + 1 ≤ fuel →
          khWalkOpenAux μ glueAdj fuel (uSeq (L - d)) (openAcc (L - d)) =
            (vSeq L, openAcc (L + 1)) := by
        intro d
        induction d with
        | zero =>
          intro _ fuel hfuel
          obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
          simp only [Nat.sub_zero]
          unfold khWalkOpenAux
          have hg_none : glueAdj (vSeq L) = none := by
            dsimp only [glueAdj]
            rw [h_glue_none (vSeq L) (Or.inl hL_in)]
          change (match glueAdj (vSeq L) with
            | none => (vSeq L, openAcc (L + 1))
            | some nxtG => khWalkOpenAux μ glueAdj f' nxtG (openAcc (L + 1))) = _
          rw [hg_none]
        | succ d ih =>
          intro hdL fuel hfuel
          obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
          set t := L - (d + 1)
          have ht_lt : t < L := by omega
          have ht_succ : t + 1 = L - d := by omega
          obtain ⟨_, hvt_lt, _, _, _, _, _⟩ := h_step_le t (Nat.le_of_lt ht_lt)
          have hg_some : glueAdj (vSeq t) = some (uSeq (L - d)) := by
            rw [← ht_succ, h_uSeq_succ]
            exact (h_gamma_closed (vSeq t) hvt_lt (hL_min t ht_lt)).1
          unfold khWalkOpenAux
          change (match glueAdj (vSeq t) with
            | none => (vSeq t, openAcc (t + 1))
            | some nxtG => khWalkOpenAux μ glueAdj f' nxtG (openAcc (t + 1))) = _
          rw [hg_some, ht_succ]
          exact ih (by omega) f' (by omega)

      have h_walk_eval : ∀ vis : List ℕ,
          khWalkOpenAux μ glueAdj (nNodes + 1) u₀ vis = (vSeq L, openAcc (L + 1) ++ vis) := by
        intro vis
        have h0 := h_walk_down L (le_refl L) (nNodes + 1) (by omega)
        simp only [Nat.sub_self] at h0
        change khWalkOpenAux μ glueAdj (nNodes + 1) u₀ [] = (vSeq L, openAcc (L + 1)) at h0
        change khWalkOpenAux μ glueAdj (nNodes + 1) u₀ ([] ++ vis) = _
        rw [h_walkOpen_shift, h0]

      have h_uv_ne : ∀ a ≤ L, ∀ b ≤ L, uSeq a ≠ vSeq b := by
        intro a ha b hb heq
        have hca := (h_step_le a ha).2.2.1
        have hcb := (h_step_le b hb).2.2.2.1
        rw [heq, hcb] at hca
        generalize chdNodeCol B col s u₀ = cb at hca
        cases cb <;> cases hca

      have h_acc_nd : ∀ m ≤ L + 1, (openAcc m).Nodup := by
        intro m
        induction m with
        | zero => intro _; simp [openAcc]
        | succ m ih =>
          intro hm
          have hmL : m ≤ L := by omega
          change (uSeq m :: vSeq m :: openAcc m).Nodup
          rw [List.nodup_cons, List.nodup_cons]
          refine ⟨?_, ?_, ih (by omega)⟩
          · rw [List.mem_cons, h_acc_mem m]
            rintro (heq | ⟨k, hk, hku | hkv⟩)
            · exact h_uv_ne m hmL m hmL heq
            · exact h_uSeq_inj L hL_min k m hk hmL hku.symm
            · exact h_uv_ne m hmL k (by omega) hkv
          · rw [h_acc_mem m]
            rintro ⟨k, hk, hku | hkv⟩
            · exact h_uv_ne k (by omega) m hmL hku.symm
            · have hk_lt := (h_step_le k (by omega)).1
              have hm_lt := (h_step_le m hmL).1
              have hu_eq : uSeq k = uSeq m := by
                rw [← (hB5 (uSeq k) hk_lt).2.1, ← (hB5 (uSeq m) hm_lt).2.1]
                exact congrArg μ hkv.symm
              exact h_uSeq_inj L hL_min k m hk hmL hu_eq

      let W := openAcc (L + 1)
      have hW_mem : ∀ x : ℕ, x ∈ W ↔ ∃ k ≤ L, x = uSeq k ∨ x = vSeq k := by
        intro x
        rw [h_acc_mem (L + 1) x]
        exact ⟨fun ⟨k, hk, h⟩ => ⟨k, by omega, h⟩, fun ⟨k, hk, h⟩ => ⟨k, by omega, h⟩⟩

      have hW_closed : ∀ x y : Fin nNodes, x.val ∈ W → R_sm x y → y.val ∈ W := by
        intro x y hx hxy
        rw [hW_mem] at hx ⊢
        obtain ⟨k, hkL, hxu | hxv⟩ := hx
        · rcases hxy with hmu | hg1 | hg2
          · exact ⟨k, hkL, Or.inr (by rw [← hmu, hxu])⟩
          · obtain ⟨_, _, hx_nop, _, _, hgam_x, _⟩ := h_glue_edge x.val y.val (Or.inl hg1)
            have hk_pos : 1 ≤ k := by
              by_contra hk0
              have hk_eq : k = 0 := by omega
              rw [hxu, hk_eq] at hx_nop
              exact hx_nop hu₀_op
            obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            have hk'_lt : k' < L := by omega
            obtain ⟨_, hvk'_lt, _, _, _, _, _⟩ := h_step_le k' (Nat.le_of_lt hk'_lt)
            have hy_eq : y.val = vSeq k' := by
              rw [← hgam_x, hxu, h_uSeq_succ k']
              exact (h_gamma_closed (vSeq k') hvk'_lt (hL_min k' hk'_lt)).2.2.2.2.1
            exact ⟨k', Nat.le_of_lt hk'_lt, Or.inr hy_eq⟩
          · obtain ⟨_, _, hx_nop, _, _, hgam_x, _⟩ := h_glue_edge x.val y.val (Or.inr hg2)
            have hk_pos : 1 ≤ k := by
              by_contra hk0
              have hk_eq : k = 0 := by omega
              rw [hxu, hk_eq] at hx_nop
              exact hx_nop hu₀_op
            obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            have hk'_lt : k' < L := by omega
            obtain ⟨_, hvk'_lt, _, _, _, _, _⟩ := h_step_le k' (Nat.le_of_lt hk'_lt)
            have hy_eq : y.val = vSeq k' := by
              rw [← hgam_x, hxu, h_uSeq_succ k']
              exact (h_gamma_closed (vSeq k') hvk'_lt (hL_min k' hk'_lt)).2.2.2.2.1
            exact ⟨k', Nat.le_of_lt hk'_lt, Or.inr hy_eq⟩
        · rcases hxy with hmu | hg1 | hg2
          · obtain ⟨huk_lt, _, _, _, _, _, _⟩ := h_step_le k hkL
            have hy_eq : y.val = uSeq k := by
              rw [← hmu, hxv]
              exact (hB5 (uSeq k) huk_lt).2.1
            exact ⟨k, hkL, Or.inl hy_eq⟩
          · obtain ⟨_, _, hx_nop, _, _, hgam_x, _⟩ := h_glue_edge x.val y.val (Or.inl hg1)
            have hk_lt : k < L := by
              by_contra hge
              have hk_eq : k = L := by omega
              rw [hxv, hk_eq] at hx_nop
              exact hx_nop hL_in
            exact ⟨k + 1, by omega, Or.inl (by rw [← hgam_x, hxv, h_uSeq_succ k])⟩
          · obtain ⟨_, _, hx_nop, _, _, hgam_x, _⟩ := h_glue_edge x.val y.val (Or.inr hg2)
            have hk_lt : k < L := by
              by_contra hge
              have hk_eq : k = L := by omega
              rw [hxv, hk_eq] at hx_nop
              exact hx_nop hL_in
            exact ⟨k + 1, by omega, Or.inl (by rw [← hgam_x, hxv, h_uSeq_succ k])⟩

      have hu₀_in_W : u₀ ∈ W := (hW_mem u₀).mpr ⟨0, Nat.zero_le L, Or.inl rfl⟩
      have hvL_in_W : vSeq L ∈ W := (hW_mem (vSeq L)).mpr ⟨L, le_refl L, Or.inr rfl⟩

      refine ⟨L, W, hL_lt, hL_in, hvL_lt, hvL_col, hvL_ne, hL_min, ?_, h_walk_eval,
        h_acc_nd (L + 1) (le_refl _), ?_, hu₀_in_W, hvL_in_W, ?_, ?_, fun z => hW_mem z.val⟩
      · intro t ht
        obtain ⟨h1, h2, h3, h4, _, _, _⟩ := h_step_le t ht
        exact ⟨h1, h2, h3, h4⟩
      · intro x hx
        obtain ⟨k, hk, rfl | rfl⟩ := (hW_mem x).mp hx
        · exact (h_step_le k hk).1
        · exact (h_step_le k hk).2.1
      · intro z hz
        obtain ⟨k, hk, rfl | rfl⟩ := (hW_mem z).mp hz
        · constructor
          · intro hop
            by_cases hk0 : k = 0
            · subst hk0; exact Or.inl rfl
            · exact absurd hop ((h_step_le k hk).2.2.2.2.1 (by omega))
          · rintro (heq | heq)
            · rw [heq]; exact hu₀_op
            · rw [heq]; exact hL_in
        · constructor
          · intro hop
            by_cases hkL' : k = L
            · subst hkL'; exact Or.inr rfl
            · exact absurd hop (hL_min k (by omega))
          · rintro (heq | heq)
            · rw [heq]; exact hu₀_op
            · rw [heq]; exact hL_in
      · intro z
        constructor
        · intro hz
          obtain ⟨k, hk, hzu | hzv⟩ := (hW_mem z.val).mp hz
          · obtain ⟨huk_lt, _, _, _, _, heqv_u, _⟩ := h_step_le k hk
            have hfin : (⟨uSeq k, huk_lt⟩ : Fin nNodes) = z := Fin.ext hzu.symm
            rw [← hfin]; exact heqv_u
          · obtain ⟨_, hvk_lt, _, _, _, _, heqv_v⟩ := h_step_le k hk
            have hfin : (⟨vSeq k, hvk_lt⟩ : Fin nNodes) = z := Fin.ext hzv.symm
            rw [← hfin]; exact heqv_v
        · intro heqv
          have h_iff : ∀ a b : Fin nNodes, Relation.EqvGen R_sm a b → (a.val ∈ W ↔ b.val ∈ W) := by
            intro a b hab
            induction hab with
            | rel x y hxy =>
              exact ⟨fun hx => hW_closed x y hx hxy,
                fun hy => hW_closed y x hy (hR_symm x y hxy)⟩
            | refl x => exact Iff.rfl
            | symm x y _ ih => exact ih.symm
            | trans x y w _ _ ih1 ih2 => exact ih1.trans ih2
          exact (h_iff ⟨u₀, hu₀⟩ z heqv).mp hu₀_in_W

    let stepOpen (acc : List ℕ × KhMatching) (p : ℕ × ℕ) : List ℕ × KhMatching :=
      let (vis, mAcc) := acc
      let (lbl, startNd) := p
      if khNatMem startNd vis then (vis, mAcc)
      else
        let (endNd, vis') := khWalkOpenAux μ glueAdj (nNodes + 1) startNd vis
        let endLbl := (openPairs.find? (fun q => Nat.beq q.2 endNd)).map Prod.fst |>.getD lbl
        let pair := if Nat.ble lbl endLbl then (lbl, endLbl) else (endLbl, lbl)
        (vis', pair :: mAcc)

    have h_open_fold_inv : ∀ ps : List (ℕ × ℕ),
        ps.Nodup → (∀ p ∈ ps, p ∈ openPairs) →
        let resO := ps.foldl stepOpen ([], [])
        let vis := resO.1
        let mAcc := resO.2
        vis.Nodup ∧
        (∀ z ∈ vis, z < nNodes) ∧
        (∀ z : Fin nNodes, z.val ∈ vis ↔
          ∃ p ∈ ps, ∃ hp : p.2 < nNodes, Relation.EqvGen R_sm z ⟨p.2, hp⟩) ∧
        (∀ pair ∈ mAcc, pair.1 < pair.2 ∧ col' pair.1 ≠ col' pair.2 ∧
          pair.1 ∈ bNew ∧ pair.2 ∈ bNew ∧
          ∃ (h1 : ndOfLbl pair.1 < nNodes) (h2 : ndOfLbl pair.2 < nNodes),
            Relation.EqvGen R_sm ⟨ndOfLbl pair.1, h1⟩ ⟨ndOfLbl pair.2, h2⟩) ∧
        (mAcc.flatMap (fun p => [p.1, p.2])).Nodup ∧
        (∀ a : ℕ, a ∈ mAcc.flatMap (fun p => [p.1, p.2]) ↔ a ∈ bNew ∧ ndOfLbl a ∈ vis) := by
      intro ps
      induction ps using List.reverseRecOn with
      | nil =>
        intro _ _
        simp
      | append_singleton qs pt ih =>
        intro hnd_ps hsub_ps
        rcases pt with ⟨lbl, startNd⟩
        rw [List.nodup_append] at hnd_ps
        have hnd_qs : qs.Nodup := hnd_ps.1
        have hsub_qs : ∀ p ∈ qs, p ∈ openPairs :=
          fun p hp => hsub_ps p (List.mem_append_left _ hp)
        have hpt_op : (lbl, startNd) ∈ openPairs :=
          hsub_ps (lbl, startNd) (List.mem_append_right _ (List.mem_singleton_self (lbl, startNd)))
        obtain ⟨ih_nd, ih_lt, ih_vis, ih_mAcc, ih_flat_nd, ih_flat_mem⟩ := ih hnd_qs hsub_qs
        set prevO := qs.foldl stepOpen ([], [])
        set vis := prevO.1
        set mAcc := prevO.2
        obtain ⟨hlbl_B, hstart_ndOf, _, _⟩ := h_op_spec (lbl, startNd) hpt_op
        dsimp only at hlbl_B hstart_ndOf
        obtain ⟨_, hstart_lt_raw, hstart_op_raw, hlbl_col_raw⟩ := hA7 lbl hlbl_B
        have hstart_lt : startNd < nNodes := by
          rw [hstart_ndOf]; exact hstart_lt_raw
        have hstart_op : startNd ∈ openNds := by
          rw [hstart_ndOf]; exact hstart_op_raw
        have hlbl_col : col' lbl = chdNodeCol B col s startNd := by
          rw [hstart_ndOf]; exact hlbl_col_raw
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h_stepO_eq : stepOpen prevO (lbl, startNd) =
            if khNatMem startNd vis then (vis, mAcc)
            else
              let (endNd, vis') := khWalkOpenAux μ glueAdj (nNodes + 1) startNd vis
              let endLbl := (openPairs.find? (fun q => Nat.beq q.2 endNd)).map Prod.fst |>.getD lbl
              let pair := if Nat.ble lbl endLbl then (lbl, endLbl) else (endLbl, lbl)
              (vis', pair :: mAcc) := rfl
        rw [h_stepO_eq]
        cases hmem_s : khNatMem startNd vis
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hstart_not_vis : startNd ∉ vis := fun h => by
            rw [(h_khNatMem startNd vis).mpr h] at hmem_s; cases hmem_s
          obtain ⟨L, W, hL_lt, hend_op, hend_lt, hend_col, hend_ne, _, _, hwalk_ev,
            hW_nd, hW_lt, hs_in_W, he_in_W, hW_op_iff, hW_eqv, _⟩ :=
            h_open_walk_spec startNd hstart_op hstart_lt
          rw [hwalk_ev vis]
          dsimp only
          set endNd := μ (((fun nd => γ (μ nd))^[L]) startNd)
          have hW_disj_vis : ∀ x ∈ W, x ∉ vis := by
            intro x hxW hxV
            have hx_lt : x < nNodes := hW_lt x hxW
            have heqv1 : Relation.EqvGen R_sm ⟨startNd, hstart_lt⟩ ⟨x, hx_lt⟩ :=
              (hW_eqv ⟨x, hx_lt⟩).mp hxW
            obtain ⟨p0, hp0_in, hp0_lt, heqv2⟩ := (ih_vis ⟨x, hx_lt⟩).mp hxV
            have heqv_s : Relation.EqvGen R_sm ⟨startNd, hstart_lt⟩ ⟨p0.2, hp0_lt⟩ :=
              Relation.EqvGen.trans _ _ _ heqv1 heqv2
            exact hstart_not_vis ((ih_vis ⟨startNd, hstart_lt⟩).mpr ⟨p0, hp0_in, hp0_lt, heqv_s⟩)
          obtain ⟨endLbl0, hendLbl0_B, hendLbl0_nd_raw⟩ := hA9 endNd hend_op
          have hendLbl0_nd : ndOfLbl endLbl0 = endNd := hendLbl0_nd_raw
          obtain ⟨hend0_op_raw, _, _, hend0_col_raw⟩ := hA7 endLbl0 hendLbl0_B
          have hend0_op : (endLbl0, endNd) ∈ openPairs := by
            rw [← hendLbl0_nd]; exact hend0_op_raw
          have hend0_col : col' endLbl0 = chdNodeCol B col s endNd := by
            rw [← hendLbl0_nd]; exact hend0_col_raw
          obtain ⟨_, _, _, hfind_end⟩ := h_op_spec (endLbl0, endNd) hend0_op
          rw [hfind_end]
          dsimp only [Option.map_some, Option.getD_some]
          have hcol_diff : col' lbl ≠ col' endLbl0 := by
            rw [hlbl_col, hend0_col, hend_col]
            cases chdNodeCol B col s startNd <;> simp
          have hlbl_ne : lbl ≠ endLbl0 := fun heq => hcol_diff (congrArg col' heq)
          have heqv_ends : Relation.EqvGen R_sm ⟨startNd, hstart_lt⟩ ⟨endNd, hend_lt⟩ :=
            (hW_eqv ⟨endNd, hend_lt⟩).mp he_in_W
          set pair := if Nat.ble lbl endLbl0 then (lbl, endLbl0) else (endLbl0, lbl)
          have hpair_props : pair.1 < pair.2 ∧ col' pair.1 ≠ col' pair.2 ∧
              pair.1 ∈ bNew ∧ pair.2 ∈ bNew ∧
              (∀ a : ℕ, (a = pair.1 ∨ a = pair.2) ↔ (a = lbl ∨ a = endLbl0)) ∧
              ∃ (h1 : ndOfLbl pair.1 < nNodes) (h2 : ndOfLbl pair.2 < nNodes),
                Relation.EqvGen R_sm ⟨ndOfLbl pair.1, h1⟩ ⟨ndOfLbl pair.2, h2⟩ := by
            dsimp only [pair]
            cases hble : Nat.ble lbl endLbl0
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hlt : endLbl0 < lbl := (h_ble_f lbl endLbl0).mp hble
              refine ⟨hlt, Ne.symm hcol_diff, hendLbl0_B, hlbl_B,
                fun a => by tauto, ?_⟩
              refine ⟨hendLbl0_nd.symm ▸ hend_lt, hstart_ndOf ▸ hstart_lt, ?_⟩
              have hfin1 : (⟨ndOfLbl endLbl0, hendLbl0_nd.symm ▸ hend_lt⟩ : Fin nNodes) = ⟨endNd, hend_lt⟩ :=
                Fin.ext hendLbl0_nd
              have hfin2 : (⟨ndOfLbl lbl, hstart_ndOf ▸ hstart_lt⟩ : Fin nNodes) = ⟨startNd, hstart_lt⟩ :=
                Fin.ext hstart_ndOf.symm
              rw [hfin1, hfin2]
              exact Relation.EqvGen.symm _ _ heqv_ends
            · simp only [↓reduceIte]
              have hle : lbl ≤ endLbl0 := (h_ble_t lbl endLbl0).mp hble
              refine ⟨by omega, hcol_diff, hlbl_B, hendLbl0_B, fun a => by tauto, ?_⟩
              refine ⟨hstart_ndOf ▸ hstart_lt, hendLbl0_nd.symm ▸ hend_lt, ?_⟩
              have hfin1 : (⟨ndOfLbl lbl, hstart_ndOf ▸ hstart_lt⟩ : Fin nNodes) = ⟨startNd, hstart_lt⟩ :=
                Fin.ext hstart_ndOf.symm
              have hfin2 : (⟨ndOfLbl endLbl0, hendLbl0_nd.symm ▸ hend_lt⟩ : Fin nNodes) = ⟨endNd, hend_lt⟩ :=
                Fin.ext hendLbl0_nd
              rw [hfin1, hfin2]
              exact heqv_ends
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.nodup_append]
            exact ⟨hW_nd, ih_nd, fun x hx y hy hxy => by subst hxy; exact hW_disj_vis x hx hy⟩
          · intro z hz
            rcases List.mem_append.mp hz with hzW | hzV
            · exact hW_lt z hzW
            · exact ih_lt z hzV
          · intro z
            rw [List.mem_append, hW_eqv z, ih_vis z]
            constructor
            · rintro (heqv_z | ⟨p0, hp0, hp0_lt, heqv_z⟩)
              · exact ⟨(lbl, startNd), List.mem_append_right _ (List.mem_singleton_self (lbl, startNd)),
                  hstart_lt, Relation.EqvGen.symm _ _ heqv_z⟩
              · exact ⟨p0, List.mem_append_left _ hp0, hp0_lt, heqv_z⟩
            · rintro ⟨p0, hp0_mem, hp0_lt, heqv_z⟩
              rcases List.mem_append.mp hp0_mem with hp0_qs | hp0_sg
              · exact Or.inr ⟨p0, hp0_qs, hp0_lt, heqv_z⟩
              · rw [List.mem_singleton] at hp0_sg
                subst hp0_sg
                exact Or.inl (Relation.EqvGen.symm _ _ heqv_z)
          · intro pr hpr
            rcases List.mem_cons.mp hpr with rfl | hpr_tl
            · exact ⟨hpair_props.1, hpair_props.2.1, hpair_props.2.2.1, hpair_props.2.2.2.1,
                hpair_props.2.2.2.2.2⟩
            · exact ih_mAcc pr hpr_tl
          · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
            have h1_not : pair.1 ∉ mAcc.flatMap (fun p => [p.1, p.2]) := by
              rw [ih_flat_mem pair.1]
              rintro ⟨_, hnd_v⟩
              rcases (hpair_props.2.2.2.2.1 pair.1).mp (Or.inl rfl) with heq | heq
              · rw [heq, ← hstart_ndOf] at hnd_v; exact hstart_not_vis hnd_v
              · rw [heq, hendLbl0_nd] at hnd_v; exact hW_disj_vis endNd he_in_W hnd_v
            have h2_not : pair.2 ∉ mAcc.flatMap (fun p => [p.1, p.2]) := by
              rw [ih_flat_mem pair.2]
              rintro ⟨_, hnd_v⟩
              rcases (hpair_props.2.2.2.2.1 pair.2).mp (Or.inr rfl) with heq | heq
              · rw [heq, ← hstart_ndOf] at hnd_v; exact hstart_not_vis hnd_v
              · rw [heq, hendLbl0_nd] at hnd_v; exact hW_disj_vis endNd he_in_W hnd_v
            refine ⟨?_, h2_not, ih_flat_nd⟩
            rw [List.mem_cons]
            rintro (heq | hin)
            · have := hpair_props.1; omega
            · exact h1_not hin
          · intro a
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons]
            rw [← or_assoc, hpair_props.2.2.2.2.1 a, ih_flat_mem a, List.mem_append]
            constructor
            · rintro ((rfl | rfl) | ⟨haB, hndV⟩)
              · exact ⟨hlbl_B, Or.inl (hstart_ndOf ▸ hs_in_W)⟩
              · exact ⟨hendLbl0_B, Or.inl (hendLbl0_nd.symm ▸ he_in_W)⟩
              · exact ⟨haB, Or.inr hndV⟩
            · rintro ⟨haB, hndW | hndV⟩
              · left
                have hnd_op : ndOfLbl a ∈ openNds := (hA7 a haB).2.2.1
                rcases (hW_op_iff (ndOfLbl a) hndW).mp hnd_op with heq_s | heq_e
                · exact Or.inl (hA8 a haB lbl hlbl_B (heq_s.trans hstart_ndOf))
                · exact Or.inr (hA8 a haB endLbl0 hendLbl0_B (heq_e.trans hendLbl0_nd.symm))
              · exact Or.inr ⟨haB, hndV⟩
        · simp only [↓reduceIte]
          have hstart_in_vis : startNd ∈ vis := (h_khNatMem startNd vis).mp hmem_s
          refine ⟨ih_nd, ih_lt, ?_, ih_mAcc, ih_flat_nd, ih_flat_mem⟩
          intro z
          rw [ih_vis z]
          constructor
          · rintro ⟨p0, hp0, hp0_lt, heqv⟩
            exact ⟨p0, List.mem_append_left _ hp0, hp0_lt, heqv⟩
          · rintro ⟨p0, hp0_mem, hp0_lt, heqv⟩
            rcases List.mem_append.mp hp0_mem with hp0_qs | hp0_sg
            · exact ⟨p0, hp0_qs, hp0_lt, heqv⟩
            · rw [List.mem_singleton] at hp0_sg
              subst hp0_sg
              obtain ⟨q0, hq0_in, hq0_lt, heqv_s⟩ := (ih_vis ⟨startNd, hstart_lt⟩).mp hstart_in_vis
              exact ⟨q0, hq0_in, hq0_lt, Relation.EqvGen.trans _ _ _ heqv heqv_s⟩

    obtain ⟨hVisO_nd, hVisO_lt, hVisO_iff_raw, hmRaw_pairs, hmRaw_flat_nd, hmRaw_flat_mem⟩ :=
      h_open_fold_inv openPairs h_op_nd (fun _ h => h)
    set visOpen := (openPairs.foldl stepOpen ([], [])).1
    set mNewRaw := (openPairs.foldl stepOpen ([], [])).2

    have hmNew_eq : sm.mNew = khSortPairsNat mNewRaw := rfl
    have hmNew_perm : sm.mNew.Perm mNewRaw := by
      rw [hmNew_eq]; exact h_sortPairs_perm mNewRaw

    have hB4 : IsBipartiteMatching bNew col' sm.mNew := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hmNew_eq]
        exact (h_sortPairs_idem mNewRaw).symm
      · have hflat_perm : (sm.mNew.flatMap (fun p => [p.1, p.2])).Perm
            (mNewRaw.flatMap (fun p => [p.1, p.2])) := h_perm_flatMap2 hmNew_perm
        have hflat_nd : (sm.mNew.flatMap (fun p => [p.1, p.2])).Nodup :=
          hflat_perm.nodup_iff.mpr hmRaw_flat_nd
        have hs_nd : (sortNatList (sm.mNew.flatMap (fun p => [p.1, p.2]))).Nodup :=
          (h_sort_perm _).nodup_iff.mpr hflat_nd
        have hs_pw : List.Pairwise (· < ·) (sortNatList (sm.mNew.flatMap (fun p => [p.1, p.2]))) :=
          h_le_nodup_lt _ (h_sort_sorted _) hs_nd
        apply h_strict_eq _ _ hs_pw hBip1.1
        intro a
        rw [(h_sort_perm _).mem_iff, hflat_perm.mem_iff, hmRaw_flat_mem a]
        constructor
        · exact fun h => h.1
        · intro haB
          refine ⟨haB, ?_⟩
          obtain ⟨ha_op, ha_lt, _, _⟩ := hA7 a haB
          exact (hVisO_iff_raw ⟨ndOfLbl a, ha_lt⟩).mpr
            ⟨(a, ndOfLbl a), ha_op, ha_lt, Relation.EqvGen.refl _⟩
      · intro p hp
        have hp_raw : p ∈ mNewRaw := hmNew_perm.subset hp
        exact ⟨(hmRaw_pairs p hp_raw).1, (hmRaw_pairs p hp_raw).2.1⟩

    obtain ⟨_, _, _, _, hM_spec_new, _, _⟩ := hMG.2 bNew col' hBip1
    obtain ⟨_, _, _, hPairs_new, hPart_new⟩ := hM_spec_new sm.mNew hB4

    have h_tau_outside : ∀ nd < nNodes, nd ∉ openNds → τ nd = γ nd := by
      intro nd hnd_lt hnd_nop
      have hg_some := (h_gamma_closed nd hnd_lt hnd_nop).1
      dsimp only [τ, γ, glueAdj] at hg_some ⊢
      unfold chdClosePartner
      rcases hcp : chdCrossingPorts B c with ⟨gs0, ops0⟩
      have hgs0 : glues = gs0 := by dsimp [glues]; rw [hcp]
      dsimp only
      rw [← hgs0]
      cases hfind : glues.find? (fun p => Nat.beq p.1 nd || Nat.beq p.2 nd) with
      | none => rw [hfind] at hg_some; cases hg_some
      | some pr =>
        rcases pr with ⟨n1, n2⟩
        rfl

    have h_tau_open : ∀ lbl ∈ bNew, τ (ndOfLbl lbl) = ndOfLbl (khPartner sm.mNew lbl) := by
      intro lbl hlbl
      obtain ⟨hlbl_op, _, hlbl_in_op, _⟩ := hA7 lbl hlbl
      have hg_none := h_glue_none (ndOfLbl lbl) (Or.inl hlbl_in_op)
      obtain ⟨_, _, _, hfind_snd⟩ := h_op_spec (lbl, ndOfLbl lbl) hlbl_op
      have hlbl'_B : khPartner sm.mNew lbl ∈ bNew := (hPart_new lbl hlbl).1
      obtain ⟨hlbl'_op, _, _, _⟩ := hA7 (khPartner sm.mNew lbl) hlbl'_B
      obtain ⟨_, _, hfind_fst', _⟩ := h_op_spec (khPartner sm.mNew lbl, ndOfLbl (khPartner sm.mNew lbl)) hlbl'_op
      dsimp only [τ]
      unfold chdClosePartner
      rcases hcp : chdCrossingPorts B c with ⟨gs0, ops0⟩
      have hgs0 : glues = gs0 := by dsimp [glues]; rw [hcp]
      have hops0 : openPairs = ops0 := by dsimp [openPairs]; rw [hcp]
      dsimp only
      rw [← hgs0, ← hops0]
      dsimp only at hg_none hfind_snd hfind_fst'
      rw [hg_none]
      dsimp only
      rw [hfind_snd]
      dsimp only [Option.map_some, Option.getD_some]
      rw [hfind_fst']
      rfl

    have hB8 : ∀ nd < nNodes, τ nd < nNodes ∧ τ (τ nd) = nd ∧ τ nd ≠ nd ∧
        chdNodeCol B col s (τ nd) = !chdNodeCol B col s nd := by
      intro nd hnd
      by_cases hop : nd ∈ openNds
      · obtain ⟨lbl, hlbl_B, hlbl_eq⟩ := hA9 nd hop
        have hnd_eq : ndOfLbl lbl = nd := hlbl_eq
        rw [← hnd_eq]
        obtain ⟨hlbl'_B, hlbl'_ne, hlbl'_inv, hlbl'_col, _⟩ := hPart_new lbl hlbl_B
        have htau1 := h_tau_open lbl hlbl_B
        have htau2 := h_tau_open (khPartner sm.mNew lbl) hlbl'_B
        rw [hlbl'_inv] at htau2
        obtain ⟨_, hnd'_lt, _, hnd'_col⟩ := hA7 (khPartner sm.mNew lbl) hlbl'_B
        obtain ⟨_, _, _, hnd_col⟩ := hA7 lbl hlbl_B
        rw [htau1]
        refine ⟨hnd'_lt, htau2, ?_, ?_⟩
        · intro heq
          exact hlbl'_ne (hA8 _ hlbl'_B _ hlbl_B heq)
        · rw [← hnd'_col, hlbl'_col, hnd_col]
      · obtain ⟨_, hgam_lt, hgam_nop, _, hgam_inv, hgam_ne, hgam_col⟩ :=
          h_gamma_closed nd hnd hop
        have htau1 := h_tau_outside nd hnd hop
        have htau2 := h_tau_outside (γ nd) hgam_lt hgam_nop
        rw [htau1]
        exact ⟨hgam_lt, htau2.trans hgam_inv, hgam_ne, hgam_col⟩

    have h_partner_eqv : ∀ lbl ∈ bNew, ∀ (h₁ : ndOfLbl lbl < nNodes)
        (h₂ : ndOfLbl (khPartner sm.mNew lbl) < nNodes),
        Relation.EqvGen R_sm ⟨ndOfLbl lbl, h₁⟩ ⟨ndOfLbl (khPartner sm.mNew lbl), h₂⟩ := by
      intro lbl hlbl h₁ h₂
      obtain ⟨_, _, _, _, ⟨idx, hidx_mem, _⟩⟩ := hPart_new lbl hlbl
      set pair := sm.mNew[idx.val]'idx.isLt
      have hp_in : pair ∈ sm.mNew := List.getElem_mem idx.isLt
      have hp_raw : pair ∈ mNewRaw := hmNew_perm.subset hp_in
      obtain ⟨_, _, _, _, h1_p, h2_p, heqv_p⟩ := hmRaw_pairs pair hp_raw
      obtain ⟨_, _, _, _, hp1_part, hp2_part⟩ := hPairs_new pair hp_in
      rcases hidx_mem with hp1_eq | hp2_eq
      · have hpart_eq : khPartner sm.mNew lbl = pair.2 := by rw [← hp1_eq, hp1_part]
        have hf1 : (⟨ndOfLbl lbl, h₁⟩ : Fin nNodes) = ⟨ndOfLbl pair.1, h1_p⟩ :=
          Fin.ext (congrArg ndOfLbl hp1_eq.symm)
        have hf2 : (⟨ndOfLbl (khPartner sm.mNew lbl), h₂⟩ : Fin nNodes) = ⟨ndOfLbl pair.2, h2_p⟩ :=
          Fin.ext (congrArg ndOfLbl hpart_eq)
        rw [hf1, hf2]
        exact heqv_p
      · have hpart_eq : khPartner sm.mNew lbl = pair.1 := by rw [← hp2_eq, hp2_part]
        have hf1 : (⟨ndOfLbl lbl, h₁⟩ : Fin nNodes) = ⟨ndOfLbl pair.2, h2_p⟩ :=
          Fin.ext (congrArg ndOfLbl hp2_eq.symm)
        have hf2 : (⟨ndOfLbl (khPartner sm.mNew lbl), h₂⟩ : Fin nNodes) = ⟨ndOfLbl pair.1, h1_p⟩ :=
          Fin.ext (congrArg ndOfLbl hpart_eq)
        rw [hf1, hf2]
        exact Relation.EqvGen.symm _ _ heqv_p

    have hB13 : ∀ lbl ∈ bNew, ∀ lbl' ∈ bNew, ∀ (h₁ : ndOfLbl lbl < nNodes) (h₂ : ndOfLbl lbl' < nNodes),
        Relation.EqvGen R_sm ⟨ndOfLbl lbl, h₁⟩ ⟨ndOfLbl lbl', h₂⟩ ↔
          lbl' = lbl ∨ lbl' = khPartner sm.mNew lbl := by
      intro lbl hlbl lbl' hlbl' h₁ h₂
      constructor
      · intro heqv
        have hop_lbl : ndOfLbl lbl ∈ openNds := (hA7 lbl hlbl).2.2.1
        obtain ⟨L, _, _, _, _, _, _, _, _, _, _, _, _, _, hW_op_iff, hW_eqv, _⟩ :=
          h_open_walk_spec (ndOfLbl lbl) hop_lbl h₁
        set endNd := μ (((fun nd => γ (μ nd))^[L]) (ndOfLbl lbl))
        obtain ⟨hlbl''_B, hlbl''_ne, _, _, _⟩ := hPart_new lbl hlbl
        have h_part_lt : ndOfLbl (khPartner sm.mNew lbl) < nNodes := (hA7 _ hlbl''_B).2.1
        have h_part_op : ndOfLbl (khPartner sm.mNew lbl) ∈ openNds := (hA7 _ hlbl''_B).2.2.1
        have heqv_part := h_partner_eqv lbl hlbl h₁ h_part_lt
        have h_part_in_W := (hW_eqv ⟨ndOfLbl (khPartner sm.mNew lbl), h_part_lt⟩).mpr heqv_part
        have hend_eq_part : endNd = ndOfLbl (khPartner sm.mNew lbl) := by
          rcases (hW_op_iff _ h_part_in_W).mp h_part_op with hsame | hend
          · exact absurd (hA8 _ hlbl''_B _ hlbl hsame) hlbl''_ne
          · exact hend.symm
        have hlbl'_in_W := (hW_eqv ⟨ndOfLbl lbl', h₂⟩).mpr heqv
        have hlbl'_op : ndOfLbl lbl' ∈ openNds := (hA7 lbl' hlbl').2.2.1
        rcases (hW_op_iff _ hlbl'_in_W).mp hlbl'_op with hsame | hend
        · exact Or.inl (hA8 lbl' hlbl' lbl hlbl hsame)
        · change ndOfLbl lbl' = endNd at hend
          rw [hend_eq_part] at hend
          exact Or.inr (hA8 lbl' hlbl' _ hlbl''_B hend)
      · rintro (rfl | rfl)
        · exact Relation.EqvGen.refl _
        · exact h_partner_eqv lbl hlbl h₁ h₂

    have hB15 : ∀ lbl ∈ bNew, col' lbl = true →
        ∃ L : ℕ,
          (∀ t ≤ L, μ ((step^[t]) (ndOfLbl lbl)) ∈ openNds ↔ t = L) ∧
          μ ((step^[L]) (ndOfLbl lbl)) = ndOfLbl (khPartner sm.mNew lbl) ∧
          (step^[L + 1]) (ndOfLbl lbl) = ndOfLbl lbl ∧
          (∀ (h₀ : ndOfLbl lbl < nNodes) (v : Fin nNodes),
            chdNodeCol B col s v.val = true →
            (Relation.EqvGen R_sm ⟨ndOfLbl lbl, h₀⟩ v ↔ ∃ t ≤ L, (step^[t]) (ndOfLbl lbl) = v.val)) := by
      intro lbl hlbl hcol_true
      obtain ⟨_, hu₀_lt, hu₀_op, hu₀_col_eq⟩ := hA7 lbl hlbl
      have hu₀_col : chdNodeCol B col s (ndOfLbl lbl) = true := hu₀_col_eq.symm.trans hcol_true
      obtain ⟨L, _, _, hend_op, _, _, _, hL_min, h_step_le, _, _, _, _, he_in_W, hW_op_iff, hW_eqv, hW_uv⟩ :=
        h_open_walk_spec (ndOfLbl lbl) hu₀_op hu₀_lt
      let uSeq : ℕ → ℕ := fun t => (rawStep^[t]) (ndOfLbl lbl)
      let vSeq : ℕ → ℕ := fun t => μ (uSeq t)
      have h_iter_eq : ∀ t ≤ L, (step^[t]) (ndOfLbl lbl) = uSeq t := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t ih =>
          intro ht
          rw [Function.iterate_succ_apply', ih (by omega)]
          dsimp only [step, uSeq, rawStep]
          rw [Function.iterate_succ_apply']
          have hvt_lt : vSeq t < nNodes := (h_step_le t (by omega)).2.1
          have hvt_nop : vSeq t ∉ openNds := hL_min t (by omega)
          exact h_tau_outside (vSeq t) hvt_lt hvt_nop
      obtain ⟨hlbl'_B, hlbl'_ne, hlbl'_inv, _, _⟩ := hPart_new lbl hlbl
      have h_part_lt : ndOfLbl (khPartner sm.mNew lbl) < nNodes := (hA7 _ hlbl'_B).2.1
      have h_part_op : ndOfLbl (khPartner sm.mNew lbl) ∈ openNds := (hA7 _ hlbl'_B).2.2.1
      have h_part_in_W := (hW_eqv ⟨ndOfLbl (khPartner sm.mNew lbl), h_part_lt⟩).mpr
        (h_partner_eqv lbl hlbl hu₀_lt h_part_lt)
      have hend_eq_part : vSeq L = ndOfLbl (khPartner sm.mNew lbl) := by
        rcases (hW_op_iff _ h_part_in_W).mp h_part_op with hsame | hend
        · exact absurd (hA8 _ hlbl'_B _ hlbl hsame) hlbl'_ne
        · exact hend.symm
      refine ⟨L, ?_, ?_, ?_, ?_⟩
      · intro t ht
        rw [h_iter_eq t ht]
        change vSeq t ∈ openNds ↔ t = L
        constructor
        · intro hin
          by_contra hne
          exact hL_min t (by omega) hin
        · rintro rfl
          exact hend_op
      · rw [h_iter_eq L (le_refl L)]
        exact hend_eq_part
      · rw [Function.iterate_succ_apply', h_iter_eq L (le_refl L)]
        change τ (vSeq L) = ndOfLbl lbl
        rw [hend_eq_part, h_tau_open _ hlbl'_B, hlbl'_inv]
      · intro h₀ v hv_col
        have hfin0 : (⟨ndOfLbl lbl, h₀⟩ : Fin nNodes) = ⟨ndOfLbl lbl, hu₀_lt⟩ := rfl
        rw [hfin0, ← hW_eqv v, hW_uv v]
        constructor
        · rintro ⟨t, htL, hvu | hvv⟩
          · exact ⟨t, htL, (h_iter_eq t htL).trans hvu.symm⟩
          · exfalso
            have hvc := (h_step_le t htL).2.2.2
            rw [hu₀_col, ← hvv, hv_col] at hvc
            cases hvc
        · rintro ⟨t, htL, hstep_eq⟩
          exact ⟨t, htL, Or.inl (hstep_eq.symm.trans (h_iter_eq t htL))⟩

    have hVisO_iff : ∀ u : Fin nNodes, u.val ∈ visOpen ↔
        ∃ lbl ∈ bNew, ∃ h : ndOfLbl lbl < nNodes, Relation.EqvGen R_sm u ⟨ndOfLbl lbl, h⟩ := by
      intro u
      rw [hVisO_iff_raw u]
      constructor
      · rintro ⟨⟨lbl, nd⟩, hp_op, hp_lt, heqv⟩
        obtain ⟨hlbl_B, hnd_eq, _, _⟩ := h_op_spec (lbl, nd) hp_op
        have h_lt : ndOfLbl lbl < nNodes := hnd_eq ▸ hp_lt
        have hfin : (⟨nd, hp_lt⟩ : Fin nNodes) = ⟨ndOfLbl lbl, h_lt⟩ := Fin.ext hnd_eq
        rw [hfin] at heqv
        exact ⟨lbl, hlbl_B, h_lt, heqv⟩
      · rintro ⟨lbl, hlbl_B, h_lt, heqv⟩
        exact ⟨(lbl, ndOfLbl lbl), (hA7 lbl hlbl_B).1, h_lt, heqv⟩

    have h_visO_closed : ∀ u z : Fin nNodes, u.val ∉ visOpen → Relation.EqvGen R_sm u z →
        z.val ∉ visOpen ∧ z.val ∉ openNds := by
      intro u z hu_not heqv
      have hz_not_vis : z.val ∉ visOpen := by
        intro hz_in
        obtain ⟨lbl, hlbl_B, h_lt, heqv_z⟩ := (hVisO_iff z).mp hz_in
        exact hu_not ((hVisO_iff u).mpr ⟨lbl, hlbl_B, h_lt, Relation.EqvGen.trans _ _ _ heqv heqv_z⟩)
      have hz_not_op : z.val ∉ openNds := by
        intro hz_op
        obtain ⟨lbl, hlbl_B, hnd_eq_raw⟩ := hA9 z.val hz_op
        have hnd_eq : ndOfLbl lbl = z.val := hnd_eq_raw
        have h_lt : ndOfLbl lbl < nNodes := hnd_eq.symm ▸ z.isLt
        have hfin : z = ⟨ndOfLbl lbl, h_lt⟩ := Fin.ext hnd_eq.symm
        rw [hfin] at heqv
        exact hu_not ((hVisO_iff u).mpr ⟨lbl, hlbl_B, h_lt, heqv⟩)
      exact ⟨hz_not_vis, hz_not_op⟩

    have h_step_lt : ∀ x < nNodes, step x < nNodes :=
      fun x hx => (hB8 (μ x) (hB5 x hx).1).1

    have h_step_inj : ∀ a < nNodes, ∀ b < nNodes, step a = step b → a = b := by
      intro a ha b hb heq
      have h1 : μ (τ (step a)) = a := by
        dsimp only [step]
        rw [(hB8 (μ a) (hB5 a ha).1).2.1, (hB5 a ha).2.1]
      have h2 : μ (τ (step b)) = b := by
        dsimp only [step]
        rw [(hB8 (μ b) (hB5 b hb).1).2.1, (hB5 b hb).2.1]
      rw [← h1, ← h2, heq]

    have h_step_iter_lt : ∀ k : ℕ, ∀ x < nNodes, (step^[k]) x < nNodes := by
      intro k
      induction k with
      | zero => intro x hx; exact hx
      | succ k ih =>
        intro x hx
        rw [Function.iterate_succ_apply]
        exact ih (step x) (h_step_lt x hx)

    have h_step_iter_inj : ∀ k : ℕ, ∀ a < nNodes, ∀ b < nNodes,
        (step^[k]) a = (step^[k]) b → a = b := by
      intro k
      induction k with
      | zero => intro a _ b _ h; exact h
      | succ k ih =>
        intro a ha b hb h
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
        exact h_step_inj a ha b hb (ih (step a) (h_step_lt a ha) (step b) (h_step_lt b hb) h)

    let compOf (nd : ℕ) : List ℕ := sortNatList (khWalkLoopAux μ glueAdj (nNodes + 1) nd [])

    have h_closed_orbit : ∀ u : Fin nNodes, u.val ∉ visOpen →
        (∀ t : ℕ, Relation.EqvGen R_sm u ⟨(step^[t]) u.val, h_step_iter_lt t u.val u.isLt⟩) ∧
        compOf u.val ≠ [] ∧
        u.val ∈ compOf u.val ∧
        List.Pairwise (· < ·) (compOf u.val) ∧
        (∀ x ∈ compOf u.val, x < nNodes ∧ x ∉ openNds ∧ x ∉ visOpen) ∧
        (∃ x ∈ compOf u.val, chdNodeCol B col s x = true) ∧
        (∀ z : Fin nNodes, z.val ∈ compOf u.val ↔ Relation.EqvGen R_sm u z) ∧
        (∃ P : ℕ, 1 ≤ P ∧
          ∀ z : Fin nNodes, Relation.EqvGen R_sm u z ↔
            ∃ k < P, z.val = (step^[k]) u.val ∨ z.val = μ ((step^[k]) u.val)) := by
      intro u hu_not_vis
      let xSeq : ℕ → ℕ := fun t => (step^[t]) u.val
      let ySeq : ℕ → ℕ := fun t => μ (xSeq t)
      let accSeq : ℕ → List ℕ := fun m => Nat.rec [] (fun k acc => xSeq k :: ySeq k :: acc) m
      have hx_lt : ∀ t : ℕ, xSeq t < nNodes := fun t => h_step_iter_lt t u.val u.isLt
      have hy_lt : ∀ t : ℕ, ySeq t < nNodes := fun t => (hB5 (xSeq t) (hx_lt t)).1
      have hx_succ : ∀ t : ℕ, xSeq (t + 1) = τ (ySeq t) :=
        fun t => Function.iterate_succ_apply' step t u.val

      have h_acc_mem : ∀ m x : ℕ, x ∈ accSeq m ↔ ∃ k < m, x = xSeq k ∨ x = ySeq k := by
        intro m
        induction m with
        | zero => intro x; simp [accSeq]
        | succ m ih =>
          intro x
          change x ∈ xSeq m :: ySeq m :: accSeq m ↔ _
          rw [List.mem_cons, List.mem_cons, ih x]
          constructor
          · rintro (rfl | rfl | ⟨k, hk, hkx⟩)
            · exact ⟨m, Nat.lt_succ_self m, Or.inl rfl⟩
            · exact ⟨m, Nat.lt_succ_self m, Or.inr rfl⟩
            · exact ⟨k, Nat.lt_succ_of_lt hk, hkx⟩
          · rintro ⟨k, hk, hkx⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact Or.inr (Or.inr ⟨k, hlt, hkx⟩)
            · rcases hkx with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)

      have h_seq_props : ∀ t : ℕ,
          Relation.EqvGen R_sm u ⟨xSeq t, hx_lt t⟩ ∧
          Relation.EqvGen R_sm u ⟨ySeq t, hy_lt t⟩ ∧
          chdNodeCol B col s (xSeq t) = chdNodeCol B col s u.val ∧
          chdNodeCol B col s (ySeq t) = !chdNodeCol B col s u.val := by
        intro t
        induction t with
        | zero =>
          refine ⟨Relation.EqvGen.refl u, Relation.EqvGen.rel _ _ (Or.inl rfl),
            rfl, (hB5 u.val u.isLt).2.2.2⟩
        | succ t ih =>
          obtain ⟨_, heqv_y, _, hy_col⟩ := ih
          have hy_nop : ySeq t ∉ openNds := (h_visO_closed u ⟨ySeq t, hy_lt t⟩ hu_not_vis heqv_y).2
          have htau_eq := h_tau_outside (ySeq t) (hy_lt t) hy_nop
          have hy_gl := (h_gamma_closed (ySeq t) (hy_lt t) hy_nop).2.2.2.1
          rw [← htau_eq] at hy_gl
          have heqv_x1 : Relation.EqvGen R_sm u ⟨xSeq (t + 1), hx_lt (t + 1)⟩ := by
            apply Relation.EqvGen.trans _ ⟨ySeq t, hy_lt t⟩ _ heqv_y
            refine Relation.EqvGen.rel _ _ ?_
            dsimp only [R_sm]
            rw [hx_succ]
            exact Or.inr hy_gl
          have hx1_col : chdNodeCol B col s (xSeq (t + 1)) = chdNodeCol B col s u.val := by
            rw [hx_succ, (hB8 (ySeq t) (hy_lt t)).2.2.2, hy_col, Bool.not_not]
          have heqv_y1 : Relation.EqvGen R_sm u ⟨ySeq (t + 1), hy_lt (t + 1)⟩ :=
            Relation.EqvGen.trans _ ⟨xSeq (t + 1), hx_lt (t + 1)⟩ _ heqv_x1
              (Relation.EqvGen.rel _ _ (Or.inl rfl))
          have hy1_col : chdNodeCol B col s (ySeq (t + 1)) = !chdNodeCol B col s u.val := by
            dsimp only [ySeq]
            rw [(hB5 (xSeq (t + 1)) (hx_lt (t + 1))).2.2.2, hx1_col]
          exact ⟨heqv_x1, heqv_y1, hx1_col, hy1_col⟩

      have h_xy_ne : ∀ a b : ℕ, xSeq a ≠ ySeq b := by
        intro a b heq
        have hca := (h_seq_props a).2.2.1
        have hcb := (h_seq_props b).2.2.2
        rw [heq, hcb] at hca
        generalize chdNodeCol B col s u.val = cb at hca
        cases cb <;> cases hca

      have hex_per_lt : ∃ p : ℕ, p ≤ nNodes ∧ (1 ≤ p ∧ xSeq p = u.val) := by
        let g : Fin (nNodes + 1) → Fin nNodes := fun i => ⟨xSeq i.val, hx_lt i.val⟩
        have hcard : Fintype.card (Fin nNodes) < Fintype.card (Fin (nNodes + 1)) := by simp
        obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
        have hx_eq : xSeq i.val = xSeq j.val := congrArg Fin.val hij_eq
        have hij_val : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hij_val with hlt | hgt
        · refine ⟨j.val - i.val, by omega, by omega, ?_⟩
          have hj_split : j.val = i.val + (j.val - i.val) := by omega
          dsimp only [xSeq] at hx_eq ⊢
          rw [hj_split, Function.iterate_add_apply] at hx_eq
          exact (h_step_iter_inj i.val u.val u.isLt ((step^[j.val - i.val]) u.val)
            (hx_lt (j.val - i.val)) hx_eq).symm
        · refine ⟨i.val - j.val, by omega, by omega, ?_⟩
          have hi_split : i.val = j.val + (i.val - j.val) := by omega
          dsimp only [xSeq] at hx_eq ⊢
          rw [hi_split, Function.iterate_add_apply] at hx_eq
          exact h_step_iter_inj j.val ((step^[i.val - j.val]) u.val) (hx_lt (i.val - j.val))
            u.val u.isLt hx_eq

      obtain ⟨p₀, hp₀_le, hp₀_spec⟩ := hex_per_lt
      have hex_per : ∃ p : ℕ, 1 ≤ p ∧ xSeq p = u.val := ⟨p₀, hp₀_spec⟩
      let P : ℕ := Nat.find hex_per
      obtain ⟨hP_pos_raw, hP_eq_raw⟩ := Nat.find_spec hex_per
      have hP_pos : 1 ≤ P := hP_pos_raw
      have hP_eq : xSeq P = u.val := hP_eq_raw
      have hP_le : P ≤ nNodes := le_trans (Nat.find_min' hex_per hp₀_spec) hp₀_le

      have hx_inj_P : ∀ a b : ℕ, a < b → b < P → xSeq a ≠ xSeq b := by
        intro a b hab hbP heq
        have hb_split : b = a + (b - a) := by omega
        dsimp only [xSeq] at heq
        rw [hb_split, Function.iterate_add_apply] at heq
        have hper_ba : xSeq (b - a) = u.val :=
          (h_step_iter_inj a u.val u.isLt ((step^[b - a]) u.val) (hx_lt (b - a)) heq).symm
        exact Nat.find_min hex_per (by omega : b - a < P) ⟨by omega, hper_ba⟩

      have h_loop_down : ∀ d ≤ P, ∀ fuel : ℕ, d + 1 ≤ fuel →
          khWalkLoopAux μ glueAdj fuel (xSeq (P - d)) (accSeq (P - d)) = accSeq P := by
        intro d
        induction d with
        | zero =>
          intro _ fuel hfuel
          obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
          simp only [Nat.sub_zero]
          unfold khWalkLoopAux
          have hmem_P : khNatMem (xSeq P) (accSeq P) = true := by
            rw [h_khNatMem, hP_eq, h_acc_mem P]
            exact ⟨0, by omega, Or.inl rfl⟩
          simp [hmem_P]
        | succ d ih =>
          intro hdP fuel hfuel
          obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
          set t := P - (d + 1)
          have ht_lt : t < P := by omega
          have ht_succ : t + 1 = P - d := by omega
          have hnot_mem : khNatMem (xSeq t) (accSeq t) = false := by
            cases hm : khNatMem (xSeq t) (accSeq t)
            · rfl
            · exfalso
              obtain ⟨k, hkt, hkx | hky⟩ := (h_acc_mem t (xSeq t)).mp ((h_khNatMem _ _).mp hm)
              · exact hx_inj_P k t hkt ht_lt hkx.symm
              · exact h_xy_ne t k hky
          have hy_nop : ySeq t ∉ openNds :=
            (h_visO_closed u ⟨ySeq t, hy_lt t⟩ hu_not_vis (h_seq_props t).2.1).2
          have hg_some : glueAdj (ySeq t) = some (xSeq (P - d)) := by
            rw [← ht_succ, hx_succ, h_tau_outside (ySeq t) (hy_lt t) hy_nop]
            exact (h_gamma_closed (ySeq t) (hy_lt t) hy_nop).1
          unfold khWalkLoopAux
          rw [hnot_mem]
          simp only [Bool.false_eq_true, ↓reduceIte]
          change (match glueAdj (ySeq t) with
            | none => accSeq (t + 1)
            | some nxtG => khWalkLoopAux μ glueAdj f' nxtG (accSeq (t + 1))) = _
          rw [hg_some, ht_succ]
          exact ih (by omega) f' (by omega)

      have h_loop_eval : khWalkLoopAux μ glueAdj (nNodes + 1) u.val [] = accSeq P := by
        have h0 := h_loop_down P (le_refl P) (nNodes + 1) (by omega)
        simp only [Nat.sub_self] at h0
        exact h0

      have h_acc_nd : ∀ m ≤ P, (accSeq m).Nodup := by
        intro m
        induction m with
        | zero => intro _; simp [accSeq]
        | succ m ih =>
          intro hmP
          change (xSeq m :: ySeq m :: accSeq m).Nodup
          rw [List.nodup_cons, List.nodup_cons]
          refine ⟨?_, ?_, ih (by omega)⟩
          · rw [List.mem_cons, h_acc_mem m]
            rintro (heq | ⟨k, hk, hkx | hky⟩)
            · exact h_xy_ne m m heq
            · exact hx_inj_P k m hk hmP hkx.symm
            · exact h_xy_ne m k hky
          · rw [h_acc_mem m]
            rintro ⟨k, hk, hkx | hky⟩
            · exact h_xy_ne k m hkx.symm
            · have hx_eq : xSeq k = xSeq m := by
                rw [← (hB5 (xSeq k) (hx_lt k)).2.1, ← (hB5 (xSeq m) (hx_lt m)).2.1]
                exact congrArg μ hky.symm
              exact hx_inj_P k m hk hmP hx_eq

      have hcomp_perm : (compOf u.val).Perm (accSeq P) := by
        dsimp only [compOf]
        rw [h_loop_eval]
        exact h_sort_perm (accSeq P)

      have hcomp_mem : ∀ x : ℕ, x ∈ compOf u.val ↔ ∃ k < P, x = xSeq k ∨ x = ySeq k :=
        fun x => hcomp_perm.mem_iff.trans (h_acc_mem P x)

      have hu_in_comp : u.val ∈ compOf u.val := (hcomp_mem u.val).mpr ⟨0, hP_pos, Or.inl rfl⟩

      have hcomp_closed : ∀ x y : Fin nNodes, x.val ∈ compOf u.val → R_sm x y → y.val ∈ compOf u.val := by
        intro x y hx hxy
        rw [hcomp_mem] at hx ⊢
        obtain ⟨k, hkP, hxx | hxy_s⟩ := hx
        · rcases hxy with hmu | hg1 | hg2
          · exact ⟨k, hkP, Or.inr (by rw [← hmu, hxx])⟩
          · obtain ⟨_, _, hx_nop, _, _, hgam_x, _⟩ := h_glue_edge x.val y.val (Or.inl hg1)
            have htau_x : y.val = τ x.val := by
              rw [h_tau_outside x.val x.isLt hx_nop, hgam_x]
            by_cases hk0 : k = 0
            · have hy_eq : y.val = ySeq (P - 1) := by
                have hP_sub : (P - 1) + 1 = P := by omega
                rw [htau_x, hxx, hk0]
                change τ u.val = ySeq (P - 1)
                have hxP1 : u.val = τ (ySeq (P - 1)) := by
                  rw [← hP_eq]
                  conv_lhs => rw [← hP_sub]
                  exact hx_succ (P - 1)
                rw [hxP1, (hB8 (ySeq (P - 1)) (hy_lt (P - 1))).2.1]
              exact ⟨P - 1, by omega, Or.inr hy_eq⟩
            · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
              have hy_eq : y.val = ySeq k' := by
                rw [htau_x, hxx, hx_succ k', (hB8 (ySeq k') (hy_lt k')).2.1]
              exact ⟨k', by omega, Or.inr hy_eq⟩
          · obtain ⟨_, _, hx_nop, _, _, hgam_x, _⟩ := h_glue_edge x.val y.val (Or.inr hg2)
            have htau_x : y.val = τ x.val := by
              rw [h_tau_outside x.val x.isLt hx_nop, hgam_x]
            by_cases hk0 : k = 0
            · have hy_eq : y.val = ySeq (P - 1) := by
                have hP_sub : (P - 1) + 1 = P := by omega
                rw [htau_x, hxx, hk0]
                change τ u.val = ySeq (P - 1)
                have hxP1 : u.val = τ (ySeq (P - 1)) := by
                  rw [← hP_eq]
                  conv_lhs => rw [← hP_sub]
                  exact hx_succ (P - 1)
                rw [hxP1, (hB8 (ySeq (P - 1)) (hy_lt (P - 1))).2.1]
              exact ⟨P - 1, by omega, Or.inr hy_eq⟩
            · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
              have hy_eq : y.val = ySeq k' := by
                rw [htau_x, hxx, hx_succ k', (hB8 (ySeq k') (hy_lt k')).2.1]
              exact ⟨k', by omega, Or.inr hy_eq⟩
        · rcases hxy with hmu | hg1 | hg2
          · have hy_eq : y.val = xSeq k := by
              rw [← hmu, hxy_s, (hB5 (xSeq k) (hx_lt k)).2.1]
            exact ⟨k, hkP, Or.inl hy_eq⟩
          · obtain ⟨_, _, hx_nop, _, _, hgam_x, _⟩ := h_glue_edge x.val y.val (Or.inl hg1)
            have hy_eq : y.val = xSeq (k + 1) := by
              rw [hx_succ k, h_tau_outside (ySeq k) (hy_lt k) (hxy_s ▸ hx_nop), ← hxy_s, hgam_x]
            by_cases hk1 : k + 1 < P
            · exact ⟨k + 1, hk1, Or.inl hy_eq⟩
            · have hkP_eq : k + 1 = P := by omega
              rw [hkP_eq, hP_eq] at hy_eq
              exact ⟨0, hP_pos, Or.inl hy_eq⟩
          · obtain ⟨_, _, hx_nop, _, _, hgam_x, _⟩ := h_glue_edge x.val y.val (Or.inr hg2)
            have hy_eq : y.val = xSeq (k + 1) := by
              rw [hx_succ k, h_tau_outside (ySeq k) (hy_lt k) (hxy_s ▸ hx_nop), ← hxy_s, hgam_x]
            by_cases hk1 : k + 1 < P
            · exact ⟨k + 1, hk1, Or.inl hy_eq⟩
            · have hkP_eq : k + 1 = P := by omega
              rw [hkP_eq, hP_eq] at hy_eq
              exact ⟨0, hP_pos, Or.inl hy_eq⟩

      have hcomp_eqv : ∀ z : Fin nNodes, z.val ∈ compOf u.val ↔ Relation.EqvGen R_sm u z := by
        intro z
        constructor
        · intro hz
          obtain ⟨k, _, hzx | hzy⟩ := (hcomp_mem z.val).mp hz
          · have hfin : (⟨xSeq k, hx_lt k⟩ : Fin nNodes) = z := Fin.ext hzx.symm
            rw [← hfin]; exact (h_seq_props k).1
          · have hfin : (⟨ySeq k, hy_lt k⟩ : Fin nNodes) = z := Fin.ext hzy.symm
            rw [← hfin]; exact (h_seq_props k).2.1
        · intro heqv
          have h_iff : ∀ a b : Fin nNodes, Relation.EqvGen R_sm a b →
              (a.val ∈ compOf u.val ↔ b.val ∈ compOf u.val) := by
            intro a b hab
            induction hab with
            | rel x y hxy =>
              exact ⟨fun hx => hcomp_closed x y hx hxy,
                fun hy => hcomp_closed y x hy (hR_symm x y hxy)⟩
            | refl x => exact Iff.rfl
            | symm x y _ ih => exact ih.symm
            | trans x y w _ _ ih1 ih2 => exact ih1.trans ih2
          exact (h_iff u z heqv).mp hu_in_comp

      refine ⟨fun t => (h_seq_props t).1, ?_, hu_in_comp, ?_, ?_, ?_, hcomp_eqv, P, hP_pos, ?_⟩
      · intro hnil; rw [hnil] at hu_in_comp; cases hu_in_comp
      · exact h_le_nodup_lt _ (h_sort_sorted _) (hcomp_perm.nodup_iff.mpr (h_acc_nd P (le_refl P)))
      · intro x hx
        have hx_nNodes : x < nNodes := by
          obtain ⟨k, _, rfl | rfl⟩ := (hcomp_mem x).mp hx
          · exact hx_lt k
          · exact hy_lt k
        have heqv_x := (hcomp_eqv ⟨x, hx_nNodes⟩).mp hx
        obtain ⟨hx_not_vis, hx_not_op⟩ := h_visO_closed u ⟨x, hx_nNodes⟩ hu_not_vis heqv_x
        exact ⟨hx_nNodes, hx_not_op, hx_not_vis⟩
      · cases hcu : chdNodeCol B col s u.val
        · refine ⟨ySeq 0, (hcomp_mem (ySeq 0)).mpr ⟨0, hP_pos, Or.inr rfl⟩, ?_⟩
          rw [(h_seq_props 0).2.2.2, hcu]; rfl
        · exact ⟨u.val, hu_in_comp, hcu⟩
      · intro z
        rw [← hcomp_eqv z, hcomp_mem z.val]

    let stepLoop (acc : List ℕ × List (List ℕ)) (nd : ℕ) : List ℕ × List (List ℕ) :=
      let (vis, lAcc) := acc
      if khNatMem nd vis then (vis, lAcc)
      else
        let comp := compOf nd
        (vis ++ comp, lAcc ++ [comp])

    have h_loops_eq : sm.loops = ((List.range nNodes).foldl stepLoop (visOpen, [])).2 := rfl

    have h_loop_fold_inv : ∀ xs : List ℕ, (∀ nd ∈ xs, nd < nNodes) →
        let resL := xs.foldl stepLoop (visOpen, [])
        let vis := resL.1
        let lAcc := resL.2
        vis.Nodup ∧
        (∀ z : ℕ, z ∈ vis ↔ z ∈ visOpen ∨ ∃ i < lAcc.length, z ∈ lAcc.getD i []) ∧
        (∀ i < lAcc.length, ∃ u : Fin nNodes, u.val ∉ visOpen ∧ lAcc.getD i [] = compOf u.val) ∧
        (∀ i < lAcc.length, ∀ j < lAcc.length, ∀ x,
          x ∈ lAcc.getD i [] → x ∈ lAcc.getD j [] → i = j) ∧
        (∀ q ∈ xs, q ∈ vis) := by
      intro xs
      induction xs using List.reverseRecOn with
      | nil =>
        intro _
        refine ⟨hVisO_nd, fun z => by simp, fun i hi => by simp at hi,
          fun i hi => by simp at hi, fun q hq => by cases hq⟩
      | append_singleton ys nd ih =>
        intro hlt_xs
        have hlt_ys : ∀ q ∈ ys, q < nNodes := fun q hq => hlt_xs q (List.mem_append_left _ hq)
        have hnd_lt : nd < nNodes := hlt_xs nd (List.mem_append_right _ (List.mem_singleton_self nd))
        obtain ⟨ih_nd, ih_vis, ih_comp, ih_disj, ih_cov⟩ := ih hlt_ys
        set prevL := ys.foldl stepLoop (visOpen, [])
        set vis := prevL.1
        set lAcc := prevL.2
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h_stepL_eq : stepLoop prevL nd =
            if khNatMem nd vis then (vis, lAcc)
            else (vis ++ compOf nd, lAcc ++ [compOf nd]) := rfl
        rw [h_stepL_eq]
        cases hmem_nd : khNatMem nd vis
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hnd_not_vis : nd ∉ vis := fun h => by
            rw [(h_khNatMem nd vis).mpr h] at hmem_nd; cases hmem_nd
          have hnd_not_visO : nd ∉ visOpen := fun h => hnd_not_vis ((ih_vis nd).mpr (Or.inl h))
          let u_nd : Fin nNodes := ⟨nd, hnd_lt⟩
          obtain ⟨_, _, hnd_in_c, hc_pw, hc_bounds, _, hc_eqv, _⟩ := h_closed_orbit u_nd hnd_not_visO
          have hc_disj_vis : ∀ z ∈ compOf nd, z ∉ vis := by
            intro z hzc hzv
            have hz_lt : z < nNodes := (hc_bounds z hzc).1
            rcases (ih_vis z).mp hzv with hz_vo | ⟨i, hi_lt, hz_li⟩
            · exact (hc_bounds z hzc).2.2 hz_vo
            · obtain ⟨u_i, hu_i_nvo, hli_eq⟩ := ih_comp i hi_lt
              rw [hli_eq] at hz_li
              have heqv_i := (h_closed_orbit u_i hu_i_nvo).2.2.2.2.2.2.1 ⟨z, hz_lt⟩ |>.mp hz_li
              have heqv_nd := (hc_eqv ⟨z, hz_lt⟩).mp hzc
              have heqv_iu : Relation.EqvGen R_sm u_i u_nd :=
                Relation.EqvGen.trans _ _ _ heqv_i (Relation.EqvGen.symm _ _ heqv_nd)
              have hnd_in_li : nd ∈ lAcc.getD i [] := by
                rw [hli_eq]
                exact (h_closed_orbit u_i hu_i_nvo).2.2.2.2.2.2.1 u_nd |>.mpr heqv_iu
              exact hnd_not_vis ((ih_vis nd).mpr (Or.inr ⟨i, hi_lt, hnd_in_li⟩))
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [List.nodup_append]
            exact ⟨ih_nd, hc_pw.nodup, fun x hx y hy hxy => by subst hxy; exact hc_disj_vis x hy hx⟩
          · intro z
            rw [List.mem_append, ih_vis z]
            constructor
            · rintro ((hz_vo | ⟨i, hi_lt, hz_li⟩) | hzc)
              · exact Or.inl hz_vo
              · refine Or.inr ⟨i, by simp; omega, ?_⟩
                rw [h_getD_snoc]
                simp only [hi_lt, ↓reduceIte]
                exact hz_li
              · refine Or.inr ⟨lAcc.length, by simp, ?_⟩
                rw [h_getD_snoc]
                simp only [Nat.lt_irrefl, ↓reduceIte]
                exact hzc
            · rintro (hz_vo | ⟨i, hi_lt, hz_li⟩)
              · exact Or.inl (Or.inl hz_vo)
              · rw [List.length_append, List.length_singleton] at hi_lt
                rw [h_getD_snoc] at hz_li
                split_ifs at hz_li with hi_old hi_eq
                · exact Or.inl (Or.inr ⟨i, hi_old, hz_li⟩)
                · exact Or.inr hz_li
                · omega
          · intro i hi_lt
            rw [List.length_append, List.length_singleton] at hi_lt
            rw [h_getD_snoc]
            split_ifs with hi_old hi_eq
            · exact ih_comp i hi_old
            · exact ⟨u_nd, hnd_not_visO, rfl⟩
            · omega
          · intro i hi j hj x hxi hxj
            rw [List.length_append, List.length_singleton] at hi hj
            rw [h_getD_snoc] at hxi hxj
            by_cases hi_old : i < lAcc.length <;> by_cases hj_old : j < lAcc.length
            · simp only [hi_old, ↓reduceIte] at hxi
              simp only [hj_old, ↓reduceIte] at hxj
              exact ih_disj i hi_old j hj_old x hxi hxj
            · exfalso
              have hj_eq : j = lAcc.length := by omega
              simp only [hi_old, ↓reduceIte] at hxi
              simp only [hj_eq, Nat.lt_irrefl, ↓reduceIte] at hxj
              exact hc_disj_vis x hxj ((ih_vis x).mpr (Or.inr ⟨i, hi_old, hxi⟩))
            · exfalso
              have hi_eq : i = lAcc.length := by omega
              simp only [hi_eq, Nat.lt_irrefl, ↓reduceIte] at hxi
              simp only [hj_old, ↓reduceIte] at hxj
              exact hc_disj_vis x hxi ((ih_vis x).mpr (Or.inr ⟨j, hj_old, hxj⟩))
            · omega
          · intro q hq
            rw [List.mem_append]
            rcases List.mem_append.mp hq with hq_ys | hq_sg
            · exact Or.inl (ih_cov q hq_ys)
            · rw [List.mem_singleton] at hq_sg
              subst hq_sg
              exact Or.inr hnd_in_c
        · simp only [↓reduceIte]
          have hnd_in_vis : nd ∈ vis := (h_khNatMem nd vis).mp hmem_nd
          refine ⟨ih_nd, ih_vis, ih_comp, ih_disj, ?_⟩
          intro q hq
          rcases List.mem_append.mp hq with hq_ys | hq_sg
          · exact ih_cov q hq_ys
          · rw [List.mem_singleton] at hq_sg
            subst hq_sg
            exact hnd_in_vis

    obtain ⟨_, hVisAll_iff, hLoops_comp, hB10, hVisAll_cov⟩ :=
      h_loop_fold_inv (List.range nNodes) (fun _ h => List.mem_range.mp h)
    rw [← h_loops_eq] at hVisAll_iff hLoops_comp hB10

    have hB9 : ∀ i < sm.loops.length,
        sm.loops.getD i [] ≠ [] ∧
        List.Pairwise (· < ·) (sm.loops.getD i []) ∧
        (∀ x ∈ sm.loops.getD i [], x < nNodes ∧ x ∉ openNds) ∧
        (∃ x ∈ sm.loops.getD i [], chdNodeCol B col s x = true) := by
      intro i hi
      obtain ⟨u₀, hu₀_nvo, hi_eq⟩ := hLoops_comp i hi
      obtain ⟨_, hne, _, hpw, hbounds, htrue, _, _⟩ := h_closed_orbit u₀ hu₀_nvo
      rw [hi_eq]
      exact ⟨hne, hpw, fun x hx => ⟨(hbounds x hx).1, (hbounds x hx).2.1⟩, htrue⟩

    have hB11 : ∀ i < sm.loops.length, ∀ u : Fin nNodes, u.val ∈ sm.loops.getD i [] →
        ∀ v : Fin nNodes, (v.val ∈ sm.loops.getD i [] ↔ Relation.EqvGen R_sm u v) := by
      intro i hi u hu_in v
      obtain ⟨u₀, hu₀_nvo, hi_eq⟩ := hLoops_comp i hi
      have h_eqv0 := (h_closed_orbit u₀ hu₀_nvo).2.2.2.2.2.2.1
      rw [hi_eq] at hu_in ⊢
      have heqv_u0_u : Relation.EqvGen R_sm u₀ u := (h_eqv0 u).mp hu_in
      rw [h_eqv0 v]
      exact ⟨fun hv => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ heqv_u0_u) hv,
        fun huv => Relation.EqvGen.trans _ _ _ heqv_u0_u huv⟩

    have hB12 : ∀ u : Fin nNodes,
        (∃ i < sm.loops.length, u.val ∈ sm.loops.getD i []) ↔
          ¬ (∃ lbl ∈ bNew, ∃ h : ndOfLbl lbl < nNodes, Relation.EqvGen R_sm u ⟨ndOfLbl lbl, h⟩) := by
      intro u
      rw [← hVisO_iff u]
      have hu_in_all : u.val ∈ ((List.range nNodes).foldl stepLoop (visOpen, [])).1 :=
        hVisAll_cov u.val (List.mem_range.mpr u.isLt)
      rw [hVisAll_iff u.val] at hu_in_all
      constructor
      · rintro ⟨i, hi, hu_li⟩ hu_vo
        obtain ⟨u₀, hu₀_nvo, hi_eq⟩ := hLoops_comp i hi
        rw [hi_eq] at hu_li
        exact ((h_closed_orbit u₀ hu₀_nvo).2.2.2.2.1 u.val hu_li).2.2 hu_vo
      · intro hu_nvo
        rcases hu_in_all with hu_vo | hex_i
        · exact absurd hu_vo hu_nvo
        · exact hex_i

    have hB14 : ∀ i < sm.loops.length, ∀ u < nNodes, ∀ v < nNodes,
        chdNodeCol B col s u = true → chdNodeCol B col s v = true →
        u ∈ sm.loops.getD i [] →
        ((∃ t : ℕ, (step^[t]) u = v) ↔ v ∈ sm.loops.getD i []) := by
      intro i hi u hu_lt v hv_lt hu_col hv_col hu_in
      let uF : Fin nNodes := ⟨u, hu_lt⟩
      let vF : Fin nNodes := ⟨v, hv_lt⟩
      have hu_nvo : u ∉ visOpen := by
        rw [hVisO_iff uF]
        exact (hB12 uF).mp ⟨i, hi, hu_in⟩
      obtain ⟨h_iter_eqv, _, _, _, _, _, _, P, _, hP_orb⟩ := h_closed_orbit uF hu_nvo
      rw [hB11 i hi uF hu_in vF]
      constructor
      · rintro ⟨t, ht_eq⟩
        have hfin : (⟨(step^[t]) u, h_step_iter_lt t u hu_lt⟩ : Fin nNodes) = vF := Fin.ext ht_eq
        rw [← hfin]
        exact h_iter_eqv t
      · intro heqv
        obtain ⟨k, _, hkx | hky⟩ := (hP_orb vF).mp heqv
        · exact ⟨k, hkx.symm⟩
        · exfalso
          have hx_col : chdNodeCol B col s ((step^[k]) u) = true := by
            have hk_ind : ∀ m : ℕ, chdNodeCol B col s ((step^[m]) u) = true := by
              intro m
              induction m with
              | zero => exact hu_col
              | succ m ih =>
                rw [Function.iterate_succ_apply']
                dsimp only [step]
                have hm_lt := h_step_iter_lt m u hu_lt
                rw [(hB8 (μ ((step^[m]) u)) (hB5 _ hm_lt).1).2.2.2,
                    (hB5 _ hm_lt).2.2.2, ih, Bool.not_not]
            exact hk_ind k
          have hy_col : chdNodeCol B col s (μ ((step^[k]) u)) = false := by
            rw [(hB5 _ (h_step_iter_lt k u hu_lt)).2.2.2, hx_col]; rfl
          rw [← hky, hv_col] at hy_col
          cases hy_col

    exact ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9, hB10, hB11, hB12, hB13, hB14, hB15⟩

  intro hMG crs cs c s hSub1
  dsimp only
  intro hSub0 hBip0 hBip1 hAllArcs
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9⟩ :=
    h_part1 crs cs c s hSub1 hSub0 hBip0 hBip1 hAllArcs
  have hDyn := h_part23 hMG (subFrontier crs) (subFrontierCol crs cs) c s
    (subFrontier (crs ++ [c])) (subFrontierCol (crs ++ [c]) (cs ++ [s]))
    hBip0 hBip1 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hA8 hA9
  exact ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hDyn⟩


theorem chd_ps_uf_disk_and_ambient_model : UfForestSpec → MatchingGenusSpec →
    ∀ (B : List ℕ) (col : ℕ → Bool) (c : Crossing) (s : Bool)
      (bNew : List ℕ) (col' : ℕ → Bool) (M0 M1 : KhMatching) (res0 res1 : Bool),
      IsBipartiteFrontier B col →
      IsBipartiteFrontier bNew col' →
      ChdSmoothSpec B col c s bNew col' →
      IsBipartiteMatching B col M0 →
      IsBipartiteMatching B col M1 →
      (res0 && !res1) = false →
      ∃ ptComp vComp, ChdPsUfWitness B col c s M0 M1 res0 res1 ptComp vComp :=
by
  intro hUF hMG B col c s bNew col' M0 M1 res0 res1 hBip0 hBip1 hSm hM0 hM1 hRes
  let kB := B.length
  let nNodes := kB + 4
  let glues := (chdCrossingPorts B c).1
  let openPairs := (chdCrossingPorts B c).2
  let openNds := openPairs.map Prod.snd
  let ndOfLbl : ℕ → ℕ := fun lbl => ((openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
  let sm0 := khSmoothCrossing B M0 c res0
  let sm1 := khSmoothCrossing B M1 c res1
  let c01 := khCyclesOfMatchings M0 M1
  let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
  let nF := c01.length
  let xCnt := if Bool.beq res0 res1 then 2 else 1
  let nL0 := sm0.loops.length
  let nL1 := sm1.loops.length
  let nVerts := nF + xCnt + nL0 + nL1
  let nodeDisk := chdPsNodeDisk B c01 res0 res1
  let vRoot := chdPsUfVRoot B c01 sm0 sm1 res0 res1
  let roots := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
  let ndOfLblSm0 : ℕ → ℕ :=
    fun lbl => ((sm0.openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
  let outRoots := cOut.map (fun cyc => nodeDisk (ndOfLblSm0 (cyc.headD 0)))
  let μ₀ := chdMatchAdj B M0 res0
  let μ₁ := chdMatchAdj B M1 res1

  obtain ⟨hB_pw, _, _, _, hM_spec_B, _, hCycs_B⟩ := hMG.2 B col hBip0
  have hB_nd : B.Nodup := hB_pw.nodup
  obtain ⟨_, _, _, _, hPart_M0⟩ := hM_spec_B M0 hM0
  obtain ⟨_, _, _, _, hPart_M1⟩ := hM_spec_B M1 hM1
  have hc01_raw := hCycs_B M0 M1 hM0 hM1
  obtain ⟨_, _, hc01_in, hc01_idx, hc01_eqv⟩ := hc01_raw

  unfold ChdSmoothSpec at hSm
  obtain ⟨hOpenFst, _, _, hGluesSpec, _, _, hNdLbl, _, _, hSmWalk⟩ := hSm
  obtain ⟨_, hSm0_glues, hSm0_openPairs, hSm0_mNew, _, hMu0_B, hMu0_X, _,
    hLoops0, _, hLoopsEqv0, _, hOpenEqv0, _, _⟩ := hSmWalk M0 res0 hM0
  obtain ⟨_, _, _, hSm1_mNew, _, hMu1_B, hMu1_X, _,
    hLoops1, _, hLoopsEqv1, _, hOpenEqv1, _, _⟩ := hSmWalk M1 res1 hM1

  have h_ndOfLbl_sm0 : ∀ lbl : ℕ, ndOfLblSm0 lbl = ndOfLbl lbl := by
    intro lbl
    dsimp only [ndOfLblSm0, ndOfLbl]
    rw [hSm0_openPairs]

  obtain ⟨hbNew_pw, _, _, _, _, _, hCycs_new⟩ := hMG.2 bNew col' hBip1
  have hbNew_nd : bNew.Nodup := hbNew_pw.nodup
  have hcOut_raw := hCycs_new sm0.mNew sm1.mNew hSm0_mNew hSm1_mNew
  obtain ⟨_, _, hcOut_in, hcOut_idx, hcOut_eqv⟩ := hcOut_raw

  have h_getD_eq : ∀ {α : Type} (l : List α) (i : ℕ) (hi : i < l.length) (d : α),
      l.getD i d = l[i]'hi := by
    intro α l i hi d
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl

  have h_headD_mem : ∀ (l : List ℕ) (d : ℕ), l ≠ [] → l.headD d ∈ l := by
    intro l d hne
    cases l with
    | nil => exact absurd rfl hne
    | cons a as => exact List.mem_cons_self

  have h_blt_t : ∀ a b : ℕ, Nat.blt a b = true ↔ a < b := fun _ _ => of_eq Nat.blt_eq

  have h_nodeDisk_lt : ∀ nd < kB, nodeDisk nd = khCycleIdxOfPt c01 (B.getD nd 0) := by
    intro nd hlt
    have hblt : Nat.blt nd B.length = true := (h_blt_t nd B.length).mpr hlt
    dsimp only [nodeDisk, chdPsNodeDisk]
    rw [hblt]
    rfl

  have h_nodeDisk_cross : ∀ j : ℕ, nodeDisk (kB + j) =
      if !res0 && !res1 then (if Nat.blt j 2 then nF else nF + 1)
      else if res0 && res1 then (if Nat.beq j 0 || Nat.beq j 3 then nF else nF + 1)
      else nF := by
    intro j
    have hblt : Nat.blt (B.length + j) B.length = false := by
      rw [Bool.eq_false_iff, Ne, h_blt_t]
      omega
    dsimp only [nodeDisk, chdPsNodeDisk, kB, nF]
    rw [hblt, Nat.add_sub_cancel_left]
    rfl

  have h_nodeCol_lt : ∀ nd < kB, chdNodeCol B col s nd = col (B.getD nd 0) := by
    intro nd hlt
    unfold chdNodeCol
    dsimp only [kB] at hlt
    simp only [hlt, ↓reduceIte]

  have h_nodeCol_cross : ∀ j : ℕ,
      chdNodeCol B col s (kB + j) = Bool.beq s (Nat.beq (j % 2) 0) := by
    intro j
    unfold chdNodeCol
    have hge : ¬ (kB + j < B.length) := by dsimp only [kB]; omega
    simp only [hge, ↓reduceIte]
    dsimp only [kB]
    rw [Nat.add_sub_cancel_left]

  have h_cross_vals :
      (res0 = false → res1 = false →
        nodeDisk (kB + 0) = nF ∧ nodeDisk (kB + 1) = nF ∧
        nodeDisk (kB + 2) = nF + 1 ∧ nodeDisk (kB + 3) = nF + 1) ∧
      (res0 = true → res1 = true →
        nodeDisk (kB + 0) = nF ∧ nodeDisk (kB + 1) = nF + 1 ∧
        nodeDisk (kB + 2) = nF + 1 ∧ nodeDisk (kB + 3) = nF) ∧
      (res0 = false → res1 = true →
        nodeDisk (kB + 0) = nF ∧ nodeDisk (kB + 1) = nF ∧
        nodeDisk (kB + 2) = nF ∧ nodeDisk (kB + 3) = nF) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl rfl
      exact ⟨(h_nodeDisk_cross 0).trans rfl, (h_nodeDisk_cross 1).trans rfl,
             (h_nodeDisk_cross 2).trans rfl, (h_nodeDisk_cross 3).trans rfl⟩
    · rintro rfl rfl
      exact ⟨(h_nodeDisk_cross 0).trans rfl, (h_nodeDisk_cross 1).trans rfl,
             (h_nodeDisk_cross 2).trans rfl, (h_nodeDisk_cross 3).trans rfl⟩
    · rintro rfl rfl
      exact ⟨(h_nodeDisk_cross 0).trans rfl, (h_nodeDisk_cross 1).trans rfl,
             (h_nodeDisk_cross 2).trans rfl, (h_nodeDisk_cross 3).trans rfl⟩

  have h_mu0_vals :
      (res0 = false →
        μ₀ (kB + 0) = kB + 1 ∧ μ₀ (kB + 1) = kB + 0 ∧
        μ₀ (kB + 2) = kB + 3 ∧ μ₀ (kB + 3) = kB + 2) ∧
      (res0 = true →
        μ₀ (kB + 0) = kB + 3 ∧ μ₀ (kB + 1) = kB + 2 ∧
        μ₀ (kB + 2) = kB + 1 ∧ μ₀ (kB + 3) = kB + 0) := by
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact ⟨hMu0_X 0 (by decide), hMu0_X 1 (by decide), hMu0_X 2 (by decide), hMu0_X 3 (by decide)⟩
    · rintro rfl
      exact ⟨hMu0_X 0 (by decide), hMu0_X 1 (by decide), hMu0_X 2 (by decide), hMu0_X 3 (by decide)⟩

  have h_mu1_vals :
      (res1 = false →
        μ₁ (kB + 0) = kB + 1 ∧ μ₁ (kB + 1) = kB + 0 ∧
        μ₁ (kB + 2) = kB + 3 ∧ μ₁ (kB + 3) = kB + 2) ∧
      (res1 = true →
        μ₁ (kB + 0) = kB + 3 ∧ μ₁ (kB + 1) = kB + 2 ∧
        μ₁ (kB + 2) = kB + 1 ∧ μ₁ (kB + 3) = kB + 0) := by
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact ⟨hMu1_X 0 (by decide), hMu1_X 1 (by decide), hMu1_X 2 (by decide), hMu1_X 3 (by decide)⟩
    · rintro rfl
      exact ⟨hMu1_X 0 (by decide), hMu1_X 1 (by decide), hMu1_X 2 (by decide), hMu1_X 3 (by decide)⟩

  
  have hNodeDisk : ∀ nd < nNodes,
      nodeDisk nd < nF + xCnt ∧
      nodeDisk (μ₀ nd) = nodeDisk nd ∧
      nodeDisk (μ₁ nd) = nodeDisk nd ∧
      (nd < kB → nodeDisk nd < nF) ∧
      (kB ≤ nd → nF ≤ nodeDisk nd) := by
    intro nd hnd
    by_cases hlt : nd < kB
    · have hmemB : B.getD nd 0 ∈ B := by
        rw [h_getD_eq B nd hlt 0]
        exact List.getElem_mem hlt
      have hd_eq : nodeDisk nd = khCycleIdxOfPt c01 (B.getD nd 0) := h_nodeDisk_lt nd hlt
      have hd_lt : nodeDisk nd < nF := by
        rw [hd_eq]
        exact (hc01_idx _ hmemB).1
      obtain ⟨hmu0_lt, hmu0_getD⟩ := hMu0_B nd hlt
      obtain ⟨hmu1_lt, hmu1_getD⟩ := hMu1_B nd hlt
      have hd_mu0 : nodeDisk (μ₀ nd) = nodeDisk nd := by
        rw [h_nodeDisk_lt (μ₀ nd) hmu0_lt, hd_eq, hmu0_getD]
        have hp_mem : khPartner M0 (B.getD nd 0) ∈ B := (hPart_M0 _ hmemB).1
        exact (hc01_eqv _ hp_mem _ hmemB).mpr
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
      have hd_mu1 : nodeDisk (μ₁ nd) = nodeDisk nd := by
        rw [h_nodeDisk_lt (μ₁ nd) hmu1_lt, hd_eq, hmu1_getD]
        have hp_mem : khPartner M1 (B.getD nd 0) ∈ B := (hPart_M1 _ hmemB).1
        exact (hc01_eqv _ hp_mem _ hmemB).mpr
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl)))
      refine ⟨by omega, hd_mu0, hd_mu1, fun _ => hd_lt, fun hge => by omega⟩
    · obtain ⟨j, rfl⟩ : ∃ j, nd = kB + j := ⟨nd - kB, by omega⟩
      have hj : j < 4 := by dsimp only [nNodes] at hnd; omega
      cases h_r0 : res0 <;> cases h_r1 : res1
      · obtain ⟨hd0, hd1, hd2, hd3⟩ := h_cross_vals.1 h_r0 h_r1
        obtain ⟨hm00, hm01, hm02, hm03⟩ := h_mu0_vals.1 h_r0
        obtain ⟨hm10, hm11, hm12, hm13⟩ := h_mu1_vals.1 h_r1
        have hx : xCnt = 2 := by subst h_r0 h_r1; rfl
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · rw [hm00, hm10, hd0, hd1, hx]; refine ⟨by omega, rfl, rfl, fun h => by omega, fun _ => by omega⟩
        · rw [hm01, hm11, hd1, hd0, hx]; refine ⟨by omega, rfl, rfl, fun h => by omega, fun _ => by omega⟩
        · rw [hm02, hm12, hd2, hd3, hx]; refine ⟨by omega, rfl, rfl, fun h => by omega, fun _ => by omega⟩
        · rw [hm03, hm13, hd3, hd2, hx]; refine ⟨by omega, rfl, rfl, fun h => by omega, fun _ => by omega⟩
      · obtain ⟨hd0, hd1, hd2, hd3⟩ := h_cross_vals.2.2 h_r0 h_r1
        obtain ⟨hm00, hm01, hm02, hm03⟩ := h_mu0_vals.1 h_r0
        obtain ⟨hm10, hm11, hm12, hm13⟩ := h_mu1_vals.2 h_r1
        have hx : xCnt = 1 := by subst h_r0 h_r1; rfl
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · rw [hm00, hm10, hd0, hd1, hd3, hx]; refine ⟨by omega, rfl, rfl, fun h => by omega, fun _ => by omega⟩
        · rw [hm01, hm11, hd1, hd0, hd2, hx]; refine ⟨by omega, rfl, rfl, fun h => by omega, fun _ => by omega⟩
        · rw [hm02, hm12, hd2, hd3, hd1, hx]; refine ⟨by omega, rfl, rfl, fun h => by omega, fun _ => by omega⟩
        · rw [hm03, hm13, hd3, hd2, hd0, hx]; refine ⟨by omega, rfl, rfl, fun h => by omega, fun _ => by omega⟩
      · subst h_r0 h_r1; cases hRes
      · obtain ⟨hd0, hd1, hd2, hd3⟩ := h_cross_vals.2.1 h_r0 h_r1
        obtain ⟨hm00, hm01, hm02, hm03⟩ := h_mu0_vals.2 h_r0
        obtain ⟨hm10, hm11, hm12, hm13⟩ := h_mu1_vals.2 h_r1
        have hx : xCnt = 2 := by subst h_r0 h_r1; rfl
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · rw [hm00, hm10, hd0, hd3, hx]; refine ⟨by omega, rfl, rfl, fun h => by omega, fun _ => by omega⟩
        · rw [hm01, hm11, hd1, hd2, hx]; refine ⟨by omega, rfl, rfl, fun h => by omega, fun _ => by omega⟩
        · rw [hm02, hm12, hd2, hd1, hx]; refine ⟨by omega, rfl, rfl, fun h => by omega, fun _ => by omega⟩
        · rw [hm03, hm13, hd3, hd0, hx]; refine ⟨by omega, rfl, rfl, fun h => by omega, fun _ => by omega⟩

  
  have hCrossSad : res0 = false → res1 = true → ∀ j < 4, nodeDisk (kB + j) = nF := by
    rintro rfl rfl j _
    rw [h_nodeDisk_cross]
    rfl

  
  have hDiskSurj : ∀ v < nF + xCnt, ∃ nd : Fin nNodes,
      chdNodeCol B col s nd.val = true ∧ nodeDisk nd.val = v := by
    intro v hv
    by_cases hvF : v < nF
    · obtain ⟨hne, _, hmem_cyc⟩ := hc01_in v hvF
      let w := (c01.getD v []).headD 0
      have hw_cyc : w ∈ c01.getD v [] := h_headD_mem _ 0 hne
      obtain ⟨hwB, hwP0, _⟩ := hmem_cyc w hw_cyc
      let u := if col w then w else khPartner M0 w
      have hu_cyc : u ∈ c01.getD v [] := by
        dsimp only [u]; split_ifs; exact hw_cyc; exact hwP0
      have huB : u ∈ B := (hmem_cyc u hu_cyc).1
      have hu_col : col u = true := by
        dsimp only [u]
        cases hcw : col w
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [(hPart_M0 w hwB).2.2.2.1, hcw]
          rfl
        · simp [hcw]
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp huB
      refine ⟨⟨idx, by dsimp only [nNodes, kB]; omega⟩, ?_, ?_⟩
      · dsimp only
        rw [h_nodeCol_lt idx hidx_lt, h_getD_eq B idx hidx_lt 0, hidx_eq]
        exact hu_col
      · dsimp only
        rw [h_nodeDisk_lt idx hidx_lt, h_getD_eq B idx hidx_lt 0, hidx_eq]
        exact (((hc01_idx u huB).2.2 v hvF).mp hu_cyc).symm
    · obtain ⟨d, rfl⟩ : ∃ d, v = nF + d := ⟨v - nF, by omega⟩
      cases res0 <;> cases res1
      · have hx : xCnt = 2 := rfl
        rw [hx] at hv
        rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> cases s
        · refine ⟨⟨kB + 1, by dsimp only [nNodes]; omega⟩, ?_, ?_⟩ <;> [rw [h_nodeCol_cross]; rw [h_nodeDisk_cross]] <;> rfl
        · refine ⟨⟨kB + 0, by dsimp only [nNodes]; omega⟩, ?_, ?_⟩ <;> [rw [h_nodeCol_cross]; rw [h_nodeDisk_cross]] <;> rfl
        · refine ⟨⟨kB + 3, by dsimp only [nNodes]; omega⟩, ?_, ?_⟩ <;> [rw [h_nodeCol_cross]; rw [h_nodeDisk_cross]] <;> rfl
        · refine ⟨⟨kB + 2, by dsimp only [nNodes]; omega⟩, ?_, ?_⟩ <;> [rw [h_nodeCol_cross]; rw [h_nodeDisk_cross]] <;> rfl
      · have hx : xCnt = 1 := rfl
        rw [hx] at hv
        have hd0 : d = 0 := by omega
        subst hd0
        cases s
        · refine ⟨⟨kB + 1, by dsimp only [nNodes]; omega⟩, ?_, ?_⟩ <;> [rw [h_nodeCol_cross]; rw [h_nodeDisk_cross]] <;> rfl
        · refine ⟨⟨kB + 0, by dsimp only [nNodes]; omega⟩, ?_, ?_⟩ <;> [rw [h_nodeCol_cross]; rw [h_nodeDisk_cross]] <;> rfl
      · cases hRes
      · have hx : xCnt = 2 := rfl
        rw [hx] at hv
        rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> cases s
        · refine ⟨⟨kB + 3, by dsimp only [nNodes]; omega⟩, ?_, ?_⟩ <;> [rw [h_nodeCol_cross]; rw [h_nodeDisk_cross]] <;> rfl
        · refine ⟨⟨kB + 0, by dsimp only [nNodes]; omega⟩, ?_, ?_⟩ <;> [rw [h_nodeCol_cross]; rw [h_nodeDisk_cross]] <;> rfl
        · refine ⟨⟨kB + 1, by dsimp only [nNodes]; omega⟩, ?_, ?_⟩ <;> [rw [h_nodeCol_cross]; rw [h_nodeDisk_cross]] <;> rfl
        · refine ⟨⟨kB + 2, by dsimp only [nNodes]; omega⟩, ?_, ?_⟩ <;> [rw [h_nodeCol_cross]; rw [h_nodeDisk_cross]] <;> rfl

  
  have hCrossInj : res0 = res1 →
      ∀ u₁ u₂ : Fin nNodes, kB ≤ u₁.val → kB ≤ u₂.val →
        chdNodeCol B col s u₁.val = true → chdNodeCol B col s u₂.val = true →
        nodeDisk u₁.val = nodeDisk u₂.val → u₁ = u₂ := by
    intro hEqRes u₁ u₂ hu₁ hu₂ hc₁ hc₂ hd_eq
    obtain ⟨j₁, hu₁_eq⟩ : ∃ j₁, u₁.val = kB + j₁ := ⟨u₁.val - kB, by omega⟩
    obtain ⟨j₂, hu₂_eq⟩ : ∃ j₂, u₂.val = kB + j₂ := ⟨u₂.val - kB, by omega⟩
    have hj₁ : j₁ < 4 := by have := u₁.isLt; dsimp only [nNodes] at this; omega
    have hj₂ : j₂ < 4 := by have := u₂.isLt; dsimp only [nNodes] at this; omega
    rw [hu₁_eq, h_nodeCol_cross] at hc₁
    rw [hu₂_eq, h_nodeCol_cross] at hc₂
    rw [hu₁_eq, hu₂_eq] at hd_eq
    apply Fin.ext
    rw [hu₁_eq, hu₂_eq]
    cases h_r0 : res0
    · have h_r1 : res1 = false := hEqRes.symm.trans h_r0
      obtain ⟨hd0, hd1, hd2, hd3⟩ := h_cross_vals.1 h_r0 h_r1
      rcases (by omega : j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3) with rfl | rfl | rfl | rfl <;>
        rcases (by omega : j₂ = 0 ∨ j₂ = 1 ∨ j₂ = 2 ∨ j₂ = 3) with rfl | rfl | rfl | rfl <;>
        cases s
      all_goals
        try cases hc₁
        try cases hc₂
        try rw [hd0] at hd_eq
        try rw [hd1] at hd_eq
        try rw [hd2] at hd_eq
        try rw [hd3] at hd_eq
        try omega
    · have h_r1 : res1 = true := hEqRes.symm.trans h_r0
      obtain ⟨hd0, hd1, hd2, hd3⟩ := h_cross_vals.2.1 h_r0 h_r1
      rcases (by omega : j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3) with rfl | rfl | rfl | rfl <;>
        rcases (by omega : j₂ = 0 ∨ j₂ = 1 ∨ j₂ = 2 ∨ j₂ = 3) with rfl | rfl | rfl | rfl <;>
        cases s
      all_goals
        try cases hc₁
        try cases hc₂
        try rw [hd0] at hd_eq
        try rw [hd1] at hd_eq
        try rw [hd2] at hd_eq
        try rw [hd3] at hd_eq
        try omega

  
  let R01 (x y : Fin nNodes) : Prop :=
    μ₀ x.val = y.val ∨ μ₁ x.val = y.val ∨
    (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues

  have h_find_mem_pred : ∀ (ps : List (ℕ × ℕ)) (q : ℕ × ℕ → Bool) (uv : ℕ × ℕ),
      ps.find? q = some uv → uv ∈ ps ∧ q uv = true := by
    intro ps q uv
    induction ps with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.find?_cons]
      cases hq : q hd
      · intro h; obtain ⟨hm, hp⟩ := ih h; exact ⟨List.mem_cons_of_mem hd hm, hp⟩
      · intro h; injection h with h_eq; subst h_eq; exact ⟨List.mem_cons_self, hq⟩

  have h_partner_mem : ∀ (B_f : List ℕ) (col_f : ℕ → Bool) (M_f : KhMatching),
      IsBipartiteFrontier B_f col_f → IsBipartiteMatching B_f col_f M_f →
      ∀ z : ℕ, (z ∈ B_f ↔ khPartner M_f z ∈ B_f) := by
    intro B_f col_f M_f hBip_f hM_f z
    obtain ⟨_, _, _, _, hM_spec_f, _, _⟩ := hMG.2 B_f col_f hBip_f
    obtain ⟨_, _, _, hPairs_f, hPart_f⟩ := hM_spec_f M_f hM_f
    by_cases hz : z ∈ B_f
    · exact ⟨fun _ => (hPart_f z hz).1, fun _ => hz⟩
    · have h_fix : khPartner M_f z = z := by
        unfold khPartner
        cases hfind : M_f.find? (fun p => Nat.beq p.1 z || Nat.beq p.2 z) with
        | none => rfl
        | some uv =>
          exfalso
          obtain ⟨huv_mem, hpred⟩ := h_find_mem_pred M_f _ uv hfind
          obtain ⟨huB, hvB, _⟩ := hPairs_f uv huv_mem
          simp only [Bool.or_eq_true, Nat.beq_eq] at hpred
          rcases hpred with rfl | rfl <;> exact hz ‹_›
      rw [h_fix]

  have h_c01_to_E01 : ∀ x y : ℕ,
      Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v) x y →
      (x ∈ B ↔ y ∈ B) ∧
      ∀ (hx : x ∈ B) (hy : y ∈ B),
        Relation.EqvGen R01
          ⟨B.idxOf x, Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hx) (Nat.le_add_right kB 4)⟩
          ⟨B.idxOf y, Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hy) (Nat.le_add_right kB 4)⟩ := by
    intro x y heqv
    induction heqv with
    | rel u v hr =>
      rcases hr with rfl | rfl
      · refine ⟨h_partner_mem B col M0 hBip0 hM0 u, fun hu hv => ?_⟩
        have hi : B.idxOf u < kB := List.idxOf_lt_length_of_mem hu
        have hget_u : B.getD (B.idxOf u) 0 = u := by
          rw [h_getD_eq B (B.idxOf u) hi 0]
          exact List.getElem_idxOf hi
        obtain ⟨hmu_lt, hmu_get⟩ := hMu0_B (B.idxOf u) hi
        rw [hget_u, h_getD_eq B (μ₀ (B.idxOf u)) hmu_lt 0] at hmu_get
        have h_idx_v : B.idxOf (khPartner M0 u) = μ₀ (B.idxOf u) := by
          rw [← hmu_get]
          exact hB_nd.idxOf_getElem (μ₀ (B.idxOf u)) hmu_lt
        exact Relation.EqvGen.rel _ _ (Or.inl h_idx_v.symm)
      · refine ⟨h_partner_mem B col M1 hBip0 hM1 u, fun hu hv => ?_⟩
        have hi : B.idxOf u < kB := List.idxOf_lt_length_of_mem hu
        have hget_u : B.getD (B.idxOf u) 0 = u := by
          rw [h_getD_eq B (B.idxOf u) hi 0]
          exact List.getElem_idxOf hi
        obtain ⟨hmu_lt, hmu_get⟩ := hMu1_B (B.idxOf u) hi
        rw [hget_u, h_getD_eq B (μ₁ (B.idxOf u)) hmu_lt 0] at hmu_get
        have h_idx_v : B.idxOf (khPartner M1 u) = μ₁ (B.idxOf u) := by
          rw [← hmu_get]
          exact hB_nd.idxOf_getElem (μ₁ (B.idxOf u)) hmu_lt
        exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl h_idx_v.symm))
    | refl u =>
      exact ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _⟩
    | symm u v _ ih =>
      exact ⟨ih.1.symm, fun hv hu => Relation.EqvGen.symm _ _ (ih.2 hu hv)⟩
    | trans u w v _ _ ih1 ih2 =>
      refine ⟨ih1.1.trans ih2.1, fun hu hv => ?_⟩
      have hw : w ∈ B := ih1.1.mp hu
      exact Relation.EqvGen.trans _ _ _ (ih1.2 hu hw) (ih2.2 hw hv)

  have h_disk_eq_to_E01 : ∀ a b : Fin nNodes,
      nodeDisk a.val = nodeDisk b.val → Relation.EqvGen R01 a b := by
    intro a b hd_eq
    have ha_spec := hNodeDisk a.val a.isLt
    have hb_spec := hNodeDisk b.val b.isLt
    by_cases ha : a.val < kB
    · have hb : b.val < kB := by
        by_contra hb_ge
        have h1 := ha_spec.2.2.2.1 ha
        have h2 := hb_spec.2.2.2.2 (by omega)
        omega
      have ha_mem : B.getD a.val 0 ∈ B := by
        rw [h_getD_eq B a.val ha 0]; exact List.getElem_mem ha
      have hb_mem : B.getD b.val 0 ∈ B := by
        rw [h_getD_eq B b.val hb 0]; exact List.getElem_mem hb
      rw [h_nodeDisk_lt a.val ha, h_nodeDisk_lt b.val hb] at hd_eq
      have heqv_B := (hc01_eqv _ ha_mem _ hb_mem).mp hd_eq
      have hE := (h_c01_to_E01 _ _ heqv_B).2 ha_mem hb_mem
      have ha_fin : (⟨B.idxOf (B.getD a.val 0),
          Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem ha_mem) (Nat.le_add_right kB 4)⟩ : Fin nNodes) = a := by
        apply Fin.ext
        dsimp only
        rw [h_getD_eq B a.val ha 0]
        exact hB_nd.idxOf_getElem a.val ha
      have hb_fin : (⟨B.idxOf (B.getD b.val 0),
          Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hb_mem) (Nat.le_add_right kB 4)⟩ : Fin nNodes) = b := by
        apply Fin.ext
        dsimp only
        rw [h_getD_eq B b.val hb 0]
        exact hB_nd.idxOf_getElem b.val hb
      rw [ha_fin, hb_fin] at hE
      exact hE
    · have hb : ¬ (b.val < kB) := by
        intro hb_lt
        have h1 := hb_spec.2.2.2.1 hb_lt
        have h2 := ha_spec.2.2.2.2 (by omega)
        omega
      obtain ⟨j₁, ha_val⟩ : ∃ j₁, a.val = kB + j₁ := ⟨a.val - kB, by omega⟩
      obtain ⟨j₂, hb_val⟩ : ∃ j₂, b.val = kB + j₂ := ⟨b.val - kB, by omega⟩
      have hj₁ : j₁ < 4 := by have := a.isLt; dsimp only [nNodes] at this; omega
      have hj₂ : j₂ < 4 := by have := b.isLt; dsimp only [nNodes] at this; omega
      have ha_eq : a = ⟨kB + j₁, by dsimp only [nNodes]; omega⟩ := Fin.ext ha_val
      have hb_eq : b = ⟨kB + j₂, by dsimp only [nNodes]; omega⟩ := Fin.ext hb_val
      rw [ha_eq, hb_eq] at hd_eq ⊢
      dsimp only at hd_eq
      cases h_r0 : res0 <;> cases h_r1 : res1
      · obtain ⟨hd0, hd1, hd2, hd3⟩ := h_cross_vals.1 h_r0 h_r1
        obtain ⟨hm00, hm01, hm02, hm03⟩ := h_mu0_vals.1 h_r0
        rcases (by omega : j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : j₂ = 0 ∨ j₂ = 1 ∨ j₂ = 2 ∨ j₂ = 3) with rfl | rfl | rfl | rfl
        all_goals
          try rw [hd0] at hd_eq
          try rw [hd1] at hd_eq
          try rw [hd2] at hd_eq
          try rw [hd3] at hd_eq
          try omega
          try exact Relation.EqvGen.refl _
          try exact Relation.EqvGen.rel _ _ (Or.inl hm00)
          try exact Relation.EqvGen.rel _ _ (Or.inl hm01)
          try exact Relation.EqvGen.rel _ _ (Or.inl hm02)
          try exact Relation.EqvGen.rel _ _ (Or.inl hm03)
      · obtain ⟨hm00, _, hm02, _⟩ := h_mu0_vals.1 h_r0
        obtain ⟨_, hm11, _, _⟩ := h_mu1_vals.2 h_r1
        let xNd (j : ℕ) (hj : j < 4) : Fin nNodes := ⟨kB + j, by dsimp only [nNodes]; omega⟩
        have e01 : Relation.EqvGen R01 (xNd 0 (by decide)) (xNd 1 (by decide)) :=
          Relation.EqvGen.rel _ _ (Or.inl hm00)
        have e12 : Relation.EqvGen R01 (xNd 1 (by decide)) (xNd 2 (by decide)) :=
          Relation.EqvGen.rel _ _ (Or.inr (Or.inl hm11))
        have e23 : Relation.EqvGen R01 (xNd 2 (by decide)) (xNd 3 (by decide)) :=
          Relation.EqvGen.rel _ _ (Or.inl hm02)
        have h_conn0 : ∀ (j : ℕ) (hj : j < 4),
            Relation.EqvGen R01 (xNd 0 (by decide)) ⟨kB + j, by dsimp only [nNodes]; omega⟩ := by
          intro j hj
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
          · exact Relation.EqvGen.refl _
          · exact e01
          · exact Relation.EqvGen.trans _ _ _ e01 e12
          · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ e01 e12) e23
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (h_conn0 j₁ hj₁)) (h_conn0 j₂ hj₂)
      · subst h_r0 h_r1; cases hRes
      · obtain ⟨hd0, hd1, hd2, hd3⟩ := h_cross_vals.2.1 h_r0 h_r1
        obtain ⟨hm00, hm01, hm02, hm03⟩ := h_mu0_vals.2 h_r0
        rcases (by omega : j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3) with rfl | rfl | rfl | rfl <;>
          rcases (by omega : j₂ = 0 ∨ j₂ = 1 ∨ j₂ = 2 ∨ j₂ = 3) with rfl | rfl | rfl | rfl
        all_goals
          try rw [hd0] at hd_eq
          try rw [hd1] at hd_eq
          try rw [hd2] at hd_eq
          try rw [hd3] at hd_eq
          try omega
          try exact Relation.EqvGen.refl _
          try exact Relation.EqvGen.rel _ _ (Or.inl hm00)
          try exact Relation.EqvGen.rel _ _ (Or.inl hm01)
          try exact Relation.EqvGen.rel _ _ (Or.inl hm02)
          try exact Relation.EqvGen.rel _ _ (Or.inl hm03)

  
  let pairs1 : List (ℕ × ℕ) := sm0.glues.map (fun e => (nodeDisk e.1, nodeDisk e.2))
  let pairs2 : List (ℕ × ℕ) :=
    (List.range nL0).flatMap (fun i => (sm0.loops.getD i []).map (fun nd => (nF + xCnt + i, nodeDisk nd)))
  let pairs3 : List (ℕ × ℕ) :=
    (List.range nL1).flatMap (fun j => (sm1.loops.getD j []).map (fun nd => (nF + xCnt + nL0 + j, nodeDisk nd)))
  let pairs : List (ℕ × ℕ) := pairs1 ++ pairs2 ++ pairs3
  let ufStep : List ℕ → ℕ × ℕ → List ℕ := fun p e => khUfUnion p e.1 e.2
  let par0 := List.range nVerts
  let par1 := sm0.glues.foldl (fun p (n1, n2) => khUfUnion p (nodeDisk n1) (nodeDisk n2)) par0
  let par2 := (List.range nL0).foldl (fun p i =>
    (sm0.loops.getD i []).foldl (fun p' nd => khUfUnion p' (nF + xCnt + i) (nodeDisk nd)) p) par1
  let par3 := (List.range nL1).foldl (fun p i =>
    (sm1.loops.getD i []).foldl (fun p' nd => khUfUnion p' (nF + xCnt + nL0 + i) (nodeDisk nd)) p) par2

  have h_vRoot_def : vRoot = (List.range nVerts).map (fun v => khUfFindAux par3 nVerts v) := rfl

  have h_par1_eq : pairs1.foldl ufStep par0 = par1 := by
    simp only [pairs1, List.foldl_map]
    rfl

  have h_par2_eq : (pairs1 ++ pairs2).foldl ufStep par0 = par2 := by
    rw [List.foldl_append, h_par1_eq]
    simp only [pairs2, List.foldl_flatMap, List.foldl_map]
    rfl

  have h_par3_eq : pairs.foldl ufStep par0 = par3 := by
    dsimp only [pairs]
    rw [List.foldl_append, h_par2_eq]
    simp only [pairs3, List.foldl_flatMap, List.foldl_map]
    rfl

  have h_pairs_lt : ∀ e ∈ pairs, e.1 < nVerts ∧ e.2 < nVerts := by
    intro e he
    dsimp only [pairs] at he
    rcases List.mem_append.mp he with he12 | he3
    · rcases List.mem_append.mp he12 with he1 | he2
      · obtain ⟨p, hp_in, rfl⟩ := List.mem_map.mp he1
        rw [hSm0_glues] at hp_in
        obtain ⟨hp12, hp2_lt, _⟩ := hGluesSpec p hp_in
        have hd1 := (hNodeDisk p.1 (by omega)).1
        have hd2 := (hNodeDisk p.2 hp2_lt).1
        exact ⟨by omega, by omega⟩
      · obtain ⟨i, hi_r, he_i⟩ := List.mem_flatMap.mp he2
        have hi : i < nL0 := List.mem_range.mp hi_r
        obtain ⟨nd, hnd_in, rfl⟩ := List.mem_map.mp he_i
        have hnd_lt : nd < nNodes := ((hLoops0 i hi).2.2.1 nd hnd_in).1
        have hd := (hNodeDisk nd hnd_lt).1
        exact ⟨by omega, by omega⟩
    · obtain ⟨j, hj_r, he_j⟩ := List.mem_flatMap.mp he3
      have hj : j < nL1 := List.mem_range.mp hj_r
      obtain ⟨nd, hnd_in, rfl⟩ := List.mem_map.mp he_j
      have hnd_lt : nd < nNodes := ((hLoops1 j hj).2.2.1 nd hnd_in).1
      have hd := (hNodeDisk nd hnd_lt).1
      exact ⟨by omega, by omega⟩

  have h_uf := hUF nVerts pairs h_pairs_lt
  dsimp only at h_uf
  change ∀ x < nVerts, khUfFindAux (pairs.foldl ufStep par0) nVerts x < nVerts ∧ _ at h_uf
  rw [h_par3_eq] at h_uf
  let find : ℕ → ℕ := fun v => khUfFindAux par3 nVerts v

  have h_vRoot_getD : ∀ v < nVerts, ∀ d : ℕ, vRoot.getD v d = find v := by
    intro v hv d
    rw [h_vRoot_def, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
    rfl

  
  have hRootsNd : roots.Nodup := List.Nodup.filter _ List.nodup_range

  have h_roots_mem : ∀ r : ℕ, r ∈ roots ↔ r < nVerts ∧ find r = r := by
    intro r
    dsimp only [roots]
    rw [List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hr, hbeq⟩
      rw [h_vRoot_getD r hr r] at hbeq
      exact ⟨hr, Nat.eq_of_beq_eq_true hbeq⟩
    · rintro ⟨hr, hfix⟩
      refine ⟨hr, ?_⟩
      rw [h_vRoot_getD r hr r, hfix]
      exact Nat.beq_refl r

  have h_find_mem_roots : ∀ v < nVerts, find v ∈ roots := by
    intro v hv
    exact (h_roots_mem (find v)).mpr ⟨(h_uf v hv).1, (h_uf v hv).2.1⟩

  have h_nVerts_pos : 0 < nVerts := by
    have hx_pos : 1 ≤ xCnt := by
      dsimp only [xCnt]
      cases Bool.beq res0 res1 <;> decide
    omega

  have h_roots_pos : 0 < roots.length :=
    List.length_pos_of_mem (h_find_mem_roots 0 h_nVerts_pos)

  let vComp : ℕ → Fin roots.length := fun v =>
    if hv : v < nVerts then
      ⟨roots.idxOf (find v), List.idxOf_lt_length_of_mem (h_find_mem_roots v hv)⟩
    else
      ⟨0, h_roots_pos⟩

  let ptComp : Fin nNodes → Fin roots.length := fun nd =>
    vComp (nodeDisk nd.val)

  
  have hPtVComp : ∀ nd : Fin nNodes, vComp (nodeDisk nd.val) = ptComp nd :=
    fun _ => rfl

  
  have hVCompIff : ∀ v < nVerts, ∀ rIdx : Fin roots.length,
      (vComp v = rIdx ↔ Nat.beq (vRoot.getD v 0) (roots[rIdx.val]'rIdx.isLt) = true) := by
    intro v hv rIdx
    dsimp only [vComp]
    simp only [hv, ↓reduceDIte]
    rw [h_vRoot_getD v hv 0, Nat.beq_eq]
    have hf_mem : find v ∈ roots := h_find_mem_roots v hv
    have hf_idx_lt : roots.idxOf (find v) < roots.length := List.idxOf_lt_length_of_mem hf_mem
    constructor
    · intro heq
      have hval : roots.idxOf (find v) = rIdx.val := congrArg Fin.val heq
      have hget : roots[roots.idxOf (find v)]'hf_idx_lt = find v := List.getElem_idxOf hf_idx_lt
      simpa [hval] using hget.symm
    · intro hfeq
      apply Fin.ext
      dsimp only
      rw [hfeq]
      exact hRootsNd.idxOf_getElem rIdx.val rIdx.isLt

  have h_vComp_eq_iff : ∀ u < nVerts, ∀ v < nVerts, vComp u = vComp v ↔ find u = find v := by
    intro u hu v hv
    rw [hVCompIff u hu (vComp v), h_vRoot_getD u hu 0, Nat.beq_eq]
    have hv_mem : find v ∈ roots := h_find_mem_roots v hv
    have hv_idx_lt : roots.idxOf (find v) < roots.length := List.idxOf_lt_length_of_mem hv_mem
    have h_vc_val : (vComp v).val = roots.idxOf (find v) := by
      dsimp only [vComp]; simp only [hv, ↓reduceDIte]
    have h_get : roots[(vComp v).val]'(vComp v).isLt = find v := by
      simp [h_vc_val]
    rw [h_get]

  
  have h_Rsm0_sub : ∀ x y : Fin nNodes,
      Relation.EqvGen (fun a b : Fin nNodes =>
        μ₀ a.val = b.val ∨ (a.val, b.val) ∈ glues ∨ (b.val, a.val) ∈ glues) x y →
      Relation.EqvGen R01 x y := by
    intro x y h
    induction h with
    | rel a b hab =>
      refine Relation.EqvGen.rel a b ?_
      rcases hab with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm a b ih
    | trans a b d _ _ ih1 ih2 => exact Relation.EqvGen.trans a b d ih1 ih2

  have h_Rsm1_sub : ∀ x y : Fin nNodes,
      Relation.EqvGen (fun a b : Fin nNodes =>
        μ₁ a.val = b.val ∨ (a.val, b.val) ∈ glues ∨ (b.val, a.val) ∈ glues) x y →
      Relation.EqvGen R01 x y := by
    intro x y h
    induction h with
    | rel a b hab =>
      refine Relation.EqvGen.rel a b ?_
      rcases hab with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm a b ih
    | trans a b d _ _ ih1 ih2 => exact Relation.EqvGen.trans a b d ih1 ih2

  let repNd : ℕ → Fin nNodes := fun v =>
    if hv1 : v < nF + xCnt then
      Classical.choose (hDiskSurj v hv1)
    else if hv2 : v < nF + xCnt + nL0 then
      have hi : v - (nF + xCnt) < (khSmoothCrossing B M0 c res0).loops.length := by
        dsimp only [nL0, sm0] at hv2; omega
      ⟨(sm0.loops.getD (v - (nF + xCnt)) []).headD 0,
        ((hLoops0 (v - (nF + xCnt)) hi).2.2.1 _
          (h_headD_mem _ 0 (hLoops0 (v - (nF + xCnt)) hi).1)).1⟩
    else if hv3 : v < nVerts then
      have hj : v - (nF + xCnt + nL0) < (khSmoothCrossing B M1 c res1).loops.length := by
        dsimp only [nVerts, nL1, sm1] at hv3; omega
      ⟨(sm1.loops.getD (v - (nF + xCnt + nL0)) []).headD 0,
        ((hLoops1 (v - (nF + xCnt + nL0)) hj).2.2.1 _
          (h_headD_mem _ 0 (hLoops1 (v - (nF + xCnt + nL0)) hj).1)).1⟩
    else
      ⟨0, by dsimp only [nNodes]; omega⟩

  have h_repNd_1 : ∀ v (hv1 : v < nF + xCnt), nodeDisk (repNd v).val = v := by
    intro v hv1
    dsimp only [repNd]
    simp only [hv1, ↓reduceDIte]
    exact (Classical.choose_spec (hDiskSurj v hv1)).2

  have h_repNd_2 : ∀ i (hi : i < nL0), (repNd (nF + xCnt + i)).val ∈ sm0.loops.getD i [] := by
    intro i hi
    have hv1 : ¬ (nF + xCnt + i < nF + xCnt) := by omega
    have hv2 : nF + xCnt + i < nF + xCnt + nL0 := by omega
    dsimp only [repNd]
    simp only [hv1, hv2, ↓reduceDIte]
    have hsub : nF + xCnt + i - (nF + xCnt) = i := by omega
    rw [hsub]
    exact h_headD_mem _ 0 (hLoops0 i hi).1

  have h_repNd_3 : ∀ j (hj : j < nL1), (repNd (nF + xCnt + nL0 + j)).val ∈ sm1.loops.getD j [] := by
    intro j hj
    have hv1 : ¬ (nF + xCnt + nL0 + j < nF + xCnt) := by omega
    have hv2 : ¬ (nF + xCnt + nL0 + j < nF + xCnt + nL0) := by omega
    have hv3 : nF + xCnt + nL0 + j < nVerts := by dsimp only [nVerts]; omega
    dsimp only [repNd]
    simp only [hv1, hv2, hv3, ↓reduceDIte]
    have hsub : nF + xCnt + nL0 + j - (nF + xCnt + nL0) = j := by omega
    rw [hsub]
    exact h_headD_mem _ 0 (hLoops1 j hj).1

  have h_repNd_find : ∀ v < nVerts, find (nodeDisk (repNd v).val) = find v := by
    intro v hv
    by_cases hv1 : v < nF + xCnt
    · rw [h_repNd_1 v hv1]
    · by_cases hv2 : v < nF + xCnt + nL0
      · let i := v - (nF + xCnt)
        have hi : i < nL0 := by omega
        have hv_eq : v = nF + xCnt + i := by omega
        rw [hv_eq]
        have hmem_i := h_repNd_2 i hi
        have hin_p2 : (nF + xCnt + i, nodeDisk (repNd (nF + xCnt + i)).val) ∈ pairs2 :=
          List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨_, hmem_i, rfl⟩⟩
        have hin_p : (nF + xCnt + i, nodeDisk (repNd (nF + xCnt + i)).val) ∈ pairs :=
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hin_p2)))
        have hd_lt : nodeDisk (repNd (nF + xCnt + i)).val < nVerts := by
          have := (hNodeDisk _ (repNd (nF + xCnt + i)).isLt).1; omega
        exact ((h_uf _ hd_lt).2.2 (nF + xCnt + i) (by omega)).mpr
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hin_p))
      · let j := v - (nF + xCnt + nL0)
        have hj : j < nL1 := by omega
        have hv_eq : v = nF + xCnt + nL0 + j := by omega
        rw [hv_eq]
        have hmem_j := h_repNd_3 j hj
        have hin_p3 : (nF + xCnt + nL0 + j, nodeDisk (repNd (nF + xCnt + nL0 + j)).val) ∈ pairs3 :=
          List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨_, hmem_j, rfl⟩⟩
        have hin_p : (nF + xCnt + nL0 + j, nodeDisk (repNd (nF + xCnt + nL0 + j)).val) ∈ pairs :=
          List.mem_append.mpr (Or.inr hin_p3)
        have hd_lt : nodeDisk (repNd (nF + xCnt + nL0 + j)).val < nVerts := by
          have := (hNodeDisk _ (repNd (nF + xCnt + nL0 + j)).isLt).1; omega
        exact ((h_uf _ hd_lt).2.2 (nF + xCnt + nL0 + j) (by omega)).mpr
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hin_p))

  have h_pairs_to_E01 : ∀ a b : ℕ,
      Relation.EqvGen (fun x y => (x, y) ∈ pairs) a b →
      (a < nVerts ↔ b < nVerts) ∧ (a < nVerts → Relation.EqvGen R01 (repNd a) (repNd b)) := by
    intro a b heqv
    induction heqv with
    | rel a b hab =>
      obtain ⟨ha_lt, hb_lt⟩ := h_pairs_lt (a, b) hab
      refine ⟨⟨fun _ => hb_lt, fun _ => ha_lt⟩, fun _ => ?_⟩
      dsimp only [pairs] at hab
      rcases List.mem_append.mp hab with hab12 | hab3
      · rcases List.mem_append.mp hab12 with hab1 | hab2
        · obtain ⟨p, hp_in, heq_ab⟩ := List.mem_map.mp hab1
          injection heq_ab with ha_eq hb_eq
          subst ha_eq; subst hb_eq
          rw [hSm0_glues] at hp_in
          obtain ⟨hp12, hp2_lt, _⟩ := hGluesSpec p hp_in
          have hp1_lt : p.1 < nNodes := by omega
          have hd1_lt : nodeDisk p.1 < nF + xCnt := (hNodeDisk p.1 hp1_lt).1
          have hd2_lt : nodeDisk p.2 < nF + xCnt := (hNodeDisk p.2 hp2_lt).1
          have he1 : Relation.EqvGen R01 (repNd (nodeDisk p.1)) ⟨p.1, hp1_lt⟩ :=
            h_disk_eq_to_E01 _ _ (h_repNd_1 (nodeDisk p.1) hd1_lt)
          have he_mid : Relation.EqvGen R01 ⟨p.1, hp1_lt⟩ ⟨p.2, hp2_lt⟩ :=
            Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl hp_in)))
          have he2 : Relation.EqvGen R01 ⟨p.2, hp2_lt⟩ (repNd (nodeDisk p.2)) :=
            h_disk_eq_to_E01 _ _ (h_repNd_1 (nodeDisk p.2) hd2_lt).symm
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ he1 he_mid) he2
        · obtain ⟨i, hi_r, he_i⟩ := List.mem_flatMap.mp hab2
          have hi : i < nL0 := List.mem_range.mp hi_r
          obtain ⟨nd, hnd_in, heq_ab⟩ := List.mem_map.mp he_i
          injection heq_ab with ha_eq hb_eq
          subst ha_eq; subst hb_eq
          have hnd_lt : nd < nNodes := ((hLoops0 i hi).2.2.1 nd hnd_in).1
          have hd_lt : nodeDisk nd < nF + xCnt := (hNodeDisk nd hnd_lt).1
          have hrep_in := h_repNd_2 i hi
          have he_loop : Relation.EqvGen R01 (repNd (nF + xCnt + i)) ⟨nd, hnd_lt⟩ :=
            h_Rsm0_sub _ _ ((hLoopsEqv0 i hi (repNd (nF + xCnt + i)) hrep_in ⟨nd, hnd_lt⟩).mp hnd_in)
          have he_disk : Relation.EqvGen R01 ⟨nd, hnd_lt⟩ (repNd (nodeDisk nd)) :=
            h_disk_eq_to_E01 _ _ (h_repNd_1 (nodeDisk nd) hd_lt).symm
          exact Relation.EqvGen.trans _ _ _ he_loop he_disk
      · obtain ⟨j, hj_r, he_j⟩ := List.mem_flatMap.mp hab3
        have hj : j < nL1 := List.mem_range.mp hj_r
        obtain ⟨nd, hnd_in, heq_ab⟩ := List.mem_map.mp he_j
        injection heq_ab with ha_eq hb_eq
        subst ha_eq; subst hb_eq
        have hnd_lt : nd < nNodes := ((hLoops1 j hj).2.2.1 nd hnd_in).1
        have hd_lt : nodeDisk nd < nF + xCnt := (hNodeDisk nd hnd_lt).1
        have hrep_in := h_repNd_3 j hj
        have he_loop : Relation.EqvGen R01 (repNd (nF + xCnt + nL0 + j)) ⟨nd, hnd_lt⟩ :=
          h_Rsm1_sub _ _ ((hLoopsEqv1 j hj (repNd (nF + xCnt + nL0 + j)) hrep_in ⟨nd, hnd_lt⟩).mp hnd_in)
        have he_disk : Relation.EqvGen R01 ⟨nd, hnd_lt⟩ (repNd (nodeDisk nd)) :=
          h_disk_eq_to_E01 _ _ (h_repNd_1 (nodeDisk nd) hd_lt).symm
        exact Relation.EqvGen.trans _ _ _ he_loop he_disk
    | refl a =>
      exact ⟨Iff.rfl, fun _ => Relation.EqvGen.refl _⟩
    | symm a b _ ih =>
      exact ⟨ih.1.symm, fun hb => Relation.EqvGen.symm _ _ (ih.2 (ih.1.mpr hb))⟩
    | trans a w b _ _ ih1 ih2 =>
      refine ⟨ih1.1.trans ih2.1, fun ha => ?_⟩
      exact Relation.EqvGen.trans _ _ _ (ih1.2 ha) (ih2.2 (ih1.1.mp ha))

  
  have hSurj : Function.Surjective ptComp := by
    intro rIdx
    let r := roots[rIdx.val]'rIdx.isLt
    have hr_mem : r ∈ roots := List.getElem_mem rIdx.isLt
    obtain ⟨hr_lt, hr_fix⟩ := (h_roots_mem r).mp hr_mem
    refine ⟨repNd r, ?_⟩
    have hd_lt : nodeDisk (repNd r).val < nVerts := by
      have := (hNodeDisk _ (repNd r).isLt).1; omega
    dsimp only [ptComp]
    rw [hVCompIff _ hd_lt rIdx, h_vRoot_getD _ hd_lt 0, h_repNd_find r hr_lt, hr_fix]
    exact Nat.beq_refl r

  have h_E01_to_find : ∀ x y : Fin nNodes,
      Relation.EqvGen R01 x y → find (nodeDisk x.val) = find (nodeDisk y.val) := by
    intro x y hE
    induction hE with
    | rel x y hxy =>
      have hx_vt : nodeDisk x.val < nVerts := by
        have := (hNodeDisk x.val x.isLt).1; dsimp only [nVerts]; omega
      have hy_vt : nodeDisk y.val < nVerts := by
        have := (hNodeDisk y.val y.isLt).1; dsimp only [nVerts]; omega
      rcases hxy with h0 | h1 | hg1 | hg2
      · rw [← h0, (hNodeDisk x.val x.isLt).2.1]
      · rw [← h1, (hNodeDisk x.val x.isLt).2.2.1]
      · have hg1' : (x.val, y.val) ∈ sm0.glues := by rw [hSm0_glues]; exact hg1
        have hp_in : (nodeDisk x.val, nodeDisk y.val) ∈ pairs :=
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
            (List.mem_map.mpr ⟨(x.val, y.val), hg1', rfl⟩))))
        exact ((h_uf _ hx_vt).2.2 _ hy_vt).mpr (Relation.EqvGen.rel _ _ hp_in)
      · have hg2' : (y.val, x.val) ∈ sm0.glues := by rw [hSm0_glues]; exact hg2
        have hp_in : (nodeDisk y.val, nodeDisk x.val) ∈ pairs :=
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
            (List.mem_map.mpr ⟨(y.val, x.val), hg2', rfl⟩))))
        exact ((h_uf _ hx_vt).2.2 _ hy_vt).mpr
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hp_in))
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

  
  have hKer : ∀ u v : Fin nNodes, ptComp u = ptComp v ↔ Relation.EqvGen R01 u v := by
    intro u v
    have hu_xc : nodeDisk u.val < nF + xCnt := (hNodeDisk u.val u.isLt).1
    have hv_xc : nodeDisk v.val < nF + xCnt := (hNodeDisk v.val v.isLt).1
    have hu_vt : nodeDisk u.val < nVerts := by dsimp only [nVerts]; omega
    have hv_vt : nodeDisk v.val < nVerts := by dsimp only [nVerts]; omega
    dsimp only [ptComp]
    rw [h_vComp_eq_iff _ hu_vt _ hv_vt]
    constructor
    · intro hf_eq
      have heqv_p := ((h_uf _ hu_vt).2.2 _ hv_vt).mp hf_eq
      have he_mid := (h_pairs_to_E01 _ _ heqv_p).2 hu_vt
      have he_L : Relation.EqvGen R01 u (repNd (nodeDisk u.val)) :=
        h_disk_eq_to_E01 _ _ (h_repNd_1 _ hu_xc).symm
      have he_R : Relation.EqvGen R01 (repNd (nodeDisk v.val)) v :=
        h_disk_eq_to_E01 _ _ (h_repNd_1 _ hv_xc)
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ he_L he_mid) he_R
    · exact h_E01_to_find u v

  
  have hBdry01 : ∀ (i : Fin nF) (nd : Fin nNodes),
      nd.val < kB → B.getD nd.val 0 ∈ c01.getD i.val [] → vComp i.val = ptComp nd := by
    intro i nd hlt hmem
    have hmemB : B.getD nd.val 0 ∈ B := by
      rw [h_getD_eq B nd.val hlt 0]; exact List.getElem_mem hlt
    have hi_eq : i.val = khCycleIdxOfPt c01 (B.getD nd.val 0) :=
      ((hc01_idx _ hmemB).2.2 i.val i.isLt).mp hmem
    dsimp only [ptComp]
    rw [h_nodeDisk_lt nd.val hlt, ← hi_eq]

  have hBdryL0 : ∀ (i : Fin nL0) (nd : Fin nNodes),
      nd.val ∈ sm0.loops.getD i.val [] → vComp (nF + xCnt + i.val) = ptComp nd := by
    intro i nd hmem
    have hin_p2 : (nF + xCnt + i.val, nodeDisk nd.val) ∈ pairs2 :=
      List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, List.mem_map.mpr ⟨nd.val, hmem, rfl⟩⟩
    have hin_p : (nF + xCnt + i.val, nodeDisk nd.val) ∈ pairs :=
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hin_p2)))
    have h1_lt : nF + xCnt + i.val < nVerts := by have := i.isLt; omega
    have h2_lt : nodeDisk nd.val < nVerts := by have := (hNodeDisk nd.val nd.isLt).1; omega
    dsimp only [ptComp]
    exact (h_vComp_eq_iff _ h1_lt _ h2_lt).mpr
      (((h_uf _ h1_lt).2.2 _ h2_lt).mpr (Relation.EqvGen.rel _ _ hin_p))

  have hBdryL1 : ∀ (j : Fin nL1) (nd : Fin nNodes),
      nd.val ∈ sm1.loops.getD j.val [] → vComp (nF + xCnt + nL0 + j.val) = ptComp nd := by
    intro j nd hmem
    have hin_p3 : (nF + xCnt + nL0 + j.val, nodeDisk nd.val) ∈ pairs3 :=
      List.mem_flatMap.mpr ⟨j.val, List.mem_range.mpr j.isLt, List.mem_map.mpr ⟨nd.val, hmem, rfl⟩⟩
    have hin_p : (nF + xCnt + nL0 + j.val, nodeDisk nd.val) ∈ pairs :=
      List.mem_append.mpr (Or.inr hin_p3)
    have h1_lt : nF + xCnt + nL0 + j.val < nVerts := by have := j.isLt; omega
    have h2_lt : nodeDisk nd.val < nVerts := by have := (hNodeDisk nd.val nd.isLt).1; omega
    dsimp only [ptComp]
    exact (h_vComp_eq_iff _ h1_lt _ h2_lt).mpr
      (((h_uf _ h1_lt).2.2 _ h2_lt).mpr (Relation.EqvGen.rel _ _ hin_p))

  
  have h_outRoots_getD : ∀ k < cOut.length,
      outRoots.getD k 0 = nodeDisk (ndOfLbl ((cOut.getD k []).headD 0)) := by
    intro k hk
    dsimp only [outRoots]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
        h_getD_eq cOut k hk []]
    dsimp only [Option.map, Option.getD]
    rw [h_ndOfLbl_sm0]

  
  have hOutLt : ∀ k < cOut.length, outRoots.getD k 0 < nF + xCnt := by
    intro k hk
    rw [h_outRoots_getD k hk]
    obtain ⟨hne, _, hmem_k⟩ := hcOut_in k hk
    have hhd_in : (cOut.getD k []).headD 0 ∈ cOut.getD k [] := h_headD_mem _ 0 hne
    have hhd_B : (cOut.getD k []).headD 0 ∈ bNew := (hmem_k _ hhd_in).1
    have hnd_lt : ndOfLbl ((cOut.getD k []).headD 0) < nNodes := (hNdLbl _ hhd_B).2.1
    exact (hNodeDisk _ hnd_lt).1

  have h_open_uniq : ∀ (lbl m : ℕ), (lbl, m) ∈ openPairs → lbl ∈ bNew ∧ m = ndOfLbl lbl := by
    intro lbl m hmem
    have hlbl_B : lbl ∈ bNew := by
      rw [← hOpenFst]
      exact List.mem_map_of_mem (f := Prod.fst) hmem
    refine ⟨hlbl_B, ?_⟩
    have hmem2 : (lbl, ndOfLbl lbl) ∈ openPairs := (hNdLbl lbl hlbl_B).1
    have hOpenFstNd : (openPairs.map Prod.fst).Nodup := hOpenFst.symm ▸ hbNew_nd
    obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.mp hmem2
    have hlen_map : (openPairs.map Prod.fst).length = openPairs.length := List.length_map _
    have hi₁' : i₁ < (openPairs.map Prod.fst).length := hlen_map ▸ hi₁
    have hi₂' : i₂ < (openPairs.map Prod.fst).length := hlen_map ▸ hi₂
    have hfst_eq : (openPairs.map Prod.fst)[i₁]'hi₁' = (openPairs.map Prod.fst)[i₂]'hi₂' := by
      rw [List.getElem_map, List.getElem_map, hget₁, hget₂]
    have hi_eq : i₁ = i₂ := (hOpenFstNd.getElem_inj_iff).mp hfst_eq
    subst hi_eq
    have hp_eq : (lbl, m) = (lbl, ndOfLbl lbl) := hget₁.symm.trans hget₂
    exact (Prod.mk.inj hp_eq).2

  have h_cOut_to_E01 : ∀ a b : ℕ,
      Relation.EqvGen (fun u v => khPartner sm0.mNew u = v ∨ khPartner sm1.mNew u = v) a b →
      (a ∈ bNew ↔ b ∈ bNew) ∧
      ∀ (ha : a ∈ bNew) (hb : b ∈ bNew),
        Relation.EqvGen R01 ⟨ndOfLbl a, (hNdLbl a ha).2.1⟩ ⟨ndOfLbl b, (hNdLbl b hb).2.1⟩ := by
    intro a b heqv
    induction heqv with
    | rel u v hr =>
      rcases hr with rfl | rfl
      · refine ⟨h_partner_mem bNew col' sm0.mNew hBip1 hSm0_mNew u, fun hu hv => ?_⟩
        exact h_Rsm0_sub _ _
          ((hOpenEqv0 u hu (khPartner sm0.mNew u) hv (hNdLbl u hu).2.1 (hNdLbl _ hv).2.1).mpr (Or.inr rfl))
      · refine ⟨h_partner_mem bNew col' sm1.mNew hBip1 hSm1_mNew u, fun hu hv => ?_⟩
        exact h_Rsm1_sub _ _
          ((hOpenEqv1 u hu (khPartner sm1.mNew u) hv (hNdLbl u hu).2.1 (hNdLbl _ hv).2.1).mpr (Or.inr rfl))
    | refl u =>
      exact ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _⟩
    | symm u v _ ih =>
      exact ⟨ih.1.symm, fun hv hu => Relation.EqvGen.symm _ _ (ih.2 hu hv)⟩
    | trans u w v _ _ ih1 ih2 =>
      refine ⟨ih1.1.trans ih2.1, fun hu hv => ?_⟩
      have hw : w ∈ bNew := ih1.1.mp hu
      exact Relation.EqvGen.trans _ _ _ (ih1.2 hu hw) (ih2.2 hw hv)

  
  have hBdryOut : ∀ (k : Fin cOut.length) (lbl : ℕ) (nd : Fin nNodes),
      lbl ∈ cOut.getD k.val [] → (lbl, nd.val) ∈ openPairs →
      vComp (outRoots.getD k.val 0) = ptComp nd := by
    intro k lbl nd hlbl_cyc hpair
    obtain ⟨hne, _, hmem_k⟩ := hcOut_in k.val k.isLt
    let hd := (cOut.getD k.val []).headD 0
    have hhd_cyc : hd ∈ cOut.getD k.val [] := h_headD_mem _ 0 hne
    have hhd_B : hd ∈ bNew := (hmem_k hd hhd_cyc).1
    obtain ⟨hlbl_B, hnd_eq⟩ := h_open_uniq lbl nd.val hpair
    have hidx_hd : k.val = khCycleIdxOfPt cOut hd := ((hcOut_idx hd hhd_B).2.2 k.val k.isLt).mp hhd_cyc
    have hidx_lbl : k.val = khCycleIdxOfPt cOut lbl := ((hcOut_idx lbl hlbl_B).2.2 k.val k.isLt).mp hlbl_cyc
    have heqv_out := (hcOut_eqv hd hhd_B lbl hlbl_B).mp (hidx_hd.symm.trans hidx_lbl)
    have hE := (h_cOut_to_E01 hd lbl heqv_out).2 hhd_B hlbl_B
    have hnd_fin : (⟨ndOfLbl lbl, (hNdLbl lbl hlbl_B).2.1⟩ : Fin nNodes) = nd :=
      Fin.ext hnd_eq.symm
    rw [hnd_fin] at hE
    rw [h_outRoots_getD k.val k.isLt]
    change ptComp ⟨ndOfLbl hd, (hNdLbl hd hhd_B).2.1⟩ = ptComp nd
    exact (hKer _ _).mpr hE

  exact ⟨ptComp, vComp, hRootsNd, hNodeDisk, hDiskSurj, hCrossInj, hCrossSad,
    hOutLt, hSurj, hVCompIff, hPtVComp, hKer, hBdry01, hBdryL0, hBdryL1, hBdryOut⟩


theorem chd_ps_jacques_orbit_genus_law : MatchingGenusSpec →
    ∀ (B : List ℕ) (col : ℕ → Bool) (c : Crossing) (s : Bool)
      (bNew : List ℕ) (col' : ℕ → Bool) (M0 M1 : KhMatching) (res0 res1 : Bool)
      (ptComp : Fin (B.length + 4) →
        Fin (((List.range ((khCyclesOfMatchings M0 M1).length +
          (if Bool.beq res0 res1 then 2 else 1) +
          (khSmoothCrossing B M0 c res0).loops.length +
          (khSmoothCrossing B M1 c res1).loops.length)).filter (fun r =>
            Nat.beq ((chdPsUfVRoot B (khCyclesOfMatchings M0 M1)
              (khSmoothCrossing B M0 c res0) (khSmoothCrossing B M1 c res1) res0 res1).getD r r) r)).length))
      (vComp : ℕ →
        Fin (((List.range ((khCyclesOfMatchings M0 M1).length +
          (if Bool.beq res0 res1 then 2 else 1) +
          (khSmoothCrossing B M0 c res0).loops.length +
          (khSmoothCrossing B M1 c res1).loops.length)).filter (fun r =>
            Nat.beq ((chdPsUfVRoot B (khCyclesOfMatchings M0 M1)
              (khSmoothCrossing B M0 c res0) (khSmoothCrossing B M1 c res1) res0 res1).getD r r) r)).length)),
      IsBipartiteFrontier B col →
      IsBipartiteFrontier bNew col' →
      ChdSmoothSpec B col c s bNew col' →
      IsBipartiteMatching B col M0 →
      IsBipartiteMatching B col M1 →
      (res0 && !res1) = false →
      ChdPsUfWitness B col c s M0 M1 res0 res1 ptComp vComp →
      let kB := B.length
      let nNodes := kB + 4
      let openNds := (chdCrossingPorts B c).2.map Prod.snd
      let sm0 := khSmoothCrossing B M0 c res0
      let sm1 := khSmoothCrossing B M1 c res1
      let c01 := khCyclesOfMatchings M0 M1
      let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
      let nF := c01.length
      let xCnt := if Bool.beq res0 res1 then 2 else 1
      let nL0 := sm0.loops.length
      let nL1 := sm1.loops.length
      let nVerts := nF + xCnt + nL0 + nL1
      let nodeDisk := chdPsNodeDisk B c01 res0 res1
      let vRoot := chdPsUfVRoot B c01 sm0 sm1 res0 res1
      let roots := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
      let edges := sm0.glues.map (fun (n1, _) => nodeDisk n1)
      let outRoots := cOut.map (fun cyc =>
        nodeDisk (((sm0.openPairs.find? (fun p => Nat.beq p.1 (cyc.headD 0))).map Prod.snd).getD 0))
      ∃ g : Fin roots.length → ℕ,
        (∀ rIdx : Fin roots.length,
          let r := roots[rIdx.val]'rIdx.isLt
          let vCnt := ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
          let eCnt := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
          let kOut := ((List.range outRoots.length).filter (fun idx =>
            Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)).length
          kOut + vCnt + 2 * g rIdx = 2 + eCnt) ∧
        (res0 = res1 →
          ∀ rIdx : Fin roots.length,
            let r := roots[rIdx.val]'rIdx.isLt
            let nFr := ((List.range nF).filter (fun i => Nat.beq (vRoot.getD i 0) r)).length
            let capsR := ((List.range nL0).filter (fun i =>
              Nat.beq (vRoot.getD (nF + xCnt + i) 0) r)).length
            let cupsR := ((List.range nL1).filter (fun j =>
              Nat.beq (vRoot.getD (nF + xCnt + nL0 + j) 0) r)).length
            let kOut := ((List.range outRoots.length).filter (fun idx =>
              Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)).length
            2 - 2 * (g rIdx : ℤ) - ((nFr + capsR + cupsR + kOut : ℕ) : ℤ) =
              ((Finset.univ.filter (fun nd : Fin nNodes =>
                nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx)).card : ℤ) -
              ((Finset.univ.filter (fun nd : Fin nNodes =>
                nd.val < kB ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx)).card : ℤ)) ∧
        (res0 = false → res1 = true → M0 = M1 →
          ∀ rIdx : Fin roots.length,
            let r := roots[rIdx.val]'rIdx.isLt
            let capsR := ((List.range nL0).filter (fun i =>
              Nat.beq (vRoot.getD (nF + xCnt + i) 0) r)).length
            let cupsR := ((List.range nL1).filter (fun j =>
              Nat.beq (vRoot.getD (nF + xCnt + nL0 + j) 0) r)).length
            let kOut := ((List.range outRoots.length).filter (fun idx =>
              Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)).length
            2 - 2 * (g rIdx : ℤ) - ((capsR + cupsR + kOut : ℕ) : ℤ) =
              ((Finset.univ.filter (fun nd : Fin nNodes =>
                nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx)).card : ℤ) -
              (if ptComp ⟨kB, Nat.lt_add_of_pos_right (by decide)⟩ = rIdx then 1 else 0)) :=
by
  intro hMG B col c s bNew col' M0 M1 res0 res1 ptComp vComp hBip0 hBip1 hSm hM0 hM1 hRes hWit
  unfold ChdSmoothSpec at hSm
  unfold ChdPsUfWitness at hWit
  dsimp only at hSm hWit ⊢
  let kB := B.length
  let nNodes := kB + 4
  let glues := (chdCrossingPorts B c).1
  let openPairs := (chdCrossingPorts B c).2
  let openNds := openPairs.map Prod.snd
  let ndOfLbl : ℕ → ℕ := fun lbl => ((openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
  let sm0 := khSmoothCrossing B M0 c res0
  let sm1 := khSmoothCrossing B M1 c res1
  let c01 := khCyclesOfMatchings M0 M1
  let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
  let nF := c01.length
  let xCnt := if Bool.beq res0 res1 then 2 else 1
  let nL0 := sm0.loops.length
  let nL1 := sm1.loops.length
  let nVerts := nF + xCnt + nL0 + nL1
  let nodeDisk := chdPsNodeDisk B c01 res0 res1
  let vRoot := chdPsUfVRoot B c01 sm0 sm1 res0 res1
  let roots := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
  let edges := sm0.glues.map (fun (n1, _) => nodeDisk n1)
  let outRoots := cOut.map (fun cyc =>
    nodeDisk (((sm0.openPairs.find? (fun p => Nat.beq p.1 (cyc.headD 0))).map Prod.snd).getD 0))
  let μ₀ := chdMatchAdj B M0 res0
  let μ₁ := chdMatchAdj B M1 res1
  let τ₀ := chdClosePartner B c sm0
  let τ₁ := chdClosePartner B c sm1
  let step₀ : ℕ → ℕ := fun nd => τ₀ (μ₀ nd)
  let step₁ : ℕ → ℕ := fun nd => τ₁ (μ₁ nd)
  let R₀₁ : Fin nNodes → Fin nNodes → Prop := fun x y =>
    μ₀ x.val = y.val ∨ μ₁ x.val = y.val ∨ (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues
  let R_sm0 : Fin nNodes → Fin nNodes → Prop := fun x y =>
    μ₀ x.val = y.val ∨ (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues
  let R_sm1 : Fin nNodes → Fin nNodes → Prop := fun x y =>
    μ₁ x.val = y.val ∨ (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues

  obtain ⟨hOpenFst_raw, hGluesNd_raw, hOpenNdsNd_raw, hGlueSpec_raw, _, hPartPerm_raw,
    hNdLbl_raw, _, hOpenSurj_raw, hSmWalk⟩ := hSm
  have hOpenFst : openPairs.map Prod.fst = bNew := hOpenFst_raw
  have hGluesNd : glues.Nodup := hGluesNd_raw
  have hOpenNdsNd : openNds.Nodup := hOpenNdsNd_raw
  have hGlueSpec : ∀ p ∈ glues, p.1 < p.2 ∧ p.2 < nNodes ∧
      chdNodeCol B col s p.1 ≠ chdNodeCol B col s p.2 := hGlueSpec_raw
  have hPartPerm : (glues.flatMap (fun p => [p.1, p.2]) ++ openNds).Perm (List.range nNodes) := hPartPerm_raw
  have hNdLbl : ∀ lbl ∈ bNew, (lbl, ndOfLbl lbl) ∈ openPairs ∧ ndOfLbl lbl < nNodes ∧
      ndOfLbl lbl ∈ openNds ∧ col' lbl = chdNodeCol B col s (ndOfLbl lbl) := hNdLbl_raw
  have hOpenSurj : ∀ nd ∈ openNds, ∃ lbl ∈ bNew, ndOfLbl lbl = nd := hOpenSurj_raw

  obtain ⟨_, hSm0Glues_raw, _, hSm0MNew_raw, hμ₀_raw, hμ₀_B_raw, hμ₀_X_raw, hτ₀_raw,
    hLoops0_raw, hLoopsDisj0_raw, _, hLoopOrOpen0_raw, hOpenEqv0_raw, hLoopStep0_raw, hOpenStep0_raw⟩ :=
    hSmWalk M0 res0 hM0
  have hSm0Glues : sm0.glues = glues := hSm0Glues_raw
  have hSm0MNew : IsBipartiteMatching bNew col' sm0.mNew := hSm0MNew_raw
  have hμ₀ : ∀ nd < nNodes, μ₀ nd < nNodes ∧ μ₀ (μ₀ nd) = nd ∧ μ₀ nd ≠ nd ∧
      chdNodeCol B col s (μ₀ nd) = !chdNodeCol B col s nd := hμ₀_raw
  have hμ₀_B : ∀ nd < kB, μ₀ nd < kB ∧ B.getD (μ₀ nd) 0 = khPartner M0 (B.getD nd 0) := hμ₀_B_raw
  have hμ₀_X : ∀ j < 4, μ₀ (kB + j) = kB +
      (if res0 then match j with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
       else match j with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) := hμ₀_X_raw
  have hτ₀ : ∀ nd < nNodes, τ₀ nd < nNodes ∧ τ₀ (τ₀ nd) = nd ∧ τ₀ nd ≠ nd ∧
      chdNodeCol B col s (τ₀ nd) = !chdNodeCol B col s nd := hτ₀_raw
  have hLoops0 : ∀ i < nL0, sm0.loops.getD i [] ≠ [] ∧
      List.Pairwise (· < ·) (sm0.loops.getD i []) ∧
      (∀ x ∈ sm0.loops.getD i [], x < nNodes ∧ x ∉ openNds) ∧
      (∃ x ∈ sm0.loops.getD i [], chdNodeCol B col s x = true) := hLoops0_raw
  have hLoopsDisj0 : ∀ i < nL0, ∀ j < nL0, ∀ x,
      x ∈ sm0.loops.getD i [] → x ∈ sm0.loops.getD j [] → i = j := hLoopsDisj0_raw
  have hLoopOrOpen0 : ∀ u : Fin nNodes,
      (∃ i < nL0, u.val ∈ sm0.loops.getD i []) ↔
        ¬ (∃ lbl ∈ bNew, ∃ h : ndOfLbl lbl < nNodes, Relation.EqvGen R_sm0 u ⟨ndOfLbl lbl, h⟩) :=
    hLoopOrOpen0_raw
  have hOpenEqv0 : ∀ lbl ∈ bNew, ∀ lbl' ∈ bNew, ∀ (h₁ : ndOfLbl lbl < nNodes) (h₂ : ndOfLbl lbl' < nNodes),
      Relation.EqvGen R_sm0 ⟨ndOfLbl lbl, h₁⟩ ⟨ndOfLbl lbl', h₂⟩ ↔
        lbl' = lbl ∨ lbl' = khPartner sm0.mNew lbl := hOpenEqv0_raw
  have hLoopStep0 : ∀ i < nL0, ∀ u < nNodes, ∀ v < nNodes,
      chdNodeCol B col s u = true → chdNodeCol B col s v = true →
      u ∈ sm0.loops.getD i [] →
      ((∃ t : ℕ, (step₀^[t]) u = v) ↔ v ∈ sm0.loops.getD i []) := hLoopStep0_raw
  have hOpenStep0 : ∀ lbl ∈ bNew, col' lbl = true →
      ∃ L : ℕ,
        (∀ t ≤ L, μ₀ ((step₀^[t]) (ndOfLbl lbl)) ∈ openNds ↔ t = L) ∧
        μ₀ ((step₀^[L]) (ndOfLbl lbl)) = ndOfLbl (khPartner sm0.mNew lbl) ∧
        (step₀^[L + 1]) (ndOfLbl lbl) = ndOfLbl lbl ∧
        (∀ (h₀ : ndOfLbl lbl < nNodes) (v : Fin nNodes),
          chdNodeCol B col s v.val = true →
          (Relation.EqvGen R_sm0 ⟨ndOfLbl lbl, h₀⟩ v ↔ ∃ t ≤ L, (step₀^[t]) (ndOfLbl lbl) = v.val)) :=
    hOpenStep0_raw

  obtain ⟨_, _, _, hSm1MNew_raw, hμ₁_raw, hμ₁_B_raw, hμ₁_X_raw, hτ₁_raw,
    hLoops1_raw, hLoopsDisj1_raw, hLoopsEqv1_raw, hLoopOrOpen1_raw, hOpenEqv1_raw,
    hLoopStep1_raw, hOpenStep1_raw⟩ := hSmWalk M1 res1 hM1
  have hSm1MNew : IsBipartiteMatching bNew col' sm1.mNew := hSm1MNew_raw
  have hμ₁ : ∀ nd < nNodes, μ₁ nd < nNodes ∧ μ₁ (μ₁ nd) = nd ∧ μ₁ nd ≠ nd ∧
      chdNodeCol B col s (μ₁ nd) = !chdNodeCol B col s nd := hμ₁_raw
  have hμ₁_B : ∀ nd < kB, μ₁ nd < kB ∧ B.getD (μ₁ nd) 0 = khPartner M1 (B.getD nd 0) := hμ₁_B_raw
  have hμ₁_X : ∀ j < 4, μ₁ (kB + j) = kB +
      (if res1 then match j with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
       else match j with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2) := hμ₁_X_raw
  have hLoops1 : ∀ i < nL1, sm1.loops.getD i [] ≠ [] ∧
      List.Pairwise (· < ·) (sm1.loops.getD i []) ∧
      (∀ x ∈ sm1.loops.getD i [], x < nNodes ∧ x ∉ openNds) ∧
      (∃ x ∈ sm1.loops.getD i [], chdNodeCol B col s x = true) := hLoops1_raw
  have hLoopsDisj1 : ∀ i < nL1, ∀ j < nL1, ∀ x,
      x ∈ sm1.loops.getD i [] → x ∈ sm1.loops.getD j [] → i = j := hLoopsDisj1_raw
  have hLoopsEqv1 : ∀ i < nL1, ∀ u : Fin nNodes, u.val ∈ sm1.loops.getD i [] →
      ∀ v : Fin nNodes, (v.val ∈ sm1.loops.getD i [] ↔ Relation.EqvGen R_sm1 u v) := hLoopsEqv1_raw
  have hLoopOrOpen1 : ∀ u : Fin nNodes,
      (∃ i < nL1, u.val ∈ sm1.loops.getD i []) ↔
        ¬ (∃ lbl ∈ bNew, ∃ h : ndOfLbl lbl < nNodes, Relation.EqvGen R_sm1 u ⟨ndOfLbl lbl, h⟩) :=
    hLoopOrOpen1_raw
  have hOpenEqv1 : ∀ lbl ∈ bNew, ∀ lbl' ∈ bNew, ∀ (h₁ : ndOfLbl lbl < nNodes) (h₂ : ndOfLbl lbl' < nNodes),
      Relation.EqvGen R_sm1 ⟨ndOfLbl lbl, h₁⟩ ⟨ndOfLbl lbl', h₂⟩ ↔
        lbl' = lbl ∨ lbl' = khPartner sm1.mNew lbl := hOpenEqv1_raw
  have hLoopStep1 : ∀ i < nL1, ∀ u < nNodes, ∀ v < nNodes,
      chdNodeCol B col s u = true → chdNodeCol B col s v = true →
      u ∈ sm1.loops.getD i [] →
      ((∃ t : ℕ, (step₁^[t]) u = v) ↔ v ∈ sm1.loops.getD i []) := hLoopStep1_raw
  have hOpenStep1 : ∀ lbl ∈ bNew, col' lbl = true →
      ∃ L : ℕ,
        (∀ t ≤ L, μ₁ ((step₁^[t]) (ndOfLbl lbl)) ∈ openNds ↔ t = L) ∧
        μ₁ ((step₁^[L]) (ndOfLbl lbl)) = ndOfLbl (khPartner sm1.mNew lbl) ∧
        (step₁^[L + 1]) (ndOfLbl lbl) = ndOfLbl lbl ∧
        (∀ (h₀ : ndOfLbl lbl < nNodes) (v : Fin nNodes),
          chdNodeCol B col s v.val = true →
          (Relation.EqvGen R_sm1 ⟨ndOfLbl lbl, h₀⟩ v ↔ ∃ t ≤ L, (step₁^[t]) (ndOfLbl lbl) = v.val)) :=
    hOpenStep1_raw
  clear hSmWalk hOpenFst_raw hGluesNd_raw hOpenNdsNd_raw hGlueSpec_raw hPartPerm_raw
    hNdLbl_raw hOpenSurj_raw hSm0Glues_raw hSm0MNew_raw hμ₀_raw hμ₀_B_raw hμ₀_X_raw hτ₀_raw
    hLoops0_raw hLoopsDisj0_raw hLoopOrOpen0_raw hOpenEqv0_raw hLoopStep0_raw hOpenStep0_raw
    hSm1MNew_raw hμ₁_raw hμ₁_B_raw hμ₁_X_raw hτ₁_raw hLoops1_raw hLoopsDisj1_raw hLoopsEqv1_raw
    hLoopOrOpen1_raw hOpenEqv1_raw hLoopStep1_raw hOpenStep1_raw

  obtain ⟨_, hDisk_raw, hDiskSurj_raw, hDiskInjEq_raw, hDiskSad_raw, hOutLt_raw, hPtSurj_raw,
    hVCompIff_raw, hVCompPt_raw, hKer_raw, _, hBdryL0_raw, hBdryL1_raw, hBdryOut_raw⟩ := hWit
  have hDisk : ∀ nd < nNodes, nodeDisk nd < nF + xCnt ∧
      nodeDisk (μ₀ nd) = nodeDisk nd ∧ nodeDisk (μ₁ nd) = nodeDisk nd ∧
      (nd < kB → nodeDisk nd < nF) ∧ (kB ≤ nd → nF ≤ nodeDisk nd) := hDisk_raw
  have hDiskSurj : ∀ v < nF + xCnt, ∃ nd : Fin nNodes,
      chdNodeCol B col s nd.val = true ∧ nodeDisk nd.val = v := hDiskSurj_raw
  have hDiskInjEq : res0 = res1 → ∀ u₁ u₂ : Fin nNodes, kB ≤ u₁.val → kB ≤ u₂.val →
      chdNodeCol B col s u₁.val = true → chdNodeCol B col s u₂.val = true →
      nodeDisk u₁.val = nodeDisk u₂.val → u₁ = u₂ := hDiskInjEq_raw
  have hDiskSad : res0 = false → res1 = true → ∀ j < 4, nodeDisk (kB + j) = nF := hDiskSad_raw
  have hOutLt : ∀ k < cOut.length, outRoots.getD k 0 < nF + xCnt := hOutLt_raw
  have hPtSurj : Function.Surjective ptComp := hPtSurj_raw
  have hVCompIff : ∀ v < nVerts, ∀ rIdx : Fin roots.length,
      (vComp v = rIdx ↔ Nat.beq (vRoot.getD v 0) (roots[rIdx.val]'rIdx.isLt) = true) := hVCompIff_raw
  have hVCompPt : ∀ nd : Fin nNodes, vComp (nodeDisk nd.val) = ptComp nd := hVCompPt_raw
  have hKer : ∀ u v : Fin nNodes, ptComp u = ptComp v ↔ Relation.EqvGen R₀₁ u v := hKer_raw
  have hBdryL0 : ∀ (i : Fin nL0) (nd : Fin nNodes),
      nd.val ∈ sm0.loops.getD i.val [] → vComp (nF + xCnt + i.val) = ptComp nd := hBdryL0_raw
  have hBdryL1 : ∀ (j : Fin nL1) (nd : Fin nNodes),
      nd.val ∈ sm1.loops.getD j.val [] → vComp (nF + xCnt + nL0 + j.val) = ptComp nd := hBdryL1_raw
  have hBdryOut : ∀ (k : Fin cOut.length) (lbl : ℕ) (nd : Fin nNodes),
      lbl ∈ cOut.getD k.val [] → (lbl, nd.val) ∈ openPairs →
      vComp (outRoots.getD k.val 0) = ptComp nd := hBdryOut_raw
  clear hDisk_raw hDiskSurj_raw hDiskInjEq_raw hDiskSad_raw hOutLt_raw hPtSurj_raw
    hVCompIff_raw hVCompPt_raw hKer_raw hBdryL0_raw hBdryL1_raw hBdryOut_raw

  obtain ⟨hB_pw, _, _, _, hM_spec_B, _, hCycs_B⟩ := hMG.2 B col hBip0
  have hB_nd : B.Nodup := hB_pw.nodup
  obtain ⟨_, _, _, hPairs_M0, hPart_M0⟩ := hM_spec_B M0 hM0
  obtain ⟨_, _, _, hPairs_M1, hPart_M1⟩ := hM_spec_B M1 hM1
  obtain ⟨_, _, _, _, hC01_eqv_raw⟩ := hCycs_B M0 M1 hM0 hM1
  have hC01_eqv : ∀ x ∈ B, ∀ y ∈ B,
      (khCycleIdxOfPt c01 x = khCycleIdxOfPt c01 y ↔
        Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v) x y) := hC01_eqv_raw
  clear hM_spec_B hCycs_B hC01_eqv_raw

  obtain ⟨hbNew_pw, _, _, _, hM_spec_new, _, hCycs_new⟩ := hMG.2 bNew col' hBip1
  have hbNew_nd : bNew.Nodup := hbNew_pw.nodup
  obtain ⟨_, _, _, hPairs_sm0, hPart_sm0⟩ := hM_spec_new sm0.mNew hSm0MNew
  obtain ⟨_, _, _, hPairs_sm1, hPart_sm1⟩ := hM_spec_new sm1.mNew hSm1MNew
  obtain ⟨_, _, hCOut_in_raw, hCOut_idx_raw, hCOut_eqv_raw⟩ := hCycs_new sm0.mNew sm1.mNew hSm0MNew hSm1MNew
  have hCOut_in : ∀ i < cOut.length, cOut.getD i [] ≠ [] ∧
      List.Pairwise (· < ·) (cOut.getD i []) ∧
      (∀ x ∈ cOut.getD i [], x ∈ bNew ∧
        khPartner sm0.mNew x ∈ cOut.getD i [] ∧ khPartner sm1.mNew x ∈ cOut.getD i []) := hCOut_in_raw
  have hCOut_idx : ∀ x ∈ bNew, khCycleIdxOfPt cOut x < cOut.length ∧
      x ∈ cOut.getD (khCycleIdxOfPt cOut x) [] ∧
      (∀ i < cOut.length, x ∈ cOut.getD i [] ↔ i = khCycleIdxOfPt cOut x) := hCOut_idx_raw
  have hCOut_eqv : ∀ x ∈ bNew, ∀ y ∈ bNew,
      (khCycleIdxOfPt cOut x = khCycleIdxOfPt cOut y ↔
        Relation.EqvGen (fun u v => khPartner sm0.mNew u = v ∨ khPartner sm1.mNew u = v) x y) := hCOut_eqv_raw
  clear hM_spec_new hCycs_new hCOut_in_raw hCOut_idx_raw hCOut_eqv_raw

  
  have h_getD_eq : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length), l.getD i 0 = l[i] := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons a as ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

  have h_find_mem_pred : ∀ (ps : List (ℕ × ℕ)) (q : ℕ × ℕ → Bool) (uv : ℕ × ℕ),
      ps.find? q = some uv → uv ∈ ps ∧ q uv = true := by
    intro ps q uv
    induction ps with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.find?_cons]
      cases hq : q hd
      · intro h; obtain ⟨hm, hp⟩ := ih h; exact ⟨List.mem_cons_of_mem hd hm, hp⟩
      · intro h; injection h with h_eq; subst h_eq; exact ⟨List.mem_cons_self, hq⟩

  have h_partner_fix : ∀ (L : List ℕ) (M : KhMatching),
      (∀ p ∈ M, p.1 ∈ L ∧ p.2 ∈ L) → ∀ z : ℕ, z ∉ L → khPartner M z = z := by
    intro L M hM_in z hz
    unfold khPartner
    cases hfind : M.find? (fun p => Nat.beq p.1 z || Nat.beq p.2 z) with
    | none => rfl
    | some uv =>
      exfalso
      obtain ⟨huv_mem, hpred⟩ := h_find_mem_pred M _ uv hfind
      obtain ⟨huL, hvL⟩ := hM_in uv huv_mem
      simp only [Bool.or_eq_true, Nat.beq_eq] at hpred
      rcases hpred with rfl | rfl <;> exact hz ‹_›

  have h_beq_false : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false :=
    fun x y hne => Bool.eq_false_iff.mpr (fun h => hne (Nat.eq_of_beq_eq_true h))

  have h_flat_find : ∀ (L : List (ℕ × ℕ)) (x y : ℕ),
      (L.flatMap (fun p => [p.1, p.2])).Nodup → (x, y) ∈ L →
      L.find? (fun p => Nat.beq p.1 x || Nat.beq p.2 x) = some (x, y) ∧
      L.find? (fun p => Nat.beq p.1 y || Nat.beq p.2 y) = some (x, y) := by
    intro L x y
    induction L with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, not_or]
      rintro ⟨⟨hab_not, ha_tl⟩, hb_tl, hnd_tl⟩ hmem
      rcases hmem with h_eq | h_in_tl
      · injection h_eq with ha hb
        subst ha hb
        simp
      · have hx_tl : x ∈ tl.flatMap (fun p => [p.1, p.2]) :=
          List.mem_flatMap.mpr ⟨(x, y), h_in_tl, by simp⟩
        have hy_tl : y ∈ tl.flatMap (fun p => [p.1, p.2]) :=
          List.mem_flatMap.mpr ⟨(x, y), h_in_tl, by simp⟩
        have hax : a ≠ x := fun h => ha_tl (h ▸ hx_tl)
        have hbx : b ≠ x := fun h => hb_tl (h ▸ hx_tl)
        have hay : a ≠ y := fun h => ha_tl (h ▸ hy_tl)
        have hby : b ≠ y := fun h => hb_tl (h ▸ hy_tl)
        have hq1 : (Nat.beq a x || Nat.beq b x) = false := by
          rw [h_beq_false a x hax, h_beq_false b x hbx]; rfl
        have hq2 : (Nat.beq a y || Nat.beq b y) = false := by
          rw [h_beq_false a y hay, h_beq_false b y hby]; rfl
        simp only [List.find?_cons, hq1, hq2]
        exact ih hnd_tl h_in_tl

  have h_flat_inj : ∀ (L : List (ℕ × ℕ)) (p q : ℕ × ℕ) (z : ℕ),
      (L.flatMap (fun r => [r.1, r.2])).Nodup → p ∈ L → q ∈ L →
      (z = p.1 ∨ z = p.2) → (z = q.1 ∨ z = q.2) → p = q := by
    intro L p q z
    induction L with
    | nil => intro _ hp; cases hp
    | cons hd tl ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, not_or]
      rintro ⟨⟨_, ha_tl⟩, hb_tl, hnd_tl⟩ hp hq hzp hzq
      have hz_mem : ∀ r : ℕ × ℕ, r ∈ tl → (z = r.1 ∨ z = r.2) →
          z ∈ tl.flatMap (fun w => [w.1, w.2]) := by
        intro r hr hzr
        exact List.mem_flatMap.mpr ⟨r, hr, by simp [hzr]⟩
      rcases hp with rfl | hp_tl <;> rcases hq with rfl | hq_tl
      · rfl
      · exfalso
        have hztl := hz_mem q hq_tl hzq
        rcases hzp with rfl | rfl
        · exact ha_tl hztl
        · exact hb_tl hztl
      · exfalso
        have hztl := hz_mem p hp_tl hzp
        rcases hzq with rfl | rfl
        · exact ha_tl hztl
        · exact hb_tl hztl
      · exact ih hnd_tl hp_tl hq_tl hzp hzq

  have h_fst_find : ∀ (L : List (ℕ × ℕ)) (a b : ℕ),
      (L.map Prod.fst).Nodup → (a, b) ∈ L →
      L.find? (fun p => Nat.beq p.1 a) = some (a, b) := by
    intro L a b
    induction L with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons]
      rintro ⟨ha_not, hnd_tl⟩ hmem
      rcases hmem with rfl | h_tl
      · simp
      · have ha_in : a ∈ tl.map Prod.fst := List.mem_map.mpr ⟨(a, b), h_tl, rfl⟩
        have hne : hd.1 ≠ a := fun h => ha_not (h ▸ ha_in)
        simp only [List.find?_cons, h_beq_false hd.1 a hne]
        exact ih hnd_tl h_tl

  have h_snd_find : ∀ (L : List (ℕ × ℕ)) (a b : ℕ),
      (L.map Prod.snd).Nodup → (a, b) ∈ L →
      L.find? (fun p => Nat.beq p.2 b) = some (a, b) := by
    intro L a b
    induction L with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_cons]
      rintro ⟨hb_not, hnd_tl⟩ hmem
      rcases hmem with rfl | h_tl
      · simp
      · have hb_in : b ∈ tl.map Prod.snd := List.mem_map.mpr ⟨(a, b), h_tl, rfl⟩
        have hne : hd.2 ≠ b := fun h => hb_not (h ▸ hb_in)
        simp only [List.find?_cons, h_beq_false hd.2 b hne]
        exact ih hnd_tl h_tl

  
  let PosPort : Type := { u : Fin nNodes // chdNodeCol B col s u.val = true }

  have h_α_fwd : ∀ u : PosPort,
      μ₁ (μ₀ u.val.val) < nNodes ∧ chdNodeCol B col s (μ₁ (μ₀ u.val.val)) = true := by
    intro u
    obtain ⟨hm0_lt, _, _, hm0_col⟩ := hμ₀ u.val.val u.val.isLt
    obtain ⟨hm1_lt, _, _, hm1_col⟩ := hμ₁ (μ₀ u.val.val) hm0_lt
    refine ⟨hm1_lt, ?_⟩
    rw [hm1_col, hm0_col, u.property]
    rfl

  have h_α_inv : ∀ u : PosPort,
      μ₀ (μ₁ u.val.val) < nNodes ∧ chdNodeCol B col s (μ₀ (μ₁ u.val.val)) = true := by
    intro u
    obtain ⟨hm1_lt, _, _, hm1_col⟩ := hμ₁ u.val.val u.val.isLt
    obtain ⟨hm0_lt, _, _, hm0_col⟩ := hμ₀ (μ₁ u.val.val) hm1_lt
    refine ⟨hm0_lt, ?_⟩
    rw [hm0_col, hm1_col, u.property]
    rfl

  let α : Equiv.Perm PosPort :=
    { toFun := fun u => ⟨⟨μ₁ (μ₀ u.val.val), (h_α_fwd u).1⟩, (h_α_fwd u).2⟩
      invFun := fun u => ⟨⟨μ₀ (μ₁ u.val.val), (h_α_inv u).1⟩, (h_α_inv u).2⟩
      left_inv := fun u => by
        apply Subtype.ext; apply Fin.ext; dsimp only
        have hm0_lt := (hμ₀ u.val.val u.val.isLt).1
        rw [(hμ₁ (μ₀ u.val.val) hm0_lt).2.1, (hμ₀ u.val.val u.val.isLt).2.1]
      right_inv := fun u => by
        apply Subtype.ext; apply Fin.ext; dsimp only
        have hm1_lt := (hμ₁ u.val.val u.val.isLt).1
        rw [(hμ₀ (μ₁ u.val.val) hm1_lt).2.1, (hμ₁ u.val.val u.val.isLt).2.1] }

  have h_β_fwd : ∀ u : PosPort,
      τ₀ (μ₁ u.val.val) < nNodes ∧ chdNodeCol B col s (τ₀ (μ₁ u.val.val)) = true := by
    intro u
    obtain ⟨hm1_lt, _, _, hm1_col⟩ := hμ₁ u.val.val u.val.isLt
    obtain ⟨ht0_lt, _, _, ht0_col⟩ := hτ₀ (μ₁ u.val.val) hm1_lt
    refine ⟨ht0_lt, ?_⟩
    rw [ht0_col, hm1_col, u.property]
    rfl

  have h_β_inv : ∀ u : PosPort,
      μ₁ (τ₀ u.val.val) < nNodes ∧ chdNodeCol B col s (μ₁ (τ₀ u.val.val)) = true := by
    intro u
    obtain ⟨ht0_lt, _, _, ht0_col⟩ := hτ₀ u.val.val u.val.isLt
    obtain ⟨hm1_lt, _, _, hm1_col⟩ := hμ₁ (τ₀ u.val.val) ht0_lt
    refine ⟨hm1_lt, ?_⟩
    rw [hm1_col, ht0_col, u.property]
    rfl

  let β : Equiv.Perm PosPort :=
    { toFun := fun u => ⟨⟨τ₀ (μ₁ u.val.val), (h_β_fwd u).1⟩, (h_β_fwd u).2⟩
      invFun := fun u => ⟨⟨μ₁ (τ₀ u.val.val), (h_β_inv u).1⟩, (h_β_inv u).2⟩
      left_inv := fun u => by
        apply Subtype.ext; apply Fin.ext; dsimp only
        have hm1_lt := (hμ₁ u.val.val u.val.isLt).1
        rw [(hτ₀ (μ₁ u.val.val) hm1_lt).2.1, (hμ₁ u.val.val u.val.isLt).2.1]
      right_inv := fun u => by
        apply Subtype.ext; apply Fin.ext; dsimp only
        have ht0_lt := (hτ₀ u.val.val u.val.isLt).1
        rw [(hμ₁ (τ₀ u.val.val) ht0_lt).2.1, (hτ₀ u.val.val u.val.isLt).2.1] }

  have hα_val : ∀ u : PosPort, (α u).val.val = μ₁ (μ₀ u.val.val) := fun _ => rfl
  have hβ_val : ∀ u : PosPort, (β u).val.val = τ₀ (μ₁ u.val.val) := fun _ => rfl
  have hβα_val : ∀ u : PosPort, ((β * α) u).val.val = step₀ u.val.val := by
    intro u
    rw [Equiv.Perm.mul_apply, hβ_val, hα_val]
    have hm0_lt := (hμ₀ u.val.val u.val.isLt).1
    rw [(hμ₁ (μ₀ u.val.val) hm0_lt).2.1]

  have h_sc_pow : ∀ (σ : Equiv.Perm PosPort) (u v : PosPort),
      σ.SameCycle u v ↔ ∃ t : ℕ, (σ ^ t) u = v := by
    intro σ u v
    constructor
    · intro hsc
      obtain ⟨t, _, _, ht⟩ := Equiv.Perm.SameCycle.exists_pow_eq σ hsc
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨(t : ℤ), by simpa [zpow_natCast] using ht⟩

  
  let flatGlues := glues.flatMap (fun p => [p.1, p.2])
  have h_app_nd : (flatGlues ++ openNds).Nodup :=
    hPartPerm.nodup_iff.mpr List.nodup_range
  obtain ⟨hFlatNd, _, hDisjGO⟩ := List.nodup_append.mp h_app_nd

  have h_close_glue : ∀ (sm : KhSmoothData) (x y : ℕ),
      (x, y) ∈ glues →
      chdClosePartner B c sm x = y ∧ chdClosePartner B c sm y = x := by
    intro sm x y hxy
    have hlt : x < y := (hGlueSpec (x, y) hxy).1
    have hne : Nat.beq x y = false := h_beq_false x y (Nat.ne_of_lt hlt)
    obtain ⟨hf1, hf2⟩ := h_flat_find glues x y hFlatNd hxy
    unfold chdClosePartner
    change (match glues.find? (fun p => Nat.beq p.1 x || Nat.beq p.2 x) with
        | some (n1, n2) => if Nat.beq n1 x then n2 else n1
        | none => _) = y ∧
      (match glues.find? (fun p => Nat.beq p.1 y || Nat.beq p.2 y) with
        | some (n1, n2) => if Nat.beq n1 y then n2 else n1
        | none => _) = x
    rw [hf1, hf2]
    simp [hne]

  have hτ_not_open : ∀ m : ℕ, m < nNodes → m ∉ openNds →
      ((m, τ₀ m) ∈ glues ∨ (τ₀ m, m) ∈ glues) ∧ τ₀ m = τ₁ m := by
    intro m hm_lt hm_not_op
    have hm_range : m ∈ List.range nNodes := List.mem_range.mpr hm_lt
    have hm_app : m ∈ flatGlues ++ openNds := hPartPerm.mem_iff.mpr hm_range
    have hm_flat : m ∈ flatGlues := by
      rcases List.mem_append.mp hm_app with h1 | h2
      · exact h1
      · exact absurd h2 hm_not_op
    obtain ⟨⟨x, y⟩, hxy_in, hm_xy⟩ := List.mem_flatMap.mp hm_flat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_xy
    have hc0 := h_close_glue sm0 x y hxy_in
    have hc1 := h_close_glue sm1 x y hxy_in
    rcases hm_xy with rfl | rfl
    · refine ⟨Or.inl ?_, ?_⟩
      · dsimp [τ₀]; rw [hc0.1]; exact hxy_in
      · dsimp [τ₀, τ₁]; rw [hc0.1, hc1.1]
    · refine ⟨Or.inr ?_, ?_⟩
      · dsimp [τ₀]; rw [hc0.2]; exact hxy_in
      · dsimp [τ₀, τ₁]; rw [hc0.2, hc1.2]

  have hτ₀_open : ∀ lbl ∈ bNew,
      τ₀ (ndOfLbl lbl) = ndOfLbl (khPartner sm0.mNew lbl) := by
    intro lbl hlbl
    obtain ⟨hop_mem, _, hnd_op, _⟩ := hNdLbl lbl hlbl
    have hnd_not_flat : ndOfLbl lbl ∉ flatGlues := fun hf => hDisjGO _ hf _ hnd_op rfl
    have hg_none : glues.find? (fun p => Nat.beq p.1 (ndOfLbl lbl) || Nat.beq p.2 (ndOfLbl lbl)) = none := by
      cases hf : glues.find? (fun p => Nat.beq p.1 (ndOfLbl lbl) || Nat.beq p.2 (ndOfLbl lbl)) with
      | none => rfl
      | some uv =>
        exfalso
        obtain ⟨huv_in, hpred⟩ := h_find_mem_pred glues _ uv hf
        simp only [Bool.or_eq_true, Nat.beq_eq] at hpred
        apply hnd_not_flat
        refine List.mem_flatMap.mpr ⟨uv, huv_in, ?_⟩
        rcases hpred with h1 | h2
        · simp [h1]
        · simp [h2]
    have hop_fst_nd : (openPairs.map Prod.fst).Nodup := by rw [hOpenFst]; exact hbNew_nd
    have hf_snd : openPairs.find? (fun p => Nat.beq p.2 (ndOfLbl lbl)) = some (lbl, ndOfLbl lbl) :=
      h_snd_find openPairs lbl (ndOfLbl lbl) hOpenNdsNd hop_mem
    let lbl' := khPartner sm0.mNew lbl
    have hlbl'_B : lbl' ∈ bNew := (hPart_sm0 lbl hlbl).1
    have hop_mem' : (lbl', ndOfLbl lbl') ∈ openPairs := (hNdLbl lbl' hlbl'_B).1
    have hf_fst' : openPairs.find? (fun p => Nat.beq p.1 lbl') = some (lbl', ndOfLbl lbl') :=
      h_fst_find openPairs lbl' (ndOfLbl lbl') hop_fst_nd hop_mem'
    dsimp only [τ₀]
    unfold chdClosePartner
    change (match glues.find? (fun p : ℕ × ℕ => Nat.beq p.1 (ndOfLbl lbl) || Nat.beq p.2 (ndOfLbl lbl)) with
      | some (n1, n2) => if Nat.beq n1 (ndOfLbl lbl) then n2 else n1
      | none =>
          let l0 := ((openPairs.find? (fun p : ℕ × ℕ => Nat.beq p.2 (ndOfLbl lbl))).map Prod.fst).getD 0
          let l1 := khPartner sm0.mNew l0
          ((openPairs.find? (fun p : ℕ × ℕ => Nat.beq p.1 l1)).map Prod.snd).getD (ndOfLbl lbl)) = _
    rw [hg_none, hf_snd]
    dsimp only [Option.map, Option.getD]
    change ((openPairs.find? (fun p : ℕ × ℕ => Nat.beq p.1 lbl')).map Prod.snd).getD (ndOfLbl lbl) = _
    rw [hf_fst']
    rfl

  
  have h_sm0_to_01 : ∀ x y : Fin nNodes, Relation.EqvGen R_sm0 x y → Relation.EqvGen R₀₁ x y := by
    intro x y h
    induction h with
    | rel a b hab =>
      refine Relation.EqvGen.rel a b ?_
      rcases hab with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm a b ih
    | trans a b d _ _ ih1 ih2 => exact Relation.EqvGen.trans a b d ih1 ih2

  have h_sm1_to_01 : ∀ x y : Fin nNodes, Relation.EqvGen R_sm1 x y → Relation.EqvGen R₀₁ x y := by
    intro x y h
    induction h with
    | rel a b hab =>
      refine Relation.EqvGen.rel a b ?_
      rcases hab with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm a b ih
    | trans a b d _ _ ih1 ih2 => exact Relation.EqvGen.trans a b d ih1 ih2

  have h_pt_α : ∀ u : PosPort, ptComp (α u).val = ptComp u.val := by
    intro u
    symm
    rw [hKer]
    let m : Fin nNodes := ⟨μ₀ u.val.val, (hμ₀ u.val.val u.val.isLt).1⟩
    exact Relation.EqvGen.trans u.val m (α u).val
      (Relation.EqvGen.rel u.val m (Or.inl rfl))
      (Relation.EqvGen.rel m (α u).val (Or.inr (Or.inl rfl)))

  have h_pt_β : ∀ u : PosPort, ptComp (β u).val = ptComp u.val := by
    intro u
    symm
    rw [hKer]
    let m : Fin nNodes := ⟨μ₁ u.val.val, (hμ₁ u.val.val u.val.isLt).1⟩
    have h1 : Relation.EqvGen R₀₁ u.val m := Relation.EqvGen.rel u.val m (Or.inr (Or.inl rfl))
    have h2 : Relation.EqvGen R₀₁ m (β u).val := by
      by_cases hm_op : m.val ∈ openNds
      · obtain ⟨lbl, hlbl_B, hlbl_eq⟩ := hOpenSurj m.val hm_op
        have hlbl_lt : ndOfLbl lbl < nNodes := (hNdLbl lbl hlbl_B).2.1
        let lbl' := khPartner sm0.mNew lbl
        have hlbl'_B : lbl' ∈ bNew := (hPart_sm0 lbl hlbl_B).1
        have hlbl'_lt : ndOfLbl lbl' < nNodes := (hNdLbl lbl' hlbl'_B).2.1
        have heqv_sm0 : Relation.EqvGen R_sm0 ⟨ndOfLbl lbl, hlbl_lt⟩ ⟨ndOfLbl lbl', hlbl'_lt⟩ :=
          (hOpenEqv0 lbl hlbl_B lbl' hlbl'_B hlbl_lt hlbl'_lt).mpr (Or.inr rfl)
        have hm_fin : (⟨ndOfLbl lbl, hlbl_lt⟩ : Fin nNodes) = m := Fin.ext hlbl_eq
        have hβ_fin : (⟨ndOfLbl lbl', hlbl'_lt⟩ : Fin nNodes) = (β u).val := by
          apply Fin.ext
          dsimp only [m] at hlbl_eq
          rw [hβ_val, ← hlbl_eq, hτ₀_open lbl hlbl_B]
        rw [hm_fin, hβ_fin] at heqv_sm0
        exact h_sm0_to_01 m (β u).val heqv_sm0
      · obtain ⟨hg, _⟩ := hτ_not_open m.val m.isLt hm_op
        refine Relation.EqvGen.rel m (β u).val (Or.inr (Or.inr ?_))
        exact hg
    exact Relation.EqvGen.trans u.val m (β u).val h1 h2

  let toPos₀ : Fin nNodes → PosPort := fun z =>
    if hz : chdNodeCol B col s z.val = true then ⟨z, hz⟩
    else ⟨⟨μ₀ z.val, (hμ₀ z.val z.isLt).1⟩, by
      have hzf : chdNodeCol B col s z.val = false := Bool.eq_false_iff.mpr hz
      rw [(hμ₀ z.val z.isLt).2.2.2, hzf]; rfl⟩

  have h_toPos₀_pos : ∀ u : PosPort, toPos₀ u.val = u := by
    intro u
    dsimp only [toPos₀]
    rw [dif_pos u.property]

  have h_toPos₀_val : ∀ z : Fin nNodes,
      (toPos₀ z).val.val = if chdNodeCol B col s z.val then z.val else μ₀ z.val := by
    intro z
    dsimp only [toPos₀]
    by_cases hz : chdNodeCol B col s z.val = true
    · rw [dif_pos hz, if_pos hz]
    · rw [dif_neg hz, if_neg hz]

  have h_conn_lift : ∀ x y : Fin nNodes,
      Relation.EqvGen R₀₁ x y →
      Relation.EqvGen (fun u v : PosPort => α u = v ∨ β u = v) (toPos₀ x) (toPos₀ y) := by
    have h_glue_step : ∀ x y : Fin nNodes, (x.val, y.val) ∈ glues →
        Relation.EqvGen (fun u v : PosPort => α u = v ∨ β u = v) (toPos₀ x) (toPos₀ y) := by
      intro x y hxy
      have hcol_ne : chdNodeCol B col s x.val ≠ chdNodeCol B col s y.val :=
        (hGlueSpec (x.val, y.val) hxy).2.2
      obtain ⟨hτx, hτy⟩ := h_close_glue sm0 x.val y.val hxy
      cases hx : chdNodeCol B col s x.val <;> cases hy : chdNodeCol B col s y.val
      · exact absurd (hx.trans hy.symm) hcol_ne
      · have h_eq : β (α (toPos₀ x)) = toPos₀ y := by
          apply Subtype.ext; apply Fin.ext
          have := hβα_val (toPos₀ x)
          rw [Equiv.Perm.mul_apply] at this
          rw [this]
          dsimp only [step₀]
          rw [h_toPos₀_val x, hx]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [(hμ₀ x.val x.isLt).2.1]
          dsimp only [τ₀]
          rw [hτx, h_toPos₀_val y, hy, if_pos rfl]
        exact Relation.EqvGen.trans (toPos₀ x) (α (toPos₀ x)) (toPos₀ y)
          (Relation.EqvGen.rel _ _ (Or.inl rfl))
          (Relation.EqvGen.rel _ _ (Or.inr h_eq))
      · have h_eq : β (α (toPos₀ y)) = toPos₀ x := by
          apply Subtype.ext; apply Fin.ext
          have := hβα_val (toPos₀ y)
          rw [Equiv.Perm.mul_apply] at this
          rw [this]
          dsimp only [step₀]
          rw [h_toPos₀_val y, hy]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [(hμ₀ y.val y.isLt).2.1]
          dsimp only [τ₀]
          rw [hτy, h_toPos₀_val x, hx, if_pos rfl]
        exact Relation.EqvGen.symm _ _
          (Relation.EqvGen.trans (toPos₀ y) (α (toPos₀ y)) (toPos₀ x)
            (Relation.EqvGen.rel _ _ (Or.inl rfl))
            (Relation.EqvGen.rel _ _ (Or.inr h_eq)))
      · exact absurd (hx.trans hy.symm) hcol_ne
    intro x y heqv
    induction heqv with
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b d _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel a b hab =>
      rcases hab with h0 | h1 | hg1 | hg2
      · have heq : toPos₀ a = toPos₀ b := by
          apply Subtype.ext; apply Fin.ext
          rw [h_toPos₀_val a, h_toPos₀_val b, ← h0, (hμ₀ a.val a.isLt).2.2.2,
              (hμ₀ a.val a.isLt).2.1]
          cases chdNodeCol B col s a.val <;> rfl
        rw [heq]
        exact Relation.EqvGen.refl _
      · cases ha : chdNodeCol B col s a.val
        · have hb : chdNodeCol B col s b.val = true := by
            rw [← h1, (hμ₁ a.val a.isLt).2.2.2, ha]; rfl
          have heq : α (toPos₀ a) = toPos₀ b := by
            apply Subtype.ext; apply Fin.ext
            rw [hα_val, h_toPos₀_val a, ha]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [(hμ₀ a.val a.isLt).2.1, h1, h_toPos₀_val b, hb, if_pos rfl]
          exact Relation.EqvGen.rel _ _ (Or.inl heq)
        · have hb : chdNodeCol B col s b.val = false := by
            rw [← h1, (hμ₁ a.val a.isLt).2.2.2, ha]; rfl
          have heq : α (toPos₀ b) = toPos₀ a := by
            apply Subtype.ext; apply Fin.ext
            rw [hα_val, h_toPos₀_val b, hb]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [(hμ₀ b.val b.isLt).2.1, ← h1, (hμ₁ a.val a.isLt).2.1,
                h_toPos₀_val a, ha, if_pos rfl]
          exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl heq))
      · exact h_glue_step a b hg1
      · exact Relation.EqvGen.symm _ _ (h_glue_step b a hg2)

  
  have h_disk_α_pow : ∀ (t : ℕ) (w : PosPort),
      nodeDisk (((α ^ t) w).val.val) = nodeDisk w.val.val := by
    intro t
    induction t with
    | zero => intro w; rfl
    | succ t ih =>
      intro w
      rw [pow_succ', Equiv.Perm.mul_apply, hα_val]
      let wt := (α ^ t) w
      have hm0_lt := (hμ₀ wt.val.val wt.val.isLt).1
      rw [(hDisk (μ₀ wt.val.val) hm0_lt).2.2.1, (hDisk wt.val.val wt.val.isLt).2.1, ih w]

  have h_α_sameCycle_of_disk : ∀ u v : PosPort,
      nodeDisk u.val.val = nodeDisk v.val.val → α.SameCycle u v := by
    
    let idxB : ℕ → ℕ := fun w => B.idxOf w
    have h_idxB_lt : ∀ w ∈ B, idxB w < kB := fun w hw => List.idxOf_lt_length_of_mem hw
    have h_idxB_get : ∀ w ∈ B, B.getD (idxB w) 0 = w := by
      intro w hw
      have hlt : idxB w < B.length := h_idxB_lt w hw
      rw [h_getD_eq B (idxB w) hlt]
      exact List.getElem_idxOf hlt
    have h_μ0_idxB : ∀ w ∈ B, μ₀ (idxB w) = idxB (khPartner M0 w) := by
      intro w hw
      have hlt := h_idxB_lt w hw
      obtain ⟨hm_lt, hm_get⟩ := hμ₀_B (idxB w) hlt
      rw [h_idxB_get w hw, h_getD_eq B (μ₀ (idxB w)) hm_lt] at hm_get
      have := congrArg (fun x => B.idxOf x) hm_get
      rw [hB_nd.idxOf_getElem (μ₀ (idxB w)) hm_lt] at this
      exact this
    have h_μ1_idxB : ∀ w ∈ B, μ₁ (idxB w) = idxB (khPartner M1 w) := by
      intro w hw
      have hlt := h_idxB_lt w hw
      obtain ⟨hm_lt, hm_get⟩ := hμ₁_B (idxB w) hlt
      rw [h_idxB_get w hw, h_getD_eq B (μ₁ (idxB w)) hm_lt] at hm_get
      have := congrArg (fun x => B.idxOf x) hm_get
      rw [hB_nd.idxOf_getElem (μ₁ (idxB w)) hm_lt] at this
      exact this
    let mkPosB : ∀ (w : ℕ), w ∈ B → col w = true → PosPort := fun w hw hcw =>
      ⟨⟨idxB w, Nat.lt_trans (h_idxB_lt w hw) (Nat.lt_add_of_pos_right (by decide))⟩, by
        have hlt_B : idxB w < B.length := h_idxB_lt w hw
        unfold chdNodeCol
        rw [if_pos hlt_B, h_idxB_get w hw, hcw]⟩
    let posOfB : ∀ (w : ℕ), w ∈ B → PosPort := fun w hw =>
      if hcw : col w = true then mkPosB w hw hcw
      else mkPosB (khPartner M0 w) (hPart_M0 w hw).1 (by
        have hwf : col w = false := Bool.eq_false_iff.mpr hcw
        rw [(hPart_M0 w hw).2.2.2.1, hwf]; rfl)
    have h_posOfB_val : ∀ (w : ℕ) (hw : w ∈ B),
        (posOfB w hw).val.val = if col w then idxB w else idxB (khPartner M0 w) := by
      intro w hw
      dsimp only [posOfB, mkPosB]
      by_cases hcw : col w = true
      · rw [dif_pos hcw, if_pos hcw]
      · rw [dif_neg hcw, if_neg hcw]
    have h_B_eqv_sc : ∀ a b : ℕ,
        Relation.EqvGen (fun x y => khPartner M0 x = y ∨ khPartner M1 x = y) a b →
        (a ∈ B ↔ b ∈ B) ∧ ∀ (ha : a ∈ B) (hb : b ∈ B), α.SameCycle (posOfB a ha) (posOfB b hb) := by
      have h_m1_false : ∀ (x : ℕ) (hx : x ∈ B) (hy : khPartner M1 x ∈ B),
          col x = false → α (posOfB x hx) = posOfB (khPartner M1 x) hy := by
        intro x hx hy hcx
        have hcy : col (khPartner M1 x) = true := by
          rw [(hPart_M1 x hx).2.2.2.1, hcx]; rfl
        have hp0_B : khPartner M0 x ∈ B := (hPart_M0 x hx).1
        apply Subtype.ext; apply Fin.ext
        rw [hα_val, h_posOfB_val x hx, hcx]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h_μ0_idxB (khPartner M0 x) hp0_B, (hPart_M0 x hx).2.2.1,
            h_μ1_idxB x hx, h_posOfB_val _ hy, hcy, if_pos rfl]
      intro a b heqv
      induction heqv with
      | refl x => exact ⟨Iff.rfl, fun _ _ => Equiv.Perm.SameCycle.rfl⟩
      | symm x y _ ih => exact ⟨ih.1.symm, fun hy hx => (ih.2 hx hy).symm⟩
      | trans x y z _ _ ih1 ih2 =>
        refine ⟨ih1.1.trans ih2.1, fun hx hz => ?_⟩
        have hy : y ∈ B := ih1.1.mp hx
        exact (ih1.2 hx hy).trans (ih2.2 hy hz)
      | rel x y hxy =>
        have hmem_iff : x ∈ B ↔ y ∈ B := by
          rcases hxy with rfl | rfl
          · constructor
            · exact fun hx => (hPart_M0 x hx).1
            · intro hy
              by_contra hx
              have hfix := h_partner_fix B M0 (fun p hp => ⟨(hPairs_M0 p hp).1, (hPairs_M0 p hp).2.1⟩) x hx
              rw [hfix] at hy
              exact hx hy
          · constructor
            · exact fun hx => (hPart_M1 x hx).1
            · intro hy
              by_contra hx
              have hfix := h_partner_fix B M1 (fun p hp => ⟨(hPairs_M1 p hp).1, (hPairs_M1 p hp).2.1⟩) x hx
              rw [hfix] at hy
              exact hx hy
        refine ⟨hmem_iff, fun hx hy => ?_⟩
        rcases hxy with rfl | rfl
        · have heq : posOfB x hx = posOfB (khPartner M0 x) hy := by
            apply Subtype.ext; apply Fin.ext
            rw [h_posOfB_val x hx, h_posOfB_val _ hy, (hPart_M0 x hx).2.2.2.1,
                (hPart_M0 x hx).2.2.1]
            cases col x <;> rfl
          exact heq ▸ Equiv.Perm.SameCycle.rfl
        · cases hcx : col x
          · have heq := h_m1_false x hx hy hcx
            exact (h_sc_pow α _ _).mpr ⟨1, by simpa using heq⟩
          · have hcy : col (khPartner M1 x) = false := by
              rw [(hPart_M1 x hx).2.2.2.1, hcx]; rfl
            have hx' : khPartner M1 (khPartner M1 x) ∈ B := by
              rw [(hPart_M1 x hx).2.2.1]; exact hx
            have heq := h_m1_false (khPartner M1 x) hy hx' hcy
            have h_rhs : posOfB (khPartner M1 (khPartner M1 x)) hx' = posOfB x hx := by
              apply Subtype.ext; apply Fin.ext
              rw [h_posOfB_val _ hx', h_posOfB_val x hx]
              simp only [(hPart_M1 x hx).2.2.1]
            rw [h_rhs] at heq
            exact ((h_sc_pow α _ _).mpr ⟨1, by simpa using heq⟩).symm
    intro u v h_eq
    by_cases hu_lt : u.val.val < kB <;> by_cases hv_lt : v.val.val < kB
    · have hblt_u : Nat.blt u.val.val B.length = true := Nat.blt_eq.mpr hu_lt
      have hblt_v : Nat.blt v.val.val B.length = true := Nat.blt_eq.mpr hv_lt
      have hd_u : nodeDisk u.val.val = khCycleIdxOfPt c01 (B.getD u.val.val 0) := by
        change chdPsNodeDisk B c01 res0 res1 u.val.val = _
        unfold chdPsNodeDisk
        dsimp only
        rw [if_pos hblt_u]
      have hd_v : nodeDisk v.val.val = khCycleIdxOfPt c01 (B.getD v.val.val 0) := by
        change chdPsNodeDisk B c01 res0 res1 v.val.val = _
        unfold chdPsNodeDisk
        dsimp only
        rw [if_pos hblt_v]
      rw [hd_u, hd_v] at h_eq
      let a := B.getD u.val.val 0
      let b := B.getD v.val.val 0
      have ha_B : a ∈ B := by dsimp [a]; rw [h_getD_eq B u.val.val hu_lt]; exact List.getElem_mem hu_lt
      have hb_B : b ∈ B := by dsimp [b]; rw [h_getD_eq B v.val.val hv_lt]; exact List.getElem_mem hv_lt
      have heqv := (hC01_eqv a ha_B b hb_B).mp h_eq
      have hsc := (h_B_eqv_sc a b heqv).2 ha_B hb_B
      have hca : col a = true := by
        have hc := u.property; unfold chdNodeCol at hc; rw [if_pos hu_lt] at hc; exact hc
      have hcb : col b = true := by
        have hc := v.property; unfold chdNodeCol at hc; rw [if_pos hv_lt] at hc; exact hc
      have hpu : posOfB a ha_B = u := by
        apply Subtype.ext; apply Fin.ext
        rw [h_posOfB_val a ha_B, hca, if_pos rfl]
        dsimp [idxB, a]
        rw [h_getD_eq B u.val.val hu_lt]
        exact hB_nd.idxOf_getElem u.val.val hu_lt
      have hpv : posOfB b hb_B = v := by
        apply Subtype.ext; apply Fin.ext
        rw [h_posOfB_val b hb_B, hcb, if_pos rfl]
        dsimp [idxB, b]
        rw [h_getD_eq B v.val.val hv_lt]
        exact hB_nd.idxOf_getElem v.val.val hv_lt
      rw [hpu, hpv] at hsc
      exact hsc
    · exfalso
      have h1 := (hDisk u.val.val u.val.isLt).2.2.2.1 hu_lt
      have h2 := (hDisk v.val.val v.val.isLt).2.2.2.2 (Nat.le_of_not_lt hv_lt)
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h_eq ▸ h1) h2)
    · exfalso
      have h1 := (hDisk v.val.val v.val.isLt).2.2.2.1 hv_lt
      have h2 := (hDisk u.val.val u.val.isLt).2.2.2.2 (Nat.le_of_not_lt hu_lt)
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h_eq.symm ▸ h1) h2)
    · have hu_ge : kB ≤ u.val.val := Nat.le_of_not_lt hu_lt
      have hv_ge : kB ≤ v.val.val := Nat.le_of_not_lt hv_lt
      by_cases h_r_eq : res0 = res1
      · have hfin := hDiskInjEq h_r_eq u.val v.val hu_ge hv_ge u.property v.property h_eq
        exact (Subtype.ext hfin) ▸ Equiv.Perm.SameCycle.rfl
      · 
        have h_r01 : res0 = false ∧ res1 = true := by
          revert hRes h_r_eq
          generalize res0 = b0
          generalize res1 = b1
          intro hb hne
          cases b0 <;> cases b1 <;> simp at hb hne ⊢
        obtain ⟨h_r0, h_r1⟩ := h_r01
        let j₁ := u.val.val - kB
        let j₂ := v.val.val - kB
        have hj₁_lt : j₁ < 4 := by have := u.val.isLt; dsimp [j₁, kB, nNodes] at *; omega
        have hj₂_lt : j₂ < 4 := by have := v.val.isLt; dsimp [j₂, kB, nNodes] at *; omega
        have hu_kB : u.val.val = kB + j₁ := by dsimp [j₁, kB] at *; omega
        have hv_kB : v.val.val = kB + j₂ := by dsimp [j₂, kB] at *; omega
        have hcol_u : Bool.beq s (Nat.beq (j₁ % 2) 0) = true := by
          have hc := u.property
          unfold chdNodeCol at hc
          rw [if_neg hu_lt] at hc
          exact hc
        have hcol_v : Bool.beq s (Nat.beq (j₂ % 2) 0) = true := by
          have hc := v.property
          unfold chdNodeCol at hc
          rw [if_neg hv_lt] at hc
          exact hc
        have hpar : j₁ % 2 = j₂ % 2 := by
          have hbeq_eq : Nat.beq (j₁ % 2) 0 = Nat.beq (j₂ % 2) 0 := by
            revert hcol_u hcol_v
            generalize s = sb
            generalize Nat.beq (j₁ % 2) 0 = b1
            generalize Nat.beq (j₂ % 2) 0 = b2
            cases sb <;> cases b1 <;> cases b2 <;> decide
          cases h1 : Nat.beq (j₁ % 2) 0
          · have h2 : Nat.beq (j₂ % 2) 0 = false := hbeq_eq.symm.trans h1
            have hn1 : j₁ % 2 ≠ 0 := fun e => by rw [e] at h1; cases h1
            have hn2 : j₂ % 2 ≠ 0 := fun e => by rw [e] at h2; cases h2
            omega
          · have h2 : Nat.beq (j₂ % 2) 0 = true := hbeq_eq.symm.trans h1
            rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]
        have h_eq_or_step : j₁ = j₂ ∨
            (j₁ = 0 ∧ j₂ = 2) ∨ (j₁ = 2 ∧ j₂ = 0) ∨ (j₁ = 1 ∧ j₂ = 3) ∨ (j₁ = 3 ∧ j₂ = 1) := by
          omega
        rcases h_eq_or_step with h_same | ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
        · have huv : u = v := by apply Subtype.ext; apply Fin.ext; rw [hu_kB, hv_kB, h_same]
          exact huv ▸ Equiv.Perm.SameCycle.rfl
        · refine (h_sc_pow α u v).mpr ⟨1, ?_⟩
          apply Subtype.ext; apply Fin.ext
          rw [pow_one, hα_val, hu_kB, hv_kB, hj1, hj2, hμ₀_X 0 (by decide), h_r0, if_neg Bool.false_ne_true]
          change μ₁ (kB + 1) = kB + 2
          rw [hμ₁_X 1 (by decide), h_r1, if_pos rfl]; rfl
        · refine (h_sc_pow α u v).mpr ⟨1, ?_⟩
          apply Subtype.ext; apply Fin.ext
          rw [pow_one, hα_val, hu_kB, hv_kB, hj1, hj2, hμ₀_X 2 (by decide), h_r0, if_neg Bool.false_ne_true]
          change μ₁ (kB + 3) = kB + 0
          rw [hμ₁_X 3 (by decide), h_r1, if_pos rfl]; rfl
        · refine (h_sc_pow α u v).mpr ⟨1, ?_⟩
          apply Subtype.ext; apply Fin.ext
          rw [pow_one, hα_val, hu_kB, hv_kB, hj1, hj2, hμ₀_X 1 (by decide), h_r0, if_neg Bool.false_ne_true]
          change μ₁ (kB + 0) = kB + 3
          rw [hμ₁_X 0 (by decide), h_r1, if_pos rfl]; rfl
        · refine (h_sc_pow α u v).mpr ⟨1, ?_⟩
          apply Subtype.ext; apply Fin.ext
          rw [pow_one, hα_val, hu_kB, hv_kB, hj1, hj2, hμ₀_X 3 (by decide), h_r0, if_neg Bool.false_ne_true]
          change μ₁ (kB + 2) = kB + 1
          rw [hμ₁_X 2 (by decide), h_r1, if_pos rfl]; rfl

  
  have h_βα_pow : ∀ (t : ℕ) (u : PosPort),
      (((β * α) ^ t) u).val.val = (step₀^[t]) u.val.val := by
    intro t
    induction t with
    | zero => intro u; rfl
    | succ t ih =>
      intro u
      rw [pow_succ', Equiv.Perm.mul_apply, hβα_val, ih u, Function.iterate_succ_apply']

  have h_βα_sc_iff : ∀ u v : PosPort,
      (β * α).SameCycle u v ↔ ∃ t : ℕ, (step₀^[t]) u.val.val = v.val.val := by
    intro u v
    rw [h_sc_pow (β * α) u v]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [← h_βα_pow t u, ht]
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      apply Subtype.ext; apply Fin.ext
      rw [h_βα_pow t u, ht]

  let OpenPos : Type := { nd : Fin nNodes // nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true }
  let RawCβα : Type := Fin nL0 ⊕ OpenPos
  let compOfβα : RawCβα → Fin roots.length :=
    Sum.elim (fun i => vComp (nF + xCnt + i.val)) (fun w => ptComp w.val)
  let RawRel_βα : PosPort → RawCβα → Prop := fun u c =>
    match c with
    | Sum.inl i => u.val.val ∈ sm0.loops.getD i.val []
    | Sum.inr w => Relation.EqvGen R_sm0 w.val u.val

  have h_rawβα_ex : ∀ u : PosPort, ∃ c : RawCβα, RawRel_βα u c := by
    intro u
    by_cases h_loop : ∃ i < nL0, u.val.val ∈ sm0.loops.getD i []
    · obtain ⟨i, hi_lt, hu_in⟩ := h_loop
      exact ⟨Sum.inl ⟨i, hi_lt⟩, hu_in⟩
    · have h_op : ∃ lbl ∈ bNew, ∃ h : ndOfLbl lbl < nNodes,
          Relation.EqvGen R_sm0 u.val ⟨ndOfLbl lbl, h⟩ :=
        Classical.not_not.mp (fun hno => h_loop ((hLoopOrOpen0 u.val).mpr hno))
      obtain ⟨lbl₀, hlbl₀_B, h₀, heqv₀⟩ := h_op
      let a := if col' lbl₀ then lbl₀ else khPartner sm0.mNew lbl₀
      have ha_B : a ∈ bNew := by
        dsimp [a]; split_ifs; exact hlbl₀_B; exact (hPart_sm0 lbl₀ hlbl₀_B).1
      have ha_col : col' a = true := by
        dsimp [a]
        cases hc0 : col' lbl₀
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [(hPart_sm0 lbl₀ hlbl₀_B).2.2.2.1, hc0]; rfl
        · simp [hc0]
      obtain ⟨_, ha_lt, ha_op, ha_ndcol⟩ := hNdLbl a ha_B
      have heqv_0a : Relation.EqvGen R_sm0 ⟨ndOfLbl lbl₀, h₀⟩ ⟨ndOfLbl a, ha_lt⟩ := by
        rw [hOpenEqv0 lbl₀ hlbl₀_B a ha_B h₀ ha_lt]
        dsimp [a]; split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      refine ⟨Sum.inr ⟨⟨ndOfLbl a, ha_lt⟩, ⟨ha_op, ha_ndcol.symm.trans ha_col⟩⟩, ?_⟩
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ heqv₀ heqv_0a)

  have h_rawβα_inj : ∀ (u : PosPort) (c₁ c₂ : RawCβα),
      RawRel_βα u c₁ → RawRel_βα u c₂ → c₁ = c₂ := by
    intro u c₁ c₂ h₁ h₂
    rcases c₁ with i₁ | w₁ <;> rcases c₂ with i₂ | w₂ <;> dsimp only [RawRel_βα] at h₁ h₂
    · congr 1
      exact Fin.ext (hLoopsDisj0 i₁.val i₁.isLt i₂.val i₂.isLt u.val.val h₁ h₂)
    · exfalso
      obtain ⟨a, ha_B, ha_eq⟩ := hOpenSurj w₂.val.val w₂.property.1
      have ha_lt : ndOfLbl a < nNodes := (hNdLbl a ha_B).2.1
      have hw_fin : (⟨ndOfLbl a, ha_lt⟩ : Fin nNodes) = w₂.val := Fin.ext ha_eq
      exact ((hLoopOrOpen0 u.val).mp ⟨i₁.val, i₁.isLt, h₁⟩)
        ⟨a, ha_B, ha_lt, by rw [hw_fin]; exact Relation.EqvGen.symm _ _ h₂⟩
    · exfalso
      obtain ⟨a, ha_B, ha_eq⟩ := hOpenSurj w₁.val.val w₁.property.1
      have ha_lt : ndOfLbl a < nNodes := (hNdLbl a ha_B).2.1
      have hw_fin : (⟨ndOfLbl a, ha_lt⟩ : Fin nNodes) = w₁.val := Fin.ext ha_eq
      exact ((hLoopOrOpen0 u.val).mp ⟨i₂.val, i₂.isLt, h₂⟩)
        ⟨a, ha_B, ha_lt, by rw [hw_fin]; exact Relation.EqvGen.symm _ _ h₁⟩
    · congr 1
      obtain ⟨a₁, ha₁_B, ha₁_eq⟩ := hOpenSurj w₁.val.val w₁.property.1
      obtain ⟨a₂, ha₂_B, ha₂_eq⟩ := hOpenSurj w₂.val.val w₂.property.1
      obtain ⟨_, ha₁_lt, _, ha₁_col⟩ := hNdLbl a₁ ha₁_B
      obtain ⟨_, ha₂_lt, _, ha₂_col⟩ := hNdLbl a₂ ha₂_B
      have hw₁_fin : (⟨ndOfLbl a₁, ha₁_lt⟩ : Fin nNodes) = w₁.val := Fin.ext ha₁_eq
      have hw₂_fin : (⟨ndOfLbl a₂, ha₂_lt⟩ : Fin nNodes) = w₂.val := Fin.ext ha₂_eq
      have heqv_12 : Relation.EqvGen R_sm0 ⟨ndOfLbl a₁, ha₁_lt⟩ ⟨ndOfLbl a₂, ha₂_lt⟩ := by
        rw [hw₁_fin, hw₂_fin]
        exact Relation.EqvGen.trans _ _ _ h₁ (Relation.EqvGen.symm _ _ h₂)
      have hc₁ : col' a₁ = true := ha₁_col.trans (by rw [ha₁_eq]; exact w₁.property.2)
      have hc₂ : col' a₂ = true := ha₂_col.trans (by rw [ha₂_eq]; exact w₂.property.2)
      have ha_eq : a₂ = a₁ := by
        rcases (hOpenEqv0 a₁ ha₁_B a₂ ha₂_B ha₁_lt ha₂_lt).mp heqv_12 with h_same | h_part
        · exact h_same
        · exfalso
          have hcp := (hPart_sm0 a₁ ha₁_B).2.2.2.1
          rw [← h_part, hc₁, hc₂] at hcp
          cases hcp
      subst ha_eq
      apply Subtype.ext; apply Fin.ext
      rw [← ha₁_eq, ← ha₂_eq]

  let rawQβα : PosPort → RawCβα := fun u => Classical.choose (h_rawβα_ex u)
  have h_rawQβα_spec : ∀ (u : PosPort) (c : RawCβα), rawQβα u = c ↔ RawRel_βα u c := by
    intro u c
    constructor
    · rintro rfl; exact Classical.choose_spec (h_rawβα_ex u)
    · intro hc; exact h_rawβα_inj u (rawQβα u) c (Classical.choose_spec (h_rawβα_ex u)) hc

  have h_rawβα_comp : ∀ u : PosPort, compOfβα (rawQβα u) = ptComp u.val := by
    intro u
    have hrel : RawRel_βα u (rawQβα u) := (h_rawQβα_spec u _).mp rfl
    rcases hq : rawQβα u with i | w <;> rw [hq] at hrel <;> dsimp only [RawRel_βα] at hrel
    · exact hBdryL0 i u.val hrel
    · exact (hKer w.val u.val).mpr (h_sm0_to_01 w.val u.val hrel)

  have h_rawβα_surj : Function.Surjective rawQβα := by
    intro c
    rcases c with i | w
    · obtain ⟨_, _, hmem, hpos⟩ := hLoops0 i.val i.isLt
      obtain ⟨z, hz_in, hz_col⟩ := hpos
      have hz_lt : z < nNodes := (hmem z hz_in).1
      refine ⟨⟨⟨z, hz_lt⟩, hz_col⟩, ?_⟩
      exact (h_rawQβα_spec _ _).mpr hz_in
    · refine ⟨⟨w.val, w.property.2⟩, ?_⟩
      exact (h_rawQβα_spec _ _).mpr (Relation.EqvGen.refl w.val)

  have h_rawβα_sc_iff : ∀ u v : PosPort,
      rawQβα u = rawQβα v ↔ (β * α).SameCycle u v := by
    intro u v
    have hv_rel : RawRel_βα v (rawQβα v) := (h_rawQβα_spec v _).mp rfl
    rw [h_rawQβα_spec u (rawQβα v)]
    rcases hq : rawQβα v with i | w <;> rw [hq] at hv_rel <;> dsimp only [RawRel_βα] at hv_rel ⊢
    · have hstep := hLoopStep0 i.val i.isLt v.val.val v.val.isLt u.val.val u.val.isLt
        v.property u.property hv_rel
      rw [← hstep, ← h_βα_sc_iff v u]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · obtain ⟨a, ha_B, ha_eq⟩ := hOpenSurj w.val.val w.property.1
      obtain ⟨_, ha_lt, _, ha_col0⟩ := hNdLbl a ha_B
      have ha_col : col' a = true := ha_col0.trans (by rw [ha_eq]; exact w.property.2)
      have hw_fin : (⟨ndOfLbl a, ha_lt⟩ : Fin nNodes) = w.val := Fin.ext ha_eq
      obtain ⟨L, _, _, h_per, h_reach⟩ := hOpenStep0 a ha_B ha_col
      have h_per_mul : ∀ m : ℕ, (step₀^[(L + 1) * m]) (ndOfLbl a) = ndOfLbl a := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Nat.mul_succ, Function.iterate_add_apply, h_per, ih]
      let u_w : PosPort := ⟨w.val, w.property.2⟩
      have h_w_iff : ∀ z : PosPort, Relation.EqvGen R_sm0 w.val z.val ↔ (β * α).SameCycle u_w z := by
        intro z
        rw [← hw_fin, h_reach ha_lt z.val z.property, h_βα_sc_iff u_w z]
        dsimp only [u_w]
        rw [← ha_eq]
        constructor
        · rintro ⟨t, _, ht⟩; exact ⟨t, ht⟩
        · rintro ⟨N, hN⟩
          have hdiv : N = N % (L + 1) + (L + 1) * (N / (L + 1)) := by
            have := Nat.div_add_mod N (L + 1); omega
          have hmod_le : N % (L + 1) ≤ L :=
            Nat.le_of_lt_succ (Nat.mod_lt N (Nat.zero_lt_succ L))
          refine ⟨N % (L + 1), hmod_le, ?_⟩
          rw [hdiv, Function.iterate_add_apply, h_per_mul (N / (L + 1))] at hN
          exact hN
      have h_wv : (β * α).SameCycle u_w v := (h_w_iff v).mp hv_rel
      rw [h_w_iff u]
      exact ⟨fun hu => hu.symm.trans h_wv, fun huv => h_wv.trans huv.symm⟩

  
  let RawCβ : Type := Fin nL1 ⊕ Fin cOut.length
  let compOfβ : RawCβ → Fin roots.length :=
    Sum.elim (fun j => vComp (nF + xCnt + nL0 + j.val)) (fun k => vComp (outRoots.getD k.val 0))
  let RawRel_β : PosPort → RawCβ → Prop := fun u c =>
    match c with
    | Sum.inl j => u.val.val ∈ sm1.loops.getD j.val []
    | Sum.inr k =>
        ∃ a ∈ bNew, a ∈ cOut.getD k.val [] ∧
          ∃ h_a : ndOfLbl a < nNodes, Relation.EqvGen R_sm1 ⟨ndOfLbl a, h_a⟩ u.val

  have h_rawβ_ex : ∀ u : PosPort, ∃ c : RawCβ, RawRel_β u c := by
    intro u
    by_cases h_loop : ∃ j < nL1, u.val.val ∈ sm1.loops.getD j []
    · obtain ⟨j, hj_lt, hu_in⟩ := h_loop
      exact ⟨Sum.inl ⟨j, hj_lt⟩, hu_in⟩
    · have h_op : ∃ a ∈ bNew, ∃ h_a : ndOfLbl a < nNodes,
          Relation.EqvGen R_sm1 u.val ⟨ndOfLbl a, h_a⟩ :=
        Classical.not_not.mp (fun hno => h_loop ((hLoopOrOpen1 u.val).mpr hno))
      obtain ⟨a, ha_B, h_a, heqv⟩ := h_op
      let k : Fin cOut.length := ⟨khCycleIdxOfPt cOut a, (hCOut_idx a ha_B).1⟩
      exact ⟨Sum.inr k, ⟨a, ha_B, (hCOut_idx a ha_B).2.1, h_a, Relation.EqvGen.symm _ _ heqv⟩⟩

  have h_rawβ_inj : ∀ (u : PosPort) (c₁ c₂ : RawCβ),
      RawRel_β u c₁ → RawRel_β u c₂ → c₁ = c₂ := by
    intro u c₁ c₂ h₁ h₂
    rcases c₁ with j₁ | k₁ <;> rcases c₂ with j₂ | k₂ <;> dsimp only [RawRel_β] at h₁ h₂
    · congr 1
      exact Fin.ext (hLoopsDisj1 j₁.val j₁.isLt j₂.val j₂.isLt u.val.val h₁ h₂)
    · exfalso
      obtain ⟨a, ha_B, _, h_a, heqv⟩ := h₂
      exact ((hLoopOrOpen1 u.val).mp ⟨j₁.val, j₁.isLt, h₁⟩)
        ⟨a, ha_B, h_a, Relation.EqvGen.symm _ _ heqv⟩
    · exfalso
      obtain ⟨a, ha_B, _, h_a, heqv⟩ := h₁
      exact ((hLoopOrOpen1 u.val).mp ⟨j₂.val, j₂.isLt, h₂⟩)
        ⟨a, ha_B, h_a, Relation.EqvGen.symm _ _ heqv⟩
    · congr 1
      obtain ⟨a₁, ha₁_B, ha₁_cyc, h_a₁, heqv₁⟩ := h₁
      obtain ⟨a₂, ha₂_B, ha₂_cyc, h_a₂, heqv₂⟩ := h₂
      have heqv_12 : Relation.EqvGen R_sm1 ⟨ndOfLbl a₁, h_a₁⟩ ⟨ndOfLbl a₂, h_a₂⟩ :=
        Relation.EqvGen.trans _ _ _ heqv₁ (Relation.EqvGen.symm _ _ heqv₂)
      have hor := (hOpenEqv1 a₁ ha₁_B a₂ ha₂_B h_a₁ h_a₂).mp heqv_12
      have heqv_out : Relation.EqvGen
          (fun x y => khPartner sm0.mNew x = y ∨ khPartner sm1.mNew x = y) a₁ a₂ := by
        rcases hor with rfl | rfl
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel a₁ _ (Or.inr rfl)
      have hidx_eq : khCycleIdxOfPt cOut a₁ = khCycleIdxOfPt cOut a₂ :=
        (hCOut_eqv a₁ ha₁_B a₂ ha₂_B).mpr heqv_out
      have hk₁ : k₁.val = khCycleIdxOfPt cOut a₁ :=
        (hCOut_idx a₁ ha₁_B).2.2 k₁.val k₁.isLt |>.mp ha₁_cyc
      have hk₂ : k₂.val = khCycleIdxOfPt cOut a₂ :=
        (hCOut_idx a₂ ha₂_B).2.2 k₂.val k₂.isLt |>.mp ha₂_cyc
      exact Fin.ext (hk₁.trans (hidx_eq.trans hk₂.symm))

  let rawQβ : PosPort → RawCβ := fun u => Classical.choose (h_rawβ_ex u)
  have h_rawQβ_spec : ∀ (u : PosPort) (c : RawCβ), rawQβ u = c ↔ RawRel_β u c := by
    intro u c
    constructor
    · rintro rfl; exact Classical.choose_spec (h_rawβ_ex u)
    · intro hc; exact h_rawβ_inj u (rawQβ u) c (Classical.choose_spec (h_rawβ_ex u)) hc

  have h_rawβ_comp : ∀ u : PosPort, compOfβ (rawQβ u) = ptComp u.val := by
    intro u
    have hrel : RawRel_β u (rawQβ u) := (h_rawQβ_spec u _).mp rfl
    rcases hq : rawQβ u with j | k <;> rw [hq] at hrel <;> dsimp only [RawRel_β] at hrel
    · exact hBdryL1 j u.val hrel
    · obtain ⟨a, ha_B, ha_cyc, h_a, heqv⟩ := hrel
      have ha_op : (a, ndOfLbl a) ∈ openPairs := (hNdLbl a ha_B).1
      have hc_out := hBdryOut k a ⟨ndOfLbl a, h_a⟩ ha_cyc ha_op
      have hpt_eq : ptComp ⟨ndOfLbl a, h_a⟩ = ptComp u.val :=
        (hKer ⟨ndOfLbl a, h_a⟩ u.val).mpr (h_sm1_to_01 _ _ heqv)
      exact hc_out.trans hpt_eq

  have h_rawβ_surj : Function.Surjective rawQβ := by
    intro c
    rcases c with j | k
    · obtain ⟨_, _, hmem, hpos⟩ := hLoops1 j.val j.isLt
      obtain ⟨z, hz_in, hz_col⟩ := hpos
      have hz_lt : z < nNodes := (hmem z hz_in).1
      refine ⟨⟨⟨z, hz_lt⟩, hz_col⟩, ?_⟩
      exact (h_rawQβ_spec _ _).mpr hz_in
    · obtain ⟨hne, _, hmem_k⟩ := hCOut_in k.val k.isLt
      obtain ⟨w, hw_in⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hw_B, hw_p0, _⟩ := hmem_k w hw_in
      let a := if col' w then w else khPartner sm0.mNew w
      have ha_cyc : a ∈ cOut.getD k.val [] := by
        dsimp [a]; split_ifs; exact hw_in; exact hw_p0
      have ha_B : a ∈ bNew := (hmem_k a ha_cyc).1
      have ha_col : col' a = true := by
        dsimp [a]
        cases hcw : col' w
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [(hPart_sm0 w hw_B).2.2.2.1, hcw]; rfl
        · simp [hcw]
      obtain ⟨_, ha_lt, _, ha_ndcol⟩ := hNdLbl a ha_B
      refine ⟨⟨⟨ndOfLbl a, ha_lt⟩, ha_ndcol.symm.trans ha_col⟩, ?_⟩
      exact (h_rawQβ_spec _ _).mpr ⟨a, ha_B, ha_cyc, ha_lt, Relation.EqvGen.refl _⟩

  have h_rawβ_step : ∀ (u : PosPort) (c : RawCβ), RawRel_β u c → RawRel_β (β u) c := by
    intro u c hrel
    let m : Fin nNodes := ⟨μ₁ u.val.val, (hμ₁ u.val.val u.val.isLt).1⟩
    rcases c with j | k
    · dsimp only [RawRel_β] at hrel ⊢
      have hm_in : m.val ∈ sm1.loops.getD j.val [] :=
        (hLoopsEqv1 j.val j.isLt u.val hrel m).mpr (Relation.EqvGen.rel u.val m (Or.inl rfl))
      have hm_not_op : m.val ∉ openNds := ((hLoops1 j.val j.isLt).2.2.1 m.val hm_in).2
      obtain ⟨hg, _⟩ := hτ_not_open m.val m.isLt hm_not_op
      exact (hLoopsEqv1 j.val j.isLt m hm_in (β u).val).mpr
        (Relation.EqvGen.rel m (β u).val (Or.inr hg))
    · dsimp only [RawRel_β] at hrel ⊢
      obtain ⟨a, ha_B, ha_cyc, h_a, heqv⟩ := hrel
      have heqv_m : Relation.EqvGen R_sm1 ⟨ndOfLbl a, h_a⟩ m :=
        Relation.EqvGen.trans _ _ _ heqv (Relation.EqvGen.rel u.val m (Or.inl rfl))
      by_cases hm_op : m.val ∈ openNds
      · obtain ⟨b, hb_B, hb_eq⟩ := hOpenSurj m.val hm_op
        have hb_lt : ndOfLbl b < nNodes := (hNdLbl b hb_B).2.1
        have hm_fin : (⟨ndOfLbl b, hb_lt⟩ : Fin nNodes) = m := Fin.ext hb_eq
        rw [← hm_fin] at heqv_m
        have hb_or := (hOpenEqv1 a ha_B b hb_B h_a hb_lt).mp heqv_m
        have hb_cyc : b ∈ cOut.getD k.val [] := by
          rcases hb_or with rfl | rfl
          · exact ha_cyc
          · exact ((hCOut_in k.val k.isLt).2.2 a ha_cyc).2.2
        let a' := khPartner sm0.mNew b
        have ha'_cyc : a' ∈ cOut.getD k.val [] := ((hCOut_in k.val k.isLt).2.2 b hb_cyc).2.1
        have ha'_B : a' ∈ bNew := (hPart_sm0 b hb_B).1
        have ha'_lt : ndOfLbl a' < nNodes := (hNdLbl a' ha'_B).2.1
        have hβ_fin : (⟨ndOfLbl a', ha'_lt⟩ : Fin nNodes) = (β u).val := by
          apply Fin.ext
          dsimp only [m] at hb_eq
          rw [hβ_val, ← hb_eq, hτ₀_open b hb_B]
        exact ⟨a', ha'_B, ha'_cyc, ha'_lt, by rw [hβ_fin]; exact Relation.EqvGen.refl _⟩
      · obtain ⟨hg, _⟩ := hτ_not_open m.val m.isLt hm_op
        exact ⟨a, ha_B, ha_cyc, h_a,
          Relation.EqvGen.trans _ _ _ heqv_m (Relation.EqvGen.rel m (β u).val (Or.inr hg))⟩

  have h_rawβ_pow_rel : ∀ (t : ℕ) (u : PosPort) (c : RawCβ),
      RawRel_β u c → RawRel_β ((β ^ t) u) c := by
    intro t
    induction t with
    | zero => intro u c h; exact h
    | succ t ih =>
      intro u c h
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact h_rawβ_step ((β ^ t) u) c (ih u c h)

  have h_rawβ_sc_of_rel : ∀ (u v : PosPort) (c : RawCβ),
      RawRel_β u c → RawRel_β v c → β.SameCycle u v := by
    let uOfPosBNew : ∀ (b : ℕ), b ∈ bNew → col' b = true → PosPort := fun b hb hcol =>
      ⟨⟨ndOfLbl b, (hNdLbl b hb).2.1⟩, (hNdLbl b hb).2.2.2.symm.trans hcol⟩
    have h_open_walk_β : ∀ (b : ℕ) (hb : b ∈ bNew) (hcol : col' b = true),
        (∀ (h_b : ndOfLbl b < nNodes) (w : PosPort),
          Relation.EqvGen R_sm1 ⟨ndOfLbl b, h_b⟩ w.val →
          β.SameCycle (uOfPosBNew b hb hcol) w) ∧
        ∀ (hb1 : khPartner sm0.mNew (khPartner sm1.mNew b) ∈ bNew)
          (hc1 : col' (khPartner sm0.mNew (khPartner sm1.mNew b)) = true),
          β.SameCycle (uOfPosBNew b hb hcol)
            (uOfPosBNew (khPartner sm0.mNew (khPartner sm1.mNew b)) hb1 hc1) := by
      intro b hb hcol
      obtain ⟨L_b, h_in_op, h_end, _, h_reach1⟩ := hOpenStep1 b hb hcol
      let u_b := uOfPosBNew b hb hcol
      have h_pow_le : ∀ t ≤ L_b, (((β ^ t) u_b).val.val = (step₁^[t]) (ndOfLbl b)) := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t ih =>
          intro htle
          have ht_le : t ≤ L_b := by omega
          have ht_ne : t ≠ L_b := by omega
          have iht := ih ht_le
          have h_not_op : μ₁ ((step₁^[t]) (ndOfLbl b)) ∉ openNds :=
            fun hin => ht_ne ((h_in_op t ht_le).mp hin)
          have h_st_lt : (step₁^[t]) (ndOfLbl b) < nNodes := by
            rw [← iht]; exact ((β ^ t) u_b).val.isLt
          have hm1_lt : μ₁ ((step₁^[t]) (ndOfLbl b)) < nNodes :=
            (hμ₁ _ h_st_lt).1
          have hτ_eq : τ₀ (μ₁ ((step₁^[t]) (ndOfLbl b))) = τ₁ (μ₁ ((step₁^[t]) (ndOfLbl b))) :=
            (hτ_not_open _ hm1_lt h_not_op).2
          rw [pow_succ', Equiv.Perm.mul_apply, hβ_val, iht, hτ_eq,
              Function.iterate_succ_apply' step₁ t (ndOfLbl b)]
      refine ⟨?_, ?_⟩
      · intro h_b w heqv
        obtain ⟨t, ht_le, ht_eq⟩ := (h_reach1 h_b w.val w.property).mp heqv
        refine (h_sc_pow β u_b w).mpr ⟨t, ?_⟩
        apply Subtype.ext; apply Fin.ext
        rw [h_pow_le t ht_le, ht_eq]
      · intro hb1 hc1
        refine (h_sc_pow β u_b _).mpr ⟨L_b + 1, ?_⟩
        apply Subtype.ext; apply Fin.ext
        rw [pow_succ', Equiv.Perm.mul_apply, hβ_val, h_pow_le L_b (le_refl L_b), h_end]
        exact hτ₀_open (khPartner sm1.mNew b) (hPart_sm1 b hb).1
    let posBNew : ∀ (a : ℕ), a ∈ bNew → PosPort := fun a ha =>
      if hca : col' a = true then uOfPosBNew a ha hca
      else uOfPosBNew (khPartner sm1.mNew a) (hPart_sm1 a ha).1 (by
        have haf : col' a = false := Bool.eq_false_iff.mpr hca
        rw [(hPart_sm1 a ha).2.2.2.1, haf]; rfl)
    have h_posBNew_val : ∀ (a : ℕ) (ha : a ∈ bNew),
        (posBNew a ha).val.val = if col' a then ndOfLbl a else ndOfLbl (khPartner sm1.mNew a) := by
      intro a ha
      dsimp only [posBNew, uOfPosBNew]
      by_cases hca : col' a = true
      · rw [dif_pos hca, if_pos hca]
      · rw [dif_neg hca, if_neg hca]
    have h_posBNew_reach : ∀ (a : ℕ) (ha : a ∈ bNew) (h_a : ndOfLbl a < nNodes) (w : PosPort),
        Relation.EqvGen R_sm1 ⟨ndOfLbl a, h_a⟩ w.val → β.SameCycle (posBNew a ha) w := by
      intro a ha h_a w heqv
      dsimp only [posBNew]
      by_cases hca : col' a = true
      · rw [dif_pos hca]
        exact (h_open_walk_β a ha hca).1 h_a w heqv
      · rw [dif_neg hca]
        let b := khPartner sm1.mNew a
        have hb_B : b ∈ bNew := (hPart_sm1 a ha).1
        have hb_col : col' b = true := by
          have haf : col' a = false := Bool.eq_false_iff.mpr hca
          rw [(hPart_sm1 a ha).2.2.2.1, haf]; rfl
        have hb_lt : ndOfLbl b < nNodes := (hNdLbl b hb_B).2.1
        have heqv_ba : Relation.EqvGen R_sm1 ⟨ndOfLbl b, hb_lt⟩ ⟨ndOfLbl a, h_a⟩ := by
          rw [hOpenEqv1 b hb_B a ha hb_lt h_a]
          exact Or.inr (hPart_sm1 a ha).2.2.1.symm
        exact (h_open_walk_β b hb_B hb_col).1 hb_lt w (Relation.EqvGen.trans _ _ _ heqv_ba heqv)
    have h_cOut_eqv_sc : ∀ a₁ a₂ : ℕ,
        Relation.EqvGen (fun x y => khPartner sm0.mNew x = y ∨ khPartner sm1.mNew x = y) a₁ a₂ →
        (a₁ ∈ bNew ↔ a₂ ∈ bNew) ∧
          ∀ (ha₁ : a₁ ∈ bNew) (ha₂ : a₂ ∈ bNew), β.SameCycle (posBNew a₁ ha₁) (posBNew a₂ ha₂) := by
      have h_sm0_false : ∀ (x : ℕ) (hx : x ∈ bNew) (hy : khPartner sm0.mNew x ∈ bNew),
          col' x = false → β.SameCycle (posBNew x hx) (posBNew (khPartner sm0.mNew x) hy) := by
        intro x hx hy hcx
        have hcx_ne : ¬ col' x = true := by rw [hcx]; decide
        have hcy : col' (khPartner sm0.mNew x) = true := by
          rw [(hPart_sm0 x hx).2.2.2.1, hcx]; rfl
        let b := khPartner sm1.mNew x
        have hb_B : b ∈ bNew := (hPart_sm1 x hx).1
        have hb_col : col' b = true := by
          rw [(hPart_sm1 x hx).2.2.2.1, hcx]; rfl
        have hb_inv : khPartner sm1.mNew b = x := (hPart_sm1 x hx).2.2.1
        have hb1 : khPartner sm0.mNew (khPartner sm1.mNew b) ∈ bNew := by rw [hb_inv]; exact hy
        have hc1 : col' (khPartner sm0.mNew (khPartner sm1.mNew b)) = true := by rw [hb_inv]; exact hcy
        have hsc := (h_open_walk_β b hb_B hb_col).2 hb1 hc1
        have hp_lhs : posBNew x hx = uOfPosBNew b hb_B hb_col := by
          dsimp only [posBNew]; rw [dif_neg hcx_ne]
        have hp_rhs : posBNew (khPartner sm0.mNew x) hy =
            uOfPosBNew (khPartner sm0.mNew (khPartner sm1.mNew b)) hb1 hc1 := by
          apply Subtype.ext; apply Fin.ext
          rw [h_posBNew_val _ hy, hcy, if_pos rfl]
          dsimp only [uOfPosBNew]
          rw [hb_inv]
        rw [hp_lhs, hp_rhs]
        exact hsc
      intro a₁ a₂ heqv
      induction heqv with
      | refl x => exact ⟨Iff.rfl, fun _ _ => Equiv.Perm.SameCycle.rfl⟩
      | symm x y _ ih => exact ⟨ih.1.symm, fun hy hx => (ih.2 hx hy).symm⟩
      | trans x y z _ _ ih1 ih2 =>
        refine ⟨ih1.1.trans ih2.1, fun hx hz => ?_⟩
        have hy : y ∈ bNew := ih1.1.mp hx
        exact (ih1.2 hx hy).trans (ih2.2 hy hz)
      | rel x y hxy =>
        have hmem_iff : x ∈ bNew ↔ y ∈ bNew := by
          rcases hxy with rfl | rfl
          · constructor
            · exact fun hx => (hPart_sm0 x hx).1
            · intro hy
              by_contra hx
              have hfix := h_partner_fix bNew sm0.mNew
                (fun p hp => ⟨(hPairs_sm0 p hp).1, (hPairs_sm0 p hp).2.1⟩) x hx
              rw [hfix] at hy
              exact hx hy
          · constructor
            · exact fun hx => (hPart_sm1 x hx).1
            · intro hy
              by_contra hx
              have hfix := h_partner_fix bNew sm1.mNew
                (fun p hp => ⟨(hPairs_sm1 p hp).1, (hPairs_sm1 p hp).2.1⟩) x hx
              rw [hfix] at hy
              exact hx hy
        refine ⟨hmem_iff, fun hx hy => ?_⟩
        rcases hxy with rfl | rfl
        · cases hcx : col' x
          · exact h_sm0_false x hx hy hcx
          · have hcy : col' (khPartner sm0.mNew x) = false := by
              rw [(hPart_sm0 x hx).2.2.2.1, hcx]; rfl
            have hx' : khPartner sm0.mNew (khPartner sm0.mNew x) ∈ bNew := by
              rw [(hPart_sm0 x hx).2.2.1]; exact hx
            have hsc := h_sm0_false (khPartner sm0.mNew x) hy hx' hcy
            have h_rhs : posBNew (khPartner sm0.mNew (khPartner sm0.mNew x)) hx' = posBNew x hx := by
              apply Subtype.ext; apply Fin.ext
              rw [h_posBNew_val _ hx', h_posBNew_val x hx]
              simp only [(hPart_sm0 x hx).2.2.1]
            rw [h_rhs] at hsc
            exact hsc.symm
        · have heq : posBNew x hx = posBNew (khPartner sm1.mNew x) hy := by
            apply Subtype.ext; apply Fin.ext
            rw [h_posBNew_val x hx, h_posBNew_val _ hy, (hPart_sm1 x hx).2.2.2.1,
                (hPart_sm1 x hx).2.2.1]
            cases col' x <;> rfl
          exact heq ▸ Equiv.Perm.SameCycle.rfl
    intro u v c hu hv
    rcases c with j | k
    · dsimp only [RawRel_β] at hu hv
      have h_loop_pow : ∀ t : ℕ,
          (((β ^ t) u).val.val = (step₁^[t]) u.val.val) ∧
          (((β ^ t) u).val.val ∈ sm1.loops.getD j.val []) := by
        intro t
        induction t with
        | zero => exact ⟨rfl, hu⟩
        | succ t ih =>
          have h_rel_t : RawRel_β ((β ^ t) u) (Sum.inl j) := ih.2
          have h_rel_succ : RawRel_β (β ((β ^ t) u)) (Sum.inl j) :=
            h_rawβ_step ((β ^ t) u) (Sum.inl j) h_rel_t
          let ut := (β ^ t) u
          have hm1_in : μ₁ ut.val.val ∈ sm1.loops.getD j.val [] :=
            (hLoopsEqv1 j.val j.isLt ut.val ih.2 ⟨μ₁ ut.val.val, (hμ₁ _ ut.val.isLt).1⟩).mpr
              (Relation.EqvGen.rel _ _ (Or.inl rfl))
          have hm1_not_op : μ₁ ut.val.val ∉ openNds :=
            ((hLoops1 j.val j.isLt).2.2.1 _ hm1_in).2
          have hτ_eq : τ₀ (μ₁ ut.val.val) = τ₁ (μ₁ ut.val.val) :=
            (hτ_not_open _ (hμ₁ _ ut.val.isLt).1 hm1_not_op).2
          rw [pow_succ', Equiv.Perm.mul_apply]
          refine ⟨?_, h_rel_succ⟩
          rw [hβ_val, hτ_eq]
          change step₁ ut.val.val = (step₁^[t + 1]) u.val.val
          rw [ih.1, Function.iterate_succ_apply']
      obtain ⟨t, ht⟩ := (hLoopStep1 j.val j.isLt u.val.val u.val.isLt v.val.val v.val.isLt
        u.property v.property hu).mpr hv
      refine (h_sc_pow β u v).mpr ⟨t, ?_⟩
      apply Subtype.ext; apply Fin.ext
      rw [(h_loop_pow t).1, ht]
    · obtain ⟨a₁, ha₁_B, ha₁_cyc, h_a₁, heqv₁⟩ := hu
      obtain ⟨a₂, ha₂_B, ha₂_cyc, h_a₂, heqv₂⟩ := hv
      have hsc_u := (h_posBNew_reach a₁ ha₁_B h_a₁ u heqv₁).symm
      have hsc_v := h_posBNew_reach a₂ ha₂_B h_a₂ v heqv₂
      have hk₁ : k.val = khCycleIdxOfPt cOut a₁ :=
        (hCOut_idx a₁ ha₁_B).2.2 k.val k.isLt |>.mp ha₁_cyc
      have hk₂ : k.val = khCycleIdxOfPt cOut a₂ :=
        (hCOut_idx a₂ ha₂_B).2.2 k.val k.isLt |>.mp ha₂_cyc
      have heqv_out := (hCOut_eqv a₁ ha₁_B a₂ ha₂_B).mp (hk₁.symm.trans hk₂)
      have hsc_mid := (h_cOut_eqv_sc a₁ a₂ heqv_out).2 ha₁_B ha₂_B
      exact hsc_u.trans (hsc_mid.trans hsc_v)

  have h_rawβ_sc_iff : ∀ u v : PosPort,
      rawQβ u = rawQβ v ↔ β.SameCycle u v := by
    intro u v
    constructor
    · intro hq
      have hu : RawRel_β u (rawQβ v) := (h_rawQβ_spec u (rawQβ v)).mp hq
      have hv : RawRel_β v (rawQβ v) := (h_rawQβ_spec v (rawQβ v)).mp rfl
      exact h_rawβ_sc_of_rel u v (rawQβ v) hu hv
    · intro hsc
      obtain ⟨t, ht⟩ := (h_sc_pow β u v).mp hsc
      have hu : RawRel_β u (rawQβ u) := (h_rawQβ_spec u _).mp rfl
      have hv : RawRel_β v (rawQβ u) := by rw [← ht]; exact h_rawβ_pow_rel t u (rawQβ u) hu
      exact ((h_rawQβ_spec v (rawQβ u)).mpr hv).symm

  
  have h_card_sum_split : ∀ {α_t β_t : Type} [Fintype α_t] [DecidableEq α_t] [Fintype β_t] [DecidableEq β_t]
      (P : α_t ⊕ β_t → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        (Finset.univ.filter (fun a : α_t => P (Sum.inl a))).card +
        (Finset.univ.filter (fun b : β_t => P (Sum.inr b))).card := by
    intro α_t β_t _ _ _ _ P _
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sum_type]

  have h_fin_filter_card : ∀ (m : ℕ) (Q : Fin m → Prop) [DecidablePred Q] (p : ℕ → Bool),
      (∀ i : Fin m, Q i ↔ p i.val = true) →
      (Finset.univ.filter Q).card = ((List.range m).filter p).length := by
    intro m Q _ p hQp
    have h_nd : ((List.range m).filter p).Nodup := List.nodup_range.filter p
    rw [← List.toFinset_card_of_nodup h_nd]
    apply Finset.card_nbij (fun i : Fin m => i.val)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_filter, List.mem_range] at hi ⊢
      exact ⟨i.isLt, (hQp i).mp hi⟩
    · intro i₁ _ i₂ _ heq
      exact Fin.ext heq
    · intro k hk
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range] at hk
      refine ⟨⟨k, hk.1⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hQp ⟨k, hk.1⟩).mpr hk.2

  have h_range_add_filter : ∀ (a b : ℕ) (p : ℕ → Bool),
      ((List.range (a + b)).filter p).length =
        ((List.range a).filter p).length +
        ((List.range b).filter (fun k => p (a + k))).length := by
    intro a b p
    rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
    rfl

  have h_filter_split : ∀ {α_t : Type} [Fintype α_t]
      (P Q : α_t → Prop) [DecidablePred P] [DecidablePred Q],
      (Finset.univ.filter P).card =
        (Finset.univ.filter (fun x => Q x ∧ P x)).card +
        (Finset.univ.filter (fun x => ¬ Q x ∧ P x)).card := by
    intro α_t _ P Q _ _
    have hsp := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter P) Q
    have e1 : (Finset.univ.filter P).filter Q = Finset.univ.filter (fun x => Q x ∧ P x) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
    have e2 : (Finset.univ.filter P).filter (fun x => ¬ Q x) =
        Finset.univ.filter (fun x => ¬ Q x ∧ P x) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
    rw [e1, e2] at hsp
    exact hsp.symm

  have hOutLen : outRoots.length = cOut.length := List.length_map _

  
  have h_comp_core : ∀ rIdx : Fin roots.length,
      let r := roots[rIdx.val]'rIdx.isLt
      let vCnt := ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
      let nFr := ((List.range nF).filter (fun i => Nat.beq (vRoot.getD i 0) r)).length
      let xDisksR := ((List.range xCnt).filter (fun d => Nat.beq (vRoot.getD (nF + d) 0) r)).length
      let capsR := ((List.range nL0).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + i) 0) r)).length
      let cupsR := ((List.range nL1).filter (fun j => Nat.beq (vRoot.getD (nF + xCnt + nL0 + j) 0) r)).length
      let eCnt := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
      let kOut := ((List.range outRoots.length).filter (fun idx =>
        Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)).length
      let O_pos := (Finset.univ.filter (fun nd : Fin nNodes =>
        nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx)).card
      let B_pos := (Finset.univ.filter (fun nd : Fin nNodes =>
        nd.val < kB ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx)).card
      let X_pos := (Finset.univ.filter (fun nd : Fin nNodes =>
        kB ≤ nd.val ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx)).card
      let x_sad : ℕ := if ptComp ⟨kB, Nat.lt_add_of_pos_right (by decide)⟩ = rIdx then 1 else 0
      ∃ g_r : ℕ,
        kOut + vCnt + 2 * g_r = 2 + eCnt ∧
        vCnt = nFr + xDisksR + capsR + cupsR ∧
        eCnt + O_pos = B_pos + X_pos ∧
        (res0 = res1 → X_pos = xDisksR) ∧
        (res0 = false → res1 = true → M0 = M1 →
          xDisksR = x_sad ∧ X_pos = 2 * x_sad ∧ nFr = B_pos) := by
    have h_arith_gen : ∀ (nFr xD cups kO caps O_p g_r eC vC : ℕ),
        (nFr + xD) + (cups + kO) + (caps + O_p) + 2 * g_r = (eC + O_p) + 2 →
        vC = nFr + xD + caps + cups →
        kO + vC + 2 * g_r = 2 + eC := by
      intros; omega
    intro rIdx
    dsimp only
    let r := roots[rIdx.val]'rIdx.isLt
    let vCnt := ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
    let nFr := ((List.range nF).filter (fun i => Nat.beq (vRoot.getD i 0) r)).length
    let xDisksR := ((List.range xCnt).filter (fun d => Nat.beq (vRoot.getD (nF + d) 0) r)).length
    let capsR := ((List.range nL0).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + i) 0) r)).length
    let cupsR := ((List.range nL1).filter (fun j => Nat.beq (vRoot.getD (nF + xCnt + nL0 + j) 0) r)).length
    let eCnt := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
    let kOut := ((List.range outRoots.length).filter (fun idx =>
      Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)).length
    let O_pos := (Finset.univ.filter (fun nd : Fin nNodes =>
      nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx)).card
    let B_pos := (Finset.univ.filter (fun nd : Fin nNodes =>
      nd.val < kB ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx)).card
    let X_pos := (Finset.univ.filter (fun nd : Fin nNodes =>
      kB ≤ nd.val ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx)).card
    let x_sad : ℕ := if ptComp ⟨kB, Nat.lt_add_of_pos_right (by decide)⟩ = rIdx then 1 else 0

    let orb : Finset PosPort := Finset.univ.filter (fun u : PosPort => ptComp u.val = rIdx)
    let Cα : Type := { v : Fin (nF + xCnt) // vComp v.val = rIdx }
    let Cβ : Type := { c : RawCβ // compOfβ c = rIdx }
    let Cβα : Type := { c : RawCβα // compOfβα c = rIdx }

    have h_orb_ne : orb.Nonempty := by
      obtain ⟨w, hw_pt⟩ := hPtSurj rIdx
      have h_pt_toPos : ptComp (toPos₀ w).val = ptComp w := by
        symm
        rw [hKer]
        dsimp only [toPos₀]
        by_cases hw : chdNodeCol B col s w.val = true
        · rw [dif_pos hw]; exact Relation.EqvGen.refl w
        · rw [dif_neg hw]; exact Relation.EqvGen.rel w _ (Or.inl rfl)
      exact ⟨toPos₀ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_pt_toPos.trans hw_pt⟩⟩

    have h_orb_α : ∀ x : PosPort, x ∈ orb ↔ α x ∈ orb := by
      intro x
      simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and, h_pt_α]

    have h_orb_β : ∀ x : PosPort, x ∈ orb ↔ β x ∈ orb := by
      intro x
      simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and, h_pt_β]

    have h_orb_conn : ∀ x ∈ orb, ∀ y ∈ orb,
        Relation.EqvGen (fun u v : PosPort => α u = v ∨ β u = v) x y := by
      intro x hx y hy
      have hx_pt : ptComp x.val = rIdx := (Finset.mem_filter.mp hx).2
      have hy_pt : ptComp y.val = rIdx := (Finset.mem_filter.mp hy).2
      have heqv01 : Relation.EqvGen R₀₁ x.val y.val := (hKer x.val y.val).mp (hx_pt.trans hy_pt.symm)
      have hlift := h_conn_lift x.val y.val heqv01
      rw [h_toPos₀_pos x, h_toPos₀_pos y] at hlift
      exact hlift

    let qα : orb → Cα := fun x =>
      ⟨⟨nodeDisk x.val.val.val, (hDisk x.val.val.val x.val.val.isLt).1⟩,
       (hVCompPt x.val.val).trans (Finset.mem_filter.mp x.property).2⟩

    have hqα_surj : Function.Surjective qα := by
      rintro ⟨v, hv⟩
      obtain ⟨nd, hcol, hnd⟩ := hDiskSurj v.val v.isLt
      have hpt : ptComp nd = rIdx := (hVCompPt nd).symm.trans (by rw [hnd]; exact hv)
      refine ⟨⟨⟨nd, hcol⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt⟩⟩, ?_⟩
      apply Subtype.ext; apply Fin.ext
      exact hnd

    have hqα_iff : ∀ x y : orb, qα x = qα y ↔ α.SameCycle x.val y.val := by
      intro x y
      constructor
      · intro hq
        have hd : nodeDisk x.val.val.val = nodeDisk y.val.val.val :=
          congrArg (fun z : Cα => z.val.val) hq
        exact h_α_sameCycle_of_disk x.val y.val hd
      · intro hsc
        obtain ⟨t, ht⟩ := (h_sc_pow α x.val y.val).mp hsc
        apply Subtype.ext; apply Fin.ext
        dsimp only [qα]
        rw [← ht, h_disk_α_pow t x.val]

    let qβ : orb → Cβ := fun x =>
      ⟨rawQβ x.val, (h_rawβ_comp x.val).trans (Finset.mem_filter.mp x.property).2⟩

    have hqβ_surj : Function.Surjective qβ := by
      rintro ⟨c, hc⟩
      obtain ⟨u, hu⟩ := h_rawβ_surj c
      have hpt : ptComp u.val = rIdx := (h_rawβ_comp u).symm.trans (by rw [hu]; exact hc)
      exact ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt⟩⟩, Subtype.ext hu⟩

    have hqβ_iff : ∀ x y : orb, qβ x = qβ y ↔ β.SameCycle x.val y.val := by
      intro x y
      rw [Subtype.ext_iff]
      exact h_rawβ_sc_iff x.val y.val

    let qβα : orb → Cβα := fun x =>
      ⟨rawQβα x.val, (h_rawβα_comp x.val).trans (Finset.mem_filter.mp x.property).2⟩

    have hqβα_surj : Function.Surjective qβα := by
      rintro ⟨c, hc⟩
      obtain ⟨u, hu⟩ := h_rawβα_surj c
      have hpt : ptComp u.val = rIdx := (h_rawβα_comp u).symm.trans (by rw [hu]; exact hc)
      exact ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt⟩⟩, Subtype.ext hu⟩

    have hqβα_iff : ∀ x y : orb, qβα x = qβα y ↔ (β * α).SameCycle x.val y.val := by
      intro x y
      rw [Subtype.ext_iff]
      exact h_rawβα_sc_iff x.val y.val

    obtain ⟨g_r, hg_r⟩ := hMG.1 PosPort Cα Cβ Cβα α β orb qα qβ qβα
      h_orb_ne h_orb_α h_orb_β h_orb_conn hqα_surj hqα_iff hqβ_surj hqβ_iff hqβα_surj hqβα_iff

    
    let p_vr : ℕ → Bool := fun v => Nat.beq (vRoot.getD v 0) r

    have h_vCnt_split : vCnt = nFr + xDisksR + capsR + cupsR := by
      change ((List.range ((nF + xCnt + nL0) + nL1)).filter p_vr).length = _
      rw [h_range_add_filter (nF + xCnt + nL0) nL1 p_vr,
          h_range_add_filter (nF + xCnt) nL0 p_vr,
          h_range_add_filter nF xCnt p_vr]

    have h_card_Cα : Fintype.card Cα = nFr + xDisksR := by
      rw [Fintype.card_subtype]
      have hc := h_fin_filter_card (nF + xCnt) (fun v => vComp v.val = rIdx) p_vr (fun v =>
        hVCompIff v.val (Nat.lt_of_lt_of_le v.isLt
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) rIdx)
      rw [hc, h_range_add_filter nF xCnt p_vr]

    have h_card_Cβ : Fintype.card Cβ = cupsR + kOut := by
      rw [Fintype.card_subtype, h_card_sum_split]
      have hc1 : (Finset.univ.filter (fun j : Fin nL1 =>
          compOfβ (Sum.inl j) = rIdx)).card = cupsR :=
        h_fin_filter_card nL1 _ (fun j => p_vr (nF + xCnt + nL0 + j)) (fun j =>
          hVCompIff (nF + xCnt + nL0 + j.val) (Nat.add_lt_add_left j.isLt _) rIdx)
      have hc2 : (Finset.univ.filter (fun k : Fin cOut.length =>
          compOfβ (Sum.inr k) = rIdx)).card = kOut := by
        dsimp only [kOut]
        rw [hOutLen]
        exact h_fin_filter_card cOut.length _ (fun k => p_vr (outRoots.getD k 0)) (fun k =>
          hVCompIff (outRoots.getD k.val 0)
            (Nat.lt_of_lt_of_le (hOutLt k.val k.isLt)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) rIdx)
      rw [hc1, hc2]

    have h_card_Cβα : Fintype.card Cβα = capsR + O_pos := by
      rw [Fintype.card_subtype, h_card_sum_split]
      have hc1 : (Finset.univ.filter (fun i : Fin nL0 =>
          compOfβα (Sum.inl i) = rIdx)).card = capsR :=
        h_fin_filter_card nL0 _ (fun i => p_vr (nF + xCnt + i)) (fun i =>
          hVCompIff (nF + xCnt + i.val)
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (Nat.le_add_right _ _)) rIdx)
      have hc2 : (Finset.univ.filter (fun w : OpenPos =>
          compOfβα (Sum.inr w) = rIdx)).card = O_pos := by
        apply Finset.card_nbij (fun w : OpenPos => w.val)
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact ⟨w.property.1, w.property.2, hw⟩
        · intro w₁ _ w₂ _ heq
          exact Subtype.ext heq
        · intro nd hnd
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hnd
          refine ⟨⟨nd, ⟨hnd.1, hnd.2.1⟩⟩, ?_, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hnd.2.2
      rw [hc1, hc2]

    
    let S_r : Finset (Fin nNodes) :=
      Finset.univ.filter (fun nd : Fin nNodes => chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx)

    have h_orb_Sr : orb.card = S_r.card := by
      apply Finset.card_nbij (fun u : PosPort => u.val)
      · intro u hu
        simp only [orb, S_r, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact ⟨u.property, hu⟩
      · intro u₁ _ u₂ _ heq
        exact Subtype.ext heq
      · intro nd hnd
        simp only [S_r, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hnd
        refine ⟨⟨nd, hnd.1⟩, ?_, rfl⟩
        simp only [orb, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hnd.2

    have h_Sr_BX : S_r.card = B_pos + X_pos := by
      have hsp := h_filter_split
        (fun nd : Fin nNodes => chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx)
        (fun nd : Fin nNodes => nd.val < kB)
      have hf2 : Finset.univ.filter (fun nd : Fin nNodes =>
          ¬ nd.val < kB ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx) =
        Finset.univ.filter (fun nd : Fin nNodes =>
          kB ≤ nd.val ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx) :=
        Finset.filter_congr (fun nd _ => by rw [Nat.not_lt])
      change S_r.card = B_pos + _ at hsp
      rw [hf2] at hsp
      exact hsp

    have h_Sr_eO : S_r.card = eCnt + O_pos := by
      have hsp := h_filter_split
        (fun nd : Fin nNodes => chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx)
        (fun nd : Fin nNodes => nd.val ∈ openNds)
      let G_pos := Finset.univ.filter (fun nd : Fin nNodes =>
        nd.val ∉ openNds ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx)
      have heCnt_eq : eCnt = G_pos.card := by
        have hedges_eq : edges = glues.map (fun p => nodeDisk p.1) := by
          dsimp only [edges]
          rw [hSm0Glues]
        have he_len : eCnt = (glues.filter (fun p => p_vr (nodeDisk p.1))).length := by
          dsimp only [eCnt, p_vr]
          rw [hedges_eq, List.filter_map, List.length_map]
          rfl
        have hgf_nd : (glues.filter (fun p => p_vr (nodeDisk p.1))).Nodup :=
          hGluesNd.filter _
        rw [he_len, ← List.toFinset_card_of_nodup hgf_nd, List.toFinset_filter]
        apply Finset.card_bij (fun (p : ℕ × ℕ) hp =>
          have hp_g : p ∈ glues := List.mem_toFinset.mp (Finset.mem_filter.mp hp).1
          have hp1_lt : p.1 < nNodes := Nat.lt_trans (hGlueSpec p hp_g).1 (hGlueSpec p hp_g).2.1
          have hp2_lt : p.2 < nNodes := (hGlueSpec p hp_g).2.1
          if chdNodeCol B col s p.1 then (⟨p.1, hp1_lt⟩ : Fin nNodes) else ⟨p.2, hp2_lt⟩)
        · intro p hp
          simp only [Finset.mem_filter, List.mem_toFinset] at hp
          obtain ⟨hp_g, hp_vr⟩ := hp
          obtain ⟨hp_lt, hp2_lt, hp_col_ne⟩ := hGlueSpec p hp_g
          have hp1_lt : p.1 < nNodes := Nat.lt_trans hp_lt hp2_lt
          have hp1_pt : ptComp ⟨p.1, hp1_lt⟩ = rIdx := by
            have hd_lt : nodeDisk p.1 < nVerts :=
              Nat.lt_of_lt_of_le (hDisk p.1 hp1_lt).1
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
            exact (hVCompPt ⟨p.1, hp1_lt⟩).symm.trans ((hVCompIff (nodeDisk p.1) hd_lt rIdx).mpr hp_vr)
          have hp2_pt : ptComp ⟨p.2, hp2_lt⟩ = rIdx := by
            have heqv12 : Relation.EqvGen R₀₁ ⟨p.1, hp1_lt⟩ ⟨p.2, hp2_lt⟩ :=
              Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl hp_g)))
            exact ((hKer ⟨p.2, hp2_lt⟩ ⟨p.1, hp1_lt⟩).mpr (Relation.EqvGen.symm _ _ heqv12)).trans hp1_pt
          have hp1_not_op : p.1 ∉ openNds :=
            fun hop => hDisjGO p.1 (List.mem_flatMap.mpr ⟨p, hp_g, by simp⟩) p.1 hop rfl
          have hp2_not_op : p.2 ∉ openNds :=
            fun hop => hDisjGO p.2 (List.mem_flatMap.mpr ⟨p, hp_g, by simp⟩) p.2 hop rfl
          simp only [G_pos, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hc1 : chdNodeCol B col s p.1 = true
          · rw [if_pos hc1]
            exact ⟨hp1_not_op, hc1, hp1_pt⟩
          · have hc1f : chdNodeCol B col s p.1 = false := Bool.eq_false_iff.mpr hc1
            have hc2 : chdNodeCol B col s p.2 = true := by
              cases hc2' : chdNodeCol B col s p.2
              · exact absurd (hc1f.trans hc2'.symm) hp_col_ne
              · rfl
            rw [if_neg hc1]
            exact ⟨hp2_not_op, hc2, hp2_pt⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, List.mem_toFinset] at hp₁ hp₂
          have hval_eq := congrArg Fin.val heq
          dsimp only at hval_eq
          have hp₁_1 : p₁.1 < nNodes := Nat.lt_trans (hGlueSpec p₁ hp₁.1).1 (hGlueSpec p₁ hp₁.1).2.1
          have hp₁_2 : p₁.2 < nNodes := (hGlueSpec p₁ hp₁.1).2.1
          have hp₂_1 : p₂.1 < nNodes := Nat.lt_trans (hGlueSpec p₂ hp₂.1).1 (hGlueSpec p₂ hp₂.1).2.1
          have hp₂_2 : p₂.2 < nNodes := (hGlueSpec p₂ hp₂.1).2.1
          let z : ℕ := ((if chdNodeCol B col s p₁.1 then (⟨p₁.1, hp₁_1⟩ : Fin nNodes) else ⟨p₁.2, hp₁_2⟩) : Fin nNodes).val
          have hz1 : z = p₁.1 ∨ z = p₁.2 := by
            dsimp only [z]
            by_cases hc : chdNodeCol B col s p₁.1 = true
            · rw [if_pos hc]; exact Or.inl rfl
            · rw [if_neg hc]; exact Or.inr rfl
          have hz2 : z = p₂.1 ∨ z = p₂.2 := by
            dsimp only [z]
            rw [hval_eq]
            by_cases hc : chdNodeCol B col s p₂.1 = true
            · rw [if_pos hc]; exact Or.inl rfl
            · rw [if_neg hc]; exact Or.inr rfl
          exact h_flat_inj glues p₁ p₂ z hFlatNd hp₁.1 hp₂.1 hz1 hz2
        · intro nd hnd
          simp only [G_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hnd
          obtain ⟨hnd_not_op, hnd_col, hnd_pt⟩ := hnd
          have hnd_app : nd.val ∈ flatGlues ++ openNds :=
            hPartPerm.mem_iff.mpr (List.mem_range.mpr nd.isLt)
          have hnd_flat : nd.val ∈ flatGlues := by
            rcases List.mem_append.mp hnd_app with h1 | h2
            · exact h1
            · exact absurd h2 hnd_not_op
          obtain ⟨p, hp_g, hnd_p⟩ := List.mem_flatMap.mp hnd_flat
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd_p
          obtain ⟨hp_lt, hp2_lt, hp_col_ne⟩ := hGlueSpec p hp_g
          have hp1_lt : p.1 < nNodes := Nat.lt_trans hp_lt hp2_lt
          have hd_lt : nodeDisk p.1 < nVerts :=
            Nat.lt_of_lt_of_le (hDisk p.1 hp1_lt).1
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
          rcases hnd_p with h_eq1 | h_eq2
          · have hp1_fin : (⟨p.1, hp1_lt⟩ : Fin nNodes) = nd := Fin.ext h_eq1.symm
            have hp_vr : p_vr (nodeDisk p.1) = true := by
              rw [← hVCompIff (nodeDisk p.1) hd_lt rIdx, hVCompPt ⟨p.1, hp1_lt⟩, hp1_fin]
              exact hnd_pt
            refine ⟨p, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp_g, hp_vr⟩, ?_⟩
            have hc1 : chdNodeCol B col s p.1 = true := by rw [← h_eq1]; exact hnd_col
            simp [hc1, hp1_fin]
          · have hp2_fin : (⟨p.2, hp2_lt⟩ : Fin nNodes) = nd := Fin.ext h_eq2.symm
            have heqv12 : Relation.EqvGen R₀₁ ⟨p.1, hp1_lt⟩ ⟨p.2, hp2_lt⟩ :=
              Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl hp_g)))
            have hp1_pt : ptComp ⟨p.1, hp1_lt⟩ = rIdx :=
              ((hKer ⟨p.1, hp1_lt⟩ ⟨p.2, hp2_lt⟩).mpr heqv12).trans (by rw [hp2_fin]; exact hnd_pt)
            have hp_vr : p_vr (nodeDisk p.1) = true :=
              (hVCompIff (nodeDisk p.1) hd_lt rIdx).mp ((hVCompPt ⟨p.1, hp1_lt⟩).trans hp1_pt)
            refine ⟨p, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp_g, hp_vr⟩, ?_⟩
            have hc2 : chdNodeCol B col s p.2 = true := by rw [← h_eq2]; exact hnd_col
            have hc1 : chdNodeCol B col s p.1 = false := by
              cases hc1' : chdNodeCol B col s p.1
              · rfl
              · exact absurd (hc1'.trans hc2.symm) hp_col_ne
            simp [hc1, hp2_fin]
      change S_r.card = O_pos + G_pos.card at hsp
      rw [← heCnt_eq, Nat.add_comm] at hsp
      exact hsp

    have h_gen_eq : kOut + vCnt + 2 * g_r = 2 + eCnt := by
      rw [h_card_Cα, h_card_Cβ, h_card_Cβα, h_orb_Sr, h_Sr_eO] at hg_r
      exact h_arith_gen nFr xDisksR cupsR kOut capsR O_pos g_r eCnt vCnt hg_r h_vCnt_split

    have h_att_X : res0 = res1 → X_pos = xDisksR := by
      intro h_r_eq
      have hx_card : xDisksR =
          (Finset.univ.filter (fun d : Fin xCnt => vComp (nF + d.val) = rIdx)).card := by
        symm
        exact h_fin_filter_card xCnt _ (fun d => p_vr (nF + d)) (fun d =>
          hVCompIff (nF + d.val)
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left d.isLt nF)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) rIdx)
      rw [hx_card]
      apply Finset.card_bij (fun (nd : Fin nNodes) hnd =>
        have hkB_le : kB ≤ nd.val := (Finset.mem_filter.mp hnd).2.1
        have hlt_x : nodeDisk nd.val - nF < xCnt :=
          Nat.sub_lt_left_of_lt_add ((hDisk nd.val nd.isLt).2.2.2.2 hkB_le) (hDisk nd.val nd.isLt).1
        (⟨nodeDisk nd.val - nF, hlt_x⟩ : Fin xCnt))
      · intro nd hnd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnd ⊢
        have hnF_le := (hDisk nd.val nd.isLt).2.2.2.2 hnd.1
        rw [Nat.add_sub_of_le hnF_le, hVCompPt nd]
        exact hnd.2.2
      · intro nd₁ hnd₁ nd₂ hnd₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnd₁ hnd₂
        have hsub_eq := congrArg Fin.val heq
        dsimp only at hsub_eq
        have hnF1 := (hDisk nd₁.val nd₁.isLt).2.2.2.2 hnd₁.1
        have hnF2 := (hDisk nd₂.val nd₂.isLt).2.2.2.2 hnd₂.1
        have hd_eq : nodeDisk nd₁.val = nodeDisk nd₂.val := by
          rw [← Nat.add_sub_of_le hnF1, hsub_eq, Nat.add_sub_of_le hnF2]
        exact hDiskInjEq h_r_eq nd₁ nd₂ hnd₁.1 hnd₂.1 hnd₁.2.1 hnd₂.2.1 hd_eq
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        obtain ⟨nd, hcol, hnd_d⟩ := hDiskSurj (nF + d.val) (Nat.add_lt_add_left d.isLt nF)
        have hkB_le : kB ≤ nd.val := by
          by_contra hnot
          have hlt_nF := (hDisk nd.val nd.isLt).2.2.2.1 (Nat.lt_of_not_le hnot)
          rw [hnd_d] at hlt_nF
          exact Nat.lt_irrefl nF (Nat.lt_of_le_of_lt (Nat.le_add_right nF d.val) hlt_nF)
        have hpt : ptComp nd = rIdx := (hVCompPt nd).symm.trans (by rw [hnd_d]; exact hd)
        refine ⟨nd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hkB_le, hcol, hpt⟩⟩, ?_⟩
        apply Fin.ext
        dsimp only
        rw [hnd_d, Nat.add_sub_cancel_left]

    have h_sad_ids : res0 = false → res1 = true → M0 = M1 →
        xDisksR = x_sad ∧ X_pos = 2 * x_sad ∧ nFr = B_pos := by
      intro hr0 hr1 hM01
      let nd_kB : Fin nNodes := ⟨kB, Nat.lt_add_of_pos_right (by decide)⟩
      have hxCnt_1 : xCnt = 1 := by dsimp [xCnt]; rw [hr0, hr1]; rfl
      have hd_kB : nodeDisk kB = nF := by
        have := hDiskSad hr0 hr1 0 (by decide)
        rw [Nat.add_zero] at this
        exact this
      have h_vc_nF : vComp nF = ptComp nd_kB := by
        have := hVCompPt nd_kB
        dsimp only [nd_kB] at this
        rw [hd_kB] at this
        exact this
      have h_xD_eq : xDisksR = x_sad := by
        have hnF_lt : nF < nVerts := by
          have hpos : 0 < xCnt := by rw [hxCnt_1]; decide
          exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        have h_iff := hVCompIff nF hnF_lt rIdx
        rw [h_vc_nF] at h_iff
        have h_len1 : ∀ p : ℕ → Bool, ((List.range 1).filter p).length = if p 0 = true then 1 else 0 := by
          intro p
          change (match p 0 with | true => [0] | false => []).length = _
          cases p 0 <;> rfl
        dsimp only [xDisksR, x_sad]
        rw [hxCnt_1, h_len1]
        change (if Nat.beq (vRoot.getD nF 0) r = true then 1 else 0) =
          if ptComp nd_kB = rIdx then 1 else 0
        by_cases hpt : ptComp nd_kB = rIdx
        · rw [if_pos (h_iff.mp hpt), if_pos hpt]
        · have hnot : ¬ Nat.beq (vRoot.getD nF 0) r = true := fun ht => hpt (h_iff.mpr ht)
          rw [if_neg hnot, if_neg hpt]
      have h_X_eq : X_pos = 2 * x_sad := by
        have h_pt_allX : ∀ nd : Fin nNodes, kB ≤ nd.val → ptComp nd = ptComp nd_kB := by
          intro nd hge
          let j := nd.val - kB
          have hj_lt : j < 4 := by have := nd.isLt; dsimp [j, kB, nNodes] at *; omega
          have hnd_j : nd.val = kB + j := by dsimp [j, kB] at *; omega
          have hd_nd : nodeDisk nd.val = nF := by rw [hnd_j]; exact hDiskSad hr0 hr1 j hj_lt
          rw [← hVCompPt nd, hd_nd, h_vc_nF]
        dsimp only [X_pos, x_sad]
        by_cases hpt : ptComp nd_kB = rIdx
        · rw [if_pos hpt, Nat.mul_one]
          by_cases hs : s = true
          · let n0 : Fin nNodes := ⟨kB, Nat.lt_add_of_pos_right (by decide)⟩
            let n2 : Fin nNodes := ⟨kB + 2, by dsimp [nNodes]; omega⟩
            have h_set : Finset.univ.filter (fun nd : Fin nNodes =>
                kB ≤ nd.val ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx) = {n0, n2} := by
              ext nd
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨hge, hcol, _⟩
                unfold chdNodeCol at hcol
                have hnot_lt : ¬ nd.val < B.length := Nat.not_lt.mpr hge
                rw [if_neg hnot_lt, hs] at hcol
                have h_mod0 : (nd.val - B.length) % 2 = 0 := by
                  cases hb : Nat.beq ((nd.val - B.length) % 2) 0
                  · rw [hb] at hcol; cases hcol
                  · exact Nat.eq_of_beq_eq_true hb
                have hlt4 : nd.val < B.length + 4 := nd.isLt
                have hor : nd.val = kB ∨ nd.val = kB + 2 := by dsimp [kB] at *; omega
                rcases hor with h0 | h2
                · exact Or.inl (Fin.ext h0)
                · exact Or.inr (Fin.ext h2)
              · rintro (rfl | rfl)
                · refine ⟨le_refl kB, ?_, hpt⟩
                  unfold chdNodeCol
                  have hnot : ¬ n0.val < B.length := Nat.lt_irrefl B.length
                  have hsub : (n0.val - B.length) % 2 = 0 := by dsimp [n0, kB]; omega
                  rw [if_neg hnot, hs, hsub]
                  rfl
                · refine ⟨Nat.le_add_right kB 2, ?_, (h_pt_allX n2 (Nat.le_add_right kB 2)).trans hpt⟩
                  unfold chdNodeCol
                  have hnot : ¬ n2.val < B.length := by dsimp [n2, kB]; omega
                  have hsub : (n2.val - B.length) % 2 = 0 := by dsimp [n2, kB]; omega
                  rw [if_neg hnot, hs, hsub]
                  rfl
            have hne02 : n0 ≠ n2 := by intro h; have := congrArg Fin.val h; dsimp [n0, n2] at this; omega
            rw [h_set, Finset.card_pair hne02]
          · have hsf : s = false := Bool.eq_false_iff.mpr hs
            let n1 : Fin nNodes := ⟨kB + 1, by dsimp [nNodes]; omega⟩
            let n3 : Fin nNodes := ⟨kB + 3, by dsimp [nNodes]; omega⟩
            have h_set : Finset.univ.filter (fun nd : Fin nNodes =>
                kB ≤ nd.val ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = rIdx) = {n1, n3} := by
              ext nd
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨hge, hcol, _⟩
                unfold chdNodeCol at hcol
                have hnot_lt : ¬ nd.val < B.length := Nat.not_lt.mpr hge
                rw [if_neg hnot_lt, hsf] at hcol
                have h_mod1 : (nd.val - B.length) % 2 ≠ 0 := by
                  intro h0
                  rw [h0] at hcol
                  cases hcol
                have hlt4 : nd.val < B.length + 4 := nd.isLt
                have hor : nd.val = kB + 1 ∨ nd.val = kB + 3 := by dsimp [kB] at *; omega
                rcases hor with h1 | h3
                · exact Or.inl (Fin.ext h1)
                · exact Or.inr (Fin.ext h3)
              · rintro (rfl | rfl)
                · refine ⟨Nat.le_add_right kB 1, ?_, (h_pt_allX n1 (Nat.le_add_right kB 1)).trans hpt⟩
                  unfold chdNodeCol
                  have hnot : ¬ n1.val < B.length := by dsimp [n1, kB]; omega
                  have hsub : (n1.val - B.length) % 2 = 1 := by dsimp [n1, kB]; omega
                  rw [if_neg hnot, hsf, hsub]
                  rfl
                · refine ⟨Nat.le_add_right kB 3, ?_, (h_pt_allX n3 (Nat.le_add_right kB 3)).trans hpt⟩
                  unfold chdNodeCol
                  have hnot : ¬ n3.val < B.length := by dsimp [n3, kB]; omega
                  have hsub : (n3.val - B.length) % 2 = 1 := by dsimp [n3, kB]; omega
                  rw [if_neg hnot, hsf, hsub]
                  rfl
            have hne13 : n1 ≠ n3 := by intro h; have := congrArg Fin.val h; dsimp [n1, n3] at this; omega
            rw [h_set, Finset.card_pair hne13]
        · rw [if_neg hpt, Nat.mul_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro nd hnd
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnd
          exact hpt ((h_pt_allX nd hnd.1).symm.trans hnd.2.2)
      have h_nFr_eq : nFr = B_pos := by
        have hnFr_card : nFr =
            (Finset.univ.filter (fun i : Fin nF => vComp i.val = rIdx)).card := by
          symm
          exact h_fin_filter_card nF _ p_vr (fun i =>
            hVCompIff i.val
              (Nat.lt_of_lt_of_le i.isLt
                (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
                  (Nat.le_add_right _ _))) rIdx)
        rw [hnFr_card]
        symm
        have h_inv_M0 : ∀ z : ℕ, khPartner M0 (khPartner M0 z) = z := by
          intro z
          by_cases hz : z ∈ B
          · exact (hPart_M0 z hz).2.2.1
          · have hf := h_partner_fix B M0
              (fun p hp => ⟨(hPairs_M0 p hp).1, (hPairs_M0 p hp).2.1⟩) z hz
            rw [hf, hf]
        have h_self_eqv0 : ∀ x y : ℕ,
            Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v) x y →
            y = x ∨ y = khPartner M0 x := by
          intro x y heqv
          induction heqv with
          | refl u => exact Or.inl rfl
          | rel u v huv =>
            rcases huv with rfl | rfl
            · exact Or.inr rfl
            · rw [← hM01]; exact Or.inr rfl
          | symm u v _ ih =>
            rcases ih with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (h_inv_M0 u).symm
          | trans u v w _ _ ih1 ih2 =>
            rcases ih1 with rfl | rfl
            · exact ih2
            · rcases ih2 with rfl | rfl
              · exact Or.inr rfl
              · exact Or.inl (h_inv_M0 u)
        apply Finset.card_bij (fun (nd : Fin nNodes) hnd =>
          have hlt : nd.val < kB := (Finset.mem_filter.mp hnd).2.1
          (⟨nodeDisk nd.val, (hDisk nd.val nd.isLt).2.2.2.1 hlt⟩ : Fin nF))
        · intro nd hnd
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnd ⊢
          exact (hVCompPt nd).trans hnd.2.2
        · intro nd₁ hnd₁ nd₂ hnd₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnd₁ hnd₂
          have hd_eq : nodeDisk nd₁.val = nodeDisk nd₂.val := congrArg Fin.val heq
          have hb1 : Nat.blt nd₁.val B.length = true := Nat.blt_eq.mpr hnd₁.1
          have hb2 : Nat.blt nd₂.val B.length = true := Nat.blt_eq.mpr hnd₂.1
          have hidx_eq : khCycleIdxOfPt c01 (B.getD nd₁.val 0) =
              khCycleIdxOfPt c01 (B.getD nd₂.val 0) := by
            change chdPsNodeDisk B c01 res0 res1 nd₁.val =
              chdPsNodeDisk B c01 res0 res1 nd₂.val at hd_eq
            unfold chdPsNodeDisk at hd_eq
            dsimp only at hd_eq
            rw [if_pos hb1, if_pos hb2] at hd_eq
            exact hd_eq
          have hm1 : B.getD nd₁.val 0 ∈ B := by
            rw [h_getD_eq B nd₁.val hnd₁.1]; exact List.getElem_mem hnd₁.1
          have hm2 : B.getD nd₂.val 0 ∈ B := by
            rw [h_getD_eq B nd₂.val hnd₂.1]; exact List.getElem_mem hnd₂.1
          have heqv := (hC01_eqv _ hm1 _ hm2).mp hidx_eq
          have hor := h_self_eqv0 _ _ heqv
          have hc1 : col (B.getD nd₁.val 0) = true := by
            have hc := hnd₁.2.1; unfold chdNodeCol at hc; rw [if_pos hnd₁.1] at hc; exact hc
          have hc2 : col (B.getD nd₂.val 0) = true := by
            have hc := hnd₂.2.1; unfold chdNodeCol at hc; rw [if_pos hnd₂.1] at hc; exact hc
          have hu_eq : B.getD nd₂.val 0 = B.getD nd₁.val 0 := by
            rcases hor with h_same | h_part
            · exact h_same
            · exfalso
              have hcp := (hPart_M0 _ hm1).2.2.2.1
              rw [← h_part, hc1, hc2] at hcp
              cases hcp
          rw [h_getD_eq B nd₂.val hnd₂.1, h_getD_eq B nd₁.val hnd₁.1] at hu_eq
          exact Fin.ext ((hB_nd.getElem_inj_iff).mp hu_eq).symm
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          obtain ⟨nd, hcol, hnd_i⟩ := hDiskSurj i.val
            (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right nF xCnt))
          have hlt_kB : nd.val < kB := by
            by_contra hnot
            have hnF_le := (hDisk nd.val nd.isLt).2.2.2.2 (Nat.le_of_not_lt hnot)
            rw [hnd_i] at hnF_le
            exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le i.isLt hnF_le)
          have hpt : ptComp nd = rIdx := (hVCompPt nd).symm.trans (by rw [hnd_i]; exact hi)
          refine ⟨nd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hlt_kB, hcol, hpt⟩⟩, ?_⟩
          exact Fin.ext hnd_i
      exact ⟨h_xD_eq, h_X_eq, h_nFr_eq⟩

    exact ⟨g_r, h_gen_eq, h_vCnt_split, h_Sr_eO.symm.trans h_Sr_BX, h_att_X, h_sad_ids⟩

  have h_arith_att : ∀ (g_r vC nFr xD caps cups kO eC O_p B_p X_p : ℕ),
      kO + vC + 2 * g_r = 2 + eC →
      vC = nFr + xD + caps + cups →
      eC + O_p = B_p + X_p →
      X_p = xD →
      2 - 2 * (g_r : ℤ) - ((nFr + caps + cups + kO : ℕ) : ℤ) = (O_p : ℤ) - (B_p : ℤ) := by
    intros; omega

  have h_arith_sad : ∀ (g_r vC nFr xD caps cups kO eC O_p B_p X_p x_s : ℕ),
      kO + vC + 2 * g_r = 2 + eC →
      vC = nFr + xD + caps + cups →
      eC + O_p = B_p + X_p →
      xD = x_s →
      X_p = 2 * x_s →
      nFr = B_p →
      2 - 2 * (g_r : ℤ) - ((caps + cups + kO : ℕ) : ℤ) = (O_p : ℤ) - (x_s : ℤ) := by
    intros; omega

  let g : Fin roots.length → ℕ := fun rIdx => Classical.choose (h_comp_core rIdx)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro rIdx
    exact (Classical.choose_spec (h_comp_core rIdx)).1
  · intro h_r_eq rIdx
    obtain ⟨h_gen, h_vCnt, h_eOBX, h_att, _⟩ := Classical.choose_spec (h_comp_core rIdx)
    exact h_arith_att (g rIdx) _ _ _ _ _ _ _ _ _ _ h_gen h_vCnt h_eOBX (h_att h_r_eq)
  · intro hr0 hr1 hM01 rIdx
    obtain ⟨h_gen, h_vCnt, h_eOBX, _, h_sad⟩ := Classical.choose_spec (h_comp_core rIdx)
    obtain ⟨hxD, hX2, hnFrB⟩ := h_sad hr0 hr1 hM01
    have h_ite_cast :
        (if ptComp ⟨kB, Nat.lt_add_of_pos_right (by decide)⟩ = rIdx then (1 : ℤ) else 0) =
        (((if ptComp ⟨kB, Nat.lt_add_of_pos_right (by decide)⟩ = rIdx then (1 : ℕ) else 0) : ℕ) : ℤ) := by
      by_cases hk : ptComp ⟨kB, Nat.lt_add_of_pos_right (by decide)⟩ = rIdx
      · rw [if_pos hk, if_pos hk]; rfl
      · rw [if_neg hk, if_neg hk]; rfl
    rw [h_ite_cast]
    exact h_arith_sad (g rIdx) _ _ _ _ _ _ _ _ _ _ _ h_gen h_vCnt h_eOBX hxD hX2 hnFrB

