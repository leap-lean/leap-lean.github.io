import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part14
import Submission.RasmussenObstruction.Part15
import Submission.RasmussenObstruction.Part18

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem discrete_r2_bigon_to_fwd (L_s L_b : CheckerboardLink)
    (hKit : CurlStabilizesValidSpec)
    (hVal_s : IsValidCheckerboardLink L_s)
    (hVal_b : IsValidCheckerboardLink L_b)
    (hIns : IsDiscreteR2BigonInsert L_s L_b) :
    NonR3TemplateFwd L_s L_b :=
by
  rcases hKit with ⟨hPermRefl, _hPermSymm, _hPermTrans, hPermVal, hFreeVal, hR1Val,
    hPortSpec, hRelabSpec, _hPermFreeSpec, hPermCrSpec, hSigmaPerm⟩

  
  
  
  have getD_append_left : ∀ {α : Type} (l₁ l₂ : List α) (d : α) (i : ℕ),
      i < l₁.length → (l₁ ++ l₂).getD i d = l₁.getD i d := by
    intro α l₁ l₂ d
    induction l₁ with
    | nil => intro i hi; simp at hi
    | cons hd tl ih =>
        intro i hi
        cases i with
        | zero => rfl
        | succ k => exact ih k (by simp at hi; omega)

  have getD_append_right : ∀ {α : Type} (l₁ l₂ : List α) (d : α) (i : ℕ),
      l₁.length ≤ i → (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
    intro α l₁ l₂ d
    induction l₁ with
    | nil => intro i _; simp
    | cons hd tl ih =>
        intro i hi
        cases i with
        | zero => simp at hi
        | succ k =>
            have hk : tl.length ≤ k := by simp at hi; omega
            have hsub : k + 1 - (hd :: tl).length = k - tl.length := by simp
            rw [hsub]
            exact ih k hk

  have getD_take : ∀ {α : Type} (l : List α) (d : α) (m i : ℕ),
      i < m → (l.take m).getD i d = l.getD i d := by
    intro α l d
    induction l with
    | nil => intro m i _; simp
    | cons hd tl ih =>
        intro m i hi
        cases m with
        | zero => omega
        | succ m' =>
            cases i with
            | zero => rfl
            | succ i' => exact ih m' i' (by omega)

  have getD_map_range : ∀ {α : Type} (m : ℕ) (f : ℕ → α) (d : α) (i : ℕ),
      i < m → ((List.range m).map f).getD i d = f i := by
    intro α m f d i hi
    have hlen : i < ((List.range m).map f).length := by simp [hi]
    rw [List.getD_eq_getElem _ _ hlen]
    simp

  have getD_ofFn : ∀ {α : Type} {m : ℕ} (f : Fin m → α) (d : α) (i : ℕ) (hi : i < m),
      (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
    intro α m f d i hi
    have hlen : i < (List.ofFn f).length := by simp [hi]
    rw [List.getD_eq_getElem _ _ hlen]
    simp

  have arcs_len : ∀ D : PlanarDiagram, (diagramAllArcsFlat D).length = 4 * D.length := by
    intro D
    induction D with
    | nil => rfl
    | cons c tl ih =>
        have hcons : diagramAllArcsFlat (c :: tl) =
            [c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat tl := rfl
        rw [hcons, List.length_append, ih]
        simp; omega

  have arcs_append : ∀ D₁ D₂ : PlanarDiagram,
      diagramAllArcsFlat (D₁ ++ D₂) = diagramAllArcsFlat D₁ ++ diagramAllArcsFlat D₂ := by
    intro D₁ D₂
    unfold diagramAllArcsFlat
    exact List.flatMap_append

  have arcs_getD : ∀ (D : PlanarDiagram) (p : ℕ), p < 4 * D.length →
      let c := D.getD (p / 4) (0, 0, 0, 0, true)
      (diagramAllArcsFlat D).getD p 0 =
        match p % 4 with
        | 0 => c.1
        | 1 => c.2.1
        | 2 => c.2.2.1
        | _ => c.2.2.2.1 := by
    intro D
    induction D with
    | nil => intro p hp; simp at hp
    | cons hd tl ih =>
        intro p hp
        have hcons : diagramAllArcsFlat (hd :: tl) =
            [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1] ++ diagramAllArcsFlat tl := rfl
        by_cases hp4 : p < 4
        · have hdiv : p / 4 = 0 := by omega
          rw [hcons, getD_append_left _ _ _ _ (by simp [hp4])]
          rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
        · have hp' : p - 4 < 4 * tl.length := by simp at hp; omega
          rw [hcons, getD_append_right _ _ _ _ (by simp; omega)]
          simp only [List.length_cons, List.length_nil]
          have hdiv : p / 4 = (p - 4) / 4 + 1 := by omega
          have hmod : p % 4 = (p - 4) % 4 := by omega
          have hget : (hd :: tl).getD (p / 4) (0, 0, 0, 0, true) =
              tl.getD ((p - 4) / 4) (0, 0, 0, 0, true) := by rw [hdiv]; rfl
          rw [hget, hmod]
          exact ih (p - 4) hp'

  have refPortIn_congr_all : ∀ (D₁ D₂ : PlanarDiagram),
      D₁.length = D₂.length →
      (∀ r < D₁.length,
        crossingIsPos (D₁.getD r (0, 0, 0, 0, true)) =
          crossingIsPos (D₂.getD r (0, 0, 0, 0, true))) →
      ∀ p : ℕ, refPortIn D₁ p = refPortIn D₂ p := by
    intro D₁ D₂ hlen hpos p
    unfold refPortIn
    by_cases hr : p / 4 < D₁.length
    · have hr2 : p / 4 < D₂.length := hlen ▸ hr
      have hp := hpos (p / 4) hr
      rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hr2] at hp
      simp only [dif_pos hr, dif_pos hr2, hp]
    · have hr2 : ¬ (p / 4 < D₂.length) := by omega
      simp only [dif_neg hr, dif_neg hr2]

  have refPortIn_append_left : ∀ (D₁ D₂ : PlanarDiagram) (p : ℕ),
      p < 4 * D₁.length → refPortIn (D₁ ++ D₂) p = refPortIn D₁ p := by
    intro D₁ D₂ p hp
    have hr1 : p / 4 < D₁.length := by omega
    have hr12 : p / 4 < (D₁ ++ D₂).length := by simp; omega
    unfold refPortIn
    simp only [dif_pos hr1, dif_pos hr12, List.getElem_append_left hr1]

  have replaceArc_len : ∀ (D : PlanarDiagram) (aOld aNew : ℕ),
      (replaceArcAtEntry D aOld aNew).length = D.length := by
    intro D aOld aNew; simp [replaceArcAtEntry]

  have replaceArc_sign : ∀ (D : PlanarDiagram) (aOld aNew r : ℕ),
      r < D.length →
      crossingIsPos ((replaceArcAtEntry D aOld aNew).getD r (0, 0, 0, 0, true)) =
        crossingIsPos (D.getD r (0, 0, 0, 0, true)) := by
    intro D aOld aNew r hr
    unfold replaceArcAtEntry
    rw [getD_map_range D.length _ _ r hr]
    rfl

  have replaceArc_refPortIn : ∀ (D : PlanarDiagram) (aOld aNew p : ℕ),
      refPortIn (replaceArcAtEntry D aOld aNew) p = refPortIn D p := by
    intro D aOld aNew p
    exact refPortIn_congr_all _ _ (replaceArc_len D aOld aNew)
      (fun r hr => replaceArc_sign D aOld aNew r (by simpa [replaceArc_len] using hr)) p

  have replaceArc_getD : ∀ (D : PlanarDiagram) (aOld aNew p : ℕ),
      p < 4 * D.length →
      (diagramAllArcsFlat (replaceArcAtEntry D aOld aNew)).getD p 0 =
        if ((diagramAllArcsFlat D).getD p 0 == aOld) && refPortIn D p then aNew
        else (diagramAllArcsFlat D).getD p 0 := by
    intro D aOld aNew p hp
    have hlen : p < 4 * (replaceArcAtEntry D aOld aNew).length := by
      simpa [replaceArc_len] using hp
    have hr : p / 4 < D.length := by omega
    rw [arcs_getD _ p hlen, arcs_getD D p hp]
    have hget : (replaceArcAtEntry D aOld aNew).getD (p / 4) (0, 0, 0, 0, true) =
        (let c := D.getD (p / 4) (0, 0, 0, 0, true)
         let upd := fun j cur => if cur == aOld && refPortIn D (4 * (p / 4) + j) then aNew else cur
         (upd 0 c.1, upd 1 c.2.1, upd 2 c.2.2.1, upd 3 c.2.2.2.1, c.2.2.2.2)) := by
      unfold replaceArcAtEntry
      exact getD_map_range D.length _ _ (p / 4) hr
    rw [hget]
    have hmod : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    have hdivmod : 4 * (p / 4) + p % 4 = p := by omega
    rcases hmod with hm | hm | hm | hm
    · simp only [hm, Nat.add_zero] at hdivmod ⊢; rw [hdivmod]
    · simp only [hm] at hdivmod ⊢; rw [hdivmod]
    · simp only [hm] at hdivmod ⊢; rw [hdivmod]
    · simp only [hm] at hdivmod ⊢; rw [hdivmod]

  have entryPort_unique_cond : ∀ (L : CheckerboardLink) (a p : ℕ),
      IsValidCheckerboardLink L →
      1 ≤ L.crossings.length →
      a ∈ Set.Icc 1 (2 * L.crossings.length) →
      p < 4 * L.crossings.length →
      (((diagramAllArcsFlat L.crossings).getD p 0 == a) && refPortIn L.crossings p) =
        decide (p = entryPortOfArc L.crossings a) := by
    intro L a p hValL hn ha hp
    have ⟨_, hPort, hUniq, hEnt⟩ := hPortSpec L hValL hn
    obtain ⟨hpEnt_lt, hpEnt_arc, hpEnt_in⟩ := hEnt a ha
    by_cases hpeq : p = entryPortOfArc L.crossings a
    · subst hpeq
      rw [hpEnt_arc, hpEnt_in]
      simp
    · simp only [decide_eq_false hpeq, Bool.eq_false_iff, ne_eq, Bool.and_eq_true, beq_iff_eq,
        not_and]
      intro harc hin
      have hsig : p = sigmaArcFlat L.crossings (entryPortOfArc L.crossings a) :=
        (hUniq _ p hpEnt_lt hp hpeq).mp (harc.trans hpEnt_arc.symm)
      have href := (hPort _ hpEnt_lt).2.2.2.2.1
      rw [← hsig, hpEnt_in, hin] at href
      simp at href

  have replaceArc_valid : ∀ (L : CheckerboardLink) (aOld aNew p : ℕ),
      IsValidCheckerboardLink L →
      1 ≤ L.crossings.length →
      aOld ∈ Set.Icc 1 (2 * L.crossings.length) →
      p < 4 * L.crossings.length →
      (diagramAllArcsFlat (replaceArcAtEntry L.crossings aOld aNew)).getD p 0 =
        if p = entryPortOfArc L.crossings aOld then aNew
        else (diagramAllArcsFlat L.crossings).getD p 0 := by
    intro L aOld aNew p hValL hn ha hp
    rw [replaceArc_getD L.crossings aOld aNew p hp,
      entryPort_unique_cond L aOld p hValL hn ha hp]
    by_cases h : p = entryPortOfArc L.crossings aOld <;> simp [h]

  have relabel_sign : ∀ (π : ℕ → ℕ) (D : PlanarDiagram) (r : ℕ),
      r < D.length →
      crossingIsPos ((relabelCrossingArcs π D).getD r (0, 0, 0, 0, true)) =
        crossingIsPos (D.getD r (0, 0, 0, 0, true)) := by
    intro π D r hr
    have hr' : r < (relabelCrossingArcs π D).length := by simp [relabelCrossingArcs, hr]
    rw [List.getD_eq_getElem _ _ hr', List.getD_eq_getElem _ _ hr]
    simp [relabelCrossingArcs, crossingIsPos]

  have relabel_getD : ∀ (π : ℕ → ℕ) (D : PlanarDiagram) (p : ℕ),
      p < 4 * D.length →
      (diagramAllArcsFlat (relabelCrossingArcs π D)).getD p 0 =
        π ((diagramAllArcsFlat D).getD p 0) := by
    intro π D p hp
    have hp' : p < 4 * (relabelCrossingArcs π D).length := by simp [relabelCrossingArcs, hp]
    have hr : p / 4 < D.length := by omega
    have hr' : p / 4 < (relabelCrossingArcs π D).length := by simp [relabelCrossingArcs, hr]
    rw [arcs_getD _ p hp', arcs_getD D p hp]
    rw [List.getD_eq_getElem _ _ hr', List.getD_eq_getElem _ _ hr]
    simp only [relabelCrossingArcs, List.getElem_map]
    rcases (show p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 by omega) with h | h | h | h <;>
      simp [h]

  have swap_bijOn : ∀ (m a b : ℕ),
      a ∈ Set.Icc 1 m → b ∈ Set.Icc 1 m →
      Set.BijOn (Equiv.swap a b) (Set.Icc 1 m) (Set.Icc 1 m) := by
    intro m a b ha hb
    refine ⟨?_, (Equiv.swap a b).injective.injOn, ?_⟩
    · intro x hx
      by_cases hxa : x = a
      · subst hxa; rw [Equiv.swap_apply_left]; exact hb
      · by_cases hxb : x = b
        · subst hxb; rw [Equiv.swap_apply_right]; exact ha
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]; exact hx
    · intro y hy
      refine ⟨Equiv.swap a b y, ?_, ?_⟩
      · by_cases hya : y = a
        · subst hya; rw [Equiv.swap_apply_left]; exact hb
        · by_cases hyb : y = b
          · subst hyb; rw [Equiv.swap_apply_right]; exact ha
          · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]; exact hy
      · by_cases hya : y = a
        · subst hya; simp
        · by_cases hyb : y = b
          · subst hyb; simp
          · rw [Equiv.swap_apply_of_ne_of_ne hya hyb, Equiv.swap_apply_of_ne_of_ne hya hyb]

  
  have insertSorted_perm : ∀ (x : ℕ) (xs : List ℕ),
      (insertSortedNat x xs).Perm (x :: xs) := by
    intro x xs
    induction xs with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        unfold insertSortedNat
        split_ifs
        · exact List.Perm.refl _
        · exact (ih.cons y).trans (List.Perm.swap x y ys)

  have sortNat_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl _
    | cons x xs ih =>
        unfold sortNatList
        exact (insertSorted_perm x (sortNatList xs)).trans (ih.cons x)

  have insertSorted_pw : ∀ (x : ℕ) (xs : List ℕ),
      xs.Pairwise (· ≤ ·) → (insertSortedNat x xs).Pairwise (· ≤ ·) := by
    intro x xs hpw
    induction xs with
    | nil => simp [insertSortedNat]
    | cons y ys ih =>
        rw [List.pairwise_cons] at hpw
        unfold insertSortedNat
        split_ifs with hxy
        · have hle : x ≤ y := Nat.le_of_ble_eq_true hxy
          rw [List.pairwise_cons]
          refine ⟨?_, List.pairwise_cons.mpr hpw⟩
          intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hmem
          · exact hle
          · exact le_trans hle (hpw.1 z hmem)
        · have hyx : y ≤ x := by
            rw [Nat.ble_eq] at hxy
            omega
          rw [List.pairwise_cons]
          refine ⟨?_, ih hpw.2⟩
          intro z hz
          have hz' : z ∈ x :: ys := (insertSorted_perm x ys).subset hz
          simp only [List.mem_cons] at hz'
          rcases hz' with rfl | hmem
          · exact hyx
          · exact hpw.1 z hmem

  have sortNat_pw : ∀ xs : List ℕ, (sortNatList xs).Pairwise (· ≤ ·) := by
    intro xs
    induction xs with
    | nil => simp [sortNatList]
    | cons x xs ih => exact insertSorted_pw x (sortNatList xs) ih

  have sortNat_eq_of_perm : ∀ {xs ys : List ℕ},
      xs.Perm ys → sortNatList xs = sortNatList ys := by
    intro xs ys hp
    have hp' : (sortNatList xs).Perm (sortNatList ys) :=
      (sortNat_perm xs).trans (hp.trans (sortNat_perm ys).symm)
    exact List.Perm.eq_of_pairwise
      (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2)
      (sortNat_pw xs) (sortNat_pw ys) hp'

  have rhs_count_le_two : ∀ (k a : ℕ),
      List.count a ((List.range k).flatMap (fun i => [i + 1, i + 1])) ≤ 2 := by
    intro k a
    induction k with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
        by_cases ha : a = m + 1
        · subst ha
          have hzero : List.count (m + 1) ((List.range m).flatMap (fun i => [i + 1, i + 1])) = 0 := by
            rw [List.count_eq_zero]
            intro hx
            rw [List.mem_flatMap] at hx
            rcases hx with ⟨i, hi, hmem⟩
            rw [List.mem_range] at hi
            simp at hmem
            omega
          rw [hzero]
          simp
        · have hzero : List.count a [m + 1, m + 1] = 0 := by
            rw [List.count_eq_zero]
            simp [ha]
          rw [hzero]
          omega

  have perm_point_upd : ∀ (xs ys : List ℕ) (idx aOld aNew : ℕ),
      ys.length = xs.length →
      idx < xs.length →
      xs.getD idx 0 = aOld →
      ys.getD idx 0 = aNew →
      (∀ p < xs.length, p ≠ idx → ys.getD p 0 = xs.getD p 0) →
      (aOld :: ys).Perm (aNew :: xs) := by
    intro xs
    induction xs with
    | nil => intro _ idx _ _ _ hidx; simp at hidx
    | cons x xs' ih =>
        intro ys idx aOld aNew hlen hidx hx hy hother
        cases ys with
        | nil => simp at hlen
        | cons y ys' =>
            have hlen' : ys'.length = xs'.length := by simp at hlen; omega
            cases idx with
            | zero =>
                have hx0 : x = aOld := hx
                have hy0 : y = aNew := hy
                have heq : ys' = xs' := by
                  apply List.ext_getElem hlen'
                  intro k hk1 hk2
                  have h1 := hother (k + 1) (by simp [hk2]) (by omega)
                  rw [← List.getD_eq_getElem ys' 0 hk1, ← List.getD_eq_getElem xs' 0 hk2]
                  exact h1
                rw [hx0, hy0, heq]
                exact List.Perm.swap aNew aOld xs'
            | succ k =>
                have hyx : y = x := hother 0 (by simp) (by omega)
                rw [hyx]
                have hperm' : (aOld :: ys').Perm (aNew :: xs') :=
                  ih ys' k aOld aNew hlen' (by simp at hidx; omega) hx hy
                    (fun p hp hne => hother (p + 1) (by simp [hp]) (by omega))
                exact (List.Perm.swap x aOld ys').trans
                  ((hperm'.cons x).trans (List.Perm.swap aNew x xs'))

  have validate_candidate_sync : ∀ (K W B : CheckerboardLink) (m : ℕ),
      1 ≤ m →
      IsValidCheckerboardLink W → W.crossings.length = m →
      IsValidCheckerboardLink B → B.crossings.length = m →
      K.crossings.length = m →
      (diagramAllArcsFlat K.crossings).Perm (diagramAllArcsFlat W.crossings) →
      (∀ r < m,
        crossingIsPos (K.crossings.getD r (0, 0, 0, 0, true)) =
          crossingIsPos (B.crossings.getD r (0, 0, 0, 0, true))) →
      (∀ p < 4 * m,
        (diagramAllArcsFlat K.crossings).getD (sigmaArcFlat B.crossings p) 0 =
          (diagramAllArcsFlat K.crossings).getD p 0) →
      K.numFree = B.numFree →
      K.numSecondComps = B.numSecondComps →
      K.cornerColor = B.cornerColor →
      K.portSurfComp = B.portSurfComp →
      K.freeRightColor = B.freeRightColor →
      K.freeSurfComp = B.freeSurfComp →
      IsValidCheckerboardLink K ∧ DiagramPermEquiv B K := by
    intro K W B m hm hValW hW_len hValB hB_len hK_len hPermArcs hSign hArcMatch
      hNF hNSC hCC hPSC hFRC hFSC
    have hWF_W : IsWellFormedDiagram W.crossings := by
      rcases hValW.1 with ⟨h0, _⟩ | ⟨hWF, _⟩
      · omega
      · exact hWF
    have hWF_K : IsWellFormedDiagram K.crossings := by
      unfold IsWellFormedDiagram isWellFormedDiagramBool at hWF_W ⊢
      dsimp only at hWF_W ⊢
      rw [hK_len]
      rw [hW_len] at hWF_W
      rw [sortNat_eq_of_perm hPermArcs]
      exact hWF_W
    have hSort_eq : sortNatList (diagramAllArcsFlat K.crossings) =
        (List.range (2 * m)).flatMap (fun k => [k + 1, k + 1]) := by
      have h := hWF_K
      unfold IsWellFormedDiagram isWellFormedDiagramBool at h
      dsimp only at h
      rw [hK_len, Bool.and_eq_true, beq_iff_eq] at h
      exact h.2
    have hCountK : ∀ a : ℕ, List.count a (diagramAllArcsFlat K.crossings) ≤ 2 := by
      intro a
      have hc : List.count a (diagramAllArcsFlat K.crossings) =
          List.count a (sortNatList (diagramAllArcsFlat K.crossings)) :=
        (sortNat_perm (diagramAllArcsFlat K.crossings)).symm.count_eq a
      rw [hc, hSort_eq]
      exact rhs_count_le_two (2 * m) a
    have hMapArcs : (List.range (4 * m)).map (fun u => (diagramAllArcsFlat K.crossings).getD u 0) =
        diagramAllArcsFlat K.crossings := by
      apply List.ext_getElem
      · simp [arcs_len, hK_len]
      · intro idx h1 h2
        simp [← List.getD_eq_getElem (diagramAllArcsFlat K.crossings) 0 h2]
    have hPortB := (hPortSpec B hValB (by omega)).2.1
    have hSigEq : ∀ p < 4 * m, sigmaArcFlat K.crossings p = sigmaArcFlat B.crossings p := by
      intro p hp
      let arcsK := diagramAllArcsFlat K.crossings
      let q := sigmaArcFlat B.crossings p
      have hB_p := hPortB p (by simpa [hB_len] using hp)
      have hq_lt : q < 4 * m := by simpa [q, hB_len] using hB_p.2.1
      have hq_ne : q ≠ p := hB_p.2.2.1
      have hq_arc : arcsK.getD q 0 = arcsK.getD p 0 := hArcMatch p hp
      let pred : ℕ → Bool := fun u => (u != p) && (arcsK.getD u 0 == arcsK.getD p 0)
      have hpred_q : pred q = true := by
        dsimp [pred]
        rw [hq_arc]
        simp [hq_ne]
      have hSigK_eq : sigmaArcFlat K.crossings p =
          match (List.range (4 * m)).find? pred with
          | some u => u
          | none => p := by
        unfold sigmaArcFlat
        rw [hK_len]; rfl
      rw [hSigK_eq]
      cases hfind : (List.range (4 * m)).find? pred with
      | none =>
          have hfalse := (List.find?_eq_none.mp hfind) q (List.mem_range.mpr hq_lt)
          simp [hpred_q] at hfalse
      | some q' =>
          dsimp only
          have hq'_mem : q' ∈ List.range (4 * m) := List.mem_of_find?_eq_some hfind
          rw [List.mem_range] at hq'_mem
          have hq'_pred : pred q' = true := List.find?_some hfind
          simp only [pred, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hq'_pred
          by_contra hne
          have hpq : p ≠ q := hq_ne.symm
          have hpq' : p ≠ q' := fun h => hq'_pred.1 h.symm
          have hqq' : q ≠ q' := fun h => hne h.symm
          have hnodup3 : ([p, q, q'] : List ℕ).Nodup := by
            simp [hpq, hpq', hqq']
          have hsub3 : ∀ x ∈ ([p, q, q'] : List ℕ), x ∈ List.range (4 * m) := by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> exact List.mem_range.mpr ‹_›
          obtain ⟨subL, hpermL, hsubL⟩ := hnodup3.subperm hsub3
          let fn := fun u : ℕ => arcsK.getD u 0
          let lbl := arcsK.getD p 0
          have hc1 : List.count lbl ([p, q, q'].map fn) = 3 := by
            change List.count (arcsK.getD p 0) [arcsK.getD p 0, arcsK.getD q 0, arcsK.getD q' 0] = 3
            rw [hq_arc, hq'_pred.2]
            simp
          have hc2 : List.count lbl ([p, q, q'].map fn) = List.count lbl (subL.map fn) :=
            (hpermL.symm.map fn).count_eq lbl
          have hc3 : List.count lbl (subL.map fn) ≤
              List.count lbl ((List.range (4 * m)).map fn) :=
            (hsubL.map fn).count_le lbl
          rw [hMapArcs] at hc3
          have hc4 := hCountK lbl
          omega
    have hRefEq : ∀ p : ℕ, refPortIn K.crossings p = refPortIn B.crossings p :=
      refPortIn_congr_all K.crossings B.crossings (hK_len.trans hB_len.symm)
        (fun r hr => hSign r (hK_len ▸ hr))
    have hValK : IsValidCheckerboardLink K := by
      rcases hValB with ⟨hB0, hB_cc, hB_frc, hB_psc, hB_fsc, hB_cb1, hB_cb2,
        hB_psc_sig, hB_psc_opp, hB_psc_le, hB_fsc_le, hB_surj⟩
      have hB_opp_in : ∀ p < 4 * m,
          refPortIn B.crossings (sigmaArcFlat B.crossings p) = !refPortIn B.crossings p := by
        rcases hB0 with ⟨h0, _⟩ | ⟨_, hopp⟩
        · omega
        · intro p hp; exact hopp p (hB_len.symm ▸ hp)
      refine ⟨Or.inr ⟨hWF_K, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        have hp' : p < 4 * m := hK_len ▸ hp
        rw [hSigEq p hp', hRefEq, hRefEq]
        exact hB_opp_in p hp'
      · rw [hCC, hK_len, ← hB_len]; exact hB_cc
      · rw [hFRC, hNF]; exact hB_frc
      · rw [hPSC, hK_len, ← hB_len]; exact hB_psc
      · rw [hFSC, hNF]; exact hB_fsc
      · intro r hr j hj
        rw [hCC]
        exact hB_cb1 r (by omega) j hj
      · intro r hr j hj
        have hp' : 4 * r + j < 4 * m := by omega
        rw [hCC, hSigEq (4 * r + j) hp']
        exact hB_cb2 r (by omega) j hj
      · intro p hp
        have hp' : p < 4 * m := hK_len ▸ hp
        rw [hPSC, hSigEq p hp']
        exact hB_psc_sig p (by omega)
      · intro r hr j hj
        rw [hPSC]
        exact hB_psc_opp r (by omega) j hj
      · rw [hPSC, hNSC]; exact hB_psc_le
      · rw [hFSC, hNSC]; exact hB_fsc_le
      · rw [hPSC, hFSC, hNSC]; exact hB_surj
    have hPermBK : DiagramPermEquiv B K :=
      hSigmaPerm B K hValB hValK (by omega) (hK_len.trans hB_len.symm) hNF hNSC
        (fun r hr => hSign r (hB_len ▸ hr))
        (fun p hp => hSigEq p (by omega))
        hCC hPSC hFRC hFSC
    exact ⟨hValK, hPermBK⟩

  
  
  
  have free_curl_step : ∀ (M : CheckerboardLink) (cOut : Bool),
      IsValidCheckerboardLink M → 1 ≤ M.numFree →
      let n := M.crossings.length
      let M' := applyFreeCurl M cOut
      IsValidCheckerboardLink M' ∧
      CurlStabilizes M M' ∧
      (∀ r < n,
        crossingIsPos (M'.crossings.getD r (0, 0, 0, 0, true)) =
          crossingIsPos (M.crossings.getD r (0, 0, 0, 0, true))) ∧
      (∀ p < 4 * n, sigmaArcFlat M'.crossings p = sigmaArcFlat M.crossings p) ∧
      sigmaArcFlat M'.crossings (4 * n) = 4 * n + 1 ∧
      sigmaArcFlat M'.crossings (4 * n + 1) = 4 * n ∧
      sigmaArcFlat M'.crossings (4 * n + 2) = 4 * n + 3 ∧
      sigmaArcFlat M'.crossings (4 * n + 3) = 4 * n + 2 ∧
      refPortIn M'.crossings (4 * n + 2) = false := by
    intro M cOut hValM hFree
    let n := M.crossings.length
    let M' := applyFreeCurl M cOut
    have hValM' : IsValidCheckerboardLink M' := hFreeVal M cOut hValM hFree
    have hStab : CurlStabilizes M M' :=
      Relation.ReflTransGen.single ⟨hValM, hValM', Or.inr (Or.inl ⟨hFree, cOut, rfl⟩)⟩
    have hM'_len : M'.crossings.length = n + 1 := by simp [M', applyFreeCurl, n]
    have hUniq' := (hPortSpec M' hValM' (by omega)).2.2.1
    have hArcsM' : diagramAllArcsFlat M'.crossings =
        diagramAllArcsFlat M.crossings ++ [2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 2] := by
      dsimp [M', applyFreeCurl, n]
      rw [arcs_append]
      rfl
    have hLenArcsM : (diagramAllArcsFlat M.crossings).length = 4 * n := arcs_len M.crossings
    have hTail : ∀ j < 4,
        (diagramAllArcsFlat M'.crossings).getD (4 * n + j) 0 =
          ([2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 2] : List ℕ).getD j 0 := by
      intro j hj
      rw [hArcsM', getD_append_right _ _ 0 (4 * n + j) (by omega)]
      simp [hLenArcsM]
    have hTail0 : (diagramAllArcsFlat M'.crossings).getD (4 * n) 0 = 2 * n + 1 := by
      simpa using hTail 0 (by omega)
    refine ⟨hValM', hStab, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      dsimp [M', applyFreeCurl]
      rw [getD_append_left _ _ _ r hr]
    · intro p hp
      have hn1 : 1 ≤ n := by omega
      have hPortM := (hPortSpec M hValM hn1).2.1 p hp
      let q := sigmaArcFlat M.crossings p
      have hq_lt : q < 4 * n := hPortM.2.1
      have hq_ne : q ≠ p := hPortM.2.2.1
      have hq_arc : (diagramAllArcsFlat M.crossings).getD q 0 =
          (diagramAllArcsFlat M.crossings).getD p 0 := hPortM.2.2.2.2.2.1
      have hp_M' : p < 4 * M'.crossings.length := by omega
      have hq_M' : q < 4 * M'.crossings.length := by omega
      symm
      apply (hUniq' p q hp_M' hq_M' hq_ne).mp
      rw [hArcsM', getD_append_left _ _ 0 q (by omega), getD_append_left _ _ 0 p (by omega)]
      exact hq_arc
    · symm; apply (hUniq' (4 * n) (4 * n + 1) (by omega) (by omega) (by omega)).mp
      rw [hTail0, hTail 1 (by omega)]; rfl
    · symm; apply (hUniq' (4 * n + 1) (4 * n) (by omega) (by omega) (by omega)).mp
      rw [hTail0, hTail 1 (by omega)]; rfl
    · symm; apply (hUniq' (4 * n + 2) (4 * n + 3) (by omega) (by omega) (by omega)).mp
      rw [hTail 2 (by omega), hTail 3 (by omega)]; rfl
    · symm; apply (hUniq' (4 * n + 3) (4 * n + 2) (by omega) (by omega) (by omega)).mp
      rw [hTail 3 (by omega), hTail 2 (by omega)]; rfl
    · unfold refPortIn
      dsimp only
      rw [show (4 * n + 2) % 4 = 2 by omega]
      rfl

  have active_curl_step : ∀ (M : CheckerboardLink) (pOut : ℕ),
      IsValidCheckerboardLink M → 1 ≤ M.crossings.length →
      pOut < 4 * M.crossings.length → refPortIn M.crossings pOut = false →
      let n := M.crossings.length
      let pIn := sigmaArcFlat M.crossings pOut
      let cR := M.cornerColor.getD pIn false
      let α := M.portSurfComp.getD pIn 0
      ∃ M' : CheckerboardLink,
        IsValidCheckerboardLink M' ∧
        CurlStabilizes M M' ∧
        M'.crossings.length = n + 1 ∧
        M'.numFree = M.numFree ∧
        M'.numSecondComps = M.numSecondComps ∧
        M'.freeRightColor = M.freeRightColor ∧
        M'.freeSurfComp = M.freeSurfComp ∧
        (∀ r < n,
          crossingIsPos (M'.crossings.getD r (0, 0, 0, 0, true)) =
            crossingIsPos (M.crossings.getD r (0, 0, 0, 0, true))) ∧
        crossingIsPos (M'.crossings.getD n (0, 0, 0, 0, true)) = true ∧
        M'.cornerColor = M.cornerColor ++ [!cR, cR, !cR, cR] ∧
        M'.portSurfComp = M.portSurfComp ++ [α, α, α, α] ∧
        refPortIn M'.crossings pOut = false ∧
        refPortIn M'.crossings (4 * n + 2) = false ∧
        (∀ p < 4 * n, p ≠ pOut → p ≠ pIn →
          sigmaArcFlat M'.crossings p = sigmaArcFlat M.crossings p) ∧
        sigmaArcFlat M'.crossings pOut = 4 * n + 3 ∧
        sigmaArcFlat M'.crossings (4 * n + 3) = pOut ∧
        sigmaArcFlat M'.crossings (4 * n) = 4 * n + 1 ∧
        sigmaArcFlat M'.crossings (4 * n + 1) = 4 * n ∧
        sigmaArcFlat M'.crossings (4 * n + 2) = pIn ∧
        sigmaArcFlat M'.crossings pIn = 4 * n + 2 := by
    intro M pOut hValM hn hpOut hrefOut
    let n := M.crossings.length
    let pIn := sigmaArcFlat M.crossings pOut
    have hPortM := (hPortSpec M hValM hn).2.1
    have hpOut_spec := hPortM pOut hpOut
    let a₀ := (diagramAllArcsFlat M.crossings).getD pOut 0
    have ha₀_mem : a₀ ∈ Set.Icc 1 (2 * n) := hpOut_spec.1
    have hpIn_lt : pIn < 4 * n := hpOut_spec.2.1
    have hpIn_ne : pIn ≠ pOut := hpOut_spec.2.2.1
    have hpIn_inv : sigmaArcFlat M.crossings pIn = pOut := hpOut_spec.2.2.2.1
    have hpIn_in : refPortIn M.crossings pIn = true := by
      have h := hpOut_spec.2.2.2.2.1
      simpa [pIn, hrefOut] using h
    have hpIn_arc : (diagramAllArcsFlat M.crossings).getD pIn 0 = a₀ := hpOut_spec.2.2.2.2.2.1
    let π : ℕ → ℕ := Equiv.swap a₀ (2 * n)
    have hBij : Set.BijOn π (Set.Icc 1 (2 * n)) (Set.Icc 1 (2 * n)) :=
      swap_bijOn (2 * n) a₀ (2 * n) ha₀_mem ⟨by omega, le_rfl⟩
    let M_rel : CheckerboardLink := { M with crossings := relabelCrossingArcs π M.crossings }
    obtain ⟨hPerm_rel, hSig_rel⟩ := hRelabSpec M π hValM hn hBij
    have hVal_rel : IsValidCheckerboardLink M_rel := hPermVal M M_rel hValM hPerm_rel
    have hRel_len : M_rel.crossings.length = n := by simp [M_rel, relabelCrossingArcs, n]
    have hRel_ref : ∀ p : ℕ, refPortIn M_rel.crossings p = refPortIn M.crossings p :=
      refPortIn_congr_all _ _ hRel_len (fun r hr => relabel_sign π M.crossings r (by simpa [hRel_len] using hr))
    have hEnt_rel : entryPortOfArc M_rel.crossings (2 * n) = pIn := by
      have hcond := entryPort_unique_cond M_rel (2 * n) pIn hVal_rel (by omega)
        (by rw [hRel_len]; exact ⟨by omega, le_rfl⟩) (by omega)
      have hpIn_rel_arc : (diagramAllArcsFlat M_rel.crossings).getD pIn 0 = 2 * n := by
        rw [relabel_getD π M.crossings pIn hpIn_lt, hpIn_arc]
        exact Equiv.swap_apply_left a₀ (2 * n)
      have hpIn_rel_in : refPortIn M_rel.crossings pIn = true := by
        rw [hRel_ref pIn, hpIn_in]
      rw [hpIn_rel_arc, hpIn_rel_in] at hcond
      simp at hcond
      exact hcond.symm
    let M' := applyR1Add M_rel R1Variant.posRight
    have hValM' : IsValidCheckerboardLink M' := hR1Val M_rel hVal_rel (by omega)
    have hStab : CurlStabilizes M M' :=
      Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨hValM, hVal_rel, Or.inl hPerm_rel⟩)
        (Relation.ReflTransGen.single ⟨hVal_rel, hValM', Or.inr (Or.inr ⟨by omega, rfl⟩)⟩)
    have hM'_cr : M'.crossings =
        replaceArcAtEntry M_rel.crossings (2 * n) (2 * n + 2) ++
          [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)] := by
      simp [M', applyR1Add, hRel_len]
    have hM'_len : M'.crossings.length = n + 1 := by
      rw [hM'_cr, List.length_append, replaceArc_len, hRel_len]; simp
    have hUniq' := (hPortSpec M' hValM' (by omega)).2.2.1
    have hArcsM'_lt : ∀ p < 4 * n,
        (diagramAllArcsFlat M'.crossings).getD p 0 =
          if p = pIn then 2 * n + 2 else π ((diagramAllArcsFlat M.crossings).getD p 0) := by
      intro p hp
      rw [hM'_cr, arcs_append, getD_append_left _ _ 0 p (by rw [arcs_len, replaceArc_len, hRel_len]; exact hp)]
      have hv := replaceArc_valid M_rel (2 * n) (2 * n + 2) p hVal_rel (by omega)
        (by rw [hRel_len]; exact ⟨by omega, le_rfl⟩) (by omega)
      rw [hEnt_rel, relabel_getD π M.crossings p hp] at hv
      exact hv
    have hArcsM'_tail : ∀ j < 4,
        (diagramAllArcsFlat M'.crossings).getD (4 * n + j) 0 =
          ([2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n] : List ℕ).getD j 0 := by
      intro j hj
      rw [hM'_cr, arcs_append]
      have hlen_base : (diagramAllArcsFlat (replaceArcAtEntry M_rel.crossings (2 * n) (2 * n + 2))).length = 4 * n := by
        rw [arcs_len, replaceArc_len, hRel_len]
      rw [getD_append_right _ _ 0 (4 * n + j) (by rw [hlen_base]; omega), hlen_base]
      simp [diagramAllArcsFlat]
    have hArcsM'_tail0 : (diagramAllArcsFlat M'.crossings).getD (4 * n) 0 = 2 * n + 1 := by
      simpa using hArcsM'_tail 0 (by omega)
    refine ⟨M', hValM', hStab, hM'_len, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      rw [hM'_cr, getD_append_left _ _ _ r (by rw [replaceArc_len, hRel_len]; exact hr),
        replaceArc_sign _ _ _ r (by omega), relabel_sign _ _ r hr]
    · rw [hM'_cr, getD_append_right _ _ _ n (by rw [replaceArc_len, hRel_len])]
      simp [replaceArc_len, hRel_len, crossingIsPos]
    · dsimp [M', applyR1Add, M_rel, pIn]
      rw [hRel_len, hEnt_rel]
    · dsimp [M', applyR1Add, M_rel, pIn]
      rw [hRel_len, hEnt_rel]
    · rw [hM'_cr, refPortIn_append_left _ _ pOut (by rw [replaceArc_len, hRel_len]; exact hpOut),
        replaceArc_refPortIn, hRel_ref, hrefOut]
    · unfold refPortIn
      dsimp only
      rw [show (4 * n + 2) % 4 = 2 by omega]
      rfl
    · intro p hp hne_out hne_in
      let q := sigmaArcFlat M.crossings p
      have hp_spec := hPortM p hp
      have hq_lt : q < 4 * n := hp_spec.2.1
      have hq_ne : q ≠ p := hp_spec.2.2.1
      have hq_ne_in : q ≠ pIn := by
        intro heq
        apply hne_out
        have h1 : sigmaArcFlat M.crossings q = p := hp_spec.2.2.2.1
        rw [heq, hpIn_inv] at h1
        exact h1.symm
      symm
      apply (hUniq' p q (by omega) (by omega) hq_ne).mp
      rw [hArcsM'_lt q hq_lt, hArcsM'_lt p hp, if_neg hq_ne_in, if_neg hne_in,
        hp_spec.2.2.2.2.2.1]
    · symm; apply (hUniq' pOut (4 * n + 3) (by omega) (by omega) (by omega)).mp
      rw [hArcsM'_tail 3 (by omega), hArcsM'_lt pOut hpOut, if_neg (Ne.symm hpIn_ne)]
      simp [a₀, π]
    · symm; apply (hUniq' (4 * n + 3) pOut (by omega) (by omega) (by omega)).mp
      rw [hArcsM'_tail 3 (by omega), hArcsM'_lt pOut hpOut, if_neg (Ne.symm hpIn_ne)]
      simp [a₀, π]
    · symm; apply (hUniq' (4 * n) (4 * n + 1) (by omega) (by omega) (by omega)).mp
      rw [hArcsM'_tail0, hArcsM'_tail 1 (by omega)]; rfl
    · symm; apply (hUniq' (4 * n + 1) (4 * n) (by omega) (by omega) (by omega)).mp
      rw [hArcsM'_tail0, hArcsM'_tail 1 (by omega)]; rfl
    · symm; apply (hUniq' (4 * n + 2) pIn (by omega) (by omega) (by omega)).mp
      rw [hArcsM'_tail 2 (by omega), hArcsM'_lt pIn hpIn_lt, if_pos rfl]; rfl
    · symm; apply (hUniq' pIn (4 * n + 2) (by omega) (by omega) (by omega)).mp
      rw [hArcsM'_tail 2 (by omega), hArcsM'_lt pIn hpIn_lt, if_pos rfl]; rfl

  have bigon_tail_shift : ∀ (M_b : CheckerboardLink) (n p_split : ℕ),
      IsValidCheckerboardLink M_b →
      M_b.crossings.length = n + 2 →
      4 * n ≤ p_split → p_split < 4 * (n + 2) →
      refPortIn M_b.crossings p_split = false →
      4 * n ≤ sigmaArcFlat M_b.crossings p_split →
      sigmaArcFlat M_b.crossings p_split < 4 * (n + 2) →
      let p_tgt := sigmaArcFlat M_b.crossings p_split
      let c_tgt := M_b.cornerColor.getD p_tgt false
      let α_tgt := M_b.portSurfComp.getD p_tgt 0
      let sh := fun p : ℕ => if p < 4 * n then p else p + 4
      ∃ M_b' : CheckerboardLink,
        IsValidCheckerboardLink M_b' ∧
        CurlStabilizes M_b M_b' ∧
        M_b'.crossings.length = (n + 1) + 2 ∧
        M_b'.numFree = M_b.numFree ∧
        M_b'.numSecondComps = M_b.numSecondComps ∧
        M_b'.freeRightColor = M_b.freeRightColor ∧
        M_b'.freeSurfComp = M_b.freeSurfComp ∧
        (∀ r < n,
          crossingIsPos (M_b'.crossings.getD r (0, 0, 0, 0, true)) =
            crossingIsPos (M_b.crossings.getD r (0, 0, 0, 0, true))) ∧
        crossingIsPos (M_b'.crossings.getD n (0, 0, 0, 0, true)) = true ∧
        crossingIsPos (M_b'.crossings.getD (n + 1) (0, 0, 0, 0, true)) =
          crossingIsPos (M_b.crossings.getD n (0, 0, 0, 0, true)) ∧
        crossingIsPos (M_b'.crossings.getD (n + 2) (0, 0, 0, 0, true)) =
          crossingIsPos (M_b.crossings.getD (n + 1) (0, 0, 0, 0, true)) ∧
        M_b'.cornerColor.take (4 * (n + 1)) =
          M_b.cornerColor.take (4 * n) ++ [!c_tgt, c_tgt, !c_tgt, c_tgt] ∧
        M_b'.portSurfComp.take (4 * (n + 1)) =
          M_b.portSurfComp.take (4 * n) ++ [α_tgt, α_tgt, α_tgt, α_tgt] ∧
        (∀ q, 4 * n ≤ q → q < 4 * (n + 2) →
          M_b'.cornerColor.getD (q + 4) false = M_b.cornerColor.getD q false ∧
          M_b'.portSurfComp.getD (q + 4) 0 = M_b.portSurfComp.getD q 0) ∧
        sigmaArcFlat M_b'.crossings (4 * n) = 4 * n + 1 ∧
        sigmaArcFlat M_b'.crossings (4 * n + 1) = 4 * n ∧
        sigmaArcFlat M_b'.crossings (4 * n + 2) = p_tgt + 4 ∧
        sigmaArcFlat M_b'.crossings (p_tgt + 4) = 4 * n + 2 ∧
        sigmaArcFlat M_b'.crossings (4 * n + 3) = p_split + 4 ∧
        sigmaArcFlat M_b'.crossings (p_split + 4) = 4 * n + 3 ∧
        (∀ p < 4 * (n + 2), p ≠ p_split → p ≠ p_tgt →
          sigmaArcFlat M_b'.crossings (sh p) = sh (sigmaArcFlat M_b.crossings p)) := by
    intro M_b n p_split hVal_b hMb_len hp_lo hp_hi hp_out htgt_lo htgt_hi
    let p_tgt := sigmaArcFlat M_b.crossings p_split
    let c_tgt := M_b.cornerColor.getD p_tgt false
    let α_tgt := M_b.portSurfComp.getD p_tgt 0
    let sh : ℕ → ℕ := fun p => if p < 4 * n then p else p + 4
    obtain ⟨M_mid, hVal_mid, hStab_mid, hMid_len, hMid_nf, hMid_nsc, hMid_frc, hMid_fsc,
      hMid_sign_lt, hMid_sign_end, hMid_cc, hMid_psc, _, _,
      hMid_sig_other, hMid_sig_out1, hMid_sig_out2, hMid_sig_01, hMid_sig_10,
      hMid_sig_2in, hMid_sig_in2⟩ :=
      active_curl_step M_b p_split hVal_b (by omega) (by omega) hp_out
    have hMid_len3 : M_mid.crossings.length = n + 3 := by omega
    let i₀ : Fin M_mid.crossings.length := ⟨n, by omega⟩
    let i₁ : Fin M_mid.crossings.length := ⟨n + 1, by omega⟩
    let i₂ : Fin M_mid.crossings.length := ⟨n + 2, by omega⟩
    have hi01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    have hi02 : i₀ ≠ i₂ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₂] at this; omega
    have hi12 : i₁ ≠ i₂ := by intro h; have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
    let π_sh : Equiv.Perm (Fin M_mid.crossings.length) :=
      (Equiv.swap i₀ i₂).trans (Equiv.swap i₀ i₁)
    have hπ_lt : ∀ (r : Fin M_mid.crossings.length), r.val < n → (π_sh r).val = r.val := by
      intro r hr
      have hne0 : r ≠ i₀ := by intro h; have := congrArg Fin.val h; dsimp [i₀] at this; omega
      have hne1 : r ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp [i₁] at this; omega
      have hne2 : r ≠ i₂ := by intro h; have := congrArg Fin.val h; dsimp [i₂] at this; omega
      dsimp [π_sh]
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne2, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
    have hπ_0 : (π_sh i₀).val = n + 2 := by
      dsimp [π_sh]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi02.symm hi12.symm]
    have hπ_1 : (π_sh i₁).val = n := by
      dsimp [π_sh]
      rw [Equiv.swap_apply_of_ne_of_ne hi01.symm hi12, Equiv.swap_apply_right]
    have hπ_2 : (π_sh i₂).val = n + 1 := by
      dsimp [π_sh]
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
    have hπ_symm_lt : ∀ (r : Fin M_mid.crossings.length), r.val < n → (π_sh.symm r).val = r.val := by
      intro r hr
      have hfix : π_sh r = r := Fin.ext (hπ_lt r hr)
      have h := congrArg π_sh.symm hfix
      rw [π_sh.symm_apply_apply] at h
      exact congrArg Fin.val h.symm
    have hπ_symm_0 : (π_sh.symm i₀).val = n + 1 := by
      have h1 : π_sh i₁ = i₀ := Fin.ext hπ_1
      have h := congrArg π_sh.symm h1
      rw [π_sh.symm_apply_apply] at h
      exact congrArg Fin.val h.symm
    have hπ_symm_1 : (π_sh.symm i₁).val = n + 2 := by
      have h2 : π_sh i₂ = i₁ := Fin.ext hπ_2
      have h := congrArg π_sh.symm h2
      rw [π_sh.symm_apply_apply] at h
      exact congrArg Fin.val h.symm
    have hπ_symm_2 : (π_sh.symm i₂).val = n := by
      have h0 : π_sh i₀ = i₂ := Fin.ext hπ_0
      have h := congrArg π_sh.symm h0
      rw [π_sh.symm_apply_apply] at h
      exact congrArg Fin.val h.symm
    have hπ_inv_sh : ∀ u < 4 * (n + 2), ∀ hu : u / 4 < M_mid.crossings.length,
        4 * (π_sh.symm ⟨u / 4, hu⟩).val + u % 4 = sh u := by
      intro u hu_lt hu
      by_cases h1 : u < 4 * n
      · rw [hπ_symm_lt ⟨u / 4, hu⟩ (by dsimp; omega)]
        dsimp [sh]; rw [if_pos h1]; omega
      · by_cases h2 : u < 4 * (n + 1)
        · have heq : (⟨u / 4, hu⟩ : Fin M_mid.crossings.length) = i₀ := by
            apply Fin.ext; dsimp [i₀]; omega
          rw [heq, hπ_symm_0]
          dsimp [sh]; rw [if_neg h1]; omega
        · have heq : (⟨u / 4, hu⟩ : Fin M_mid.crossings.length) = i₁ := by
            apply Fin.ext; dsimp [i₁]; omega
          rw [heq, hπ_symm_1]
          dsimp [sh]; rw [if_neg h1]; omega
    have hπ_inv_top : ∀ j < 4, ∀ hu : (4 * (n + 2) + j) / 4 < M_mid.crossings.length,
        4 * (π_sh.symm ⟨(4 * (n + 2) + j) / 4, hu⟩).val + (4 * (n + 2) + j) % 4 = 4 * n + j := by
      intro j hj hu
      have heq : (⟨(4 * (n + 2) + j) / 4, hu⟩ : Fin M_mid.crossings.length) = i₂ := by
        apply Fin.ext; dsimp [i₂]; omega
      rw [heq, hπ_symm_2]; omega
    let M_b' := permuteCrossingsLink M_mid π_sh
    obtain ⟨hPerm_sh, hSig_sh⟩ := hPermCrSpec M_mid π_sh hVal_mid
    have hVal_b' : IsValidCheckerboardLink M_b' := hPermVal M_mid M_b' hVal_mid hPerm_sh
    have hStab_b' : CurlStabilizes M_b M_b' :=
      Relation.ReflTransGen.trans hStab_mid
        (Relation.ReflTransGen.single ⟨hVal_mid, hVal_b', Or.inl hPerm_sh⟩)
    have hMb'_len : M_b'.crossings.length = (n + 1) + 2 := by
      simp [M_b', permuteCrossingsLink, hMid_len3]
    have eval_sig_sh : ∀ (r : Fin M_mid.crossings.length) (j : ℕ), j < 4 →
        ∀ v : ℕ, sigmaArcFlat M_mid.crossings (4 * (π_sh r).val + j) = v →
        ∃ hv : v / 4 < M_mid.crossings.length,
          sigmaArcFlat M_b'.crossings (4 * r.val + j) =
            4 * (π_sh.symm ⟨v / 4, hv⟩).val + v % 4 := by
      intro r j hj v heq
      obtain ⟨hq, hseq⟩ := hSig_sh r j hj
      revert hq hseq
      rw [heq]
      intro hq hseq
      exact ⟨hq, hseq⟩
    have hMb_cc_len : M_b.cornerColor.length = 4 * (n + 2) := by
      rw [hVal_b.2.1, hMb_len]
    have hMb_psc_len : M_b.portSurfComp.length = 4 * (n + 2) := by
      rw [hVal_b.2.2.2.1, hMb_len]
    have hCrGet : ∀ r (hr : r < M_mid.crossings.length),
        M_b'.crossings.getD r (0, 0, 0, 0, true) =
          M_mid.crossings.getD (π_sh ⟨r, hr⟩).val (0, 0, 0, 0, true) := by
      intro r hr
      dsimp [M_b', permuteCrossingsLink]
      rw [getD_ofFn _ _ r hr, List.getD_eq_getElem _ _ (π_sh ⟨r, hr⟩).isLt]
    refine ⟨M_b', hVal_b', hStab_b', hMb'_len, hMid_nf, hMid_nsc, hMid_frc, hMid_fsc,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      rw [hCrGet r (by omega), hπ_lt ⟨r, by omega⟩ hr]
      exact hMid_sign_lt r (by omega)
    · rw [hCrGet n (by omega)]
      have heq : (⟨n, _⟩ : Fin M_mid.crossings.length) = i₀ := rfl
      rw [heq, hπ_0, ← hMb_len]
      exact hMid_sign_end
    · rw [hCrGet (n + 1) (by omega)]
      have heq : (⟨n + 1, _⟩ : Fin M_mid.crossings.length) = i₁ := rfl
      rw [heq, hπ_1]
      exact hMid_sign_lt n (by omega)
    · rw [hCrGet (n + 2) (by omega)]
      have heq : (⟨n + 2, _⟩ : Fin M_mid.crossings.length) = i₂ := rfl
      rw [heq, hπ_2]
      exact hMid_sign_lt (n + 1) (by omega)
    · have hlen_lhs : (M_b'.cornerColor.take (4 * (n + 1))).length = 4 * (n + 1) := by
        rw [List.length_take, hVal_b'.2.1, hMb'_len]; omega
      have hlen_rhs : (M_b.cornerColor.take (4 * n) ++ [!c_tgt, c_tgt, !c_tgt, c_tgt]).length =
          4 * (n + 1) := by
        rw [List.length_append, List.length_take, hMb_cc_len]; simp; omega
      apply List.ext_getElem (hlen_lhs.trans hlen_rhs.symm)
      intro p hp1 hp2
      have hp_lt : p < 4 * (n + 1) := by omega
      rw [← List.getD_eq_getElem _ false hp1, ← List.getD_eq_getElem _ false hp2,
        getD_take _ false _ p hp_lt]
      dsimp [M_b', permuteCrossingsLink]
      rw [getD_map_range (4 * M_mid.crossings.length) _ false p (by omega)]
      have hp_div : p / 4 < M_mid.crossings.length := by omega
      rw [dif_pos hp_div, hMid_cc]
      by_cases hp4n : p < 4 * n
      · rw [hπ_lt ⟨p / 4, hp_div⟩ (by dsimp; omega)]
        have hdm : 4 * (p / 4) + p % 4 = p := by omega
        rw [hdm, getD_append_left _ _ false p (by omega),
          getD_append_left _ _ false p (by rw [List.length_take, hMb_cc_len]; omega),
          getD_take _ false (4 * n) p hp4n]
      · have heq : (⟨p / 4, hp_div⟩ : Fin M_mid.crossings.length) = i₀ := by
          apply Fin.ext; dsimp [i₀]; omega
        rw [heq, hπ_0]
        have hlen_take : (M_b.cornerColor.take (4 * n)).length = 4 * n := by
          rw [List.length_take, hMb_cc_len]; omega
        rw [getD_append_right _ _ false _ (by rw [hMb_cc_len]; omega),
          getD_append_right _ _ false p (by rw [hlen_take]; omega)]
        have hsub : 4 * (n + 2) + p % 4 - M_b.cornerColor.length = p - (M_b.cornerColor.take (4 * n)).length := by
          rw [hMb_cc_len, hlen_take]; omega
        rw [hsub]
    · have hlen_lhs : (M_b'.portSurfComp.take (4 * (n + 1))).length = 4 * (n + 1) := by
        rw [List.length_take, hVal_b'.2.2.2.1, hMb'_len]; omega
      have hlen_rhs : (M_b.portSurfComp.take (4 * n) ++ [α_tgt, α_tgt, α_tgt, α_tgt]).length =
          4 * (n + 1) := by
        rw [List.length_append, List.length_take, hMb_psc_len]; simp; omega
      apply List.ext_getElem (hlen_lhs.trans hlen_rhs.symm)
      intro p hp1 hp2
      have hp_lt : p < 4 * (n + 1) := by omega
      rw [← List.getD_eq_getElem _ 0 hp1, ← List.getD_eq_getElem _ 0 hp2,
        getD_take _ 0 _ p hp_lt]
      dsimp [M_b', permuteCrossingsLink]
      rw [getD_map_range (4 * M_mid.crossings.length) _ 0 p (by omega)]
      have hp_div : p / 4 < M_mid.crossings.length := by omega
      rw [dif_pos hp_div, hMid_psc]
      by_cases hp4n : p < 4 * n
      · rw [hπ_lt ⟨p / 4, hp_div⟩ (by dsimp; omega)]
        have hdm : 4 * (p / 4) + p % 4 = p := by omega
        rw [hdm, getD_append_left _ _ 0 p (by omega),
          getD_append_left _ _ 0 p (by rw [List.length_take, hMb_psc_len]; omega),
          getD_take _ 0 (4 * n) p hp4n]
      · have heq : (⟨p / 4, hp_div⟩ : Fin M_mid.crossings.length) = i₀ := by
          apply Fin.ext; dsimp [i₀]; omega
        rw [heq, hπ_0]
        have hlen_take : (M_b.portSurfComp.take (4 * n)).length = 4 * n := by
          rw [List.length_take, hMb_psc_len]; omega
        rw [getD_append_right _ _ 0 _ (by rw [hMb_psc_len]; omega),
          getD_append_right _ _ 0 p (by rw [hlen_take]; omega)]
        have hsub : 4 * (n + 2) + p % 4 - M_b.portSurfComp.length = p - (M_b.portSurfComp.take (4 * n)).length := by
          rw [hMb_psc_len, hlen_take]; omega
        rw [hsub]
    · intro q hq_lo hq_hi
      have hq4_div : (q + 4) / 4 < M_mid.crossings.length := by omega
      have hπ_q : (π_sh ⟨(q + 4) / 4, hq4_div⟩).val = q / 4 := by
        by_cases hq1 : q < 4 * (n + 1)
        · have heq : (⟨(q + 4) / 4, hq4_div⟩ : Fin M_mid.crossings.length) = i₁ := by
            apply Fin.ext; dsimp [i₁]; omega
          rw [heq, hπ_1]; omega
        · have heq : (⟨(q + 4) / 4, hq4_div⟩ : Fin M_mid.crossings.length) = i₂ := by
            apply Fin.ext; dsimp [i₂]; omega
          rw [heq, hπ_2]; omega
      have hidx : 4 * (π_sh ⟨(q + 4) / 4, hq4_div⟩).val + (q + 4) % 4 = q := by
        rw [hπ_q]; omega
      constructor
      · dsimp [M_b', permuteCrossingsLink]
        rw [getD_map_range (4 * M_mid.crossings.length) _ false (q + 4) (by omega),
          dif_pos hq4_div, hidx, hMid_cc, getD_append_left _ _ false q (by omega)]
      · dsimp [M_b', permuteCrossingsLink]
        rw [getD_map_range (4 * M_mid.crossings.length) _ 0 (q + 4) (by omega),
          dif_pos hq4_div, hidx, hMid_psc, getD_append_left _ _ 0 q (by omega)]
    · obtain ⟨hv, hseq⟩ := eval_sig_sh i₀ 0 (by omega) (4 * (n + 2) + 1) (by
        rw [hπ_0, Nat.add_zero, ← hMb_len]; exact hMid_sig_01)
      have h0 : 4 * i₀.val + 0 = 4 * n := by dsimp [i₀]
      rw [← h0, hseq, hπ_inv_top 1 (by omega) hv]
    · obtain ⟨hv, hseq⟩ := eval_sig_sh i₀ 1 (by omega) (4 * (n + 2) + 0) (by
        rw [hπ_0, Nat.add_zero, ← hMb_len]; exact hMid_sig_10)
      have h1 : 4 * i₀.val + 1 = 4 * n + 1 := by dsimp [i₀]
      rw [← h1, hseq, hπ_inv_top 0 (by omega) hv]; omega
    · obtain ⟨hv, hseq⟩ := eval_sig_sh i₀ 2 (by omega) p_tgt (by
        rw [hπ_0, ← hMb_len]; exact hMid_sig_2in)
      have h2 : 4 * i₀.val + 2 = 4 * n + 2 := by dsimp [i₀]
      have hsh_tgt : sh p_tgt = p_tgt + 4 := by dsimp [sh]; rw [if_neg (by omega)]
      rw [← h2, hseq, hπ_inv_sh p_tgt htgt_hi hv, hsh_tgt]
    · have hr_tgt : (p_tgt + 4) / 4 < M_mid.crossings.length := by omega
      let r_t : Fin M_mid.crossings.length := ⟨(p_tgt + 4) / 4, hr_tgt⟩
      have hπ_rt : 4 * (π_sh r_t).val + (p_tgt + 4) % 4 = p_tgt := by
        by_cases h1 : p_tgt < 4 * (n + 1)
        · have heq : r_t = i₁ := by apply Fin.ext; dsimp [r_t, i₁]; omega
          rw [heq, hπ_1]; omega
        · have heq : r_t = i₂ := by apply Fin.ext; dsimp [r_t, i₂]; omega
          rw [heq, hπ_2]; omega
      obtain ⟨hv, hseq⟩ := eval_sig_sh r_t ((p_tgt + 4) % 4) (by omega) (4 * (n + 2) + 2) (by
        rw [hπ_rt, ← hMb_len]; exact hMid_sig_in2)
      have h_lhs : 4 * r_t.val + (p_tgt + 4) % 4 = p_tgt + 4 := by dsimp [r_t]; omega
      rw [← h_lhs, hseq, hπ_inv_top 2 (by omega) hv]
    · obtain ⟨hv, hseq⟩ := eval_sig_sh i₀ 3 (by omega) p_split (by
        rw [hπ_0, ← hMb_len]; exact hMid_sig_out2)
      have h3 : 4 * i₀.val + 3 = 4 * n + 3 := by dsimp [i₀]
      have hsh_sp : sh p_split = p_split + 4 := by dsimp [sh]; rw [if_neg (by omega)]
      rw [← h3, hseq, hπ_inv_sh p_split hp_hi hv, hsh_sp]
    · have hr_sp : (p_split + 4) / 4 < M_mid.crossings.length := by omega
      let r_s : Fin M_mid.crossings.length := ⟨(p_split + 4) / 4, hr_sp⟩
      have hπ_rs : 4 * (π_sh r_s).val + (p_split + 4) % 4 = p_split := by
        by_cases h1 : p_split < 4 * (n + 1)
        · have heq : r_s = i₁ := by apply Fin.ext; dsimp [r_s, i₁]; omega
          rw [heq, hπ_1]; omega
        · have heq : r_s = i₂ := by apply Fin.ext; dsimp [r_s, i₂]; omega
          rw [heq, hπ_2]; omega
      obtain ⟨hv, hseq⟩ := eval_sig_sh r_s ((p_split + 4) % 4) (by omega) (4 * (n + 2) + 3) (by
        rw [hπ_rs, ← hMb_len]; exact hMid_sig_out1)
      have h_lhs : 4 * r_s.val + (p_split + 4) % 4 = p_split + 4 := by dsimp [r_s]; omega
      rw [← h_lhs, hseq, hπ_inv_top 3 (by omega) hv]
    · intro p hp hne_sp hne_tgt
      have hsh_div : (sh p) / 4 < M_mid.crossings.length := by
        dsimp [sh]; split_ifs <;> omega
      let r_p : Fin M_mid.crossings.length := ⟨(sh p) / 4, hsh_div⟩
      have hπ_rp : 4 * (π_sh r_p).val + (sh p) % 4 = p := by
        by_cases h1 : p < 4 * n
        · have hsh_eq : sh p = p := by dsimp [sh]; rw [if_pos h1]
          have hr_lt : r_p.val < n := by dsimp [r_p]; rw [hsh_eq]; omega
          rw [hπ_lt r_p hr_lt]; dsimp [r_p]; rw [hsh_eq]; omega
        · have hsh_eq : sh p = p + 4 := by dsimp [sh]; rw [if_neg h1]
          by_cases h2 : p < 4 * (n + 1)
          · have heq : r_p = i₁ := by apply Fin.ext; dsimp [r_p, i₁]; rw [hsh_eq]; omega
            rw [heq, hπ_1, hsh_eq]; omega
          · have heq : r_p = i₂ := by apply Fin.ext; dsimp [r_p, i₂]; rw [hsh_eq]; omega
            rw [heq, hπ_2, hsh_eq]; omega
      obtain ⟨hv, hseq⟩ := eval_sig_sh r_p ((sh p) % 4) (by omega) (sigmaArcFlat M_b.crossings p) (by
        rw [hπ_rp]; exact hMid_sig_other p (by omega) hne_sp hne_tgt)
      have h_lhs : 4 * r_p.val + (sh p) % 4 = sh p := by dsimp [r_p]; omega
      have hsig_lt : sigmaArcFlat M_b.crossings p < 4 * (n + 2) := by
        have h := ((hPortSpec M_b hVal_b (by omega)).2.1 p (by omega)).2.1
        omega
      change sigmaArcFlat M_b'.crossings (sh p) = sh (sigmaArcFlat M_b.crossings p)
      rw [← h_lhs, hseq, hπ_inv_sh _ hsig_lt hv]

  have bigon_pass_flip : ∀ (M_b : CheckerboardLink) (n : ℕ) (b : Bool),
      IsValidCheckerboardLink M_b →
      M_b.crossings.length = n + 2 →
      crossingIsPos (M_b.crossings.getD n (0, 0, 0, 0, true)) = true →
      crossingIsPos (M_b.crossings.getD (n + 1) (0, 0, 0, 0, true)) = false →
      (let q := bigonPortO n b
       sigmaArcFlat M_b.crossings q.2.1 = q.2.2.1 →
         refPortIn M_b.crossings q.2.2.2 = false ∧
         M_b.cornerColor.getD (sigmaArcFlat M_b.crossings q.2.2.2) false =
           M_b.cornerColor.getD q.1 false ∧
         M_b.portSurfComp.getD (sigmaArcFlat M_b.crossings q.2.2.2) 0 =
           M_b.portSurfComp.getD q.1 0) ∧
      (let q := bigonPortU n b
       sigmaArcFlat M_b.crossings q.2.1 = q.2.2.1 →
         refPortIn M_b.crossings q.2.2.2 = false ∧
         M_b.cornerColor.getD (sigmaArcFlat M_b.crossings q.2.2.2) false =
           M_b.cornerColor.getD q.1 false ∧
         M_b.portSurfComp.getD (sigmaArcFlat M_b.crossings q.2.2.2) 0 =
           M_b.portSurfComp.getD q.1 0) := by
    intro M_b n b hVal_b hMb_len hPos_n hPos_n1
    have hPortB := (hPortSpec M_b hVal_b (by omega)).2.1
    have hCB1 := hVal_b.2.2.2.2.2.1
    have hPSC_sig := hVal_b.2.2.2.2.2.2.2.1
    have hPSC_opp := hVal_b.2.2.2.2.2.2.2.2.1
    have cc_opp : ∀ r < n + 2,
        M_b.cornerColor.getD (4 * r + 2) false = M_b.cornerColor.getD (4 * r) false ∧
        M_b.cornerColor.getD (4 * r + 3) false = M_b.cornerColor.getD (4 * r + 1) false := by
      intro r hr
      have h01 : M_b.cornerColor.getD (4 * r + 1) false = !M_b.cornerColor.getD (4 * r) false := by
        have h := hCB1 r (by omega) 0 (by omega)
        rw [show 4 * r + (0 + 1) % 4 = 4 * r + 1 by omega, show 4 * r + 0 = 4 * r by omega] at h
        exact h
      have h12 : M_b.cornerColor.getD (4 * r + 2) false = !M_b.cornerColor.getD (4 * r + 1) false := by
        have h := hCB1 r (by omega) 1 (by omega)
        rw [show 4 * r + (1 + 1) % 4 = 4 * r + 2 by omega] at h
        exact h
      have h23 : M_b.cornerColor.getD (4 * r + 3) false = !M_b.cornerColor.getD (4 * r + 2) false := by
        have h := hCB1 r (by omega) 2 (by omega)
        rw [show 4 * r + (2 + 1) % 4 = 4 * r + 3 by omega] at h
        exact h
      exact ⟨by rw [h12, h01, Bool.not_not], by rw [h23, h12, Bool.not_not]⟩
    have psc_opp : ∀ r < n + 2,
        M_b.portSurfComp.getD (4 * r + 2) 0 = M_b.portSurfComp.getD (4 * r) 0 ∧
        M_b.portSurfComp.getD (4 * r + 3) 0 = M_b.portSurfComp.getD (4 * r + 1) 0 := by
      intro r hr
      exact ⟨hPSC_opp r (by omega) 0 (by omega), hPSC_opp r (by omega) 1 (by omega)⟩
    constructor
    · cases b <;> dsimp [bigonPortO] <;> intro hmid
      · 
        refine ⟨?_, ?_, ?_⟩
        · unfold refPortIn
          have hr : (4 * n + 1) / 4 < M_b.crossings.length := by omega
          have hdiv : (4 * n + 1) / 4 = n := by omega
          have hmod : (4 * n + 1) % 4 = 1 := by omega
          rw [List.getD_eq_getElem _ _ (by omega : n < M_b.crossings.length)] at hPos_n
          simp only [dif_pos hr, hmod]
          have hget : crossingIsPos (M_b.crossings[(4 * n + 1) / 4]'hr) = true := by
            simpa [hdiv] using hPos_n
          simp [hget]
        · have hc_mid := (hPortB (4 * n + 7) (by omega)).2.2.2.2.2.2
          have hc_out := (hPortB (4 * n + 1) (by omega)).2.2.2.2.2.2
          rw [hmid] at hc_mid
          have hopp0 := (cc_opp n (by omega)).2
          have hopp1 := (cc_opp (n + 1) (by omega)).2
          have h7 : 4 * (n + 1) + 3 = 4 * n + 7 := by omega
          have h5 : 4 * (n + 1) + 1 = 4 * n + 5 := by omega
          rw [h7, h5] at hopp1
          rw [hc_out, ← hopp0, hc_mid, hopp1, Bool.not_not]
        · have hp_mid := hPSC_sig (4 * n + 7) (by omega)
          have hp_out := hPSC_sig (4 * n + 1) (by omega)
          rw [hmid] at hp_mid
          have hopp0 := (psc_opp n (by omega)).2
          have hopp1 := (psc_opp (n + 1) (by omega)).2
          have h7 : 4 * (n + 1) + 3 = 4 * n + 7 := by omega
          have h5 : 4 * (n + 1) + 1 = 4 * n + 5 := by omega
          rw [h7, h5] at hopp1
          rw [hp_out, ← hopp0, hp_mid, hopp1]
      · 
        refine ⟨?_, ?_, ?_⟩
        · unfold refPortIn
          have hr : (4 * n + 7) / 4 < M_b.crossings.length := by omega
          have hdiv : (4 * n + 7) / 4 = n + 1 := by omega
          have hmod : (4 * n + 7) % 4 = 3 := by omega
          rw [List.getD_eq_getElem _ _ (by omega : n + 1 < M_b.crossings.length)] at hPos_n1
          simp only [dif_pos hr, hmod]
          simpa [hdiv] using hPos_n1
        · have hc_mid := (hPortB (4 * n + 1) (by omega)).2.2.2.2.2.2
          have hc_out := (hPortB (4 * n + 7) (by omega)).2.2.2.2.2.2
          rw [hmid] at hc_mid
          have hopp0 := (cc_opp n (by omega)).2
          have hopp1 := (cc_opp (n + 1) (by omega)).2
          have h7 : 4 * (n + 1) + 3 = 4 * n + 7 := by omega
          have h5 : 4 * (n + 1) + 1 = 4 * n + 5 := by omega
          rw [h7, h5] at hopp1
          rw [hc_out, hopp1, hc_mid, ← hopp0, Bool.not_not]
        · have hp_mid := hPSC_sig (4 * n + 1) (by omega)
          have hp_out := hPSC_sig (4 * n + 7) (by omega)
          rw [hmid] at hp_mid
          have hopp0 := (psc_opp n (by omega)).2
          have hopp1 := (psc_opp (n + 1) (by omega)).2
          have h7 : 4 * (n + 1) + 3 = 4 * n + 7 := by omega
          have h5 : 4 * (n + 1) + 1 = 4 * n + 5 := by omega
          rw [h7, h5] at hopp1
          rw [hp_out, hopp1, hp_mid, ← hopp0]
    · cases b <;> dsimp [bigonPortU] <;> intro hmid
      · 
        refine ⟨?_, ?_, ?_⟩
        · unfold refPortIn
          have hmod : (4 * n + 2) % 4 = 2 := by omega
          simp [hmod]
        · have hc_mid := (hPortB (4 * n + 6) (by omega)).2.2.2.2.2.2
          have hc_out := (hPortB (4 * n + 2) (by omega)).2.2.2.2.2.2
          rw [hmid] at hc_mid
          have hopp0 := (cc_opp n (by omega)).1
          have hopp1 := (cc_opp (n + 1) (by omega)).1
          have h6 : 4 * (n + 1) + 2 = 4 * n + 6 := by omega
          have h4 : 4 * (n + 1) = 4 * n + 4 := by omega
          rw [h6, h4] at hopp1
          rw [hc_out, hopp0, hc_mid, hopp1, Bool.not_not]
        · have hp_mid := hPSC_sig (4 * n + 6) (by omega)
          have hp_out := hPSC_sig (4 * n + 2) (by omega)
          rw [hmid] at hp_mid
          have hopp0 := (psc_opp n (by omega)).1
          have hopp1 := (psc_opp (n + 1) (by omega)).1
          have h6 : 4 * (n + 1) + 2 = 4 * n + 6 := by omega
          have h4 : 4 * (n + 1) = 4 * n + 4 := by omega
          rw [h6, h4] at hopp1
          rw [hp_out, hopp0, hp_mid, hopp1]
      · 
        refine ⟨?_, ?_, ?_⟩
        · unfold refPortIn
          have hmod : (4 * n + 6) % 4 = 2 := by omega
          simp [hmod]
        · have hc_mid := (hPortB (4 * n + 2) (by omega)).2.2.2.2.2.2
          have hc_out := (hPortB (4 * n + 6) (by omega)).2.2.2.2.2.2
          rw [hmid] at hc_mid
          have hopp0 := (cc_opp n (by omega)).1
          have hopp1 := (cc_opp (n + 1) (by omega)).1
          have h6 : 4 * (n + 1) + 2 = 4 * n + 6 := by omega
          have h4 : 4 * (n + 1) = 4 * n + 4 := by omega
          rw [h6, h4] at hopp1
          rw [hc_out, hopp1, hc_mid, hopp0, Bool.not_not]
        · have hp_mid := hPSC_sig (4 * n + 2) (by omega)
          have hp_out := hPSC_sig (4 * n + 6) (by omega)
          rw [hmid] at hp_mid
          have hopp0 := (psc_opp n (by omega)).1
          have hopp1 := (psc_opp (n + 1) (by omega)).1
          have h6 : 4 * (n + 1) + 2 = 4 * n + 6 := by omega
          have h4 : 4 * (n + 1) = 4 * n + 4 := by omega
          rw [h6, h4] at hopp1
          rw [hp_out, hopp1, hp_mid, hopp0]

  
  
  
  let BigonBase (M_s M_b : CheckerboardLink) (oPosFirst uPosFirst : Bool) : Prop :=
    let n := M_s.crossings.length
    let D_s := M_s.crossings
    let D_b := M_b.crossings
    let pO := bigonPortO n oPosFirst
    let pU := bigonPortU n uPosFirst
    D_b.length = n + 2 ∧
    M_b.numSecondComps = M_s.numSecondComps ∧
    (∀ r < n,
      crossingIsPos (D_b.getD r (0, 0, 0, 0, true)) =
        crossingIsPos (D_s.getD r (0, 0, 0, 0, true))) ∧
    crossingIsPos (D_b.getD n (0, 0, 0, 0, true)) = true ∧
    crossingIsPos (D_b.getD (n + 1) (0, 0, 0, 0, true)) = false ∧
    M_b.cornerColor.take (4 * n) = M_s.cornerColor ∧
    M_b.portSurfComp.take (4 * n) = M_s.portSurfComp ∧
    sigmaArcFlat D_b pO.2.1 = pO.2.2.1 ∧
    sigmaArcFlat D_b pU.2.1 = pU.2.2.1

  let Regime4a (M_s M_b : CheckerboardLink) (oPosFirst uPosFirst : Bool) : Prop :=
    BigonBase M_s M_b oPosFirst uPosFirst ∧
    let n := M_s.crossings.length
    let D_s := M_s.crossings
    let D_b := M_b.crossings
    let pO := bigonPortO n oPosFirst
    let pU := bigonPortU n uPosFirst
    1 ≤ n ∧
    M_b.numFree = M_s.numFree ∧
    M_b.freeRightColor = M_s.freeRightColor ∧
    M_b.freeSurfComp = M_s.freeSurfComp ∧
    ∃ pOut_O pOut_U : ℕ,
      pOut_O < 4 * n ∧ pOut_U < 4 * n ∧ pOut_O ≠ pOut_U ∧
      refPortIn D_s pOut_O = false ∧ refPortIn D_s pOut_U = false ∧
      let pIn_O := sigmaArcFlat D_s pOut_O
      let pIn_U := sigmaArcFlat D_s pOut_U
      (∀ p < 4 * n, p ∉ [pOut_O, pIn_O, pOut_U, pIn_U] →
        sigmaArcFlat D_b p = sigmaArcFlat D_s p) ∧
      sigmaArcFlat D_b pOut_O = pO.1 ∧
      sigmaArcFlat D_b pO.2.2.2 = pIn_O ∧
      sigmaArcFlat D_b pOut_U = pU.1 ∧
      sigmaArcFlat D_b pU.2.2.2 = pIn_U

  let Regime4b (M_s M_b : CheckerboardLink) (oPosFirst uPosFirst : Bool) : Prop :=
    BigonBase M_s M_b oPosFirst uPosFirst ∧
    let n := M_s.crossings.length
    let D_s := M_s.crossings
    let D_b := M_b.crossings
    let pO := bigonPortO n oPosFirst
    let pU := bigonPortU n uPosFirst
    1 ≤ n ∧
    M_b.numFree = M_s.numFree ∧
    M_b.freeRightColor = M_s.freeRightColor ∧
    M_b.freeSurfComp = M_s.freeSurfComp ∧
    ∃ (pOut : ℕ) (oBeforeU : Bool),
      pOut < 4 * n ∧ refPortIn D_s pOut = false ∧
      let pIn := sigmaArcFlat D_s pOut
      (∀ p < 4 * n, p ≠ pOut → p ≠ pIn → sigmaArcFlat D_b p = sigmaArcFlat D_s p) ∧
      (if oBeforeU then
         sigmaArcFlat D_b pOut = pO.1 ∧
         sigmaArcFlat D_b pO.2.2.2 = pU.1 ∧
         sigmaArcFlat D_b pU.2.2.2 = pIn
       else
         sigmaArcFlat D_b pOut = pU.1 ∧
         sigmaArcFlat D_b pU.2.2.2 = pO.1 ∧
         sigmaArcFlat D_b pO.2.2.2 = pIn)

  let Regime4c (M_s M_b : CheckerboardLink) (oPosFirst uPosFirst : Bool) : Prop :=
    BigonBase M_s M_b oPosFirst uPosFirst ∧
    let n := M_s.crossings.length
    let D_s := M_s.crossings
    let D_b := M_b.crossings
    let pO := bigonPortO n oPosFirst
    let pU := bigonPortU n uPosFirst
    1 ≤ n ∧ 1 ≤ M_s.numFree ∧
    M_b.numFree = M_s.numFree - 1 ∧
    M_b.freeRightColor = M_s.freeRightColor.take (M_s.numFree - 1) ∧
    M_b.freeSurfComp = M_s.freeSurfComp.take (M_s.numFree - 1) ∧
    ∃ (pOut : ℕ) (oIsFree : Bool),
      pOut < 4 * n ∧ refPortIn D_s pOut = false ∧
      let pIn := sigmaArcFlat D_s pOut
      (∀ p < 4 * n, p ≠ pOut → p ≠ pIn → sigmaArcFlat D_b p = sigmaArcFlat D_s p) ∧
      (if oIsFree then
         sigmaArcFlat D_b pO.2.2.2 = pO.1 ∧
         M_b.portSurfComp.getD pO.1 0 = M_s.freeSurfComp.getD (M_s.numFree - 1) 0 ∧
         sigmaArcFlat D_b pOut = pU.1 ∧
         sigmaArcFlat D_b pU.2.2.2 = pIn
       else
         sigmaArcFlat D_b pU.2.2.2 = pU.1 ∧
         M_b.portSurfComp.getD pU.1 0 = M_s.freeSurfComp.getD (M_s.numFree - 1) 0 ∧
         sigmaArcFlat D_b pOut = pO.1 ∧
         sigmaArcFlat D_b pO.2.2.2 = pIn)

  have pO_succ : ∀ (n : ℕ) (b : Bool),
      (bigonPortO (n + 1) b).1 = (bigonPortO n b).1 + 4 ∧
      (bigonPortO (n + 1) b).2.1 = (bigonPortO n b).2.1 + 4 ∧
      (bigonPortO (n + 1) b).2.2.1 = (bigonPortO n b).2.2.1 + 4 ∧
      (bigonPortO (n + 1) b).2.2.2 = (bigonPortO n b).2.2.2 + 4 := by
    intro n b; cases b <;> dsimp [bigonPortO] <;> refine ⟨by omega, by omega, by omega, by omega⟩

  have pU_succ : ∀ (n : ℕ) (b : Bool),
      (bigonPortU (n + 1) b).1 = (bigonPortU n b).1 + 4 ∧
      (bigonPortU (n + 1) b).2.1 = (bigonPortU n b).2.1 + 4 ∧
      (bigonPortU (n + 1) b).2.2.1 = (bigonPortU n b).2.2.1 + 4 ∧
      (bigonPortU (n + 1) b).2.2.2 = (bigonPortU n b).2.2.2 + 4 := by
    intro n b; cases b <;> dsimp [bigonPortU] <;> refine ⟨by omega, by omega, by omega, by omega⟩

  have pO_props : ∀ (n : ℕ) (b : Bool),
      4 * n ≤ (bigonPortO n b).1 ∧ (bigonPortO n b).1 < 4 * (n + 2) ∧
      4 * n ≤ (bigonPortO n b).2.1 ∧ (bigonPortO n b).2.1 < 4 * (n + 2) ∧
      4 * n ≤ (bigonPortO n b).2.2.1 ∧ (bigonPortO n b).2.2.1 < 4 * (n + 2) ∧
      4 * n ≤ (bigonPortO n b).2.2.2 ∧ (bigonPortO n b).2.2.2 < 4 * (n + 2) ∧
      (bigonPortO n b).1 % 2 = 1 ∧ (bigonPortO n b).2.1 % 2 = 1 ∧
      (bigonPortO n b).2.2.1 % 2 = 1 ∧ (bigonPortO n b).2.2.2 % 2 = 1 ∧
      (bigonPortO n b).2.1 ≠ (bigonPortO n b).1 ∧
      (bigonPortO n b).2.1 ≠ (bigonPortO n b).2.2.2 ∧
      (bigonPortO n b).2.2.2 ≠ (bigonPortO n b).1 := by
    intro n b; cases b <;> dsimp [bigonPortO] <;> omega

  have pU_props : ∀ (n : ℕ) (b : Bool),
      4 * n ≤ (bigonPortU n b).1 ∧ (bigonPortU n b).1 < 4 * (n + 2) ∧
      4 * n ≤ (bigonPortU n b).2.1 ∧ (bigonPortU n b).2.1 < 4 * (n + 2) ∧
      4 * n ≤ (bigonPortU n b).2.2.1 ∧ (bigonPortU n b).2.2.1 < 4 * (n + 2) ∧
      4 * n ≤ (bigonPortU n b).2.2.2 ∧ (bigonPortU n b).2.2.2 < 4 * (n + 2) ∧
      (bigonPortU n b).1 % 2 = 0 ∧ (bigonPortU n b).2.1 % 2 = 0 ∧
      (bigonPortU n b).2.2.1 % 2 = 0 ∧ (bigonPortU n b).2.2.2 % 2 = 0 ∧
      (bigonPortU n b).2.1 ≠ (bigonPortU n b).1 ∧
      (bigonPortU n b).2.1 ≠ (bigonPortU n b).2.2.2 ∧
      (bigonPortU n b).2.2.2 ≠ (bigonPortU n b).1 := by
    intro n b; cases b <;> dsimp [bigonPortU] <;> omega

  have bigon_base_step : ∀ (M_s M_b M_s' : CheckerboardLink) (oPosFirst uPosFirst : Bool)
      (p_split : ℕ),
      IsValidCheckerboardLink M_b →
      BigonBase M_s M_b oPosFirst uPosFirst →
      (p_split = (bigonPortO M_s.crossings.length oPosFirst).2.2.2 ∨
       p_split = (bigonPortU M_s.crossings.length uPosFirst).2.2.2) →
      (sigmaArcFlat M_b.crossings p_split = (bigonPortO M_s.crossings.length oPosFirst).1 ∨
       sigmaArcFlat M_b.crossings p_split = (bigonPortU M_s.crossings.length uPosFirst).1) →
      M_s'.crossings.length = M_s.crossings.length + 1 →
      M_s'.numSecondComps = M_s.numSecondComps →
      (∀ r < M_s.crossings.length,
        crossingIsPos (M_s'.crossings.getD r (0, 0, 0, 0, true)) =
          crossingIsPos (M_s.crossings.getD r (0, 0, 0, 0, true))) →
      crossingIsPos (M_s'.crossings.getD M_s.crossings.length (0, 0, 0, 0, true)) = true →
      M_s'.cornerColor = M_s.cornerColor ++
        [!M_b.cornerColor.getD (sigmaArcFlat M_b.crossings p_split) false,
          M_b.cornerColor.getD (sigmaArcFlat M_b.crossings p_split) false,
          !M_b.cornerColor.getD (sigmaArcFlat M_b.crossings p_split) false,
          M_b.cornerColor.getD (sigmaArcFlat M_b.crossings p_split) false] →
      M_s'.portSurfComp = M_s.portSurfComp ++
        [M_b.portSurfComp.getD (sigmaArcFlat M_b.crossings p_split) 0,
         M_b.portSurfComp.getD (sigmaArcFlat M_b.crossings p_split) 0,
         M_b.portSurfComp.getD (sigmaArcFlat M_b.crossings p_split) 0,
         M_b.portSurfComp.getD (sigmaArcFlat M_b.crossings p_split) 0] →
      ∃ M_b' : CheckerboardLink,
        IsValidCheckerboardLink M_b' ∧
        CurlStabilizes M_b M_b' ∧
        M_b'.numFree = M_b.numFree ∧
        M_b'.freeRightColor = M_b.freeRightColor ∧
        M_b'.freeSurfComp = M_b.freeSurfComp ∧
        BigonBase M_s' M_b' oPosFirst uPosFirst ∧
        (∀ q, 4 * M_s.crossings.length ≤ q → q < 4 * (M_s.crossings.length + 2) →
          M_b'.portSurfComp.getD (q + 4) 0 = M_b.portSurfComp.getD q 0) ∧
        sigmaArcFlat M_b'.crossings (4 * M_s.crossings.length) = 4 * M_s.crossings.length + 1 ∧
        sigmaArcFlat M_b'.crossings (4 * M_s.crossings.length + 1) = 4 * M_s.crossings.length ∧
        sigmaArcFlat M_b'.crossings (4 * M_s.crossings.length + 2) =
          sigmaArcFlat M_b.crossings p_split + 4 ∧
        sigmaArcFlat M_b'.crossings (sigmaArcFlat M_b.crossings p_split + 4) =
          4 * M_s.crossings.length + 2 ∧
        sigmaArcFlat M_b'.crossings (4 * M_s.crossings.length + 3) = p_split + 4 ∧
        sigmaArcFlat M_b'.crossings (p_split + 4) = 4 * M_s.crossings.length + 3 ∧
        (∀ p < 4 * (M_s.crossings.length + 2), p ≠ p_split →
          p ≠ sigmaArcFlat M_b.crossings p_split →
          sigmaArcFlat M_b'.crossings (if p < 4 * M_s.crossings.length then p else p + 4) =
            (if sigmaArcFlat M_b.crossings p < 4 * M_s.crossings.length
             then sigmaArcFlat M_b.crossings p
             else sigmaArcFlat M_b.crossings p + 4)) := by
    intro M_s M_b M_s' oPosFirst uPosFirst p_split hVal_b hBase hsp_or htgt_or
      hMs'_len hMs'_nsc hMs'_sign_lt hMs'_sign_n hMs'_cc hMs'_psc
    rcases hBase with ⟨hDb_len, hNsc, hSign_lt, hPos_n, hPos_n1, hCC_take, hPSC_take, hMidO, hMidU⟩
    set n := M_s.crossings.length with hn_def
    set pO := bigonPortO n oPosFirst with hpO_def
    set pU := bigonPortU n uPosFirst with hpU_def
    have hpO := pO_props n oPosFirst; rw [← hpO_def] at hpO
    have hpU := pU_props n uPosFirst; rw [← hpU_def] at hpU
    have hsp_bounds : 4 * n ≤ p_split ∧ p_split < 4 * (n + 2) ∧
        refPortIn M_b.crossings p_split = false := by
      rcases hsp_or with hsp | hsp
      · rw [hsp]
        have hflip := (bigon_pass_flip M_b n oPosFirst hVal_b hDb_len hPos_n hPos_n1).1
          (by rw [← hpO_def]; exact hMidO)
        rw [← hpO_def] at hflip
        exact ⟨hpO.2.2.2.2.2.2.1, hpO.2.2.2.2.2.2.2.1, hflip.1⟩
      · rw [hsp]
        have hflip := (bigon_pass_flip M_b n uPosFirst hVal_b hDb_len hPos_n hPos_n1).2
          (by rw [← hpU_def]; exact hMidU)
        rw [← hpU_def] at hflip
        exact ⟨hpU.2.2.2.2.2.2.1, hpU.2.2.2.2.2.2.2.1, hflip.1⟩
    have htgt_bounds : 4 * n ≤ sigmaArcFlat M_b.crossings p_split ∧
        sigmaArcFlat M_b.crossings p_split < 4 * (n + 2) := by
      rcases htgt_or with ht | ht <;> rw [ht]
      · exact ⟨hpO.1, hpO.2.1⟩
      · exact ⟨hpU.1, hpU.2.1⟩
    obtain ⟨M_b', hVal_b', hStab_b', hMb'_len, hMb'_nf, hMb'_nsc, hMb'_frc, hMb'_fsc,
      hMb'_sign_lt, hMb'_sign_n, hMb'_sign_n1, hMb'_sign_n2, hMb'_cc_take, hMb'_psc_take,
      hMb'_tail, h01, h10, h2tgt, htgt2, h3sp, hsp3, hOther⟩ :=
      bigon_tail_shift M_b n p_split hVal_b hDb_len hsp_bounds.1 hsp_bounds.2.1 hsp_bounds.2.2
        htgt_bounds.1 htgt_bounds.2
    refine ⟨M_b', hVal_b', hStab_b', hMb'_nf, hMb'_frc, hMb'_fsc,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun q hq1 hq2 => (hMb'_tail q hq1 hq2).2,
      h01, h10, h2tgt, htgt2, h3sp, hsp3, hOther⟩
    · rw [hMb'_len, hMs'_len]
    · rw [hMb'_nsc, hNsc, hMs'_nsc]
    · intro r hr
      rw [hMs'_len] at hr
      by_cases hrn : r < n
      · rw [hMb'_sign_lt r hrn, hSign_lt r hrn, hMs'_sign_lt r hrn]
      · have hreq : r = n := by omega
        subst hreq
        rw [hMb'_sign_n, hMs'_sign_n]
    · rw [hMs'_len, hMb'_sign_n1, hPos_n]
    · rw [hMs'_len, hMb'_sign_n2, hPos_n1]
    · rw [hMs'_len, hMb'_cc_take, hCC_take, hMs'_cc]
    · rw [hMs'_len, hMb'_psc_take, hPSC_take, hMs'_psc]
    · rw [hMs'_len]
      have hsucc := pO_succ n oPosFirst; rw [← hpO_def] at hsucc
      rw [hsucc.2.1, hsucc.2.2.1]
      have hne_sp : pO.2.1 ≠ p_split := by
        rcases hsp_or with h | h <;> rw [h] <;> omega
      have hne_tgt : pO.2.1 ≠ sigmaArcFlat M_b.crossings p_split := by
        rcases htgt_or with h | h <;> rw [h] <;> omega
      have h1 := hOther pO.2.1 hpO.2.2.2.1 hne_sp hne_tgt
      dsimp only at h1
      rw [if_neg (by omega), hMidO, if_neg (by omega)] at h1
      exact h1
    · rw [hMs'_len]
      have hsucc := pU_succ n uPosFirst; rw [← hpU_def] at hsucc
      rw [hsucc.2.1, hsucc.2.2.1]
      have hne_sp : pU.2.1 ≠ p_split := by
        rcases hsp_or with h | h <;> rw [h] <;> omega
      have hne_tgt : pU.2.1 ≠ sigmaArcFlat M_b.crossings p_split := by
        rcases htgt_or with h | h <;> rw [h] <;> omega
      have h1 := hOther pU.2.1 hpU.2.2.2.1 hne_sp hne_tgt
      dsimp only at h1
      rw [if_neg (by omega), hMidU, if_neg (by omega)] at h1
      exact h1

  have step_4b_to_4a : ∀ (M_s M_b : CheckerboardLink) (oPosFirst uPosFirst : Bool),
      IsValidCheckerboardLink M_s →
      IsValidCheckerboardLink M_b →
      Regime4b M_s M_b oPosFirst uPosFirst →
      ∃ M_s₁ M_b₁ : CheckerboardLink,
        IsValidCheckerboardLink M_s₁ ∧
        IsValidCheckerboardLink M_b₁ ∧
        CurlStabilizes M_s M_s₁ ∧
        CurlStabilizes M_b M_b₁ ∧
        Regime4a M_s₁ M_b₁ oPosFirst uPosFirst := by
    intro M_s M_b oPosFirst uPosFirst hVal_Ms hVal_Mb h4b
    rcases h4b with ⟨hBase, hn, hNF, hFRC, hFSC, pOut, oBeforeU, hpOut, hrefOut, hSigOther, hBranch⟩
    dsimp only [BigonBase] at hBase
    obtain ⟨M_s₁, hVal_Ms1, hStab_Ms1, hMs1_len, hMs1_nf, hMs1_nsc, hMs1_frc, hMs1_fsc,
      hMs1_sign_lt, hMs1_sign_n, hMs1_cc, hMs1_psc, hMs1_ref_out, hMs1_ref_2,
      hMs1_sig_other, hMs1_sig_out3, hMs1_sig_3out, hMs1_sig_01, hMs1_sig_10,
      hMs1_sig_2in, hMs1_sig_in2⟩ :=
      active_curl_step M_s pOut hVal_Ms hn hpOut hrefOut
    set n := M_s.crossings.length with hn_def
    set pIn := sigmaArcFlat M_s.crossings pOut with hpIn_def
    set pO := bigonPortO n oPosFirst with hpO_def
    set pU := bigonPortU n uPosFirst with hpU_def
    have hpO := pO_props n oPosFirst; rw [← hpO_def] at hpO
    have hpU := pU_props n uPosFirst; rw [← hpU_def] at hpU
    have hpIn_lt : pIn < 4 * n := by
      have h := ((hPortSpec M_s hVal_Ms (by omega)).2.1 pOut (by omega)).2.1
      rwa [← hn_def, ← hpIn_def] at h
    set p_split := if oBeforeU then pO.2.2.2 else pU.2.2.2 with hp_split_def
    have hsp_or : p_split = pO.2.2.2 ∨ p_split = pU.2.2.2 := by
      rw [hp_split_def]; cases oBeforeU <;> simp
    have htgt_eq : sigmaArcFlat M_b.crossings p_split = if oBeforeU then pU.1 else pO.1 := by
      rw [hp_split_def]
      cases oBeforeU <;> simp only [Bool.false_eq_true, ↓reduceIte] at hBranch ⊢ <;> exact hBranch.2.1
    have htgt_or : sigmaArcFlat M_b.crossings p_split = pO.1 ∨
        sigmaArcFlat M_b.crossings p_split = pU.1 := by
      rw [htgt_eq]; cases oBeforeU <;> simp
    have hFlip_c_α :
        M_b.cornerColor.getD (sigmaArcFlat M_b.crossings p_split) false =
          M_s.cornerColor.getD pIn false ∧
        M_b.portSurfComp.getD (sigmaArcFlat M_b.crossings p_split) 0 =
          M_s.portSurfComp.getD pIn 0 := by
      have hCC_in : M_b.cornerColor.getD pIn false = M_s.cornerColor.getD pIn false := by
        rw [← hBase.2.2.2.2.2.1, getD_take _ false (4 * n) pIn hpIn_lt]
      have hPSC_in : M_b.portSurfComp.getD pIn 0 = M_s.portSurfComp.getD pIn 0 := by
        rw [← hBase.2.2.2.2.2.2.1, getD_take _ 0 (4 * n) pIn hpIn_lt]
      rw [htgt_eq]
      cases oBeforeU
      · simp only [Bool.false_eq_true, ↓reduceIte] at hBranch ⊢
        have hfl := (bigon_pass_flip M_b n oPosFirst hVal_Mb hBase.1 hBase.2.2.2.1
          hBase.2.2.2.2.1).1 (by rw [← hpO_def]; exact hBase.2.2.2.2.2.2.2.1)
        rw [← hpO_def] at hfl
        rw [hBranch.2.2] at hfl
        exact ⟨hfl.2.1.symm.trans hCC_in, hfl.2.2.symm.trans hPSC_in⟩
      · simp only [↓reduceIte] at hBranch ⊢
        have hfl := (bigon_pass_flip M_b n uPosFirst hVal_Mb hBase.1 hBase.2.2.2.1
          hBase.2.2.2.2.1).2 (by rw [← hpU_def]; exact hBase.2.2.2.2.2.2.2.2)
        rw [← hpU_def] at hfl
        rw [hBranch.2.2] at hfl
        exact ⟨hfl.2.1.symm.trans hCC_in, hfl.2.2.symm.trans hPSC_in⟩
    obtain ⟨M_b₁, hVal_Mb1, hStab_Mb1, hMb1_nf, hMb1_frc, hMb1_fsc, hBase1, _,
      hMb1_01, hMb1_10, hMb1_2tgt, _, _, hMb1_sp3, hMb1_other⟩ :=
      bigon_base_step M_s M_b M_s₁ oPosFirst uPosFirst p_split hVal_Mb hBase
        (by rw [← hn_def, ← hpO_def, ← hpU_def]; exact hsp_or)
        (by rw [← hn_def, ← hpO_def, ← hpU_def]; exact htgt_or)
        (by rw [← hn_def]; exact hMs1_len) hMs1_nsc
        (by rw [← hn_def]; exact hMs1_sign_lt)
        (by rw [← hn_def]; exact hMs1_sign_n)
        (by rw [hFlip_c_α.1]; exact hMs1_cc)
        (by rw [hFlip_c_α.2]; exact hMs1_psc)
    rw [← hn_def] at hMb1_01 hMb1_10 hMb1_2tgt hMb1_sp3 hMb1_other
    refine ⟨M_s₁, M_b₁, hVal_Ms1, hVal_Mb1, hStab_Ms1, hStab_Mb1, hBase1,
      by omega, hMb1_nf.trans (hNF.trans hMs1_nf.symm),
      hMb1_frc.trans (hFRC.trans hMs1_frc.symm),
      hMb1_fsc.trans (hFSC.trans hMs1_fsc.symm), ?_⟩
    have hsuccO := pO_succ n oPosFirst; rw [← hpO_def] at hsuccO
    have hsuccU := pU_succ n uPosFirst; rw [← hpU_def] at hsuccU
    cases oBeforeU
    · 
      rw [hp_split_def] at hMb1_2tgt hMb1_sp3 hMb1_other htgt_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hBranch hMb1_2tgt hMb1_sp3 hMb1_other htgt_eq
      rw [htgt_eq] at hMb1_2tgt hMb1_other
      refine ⟨4 * n + 2, pOut, by omega, by omega, by omega, hMs1_ref_2, hMs1_ref_out, ?_⟩
      dsimp only
      rw [hMs1_sig_2in, hMs1_sig_out3, hMs1_len]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro p hp hnotmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotmem
        rcases hnotmem with ⟨hne2, hne_in, hne_out, hne3⟩
        by_cases hp4n : p < 4 * n
        · have h1 := hMb1_other p (by omega) (by omega) (by omega)
          have hsig_s : sigmaArcFlat M_s.crossings p < 4 * n := by
            have h := ((hPortSpec M_s hVal_Ms (by omega)).2.1 p (by omega)).2.1
            rwa [← hn_def] at h
          rw [if_pos hp4n, hSigOther p hp4n hne_out hne_in, if_pos hsig_s] at h1
          rw [h1, hMs1_sig_other p hp4n hne_out hne_in]
        · rcases (show p = 4 * n ∨ p = 4 * n + 1 by omega) with rfl | rfl
          · rw [hMb1_01, hMs1_sig_01]
          · rw [hMb1_10, hMs1_sig_10]
      · rw [hsuccO.1]; exact hMb1_2tgt
      · rw [hsuccO.2.2.2]
        have h1 := hMb1_other pO.2.2.2 (by omega) (by omega) (by omega)
        rw [if_neg (by omega), hBranch.2.2, if_pos hpIn_lt] at h1
        exact h1
      · rw [hsuccU.1]
        have h1 := hMb1_other pOut (by omega) (by omega) (by omega)
        rw [if_pos hpOut, hBranch.1, if_neg (by omega)] at h1
        exact h1
      · rw [hsuccU.2.2.2]; exact hMb1_sp3
    · 
      rw [hp_split_def] at hMb1_2tgt hMb1_sp3 hMb1_other htgt_eq
      simp only [↓reduceIte] at hBranch hMb1_2tgt hMb1_sp3 hMb1_other htgt_eq
      rw [htgt_eq] at hMb1_2tgt hMb1_other
      refine ⟨pOut, 4 * n + 2, by omega, by omega, by omega, hMs1_ref_out, hMs1_ref_2, ?_⟩
      dsimp only
      rw [hMs1_sig_out3, hMs1_sig_2in, hMs1_len]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro p hp hnotmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotmem
        rcases hnotmem with ⟨hne_out, hne3, hne2, hne_in⟩
        by_cases hp4n : p < 4 * n
        · have h1 := hMb1_other p (by omega) (by omega) (by omega)
          have hsig_s : sigmaArcFlat M_s.crossings p < 4 * n := by
            have h := ((hPortSpec M_s hVal_Ms (by omega)).2.1 p (by omega)).2.1
            rwa [← hn_def] at h
          rw [if_pos hp4n, hSigOther p hp4n hne_out hne_in, if_pos hsig_s] at h1
          rw [h1, hMs1_sig_other p hp4n hne_out hne_in]
        · rcases (show p = 4 * n ∨ p = 4 * n + 1 by omega) with rfl | rfl
          · rw [hMb1_01, hMs1_sig_01]
          · rw [hMb1_10, hMs1_sig_10]
      · rw [hsuccO.1]
        have h1 := hMb1_other pOut (by omega) (by omega) (by omega)
        rw [if_pos hpOut, hBranch.1, if_neg (by omega)] at h1
        exact h1
      · rw [hsuccO.2.2.2]; exact hMb1_sp3
      · rw [hsuccU.1]; exact hMb1_2tgt
      · rw [hsuccU.2.2.2]
        have h1 := hMb1_other pU.2.2.2 (by omega) (by omega) (by omega)
        rw [if_neg (by omega), hBranch.2.2, if_pos hpIn_lt] at h1
        exact h1

  have step_4c_to_4a : ∀ (M_s M_b : CheckerboardLink) (oPosFirst uPosFirst : Bool),
      IsValidCheckerboardLink M_s →
      IsValidCheckerboardLink M_b →
      Regime4c M_s M_b oPosFirst uPosFirst →
      ∃ M_s₁ M_b₁ : CheckerboardLink,
        IsValidCheckerboardLink M_s₁ ∧
        IsValidCheckerboardLink M_b₁ ∧
        CurlStabilizes M_s M_s₁ ∧
        CurlStabilizes M_b M_b₁ ∧
        Regime4a M_s₁ M_b₁ oPosFirst uPosFirst := by
    intro M_s M_b oPosFirst uPosFirst hVal_Ms hVal_Mb h4c
    rcases h4c with ⟨hBase, hn, hFree, hNF, hFRC, hFSC, pOut, oIsFree, hpOut, hrefOut,
      hSigOther, hBranch⟩
    dsimp only [BigonBase] at hBase
    set n := M_s.crossings.length with hn_def
    set pIn := sigmaArcFlat M_s.crossings pOut with hpIn_def
    set pO := bigonPortO n oPosFirst with hpO_def
    set pU := bigonPortU n uPosFirst with hpU_def
    have hpO := pO_props n oPosFirst; rw [← hpO_def] at hpO
    have hpU := pU_props n uPosFirst; rw [← hpU_def] at hpU
    have hpIn_lt : pIn < 4 * n := by
      have h := ((hPortSpec M_s hVal_Ms (by omega)).2.1 pOut (by omega)).2.1
      rwa [← hn_def, ← hpIn_def] at h
    set p_split := if oIsFree then pO.2.2.2 else pU.2.2.2 with hp_split_def
    have hsp_or : p_split = pO.2.2.2 ∨ p_split = pU.2.2.2 := by
      rw [hp_split_def]; cases oIsFree <;> simp
    have htgt_eq : sigmaArcFlat M_b.crossings p_split = if oIsFree then pO.1 else pU.1 := by
      rw [hp_split_def]
      cases oIsFree <;> simp only [Bool.false_eq_true, ↓reduceIte] at hBranch ⊢ <;> exact hBranch.1
    have htgt_or : sigmaArcFlat M_b.crossings p_split = pO.1 ∨
        sigmaArcFlat M_b.crossings p_split = pU.1 := by
      rw [htgt_eq]; cases oIsFree <;> simp
    let c_ext := M_b.cornerColor.getD (sigmaArcFlat M_b.crossings p_split) false
    let M_s₁ := applyFreeCurl M_s c_ext
    obtain ⟨hVal_Ms1, hStab_Ms1, hMs1_sign_lt, hMs1_sig_lt,
      hMs1_01, hMs1_10, hMs1_23, hMs1_32, hMs1_ref_2⟩ :=
      free_curl_step M_s c_ext hVal_Ms hFree
    rw [← hn_def] at hMs1_sign_lt hMs1_sig_lt hMs1_01 hMs1_10 hMs1_23 hMs1_32 hMs1_ref_2
    have hMs1_len : M_s₁.crossings.length = n + 1 := by simp [M_s₁, applyFreeCurl, ← hn_def]
    have hMs1_sign_n : crossingIsPos (M_s₁.crossings.getD n (0, 0, 0, 0, true)) = true := by
      dsimp [M_s₁, applyFreeCurl]
      rw [getD_append_right _ _ _ n (by rw [← hn_def]), ← hn_def, Nat.sub_self]
      rfl
    have hMs1_ref_out : refPortIn M_s₁.crossings pOut = false := by
      dsimp [M_s₁, applyFreeCurl]
      rw [refPortIn_append_left _ _ pOut (by rw [← hn_def]; exact hpOut), hrefOut]
    have hα_eq : M_b.portSurfComp.getD (sigmaArcFlat M_b.crossings p_split) 0 =
        M_s.freeSurfComp.getD (M_s.numFree - 1) 0 := by
      rw [htgt_eq]
      cases oIsFree <;> simp only [Bool.false_eq_true, ↓reduceIte] at hBranch ⊢ <;> exact hBranch.2.1
    obtain ⟨M_b₁, hVal_Mb1, hStab_Mb1, hMb1_nf, hMb1_frc, hMb1_fsc, hBase1, _,
      hMb1_01, hMb1_10, hMb1_2tgt, _, _, hMb1_sp3, hMb1_other⟩ :=
      bigon_base_step M_s M_b M_s₁ oPosFirst uPosFirst p_split hVal_Mb hBase
        (by rw [← hn_def, ← hpO_def, ← hpU_def]; exact hsp_or)
        (by rw [← hn_def, ← hpO_def, ← hpU_def]; exact htgt_or)
        (by rw [← hn_def]; exact hMs1_len) rfl
        (by rw [← hn_def]; exact hMs1_sign_lt)
        (by rw [← hn_def]; exact hMs1_sign_n) rfl
        (by dsimp [M_s₁, applyFreeCurl]; rw [hα_eq])
    rw [← hn_def] at hMb1_01 hMb1_10 hMb1_2tgt hMb1_sp3 hMb1_other
    refine ⟨M_s₁, M_b₁, hVal_Ms1, hVal_Mb1, hStab_Ms1, hStab_Mb1, hBase1,
      by omega, hMb1_nf.trans hNF, hMb1_frc.trans hFRC, hMb1_fsc.trans hFSC, ?_⟩
    have hsuccO := pO_succ n oPosFirst; rw [← hpO_def] at hsuccO
    have hsuccU := pU_succ n uPosFirst; rw [← hpU_def] at hsuccU
    have hMs1_sig_out : sigmaArcFlat M_s₁.crossings pOut = pIn := hMs1_sig_lt pOut hpOut
    cases oIsFree
    · 
      rw [hp_split_def] at hMb1_2tgt hMb1_sp3 hMb1_other htgt_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hBranch hMb1_2tgt hMb1_sp3 hMb1_other htgt_eq
      rw [htgt_eq] at hMb1_2tgt hMb1_other
      refine ⟨pOut, 4 * n + 2, by omega, by omega, by omega, hMs1_ref_out, hMs1_ref_2, ?_⟩
      dsimp only
      rw [hMs1_sig_out, hMs1_23, hMs1_len]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro p hp hnotmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotmem
        rcases hnotmem with ⟨hne_out, hne_in, hne2, hne3⟩
        by_cases hp4n : p < 4 * n
        · have h1 := hMb1_other p (by omega) (by omega) (by omega)
          have hsig_s : sigmaArcFlat M_s.crossings p < 4 * n := by
            have h := ((hPortSpec M_s hVal_Ms (by omega)).2.1 p (by omega)).2.1
            rwa [← hn_def] at h
          rw [if_pos hp4n, hSigOther p hp4n hne_out hne_in, if_pos hsig_s] at h1
          rw [h1, hMs1_sig_lt p hp4n]
        · rcases (show p = 4 * n ∨ p = 4 * n + 1 by omega) with rfl | rfl
          · rw [hMb1_01, hMs1_01]
          · rw [hMb1_10, hMs1_10]
      · rw [hsuccO.1]
        have h1 := hMb1_other pOut (by omega) (by omega) (by omega)
        rw [if_pos hpOut, hBranch.2.2.1, if_neg (by omega)] at h1
        exact h1
      · rw [hsuccO.2.2.2]
        have h1 := hMb1_other pO.2.2.2 (by omega) (by omega) (by omega)
        rw [if_neg (by omega), hBranch.2.2.2, if_pos hpIn_lt] at h1
        exact h1
      · rw [hsuccU.1]; exact hMb1_2tgt
      · rw [hsuccU.2.2.2]; exact hMb1_sp3
    · 
      rw [hp_split_def] at hMb1_2tgt hMb1_sp3 hMb1_other htgt_eq
      simp only [↓reduceIte] at hBranch hMb1_2tgt hMb1_sp3 hMb1_other htgt_eq
      rw [htgt_eq] at hMb1_2tgt hMb1_other
      refine ⟨4 * n + 2, pOut, by omega, by omega, by omega, hMs1_ref_2, hMs1_ref_out, ?_⟩
      dsimp only
      rw [hMs1_23, hMs1_sig_out, hMs1_len]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro p hp hnotmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotmem
        rcases hnotmem with ⟨hne2, hne3, hne_out, hne_in⟩
        by_cases hp4n : p < 4 * n
        · have h1 := hMb1_other p (by omega) (by omega) (by omega)
          have hsig_s : sigmaArcFlat M_s.crossings p < 4 * n := by
            have h := ((hPortSpec M_s hVal_Ms (by omega)).2.1 p (by omega)).2.1
            rwa [← hn_def] at h
          rw [if_pos hp4n, hSigOther p hp4n hne_out hne_in, if_pos hsig_s] at h1
          rw [h1, hMs1_sig_lt p hp4n]
        · rcases (show p = 4 * n ∨ p = 4 * n + 1 by omega) with rfl | rfl
          · rw [hMb1_01, hMs1_01]
          · rw [hMb1_10, hMs1_10]
      · rw [hsuccO.1]; exact hMb1_2tgt
      · rw [hsuccO.2.2.2]; exact hMb1_sp3
      · rw [hsuccU.1]
        have h1 := hMb1_other pOut (by omega) (by omega) (by omega)
        rw [if_pos hpOut, hBranch.2.2.1, if_neg (by omega)] at h1
        exact h1
      · rw [hsuccU.2.2.2]
        have h1 := hMb1_other pU.2.2.2 (by omega) (by omega) (by omega)
        rw [if_neg (by omega), hBranch.2.2.2, if_pos hpIn_lt] at h1
        exact h1

  have step_4d_to_4c : ∀ (M_s M_b : CheckerboardLink) (oPosFirst uPosFirst : Bool),
      IsValidCheckerboardLink M_s →
      IsValidCheckerboardLink M_b →
      BigonBase M_s M_b oPosFirst uPosFirst →
      (let n := M_s.crossings.length
       let pO := bigonPortO n oPosFirst
       let pU := bigonPortU n uPosFirst
       2 ≤ M_s.numFree ∧
       M_b.numFree = M_s.numFree - 2 ∧
       M_b.freeRightColor = M_s.freeRightColor.take (M_s.numFree - 2) ∧
       M_b.freeSurfComp = M_s.freeSurfComp.take (M_s.numFree - 2) ∧
       (∀ p < 4 * n, sigmaArcFlat M_b.crossings p = sigmaArcFlat M_s.crossings p) ∧
       sigmaArcFlat M_b.crossings pO.2.2.2 = pO.1 ∧
       sigmaArcFlat M_b.crossings pU.2.2.2 = pU.1 ∧
       M_b.portSurfComp.getD pO.1 0 = M_s.freeSurfComp.getD (M_s.numFree - 2) 0 ∧
       M_b.portSurfComp.getD pU.1 0 = M_s.freeSurfComp.getD (M_s.numFree - 1) 0) →
      ∃ M_s₁ M_b₁ : CheckerboardLink,
        IsValidCheckerboardLink M_s₁ ∧
        IsValidCheckerboardLink M_b₁ ∧
        CurlStabilizes M_s M_s₁ ∧
        CurlStabilizes M_b M_b₁ ∧
        Regime4c M_s₁ M_b₁ oPosFirst uPosFirst := by
    intro M_s M_b oPosFirst uPosFirst hVal_Ms hVal_Mb hBase h4d
    dsimp only [BigonBase] at hBase
    rcases h4d with ⟨hFree2, hNF, hFRC, hFSC, hSigLt, hSigO, hSigU, hPscO, hPscU⟩
    set n := M_s.crossings.length with hn_def
    set pO := bigonPortO n oPosFirst with hpO_def
    set pU := bigonPortU n uPosFirst with hpU_def
    have hpO := pO_props n oPosFirst; rw [← hpO_def] at hpO
    have hpU := pU_props n uPosFirst; rw [← hpU_def] at hpU
    let c_U := M_b.cornerColor.getD pU.1 false
    let M_s₁ := applyFreeCurl M_s c_U
    obtain ⟨hVal_Ms1, hStab_Ms1, hMs1_sign_lt, hMs1_sig_lt,
      hMs1_01, hMs1_10, hMs1_23, _, hMs1_ref_2⟩ :=
      free_curl_step M_s c_U hVal_Ms (by omega)
    rw [← hn_def] at hMs1_sign_lt hMs1_sig_lt hMs1_01 hMs1_10 hMs1_23 hMs1_ref_2
    have hMs1_len : M_s₁.crossings.length = n + 1 := by simp [M_s₁, applyFreeCurl, ← hn_def]
    have hMs1_sign_n : crossingIsPos (M_s₁.crossings.getD n (0, 0, 0, 0, true)) = true := by
      dsimp [M_s₁, applyFreeCurl]
      rw [getD_append_right _ _ _ n (by rw [← hn_def]), ← hn_def, Nat.sub_self]
      rfl
    obtain ⟨M_b₁, hVal_Mb1, hStab_Mb1, hMb1_nf, hMb1_frc, hMb1_fsc, hBase1, hPscShift,
      hMb1_01, hMb1_10, hMb1_2tgt, _, _, hMb1_sp3, hMb1_other⟩ :=
      bigon_base_step M_s M_b M_s₁ oPosFirst uPosFirst pU.2.2.2 hVal_Mb hBase
        (Or.inr (by rw [← hn_def, ← hpU_def]))
        (Or.inr (by rw [← hn_def, ← hpU_def]; exact hSigU))
        (by rw [← hn_def]; exact hMs1_len) rfl
        (by rw [← hn_def]; exact hMs1_sign_lt)
        (by rw [← hn_def]; exact hMs1_sign_n)
        (by dsimp [M_s₁, applyFreeCurl, c_U]; rw [hSigU])
        (by dsimp [M_s₁, applyFreeCurl]; rw [hSigU, hPscU])
    rw [← hn_def] at hPscShift hMb1_01 hMb1_10 hMb1_2tgt hMb1_sp3 hMb1_other
    rw [hSigU] at hMb1_2tgt hMb1_other
    have hMs1_nf : M_s₁.numFree = M_s.numFree - 1 := rfl
    have hsuccO := pO_succ n oPosFirst; rw [← hpO_def] at hsuccO
    have hsuccU := pU_succ n uPosFirst; rw [← hpU_def] at hsuccU
    refine ⟨M_s₁, M_b₁, hVal_Ms1, hVal_Mb1, hStab_Ms1, hStab_Mb1, hBase1,
      by omega, by omega, by omega,
      by dsimp [M_s₁, applyFreeCurl]; rw [List.take_take, show min (M_s.numFree - 1 - 1) (M_s.numFree - 1) = M_s.numFree - 2 by omega]; exact hMb1_frc.trans hFRC,
      by dsimp [M_s₁, applyFreeCurl]; rw [List.take_take, show min (M_s.numFree - 1 - 1) (M_s.numFree - 1) = M_s.numFree - 2 by omega]; exact hMb1_fsc.trans hFSC,
      4 * n + 2, true, by omega, hMs1_ref_2, ?_⟩
    dsimp only
    rw [hMs1_23, hMs1_len]
    refine ⟨?_, ?_⟩
    · intro p hp hne2 hne3
      by_cases hp4n : p < 4 * n
      · have hsig_s : sigmaArcFlat M_s.crossings p < 4 * n := by
          have h := ((hPortSpec M_s hVal_Ms (by omega)).2.1 p (by omega)).2.1
          rwa [← hn_def] at h
        have h1 := hMb1_other p (by omega) (by omega) (by omega)
        rw [if_pos hp4n, hSigLt p hp4n, if_pos hsig_s] at h1
        rw [h1, hMs1_sig_lt p hp4n]
      · rcases (show p = 4 * n ∨ p = 4 * n + 1 by omega) with rfl | rfl
        · rw [hMb1_01, hMs1_01]
        · rw [hMb1_10, hMs1_10]
    · simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsuccO.2.2.2, hsuccO.1]
        have h1 := hMb1_other pO.2.2.2 (by omega) (by omega) (by omega)
        rw [if_neg (by omega), hSigO, if_neg (by omega)] at h1
        exact h1
      · rw [hsuccO.1, hPscShift pO.1 hpO.1 hpO.2.1, hPscO]
        dsimp [M_s₁, applyFreeCurl]
        have hsub : M_s.numFree - 1 - 1 = M_s.numFree - 2 := by omega
        rw [hsub, getD_take _ 0 (M_s.numFree - 1) (M_s.numFree - 2) (by omega)]
      · rw [hsuccU.1]; exact hMb1_2tgt
      · rw [hsuccU.2.2.2]; exact hMb1_sp3

  have step_4e_to_4b : ∀ (M_s M_b : CheckerboardLink) (oPosFirst uPosFirst : Bool),
      IsValidCheckerboardLink M_s →
      IsValidCheckerboardLink M_b →
      BigonBase M_s M_b oPosFirst uPosFirst →
      (let n := M_s.crossings.length
       let pO := bigonPortO n oPosFirst
       let pU := bigonPortU n uPosFirst
       1 ≤ M_s.numFree ∧
       M_b.numFree = M_s.numFree - 1 ∧
       M_b.freeRightColor = M_s.freeRightColor.take (M_s.numFree - 1) ∧
       M_b.freeSurfComp = M_s.freeSurfComp.take (M_s.numFree - 1) ∧
       (∀ p < 4 * n, sigmaArcFlat M_b.crossings p = sigmaArcFlat M_s.crossings p) ∧
       sigmaArcFlat M_b.crossings pO.2.2.2 = pU.1 ∧
       sigmaArcFlat M_b.crossings pU.2.2.2 = pO.1 ∧
       M_b.portSurfComp.getD pO.1 0 = M_s.freeSurfComp.getD (M_s.numFree - 1) 0) →
      ∃ M_s₁ M_b₁ : CheckerboardLink,
        IsValidCheckerboardLink M_s₁ ∧
        IsValidCheckerboardLink M_b₁ ∧
        CurlStabilizes M_s M_s₁ ∧
        CurlStabilizes M_b M_b₁ ∧
        Regime4b M_s₁ M_b₁ oPosFirst uPosFirst := by
    intro M_s M_b oPosFirst uPosFirst hVal_Ms hVal_Mb hBase h4e
    dsimp only [BigonBase] at hBase
    rcases h4e with ⟨hFree1, hNF, hFRC, hFSC, hSigLt, hSigOU, hSigUO, hPscO⟩
    set n := M_s.crossings.length with hn_def
    set pO := bigonPortO n oPosFirst with hpO_def
    set pU := bigonPortU n uPosFirst with hpU_def
    have hpO := pO_props n oPosFirst; rw [← hpO_def] at hpO
    have hpU := pU_props n uPosFirst; rw [← hpU_def] at hpU
    let c_O := M_b.cornerColor.getD pO.1 false
    let M_s₁ := applyFreeCurl M_s c_O
    obtain ⟨hVal_Ms1, hStab_Ms1, hMs1_sign_lt, hMs1_sig_lt,
      hMs1_01, hMs1_10, hMs1_23, _, hMs1_ref_2⟩ :=
      free_curl_step M_s c_O hVal_Ms hFree1
    rw [← hn_def] at hMs1_sign_lt hMs1_sig_lt hMs1_01 hMs1_10 hMs1_23 hMs1_ref_2
    have hMs1_len : M_s₁.crossings.length = n + 1 := by simp [M_s₁, applyFreeCurl, ← hn_def]
    have hMs1_sign_n : crossingIsPos (M_s₁.crossings.getD n (0, 0, 0, 0, true)) = true := by
      dsimp [M_s₁, applyFreeCurl]
      rw [getD_append_right _ _ _ n (by rw [← hn_def]), ← hn_def, Nat.sub_self]
      rfl
    obtain ⟨M_b₁, hVal_Mb1, hStab_Mb1, hMb1_nf, hMb1_frc, hMb1_fsc, hBase1, _,
      hMb1_01, hMb1_10, hMb1_2tgt, _, _, hMb1_sp3, hMb1_other⟩ :=
      bigon_base_step M_s M_b M_s₁ oPosFirst uPosFirst pU.2.2.2 hVal_Mb hBase
        (Or.inr (by rw [← hn_def, ← hpU_def]))
        (Or.inl (by rw [← hn_def, ← hpO_def]; exact hSigUO))
        (by rw [← hn_def]; exact hMs1_len) rfl
        (by rw [← hn_def]; exact hMs1_sign_lt)
        (by rw [← hn_def]; exact hMs1_sign_n)
        (by dsimp [M_s₁, applyFreeCurl, c_O]; rw [hSigUO])
        (by dsimp [M_s₁, applyFreeCurl]; rw [hSigUO, hPscO])
    rw [← hn_def] at hMb1_01 hMb1_10 hMb1_2tgt hMb1_sp3 hMb1_other
    rw [hSigUO] at hMb1_2tgt hMb1_other
    have hsuccO := pO_succ n oPosFirst; rw [← hpO_def] at hsuccO
    have hsuccU := pU_succ n uPosFirst; rw [← hpU_def] at hsuccU
    refine ⟨M_s₁, M_b₁, hVal_Ms1, hVal_Mb1, hStab_Ms1, hStab_Mb1, hBase1,
      by omega, hMb1_nf.trans hNF, hMb1_frc.trans hFRC, hMb1_fsc.trans hFSC,
      4 * n + 2, true, by omega, hMs1_ref_2, ?_⟩
    dsimp only
    rw [hMs1_23, hMs1_len]
    refine ⟨?_, ?_⟩
    · intro p hp hne2 hne3
      by_cases hp4n : p < 4 * n
      · have hsig_s : sigmaArcFlat M_s.crossings p < 4 * n := by
          have h := ((hPortSpec M_s hVal_Ms (by omega)).2.1 p (by omega)).2.1
          rwa [← hn_def] at h
        have h1 := hMb1_other p (by omega) (by omega) (by omega)
        rw [if_pos hp4n, hSigLt p hp4n, if_pos hsig_s] at h1
        rw [h1, hMs1_sig_lt p hp4n]
      · rcases (show p = 4 * n ∨ p = 4 * n + 1 by omega) with rfl | rfl
        · rw [hMb1_01, hMs1_01]
        · rw [hMb1_10, hMs1_10]
    · simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [hsuccO.1]; exact hMb1_2tgt
      · rw [hsuccO.2.2.2, hsuccU.1]
        have h1 := hMb1_other pO.2.2.2 (by omega) (by omega) (by omega)
        rw [if_neg (by omega), hSigOU, if_neg (by omega)] at h1
        exact h1
      · rw [hsuccU.2.2.2]; exact hMb1_sp3

  have reduce_all_to_4a :
      ∃ (M_s' M_b' : CheckerboardLink) (oPosFirst uPosFirst : Bool),
        IsValidCheckerboardLink M_s' ∧
        IsValidCheckerboardLink M_b' ∧
        CurlStabilizes L_s M_s' ∧
        CurlStabilizes L_b M_b' ∧
        Regime4a M_s' M_b' oPosFirst uPosFirst := by
    rcases hIns with ⟨M_s, M_b, oPosFirst, uPosFirst, hPerm_s, hPerm_b,
      hDb_len, hNsc, hSign_lt, hPos_n, hPos_n1, hCC_take, hPSC_take, hMidO, hMidU, hRegimes⟩
    have hVal_Ms : IsValidCheckerboardLink M_s := hPermVal L_s M_s hVal_s hPerm_s
    have hVal_Mb : IsValidCheckerboardLink M_b := hPermVal L_b M_b hVal_b hPerm_b
    have hStab_s0 : CurlStabilizes L_s M_s :=
      Relation.ReflTransGen.single ⟨hVal_s, hVal_Ms, Or.inl hPerm_s⟩
    have hStab_b0 : CurlStabilizes L_b M_b :=
      Relation.ReflTransGen.single ⟨hVal_b, hVal_Mb, Or.inl hPerm_b⟩
    have hBase0 : BigonBase M_s M_b oPosFirst uPosFirst :=
      ⟨hDb_len, hNsc, hSign_lt, hPos_n, hPos_n1, hCC_take, hPSC_take, hMidO, hMidU⟩
    rcases hRegimes with h4a | h4b | h4c | h4d | h4e
    · exact ⟨M_s, M_b, oPosFirst, uPosFirst, hVal_Ms, hVal_Mb, hStab_s0, hStab_b0, hBase0, h4a⟩
    · obtain ⟨M_s₁, M_b₁, hVs1, hVb1, hSs1, hSb1, h4a⟩ :=
        step_4b_to_4a M_s M_b oPosFirst uPosFirst hVal_Ms hVal_Mb ⟨hBase0, h4b⟩
      exact ⟨M_s₁, M_b₁, oPosFirst, uPosFirst, hVs1, hVb1,
        Relation.ReflTransGen.trans hStab_s0 hSs1,
        Relation.ReflTransGen.trans hStab_b0 hSb1, h4a⟩
    · obtain ⟨M_s₁, M_b₁, hVs1, hVb1, hSs1, hSb1, h4a⟩ :=
        step_4c_to_4a M_s M_b oPosFirst uPosFirst hVal_Ms hVal_Mb ⟨hBase0, h4c⟩
      exact ⟨M_s₁, M_b₁, oPosFirst, uPosFirst, hVs1, hVb1,
        Relation.ReflTransGen.trans hStab_s0 hSs1,
        Relation.ReflTransGen.trans hStab_b0 hSb1, h4a⟩
    · obtain ⟨M_s₁, M_b₁, hVs1, hVb1, hSs1, hSb1, h4c⟩ :=
        step_4d_to_4c M_s M_b oPosFirst uPosFirst hVal_Ms hVal_Mb hBase0 h4d
      obtain ⟨M_s₂, M_b₂, hVs2, hVb2, hSs2, hSb2, h4a⟩ :=
        step_4c_to_4a M_s₁ M_b₁ oPosFirst uPosFirst hVs1 hVb1 h4c
      exact ⟨M_s₂, M_b₂, oPosFirst, uPosFirst, hVs2, hVb2,
        Relation.ReflTransGen.trans hStab_s0 (Relation.ReflTransGen.trans hSs1 hSs2),
        Relation.ReflTransGen.trans hStab_b0 (Relation.ReflTransGen.trans hSb1 hSb2), h4a⟩
    · obtain ⟨M_s₁, M_b₁, hVs1, hVb1, hSs1, hSb1, h4b⟩ :=
        step_4e_to_4b M_s M_b oPosFirst uPosFirst hVal_Ms hVal_Mb hBase0 h4e
      obtain ⟨M_s₂, M_b₂, hVs2, hVb2, hSs2, hSb2, h4a⟩ :=
        step_4b_to_4a M_s₁ M_b₁ oPosFirst uPosFirst hVs1 hVb1 h4b
      exact ⟨M_s₂, M_b₂, oPosFirst, uPosFirst, hVs2, hVb2,
        Relation.ReflTransGen.trans hStab_s0 (Relation.ReflTransGen.trans hSs1 hSs2),
        Relation.ReflTransGen.trans hStab_b0 (Relation.ReflTransGen.trans hSb1 hSb2), h4a⟩

  
  
  
  obtain ⟨M_s, M_b, oPosFirst, uPosFirst, hVal_Ms, hVal_Mb, hStab_s, hStab_b, h4a⟩ :=
    reduce_all_to_4a
  rcases h4a with ⟨⟨hDb_len, hNsc, hSign_lt, hPos_n, hPos_n1, hCC_take, hPSC_take, hMidO, hMidU⟩,
    hn, hNF, hFRC, hFSC, pOut_O, pOut_U, hpOutO, hpOutU, hOutNe, hrefOutO, hrefOutU,
    hSigLt, hSigOutO, hSigEndO, hSigOutU, hSigEndU⟩

  let n := M_s.crossings.length
  let D_s := M_s.crossings
  let D_b := M_b.crossings
  let pIn_O := sigmaArcFlat D_s pOut_O
  let pIn_U := sigmaArcFlat D_s pOut_U
  have hPortS := (hPortSpec M_s hVal_Ms hn).2.1
  have hUniqS := (hPortSpec M_s hVal_Ms hn).2.2.1
  have hpO_spec := hPortS pOut_O hpOutO
  have hpU_spec := hPortS pOut_U hpOutU
  let aO := (diagramAllArcsFlat D_s).getD pOut_O 0
  let aU := (diagramAllArcsFlat D_s).getD pOut_U 0
  have haO_mem : aO ∈ Set.Icc 1 (2 * n) := hpO_spec.1
  have hpInO_lt : pIn_O < 4 * n := hpO_spec.2.1
  have hpInO_ne : pIn_O ≠ pOut_O := hpO_spec.2.2.1
  have hpInO_inv : sigmaArcFlat D_s pIn_O = pOut_O := hpO_spec.2.2.2.1
  have hpInO_in : refPortIn D_s pIn_O = true := by
    have h := hpO_spec.2.2.2.2.1; simpa [pIn_O, hrefOutO] using h
  have hpInO_arc : (diagramAllArcsFlat D_s).getD pIn_O 0 = aO := hpO_spec.2.2.2.2.2.1
  have haU_mem : aU ∈ Set.Icc 1 (2 * n) := hpU_spec.1
  have hpInU_lt : pIn_U < 4 * n := hpU_spec.2.1
  have hpInU_ne : pIn_U ≠ pOut_U := hpU_spec.2.2.1
  have hpInU_inv : sigmaArcFlat D_s pIn_U = pOut_U := hpU_spec.2.2.2.1
  have hpInU_in : refPortIn D_s pIn_U = true := by
    have h := hpU_spec.2.2.2.2.1; simpa [pIn_U, hrefOutU] using h
  have hpInU_arc : (diagramAllArcsFlat D_s).getD pIn_U 0 = aU := hpU_spec.2.2.2.2.2.1

  have hInNe : pIn_O ≠ pIn_U := by
    intro heq
    have h := congrArg (sigmaArcFlat D_s) heq
    rw [hpInO_inv, hpInU_inv] at h
    exact hOutNe h
  have hOutO_ne_InU : pOut_O ≠ pIn_U := by
    intro heq; rw [heq, hpInU_in] at hrefOutO; simp at hrefOutO
  have hOutU_ne_InO : pOut_U ≠ pIn_O := by
    intro heq; rw [heq, hpInO_in] at hrefOutU; simp at hrefOutU
  have haO_ne_aU : aO ≠ aU := by
    intro haeq
    have h := (hUniqS pOut_O pOut_U hpOutO hpOutU hOutNe.symm).mp haeq.symm
    exact hOutU_ne_InO h

  
  let σ₁ := Equiv.swap aO (2 * n - 1)
  let σ₂ := Equiv.swap (σ₁ aU) (2 * n)
  let π : ℕ → ℕ := fun x => σ₂ (σ₁ x)
  have hBij1 : Set.BijOn σ₁ (Set.Icc 1 (2 * n)) (Set.Icc 1 (2 * n)) :=
    swap_bijOn (2 * n) aO (2 * n - 1) haO_mem ⟨by omega, by omega⟩
  have hσ1_aU_mem : σ₁ aU ∈ Set.Icc 1 (2 * n) := hBij1.mapsTo haU_mem
  have hBij2 : Set.BijOn σ₂ (Set.Icc 1 (2 * n)) (Set.Icc 1 (2 * n)) :=
    swap_bijOn (2 * n) (σ₁ aU) (2 * n) hσ1_aU_mem ⟨by omega, le_rfl⟩
  have hBijπ : Set.BijOn π (Set.Icc 1 (2 * n)) (Set.Icc 1 (2 * n)) := hBij2.comp hBij1
  have hσ1_aU_ne : σ₁ aU ≠ 2 * n - 1 := by
    intro heq
    have h1 : σ₁ aO = 2 * n - 1 := Equiv.swap_apply_left aO (2 * n - 1)
    exact haO_ne_aU (σ₁.injective (h1.trans heq.symm))
  have hπ_aO : π aO = 2 * n - 1 := by
    dsimp [π, σ₁, σ₂]
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hσ1_aU_ne) (by omega)
  have hπ_aU : π aU = 2 * n := by
    dsimp [π, σ₂]
    exact Equiv.swap_apply_left (σ₁ aU) (2 * n)

  let M₁ : CheckerboardLink := { M_s with crossings := relabelCrossingArcs π D_s }
  obtain ⟨hPerm_M1, _⟩ := hRelabSpec M_s π hVal_Ms hn hBijπ
  have hVal_M1 : IsValidCheckerboardLink M₁ := hPermVal M_s M₁ hVal_Ms hPerm_M1
  have hStab_M1 : CurlStabilizes L_s M₁ :=
    Relation.ReflTransGen.trans hStab_s
      (Relation.ReflTransGen.single ⟨hVal_Ms, hVal_M1, Or.inl hPerm_M1⟩)
  have hM1_len : M₁.crossings.length = n := by simp [M₁, relabelCrossingArcs, D_s, n]
  have hM1_ref : ∀ p : ℕ, refPortIn M₁.crossings p = refPortIn D_s p :=
    refPortIn_congr_all _ _ hM1_len (fun r hr => relabel_sign π D_s r (by simpa [hM1_len] using hr))
  have hEnt1 : entryPortOfArc M₁.crossings (2 * n - 1) = pIn_O := by
    have hcond := entryPort_unique_cond M₁ (2 * n - 1) pIn_O hVal_M1 (by omega)
      (by rw [hM1_len]; exact ⟨by omega, by omega⟩) (by omega)
    have harc : (diagramAllArcsFlat M₁.crossings).getD pIn_O 0 = 2 * n - 1 := by
      rw [relabel_getD π D_s pIn_O hpInO_lt, hpInO_arc, hπ_aO]
    have hin : refPortIn M₁.crossings pIn_O = true := by rw [hM1_ref, hpInO_in]
    rw [harc, hin] at hcond; simp at hcond; exact hcond.symm
  have hEnt2 : entryPortOfArc M₁.crossings (2 * n) = pIn_U := by
    have hcond := entryPort_unique_cond M₁ (2 * n) pIn_U hVal_M1 (by omega)
      (by rw [hM1_len]; exact ⟨by omega, le_rfl⟩) (by omega)
    have harc : (diagramAllArcsFlat M₁.crossings).getD pIn_U 0 = 2 * n := by
      rw [relabel_getD π D_s pIn_U hpInU_lt, hpInU_arc, hπ_aU]
    have hin : refPortIn M₁.crossings pIn_U = true := by rw [hM1_ref, hpInU_in]
    rw [harc, hin] at hcond; simp at hcond; exact hcond.symm

  
  let D₁ := M₁.crossings
  let D' := replaceArcAtEntry D₁ (2 * n - 1) (2 * n + 2)
  let baseCr := replaceArcAtEntry D' (2 * n) (2 * n + 4)
  have hD'_getD : ∀ p < 4 * n,
      (diagramAllArcsFlat D').getD p 0 =
        if p = pIn_O then 2 * n + 2 else (diagramAllArcsFlat D₁).getD p 0 := by
    intro p hp
    have hv := replaceArc_valid M₁ (2 * n - 1) (2 * n + 2) p hVal_M1 (by omega)
      (by rw [hM1_len]; exact ⟨by omega, by omega⟩) (by omega)
    rwa [hEnt1] at hv
  have hBaseCr_step : ∀ p < 4 * n,
      (diagramAllArcsFlat baseCr).getD p 0 =
        if p = pIn_U then 2 * n + 4 else (diagramAllArcsFlat D').getD p 0 := by
    intro p hp
    rw [replaceArc_getD D' (2 * n) (2 * n + 4) p (by rw [replaceArc_len, hM1_len]; exact hp),
      replaceArc_refPortIn]
    have hcond_eq : (((diagramAllArcsFlat D').getD p 0 == 2 * n) && refPortIn D₁ p) =
        decide (p = pIn_U) := by
      rw [hD'_getD p hp]
      by_cases hpO : p = pIn_O
      · subst hpO
        have hne : pIn_O ≠ pIn_U := hInNe
        simp only [↓reduceIte, decide_eq_false hne, Bool.and_eq_false_imp, beq_iff_eq]
        intro h; omega
      · rw [if_neg hpO]
        have hu := entryPort_unique_cond M₁ (2 * n) p hVal_M1 (by omega)
          (by rw [hM1_len]; exact ⟨by omega, le_rfl⟩) (by omega)
        rwa [hEnt2] at hu
    rw [hcond_eq]
    by_cases h : p = pIn_U <;> simp [h]
  have hBaseCr_val : ∀ p < 4 * n,
      (diagramAllArcsFlat baseCr).getD p 0 =
        if p = pIn_U then 2 * n + 4
        else if p = pIn_O then 2 * n + 2
        else π ((diagramAllArcsFlat D_s).getD p 0) := by
    intro p hp
    rw [hBaseCr_step p hp, hD'_getD p hp, relabel_getD π D_s p hp]

  let W₁ := applyR1Add M₁ R1Variant.posRight
  have hVal_W1 : IsValidCheckerboardLink W₁ := hR1Val M₁ hVal_M1 (by omega)
  have hW1_len : W₁.crossings.length = n + 1 := by
    simp [W₁, applyR1Add, replaceArc_len, hM1_len]
  let W₂ := applyR1Add W₁ R1Variant.posRight
  have hVal_W2 : IsValidCheckerboardLink W₂ := hR1Val W₁ hVal_W1 (by omega)
  have hW2_len : W₂.crossings.length = n + 2 := by
    simp [W₂, applyR1Add, replaceArc_len, hW1_len]

  have hPerm_K_W2 : ∀ v : R2Variant,
      (diagramAllArcsFlat (applyR2Add M₁ v).crossings).Perm (diagramAllArcsFlat W₂.crossings) := by
    intro v
    have hp1 : ((2 * n - 1) :: diagramAllArcsFlat D').Perm ((2 * n + 2) :: diagramAllArcsFlat D₁) := by
      apply perm_point_upd (diagramAllArcsFlat D₁) (diagramAllArcsFlat D') pIn_O (2 * n - 1) (2 * n + 2)
      · rw [arcs_len, arcs_len, replaceArc_len]
      · rw [arcs_len, hM1_len]; exact hpInO_lt
      · rw [relabel_getD π D_s pIn_O hpInO_lt, hpInO_arc, hπ_aO]
      · rw [hD'_getD pIn_O hpInO_lt, if_pos rfl]
      · intro p hp hne
        rw [arcs_len, hM1_len] at hp
        rw [hD'_getD p hp, if_neg hne]
    have hp2 : ((2 * n) :: diagramAllArcsFlat baseCr).Perm ((2 * n + 4) :: diagramAllArcsFlat D') := by
      apply perm_point_upd (diagramAllArcsFlat D') (diagramAllArcsFlat baseCr) pIn_U (2 * n) (2 * n + 4)
      · rw [arcs_len, arcs_len, replaceArc_len]
      · rw [arcs_len, replaceArc_len, hM1_len]; exact hpInU_lt
      · rw [hD'_getD pIn_U hpInU_lt, if_neg hInNe.symm, relabel_getD π D_s pIn_U hpInU_lt, hpInU_arc, hπ_aU]
      · rw [hBaseCr_step pIn_U hpInU_lt, if_pos rfl]
      · intro p hp hne
        rw [arcs_len, replaceArc_len, hM1_len] at hp
        rw [hBaseCr_step p hp, if_neg hne]
    let baseW1 := replaceArcAtEntry D₁ (2 * n) (2 * n + 2)
    have hpW1 : ((2 * n) :: diagramAllArcsFlat baseW1).Perm ((2 * n + 2) :: diagramAllArcsFlat D₁) := by
      apply perm_point_upd (diagramAllArcsFlat D₁) (diagramAllArcsFlat baseW1) pIn_U (2 * n) (2 * n + 2)
      · rw [arcs_len, arcs_len, replaceArc_len]
      · rw [arcs_len, hM1_len]; exact hpInU_lt
      · rw [relabel_getD π D_s pIn_U hpInU_lt, hpInU_arc, hπ_aU]
      · have hv := replaceArc_valid M₁ (2 * n) (2 * n + 2) pIn_U hVal_M1 (by omega)
          (by rw [hM1_len]; exact ⟨by omega, le_rfl⟩) (by omega)
        rw [hEnt2, if_pos rfl] at hv; exact hv
      · intro p hp hne
        rw [arcs_len, hM1_len] at hp
        have hv := replaceArc_valid M₁ (2 * n) (2 * n + 2) p hVal_M1 (by omega)
          (by rw [hM1_len]; exact ⟨by omega, le_rfl⟩) (by omega)
        rw [hEnt2, if_neg hne] at hv; exact hv
    let pEntW1 := entryPortOfArc W₁.crossings (2 * (n + 1))
    obtain ⟨hpEntW1_lt, hpEntW1_arc, _⟩ :=
      (hPortSpec W₁ hVal_W1 (by omega)).2.2.2 (2 * (n + 1)) (by rw [hW1_len]; exact ⟨by omega, le_rfl⟩)
    let baseW2 := replaceArcAtEntry W₁.crossings (2 * (n + 1)) (2 * (n + 1) + 2)
    have hpW2 : ((2 * (n + 1)) :: diagramAllArcsFlat baseW2).Perm
        ((2 * (n + 1) + 2) :: diagramAllArcsFlat W₁.crossings) := by
      apply perm_point_upd (diagramAllArcsFlat W₁.crossings) (diagramAllArcsFlat baseW2)
        pEntW1 (2 * (n + 1)) (2 * (n + 1) + 2)
      · rw [arcs_len, arcs_len, replaceArc_len]
      · rw [arcs_len]; exact hpEntW1_lt
      · exact hpEntW1_arc
      · have hv := replaceArc_valid W₁ (2 * (n + 1)) (2 * (n + 1) + 2) pEntW1 hVal_W1
          (by omega) (by rw [hW1_len]; exact ⟨by omega, le_rfl⟩) hpEntW1_lt
        rw [if_pos rfl] at hv; exact hv
      · intro p hp hne
        rw [arcs_len] at hp
        have hv := replaceArc_valid W₁ (2 * (n + 1)) (2 * (n + 1) + 2) p hVal_W1
          (by omega) (by rw [hW1_len]; exact ⟨by omega, le_rfl⟩) hp
        rw [if_neg hne] at hv; exact hv
    have hW1_arcs : diagramAllArcsFlat W₁.crossings =
        diagramAllArcsFlat baseW1 ++ [2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n] := by
      dsimp [W₁, applyR1Add, baseW1, D₁]
      rw [hM1_len, arcs_append]
      rfl
    have hW2_arcs : diagramAllArcsFlat W₂.crossings =
        diagramAllArcsFlat baseW2 ++
          [2 * (n + 1) + 1, 2 * (n + 1) + 1, 2 * (n + 1) + 2, 2 * (n + 1)] := by
      dsimp [W₂, applyR1Add, baseW2]
      rw [hW1_len, arcs_append]
      rfl
    rw [List.perm_iff_count]
    intro a
    have h2n2 : 2 * (n + 1) = 2 * n + 2 := by omega
    have h2n3 : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
    have h2n4 : 2 * (n + 1) + 2 = 2 * n + 4 := by omega
    rw [h2n4, h2n2] at hpW2
    rw [h2n3, h2n4, h2n2] at hW2_arcs
    have hc1 := hp1.count_eq a
    have hc2 := hp2.count_eq a
    have hc3 := hpW1.count_eq a
    have hc4 := hpW2.count_eq a
    rw [hW1_arcs] at hc4
    rw [hW2_arcs]
    cases v <;>
      (dsimp [applyR2Add];
       rw [hM1_len, arcs_append];
       change List.count a (diagramAllArcsFlat baseCr ++ _) = _;
       simp only [diagramAllArcsFlat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
         List.count_append, List.count_cons, List.count_nil, beq_iff_eq] at hc1 hc2 hc3 hc4 ⊢;
       omega)

  
  have hPortB := (hPortSpec M_b hVal_Mb (by omega)).2.1
  have hCB1_b := hVal_Mb.2.2.2.2.2.1
  have hPSC_sig_b := hVal_Mb.2.2.2.2.2.2.2.1
  have hPSC_opp_b := hVal_Mb.2.2.2.2.2.2.2.2.1
  let cR1 := M_s.cornerColor.getD pIn_O false
  let cR2 := M_s.cornerColor.getD pIn_U false
  let α₁ := M_s.portSurfComp.getD pIn_O 0
  let α₂ := M_s.portSurfComp.getD pIn_U 0
  have hMb_cc_inO : M_b.cornerColor.getD pIn_O false = cR1 := by
    dsimp [cR1]; rw [← hCC_take, getD_take _ false (4 * n) pIn_O hpInO_lt]
  have hMb_cc_inU : M_b.cornerColor.getD pIn_U false = cR2 := by
    dsimp [cR2]; rw [← hCC_take, getD_take _ false (4 * n) pIn_U hpInU_lt]
  have hMb_psc_inO : M_b.portSurfComp.getD pIn_O 0 = α₁ := by
    dsimp [α₁]; rw [← hPSC_take, getD_take _ 0 (4 * n) pIn_O hpInO_lt]
  have hMb_psc_inU : M_b.portSurfComp.getD pIn_U 0 = α₂ := by
    dsimp [α₂]; rw [← hPSC_take, getD_take _ 0 (4 * n) pIn_U hpInU_lt]

  let c_n := M_b.cornerColor.getD (4 * n) false
  let c_n1 := M_b.cornerColor.getD (4 * n + 4) false
  have hMb_cc_0 : M_b.cornerColor.getD (4 * n) false = c_n := rfl
  have hMb_cc_1 : M_b.cornerColor.getD (4 * n + 1) false = !c_n := by
    have h := hCB1_b n (by omega) 0 (by omega)
    rw [show 4 * n + (0 + 1) % 4 = 4 * n + 1 by omega, show 4 * n + 0 = 4 * n by omega, hMb_cc_0] at h
    exact h
  have hMb_cc_2 : M_b.cornerColor.getD (4 * n + 2) false = c_n := by
    have h := hCB1_b n (by omega) 1 (by omega)
    rw [show 4 * n + (1 + 1) % 4 = 4 * n + 2 by omega, hMb_cc_1, Bool.not_not] at h
    exact h
  have hMb_cc_3 : M_b.cornerColor.getD (4 * n + 3) false = !c_n := by
    have h := hCB1_b n (by omega) 2 (by omega)
    rw [show 4 * n + (2 + 1) % 4 = 4 * n + 3 by omega, hMb_cc_2] at h
    exact h
  have hMb_cc_4 : M_b.cornerColor.getD (4 * n + 4) false = c_n1 := rfl
  have hMb_cc_5 : M_b.cornerColor.getD (4 * n + 5) false = !c_n1 := by
    have h := hCB1_b (n + 1) (by omega) 0 (by omega)
    have h4 : 4 * (n + 1) = 4 * n + 4 := by omega
    have h5 : 4 * (n + 1) + (0 + 1) % 4 = 4 * n + 5 := by omega
    rw [h5, h4] at h; exact h
  have hMb_cc_6 : M_b.cornerColor.getD (4 * n + 6) false = c_n1 := by
    have h := hCB1_b (n + 1) (by omega) 1 (by omega)
    have h5 : 4 * (n + 1) + 1 = 4 * n + 5 := by omega
    have h6 : 4 * (n + 1) + (1 + 1) % 4 = 4 * n + 6 := by omega
    rw [h6, h5, hMb_cc_5, Bool.not_not] at h; exact h
  have hMb_cc_7 : M_b.cornerColor.getD (4 * n + 7) false = !c_n1 := by
    have h := hCB1_b (n + 1) (by omega) 2 (by omega)
    have h6 : 4 * (n + 1) + 2 = 4 * n + 6 := by omega
    have h7 : 4 * (n + 1) + (2 + 1) % 4 = 4 * n + 7 := by omega
    rw [h7, h6, hMb_cc_6] at h; exact h

  have hMs_cc_len : M_s.cornerColor.length = 4 * n := hVal_Ms.2.1
  have hMb_cc_len : M_b.cornerColor.length = 4 * (n + 2) := by rw [hVal_Mb.2.1, hDb_len]
  have hMs_psc_len : M_s.portSurfComp.length = 4 * n := hVal_Ms.2.2.2.1
  have hMb_psc_len : M_b.portSurfComp.length = 4 * (n + 2) := by rw [hVal_Mb.2.2.2.1, hDb_len]

  have hMb_cc_decomp : M_b.cornerColor =
      M₁.cornerColor ++ [c_n, !c_n, c_n, !c_n, c_n1, !c_n1, c_n1, !c_n1] := by
    have hM1_cc : M₁.cornerColor = M_s.cornerColor := rfl
    rw [hM1_cc]
    apply List.ext_getElem (by rw [hMb_cc_len, List.length_append, hMs_cc_len]; simp; omega)
    intro p hp1 hp2
    rw [← List.getD_eq_getElem _ false hp1, ← List.getD_eq_getElem _ false hp2]
    by_cases hp4n : p < 4 * n
    · rw [getD_append_left _ _ false p (by rw [hMs_cc_len]; exact hp4n),
        ← hCC_take, getD_take _ false (4 * n) p hp4n]
    · rw [getD_append_right _ _ false p (by rw [hMs_cc_len]; omega), hMs_cc_len]
      have hp_lt : p < 4 * (n + 2) := by omega
      rcases (show p - 4 * n = 0 ∨ p - 4 * n = 1 ∨ p - 4 * n = 2 ∨ p - 4 * n = 3 ∨
          p - 4 * n = 4 ∨ p - 4 * n = 5 ∨ p - 4 * n = 6 ∨ p - 4 * n = 7 by omega) with
        h | h | h | h | h | h | h | h
      · have hp_eq : p = 4 * n := by omega
        rw [h, hp_eq, hMb_cc_0]; rfl
      · have hp_eq : p = 4 * n + 1 := by omega
        rw [h, hp_eq, hMb_cc_1]; rfl
      · have hp_eq : p = 4 * n + 2 := by omega
        rw [h, hp_eq, hMb_cc_2]; rfl
      · have hp_eq : p = 4 * n + 3 := by omega
        rw [h, hp_eq, hMb_cc_3]; rfl
      · have hp_eq : p = 4 * n + 4 := by omega
        rw [h, hp_eq, hMb_cc_4]; rfl
      · have hp_eq : p = 4 * n + 5 := by omega
        rw [h, hp_eq, hMb_cc_5]; rfl
      · have hp_eq : p = 4 * n + 6 := by omega
        rw [h, hp_eq, hMb_cc_6]; rfl
      · have hp_eq : p = 4 * n + 7 := by omega
        rw [h, hp_eq, hMb_cc_7]; rfl

  have hMb_psc_decomp : M_b.portSurfComp =
      M₁.portSurfComp ++ [α₂, α₁, α₂, α₁, α₂, α₁, α₂, α₁] := by
    have h02 : M_b.portSurfComp.getD (4 * n + 2) 0 = M_b.portSurfComp.getD (4 * n) 0 :=
      hPSC_opp_b n (by omega) 0 (by omega)
    have h13 : M_b.portSurfComp.getD (4 * n + 3) 0 = M_b.portSurfComp.getD (4 * n + 1) 0 :=
      hPSC_opp_b n (by omega) 1 (by omega)
    have h46 : M_b.portSurfComp.getD (4 * n + 6) 0 = M_b.portSurfComp.getD (4 * n + 4) 0 := by
      simpa [show 4 * (n + 1) + 2 = 4 * n + 6 by omega, show 4 * (n + 1) = 4 * n + 4 by omega]
        using hPSC_opp_b (n + 1) (by omega) 0 (by omega)
    have h57 : M_b.portSurfComp.getD (4 * n + 7) 0 = M_b.portSurfComp.getD (4 * n + 5) 0 := by
      simpa [show 4 * (n + 1) + 3 = 4 * n + 7 by omega, show 4 * (n + 1) + 1 = 4 * n + 5 by omega]
        using hPSC_opp_b (n + 1) (by omega) 1 (by omega)
    have hOdd : M_b.portSurfComp.getD (4 * n + 1) 0 = α₁ ∧
        M_b.portSurfComp.getD (4 * n + 3) 0 = α₁ ∧
        M_b.portSurfComp.getD (4 * n + 5) 0 = α₁ ∧
        M_b.portSurfComp.getD (4 * n + 7) 0 = α₁ := by
      cases oPosFirst
      · dsimp [bigonPortO] at hMidO hSigEndO
        have hs1 := hPSC_sig_b (4 * n + 1) (by omega)
        have hs7 := hPSC_sig_b (4 * n + 7) (by omega)
        rw [hSigEndO, hMb_psc_inO] at hs1
        rw [hMidO] at hs7
        refine ⟨hs1.symm, h13.trans hs1.symm, ?_, ?_⟩
        · exact h57.symm.trans (hs7.symm.trans (h13.trans hs1.symm))
        · exact hs7.symm.trans (h13.trans hs1.symm)
      · dsimp [bigonPortO] at hMidO hSigEndO
        have hs7 := hPSC_sig_b (4 * n + 7) (by omega)
        have hs1 := hPSC_sig_b (4 * n + 1) (by omega)
        rw [hSigEndO, hMb_psc_inO] at hs7
        rw [hMidO] at hs1
        have h5 : M_b.portSurfComp.getD (4 * n + 5) 0 = α₁ := h57.symm.trans hs7.symm
        exact ⟨hs1.symm.trans h5, h13.trans (hs1.symm.trans h5), h5, hs7.symm⟩
    have hEven : M_b.portSurfComp.getD (4 * n) 0 = α₂ ∧
        M_b.portSurfComp.getD (4 * n + 2) 0 = α₂ ∧
        M_b.portSurfComp.getD (4 * n + 4) 0 = α₂ ∧
        M_b.portSurfComp.getD (4 * n + 6) 0 = α₂ := by
      cases uPosFirst
      · dsimp [bigonPortU] at hMidU hSigEndU
        have hs2 := hPSC_sig_b (4 * n + 2) (by omega)
        have hs6 := hPSC_sig_b (4 * n + 6) (by omega)
        rw [hSigEndU, hMb_psc_inU] at hs2
        rw [hMidU] at hs6
        have h0 : M_b.portSurfComp.getD (4 * n) 0 = α₂ := h02.symm.trans hs2.symm
        exact ⟨h0, hs2.symm, h46.symm.trans (hs6.symm.trans h0), hs6.symm.trans h0⟩
      · dsimp [bigonPortU] at hMidU hSigEndU
        have hs6 := hPSC_sig_b (4 * n + 6) (by omega)
        have hs2 := hPSC_sig_b (4 * n + 2) (by omega)
        rw [hSigEndU, hMb_psc_inU] at hs6
        rw [hMidU] at hs2
        have h4 : M_b.portSurfComp.getD (4 * n + 4) 0 = α₂ := h46.symm.trans hs6.symm
        exact ⟨h02.symm.trans (hs2.symm.trans h4), hs2.symm.trans h4, h4, hs6.symm⟩
    have hM1_psc : M₁.portSurfComp = M_s.portSurfComp := rfl
    rw [hM1_psc]
    apply List.ext_getElem (by rw [hMb_psc_len, List.length_append, hMs_psc_len]; simp; omega)
    intro p hp1 hp2
    rw [← List.getD_eq_getElem _ 0 hp1, ← List.getD_eq_getElem _ 0 hp2]
    by_cases hp4n : p < 4 * n
    · rw [getD_append_left _ _ 0 p (by rw [hMs_psc_len]; exact hp4n),
        ← hPSC_take, getD_take _ 0 (4 * n) p hp4n]
    · rw [getD_append_right _ _ 0 p (by rw [hMs_psc_len]; omega), hMs_psc_len]
      rcases (show p - 4 * n = 0 ∨ p - 4 * n = 1 ∨ p - 4 * n = 2 ∨ p - 4 * n = 3 ∨
          p - 4 * n = 4 ∨ p - 4 * n = 5 ∨ p - 4 * n = 6 ∨ p - 4 * n = 7 by omega) with
        h | h | h | h | h | h | h | h
      · rw [h, show p = 4 * n by omega, hEven.1]; rfl
      · rw [h, show p = 4 * n + 1 by omega, hOdd.1]; rfl
      · rw [h, show p = 4 * n + 2 by omega, hEven.2.1]; rfl
      · rw [h, show p = 4 * n + 3 by omega, hOdd.2.1]; rfl
      · rw [h, show p = 4 * n + 4 by omega, hEven.2.2.1]; rfl
      · rw [h, show p = 4 * n + 5 by omega, hOdd.2.2.1]; rfl
      · rw [h, show p = 4 * n + 6 by omega, hEven.2.2.2]; rfl
      · rw [h, show p = 4 * n + 7 by omega, hOdd.2.2.2]; rfl

  
  have arcs_K_lt : ∀ (v : R2Variant) (p : ℕ), p < 4 * n →
      (diagramAllArcsFlat (applyR2Add M₁ v).crossings).getD p 0 =
        if p = pIn_U then 2 * n + 4
        else if p = pIn_O then 2 * n + 2
        else π ((diagramAllArcsFlat D_s).getD p 0) := by
    intro v p hp
    have hlen_base : (diagramAllArcsFlat baseCr).length = 4 * n := by
      rw [arcs_len, replaceArc_len, replaceArc_len, hM1_len]
    have hcr : (applyR2Add M₁ v).crossings = baseCr ++
        match v with
        | R2Variant.antiLeft =>
            [(2 * n + 3, 2 * n + 1, 2 * n + 4, 2 * n - 1, true),
             (2 * n, 2 * n + 1, 2 * n + 3, 2 * n + 2, false)]
        | R2Variant.antiRight =>
            [(2 * n, 2 * n + 2, 2 * n + 3, 2 * n + 1, true),
             (2 * n + 3, 2 * n - 1, 2 * n + 4, 2 * n + 1, false)]
        | R2Variant.coPosNeg =>
            [(2 * n, 2 * n + 1, 2 * n + 3, 2 * n - 1, true),
             (2 * n + 3, 2 * n + 1, 2 * n + 4, 2 * n + 2, false)]
        | R2Variant.coNegPos =>
            [(2 * n, 2 * n - 1, 2 * n + 3, 2 * n + 1, false),
             (2 * n + 3, 2 * n + 2, 2 * n + 4, 2 * n + 1, true)] := by
      cases v <;> (dsimp [applyR2Add, baseCr, D', D₁]; rw [hM1_len])
    rw [hcr, arcs_append, getD_append_left _ _ 0 p (by rw [hlen_base]; exact hp)]
    exact hBaseCr_val p hp

  have arcs_K_base_match : ∀ (v : R2Variant) (p : ℕ),
      p < 4 * n → p ∉ [pOut_O, pIn_O, pOut_U, pIn_U] →
      (diagramAllArcsFlat (applyR2Add M₁ v).crossings).getD (sigmaArcFlat D_s p) 0 =
        (diagramAllArcsFlat (applyR2Add M₁ v).crossings).getD p 0 := by
    intro v p hp hnotmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotmem
    rcases hnotmem with ⟨hne_oO, hne_iO, hne_oU, hne_iU⟩
    let q := sigmaArcFlat D_s p
    have hps := hPortS p hp
    have hq_lt : q < 4 * n := hps.2.1
    have hq_inv : sigmaArcFlat D_s q = p := hps.2.2.2.1
    have hq_ne_iO : q ≠ pIn_O := by
      intro heq; apply hne_oO; rw [← hq_inv, heq, hpInO_inv]
    have hq_ne_iU : q ≠ pIn_U := by
      intro heq; apply hne_oU; rw [← hq_inv, heq, hpInU_inv]
    rw [arcs_K_lt v q hq_lt, arcs_K_lt v p hp,
      if_neg hq_ne_iU, if_neg hq_ne_iO, if_neg hne_iU, if_neg hne_iO,
      hps.2.2.2.2.2.1]

  have arcs_K_4 : ∀ v : R2Variant,
      (diagramAllArcsFlat (applyR2Add M₁ v).crossings).getD pOut_O 0 = 2 * n - 1 ∧
      (diagramAllArcsFlat (applyR2Add M₁ v).crossings).getD pIn_O 0 = 2 * n + 2 ∧
      (diagramAllArcsFlat (applyR2Add M₁ v).crossings).getD pOut_U 0 = 2 * n ∧
      (diagramAllArcsFlat (applyR2Add M₁ v).crossings).getD pIn_U 0 = 2 * n + 4 := by
    intro v
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [arcs_K_lt v pOut_O hpOutO, if_neg hOutO_ne_InU, if_neg hpInO_ne.symm]; exact hπ_aO
    · rw [arcs_K_lt v pIn_O hpInO_lt, if_neg hInNe, if_pos rfl]
    · rw [arcs_K_lt v pOut_U hpOutU, if_neg hpInU_ne.symm, if_neg hOutU_ne_InO]; exact hπ_aU
    · rw [arcs_K_lt v pIn_U hpInU_lt, if_pos rfl]

  have sig_b_inv : ∀ x < 4 * (n + 2), sigmaArcFlat D_b (sigmaArcFlat D_b x) = x :=
    fun x hx => (hPortB x (by simpa [hDb_len] using hx)).2.2.2.1
  have sig_b_symm : ∀ {y x : ℕ}, y < 4 * (n + 2) → sigmaArcFlat D_b y = x → sigmaArcFlat D_b x = y := by
    intro y x hy h; rw [← h]; exact sig_b_inv y hy

  
  cases oPosFirst <;> cases uPosFirst
  · 
    
    
    dsimp [bigonPortO] at hMidO hSigOutO hSigEndO
    dsimp [bigonPortU] at hMidU hSigOutU hSigEndU
    let v := R2Variant.coNegPos
    let K := applyR2Add M₁ v
    have hc_2 : M_b.cornerColor.getD (4 * n + 2) false = !cR2 := by
      have h := (hPortB (4 * n + 2) (by omega)).2.2.2.2.2.2
      rw [hSigEndU, hMb_cc_inU] at h
      exact (Bool.not_inj_iff.mp (by simpa using h.symm))
    have hc_n_val : c_n = !cR2 := hMb_cc_2.symm.trans hc_2
    have hc_6 : M_b.cornerColor.getD (4 * n + 6) false = cR2 := by
      have h := (hPortB (4 * n + 6) (by omega)).2.2.2.2.2.2
      rw [hMidU, hMb_cc_0, hc_n_val] at h
      exact (Bool.not_inj_iff.mp h).symm
    have hc_n1_val : c_n1 = cR2 := hMb_cc_6.symm.trans hc_6
    have hc_compat : cR1 = !cR2 := by
      have h := (hPortB (4 * n + 1) (by omega)).2.2.2.2.2.2
      rw [hSigEndO, hMb_cc_inO, hMb_cc_1, hc_n_val, Bool.not_not] at h
      exact h
    have hCompat : r2ColorsCompatible M₁ v := by
      dsimp [r2ColorsCompatible, v]
      rw [hM1_len, hEnt1, hEnt2]
      exact hc_compat

    
    let j₀ : Fin M_b.crossings.length := ⟨n, by omega⟩
    let j₁ : Fin M_b.crossings.length := ⟨n + 1, by omega⟩
    have hj01 : j₀ ≠ j₁ := by intro h; have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
    let π_sw : Equiv.Perm (Fin M_b.crossings.length) := Equiv.swap j₀ j₁
    let M_b_ord := permuteCrossingsLink M_b π_sw
    obtain ⟨hPerm_ord, hSig_ord⟩ := hPermCrSpec M_b π_sw hVal_Mb
    have hVal_ord : IsValidCheckerboardLink M_b_ord := hPermVal M_b M_b_ord hVal_Mb hPerm_ord
    have hOrd_len : M_b_ord.crossings.length = n + 2 := by
      simp [M_b_ord, permuteCrossingsLink, hDb_len, n]
    have hπsw_lt : ∀ (r : Fin M_b.crossings.length), r.val < n → (π_sw r).val = r.val := by
      intro r hr
      have h0 : r ≠ j₀ := by intro h; have := congrArg Fin.val h; dsimp [j₀] at this; omega
      have h1 : r ≠ j₁ := by intro h; have := congrArg Fin.val h; dsimp [j₁] at this; omega
      dsimp [π_sw]; rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
    have hπsw_0 : (π_sw j₀).val = n + 1 := by dsimp [π_sw]; rw [Equiv.swap_apply_left]
    have hπsw_1 : (π_sw j₁).val = n := by dsimp [π_sw]; rw [Equiv.swap_apply_right]
    have hπsw_symm : π_sw.symm = π_sw := by
      apply Equiv.ext; intro x
      suffices h : π_sw (π_sw x) = x by
        have h' := congrArg π_sw.symm h
        rw [π_sw.symm_apply_apply] at h'
        exact h'.symm
      dsimp [π_sw]
      by_cases hx0 : x = j₀
      · subst hx0; rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      · by_cases hx1 : x = j₁
        · subst hx1; rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
        · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1, Equiv.swap_apply_of_ne_of_ne hx0 hx1]

    let swPort : ℕ → ℕ := fun u =>
      if u < 4 * n then u else if u < 4 * (n + 1) then u + 4 else u - 4
    have hsw_port : ∀ u < 4 * (n + 2), ∀ hu : u / 4 < M_b.crossings.length,
        4 * (π_sw ⟨u / 4, hu⟩).val + u % 4 = swPort u := by
      intro u hu_lt hu
      by_cases h1 : u < 4 * n
      · rw [hπsw_lt ⟨u / 4, hu⟩ (by dsimp; omega)]
        dsimp [swPort]; rw [if_pos h1]; omega
      · by_cases h2 : u < 4 * (n + 1)
        · have heq : (⟨u / 4, hu⟩ : Fin M_b.crossings.length) = j₀ := by
            apply Fin.ext; dsimp [j₀]; omega
          rw [heq, hπsw_0]; dsimp [swPort]; rw [if_neg h1, if_pos h2]; omega
        · have heq : (⟨u / 4, hu⟩ : Fin M_b.crossings.length) = j₁ := by
            apply Fin.ext; dsimp [j₁]; omega
          rw [heq, hπsw_1]; dsimp [swPort]; rw [if_neg h1, if_neg h2]; omega
    have hOrd_sig : ∀ p < 4 * (n + 2),
        sigmaArcFlat M_b_ord.crossings p = swPort (sigmaArcFlat D_b (swPort p)) := by
      intro p hp
      have hp_div : p / 4 < M_b.crossings.length := by omega
      let rp : Fin M_b.crossings.length := ⟨p / 4, hp_div⟩
      obtain ⟨hq, hseq⟩ := hSig_ord rp (p % 4) (by omega)
      have h_lhs : 4 * rp.val + p % 4 = p := by dsimp [rp]; omega
      have h_arg : 4 * (π_sw rp).val + p % 4 = swPort p := hsw_port p hp hp_div
      rw [h_lhs, hπsw_symm] at hseq
      revert hq hseq
      rw [h_arg]
      intro hq hseq
      rw [hseq]
      have hsig_lt : sigmaArcFlat D_b (swPort p) < 4 * (n + 2) := by
        have hsw_lt : swPort p < 4 * (n + 2) := by dsimp [swPort]; split_ifs <;> omega
        simpa [hDb_len] using (hPortB (swPort p) (by simpa [hDb_len] using hsw_lt)).2.1
      exact hsw_port _ hsig_lt hq

    have hK_len : K.crossings.length = n + 2 := by
      dsimp [K, applyR2Add, v]; rw [List.length_append, replaceArc_len, replaceArc_len, hM1_len]; rfl
    have hK_tail : ∀ k < 8,
        (diagramAllArcsFlat K.crossings).getD (4 * n + k) 0 =
          ([2 * n, 2 * n - 1, 2 * n + 3, 2 * n + 1, 2 * n + 3, 2 * n + 2, 2 * n + 4, 2 * n + 1] : List ℕ).getD k 0 := by
      intro k hk
      dsimp [K, applyR2Add, v]
      rw [hM1_len, arcs_append]
      have hlen_b : (diagramAllArcsFlat baseCr).length = 4 * n := by
        rw [arcs_len, replaceArc_len, replaceArc_len, hM1_len]
      change (diagramAllArcsFlat baseCr ++ _).getD (4 * n + k) 0 = _
      rw [getD_append_right _ _ 0 (4 * n + k) (by rw [hlen_b]; omega), hlen_b]
      simp [diagramAllArcsFlat]
    have hK_tail0 : (diagramAllArcsFlat K.crossings).getD (4 * n) 0 = 2 * n := by
      simpa using hK_tail 0 (by omega)
    have ⟨hK_oO, hK_iO, hK_oU, hK_iU⟩ := arcs_K_4 v

    have hSign_ord : ∀ r < n + 2,
        crossingIsPos (K.crossings.getD r (0, 0, 0, 0, true)) =
          crossingIsPos (M_b_ord.crossings.getD r (0, 0, 0, 0, true)) := by
      intro r hr
      have hOrd_get : M_b_ord.crossings.getD r (0, 0, 0, 0, true) =
          M_b.crossings.getD (π_sw ⟨r, by omega⟩).val (0, 0, 0, 0, true) := by
        dsimp [M_b_ord, permuteCrossingsLink]
        rw [getD_ofFn _ _ r (by omega), List.getD_eq_getElem _ _ (π_sw ⟨r, by omega⟩).isLt]
      rw [hOrd_get]
      dsimp [K, applyR2Add, v]
      rw [hM1_len]
      change crossingIsPos ((baseCr ++ _).getD r (0, 0, 0, 0, true)) = _
      have hbase_len : baseCr.length = n := by rw [replaceArc_len, replaceArc_len, hM1_len]
      by_cases hrn : r < n
      · rw [getD_append_left _ _ _ r (by rw [hbase_len]; exact hrn),
          replaceArc_sign _ _ _ r (by rw [replaceArc_len, hM1_len]; exact hrn),
          replaceArc_sign _ _ _ r (by rw [hM1_len]; exact hrn),
          relabel_sign π D_s r hrn,
          hπsw_lt ⟨r, by omega⟩ hrn, hSign_lt r hrn]
      · rcases (show r = n ∨ r = n + 1 by omega) with rfl | rfl
        · rw [getD_append_right _ _ _ n (by rw [hbase_len]), hbase_len]
          have heq : (⟨n, _⟩ : Fin M_b.crossings.length) = j₀ := rfl
          rw [heq, hπsw_0]
          simpa [crossingIsPos] using hPos_n1.symm
        · rw [getD_append_right _ _ _ (n + 1) (by rw [hbase_len]; omega), hbase_len]
          have heq : (⟨n + 1, _⟩ : Fin M_b.crossings.length) = j₁ := rfl
          rw [heq, hπsw_1]
          simpa [crossingIsPos] using hPos_n.symm

    have hCC_ord : K.cornerColor = M_b_ord.cornerColor := by
      have hK_cc : K.cornerColor =
          M₁.cornerColor ++ [cR2, !cR2, cR2, !cR2, !cR2, cR2, !cR2, cR2] := by
        dsimp [K, applyR2Add, v]; rw [hM1_len, hEnt2]
      rw [hK_cc]
      apply List.ext_getElem (by
        rw [List.length_append, hVal_M1.2.1, hM1_len, hVal_ord.2.1, hOrd_len]; simp; omega)
      intro p hp1 hp2
      have hp_lt : p < 4 * (n + 2) := by rw [hVal_ord.2.1, hOrd_len] at hp2; exact hp2
      rw [← List.getD_eq_getElem _ false hp1, ← List.getD_eq_getElem _ false hp2]
      dsimp [M_b_ord, permuteCrossingsLink]
      rw [getD_map_range (4 * M_b.crossings.length) _ false p (by omega)]
      have hp_div : p / 4 < M_b.crossings.length := by omega
      rw [dif_pos hp_div, hsw_port p hp_lt hp_div, hMb_cc_decomp, hc_n_val, hc_n1_val]
      simp only [Bool.not_not]
      have hM1_cc_len : M₁.cornerColor.length = 4 * n := by rw [hVal_M1.2.1, hM1_len]
      by_cases hp4n : p < 4 * n
      · have hsw : swPort p = p := by dsimp [swPort]; rw [if_pos hp4n]
        rw [hsw, getD_append_left _ _ false p (by rw [hM1_cc_len]; exact hp4n),
          getD_append_left _ _ false p (by rw [hM1_cc_len]; exact hp4n)]
      · rw [getD_append_right _ _ false p (by rw [hM1_cc_len]; omega)]
        have hsw_ge : 4 * n ≤ swPort p := by dsimp [swPort]; split_ifs <;> omega
        rw [getD_append_right _ _ false (swPort p) (by rw [hM1_cc_len]; exact hsw_ge), hM1_cc_len]
        rcases (show p = 4 * n ∨ p = 4 * n + 1 ∨ p = 4 * n + 2 ∨ p = 4 * n + 3 ∨
            p = 4 * n + 4 ∨ p = 4 * n + 5 ∨ p = 4 * n + 6 ∨ p = 4 * n + 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp [swPort]; split_ifs <;> try omega) <;>
          (try simp only [Nat.sub_self, Nat.add_sub_cancel_left]) <;>
          (try rw [show 4 * n + 1 + 4 - 4 * n = 5 by omega]) <;>
          (try rw [show 4 * n + 2 + 4 - 4 * n = 6 by omega]) <;>
          (try rw [show 4 * n + 3 + 4 - 4 * n = 7 by omega]) <;>
          (try rw [show 4 * n + 4 - 4 - 4 * n = 0 by omega]) <;>
          (try rw [show 4 * n + 5 - 4 - 4 * n = 1 by omega]) <;>
          (try rw [show 4 * n + 6 - 4 - 4 * n = 2 by omega]) <;>
          (try rw [show 4 * n + 7 - 4 - 4 * n = 3 by omega]) <;> rfl

    have hPSC_ord : K.portSurfComp = M_b_ord.portSurfComp := by
      have hK_psc : K.portSurfComp =
          M₁.portSurfComp ++ [α₂, α₁, α₂, α₁, α₂, α₁, α₂, α₁] := by
        dsimp [K, applyR2Add, v]; rw [hM1_len, hEnt1, hEnt2]
      rw [hK_psc]
      apply List.ext_getElem (by
        rw [List.length_append, hVal_M1.2.2.2.1, hM1_len, hVal_ord.2.2.2.1, hOrd_len]; simp; omega)
      intro p hp1 hp2
      have hp_lt : p < 4 * (n + 2) := by rw [hVal_ord.2.2.2.1, hOrd_len] at hp2; exact hp2
      rw [← List.getD_eq_getElem _ 0 hp1, ← List.getD_eq_getElem _ 0 hp2]
      dsimp [M_b_ord, permuteCrossingsLink]
      rw [getD_map_range (4 * M_b.crossings.length) _ 0 p (by omega)]
      have hp_div : p / 4 < M_b.crossings.length := by omega
      rw [dif_pos hp_div, hsw_port p hp_lt hp_div, hMb_psc_decomp]
      have hM1_psc_len : M₁.portSurfComp.length = 4 * n := by rw [hVal_M1.2.2.2.1, hM1_len]
      by_cases hp4n : p < 4 * n
      · have hsw : swPort p = p := by dsimp [swPort]; rw [if_pos hp4n]
        rw [hsw]
      · rw [getD_append_right _ _ 0 p (by rw [hM1_psc_len]; omega)]
        have hsw_ge : 4 * n ≤ swPort p := by dsimp [swPort]; split_ifs <;> omega
        rw [getD_append_right _ _ 0 (swPort p) (by rw [hM1_psc_len]; exact hsw_ge), hM1_psc_len]
        rcases (show p = 4 * n ∨ p = 4 * n + 1 ∨ p = 4 * n + 2 ∨ p = 4 * n + 3 ∨
            p = 4 * n + 4 ∨ p = 4 * n + 5 ∨ p = 4 * n + 6 ∨ p = 4 * n + 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp [swPort]; split_ifs <;> try omega) <;>
          (try simp only [Nat.sub_self, Nat.add_sub_cancel_left]) <;>
          (try rw [show 4 * n + 1 + 4 - 4 * n = 5 by omega]) <;>
          (try rw [show 4 * n + 2 + 4 - 4 * n = 6 by omega]) <;>
          (try rw [show 4 * n + 3 + 4 - 4 * n = 7 by omega]) <;>
          (try rw [show 4 * n + 4 - 4 - 4 * n = 0 by omega]) <;>
          (try rw [show 4 * n + 5 - 4 - 4 * n = 1 by omega]) <;>
          (try rw [show 4 * n + 6 - 4 - 4 * n = 2 by omega]) <;>
          (try rw [show 4 * n + 7 - 4 - 4 * n = 3 by omega]) <;> rfl

    have hArcMatch_ord : ∀ p < 4 * (n + 2),
        (diagramAllArcsFlat K.crossings).getD (sigmaArcFlat M_b_ord.crossings p) 0 =
          (diagramAllArcsFlat K.crossings).getD p 0 := by
      intro p hp
      rw [hOrd_sig p hp]
      by_cases hp4n : p < 4 * n
      · have hsw_p : swPort p = p := by dsimp [swPort]; rw [if_pos hp4n]
        rw [hsw_p]
        by_cases hm : p ∈ [pOut_O, pIn_O, pOut_U, pIn_U]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · rw [hSigOutO]
            have hsw : swPort (4 * n + 5) = 4 * n + 1 := by dsimp [swPort]; split_ifs <;> omega
            rw [hsw, hK_tail 1 (by omega), hK_oO]; rfl
          · have hrev : sigmaArcFlat D_b pIn_O = 4 * n + 1 := sig_b_symm (by omega) hSigEndO
            rw [hrev]
            have hsw : swPort (4 * n + 1) = 4 * n + 5 := by dsimp [swPort]; split_ifs <;> omega
            rw [hsw, hK_tail 5 (by omega), hK_iO]; rfl
          · rw [hSigOutU]
            have hsw : swPort (4 * n + 4) = 4 * n := by dsimp [swPort]; split_ifs <;> omega
            rw [hsw, hK_tail0, hK_oU]
          · have hrev : sigmaArcFlat D_b pIn_U = 4 * n + 2 := sig_b_symm (by omega) hSigEndU
            rw [hrev]
            have hsw : swPort (4 * n + 2) = 4 * n + 6 := by dsimp [swPort]; split_ifs <;> omega
            rw [hsw, hK_tail 6 (by omega), hK_iU]; rfl
        · rw [hSigLt p hp4n hm]
          have hsig_s : sigmaArcFlat D_s p < 4 * n := (hPortS p hp4n).2.1
          have hsw_q : swPort (sigmaArcFlat D_s p) = sigmaArcFlat D_s p := by
            dsimp [swPort]; rw [if_pos hsig_s]
          rw [hsw_q]
          exact arcs_K_base_match v p hp4n hm
      · rcases (show p = 4 * n ∨ p = 4 * n + 1 ∨ p = 4 * n + 2 ∨ p = 4 * n + 3 ∨
            p = 4 * n + 4 ∨ p = 4 * n + 5 ∨ p = 4 * n + 6 ∨ p = 4 * n + 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hsw1 : swPort (4 * n) = 4 * n + 4 := by dsimp [swPort]; split_ifs <;> omega
          have hrev : sigmaArcFlat D_b (4 * n + 4) = pOut_U := sig_b_symm (by omega) hSigOutU
          have hsw2 : swPort pOut_U = pOut_U := by dsimp [swPort]; rw [if_pos hpOutU]
          rw [hsw1, hrev, hsw2, hK_oU, hK_tail0]
        · have hsw1 : swPort (4 * n + 1) = 4 * n + 5 := by dsimp [swPort]; split_ifs <;> omega
          have hrev : sigmaArcFlat D_b (4 * n + 5) = pOut_O := sig_b_symm (by omega) hSigOutO
          have hsw2 : swPort pOut_O = pOut_O := by dsimp [swPort]; rw [if_pos hpOutO]
          rw [hsw1, hrev, hsw2, hK_oO, hK_tail 1 (by omega)]; rfl
        · have hsw1 : swPort (4 * n + 2) = 4 * n + 6 := by dsimp [swPort]; split_ifs <;> omega
          have hsw2 : swPort (4 * n) = 4 * n + 4 := by dsimp [swPort]; split_ifs <;> omega
          rw [hsw1, hMidU, hsw2, hK_tail 4 (by omega), hK_tail 2 (by omega)]; rfl
        · have hsw1 : swPort (4 * n + 3) = 4 * n + 7 := by dsimp [swPort]; split_ifs <;> omega
          have hsw2 : swPort (4 * n + 3) = 4 * n + 7 := by dsimp [swPort]; split_ifs <;> omega
          rw [hsw1, hMidO, hsw2, hK_tail 7 (by omega), hK_tail 3 (by omega)]; rfl
        · have hsw1 : swPort (4 * n + 4) = 4 * n := by dsimp [swPort]; split_ifs <;> omega
          have hrev : sigmaArcFlat D_b (4 * n) = 4 * n + 6 := sig_b_symm (by omega) hMidU
          have hsw2 : swPort (4 * n + 6) = 4 * n + 2 := by dsimp [swPort]; split_ifs <;> omega
          rw [hsw1, hrev, hsw2, hK_tail 2 (by omega), hK_tail 4 (by omega)]; rfl
        · have hsw1 : swPort (4 * n + 5) = 4 * n + 1 := by dsimp [swPort]; split_ifs <;> omega
          have hsw2 : swPort pIn_O = pIn_O := by dsimp [swPort]; rw [if_pos hpInO_lt]
          rw [hsw1, hSigEndO, hsw2, hK_iO, hK_tail 5 (by omega)]; rfl
        · have hsw1 : swPort (4 * n + 6) = 4 * n + 2 := by dsimp [swPort]; split_ifs <;> omega
          have hsw2 : swPort pIn_U = pIn_U := by dsimp [swPort]; rw [if_pos hpInU_lt]
          rw [hsw1, hSigEndU, hsw2, hK_iU, hK_tail 6 (by omega)]; rfl
        · have hsw1 : swPort (4 * n + 7) = 4 * n + 3 := by dsimp [swPort]; split_ifs <;> omega
          have hrev : sigmaArcFlat D_b (4 * n + 3) = 4 * n + 7 := sig_b_symm (by omega) hMidO
          have hsw2 : swPort (4 * n + 7) = 4 * n + 3 := by dsimp [swPort]; split_ifs <;> omega
          rw [hsw1, hrev, hsw2, hK_tail 3 (by omega), hK_tail 7 (by omega)]; rfl

    obtain ⟨hVal_K, hPerm_ord_K⟩ :=
      validate_candidate_sync K W₂ M_b_ord (n + 2) (by omega)
        hVal_W2 hW2_len hVal_ord hOrd_len hK_len (hPerm_K_W2 v)
        hSign_ord hArcMatch_ord
        (show K.numFree = M_b_ord.numFree from hNF.symm)
        (show K.numSecondComps = M_b_ord.numSecondComps from hNsc.symm)
        hCC_ord hPSC_ord
        (show K.freeRightColor = M_b_ord.freeRightColor from hFRC.symm)
        (show K.freeSurfComp = M_b_ord.freeSurfComp from hFSC.symm)
    have hStab_K : CurlStabilizes L_b K :=
      Relation.ReflTransGen.trans hStab_b
        (Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single ⟨hVal_Mb, hVal_ord, Or.inl hPerm_ord⟩)
          (Relation.ReflTransGen.single ⟨hVal_ord, hVal_K, Or.inl hPerm_ord_K⟩))
    exact ⟨M₁, K, hVal_M1, hVal_K, hStab_M1, hStab_K,
      Or.inr (Or.inr (Or.inr ⟨by rw [hM1_len]; exact hn, v, hCompat, rfl⟩))⟩

  · 
    
    
    dsimp [bigonPortO] at hMidO hSigOutO hSigEndO
    dsimp [bigonPortU] at hMidU hSigOutU hSigEndU
    let v := R2Variant.antiRight
    let K := applyR2Add M₁ v
    have hc_6 : M_b.cornerColor.getD (4 * n + 6) false = !cR2 := by
      have h := (hPortB (4 * n + 6) (by omega)).2.2.2.2.2.2
      rw [hSigEndU, hMb_cc_inU] at h
      exact Bool.not_inj_iff.mp (by simpa using h.symm)
    have hc_n1_val : c_n1 = !cR2 := hMb_cc_6.symm.trans hc_6
    have hc_2 : M_b.cornerColor.getD (4 * n + 2) false = cR2 := by
      have h := (hPortB (4 * n + 2) (by omega)).2.2.2.2.2.2
      rw [hMidU, hMb_cc_4, hc_n1_val] at h
      exact (Bool.not_inj_iff.mp h).symm
    have hc_n_val : c_n = cR2 := hMb_cc_2.symm.trans hc_2
    have hc_compat : cR1 = cR2 := by
      have h := (hPortB (4 * n + 1) (by omega)).2.2.2.2.2.2
      rw [hSigEndO, hMb_cc_inO, hMb_cc_1, hc_n_val, Bool.not_not] at h
      exact h
    have hCompat : r2ColorsCompatible M₁ v := by
      dsimp [r2ColorsCompatible, v]; rw [hM1_len, hEnt1, hEnt2]; exact hc_compat

    have hK_len : K.crossings.length = n + 2 := by
      dsimp [K, applyR2Add, v]; rw [List.length_append, replaceArc_len, replaceArc_len, hM1_len]; rfl
    have hK_tail : ∀ k < 8,
        (diagramAllArcsFlat K.crossings).getD (4 * n + k) 0 =
          ([2 * n, 2 * n + 2, 2 * n + 3, 2 * n + 1, 2 * n + 3, 2 * n - 1, 2 * n + 4, 2 * n + 1] : List ℕ).getD k 0 := by
      intro k hk
      dsimp [K, applyR2Add, v]; rw [hM1_len, arcs_append]
      have hlen_b : (diagramAllArcsFlat baseCr).length = 4 * n := by
        rw [arcs_len, replaceArc_len, replaceArc_len, hM1_len]
      change (diagramAllArcsFlat baseCr ++ _).getD (4 * n + k) 0 = _
      rw [getD_append_right _ _ 0 (4 * n + k) (by rw [hlen_b]; omega), hlen_b]
      simp [diagramAllArcsFlat]
    have hK_tail0 : (diagramAllArcsFlat K.crossings).getD (4 * n) 0 = 2 * n := by
      simpa using hK_tail 0 (by omega)
    have ⟨hK_oO, hK_iO, hK_oU, hK_iU⟩ := arcs_K_4 v

    have hSign_K : ∀ r < n + 2,
        crossingIsPos (K.crossings.getD r (0, 0, 0, 0, true)) =
          crossingIsPos (M_b.crossings.getD r (0, 0, 0, 0, true)) := by
      intro r hr
      dsimp [K, applyR2Add, v]; rw [hM1_len]
      change crossingIsPos ((baseCr ++ _).getD r (0, 0, 0, 0, true)) = _
      have hbase_len : baseCr.length = n := by rw [replaceArc_len, replaceArc_len, hM1_len]
      by_cases hrn : r < n
      · rw [getD_append_left _ _ _ r (by rw [hbase_len]; exact hrn),
          replaceArc_sign _ _ _ r (by rw [replaceArc_len, hM1_len]; exact hrn),
          replaceArc_sign _ _ _ r (by rw [hM1_len]; exact hrn),
          relabel_sign π D_s r hrn, hSign_lt r hrn]
      · rcases (show r = n ∨ r = n + 1 by omega) with rfl | rfl
        · rw [getD_append_right _ _ _ n (by rw [hbase_len]), hbase_len]
          simpa [crossingIsPos] using hPos_n.symm
        · rw [getD_append_right _ _ _ (n + 1) (by rw [hbase_len]; omega), hbase_len]
          simpa [crossingIsPos] using hPos_n1.symm

    have hCC_K : K.cornerColor = M_b.cornerColor := by
      dsimp [K, applyR2Add, v]
      rw [hM1_len, hEnt2, hMb_cc_decomp, hc_n_val, hc_n1_val]
      simp only [Bool.not_not]; rfl

    have hPSC_K : K.portSurfComp = M_b.portSurfComp := by
      dsimp [K, applyR2Add, v]; rw [hM1_len, hEnt1, hEnt2, hMb_psc_decomp]

    have hArcMatch_K : ∀ p < 4 * (n + 2),
        (diagramAllArcsFlat K.crossings).getD (sigmaArcFlat D_b p) 0 =
          (diagramAllArcsFlat K.crossings).getD p 0 := by
      intro p hp
      by_cases hp4n : p < 4 * n
      · by_cases hm : p ∈ [pOut_O, pIn_O, pOut_U, pIn_U]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · rw [hSigOutO, hK_tail 5 (by omega), hK_oO]; rfl
          · have hrev : sigmaArcFlat D_b pIn_O = 4 * n + 1 := sig_b_symm (by omega) hSigEndO
            rw [hrev, hK_tail 1 (by omega), hK_iO]; rfl
          · rw [hSigOutU, hK_tail0, hK_oU]
          · have hrev : sigmaArcFlat D_b pIn_U = 4 * n + 6 := sig_b_symm (by omega) hSigEndU
            rw [hrev, hK_tail 6 (by omega), hK_iU]; rfl
        · rw [hSigLt p hp4n hm]; exact arcs_K_base_match v p hp4n hm
      · rcases (show p = 4 * n ∨ p = 4 * n + 1 ∨ p = 4 * n + 2 ∨ p = 4 * n + 3 ∨
            p = 4 * n + 4 ∨ p = 4 * n + 5 ∨ p = 4 * n + 6 ∨ p = 4 * n + 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hrev : sigmaArcFlat D_b (4 * n) = pOut_U := sig_b_symm (by omega) hSigOutU
          rw [hrev, hK_oU, hK_tail0]
        · rw [hSigEndO, hK_iO, hK_tail 1 (by omega)]; rfl
        · rw [hMidU, hK_tail 4 (by omega), hK_tail 2 (by omega)]; rfl
        · have hrev : sigmaArcFlat D_b (4 * n + 3) = 4 * n + 7 := sig_b_symm (by omega) hMidO
          rw [hrev, hK_tail 7 (by omega), hK_tail 3 (by omega)]; rfl
        · have hrev : sigmaArcFlat D_b (4 * n + 4) = 4 * n + 2 := sig_b_symm (by omega) hMidU
          rw [hrev, hK_tail 2 (by omega), hK_tail 4 (by omega)]; rfl
        · have hrev : sigmaArcFlat D_b (4 * n + 5) = pOut_O := sig_b_symm (by omega) hSigOutO
          rw [hrev, hK_oO, hK_tail 5 (by omega)]; rfl
        · rw [hSigEndU, hK_iU, hK_tail 6 (by omega)]; rfl
        · rw [hMidO, hK_tail 3 (by omega), hK_tail 7 (by omega)]; rfl

    obtain ⟨hVal_K, hPerm_b_K⟩ :=
      validate_candidate_sync K W₂ M_b (n + 2) (by omega)
        hVal_W2 hW2_len hVal_Mb hDb_len hK_len (hPerm_K_W2 v)
        hSign_K hArcMatch_K hNF.symm hNsc.symm hCC_K hPSC_K hFRC.symm hFSC.symm
    have hStab_K : CurlStabilizes L_b K :=
      Relation.ReflTransGen.trans hStab_b
        (Relation.ReflTransGen.single ⟨hVal_Mb, hVal_K, Or.inl hPerm_b_K⟩)
    exact ⟨M₁, K, hVal_M1, hVal_K, hStab_M1, hStab_K,
      Or.inr (Or.inr (Or.inr ⟨by rw [hM1_len]; exact hn, v, hCompat, rfl⟩))⟩

  · 
    
    
    dsimp [bigonPortO] at hMidO hSigOutO hSigEndO
    dsimp [bigonPortU] at hMidU hSigOutU hSigEndU
    let v := R2Variant.antiLeft
    let K := applyR2Add M₁ v
    have hc_2 : M_b.cornerColor.getD (4 * n + 2) false = !cR2 := by
      have h := (hPortB (4 * n + 2) (by omega)).2.2.2.2.2.2
      rw [hSigEndU, hMb_cc_inU] at h
      exact Bool.not_inj_iff.mp (by simpa using h.symm)
    have hc_n_val : c_n = !cR2 := hMb_cc_2.symm.trans hc_2
    have hc_6 : M_b.cornerColor.getD (4 * n + 6) false = cR2 := by
      have h := (hPortB (4 * n + 6) (by omega)).2.2.2.2.2.2
      rw [hMidU, hMb_cc_0, hc_n_val] at h
      exact (Bool.not_inj_iff.mp h).symm
    have hc_n1_val : c_n1 = cR2 := hMb_cc_6.symm.trans hc_6
    have hc_compat : cR1 = cR2 := by
      have h := (hPortB (4 * n + 7) (by omega)).2.2.2.2.2.2
      rw [hSigEndO, hMb_cc_inO, hMb_cc_7, hc_n1_val, Bool.not_not] at h
      exact h
    have hCompat : r2ColorsCompatible M₁ v := by
      dsimp [r2ColorsCompatible, v]; rw [hM1_len, hEnt1, hEnt2]; exact hc_compat

    have hK_len : K.crossings.length = n + 2 := by
      dsimp [K, applyR2Add, v]; rw [List.length_append, replaceArc_len, replaceArc_len, hM1_len]; rfl
    have hK_tail : ∀ k < 8,
        (diagramAllArcsFlat K.crossings).getD (4 * n + k) 0 =
          ([2 * n + 3, 2 * n + 1, 2 * n + 4, 2 * n - 1, 2 * n, 2 * n + 1, 2 * n + 3, 2 * n + 2] : List ℕ).getD k 0 := by
      intro k hk
      dsimp [K, applyR2Add, v]; rw [hM1_len, arcs_append]
      have hlen_b : (diagramAllArcsFlat baseCr).length = 4 * n := by
        rw [arcs_len, replaceArc_len, replaceArc_len, hM1_len]
      change (diagramAllArcsFlat baseCr ++ _).getD (4 * n + k) 0 = _
      rw [getD_append_right _ _ 0 (4 * n + k) (by rw [hlen_b]; omega), hlen_b]
      simp [diagramAllArcsFlat]
    have hK_tail0 : (diagramAllArcsFlat K.crossings).getD (4 * n) 0 = 2 * n + 3 := by
      simpa using hK_tail 0 (by omega)
    have ⟨hK_oO, hK_iO, hK_oU, hK_iU⟩ := arcs_K_4 v

    have hSign_K : ∀ r < n + 2,
        crossingIsPos (K.crossings.getD r (0, 0, 0, 0, true)) =
          crossingIsPos (M_b.crossings.getD r (0, 0, 0, 0, true)) := by
      intro r hr
      dsimp [K, applyR2Add, v]; rw [hM1_len]
      change crossingIsPos ((baseCr ++ _).getD r (0, 0, 0, 0, true)) = _
      have hbase_len : baseCr.length = n := by rw [replaceArc_len, replaceArc_len, hM1_len]
      by_cases hrn : r < n
      · rw [getD_append_left _ _ _ r (by rw [hbase_len]; exact hrn),
          replaceArc_sign _ _ _ r (by rw [replaceArc_len, hM1_len]; exact hrn),
          replaceArc_sign _ _ _ r (by rw [hM1_len]; exact hrn),
          relabel_sign π D_s r hrn, hSign_lt r hrn]
      · rcases (show r = n ∨ r = n + 1 by omega) with rfl | rfl
        · rw [getD_append_right _ _ _ n (by rw [hbase_len]), hbase_len]
          simpa [crossingIsPos] using hPos_n.symm
        · rw [getD_append_right _ _ _ (n + 1) (by rw [hbase_len]; omega), hbase_len]
          simpa [crossingIsPos] using hPos_n1.symm

    have hCC_K : K.cornerColor = M_b.cornerColor := by
      dsimp [K, applyR2Add, v]
      rw [hM1_len, hEnt2, hMb_cc_decomp, hc_n_val, hc_n1_val]
      simp only [Bool.not_not]; rfl

    have hPSC_K : K.portSurfComp = M_b.portSurfComp := by
      dsimp [K, applyR2Add, v]; rw [hM1_len, hEnt1, hEnt2, hMb_psc_decomp]

    have hArcMatch_K : ∀ p < 4 * (n + 2),
        (diagramAllArcsFlat K.crossings).getD (sigmaArcFlat D_b p) 0 =
          (diagramAllArcsFlat K.crossings).getD p 0 := by
      intro p hp
      by_cases hp4n : p < 4 * n
      · by_cases hm : p ∈ [pOut_O, pIn_O, pOut_U, pIn_U]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · rw [hSigOutO, hK_tail 3 (by omega), hK_oO]; rfl
          · have hrev : sigmaArcFlat D_b pIn_O = 4 * n + 7 := sig_b_symm (by omega) hSigEndO
            rw [hrev, hK_tail 7 (by omega), hK_iO]; rfl
          · rw [hSigOutU, hK_tail 4 (by omega), hK_oU]; rfl
          · have hrev : sigmaArcFlat D_b pIn_U = 4 * n + 2 := sig_b_symm (by omega) hSigEndU
            rw [hrev, hK_tail 2 (by omega), hK_iU]; rfl
        · rw [hSigLt p hp4n hm]; exact arcs_K_base_match v p hp4n hm
      · rcases (show p = 4 * n ∨ p = 4 * n + 1 ∨ p = 4 * n + 2 ∨ p = 4 * n + 3 ∨
            p = 4 * n + 4 ∨ p = 4 * n + 5 ∨ p = 4 * n + 6 ∨ p = 4 * n + 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hrev : sigmaArcFlat D_b (4 * n) = 4 * n + 6 := sig_b_symm (by omega) hMidU
          rw [hrev, hK_tail 6 (by omega), hK_tail0]; rfl
        · rw [hMidO, hK_tail 5 (by omega), hK_tail 1 (by omega)]; rfl
        · rw [hSigEndU, hK_iU, hK_tail 2 (by omega)]; rfl
        · have hrev : sigmaArcFlat D_b (4 * n + 3) = pOut_O := sig_b_symm (by omega) hSigOutO
          rw [hrev, hK_oO, hK_tail 3 (by omega)]; rfl
        · have hrev : sigmaArcFlat D_b (4 * n + 4) = pOut_U := sig_b_symm (by omega) hSigOutU
          rw [hrev, hK_oU, hK_tail 4 (by omega)]; rfl
        · have hrev : sigmaArcFlat D_b (4 * n + 5) = 4 * n + 1 := sig_b_symm (by omega) hMidO
          rw [hrev, hK_tail 1 (by omega), hK_tail 5 (by omega)]; rfl
        · rw [hMidU, hK_tail0, hK_tail 6 (by omega)]; rfl
        · rw [hSigEndO, hK_iO, hK_tail 7 (by omega)]; rfl

    obtain ⟨hVal_K, hPerm_b_K⟩ :=
      validate_candidate_sync K W₂ M_b (n + 2) (by omega)
        hVal_W2 hW2_len hVal_Mb hDb_len hK_len (hPerm_K_W2 v)
        hSign_K hArcMatch_K hNF.symm hNsc.symm hCC_K hPSC_K hFRC.symm hFSC.symm
    have hStab_K : CurlStabilizes L_b K :=
      Relation.ReflTransGen.trans hStab_b
        (Relation.ReflTransGen.single ⟨hVal_Mb, hVal_K, Or.inl hPerm_b_K⟩)
    exact ⟨M₁, K, hVal_M1, hVal_K, hStab_M1, hStab_K,
      Or.inr (Or.inr (Or.inr ⟨by rw [hM1_len]; exact hn, v, hCompat, rfl⟩))⟩

  · 
    
    
    dsimp [bigonPortO] at hMidO hSigOutO hSigEndO
    dsimp [bigonPortU] at hMidU hSigOutU hSigEndU
    let v := R2Variant.coPosNeg
    let K := applyR2Add M₁ v
    have hc_6 : M_b.cornerColor.getD (4 * n + 6) false = !cR2 := by
      have h := (hPortB (4 * n + 6) (by omega)).2.2.2.2.2.2
      rw [hSigEndU, hMb_cc_inU] at h
      exact Bool.not_inj_iff.mp (by simpa using h.symm)
    have hc_n1_val : c_n1 = !cR2 := hMb_cc_6.symm.trans hc_6
    have hc_2 : M_b.cornerColor.getD (4 * n + 2) false = cR2 := by
      have h := (hPortB (4 * n + 2) (by omega)).2.2.2.2.2.2
      rw [hMidU, hMb_cc_4, hc_n1_val] at h
      exact (Bool.not_inj_iff.mp h).symm
    have hc_n_val : c_n = cR2 := hMb_cc_2.symm.trans hc_2
    have hc_compat : cR1 = !cR2 := by
      have h := (hPortB (4 * n + 7) (by omega)).2.2.2.2.2.2
      rw [hSigEndO, hMb_cc_inO, hMb_cc_7, hc_n1_val, Bool.not_not] at h
      exact h
    have hCompat : r2ColorsCompatible M₁ v := by
      dsimp [r2ColorsCompatible, v]; rw [hM1_len, hEnt1, hEnt2]; exact hc_compat

    have hK_len : K.crossings.length = n + 2 := by
      dsimp [K, applyR2Add, v]; rw [List.length_append, replaceArc_len, replaceArc_len, hM1_len]; rfl
    have hK_tail : ∀ k < 8,
        (diagramAllArcsFlat K.crossings).getD (4 * n + k) 0 =
          ([2 * n, 2 * n + 1, 2 * n + 3, 2 * n - 1, 2 * n + 3, 2 * n + 1, 2 * n + 4, 2 * n + 2] : List ℕ).getD k 0 := by
      intro k hk
      dsimp [K, applyR2Add, v]; rw [hM1_len, arcs_append]
      have hlen_b : (diagramAllArcsFlat baseCr).length = 4 * n := by
        rw [arcs_len, replaceArc_len, replaceArc_len, hM1_len]
      change (diagramAllArcsFlat baseCr ++ _).getD (4 * n + k) 0 = _
      rw [getD_append_right _ _ 0 (4 * n + k) (by rw [hlen_b]; omega), hlen_b]
      simp [diagramAllArcsFlat]
    have hK_tail0 : (diagramAllArcsFlat K.crossings).getD (4 * n) 0 = 2 * n := by
      simpa using hK_tail 0 (by omega)
    have ⟨hK_oO, hK_iO, hK_oU, hK_iU⟩ := arcs_K_4 v

    have hSign_K : ∀ r < n + 2,
        crossingIsPos (K.crossings.getD r (0, 0, 0, 0, true)) =
          crossingIsPos (M_b.crossings.getD r (0, 0, 0, 0, true)) := by
      intro r hr
      dsimp [K, applyR2Add, v]; rw [hM1_len]
      change crossingIsPos ((baseCr ++ _).getD r (0, 0, 0, 0, true)) = _
      have hbase_len : baseCr.length = n := by rw [replaceArc_len, replaceArc_len, hM1_len]
      by_cases hrn : r < n
      · rw [getD_append_left _ _ _ r (by rw [hbase_len]; exact hrn),
          replaceArc_sign _ _ _ r (by rw [replaceArc_len, hM1_len]; exact hrn),
          replaceArc_sign _ _ _ r (by rw [hM1_len]; exact hrn),
          relabel_sign π D_s r hrn, hSign_lt r hrn]
      · rcases (show r = n ∨ r = n + 1 by omega) with rfl | rfl
        · rw [getD_append_right _ _ _ n (by rw [hbase_len]), hbase_len]
          simpa [crossingIsPos] using hPos_n.symm
        · rw [getD_append_right _ _ _ (n + 1) (by rw [hbase_len]; omega), hbase_len]
          simpa [crossingIsPos] using hPos_n1.symm

    have hCC_K : K.cornerColor = M_b.cornerColor := by
      dsimp [K, applyR2Add, v]
      rw [hM1_len, hEnt2, hMb_cc_decomp, hc_n_val, hc_n1_val]
      simp only [Bool.not_not]; rfl

    have hPSC_K : K.portSurfComp = M_b.portSurfComp := by
      dsimp [K, applyR2Add, v]; rw [hM1_len, hEnt1, hEnt2, hMb_psc_decomp]

    have hArcMatch_K : ∀ p < 4 * (n + 2),
        (diagramAllArcsFlat K.crossings).getD (sigmaArcFlat D_b p) 0 =
          (diagramAllArcsFlat K.crossings).getD p 0 := by
      intro p hp
      by_cases hp4n : p < 4 * n
      · by_cases hm : p ∈ [pOut_O, pIn_O, pOut_U, pIn_U]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · rw [hSigOutO, hK_tail 3 (by omega), hK_oO]; rfl
          · have hrev : sigmaArcFlat D_b pIn_O = 4 * n + 7 := sig_b_symm (by omega) hSigEndO
            rw [hrev, hK_tail 7 (by omega), hK_iO]; rfl
          · rw [hSigOutU, hK_tail0, hK_oU]
          · have hrev : sigmaArcFlat D_b pIn_U = 4 * n + 6 := sig_b_symm (by omega) hSigEndU
            rw [hrev, hK_tail 6 (by omega), hK_iU]; rfl
        · rw [hSigLt p hp4n hm]; exact arcs_K_base_match v p hp4n hm
      · rcases (show p = 4 * n ∨ p = 4 * n + 1 ∨ p = 4 * n + 2 ∨ p = 4 * n + 3 ∨
            p = 4 * n + 4 ∨ p = 4 * n + 5 ∨ p = 4 * n + 6 ∨ p = 4 * n + 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hrev : sigmaArcFlat D_b (4 * n) = pOut_U := sig_b_symm (by omega) hSigOutU
          rw [hrev, hK_oU, hK_tail0]
        · rw [hMidO, hK_tail 5 (by omega), hK_tail 1 (by omega)]; rfl
        · rw [hMidU, hK_tail 4 (by omega), hK_tail 2 (by omega)]; rfl
        · have hrev : sigmaArcFlat D_b (4 * n + 3) = pOut_O := sig_b_symm (by omega) hSigOutO
          rw [hrev, hK_oO, hK_tail 3 (by omega)]; rfl
        · have hrev : sigmaArcFlat D_b (4 * n + 4) = 4 * n + 2 := sig_b_symm (by omega) hMidU
          rw [hrev, hK_tail 2 (by omega), hK_tail 4 (by omega)]; rfl
        · have hrev : sigmaArcFlat D_b (4 * n + 5) = 4 * n + 1 := sig_b_symm (by omega) hMidO
          rw [hrev, hK_tail 1 (by omega), hK_tail 5 (by omega)]; rfl
        · rw [hSigEndU, hK_iU, hK_tail 6 (by omega)]; rfl
        · rw [hSigEndO, hK_iO, hK_tail 7 (by omega)]; rfl

    obtain ⟨hVal_K, hPerm_b_K⟩ :=
      validate_candidate_sync K W₂ M_b (n + 2) (by omega)
        hVal_W2 hW2_len hVal_Mb hDb_len hK_len (hPerm_K_W2 v)
        hSign_K hArcMatch_K hNF.symm hNsc.symm hCC_K hPSC_K hFRC.symm hFSC.symm
    have hStab_K : CurlStabilizes L_b K :=
      Relation.ReflTransGen.trans hStab_b
        (Relation.ReflTransGen.single ⟨hVal_Mb, hVal_K, Or.inl hPerm_b_K⟩)
    exact ⟨M₁, K, hVal_M1, hVal_K, hStab_M1, hStab_K,
      Or.inr (Or.inr (Or.inr ⟨by rw [hM1_len]; exact hn, v, hCompat, rfl⟩))⟩


theorem r1_and_r2_tri_to_non_r3_template (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hSurf : IsValidSurfLabeling polys₁ scs q)
    (hVal₁ : IsValidCheckerboardLink (extractCheckerboardLink polys₁ scs q))
    (hVal₂ : IsValidCheckerboardLink (extractCheckerboardLink polys₂ scs q))
    (hGeom : IsR1OrR2TriGeom polys₁ i L₁ A B C) :
    NonR3TemplateStep
      (extractCheckerboardLink polys₁ scs q)
      (extractCheckerboardLink polys₂ scs q) :=
by
  have hKit : CurlStabilizesValidSpec := curl_stabilizes_valid_and_sigma_perm
  rcases hGeom with hR1Geom | hR2Geom
  · exact Or.inl
      (discrete_r1_insert_to_fwd
        (extractCheckerboardLink polys₁ scs q)
        (extractCheckerboardLink polys₂ scs q)
        hKit hVal₁ hVal₂
        (r1_tri_to_discrete_insert polys₁ polys₂ scs q i L₁ A B C L₂
          hKit hCom hSync hSurf hVal₁ hVal₂ hR1Geom))
  · rcases r2_tri_to_discrete_bigon polys₁ polys₂ scs q i L₁ A B C L₂
        hKit hCom hSync hSurf hVal₁ hVal₂ hR2Geom with hFwd | hBwd
    · exact Or.inl
        (discrete_r2_bigon_to_fwd
          (extractCheckerboardLink polys₁ scs q)
          (extractCheckerboardLink polys₂ scs q)
          hKit hVal₁ hVal₂ hFwd)
    · exact Or.inr
        (discrete_r2_bigon_to_fwd
          (extractCheckerboardLink polys₂ scs q)
          (extractCheckerboardLink polys₁ scs q)
          hKit hVal₂ hVal₁ hBwd)


theorem r3_local_triad_geom : ∀ (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
      (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
      (c₁ k₁ c₂ k₂ : ℕ),
      CommonTriRegular polys₁ polys₂ i L₁ A B C L₂ →
      TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂ →
      IsR3TriGeom polys₁ i L₁ A B C c₁ k₁ c₂ k₂ →
      ∃ T : R3LocalTriadData, R3LocalTriadSpec polys₁ polys₂ i L₁ A B C T :=
by
  have pos_of_pos_mul : ∀ {x y : ℝ}, 0 < x → 0 < x * y → 0 < y := by
    intro x y hx hxy; nlinarith
  have neg_of_pos_mul : ∀ {x y : ℝ}, 0 < x → x * y < 0 → y < 0 := by
    intro x y hx hxy; nlinarith
  have add_lt_of_lt : ∀ (x a b : ℝ), a < b → x + a < x + b := fun x a b h => by linarith
  have add_le_of_le : ∀ (x a b : ℝ), a ≤ b → x + a ≤ x + b := fun x a b h => add_le_add le_rfl h
  have sign_iff_of_pos_rel : ∀ {κ₁ κ₂ X Y : ℝ},
      0 < κ₁ → 0 < κ₂ → κ₁ * Y = κ₂ * X →
      (0 < X ↔ 0 < Y) ∧ (0 < -X ↔ 0 < -Y) := by
    intro κ₁ κ₂ X Y hκ₁ hκ₂ hrel
    exact ⟨⟨fun hX => pos_of_pos_mul hκ₁ (by rw [hrel]; exact mul_pos hκ₂ hX),
            fun hY => pos_of_pos_mul hκ₂ (by rw [← hrel]; exact mul_pos hκ₁ hY)⟩,
           ⟨fun hX => pos_of_pos_mul hκ₁ (by rw [mul_neg, hrel, ← mul_neg]; exact mul_pos hκ₂ hX),
            fun hY => pos_of_pos_mul hκ₂ (by rw [mul_neg, ← hrel, ← mul_neg]; exact mul_pos hκ₁ hY)⟩⟩
  have aff_exit_root : ∀ (f0 f1 s_i : ℝ),
      s_i < 1 → 0 < (1 - s_i) * f0 + s_i * f1 → f1 < 0 →
      let fi := (1 - s_i) * f0 + s_i * f1
      let s_r := s_i + (fi / (fi - f1)) * (1 - s_i)
      s_i < s_r ∧ s_r < 1 ∧ (1 - s_r) * f0 + s_r * f1 = 0 ∧
      (∀ s < s_r, 0 < (1 - s) * f0 + s * f1) ∧
      (∀ s > s_r, (1 - s) * f0 + s * f1 < 0) := by
    intro f0 f1 s_i hs_i hfi hf1 fi s_r
    have hden : 0 < fi - f1 := by dsimp [fi]; linarith
    have hθ0 : 0 < fi / (fi - f1) := div_pos hfi hden
    have hθ1 : fi / (fi - f1) < 1 := (div_lt_one hden).mpr (by linarith)
    have hs_gt : s_i < s_r := by
      dsimp [s_r]; linarith [mul_pos hθ0 (sub_pos.mpr hs_i)]
    have hs_lt1 : s_r < 1 := by
      dsimp [s_r]
      have : (fi / (fi - f1)) * (1 - s_i) < 1 * (1 - s_i) :=
        mul_lt_mul_of_pos_right hθ1 (sub_pos.mpr hs_i)
      linarith
    have hslope : f1 - f0 < 0 :=
      neg_of_pos_mul (sub_pos.mpr hs_i) (by linarith)
    have hroot : (1 - s_r) * f0 + s_r * f1 = 0 := by
      apply mul_right_cancel₀ (ne_of_gt hden)
      dsimp [s_r]
      have hmul : (fi / (fi - f1)) * (1 - s_i) * (fi - f1) = fi * (1 - s_i) := by
        calc
          (fi / (fi - f1)) * (1 - s_i) * (fi - f1)
            = (fi / (fi - f1) * (fi - f1)) * (1 - s_i) := by ring
          _ = fi * (1 - s_i) := by rw [div_mul_cancel₀ _ (ne_of_gt hden)]
      have hlin : ((1 - (s_i + fi / (fi - f1) * (1 - s_i))) * f0 +
          (s_i + fi / (fi - f1) * (1 - s_i)) * f1) * (fi - f1) =
          ((1 - s_i) * f0 + s_i * f1) * (fi - f1) +
          ((fi / (fi - f1)) * (1 - s_i) * (fi - f1)) * (f1 - f0) := by ring
      rw [hlin, hmul]
      dsimp [fi]; ring
    refine ⟨hs_gt, hs_lt1, hroot, ?_, ?_⟩
    · intro s hs
      have hdiff : (1 - s) * f0 + s * f1 = (s - s_r) * (f1 - f0) := by linarith
      rw [hdiff]; exact mul_pos_of_neg_of_neg (sub_neg.mpr hs) hslope
    · intro s hs
      have hdiff : (1 - s) * f0 + s * f1 = (s - s_r) * (f1 - f0) := by linarith
      rw [hdiff]; exact mul_neg_of_pos_of_neg (sub_pos.mpr hs) hslope
  have aff_pos_interp : ∀ (f0 f1 s_a s : ℝ),
      s_a ≤ s → s < 1 → 0 < (1 - s_a) * f0 + s_a * f1 → 0 ≤ f1 →
      0 < (1 - s) * f0 + s * f1 := by
    intro f0 f1 s_a s hsa hs1 hfa hf1
    have hden : 0 < 1 - s_a := by linarith
    apply pos_of_pos_mul hden
    have hid : (1 - s_a) * ((1 - s) * f0 + s * f1) =
        (1 - s) * ((1 - s_a) * f0 + s_a * f1) + (s - s_a) * f1 := by ring
    rw [hid]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hs1) hfa)
      (mul_nonneg (sub_nonneg.mpr hsa) hf1)
  have collinear_openSeg : ∀ (q₀ q₁ : ℝ × ℝ) (s_a s_i s_e : ℝ),
      s_a < s_i → s_i < s_e →
      (1 - s_i) • q₀ + s_i • q₁ ∈
        openSegment ℝ ((1 - s_a) • q₀ + s_a • q₁) ((1 - s_e) • q₀ + s_e • q₁) := by
    intro q₀ q₁ s_a s_i s_e hai hie
    rw [openSegment_eq_image]
    have hden : 0 < s_e - s_a := by linarith
    have hden_ne : s_e - s_a ≠ 0 := ne_of_gt hden
    let θ := (s_i - s_a) / (s_e - s_a)
    have hθ_mul : θ * (s_e - s_a) = s_i - s_a := div_mul_cancel₀ _ hden_ne
    refine ⟨θ, ⟨div_pos (sub_pos.mpr hai) hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
    dsimp only
    ext
    · apply mul_right_cancel₀ hden_ne
      calc
        ((1 - θ) • ((1 - s_a) • q₀ + s_a • q₁) + θ • ((1 - s_e) • q₀ + s_e • q₁)).1 * (s_e - s_a)
          = ((1 - s_a) * (s_e - s_a) - (θ * (s_e - s_a)) * (s_e - s_a)) * q₀.1 +
            (s_a * (s_e - s_a) + (θ * (s_e - s_a)) * (s_e - s_a)) * q₁.1 := by simp; ring
        _ = ((1 - s_i) • q₀ + s_i • q₁).1 * (s_e - s_a) := by rw [hθ_mul]; simp; ring
    · apply mul_right_cancel₀ hden_ne
      calc
        ((1 - θ) • ((1 - s_a) • q₀ + s_a • q₁) + θ • ((1 - s_e) • q₀ + s_e • q₁)).2 * (s_e - s_a)
          = ((1 - s_a) * (s_e - s_a) - (θ * (s_e - s_a)) * (s_e - s_a)) * q₀.2 +
            (s_a * (s_e - s_a) + (θ * (s_e - s_a)) * (s_e - s_a)) * q₁.2 := by simp; ring
        _ = ((1 - s_i) • q₀ + s_i • q₁).2 * (s_e - s_a) := by rw [hθ_mul]; simp; ring

  have h_s3 : ∀ (A B C P₀ P₁ : R3) (s_int : ℝ),
      det2XY A B C ≠ 0 →
      projXY P₀ ∉ triHull2D (projXY A, projXY B, projXY C) →
      projXY P₁ ∉ triHull2D (projXY A, projXY B, projXY C) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) • projXY P₀ + s • projXY P₁ ∉ ({projXY A, projXY B, projXY C} : Set (ℝ × ℝ))) →
      s_int ∈ Set.Ioo (0 : ℝ) 1 →
      (1 - s_int) • projXY P₀ + s_int • projXY P₁ ∈ triInt2D (projXY A, projXY B, projXY C) →
      (segment ℝ (projXY P₀) (projXY P₁) ∩ openSegment ℝ (projXY A) (projXY C)).Nonempty →
      Disjoint (segment ℝ P₀ P₁) (convexHull ℝ ({A, B, C} : Set R3)) →
      ∃ (s_ac s_exit u v : ℝ) (exitAB : Bool),
        R3BgChordSpec A B C P₀ P₁ s_int s_ac s_exit u v exitAB := by
    intro A B C P₀ P₁ s_int hD_xy hp₀_out hp₁_out hAvoidV hs_int hx_int hBase hDisj3D
    let a := projXY A
    let b := projXY B
    let c := projXY C
    let D := det2D (b - a) (c - a)
    have hD : D ≠ 0 := hD_xy
    let α := r3TriBaryAlpha a b c
    let β := r3TriBaryBeta a b c
    let γ := r3TriBaryGamma a b c

    have hSum : ∀ p : ℝ × ℝ, α p + β p + γ p = 1 := by
      intro p; dsimp [α, β, γ, r3TriBaryAlpha]; ring

    have hRecons : ∀ p : ℝ × ℝ, α p • a + β p • b + γ p • c = p := by
      intro p
      have hβD : β p * D = det2D (p - a) (c - a) := div_mul_cancel₀ _ hD
      have hγD : γ p * D = det2D (b - a) (p - a) := div_mul_cancel₀ _ hD
      have hαD : α p * D = D - det2D (p - a) (c - a) - det2D (b - a) (p - a) := by
        calc
          α p * D = (1 - β p - γ p) * D := rfl
          _ = D - β p * D - γ p * D := by ring
          _ = D - det2D (p - a) (c - a) - det2D (b - a) (p - a) := by rw [hβD, hγD]
      ext
      · apply mul_right_cancel₀ hD
        calc
          (α p • a + β p • b + γ p • c).1 * D
            = (α p * D) * a.1 + (β p * D) * b.1 + (γ p * D) * c.1 := by simp; ring
          _ = p.1 * D := by rw [hαD, hβD, hγD]; dsimp [D, det2D]; ring
      · apply mul_right_cancel₀ hD
        calc
          (α p • a + β p • b + γ p • c).2 * D
            = (α p * D) * a.2 + (β p * D) * b.2 + (γ p * D) * c.2 := by simp; ring
          _ = p.2 * D := by rw [hαD, hβD, hγD]; dsimp [D, det2D]; ring

    have hUniq : ∀ (α' β' γ' : ℝ) (p : ℝ × ℝ),
        α' + β' + γ' = 1 → α' • a + β' • b + γ' • c = p →
        α' = α p ∧ β' = β p ∧ γ' = γ p := by
      intro α' β' γ' p hsum hp
      have hα'_sub : α' = 1 - β' - γ' := by linarith
      have hp1 : p.1 - a.1 = β' * (b.1 - a.1) + γ' * (c.1 - a.1) := by
        have h1 := congrArg Prod.fst hp
        dsimp at h1; rw [hα'_sub] at h1; linarith
      have hp2 : p.2 - a.2 = β' * (b.2 - a.2) + γ' * (c.2 - a.2) := by
        have h2 := congrArg Prod.snd hp
        dsimp at h2; rw [hα'_sub] at h2; linarith
      have hβ_det : det2D (p - a) (c - a) = β' * D := by
        dsimp [D, det2D]; rw [hp1, hp2]; ring
      have hγ_det : det2D (b - a) (p - a) = γ' * D := by
        dsimp [D, det2D]; rw [hp1, hp2]; ring
      have hβ_eq : β' = β p := by
        dsimp [β, r3TriBaryBeta]
        change β' = det2D (p - a) (c - a) / D
        rw [hβ_det, mul_div_cancel_right₀ _ hD]
      have hγ_eq : γ' = γ p := by
        dsimp [γ, r3TriBaryGamma]
        change γ' = det2D (b - a) (p - a) / D
        rw [hγ_det, mul_div_cancel_right₀ _ hD]
      have hα_eq : α' = α p := by
        dsimp [α, r3TriBaryAlpha]
        change α' = 1 - β p - γ p
        linarith
      exact ⟨hα_eq, hβ_eq, hγ_eq⟩

    have hAtA : α a = 1 ∧ β a = 0 ∧ γ a = 0 := by
      have := hUniq 1 0 0 a (by ring) (by simp)
      exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
    have hAtB : α b = 0 ∧ β b = 1 ∧ γ b = 0 := by
      have := hUniq 0 1 0 b (by ring) (by simp)
      exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
    have hAtC : α c = 0 ∧ β c = 0 ∧ γ c = 1 := by
      have := hUniq 0 0 1 c (by ring) (by simp)
      exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩

    have hAff : ∀ (x y : ℝ × ℝ) (t : ℝ),
        α ((1 - t) • x + t • y) = (1 - t) * α x + t * α y ∧
        β ((1 - t) • x + t • y) = (1 - t) * β x + t * β y ∧
        γ ((1 - t) • x + t • y) = (1 - t) * γ x + t * γ y := by
      intro x y t
      have hcomb : ((1 - t) * α x + t * α y) • a + ((1 - t) * β x + t * β y) • b +
          ((1 - t) * γ x + t * γ y) • c = (1 - t) • x + t • y := by
        calc
          ((1 - t) * α x + t * α y) • a + ((1 - t) * β x + t * β y) • b +
              ((1 - t) * γ x + t * γ y) • c
            = (1 - t) • (α x • a + β x • b + γ x • c) +
                t • (α y • a + β y • b + γ y • c) := by
                  ext <;> simp <;> ring
          _ = (1 - t) • x + t • y := by rw [hRecons x, hRecons y]
      have h1 : ((1 - t) * α x + t * α y) + ((1 - t) * β x + t * β y) +
          ((1 - t) * γ x + t * γ y) = 1 := by
        calc
          ((1 - t) * α x + t * α y) + ((1 - t) * β x + t * β y) + ((1 - t) * γ x + t * γ y)
            = (1 - t) * (α x + β x + γ x) + t * (α y + β y + γ y) := by ring
          _ = 1 := by rw [hSum x, hSum y]; ring
      have hu := hUniq _ _ _ ((1 - t) • x + t • y) h1 hcomb
      exact ⟨hu.1.symm, hu.2.1.symm, hu.2.2.symm⟩

    have bary3_mem_hull : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
        (x₁ x₂ x₃ : E) (w₁ w₂ w₃ : ℝ),
        0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₁ + w₂ + w₃ = 1 →
        w₁ • x₁ + w₂ • x₂ + w₃ • x₃ ∈ convexHull ℝ ({x₁, x₂, x₃} : Set E) := by
      intro E _ _ x₁ x₂ x₃ w₁ w₂ w₃ hw₁ hw₂ hw₃ hwsum
      have hx₁ : x₁ ∈ convexHull ℝ ({x₁, x₂, x₃} : Set E) := subset_convexHull ℝ _ (by simp)
      have hx₂ : x₂ ∈ convexHull ℝ ({x₁, x₂, x₃} : Set E) := subset_convexHull ℝ _ (by simp)
      have hx₃ : x₃ ∈ convexHull ℝ ({x₁, x₂, x₃} : Set E) := subset_convexHull ℝ _ (by simp)
      by_cases h23 : w₂ + w₃ = 0
      · have hw₂0 : w₂ = 0 := by linarith
        have hw₃0 : w₃ = 0 := by linarith
        have hw₁1 : w₁ = 1 := by linarith
        subst hw₁1 hw₂0 hw₃0
        simpa using hx₁
      · have h23_pos : 0 < w₂ + w₃ := lt_of_le_of_ne (by linarith) (Ne.symm h23)
        let y : E := (w₂ / (w₂ + w₃)) • x₂ + (w₃ / (w₂ + w₃)) • x₃
        have hsum_y : w₂ / (w₂ + w₃) + w₃ / (w₂ + w₃) = 1 := by
          rw [← add_div, div_self (ne_of_gt h23_pos)]
        have hy : y ∈ convexHull ℝ ({x₁, x₂, x₃} : Set E) :=
          (convex_convexHull ℝ _) hx₂ hx₃
            (div_nonneg hw₂ (le_of_lt h23_pos))
            (div_nonneg hw₃ (le_of_lt h23_pos)) hsum_y
        have h_comb : w₁ • x₁ + (w₂ + w₃) • y ∈ convexHull ℝ ({x₁, x₂, x₃} : Set E) :=
          (convex_convexHull ℝ _) hx₁ hy hw₁ (le_of_lt h23_pos) (by linarith)
        have h_eq : (w₂ + w₃) • y = w₂ • x₂ + w₃ • x₃ := by
          dsimp [y]
          rw [smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ (ne_of_gt h23_pos), mul_div_cancel₀ _ (ne_of_gt h23_pos)]
        simpa [h_eq, add_assoc] using h_comb

    have hHull2D : ∀ p : ℝ × ℝ,
        p ∈ triHull2D (a, b, c) ↔ 0 ≤ α p ∧ 0 ≤ β p ∧ 0 ≤ γ p := by
      intro p
      constructor
      · intro hp
        let S : Set (ℝ × ℝ) := {x | 0 ≤ α x ∧ 0 ≤ β x ∧ 0 ≤ γ x}
        have hSub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ S := by
          rintro x (rfl | rfl | rfl)
          · exact ⟨by linarith [hAtA.1], by linarith [hAtA.2.1], by linarith [hAtA.2.2]⟩
          · exact ⟨by linarith [hAtB.1], by linarith [hAtB.2.1], by linarith [hAtB.2.2]⟩
          · exact ⟨by linarith [hAtC.1], by linarith [hAtC.2.1], by linarith [hAtC.2.2]⟩
        have hConv : Convex ℝ S := by
          intro x hx y hy u₀ v₀ hu₀ hv₀ huv
          have hu₀_eq : u₀ = 1 - v₀ := by linarith
          rw [hu₀_eq]
          obtain ⟨h1, h2, h3⟩ := hAff x y v₀
          have hu₀' : 0 ≤ 1 - v₀ := by linarith
          exact ⟨by rw [h1]; exact add_nonneg (mul_nonneg hu₀' hx.1) (mul_nonneg hv₀ hy.1),
                 by rw [h2]; exact add_nonneg (mul_nonneg hu₀' hx.2.1) (mul_nonneg hv₀ hy.2.1),
                 by rw [h3]; exact add_nonneg (mul_nonneg hu₀' hx.2.2) (mul_nonneg hv₀ hy.2.2)⟩
        exact convexHull_min hSub hConv hp
      · rintro ⟨h1, h2, h3⟩
        rw [← hRecons p]
        exact bary3_mem_hull a b c (α p) (β p) (γ p) h1 h2 h3 (hSum p)

    have hInt2D : ∀ p : ℝ × ℝ,
        p ∈ triInt2D (a, b, c) → 0 < α p ∧ 0 < β p ∧ 0 < γ p := by
      intro p ⟨hp_hull, hp_not_edge⟩
      obtain ⟨hα0, hβ0, hγ0⟩ := (hHull2D p).mp hp_hull
      have hsum_p := hSum p
      refine ⟨?_, ?_, ?_⟩
      · by_contra hle
        have hα_eq : α p = 0 := by linarith
        apply hp_not_edge
        left; right
        rw [segment_eq_image]
        refine ⟨γ p, ⟨hγ0, by linarith⟩, ?_⟩
        have hβ_eq : β p = 1 - γ p := by linarith
        calc
          (1 - γ p) • b + γ p • c = α p • a + β p • b + γ p • c := by
            rw [hα_eq, hβ_eq]; simp
          _ = p := hRecons p
      · by_contra hle
        have hβ_eq : β p = 0 := by linarith
        apply hp_not_edge
        right
        rw [segment_eq_image]
        refine ⟨α p, ⟨hα0, by linarith⟩, ?_⟩
        have hγ_eq : γ p = 1 - α p := by linarith
        calc
          (1 - α p) • c + α p • a = α p • a + β p • b + γ p • c := by
            rw [hβ_eq, hγ_eq]; ext <;> simp <;> ring
          _ = p := hRecons p
      · by_contra hle
        have hγ_eq : γ p = 0 := by linarith
        apply hp_not_edge
        left; left
        rw [segment_eq_image]
        refine ⟨β p, ⟨hβ0, by linarith⟩, ?_⟩
        have hα_eq : α p = 1 - β p := by linarith
        calc
          (1 - β p) • a + β p • b = α p • a + β p • b + γ p • c := by
            rw [hα_eq, hγ_eq]; simp
          _ = p := hRecons p

    have hFwd2D : ∀ (Q₀ Q₁ : R3) (s_i s_a u₀ : ℝ),
        projXY Q₀ ∉ triHull2D (a, b, c) →
        projXY Q₁ ∉ triHull2D (a, b, c) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          (1 - s) • projXY Q₀ + s • projXY Q₁ ∉ ({a, b, c} : Set (ℝ × ℝ))) →
        0 < s_a → s_a < s_i → s_i < 1 →
        0 < u₀ → u₀ < 1 →
        (1 - s_a) • projXY Q₀ + s_a • projXY Q₁ = (1 - u₀) • a + u₀ • c →
        (1 - s_i) • projXY Q₀ + s_i • projXY Q₁ ∈ triInt2D (a, b, c) →
        ∃ (s_e v₀ : ℝ) (exitAB : Bool),
          let q₀ := projXY Q₀
          let q₁ := projXY Q₁
          let d₀ := q₁ - q₀
          let T2D := triHull2D (a, b, c)
          let q := (1 - s_a) • q₀ + s_a • q₁
          let w := (1 - s_e) • q₀ + s_e • q₁
          let x_i := (1 - s_i) • q₀ + s_i • q₁
          s_i < s_e ∧ s_e < 1 ∧
          0 < v₀ ∧ v₀ < 1 ∧
          x_i ∈ openSegment ℝ q w ∧
          q ∈ T2D ∧ w ∈ T2D ∧
          det2D (c - a) d₀ ≠ 0 ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • q₀ + s • q₁ ∈ T2D ↔ s ∈ Set.Icc s_a s_e) ∧
          (if exitAB then
             w = (1 - v₀) • a + v₀ • b ∧
             (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • q₀ + s • q₁ ∉ segment ℝ b c) ∧
             det2D (b - a) d₀ ≠ 0 ∧
             u₀ * det2D (c - a) d₀ = v₀ * det2D (b - a) d₀
           else
             w = (1 - v₀) • b + v₀ • c ∧
             (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • q₀ + s • q₁ ∉ segment ℝ a b) ∧
             det2D (c - b) d₀ ≠ 0 ∧
             (1 - u₀) * det2D (c - a) d₀ = (1 - v₀) * det2D (c - b) d₀) := by
      intro Q₀ Q₁ s_i s_a u₀ hq₀_out hq₁_out hAv hs_a_pos hs_ai hs_i_lt1 hu₀_pos hu₀_lt1 hq_eq hx_i_int
      let q₀ := projXY Q₀
      let q₁ := projXY Q₁
      let d₀ := q₁ - q₀
      let φ := fun s : ℝ => (1 - s) • q₀ + s • q₁
      have hq_bary := hUniq (1 - u₀) 0 u₀ (φ s_a) (by ring) (by simpa [φ, q₀, q₁] using hq_eq.symm)
      have hα_sa : α (φ s_a) = 1 - u₀ := hq_bary.1.symm
      have hβ_sa : β (φ s_a) = 0 := hq_bary.2.1.symm
      have hγ_sa : γ (φ s_a) = u₀ := hq_bary.2.2.symm
      obtain ⟨hα_si, hβ_si, hγ_si⟩ := hInt2D (φ s_i) hx_i_int
      have hφ_aff : ∀ s : ℝ,
          α (φ s) = (1 - s) * α q₀ + s * α q₁ ∧
          β (φ s) = (1 - s) * β q₀ + s * β q₁ ∧
          γ (φ s) = (1 - s) * γ q₀ + s * γ q₁ := fun s => hAff q₀ q₁ s
      have hβ_slope : 0 < β q₁ - β q₀ := by
        have h1 := (hφ_aff s_a).2.1
        have h2 := (hφ_aff s_i).2.1
        have hdiff : (s_i - s_a) * (β q₁ - β q₀) = β (φ s_i) - β (φ s_a) := by linarith
        rw [hβ_sa, sub_zero] at hdiff
        exact pos_of_pos_mul (sub_pos.mpr hs_ai) (by linarith)
      have hβ_lt_sa : ∀ s < s_a, β (φ s) < 0 := by
        intro s hs
        have h1 := (hφ_aff s_a).2.1
        have h2 := (hφ_aff s).2.1
        have hdiff : β (φ s) = (s - s_a) * (β q₁ - β q₀) := by linarith
        rw [hdiff]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hs) hβ_slope
      have hβ_gt_sa : ∀ s > s_a, 0 < β (φ s) := by
        intro s hs
        have h1 := (hφ_aff s_a).2.1
        have h2 := (hφ_aff s).2.1
        have hdiff : β (φ s) = (s - s_a) * (β q₁ - β q₀) := by linarith
        rw [hdiff]; exact mul_pos (sub_pos.mpr hs) hβ_slope
      have hβ_1 : 0 < β q₁ := by
        have h := hβ_gt_sa 1 (by linarith)
        simpa [φ] using h
      have h_neg_1 : α q₁ < 0 ∨ γ q₁ < 0 := by
        by_contra hnot
        have h1 : 0 ≤ α q₁ := not_lt.mp fun h => hnot (Or.inl h)
        have h2 : 0 ≤ γ q₁ := not_lt.mp fun h => hnot (Or.inr h)
        exact hq₁_out ((hHull2D q₁).mpr ⟨h1, le_of_lt hβ_1, h2⟩)
      let fi_α := (1 - s_i) * α q₀ + s_i * α q₁
      let fi_γ := (1 - s_i) * γ q₀ + s_i * γ q₁
      let s_α : ℝ := s_i + (fi_α / (fi_α - α q₁)) * (1 - s_i)
      let s_γ : ℝ := s_i + (fi_γ / (fi_γ - γ q₁)) * (1 - s_i)
      have hs_α_props : α q₁ < 0 →
          s_i < s_α ∧ s_α < 1 ∧ α (φ s_α) = 0 ∧
          (∀ s < s_α, 0 < α (φ s)) ∧ (∀ s > s_α, α (φ s) < 0) := by
        intro hα1_neg
        have hfi_pos : 0 < fi_α := by dsimp [fi_α]; rw [← (hφ_aff s_i).1]; exact hα_si
        obtain ⟨h1, h2, h3, h4, h5⟩ := aff_exit_root (α q₀) (α q₁) s_i hs_i_lt1 hfi_pos hα1_neg
        exact ⟨h1, h2, by rw [(hφ_aff s_α).1]; exact h3,
          fun s hs => by rw [(hφ_aff s).1]; exact h4 s hs,
          fun s hs => by rw [(hφ_aff s).1]; exact h5 s hs⟩
      have hs_γ_props : γ q₁ < 0 →
          s_i < s_γ ∧ s_γ < 1 ∧ γ (φ s_γ) = 0 ∧
          (∀ s < s_γ, 0 < γ (φ s)) ∧ (∀ s > s_γ, γ (φ s) < 0) := by
        intro hγ1_neg
        have hfi_pos : 0 < fi_γ := by dsimp [fi_γ]; rw [← (hφ_aff s_i).2.2]; exact hγ_si
        obtain ⟨h1, h2, h3, h4, h5⟩ := aff_exit_root (γ q₀) (γ q₁) s_i hs_i_lt1 hfi_pos hγ1_neg
        exact ⟨h1, h2, by rw [(hφ_aff s_γ).2.2]; exact h3,
          fun s hs => by rw [(hφ_aff s).2.2]; exact h4 s hs,
          fun s hs => by rw [(hφ_aff s).2.2]; exact h5 s hs⟩
      have hs_ne : α q₁ < 0 → γ q₁ < 0 → s_α ≠ s_γ := by
        intro hα1 hγ1 heq
        obtain ⟨hgt, hlt, hα0_eq, _, _⟩ := hs_α_props hα1
        obtain ⟨_, _, hγ0_eq, _, _⟩ := hs_γ_props hγ1
        rw [← heq] at hγ0_eq
        have hβ1_eq : β (φ s_α) = 1 := by have := hSum (φ s_α); linarith
        have hφ_b : φ s_α = b := by
          rw [← hRecons (φ s_α), hα0_eq, hβ1_eq, hγ0_eq]; simp
        exact hAv s_α ⟨by linarith, by linarith⟩ (by dsimp [φ, q₀, q₁] at hφ_b; simp [hφ_b])

      have hdet_ca : det2D (c - a) d₀ ≠ 0 := by
        intro hzero
        have hβ_diff : (β q₁ - β q₀) * D = -det2D (c - a) d₀ := by
          have h1 : β q₁ * D = det2D (q₁ - a) (c - a) := div_mul_cancel₀ _ hD
          have h0 : β q₀ * D = det2D (q₀ - a) (c - a) := div_mul_cancel₀ _ hD
          calc
            (β q₁ - β q₀) * D = β q₁ * D - β q₀ * D := by ring
            _ = det2D (q₁ - a) (c - a) - det2D (q₀ - a) (c - a) := by rw [h1, h0]
            _ = -det2D (c - a) d₀ := by dsimp [d₀, det2D]; ring
        rw [hzero, neg_zero] at hβ_diff
        exact mul_ne_zero (ne_of_gt hβ_slope) hD hβ_diff

      have hq_in_T : φ s_a ∈ triHull2D (a, b, c) :=
        (hHull2D (φ s_a)).mpr ⟨by linarith, by linarith, by linarith⟩

      by_cases hBranchAB : γ q₁ < 0 ∧ (0 ≤ α q₁ ∨ s_γ < s_α)
      · obtain ⟨hγ1_neg, hα_or⟩ := hBranchAB
        obtain ⟨hs_i_lt_e, hs_e_lt1, hγ_se, hγ_lt_se, hγ_gt_se⟩ := hs_γ_props hγ1_neg
        have hβ_se : 0 < β (φ s_γ) := hβ_gt_sa s_γ (by linarith)
        have hα_pos_on : ∀ s ∈ Set.Icc s_a s_γ, 0 < α (φ s) := by
          intro s ⟨hs1, hs2⟩
          by_cases hα1_neg : α q₁ < 0
          · rcases hα_or with hα1_nonneg | hγ_lt_α
            · linarith
            · exact (hs_α_props hα1_neg).2.2.2.1 s (by linarith)
          · rw [(hφ_aff s).1]
            exact aff_pos_interp (α q₀) (α q₁) s_a s hs1 (by linarith)
              (by rw [← (hφ_aff s_a).1]; linarith) (not_lt.mp hα1_neg)
        have hα_se : 0 < α (φ s_γ) := hα_pos_on s_γ ⟨by linarith, le_rfl⟩
        let v₀ := β (φ s_γ)
        have hv₀_pos : 0 < v₀ := hβ_se
        have hv₀_lt1 : v₀ < 1 := by
          have := hSum (φ s_γ)
          dsimp [v₀]; linarith
        have hw_eq : φ s_γ = (1 - v₀) • a + v₀ • b := by
          have hα_v : α (φ s_γ) = 1 - v₀ := by have := hSum (φ s_γ); dsimp [v₀]; linarith
          calc
            φ s_γ = α (φ s_γ) • a + β (φ s_γ) • b + γ (φ s_γ) • c := (hRecons _).symm
            _ = (1 - v₀) • a + v₀ • b := by rw [hα_v, hγ_se]; simp [v₀]
        have hw_in_T : φ s_γ ∈ triHull2D (a, b, c) :=
          (hHull2D (φ s_γ)).mpr ⟨le_of_lt hα_se, le_of_lt hβ_se, by linarith⟩
        have hx_open : φ s_i ∈ openSegment ℝ (φ s_a) (φ s_γ) :=
          collinear_openSeg q₀ q₁ s_a s_i s_γ hs_ai hs_i_lt_e
        have hSlab : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ s ∈ triHull2D (a, b, c) ↔ s ∈ Set.Icc s_a s_γ := by
          intro s _
          rw [hHull2D]
          constructor
          · rintro ⟨_, hβs, hγs⟩
            refine ⟨?_, ?_⟩
            · by_contra hlt; linarith [hβ_lt_sa s (not_le.mp hlt)]
            · by_contra hgt; linarith [hγ_gt_se s (not_le.mp hgt)]
          · rintro ⟨hs1, hs2⟩
            have hαs : 0 ≤ α (φ s) := le_of_lt (hα_pos_on s ⟨hs1, hs2⟩)
            have hβs : 0 ≤ β (φ s) := by
              rcases eq_or_lt_of_le hs1 with rfl | hlt
              · linarith
              · exact le_of_lt (hβ_gt_sa s hlt)
            have hγs : 0 ≤ γ (φ s) := by
              rcases eq_or_lt_of_le hs2 with rfl | hlt
              · linarith
              · exact le_of_lt (hγ_lt_se s hlt)
            exact ⟨hαs, hβs, hγs⟩
        have hAvoidBC : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ s ∉ segment ℝ b c := by
          intro s hs hmem
          have h_in_T : φ s ∈ triHull2D (a, b, c) :=
            segment_subset_convexHull (by simp) (by simp) hmem
          have hs_in := (hSlab s hs).mp h_in_T
          have hα_gt0 := hα_pos_on s hs_in
          rw [segment_eq_image] at hmem
          rcases hmem with ⟨t, _, ht_eq⟩
          have h_un := hUniq 0 (1 - t) t (φ s) (by ring) (by simpa using ht_eq)
          linarith [h_un.1]
        have hΔs : s_γ - s_a ≠ 0 := by linarith
        have hw_sub_q : φ s_γ - φ s_a = (s_γ - s_a) • d₀ := by
          dsimp [φ, d₀]; ext <;> simp <;> ring
        have hw_sub_q' : φ s_γ - φ s_a = v₀ • (b - a) - u₀ • (c - a) := by
          rw [hw_eq]; dsimp [φ, q₀, q₁]; rw [hq_eq]; ext <;> dsimp <;> ring
        have hdet1 : (s_γ - s_a) * det2D (c - a) d₀ = -v₀ * D := by
          have h := congrArg (det2D (c - a)) (hw_sub_q.symm.trans hw_sub_q')
          dsimp [det2D, D] at h ⊢; linarith
        have hdet2 : (s_γ - s_a) * det2D (b - a) d₀ = -u₀ * D := by
          have h := congrArg (det2D (b - a)) (hw_sub_q.symm.trans hw_sub_q')
          dsimp [det2D, D] at h ⊢; linarith
        have hdet_ba : det2D (b - a) d₀ ≠ 0 := by
          intro hz; rw [hz, mul_zero] at hdet2
          exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hu₀_pos)) hD hdet2.symm
        have hdet_rel : u₀ * det2D (c - a) d₀ = v₀ * det2D (b - a) d₀ := by
          apply mul_left_cancel₀ hΔs
          calc
            (s_γ - s_a) * (u₀ * det2D (c - a) d₀) = u₀ * ((s_γ - s_a) * det2D (c - a) d₀) := by ring
            _ = u₀ * (-v₀ * D) := by rw [hdet1]
            _ = v₀ * (-u₀ * D) := by ring
            _ = v₀ * ((s_γ - s_a) * det2D (b - a) d₀) := by rw [← hdet2]
            _ = (s_γ - s_a) * (v₀ * det2D (b - a) d₀) := by ring
        refine ⟨s_γ, v₀, true, hs_i_lt_e, hs_e_lt1, hv₀_pos, hv₀_lt1, hx_open,
          hq_in_T, hw_in_T, hdet_ca, hSlab, ?_⟩
        simp only [↓reduceIte]
        exact ⟨hw_eq, hAvoidBC, hdet_ba, hdet_rel⟩
      · have hα1_neg : α q₁ < 0 := by
          rcases h_neg_1 with hα1 | hγ1
          · exact hα1
          · by_contra hα1_nonneg
            exact hBranchAB ⟨hγ1, Or.inl (not_lt.mp hα1_nonneg)⟩
        obtain ⟨hs_i_lt_e, hs_e_lt1, hα_se, hα_lt_se, hα_gt_se⟩ := hs_α_props hα1_neg
        have hβ_se : 0 < β (φ s_α) := hβ_gt_sa s_α (by linarith)
        have hγ_pos_on : ∀ s ∈ Set.Icc s_a s_α, 0 < γ (φ s) := by
          intro s ⟨hs1, hs2⟩
          by_cases hγ1_neg : γ q₁ < 0
          · have hs_ne' := hs_ne hα1_neg hγ1_neg
            have hα_lt_γ : s_α < s_γ := by
              rcases lt_or_gt_of_ne hs_ne' with hlt | hgt
              · exact hlt
              · exact False.elim (hBranchAB ⟨hγ1_neg, Or.inr hgt⟩)
            exact (hs_γ_props hγ1_neg).2.2.2.1 s (by linarith)
          · rw [(hφ_aff s).2.2]
            exact aff_pos_interp (γ q₀) (γ q₁) s_a s hs1 (by linarith)
              (by rw [← (hφ_aff s_a).2.2]; linarith) (not_lt.mp hγ1_neg)
        have hγ_se : 0 < γ (φ s_α) := hγ_pos_on s_α ⟨by linarith, le_rfl⟩
        let v₀ := γ (φ s_α)
        have hv₀_pos : 0 < v₀ := hγ_se
        have hv₀_lt1 : v₀ < 1 := by
          have := hSum (φ s_α)
          dsimp [v₀]; linarith
        have hw_eq : φ s_α = (1 - v₀) • b + v₀ • c := by
          have hβ_v : β (φ s_α) = 1 - v₀ := by have := hSum (φ s_α); dsimp [v₀]; linarith
          calc
            φ s_α = α (φ s_α) • a + β (φ s_α) • b + γ (φ s_α) • c := (hRecons _).symm
            _ = (1 - v₀) • b + v₀ • c := by rw [hα_se, hβ_v]; simp [v₀]
        have hw_in_T : φ s_α ∈ triHull2D (a, b, c) :=
          (hHull2D (φ s_α)).mpr ⟨by linarith, le_of_lt hβ_se, le_of_lt hγ_se⟩
        have hx_open : φ s_i ∈ openSegment ℝ (φ s_a) (φ s_α) :=
          collinear_openSeg q₀ q₁ s_a s_i s_α hs_ai hs_i_lt_e
        have hSlab : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ s ∈ triHull2D (a, b, c) ↔ s ∈ Set.Icc s_a s_α := by
          intro s _
          rw [hHull2D]
          constructor
          · rintro ⟨hαs, hβs, _⟩
            refine ⟨?_, ?_⟩
            · by_contra hlt; linarith [hβ_lt_sa s (not_le.mp hlt)]
            · by_contra hgt; linarith [hα_gt_se s (not_le.mp hgt)]
          · rintro ⟨hs1, hs2⟩
            have hγs : 0 ≤ γ (φ s) := le_of_lt (hγ_pos_on s ⟨hs1, hs2⟩)
            have hβs : 0 ≤ β (φ s) := by
              rcases eq_or_lt_of_le hs1 with rfl | hlt
              · linarith
              · exact le_of_lt (hβ_gt_sa s hlt)
            have hαs : 0 ≤ α (φ s) := by
              rcases eq_or_lt_of_le hs2 with rfl | hlt
              · linarith
              · exact le_of_lt (hα_lt_se s hlt)
            exact ⟨hαs, hβs, hγs⟩
        have hAvoidAB : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ s ∉ segment ℝ a b := by
          intro s hs hmem
          have h_in_T : φ s ∈ triHull2D (a, b, c) :=
            segment_subset_convexHull (by simp) (by simp) hmem
          have hs_in := (hSlab s hs).mp h_in_T
          have hγ_gt0 := hγ_pos_on s hs_in
          rw [segment_eq_image] at hmem
          rcases hmem with ⟨t, _, ht_eq⟩
          have h_un := hUniq (1 - t) t 0 (φ s) (by ring) (by simpa using ht_eq)
          linarith [h_un.2.2]
        have hΔs : s_α - s_a ≠ 0 := by linarith
        have hw_sub_q : φ s_α - φ s_a = (s_α - s_a) • d₀ := by
          dsimp [φ, d₀]; ext <;> simp <;> ring
        have hw_sub_q' : φ s_α - φ s_a = (1 - u₀) • (c - a) - (1 - v₀) • (c - b) := by
          rw [hw_eq]; dsimp [φ, q₀, q₁]; rw [hq_eq]; ext <;> dsimp <;> ring
        have hdet1 : (s_α - s_a) * det2D (c - a) d₀ = -(1 - v₀) * D := by
          have h := congrArg (det2D (c - a)) (hw_sub_q.symm.trans hw_sub_q')
          dsimp [det2D, D] at h ⊢; linarith
        have hdet2 : (s_α - s_a) * det2D (c - b) d₀ = -(1 - u₀) * D := by
          have h := congrArg (det2D (c - b)) (hw_sub_q.symm.trans hw_sub_q')
          dsimp [det2D, D] at h ⊢; linarith
        have hdet_cb : det2D (c - b) d₀ ≠ 0 := by
          intro hz; rw [hz, mul_zero] at hdet2
          have hu1_ne : -(1 - u₀) ≠ 0 := by linarith
          exact mul_ne_zero hu1_ne hD hdet2.symm
        have hdet_rel : (1 - u₀) * det2D (c - a) d₀ = (1 - v₀) * det2D (c - b) d₀ := by
          apply mul_left_cancel₀ hΔs
          calc
            (s_α - s_a) * ((1 - u₀) * det2D (c - a) d₀)
              = (1 - u₀) * ((s_α - s_a) * det2D (c - a) d₀) := by ring
            _ = (1 - u₀) * (-(1 - v₀) * D) := by rw [hdet1]
            _ = (1 - v₀) * (-(1 - u₀) * D) := by ring
            _ = (1 - v₀) * ((s_α - s_a) * det2D (c - b) d₀) := by rw [← hdet2]
            _ = (s_α - s_a) * ((1 - v₀) * det2D (c - b) d₀) := by ring
        refine ⟨s_α, v₀, false, hs_i_lt_e, hs_e_lt1, hv₀_pos, hv₀_lt1, hx_open,
          hq_in_T, hw_in_T, hdet_ca, hSlab, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hw_eq, hAvoidAB, hdet_cb, hdet_rel⟩

    rcases hBase with ⟨q, hq_seg, hq_ac⟩
    rw [segment_eq_image] at hq_seg
    rcases hq_seg with ⟨s_ac, ⟨hs_ac_0, hs_ac_1⟩, hq_s_ac⟩
    dsimp only at hq_s_ac
    rw [openSegment_eq_image] at hq_ac
    rcases hq_ac with ⟨u, ⟨hu_pos, hu_lt1⟩, hq_u⟩
    dsimp only at hq_u
    let p₀ := projXY P₀
    let p₁ := projXY P₁
    have hq_in_T : q ∈ triHull2D (a, b, c) := by
      have hq_bary3 : (1 - u) • a + (0 : ℝ) • b + u • c = q := by simpa [a, c] using hq_u
      rw [← hq_bary3]
      exact bary3_mem_hull a b c (1 - u) 0 u (by linarith) (by linarith) (by linarith) (by ring)
    have hs_ac_pos : 0 < s_ac := by
      rcases eq_or_lt_of_le hs_ac_0 with rfl | hpos
      · simp at hq_s_ac; subst hq_s_ac; exact False.elim (hp₀_out hq_in_T)
      · exact hpos
    have hs_ac_lt1 : s_ac < 1 := by
      rcases eq_or_lt_of_le hs_ac_1 with rfl | hlt
      · simp at hq_s_ac; subst hq_s_ac; exact False.elim (hp₁_out hq_in_T)
      · exact hlt
    have hs_ac_ne_int : s_ac ≠ s_int := by
      intro heq
      subst heq
      have h1 := (hInt2D q (hq_s_ac ▸ hx_int)).2.1
      have h2 := (hUniq (1 - u) 0 u q (by ring) (by simpa [a, c] using hq_u)).2.1
      linarith

    have h2D : ∃ (s_exit v : ℝ) (exitAB : Bool),
        let d := p₁ - p₀
        let T2D := triHull2D (a, b, c)
        let q_pt := (1 - s_ac) • p₀ + s_ac • p₁
        let w := (1 - s_exit) • p₀ + s_exit • p₁
        let x_int := (1 - s_int) • p₀ + s_int • p₁
        0 < s_exit ∧ s_exit < 1 ∧
        0 < v ∧ v < 1 ∧
        ((s_ac < s_int ∧ s_int < s_exit) ∨ (s_exit < s_int ∧ s_int < s_ac)) ∧
        x_int ∈ openSegment ℝ q_pt w ∧
        q_pt = (1 - u) • a + u • c ∧
        q_pt ∈ T2D ∧ w ∈ T2D ∧
        det2D (c - a) d ≠ 0 ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          (1 - s) • p₀ + s • p₁ ∈ T2D ↔ s ∈ Set.Icc (min s_ac s_exit) (max s_ac s_exit)) ∧
        (if exitAB then
           w = (1 - v) • a + v • b ∧
           (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • p₀ + s • p₁ ∉ segment ℝ b c) ∧
           det2D (b - a) d ≠ 0 ∧
           u * det2D (c - a) d = v * det2D (b - a) d
         else
           w = (1 - v) • b + v • c ∧
           (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • p₀ + s • p₁ ∉ segment ℝ a b) ∧
           det2D (c - b) d ≠ 0 ∧
           (1 - u) * det2D (c - a) d = (1 - v) * det2D (c - b) d) := by
      rcases lt_or_gt_of_ne hs_ac_ne_int with hlt | hgt
      · obtain ⟨s_exit, v, exitAB, hs_ie, hs_e1, hv0, hv1, hx_op, hqT, hwT, hdet_ca, hSlab, hBr⟩ :=
          hFwd2D P₀ P₁ s_int s_ac u hp₀_out hp₁_out hAvoidV hs_ac_pos hlt hs_int.2
            hu_pos hu_lt1 (hq_s_ac.trans hq_u.symm) hx_int
        have hmin : min s_ac s_exit = s_ac := min_eq_left (by linarith)
        have hmax : max s_ac s_exit = s_exit := max_eq_right (by linarith)
        refine ⟨s_exit, v, exitAB, by linarith, hs_e1, hv0, hv1, Or.inl ⟨hlt, hs_ie⟩,
          hx_op, hq_s_ac.trans hq_u.symm, hqT, hwT, hdet_ca, ?_, hBr⟩
        intro s hs; rw [hmin, hmax]; exact hSlab s hs
      · have hswap_pt : ∀ s : ℝ,
            (1 - (1 - s)) • projXY P₁ + (1 - s) • projXY P₀ =
              (1 - s) • projXY P₀ + s • projXY P₁ := by
          intro s; ext <;> simp <;> ring
        have hAvoidV' : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            (1 - s) • projXY P₁ + s • projXY P₀ ∉ ({a, b, c} : Set (ℝ × ℝ)) := by
          intro s hs
          have h1 : (1 - s) • projXY P₁ + s • projXY P₀ =
              (1 - (1 - s)) • projXY P₀ + (1 - s) • projXY P₁ := by
            ext <;> simp <;> ring
          rw [h1]
          exact hAvoidV (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        obtain ⟨s_e', v, exitAB, hs_ie', hs_e1', hv0, hv1, hx_op', hqT', hwT', hdet_ca', hSlab', hBr'⟩ :=
          hFwd2D P₁ P₀ (1 - s_int) (1 - s_ac) u hp₁_out hp₀_out hAvoidV'
            (by linarith) (by linarith) (by linarith [hs_int.1])
            hu_pos hu_lt1 (by rw [hswap_pt]; exact hq_s_ac.trans hq_u.symm)
            (by rw [hswap_pt]; exact hx_int)
        let s_exit := 1 - s_e'
        have hs_e0 : 0 < s_exit := by dsimp [s_exit]; linarith
        have hs_ei : s_exit < s_int := by dsimp [s_exit]; linarith
        have hw_eq_swap : (1 - s_e') • projXY P₁ + s_e' • projXY P₀ =
            (1 - s_exit) • projXY P₀ + s_exit • projXY P₁ := by
          dsimp [s_exit]; ext <;> simp <;> ring
        rw [hswap_pt s_int, hswap_pt s_ac, hw_eq_swap] at hx_op'
        rw [hswap_pt s_ac] at hqT'
        rw [hw_eq_swap] at hwT' hBr'
        have hdet_neg : ∀ x : ℝ × ℝ,
            det2D x (projXY P₀ - projXY P₁) = -det2D x (projXY P₁ - projXY P₀) := by
          intro x; dsimp [det2D]; simp; ring
        have hdet_ca : det2D (c - a) (p₁ - p₀) ≠ 0 := by
          intro hz; apply hdet_ca'; rw [hdet_neg]; dsimp [p₁, p₀] at hz; rw [hz, neg_zero]
        have hmin : min s_ac s_exit = s_exit := min_eq_right (by linarith)
        have hmax : max s_ac s_exit = s_ac := max_eq_left (by linarith)
        refine ⟨s_exit, v, exitAB, hs_e0, by linarith [hs_ac_lt1], hv0, hv1,
          Or.inr ⟨hs_ei, hgt⟩, hx_op', hq_s_ac.trans hq_u.symm, hqT', hwT', hdet_ca, ?_, ?_⟩
        · intro s hs
          rw [hmin, hmax]
          have h1 : (1 - s) • p₀ + s • p₁ =
              (1 - (1 - s)) • projXY P₁ + (1 - s) • projXY P₀ := (hswap_pt s).symm
          rw [h1, hSlab' (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
          dsimp [s_exit]
          constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
        · cases exitAB
          · simp only [Bool.false_eq_true, ↓reduceIte] at hBr' ⊢
            rcases hBr' with ⟨hw_bc, hAvAB', hdet_cb', hrel'⟩
            rw [hdet_neg, hdet_neg] at hrel'
            refine ⟨hw_bc, ?_, ?_, by dsimp [p₀, p₁]; linarith⟩
            · intro s hs
              have h1 : (1 - s) • p₀ + s • p₁ =
                  (1 - (1 - s)) • projXY P₁ + (1 - s) • projXY P₀ := (hswap_pt s).symm
              rw [h1]
              exact hAvAB' (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
            · intro hz; apply hdet_cb'; rw [hdet_neg]; dsimp [p₀, p₁] at hz; rw [hz, neg_zero]
          · simp only [↓reduceIte] at hBr' ⊢
            rcases hBr' with ⟨hw_ab, hAvBC', hdet_ba', hrel'⟩
            rw [hdet_neg, hdet_neg] at hrel'
            refine ⟨hw_ab, ?_, ?_, by dsimp [p₀, p₁]; linarith⟩
            · intro s hs
              have h1 : (1 - s) • p₀ + s • p₁ =
                  (1 - (1 - s)) • projXY P₁ + (1 - s) • projXY P₀ := (hswap_pt s).symm
              rw [h1]
              exact hAvBC' (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
            · intro hz; apply hdet_ba'; rw [hdet_neg]; dsimp [p₀, p₁] at hz; rw [hz, neg_zero]

    obtain ⟨s_exit, v, exitAB, hs_e0, hs_e1, hv0, hv1, hBetw, hx_op, hq_ac_eq,
      hqT, hwT, hdet_ca, hSlab, hBr⟩ := h2D

    let zBg := fun s : ℝ => (1 - s) * projZ P₀ + s * projZ P₁
    let zTri := fun s : ℝ => projZ (r3TriLift3D A B C ((1 - s) • p₀ + s • p₁))
    let s_lo := min s_ac s_exit
    let s_hi := max s_ac s_exit
    have hs_lo_ge0 : 0 ≤ s_lo := le_min (le_of_lt hs_ac_pos) (le_of_lt hs_e0)
    have hs_hi_le1 : s_hi ≤ 1 := max_le (le_of_lt hs_ac_lt1) (le_of_lt hs_e1)

    have hz_ne_on : ∀ s ∈ Set.Icc s_lo s_hi, zBg s ≠ zTri s := by
      intro s hs heq
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hs_lo_ge0 hs.1, le_trans hs.2 hs_hi_le1⟩
      have hφ_in_T : (1 - s) • p₀ + s • p₁ ∈ triHull2D (a, b, c) := (hSlab s hs01).mpr hs
      obtain ⟨hαs, hβs, hγs⟩ := (hHull2D _).mp hφ_in_T
      let Pt_seg : R3 := (1 - s) • P₀ + s • P₁
      let Pt_tri : R3 := r3TriLift3D A B C ((1 - s) • p₀ + s • p₁)
      have hseg_mem : Pt_seg ∈ segment ℝ P₀ P₁ := by
        rw [segment_eq_image]; exact ⟨s, hs01, rfl⟩
      have htri_mem : Pt_tri ∈ convexHull ℝ ({A, B, C} : Set R3) :=
        bary3_mem_hull A B C _ _ _ hαs hβs hγs (hSum _)
      have hxy_eq : projXY Pt_seg = projXY Pt_tri := by
        have h1 : projXY Pt_seg = (1 - s) • p₀ + s • p₁ := rfl
        have h2 : projXY Pt_tri = α ((1 - s) • p₀ + s • p₁) • a +
            β ((1 - s) • p₀ + s • p₁) • b + γ ((1 - s) • p₀ + s • p₁) • c := rfl
        rw [h1, h2, hRecons]
      have hz_eq : projZ Pt_seg = projZ Pt_tri := heq
      have hPt_eq : Pt_seg = Pt_tri := by
        ext j; fin_cases j
        · exact (Prod.mk.inj hxy_eq).1
        · exact (Prod.mk.inj hxy_eq).2
        · exact hz_eq
      exact Set.disjoint_left.mp hDisj3D hseg_mem (hPt_eq ▸ htri_mem)

    have hzTri_formula : ∀ p : ℝ × ℝ,
        projZ (r3TriLift3D A B C p) = α p * projZ A + β p * projZ B + γ p * projZ C :=
      fun _ => rfl

    have hz_gap_aff : ∀ (s₁ s₂ t : ℝ),
        (zTri ((1 - t) * s₁ + t * s₂) - zBg ((1 - t) * s₁ + t * s₂)) =
          (1 - t) * (zTri s₁ - zBg s₁) + t * (zTri s₂ - zBg s₂) := by
      intro s₁ s₂ t
      have hpt : (1 - ((1 - t) * s₁ + t * s₂)) • p₀ + ((1 - t) * s₁ + t * s₂) • p₁ =
          (1 - t) • ((1 - s₁) • p₀ + s₁ • p₁) + t • ((1 - s₂) • p₀ + s₂ • p₁) := by
        ext <;> simp <;> ring
      dsimp [zTri, zBg]
      rw [hpt, hzTri_formula, hzTri_formula, hzTri_formula]
      obtain ⟨h1, h2, h3⟩ := hAff ((1 - s₁) • p₀ + s₁ • p₁) ((1 - s₂) • p₀ + s₂ • p₁) t
      rw [h1, h2, h3]
      ring

    have hz_same_sign : ∀ s₁ ∈ Set.Icc s_lo s_hi, ∀ s₂ ∈ Set.Icc s_lo s_hi,
        (zBg s₁ < zTri s₁ ↔ zBg s₂ < zTri s₂) := by
      suffices hdir : ∀ s₁ ∈ Set.Icc s_lo s_hi, ∀ s₂ ∈ Set.Icc s_lo s_hi,
          zBg s₁ < zTri s₁ → zBg s₂ < zTri s₂ by
        intro s₁ hs₁ s₂ hs₂
        exact ⟨hdir s₁ hs₁ s₂ hs₂, hdir s₂ hs₂ s₁ hs₁⟩
      intro s₁ hs₁ s₂ hs₂ hlt₁
      rcases lt_or_gt_of_ne (hz_ne_on s₂ hs₂) with hlt₂ | hgt₂
      · exact hlt₂
      · exfalso
        let g₁ := zTri s₁ - zBg s₁
        let g₂ := zTri s₂ - zBg s₂
        have hg₁ : 0 < g₁ := by dsimp [g₁]; linarith
        have hg₂ : g₂ < 0 := by dsimp [g₂]; linarith
        have hden : 0 < g₁ - g₂ := by linarith
        let t := g₁ / (g₁ - g₂)
        have ht0 : 0 < t := div_pos hg₁ hden
        have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
        let s_mid := (1 - t) * s₁ + t * s₂
        have hs_mid : s_mid ∈ Set.Icc s_lo s_hi := by
          refine ⟨?_, ?_⟩
          · calc
              s_lo = (1 - t) * s_lo + t * s_lo := by ring
              _ ≤ (1 - t) * s₁ + t * s₂ :=
                add_le_add (mul_le_mul_of_nonneg_left hs₁.1 (by linarith))
                  (mul_le_mul_of_nonneg_left hs₂.1 (le_of_lt ht0))
          · calc
              (1 - t) * s₁ + t * s₂ ≤ (1 - t) * s_hi + t * s_hi :=
                add_le_add (mul_le_mul_of_nonneg_left hs₁.2 (by linarith))
                  (mul_le_mul_of_nonneg_left hs₂.2 (le_of_lt ht0))
              _ = s_hi := by ring
        have hzero : zTri s_mid - zBg s_mid = 0 := by
          dsimp [s_mid]
          rw [hz_gap_aff s₁ s₂ t]
          change (1 - t) * g₁ + t * g₂ = 0
          apply mul_right_cancel₀ (ne_of_gt hden)
          have htmul : t * (g₁ - g₂) = g₁ := div_mul_cancel₀ _ (ne_of_gt hden)
          calc
            ((1 - t) * g₁ + t * g₂) * (g₁ - g₂)
              = g₁ * (g₁ - g₂) - (t * (g₁ - g₂)) * (g₁ - g₂) := by ring
            _ = g₁ * (g₁ - g₂) - g₁ * (g₁ - g₂) := by rw [htmul]
            _ = 0 * (g₁ - g₂) := by ring
        exact hz_ne_on s_mid hs_mid (by linarith)

    have hs_ac_mem : s_ac ∈ Set.Icc s_lo s_hi := ⟨min_le_left _ _, le_max_left _ _⟩
    have hs_exit_mem : s_exit ∈ Set.Icc s_lo s_hi := ⟨min_le_right _ _, le_max_right _ _⟩
    have hs_int_mem : s_int ∈ Set.Icc s_lo s_hi := by
      dsimp [s_lo, s_hi]
      rcases hBetw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨le_trans (min_le_left _ _) (le_of_lt h1), le_trans (le_of_lt h2) (le_max_right _ _)⟩
      · exact ⟨le_trans (min_le_right _ _) (le_of_lt h1), le_trans (le_of_lt h2) (le_max_left _ _)⟩

    have hzTri_ac : zTri s_ac = (1 - u) * projZ A + u * projZ C := by
      dsimp [zTri]
      rw [hzTri_formula]
      obtain ⟨h1, h2, h3⟩ := hUniq (1 - u) 0 u _ (by ring) (by simpa using hq_ac_eq.symm)
      rw [← h1, ← h2, ← h3]; ring

    have hzTri_exit : zTri s_exit =
        (if exitAB then (1 - v) * projZ A + v * projZ B
         else (1 - v) * projZ B + v * projZ C) := by
      dsimp [zTri]
      rw [hzTri_formula]
      cases exitAB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hBr ⊢
        obtain ⟨h1, h2, h3⟩ := hUniq 0 (1 - v) v _ (by ring) (by simpa using hBr.1.symm)
        rw [← h1, ← h2, ← h3]; ring
      · simp only [↓reduceIte] at hBr ⊢
        obtain ⟨h1, h2, h3⟩ := hUniq (1 - v) v 0 _ (by ring) (by simpa using hBr.1.symm)
        rw [← h1, ← h2, ← h3]; ring

    exact ⟨s_ac, s_exit, u, v, exitAB,
      hs_ac_pos, hs_ac_lt1, hs_e0, hs_e1, hu_pos, hu_lt1, hv0, hv1,
      hBetw, hx_op, hq_ac_eq, hqT, hwT, hdet_ca, hSlab, hBr,
      hz_ne_on s_int hs_int_mem, hz_ne_on s_ac hs_ac_mem, hz_ne_on s_exit hs_exit_mem,
      hz_same_sign s_ac hs_ac_mem s_int hs_int_mem,
      hz_same_sign s_exit hs_exit_mem s_int hs_int_mem,
      hzTri_ac, hzTri_exit⟩

  have h_s4 : ∀ (a b c x₁₂ q₁ w₁ q₂ w₂ : ℝ × ℝ) (u₁ τ₁ u₂ τ₂ m₀ : ℝ),
      det2D (b - a) (c - a) ≠ 0 →
      x₁₂ ∈ triInt2D (a, b, c) →
      0 < u₁ → u₁ < 1 → 0 < u₂ → u₂ < 1 →
      ((0 < τ₁ ∧ τ₁ < 1) ∨ (1 < τ₁ ∧ τ₁ < 2)) →
      ((0 < τ₂ ∧ τ₂ < 1) ∨ (1 < τ₂ ∧ τ₂ < 2)) →
      q₁ = (1 - u₁) • a + u₁ • c →
      w₁ = r3TriChainPt a b c τ₁ →
      q₂ = (1 - u₂) • a + u₂ • c →
      w₂ = r3TriChainPt a b c τ₂ →
      x₁₂ ∈ openSegment ℝ q₁ w₁ →
      x₁₂ ∈ openSegment ℝ q₂ w₂ →
      det2D (w₁ - q₁) (w₂ - q₂) ≠ 0 →
      u₁ ≠ u₂ ∧ τ₁ ≠ τ₂ ∧
      q₁ ≠ q₂ ∧ w₁ ≠ w₂ ∧
      x₁₂ ∉ ({q₁, q₂, w₁, w₂} : Set (ℝ × ℝ)) ∧
      (@decide (m₀ + τ₁ < m₀ + τ₂) (Classical.propDecidable _)) =
        !(@decide (m₀ + u₁ < m₀ + u₂) (Classical.propDecidable _)) := by
    intro a b c x₁₂ q₁ w₁ q₂ w₂ u₁ τ₁ u₂ τ₂ m₀
      hD hx₁₂_int hu₁_pos hu₁_lt1 hu₂_pos hu₂_lt1 hτ₁ hτ₂ hq₁ hw₁ hq₂ hw₂ hx₁ hx₂ hTrans
    let D := det2D (b - a) (c - a)
    let L : ℝ × ℝ → ℝ := fun x => det2D (w₁ - q₁) (x - q₁) / D
    let κ₁ : ℝ := det2D (w₁ - q₁) (c - a) / D
    have hL_aff : ∀ (x y : ℝ × ℝ) (t : ℝ),
        L ((1 - t) • x + t • y) = (1 - t) * L x + t * L y := by
      intro x y t
      apply mul_right_cancel₀ hD
      have hLx : L x * D = det2D (w₁ - q₁) (x - q₁) := div_mul_cancel₀ _ hD
      have hLy : L y * D = det2D (w₁ - q₁) (y - q₁) := div_mul_cancel₀ _ hD
      have hLxy : L ((1 - t) • x + t • y) * D = det2D (w₁ - q₁) (((1 - t) • x + t • y) - q₁) :=
        div_mul_cancel₀ _ hD
      calc
        L ((1 - t) • x + t • y) * D = det2D (w₁ - q₁) (((1 - t) • x + t • y) - q₁) := hLxy
        _ = (1 - t) * det2D (w₁ - q₁) (x - q₁) + t * det2D (w₁ - q₁) (y - q₁) := by
          dsimp [det2D]; ring
        _ = (1 - t) * (L x * D) + t * (L y * D) := by rw [hLx, hLy]
        _ = ((1 - t) * L x + t * L y) * D := by ring
    have hL_q₁ : L q₁ = 0 := by dsimp [L, det2D]; simp
    have hL_w₁ : L w₁ = 0 := by
      dsimp [L, det2D]
      have : (w₁.1 - q₁.1) * (w₁.2 - q₁.2) - (w₁.2 - q₁.2) * (w₁.1 - q₁.1) = 0 := by ring
      simp [this]
    have hκ₁_pos : 0 < κ₁ := by
      rcases hτ₁ with ⟨h0, h1⟩ | ⟨h1, h2⟩
      · have hw₁_eq : w₁ = (1 - τ₁) • a + τ₁ • b := by
          rw [hw₁]; dsimp [r3TriChainPt]; rw [ite_eq_left_iff.mpr fun h => absurd (le_of_lt h1) h]
        have hdet_eq : det2D (w₁ - q₁) (c - a) = τ₁ * D := by
          rw [hw₁_eq, hq₁]; dsimp [det2D, D]; ring
        dsimp [κ₁]; rw [hdet_eq, mul_div_cancel_right₀ _ hD]; exact h0
      · have hw₁_eq : w₁ = (2 - τ₁) • b + (τ₁ - 1) • c := by
          rw [hw₁]; dsimp [r3TriChainPt]; rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr h1)]
        have hdet_eq : det2D (w₁ - q₁) (c - a) = (2 - τ₁) * D := by
          rw [hw₁_eq, hq₁]; dsimp [det2D, D]; ring
        dsimp [κ₁]; rw [hdet_eq, mul_div_cancel_right₀ _ hD]; linarith
    have hL_a : L a = -u₁ * κ₁ := by
      have hdet : det2D (w₁ - q₁) (a - q₁) = -u₁ * det2D (w₁ - q₁) (c - a) := by
        rw [hq₁]; dsimp [det2D]; ring
      dsimp [L, κ₁]; rw [hdet, mul_div_assoc]
    have hL_c : L c = (1 - u₁) * κ₁ := by
      have hdet : det2D (w₁ - q₁) (c - q₁) = (1 - u₁) * det2D (w₁ - q₁) (c - a) := by
        rw [hq₁]; dsimp [det2D]; ring
      dsimp [L, κ₁]; rw [hdet, mul_div_assoc]
    have hL_a_neg : L a < 0 := by
      rw [hL_a]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hu₁_pos) hκ₁_pos
    have hL_c_pos : 0 < L c := by
      rw [hL_c]; exact mul_pos (sub_pos.mpr hu₁_lt1) hκ₁_pos
    have hL_q₂ : L q₂ = (u₂ - u₁) * κ₁ := by
      rw [hq₂, hL_aff, hL_a, hL_c]; ring

    have hChainSign :
        (L w₂ < 0 → τ₂ < τ₁) ∧ (0 < L w₂ → τ₁ < τ₂) := by
      rcases hτ₁ with ⟨hτ₁_0, hτ₁_1⟩ | ⟨hτ₁_1, hτ₁_2⟩
      · have hw₁_eq : w₁ = (1 - τ₁) • a + τ₁ • b := by
          rw [hw₁]; dsimp [r3TriChainPt]; rw [ite_eq_left_iff.mpr fun h => absurd (le_of_lt hτ₁_1) h]
        have hLb_rel : (1 - τ₁) * L a + τ₁ * L b = 0 := by
          rw [← hL_aff a b τ₁, ← hw₁_eq, hL_w₁]
        have hLb_pos : 0 < L b :=
          pos_of_pos_mul hτ₁_0 (by linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hτ₁_1) hL_a_neg])
        rcases hτ₂ with ⟨hτ₂_0, hτ₂_1⟩ | ⟨hτ₂_1, hτ₂_2⟩
        · have hw₂_eq : L w₂ = (1 - τ₂) * L a + τ₂ * L b := by
            rw [hw₂]; dsimp [r3TriChainPt]
            rw [ite_eq_left_iff.mpr fun h => absurd (le_of_lt hτ₂_1) h, hL_aff]
          have hdiff : (L b - L a) * (τ₂ - τ₁) = L w₂ := by linarith
          have hslope : 0 < L b - L a := by linarith
          exact ⟨fun hneg => sub_neg.mp (neg_of_pos_mul hslope (by linarith)),
                 fun hpos => sub_pos.mp (pos_of_pos_mul hslope (by linarith))⟩
        · have hw₂_eq : L w₂ = (1 - (τ₂ - 1)) * L b + (τ₂ - 1) * L c := by
            have hpt : r3TriChainPt a b c τ₂ = (1 - (τ₂ - 1)) • b + (τ₂ - 1) • c := by
              dsimp [r3TriChainPt]; rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hτ₂_1)]
              congr 1; congr 1; ring
            rw [hw₂, hpt, hL_aff]
          have hw₂_pos : 0 < L w₂ := by
            rw [hw₂_eq]
            exact add_pos (mul_pos (by linarith) hLb_pos) (mul_pos (by linarith) hL_c_pos)
          exact ⟨fun hneg => by linarith, fun _ => by linarith⟩
      · have hw₁_eq : w₁ = (1 - (τ₁ - 1)) • b + (τ₁ - 1) • c := by
          rw [hw₁]; dsimp [r3TriChainPt]
          rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hτ₁_1)]
          congr 1; congr 1; ring
        have hLb_rel : (1 - (τ₁ - 1)) * L b + (τ₁ - 1) * L c = 0 := by
          rw [← hL_aff b c (τ₁ - 1), ← hw₁_eq, hL_w₁]
        have hLb_neg : L b < 0 :=
          neg_of_pos_mul (by linarith : 0 < 1 - (τ₁ - 1))
            (by linarith [mul_pos (sub_pos.mpr hτ₁_1) hL_c_pos])
        rcases hτ₂ with ⟨hτ₂_0, hτ₂_1⟩ | ⟨hτ₂_1, hτ₂_2⟩
        · have hw₂_eq : L w₂ = (1 - τ₂) * L a + τ₂ * L b := by
            rw [hw₂]; dsimp [r3TriChainPt]
            rw [ite_eq_left_iff.mpr fun h => absurd (le_of_lt hτ₂_1) h, hL_aff]
          have hw₂_neg : L w₂ < 0 := by
            rw [hw₂_eq]
            exact add_neg (mul_neg_of_pos_of_neg (by linarith) hL_a_neg)
              (mul_neg_of_pos_of_neg hτ₂_0 hLb_neg)
          exact ⟨fun _ => by linarith, fun hpos => by linarith⟩
        · have hw₂_eq : L w₂ = (1 - (τ₂ - 1)) * L b + (τ₂ - 1) * L c := by
            have hpt : r3TriChainPt a b c τ₂ = (1 - (τ₂ - 1)) • b + (τ₂ - 1) • c := by
              dsimp [r3TriChainPt]; rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hτ₂_1)]
              congr 1; congr 1; ring
            rw [hw₂, hpt, hL_aff]
          have hdiff : (L c - L b) * (τ₂ - τ₁) = L w₂ := by linarith
          have hslope : 0 < L c - L b := by linarith
          exact ⟨fun hneg => sub_neg.mp (neg_of_pos_mul hslope (by linarith)),
                 fun hpos => sub_pos.mp (pos_of_pos_mul hslope (by linarith))⟩

    rw [openSegment_eq_image] at hx₁ hx₂
    rcases hx₁ with ⟨θ₁, ⟨hθ₁_0, hθ₁_1⟩, hx₁_eq⟩
    rcases hx₂ with ⟨θ₂, ⟨hθ₂_0, hθ₂_1⟩, hx₂_eq⟩
    dsimp only at hx₁_eq hx₂_eq
    have hLx₁₂ : L x₁₂ = 0 := by
      rw [← hx₁_eq, hL_aff, hL_q₁, hL_w₁]; ring
    have hRel₂ : (1 - θ₂) * ((u₂ - u₁) * κ₁) + θ₂ * L w₂ = 0 := by
      have h := hL_aff q₂ w₂ θ₂
      rw [hx₂_eq, hLx₁₂, hL_q₂] at h
      exact h.symm

    have hu_ne : u₁ ≠ u₂ := by
      intro heq
      have hq_eq : q₁ = q₂ := by rw [hq₁, hq₂, heq]
      have hvec : θ₁ • (w₁ - q₁) = θ₂ • (w₂ - q₂) := by
        have h1 : x₁₂ - q₁ = θ₁ • (w₁ - q₁) := by rw [← hx₁_eq]; ext <;> simp <;> ring
        have h2 : x₁₂ - q₂ = θ₂ • (w₂ - q₂) := by rw [← hx₂_eq]; ext <;> simp <;> ring
        rw [← h1, ← h2, hq_eq]
      have hdet0 : θ₁ * det2D (w₁ - q₁) (w₂ - q₂) = 0 := by
        have h := congrArg (fun v => det2D v (w₂ - q₂)) hvec
        dsimp [det2D] at h ⊢; linarith
      exact mul_ne_zero (ne_of_gt hθ₁_0) hTrans hdet0

    have hRev : (u₁ < u₂ → τ₂ < τ₁) ∧ (u₂ < u₁ → τ₁ < τ₂) := by
      refine ⟨?_, ?_⟩
      · intro hlt
        have hpos : 0 < (1 - θ₂) * ((u₂ - u₁) * κ₁) :=
          mul_pos (by linarith) (mul_pos (by linarith) hκ₁_pos)
        have hLw₂_neg : L w₂ < 0 := neg_of_pos_mul hθ₂_0 (by linarith)
        exact hChainSign.1 hLw₂_neg
      · intro hgt
        have hneg : (1 - θ₂) * ((u₂ - u₁) * κ₁) < 0 :=
          mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_neg_of_pos (by linarith) hκ₁_pos)
        have hLw₂_pos : 0 < L w₂ := pos_of_pos_mul hθ₂_0 (by linarith)
        exact hChainSign.2 hLw₂_pos

    have hτ_ne : τ₁ ≠ τ₂ := by
      rcases lt_or_gt_of_ne hu_ne with hlt | hgt
      · exact ne_of_gt (hRev.1 hlt)
      · exact ne_of_lt (hRev.2 hgt)

    have hq_ne : q₁ ≠ q₂ := by
      intro heq
      have h := congrArg L heq
      rw [hL_q₁, hL_q₂] at h
      exact mul_ne_zero (sub_ne_zero.mpr hu_ne.symm) (ne_of_gt hκ₁_pos) h.symm

    have hw_ne : w₁ ≠ w₂ := by
      intro heq
      have h := congrArg L heq
      rw [hL_w₁] at h
      have hLw₂_zero : L w₂ = 0 := h.symm
      rw [hLw₂_zero, mul_zero, add_zero] at hRel₂
      exact mul_ne_zero (by linarith) (mul_ne_zero (sub_ne_zero.mpr hu_ne.symm) (ne_of_gt hκ₁_pos)) hRel₂

    have hChain_edge : ∀ τ : ℝ, ((0 < τ ∧ τ < 1) ∨ (1 < τ ∧ τ < 2)) →
        r3TriChainPt a b c τ ∈ triEdges2D (a, b, c) := by
      intro τ hτ
      rcases hτ with ⟨h0, h1⟩ | ⟨h1, h2⟩
      · left; left
        dsimp [r3TriChainPt]; rw [ite_eq_left_iff.mpr fun h => absurd (le_of_lt h1) h, segment_eq_image]
        exact ⟨τ, ⟨le_of_lt h0, le_of_lt h1⟩, rfl⟩
      · left; right
        dsimp [r3TriChainPt]; rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr h1), segment_eq_image]
        refine ⟨τ - 1, ⟨by linarith, by linarith⟩, ?_⟩
        ext <;> dsimp <;> ring

    have hq_edge : ∀ u : ℝ, 0 < u → u < 1 → (1 - u) • a + u • c ∈ triEdges2D (a, b, c) := by
      intro u hu0 hu1
      right
      rw [segment_symm, segment_eq_image]
      exact ⟨u, ⟨le_of_lt hu0, le_of_lt hu1⟩, rfl⟩

    have hx_not_mem : x₁₂ ∉ ({q₁, q₂, w₁, w₂} : Set (ℝ × ℝ)) := by
      rintro (rfl | rfl | rfl | rfl)
      · exact hx₁₂_int.2 (hq₁ ▸ hq_edge u₁ hu₁_pos hu₁_lt1)
      · exact hx₁₂_int.2 (hq₂ ▸ hq_edge u₂ hu₂_pos hu₂_lt1)
      · exact hx₁₂_int.2 (hw₁ ▸ hChain_edge τ₁ hτ₁)
      · exact hx₁₂_int.2 (hw₂ ▸ hChain_edge τ₂ hτ₂)

    have hDecide : (@decide (m₀ + τ₁ < m₀ + τ₂) (Classical.propDecidable _)) =
        !(@decide (m₀ + u₁ < m₀ + u₂) (Classical.propDecidable _)) := by
      rcases lt_or_gt_of_ne hu_ne with hlt | hgt
      · have hτ_gt := hRev.1 hlt
        have h1 : m₀ + u₁ < m₀ + u₂ := by linarith
        have h2 : ¬ (m₀ + τ₁ < m₀ + τ₂) := by linarith
        simp [h1, h2]
      · have hτ_lt := hRev.2 hgt
        have h1 : ¬ (m₀ + u₁ < m₀ + u₂) := by linarith
        have h2 : m₀ + τ₁ < m₀ + τ₂ := by linarith
        simp [h1, h2]

    exact ⟨hu_ne, hτ_ne, hq_ne, hw_ne, hx_not_mem, hDecide⟩

  intro polys₁ polys₂ scs q i L₁ A B C L₂ c₁ k₁ c₂ k₂ hCom hSync hGeom

  have nat_add_Ioo_ne_nat : ∀ (k n : ℕ) (s : ℝ), 0 < s → s < 1 → (k : ℝ) + s ≠ (n : ℝ) := by
    intro k n s hs0 hs1 heq
    rcases lt_or_ge k n with hlt | hge
    · have hle : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
      push_cast at hle; linarith
    · have hle : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hge
      linarith

  have plCurve_edge_eval : ∀ (V : List R3) (k : ℕ) (hk : k < V.length) (s : ℝ),
      0 ≤ s → s < 1 →
      (k : ℝ) + s ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      plCurve V ((k : ℝ) + s) =
        (1 - s) • (V[k]'hk) +
        s • (V[(k + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))) := by
    intro V k hk s hs0 hs1
    have hlen_ne : V.length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hk)
    have hlen_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
    have ht_nonneg : 0 ≤ (k : ℝ) + s := by positivity
    have ht_lt : (k : ℝ) + s < (V.length : ℝ) := by
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ (V.length : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hk)
      push_cast at h1; linarith
    refine ⟨⟨ht_nonneg, ht_lt⟩, ?_⟩
    have hfl_div : Int.floor (((k : ℝ) + s) / (V.length : ℝ)) = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using div_nonneg ht_nonneg (le_of_lt hlen_pos),
        by simpa using (div_lt_one hlen_pos).mpr ht_lt⟩
    have hfl_s : Int.floor ((k : ℝ) + s) = (k : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by simp [hs0], by simp [hs1]⟩
    unfold plCurve
    simp only [hlen_ne, ↓reduceDIte]
    have hs_rem : ((k : ℝ) + s) - (V.length : ℝ) *
        (Int.floor (((k : ℝ) + s) / (V.length : ℝ)) : ℝ) = (k : ℝ) + s := by
      rw [hfl_div]; simp
    simp only [hs_rem, hfl_s, Int.toNat_natCast, Nat.mod_eq_of_lt hk, add_sub_cancel_left]

  have opt_sound : ∀ (polys : List (List R3)),
      RegularCrossingCatalog polys →
      ∀ cU < polys.length, ∀ kU < (polys.getD cU []).length,
      ∀ cO < polys.length, ∀ kO < (polys.getD cO []).length,
      ∀ cr : RawPolyCrossing,
        edgePairCrossingOpt polys cU kU cO kO = some cr →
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
        cr ∈ rawPolyCrossings polys ∧
        edgePairCrossingOpt polys cO kO cU kU = none ∧
        cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO ∧ cr.kO = kO ∧
        0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
        det2D (b2 - b1) (a2 - a1) ≠ 0 ∧
        cr.pt = (1 - cr.sU) • a1 + cr.sU • a2 ∧
        cr.pt = (1 - cr.sO) • b1 + cr.sO • b2 ∧
        (1 - cr.sU) * projZ p1 + cr.sU * projZ p2 <
          (1 - cr.sO) * projZ q1 + cr.sO * projZ q2 ∧
        cr.isPos = @decide (0 < det2D (b2 - b1) (a2 - a1)) (Classical.propDecidable _) := by
    intro polys hCat cU hcU kU hkU cO hcO kO hkO cr hOpt
    have hmem : cr ∈ rawPolyCrossings polys := hCat.2.2.1 cU hcU kU hkU cO hcO kO hkO cr hOpt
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
    let dx1 := a2.1 - a1.1
    let dy1 := a2.2 - a1.2
    let dx2 := b2.1 - b1.1
    let dy2 := b2.2 - b1.2
    let det := dx1 * dy2 - dy1 * dx2
    let rx := b1.1 - a1.1
    let ry := b1.2 - a1.2
    let s := (rx * dy2 - ry * dx2) / det
    let t := (rx * dy1 - ry * dx1) / det
    let zU := projZ p1 + s * (projZ p2 - projZ p1)
    let zO := projZ q1 + t * (projZ q2 - projZ q1)
    let detOU := dx2 * dy1 - dy2 * dx1
    unfold edgePairCrossingOpt at hOpt
    change (if @decide (det = 0) (Classical.propDecidable _) then none
      else if @decide (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO) (Classical.propDecidable _) then
        some { cU := cU, kU := kU, sU := s, cO := cO, kO := kO, sO := t,
               pt := (a1.1 + s * dx1, a1.2 + s * dy1), du := (dx1, dy1), doVec := (dx2, dy2),
               isPos := @decide (0 < detOU) (Classical.propDecidable _) }
      else none) = some cr at hOpt
    by_cases hdet_eq : det = 0
    · rw [decide_eq_true hdet_eq] at hOpt; simp at hOpt
    · have hdet_ne : det ≠ 0 := hdet_eq
      rw [decide_eq_false hdet_ne] at hOpt
      simp only [Bool.false_eq_true, ↓reduceIte] at hOpt
      by_cases hg : 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO
      · have hgd : @decide (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO)
            (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) hg
        rw [hgd] at hOpt
        simp only [↓reduceIte, Option.some.injEq] at hOpt
        rcases hg with ⟨hs0, hs1, ht0, ht1, hzlt⟩
        subst hOpt
        have hdetOU_ne : det2D (b2 - b1) (a2 - a1) ≠ 0 := by
          intro hz; apply hdet_ne; dsimp [det, dx1, dy1, dx2, dy2, det2D] at hz ⊢; linarith
        have hs_mul : s * det = rx * dy2 - ry * dx2 := div_mul_cancel₀ _ hdet_ne
        have ht_mul : t * det = rx * dy1 - ry * dx1 := div_mul_cancel₀ _ hdet_ne
        have hswap_none : edgePairCrossingOpt polys cO kO cU kU = none := by
          unfold edgePairCrossingOpt
          let det' := dx2 * dy1 - dy2 * dx1
          have hdet'_eq : det' = -det := by dsimp [det', det]; ring
          have hdet'_ne : det' ≠ 0 := by rw [hdet'_eq]; exact neg_ne_zero.mpr hdet_ne
          let s' := ((a1.1 - b1.1) * dy1 - (a1.2 - b1.2) * dx1) / det'
          let t' := ((a1.1 - b1.1) * dy2 - (a1.2 - b1.2) * dx2) / det'
          let zU' := projZ q1 + s' * (projZ q2 - projZ q1)
          let zO' := projZ p1 + t' * (projZ p2 - projZ p1)
          change (if @decide (det' = 0) (Classical.propDecidable _) then none
            else if @decide (0 < s' ∧ s' < 1 ∧ 0 < t' ∧ t' < 1 ∧ zU' < zO') (Classical.propDecidable _)
              then _ else none) = none
          rw [decide_eq_false hdet'_ne]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hs'_eq : s' = t := by
            dsimp [s']; rw [(div_eq_iff hdet'_ne).mpr]
            rw [hdet'_eq]; calc
              (a1.1 - b1.1) * dy1 - (a1.2 - b1.2) * dx1 = -(rx * dy1 - ry * dx1) := by
                dsimp [rx, ry]; ring
              _ = -(t * det) := by rw [ht_mul]
              _ = t * -det := by ring
          have ht'_eq : t' = s := by
            dsimp [t']; rw [(div_eq_iff hdet'_ne).mpr]
            rw [hdet'_eq]; calc
              (a1.1 - b1.1) * dy2 - (a1.2 - b1.2) * dx2 = -(rx * dy2 - ry * dx2) := by
                dsimp [rx, ry]; ring
              _ = -(s * det) := by rw [hs_mul]
              _ = s * -det := by ring
          have hnot_g' : ¬ (0 < s' ∧ s' < 1 ∧ 0 < t' ∧ t' < 1 ∧ zU' < zO') := by
            rintro ⟨_, _, _, _, hz'⟩
            dsimp [zU', zO'] at hz'
            rw [hs'_eq, ht'_eq] at hz'
            dsimp [zU, zO] at hzlt
            linarith
          have hg'd : @decide (0 < s' ∧ s' < 1 ∧ 0 < t' ∧ t' < 1 ∧ zU' < zO')
              (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) hnot_g'
          rw [hg'd]
          simp
        refine ⟨hmem, hswap_none, rfl, rfl, rfl, rfl, hs0, hs1, ht0, ht1, hdetOU_ne, ?_, ?_, ?_, rfl⟩
        · ext <;> dsimp [dx1, dy1, a1, a2, p1, p2, PU] <;> ring
        · ext
          · apply mul_right_cancel₀ hdet_ne
            calc
              (a1.1 + s * dx1) * det = a1.1 * det + (s * det) * dx1 := by ring
              _ = a1.1 * det + (rx * dy2 - ry * dx2) * dx1 := by rw [hs_mul]
              _ = b1.1 * det + (rx * dy1 - ry * dx1) * dx2 := by dsimp [det, rx, ry]; ring
              _ = b1.1 * det + (t * det) * dx2 := by rw [← ht_mul]
              _ = ((1 - t) • b1 + t • b2).1 * det := by dsimp [dx2]; ring
          · apply mul_right_cancel₀ hdet_ne
            calc
              (a1.2 + s * dy1) * det = a1.2 * det + (s * det) * dy1 := by ring
              _ = a1.2 * det + (rx * dy2 - ry * dx2) * dy1 := by rw [hs_mul]
              _ = b1.2 * det + (rx * dy1 - ry * dx1) * dy2 := by dsimp [det, rx, ry]; ring
              _ = b1.2 * det + (t * det) * dy2 := by rw [← ht_mul]
              _ = ((1 - t) • b1 + t • b2).2 * det := by dsimp [dy2]; ring
        · dsimp only [zU, zO] at hzlt ⊢; linarith
      · have hgd : @decide (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO)
            (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) hg
        rw [hgd] at hOpt; simp at hOpt

  have opt_complete : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (sU sO : ℝ),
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
      0 < sU → sU < 1 → 0 < sO → sO < 1 →
      (1 - sU) • a1 + sU • a2 = (1 - sO) • b1 + sO • b2 →
      det2D (b2 - b1) (a2 - a1) ≠ 0 →
      (1 - sU) * projZ p1 + sU * projZ p2 < (1 - sO) * projZ q1 + sO * projZ q2 →
      ∃ cr : RawPolyCrossing,
        edgePairCrossingOpt polys cU kU cO kO = some cr ∧ cr.sU = sU ∧ cr.sO = sO := by
    intro polys cU kU cO kO sU sO PU PO p1 p2 q1 q2 a1 a2 b1 b2
      hsU0 hsU1 hsO0 hsO1 hpt_eq hdetOU hZ
    let dx1 := a2.1 - a1.1
    let dy1 := a2.2 - a1.2
    let dx2 := b2.1 - b1.1
    let dy2 := b2.2 - b1.2
    let det := dx1 * dy2 - dy1 * dx2
    have hdet_ne : det ≠ 0 := by
      intro hz; apply hdetOU; dsimp [det, dx1, dy1, dx2, dy2, det2D] at hz ⊢; linarith
    have hrx : b1.1 - a1.1 = sU * dx1 - sO * dx2 := by
      have h1 := congrArg Prod.fst hpt_eq
      dsimp [dx1, dx2] at *; linarith
    have hry : b1.2 - a1.2 = sU * dy1 - sO * dy2 := by
      have h2 := congrArg Prod.snd hpt_eq
      dsimp [dy1, dy2] at *; linarith
    have hs_val : ((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det = sU :=
      (div_eq_iff hdet_ne).mpr (by rw [hrx, hry]; dsimp [det]; ring)
    have ht_val : ((b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1) / det = sO :=
      (div_eq_iff hdet_ne).mpr (by rw [hrx, hry]; dsimp [det]; ring)
    unfold edgePairCrossingOpt
    change ∃ cr : RawPolyCrossing,
      (if @decide (det = 0) (Classical.propDecidable _) then none else _) = some cr ∧
      cr.sU = sU ∧ cr.sO = sO
    rw [@decide_eq_false _ (Classical.propDecidable _) hdet_ne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hs_val, ht_val]
    have hz_lt : projZ p1 + sU * (projZ p2 - projZ p1) <
        projZ q1 + sO * (projZ q2 - projZ q1) := by linarith
    have hg : 0 < sU ∧ sU < 1 ∧ 0 < sO ∧ sO < 1 ∧
        projZ p1 + sU * (projZ p2 - projZ p1) < projZ q1 + sO * (projZ q2 - projZ q1) :=
      ⟨hsU0, hsU1, hsO0, hsO1, hz_lt⟩
    rw [@decide_eq_true _ (Classical.propDecidable _) hg]
    simp only [↓reduceIte]
    exact ⟨_, rfl, rfl, rfl⟩

  have opt_diag_none : ∀ (polys : List (List R3)) (c k : ℕ),
      edgePairCrossingOpt polys c k c k = none := by
    intro polys c k
    unfold edgePairCrossingOpt
    dsimp only
    have h0 :
      ((projXY ((polys.getD c []).getD ((k + 1) % (polys.getD c []).length) 0)).1 -
        (projXY ((polys.getD c []).getD k 0)).1) *
      ((projXY ((polys.getD c []).getD ((k + 1) % (polys.getD c []).length) 0)).2 -
        (projXY ((polys.getD c []).getD k 0)).2) -
      ((projXY ((polys.getD c []).getD ((k + 1) % (polys.getD c []).length) 0)).2 -
        (projXY ((polys.getD c []).getD k 0)).2) *
      ((projXY ((polys.getD c []).getD ((k + 1) % (polys.getD c []).length) 0)).1 -
        (projXY ((polys.getD c []).getD k 0)).1) = 0 := by ring
    rw [decide_eq_true h0]
    rfl

  have opt_disj_none : ∀ (polys : List (List R3)),
      RegularCrossingCatalog polys →
      ∀ cU < polys.length, ∀ kU < (polys.getD cU []).length,
      ∀ cO < polys.length, ∀ kO < (polys.getD cO []).length,
      Disjoint (polyEdgeSeg2D polys cU kU) (polyEdgeSeg2D polys cO kO) →
      edgePairCrossingOpt polys cU kU cO kO = none := by
    intro polys hCat cU hcU kU hkU cO hcO kO hkO hDisj
    cases h : edgePairCrossingOpt polys cU kU cO kO with
    | none => rfl
    | some cr =>
        exfalso
        have hs := opt_sound polys hCat cU hcU kU hkU cO hcO kO hkO cr h
        rcases hs with ⟨_, _, _, _, _, _, hsU0, hsU1, hsO0, hsO1, _, hptU, hptO, _, _⟩
        have hmU : cr.pt ∈ polyEdgeSeg2D polys cU kU := by
          unfold polyEdgeSeg2D; rw [segment_eq_image]
          exact ⟨cr.sU, ⟨le_of_lt hsU0, le_of_lt hsU1⟩, hptU.symm⟩
        have hmO : cr.pt ∈ polyEdgeSeg2D polys cO kO := by
          unfold polyEdgeSeg2D; rw [segment_eq_image]
          exact ⟨cr.sO, ⟨le_of_lt hsO0, le_of_lt hsO1⟩, hptO.symm⟩
        exact Set.disjoint_left.mp hDisj hmU hmO

  rcases hCom with ⟨hReg₁, hReg₂, hm_pos, hDetABC, ⟨hlen, hOther, hP₁_eq, hP₂_eq⟩,
    hSelfInt, hDisjOther, _⟩
  rcases hSync with ⟨_, _, hCat₁, hCat₂, _, _, _, _, hShiftPres, hSurj₂, hBgDisj3D, _, _⟩

  let m := L₁.length
  let a := projXY A
  let b := projXY B
  let c := projXY C
  let T2D := triHull2D (a, b, c)

  have hi₂ : i.val < polys₂.length := hlen ▸ i.isLt
  have hP₁_getD : polys₁.getD i.val [] = polys₁[i.val]'i.isLt :=
    List.getD_eq_getElem polys₁ [] i.isLt
  have hP₂_getD : polys₂.getD i.val [] = polys₂[i.val]'hi₂ :=
    List.getD_eq_getElem polys₂ [] hi₂
  have hP₁_cons : polys₁[i.val]'i.isLt = L₁ ++ (A :: C :: L₂) := by
    simpa [List.append_assoc] using hP₁_eq
  have hP₂_cons : polys₂[i.val]'hi₂ = L₁ ++ (A :: B :: C :: L₂) := by
    simpa [List.append_assoc] using hP₂_eq

  have hm1_lt_P₁ : m + 1 < (polys₁[i.val]'i.isLt).length := by
    rw [hP₁_cons, List.length_append]; simp [m]
  have hm_lt_P₁ : m < (polys₁[i.val]'i.isLt).length := Nat.lt_of_succ_lt hm1_lt_P₁
  have hm2_lt_P₂ : m + 2 < (polys₂[i.val]'hi₂).length := by
    rw [hP₂_cons, List.length_append]; simp [m]
  have hm1_lt_P₂ : m + 1 < (polys₂[i.val]'hi₂).length := Nat.lt_of_succ_lt hm2_lt_P₂
  have hm_lt_P₂ : m < (polys₂[i.val]'hi₂).length := Nat.lt_of_succ_lt hm1_lt_P₂

  have hP₁_m : (polys₁[i.val]'i.isLt)[m]'hm_lt_P₁ = A := by
    have h : (L₁ ++ (A :: C :: L₂))[m]'(by rw [List.length_append]; simp [m]) = A := by
      rw [List.getElem_append_right (le_rfl)]; simp
    simpa [hP₁_cons] using h
  have hP₁_m1 : (polys₁[i.val]'i.isLt)[m + 1]'hm1_lt_P₁ = C := by
    have h : (L₁ ++ (A :: C :: L₂))[m + 1]'(by rw [List.length_append]; simp [m]) = C := by
      rw [List.getElem_append_right (Nat.le_succ m)]
      have hsub : m + 1 - L₁.length = 1 := by dsimp [m]; omega
      simp [hsub]
    simpa [hP₁_cons] using h
  have hP₂_m : (polys₂[i.val]'hi₂)[m]'hm_lt_P₂ = A := by
    have h : (L₁ ++ (A :: B :: C :: L₂))[m]'(by rw [List.length_append]; simp [m]) = A := by
      rw [List.getElem_append_right (le_rfl)]; simp
    simpa [hP₂_cons] using h
  have hP₂_m1 : (polys₂[i.val]'hi₂)[m + 1]'hm1_lt_P₂ = B := by
    have h : (L₁ ++ (A :: B :: C :: L₂))[m + 1]'(by rw [List.length_append]; simp [m]) = B := by
      rw [List.getElem_append_right (Nat.le_succ m)]
      have hsub : m + 1 - L₁.length = 1 := by dsimp [m]; omega
      simp [hsub]
    simpa [hP₂_cons] using h
  have hP₂_m2 : (polys₂[i.val]'hi₂)[m + 2]'hm2_lt_P₂ = C := by
    have h : (L₁ ++ (A :: B :: C :: L₂))[m + 2]'(by rw [List.length_append]; simp [m]) = C := by
      rw [List.getElem_append_right (by dsimp [m]; omega)]
      have hsub : m + 2 - L₁.length = 2 := by dsimp [m]; omega
      simp [hsub]
    simpa [hP₂_cons] using h

  have hP₁_getD_m : (polys₁.getD i.val []).getD m 0 = A := by
    rw [hP₁_getD, List.getD_eq_getElem _ 0 hm_lt_P₁, hP₁_m]
  have hP₁_getD_m1_mod :
      (polys₁.getD i.val []).getD ((m + 1) % (polys₁.getD i.val []).length) 0 = C := by
    rw [hP₁_getD, Nat.mod_eq_of_lt hm1_lt_P₁, List.getD_eq_getElem _ 0 hm1_lt_P₁, hP₁_m1]
  have hP₂_getD_m : (polys₂.getD i.val []).getD m 0 = A := by
    rw [hP₂_getD, List.getD_eq_getElem _ 0 hm_lt_P₂, hP₂_m]
  have hP₂_getD_m1_mod :
      (polys₂.getD i.val []).getD ((m + 1) % (polys₂.getD i.val []).length) 0 = B := by
    rw [hP₂_getD, Nat.mod_eq_of_lt hm1_lt_P₂, List.getD_eq_getElem _ 0 hm1_lt_P₂, hP₂_m1]
  have hP₂_getD_m1 : (polys₂.getD i.val []).getD (m + 1) 0 = B := by
    rw [hP₂_getD, List.getD_eq_getElem _ 0 hm1_lt_P₂, hP₂_m1]
  have hP₂_getD_m2_mod :
      (polys₂.getD i.val []).getD ((m + 2) % (polys₂.getD i.val []).length) 0 = C := by
    rw [hP₂_getD, Nat.mod_eq_of_lt hm2_lt_P₂, List.getD_eq_getElem _ 0 hm2_lt_P₂, hP₂_m2]

  have hBgAvoidVerts : ∀ c₀ k₀, IsNonIncBgEdgeIdx polys₁ i m c₀ k₀ →
      let P := polys₁.getD c₀ []
      let P₀ := P.getD k₀ 0
      let P₁ := P.getD ((k₀ + 1) % P.length) 0
      projXY P₀ ∉ T2D → projXY P₁ ∉ T2D →
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) • projXY P₀ + s • projXY P₁ ∉ ({a, b, c} : Set (ℝ × ℝ)) := by
    intro c₀ k₀ hBg P P₀ P₁ hP₀_out hP₁_out s ⟨hs0, hs1⟩ hmem
    have ha_T : a ∈ T2D := subset_convexHull ℝ _ (by simp)
    have hb_T : b ∈ T2D := subset_convexHull ℝ _ (by simp)
    have hc_T : c ∈ T2D := subset_convexHull ℝ _ (by simp)
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le hs0 with rfl | hp
      · exfalso
        simp at hmem
        rcases hmem with h | h | h
        · exact hP₀_out (h ▸ ha_T)
        · exact hP₀_out (h ▸ hb_T)
        · exact hP₀_out (h ▸ hc_T)
      · exact hp
    have hs_lt1 : s < 1 := by
      rcases eq_or_lt_of_le hs1 with rfl | hl
      · exfalso
        simp at hmem
        rcases hmem with h | h | h
        · exact hP₁_out (h ▸ ha_T)
        · exact hP₁_out (h ▸ hb_T)
        · exact hP₁_out (h ▸ hc_T)
      · exact hl
    rcases hBg with ⟨hc₀, hk₀_raw, _, hne_im, _⟩
    have hP_eq : P = polys₁[c₀]'hc₀ := List.getD_eq_getElem polys₁ [] hc₀
    have hk₀ : k₀ < (polys₁[c₀]'hc₀).length := hP_eq ▸ hk₀_raw
    obtain ⟨ht_mem₁, hpl₁⟩ := plCurve_edge_eval (polys₁[c₀]'hc₀) k₀ hk₀ s (le_of_lt hs_pos) hs_lt1
    have hxy₁ : projXY (plCurve (polys₁[c₀]'hc₀) ((k₀ : ℝ) + s)) =
        (1 - s) • projXY P₀ + s • projXY P₁ := by
      rw [hpl₁]
      have h0 : P₀ = (polys₁[c₀]'hc₀)[k₀]'hk₀ := by
        dsimp [P₀]; simp only [hP_eq, List.getD_eq_getElem _ 0 hk₀]
      have h1 : P₁ = (polys₁[c₀]'hc₀)[(k₀ + 1) % (polys₁[c₀]'hc₀).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₀)) := by
        dsimp [P₁]; simp only [hP_eq, List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₀))]
      rw [h0, h1]; unfold projXY; ext <;> simp
    rcases hmem with h_eq_a | h_eq_b | h_eq_c
    · have hA_eq : projXY ((polys₁[i.val]'i.isLt)[m]'hm_lt_P₁) =
          projXY (plCurve (polys₁[c₀]'hc₀) ((k₀ : ℝ) + s)) := by
        rw [hP₁_m, hxy₁]; exact h_eq_a.symm
      have hv := (hReg₁.2.2.1 i ⟨m, hm_lt_P₁⟩ ⟨c₀, hc₀⟩ ((k₀ : ℝ) + s) ht_mem₁ hA_eq).2
      exact nat_add_Ioo_ne_nat k₀ m s hs_pos hs_lt1 hv
    · obtain ⟨hk'₂_raw, hE0, hE1, _⟩ := hShiftPres c₀ hc₀ k₀ hk₀_raw hne_im
      let k' := shiftTriEdge i.val m c₀ k₀
      have hc₀₂ : c₀ < polys₂.length := hlen ▸ hc₀
      have hP₂c_eq : polys₂.getD c₀ [] = polys₂[c₀]'hc₀₂ := List.getD_eq_getElem polys₂ [] hc₀₂
      have hk'₂ : k' < (polys₂[c₀]'hc₀₂).length := hP₂c_eq ▸ hk'₂_raw
      obtain ⟨ht_mem₂, hpl₂⟩ := plCurve_edge_eval (polys₂[c₀]'hc₀₂) k' hk'₂ s (le_of_lt hs_pos) hs_lt1
      have hxy₂ : projXY (plCurve (polys₂[c₀]'hc₀₂) ((k' : ℝ) + s)) =
          (1 - s) • projXY P₀ + s • projXY P₁ := by
        rw [hpl₂]
        have h0 : (polys₂[c₀]'hc₀₂)[k']'hk'₂ = P₀ := by
          rw [← List.getD_eq_getElem _ 0 hk'₂, ← hP₂c_eq]; exact hE0
        have h1 : (polys₂[c₀]'hc₀₂)[(k' + 1) % (polys₂[c₀]'hc₀₂).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk'₂)) = P₁ := by
          rw [← List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk'₂)), ← hP₂c_eq]; exact hE1
        rw [h0, h1]; unfold projXY; ext <;> simp
      have hB_eq : projXY ((polys₂[i.val]'hi₂)[m + 1]'hm1_lt_P₂) =
          projXY (plCurve (polys₂[c₀]'hc₀₂) ((k' : ℝ) + s)) := by
        rw [hP₂_m1, hxy₂]; exact h_eq_b.symm
      have hv := (hReg₂.2.2.1 ⟨i.val, hi₂⟩ ⟨m + 1, hm1_lt_P₂⟩ ⟨c₀, hc₀₂⟩
        ((k' : ℝ) + s) ht_mem₂ hB_eq).2
      exact nat_add_Ioo_ne_nat k' (m + 1) s hs_pos hs_lt1 hv
    · have hC_eq : projXY ((polys₁[i.val]'i.isLt)[m + 1]'hm1_lt_P₁) =
          projXY (plCurve (polys₁[c₀]'hc₀) ((k₀ : ℝ) + s)) := by
        rw [hP₁_m1, hxy₁]; exact h_eq_c.symm
      have hv := (hReg₁.2.2.1 i ⟨m + 1, hm1_lt_P₁⟩ ⟨c₀, hc₀⟩ ((k₀ : ℝ) + s) ht_mem₁ hC_eq).2
      exact nat_add_Ioo_ne_nat k₀ (m + 1) s hs_pos hs_lt1 hv

  have hAB_BC_no_cross : ∀ cU kU cO kO,
      ((cU, kU) = (i.val, m) ∧ (cO, kO) = (i.val, m + 1)) ∨
      ((cU, kU) = (i.val, m + 1) ∧ (cO, kO) = (i.val, m)) →
      edgePairCrossingOpt polys₂ cU kU cO kO = none := by
    intro cU kU cO kO hPair
    cases hOpt : edgePairCrossingOpt polys₂ cU kU cO kO with
    | none => rfl
    | some cr =>
        exfalso
        rcases hPair with ⟨hU, hO⟩ | ⟨hU, hO⟩
        · rcases Prod.mk.inj hU with ⟨rfl, rfl⟩
          rcases Prod.mk.inj hO with ⟨rfl, rfl⟩
          have hs := opt_sound polys₂ hCat₂ i.val hi₂ m (hP₂_getD ▸ hm_lt_P₂)
            i.val hi₂ (m + 1) (hP₂_getD ▸ hm1_lt_P₂) cr hOpt
          rcases hs with ⟨_, _, _, _, _, _, _, _, hsO0, _, _, hptU, hptO, _, _⟩
          rw [hP₂_getD_m, hP₂_getD_m1_mod] at hptU
          rw [hP₂_getD_m1, hP₂_getD_m2_mod] at hptO
          have heq := hptU.symm.trans hptO
          have hrel : (1 - cr.sU - cr.sO) • (b - a) + cr.sO • (c - a) = (0, 0) := by
            have h1 := congrArg Prod.fst heq
            have h2 := congrArg Prod.snd heq
            dsimp [a, b, c] at *; ext <;> dsimp <;> linarith
          have hdet0 : cr.sO * det2D (b - a) (c - a) = 0 := by
            have h := congrArg (det2D (b - a)) hrel
            dsimp [det2D] at h ⊢; linarith
          exact mul_ne_zero (ne_of_gt hsO0) hDetABC hdet0
        · rcases Prod.mk.inj hU with ⟨rfl, rfl⟩
          rcases Prod.mk.inj hO with ⟨rfl, rfl⟩
          have hs := opt_sound polys₂ hCat₂ i.val hi₂ (m + 1) (hP₂_getD ▸ hm1_lt_P₂)
            i.val hi₂ m (hP₂_getD ▸ hm_lt_P₂) cr hOpt
          rcases hs with ⟨_, _, _, _, _, _, hsU0, _, _, _, _, hptU, hptO, _, _⟩
          rw [hP₂_getD_m1, hP₂_getD_m2_mod] at hptU
          rw [hP₂_getD_m, hP₂_getD_m1_mod] at hptO
          have heq := hptO.symm.trans hptU
          have hrel : (1 - cr.sO - cr.sU) • (b - a) + cr.sU • (c - a) = (0, 0) := by
            have h1 := congrArg Prod.fst heq
            have h2 := congrArg Prod.snd heq
            dsimp [a, b, c] at *; ext <;> dsimp <;> linarith
          have hdet0 : cr.sU * det2D (b - a) (c - a) = 0 := by
            have h := congrArg (det2D (b - a)) hrel
            dsimp [det2D] at h ⊢; linarith
          exact mul_ne_zero (ne_of_gt hsU0) hDetABC hdet0

  have slab_symm : ∀ (ck : ℕ × ℕ) (p₁ q₁ p₂ q₂ : ℝ),
      HasR3StrandSlab polys₁ polys₂ i m T2D ck p₁ q₁ p₂ q₂ →
      HasR3StrandSlab polys₁ polys₂ i m T2D ck q₁ p₁ q₂ p₂ := by
    intro ck p₁ q₁ p₂ q₂ ⟨h1, h2, hne1, hne2, hdec, hCases⟩
    have hdec' : (@decide (q₂ < p₂) (Classical.propDecidable _)) =
        !(@decide (q₁ < p₁) (Classical.propDecidable _)) := by
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1 <;>
        rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · have : (@decide (p₂ < q₂) (Classical.propDecidable _)) = true := decide_eq_true hlt2
        have : (@decide (p₁ < q₁) (Classical.propDecidable _)) = true := decide_eq_true hlt1
        simp_all
      · have hnp1 : ¬ (q₁ < p₁) := not_lt.mpr (le_of_lt hlt1)
        simp [hgt2, hnp1]
      · have hnp2 : ¬ (q₂ < p₂) := not_lt.mpr (le_of_lt hlt2)
        simp [hnp2, hgt1]
      · have hnp1 : ¬ (p₁ < q₁) := not_lt.mpr (le_of_lt hgt1)
        have hnp2 : ¬ (p₂ < q₂) := not_lt.mpr (le_of_lt hgt2)
        simp [hnp1, hnp2] at hdec
    refine ⟨h1, h2, hne1.symm, hne2.symm, hdec', ?_⟩
    rcases hCases with ⟨hck, hp1, hq1, hp2, hq2⟩ | ⟨hBg, s_lo, s_hi, hlo, hlohi, hhi, hp1, hq1, hp2, hq2, hiff⟩
    · exact Or.inl ⟨hck, hq1, hp1, hq2, hp2⟩
    · exact Or.inr ⟨hBg, s_lo, s_hi, hlo, hlohi, hhi, hq1, hp1, hq2, hp2, hiff⟩

  have build_mv_crossings : ∀ (c_r k_r : ℕ) (P_0 P_1 : R3)
      (s_int s_ac s_exit u_r v_r : ℝ) (exitAB_r : Bool),
      let k_r' := shiftTriEdge i.val m c_r k_r
      let k_mv := if exitAB_r then m else m + 1
      let k_unused := if exitAB_r then m + 1 else m
      let τ_r := if exitAB_r then v_r else 1 + v_r
      let zBg_s := fun s : ℝ => (1 - s) * projZ P_0 + s * projZ P_1
      let zTri_int := projZ (r3TriLift3D A B C ((1 - s_int) • projXY P_0 + s_int • projXY P_1))
      c_r < polys₁.length →
      k_r < (polys₁.getD c_r []).length →
      k_r' < (polys₂.getD c_r []).length →
      P_0 = (polys₁.getD c_r []).getD k_r 0 →
      P_1 = (polys₁.getD c_r []).getD ((k_r + 1) % (polys₁.getD c_r []).length) 0 →
      (polys₂.getD c_r []).getD k_r' 0 = P_0 →
      (polys₂.getD c_r []).getD ((k_r' + 1) % (polys₂.getD c_r []).length) 0 = P_1 →
      0 < s_ac → s_ac < 1 → 0 < s_exit → s_exit < 1 →
      0 < u_r → u_r < 1 → 0 < v_r → v_r < 1 →
      (1 - s_ac) • projXY P_0 + s_ac • projXY P_1 = (1 - u_r) • a + u_r • c →
      det2D (c - a) (projXY P_1 - projXY P_0) ≠ 0 →
      (if exitAB_r then
         (1 - s_exit) • projXY P_0 + s_exit • projXY P_1 = (1 - v_r) • a + v_r • b ∧
         (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • projXY P_0 + s • projXY P_1 ∉ segment ℝ b c) ∧
         det2D (b - a) (projXY P_1 - projXY P_0) ≠ 0 ∧
         u_r * det2D (c - a) (projXY P_1 - projXY P_0) =
           v_r * det2D (b - a) (projXY P_1 - projXY P_0)
       else
         (1 - s_exit) • projXY P_0 + s_exit • projXY P_1 = (1 - v_r) • b + v_r • c ∧
         (∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • projXY P_0 + s • projXY P_1 ∉ segment ℝ a b) ∧
         det2D (c - b) (projXY P_1 - projXY P_0) ≠ 0 ∧
         (1 - u_r) * det2D (c - a) (projXY P_1 - projXY P_0) =
           (1 - v_r) * det2D (c - b) (projXY P_1 - projXY P_0)) →
      zBg_s s_int ≠ zTri_int →
      zBg_s s_ac ≠ projZ (r3TriLift3D A B C ((1 - s_ac) • projXY P_0 + s_ac • projXY P_1)) →
      zBg_s s_exit ≠ projZ (r3TriLift3D A B C ((1 - s_exit) • projXY P_0 + s_exit • projXY P_1)) →
      (zBg_s s_ac < projZ (r3TriLift3D A B C ((1 - s_ac) • projXY P_0 + s_ac • projXY P_1)) ↔
        zBg_s s_int < zTri_int) →
      (zBg_s s_exit < projZ (r3TriLift3D A B C ((1 - s_exit) • projXY P_0 + s_exit • projXY P_1)) ↔
        zBg_s s_int < zTri_int) →
      projZ (r3TriLift3D A B C ((1 - s_ac) • projXY P_0 + s_ac • projXY P_1)) =
        (1 - u_r) * projZ A + u_r * projZ C →
      projZ (r3TriLift3D A B C ((1 - s_exit) • projXY P_0 + s_exit • projXY P_1)) =
        (if exitAB_r then (1 - v_r) * projZ A + v_r * projZ B
         else (1 - v_r) * projZ B + v_r * projZ C) →
      edgePairCrossingOpt polys₂ c_r k_r' i.val k_unused = none ∧
      edgePairCrossingOpt polys₂ i.val k_unused c_r k_r' = none ∧
      (zBg_s s_int < zTri_int →
        ∃ cr₁ cr₂ : RawPolyCrossing,
          cr₁ ∈ rawPolyCrossings polys₁ ∧
          cr₂ ∈ rawPolyCrossings polys₂ ∧
          edgePairCrossingOpt polys₁ c_r k_r i.val m = some cr₁ ∧
          edgePairCrossingOpt polys₁ i.val m c_r k_r = none ∧
          edgePairCrossingOpt polys₂ c_r k_r' i.val k_mv = some cr₂ ∧
          edgePairCrossingOpt polys₂ i.val k_mv c_r k_r' = none ∧
          (cr₁.cU, cr₁.kU) = (c_r, k_r) ∧ (cr₁.cO, cr₁.kO) = (i.val, m) ∧
          cr₁.sU = s_ac ∧ cr₁.sO = u_r ∧
          cr₁.pt = (1 - s_ac) • projXY P_0 + s_ac • projXY P_1 ∧
          (cr₂.cU, cr₂.kU) = (c_r, k_r') ∧ (cr₂.cO, cr₂.kO) = (i.val, k_mv) ∧
          cr₂.sU = s_exit ∧ cr₂.sO = v_r ∧
          (cr₂.kO : ℝ) + cr₂.sO = (m : ℝ) + τ_r ∧
          IsR3ShiftedSlot i.val m (i.val, m) cr₂.cO cr₂.kO ∧
          IsR3ShiftedSlot i.val m (c_r, k_r) cr₂.cU cr₂.kU ∧
          cr₂.pt = (1 - s_exit) • projXY P_0 + s_exit • projXY P_1 ∧
          cr₂.isPos = cr₁.isPos) ∧
      (¬ (zBg_s s_int < zTri_int) →
        ∃ cr₁ cr₂ : RawPolyCrossing,
          cr₁ ∈ rawPolyCrossings polys₁ ∧
          cr₂ ∈ rawPolyCrossings polys₂ ∧
          edgePairCrossingOpt polys₁ i.val m c_r k_r = some cr₁ ∧
          edgePairCrossingOpt polys₁ c_r k_r i.val m = none ∧
          edgePairCrossingOpt polys₂ i.val k_mv c_r k_r' = some cr₂ ∧
          edgePairCrossingOpt polys₂ c_r k_r' i.val k_mv = none ∧
          (cr₁.cU, cr₁.kU) = (i.val, m) ∧ (cr₁.cO, cr₁.kO) = (c_r, k_r) ∧
          cr₁.sU = u_r ∧ cr₁.sO = s_ac ∧
          cr₁.pt = (1 - s_ac) • projXY P_0 + s_ac • projXY P_1 ∧
          (cr₂.cU, cr₂.kU) = (i.val, k_mv) ∧ (cr₂.cO, cr₂.kO) = (c_r, k_r') ∧
          cr₂.sU = v_r ∧ cr₂.sO = s_exit ∧
          (cr₂.kU : ℝ) + cr₂.sU = (m : ℝ) + τ_r ∧
          IsR3ShiftedSlot i.val m (i.val, m) cr₂.cU cr₂.kU ∧
          IsR3ShiftedSlot i.val m (c_r, k_r) cr₂.cO cr₂.kO ∧
          cr₂.pt = (1 - s_exit) • projXY P_0 + s_exit • projXY P_1 ∧
          cr₂.isPos = cr₁.isPos) := by
    intro c_r k_r P_0 P_1 s_int s_ac s_exit u_r v_r exitAB_r
      k_r' k_mv k_unused τ_r zBg_s zTri_int
      hc_r1 hk_r1 hk_r'2 hP0_1 hP1_1 hP0_2 hP1_2
      hs_ac0 hs_ac1 hs_ex0 hs_ex1 hu0 hu1 hv0 hv1
      hq_eq hdet_ca hBr hz_int_ne hz_ac_ne hz_ex_ne hz_ac_iff hz_ex_iff hzTri_ac hzTri_ex
    have hc_r2 : c_r < polys₂.length := hlen ▸ hc_r1
    have hne_im_r : (c_r, k_r) ≠ (i.val, m) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [hP0_1, hP1_1, hP₁_getD_m, hP₁_getD_m1_mod] at hdet_ca
      exact hdet_ca (by dsimp [a, c, det2D]; ring)
    have hk_unused_lt : k_unused < (polys₂.getD i.val []).length := by
      dsimp [k_unused]; rw [hP₂_getD]
      cases exitAB_r <;> simp [hm_lt_P₂, hm1_lt_P₂]
    have hk_mv_lt : k_mv < (polys₂.getD i.val []).length := by
      dsimp [k_mv]; rw [hP₂_getD]
      cases exitAB_r <;> simp [hm_lt_P₂, hm1_lt_P₂]
    have hDisj_unused : Disjoint (polyEdgeSeg2D polys₂ c_r k_r')
        (polyEdgeSeg2D polys₂ i.val k_unused) := by
      rw [Set.disjoint_left]
      intro pt hpt_bg hpt_un
      change pt ∈ segment ℝ (projXY ((polys₂.getD c_r []).getD k_r' 0))
        (projXY ((polys₂.getD c_r []).getD ((k_r' + 1) % (polys₂.getD c_r []).length) 0)) at hpt_bg
      change pt ∈ segment ℝ (projXY ((polys₂.getD i.val []).getD k_unused 0))
        (projXY ((polys₂.getD i.val []).getD ((k_unused + 1) % (polys₂.getD i.val []).length) 0)) at hpt_un
      rw [hP0_2, hP1_2, segment_eq_image] at hpt_bg
      rcases hpt_bg with ⟨s, hs, rfl⟩
      dsimp only at hpt_un
      dsimp [k_unused] at hpt_un
      cases exitAB_r
      · simp only [Bool.false_eq_true, ↓reduceIte] at hBr hpt_un
        rw [hP₂_getD_m, hP₂_getD_m1_mod] at hpt_un
        exact hBr.2.1 s hs hpt_un
      · simp only [↓reduceIte] at hBr hpt_un
        rw [hP₂_getD_m1, hP₂_getD_m2_mod] at hpt_un
        exact hBr.2.1 s hs hpt_un
    have hUnused_none₁ :=
      opt_disj_none polys₂ hCat₂ c_r hc_r2 k_r' hk_r'2 i.val hi₂ k_unused hk_unused_lt hDisj_unused
    have hUnused_none₂ :=
      opt_disj_none polys₂ hCat₂ i.val hi₂ k_unused hk_unused_lt c_r hc_r2 k_r' hk_r'2 hDisj_unused.symm
    let Mv2_0 := (polys₂.getD i.val []).getD k_mv 0
    let Mv2_1 := (polys₂.getD i.val []).getD ((k_mv + 1) % (polys₂.getD i.val []).length) 0
    have hw_mv_eq : (1 - s_exit) • projXY P_0 + s_exit • projXY P_1 =
        (1 - v_r) • projXY Mv2_0 + v_r • projXY Mv2_1 := by
      dsimp [Mv2_0, Mv2_1, k_mv]
      cases exitAB_r
      · simp only [Bool.false_eq_true, ↓reduceIte] at hBr ⊢
        rw [hP₂_getD_m1, hP₂_getD_m2_mod]; exact hBr.1
      · simp only [↓reduceIte] at hBr ⊢
        rw [hP₂_getD_m, hP₂_getD_m1_mod]; exact hBr.1
    have hz_mv_eq : (1 - v_r) * projZ Mv2_0 + v_r * projZ Mv2_1 =
        projZ (r3TriLift3D A B C ((1 - s_exit) • projXY P_0 + s_exit • projXY P_1)) := by
      rw [hzTri_ex]
      dsimp [Mv2_0, Mv2_1, k_mv]
      cases exitAB_r
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hP₂_getD_m1, hP₂_getD_m2_mod]
      · simp only [↓reduceIte]
        rw [hP₂_getD_m, hP₂_getD_m1_mod]
    have hdet_mv2 : det2D (projXY Mv2_1 - projXY Mv2_0) (projXY P_1 - projXY P_0) ≠ 0 ∧
        ∃ κ₁ κ₂ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧
          κ₁ * det2D (c - a) (projXY P_1 - projXY P_0) =
          κ₂ * det2D (projXY Mv2_1 - projXY Mv2_0) (projXY P_1 - projXY P_0) := by
      dsimp [Mv2_0, Mv2_1, k_mv]
      cases exitAB_r
      · simp only [Bool.false_eq_true, ↓reduceIte] at hBr ⊢
        rw [hP₂_getD_m1, hP₂_getD_m2_mod]
        exact ⟨hBr.2.2.1, 1 - u_r, 1 - v_r, sub_pos.mpr hu1, sub_pos.mpr hv1, hBr.2.2.2⟩
      · simp only [↓reduceIte] at hBr ⊢
        rw [hP₂_getD_m, hP₂_getD_m1_mod]
        exact ⟨hBr.2.2.1, u_r, v_r, hu0, hv0, hBr.2.2.2⟩
    obtain ⟨hdet_mv2_ne, κ₁, κ₂, hκ₁, hκ₂, hκ_rel⟩ := hdet_mv2
    have hSignIffs := sign_iff_of_pos_rel hκ₁ hκ₂ hκ_rel
    have hk_mv_tau : (k_mv : ℝ) + v_r = (m : ℝ) + τ_r := by
      dsimp [k_mv, τ_r]
      cases exitAB_r
      · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
      · simp only [↓reduceIte]
    have hSlot_mv : IsR3ShiftedSlot i.val m (i.val, m) i.val k_mv := by
      unfold IsR3ShiftedSlot; rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
      refine ⟨rfl, ?_⟩
      dsimp [k_mv]; cases exitAB_r <;> simp
    have hSlot_bg : IsR3ShiftedSlot i.val m (c_r, k_r) c_r k_r' := by
      unfold IsR3ShiftedSlot; rw [ite_eq_right_iff.mpr fun h => absurd h hne_im_r]; exact ⟨rfl, rfl⟩

    refine ⟨hUnused_none₁, hUnused_none₂, ?_, ?_⟩
    · intro hz_lt_int
      have hz_ac_lt : zBg_s s_ac < (1 - u_r) * projZ A + u_r * projZ C := by
        rw [← hzTri_ac]; exact hz_ac_iff.mpr hz_lt_int
      have hz_ex_lt : zBg_s s_exit < (1 - v_r) * projZ Mv2_0 + v_r * projZ Mv2_1 := by
        rw [hz_mv_eq]; exact hz_ex_iff.mpr hz_lt_int
      obtain ⟨cr₁, hOpt₁, hcr₁_sU, hcr₁_sO⟩ :=
        opt_complete polys₁ c_r k_r i.val m s_ac u_r hs_ac0 hs_ac1 hu0 hu1
          (by rw [← hP0_1, ← hP1_1, hP₁_getD_m, hP₁_getD_m1_mod]; exact hq_eq)
          (by rw [← hP0_1, ← hP1_1, hP₁_getD_m, hP₁_getD_m1_mod]; exact hdet_ca)
          (by rw [← hP0_1, ← hP1_1, hP₁_getD_m, hP₁_getD_m1_mod]; exact hz_ac_lt)
      obtain ⟨hcr₁_mem, hOpt₁_rev, hcU₁, hkU₁, hcO₁, hkO₁, _, _, _, _, _, hpt₁, _, _, hpos₁⟩ :=
        opt_sound polys₁ hCat₁ c_r hc_r1 k_r hk_r1 i.val i.isLt m (hP₁_getD ▸ hm_lt_P₁) cr₁ hOpt₁
      obtain ⟨cr₂, hOpt₂, hcr₂_sU, hcr₂_sO⟩ :=
        opt_complete polys₂ c_r k_r' i.val k_mv s_exit v_r hs_ex0 hs_ex1 hv0 hv1
          (by rw [hP0_2, hP1_2]; exact hw_mv_eq)
          (by rw [hP0_2, hP1_2]; exact hdet_mv2_ne)
          (by rw [hP0_2, hP1_2]; exact hz_ex_lt)
      obtain ⟨hcr₂_mem, hOpt₂_rev, hcU₂, hkU₂, hcO₂, hkO₂, _, _, _, _, _, hpt₂, _, _, hpos₂⟩ :=
        opt_sound polys₂ hCat₂ c_r hc_r2 k_r' hk_r'2 i.val hi₂ k_mv hk_mv_lt cr₂ hOpt₂
      have hpos_eq : cr₂.isPos = cr₁.isPos := by
        rw [hpos₂, hpos₁, hP0_2, hP1_2, ← hP0_1, ← hP1_1, hP₁_getD_m, hP₁_getD_m1_mod]
        exact decide_eq_decide.mpr hSignIffs.1
      refine ⟨cr₁, cr₂, hcr₁_mem, hcr₂_mem, hOpt₁, hOpt₁_rev, hOpt₂, hOpt₂_rev,
        Prod.ext hcU₁ hkU₁, Prod.ext hcO₁ hkO₁, hcr₁_sU, hcr₁_sO,
        by rw [hpt₁, hcr₁_sU, ← hP0_1, ← hP1_1],
        Prod.ext hcU₂ hkU₂, Prod.ext hcO₂ hkO₂, hcr₂_sU, hcr₂_sO,
        by rw [hkO₂, hcr₂_sO, hk_mv_tau],
        by rw [hcO₂, hkO₂]; exact hSlot_mv,
        by rw [hcU₂, hkU₂]; exact hSlot_bg,
        by rw [hpt₂, hcr₂_sU, hP0_2, hP1_2],
        hpos_eq⟩
    · intro hnot_lt
      have hz_ac_gt : (1 - u_r) * projZ A + u_r * projZ C < zBg_s s_ac := by
        rw [← hzTri_ac]
        have hnot_ac : ¬ (zBg_s s_ac < projZ (r3TriLift3D A B C ((1 - s_ac) • projXY P_0 + s_ac • projXY P_1))) :=
          fun h => hnot_lt (hz_ac_iff.mp h)
        exact lt_of_le_of_ne (not_lt.mp hnot_ac) hz_ac_ne.symm
      have hz_ex_gt : (1 - v_r) * projZ Mv2_0 + v_r * projZ Mv2_1 < zBg_s s_exit := by
        rw [hz_mv_eq]
        have hnot_ex : ¬ (zBg_s s_exit < projZ (r3TriLift3D A B C ((1 - s_exit) • projXY P_0 + s_exit • projXY P_1))) :=
          fun h => hnot_lt (hz_ex_iff.mp h)
        exact lt_of_le_of_ne (not_lt.mp hnot_ex) hz_ex_ne.symm
      have hdet_swap : ∀ x y : ℝ × ℝ, det2D x y = -det2D y x := by
        intro x y; dsimp [det2D]; ring
      obtain ⟨cr₁, hOpt₁, hcr₁_sU, hcr₁_sO⟩ :=
        opt_complete polys₁ i.val m c_r k_r u_r s_ac hu0 hu1 hs_ac0 hs_ac1
          (by rw [← hP0_1, ← hP1_1, hP₁_getD_m, hP₁_getD_m1_mod]; exact hq_eq.symm)
          (by rw [← hP0_1, ← hP1_1, hP₁_getD_m, hP₁_getD_m1_mod, hdet_swap]; exact neg_ne_zero.mpr hdet_ca)
          (by rw [← hP0_1, ← hP1_1, hP₁_getD_m, hP₁_getD_m1_mod]; exact hz_ac_gt)
      obtain ⟨hcr₁_mem, hOpt₁_rev, hcU₁, hkU₁, hcO₁, hkO₁, _, _, _, _, _, _, hpt₁O, _, hpos₁⟩ :=
        opt_sound polys₁ hCat₁ i.val i.isLt m (hP₁_getD ▸ hm_lt_P₁) c_r hc_r1 k_r hk_r1 cr₁ hOpt₁
      obtain ⟨cr₂, hOpt₂, hcr₂_sU, hcr₂_sO⟩ :=
        opt_complete polys₂ i.val k_mv c_r k_r' v_r s_exit hv0 hv1 hs_ex0 hs_ex1
          (by rw [hP0_2, hP1_2]; exact hw_mv_eq.symm)
          (by rw [hP0_2, hP1_2, hdet_swap]; exact neg_ne_zero.mpr hdet_mv2_ne)
          (by rw [hP0_2, hP1_2]; exact hz_ex_gt)
      obtain ⟨hcr₂_mem, hOpt₂_rev, hcU₂, hkU₂, hcO₂, hkO₂, _, _, _, _, _, _, hpt₂O, _, hpos₂⟩ :=
        opt_sound polys₂ hCat₂ i.val hi₂ k_mv hk_mv_lt c_r hc_r2 k_r' hk_r'2 cr₂ hOpt₂
      have hpos_eq : cr₂.isPos = cr₁.isPos := by
        rw [hpos₂, hpos₁, hP0_2, hP1_2, ← hP0_1, ← hP1_1, hP₁_getD_m, hP₁_getD_m1_mod,
          hdet_swap (projXY P_1 - projXY P_0), hdet_swap (projXY P_1 - projXY P_0)]
        exact decide_eq_decide.mpr hSignIffs.2
      refine ⟨cr₁, cr₂, hcr₁_mem, hcr₂_mem, hOpt₁, hOpt₁_rev, hOpt₂, hOpt₂_rev,
        Prod.ext hcU₁ hkU₁, Prod.ext hcO₁ hkO₁, hcr₁_sU, hcr₁_sO,
        by rw [hpt₁O, hcr₁_sO, ← hP0_1, ← hP1_1],
        Prod.ext hcU₂ hkU₂, Prod.ext hcO₂ hkO₂, hcr₂_sU, hcr₂_sO,
        by rw [hkU₂, hcr₂_sU, hk_mv_tau],
        by rw [hcU₂, hkU₂]; exact hSlot_mv,
        by rw [hcO₂, hkO₂]; exact hSlot_bg,
        by rw [hpt₂O, hcr₂_sO, hP0_2, hP1_2],
        hpos_eq⟩

  have make_bg_slab : ∀ (c_r k_r : ℕ) (s_int s_ac s_exit : ℝ),
      let k_r' := shiftTriEdge i.val m c_r k_r
      let P := polys₁.getD c_r []
      let a₀ := projXY (P.getD k_r 0)
      let b₀ := projXY (P.getD ((k_r + 1) % P.length) 0)
      IsNonIncBgEdgeIdx polys₁ i m c_r k_r →
      0 < s_ac → s_ac < 1 → 0 < s_exit → s_exit < 1 →
      ((s_ac < s_int ∧ s_int < s_exit) ∨ (s_exit < s_int ∧ s_int < s_ac)) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) • a₀ + s • b₀ ∈ T2D ↔ s ∈ Set.Icc (min s_ac s_exit) (max s_ac s_exit)) →
      HasR3StrandSlab polys₁ polys₂ i m T2D (c_r, k_r)
        ((k_r : ℝ) + s_ac) ((k_r : ℝ) + s_int)
        ((k_r' : ℝ) + s_exit) ((k_r' : ℝ) + s_int) := by
    intro c_r k_r s_int s_ac s_exit k_r' P a₀ b₀ hBg hs_ac0 hs_ac1 hs_ex0 hs_ex1 hBetw hIff
    have hlo_pos : 0 < min s_ac s_exit := lt_min hs_ac0 hs_ex0
    have hhi_lt1 : max s_ac s_exit < 1 := max_lt hs_ac1 hs_ex1
    have hlohi : min s_ac s_exit < max s_ac s_exit := by
      rcases hBetw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hlt := lt_trans h1 h2
        rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; exact hlt
      · have hlt := lt_trans h1 h2
        rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]; exact hlt
    have hp1_ne : (k_r : ℝ) + s_ac ≠ (k_r : ℝ) + s_int := by
      intro h; have heq := add_left_cancel h
      rcases hBetw with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ne_of_lt h1 heq
      · exact ne_of_gt h2 heq
    have hp2_ne : (k_r' : ℝ) + s_exit ≠ (k_r' : ℝ) + s_int := by
      intro h; have heq := add_left_cancel h
      rcases hBetw with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ne_of_gt h2 heq
      · exact ne_of_lt h1 heq
    have hdec : (@decide ((k_r' : ℝ) + s_exit < (k_r' : ℝ) + s_int) (Classical.propDecidable _)) =
        !(@decide ((k_r : ℝ) + s_ac < (k_r : ℝ) + s_int) (Classical.propDecidable _)) := by
      rcases hBetw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha : (k_r : ℝ) + s_ac < (k_r : ℝ) + s_int := add_lt_of_lt (k_r : ℝ) s_ac s_int h1
        have hb : ¬ ((k_r' : ℝ) + s_exit < (k_r' : ℝ) + s_int) :=
          not_lt.mpr (add_le_of_le (k_r' : ℝ) s_int s_exit (le_of_lt h2))
        simp [ha, hb]
      · have ha : ¬ ((k_r : ℝ) + s_ac < (k_r : ℝ) + s_int) :=
          not_lt.mpr (add_le_of_le (k_r : ℝ) s_int s_ac (le_of_lt h2))
        have hb : (k_r' : ℝ) + s_exit < (k_r' : ℝ) + s_int := add_lt_of_lt (k_r' : ℝ) s_exit s_int h1
        simp [ha, hb]
    have hs_int_in : s_int ∈ Set.Icc (min s_ac s_exit) (max s_ac s_exit) := by
      rcases hBetw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨le_trans (min_le_left _ _) (le_of_lt h1), le_trans (le_of_lt h2) (le_max_right _ _)⟩
      · exact ⟨le_trans (min_le_right _ _) (le_of_lt h1), le_trans (le_of_lt h2) (le_max_left _ _)⟩
    refine ⟨hBg.1, hBg.2.1, hp1_ne, hp2_ne, hdec,
      Or.inr ⟨hBg, min s_ac s_exit, max s_ac s_exit, hlo_pos, hlohi, hhi_lt1,
        ⟨add_le_of_le (k_r : ℝ) _ _ (min_le_left s_ac s_exit),
         add_le_of_le (k_r : ℝ) _ _ (le_max_left s_ac s_exit)⟩,
        ⟨add_le_of_le (k_r : ℝ) _ _ hs_int_in.1, add_le_of_le (k_r : ℝ) _ _ hs_int_in.2⟩,
        ⟨add_le_of_le (k_r' : ℝ) _ _ (min_le_right s_ac s_exit),
         add_le_of_le (k_r' : ℝ) _ _ (le_max_right s_ac s_exit)⟩,
        ⟨add_le_of_le (k_r' : ℝ) _ _ hs_int_in.1, add_le_of_le (k_r' : ℝ) _ _ hs_int_in.2⟩,
        hIff⟩⟩

  have nodup3 : ∀ {α : Type} (u v w : α), u ≠ v → u ≠ w → v ≠ w → List.Nodup [u, v, w] := by
    intro α u v w huv huw hvw
    rw [List.nodup_cons, List.nodup_cons]
    exact ⟨by simp [huv, huw], by simp [hvw], List.nodup_singleton w⟩

  have hOrdered : ∀ (c₁ k₁ c₂ k₂ : ℕ) (cr₁₂ : RawPolyCrossing),
      IsR3TriGeom polys₁ i L₁ A B C c₁ k₁ c₂ k₂ →
      cr₁₂.pt ∈ triInt2D (a, b, c) →
      edgePairCrossingOpt polys₁ c₂ k₂ c₁ k₁ = some cr₁₂ →
      ∃ T : R3LocalTriadData, R3LocalTriadSpec polys₁ polys₂ i L₁ A B C T := by
    intro c₁ k₁ c₂ k₂ cr₁₂ hGeom' hcr₁₂_int hOpt₁₂
    rcases hGeom' with ⟨hPrev, hNext, hBg₁, hBg₂, hNe₁₂, hEnd₁, hEnd₂, _, hBase₁, hBase₂, hOtherDisj⟩
    have hc₁_lt : c₁ < polys₁.length := hBg₁.1
    have hk₁_lt : k₁ < (polys₁.getD c₁ []).length := hBg₁.2.1
    have hc₂_lt : c₂ < polys₁.length := hBg₂.1
    have hk₂_lt : k₂ < (polys₁.getD c₂ []).length := hBg₂.2.1

    have hOpenIso₁ : ∀ c₀ < polys₁.length, ∀ k₀ < (polys₁.getD c₀ []).length, ∀ s : ℝ,
        0 < s → s < 1 →
        let P := polys₁.getD c₀ []
        (1 - s) • projXY (P.getD k₀ 0) + s • projXY (P.getD ((k₀ + 1) % P.length) 0) ∈ T2D →
        (c₀, k₀) = (i.val, m) ∨ (c₀, k₀) = (c₁, k₁) ∨ (c₀, k₀) = (c₂, k₂) := by
      intro c₀ hc₀ k₀ hk₀_raw s hs0 hs1 P hpt_T
      have hP_eq : P = polys₁[c₀]'hc₀ := List.getD_eq_getElem polys₁ [] hc₀
      have hk₀ : k₀ < (polys₁[c₀]'hc₀).length := hP_eq ▸ hk₀_raw
      have hpt_seg : (1 - s) • projXY (P.getD k₀ 0) +
          s • projXY (P.getD ((k₀ + 1) % P.length) 0) ∈ polyEdgeSeg2D polys₁ c₀ k₀ := by
        unfold polyEdgeSeg2D; rw [segment_eq_image]
        exact ⟨s, ⟨le_of_lt hs0, le_of_lt hs1⟩, rfl⟩
      obtain ⟨ht_mem, hpl⟩ := plCurve_edge_eval (polys₁[c₀]'hc₀) k₀ hk₀ s (le_of_lt hs0) hs1
      have hxy_pl : projXY (plCurve (polys₁[c₀]'hc₀) ((k₀ : ℝ) + s)) =
          (1 - s) • projXY (P.getD k₀ 0) + s • projXY (P.getD ((k₀ + 1) % P.length) 0) := by
        rw [hpl]
        have h0 : P.getD k₀ 0 = (polys₁[c₀]'hc₀)[k₀]'hk₀ := by
          rw [hP_eq, List.getD_eq_getElem _ 0 hk₀]
        have h1 : P.getD ((k₀ + 1) % P.length) 0 =
            (polys₁[c₀]'hc₀)[(k₀ + 1) % (polys₁[c₀]'hc₀).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₀)) := by
          simp only [hP_eq, List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₀))]
        rw [h0, h1]; unfold projXY; ext <;> simp
      by_cases h_im : (c₀, k₀) = (i.val, m)
      · exact Or.inl h_im
      · by_cases h_prev : (c₀, k₀) = (i.val, m - 1)
        · exfalso
          rcases Prod.mk.inj h_prev with ⟨rfl, rfl⟩
          have hmemA : (1 - s) • projXY (P.getD (m - 1) 0) +
              s • projXY (P.getD ((m - 1 + 1) % P.length) 0) ∈ ({a} : Set (ℝ × ℝ)) := by
            rw [← hPrev]; exact ⟨hpt_seg, hpt_T⟩
          simp only [Set.mem_singleton_iff] at hmemA
          have hA_pl : projXY ((polys₁[i.val]'i.isLt)[m]'hm_lt_P₁) =
              projXY (plCurve (polys₁[i.val]'i.isLt) (((m - 1 : ℕ) : ℝ) + s)) := by
            rw [hP₁_m, hxy_pl, hmemA]
          have hv := (hReg₁.2.2.1 i ⟨m, hm_lt_P₁⟩ i (((m - 1 : ℕ) : ℝ) + s) ht_mem hA_pl).2
          exact nat_add_Ioo_ne_nat (m - 1) m s hs0 hs1 hv
        · by_cases h_next : (c₀, k₀) = (i.val, m + 1)
          · exfalso
            rcases Prod.mk.inj h_next with ⟨rfl, rfl⟩
            have hmemC : (1 - s) • projXY (P.getD (m + 1) 0) +
                s • projXY (P.getD ((m + 1 + 1) % P.length) 0) ∈ ({c} : Set (ℝ × ℝ)) := by
              rw [← hNext]; exact ⟨hpt_seg, hpt_T⟩
            simp only [Set.mem_singleton_iff] at hmemC
            have hC_pl : projXY ((polys₁[i.val]'i.isLt)[m + 1]'hm1_lt_P₁) =
                projXY (plCurve (polys₁[i.val]'i.isLt) (((m + 1 : ℕ) : ℝ) + s)) := by
              rw [hP₁_m1, hxy_pl, hmemC]
            have hv := (hReg₁.2.2.1 i ⟨m + 1, hm1_lt_P₁⟩ i (((m + 1 : ℕ) : ℝ) + s) ht_mem hC_pl).2
            exact nat_add_Ioo_ne_nat (m + 1) (m + 1) s hs0 hs1 hv
          · have hBg0 : IsNonIncBgEdgeIdx polys₁ i m c₀ k₀ :=
              ⟨hc₀, hk₀_raw, h_prev, h_im, h_next⟩
            by_cases h1 : (c₀, k₀) = (c₁, k₁)
            · exact Or.inr (Or.inl h1)
            · by_cases h2 : (c₀, k₀) = (c₂, k₂)
              · exact Or.inr (Or.inr h2)
              · exfalso
                exact Set.disjoint_left.mp (hOtherDisj c₀ k₀ hBg0 h1 h2) hpt_seg hpt_T

    let k₁' := shiftTriEdge i.val m c₁ k₁
    let k₂' := shiftTriEdge i.val m c₂ k₂

    have hOpenIso₂ : ∀ c₀ < polys₂.length, ∀ k₀ < (polys₂.getD c₀ []).length, ∀ s : ℝ,
        0 < s → s < 1 →
        let P := polys₂.getD c₀ []
        (1 - s) • projXY (P.getD k₀ 0) + s • projXY (P.getD ((k₀ + 1) % P.length) 0) ∈ T2D →
        (c₀, k₀) = (i.val, m) ∨ (c₀, k₀) = (i.val, m + 1) ∨
        (c₀, k₀) = (c₁, k₁') ∨ (c₀, k₀) = (c₂, k₂') := by
      intro c₀ hc₀₂ k₀ hk₀₂ s hs0 hs1 P hpt_T
      rcases hSurj₂ c₀ hc₀₂ k₀ hk₀₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k_orig, hk_orig, hne_im, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · have hc₀₁ : c₀ < polys₁.length := hlen.symm ▸ hc₀₂
        obtain ⟨_, hE0, hE1, _⟩ := hShiftPres c₀ hc₀₁ k_orig hk_orig hne_im
        have hpt₁ : (1 - s) • projXY ((polys₁.getD c₀ []).getD k_orig 0) +
            s • projXY ((polys₁.getD c₀ []).getD ((k_orig + 1) % (polys₁.getD c₀ []).length) 0) ∈ T2D := by
          dsimp [P] at hpt_T
          rw [hE0, hE1] at hpt_T
          exact hpt_T
        rcases hOpenIso₁ c₀ hc₀₁ k_orig hk_orig s hs0 hs1 hpt₁ with h_im | h1 | h2
        · exact False.elim (hne_im h_im)
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inl rfl))
        · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr rfl))

    obtain ⟨hcr₁₂_mem₁, hOpt₁₂_rev₁, hcr₁₂_cU, hcr₁₂_kU, hcr₁₂_cO, hcr₁₂_kO,
      hs₂_12_0, hs₂_12_1, hs₁_12_0, hs₁_12_1, hdet₁₂,
      hpt₁₂_bg₂, hpt₁₂_bg₁, hz₁₂_lt, hcr₁₂_pos⟩ :=
      opt_sound polys₁ hCat₁ c₂ hc₂_lt k₂ hk₂_lt c₁ hc₁_lt k₁ hk₁_lt cr₁₂ hOpt₁₂

    let P_bg₁ := polys₁.getD c₁ []
    let P₁_0 := P_bg₁.getD k₁ 0
    let P₁_1 := P_bg₁.getD ((k₁ + 1) % P_bg₁.length) 0
    let P_bg₂ := polys₁.getD c₂ []
    let P₂_0 := P_bg₂.getD k₂ 0
    let P₂_1 := P_bg₂.getD ((k₂ + 1) % P_bg₂.length) 0
    let x₁₂ := cr₁₂.pt
    let s₁_12 := cr₁₂.sO
    let s₂_12 := cr₁₂.sU

    obtain ⟨hk₁'_lt, hBg₁_E0, hBg₁_E1, hBg₁_seg⟩ := hShiftPres c₁ hc₁_lt k₁ hk₁_lt hBg₁.2.2.2.1
    obtain ⟨hk₂'_lt, hBg₂_E0, hBg₂_E1, hBg₂_seg⟩ := hShiftPres c₂ hc₂_lt k₂ hk₂_lt hBg₂.2.2.2.1
    have hc₁_lt₂ : c₁ < polys₂.length := hlen ▸ hc₁_lt
    have hc₂_lt₂ : c₂ < polys₂.length := hlen ▸ hc₂_lt

    obtain ⟨cr₁₂_2, hOpt₁₂_2, hcr₁₂_2_sU, hcr₁₂_2_sO⟩ :=
      opt_complete polys₂ c₂ k₂' c₁ k₁' s₂_12 s₁_12
        hs₂_12_0 hs₂_12_1 hs₁_12_0 hs₁_12_1
        (by rw [hBg₂_E0, hBg₂_E1, hBg₁_E0, hBg₁_E1]; exact hpt₁₂_bg₂.symm.trans hpt₁₂_bg₁)
        (by rw [hBg₂_E0, hBg₂_E1, hBg₁_E0, hBg₁_E1]; exact hdet₁₂)
        (by rw [hBg₂_E0, hBg₂_E1, hBg₁_E0, hBg₁_E1]; exact hz₁₂_lt)

    obtain ⟨hcr₁₂_mem₂, hOpt₁₂_rev₂, hcr₁₂_2_cU, hcr₁₂_2_kU, hcr₁₂_2_cO, hcr₁₂_2_kO,
      _, _, _, _, _, hpt₁₂_2_bg₂, _, _, hcr₁₂_2_pos⟩ :=
      opt_sound polys₂ hCat₂ c₂ hc₂_lt₂ k₂' hk₂'_lt c₁ hc₁_lt₂ k₁' hk₁'_lt cr₁₂_2 hOpt₁₂_2
    have hcr₁₂_2_pt : cr₁₂_2.pt = x₁₂ := by
      rw [hpt₁₂_2_bg₂, hcr₁₂_2_sU, hBg₂_E0, hBg₂_E1, ← hpt₁₂_bg₂]
    have hcr₁₂_2_pos_eq : cr₁₂_2.isPos = cr₁₂.isPos := by
      rw [hcr₁₂_2_pos, hBg₂_E0, hBg₂_E1, hBg₁_E0, hBg₁_E1, ← hcr₁₂_pos]

    obtain ⟨s₁_ac, s₁_exit, u₁, v₁, exitAB₁, hSpec₁⟩ :=
      h_s3 A B C P₁_0 P₁_1 s₁_12 hDetABC hEnd₁.1 hEnd₁.2
        (hBgAvoidVerts c₁ k₁ hBg₁ hEnd₁.1 hEnd₁.2)
        ⟨hs₁_12_0, hs₁_12_1⟩
        (hpt₁₂_bg₁ ▸ hcr₁₂_int)
        hBase₁
        (hBgDisj3D c₁ k₁ hBg₁)

    obtain ⟨s₂_ac, s₂_exit, u₂, v₂, exitAB₂, hSpec₂⟩ :=
      h_s3 A B C P₂_0 P₂_1 s₂_12 hDetABC hEnd₂.1 hEnd₂.2
        (hBgAvoidVerts c₂ k₂ hBg₂ hEnd₂.1 hEnd₂.2)
        ⟨hs₂_12_0, hs₂_12_1⟩
        (hpt₁₂_bg₂ ▸ hcr₁₂_int)
        hBase₂
        (hBgDisj3D c₂ k₂ hBg₂)

    rcases hSpec₁ with ⟨hs₁_ac0, hs₁_ac1, hs₁_ex0, hs₁_ex1, hu₁_0, hu₁_1, hv₁_0, hv₁_1,
      hBetw₁, hx₁₂_open₁, hq₁_eq, hq₁_T, hw₁_T, hdet_ca₁, hSlab₁, hBr₁,
      hz₁_int_ne, hz₁_ac_ne, hz₁_ex_ne, hz₁_ac_iff, hz₁_ex_iff, hzTri₁_ac, hzTri₁_ex⟩
    rcases hSpec₂ with ⟨hs₂_ac0, hs₂_ac1, hs₂_ex0, hs₂_ex1, hu₂_0, hu₂_1, hv₂_0, hv₂_1,
      hBetw₂, hx₁₂_open₂, hq₂_eq, hq₂_T, hw₂_T, hdet_ca₂, hSlab₂, hBr₂,
      hz₂_int_ne, hz₂_ac_ne, hz₂_ex_ne, hz₂_ac_iff, hz₂_ex_iff, hzTri₂_ac, hzTri₂_ex⟩

    let p₁_0 := projXY P₁_0
    let p₁_1 := projXY P₁_1
    let p₂_0 := projXY P₂_0
    let p₂_1 := projXY P₂_1
    let q₁ := (1 - s₁_ac) • p₁_0 + s₁_ac • p₁_1
    let w₁ := (1 - s₁_exit) • p₁_0 + s₁_exit • p₁_1
    let q₂ := (1 - s₂_ac) • p₂_0 + s₂_ac • p₂_1
    let w₂ := (1 - s₂_exit) • p₂_0 + s₂_exit • p₂_1

    let τ₁ : ℝ := if exitAB₁ then v₁ else 1 + v₁
    let τ₂ : ℝ := if exitAB₂ then v₂ else 1 + v₂
    have hτ₁_range : (0 < τ₁ ∧ τ₁ < 1) ∨ (1 < τ₁ ∧ τ₁ < 2) := by
      dsimp [τ₁]; cases exitAB₁
      · exact Or.inr ⟨by simp; linarith, by simp; linarith⟩
      · exact Or.inl ⟨by simp [hv₁_0], by simp [hv₁_1]⟩
    have hτ₂_range : (0 < τ₂ ∧ τ₂ < 1) ∨ (1 < τ₂ ∧ τ₂ < 2) := by
      dsimp [τ₂]; cases exitAB₂
      · exact Or.inr ⟨by simp; linarith, by simp; linarith⟩
      · exact Or.inl ⟨by simp [hv₂_0], by simp [hv₂_1]⟩
    have hw₁_chain : w₁ = r3TriChainPt a b c τ₁ := by
      dsimp [w₁, p₁_0, p₁_1, τ₁, r3TriChainPt]
      cases exitAB₁
      · simp only [Bool.false_eq_true, ↓reduceIte] at hBr₁ ⊢
        rw [ite_eq_right_iff.mpr fun h => absurd h (by linarith), hBr₁.1]
        ext <;> simp <;> ring
      · simp only [↓reduceIte] at hBr₁ ⊢
        rw [ite_eq_left_iff.mpr fun h => absurd (le_of_lt hv₁_1) h, hBr₁.1]
    have hw₂_chain : w₂ = r3TriChainPt a b c τ₂ := by
      dsimp [w₂, p₂_0, p₂_1, τ₂, r3TriChainPt]
      cases exitAB₂
      · simp only [Bool.false_eq_true, ↓reduceIte] at hBr₂ ⊢
        rw [ite_eq_right_iff.mpr fun h => absurd h (by linarith), hBr₂.1]
        ext <;> simp <;> ring
      · simp only [↓reduceIte] at hBr₂ ⊢
        rw [ite_eq_left_iff.mpr fun h => absurd (le_of_lt hv₂_1) h, hBr₂.1]
    have hΔs₁_ne : s₁_exit - s₁_ac ≠ 0 := by
      rcases hBetw₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact sub_ne_zero.mpr (ne_of_gt (lt_trans h1 h2))
      · exact sub_ne_zero.mpr (ne_of_lt (lt_trans h1 h2))
    have hΔs₂_ne : s₂_exit - s₂_ac ≠ 0 := by
      rcases hBetw₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact sub_ne_zero.mpr (ne_of_gt (lt_trans h1 h2))
      · exact sub_ne_zero.mpr (ne_of_lt (lt_trans h1 h2))
    have hTrans_qw : det2D (w₁ - q₁) (w₂ - q₂) ≠ 0 := by
      have hdet_eq : det2D (w₁ - q₁) (w₂ - q₂) =
          (s₁_exit - s₁_ac) * (s₂_exit - s₂_ac) * det2D (p₁_1 - p₁_0) (p₂_1 - p₂_0) := by
        dsimp [w₁, q₁, w₂, q₂, det2D]; ring
      rw [hdet_eq]
      exact mul_ne_zero (mul_ne_zero hΔs₁_ne hΔs₂_ne) hdet₁₂

    have hx₁₂_in₁ : x₁₂ ∈ openSegment ℝ q₁ w₁ := by
      dsimp [x₁₂, q₁, w₁, p₁_0, p₁_1]; rw [hpt₁₂_bg₁]; exact hx₁₂_open₁
    have hx₁₂_in₂ : x₁₂ ∈ openSegment ℝ q₂ w₂ := by
      dsimp [x₁₂, q₂, w₂, p₂_0, p₂_1]; rw [hpt₁₂_bg₂]; exact hx₁₂_open₂

    obtain ⟨hu_ne, hτ_ne, hq_ne, hw_ne, hx₁₂_not_mem, hMvDecide⟩ :=
      h_s4 a b c x₁₂ q₁ w₁ q₂ w₂ u₁ τ₁ u₂ τ₂ (m : ℝ)
        hDetABC hcr₁₂_int hu₁_0 hu₁_1 hu₂_0 hu₂_1 hτ₁_range hτ₂_range
        hq₁_eq hw₁_chain hq₂_eq hw₂_chain
        hx₁₂_in₁ hx₁₂_in₂ hTrans_qw

    have hMv₁ := build_mv_crossings c₁ k₁ P₁_0 P₁_1 s₁_12 s₁_ac s₁_exit u₁ v₁ exitAB₁
      hc₁_lt hk₁_lt hk₁'_lt rfl rfl hBg₁_E0 hBg₁_E1
      hs₁_ac0 hs₁_ac1 hs₁_ex0 hs₁_ex1 hu₁_0 hu₁_1 hv₁_0 hv₁_1
      hq₁_eq hdet_ca₁ hBr₁ hz₁_int_ne hz₁_ac_ne hz₁_ex_ne hz₁_ac_iff hz₁_ex_iff hzTri₁_ac hzTri₁_ex

    have hMv₂ := build_mv_crossings c₂ k₂ P₂_0 P₂_1 s₂_12 s₂_ac s₂_exit u₂ v₂ exitAB₂
      hc₂_lt hk₂_lt hk₂'_lt rfl rfl hBg₂_E0 hBg₂_E1
      hs₂_ac0 hs₂_ac1 hs₂_ex0 hs₂_ex1 hu₂_0 hu₂_1 hv₂_0 hv₂_1
      hq₂_eq hdet_ca₂ hBr₂ hz₂_int_ne hz₂_ac_ne hz₂_ex_ne hz₂_ac_iff hz₂_ex_iff hzTri₂_ac hzTri₂_ex

    have hτ₁_mem : (m : ℝ) + τ₁ ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 2) := by
      rcases hτ₁_range with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hτ₂_mem : (m : ℝ) + τ₂ ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 2) := by
      rcases hτ₂_range with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

    have hSlab_mv : HasR3StrandSlab polys₁ polys₂ i m T2D (i.val, m)
        ((m : ℝ) + u₁) ((m : ℝ) + u₂) ((m : ℝ) + τ₁) ((m : ℝ) + τ₂) :=
      ⟨i.isLt, hP₁_getD ▸ hm_lt_P₁,
       fun h => hu_ne (add_left_cancel h), fun h => hτ_ne (add_left_cancel h),
       hMvDecide,
       Or.inl ⟨rfl,
         ⟨lt_add_of_pos_right _ hu₁_0, add_lt_of_lt (m : ℝ) u₁ 1 hu₁_1⟩,
         ⟨lt_add_of_pos_right _ hu₂_0, add_lt_of_lt (m : ℝ) u₂ 1 hu₂_1⟩,
         hτ₁_mem, hτ₂_mem⟩⟩

    have hSlab_bg₁ := make_bg_slab c₁ k₁ s₁_12 s₁_ac s₁_exit hBg₁ hs₁_ac0 hs₁_ac1 hs₁_ex0 hs₁_ex1 hBetw₁ hSlab₁
    have hSlab_bg₂ := make_bg_slab c₂ k₂ s₂_12 s₂_ac s₂_exit hBg₂ hs₂_ac0 hs₂_ac1 hs₂_ex0 hs₂_ex1 hBetw₂ hSlab₂

    have exhaust_polys₁ : ∀ (crA crB : RawPolyCrossing),
        ((edgePairCrossingOpt polys₁ c₁ k₁ i.val m = some crA ∧
          edgePairCrossingOpt polys₁ i.val m c₁ k₁ = none) ∨
         (edgePairCrossingOpt polys₁ i.val m c₁ k₁ = some crA ∧
          edgePairCrossingOpt polys₁ c₁ k₁ i.val m = none)) →
        ((edgePairCrossingOpt polys₁ c₂ k₂ i.val m = some crB ∧
          edgePairCrossingOpt polys₁ i.val m c₂ k₂ = none) ∨
         (edgePairCrossingOpt polys₁ i.val m c₂ k₂ = some crB ∧
          edgePairCrossingOpt polys₁ c₂ k₂ i.val m = none)) →
        ∀ cr ∈ rawPolyCrossings polys₁, cr.pt ∈ T2D →
          cr = crA ∨ cr = crB ∨ cr = cr₁₂ := by
      intro crA crB hA hB cr hcr_mem hcr_T
      obtain ⟨hcU, hkU, hcO, hkO, hsU0, hsU1, hsO0, hsO1, _, hcr_opt⟩ := hCat₁.2.1 cr hcr_mem
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hptU, hptO, _, _⟩ :=
        opt_sound polys₁ hCat₁ cr.cU hcU cr.kU hkU cr.cO hcO cr.kO hkO cr hcr_opt
      have hSlotU := hOpenIso₁ cr.cU hcU cr.kU hkU cr.sU hsU0 hsU1 (hptU ▸ hcr_T)
      have hSlotO := hOpenIso₁ cr.cO hcO cr.kO hkO cr.sO hsO0 hsO1 (hptO ▸ hcr_T)
      rcases hSlotU with hU | hU | hU <;> rcases hSlotO with hO | hO | hO <;>
        rcases Prod.mk.inj hU with ⟨hcU_eq, hkU_eq⟩ <;>
        rcases Prod.mk.inj hO with ⟨hcO_eq, hkO_eq⟩ <;>
        rw [hcU_eq, hkU_eq, hcO_eq, hkO_eq] at hcr_opt
      · rw [opt_diag_none] at hcr_opt; simp at hcr_opt
      · rcases hA with ⟨_, hnone⟩ | ⟨hsome, _⟩
        · rw [hnone] at hcr_opt; simp at hcr_opt
        · rw [hsome] at hcr_opt; exact Or.inl (Option.some.inj hcr_opt).symm
      · rcases hB with ⟨_, hnone⟩ | ⟨hsome, _⟩
        · rw [hnone] at hcr_opt; simp at hcr_opt
        · rw [hsome] at hcr_opt; exact Or.inr (Or.inl (Option.some.inj hcr_opt).symm)
      · rcases hA with ⟨hsome, _⟩ | ⟨_, hnone⟩
        · rw [hsome] at hcr_opt; exact Or.inl (Option.some.inj hcr_opt).symm
        · rw [hnone] at hcr_opt; simp at hcr_opt
      · rw [opt_diag_none] at hcr_opt; simp at hcr_opt
      · rw [hOpt₁₂_rev₁] at hcr_opt; simp at hcr_opt
      · rcases hB with ⟨hsome, _⟩ | ⟨_, hnone⟩
        · rw [hsome] at hcr_opt; exact Or.inr (Or.inl (Option.some.inj hcr_opt).symm)
        · rw [hnone] at hcr_opt; simp at hcr_opt
      · rw [hOpt₁₂] at hcr_opt; exact Or.inr (Or.inr (Option.some.inj hcr_opt).symm)
      · rw [opt_diag_none] at hcr_opt; simp at hcr_opt

    have exhaust_polys₂ : ∀ (crA crB : RawPolyCrossing),
        let k_mv₁ := if exitAB₁ then m else m + 1
        let k_mv₂ := if exitAB₂ then m else m + 1
        ((edgePairCrossingOpt polys₂ c₁ k₁' i.val k_mv₁ = some crA ∧
          edgePairCrossingOpt polys₂ i.val k_mv₁ c₁ k₁' = none) ∨
         (edgePairCrossingOpt polys₂ i.val k_mv₁ c₁ k₁' = some crA ∧
          edgePairCrossingOpt polys₂ c₁ k₁' i.val k_mv₁ = none)) →
        ((edgePairCrossingOpt polys₂ c₂ k₂' i.val k_mv₂ = some crB ∧
          edgePairCrossingOpt polys₂ i.val k_mv₂ c₂ k₂' = none) ∨
         (edgePairCrossingOpt polys₂ i.val k_mv₂ c₂ k₂' = some crB ∧
          edgePairCrossingOpt polys₂ c₂ k₂' i.val k_mv₂ = none)) →
        ∀ cr ∈ rawPolyCrossings polys₂, cr.pt ∈ T2D →
          cr = crA ∨ cr = crB ∨ cr = cr₁₂_2 := by
      intro crA crB k_mv₁ k_mv₂ hA hB cr hcr_mem hcr_T
      obtain ⟨hcU, hkU, hcO, hkO, hsU0, hsU1, hsO0, hsO1, _, hcr_opt⟩ := hCat₂.2.1 cr hcr_mem
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hptU, hptO, _, _⟩ :=
        opt_sound polys₂ hCat₂ cr.cU hcU cr.kU hkU cr.cO hcO cr.kO hkO cr hcr_opt
      have hSlotU := hOpenIso₂ cr.cU hcU cr.kU hkU cr.sU hsU0 hsU1 (hptU ▸ hcr_T)
      have hSlotO := hOpenIso₂ cr.cO hcO cr.kO hkO cr.sO hsO0 hsO1 (hptO ▸ hcr_T)
      have hBg₁_m : ∀ k_sub, (k_sub = m ∨ k_sub = m + 1) →
          (edgePairCrossingOpt polys₂ c₁ k₁' i.val k_sub = some cr → cr = crA) ∧
          (edgePairCrossingOpt polys₂ i.val k_sub c₁ k₁' = some cr → cr = crA) := by
        intro k_sub hk_sub
        have hun1 := hMv₁.1; have hun2 := hMv₁.2.1
        dsimp [k_mv₁] at hA
        cases exitAB₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hA hun1 hun2 <;>
          rcases hk_sub with rfl | rfl
        · exact ⟨fun h => by rw [hun1] at h; simp at h, fun h => by rw [hun2] at h; simp at h⟩
        · rcases hA with ⟨hs, hn⟩ | ⟨hs, hn⟩
          · exact ⟨fun h => by rw [hs] at h; exact (Option.some.inj h).symm,
                   fun h => by rw [hn] at h; simp at h⟩
          · exact ⟨fun h => by rw [hn] at h; simp at h,
                   fun h => by rw [hs] at h; exact (Option.some.inj h).symm⟩
        · rcases hA with ⟨hs, hn⟩ | ⟨hs, hn⟩
          · exact ⟨fun h => by rw [hs] at h; exact (Option.some.inj h).symm,
                   fun h => by rw [hn] at h; simp at h⟩
          · exact ⟨fun h => by rw [hn] at h; simp at h,
                   fun h => by rw [hs] at h; exact (Option.some.inj h).symm⟩
        · exact ⟨fun h => by rw [hun1] at h; simp at h, fun h => by rw [hun2] at h; simp at h⟩
      have hBg₂_m : ∀ k_sub, (k_sub = m ∨ k_sub = m + 1) →
          (edgePairCrossingOpt polys₂ c₂ k₂' i.val k_sub = some cr → cr = crB) ∧
          (edgePairCrossingOpt polys₂ i.val k_sub c₂ k₂' = some cr → cr = crB) := by
        intro k_sub hk_sub
        have hun1 := hMv₂.1; have hun2 := hMv₂.2.1
        dsimp [k_mv₂] at hB
        cases exitAB₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hB hun1 hun2 <;>
          rcases hk_sub with rfl | rfl
        · exact ⟨fun h => by rw [hun1] at h; simp at h, fun h => by rw [hun2] at h; simp at h⟩
        · rcases hB with ⟨hs, hn⟩ | ⟨hs, hn⟩
          · exact ⟨fun h => by rw [hs] at h; exact (Option.some.inj h).symm,
                   fun h => by rw [hn] at h; simp at h⟩
          · exact ⟨fun h => by rw [hn] at h; simp at h,
                   fun h => by rw [hs] at h; exact (Option.some.inj h).symm⟩
        · rcases hB with ⟨hs, hn⟩ | ⟨hs, hn⟩
          · exact ⟨fun h => by rw [hs] at h; exact (Option.some.inj h).symm,
                   fun h => by rw [hn] at h; simp at h⟩
          · exact ⟨fun h => by rw [hn] at h; simp at h,
                   fun h => by rw [hs] at h; exact (Option.some.inj h).symm⟩
        · exact ⟨fun h => by rw [hun1] at h; simp at h, fun h => by rw [hun2] at h; simp at h⟩
      rcases hSlotU with hU | hU | hU | hU <;>
        rcases hSlotO with hO | hO | hO | hO <;>
        rcases Prod.mk.inj hU with ⟨hcU_eq, hkU_eq⟩ <;>
        rcases Prod.mk.inj hO with ⟨hcO_eq, hkO_eq⟩ <;>
        rw [hcU_eq, hkU_eq, hcO_eq, hkO_eq] at hcr_opt
      · rw [opt_diag_none] at hcr_opt; simp at hcr_opt
      · rw [hAB_BC_no_cross _ _ _ _ (Or.inl ⟨rfl, rfl⟩)] at hcr_opt; simp at hcr_opt
      · exact Or.inl ((hBg₁_m m (Or.inl rfl)).2 hcr_opt)
      · exact Or.inr (Or.inl ((hBg₂_m m (Or.inl rfl)).2 hcr_opt))
      · rw [hAB_BC_no_cross _ _ _ _ (Or.inr ⟨rfl, rfl⟩)] at hcr_opt; simp at hcr_opt
      · rw [opt_diag_none] at hcr_opt; simp at hcr_opt
      · exact Or.inl ((hBg₁_m (m + 1) (Or.inr rfl)).2 hcr_opt)
      · exact Or.inr (Or.inl ((hBg₂_m (m + 1) (Or.inr rfl)).2 hcr_opt))
      · exact Or.inl ((hBg₁_m m (Or.inl rfl)).1 hcr_opt)
      · exact Or.inl ((hBg₁_m (m + 1) (Or.inr rfl)).1 hcr_opt)
      · rw [opt_diag_none] at hcr_opt; simp at hcr_opt
      · rw [hOpt₁₂_rev₂] at hcr_opt; simp at hcr_opt
      · exact Or.inr (Or.inl ((hBg₂_m m (Or.inl rfl)).1 hcr_opt))
      · exact Or.inr (Or.inl ((hBg₂_m (m + 1) (Or.inr rfl)).1 hcr_opt))
      · rw [hOpt₁₂_2] at hcr_opt; exact Or.inr (Or.inr (Option.some.inj hcr_opt).symm)
      · rw [opt_diag_none] at hcr_opt; simp at hcr_opt

    let zBg₁_12 := (1 - s₁_12) * projZ P₁_0 + s₁_12 * projZ P₁_1
    let zBg₂_12 := (1 - s₂_12) * projZ P₂_0 + s₂_12 * projZ P₂_1
    let zTri_12 := projZ (r3TriLift3D A B C x₁₂)
    have hzTri₁_eq : projZ (r3TriLift3D A B C ((1 - s₁_12) • p₁_0 + s₁_12 • p₁_1)) = zTri_12 := by
      rw [← hpt₁₂_bg₁]
    have hzTri₂_eq : projZ (r3TriLift3D A B C ((1 - s₂_12) • p₂_0 + s₂_12 • p₂_1)) = zTri_12 := by
      rw [← hpt₁₂_bg₂]

    have hSlot₁₂_O : IsR3ShiftedSlot i.val m (c₁, k₁) cr₁₂_2.cO cr₁₂_2.kO := by
      rw [hcr₁₂_2_cO, hcr₁₂_2_kO]; unfold IsR3ShiftedSlot
      rw [ite_eq_right_iff.mpr fun h => absurd h hBg₁.2.2.2.1]; exact ⟨rfl, rfl⟩
    have hSlot₁₂_U : IsR3ShiftedSlot i.val m (c₂, k₂) cr₁₂_2.cU cr₁₂_2.kU := by
      rw [hcr₁₂_2_cU, hcr₁₂_2_kU]; unfold IsR3ShiftedSlot
      rw [ite_eq_right_iff.mpr fun h => absurd h hBg₂.2.2.2.1]; exact ⟨rfl, rfl⟩

    have hx_ne_q₁ : x₁₂ ≠ q₁ := fun h => hx₁₂_not_mem (by simp [h])
    have hx_ne_q₂ : x₁₂ ≠ q₂ := fun h => hx₁₂_not_mem (by simp [h])
    have hx_ne_w₁ : x₁₂ ≠ w₁ := fun h => hx₁₂_not_mem (by simp [h])
    have hx_ne_w₂ : x₁₂ ≠ w₂ := fun h => hx₁₂_not_mem (by simp [h])
    have hne_mv_1 : (i.val, m) ≠ (c₁, k₁) := hBg₁.2.2.2.1.symm
    have hne_mv_2 : (i.val, m) ≠ (c₂, k₂) := hBg₂.2.2.2.1.symm

    by_cases h1 : zBg₁_12 < zTri_12 <;> by_cases h2 : zBg₂_12 < zTri_12
    · obtain ⟨cr_mv₁_1, cr_mv₁_2, hmem₁_1, hmem₁_2, hOpt₁_1, hOpt₁_1r, hOpt₁_2, hOpt₁_2r,
        hcU₁_1, hcO₁_1, hsU₁_1, hsO₁_1, hpt₁_1,
        hcU₁_2, hcO₁_2, hsU₁_2, hsO₁_2, htau₁, hSl₁_mv, hSl₁_bg, hpt₁_2, hpos₁_eq⟩ :=
        hMv₁.2.2.1 (hzTri₁_eq ▸ h1)
      obtain ⟨cr_mv₂_1, cr_mv₂_2, hmem₂_1, hmem₂_2, hOpt₂_1, hOpt₂_1r, hOpt₂_2, hOpt₂_2r,
        hcU₂_1, hcO₂_1, hsU₂_1, hsO₂_1, hpt₂_1,
        hcU₂_2, hcO₂_2, hsU₂_2, hsO₂_2, htau₂, hSl₂_mv, hSl₂_bg, hpt₂_2, hpos₂_eq⟩ :=
        hMv₂.2.2.1 (hzTri₂_eq ▸ h2)
      let T_out : R3LocalTriadData := {
        ckT := (i.val, m), ckM := (c₁, k₁), ckB := (c₂, k₂),
        crTM₁ := cr_mv₁_1, crTB₁ := cr_mv₂_1, crMB₁ := cr₁₂,
        crTM₂ := cr_mv₁_2, crTB₂ := cr_mv₂_2, crMB₂ := cr₁₂_2
      }
      refine ⟨T_out, ?_⟩
      dsimp only [R3LocalTriadSpec, T_out]
      refine ⟨nodup3 _ _ _ hne_mv_1 hne_mv_2 hNe₁₂,
        hmem₁_1, hmem₂_1, hcr₁₂_mem₁,
        hpt₁_1 ▸ hq₁_T, hpt₂_1 ▸ hq₂_T, hcr₁₂_int.1,
        ?_, ?_,
        hcO₁_1, hcU₁_1, hcO₂_1, hcU₂_1, Prod.ext hcr₁₂_cO hcr₁₂_kO, Prod.ext hcr₁₂_cU hcr₁₂_kU,
        hmem₁_2, hmem₂_2, hcr₁₂_mem₂,
        hpt₁_2 ▸ hw₁_T, hpt₂_2 ▸ hw₂_T, hcr₁₂_2_pt ▸ hcr₁₂_int.1,
        ?_, ?_,
        hpos₁_eq, hpos₂_eq, hcr₁₂_2_pos_eq,
        hSl₁_mv, hSl₁_bg, hSl₂_mv, hSl₂_bg, hSlot₁₂_O, hSlot₁₂_U,
        ?_, ?_, ?_⟩
      · have hq1 : cr_mv₁_1.pt = q₁ := hpt₁_1
        have hq2 : cr_mv₂_1.pt = q₂ := hpt₂_1
        rw [hq1, hq2]; exact nodup3 q₁ q₂ x₁₂ hq_ne hx_ne_q₁.symm hx_ne_q₂.symm
      · intro cr hcr hT
        rcases exhaust_polys₁ cr_mv₁_1 cr_mv₂_1 (Or.inl ⟨hOpt₁_1, hOpt₁_1r⟩)
            (Or.inl ⟨hOpt₂_1, hOpt₂_1r⟩) cr hcr hT with rfl | rfl | rfl <;> simp
      · have hw1 : cr_mv₁_2.pt = w₁ := hpt₁_2
        have hw2 : cr_mv₂_2.pt = w₂ := hpt₂_2
        rw [hw1, hw2, hcr₁₂_2_pt]; exact nodup3 w₁ w₂ x₁₂ hw_ne hx_ne_w₁.symm hx_ne_w₂.symm
      · intro cr hcr hT
        rcases exhaust_polys₂ cr_mv₁_2 cr_mv₂_2 (Or.inl ⟨hOpt₁_2, hOpt₁_2r⟩)
            (Or.inl ⟨hOpt₂_2, hOpt₂_2r⟩) cr hcr hT with rfl | rfl | rfl <;> simp
      · rw [(Prod.mk.inj hcO₁_1).2, hsO₁_1, (Prod.mk.inj hcO₂_1).2, hsO₂_1, htau₁, htau₂]
        exact hSlab_mv
      · rw [(Prod.mk.inj hcU₁_1).2, hsU₁_1, hcr₁₂_kO, (Prod.mk.inj hcU₁_2).2, hsU₁_2,
          hcr₁₂_2_kO, hcr₁₂_2_sO]
        exact hSlab_bg₁
      · rw [(Prod.mk.inj hcU₂_1).2, hsU₂_1, hcr₁₂_kU, (Prod.mk.inj hcU₂_2).2, hsU₂_2,
          hcr₁₂_2_kU, hcr₁₂_2_sU]
        exact hSlab_bg₂
    · exfalso
      dsimp [zBg₁_12, zBg₂_12] at h1 h2
      linarith [hz₁₂_lt]
    · obtain ⟨cr_mv₁_1, cr_mv₁_2, hmem₁_1, hmem₁_2, hOpt₁_1, hOpt₁_1r, hOpt₁_2, hOpt₁_2r,
        hcU₁_1, hcO₁_1, hsU₁_1, hsO₁_1, hpt₁_1,
        hcU₁_2, hcO₁_2, hsU₁_2, hsO₁_2, htau₁, hSl₁_mv, hSl₁_bg, hpt₁_2, hpos₁_eq⟩ :=
        hMv₁.2.2.2 (by rw [hzTri₁_eq]; exact h1)
      obtain ⟨cr_mv₂_1, cr_mv₂_2, hmem₂_1, hmem₂_2, hOpt₂_1, hOpt₂_1r, hOpt₂_2, hOpt₂_2r,
        hcU₂_1, hcO₂_1, hsU₂_1, hsO₂_1, hpt₂_1,
        hcU₂_2, hcO₂_2, hsU₂_2, hsO₂_2, htau₂, hSl₂_mv, hSl₂_bg, hpt₂_2, hpos₂_eq⟩ :=
        hMv₂.2.2.1 (hzTri₂_eq ▸ h2)
      let T_out : R3LocalTriadData := {
        ckT := (c₁, k₁), ckM := (i.val, m), ckB := (c₂, k₂),
        crTM₁ := cr_mv₁_1, crTB₁ := cr₁₂, crMB₁ := cr_mv₂_1,
        crTM₂ := cr_mv₁_2, crTB₂ := cr₁₂_2, crMB₂ := cr_mv₂_2
      }
      refine ⟨T_out, ?_⟩
      dsimp only [R3LocalTriadSpec, T_out]
      refine ⟨nodup3 _ _ _ hne_mv_1.symm hNe₁₂ hne_mv_2,
        hmem₁_1, hcr₁₂_mem₁, hmem₂_1,
        hpt₁_1 ▸ hq₁_T, hcr₁₂_int.1, hpt₂_1 ▸ hq₂_T,
        ?_, ?_,
        hcO₁_1, hcU₁_1, Prod.ext hcr₁₂_cO hcr₁₂_kO, Prod.ext hcr₁₂_cU hcr₁₂_kU, hcO₂_1, hcU₂_1,
        hmem₁_2, hcr₁₂_mem₂, hmem₂_2,
        hpt₁_2 ▸ hw₁_T, hcr₁₂_2_pt ▸ hcr₁₂_int.1, hpt₂_2 ▸ hw₂_T,
        ?_, ?_,
        hpos₁_eq, hcr₁₂_2_pos_eq, hpos₂_eq,
        hSl₁_bg, hSl₁_mv, hSlot₁₂_O, hSlot₁₂_U, hSl₂_mv, hSl₂_bg,
        ?_, ?_, ?_⟩
      · have hq1 : cr_mv₁_1.pt = q₁ := hpt₁_1
        have hq2 : cr_mv₂_1.pt = q₂ := hpt₂_1
        rw [hq1, hq2]; exact nodup3 q₁ x₁₂ q₂ hx_ne_q₁.symm hq_ne hx_ne_q₂
      · intro cr hcr hT
        rcases exhaust_polys₁ cr_mv₁_1 cr_mv₂_1 (Or.inr ⟨hOpt₁_1, hOpt₁_1r⟩)
            (Or.inl ⟨hOpt₂_1, hOpt₂_1r⟩) cr hcr hT with rfl | rfl | rfl <;> simp
      · have hw1 : cr_mv₁_2.pt = w₁ := hpt₁_2
        have hw2 : cr_mv₂_2.pt = w₂ := hpt₂_2
        rw [hw1, hw2, hcr₁₂_2_pt]; exact nodup3 w₁ x₁₂ w₂ hx_ne_w₁.symm hw_ne hx_ne_w₂
      · intro cr hcr hT
        rcases exhaust_polys₂ cr_mv₁_2 cr_mv₂_2 (Or.inr ⟨hOpt₁_2, hOpt₁_2r⟩)
            (Or.inl ⟨hOpt₂_2, hOpt₂_2r⟩) cr hcr hT with rfl | rfl | rfl <;> simp
      · rw [(Prod.mk.inj hcO₁_1).2, hsO₁_1, hcr₁₂_kO, (Prod.mk.inj hcO₁_2).2, hsO₁_2,
          hcr₁₂_2_kO, hcr₁₂_2_sO]
        exact hSlab_bg₁
      · rw [(Prod.mk.inj hcU₁_1).2, hsU₁_1, (Prod.mk.inj hcO₂_1).2, hsO₂_1, htau₁, htau₂]
        exact hSlab_mv
      · rw [hcr₁₂_kU, (Prod.mk.inj hcU₂_1).2, hsU₂_1, hcr₁₂_2_kU, hcr₁₂_2_sU,
          (Prod.mk.inj hcU₂_2).2, hsU₂_2]
        exact slab_symm _ _ _ _ _ hSlab_bg₂
    · obtain ⟨cr_mv₁_1, cr_mv₁_2, hmem₁_1, hmem₁_2, hOpt₁_1, hOpt₁_1r, hOpt₁_2, hOpt₁_2r,
        hcU₁_1, hcO₁_1, hsU₁_1, hsO₁_1, hpt₁_1,
        hcU₁_2, hcO₁_2, hsU₁_2, hsO₁_2, htau₁, hSl₁_mv, hSl₁_bg, hpt₁_2, hpos₁_eq⟩ :=
        hMv₁.2.2.2 (by rw [hzTri₁_eq]; exact h1)
      obtain ⟨cr_mv₂_1, cr_mv₂_2, hmem₂_1, hmem₂_2, hOpt₂_1, hOpt₂_1r, hOpt₂_2, hOpt₂_2r,
        hcU₂_1, hcO₂_1, hsU₂_1, hsO₂_1, hpt₂_1,
        hcU₂_2, hcO₂_2, hsU₂_2, hsO₂_2, htau₂, hSl₂_mv, hSl₂_bg, hpt₂_2, hpos₂_eq⟩ :=
        hMv₂.2.2.2 (by rw [hzTri₂_eq]; exact h2)
      let T_out : R3LocalTriadData := {
        ckT := (c₁, k₁), ckM := (c₂, k₂), ckB := (i.val, m),
        crTM₁ := cr₁₂, crTB₁ := cr_mv₁_1, crMB₁ := cr_mv₂_1,
        crTM₂ := cr₁₂_2, crTB₂ := cr_mv₁_2, crMB₂ := cr_mv₂_2
      }
      refine ⟨T_out, ?_⟩
      dsimp only [R3LocalTriadSpec, T_out]
      refine ⟨nodup3 _ _ _ hNe₁₂ hne_mv_1.symm hne_mv_2.symm,
        hcr₁₂_mem₁, hmem₁_1, hmem₂_1,
        hcr₁₂_int.1, hpt₁_1 ▸ hq₁_T, hpt₂_1 ▸ hq₂_T,
        ?_, ?_,
        Prod.ext hcr₁₂_cO hcr₁₂_kO, Prod.ext hcr₁₂_cU hcr₁₂_kU, hcO₁_1, hcU₁_1, hcO₂_1, hcU₂_1,
        hcr₁₂_mem₂, hmem₁_2, hmem₂_2,
        hcr₁₂_2_pt ▸ hcr₁₂_int.1, hpt₁_2 ▸ hw₁_T, hpt₂_2 ▸ hw₂_T,
        ?_, ?_,
        hcr₁₂_2_pos_eq, hpos₁_eq, hpos₂_eq,
        hSlot₁₂_O, hSlot₁₂_U, hSl₁_bg, hSl₁_mv, hSl₂_bg, hSl₂_mv,
        ?_, ?_, ?_⟩
      · have hq1 : cr_mv₁_1.pt = q₁ := hpt₁_1
        have hq2 : cr_mv₂_1.pt = q₂ := hpt₂_1
        rw [hq1, hq2]; exact nodup3 x₁₂ q₁ q₂ hx_ne_q₁ hx_ne_q₂ hq_ne
      · intro cr hcr hT
        rcases exhaust_polys₁ cr_mv₁_1 cr_mv₂_1 (Or.inr ⟨hOpt₁_1, hOpt₁_1r⟩)
            (Or.inr ⟨hOpt₂_1, hOpt₂_1r⟩) cr hcr hT with rfl | rfl | rfl <;> simp
      · have hw1 : cr_mv₁_2.pt = w₁ := hpt₁_2
        have hw2 : cr_mv₂_2.pt = w₂ := hpt₂_2
        rw [hw1, hw2, hcr₁₂_2_pt]; exact nodup3 x₁₂ w₁ w₂ hx_ne_w₁ hx_ne_w₂ hw_ne
      · intro cr hcr hT
        rcases exhaust_polys₂ cr_mv₁_2 cr_mv₂_2 (Or.inr ⟨hOpt₁_2, hOpt₁_2r⟩)
            (Or.inr ⟨hOpt₂_2, hOpt₂_2r⟩) cr hcr hT with rfl | rfl | rfl <;> simp
      · rw [hcr₁₂_kO, (Prod.mk.inj hcO₁_1).2, hsO₁_1, hcr₁₂_2_kO, hcr₁₂_2_sO,
          (Prod.mk.inj hcO₁_2).2, hsO₁_2]
        exact slab_symm _ _ _ _ _ hSlab_bg₁
      · rw [hcr₁₂_kU, (Prod.mk.inj hcO₂_1).2, hsO₂_1, hcr₁₂_2_kU, hcr₁₂_2_sU,
          (Prod.mk.inj hcO₂_2).2, hsO₂_2]
        exact slab_symm _ _ _ _ _ hSlab_bg₂
      · rw [(Prod.mk.inj hcU₁_1).2, hsU₁_1, (Prod.mk.inj hcU₂_1).2, hsU₂_1, htau₁, htau₂]
        exact hSlab_mv

  rcases hGeom with ⟨hPrev, hNext, hBg₁, hBg₂, hNe, hEnd₁, hEnd₂,
    ⟨x₁₂, hx₁₂_int, hx₁₂_seg₁, hx₁₂_seg₂⟩, hBase₁, hBase₂, hOtherDisj⟩
  have hGeom_orig : IsR3TriGeom polys₁ i L₁ A B C c₁ k₁ c₂ k₂ :=
    ⟨hPrev, hNext, hBg₁, hBg₂, hNe, hEnd₁, hEnd₂,
      ⟨x₁₂, hx₁₂_int, hx₁₂_seg₁, hx₁₂_seg₂⟩, hBase₁, hBase₂, hOtherDisj⟩
  have hGeom_swap : IsR3TriGeom polys₁ i L₁ A B C c₂ k₂ c₁ k₁ :=
    ⟨hPrev, hNext, hBg₂, hBg₁, hNe.symm, hEnd₂, hEnd₁,
      ⟨x₁₂, hx₁₂_int, hx₁₂_seg₂, hx₁₂_seg₁⟩, hBase₂, hBase₁,
      fun c₀ k₀ hBg h2 h1 => hOtherDisj c₀ k₀ hBg h1 h2⟩

  unfold polyEdgeSeg2D at hx₁₂_seg₁ hx₁₂_seg₂
  rw [segment_eq_image] at hx₁₂_seg₁ hx₁₂_seg₂
  rcases hx₁₂_seg₁ with ⟨s₁, ⟨hs₁_0, hs₁_1⟩, hx₁₂_s₁⟩
  rcases hx₁₂_seg₂ with ⟨s₂, ⟨hs₂_0, hs₂_1⟩, hx₁₂_s₂⟩
  dsimp only at hx₁₂_s₁ hx₁₂_s₂
  have hs₁_pos : 0 < s₁ := by
    rcases eq_or_lt_of_le hs₁_0 with rfl | hp
    · simp at hx₁₂_s₁; exact False.elim (hEnd₁.1 (hx₁₂_s₁ ▸ hx₁₂_int.1))
    · exact hp
  have hs₁_lt1 : s₁ < 1 := by
    rcases eq_or_lt_of_le hs₁_1 with rfl | hl
    · simp at hx₁₂_s₁; exact False.elim (hEnd₁.2 (hx₁₂_s₁ ▸ hx₁₂_int.1))
    · exact hl
  have hs₂_pos : 0 < s₂ := by
    rcases eq_or_lt_of_le hs₂_0 with rfl | hp
    · simp at hx₁₂_s₂; exact False.elim (hEnd₂.1 (hx₁₂_s₂ ▸ hx₁₂_int.1))
    · exact hp
  have hs₂_lt1 : s₂ < 1 := by
    rcases eq_or_lt_of_le hs₂_1 with rfl | hl
    · simp at hx₁₂_s₂; exact False.elim (hEnd₂.2 (hx₁₂_s₂ ▸ hx₁₂_int.1))
    · exact hl

  have hc₁ : c₁ < polys₁.length := hBg₁.1
  have hc₂ : c₂ < polys₁.length := hBg₂.1
  have hP₁c_eq : polys₁.getD c₁ [] = polys₁[c₁]'hc₁ := List.getD_eq_getElem polys₁ [] hc₁
  have hP₂c_eq : polys₁.getD c₂ [] = polys₁[c₂]'hc₂ := List.getD_eq_getElem polys₁ [] hc₂
  have hk₁ : k₁ < (polys₁[c₁]'hc₁).length := hP₁c_eq ▸ hBg₁.2.1
  have hk₂ : k₂ < (polys₁[c₂]'hc₂).length := hP₂c_eq ▸ hBg₂.2.1
  obtain ⟨ht₁_mem, hpl₁⟩ := plCurve_edge_eval (polys₁[c₁]'hc₁) k₁ hk₁ s₁ (le_of_lt hs₁_pos) hs₁_lt1
  obtain ⟨ht₂_mem, hpl₂⟩ := plCurve_edge_eval (polys₁[c₂]'hc₂) k₂ hk₂ s₂ (le_of_lt hs₂_pos) hs₂_lt1

  have hparam_ne : (c₁, (k₁ : ℝ) + s₁) ≠ (c₂, (k₂ : ℝ) + s₂) := by
    intro heq
    rcases Prod.mk.inj heq with ⟨hc_eq, ht_eq⟩
    subst hc_eq
    apply hNe
    congr 1
    by_contra hk_ne
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hle : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
      push_cast at hle; linarith
    · have hle : ((k₂ + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
      push_cast at hle; linarith

  have hxy₁_eq : projXY (plCurve (polys₁[c₁]'hc₁) ((k₁ : ℝ) + s₁)) = x₁₂ := by
    rw [hpl₁, ← hx₁₂_s₁]
    simp only [hP₁c_eq, List.getD_eq_getElem _ 0 hk₁,
      List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁))]
    unfold projXY; ext <;> simp
  have hxy₂_eq : projXY (plCurve (polys₁[c₂]'hc₂) ((k₂ : ℝ) + s₂)) = x₁₂ := by
    rw [hpl₂, ← hx₁₂_s₂]
    simp only [hP₂c_eq, List.getD_eq_getElem _ 0 hk₂,
      List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂))]
    unfold projXY; ext <;> simp

  have hdet_raw := (hReg₁.2.2.2 ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    ((k₁ : ℝ) + s₁) ⟨by linarith, by linarith⟩
    ((k₂ : ℝ) + s₂) ⟨by linarith, by linarith⟩
    hparam_ne (hxy₁_eq.trans hxy₂_eq.symm)).1
  have hdet₁₂_ne : det2D
      (projXY ((polys₁.getD c₁ []).getD ((k₁ + 1) % (polys₁.getD c₁ []).length) 0) -
        projXY ((polys₁.getD c₁ []).getD k₁ 0))
      (projXY ((polys₁.getD c₂ []).getD ((k₂ + 1) % (polys₁.getD c₂ []).length) 0) -
        projXY ((polys₁.getD c₂ []).getD k₂ 0)) ≠ 0 := by
    simp only [hP₁c_eq, hP₂c_eq, List.getD_eq_getElem _ 0 hk₁, List.getD_eq_getElem _ 0 hk₂,
      List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁)),
      List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂))]
    exact hdet_raw

  have h3D_ne : plCurve (polys₁[c₁]'hc₁) ((k₁ : ℝ) + s₁) ≠
      plCurve (polys₁[c₂]'hc₂) ((k₂ : ℝ) + s₂) := by
    intro heq3
    by_cases hc_eq : c₁ = c₂
    · subst hc_eq
      have hSimp := hReg₁.1.2.1 (polys₁[c₁]'hc₁) (List.getElem_mem hc₁)
      have ht_eq := hSimp.2 _ ht₁_mem _ ht₂_mem heq3
      exact hparam_ne (Prod.ext rfl ht_eq)
    · have hDisj := hReg₁.1.2.2 ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ (fun h => hc_eq (congrArg Fin.val h))
      have hm₁ : plCurve (polys₁[c₁]'hc₁) ((k₁ : ℝ) + s₁) ∈ plPolyImage (polys₁[c₁]'hc₁) :=
        ⟨_, ht₁_mem, rfl⟩
      have hm₂ : plCurve (polys₁[c₂]'hc₂) ((k₂ : ℝ) + s₂) ∈ plPolyImage (polys₁[c₂]'hc₂) :=
        ⟨_, ht₂_mem, rfl⟩
      exact Set.disjoint_left.mp hDisj hm₁ (heq3 ▸ hm₂)

  have hz_ne : (1 - s₁) * projZ ((polys₁.getD c₁ []).getD k₁ 0) +
        s₁ * projZ ((polys₁.getD c₁ []).getD ((k₁ + 1) % (polys₁.getD c₁ []).length) 0) ≠
      (1 - s₂) * projZ ((polys₁.getD c₂ []).getD k₂ 0) +
        s₂ * projZ ((polys₁.getD c₂ []).getD ((k₂ + 1) % (polys₁.getD c₂ []).length) 0) := by
    intro hz_eq
    apply h3D_ne
    have hz1 : projZ (plCurve (polys₁[c₁]'hc₁) ((k₁ : ℝ) + s₁)) =
        (1 - s₁) * projZ ((polys₁.getD c₁ []).getD k₁ 0) +
        s₁ * projZ ((polys₁.getD c₁ []).getD ((k₁ + 1) % (polys₁.getD c₁ []).length) 0) := by
      rw [hpl₁]
      simp only [hP₁c_eq, List.getD_eq_getElem _ 0 hk₁,
        List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₁)), projZ]
      simp
    have hz2 : projZ (plCurve (polys₁[c₂]'hc₂) ((k₂ : ℝ) + s₂)) =
        (1 - s₂) * projZ ((polys₁.getD c₂ []).getD k₂ 0) +
        s₂ * projZ ((polys₁.getD c₂ []).getD ((k₂ + 1) % (polys₁.getD c₂ []).length) 0) := by
      rw [hpl₂]
      simp only [hP₂c_eq, List.getD_eq_getElem _ 0 hk₂,
        List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂)), projZ]
      simp
    have hxy := hxy₁_eq.trans hxy₂_eq.symm
    ext j; fin_cases j
    · exact (Prod.mk.inj hxy).1
    · exact (Prod.mk.inj hxy).2
    · exact (hz1.trans hz_eq).trans hz2.symm

  rcases lt_or_gt_of_ne hz_ne with hz1_lt_z2 | hz2_lt_z1
  · have hdet_sw : det2D
        (projXY ((polys₁.getD c₂ []).getD ((k₂ + 1) % (polys₁.getD c₂ []).length) 0) -
          projXY ((polys₁.getD c₂ []).getD k₂ 0))
        (projXY ((polys₁.getD c₁ []).getD ((k₁ + 1) % (polys₁.getD c₁ []).length) 0) -
          projXY ((polys₁.getD c₁ []).getD k₁ 0)) ≠ 0 := by
      intro hz; apply hdet₁₂_ne; dsimp [det2D] at hz ⊢; linarith
    obtain ⟨cr₁₂, hOpt₁₂, hcr_sU, _⟩ :=
      opt_complete polys₁ c₁ k₁ c₂ k₂ s₁ s₂ hs₁_pos hs₁_lt1 hs₂_pos hs₂_lt1
        (hx₁₂_s₁.trans hx₁₂_s₂.symm) hdet_sw hz1_lt_z2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hptU, _, _, _⟩ :=
      opt_sound polys₁ hCat₁ c₁ hc₁ k₁ hBg₁.2.1 c₂ hc₂ k₂ hBg₂.2.1 cr₁₂ hOpt₁₂
    have hpt_x : cr₁₂.pt = x₁₂ := by rw [hptU, hcr_sU, hx₁₂_s₁]
    exact hOrdered c₂ k₂ c₁ k₁ cr₁₂ hGeom_swap (hpt_x ▸ hx₁₂_int) hOpt₁₂
  · obtain ⟨cr₁₂, hOpt₁₂, hcr_sU, _⟩ :=
      opt_complete polys₁ c₂ k₂ c₁ k₁ s₂ s₁ hs₂_pos hs₂_lt1 hs₁_pos hs₁_lt1
        (hx₁₂_s₂.trans hx₁₂_s₁.symm) hdet₁₂_ne hz2_lt_z1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hptU, _, _, _⟩ :=
      opt_sound polys₁ hCat₁ c₂ hc₂ k₂ hBg₂.2.1 c₁ hc₁ k₁ hBg₁.2.1 cr₁₂ hOpt₁₂
    have hpt_x : cr₁₂.pt = x₁₂ := by rw [hptU, hcr_sU, hx₁₂_s₂]
    exact hOrdered c₁ k₁ c₂ k₂ cr₁₂ hGeom_orig (hpt_x ▸ hx₁₂_int) hOpt₁₂

