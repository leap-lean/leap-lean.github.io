import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part34

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem non_alternating_coloring_coboundary (L : CheckerboardLink) (κ : List Bool)
    (hL : IsValidCheckerboardLink L)
    (hf : L.numFree = 0)
    (hn : 1 ≤ L.crossings.length)
    (hκ_len : κ.length = 4 * L.crossings.length)
    (h_nonalt : isAlternatingColoring L.crossings κ = false)
    (h_mem : ∀ v : List Bool, isValidLeeGen L.crossings (v, κ) = true →
      IsLinkLeeChain L (leeHomGrading L.crossings v) (psiBasis L v κ))
    (h_orth : ∀ v₁ v₂ : List Bool,
      isValidLeeGen L.crossings (v₁, κ) = true →
      isValidLeeGen L.crossings (v₂, κ) = true →
      innerLinkLee L (psiBasis L v₁ κ) (psiBasis L v₂ κ) =
        if v₁ = v₂ then (2 : ℚ) ^ (circleRepsFlat L.crossings v₁).length else 0)
    (h_diff : ∀ v : List Bool, isValidLeeGen L.crossings (v, κ) = true →
      linkLeeDiff L (psiBasis L v κ) =
        ((List.range L.crossings.length).map (fun r =>
          muEdgeCoeff L.crossings v κ r • psiBasis L (v.set r true) κ)).sum)
    (h_step : ∀ (v : List Bool) (r : ℕ),
      isValidLeeGen L.crossings (v, κ) = true →
      r < L.crossings.length →
      v.getD r false = false →
      κ.getD (4 * r) false = κ.getD (4 * r + 2) false →
      isValidLeeGen L.crossings (v.set r true, κ) = true ∧
      ((circleRepsFlat L.crossings (v.set r true)).length : ℤ) =
        ((circleRepsFlat L.crossings v).length : ℤ) +
          (if sameCircleFlat L.crossings v (4 * r) (4 * r + 2) then 1 else -1))
    (α : List Bool → ℚ) :
    let zκ := (((allBoolLists L.crossings.length).filter (fun v =>
      isValidLeeGen L.crossings (v, κ) && (leeHomGrading L.crossings v == 0))).map (fun v =>
        α v • psiBasis L v κ)).sum
    linkLeeDiff L zκ = 0 →
    ∃ bκ : LinkLeeGen → ℚ, IsLinkLeeChain L (-1) bκ ∧ zκ = linkLeeDiff L bκ :=
by
  intro zκ hz
  set D := L.crossings

  
  
  
  have h_getD_set_self : ∀ (l : List Bool) (i : ℕ) (b d : Bool),
      i < l.length → (l.set i b).getD i d = b := by
    intro l i b d hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]
    rfl

  have h_getD_set_ne : ∀ (l : List Bool) (i j : ℕ) (b d : Bool),
      i ≠ j → (l.set i b).getD j d = l.getD j d := by
    intro l i j b d hij
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hij]

  have h_set_self_val : ∀ (l : List Bool) (i : ℕ) (b : Bool),
      l.getD i false = b → l.set i b = l := by
    intro l i b hb
    subst hb
    induction l generalizing i with
    | nil => rfl
    | cons hd tl ih =>
        cases i with
        | zero => rfl
        | succ i =>
            change hd :: tl.set i (tl.getD i false) = hd :: tl
            rw [ih i]

  have h_take_set_gt : ∀ (l : List Bool) (i j : ℕ) (b : Bool),
      i < j → (l.set j b).take i = l.take i := by
    intro l i j b hij
    induction l generalizing i j with
    | nil => simp
    | cons hd tl ih =>
        cases i with
        | zero => rfl
        | succ i =>
            cases j with
            | zero => omega
            | succ j => simp [ih i j (by omega)]

  have h_take_set_lt : ∀ (l : List Bool) (i j : ℕ) (b : Bool),
      i < j → (l.set i b).take j = (l.take j).set i b := by
    intro l i j b hij
    induction l generalizing i j with
    | nil => simp
    | cons hd tl ih =>
        cases j with
        | zero => omega
        | succ j =>
            cases i with
            | zero => rfl
            | succ i => simp [ih i j (by omega)]

  have h_getD_take_lt : ∀ (l : List Bool) (i j : ℕ),
      i < j → (l.take j).getD i false = l.getD i false := by
    intro l i j hij
    induction l generalizing i j with
    | nil => simp
    | cons hd tl ih =>
        cases j with
        | zero => omega
        | succ j =>
            cases i with
            | zero => rfl
            | succ i =>
                change (tl.take j).getD i false = tl.getD i false
                exact ih i j (by omega)

  have h_filter_set_true : ∀ (l : List Bool) (r : ℕ),
      r < l.length → l.getD r false = false →
      ((l.set r true).filter (fun b => b)).length = (l.filter (fun b => b)).length + 1 := by
    intro l r
    induction l generalizing r with
    | nil =>
        intro hr
        simp at hr
    | cons hd tl ih =>
        cases r with
        | zero =>
            intro _ h0
            simp at h0
            subst h0
            simp
        | succ r =>
            intro hr hget
            simp only [List.length_cons, Nat.succ_lt_succ_iff] at hr
            have hget' : tl.getD r false = false := by simpa using hget
            cases hd <;> simp [ih r hr hget'] <;> omega

  have h_koszul_gt : ∀ (w : List Bool) (r₁ r₂ : ℕ),
      r₁ < r₂ → koszulSignInt (w.set r₂ true) r₁ = koszulSignInt w r₁ := by
    intro w r₁ r₂ hlt
    unfold koszulSignInt
    rw [h_take_set_gt w r₁ r₂ true hlt]

  have h_koszul_lt : ∀ (w : List Bool) (r₁ r₂ : ℕ),
      r₁ < r₂ → r₂ < w.length → w.getD r₁ false = false →
      (koszulSignInt (w.set r₁ true) r₂ : ℚ) = -(koszulSignInt w r₂ : ℚ) := by
    intro w r₁ r₂ hlt hr₂ hw₁
    unfold koszulSignInt
    rw [h_take_set_lt w r₁ r₂ true hlt]
    have hlen_take : (w.take r₂).length = r₂ := by
      simp [Nat.min_eq_left (le_of_lt hr₂)]
    have hget_take : (w.take r₂).getD r₁ false = false := by
      rw [h_getD_take_lt w r₁ r₂ hlt]
      exact hw₁
    rw [h_filter_set_true (w.take r₂) r₁ (by omega) hget_take]
    set cnt := ((w.take r₂).filter (fun b => b)).length
    by_cases hpar : cnt % 2 = 0
    · have hpar1 : (cnt + 1) % 2 ≠ 0 := by omega
      simp [hpar, hpar1]
    · have hpar1 : (cnt + 1) % 2 = 0 := by omega
      simp [hpar, hpar1]

  have h_gr_up : ∀ (v : List Bool) (r : ℕ),
      r < v.length → v.getD r false = false →
      leeHomGrading D (v.set r true) = leeHomGrading D v + 1 := by
    intro v r hr hvr
    unfold leeHomGrading
    rw [h_filter_set_true v r hr hvr]
    push_cast
    ring

  have h_gr_down : ∀ (u : List Bool) (r : ℕ),
      r < u.length → u.getD r false = true →
      leeHomGrading D (u.set r false) = leeHomGrading D u - 1 := by
    intro u r hr hur
    let w := u.set r false
    have hw_len : r < w.length := by simp [w, hr]
    have hw_r : w.getD r false = false := h_getD_set_self u r false false hr
    have hw_set : w.set r true = u := by
      dsimp only [w]
      rw [List.set_set]
      exact h_set_self_val u r true hur
    have hup := h_gr_up w r hw_len hw_r
    rw [hw_set] at hup
    linarith

  have h_allBoolLists_mem : ∀ (k : ℕ) (v : List Bool), v ∈ allBoolLists k ↔ v.length = k := by
    intro k
    induction k with
    | zero =>
        intro v
        cases v <;> simp [allBoolLists]
    | succ k ih =>
        intro v
        cases v with
        | nil => simp [allBoolLists]
        | cons b bs =>
            cases b <;> simp [allBoolLists, ih bs]

  have h_allBoolLists_nodup : ∀ k : ℕ, (allBoolLists k).Nodup := by
    intro k
    induction k with
    | zero => simp [allBoolLists]
    | succ k ih =>
        simp only [allBoolLists]
        have h_disj : List.Disjoint
            ((allBoolLists k).map (fun bs => false :: bs))
            ((allBoolLists k).map (fun bs => true :: bs)) := by
          intro x hx₁ hx₂
          rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hx₂ with ⟨_, _, h⟩
          cases h
        exact List.Nodup.append
          (ih.map (fun _ _ h => (List.cons.inj h).2))
          (ih.map (fun _ _ h => (List.cons.inj h).2))
          h_disj

  
  
  
  have h_valid_unpack : ∀ v : List Bool,
      isValidLeeGen D (v, κ) = true →
      v.length = D.length ∧
      (∀ p < 4 * D.length,
        κ.getD (sigmaArcFlat D p) false = κ.getD p false ∧
        κ.getD (sigmaResFlat v p) false = κ.getD p false) := by
    intro v hv
    unfold isValidLeeGen at hv
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hv
    exact ⟨hv.1.1, hv.2⟩

  have h_sigmaRes_div : ∀ (v : List Bool) (p : ℕ), (sigmaResFlat v p) / 4 = p / 4 := by
    intro v p
    have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    rcases hj with h | h | h | h <;> simp only [sigmaResFlat, h] <;> split_ifs <;> omega

  have h_sigmaRes_lt : ∀ (v : List Bool) (p : ℕ),
      p < 4 * D.length → sigmaResFlat v p < 4 * D.length := by
    intro v p hp
    have hdiv := h_sigmaRes_div v p
    omega

  have h_sigmaArc_lt : ∀ p : ℕ,
      p < 4 * D.length → sigmaArcFlat D p < 4 * D.length := by
    intro p hp
    unfold sigmaArcFlat
    dsimp only
    split
    · rename_i q hfind
      exact List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    · exact hp

  have h_mono_4ports : ∀ (v : List Bool) (r : ℕ),
      isValidLeeGen D (v, κ) = true →
      r < D.length →
      κ.getD (4 * r) false = κ.getD (4 * r + 2) false →
      ∀ x : ℕ, x / 4 = r → κ.getD x false = κ.getD (4 * r) false := by
    intro v r hv hr hκr x hx
    have ⟨_, hports⟩ := h_valid_unpack v hv
    have hp0 : κ.getD (sigmaResFlat v (4 * r)) false = κ.getD (4 * r) false :=
      (hports (4 * r) (by omega)).2
    have hp1 : κ.getD (sigmaResFlat v (4 * r + 1)) false = κ.getD (4 * r + 1) false :=
      (hports (4 * r + 1) (by omega)).2
    have hp2 : κ.getD (sigmaResFlat v (4 * r + 2)) false = κ.getD (4 * r + 2) false :=
      (hports (4 * r + 2) (by omega)).2
    have h4r_div0 : (4 * r) / 4 = r ∧ (4 * r) % 4 = 0 := by omega
    have h4r_div1 : (4 * r + 1) / 4 = r ∧ (4 * r + 1) % 4 = 1 := by omega
    have h4r_div2 : (4 * r + 2) / 4 = r ∧ (4 * r + 2) % 4 = 2 := by omega
    have h_c1 : κ.getD (4 * r + 1) false = κ.getD (4 * r) false := by
      cases hvr : v.getD r false
      · have hs0 : sigmaResFlat v (4 * r) = 4 * r + 1 := by
          unfold sigmaResFlat; rw [h4r_div0.1, h4r_div0.2]; dsimp only; rw [hvr]; rfl
        rw [hs0] at hp0; exact hp0
      · have hs1 : sigmaResFlat v (4 * r + 1) = 4 * r + 2 := by
          unfold sigmaResFlat; rw [h4r_div1.1, h4r_div1.2]; dsimp only; rw [hvr]; rfl
        rw [hs1] at hp1; rw [← hp1, hκr]
    have h_c3 : κ.getD (4 * r + 3) false = κ.getD (4 * r) false := by
      cases hvr : v.getD r false
      · have hs2 : sigmaResFlat v (4 * r + 2) = 4 * r + 3 := by
          unfold sigmaResFlat; rw [h4r_div2.1, h4r_div2.2]; dsimp only; rw [hvr]; rfl
        rw [hs2] at hp2; rw [hp2, hκr]
      · have hs0 : sigmaResFlat v (4 * r) = 4 * r + 3 := by
          unfold sigmaResFlat; rw [h4r_div0.1, h4r_div0.2]; dsimp only; rw [hvr]; rfl
        rw [hs0] at hp0; exact hp0
    have hmod : x = 4 * r ∨ x = 4 * r + 1 ∨ x = 4 * r + 2 ∨ x = 4 * r + 3 := by omega
    rcases hmod with rfl | rfl | rfl | rfl
    · rfl
    · exact h_c1
    · exact hκr.symm
    · exact h_c3

  have h_set_valid : ∀ (v : List Bool) (r : ℕ) (b : Bool),
      isValidLeeGen D (v, κ) = true →
      r < D.length →
      κ.getD (4 * r) false = κ.getD (4 * r + 2) false →
      isValidLeeGen D (v.set r b, κ) = true := by
    intro v r b hv hr hκr
    have ⟨hv_len, hports⟩ := h_valid_unpack v hv
    have h4 := h_mono_4ports v r hv hr hκr
    unfold isValidLeeGen
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨by simp [hv_len], hκ_len⟩, ?_⟩
    intro p hp
    refine ⟨(hports p hp).1, ?_⟩
    by_cases hp_div : p / 4 = r
    · have hs_div : (sigmaResFlat (v.set r b) p) / 4 = r := by
        rw [h_sigmaRes_div, hp_div]
      rw [h4 _ hs_div, h4 p hp_div]
    · have hsr_eq : sigmaResFlat (v.set r b) p = sigmaResFlat v p := by
        unfold sigmaResFlat
        dsimp only
        rw [h_getD_set_ne v r (p / 4) b false (Ne.symm hp_div)]
      rw [hsr_eq]
      exact (hports p hp).2

  
  
  
  have h_mu_zero_of_true : ∀ (v : List Bool) (r : ℕ),
      v.getD r false = true → muEdgeCoeff D v κ r = 0 := by
    intro v r hvr
    unfold muEdgeCoeff
    by_cases hr : r < D.length
    · rw [if_pos hr, hvr]
      simp
    · rw [if_neg hr]

  have h_mu_zero_of_bichrom : ∀ (v : List Bool) (r : ℕ),
      κ.getD (4 * r) false ≠ κ.getD (4 * r + 2) false → muEdgeCoeff D v κ r = 0 := by
    intro v r hne
    have hbne : (κ.getD (4 * r) false != κ.getD (4 * r + 2) false) = true := bne_iff_ne.mpr hne
    unfold muEdgeCoeff
    by_cases hr : r < D.length
    · rw [if_pos hr, hbne]
      simp
    · rw [if_neg hr]

  have h_mu_active : ∀ (v : List Bool) (r : ℕ),
      r < D.length → v.getD r false = false →
      κ.getD (4 * r) false = κ.getD (4 * r + 2) false →
      muEdgeCoeff D v κ r =
        (koszulSignInt v r : ℚ) *
          (if !sameCircleFlat D v (4 * r) (4 * r + 2) then
            (if κ.getD (4 * r) false then 2 else -2)
          else 1) := by
    intro v r hr hvr hκr
    have hbne : (κ.getD (4 * r) false != κ.getD (4 * r + 2) false) = false := by
      rw [hκr]; simp
    unfold muEdgeCoeff
    rw [if_pos hr, hvr, hbne]
    have hguard_f : ((false || false) = true) ↔ False := by decide
    simp only [hguard_f, ite_false]
    split_ifs <;> ring

  have h_mem_dedupNat : ∀ {xs : List ℕ} {y : ℕ}, y ∈ dedupNat xs → y ∈ xs := by
    intro xs
    induction xs with
    | nil => intro y hy; cases hy
    | cons hd tl ih =>
        intro y hy
        unfold dedupNat at hy
        dsimp only at hy
        split_ifs at hy with hcont
        · exact List.mem_cons.mpr (Or.inr (ih hy))
        · rcases List.mem_cons.mp hy with rfl | hmem
          · exact List.mem_cons.mpr (Or.inl rfl)
          · exact List.mem_cons.mpr (Or.inr (ih hmem))

  have h_diff_col_sameCircle : ∀ (v : List Bool) (r_a r_b : ℕ),
      isValidLeeGen D (v, κ) = true →
      r_a < D.length →
      r_b < D.length →
      κ.getD (4 * r_a) false = κ.getD (4 * r_a + 2) false →
      κ.getD (4 * r_a) false ≠ κ.getD (4 * r_b) false →
      sameCircleFlat D (v.set r_a true) (4 * r_b) (4 * r_b + 2) =
        sameCircleFlat D v (4 * r_b) (4 * r_b + 2) := by
    intro v r_a r_b hv hra hrb hκa hcol_ne
    have ⟨_, hports⟩ := h_valid_unpack v hv
    have h4a := h_mono_4ports v r_a hv hra hκa
    let Inv : List ℕ → Prop := fun S =>
      ∀ x ∈ S, x < 4 * D.length ∧ κ.getD x false = κ.getD (4 * r_b) false
    have h_step_eq : ∀ S : List ℕ, Inv S →
        leeStepPortFlat D (v.set r_a true) S = leeStepPortFlat D v S ∧
        Inv (leeStepPortFlat D v S) := by
      intro S hS
      have hmap_eq : S.map (sigmaResFlat (v.set r_a true)) = S.map (sigmaResFlat v) := by
        apply List.map_congr_left
        intro x hx
        have hx_ne : x / 4 ≠ r_a := by
          intro h_eq
          have h_eq_col := h4a x h_eq
          rw [(hS x hx).2] at h_eq_col
          exact hcol_ne h_eq_col.symm
        unfold sigmaResFlat
        dsimp only
        rw [h_getD_set_ne v r_a (x / 4) true false (Ne.symm hx_ne)]
      refine ⟨by unfold leeStepPortFlat; rw [hmap_eq], ?_⟩
      intro y hy
      have hy_mem := h_mem_dedupNat hy
      simp only [List.mem_append, List.mem_map] at hy_mem
      rcases hy_mem with (hyS | ⟨x, hxS, rfl⟩) | ⟨x, hxS, rfl⟩
      · exact hS y hyS
      · have ⟨hx_lt, hx_col⟩ := hS x hxS
        exact ⟨h_sigmaArc_lt x hx_lt, by rw [(hports x hx_lt).1, hx_col]⟩
      · have ⟨hx_lt, hx_col⟩ := hS x hxS
        exact ⟨h_sigmaRes_lt v x hx_lt, by rw [(hports x hx_lt).2, hx_col]⟩
    have h_iter : ∀ m : ℕ,
        ((leeStepPortFlat D (v.set r_a true))^[m]) [4 * r_b] =
          ((leeStepPortFlat D v)^[m]) [4 * r_b] ∧
        Inv (((leeStepPortFlat D v)^[m]) [4 * r_b]) := by
      intro m
      induction m with
      | zero =>
          refine ⟨rfl, ?_⟩
          intro x hx
          simp at hx
          subst hx
          exact ⟨by omega, rfl⟩
      | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
          exact h_step_eq _ ih.2
    unfold sameCircleFlat circleOfFlat
    rw [(h_iter (4 * D.length)).1]

  have h_sq_lt : ∀ (w : List Bool) (r₁ r₂ : ℕ),
      isValidLeeGen D (w, κ) = true →
      r₁ < D.length → r₂ < D.length → r₁ < r₂ →
      muEdgeCoeff D w κ r₁ * muEdgeCoeff D (w.set r₁ true) κ r₂ +
        muEdgeCoeff D w κ r₂ * muEdgeCoeff D (w.set r₂ true) κ r₁ = 0 := by
    intro w r₁ r₂ hw hr₁ hr₂ hlt
    have ⟨hw_len, _⟩ := h_valid_unpack w hw
    have hne : r₁ ≠ r₂ := ne_of_lt hlt
    let w₁ := w.set r₁ true
    let w₂ := w.set r₂ true
    cases hw_r₁ : w.getD r₁ false
    · cases hw_r₂ : w.getD r₂ false
      · by_cases hκ₁ : κ.getD (4 * r₁) false = κ.getD (4 * r₁ + 2) false
        · by_cases hκ₂ : κ.getD (4 * r₂) false = κ.getD (4 * r₂ + 2) false
          · have hw₁_r₂ : w₁.getD r₂ false = false := by
              dsimp only [w₁]; rw [h_getD_set_ne w r₁ r₂ true false hne, hw_r₂]
            have hw₂_r₁ : w₂.getD r₁ false = false := by
              dsimp only [w₂]; rw [h_getD_set_ne w r₂ r₁ true false (Ne.symm hne), hw_r₁]
            rw [h_mu_active w r₁ hr₁ hw_r₁ hκ₁,
                h_mu_active w₁ r₂ hr₂ hw₁_r₂ hκ₂,
                h_mu_active w r₂ hr₂ hw_r₂ hκ₂,
                h_mu_active w₂ r₁ hr₁ hw₂_r₁ hκ₁]
            have hk_gt : (koszulSignInt w₂ r₁ : ℚ) = (koszulSignInt w r₁ : ℚ) := by
              dsimp only [w₂]; rw [h_koszul_gt w r₁ r₂ hlt]
            have hk_lt : (koszulSignInt w₁ r₂ : ℚ) = -(koszulSignInt w r₂ : ℚ) := by
              dsimp only [w₁]; exact h_koszul_lt w r₁ r₂ hlt (by omega) hw_r₁
            rw [hk_gt, hk_lt]
            let M : List Bool → ℕ → ℚ := fun v r =>
              if !sameCircleFlat D v (4 * r) (4 * r + 2) then
                (if κ.getD (4 * r) false then 2 else -2)
              else 1
            suffices hM : M w r₁ * M w₁ r₂ = M w r₂ * M w₂ r₁ by
              change (koszulSignInt w r₁ : ℚ) * M w r₁ * (-(koszulSignInt w r₂ : ℚ) * M w₁ r₂) +
                (koszulSignInt w r₂ : ℚ) * M w r₂ * ((koszulSignInt w r₁ : ℚ) * M w₂ r₁) = 0
              calc (koszulSignInt w r₁ : ℚ) * M w r₁ * (-(koszulSignInt w r₂ : ℚ) * M w₁ r₂) +
                    (koszulSignInt w r₂ : ℚ) * M w r₂ * ((koszulSignInt w r₁ : ℚ) * M w₂ r₁)
                  = (koszulSignInt w r₁ : ℚ) * (koszulSignInt w r₂ : ℚ) *
                      (M w r₂ * M w₂ r₁ - M w r₁ * M w₁ r₂) := by ring
                _ = 0 := by rw [hM]; ring
            by_cases hcol : κ.getD (4 * r₁) false = κ.getD (4 * r₂) false
            · obtain ⟨hw₁_val, hk₁⟩ := h_step w r₁ hw hr₁ hw_r₁ hκ₁
              obtain ⟨_, hk₁₂⟩ := h_step w₁ r₂ hw₁_val hr₂ hw₁_r₂ hκ₂
              obtain ⟨hw₂_val, hk₂⟩ := h_step w r₂ hw hr₂ hw_r₂ hκ₂
              obtain ⟨_, hk₂₁⟩ := h_step w₂ r₁ hw₂_val hr₁ hw₂_r₁ hκ₁
              have hw₁₂_eq : (w.set r₁ true).set r₂ true = (w.set r₂ true).set r₁ true :=
                List.set_comm true true hne
              dsimp only [w₁, w₂] at hk₁ hk₁₂ hk₂ hk₂₁
              rw [hw₁₂_eq] at hk₁₂
              have hk_bal :
                  (if sameCircleFlat D w (4 * r₁) (4 * r₁ + 2) then (1 : ℤ) else -1) +
                    (if sameCircleFlat D w₁ (4 * r₂) (4 * r₂ + 2) then 1 else -1) =
                  (if sameCircleFlat D w (4 * r₂) (4 * r₂ + 2) then 1 else -1) +
                    (if sameCircleFlat D w₂ (4 * r₁) (4 * r₁ + 2) then 1 else -1) := by
                dsimp only [w₁, w₂]
                linarith
              dsimp only [M]
              rw [hcol]
              cases h_b1 : sameCircleFlat D w (4 * r₁) (4 * r₁ + 2) <;>
              cases h_b12 : sameCircleFlat D w₁ (4 * r₂) (4 * r₂ + 2) <;>
              cases h_b2 : sameCircleFlat D w (4 * r₂) (4 * r₂ + 2) <;>
              cases h_b21 : sameCircleFlat D w₂ (4 * r₁) (4 * r₁ + 2)
              all_goals
                simp only [h_b1, h_b12, h_b2, h_b21, Bool.not_true, Bool.not_false,
                  Bool.false_eq_true, ite_true, ite_false] at hk_bal ⊢
                try omega
                try ring
            · have hsc₁₂ : sameCircleFlat D w₁ (4 * r₂) (4 * r₂ + 2) =
                  sameCircleFlat D w (4 * r₂) (4 * r₂ + 2) :=
                h_diff_col_sameCircle w r₁ r₂ hw hr₁ hr₂ hκ₁ hcol
              have hsc₂₁ : sameCircleFlat D w₂ (4 * r₁) (4 * r₁ + 2) =
                  sameCircleFlat D w (4 * r₁) (4 * r₁ + 2) :=
                h_diff_col_sameCircle w r₂ r₁ hw hr₂ hr₁ hκ₂ (Ne.symm hcol)
              dsimp only [M]
              rw [hsc₁₂, hsc₂₁, mul_comm]
          · rw [h_mu_zero_of_bichrom w₁ r₂ hκ₂, h_mu_zero_of_bichrom w r₂ hκ₂]; ring
        · rw [h_mu_zero_of_bichrom w r₁ hκ₁, h_mu_zero_of_bichrom w₂ r₁ hκ₁]; ring
      · have hw₁_r₂ : w₁.getD r₂ false = true := by
          dsimp only [w₁]; rw [h_getD_set_ne w r₁ r₂ true false hne, hw_r₂]
        rw [h_mu_zero_of_true w₁ r₂ hw₁_r₂, h_mu_zero_of_true w r₂ hw_r₂]; ring
    · have hw₂_r₁ : w₂.getD r₁ false = true := by
        dsimp only [w₂]; rw [h_getD_set_ne w r₂ r₁ true false (Ne.symm hne), hw_r₁]
      rw [h_mu_zero_of_true w r₁ hw_r₁, h_mu_zero_of_true w₂ r₁ hw₂_r₁]; ring

  have h_sq_anticomm : ∀ (w : List Bool) (r₁ r₂ : ℕ),
      isValidLeeGen D (w, κ) = true →
      r₁ < D.length → r₂ < D.length → r₁ ≠ r₂ →
      muEdgeCoeff D w κ r₁ * muEdgeCoeff D (w.set r₁ true) κ r₂ +
        muEdgeCoeff D w κ r₂ * muEdgeCoeff D (w.set r₂ true) κ r₁ = 0 := by
    intro w r₁ r₂ hw hr₁ hr₂ hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact h_sq_lt w r₁ r₂ hw hr₁ hr₂ hlt
    · rw [add_comm]
      exact h_sq_lt w r₂ r₁ hw hr₂ hr₁ hgt

  
  
  
  have h_rat_list_sum_mul : ∀ {β : Type} (c : ℚ) (xs : List β) (f : β → ℚ),
      (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
    intro β c xs f
    induction xs with
    | nil => simp
    | cons hd tl ih => simp [mul_add, ih]

  have h_rat_list_sum_mul_right : ∀ {β : Type} (xs : List β) (f : β → ℚ) (c : ℚ),
      (xs.map f).sum * c = (xs.map (fun x => f x * c)).sum := by
    intro β xs f c
    induction xs with
    | nil => simp
    | cons hd tl ih => simp [add_mul, ih]

  have h_list_sum_partition : ∀ {β : Type} (xs : List β) (p : β → Bool) (f : β → ℚ),
      (xs.map f).sum =
        ((xs.filter p).map f).sum + ((xs.filter (fun x => !p x)).map f).sum := by
    intro β xs p f
    induction xs with
    | nil => simp
    | cons hd tl ih =>
        cases hp : p hd <;> simp [hp, ih] <;> ring

  have h_list_sum_eq_zero : ∀ {β : Type} (xs : List β) (f : β → ℚ),
      (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0 := by
    intro β xs f hzero
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, hzero hd (by simp), zero_add]
        exact ih (fun x hx => hzero x (by simp [hx]))

  have h_list_sum_eq_single : ∀ {β : Type} (xs : List β) (x₀ : β) (f : β → ℚ),
      xs.Nodup → x₀ ∈ xs → (∀ x ∈ xs, x ≠ x₀ → f x = 0) →
      (xs.map f).sum = f x₀ := by
    intro β xs x₀ f hnodup hx₀ hzero
    induction xs with
    | nil => cases hx₀
    | cons hd tl ih =>
        rw [List.nodup_cons] at hnodup
        rcases hnodup with ⟨hhd_not_mem, htl_nodup⟩
        simp only [List.map_cons, List.sum_cons]
        by_cases h_eq : x₀ = hd
        · subst h_eq
          have h_tl_zero : (tl.map f).sum = 0 := by
            apply h_list_sum_eq_zero
            intro x hx
            apply hzero x (by simp [hx])
            intro h_eq'
            subst h_eq'
            exact hhd_not_mem hx
          rw [h_tl_zero, add_zero]
        · have hx₀_tl : x₀ ∈ tl := by
            rcases List.mem_cons.mp hx₀ with rfl | hmem
            · exact False.elim (h_eq rfl)
            · exact hmem
          rw [hzero hd (by simp) (Ne.symm h_eq), zero_add]
          exact ih htl_nodup hx₀_tl (fun x hx hne => hzero x (by simp [hx]) hne)

  have h_inner_comm : ∀ u w : LinkLeeGen → ℚ, innerLinkLee L u w = innerLinkLee L w u := by
    intro u w
    unfold innerLinkLee
    congr 1
    apply List.map_congr_left
    intro g _
    exact mul_comm (u g) (w g)

  have h_inner_zero_right : ∀ u : LinkLeeGen → ℚ, innerLinkLee L u 0 = 0 := by
    intro u
    unfold innerLinkLee
    simp only [Pi.zero_apply, mul_zero]
    exact h_list_sum_eq_zero _ _ (fun _ _ => rfl)

  have h_inner_add_right : ∀ u w₁ w₂ : LinkLeeGen → ℚ,
      innerLinkLee L u (w₁ + w₂) = innerLinkLee L u w₁ + innerLinkLee L u w₂ := by
    intro u w₁ w₂
    unfold innerLinkLee
    simp only [Pi.add_apply, mul_add, List.sum_map_add]

  have h_inner_smul_right : ∀ (u : LinkLeeGen → ℚ) (c : ℚ) (w : LinkLeeGen → ℚ),
      innerLinkLee L u (c • w) = c * innerLinkLee L u w := by
    intro u c w
    unfold innerLinkLee
    have h_fn : (fun g => u g * (c • w) g) = (fun g => c * (u g * w g)) := by
      funext g
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h_fn]
    exact h_rat_list_sum_mul c (allValidLinkLeeGens L) (fun g => u g * w g)

  have h_inner_smul_left : ∀ (c : ℚ) (u w : LinkLeeGen → ℚ),
      innerLinkLee L (c • u) w = c * innerLinkLee L u w := by
    intro c u w
    rw [h_inner_comm, h_inner_smul_right, h_inner_comm]

  have h_inner_list_sum_right : ∀ {β : Type} (u : LinkLeeGen → ℚ) (xs : List β)
      (f : β → LinkLeeGen → ℚ),
      innerLinkLee L u (xs.map f).sum = (xs.map (fun x => innerLinkLee L u (f x))).sum := by
    intro β u xs f
    induction xs with
    | nil => exact h_inner_zero_right u
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [h_inner_add_right, ih]

  have h_inner_list_sum_left : ∀ {β : Type} (xs : List β) (f : β → LinkLeeGen → ℚ)
      (w : LinkLeeGen → ℚ),
      innerLinkLee L (xs.map f).sum w = (xs.map (fun x => innerLinkLee L (f x) w)).sum := by
    intro β xs f w
    rw [h_inner_comm, h_inner_list_sum_right]
    congr 1
    apply List.map_congr_left
    intro x _
    exact h_inner_comm w (f x)

  have h_sq_sum_zero : ∀ (gs : List LinkLeeGen) (u : LinkLeeGen → ℚ),
      (gs.map (fun g => u g * u g)).sum = 0 → ∀ g ∈ gs, u g = 0 := by
    intro gs u
    induction gs with
    | nil => intro _ g hg; cases hg
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, List.mem_cons]
        intro hsum g hg
        have h_hd_nonneg : 0 ≤ u hd * u hd := mul_self_nonneg (u hd)
        have h_tl_nonneg : 0 ≤ (tl.map (fun x => u x * u x)).sum := by
          clear hsum hg ih
          induction tl with
          | nil => simp
          | cons x xs ih2 =>
              simp only [List.map_cons, List.sum_cons]
              exact add_nonneg (mul_self_nonneg (u x)) ih2
        have h_hd_sq : u hd * u hd = 0 := by linarith
        have h_tl_sum : (tl.map (fun x => u x * u x)).sum = 0 := by linarith
        rcases hg with rfl | hmem
        · exact mul_self_eq_zero.mp h_hd_sq
        · exact ih h_tl_sum g hmem

  have h_eq_zero_of_inner_self : ∀ u : LinkLeeGen → ℚ,
      (∀ g : LinkLeeGen, (allValidLinkLeeGens L).contains g = false → u g = 0) →
      innerLinkLee L u u = 0 → u = 0 := by
    intro u hsupp hself
    funext g
    simp only [Pi.zero_apply]
    cases hcont : (allValidLinkLeeGens L).contains g with
    | false => exact hsupp g hcont
    | true =>
        exact h_sq_sum_zero (allValidLinkLeeGens L) u hself g (List.contains_iff_mem.mp hcont)

  have h_diff_zero : linkLeeDiff L 0 = 0 := by
    funext g'
    simp only [linkLeeDiff, Pi.zero_apply, zero_mul]
    split_ifs with h
    · exact h_list_sum_eq_zero _ _ (fun _ _ => rfl)
    · rfl

  have h_diff_add : ∀ u v : LinkLeeGen → ℚ,
      linkLeeDiff L (u + v) = linkLeeDiff L u + linkLeeDiff L v := by
    intro u v
    funext g'
    simp only [linkLeeDiff, Pi.add_apply]
    split_ifs with h
    · simp only [add_mul, List.sum_map_add]
    · simp

  have h_diff_smul : ∀ (c : ℚ) (u : LinkLeeGen → ℚ),
      linkLeeDiff L (c • u) = c • linkLeeDiff L u := by
    intro c u
    funext g'
    simp only [linkLeeDiff, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · simp only [mul_assoc]
      exact h_rat_list_sum_mul c (allValidLinkLeeGens L)
        (fun g => u g * (linkLeeDiffCoeffInt L g g' : ℚ))
    · simp

  have h_diff_list_sum : ∀ {β : Type} (xs : List β) (f : β → LinkLeeGen → ℚ),
      linkLeeDiff L (xs.map f).sum = (xs.map (fun x => linkLeeDiff L (f x))).sum := by
    intro β xs f
    induction xs with
    | nil => exact h_diff_zero
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [h_diff_add, ih]

  have h_chain_zero : ∀ i : ℤ, IsLinkLeeChain L i 0 := by
    intro i g hg
    exact False.elim (hg rfl)

  have h_chain_add : ∀ (i : ℤ) (u v : LinkLeeGen → ℚ),
      IsLinkLeeChain L i u → IsLinkLeeChain L i v → IsLinkLeeChain L i (u + v) := by
    intro i u v hu hv g hne
    by_cases hug : u g = 0
    · simp only [Pi.add_apply, hug, zero_add] at hne
      exact hv g hne
    · exact hu g hug

  have h_chain_smul : ∀ (i : ℤ) (c : ℚ) (u : LinkLeeGen → ℚ),
      IsLinkLeeChain L i u → IsLinkLeeChain L i (c • u) := by
    intro i c u hu g hne
    apply hu g
    intro hug
    simp [Pi.smul_apply, hug] at hne

  have h_chain_list_sum : ∀ {β : Type} (i : ℤ) (xs : List β) (f : β → LinkLeeGen → ℚ),
      (∀ x ∈ xs, IsLinkLeeChain L i (f x)) → IsLinkLeeChain L i (xs.map f).sum := by
    intro β i xs f hxs
    induction xs with
    | nil => exact h_chain_zero i
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact h_chain_add i _ _ (hxs hd (by simp)) (ih (fun x hx => hxs x (by simp [hx])))

  
  
  
  have h_ex_r₀ : ∃ r₀ < D.length, κ.getD (4 * r₀) false = κ.getD (4 * r₀ + 2) false := by
    have hall : (List.range D.length).all
        (fun r => κ.getD (4 * r) false != κ.getD (4 * r + 2) false) = false := h_nonalt
    obtain ⟨r₀, hr₀_mem, hnot⟩ := List.all_eq_false.mp hall
    refine ⟨r₀, List.mem_range.mp hr₀_mem, ?_⟩
    by_contra hne
    exact hnot (bne_iff_ne.mpr hne)
  obtain ⟨r₀, hr₀, hκ_mono⟩ := h_ex_r₀

  have h_mu_r₀_ne : ∀ x : List Bool, x.getD r₀ false = false → muEdgeCoeff D x κ r₀ ≠ 0 := by
    intro x hxf
    rw [h_mu_active x r₀ hr₀ hxf hκ_mono]
    apply mul_ne_zero
    · unfold koszulSignInt
      dsimp only
      split_ifs <;> norm_num
    · split_ifs <;> norm_num

  let V₀ : List (List Bool) :=
    (allBoolLists D.length).filter (fun v =>
      isValidLeeGen D (v, κ) && (leeHomGrading D v == 0))
  have hzκ_def : zκ = (V₀.map (fun v => α v • psiBasis L v κ)).sum := rfl
  let vsPos : List (List Bool) := V₀.filter (fun v => v.getD r₀ false)
  let vsNeg : List (List Bool) := V₀.filter (fun v => !v.getD r₀ false)
  let bκ : LinkLeeGen → ℚ :=
    (vsPos.map (fun u =>
      (α u / muEdgeCoeff D (u.set r₀ false) κ r₀) • psiBasis L (u.set r₀ false) κ)).sum

  have hV₀_nodup : V₀.Nodup := (h_allBoolLists_nodup D.length).filter _
  have hvsPos_nodup : vsPos.Nodup := hV₀_nodup.filter _
  have hvsNeg_nodup : vsNeg.Nodup := hV₀_nodup.filter _

  have hV₀_props : ∀ v ∈ V₀,
      v.length = D.length ∧ isValidLeeGen D (v, κ) = true ∧ leeHomGrading D v = 0 := by
    intro v hv
    obtain ⟨hmem_all, hflt⟩ := List.mem_filter.mp hv
    simp only [Bool.and_eq_true, beq_iff_eq] at hflt
    exact ⟨(h_allBoolLists_mem D.length v).mp hmem_all, hflt.1, hflt.2⟩

  have hvsPos_props : ∀ u ∈ vsPos,
      u.length = D.length ∧ isValidLeeGen D (u, κ) = true ∧
      leeHomGrading D u = 0 ∧ u.getD r₀ false = true := by
    intro u hu
    obtain ⟨hu_V₀, hu_t⟩ := List.mem_filter.mp hu
    obtain ⟨hlen, hval, hgr⟩ := hV₀_props u hu_V₀
    exact ⟨hlen, hval, hgr, hu_t⟩

  have hvsNeg_props : ∀ u ∈ vsNeg,
      u.length = D.length ∧ isValidLeeGen D (u, κ) = true ∧
      leeHomGrading D u = 0 ∧ u.getD r₀ false = false := by
    intro u hu
    obtain ⟨hu_V₀, hu_f⟩ := List.mem_filter.mp hu
    obtain ⟨hlen, hval, hgr⟩ := hV₀_props u hu_V₀
    simp only [Bool.not_eq_true'] at hu_f
    exact ⟨hlen, hval, hgr, hu_f⟩

  have hbκ_chain : IsLinkLeeChain L (-1) bκ := by
    apply h_chain_list_sum (-1) vsPos
    intro u hu
    obtain ⟨hu_len, hu_val, hu_gr, hu_t⟩ := hvsPos_props u hu
    apply h_chain_smul
    have hw_val : isValidLeeGen D (u.set r₀ false, κ) = true :=
      h_set_valid u r₀ false hu_val hr₀ hκ_mono
    have hw_gr : leeHomGrading D (u.set r₀ false) = -1 := by
      rw [h_gr_down u r₀ (by omega) hu_t, hu_gr]
      norm_num
    have hch := h_mem (u.set r₀ false) hw_val
    rw [hw_gr] at hch
    exact hch

  let InV0Span : (LinkLeeGen → ℚ) → Prop := fun u =>
    (∀ g : LinkLeeGen, (allValidLinkLeeGens L).contains g = false → u g = 0) ∧
    (∀ w : LinkLeeGen → ℚ,
      (∀ v ∈ V₀, innerLinkLee L w (psiBasis L v κ) = 0) →
      innerLinkLee L w u = 0)

  have h_span_zero : InV0Span 0 :=
    ⟨fun _ _ => rfl, fun w _ => h_inner_zero_right w⟩

  have h_span_add : ∀ u₁ u₂ : LinkLeeGen → ℚ,
      InV0Span u₁ → InV0Span u₂ → InV0Span (u₁ + u₂) := by
    intro u₁ u₂ hu₁ hu₂
    refine ⟨?_, ?_⟩
    · intro g hg
      simp only [Pi.add_apply, hu₁.1 g hg, hu₂.1 g hg, add_zero]
    · intro w hw
      rw [h_inner_add_right, hu₁.2 w hw, hu₂.2 w hw, add_zero]

  have h_span_smul : ∀ (c : ℚ) (u : LinkLeeGen → ℚ),
      InV0Span u → InV0Span (c • u) := by
    intro c u hu
    refine ⟨?_, ?_⟩
    · intro g hg
      simp only [Pi.smul_apply, hu.1 g hg, smul_zero]
    · intro w hw
      rw [h_inner_smul_right, hu.2 w hw, mul_zero]

  have h_span_list_sum : ∀ {β : Type} (xs : List β) (f : β → LinkLeeGen → ℚ),
      (∀ x ∈ xs, InV0Span (f x)) → InV0Span (xs.map f).sum := by
    intro β xs f hxs
    induction xs with
    | nil => exact h_span_zero
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact h_span_add _ _ (hxs hd (by simp)) (ih (fun x hx => hxs x (by simp [hx])))

  have h_span_psi : ∀ v ∈ V₀, InV0Span (psiBasis L v κ) := by
    intro v hv
    refine ⟨?_, ?_⟩
    · intro g hg
      unfold psiBasis
      rw [hg]
      rfl
    · intro w hw
      exact hw v hv

  have hzκ_span : InV0Span zκ := by
    rw [hzκ_def]
    apply h_span_list_sum
    intro v hv
    exact h_span_smul (α v) _ (h_span_psi v hv)

  have hdbκ_span : InV0Span (linkLeeDiff L bκ) := by
    dsimp only [bκ]
    rw [h_diff_list_sum]
    apply h_span_list_sum
    intro u hu
    obtain ⟨hu_len, hu_val, hu_gr, hu_t⟩ := hvsPos_props u hu
    let w := u.set r₀ false
    have hw_val : isValidLeeGen D (w, κ) = true := h_set_valid u r₀ false hu_val hr₀ hκ_mono
    have hw_len : w.length = D.length := by simp [w, hu_len]
    have hw_gr : leeHomGrading D w = -1 := by
      dsimp only [w]
      rw [h_gr_down u r₀ (by omega) hu_t, hu_gr]
      norm_num
    rw [h_diff_smul, h_diff w hw_val]
    apply h_span_smul
    apply h_span_list_sum
    intro r hr_mem
    have hr : r < D.length := List.mem_range.mp hr_mem
    cases hw_r : w.getD r false
    · by_cases hκ_r : κ.getD (4 * r) false = κ.getD (4 * r + 2) false
      · apply h_span_smul
        apply h_span_psi (w.set r true)
        rw [List.mem_filter]
        refine ⟨(h_allBoolLists_mem D.length (w.set r true)).mpr (by simp [hw_len]), ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq]
        refine ⟨h_set_valid w r true hw_val hr hκ_r, ?_⟩
        rw [h_gr_up w r (by omega) hw_r, hw_gr]
        norm_num
      · rw [h_mu_zero_of_bichrom w r hκ_r, zero_smul]
        exact h_span_zero
    · rw [h_mu_zero_of_true w r hw_r, zero_smul]
      exact h_span_zero

  have h_ip_zκ : ∀ v ∈ V₀,
      innerLinkLee L zκ (psiBasis L v κ) =
        α v * ((2 : ℚ) ^ (circleRepsFlat D v).length) := by
    intro v hv
    obtain ⟨_, hv_val, _⟩ := hV₀_props v hv
    rw [hzκ_def, h_inner_list_sum_left]
    have h_single := h_list_sum_eq_single V₀ v
      (fun u => innerLinkLee L (α u • psiBasis L u κ) (psiBasis L v κ))
      hV₀_nodup hv
      (fun u hu hne => by
        obtain ⟨_, hu_val, _⟩ := hV₀_props u hu
        rw [h_inner_smul_left, h_orth u v hu_val hv_val, if_neg hne, mul_zero])
    rw [h_single, h_inner_smul_left, h_orth v v hv_val hv_val, if_pos rfl]

  
  
  
  have h_ip_dbκ : ∀ v ∈ V₀,
      innerLinkLee L (linkLeeDiff L bκ) (psiBasis L v κ) =
        α v * ((2 : ℚ) ^ (circleRepsFlat D v).length) := by
    intro v hv
    obtain ⟨hv_len, hv_val, _⟩ := hV₀_props v hv
    cases hv_r₀ : v.getD r₀ false
    · 
      let v_pos := v.set r₀ true
      let Nv : ℚ := (2 : ℚ) ^ (circleRepsFlat D v).length
      let Nv_pos : ℚ := (2 : ℚ) ^ (circleRepsFlat D v_pos).length
      have hv_pos_val : isValidLeeGen D (v_pos, κ) = true :=
        h_set_valid v r₀ true hv_val hr₀ hκ_mono
      have hv_pos_t : v_pos.getD r₀ false = true :=
        h_getD_set_self v r₀ true false (by omega)
      have hv_pos_back : v_pos.set r₀ false = v := by
        dsimp only [v_pos]
        rw [List.set_set]
        exact h_set_self_val v r₀ false hv_r₀

      
      have h_diamond : ∀ u ∈ vsPos, ∀ r : ℕ, r ≠ r₀ →
          ((u.set r₀ false).set r true = v ↔ u.set r true = v_pos) := by
        intro u hu r hr_ne
        obtain ⟨_, _, _, hu_t⟩ := hvsPos_props u hu
        constructor
        · intro h_eq
          have h1 : ((u.set r₀ false).set r true).set r₀ true = v_pos :=
            congrArg (fun l => l.set r₀ true) h_eq
          rw [List.set_comm true true hr_ne, List.set_set,
              h_set_self_val u r₀ true hu_t] at h1
          exact h1
        · intro h_eq
          have h1 : (u.set r true).set r₀ false = v_pos.set r₀ false :=
            congrArg (fun l => l.set r₀ false) h_eq
          rw [List.set_comm true false hr_ne, hv_pos_back] at h1
          exact h1

      let S₁ : ℚ :=
        (vsPos.map (fun u =>
          ((List.range D.length).map (fun r =>
            if r ≠ r₀ ∧ u.getD r false = false ∧ u.set r true = v_pos then
              (α u / muEdgeCoeff D (u.set r₀ false) κ r₀) *
                muEdgeCoeff D (u.set r₀ false) κ r
            else 0)).sum)).sum

      let S₂ : ℚ :=
        (vsPos.map (fun u =>
          ((List.range D.length).map (fun r =>
            if r ≠ r₀ ∧ u.getD r false = false ∧ u.set r true = v_pos then
              α u * muEdgeCoeff D u κ r
            else 0)).sum)).sum

      
      have h_db_eq : innerLinkLee L (linkLeeDiff L bκ) (psiBasis L v κ) = S₁ * Nv := by
        dsimp only [bκ, S₁]
        rw [h_diff_list_sum, h_inner_list_sum_left, h_rat_list_sum_mul_right]
        congr 1
        apply List.map_congr_left
        intro u hu
        obtain ⟨hu_len, hu_val, _, hu_t⟩ := hvsPos_props u hu
        let w := u.set r₀ false
        let γ := α u / muEdgeCoeff D w κ r₀
        have hw_val : isValidLeeGen D (w, κ) = true := h_set_valid u r₀ false hu_val hr₀ hκ_mono
        rw [h_diff_smul, h_inner_smul_left, h_diff w hw_val, h_inner_list_sum_left,
            ← h_rat_list_sum_mul, h_rat_list_sum_mul_right]
        congr 1
        apply List.map_congr_left
        intro r hr_mem
        have hr : r < D.length := List.mem_range.mp hr_mem
        rw [h_inner_smul_left]
        change γ * (muEdgeCoeff D w κ r * innerLinkLee L (psiBasis L (w.set r true) κ) (psiBasis L v κ)) =
          (if r ≠ r₀ ∧ u.getD r false = false ∧ u.set r true = v_pos then
            γ * muEdgeCoeff D w κ r else 0) * Nv
        by_cases hr_ne : r = r₀
        · subst r
          have hw_back : w.set r₀ true = u := by
            dsimp only [w]; rw [List.set_set]; exact h_set_self_val u r₀ true hu_t
          have hu_ne_v : u ≠ v := by
            intro heq; rw [heq, hv_r₀] at hu_t; cases hu_t
          rw [hw_back, h_orth u v hu_val hv_val, if_neg hu_ne_v]
          simp
        · cases hu_r : u.getD r false
          · have hw_r : w.getD r false = false := by
              dsimp only [w]; rw [h_getD_set_ne u r₀ r false false (Ne.symm hr_ne), hu_r]
            by_cases hκ_r : κ.getD (4 * r) false = κ.getD (4 * r + 2) false
            · have hwr_val : isValidLeeGen D (w.set r true, κ) = true :=
                h_set_valid w r true hw_val hr hκ_r
              rw [h_orth (w.set r true) v hwr_val hv_val]
              by_cases hdiam : u.set r true = v_pos
              · have hwr_eq : w.set r true = v := (h_diamond u hu r hr_ne).mpr hdiam
                rw [if_pos hwr_eq, hwr_eq, if_pos ⟨hr_ne, rfl, hdiam⟩]
                dsimp only [Nv]
                ring
              · have hwr_ne : w.set r true ≠ v :=
                  fun h => hdiam ((h_diamond u hu r hr_ne).mp h)
                rw [if_neg hwr_ne]
                simp [hdiam]
            · rw [h_mu_zero_of_bichrom w r hκ_r]
              split_ifs <;> ring
          · have hw_r : w.getD r false = true := by
              dsimp only [w]; rw [h_getD_set_ne u r₀ r false false (Ne.symm hr_ne), hu_r]
            rw [h_mu_zero_of_true w r hw_r]
            simp

      
      have h_dz_eq : α v * muEdgeCoeff D v κ r₀ + S₂ = 0 := by
        let F : List Bool → ℚ := fun u =>
          innerLinkLee L (linkLeeDiff L (α u • psiBasis L u κ)) (psiBasis L v_pos κ)
        have h_tot_zero : (V₀.map F).sum = 0 := by
          have h0 : innerLinkLee L (linkLeeDiff L zκ) (psiBasis L v_pos κ) = 0 := by
            rw [hz, h_inner_comm, h_inner_zero_right]
          rw [hzκ_def, h_diff_list_sum, h_inner_list_sum_left] at h0
          exact h0
        have h_part : (V₀.map F).sum = (vsPos.map F).sum + (vsNeg.map F).sum :=
          h_list_sum_partition V₀ (fun u => u.getD r₀ false) F
        have h_neg_sum : (vsNeg.map F).sum = (α v * muEdgeCoeff D v κ r₀) * Nv_pos := by
          have hv_in_neg : v ∈ vsNeg := List.mem_filter.mpr ⟨hv, by rw [hv_r₀]; rfl⟩
          have h_single_u := h_list_sum_eq_single vsNeg v F hvsNeg_nodup hv_in_neg
            (fun u hu hne => by
              obtain ⟨hu_len, hu_val, _, hu_f⟩ := hvsNeg_props u hu
              dsimp only [F]
              rw [h_diff_smul, h_inner_smul_left, h_diff u hu_val, h_inner_list_sum_left]
              have h_single_r := h_list_sum_eq_single (List.range D.length) r₀
                (fun r => innerLinkLee L (muEdgeCoeff D u κ r • psiBasis L (u.set r true) κ)
                  (psiBasis L v_pos κ))
                List.nodup_range (List.mem_range.mpr hr₀)
                (fun r hr_mem hr_ne => by
                  have hr : r < D.length := List.mem_range.mp hr_mem
                  rw [h_inner_smul_left]
                  cases hu_r : u.getD r false
                  · by_cases hκ_r : κ.getD (4 * r) false = κ.getD (4 * r + 2) false
                    · have hur_val : isValidLeeGen D (u.set r true, κ) = true :=
                        h_set_valid u r true hu_val hr hκ_r
                      have hur_ne : u.set r true ≠ v_pos := by
                        intro heq
                        have hget := congrArg (fun l => l.getD r₀ false) heq
                        rw [h_getD_set_ne u r r₀ true false hr_ne, hu_f, hv_pos_t] at hget
                        cases hget
                      rw [h_orth (u.set r true) v_pos hur_val hv_pos_val, if_neg hur_ne, mul_zero]
                    · rw [h_mu_zero_of_bichrom u r hκ_r, zero_mul]
                  · rw [h_mu_zero_of_true u r hu_r, zero_mul])
              rw [h_single_r, h_inner_smul_left]
              have hur₀_val : isValidLeeGen D (u.set r₀ true, κ) = true :=
                h_set_valid u r₀ true hu_val hr₀ hκ_mono
              have hur₀_ne : u.set r₀ true ≠ v_pos := by
                intro heq
                have hback := congrArg (fun l => l.set r₀ false) heq
                rw [List.set_set, h_set_self_val u r₀ false hu_f, hv_pos_back] at hback
                exact hne hback
              rw [h_orth (u.set r₀ true) v_pos hur₀_val hv_pos_val, if_neg hur₀_ne,
                  mul_zero, mul_zero])
          rw [h_single_u]
          dsimp only [F]
          rw [h_diff_smul, h_inner_smul_left, h_diff v hv_val, h_inner_list_sum_left]
          have h_single_v := h_list_sum_eq_single (List.range D.length) r₀
            (fun r => innerLinkLee L (muEdgeCoeff D v κ r • psiBasis L (v.set r true) κ)
              (psiBasis L v_pos κ))
            List.nodup_range (List.mem_range.mpr hr₀)
            (fun r hr_mem hr_ne => by
              have hr : r < D.length := List.mem_range.mp hr_mem
              rw [h_inner_smul_left]
              cases hv_r : v.getD r false
              · by_cases hκ_r : κ.getD (4 * r) false = κ.getD (4 * r + 2) false
                · have hvr_val : isValidLeeGen D (v.set r true, κ) = true :=
                    h_set_valid v r true hv_val hr hκ_r
                  have hvr_ne : v.set r true ≠ v_pos := by
                    intro heq
                    have hget := congrArg (fun l => l.getD r₀ false) heq
                    rw [h_getD_set_ne v r r₀ true false hr_ne, hv_r₀, hv_pos_t] at hget
                    cases hget
                  rw [h_orth (v.set r true) v_pos hvr_val hv_pos_val, if_neg hvr_ne, mul_zero]
                · rw [h_mu_zero_of_bichrom v r hκ_r, zero_mul]
              · rw [h_mu_zero_of_true v r hv_r, zero_mul])
          rw [h_single_v, h_inner_smul_left]
          change α v * (muEdgeCoeff D v κ r₀ *
            innerLinkLee L (psiBasis L v_pos κ) (psiBasis L v_pos κ)) =
            (α v * muEdgeCoeff D v κ r₀) * Nv_pos
          rw [h_orth v_pos v_pos hv_pos_val hv_pos_val, if_pos rfl]
          ring
        have h_pos_sum : (vsPos.map F).sum = S₂ * Nv_pos := by
          dsimp only [F, S₂]
          rw [h_rat_list_sum_mul_right]
          congr 1
          apply List.map_congr_left
          intro u hu
          obtain ⟨_, hu_val, _, hu_t⟩ := hvsPos_props u hu
          rw [h_diff_smul, h_inner_smul_left, h_diff u hu_val, h_inner_list_sum_left,
              ← h_rat_list_sum_mul, h_rat_list_sum_mul_right]
          congr 1
          apply List.map_congr_left
          intro r hr_mem
          have hr : r < D.length := List.mem_range.mp hr_mem
          rw [h_inner_smul_left]
          by_cases hr_ne : r = r₀
          · subst r
            rw [h_mu_zero_of_true u r₀ hu_t]
            simp
          · cases hu_r : u.getD r false
            · by_cases hκ_r : κ.getD (4 * r) false = κ.getD (4 * r + 2) false
              · have hur_val : isValidLeeGen D (u.set r true, κ) = true :=
                  h_set_valid u r true hu_val hr hκ_r
                rw [h_orth (u.set r true) v_pos hur_val hv_pos_val]
                by_cases hdiam : u.set r true = v_pos
                · rw [if_pos hdiam, if_pos ⟨hr_ne, rfl, hdiam⟩, hdiam]
                  dsimp only [Nv_pos]
                  ring
                · rw [if_neg hdiam]
                  simp [hdiam]
              · rw [h_mu_zero_of_bichrom u r hκ_r]
                split_ifs <;> ring
            · rw [h_mu_zero_of_true u r hu_r]
              simp
        rw [h_part, h_pos_sum, h_neg_sum] at h_tot_zero
        have h_prod_zero : (α v * muEdgeCoeff D v κ r₀ + S₂) * Nv_pos = 0 := by linarith
        have hNv_pos_ne : Nv_pos ≠ 0 := ne_of_gt (pow_pos (by norm_num : (0 : ℚ) < 2) _)
        exact (mul_eq_zero.mp h_prod_zero).resolve_right hNv_pos_ne

      
      have h_cancel_sum : S₁ * muEdgeCoeff D v κ r₀ + S₂ = 0 := by
        dsimp only [S₁, S₂]
        rw [h_rat_list_sum_mul_right, ← List.sum_map_add]
        apply h_list_sum_eq_zero
        intro u hu
        obtain ⟨hu_len, hu_val, _, hu_t⟩ := hvsPos_props u hu
        rw [h_rat_list_sum_mul_right, ← List.sum_map_add]
        apply h_list_sum_eq_zero
        intro r hr_mem
        have hr : r < D.length := List.mem_range.mp hr_mem
        by_cases hcond : r ≠ r₀ ∧ u.getD r false = false ∧ u.set r true = v_pos
        · rcases hcond with ⟨hr_ne, hu_r, hdiam⟩
          rw [if_pos ⟨hr_ne, hu_r, hdiam⟩, if_pos ⟨hr_ne, hu_r, hdiam⟩]
          let w := u.set r₀ false
          have hw_val : isValidLeeGen D (w, κ) = true := h_set_valid u r₀ false hu_val hr₀ hκ_mono
          have hw_r₀ : w.getD r₀ false = false := h_getD_set_self u r₀ false false (by omega)
          have hμ_w_ne : muEdgeCoeff D w κ r₀ ≠ 0 := h_mu_r₀_ne w hw_r₀
          have hw_set_r₀ : w.set r₀ true = u := by
            dsimp only [w]; rw [List.set_set]; exact h_set_self_val u r₀ true hu_t
          have hw_set_r : w.set r true = v := (h_diamond u hu r hr_ne).mpr hdiam
          have h_sq := h_sq_anticomm w r₀ r hw_val hr₀ hr (Ne.symm hr_ne)
          rw [hw_set_r₀, hw_set_r] at h_sq
          have h_div : α u / muEdgeCoeff D w κ r₀ * muEdgeCoeff D w κ r₀ = α u :=
            div_mul_cancel₀ (α u) hμ_w_ne
          change (α u / muEdgeCoeff D w κ r₀ * muEdgeCoeff D w κ r) * muEdgeCoeff D v κ r₀ +
            α u * muEdgeCoeff D u κ r = 0
          calc (α u / muEdgeCoeff D w κ r₀ * muEdgeCoeff D w κ r) * muEdgeCoeff D v κ r₀ +
                α u * muEdgeCoeff D u κ r
              = (α u / muEdgeCoeff D w κ r₀ * muEdgeCoeff D w κ r) * muEdgeCoeff D v κ r₀ +
                (α u / muEdgeCoeff D w κ r₀ * muEdgeCoeff D w κ r₀) * muEdgeCoeff D u κ r := by
                  rw [h_div]
            _ = (α u / muEdgeCoeff D w κ r₀) *
                (muEdgeCoeff D w κ r₀ * muEdgeCoeff D u κ r +
                  muEdgeCoeff D w κ r * muEdgeCoeff D v κ r₀) := by ring
            _ = 0 := by rw [h_sq, mul_zero]
        · rw [if_neg hcond, if_neg hcond]
          ring

      have hS₁_mul : S₁ * muEdgeCoeff D v κ r₀ = α v * muEdgeCoeff D v κ r₀ := by linarith
      have hS₁_eq : S₁ = α v := mul_right_cancel₀ (h_mu_r₀_ne v hv_r₀) hS₁_mul
      rw [h_db_eq, hS₁_eq]

    · 
      have hv_in_pos : v ∈ vsPos := List.mem_filter.mpr ⟨hv, hv_r₀⟩
      dsimp only [bκ]
      rw [h_diff_list_sum, h_inner_list_sum_left]
      have h_each_u : ∀ u ∈ vsPos,
          innerLinkLee L
            (linkLeeDiff L ((α u / muEdgeCoeff D (u.set r₀ false) κ r₀) •
              psiBasis L (u.set r₀ false) κ))
            (psiBasis L v κ) =
          α u * innerLinkLee L (psiBasis L u κ) (psiBasis L v κ) := by
        intro u hu
        obtain ⟨hu_len, hu_val, _, hu_t⟩ := hvsPos_props u hu
        let w := u.set r₀ false
        have hw_val : isValidLeeGen D (w, κ) = true := h_set_valid u r₀ false hu_val hr₀ hκ_mono
        have hw_r₀ : w.getD r₀ false = false := h_getD_set_self u r₀ false false (by omega)
        rw [h_diff_smul, h_inner_smul_left, h_diff w hw_val, h_inner_list_sum_left]
        have h_single_r := h_list_sum_eq_single (List.range D.length) r₀
          (fun r => innerLinkLee L (muEdgeCoeff D w κ r • psiBasis L (w.set r true) κ)
            (psiBasis L v κ))
          List.nodup_range (List.mem_range.mpr hr₀)
          (fun r hr_mem hr_ne => by
            have hr : r < D.length := List.mem_range.mp hr_mem
            rw [h_inner_smul_left]
            cases hw_r : w.getD r false
            · by_cases hκ_r : κ.getD (4 * r) false = κ.getD (4 * r + 2) false
              · have hwr_val : isValidLeeGen D (w.set r true, κ) = true :=
                  h_set_valid w r true hw_val hr hκ_r
                have hwr_ne : w.set r true ≠ v := by
                  intro heq
                  have hget := congrArg (fun l => l.getD r₀ false) heq
                  rw [h_getD_set_ne w r r₀ true false hr_ne, hw_r₀, hv_r₀] at hget
                  cases hget
                rw [h_orth (w.set r true) v hwr_val hv_val, if_neg hwr_ne, mul_zero]
              · rw [h_mu_zero_of_bichrom w r hκ_r, zero_mul]
            · rw [h_mu_zero_of_true w r hw_r, zero_mul])
        rw [h_single_r, h_inner_smul_left]
        have hw_set_r₀ : w.set r₀ true = u := by
          dsimp only [w]; rw [List.set_set]; exact h_set_self_val u r₀ true hu_t
        rw [hw_set_r₀, ← mul_assoc, div_mul_cancel₀ (α u) (h_mu_r₀_ne w hw_r₀)]
      have h_single_pos := h_list_sum_eq_single vsPos v
        (fun u => innerLinkLee L
          (linkLeeDiff L ((α u / muEdgeCoeff D (u.set r₀ false) κ r₀) •
            psiBasis L (u.set r₀ false) κ))
          (psiBasis L v κ))
        hvsPos_nodup hv_in_pos
        (fun u hu hne => by
          obtain ⟨_, hu_val, _, _⟩ := hvsPos_props u hu
          rw [h_each_u u hu, h_orth u v hu_val hv_val, if_neg hne, mul_zero])
      rw [h_single_pos, h_each_u v hv_in_pos, h_orth v v hv_val hv_val, if_pos rfl]

  
  
  
  refine ⟨bκ, hbκ_chain, ?_⟩
  let Δ : LinkLeeGen → ℚ := zκ + (-1 : ℚ) • linkLeeDiff L bκ
  have hΔ_span : InV0Span Δ := h_span_add zκ _ hzκ_span (h_span_smul (-1) _ hdbκ_span)
  have hΔ_self : innerLinkLee L Δ Δ = 0 := by
    apply hΔ_span.2 Δ
    intro v hv
    dsimp only [Δ]
    rw [h_inner_comm, h_inner_add_right, h_inner_smul_right,
        h_inner_comm (psiBasis L v κ) zκ,
        h_inner_comm (psiBasis L v κ) (linkLeeDiff L bκ),
        h_ip_zκ v hv, h_ip_dbκ v hv]
    ring
  have hΔ_zero : Δ = 0 := h_eq_zero_of_inner_self Δ hΔ_span.1 hΔ_self
  funext g
  have h_at := congrFun hΔ_zero g
  simp only [Δ, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h_at
  linarith


theorem single_knot_alternating_bijection (L : CheckerboardLink)
    (hL : IsValidCheckerboardLink L)
    (hf : L.numFree = 0)
    (hSingle : isSingleKnotDiagramBool L.crossings = true)
    (hns : L.numSecondComps = 0)
    (v κ : List Bool)
    (hValid : isValidLeeGen L.crossings (v, κ) = true)
    (hAlt : isAlternatingColoring L.crossings κ = true) :
    psiBasis L v κ = canonicalCocycle L (permissibleOri L true []) ∨
    psiBasis L v κ = canonicalCocycle L (permissibleOri L false []) :=
by
  have h_getD_eq : ∀ {α : Type} (xs : List α) (i : ℕ) (hi : i < xs.length) (d : α),
      xs.getD i d = xs[i]'hi := by
    intro α xs i hi d
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl

  have h_map_range_getD : ∀ {α : Type} (m : ℕ) (f : ℕ → α) (i : ℕ) (d : α),
      i < m → ((List.range m).map f).getD i d = f i := by
    intro α m f i d hi
    have hlen : i < ((List.range m).map f).length := by simp [hi]
    rw [h_getD_eq ((List.range m).map f) i hlen d]
    simp

  have h_beq_not_not : ∀ (x y z : Bool), ((x == !y) == !z) = ((x == y) == z) := by
    intro x y z; cases x <;> cases y <;> cases z <;> rfl
  have h_opp02 : ∀ (x y : Bool), (((!x) == y) == false) = ((x == y) == true) := by
    intro x y; cases x <;> cases y <;> rfl
  have h_opp13 : ∀ (x y z : Bool), (((!x) == y) == z) = ((x == y) == (!z)) := by
    intro x y z; cases x <;> cases y <;> cases z <;> rfl
  have h_beq_symm : ∀ (x y z : Bool), (x == y) = z → (y == z) = x := by
    intro x y z; cases x <;> cases y <;> cases z <;> decide
  have h_ite_beq : ∀ (x y : Bool), (if (x == y) then y else !y) = x := by
    intro x y; cases x <;> cases y <;> rfl
  have h_ori_xor : ∀ (x y z : Bool), ((x == z) == (y == !z)) = !(x == y) := by
    intro x y z; cases x <;> cases y <;> cases z <;> rfl

  have h_ins_perm : ∀ (x : ℕ) (l : List ℕ), (insertSortedNat x l).Perm (x :: l) := by
    intro x l
    induction l with
    | nil => exact List.Perm.refl [x]
    | cons y ys ih =>
        unfold insertSortedNat
        split_ifs
        · exact List.Perm.refl _
        · exact (ih.cons y).trans (List.Perm.swap x y ys)

  have h_sort_perm : ∀ (xs : List ℕ), (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl []
    | cons x tl ih =>
        unfold sortNatList
        exact (h_ins_perm x (sortNatList tl)).trans (ih.cons x)

  have h_dup_cnt : ∀ (N a : ℕ),
      ((List.range N).flatMap (fun k => [k + 1, k + 1])).count a =
        if 1 ≤ a ∧ a ≤ N then 2 else 0 := by
    intro N a
    induction N with
    | zero =>
        simp
        omega
    | succ N ih =>
        rw [List.range_succ, List.flatMap_append, List.count_append, ih]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.count_cons, List.count_nil]
        by_cases ha : a = N + 1
        · subst ha
          have h2 : 1 ≤ N + 1 ∧ N + 1 ≤ N + 1 := by omega
          simp [h2]
        · have hne : (N + 1 == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm ha)
          rw [hne]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          by_cases hle : 1 ≤ a ∧ a ≤ N
          · have hle' : 1 ≤ a ∧ a ≤ N + 1 := by omega
            simp [hle, hle']
          · have hle' : ¬ (1 ≤ a ∧ a ≤ N + 1) := by omega
            simp [hle, hle']

  have h_count_two : ∀ (xs : List ℕ) (a i j : ℕ) (hi : i < xs.length) (hj : j < xs.length),
      i < j → xs[i]'hi = a → xs[j]'hj = a → 2 ≤ xs.count a := by
    intro xs
    induction xs with
    | nil =>
        intro a i j hi
        simp at hi
    | cons x tl ih =>
        intro a i j hi hj hij hxi hxj
        rw [List.count_cons]
        cases i with
        | zero =>
            cases j with
            | zero => omega
            | succ j' =>
                simp only [List.getElem_cons_zero] at hxi
                simp only [List.getElem_cons_succ] at hxj
                subst hxi
                have hj'_lt : j' < tl.length := by simp at hj; omega
                have hmem : x ∈ tl := by
                  rw [← hxj]
                  exact List.getElem_mem hj'_lt
                have hpos : 0 < tl.count x := List.count_pos_iff.mpr hmem
                simp only [beq_self_eq_true, ↓reduceIte]
                omega
        | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
                simp only [List.getElem_cons_succ] at hxi hxj
                have hi'_lt : i' < tl.length := by simp at hi; omega
                have hj'_lt : j' < tl.length := by simp at hj; omega
                have h2 : 2 ≤ tl.count a := ih a i' j' hi'_lt hj'_lt (by omega) hxi hxj
                omega

  have h_count_three : ∀ (xs : List ℕ) (a i₀ i₁ i₂ : ℕ)
      (h₀ : i₀ < xs.length) (h₁ : i₁ < xs.length) (h₂ : i₂ < xs.length),
      i₀ < i₁ → i₁ < i₂ →
      xs[i₀]'h₀ = a → xs[i₁]'h₁ = a → xs[i₂]'h₂ = a → 3 ≤ xs.count a := by
    intro xs
    induction xs with
    | nil =>
        intro a i₀ i₁ i₂ h₀
        simp at h₀
    | cons x tl ih =>
        intro a i₀ i₁ i₂ h₀ h₁ h₂ h01 h12 hx0 hx1 hx2
        rw [List.count_cons]
        cases i₀ with
        | zero =>
            cases i₁ with
            | zero => omega
            | succ j₁ =>
                cases i₂ with
                | zero => omega
                | succ j₂ =>
                    simp only [List.getElem_cons_zero] at hx0
                    simp only [List.getElem_cons_succ] at hx1 hx2
                    subst hx0
                    have hj₁ : j₁ < tl.length := by simp at h₁; omega
                    have hj₂ : j₂ < tl.length := by simp at h₂; omega
                    have h2 : 2 ≤ tl.count x := h_count_two tl x j₁ j₂ hj₁ hj₂ (by omega) hx1 hx2
                    simp only [beq_self_eq_true, ↓reduceIte]
                    omega
        | succ j₀ =>
            cases i₁ with
            | zero => omega
            | succ j₁ =>
                cases i₂ with
                | zero => omega
                | succ j₂ =>
                    simp only [List.getElem_cons_succ] at hx0 hx1 hx2
                    have hj₀ : j₀ < tl.length := by simp at h₀; omega
                    have hj₁ : j₁ < tl.length := by simp at h₁; omega
                    have hj₂ : j₂ < tl.length := by simp at h₂; omega
                    have h3 : 3 ≤ tl.count a :=
                      ih a j₀ j₁ j₂ hj₀ hj₁ hj₂ (by omega) (by omega) hx0 hx1 hx2
                    omega

  have h_count_three_dist : ∀ (xs : List ℕ) (a p₁ p₂ q : ℕ),
      p₁ < xs.length → p₂ < xs.length → q < xs.length →
      p₁ ≠ p₂ → q ≠ p₁ → q ≠ p₂ →
      xs.getD p₁ 0 = a → xs.getD p₂ 0 = a → xs.getD q 0 = a →
      3 ≤ xs.count a := by
    intro xs a p₁ p₂ q hp₁ hp₂ hq hp12 hqp1 hqp2 ha1 ha2 haq
    rw [h_getD_eq xs p₁ hp₁ 0] at ha1
    rw [h_getD_eq xs p₂ hp₂ 0] at ha2
    rw [h_getD_eq xs q hq 0] at haq
    by_cases h12 : p₁ < p₂
    · by_cases hq1 : q < p₁
      · exact h_count_three xs a q p₁ p₂ hq hp₁ hp₂ hq1 h12 haq ha1 ha2
      · by_cases hq2 : q < p₂
        · exact h_count_three xs a p₁ q p₂ hp₁ hq hp₂ (by omega) hq2 ha1 haq ha2
        · exact h_count_three xs a p₁ p₂ q hp₁ hp₂ hq h12 (by omega) ha1 ha2 haq
    · have h21 : p₂ < p₁ := by omega
      by_cases hq2 : q < p₂
      · exact h_count_three xs a q p₂ p₁ hq hp₂ hp₁ hq2 h21 haq ha2 ha1
      · by_cases hq1 : q < p₁
        · exact h_count_three xs a p₂ q p₁ hp₂ hq hp₁ (by omega) hq1 ha2 haq ha1
        · exact h_count_three xs a p₂ p₁ q hp₂ hp₁ hq h21 (by omega) ha2 ha1 haq

  have h_arcs_idx : ∀ (M : PlanarDiagram),
      (diagramAllArcsFlat M).length = 4 * M.length ∧
      ∀ (r : ℕ) (hr : r < M.length),
        (diagramAllArcsFlat M).getD (4 * r) 0 = (M[r]'hr).1 ∧
        (diagramAllArcsFlat M).getD (4 * r + 1) 0 = (M[r]'hr).2.1 ∧
        (diagramAllArcsFlat M).getD (4 * r + 2) 0 = (M[r]'hr).2.2.1 ∧
        (diagramAllArcsFlat M).getD (4 * r + 3) 0 = (M[r]'hr).2.2.2.1 := by
    intro M
    induction M with
    | nil =>
        refine ⟨rfl, ?_⟩
        intro r hr
        simp at hr
    | cons hd tl ih =>
        have hcons : diagramAllArcsFlat (hd :: tl) =
            hd.1 :: hd.2.1 :: hd.2.2.1 :: hd.2.2.2.1 :: diagramAllArcsFlat tl := rfl
        refine ⟨?_, ?_⟩
        · rw [hcons]
          simp only [List.length_cons, ih.1]
          omega
        · intro r hr
          rw [hcons]
          cases r with
          | zero =>
              simp
          | succ r' =>
              have hr' : r' < tl.length := by simp at hr; omega
              simp only [List.getElem_cons_succ]
              have h0 : 4 * (r' + 1) = (4 * r') + 1 + 1 + 1 + 1 := by omega
              have h1 : 4 * (r' + 1) + 1 = (4 * r' + 1) + 1 + 1 + 1 + 1 := by omega
              have h2 : 4 * (r' + 1) + 2 = (4 * r' + 2) + 1 + 1 + 1 + 1 := by omega
              have h3 : 4 * (r' + 1) + 3 = (4 * r' + 3) + 1 + 1 + 1 + 1 := by omega
              rw [h3, h2, h1, h0]
              simp only [List.getD_cons_succ]
              exact ih.2 r' hr'

  let D := L.crossings
  let n := D.length
  let arcs := diagramAllArcsFlat D
  have h_arcs_len : arcs.length = 4 * n := (h_arcs_idx D).1
  have h_arcs_get : ∀ (r : ℕ) (hr : r < n),
      arcs.getD (4 * r) 0 = (D[r]'hr).1 ∧
      arcs.getD (4 * r + 1) 0 = (D[r]'hr).2.1 ∧
      arcs.getD (4 * r + 2) 0 = (D[r]'hr).2.2.1 ∧
      arcs.getD (4 * r + 3) 0 = (D[r]'hr).2.2.2.1 := (h_arcs_idx D).2

  have hSingle_unfold := hSingle
  unfold isSingleKnotDiagramBool isWellFormedDiagramBool at hSingle_unfold
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, List.all_eq_true] at hSingle_unfold
  have hn : 1 ≤ n := hSingle_unfold.1.1.1
  have hSortAll : sortNatList arcs =
      (List.range (2 * n)).flatMap (fun k => [k + 1, k + 1]) := hSingle_unfold.1.1.2
  have hAllCr_mem : ∀ c ∈ D,
      c.2.2.1 = c.1 % (2 * n) + 1 ∧
      crossingOverOut c = crossingOverIn c % (2 * n) + 1 := hSingle_unfold.1.2
  have hSortIn : sortNatList (D.flatMap (fun c => [c.1, crossingOverIn c])) =
      (List.range (2 * n)).map (fun k => k + 1) := hSingle_unfold.2

  have h_arc_cnt : ∀ a : ℕ, arcs.count a = if 1 ≤ a ∧ a ≤ 2 * n then 2 else 0 := by
    intro a
    rw [← (h_sort_perm arcs).count_eq a, hSortAll]
    exact h_dup_cnt (2 * n) a
  have h_arc_cnt_le : ∀ a : ℕ, arcs.count a ≤ 2 := by
    intro a
    rw [h_arc_cnt a]
    split_ifs <;> omega
  have h_arc_bounds : ∀ p < 4 * n, 1 ≤ arcs.getD p 0 ∧ arcs.getD p 0 ≤ 2 * n := by
    intro p hp
    have hp_len : p < arcs.length := by rw [h_arcs_len]; exact hp
    have hmem : arcs.getD p 0 ∈ arcs := by
      rw [h_getD_eq arcs p hp_len 0]
      exact List.getElem_mem hp_len
    have hpos : 0 < arcs.count (arcs.getD p 0) := List.count_pos_iff.mpr hmem
    rw [h_arc_cnt (arcs.getD p 0)] at hpos
    split_ifs at hpos with hgood
    · exact hgood
    · omega

  have h_sigmaArc_pair : ∀ p₁ < 4 * n, ∀ p₂ < 4 * n,
      p₁ ≠ p₂ → arcs.getD p₁ 0 = arcs.getD p₂ 0 → sigmaArcFlat D p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hp12 heq
    unfold sigmaArcFlat
    let pred : ℕ → Bool := fun q => (q != p₁) && (arcs.getD q 0 == arcs.getD p₁ 0)
    change (match (List.range (4 * n)).find? pred with | some q => q | none => p₁) = p₂
    have hp₂_mem : p₂ ∈ List.range (4 * n) := List.mem_range.mpr hp₂
    have hp₂_pred : pred p₂ = true := by
      dsimp [pred]
      rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact ⟨Ne.symm hp12, heq.symm⟩
    cases hfind : (List.range (4 * n)).find? pred with
    | none =>
        exfalso
        exact List.find?_eq_none.mp hfind p₂ hp₂_mem hp₂_pred
    | some q =>
        have hq_mem : q ∈ List.range (4 * n) := List.mem_of_find?_eq_some hfind
        have hq_lt : q < 4 * n := List.mem_range.mp hq_mem
        have hq_pred : pred q = true := List.find?_some hfind
        dsimp [pred] at hq_pred
        rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hq_pred
        rcases hq_pred with ⟨hq_ne_p1, hq_arc⟩
        by_contra hq_ne_p2
        have h3 : 3 ≤ arcs.count (arcs.getD p₁ 0) :=
          h_count_three_dist arcs (arcs.getD p₁ 0) p₁ p₂ q
            (by rw [h_arcs_len]; exact hp₁)
            (by rw [h_arcs_len]; exact hp₂)
            (by rw [h_arcs_len]; exact hq_lt)
            hp12 hq_ne_p1 hq_ne_p2 rfl heq.symm hq_arc
        have hle2 := h_arc_cnt_le (arcs.getD p₁ 0)
        omega

  let cb : ℕ → Bool := fun p => L.cornerColor.getD p false
  let o₁ : ℕ → Bool := fun p => κ.getD p false == cb p
  let η : ℕ → Bool := fun p => o₁ p == refPortIn D p

  rcases hL with ⟨hL_wf_or, _hlen_cc, _hlen_frc, hLenPSC, _hlen_fsc,
    hCB1, hCB2, _hpsc_arc, _hpsc_opp, hUB_PSC, _hub_fsc, _hsurj_sc⟩
  have hRefArc : ∀ p < 4 * n, refPortIn D (sigmaArcFlat D p) = !refPortIn D p := by
    rcases hL_wf_or with ⟨hn0, _⟩ | ⟨_, href⟩
    · exfalso; change n = 0 at hn0; omega
    · exact href

  have hCB_prev : ∀ p < 4 * n, cb (4 * (p / 4) + (p % 4 + 3) % 4) = !cb p := by
    intro p hp
    have hr : p / 4 < n := by omega
    have hj' : (p % 4 + 3) % 4 < 4 := by omega
    have hstep : cb (4 * (p / 4) + ((p % 4 + 3) % 4 + 1) % 4) =
        !cb (4 * (p / 4) + (p % 4 + 3) % 4) := hCB1 (p / 4) hr ((p % 4 + 3) % 4) hj'
    have hp_eq : 4 * (p / 4) + ((p % 4 + 3) % 4 + 1) % 4 = p := by omega
    rw [hp_eq] at hstep
    rw [hstep, Bool.not_not]

  have hCB_arc : ∀ p < 4 * n, cb (sigmaArcFlat D p) = !cb p := by
    intro p hp
    have hr : p / 4 < n := by omega
    have hj : p % 4 < 4 := by omega
    have hp_split : 4 * (p / 4) + p % 4 = p := by omega
    have h2 : cb (sigmaArcFlat D (4 * (p / 4) + p % 4)) =
        cb (4 * (p / 4) + (p % 4 + 3) % 4) := hCB2 (p / 4) hr (p % 4) hj
    rw [hp_split] at h2
    rw [h2, hCB_prev p hp]

  have hCB_opp : ∀ r < n, cb (4 * r + 2) = cb (4 * r) ∧ cb (4 * r + 3) = cb (4 * r + 1) := by
    intro r hr
    have h0 : cb (4 * r + 1) = !cb (4 * r) := hCB1 r hr 0 (by omega)
    have h1 : cb (4 * r + 2) = !cb (4 * r + 1) := hCB1 r hr 1 (by omega)
    have h2 : cb (4 * r + 3) = !cb (4 * r + 2) := hCB1 r hr 2 (by omega)
    refine ⟨?_, ?_⟩
    · rw [h1, h0, Bool.not_not]
    · rw [h2, h1, Bool.not_not]

  have hValid_unfold := hValid
  unfold isValidLeeGen at hValid_unfold
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hValid_unfold
  have hv_len : v.length = n := hValid_unfold.1.1
  have hκ_arc : ∀ p < 4 * n, κ.getD (sigmaArcFlat D p) false = κ.getD p false :=
    fun p hp => (hValid_unfold.2 p hp).1
  have hκ_res : ∀ p < 4 * n, κ.getD (sigmaResFlat v p) false = κ.getD p false :=
    fun p hp => (hValid_unfold.2 p hp).2

  have hAlt_unfold := hAlt
  unfold isAlternatingColoring at hAlt_unfold
  simp only [List.all_eq_true, List.mem_range] at hAlt_unfold
  have hκ_alt02 : ∀ r < n, κ.getD (4 * r + 2) false = !κ.getD (4 * r) false := by
    intro r hr
    have h := hAlt_unfold r hr
    revert h
    generalize κ.getD (4 * r) false = x
    generalize κ.getD (4 * r + 2) false = y
    cases x <;> cases y <;> decide

  have h_sigmaRes : ∀ r : ℕ,
      sigmaResFlat v (4 * r) = (if v.getD r false then 4 * r + 3 else 4 * r + 1) ∧
      sigmaResFlat v (4 * r + 1) = (if v.getD r false then 4 * r + 2 else 4 * r) ∧
      sigmaResFlat v (4 * r + 2) = (if v.getD r false then 4 * r + 1 else 4 * r + 3) := by
    intro r
    have hd0 : (4 * r) / 4 = r := by omega
    have hm0 : (4 * r) % 4 = 0 := by omega
    have hd1 : (4 * r + 1) / 4 = r := by omega
    have hm1 : (4 * r + 1) % 4 = 1 := by omega
    have hd2 : (4 * r + 2) / 4 = r := by omega
    have hm2 : (4 * r + 2) % 4 = 2 := by omega
    refine ⟨?_, ?_, ?_⟩
    · unfold sigmaResFlat; dsimp only; rw [hd0, hm0]; cases v.getD r false <;> rfl
    · unfold sigmaResFlat; dsimp only; rw [hd1, hm1]; cases v.getD r false <;> rfl
    · unfold sigmaResFlat; dsimp only; rw [hd2, hm2]; cases v.getD r false <;> rfl

  have hκ_alt13 : ∀ r < n, κ.getD (4 * r + 3) false = !κ.getD (4 * r + 1) false := by
    intro r hr
    have hs0 := (h_sigmaRes r).1
    have hs1 := (h_sigmaRes r).2.1
    have hs2 := (h_sigmaRes r).2.2
    have h02 := hκ_alt02 r hr
    cases hvr : v.getD r false with
    | false =>
        rw [hvr] at hs0 hs2
        simp only [Bool.false_eq_true, ↓reduceIte] at hs0 hs2
        have hr0 : κ.getD (4 * r + 1) false = κ.getD (4 * r) false := by
          rw [← hs0]; exact hκ_res (4 * r) (by omega)
        have hr2 : κ.getD (4 * r + 3) false = κ.getD (4 * r + 2) false := by
          rw [← hs2]; exact hκ_res (4 * r + 2) (by omega)
        rw [hr2, h02, hr0]
    | true =>
        rw [hvr] at hs0 hs1
        simp only [↓reduceIte] at hs0 hs1
        have hr0 : κ.getD (4 * r + 3) false = κ.getD (4 * r) false := by
          rw [← hs0]; exact hκ_res (4 * r) (by omega)
        have hr1 : κ.getD (4 * r + 2) false = κ.getD (4 * r + 1) false := by
          rw [← hs1]; exact hκ_res (4 * r + 1) (by omega)
        rw [hr1] at h02
        rw [hr0, h02, Bool.not_not]

  have hη_arc : ∀ p < 4 * n, η (sigmaArcFlat D p) = η p := by
    intro p hp
    dsimp only [η, o₁]
    rw [hκ_arc p hp, hCB_arc p hp, hRefArc p hp]
    exact h_beq_not_not (κ.getD p false) (cb p) (refPortIn D p)

  have hη_same_arc : ∀ p₁ < 4 * n, ∀ p₂ < 4 * n,
      arcs.getD p₁ 0 = arcs.getD p₂ 0 → η p₁ = η p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_cases hp12 : p₁ = p₂
    · subst hp12; rfl
    · rw [← h_sigmaArc_pair p₁ hp₁ p₂ hp₂ hp12 heq]
      exact (hη_arc p₁ hp₁).symm

  have h_refPortIn : ∀ (r : ℕ) (hr : r < n),
      refPortIn D (4 * r) = true ∧
      refPortIn D (4 * r + 1) = !crossingIsPos (D[r]'hr) ∧
      refPortIn D (4 * r + 2) = false ∧
      refPortIn D (4 * r + 3) = crossingIsPos (D[r]'hr) := by
    intro r hr
    have hd0 : (4 * r) / 4 = r := by omega
    have hm0 : (4 * r) % 4 = 0 := by omega
    have hd1 : (4 * r + 1) / 4 = r := by omega
    have hm1 : (4 * r + 1) % 4 = 1 := by omega
    have hd2 : (4 * r + 2) / 4 = r := by omega
    have hm2 : (4 * r + 2) % 4 = 2 := by omega
    have hd3 : (4 * r + 3) / 4 = r := by omega
    have hm3 : (4 * r + 3) % 4 = 3 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold refPortIn; dsimp only; rw [hd0, hm0]; rfl
    · unfold refPortIn; dsimp only; rw [hd1, hm1]
      split_ifs with h
      · rfl
      · exact False.elim (h hr)
    · unfold refPortIn; dsimp only; rw [hd2, hm2]; rfl
    · unfold refPortIn; dsimp only; rw [hd3, hm3]
      split_ifs with h
      · rfl
      · exact False.elim (h hr)

  have hη_opp : ∀ r < n, η (4 * r + 2) = η (4 * r) ∧ η (4 * r + 3) = η (4 * r + 1) := by
    intro r hr
    have href := h_refPortIn r hr
    have hcb := hCB_opp r hr
    refine ⟨?_, ?_⟩
    · dsimp only [η, o₁]
      rw [hκ_alt02 r hr, hcb.1, href.2.2.1, href.1]
      exact h_opp02 (κ.getD (4 * r) false) (cb (4 * r))
    · dsimp only [η, o₁]
      rw [hκ_alt13 r hr, hcb.2, href.2.2.2, href.2.1]
      exact h_opp13 (κ.getD (4 * r + 1) false) (cb (4 * r + 1)) (crossingIsPos (D[r]'hr))

  have h_arc_step : ∀ a : ℕ, 1 ≤ a ∧ a ≤ 2 * n →
      ∃ p < 4 * n, ∃ q < 4 * n,
        arcs.getD p 0 = a ∧ arcs.getD q 0 = (a % (2 * n)) + 1 ∧ η p = η q := by
    intro a ha
    have ha_map : a ∈ (List.range (2 * n)).map (fun k => k + 1) := by
      rw [List.mem_map]
      refine ⟨a - 1, List.mem_range.mpr (by omega), by omega⟩
    rw [← hSortIn] at ha_map
    have ha_flat : a ∈ D.flatMap (fun c => [c.1, crossingOverIn c]) :=
      (h_sort_perm _).mem_iff.mp ha_map
    rw [List.mem_flatMap] at ha_flat
    rcases ha_flat with ⟨c, hc_mem, ha_pair⟩
    have hc_prog := hAllCr_mem c hc_mem
    rw [List.mem_iff_getElem] at hc_mem
    rcases hc_mem with ⟨r, hr, rfl⟩
    have hget := h_arcs_get r hr
    have hopp := hη_opp r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_pair
    rcases ha_pair with ha_u | ha_o
    · refine ⟨4 * r, by omega, 4 * r + 2, by omega, ?_, ?_, hopp.1.symm⟩
      · rw [hget.1, ha_u]
      · rw [hget.2.2.1, hc_prog.1, ha_u]
    · unfold crossingOverIn at ha_o
      have hout := hc_prog.2
      unfold crossingOverOut crossingOverIn at hout
      cases hpos : crossingIsPos (D[r]'hr) with
      | true =>
          rw [hpos] at ha_o hout
          simp only [↓reduceIte] at ha_o hout
          refine ⟨4 * r + 3, by omega, 4 * r + 1, by omega, ?_, ?_, hopp.2⟩
          · rw [hget.2.2.2, ha_o]
          · rw [hget.2.1, hout, ← ha_o]
      | false =>
          rw [hpos] at ha_o hout
          simp only [Bool.false_eq_true, ↓reduceIte] at ha_o hout
          refine ⟨4 * r + 1, by omega, 4 * r + 3, by omega, ?_, ?_, hopp.2.symm⟩
          · rw [hget.2.1, ha_o]
          · rw [hget.2.2.2, hout, ← ha_o]

  have h_exists_b₀ : ∃ b₀ : Bool, ∀ p < 4 * n, η p = b₀ := by
    obtain ⟨p_one, hp_one_lt, _, _, hp_one_arc, _, _⟩ :=
      h_arc_step 1 ⟨by omega, by omega⟩
    refine ⟨η p_one, ?_⟩
    have h_ind : ∀ m < 2 * n, ∀ p < 4 * n, arcs.getD p 0 = m + 1 → η p = η p_one := by
      intro m
      induction m with
      | zero =>
          intro _ p hp harc
          exact hη_same_arc p hp p_one hp_one_lt (by rw [harc, hp_one_arc])
      | succ m ih =>
          intro hm1 p hp harc
          obtain ⟨p', hp'_lt, q', hq'_lt, hp'_arc, hq'_arc, hη_pq⟩ :=
            h_arc_step (m + 1) ⟨by omega, by omega⟩
          have hmod : (m + 1) % (2 * n) = m + 1 := Nat.mod_eq_of_lt hm1
          rw [hmod] at hq'_arc
          have hη_p' : η p' = η p_one := ih (by omega) p' hp'_lt hp'_arc
          have hη_q' : η q' = η p_one := by rw [← hη_pq, hη_p']
          rw [← hη_q']
          exact hη_same_arc p hp q' hq'_lt (by rw [harc, hq'_arc])
    intro p hp
    have hb := h_arc_bounds p hp
    exact h_ind (arcs.getD p 0 - 1) (by omega) p hp (by omega)

  rcases h_exists_b₀ with ⟨b₀, hη_const⟩
  let o := permissibleOri L b₀ []

  have h_psc_zero : ∀ p < 4 * n, L.portSurfComp.getD p 0 = 0 := by
    intro p hp
    have hp_len : p < L.portSurfComp.length := by rw [hLenPSC]; exact hp
    have hmem : L.portSurfComp.getD p 0 ∈ L.portSurfComp := by
      rw [h_getD_eq L.portSurfComp p hp_len 0]
      exact List.getElem_mem hp_len
    have hle : L.portSurfComp.getD p 0 ≤ L.numSecondComps := hUB_PSC _ hmem
    omega

  have ho1_get : ∀ p < 4 * n, o.1.getD p false = o₁ p := by
    intro p hp
    have h_o1_raw : o.1.getD p false = (refPortIn D p == b₀) := by
      change ((List.range (4 * n)).map (fun q =>
        refPortIn D q == [b₀].getD (L.portSurfComp.getD q 0) false)).getD p false =
        (refPortIn D p == b₀)
      rw [h_map_range_getD (4 * n) _ p false hp, h_psc_zero p hp]
      rfl
    rw [h_o1_raw]
    exact h_beq_symm (o₁ p) (refPortIn D p) b₀ (hη_const p hp)

  have h_portRightCol : ∀ p < 4 * n, portRightCol L o p = κ.getD p false := by
    intro p hp
    unfold portRightCol
    change (if o.1.getD p false then cb p else cb (4 * (p / 4) + (p % 4 + 3) % 4)) = κ.getD p false
    rw [ho1_get p hp, hCB_prev p hp]
    exact h_ite_beq (κ.getD p false) (cb p)

  have hv_ori : v = oriRes L o := by
    have hori_len : (oriRes L o).length = n := by
      unfold oriRes
      simp [D, n]
    apply List.ext_getElem (by rw [hv_len, hori_len])
    intro r hr₁ hr₂
    have hr : r < n := by rw [← hv_len]; exact hr₁
    rw [← h_getD_eq v r hr₁ false]
    have hrhs : (oriRes L o)[r]'hr₂ = !(κ.getD (4 * r) false == κ.getD (4 * r + 1) false) := by
      rw [← h_getD_eq (oriRes L o) r hr₂ false]
      change ((List.range n).map (fun q =>
        o.1.getD (4 * q) false == o.1.getD (4 * q + 1) false)).getD r false = _
      rw [h_map_range_getD n _ r false hr]
      rw [ho1_get (4 * r) (by omega), ho1_get (4 * r + 1) (by omega)]
      dsimp only [o₁]
      have hcb01 : cb (4 * r + 1) = !cb (4 * r) := hCB1 r hr 0 (by omega)
      rw [hcb01]
      exact h_ori_xor (κ.getD (4 * r) false) (κ.getD (4 * r + 1) false) (cb (4 * r))
    rw [hrhs]
    have hs0 := (h_sigmaRes r).1
    have hs1 := (h_sigmaRes r).2.1
    cases hvr : v.getD r false with
    | false =>
        rw [hvr] at hs0
        simp only [Bool.false_eq_true, ↓reduceIte] at hs0
        have hk01 : κ.getD (4 * r + 1) false = κ.getD (4 * r) false := by
          rw [← hs0]; exact hκ_res (4 * r) (by omega)
        rw [hk01]
        cases κ.getD (4 * r) false <;> rfl
    | true =>
        rw [hvr] at hs1
        simp only [↓reduceIte] at hs1
        have hk12 : κ.getD (4 * r + 2) false = κ.getD (4 * r + 1) false := by
          rw [← hs1]; exact hκ_res (4 * r + 1) (by omega)
        have h02 := hκ_alt02 r hr
        rw [hk12] at h02
        rw [h02]
        cases κ.getD (4 * r) false <;> rfl

  have h_psi_eq : psiBasis L v κ = canonicalCocycle L o := by
    funext g
    unfold psiBasis canonicalCocycle
    rw [hv_ori, hf]
    cases hcond : ((allValidLinkLeeGens L).contains g && (g.1 == oriRes L o)) with
    | false => simp
    | true =>
        simp only [↓reduceIte, List.range_zero, List.map_nil, List.prod_nil, mul_one]
        rw [Bool.and_eq_true, beq_iff_eq] at hcond
        rw [← hcond.2]
        congr 1
        apply List.map_congr_left
        intro p hp_mem
        unfold circleRepsFlat at hp_mem
        rw [List.mem_filter, List.mem_range] at hp_mem
        have hp_lt : p < 4 * n := hp_mem.1
        rw [h_portRightCol p hp_lt]

  cases b₀ with
  | true => exact Or.inl h_psi_eq
  | false => exact Or.inr h_psi_eq


theorem checkerboard_lee_canonical_basis (L : CheckerboardLink)
    (hL : IsValidCheckerboardLink L) :
    (L.numFree = 0 → isSingleKnotDiagramBool L.crossings = true → L.numSecondComps = 0 →
      ∀ z : LinkLeeGen → ℚ, IsLinkLeeChain L 0 z → linkLeeDiff L z = 0 →
        ∃ (c₁ c₂ : ℚ) (b : LinkLeeGen → ℚ),
          IsLinkLeeChain L (-1) b ∧
          z = c₁ • canonicalCocycle L (permissibleOri L true []) +
              c₂ • canonicalCocycle L (permissibleOri L false []) +
              linkLeeDiff L b) ∧
    (∀ (oris : List (List Bool × List Bool))
        (coeffs : (List Bool × List Bool) → ℚ)
        (b : LinkLeeGen → ℚ),
      oris.Nodup →
      (∀ o ∈ oris, IsValidLinkOri L o) →
      IsLinkLeeChain L (-1) b →
      (oris.map (fun o => coeffs o • canonicalCocycle L o)).sum = linkLeeDiff L b →
      ∀ o ∈ oris, coeffs o = 0) :=
by
  have h_rat_list_sum_mul : ∀ {α : Type} (c : ℚ) (xs : List α) (f : α → ℚ),
      (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
    intro α c xs f
    induction xs with
    | nil => simp
    | cons hd tl ih => simp [mul_add, ih]

  have h_inner_comm : ∀ u w : LinkLeeGen → ℚ, innerLinkLee L u w = innerLinkLee L w u := by
    intro u w
    unfold innerLinkLee
    congr 1
    apply List.map_congr_left
    intro g _
    exact mul_comm (u g) (w g)

  have h_inner_zero_right : ∀ u : LinkLeeGen → ℚ, innerLinkLee L u 0 = 0 := by
    intro u
    unfold innerLinkLee
    simp only [Pi.zero_apply, mul_zero]
    induction (allValidLinkLeeGens L) with
    | nil => rfl
    | cons _ _ _ => simp

  have h_inner_add_right : ∀ u w₁ w₂ : LinkLeeGen → ℚ,
      innerLinkLee L u (w₁ + w₂) = innerLinkLee L u w₁ + innerLinkLee L u w₂ := by
    intro u w₁ w₂
    unfold innerLinkLee
    simp only [Pi.add_apply, mul_add, List.sum_map_add]

  have h_inner_smul_right : ∀ (u : LinkLeeGen → ℚ) (c : ℚ) (w : LinkLeeGen → ℚ),
      innerLinkLee L u (c • w) = c * innerLinkLee L u w := by
    intro u c w
    unfold innerLinkLee
    have h_fn : (fun g => u g * (c • w) g) = (fun g => c * (u g * w g)) := by
      funext g
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h_fn]
    exact h_rat_list_sum_mul c (allValidLinkLeeGens L) (fun g => u g * w g)

  have h_inner_list_sum_right : ∀ {α : Type} (u : LinkLeeGen → ℚ) (xs : List α)
      (f : α → LinkLeeGen → ℚ),
      innerLinkLee L u (xs.map f).sum = (xs.map (fun x => innerLinkLee L u (f x))).sum := by
    intro α u xs f
    induction xs with
    | nil => exact h_inner_zero_right u
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [h_inner_add_right, ih]

  have h_inner_list_sum_left : ∀ {α : Type} (xs : List α) (f : α → LinkLeeGen → ℚ)
      (w : LinkLeeGen → ℚ),
      innerLinkLee L (xs.map f).sum w = (xs.map (fun x => innerLinkLee L (f x) w)).sum := by
    intro α xs f w
    rw [h_inner_comm, h_inner_list_sum_right]
    congr 1
    apply List.map_congr_left
    intro x _
    exact h_inner_comm w (f x)

  have h_list_sum_eq_single : ∀ {α : Type} (xs : List α) (x₀ : α) (f : α → ℚ),
      xs.Nodup → x₀ ∈ xs → (∀ x ∈ xs, x ≠ x₀ → f x = 0) →
      (xs.map f).sum = f x₀ := by
    intro α xs x₀ f hnodup hx₀ hzero
    induction xs with
    | nil => cases hx₀
    | cons hd tl ih =>
        rw [List.nodup_cons] at hnodup
        rcases hnodup with ⟨hhd_not_mem, htl_nodup⟩
        simp only [List.map_cons, List.sum_cons]
        by_cases h_eq : x₀ = hd
        · subst h_eq
          have h_tl_zero : (tl.map f).sum = 0 := by
            have h_all_tl : ∀ x ∈ tl, f x = 0 := by
              intro x hx
              apply hzero x (by simp [hx])
              intro h_eq'
              subst h_eq'
              exact hhd_not_mem hx
            clear ih hx₀ hhd_not_mem htl_nodup hzero
            induction tl with
            | nil => rfl
            | cons y ys ihy =>
                simp only [List.map_cons, List.sum_cons, h_all_tl y (by simp), zero_add]
                exact ihy (fun x hx => h_all_tl x (by simp [hx]))
          rw [h_tl_zero, add_zero]
        · have hx₀_tl : x₀ ∈ tl := by
            rcases List.mem_cons.mp hx₀ with rfl | hmem
            · exact False.elim (h_eq rfl)
            · exact hmem
          have h_hd_ne : hd ≠ x₀ := Ne.symm h_eq
          rw [hzero hd (by simp) h_hd_ne, zero_add]
          exact ih htl_nodup hx₀_tl (fun x hx hne => hzero x (by simp [hx]) hne)

  have h_sq_sum_zero : ∀ (gs : List LinkLeeGen) (u : LinkLeeGen → ℚ),
      (gs.map (fun g => u g * u g)).sum = 0 → ∀ g ∈ gs, u g = 0 := by
    intro gs u
    induction gs with
    | nil =>
        intro _ g hg
        cases hg
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, List.mem_cons]
        intro hsum g hg
        have h_hd_nonneg : 0 ≤ u hd * u hd := mul_self_nonneg (u hd)
        have h_tl_nonneg : 0 ≤ (tl.map (fun x => u x * u x)).sum := by
          clear hsum hg ih
          induction tl with
          | nil => simp
          | cons x xs ih2 =>
              simp only [List.map_cons, List.sum_cons]
              exact add_nonneg (mul_self_nonneg (u x)) ih2
        have h_hd_sq : u hd * u hd = 0 := by linarith
        have h_tl_sum : (tl.map (fun x => u x * u x)).sum = 0 := by linarith
        rcases hg with rfl | hmem
        · exact mul_self_eq_zero.mp h_hd_sq
        · exact ih h_tl_sum g hmem

  have h_eq_zero_of_inner_self : ∀ u : LinkLeeGen → ℚ,
      (∀ g : LinkLeeGen, (allValidLinkLeeGens L).contains g = false → u g = 0) →
      innerLinkLee L u u = 0 → u = 0 := by
    intro u hsupp hself
    funext g
    simp only [Pi.zero_apply]
    cases hcont : (allValidLinkLeeGens L).contains g with
    | false => exact hsupp g hcont
    | true =>
        exact h_sq_sum_zero (allValidLinkLeeGens L) u hself g (List.contains_iff_mem.mp hcont)

  have h_diff_zero : linkLeeDiff L 0 = 0 := by
    funext g'
    simp only [linkLeeDiff, Pi.zero_apply, zero_mul]
    split_ifs with h
    · induction (allValidLinkLeeGens L) with
      | nil => rfl
      | cons _ _ _ => simp
    · rfl

  have h_diff_add : ∀ u v : LinkLeeGen → ℚ,
      linkLeeDiff L (u + v) = linkLeeDiff L u + linkLeeDiff L v := by
    intro u v
    funext g'
    simp only [linkLeeDiff, Pi.add_apply]
    split_ifs with h
    · simp only [add_mul, List.sum_map_add]
    · simp

  have h_diff_smul : ∀ (c : ℚ) (u : LinkLeeGen → ℚ),
      linkLeeDiff L (c • u) = c • linkLeeDiff L u := by
    intro c u
    funext g'
    simp only [linkLeeDiff, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · simp only [mul_assoc]
      exact h_rat_list_sum_mul c (allValidLinkLeeGens L)
        (fun g => u g * (linkLeeDiffCoeffInt L g g' : ℚ))
    · simp

  have h_diff_list_sum : ∀ {α : Type} (xs : List α) (f : α → LinkLeeGen → ℚ),
      linkLeeDiff L (xs.map f).sum = (xs.map (fun x => linkLeeDiff L (f x))).sum := by
    intro α xs f
    induction xs with
    | nil => exact h_diff_zero
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [h_diff_add, ih]

  have h_chain_zero : ∀ i : ℤ, IsLinkLeeChain L i 0 := by
    intro i g hg
    exact False.elim (hg rfl)

  have h_chain_add : ∀ (i : ℤ) (u v : LinkLeeGen → ℚ),
      IsLinkLeeChain L i u → IsLinkLeeChain L i v → IsLinkLeeChain L i (u + v) := by
    intro i u v hu hv g hne
    by_cases hug : u g = 0
    · simp only [Pi.add_apply, hug, zero_add] at hne
      exact hv g hne
    · exact hu g hug

  constructor
  · 
    intro hf hSingle hns z hz_ch hz_ker
    set D := L.crossings
    have hn : 1 ≤ D.length := by
      unfold isSingleKnotDiagramBool isWellFormedDiagramBool at hSingle
      simp only [Bool.and_eq_true, Nat.ble_eq] at hSingle
      exact hSingle.1.1.1
    obtain ⟨⟨_, h_lee_mem⟩, h_psi_ch, h_psi_orth, h_hadamard, h_psi_diff⟩ :=
      psi_basis_hadamard_and_diff L hL hf hn
    let kappas : List (List Bool) := ((allValidLeeGens D).map Prod.snd).dedup
    let zPart : List Bool → LinkLeeGen → ℚ := fun κ =>
      (((allBoolLists D.length).filter (fun v =>
        isValidLeeGen D (v, κ) && (leeHomGrading D v == 0))).map (fun v =>
          hadamardCoeff L z v κ • psiBasis L v κ)).sum
    have hz_sum : z = (kappas.map zPart).sum := h_hadamard 0 z hz_ch
    have h_kappas_nodup : kappas.Nodup := List.nodup_dedup _

    
    let InPsiSpan : List Bool → (LinkLeeGen → ℚ) → Prop := fun κ u =>
      (∀ g : LinkLeeGen, (allValidLinkLeeGens L).contains g = false → u g = 0) ∧
      (∀ (v' κ' : List Bool), isValidLeeGen D (v', κ') = true → κ ≠ κ' →
        innerLinkLee L u (psiBasis L v' κ') = 0) ∧
      (∀ w : LinkLeeGen → ℚ,
        (∀ v' : List Bool, isValidLeeGen D (v', κ) = true →
          innerLinkLee L w (psiBasis L v' κ) = 0) →
        innerLinkLee L w u = 0)

    have h_span_zero : ∀ κ : List Bool, InPsiSpan κ 0 := by
      intro κ
      refine ⟨fun _ _ => rfl, ?_, ?_⟩
      · intro v' κ' _ _
        rw [h_inner_comm, h_inner_zero_right]
      · intro w _
        exact h_inner_zero_right w

    have h_span_add : ∀ (κ : List Bool) (u₁ u₂ : LinkLeeGen → ℚ),
        InPsiSpan κ u₁ → InPsiSpan κ u₂ → InPsiSpan κ (u₁ + u₂) := by
      intro κ u₁ u₂ hu₁ hu₂
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        simp only [Pi.add_apply, hu₁.1 g hg, hu₂.1 g hg, add_zero]
      · intro v' κ' hv' hne
        rw [h_inner_comm, h_inner_add_right, h_inner_comm _ u₁, h_inner_comm _ u₂,
          hu₁.2.1 v' κ' hv' hne, hu₂.2.1 v' κ' hv' hne, add_zero]
      · intro w hw
        rw [h_inner_add_right, hu₁.2.2 w hw, hu₂.2.2 w hw, add_zero]

    have h_span_smul : ∀ (κ : List Bool) (c : ℚ) (u : LinkLeeGen → ℚ),
        InPsiSpan κ u → InPsiSpan κ (c • u) := by
      intro κ c u hu
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        simp only [Pi.smul_apply, hu.1 g hg, smul_zero]
      · intro v' κ' hv' hne
        rw [h_inner_comm, h_inner_smul_right, h_inner_comm _ u, hu.2.1 v' κ' hv' hne, mul_zero]
      · intro w hw
        rw [h_inner_smul_right, hu.2.2 w hw, mul_zero]

    have h_span_list_sum : ∀ {α : Type} (κ : List Bool) (xs : List α)
        (f : α → LinkLeeGen → ℚ),
        (∀ x ∈ xs, InPsiSpan κ (f x)) → InPsiSpan κ (xs.map f).sum := by
      intro α κ xs f hxs
      induction xs with
      | nil => exact h_span_zero κ
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact h_span_add κ _ _ (hxs hd (by simp))
            (ih (fun x hx => hxs x (by simp [hx])))

    have h_span_psi : ∀ (κ v' : List Bool),
        isValidLeeGen D (v', κ) = true → InPsiSpan κ (psiBasis L v' κ) := by
      intro κ v' hv'
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        unfold psiBasis
        rw [hg]
        rfl
      · intro v₂ κ₂ hv₂ hne
        rw [h_psi_orth v' κ v₂ κ₂ hv' hv₂]
        simp [hne]
      · intro w hw
        exact hw v' hv'

    have h_diff_zPart_span : ∀ κ : List Bool, InPsiSpan κ (linkLeeDiff L (zPart κ)) := by
      intro κ
      dsimp only [zPart]
      rw [h_diff_list_sum]
      apply h_span_list_sum
      intro v hv_mem
      have hv_val : isValidLeeGen D (v, κ) = true := by
        have h_flt := (List.mem_filter.mp hv_mem).2
        simp only [Bool.and_eq_true] at h_flt
        exact h_flt.1
      rw [h_diff_smul, (h_psi_diff v κ hv_val).1]
      apply h_span_smul
      apply h_span_list_sum
      intro r hr_mem
      have hr : r < D.length := List.mem_range.mp hr_mem
      by_cases hvr : v.getD r false = true
      · have h_mu : muEdgeCoeff D v κ r = 0 := by
          unfold muEdgeCoeff
          rw [ite_cond_eq_true _ _ (eq_true hr), hvr]
          rfl
        rw [h_mu, zero_smul]
        exact h_span_zero κ
      · have hvr_f : v.getD r false = false := Bool.eq_false_iff.mpr hvr
        by_cases hκr : κ.getD (4 * r) false = κ.getD (4 * r + 2) false
        · have hv_set : isValidLeeGen D (v.set r true, κ) = true :=
            ((h_psi_diff v κ hv_val).2 r hr hvr_f hκr).1
          exact h_span_smul κ (muEdgeCoeff D v κ r) _ (h_span_psi κ (v.set r true) hv_set)
        · have h_mu : muEdgeCoeff D v κ r = 0 := by
            have h_bne : (κ.getD (4 * r) false != κ.getD (4 * r + 2) false) = true :=
              bne_iff_ne.mpr hκr
            unfold muEdgeCoeff
            rw [ite_cond_eq_true _ _ (eq_true hr), h_bne, Bool.or_true]
            rfl
          rw [h_mu, zero_smul]
          exact h_span_zero κ

    have h_sum_diff_zero : (kappas.map (fun κ => linkLeeDiff L (zPart κ))).sum = 0 := by
      rw [← h_diff_list_sum, ← hz_sum, hz_ker]

    have h_zPart_ker : ∀ κ₀ ∈ kappas, linkLeeDiff L (zPart κ₀) = 0 := by
      intro κ₀ hκ₀
      apply h_eq_zero_of_inner_self _ (h_diff_zPart_span κ₀).1
      apply (h_diff_zPart_span κ₀).2.2 (linkLeeDiff L (zPart κ₀))
      intro v' hv'
      have h_ip_sum :
          innerLinkLee L (kappas.map (fun κ => linkLeeDiff L (zPart κ))).sum
            (psiBasis L v' κ₀) = 0 := by
        rw [h_sum_diff_zero, h_inner_comm, h_inner_zero_right]
      rw [h_inner_list_sum_left] at h_ip_sum
      have h_single := h_list_sum_eq_single kappas κ₀
        (fun κ => innerLinkLee L (linkLeeDiff L (zPart κ)) (psiBasis L v' κ₀))
        h_kappas_nodup hκ₀
        (fun κ _ hne => (h_diff_zPart_span κ).2.1 v' κ₀ hv' hne)
      rw [h_single] at h_ip_sum
      exact h_ip_sum

    have h_kappa_len : ∀ κ ∈ kappas, κ.length = 4 * D.length := by
      intro κ hκ
      have hκ_map : κ ∈ (allValidLeeGens D).map Prod.snd := List.mem_dedup.mp hκ
      rcases List.mem_map.mp hκ_map with ⟨g, hg_mem, rfl⟩
      have hg_val : isValidLeeGen D g = true := (h_lee_mem g).mp hg_mem
      unfold isValidLeeGen at hg_val
      simp only [Bool.and_eq_true, beq_iff_eq] at hg_val
      exact hg_val.1.2

    let s_pos := canonicalCocycle L (permissibleOri L true [])
    let s_neg := canonicalCocycle L (permissibleOri L false [])

    have h_each_kappa : ∀ κ ∈ kappas,
        ∃ (c₁ c₂ : ℚ) (bκ : LinkLeeGen → ℚ),
          IsLinkLeeChain L (-1) bκ ∧
          zPart κ = c₁ • s_pos + c₂ • s_neg + linkLeeDiff L bκ := by
      intro κ hκ
      cases h_alt : isAlternatingColoring D κ with
      | false =>
          have h_orth_κ : ∀ v₁ v₂ : List Bool,
              isValidLeeGen D (v₁, κ) = true →
              isValidLeeGen D (v₂, κ) = true →
              innerLinkLee L (psiBasis L v₁ κ) (psiBasis L v₂ κ) =
                if v₁ = v₂ then (2 : ℚ) ^ (circleRepsFlat D v₁).length else 0 := by
            intro v₁ v₂ hv₁ hv₂
            rw [h_psi_orth v₁ κ v₂ κ hv₁ hv₂]
            simp only [and_true]
            rfl
          obtain ⟨bκ, hbκ_ch, hbκ_eq⟩ :=
            non_alternating_coloring_coboundary L κ hL hf hn
              (h_kappa_len κ hκ) h_alt
              (fun v hv => h_psi_ch v κ hv)
              h_orth_κ
              (fun v hv => (h_psi_diff v κ hv).1)
              (fun v r hv hr hvr hκr => (h_psi_diff v κ hv).2 r hr hvr hκr)
              (fun v => hadamardCoeff L z v κ)
              (h_zPart_ker κ hκ)
          refine ⟨0, 0, bκ, hbκ_ch, ?_⟩
          simp only [zero_smul, add_zero, zero_add]
          exact hbκ_eq
      | true =>
          let vs := (allBoolLists D.length).filter (fun v =>
            isValidLeeGen D (v, κ) && (leeHomGrading D v == 0))
          have h_vs_span : ∀ ws : List (List Bool),
              (∀ v ∈ ws, isValidLeeGen D (v, κ) = true) →
              ∃ c₁ c₂ : ℚ,
                (ws.map (fun v => hadamardCoeff L z v κ • psiBasis L v κ)).sum =
                  c₁ • s_pos + c₂ • s_neg := by
            intro ws hws
            induction ws with
            | nil =>
                refine ⟨0, 0, ?_⟩
                simp
            | cons v tl ih =>
                obtain ⟨c₁', c₂', ih_eq⟩ := ih (fun u hu => hws u (by simp [hu]))
                have hv_val : isValidLeeGen D (v, κ) = true := hws v (by simp)
                rcases single_knot_alternating_bijection L hL hf hSingle hns v κ hv_val h_alt with
                  h_pos | h_neg
                · refine ⟨hadamardCoeff L z v κ + c₁', c₂', ?_⟩
                  simp only [List.map_cons, List.sum_cons, h_pos, ih_eq]
                  rw [add_smul]
                  abel
                · refine ⟨c₁', hadamardCoeff L z v κ + c₂', ?_⟩
                  simp only [List.map_cons, List.sum_cons, h_neg, ih_eq]
                  rw [add_smul]
                  abel
          obtain ⟨c₁, c₂, h_vs_eq⟩ := h_vs_span vs (by
            intro v hv
            have h_flt := (List.mem_filter.mp hv).2
            simp only [Bool.and_eq_true] at h_flt
            exact h_flt.1)
          refine ⟨c₁, c₂, 0, h_chain_zero (-1), ?_⟩
          rw [h_diff_zero, add_zero]
          exact h_vs_eq

    have h_combine : ∀ ks : List (List Bool),
        (∀ κ ∈ ks, ∃ (c₁ c₂ : ℚ) (bκ : LinkLeeGen → ℚ),
          IsLinkLeeChain L (-1) bκ ∧
          zPart κ = c₁ • s_pos + c₂ • s_neg + linkLeeDiff L bκ) →
        ∃ (c₁ c₂ : ℚ) (b : LinkLeeGen → ℚ),
          IsLinkLeeChain L (-1) b ∧
          (ks.map zPart).sum = c₁ • s_pos + c₂ • s_neg + linkLeeDiff L b := by
      intro ks hks
      induction ks with
      | nil =>
          refine ⟨0, 0, 0, h_chain_zero (-1), ?_⟩
          simp [h_diff_zero]
      | cons κ tl ih =>
          obtain ⟨c₁_hd, c₂_hd, b_hd, hb_hd, h_hd_eq⟩ := hks κ (by simp)
          obtain ⟨c₁_tl, c₂_tl, b_tl, hb_tl, h_tl_eq⟩ := ih (fun κ' hκ' => hks κ' (by simp [hκ']))
          refine ⟨c₁_hd + c₁_tl, c₂_hd + c₂_tl, b_hd + b_tl,
            h_chain_add (-1) b_hd b_tl hb_hd hb_tl, ?_⟩
          simp only [List.map_cons, List.sum_cons, h_hd_eq, h_tl_eq]
          rw [h_diff_add, add_smul, add_smul]
          abel

    obtain ⟨c₁, c₂, b, hb, h_tot⟩ := h_combine kappas h_each_kappa
    refine ⟨c₁, c₂, b, hb, ?_⟩
    rw [hz_sum, h_tot]

  · 
    intro oris coeffs b h_nodup h_valid _ h_eq o₀ ho₀
    obtain ⟨h_pos, h_orth, h_harm⟩ := canonical_cocycle_inner_orthogonality L hL
    have h_ip := congrArg (innerLinkLee L (canonicalCocycle L o₀)) h_eq
    rw [h_harm o₀ b (h_valid o₀ ho₀), h_inner_list_sum_right] at h_ip
    have h_map_eq :
        oris.map (fun o => innerLinkLee L (canonicalCocycle L o₀)
          (coeffs o • canonicalCocycle L o)) =
        oris.map (fun o => coeffs o *
          innerLinkLee L (canonicalCocycle L o₀) (canonicalCocycle L o)) := by
      apply List.map_congr_left
      intro o _
      exact h_inner_smul_right (canonicalCocycle L o₀) (coeffs o) (canonicalCocycle L o)
    rw [h_map_eq] at h_ip
    have h_single := h_list_sum_eq_single oris o₀
      (fun o => coeffs o * innerLinkLee L (canonicalCocycle L o₀) (canonicalCocycle L o))
      h_nodup ho₀
      (fun o ho hne => by
        rw [h_orth o₀ o (h_valid o₀ ho₀) (h_valid o ho) (Ne.symm hne), mul_zero])
    rw [h_single] at h_ip
    have h_norm_ne : innerLinkLee L (canonicalCocycle L o₀) (canonicalCocycle L o₀) ≠ 0 :=
      ne_of_gt (h_pos o₀ (h_valid o₀ ho₀))
    exact (mul_eq_zero.mp h_ip).resolve_right h_norm_ne


theorem filtered_gauss_and_lee_valid : (∀ L : CheckerboardLink, IsValidCheckerboardLink L →
      IsValidFilteredComplex (linkComplexOf L) ∧
      (∀ (extP : List ℕ) (κP : ℕ → Bool) (κF : ℕ → Bool) (z : LinkLeeGen → ℚ),
        ExtColorSupported L extP κP κF z →
        ExtColorSupported L extP κP κF (linkLeeDiff L z))) ∧
    (∀ (N : CheckerboardLink) (C : FilteredChainComplex) (piv : BlockPivotSpec),
      IsValidFilteredComplex C → ValidBlockPivot C piv → GaussStepProps N C piv) :=
by
  constructor
  · 
    
    
    intro L hL
    have h_rep_getD_zero : ∀ m k : ℕ, (List.replicate m 0).getD k 0 = 0 := by
      intro m
      induction m with
      | zero => intro k; rfl
      | succ m ih =>
          intro k
          cases k with
          | zero => rfl
          | succ k => exact ih k

    have h_rep_getD_true : ∀ m k : ℕ, k < m → (List.replicate m true).getD k false = true := by
      intro m
      induction m with
      | zero => intro k hk; omega
      | succ m ih =>
          intro k hk
          cases k with
          | zero => rfl
          | succ k => exact ih k (Nat.lt_of_succ_lt_succ hk)

    have h_gens_and_step :
        (1 ≤ L.crossings.length → (allValidLeeGens L.crossings).Nodup) ∧
        (1 ≤ L.crossings.length →
          ∀ (v : List Bool) (r : ℕ),
            v.length = L.crossings.length →
            r < L.crossings.length →
            v.getD r false = false →
            ((circleRepsFlat L.crossings (v.set r true)).length : ℤ) =
              ((circleRepsFlat L.crossings v).length : ℤ) +
                (if sameCircleFlat L.crossings v (4 * r) (4 * r + 2) then 1 else -1)) := by
      have h_from_hn : ∀ hn : 1 ≤ L.crossings.length,
          (allValidLeeGens L.crossings).Nodup ∧
          (∀ (v : List Bool) (r : ℕ),
            v.length = L.crossings.length →
            r < L.crossings.length →
            v.getD r false = false →
            ((circleRepsFlat L.crossings (v.set r true)).length : ℤ) =
              ((circleRepsFlat L.crossings v).length : ℤ) +
                (if sameCircleFlat L.crossings v (4 * r) (4 * r + 2) then 1 else -1)) := by
        intro hn
        set D := L.crossings
        set n := D.length
        let L₀ : CheckerboardLink :=
          { crossings := D
            numFree := 0
            cornerColor := L.cornerColor
            freeRightColor := []
            numSecondComps := 0
            portSurfComp := List.replicate (4 * n) 0
            freeSurfComp := [] }
        have hL₀ : IsValidCheckerboardLink L₀ := by
          rcases hL with ⟨h_or, h_cc_len, _, _, _, h_cb1, h_cb2, _, _, _, _, _⟩
          have h_wf_alt : IsWellFormedDiagram D ∧
              ∀ p < 4 * n, refPortIn D (sigmaArcFlat D p) = !refPortIn D p := by
            rcases h_or with ⟨h_zero, _⟩ | h_ok
            · dsimp only [n, D] at hn; omega
            · exact h_ok
          refine ⟨Or.inr h_wf_alt, h_cc_len, rfl, List.length_replicate, rfl, h_cb1, h_cb2,
            ?_, ?_, ?_, ?_, ?_⟩
          · intro p _; dsimp only [L₀]; rw [h_rep_getD_zero, h_rep_getD_zero]
          · intro r _ j _; dsimp only [L₀]; rw [h_rep_getD_zero, h_rep_getD_zero]
          · intro α hα; dsimp only [L₀] at hα ⊢; rw [(List.mem_replicate.mp hα).2]
          · intro α hα; cases hα
          · intro α hα
            dsimp only [L₀] at hα ⊢
            have hα0 : α = 0 := Nat.eq_zero_of_le_zero hα
            subst hα0
            simp only [List.append_nil, List.mem_replicate]
            exact ⟨by omega, trivial⟩
        obtain ⟨⟨hLeeNodup, _⟩, _, _, _, hPsiDiff⟩ :=
          psi_basis_hadamard_and_diff L₀ hL₀ rfl hn
        refine ⟨hLeeNodup, ?_⟩
        intro v r hv_len hr hvr
        let κ_all := List.replicate (4 * n) true
        have h_arc_lt : ∀ p < 4 * n, sigmaArcFlat D p < 4 * n := by
          intro p hp
          unfold sigmaArcFlat
          dsimp only
          cases hfnd : (List.range (4 * n)).find?
              (fun q => (q != p) &&
                ((diagramAllArcsFlat D).getD q 0 == (diagramAllArcsFlat D).getD p 0)) with
          | none => exact hp
          | some q => exact List.mem_range.mp (List.mem_of_find?_eq_some hfnd)
        have h_res_lt : ∀ p < 4 * n, sigmaResFlat v p < 4 * n := by
          intro p hp
          unfold sigmaResFlat
          dsimp only
          have hr_lt : p / 4 < n := by omega
          have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
          cases v.getD (p / 4) false <;>
          · rcases hj with h | h | h | h <;> simp [h] <;> omega
        have hv_all_val : isValidLeeGen D (v, κ_all) = true := by
          unfold isValidLeeGen
          dsimp only
          rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, List.all_eq_true]
          refine ⟨⟨hv_len, List.length_replicate⟩, ?_⟩
          intro p hp_mem
          have hp : p < 4 * n := List.mem_range.mp hp_mem
          rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
            h_rep_getD_true (4 * n) p hp,
            h_rep_getD_true (4 * n) (sigmaArcFlat D p) (h_arc_lt p hp),
            h_rep_getD_true (4 * n) (sigmaResFlat v p) (h_res_lt p hp)]
          exact ⟨rfl, rfl⟩
        have hκ_eq : κ_all.getD (4 * r) false = κ_all.getD (4 * r + 2) false := by
          rw [h_rep_getD_true (4 * n) (4 * r) (by omega),
            h_rep_getD_true (4 * n) (4 * r + 2) (by omega)]
        exact ((hPsiDiff v κ_all hv_all_val).2 r hr hvr hκ_eq).2
      exact ⟨fun hn => (h_from_hn hn).1, fun hn => (h_from_hn hn).2⟩
    rcases h_gens_and_step with ⟨hGens, hStepCount⟩
    have h_q_and_basics :
        (allValidLinkLeeGens L).Nodup ∧
        IsLinearGenMap (linkLeeDiff L) ∧
        (∀ z : LinkLeeGen → ℚ, ∀ g : LinkLeeGen,
          linkLeeDiff L z g ≠ 0 → (allValidLinkLeeGens L).contains g = true) ∧
        (∀ z : LinkLeeGen → ℚ,
          linkLeeDiff L (inGenList (allValidLinkLeeGens L) z) = linkLeeDiff L z) ∧
        (∀ i : ℤ, ∀ z : LinkLeeGen → ℚ,
          IsChainOf (linkComplexOf L) i z →
            IsChainOf (linkComplexOf L) (i + 1) (linkLeeDiff L z)) ∧
        (∀ q₀ : ℤ, ∀ z : LinkLeeGen → ℚ,
          (∀ g : LinkLeeGen, (allValidLinkLeeGens L).contains g = true → z g ≠ 0 →
            q₀ ≤ linkLeeQuantumGrading L g) →
          ∀ g' : LinkLeeGen, linkLeeDiff L z g' ≠ 0 → q₀ ≤ linkLeeQuantumGrading L g') := by
      set D := L.crossings
      set n := D.length
      set f := L.numFree

      
      have h_boolLists_nodup : ∀ k : ℕ, (allBoolLists k).Nodup := by
        intro k
        induction k with
        | zero => simp [allBoolLists]
        | succ k ih =>
            unfold allBoolLists
            rw [List.nodup_append]
            refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
              ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
            intro xs h₁ ys h₂ heq
            rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩
            rcases List.mem_map.mp h₂ with ⟨_, _, rfl⟩
            cases heq

      have h_lee_nodup : (allValidLeeGens D).Nodup := by
        by_cases hn0 : n = 0
        · have hD_nil : D = [] := List.eq_nil_of_length_eq_zero hn0
          rw [hD_nil]
          decide
        · exact hGens (Nat.pos_of_ne_zero hn0)

      have h_link_nodup : (allValidLinkLeeGens L).Nodup := by
        unfold allValidLinkLeeGens
        have h_fm : ∀ xs : List LeeGen, xs.Nodup →
            (xs.flatMap (fun g₀ => (allBoolLists f).map (fun ff => (g₀.1, g₀.2, ff)))).Nodup := by
          intro xs hnd
          induction xs with
          | nil => simp
          | cons hd tl ih =>
              rw [List.nodup_cons] at hnd
              rcases hnd with ⟨hhd_nin, htl_nd⟩
              rw [List.flatMap_cons, List.nodup_append]
              refine ⟨(h_boolLists_nodup f).map ?_, ih htl_nd, ?_⟩
              · intro ff₁ ff₂ heq
                injection heq with _ hrest
                injection hrest with _ hff
              · intro u hu₁ w hw₂ heq
                subst heq
                rcases List.mem_map.mp hu₁ with ⟨ff₁, _, hu_eq⟩
                rw [List.mem_flatMap] at hw₂
                rcases hw₂ with ⟨g₂, hg₂_tl, hw_map⟩
                rcases List.mem_map.mp hw_map with ⟨ff₂, _, hw_eq⟩
                rw [← hu_eq] at hw_eq
                have h_hd_eq : hd = g₂ := by
                  rcases hd with ⟨v₁, p₁⟩
                  rcases g₂ with ⟨v₂, p₂⟩
                  injection hw_eq with hv hrest
                  injection hrest with hp _
                  subst hv hp
                  rfl
                subst h_hd_eq
                exact hhd_nin hg₂_tl
        exact h_fm (allValidLeeGens D) h_lee_nodup

      
      have h_rat_list_sum_mul : ∀ {α : Type} (c : ℚ) (xs : List α) (k : α → ℚ),
          (xs.map (fun x => c * k x)).sum = c * (xs.map k).sum := by
        intro α c xs k
        induction xs with
        | nil => simp
        | cons hd tl ih => simp [mul_add, ih]

      have h_diff_lin : IsLinearGenMap (linkLeeDiff L) := by
        intro u v a b
        funext g'
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        unfold linkLeeDiff
        cases (allValidLinkLeeGens L).contains g'
        · simp
        · simp only [↓reduceIte]
          have h_fn : (fun g => (a • u + b • v) g * (linkLeeDiffCoeffInt L g g' : ℚ)) =
              (fun g => a * (u g * (linkLeeDiffCoeffInt L g g' : ℚ)) +
                b * (v g * (linkLeeDiffCoeffInt L g g' : ℚ))) := by
            funext g
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rw [h_fn, List.sum_map_add, h_rat_list_sum_mul, h_rat_list_sum_mul]

      have h_diff_supp : ∀ z : LinkLeeGen → ℚ, ∀ g : LinkLeeGen,
          linkLeeDiff L z g ≠ 0 → (allValidLinkLeeGens L).contains g = true := by
        intro z g hne
        unfold linkLeeDiff at hne
        cases hc : (allValidLinkLeeGens L).contains g
        · rw [hc] at hne; exact False.elim (hne rfl)
        · rfl

      have h_diff_restr : ∀ z : LinkLeeGen → ℚ,
          linkLeeDiff L (inGenList (allValidLinkLeeGens L) z) = linkLeeDiff L z := by
        intro z
        funext g'
        unfold linkLeeDiff
        cases (allValidLinkLeeGens L).contains g'
        · rfl
        · simp only [↓reduceIte]
          congr 1
          apply List.map_congr_left
          intro g hg
          unfold inGenList
          rw [List.contains_iff_mem.mpr hg]
          rfl

      
      have h_ex_nonzero_term : ∀ (z : LinkLeeGen → ℚ) (g' : LinkLeeGen),
          linkLeeDiff L z g' ≠ 0 →
          (allValidLinkLeeGens L).contains g' = true ∧
          ∃ g ∈ allValidLinkLeeGens L, z g ≠ 0 ∧ linkLeeDiffCoeffInt L g g' ≠ 0 := by
        intro z g' hne
        have hg'_cont : (allValidLinkLeeGens L).contains g' = true := h_diff_supp z g' hne
        refine ⟨hg'_cont, ?_⟩
        unfold linkLeeDiff at hne
        rw [hg'_cont, if_pos rfl] at hne
        by_contra hall
        push_neg at hall
        apply hne
        have h_z : ∀ xs : List LinkLeeGen,
            (∀ g ∈ xs, z g ≠ 0 → linkLeeDiffCoeffInt L g g' = 0) →
            (xs.map (fun g => z g * (linkLeeDiffCoeffInt L g g' : ℚ))).sum = 0 := by
          intro xs hxs
          induction xs with
          | nil => rfl
          | cons hd tl ih =>
              have hhd0 : z hd * (linkLeeDiffCoeffInt L hd g' : ℚ) = 0 := by
                by_cases hz0 : z hd = 0
                · rw [hz0, zero_mul]
                · rw [hxs hd (by simp) hz0]; simp
              simp only [List.map_cons, List.sum_cons, hhd0, zero_add]
              exact ih (fun g hg => hxs g (by simp [hg]))
        exact h_z (allValidLinkLeeGens L) hall

      have h_set_true_cnt : ∀ (w : List Bool) (r : ℕ),
          r < w.length → w.getD r false = false →
          ((w.set r true).filter (fun b => b)).length = (w.filter (fun b => b)).length + 1 := by
        intro w
        induction w with
        | nil => intro r hr _; simp at hr
        | cons hd tl ih =>
            intro r hr hget
            cases r with
            | zero =>
                have hhd : hd = false := hget
                subst hhd
                simp [Nat.add_comm]
            | succ r =>
                simp only [List.set_cons_succ]
                cases hd <;>
                · simp only [List.filter_cons_of_pos, List.filter_cons_of_neg, List.length_cons,
                    Bool.false_eq_true, not_false_eq_true]
                  have h_ih := ih r (Nat.lt_of_succ_lt_succ hr) hget
                  omega

      have h_ex_edge_r : ∀ (g₀ g'₀ : LeeGen),
          leeDiffCoeffInt D g₀ g'₀ ≠ 0 →
          isValidLeeGen D g₀ = true ∧
          ∃ r < n, g₀.1.getD r false = false ∧ leeEdgeCoeffInt D g₀ g'₀ r ≠ 0 := by
        intro g₀ g'₀ hne
        unfold leeDiffCoeffInt at hne
        cases hv : isValidLeeGen D g₀
        · rw [hv] at hne; exact False.elim (hne rfl)
        · rw [hv, if_pos rfl] at hne
          refine ⟨rfl, ?_⟩
          have h_ex : ∃ r ∈ List.range n, leeEdgeCoeffInt D g₀ g'₀ r ≠ 0 := by
            by_contra hall
            push_neg at hall
            apply hne
            have h_z : ∀ xs : List ℕ, (∀ r ∈ xs, leeEdgeCoeffInt D g₀ g'₀ r = 0) →
                (xs.map (fun r => leeEdgeCoeffInt D g₀ g'₀ r)).sum = 0 := by
              intro xs hxs
              induction xs with
              | nil => rfl
              | cons hd tl ih =>
                  simp only [List.map_cons, List.sum_cons, hxs hd (by simp), zero_add]
                  exact ih (fun r hr => hxs r (by simp [hr]))
            exact h_z (List.range n) hall
          rcases h_ex with ⟨r, hr_mem, hr_ne⟩
          refine ⟨r, List.mem_range.mp hr_mem, ?_, hr_ne⟩
          unfold leeEdgeCoeffInt at hr_ne
          dsimp only at hr_ne
          cases hvr : g₀.1.getD r false
          · rfl
          · rw [hvr] at hr_ne; exact False.elim (hr_ne rfl)

      have h_edge_target_cases : ∀ (g₀ g'₀ : LeeGen) (r : ℕ),
          g₀.1.getD r false = false →
          leeEdgeCoeffInt D g₀ g'₀ r ≠ 0 →
          let v := g₀.1
          let f₀ := g₀.2
          let v' := v.set r true
          let p0 := 4 * r
          let p1 := 4 * r + 1
          let p2 := 4 * r + 2
          let b0 := f₀.getD p0 false
          let b2 := f₀.getD p2 false
          (sameCircleFlat D v p0 p2 = false ∧
            g'₀ = (v', setCircleLabelFlat n (circleOfFlat D v' p0) (b0 == b2) f₀)) ∨
          (sameCircleFlat D v p0 p2 = true ∧ b0 = true ∧
            (g'₀ = (v', setCircleLabelFlat n (circleOfFlat D v' p0) true
                (setCircleLabelFlat n (circleOfFlat D v' p1) false f₀)) ∨
             g'₀ = (v', setCircleLabelFlat n (circleOfFlat D v' p0) false
                (setCircleLabelFlat n (circleOfFlat D v' p1) true f₀)))) ∨
          (sameCircleFlat D v p0 p2 = true ∧ b0 = false ∧
            (g'₀ = (v', setCircleLabelFlat n (circleOfFlat D v' p0) false
                (setCircleLabelFlat n (circleOfFlat D v' p1) false f₀)) ∨
             g'₀ = (v', setCircleLabelFlat n (circleOfFlat D v' p0) true
                (setCircleLabelFlat n (circleOfFlat D v' p1) true f₀)))) := by
        intro g₀ g'₀ r hvr hr_ne
        dsimp only
        unfold leeEdgeCoeffInt at hr_ne
        dsimp only at hr_ne
        rw [hvr, if_neg Bool.false_ne_true] at hr_ne
        cases hsc : sameCircleFlat D g₀.1 (4 * r) (4 * r + 2)
        · rw [hsc] at hr_ne
          simp only [Bool.not_false, ↓reduceIte] at hr_ne
          cases hbeq : (g'₀ == (g₀.1.set r true,
              setCircleLabelFlat D.length (circleOfFlat D (g₀.1.set r true) (4 * r))
                (g₀.2.getD (4 * r) false == g₀.2.getD (4 * r + 2) false) g₀.2))
          · rw [hbeq] at hr_ne; exact False.elim (hr_ne rfl)
          · exact Or.inl ⟨rfl, beq_iff_eq.mp hbeq⟩
        · rw [hsc] at hr_ne
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr_ne
          cases hb0 : g₀.2.getD (4 * r) false
          · rw [hb0] at hr_ne
            simp only [Bool.false_eq_true, ↓reduceIte] at hr_ne
            right; right
            refine ⟨rfl, rfl, ?_⟩
            by_cases h1 : (g'₀ == (g₀.1.set r true,
                setCircleLabelFlat D.length (circleOfFlat D (g₀.1.set r true) (4 * r)) false
                  (setCircleLabelFlat D.length (circleOfFlat D (g₀.1.set r true) (4 * r + 1)) false g₀.2))) = true
            · exact Or.inl (beq_iff_eq.mp h1)
            · rw [Bool.eq_false_iff.mpr h1] at hr_ne
              by_cases h2 : (g'₀ == (g₀.1.set r true,
                  setCircleLabelFlat D.length (circleOfFlat D (g₀.1.set r true) (4 * r)) true
                    (setCircleLabelFlat D.length (circleOfFlat D (g₀.1.set r true) (4 * r + 1)) true g₀.2))) = true
              · exact Or.inr (beq_iff_eq.mp h2)
              · rw [Bool.eq_false_iff.mpr h2] at hr_ne
                exact False.elim (hr_ne rfl)
          · rw [hb0] at hr_ne
            simp only [↓reduceIte] at hr_ne
            right; left
            refine ⟨rfl, rfl, ?_⟩
            by_cases h1 : (g'₀ == (g₀.1.set r true,
                setCircleLabelFlat D.length (circleOfFlat D (g₀.1.set r true) (4 * r)) true
                  (setCircleLabelFlat D.length (circleOfFlat D (g₀.1.set r true) (4 * r + 1)) false g₀.2))) = true
            · exact Or.inl (beq_iff_eq.mp h1)
            · rw [Bool.eq_false_iff.mpr h1] at hr_ne
              by_cases h2 : (g'₀ == (g₀.1.set r true,
                  setCircleLabelFlat D.length (circleOfFlat D (g₀.1.set r true) (4 * r)) false
                    (setCircleLabelFlat D.length (circleOfFlat D (g₀.1.set r true) (4 * r + 1)) true g₀.2))) = true
              · exact Or.inr (beq_iff_eq.mp h2)
              · rw [Bool.eq_false_iff.mpr h2] at hr_ne
                exact False.elim (hr_ne rfl)

      have h_diff_chain : ∀ i : ℤ, ∀ z : LinkLeeGen → ℚ,
          IsChainOf (linkComplexOf L) i z → IsChainOf (linkComplexOf L) (i + 1) (linkLeeDiff L z) := by
        intro i z hz g' hne
        obtain ⟨hg'_cont, g, _, hzg_ne, hcoeff_ne⟩ := h_ex_nonzero_term z g' hne
        have hgr_g : leeHomGrading D g.1 = i := (hz g hzg_ne).2
        unfold linkLeeDiffCoeffInt at hcoeff_ne
        cases hff : (g.2.2 == g'.2.2)
        · rw [hff] at hcoeff_ne; exact False.elim (hcoeff_ne rfl)
        · rw [hff, if_pos rfl] at hcoeff_ne
          obtain ⟨hv_val, r, hr, hvr, hr_ne⟩ := h_ex_edge_r (g.1, g.2.1) (g'.1, g'.2.1) hcoeff_ne
          have hv_len : g.1.length = n := by
            unfold isValidLeeGen at hv_val
            simp only [Bool.and_eq_true, beq_iff_eq] at hv_val
            exact hv_val.1.1
          have hg'_fst : g'.1 = g.1.set r true := by
            rcases h_edge_target_cases (g.1, g.2.1) (g'.1, g'.2.1) r hvr hr_ne with
              ⟨_, heq⟩ | ⟨_, _, heq | heq⟩ | ⟨_, _, heq | heq⟩ <;>
              exact congrArg Prod.fst heq
          refine ⟨hg'_cont, ?_⟩
          change leeHomGrading D g'.1 = i + 1
          rw [hg'_fst]
          have hcnt := h_set_true_cnt g.1 r (by omega) hvr
          unfold leeHomGrading at hgr_g ⊢
          omega

      
      refine ⟨h_link_nodup, h_diff_lin, h_diff_supp, h_diff_restr, h_diff_chain, ?_⟩
      intro q₀ z hq g' hne
      obtain ⟨hg'_cont, g, hg_mem, hzg_ne, hcoeff_ne⟩ := h_ex_nonzero_term z g' hne
      have hg_cont : (allValidLinkLeeGens L).contains g = true := List.contains_iff_mem.mpr hg_mem
      have hq_g : q₀ ≤ linkLeeQuantumGrading L g := hq g hg_cont hzg_ne
      unfold linkLeeDiffCoeffInt at hcoeff_ne
      cases hff_beq : (g.2.2 == g'.2.2)
      · rw [hff_beq] at hcoeff_ne; exact False.elim (hcoeff_ne rfl)
      · rw [hff_beq, if_pos rfl] at hcoeff_ne
        have hff_eq : g.2.2 = g'.2.2 := beq_iff_eq.mp hff_beq
        obtain ⟨hv_val, r, hr, hvr, hr_ne⟩ := h_ex_edge_r (g.1, g.2.1) (g'.1, g'.2.1) hcoeff_ne
        have hn : 1 ≤ n := by omega
        have hWF : IsWellFormedDiagram D := by
          rcases hL.1 with ⟨hn0, _⟩ | ⟨hwf, _⟩
          · dsimp only [n, D] at hn; omega
          · exact hwf
        set v := g.1
        set f₀ := g.2.1
        set v' := v.set r true
        set f' := g'.2.1
        have hv_len : v.length = n := by
          unfold isValidLeeGen at hv_val
          simp only [Bool.and_eq_true, beq_iff_eq] at hv_val
          exact hv_val.1.1

        
        have h_arcs_len : (diagramAllArcsFlat D).length = 4 * n := by
          have h_len : ∀ xs : PlanarDiagram, (diagramAllArcsFlat xs).length = 4 * xs.length := by
            intro xs
            induction xs with
            | nil => rfl
            | cons c tl ih =>
                unfold diagramAllArcsFlat at ih ⊢
                simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
                omega
          exact h_len D

        have h_perm_ins : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
          intro x ys
          induction ys with
          | nil => exact List.Perm.refl [x]
          | cons y tl ih =>
              unfold insertSortedNat
              cases Nat.ble x y
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact (ih.cons y).trans (List.Perm.swap x y tl)
              · simp only [↓reduceIte]
                exact List.Perm.refl _

        have h_perm_sort : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
          intro xs
          induction xs with
          | nil => exact List.Perm.refl []
          | cons x tl ih =>
              unfold sortNatList
              exact (h_perm_ins x (sortNatList tl)).trans (ih.cons x)

        have h_dbl_count : ∀ (m a : ℕ),
            ((List.range m).flatMap (fun k => [k + 1, k + 1])).count a =
              if 1 ≤ a ∧ a ≤ m then 2 else 0 := by
          intro m a
          induction m with
          | zero => simp; omega
          | succ m ih =>
              rw [List.range_succ, List.flatMap_append, List.count_append, ih]
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.count_cons, List.count_nil, beq_iff_eq]
              by_cases ha : a = m + 1
              · subst ha
                have h1 : ¬(1 ≤ m + 1 ∧ m + 1 ≤ m) := by omega
                have h2 : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := by omega
                rw [if_neg h1, if_pos h2]
                simp
              · have h_iff : (1 ≤ a ∧ a ≤ m + 1) ↔ (1 ≤ a ∧ a ≤ m) := by omega
                have hne : ¬(m + 1 = a) := Ne.symm ha
                simp [hne, h_iff]

        have h_map_getD_self : ∀ xs : List ℕ,
            (List.range xs.length).map (fun q => xs.getD q 0) = xs := by
          intro xs
          induction xs with
          | nil => rfl
          | cons x tl ih =>
              rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
              have h_fn : ((fun q => (x :: tl).getD q 0) ∘ Nat.succ) = (fun q => tl.getD q 0) := by
                funext q; rfl
              rw [h_fn, ih]
              rfl

        have h_count_eq_filter : ∀ (xs : List ℕ) (a : ℕ),
            xs.count a = (xs.filter (fun x => x == a)).length := by
          intro xs a
          induction xs with
          | nil => rfl
          | cons x tl ih =>
              rw [List.count_cons, ih]
              cases hxa : (x == a) <;> simp [hxa, Nat.add_comm]

        have h_sigmaArc_inv : ∀ p < 4 * n,
            sigmaArcFlat D p < 4 * n ∧ sigmaArcFlat D (sigmaArcFlat D p) = p := by
          intro p hp
          set arcs := diagramAllArcsFlat D
          set lbl := arcs.getD p 0
          have h_sort_eq : sortNatList arcs = (List.range (2 * n)).flatMap (fun k => [k + 1, k + 1]) := by
            unfold IsWellFormedDiagram isWellFormedDiagramBool at hWF
            simp only [Bool.and_eq_true, beq_iff_eq] at hWF
            exact hWF.2
          have h_cnt_eq : arcs.count lbl =
              if 1 ≤ lbl ∧ lbl ≤ 2 * n then 2 else 0 := by
            rw [← (h_perm_sort arcs).count_eq lbl, h_sort_eq]
            exact h_dbl_count (2 * n) lbl
          let F := (List.range (4 * n)).filter (fun q => arcs.getD q 0 == lbl)
          have hF_nodup : F.Nodup := List.Nodup.filter _ List.nodup_range
          have hp_in_F : p ∈ F := by
            dsimp only [F]
            rw [List.mem_filter, List.mem_range]
            exact ⟨hp, beq_iff_eq.mpr rfl⟩
          have hF_len_eq : F.length = arcs.count lbl := by
            rw [h_count_eq_filter]
            conv_rhs => rw [← h_map_getD_self arcs, h_arcs_len]
            rw [List.filter_map, List.length_map]
            rfl
          have hF_len_pos : 1 ≤ arcs.count lbl := by
            rw [← hF_len_eq]
            exact List.length_pos_of_mem hp_in_F
          have hF_len2 : F.length = 2 := by
            rw [hF_len_eq, h_cnt_eq]
            split_ifs with h_in
            · rfl
            · rw [h_cnt_eq, if_neg h_in] at hF_len_pos
              omega
          have h_two : ∃ q₀ ∈ F, q₀ ≠ p ∧ ∀ z ∈ F, z ≠ q₀ → z = p := by
            rcases hF_cases : F with _ | ⟨x, _ | ⟨y, _ | ⟨w, tl⟩⟩⟩
            · rw [hF_cases] at hF_len2; simp at hF_len2
            · rw [hF_cases] at hF_len2; simp at hF_len2
            · rw [hF_cases] at hp_in_F hF_nodup
              rw [List.nodup_cons] at hF_nodup
              rcases hF_nodup with ⟨hx_ne_y, _⟩
              have hxy : x ≠ y := fun h => hx_ne_y (by simp [h])
              rcases List.mem_cons.mp hp_in_F with rfl | hp_y
              · refine ⟨y, by simp, Ne.symm hxy, ?_⟩
                intro z hz hzne
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl
                · rfl
                · exact False.elim (hzne rfl)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_y
                subst hp_y
                refine ⟨x, by simp, hxy, ?_⟩
                intro z hz hzne
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl
                · exact False.elim (hzne rfl)
                · rfl
            · rw [hF_cases] at hF_len2; simp at hF_len2
          rcases h_two with ⟨q₀, hq₀_F, hq₀_ne_p, hF_other⟩
          have hq₀_prop : q₀ ∈ List.range (4 * n) ∧
              ((q₀ != p) && (arcs.getD q₀ 0 == lbl)) = true := by
            rcases List.mem_filter.mp hq₀_F with ⟨hq₀_r, hq₀_lbl⟩
            exact ⟨hq₀_r, by rw [bne_iff_ne.mpr hq₀_ne_p, hq₀_lbl]; rfl⟩
          have h_fnd1 : ∃ q₁,
              (List.range (4 * n)).find? (fun q => (q != p) && (arcs.getD q 0 == lbl)) =
                some q₁ := by
            cases hf1 : (List.range (4 * n)).find? (fun q => (q != p) && (arcs.getD q 0 == lbl)) with
            | none =>
                have hnone := (List.find?_eq_none.mp hf1) q₀ hq₀_prop.1
                exact False.elim (hnone hq₀_prop.2)
            | some q₁ => exact ⟨q₁, rfl⟩
          rcases h_fnd1 with ⟨q₁, hq₁_eq⟩
          have h_sig_p : sigmaArcFlat D p = q₁ := by
            unfold sigmaArcFlat
            dsimp only
            change (match (List.range (4 * n)).find?
              (fun q => (q != p) && (arcs.getD q 0 == lbl)) with
              | some q => q | none => p) = q₁
            rw [hq₁_eq]
          have hq₁_range : q₁ ∈ List.range (4 * n) := List.mem_of_find?_eq_some hq₁_eq
          have hq₁_lt : q₁ < 4 * n := List.mem_range.mp hq₁_range
          have hq₁_pred := List.find?_some hq₁_eq
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hq₁_pred
          rcases hq₁_pred with ⟨hq₁_ne_p, hq₁_lbl⟩
          have hq₁_F : q₁ ∈ F :=
            List.mem_filter.mpr ⟨hq₁_range, beq_iff_eq.mpr hq₁_lbl⟩
          have hF_not_q₁ : ∀ z ∈ F, z ≠ q₁ → z = p := by
            by_cases hq₁_q₀ : q₁ = q₀
            · subst hq₁_q₀; exact hF_other
            · have hq₁_p : q₁ = p := hF_other q₁ hq₁_F hq₁_q₀
              exact False.elim (hq₁_ne_p hq₁_p)
          rw [h_sig_p]
          refine ⟨hq₁_lt, ?_⟩
          unfold sigmaArcFlat
          dsimp only
          change (match (List.range (4 * n)).find?
            (fun q => (q != q₁) && (arcs.getD q 0 == arcs.getD q₁ 0)) with
            | some q => q | none => q₁) = p
          rw [hq₁_lbl]
          cases hf2 : (List.range (4 * n)).find? (fun q => (q != q₁) && (arcs.getD q 0 == lbl)) with
          | none =>
              have hp_prop : ((p != q₁) && (arcs.getD p 0 == lbl)) = true := by
                rw [bne_iff_ne.mpr (Ne.symm hq₁_ne_p)]
                simp [lbl]
              exact False.elim ((List.find?_eq_none.mp hf2) p (List.mem_range.mpr hp) hp_prop)
          | some r₁ =>
              have hr₁_range : r₁ ∈ List.range (4 * n) := List.mem_of_find?_eq_some hf2
              have hr₁_pred := List.find?_some hf2
              simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hr₁_pred
              have hr₁_F : r₁ ∈ F :=
                List.mem_filter.mpr ⟨hr₁_range, beq_iff_eq.mpr hr₁_pred.2⟩
              exact hF_not_q₁ r₁ hr₁_F hr₁_pred.1

        have h_sigmaRes_inv : ∀ (w : List Bool) (p : ℕ),
            p < 4 * n → sigmaResFlat w p < 4 * n ∧ sigmaResFlat w (sigmaResFlat w p) = p := by
          intro w p hp
          unfold sigmaResFlat
          dsimp only
          have hr_lt : p / 4 < n := by omega
          have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
          cases hb : w.getD (p / 4) false <;>
          · rcases hj with h | h | h | h
            · simp only [h, ↓reduceIte, Bool.false_eq_true]
              have hdiv1 : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
              have hmod1 : (4 * (p / 4) + 1) % 4 = 1 := by omega
              have hdiv3 : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
              have hmod3 : (4 * (p / 4) + 3) % 4 = 3 := by omega
              try (rw [hdiv1, hmod1, hb]; simp; omega)
              try (rw [hdiv3, hmod3, hb]; simp; omega)
            · simp only [h, ↓reduceIte, Bool.false_eq_true]
              have hdiv0 : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
              have hmod0 : (4 * (p / 4) + 0) % 4 = 0 := by omega
              have hdiv2 : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
              have hmod2 : (4 * (p / 4) + 2) % 4 = 2 := by omega
              try (rw [hdiv0, hmod0, hb]; simp; omega)
              try (rw [hdiv2, hmod2, hb]; simp; omega)
            · simp only [h, ↓reduceIte, Bool.false_eq_true]
              have hdiv3 : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
              have hmod3 : (4 * (p / 4) + 3) % 4 = 3 := by omega
              have hdiv1 : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
              have hmod1 : (4 * (p / 4) + 1) % 4 = 1 := by omega
              try (rw [hdiv3, hmod3, hb]; simp; omega)
              try (rw [hdiv1, hmod1, hb]; simp; omega)
            · simp only [h, ↓reduceIte, Bool.false_eq_true]
              have hdiv2 : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
              have hmod2 : (4 * (p / 4) + 2) % 4 = 2 := by omega
              have hdiv0 : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
              have hmod0 : (4 * (p / 4) + 0) % 4 = 0 := by omega
              try (rw [hdiv2, hmod2, hb]; simp; omega)
              try (rw [hdiv0, hmod0, hb]; simp; omega)

        
        have h_mem_dedupNat : ∀ (xs : List ℕ) (y : ℕ), y ∈ dedupNat xs ↔ y ∈ xs := by
          intro xs y
          induction xs with
          | nil => simp [dedupNat]
          | cons x tl ih =>
              unfold dedupNat
              dsimp only
              cases hcont : (dedupNat tl).contains x
              · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
              · simp only [↓reduceIte]
                constructor
                · intro hy; exact List.mem_cons_of_mem x (ih.mp hy)
                · intro hy
                  rcases List.mem_cons.mp hy with rfl | htl
                  · exact List.contains_iff_mem.mp hcont
                  · exact ih.mpr htl

        let stepFin : List Bool → Finset ℕ → Finset ℕ := fun w A =>
          A ∪ A.image (sigmaArcFlat D) ∪ A.image (sigmaResFlat w)
        let CSet : List Bool → ℕ → Finset ℕ := fun w p =>
          (circleOfFlat D w p).toFinset

        have h_mem_CSet : ∀ (w : List Bool) (p q : ℕ),
            q ∈ CSet w p ↔ sameCircleFlat D w p q = true := by
          intro w p q
          dsimp only [CSet]
          rw [List.mem_toFinset, ← List.contains_iff_mem]
          rfl

        have h_step_toFinset : ∀ (w : List Bool) (xs : List ℕ),
            (leeStepPortFlat D w xs).toFinset = stepFin w xs.toFinset := by
          intro w xs
          ext y
          unfold leeStepPortFlat
          dsimp only [stepFin]
          rw [List.mem_toFinset, h_mem_dedupNat]
          simp [List.mem_append, List.mem_map, Finset.mem_union, Finset.mem_image]

        have h_iter_toFinset : ∀ (w : List Bool) (k : ℕ) (xs : List ℕ),
            (((leeStepPortFlat D w)^[k]) xs).toFinset = ((stepFin w)^[k]) xs.toFinset := by
          intro w k
          induction k with
          | zero => intro xs; rfl
          | succ k ih =>
              intro xs
              simp only [Function.iterate_succ_apply', h_step_toFinset, ih]

        have h_CSet_eq_iter : ∀ (w : List Bool) (p : ℕ),
            CSet w p = ((stepFin w)^[4 * n]) {p} := by
          intro w p
          dsimp only [CSet]
          unfold circleOfFlat
          change (((leeStepPortFlat D w)^[4 * n]) [p]).toFinset = ((stepFin w)^[4 * n]) {p}
          rw [h_iter_toFinset]
          simp

        have h_stepFin_inflate : ∀ (w : List Bool) (A : Finset ℕ), A ⊆ stepFin w A := by
          intro w A x hx
          dsimp only [stepFin]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)

        have h_closed_iff : ∀ (w : List Bool) (T : Finset ℕ),
            stepFin w T ⊆ T ↔ ∀ x ∈ T, sigmaArcFlat D x ∈ T ∧ sigmaResFlat w x ∈ T := by
          intro w T
          dsimp only [stepFin]
          simp only [Finset.subset_iff, Finset.mem_union, Finset.mem_image]
          constructor
          · intro h x hx
            exact ⟨h (Or.inl (Or.inr ⟨x, hx, rfl⟩)), h (Or.inr ⟨x, hx, rfl⟩)⟩
          · rintro h y ((hy | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
            · exact hy
            · exact (h x hx).1
            · exact (h x hx).2

        have h_lfp : ∀ (w : List Bool) (p : ℕ) (T : Finset ℕ),
            p ∈ T → stepFin w T ⊆ T → CSet w p ⊆ T := by
          intro w p T hp_T hT_cl
          rw [h_CSet_eq_iter]
          have h_it : ∀ k : ℕ, ((stepFin w)^[k]) {p} ⊆ T := by
            intro k
            induction k with
            | zero => simpa using hp_T
            | succ k ih =>
                simp only [Function.iterate_succ_apply']
                have h_mono : stepFin w (((stepFin w)^[k]) {p}) ⊆ stepFin w T := by
                  intro y hy
                  dsimp only [stepFin] at hy ⊢
                  simp only [Finset.mem_union, Finset.mem_image] at hy ⊢
                  rcases hy with (hy1 | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
                  · exact Or.inl (Or.inl (ih hy1))
                  · exact Or.inl (Or.inr ⟨x, ih hx, rfl⟩)
                  · exact Or.inr ⟨x, ih hx, rfl⟩
                exact h_mono.trans hT_cl
          exact h_it (4 * n)

        have h_CSet_mem_self : ∀ (w : List Bool) (p : ℕ), p ∈ CSet w p := by
          intro w p
          rw [h_CSet_eq_iter]
          have h_it : ∀ k : ℕ, ({p} : Finset ℕ) ⊆ ((stepFin w)^[k]) {p} := by
            intro k
            induction k with
            | zero => exact Finset.Subset.refl _
            | succ k ih =>
                simp only [Function.iterate_succ_apply']
                exact ih.trans (h_stepFin_inflate w _)
          exact h_it (4 * n) (Finset.mem_singleton_self p)

        have h_range_closed : ∀ w : List Bool, stepFin w (Finset.range (4 * n)) ⊆ Finset.range (4 * n) := by
          intro w
          rw [h_closed_iff]
          intro x hx
          have hx_lt : x < 4 * n := Finset.mem_range.mp hx
          exact ⟨Finset.mem_range.mpr (h_sigmaArc_inv x hx_lt).1,
            Finset.mem_range.mpr (h_sigmaRes_inv w x hx_lt).1⟩

        have h_CSet_sub_range : ∀ (w : List Bool) (p : ℕ),
            p < 4 * n → CSet w p ⊆ Finset.range (4 * n) :=
          fun w p hp => h_lfp w p (Finset.range (4 * n)) (Finset.mem_range.mpr hp) (h_range_closed w)

        have h_CSet_fixed : ∀ (w : List Bool) (p : ℕ),
            p < 4 * n → stepFin w (CSet w p) = CSet w p := by
          intro w p hp
          have h_growth : ∀ (k : ℕ),
              (∃ j ≤ k, stepFin w (((stepFin w)^[j]) {p}) = ((stepFin w)^[j]) {p}) ∨
              k + 2 ≤ (((stepFin w)^[k + 1]) {p}).card := by
            intro k
            induction k with
            | zero =>
                by_cases h0 : stepFin w {p} = {p}
                · exact Or.inl ⟨0, Nat.le_refl 0, h0⟩
                · right
                  have hss : ({p} : Finset ℕ) ⊂ stepFin w {p} :=
                    Finset.ssubset_iff_subset_ne.mpr ⟨h_stepFin_inflate w {p}, Ne.symm h0⟩
                  have hlt := Finset.card_lt_card hss
                  simp only [Finset.card_singleton] at hlt
                  change 2 ≤ (stepFin w {p}).card
                  omega
            | succ k ih =>
                rcases ih with ⟨j, hj, hfix⟩ | hcard
                · exact Or.inl ⟨j, Nat.le_succ_of_le hj, hfix⟩
                · by_cases hk1 : stepFin w (((stepFin w)^[k + 1]) {p}) = ((stepFin w)^[k + 1]) {p}
                  · exact Or.inl ⟨k + 1, Nat.le_refl _, hk1⟩
                  · right
                    rw [Function.iterate_succ_apply']
                    have hss : ((stepFin w)^[k + 1]) {p} ⊂ stepFin w (((stepFin w)^[k + 1]) {p}) :=
                      Finset.ssubset_iff_subset_ne.mpr ⟨h_stepFin_inflate w _, Ne.symm hk1⟩
                    have hlt := Finset.card_lt_card hss
                    omega
          have h_le_4n : (((stepFin w)^[4 * n]) {p}).card ≤ 4 * n := by
            rw [← h_CSet_eq_iter]
            calc (CSet w p).card ≤ (Finset.range (4 * n)).card :=
                  Finset.card_le_card (h_CSet_sub_range w p hp)
              _ = 4 * n := Finset.card_range (4 * n)
          have h4n_eq : 4 * n - 1 + 1 = 4 * n := by omega
          have h_stab : ∃ j ≤ 4 * n - 1,
              stepFin w (((stepFin w)^[j]) {p}) = ((stepFin w)^[j]) {p} := by
            rcases h_growth (4 * n - 1) with hex | hbig
            · exact hex
            · rw [h4n_eq] at hbig
              omega
          rcases h_stab with ⟨j, hj_le, hj_fix⟩
          have h_tail : ∀ d : ℕ, ((stepFin w)^[j + d]) {p} = ((stepFin w)^[j]) {p} := by
            intro d
            induction d with
            | zero => rfl
            | succ d ih =>
                rw [Nat.add_succ, Function.iterate_succ_apply', ih, hj_fix]
          have h_j_add : j + (4 * n - j) = 4 * n := by omega
          rw [h_CSet_eq_iter, ← h_j_add, h_tail (4 * n - j), hj_fix]

        have h_CSet_symm_eq : ∀ (w : List Bool) (p q : ℕ),
            p < 4 * n → q < 4 * n → q ∈ CSet w p → CSet w p = CSet w q := by
          intro w p q hp hq hqp
          have h_q_sub_p : CSet w q ⊆ CSet w p :=
            h_lfp w q (CSet w p) hqp (by rw [h_CSet_fixed w p hp])
          have hp_in_q : p ∈ CSet w q := by
            by_contra hp_nin
            let T := Finset.range (4 * n) \ CSet w q
            have hp_T : p ∈ T :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hp, hp_nin⟩
            have hT_cl : stepFin w T ⊆ T := by
              rw [h_closed_iff]
              intro x hx
              rcases Finset.mem_sdiff.mp hx with ⟨hx_r, hx_nin⟩
              have hx_lt : x < 4 * n := Finset.mem_range.mp hx_r
              have hq_cl := (h_closed_iff w (CSet w q)).mp (by rw [h_CSet_fixed w q hq])
              refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (h_sigmaArc_inv x hx_lt).1, ?_⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (h_sigmaRes_inv w x hx_lt).1, ?_⟩⟩
              · intro hin
                have hx_in := (hq_cl _ hin).1
                rw [(h_sigmaArc_inv x hx_lt).2] at hx_in
                exact hx_nin hx_in
              · intro hin
                have hx_in := (hq_cl _ hin).2
                rw [(h_sigmaRes_inv w x hx_lt).2] at hx_in
                exact hx_nin hx_in
            have h_sub : CSet w p ⊆ T := h_lfp w p T hp_T hT_cl
            exact (Finset.mem_sdiff.mp (h_sub hqp)).2 (h_CSet_mem_self w q)
          have h_p_sub_q : CSet w p ⊆ CSet w q :=
            h_lfp w p (CSet w q) hp_in_q (by rw [h_CSet_fixed w q hq])
          exact le_antisymm h_p_sub_q h_q_sub_p

        
        have h_f₀_const : ∀ p < 4 * n, ∀ q ∈ CSet v p, f₀.getD q false = f₀.getD p false := by
          intro p hp
          let T := (Finset.range (4 * n)).filter (fun q => f₀.getD q false = f₀.getD p false)
          have hp_T : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, rfl⟩
          have hT_cl : stepFin v T ⊆ T := by
            rw [h_closed_iff]
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hx_r, hx_col⟩
            have hx_lt : x < 4 * n := Finset.mem_range.mp hx_r
            have hv_all : f₀.getD (sigmaArcFlat D x) false = f₀.getD x false ∧
                f₀.getD (sigmaResFlat v x) false = f₀.getD x false := by
              unfold isValidLeeGen at hv_val
              simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hv_val
              exact hv_val.2 x (List.mem_range.mpr hx_lt)
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h_sigmaArc_inv x hx_lt).1,
                hv_all.1.trans hx_col⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h_sigmaRes_inv v x hx_lt).1,
                hv_all.2.trans hx_col⟩⟩
          intro q hq
          exact (Finset.mem_filter.mp (h_lfp v p T hp_T hT_cl hq)).2

        
        let repOf : List Bool → ℕ → ℕ := fun w p =>
          ((List.range (4 * n)).find? (fun q => sameCircleFlat D w p q)).getD p

        have h_repOf_props : ∀ (w : List Bool) (p : ℕ), p < 4 * n →
            repOf w p ∈ circleRepsFlat D w ∧
            repOf w p < 4 * n ∧
            CSet w (repOf w p) = CSet w p ∧
            ∀ u ∈ circleRepsFlat D w, u ∈ CSet w p ↔ u = repOf w p := by
          intro w p hp
          have h_ex : ∃ r₀,
              (List.range (4 * n)).find? (fun q => sameCircleFlat D w p q) = some r₀ := by
            cases hfnd : (List.range (4 * n)).find? (fun q => sameCircleFlat D w p q) with
            | none =>
                have hpp : sameCircleFlat D w p p = true :=
                  (h_mem_CSet w p p).mp (h_CSet_mem_self w p)
                exact False.elim ((List.find?_eq_none.mp hfnd) p (List.mem_range.mpr hp) hpp)
            | some r₀ => exact ⟨r₀, rfl⟩
          rcases h_ex with ⟨r₀, hr₀_eq⟩
          have hrep_eq : repOf w p = r₀ := by
            dsimp only [repOf]; rw [hr₀_eq]; rfl
          have hr₀_lt : r₀ < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hr₀_eq)
          have hpr₀ : r₀ ∈ CSet w p :=
            (h_mem_CSet w p r₀).mpr (List.find?_some hr₀_eq)
          have hC_eq : CSet w r₀ = CSet w p := (h_CSet_symm_eq w p r₀ hp hr₀_lt hpr₀).symm
          have h_fnd_congr : ∀ q₁ q₂ : ℕ, CSet w q₁ = CSet w q₂ →
              (List.range (4 * n)).find? (fun q => sameCircleFlat D w q₁ q) =
                (List.range (4 * n)).find? (fun q => sameCircleFlat D w q₂ q) := by
            intro q₁ q₂ hC
            have hfn : (fun q => sameCircleFlat D w q₁ q) = (fun q => sameCircleFlat D w q₂ q) := by
              funext q
              apply Bool.eq_iff_iff.mpr
              rw [← h_mem_CSet, ← h_mem_CSet, hC]
            rw [hfn]
          have hr₀_in_reps : r₀ ∈ circleRepsFlat D w := by
            unfold circleRepsFlat
            dsimp only
            rw [List.mem_filter]
            refine ⟨List.mem_range.mpr hr₀_lt, ?_⟩
            rw [beq_iff_eq]
            change (List.range (4 * n)).find? (fun q => sameCircleFlat D w r₀ q) = some r₀
            rw [h_fnd_congr r₀ p hC_eq, hr₀_eq]
          rw [hrep_eq]
          refine ⟨hr₀_in_reps, hr₀_lt, hC_eq, ?_⟩
          intro u hu
          constructor
          · intro hu_in
            unfold circleRepsFlat at hu
            rcases List.mem_filter.mp hu with ⟨hu_r, hu_fnd⟩
            have hu_lt : u < 4 * n := List.mem_range.mp hu_r
            rw [beq_iff_eq] at hu_fnd
            change (List.range (4 * n)).find? (fun q => sameCircleFlat D w u q) = some u at hu_fnd
            have hCu : CSet w u = CSet w p := (h_CSet_symm_eq w p u hp hu_lt hu_in).symm
            rw [h_fnd_congr u p hCu, hr₀_eq] at hu_fnd
            exact Option.some.inj hu_fnd.symm
          · rintro rfl
            rw [← hC_eq]
            exact h_CSet_mem_self w _

        
        let p₀ := 4 * r
        let p₁ := 4 * r + 1
        let p₂ := 4 * r + 2
        let p₃ := 4 * r + 3
        have hp₀_lt : p₀ < 4 * n := by omega
        have hp₁_lt : p₁ < 4 * n := by omega
        have hp₂_lt : p₂ < 4 * n := by omega
        have hp₃_lt : p₃ < 4 * n := by omega

        have hv'_r_true : v'.getD r false = true := by
          dsimp only [v']
          have h_get : ∀ (w : List Bool) (k : ℕ), k < w.length → (w.set k true).getD k false = true := by
            intro w
            induction w with
            | nil => intro k hk; simp at hk
            | cons b tl ih =>
                intro k hk
                cases k with
                | zero => rfl
                | succ k => exact ih k (Nat.lt_of_succ_lt_succ hk)
          exact h_get v r (by omega)

        have hv'_ne_r : ∀ k : ℕ, k ≠ r → v'.getD k false = v.getD k false := by
          intro k hk
          dsimp only [v']
          have h_ne : ∀ (w : List Bool) (i j : ℕ), i ≠ j →
              (w.set i true).getD j false = w.getD j false := by
            intro w
            induction w with
            | nil => intro _ _ _; rfl
            | cons b tl ih =>
                intro i j hij
                cases i with
                | zero => cases j with | zero => exact False.elim (hij rfl) | succ _ => rfl
                | succ i => cases j with | zero => rfl | succ j =>
                    exact ih i j (fun h => hij (congrArg Nat.succ h))
          exact h_ne v r k (Ne.symm hk)

        have h_res_v_p₀ : sigmaResFlat v p₀ = p₁ := by
          unfold sigmaResFlat; dsimp only [p₀, p₁]
          have h1 : (4 * r) / 4 = r := by omega
          have h2 : (4 * r) % 4 = 0 := by omega
          rw [h1, h2, hvr]; rfl
        have h_res_v_p₂ : sigmaResFlat v p₂ = p₃ := by
          unfold sigmaResFlat; dsimp only [p₂, p₃]
          have h1 : (4 * r + 2) / 4 = r := by omega
          have h2 : (4 * r + 2) % 4 = 2 := by omega
          rw [h1, h2, hvr]; rfl
        have h_res_v'_p₀ : sigmaResFlat v' p₀ = p₃ := by
          unfold sigmaResFlat; dsimp only [p₀, p₃]
          have h1 : (4 * r) / 4 = r := by omega
          have h2 : (4 * r) % 4 = 0 := by omega
          rw [h1, h2, hv'_r_true]; rfl
        have h_res_v'_p₁ : sigmaResFlat v' p₁ = p₂ := by
          unfold sigmaResFlat; dsimp only [p₁, p₂]
          have h1 : (4 * r + 1) / 4 = r := by omega
          have h2 : (4 * r + 1) % 4 = 1 := by omega
          rw [h1, h2, hv'_r_true]; rfl

        let S_act : Finset ℕ := CSet v p₀ ∪ CSet v p₂
        let T_act : Finset ℕ := CSet v' p₀ ∪ CSet v' p₁

        have h_4ports_in_S : p₀ ∈ S_act ∧ p₁ ∈ S_act ∧ p₂ ∈ S_act ∧ p₃ ∈ S_act := by
          have hcl₀ := (h_closed_iff v (CSet v p₀)).mp (by rw [h_CSet_fixed v p₀ hp₀_lt])
          have hcl₂ := (h_closed_iff v (CSet v p₂)).mp (by rw [h_CSet_fixed v p₂ hp₂_lt])
          have hp₁_in : p₁ ∈ CSet v p₀ := by
            rw [← h_res_v_p₀]; exact (hcl₀ p₀ (h_CSet_mem_self v p₀)).2
          have hp₃_in : p₃ ∈ CSet v p₂ := by
            rw [← h_res_v_p₂]; exact (hcl₂ p₂ (h_CSet_mem_self v p₂)).2
          exact ⟨Finset.mem_union_left _ (h_CSet_mem_self v p₀),
            Finset.mem_union_left _ hp₁_in,
            Finset.mem_union_right _ (h_CSet_mem_self v p₂),
            Finset.mem_union_right _ hp₃_in⟩

        have h_4ports_in_T : p₀ ∈ T_act ∧ p₁ ∈ T_act ∧ p₂ ∈ T_act ∧ p₃ ∈ T_act := by
          have hcl₀ := (h_closed_iff v' (CSet v' p₀)).mp (by rw [h_CSet_fixed v' p₀ hp₀_lt])
          have hcl₁ := (h_closed_iff v' (CSet v' p₁)).mp (by rw [h_CSet_fixed v' p₁ hp₁_lt])
          have hp₃_in : p₃ ∈ CSet v' p₀ := by
            rw [← h_res_v'_p₀]; exact (hcl₀ p₀ (h_CSet_mem_self v' p₀)).2
          have hp₂_in : p₂ ∈ CSet v' p₁ := by
            rw [← h_res_v'_p₁]; exact (hcl₁ p₁ (h_CSet_mem_self v' p₁)).2
          exact ⟨Finset.mem_union_left _ (h_CSet_mem_self v' p₀),
            Finset.mem_union_right _ (h_CSet_mem_self v' p₁),
            Finset.mem_union_right _ hp₂_in,
            Finset.mem_union_left _ hp₃_in⟩

        have h_res_on_r : ∀ (w : List Bool) (x : ℕ), x / 4 = r →
            sigmaResFlat w x = p₀ ∨ sigmaResFlat w x = p₁ ∨
            sigmaResFlat w x = p₂ ∨ sigmaResFlat w x = p₃ := by
          intro w x hx
          unfold sigmaResFlat
          dsimp only [p₀, p₁, p₂, p₃]
          rw [hx]
          have hj : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
          cases w.getD r false <;>
          · rcases hj with h | h | h | h <;> simp [h]

        have h_res_off_r : ∀ x : ℕ, x / 4 ≠ r → sigmaResFlat v' x = sigmaResFlat v x := by
          intro x hx
          unfold sigmaResFlat
          dsimp only
          rw [hv'_ne_r (x / 4) hx]

        have h_T_eq_S : T_act = S_act := by
          have hS_cl_v' : stepFin v' S_act ⊆ S_act := by
            rw [h_closed_iff]
            intro x hx
            have hcl₀ := (h_closed_iff v (CSet v p₀)).mp (by rw [h_CSet_fixed v p₀ hp₀_lt])
            have hcl₂ := (h_closed_iff v (CSet v p₂)).mp (by rw [h_CSet_fixed v p₂ hp₂_lt])
            have harc : sigmaArcFlat D x ∈ S_act := by
              rcases Finset.mem_union.mp hx with hx₀ | hx₂
              · exact Finset.mem_union_left _ (hcl₀ x hx₀).1
              · exact Finset.mem_union_right _ (hcl₂ x hx₂).1
            refine ⟨harc, ?_⟩
            by_cases hxr : x / 4 = r
            · rcases h_res_on_r v' x hxr with h | h | h | h <;> rw [h]
              · exact h_4ports_in_S.1
              · exact h_4ports_in_S.2.1
              · exact h_4ports_in_S.2.2.1
              · exact h_4ports_in_S.2.2.2
            · rw [h_res_off_r x hxr]
              rcases Finset.mem_union.mp hx with hx₀ | hx₂
              · exact Finset.mem_union_left _ (hcl₀ x hx₀).2
              · exact Finset.mem_union_right _ (hcl₂ x hx₂).2
          have hT_cl_v : stepFin v T_act ⊆ T_act := by
            rw [h_closed_iff]
            intro x hx
            have hcl₀ := (h_closed_iff v' (CSet v' p₀)).mp (by rw [h_CSet_fixed v' p₀ hp₀_lt])
            have hcl₁ := (h_closed_iff v' (CSet v' p₁)).mp (by rw [h_CSet_fixed v' p₁ hp₁_lt])
            have harc : sigmaArcFlat D x ∈ T_act := by
              rcases Finset.mem_union.mp hx with hx₀ | hx₁
              · exact Finset.mem_union_left _ (hcl₀ x hx₀).1
              · exact Finset.mem_union_right _ (hcl₁ x hx₁).1
            refine ⟨harc, ?_⟩
            by_cases hxr : x / 4 = r
            · rcases h_res_on_r v x hxr with h | h | h | h <;> rw [h]
              · exact h_4ports_in_T.1
              · exact h_4ports_in_T.2.1
              · exact h_4ports_in_T.2.2.1
              · exact h_4ports_in_T.2.2.2
            · rw [← h_res_off_r x hxr]
              rcases Finset.mem_union.mp hx with hx₀ | hx₁
              · exact Finset.mem_union_left _ (hcl₀ x hx₀).2
              · exact Finset.mem_union_right _ (hcl₁ x hx₁).2
          have hTS : T_act ⊆ S_act :=
            Finset.union_subset (h_lfp v' p₀ S_act h_4ports_in_S.1 hS_cl_v')
              (h_lfp v' p₁ S_act h_4ports_in_S.2.1 hS_cl_v')
          have hST : S_act ⊆ T_act :=
            Finset.union_subset (h_lfp v p₀ T_act h_4ports_in_T.1 hT_cl_v)
              (h_lfp v p₂ T_act h_4ports_in_T.2.2.1 hT_cl_v)
          exact le_antisymm hTS hST

        have h_inact_CSet_eq : ∀ q < 4 * n, q ∉ S_act → CSet v' q = CSet v q := by
          intro q hq_lt hq_nin
          have h_disj_v : ∀ x ∈ CSet v q, x / 4 ≠ r := by
            intro x hx hxr
            have hx_lt : x < 4 * n := Finset.mem_range.mp (h_CSet_sub_range v q hq_lt hx)
            have hCx : CSet v q = CSet v x := h_CSet_symm_eq v q x hq_lt hx_lt hx
            have h_rem : x = p₀ ∨ x = p₁ ∨ x = p₂ ∨ x = p₃ := by dsimp only [p₀, p₁, p₂, p₃]; omega
            have hx_S : x ∈ S_act := by
              rcases h_rem with rfl | rfl | rfl | rfl
              · exact h_4ports_in_S.1
              · exact h_4ports_in_S.2.1
              · exact h_4ports_in_S.2.2.1
              · exact h_4ports_in_S.2.2.2
            rcases Finset.mem_union.mp hx_S with hx₀ | hx₂
            · have hC₀ := h_CSet_symm_eq v p₀ x hp₀_lt hx_lt hx₀
              apply hq_nin
              rw [Finset.mem_union]
              left
              rw [hC₀, ← hCx]
              exact h_CSet_mem_self v q
            · have hC₂ := h_CSet_symm_eq v p₂ x hp₂_lt hx_lt hx₂
              apply hq_nin
              rw [Finset.mem_union]
              right
              rw [hC₂, ← hCx]
              exact h_CSet_mem_self v q
          have hv_cl_v' : stepFin v' (CSet v q) ⊆ CSet v q := by
            rw [h_closed_iff]
            intro x hx
            have hcl := (h_closed_iff v (CSet v q)).mp (by rw [h_CSet_fixed v q hq_lt])
            rw [h_res_off_r x (h_disj_v x hx)]
            exact hcl x hx
          have h_v'_sub_v : CSet v' q ⊆ CSet v q := h_lfp v' q (CSet v q) (h_CSet_mem_self v q) hv_cl_v'
          have hv'_cl_v : stepFin v (CSet v' q) ⊆ CSet v' q := by
            rw [h_closed_iff]
            intro x hx
            have hcl := (h_closed_iff v' (CSet v' q)).mp (by rw [h_CSet_fixed v' q hq_lt])
            rw [← h_res_off_r x (h_disj_v x (h_v'_sub_v hx))]
            exact hcl x hx
          have h_v_sub_v' : CSet v q ⊆ CSet v' q := h_lfp v q (CSet v' q) (h_CSet_mem_self v' q) hv'_cl_v
          exact le_antisymm h_v'_sub_v h_v_sub_v'

        
        have h_filter_split_sum : ∀ (xs : List ℕ) (B : ℕ → Bool) (Φ : ℕ → ℤ),
            (xs.map Φ).sum = ((xs.filter B).map Φ).sum + ((xs.filter (fun x => !B x)).map Φ).sum := by
          intro xs B Φ
          induction xs with
          | nil => simp
          | cons x tl ih =>
              simp only [List.map_cons, List.sum_cons, List.filter_cons]
              cases B x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                List.map_cons, List.sum_cons, ih] <;> omega

        have h_filter_split_len : ∀ (xs : List ℕ) (B : ℕ → Bool),
            xs.length = (xs.filter B).length + (xs.filter (fun x => !B x)).length := by
          intro xs B
          induction xs with
          | nil => simp
          | cons x tl ih =>
              simp only [List.length_cons, List.filter_cons]
              cases B x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                List.length_cons, ih] <;> omega

        let isAct : ℕ → Bool := fun u => decide (u ∈ S_act)
        let reps_act := (circleRepsFlat D v).filter isAct
        let reps_inact := (circleRepsFlat D v).filter (fun u => !isAct u)
        let reps'_act := (circleRepsFlat D v').filter isAct
        let reps'_inact := (circleRepsFlat D v').filter (fun u => !isAct u)

        have h_reps_inact_eq : reps'_inact = reps_inact := by
          dsimp only [reps'_inact, reps_inact]
          unfold circleRepsFlat
          dsimp only
          rw [List.filter_filter, List.filter_filter]
          apply List.filter_congr
          intro u hu_r
          have hu_lt : u < 4 * n := List.mem_range.mp hu_r
          by_cases hu_S : u ∈ S_act
          · have his : isAct u = true := decide_eq_true hu_S
            simp [his]
          · have his : isAct u = false := decide_eq_false hu_S
            simp only [his, Bool.not_false, Bool.true_and]
            have hCu := h_inact_CSet_eq u hu_lt hu_S
            have hfn : (fun q => sameCircleFlat D v' u q) = (fun q => sameCircleFlat D v u q) := by
              funext q
              apply Bool.eq_iff_iff.mpr
              rw [← h_mem_CSet, ← h_mem_CSet, hCu]
            rw [hfn]

        have h_act_len_step : (reps'_act.length : ℤ) =
            (reps_act.length : ℤ) + (if sameCircleFlat D v p₀ p₂ then 1 else -1) := by
          have h_tot := hStepCount hn v r hv_len hr hvr
          have hl1 := h_filter_split_len (circleRepsFlat D v) isAct
          have hl2 := h_filter_split_len (circleRepsFlat D v') isAct
          change (circleRepsFlat D v).length = reps_act.length + reps_inact.length at hl1
          change (circleRepsFlat D v').length = reps'_act.length + reps'_inact.length at hl2
          change ((circleRepsFlat D v').length : ℤ) =
            ((circleRepsFlat D v).length : ℤ) +
              (if sameCircleFlat D v p₀ p₂ = true then 1 else -1) at h_tot
          rw [hl1, hl2, h_reps_inact_eq] at h_tot
          omega

        
        have h_nodup_1 : ∀ (xs : List ℕ) (a : ℕ),
            xs.Nodup → a ∈ xs → (∀ u ∈ xs, u = a) → xs = [a] := by
          intro xs a hnd ha hall
          rcases xs with _ | ⟨x, _ | ⟨y, tl⟩⟩
          · cases ha
          · rw [hall x (by simp)]
          · rw [List.nodup_cons] at hnd
            have hx : x = a := hall x (by simp)
            have hy : y = a := hall y (by simp)
            subst hx hy
            exact False.elim (hnd.1 (by simp))

        have h_nodup_2 : ∀ (xs : List ℕ) (a b : ℕ) (Φ : ℕ → ℤ),
            xs.Nodup → a ≠ b → a ∈ xs → b ∈ xs → (∀ u ∈ xs, u = a ∨ u = b) →
            xs.length = 2 ∧ (xs.map Φ).sum = Φ a + Φ b := by
          intro xs a b Φ hnd hab ha hb hall
          rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨w, tl⟩⟩⟩
          · cases ha
          · simp only [List.mem_singleton] at ha hb
            subst ha
            exact False.elim (hab hb.symm)
          · rw [List.nodup_cons] at hnd
            have hxy : x ≠ y := fun h => hnd.1 (by simp [h])
            rcases hall x (by simp) with rfl | rfl <;>
            rcases hall y (by simp) with rfl | rfl
            · exact False.elim (hxy rfl)
            · simp
            · simp; omega
            · exact False.elim (hxy rfl)
          · rw [List.nodup_cons] at hnd
            rcases hnd with ⟨hx_nin, hnd2⟩
            rw [List.nodup_cons] at hnd2
            rcases hnd2 with ⟨hy_nin, _⟩
            have hxy : x ≠ y := fun h => hx_nin (by simp [h])
            have hxw : x ≠ w := fun h => hx_nin (by simp [h])
            have hyw : y ≠ w := fun h => hy_nin (by simp [h])
            rcases hall x (by simp) with rfl | rfl <;>
            rcases hall y (by simp) with rfl | rfl <;>
            rcases hall w (by simp) with rfl | rfl <;>
            first | exact False.elim (hxy rfl) | exact False.elim (hxw rfl) | exact False.elim (hyw rfl)

        
        have h_setLbl_getD : ∀ (C : List ℕ) (β : Bool) (h : List Bool) (q : ℕ),
            q < 4 * n →
            (setCircleLabelFlat n C β h).getD q false =
              if C.contains q then β else h.getD q false := by
          intro C β h q hq
          unfold setCircleLabelFlat
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq]
          rfl

        let wt : Bool → ℤ := fun b => if b then 1 else -1
        let r₀_v := repOf v p₀
        let r₂_v := repOf v p₂
        let r₀_v' := repOf v' p₀
        let r₁_v' := repOf v' p₁

        have hr₀_v := h_repOf_props v p₀ hp₀_lt
        have hr₂_v := h_repOf_props v p₂ hp₂_lt
        have hr₀_v' := h_repOf_props v' p₀ hp₀_lt
        have hr₁_v' := h_repOf_props v' p₁ hp₁_lt

        have hr₀_v_act : r₀_v ∈ reps_act := by
          dsimp only [reps_act, isAct]
          rw [List.mem_filter]
          refine ⟨hr₀_v.1, decide_eq_true (Finset.mem_union_left _ ?_)⟩
          rw [← hr₀_v.2.2.1]; exact h_CSet_mem_self v r₀_v
        have hr₂_v_act : r₂_v ∈ reps_act := by
          dsimp only [reps_act, isAct]
          rw [List.mem_filter]
          refine ⟨hr₂_v.1, decide_eq_true (Finset.mem_union_right _ ?_)⟩
          rw [← hr₂_v.2.2.1]; exact h_CSet_mem_self v r₂_v
        have h_reps_act_sub : ∀ u ∈ reps_act, u = r₀_v ∨ u = r₂_v := by
          intro u hu
          rcases List.mem_filter.mp hu with ⟨hu_reps, hu_act⟩
          rcases Finset.mem_union.mp (of_decide_eq_true hu_act) with hu₀ | hu₂
          · exact Or.inl ((hr₀_v.2.2.2 u hu_reps).mp hu₀)
          · exact Or.inr ((hr₂_v.2.2.2 u hu_reps).mp hu₂)

        have hr₀_v'_act : r₀_v' ∈ reps'_act := by
          dsimp only [reps'_act, isAct]
          rw [List.mem_filter, ← h_T_eq_S]
          refine ⟨hr₀_v'.1, decide_eq_true (Finset.mem_union_left _ ?_)⟩
          rw [← hr₀_v'.2.2.1]; exact h_CSet_mem_self v' r₀_v'
        have hr₁_v'_act : r₁_v' ∈ reps'_act := by
          dsimp only [reps'_act, isAct]
          rw [List.mem_filter, ← h_T_eq_S]
          refine ⟨hr₁_v'.1, decide_eq_true (Finset.mem_union_right _ ?_)⟩
          rw [← hr₁_v'.2.2.1]; exact h_CSet_mem_self v' r₁_v'
        have h_reps'_act_sub : ∀ u ∈ reps'_act, u = r₀_v' ∨ u = r₁_v' := by
          intro u hu
          rcases List.mem_filter.mp hu with ⟨hu_reps, hu_act⟩
          have hu_T : u ∈ T_act := by rw [h_T_eq_S]; exact of_decide_eq_true hu_act
          rcases Finset.mem_union.mp hu_T with hu₀ | hu₁
          · exact Or.inl ((hr₀_v'.2.2.2 u hu_reps).mp hu₀)
          · exact Or.inr ((hr₁_v'.2.2.2 u hu_reps).mp hu₁)

        have h_reps_act_nd : reps_act.Nodup :=
          (List.Nodup.filter _ List.nodup_range).filter _
        have h_reps'_act_nd : reps'_act.Nodup :=
          (List.Nodup.filter _ List.nodup_range).filter _

        have hf₀_r₀ : f₀.getD r₀_v false = f₀.getD p₀ false := by
          apply h_f₀_const p₀ hp₀_lt r₀_v
          rw [← hr₀_v.2.2.1]; exact h_CSet_mem_self v r₀_v
        have hf₀_r₂ : f₀.getD r₂_v false = f₀.getD p₂ false := by
          apply h_f₀_const p₂ hp₂_lt r₂_v
          rw [← hr₂_v.2.2.1]; exact h_CSet_mem_self v r₂_v

        
        have h_inact_not_c0 : ∀ u ∈ reps_inact,
            u < 4 * n ∧ (circleOfFlat D v' p₀).contains u = false ∧
              (circleOfFlat D v' p₁).contains u = false := by
          intro u hu
          rcases List.mem_filter.mp hu with ⟨hu_reps, hu_not_act⟩
          have hu_lt : u < 4 * n := List.mem_range.mp (List.mem_filter.mp hu_reps).1
          have hu_nin_S : u ∉ S_act := by
            intro hin
            have ht : isAct u = true := decide_eq_true hin
            rw [ht] at hu_not_act; cases hu_not_act
          have hu_nin_T : u ∉ T_act := by rw [h_T_eq_S]; exact hu_nin_S
          refine ⟨hu_lt, ?_, ?_⟩
          · rw [Bool.eq_false_iff]
            intro hc
            have hin : u ∈ CSet v' p₀ := (h_mem_CSet v' p₀ u).mpr (by simpa [sameCircleFlat] using hc)
            exact hu_nin_T (Finset.mem_union_left _ hin)
          · rw [Bool.eq_false_iff]
            intro hc
            have hin : u ∈ CSet v' p₁ := (h_mem_CSet v' p₁ u).mpr (by simpa [sameCircleFlat] using hc)
            exact hu_nin_T (Finset.mem_union_right _ hin)

        
        have h_p_step : leePGrading D (v, f₀) - 1 ≤ leePGrading D (g'.1, f') ∧ g'.1 = v' := by
          rcases h_edge_target_cases (v, f₀) (g'.1, f') r hvr hr_ne with
            ⟨hsc_f, hg'_eq⟩ | ⟨hsc_t, hb0_t, hg'_eq⟩ | ⟨hsc_t, hb0_f, hg'_eq⟩
          · 
            have hg'1 : g'.1 = v' := congrArg Prod.fst hg'_eq
            have hf'_eq : f' = setCircleLabelFlat n (circleOfFlat D v' p₀)
                (f₀.getD p₀ false == f₀.getD p₂ false) f₀ := congrArg Prod.snd hg'_eq
            refine ⟨?_, hg'1⟩
            rw [hg'1]
            have hr_ne_v : r₀_v ≠ r₂_v := by
              intro heq
              have hp₂_in_0 : p₂ ∈ CSet v p₀ := by
                rw [← hr₀_v.2.2.1]
                change p₂ ∈ CSet v r₀_v
                rw [heq]
                change p₂ ∈ CSet v (repOf v p₂)
                rw [hr₂_v.2.2.1]
                exact h_CSet_mem_self v p₂
              have hsc := (h_mem_CSet v p₀ p₂).mp hp₂_in_0
              rw [hsc] at hsc_f; cases hsc_f
            obtain ⟨h_len_act_v, h_sum_act_v⟩ := h_nodup_2 reps_act r₀_v r₂_v
              (fun p => wt (f₀.getD p false)) h_reps_act_nd hr_ne_v
              hr₀_v_act hr₂_v_act h_reps_act_sub
            rw [hsc_f, if_neg Bool.false_ne_true, h_len_act_v] at h_act_len_step
            have h_len_act_v' : reps'_act.length = 1 := by omega
            have hr'_eq : r₀_v' = r₁_v' := by
              by_contra hne'
              have ⟨hl2, _⟩ := h_nodup_2 reps'_act r₀_v' r₁_v' (fun _ => 0)
                h_reps'_act_nd hne' hr₀_v'_act hr₁_v'_act h_reps'_act_sub
              omega
            have h_reps'_1 : reps'_act = [r₀_v'] :=
              h_nodup_1 reps'_act r₀_v' h_reps'_act_nd hr₀_v'_act (by
                intro u hu
                rcases h_reps'_act_sub u hu with rfl | rfl
                · rfl
                · exact hr'_eq.symm)
            have hf'_r₀ : f'.getD r₀_v' false = (f₀.getD p₀ false == f₀.getD p₂ false) := by
              rw [hf'_eq, h_setLbl_getD _ _ _ r₀_v' hr₀_v'.2.1]
              have hc_t : (circleOfFlat D v' p₀).contains r₀_v' = true := by
                have hin : r₀_v' ∈ CSet v' p₀ := by
                  rw [← hr₀_v'.2.2.1]; exact h_CSet_mem_self v' r₀_v'
                exact (h_mem_CSet v' p₀ r₀_v').mp hin
              rw [hc_t, if_pos rfl]
            have h_inact_sum_eq :
                (reps'_inact.map (fun p => wt (f'.getD p false))).sum =
                  (reps_inact.map (fun p => wt (f₀.getD p false))).sum := by
              rw [h_reps_inact_eq]
              congr 1
              apply List.map_congr_left
              intro u hu
              rcases h_inact_not_c0 u hu with ⟨hu_lt, hc0_f, _⟩
              rw [hf'_eq, h_setLbl_getD _ _ _ u hu_lt, hc0_f]
              simp
            unfold leePGrading
            dsimp only
            rw [h_filter_split_sum (circleRepsFlat D v) isAct,
              h_filter_split_sum (circleRepsFlat D v') isAct]
            change (reps_act.map (fun p => wt (f₀.getD p false))).sum +
                (reps_inact.map (fun p => wt (f₀.getD p false))).sum - 1 ≤
              (reps'_act.map (fun p => wt (f'.getD p false))).sum +
                (reps'_inact.map (fun p => wt (f'.getD p false))).sum
            rw [h_sum_act_v, h_reps'_1, h_inact_sum_eq]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              hf₀_r₀, hf₀_r₂, hf'_r₀, wt]
            cases f₀.getD p₀ false <;> cases f₀.getD p₂ false <;> simp <;> omega

          · 
            have hr_eq_v : r₀_v = r₂_v := by
              have hp₂_in_0 : p₂ ∈ CSet v p₀ := (h_mem_CSet v p₀ p₂).mpr hsc_t
              have hr₂_in_0 : r₂_v ∈ CSet v p₀ := by
                rw [h_CSet_symm_eq v p₀ p₂ hp₀_lt hp₂_lt hp₂_in_0, ← hr₂_v.2.2.1]
                exact h_CSet_mem_self v r₂_v
              exact ((hr₀_v.2.2.2 r₂_v hr₂_v.1).mp hr₂_in_0).symm
            have h_reps_1 : reps_act = [r₀_v] :=
              h_nodup_1 reps_act r₀_v h_reps_act_nd hr₀_v_act (by
                intro u hu
                rcases h_reps_act_sub u hu with rfl | rfl
                · rfl
                · exact hr_eq_v.symm)
            rw [hsc_t, if_pos rfl, h_reps_1, List.length_singleton] at h_act_len_step
            have hr'_ne : r₀_v' ≠ r₁_v' := by
              intro heq
              have h_1 : reps'_act = [r₀_v'] :=
                h_nodup_1 reps'_act r₀_v' h_reps'_act_nd hr₀_v'_act (by
                  intro u hu
                  rcases h_reps'_act_sub u hu with rfl | rfl
                  · rfl
                  · exact heq.symm)
              rw [h_1, List.length_singleton] at h_act_len_step
              omega
            have hc1_r₀ : (circleOfFlat D v' p₀).contains r₀_v' = true :=
              (h_mem_CSet v' p₀ r₀_v').mp (by rw [← hr₀_v'.2.2.1]; exact h_CSet_mem_self v' r₀_v')
            have hc2_r₁ : (circleOfFlat D v' p₁).contains r₁_v' = true :=
              (h_mem_CSet v' p₁ r₁_v').mp (by rw [← hr₁_v'.2.2.1]; exact h_CSet_mem_self v' r₁_v')
            have hc1_r₁ : (circleOfFlat D v' p₀).contains r₁_v' = false := by
              rw [Bool.eq_false_iff]
              intro hc
              have hin : r₁_v' ∈ CSet v' p₀ := (h_mem_CSet v' p₀ r₁_v').mpr hc
              exact hr'_ne ((hr₀_v'.2.2.2 r₁_v' hr₁_v'.1).mp hin).symm
            rcases hg'_eq with hg'1 | hg'2 <;>
            · have hg'_fst : g'.1 = v' := congrArg Prod.fst (by assumption)
              have hf'_eq := congrArg Prod.snd (by assumption)
              dsimp only at hf'_eq
              refine ⟨?_, hg'_fst⟩
              rw [hg'_fst]
              obtain ⟨_, h_sum_act_v'⟩ := h_nodup_2 reps'_act r₀_v' r₁_v'
                (fun p => wt (f'.getD p false)) h_reps'_act_nd hr'_ne
                hr₀_v'_act hr₁_v'_act h_reps'_act_sub
              have h_inact_sum_eq :
                  (reps'_inact.map (fun p => wt (f'.getD p false))).sum =
                    (reps_inact.map (fun p => wt (f₀.getD p false))).sum := by
                rw [h_reps_inact_eq]
                congr 1
                apply List.map_congr_left
                intro u hu
                rcases h_inact_not_c0 u hu with ⟨hu_lt, hc0_f, hc1_f⟩
                rw [hf'_eq, h_setLbl_getD _ _ _ u hu_lt, hc0_f, if_neg Bool.false_ne_true,
                  h_setLbl_getD _ _ _ u hu_lt, hc1_f, if_neg Bool.false_ne_true]
              unfold leePGrading
              dsimp only
              rw [h_filter_split_sum (circleRepsFlat D v) isAct,
                h_filter_split_sum (circleRepsFlat D v') isAct]
              change (reps_act.map (fun p => wt (f₀.getD p false))).sum +
                  (reps_inact.map (fun p => wt (f₀.getD p false))).sum - 1 ≤
                (reps'_act.map (fun p => wt (f'.getD p false))).sum +
                  (reps'_inact.map (fun p => wt (f'.getD p false))).sum
              rw [h_reps_1, h_sum_act_v', h_inact_sum_eq]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hf₀_r₀]
              dsimp only at hb0_t
              rw [hb0_t, hf'_eq,
                h_setLbl_getD _ _ _ r₀_v' hr₀_v'.2.1, hc1_r₀, if_pos rfl,
                h_setLbl_getD _ _ _ r₁_v' hr₁_v'.2.1, hc1_r₁, if_neg Bool.false_ne_true,
                h_setLbl_getD _ _ _ r₁_v' hr₁_v'.2.1, hc2_r₁, if_pos rfl]
              simp only [wt, Bool.false_eq_true, ↓reduceIte]
              linarith

          · 
            have hr_eq_v : r₀_v = r₂_v := by
              have hp₂_in_0 : p₂ ∈ CSet v p₀ := (h_mem_CSet v p₀ p₂).mpr hsc_t
              have hr₂_in_0 : r₂_v ∈ CSet v p₀ := by
                rw [h_CSet_symm_eq v p₀ p₂ hp₀_lt hp₂_lt hp₂_in_0, ← hr₂_v.2.2.1]
                exact h_CSet_mem_self v r₂_v
              exact ((hr₀_v.2.2.2 r₂_v hr₂_v.1).mp hr₂_in_0).symm
            have h_reps_1 : reps_act = [r₀_v] :=
              h_nodup_1 reps_act r₀_v h_reps_act_nd hr₀_v_act (by
                intro u hu
                rcases h_reps_act_sub u hu with rfl | rfl
                · rfl
                · exact hr_eq_v.symm)
            rw [hsc_t, if_pos rfl, h_reps_1, List.length_singleton] at h_act_len_step
            have hr'_ne : r₀_v' ≠ r₁_v' := by
              intro heq
              have h_1 : reps'_act = [r₀_v'] :=
                h_nodup_1 reps'_act r₀_v' h_reps'_act_nd hr₀_v'_act (by
                  intro u hu
                  rcases h_reps'_act_sub u hu with rfl | rfl
                  · rfl
                  · exact heq.symm)
              rw [h_1, List.length_singleton] at h_act_len_step
              omega
            have hc1_r₀ : (circleOfFlat D v' p₀).contains r₀_v' = true :=
              (h_mem_CSet v' p₀ r₀_v').mp (by rw [← hr₀_v'.2.2.1]; exact h_CSet_mem_self v' r₀_v')
            have hc2_r₁ : (circleOfFlat D v' p₁).contains r₁_v' = true :=
              (h_mem_CSet v' p₁ r₁_v').mp (by rw [← hr₁_v'.2.2.1]; exact h_CSet_mem_self v' r₁_v')
            have hc1_r₁ : (circleOfFlat D v' p₀).contains r₁_v' = false := by
              rw [Bool.eq_false_iff]
              intro hc
              have hin : r₁_v' ∈ CSet v' p₀ := (h_mem_CSet v' p₀ r₁_v').mpr hc
              exact hr'_ne ((hr₀_v'.2.2.2 r₁_v' hr₁_v'.1).mp hin).symm
            rcases hg'_eq with hg'1 | hg'2 <;>
            · have hg'_fst : g'.1 = v' := congrArg Prod.fst (by assumption)
              have hf'_eq := congrArg Prod.snd (by assumption)
              dsimp only at hf'_eq
              refine ⟨?_, hg'_fst⟩
              rw [hg'_fst]
              obtain ⟨_, h_sum_act_v'⟩ := h_nodup_2 reps'_act r₀_v' r₁_v'
                (fun p => wt (f'.getD p false)) h_reps'_act_nd hr'_ne
                hr₀_v'_act hr₁_v'_act h_reps'_act_sub
              have h_inact_sum_eq :
                  (reps'_inact.map (fun p => wt (f'.getD p false))).sum =
                    (reps_inact.map (fun p => wt (f₀.getD p false))).sum := by
                rw [h_reps_inact_eq]
                congr 1
                apply List.map_congr_left
                intro u hu
                rcases h_inact_not_c0 u hu with ⟨hu_lt, hc0_f, hc1_f⟩
                rw [hf'_eq, h_setLbl_getD _ _ _ u hu_lt, hc0_f, if_neg Bool.false_ne_true,
                  h_setLbl_getD _ _ _ u hu_lt, hc1_f, if_neg Bool.false_ne_true]
              unfold leePGrading
              dsimp only
              rw [h_filter_split_sum (circleRepsFlat D v) isAct,
                h_filter_split_sum (circleRepsFlat D v') isAct]
              change (reps_act.map (fun p => wt (f₀.getD p false))).sum +
                  (reps_inact.map (fun p => wt (f₀.getD p false))).sum - 1 ≤
                (reps'_act.map (fun p => wt (f'.getD p false))).sum +
                  (reps'_inact.map (fun p => wt (f'.getD p false))).sum
              rw [h_reps_1, h_sum_act_v', h_inact_sum_eq]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hf₀_r₀]
              dsimp only at hb0_f
              rw [hb0_f, hf'_eq,
                h_setLbl_getD _ _ _ r₀_v' hr₀_v'.2.1, hc1_r₀, if_pos rfl,
                h_setLbl_getD _ _ _ r₁_v' hr₁_v'.2.1, hc1_r₁, if_neg Bool.false_ne_true,
                h_setLbl_getD _ _ _ r₁_v' hr₁_v'.2.1, hc2_r₁, if_pos rfl]
              simp only [wt, Bool.false_eq_true, ↓reduceIte]
              linarith

        
        rcases h_p_step with ⟨hp_ineq, hg'_fst⟩
        have h_hom_step : linkLeeHomGrading L g'.1 = linkLeeHomGrading L g.1 + 1 := by
          unfold linkLeeHomGrading leeHomGrading
          rw [hg'_fst]
          have hcnt := h_set_true_cnt v r (by omega) hvr
          dsimp only [v', v, D] at hcnt ⊢
          omega
        unfold linkLeeQuantumGrading linkLeePGrading at hq_g ⊢
        rw [← hff_eq, h_hom_step]
        dsimp only [v, f₀, f', D] at hp_ineq
        linarith
    have h_sq_and_ext :
        (∀ z : LinkLeeGen → ℚ, linkLeeDiff L (linkLeeDiff L z) = 0) ∧
        (∀ (extP : List ℕ) (κP : ℕ → Bool) (κF : ℕ → Bool) (z : LinkLeeGen → ℚ),
          ExtColorSupported L extP κP κF z →
          ExtColorSupported L extP κP κF (linkLeeDiff L z)) := by
      have h_rat_list_sum_mul : ∀ {α : Type} (c : ℚ) (xs : List α) (f : α → ℚ),
          (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
        intro α c xs f
        induction xs with
        | nil => simp
        | cons hd tl ih => simp [mul_add, ih]

      have h_list_sum_zero : ∀ {α : Type} (xs : List α) (f : α → ℚ),
          (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0 := by
        intro α xs f hzero
        induction xs with
        | nil => rfl
        | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons, hzero hd (by simp), zero_add]
            exact ih (fun x hx => hzero x (by simp [hx]))

      have h_list_sum_apply : ∀ {α : Type} (xs : List α) (f : α → LinkLeeGen → ℚ) (g : LinkLeeGen),
          (xs.map f).sum g = (xs.map (fun x => f x g)).sum := by
        intro α xs f g
        induction xs with
        | nil => rfl
        | cons hd tl ih => simp [ih]

      have h_list_sum_comm : ∀ {α β : Type} (xs : List α) (ys : List β) (F : α → β → ℚ),
          (xs.map (fun x => (ys.map (fun y => F x y)).sum)).sum =
            (ys.map (fun y => (xs.map (fun x => F x y)).sum)).sum := by
        intro α β xs ys F
        induction xs with
        | nil =>
            symm
            exact h_list_sum_zero ys (fun _ => 0) (fun _ _ => rfl)
        | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]

      have h_list_sum_eq_single : ∀ {α : Type} (xs : List α) (x₀ : α) (f : α → ℚ),
          xs.Nodup → x₀ ∈ xs → (∀ x ∈ xs, x ≠ x₀ → f x = 0) →
          (xs.map f).sum = f x₀ := by
        intro α xs x₀ f hnodup hx₀ hzero
        induction xs with
        | nil => cases hx₀
        | cons hd tl ih =>
            rw [List.nodup_cons] at hnodup
            rcases hnodup with ⟨hhd_not_mem, htl_nodup⟩
            simp only [List.map_cons, List.sum_cons]
            by_cases h_eq : x₀ = hd
            · subst h_eq
              have h_tl_zero : (tl.map f).sum = 0 :=
                h_list_sum_zero tl f (fun x hx => hzero x (by simp [hx])
                  (fun heq => hhd_not_mem (heq ▸ hx)))
              rw [h_tl_zero, add_zero]
            · have hx₀_tl : x₀ ∈ tl := by
                rcases List.mem_cons.mp hx₀ with rfl | hmem
                · exact False.elim (h_eq rfl)
                · exact hmem
              rw [hzero hd (by simp) (Ne.symm h_eq), zero_add]
              exact ih htl_nodup hx₀_tl (fun x hx hne => hzero x (by simp [hx]) hne)

      
      by_cases hn0 : L.crossings.length = 0
      · have hD_nil : L.crossings = [] := List.eq_nil_of_length_eq_zero hn0
        have h_diff_zero_all : ∀ u : LinkLeeGen → ℚ, linkLeeDiff L u = 0 := by
          intro u
          funext g'
          simp only [Pi.zero_apply]
          unfold linkLeeDiff
          cases hcont : (allValidLinkLeeGens L).contains g'
          · rfl
          · simp only [↓reduceIte]
            apply h_list_sum_zero
            intro g _
            have h_coeff : linkLeeDiffCoeffInt L g g' = 0 := by
              unfold linkLeeDiffCoeffInt leeDiffCoeffInt
              rw [hD_nil]
              cases (g.2.2 == g'.2.2) <;> cases isValidLeeGen [] (g.1, g.2.1) <;> rfl
            rw [h_coeff]
            simp
        refine ⟨fun z => by rw [h_diff_zero_all], ?_⟩
        intro extP κP κF z _ v' cP cF _ _
        rw [h_diff_zero_all z]
        unfold innerLinkLee
        exact h_list_sum_zero _ _ (fun _ _ => by simp)

      
      have hn : 1 ≤ L.crossings.length := Nat.pos_of_ne_zero hn0
      set D := L.crossings
      set n := D.length
      set f := L.numFree

      let L₀ : CheckerboardLink :=
        { crossings := D
          numFree := 0
          cornerColor := L.cornerColor
          freeRightColor := []
          numSecondComps := 0
          portSurfComp := List.replicate (4 * n) 0
          freeSurfComp := [] }

      have hL₀ : IsValidCheckerboardLink L₀ := by
        rcases hL with ⟨h_or, h_cc_len, _, _, _, h_cb1, h_cb2, _, _, _, _, _⟩
        have h_wf_alt : IsWellFormedDiagram D ∧
            ∀ p < 4 * n, refPortIn D (sigmaArcFlat D p) = !refPortIn D p := by
          rcases h_or with ⟨h_zero, _⟩ | h_ok
          · exact False.elim (hn0 h_zero)
          · exact h_ok
        refine ⟨Or.inr h_wf_alt, h_cc_len, rfl, List.length_replicate, rfl, h_cb1, h_cb2,
          ?_, ?_, ?_, ?_, ?_⟩
        · intro p _
          dsimp only [L₀]
          rw [h_rep_getD_zero, h_rep_getD_zero]
        · intro r _ j _
          dsimp only [L₀]
          rw [h_rep_getD_zero, h_rep_getD_zero]
        · intro α hα
          dsimp only [L₀] at hα ⊢
          rw [(List.mem_replicate.mp hα).2]
        · intro α hα
          cases hα
        · intro α hα
          dsimp only [L₀] at hα ⊢
          have hα0 : α = 0 := Nat.eq_zero_of_le_zero hα
          subst hα0
          simp only [List.append_nil, List.mem_replicate]
          exact ⟨by omega, trivial⟩

      obtain ⟨⟨hLeeNodup, hLeeMem⟩, hPsiCh, hPsiOrth, hHadamard, hPsiDiff⟩ :=
        psi_basis_hadamard_and_diff L₀ hL₀ rfl hn

      have h_sigmaArc_lt : ∀ p < 4 * n, sigmaArcFlat D p < 4 * n := by
        intro p hp
        unfold sigmaArcFlat
        dsimp only
        cases hfnd : (List.range (4 * n)).find?
            (fun q => (q != p) && ((diagramAllArcsFlat D).getD q 0 == (diagramAllArcsFlat D).getD p 0)) with
        | none => exact hp
        | some q => exact List.mem_range.mp (List.mem_of_find?_eq_some hfnd)

      have h_sigmaRes_lt : ∀ (w : List Bool) (p : ℕ), p < 4 * n → sigmaResFlat w p < 4 * n := by
        intro w p hp
        unfold sigmaResFlat
        dsimp only
        have hr_lt : p / 4 < n := by omega
        have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
        cases w.getD (p / 4) false <;>
        · rcases hj with h | h | h | h <;> simp [h] <;> omega

      have h_boolLists_nodup : ∀ k : ℕ, (allBoolLists k).Nodup := by
        intro k
        induction k with
        | zero => simp [allBoolLists]
        | succ k ih =>
            unfold allBoolLists
            rw [List.nodup_append]
            refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
              ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
            intro xs h₁ ys h₂ heq
            rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩
            rcases List.mem_map.mp h₂ with ⟨_, _, rfl⟩
            cases heq

      have h_gens_L₀ : allValidLinkLeeGens L₀ =
          (allValidLeeGens D).map (fun g₀ => (g₀.1, g₀.2, ([] : List Bool))) := by
        unfold allValidLinkLeeGens
        dsimp only [L₀, allBoolLists]
        have h_fm : ∀ xs : List LeeGen,
            xs.flatMap (fun g₀ => [(g₀.1, g₀.2, ([] : List Bool))]) =
              xs.map (fun g₀ => (g₀.1, g₀.2, ([] : List Bool))) := by
          intro xs
          induction xs with
          | nil => rfl
          | cons hd tl ih => simp [ih]
        exact h_fm (allValidLeeGens D)

      have h_L₀_nodup : (allValidLinkLeeGens L₀).Nodup := by
        rw [h_gens_L₀]
        apply hLeeNodup.map
        rintro ⟨v₁, f₁⟩ ⟨v₂, f₂⟩ h
        injection h with hv hrest
        injection hrest with hf _
        subst hv hf
        rfl

      have h_fubini_gens : ∀ F : LinkLeeGen → ℚ,
          ((allValidLinkLeeGens L).map F).sum =
            ((allValidLeeGens D).map (fun g₀ =>
              ((allBoolLists f).map (fun ff => F (g₀.1, g₀.2, ff))).sum)).sum := by
        intro F
        unfold allValidLinkLeeGens
        have h_fm : ∀ xs : List LeeGen,
            ((xs.flatMap (fun g₀ => (allBoolLists f).map (fun ff => (g₀.1, g₀.2, ff)))).map F).sum =
              (xs.map (fun g₀ => ((allBoolLists f).map (fun ff => F (g₀.1, g₀.2, ff))).sum)).sum := by
          intro xs
          induction xs with
          | nil => rfl
          | cons hd tl ih =>
              simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
                List.map_cons, List.sum_cons, ← ih]
              rfl
        exact h_fm (allValidLeeGens D)

      let sliceTo0 : List Bool → (LinkLeeGen → ℚ) → LinkLeeGen → ℚ :=
        fun ff u g₀ => u (g₀.1, g₀.2.1, ff)

      have h_slice_diff : ∀ (u : LinkLeeGen → ℚ) (g'₀ : LeeGen) (ff : List Bool),
          g'₀ ∈ allValidLeeGens D → ff ∈ allBoolLists f →
          linkLeeDiff L u (g'₀.1, g'₀.2, ff) =
            linkLeeDiff L₀ (sliceTo0 ff u) (g'₀.1, g'₀.2, []) := by
        intro u g'₀ ff hg'₀ hff
        have hcont_L : (allValidLinkLeeGens L).contains (g'₀.1, g'₀.2, ff) = true := by
          rw [List.contains_iff_mem]
          unfold allValidLinkLeeGens
          rw [List.mem_flatMap]
          exact ⟨g'₀, hg'₀, List.mem_map.mpr ⟨ff, hff, rfl⟩⟩
        have hcont_L₀ : (allValidLinkLeeGens L₀).contains (g'₀.1, g'₀.2, []) = true := by
          rw [h_gens_L₀, List.contains_iff_mem, List.mem_map]
          exact ⟨g'₀, hg'₀, rfl⟩
        unfold linkLeeDiff
        rw [hcont_L, hcont_L₀]
        simp only [↓reduceIte]
        rw [h_fubini_gens, h_gens_L₀, List.map_map]
        congr 1
        apply List.map_congr_left
        intro g₀ _
        have h_single := h_list_sum_eq_single (allBoolLists f) ff
          (fun ff₁ => u (g₀.1, g₀.2, ff₁) *
            (linkLeeDiffCoeffInt L (g₀.1, g₀.2, ff₁) (g'₀.1, g'₀.2, ff) : ℚ))
          (h_boolLists_nodup f) hff
          (by
            intro ff₁ _ hne
            unfold linkLeeDiffCoeffInt
            have hbeq : (ff₁ == ff) = false := beq_false_of_ne hne
            change u (g₀.1, g₀.2, ff₁) *
              ((if (ff₁ == ff) = true then leeDiffCoeffInt D g₀ g'₀ else 0 : ℤ) : ℚ) = 0
            rw [hbeq]
            simp)
        rw [h_single]
        dsimp only [Function.comp, sliceTo0, linkLeeDiffCoeffInt, L₀, D]
        simp

      have h_diff_L₀_congr : ∀ u₁ u₂ : LinkLeeGen → ℚ,
          (∀ g ∈ allValidLinkLeeGens L₀, u₁ g = u₂ g) →
          linkLeeDiff L₀ u₁ = linkLeeDiff L₀ u₂ := by
        intro u₁ u₂ heq
        funext g'
        unfold linkLeeDiff
        cases (allValidLinkLeeGens L₀).contains g'
        · rfl
        · simp only [↓reduceIte]
          congr 1
          apply List.map_congr_left
          intro g hg
          rw [heq g hg]

      have h_diff0_zero : linkLeeDiff L₀ 0 = 0 := by
        funext g'
        unfold linkLeeDiff
        cases (allValidLinkLeeGens L₀).contains g'
        · rfl
        · simp only [↓reduceIte, Pi.zero_apply, zero_mul]
          exact h_list_sum_zero _ _ (fun _ _ => rfl)

      have h_diff0_add : ∀ u₁ u₂ : LinkLeeGen → ℚ,
          linkLeeDiff L₀ (u₁ + u₂) = linkLeeDiff L₀ u₁ + linkLeeDiff L₀ u₂ := by
        intro u₁ u₂
        funext g'
        simp only [Pi.add_apply]
        unfold linkLeeDiff
        cases (allValidLinkLeeGens L₀).contains g'
        · simp
        · simp only [↓reduceIte]
          have h_fn : (fun g => (u₁ + u₂) g * (linkLeeDiffCoeffInt L₀ g g' : ℚ)) =
              (fun g => u₁ g * (linkLeeDiffCoeffInt L₀ g g' : ℚ) +
                u₂ g * (linkLeeDiffCoeffInt L₀ g g' : ℚ)) := by
            funext g; simp [add_mul]
          rw [h_fn, List.sum_map_add]

      have h_diff0_smul : ∀ (c : ℚ) (u : LinkLeeGen → ℚ),
          linkLeeDiff L₀ (c • u) = c • linkLeeDiff L₀ u := by
        intro c u
        funext g'
        simp only [Pi.smul_apply, smul_eq_mul]
        unfold linkLeeDiff
        cases (allValidLinkLeeGens L₀).contains g'
        · simp
        · simp only [↓reduceIte]
          have h_fn : (fun g => (c • u) g * (linkLeeDiffCoeffInt L₀ g g' : ℚ)) =
              (fun g => c * (u g * (linkLeeDiffCoeffInt L₀ g g' : ℚ))) := by
            funext g; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [h_fn]
          exact h_rat_list_sum_mul c _ _

      have h_diff0_list_sum : ∀ {α : Type} (xs : List α) (k : α → LinkLeeGen → ℚ),
          linkLeeDiff L₀ (xs.map k).sum = (xs.map (fun x => linkLeeDiff L₀ (k x))).sum := by
        intro α xs k
        induction xs with
        | nil => exact h_diff0_zero
        | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [h_diff0_add, ih]

      
      have h_getD_set_eq : ∀ (w : List Bool) (r : ℕ) (b defVal : Bool),
          r < w.length → (w.set r b).getD r defVal = b := by
        intro w
        induction w with
        | nil => intro r _ _ hr; simp at hr
        | cons hd tl ih =>
            intro r b defVal hr
            cases r with
            | zero => rfl
            | succ r => exact ih r b defVal (Nat.lt_of_succ_lt_succ hr)

      have h_getD_set_ne : ∀ (w : List Bool) (r q : ℕ) (b defVal : Bool),
          r ≠ q → (w.set r b).getD q defVal = w.getD q defVal := by
        intro w
        induction w with
        | nil => intro _ _ _ _ _; rfl
        | cons hd tl ih =>
            intro r q b defVal hne
            cases r with
            | zero =>
                cases q with
                | zero => exact False.elim (hne rfl)
                | succ q => rfl
            | succ r =>
                cases q with
                | zero => rfl
                | succ q => exact ih r q b defVal (fun h => hne (congrArg Nat.succ h))

      have h_take_set_gt : ∀ (w : List Bool) (r₁ r₂ : ℕ) (b : Bool),
          r₁ < r₂ → (w.set r₂ b).take r₁ = w.take r₁ := by
        intro w
        induction w with
        | nil => intro _ _ _ _; rfl
        | cons hd tl ih =>
            intro r₁ r₂ b hlt
            cases r₁ with
            | zero => simp
            | succ r₁ =>
                cases r₂ with
                | zero => omega
                | succ r₂ =>
                    simp only [List.set_cons_succ, List.take_succ_cons]
                    rw [ih r₁ r₂ b (Nat.lt_of_succ_lt_succ hlt)]

      have h_take_set_lt_cnt : ∀ (w : List Bool) (r₁ r₂ : ℕ),
          r₁ < r₂ → r₂ ≤ w.length → w.getD r₁ false = false →
          (((w.set r₁ true).take r₂).filter (fun b => b)).length =
            (((w.take r₂).filter (fun b => b)).length) + 1 := by
        intro w
        induction w with
        | nil => intro r₁ r₂ hlt hle _; simp at hle; omega
        | cons hd tl ih =>
            intro r₁ r₂ hlt hle hget
            cases r₂ with
            | zero => omega
            | succ r₂ =>
                cases r₁ with
                | zero =>
                    have hhd : hd = false := hget
                    subst hhd
                    simp [Nat.add_comm]
                | succ r₁ =>
                    simp only [List.set_cons_succ, List.take_succ_cons]
                    cases hd <;>
                    · simp only [List.filter_cons_of_pos, List.filter_cons_of_neg, List.length_cons,
                        Bool.false_eq_true, not_false_eq_true]
                      have h_ih := ih r₁ r₂ (Nat.lt_of_succ_lt_succ hlt)
                        (Nat.le_of_succ_le_succ hle) hget
                      omega

      have h_koszul_gt : ∀ (v : List Bool) (r₁ r₂ : ℕ),
          r₁ < r₂ → koszulSignInt (v.set r₂ true) r₁ = koszulSignInt v r₁ := by
        intro v r₁ r₂ hlt
        unfold koszulSignInt
        rw [h_take_set_gt v r₁ r₂ true hlt]

      have h_koszul_lt : ∀ (v : List Bool) (r₁ r₂ : ℕ),
          r₁ < r₂ → r₂ ≤ v.length → v.getD r₁ false = false →
          (koszulSignInt (v.set r₁ true) r₂ : ℚ) = -(koszulSignInt v r₂ : ℚ) := by
        intro v r₁ r₂ hlt hle hget
        unfold koszulSignInt
        dsimp only
        rw [h_take_set_lt_cnt v r₁ r₂ hlt hle hget]
        set k := ((v.take r₂).filter (fun b => b)).length
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 = 1 := by omega
          have hb0 : (k % 2 == 0) = true := beq_iff_eq.mpr hk
          have hb1 : ((k + 1) % 2 == 0) = false := by rw [hk1]; rfl
          rw [hb0, hb1]
          norm_num
        · have hk1 : (k + 1) % 2 = 0 := by omega
          have hb0 : (k % 2 == 0) = false := beq_false_of_ne hk
          have hb1 : ((k + 1) % 2 == 0) = true := beq_iff_eq.mpr hk1
          rw [hb0, hb1]
          norm_num

      
      have h_mem_dedupNat : ∀ (xs : List ℕ) (y : ℕ), y ∈ dedupNat xs ↔ y ∈ xs := by
        intro xs y
        induction xs with
        | nil => simp [dedupNat]
        | cons x tl ih =>
            unfold dedupNat
            dsimp only
            cases hcont : (dedupNat tl).contains x
            · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
            · simp only [↓reduceIte, List.mem_cons]
              constructor
              · intro hy; exact Or.inr (ih.mp hy)
              · rintro (rfl | hy)
                · exact List.contains_iff_mem.mp hcont
                · exact ih.mpr hy

      
      have h_disj_color_sameCircle : ∀ (v κ : List Bool) (r_a r_b : ℕ),
          isValidLeeGen D (v, κ) = true →
          r_a < n → r_b < n →
          v.getD r_a false = false →
          κ.getD (4 * r_a) false = κ.getD (4 * r_a + 2) false →
          κ.getD (4 * r_a) false ≠ κ.getD (4 * r_b) false →
          sameCircleFlat D (v.set r_a true) (4 * r_b) (4 * r_b + 2) =
            sameCircleFlat D v (4 * r_b) (4 * r_b + 2) := by
        intro v κ r_a r_b hv_val hra hrb hv_ra hκ_ra hκ_ne
        have hv_all : ∀ p < 4 * n,
            κ.getD (sigmaArcFlat D p) false = κ.getD p false ∧
            κ.getD (sigmaResFlat v p) false = κ.getD p false := by
          intro p hp
          unfold isValidLeeGen at hv_val
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hv_val
          exact hv_val.2 p (List.mem_range.mpr hp)
        set c_a := κ.getD (4 * r_a) false
        set c_b := κ.getD (4 * r_b) false
        have h_all_ra : ∀ q < 4 * n, q / 4 = r_a → κ.getD q false = c_a := by
          intro q hq hdiv
          have hrem : q = 4 * r_a ∨ q = 4 * r_a + 1 ∨ q = 4 * r_a + 2 ∨ q = 4 * r_a + 3 := by omega
          rcases hrem with rfl | rfl | rfl | rfl
          · rfl
          · have hs : sigmaResFlat v (4 * r_a) = 4 * r_a + 1 := by
              unfold sigmaResFlat
              dsimp only
              have h1 : (4 * r_a) / 4 = r_a := by omega
              have h2 : (4 * r_a) % 4 = 0 := by omega
              rw [h1, h2, hv_ra]
              rfl
            have hstep := (hv_all (4 * r_a) (by omega)).2
            rw [hs] at hstep
            exact hstep
          · exact hκ_ra.symm
          · have hs : sigmaResFlat v (4 * r_a + 2) = 4 * r_a + 3 := by
              unfold sigmaResFlat
              dsimp only
              have h1 : (4 * r_a + 2) / 4 = r_a := by omega
              have h2 : (4 * r_a + 2) % 4 = 2 := by omega
              rw [h1, h2, hv_ra]
              rfl
            have hstep := (hv_all (4 * r_a + 2) (by omega)).2
            rw [hs] at hstep
            exact hstep.trans hκ_ra.symm
        have h_walk : ∀ k : ℕ,
            let L_k := ((leeStepPortFlat D v)^[k]) [4 * r_b]
            (∀ q ∈ L_k, q < 4 * n ∧ κ.getD q false = c_b) ∧
            ((leeStepPortFlat D (v.set r_a true))^[k]) [4 * r_b] = L_k := by
          intro k
          induction k with
          | zero =>
              dsimp only [Function.iterate_zero, id_eq]
              refine ⟨?_, rfl⟩
              intro q hq
              rw [List.mem_singleton] at hq
              subst hq
              exact ⟨by omega, rfl⟩
          | succ k ih =>
              rcases ih with ⟨ih_mem, ih_eq⟩
              simp only [Function.iterate_succ_apply']
              set L_k := ((leeStepPortFlat D v)^[k]) [4 * r_b]
              have h_map_res : L_k.map (sigmaResFlat (v.set r_a true)) =
                  L_k.map (sigmaResFlat v) := by
                apply List.map_congr_left
                intro q hq
                rcases ih_mem q hq with ⟨hq_lt, hq_col⟩
                have h_div_ne : r_a ≠ q / 4 := by
                  intro heq
                  have hc := h_all_ra q hq_lt heq.symm
                  rw [hq_col] at hc
                  exact hκ_ne hc.symm
                unfold sigmaResFlat
                dsimp only
                rw [h_getD_set_ne v r_a (q / 4) true false h_div_ne]
              have h_step_eq : leeStepPortFlat D (v.set r_a true) L_k = leeStepPortFlat D v L_k := by
                unfold leeStepPortFlat
                rw [h_map_res]
              rw [ih_eq, h_step_eq]
              refine ⟨?_, rfl⟩
              intro y hy
              unfold leeStepPortFlat at hy
              rw [h_mem_dedupNat] at hy
              simp only [List.mem_append, List.mem_map] at hy
              rcases hy with (hyL | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
              · exact ih_mem y hyL
              · rcases ih_mem q hq with ⟨hq_lt, hq_col⟩
                exact ⟨h_sigmaArc_lt q hq_lt, ((hv_all q hq_lt).1).trans hq_col⟩
              · rcases ih_mem q hq with ⟨hq_lt, hq_col⟩
                exact ⟨h_sigmaRes_lt v q hq_lt, ((hv_all q hq_lt).2).trans hq_col⟩
        unfold sameCircleFlat circleOfFlat
        rw [(h_walk (4 * n)).2]

      
      have h_mu_diag : ∀ (v κ : List Bool) (r : ℕ),
          v.length = n → r < n → muEdgeCoeff D (v.set r true) κ r = 0 := by
        intro v κ r hv_len hr
        unfold muEdgeCoeff
        rw [if_pos hr]
        have hget : (v.set r true).getD r false = true := by
          rw [← hv_len] at hr
          exact h_getD_set_eq v r true false hr
        rw [hget]
        rfl

      have h_mu_anticomm : ∀ (v κ : List Bool) (r₁ r₂ : ℕ),
          isValidLeeGen D (v, κ) = true → r₁ < r₂ → r₂ < n →
          muEdgeCoeff D v κ r₁ * muEdgeCoeff D (v.set r₁ true) κ r₂ +
            muEdgeCoeff D v κ r₂ * muEdgeCoeff D (v.set r₂ true) κ r₁ = 0 := by
        intro v κ r₁ r₂ hv_val hlt hr₂
        have hr₁ : r₁ < n := Nat.lt_trans hlt hr₂
        have hv_len : v.length = n := by
          unfold isValidLeeGen at hv_val
          simp only [Bool.and_eq_true, beq_iff_eq] at hv_val
          exact hv_val.1.1
        have hne : r₁ ≠ r₂ := Nat.ne_of_lt hlt
        by_cases hvr₁ : v.getD r₁ false = true
        · have hvr₁' : (v.set r₂ true).getD r₁ false = true := by
            rw [h_getD_set_ne v r₂ r₁ true false (Ne.symm hne), hvr₁]
          have hm1 : muEdgeCoeff D v κ r₁ = 0 := by
            unfold muEdgeCoeff; rw [if_pos hr₁, hvr₁]; rfl
          have hm2 : muEdgeCoeff D (v.set r₂ true) κ r₁ = 0 := by
            unfold muEdgeCoeff; rw [if_pos hr₁, hvr₁']; rfl
          rw [hm1, hm2]; ring
        · have hvr₁_f : v.getD r₁ false = false := Bool.eq_false_iff.mpr hvr₁
          by_cases hvr₂ : v.getD r₂ false = true
          · have hvr₂' : (v.set r₁ true).getD r₂ false = true := by
              rw [h_getD_set_ne v r₁ r₂ true false hne, hvr₂]
            have hm1 : muEdgeCoeff D (v.set r₁ true) κ r₂ = 0 := by
              unfold muEdgeCoeff; rw [if_pos hr₂, hvr₂']; rfl
            have hm2 : muEdgeCoeff D v κ r₂ = 0 := by
              unfold muEdgeCoeff; rw [if_pos hr₂, hvr₂]; rfl
            rw [hm1, hm2]; ring
          · have hvr₂_f : v.getD r₂ false = false := Bool.eq_false_iff.mpr hvr₂
            by_cases hκ₁ : κ.getD (4 * r₁) false = κ.getD (4 * r₁ + 2) false
            · by_cases hκ₂ : κ.getD (4 * r₂) false = κ.getD (4 * r₂ + 2) false
              · 
                have hvr₂_in_v₁ : (v.set r₁ true).getD r₂ false = false := by
                  rw [h_getD_set_ne v r₁ r₂ true false hne, hvr₂_f]
                have hvr₁_in_v₂ : (v.set r₂ true).getD r₁ false = false := by
                  rw [h_getD_set_ne v r₂ r₁ true false (Ne.symm hne), hvr₁_f]
                have hbne₁ : (κ.getD (4 * r₁) false != κ.getD (4 * r₁ + 2) false) = false :=
                  bne_eq_false_iff_eq.mpr hκ₁
                have hbne₂ : (κ.getD (4 * r₂) false != κ.getD (4 * r₂ + 2) false) = false :=
                  bne_eq_false_iff_eq.mpr hκ₂
                have hk_lt : (koszulSignInt (v.set r₁ true) r₂ : ℚ) = -(koszulSignInt v r₂ : ℚ) := by
                  apply h_koszul_lt v r₁ r₂ hlt (by omega) hvr₁_f
                have hk_gt : (koszulSignInt (v.set r₂ true) r₁ : ℚ) = (koszulSignInt v r₁ : ℚ) := by
                  rw [h_koszul_gt v r₁ r₂ hlt]
                set b₁ := sameCircleFlat D v (4 * r₁) (4 * r₁ + 2)
                set b₂ := sameCircleFlat D (v.set r₁ true) (4 * r₂) (4 * r₂ + 2)
                set b'₂ := sameCircleFlat D v (4 * r₂) (4 * r₂ + 2)
                set b'₁ := sameCircleFlat D (v.set r₂ true) (4 * r₁) (4 * r₁ + 2)
                set c₁ := κ.getD (4 * r₁) false
                set c₂ := κ.getD (4 * r₂) false
                have h_m1 : muEdgeCoeff D v κ r₁ =
                    (koszulSignInt v r₁ : ℚ) *
                      (if !b₁ then (if c₁ then 2 else -2) else 1) := by
                  unfold muEdgeCoeff
                  rw [if_pos hr₁, hvr₁_f, hbne₁, Bool.or_self, if_neg Bool.false_ne_true]
                  dsimp only
                  change (if (!b₁) = true then (koszulSignInt v r₁ : ℚ) * (if c₁ then 2 else -2)
                    else (koszulSignInt v r₁ : ℚ)) = _
                  cases b₁ <;> simp
                have h_m2 : muEdgeCoeff D (v.set r₁ true) κ r₂ =
                    -(koszulSignInt v r₂ : ℚ) *
                      (if !b₂ then (if c₂ then 2 else -2) else 1) := by
                  unfold muEdgeCoeff
                  rw [if_pos hr₂, hvr₂_in_v₁, hbne₂, Bool.or_self, if_neg Bool.false_ne_true]
                  dsimp only
                  rw [hk_lt]
                  change (if (!b₂) = true then -(koszulSignInt v r₂ : ℚ) * (if c₂ then 2 else -2)
                    else -(koszulSignInt v r₂ : ℚ)) = _
                  cases b₂ <;> simp
                have h_m3 : muEdgeCoeff D v κ r₂ =
                    (koszulSignInt v r₂ : ℚ) *
                      (if !b'₂ then (if c₂ then 2 else -2) else 1) := by
                  unfold muEdgeCoeff
                  rw [if_pos hr₂, hvr₂_f, hbne₂, Bool.or_self, if_neg Bool.false_ne_true]
                  dsimp only
                  change (if (!b'₂) = true then (koszulSignInt v r₂ : ℚ) * (if c₂ then 2 else -2)
                    else (koszulSignInt v r₂ : ℚ)) = _
                  cases b'₂ <;> simp
                have h_m4 : muEdgeCoeff D (v.set r₂ true) κ r₁ =
                    (koszulSignInt v r₁ : ℚ) *
                      (if !b'₁ then (if c₁ then 2 else -2) else 1) := by
                  unfold muEdgeCoeff
                  rw [if_pos hr₁, hvr₁_in_v₂, hbne₁, Bool.or_self, if_neg Bool.false_ne_true]
                  dsimp only
                  rw [hk_gt]
                  change (if (!b'₁) = true then (koszulSignInt v r₁ : ℚ) * (if c₁ then 2 else -2)
                    else (koszulSignInt v r₁ : ℚ)) = _
                  cases b'₁ <;> simp
                rw [h_m1, h_m2, h_m3, h_m4]
                have h_mag_eq :
                    (if !b₁ then (if c₁ then (2 : ℚ) else -2) else 1) *
                      (if !b₂ then (if c₂ then (2 : ℚ) else -2) else 1) =
                    (if !b'₂ then (if c₂ then (2 : ℚ) else -2) else 1) *
                      (if !b'₁ then (if c₁ then (2 : ℚ) else -2) else 1) := by
                  by_cases hc : c₁ = c₂
                  · 
                    have ⟨hv₁_val, hcnt₁⟩ := (hPsiDiff v κ hv_val).2 r₁ hr₁ hvr₁_f hκ₁
                    have ⟨_, hcnt₁₂⟩ := (hPsiDiff (v.set r₁ true) κ hv₁_val).2 r₂ hr₂ hvr₂_in_v₁ hκ₂
                    have ⟨hv₂_val, hcnt₂⟩ := (hPsiDiff v κ hv_val).2 r₂ hr₂ hvr₂_f hκ₂
                    have ⟨_, hcnt₂₁⟩ := (hPsiDiff (v.set r₂ true) κ hv₂_val).2 r₁ hr₁ hvr₁_in_v₂ hκ₁
                    have hv_comm : (v.set r₁ true).set r₂ true = (v.set r₂ true).set r₁ true :=
                      List.set_comm true true hne
                    rw [hv_comm] at hcnt₁₂
                    change _ = _ + (if b₁ = true then (1 : ℤ) else -1) at hcnt₁
                    change _ = _ + (if b₂ = true then (1 : ℤ) else -1) at hcnt₁₂
                    change _ = _ + (if b'₂ = true then (1 : ℤ) else -1) at hcnt₂
                    change _ = _ + (if b'₁ = true then (1 : ℤ) else -1) at hcnt₂₁
                    have h_sum_b :
                        (if b₁ = true then (1 : ℤ) else -1) + (if b₂ = true then 1 else -1) =
                        (if b'₂ = true then 1 else -1) + (if b'₁ = true then 1 else -1) := by
                      omega
                    have h_bool5 : ∀ (x₁ x₂ y₂ y₁ c : Bool),
                        (if x₁ = true then (1 : ℤ) else -1) + (if x₂ = true then 1 else -1) =
                          (if y₂ = true then 1 else -1) + (if y₁ = true then 1 else -1) →
                        (if !x₁ then (if c then (2 : ℚ) else -2) else 1) *
                          (if !x₂ then (if c then (2 : ℚ) else -2) else 1) =
                        (if !y₂ then (if c then (2 : ℚ) else -2) else 1) *
                          (if !y₁ then (if c then (2 : ℚ) else -2) else 1) := by
                      intro x₁ x₂ y₂ y₁ c h
                      cases x₁ <;> cases x₂ <;> cases y₂ <;> cases y₁ <;> cases c <;>
                        (simp at h; try norm_num at h ⊢)
                    rw [hc]
                    exact h_bool5 b₁ b₂ b'₂ b'₁ c₂ h_sum_b
                  · 
                    have hb₂_eq : b₂ = b'₂ :=
                      h_disj_color_sameCircle v κ r₁ r₂ hv_val hr₁ hr₂ hvr₁_f hκ₁ hc
                    have hb₁_eq : b'₁ = b₁ :=
                      h_disj_color_sameCircle v κ r₂ r₁ hv_val hr₂ hr₁ hvr₂_f hκ₂ (Ne.symm hc)
                    rw [hb₂_eq, hb₁_eq]
                    ring
                calc ((koszulSignInt v r₁ : ℚ) * (if !b₁ then (if c₁ then 2 else -2) else 1)) *
                      (-(koszulSignInt v r₂ : ℚ) * (if !b₂ then (if c₂ then 2 else -2) else 1)) +
                    ((koszulSignInt v r₂ : ℚ) * (if !b'₂ then (if c₂ then 2 else -2) else 1)) *
                      ((koszulSignInt v r₁ : ℚ) * (if !b'₁ then (if c₁ then 2 else -2) else 1))
                    = (koszulSignInt v r₁ : ℚ) * (koszulSignInt v r₂ : ℚ) *
                        (-((if !b₁ then (if c₁ then 2 else -2) else 1) *
                           (if !b₂ then (if c₂ then 2 else -2) else 1)) +
                          ((if !b'₂ then (if c₂ then 2 else -2) else 1) *
                           (if !b'₁ then (if c₁ then 2 else -2) else 1))) := by ring
                  _ = 0 := by rw [h_mag_eq]; ring
              · have hbne₂ : (κ.getD (4 * r₂) false != κ.getD (4 * r₂ + 2) false) = true :=
                  bne_iff_ne.mpr hκ₂
                have hm1 : muEdgeCoeff D (v.set r₁ true) κ r₂ = 0 := by
                  unfold muEdgeCoeff; rw [if_pos hr₂, hbne₂, Bool.or_true]; rfl
                have hm2 : muEdgeCoeff D v κ r₂ = 0 := by
                  unfold muEdgeCoeff; rw [if_pos hr₂, hbne₂, Bool.or_true]; rfl
                rw [hm1, hm2]; ring
            · have hbne₁ : (κ.getD (4 * r₁) false != κ.getD (4 * r₁ + 2) false) = true :=
                bne_iff_ne.mpr hκ₁
              have hm1 : muEdgeCoeff D v κ r₁ = 0 := by
                unfold muEdgeCoeff; rw [if_pos hr₁, hbne₁, Bool.or_true]; rfl
              have hm2 : muEdgeCoeff D (v.set r₂ true) κ r₁ = 0 := by
                unfold muEdgeCoeff; rw [if_pos hr₁, hbne₁, Bool.or_true]; rfl
              rw [hm1, hm2]; ring

      
      have h_psi_sq_zero : ∀ (v κ : List Bool),
          isValidLeeGen D (v, κ) = true →
          linkLeeDiff L₀ (linkLeeDiff L₀ (psiBasis L₀ v κ)) = 0 := by
        intro v κ hv_val
        have hv_len : v.length = n := by
          unfold isValidLeeGen at hv_val
          simp only [Bool.and_eq_true, beq_iff_eq] at hv_val
          exact hv_val.1.1
        rw [(hPsiDiff v κ hv_val).1, h_diff0_list_sum]
        have h_step2 : ∀ r₁ ∈ List.range n,
            linkLeeDiff L₀ (muEdgeCoeff D v κ r₁ • psiBasis L₀ (v.set r₁ true) κ) =
              ((List.range n).map (fun r₂ =>
                (muEdgeCoeff D v κ r₁ * muEdgeCoeff D (v.set r₁ true) κ r₂) •
                  psiBasis L₀ ((v.set r₁ true).set r₂ true) κ)).sum := by
          intro r₁ hr₁_mem
          have hr₁ : r₁ < n := List.mem_range.mp hr₁_mem
          rw [h_diff0_smul]
          by_cases hvr₁ : v.getD r₁ false = true
          · have hm : muEdgeCoeff D v κ r₁ = 0 := by
              unfold muEdgeCoeff; rw [if_pos hr₁, hvr₁]; rfl
            rw [hm, zero_smul]
            symm
            funext g''
            rw [h_list_sum_apply]
            exact h_list_sum_zero _ _ (fun _ _ => by simp)
          · have hvr₁_f : v.getD r₁ false = false := Bool.eq_false_iff.mpr hvr₁
            by_cases hκ₁ : κ.getD (4 * r₁) false = κ.getD (4 * r₁ + 2) false
            · have hv₁_val : isValidLeeGen D (v.set r₁ true, κ) = true :=
                ((hPsiDiff v κ hv_val).2 r₁ hr₁ hvr₁_f hκ₁).1
              rw [(hPsiDiff (v.set r₁ true) κ hv₁_val).1]
              funext g''
              simp only [Pi.smul_apply, smul_eq_mul, h_list_sum_apply]
              rw [← h_rat_list_sum_mul]
              congr 1
              apply List.map_congr_left
              intro r₂ _
              ring
            · have hbne₁ : (κ.getD (4 * r₁) false != κ.getD (4 * r₁ + 2) false) = true :=
                bne_iff_ne.mpr hκ₁
              have hm : muEdgeCoeff D v κ r₁ = 0 := by
                unfold muEdgeCoeff; rw [if_pos hr₁, hbne₁, Bool.or_true]; rfl
              rw [hm, zero_smul]
              symm
              funext g''
              rw [h_list_sum_apply]
              exact h_list_sum_zero _ _ (fun _ _ => by simp)
        have h_map_eq : (List.range n).map (fun r₁ =>
              linkLeeDiff L₀ (muEdgeCoeff D v κ r₁ • psiBasis L₀ (v.set r₁ true) κ)) =
            (List.range n).map (fun r₁ =>
              ((List.range n).map (fun r₂ =>
                (muEdgeCoeff D v κ r₁ * muEdgeCoeff D (v.set r₁ true) κ r₂) •
                  psiBasis L₀ ((v.set r₁ true).set r₂ true) κ)).sum) :=
          List.map_congr_left h_step2
        rw [h_map_eq]
        funext g''
        simp only [Pi.zero_apply]
        rw [h_list_sum_apply]
        set A : ℕ → ℕ → ℚ := fun r₁ r₂ =>
          (muEdgeCoeff D v κ r₁ * muEdgeCoeff D (v.set r₁ true) κ r₂) *
            psiBasis L₀ ((v.set r₁ true).set r₂ true) κ g''
        have h_inner_eq : ∀ r₁ : ℕ,
            (((List.range n).map (fun r₂ =>
              (muEdgeCoeff D v κ r₁ * muEdgeCoeff D (v.set r₁ true) κ r₂) •
                psiBasis L₀ ((v.set r₁ true).set r₂ true) κ)).sum) g'' =
              ((List.range n).map (fun r₂ => A r₁ r₂)).sum := by
          intro r₁
          rw [h_list_sum_apply]
          rfl
        have h_S_eq : ((List.range n).map (fun r₁ =>
            (((List.range n).map (fun r₂ =>
              (muEdgeCoeff D v κ r₁ * muEdgeCoeff D (v.set r₁ true) κ r₂) •
                psiBasis L₀ ((v.set r₁ true).set r₂ true) κ)).sum) g'')).sum =
            ((List.range n).map (fun r₁ => ((List.range n).map (fun r₂ => A r₁ r₂)).sum)).sum := by
          congr 1
          apply List.map_congr_left
          intro r₁ _
          exact h_inner_eq r₁
        rw [h_S_eq]
        have h_skew : ∀ r₁ ∈ List.range n, ∀ r₂ ∈ List.range n, A r₁ r₂ + A r₂ r₁ = 0 := by
          intro r₁ hr₁_m r₂ hr₂_m
          have hr₁ : r₁ < n := List.mem_range.mp hr₁_m
          have hr₂ : r₂ < n := List.mem_range.mp hr₂_m
          rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
          · have hcomm : (v.set r₂ true).set r₁ true = (v.set r₁ true).set r₂ true :=
              List.set_comm true true (Ne.symm (Nat.ne_of_lt hlt))
            dsimp only [A]
            rw [hcomm]
            calc muEdgeCoeff D v κ r₁ * muEdgeCoeff D (v.set r₁ true) κ r₂ *
                  psiBasis L₀ ((v.set r₁ true).set r₂ true) κ g'' +
                muEdgeCoeff D v κ r₂ * muEdgeCoeff D (v.set r₂ true) κ r₁ *
                  psiBasis L₀ ((v.set r₁ true).set r₂ true) κ g''
                = (muEdgeCoeff D v κ r₁ * muEdgeCoeff D (v.set r₁ true) κ r₂ +
                    muEdgeCoeff D v κ r₂ * muEdgeCoeff D (v.set r₂ true) κ r₁) *
                  psiBasis L₀ ((v.set r₁ true).set r₂ true) κ g'' := by ring
              _ = 0 := by rw [h_mu_anticomm v κ r₁ r₂ hv_val hlt hr₂, zero_mul]
          · dsimp only [A]
            rw [h_mu_diag v κ r₁ hv_len hr₁]
            ring
          · have hcomm : (v.set r₁ true).set r₂ true = (v.set r₂ true).set r₁ true :=
              List.set_comm true true (Nat.ne_of_gt hgt)
            dsimp only [A]
            rw [hcomm]
            calc muEdgeCoeff D v κ r₁ * muEdgeCoeff D (v.set r₁ true) κ r₂ *
                  psiBasis L₀ ((v.set r₂ true).set r₁ true) κ g'' +
                muEdgeCoeff D v κ r₂ * muEdgeCoeff D (v.set r₂ true) κ r₁ *
                  psiBasis L₀ ((v.set r₂ true).set r₁ true) κ g''
                = (muEdgeCoeff D v κ r₂ * muEdgeCoeff D (v.set r₂ true) κ r₁ +
                    muEdgeCoeff D v κ r₁ * muEdgeCoeff D (v.set r₁ true) κ r₂) *
                  psiBasis L₀ ((v.set r₂ true).set r₁ true) κ g'' := by ring
              _ = 0 := by rw [h_mu_anticomm v κ r₂ r₁ hv_val hgt hr₁, zero_mul]
        set S := ((List.range n).map (fun r₁ => ((List.range n).map (fun r₂ => A r₁ r₂)).sum)).sum
        have h_2S : S + S = 0 := by
          calc S + S
              = ((List.range n).map (fun r₁ => ((List.range n).map (fun r₂ => A r₁ r₂)).sum)).sum +
                ((List.range n).map (fun r₁ => ((List.range n).map (fun r₂ => A r₂ r₁)).sum)).sum := by
                  rw [← h_list_sum_comm (List.range n) (List.range n) A]
            _ = ((List.range n).map (fun r₁ =>
                  ((List.range n).map (fun r₂ => A r₁ r₂ + A r₂ r₁)).sum)).sum := by
                  rw [← List.sum_map_add]
                  congr 1
                  apply List.map_congr_left
                  intro r₁ _
                  rw [← List.sum_map_add]
            _ = 0 := by
                  apply h_list_sum_zero
                  intro r₁ hr₁
                  exact h_list_sum_zero _ _ (fun r₂ hr₂ => h_skew r₁ hr₁ r₂ hr₂)
        linarith

      
      have h_chain_sq_zero : ∀ (i : ℤ) (w : LinkLeeGen → ℚ),
          IsLinkLeeChain L₀ i w → linkLeeDiff L₀ (linkLeeDiff L₀ w) = 0 := by
        intro i w hw
        rw [hHadamard i w hw, h_diff0_list_sum, h_diff0_list_sum]
        funext g''
        rw [h_list_sum_apply]
        apply h_list_sum_zero
        intro κ _
        rw [h_diff0_list_sum, h_diff0_list_sum, h_list_sum_apply]
        apply h_list_sum_zero
        intro v hv_mem
        have hv_val : isValidLeeGen D (v, κ) = true := by
          have hflt := (List.mem_filter.mp hv_mem).2
          simp only [Bool.and_eq_true] at hflt
          exact hflt.1
        rw [h_diff0_smul, h_diff0_smul, h_psi_sq_zero v κ hv_val]
        simp

      have h_L₀_sq_zero : ∀ u₀ : LinkLeeGen → ℚ, linkLeeDiff L₀ (linkLeeDiff L₀ u₀) = 0 := by
        intro u₀
        have h_basis_L₀ : ∀ (gs : List LinkLeeGen), gs.Nodup →
            (∀ g ∈ gs, g ∈ allValidLinkLeeGens L₀) →
            linkLeeDiff L₀ (linkLeeDiff L₀ ((gs.map (fun g => u₀ g • deltaLeeGen g)).sum)) = 0 := by
          intro gs _ hsub
          rw [h_diff0_list_sum, h_diff0_list_sum]
          funext g''
          rw [h_list_sum_apply]
          apply h_list_sum_zero
          intro g hg
          have hg_L₀ : (allValidLinkLeeGens L₀).contains g = true :=
            List.contains_iff_mem.mpr (hsub g hg)
          have h_delta_ch : IsLinkLeeChain L₀ (leeHomGrading D g.1) (deltaLeeGen g) := by
            intro g₁ hne
            unfold deltaLeeGen at hne
            by_cases heq : g₁ = g
            · subst heq; exact ⟨hg_L₀, rfl⟩
            · rw [if_neg heq] at hne; exact False.elim (hne rfl)
          rw [h_diff0_smul, h_diff0_smul, h_chain_sq_zero _ (deltaLeeGen g) h_delta_ch]
          simp
        have h_eq_sum : ∀ g ∈ allValidLinkLeeGens L₀,
            u₀ g = (((allValidLinkLeeGens L₀).map (fun b => u₀ b • deltaLeeGen b)).sum) g := by
          intro g hg
          rw [h_list_sum_apply]
          symm
          have h_s := h_list_sum_eq_single (allValidLinkLeeGens L₀) g
            (fun b => (u₀ b • deltaLeeGen b) g)
            h_L₀_nodup hg
            (by
              intro b _ hne
              simp only [Pi.smul_apply, smul_eq_mul]
              unfold deltaLeeGen
              rw [if_neg (Ne.symm hne), mul_zero])
          rw [h_s]
          simp [deltaLeeGen]
        rw [h_diff_L₀_congr u₀ _ h_eq_sum]
        exact h_basis_L₀ (allValidLinkLeeGens L₀) h_L₀_nodup (fun _ h => h)

      have h_L_sq_zero : ∀ z : LinkLeeGen → ℚ, linkLeeDiff L (linkLeeDiff L z) = 0 := by
        intro z
        funext g''
        simp only [Pi.zero_apply]
        cases hcont : (allValidLinkLeeGens L).contains g''
        · unfold linkLeeDiff; rw [hcont]; rfl
        · have hmem : g'' ∈ allValidLinkLeeGens L := List.contains_iff_mem.mp hcont
          unfold allValidLinkLeeGens at hmem
          rw [List.mem_flatMap] at hmem
          rcases hmem with ⟨g''₀, hg''₀, hmap⟩
          rcases List.mem_map.mp hmap with ⟨ff, hff, rfl⟩
          rw [h_slice_diff (linkLeeDiff L z) g''₀ ff hg''₀ hff]
          have h_slice_congr : ∀ g ∈ allValidLinkLeeGens L₀,
              sliceTo0 ff (linkLeeDiff L z) g = linkLeeDiff L₀ (sliceTo0 ff z) g := by
            intro g hg
            rw [h_gens_L₀, List.mem_map] at hg
            rcases hg with ⟨g₀, hg₀, rfl⟩
            exact h_slice_diff z g₀ ff hg₀ hff
          rw [h_diff_L₀_congr _ _ h_slice_congr, h_L₀_sq_zero]
          rfl

      
      have h_inner0_comm : ∀ u w : LinkLeeGen → ℚ, innerLinkLee L₀ u w = innerLinkLee L₀ w u := by
        intro u w
        unfold innerLinkLee
        congr 1
        apply List.map_congr_left
        intro g _
        exact mul_comm (u g) (w g)

      have h_inner0_zero_right : ∀ u : LinkLeeGen → ℚ, innerLinkLee L₀ u 0 = 0 := by
        intro u
        unfold innerLinkLee
        exact h_list_sum_zero _ _ (fun _ _ => by simp)

      have h_inner0_add_right : ∀ u w₁ w₂ : LinkLeeGen → ℚ,
          innerLinkLee L₀ u (w₁ + w₂) = innerLinkLee L₀ u w₁ + innerLinkLee L₀ u w₂ := by
        intro u w₁ w₂
        unfold innerLinkLee
        simp only [Pi.add_apply, mul_add, List.sum_map_add]

      have h_inner0_smul_right : ∀ (u : LinkLeeGen → ℚ) (c : ℚ) (w : LinkLeeGen → ℚ),
          innerLinkLee L₀ u (c • w) = c * innerLinkLee L₀ u w := by
        intro u c w
        unfold innerLinkLee
        have h_fn : (fun g => u g * (c • w) g) = (fun g => c * (u g * w g)) := by
          funext g
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [h_fn]
        exact h_rat_list_sum_mul c _ _

      have h_inner0_list_sum_right : ∀ {α : Type} (u : LinkLeeGen → ℚ) (xs : List α)
          (k : α → LinkLeeGen → ℚ),
          innerLinkLee L₀ u (xs.map k).sum = (xs.map (fun x => innerLinkLee L₀ u (k x))).sum := by
        intro α u xs k
        induction xs with
        | nil => exact h_inner0_zero_right u
        | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [h_inner0_add_right, ih]

      
      have h_set_true_homGr : ∀ (v : List Bool) (r : ℕ),
          v.length = n → r < n → v.getD r false = false →
          leeHomGrading D (v.set r true) = leeHomGrading D v + 1 := by
        intro v r hv_len hr hget
        have h_cnt := h_take_set_lt_cnt v r n hr (by omega) hget
        have h_take_all1 : (v.set r true).take n = v.set r true :=
          List.take_of_length_le (by simp [hv_len])
        have h_take_all2 : v.take n = v :=
          List.take_of_length_le (by simp [hv_len])
        rw [h_take_all1, h_take_all2] at h_cnt
        unfold leeHomGrading
        omega

      have h_edge_homGr : ∀ (g g' : LeeGen),
          leeDiffCoeffInt D g g' ≠ 0 →
          leeHomGrading D g'.1 = leeHomGrading D g.1 + 1 := by
        intro g g' hne
        unfold leeDiffCoeffInt at hne
        cases hv : isValidLeeGen D g
        · rw [hv] at hne; exact False.elim (hne rfl)
        · rw [hv, if_pos rfl] at hne
          have hv_len : g.1.length = n := by
            unfold isValidLeeGen at hv
            simp only [Bool.and_eq_true, beq_iff_eq] at hv
            exact hv.1.1
          have h_ex : ∃ r ∈ List.range n, leeEdgeCoeffInt D g g' r ≠ 0 := by
            by_contra hall
            push_neg at hall
            apply hne
            have h_z : ∀ xs : List ℕ, (∀ r ∈ xs, leeEdgeCoeffInt D g g' r = 0) →
                (xs.map (fun r => leeEdgeCoeffInt D g g' r)).sum = 0 := by
              intro xs hxs
              induction xs with
              | nil => rfl
              | cons hd tl ih =>
                  simp only [List.map_cons, List.sum_cons, hxs hd (by simp), zero_add]
                  exact ih (fun r hr => hxs r (by simp [hr]))
            exact h_z (List.range n) hall
          rcases h_ex with ⟨r, hr_mem, hr_ne⟩
          have hr : r < n := List.mem_range.mp hr_mem
          unfold leeEdgeCoeffInt at hr_ne
          dsimp only at hr_ne
          cases hvr : g.1.getD r false
          · rw [hvr, if_neg Bool.false_ne_true] at hr_ne
            have hg'_fst : g'.1 = g.1.set r true := by
              cases hsc : sameCircleFlat D g.1 (4 * r) (4 * r + 2)
              · rw [hsc] at hr_ne
                simp only [Bool.not_false, ↓reduceIte] at hr_ne
                cases hbeq : (g' == (g.1.set r true,
                    setCircleLabelFlat D.length (circleOfFlat D (g.1.set r true) (4 * r))
                      (g.2.getD (4 * r) false == g.2.getD (4 * r + 2) false) g.2))
                · rw [hbeq] at hr_ne; exact False.elim (hr_ne rfl)
                · exact congrArg Prod.fst (beq_iff_eq.mp hbeq)
              · rw [hsc] at hr_ne
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr_ne
                cases hb0 : g.2.getD (4 * r) false
                · rw [hb0] at hr_ne
                  simp only [Bool.false_eq_true, ↓reduceIte] at hr_ne
                  by_cases hb1 : (g' == (g.1.set r true,
                      setCircleLabelFlat D.length (circleOfFlat D (g.1.set r true) (4 * r)) false
                        (setCircleLabelFlat D.length (circleOfFlat D (g.1.set r true) (4 * r + 1)) false g.2))) = true
                  · exact congrArg Prod.fst (beq_iff_eq.mp hb1)
                  · rw [Bool.eq_false_iff.mpr hb1] at hr_ne
                    by_cases hb2 : (g' == (g.1.set r true,
                        setCircleLabelFlat D.length (circleOfFlat D (g.1.set r true) (4 * r)) true
                          (setCircleLabelFlat D.length (circleOfFlat D (g.1.set r true) (4 * r + 1)) true g.2))) = true
                    · exact congrArg Prod.fst (beq_iff_eq.mp hb2)
                    · rw [Bool.eq_false_iff.mpr hb2] at hr_ne
                      exact False.elim (hr_ne rfl)
                · rw [hb0] at hr_ne
                  simp only [↓reduceIte] at hr_ne
                  by_cases hb1 : (g' == (g.1.set r true,
                      setCircleLabelFlat D.length (circleOfFlat D (g.1.set r true) (4 * r)) true
                        (setCircleLabelFlat D.length (circleOfFlat D (g.1.set r true) (4 * r + 1)) false g.2))) = true
                  · exact congrArg Prod.fst (beq_iff_eq.mp hb1)
                  · rw [Bool.eq_false_iff.mpr hb1] at hr_ne
                    by_cases hb2 : (g' == (g.1.set r true,
                        setCircleLabelFlat D.length (circleOfFlat D (g.1.set r true) (4 * r)) false
                          (setCircleLabelFlat D.length (circleOfFlat D (g.1.set r true) (4 * r + 1)) true g.2))) = true
                    · exact congrArg Prod.fst (beq_iff_eq.mp hb2)
                    · rw [Bool.eq_false_iff.mpr hb2] at hr_ne
                      exact False.elim (hr_ne rfl)
            rw [hg'_fst]
            exact h_set_true_homGr g.1 r hv_len hr hvr
          · rw [hvr] at hr_ne
            exact False.elim (hr_ne rfl)

      
      refine ⟨h_L_sq_zero, ?_⟩
      intro extP κP κF z hz v' cPort cFree hcPort hDiff
      by_cases hv'_len : v'.length = n
      · 
        let κ₀ : List Bool := (List.range (4 * n)).map cPort
        have hκ₀_getD : ∀ q < 4 * n, κ₀.getD q false = cPort q := by
          intro q hq
          dsimp only [κ₀]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq]
          rfl
        have hv'κ₀_val : isValidLeeGen D (v', κ₀) = true := by
          unfold isValidLeeGen
          dsimp only
          rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, List.all_eq_true]
          refine ⟨⟨hv'_len, by simp [κ₀, n]⟩, ?_⟩
          intro p hp_mem
          have hp : p < 4 * n := List.mem_range.mp hp_mem
          rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
            hκ₀_getD p hp,
            hκ₀_getD (sigmaArcFlat D p) (h_sigmaArc_lt p hp),
            hκ₀_getD (sigmaResFlat v' p) (h_sigmaRes_lt v' p hp)]
          exact hcPort p hp

        let fProd : List Bool → ℚ := fun ff =>
          ((List.range f).map (fun u =>
            if (!cFree u) && ff.getD u false then (-1 : ℚ) else 1)).prod

        have h_state_factor : ∀ (w : List Bool) (g₀ : LeeGen) (ff : List Bool),
            g₀ ∈ allValidLeeGens D → ff ∈ allBoolLists f →
            leeStateVec L w cPort cFree (g₀.1, g₀.2, ff) =
              psiBasis L₀ w κ₀ (g₀.1, g₀.2, []) * fProd ff := by
          intro w g₀ ff hg₀ hff
          have hcont_L : (allValidLinkLeeGens L).contains (g₀.1, g₀.2, ff) = true := by
            rw [List.contains_iff_mem]
            unfold allValidLinkLeeGens
            rw [List.mem_flatMap]
            exact ⟨g₀, hg₀, List.mem_map.mpr ⟨ff, hff, rfl⟩⟩
          have hcont_L₀ : (allValidLinkLeeGens L₀).contains (g₀.1, g₀.2, []) = true := by
            rw [h_gens_L₀, List.contains_iff_mem, List.mem_map]
            exact ⟨g₀, hg₀, rfl⟩
          unfold leeStateVec psiBasis
          dsimp only [L₀]
          rw [hcont_L, hcont_L₀]
          cases hgw : (g₀.1 == w)
          · simp
          · simp only [Bool.true_and, ↓reduceIte]
            have hg₀_eq : g₀.1 = w := beq_iff_eq.mp hgw
            subst hg₀_eq
            congr 1
            congr 1
            apply List.map_congr_left
            intro p hp
            have hp_lt : p < 4 * n :=
              List.mem_range.mp ((List.mem_filter.mp hp).1)
            rw [hκ₀_getD p hp_lt]

        have h_inner_factor : ∀ (w : List Bool) (u : LinkLeeGen → ℚ),
            innerLinkLee L (leeStateVec L w cPort cFree) u =
              ((allBoolLists f).map (fun ff =>
                fProd ff * innerLinkLee L₀ (psiBasis L₀ w κ₀) (sliceTo0 ff u))).sum := by
          intro w u
          unfold innerLinkLee
          rw [h_fubini_gens, h_list_sum_comm, h_gens_L₀]
          congr 1
          apply List.map_congr_left
          intro ff hff
          rw [List.map_map, ← h_rat_list_sum_mul]
          congr 1
          apply List.map_congr_left
          intro g₀ hg₀
          dsimp only [Function.comp, sliceTo0]
          rw [h_state_factor w g₀ ff hg₀ hff]
          ring

        have h_inner_diff_factor :
            innerLinkLee L (leeStateVec L v' cPort cFree) (linkLeeDiff L z) =
              ((allBoolLists f).map (fun ff =>
                fProd ff * innerLinkLee L₀ (psiBasis L₀ v' κ₀)
                  (linkLeeDiff L₀ (sliceTo0 ff z)))).sum := by
          rw [h_inner_factor]
          congr 1
          apply List.map_congr_left
          intro ff hff
          congr 1
          unfold innerLinkLee
          congr 1
          apply List.map_congr_left
          intro g hg
          rw [h_gens_L₀, List.mem_map] at hg
          rcases hg with ⟨g₀, hg₀, rfl⟩
          dsimp only [sliceTo0]
          rw [h_slice_diff z g₀ ff hg₀ hff]

        let i₀ : ℤ := leeHomGrading D v' - 1
        let proj : (LinkLeeGen → ℚ) → LinkLeeGen → ℚ := fun u₀ g =>
          if (allValidLinkLeeGens L₀).contains g && (leeHomGrading D g.1 == i₀) then u₀ g else 0

        have h_proj_ch : ∀ u₀ : LinkLeeGen → ℚ, IsLinkLeeChain L₀ i₀ (proj u₀) := by
          intro u₀ g hne
          dsimp only [proj] at hne
          cases hcond : (allValidLinkLeeGens L₀).contains g && (leeHomGrading D g.1 == i₀)
          · rw [hcond] at hne; exact False.elim (hne rfl)
          · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact hcond

        have h_diff_proj_on_v' : ∀ (u₀ : LinkLeeGen → ℚ) (g' : LinkLeeGen),
            g'.1 = v' → linkLeeDiff L₀ u₀ g' = linkLeeDiff L₀ (proj u₀) g' := by
          intro u₀ g' hg'_fst
          unfold linkLeeDiff
          cases hcont : (allValidLinkLeeGens L₀).contains g'
          · rfl
          · simp only [↓reduceIte]
            congr 1
            apply List.map_congr_left
            intro g hg
            have hg_cont : (allValidLinkLeeGens L₀).contains g = true := List.contains_iff_mem.mpr hg
            dsimp only [proj]
            rw [hg_cont, Bool.true_and]
            by_cases hc_ne : linkLeeDiffCoeffInt L₀ g g' = 0
            · rw [hc_ne]; simp
            · unfold linkLeeDiffCoeffInt at hc_ne
              dsimp only [L₀] at hc_ne
              cases hff_eq : (g.2.2 == g'.2.2)
              · rw [hff_eq] at hc_ne; exact False.elim (hc_ne rfl)
              · rw [hff_eq, if_pos rfl] at hc_ne
                have hgr := h_edge_homGr (g.1, g.2.1) (g'.1, g'.2.1) hc_ne
                dsimp only at hgr
                rw [hg'_fst] at hgr
                have hi : (leeHomGrading D g.1 == i₀) = true := by
                  rw [beq_iff_eq]; dsimp only [i₀]; omega
                rw [hi]
                rfl

        have h_inner_proj : ∀ u₀ : LinkLeeGen → ℚ,
            innerLinkLee L₀ (psiBasis L₀ v' κ₀) (linkLeeDiff L₀ u₀) =
              innerLinkLee L₀ (psiBasis L₀ v' κ₀) (linkLeeDiff L₀ (proj u₀)) := by
          intro u₀
          unfold innerLinkLee
          congr 1
          apply List.map_congr_left
          intro g' _
          by_cases hfv : g'.1 = v'
          · rw [h_diff_proj_on_v' u₀ g' hfv]
          · have hpsi0 : psiBasis L₀ v' κ₀ g' = 0 := by
              unfold psiBasis
              rw [beq_false_of_ne hfv, Bool.and_false]
              rfl
            rw [hpsi0, zero_mul, zero_mul]

        let kappas : List (List Bool) := ((allValidLeeGens D).map Prod.snd).dedup
        let vs₀ : List (List Bool) :=
          (allBoolLists n).filter (fun v => isValidLeeGen D (v, κ₀) && (leeHomGrading D v == i₀))
        let coeffV : List Bool → ℚ := fun v =>
          innerLinkLee L₀ (psiBasis L₀ v' κ₀) (linkLeeDiff L₀ (psiBasis L₀ v κ₀)) /
            ((2 : ℚ) ^ (circleRepsFlat D v).length)

        have hκ₀_in_kappas : κ₀ ∈ kappas := by
          dsimp only [kappas]
          rw [List.mem_dedup, List.mem_map]
          exact ⟨(v', κ₀), (hLeeMem (v', κ₀)).mpr hv'κ₀_val, rfl⟩

        have h_hadamard_proj : ∀ (u₀ : LinkLeeGen → ℚ) (v : List Bool),
            v ∈ vs₀ → hadamardCoeff L₀ (proj u₀) v κ₀ = hadamardCoeff L₀ u₀ v κ₀ := by
          intro u₀ v hv_mem
          have hv_flt := (List.mem_filter.mp hv_mem).2
          simp only [Bool.and_eq_true, beq_iff_eq] at hv_flt
          unfold hadamardCoeff innerLinkLee
          congr 1
          congr 1
          apply List.map_congr_left
          intro g hg
          have hg_cont : (allValidLinkLeeGens L₀).contains g = true := List.contains_iff_mem.mpr hg
          by_cases hgv : g.1 = v
          · dsimp only [proj]
            have hgr : (leeHomGrading D g.1 == i₀) = true := by
              rw [hgv, beq_iff_eq]; exact hv_flt.2
            rw [hg_cont, hgr]
            rfl
          · have hpsi0 : psiBasis L₀ v κ₀ g = 0 := by
              unfold psiBasis
              rw [beq_false_of_ne hgv, Bool.and_false]
              rfl
            rw [hpsi0, mul_zero, mul_zero]

        have h_orth_diff_other_κ : ∀ (v κ : List Bool),
            isValidLeeGen D (v, κ) = true → κ ≠ κ₀ →
            innerLinkLee L₀ (psiBasis L₀ v' κ₀) (linkLeeDiff L₀ (psiBasis L₀ v κ)) = 0 := by
          intro v κ hv_val hne_κ
          rw [(hPsiDiff v κ hv_val).1, h_inner0_list_sum_right]
          apply h_list_sum_zero
          intro r hr_mem
          have hr : r < n := List.mem_range.mp hr_mem
          rw [h_inner0_smul_right]
          by_cases hvr : v.getD r false = true
          · have hm : muEdgeCoeff D v κ r = 0 := by
              unfold muEdgeCoeff; rw [if_pos hr, hvr]; rfl
            rw [hm, zero_mul]
          · have hvr_f : v.getD r false = false := Bool.eq_false_iff.mpr hvr
            by_cases hκr : κ.getD (4 * r) false = κ.getD (4 * r + 2) false
            · have hv_set_val : isValidLeeGen D (v.set r true, κ) = true :=
                ((hPsiDiff v κ hv_val).2 r hr hvr_f hκr).1
              rw [hPsiOrth v' κ₀ (v.set r true) κ hv'κ₀_val hv_set_val]
              have h_cond_f : ¬(v' = v.set r true ∧ κ₀ = κ) :=
                fun h => hne_κ h.2.symm
              rw [if_neg h_cond_f, mul_zero]
            · have hbne : (κ.getD (4 * r) false != κ.getD (4 * r + 2) false) = true :=
                bne_iff_ne.mpr hκr
              have hm : muEdgeCoeff D v κ r = 0 := by
                unfold muEdgeCoeff; rw [if_pos hr, hbne, Bool.or_true]; rfl
              rw [hm, zero_mul]

        have h_slice_ip_expand : ∀ u₀ : LinkLeeGen → ℚ,
            innerLinkLee L₀ (psiBasis L₀ v' κ₀) (linkLeeDiff L₀ u₀) =
              (vs₀.map (fun v => coeffV v * innerLinkLee L₀ (psiBasis L₀ v κ₀) u₀)).sum := by
          intro u₀
          rw [h_inner_proj u₀, hHadamard i₀ (proj u₀) (h_proj_ch u₀),
            h_diff0_list_sum, h_inner0_list_sum_right]
          have h_single := h_list_sum_eq_single kappas κ₀
            (fun κ => innerLinkLee L₀ (psiBasis L₀ v' κ₀)
              (linkLeeDiff L₀ ((((allBoolLists n).filter (fun v =>
                isValidLeeGen D (v, κ) && (leeHomGrading D v == i₀))).map (fun v =>
                  hadamardCoeff L₀ (proj u₀) v κ • psiBasis L₀ v κ)).sum)))
            (List.nodup_dedup _) hκ₀_in_kappas
            (by
              intro κ _ hne_κ
              rw [h_diff0_list_sum, h_inner0_list_sum_right]
              apply h_list_sum_zero
              intro v hv_mem
              have hv_val : isValidLeeGen D (v, κ) = true := by
                have hflt := (List.mem_filter.mp hv_mem).2
                simp only [Bool.and_eq_true] at hflt
                exact hflt.1
              rw [h_diff0_smul, h_inner0_smul_right, h_orth_diff_other_κ v κ hv_val hne_κ, mul_zero])
          rw [h_single, h_diff0_list_sum, h_inner0_list_sum_right]
          congr 1
          apply List.map_congr_left
          intro v hv_mem
          rw [h_diff0_smul, h_inner0_smul_right, h_hadamard_proj u₀ v hv_mem]
          dsimp only [coeffV, hadamardCoeff, L₀]
          rw [h_inner0_comm u₀ (psiBasis L₀ v κ₀)]
          ring

        
        rw [h_inner_diff_factor]
        have h_ff_map : (allBoolLists f).map (fun ff =>
              fProd ff * innerLinkLee L₀ (psiBasis L₀ v' κ₀) (linkLeeDiff L₀ (sliceTo0 ff z))) =
            (allBoolLists f).map (fun ff =>
              (vs₀.map (fun v => coeffV v *
                (fProd ff * innerLinkLee L₀ (psiBasis L₀ v κ₀) (sliceTo0 ff z)))).sum) := by
          apply List.map_congr_left
          intro ff _
          rw [h_slice_ip_expand (sliceTo0 ff z), ← h_rat_list_sum_mul]
          congr 1
          apply List.map_congr_left
          intro v _
          ring
        rw [h_ff_map, h_list_sum_comm]
        apply h_list_sum_zero
        intro v hv_mem
        rw [h_rat_list_sum_mul, ← h_inner_factor v z]
        have hv_val : isValidLeeGen D (v, κ₀) = true := by
          have hflt := (List.mem_filter.mp hv_mem).2
          simp only [Bool.and_eq_true] at hflt
          exact hflt.1
        have hcPort_v : ∀ p < 4 * n,
            cPort (sigmaArcFlat D p) = cPort p ∧ cPort (sigmaResFlat v p) = cPort p := by
          intro p hp
          unfold isValidLeeGen at hv_val
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hv_val
          have h_at_p := hv_val.2 p (List.mem_range.mpr hp)
          rw [hκ₀_getD p hp,
            hκ₀_getD (sigmaArcFlat D p) (h_sigmaArc_lt p hp),
            hκ₀_getD (sigmaResFlat v p) (h_sigmaRes_lt v p hp)] at h_at_p
          exact h_at_p
        rw [hz v cPort cFree hcPort_v hDiff, mul_zero]

      · 
        unfold innerLinkLee
        apply h_list_sum_zero
        intro g hg
        unfold allValidLinkLeeGens at hg
        rw [List.mem_flatMap] at hg
        rcases hg with ⟨g₀, hg₀, hmap⟩
        rcases List.mem_map.mp hmap with ⟨ff, _, rfl⟩
        have hg₀_val : isValidLeeGen D g₀ = true := (hLeeMem g₀).mp hg₀
        have hg₀_len : g₀.1.length = n := by
          unfold isValidLeeGen at hg₀_val
          simp only [Bool.and_eq_true, beq_iff_eq] at hg₀_val
          exact hg₀_val.1.1
        have hne_v : g₀.1 ≠ v' := fun heq => hv'_len (heq ▸ hg₀_len)
        have hstate0 : leeStateVec L v' cPort cFree (g₀.1, g₀.2, ff) = 0 := by
          unfold leeStateVec
          rw [beq_false_of_ne hne_v, Bool.and_false]
          rfl
        rw [hstate0, zero_mul]

    rcases h_q_and_basics with ⟨h1, h2, h3, h4, h5, h7⟩
    rcases h_sq_and_ext with ⟨h6, hext⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hext⟩
  · 
    
    
    intro N C piv hC hPiv
    rcases hC with ⟨hNodup, hLin, hSupp, hRestr, hDeg, hSqZero, hQBound⟩
    rcases hPiv with ⟨hPivB, _hPivInj, hPivMat⟩

    have h_lin_zero : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
        IsLinearGenMap Φ → Φ 0 = 0 := by
      intro Φ hΦ
      simpa using hΦ 0 0 0 0

    have h_lin_add : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
        IsLinearGenMap Φ → ∀ u v, Φ (u + v) = Φ u + Φ v := by
      intro Φ hΦ u v
      simpa using hΦ u v 1 1

    have h_lin_smul : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
        IsLinearGenMap Φ → ∀ (c : ℚ) u, Φ (c • u) = c • Φ u := by
      intro Φ hΦ c u
      simpa [h_lin_zero hΦ] using hΦ u 0 c 0

    have h_lin_neg : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
        IsLinearGenMap Φ → ∀ u, Φ (-u) = -Φ u := by
      intro Φ hΦ u
      have h1 : (-1 : ℚ) • u = -u := by funext g; simp
      have h2 : (-1 : ℚ) • Φ u = -Φ u := by funext g; simp
      rw [← h1, h_lin_smul hΦ (-1) u, h2]

    have h_lin_sub : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
        IsLinearGenMap Φ → ∀ u v, Φ (u - v) = Φ u - Φ v := by
      intro Φ hΦ u v
      rw [sub_eq_add_neg, h_lin_add hΦ, h_lin_neg hΦ, ← sub_eq_add_neg]

    have h_lin_comp : ∀ {Φ₁ Φ₂ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
        IsLinearGenMap Φ₁ → IsLinearGenMap Φ₂ → IsLinearGenMap (fun x => Φ₁ (Φ₂ x)) := by
      intro Φ₁ Φ₂ h₁ h₂ u v a b
      dsimp only
      rw [h₂ u v a b, h₁ (Φ₂ u) (Φ₂ v) a b]

    have h_lin_diff_op : ∀ {Φ₁ Φ₂ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
        IsLinearGenMap Φ₁ → IsLinearGenMap Φ₂ → IsLinearGenMap (fun x => Φ₁ x - Φ₂ x) := by
      intro Φ₁ Φ₂ h₁ h₂ u v a b
      dsimp only
      rw [h₁ u v a b, h₂ u v a b]
      funext g
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

    have h_lin_list_sum : ∀ {α : Type} {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
        IsLinearGenMap Φ → ∀ (xs : List α) (f : α → LinkLeeGen → ℚ),
          Φ (xs.map f).sum = (xs.map (fun x => Φ (f x))).sum := by
      intro α Φ hΦ xs f
      induction xs with
      | nil => exact h_lin_zero hΦ
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [h_lin_add hΦ, ih]

    have h_list_sum_apply : ∀ {α : Type} (xs : List α) (f : α → LinkLeeGen → ℚ) (g : LinkLeeGen),
        (xs.map f).sum g = (xs.map (fun x => f x g)).sum := by
      intro α xs f g
      induction xs with
      | nil => rfl
      | cons hd tl ih => simp [ih]

    have h_list_sum_eq_single : ∀ {α : Type} (xs : List α) (x₀ : α) (f : α → ℚ),
        xs.Nodup → x₀ ∈ xs → (∀ x ∈ xs, x ≠ x₀ → f x = 0) →
        (xs.map f).sum = f x₀ := by
      intro α xs x₀ f hnodup hx₀ hzero
      induction xs with
      | nil => cases hx₀
      | cons hd tl ih =>
          rw [List.nodup_cons] at hnodup
          rcases hnodup with ⟨hhd_not_mem, htl_nodup⟩
          simp only [List.map_cons, List.sum_cons]
          by_cases h_eq : x₀ = hd
          · subst h_eq
            have h_tl_zero : (tl.map f).sum = 0 := by
              have h_all : ∀ x ∈ tl, f x = 0 := by
                intro x hx
                apply hzero x (by simp [hx])
                intro heq; subst heq; exact hhd_not_mem hx
              clear ih hx₀ hhd_not_mem htl_nodup hzero
              induction tl with
              | nil => rfl
              | cons y ys ihy =>
                  simp only [List.map_cons, List.sum_cons, h_all y (by simp), zero_add]
                  exact ihy (fun x hx => h_all x (by simp [hx]))
            rw [h_tl_zero, add_zero]
          · have hx₀_tl : x₀ ∈ tl := by
              rcases List.mem_cons.mp hx₀ with rfl | hmem
              · exact False.elim (h_eq rfl)
              · exact hmem
            rw [hzero hd (by simp) (Ne.symm h_eq), zero_add]
            exact ih htl_nodup hx₀_tl (fun x hx hne => hzero x (by simp [hx]) hne)

    have h_inGen_lin : ∀ L : List LinkLeeGen, IsLinearGenMap (inGenList L) := by
      intro L u v a b
      funext g
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      unfold inGenList
      cases h : L.contains g <;> simp

    have hH_lin : IsLinearGenMap (gaussH C piv) := by
      intro u v a b
      funext g
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      unfold gaussH inGenList
      cases h1 : C.gens.contains g && piv.isB g
      · simp
      · cases h2 : C.gens.contains (piv.mate g)
        · simp
        · simp
          ring

    have hF_lin : IsLinearGenMap (gaussF C piv) := by
      change IsLinearGenMap (fun a => inGenList (remGens C piv) a -
        gaussH C piv (C.diff (inGenList (remGens C piv) a)))
      exact h_lin_diff_op (h_inGen_lin _)
        (h_lin_comp hH_lin (h_lin_comp hLin (h_inGen_lin _)))

    have hG_lin : IsLinearGenMap (gaussG C piv) := by
      change IsLinearGenMap (fun x => inGenList (remGens C piv)
        (inGenList C.gens x - C.diff (gaussH C piv (inGenList C.gens x))))
      exact h_lin_comp (h_inGen_lin _)
        (h_lin_diff_op (h_inGen_lin _)
          (h_lin_comp hLin (h_lin_comp hH_lin (h_inGen_lin _))))

    have hdRed_lin : IsLinearGenMap (gaussRedComplex C piv).diff := by
      change IsLinearGenMap (fun a => gaussG C piv (C.diff (gaussF C piv a)))
      exact h_lin_comp hG_lin (h_lin_comp hLin hF_lin)

    have h_inGen_idem : ∀ (L : List LinkLeeGen) (z : LinkLeeGen → ℚ),
        inGenList L (inGenList L z) = inGenList L z := by
      intro L z
      funext g
      unfold inGenList
      cases L.contains g <;> rfl

    have h_inGen_eq_of_supp : ∀ (L : List LinkLeeGen) (z : LinkLeeGen → ℚ),
        (∀ g, z g ≠ 0 → L.contains g = true) → inGenList L z = z := by
      intro L z hsupp
      funext g
      unfold inGenList
      cases h : L.contains g
      · simp only [Bool.false_eq_true, ite_false]
        by_contra hne
        have htrue := hsupp g (Ne.symm hne)
        rw [h] at htrue
        cases htrue
      · simp only [ite_true]

    have h_inGen_diff : ∀ u : LinkLeeGen → ℚ, inGenList C.gens (C.diff u) = C.diff u :=
      fun u => h_inGen_eq_of_supp C.gens (C.diff u) (hSupp u)

    have h_rem_sub_gens : ∀ g : LinkLeeGen,
        (remGens C piv).contains g = true → C.gens.contains g = true := by
      intro g hg
      rw [List.contains_iff_mem] at hg ⊢
      exact (List.mem_filter.mp hg).1

    have h_basis_sum : ∀ (L : List LinkLeeGen), L.Nodup → ∀ z : LinkLeeGen → ℚ,
        inGenList L z = (L.map (fun b => z b • deltaLeeGen b)).sum := by
      intro L hL_nd z
      induction L with
      | nil =>
          funext g; simp [inGenList]
      | cons hd tl ih =>
          rw [List.nodup_cons] at hL_nd
          rcases hL_nd with ⟨hhd_nin, htl_nd⟩
          funext g
          simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            ← ih htl_nd]
          unfold inGenList deltaLeeGen
          by_cases h_eq : g = hd
          · subst h_eq
            have h_hd_t : (g :: tl).contains g = true := List.contains_iff_mem.mpr (by simp)
            have h_tl_f : tl.contains g = false :=
              Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hhd_nin)
            rw [h_hd_t, h_tl_f]
            simp
          · have h_cons : (hd :: tl).contains g = tl.contains g := by
              by_cases hm : g ∈ tl
              · rw [List.contains_iff_mem.mpr (List.mem_cons_of_mem hd hm),
                  List.contains_iff_mem.mpr hm]
              · have hf1 : (hd :: tl).contains g = false := by
                  rw [Bool.eq_false_iff]
                  intro hc
                  rcases List.mem_cons.mp (List.contains_iff_mem.mp hc) with rfl | htl
                  · exact h_eq rfl
                  · exact hm htl
                have hf2 : tl.contains g = false :=
                  Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hm)
                rw [hf1, hf2]
            rw [h_cons]
            simp [h_eq]

    let B_list := C.gens.filter piv.isB
    have hB_nodup : B_list.Nodup := hNodup.filter _

    have h_sgn_sq : ∀ b : LinkLeeGen,
        C.gens.contains b = true → piv.isB b = true → piv.sgn b * piv.sgn b = 1 := by
      intro b hb_mem hb_isB
      rcases (hPivB b hb_mem hb_isB).2.2.2.2 with hs | hs <;> rw [hs] <;> norm_num

    
    have h_hd_B : ∀ z : LinkLeeGen → ℚ,
        (∀ g : LinkLeeGen, z g ≠ 0 → C.gens.contains g = true ∧ piv.isB g = true) →
        gaussH C piv (C.diff z) = z := by
      intro z hz
      have hz_B : inGenList B_list z = z := by
        apply h_inGen_eq_of_supp
        intro g hne
        have ⟨hc, hb⟩ := hz g hne
        rw [List.contains_iff_mem, List.mem_filter]
        exact ⟨List.contains_iff_mem.mp hc, hb⟩
      have hz_exp : z = (B_list.map (fun b₁ => z b₁ • deltaLeeGen b₁)).sum := by
        conv_lhs => rw [← hz_B]
        exact h_basis_sum B_list hB_nodup z
      have h_dz : C.diff z = (B_list.map (fun b₁ => z b₁ • C.diff (deltaLeeGen b₁))).sum := by
        conv_lhs => rw [hz_exp]
        rw [h_lin_list_sum hLin]
        congr 1
        apply List.map_congr_left
        intro b₁ _
        exact h_lin_smul hLin (z b₁) (deltaLeeGen b₁)
      funext g
      unfold gaussH
      rw [h_inGen_diff]
      cases hcond : C.gens.contains g && piv.isB g
      · simp only [Bool.false_eq_true, ite_false]
        by_contra hne
        have ⟨hc, hb⟩ := hz g (Ne.symm hne)
        rw [hc, hb] at hcond
        cases hcond
      · simp only [ite_true]
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨hg_gens, hg_B⟩
        have hg_mem_B : g ∈ B_list :=
          List.mem_filter.mpr ⟨List.contains_iff_mem.mp hg_gens, hg_B⟩
        rw [h_dz, h_list_sum_apply]
        have h_single := h_list_sum_eq_single B_list g
          (fun b₁ => (z b₁ • C.diff (deltaLeeGen b₁)) (piv.mate g))
          hB_nodup hg_mem_B
          (by
            intro b₁ hb₁ hne
            rcases List.mem_filter.mp hb₁ with ⟨hb₁_m, hb₁_B⟩
            simp only [Pi.smul_apply, smul_eq_mul]
            rw [hPivMat b₁ g (List.contains_iff_mem.mpr hb₁_m) hg_gens hb₁_B hg_B]
            simp [hne])
        rw [h_single]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hPivMat g g hg_gens hg_gens hg_B hg_B]
        simp only [↓reduceIte]
        calc piv.sgn g * (z g * piv.sgn g)
            = z g * (piv.sgn g * piv.sgn g) := by ring
          _ = z g * 1 := by rw [h_sgn_sq g hg_gens hg_B]
          _ = z g := mul_one _

    
    have h_dh_on_D : ∀ (y : LinkLeeGen → ℚ) (g : LinkLeeGen),
        C.gens.contains g = true → isPivotD C piv g = true →
        C.diff (gaussH C piv y) g = y g := by
      intro y g hg_gens hg_D
      unfold isPivotD at hg_D
      rw [List.any_eq_true] at hg_D
      rcases hg_D with ⟨b₂, hb₂_mem, hb₂_cond⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hb₂_cond
      rcases hb₂_cond with ⟨hb₂_B, hb₂_mate⟩
      have hb₂_cont : C.gens.contains b₂ = true := List.contains_iff_mem.mpr hb₂_mem
      have hb₂_in_B : b₂ ∈ B_list := List.mem_filter.mpr ⟨hb₂_mem, hb₂_B⟩
      have hH_supp : inGenList B_list (gaussH C piv y) = gaussH C piv y := by
        apply h_inGen_eq_of_supp
        intro b₁ hne
        unfold gaussH at hne
        cases hb₁ : C.gens.contains b₁ && piv.isB b₁
        · rw [hb₁] at hne
          exact False.elim (hne rfl)
        · simp only [Bool.and_eq_true] at hb₁
          rw [List.contains_iff_mem, List.mem_filter]
          exact ⟨List.contains_iff_mem.mp hb₁.1, hb₁.2⟩
      have hH_exp : gaussH C piv y =
          (B_list.map (fun b₁ => (gaussH C piv y b₁) • deltaLeeGen b₁)).sum := by
        conv_lhs => rw [← hH_supp]
        exact h_basis_sum B_list hB_nodup (gaussH C piv y)
      have h_dH : C.diff (gaussH C piv y) =
          (B_list.map (fun b₁ => (gaussH C piv y b₁) • C.diff (deltaLeeGen b₁))).sum := by
        conv_lhs => rw [hH_exp]
        rw [h_lin_list_sum hLin]
        congr 1
        apply List.map_congr_left
        intro b₁ _
        exact h_lin_smul hLin _ _
      subst hb₂_mate
      rw [h_dH, h_list_sum_apply]
      have h_single := h_list_sum_eq_single B_list b₂
        (fun b₁ => ((gaussH C piv y b₁) • C.diff (deltaLeeGen b₁)) (piv.mate b₂))
        hB_nodup hb₂_in_B
        (by
          intro b₁ hb₁ hne
          rcases List.mem_filter.mp hb₁ with ⟨hb₁_m, hb₁_B⟩
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [hPivMat b₁ b₂ (List.contains_iff_mem.mpr hb₁_m) hb₂_cont hb₁_B hb₂_B]
          simp [hne])
      rw [h_single]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hPivMat b₂ b₂ hb₂_cont hb₂_cont hb₂_B hb₂_B]
      simp only [↓reduceIte]
      have hH_b₂ : gaussH C piv y b₂ = piv.sgn b₂ * y (piv.mate b₂) := by
        unfold gaussH inGenList
        rw [hb₂_cont, hb₂_B, hg_gens]
        rfl
      rw [hH_b₂]
      calc (piv.sgn b₂ * y (piv.mate b₂)) * piv.sgn b₂
          = y (piv.mate b₂) * (piv.sgn b₂ * piv.sgn b₂) := by ring
        _ = y (piv.mate b₂) * 1 := by rw [h_sgn_sq b₂ hb₂_cont hb₂_B]
        _ = y (piv.mate b₂) := mul_one _

    have h_mate_isD : ∀ b : LinkLeeGen,
        C.gens.contains b = true → piv.isB b = true →
        C.gens.contains (piv.mate b) = true ∧ isPivotD C piv (piv.mate b) = true := by
      intro b hb_gens hb_B
      refine ⟨(hPivB b hb_gens hb_B).1, ?_⟩
      unfold isPivotD
      rw [List.any_eq_true]
      exact ⟨b, List.contains_iff_mem.mp hb_gens, by simp [hb_B]⟩

    have h_D_not_B : ∀ g : LinkLeeGen, isPivotD C piv g = true → piv.isB g = false := by
      intro g hg_D
      unfold isPivotD at hg_D
      rw [List.any_eq_true] at hg_D
      rcases hg_D with ⟨b, hb_mem, hb_cond⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hb_cond
      rw [← hb_cond.2]
      exact (hPivB b (List.contains_iff_mem.mpr hb_mem) hb_cond.1).2.1

    have h_H_zero_of_no_D : ∀ w : LinkLeeGen → ℚ,
        (∀ g : LinkLeeGen, C.gens.contains g = true → isPivotD C piv g = true → w g = 0) →
        gaussH C piv w = 0 := by
      intro w hw
      funext b
      unfold gaussH inGenList
      simp only [Pi.zero_apply]
      cases hb : C.gens.contains b && piv.isB b
      · rfl
      · simp only [Bool.and_eq_true] at hb
        have ⟨hm_gens, hm_D⟩ := h_mate_isD b hb.1 hb.2
        rw [hm_gens, hw (piv.mate b) hm_gens hm_D]
        simp

    have h_decomp_no_D : ∀ w : LinkLeeGen → ℚ,
        inGenList C.gens w = w →
        (∀ g : LinkLeeGen, C.gens.contains g = true → isPivotD C piv g = true → w g = 0) →
        w = inGenList (remGens C piv) w + inGenList B_list w := by
      intro w hw_supp hw_noD
      funext g
      have hw_g := congrFun hw_supp g
      simp only [Pi.add_apply]
      rw [← hw_g]
      unfold inGenList
      have hrem_eq : (remGens C piv).contains g =
          (C.gens.contains g && (!piv.isB g && !isPivotD C piv g)) := by
        unfold remGens
        cases h : (C.gens.filter (fun x => !piv.isB x && !isPivotD C piv x)).contains g
        · symm
          rw [Bool.eq_false_iff]
          intro h2
          simp only [Bool.and_eq_true] at h2
          have hm : g ∈ C.gens.filter (fun x => !piv.isB x && !isPivotD C piv x) :=
            List.mem_filter.mpr ⟨List.contains_iff_mem.mp h2.1, by simp [h2.2]⟩
          rw [List.contains_iff_mem.mpr hm] at h
          cases h
        · have hm := List.mem_filter.mp (List.contains_iff_mem.mp h)
          rw [List.contains_iff_mem.mpr hm.1, hm.2]
          rfl
      have hB_eq : B_list.contains g = (C.gens.contains g && piv.isB g) := by
        dsimp only [B_list]
        cases h : (C.gens.filter piv.isB).contains g
        · symm
          rw [Bool.eq_false_iff]
          intro h2
          simp only [Bool.and_eq_true] at h2
          have hm : g ∈ C.gens.filter piv.isB :=
            List.mem_filter.mpr ⟨List.contains_iff_mem.mp h2.1, h2.2⟩
          rw [List.contains_iff_mem.mpr hm] at h
          cases h
        · have hm := List.mem_filter.mp (List.contains_iff_mem.mp h)
          rw [List.contains_iff_mem.mpr hm.1, hm.2]
          rfl
      rw [hrem_eq, hB_eq]
      cases hg : C.gens.contains g
      · simp
      · cases hd : isPivotD C piv g
        · cases hb : piv.isB g <;> simp
        · have hb_f : piv.isB g = false := h_D_not_B g hd
          simp [hb_f, hw_noD g hg hd]

    
    have h_GF : ∀ a : LinkLeeGen → ℚ,
        gaussG C piv (gaussF C piv a) = inGenList (remGens C piv) a := by
      intro a
      have hF_supp : inGenList C.gens (gaussF C piv a) = gaussF C piv a := by
        apply h_inGen_eq_of_supp
        intro g hne
        unfold gaussF at hne
        simp only [Pi.sub_apply] at hne
        by_cases ha₀ : inGenList (remGens C piv) a g = 0
        · rw [ha₀, zero_sub, neg_ne_zero] at hne
          unfold gaussH at hne
          cases hb : C.gens.contains g && piv.isB g
          · rw [hb] at hne; exact False.elim (hne rfl)
          · simp only [Bool.and_eq_true] at hb; exact hb.1
        · unfold inGenList at ha₀
          cases hr : (remGens C piv).contains g
          · rw [hr] at ha₀; exact False.elim (ha₀ rfl)
          · exact h_rem_sub_gens g hr
      have hF_noD : ∀ g, C.gens.contains g = true → isPivotD C piv g = true →
          gaussF C piv a g = 0 := by
        intro g _ hg_D
        have hb_f : piv.isB g = false := h_D_not_B g hg_D
        have hrem_f : (remGens C piv).contains g = false := by
          rw [Bool.eq_false_iff]
          intro hr
          have hm := (List.mem_filter.mp (List.contains_iff_mem.mp hr)).2
          simp [hg_D] at hm
        unfold gaussF gaussH
        dsimp only
        simp only [Pi.sub_apply]
        have ha₀_z : inGenList (remGens C piv) a g = 0 := by
          unfold inGenList; rw [hrem_f]; rfl
        rw [ha₀_z, hb_f]
        simp
      have hHF : gaussH C piv (gaussF C piv a) = 0 := h_H_zero_of_no_D _ hF_noD
      unfold gaussG
      dsimp only
      rw [hF_supp, hHF, h_lin_zero hLin, sub_zero]
      funext g
      unfold gaussF inGenList
      dsimp only
      simp only [Pi.sub_apply]
      cases hr : (remGens C piv).contains g
      · rfl
      · have hb_f : piv.isB g = false := by
          have hm := (List.mem_filter.mp (List.contains_iff_mem.mp hr)).2
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
          exact hm.1
        unfold gaussH
        rw [hb_f]
        simp

    
    have h_dF : ∀ a : LinkLeeGen → ℚ,
        C.diff (gaussF C piv a) = gaussF C piv ((gaussRedComplex C piv).diff a) := by
      intro a
      let a₀ := inGenList (remGens C piv) a
      let w := C.diff (gaussF C piv a)
      have hw_eq : w = C.diff a₀ - C.diff (gaussH C piv (C.diff a₀)) := by
        dsimp only [w, gaussF, a₀]
        exact h_lin_sub hLin a₀ (gaussH C piv (C.diff a₀))
      have hw_supp : inGenList C.gens w = w := h_inGen_diff _
      have hw_noD : ∀ g, C.gens.contains g = true → isPivotD C piv g = true → w g = 0 := by
        intro g hg_gens hg_D
        rw [hw_eq]
        simp only [Pi.sub_apply]
        rw [h_dh_on_D (C.diff a₀) g hg_gens hg_D, sub_self]
      have hHw : gaussH C piv w = 0 := h_H_zero_of_no_D w hw_noD
      have hd'_eq : (gaussRedComplex C piv).diff a = inGenList (remGens C piv) w := by
        change gaussG C piv w = inGenList (remGens C piv) w
        unfold gaussG
        dsimp only
        rw [hw_supp, hHw, h_lin_zero hLin, sub_zero]
      let w_B := inGenList B_list w
      have hw_split : w = (gaussRedComplex C piv).diff a + w_B := by
        rw [hd'_eq]
        exact h_decomp_no_D w hw_supp hw_noD
      have h_dw_zero : C.diff w = 0 := hSqZero (gaussF C piv a)
      have h_dw_split : C.diff ((gaussRedComplex C piv).diff a) + C.diff w_B = 0 := by
        rw [← h_lin_add hLin, ← hw_split, h_dw_zero]
      have hw_B_supp : ∀ g, w_B g ≠ 0 → C.gens.contains g = true ∧ piv.isB g = true := by
        intro g hne
        dsimp only [w_B] at hne
        unfold inGenList at hne
        cases hb : B_list.contains g
        · rw [hb] at hne; exact False.elim (hne rfl)
        · rcases List.mem_filter.mp (List.contains_iff_mem.mp hb) with ⟨hm, hisB⟩
          exact ⟨List.contains_iff_mem.mpr hm, hisB⟩
      have h_hw_B : gaussH C piv (C.diff w_B) = w_B := h_hd_B w_B hw_B_supp
      have h_sum_H : gaussH C piv (C.diff ((gaussRedComplex C piv).diff a)) + w_B = 0 := by
        rw [← h_hw_B, ← h_lin_add hH_lin, h_dw_split, h_lin_zero hH_lin]
      have h_inGen_d' : inGenList (remGens C piv) ((gaussRedComplex C piv).diff a) =
          (gaussRedComplex C piv).diff a := by
        rw [hd'_eq, h_inGen_idem]
      change w = gaussF C piv ((gaussRedComplex C piv).diff a)
      unfold gaussF
      dsimp only
      rw [h_inGen_d', hw_split]
      funext g
      have h_pt := congrFun h_sum_H g
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h_pt ⊢
      linarith

    
    have h_dRed_sq : ∀ a : LinkLeeGen → ℚ,
        (gaussRedComplex C piv).diff ((gaussRedComplex C piv).diff a) = 0 := by
      intro a
      change gaussG C piv (C.diff (gaussF C piv ((gaussRedComplex C piv).diff a))) = 0
      rw [← h_dF a, hSqZero (gaussF C piv a), h_lin_zero hG_lin]

    
    have h_homotopy : ∀ x : LinkLeeGen → ℚ,
        inGenList C.gens x - gaussF C piv (gaussG C piv x) =
          C.diff (gaussH C piv x) + gaussH C piv (C.diff x) := by
      intro x
      let x₀ := inGenList C.gens x
      have hHx₀ : gaussH C piv x₀ = gaussH C piv x := by
        unfold gaussH; dsimp only [x₀]; rw [h_inGen_idem]
      have hdx₀ : C.diff x₀ = C.diff x := hRestr x
      let y := x₀ - C.diff (gaussH C piv x)
      have hy_supp : inGenList C.gens y = y := by
        apply h_inGen_eq_of_supp
        intro g hne
        dsimp only [y] at hne
        simp only [Pi.sub_apply] at hne
        by_cases hx₀_g : x₀ g = 0
        · rw [hx₀_g, zero_sub, neg_ne_zero] at hne
          exact hSupp _ g hne
        · dsimp only [x₀] at hx₀_g
          unfold inGenList at hx₀_g
          cases hg : C.gens.contains g
          · rw [hg] at hx₀_g; exact False.elim (hx₀_g rfl)
          · rfl
      have hy_noD : ∀ g, C.gens.contains g = true → isPivotD C piv g = true → y g = 0 := by
        intro g hg_gens hg_D
        dsimp only [y]
        simp only [Pi.sub_apply]
        rw [← hHx₀, h_dh_on_D x₀ g hg_gens hg_D, sub_self]
      have hGx_eq : gaussG C piv x = inGenList (remGens C piv) y := by
        unfold gaussG
        dsimp only [x₀, y]
        rw [hHx₀]
      let y_B := inGenList B_list y
      have hy_split : y = gaussG C piv x + y_B := by
        rw [hGx_eq]
        exact h_decomp_no_D y hy_supp hy_noD
      have h_dy : C.diff y = C.diff x := by
        dsimp only [y]
        rw [h_lin_sub hLin, hSqZero, sub_zero, hdx₀]
      have h_dy_split : C.diff (gaussG C piv x) + C.diff y_B = C.diff x := by
        rw [← h_lin_add hLin, ← hy_split, h_dy]
      have hy_B_supp : ∀ g, y_B g ≠ 0 → C.gens.contains g = true ∧ piv.isB g = true := by
        intro g hne
        dsimp only [y_B] at hne
        unfold inGenList at hne
        cases hb : B_list.contains g
        · rw [hb] at hne; exact False.elim (hne rfl)
        · rcases List.mem_filter.mp (List.contains_iff_mem.mp hb) with ⟨hm, hisB⟩
          exact ⟨List.contains_iff_mem.mpr hm, hisB⟩
      have h_hy_B : gaussH C piv (C.diff y_B) = y_B := h_hd_B y_B hy_B_supp
      have h_H_split : gaussH C piv (C.diff (gaussG C piv x)) + y_B = gaussH C piv (C.diff x) := by
        rw [← h_hy_B, ← h_lin_add hH_lin, h_dy_split]
      have h_inGen_G : inGenList (remGens C piv) (gaussG C piv x) = gaussG C piv x := by
        rw [hGx_eq, h_inGen_idem]
      have hFG_eq : gaussF C piv (gaussG C piv x) =
          gaussG C piv x - gaussH C piv (C.diff (gaussG C piv x)) := by
        unfold gaussF; dsimp only; rw [h_inGen_G]
      rw [hFG_eq]
      funext g
      have h_pt_y := congrFun hy_split g
      have h_pt_H := congrFun h_H_split g
      dsimp only [y, x₀] at h_pt_y
      simp only [Pi.add_apply, Pi.sub_apply] at h_pt_y h_pt_H ⊢
      linarith

    
    have h_dG : ∀ x : LinkLeeGen → ℚ,
        (gaussRedComplex C piv).diff (gaussG C piv x) = gaussG C piv (C.diff x) := by
      intro x
      let u := gaussH C piv (C.diff x)
      have hFG : gaussF C piv (gaussG C piv x) =
          inGenList C.gens x - C.diff (gaussH C piv x) - u := by
        funext g
        have h_pt := congrFun (h_homotopy x) g
        dsimp only [u]
        simp only [Pi.sub_apply, Pi.add_apply] at h_pt ⊢
        linarith
      have h_dFG : C.diff (gaussF C piv (gaussG C piv x)) = C.diff x - C.diff u := by
        rw [hFG, h_lin_sub hLin, h_lin_sub hLin, hRestr x, hSqZero, sub_zero]
      have hu_supp : ∀ g, u g ≠ 0 → C.gens.contains g = true ∧ piv.isB g = true := by
        intro g hne
        dsimp only [u] at hne
        unfold gaussH at hne
        cases hb : C.gens.contains g && piv.isB g
        · rw [hb] at hne; exact False.elim (hne rfl)
        · simp only [Bool.and_eq_true] at hb; exact hb
      have h_hdu : gaussH C piv (C.diff u) = u := h_hd_B u hu_supp
      have hG_du : gaussG C piv (C.diff u) = 0 := by
        unfold gaussG
        dsimp only
        rw [h_inGen_diff, h_hdu, sub_self, h_lin_zero (h_inGen_lin _)]
      change gaussG C piv (C.diff (gaussF C piv (gaussG C piv x))) = gaussG C piv (C.diff x)
      rw [h_dFG, h_lin_sub hG_lin, hG_du, sub_zero]

    
    have h_chain_sub : ∀ (K : FilteredChainComplex) (k : ℤ) (u v : LinkLeeGen → ℚ),
        IsChainOf K k u → IsChainOf K k v → IsChainOf K k (u - v) := by
      intro K k u v hu hv g hne
      simp only [Pi.sub_apply] at hne
      by_cases hug : u g = 0
      · rw [hug, zero_sub, neg_ne_zero] at hne
        exact hv g hne
      · exact hu g hug

    have hH_chain : ∀ i : ℤ, ∀ x : LinkLeeGen → ℚ,
        IsChainOf C i x → IsChainOf C (i - 1) (gaussH C piv x) := by
      intro i x hx g hne
      unfold gaussH inGenList at hne
      cases hb : C.gens.contains g && piv.isB g
      · rw [hb] at hne; exact False.elim (hne rfl)
      · rw [hb] at hne
        simp only [Bool.and_eq_true] at hb
        rcases hb with ⟨hg_gens, hg_B⟩
        have hm_gens : C.gens.contains (piv.mate g) = true := (hPivB g hg_gens hg_B).1
        rw [hm_gens] at hne
        simp only [↓reduceIte] at hne
        have hxm_ne : x (piv.mate g) ≠ 0 := right_ne_zero_of_mul hne
        have hm_gr : C.homGr (piv.mate g) = i := (hx (piv.mate g) hxm_ne).2
        have h_rel : C.homGr (piv.mate g) = C.homGr g + 1 := (hPivB g hg_gens hg_B).2.2.1
        exact ⟨hg_gens, by omega⟩

    have hF_chain : ∀ i : ℤ, ∀ a : LinkLeeGen → ℚ,
        IsChainOf (gaussRedComplex C piv) i a → IsChainOf C i (gaussF C piv a) := by
      intro i a ha
      have ha₀_ch : IsChainOf C i (inGenList (remGens C piv) a) := by
        intro g hne
        unfold inGenList at hne
        cases hr : (remGens C piv).contains g
        · rw [hr] at hne; exact False.elim (hne rfl)
        · rw [hr] at hne
          simp only [↓reduceIte] at hne
          exact ⟨h_rem_sub_gens g hr, (ha g hne).2⟩
      have h_hd_ch : IsChainOf C i (gaussH C piv (C.diff (inGenList (remGens C piv) a))) := by
        simpa using hH_chain (i + 1) _ (hDeg i _ ha₀_ch)
      exact h_chain_sub C i _ _ ha₀_ch h_hd_ch

    have hG_chain : ∀ i : ℤ, ∀ x : LinkLeeGen → ℚ,
        IsChainOf C i x → IsChainOf (gaussRedComplex C piv) i (gaussG C piv x) := by
      intro i x hx
      have hx₀_ch : IsChainOf C i (inGenList C.gens x) := by
        intro g hne
        unfold inGenList at hne
        cases hg : C.gens.contains g
        · rw [hg] at hne; exact False.elim (hne rfl)
        · rw [hg] at hne
          simp only [↓reduceIte] at hne
          exact ⟨rfl, (hx g hne).2⟩
      have h_dh_ch : IsChainOf C i (C.diff (gaussH C piv (inGenList C.gens x))) := by
        simpa using hDeg (i - 1) _ (hH_chain i _ hx₀_ch)
      have h_diff_ch := h_chain_sub C i _ _ hx₀_ch h_dh_ch
      intro g hne
      unfold IsChainOf gaussRedComplex at *
      dsimp only
      unfold gaussG inGenList at hne
      cases hr : (remGens C piv).contains g
      · rw [hr] at hne; exact False.elim (hne rfl)
      · rw [hr] at hne
        simp only [↓reduceIte] at hne
        exact ⟨rfl, (h_diff_ch g hne).2⟩

    have hdRed_chain : ∀ i : ℤ, ∀ z : LinkLeeGen → ℚ,
        IsChainOf (gaussRedComplex C piv) i z →
        IsChainOf (gaussRedComplex C piv) (i + 1) ((gaussRedComplex C piv).diff z) := by
      intro i z hz
      exact hG_chain (i + 1) _ (hDeg i _ (hF_chain i z hz))

    
    have hH_q : ∀ q₀ : ℤ, ∀ y : LinkLeeGen → ℚ,
        (∀ g : LinkLeeGen, C.gens.contains g = true → y g ≠ 0 → q₀ ≤ C.qGr g) →
        ∀ g' : LinkLeeGen, gaussH C piv y g' ≠ 0 → q₀ ≤ C.qGr g' := by
      intro q₀ y hy g' hne
      unfold gaussH inGenList at hne
      cases hb : C.gens.contains g' && piv.isB g'
      · rw [hb] at hne; exact False.elim (hne rfl)
      · rw [hb] at hne
        simp only [Bool.and_eq_true] at hb
        rcases hb with ⟨hg'_gens, hg'_B⟩
        have hm_gens : C.gens.contains (piv.mate g') = true := (hPivB g' hg'_gens hg'_B).1
        rw [hm_gens] at hne
        simp only [↓reduceIte] at hne
        have hym_ne : y (piv.mate g') ≠ 0 := right_ne_zero_of_mul hne
        have hq_mate : C.qGr (piv.mate g') = C.qGr g' := (hPivB g' hg'_gens hg'_B).2.2.2.1
        rw [← hq_mate]
        exact hy (piv.mate g') hm_gens hym_ne

    have hF_q : ∀ q₀ : ℤ, ∀ a : LinkLeeGen → ℚ,
        (∀ g : LinkLeeGen, (remGens C piv).contains g = true → a g ≠ 0 → q₀ ≤ C.qGr g) →
        ∀ g' : LinkLeeGen, gaussF C piv a g' ≠ 0 → q₀ ≤ C.qGr g' := by
      intro q₀ a ha g' hne
      let a₀ := inGenList (remGens C piv) a
      have ha₀_q : ∀ g : LinkLeeGen, a₀ g ≠ 0 → q₀ ≤ C.qGr g := by
        intro g hne₀
        dsimp only [a₀] at hne₀
        unfold inGenList at hne₀
        cases hr : (remGens C piv).contains g
        · rw [hr] at hne₀; exact False.elim (hne₀ rfl)
        · rw [hr] at hne₀
          simp only [↓reduceIte] at hne₀
          exact ha g hr hne₀
      have hda₀_q : ∀ g : LinkLeeGen, C.diff a₀ g ≠ 0 → q₀ ≤ C.qGr g :=
        hQBound q₀ a₀ (fun g _ hne₀ => ha₀_q g hne₀)
      have hHda₀_q : ∀ g : LinkLeeGen, gaussH C piv (C.diff a₀) g ≠ 0 → q₀ ≤ C.qGr g :=
        hH_q q₀ (C.diff a₀) (fun g _ hne₁ => hda₀_q g hne₁)
      change (a₀ - gaussH C piv (C.diff a₀)) g' ≠ 0 at hne
      simp only [Pi.sub_apply] at hne
      by_cases ha₀_g' : a₀ g' = 0
      · rw [ha₀_g', zero_sub, neg_ne_zero] at hne
        exact hHda₀_q g' hne
      · exact ha₀_q g' ha₀_g'

    have hG_q : ∀ q₀ : ℤ, ∀ x : LinkLeeGen → ℚ,
        (∀ g : LinkLeeGen, C.gens.contains g = true → x g ≠ 0 → q₀ ≤ C.qGr g) →
        ∀ g' : LinkLeeGen, gaussG C piv x g' ≠ 0 → q₀ ≤ C.qGr g' := by
      intro q₀ x hx g' hne
      let x₀ := inGenList C.gens x
      have hx₀_q : ∀ g : LinkLeeGen, x₀ g ≠ 0 → q₀ ≤ C.qGr g := by
        intro g hne₀
        dsimp only [x₀] at hne₀
        unfold inGenList at hne₀
        cases hg : C.gens.contains g
        · rw [hg] at hne₀; exact False.elim (hne₀ rfl)
        · rw [hg] at hne₀
          simp only [↓reduceIte] at hne₀
          exact hx g hg hne₀
      have hHx₀_q : ∀ g : LinkLeeGen, gaussH C piv x₀ g ≠ 0 → q₀ ≤ C.qGr g :=
        hH_q q₀ x₀ (fun g _ hne₀ => hx₀_q g hne₀)
      have hdHx₀_q : ∀ g : LinkLeeGen, C.diff (gaussH C piv x₀) g ≠ 0 → q₀ ≤ C.qGr g :=
        hQBound q₀ (gaussH C piv x₀) (fun g _ hne₁ => hHx₀_q g hne₁)
      change inGenList (remGens C piv) (x₀ - C.diff (gaussH C piv x₀)) g' ≠ 0 at hne
      unfold inGenList at hne
      cases hr : (remGens C piv).contains g'
      · rw [hr] at hne; exact False.elim (hne rfl)
      · rw [hr] at hne
        simp only [↓reduceIte] at hne
        simp only [Pi.sub_apply] at hne
        by_cases hx₀_g' : x₀ g' = 0
        · rw [hx₀_g', zero_sub, neg_ne_zero] at hne
          exact hdHx₀_q g' hne
        · exact hx₀_q g' hx₀_g'

    have hdRed_q : ∀ q₀ : ℤ, ∀ z : LinkLeeGen → ℚ,
        (∀ g : LinkLeeGen, (remGens C piv).contains g = true → z g ≠ 0 → q₀ ≤ C.qGr g) →
        ∀ g' : LinkLeeGen, (gaussRedComplex C piv).diff z g' ≠ 0 → q₀ ≤ C.qGr g' := by
      intro q₀ z hz
      have hFz_q := hF_q q₀ z hz
      have hdFz_q := hQBound q₀ (gaussF C piv z) (fun g _ hne => hFz_q g hne)
      exact hG_q q₀ (C.diff (gaussF C piv z)) (fun g _ hne => hdFz_q g hne)

    
    have hdRed_supp : ∀ z : LinkLeeGen → ℚ, ∀ g : LinkLeeGen,
        (gaussRedComplex C piv).diff z g ≠ 0 → (remGens C piv).contains g = true := by
      intro z g hne
      change gaussG C piv (C.diff (gaussF C piv z)) g ≠ 0 at hne
      unfold gaussG inGenList at hne
      cases hr : (remGens C piv).contains g
      · rw [hr] at hne; exact False.elim (hne rfl)
      · rfl

    have hdRed_restr : ∀ z : LinkLeeGen → ℚ,
        (gaussRedComplex C piv).diff (inGenList (remGens C piv) z) =
          (gaussRedComplex C piv).diff z := by
      intro z
      have hF_restr : gaussF C piv (inGenList (remGens C piv) z) = gaussF C piv z := by
        unfold gaussF; dsimp only; rw [h_inGen_idem]
      change gaussG C piv (C.diff (gaussF C piv (inGenList (remGens C piv) z))) =
        gaussG C piv (C.diff (gaussF C piv z))
      rw [hF_restr]

    
    have h_ext_sub : ∀ (extP : List ℕ) (κP : ℕ → Bool) (κF : ℕ → Bool) (u v : LinkLeeGen → ℚ),
        ExtColorSupported N extP κP κF u →
        ExtColorSupported N extP κP κF v →
        ExtColorSupported N extP κP κF (u - v) := by
      intro extP κP κF u v hu hv w cP cF hcP hDiff
      have h_ip : innerLinkLee N (leeStateVec N w cP cF) (u - v) =
          innerLinkLee N (leeStateVec N w cP cF) u -
            innerLinkLee N (leeStateVec N w cP cF) v := by
        unfold innerLinkLee
        have h_map : ∀ xs : List LinkLeeGen,
            (xs.map (fun g => leeStateVec N w cP cF g * (u g - v g))).sum =
              (xs.map (fun g => leeStateVec N w cP cF g * u g)).sum -
                (xs.map (fun g => leeStateVec N w cP cF g * v g)).sum := by
          intro xs
          induction xs with
          | nil => simp
          | cons hd tl ih =>
              simp only [List.map_cons, List.sum_cons, ih]
              ring
        exact h_map (allValidLinkLeeGens N)
      rw [h_ip, hu w cP cF hcP hDiff, hv w cP cF hcP hDiff, sub_zero]

    have hH_supp_gens : ∀ y : LinkLeeGen → ℚ, ∀ g : LinkLeeGen,
        gaussH C piv y g ≠ 0 → C.gens.contains g = true := by
      intro y g hne
      unfold gaussH at hne
      cases hb : C.gens.contains g && piv.isB g
      · rw [hb] at hne; exact False.elim (hne rfl)
      · simp only [Bool.and_eq_true] at hb; exact hb.1

    have hF_supp_gens : ∀ a : LinkLeeGen → ℚ, ∀ g : LinkLeeGen,
        gaussF C piv a g ≠ 0 → C.gens.contains g = true := by
      intro a g hne
      unfold gaussF at hne
      simp only [Pi.sub_apply] at hne
      by_cases ha₀ : inGenList (remGens C piv) a g = 0
      · rw [ha₀, zero_sub, neg_ne_zero] at hne
        exact hH_supp_gens _ g hne
      · unfold inGenList at ha₀
        cases hr : (remGens C piv).contains g
        · rw [hr] at ha₀; exact False.elim (ha₀ rfl)
        · exact h_rem_sub_gens g hr

    refine ⟨⟨hNodup.filter _, hdRed_lin, hdRed_supp, hdRed_restr, hdRed_chain, h_dRed_sq, hdRed_q⟩,
      hF_lin, hG_lin, hH_lin, hF_chain, hG_chain, hH_chain,
      h_dF, h_dG, h_GF, h_homotopy, hF_q, hG_q, ?_⟩
    intro extP hd_ext hPiv_ext κP κF
    have hF_ext : ∀ a : LinkLeeGen → ℚ,
        (∀ g : LinkLeeGen, a g ≠ 0 → (remGens C piv).contains g = true) →
        ExtColorSupported N extP κP κF a →
        ExtColorSupported N extP κP κF (gaussF C piv a) := by
      intro a ha_supp ha_ext
      have ha_eq : inGenList (remGens C piv) a = a := h_inGen_eq_of_supp _ a ha_supp
      have ha_gens : ∀ g, a g ≠ 0 → C.gens.contains g = true :=
        fun g hne => h_rem_sub_gens g (ha_supp g hne)
      have hda_ext : ExtColorSupported N extP κP κF (C.diff a) := hd_ext κP κF a ha_gens ha_ext
      have hHda_ext : ExtColorSupported N extP κP κF (gaussH C piv (C.diff a)) :=
        (hPiv_ext κP κF (C.diff a) (hSupp a) hda_ext).2
      unfold gaussF
      dsimp only
      rw [ha_eq]
      exact h_ext_sub extP κP κF a (gaussH C piv (C.diff a)) ha_ext hHda_ext
    have hG_ext : ∀ x : LinkLeeGen → ℚ,
        (∀ g : LinkLeeGen, x g ≠ 0 → C.gens.contains g = true) →
        ExtColorSupported N extP κP κF x →
        ExtColorSupported N extP κP κF (gaussG C piv x) := by
      intro x hx_supp hx_ext
      have hx_eq : inGenList C.gens x = x := h_inGen_eq_of_supp _ x hx_supp
      have hHx_ext : ExtColorSupported N extP κP κF (gaussH C piv x) :=
        (hPiv_ext κP κF x hx_supp hx_ext).2
      have hdHx_ext : ExtColorSupported N extP κP κF (C.diff (gaussH C piv x)) :=
        hd_ext κP κF (gaussH C piv x) (hH_supp_gens x) hHx_ext
      have h_diff_ext : ExtColorSupported N extP κP κF (x - C.diff (gaussH C piv x)) :=
        h_ext_sub extP κP κF x (C.diff (gaussH C piv x)) hx_ext hdHx_ext
      have h_diff_supp : ∀ g, (x - C.diff (gaussH C piv x)) g ≠ 0 → C.gens.contains g = true := by
        intro g hne
        simp only [Pi.sub_apply] at hne
        by_cases hxg : x g = 0
        · rw [hxg, zero_sub, neg_ne_zero] at hne
          exact hSupp _ g hne
        · exact hx_supp g hxg
      unfold gaussG
      dsimp only
      rw [hx_eq]
      exact (hPiv_ext κP κF _ h_diff_supp h_diff_ext).1
    refine ⟨hF_ext, hG_ext, ?_⟩
    intro a ha_supp ha_ext
    have hFa_ext := hF_ext a ha_supp ha_ext
    have hdFa_ext := hd_ext κP κF (gaussF C piv a) (hF_supp_gens a) hFa_ext
    exact hG_ext (C.diff (gaussF C piv a)) (hSupp _) hdFa_ext

