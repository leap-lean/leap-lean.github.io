import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part39

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem r3_five_tail_and_comp_circles (n : ℕ) (L_lhs L_rhs : CheckerboardLink)
    (hLhs : IsValidCheckerboardLink L_lhs)
    (hRhs : IsValidCheckerboardLink L_rhs)
    (hSpec : R3DiagramPairingSpec n L_lhs L_rhs) :
    R3FiveTailCircleSpec n L_lhs L_rhs :=
by
  let D_L := L_lhs.crossings
  let D_R := L_rhs.crossings
  let extL := r3ExtPortsL n
  let extR := r3ExtPortsR n
  rcases hSpec with ⟨⟨hLenL₀, hLenR₀, _, _⟩, ⟨hBaseEq, hPos3⟩, ⟨hArcL₀, hArcR₀⟩, ⟨hIntL, hIntR⟩, hExtPair⟩
  have hLenL : D_L.length = n + 3 := hLenL₀
  have hLenR : D_R.length = n + 3 := hLenR₀
  have hArcL : ∀ x < 4 * D_L.length,
      sigmaArcFlat D_L x < 4 * D_L.length ∧ sigmaArcFlat D_L (sigmaArcFlat D_L x) = x := by
    intro x hx
    have hx' : x < 4 * (n + 3) := by omega
    exact ⟨by dsimp only [D_L]; have := (hArcL₀ x hx').1; omega, (hArcL₀ x hx').2.2⟩
  have hArcR : ∀ x < 4 * D_R.length,
      sigmaArcFlat D_R x < 4 * D_R.length ∧ sigmaArcFlat D_R (sigmaArcFlat D_R x) = x := by
    intro x hx
    have hx' : x < 4 * (n + 3) := by omega
    exact ⟨by dsimp only [D_R]; have := (hArcR₀ x hx').1; omega, (hArcR₀ x hx').2.2⟩

  
  have hCircleProps : ∀ (D : PlanarDiagram),
      (∀ x < 4 * D.length,
        sigmaArcFlat D x < 4 * D.length ∧ sigmaArcFlat D (sigmaArcFlat D x) = x) →
      ∀ (v : List Bool) (p : ℕ), p < 4 * D.length →
        sameCircleFlat D v p p = true ∧
        sameCircleFlat D v p (sigmaArcFlat D p) = true ∧
        sameCircleFlat D v p (sigmaResFlat v p) = true ∧
        (∀ q : ℕ, sameCircleFlat D v p q = true →
          q < 4 * D.length ∧ sameCircleFlat D v q p = true) ∧
        (∀ q r : ℕ, sameCircleFlat D v p q = true → sameCircleFlat D v q r = true →
          sameCircleFlat D v p r = true) ∧
        (∀ P : ℕ → Prop, P p →
          (∀ x < 4 * D.length, P x → P (sigmaArcFlat D x) ∧ P (sigmaResFlat v x)) →
          ∀ q : ℕ, sameCircleFlat D v p q = true → P q) := by
    intro D hArc v
    let N := 4 * D.length
    let step := leeStepPortFlat D v
    have hRes : ∀ x < N, sigmaResFlat v x < N ∧ sigmaResFlat v (sigmaResFlat v x) = x := by
      intro x hx
      have hDM : ∀ (r j : ℕ), j < 4 → (4 * r + j) / 4 = r ∧ (4 * r + j) % 4 = j :=
        fun r j _ => ⟨by omega, by omega⟩
      have hr_lt : x / 4 < D.length := by dsimp only [N] at hx; omega
      have hj4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      unfold sigmaResFlat
      dsimp only [N]
      generalize hb : v.getD (x / 4) false = b
      rcases hj4 with hj | hj | hj | hj <;> cases b <;>
      · rw [hj]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [(hDM (x / 4) _ (by decide)).1, (hDM (x / 4) _ (by decide)).2, hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
    have hDedup : ∀ (xs : List ℕ) (a : ℕ), a ∈ dedupNat xs ↔ a ∈ xs := by
      intro xs a
      induction xs with
      | nil => simp [dedupNat]
      | cons x xs ih =>
          dsimp only [dedupNat]
          split_ifs with hc
          · rw [List.contains_iff_mem] at hc
            simp only [List.mem_cons]
            exact ⟨fun h => Or.inr (ih.mp h), fun h => h.elim (fun heq => heq ▸ hc) ih.mpr⟩
          · simp [ih]
    have hStepMem : ∀ (L : List ℕ) (q : ℕ),
        q ∈ step L ↔ q ∈ L ∨ (∃ x ∈ L, sigmaArcFlat D x = q) ∨ (∃ x ∈ L, sigmaResFlat v x = q) := by
      intro L q
      simp [step, leeStepPortFlat, hDedup]
    have hCore : ∀ p < N,
        p ∈ circleOfFlat D v p ∧
        (∀ q ∈ circleOfFlat D v p, q < N) ∧
        (∀ x ∈ circleOfFlat D v p,
          sigmaArcFlat D x ∈ circleOfFlat D v p ∧ sigmaResFlat v x ∈ circleOfFlat D v p) ∧
        (∀ P : ℕ → Prop, P p →
          (∀ x < N, P x → P (sigmaArcFlat D x) ∧ P (sigmaResFlat v x)) →
          ∀ q ∈ circleOfFlat D v p, P q) := by
      intro p hp
      let Lk : ℕ → List ℕ := fun k => (step^[k]) [p]
      have hLk_N : Lk N = circleOfFlat D v p := rfl
      have hLk_succ : ∀ k, Lk (k + 1) = step (Lk k) :=
        fun k => Function.iterate_succ_apply' step k [p]
      have hp_mem : ∀ k, p ∈ Lk k := by
        intro k
        induction k with
        | zero => simp [Lk]
        | succ k ih => rw [hLk_succ, hStepMem]; exact Or.inl ih
      have hLk_lt : ∀ k, ∀ q ∈ Lk k, q < N := by
        intro k
        induction k with
        | zero =>
            intro q hq
            simp [Lk] at hq
            omega
        | succ k ih =>
            intro q hq
            rw [hLk_succ, hStepMem] at hq
            rcases hq with hq | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
            · exact ih q hq
            · exact (hArc x (ih x hx)).1
            · exact (hRes x (ih x hx)).1
      have hLk_ind : ∀ (P : ℕ → Prop), P p →
          (∀ x < N, P x → P (sigmaArcFlat D x) ∧ P (sigmaResFlat v x)) →
          ∀ k, ∀ q ∈ Lk k, P q := by
        intro P hPp hPstep k
        induction k with
        | zero =>
            intro q hq
            simp [Lk] at hq
            rwa [hq]
        | succ k ih =>
            intro q hq
            rw [hLk_succ, hStepMem] at hq
            rcases hq with hq | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
            · exact ih q hq
            · exact (hPstep x (hLk_lt k x hx) (ih x hx)).1
            · exact (hPstep x (hLk_lt k x hx) (ih x hx)).2
      let Sk : ℕ → Finset ℕ := fun k => (Lk k).toFinset
      have hSk_sub : ∀ k, Sk k ⊆ Sk (k + 1) := by
        intro k x hx
        rw [List.mem_toFinset] at hx ⊢
        rw [hLk_succ, hStepMem]
        exact Or.inl hx
      have hSk_card_le : ∀ k, (Sk k).card ≤ N := by
        intro k
        have hsub : Sk k ⊆ Finset.range N := by
          intro x hx
          rw [Finset.mem_range]
          exact hLk_lt k x (List.mem_toFinset.mp hx)
        exact (Finset.card_le_card hsub).trans (by simp)
      have hExistsEq : ∃ j ≤ N, Sk j = Sk (j + 1) := by
        by_contra hNo
        have hNo' : ∀ j ≤ N, Sk j ≠ Sk (j + 1) := fun j hj heq => hNo ⟨j, hj, heq⟩
        have hGrow : ∀ j ≤ N, 1 + j ≤ (Sk j).card := by
          intro j hj
          induction j with
          | zero =>
              have hc0 : (Sk 0).card = 1 := by simp [Sk, Lk]
              omega
          | succ j ih =>
              have hj_le : j ≤ N := by omega
              have hss : Sk j ⊂ Sk (j + 1) :=
                Finset.ssubset_iff_subset_ne.mpr ⟨hSk_sub j, hNo' j hj_le⟩
              have hlt : (Sk j).card < (Sk (j + 1)).card := Finset.card_lt_card hss
              have hij := ih hj_le
              omega
        have h1 := hGrow N le_rfl
        have h2 := hSk_card_le N
        omega
      obtain ⟨j, hjN, hjEq⟩ := hExistsEq
      have hShift : ∀ d, Sk (j + d) = Sk (j + d + 1) := by
        intro d
        induction d with
        | zero => simpa using hjEq
        | succ d ih =>
            have hadd1 : j + (d + 1) = j + d + 1 := by omega
            rw [hadd1]
            ext q
            have hmem : ∀ x, x ∈ Lk (j + d) ↔ x ∈ Lk (j + d + 1) := by
              intro x
              simpa [Sk, List.mem_toFinset] using Finset.ext_iff.mp ih x
            simp only [Sk, List.mem_toFinset]
            rw [hLk_succ (j + d), hLk_succ (j + d + 1), hStepMem, hStepMem]
            simp_rw [hmem]
      have hEqN : Sk N = Sk (N + 1) := by
        have h := hShift (N - j)
        have hjeq : j + (N - j) = N := by omega
        rwa [hjeq] at h
      rw [← hLk_N]
      refine ⟨hp_mem N, hLk_lt N, ?_, fun P h1 h2 => hLk_ind P h1 h2 N⟩
      intro x hx
      have hmemN : ∀ q, q ∈ Lk (N + 1) ↔ q ∈ Lk N := by
        intro q
        simpa [Sk, List.mem_toFinset] using (Finset.ext_iff.mp hEqN q).symm
      rw [← hmemN, ← hmemN, hLk_succ, hStepMem, hStepMem]
      exact ⟨Or.inr (Or.inl ⟨x, hx, rfl⟩), Or.inr (Or.inr ⟨x, hx, rfl⟩)⟩
    have hTrans : ∀ p < N, ∀ q r : ℕ,
        sameCircleFlat D v p q = true → sameCircleFlat D v q r = true →
        sameCircleFlat D v p r = true := by
      intro p hp q r hpq hqr
      unfold sameCircleFlat at hpq hqr ⊢
      rw [List.contains_iff_mem] at hpq hqr ⊢
      obtain ⟨_, hLtP, hClP, _⟩ := hCore p hp
      have hq_lt : q < N := hLtP q hpq
      exact (hCore q hq_lt).2.2.2 (fun x => x ∈ circleOfFlat D v p) hpq
        (fun x _ hx => hClP x hx) r hqr
    intro p hp
    obtain ⟨hReflP, hLtP, hClP, hIndP⟩ := hCore p hp
    refine ⟨List.contains_iff_mem.mpr hReflP,
            List.contains_iff_mem.mpr (hClP p hReflP).1,
            List.contains_iff_mem.mpr (hClP p hReflP).2,
            ?_, hTrans p hp, ?_⟩
    · intro q hpq
      have hpq_mem : q ∈ circleOfFlat D v p := List.contains_iff_mem.mp hpq
      refine ⟨hLtP q hpq_mem, ?_⟩
      have hSymm := hIndP (fun x => x < N ∧ sameCircleFlat D v x p = true)
        ⟨hp, List.contains_iff_mem.mpr hReflP⟩
        (fun x hx ⟨_, hxp⟩ => by
          have hy_lt : sigmaArcFlat D x < N := (hArc x hx).1
          have hz_lt : sigmaResFlat v x < N := (hRes x hx).1
          have hy_x : sameCircleFlat D v (sigmaArcFlat D x) x = true := by
            have h : sameCircleFlat D v (sigmaArcFlat D x) (sigmaArcFlat D (sigmaArcFlat D x)) = true :=
              List.contains_iff_mem.mpr ((hCore _ hy_lt).2.2.1 _ (hCore _ hy_lt).1).1
            rwa [(hArc x hx).2] at h
          have hz_x : sameCircleFlat D v (sigmaResFlat v x) x = true := by
            have h : sameCircleFlat D v (sigmaResFlat v x) (sigmaResFlat v (sigmaResFlat v x)) = true :=
              List.contains_iff_mem.mpr ((hCore _ hz_lt).2.2.1 _ (hCore _ hz_lt).1).2
            rwa [(hRes x hx).2] at h
          exact ⟨⟨hy_lt, hTrans _ hy_lt x p hy_x hxp⟩,
                 ⟨hz_lt, hTrans _ hz_lt x p hz_x hxp⟩⟩)
        q hpq_mem
      exact hSymm.2
    · intro P hPp hPstep q hpq
      exact hIndP P hPp hPstep q (List.contains_iff_mem.mp hpq)

  
  let mkExt (extOff : List ℕ) : List ℕ :=
    List.range (4 * n) ++ extOff.map (fun u => 4 * n + u)
  let extOffL : List ℕ := [0, 3, 7, 9, 10, 6]
  let extOffR : List ℕ := [4, 0, 3, 5, 9, 10]
  have hExtL_eq : extL = mkExt extOffL := rfl
  have hExtR_eq : extR = mkExt extOffR := rfl

  have hMkExt_len : ∀ extOff : List ℕ, extOff.length = 6 → (mkExt extOff).length = 4 * n + 6 := by
    intro extOff h6
    simp [mkExt, h6]

  have hMkExt_nodup : ∀ extOff : List ℕ, extOff.Nodup → (mkExt extOff).Nodup := by
    intro extOff hnd
    apply List.nodup_append.mpr
    refine ⟨List.nodup_range, hnd.map (fun a b h => by omega), ?_⟩
    intro x hx₁ y hy₂
    rw [List.mem_range] at hx₁
    rcases List.mem_map.mp hy₂ with ⟨u, _, rfl⟩
    omega

  have hMkExt_pre : ∀ (extOff : List ℕ) (k : ℕ), k < 4 * n → (mkExt extOff).getD k 0 = k := by
    intro extOff k hk
    have hk_range : k < (List.range (4 * n)).length := by simp [hk]
    have hk_len : k < (mkExt extOff).length := by simp [mkExt]; omega
    rw [List.getD_eq_getElem _ 0 hk_len, List.getElem_append_left hk_range, List.getElem_range]

  have hMkExt_suf : ∀ (extOff : List ℕ) (i : ℕ),
      extOff.length = 6 → i < 6 →
      (mkExt extOff).getD (4 * n + i) 0 = 4 * n + extOff.getD i 0 := by
    intro extOff i h6 hi
    have hi_off : i < extOff.length := by omega
    have hle : (List.range (4 * n)).length ≤ 4 * n + i := by simp
    have hk_len : 4 * n + i < (mkExt extOff).length := by simp [mkExt, h6]; omega
    rw [List.getD_eq_getElem _ 0 hk_len, List.getD_eq_getElem _ 0 hi_off,
      List.getElem_append_right hle]
    have hsub : (4 * n + i) - (List.range (4 * n)).length = i := by simp
    simp [hsub]

  have hMkExt_bd : ∀ (extOff : List ℕ),
      extOff.length = 6 → (∀ u ∈ extOff, u < 12) →
      ∀ k < 4 * n + 6, (mkExt extOff).getD k 0 < 4 * (n + 3) := by
    intro extOff h6 hbd k hk
    by_cases hk0 : k < 4 * n
    · rw [hMkExt_pre extOff k hk0]; omega
    · have hi : k - 4 * n < 6 := by omega
      have hkeq : k = 4 * n + (k - 4 * n) := by omega
      rw [hkeq, hMkExt_suf extOff (k - 4 * n) h6 hi]
      have hi_len : k - 4 * n < extOff.length := by omega
      rw [List.getD_eq_getElem _ 0 hi_len]
      have hu12 : extOff[k - 4 * n]'hi_len < 12 := hbd _ (List.getElem_mem hi_len)
      omega

  have hMkExt_not_mem_iff : ∀ (extOff : List ℕ),
      extOff.length = 6 →
      ∀ p < 4 * (n + 3),
        (∀ k < 4 * n + 6, p ≠ (mkExt extOff).getD k 0) ↔ (4 * n ≤ p ∧ p - 4 * n ∉ extOff) := by
    intro extOff h6 p hp
    constructor
    · intro hne
      have hp_ge : 4 * n ≤ p := by
        by_contra hlt
        have hlt' : p < 4 * n := by omega
        exact hne p (by omega) (hMkExt_pre extOff p hlt').symm
      refine ⟨hp_ge, ?_⟩
      intro hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
      have hi6 : i < 6 := by omega
      apply hne (4 * n + i) (by omega)
      rw [hMkExt_suf extOff i h6 hi6, List.getD_eq_getElem _ 0 hi, heq]
      omega
    · rintro ⟨hp_ge, hnot⟩ k hk heq
      by_cases hk0 : k < 4 * n
      · rw [hMkExt_pre extOff k hk0] at heq
        omega
      · have hi6 : k - 4 * n < 6 := by omega
        have hi_len : k - 4 * n < extOff.length := by omega
        have hkeq : k = 4 * n + (k - 4 * n) := by omega
        rw [hkeq, hMkExt_suf extOff (k - 4 * n) h6 hi6, List.getD_eq_getElem _ 0 hi_len] at heq
        apply hnot
        have hu_eq : p - 4 * n = extOff[k - 4 * n]'hi_len := by omega
        rw [hu_eq]
        exact List.getElem_mem hi_len

  
  let localRes3 : List Bool → ℕ → ℕ := fun t u =>
    let d := u / 4
    let j := u % 4
    let j' :=
      if t.getD d false then
        match j with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
      else
        match j with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
    4 * d + j'

  have hRes_base : ∀ (v₀ t₁ t₂ : List Bool) (p : ℕ),
      v₀.length = n → p < 4 * n →
      sigmaResFlat (v₀ ++ t₁) p = sigmaResFlat (v₀ ++ t₂) p ∧
      sigmaResFlat (v₀ ++ t₂) p < 4 * n := by
    intro v₀ t₁ t₂ p hv₀ hp
    have hr : p / 4 < v₀.length := by omega
    have hlen1 : p / 4 < (v₀ ++ t₁).length := by simp; omega
    have hlen2 : p / 4 < (v₀ ++ t₂).length := by simp; omega
    have hget1 : (v₀ ++ t₁).getD (p / 4) false = v₀[p / 4]'hr := by
      rw [List.getD_eq_getElem _ false hlen1, List.getElem_append_left hr]
    have hget2 : (v₀ ++ t₂).getD (p / 4) false = v₀[p / 4]'hr := by
      rw [List.getD_eq_getElem _ false hlen2, List.getElem_append_left hr]
    unfold sigmaResFlat
    dsimp only
    rw [hget1, hget2]
    refine ⟨rfl, ?_⟩
    have hj4 : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    generalize hb : v₀[p / 4]'hr = b
    rcases hj4 with hj | hj | hj | hj <;> cases b <;>
    · rw [hj]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

  have hRes_tangle : ∀ (v₀ t : List Bool) (u : ℕ),
      v₀.length = n → t.length = 3 → u < 12 →
      sigmaResFlat (v₀ ++ t) (4 * n + u) = 4 * n + localRes3 t u := by
    intro v₀ t u hv₀ ht hu
    have hdiv : (4 * n + u) / 4 = n + u / 4 := by omega
    have hmod : (4 * n + u) % 4 = u % 4 := by omega
    have hu_div : u / 4 < t.length := by omega
    have hle : v₀.length ≤ n + u / 4 := by omega
    have hlen : n + u / 4 < (v₀ ++ t).length := by simp [hv₀, ht]; omega
    have hget : (v₀ ++ t).getD (n + u / 4) false = t.getD (u / 4) false := by
      rw [List.getD_eq_getElem _ false hlen, List.getD_eq_getElem _ false hu_div,
        List.getElem_append_right hle]
      congr 1
      omega
    unfold sigmaResFlat
    dsimp only [localRes3]
    rw [hdiv, hmod, hget]
    have hj4 : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
    generalize hb : t.getD (u / 4) false = b
    rcases hj4 with hj | hj | hj | hj <;> cases b <;>
    · rw [hj]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

  
  let chain8 (f g : ℕ → ℕ) (u : ℕ) : List ℕ :=
    let u₁ := f u
    let u₂ := g u₁
    let u₃ := f u₂
    let u₄ := g u₃
    let u₅ := f u₄
    let u₆ := g u₅
    let u₇ := f u₆
    [u, u₁, u₂, u₃, u₄, u₅, u₆, u₇]

  let localReachBool (intArc : ℕ → ℕ) (t : List Bool) (u w : ℕ) : Bool :=
    (chain8 (localRes3 t) intArc u ++ chain8 intArc (localRes3 t) u).contains w

  have hChain8_sound : ∀ (D : PlanarDiagram) (v : List Bool) (f g : ℕ → ℕ) (u w : ℕ),
      (∀ x < 4 * D.length,
        sigmaArcFlat D x < 4 * D.length ∧ sigmaArcFlat D (sigmaArcFlat D x) = x) →
      D.length = n + 3 →
      (∀ x < 12, f x < 12 ∧ sameCircleFlat D v (4 * n + x) (4 * n + f x) = true) →
      (∀ x < 12, g x < 12 ∧ sameCircleFlat D v (4 * n + x) (4 * n + g x) = true) →
      u < 12 → w ∈ chain8 f g u →
      sameCircleFlat D v (4 * n + u) (4 * n + w) = true := by
    intro D v f g u w hArcD hLen hf hg hu hw
    have hp0 : 4 * n + u < 4 * D.length := by omega
    have hC0 := hCircleProps D hArcD v (4 * n + u) hp0
    have hNext : ∀ {x : ℕ} {fn : ℕ → ℕ},
        (x < 12 ∧ sameCircleFlat D v (4 * n + u) (4 * n + x) = true) →
        (∀ y < 12, fn y < 12 ∧ sameCircleFlat D v (4 * n + y) (4 * n + fn y) = true) →
        (fn x < 12 ∧ sameCircleFlat D v (4 * n + u) (4 * n + fn x) = true) := by
      intro x fn hx hfn
      exact ⟨(hfn x hx.1).1, hC0.2.2.2.2.1 _ _ hx.2 (hfn x hx.1).2⟩
    have s0 : u < 12 ∧ sameCircleFlat D v (4 * n + u) (4 * n + u) = true := ⟨hu, hC0.1⟩
    have s1 := hNext s0 hf
    have s2 := hNext s1 hg
    have s3 := hNext s2 hf
    have s4 := hNext s3 hg
    have s5 := hNext s4 hf
    have s6 := hNext s5 hg
    have s7 := hNext s6 hf
    dsimp only [chain8] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s0.2
    · exact s1.2
    · exact s2.2
    · exact s3.2
    · exact s4.2
    · exact s5.2
    · exact s6.2
    · exact s7.2

  have hLocalReach_sound : ∀ (D : PlanarDiagram) (extOff : List ℕ) (intArc : ℕ → ℕ)
      (v₀ t : List Bool) (u w : ℕ),
      (∀ x < 4 * D.length,
        sigmaArcFlat D x < 4 * D.length ∧ sigmaArcFlat D (sigmaArcFlat D x) = x) →
      D.length = n + 3 →
      (∀ x < 12, x ∉ extOff → sigmaArcFlat D (4 * n + x) = 4 * n + intArc x) →
      (∀ x < 12, intArc x < 12 ∧ (x ∈ extOff → intArc x = x)) →
      v₀.length = n → t.length = 3 → u < 12 →
      localReachBool intArc t u w = true →
      sameCircleFlat D (v₀ ++ t) (4 * n + u) (4 * n + w) = true := by
    intro D extOff intArc v₀ t u w hArcD hLen hIntEq hIntProp hv₀ ht hu hReach
    have hf : ∀ x < 12, localRes3 t x < 12 ∧
        sameCircleFlat D (v₀ ++ t) (4 * n + x) (4 * n + localRes3 t x) = true := by
      intro x hx
      have hlt : localRes3 t x < 12 := by
        have hj4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        dsimp only [localRes3]
        generalize hb : t.getD (x / 4) false = b
        rcases hj4 with hj | hj | hj | hj <;> cases b <;>
        · rw [hj]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      have hpx : 4 * n + x < 4 * D.length := by omega
      have hCx := hCircleProps D hArcD (v₀ ++ t) (4 * n + x) hpx
      refine ⟨hlt, ?_⟩
      rw [← hRes_tangle v₀ t x hv₀ ht hx]
      exact hCx.2.2.1
    have hg : ∀ x < 12, intArc x < 12 ∧
        sameCircleFlat D (v₀ ++ t) (4 * n + x) (4 * n + intArc x) = true := by
      intro x hx
      have hpx : 4 * n + x < 4 * D.length := by omega
      have hCx := hCircleProps D hArcD (v₀ ++ t) (4 * n + x) hpx
      refine ⟨(hIntProp x hx).1, ?_⟩
      by_cases hmem : x ∈ extOff
      · rw [(hIntProp x hx).2 hmem]
        exact hCx.1
      · rw [← hIntEq x hx hmem]
        exact hCx.2.1
    dsimp only [localReachBool] at hReach
    rw [List.contains_iff_mem, List.mem_append] at hReach
    rcases hReach with hw1 | hw2
    · exact hChain8_sound D (v₀ ++ t) (localRes3 t) intArc u w hArcD hLen hf hg hu hw1
    · exact hChain8_sound D (v₀ ++ t) intArc (localRes3 t) u w hArcD hLen hg hf hu hw2

  
  let intArcL : ℕ → ℕ := fun u =>
    match u with
    | 1 => 8 | 8 => 1 | 2 => 4 | 4 => 2 | 5 => 11 | 11 => 5 | _ => u
  let intArcR : ℕ → ℕ := fun u =>
    match u with
    | 1 => 7 | 7 => 1 | 2 => 11 | 11 => 2 | 6 => 8 | 8 => 6 | _ => u

  have hIntEqL : ∀ u < 12, u ∉ extOffL → sigmaArcFlat D_L (4 * n + u) = 4 * n + intArcL u := by
    intro u hu hnot
    interval_cases u
    · exfalso; apply hnot; decide
    · exact hIntL.1
    · exact hIntL.2.2.1
    · exfalso; apply hnot; decide
    · exact hIntL.2.2.2.1
    · exact hIntL.2.2.2.2.1
    · exfalso; apply hnot; decide
    · exfalso; apply hnot; decide
    · exact hIntL.2.1
    · exfalso; apply hnot; decide
    · exfalso; apply hnot; decide
    · exact hIntL.2.2.2.2.2

  have hIntEqR : ∀ u < 12, u ∉ extOffR → sigmaArcFlat D_R (4 * n + u) = 4 * n + intArcR u := by
    intro u hu hnot
    interval_cases u
    · exfalso; apply hnot; decide
    · exact hIntR.1
    · exact hIntR.2.2.1
    · exfalso; apply hnot; decide
    · exfalso; apply hnot; decide
    · exfalso; apply hnot; decide
    · exact hIntR.2.2.2.2.1
    · exact hIntR.2.1
    · exact hIntR.2.2.2.2.2
    · exfalso; apply hnot; decide
    · exfalso; apply hnot; decide
    · exact hIntR.2.2.2.1

  have hIntPropL : ∀ x < 12, intArcL x < 12 ∧ (x ∈ extOffL → intArcL x = x) := by decide
  have hIntPropR : ∀ x < 12, intArcR x < 12 ∧ (x ∈ extOffR → intArcR x = x) := by decide

  
  have hTransfer : ∀ (D₁ D₂ : PlanarDiagram) (extOff₁ extOff₂ : List ℕ)
      (intArc₁ intArc₂ : ℕ → ℕ) (v₀ t₁ t₂ : List Bool) (tab₁ tab₂ : List ℕ),
      (∀ x < 4 * D₁.length,
        sigmaArcFlat D₁ x < 4 * D₁.length ∧ sigmaArcFlat D₁ (sigmaArcFlat D₁ x) = x) →
      D₁.length = n + 3 →
      (∀ x < 4 * D₂.length,
        sigmaArcFlat D₂ x < 4 * D₂.length ∧ sigmaArcFlat D₂ (sigmaArcFlat D₂ x) = x) →
      D₂.length = n + 3 →
      extOff₁.length = 6 → (∀ u ∈ extOff₁, u < 12) →
      extOff₂.length = 6 → (∀ u ∈ extOff₂, u < 12) →
      (∀ u < 12, u ∉ extOff₁ → sigmaArcFlat D₁ (4 * n + u) = 4 * n + intArc₁ u) →
      (∀ u < 12, intArc₁ u < 12 ∧ (u ∈ extOff₁ → intArc₁ u = u)) →
      (∀ u < 12, u ∉ extOff₂ → sigmaArcFlat D₂ (4 * n + u) = 4 * n + intArc₂ u) →
      (∀ u < 12, intArc₂ u < 12 ∧ (u ∈ extOff₂ → intArc₂ u = u)) →
      v₀.length = n → t₁.length = 3 → t₂.length = 3 →
      (∀ u < 12, tab₁.getD u 0 < 6 ∧
        tab₁.getD (localRes3 t₁ u) 0 = tab₁.getD u 0 ∧
        (u ∉ extOff₁ → tab₁.getD (intArc₁ u) 0 = tab₁.getD u 0)) →
      (∀ u < 12, tab₂.getD u 0 < 6 ∧
        localReachBool intArc₂ t₂ u (extOff₂.getD (tab₂.getD u 0) 0) = true) →
      (∀ i < 6, tab₁.getD (extOff₁.getD i 0) 0 = tab₂.getD (extOff₂.getD i 0) 0) →
      (∀ k < 4 * n + 6, ∃ k' < 4 * n + 6,
        sigmaArcFlat D₁ ((mkExt extOff₁).getD k 0) = (mkExt extOff₁).getD k' 0 ∧
        sigmaArcFlat D₂ ((mkExt extOff₂).getD k 0) = (mkExt extOff₂).getD k' 0) →
      ∀ j₁ < 4 * n + 6, ∀ j₂ < 4 * n + 6,
        sameCircleFlat D₁ (v₀ ++ t₁) ((mkExt extOff₁).getD j₁ 0) ((mkExt extOff₁).getD j₂ 0) = true →
        sameCircleFlat D₂ (v₀ ++ t₂) ((mkExt extOff₂).getD j₁ 0) ((mkExt extOff₂).getD j₂ 0) = true := by
    intro D₁ D₂ extOff₁ extOff₂ intArc₁ intArc₂ v₀ t₁ t₂ tab₁ tab₂
      hA₁ hL₁ hA₂ hL₂ h6₁ hBd₁ h6₂ hBd₂ hIE₁ hIP₁ hIE₂ hIP₂ hv₀ ht₁ ht₂
      hTab₁ hTab₂ hBdry hExtP j₁ hj₁ j₂ hj₂ hSC₁
    let v₁ := v₀ ++ t₁
    let v₂ := v₀ ++ t₂
    let ext₁ := mkExt extOff₁
    let ext₂ := mkExt extOff₂
    let π₁ : ℕ → ℕ := fun p => if p < 4 * n then p else 4 * n + tab₁.getD (p - 4 * n) 0
    let f : ℕ → ℕ := fun p => ext₂.getD (π₁ p) 0
    have hπ₁_bd : ∀ p < 4 * (n + 3), π₁ p < 4 * n + 6 := by
      intro p hp
      dsimp only [π₁]
      split_ifs with hp0
      · omega
      · have hu : p - 4 * n < 12 := by omega
        have hb := (hTab₁ (p - 4 * n) hu).1
        omega
    have hf_bd : ∀ p < 4 * (n + 3), f p < 4 * D₂.length := by
      intro p hp
      dsimp only [f, ext₂]
      have h := hMkExt_bd extOff₂ h6₂ hBd₂ (π₁ p) (hπ₁_bd p hp)
      omega
    have hExt₂_bd : ∀ k < 4 * n + 6, ext₂.getD k 0 < 4 * D₂.length := by
      intro k hk
      dsimp only [ext₂]
      have h := hMkExt_bd extOff₂ h6₂ hBd₂ k hk
      omega
    have hAlign : ∀ k < 4 * n + 6, sameCircleFlat D₂ v₂ (ext₂.getD k 0) (f (ext₁.getD k 0)) = true := by
      intro k hk
      by_cases hk0 : k < 4 * n
      · have he₁ : ext₁.getD k 0 = k := hMkExt_pre extOff₁ k hk0
        have he₂ : ext₂.getD k 0 = k := hMkExt_pre extOff₂ k hk0
        have hf_k : f (ext₁.getD k 0) = k := by
          dsimp only [f, π₁]
          rw [he₁, if_pos hk0, he₂]
        rw [he₂, hf_k]
        exact (hCircleProps D₂ hA₂ v₂ k (by omega)).1
      · have hi : k - 4 * n < 6 := by omega
        have hkeq : k = 4 * n + (k - 4 * n) := by omega
        set i := k - 4 * n
        have he₁ : ext₁.getD (4 * n + i) 0 = 4 * n + extOff₁.getD i 0 :=
          hMkExt_suf extOff₁ i h6₁ hi
        have he₂ : ext₂.getD (4 * n + i) 0 = 4 * n + extOff₂.getD i 0 :=
          hMkExt_suf extOff₂ i h6₂ hi
        have hnot_lt : ¬ (4 * n + extOff₁.getD i 0 < 4 * n) := by omega
        have hsub₁ : (4 * n + extOff₁.getD i 0) - 4 * n = extOff₁.getD i 0 := by omega
        have hu₂_lt : extOff₂.getD i 0 < 12 := by
          have hi_len : i < extOff₂.length := by omega
          rw [List.getD_eq_getElem _ 0 hi_len]
          exact hBd₂ _ (List.getElem_mem hi_len)
        have hT₂ := hTab₂ (extOff₂.getD i 0) hu₂_lt
        have hf_eq : f (ext₁.getD (4 * n + i) 0) =
            4 * n + extOff₂.getD (tab₂.getD (extOff₂.getD i 0) 0) 0 := by
          dsimp only [f, π₁]
          rw [he₁, if_neg hnot_lt, hsub₁, hBdry i hi,
            hMkExt_suf extOff₂ (tab₂.getD (extOff₂.getD i 0) 0) h6₂ hT₂.1]
        rw [hkeq, he₂, hf_eq]
        exact hLocalReach_sound D₂ extOff₂ intArc₂ v₀ t₂
          (extOff₂.getD i 0) (extOff₂.getD (tab₂.getD (extOff₂.getD i 0) 0) 0)
          hA₂ hL₂ hIE₂ hIP₂ hv₀ ht₂ hu₂_lt hT₂.2
    let p₀ := ext₁.getD j₁ 0
    have hp₀_lt1 : p₀ < 4 * D₁.length := by
      dsimp only [p₀, ext₁]
      have h := hMkExt_bd extOff₁ h6₁ hBd₁ j₁ hj₁
      omega
    have hp₀_lt : p₀ < 4 * (n + 3) := by omega
    have hC₁ := hCircleProps D₁ hA₁ v₁ p₀ hp₀_lt1
    have hfp₀_lt : f p₀ < 4 * D₂.length := hf_bd p₀ hp₀_lt
    have hC₂_p₀ := hCircleProps D₂ hA₂ v₂ (f p₀) hfp₀_lt
    have hInd : sameCircleFlat D₂ v₂ (f p₀) (f (ext₁.getD j₂ 0)) = true := by
      apply hC₁.2.2.2.2.2 (fun x => sameCircleFlat D₂ v₂ (f p₀) (f x) = true) hC₂_p₀.1
      · intro x hx_len hPx
        have hx_lt : x < 4 * (n + 3) := by omega
        have hfx_lt : f x < 4 * D₂.length := hf_bd x hx_lt
        have hC₂_fx := hCircleProps D₂ hA₂ v₂ (f x) hfx_lt
        refine ⟨hC₂_p₀.2.2.2.2.1 (f x) _ hPx ?_, hC₂_p₀.2.2.2.2.1 (f x) _ hPx ?_⟩
        · 
          by_cases hAllNe : ∀ k < 4 * n + 6, x ≠ ext₁.getD k 0
          · obtain ⟨hx_ge, hx_not⟩ := (hMkExt_not_mem_iff extOff₁ h6₁ x hx_lt).mp hAllNe
            have hu : x - 4 * n < 12 := by omega
            have hxeq : x = 4 * n + (x - 4 * n) := by omega
            have hArcEq : sigmaArcFlat D₁ x = 4 * n + intArc₁ (x - 4 * n) := by
              conv_lhs => rw [hxeq]
              exact hIE₁ (x - 4 * n) hu hx_not
            have hfeq : f (sigmaArcFlat D₁ x) = f x := by
              dsimp only [f, π₁]
              rw [hArcEq, if_neg (by omega), if_neg (by omega)]
              have hsub : (4 * n + intArc₁ (x - 4 * n)) - 4 * n = intArc₁ (x - 4 * n) := by omega
              rw [hsub, (hTab₁ (x - 4 * n) hu).2.2 hx_not]
            rw [hfeq]
            exact hC₂_fx.1
          · push_neg at hAllNe
            rcases hAllNe with ⟨k, hk, rfl⟩
            obtain ⟨k', hk', hArc₁k, hArc₂k⟩ := hExtP k hk
            have hC₂_ek := hCircleProps D₂ hA₂ v₂ (ext₂.getD k 0) (hExt₂_bd k hk)
            have hSymm_k : sameCircleFlat D₂ v₂ (f (ext₁.getD k 0)) (ext₂.getD k 0) = true :=
              (hC₂_ek.2.2.2.1 _ (hAlign k hk)).2
            have hEdge_k : sameCircleFlat D₂ v₂ (ext₂.getD k 0) (ext₂.getD k' 0) = true := by
              rw [← hArc₂k]
              exact hC₂_ek.2.1
            have hStep_k' : sameCircleFlat D₂ v₂ (ext₂.getD k 0) (f (sigmaArcFlat D₁ (ext₁.getD k 0))) = true := by
              rw [hArc₁k]
              exact hC₂_ek.2.2.2.2.1 _ _ hEdge_k (hAlign k' hk')
            exact hC₂_fx.2.2.2.2.1 _ _ hSymm_k hStep_k'
        · 
          by_cases hx0 : x < 4 * n
          · obtain ⟨hResEq, hResLt⟩ := hRes_base v₀ t₁ t₂ x hv₀ hx0
            have hfx : f x = x := by
              dsimp only [f, π₁]
              rw [if_pos hx0, hMkExt_pre extOff₂ x hx0]
            have hfRes : f (sigmaResFlat v₁ x) = sigmaResFlat v₂ x := by
              dsimp only [f, π₁]
              rw [hResEq, if_pos hResLt, hMkExt_pre extOff₂ (sigmaResFlat v₂ x) hResLt]
            rw [hfx, hfRes]
            exact (hCircleProps D₂ hA₂ v₂ x (by omega)).2.2.1
          · have hu : x - 4 * n < 12 := by omega
            have hxeq : x = 4 * n + (x - 4 * n) := by omega
            have hResEq : sigmaResFlat v₁ x = 4 * n + localRes3 t₁ (x - 4 * n) := by
              dsimp only [v₁]
              conv_lhs => rw [hxeq]
              exact hRes_tangle v₀ t₁ (x - 4 * n) hv₀ ht₁ hu
            have hfeq : f (sigmaResFlat v₁ x) = f x := by
              dsimp only [f, π₁]
              rw [hResEq, if_neg (by omega), if_neg hx0]
              have hsub : (4 * n + localRes3 t₁ (x - 4 * n)) - 4 * n = localRes3 t₁ (x - 4 * n) := by omega
              rw [hsub, (hTab₁ (x - 4 * n) hu).2.1]
            rw [hfeq]
            exact hC₂_fx.1
      · exact hSC₁
    have hC₂_j₁ := hCircleProps D₂ hA₂ v₂ (ext₂.getD j₁ 0) (hExt₂_bd j₁ hj₁)
    have hC₂_j₂ := hCircleProps D₂ hA₂ v₂ (ext₂.getD j₂ 0) (hExt₂_bd j₂ hj₂)
    have hSymm_j₂ : sameCircleFlat D₂ v₂ (f (ext₁.getD j₂ 0)) (ext₂.getD j₂ 0) = true :=
      (hC₂_j₂.2.2.2.1 _ (hAlign j₂ hj₂)).2
    exact hC₂_j₁.2.2.2.2.1 _ _ (hAlign j₁ hj₁) (hC₂_p₀.2.2.2.2.1 _ _ hInd hSymm_j₂)

  
  have hLocalComp : ∀ (D : PlanarDiagram) (extOff : List ℕ) (intArc : ℕ → ℕ)
      (idx001 idx100 : List ℕ) (i₀ i₉ : ℕ),
      (∀ x < 4 * D.length,
        sigmaArcFlat D x < 4 * D.length ∧ sigmaArcFlat D (sigmaArcFlat D x) = x) →
      D.length = n + 3 →
      extOff.length = 6 → extOff.Nodup → (∀ u ∈ extOff, u < 12) →
      (∀ u < 12, u ∉ extOff → sigmaArcFlat D (4 * n + u) = 4 * n + intArc u) →
      (∀ u < 12, intArc u < 12 ∧ (u ∈ extOff → intArc u = u)) →
      1 ∉ extOff →
      (∀ u < 12, u ∉ extOff →
        intArc u ∉ extOff ∧
        localRes3 [true, false, true] u < 12 ∧
        localRes3 [true, false, true] u ∉ extOff ∧
        localReachBool intArc [true, false, true] 1 u = true ∧
        localReachBool intArc [false, false, true] u 0 = true ∧
        localReachBool intArc [true, false, false] u 9 = true) →
      i₀ < 6 → extOff.getD i₀ 0 = 0 →
      i₉ < 6 → extOff.getD i₉ 0 = 9 →
      (∀ u < 12, idx001.getD u 0 < 6 ∧
        idx001.getD (localRes3 [false, false, true] u) 0 = idx001.getD u 0 ∧
        (u ∉ extOff → idx001.getD (intArc u) 0 = idx001.getD u 0) ∧
        localReachBool intArc [false, false, true] u (extOff.getD (idx001.getD u 0) 0) = true) →
      (∀ u < 12, idx100.getD u 0 < 6 ∧
        idx100.getD (localRes3 [true, false, false] u) 0 = idx100.getD u 0 ∧
        (u ∉ extOff → idx100.getD (intArc u) 0 = idx100.getD u 0) ∧
        localReachBool intArc [true, false, false] u (extOff.getD (idx100.getD u 0) 0) = true) →
      (∀ i < 6, idx001.getD (extOff.getD i 0) 0 = idx100.getD (extOff.getD i 0) 0) →
      (∀ k < 4 * n + 6, ∃ k' < 4 * n + 6,
        sigmaArcFlat D ((mkExt extOff).getD k 0) = (mkExt extOff).getD k' 0) →
      R3LocalCompSpec n D (mkExt extOff) := by
    intro D extOff intArc idx001 idx100 i₀ i₉ hArcD hLen h6 hnd hBd hIE hIP
      h1not hLoop i₀lt hi₀ i₉lt hi₉ hIdx001 hIdx100 hBdry01 hExtSingle
    refine ⟨hMkExt_len extOff h6, hMkExt_nodup extOff hnd, hMkExt_bd extOff h6 hBd, ?_⟩
    intro v₀ hv₀
    let v₁₀₀ := v₀ ++ [true, false, false]
    let v₁₀₁ := v₀ ++ [true, false, true]
    let v₀₀₁ := v₀ ++ [false, false, true]
    have h4n1_lt : 4 * n + 1 < 4 * D.length := by omega
    have hC_loop := hCircleProps D hArcD v₁₀₁ (4 * n + 1) h4n1_lt
    have hLoopChar : ∀ p < 4 * (n + 3),
        (circleOfFlat D v₁₀₁ (4 * n + 1)).contains p = true ↔
          (4 * n ≤ p ∧ p - 4 * n ∉ extOff) := by
      intro p hp
      change sameCircleFlat D v₁₀₁ (4 * n + 1) p = true ↔ _
      constructor
      · intro hSC
        have hInd : 4 * n ≤ p ∧ p < 4 * (n + 3) ∧ p - 4 * n ∉ extOff := by
          apply hC_loop.2.2.2.2.2
            (fun x => 4 * n ≤ x ∧ x < 4 * (n + 3) ∧ x - 4 * n ∉ extOff)
            ⟨by omega, by omega, by simpa using h1not⟩
          · rintro x hx_len ⟨hx_ge, hx_lt, hx_not⟩
            have hu : x - 4 * n < 12 := by omega
            have hxeq : x = 4 * n + (x - 4 * n) := by omega
            have hL := hLoop (x - 4 * n) hu hx_not
            have hIA_lt : intArc (x - 4 * n) < 12 := (hIP (x - 4 * n) hu).1
            have hArcX : sigmaArcFlat D x = 4 * n + intArc (x - 4 * n) := by
              conv_lhs => rw [hxeq]
              exact hIE (x - 4 * n) hu hx_not
            have hResX : sigmaResFlat v₁₀₁ x = 4 * n + localRes3 [true, false, true] (x - 4 * n) := by
              dsimp only [v₁₀₁]
              conv_lhs => rw [hxeq]
              exact hRes_tangle v₀ [true, false, true] (x - 4 * n) hv₀ rfl hu
            refine ⟨?_, ?_⟩
            · rw [hArcX]
              exact ⟨by omega, by omega, by simpa using hL.1⟩
            · rw [hResX]
              have hR_lt := hL.2.1
              exact ⟨by omega, by omega, by simpa using hL.2.2.1⟩
          · exact hSC
        exact ⟨hInd.1, hInd.2.2⟩
      · rintro ⟨hp_ge, hp_not⟩
        have hu : p - 4 * n < 12 := by omega
        have hpeq : p = 4 * n + (p - 4 * n) := by omega
        rw [hpeq]
        exact hLocalReach_sound D extOff intArc v₀ [true, false, true] 1 (p - 4 * n)
          hArcD hLen hIE hIP hv₀ rfl (by decide) (hLoop (p - 4 * n) hu hp_not).2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact (hLoopChar p hp).trans (hMkExt_not_mem_iff extOff h6 p hp).symm
    · refine ⟨4 * n + i₀, by omega, ?_⟩
      rw [hMkExt_suf extOff i₀ h6 i₀lt, hi₀]
      omega
    · refine ⟨4 * n + i₉, by omega, ?_⟩
      rw [hMkExt_suf extOff i₉ h6 i₉lt, hi₉]
    · intro p hp hmem
      obtain ⟨hp_ge, hp_not⟩ := (hLoopChar p hp).mp hmem
      have hu : p - 4 * n < 12 := by omega
      have hpeq : p = 4 * n + (p - 4 * n) := by omega
      have hL := hLoop (p - 4 * n) hu hp_not
      refine ⟨?_, ?_⟩
      · have h0 := hLocalReach_sound D extOff intArc v₀ [false, false, true] (p - 4 * n) 0
          hArcD hLen hIE hIP hv₀ rfl hu hL.2.2.2.2.1
        rw [Nat.add_zero] at h0
        rwa [← hpeq] at h0
      · have h9 := hLocalReach_sound D extOff intArc v₀ [true, false, false] (p - 4 * n) 9
          hArcD hLen hIE hIP hv₀ rfl hu hL.2.2.2.2.2
        rwa [← hpeq] at h9
    · intro j₁ hj₁ j₂ hj₂
      have hExtSelf : ∀ k < 4 * n + 6, ∃ k' < 4 * n + 6,
          sigmaArcFlat D ((mkExt extOff).getD k 0) = (mkExt extOff).getD k' 0 ∧
          sigmaArcFlat D ((mkExt extOff).getD k 0) = (mkExt extOff).getD k' 0 := by
        intro k hk
        obtain ⟨k', hk', heq⟩ := hExtSingle k hk
        exact ⟨k', hk', heq, heq⟩
      apply Bool.eq_iff_iff.mpr
      constructor
      · exact hTransfer D D extOff extOff intArc intArc v₀
          [false, false, true] [true, false, false] idx001 idx100
          hArcD hLen hArcD hLen h6 hBd h6 hBd hIE hIP hIE hIP hv₀ rfl rfl
          (fun u hu => ⟨(hIdx001 u hu).1, (hIdx001 u hu).2.1, (hIdx001 u hu).2.2.1⟩)
          (fun u hu => ⟨(hIdx100 u hu).1, (hIdx100 u hu).2.2.2⟩)
          hBdry01 hExtSelf j₁ hj₁ j₂ hj₂
      · exact hTransfer D D extOff extOff intArc intArc v₀
          [true, false, false] [false, false, true] idx100 idx001
          hArcD hLen hArcD hLen h6 hBd h6 hBd hIE hIP hIE hIP hv₀ rfl rfl
          (fun u hu => ⟨(hIdx100 u hu).1, (hIdx100 u hu).2.1, (hIdx100 u hu).2.2.1⟩)
          (fun u hu => ⟨(hIdx001 u hu).1, (hIdx001 u hu).2.2.2⟩)
          (fun i hi => (hBdry01 i hi).symm) hExtSelf j₁ hj₁ j₂ hj₂

  have hLocL : R3LocalCompSpec n D_L extL := by
    rw [hExtL_eq]
    exact hLocalComp D_L extOffL intArcL
      [0, 0, 0, 0, 0, 0, 2, 2, 0, 3, 3, 0]
      [0, 3, 3, 0, 3, 3, 2, 2, 3, 3, 3, 3]
      0 3 hArcL hLenL rfl (by decide) (by decide) hIntEqL hIntPropL
      (by decide) (by decide) (by decide) rfl (by decide) rfl
      (by decide) (by decide) (by decide)
      (fun k hk => by
        obtain ⟨k', hk', hL, _⟩ := hExtPair k hk
        exact ⟨k', hk', hL⟩)

  have hLocR : R3LocalCompSpec n D_R extR := by
    rw [hExtR_eq]
    exact hLocalComp D_R extOffR intArcR
      [1, 1, 1, 1, 0, 0, 1, 1, 1, 4, 4, 1]
      [1, 4, 4, 1, 0, 0, 4, 4, 4, 4, 4, 4]
      1 4 hArcR hLenR rfl (by decide) (by decide) hIntEqR hIntPropR
      (by decide) (by decide) (by decide) rfl (by decide) rfl
      (by decide) (by decide) (by decide)
      (fun k hk => by
        obtain ⟨k', hk', _, hR⟩ := hExtPair k hk
        exact ⟨k', hk', hR⟩)

  
  have hExtPre : ∀ k < 4 * n, extL.getD k 0 = k ∧ extR.getD k 0 = k := by
    intro k hk
    exact ⟨hMkExt_pre extOffL k hk, hMkExt_pre extOffR k hk⟩

  
  have hSignMapEq : D_L.map crossingIsPos = D_R.map crossingIsPos := by
    apply List.ext_getElem
    · simp [hLenL, hLenR]
    · intro i hiL hiR
      simp only [List.getElem_map]
      have hi : i < n + 3 := by simp [hLenL] at hiL; exact hiL
      have hiDL : i < D_L.length := by omega
      have hiDR : i < D_R.length := by omega
      have hgetL : D_L[i]'hiDL = D_L.getD i (0, 0, 0, 0, true) :=
        (List.getD_eq_getElem D_L (0, 0, 0, 0, true) hiDL).symm
      have hgetR : D_R[i]'hiDR = D_R.getD i (0, 0, 0, 0, true) :=
        (List.getD_eq_getElem D_R (0, 0, 0, 0, true) hiDR).symm
      rw [hgetL, hgetR]
      by_cases hin : i < n
      · rw [hBaseEq i hin]
      · have hk3 : i - n < 3 := by omega
        have hieq : i = n + (i - n) := by omega
        rw [hieq, (hPos3 (i - n) hk3).1, (hPos3 (i - n) hk3).2]

  have hFilterMapLen : ∀ (D : PlanarDiagram) (g : Bool → Bool),
      (D.filter (fun c => g (crossingIsPos c))).length = ((D.map crossingIsPos).filter g).length := by
    intro D g
    induction D with
    | nil => rfl
    | cons c cs ih =>
        simp only [List.map_cons, List.filter_cons]
        split <;> simp [ih]

  have hSignCounts : numPosCrossings D_L = numPosCrossings D_R ∧
      numNegCrossings D_L = numNegCrossings D_R := by
    refine ⟨?_, ?_⟩
    · unfold numPosCrossings
      change (D_L.filter (fun c => id (crossingIsPos c))).length =
        (D_R.filter (fun c => id (crossingIsPos c))).length
      rw [hFilterMapLen D_L id, hFilterMapLen D_R id, hSignMapEq]
    · unfold numNegCrossings
      change (D_L.filter (fun c => (! ·) (crossingIsPos c))).length =
        (D_R.filter (fun c => (! ·) (crossingIsPos c))).length
      rw [hFilterMapLen D_L (! ·), hFilterMapLen D_R (! ·), hSignMapEq]

  
  have hSurvSwap : ∀ t : List Bool, isR3SurvTail t = true →
      t.length = 3 ∧
      (r3TailSwap t).length = 3 ∧
      isR3SurvTail (r3TailSwap t) = true ∧
      r3TailSwap (r3TailSwap t) = t ∧
      ((r3TailSwap t).filter (fun b => b)).length = (t.filter (fun b => b)).length := by
    intro t ht
    unfold isR3SurvTail at ht
    simp only [Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht with (((rfl | rfl) | rfl) | rfl) | rfl <;> decide

  
  let tangleStrandIdxL : List Bool → List ℕ := fun t =>
    if t == [false, false, false] then [0, 0, 1, 1, 1, 1, 2, 2, 0, 0, 1, 1]
    else if t == [true, false, false] then [0, 3, 3, 0, 3, 3, 2, 2, 3, 3, 3, 3]
    else if t == [false, true, false] then [0, 0, 1, 1, 1, 4, 4, 1, 0, 0, 4, 4]
    else if t == [true, true, false] then [0, 2, 2, 0, 2, 4, 4, 2, 2, 2, 4, 4]
    else [0, 0, 1, 1, 1, 0, 0, 1, 0, 3, 3, 0]

  let tangleStrandIdxR : List Bool → List ℕ := fun t =>
    if t == [false, false, false] then [1, 1, 2, 2, 0, 0, 1, 1, 1, 1, 2, 2]
    else if t == [false, true, false] then [0, 0, 2, 2, 0, 3, 3, 0, 3, 3, 2, 2]
    else if t == [true, false, false] then [1, 4, 4, 1, 0, 0, 4, 4, 4, 4, 4, 4]
    else if t == [false, true, true] then [0, 0, 2, 2, 0, 2, 2, 0, 2, 4, 4, 2]
    else [1, 0, 0, 1, 0, 3, 3, 0, 3, 3, 0, 0]

  have hFiveTail : ∀ v₀ : List Bool, v₀.length = n → ∀ t_L : List Bool, isR3SurvTail t_L = true →
      let v_L := v₀ ++ t_L
      let v_R := v₀ ++ r3TailSwap t_L
      (∀ p < 4 * (n + 3), ∃ k < 4 * n + 6, sameCircleFlat D_L v_L p (extL.getD k 0) = true) ∧
      (∀ p' < 4 * (n + 3), ∃ k < 4 * n + 6, sameCircleFlat D_R v_R p' (extR.getD k 0) = true) ∧
      (∀ j₁ < 4 * n + 6, ∀ j₂ < 4 * n + 6,
        sameCircleFlat D_L v_L (extL.getD j₁ 0) (extL.getD j₂ 0) =
          sameCircleFlat D_R v_R (extR.getD j₁ 0) (extR.getD j₂ 0)) := by
    intro v₀ hv₀ t_L htL
    let t_R := r3TailSwap t_L
    let tabL := tangleStrandIdxL t_L
    let tabR := tangleStrandIdxR t_R
    have hTabData :
        t_L.length = 3 ∧ t_R.length = 3 ∧
        (∀ u < 12, tabL.getD u 0 < 6 ∧
          tabL.getD (localRes3 t_L u) 0 = tabL.getD u 0 ∧
          (u ∉ extOffL → tabL.getD (intArcL u) 0 = tabL.getD u 0) ∧
          localReachBool intArcL t_L u (extOffL.getD (tabL.getD u 0) 0) = true) ∧
        (∀ u < 12, tabR.getD u 0 < 6 ∧
          tabR.getD (localRes3 t_R u) 0 = tabR.getD u 0 ∧
          (u ∉ extOffR → tabR.getD (intArcR u) 0 = tabR.getD u 0) ∧
          localReachBool intArcR t_R u (extOffR.getD (tabR.getD u 0) 0) = true) ∧
        (∀ i < 6, tabL.getD (extOffL.getD i 0) 0 = tabR.getD (extOffR.getD i 0) 0) := by
      dsimp only [t_R, tabL, tabR]
      unfold isR3SurvTail at htL
      simp only [Bool.or_eq_true, beq_iff_eq] at htL
      rcases htL with (((rfl | rfl) | rfl) | rfl) | rfl <;> decide
    rcases hTabData with ⟨htL_len, htR_len, hTL, hTR, hBdryLR⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      by_cases hp0 : p < 4 * n
      · refine ⟨p, by omega, ?_⟩
        rw [hExtL_eq, hMkExt_pre extOffL p hp0]
        exact (hCircleProps D_L hArcL (v₀ ++ t_L) p (by omega)).1
      · set u := p - 4 * n
        have hu : u < 12 := by omega
        have hpeq : p = 4 * n + u := by omega
        obtain ⟨hi6, _, _, hRch⟩ := hTL u hu
        refine ⟨4 * n + tabL.getD u 0, by omega, ?_⟩
        have hGoal := hLocalReach_sound D_L extOffL intArcL v₀ t_L u
          (extOffL.getD (tabL.getD u 0) 0) hArcL hLenL hIntEqL hIntPropL hv₀ htL_len hu hRch
        rwa [← hpeq, ← hMkExt_suf extOffL (tabL.getD u 0) rfl hi6, ← hExtL_eq] at hGoal
    · intro p' hp'
      by_cases hp0 : p' < 4 * n
      · refine ⟨p', by omega, ?_⟩
        rw [hExtR_eq, hMkExt_pre extOffR p' hp0]
        exact (hCircleProps D_R hArcR (v₀ ++ r3TailSwap t_L) p' (by omega)).1
      · set u := p' - 4 * n
        have hu : u < 12 := by omega
        have hpeq : p' = 4 * n + u := by omega
        obtain ⟨hi6, _, _, hRch⟩ := hTR u hu
        refine ⟨4 * n + tabR.getD u 0, by omega, ?_⟩
        have hGoal := hLocalReach_sound D_R extOffR intArcR v₀ t_R u
          (extOffR.getD (tabR.getD u 0) 0) hArcR hLenR hIntEqR hIntPropR hv₀ htR_len hu hRch
        dsimp only [t_R] at hGoal
        rwa [← hpeq, ← hMkExt_suf extOffR (tabR.getD u 0) rfl hi6, ← hExtR_eq] at hGoal
    · intro j₁ hj₁ j₂ hj₂
      apply Bool.eq_iff_iff.mpr
      constructor
      · exact hTransfer D_L D_R extOffL extOffR intArcL intArcR v₀ t_L t_R tabL tabR
          hArcL hLenL hArcR hLenR rfl (by decide) rfl (by decide)
          hIntEqL hIntPropL hIntEqR hIntPropR hv₀ htL_len htR_len
          (fun u hu => ⟨(hTL u hu).1, (hTL u hu).2.1, (hTL u hu).2.2.1⟩)
          (fun u hu => ⟨(hTR u hu).1, (hTR u hu).2.2.2⟩)
          hBdryLR hExtPair j₁ hj₁ j₂ hj₂
      · exact hTransfer D_R D_L extOffR extOffL intArcR intArcL v₀ t_R t_L tabR tabL
          hArcR hLenR hArcL hLenL rfl (by decide) rfl (by decide)
          hIntEqR hIntPropR hIntEqL hIntPropL hv₀ htR_len htL_len
          (fun u hu => ⟨(hTR u hu).1, (hTR u hu).2.1, (hTR u hu).2.2.1⟩)
          (fun u hu => ⟨(hTL u hu).1, (hTL u hu).2.2.2⟩)
          (fun i hi => (hBdryLR i hi).symm)
          (fun k hk => by
            obtain ⟨k', hk', hL, hR⟩ := hExtPair k hk
            exact ⟨k', hk', hR, hL⟩)
          j₁ hj₁ j₂ hj₂

  
  have hSaddles : ∀ v₀ : List Bool, v₀.length = n →
      let vL000 := v₀ ++ [false, false, false]
      let vR000 := v₀ ++ [false, false, false]
      let vL100 := v₀ ++ [true, false, false]
      let vR010 := v₀ ++ [false, true, false]
      let vL010 := v₀ ++ [false, true, false]
      let vR100 := v₀ ++ [true, false, false]
      let vL001 := v₀ ++ [false, false, true]
      let vR001 := v₀ ++ [false, false, true]
      (sameCircleFlat D_L vL000 (4 * n) (extL.getD (4 * n + 0) 0) = true ∧
       sameCircleFlat D_L vL000 (4 * n + 2) (extL.getD (4 * n + 1) 0) = true ∧
       sameCircleFlat D_R vR000 (4 * (n + 1)) (extR.getD (4 * n + 0) 0) = true ∧
       sameCircleFlat D_R vR000 (4 * (n + 1) + 2) (extR.getD (4 * n + 1) 0) = true) ∧
      (sameCircleFlat D_L vL000 (4 * (n + 1)) (extL.getD (4 * n + 1) 0) = true ∧
       sameCircleFlat D_L vL000 (4 * (n + 1) + 2) (extL.getD (4 * n + 2) 0) = true ∧
       sameCircleFlat D_R vR000 (4 * n) (extR.getD (4 * n + 1) 0) = true ∧
       sameCircleFlat D_R vR000 (4 * n + 2) (extR.getD (4 * n + 2) 0) = true) ∧
      (sameCircleFlat D_L vL100 (4 * (n + 1)) (extL.getD (4 * n + 3) 0) = true ∧
       sameCircleFlat D_L vL100 (4 * (n + 1) + 2) (extL.getD (4 * n + 5) 0) = true ∧
       sameCircleFlat D_R vR010 (4 * (n + 2)) (extR.getD (4 * n + 3) 0) = true ∧
       sameCircleFlat D_R vR010 (4 * (n + 2) + 2) (extR.getD (4 * n + 5) 0) = true) ∧
      (sameCircleFlat D_L vL010 (4 * (n + 2)) (extL.getD (4 * n + 0) 0) = true ∧
       sameCircleFlat D_L vL010 (4 * (n + 2) + 2) (extL.getD (4 * n + 4) 0) = true ∧
       sameCircleFlat D_R vR100 (4 * (n + 1)) (extR.getD (4 * n + 0) 0) = true ∧
       sameCircleFlat D_R vR100 (4 * (n + 1) + 2) (extR.getD (4 * n + 4) 0) = true) ∧
      (sameCircleFlat D_L vL001 (4 * (n + 1)) (extL.getD (4 * n + 1) 0) = true ∧
       sameCircleFlat D_L vL001 (4 * (n + 1) + 2) (extL.getD (4 * n + 5) 0) = true ∧
       sameCircleFlat D_R vR010 (4 * n) (extR.getD (4 * n + 1) 0) = true ∧
       sameCircleFlat D_R vR010 (4 * n + 2) (extR.getD (4 * n + 5) 0) = true) ∧
      (sameCircleFlat D_L vL010 (4 * n) (extL.getD (4 * n + 0) 0) = true ∧
       sameCircleFlat D_L vL010 (4 * n + 2) (extL.getD (4 * n + 1) 0) = true ∧
       sameCircleFlat D_R vR001 (4 * (n + 1)) (extR.getD (4 * n + 0) 0) = true ∧
       sameCircleFlat D_R vR001 (4 * (n + 1) + 2) (extR.getD (4 * n + 1) 0) = true) := by
    intro v₀ hv₀
    have hSadL : ∀ (t : List Bool) (p u i : ℕ),
        t.length = 3 → u < 12 → i < 6 → p = 4 * n + u →
        localReachBool intArcL t u (extOffL.getD i 0) = true →
        sameCircleFlat D_L (v₀ ++ t) p (extL.getD (4 * n + i) 0) = true := by
      intro t p u i ht hu hi hpeq hRch
      rw [hpeq, hExtL_eq, hMkExt_suf extOffL i rfl hi]
      exact hLocalReach_sound D_L extOffL intArcL v₀ t u (extOffL.getD i 0)
        hArcL hLenL hIntEqL hIntPropL hv₀ ht hu hRch
    have hSadR : ∀ (t : List Bool) (p u i : ℕ),
        t.length = 3 → u < 12 → i < 6 → p = 4 * n + u →
        localReachBool intArcR t u (extOffR.getD i 0) = true →
        sameCircleFlat D_R (v₀ ++ t) p (extR.getD (4 * n + i) 0) = true := by
      intro t p u i ht hu hi hpeq hRch
      rw [hpeq, hExtR_eq, hMkExt_suf extOffR i rfl hi]
      exact hLocalReach_sound D_R extOffR intArcR v₀ t u (extOffR.getD i 0)
        hArcR hLenR hIntEqR hIntPropR hv₀ ht hu hRch
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
            ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · exact hSadL [false, false, false] _ 0 0 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadL [false, false, false] _ 2 1 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadR [false, false, false] _ 4 0 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadR [false, false, false] _ 6 1 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadL [false, false, false] _ 4 1 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadL [false, false, false] _ 6 2 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadR [false, false, false] _ 0 1 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadR [false, false, false] _ 2 2 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadL [true, false, false] _ 4 3 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadL [true, false, false] _ 6 5 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadR [false, true, false] _ 8 3 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadR [false, true, false] _ 10 5 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadL [false, true, false] _ 8 0 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadL [false, true, false] _ 10 4 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadR [true, false, false] _ 4 0 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadR [true, false, false] _ 6 4 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadL [false, false, true] _ 4 1 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadL [false, false, true] _ 6 5 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadR [false, true, false] _ 0 1 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadR [false, true, false] _ 2 5 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadL [false, true, false] _ 0 0 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadL [false, true, false] _ 2 1 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadR [false, false, true] _ 4 0 rfl (by decide) (by decide) (by omega) (by decide)
    · exact hSadR [false, false, true] _ 6 1 rfl (by decide) (by decide) (by omega) (by decide)

  exact ⟨hLocL, hLocR, hExtPre, hSignCounts, hSurvSwap, hFiveTail, hSaddles⟩


theorem r3_symm_map_gen_and_psi_core (n : ℕ) (M_src M_dst : CheckerboardLink)
    (extSrc extDst : List ℕ)
    (hCombSrc : LinkDiagramCombinatorics M_src)
    (hCombDst : LinkDiagramCombinatorics M_dst)
    (hSym : R3SymmPairSpec n M_src M_dst extSrc extDst) :
    let C_src := r3Red2Complex M_src n
    let C_dst := r3Red2Complex M_dst n
    let Ψ := r3PsiMap M_src M_dst extSrc extDst n
    let Ψinv := r3PsiMap M_dst M_src extDst extSrc n
    R3GenBijSpec n M_src M_dst extSrc extDst ∧
    IsLinearGenMap Ψ ∧
    (∀ z : LinkLeeGen → ℚ, Ψ (inGenList C_src.gens z) = Ψ z) ∧
    (∀ z : LinkLeeGen → ℚ, ∀ g' : LinkLeeGen, Ψ z g' ≠ 0 → C_dst.gens.contains g' = true) ∧
    (∀ i : ℤ, ∀ z : LinkLeeGen → ℚ, IsChainOf C_src i z → IsChainOf C_dst i (Ψ z)) ∧
    (∀ z : LinkLeeGen → ℚ, Ψinv (Ψ z) = inGenList C_src.gens z) :=
by
  dsimp only
  have hSymSwap : ∀ (M₁ M₂ : CheckerboardLink) (e₁ e₂ : List ℕ),
      R3SymmPairSpec n M₁ M₂ e₁ e₂ → R3SymmPairSpec n M₂ M₁ e₂ e₁ := by
    intro M₁ M₂ e₁ e₂ hS
    rcases hS with
      ⟨hLen₁, hLen₂, hFree, hExtLen₁, hExtLen₂, hExtBd, hPos, hNeg,
       hGens₁, hGens₂, hTailProps, hFiveTail⟩
    refine ⟨hLen₂, hLen₁, hFree.symm, hExtLen₂, hExtLen₁,
      fun k hk => ⟨(hExtBd k hk).2, (hExtBd k hk).1⟩,
      hPos.symm, hNeg.symm, hGens₂, hGens₁, hTailProps, ?_⟩
    intro v₀ hv₀ t₂ ht₂
    have ht_props := hTailProps t₂ ht₂
    have hFT := hFiveTail v₀ hv₀ (r3TailSwap t₂) ht_props.2.2.1
    dsimp only at hFT ⊢
    rw [ht_props.2.2.2.1] at hFT
    exact ⟨hFT.2.1, hFT.1, fun j₁ hj₁ j₂ hj₂ => (hFT.2.2 j₁ hj₁ j₂ hj₂).symm⟩
  have hValLengths : ∀ (D : PlanarDiagram) (v κ : List Bool),
      isValidLeeGen D (v, κ) = true → v.length = D.length ∧ κ.length = 4 * D.length := by
    intro D v κ hval
    unfold isValidLeeGen at hval
    simp only [Bool.and_eq_true, beq_iff_eq] at hval
    exact ⟨hval.1.1, hval.1.2⟩
  have hCircSteps : ∀ (M : CheckerboardLink), LinkDiagramCombinatorics M →
      ∀ (v : List Bool) (p : ℕ), p < 4 * M.crossings.length →
        sameCircleFlat M.crossings v p p = true ∧
        (sigmaArcFlat M.crossings p < 4 * M.crossings.length ∧
          sameCircleFlat M.crossings v (sigmaArcFlat M.crossings p) p = true) ∧
        (sigmaResFlat v p < 4 * M.crossings.length ∧
          sameCircleFlat M.crossings v (sigmaResFlat v p) p = true) := by
    intro M hC v p hp
    rcases hC with
      ⟨_, _, hArcLt, _, hRes, _, _, hCircMem, hSymCirc, _, _, _, _, _, _, _, _⟩
    have hrefl : sameCircleFlat M.crossings v p p = true :=
      (hCircMem v p hp p).mpr ⟨hp, Relation.ReflTransGen.refl⟩
    have hqA : sigmaArcFlat M.crossings p < 4 * M.crossings.length := (hArcLt p).mp hp
    have hscA0 : sameCircleFlat M.crossings v p (sigmaArcFlat M.crossings p) = true :=
      (hCircMem v p hp (sigmaArcFlat M.crossings p)).mpr
        ⟨hqA, Relation.ReflTransGen.single (Or.inl rfl)⟩
    have hscA : sameCircleFlat M.crossings v (sigmaArcFlat M.crossings p) p = true := by
      rw [hSymCirc v (sigmaArcFlat M.crossings p) p hqA hp]
      exact hscA0
    have hqR : sigmaResFlat v p < 4 * M.crossings.length := ((hRes v p).2).mp hp
    have hscR0 : sameCircleFlat M.crossings v p (sigmaResFlat v p) = true :=
      (hCircMem v p hp (sigmaResFlat v p)).mpr
        ⟨hqR, Relation.ReflTransGen.single (Or.inr rfl)⟩
    have hscR : sameCircleFlat M.crossings v (sigmaResFlat v p) p = true := by
      rw [hSymCirc v (sigmaResFlat v p) p hqR hp]
      exact hscR0
    exact ⟨hrefl, ⟨hqA, hscA⟩, ⟨hqR, hscR⟩⟩
  have hExtUniq : ∀ (M₁ M₂ : CheckerboardLink) (e₁ e₂ : List ℕ),
      LinkDiagramCombinatorics M₂ →
      R3SymmPairSpec n M₁ M₂ e₁ e₂ →
      ∀ (v₂ κ₁ κ₂ : List Bool),
        isR3SurvTail (v₂.drop n) = true →
        isValidLeeGen M₂.crossings (v₂, κ₁) = true →
        isValidLeeGen M₂.crossings (v₂, κ₂) = true →
        (∀ k < 4 * n + 6, κ₁.getD (e₂.getD k 0) false = κ₂.getD (e₂.getD k 0) false) →
        κ₁ = κ₂ := by
    intro M₁ M₂ e₁ e₂ hC₂ hS v₂ κ₁ κ₂ hv₂_surv hVal₁ hVal₂ hExtEq
    rcases hC₂ with ⟨_, _, _, _, _, _, _, _, _, _, _, hConst₂, _, _, _, _, _⟩
    rcases hS with ⟨_, hLen₂, _, _, _, hExtBd, _, _, _, _, hTailProps, hFiveTail⟩
    have hL₁ := hValLengths M₂.crossings v₂ κ₁ hVal₁
    have hL₂ := hValLengths M₂.crossings v₂ κ₂ hVal₂
    have hv₂_len : v₂.length = n + 3 := hL₁.1.trans hLen₂
    have hκ₁_len : κ₁.length = 4 * (n + 3) := by rw [hL₁.2, hLen₂]
    have hκ₂_len : κ₂.length = 4 * (n + 3) := by rw [hL₂.2, hLen₂]
    have hv₀_len : (v₂.take n).length = n := by rw [List.length_take, hv₂_len]; omega
    have ht_props := hTailProps (v₂.drop n) hv₂_surv
    have hFT_cov := (hFiveTail (v₂.take n) hv₀_len (r3TailSwap (v₂.drop n)) ht_props.2.2.1).2.1
    rw [ht_props.2.2.2.1, List.take_append_drop] at hFT_cov
    apply List.ext_getElem (hκ₁_len.trans hκ₂_len.symm)
    intro i hi₁ hi₂
    have hi : i < 4 * (n + 3) := by omega
    obtain ⟨k, hk, hsc⟩ := hFT_cov i hi
    have hi_D : i < 4 * M₂.crossings.length := by omega
    have he_lt : e₂.getD k 0 < 4 * (n + 3) := (hExtBd k hk).2
    have he_D : e₂.getD k 0 < 4 * M₂.crossings.length := by omega
    rw [← List.getD_eq_getElem κ₁ false hi₁, ← List.getD_eq_getElem κ₂ false hi₂]
    calc κ₁.getD i false
      _ = κ₁.getD (e₂.getD k 0) false := hConst₂ v₂ κ₁ hVal₁ i (e₂.getD k 0) hi_D he_D hsc
      _ = κ₂.getD (e₂.getD k 0) false := hExtEq k hk
      _ = κ₂.getD i false := (hConst₂ v₂ κ₂ hVal₂ i (e₂.getD k 0) hi_D he_D hsc).symm
  have hMapGenFwd : ∀ (M₁ M₂ : CheckerboardLink) (e₁ e₂ : List ℕ),
      LinkDiagramCombinatorics M₁ →
      LinkDiagramCombinatorics M₂ →
      R3SymmPairSpec n M₁ M₂ e₁ e₂ →
      ∀ (v₁ κ₁ ff : List Bool),
        isValidLeeGen M₁.crossings (v₁, κ₁) = true →
        isR3SurvTail (v₁.drop n) = true →
        let g₂ := r3MapGen M₂.crossings e₁ e₂ n (v₁, κ₁, ff)
        g₂.1 = v₁.take n ++ r3TailSwap (v₁.drop n) ∧
        g₂.2.2 = ff ∧
        g₂.1.take n ++ r3TailSwap (g₂.1.drop n) = v₁ ∧
        isR3SurvTail (g₂.1.drop n) = true ∧
        isValidLeeGen M₂.crossings (g₂.1, g₂.2.1) = true ∧
        (∀ k < 4 * n + 6, g₂.2.1.getD (e₂.getD k 0) false = κ₁.getD (e₁.getD k 0) false) := by
    intro M₁ M₂ e₁ e₂ hC₁ hC₂ hS v₁ κ₁ ff hVal₁ hv₁_surv
    dsimp only
    have hC₂_orig := hC₂
    rcases hC₁ with ⟨_, _, _, _, _, _, _, _, _, _, _, hConst₁, _, _, _, _, _⟩
    rcases hC₂ with ⟨_, _, _, _, _, _, _, _, hSymCirc₂, hTransCirc₂, _, _, _, _, _, _, _⟩
    rcases hS with ⟨hLen₁, hLen₂, _, _, _, hExtBd, _, _, _, _, hTailProps, hFiveTail⟩
    have hv₁_len : v₁.length = n + 3 := (hValLengths M₁.crossings v₁ κ₁ hVal₁).1.trans hLen₁
    have hv₀_len : (v₁.take n).length = n := by rw [List.length_take, hv₁_len]; omega
    have ht₁_props := hTailProps (v₁.drop n) hv₁_surv
    let v₂ := v₁.take n ++ r3TailSwap (v₁.drop n)
    let g₂ := r3MapGen M₂.crossings e₁ e₂ n (v₁, κ₁, ff)
    have hg₂_1 : g₂.1 = v₂ := rfl
    have hg₂_22 : g₂.2.2 = ff := rfl
    have hv₂_len : v₂.length = n + 3 := by
      dsimp only [v₂]
      rw [List.length_append, hv₀_len, ht₁_props.2.1]
    have hv₂_surv : isR3SurvTail (v₂.drop n) = true := by
      dsimp only [v₂]
      rw [List.drop_left' hv₀_len]
      exact ht₁_props.2.2.1
    have hv₂_inv : v₂.take n ++ r3TailSwap (v₂.drop n) = v₁ := by
      dsimp only [v₂]
      rw [List.take_left' hv₀_len, List.drop_left' hv₀_len,
        ht₁_props.2.2.2.1, List.take_append_drop]
    have hFT := hFiveTail (v₁.take n) hv₀_len (v₁.drop n) hv₁_surv
    dsimp only at hFT
    rw [List.take_append_drop] at hFT
    have hfp₂_eval : ∀ p' < 4 * (n + 3), ∀ k < 4 * n + 6,
        sameCircleFlat M₂.crossings v₂ p' (e₂.getD k 0) = true →
        g₂.2.1.getD p' false = κ₁.getD (e₁.getD k 0) false := by
      intro p' hp' k hk hsc
      dsimp only [g₂, r3MapGen]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp']
      change (match (List.range (4 * n + 6)).find?
                (fun j => sameCircleFlat M₂.crossings v₂ p' (e₂.getD j 0)) with
              | some k₀ => κ₁.getD (e₁.getD k₀ 0) false
              | none => false) = κ₁.getD (e₁.getD k 0) false
      cases hopt :
          (List.range (4 * n + 6)).find?
            (fun j => sameCircleFlat M₂.crossings v₂ p' (e₂.getD j 0)) with
      | none =>
          exfalso
          exact List.find?_eq_none.mp hopt k (List.mem_range.mpr hk) hsc
      | some k₀ =>
          have hk₀ : k₀ < 4 * n + 6 := List.mem_range.mp (List.mem_of_find?_eq_some hopt)
          have hsc₀ := List.find?_some hopt
          have hp'_D₂ : p' < 4 * M₂.crossings.length := by omega
          have he₂_k₀ : e₂.getD k₀ 0 < 4 * M₂.crossings.length := by
            have := (hExtBd k₀ hk₀).2; omega
          have he₂_k : e₂.getD k 0 < 4 * M₂.crossings.length := by
            have := (hExtBd k hk).2; omega
          have hsc₀_sym : sameCircleFlat M₂.crossings v₂ (e₂.getD k₀ 0) p' = true := by
            rw [hSymCirc₂ v₂ (e₂.getD k₀ 0) p' he₂_k₀ hp'_D₂]
            exact hsc₀
          have hsc_e₂ :
              sameCircleFlat M₂.crossings v₂ (e₂.getD k₀ 0) (e₂.getD k 0) = true :=
            hTransCirc₂ v₂ (e₂.getD k₀ 0) p' (e₂.getD k 0) he₂_k₀ hp'_D₂ he₂_k hsc₀_sym hsc
          have hsc_e₁ :
              sameCircleFlat M₁.crossings v₁ (e₁.getD k₀ 0) (e₁.getD k 0) = true := by
            rw [hFT.2.2 k₀ hk₀ k hk]
            exact hsc_e₂
          have he₁_k₀ : e₁.getD k₀ 0 < 4 * M₁.crossings.length := by
            have := (hExtBd k₀ hk₀).1; omega
          have he₁_k : e₁.getD k 0 < 4 * M₁.crossings.length := by
            have := (hExtBd k hk).1; omega
          exact hConst₁ v₁ κ₁ hVal₁ (e₁.getD k₀ 0) (e₁.getD k 0) he₁_k₀ he₁_k hsc_e₁
    have hg₂_ext : ∀ k < 4 * n + 6,
        g₂.2.1.getD (e₂.getD k 0) false = κ₁.getD (e₁.getD k 0) false := by
      intro k hk
      have hp' : e₂.getD k 0 < 4 * (n + 3) := (hExtBd k hk).2
      have hp'_D₂ : e₂.getD k 0 < 4 * M₂.crossings.length := by omega
      have hrefl : sameCircleFlat M₂.crossings v₂ (e₂.getD k 0) (e₂.getD k 0) = true :=
        (hCircSteps M₂ hC₂_orig v₂ (e₂.getD k 0) hp'_D₂).1
      exact hfp₂_eval (e₂.getD k 0) hp' k hk hrefl
    have hg₂_val : isValidLeeGen M₂.crossings (v₂, g₂.2.1) = true := by
      unfold isValidLeeGen
      rw [hLen₂]
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
      refine ⟨⟨hv₂_len, ?_⟩, ?_⟩
      · dsimp only [g₂, r3MapGen]
        rw [List.length_map, List.length_range]
      · intro p' hp'
        obtain ⟨k, hk, hsc_p⟩ := hFT.2.1 p' hp'
        have hp'_D₂ : p' < 4 * M₂.crossings.length := by omega
        have he₂_k : e₂.getD k 0 < 4 * M₂.crossings.length := by
          have := (hExtBd k hk).2; omega
        have hSteps := hCircSteps M₂ hC₂_orig v₂ p' hp'_D₂
        have hqA_D₂ : sigmaArcFlat M₂.crossings p' < 4 * M₂.crossings.length := hSteps.2.1.1
        have hqA : sigmaArcFlat M₂.crossings p' < 4 * (n + 3) := by omega
        have hsc_A :
            sameCircleFlat M₂.crossings v₂ (sigmaArcFlat M₂.crossings p') (e₂.getD k 0) = true :=
          hTransCirc₂ v₂ (sigmaArcFlat M₂.crossings p') p' (e₂.getD k 0)
            hqA_D₂ hp'_D₂ he₂_k hSteps.2.1.2 hsc_p
        have hqR_D₂ : sigmaResFlat v₂ p' < 4 * M₂.crossings.length := hSteps.2.2.1
        have hqR : sigmaResFlat v₂ p' < 4 * (n + 3) := by omega
        have hsc_R :
            sameCircleFlat M₂.crossings v₂ (sigmaResFlat v₂ p') (e₂.getD k 0) = true :=
          hTransCirc₂ v₂ (sigmaResFlat v₂ p') p' (e₂.getD k 0)
            hqR_D₂ hp'_D₂ he₂_k hSteps.2.2.2 hsc_p
        rw [hfp₂_eval p' hp' k hk hsc_p,
            hfp₂_eval (sigmaArcFlat M₂.crossings p') hqA k hk hsc_A,
            hfp₂_eval (sigmaResFlat v₂ p') hqR k hk hsc_R]
        exact ⟨rfl, rfl⟩
    exact ⟨hg₂_1, hg₂_22, hv₂_inv, hv₂_surv, hg₂_val, hg₂_ext⟩
  have hMapGenBij : ∀ (M₁ M₂ : CheckerboardLink) (e₁ e₂ : List ℕ),
      LinkDiagramCombinatorics M₁ →
      LinkDiagramCombinatorics M₂ →
      R3SymmPairSpec n M₁ M₂ e₁ e₂ →
      R3GenBijSpec n M₁ M₂ e₁ e₂ := by
    intro M₁ M₂ e₁ e₂ hC₁ hC₂ hS
    have hS_inv : R3SymmPairSpec n M₂ M₁ e₂ e₁ := hSymSwap M₁ M₂ e₁ e₂ hS
    have hConj2 : ∀ (v₁ κ₁ ff : List Bool),
        isValidLeeGen M₁.crossings (v₁, κ₁) = true →
        isR3SurvTail (v₁.drop n) = true →
        let g₂ := r3MapGen M₂.crossings e₁ e₂ n (v₁, κ₁, ff)
        g₂.1 = v₁.take n ++ r3TailSwap (v₁.drop n) ∧
        g₂.2.2 = ff ∧
        isR3SurvTail (g₂.1.drop n) = true ∧
        isValidLeeGen M₂.crossings (g₂.1, g₂.2.1) = true ∧
        (∀ k < 4 * n + 6, g₂.2.1.getD (e₂.getD k 0) false = κ₁.getD (e₁.getD k 0) false) ∧
        r3MapGen M₁.crossings e₂ e₁ n g₂ = (v₁, κ₁, ff) := by
      intro v₁ κ₁ ff hVal₁ hv₁_surv
      dsimp only
      let g₂ := r3MapGen M₂.crossings e₁ e₂ n (v₁, κ₁, ff)
      have hFwd := hMapGenFwd M₁ M₂ e₁ e₂ hC₁ hC₂ hS v₁ κ₁ ff hVal₁ hv₁_surv
      dsimp only at hFwd
      rcases hFwd with ⟨hg₂_1, hg₂_22, hv₂_inv, hg₂_surv, hg₂_val, hg₂_ext⟩
      have hBwd := hMapGenFwd M₂ M₁ e₂ e₁ hC₂ hC₁ hS_inv g₂.1 g₂.2.1 g₂.2.2 hg₂_val hg₂_surv
      dsimp only at hBwd
      rcases hBwd with ⟨hgB_1, hgB_22, _, _, hgB_val, hgB_ext⟩
      let g_back := r3MapGen M₁.crossings e₂ e₁ n g₂
      have hgB_1_eq : g_back.1 = v₁ := hgB_1.trans hv₂_inv
      have hgB_val' : isValidLeeGen M₁.crossings (v₁, g_back.2.1) = true := by
        rw [← hgB_1_eq]
        exact hgB_val
      have hgB_ext' : ∀ k < 4 * n + 6,
          g_back.2.1.getD (e₁.getD k 0) false = κ₁.getD (e₁.getD k 0) false := by
        intro k hk
        exact (hgB_ext k hk).trans (hg₂_ext k hk)
      have hgB_21_eq : g_back.2.1 = κ₁ :=
        hExtUniq M₂ M₁ e₂ e₁ hC₁ hS_inv v₁ g_back.2.1 κ₁ hv₁_surv hgB_val' hVal₁ hgB_ext'
      have hg_back_full : g_back = (v₁, κ₁, ff) :=
        Prod.ext hgB_1_eq (Prod.ext hgB_21_eq (hgB_22.trans hg₂_22))
      exact ⟨hg₂_1, hg₂_22, hg₂_surv, hg₂_val, hg₂_ext, hg_back_full⟩
    refine ⟨hExtUniq M₁ M₂ e₁ e₂ hC₂ hS, hConj2, ?_⟩
    intro g hg
    dsimp only
    rcases hC₁ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, hMemLink₁⟩, _, _⟩
    rcases hC₂ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, hMemLink₂⟩, _, _⟩
    rcases hS with ⟨_, _, hFree, _, _, _, _, hNegEq, hGens₁, hGens₂, hTailProps, _⟩
    have hg_mem : g ∈ (allValidLinkLeeGens M₁).filter (fun x => isR3SurvTail (x.1.drop n)) := by
      have hc := hg
      rw [hGens₁] at hc
      exact List.contains_iff_mem.mp hc
    rw [List.mem_filter] at hg_mem
    have hg_val : isValidLeeGen M₁.crossings (g.1, g.2.1) = true :=
      ((hMemLink₁ g).mp hg_mem.1).1
    have hg_ff : g.2.2.length = M₁.numFree :=
      ((hMemLink₁ g).mp hg_mem.1).2
    have hg_surv : isR3SurvTail (g.1.drop n) = true := hg_mem.2
    let g' := r3MapGen M₂.crossings e₁ e₂ n g
    have hMap := hConj2 g.1 g.2.1 g.2.2 hg_val hg_surv
    dsimp only at hMap
    rcases hMap with ⟨hg'_1, hg'_22, hg'_surv, hg'_val, _, hg'_inv⟩
    have hg'_mem_all : g' ∈ allValidLinkLeeGens M₂ :=
      (hMemLink₂ g').mpr ⟨hg'_val, by rw [hg'_22, hg_ff, hFree]⟩
    have hg'_cont : (r3Red2Complex M₂ n).gens.contains g' = true := by
      rw [hGens₂]
      exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hg'_mem_all, hg'_surv⟩)
    have hHomEq : (r3Red2Complex M₂ n).homGr g' = (r3Red2Complex M₁ n).homGr g := by
      change leeHomGrading M₂.crossings g'.1 = leeHomGrading M₁.crossings g.1
      unfold leeHomGrading
      have hg1_split : g.1 = g.1.take n ++ g.1.drop n := (List.take_append_drop n g.1).symm
      have hWtEq :
          (g'.1.filter (fun b => b)).length = (g.1.filter (fun b => b)).length := by
        conv_rhs => rw [hg1_split]
        rw [hg'_1, List.filter_append, List.filter_append,
            List.length_append, List.length_append,
            (hTailProps (g.1.drop n) hg_surv).2.2.2.2]
      rw [hWtEq, hNegEq]
    exact ⟨hg'_cont, hg'_inv, hHomEq⟩
  have hSymInv : R3SymmPairSpec n M_dst M_src extDst extSrc :=
    hSymSwap M_src M_dst extSrc extDst hSym
  have hBijFwd : R3GenBijSpec n M_src M_dst extSrc extDst :=
    hMapGenBij M_src M_dst extSrc extDst hCombSrc hCombDst hSym
  have hBijBwd : R3GenBijSpec n M_dst M_src extDst extSrc :=
    hMapGenBij M_dst M_src extDst extSrc hCombDst hCombSrc hSymInv
  have hLin : IsLinearGenMap (r3PsiMap M_src M_dst extSrc extDst n) := by
    intro u v a b
    funext g'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold r3PsiMap inGenList
    cases (r3Red2Complex M_dst n).gens.contains g' <;>
      cases (r3Red2Complex M_src n).gens.contains
        (r3MapGen M_src.crossings extDst extSrc n g') <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      ring
  have hIdem : ∀ z : LinkLeeGen → ℚ,
      r3PsiMap M_src M_dst extSrc extDst n
        (inGenList (r3Red2Complex M_src n).gens z) =
      r3PsiMap M_src M_dst extSrc extDst n z := by
    intro z
    funext g'
    unfold r3PsiMap inGenList
    cases (r3Red2Complex M_dst n).gens.contains g' <;>
      cases (r3Red2Complex M_src n).gens.contains
        (r3MapGen M_src.crossings extDst extSrc n g') <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
  have hSupp : ∀ z : LinkLeeGen → ℚ, ∀ g' : LinkLeeGen,
      r3PsiMap M_src M_dst extSrc extDst n z g' ≠ 0 →
      (r3Red2Complex M_dst n).gens.contains g' = true := by
    intro z g' hne
    unfold r3PsiMap at hne
    cases hc : (r3Red2Complex M_dst n).gens.contains g'
    · rw [hc] at hne
      exact False.elim (hne rfl)
    · rfl
  have hChain : ∀ i : ℤ, ∀ z : LinkLeeGen → ℚ,
      IsChainOf (r3Red2Complex M_src n) i z →
      IsChainOf (r3Red2Complex M_dst n) i (r3PsiMap M_src M_dst extSrc extDst n z) := by
    intro i z hz g' hne
    have hg' : (r3Red2Complex M_dst n).gens.contains g' = true := hSupp z g' hne
    let g := r3MapGen M_src.crossings extDst extSrc n g'
    have hB := hBijBwd.2.2 g' hg'
    dsimp only at hB
    rcases hB with ⟨hg, _, hHom⟩
    have hzg_ne : z g ≠ 0 := by
      unfold r3PsiMap inGenList at hne
      rw [hg'] at hne
      simp only [↓reduceIte] at hne
      rw [hg] at hne
      simpa only [↓reduceIte] using hne
    exact ⟨hg', hHom.symm.trans (hz g hzg_ne).2⟩
  have hLeftInv : ∀ z : LinkLeeGen → ℚ,
      r3PsiMap M_dst M_src extDst extSrc n
        (r3PsiMap M_src M_dst extSrc extDst n z) =
      inGenList (r3Red2Complex M_src n).gens z := by
    intro z
    funext g
    unfold r3PsiMap inGenList
    dsimp only
    cases hg : (r3Red2Complex M_src n).gens.contains g
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · have hF := hBijFwd.2.2 g hg
      dsimp only at hF
      rcases hF with ⟨hg', hInv, _⟩
      rw [hg', hInv, hg]
      simp only [↓reduceIte]
  exact ⟨hBijFwd, hLin, hIdem, hSupp, hChain, hLeftInv⟩


theorem r3_symm_circle_reps_sum_and_prod (n : ℕ) (M_src M_dst : CheckerboardLink)
    (extSrc extDst : List ℕ)
    (hCombSrc : LinkDiagramCombinatorics M_src)
    (hCombDst : LinkDiagramCombinatorics M_dst)
    (hSym : R3SymmPairSpec n M_src M_dst extSrc extDst)
    (v_src : List Bool)
    (hv_len : v_src.length = n + 3)
    (hv_surv : isR3SurvTail (v_src.drop n) = true) :
    let D_src := M_src.crossings
    let D_dst := M_dst.crossings
    let v_dst := v_src.take n ++ r3TailSwap (v_src.drop n)
    (∀ (φ_src φ_dst : ℕ → ℤ),
      (∀ p < 4 * (n + 3), ∀ q < 4 * (n + 3),
        sameCircleFlat D_src v_src p q = true → φ_src p = φ_src q) →
      (∀ p' < 4 * (n + 3), ∀ q' < 4 * (n + 3),
        sameCircleFlat D_dst v_dst p' q' = true → φ_dst p' = φ_dst q') →
      (∀ k < 4 * n + 6, φ_dst (extDst.getD k 0) = φ_src (extSrc.getD k 0)) →
      ((circleRepsFlat D_dst v_dst).map φ_dst).sum =
        ((circleRepsFlat D_src v_src).map φ_src).sum) ∧
    (∀ (ψ_src ψ_dst : ℕ → ℚ),
      (∀ p < 4 * (n + 3), ∀ q < 4 * (n + 3),
        sameCircleFlat D_src v_src p q = true → ψ_src p = ψ_src q) →
      (∀ p' < 4 * (n + 3), ∀ q' < 4 * (n + 3),
        sameCircleFlat D_dst v_dst p' q' = true → ψ_dst p' = ψ_dst q') →
      (∀ k < 4 * n + 6, ψ_dst (extDst.getD k 0) = ψ_src (extSrc.getD k 0)) →
      ((circleRepsFlat D_dst v_dst).map ψ_dst).prod =
        ((circleRepsFlat D_src v_src).map ψ_src).prod) :=
by
  dsimp only
  let D_src := M_src.crossings
  let D_dst := M_dst.crossings
  let v_dst := v_src.take n ++ r3TailSwap (v_src.drop n)
  rcases hCombSrc with ⟨_, _, _, _, _, _, _, _, hSymSrc₀, hTransSrc₀, hRepsSrc₀, _, _, _, _, _, _⟩
  rcases hCombDst with ⟨_, _, _, _, _, _, _, _, hSymDst₀, hTransDst₀, hRepsDst₀, _, _, _, _, _, _⟩
  rcases hSym with ⟨hLenSrc, hLenDst, _, _, _, hExtBd, _, _, _, _, _, hFiveTail⟩
  have hSymSrc : ∀ p < 4 * (n + 3), ∀ q < 4 * (n + 3),
      sameCircleFlat D_src v_src p q = sameCircleFlat D_src v_src q p := by
    intro p hp q hq
    exact hSymSrc₀ v_src p q (by omega) (by omega)
  have hTransSrc : ∀ p < 4 * (n + 3), ∀ q < 4 * (n + 3), ∀ r < 4 * (n + 3),
      sameCircleFlat D_src v_src p q = true →
      sameCircleFlat D_src v_src q r = true →
      sameCircleFlat D_src v_src p r = true := by
    intro p hp q hq r hr hpq hqr
    exact hTransSrc₀ v_src p q r (by omega) (by omega) (by omega) hpq hqr
  rcases hRepsSrc₀ v_src with ⟨hRepsSrcNodup, hRepsSrcBd₀, hRepsSrcUniq₀⟩
  have hRepsSrcBd : ∀ r ∈ circleRepsFlat D_src v_src, r < 4 * (n + 3) := by
    intro r hr
    have h := hRepsSrcBd₀ r hr
    omega
  have hRepsSrcUniq : ∀ p < 4 * (n + 3),
      ∃! r : ℕ, r ∈ circleRepsFlat D_src v_src ∧ sameCircleFlat D_src v_src p r = true := by
    intro p hp
    exact hRepsSrcUniq₀ p (by omega)
  have hSymDst : ∀ p < 4 * (n + 3), ∀ q < 4 * (n + 3),
      sameCircleFlat D_dst v_dst p q = sameCircleFlat D_dst v_dst q p := by
    intro p hp q hq
    exact hSymDst₀ v_dst p q (by omega) (by omega)
  have hTransDst : ∀ p < 4 * (n + 3), ∀ q < 4 * (n + 3), ∀ r < 4 * (n + 3),
      sameCircleFlat D_dst v_dst p q = true →
      sameCircleFlat D_dst v_dst q r = true →
      sameCircleFlat D_dst v_dst p r = true := by
    intro p hp q hq r hr hpq hqr
    exact hTransDst₀ v_dst p q r (by omega) (by omega) (by omega) hpq hqr
  rcases hRepsDst₀ v_dst with ⟨hRepsDstNodup, hRepsDstBd₀, hRepsDstUniq₀⟩
  have hRepsDstBd : ∀ r ∈ circleRepsFlat D_dst v_dst, r < 4 * (n + 3) := by
    intro r hr
    have h := hRepsDstBd₀ r hr
    omega
  have hRepsDstUniq : ∀ p < 4 * (n + 3),
      ∃! r : ℕ, r ∈ circleRepsFlat D_dst v_dst ∧ sameCircleFlat D_dst v_dst p r = true := by
    intro p hp
    exact hRepsDstUniq₀ p (by omega)
  have hv₀_len : (v_src.take n).length = n := by
    rw [List.length_take]
    omega
  have hFT := hFiveTail (v_src.take n) hv₀_len (v_src.drop n) hv_surv
  dsimp only at hFT
  rw [List.take_append_drop n v_src] at hFT
  rcases hFT with ⟨hReachSrc, hReachDst, hExtEq⟩
  let findExt (D : PlanarDiagram) (ext : List ℕ) (v : List Bool) (p : ℕ) : Option ℕ :=
    (List.range (4 * n + 6)).find? (fun j => sameCircleFlat D v p (ext.getD j 0))
  let minExtIdx (D : PlanarDiagram) (ext : List ℕ) (v : List Bool) (p : ℕ) : ℕ :=
    (findExt D ext v p).getD 0
  let extReps (D : PlanarDiagram) (ext : List ℕ) (v : List Bool) : List ℕ :=
    (List.range (4 * n + 6)).filter (fun k => findExt D ext v (ext.getD k 0) == some k)
  have hSinglePerm : ∀ (D : PlanarDiagram) (ext : List ℕ) (v : List Bool),
      (∀ k < 4 * n + 6, ext.getD k 0 < 4 * (n + 3)) →
      (∀ p < 4 * (n + 3), ∃ k < 4 * n + 6, sameCircleFlat D v p (ext.getD k 0) = true) →
      (∀ p < 4 * (n + 3), ∀ q < 4 * (n + 3), sameCircleFlat D v p q = sameCircleFlat D v q p) →
      (∀ p < 4 * (n + 3), ∀ q < 4 * (n + 3), ∀ r < 4 * (n + 3),
        sameCircleFlat D v p q = true → sameCircleFlat D v q r = true →
        sameCircleFlat D v p r = true) →
      (circleRepsFlat D v).Nodup →
      (∀ r ∈ circleRepsFlat D v, r < 4 * (n + 3)) →
      (∀ p < 4 * (n + 3), ∃! r : ℕ, r ∈ circleRepsFlat D v ∧ sameCircleFlat D v p r = true) →
      (∀ p < 4 * (n + 3),
        minExtIdx D ext v p < 4 * n + 6 ∧
        sameCircleFlat D v p (ext.getD (minExtIdx D ext v p) 0) = true) ∧
      ((circleRepsFlat D v).map (minExtIdx D ext v)).Perm (extReps D ext v) := by
    intro D ext v hExtBound hReach hSymSC hTransSC hRepsNodup hRepsBd hRepsUniq
    have hFindSpec : ∀ p < 4 * (n + 3),
        findExt D ext v p = some (minExtIdx D ext v p) ∧
        minExtIdx D ext v p < 4 * n + 6 ∧
        sameCircleFlat D v p (ext.getD (minExtIdx D ext v p) 0) = true := by
      intro p hp
      obtain ⟨k, hk, hsc⟩ := hReach p hp
      have hIsSome : (findExt D ext v p).isSome = true :=
        List.find?_isSome.mpr ⟨k, List.mem_range.mpr hk, hsc⟩
      obtain ⟨k₀, hfk₀⟩ := Option.isSome_iff_exists.mp hIsSome
      have hmin : minExtIdx D ext v p = k₀ := by
        change (findExt D ext v p).getD 0 = k₀
        rw [hfk₀, Option.getD_some]
      rw [hmin]
      exact ⟨hfk₀, List.mem_range.mp (List.mem_of_find?_eq_some hfk₀),
        @List.find?_some ℕ (fun j => sameCircleFlat D v p (ext.getD j 0)) k₀
          (List.range (4 * n + 6)) hfk₀⟩
    have hFindCongr : ∀ p < 4 * (n + 3), ∀ q < 4 * (n + 3),
        sameCircleFlat D v p q = true → findExt D ext v p = findExt D ext v q := by
      intro p hp q hq hpq
      apply List.find?_congr
      intro j hj_mem
      have hj : j < 4 * n + 6 := List.mem_range.mp hj_mem
      have hext_j : ext.getD j 0 < 4 * (n + 3) := hExtBound j hj
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro h1
        have hqp : sameCircleFlat D v q p = true := by
          rw [hSymSC q hq p hp]
          exact hpq
        exact hTransSC q hq p hp (ext.getD j 0) hext_j hqp h1
      · intro h2
        exact hTransSC p hp q hq (ext.getD j 0) hext_j hpq h2
    have hNodupL : ((circleRepsFlat D v).map (minExtIdx D ext v)).Nodup := by
      refine List.Nodup.map_on ?_ hRepsNodup
      intro r₁ hr₁ r₂ hr₂ heq
      have hr₁_lt : r₁ < 4 * (n + 3) := hRepsBd r₁ hr₁
      have hr₂_lt : r₂ < 4 * (n + 3) := hRepsBd r₂ hr₂
      obtain ⟨_, hk₁, hsc₁⟩ := hFindSpec r₁ hr₁_lt
      obtain ⟨_, _, hsc₂⟩ := hFindSpec r₂ hr₂_lt
      rw [← heq] at hsc₂
      have hext_k : ext.getD (minExtIdx D ext v r₁) 0 < 4 * (n + 3) := hExtBound _ hk₁
      have hsc₁' : sameCircleFlat D v (ext.getD (minExtIdx D ext v r₁) 0) r₁ = true := by
        rw [hSymSC _ hext_k r₁ hr₁_lt]
        exact hsc₁
      have hsc₂' : sameCircleFlat D v (ext.getD (minExtIdx D ext v r₁) 0) r₂ = true := by
        rw [hSymSC _ hext_k r₂ hr₂_lt]
        exact hsc₂
      exact (hRepsUniq _ hext_k).unique ⟨hr₁, hsc₁'⟩ ⟨hr₂, hsc₂'⟩
    have hNodupExt : (extReps D ext v).Nodup :=
      List.Nodup.filter _ List.nodup_range
    refine ⟨fun p hp => ⟨(hFindSpec p hp).2.1, (hFindSpec p hp).2.2⟩, ?_⟩
    apply (List.perm_ext_iff_of_nodup hNodupL hNodupExt).mpr
    intro k
    constructor
    · intro hk_mem
      obtain ⟨r, hr_mem, hr_eq⟩ := List.mem_map.mp hk_mem
      have hr_lt : r < 4 * (n + 3) := hRepsBd r hr_mem
      obtain ⟨hfr, hk_lt, hsc⟩ := hFindSpec r hr_lt
      rw [hr_eq] at hfr hk_lt hsc
      have hext_k : ext.getD k 0 < 4 * (n + 3) := hExtBound k hk_lt
      have hfk : findExt D ext v (ext.getD k 0) = some k := by
        rw [← hFindCongr r hr_lt (ext.getD k 0) hext_k hsc]
        exact hfr
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hk_lt, beq_iff_eq.mpr hfk⟩
    · intro hk_mem
      obtain ⟨hk_range, hk_beq⟩ := List.mem_filter.mp hk_mem
      have hk_lt : k < 4 * n + 6 := List.mem_range.mp hk_range
      have hfk : findExt D ext v (ext.getD k 0) = some k := beq_iff_eq.mp hk_beq
      have hext_k : ext.getD k 0 < 4 * (n + 3) := hExtBound k hk_lt
      obtain ⟨r, ⟨hr_mem, hsc⟩, _⟩ := hRepsUniq (ext.getD k 0) hext_k
      have hr_lt : r < 4 * (n + 3) := hRepsBd r hr_mem
      have hfr : findExt D ext v r = some k := by
        rw [← hFindCongr (ext.getD k 0) hext_k r hr_lt hsc]
        exact hfk
      have hr_min : minExtIdx D ext v r = k := by
        change (findExt D ext v r).getD 0 = k
        rw [hfr, Option.getD_some]
      exact List.mem_map.mpr ⟨r, hr_mem, hr_min⟩
  have hExtRepsEq : extReps D_src extSrc v_src = extReps D_dst extDst v_dst := by
    apply List.filter_congr
    intro k hk_mem
    have hk : k < 4 * n + 6 := List.mem_range.mp hk_mem
    have hfeq : findExt D_src extSrc v_src (extSrc.getD k 0) =
        findExt D_dst extDst v_dst (extDst.getD k 0) := by
      apply List.find?_congr
      intro j hj_mem
      have hj : j < 4 * n + 6 := List.mem_range.mp hj_mem
      exact hExtEq k hk j hj
    exact congrArg (fun o => o == some k) hfeq
  obtain ⟨hMinSrc, hPermSrc⟩ :=
    hSinglePerm D_src extSrc v_src (fun k hk => (hExtBd k hk).1)
      hReachSrc hSymSrc hTransSrc hRepsSrcNodup hRepsSrcBd hRepsSrcUniq
  obtain ⟨hMinDst, hPermDst⟩ :=
    hSinglePerm D_dst extDst v_dst (fun k hk => (hExtBd k hk).2)
      hReachDst hSymDst hTransDst hRepsDstNodup hRepsDstBd hRepsDstUniq
  have hPerm :
      ((circleRepsFlat D_dst v_dst).map (minExtIdx D_dst extDst v_dst)).Perm
        ((circleRepsFlat D_src v_src).map (minExtIdx D_src extSrc v_src)) := by
    rw [← hExtRepsEq] at hPermDst
    exact hPermDst.trans hPermSrc.symm
  have hValPerm : ∀ {α : Type} (f_src f_dst : ℕ → α),
      (∀ p < 4 * (n + 3), ∀ q < 4 * (n + 3),
        sameCircleFlat D_src v_src p q = true → f_src p = f_src q) →
      (∀ p' < 4 * (n + 3), ∀ q' < 4 * (n + 3),
        sameCircleFlat D_dst v_dst p' q' = true → f_dst p' = f_dst q') →
      (∀ k < 4 * n + 6, f_dst (extDst.getD k 0) = f_src (extSrc.getD k 0)) →
      ((circleRepsFlat D_dst v_dst).map f_dst).Perm
        ((circleRepsFlat D_src v_src).map f_src) := by
    intro α f_src f_dst hf_src hf_dst hf_ext
    have hMapDst : (circleRepsFlat D_dst v_dst).map f_dst =
        ((circleRepsFlat D_dst v_dst).map (minExtIdx D_dst extDst v_dst)).map
          (fun k => f_src (extSrc.getD k 0)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro r' hr'
      have hr'_lt : r' < 4 * (n + 3) := hRepsDstBd r' hr'
      obtain ⟨hk, hsc'⟩ := hMinDst r' hr'_lt
      have hext_d : extDst.getD (minExtIdx D_dst extDst v_dst r') 0 < 4 * (n + 3) :=
        (hExtBd _ hk).2
      change f_dst r' = f_src (extSrc.getD (minExtIdx D_dst extDst v_dst r') 0)
      rw [hf_dst r' hr'_lt _ hext_d hsc', hf_ext _ hk]
    have hMapSrc : (circleRepsFlat D_src v_src).map f_src =
        ((circleRepsFlat D_src v_src).map (minExtIdx D_src extSrc v_src)).map
          (fun k => f_src (extSrc.getD k 0)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro r hr
      have hr_lt : r < 4 * (n + 3) := hRepsSrcBd r hr
      obtain ⟨hk, hsc⟩ := hMinSrc r hr_lt
      have hext_s : extSrc.getD (minExtIdx D_src extSrc v_src r) 0 < 4 * (n + 3) :=
        (hExtBd _ hk).1
      change f_src r = f_src (extSrc.getD (minExtIdx D_src extSrc v_src r) 0)
      exact hf_src r hr_lt _ hext_s hsc
    rw [hMapDst, hMapSrc]
    exact hPerm.map (fun k => f_src (extSrc.getD k 0))
  refine ⟨?_, ?_⟩
  · intro φ_src φ_dst hφ_src hφ_dst hφ_ext
    exact (hValPerm φ_src φ_dst hφ_src hφ_dst hφ_ext).sum_eq
  · intro ψ_src ψ_dst hψ_src hψ_dst hψ_ext
    exact (hValPerm ψ_src ψ_dst hψ_src hψ_dst hψ_ext).prod_eq


theorem r3_symm_ext_color_transfer (n : ℕ) (M_src M_dst : CheckerboardLink)
    (extSrc extDst : List ℕ)
    (hCombSrc : LinkDiagramCombinatorics M_src)
    (hCombDst : LinkDiagramCombinatorics M_dst)
    (hSym : R3SymmPairSpec n M_src M_dst extSrc extDst)
    (hBijFwd : R3GenBijSpec n M_src M_dst extSrc extDst)
    (hBijBwd : R3GenBijSpec n M_dst M_src extDst extSrc)
    (hProd : ∀ v_src : List Bool, v_src.length = n + 3 → isR3SurvTail (v_src.drop n) = true →
      let v_dst := v_src.take n ++ r3TailSwap (v_src.drop n)
      ∀ (ψ_src ψ_dst : ℕ → ℚ),
        (∀ p < 4 * (n + 3), ∀ q < 4 * (n + 3),
          sameCircleFlat M_src.crossings v_src p q = true → ψ_src p = ψ_src q) →
        (∀ p' < 4 * (n + 3), ∀ q' < 4 * (n + 3),
          sameCircleFlat M_dst.crossings v_dst p' q' = true → ψ_dst p' = ψ_dst q') →
        (∀ k < 4 * n + 6, ψ_dst (extDst.getD k 0) = ψ_src (extSrc.getD k 0)) →
        ((circleRepsFlat M_dst.crossings v_dst).map ψ_dst).prod =
          ((circleRepsFlat M_src.crossings v_src).map ψ_src).prod)
    (κP_src κP_dst : ℕ → Bool) (κF : ℕ → Bool) (a : LinkLeeGen → ℚ)
    (ha_supp : ∀ g : LinkLeeGen, a g ≠ 0 → (r3Red2Complex M_src n).gens.contains g = true)
    (hκP_eq : ∀ k < extSrc.length, κP_dst (extDst.getD k 0) = κP_src (extSrc.getD k 0))
    (ha_col : ExtColorSupported M_src extSrc κP_src κF a) :
    ExtColorSupported M_dst extDst κP_dst κF (r3PsiMap M_src M_dst extSrc extDst n a) :=
by
  let _ := ha_supp
  rcases hSym with ⟨hLenSrc, hLenDst, hFreeEq, hExtSrcLen, hExtDstLen, hExtBounds,
    _, _, hGensSrc, hGensDst, hTailProps, hFiveTail⟩
  rcases hCombSrc with ⟨_, _, hArcLtSrc, _, hResSrc, _, _, hCircSrc, hSymCircSrc, hTransCircSrc,
    _, hGenConstSrc, _, _, ⟨hNodupAllSrc, hMemAllSrc⟩, _, _⟩
  rcases hCombDst with ⟨_, _, hArcLtDst, _, hResDst, _, _, hCircDst, _, _,
    _, hGenConstDst, _, _, ⟨hNodupAllDst, hMemAllDst⟩, _, _⟩
  have hValLen : ∀ (D : PlanarDiagram) (w fp : List Bool),
      isValidLeeGen D (w, fp) = true → w.length = D.length := by
    intro D w fp hval
    unfold isValidLeeGen at hval
    simp only [Bool.and_eq_true, beq_iff_eq] at hval
    exact hval.1.1
  have hFilterSum : ∀ (L : List LinkLeeGen) (P : LinkLeeGen → Bool) (F : LinkLeeGen → ℚ),
      (∀ x ∈ L, P x = false → F x = 0) →
      (L.map F).sum = ((L.filter P).map F).sum := by
    intro L P F hzero
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      have htl : ∀ x ∈ tl, P x = false → F x = 0 :=
        fun x hx hp => hzero x (List.mem_cons.mpr (Or.inr hx)) hp
      cases hp : P hd
      · have h0 : F hd = 0 := hzero hd (List.mem_cons.mpr (Or.inl rfl)) hp
        simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons, h0, zero_add]
        exact ih htl
      · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, List.sum_cons]
        rw [ih htl]
  intro v' cPort' cFree' hcPort' hDis'
  let C_src := r3Red2Complex M_src n
  let C_dst := r3Red2Complex M_dst n
  let Ψ := r3PsiMap M_src M_dst extSrc extDst n
  let fwd := r3MapGen M_dst.crossings extSrc extDst n
  let bwd := r3MapGen M_src.crossings extDst extSrc n
  change innerLinkLee M_dst (leeStateVec M_dst v' cPort' cFree') (Ψ a) = 0
  by_cases hSurv' : v'.length = n + 3 ∧ isR3SurvTail (v'.drop n) = true
  swap
  · unfold innerLinkLee
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨g', hg'_mem, rfl⟩
    cases hv_eq : (g'.1 == v')
    · have hls : leeStateVec M_dst v' cPort' cFree' g' = 0 := by
        unfold leeStateVec
        rw [hv_eq, Bool.and_false]
        rfl
      rw [hls, zero_mul]
    · have hg'_v : g'.1 = v' := beq_iff_eq.mp hv_eq
      have hc_false : C_dst.gens.contains g' = false := by
        cases hc : C_dst.gens.contains g'
        · rfl
        · exfalso
          have hmem_filt :
              g' ∈ (allValidLinkLeeGens M_dst).filter (fun g => isR3SurvTail (g.1.drop n)) := by
            change (r3Red2Complex M_dst n).gens.contains g' = true at hc
            rw [hGensDst] at hc
            exact List.contains_iff_mem.mp hc
          rw [List.mem_filter] at hmem_filt
          have hg'_val : isValidLeeGen M_dst.crossings (g'.1, g'.2.1) = true :=
            ((hMemAllDst g').mp hg'_mem).1
          have hg'_len : g'.1.length = n + 3 :=
            (hValLen M_dst.crossings g'.1 g'.2.1 hg'_val).trans hLenDst
          rw [hg'_v] at hg'_len
          have hv'_surv : isR3SurvTail (v'.drop n) = true := by
            rw [← hg'_v]
            exact hmem_filt.2
          exact hSurv' ⟨hg'_len, hv'_surv⟩
      have hpsi0 : Ψ a g' = 0 := by
        dsimp only [Ψ, r3PsiMap]
        change (if C_dst.gens.contains g' then _ else 0) = 0
        rw [hc_false]
        rfl
      rw [hpsi0, mul_zero]
  · rcases hSurv' with ⟨hv'_len, hv'_surv⟩
    have hReflSrc : ∀ (w : List Bool) (p : ℕ), p < 4 * M_src.crossings.length →
        sameCircleFlat M_src.crossings w p p = true := by
      intro w p hp
      unfold sameCircleFlat
      exact (hCircSrc w p hp p).mpr ⟨hp, Relation.ReflTransGen.refl⟩
    have hStepArcSrc : ∀ (w : List Bool) (p : ℕ), p < 4 * M_src.crossings.length →
        sameCircleFlat M_src.crossings w p (sigmaArcFlat M_src.crossings p) = true := by
      intro w p hp
      unfold sameCircleFlat
      exact (hCircSrc w p hp (sigmaArcFlat M_src.crossings p)).mpr
        ⟨(hArcLtSrc p).mp hp, Relation.ReflTransGen.single (Or.inl rfl)⟩
    have hStepResSrc : ∀ (w : List Bool) (p : ℕ), p < 4 * M_src.crossings.length →
        sameCircleFlat M_src.crossings w p (sigmaResFlat w p) = true := by
      intro w p hp
      unfold sameCircleFlat
      exact (hCircSrc w p hp (sigmaResFlat w p)).mpr
        ⟨(hResSrc w p).2.mp hp, Relation.ReflTransGen.single (Or.inr rfl)⟩
    have hcPort'_const : ∀ p' < 4 * (n + 3), ∀ q' < 4 * (n + 3),
        sameCircleFlat M_dst.crossings v' p' q' = true → cPort' p' = cPort' q' := by
      intro p' hp' q' _ hsc'
      have hp'_lt : p' < 4 * M_dst.crossings.length := by omega
      unfold sameCircleFlat at hsc'
      have hRT : Relation.ReflTransGen (PortStepRel M_dst.crossings v') p' q' :=
        ((hCircDst v' p' hp'_lt q').mp hsc').2
      have hStepInd : ∀ x : ℕ,
          Relation.ReflTransGen (PortStepRel M_dst.crossings v') p' x →
          x < 4 * M_dst.crossings.length ∧ cPort' x = cPort' p' := by
        intro x hx
        induction hx with
        | refl => exact ⟨hp'_lt, rfl⟩
        | tail _ hstep ih =>
          rcases hstep with rfl | rfl
          · exact ⟨(hArcLtDst _).mp ih.1, ((hcPort' _ ih.1).1).trans ih.2⟩
          · exact ⟨(hResDst v' _).2.mp ih.1, ((hcPort' _ ih.1).2).trans ih.2⟩
      exact (hStepInd q' hRT).2.symm
    let v₀ : List Bool := v'.take n
    let t_dst : List Bool := v'.drop n
    let t_src : List Bool := r3TailSwap t_dst
    let v : List Bool := v₀ ++ t_src
    have hv₀_len : v₀.length = n := by
      dsimp only [v₀]
      rw [List.length_take]
      omega
    have hv'_decomp : v' = v₀ ++ t_dst := (List.take_append_drop n v').symm
    have ht_dst_props := hTailProps t_dst hv'_surv
    have ht_src_len : t_src.length = 3 := ht_dst_props.2.1
    have ht_src_surv : isR3SurvTail t_src = true := ht_dst_props.2.2.1
    have ht_swap_src : r3TailSwap t_src = t_dst := ht_dst_props.2.2.2.1
    have hv'_eq_swap : v' = v₀ ++ r3TailSwap t_src := by
      rw [ht_swap_src]
      exact hv'_decomp
    have hv_len : v.length = n + 3 := by
      dsimp only [v]
      rw [List.length_append, hv₀_len, ht_src_len]
    have hv_take : v.take n = v₀ := List.take_left' hv₀_len
    have hv_drop : v.drop n = t_src := List.drop_left' hv₀_len
    have hv_surv : isR3SurvTail (v.drop n) = true := by
      rw [hv_drop]
      exact ht_src_surv
    have hv_to_v' : v.take n ++ r3TailSwap (v.drop n) = v' := by
      rw [hv_take, hv_drop, ht_swap_src, ← hv'_decomp]
    have hFT := hFiveTail v₀ hv₀_len t_src ht_src_surv
    dsimp only at hFT
    have hReachSrc : ∀ p < 4 * (n + 3), ∃ k < 4 * n + 6,
        sameCircleFlat M_src.crossings v p (extSrc.getD k 0) = true := hFT.1
    have hExtSame : ∀ j₁ < 4 * n + 6, ∀ j₂ < 4 * n + 6,
        sameCircleFlat M_src.crossings v (extSrc.getD j₁ 0) (extSrc.getD j₂ 0) =
          sameCircleFlat M_dst.crossings v' (extDst.getD j₁ 0) (extDst.getD j₂ 0) := by
      intro j₁ hj₁ j₂ hj₂
      rw [hv'_eq_swap]
      exact hFT.2.2 j₁ hj₁ j₂ hj₂
    let cPort : ℕ → Bool := fun p =>
      match (List.range (4 * n + 6)).find?
        (fun j => sameCircleFlat M_src.crossings v p (extSrc.getD j 0)) with
      | some j => cPort' (extDst.getD j 0)
      | none => false
    have hcPort_eval : ∀ p < 4 * (n + 3), ∀ k < 4 * n + 6,
        sameCircleFlat M_src.crossings v p (extSrc.getD k 0) = true →
        cPort p = cPort' (extDst.getD k 0) := by
      intro p hp k hk hsc
      cases hfind : (List.range (4 * n + 6)).find?
          (fun j => sameCircleFlat M_src.crossings v p (extSrc.getD j 0)) with
      | none =>
        exfalso
        exact List.find?_eq_none.mp hfind k (List.mem_range.mpr hk) hsc
      | some k₀ =>
        dsimp only [cPort]
        rw [hfind]
        have hk₀ : k₀ < 4 * n + 6 := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hsc₀ : sameCircleFlat M_src.crossings v p (extSrc.getD k₀ 0) = true := by
          exact @List.find?_some _
            (fun j => sameCircleFlat M_src.crossings v p (extSrc.getD j 0)) _ _ hfind
        have hp_lt : p < 4 * M_src.crossings.length := by omega
        have he₀_lt : extSrc.getD k₀ 0 < 4 * M_src.crossings.length := by
          have := (hExtBounds k₀ hk₀).1; omega
        have he_lt : extSrc.getD k 0 < 4 * M_src.crossings.length := by
          have := (hExtBounds k hk).1; omega
        have hsc₀_sym : sameCircleFlat M_src.crossings v (extSrc.getD k₀ 0) p = true := by
          rw [hSymCircSrc v (extSrc.getD k₀ 0) p he₀_lt hp_lt]
          exact hsc₀
        have hsc_ext_src :
            sameCircleFlat M_src.crossings v (extSrc.getD k₀ 0) (extSrc.getD k 0) = true :=
          hTransCircSrc v (extSrc.getD k₀ 0) p (extSrc.getD k 0) he₀_lt hp_lt he_lt hsc₀_sym hsc
        have hsc_ext_dst :
            sameCircleFlat M_dst.crossings v' (extDst.getD k₀ 0) (extDst.getD k 0) = true := by
          rw [← hExtSame k₀ hk₀ k hk]
          exact hsc_ext_src
        exact hcPort'_const (extDst.getD k₀ 0) (hExtBounds k₀ hk₀).2
          (extDst.getD k 0) (hExtBounds k hk).2 hsc_ext_dst
    have hcPort_ext : ∀ k < 4 * n + 6,
        cPort (extSrc.getD k 0) = cPort' (extDst.getD k 0) := by
      intro k hk
      have he_bd : extSrc.getD k 0 < 4 * (n + 3) := (hExtBounds k hk).1
      have he_lt : extSrc.getD k 0 < 4 * M_src.crossings.length := by omega
      exact hcPort_eval (extSrc.getD k 0) he_bd k hk (hReflSrc v (extSrc.getD k 0) he_lt)
    have hcPort_const : ∀ p < 4 * (n + 3), ∀ q < 4 * (n + 3),
        sameCircleFlat M_src.crossings v p q = true → cPort p = cPort q := by
      intro p hp q hq hsc
      obtain ⟨k, hk, hq_ext⟩ := hReachSrc q hq
      have hp_lt : p < 4 * M_src.crossings.length := by omega
      have hq_lt : q < 4 * M_src.crossings.length := by omega
      have he_lt : extSrc.getD k 0 < 4 * M_src.crossings.length := by
        have := (hExtBounds k hk).1; omega
      have hp_ext : sameCircleFlat M_src.crossings v p (extSrc.getD k 0) = true :=
        hTransCircSrc v p q (extSrc.getD k 0) hp_lt hq_lt he_lt hsc hq_ext
      rw [hcPort_eval p hp k hk hp_ext, hcPort_eval q hq k hk hq_ext]
    have hcPort_step : ∀ p < 4 * M_src.crossings.length,
        cPort (sigmaArcFlat M_src.crossings p) = cPort p ∧
        cPort (sigmaResFlat v p) = cPort p := by
      intro p hp
      have hp_bd : p < 4 * (n + 3) := by omega
      have harc_lt : sigmaArcFlat M_src.crossings p < 4 * M_src.crossings.length :=
        (hArcLtSrc p).mp hp
      have harc_bd : sigmaArcFlat M_src.crossings p < 4 * (n + 3) := by omega
      have hres_lt : sigmaResFlat v p < 4 * M_src.crossings.length :=
        (hResSrc v p).2.mp hp
      have hres_bd : sigmaResFlat v p < 4 * (n + 3) := by omega
      exact ⟨(hcPort_const p hp_bd (sigmaArcFlat M_src.crossings p) harc_bd
                (hStepArcSrc v p hp)).symm,
             (hcPort_const p hp_bd (sigmaResFlat v p) hres_bd
                (hStepResSrc v p hp)).symm⟩
    have hDis_src : (∃ p ∈ extSrc, cPort p ≠ κP_src p) ∨
        (∃ u < M_src.numFree, cFree' u ≠ κF u) := by
      rcases hDis' with ⟨p', hp'_mem, hp'_ne⟩ | ⟨u, hu, hu_ne⟩
      · obtain ⟨k, hk_dst, hget_dst⟩ := List.getElem_of_mem hp'_mem
        have hk : k < 4 * n + 6 := by omega
        have hk_src : k < extSrc.length := by omega
        refine Or.inl ⟨extSrc.getD k 0, ?_, ?_⟩
        · rw [List.getD_eq_getElem extSrc 0 hk_src]
          exact List.getElem_mem hk_src
        · have hp'_eq : extDst.getD k 0 = p' := by
            rw [List.getD_eq_getElem extDst 0 hk_dst, hget_dst]
          rw [hcPort_ext k hk, ← hκP_eq k hk_src, hp'_eq]
          exact hp'_ne
      · exact Or.inr ⟨u, by omega, hu_ne⟩
    have hInnerSrcZero : innerLinkLee M_src (leeStateVec M_src v cPort cFree') a = 0 :=
      ha_col v cPort cFree' hcPort_step hDis_src
    let S_src : List LinkLeeGen := (allValidLinkLeeGens M_src).filter (fun g => g.1 == v)
    let S_dst : List LinkLeeGen := (allValidLinkLeeGens M_dst).filter (fun g' => g'.1 == v')
    let term_src : LinkLeeGen → ℚ := fun g => leeStateVec M_src v cPort cFree' g * a g
    let term_dst : LinkLeeGen → ℚ := fun g' => leeStateVec M_dst v' cPort' cFree' g' * Ψ a g'
    have hSumSrc : innerLinkLee M_src (leeStateVec M_src v cPort cFree') a =
        (S_src.map term_src).sum := by
      unfold innerLinkLee
      apply hFilterSum (allValidLinkLeeGens M_src) (fun g => g.1 == v) term_src
      intro g _ hg_false
      dsimp only [term_src]
      have hls : leeStateVec M_src v cPort cFree' g = 0 := by
        unfold leeStateVec
        rw [hg_false, Bool.and_false]
        rfl
      rw [hls, zero_mul]
    have hSumDst : innerLinkLee M_dst (leeStateVec M_dst v' cPort' cFree') (Ψ a) =
        (S_dst.map term_dst).sum := by
      unfold innerLinkLee
      apply hFilterSum (allValidLinkLeeGens M_dst) (fun g' => g'.1 == v') term_dst
      intro g' _ hg'_false
      dsimp only [term_dst]
      have hls : leeStateVec M_dst v' cPort' cFree' g' = 0 := by
        unfold leeStateVec
        rw [hg'_false, Bool.and_false]
        rfl
      rw [hls, zero_mul]
    have hSrcSlice : ∀ g ∈ S_src,
        C_src.gens.contains g = true ∧
        fwd g ∈ S_dst ∧
        C_dst.gens.contains (fwd g) = true ∧
        bwd (fwd g) = g := by
      intro g hg
      dsimp only [S_src] at hg
      rw [List.mem_filter] at hg
      rcases hg with ⟨hg_all, hg_beq⟩
      have hg_v : g.1 = v := beq_iff_eq.mp hg_beq
      have hg_C : C_src.gens.contains g = true := by
        change (r3Red2Complex M_src n).gens.contains g = true
        rw [hGensSrc]
        apply List.contains_iff_mem.mpr
        rw [List.mem_filter]
        exact ⟨hg_all, by rw [hg_v]; exact hv_surv⟩
      have hbij := hBijFwd.2.2 g hg_C
      dsimp only at hbij
      rcases hbij with ⟨hfwd_C, hbwd_fwd, _⟩
      have hfwd_all : fwd g ∈ allValidLinkLeeGens M_dst := by
        have hc : (r3Red2Complex M_dst n).gens.contains (fwd g) = true := hfwd_C
        rw [hGensDst] at hc
        exact (List.mem_filter.mp (List.contains_iff_mem.mp hc)).1
      have hfwd_1 : (fwd g).1 = v' := by
        change g.1.take n ++ r3TailSwap (g.1.drop n) = v'
        rw [hg_v]
        exact hv_to_v'
      have hfwd_S : fwd g ∈ S_dst := by
        dsimp only [S_dst]
        rw [List.mem_filter]
        exact ⟨hfwd_all, beq_iff_eq.mpr hfwd_1⟩
      exact ⟨hg_C, hfwd_S, hfwd_C, hbwd_fwd⟩
    have hDstSlice : ∀ g' ∈ S_dst,
        bwd g' ∈ S_src ∧ fwd (bwd g') = g' := by
      intro g' hg'
      dsimp only [S_dst] at hg'
      rw [List.mem_filter] at hg'
      rcases hg' with ⟨hg'_all, hg'_beq⟩
      have hg'_v : g'.1 = v' := beq_iff_eq.mp hg'_beq
      have hg'_C : C_dst.gens.contains g' = true := by
        change (r3Red2Complex M_dst n).gens.contains g' = true
        rw [hGensDst]
        apply List.contains_iff_mem.mpr
        rw [List.mem_filter]
        exact ⟨hg'_all, by rw [hg'_v]; exact hv'_surv⟩
      have hbij := hBijBwd.2.2 g' hg'_C
      dsimp only at hbij
      rcases hbij with ⟨hbwd_C, hfwd_bwd, _⟩
      have hbwd_all : bwd g' ∈ allValidLinkLeeGens M_src := by
        have hc : (r3Red2Complex M_src n).gens.contains (bwd g') = true := hbwd_C
        rw [hGensSrc] at hc
        exact (List.mem_filter.mp (List.contains_iff_mem.mp hc)).1
      have hbwd_1 : (bwd g').1 = v := by
        change g'.1.take n ++ r3TailSwap (g'.1.drop n) = v
        rw [hg'_v]
      have hbwd_S : bwd g' ∈ S_src := by
        dsimp only [S_src]
        rw [List.mem_filter]
        exact ⟨hbwd_all, beq_iff_eq.mpr hbwd_1⟩
      exact ⟨hbwd_S, hfwd_bwd⟩
    have hNodupSrc : S_src.Nodup := List.Nodup.filter _ hNodupAllSrc
    have hNodupDst : S_dst.Nodup := List.Nodup.filter _ hNodupAllDst
    have hNodupMap : (S_src.map fwd).Nodup := by
      apply List.Nodup.map_on _ hNodupSrc
      intro g₁ hg₁ g₂ hg₂ heq
      have h1 := (hSrcSlice g₁ hg₁).2.2.2
      have h2 := (hSrcSlice g₂ hg₂).2.2.2
      rw [← h1, ← h2, heq]
    have hPerm : (S_src.map fwd).Perm S_dst := by
      rw [List.perm_ext_iff_of_nodup hNodupMap hNodupDst]
      intro g'
      rw [List.mem_map]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact (hSrcSlice g hg).2.1
      · intro hg'
        exact ⟨bwd g', (hDstSlice g' hg').1, (hDstSlice g' hg').2⟩
    have hTermEq : ∀ g ∈ S_src, term_dst (fwd g) = term_src g := by
      intro g hg
      obtain ⟨hg_C, hfwd_S, hfwd_C, hbwd_fwd⟩ := hSrcSlice g hg
      let g' := fwd g
      have hg_filt : g ∈ allValidLinkLeeGens M_src ∧ (g.1 == v) = true := by
        dsimp only [S_src] at hg
        exact List.mem_filter.mp hg
      have hg'_filt : g' ∈ allValidLinkLeeGens M_dst ∧ (g'.1 == v') = true := by
        dsimp only [S_dst] at hfwd_S
        exact List.mem_filter.mp hfwd_S
      have hg_v : g.1 = v := beq_iff_eq.mp hg_filt.2
      have hg'_v : g'.1 = v' := beq_iff_eq.mp hg'_filt.2
      have hPsiEval : Ψ a g' = a g := by
        dsimp only [Ψ, r3PsiMap, inGenList]
        change (if C_dst.gens.contains g' then
          (if C_src.gens.contains (bwd g') then a (bwd g') else 0) else 0) = a g
        rw [hfwd_C]
        simp only [↓reduceIte]
        rw [hbwd_fwd, hg_C]
        simp only [↓reduceIte]
      have hStateEq : leeStateVec M_dst v' cPort' cFree' g' =
          leeStateVec M_src v cPort cFree' g := by
        have hg_cont : (allValidLinkLeeGens M_src).contains g = true :=
          List.contains_iff_mem.mpr hg_filt.1
        have hg'_cont : (allValidLinkLeeGens M_dst).contains g' = true :=
          List.contains_iff_mem.mpr hg'_filt.1
        unfold leeStateVec
        rw [hg'_cont, hg'_filt.2, hg_cont, hg_filt.2]
        simp only [Bool.and_self, ↓reduceIte]
        have hg_val : isValidLeeGen M_src.crossings (g.1, g.2.1) = true :=
          ((hMemAllSrc g).mp hg_filt.1).1
        have hg'_val : isValidLeeGen M_dst.crossings (g'.1, g'.2.1) = true :=
          ((hMemAllDst g').mp hg'_filt.1).1
        have hMapG := hBijFwd.2.1 g.1 g.2.1 g.2.2 hg_val (by rw [hg_v]; exact hv_surv)
        dsimp only at hMapG
        rcases hMapG with ⟨_, _, _, _, hg'_ext, _⟩
        let ψ_src : ℕ → ℚ := fun p =>
          if (!cPort p) && g.2.1.getD p false then (-1 : ℚ) else 1
        let ψ_dst : ℕ → ℚ := fun p' =>
          if (!cPort' p') && g'.2.1.getD p' false then (-1 : ℚ) else 1
        have hProdCall := hProd v hv_len hv_surv ψ_src ψ_dst
          (by
            intro p hp q hq hsc
            have hp' : p < 4 * M_src.crossings.length := by omega
            have hq' : q < 4 * M_src.crossings.length := by omega
            have hg_val' : isValidLeeGen M_src.crossings (v, g.2.1) = true := by
              rw [← hg_v]; exact hg_val
            dsimp only [ψ_src]
            rw [hcPort_const p hp q hq hsc, hGenConstSrc v g.2.1 hg_val' p q hp' hq' hsc])
          (by
            intro p' hp' q' hq' hsc'
            rw [hv_to_v'] at hsc'
            have hp'' : p' < 4 * M_dst.crossings.length := by omega
            have hq'' : q' < 4 * M_dst.crossings.length := by omega
            have hg'_val' : isValidLeeGen M_dst.crossings (v', g'.2.1) = true := by
              rw [← hg'_v]; exact hg'_val
            dsimp only [ψ_dst]
            rw [hcPort'_const p' hp' q' hq' hsc',
              hGenConstDst v' g'.2.1 hg'_val' p' q' hp'' hq'' hsc'])
          (by
            intro k hk
            dsimp only [ψ_src, ψ_dst]
            rw [hcPort_ext k hk, hg'_ext k hk])
        rw [hv_to_v'] at hProdCall
        have hg'_22 : g'.2.2 = g.2.2 := rfl
        rw [hg'_v, hg_v, hg'_22, ← hFreeEq]
        exact congrArg (· * _) hProdCall
      dsimp only [term_dst, term_src]
      change leeStateVec M_dst v' cPort' cFree' g' * Ψ a g' =
        leeStateVec M_src v cPort cFree' g * a g
      rw [hStateEq, hPsiEval]
    calc innerLinkLee M_dst (leeStateVec M_dst v' cPort' cFree') (Ψ a)
      _ = (S_dst.map term_dst).sum := hSumDst
      _ = ((S_src.map fwd).map term_dst).sum := (hPerm.symm.map term_dst).sum_eq
      _ = (S_src.map (term_dst ∘ fwd)).sum := by rw [List.map_map]
      _ = (S_src.map term_src).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro g hg
          exact hTermEq g hg
      _ = innerLinkLee M_src (leeStateVec M_src v cPort cFree') a := hSumSrc.symm
      _ = 0 := hInnerSrcZero


theorem r3_psi_bijection_gradings_and_color (n : ℕ) (L_lhs L_rhs : CheckerboardLink)
    (hLhs : IsValidCheckerboardLink L_lhs)
    (hRhs : IsValidCheckerboardLink L_rhs)
    (hLenL : L_lhs.crossings.length = n + 3)
    (hLenR : L_rhs.crossings.length = n + 3)
    (hFreeEq : L_lhs.numFree = L_rhs.numFree)
    (hCir : R3FiveTailCircleSpec n L_lhs L_rhs)
    (hGensL : (r3Red2Complex L_lhs n).gens =
      (allValidLinkLeeGens L_lhs).filter (fun g => isR3SurvTail (g.1.drop n)))
    (hGensR : (r3Red2Complex L_rhs n).gens =
      (allValidLinkLeeGens L_rhs).filter (fun g => isR3SurvTail (g.1.drop n))) :
    let CL2 := r3Red2Complex L_lhs n
    let CR2 := r3Red2Complex L_rhs n
    let extL := r3ExtPortsL n
    let extR := r3ExtPortsR n
    let ΨLR := r3PsiMap L_lhs L_rhs extL extR n
    let ΨRL := r3PsiMap L_rhs L_lhs extR extL n
    (IsLinearGenMap ΨLR ∧
     IsLinearGenMap ΨRL ∧
     (∀ z : LinkLeeGen → ℚ, ΨLR (inGenList CL2.gens z) = ΨLR z) ∧
     (∀ w : LinkLeeGen → ℚ, ΨRL (inGenList CR2.gens w) = ΨRL w) ∧
     (∀ z : LinkLeeGen → ℚ, ∀ g' : LinkLeeGen, ΨLR z g' ≠ 0 → CR2.gens.contains g' = true) ∧
     (∀ w : LinkLeeGen → ℚ, ∀ g : LinkLeeGen, ΨRL w g ≠ 0 → CL2.gens.contains g = true) ∧
     (∀ i : ℤ, ∀ z : LinkLeeGen → ℚ, IsChainOf CL2 i z → IsChainOf CR2 i (ΨLR z)) ∧
     (∀ i : ℤ, ∀ w : LinkLeeGen → ℚ, IsChainOf CR2 i w → IsChainOf CL2 i (ΨRL w)) ∧
     (∀ q₀ : ℤ, ∀ z : LinkLeeGen → ℚ,
       (∀ g : LinkLeeGen, CL2.gens.contains g = true → z g ≠ 0 → q₀ ≤ CL2.qGr g) →
       ∀ g' : LinkLeeGen, ΨLR z g' ≠ 0 → q₀ ≤ CR2.qGr g') ∧
     (∀ q₀ : ℤ, ∀ w : LinkLeeGen → ℚ,
       (∀ g' : LinkLeeGen, CR2.gens.contains g' = true → w g' ≠ 0 → q₀ ≤ CR2.qGr g') →
       ∀ g : LinkLeeGen, ΨRL w g ≠ 0 → q₀ ≤ CL2.qGr g) ∧
     (∀ z : LinkLeeGen → ℚ, ΨRL (ΨLR z) = inGenList CL2.gens z) ∧
     (∀ w : LinkLeeGen → ℚ, ΨLR (ΨRL w) = inGenList CR2.gens w)) ∧
    (∀ (κP κP' : ℕ → Bool) (κF : ℕ → Bool) (a : LinkLeeGen → ℚ),
      (∀ g : LinkLeeGen, a g ≠ 0 → CL2.gens.contains g = true) →
      (∀ k < extL.length, κP' (extR.getD k 0) = κP (extL.getD k 0)) →
      ExtColorSupported L_lhs extL κP κF a →
      ExtColorSupported L_rhs extR κP' κF (ΨLR a)) ∧
    (∀ (κP' κP : ℕ → Bool) (κF : ℕ → Bool) (b : LinkLeeGen → ℚ),
      (∀ g' : LinkLeeGen, b g' ≠ 0 → CR2.gens.contains g' = true) →
      (∀ k < extR.length, κP (extL.getD k 0) = κP' (extR.getD k 0)) →
      ExtColorSupported L_rhs extR κP' κF b →
      ExtColorSupported L_lhs extL κP κF (ΨRL b)) ∧
    (∀ (v_R κ₁ κ₂ : List Bool),
      isR3SurvTail (v_R.drop n) = true →
      isValidLeeGen L_rhs.crossings (v_R, κ₁) = true →
      isValidLeeGen L_rhs.crossings (v_R, κ₂) = true →
      (∀ k < 4 * n + 6, κ₁.getD (extR.getD k 0) false = κ₂.getD (extR.getD k 0) false) →
      κ₁ = κ₂) ∧
    (∀ (v_L κ_L ff : List Bool),
      isValidLeeGen L_lhs.crossings (v_L, κ_L) = true →
      isR3SurvTail (v_L.drop n) = true →
      ff.length = L_lhs.numFree →
      let g_R := r3MapGen L_rhs.crossings extL extR n (v_L, κ_L, ff)
      isValidLeeGen L_rhs.crossings (g_R.1, g_R.2.1) = true ∧
      (∀ k < 4 * n + 6, g_R.2.1.getD (extR.getD k 0) false = κ_L.getD (extL.getD k 0) false) ∧
      ΨLR (r3PsiLift L_lhs v_L κ_L ff) = r3PsiLift L_rhs g_R.1 g_R.2.1 ff) :=
by
  dsimp only
  have hCombL : LinkDiagramCombinatorics L_lhs := valid_link_lee_gens_and_circles L_lhs hLhs
  have hCombR : LinkDiagramCombinatorics L_rhs := valid_link_lee_gens_and_circles L_rhs hRhs
  rcases hCir with ⟨hLocL, hLocR, _, ⟨hPosEq, hNegEq⟩, hTailProps, hFiveTail, _⟩
  have hSymLR : R3SymmPairSpec n L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) :=
    ⟨hLenL, hLenR, hFreeEq, hLocL.1, hLocR.1,
     fun k hk => ⟨hLocL.2.2.1 k hk, hLocR.2.2.1 k hk⟩,
     hPosEq, hNegEq, hGensL, hGensR, hTailProps, hFiveTail⟩
  have hSymRL : R3SymmPairSpec n L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) := by
    refine ⟨hLenR, hLenL, hFreeEq.symm, hLocR.1, hLocL.1,
      fun k hk => ⟨hLocR.2.2.1 k hk, hLocL.2.2.1 k hk⟩,
      hPosEq.symm, hNegEq.symm, hGensR, hGensL, hTailProps, ?_⟩
    intro v₀ hv₀ t_R ht_R
    have ht_props := hTailProps t_R ht_R
    have hFT := hFiveTail v₀ hv₀ (r3TailSwap t_R) ht_props.2.2.1
    dsimp only at hFT ⊢
    rw [ht_props.2.2.2.1] at hFT
    exact ⟨hFT.2.1, hFT.1, fun j₁ hj₁ j₂ hj₂ => (hFT.2.2 j₁ hj₁ j₂ hj₂).symm⟩
  obtain ⟨hBijLR, hLinLR, hIdemLR, hSuppLR, hChLR, hInvLR⟩ :=
    r3_symm_map_gen_and_psi_core n L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n)
      hCombL hCombR hSymLR
  obtain ⟨hBijRL, hLinRL, hIdemRL, hSuppRL, hChRL, hInvRL⟩ :=
    r3_symm_map_gen_and_psi_core n L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n)
      hCombR hCombL hSymRL
  have hValLen : ∀ (D : PlanarDiagram) (v fp : List Bool),
      isValidLeeGen D (v, fp) = true → v.length = D.length := by
    intro D v fp hval
    unfold isValidLeeGen at hval
    simp only [Bool.and_eq_true, beq_iff_eq] at hval
    exact hval.1.1
  have hQGrEq : ∀ (M_src M_dst : CheckerboardLink) (extSrc extDst : List ℕ),
      LinkDiagramCombinatorics M_src →
      LinkDiagramCombinatorics M_dst →
      R3SymmPairSpec n M_src M_dst extSrc extDst →
      R3GenBijSpec n M_src M_dst extSrc extDst →
      ∀ g : LinkLeeGen, (r3Red2Complex M_src n).gens.contains g = true →
        (r3Red2Complex M_dst n).qGr (r3MapGen M_dst.crossings extSrc extDst n g) =
          (r3Red2Complex M_src n).qGr g := by
    intro M_src M_dst extSrc extDst hCS hCD hSym hBij g hg
    have hCS' := hCS
    have hCD' := hCD
    have hSym' := hSym
    rcases hCS' with ⟨_, _, _, _, _, _, _, _, _, _, _, hConstS, _, _, ⟨_, hMemLinkS⟩, _, _⟩
    rcases hCD' with ⟨_, _, _, _, _, _, _, _, _, _, _, hConstD, _, _, _, _, _⟩
    rcases hSym' with ⟨hLenS, hLenD, _, _, _, _, hPosSD, hNegSD, hGensS, _, _, _⟩
    have hg_mem : g ∈ (allValidLinkLeeGens M_src).filter (fun x => isR3SurvTail (x.1.drop n)) := by
      have hc := hg
      rw [hGensS] at hc
      exact List.contains_iff_mem.mp hc
    rw [List.mem_filter] at hg_mem
    have hg_val : isValidLeeGen M_src.crossings (g.1, g.2.1) = true :=
      ((hMemLinkS g).mp hg_mem.1).1
    have hg_surv : isR3SurvTail (g.1.drop n) = true := hg_mem.2
    have hg_len : g.1.length = n + 3 := (hValLen M_src.crossings g.1 g.2.1 hg_val).trans hLenS
    have hMap := hBij.2.1 g.1 g.2.1 g.2.2 hg_val hg_surv
    dsimp only at hMap
    rcases hMap with ⟨hg'_1, hg'_22, _, hg'_val, hg'_ext, _⟩
    let g' := r3MapGen M_dst.crossings extSrc extDst n g
    have hHom : (r3Red2Complex M_dst n).homGr g' = (r3Red2Complex M_src n).homGr g :=
      (hBij.2.2 g hg).2.2
    have hSum :=
      (r3_symm_circle_reps_sum_and_prod n M_src M_dst extSrc extDst hCS hCD hSym
        g.1 hg_len hg_surv).1
        (fun p => if g.2.1.getD p false then (1 : ℤ) else -1)
        (fun p' => if g'.2.1.getD p' false then (1 : ℤ) else -1)
        (by
          intro p hp q hq hsc
          have hp' : p < 4 * M_src.crossings.length := by omega
          have hq' : q < 4 * M_src.crossings.length := by omega
          rw [hConstS g.1 g.2.1 hg_val p q hp' hq' hsc])
        (by
          intro p' hp' q' hq' hsc'
          have hp'' : p' < 4 * M_dst.crossings.length := by omega
          have hq'' : q' < 4 * M_dst.crossings.length := by omega
          have hg'_val' :
              isValidLeeGen M_dst.crossings
                (g.1.take n ++ r3TailSwap (g.1.drop n), g'.2.1) = true := by
            rw [← hg'_1]
            exact hg'_val
          rw [hConstD _ g'.2.1 hg'_val' p' q' hp'' hq'' hsc'])
        (by
          intro k hk
          rw [hg'_ext k hk])
    have hPGr : leePGrading M_dst.crossings (g'.1, g'.2.1) =
        leePGrading M_src.crossings (g.1, g.2.1) := by
      unfold leePGrading
      dsimp only
      rw [hg'_1]
      exact hSum
    change linkLeeQuantumGrading M_dst g' = linkLeeQuantumGrading M_src g
    change linkLeeHomGrading M_dst g'.1 = linkLeeHomGrading M_src g.1 at hHom
    unfold linkLeeQuantumGrading linkLeePGrading
    rw [hPGr, hg'_22, hHom, hPosSD, hNegSD]
  have hQLR : ∀ q₀ : ℤ, ∀ z : LinkLeeGen → ℚ,
      (∀ g : LinkLeeGen, (r3Red2Complex L_lhs n).gens.contains g = true → z g ≠ 0 →
        q₀ ≤ (r3Red2Complex L_lhs n).qGr g) →
      ∀ g' : LinkLeeGen,
        r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n z g' ≠ 0 →
        q₀ ≤ (r3Red2Complex L_rhs n).qGr g' := by
    intro q₀ z hq g' hne
    have hg' : (r3Red2Complex L_rhs n).gens.contains g' = true := hSuppLR z g' hne
    let g := r3MapGen L_lhs.crossings (r3ExtPortsR n) (r3ExtPortsL n) n g'
    have hg : (r3Red2Complex L_lhs n).gens.contains g = true := (hBijRL.2.2 g' hg').1
    have hzg_ne : z g ≠ 0 := by
      unfold r3PsiMap inGenList at hne
      rw [hg'] at hne
      simp only [↓reduceIte] at hne
      rw [hg] at hne
      simpa only [↓reduceIte] using hne
    have hq_eq : (r3Red2Complex L_lhs n).qGr g = (r3Red2Complex L_rhs n).qGr g' :=
      hQGrEq L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) hCombR hCombL hSymRL hBijRL g' hg'
    rw [← hq_eq]
    exact hq g hg hzg_ne
  have hQRL : ∀ q₀ : ℤ, ∀ w : LinkLeeGen → ℚ,
      (∀ g' : LinkLeeGen, (r3Red2Complex L_rhs n).gens.contains g' = true → w g' ≠ 0 →
        q₀ ≤ (r3Red2Complex L_rhs n).qGr g') →
      ∀ g : LinkLeeGen,
        r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n w g ≠ 0 →
        q₀ ≤ (r3Red2Complex L_lhs n).qGr g := by
    intro q₀ w hq g hne
    have hg : (r3Red2Complex L_lhs n).gens.contains g = true := hSuppRL w g hne
    let g' := r3MapGen L_rhs.crossings (r3ExtPortsL n) (r3ExtPortsR n) n g
    have hg' : (r3Red2Complex L_rhs n).gens.contains g' = true := (hBijLR.2.2 g hg).1
    have hwg'_ne : w g' ≠ 0 := by
      unfold r3PsiMap inGenList at hne
      rw [hg] at hne
      simp only [↓reduceIte] at hne
      rw [hg'] at hne
      simpa only [↓reduceIte] using hne
    have hq_eq : (r3Red2Complex L_rhs n).qGr g' = (r3Red2Complex L_lhs n).qGr g :=
      hQGrEq L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) hCombL hCombR hSymLR hBijLR g hg
    rw [← hq_eq]
    exact hq g' hg' hwg'_ne
  have hPsiColLR :=
    r3_symm_ext_color_transfer n L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n)
      hCombL hCombR hSymLR hBijLR hBijRL
      (fun v_L h1 h2 =>
        (r3_symm_circle_reps_sum_and_prod n L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n)
          hCombL hCombR hSymLR v_L h1 h2).2)
  have hPsiColRL :=
    r3_symm_ext_color_transfer n L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n)
      hCombR hCombL hSymRL hBijRL hBijLR
      (fun v_R h1 h2 =>
        (r3_symm_circle_reps_sum_and_prod n L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n)
          hCombR hCombL hSymRL v_R h1 h2).2)
  have hZeroFreeCont : ∀ (M : CheckerboardLink), LinkDiagramCombinatorics M →
      ∀ (v fp : List Bool),
        (allValidLinkLeeGens (r3ZeroFreeLink M)).contains (v, fp, []) =
          isValidLeeGen M.crossings (v, fp) := by
    intro M hComb v fp
    rcases hComb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, hMemLee⟩, _, _, _⟩
    have hFlat : allValidLinkLeeGens (r3ZeroFreeLink M) =
        (allValidLeeGens M.crossings).map (fun x => (x.1, x.2, ([] : List Bool))) := by
      unfold allValidLinkLeeGens r3ZeroFreeLink
      change (allValidLeeGens M.crossings).flatMap
        (fun g₀ => [(g₀.1, g₀.2, ([] : List Bool))]) = _
      induction (allValidLeeGens M.crossings) with
      | nil => rfl
      | cons hd tl ih => simp [ih]
    rw [hFlat]
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.mem_map]
    constructor
    · rintro ⟨⟨v', fp'⟩, hmem, hmk⟩
      cases hmk
      exact (hMemLee _).mp hmem
    · intro hval
      exact ⟨(v, fp), (hMemLee (v, fp)).mpr hval, rfl⟩
  have hPsiLiftLR : ∀ (v_L κ_L ff : List Bool),
      isValidLeeGen L_lhs.crossings (v_L, κ_L) = true →
      isR3SurvTail (v_L.drop n) = true →
      ff.length = L_lhs.numFree →
      let g_R := r3MapGen L_rhs.crossings (r3ExtPortsL n) (r3ExtPortsR n) n (v_L, κ_L, ff)
      isValidLeeGen L_rhs.crossings (g_R.1, g_R.2.1) = true ∧
      (∀ k < 4 * n + 6,
        g_R.2.1.getD ((r3ExtPortsR n).getD k 0) false =
          κ_L.getD ((r3ExtPortsL n).getD k 0) false) ∧
      r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n (r3PsiLift L_lhs v_L κ_L ff) =
        r3PsiLift L_rhs g_R.1 g_R.2.1 ff := by
    intro v_L κ_L ff hValL hSurvL hff
    dsimp only
    let g_R := r3MapGen L_rhs.crossings (r3ExtPortsL n) (r3ExtPortsR n) n (v_L, κ_L, ff)
    have hMapG := hBijLR.2.1 v_L κ_L ff hValL hSurvL
    dsimp only at hMapG
    rcases hMapG with ⟨hgR_1, _, hgR_surv, hgR_val, hgR_ext, _⟩
    have hvL_len : v_L.length = n + 3 := (hValLen L_lhs.crossings v_L κ_L hValL).trans hLenL
    refine ⟨hgR_val, hgR_ext, ?_⟩
    funext h'
    have hCombL' := hCombL
    have hCombR' := hCombR
    rcases hCombL' with ⟨_, _, _, _, _, _, _, _, _, _, _, hConstL, _, _, ⟨_, hMemLinkL⟩, _, _⟩
    rcases hCombR' with ⟨_, _, _, _, _, _, _, _, _, _, _, hConstR, _, _, ⟨_, hMemLinkR⟩, _, _⟩
    cases hc : (r3Red2Complex L_rhs n).gens.contains h'
    · have hLhs0 :
          r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n
            (r3PsiLift L_lhs v_L κ_L ff) h' = 0 := by
        unfold r3PsiMap
        rw [hc]
        rfl
      rw [hLhs0]
      symm
      unfold r3PsiLift r3FreeLift psiBasis
      cases hff_eq : (h'.2.2 == ff)
      · rfl
      · simp only [↓reduceIte]
        rw [hZeroFreeCont L_rhs hCombR h'.1 h'.2.1]
        cases hh'_val : isValidLeeGen L_rhs.crossings (h'.1, h'.2.1)
        · rfl
        · cases hh'_v : (h'.1 == g_R.1)
          · rfl
          · exfalso
            have hff_prop : h'.2.2 = ff := beq_iff_eq.mp hff_eq
            have hh'_v_prop : h'.1 = g_R.1 := beq_iff_eq.mp hh'_v
            have hh'_mem_all : h' ∈ allValidLinkLeeGens L_rhs :=
              (hMemLinkR h').mpr ⟨hh'_val, by rw [hff_prop, hff, hFreeEq]⟩
            have hh'_mem_gens : h' ∈ (r3Red2Complex L_rhs n).gens := by
              rw [hGensR, List.mem_filter]
              exact ⟨hh'_mem_all, by rw [hh'_v_prop]; exact hgR_surv⟩
            have hc_true : (r3Red2Complex L_rhs n).gens.contains h' = true :=
              List.contains_iff_mem.mpr hh'_mem_gens
            rw [hc] at hc_true
            cases hc_true
    · let h := r3MapGen L_lhs.crossings (r3ExtPortsR n) (r3ExtPortsL n) n h'
      have hh_bij := hBijRL.2.2 h' hc
      dsimp only at hh_bij
      rcases hh_bij with ⟨hh_cont, hh_inv, _⟩
      have hPsiEval :
          r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n
            (r3PsiLift L_lhs v_L κ_L ff) h' =
          r3PsiLift L_lhs v_L κ_L ff h := by
        unfold r3PsiMap inGenList
        rw [hc]
        simp only [↓reduceIte]
        rw [hh_cont]
        simp only [↓reduceIte]
        rfl
      rw [hPsiEval]
      have hh_mem : h ∈ (allValidLinkLeeGens L_lhs).filter (fun x => isR3SurvTail (x.1.drop n)) := by
        have hcL := hh_cont
        rw [hGensL] at hcL
        exact List.contains_iff_mem.mp hcL
      rw [List.mem_filter] at hh_mem
      have hh_val : isValidLeeGen L_lhs.crossings (h.1, h.2.1) = true :=
        ((hMemLinkL h).mp hh_mem.1).1
      have hh_surv : isR3SurvTail (h.1.drop n) = true := hh_mem.2
      have hh'_mem : h' ∈ (allValidLinkLeeGens L_rhs).filter (fun x => isR3SurvTail (x.1.drop n)) := by
        have hcR := hc
        rw [hGensR] at hcR
        exact List.contains_iff_mem.mp hcR
      rw [List.mem_filter] at hh'_mem
      have hh'_val : isValidLeeGen L_rhs.crossings (h'.1, h'.2.1) = true :=
        ((hMemLinkR h').mp hh'_mem.1).1
      have hMapH := hBijLR.2.1 h.1 h.2.1 h.2.2 hh_val hh_surv
      dsimp only at hMapH
      rw [hh_inv] at hMapH
      rcases hMapH with ⟨hh'_1, _, _, _, hh'_ext, _⟩
      have hh_22 : h.2.2 = h'.2.2 := rfl
      unfold r3PsiLift r3FreeLift psiBasis
      rw [hh_22]
      cases hff_eq : (h'.2.2 == ff)
      · rfl
      · simp only [↓reduceIte]
        rw [hZeroFreeCont L_lhs hCombL h.1 h.2.1, hZeroFreeCont L_rhs hCombR h'.1 h'.2.1,
          hh_val, hh'_val]
        simp only [Bool.true_and]
        have hv_iff : (h.1 == v_L) = (h'.1 == g_R.1) := by
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq]
          constructor
          · intro heq
            rw [hh'_1, heq, hgR_1]
          · intro heq
            have hh1_def : h.1 = h'.1.take n ++ r3TailSwap (h'.1.drop n) := rfl
            have hv0_len : (v_L.take n).length = n := by
              rw [List.length_take]
              omega
            rw [hh1_def, heq, hgR_1, List.take_left' hv0_len, List.drop_left' hv0_len,
              (hTailProps (v_L.drop n) hSurvL).2.2.2.1, List.take_append_drop]
        rw [hv_iff]
        cases hh'_v : (h'.1 == g_R.1)
        · rfl
        · simp only [↓reduceIte]
          have hh'_v_prop : h'.1 = g_R.1 := beq_iff_eq.mp hh'_v
          have hh_v_prop : h.1 = v_L := by
            have := hv_iff
            rw [hh'_v] at this
            exact beq_iff_eq.mp this
          have hProdEq :=
            (r3_symm_circle_reps_sum_and_prod n L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n)
              hCombL hCombR hSymLR v_L hvL_len hSurvL).2
              (fun p => if (!κ_L.getD p false) && h.2.1.getD p false then (-1 : ℚ) else 1)
              (fun p' => if (!g_R.2.1.getD p' false) && h'.2.1.getD p' false then (-1 : ℚ) else 1)
              (by
                intro p hp q hq hsc
                have hp' : p < 4 * L_lhs.crossings.length := by omega
                have hq' : q < 4 * L_lhs.crossings.length := by omega
                have hh_val' : isValidLeeGen L_lhs.crossings (v_L, h.2.1) = true := by
                  rw [← hh_v_prop]; exact hh_val
                rw [hConstL v_L κ_L hValL p q hp' hq' hsc,
                  hConstL v_L h.2.1 hh_val' p q hp' hq' hsc])
              (by
                intro p' hp' q' hq' hsc'
                have hp'' : p' < 4 * L_rhs.crossings.length := by omega
                have hq'' : q' < 4 * L_rhs.crossings.length := by omega
                have hgR_val' :
                    isValidLeeGen L_rhs.crossings
                      (v_L.take n ++ r3TailSwap (v_L.drop n), g_R.2.1) = true := by
                  rw [← hgR_1]; exact hgR_val
                have hh'_val' :
                    isValidLeeGen L_rhs.crossings
                      (v_L.take n ++ r3TailSwap (v_L.drop n), h'.2.1) = true := by
                  rw [← hgR_1, ← hh'_v_prop]; exact hh'_val
                rw [hConstR _ g_R.2.1 hgR_val' p' q' hp'' hq'' hsc',
                  hConstR _ h'.2.1 hh'_val' p' q' hp'' hq'' hsc'])
              (by
                intro k hk
                rw [hgR_ext k hk, hh'_ext k hk])
          change ((circleRepsFlat L_lhs.crossings v_L).map
            (fun p => if (!κ_L.getD p false) && h.2.1.getD p false then (-1 : ℚ) else 1)).prod =
            ((circleRepsFlat L_rhs.crossings g_R.1).map
              (fun p' => if (!g_R.2.1.getD p' false) && h'.2.1.getD p' false then (-1 : ℚ) else 1)).prod
          rw [hgR_1, hProdEq]
  exact ⟨⟨hLinLR, hLinRL, hIdemLR, hIdemRL, hSuppLR, hSuppRL,
      hChLR, hChRL, hQLR, hQRL, hInvLR, hInvRL⟩,
    hPsiColLR, hPsiColRL, hBijLR.1, hPsiLiftLR⟩


theorem r3_red2_diff_on_psi_lift (n : ℕ) (M : CheckerboardLink) (extM : List ℕ)
    (hM : IsValidCheckerboardLink M)
    (hLen : M.crossings.length = n + 3)
    (hVal0 : IsValidFilteredComplex (linkComplexOf M))
    (hVal2 : IsValidFilteredComplex (r3Red2Complex M n))
    (hChar : R3Red2Char M n)
    (hLoc : R3LocalCompSpec n M.crossings extM) :
    let C₂ := r3Red2Complex M n
    (∀ a : LinkLeeGen, C₂.gens.contains a = true →
      ∃ (κs : List (List Bool)) (coeff : List Bool → ℚ),
        (∀ κ ∈ κs, isValidLeeGen M.crossings (a.1, κ) = true) ∧
        isR3SurvTail (a.1.drop n) = true ∧
        a.2.2.length = M.numFree ∧
        deltaLeeGen a = (κs.map (fun κ => coeff κ • r3PsiLift M a.1 κ a.2.2)).sum) ∧
    (∀ (v κ ff : List Bool),
      isValidLeeGen M.crossings (v, κ) = true →
      isR3SurvTail (v.drop n) = true →
      ff.length = M.numFree →
      C₂.diff (r3PsiLift M v κ ff) =
        (((List.range (n + 3)).filter (fun r => isR3SurvTail ((v.set r true).drop n))).map (fun r =>
          muEdgeCoeff M.crossings v κ r • r3PsiLift M (v.set r true) κ ff)).sum +
        (if v.drop n == [true, false, false] then
          let bκ := r3Comp001 M n (v, κ, ff)
          muEdgeCoeff M.crossings bκ.1 bκ.2.1 (n + 1) • r3PsiLift M (bκ.1.set (n + 1) true) bκ.2.1 ff
         else 0) ∧
      (∀ r < n + 3, muEdgeCoeff M.crossings v κ r ≠ 0 →
        isValidLeeGen M.crossings (v.set r true, κ) = true) ∧
      (v.drop n == [true, false, false] →
        let bκ := r3Comp001 M n (v, κ, ff)
        isValidLeeGen M.crossings (bκ.1, bκ.2.1) = true ∧
        (∀ k < 4 * n + 6, bκ.2.1.getD (extM.getD k 0) false = κ.getD (extM.getD k 0) false) ∧
        (muEdgeCoeff M.crossings bκ.1 bκ.2.1 (n + 1) ≠ 0 →
          isValidLeeGen M.crossings (bκ.1.set (n + 1) true, bκ.2.1) = true))) :=
by
  dsimp only
  let L₀ := r3ZeroFreeLink M
  let C₂ := r3Red2Complex M n
  have hn : 1 ≤ M.crossings.length := by omega

  
  have hSumEqSingle : ∀ {α β : Type} [AddCommMonoid β] (xs : List α) (x₀ : α) (F : α → β),
      xs.Nodup → x₀ ∈ xs → (∀ x ∈ xs, x ≠ x₀ → F x = 0) →
      (xs.map F).sum = F x₀ := by
    intro α β _ xs x₀ F hnd hx₀ h0
    induction xs with
    | nil => cases hx₀
    | cons hd tl ih =>
        rcases List.nodup_cons.mp hnd with ⟨hhd_not, htl_nd⟩
        by_cases heq : x₀ = hd
        · subst heq
          have htl0 : (tl.map F).sum = 0 := by
            apply List.sum_eq_zero
            intro y hy
            rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
            exact h0 x (List.mem_cons_of_mem _ hx) (fun h => hhd_not (h ▸ hx))
          simp [htl0]
        · have hx₀_tl : x₀ ∈ tl := (List.mem_cons.mp hx₀).resolve_left heq
          simp only [List.map_cons, List.sum_cons,
            h0 hd List.mem_cons_self (Ne.symm heq), zero_add]
          exact ih htl_nd hx₀_tl (fun x hx hne => h0 x (List.mem_cons_of_mem _ hx) hne)

  have hFilterMapSum : ∀ {α β : Type} [AddCommMonoid β] (xs : List α) (p : α → Bool) (F : α → β),
      (xs.map (fun x => if p x then F x else 0)).sum = ((xs.filter p).map F).sum := by
    intro α β _ xs p F
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases p hd <;> simp [ih]

  have hEvalSum : ∀ {α : Type} (xs : List α) (F : α → (LinkLeeGen → ℚ)) (g : LinkLeeGen),
      (xs.map F).sum g = (xs.map (fun x => F x g)).sum := by
    intro α xs F g
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]

  have hLinZero : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → Φ 0 = 0 := by
    intro Φ hLin
    have h0 : (0 : ℚ) • (0 : LinkLeeGen → ℚ) + (0 : ℚ) • (0 : LinkLeeGen → ℚ) = 0 := by simp
    rw [← h0, hLin 0 0 0 0]
    simp

  have hLinAdd : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → ∀ u w : LinkLeeGen → ℚ, Φ (u + w) = Φ u + Φ w := by
    intro Φ hLin u w
    have h1 : (1 : ℚ) • u + (1 : ℚ) • w = u + w := by simp
    rw [← h1, hLin u w 1 1]
    simp

  have hLinSmul : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → ∀ (c : ℚ) (u : LinkLeeGen → ℚ), Φ (c • u) = c • Φ u := by
    intro Φ hLin c u
    have hs : c • u + (0 : ℚ) • (0 : LinkLeeGen → ℚ) = c • u := by simp
    rw [← hs, hLin u 0 c 0]
    simp

  have hLinSum : ∀ {α : Type} {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → ∀ (xs : List α) (F : α → (LinkLeeGen → ℚ)),
        Φ (xs.map F).sum = (xs.map (fun x => Φ (F x))).sum := by
    intro α Φ hLin xs F
    induction xs with
    | nil => simp [hLinZero hLin]
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, hLinAdd hLin, ih]

  have hLinInGen : ∀ gens : List LinkLeeGen, IsLinearGenMap (inGenList gens) := by
    intro gens u w a b
    funext g
    simp only [inGenList, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    cases gens.contains g <;> simp

  have hBasisExp : ∀ (gens : List LinkLeeGen), gens.Nodup →
      ∀ z : LinkLeeGen → ℚ,
        inGenList gens z = (gens.map (fun a => z a • deltaLeeGen a)).sum := by
    intro gens hnd z
    funext g
    rw [hEvalSum]
    unfold inGenList deltaLeeGen
    induction gens with
    | nil => simp
    | cons a tl ih =>
        rcases List.nodup_cons.mp hnd with ⟨ha_not, htl_nd⟩
        by_cases hga : g = a
        · subst hga
          have hcont : (g :: tl).contains g = true := by simp
          have htl_zero :
              (tl.map (fun x => (z x • fun g' => if g' = x then (1 : ℚ) else 0) g)).sum = 0 := by
            apply List.sum_eq_zero
            intro y hy
            rcases List.mem_map.mp hy with ⟨x, hx_mem, rfl⟩
            have hne : g ≠ x := fun heq => ha_not (heq ▸ hx_mem)
            simp [Pi.smul_apply, smul_eq_mul, hne]
          rw [hcont, List.map_cons, List.sum_cons, htl_zero]
          simp [Pi.smul_apply, smul_eq_mul]
        · have hcont : (a :: tl).contains g = tl.contains g :=
            Bool.eq_iff_iff.mpr (by simp [hga])
          rw [hcont, List.map_cons, List.sum_cons, ih htl_nd]
          simp [Pi.smul_apply, smul_eq_mul, hga]

  have hFindCongr : ∀ {α : Type} (xs : List α) (P Q : α → Bool),
      (∀ x ∈ xs, P x = Q x) → xs.find? P = xs.find? Q := by
    intro α xs P Q hPQ
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.find?_cons, hPQ hd List.mem_cons_self]
        cases Q hd <;> simp [ih (fun x hx => hPQ x (List.mem_cons_of_mem _ hx))]

  have hValidIff : ∀ (D₀ : PlanarDiagram) (w f : List Bool),
      isValidLeeGen D₀ (w, f) = true ↔
        w.length = D₀.length ∧
        f.length = 4 * D₀.length ∧
        ∀ p < 4 * D₀.length,
          f.getD (sigmaArcFlat D₀ p) false = f.getD p false ∧
          f.getD (sigmaResFlat w p) false = f.getD p false := by
    intro D₀ w f
    simp only [isValidLeeGen, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    tauto

  
  have hRepGetD0 : ∀ (m idx : ℕ), (List.replicate m 0).getD idx 0 = 0 := by
    intro m idx
    by_cases hlt : idx < (List.replicate m 0).length
    · rw [List.getD_eq_getElem _ 0 hlt, List.getElem_replicate]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl

  have hL₀ : IsValidCheckerboardLink L₀ := by
    rcases hM with ⟨hWfOr, hCCLen, _, _, _, hCC1, hCC2, _, _, _, _, _⟩
    have hWf : IsWellFormedDiagram M.crossings ∧
        ∀ p < 4 * M.crossings.length,
          refPortIn M.crossings (sigmaArcFlat M.crossings p) = !refPortIn M.crossings p := by
      rcases hWfOr with ⟨h0, _⟩ | hWf
      · omega
      · exact hWf
    refine ⟨Or.inr hWf, hCCLen, rfl, by simp [L₀, r3ZeroFreeLink], rfl, hCC1, hCC2,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro p _
      simp only [L₀, r3ZeroFreeLink, hRepGetD0]
    · intro r _ j _
      simp only [L₀, r3ZeroFreeLink, hRepGetD0]
    · intro α hα
      rcases List.mem_replicate.mp hα with ⟨_, rfl⟩
      exact le_refl 0
    · intro α hα
      cases hα
    · intro α hα
      have hα0 : α = 0 := Nat.eq_zero_of_le_zero hα
      subst hα0
      apply List.mem_append_left
      exact List.mem_replicate.mpr ⟨by omega, rfl⟩

  have hCombM : LinkDiagramCombinatorics M := valid_link_lee_gens_and_circles M hM
  have hCombL0 : LinkDiagramCombinatorics L₀ := valid_link_lee_gens_and_circles L₀ hL₀
  have hPsi0 := psi_basis_hadamard_and_diff L₀ hL₀ rfl hn

  rcases hCombM with
    ⟨_, _, hArcLt, _, hResProps, _, _, hCircMem, hSameSymm, hSameTrans,
     hReps, hConst, hBoolLists, _, hLinkGensM, _, _⟩
  rcases hCombL0 with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hLinkGensL0, _, _⟩
  rcases hPsi0 with ⟨_, _, _, hHadamard0, hPsiDiff0⟩

  have hSameRefl : ∀ (w : List Bool) (p : ℕ),
      p < 4 * M.crossings.length → sameCircleFlat M.crossings w p p = true := by
    intro w p hp
    exact (hCircMem w p hp p).mpr ⟨hp, Relation.ReflTransGen.refl⟩

  have hSameArc : ∀ (w : List Bool) (p : ℕ),
      p < 4 * M.crossings.length →
      sameCircleFlat M.crossings w p (sigmaArcFlat M.crossings p) = true := by
    intro w p hp
    exact (hCircMem w p hp _).mpr ⟨(hArcLt p).mp hp, Relation.ReflTransGen.single (Or.inl rfl)⟩

  have hSameRes : ∀ (w : List Bool) (p : ℕ),
      p < 4 * M.crossings.length →
      sameCircleFlat M.crossings w p (sigmaResFlat w p) = true := by
    intro w p hp
    exact (hCircMem w p hp _).mpr ⟨((hResProps w p).2).mp hp, Relation.ReflTransGen.single (Or.inr rfl)⟩

  
  have hLiftLin : ∀ ff : List Bool, IsLinearGenMap (r3FreeLift ff) := by
    intro ff u w a b
    funext g
    simp only [r3FreeLift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    cases (g.2.2 == ff) <;> simp

  have hGensL0_eq : allValidLinkLeeGens L₀ =
      (allValidLeeGens M.crossings).map (fun x => (x.1, x.2, ([] : List Bool))) := by
    unfold allValidLinkLeeGens
    change (allValidLeeGens M.crossings).flatMap (fun x => [(x.1, x.2, ([] : List Bool))]) = _
    induction (allValidLeeGens M.crossings) with
    | nil => rfl
    | cons hd tl ih => simp [ih]

  have hLiftDiff : ∀ (ff : List Bool) (w₀ : LinkLeeGen → ℚ),
      ff.length = M.numFree →
      linkLeeDiff M (r3FreeLift ff w₀) = r3FreeLift ff (linkLeeDiff L₀ w₀) := by
    intro ff w₀ hff
    funext ⟨vg', fpg', ffg'⟩
    by_cases hff_eq : ffg' = ff
    · subst ffg'
      have hbeq : (ff == ff) = true := beq_self_eq_true ff
      have hcont_eq : (allValidLinkLeeGens M).contains (vg', fpg', ff) =
          (allValidLinkLeeGens L₀).contains (vg', fpg', []) := by
        apply Bool.eq_iff_iff.mpr
        rw [List.contains_iff_mem, List.contains_iff_mem, hLinkGensM.2, hLinkGensL0.2]
        exact ⟨fun h => ⟨h.1, rfl⟩, fun h => ⟨h.1, hff⟩⟩
      unfold linkLeeDiff
      change (if (allValidLinkLeeGens M).contains (vg', fpg', ff) then _ else 0) =
        if (ff == ff) then (if (allValidLinkLeeGens L₀).contains (vg', fpg', []) then _ else 0) else 0
      rw [hbeq, if_pos rfl, hcont_eq]
      split_ifs with hmem
      · rw [hGensL0_eq, List.map_map]
        unfold allValidLinkLeeGens
        have hFlatSum : ∀ (gs : List LeeGen),
            ((gs.flatMap (fun x => (allBoolLists M.numFree).map (fun ff₁ => (x.1, x.2, ff₁)))).map
              (fun g => r3FreeLift ff w₀ g * (linkLeeDiffCoeffInt M g (vg', fpg', ff) : ℚ))).sum =
            (gs.map (fun x : LeeGen =>
              w₀ (x.1, x.2, []) * (leeDiffCoeffInt M.crossings x (vg', fpg') : ℚ))).sum := by
          intro gs
          induction gs with
          | nil => rfl
          | cons x tl ih =>
              rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
                List.map_cons, List.sum_cons, ih]
              congr 1
              rw [hSumEqSingle (allBoolLists M.numFree) ff _
                (hBoolLists M.numFree).1 (((hBoolLists M.numFree).2 ff).mpr hff)]
              · unfold r3FreeLift linkLeeDiffCoeffInt
                simp [hbeq]
              · intro ff₁ _ hne
                unfold r3FreeLift
                simp [hne]
        rw [hFlatSum]
        apply congrArg List.sum
        apply List.map_congr_left
        intro ⟨vx, fpx⟩ _
        dsimp only [Function.comp, linkLeeDiffCoeffInt, L₀, r3ZeroFreeLink]
        simp
      · rfl
    · have hne_b : ¬ ((ffg' == ff) = true) := by simpa [beq_iff_eq] using hff_eq
      unfold linkLeeDiff
      change (if (allValidLinkLeeGens M).contains (vg', fpg', ffg') then _ else 0) =
        if (ffg' == ff) then _ else 0
      rw [if_neg hne_b]
      split_ifs with hmem
      · apply List.sum_eq_zero
        intro y hy
        rcases List.mem_map.mp hy with ⟨g, _, rfl⟩
        by_cases hgff : g.2.2 = ff
        · have hg_ne : ¬ ((g.2.2 == ffg') = true) := by
            rw [hgff]; simpa [beq_iff_eq] using Ne.symm hff_eq
          unfold linkLeeDiffCoeffInt
          simp [hg_ne]
        · have hg_ne : ¬ ((g.2.2 == ff) = true) := by simpa [beq_iff_eq] using hgff
          unfold r3FreeLift
          simp [hg_ne]
      · rfl

  
  have hUnredDiff : ∀ (v κ ff : List Bool),
      isValidLeeGen M.crossings (v, κ) = true →
      ff.length = M.numFree →
      linkLeeDiff M (r3PsiLift M v κ ff) =
        ((List.range M.crossings.length).map (fun r =>
          muEdgeCoeff M.crossings v κ r • r3PsiLift M (v.set r true) κ ff)).sum := by
    intro v κ ff hv hff
    calc linkLeeDiff M (r3PsiLift M v κ ff)
      _ = r3FreeLift ff (linkLeeDiff L₀ (psiBasis L₀ v κ)) := hLiftDiff ff _ hff
      _ = r3FreeLift ff (((List.range M.crossings.length).map (fun r =>
            muEdgeCoeff M.crossings v κ r • psiBasis L₀ (v.set r true) κ)).sum) := by
            rw [(hPsiDiff0 v κ hv).1]
            rfl
      _ = ((List.range M.crossings.length).map (fun r =>
            muEdgeCoeff M.crossings v κ r • r3PsiLift M (v.set r true) κ ff)).sum := by
            rw [hLinSum (hLiftLin ff)]
            apply congrArg List.sum
            apply List.map_congr_left
            intro r _
            exact hLinSmul (hLiftLin ff) _ _

  have hStepValid : ∀ (v κ : List Bool) (r : ℕ),
      isValidLeeGen M.crossings (v, κ) = true →
      r < M.crossings.length →
      muEdgeCoeff M.crossings v κ r ≠ 0 →
      isValidLeeGen M.crossings (v.set r true, κ) = true := by
    intro v κ r hv hr hmu
    unfold muEdgeCoeff at hmu
    rw [if_pos hr] at hmu
    have hcond_f : (v.getD r false || (κ.getD (4 * r) false != κ.getD (4 * r + 2) false)) = false := by
      cases hc : (v.getD r false || (κ.getD (4 * r) false != κ.getD (4 * r + 2) false))
      · rfl
      · rw [hc] at hmu; simp at hmu
    have hvr : v.getD r false = false := by
      cases hv_r : v.getD r false
      · rfl
      · rw [hv_r] at hcond_f; cases hcond_f
    have hκr : κ.getD (4 * r) false = κ.getD (4 * r + 2) false := by
      cases hk1 : κ.getD (4 * r) false <;> cases hk2 : κ.getD (4 * r + 2) false <;>
        rw [hvr, hk1, hk2] at hcond_f <;> first | rfl | cases hcond_f
    exact ((hPsiDiff0 v κ hv).2 r hr hvr hκr).1

  
  let survGens := (allValidLinkLeeGens M).filter (fun g => isR3SurvTail (g.1.drop n))

  have hComp001 : ∀ (v κ ff : List Bool),
      isValidLeeGen M.crossings (v, κ) = true →
      v.drop n = [true, false, false] →
      ff.length = M.numFree →
      let bκ := r3Comp001 M n (v, κ, ff)
      isValidLeeGen M.crossings (bκ.1, bκ.2.1) = true ∧
      (∀ k < 4 * n + 6, bκ.2.1.getD (extM.getD k 0) false = κ.getD (extM.getD k 0) false) ∧
      (survGens.map (fun a => r3PsiLift M v κ ff a • deltaLeeGen (r3Comp001 M n a))).sum =
        r3PsiLift M bκ.1 bκ.2.1 ff := by
    intro v κ ff hv hTail hff
    dsimp only
    let bκ := r3Comp001 M n (v, κ, ff)
    have hv_len : v.length = n + 3 := ((hValidIff M.crossings v κ).mp hv).1.trans hLen
    let v₀ := v.take n
    have hv₀_len : v₀.length = n := by
      dsimp only [v₀]; rw [List.length_take]; omega
    have hv_eq : v₀ ++ [true, false, false] = v := by
      dsimp only [v₀]; rw [← hTail, List.take_append_drop n v]
    let v₀₀₁ := v₀ ++ [false, false, true]
    have hv001_len : v₀₀₁.length = n + 3 := by simp [v₀₀₁, hv₀_len]
    let loopC := circleOfFlat M.crossings (v₀ ++ [true, false, true]) (4 * n + 1)
    rcases hLoc with ⟨hext_len, hext_nd, hext_bd, hLocV0⟩
    obtain ⟨hLoopIff, ⟨k₀, hk₀_lt, hk₀_eq⟩, ⟨k₉, hk₉_lt, hk₉_eq⟩, hLoopSame, hExtSame⟩ :=
      hLocV0 v₀ hv₀_len
    have hLoopSameV : ∀ p < 4 * (n + 3), loopC.contains p = true →
        sameCircleFlat M.crossings v₀₀₁ p (4 * n) = true ∧
        sameCircleFlat M.crossings v p (4 * n + 9) = true := by
      intro p hp hc
      simpa only [hv_eq] using hLoopSame p hp hc
    have hExtSameV : ∀ j₁ < 4 * n + 6, ∀ j₂ < 4 * n + 6,
        sameCircleFlat M.crossings v₀₀₁ (extM.getD j₁ 0) (extM.getD j₂ 0) =
          sameCircleFlat M.crossings v (extM.getD j₁ 0) (extM.getD j₂ 0) := by
      intro j₁ hj₁ j₂ hj₂
      simpa only [hv_eq] using hExtSame j₁ hj₁ j₂ hj₂

    have hSetGetD : ∀ (b : Bool) (f : List Bool) (p : ℕ),
        p < 4 * (n + 3) →
        (setCircleLabelFlat (n + 3) loopC b f).getD p false =
          if loopC.contains p then b else f.getD p false := by
      intro b f p hp
      unfold setCircleLabelFlat
      have hlen : p < ((List.range (4 * (n + 3))).map
          (fun q => if loopC.contains q then b else f.getD q false)).length := by simp [hp]
      rw [List.getD_eq_getElem _ false hlen, List.getElem_map, List.getElem_range]

    have hExtNotLoop : ∀ k < 4 * n + 6, loopC.contains (extM.getD k 0) = false := by
      intro k hk
      cases hc : loopC.contains (extM.getD k 0)
      · rfl
      · exfalso
        exact ((hLoopIff (extM.getD k 0) (hext_bd k hk)).mp hc) k hk rfl

    have hSetExt : ∀ (b : Bool) (f : List Bool) (k : ℕ),
        k < 4 * n + 6 →
        (setCircleLabelFlat (n + 3) loopC b f).getD (extM.getD k 0) false =
          f.getD (extM.getD k 0) false := by
      intro b f k hk
      rw [hSetGetD b f (extM.getD k 0) (hext_bd k hk), hExtNotLoop k hk]
      rfl

    have hb_ext : ∀ k < 4 * n + 6,
        bκ.2.1.getD (extM.getD k 0) false = κ.getD (extM.getD k 0) false := by
      intro k hk
      exact hSetExt (κ.getD (4 * n) false) κ k hk

    have hTransferValid : ∀ (v_src v_dst : List Bool) (k_anc : ℕ) (f : List Bool),
        v_src.length = n + 3 →
        v_dst.length = n + 3 →
        k_anc < 4 * n + 6 →
        (∀ p < 4 * (n + 3), loopC.contains p = true →
          sameCircleFlat M.crossings v_dst p (extM.getD k_anc 0) = true) →
        (∀ j₁ < 4 * n + 6, ∀ j₂ < 4 * n + 6,
          sameCircleFlat M.crossings v_dst (extM.getD j₁ 0) (extM.getD j₂ 0) =
            sameCircleFlat M.crossings v_src (extM.getD j₁ 0) (extM.getD j₂ 0)) →
        isValidLeeGen M.crossings (v_src, f) = true →
        isValidLeeGen M.crossings
          (v_dst, setCircleLabelFlat (n + 3) loopC (f.getD (extM.getD k_anc 0) false) f) = true := by
      intro v_src v_dst k_anc f _ hvd_len hk_anc hAnc hSameExt hf_val
      let b_anc := f.getD (extM.getD k_anc 0) false
      let f' := setCircleLabelFlat (n + 3) loopC b_anc f
      have hPortWit : ∀ p < 4 * (n + 3), ∃ kp < 4 * n + 6,
          sameCircleFlat M.crossings v_dst p (extM.getD kp 0) = true ∧
          f'.getD p false = f.getD (extM.getD kp 0) false := by
        intro p hp
        cases hc : loopC.contains p
        · have hex : ∃ kp < 4 * n + 6, p = extM.getD kp 0 := by
            by_contra hall
            push_neg at hall
            have hct := (hLoopIff p hp).mpr hall
            rw [hc] at hct
            cases hct
          rcases hex with ⟨kp, hkp, hp_eq⟩
          refine ⟨kp, hkp, ?_, ?_⟩
          · rw [← hp_eq]
            exact hSameRefl v_dst p (by omega)
          · dsimp only [f']
            rw [hSetGetD b_anc f p hp, hc]
            simp [hp_eq]
        · refine ⟨k_anc, hk_anc, hAnc p hp hc, ?_⟩
          dsimp only [f']
          rw [hSetGetD b_anc f p hp, hc]
          rfl
      have hSameEq : ∀ p < 4 * (n + 3), ∀ q < 4 * (n + 3),
          sameCircleFlat M.crossings v_dst p q = true →
          f'.getD p false = f'.getD q false := by
        intro p hp q hq hpq
        obtain ⟨kp, hkp, hsp, hfp⟩ := hPortWit p hp
        obtain ⟨kq, hkq, hsq, hfq⟩ := hPortWit q hq
        have hep_lt : extM.getD kp 0 < 4 * M.crossings.length := by
          have := hext_bd kp hkp; omega
        have heq_lt : extM.getD kq 0 < 4 * M.crossings.length := by
          have := hext_bd kq hkq; omega
        have hp_lt : p < 4 * M.crossings.length := by omega
        have hq_lt : q < 4 * M.crossings.length := by omega
        have hs1 : sameCircleFlat M.crossings v_dst (extM.getD kp 0) p = true := by
          rw [hSameSymm v_dst _ p hep_lt hp_lt]; exact hsp
        have hs2 : sameCircleFlat M.crossings v_dst (extM.getD kp 0) q = true :=
          hSameTrans v_dst _ p q hep_lt hp_lt hq_lt hs1 hpq
        have hs3 : sameCircleFlat M.crossings v_dst (extM.getD kp 0) (extM.getD kq 0) = true :=
          hSameTrans v_dst _ q _ hep_lt hq_lt heq_lt hs2 hsq
        have hs_src : sameCircleFlat M.crossings v_src (extM.getD kp 0) (extM.getD kq 0) = true := by
          rwa [← hSameExt kp hkp kq hkq]
        rw [hfp, hfq]
        exact hConst v_src f hf_val _ _ hep_lt heq_lt hs_src
      rw [hValidIff]
      refine ⟨hvd_len.trans hLen.symm, ?_, ?_⟩
      · dsimp only [f', setCircleLabelFlat]
        simp [hLen]
      · intro p hp
        have hp' : p < 4 * (n + 3) := by omega
        have harc_lt : sigmaArcFlat M.crossings p < 4 * (n + 3) := by
          have := (hArcLt p).mp hp; omega
        have hres_lt : sigmaResFlat v_dst p < 4 * (n + 3) := by
          have := ((hResProps v_dst p).2).mp hp; omega
        exact ⟨(hSameEq p hp' _ harc_lt (hSameArc v_dst p hp)).symm,
               (hSameEq p hp' _ hres_lt (hSameRes v_dst p hp)).symm⟩

    have hFwdValid : ∀ fp : List Bool,
        isValidLeeGen M.crossings (v, fp) = true →
        isValidLeeGen M.crossings
          (v₀₀₁, setCircleLabelFlat (n + 3) loopC (fp.getD (4 * n) false) fp) = true := by
      intro fp hfp
      have h := hTransferValid v v₀₀₁ k₀ fp hv_len hv001_len hk₀_lt
        (fun p hp hc => by rw [hk₀_eq]; exact (hLoopSameV p hp hc).1) hExtSameV hfp
      rwa [hk₀_eq] at h

    have hb_val : isValidLeeGen M.crossings (bκ.1, bκ.2.1) = true := hFwdValid κ hv

    have hBwdValid : ∀ fph : List Bool,
        isValidLeeGen M.crossings (v₀₀₁, fph) = true →
        isValidLeeGen M.crossings
          (v, setCircleLabelFlat (n + 3) loopC (fph.getD (4 * n + 9) false) fph) = true := by
      intro fph hfph
      have h := hTransferValid v₀₀₁ v k₉ fph hv001_len hv_len hk₉_lt
        (fun p hp hc => by rw [hk₉_eq]; exact (hLoopSameV p hp hc).2)
        (fun j₁ hj₁ j₂ hj₂ => (hExtSameV j₁ hj₁ j₂ hj₂).symm) hfph
      rwa [hk₉_eq] at h

    have hReachExt : ∀ (v' : List Bool), (v' = v ∨ v' = v₀₀₁) →
        ∀ p < 4 * (n + 3), ∃ k < 4 * n + 6,
          sameCircleFlat M.crossings v' p (extM.getD k 0) = true := by
      intro v' hv' p hp
      cases hc : loopC.contains p
      · have hex : ∃ k < 4 * n + 6, p = extM.getD k 0 := by
          by_contra hall
          push_neg at hall
          have hct := (hLoopIff p hp).mpr hall
          rw [hc] at hct
          cases hct
        rcases hex with ⟨k, hk, hp_eq⟩
        refine ⟨k, hk, ?_⟩
        rw [← hp_eq]
        exact hSameRefl v' p (by omega)
      · rcases hv' with rfl | rfl
        · refine ⟨k₉, hk₉_lt, ?_⟩
          rw [hk₉_eq]
          exact (hLoopSameV p hp hc).2
        · refine ⟨k₀, hk₀_lt, ?_⟩
          rw [hk₀_eq]
          exact (hLoopSameV p hp hc).1

    let invCompFp : List Bool → List Bool := fun fph =>
      setCircleLabelFlat (n + 3) loopC (fph.getD (4 * n + 9) false) fph
    let invComp : LinkLeeGen → LinkLeeGen := fun h => (v, invCompFp h.2.1, ff)

    have hBoolListExt : ∀ (f₁ f₂ : List Bool),
        f₁.length = 4 * (n + 3) → f₂.length = 4 * (n + 3) →
        (∀ p < 4 * (n + 3), f₁.getD p false = f₂.getD p false) → f₁ = f₂ := by
      intro f₁ f₂ hl₁ hl₂ heq
      apply List.ext_getElem (hl₁.trans hl₂.symm)
      intro p hp₁ hp₂
      have hp : p < 4 * (n + 3) := by omega
      rw [← List.getD_eq_getElem f₁ false hp₁, ← List.getD_eq_getElem f₂ false hp₂]
      exact heq p hp

    have hCompRightInv : ∀ fph : List Bool,
        isValidLeeGen M.crossings (v₀₀₁, fph) = true →
        r3Comp001 M n (invComp (v₀₀₁, fph, ff)) = (v₀₀₁, fph, ff) := by
      intro fph hfph_val
      have hfph_len : fph.length = 4 * (n + 3) := by
        have := ((hValidIff M.crossings v₀₀₁ fph).mp hfph_val).2.1; omega
      have h4n_eq : (invCompFp fph).getD (4 * n) false = fph.getD (4 * n) false := by
        have h := hSetExt (fph.getD (4 * n + 9) false) fph k₀ hk₀_lt
        rwa [hk₀_eq] at h
      unfold r3Comp001
      dsimp only [invComp]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      rw [h4n_eq]
      apply hBoolListExt _ fph (by simp [setCircleLabelFlat]) hfph_len
      intro p hp
      rw [hSetGetD _ _ p hp]
      cases hc : loopC.contains p
      · simp only [Bool.false_eq_true, ↓reduceIte, invCompFp]
        rw [hSetGetD _ _ p hp, hc]
        rfl
      · simp only [↓reduceIte]
        exact (hConst v₀₀₁ fph hfph_val p (4 * n) (by omega) (by omega)
          (hLoopSameV p hp hc).1).symm

    have hCompLeftInv : ∀ fp : List Bool,
        isValidLeeGen M.crossings (v, fp) = true →
        invComp (r3Comp001 M n (v, fp, ff)) = (v, fp, ff) := by
      intro fp hfp_val
      have hfp_len : fp.length = 4 * (n + 3) := by
        have := ((hValidIff M.crossings v fp).mp hfp_val).2.1; omega
      let h := r3Comp001 M n (v, fp, ff)
      have h4n9_eq : h.2.1.getD (4 * n + 9) false = fp.getD (4 * n + 9) false := by
        have h1 := hSetExt (fp.getD (4 * n) false) fp k₉ hk₉_lt
        rwa [hk₉_eq] at h1
      change (v, setCircleLabelFlat (n + 3) loopC (h.2.1.getD (4 * n + 9) false) h.2.1, ff) =
        (v, fp, ff)
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      rw [h4n9_eq]
      apply hBoolListExt _ fp (by simp [setCircleLabelFlat]) hfp_len
      intro p hp
      rw [hSetGetD _ _ p hp]
      cases hc : loopC.contains p
      · simp only [Bool.false_eq_true, ↓reduceIte, h, r3Comp001]
        rw [hSetGetD _ _ p hp, hc]
        rfl
      · simp only [↓reduceIte]
        exact (hConst v fp hfp_val p (4 * n + 9) (by omega) (by omega)
          (hLoopSameV p hp hc).2).symm

    let minExtIdx : List Bool → ℕ → ℕ := fun v' p =>
      (((List.range (4 * n + 6)).find? (fun k =>
        sameCircleFlat M.crossings v' p (extM.getD k 0))).getD 0)
    let extReps : List ℕ :=
      (List.range (4 * n + 6)).filter (fun k =>
        (List.range (4 * n + 6)).find? (fun j =>
          sameCircleFlat M.crossings v (extM.getD k 0) (extM.getD j 0)) == some k)

    have hMinExtSpec : ∀ (v' : List Bool), (v' = v ∨ v' = v₀₀₁) →
        ∀ p < 4 * (n + 3),
          minExtIdx v' p < 4 * n + 6 ∧
          sameCircleFlat M.crossings v' p (extM.getD (minExtIdx v' p) 0) = true ∧
          minExtIdx v' p ∈ extReps := by
      intro v' hv' p hp
      obtain ⟨k_wit, hk_wit, hs_wit⟩ := hReachExt v' hv' p hp
      have hisSome : ((List.range (4 * n + 6)).find? (fun k =>
          sameCircleFlat M.crossings v' p (extM.getD k 0))).isSome = true :=
        List.find?_isSome.mpr ⟨k_wit, List.mem_range.mpr hk_wit, hs_wit⟩
      obtain ⟨m, hm_find⟩ := Option.isSome_iff_exists.mp hisSome
      have hm_eq : minExtIdx v' p = m := by dsimp only [minExtIdx]; rw [hm_find]; rfl
      have hm_lt : m < 4 * n + 6 := List.mem_range.mp (List.mem_of_find?_eq_some hm_find)
      have hm_sc : sameCircleFlat M.crossings v' p (extM.getD m 0) = true :=
        @List.find?_some _ (fun k => sameCircleFlat M.crossings v' p (extM.getD k 0)) m _ hm_find
      rw [hm_eq]
      refine ⟨hm_lt, hm_sc, ?_⟩
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr hm_lt, beq_iff_eq.mpr ?_⟩
      rw [← hm_find]
      apply hFindCongr
      intro j hj_mem
      have hj : j < 4 * n + 6 := List.mem_range.mp hj_mem
      have hv_to_v' : sameCircleFlat M.crossings v (extM.getD m 0) (extM.getD j 0) =
          sameCircleFlat M.crossings v' (extM.getD m 0) (extM.getD j 0) := by
        rcases hv' with rfl | rfl
        · rfl
        · exact (hExtSameV m hm_lt j hj).symm
      rw [hv_to_v']
      have hp_lt : p < 4 * M.crossings.length := by omega
      have hem_lt : extM.getD m 0 < 4 * M.crossings.length := by
        have := hext_bd m hm_lt; omega
      have hej_lt : extM.getD j 0 < 4 * M.crossings.length := by
        have := hext_bd j hj; omega
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro h1
        exact hSameTrans v' p _ _ hp_lt hem_lt hej_lt hm_sc h1
      · intro h2
        have hsym : sameCircleFlat M.crossings v' (extM.getD m 0) p = true := by
          rw [hSameSymm v' _ p hem_lt hp_lt]; exact hm_sc
        exact hSameTrans v' _ p _ hem_lt hp_lt hej_lt hsym h2

    have hPermExtReps : ∀ (v' : List Bool), (v' = v ∨ v' = v₀₀₁) →
        ((circleRepsFlat M.crossings v').map (minExtIdx v')).Perm extReps := by
      intro v' hv'
      have hMapNd : ((circleRepsFlat M.crossings v').map (minExtIdx v')).Nodup := by
        apply List.Nodup.map_on _ (hReps v').1
        intro r₁ hr₁ r₂ hr₂ heq
        have hr₁_lt4 : r₁ < 4 * M.crossings.length := (hReps v').2.1 r₁ hr₁
        have hr₂_lt4 : r₂ < 4 * M.crossings.length := (hReps v').2.1 r₂ hr₂
        obtain ⟨hm₁_lt, hs₁, _⟩ := hMinExtSpec v' hv' r₁ (by omega)
        obtain ⟨_, hs₂, _⟩ := hMinExtSpec v' hv' r₂ (by omega)
        rw [heq] at hs₁ hm₁_lt
        have hem_lt : extM.getD (minExtIdx v' r₂) 0 < 4 * M.crossings.length := by
          have := hext_bd _ hm₁_lt; omega
        have hs₂_sym : sameCircleFlat M.crossings v' (extM.getD (minExtIdx v' r₂) 0) r₂ = true := by
          rw [hSameSymm v' _ r₂ hem_lt hr₂_lt4]; exact hs₂
        have hr₁r₂ : sameCircleFlat M.crossings v' r₁ r₂ = true :=
          hSameTrans v' r₁ _ r₂ hr₁_lt4 hem_lt hr₂_lt4 hs₁ hs₂_sym
        obtain ⟨r₀, _, hr₀_uniq⟩ := (hReps v').2.2 r₁ hr₁_lt4
        exact (hr₀_uniq r₁ ⟨hr₁, hSameRefl v' r₁ hr₁_lt4⟩).trans
          (hr₀_uniq r₂ ⟨hr₂, hr₁r₂⟩).symm
      rw [List.perm_ext_iff_of_nodup hMapNd (List.Nodup.filter _ List.nodup_range)]
      intro m
      constructor
      · intro hm_map
        rcases List.mem_map.mp hm_map with ⟨r, hr, rfl⟩
        have hr_lt := (hReps v').2.1 r hr
        exact (hMinExtSpec v' hv' r (by omega)).2.2
      · intro hm_ext
        have hm_lt : m < 4 * n + 6 := List.mem_range.mp (List.mem_filter.mp hm_ext).1
        have hm_find : (List.range (4 * n + 6)).find? (fun j =>
            sameCircleFlat M.crossings v (extM.getD m 0) (extM.getD j 0)) = some m :=
          beq_iff_eq.mp (List.mem_filter.mp hm_ext).2
        have hem_lt : extM.getD m 0 < 4 * M.crossings.length := by
          have := hext_bd m hm_lt; omega
        obtain ⟨r, ⟨hr_mem, hmr⟩, _⟩ := (hReps v').2.2 (extM.getD m 0) hem_lt
        have hr_lt : r < 4 * M.crossings.length := (hReps v').2.1 r hr_mem
        have hrm : sameCircleFlat M.crossings v' r (extM.getD m 0) = true := by
          rw [hSameSymm v' r _ hr_lt hem_lt]; exact hmr
        have hr_find : (List.range (4 * n + 6)).find? (fun j =>
            sameCircleFlat M.crossings v' r (extM.getD j 0)) = some m := by
          rw [← hm_find]
          apply hFindCongr
          intro j hj_mem
          have hj : j < 4 * n + 6 := List.mem_range.mp hj_mem
          have hej_lt : extM.getD j 0 < 4 * M.crossings.length := by
            have := hext_bd j hj; omega
          have hv'_to_v : sameCircleFlat M.crossings v' (extM.getD m 0) (extM.getD j 0) =
              sameCircleFlat M.crossings v (extM.getD m 0) (extM.getD j 0) := by
            rcases hv' with rfl | rfl
            · rfl
            · exact hExtSameV m hm_lt j hj
          rw [← hv'_to_v]
          apply Bool.eq_iff_iff.mpr
          constructor
          · intro h1
            exact hSameTrans v' _ r _ hem_lt hr_lt hej_lt hmr h1
          · intro h2
            exact hSameTrans v' r _ _ hr_lt hem_lt hej_lt hrm h2
        refine List.mem_map.mpr ⟨r, hr_mem, ?_⟩
        dsimp only [minExtIdx]
        rw [hr_find]
        rfl

    refine ⟨hb_val, hb_ext, ?_⟩
    funext h
    rw [hEvalSum]
    by_cases hCond : isValidLeeGen M.crossings (h.1, h.2.1) = true ∧ h.1 = v₀₀₁ ∧ h.2.2 = ff
    · rcases h with ⟨vh, fph, ffh⟩
      rcases hCond with ⟨hh_val, hh1, hh22⟩
      dsimp only at hh_val hh1 hh22
      subst vh
      subst ffh
      let a_h : LinkLeeGen := invComp (v₀₀₁, fph, ff)
      have ha_val : isValidLeeGen M.crossings (v, invCompFp fph) = true := hBwdValid fph hh_val
      have ha_in : a_h ∈ survGens := by
        apply List.mem_filter.mpr
        refine ⟨(hLinkGensM.2 a_h).mpr ⟨ha_val, hff⟩, ?_⟩
        dsimp only [a_h, invComp]
        rw [hTail]
        rfl
      have hsurv_nd : survGens.Nodup := List.Nodup.filter _ hLinkGensM.1
      rw [hSumEqSingle survGens a_h _ hsurv_nd ha_in]
      · dsimp only [a_h]
        rw [hCompRightInv fph hh_val]
        simp only [Pi.smul_apply, deltaLeeGen, ↓reduceIte, smul_eq_mul, mul_one]
        unfold r3PsiLift r3FreeLift psiBasis
        dsimp only [invComp]
        have hcont_a : (allValidLinkLeeGens (r3ZeroFreeLink M)).contains (v, invCompFp fph, []) = true :=
          List.contains_iff_mem.mpr ((hLinkGensL0.2 _).mpr ⟨ha_val, rfl⟩)
        have hcont_h : (allValidLinkLeeGens (r3ZeroFreeLink M)).contains (v₀₀₁, fph, []) = true :=
          List.contains_iff_mem.mpr ((hLinkGensL0.2 _).mpr ⟨hh_val, rfl⟩)
        have hb1_eq : bκ.1 = v₀₀₁ := rfl
        rw [hb1_eq]
        simp only [beq_self_eq_true, ↓reduceIte, hcont_a, hcont_h, Bool.and_self]
        change ((circleRepsFlat M.crossings v).map _).prod =
          ((circleRepsFlat M.crossings v₀₀₁).map _).prod
        let extFactor : ℕ → ℚ := fun m =>
          if (!κ.getD (extM.getD m 0) false) && fph.getD (extM.getD m 0) false
          then (-1 : ℚ) else 1
        have hProdV :
            ((circleRepsFlat M.crossings v).map (fun p =>
              if (!κ.getD p false) && (invCompFp fph).getD p false then (-1 : ℚ) else 1)) =
            ((circleRepsFlat M.crossings v).map (minExtIdx v)).map extFactor := by
          rw [List.map_map]
          apply List.map_congr_left
          intro p hp_mem
          have hp_lt4 : p < 4 * M.crossings.length := (hReps v).2.1 p hp_mem
          obtain ⟨hm_lt, hpm, _⟩ := hMinExtSpec v (Or.inl rfl) p (by omega)
          have hem_lt4 : extM.getD (minExtIdx v p) 0 < 4 * M.crossings.length := by
            have := hext_bd _ hm_lt; omega
          have hk_eq : κ.getD p false = κ.getD (extM.getD (minExtIdx v p) 0) false :=
            hConst v κ hv p _ hp_lt4 hem_lt4 hpm
          have hf_eq : (invCompFp fph).getD p false =
              fph.getD (extM.getD (minExtIdx v p) 0) false := by
            rw [hConst v (invCompFp fph) ha_val p _ hp_lt4 hem_lt4 hpm]
            exact hSetExt _ fph _ hm_lt
          dsimp only [Function.comp, extFactor]
          rw [hk_eq, hf_eq]
        have hProd001 :
            ((circleRepsFlat M.crossings v₀₀₁).map (fun p =>
              if (!bκ.2.1.getD p false) && fph.getD p false then (-1 : ℚ) else 1)) =
            ((circleRepsFlat M.crossings v₀₀₁).map (minExtIdx v₀₀₁)).map extFactor := by
          rw [List.map_map]
          apply List.map_congr_left
          intro p hp_mem
          have hp_lt4 : p < 4 * M.crossings.length := (hReps v₀₀₁).2.1 p hp_mem
          obtain ⟨hm_lt, hpm, _⟩ := hMinExtSpec v₀₀₁ (Or.inr rfl) p (by omega)
          have hem_lt4 : extM.getD (minExtIdx v₀₀₁ p) 0 < 4 * M.crossings.length := by
            have := hext_bd _ hm_lt; omega
          have hbk_eq : bκ.2.1.getD p false = κ.getD (extM.getD (minExtIdx v₀₀₁ p) 0) false := by
            rw [hConst v₀₀₁ bκ.2.1 hb_val p _ hp_lt4 hem_lt4 hpm]
            exact hb_ext _ hm_lt
          have hf_eq : fph.getD p false = fph.getD (extM.getD (minExtIdx v₀₀₁ p) 0) false :=
            hConst v₀₀₁ fph hh_val p _ hp_lt4 hem_lt4 hpm
          dsimp only [Function.comp, extFactor]
          rw [hbk_eq, hf_eq]
        rw [hProdV, hProd001,
          ((hPermExtReps v (Or.inl rfl)).map extFactor).prod_eq,
          ((hPermExtReps v₀₀₁ (Or.inr rfl)).map extFactor).prod_eq]
      · intro a ha_mem hne
        by_cases hpsi0 : r3PsiLift M v κ ff a = 0
        · simp [Pi.smul_apply, hpsi0]
        · have ha_tup : a = (v, a.2.1, ff) := by
            rcases a with ⟨va, fpa, ffa⟩
            unfold r3PsiLift r3FreeLift psiBasis at hpsi0
            dsimp only at hpsi0 ⊢
            by_cases hffa : ffa = ff
            · by_cases hva : va = v
              · rw [hva, hffa]
              · have hvb : ¬ ((va == v) = true) := by simpa [beq_iff_eq] using hva
                simp [hvb] at hpsi0
            · have hffb : ¬ ((ffa == ff) = true) := by simpa [beq_iff_eq] using hffa
              simp [hffb] at hpsi0
          have ha_val' : isValidLeeGen M.crossings (v, a.2.1) = true := by
            have hall := (List.mem_filter.mp ha_mem).1
            have hv0 := ((hLinkGensM.2 a).mp hall).1
            rwa [ha_tup] at hv0
          have hcomp_ne : (v₀₀₁, fph, ff) ≠ r3Comp001 M n a := by
            intro heq
            apply hne
            rw [ha_tup, ← hCompLeftInv a.2.1 ha_val', ← ha_tup, ← heq]
          simp [Pi.smul_apply, deltaLeeGen, hcomp_ne]
    · have hrhs0 : r3PsiLift M bκ.1 bκ.2.1 ff h = 0 := by
        by_contra hne
        apply hCond
        change (if h.2.2 == ff then
          if (allValidLinkLeeGens L₀).contains (h.1, h.2.1, []) && (h.1 == bκ.1) then _ else 0
          else 0) ≠ 0 at hne
        have hff_eq : h.2.2 = ff := by
          by_contra hne_ff
          have hb : ¬ ((h.2.2 == ff) = true) := by simpa [beq_iff_eq] using hne_ff
          simp [hb] at hne
        rw [beq_iff_eq.mpr hff_eq, if_pos rfl] at hne
        cases hcond_b : ((allValidLinkLeeGens L₀).contains (h.1, h.2.1, []) && (h.1 == bκ.1))
        · rw [hcond_b] at hne
          simp at hne
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcond_b
          have hh_val : isValidLeeGen M.crossings (h.1, h.2.1) = true :=
            ((hLinkGensL0.2 (h.1, h.2.1, [])).mp (List.contains_iff_mem.mp hcond_b.1)).1
          exact ⟨hh_val, hcond_b.2, hff_eq⟩
      rw [hrhs0]
      apply List.sum_eq_zero
      intro y hy
      rcases List.mem_map.mp hy with ⟨a, ha_mem, rfl⟩
      by_contra hne
      simp only [Pi.smul_apply, smul_eq_mul, deltaLeeGen] at hne
      have hpsi_ne : r3PsiLift M v κ ff a ≠ 0 := fun h0 => hne (by simp [h0])
      have hh_eq : h = r3Comp001 M n a := by
        by_contra hh_ne
        exact hne (by simp [hh_ne])
      have ha_tup : a = (v, a.2.1, ff) := by
        rcases a with ⟨va, fpa, ffa⟩
        unfold r3PsiLift r3FreeLift psiBasis at hpsi_ne
        dsimp only at hpsi_ne ⊢
        by_cases hffa : ffa = ff
        · by_cases hva : va = v
          · rw [hva, hffa]
          · have hvb : ¬ ((va == v) = true) := by simpa [beq_iff_eq] using hva
            simp [hvb] at hpsi_ne
        · have hffb : ¬ ((ffa == ff) = true) := by simpa [beq_iff_eq] using hffa
          simp [hffb] at hpsi_ne
      have ha_val' : isValidLeeGen M.crossings (v, a.2.1) = true := by
        have hall := (List.mem_filter.mp ha_mem).1
        have hv0 := ((hLinkGensM.2 a).mp hall).1
        rwa [ha_tup] at hv0
      apply hCond
      rw [hh_eq, ha_tup]
      exact ⟨hFwdValid a.2.1 ha_val', rfl, rfl⟩

  
  have hPsiSupp : ∀ (v₁ κ₁ ff : List Bool),
      ff.length = M.numFree →
      ∀ g : LinkLeeGen, r3PsiLift M v₁ κ₁ ff g ≠ 0 →
        g ∈ allValidLinkLeeGens M ∧ g.1 = v₁ ∧ g.2.2 = ff := by
    intro v₁ κ₁ ff hff g hne
    change (if g.2.2 == ff then
      if (allValidLinkLeeGens L₀).contains (g.1, g.2.1, []) && (g.1 == v₁) then _ else 0
      else 0) ≠ 0 at hne
    have hff_eq : g.2.2 = ff := by
      by_contra hne_ff
      have hb : ¬ ((g.2.2 == ff) = true) := by simpa [beq_iff_eq] using hne_ff
      simp [hb] at hne
    rw [beq_iff_eq.mpr hff_eq, if_pos rfl] at hne
    cases hcond_b : ((allValidLinkLeeGens L₀).contains (g.1, g.2.1, []) && (g.1 == v₁))
    · rw [hcond_b] at hne
      simp at hne
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond_b
      have hg_val : isValidLeeGen M.crossings (g.1, g.2.1) = true :=
        ((hLinkGensL0.2 (g.1, g.2.1, [])).mp (List.contains_iff_mem.mp hcond_b.1)).1
      exact ⟨(hLinkGensM.2 g).mpr ⟨hg_val, (congrArg List.length hff_eq).trans hff⟩,
        hcond_b.2, hff_eq⟩

  have hProjPsi : ∀ (v₁ κ₁ ff : List Bool),
      ff.length = M.numFree →
      inGenList C₂.gens (r3PsiLift M v₁ κ₁ ff) =
        if isR3SurvTail (v₁.drop n) then r3PsiLift M v₁ κ₁ ff else 0 := by
    intro v₁ κ₁ ff hff
    funext g
    unfold inGenList
    cases hsurv : isR3SurvTail (v₁.drop n)
    · simp only [Bool.false_eq_true, ↓reduceIte, Pi.zero_apply]
      split_ifs with hcont
      · by_contra hne
        obtain ⟨_, hg1, _⟩ := hPsiSupp v₁ κ₁ ff hff g hne
        have hg_mem : g ∈ C₂.gens := List.contains_iff_mem.mp hcont
        rw [hChar.1] at hg_mem
        have hgs := (List.mem_filter.mp hg_mem).2
        rw [hg1, hsurv] at hgs
        cases hgs
      · rfl
    · simp only [↓reduceIte]
      split_ifs with hcont
      · rfl
      · symm
        by_contra hne
        obtain ⟨hg_all, hg1, _⟩ := hPsiSupp v₁ κ₁ ff hff g hne
        have hg_c2 : g ∈ C₂.gens := by
          rw [hChar.1]
          exact List.mem_filter.mpr ⟨hg_all, by rw [hg1]; exact hsurv⟩
        exact hcont (List.contains_iff_mem.mpr hg_c2)

  have hProjUnredSum : ∀ (v' κ' ff : List Bool),
      isValidLeeGen M.crossings (v', κ') = true →
      ff.length = M.numFree →
      inGenList C₂.gens (linkLeeDiff M (r3PsiLift M v' κ' ff)) =
        (((List.range (n + 3)).filter (fun r => isR3SurvTail ((v'.set r true).drop n))).map (fun r =>
          muEdgeCoeff M.crossings v' κ' r • r3PsiLift M (v'.set r true) κ' ff)).sum := by
    intro v' κ' ff hv' hff
    rw [hUnredDiff v' κ' ff hv' hff, hLen, hLinSum (hLinInGen C₂.gens)]
    have hMapEq :
        (List.range (n + 3)).map (fun r =>
          inGenList C₂.gens (muEdgeCoeff M.crossings v' κ' r • r3PsiLift M (v'.set r true) κ' ff)) =
        (List.range (n + 3)).map (fun r =>
          if isR3SurvTail ((v'.set r true).drop n) then
            muEdgeCoeff M.crossings v' κ' r • r3PsiLift M (v'.set r true) κ' ff
          else 0) := by
      apply List.map_congr_left
      intro r _
      rw [hLinSmul (hLinInGen C₂.gens), hProjPsi (v'.set r true) κ' ff hff]
      split_ifs <;> simp
    rw [hMapEq, hFilterMapSum]

  have hFilter001 : ∀ (v₀ : List Bool) (F : ℕ → (LinkLeeGen → ℚ)),
      v₀.length = n →
      (((List.range (n + 3)).filter (fun r =>
        isR3SurvTail (((v₀ ++ [false, false, true]).set r true).drop n))).map F).sum =
      F (n + 1) := by
    intro v₀ F hv₀_len
    let pFilt : ℕ → Bool := fun r =>
      isR3SurvTail (((v₀ ++ [false, false, true]).set r true).drop n)
    have hRangeEq : List.range (n + 3) = List.range n ++ [n, n + 1, n + 2] := by
      rw [show n + 3 = (n + 2) + 1 from rfl, List.range_succ,
          show n + 2 = (n + 1) + 1 from rfl, List.range_succ,
          List.range_succ]
      simp [List.append_assoc]
    have hPreNil : (List.range n).filter pFilt = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      have hr_lt : r < v₀.length := by rw [hv₀_len]; exact List.mem_range.mp hr
      have hset_len : (v₀.set r true).length = n := by rw [List.length_set, hv₀_len]
      dsimp only [pFilt]
      rw [List.set_append_left r true hr_lt, List.drop_left' hset_len]
      decide
    have hp_n : pFilt n = false := by
      dsimp only [pFilt]
      rw [List.set_append_right n true (by omega), hv₀_len, Nat.sub_self, List.drop_left' hv₀_len]
      rfl
    have hp_n1 : pFilt (n + 1) = true := by
      dsimp only [pFilt]
      have hsub : (n + 1) - v₀.length = 1 := by omega
      rw [List.set_append_right (n + 1) true (by omega), hsub, List.drop_left' hv₀_len]
      rfl
    have hp_n2 : pFilt (n + 2) = false := by
      dsimp only [pFilt]
      have hsub : (n + 2) - v₀.length = 2 := by omega
      rw [List.set_append_right (n + 2) true (by omega), hsub, List.drop_left' hv₀_len]
      rfl
    change (((List.range (n + 3)).filter pFilt).map F).sum = F (n + 1)
    rw [hRangeEq, List.filter_append, hPreNil, List.nil_append]
    simp [List.filter_cons, hp_n, hp_n1, hp_n2]

  
  constructor
  · 
    intro a ha_cont
    have ha_mem_c2 : a ∈ C₂.gens := List.contains_iff_mem.mp ha_cont
    rw [hChar.1] at ha_mem_c2
    obtain ⟨ha_mem, ha_surv⟩ := List.mem_filter.mp ha_mem_c2
    obtain ⟨ha_val, ha_ff⟩ := (hLinkGensM.2 a).mp ha_mem
    let a₀ : LinkLeeGen := (a.1, a.2.1, [])
    let z₀ : LinkLeeGen → ℚ := deltaLeeGen a₀
    have ha₀_mem : a₀ ∈ allValidLinkLeeGens L₀ := (hLinkGensL0.2 a₀).mpr ⟨ha_val, rfl⟩
    have hz₀_ch : IsLinkLeeChain L₀ (leeHomGrading M.crossings a.1) z₀ := by
      intro g hne
      unfold z₀ deltaLeeGen at hne
      split_ifs at hne with hga
      · subst hga
        exact ⟨List.contains_iff_mem.mpr ha₀_mem, rfl⟩
      · exact False.elim (hne rfl)
    have hz₀_exp := hHadamard0 (leeHomGrading M.crossings a.1) z₀ hz₀_ch
    have ha1_len : a.1.length = M.crossings.length :=
      ((hValidIff M.crossings a.1 a.2.1).mp ha_val).1
    have hHadNe : ∀ (v κ : List Bool), v ≠ a.1 → hadamardCoeff L₀ z₀ v κ = 0 := by
      intro v κ hne
      unfold hadamardCoeff innerLinkLee
      have h0 : ((allValidLinkLeeGens L₀).map (fun g => z₀ g * psiBasis L₀ v κ g)).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        rcases List.mem_map.mp hy with ⟨g, _, rfl⟩
        by_cases hga : g = a₀
        · subst hga
          have hv_ne : ¬ ((a₀.1 == v) = true) := by
            simpa [a₀, beq_iff_eq] using Ne.symm hne
          unfold psiBasis
          simp [hv_ne]
        · unfold z₀ deltaLeeGen
          simp [hga]
      rw [h0, zero_div]
    let rawKappas := ((allValidLeeGens M.crossings).map Prod.snd).dedup
    let vs : List Bool → List (List Bool) := fun κ =>
      (allBoolLists M.crossings.length).filter (fun v =>
        isValidLeeGen M.crossings (v, κ) &&
          (leeHomGrading M.crossings v == leeHomGrading M.crossings a.1))
    have hInnerKappa : ∀ κ : List Bool,
        ((vs κ).map (fun v => hadamardCoeff L₀ z₀ v κ • psiBasis L₀ v κ)).sum =
          if isValidLeeGen M.crossings (a.1, κ) then
            hadamardCoeff L₀ z₀ a.1 κ • psiBasis L₀ a.1 κ
          else 0 := by
      intro κ
      by_cases hkval : isValidLeeGen M.crossings (a.1, κ) = true
      · rw [if_pos hkval]
        have ha1_in : a.1 ∈ vs κ := by
          apply List.mem_filter.mpr
          refine ⟨((hBoolLists M.crossings.length).2 a.1).mpr ha1_len, ?_⟩
          simp [hkval]
        have hvs_nd : (vs κ).Nodup := List.Nodup.filter _ (hBoolLists M.crossings.length).1
        exact hSumEqSingle (vs κ) a.1 _ hvs_nd ha1_in (fun v _ hne => by
          rw [hHadNe v κ hne, zero_smul])
      · rw [if_neg hkval]
        apply List.sum_eq_zero
        intro y hy
        rcases List.mem_map.mp hy with ⟨v, hv_mem, rfl⟩
        have hv_ne : v ≠ a.1 := by
          rintro rfl
          have hflt := (List.mem_filter.mp hv_mem).2
          simp only [Bool.and_eq_true] at hflt
          exact hkval hflt.1
        rw [hHadNe v κ hv_ne, zero_smul]
    let κs := rawKappas.filter (fun κ => isValidLeeGen M.crossings (a.1, κ))
    let coeff : List Bool → ℚ := fun κ => hadamardCoeff L₀ z₀ a.1 κ
    have hz₀_eq : z₀ = (κs.map (fun κ => coeff κ • psiBasis L₀ a.1 κ)).sum := by
      change z₀ = (rawKappas.map (fun κ =>
        ((vs κ).map (fun v => hadamardCoeff L₀ z₀ v κ • psiBasis L₀ v κ)).sum)).sum at hz₀_exp
      rw [hz₀_exp]
      have hMapK :
          rawKappas.map (fun κ =>
            ((vs κ).map (fun v => hadamardCoeff L₀ z₀ v κ • psiBasis L₀ v κ)).sum) =
          rawKappas.map (fun κ =>
            if isValidLeeGen M.crossings (a.1, κ) then coeff κ • psiBasis L₀ a.1 κ else 0) := by
        apply List.map_congr_left
        intro κ _
        exact hInnerKappa κ
      rw [hMapK, hFilterMapSum]
    have hLiftZ0 : r3FreeLift a.2.2 z₀ = deltaLeeGen a := by
      funext ⟨vg, fpg, ffg⟩
      unfold r3FreeLift z₀ deltaLeeGen
      by_cases hff_eq : ffg = a.2.2
      · subst hff_eq
        rcases a with ⟨va, fpa, ffa⟩
        simp [a₀, Prod.ext_iff]
      · have hne_b : ¬ ((ffg == a.2.2) = true) := by simpa [beq_iff_eq] using hff_eq
        have hne_tup : (vg, fpg, ffg) ≠ a := by
          intro heq
          exact hff_eq (congrArg (fun x => x.2.2) heq)
        simp [hne_b, hne_tup]
    refine ⟨κs, coeff, ?_, ha_surv, ha_ff, ?_⟩
    · intro κ hκ
      exact (List.mem_filter.mp hκ).2
    · have hApp := congrArg (r3FreeLift a.2.2) hz₀_eq
      rw [hLiftZ0, hLinSum (hLiftLin a.2.2)] at hApp
      rw [hApp]
      apply congrArg List.sum
      apply List.map_congr_left
      intro κ _
      exact hLinSmul (hLiftLin a.2.2) _ _

  · 
    intro v κ ff hv hSurv hff
    refine ⟨?_, ?_, ?_⟩
    · let u := r3PsiLift M v κ ff
      have hLinDiff0 : IsLinearGenMap (linkLeeDiff M) := hVal0.2.1
      have hLinDiff2 : IsLinearGenMap C₂.diff := hVal2.2.1
      have hu_proj : inGenList C₂.gens u = u := by
        dsimp only [u]
        rw [hProjPsi v κ ff hff, if_pos hSurv]
      have hu_exp : u = (C₂.gens.map (fun a => u a • deltaLeeGen a)).sum := by
        conv_lhs => rw [← hu_proj]
        exact hBasisExp C₂.gens hVal2.1 u
      have hDiffSum : C₂.diff u = (C₂.gens.map (fun a => u a • C₂.diff (deltaLeeGen a))).sum := by
        conv_lhs => rw [hu_exp]
        rw [hLinSum hLinDiff2]
        apply congrArg List.sum
        apply List.map_congr_left
        intro a _
        exact hLinSmul hLinDiff2 _ _
      have hSummand : ∀ a ∈ C₂.gens,
          u a • C₂.diff (deltaLeeGen a) =
            if v.drop n == [true, false, false] then
              inGenList C₂.gens (linkLeeDiff M (u a • deltaLeeGen a)) +
                inGenList C₂.gens (linkLeeDiff M (u a • deltaLeeGen (r3Comp001 M n a)))
            else
              inGenList C₂.gens (linkLeeDiff M (u a • deltaLeeGen a)) := by
        intro a ha_mem
        have ha_cont : C₂.gens.contains a = true := List.contains_iff_mem.mpr ha_mem
        rw [(hChar.2 a ha_cont).2]
        by_cases hua : u a = 0
        · rw [hua, zero_smul]
          split_ifs <;> simp [hLinZero hLinDiff0, hLinZero (hLinInGen C₂.gens)]
        · have ha1 : a.1 = v := (hPsiSupp v κ ff hff a hua).2.1
          rw [ha1]
          cases v.drop n == [true, false, false]
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← hLinSmul (hLinInGen C₂.gens), ← hLinSmul hLinDiff0]
          · simp only [↓reduceIte]
            rw [hLinAdd (hLinInGen C₂.gens), smul_add,
              ← hLinSmul (hLinInGen C₂.gens), ← hLinSmul hLinDiff0,
              ← hLinSmul (hLinInGen C₂.gens), ← hLinSmul hLinDiff0]
      change C₂.diff u = _
      rw [hDiffSum]
      cases hTailBool : (v.drop n == [true, false, false])
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hMap0 :
            C₂.gens.map (fun a => u a • C₂.diff (deltaLeeGen a)) =
            C₂.gens.map (fun a => inGenList C₂.gens (linkLeeDiff M (u a • deltaLeeGen a))) := by
          apply List.map_congr_left
          intro a ha
          rw [hSummand a ha, hTailBool]
          rfl
        rw [hMap0, ← hLinSum (hLinInGen C₂.gens), ← hLinSum hLinDiff0, ← hu_exp]
        exact hProjUnredSum v κ ff hv hff
      · simp only [↓reduceIte]
        have hTail : v.drop n = [true, false, false] := beq_iff_eq.mp hTailBool
        obtain ⟨hb_val, _, hb_sum⟩ := hComp001 v κ ff hv hTail hff
        have hMap1 :
            C₂.gens.map (fun a => u a • C₂.diff (deltaLeeGen a)) =
            C₂.gens.map (fun a =>
              inGenList C₂.gens (linkLeeDiff M (u a • deltaLeeGen a)) +
              inGenList C₂.gens (linkLeeDiff M (u a • deltaLeeGen (r3Comp001 M n a)))) := by
          apply List.map_congr_left
          intro a ha
          rw [hSummand a ha, hTailBool]
          rfl
        rw [hMap1, List.sum_map_add,
          ← hLinSum (hLinInGen C₂.gens), ← hLinSum hLinDiff0, ← hu_exp,
          ← hLinSum (hLinInGen C₂.gens), ← hLinSum hLinDiff0,
          hProjUnredSum v κ ff hv hff]
        congr 1
        let bκ := r3Comp001 M n (v, κ, ff)
        have hSumC2 :
            (C₂.gens.map (fun a => u a • deltaLeeGen (r3Comp001 M n a))).sum =
              r3PsiLift M bκ.1 bκ.2.1 ff := by
          rw [hChar.1]
          exact hb_sum
        rw [hSumC2]
        change inGenList C₂.gens (linkLeeDiff M (r3PsiLift M bκ.1 bκ.2.1 ff)) = _
        rw [hProjUnredSum bκ.1 bκ.2.1 ff hb_val hff]
        have hv_len : v.length = n + 3 := ((hValidIff M.crossings v κ).mp hv).1.trans hLen
        have hTakeLen : (v.take n).length = n := by rw [List.length_take]; omega
        exact hFilter001 (v.take n)
          (fun r => muEdgeCoeff M.crossings bκ.1 bκ.2.1 r • r3PsiLift M (bκ.1.set r true) bκ.2.1 ff)
          hTakeLen
    · intro r hr hmu
      exact hStepValid v κ r hv (by omega) hmu
    · intro hTailBool
      have hTail : v.drop n = [true, false, false] := beq_iff_eq.mp hTailBool
      obtain ⟨hb_val, hb_ext, _⟩ := hComp001 v κ ff hv hTail hff
      refine ⟨hb_val, hb_ext, ?_⟩
      intro hmu
      exact hStepValid _ _ (n + 1) hb_val (by omega) hmu


theorem r3_psi_lift_diff_comm (n : ℕ) (L_lhs L_rhs : CheckerboardLink)
    (hLhs : IsValidCheckerboardLink L_lhs)
    (hRhs : IsValidCheckerboardLink L_rhs)
    (hLenL : L_lhs.crossings.length = n + 3)
    (hLenR : L_rhs.crossings.length = n + 3)
    (hFreeEq : L_lhs.numFree = L_rhs.numFree)
    (hCir : R3FiveTailCircleSpec n L_lhs L_rhs) :
    let CL2 := r3Red2Complex L_lhs n
    let CR2 := r3Red2Complex L_rhs n
    let extL := r3ExtPortsL n
    let extR := r3ExtPortsR n
    let ΨLR := r3PsiMap L_lhs L_rhs extL extR n
    IsLinearGenMap ΨLR →
    (∀ (v_R κ₁ κ₂ : List Bool),
      isR3SurvTail (v_R.drop n) = true →
      isValidLeeGen L_rhs.crossings (v_R, κ₁) = true →
      isValidLeeGen L_rhs.crossings (v_R, κ₂) = true →
      (∀ k < 4 * n + 6, κ₁.getD (extR.getD k 0) false = κ₂.getD (extR.getD k 0) false) →
      κ₁ = κ₂) →
    (∀ (v_L κ_L ff : List Bool),
      isValidLeeGen L_lhs.crossings (v_L, κ_L) = true →
      isR3SurvTail (v_L.drop n) = true →
      ff.length = L_lhs.numFree →
      let g_R := r3MapGen L_rhs.crossings extL extR n (v_L, κ_L, ff)
      isValidLeeGen L_rhs.crossings (g_R.1, g_R.2.1) = true ∧
      (∀ k < 4 * n + 6, g_R.2.1.getD (extR.getD k 0) false = κ_L.getD (extL.getD k 0) false) ∧
      ΨLR (r3PsiLift L_lhs v_L κ_L ff) = r3PsiLift L_rhs g_R.1 g_R.2.1 ff) →
    (∀ (M : CheckerboardLink) (extM : List ℕ),
      (M = L_lhs ∧ extM = extL) ∨ (M = L_rhs ∧ extM = extR) →
      ∀ (v κ ff : List Bool),
        isValidLeeGen M.crossings (v, κ) = true →
        isR3SurvTail (v.drop n) = true →
        ff.length = M.numFree →
        (r3Red2Complex M n).diff (r3PsiLift M v κ ff) =
          (((List.range (n + 3)).filter (fun r => isR3SurvTail ((v.set r true).drop n))).map (fun r =>
            muEdgeCoeff M.crossings v κ r • r3PsiLift M (v.set r true) κ ff)).sum +
          (if v.drop n == [true, false, false] then
            let bκ := r3Comp001 M n (v, κ, ff)
            muEdgeCoeff M.crossings bκ.1 bκ.2.1 (n + 1) • r3PsiLift M (bκ.1.set (n + 1) true) bκ.2.1 ff
           else 0) ∧
        (∀ r < n + 3, muEdgeCoeff M.crossings v κ r ≠ 0 →
          isValidLeeGen M.crossings (v.set r true, κ) = true) ∧
        (v.drop n == [true, false, false] →
          let bκ := r3Comp001 M n (v, κ, ff)
          isValidLeeGen M.crossings (bκ.1, bκ.2.1) = true ∧
          (∀ k < 4 * n + 6, bκ.2.1.getD (extM.getD k 0) false = κ.getD (extM.getD k 0) false) ∧
          (muEdgeCoeff M.crossings bκ.1 bκ.2.1 (n + 1) ≠ 0 →
            isValidLeeGen M.crossings (bκ.1.set (n + 1) true, bκ.2.1) = true))) →
    ∀ (v_L κ_L ff : List Bool),
      isValidLeeGen L_lhs.crossings (v_L, κ_L) = true →
      isR3SurvTail (v_L.drop n) = true →
      ff.length = L_lhs.numFree →
      CR2.diff (ΨLR (r3PsiLift L_lhs v_L κ_L ff)) =
        ΨLR (CL2.diff (r3PsiLift L_lhs v_L κ_L ff)) :=
by
  intro CL2 CR2 extL extR ΨLR hLinLR hExtUniqR hPsiLiftLR hDiff v_L κ_L ff hvL htL_surv hff
  let D_L := L_lhs.crossings
  let D_R := L_rhs.crossings
  have hMapZero : ΨLR 0 = 0 := by
    have h0 : (0 : ℚ) • (0 : LinkLeeGen → ℚ) + (0 : ℚ) • (0 : LinkLeeGen → ℚ) = 0 := by simp
    rw [← h0, hLinLR 0 0 0 0]
    simp
  have hMapAdd : ∀ u w : LinkLeeGen → ℚ, ΨLR (u + w) = ΨLR u + ΨLR w := by
    intro u w
    have h1 : (1 : ℚ) • u + (1 : ℚ) • w = u + w := by simp
    rw [← h1, hLinLR u w 1 1]
    simp
  have hMapSmul : ∀ (c : ℚ) (u : LinkLeeGen → ℚ), ΨLR (c • u) = c • ΨLR u := by
    intro c u
    have hs : c • u + (0 : ℚ) • (0 : LinkLeeGen → ℚ) = c • u := by simp
    rw [← hs, hLinLR u 0 c 0]
    simp
  have hMapSum : ∀ {α : Type} (xs : List α) (f : α → (LinkLeeGen → ℚ)),
      ΨLR (xs.map f).sum = (xs.map (fun x => ΨLR (f x))).sum := by
    intro α xs f
    induction xs with
    | nil => simp [hMapZero]
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, hMapAdd, ih]
  have hComb : ∀ M : CheckerboardLink, IsValidCheckerboardLink M →
      M.crossings.length = n + 3 →
      let D := M.crossings
      (∀ (v : List Bool) (p q : ℕ), p < 4 * (n + 3) → q < 4 * (n + 3) →
        sameCircleFlat D v p q = sameCircleFlat D v q p) ∧
      (∀ (v : List Bool) (p q r : ℕ), p < 4 * (n + 3) → q < 4 * (n + 3) → r < 4 * (n + 3) →
        sameCircleFlat D v p q = true → sameCircleFlat D v q r = true →
        sameCircleFlat D v p r = true) ∧
      (∀ (v f : List Bool), isValidLeeGen D (v, f) = true →
        ∀ p q : ℕ, p < 4 * (n + 3) → q < 4 * (n + 3) →
          sameCircleFlat D v p q = true → f.getD p false = f.getD q false) := by
    intro M hM hLenM
    let D := M.crossings
    let m := D.length
    have hm_eq : m = n + 3 := hLenM
    have h_getD_lt : ∀ {α : Type} (xs : List α) (d : α) (i : ℕ) (hi : i < xs.length),
        xs.getD i d = xs[i]'hi := by
      intro α xs d i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl
    have hc1 : (diagramAllArcsFlat D).length = 4 * m := by
      have hgen : ∀ D' : PlanarDiagram, (diagramAllArcsFlat D').length = 4 * D'.length := by
        intro D'
        induction D' with
        | nil => rfl
        | cons c tl ih =>
            have hcons : diagramAllArcsFlat (c :: tl) =
                [c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat tl := rfl
            rw [hcons, List.length_append, ih]
            simp only [List.length_cons, List.length_nil]
            omega
      exact hgen D
    have hRes : ∀ (v : List Bool) (p : ℕ),
        sigmaResFlat v (sigmaResFlat v p) = p ∧ (p < 4 * m ↔ sigmaResFlat v p < 4 * m) := by
      intro v p
      let r := p / 4
      let j := p % 4
      have hr_eq : p / 4 = r := rfl
      have hj_eq : p % 4 = j := rfl
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      cases hb : v.getD r false
      · rcases hj_cases with hj | hj | hj | hj
        · have hs1 : sigmaResFlat v p = 4 * r + 1 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
          have hd : (4 * r + 1) / 4 = r := by omega
          have hm1 : (4 * r + 1) % 4 = 1 := by omega
          have hs2 : sigmaResFlat v (4 * r + 1) = 4 * r + 0 := by
            unfold sigmaResFlat; dsimp only; rw [hd, hm1, hb]; rfl
          rw [hs1, hs2]; omega
        · have hs1 : sigmaResFlat v p = 4 * r + 0 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
          have hd : (4 * r + 0) / 4 = r := by omega
          have hm1 : (4 * r + 0) % 4 = 0 := by omega
          have hs2 : sigmaResFlat v (4 * r + 0) = 4 * r + 1 := by
            unfold sigmaResFlat; dsimp only; rw [hd, hm1, hb]; rfl
          rw [hs1, hs2]; omega
        · have hs1 : sigmaResFlat v p = 4 * r + 3 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
          have hd : (4 * r + 3) / 4 = r := by omega
          have hm1 : (4 * r + 3) % 4 = 3 := by omega
          have hs2 : sigmaResFlat v (4 * r + 3) = 4 * r + 2 := by
            unfold sigmaResFlat; dsimp only; rw [hd, hm1, hb]; rfl
          rw [hs1, hs2]; omega
        · have hs1 : sigmaResFlat v p = 4 * r + 2 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
          have hd : (4 * r + 2) / 4 = r := by omega
          have hm1 : (4 * r + 2) % 4 = 2 := by omega
          have hs2 : sigmaResFlat v (4 * r + 2) = 4 * r + 3 := by
            unfold sigmaResFlat; dsimp only; rw [hd, hm1, hb]; rfl
          rw [hs1, hs2]; omega
      · rcases hj_cases with hj | hj | hj | hj
        · have hs1 : sigmaResFlat v p = 4 * r + 3 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
          have hd : (4 * r + 3) / 4 = r := by omega
          have hm1 : (4 * r + 3) % 4 = 3 := by omega
          have hs2 : sigmaResFlat v (4 * r + 3) = 4 * r + 0 := by
            unfold sigmaResFlat; dsimp only; rw [hd, hm1, hb]; rfl
          rw [hs1, hs2]; omega
        · have hs1 : sigmaResFlat v p = 4 * r + 2 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
          have hd : (4 * r + 2) / 4 = r := by omega
          have hm1 : (4 * r + 2) % 4 = 2 := by omega
          have hs2 : sigmaResFlat v (4 * r + 2) = 4 * r + 1 := by
            unfold sigmaResFlat; dsimp only; rw [hd, hm1, hb]; rfl
          rw [hs1, hs2]; omega
        · have hs1 : sigmaResFlat v p = 4 * r + 1 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
          have hd : (4 * r + 1) / 4 = r := by omega
          have hm1 : (4 * r + 1) % 4 = 1 := by omega
          have hs2 : sigmaResFlat v (4 * r + 1) = 4 * r + 2 := by
            unfold sigmaResFlat; dsimp only; rw [hd, hm1, hb]; rfl
          rw [hs1, hs2]; omega
        · have hs1 : sigmaResFlat v p = 4 * r + 0 := by
            unfold sigmaResFlat; dsimp only; rw [hr_eq, hj_eq, hb, hj]; rfl
          have hd : (4 * r + 0) / 4 = r := by omega
          have hm1 : (4 * r + 0) % 4 = 0 := by omega
          have hs2 : sigmaResFlat v (4 * r + 0) = 4 * r + 3 := by
            unfold sigmaResFlat; dsimp only; rw [hd, hm1, hb]; rfl
          rw [hs1, hs2]; omega
    have hwf : IsWellFormedDiagram D := by
      rcases hM.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
      · exfalso; change m = 0 at h0; omega
      · exact hwf
    have h_ins_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
      intro x ys
      induction ys with
      | nil => exact List.Perm.refl [x]
      | cons y tl ih =>
          unfold insertSortedNat
          split_ifs
          · exact List.Perm.refl _
          · exact (ih.cons y).trans (List.Perm.swap x y tl)
    have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
      intro xs
      induction xs with
      | nil => exact List.Perm.refl []
      | cons x tl ih =>
          unfold sortNatList
          exact (h_ins_perm x (sortNatList tl)).trans (ih.cons x)
    have h_model_count : ∀ (k a : ℕ),
        List.count a ((List.range k).flatMap (fun i => [i + 1, i + 1])) =
          if 1 ≤ a ∧ a ≤ k then 2 else 0 := by
      intro k a
      induction k with
      | zero => simp; omega
      | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.count_append, ih]
          have htail : List.flatMap (fun i => [i + 1, i + 1]) [k] = [k + 1, k + 1] := rfl
          rw [htail, List.count_cons, List.count_cons, List.count_nil]
          by_cases ha : a = k + 1
          · subst ha
            have h2 : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 := by omega
            simp [h2]
          · have hcond : (1 ≤ a ∧ a ≤ k + 1) ↔ (1 ≤ a ∧ a ≤ k) := by omega
            simp [beq_iff_eq, Ne.symm ha, hcond]
    have h_arcs_count : ∀ a : ℕ,
        List.count a (diagramAllArcsFlat D) = if 1 ≤ a ∧ a ≤ 2 * m then 2 else 0 := by
      intro a
      have h_sort_eq : sortNatList (diagramAllArcsFlat D) =
          (List.range (2 * m)).flatMap (fun i => [i + 1, i + 1]) := by
        unfold IsWellFormedDiagram isWellFormedDiagramBool at hwf
        rw [Bool.and_eq_true, beq_iff_eq] at hwf
        exact hwf.2
      rw [← (h_sort_perm (diagramAllArcsFlat D)).count_eq a, h_sort_eq, h_model_count]
    have h_mate : ∀ p < 4 * m,
        sigmaArcFlat D p < 4 * m ∧
        ∀ q < 4 * m,
          (q = sigmaArcFlat D p ↔
            q ≠ p ∧ (diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0) := by
      intro p hp
      let arcs := diagramAllArcsFlat D
      let lbl := arcs.getD p 0
      have hlbl_mem : lbl ∈ arcs := by
        have hp_len : p < arcs.length := by rw [hc1]; exact hp
        dsimp only [lbl]
        rw [h_getD_lt arcs 0 p hp_len]
        exact List.getElem_mem hp_len
      have hlbl_cnt : List.count lbl arcs = 2 := by
        have hpos : 0 < List.count lbl arcs := List.count_pos_iff.mpr hlbl_mem
        have hc := h_arcs_count lbl
        change List.count lbl arcs = _ at hc
        split_ifs at hc
        · exact hc
        · omega
      let qs := (List.range (4 * m)).filter (fun q => arcs.getD q 0 == lbl)
      have hqs_nodup : qs.Nodup := List.Nodup.filter _ List.nodup_range
      have hqs_len : qs.length = 2 := by
        have harcs_map : arcs = (List.range (4 * m)).map (fun q => arcs.getD q 0) := by
          apply List.ext_getElem
          · simp [arcs, hc1]
          · intro i hi1 _
            simp only [List.getElem_map, List.getElem_range]
            exact (h_getD_lt arcs 0 i hi1).symm
        have hcnt_map : ∀ (xs : List ℕ) (g : ℕ → ℕ),
            List.count lbl (xs.map g) = (xs.filter (fun q => g q == lbl)).length := by
          intro xs g
          induction xs with
          | nil => rfl
          | cons x tl ih =>
              rw [List.map_cons, List.count_cons, List.filter_cons, ih]
              cases (g x == lbl) <;> simp
        have hcnt_eq : List.count lbl arcs = qs.length := by
          conv_lhs => rw [harcs_map]
          exact hcnt_map (List.range (4 * m)) (fun q => arcs.getD q 0)
        omega
      have hqs_mem : ∀ q : ℕ, q ∈ qs ↔ q < 4 * m ∧ arcs.getD q 0 = lbl := by
        intro q; simp [qs, beq_iff_eq]
      rcases hqs_eq : qs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · simp [hqs_eq] at hqs_len
      · simp [hqs_eq] at hqs_len
      · rw [hqs_eq] at hqs_nodup hqs_mem
        have hab : a ≠ b := by
          rw [List.nodup_cons] at hqs_nodup
          intro heq; exact hqs_nodup.1 (by simp [heq])
        have hp_ab : p = a ∨ p = b := by
          have hp_mem : p ∈ [a, b] := (hqs_mem p).mpr ⟨hp, rfl⟩
          simpa using hp_mem
        let q₀ : ℕ := if p = a then b else a
        have hq₀_props : q₀ < 4 * m ∧ q₀ ≠ p ∧ arcs.getD q₀ 0 = lbl ∧
            ∀ q < 4 * m, (q ≠ p ∧ arcs.getD q 0 = lbl) ↔ q = q₀ := by
          rcases hp_ab with rfl | rfl
          · have hq₀_def : q₀ = b := by simp [q₀]
            rw [hq₀_def]
            have hb_p := (hqs_mem b).mp (by simp)
            refine ⟨hb_p.1, hab.symm, hb_p.2, fun q hq => ⟨?_, fun h => h ▸ ⟨hab.symm, hb_p.2⟩⟩⟩
            rintro ⟨hq_ne, hq_lbl⟩
            have hq_in : q ∈ [p, b] := (hqs_mem q).mpr ⟨hq, hq_lbl⟩
            rcases (by simpa using hq_in : q = p ∨ q = b) with rfl | rfl
            · exact False.elim (hq_ne rfl)
            · rfl
          · have hq₀_def : q₀ = a := by simp [q₀, hab.symm]
            rw [hq₀_def]
            have ha_p := (hqs_mem a).mp (by simp)
            refine ⟨ha_p.1, hab, ha_p.2, fun q hq => ⟨?_, fun h => h ▸ ⟨hab, ha_p.2⟩⟩⟩
            rintro ⟨hq_ne, hq_lbl⟩
            have hq_in : q ∈ [a, p] := (hqs_mem q).mpr ⟨hq, hq_lbl⟩
            rcases (by simpa using hq_in : q = a ∨ q = p) with rfl | rfl
            · rfl
            · exact False.elim (hq_ne rfl)
        rcases hopt : (List.range (4 * D.length)).find?
            (fun q => (q != p) && (arcs.getD q 0 == lbl)) with _ | z
        · exfalso
          apply List.find?_eq_none.mp hopt q₀ (List.mem_range.mpr hq₀_props.1)
          rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
          exact ⟨hq₀_props.2.1, hq₀_props.2.2.1⟩
        · have hz_lt : z < 4 * m := List.mem_range.mp (List.mem_of_find?_eq_some hopt)
          have hz_pred := List.find?_some hopt
          rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hz_pred
          have hz_eq : z = q₀ := (hq₀_props.2.2.2 z hz_lt).mp hz_pred
          have hsig_eq : sigmaArcFlat D p = q₀ := by
            unfold sigmaArcFlat; dsimp only
            change (match (List.range (4 * D.length)).find?
              (fun q => (q != p) && (arcs.getD q 0 == lbl)) with
              | some q => q | none => p) = q₀
            rw [hopt, hz_eq]
          rw [hsig_eq]
          exact ⟨hq₀_props.1, fun q hq => (hq₀_props.2.2.2 q hq).symm⟩
      · simp [hqs_eq] at hqs_len
    have hArcInv : ∀ p < 4 * m, sigmaArcFlat D p < 4 * m ∧ sigmaArcFlat D (sigmaArcFlat D p) = p := by
      intro p hp
      let q₀ := sigmaArcFlat D p
      have hq₀ : q₀ < 4 * m := (h_mate p hp).1
      have hpq₀ := ((h_mate p hp).2 q₀ hq₀).mp rfl
      exact ⟨hq₀, (((h_mate q₀ hq₀).2 p hp).mpr ⟨hpq₀.1.symm, hpq₀.2.symm⟩).symm⟩
    have h_dedup_mem : ∀ (xs : List ℕ) (y : ℕ), y ∈ dedupNat xs ↔ y ∈ xs := by
      intro xs y
      induction xs with
      | nil => simp [dedupNat]
      | cons x tl ih =>
          unfold dedupNat; dsimp only
          split_ifs with hc
          · have hx : x ∈ dedupNat tl := List.contains_iff_mem.mp hc
            rw [List.mem_cons]
            exact ⟨fun hy => Or.inr (ih.mp hy), fun h => h.elim (fun he => he ▸ hx) ih.mpr⟩
          · simp only [List.mem_cons, ih]
    let stepLt : List Bool → ℕ → ℕ → Prop := fun v x y =>
      x < 4 * m ∧ (y = sigmaArcFlat D x ∨ y = sigmaResFlat v x)
    let F_step : List Bool → Finset ℕ → Finset ℕ := fun v A =>
      A ∪ A.image (sigmaArcFlat D) ∪ A.image (sigmaResFlat v)
    have h_iter_finset : ∀ (v : List Bool) (p k : ℕ),
        (((leeStepPortFlat D v)^[k]) [p]).toFinset = ((F_step v)^[k]) {p} := by
      intro v p k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
          ext y
          simp only [leeStepPortFlat, List.mem_toFinset, h_dedup_mem, List.mem_append,
            List.mem_map, F_step, Finset.mem_union, Finset.mem_image]
    have hc8 : ∀ (v : List Bool) (p : ℕ), p < 4 * m → ∀ q : ℕ,
        sameCircleFlat D v p q = true ↔
          q < 4 * m ∧ Relation.ReflTransGen (stepLt v) p q := by
      intro v p hp q
      let A : ℕ → Finset ℕ := fun k => ((F_step v)^[k]) {p}
      have hA_succ : ∀ k : ℕ, A (k + 1) = F_step v (A k) :=
        fun k => Function.iterate_succ_apply' (F_step v) k {p}
      have h_sound : ∀ (k y : ℕ), y ∈ A k →
          y < 4 * m ∧ Relation.ReflTransGen (stepLt v) p y := by
        intro k
        induction k with
        | zero =>
            intro y hy
            rcases Finset.mem_singleton.mp hy with rfl
            exact ⟨hp, .refl⟩
        | succ k ih =>
            intro y hy
            rw [hA_succ k] at hy
            simp only [F_step, Finset.mem_union, Finset.mem_image] at hy
            rcases hy with (hy | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
            · exact ih y hy
            · obtain ⟨hx_lt, hx_rt⟩ := ih x hx
              exact ⟨(hArcInv x hx_lt).1, hx_rt.tail ⟨hx_lt, Or.inl rfl⟩⟩
            · obtain ⟨hx_lt, hx_rt⟩ := ih x hx
              exact ⟨(hRes v x).2.mp hx_lt, hx_rt.tail ⟨hx_lt, Or.inr rfl⟩⟩
      have h_sub : ∀ k : ℕ, A k ⊆ A (k + 1) := by
        intro k x hx; rw [hA_succ k]; simp [F_step, hx]
      have hp_in : ∀ k : ℕ, p ∈ A k := by
        intro k
        induction k with
        | zero => exact Finset.mem_singleton_self p
        | succ k ih => exact h_sub k ih
      have h_fix_shift : ∀ (j d : ℕ), A (j + 1) = A j → A (j + d) = A j := by
        intro j d hfix
        induction d with
        | zero => rfl
        | succ d ih =>
            have hstep : j + (d + 1) = (j + d) + 1 := by omega
            rw [hstep, hA_succ (j + d), ih, ← hA_succ j, hfix]
      have h_stab : F_step v (A (4 * m)) = A (4 * m) := by
        rw [← hA_succ (4 * m)]
        by_contra h_ne
        have h_all_ne : ∀ j ≤ 4 * m, A (j + 1) ≠ A j := by
          intro j hj h_eq
          have h4m_eq : A (4 * m) = A j := by
            have h := h_fix_shift j (4 * m - j) h_eq
            rwa [show j + (4 * m - j) = 4 * m by omega] at h
          apply h_ne
          rw [hA_succ (4 * m), h4m_eq, ← hA_succ j, h_eq]
        have h_card_lb : ∀ k ≤ 4 * m, k + 1 ≤ (A k).card := by
          intro k
          induction k with
          | zero => intro _; change 1 ≤ ({p} : Finset ℕ).card; simp
          | succ k ih =>
              intro hk1
              have hlt := Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨h_sub k, (h_all_ne k (by omega)).symm⟩)
              have hprev := ih (by omega)
              omega
        have h_lb := h_card_lb (4 * m) (le_refl _)
        have h_ub : (A (4 * m)).card ≤ 4 * m := by
          have h := Finset.card_le_card (show A (4 * m) ⊆ Finset.range (4 * m) from
            fun y hy => Finset.mem_range.mpr (h_sound (4 * m) y hy).1)
          rwa [Finset.card_range] at h
        omega
      have h_complete : ∀ z : ℕ,
          Relation.ReflTransGen (stepLt v) p z → z ∈ A (4 * m) := by
        intro z hrt
        induction hrt with
        | refl => exact hp_in (4 * m)
        | tail _ hstep ih =>
            rw [← h_stab]
            simp only [F_step, Finset.mem_union, Finset.mem_image]
            rcases hstep.2 with rfl | rfl
            · exact Or.inl (Or.inr ⟨_, ih, rfl⟩)
            · exact Or.inr ⟨_, ih, rfl⟩
      have h_mem_iff : q ∈ A (4 * m) ↔ sameCircleFlat D v p q = true := by
        unfold sameCircleFlat circleOfFlat
        rw [List.contains_iff_mem, ← List.mem_toFinset]
        change q ∈ ((F_step v)^[4 * m]) {p} ↔ q ∈ (((leeStepPortFlat D v)^[4 * m]) [p]).toFinset
        rw [h_iter_finset v p (4 * m)]
      rw [← h_mem_iff]
      exact ⟨h_sound (4 * m) q, fun ⟨_, hrt⟩ => h_complete q hrt⟩
    have h_rt_symm : ∀ (v : List Bool) (a b : ℕ),
        Relation.ReflTransGen (stepLt v) a b → Relation.ReflTransGen (stepLt v) b a := by
      intro v a b hrt
      induction hrt with
      | refl => exact .refl
      | tail _ hstep ih =>
          rcases hstep with ⟨hx_lt, rfl | rfl⟩
          · exact Relation.ReflTransGen.head
              ⟨(hArcInv _ hx_lt).1, Or.inl (hArcInv _ hx_lt).2.symm⟩ ih
          · exact Relation.ReflTransGen.head
              ⟨(hRes v _).2.mp hx_lt, Or.inr (hRes v _).1.symm⟩ ih
    refine ⟨?_, ?_, ?_⟩
    · intro v p q hp hq
      have hp' : p < 4 * m := by omega
      have hq' : q < 4 * m := by omega
      apply Bool.eq_iff_iff.mpr
      rw [hc8 v p hp' q, hc8 v q hq' p]
      exact ⟨fun ⟨_, h⟩ => ⟨hp', h_rt_symm v p q h⟩, fun ⟨_, h⟩ => ⟨hq', h_rt_symm v q p h⟩⟩
    · intro v p q r hp hq _ hpq hqr
      have hp' : p < 4 * m := by omega
      have hq' : q < 4 * m := by omega
      rw [hc8 v p hp' q] at hpq
      rw [hc8 v q hq' r] at hqr
      rw [hc8 v p hp' r]
      exact ⟨hqr.1, hpq.2.trans hqr.2⟩
    · intro v f hval p q hp _ hpq
      have hp' : p < 4 * m := by omega
      unfold isValidLeeGen at hval
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hval
      have hrt := ((hc8 v p hp' q).mp hpq).2
      have h_ind : ∀ z : ℕ, Relation.ReflTransGen (stepLt v) p z →
          f.getD p false = f.getD z false := by
        intro z hz
        induction hz with
        | refl => rfl
        | tail _ hstep ih =>
            rcases hstep with ⟨hx_lt, rfl | rfl⟩
            · exact ih.trans (hval.2 _ hx_lt).1.symm
            · exact ih.trans (hval.2 _ hx_lt).2.symm
      exact h_ind q hrt
  obtain ⟨hSymL, hTransL, hColConstL⟩ := hComb L_lhs hLhs hLenL
  obtain ⟨hSymR, hTransR, hColConstR⟩ := hComb L_rhs hRhs hLenR
  have hSameCongrL : ∀ (v : List Bool) {p p' q q' : ℕ},
      p < 4 * (n + 3) → p' < 4 * (n + 3) → q < 4 * (n + 3) → q' < 4 * (n + 3) →
      sameCircleFlat D_L v p p' = true → sameCircleFlat D_L v q q' = true →
      sameCircleFlat D_L v p q = sameCircleFlat D_L v p' q' := by
    intro v p p' q q' hp hp' hq hq' hpp' hqq'
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hpq
      have hp'p : sameCircleFlat D_L v p' p = true := by rw [hSymL v p' p hp' hp]; exact hpp'
      exact hTransL v p' q q' hp' hq hq' (hTransL v p' p q hp' hp hq hp'p hpq) hqq'
    · intro hp'q'
      have hq'q : sameCircleFlat D_L v q' q = true := by rw [hSymL v q' q hq' hq]; exact hqq'
      exact hTransL v p q' q hp hq' hq (hTransL v p p' q' hp hp' hq' hpp' hp'q') hq'q
  have hSameCongrR : ∀ (v : List Bool) {p p' q q' : ℕ},
      p < 4 * (n + 3) → p' < 4 * (n + 3) → q < 4 * (n + 3) → q' < 4 * (n + 3) →
      sameCircleFlat D_R v p p' = true → sameCircleFlat D_R v q q' = true →
      sameCircleFlat D_R v p q = sameCircleFlat D_R v p' q' := by
    intro v p p' q q' hp hp' hq hq' hpp' hqq'
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hpq
      have hp'p : sameCircleFlat D_R v p' p = true := by rw [hSymR v p' p hp' hp]; exact hpp'
      exact hTransR v p' q q' hp' hq hq' (hTransR v p' p q hp' hp hq hp'p hpq) hqq'
    · intro hp'q'
      have hq'q : sameCircleFlat D_R v q' q = true := by rw [hSymR v q' q hq' hq]; exact hqq'
      exact hTransR v p q' q hp hq' hq (hTransR v p p' q' hp hp' hq' hpp' hp'q') hq'q
  rcases hCir with ⟨⟨_, _, hExtBdL, hLocCompL⟩, ⟨_, _, hExtBdR, hLocCompR⟩,
    hExtBase, _, hTailProps, hSurvCir, hPairs⟩
  have hvL_len : v_L.length = n + 3 := by
    have h := hvL
    unfold isValidLeeGen at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.trans hLenL
  let v₀ := v_L.take n
  let t_L := v_L.drop n
  have hv₀ : v₀.length = n := by
    dsimp only [v₀]
    rw [List.length_take, hvL_len]
    omega
  have hvL_eq : v_L = v₀ ++ t_L := (List.take_append_drop n v_L).symm
  let g_R := r3MapGen D_R extL extR n (v_L, κ_L, ff)
  let v_R := g_R.1
  let κ_R := g_R.2.1
  let t_R := r3TailSwap t_L
  have hvR_eq : v_R = v₀ ++ t_R := rfl
  have htR_surv : isR3SurvTail t_R = true := (hTailProps t_L htL_surv).2.2.1
  have hvR_drop : v_R.drop n = t_R := by
    rw [hvR_eq]
    exact List.drop_left' hv₀
  have hvR_take : v_R.take n = v₀ := by
    rw [hvR_eq]
    exact List.take_left' hv₀
  obtain ⟨hvR₀_raw, hExtCol, hLiftEq₀⟩ := hPsiLiftLR v_L κ_L ff hvL htL_surv hff
  have hvR : isValidLeeGen D_R (v_R, κ_R) = true := hvR₀_raw
  have hffR : ff.length = L_rhs.numFree := hFreeEq ▸ hff
  obtain ⟨hDiffEqL, hFlipValL, hCompL⟩ :=
    hDiff L_lhs extL (Or.inl ⟨rfl, rfl⟩) v_L κ_L ff hvL htL_surv hff
  obtain ⟨hDiffEqR, hFlipValR, hCompR⟩ :=
    hDiff L_rhs extR (Or.inr ⟨rfl, rfl⟩) v_R κ_R ff hvR (hvR_drop.symm ▸ htR_surv) hffR
  have hGetD_right : ∀ (t : List Bool) (d : ℕ),
      (v₀ ++ t).getD (n + d) false = t.getD d false := by
    intro t d
    rw [List.getD_append_right v₀ t false (n + d) (by omega), hv₀, Nat.add_sub_cancel_left]
  have hSet_right : ∀ (t : List Bool) (d : ℕ),
      (v₀ ++ t).set (n + d) true = v₀ ++ t.set d true := by
    intro t d
    rw [List.set_append_right (n + d) true (by omega), hv₀, Nat.add_sub_cancel_left]
  have hDrop_set_right : ∀ (t : List Bool) (d : ℕ),
      ((v₀ ++ t).set (n + d) true).drop n = t.set d true := by
    intro t d
    rw [hSet_right t d, List.drop_left' hv₀]
  have hTake_right : ∀ (t : List Bool) (d : ℕ),
      (v₀ ++ t).take (n + d) = v₀ ++ t.take d := by
    intro t d
    rw [List.take_append, List.take_of_length_le (by omega), hv₀, Nat.add_sub_cancel_left]
  have hBaseEq :
      (((List.range n).filter (fun r => isR3SurvTail ((v_R.set r true).drop n))).map (fun r =>
        muEdgeCoeff D_R v_R κ_R r • r3PsiLift L_rhs (v_R.set r true) κ_R ff)).sum =
      (((List.range n).filter (fun r => isR3SurvTail ((v_L.set r true).drop n))).map (fun r =>
        ΨLR (muEdgeCoeff D_L v_L κ_L r • r3PsiLift L_lhs (v_L.set r true) κ_L ff))).sum := by
    have hFiltR :
        (List.range n).filter (fun r => isR3SurvTail ((v_R.set r true).drop n)) = List.range n := by
      apply List.filter_eq_self.mpr
      intro r hr
      have hr' : r < n := List.mem_range.mp hr
      rw [hvR_eq, List.set_append_left r true (hv₀ ▸ hr'),
        List.drop_left' (by rw [List.length_set, hv₀])]
      exact htR_surv
    have hFiltL :
        (List.range n).filter (fun r => isR3SurvTail ((v_L.set r true).drop n)) = List.range n := by
      apply List.filter_eq_self.mpr
      intro r hr
      have hr' : r < n := List.mem_range.mp hr
      rw [hvL_eq, List.set_append_left r true (hv₀ ▸ hr'),
        List.drop_left' (by rw [List.length_set, hv₀])]
      exact htL_surv
    rw [hFiltR, hFiltL]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r hr
    have hr' : r < n := List.mem_range.mp hr
    have hrL : r < D_L.length := by rw [show D_L.length = n + 3 from hLenL]; omega
    have hrR : r < D_R.length := by rw [show D_R.length = n + 3 from hLenR]; omega
    have hBit : v_L.getD r false = v_R.getD r false := by
      rw [hvL_eq, hvR_eq, List.getD_append v₀ t_L false r (hv₀ ▸ hr'),
        List.getD_append v₀ t_R false r (hv₀ ▸ hr')]
    have hKos : koszulSignInt v_L r = koszulSignInt v_R r := by
      unfold koszulSignInt
      rw [hvL_eq, hvR_eq, List.take_append_of_le_length (by omega),
        List.take_append_of_le_length (by omega)]
    have hext0L : extL.getD (4 * r) 0 = 4 * r := (hExtBase (4 * r) (by omega)).1
    have hext0R : extR.getD (4 * r) 0 = 4 * r := (hExtBase (4 * r) (by omega)).2
    have hext2L : extL.getD (4 * r + 2) 0 = 4 * r + 2 := (hExtBase (4 * r + 2) (by omega)).1
    have hext2R : extR.getD (4 * r + 2) 0 = 4 * r + 2 := (hExtBase (4 * r + 2) (by omega)).2
    have hCol0 : κ_L.getD (4 * r) false = κ_R.getD (4 * r) false := by
      have h := (hExtCol (4 * r) (by omega)).symm
      rwa [hext0L, hext0R] at h
    have hCol2 : κ_L.getD (4 * r + 2) false = κ_R.getD (4 * r + 2) false := by
      have h := (hExtCol (4 * r + 2) (by omega)).symm
      rwa [hext2L, hext2R] at h
    have hSc : sameCircleFlat D_L v_L (4 * r) (4 * r + 2) =
        sameCircleFlat D_R v_R (4 * r) (4 * r + 2) := by
      have h := (hSurvCir v₀ hv₀ t_L htL_surv).2.2 (4 * r) (by omega) (4 * r + 2) (by omega)
      rwa [hext0L, hext0R, hext2L, hext2R, ← hvL_eq] at h
    have hMu : muEdgeCoeff D_L v_L κ_L r = muEdgeCoeff D_R v_R κ_R r := by
      unfold muEdgeCoeff
      simp only [hrL, hrR, ↓reduceIte, hBit, hCol0, hCol2, hKos, hSc]
    rw [hMapSmul, hMu]
    by_cases hc : muEdgeCoeff D_R v_R κ_R r = 0
    · rw [hc, zero_smul, zero_smul]
    · have hcL : muEdgeCoeff D_L v_L κ_L r ≠ 0 := hMu.symm ▸ hc
      have hvL' : isValidLeeGen D_L (v_L.set r true, κ_L) = true := hFlipValL r (by omega) hcL
      have hvR' : isValidLeeGen D_R (v_R.set r true, κ_R) = true := hFlipValR r (by omega) hc
      have hvL'_set : v_L.set r true = v₀.set r true ++ t_L := by
        rw [hvL_eq, List.set_append_left r true (hv₀ ▸ hr')]
      have hvR'_set : v_R.set r true = v₀.set r true ++ t_R := by
        rw [hvR_eq, List.set_append_left r true (hv₀ ▸ hr')]
      have hv0_set_len : (v₀.set r true).length = n := by rw [List.length_set, hv₀]
      have hvL'_drop : (v_L.set r true).drop n = t_L := by
        rw [hvL'_set, List.drop_left' hv0_set_len]
      have hvL'_take : (v_L.set r true).take n = v₀.set r true := by
        rw [hvL'_set, List.take_left' hv0_set_len]
      have hvR'_drop : (v_R.set r true).drop n = t_R := by
        rw [hvR'_set, List.drop_left' hv0_set_len]
      obtain ⟨hg'R_val, hg'R_ext, hg'R_lift⟩ :=
        hPsiLiftLR (v_L.set r true) κ_L ff hvL' (hvL'_drop.symm ▸ htL_surv) hff
      let g'_R := r3MapGen D_R extL extR n (v_L.set r true, κ_L, ff)
      have hg'R_fst : g'_R.1 = v_R.set r true := by
        change (v_L.set r true).take n ++ r3TailSwap ((v_L.set r true).drop n) = v_R.set r true
        rw [hvL'_take, hvL'_drop, ← hvR'_set]
      have hκ_eq : g'_R.2.1 = κ_R :=
        hExtUniqR (v_R.set r true) g'_R.2.1 κ_R (hvR'_drop.symm ▸ htR_surv)
          (hg'R_fst ▸ hg'R_val) hvR'
          (fun k hk => (hg'R_ext k hk).trans (hExtCol k hk).symm)
      rw [hg'R_lift, hg'R_fst, hκ_eq]
  have hMuTrue : ∀ (D : PlanarDiagram) (t κ : List Bool) (d : ℕ),
      D.length = n + 3 → d < 3 → t.getD d false = true →
      muEdgeCoeff D (v₀ ++ t) κ (n + d) = 0 := by
    intro D t κ d hDL hd hBit
    have hr : n + d < D.length := by omega
    have hgd : (v₀ ++ t).getD (n + d) false = true := by rw [hGetD_right t d, hBit]
    unfold muEdgeCoeff
    simp only [hr, ↓reduceIte, hgd, Bool.true_or]
  have hPairMatch : ∀ (t₁ t₂ κ₁ κ₂ : List Bool) (d₁ d₂ j₀ j₂ : ℕ),
      d₁ < 3 → d₂ < 3 → j₀ < 4 * n + 6 → j₂ < 4 * n + 6 →
      isValidLeeGen D_L (v₀ ++ t₁, κ₁) = true →
      isValidLeeGen D_R (v₀ ++ t₂, κ₂) = true →
      (∀ k < 4 * n + 6, κ₂.getD (extR.getD k 0) false = κ₁.getD (extL.getD k 0) false) →
      (∀ i₁ < 4 * n + 6, ∀ i₂ < 4 * n + 6,
        sameCircleFlat D_L (v₀ ++ t₁) (extL.getD i₁ 0) (extL.getD i₂ 0) =
          sameCircleFlat D_R (v₀ ++ t₂) (extR.getD i₁ 0) (extR.getD i₂ 0)) →
      t₁.getD d₁ false = false →
      t₂.getD d₂ false = false →
      ((t₁.take d₁).filter (fun b => b)).length = ((t₂.take d₂).filter (fun b => b)).length →
      sameCircleFlat D_L (v₀ ++ t₁) (4 * (n + d₁)) (extL.getD j₀ 0) = true →
      sameCircleFlat D_L (v₀ ++ t₁) (4 * (n + d₁) + 2) (extL.getD j₂ 0) = true →
      sameCircleFlat D_R (v₀ ++ t₂) (4 * (n + d₂)) (extR.getD j₀ 0) = true →
      sameCircleFlat D_R (v₀ ++ t₂) (4 * (n + d₂) + 2) (extR.getD j₂ 0) = true →
      isR3SurvTail (t₁.set d₁ true) = true →
      r3TailSwap (t₁.set d₁ true) = t₂.set d₂ true →
      (muEdgeCoeff D_L (v₀ ++ t₁) κ₁ (n + d₁) ≠ 0 →
        isValidLeeGen D_L ((v₀ ++ t₁).set (n + d₁) true, κ₁) = true) →
      (muEdgeCoeff D_R (v₀ ++ t₂) κ₂ (n + d₂) ≠ 0 →
        isValidLeeGen D_R ((v₀ ++ t₂).set (n + d₂) true, κ₂) = true) →
      ΨLR (muEdgeCoeff D_L (v₀ ++ t₁) κ₁ (n + d₁) •
          r3PsiLift L_lhs ((v₀ ++ t₁).set (n + d₁) true) κ₁ ff) =
        muEdgeCoeff D_R (v₀ ++ t₂) κ₂ (n + d₂) •
          r3PsiLift L_rhs ((v₀ ++ t₂).set (n + d₂) true) κ₂ ff := by
    intro t₁ t₂ κ₁ κ₂ d₁ d₂ j₀ j₂ hd₁ hd₂ hj₀ hj₂ hV₁ hV₂ hCol₁₂ hCir₁₂ hBit₁ hBit₂ hKos
      hC1_0 hC1_2 hC2_0 hC2_2 hSurv₁ hSwap₁₂ hFV₁ hFV₂
    have hr₁ : n + d₁ < D_L.length := by rw [show D_L.length = n + 3 from hLenL]; omega
    have hr₂ : n + d₂ < D_R.length := by rw [show D_R.length = n + 3 from hLenR]; omega
    have hgd₁ : (v₀ ++ t₁).getD (n + d₁) false = false := by rw [hGetD_right t₁ d₁, hBit₁]
    have hgd₂ : (v₀ ++ t₂).getD (n + d₂) false = false := by rw [hGetD_right t₂ d₂, hBit₂]
    have hKosEq : koszulSignInt (v₀ ++ t₁) (n + d₁) = koszulSignInt (v₀ ++ t₂) (n + d₂) := by
      unfold koszulSignInt
      rw [hTake_right t₁ d₁, hTake_right t₂ d₂, List.filter_append, List.filter_append,
        List.length_append, List.length_append, hKos]
    have hCol0 : κ₁.getD (4 * (n + d₁)) false = κ₂.getD (4 * (n + d₂)) false := by
      have h1 := hColConstL (v₀ ++ t₁) κ₁ hV₁ (4 * (n + d₁)) (extL.getD j₀ 0)
        (by omega) (hExtBdL j₀ hj₀) hC1_0
      have h2 := hColConstR (v₀ ++ t₂) κ₂ hV₂ (4 * (n + d₂)) (extR.getD j₀ 0)
        (by omega) (hExtBdR j₀ hj₀) hC2_0
      rw [h1, h2, hCol₁₂ j₀ hj₀]
    have hCol2 : κ₁.getD (4 * (n + d₁) + 2) false = κ₂.getD (4 * (n + d₂) + 2) false := by
      have h1 := hColConstL (v₀ ++ t₁) κ₁ hV₁ (4 * (n + d₁) + 2) (extL.getD j₂ 0)
        (by omega) (hExtBdL j₂ hj₂) hC1_2
      have h2 := hColConstR (v₀ ++ t₂) κ₂ hV₂ (4 * (n + d₂) + 2) (extR.getD j₂ 0)
        (by omega) (hExtBdR j₂ hj₂) hC2_2
      rw [h1, h2, hCol₁₂ j₂ hj₂]
    have hSc : sameCircleFlat D_L (v₀ ++ t₁) (4 * (n + d₁)) (4 * (n + d₁) + 2) =
        sameCircleFlat D_R (v₀ ++ t₂) (4 * (n + d₂)) (4 * (n + d₂) + 2) := by
      have h1 := hSameCongrL (v₀ ++ t₁) (by omega) (hExtBdL j₀ hj₀)
        (by omega) (hExtBdL j₂ hj₂) hC1_0 hC1_2
      have h2 := hSameCongrR (v₀ ++ t₂) (by omega) (hExtBdR j₀ hj₀)
        (by omega) (hExtBdR j₂ hj₂) hC2_0 hC2_2
      rw [h1, h2, hCir₁₂ j₀ hj₀ j₂ hj₂]
    have hMu : muEdgeCoeff D_L (v₀ ++ t₁) κ₁ (n + d₁) =
        muEdgeCoeff D_R (v₀ ++ t₂) κ₂ (n + d₂) := by
      unfold muEdgeCoeff
      simp only [hr₁, hr₂, ↓reduceIte, hgd₁, hgd₂, hCol0, hCol2, hKosEq, hSc]
    rw [hMapSmul, hMu]
    by_cases hc : muEdgeCoeff D_R (v₀ ++ t₂) κ₂ (n + d₂) = 0
    · rw [hc, zero_smul, zero_smul]
    · have hc₁ : muEdgeCoeff D_L (v₀ ++ t₁) κ₁ (n + d₁) ≠ 0 := hMu.symm ▸ hc
      have hV₁' := hFV₁ hc₁
      have hV₂' := hFV₂ hc
      have hDrop₁ : ((v₀ ++ t₁).set (n + d₁) true).drop n = t₁.set d₁ true :=
        hDrop_set_right t₁ d₁
      have hTake₁ : ((v₀ ++ t₁).set (n + d₁) true).take n = v₀ := by
        rw [hSet_right t₁ d₁, List.take_left' hv₀]
      have hDrop₂ : ((v₀ ++ t₂).set (n + d₂) true).drop n = t₂.set d₂ true :=
        hDrop_set_right t₂ d₂
      have hSurv₂ : isR3SurvTail (t₂.set d₂ true) = true :=
        hSwap₁₂ ▸ (hTailProps (t₁.set d₁ true) hSurv₁).2.2.1
      obtain ⟨hg_val, hg_ext, hg_lift⟩ :=
        hPsiLiftLR ((v₀ ++ t₁).set (n + d₁) true) κ₁ ff hV₁' (hDrop₁.symm ▸ hSurv₁) hff
      let g'_R := r3MapGen D_R extL extR n ((v₀ ++ t₁).set (n + d₁) true, κ₁, ff)
      have hg_fst : g'_R.1 = (v₀ ++ t₂).set (n + d₂) true := by
        change ((v₀ ++ t₁).set (n + d₁) true).take n ++
            r3TailSwap (((v₀ ++ t₁).set (n + d₁) true).drop n) = _
        rw [hTake₁, hDrop₁, hSwap₁₂, ← hSet_right t₂ d₂]
      have hκ_eq : g'_R.2.1 = κ₂ :=
        hExtUniqR ((v₀ ++ t₂).set (n + d₂) true) g'_R.2.1 κ₂ (hDrop₂.symm ▸ hSurv₂)
          (hg_fst ▸ hg_val) hV₂'
          (fun k hk => (hg_ext k hk).trans (hCol₁₂ k hk).symm)
      rw [hg_lift, hg_fst, hκ_eq]
  let bκ_L := r3Comp001 L_lhs n (v_L, κ_L, ff)
  let bκ_R := r3Comp001 L_rhs n (v_R, κ_R, ff)
  have hbL_fst : bκ_L.1 = v₀ ++ [false, false, true] := rfl
  have hbR_fst : bκ_R.1 = v₀ ++ [false, false, true] := by
    change v_R.take n ++ [false, false, true] = _
    rw [hvR_take]
  have hDrop_n0 : ∀ t : List Bool, ((v₀ ++ t).set n true).drop n = t.set 0 true :=
    fun t => hDrop_set_right t 0
  have hDrop_n1 : ∀ t : List Bool, ((v₀ ++ t).set (n + 1) true).drop n = t.set 1 true :=
    fun t => hDrop_set_right t 1
  have hDrop_n2 : ∀ t : List Bool, ((v₀ ++ t).set (n + 2) true).drop n = t.set 2 true :=
    fun t => hDrop_set_right t 2
  have hLocalEq :
      ((([n, n + 1, n + 2]).filter (fun r => isR3SurvTail ((v_R.set r true).drop n))).map (fun r =>
        muEdgeCoeff D_R v_R κ_R r • r3PsiLift L_rhs (v_R.set r true) κ_R ff)).sum +
      (if v_R.drop n == [true, false, false] then
        muEdgeCoeff D_R bκ_R.1 bκ_R.2.1 (n + 1) • r3PsiLift L_rhs (bκ_R.1.set (n + 1) true) bκ_R.2.1 ff
       else 0) =
      ((([n, n + 1, n + 2]).filter (fun r => isR3SurvTail ((v_L.set r true).drop n))).map (fun r =>
        ΨLR (muEdgeCoeff D_L v_L κ_L r • r3PsiLift L_lhs (v_L.set r true) κ_L ff))).sum +
      ΨLR (if v_L.drop n == [true, false, false] then
        muEdgeCoeff D_L bκ_L.1 bκ_L.2.1 (n + 1) • r3PsiLift L_lhs (bκ_L.1.set (n + 1) true) bκ_L.2.1 ff
       else 0) := by
    obtain ⟨hP1, hP2, hP3, hP4, hP5, hP6⟩ := hPairs v₀ hv₀
    have hCompCirL := (hLocCompL v₀ hv₀).2.2.2.2
    have hCompCirR := (hLocCompR v₀ hv₀).2.2.2.2
    have hvL_drop_eq : v_L.drop n = t_L := rfl
    rw [hvR_drop, hvL_drop_eq, hvR_eq, hvL_eq]
    have htL_cases :
        t_L = [false, false, false] ∨ t_L = [true, false, false] ∨
        t_L = [false, true, false] ∨ t_L = [true, true, false] ∨
        t_L = [false, true, true] := by
      have h := htL_surv
      unfold isR3SurvTail at h
      simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at h
      exact h
    rcases htL_cases with htL | htL | htL | htL | htL
    · 
      have htR : t_R = [false, false, false] := by dsimp only [t_R]; rw [htL]; rfl
      have hvL₀ : isValidLeeGen D_L (v₀ ++ [false, false, false], κ_L) = true := by
        rwa [hvL_eq, htL] at hvL
      have hvR₀ : isValidLeeGen D_R (v₀ ++ [false, false, false], κ_R) = true := by
        rwa [hvR_eq, htR] at hvR
      have hCir₀ := (hSurvCir v₀ hv₀ [false, false, false] rfl).2.2
      have hFVL₀ : ∀ r < n + 3,
          muEdgeCoeff D_L (v₀ ++ [false, false, false]) κ_L r ≠ 0 →
            isValidLeeGen D_L ((v₀ ++ [false, false, false]).set r true, κ_L) = true := by
        simpa only [hvL_eq, htL] using hFlipValL
      have hFVR₀ : ∀ r < n + 3,
          muEdgeCoeff D_R (v₀ ++ [false, false, false]) κ_R r ≠ 0 →
            isValidLeeGen D_R ((v₀ ++ [false, false, false]).set r true, κ_R) = true := by
        simpa only [hvR_eq, htR] using hFlipValR
      rw [htL, htR]
      have hfl : ([n, n + 1, n + 2]).filter
          (fun r => isR3SurvTail (((v₀ ++ [false, false, false]).set r true).drop n)) =
          [n, n + 1] := by
        simp [List.filter, hDrop_n0, hDrop_n1, hDrop_n2, isR3SurvTail]
      have hif : ([false, false, false] == [true, false, false]) = false := rfl
      rw [hfl, hif]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hMapZero, add_zero]
      have h1 := hPairMatch [false, false, false] [false, false, false] κ_L κ_R 0 1
        (4 * n + 0) (4 * n + 1) (by omega) (by omega) (by omega) (by omega)
        hvL₀ hvR₀ hExtCol hCir₀ rfl rfl rfl
        hP1.1 hP1.2.1 hP1.2.2.1 hP1.2.2.2 rfl rfl
        (hFVL₀ n (by omega)) (hFVR₀ (n + 1) (by omega))
      have h2 := hPairMatch [false, false, false] [false, false, false] κ_L κ_R 1 0
        (4 * n + 1) (4 * n + 2) (by omega) (by omega) (by omega) (by omega)
        hvL₀ hvR₀ hExtCol hCir₀ rfl rfl rfl
        hP2.1 hP2.2.1 hP2.2.2.1 hP2.2.2.2 rfl rfl
        (hFVL₀ (n + 1) (by omega)) (hFVR₀ n (by omega))
      simp only [Nat.add_zero] at h1 h2
      rw [h1, h2, add_comm]
    · 
      have htR : t_R = [false, true, false] := by dsimp only [t_R]; rw [htL]; rfl
      have hvL₀ : isValidLeeGen D_L (v₀ ++ [true, false, false], κ_L) = true := by
        rwa [hvL_eq, htL] at hvL
      have hvR₀ : isValidLeeGen D_R (v₀ ++ [false, true, false], κ_R) = true := by
        rwa [hvR_eq, htR] at hvR
      have hCir₀ := (hSurvCir v₀ hv₀ [true, false, false] rfl).2.2
      have hFVL₀ : ∀ r < n + 3,
          muEdgeCoeff D_L (v₀ ++ [true, false, false]) κ_L r ≠ 0 →
            isValidLeeGen D_L ((v₀ ++ [true, false, false]).set r true, κ_L) = true := by
        simpa only [hvL_eq, htL] using hFlipValL
      have hFVR₀ : ∀ r < n + 3,
          muEdgeCoeff D_R (v₀ ++ [false, true, false]) κ_R r ≠ 0 →
            isValidLeeGen D_R ((v₀ ++ [false, true, false]).set r true, κ_R) = true := by
        simpa only [hvR_eq, htR] using hFlipValR
      have hvL_beq : (v_L.drop n == [true, false, false]) = true := by
        rw [hvL_drop_eq, htL]; rfl
      obtain ⟨hbL_val, hbL_ext, hbL_fv⟩ := hCompL hvL_beq
      rw [hbL_fst] at hbL_val hbL_fv ⊢
      rw [htL, htR]
      have hflR : ([n, n + 1, n + 2]).filter
          (fun r => isR3SurvTail (((v₀ ++ [false, true, false]).set r true).drop n)) =
          [n, n + 1, n + 2] := by
        simp [List.filter, hDrop_n0, hDrop_n1, hDrop_n2, isR3SurvTail]
      have hflL : ([n, n + 1, n + 2]).filter
          (fun r => isR3SurvTail (((v₀ ++ [true, false, false]).set r true).drop n)) =
          [n, n + 1] := by
        simp [List.filter, hDrop_n0, hDrop_n1, hDrop_n2, isR3SurvTail]
      have hifR : ([false, true, false] == [true, false, false]) = false := rfl
      have hifL : ([true, false, false] == [true, false, false]) = true := rfl
      rw [hflR, hflL, hifR, hifL]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      have hzL : muEdgeCoeff D_L (v₀ ++ [true, false, false]) κ_L n = 0 :=
        hMuTrue D_L [true, false, false] κ_L 0 hLenL (by omega) rfl
      have hzR : muEdgeCoeff D_R (v₀ ++ [false, true, false]) κ_R (n + 1) = 0 :=
        hMuTrue D_R [false, true, false] κ_R 1 hLenR (by omega) rfl
      simp only [hzL, hzR, zero_smul, hMapZero, zero_add]
      have h3 := hPairMatch [true, false, false] [false, true, false] κ_L κ_R 1 2
        (4 * n + 3) (4 * n + 5) (by omega) (by omega) (by omega) (by omega)
        hvL₀ hvR₀ hExtCol hCir₀ rfl rfl rfl
        hP3.1 hP3.2.1 hP3.2.2.1 hP3.2.2.2 rfl rfl
        (hFVL₀ (n + 1) (by omega)) (hFVR₀ (n + 2) (by omega))
      have h5 := hPairMatch [false, false, true] [false, true, false] bκ_L.2.1 κ_R 1 0
        (4 * n + 1) (4 * n + 5) (by omega) (by omega) (by omega) (by omega)
        hbL_val hvR₀
        (fun k hk => (hExtCol k hk).trans (hbL_ext k hk).symm)
        (fun i₁ hi₁ i₂ hi₂ => (hCompCirL i₁ hi₁ i₂ hi₂).trans (hCir₀ i₁ hi₁ i₂ hi₂))
        rfl rfl rfl
        hP5.1 hP5.2.1 hP5.2.2.1 hP5.2.2.2 rfl rfl
        hbL_fv (hFVR₀ n (by omega))
      simp only [Nat.add_zero] at h5
      rw [h3, h5, add_comm]
    · 
      have htR : t_R = [true, false, false] := by dsimp only [t_R]; rw [htL]; rfl
      have hvL₀ : isValidLeeGen D_L (v₀ ++ [false, true, false], κ_L) = true := by
        rwa [hvL_eq, htL] at hvL
      have hvR₀ : isValidLeeGen D_R (v₀ ++ [true, false, false], κ_R) = true := by
        rwa [hvR_eq, htR] at hvR
      have hCir₀ := (hSurvCir v₀ hv₀ [false, true, false] rfl).2.2
      have hFVL₀ : ∀ r < n + 3,
          muEdgeCoeff D_L (v₀ ++ [false, true, false]) κ_L r ≠ 0 →
            isValidLeeGen D_L ((v₀ ++ [false, true, false]).set r true, κ_L) = true := by
        simpa only [hvL_eq, htL] using hFlipValL
      have hFVR₀ : ∀ r < n + 3,
          muEdgeCoeff D_R (v₀ ++ [true, false, false]) κ_R r ≠ 0 →
            isValidLeeGen D_R ((v₀ ++ [true, false, false]).set r true, κ_R) = true := by
        simpa only [hvR_eq, htR] using hFlipValR
      have hvR_beq : (v_R.drop n == [true, false, false]) = true := by
        rw [hvR_drop, htR]; rfl
      obtain ⟨hbR_val, hbR_ext, hbR_fv⟩ := hCompR hvR_beq
      rw [hbR_fst] at hbR_val hbR_fv ⊢
      rw [htL, htR]
      have hflR : ([n, n + 1, n + 2]).filter
          (fun r => isR3SurvTail (((v₀ ++ [true, false, false]).set r true).drop n)) =
          [n, n + 1] := by
        simp [List.filter, hDrop_n0, hDrop_n1, hDrop_n2, isR3SurvTail]
      have hflL : ([n, n + 1, n + 2]).filter
          (fun r => isR3SurvTail (((v₀ ++ [false, true, false]).set r true).drop n)) =
          [n, n + 1, n + 2] := by
        simp [List.filter, hDrop_n0, hDrop_n1, hDrop_n2, isR3SurvTail]
      have hifR : ([true, false, false] == [true, false, false]) = true := rfl
      have hifL : ([false, true, false] == [true, false, false]) = false := rfl
      rw [hflR, hflL, hifR, hifL]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hMapZero, add_zero]
      have hzR : muEdgeCoeff D_R (v₀ ++ [true, false, false]) κ_R n = 0 :=
        hMuTrue D_R [true, false, false] κ_R 0 hLenR (by omega) rfl
      have hzL : muEdgeCoeff D_L (v₀ ++ [false, true, false]) κ_L (n + 1) = 0 :=
        hMuTrue D_L [false, true, false] κ_L 1 hLenL (by omega) rfl
      simp only [hzR, hzL, zero_smul, hMapZero, zero_add]
      have h6 := hPairMatch [false, true, false] [false, false, true] κ_L bκ_R.2.1 0 1
        (4 * n + 0) (4 * n + 1) (by omega) (by omega) (by omega) (by omega)
        hvL₀ hbR_val
        (fun k hk => (hbR_ext k hk).trans (hExtCol k hk))
        (fun i₁ hi₁ i₂ hi₂ => (hCir₀ i₁ hi₁ i₂ hi₂).trans (hCompCirR i₁ hi₁ i₂ hi₂).symm)
        rfl rfl rfl
        hP6.1 hP6.2.1 hP6.2.2.1 hP6.2.2.2 rfl rfl
        (hFVL₀ n (by omega)) hbR_fv
      have h4 := hPairMatch [false, true, false] [true, false, false] κ_L κ_R 2 1
        (4 * n + 0) (4 * n + 4) (by omega) (by omega) (by omega) (by omega)
        hvL₀ hvR₀ hExtCol hCir₀ rfl rfl rfl
        hP4.1 hP4.2.1 hP4.2.2.1 hP4.2.2.2 rfl rfl
        (hFVL₀ (n + 2) (by omega)) (hFVR₀ (n + 1) (by omega))
      simp only [Nat.add_zero] at h6
      rw [h6, h4, add_comm]
    · 
      have htR : t_R = [false, true, true] := by dsimp only [t_R]; rw [htL]; rfl
      rw [htL, htR]
      have hflR : ([n, n + 1, n + 2]).filter
          (fun r => isR3SurvTail (((v₀ ++ [false, true, true]).set r true).drop n)) =
          [n + 1, n + 2] := by
        simp [List.filter, hDrop_n0, hDrop_n1, hDrop_n2, isR3SurvTail]
      have hflL : ([n, n + 1, n + 2]).filter
          (fun r => isR3SurvTail (((v₀ ++ [true, true, false]).set r true).drop n)) =
          [n, n + 1] := by
        simp [List.filter, hDrop_n0, hDrop_n1, hDrop_n2, isR3SurvTail]
      have hifR : ([false, true, true] == [true, false, false]) = false := rfl
      have hifL : ([true, true, false] == [true, false, false]) = false := rfl
      have hzR1 : muEdgeCoeff D_R (v₀ ++ [false, true, true]) κ_R (n + 1) = 0 :=
        hMuTrue D_R [false, true, true] κ_R 1 hLenR (by omega) rfl
      have hzR2 : muEdgeCoeff D_R (v₀ ++ [false, true, true]) κ_R (n + 2) = 0 :=
        hMuTrue D_R [false, true, true] κ_R 2 hLenR (by omega) rfl
      have hzL0 : muEdgeCoeff D_L (v₀ ++ [true, true, false]) κ_L n = 0 :=
        hMuTrue D_L [true, true, false] κ_L 0 hLenL (by omega) rfl
      have hzL1 : muEdgeCoeff D_L (v₀ ++ [true, true, false]) κ_L (n + 1) = 0 :=
        hMuTrue D_L [true, true, false] κ_L 1 hLenL (by omega) rfl
      rw [hflR, hflL, hifR, hifL]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hzR1, hzR2, hzL0, hzL1, zero_smul, hMapZero, add_zero]
    · 
      have htR : t_R = [true, true, false] := by dsimp only [t_R]; rw [htL]; rfl
      rw [htL, htR]
      have hflR : ([n, n + 1, n + 2]).filter
          (fun r => isR3SurvTail (((v₀ ++ [true, true, false]).set r true).drop n)) =
          [n, n + 1] := by
        simp [List.filter, hDrop_n0, hDrop_n1, hDrop_n2, isR3SurvTail]
      have hflL : ([n, n + 1, n + 2]).filter
          (fun r => isR3SurvTail (((v₀ ++ [false, true, true]).set r true).drop n)) =
          [n + 1, n + 2] := by
        simp [List.filter, hDrop_n0, hDrop_n1, hDrop_n2, isR3SurvTail]
      have hifR : ([true, true, false] == [true, false, false]) = false := rfl
      have hifL : ([false, true, true] == [true, false, false]) = false := rfl
      have hzR0 : muEdgeCoeff D_R (v₀ ++ [true, true, false]) κ_R n = 0 :=
        hMuTrue D_R [true, true, false] κ_R 0 hLenR (by omega) rfl
      have hzR1 : muEdgeCoeff D_R (v₀ ++ [true, true, false]) κ_R (n + 1) = 0 :=
        hMuTrue D_R [true, true, false] κ_R 1 hLenR (by omega) rfl
      have hzL1 : muEdgeCoeff D_L (v₀ ++ [false, true, true]) κ_L (n + 1) = 0 :=
        hMuTrue D_L [false, true, true] κ_L 1 hLenL (by omega) rfl
      have hzL2 : muEdgeCoeff D_L (v₀ ++ [false, true, true]) κ_L (n + 2) = 0 :=
        hMuTrue D_L [false, true, true] κ_L 2 hLenL (by omega) rfl
      rw [hflR, hflL, hifR, hifL]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hzR0, hzR1, hzL1, hzL2, zero_smul, hMapZero, add_zero]
  have hRangeSplit : List.range (n + 3) = List.range n ++ [n, n + 1, n + 2] := by
    rw [List.range_add]
    rfl
  rw [hLiftEq₀]
  change (r3Red2Complex L_rhs n).diff (r3PsiLift L_rhs v_R κ_R ff) =
    ΨLR ((r3Red2Complex L_lhs n).diff (r3PsiLift L_lhs v_L κ_L ff))
  rw [hDiffEqR, hDiffEqL, hRangeSplit,
    List.filter_append, List.filter_append,
    List.map_append, List.map_append,
    List.sum_append, List.sum_append,
    hMapAdd, hMapAdd, hMapSum, hMapSum,
    add_assoc, add_assoc]
  exact congrArg₂ (· + ·) hBaseEq hLocalEq


theorem r3_reduced_five_tail_iso (n : ℕ) (L_lhs L_rhs : CheckerboardLink)
    (hLhs : IsValidCheckerboardLink L_lhs)
    (hRhs : IsValidCheckerboardLink L_rhs)
    (hSpec : R3DiagramPairingSpec n L_lhs L_rhs)
    (hValL0 : IsValidFilteredComplex (linkComplexOf L_lhs))
    (hValR0 : IsValidFilteredComplex (linkComplexOf L_rhs))
    (hValL2 : IsValidFilteredComplex (r3Red2Complex L_lhs n))
    (hValR2 : IsValidFilteredComplex (r3Red2Complex L_rhs n))
    (hCharL : R3Red2Char L_lhs n)
    (hCharR : R3Red2Char L_rhs n) :
    let CL2 := r3Red2Complex L_lhs n
    let CR2 := r3Red2Complex L_rhs n
    let ΨLR := r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n
    let ΨRL := r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n
    FilteredComplexIso CL2 CR2 ΨLR ΨRL ∧
    (∀ (κP κP' : ℕ → Bool) (κF : ℕ → Bool) (a : LinkLeeGen → ℚ),
      (∀ g : LinkLeeGen, a g ≠ 0 → CL2.gens.contains g = true) →
      (∀ k < (r3ExtPortsL n).length,
        κP' ((r3ExtPortsR n).getD k 0) = κP ((r3ExtPortsL n).getD k 0)) →
      ExtColorSupported L_lhs (r3ExtPortsL n) κP κF a →
      ExtColorSupported L_rhs (r3ExtPortsR n) κP' κF (ΨLR a)) ∧
    (∀ (κP' κP : ℕ → Bool) (κF : ℕ → Bool) (b : LinkLeeGen → ℚ),
      (∀ g' : LinkLeeGen, b g' ≠ 0 → CR2.gens.contains g' = true) →
      (∀ k < (r3ExtPortsR n).length,
        κP ((r3ExtPortsL n).getD k 0) = κP' ((r3ExtPortsR n).getD k 0)) →
      ExtColorSupported L_rhs (r3ExtPortsR n) κP' κF b →
      ExtColorSupported L_lhs (r3ExtPortsL n) κP κF (ΨRL b)) :=
by
  dsimp only
  rcases hSpec.1 with ⟨hLenL, hLenR, hFreeEq, _⟩
  have hCir : R3FiveTailCircleSpec n L_lhs L_rhs :=
    r3_five_tail_and_comp_circles n L_lhs L_rhs hLhs hRhs hSpec
  obtain ⟨⟨hLinLR, hLinRL, hIdemLR, hIdemRL, hSuppLR, hSuppRL,
      hChLR, hChRL, hQLR, hQRL, hInvLR, hInvRL⟩,
      hPsiColLR, hPsiColRL, hExtUniqR, hPsiLiftLR⟩ :=
    r3_psi_bijection_gradings_and_color n L_lhs L_rhs hLhs hRhs
      hLenL hLenR hFreeEq hCir hCharL.1 hCharR.1
  obtain ⟨hSpanL, hDiffLiftL⟩ :=
    r3_red2_diff_on_psi_lift n L_lhs (r3ExtPortsL n) hLhs hLenL hValL0 hValL2 hCharL hCir.1
  obtain ⟨_, hDiffLiftR⟩ :=
    r3_red2_diff_on_psi_lift n L_rhs (r3ExtPortsR n) hRhs hLenR hValR0 hValR2 hCharR hCir.2.1
  have hCommLift :=
    r3_psi_lift_diff_comm n L_lhs L_rhs hLhs hRhs hLenL hLenR hFreeEq hCir
      hLinLR hExtUniqR hPsiLiftLR
      (by
        rintro M extM (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hDiffLiftL
        · exact hDiffLiftR)
  have hMapZero : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → Φ 0 = 0 := by
    intro Φ hLin
    have h0 : (0 : ℚ) • (0 : LinkLeeGen → ℚ) + (0 : ℚ) • (0 : LinkLeeGen → ℚ) = 0 := by
      simp
    rw [← h0, hLin 0 0 0 0]
    simp
  have hMapAdd : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → ∀ u v : LinkLeeGen → ℚ, Φ (u + v) = Φ u + Φ v := by
    intro Φ hLin u v
    have h1 : (1 : ℚ) • u + (1 : ℚ) • v = u + v := by simp
    rw [← h1, hLin u v 1 1]
    simp
  have hMapSmul : ∀ {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → ∀ (c : ℚ) (u : LinkLeeGen → ℚ), Φ (c • u) = c • Φ u := by
    intro Φ hLin c u
    have hs : c • u + (0 : ℚ) • (0 : LinkLeeGen → ℚ) = c • u := by simp
    rw [← hs, hLin u 0 c 0]
    simp
  have hMapSum : ∀ {α : Type} {Φ : (LinkLeeGen → ℚ) → (LinkLeeGen → ℚ)},
      IsLinearGenMap Φ → ∀ (xs : List α) (f : α → (LinkLeeGen → ℚ)),
        Φ (xs.map f).sum = (xs.map (fun x => Φ (f x))).sum := by
    intro α Φ hLin xs f
    induction xs with
    | nil =>
        simp [hMapZero hLin]
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, hMapAdd hLin, ih]
  have hLinDiffL : IsLinearGenMap (r3Red2Complex L_lhs n).diff := hValL2.2.1
  have hLinDiffR : IsLinearGenMap (r3Red2Complex L_rhs n).diff := hValR2.2.1
  have hCommDelta : ∀ a : LinkLeeGen, (r3Red2Complex L_lhs n).gens.contains a = true →
      (r3Red2Complex L_rhs n).diff
        (r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n (deltaLeeGen a)) =
      r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n
        ((r3Red2Complex L_lhs n).diff (deltaLeeGen a)) := by
    intro a ha
    obtain ⟨κs, coeff, hκs_val, ha_surv, ha_ff, ha_eq⟩ := hSpanL a ha
    rw [ha_eq, hMapSum hLinLR, hMapSum hLinDiffR, hMapSum hLinDiffL, hMapSum hLinLR]
    apply congrArg List.sum
    apply List.map_congr_left
    intro κ hκ
    rw [hMapSmul hLinLR, hMapSmul hLinDiffR, hMapSmul hLinDiffL, hMapSmul hLinLR,
      hCommLift a.1 κ a.2.2 (hκs_val κ hκ) ha_surv ha_ff]
  have hEvalSum : ∀ {α : Type} (xs : List α) (f : α → (LinkLeeGen → ℚ)) (g : LinkLeeGen),
      (xs.map f).sum g = (xs.map (fun x => f x g)).sum := by
    intro α xs f g
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
  have hBasisExp : ∀ (gens : List LinkLeeGen), gens.Nodup →
      ∀ z : LinkLeeGen → ℚ,
        inGenList gens z = (gens.map (fun a => z a • deltaLeeGen a)).sum := by
    intro gens hnd z
    funext g
    rw [hEvalSum]
    unfold inGenList deltaLeeGen
    induction gens with
    | nil =>
        simp
    | cons a tl ih =>
        rcases List.nodup_cons.mp hnd with ⟨ha_not_mem, htl_nd⟩
        by_cases hga : g = a
        · subst hga
          have hcont : (g :: tl).contains g = true := by simp
          have htl_zero :
              (tl.map (fun x => (z x • fun g' => if g' = x then (1 : ℚ) else 0) g)).sum = 0 := by
            apply List.sum_eq_zero
            intro v hv
            rcases List.mem_map.mp hv with ⟨x, hx_mem, rfl⟩
            have hne : g ≠ x := fun heq => ha_not_mem (heq ▸ hx_mem)
            simp [Pi.smul_apply, smul_eq_mul, hne]
          rw [hcont, List.map_cons, List.sum_cons, htl_zero]
          simp [Pi.smul_apply, smul_eq_mul]
        · have hcont : (a :: tl).contains g = tl.contains g :=
            Bool.eq_iff_iff.mpr (by simp [hga])
          rw [hcont, List.map_cons, List.sum_cons, ih htl_nd]
          simp [Pi.smul_apply, smul_eq_mul, hga]
  have hCommLR : ∀ z : LinkLeeGen → ℚ,
      (r3Red2Complex L_rhs n).diff (r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n z) =
        r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n ((r3Red2Complex L_lhs n).diff z) := by
    intro z
    calc (r3Red2Complex L_rhs n).diff (r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n z)
      _ = (r3Red2Complex L_rhs n).diff
            (r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n
              (inGenList (r3Red2Complex L_lhs n).gens z)) := by rw [hIdemLR z]
      _ = (r3Red2Complex L_rhs n).diff
            (r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n
              (((r3Red2Complex L_lhs n).gens.map (fun a => z a • deltaLeeGen a)).sum)) := by
            rw [hBasisExp (r3Red2Complex L_lhs n).gens hValL2.1 z]
      _ = r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n
            ((r3Red2Complex L_lhs n).diff
              (((r3Red2Complex L_lhs n).gens.map (fun a => z a • deltaLeeGen a)).sum)) := by
            rw [hMapSum hLinLR, hMapSum hLinDiffR, hMapSum hLinDiffL, hMapSum hLinLR]
            apply congrArg List.sum
            apply List.map_congr_left
            intro a ha_mem
            have ha_cont : (r3Red2Complex L_lhs n).gens.contains a = true :=
              List.contains_iff_mem.mpr ha_mem
            rw [hMapSmul hLinLR, hMapSmul hLinDiffR, hMapSmul hLinDiffL, hMapSmul hLinLR,
              hCommDelta a ha_cont]
      _ = r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n
            ((r3Red2Complex L_lhs n).diff (inGenList (r3Red2Complex L_lhs n).gens z)) := by
            rw [← hBasisExp (r3Red2Complex L_lhs n).gens hValL2.1 z]
      _ = r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n ((r3Red2Complex L_lhs n).diff z) := by
            rw [hValL2.2.2.2.1 z]
  have hDiffSuppL : ∀ u : LinkLeeGen → ℚ,
      inGenList (r3Red2Complex L_lhs n).gens ((r3Red2Complex L_lhs n).diff u) =
        (r3Red2Complex L_lhs n).diff u := by
    intro u
    funext g
    unfold inGenList
    split_ifs with hg
    · rfl
    · symm
      by_contra hne
      exact hg (hValL2.2.2.1 u g hne)
  have hCommRL : ∀ w : LinkLeeGen → ℚ,
      (r3Red2Complex L_lhs n).diff (r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n w) =
        r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n ((r3Red2Complex L_rhs n).diff w) := by
    intro w
    calc (r3Red2Complex L_lhs n).diff (r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n w)
      _ = inGenList (r3Red2Complex L_lhs n).gens
            ((r3Red2Complex L_lhs n).diff
              (r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n w)) :=
            (hDiffSuppL (r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n w)).symm
      _ = r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n
            (r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n
              ((r3Red2Complex L_lhs n).diff
                (r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n w))) :=
            (hInvLR ((r3Red2Complex L_lhs n).diff
              (r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n w))).symm
      _ = r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n
            ((r3Red2Complex L_rhs n).diff
              (r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n
                (r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n w))) := by
            rw [hCommLR (r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n w)]
      _ = r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n
            ((r3Red2Complex L_rhs n).diff (inGenList (r3Red2Complex L_rhs n).gens w)) := by
            rw [hInvRL w]
      _ = r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n ((r3Red2Complex L_rhs n).diff w) := by
            rw [hValR2.2.2.2.1 w]
  refine ⟨⟨hLinLR, hLinRL, hIdemLR, hIdemRL, hSuppLR, hSuppRL,
      hChLR, hChRL, hCommLR, hCommRL, hQLR, hQRL, hInvLR, hInvRL⟩,
    hPsiColLR, hPsiColRL⟩


theorem r3_slide_ext_homotopy (base L_lhs L_rhs : CheckerboardLink)
    (a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ : ℕ) (c₀ : Bool) (s₁ s₂ s₃ : ℕ)
    (hLhs : IsValidCheckerboardLink L_lhs)
    (hRhs : IsValidCheckerboardLink L_rhs)
    (hm : List.Nodup [m₁, m₂, m₃] ∧
      ∀ m ∈ [m₁, m₂, m₃], m ∉ diagramAllArcsFlat base.crossings ∧ m ∉ [a₁, a₂, a₃, b₁, b₂, b₃])
    (hPair : mkR3Pair base a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃ = (L_lhs, L_rhs))
    (hLeeValid : ∀ N : CheckerboardLink, IsValidCheckerboardLink N →
      IsValidFilteredComplex (linkComplexOf N) ∧
      (∀ (extP : List ℕ) (κP : ℕ → Bool) (κF : ℕ → Bool) (z : LinkLeeGen → ℚ),
        ExtColorSupported N extP κP κF z →
        ExtColorSupported N extP κP κF (linkLeeDiff N z)))
    (hGauss : ∀ (N : CheckerboardLink) (C : FilteredChainComplex) (piv : BlockPivotSpec),
      IsValidFilteredComplex C → ValidBlockPivot C piv → GaussStepProps N C piv) :
    ValidExtHomotopyEquiv L_lhs L_rhs ∧ ValidExtHomotopyEquiv L_rhs L_lhs :=
by
  let n := base.crossings.length
  obtain ⟨hSpec, ⟨hExtLenL, hExtLenR, hExtBdL, hExtBdR⟩, hOriMatch, hSepR, hSepL⟩ :=
    r3_boundary_arc_and_ori_props base L_lhs L_rhs a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃
      hLhs hRhs hm hPair
  rcases hSpec with ⟨⟨hLenL, hLenR, hFreeEq, hSecEq⟩, hBasePos, ⟨hArcL₀, hArcR₀⟩, hInt, hExtPair⟩
  have hSpecFull : R3DiagramPairingSpec n L_lhs L_rhs :=
    ⟨⟨hLenL, hLenR, hFreeEq, hSecEq⟩, hBasePos, ⟨hArcL₀, hArcR₀⟩, hInt, hExtPair⟩
  have hArcL : ∀ p < 4 * L_lhs.crossings.length,
      sigmaArcFlat L_lhs.crossings p < 4 * L_lhs.crossings.length ∧
      sigmaArcFlat L_lhs.crossings (sigmaArcFlat L_lhs.crossings p) = p := by
    intro p hp
    rw [hLenL] at hp ⊢
    exact ⟨(hArcL₀ p hp).1, (hArcL₀ p hp).2.2⟩
  have hArcR : ∀ p < 4 * L_rhs.crossings.length,
      sigmaArcFlat L_rhs.crossings p < 4 * L_rhs.crossings.length ∧
      sigmaArcFlat L_rhs.crossings (sigmaArcFlat L_rhs.crossings p) = p := by
    intro p hp
    rw [hLenR] at hp ⊢
    exact ⟨(hArcR₀ p hp).1, (hArcR₀ p hp).2.2⟩
  obtain ⟨⟨hPivL1, hColL1, hPivL2, hColL2, hCharL⟩, ⟨hPivR1, hColR1, hPivR2, hColR2, hCharR⟩⟩ :=
    r3_two_step_pivots_valid n L_lhs L_rhs hLhs hRhs hSpecFull hLeeValid hGauss
  have hValL0 : IsValidFilteredComplex (linkComplexOf L_lhs) := (hLeeValid L_lhs hLhs).1
  have hValL1 : IsValidFilteredComplex (r3Red1Complex L_lhs n) :=
    (hGauss L_lhs (linkComplexOf L_lhs) (r3Piv1 L_lhs n) hValL0 hPivL1).1
  have hValL2 : IsValidFilteredComplex (r3Red2Complex L_lhs n) :=
    (hGauss L_lhs (r3Red1Complex L_lhs n) (r3Piv2 L_lhs n) hValL1 hPivL2).1
  have hValR0 : IsValidFilteredComplex (linkComplexOf L_rhs) := (hLeeValid L_rhs hRhs).1
  have hValR1 : IsValidFilteredComplex (r3Red1Complex L_rhs n) :=
    (hGauss L_rhs (linkComplexOf L_rhs) (r3Piv1 L_rhs n) hValR0 hPivR1).1
  have hValR2 : IsValidFilteredComplex (r3Red2Complex L_rhs n) :=
    (hGauss L_rhs (r3Red1Complex L_rhs n) (r3Piv2 L_rhs n) hValR1 hPivR2).1
  obtain ⟨hIsoLR, hPsiColLR, hPsiColRL⟩ :=
    r3_reduced_five_tail_iso n L_lhs L_rhs hLhs hRhs hSpecFull hValL0 hValR0 hValL2 hValR2
      hCharL hCharR
  have hIsoRL : FilteredComplexIso (r3Red2Complex L_rhs n) (r3Red2Complex L_lhs n)
      (r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n)
      (r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n) := by
    rcases hIsoLR with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨h2, h1, h4, h3, h6, h5, h8, h7, h10, h9, h12, h11, h14, h13⟩
  constructor
  · exact two_step_gauss_iso_to_ext_homotopy
      L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n)
      (r3Piv1 L_lhs n) (r3Piv2 L_lhs n) (r3Piv1 L_rhs n) (r3Piv2 L_rhs n)
      (r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n)
      (r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n)
      hLhs hRhs hArcL hArcR ⟨hSecEq, hFreeEq⟩
      ⟨hExtLenL.trans hExtLenR.symm, hExtBdL, hExtBdR⟩
      hLeeValid hGauss
      ⟨hPivL1, hColL1, hPivL2, hColL2⟩
      ⟨hPivR1, hColR1, hPivR2, hColR2⟩
      hIsoLR hPsiColLR
      (fun rootPos σ _ =>
        ⟨fun k hk => (hOriMatch rootPos σ).1 k (hExtLenL ▸ hk),
         (hOriMatch rootPos σ).2⟩)
      (fun rootPos σ _ => hSepR rootPos σ)
  · exact two_step_gauss_iso_to_ext_homotopy
      L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n)
      (r3Piv1 L_rhs n) (r3Piv2 L_rhs n) (r3Piv1 L_lhs n) (r3Piv2 L_lhs n)
      (r3PsiMap L_rhs L_lhs (r3ExtPortsR n) (r3ExtPortsL n) n)
      (r3PsiMap L_lhs L_rhs (r3ExtPortsL n) (r3ExtPortsR n) n)
      hRhs hLhs hArcR hArcL ⟨hSecEq.symm, hFreeEq.symm⟩
      ⟨hExtLenR.trans hExtLenL.symm, hExtBdR, hExtBdL⟩
      hLeeValid hGauss
      ⟨hPivR1, hColR1, hPivR2, hColR2⟩
      ⟨hPivL1, hColL1, hPivL2, hColL2⟩
      hIsoRL hPsiColRL
      (fun rootPos σ _ =>
        ⟨fun k hk => ((hOriMatch rootPos σ).1 k (hExtLenR ▸ hk)).symm,
         fun u hu => ((hOriMatch rootPos σ).2 u (hFreeEq.symm ▸ hu)).symm⟩)
      (fun rootPos σ _ => hSepL rootPos σ)

